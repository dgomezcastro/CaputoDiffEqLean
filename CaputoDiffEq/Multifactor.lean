import CaputoDiffEq.Consistency

/-!
# Weak-Markovian approximation (Appendix E.1)

Appendix E.1 of the manuscript replaces the kernel `K_α` of the Volterra equation (1.2) by a
sum of exponentials `K_α^{(M)}(t) = ∑_{i<M} w_i e^{-λ_i t}`. This turns the equation into an
ODE system for `M` factors. The appendix then bounds the error of this replacement. Its
displays are unnumbered. This file proves the analytic statements of Appendix E.1.

* `factor w λ g t = w ∫₀ᵗ e^{-λ(t-s)} g(s) ds` is the variation-of-constants formula for
  one factor. `hasDerivWithinAt_factor` and `factor_zero` show that it solves
  `y' = -λ y + w g`, `y(0) = 0`, and `eq_factor_of_hasDerivAt` shows that it is the only
  solution. `sum_factor_eq_integral` shows that the factors sum to
  `∫₀ᵗ K_α^{(M)}(t - s) g(s) ds`.
* `volterra_expSumKernel_iff_factors` is the variation of constants of Appendix E.1:
  `u^{(M)}(t) = u₀ + ∫₀ᵗ K_α^{(M)}(t - s) f(u^{(M)}(s), s) ds` on `[0, T]` if and only if
  `u^{(M)} = u₀ + ∑_i y_i` for factors with `y_i' = -λ_i y_i + w_i f(u^{(M)}, t)` and
  `y_i(0) = 0`. The manuscript derives the factor equations; the converse direction uses the
  uniqueness of the solution of each linear factor equation.
* `kernel_replacement_error` is the error bound of Appendix E.1, stated for any kernel `K`
  that is integrable on `[0, T]`. Let `u` solve (1.2) and let `u^{(M)}` solve the same
  equation with `K` in place of `K_α`. If both take values in a set where (Lip) holds with
  constant `L`, and `B` bounds `|f(u^{(M)}(s), s)|` on `[0, T]`, then
  `|u^{(M)}(t) - u(t)| ≤ E_α(L T^α) B ‖K_α - K‖_{L¹(0,T)}` for each `t ∈ [0, T]`. The proof
  subtracts the two integral equations and applies Lemma A.1 (`fractional_gronwall`), as in
  `volterra_defect_error`. `kernel_replacement_error_sSup` is the displayed form, with
  `B_M = max_{0 ≤ s ≤ T} |f(u^{(M)}(s), s)|` and the maximum of the error over `[0, T]`.
  `factor_solution_error` specializes the bound to the factor system.
* `tendstoUniformlyOn_of_tendsto_kernel` and `factor_solutions_tendstoUniformlyOn` prove
  the consequence stated in Appendix E.1: if `‖K_α - K_α^{(M)}‖_{L¹(0,T)} → 0`, and one
  Lipschitz constant `L` and one bound `B` on `|f(u^{(M)}(s), s)|` serve for every `M`, then
  the factor solutions converge to `u` uniformly on `[0, T]`. The set on which (Lip) holds
  may depend on `M`.

The states lie in a real normed space `E`, complete wherever the factor equations are used.
The rates and weights are arbitrary real numbers: no result assumes their sign.

Not formalized: the rest of Appendix E reports numerical choices and measurements made outside
Lean, and no result here depends on them. These are the choice of rates and weights (the
geometric Gaussian quadrature of Bayer and Breneis for `α > 1/2`, with rates scaled as
`T^{-1}`, weights as `T^{α-1}` and the zero-rate weight chosen to match the kernel mass
`T^α/Γ(1+α)`; for `α = 1/2`, the geometric kernel of Abi Jaber fitted in `L²(10^{-5}, T)`
because `K_{1/2} ∉ L²(0, T)`), and the measured kernel and time-discretisation errors `e_K`,
`e_h` and `e` of Appendix E.2 and Table 5.
-/

set_option autoImplicit false

open Real Set Finset MeasureTheory Filter Topology

namespace CaputoDiffEq.Multifactor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

/-! ### Factor equations -/

/-- The exponential-sum kernel `K_α^{(M)}(t) = ∑_{i<M} w_i e^{-λ_i t}`. -/
noncomputable def expSumKernel (M : ℕ) (w lam : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ range M, w i * exp (-lam i * t)

/-- `K_α^{(M)}` is continuous, so it is integrable on `[0, T]`. -/
lemma continuous_expSumKernel (M : ℕ) (w lam : ℕ → ℝ) : Continuous (expSumKernel M w lam) := by
  unfold expSumKernel
  fun_prop

/-- The factor `y(t) = w ∫₀ᵗ e^{-λ(t-s)} g(s) ds` with weight `w` and rate `λ`, driven by
`g`. -/
noncomputable def factor (w lam : ℝ) (g : ℝ → E) (t : ℝ) : E :=
  w • ∫ s in (0 : ℝ)..t, exp (-lam * (t - s)) • g s

/-- Each factor starts at zero: `y(0) = 0`. -/
lemma factor_zero (w lam : ℝ) (g : ℝ → E) : factor w lam g 0 = 0 := by
  simp [factor]

/-- `y(t) = w e^{-λt} ∫₀ᵗ e^{λs} g(s) ds`. -/
lemma factor_eq (w lam : ℝ) (g : ℝ → E) (t : ℝ) :
    factor w lam g t = (w * exp (-lam * t)) • ∫ s in (0 : ℝ)..t, exp (lam * s) • g s := by
  have h : ∀ s, exp (-lam * (t - s)) • g s = exp (-lam * t) • (exp (lam * s) • g s) := by
    intro s
    rw [smul_smul, ← exp_add]
    congr 2
    ring
  unfold factor
  simp_rw [h]
  rw [intervalIntegral.integral_smul, smul_smul]

/-- The derivative of `t ↦ ∫₀ᵗ e^{λs} g(s) ds` within `[0, T]` is `e^{λt} g(t)`, for `g`
continuous on `[0, T]`. -/
lemma hasDerivWithinAt_integral_exp_smul [CompleteSpace E] {lam : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun t => ∫ s in (0 : ℝ)..t, exp (lam * s) • g s) (exp (lam * t) • g t)
      (Icc 0 T) t := by
  have hcont : ContinuousOn (fun s => exp (lam * s) • g s) (Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).smul hg
  have hsub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (hcont.mono hsub).intervalIntegrable
    (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hcont t ht)

/-- **Factor equation.** For `g` continuous on `[0, T]`, the factor
`y(t) = w ∫₀ᵗ e^{-λ(t-s)} g(s) ds` satisfies `y' = -λ y + w g` on `[0, T]` (one-sided at the
endpoints). -/
theorem hasDerivWithinAt_factor [CompleteSpace E] {w lam : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (factor w lam g) (-lam • factor w lam g t + w • g t) (Icc 0 T) t := by
  have hF := hasDerivWithinAt_integral_exp_smul (lam := lam) hg ht
  have hc : HasDerivWithinAt (fun t => w * exp (-lam * t)) (w * (exp (-lam * t) * (-lam * 1)))
      (Icc 0 T) t :=
    (((hasDerivAt_id' t).const_mul (-lam)).exp.const_mul w).hasDerivWithinAt
  have hfun : factor w lam g =
      fun t => (w * exp (-lam * t)) • ∫ s in (0 : ℝ)..t, exp (lam * s) • g s := by
    funext t'
    exact factor_eq w lam g t'
  have hval : -lam • factor w lam g t + w • g t =
      (w * exp (-lam * t)) • (exp (lam * t) • g t) +
        (w * (exp (-lam * t) * (-lam * 1))) • ∫ s in (0 : ℝ)..t, exp (lam * s) • g s := by
    have h1 : w * exp (-lam * t) * exp (lam * t) = w := by
      rw [mul_assoc, ← exp_add, show -lam * t + lam * t = 0 by ring, exp_zero, mul_one]
    rw [factor_eq, smul_smul, smul_smul, h1, add_comm]
    congr 2
    ring
  rw [hval, hfun]
  exact hc.smul hF

/-- **Uniqueness of the factor.** If `y` is continuous on `[0, T]`, `y(0) = 0` and
`y' = -λ y + w g` on `(0, T)`, then `y` is the factor `w ∫₀ᵗ e^{-λ(t-s)} g(s) ds`: the
derivative of `e^{λt} y(t)` is `w e^{λt} g(t)`. -/
theorem eq_factor_of_hasDerivAt [CompleteSpace E] {w lam : ℝ} {g y : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)) (hy0 : y 0 = 0)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt y (-lam • y t + w • g t) t) :
    ∀ t ∈ Icc 0 T, y t = factor w lam g t := by
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hexp : Continuous fun s : ℝ => exp (lam * s) := by fun_prop
  have hh : ContinuousOn (fun s => exp (lam * s) • y s) (Icc 0 t) :=
    hexp.continuousOn.smul (hy.mono hsub)
  have hd : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun s => exp (lam * s) • y s) (w • (exp (lam * s) • g s)) s := by
    intro s hs
    have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hc : HasDerivAt (fun s => exp (lam * s)) (exp (lam * s) * (lam * 1)) s :=
      ((hasDerivAt_id' s).const_mul lam).exp
    convert hc.smul (hderiv s hs') using 1
    module
  have hint : IntervalIntegrable (fun s => w • (exp (lam * s) • g s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (hexp.continuousOn.smul (hg.mono hsub)).const_smul w
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hh hd hint
  rw [hy0, smul_zero, sub_zero, intervalIntegral.integral_smul] at hftc
  rw [factor_eq, mul_comm w (exp (-lam * t)), ← smul_smul, hftc, smul_smul, ← exp_add,
    show -lam * t + lam * t = 0 by ring, exp_zero, one_smul]

/-- **Sum of the factors.** For `g` continuous on `[0, t]`,
`∑_{i<M} w_i ∫₀ᵗ e^{-λ_i(t-s)} g(s) ds = ∫₀ᵗ K_α^{(M)}(t - s) g(s) ds`. -/
theorem sum_factor_eq_integral {M : ℕ} {w lam : ℕ → ℝ} {g : ℝ → E} {t : ℝ}
    (hg : ContinuousOn g (uIcc 0 t)) :
    ∑ i ∈ range M, factor (w i) (lam i) g t =
      ∫ s in (0 : ℝ)..t, expSumKernel M w lam (t - s) • g s := by
  have hint : ∀ i ∈ range M, IntervalIntegrable
      (fun s => w i • (exp (-lam i * (t - s)) • g s)) volume 0 t := by
    intro i _
    apply ContinuousOn.intervalIntegrable
    exact ((Continuous.continuousOn (by fun_prop)).smul hg).const_smul (w i)
  calc ∑ i ∈ range M, factor (w i) (lam i) g t =
        ∑ i ∈ range M, ∫ s in (0 : ℝ)..t, w i • (exp (-lam i * (t - s)) • g s) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [factor, intervalIntegral.integral_smul]
    _ = ∫ s in (0 : ℝ)..t, ∑ i ∈ range M, w i • (exp (-lam i * (t - s)) • g s) :=
          (intervalIntegral.integral_finsetSum hint).symm
    _ = ∫ s in (0 : ℝ)..t, expSumKernel M w lam (t - s) • g s := by
          apply intervalIntegral.integral_congr
          intro s _
          simp only [expSumKernel, Finset.sum_smul, smul_smul]

/-- **Variation of constants (Appendix E.1).** Let `s ↦ f(u(s), s)` be continuous on
`[0, T]`. Then `u(t) = u₀ + ∫₀ᵗ K_α^{(M)}(t - s) f(u(s), s) ds` on `[0, T]` if and only if
`u = u₀ + ∑_{i<M} y_i` on `[0, T]` for factors with `y_i(0) = 0` and
`y_i' = -λ_i y_i + w_i f(u(t), t)` on `[0, T]` (one-sided at the endpoints). The factors are
then `y_i(t) = w_i ∫₀ᵗ e^{-λ_i(t-s)} f(u(s), s) ds`. -/
theorem volterra_expSumKernel_iff_factors [CompleteSpace E] {M : ℕ} {w lam : ℕ → ℝ}
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} (hg : ContinuousOn (fun s => f (u s) s) (Icc 0 T)) :
    (∀ t ∈ Icc 0 T, u t = u0 + ∫ s in (0 : ℝ)..t, expSumKernel M w lam (t - s) • f (u s) s) ↔
      ∃ y : ℕ → ℝ → E, (∀ i < M, y i 0 = 0) ∧
        (∀ i < M, ∀ t ∈ Icc 0 T,
          HasDerivWithinAt (y i) (-lam i • y i t + w i • f (u t) t) (Icc 0 T) t) ∧
        ∀ t ∈ Icc 0 T, u t = u0 + ∑ i ∈ range M, y i t := by
  have hsum : ∀ t ∈ Icc 0 T, ∑ i ∈ range M, factor (w i) (lam i) (fun s => f (u s) s) t =
      ∫ s in (0 : ℝ)..t, expSumKernel M w lam (t - s) • f (u s) s := by
    intro t ht
    apply sum_factor_eq_integral
    rw [uIcc_of_le ht.1]
    exact hg.mono (Icc_subset_Icc le_rfl ht.2)
  constructor
  · intro h
    refine ⟨fun i => factor (w i) (lam i) (fun s => f (u s) s), fun i _ => factor_zero _ _ _,
      fun i _ t ht => hasDerivWithinAt_factor hg ht, fun t ht => ?_⟩
    rw [h t ht, hsum t ht]
  · rintro ⟨y, hy0, hy, hu⟩ t ht
    rw [hu t ht, ← hsum t ht]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hiM := Finset.mem_range.mp hi
    exact eq_factor_of_hasDerivAt hg (fun s hs => (hy i hiM s hs).continuousWithinAt)
      (hy0 i hiM)
      (fun s hs => (hy i hiM s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      t ht

/-! ### The error of replacing the kernel -/

/-- `u` solves `u(t) = u₀ + ∫₀ᵗ K(t - s) f(u(s), s) ds` on `[0, T]` for a kernel `K`, with
`u` and `s ↦ f(u(s), s)` continuous on `[0, T]`. For `K = K_α` this is
`IsVolterraSolution`. -/
def IsKernelVolterraSolution (K : ℝ → ℝ) (T : ℝ) (f : E → ℝ → E) (u0 : E) (u : ℝ → E) :
    Prop :=
  ContinuousOn u (Icc 0 T) ∧ ContinuousOn (fun s => f (u s) s) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, u t = u0 + ∫ s in (0 : ℝ)..t, K (t - s) • f (u s) s

/-- `IsVolterraSolution` is `IsKernelVolterraSolution` with the kernel `K_α`. -/
lemma isVolterraSolution_iff_isKernelVolterraSolution {f : E → ℝ → E} {u0 : E} {u : ℝ → E} :
    IsVolterraSolution α T f u0 u ↔ IsKernelVolterraSolution (kernel α) T f u0 u :=
  Iff.rfl

/-- **Kernel replacement error (Appendix E.1).** Let `u` solve the Volterra equation (1.2)
and let `v` solve it with an integrable kernel `K` in place of `K_α`. If `f(·, s)` is
`L`-Lipschitz on a set `D` containing the values of `u` and `v` on `[0, T]` (hypothesis
(Lip)) and `|f(v(s), s)| ≤ B` on `[0, T]`, then on `[0, T]`
`|v(t) - u(t)| ≤ E_α(L T^α) B ‖K_α - K‖_{L¹(0,T)}`. -/
theorem kernel_replacement_error (hα0 : 0 < α) (hα1 : α < 1) {L B : ℝ} (hL : 0 ≤ L)
    {f : E → ℝ → E} {u0 : E} {u v : ℝ → E} {K : ℝ → ℝ} {D : Set E}
    (hu : IsVolterraSolution α T f u0 u) (hK : IntervalIntegrable K volume 0 T)
    (hv : IsKernelVolterraSolution K T f u0 v)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L * ‖x - y‖)
    (huD : ∀ t ∈ Icc 0 T, u t ∈ D) (hvD : ∀ t ∈ Icc 0 T, v t ∈ D)
    (hB : ∀ s ∈ Icc 0 T, ‖f (v s) s‖ ≤ B) :
    ∀ t ∈ Icc 0 T, ‖v t - u t‖ ≤
      mittagLeffler α (L * T ^ α) * B * ∫ s in (0 : ℝ)..T, |kernel α s - K s| := by
  obtain ⟨huc, hguc, hu_eq⟩ := hu
  obtain ⟨hvc, hgvc, hv_eq⟩ := hv
  intro t₀ ht₀
  have hT0 : 0 ≤ T := ht₀.1.trans ht₀.2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t₀ ht₀)
  have hKα : IntervalIntegrable (kernel α) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).div_const (Gamma α)
  set δ := ∫ s in (0 : ℝ)..T, |kernel α s - K s|
  have hδ0 : 0 ≤ δ := intervalIntegral.integral_nonneg hT0 fun s _ => abs_nonneg _
  set e : ℝ → ℝ := fun t => ‖v t - u t‖ with he
  have hec : ContinuousOn e (Icc 0 T) := (hvc.sub huc).norm
  -- The Volterra inequality `e(t) ≤ B δ + L ∫₀ᵗ e(s) K_α(t - s) ds`.
  have hineq : ∀ t ∈ Icc 0 T, e t ≤ B * δ + L * ∫ s in (0 : ℝ)..t, e s * kernel α (t - s) := by
    intro t ht
    have hsub : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    have hsub' : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le hT0]
      exact hsub
    have hKa : IntervalIntegrable (fun s => kernel α (t - s)) volume 0 t :=
      intervalIntegrable_kernel hα0 t 0 t
    have hKt : IntervalIntegrable (fun s => K (t - s)) volume 0 t := by
      have h := (hK.mono_set hsub').comp_sub_left t
      rw [sub_zero, sub_self] at h
      exact h.symm
    have hgu : IntervalIntegrable (fun s => kernel α (t - s) • f (u s) s) volume 0 t :=
      hKa.smul_continuousOn (hguc.mono hsub)
    have hgv : IntervalIntegrable (fun s => K (t - s) • f (v s) s) volume 0 t :=
      hKt.smul_continuousOn (hgvc.mono hsub)
    have hdiff : v t - u t =
        ∫ s in (0 : ℝ)..t, (K (t - s) • f (v s) s - kernel α (t - s) • f (u s) s) := by
      rw [hv_eq t ht, hu_eq t ht, add_sub_add_left_eq_sub, intervalIntegral.integral_sub hgv hgu]
    have hdk : IntervalIntegrable (fun s => |kernel α (t - s) - K (t - s)|) volume 0 t :=
      (hKa.sub hKt).abs
    have hes : IntervalIntegrable (fun s => e s * kernel α (t - s)) volume 0 t :=
      hKa.continuousOn_mul (hec.mono hsub)
    have hshift : ∫ s in (0 : ℝ)..t, |kernel α (t - s) - K (t - s)| =
        ∫ s in (0 : ℝ)..t, |kernel α s - K s| := by
      have h := intervalIntegral.integral_comp_sub_left (fun s => |kernel α s - K s|) t
        (a := 0) (b := t)
      simp only [sub_self, sub_zero] at h
      exact h
    have hmono : ∫ s in (0 : ℝ)..t, |kernel α s - K s| ≤ δ :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun s => abs_nonneg _) (hKα.sub hK).abs
    calc e t = ‖∫ s in (0 : ℝ)..t, (K (t - s) • f (v s) s - kernel α (t - s) • f (u s) s)‖ := by
          rw [he]
          dsimp only
          rw [hdiff]
      _ ≤ ∫ s in (0 : ℝ)..t, ‖K (t - s) • f (v s) s - kernel α (t - s) • f (u s) s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t,
            (|kernel α (t - s) - K (t - s)| * B + L * (e s * kernel α (t - s))) := by
          apply intervalIntegral.integral_mono_on_of_le_Ioo ht.1 (hgv.sub hgu).norm
            ((hdk.mul_const B).add (hes.const_mul L))
          intro s hs
          have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
          have hK0 := kernel_nonneg hα0 (by linarith [hs.2] : 0 ≤ t - s)
          have hsplit : K (t - s) • f (v s) s - kernel α (t - s) • f (u s) s =
              (K (t - s) - kernel α (t - s)) • f (v s) s +
                kernel α (t - s) • (f (v s) s - f (u s) s) := by
            rw [sub_smul, smul_sub]
            abel
          rw [hsplit]
          calc ‖(K (t - s) - kernel α (t - s)) • f (v s) s +
                kernel α (t - s) • (f (v s) s - f (u s) s)‖
              ≤ ‖(K (t - s) - kernel α (t - s)) • f (v s) s‖ +
                  ‖kernel α (t - s) • (f (v s) s - f (u s) s)‖ := norm_add_le _ _
            _ = |kernel α (t - s) - K (t - s)| * ‖f (v s) s‖ +
                  kernel α (t - s) * ‖f (v s) s - f (u s) s‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm,
                  Real.norm_of_nonneg hK0]
            _ ≤ |kernel α (t - s) - K (t - s)| * B + kernel α (t - s) * (L * e s) := by
                gcongr
                · exact hB s hsT
                · exact hlip _ (hvD s hsT) _ (huD s hsT) s hsT
            _ = |kernel α (t - s) - K (t - s)| * B + L * (e s * kernel α (t - s)) := by ring
      _ = (∫ s in (0 : ℝ)..t, |kernel α (t - s) - K (t - s)|) * B +
            L * ∫ s in (0 : ℝ)..t, e s * kernel α (t - s) := by
          rw [intervalIntegral.integral_add (hdk.mul_const B) (hes.const_mul L),
            intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      _ ≤ B * δ + L * ∫ s in (0 : ℝ)..t, e s * kernel α (t - s) := by
          rw [hshift, mul_comm _ B]
          gcongr
  have hgron := fractional_gronwall hα0 hα1 (u := e) (a := fun _ => B * δ) (g := fun _ => L)
    hec (fun t _ => norm_nonneg _) monotoneOn_const (fun _ _ => mul_nonneg hB0 hδ0)
    monotoneOn_const (fun _ _ => hL) hineq
  have hEle : mittagLeffler α (L * t₀ ^ α) ≤ mittagLeffler α (L * T ^ α) :=
    mittagLeffler_le_mittagLeffler hα0 (mul_nonneg hL (rpow_nonneg ht₀.1 α))
      (mul_le_mul_of_nonneg_left (rpow_le_rpow ht₀.1 ht₀.2 hα0.le) hL)
  calc ‖v t₀ - u t₀‖ = e t₀ := rfl
    _ ≤ B * δ * mittagLeffler α (L * t₀ ^ α) := hgron t₀ ht₀
    _ ≤ B * δ * mittagLeffler α (L * T ^ α) :=
        mul_le_mul_of_nonneg_left hEle (mul_nonneg hB0 hδ0)
    _ = mittagLeffler α (L * T ^ α) * B * δ := by ring

/-- **Kernel replacement error, as displayed in Appendix E.1.** With
`B_M = max_{0 ≤ s ≤ T} |f(v(s), s)|`,
`max_{0 ≤ t ≤ T} |v(t) - u(t)| ≤ E_α(L T^α) B_M ‖K_α - K‖_{L¹(0,T)}`. The maxima are written
as suprema over `[0, T]`; they are attained because the functions are continuous there. -/
theorem kernel_replacement_error_sSup (hα0 : 0 < α) (hα1 : α < 1) {L : ℝ} (hL : 0 ≤ L)
    {f : E → ℝ → E} {u0 : E} {u v : ℝ → E} {K : ℝ → ℝ} {D : Set E}
    (hu : IsVolterraSolution α T f u0 u) (hK : IntervalIntegrable K volume 0 T)
    (hv : IsKernelVolterraSolution K T f u0 v)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L * ‖x - y‖)
    (huD : ∀ t ∈ Icc 0 T, u t ∈ D) (hvD : ∀ t ∈ Icc 0 T, v t ∈ D) :
    sSup ((fun t => ‖v t - u t‖) '' Icc 0 T) ≤
      mittagLeffler α (L * T ^ α) * sSup ((fun s => ‖f (v s) s‖) '' Icc 0 T) *
        ∫ s in (0 : ℝ)..T, |kernel α s - K s| := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Set.Icc_eq_empty (not_le.mpr hT)]
  have hbdd : BddAbove ((fun s => ‖f (v s) s‖) '' Icc 0 T) :=
    isCompact_Icc.bddAbove_image hv.2.1.norm
  apply csSup_le ((Set.nonempty_Icc.mpr hT).image _)
  rintro _ ⟨t, ht, rfl⟩
  exact kernel_replacement_error hα0 hα1 hL hu hK hv hlip huD hvD
    (fun s hs => le_csSup hbdd ⟨s, hs, rfl⟩) t ht

/-- The factor system defines a solution of the Volterra equation with kernel
`K_α^{(M)}`: if `v = u₀ + ∑_{i<M} y_i` on `[0, T]` with `y_i(0) = 0` and
`y_i' = -λ_i y_i + w_i f(v(t), t)` on `[0, T]`, and `s ↦ f(v(s), s)` is continuous on
`[0, T]`, then `v` solves `v(t) = u₀ + ∫₀ᵗ K_α^{(M)}(t - s) f(v(s), s) ds`. -/
theorem isKernelVolterraSolution_of_factors [CompleteSpace E] {M : ℕ} {w lam : ℕ → ℝ}
    {f : E → ℝ → E} {u0 : E} {v : ℝ → E} {y : ℕ → ℝ → E}
    (hgv : ContinuousOn (fun s => f (v s) s) (Icc 0 T)) (hy0 : ∀ i < M, y i 0 = 0)
    (hy : ∀ i < M, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (y i) (-lam i • y i t + w i • f (v t) t) (Icc 0 T) t)
    (hvy : ∀ t ∈ Icc 0 T, v t = u0 + ∑ i ∈ range M, y i t) :
    IsKernelVolterraSolution (expSumKernel M w lam) T f u0 v := by
  refine ⟨?_, hgv, (volterra_expSumKernel_iff_factors hgv).mpr ⟨y, hy0, hy, hvy⟩⟩
  have hc : ContinuousOn (fun t => u0 + ∑ i ∈ range M, y i t) (Icc 0 T) :=
    continuousOn_const.add (continuousOn_finsetSum _ fun i hi t ht =>
      (hy i (Finset.mem_range.mp hi) t ht).continuousWithinAt)
  exact hc.congr hvy

/-- **Error of the factor solution (Appendix E.1).** The bound of `kernel_replacement_error`
for the solution `u^{(M)} = u₀ + ∑_{i<M} y_i` of the factor system:
`|u^{(M)}(t) - u(t)| ≤ E_α(L T^α) B ‖K_α - K_α^{(M)}‖_{L¹(0,T)}` on `[0, T]`. -/
theorem factor_solution_error [CompleteSpace E] (hα0 : 0 < α) (hα1 : α < 1) {L B : ℝ}
    (hL : 0 ≤ L) {M : ℕ} {w lam : ℕ → ℝ} {f : E → ℝ → E} {u0 : E} {u v : ℝ → E}
    {y : ℕ → ℝ → E} {D : Set E} (hu : IsVolterraSolution α T f u0 u)
    (hgv : ContinuousOn (fun s => f (v s) s) (Icc 0 T)) (hy0 : ∀ i < M, y i 0 = 0)
    (hy : ∀ i < M, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (y i) (-lam i • y i t + w i • f (v t) t) (Icc 0 T) t)
    (hvy : ∀ t ∈ Icc 0 T, v t = u0 + ∑ i ∈ range M, y i t)
    (hlip : ∀ x ∈ D, ∀ z ∈ D, ∀ s ∈ Icc 0 T, ‖f x s - f z s‖ ≤ L * ‖x - z‖)
    (huD : ∀ t ∈ Icc 0 T, u t ∈ D) (hvD : ∀ t ∈ Icc 0 T, v t ∈ D)
    (hB : ∀ s ∈ Icc 0 T, ‖f (v s) s‖ ≤ B) :
    ∀ t ∈ Icc 0 T, ‖v t - u t‖ ≤
      mittagLeffler α (L * T ^ α) * B * ∫ s in (0 : ℝ)..T, |kernel α s - expSumKernel M w lam s| :=
  kernel_replacement_error hα0 hα1 hL hu ((continuous_expSumKernel M w lam).intervalIntegrable 0 T)
    (isKernelVolterraSolution_of_factors hgv hy0 hy hvy) hlip huD hvD hB

/-! ### Convergence of the factor solutions -/

/-- **Convergence under `L¹` convergence of the kernels (Appendix E.1).** Let `u` solve (1.2)
and, for each index `n`, let `v n` solve the Volterra equation with an integrable kernel
`K n`. Suppose that `f(·, s)` is `L`-Lipschitz on a set `D n` containing the values of `u` and
`v n`, and that `|f(v n (s), s)| ≤ B`, with `L` and `B` independent of `n`. If
`‖K_α - K n‖_{L¹(0,T)} → 0`, then `v n → u` uniformly on `[0, T]`. -/
theorem tendstoUniformlyOn_of_tendsto_kernel {ι : Type*} {l : Filter ι} (hα0 : 0 < α)
    (hα1 : α < 1) {L B : ℝ} (hL : 0 ≤ L) {f : E → ℝ → E} {u0 : E} {u : ℝ → E}
    {K : ι → ℝ → ℝ} {v : ι → ℝ → E} {D : ι → Set E} (hu : IsVolterraSolution α T f u0 u)
    (hK : ∀ n, IntervalIntegrable (K n) volume 0 T)
    (hv : ∀ n, IsKernelVolterraSolution (K n) T f u0 (v n))
    (hlip : ∀ n, ∀ x ∈ D n, ∀ y ∈ D n, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L * ‖x - y‖)
    (huD : ∀ n, ∀ t ∈ Icc 0 T, u t ∈ D n) (hvD : ∀ n, ∀ t ∈ Icc 0 T, v n t ∈ D n)
    (hB : ∀ n, ∀ s ∈ Icc 0 T, ‖f (v n s) s‖ ≤ B)
    (hconv : Tendsto (fun n => ∫ s in (0 : ℝ)..T, |kernel α s - K n s|) l (𝓝 0)) :
    TendstoUniformlyOn v u l (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim := hconv.const_mul (mittagLeffler α (L * T ^ α) * B)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_comm, dist_eq_norm]
  exact (kernel_replacement_error hα0 hα1 hL hu (hK n) (hv n) (hlip n) (huD n) (hvD n) (hB n)
    t ht).trans_lt hn

/-- **Convergence of the factor solutions (Appendix E.1).** For each `M`, let
`u^{(M)} = u₀ + ∑_{i<M} y_{M,i}` solve the factor system with weights `w_{M,i}` and rates
`λ_{M,i}`. Suppose that `f(·, s)` is `L`-Lipschitz on a set `D_M` containing the values of
`u` and `u^{(M)}` and that `|f(u^{(M)}(s), s)| ≤ B`, with `L` and `B` independent of `M`. If
`‖K_α - K_α^{(M)}‖_{L¹(0,T)} → 0` as `M → ∞`, then `u^{(M)} → u` uniformly on `[0, T]`. -/
theorem factor_solutions_tendstoUniformlyOn [CompleteSpace E] (hα0 : 0 < α) (hα1 : α < 1)
    {L B : ℝ} (hL : 0 ≤ L) {w lam : ℕ → ℕ → ℝ} {f : E → ℝ → E} {u0 : E} {u : ℝ → E}
    {v : ℕ → ℝ → E} {y : ℕ → ℕ → ℝ → E} {D : ℕ → Set E}
    (hu : IsVolterraSolution α T f u0 u)
    (hgv : ∀ M, ContinuousOn (fun s => f (v M s) s) (Icc 0 T))
    (hy0 : ∀ M, ∀ i < M, y M i 0 = 0)
    (hy : ∀ M, ∀ i < M, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (y M i) (-lam M i • y M i t + w M i • f (v M t) t) (Icc 0 T) t)
    (hvy : ∀ M, ∀ t ∈ Icc 0 T, v M t = u0 + ∑ i ∈ range M, y M i t)
    (hlip : ∀ M, ∀ x ∈ D M, ∀ z ∈ D M, ∀ s ∈ Icc 0 T, ‖f x s - f z s‖ ≤ L * ‖x - z‖)
    (huD : ∀ M, ∀ t ∈ Icc 0 T, u t ∈ D M) (hvD : ∀ M, ∀ t ∈ Icc 0 T, v M t ∈ D M)
    (hB : ∀ M, ∀ s ∈ Icc 0 T, ‖f (v M s) s‖ ≤ B)
    (hconv : Tendsto (fun M => ∫ s in (0 : ℝ)..T, |kernel α s - expSumKernel M (w M) (lam M) s|)
      atTop (𝓝 0)) :
    TendstoUniformlyOn v u atTop (Icc 0 T) :=
  tendstoUniformlyOn_of_tendsto_kernel hα0 hα1 hL hu
    (fun M => (continuous_expSumKernel M (w M) (lam M)).intervalIntegrable 0 T)
    (fun M => isKernelVolterraSolution_of_factors (hgv M) (hy0 M) (hy M) (hvy M)) hlip huD hvD
    hB hconv

end CaputoDiffEq.Multifactor
