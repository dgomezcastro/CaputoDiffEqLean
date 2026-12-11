import CaputoDiffEq.Consistency

/-!
# Regularity of the solution (Section 2)

* `RegularityHyp` is the hypothesis of Theorem 2.2 near the graph of `u`.
* `SolutionRegularity m α T u` is hypothesis (Sol_m) of the manuscript: `u ∈ C^m((0, T])`
  and `‖u^{(j)}(t)‖ ≤ C t^{α-j}` for `1 ≤ j ≤ m`. The regularity of the exact solution
  enters every result that needs it through this hypothesis.
* `C1NearGraph T f u` says that `f` is `C¹` on an open set containing the graph of `u`.
* `regularity` is Theorem 2.2, which the manuscript cites from Brunner, Pedas and
  Vainikko: under `RegularityHyp m` the solution satisfies (Sol_m). It is an axiom, since we
  trust the published result and do not prove it. It records how (Sol_m) is obtained, and no
  proof in the library uses it.
* `weighted_derivative_bound` proves the final estimate of Lemma 2.3,
  `|u'(t)| ≤ C_θ K_α(t)`. For `0 < t < T` the integral is split at `σ = (1 - θ)t`; the
  derivative falls on the kernel on `[0, σ]` and on `g` on `[σ, t]`
  (`hasDerivAt_integral_kernel_smul_split`), and the weighted norm of `u'`, finite by
  (Sol_1), is absorbed into the left-hand side.
* `initial_asymptotics` proves Lemma 2.6: `u'(t)/K_α(t) → f(u₀, 0)` and
  `t^{1-α} g'(t) → ∂f/∂u(u₀, 0) f(u₀, 0) / Γ(α)` as `t → 0⁺`.

Both lemmas assume that `f` is `C¹` near the graph of `u` and that `u` satisfies (Sol_1).
The states lie in a finite-dimensional space, as in the manuscript.
-/

open Real Set Filter Topology Metric

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The hypotheses of Theorem 2.2 near the graph of `u`. On an open set containing the
graph `{(u(t), t) : 0 ≤ t ≤ T}`, `f` is `C^m` and its derivatives of order at most `m` are
locally Lipschitz. This holds, for example, if `f` is `C^{m+1}` near the graph. -/
def RegularityHyp (m : ℕ) (T : ℝ) (f : E → ℝ → E) (u : ℝ → E) : Prop :=
  ∃ O : Set (E × ℝ), IsOpen O ∧ (∀ t ∈ Icc 0 T, (u t, t) ∈ O) ∧
    ContDiffOn ℝ m (Function.uncurry f) O ∧
    ∀ j ≤ m, LocallyLipschitzOn O (iteratedFDeriv ℝ j (Function.uncurry f))

/-- Hypothesis (Sol_m) of the manuscript: the conclusion of Theorem 2.2, used as a hypothesis.
On `(0, T]`, `u` is `C^m` and `‖u^{(j)}(t)‖ ≤ C t^{α-j}` for `1 ≤ j ≤ m`. Results that need the
regularity of the exact solution assume this instead of invoking Theorem 2.2, so they hold
whenever this regularity is known; Theorem 2.2 (`regularity`) is one way to obtain it. -/
def SolutionRegularity (m : ℕ) (α T : ℝ) (u : ℝ → E) : Prop :=
  ContDiffOn ℝ m u (Ioc 0 T) ∧
    ∃ C : ℝ, ∀ j, 1 ≤ j → j ≤ m → ∀ t ∈ Ioc 0 T,
      ‖iteratedDerivWithin j u (Ioc 0 T) t‖ ≤ C * t ^ (α - j)

/-- `f` is `C¹` on an open set containing the graph `{(u(t), t) : 0 ≤ t ≤ T}`. -/
def C1NearGraph (T : ℝ) (f : E → ℝ → E) (u : ℝ → E) : Prop :=
  ∃ O : Set (E × ℝ), IsOpen O ∧ (∀ t ∈ Icc 0 T, (u t, t) ∈ O) ∧
    ContDiffOn ℝ 1 (Function.uncurry f) O

section SplitDerivative

open MeasureTheory

/-- `∫₀ᶜ K_α(v) dv = K_{α+1}(c)`. -/
theorem integral_kernel_eq_kernelInt {α : ℝ} (hα : 0 < α) (c : ℝ) :
    ∫ v in (0 : ℝ)..c, kernel α v = kernelInt α c := by
  have h := integral_kernel hα 0 c c
  rw [intervalIntegral.integral_comp_sub_left (fun v => kernel α v) c] at h
  simpa [kernelInt_zero hα] using h

/-- `v ↦ K_α(v)` is integrable on every interval. -/
theorem intervalIntegrable_kernel_self {α : ℝ} (hα : 0 < α) (a b : ℝ) :
    IntervalIntegrable (fun v => kernel α v) volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).div_const (Gamma α)

/-- At `r > 0`, the derivative of `K_α` is `(α - 1) r^{α-2} / Γ(α)`. -/
theorem hasDerivAt_kernel_of_pos {α r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => kernel α x) ((α - 1) * r ^ (α - 2) / Gamma α) r := by
  have h := (hasDerivAt_rpow_const (p := α - 1) (Or.inl hr.ne')).div_const (Gamma α)
  have e : α - 1 - 1 = α - 2 := by ring
  rw [e] at h
  exact h

/-- For `0 ≤ v < 1` and `0 ≤ σ ≤ τ`, the point `s = τ - (τ - σ) v` satisfies
`(1 - v) s^{α-1} ≤ τ^{α-1}`. -/
theorem one_sub_mul_rpow_sub_le {α τ σ v : ℝ} (hα0 : 0 < α) (hτ : 0 < τ) (hσ0 : 0 ≤ σ)
    (hστ : σ ≤ τ) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    (1 - v) * (τ - (τ - σ) * v) ^ (α - 1) ≤ τ ^ (α - 1) := by
  set s := τ - (τ - σ) * v with hs
  have hs_ge : (1 - v) * τ ≤ s := by nlinarith
  have hs_le : s ≤ τ := by nlinarith
  have hs_pos : 0 < s := lt_of_lt_of_le (mul_pos (by linarith) hτ) hs_ge
  have h1 : 1 - v ≤ s / τ := by rw [le_div_iff₀ hτ]; linarith
  calc (1 - v) * s ^ (α - 1) ≤ (s / τ) * s ^ (α - 1) :=
        mul_le_mul_of_nonneg_right h1 (rpow_nonneg hs_pos.le _)
    _ = s ^ α / τ := by rw [rpow_sub_one hs_pos.ne']; field_simp
    _ ≤ τ ^ α / τ := div_le_div_of_nonneg_right (rpow_le_rpow hs_pos.le hs_le hα0.le) hτ.le
    _ = τ ^ (α - 1) := by rw [rpow_sub_one hτ.ne']

/-- `K_{α+1}(θ t) K_α(T) ≤ K_{α+1}(θ T) K_α(t)` for `0 < t ≤ T`: the ratio
`K_{α+1}(θ t)/K_α(t) = θ^α t / α` increases with `t`. -/
theorem kernelInt_mul_kernel_le {α θ t T : ℝ} (hα0 : 0 < α) (hθ : 0 ≤ θ) (ht : 0 < t)
    (htT : t ≤ T) :
    kernelInt α (θ * t) * kernel α T ≤ kernelInt α (θ * T) * kernel α t := by
  have hT : 0 < T := ht.trans_le htT
  simp only [kernelInt, kernel]
  rw [mul_rpow hθ ht.le, mul_rpow hθ hT.le]
  have e1 : t ^ α = t ^ (α - 1) * t := by rw [rpow_sub_one ht.ne']; field_simp
  have e2 : T ^ α = T ^ (α - 1) * T := by rw [rpow_sub_one hT.ne']; field_simp
  rw [e1, e2]
  have hG1 := Gamma_pos_of_pos (by linarith : 0 < α + 1)
  have hG := Gamma_pos_of_pos hα0
  rw [div_mul_div_comm, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : 0 ≤ θ ^ α * t ^ (α - 1) * T ^ (α - 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left htT this]

/-- Splitting `∫₀^τ K_α(τ - s) g(s) ds` at `σ` and rescaling the piece on `[σ, τ]` to `[0, 1]`:
`∫_σ^τ K_α(τ - s) g(s) ds = (τ - σ)^α ∫₀¹ K_α(v) g(τ - (τ - σ) v) dv`. -/
theorem integral_kernel_smul_eq_split {α T : ℝ} (hα0 : 0 < α) {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) {τ σ : ℝ} (hσ0 : 0 ≤ σ) (hστ : σ < τ) (hτT : τ ≤ T) :
    ∫ s in (0 : ℝ)..τ, kernel α (τ - s) • g s =
      (∫ s in (0 : ℝ)..σ, kernel α (τ - s) • g s) +
        (τ - σ) ^ α • ∫ v in (0 : ℝ)..1, kernel α v • g (τ - (τ - σ) * v) := by
  have hc : 0 < τ - σ := sub_pos.2 hστ
  have hint : ∀ a b, 0 ≤ a → a ≤ b → b ≤ τ →
      IntervalIntegrable (fun s => kernel α (τ - s) • g s) volume a b := by
    intro a b ha hab hb
    apply (intervalIntegrable_kernel hα0 τ a b).smul_continuousOn
    apply hg.mono
    rw [uIcc_of_le hab]
    exact Icc_subset_Icc ha (hb.trans hτT)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 σ le_rfl hσ0 hστ.le)
    (hint σ τ hσ0 hστ.le le_rfl)]
  congr 1
  have h1 : ∫ v in (0 : ℝ)..1, kernel α v • g (τ - (τ - σ) * v) =
      ∫ v in (0 : ℝ)..1, (τ - σ) ^ (1 - α) • (kernel α ((τ - σ) * v) • g (τ - (τ - σ) * v)) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    simp only [smul_smul]
    congr 1
    simp only [kernel]
    rw [mul_rpow hc.le hv.1]
    have : (τ - σ) ^ (1 - α) * (τ - σ) ^ (α - 1) = 1 := by
      rw [← rpow_add hc]; simp
    calc v ^ (α - 1) / Gamma α
        = ((τ - σ) ^ (1 - α) * (τ - σ) ^ (α - 1)) * v ^ (α - 1) / Gamma α := by
          rw [this, one_mul]
      _ = _ := by ring
  have h2 : ∫ x in (0 : ℝ)..(τ - σ), kernel α x • g (τ - x) =
      ∫ s in σ..τ, kernel α (τ - s) • g s := by
    have := intervalIntegral.integral_comp_sub_left (fun s => kernel α (τ - s) • g s)
      (a := 0) (b := τ - σ) τ
    simp only [sub_sub_cancel, sub_zero] at this
    exact this
  rw [h1, intervalIntegral.integral_smul,
    intervalIntegral.integral_comp_mul_left (fun x => kernel α x • g (τ - x)) hc.ne']
  simp only [mul_zero, mul_one]
  rw [h2, smul_smul, smul_smul]
  have : (τ - σ) ^ α * (τ - σ) ^ (1 - α) * (τ - σ)⁻¹ = 1 := by
    rw [← rpow_add hc]
    simp [hc.ne']
  rw [this, one_smul]

/-- If `‖F(v)‖ ≤ K_α(v) M` for almost every `v ∈ (0, 1]`, then
`‖∫₀¹ F(v) dv‖ ≤ K_{α+1}(1) M`. -/
theorem norm_integral_le_kernelInt_one_mul {α : ℝ} (hα0 : 0 < α) {F : ℝ → E} {M : ℝ}
    (hb : ∀ᵐ v ∂volume, v ∈ Ioc (0 : ℝ) 1 → ‖F v‖ ≤ kernel α v * M) :
    ‖∫ v in (0 : ℝ)..1, F v‖ ≤ kernelInt α 1 * M := by
  calc ‖∫ v in (0 : ℝ)..1, F v‖ ≤ ∫ v in (0 : ℝ)..1, kernel α v * M :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one hb
          ((intervalIntegrable_kernel_self hα0 0 1).mul_const M)
    _ = kernelInt α 1 * M := by
        rw [intervalIntegral.integral_mul_const, integral_kernel_eq_kernelInt hα0]

/-- The kernel-side term of the split derivative:
`‖∫₀^σ K_α'(t - s) g(s) ds‖ ≤ M (K_α(t - σ) - K_α(t))` when `‖g‖ ≤ M` on `[0, σ]`. -/
theorem norm_integral_deriv_kernel_smul_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {g : ℝ → E}
    {M t σ : ℝ} (hσ0 : 0 ≤ σ) (hσt : σ < t) (hgM : ∀ s ∈ Icc 0 σ, ‖g s‖ ≤ M) :
    ‖∫ s in (0 : ℝ)..σ, ((α - 1) * (t - s) ^ (α - 2) / Gamma α) • g s‖ ≤
      M * (kernel α (t - σ) - kernel α t) := by
  have hcont : ContinuousOn (fun s => (1 - α) * (t - s) ^ (α - 2) / Gamma α) (uIcc 0 σ) := by
    rw [uIcc_of_le hσ0]
    intro s hs
    have hpos : 0 < t - s := by linarith [hs.2]
    have h1 : ContinuousAt (fun s : ℝ => t - s) s :=
      (continuous_const.sub continuous_id).continuousAt
    exact ((continuousAt_const.mul (h1.rpow_const (p := α - 2)
      (Or.inl hpos.ne'))).div_const (Gamma α)).continuousWithinAt
  have hderiv : ∀ s ∈ uIcc 0 σ, HasDerivAt (fun s => kernel α (t - s))
      ((1 - α) * (t - s) ^ (α - 2) / Gamma α) s := by
    intro s hs
    rw [uIcc_of_le hσ0] at hs
    have := (hasDerivAt_kernel_of_pos (α := α) (by linarith [hs.2] : 0 < t - s)).comp s
      ((hasDerivAt_id' s).const_sub t)
    exact this.congr_deriv (by ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  calc ‖∫ s in (0 : ℝ)..σ, ((α - 1) * (t - s) ^ (α - 2) / Gamma α) • g s‖
      ≤ ∫ s in (0 : ℝ)..σ, (1 - α) * (t - s) ^ (α - 2) / Gamma α * M := by
        apply intervalIntegral.norm_integral_le_of_norm_le hσ0
        · refine Eventually.of_forall (fun s hs => ?_)
          rw [norm_smul, Real.norm_eq_abs]
          have hpos : 0 < t - s := by linarith [hs.2]
          have : |(α - 1) * (t - s) ^ (α - 2) / Gamma α| =
              (1 - α) * (t - s) ^ (α - 2) / Gamma α := by
            rw [abs_div, abs_mul, abs_of_pos (Gamma_pos_of_pos hα0),
              abs_of_neg (by linarith : α - 1 < 0), abs_of_pos (rpow_pos_of_pos hpos _), neg_sub]
          rw [this]
          exact mul_le_mul_of_nonneg_left (hgM s ⟨hs.1.le, hs.2⟩)
            (div_nonneg (mul_nonneg (by linarith) (rpow_nonneg hpos.le _))
              (Gamma_pos_of_pos hα0).le)
        · exact hcont.intervalIntegrable.mul_const M
    _ = M * (kernel α (t - σ) - kernel α t) := by
        rw [intervalIntegral.integral_mul_const, hFTC]; simp; ring

/-- Pointwise bound for the `g'` term of the split derivative. For `0 < v < 1` and
`0 ≤ σ ≤ τ < T`, let `s = τ - (τ - σ) v`. If `‖g'(s)‖ ≤ B s^{α-1}` on `(0, T)`, then
`‖K_α(v) (1 - v) g'(s)‖ ≤ K_α(v) B τ^{α-1}`. -/
theorem norm_kernel_mul_deriv_le {α T : ℝ} (hα0 : 0 < α) {g : ℝ → E} {B τ σ v : ℝ}
    (hB0 : 0 ≤ B) (hgB : ∀ s ∈ Ioo 0 T, ‖deriv g s‖ ≤ B * s ^ (α - 1)) (hτ : 0 < τ)
    (hτT : τ < T) (hσ0 : 0 ≤ σ) (hστ : σ ≤ τ) (hv0 : 0 < v) (hv1 : v < 1) :
    ‖(kernel α v * (1 - v)) • deriv g (τ - (τ - σ) * v)‖ ≤ kernel α v * (B * τ ^ (α - 1)) := by
  have hs_ge : (1 - v) * τ ≤ τ - (τ - σ) * v := by nlinarith [mul_nonneg hσ0 hv0.le]
  have hs_pos : 0 < τ - (τ - σ) * v := lt_of_lt_of_le (mul_pos (by linarith) hτ) hs_ge
  have hs_lt : τ - (τ - σ) * v < T := by nlinarith [mul_nonneg (sub_nonneg.2 hστ) hv0.le]
  have hk : 0 ≤ kernel α v := kernel_nonneg hα0 hv0.le
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (by linarith))]
  calc kernel α v * (1 - v) * ‖deriv g (τ - (τ - σ) * v)‖
      ≤ kernel α v * (1 - v) * (B * (τ - (τ - σ) * v) ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left (hgB _ ⟨hs_pos, hs_lt⟩) (mul_nonneg hk (by linarith))
    _ = kernel α v * (B * ((1 - v) * (τ - (τ - σ) * v) ^ (α - 1))) := by ring
    _ ≤ kernel α v * (B * τ ^ (α - 1)) := by
        apply mul_le_mul_of_nonneg_left _ hk
        exact mul_le_mul_of_nonneg_left (one_sub_mul_rpow_sub_le hα0 hτ hσ0 hστ hv0.le hv1) hB0

/-- The `g'` term of the split derivative:
`‖∫₀¹ K_α(v) (1 - v) g'(τ - (τ - σ) v) dv‖ ≤ K_{α+1}(1) B τ^{α-1}`. -/
theorem norm_integral_kernel_mul_deriv_le {α T : ℝ} (hα0 : 0 < α) {g : ℝ → E} {B τ σ : ℝ}
    (hB0 : 0 ≤ B) (hgB : ∀ s ∈ Ioo 0 T, ‖deriv g s‖ ≤ B * s ^ (α - 1)) (hτ : 0 < τ)
    (hτT : τ < T) (hσ0 : 0 ≤ σ) (hστ : σ ≤ τ) :
    ‖∫ v in (0 : ℝ)..1, (kernel α v * (1 - v)) • deriv g (τ - (τ - σ) * v)‖ ≤
      kernelInt α 1 * (B * τ ^ (α - 1)) := by
  apply norm_integral_le_kernelInt_one_mul hα0
  have hae1 : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [hae1] with v hv1 hv
  exact norm_kernel_mul_deriv_le hα0 hB0 hgB hτ hτT hσ0 hστ hv.1 (lt_of_le_of_ne hv.2 hv1)

variable [CompleteSpace E]

/-- Derivative of the Riemann–Liouville integral `t ↦ ∫₀ᵗ K_α(t - s) g(s) ds`, split at
`0 ≤ σ < t`. On `[0, σ]` the derivative falls on the kernel. On `[σ, t]`, after rescaling to
`[0, 1]` as in `integral_kernel_smul_eq_split`, it falls on the factor `(t - σ)^α` and on `g`.
The hypothesis `‖g'(s)‖ ≤ B s^{α-1}` on `(0, T)` lets the derivative pass under the integral. -/
theorem hasDerivAt_integral_kernel_smul_split {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {g : ℝ → E} {B : ℝ} (hg : ContinuousOn g (Icc 0 T))
    (hgd : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ g s)
    (hgB : ∀ s ∈ Ioo 0 T, ‖deriv g s‖ ≤ B * s ^ (α - 1))
    {t σ : ℝ} (htT : t < T) (hσ0 : 0 ≤ σ) (hσt : σ < t) :
    HasDerivAt (fun τ => ∫ s in (0 : ℝ)..τ, kernel α (τ - s) • g s)
      ((∫ s in (0 : ℝ)..σ, ((α - 1) * (t - s) ^ (α - 2) / Gamma α) • g s) +
        ((α * (t - σ) ^ (α - 1)) • (∫ v in (0 : ℝ)..1, kernel α v • g (t - (t - σ) * v)) +
        (t - σ) ^ α • ∫ v in (0 : ℝ)..1, (kernel α v * (1 - v)) • deriv g (t - (t - σ) * v)))
      t := by
  have ht0 : 0 < t := hσ0.trans_lt hσt
  have hc : 0 < t - σ := sub_pos.2 hσt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set ε := min ((t - σ) / 2) ((T - t) / 2) with hε
  have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ (t - σ) / 2 := min_le_left _ _
  have hε2 : ε ≤ (T - t) / 2 := min_le_right _ _
  set N := Ioo (t - ε) (t + ε) with hN
  have hNmem : N ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hNσ : ∀ τ ∈ N, (t - σ) / 2 < τ - σ := fun τ hτ => by linarith [hτ.1]
  have hNT : ∀ τ ∈ N, τ < T := fun τ hτ => by linarith [hτ.2]
  have hNt : ∀ τ ∈ N, t / 2 < τ := fun τ hτ => by linarith [hτ.1]
  have hσT : σ ≤ T := by linarith
  -- the piece on `[0, σ]`
  have hΦ₁ : HasDerivAt (fun τ => ∫ s in (0 : ℝ)..σ, kernel α (τ - s) • g s)
      (∫ s in (0 : ℝ)..σ, ((α - 1) * (t - s) ^ (α - 2) / Gamma α) • g s) t := by
    have hcont : ∀ τ ∈ N, ContinuousOn (fun s => kernel α (τ - s) • g s) (uIcc 0 σ) := by
      intro τ hτ
      rw [uIcc_of_le hσ0]
      apply ContinuousOn.smul
      · intro s hs
        have hpos : 0 < τ - s := by linarith [hNσ τ hτ, hs.2]
        have h1 : ContinuousAt (fun s : ℝ => τ - s) s :=
          (continuous_const.sub continuous_id).continuousAt
        exact ((h1.rpow_const (p := α - 1) (Or.inl hpos.ne')).div_const
          (Gamma α)).continuousWithinAt
      · exact hg.mono (Icc_subset_Icc le_rfl hσT)
    have hcont' : ContinuousOn (fun s => ((α - 1) * (t - s) ^ (α - 2) / Gamma α) • g s)
        (uIcc 0 σ) := by
      rw [uIcc_of_le hσ0]
      apply ContinuousOn.smul
      · intro s hs
        have hpos : 0 < t - s := by linarith [hs.2]
        have h1 : ContinuousAt (fun s : ℝ => t - s) s :=
          (continuous_const.sub continuous_id).continuousAt
        exact ((continuousAt_const.mul (h1.rpow_const (p := α - 2)
          (Or.inl hpos.ne'))).div_const (Gamma α)).continuousWithinAt
      · exact hg.mono (Icc_subset_Icc le_rfl hσT)
    have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun τ s => kernel α (τ - s) • g s)
      (F' := fun τ s => ((α - 1) * (τ - s) ^ (α - 2) / Gamma α) • g s)
      (bound := fun _ => (1 - α) * ((t - σ) / 2) ^ (α - 2) / Gamma α * M)
      (x₀ := t) (a := 0) (b := σ) hNmem ?_ ?_ ?_ ?_ ?_ ?_
    · exact key.2
    · filter_upwards [hNmem] with τ hτ
      exact (hcont τ hτ).intervalIntegrable.def'.aestronglyMeasurable
    · exact (hcont t (mem_of_mem_nhds hNmem)).intervalIntegrable
    · exact hcont'.intervalIntegrable.def'.aestronglyMeasurable
    · refine Eventually.of_forall (fun s hs τ hτ => ?_)
      rw [uIoc_of_le hσ0] at hs
      have hτs : (t - σ) / 2 < τ - s := by linarith [hNσ τ hτ, hs.2]
      have hpos : 0 < (t - σ) / 2 := by linarith
      rw [norm_smul, Real.norm_eq_abs]
      have hG := Gamma_pos_of_pos hα0
      have h1 : |(α - 1) * (τ - s) ^ (α - 2) / Gamma α| ≤
          (1 - α) * ((t - σ) / 2) ^ (α - 2) / Gamma α := by
        rw [abs_div, abs_mul, abs_of_pos hG, abs_of_neg (by linarith : α - 1 < 0),
          abs_of_pos (rpow_pos_of_pos (by linarith) _)]
        apply div_le_div_of_nonneg_right _ hG.le
        rw [neg_sub]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact rpow_le_rpow_of_nonpos hpos hτs.le (by linarith)
      exact mul_le_mul h1 (hM s ⟨hs.1.le, hs.2.trans hσT⟩) (norm_nonneg _)
        (div_nonneg (mul_nonneg (by linarith) (rpow_nonneg hpos.le _)) hG.le)
    · exact intervalIntegrable_const
    · refine Eventually.of_forall (fun s hs τ hτ => ?_)
      rw [uIoc_of_le hσ0] at hs
      have hτs : 0 < τ - s := by linarith [hNσ τ hτ, hs.2]
      have h := (hasDerivAt_kernel_of_pos (α := α) hτs).comp τ ((hasDerivAt_id τ).sub_const s)
      simpa using h.smul_const (g s)
  -- the rescaled piece on `[σ, t]`
  have hB0 : 0 ≤ B := by
    have h1 := (norm_nonneg _).trans (hgB t ⟨ht0, htT⟩)
    exact nonneg_of_mul_nonneg_left h1 (rpow_pos_of_pos ht0 _)
  have hae1 : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ 1 := by rw [ae_iff]; simp
  have hΨ : HasDerivAt (fun τ => ∫ v in (0 : ℝ)..1, kernel α v • g (τ - (τ - σ) * v))
      (∫ v in (0 : ℝ)..1, (kernel α v * (1 - v)) • deriv g (t - (t - σ) * v)) t := by
    have hmaps : ∀ τ ∈ N, ∀ v ∈ Icc (0 : ℝ) 1, τ - (τ - σ) * v ∈ Icc 0 T := by
      intro τ hτ v hv
      have := hNσ τ hτ
      have := hNT τ hτ
      constructor <;> nlinarith [hv.1, hv.2]
    have hcont : ∀ τ ∈ N, ContinuousOn (fun v => g (τ - (τ - σ) * v)) (uIcc 0 1) := by
      intro τ hτ
      rw [uIcc_of_le zero_le_one]
      exact hg.comp (by fun_prop) (hmaps τ hτ)
    have hint : ∀ τ ∈ N,
        IntervalIntegrable (fun v => kernel α v • g (τ - (τ - σ) * v)) volume 0 1 :=
      fun τ hτ => (intervalIntegrable_kernel_self hα0 0 1).smul_continuousOn (hcont τ hτ)
    have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun τ v => kernel α v • g (τ - (τ - σ) * v))
      (F' := fun τ v => (kernel α v * (1 - v)) • deriv g (τ - (τ - σ) * v))
      (bound := fun v => kernel α v * (B * (t / 2) ^ (α - 1)))
      (x₀ := t) (a := 0) (b := 1) hNmem ?_ (hint t (mem_of_mem_nhds hNmem)) ?_ ?_ ?_ ?_
    · exact key.2
    · filter_upwards [hNmem] with τ hτ
      exact (hint τ hτ).def'.aestronglyMeasurable
    · apply AEStronglyMeasurable.smul
      · have : Measurable (fun v : ℝ => kernel α v * (1 - v)) := by
          unfold kernel; fun_prop
        exact this.aestronglyMeasurable
      · exact ((stronglyMeasurable_deriv g).comp_measurable (by fun_prop)).aestronglyMeasurable
    · filter_upwards [hae1] with v hv1 hv τ hτ
      rw [uIoc_of_le zero_le_one] at hv
      have hτ0 : 0 < τ := by linarith [hNt τ hτ]
      calc ‖(kernel α v * (1 - v)) • deriv g (τ - (τ - σ) * v)‖
          ≤ kernel α v * (B * τ ^ (α - 1)) :=
            norm_kernel_mul_deriv_le hα0 hB0 hgB hτ0 (hNT τ hτ) hσ0 (by linarith [hNσ τ hτ])
              hv.1 (lt_of_le_of_ne hv.2 hv1)
        _ ≤ kernel α v * (B * (t / 2) ^ (α - 1)) := by
            apply mul_le_mul_of_nonneg_left _ (kernel_nonneg hα0 hv.1.le)
            exact mul_le_mul_of_nonneg_left
              (rpow_le_rpow_of_nonpos (by linarith) (hNt τ hτ).le (by linarith)) hB0
    · exact (intervalIntegrable_kernel_self hα0 0 1).mul_const _
    · filter_upwards [hae1] with v hv1 hv τ hτ
      rw [uIoc_of_le zero_le_one] at hv
      have hv' : v < 1 := lt_of_le_of_ne hv.2 hv1
      have hτ0 : 0 < τ := by linarith [hNt τ hτ]
      have hs_ge : (1 - v) * τ ≤ τ - (τ - σ) * v := by nlinarith [mul_nonneg hσ0 hv.1.le]
      have hs_pos : 0 < τ - (τ - σ) * v := lt_of_lt_of_le (mul_pos (by linarith) hτ0) hs_ge
      have hs_lt : τ - (τ - σ) * v < T := by nlinarith [hNT τ hτ, hv.1]
      have hin : HasDerivAt (fun τ : ℝ => τ - (τ - σ) * v) (1 - v) τ := by
        have := (hasDerivAt_id' τ).sub (((hasDerivAt_id' τ).sub_const σ).mul_const v)
        convert this using 1; ring
      have h := ((hgd _ ⟨hs_pos, hs_lt⟩).hasDerivAt.scomp τ hin).const_smul (kernel α v)
      exact h.congr_deriv (by rw [smul_smul])
  have hpow : HasDerivAt (fun τ => (τ - σ) ^ α) (α * (t - σ) ^ (α - 1)) t := by
    have := ((hasDerivAt_id t).sub_const σ).rpow_const (p := α) (Or.inl hc.ne')
    simpa using this
  have hsum := hΦ₁.add (hpow.smul hΨ)
  have heq : (fun τ => ∫ s in (0 : ℝ)..τ, kernel α (τ - s) • g s) =ᶠ[𝓝 t]
      (fun τ => (∫ s in (0 : ℝ)..σ, kernel α (τ - s) • g s) +
        (τ - σ) ^ α • ∫ v in (0 : ℝ)..1, kernel α v • g (τ - (τ - σ) * v)) := by
    filter_upwards [hNmem] with τ hτ
    exact integral_kernel_smul_eq_split hα0 hg hσ0 (by linarith [hNσ τ hτ]) (hNT τ hτ).le
  refine (hsum.congr_of_eventuallyEq heq).congr_deriv ?_
  abel

end SplitDerivative

section Graph

/-- The partial derivative of `f` in the state, as the joint derivative composed with
`x ↦ (x, 0)`. -/
theorem fderiv_partial_state_eq {f : E → ℝ → E} {O : Set (E × ℝ)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) O) {x : E} {s : ℝ} (hp : (x, s) ∈ O) :
    fderiv ℝ (fun y => f y s) x =
      (fderiv ℝ (Function.uncurry f) (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
  have hd : DifferentiableAt ℝ (Function.uncurry f) (x, s) :=
    (hf.contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num)
  have h1 : HasFDerivAt (fun y : E => (y, s)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    hasFDerivAt_prodMk_left x s
  exact (HasFDerivAt.comp (g := Function.uncurry f) x hd.hasFDerivAt h1).fderiv

/-- The partial derivative of `f` in time, as the joint derivative applied to `(0, 1)`. -/
theorem deriv_partial_time_eq {f : E → ℝ → E} {O : Set (E × ℝ)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) O) {x : E} {s : ℝ} (hp : (x, s) ∈ O) :
    deriv (fun τ => f x τ) s = fderiv ℝ (Function.uncurry f) (x, s) (0, 1) := by
  have hd : DifferentiableAt ℝ (Function.uncurry f) (x, s) :=
    (hf.contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun τ : ℝ => (x, τ)) ((0 : E), (1 : ℝ)) s :=
    (hasDerivAt_const s x).prodMk (hasDerivAt_id' s)
  exact (HasFDerivAt.comp_hasDerivAt (l := Function.uncurry f) (f := fun τ : ℝ => (x, τ)) s
    hd.hasFDerivAt h1).deriv

/-- Chain rule along the graph: `g(τ) = f(u(τ), τ)` has derivative
`∂f/∂u(u(s), s) u'(s) + ∂f/∂t(u(s), s)` at `s`. -/
theorem hasDerivAt_comp_graph {f : E → ℝ → E} {u : ℝ → E} {O : Set (E × ℝ)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) O) {s : ℝ} {u' : E} (hs : (u s, s) ∈ O)
    (hu : HasDerivAt u u' s) :
    HasDerivAt (fun τ => f (u τ) τ)
      (fderiv ℝ (fun x => f x s) (u s) u' + deriv (fun τ => f (u s) τ) s) s := by
  have hd : DifferentiableAt ℝ (Function.uncurry f) (u s, s) :=
    (hf.contDiffAt (hO.mem_nhds hs)).differentiableAt (by norm_num)
  have hp : HasDerivAt (fun τ => (u τ, τ)) (u', (1 : ℝ)) s := hu.prodMk (hasDerivAt_id' s)
  have h := HasFDerivAt.comp_hasDerivAt (l := Function.uncurry f) (f := fun τ => (u τ, τ)) s
    hd.hasFDerivAt hp
  rw [fderiv_partial_state_eq hO hf hs, deriv_partial_time_eq hO hf hs]
  refine h.congr_deriv ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ← map_add, Prod.mk_add_mk,
    add_zero, zero_add]

end Graph

variable [FiniteDimensional ℝ E]

/-- **Theorem 2.2** (regularity; Brunner, Pedas and Vainikko, Theorem 2.1). Let
`0 < α < 1` and `m ≥ 1`, and let `u` solve the Volterra equation. If `f` satisfies
`RegularityHyp m`, then `u` satisfies (Sol_m): `u ∈ C^m((0, T])` and
`|u^{(j)}(t)| ≤ C t^{α-j}` for `1 ≤ j ≤ m` and `0 < t ≤ T`.

This is an axiom: we trust the published theorem. It records that Theorem 2.2 gives
(Sol_m), and no proof in the library uses it: the results that need the regularity of `u`
assume `SolutionRegularity` instead. The manuscript assumes that `f` is `C^m` on
`Q̄ × [0, T]` and that its derivatives through order `m` are locally Lipschitz in the state
near the graph of `u`. Multiplying `f` by a smooth cut-off that equals one near the graph
reduces `RegularityHyp m` to that setting without changing `u`. -/
axiom regularity [FiniteDimensional ℝ E] {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ}
    (hm : 1 ≤ m)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} (hu : IsVolterraSolution α T f u0 u)
    (hreg : RegularityHyp m T f u) :
    SolutionRegularity m α T u

omit [FiniteDimensional ℝ E] in
/-- Consequences of (Sol_1) used in Lemmas 2.3 and 2.6. Let `f` be `C¹` near the graph of `u`,
and let `F_u` and `F_t` bound `‖∂f/∂u‖` and `|∂f/∂t|` on the graph of `u`. On `(0, T)`,
`‖u'(s)‖ ≤ C s^{α-1}`, the forcing `g(s) = f(u(s), s)` has derivative
`∂f/∂u(u(s), s) u'(s) + ∂f/∂t(u(s), s)`, `‖g'(s)‖ ≤ F_u ‖u'(s)‖ + F_t` and
`‖g'(s)‖ ≤ B s^{α-1}` with `B ≥ 0`. -/
theorem forcing_deriv_bounds {α T : ℝ} (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u : ℝ → E} (hf : C1NearGraph T f u) (hsol : SolutionRegularity 1 α T u)
    {Fu Ft : ℝ}
    (hFu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => f x t) (u t)‖ ≤ Fu)
    (hFt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => f (u t) s) t‖ ≤ Ft) :
    ∃ C B : ℝ, 0 ≤ B ∧
      (∀ s ∈ Ioo 0 T, ‖deriv u s‖ ≤ C * s ^ (α - 1)) ∧
      (∀ s ∈ Ioo 0 T, HasDerivAt (fun τ => f (u τ) τ)
        (fderiv ℝ (fun x => f x s) (u s) (deriv u s) + deriv (fun τ => f (u s) τ) s) s) ∧
      (∀ s ∈ Ioo 0 T, ‖deriv (fun τ => f (u τ) τ) s‖ ≤ Fu * ‖deriv u s‖ + Ft) ∧
      (∀ s ∈ Ioo 0 T, ‖deriv (fun τ => f (u τ) τ) s‖ ≤ B * s ^ (α - 1)) := by
  obtain ⟨hCD, C, hC⟩ := hsol
  obtain ⟨O, hO, hgraph, hC1'⟩ := hf
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hFu0 : 0 ≤ Fu := (norm_nonneg _).trans (hFu 0 hT0)
  have hFt0 : 0 ≤ Ft := (norm_nonneg _).trans (hFt 0 hT0)
  have hud : ∀ s ∈ Ioo 0 T, HasDerivAt u (deriv u s) s := fun s hs =>
    ((hCD.differentiableOn (by norm_num) s ⟨hs.1, hs.2.le⟩).differentiableAt
      (Ioc_mem_nhds hs.1 hs.2)).hasDerivAt
  have huC : ∀ s ∈ Ioo 0 T, ‖deriv u s‖ ≤ C * s ^ (α - 1) := by
    intro s hs
    have := hC 1 le_rfl le_rfl s ⟨hs.1, hs.2.le⟩
    rwa [iteratedDerivWithin_one, derivWithin_of_mem_nhds (Ioc_mem_nhds hs.1 hs.2),
      Nat.cast_one] at this
  have hC0 : 0 ≤ C := by
    have hhalf : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (huC _ hhalf))
      (rpow_pos_of_pos hhalf.1 _)
  have hgd : ∀ s ∈ Ioo 0 T, HasDerivAt (fun τ => f (u τ) τ)
      (fderiv ℝ (fun x => f x s) (u s) (deriv u s) + deriv (fun τ => f (u s) τ) s) s :=
    fun s hs => hasDerivAt_comp_graph hO hC1' (hgraph s ⟨hs.1.le, hs.2.le⟩) (hud s hs)
  have hgn : ∀ s ∈ Ioo 0 T, ‖deriv (fun τ => f (u τ) τ) s‖ ≤ Fu * ‖deriv u s‖ + Ft := by
    intro s hs
    rw [(hgd s hs).deriv]
    calc _ ≤ ‖fderiv ℝ (fun x => f x s) (u s) (deriv u s)‖ +
          ‖deriv (fun τ => f (u s) τ) s‖ := norm_add_le _ _
      _ ≤ Fu * ‖deriv u s‖ + Ft :=
          add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hFu s ⟨hs.1.le, hs.2.le⟩) (norm_nonneg _)))
            (hFt s ⟨hs.1.le, hs.2.le⟩)
  refine ⟨C, Fu * C + Ft * T ^ (1 - α), by positivity, huC, hgd, hgn, ?_⟩
  intro s hs
  have h1 : 1 ≤ T ^ (1 - α) * s ^ (α - 1) := by
    have : T ^ (α - 1) ≤ s ^ (α - 1) := rpow_le_rpow_of_nonpos hs.1 hs.2.le (by linarith)
    calc (1 : ℝ) = T ^ (1 - α) * T ^ (α - 1) := by rw [← rpow_add hT]; simp
      _ ≤ T ^ (1 - α) * s ^ (α - 1) := mul_le_mul_of_nonneg_left this (rpow_nonneg hT.le _)
  calc ‖deriv (fun τ => f (u τ) τ) s‖ ≤ Fu * ‖deriv u s‖ + Ft := hgn s hs
    _ ≤ Fu * (C * s ^ (α - 1)) + Ft * (T ^ (1 - α) * s ^ (α - 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left (huC s hs) hFu0) (le_mul_of_one_le_right hFt0 h1)
    _ = (Fu * C + Ft * T ^ (1 - α)) * s ^ (α - 1) := by ring

/-- **Lemma 2.3**, final estimate. Let `f` be `C¹` near the graph of `u` and assume (Sol_1).
Let `F`, `F_u` and `F_t` bound `|f|`, `‖∂f/∂u‖` and `|∂f/∂t|` on the graph of `u`. For
`0 < θ < 1` with `κ = F_u K_{α+1}(θT) (1 - θ)^{α-1} < 1`, the derivative satisfies
`|u'(t)| ≤ C_θ K_α(t)` on `(0, T]`, with
`C_θ = (2 θ^{α-1} F + K_{α+1}(θT)(1 - θ)^{α-1} F_t / K_α(T)) / (1 - κ)`. -/
theorem weighted_derivative_bound {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} (hu : IsVolterraSolution α T f u0 u)
    (hf : C1NearGraph T f u) (hsol : SolutionRegularity 1 α T u) {F Fu Ft θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hF : ∀ t ∈ Icc 0 T, ‖f (u t) t‖ ≤ F)
    (hFu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => f x t) (u t)‖ ≤ Fu)
    (hFt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => f (u t) s) t‖ ≤ Ft)
    (hκ : Fu * kernelInt α (θ * T) * (1 - θ) ^ (α - 1) < 1) :
    ∀ t ∈ Ioc 0 T, ‖deriv u t‖ ≤
      (2 * θ ^ (α - 1) * F + kernelInt α (θ * T) * (1 - θ) ^ (α - 1) / kernel α T * Ft) /
        (1 - Fu * kernelInt α (θ * T) * (1 - θ) ^ (α - 1)) * kernel α t := by
  have hCD := hsol.1
  obtain ⟨C, B, -, huC, hgd, hgn, hgB⟩ := forcing_deriv_bounds hα1 hT hf hsol hFu hFt
  set g : ℝ → E := fun s => f (u s) s with hg_def
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0 hT0)
  have hFu0 : 0 ≤ Fu := (norm_nonneg _).trans (hFu 0 hT0)
  have hFt0 : 0 ≤ Ft := (norm_nonneg _).trans (hFt 0 hT0)
  have hgc : ContinuousOn g (Icc 0 T) := hu.2.1
  -- the weighted norm `X = sup_{0<s<T} |u'(s)| / K_α(s)`
  set S := (fun s => ‖deriv u s‖ / kernel α s) '' Ioo 0 T with hS
  have hSbdd : BddAbove S := by
    refine ⟨C * Gamma α, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hk := kernel_pos hα0 hs.1
    rw [div_le_iff₀ hk]
    calc ‖deriv u s‖ ≤ C * s ^ (α - 1) := huC s hs
      _ = C * Gamma α * kernel α s := by
          unfold kernel; field_simp [(Gamma_pos_of_pos hα0).ne']
  have hhalf : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hSne : S.Nonempty := ⟨_, mem_image_of_mem _ hhalf⟩
  set X := sSup S with hX
  have hXu : ∀ s ∈ Ioo 0 T, ‖deriv u s‖ ≤ X * kernel α s := by
    intro s hs
    have := le_csSup hSbdd (mem_image_of_mem _ hs)
    rwa [div_le_iff₀ (kernel_pos hα0 hs.1)] at this
  have hX0 : 0 ≤ X := le_csSup_of_le hSbdd (mem_image_of_mem _ hhalf)
    (div_nonneg (norm_nonneg _) (kernel_nonneg hα0 hhalf.1.le))
  set A := 2 * θ ^ (α - 1) * F + kernelInt α (θ * T) * (1 - θ) ^ (α - 1) / kernel α T * Ft
    with hA
  set κ := Fu * kernelInt α (θ * T) * (1 - θ) ^ (α - 1) with hκdef
  have hae1 : ∀ᵐ v ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), v ≠ 1 := by
    rw [MeasureTheory.ae_iff]; simp
  -- the estimate at interior points, with the split at `σ = (1 - θ) t`
  have hint : ∀ t ∈ Ioo 0 T, ‖deriv u t‖ ≤ (A + κ * X) * kernel α t := by
    intro t ht
    have ht0 := ht.1
    set σ := (1 - θ) * t with hσ
    have hσ0 : 0 < σ := mul_pos (by linarith) ht0
    have hσt : σ < t := by nlinarith
    have htσ : t - σ = θ * t := by ring
    have hD := hasDerivAt_integral_kernel_smul_split hα0 hα1 hgc
      (fun s hs => (hgd s hs).differentiableAt) hgB ht.2 hσ0.le hσt
    have hDu := (hD.const_add u0).congr_of_eventuallyEq (f₁ := u) (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
      exact hu.2.2 τ ⟨hτ.1.le, hτ.2.le⟩)
    rw [hDu.deriv, htσ]
    have h1 : ‖∫ s in (0 : ℝ)..σ, ((α - 1) * (t - s) ^ (α - 2) / Gamma α) • g s‖ ≤
        F * (kernel α (θ * t) - kernel α t) := by
      have := norm_integral_deriv_kernel_smul_le hα0 hα1 (g := g) (M := F) hσ0.le hσt
        (fun s hs => hF s ⟨hs.1, hs.2.trans (hσt.le.trans ht.2.le)⟩)
      rwa [htσ] at this
    have h2 : ‖(α * (θ * t) ^ (α - 1)) • ∫ v in (0 : ℝ)..1, kernel α v • g (t - θ * t * v)‖ ≤
        F * kernel α (θ * t) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hb := norm_integral_le_kernelInt_one_mul hα0 (M := F)
        (F := fun v => kernel α v • g (t - θ * t * v)) (Eventually.of_forall fun v hv => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hα0 hv.1.le)]
          refine mul_le_mul_of_nonneg_left (hF _ ⟨?_, ?_⟩) (kernel_nonneg hα0 hv.1.le)
          · nlinarith [hv.1, hv.2]
          · nlinarith [hv.1, hv.2, ht.2])
      calc α * (θ * t) ^ (α - 1) * ‖∫ v in (0 : ℝ)..1, kernel α v • g (t - θ * t * v)‖
          ≤ α * (θ * t) ^ (α - 1) * (kernelInt α 1 * F) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = F * kernel α (θ * t) := by
            simp only [kernel, kernelInt, one_rpow]
            rw [Gamma_add_one hα0.ne']
            field_simp
    have hG0 : 0 ≤ Ft + Fu * X * kernel α σ := by
      have := kernel_nonneg hα0 hσ0.le
      positivity
    have h3 : ‖(θ * t) ^ α • ∫ v in (0 : ℝ)..1,
        (kernel α v * (1 - v)) • deriv g (t - θ * t * v)‖ ≤
        kernelInt α (θ * t) * (Ft + Fu * X * kernel α σ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hb := norm_integral_le_kernelInt_one_mul hα0 (M := Ft + Fu * X * kernel α σ)
        (F := fun v => (kernel α v * (1 - v)) • deriv g (t - θ * t * v)) (by
          filter_upwards [hae1] with v hv1 hv
          have hv' : v < 1 := lt_of_le_of_ne hv.2 hv1
          have hk := kernel_nonneg hα0 hv.1.le
          have hs1 : σ < t - θ * t * v := by
            have : θ * t * v < θ * t * 1 :=
              mul_lt_mul_of_pos_left hv' (mul_pos hθ0 ht0)
            linarith
          have hs2 : t - θ * t * v < t := by
            have : 0 < θ * t * v := mul_pos (mul_pos hθ0 ht0) hv.1
            linarith
          have hs : t - θ * t * v ∈ Ioo 0 T := ⟨hσ0.trans hs1, hs2.trans ht.2⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (by linarith))]
          have hks : kernel α (t - θ * t * v) ≤ kernel α σ :=
            div_le_div_of_nonneg_right (rpow_le_rpow_of_nonpos hσ0 hs1.le (by linarith))
              (Gamma_pos_of_pos hα0).le
          have hgs : ‖deriv g (t - θ * t * v)‖ ≤ Ft + Fu * X * kernel α σ := by
            calc ‖deriv g (t - θ * t * v)‖ ≤ Fu * ‖deriv u (t - θ * t * v)‖ + Ft := hgn _ hs
              _ ≤ Fu * (X * kernel α (t - θ * t * v)) + Ft := by
                  gcongr; exact hXu _ hs
              _ ≤ Fu * (X * kernel α σ) + Ft := by gcongr
              _ = Ft + Fu * X * kernel α σ := by ring
          calc kernel α v * (1 - v) * ‖deriv g (t - θ * t * v)‖
              ≤ kernel α v * 1 * (Ft + Fu * X * kernel α σ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hv.1]) hk) hgs
                  (norm_nonneg _) (by positivity)
            _ = kernel α v * (Ft + Fu * X * kernel α σ) := by ring)
      calc (θ * t) ^ α * ‖∫ v in (0 : ℝ)..1,
            (kernel α v * (1 - v)) • deriv g (t - θ * t * v)‖
          ≤ (θ * t) ^ α * (kernelInt α 1 * (Ft + Fu * X * kernel α σ)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = kernelInt α (θ * t) * (Ft + Fu * X * kernel α σ) := by
            simp only [kernelInt, one_rpow]; ring
    -- algebra
    have hk := kernel_pos hα0 ht0
    have hkT := kernel_pos hα0 hT
    have hkθ : kernel α (θ * t) = θ ^ (α - 1) * kernel α t := by
      simp only [kernel]; rw [mul_rpow hθ0.le ht0.le]; ring
    have hkσ : kernel α σ = (1 - θ) ^ (α - 1) * kernel α t := by
      simp only [kernel, hσ]; rw [mul_rpow (by linarith) ht0.le]; ring
    have hI : kernelInt α (θ * t) ≤ kernelInt α (θ * T) :=
      kernelInt_le_kernelInt hα0 (by positivity) (mul_le_mul_of_nonneg_left ht.2.le hθ0.le)
    have hIk : kernelInt α (θ * t) * kernel α T ≤ kernelInt α (θ * T) * kernel α t :=
      kernelInt_mul_kernel_le hα0 hθ0.le ht0 ht.2.le
    have hq : 1 ≤ (1 - θ) ^ (α - 1) :=
      one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
    have hIT0 : 0 ≤ kernelInt α (θ * T) := kernelInt_nonneg hα0 (by positivity)
    have hFt' : kernelInt α (θ * t) * Ft ≤
        kernelInt α (θ * T) * (1 - θ) ^ (α - 1) / kernel α T * Ft * kernel α t := by
      have : kernelInt α (θ * t) ≤
          kernelInt α (θ * T) * (1 - θ) ^ (α - 1) / kernel α T * kernel α t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hkT]
        calc kernelInt α (θ * t) * kernel α T ≤ kernelInt α (θ * T) * kernel α t := hIk
          _ = kernelInt α (θ * T) * 1 * kernel α t := by ring
          _ ≤ kernelInt α (θ * T) * (1 - θ) ^ (α - 1) * kernel α t := by gcongr
      calc kernelInt α (θ * t) * Ft
          ≤ kernelInt α (θ * T) * (1 - θ) ^ (α - 1) / kernel α T * kernel α t * Ft :=
            mul_le_mul_of_nonneg_right this hFt0
        _ = _ := by ring
    have hX' : kernelInt α (θ * t) * (Fu * X * (1 - θ) ^ (α - 1) * kernel α t) ≤
        kernelInt α (θ * T) * (Fu * X * (1 - θ) ^ (α - 1) * kernel α t) :=
      mul_le_mul_of_nonneg_right hI (by positivity)
    calc ‖(∫ s in (0 : ℝ)..σ, ((α - 1) * (t - s) ^ (α - 2) / Gamma α) • g s) +
          ((α * (θ * t) ^ (α - 1)) • (∫ v in (0 : ℝ)..1, kernel α v • g (t - θ * t * v)) +
          (θ * t) ^ α • ∫ v in (0 : ℝ)..1,
            (kernel α v * (1 - v)) • deriv g (t - θ * t * v))‖
        ≤ F * (kernel α (θ * t) - kernel α t) + (F * kernel α (θ * t) +
            kernelInt α (θ * t) * (Ft + Fu * X * kernel α σ)) :=
          (norm_add_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans (add_le_add h2 h3)))
      _ = 2 * θ ^ (α - 1) * F * kernel α t - F * kernel α t + kernelInt α (θ * t) * Ft +
            kernelInt α (θ * t) * (Fu * X * (1 - θ) ^ (α - 1) * kernel α t) := by
          rw [hkθ, hkσ]; ring
      _ ≤ 2 * θ ^ (α - 1) * F * kernel α t + 0 +
            kernelInt α (θ * T) * (1 - θ) ^ (α - 1) / kernel α T * Ft * kernel α t +
            kernelInt α (θ * T) * (Fu * X * (1 - θ) ^ (α - 1) * kernel α t) := by
          have := mul_nonneg hF0 hk.le
          linarith
      _ = (A + κ * X) * kernel α t := by rw [hA, hκdef]; ring
  -- absorb the term `κ X`
  have hXle : X ≤ A / (1 - κ) := by
    have : X ≤ A + κ * X := csSup_le hSne (by
      rintro _ ⟨s, hs, rfl⟩
      rw [div_le_iff₀ (kernel_pos hα0 hs.1)]
      exact hint s hs)
    rw [le_div_iff₀ (by linarith)]; linarith
  have hinterior : ∀ t ∈ Ioo 0 T, ‖deriv u t‖ ≤ A / (1 - κ) * kernel α t := fun t ht =>
    (hXu t ht).trans (mul_le_mul_of_nonneg_right hXle (kernel_nonneg hα0 ht.1.le))
  -- the endpoint `t = T`, by continuity of `u'` on `(0, T]`
  intro t ht
  rcases ht.2.lt_or_eq with htT | rfl
  · exact hinterior t ⟨ht.1, htT⟩
  · have hA0 : 0 ≤ A := by
      have := kernel_pos hα0 hT
      have := kernelInt_nonneg hα0 (by positivity : 0 ≤ θ * t)
      have : 0 ≤ (1 - θ) ^ (α - 1) := rpow_nonneg (by linarith) _
      positivity
    have hnonneg : 0 ≤ A / (1 - κ) * kernel α t :=
      mul_nonneg (div_nonneg hA0 (by linarith)) (kernel_nonneg hα0 ht.1.le)
    by_cases hdiff : DifferentiableAt ℝ u t
    · have hUD : UniqueDiffOn ℝ (Ioc 0 t) := uniqueDiffOn_Ioc 0 t
      have heqT : deriv u t = derivWithin u (Ioc 0 t) t :=
        (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (hUD t ⟨ht.1, le_rfl⟩)).symm
      rw [heqT]
      have hcontW : ContinuousWithinAt (derivWithin u (Ioc 0 t)) (Ioc 0 t) t :=
        hCD.continuousOn_derivWithin hUD (by norm_num) t ⟨ht.1, le_rfl⟩
      apply ContinuousWithinAt.closure_le (s := Ioo 0 t)
        (f := fun s => ‖derivWithin u (Ioc 0 t) s‖) (g := fun s => A / (1 - κ) * kernel α s)
      · rw [closure_Ioo ht.1.ne]; exact ⟨ht.1.le, le_rfl⟩
      · exact (hcontW.mono Ioo_subset_Ioc_self).norm
      · exact (continuousAt_const.mul
          ((continuousAt_rpow_const t (α - 1) (Or.inl ht.1.ne')).div_const _)).continuousWithinAt
      · intro s hs
        show ‖derivWithin u (Ioc 0 t) s‖ ≤ A / (1 - κ) * kernel α s
        rw [derivWithin_of_mem_nhds (Ioc_mem_nhds hs.1 hs.2)]
        exact hinterior s hs
    · rw [deriv_zero_of_not_differentiableAt hdiff, norm_zero]; exact hnonneg

/-- **Lemma 2.6** (initial asymptotics). Let `f` be `C¹` near the graph of `u` and assume
(Sol_1). Then `u'(t)/K_α(t) → f(u₀, 0)` and
`t^{1-α} g'(t) → ∂f/∂u(u₀, 0) f(u₀, 0) / Γ(α)` as `t → 0⁺`, where `g(t) = f(u(t), t)`. -/
theorem initial_asymptotics {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} (hu : IsVolterraSolution α T f u0 u)
    (hf : C1NearGraph T f u) (hsol : SolutionRegularity 1 α T u) :
    Tendsto (fun t => (kernel α t)⁻¹ • deriv u t) (𝓝[>] 0) (𝓝 (f u0 0)) ∧
      Tendsto (fun t => t ^ (1 - α) • deriv (fun s => f (u s) s) t) (𝓝[>] 0)
        (𝓝 ((Gamma α)⁻¹ • fderiv ℝ (fun x => f x 0) u0 (f u0 0))) := by
  have hf' := hf
  obtain ⟨O, hO, hgraph, hC1'⟩ := hf
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hu00 : u 0 = u0 := by simpa using hu.2.2 0 hT0
  -- the partial derivatives of `f` along the graph are continuous on `[0, T]`
  have hpath : ContinuousOn (fun t => (u t, t)) (Icc 0 T) := hu.1.prodMk continuousOn_id
  have hDcont : ContinuousOn (fun t => fderiv ℝ (Function.uncurry f) (u t, t)) (Icc 0 T) :=
    (hC1'.continuousOn_fderiv_of_isOpen hO le_rfl).comp hpath (fun t ht => hgraph t ht)
  have hLx : ContinuousOn (fun t => fderiv ℝ (fun x => f x t) (u t)) (Icc 0 T) :=
    (hDcont.clm_comp continuousOn_const).congr
      (fun t ht => fderiv_partial_state_eq hO hC1' (hgraph t ht))
  have hLt : ContinuousOn (fun t => deriv (fun s => f (u t) s) t) (Icc 0 T) :=
    (hDcont.clm_apply continuousOn_const).congr
      (fun t ht => deriv_partial_time_eq hO hC1' (hgraph t ht))
  obtain ⟨Fu, hFu⟩ := isCompact_Icc.exists_bound_of_continuousOn hLx
  obtain ⟨Ft, hFt⟩ := isCompact_Icc.exists_bound_of_continuousOn hLt
  obtain ⟨C, B, hB0, huC, hgd, hgn, hgB⟩ := forcing_deriv_bounds hα1 hT hf' hsol hFu hFt
  set g : ℝ → E := fun s => f (u s) s with hg_def
  have hgc : ContinuousOn g (Icc 0 T) := hu.2.1
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hT]; exact nhdsWithin_mono _ Ioo_subset_Icc_self
  -- the first limit, from the split derivative formula with `σ = 0`
  have hlim1 : Tendsto (fun t => (kernel α t)⁻¹ • deriv u t) (𝓝[>] 0) (𝓝 (f u0 0)) := by
    have hrep : ∀ t ∈ Ioo 0 T, (kernel α t)⁻¹ • deriv u t =
        Gamma (α + 1) • (∫ v in (0 : ℝ)..1, kernel α v • g (t - t * v)) +
        (kernel α t)⁻¹ • (t ^ α • ∫ v in (0 : ℝ)..1,
          (kernel α v * (1 - v)) • deriv g (t - t * v)) := by
      intro t ht
      have hD := hasDerivAt_integral_kernel_smul_split hα0 hα1 hgc
        (fun s hs => (hgd s hs).differentiableAt) hgB ht.2 le_rfl ht.1
      have hDu := (hD.const_add u0).congr_of_eventuallyEq (f₁ := u) (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
        exact hu.2.2 τ ⟨hτ.1.le, hτ.2.le⟩)
      rw [hDu.deriv]
      simp only [sub_zero, intervalIntegral.integral_same, zero_add, smul_add, smul_smul]
      congr 2
      simp only [kernel]
      rw [Gamma_add_one hα0.ne']
      field_simp [(rpow_pos_of_pos ht.1 (α - 1)).ne', (Gamma_pos_of_pos hα0).ne']
    have hΨ : Tendsto (fun t => ∫ v in (0 : ℝ)..1, kernel α v • g (t - t * v)) (𝓝[>] 0)
        (𝓝 (kernelInt α 1 • g 0)) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
      have hlimit : ∫ v in (0 : ℝ)..1, kernel α v • g 0 = kernelInt α 1 • g 0 := by
        rw [intervalIntegral.integral_smul_const, integral_kernel_eq_kernelInt hα0]
      rw [← hlimit]
      have hmem : ∀ t ∈ Ioo 0 T, ∀ v ∈ Icc (0 : ℝ) 1, t - t * v ∈ Icc 0 T := by
        intro t ht v hv
        constructor
        · nlinarith [mul_nonneg ht.1.le (sub_nonneg.2 hv.2)]
        · nlinarith [mul_nonneg ht.1.le hv.1, ht.2]
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun v => kernel α v * M)
      · filter_upwards [Ioo_mem_nhdsGT hT] with t ht
        have hcont : ContinuousOn (fun v => g (t - t * v)) (uIcc 0 1) := by
          rw [uIcc_of_le zero_le_one]
          exact hgc.comp (by fun_prop) (hmem t ht)
        exact ((intervalIntegrable_kernel_self hα0 0 1).smul_continuousOn
          hcont).def'.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT hT] with t ht
        refine Eventually.of_forall (fun v hv => ?_)
        rw [uIoc_of_le zero_le_one] at hv
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hα0 hv.1.le)]
        exact mul_le_mul_of_nonneg_left (hM _ (hmem t ht v ⟨hv.1.le, hv.2⟩))
          (kernel_nonneg hα0 hv.1.le)
      · exact (intervalIntegrable_kernel_self hα0 0 1).mul_const M
      · refine Eventually.of_forall (fun v hv => ?_)
        rw [uIoc_of_le zero_le_one] at hv
        apply Tendsto.const_smul
        have h1 : Tendsto (fun t : ℝ => t - t * v) (𝓝[>] 0) (𝓝[Icc 0 T] 0) := by
          apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have : Tendsto (fun t : ℝ => t - t * v) (𝓝 0) (𝓝 (0 - 0 * v)) :=
              ((continuous_id.sub (continuous_id.mul continuous_const)).tendsto 0)
            simpa using this.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT hT] with t ht
            exact hmem t ht v ⟨hv.1.le, hv.2⟩
        exact (hgc 0 hT0).tendsto.comp h1
    have hrest : Tendsto (fun t => (kernel α t)⁻¹ • (t ^ α • ∫ v in (0 : ℝ)..1,
        (kernel α v * (1 - v)) • deriv g (t - t * v))) (𝓝[>] 0) (𝓝 0) := by
      apply squeeze_zero_norm' (a := fun t => Gamma α * kernelInt α 1 * B * t ^ α)
      · filter_upwards [Ioo_mem_nhdsGT hT] with t ht
        have hb := norm_integral_kernel_mul_deriv_le hα0 hB0 hgB ht.1 ht.2 le_rfl ht.1.le
        simp only [sub_zero] at hb
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 (kernel_pos hα0 ht.1)), abs_of_pos (rpow_pos_of_pos ht.1 _)]
        have hk := inv_pos.2 (kernel_pos hα0 ht.1)
        have hp := rpow_pos_of_pos ht.1 α
        calc (kernel α t)⁻¹ * (t ^ α * ‖∫ v in (0 : ℝ)..1,
              (kernel α v * (1 - v)) • deriv g (t - t * v)‖)
            ≤ (kernel α t)⁻¹ * (t ^ α * (kernelInt α 1 * (B * t ^ (α - 1)))) := by gcongr
          _ = Gamma α * kernelInt α 1 * B * t ^ α := by
              simp only [kernel]
              field_simp [(rpow_pos_of_pos ht.1 (α - 1)).ne', (Gamma_pos_of_pos hα0).ne']
      · have : Tendsto (fun t : ℝ => t ^ α) (𝓝[>] 0) (𝓝 0) := by
          have := (continuousAt_rpow_const 0 α (Or.inr hα0.le)).tendsto
          rw [zero_rpow hα0.ne'] at this
          exact this.mono_left nhdsWithin_le_nhds
        simpa using this.const_mul (Gamma α * kernelInt α 1 * B)
    have hsum := (hΨ.const_smul (Gamma (α + 1))).add hrest
    have hval : Gamma (α + 1) • (kernelInt α 1 • g 0) + 0 = f u0 0 := by
      rw [add_zero, smul_smul]
      simp only [kernelInt, one_rpow, one_div]
      rw [mul_inv_cancel₀ (Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne', one_smul]
      show f (u 0) 0 = f u0 0
      rw [hu00]
    rw [hval] at hsum
    exact hsum.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hT] with t ht
      exact (hrep t ht).symm)
  refine ⟨hlim1, ?_⟩
  -- the second limit, from `g' = ∂f/∂u u' + ∂f/∂t`
  have hev : ∀ᶠ t in 𝓝[>] 0, t ^ (1 - α) • deriv g t =
      fderiv ℝ (fun x => f x t) (u t) ((Gamma α)⁻¹ • ((kernel α t)⁻¹ • deriv u t)) +
        t ^ (1 - α) • deriv (fun s => f (u t) s) t := by
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have hpw : t ^ (1 - α) = (Gamma α)⁻¹ * (kernel α t)⁻¹ := by
      rw [show 1 - α = -(α - 1) by ring, rpow_neg ht.1.le]
      simp only [kernel]
      field_simp [(rpow_pos_of_pos ht.1 (α - 1)).ne', (Gamma_pos_of_pos hα0).ne']
    rw [(hgd t ht).deriv, smul_add, smul_smul, ← hpw, map_smul]
  have hLx_lim : Tendsto (fun t => fderiv ℝ (fun x => f x t) (u t)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fun x => f x 0) u0)) := by
    have := (hLx 0 hT0).tendsto.mono_left hle
    rwa [hu00] at this
  have hLt_lim : Tendsto (fun t => deriv (fun s => f (u t) s) t) (𝓝[>] 0)
      (𝓝 (deriv (fun s => f (u 0) s) 0)) := (hLt 0 hT0).tendsto.mono_left hle
  have hpow : Tendsto (fun t : ℝ => t ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
    have := (continuousAt_rpow_const 0 (1 - α) (Or.inr (by linarith))).tendsto
    rw [zero_rpow (by linarith : 1 - α ≠ 0)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun t => fderiv ℝ (fun x => f x t) (u t)
      ((Gamma α)⁻¹ • ((kernel α t)⁻¹ • deriv u t))) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fun x => f x 0) u0 ((Gamma α)⁻¹ • f u0 0))) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.tendsto _).comp
      (hLx_lim.prodMk_nhds (hlim1.const_smul _))
  have h2 : Tendsto (fun t => t ^ (1 - α) • deriv (fun s => f (u t) s) t) (𝓝[>] 0) (𝓝 0) := by
    simpa using hpow.smul hLt_lim
  have h3 := h1.add h2
  rw [add_zero, map_smul] at h3
  exact h3.congr' (by
    filter_upwards [hev] with t ht
    exact ht.symm)

end CaputoDiffEq
