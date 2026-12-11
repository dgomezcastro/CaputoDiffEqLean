import CaputoDiffEq.Stability

/-!
# Consistency of the Adams schemes (Section 3)

The Caputo problem in Volterra form is `u(t) = u₀ + ∫₀ᵗ K_α(t - s) g(s) ds` with
`g(s) = f(u(s), s)`. The residual of a scheme is the amount by which the exact nodal
values fail to satisfy it.

* `ab1_consistency` is Lemma 3.1: the AB1 residual is at most
  `∑_{i<k} A_{k,i} max_{s ∈ [t_i, t_{i+1}]} |g(s) - g(t_i)|`.
* `pc_consistency` is inequality (3.11): the predictor–corrector residual is at most
  the AM2 residual plus `L h_{k-1}^α / Γ(α+2)` times the AB1 residual.
* `am2_consistency` is Lemma 3.4: the AM2 residual is at most
  `2 A_{k,0} max_{[0, t_1]} |g - g(0)| + (1/8) ∑_{1 ≤ i < k} A_{k,i} h_i² G_i`, where `G_i`
  bounds `‖g''‖` on cell `i`. On the cells after the first it uses `norm_sub_linearInterp_le`,
  the bound `C (s - a)(b - s)/2` for the error of linear interpolation on `[a, b]` when
  `‖f''‖ ≤ C`.
-/

open Real MeasureTheory intervalIntegral Set Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T α : ℝ}

/-- `u` solves the Volterra form of the Caputo problem on `[0, T]`, with forcing
`g(s) = f(u(s), s)` continuous on `[0, T]`. -/
def IsVolterraSolution (α T : ℝ) (f : E → ℝ → E) (u0 : E) (u : ℝ → E) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ ContinuousOn (fun s => f (u s) s) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, u t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • f (u s) s

/-- The AB1 residual `R^{AB1}_k = u₀ + ∑_{i<k} A_{k,i} g(t_i) - u(t_k)`. -/
noncomputable def ab1Residual (α : ℝ) (t : ℕ → ℝ) (g : ℝ → E) (u0 : E) (u : ℝ → E)
    (k : ℕ) : E :=
  u0 + ∑ i ∈ range k, ab1Weight α t k i • g (t i) - u (t k)

/-- **Lemma 3.1** (consistency error for AB1). Let `u(t_k) = u₀ + ∫₀^{t_k} K_α(t_k - s) g(s) ds`
with `g` continuous on `[0, T]`. If `|g(s) - g(t_i)| ≤ M_i` on each cell `[t_i, t_{i+1}]`,
then `|R^{AB1}_k| ≤ ∑_{i<k} A_{k,i} M_i`. -/
theorem ab1_consistency (hα : 0 < α) (m : Mesh T) {g u : ℝ → E} {u0 : E}
    (hg : ContinuousOn g (Icc 0 T)) {k : ℕ} (hk : k ≤ m.N)
    (hu : u (m.t k) = u0 + ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) • g s)
    {M : ℕ → ℝ} (hM : ∀ i < k, ∀ s ∈ Icc (m.t i) (m.t (i + 1)), ‖g s - g (m.t i)‖ ≤ M i) :
    ‖ab1Residual α m.t g u0 u k‖ ≤ ∑ i ∈ range k, ab1Weight α m.t k i * M i := by
  -- Integrability on each cell.
  have hcell : ∀ i < k, Icc (m.t i) (m.t (i + 1)) ⊆ Icc 0 T := by
    intro i hi
    exact Icc_subset_Icc (m.t_nonneg (by omega)) (m.t_le_T (by omega))
  have hint : ∀ i < k, IntervalIntegrable (fun s => kernel α (m.t k - s) • g s) volume
      (m.t i) (m.t (i + 1)) := by
    intro i hi
    have hle : m.t i ≤ m.t (i + 1) := (m.lt_succ i (by omega)).le
    exact (intervalIntegrable_kernel hα _ _ _).smul_continuousOn
      ((hg.mono (hcell i hi)).mono (by rw [uIcc_of_le hle]))
  -- Split the integral into cells and compare cell by cell.
  have hsplit : ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) • g s =
      ∑ i ∈ range k, ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • g s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint, m.t_zero]
  have hweight : ∀ i < k, ab1Weight α m.t k i • g (m.t i) =
      ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • g (m.t i) := by
    intro i _
    rw [intervalIntegral.integral_smul_const, ab1Weight_eq_integral hα]
  have hres : ab1Residual α m.t g u0 u k =
      ∑ i ∈ range k, ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • (g (m.t i) - g s) := by
    rw [ab1Residual, hu, hsplit, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hweight i hi', ← intervalIntegral.integral_sub
      ((intervalIntegrable_kernel hα (m.t k) (m.t i) (m.t (i + 1))).smul_continuousOn
        continuousOn_const) (hint i hi')]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [smul_sub]
  rw [hres]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have hle : m.t i ≤ m.t (i + 1) := (m.lt_succ i (by omega)).le
  -- Bound the integrand pointwise by `K_α(t_k - s) M_i`.
  calc ‖∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • (g (m.t i) - g s)‖
      ≤ ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) * M i := by
        apply intervalIntegral.norm_integral_le_of_norm_le hle
        · refine Filter.Eventually.of_forall fun s hs => ?_
          have hs' : s ∈ Icc (m.t i) (m.t (i + 1)) := ⟨hs.1.le, hs.2⟩
          have hsk : s ≤ m.t k := hs.2.trans (m.t_le_t hi' hk)
          have hK := kernel_nonneg hα (by linarith : 0 ≤ m.t k - s)
          rw [norm_smul, Real.norm_of_nonneg hK, norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (hM i hi' s hs') hK
        · exact (intervalIntegrable_kernel hα _ _ _).mul_const _
    _ = ab1Weight α m.t k i * M i := by
        rw [intervalIntegral.integral_mul_const, ab1Weight_eq_integral hα]

/-- The AM2 residual `R^{AM2}_k = u₀ + ∑_{i≤k} A^{AM2}_{k,i} g(t_i) - u(t_k)`. -/
noncomputable def am2Residual (α : ℝ) (t : ℕ → ℝ) (g : ℝ → E) (u0 : E) (u : ℝ → E)
    (k : ℕ) : E :=
  u0 + ∑ i ∈ range (k + 1), am2Weight α t k i • g (t i) - u (t k)

/-- The predictor–corrector residual `R^{PC}_k`, with the exact-data predictor
`V_k[u] = u(t_k) + R^{AB1}_k` in the new-node term. -/
noncomputable def pcResidual (α : ℝ) (t : ℕ → ℝ) (f : E → ℝ → E) (u0 : E) (u : ℝ → E)
    (k : ℕ) : E :=
  u0 + ∑ i ∈ range k, am2Weight α t k i • f (u (t i)) (t i) - u (t k) +
    am2Weight α t k k • f (u (t k) + ab1Residual α t (fun s => f (u s) s) u0 u k) (t k)

omit [CompleteSpace E] in
/-- **Inequality (3.11)** (consistency of the predictor–corrector). If `f(·, t_k)` is
`L`-Lipschitz on a set containing `u(t_k)` and the exact-data predictor, then
`|R^{PC}_k| ≤ |R^{AM2}_k| + L h_{k-1}^α / Γ(α + 2) · |R^{AB1}_k|`. -/
theorem pc_consistency (hα : 0 < α) (m : Mesh T) (f : E → ℝ → E) (u0 : E) (u : ℝ → E)
    {D : Set E} {L : ℝ}
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ L * ‖x - y‖) {k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k ≤ m.N) (hu : u (m.t k) ∈ D)
    (hV : u (m.t k) + ab1Residual α m.t (fun s => f (u s) s) u0 u k ∈ D) :
    ‖pcResidual α m.t f u0 u k‖ ≤
      ‖am2Residual α m.t (fun s => f (u s) s) u0 u k‖ +
        L * m.h (k - 1) ^ α / Gamma (α + 2) *
          ‖ab1Residual α m.t (fun s => f (u s) s) u0 u k‖ := by
  set R := ab1Residual α m.t (fun s => f (u s) s) u0 u k
  have hdiag : am2Weight α m.t k k = m.h (k - 1) ^ α / Gamma (α + 2) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [am2Weight, lt_irrefl, ite_false, zero_add, show 0 < j + 1 by omega, ite_true,
      Nat.add_sub_cancel]
    exact m.am2Right_diag hα (by omega)
  have hdiag0 : 0 ≤ m.h (k - 1) ^ α / Gamma (α + 2) :=
    div_nonneg (rpow_nonneg (m.h_pos (by omega)).le _) (Gamma_pos_of_pos (by linarith)).le
  have hsplit : pcResidual α m.t f u0 u k =
      am2Residual α m.t (fun s => f (u s) s) u0 u k +
        am2Weight α m.t k k • (f (u (m.t k) + R) (m.t k) - f (u (m.t k)) (m.t k)) := by
    rw [pcResidual, am2Residual, Finset.sum_range_succ, smul_sub]
    abel
  have hsecond : ‖am2Weight α m.t k k • (f (u (m.t k) + R) (m.t k) - f (u (m.t k)) (m.t k))‖ ≤
      L * m.h (k - 1) ^ α / Gamma (α + 2) * ‖R‖ := by
    rw [norm_smul, hdiag, Real.norm_of_nonneg hdiag0]
    calc m.h (k - 1) ^ α / Gamma (α + 2) * ‖f (u (m.t k) + R) (m.t k) - f (u (m.t k)) (m.t k)‖
        ≤ m.h (k - 1) ^ α / Gamma (α + 2) * (L * ‖u (m.t k) + R - u (m.t k)‖) :=
          mul_le_mul_of_nonneg_left (hlip _ hV _ hu _) hdiag0
      _ = L * m.h (k - 1) ^ α / Gamma (α + 2) * ‖R‖ := by
          rw [add_sub_cancel_left]; ring
  rw [hsplit]
  linarith [norm_add_le (am2Residual α m.t (fun s => f (u s) s) u0 u k)
    (am2Weight α m.t k k • (f (u (m.t k) + R) (m.t k) - f (u (m.t k)) (m.t k)))]

omit [CompleteSpace E] in
/-- **Linear interpolation error.** Let `f` be continuous on `[a, b]`, with first derivative
`f1` and second derivative `f2` on `(a, b)`, and let `‖f2‖ ≤ C` there. Then for each
`s ∈ [a, b]`, `‖f(s) - ((b - s)/(b - a) f(a) + (s - a)/(b - a) f(b))‖ ≤ C (s - a)(b - s)/2`.
A norming functional reduces the bound to a real function, which is handled by convexity. -/
lemma norm_sub_linearInterp_le {f f1 f2 : ℝ → E} {a b C : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hf1 : ∀ x ∈ Ioo a b, HasDerivWithinAt f (f1 x) (Ioo a b) x)
    (hf2 : ∀ x ∈ Ioo a b, HasDerivWithinAt f1 (f2 x) (Ioo a b) x)
    (hC : ∀ x ∈ Ioo a b, ‖f2 x‖ ≤ C) {s : ℝ} (hs : s ∈ Icc a b) :
    ‖f s - (((b - s) / (b - a)) • f a + ((s - a) / (b - a)) • f b)‖ ≤
      C * ((s - a) * (b - s)) / 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨ℓ, hℓ1, hℓx⟩ :=
    exists_dual_vector'' ℝ (f s - (((b - s) / (b - a)) • f a + ((s - a) / (b - a)) • f b))
  -- A convex scalar comparison function vanishing at both ends.
  set ψ : ℝ → ℝ := fun y => ℓ (f y) - ((b - y) / (b - a) * ℓ (f a) + (y - a) / (b - a) * ℓ (f b)) -
    C * ((y - a) * (b - y)) / 2 with hψ
  have hconv : ConvexOn ℝ (Icc a b) ψ := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
      (f' := fun y => ℓ (f1 y) - (ℓ (f b) - ℓ (f a)) / (b - a) - C * (a + b - 2 * y) / 2)
      (f'' := fun y => ℓ (f2 y) + C)
    · have hℓf : ContinuousOn (fun y => ℓ (f y)) (Icc a b) := ℓ.continuous.comp_continuousOn hf
      simp only [hψ]
      fun_prop
    · intro x hx
      rw [interior_Icc] at hx ⊢
      have h1 : HasDerivWithinAt (fun y => ℓ (f y)) (ℓ (f1 x)) (Ioo a b) x :=
        ℓ.hasFDerivAt.comp_hasDerivWithinAt x (hf1 x hx)
      have h2 : HasDerivAt (fun y => (b - y) / (b - a) * ℓ (f a) + (y - a) / (b - a) * ℓ (f b))
          ((ℓ (f b) - ℓ (f a)) / (b - a)) x :=
        (((((hasDerivAt_id x).const_sub b).div_const (b - a)).mul_const (ℓ (f a))).add
          ((((hasDerivAt_id x).sub_const a).div_const (b - a)).mul_const (ℓ (f b)))).congr_deriv
          (by field_simp; ring)
      have h3 : HasDerivAt (fun y => C * ((y - a) * (b - y)) / 2) (C * (a + b - 2 * x) / 2) x :=
        (((((hasDerivAt_id x).sub_const a).mul ((hasDerivAt_id x).const_sub b)).const_mul
          C).div_const 2).congr_deriv (by simp only [id]; ring)
      exact (h1.sub h2.hasDerivWithinAt).sub h3.hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx ⊢
      have h1 : HasDerivWithinAt (fun y => ℓ (f1 y)) (ℓ (f2 x)) (Ioo a b) x :=
        ℓ.hasFDerivAt.comp_hasDerivWithinAt x (hf2 x hx)
      have h3 : HasDerivAt (fun y => C * (a + b - 2 * y) / 2) (-C) x :=
        (((((hasDerivAt_id x).const_mul 2).const_sub (a + b)).const_mul C).div_const 2).congr_deriv
          (by ring)
      exact ((h1.sub_const ((ℓ (f b) - ℓ (f a)) / (b - a))).sub h3.hasDerivWithinAt).congr_deriv
        (by ring)
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : |ℓ (f2 x)| ≤ C := by
        calc |ℓ (f2 x)| = ‖ℓ (f2 x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖ℓ‖ * ‖f2 x‖ := ℓ.le_opNorm _
          _ ≤ 1 * C := mul_le_mul hℓ1 (hC x hx) (norm_nonneg _) zero_le_one
          _ = C := one_mul C
      linarith [neg_abs_le (ℓ (f2 x))]
  -- Evaluate the convexity inequality at `s = μ a + ν b`.
  have hμ : 0 ≤ (b - s) / (b - a) := div_nonneg (by linarith [hs.2]) hba.le
  have hν : 0 ≤ (s - a) / (b - a) := div_nonneg (by linarith [hs.1]) hba.le
  have hμν : (b - s) / (b - a) + (s - a) / (b - a) = 1 := by
    field_simp
    ring
  have hpt : ((b - s) / (b - a)) • a + ((s - a) / (b - a)) • b = s := by
    simp only [smul_eq_mul]
    field_simp
    ring
  have hψa : ψ a = 0 := by
    simp only [hψ]
    field_simp
    ring
  have hψb : ψ b = 0 := by
    simp only [hψ]
    field_simp
    ring
  have hle := hconv.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hμ hν hμν
  rw [hpt, hψa, hψb, smul_zero, smul_zero, add_zero] at hle
  have hℓx' : ℓ (f s - (((b - s) / (b - a)) • f a + ((s - a) / (b - a)) • f b)) =
      ψ s + C * ((s - a) * (b - s)) / 2 := by
    simp only [hψ, map_sub, map_add, map_smul, smul_eq_mul]
    ring
  rw [hℓx'] at hℓx
  simp only [RCLike.ofReal_real_eq_id, id] at hℓx
  linarith

/-- **Lemma 3.4** (consistency error for AM2). Under the hypotheses of Theorem 2.2 with
`m = 2`, the AM2 residual is at most
`2 A_{k,0} max_{t ≤ t_1} |g(t) - g(0)| + (1/8) ∑_{1 ≤ i < k} A_{k,i} h_i² ‖g''‖_{L^∞(t_i, t_{i+1})}`.
Here the regularity hypothesis is replaced by its consequence used in the proof: `g` is
continuous on `[0, T]` and twice differentiable on `(0, T]` with `‖g''‖ ≤ G_i` on cell `i`.

The residual is the integral of `I_h g - g` against the kernel. On the first cell
`|g - I_h g| ≤ 2 max_{[0, t_1]} |g - g(0)|`, and on cell `i ≥ 1`
`|g - I_h g| ≤ h_i² G_i / 8` by `norm_sub_linearInterp_le`. -/
theorem am2_consistency (hα : 0 < α) (m : Mesh T) {g u : ℝ → E} {u0 : E}
    (hg : ContinuousOn g (Icc 0 T)) (hg2 : ContDiffOn ℝ 2 g (Ioc 0 T)) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ m.N)
    (hu : u (m.t k) = u0 + ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) • g s)
    {M0 : ℝ} (hM0 : ∀ s ∈ Icc 0 (m.t 1), ‖g s - g 0‖ ≤ M0)
    {G : ℕ → ℝ} (hG : ∀ i, 1 ≤ i → i < k → ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      ‖iteratedDerivWithin 2 g (Ioc 0 T) s‖ ≤ G i) :
    ‖am2Residual α m.t g u0 u k‖ ≤
      2 * ab1Weight α m.t k 0 * M0 +
        1 / 8 * ∑ i ∈ Ico 1 k, ab1Weight α m.t k i * m.h i ^ 2 * G i := by
  -- `P i s` is the linear interpolant of `g` on cell `i`.
  set P : ℕ → ℝ → E := fun i s => ((m.t (i + 1) - s) / (m.t (i + 1) - m.t i)) • g (m.t i) +
    ((s - m.t i) / (m.t (i + 1) - m.t i)) • g (m.t (i + 1)) with hP
  have hlt : ∀ i < k, m.t i < m.t (i + 1) := fun i hi => m.lt_succ i (by omega)
  have hcell : ∀ i < k, Icc (m.t i) (m.t (i + 1)) ⊆ Icc 0 T := fun i hi =>
    Icc_subset_Icc (m.t_nonneg (by omega)) (m.t_le_T (by omega))
  have hint : ∀ i < k, IntervalIntegrable (fun s => kernel α (m.t k - s) • g s) volume
      (m.t i) (m.t (i + 1)) := by
    intro i hi
    exact (intervalIntegrable_kernel hα _ _ _).smul_continuousOn
      ((hg.mono (hcell i hi)).mono (by rw [uIcc_of_le (hlt i hi).le]))
  have hintP : ∀ i, IntervalIntegrable (fun s => kernel α (m.t k - s) • P i s) volume
      (m.t i) (m.t (i + 1)) := fun i =>
    (intervalIntegrable_kernel hα _ _ _).smul_continuousOn (by simp only [hP]; fun_prop)
  -- The AM2 sum integrates the kernel against the piecewise linear interpolant.
  have hsum : ∑ i ∈ range (k + 1), am2Weight α m.t k i • g (m.t i) =
      ∑ i ∈ range k, ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • P i s := by
    have hsplit : ∀ i ∈ range (k + 1), am2Weight α m.t k i • g (m.t i) =
        (if i < k then am2Left α m.t k i else 0) • g (m.t i) +
          (if 0 < i then am2Right α m.t k (i - 1) else 0) • g (m.t i) := fun i _ => by
      rw [am2Weight, add_smul]
    have hL : ∑ i ∈ range (k + 1), (if i < k then am2Left α m.t k i else 0) • g (m.t i) =
        ∑ i ∈ range k, am2Left α m.t k i • g (m.t i) := by
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ite_false, zero_smul, add_zero]
      exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])
    have hR : ∑ i ∈ range (k + 1), (if 0 < i then am2Right α m.t k (i - 1) else 0) • g (m.t i) =
        ∑ i ∈ range k, am2Right α m.t k i • g (m.t (i + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [lt_irrefl, ite_false, zero_smul, add_zero]
      exact Finset.sum_congr rfl (fun i _ => by simp)
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hL, hR, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [am2Left, am2Right, ← intervalIntegral.integral_smul_const,
      ← intervalIntegral.integral_smul_const, ← intervalIntegral.integral_add
        ((m.intervalIntegrable_hat_kernel hα k i _).smul_continuousOn continuousOn_const)
        ((m.intervalIntegrable_hat_kernel' hα k i _).smul_continuousOn continuousOn_const)]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [hP]
    module
  have hsplit : ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) • g s =
      ∑ i ∈ range k, ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • g s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint, m.t_zero]
  -- The residual integrates the kernel against the interpolation error.
  have hres : am2Residual α m.t g u0 u k =
      ∑ i ∈ range k, ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • (P i s - g s) := by
    rw [am2Residual, hu, add_sub_add_left_eq_sub, hsum, hsplit, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← intervalIntegral.integral_sub (hintP i) (hint i (Finset.mem_range.mp hi))]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [smul_sub]
  -- A pointwise bound `B` on the interpolation error gives the cell bound `A_{k,i} B`.
  have hcellbound : ∀ i < k, ∀ B : ℝ, (∀ s ∈ Icc (m.t i) (m.t (i + 1)), ‖P i s - g s‖ ≤ B) →
      ‖∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • (P i s - g s)‖ ≤
        ab1Weight α m.t k i * B := by
    intro i hi B hB
    calc ‖∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • (P i s - g s)‖
        ≤ ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) * B := by
          apply intervalIntegral.norm_integral_le_of_norm_le (hlt i hi).le
          · refine Filter.Eventually.of_forall fun s hs => ?_
            have hsk : s ≤ m.t k := hs.2.trans (m.t_le_t hi hk)
            have hK := kernel_nonneg hα (by linarith : 0 ≤ m.t k - s)
            rw [norm_smul, Real.norm_of_nonneg hK]
            exact mul_le_mul_of_nonneg_left (hB s ⟨hs.1.le, hs.2⟩) hK
          · exact (intervalIntegrable_kernel hα _ _ _).mul_const _
      _ = ab1Weight α m.t k i * B := by
          rw [intervalIntegral.integral_mul_const, ab1Weight_eq_integral hα]
  -- First cell: `|g - I_h g| ≤ 2 max_{[0, t₁]} |g - g(0)|`.
  have hB0 : ∀ s ∈ Icc (m.t 0) (m.t (0 + 1)), ‖P 0 s - g s‖ ≤ 2 * M0 := by
    intro s hs
    have h01 : m.t 0 < m.t 1 := hlt 0 (by omega)
    have hh : 0 < m.t 1 - m.t 0 := sub_pos.mpr h01
    rw [zero_add] at hs
    have hs0 : s ∈ Icc 0 (m.t 1) := by rw [← m.t_zero]; exact hs
    have e1 : ‖g s - g 0‖ ≤ M0 := hM0 s hs0
    have e2 : ‖g (m.t 1) - g 0‖ ≤ M0 := hM0 _ ⟨hs0.1.trans hs0.2, le_rfl⟩
    have hM0' : 0 ≤ M0 := (norm_nonneg _).trans e1
    set μ := (m.t 1 - s) / (m.t 1 - m.t 0) with hμdef
    set ν := (s - m.t 0) / (m.t 1 - m.t 0) with hνdef
    have hμ : 0 ≤ μ := div_nonneg (by linarith [hs.2]) hh.le
    have hν : 0 ≤ ν := div_nonneg (by linarith [hs.1]) hh.le
    have hμν : μ + ν = 1 := by
      rw [hμdef, hνdef]
      field_simp
      ring
    have hP0 : P 0 s = μ • g (m.t 0) + ν • g (m.t 1) := rfl
    have hexp : P 0 s - g s = μ • (g (m.t 0) - g s) + ν • (g (m.t 1) - g s) := by
      have hgs : g s = μ • g s + ν • g s := by rw [← add_smul, hμν, one_smul]
      rw [hP0, smul_sub, smul_sub]
      conv_lhs => rw [hgs]
      abel
    calc ‖P 0 s - g s‖ = ‖μ • (g (m.t 0) - g s) + ν • (g (m.t 1) - g s)‖ := by rw [hexp]
      _ ≤ μ * ‖g (m.t 0) - g s‖ + ν * ‖g (m.t 1) - g s‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hμ, Real.norm_of_nonneg hν]
      _ ≤ μ * M0 + ν * (2 * M0) := by
          gcongr
          · rw [m.t_zero, norm_sub_rev]
            exact e1
          · calc ‖g (m.t 1) - g s‖ ≤ ‖g (m.t 1) - g 0‖ + ‖g 0 - g s‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ M0 + M0 := by
                  rw [norm_sub_rev (g 0)]
                  exact add_le_add e2 e1
              _ = 2 * M0 := by ring
      _ ≤ 2 * M0 := by nlinarith [mul_nonneg hμ hM0']
  -- Later cells: `|g - I_h g| ≤ h_i² ‖g''‖ / 8`.
  have hBi : ∀ i, 1 ≤ i → i < k → ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      ‖P i s - g s‖ ≤ m.h i ^ 2 / 8 * G i := by
    intro i hi1 hik s hs
    have hab := hlt i hik
    have ha0 : 0 < m.t i := by
      have := m.t_lt_t (show 0 < i by omega) (show i ≤ m.N by omega)
      rwa [m.t_zero] at this
    have hsub : Ioo (m.t i) (m.t (i + 1)) ⊆ Ioc 0 T := fun x hx =>
      ⟨ha0.trans hx.1, hx.2.le.trans (m.t_le_T (by omega))⟩
    have hd1 : DifferentiableOn ℝ g (Ioc 0 T) := hg2.differentiableOn (by norm_num)
    have hd2 : DifferentiableOn ℝ (derivWithin g (Ioc 0 T)) (Ioc 0 T) :=
      (hg2.derivWithin (uniqueDiffOn_Ioc 0 T) (m := 1) (by norm_num)).differentiableOn
        (by norm_num)
    have hd2' : iteratedDerivWithin 2 g (Ioc 0 T) =
        derivWithin (derivWithin g (Ioc 0 T)) (Ioc 0 T) := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hGi : 0 ≤ G i := (norm_nonneg _).trans (hG i hi1 hik (m.t i) ⟨le_rfl, hab.le⟩)
    have key := norm_sub_linearInterp_le hab (hg.mono (hcell i hik))
      (f1 := derivWithin g (Ioc 0 T)) (f2 := iteratedDerivWithin 2 g (Ioc 0 T))
      (fun x hx => ((hd1 x (hsub hx)).hasDerivWithinAt).mono hsub)
      (fun x hx => by
        rw [hd2']
        exact ((hd2 x (hsub hx)).hasDerivWithinAt).mono hsub)
      (fun x hx => hG i hi1 hik x (Ioo_subset_Icc_self hx)) hs
    have hquad : (s - m.t i) * (m.t (i + 1) - s) ≤ m.h i ^ 2 / 4 := by
      simp only [Mesh.h]
      nlinarith [sq_nonneg (2 * s - m.t i - m.t (i + 1))]
    rw [norm_sub_rev]
    calc ‖g s - P i s‖ ≤ G i * ((s - m.t i) * (m.t (i + 1) - s)) / 2 := key
      _ ≤ m.h i ^ 2 / 8 * G i := by nlinarith [mul_le_mul_of_nonneg_left hquad hGi]
  -- Sum the cell bounds.
  rw [hres, Finset.sum_range_eq_add_Ico _ (by omega : 0 < k)]
  have hrest : ∀ i ∈ Finset.Ico 1 k,
      ‖∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • (P i s - g s)‖ ≤
        ab1Weight α m.t k i * (m.h i ^ 2 / 8 * G i) := fun i hi =>
    hcellbound i (Finset.mem_Ico.mp hi).2 _
      (hBi i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (hcellbound 0 (by omega) (2 * M0) hB0)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum hrest))).trans_eq ?_
  rw [Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

end CaputoDiffEq
