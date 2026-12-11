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
* `am2_consistency` states Lemma 3.4.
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

/-- **Lemma 3.4** (consistency error for AM2). Under the hypotheses of Theorem 2.2 with
`m = 2`, the AM2 residual is at most
`2 A_{k,0} max_{t ≤ t_1} |g(t) - g(0)| + (1/8) ∑_{1 ≤ i < k} A_{k,i} h_i² ‖g''‖_{L^∞(t_i, t_{i+1})}`.
Here the regularity hypothesis is replaced by its consequence used in the proof: `g` is
continuous on `[0, T]` and twice differentiable on `(0, T]` with `‖g''‖ ≤ G_i` on cell `i`.

Stated only. -/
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
  sorry

end CaputoDiffEq
