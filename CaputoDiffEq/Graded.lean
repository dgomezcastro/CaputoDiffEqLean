import CaputoDiffEq.Consistency

/-!
# Graded meshes (Section 7)

* `graded_rates_ab1`, `graded_rates_am2` and `graded_rates_pc` state Lemma 7.1 for the
  AB1, AM2 and predictor–corrector schemes on `t_n = T (n/N)^r`.
* For Corollary 7.2 we prove that `c_{α,σ} = ∫₀¹ K_α(1 - s)(s^σ - s) ds > 0`
  (`sharpnessConstant_pos`), that for `f(u, t) = t^σ` and `u₀ = 0` the first PC step
  misses the exact value by exactly `c_{α,σ} h₀^{α+σ}` (`pc_first_step_error`), and
  hence that a grading `r < (1 + α)/(α + σ)` loses the order `1 + α`
  (`pc_graded_not_full_order`).
-/

open Real MeasureTheory intervalIntegral Set Finset Filter

namespace CaputoDiffEq

variable {T α : ℝ}

/-- The constant `c_{α,σ} = ∫₀¹ K_α(1 - s)(s^σ - s) ds` of Corollary 7.2. -/
noncomputable def sharpnessConstant (α σ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, kernel α (1 - s) * (s ^ σ - s)

/-- `c_{α,σ} > 0` for `0 < σ < 1`: the chord of the strictly concave `s^σ` lies below it. -/
theorem sharpnessConstant_pos (hα : 0 < α) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    0 < sharpnessConstant α σ := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (intervalIntegrable_kernel hα 1 0 1).mul_continuousOn
      ((continuousOn_id.rpow_const fun _ _ => Or.inr hσ0.le).sub continuousOn_id)
  · intro s hs
    apply mul_pos (kernel_pos hα (by linarith [hs.2]))
    have := rpow_lt_rpow_of_exponent_gt hs.1 hs.2 hσ1
    rw [rpow_one] at this
    linarith
  · norm_num

/-- The first predictor–corrector step for `f(u, t) = t^σ` from `u(0) = 0` on the cell
`[0, h]`: the exact value `∫₀^h K_α(h - s) s^σ ds` exceeds the corrected value
`∫₀^h K_α(h - s) (s/h) h^σ ds` by `c_{α,σ} h^{α+σ}`. -/
theorem pc_first_step_error (hα : 0 < α) {σ : ℝ} (hσ : 0 < σ) {h : ℝ} (hh : 0 < h) :
    (∫ s in (0 : ℝ)..h, kernel α (h - s) * s ^ σ) -
        ∫ s in (0 : ℝ)..h, kernel α (h - s) * (s / h * h ^ σ) =
      sharpnessConstant α σ * h ^ (α + σ) := by
  have hint1 : IntervalIntegrable (fun s => kernel α (h - s) * s ^ σ) volume 0 h :=
    (intervalIntegrable_kernel hα h 0 h).mul_continuousOn
      (continuousOn_id.rpow_const fun _ _ => Or.inr hσ.le)
  have hint2 : IntervalIntegrable (fun s => kernel α (h - s) * (s / h * h ^ σ)) volume 0 h :=
    (intervalIntegrable_kernel hα h 0 h).mul_continuousOn
      ((continuousOn_id.div_const h).mul continuousOn_const)
  rw [← intervalIntegral.integral_sub hint1 hint2]
  -- Substitute `s = h x`.
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun s => kernel α (h - s) * s ^ σ - kernel α (h - s) * (s / h * h ^ σ)) hh.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one] at hsub
  have hmain : (∫ s in (0 : ℝ)..h, kernel α (h - s) * s ^ σ - kernel α (h - s) * (s / h * h ^ σ)) =
      h * ∫ x in (0 : ℝ)..1, kernel α (h - h * x) * (h * x) ^ σ -
        kernel α (h - h * x) * (h * x / h * h ^ σ) := by
    rw [hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  rw [hmain, sharpnessConstant, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
  simp only [kernel]
  have h1 : h - h * x = h * (1 - x) := by ring
  rw [h1, mul_rpow hh.le hx1, mul_rpow hh.le hx0]
  have hpow : h ^ (α + σ) = h ^ (α - 1) * h ^ σ * h := by
    rw [← rpow_add hh, ← rpow_add_one hh.ne']; ring_nf
  rw [hpow]
  field_simp

/-- For `f(u, t) = t^σ` and `u₀ = 0`, the exact solution at the first node exceeds the
first predictor–corrector value `pcSeq … 1` by `c_{α,σ} h₀^{α+σ}`. -/
theorem pc_tpow_first_node_error (hα : 0 < α) {σ : ℝ} (hσ : 0 < σ) (m : Mesh T)
    (hN : 1 ≤ m.N) :
    (∫ s in (0 : ℝ)..m.t 1, kernel α (m.t 1 - s) * s ^ σ) -
        pcSeq α m.t (fun _ t => t ^ σ) 0 1 =
      sharpnessConstant α σ * m.h 0 ^ (α + σ) := by
  have h1 : 0 < m.t 1 := by simpa [m.t_zero] using m.lt_succ 0 (by omega)
  have hpc : pcSeq α m.t (fun _ t => t ^ σ) 0 1 =
      ∫ s in (0 : ℝ)..m.t 1, kernel α (m.t 1 - s) * (s / m.t 1 * m.t 1 ^ σ) := by
    rw [(pcSeq_isPCSolution α m (fun _ t => t ^ σ) 0).2 1 le_rfl hN]
    simp only [am2Sum, Finset.sum_range_one, m.t_zero, zero_rpow hσ.ne', smul_eq_mul, mul_zero,
      zero_add]
    have hw : am2Weight α m.t 1 1 = am2Right α m.t 1 0 := by simp [am2Weight]
    rw [hw, am2Right, m.t_zero, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [sub_zero, zero_add]
    ring
  rw [hpc, pc_first_step_error hα hσ h1, Mesh.h, m.t_zero, sub_zero]

/-- **Corollary 7.2**, necessity. Let `0 < σ < 1` and let `r ≥ 1` be below the threshold,
`r (α + σ) < 1 + α`. For `f(u, t) = t^σ` and `u₀ = 0`, the first-node error
`c_{α,σ} h₀^{α+σ}` of the predictor–corrector on the graded mesh with `N` intervals,
`h₀ = T N^{-r}`, is not `O(N^{-(1+α)})`. -/
theorem pc_graded_not_full_order (hα : 0 < α) {σ r : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hT : 0 < T) (hr : r * (α + σ) < 1 + α) (C : ℝ) :
    ∃ N : ℕ, 0 < N ∧
      C * (N : ℝ) ^ (-(1 + α)) < sharpnessConstant α σ * (T * (N : ℝ) ^ (-r)) ^ (α + σ) := by
  have hc := sharpnessConstant_pos hα hσ0 hσ1
  set c := sharpnessConstant α σ
  set γ := 1 + α - r * (α + σ) with hγ
  have hγpos : 0 < γ := by linarith
  -- `N^γ → ∞`, so eventually `N^γ > C / (c T^{α+σ})`.
  have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγpos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop (C / (c * T ^ (α + σ)))).and
    (eventually_gt_atTop 0) |>.exists
  refine ⟨N, hN.2, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN.2
  have hcT : 0 < c * T ^ (α + σ) := mul_pos hc (rpow_pos_of_pos hT _)
  have hkey : C < c * T ^ (α + σ) * (N : ℝ) ^ γ := by
    have := hN.1
    rw [div_lt_iff₀ hcT] at this
    linarith
  -- Rewrite both sides with a common power of `N`.
  have hlhs : (T * (N : ℝ) ^ (-r)) ^ (α + σ) = T ^ (α + σ) * (N : ℝ) ^ (-(r * (α + σ))) := by
    rw [mul_rpow hT.le (rpow_nonneg hNpos.le _), ← rpow_mul hNpos.le]; ring_nf
  have hsplit : (N : ℝ) ^ (-(r * (α + σ))) = (N : ℝ) ^ γ * (N : ℝ) ^ (-(1 + α)) := by
    rw [← rpow_add hNpos, hγ]; ring_nf
  rw [hlhs, hsplit]
  have hNa : 0 < (N : ℝ) ^ (-(1 + α)) := rpow_pos_of_pos hNpos _
  nlinarith

/-- **Lemma 7.1** for the predictor–corrector scheme. Let `f(·, t)` be `L`-Lipschitz on a
set `D` containing the computed values, their predictors and the exact values. Let the
forcing `g(t) = f(u(t), t)` be twice continuously differentiable on `(0, T]` and satisfy
`|g^{(j)}(t)| ≤ C_j t^{σ-j}` there for `j = 1, 2` and some `0 < σ ≤ 1`. On the graded mesh `t_n = T (n/N)^r`, `r ≥ 1`, for all
sufficiently large `N`, the maximum nodal error is at most
`C N^{-min(r(α + σ), 1 + α)}`, with `C` depending only on `T, r, α, σ, L, C₁, C₂`.

Stated only. -/
theorem graded_rates_pc (hα0 : 0 < α) (hα1 : α < 1) {σ r L C₁ C₂ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hr : 1 ≤ r) (hT : 0 < T) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, ∀ hN : N₀ ≤ N, ∀ hN0 : 0 < N,
      ∀ (f : ℝ → ℝ → ℝ) (u0 : ℝ) (u : ℝ → ℝ) (D : Set ℝ),
        IsVolterraSolution α T f u0 u →
        (∀ x ∈ D, ∀ y ∈ D, ∀ s, |f x s - f y s| ≤ L * |x - y|) →
        ContDiffOn ℝ 2 (fun s => f (u s) s) (Ioc 0 T) →
        (∀ t ∈ Ioc 0 T, |derivWithin (fun s => f (u s) s) (Ioc 0 T) t| ≤ C₁ * t ^ (σ - 1) ∧
          |iteratedDerivWithin 2 (fun s => f (u s) s) (Ioc 0 T) t| ≤ C₂ * t ^ (σ - 2)) →
        (∀ n ≤ N, pcSeq α (gradedMesh hT r (by linarith) N hN0).t f u0 n ∈ D ∧
          pcPredictor α (gradedMesh hT r (by linarith) N hN0).t f u0
            (pcSeq α (gradedMesh hT r (by linarith) N hN0).t f u0) n ∈ D ∧
          u ((gradedMesh hT r (by linarith) N hN0).t n) ∈ D) →
        ∀ n ≤ N, |pcSeq α (gradedMesh hT r (by linarith) N hN0).t f u0 n -
            u ((gradedMesh hT r (by linarith) N hN0).t n)| ≤
          C * (N : ℝ) ^ (-min (r * (α + σ)) (1 + α)) := by
  sorry

/-- **Lemma 7.1** for AB1: under the hypotheses of `graded_rates_pc` with `j = 1` only, so
that `g` need only be continuously differentiable on `(0, T]`, the AB1 nodal error on the
graded mesh is at most `C N^{-min(r(α + σ), 1)}`.

Stated only. -/
theorem graded_rates_ab1 (hα0 : 0 < α) (hα1 : α < 1) {σ r L C₁ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hr : 1 ≤ r) (hT : 0 < T) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, ∀ hN : N₀ ≤ N, ∀ hN0 : 0 < N,
      ∀ (f : ℝ → ℝ → ℝ) (u0 : ℝ) (u : ℝ → ℝ) (D : Set ℝ),
        IsVolterraSolution α T f u0 u →
        (∀ x ∈ D, ∀ y ∈ D, ∀ s, |f x s - f y s| ≤ L * |x - y|) →
        ContDiffOn ℝ 1 (fun s => f (u s) s) (Ioc 0 T) →
        (∀ t ∈ Ioc 0 T, |derivWithin (fun s => f (u s) s) (Ioc 0 T) t| ≤ C₁ * t ^ (σ - 1)) →
        (∀ n ≤ N, ab1Seq α (gradedMesh hT r (by linarith) N hN0).t f u0 n ∈ D ∧
          u ((gradedMesh hT r (by linarith) N hN0).t n) ∈ D) →
        ∀ n ≤ N, |ab1Seq α (gradedMesh hT r (by linarith) N hN0).t f u0 n -
            u ((gradedMesh hT r (by linarith) N hN0).t n)| ≤
          C * (N : ℝ) ^ (-min (r * (α + σ)) 1) := by
  sorry

/-- **Lemma 7.1** for AM2: under the hypotheses of `graded_rates_pc`, every AM2 solution on
the graded mesh whose values lie in `D` has nodal error at most `C N^{-min(r(α + σ), 2)}`.

Stated only. -/
theorem graded_rates_am2 (hα0 : 0 < α) (hα1 : α < 1) {σ r L C₁ C₂ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hr : 1 ≤ r) (hT : 0 < T) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, ∀ hN : N₀ ≤ N, ∀ hN0 : 0 < N,
      ∀ (f : ℝ → ℝ → ℝ) (u0 : ℝ) (u : ℝ → ℝ) (D : Set ℝ) (U : ℕ → ℝ),
        IsVolterraSolution α T f u0 u →
        (∀ x ∈ D, ∀ y ∈ D, ∀ s, |f x s - f y s| ≤ L * |x - y|) →
        ContDiffOn ℝ 2 (fun s => f (u s) s) (Ioc 0 T) →
        (∀ t ∈ Ioc 0 T, |derivWithin (fun s => f (u s) s) (Ioc 0 T) t| ≤ C₁ * t ^ (σ - 1) ∧
          |iteratedDerivWithin 2 (fun s => f (u s) s) (Ioc 0 T) t| ≤ C₂ * t ^ (σ - 2)) →
        IsAM2Solution α (gradedMesh hT r (by linarith) N hN0) f u0 U →
        (∀ n ≤ N, U n ∈ D ∧ u ((gradedMesh hT r (by linarith) N hN0).t n) ∈ D) →
        ∀ n ≤ N, |U n - u ((gradedMesh hT r (by linarith) N hN0).t n)| ≤
          C * (N : ℝ) ^ (-min (r * (α + σ)) 2) := by
  sorry

end CaputoDiffEq
