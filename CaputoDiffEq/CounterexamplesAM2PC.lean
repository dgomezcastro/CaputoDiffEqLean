import CaputoDiffEq.DerivativesAM2PC

set_option autoImplicit false

/-!
# Counterexamples for AM2 and the predictor–corrector (Section 6 and Appendix B)

This file formalizes the two examples of Section 6 of the manuscript whose proofs are in
Appendix B: the AM2 two-step example after Theorem 6.9 (Appendix B.4) and Remark 6.11
(Appendix B.5). Every step of the two proofs is proved; nothing is assumed.

## The AM2 two-step example (after Theorem 6.9)

For `f ≡ 1` and `u₀ = 0`:

* the AM2 values are exact, `U_k = t_k^α/Γ(1+α)`, on every mesh (`am2_const_exact`,
  `am2_const_isAM2Solution`);
* if `h₀ = ℓ²`, then `V₀ = ℓ^{2α-2}/Γ(1+α)` (`am2_const_slope_zero`); if moreover `h₁ = ℓ`,
  then `0 ≤ V₁ ≤ ℓ^{α-1}/Γ(1+α)` (`am2_const_slope_one`);
* for `0 < ℓ ≤ 2^{-1/(1-α)}`, every mesh whose first two steps are `ℓ²` and `ℓ` satisfies
  `ℓ^{α-1}/Γ(1+α) ≤ t₂^{2-α} |2(V₁ - V₀)/(h₀ + h₁)| ≤ 2^{2-α} ℓ^{α-1}/Γ(1+α)`, whatever the
  remaining steps (`am2_two_step_example`; the bounds for `0 < ℓ ≤ 1` are
  `am2_two_step_secondDiff_ge` and `am2_two_step_secondDiff_le`);
* the meshes `twoStepMesh hT k` of `[0, T]` (steps `ℓ_k², ℓ_k, …, ℓ_k, 2ℓ_k - ℓ_k²`) form a
  refining family of nondecreasing meshes with `ℓ_k → 0`, on which the second-difference
  bound of Theorem 6.9 fails for every constant (`am2_secondDiffBound_fails`).

## Remark 6.11 (repeated step reductions at a positive time)

The system `ᶜDᵅ x = t`, `ᶜDᵅ y = x` with zero initial data has states in `ℝ × ℝ` and forcing
`chainForcing`. On every mesh:

* the corrected `x` values of PC are exact, `X_k = t_k^{1+α}/Γ(2+α)` (`pc_chain_fst`);
* the error `R(t_k)` of the AB1 predictor for `x` (`predictorErrorX`,
  `pcPredictor_chain_fst`) is `-(K_α * η_h)(t_k)`, written as `-∑_{i<k} h_i C_{k,i+1}`
  (`predictorErrorX_eq`), and the `y` values are `Y_k = (K_α * I_h x)(t_k) + a_k R(t_k)`, as in
  (B.7) (`pc_chain_snd`);
* if every step is at most `H`, then `|R(t_{k+1}) - R(t_k)| ≤ 2H h_k^α/Γ(1+α)`
  (`predictorErrorX_succ_sub_le`);
* the AM2 quadrature `(K_α * I_h x)(t_k)` of the exact `x` values has slopes in
  `[0, K_{α+1}(T)²]` (`am2Quad_exact_x_succ_sub`).

The mesh of the proof is `reductionMesh p J` on `[0, 1]`, with `H = 2^{-(p+1)}`: steps `H` up
to `t = 1/2`, then the steps `H/2, H/4, …, ℓ = H/2^J`, then steps `ℓ` up to `t = 1`. Its step
ratios lie in `[1/2, 1]` (`reductionStep_ratio`). At its nodes `t_n ≥ 1/2`,
`|R(t_n)| ≥ K_α(1) H/4` (`reduction_predictorErrorX_abs_ge`). On the first cell of length
`ℓ`, whose endpoint weights are `(2ℓ)^α/Γ(2+α)` and `ℓ^α/Γ(2+α)`, the PC slope of `y` is at
least `(H ℓ^{α-1}/Γ(α+2)) ((2^α - 1) K_α(1)/4 - 2ℓ^α/Γ(1+α))` (`reduction_pc_slope_ge`).

The family `reductionFamily q` takes `ℓ = H^q`. For `q ≥ 2` and all large `p`, the slope is
at least `c H ℓ^{α-1}` with `c = (2^α - 1) K_α(1)/(8Γ(α+2))` (`reductionFamily_slope_ge`).
For an integer `q > 1/(1-α)` this tends to infinity: the family is refining, its step ratios
lie in `[1/2, 1]`, and the PC slopes of `y` are unbounded near `t = 1/2`
(`pc_step_reductions`, Remark 6.11). With the exact solution
`(t^{1+α}/Γ(2+α), t^{1+2α}/Γ(2+2α))` (`chainSolution`, `chainSolution_isVolterraSolution`),
the PC slopes therefore do not converge to `u'` away from `t = 0`
(`pc_step_reductions_not_derivativeConvergence`). Theorem 6.10 does not apply to these meshes
because they violate (6.8) for every constant (`reductionFamily_not_pastSteps`).
-/

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq.CounterexamplesAM2PC

variable {α : ℝ}

/-! ## Meshes with prescribed steps -/

/-- The mesh with positive steps `h₀, …, h_{N-1}` adding up to `T`:
`t_k = h₀ + ⋯ + h_{k-1}`. -/
noncomputable def meshOfSteps {T : ℝ} (N : ℕ) (h : ℕ → ℝ) (hpos : ∀ i < N, 0 < h i)
    (hsum : ∑ i ∈ range N, h i = T) : Mesh T where
  N := N
  t k := ∑ i ∈ range k, h i
  t_zero := by simp
  t_last := hsum
  lt_succ i hi := by rw [Finset.sum_range_succ]; linarith [hpos i hi]

lemma meshOfSteps_h {T : ℝ} (N : ℕ) (h : ℕ → ℝ) (hpos : ∀ i < N, 0 < h i)
    (hsum : ∑ i ∈ range N, h i = T) (i : ℕ) : (meshOfSteps N h hpos hsum).h i = h i := by
  simp [Mesh.h, meshOfSteps, Finset.sum_range_succ]

/-! ## The AM2 two-step example (after Theorem 6.9) -/

/-- For `f ≡ 1` and `u₀ = 0`, the AM2 values are exact: `U_k = t_k^α/Γ(1+α)`. -/
theorem am2_const_exact {T : ℝ} (hα : 0 < α) (m : Mesh T) {U : ℕ → ℝ}
    (hU : IsAM2Solution α m (fun _ _ => (1 : ℝ)) 0 U) {k : ℕ} (hk : k ≤ m.N) :
    U k = kernelInt α (m.t k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [hU.1, m.t_zero, kernelInt_zero hα]
  · rw [hU.2 k hk0 hk, ← m.sum_am2Weight hα hk, Finset.sum_range_succ, am2Sum]
    simp

/-- The values `U_k = t_k^α/Γ(1+α)` solve AM2 for `f ≡ 1` and `u₀ = 0`. -/
lemma am2_const_isAM2Solution {T : ℝ} (hα : 0 < α) (m : Mesh T) :
    IsAM2Solution α m (fun _ _ => (1 : ℝ)) 0 (fun k => kernelInt α (m.t k)) := by
  refine ⟨by simp [m.t_zero, kernelInt_zero hα], fun k _ hk => ?_⟩
  dsimp only
  rw [← m.sum_am2Weight hα hk, Finset.sum_range_succ, am2Sum]
  simp

/-- If the first step is `h₀ = ℓ²`, the first AM2 slope is `V₀ = ℓ^{2α-2}/Γ(1+α)`. -/
theorem am2_const_slope_zero {T : ℝ} (hα : 0 < α) (m : Mesh T) {U : ℕ → ℝ}
    (hU : IsAM2Solution α m (fun _ _ => (1 : ℝ)) 0 U) (hN : 1 ≤ m.N) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h0 : m.h 0 = ℓ ^ 2) :
    m.slope U 0 = ℓ ^ (2 * α - 2) / Gamma (α + 1) := by
  have ht1 : m.t 1 = ℓ ^ 2 := by
    have := h0; simp only [Mesh.h, zero_add, m.t_zero, sub_zero] at this; exact this
  rw [Mesh.slope, am2_const_exact hα m hU hN, am2_const_exact hα m hU (Nat.zero_le _), m.t_zero,
    kernelInt_zero hα, h0, ht1, kernelInt, sub_zero, smul_eq_mul]
  have h2 : (ℓ ^ 2) ^ α = ℓ ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]; norm_num
  have h3 : ℓ ^ (2 * α - 2) = ℓ ^ (2 * α) * (ℓ ^ 2)⁻¹ := by
    rw [Real.rpow_sub hℓ, Real.rpow_two, div_eq_mul_inv]
  rw [h2, h3]
  ring

/-- If the first two steps are `ℓ²` and `ℓ`, the second AM2 slope satisfies
`0 ≤ V₁ ≤ ℓ^{α-1}/Γ(1+α)`, so `V₁ = O(ℓ^{α-1})`. -/
theorem am2_const_slope_one {T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T) {U : ℕ → ℝ}
    (hU : IsAM2Solution α m (fun _ _ => (1 : ℝ)) 0 U) (hN : 2 ≤ m.N) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h0 : m.h 0 = ℓ ^ 2) (h1 : m.h 1 = ℓ) :
    0 ≤ m.slope U 1 ∧ m.slope U 1 ≤ ℓ ^ (α - 1) / Gamma (α + 1) := by
  have ht1 : m.t 1 = ℓ ^ 2 := by
    have := h0; simp only [Mesh.h, zero_add, m.t_zero, sub_zero] at this; exact this
  have ht2 : m.t 2 = ℓ ^ 2 + ℓ := by
    have := h1; simp only [Mesh.h] at this; rw [ht1] at this; linarith
  have hΓ : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  have hslope : m.slope U 1 = ℓ⁻¹ * ((ℓ ^ 2 + ℓ) ^ α - (ℓ ^ 2) ^ α) / Gamma (α + 1) := by
    rw [Mesh.slope, am2_const_exact hα0 m hU hN, am2_const_exact hα0 m hU (by omega), h1, ht1,
      ht2, kernelInt, kernelInt, smul_eq_mul]
    ring
  have hℓ2 : 0 ≤ ℓ ^ 2 := by positivity
  have hmono : (ℓ ^ 2) ^ α ≤ (ℓ ^ 2 + ℓ) ^ α :=
    Real.rpow_le_rpow hℓ2 (by linarith) hα0.le
  have hsub : (ℓ ^ 2 + ℓ) ^ α ≤ (ℓ ^ 2) ^ α + ℓ ^ α :=
    Real.rpow_add_le_add_rpow hℓ2 hℓ.le hα0.le hα1.le
  have hinv : ℓ⁻¹ * ℓ ^ α = ℓ ^ (α - 1) := by
    rw [Real.rpow_sub_one hℓ.ne']; field_simp
  rw [hslope]
  constructor
  · apply div_nonneg _ hΓ.le
    exact mul_nonneg (inv_nonneg.mpr hℓ.le) (by linarith)
  · apply div_le_div_of_nonneg_right _ hΓ.le
    rw [← hinv]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hℓ.le)

/-- For `f ≡ 1`, `u₀ = 0` and first steps `ℓ²`, `ℓ` with `0 < ℓ ≤ 1`, the weighted second
divided difference of the AM2 values at `t₁` is `2 t₂^{1-α} (V₀ - V₁)`, with `V₀ ≥ V₁`. -/
lemma am2_two_step_weighted_eq {T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T)
    {U : ℕ → ℝ} (hU : IsAM2Solution α m (fun _ _ => (1 : ℝ)) 0 U) (hN : 2 ≤ m.N) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (h0 : m.h 0 = ℓ ^ 2) (h1 : m.h 1 = ℓ) :
    0 ≤ m.slope U 0 - m.slope U 1 ∧
      m.t 2 ^ (2 - α) * ‖m.secondDiff U 1‖ =
        2 * m.t 2 ^ (1 - α) * (m.slope U 0 - m.slope U 1) := by
  have ht1 : m.t 1 = ℓ ^ 2 := by
    have := h0; simp only [Mesh.h, zero_add, m.t_zero, sub_zero] at this; exact this
  have ht2 : m.t 2 = ℓ ^ 2 + ℓ := by
    have := h1; simp only [Mesh.h] at this; rw [ht1] at this; linarith
  have hΓ : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  have hV0 := am2_const_slope_zero hα0 m hU (by omega) hℓ h0
  obtain ⟨-, hV1⟩ := am2_const_slope_one hα0 hα1 m hU hN hℓ h0 h1
  have hpow : ℓ ^ (α - 1) ≤ ℓ ^ (2 * α - 2) :=
    Real.rpow_le_rpow_of_exponent_ge hℓ hℓ1 (by linarith)
  have hdiff0 : 0 ≤ m.slope U 0 - m.slope U 1 := by
    have : ℓ ^ (α - 1) / Gamma (α + 1) ≤ ℓ ^ (2 * α - 2) / Gamma (α + 1) :=
      div_le_div_of_nonneg_right hpow hΓ.le
    rw [hV0]; linarith
  refine ⟨hdiff0, ?_⟩
  have ht2pos : 0 < m.t 2 := by rw [ht2]; positivity
  have hsd : m.secondDiff U 1 = (2 / m.t 2) * (m.slope U 1 - m.slope U 0) := by
    simp only [Mesh.secondDiff, Nat.sub_self, smul_eq_mul, h0, h1, ht2]
  rw [hsd, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), abs_sub_comm,
    abs_of_nonneg hdiff0, show 2 - α = (1 - α) + 1 by ring, Real.rpow_add ht2pos, Real.rpow_one]
  field_simp

/-- **The two-step example after Theorem 6.9**, explicit lower bound. For `f ≡ 1` and
`u₀ = 0`, on every mesh whose first two steps are `ℓ²` and `ℓ` with `0 < ℓ ≤ 1`, the weighted
second divided difference of the AM2 values at `t₁` satisfies
`t₂^{2-α} |2(V₁ - V₀)/(h₀ + h₁)| ≥ 2(ℓ^{α-1} - 1)/Γ(1+α)`. -/
theorem am2_two_step_secondDiff_ge {T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T)
    {U : ℕ → ℝ} (hU : IsAM2Solution α m (fun _ _ => (1 : ℝ)) 0 U) (hN : 2 ≤ m.N) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (h0 : m.h 0 = ℓ ^ 2) (h1 : m.h 1 = ℓ) :
    2 * (ℓ ^ (α - 1) - 1) / Gamma (α + 1) ≤ m.t 2 ^ (2 - α) * ‖m.secondDiff U 1‖ := by
  have ht1 : m.t 1 = ℓ ^ 2 := by
    have := h0; simp only [Mesh.h, zero_add, m.t_zero, sub_zero] at this; exact this
  have ht2 : m.t 2 = ℓ ^ 2 + ℓ := by
    have := h1; simp only [Mesh.h] at this; rw [ht1] at this; linarith
  have hΓ : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  have hV0 := am2_const_slope_zero hα0 m hU (by omega) hℓ h0
  obtain ⟨-, hV1⟩ := am2_const_slope_one hα0 hα1 m hU hN hℓ h0 h1
  obtain ⟨hdiff0, heq⟩ := am2_two_step_weighted_eq hα0 hα1 m hU hN hℓ hℓ1 h0 h1
  rw [heq]
  have hpow : ℓ ^ (α - 1) ≤ ℓ ^ (2 * α - 2) :=
    Real.rpow_le_rpow_of_exponent_ge hℓ hℓ1 (by linarith)
  have hdiff : ℓ ^ (2 * α - 2) / Gamma (α + 1) - ℓ ^ (α - 1) / Gamma (α + 1) ≤
      m.slope U 0 - m.slope U 1 := by
    rw [hV0]; linarith
  have hweight : ℓ ^ (1 - α) ≤ m.t 2 ^ (1 - α) :=
    Real.rpow_le_rpow hℓ.le (by rw [ht2]; nlinarith) (by linarith)
  have hprod1 : ℓ ^ (1 - α) * ℓ ^ (2 * α - 2) = ℓ ^ (α - 1) := by
    rw [← Real.rpow_add hℓ]; ring_nf
  have hprod2 : ℓ ^ (1 - α) * ℓ ^ (α - 1) = 1 := by
    rw [← Real.rpow_add hℓ]; simp
  have hℓw : 0 ≤ ℓ ^ (1 - α) := Real.rpow_nonneg hℓ.le _
  calc 2 * (ℓ ^ (α - 1) - 1) / Gamma (α + 1)
      = 2 * ℓ ^ (1 - α) * (ℓ ^ (2 * α - 2) / Gamma (α + 1) - ℓ ^ (α - 1) / Gamma (α + 1)) := by
        have e : 2 * ℓ ^ (1 - α) * (ℓ ^ (2 * α - 2) / Gamma (α + 1) -
            ℓ ^ (α - 1) / Gamma (α + 1)) = 2 * (ℓ ^ (1 - α) * ℓ ^ (2 * α - 2) -
              ℓ ^ (1 - α) * ℓ ^ (α - 1)) / Gamma (α + 1) := by ring
        rw [e, hprod1, hprod2]
    _ ≤ 2 * m.t 2 ^ (1 - α) * (m.slope U 0 - m.slope U 1) := by
        apply mul_le_mul (by linarith) hdiff _
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (by rw [ht2]; positivity) _))
        have : ℓ ^ (α - 1) / Gamma (α + 1) ≤ ℓ ^ (2 * α - 2) / Gamma (α + 1) :=
          div_le_div_of_nonneg_right hpow hΓ.le
        linarith

/-- **The two-step example after Theorem 6.9**, explicit upper bound: for `0 < ℓ ≤ 1`,
`t₂^{2-α} |2(V₁ - V₀)/(h₀ + h₁)| ≤ 2^{2-α} ℓ^{α-1}/Γ(1+α)`. -/
theorem am2_two_step_secondDiff_le {T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T)
    {U : ℕ → ℝ} (hU : IsAM2Solution α m (fun _ _ => (1 : ℝ)) 0 U) (hN : 2 ≤ m.N) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (h0 : m.h 0 = ℓ ^ 2) (h1 : m.h 1 = ℓ) :
    m.t 2 ^ (2 - α) * ‖m.secondDiff U 1‖ ≤ 2 ^ (2 - α) * ℓ ^ (α - 1) / Gamma (α + 1) := by
  have ht1 : m.t 1 = ℓ ^ 2 := by
    have := h0; simp only [Mesh.h, zero_add, m.t_zero, sub_zero] at this; exact this
  have ht2 : m.t 2 = ℓ ^ 2 + ℓ := by
    have := h1; simp only [Mesh.h] at this; rw [ht1] at this; linarith
  have hV0 := am2_const_slope_zero hα0 m hU (by omega) hℓ h0
  obtain ⟨hV1, -⟩ := am2_const_slope_one hα0 hα1 m hU hN hℓ h0 h1
  obtain ⟨hdiff0, heq⟩ := am2_two_step_weighted_eq hα0 hα1 m hU hN hℓ hℓ1 h0 h1
  rw [heq]
  have ht2le : m.t 2 ^ (1 - α) ≤ 2 ^ (1 - α) * ℓ ^ (1 - α) := by
    rw [← Real.mul_rpow (by norm_num) hℓ.le]
    exact Real.rpow_le_rpow (by rw [ht2]; positivity) (by rw [ht2]; nlinarith) (by linarith)
  have hprod1 : ℓ ^ (1 - α) * ℓ ^ (2 * α - 2) = ℓ ^ (α - 1) := by
    rw [← Real.rpow_add hℓ]; ring_nf
  have h22 : (2 : ℝ) * 2 ^ (1 - α) = 2 ^ (2 - α) := by
    rw [show (2 : ℝ) - α = 1 + (1 - α) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
  have hV0nn : 0 ≤ m.slope U 0 := by rw [hV0]; positivity
  calc 2 * m.t 2 ^ (1 - α) * (m.slope U 0 - m.slope U 1)
      ≤ 2 * (2 ^ (1 - α) * ℓ ^ (1 - α)) * m.slope U 0 := by
        apply mul_le_mul (by linarith) (by linarith) hdiff0 (by positivity)
    _ = 2 ^ (2 - α) * ℓ ^ (α - 1) / Gamma (α + 1) := by
        rw [hV0, ← h22, ← hprod1]; ring

/-- **The two-step example after Theorem 6.9.** For `f ≡ 1` and `u₀ = 0`, let the first
two steps of a mesh be `ℓ²` and `ℓ`, with `0 < ℓ ≤ 2^{-1/(1-α)}`. Whatever the remaining
steps, the weighted second divided difference of the AM2 values at `t₁` satisfies
`ℓ^{α-1}/Γ(1+α) ≤ t₂^{2-α} |2(V₁ - V₀)/(h₀ + h₁)| ≤ 2^{2-α} ℓ^{α-1}/Γ(1+α)`, so it grows
like `ℓ^{α-1}` as `ℓ → 0⁺`. -/
theorem am2_two_step_example (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hℓsmall : ℓ ≤ (1 / 2) ^ (1 / (1 - α))) {T : ℝ} (m : Mesh T) (hN : 2 ≤ m.N)
    (h0 : m.h 0 = ℓ ^ 2) (h1 : m.h 1 = ℓ) {U : ℕ → ℝ}
    (hU : IsAM2Solution α m (fun _ _ => (1 : ℝ)) 0 U) :
    ℓ ^ (α - 1) / Gamma (α + 1) ≤ m.t 2 ^ (2 - α) * ‖m.secondDiff U 1‖ ∧
      m.t 2 ^ (2 - α) * ‖m.secondDiff U 1‖ ≤ 2 ^ (2 - α) * ℓ ^ (α - 1) / Gamma (α + 1) := by
  have h1α : 0 < 1 - α := by linarith
  have hΓ : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  have hℓ1 : ℓ ≤ 1 := hℓsmall.trans (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity))
  refine ⟨?_, am2_two_step_secondDiff_le hα0 hα1 m hU hN hℓ hℓ1 h0 h1⟩
  -- `ℓ^{1-α} ≤ 1/2`, hence `ℓ^{α-1} ≥ 2`.
  have hpow : ℓ ^ (1 - α) ≤ 1 / 2 := by
    calc ℓ ^ (1 - α) ≤ ((1 / 2 : ℝ) ^ (1 / (1 - α))) ^ (1 - α) :=
          Real.rpow_le_rpow hℓ.le hℓsmall h1α.le
      _ = 1 / 2 := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel h1α.ne', Real.rpow_one]
  have hge2 : 2 ≤ ℓ ^ (α - 1) := by
    have hinv : ℓ ^ (α - 1) = (ℓ ^ (1 - α))⁻¹ := by
      rw [← Real.rpow_neg hℓ.le]; ring_nf
    rw [hinv]
    have hpos : 0 < ℓ ^ (1 - α) := Real.rpow_pos_of_pos hℓ _
    rw [le_inv_comm₀ (by norm_num) hpos]
    linarith
  refine le_trans ?_ (am2_two_step_secondDiff_ge hα0 hα1 m hU hN hℓ hℓ1 h0 h1)
  apply div_le_div_of_nonneg_right _ hΓ.le
  linarith

/-! ### A refining family of nondecreasing meshes -/

/-- The steps `ℓ², ℓ, …, ℓ, 2ℓ - ℓ²` (`n - 1` steps equal to `ℓ`) of a mesh of
`[0, (n + 1)ℓ]`, nondecreasing for `ℓ ≤ 1`. -/
noncomputable def twoStepStep (ℓ : ℝ) (n i : ℕ) : ℝ :=
  if i = 0 then ℓ ^ 2 else if i < n then ℓ else 2 * ℓ - ℓ ^ 2

lemma sum_twoStepStep (ℓ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ range (n + 1), twoStepStep ℓ n i = (n + 1) * ℓ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∀ i ∈ range k, twoStepStep ℓ (k + 1) (i + 1) = ℓ := by
    intro i hi
    have := Finset.mem_range.mp hi
    simp only [twoStepStep]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [Finset.sum_congr rfl hmid, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e0 : twoStepStep ℓ (k + 1) 0 = ℓ ^ 2 := by simp [twoStepStep]
  have e1 : twoStepStep ℓ (k + 1) (k + 1) = 2 * ℓ - ℓ ^ 2 := by simp [twoStepStep]
  rw [e0, e1]
  push_cast
  ring

/-- The number `n_k = k + 2 + ⌈T⌉₊` of the `k`-th mesh of the family. -/
noncomputable def twoStepN (T : ℝ) (k : ℕ) : ℕ := k + 2 + ⌈T⌉₊

/-- The parameter `ℓ_k = T/(n_k + 1)` of the `k`-th mesh of the family. -/
noncomputable def twoStepEll (T : ℝ) (k : ℕ) : ℝ := T / (twoStepN T k + 1)

lemma twoStepEll_pos {T : ℝ} (hT : 0 < T) (k : ℕ) : 0 < twoStepEll T k := by
  unfold twoStepEll; positivity

lemma twoStepEll_lt_one {T : ℝ} (hT : 0 < T) (k : ℕ) : twoStepEll T k < 1 := by
  unfold twoStepEll twoStepN
  rw [div_lt_one (by positivity)]
  have := Nat.le_ceil T
  push_cast
  linarith

lemma twoStepStep_pos {T : ℝ} (hT : 0 < T) (k i : ℕ) :
    0 < twoStepStep (twoStepEll T k) (twoStepN T k) i := by
  have h0 := twoStepEll_pos hT k
  have h1 := twoStepEll_lt_one hT k
  unfold twoStepStep
  split_ifs
  · positivity
  · exact h0
  · nlinarith

/-- The `k`-th mesh of the family on `[0, T]`: steps `ℓ_k², ℓ_k, …, ℓ_k, 2ℓ_k - ℓ_k²` with
`ℓ_k = T/(n_k + 1)`. -/
noncomputable def twoStepMesh {T : ℝ} (hT : 0 < T) (k : ℕ) : Mesh T :=
  meshOfSteps (twoStepN T k + 1) (twoStepStep (twoStepEll T k) (twoStepN T k))
    (fun i _ => twoStepStep_pos hT k i) (by
      rw [sum_twoStepStep _ (by unfold twoStepN; omega), twoStepEll]
      field_simp)

lemma twoStepMesh_h {T : ℝ} (hT : 0 < T) (k i : ℕ) :
    (twoStepMesh hT k).h i = twoStepStep (twoStepEll T k) (twoStepN T k) i :=
  meshOfSteps_h _ _ _ _ i

/-- `ℓ_k^{-1} → ∞`. -/
lemma tendsto_twoStepEll_inv {T : ℝ} (hT : 0 < T) :
    Tendsto (fun k => (twoStepEll T k)⁻¹) atTop atTop := by
  have e : (fun k => (twoStepEll T k)⁻¹) = fun k : ℕ => ((k : ℝ) + (3 + ⌈T⌉₊)) / T := by
    funext k
    simp only [twoStepEll, twoStepN, inv_div]
    push_cast
    ring
  rw [e]
  exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_div_const hT

/-- **The two-step example after Theorem 6.9: the second-difference bound fails on
nondecreasing meshes.** For `f ≡ 1` and `u₀ = 0` on `[0, T]`, the meshes `twoStepMesh hT k`
form a refining family of nondecreasing meshes whose first two steps are `ℓ_k²` and `ℓ_k`,
with `ℓ_k → 0`. For every `C`, the bound `max_{1≤i<N} t_{i+1}^{2-α} |2(V_i - V_{i-1})/(h_{i-1} +
h_i)| ≤ C` of Theorem 6.9 fails for the AM2 values on all but finitely many of them. -/
theorem am2_secondDiffBound_fails (hα0 : 0 < α) (hα1 : α < 1) {T : ℝ} (hT : 0 < T) :
    Refining (twoStepMesh hT) ∧
      (∀ k i, i + 1 < (twoStepMesh hT k).N →
        (twoStepMesh hT k).h i ≤ (twoStepMesh hT k).h (i + 1)) ∧
      (∀ k, (twoStepMesh hT k).h 0 = twoStepEll T k ^ 2 ∧
        (twoStepMesh hT k).h 1 = twoStepEll T k) ∧
      Tendsto (twoStepEll T) atTop (𝓝 0) ∧
      ∀ C : ℝ, ∀ᶠ k in atTop, ∀ U : ℕ → ℝ,
        IsAM2Solution α (twoStepMesh hT k) (fun _ _ => (1 : ℝ)) 0 U →
          ¬ SecondDiffBound α (twoStepMesh hT k) U C := by
  have hinv := tendsto_twoStepEll_inv hT
  have hell : Tendsto (twoStepEll T) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp hinv
    simpa [Function.comp_def] using this
  refine ⟨?_, ?_, ?_, hell, ?_⟩
  · intro η hη
    filter_upwards [hell.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < η / 2))]
      with k hk i _
    have h0 := twoStepEll_pos hT k
    have h1 := twoStepEll_lt_one hT k
    have hk' : twoStepEll T k ≤ η / 2 := hk
    rw [twoStepMesh_h]
    unfold twoStepStep
    split_ifs <;> nlinarith
  · intro k i hi
    have h0 := twoStepEll_pos hT k
    have h1 := twoStepEll_lt_one hT k
    rw [twoStepMesh_h, twoStepMesh_h]
    change i + 1 < twoStepN T k + 1 at hi
    unfold twoStepStep
    split_ifs <;> first | contradiction | omega | nlinarith
  · intro k
    have h2 : 1 < twoStepN T k := by unfold twoStepN; omega
    rw [twoStepMesh_h, twoStepMesh_h]
    unfold twoStepStep
    rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left h2]
    exact ⟨rfl, rfl⟩
  · intro C
    have h1α : 0 < 1 - α := by linarith
    have hΓ : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
    -- `ℓ_k^{α-1} = (ℓ_k^{-1})^{1-α} → ∞`.
    have hpow : Tendsto (fun k => twoStepEll T k ^ (α - 1)) atTop atTop := by
      have := (tendsto_rpow_atTop h1α).comp hinv
      refine this.congr (fun k => ?_)
      simp only [Function.comp_apply]
      rw [inv_rpow (twoStepEll_pos hT k).le, ← rpow_neg (twoStepEll_pos hT k).le]
      ring_nf
    filter_upwards [hell.eventually (Iic_mem_nhds (by positivity :
        (0 : ℝ) < (1 / 2) ^ (1 / (1 - α)))),
      hpow.eventually_gt_atTop (C * Gamma (α + 1))] with k hsmall hbig U hU hbound
    have h2 : 1 < twoStepN T k := by unfold twoStepN; omega
    have hN : 2 ≤ (twoStepMesh hT k).N := by change 2 ≤ twoStepN T k + 1; omega
    have h0 : (twoStepMesh hT k).h 0 = twoStepEll T k ^ 2 := by
      rw [twoStepMesh_h]; unfold twoStepStep; rw [ite_eq_left rfl]
    have h1 : (twoStepMesh hT k).h 1 = twoStepEll T k := by
      rw [twoStepMesh_h]; unfold twoStepStep; rw [ite_eq_right (by omega), ite_eq_left h2]
    have hlow := (am2_two_step_example hα0 hα1 (twoStepEll_pos hT k) hsmall
      (twoStepMesh hT k) hN h0 h1 hU).1
    have hup := hbound 1 le_rfl (by omega)
    rw [lt_div_iff₀ hΓ |>.symm] at hbig
    linarith

/-! ## Remark 6.11: repeated step reductions at a positive time -/

/-- The forcing of the system `ᶜDᵅ x = t`, `ᶜDᵅ y = x`, with state `(x, y) ∈ ℝ × ℝ`. -/
def chainForcing (z : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (t, z.1)

/-- The AM2 quadrature of the nodes themselves is exact: `∑_{i ≤ k} A^{AM2}_{k,i} t_i =
K_{α+2}(t_k)`, because AM2 integrates affine forcing exactly. -/
lemma am2Quad_nodes {T : ℝ} (hα : 0 < α) (m : Mesh T) {k : ℕ} (hk : k ≤ m.N) :
    am2Quad α m.t (fun j => m.t j) k = kernelIntTwo α (m.t k) := by
  rw [m.am2Quad_eq hα _ hk, m.t_zero, smul_zero, zero_add]
  have hs : ∀ j ∈ range k, (kernelIntTwo α (m.t k - m.t j) -
      kernelIntTwo α (m.t k - m.t (j + 1))) • m.slope (fun j => m.t j) j =
      kernelIntTwo α (m.t k - m.t j) - kernelIntTwo α (m.t k - m.t (j + 1)) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hh := m.h_pos (show j < m.N by omega)
    simp only [Mesh.slope, smul_eq_mul]
    rw [show m.t (j + 1) - m.t j = m.h j from rfl, inv_mul_cancel₀ hh.ne', mul_one]
  rw [Finset.sum_congr rfl hs, Finset.sum_range_sub' (fun j => kernelIntTwo α (m.t k - m.t j)),
    m.t_zero, sub_zero, sub_self, kernelIntTwo_zero hα, sub_zero]

/-- **Remark 6.11, exact `x` values.** For every PC solution of `ᶜDᵅ x = t`, `ᶜDᵅ y = x` with
zero initial data, the corrected `x` values are exact: `X_k = x(t_k) = t_k^{1+α}/Γ(2+α)`. -/
theorem pc_chain_fst {T : ℝ} (hα : 0 < α) (m : Mesh T) {U : ℕ → ℝ × ℝ}
    (hU : IsPCSolution α m chainForcing 0 U) {k : ℕ} (hk : k ≤ m.N) :
    (U k).1 = kernelIntTwo α (m.t k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [hU.1, m.t_zero, kernelIntTwo_zero hα]; rfl
  · rw [hU.2 k hk0 hk, ← am2Quad_nodes hα m hk, am2Quad, Finset.sum_range_succ]
    simp [am2Sum, chainForcing, Prod.fst_sum]

/-- The error `R(t_k) = V^P_k - x(t_k)` of the AB1 predictor for `x` at the node `t_k`. The
predictor for `x` is `∑_{i<k} A_{k,i} t_i` whatever the computed values
(`pcPredictor_chain_fst`). -/
noncomputable def predictorErrorX (α : ℝ) {T : ℝ} (m : Mesh T) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, ab1Weight α m.t k i * m.t i - kernelIntTwo α (m.t k)

/-- The `x` component of the PC predictor is `x(t_k) + R(t_k)`. -/
lemma pcPredictor_chain_fst {T : ℝ} (m : Mesh T) (U : ℕ → ℝ × ℝ) (k : ℕ) :
    (pcPredictor α m.t chainForcing 0 U k).1 =
      kernelIntTwo α (m.t k) + predictorErrorX α m k := by
  simp [pcPredictor, ab1Sum, chainForcing, Prod.fst_sum, predictorErrorX]

/-- `R(t_k) = -∑_{i<k} h_i C_{k,i+1} = -(K_α * η_h)(t_k)`, where `η_h(s) = s - t_i` on cell
`i`. -/
lemma predictorErrorX_eq {T : ℝ} (hα : 0 < α) (m : Mesh T) {k : ℕ} (hk : k ≤ m.N) :
    predictorErrorX α m k = -∑ i ∈ range k, am2Right α m.t k i * m.h i := by
  have h := m.am2Quad_sub_ab1_eq hα (fun j => m.t j) hk
  rw [am2Quad_nodes hα m hk] at h
  simp only [smul_eq_mul] at h
  rw [predictorErrorX]
  have e : ∑ i ∈ range k, am2Right α m.t k i * m.h i =
      ∑ i ∈ range k, am2Right α m.t k i * (m.t (i + 1) - m.t i) := rfl
  rw [e, ← h]
  ring

/-- The `y` values of PC are the AM2 quadrature of the exact `x` values plus the endpoint term:
`Y_k = (K_α * I_h x)(t_k) + a_k R(t_k)`, as in (B.7). -/
theorem pc_chain_snd {T : ℝ} (hα : 0 < α) (m : Mesh T) {U : ℕ → ℝ × ℝ}
    (hU : IsPCSolution α m chainForcing 0 U) {k : ℕ} (hk : k ≤ m.N) :
    (U k).2 = am2Quad α m.t (fun j => kernelIntTwo α (m.t j)) k +
      am2Weight α m.t k k * predictorErrorX α m k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [hU.1, am2Quad_zero]; simp [am2Weight]
  · rw [hU.2 k hk0 hk, am2Quad, Finset.sum_range_succ]
    simp only [Prod.snd_add, am2Sum, Prod.snd_sum, Prod.smul_snd, chainForcing, smul_eq_mul,
      zero_add]
    rw [pcPredictor_chain_fst]
    have hs : ∀ i ∈ range k, am2Weight α m.t k i * (U i).1 =
        am2Weight α m.t k i * kernelIntTwo α (m.t i) := by
      intro i hi
      rw [pc_chain_fst hα m hU (by have := Finset.mem_range.mp hi; omega)]
    rw [Finset.sum_congr rfl hs]
    ring

/-! ### Bounds on the predictor error -/

/-- `∫_a^b (s - a)/(b - a) c ds = c (b - a)/2`. -/
lemma integral_hat_const {a b : ℝ} (hab : a < b) (c : ℝ) :
    ∫ s in a..b, (s - a) / (b - a) * c = c * (b - a) / 2 := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have e : (fun s => (s - a) / (b - a) * c) = fun s => (c / (b - a)) * (s - a) := by
    funext s; ring
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
    (fun x => x) a, integral_id, sub_self]
  field_simp
  ring

/-- On a mesh of `[0, T]`, `C_{k,i+1} ≥ K_α(T) h_i/2`: the kernel is at least `K_α(T)`. -/
lemma am2Right_ge {T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T) {i k : ℕ} (hik : i < k)
    (hk : k ≤ m.N) : kernel α T * m.h i / 2 ≤ am2Right α m.t k i := by
  have hlt := m.lt_succ i (by omega)
  have hle : m.t (i + 1) ≤ m.t k := m.t_le_t hik hk
  have hti : 0 ≤ m.t i := m.t_nonneg (by omega)
  have htk : m.t k ≤ T := m.t_le_T hk
  rw [am2Right, show kernel α T * m.h i / 2 =
    ∫ s in m.t i..m.t (i + 1), (s - m.t i) / (m.t (i + 1) - m.t i) * kernel α T by
      rw [integral_hat_const hlt]; rfl]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hlt.le
  · exact (((continuous_id.sub continuous_const).div_const _).mul
      continuous_const).intervalIntegrable _ _
  · exact m.intervalIntegrable_hat_kernel' hα0 k i _
  · intro s hs
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith [hs.1]) (by linarith))
    exact kernel_antitone hα0 hα1 (by linarith [hs.2]) (by linarith [hs.1])

/-- `∑_{i<k} h_i C_{k,i+1} ≥ (K_α(T)/2) ∑_{i<j} h_i²` for `j ≤ k ≤ N`. -/
lemma sum_am2Right_mul_h_ge {T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T) {j k : ℕ}
    (hjk : j ≤ k) (hk : k ≤ m.N) :
    kernel α T / 2 * ∑ i ∈ range j, m.h i ^ 2 ≤ ∑ i ∈ range k, am2Right α m.t k i * m.h i := by
  have hKT : 0 ≤ kernel α T := kernel_nonneg hα0 m.T_nonneg
  rw [Finset.mul_sum]
  calc ∑ i ∈ range j, kernel α T / 2 * m.h i ^ 2
      ≤ ∑ i ∈ range k, kernel α T / 2 * m.h i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hjk)
          (fun i _ _ => by positivity)
    _ ≤ ∑ i ∈ range k, am2Right α m.t k i * m.h i := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hh := m.h_pos (show i < m.N by omega)
        have := am2Right_ge hα0 hα1 m hi' hk
        nlinarith

/-- A nonnegative weight against the kernel seen from a later node gives a smaller integral:
`∫_{I_i} w(s) K_α(t_{k+1} - s) ds ≤ ∫_{I_i} w(s) K_α(t_k - s) ds` for `i < k`. -/
lemma integral_weight_kernel_succ_le {T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T)
    {i k : ℕ} (hik : i < k) (hk : k + 1 ≤ m.N) {w : ℝ → ℝ} (hw : Continuous w)
    (hw0 : ∀ s ∈ Ioo (m.t i) (m.t (i + 1)), 0 ≤ w s) :
    ∫ s in m.t i..m.t (i + 1), w s * kernel α (m.t (k + 1) - s) ≤
      ∫ s in m.t i..m.t (i + 1), w s * kernel α (m.t k - s) := by
  have hlt := m.lt_succ i (by omega)
  have hle : m.t (i + 1) ≤ m.t k := m.t_le_t hik (by omega)
  have hkk := m.lt_succ k (by omega)
  apply intervalIntegral.integral_mono_on_of_le_Ioo hlt.le
  · exact (intervalIntegrable_kernel hα0 _ _ _).continuousOn_mul hw.continuousOn
  · exact (intervalIntegrable_kernel hα0 _ _ _).continuousOn_mul hw.continuousOn
  · intro s hs
    exact mul_le_mul_of_nonneg_left
      (kernel_antitone hα0 hα1 (by linarith [hs.2]) (by linarith)) (hw0 s hs)

lemma am2Right_succ_le {T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T) {i k : ℕ}
    (hik : i < k) (hk : k + 1 ≤ m.N) : am2Right α m.t (k + 1) i ≤ am2Right α m.t k i :=
  integral_weight_kernel_succ_le hα0 hα1 m hik hk
    ((continuous_id.sub continuous_const).div_const _)
    (fun s hs => div_nonneg (by linarith [hs.1]) (by linarith [m.lt_succ i (by omega)]))

lemma am2Left_succ_le {T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T) {i k : ℕ}
    (hik : i < k) (hk : k + 1 ≤ m.N) : am2Left α m.t (k + 1) i ≤ am2Left α m.t k i :=
  integral_weight_kernel_succ_le hα0 hα1 m hik hk
    ((continuous_const.sub continuous_id).div_const _)
    (fun s hs => div_nonneg (by linarith [hs.2]) (by linarith [m.lt_succ i (by omega)]))

/-- `Γ(α + 1) ≤ Γ(α + 2)` for `α > 0`. -/
lemma Gamma_add_one_le_Gamma_add_two (hα : 0 < α) : Gamma (α + 1) ≤ Gamma (α + 2) := by
  have h := Real.Gamma_add_one (show α + 1 ≠ 0 by linarith)
  rw [show α + 2 = (α + 1) + 1 by ring, h]
  have := Gamma_pos_of_pos (show 0 < α + 1 by linarith)
  nlinarith

/-- **Remark 6.11, increment of the predictor error.** On any mesh whose steps are at most
`H`, `|R(t_{k+1}) - R(t_k)| ≤ 2 H h_k^α/Γ(1+α)`. -/
theorem predictorErrorX_succ_sub_le {T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T) {H : ℝ}
    (hH : ∀ i < m.N, m.h i ≤ H) {k : ℕ} (hk : k < m.N) :
    |predictorErrorX α m (k + 1) - predictorErrorX α m k| ≤ 2 * H * m.h k ^ α / Gamma (α + 1) := by
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  have hhk := m.h_pos hk
  have hHk : m.h k ≤ H := hH k hk
  rw [predictorErrorX_eq hα0 m hk, predictorErrorX_eq hα0 m hk.le, Finset.sum_range_succ,
    m.am2Right_diag hα0 hk]
  -- The new term `A = h_k^{1+α}/Γ(α+2)` and the history term `D ≥ 0`.
  set D := ∑ i ∈ range k, (am2Right α m.t k i - am2Right α m.t (k + 1) i) * m.h i with hD
  have hsplit : ∑ i ∈ range k, am2Right α m.t (k + 1) i * m.h i =
      ∑ i ∈ range k, am2Right α m.t k i * m.h i - D := by
    rw [hD, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsplit]
  have hD0 : 0 ≤ D := by
    apply Finset.sum_nonneg
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := am2Right_succ_le hα0 hα1 m hi' hk
    exact mul_nonneg (by linarith) (m.h_pos (by omega)).le
  -- `D ≤ H ∑_{i<k} (A_{k,i} - A_{k+1,i}) = H (K_{α+1}(t_k) - K_{α+1}(t_{k+1}) + K_{α+1}(h_k))`.
  have hDle : D ≤ H * (kernelInt α (m.t k) - kernelInt α (m.t (k + 1)) +
      kernelInt α (m.h k)) := by
    have hrow : ∑ i ∈ range k, (ab1Weight α m.t k i - ab1Weight α m.t (k + 1) i) =
        kernelInt α (m.t k) - kernelInt α (m.t (k + 1)) + kernelInt α (m.h k) := by
      rw [Finset.sum_sub_distrib, m.sum_ab1Weight hα0 k]
      have h2 := m.sum_ab1Weight hα0 (k + 1)
      rw [Finset.sum_range_succ] at h2
      have hlast : ab1Weight α m.t (k + 1) k = kernelInt α (m.h k) := by
        rw [ab1Weight, sub_self, kernelInt_zero hα0, sub_zero]; rfl
      rw [hlast] at h2
      linarith
    rw [← hrow, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hhi := m.h_pos (show i < m.N by omega)
    have hHi : m.h i ≤ H := hH i (by omega)
    have hR := am2Right_succ_le hα0 hα1 m hi' hk
    have hL := am2Left_succ_le hα0 hα1 m hi' hk
    have e1 := m.am2Left_add_am2Right hα0 (show i < m.N by omega) k
    have e2 := m.am2Left_add_am2Right hα0 (show i < m.N by omega) (k + 1)
    have hdiff : am2Right α m.t k i - am2Right α m.t (k + 1) i ≤
        ab1Weight α m.t k i - ab1Weight α m.t (k + 1) i := by linarith
    calc (am2Right α m.t k i - am2Right α m.t (k + 1) i) * m.h i
        ≤ (am2Right α m.t k i - am2Right α m.t (k + 1) i) * H :=
          mul_le_mul_of_nonneg_left hHi (by linarith)
      _ ≤ (ab1Weight α m.t k i - ab1Weight α m.t (k + 1) i) * H :=
          mul_le_mul_of_nonneg_right hdiff (by linarith)
      _ = H * (ab1Weight α m.t k i - ab1Weight α m.t (k + 1) i) := by ring
  have hmono : kernelInt α (m.t k) ≤ kernelInt α (m.t (k + 1)) :=
    kernelInt_le_kernelInt hα0 (m.t_nonneg hk.le) (m.lt_succ k hk).le
  have hH0 : 0 ≤ H := hhk.le.trans hHk
  have hDle' : D ≤ H * m.h k ^ α / Gamma (α + 1) := by
    have : D ≤ H * kernelInt α (m.h k) := by nlinarith
    rw [kernelInt] at this
    rwa [mul_div_assoc]
  -- The new term is at most `H h_k^α/Γ(α+1)`.
  have hpow : 0 ≤ m.h k ^ α := rpow_nonneg hhk.le _
  have hA0 : 0 ≤ m.h k ^ α / Gamma (α + 2) * m.h k := by positivity
  have hAle : m.h k ^ α / Gamma (α + 2) * m.h k ≤ H * m.h k ^ α / Gamma (α + 1) := by
    rw [div_mul_eq_mul_div, mul_comm H, div_le_div_iff₀ hΓ2 hΓ1]
    have h1 : m.h k ^ α * m.h k * Gamma (α + 1) ≤ m.h k ^ α * H * Gamma (α + 1) := by
      apply mul_le_mul_of_nonneg_right _ hΓ1.le
      exact mul_le_mul_of_nonneg_left hHk hpow
    have h2 : m.h k ^ α * H * Gamma (α + 1) ≤ m.h k ^ α * H * Gamma (α + 2) :=
      mul_le_mul_of_nonneg_left (Gamma_add_one_le_Gamma_add_two hα0) (by positivity)
    linarith
  set A := m.h k ^ α / Gamma (α + 2) * m.h k
  set S := ∑ i ∈ range k, am2Right α m.t k i * m.h i
  set X := H * m.h k ^ α / Gamma (α + 1)
  have e : -(S - D + A) - -S = D - A := by ring
  have e2 : 2 * H * m.h k ^ α / Gamma (α + 1) = 2 * X := by simp only [X]; ring
  rw [e, e2, abs_le]
  constructor <;> linarith


/-! ### The AM2 quadrature of the exact `x` values -/

lemma kernelIntTwo_le_kernelIntTwo (hα : 0 < α) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    kernelIntTwo α a ≤ kernelIntTwo α b :=
  div_le_div_of_nonneg_right (rpow_le_rpow ha hab (by linarith))
    (Gamma_pos_of_pos (by linarith)).le

/-- `K_{α+2}(b) - K_{α+2}(a) ≤ (b - a) K_{α+1}(b)` for `0 ≤ a ≤ b`, by the mean value
theorem. -/
lemma kernelIntTwo_sub_le (hα : 0 < α) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    kernelIntTwo α b - kernelIntTwo α a ≤ (b - a) * kernelInt α b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (kernelIntTwo α) (kernelInt α) hlt
    (continuous_kernelIntTwo hα).continuousOn
    (fun x hx => hasDerivAt_kernelIntTwo hα (ha.trans_lt hx.1))
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hK : kernelInt α c ≤ kernelInt α b :=
    kernelInt_le_kernelInt hα (ha.trans hc.1.le) hc.2.le
  rw [hcd, div_le_iff₀ hba] at hK
  linarith

/-- If `0 ≤ H_j ≤ C` for `j ≤ i`, then on `[t_i, t_{i+1}]` the convolution of `K_α` with the
piecewise constant function equal to `H_j` on cell `j` lies in `[0, C K_{α+1}(τ)]`. -/
lemma cellConv_bounds {T : ℝ} (hα : 0 < α) (m : Mesh T) {H : ℕ → ℝ} {C : ℝ} {i : ℕ}
    (hi : i < m.N) (hH0 : ∀ j ≤ i, 0 ≤ H j) (hHC : ∀ j ≤ i, H j ≤ C) {τ : ℝ}
    (hτ : τ ∈ Icc (m.t i) (m.t (i + 1))) :
    0 ≤ cellConv α m.t H i τ ∧ cellConv α m.t H i τ ≤ C * kernelInt α τ := by
  have hdiff : ∀ j < i, 0 ≤ kernelInt α (τ - m.t j) - kernelInt α (τ - m.t (j + 1)) := by
    intro j hj
    have h1 : m.t (j + 1) ≤ τ := (m.t_le_t (show j + 1 ≤ i by omega) hi.le).trans hτ.1
    have h2 : m.t j ≤ m.t (j + 1) := (m.lt_succ j (by omega)).le
    exact sub_nonneg.mpr (kernelInt_le_kernelInt hα (by linarith) (by linarith))
  have hlast : 0 ≤ kernelInt α (τ - m.t i) := kernelInt_nonneg hα (by linarith [hτ.1])
  simp only [cellConv, smul_eq_mul]
  constructor
  · apply add_nonneg
    · exact Finset.sum_nonneg (fun j hj => mul_nonneg (hdiff j (Finset.mem_range.mp hj))
        (hH0 j (by have := Finset.mem_range.mp hj; omega)))
    · exact mul_nonneg hlast (hH0 i le_rfl)
  · have htel : ∑ j ∈ range i, (kernelInt α (τ - m.t j) - kernelInt α (τ - m.t (j + 1))) +
        kernelInt α (τ - m.t i) = kernelInt α τ := by
      rw [Finset.sum_range_sub' (fun j => kernelInt α (τ - m.t j)), m.t_zero, sub_zero]
      ring
    rw [← htel, mul_add, Finset.mul_sum]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hHC j (by omega)) (hdiff j hj')
    · rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hHC i le_rfl) hlast

/-- **Remark 6.11, the quadrature part has bounded slopes.** The AM2 quadrature
`Q_k = (K_α * I_h x)(t_k)` of the exact values `x(t_j) = K_{α+2}(t_j)` satisfies
`0 ≤ Q_{k+1} - Q_k ≤ h_k K_{α+1}(T)²` on every mesh of `[0, T]`. -/
theorem am2Quad_exact_x_succ_sub {T : ℝ} (hα : 0 < α) (m : Mesh T) {k : ℕ} (hk : k < m.N) :
    0 ≤ am2Quad α m.t (fun j => kernelIntTwo α (m.t j)) (k + 1) -
        am2Quad α m.t (fun j => kernelIntTwo α (m.t j)) k ∧
      am2Quad α m.t (fun j => kernelIntTwo α (m.t j)) (k + 1) -
        am2Quad α m.t (fun j => kernelIntTwo α (m.t j)) k ≤ m.h k * kernelInt α T ^ 2 := by
  set G : ℕ → ℝ := fun j => kernelIntTwo α (m.t j) with hG
  have hG0 : G 0 = 0 := by simp [hG, m.t_zero, kernelIntTwo_zero hα]
  have hlt := m.lt_succ k hk
  -- The slopes of the data lie in `[0, K_{α+1}(T)]`.
  have hslope : ∀ j ≤ k, 0 ≤ m.slope G j ∧ m.slope G j ≤ kernelInt α T := by
    intro j hj
    have hhj := m.h_pos (show j < m.N by omega)
    have htj := m.t_nonneg (show j ≤ m.N by omega)
    have hle := (m.lt_succ j (by omega)).le
    have hT : m.t (j + 1) ≤ T := m.t_le_T (by omega)
    simp only [Mesh.slope, smul_eq_mul, hG]
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hhj.le)
        (sub_nonneg.mpr (kernelIntTwo_le_kernelIntTwo hα htj hle))
    · have h1 := kernelIntTwo_sub_le hα htj hle
      have h2 : kernelInt α (m.t (j + 1)) ≤ kernelInt α T :=
        kernelInt_le_kernelInt hα (by linarith) hT
      rw [inv_mul_le_iff₀ hhj]
      calc kernelIntTwo α (m.t (j + 1)) - kernelIntTwo α (m.t j)
          ≤ m.h j * kernelInt α (m.t (j + 1)) := h1
        _ ≤ m.h j * kernelInt α T := mul_le_mul_of_nonneg_left h2 hhj.le
  have hbounds : ∀ τ ∈ Icc (m.t k) (m.t (k + 1)),
      0 ≤ cellConv α m.t (m.slope G) k τ ∧
        cellConv α m.t (m.slope G) k τ ≤ kernelInt α T * kernelInt α τ :=
    fun τ hτ => cellConv_bounds hα m hk (fun j hj => (hslope j hj).1)
      (fun j hj => (hslope j hj).2) hτ
  rw [m.am2Quad_succ_sub hα G hk, hG0]
  simp only [smul_zero, zero_add]
  constructor
  · exact intervalIntegral.integral_nonneg hlt.le (fun τ hτ => (hbounds τ hτ).1)
  · have hKT : 0 ≤ kernelInt α T := kernelInt_nonneg hα m.T_nonneg
    calc ∫ τ in m.t k..m.t (k + 1), cellConv α m.t (m.slope G) k τ
        ≤ ∫ τ in m.t k..m.t (k + 1), kernelInt α T ^ 2 := by
          apply intervalIntegral.integral_mono_on hlt.le
          · exact (continuous_cellConv hα _ _ _).intervalIntegrable _ _
          · exact intervalIntegrable_const
          · intro τ hτ
            have hτT : τ ≤ T := hτ.2.trans (m.t_le_T (by omega))
            have hτ0 : 0 ≤ τ := (m.t_nonneg hk.le).trans hτ.1
            calc cellConv α m.t (m.slope G) k τ ≤ kernelInt α T * kernelInt α τ :=
                  (hbounds τ hτ).2
              _ ≤ kernelInt α T * kernelInt α T :=
                  mul_le_mul_of_nonneg_left (kernelInt_le_kernelInt hα hτ0 hτT) hKT
              _ = kernelInt α T ^ 2 := by ring
      _ = m.h k * kernelInt α T ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; rfl

/-! ### The meshes of Remark 6.11 -/

/-- The exponent `e_i` of the step `h_i = 2^{-e_i}` of the mesh of Remark 6.11, with
`H = 2^{-(p+1)}`: `e_i = p + 1` for the first `2^p` steps, then `p + 2, …, p + 1 + J` for the
next `J` steps, then `p + 1 + J`. -/
def reductionExp (p J i : ℕ) : ℕ :=
  if i < 2 ^ p then p + 1 else if i < 2 ^ p + J then p + 2 + (i - 2 ^ p) else p + 1 + J

/-- The number of cells of the mesh of Remark 6.11: `2^p` cells of length `H`, `J` cells of
lengths `H/2, …, H/2^J = ℓ` and `2^J (2^p - 1) + 1` cells of length `ℓ`. -/
def reductionN (p J : ℕ) : ℕ := 2 ^ p + J + (2 ^ J * (2 ^ p - 1) + 1)

/-- The steps `h_i = 2^{-e_i}` of the mesh of Remark 6.11. -/
noncomputable def reductionStep (p J i : ℕ) : ℝ := (1 / 2) ^ reductionExp p J i

lemma reductionStep_pos (p J i : ℕ) : 0 < reductionStep p J i := by
  unfold reductionStep; positivity

lemma sum_range_half_pow (p J : ℕ) :
    ∑ x ∈ range J, ((1 : ℝ) / 2) ^ (p + 2 + x) = (1 / 2) ^ (p + 1) - (1 / 2) ^ (p + 1 + J) := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, ih]; ring

lemma sum_reductionStep_head (p J : ℕ) :
    ∑ i ∈ range (2 ^ p), reductionStep p J i = 1 / 2 := by
  rw [Finset.sum_congr rfl (g := fun _ => ((1 : ℝ) / 2) ^ (p + 1)), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  · push_cast
    have e1 : (2 : ℝ) ^ p * (1 / 2) ^ p = 1 := by rw [← mul_pow]; norm_num
    linear_combination (1 / 2 : ℝ) * e1
  · intro i hi
    simp [reductionStep, reductionExp, Finset.mem_range.mp hi]

lemma sum_reductionStep_middle (p J : ℕ) :
    ∑ x ∈ range J, reductionStep p J (2 ^ p + x) = (1 / 2) ^ (p + 1) - (1 / 2) ^ (p + 1 + J) := by
  rw [← sum_range_half_pow]
  apply Finset.sum_congr rfl
  intro x hx
  have := Finset.mem_range.mp hx
  simp only [reductionStep, reductionExp]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 2
  omega

lemma sum_reductionStep (p J : ℕ) :
    ∑ i ∈ range (reductionN p J), reductionStep p J i = 1 := by
  rw [reductionN, Finset.sum_range_add, Finset.sum_range_add, sum_reductionStep_head,
    sum_reductionStep_middle]
  have h3 : ∑ x ∈ range (2 ^ J * (2 ^ p - 1) + 1), reductionStep p J (2 ^ p + J + x) =
      ((2 ^ J * (2 ^ p - 1) + 1 : ℕ) : ℝ) * (1 / 2) ^ (p + 1 + J) := by
    rw [Finset.sum_congr rfl (g := fun _ => ((1 : ℝ) / 2) ^ (p + 1 + J)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    intro x _
    simp only [reductionStep, reductionExp]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [h3]
  have hp : (1 : ℕ) ≤ 2 ^ p := Nat.one_le_two_pow
  push_cast [Nat.cast_sub hp]
  have e1 : (2 : ℝ) ^ p * (1 / 2) ^ p = 1 := by rw [← mul_pow]; norm_num
  have e2 : (2 : ℝ) ^ J * (1 / 2) ^ J = 1 := by rw [← mul_pow]; norm_num
  linear_combination (1 / 2 : ℝ) * e1 + ((2 ^ p * (1 / 2) ^ p - (1 / 2) ^ p) / 2) * e2

/-- **The meshes of Remark 6.11.** With `H = 2^{-(p+1)}` and `ℓ = H/2^J`: steps of length `H`
up to `t = 1/2`, then the steps `H/2, H/4, …, ℓ`, halving at each step, then steps of length
`ℓ` up to `t = 1`. -/
noncomputable def reductionMesh (p J : ℕ) : Mesh 1 :=
  meshOfSteps (reductionN p J) (reductionStep p J) (fun i _ => reductionStep_pos p J i)
    (sum_reductionStep p J)

lemma reductionMesh_N (p J : ℕ) : (reductionMesh p J).N = reductionN p J := rfl

lemma reductionMesh_t (p J k : ℕ) :
    (reductionMesh p J).t k = ∑ i ∈ range k, reductionStep p J i := rfl

lemma reductionMesh_h (p J i : ℕ) : (reductionMesh p J).h i = reductionStep p J i :=
  meshOfSteps_h _ _ _ _ i

/-- Every step is at most `H = 2^{-(p+1)}`. -/
lemma reductionStep_le (p J i : ℕ) : reductionStep p J i ≤ (1 / 2) ^ (p + 1) := by
  unfold reductionStep
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  unfold reductionExp
  split_ifs <;> omega

/-- Consecutive steps are equal or halve. -/
lemma reductionStep_succ (p J i : ℕ) :
    reductionStep p J (i + 1) = reductionStep p J i ∨
      reductionStep p J (i + 1) = reductionStep p J i / 2 := by
  have : reductionExp p J (i + 1) = reductionExp p J i ∨
      reductionExp p J (i + 1) = reductionExp p J i + 1 := by
    unfold reductionExp
    split_ifs <;> omega
  rcases this with h | h
  · left; simp only [reductionStep, h]
  · right; simp only [reductionStep, h, pow_succ]; ring

/-- The step ratios lie in `[1/2, 1]`. -/
lemma reductionStep_ratio (p J i : ℕ) :
    1 / 2 ≤ reductionStep p J (i + 1) / reductionStep p J i ∧
      reductionStep p J (i + 1) / reductionStep p J i ≤ 1 := by
  have hpos := reductionStep_pos p J i
  rcases reductionStep_succ p J i with h | h <;> rw [h]
  · rw [div_self hpos.ne']; norm_num
  · have e : reductionStep p J i / 2 / reductionStep p J i = 1 / 2 := by field_simp
    rw [e]; norm_num

lemma reductionMesh_t_head (p J : ℕ) : (reductionMesh p J).t (2 ^ p) = 1 / 2 :=
  sum_reductionStep_head p J

lemma reductionMesh_t_cell (p J : ℕ) :
    (reductionMesh p J).t (2 ^ p + J) = 1 / 2 + (1 / 2) ^ (p + 1) - (1 / 2) ^ (p + 1 + J) := by
  rw [reductionMesh_t, Finset.sum_range_add, sum_reductionStep_head, sum_reductionStep_middle]
  ring

/-- The sum of the squared steps up to `t = 1/2` is `H/2`. -/
lemma sum_reductionStep_sq_head (p J : ℕ) :
    ∑ i ∈ range (2 ^ p), reductionStep p J i ^ 2 = (1 / 2) ^ (p + 2) := by
  rw [Finset.sum_congr rfl (g := fun _ => ((1 : ℝ) / 2) ^ (2 * p + 2)), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  · push_cast
    have e1 : (2 : ℝ) ^ p * (1 / 2) ^ p = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((1 / 2 : ℝ) ^ p / 4) * e1
  · intro i hi
    simp only [reductionStep, reductionExp, ite_eq_left (Finset.mem_range.mp hi)]
    rw [← pow_mul]; ring_nf

lemma reductionExp_cell (p J : ℕ) (hJ : 1 ≤ J) : reductionExp p J (2 ^ p + J - 1) = p + 1 + J := by
  unfold reductionExp
  split_ifs <;> omega

lemma reductionExp_cell_pred (p J : ℕ) (hJ : 1 ≤ J) :
    reductionExp p J (2 ^ p + J - 1 - 1) = p + J := by
  have := @Nat.one_le_two_pow p
  unfold reductionExp
  split_ifs <;> omega


lemma reductionMesh_two_pow_le_N (p J : ℕ) : 2 ^ p ≤ (reductionMesh p J).N := by
  rw [reductionMesh_N, reductionN]; omega

/-- On the mesh of Remark 6.11, the nodes `t_n ≥ 1/2` are those with `n ≥ 2^p`. -/
lemma reductionMesh_two_pow_le_of_half_le {p J n : ℕ} (htn : 1 / 2 ≤ (reductionMesh p J).t n) :
    2 ^ p ≤ n := by
  by_contra hcon
  have := (reductionMesh p J).t_lt_t (not_le.mp hcon) (reductionMesh_two_pow_le_N p J)
  rw [reductionMesh_t_head] at this
  linarith

/-- On the mesh of Remark 6.11, the predictor error at every node `t_n ≥ 1/2` satisfies
`R(t_n) ≤ -K_α(1) H/4` with `H = 2^{-(p+1)}`. -/
lemma reduction_predictorErrorX_le (hα0 : 0 < α) (hα1 : α < 1) (p J : ℕ) {n : ℕ}
    (hn : n ≤ (reductionMesh p J).N) (htn : 1 / 2 ≤ (reductionMesh p J).t n) :
    predictorErrorX α (reductionMesh p J) n ≤ -(kernel α 1 * (1 / 2) ^ (p + 1) / 4) := by
  have hpn := reductionMesh_two_pow_le_of_half_le htn
  rw [predictorErrorX_eq hα0 _ hn, neg_le_neg_iff]
  have hP := sum_am2Right_mul_h_ge hα0 hα1 (reductionMesh p J) hpn hn
  simp only [reductionMesh_h] at hP ⊢
  rw [sum_reductionStep_sq_head] at hP
  calc kernel α 1 * (1 / 2) ^ (p + 1) / 4 = kernel α 1 / 2 * (1 / 2) ^ (p + 2) := by ring
    _ ≤ _ := hP

/-- **Remark 6.11, size of the predictor error.** On the mesh of Remark 6.11 with
`H = 2^{-(p+1)}`, at every node `t_n ≥ 1/2` the predictor error for `x` satisfies
`|R(t_n)| ≥ K_α(1) H/4`. -/
theorem reduction_predictorErrorX_abs_ge (hα0 : 0 < α) (hα1 : α < 1) (p J : ℕ) {n : ℕ}
    (hn : n ≤ (reductionMesh p J).N) (htn : 1 / 2 ≤ (reductionMesh p J).t n) :
    kernel α 1 * (1 / 2) ^ (p + 1) / 4 ≤ |predictorErrorX α (reductionMesh p J) n| := by
  have := reduction_predictorErrorX_le hα0 hα1 p J hn htn
  have hK := kernel_nonneg hα0 (zero_le_one' ℝ)
  rw [abs_of_nonpos (this.trans (neg_nonpos.mpr (by positivity)))]
  linarith

/-- The first cell of length `ℓ`, `n = 2^p + J - 1`, has length `ℓ = 2^{-(p+1+J)}`. -/
lemma reductionMesh_h_cell (p J : ℕ) (hJ : 1 ≤ J) :
    (reductionMesh p J).h (2 ^ p + J - 1) = (1 / 2) ^ (p + 1 + J) := by
  rw [reductionMesh_h, reductionStep, reductionExp_cell p J hJ]

/-- The cell before it has length `2ℓ`. -/
lemma reductionMesh_h_cell_pred (p J : ℕ) (hJ : 1 ≤ J) :
    (reductionMesh p J).h (2 ^ p + J - 1 - 1) = 2 * (1 / 2) ^ (p + 1 + J) := by
  rw [reductionMesh_h, reductionStep, reductionExp_cell_pred p J hJ]
  ring

/-- **Remark 6.11, the slope on the first cell of length `ℓ`.** On the mesh of Remark 6.11
with `H = 2^{-(p+1)}`, `ℓ = H/2^J` and `J ≥ 1`, let `n = 2^p + J - 1` be the first cell of
length `ℓ`; the previous cell has length `2ℓ`. For every PC solution of `ᶜDᵅ x = t`,
`ᶜDᵅ y = x` with zero initial data, the slope of `y` on cell `n` satisfies
`V^y_n ≥ (H ℓ^{α-1}/Γ(α+2)) ((2^α - 1) K_α(1)/4 - 2ℓ^α/Γ(1+α))`: the decrease of the
endpoint weight from `(2ℓ)^α/Γ(2+α)` to `ℓ^α/Γ(2+α)` multiplies a predictor error of size at
least `K_α(1) H/4`. -/
theorem reduction_pc_slope_ge (hα0 : 0 < α) (hα1 : α < 1) {p J : ℕ} (hJ : 1 ≤ J)
    {U : ℕ → ℝ × ℝ} (hU : IsPCSolution α (reductionMesh p J) chainForcing 0 U) :
    (1 / 2) ^ (p + 1) * ((1 / 2) ^ (p + 1 + J)) ^ (α - 1) / Gamma (α + 2) *
        ((2 ^ α - 1) * kernel α 1 / 4 - 2 * ((1 / 2) ^ (p + 1 + J)) ^ α / Gamma (α + 1)) ≤
      ((reductionMesh p J).slope U (2 ^ p + J - 1)).2 := by
  set m := reductionMesh p J with hm
  set n := 2 ^ p + J - 1 with hn
  set H : ℝ := (1 / 2) ^ (p + 1) with hH
  set ℓ : ℝ := (1 / 2) ^ (p + 1 + J) with hℓ
  have hp1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hn1 : n + 1 = 2 ^ p + J := by omega
  have hnN : n + 1 ≤ m.N := by rw [hn1, hm, reductionMesh_N, reductionN]; omega
  have hn0 : 1 ≤ n := by omega
  have hℓpos : 0 < ℓ := by positivity
  have hHpos : 0 < H := by positivity
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  have hK1 : 0 < kernel α 1 := kernel_pos hα0 one_pos
  -- Steps and endpoint weights.
  have hhn : m.h n = ℓ := reductionMesh_h_cell p J hJ
  have hhn' : m.h (n - 1) = 2 * ℓ := reductionMesh_h_cell_pred p J hJ
  have ha0 : am2Weight α m.t n n = 2 ^ α * ℓ ^ α / Gamma (α + 2) := by
    rw [m.am2Weight_diag hα0 hn0 (by omega), hhn', mul_rpow (by norm_num) hℓpos.le]
  have ha1 : am2Weight α m.t (n + 1) (n + 1) = ℓ ^ α / Gamma (α + 2) := by
    rw [m.am2Weight_diag hα0 (by omega) hnN, Nat.add_sub_cancel, hhn]
  -- The `y` values at the two endpoints.
  have hY0 := pc_chain_snd hα0 m hU (show n ≤ m.N by omega)
  have hY1 := pc_chain_snd hα0 m hU hnN
  -- The three ingredients.
  have hQ := (am2Quad_exact_x_succ_sub hα0 m (show n < m.N by omega)).1
  have hnN' : n ≤ (reductionMesh p J).N := by rw [reductionMesh_N, reductionN]; omega
  have htn : 1 / 2 ≤ m.t n := by
    rw [← reductionMesh_t_head p J]
    exact (reductionMesh p J).t_le_t (show 2 ^ p ≤ n by omega) hnN'
  have hR0 : predictorErrorX α m n ≤ -(kernel α 1 * H / 4) :=
    reduction_predictorErrorX_le hα0 hα1 p J hnN' htn
  have hHstep : ∀ i < m.N, m.h i ≤ H := fun i _ => by
    rw [hm, reductionMesh_h]; exact reductionStep_le p J i
  have hR := predictorErrorX_succ_sub_le hα0 hα1 m hHstep (show n < m.N by omega)
  rw [hhn] at hR
  -- Assemble.
  set Q0 := am2Quad α m.t (fun j => kernelIntTwo α (m.t j)) n
  set Q1 := am2Quad α m.t (fun j => kernelIntTwo α (m.t j)) (n + 1)
  set R0 := predictorErrorX α m n
  set R1 := predictorErrorX α m (n + 1)
  have hslope : (m.slope U n).2 = ℓ⁻¹ * ((Q1 - Q0) + ℓ ^ α / Gamma (α + 2) * R1 -
      2 ^ α * ℓ ^ α / Gamma (α + 2) * R0) := by
    simp only [Mesh.slope, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, hhn]
    rw [hY0, hY1, ha0, ha1]
    ring
  rw [hslope]
  have hℓα : 0 < ℓ ^ α := rpow_pos_of_pos hℓpos _
  have h2α : 1 ≤ (2 : ℝ) ^ α := one_le_rpow (by norm_num) hα0.le
  have hR1 : -(2 * H * ℓ ^ α / Gamma (α + 1)) ≤ R1 - R0 := (abs_le.mp hR).1
  -- The endpoint part is at least `ℓ^α/Γ(α+2) · H ((2^α - 1) K_α(1)/4 - 2ℓ^α/Γ(α+1))`.
  have hmain : ℓ ^ α / Gamma (α + 2) * (H * ((2 ^ α - 1) * kernel α 1 / 4 -
      2 * ℓ ^ α / Gamma (α + 1))) ≤
      ℓ ^ α / Gamma (α + 2) * R1 - 2 ^ α * ℓ ^ α / Gamma (α + 2) * R0 := by
    have e : ℓ ^ α / Gamma (α + 2) * R1 - 2 ^ α * ℓ ^ α / Gamma (α + 2) * R0 =
        ℓ ^ α / Gamma (α + 2) * ((2 ^ α - 1) * (-R0) + (R1 - R0)) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : (2 ^ α - 1) * (kernel α 1 * H / 4) ≤ (2 ^ α - 1) * (-R0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : H * (2 * ℓ ^ α / Gamma (α + 1)) = 2 * H * ℓ ^ α / Gamma (α + 1) := by ring
    nlinarith
  have hpow : ℓ⁻¹ * ℓ ^ α = ℓ ^ (α - 1) := by
    rw [rpow_sub_one hℓpos.ne']; field_simp
  calc H * ℓ ^ (α - 1) / Gamma (α + 2) *
        ((2 ^ α - 1) * kernel α 1 / 4 - 2 * ℓ ^ α / Gamma (α + 1))
      = ℓ⁻¹ * (ℓ ^ α / Gamma (α + 2) * (H * ((2 ^ α - 1) * kernel α 1 / 4 -
          2 * ℓ ^ α / Gamma (α + 1)))) := by rw [← hpow]; ring
    _ ≤ ℓ⁻¹ * ((Q1 - Q0) + ℓ ^ α / Gamma (α + 2) * R1 - 2 ^ α * ℓ ^ α / Gamma (α + 2) * R0) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hℓpos.le)
        linarith


/-! ### The refining family of Remark 6.11 -/

/-- **The family of meshes of Remark 6.11.** For a fixed integer `q ≥ 1`, the `p`-th mesh has
`H = 2^{-(p+1)}` and `ℓ = H^q`, that is, `J = (p + 1)(q - 1)` halvings
(`reductionFamily_ell`). -/
noncomputable def reductionFamily (q p : ℕ) : Mesh 1 := reductionMesh p ((p + 1) * (q - 1))

/-- In the family, `ℓ = 2^{-(p+1+J)} = H^q`. -/
lemma reductionFamily_ell {q : ℕ} (hq : 1 ≤ q) (p : ℕ) :
    ((1 : ℝ) / 2) ^ (p + 1 + (p + 1) * (q - 1)) = ((1 / 2) ^ (p + 1)) ^ q := by
  rw [← pow_mul]
  congr 1
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

/-- `H ℓ^{α-1} = (2^{p+1})^{q(1-α)-1}` for `ℓ = H^q`, `H = 2^{-(p+1)}`. -/
lemma H_mul_ell_rpow_eq (q p : ℕ) :
    ((1 : ℝ) / 2) ^ (p + 1) * (((1 / 2) ^ (p + 1)) ^ q) ^ (α - 1) =
      ((2 : ℝ) ^ (p + 1)) ^ ((q : ℝ) * (1 - α) - 1) := by
  set x : ℝ := (1 / 2) ^ (p + 1) with hx
  have hx0 : 0 < x := by positivity
  have hxinv : (2 : ℝ) ^ (p + 1) = x⁻¹ := by rw [hx, one_div, inv_pow, inv_inv]
  rw [hxinv, inv_rpow hx0.le, ← rpow_neg hx0.le, ← rpow_natCast_mul hx0.le]
  conv_lhs => rw [show x * x ^ ((q : ℝ) * (α - 1)) = x ^ (1 : ℝ) * x ^ ((q : ℝ) * (α - 1)) by
    rw [rpow_one]]
  rw [← rpow_add hx0]
  congr 1
  ring

/-- `H ℓ^{α-1} → ∞` when `q(1 - α) > 1`. -/
lemma tendsto_H_mul_ell_rpow {q : ℕ} (hq : 1 < (q : ℝ) * (1 - α)) :
    Tendsto (fun p : ℕ => ((1 : ℝ) / 2) ^ (p + 1) * (((1 / 2) ^ (p + 1)) ^ q) ^ (α - 1))
      atTop atTop := by
  simp only [H_mul_ell_rpow_eq]
  apply (tendsto_rpow_atTop (by linarith)).comp
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)

/-- `H = 2^{-(p+1)} → 0`. -/
lemma tendsto_half_pow_succ :
    Tendsto (fun p : ℕ => ((1 : ℝ) / 2) ^ (p + 1)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

/-- `ℓ^α = H^{qα} → 0`. -/
lemma tendsto_ell_rpow (hα : 0 < α) {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun p : ℕ => ((((1 : ℝ) / 2) ^ (p + 1)) ^ q) ^ α) atTop (𝓝 0) := by
  have h := (tendsto_half_pow_succ.pow q).rpow_const (Or.inr hα.le)
  rwa [zero_pow (by omega), zero_rpow hα.ne'] at h

lemma two_le_of_one_lt_mul (hα0 : 0 < α) {q : ℕ} (hq : 1 < (q : ℝ) * (1 - α)) : 2 ≤ q := by
  by_contra hcon
  have : (q : ℝ) ≤ 1 := by exact_mod_cast (by omega : q ≤ 1)
  nlinarith

/-- **Remark 6.11, quantitative form.** For `q ≥ 2`, on the meshes `reductionFamily q p`
with `H = 2^{-(p+1)}` and `ℓ = H^q`, for all large `p` the PC slope of `y` on the first cell
of length `ℓ` satisfies `V^y ≥ c H ℓ^{α-1}` with `c = (2^α - 1) K_α(1)/(8 Γ(α+2)) > 0`. -/
theorem reductionFamily_slope_ge (hα0 : 0 < α) (hα1 : α < 1) {q : ℕ} (hq : 2 ≤ q) :
    ∀ᶠ p in atTop, ∀ U : ℕ → ℝ × ℝ, IsPCSolution α (reductionFamily q p) chainForcing 0 U →
      (2 ^ α - 1) * kernel α 1 / (8 * Gamma (α + 2)) *
          ((1 / 2) ^ (p + 1) * (((1 / 2) ^ (p + 1)) ^ q) ^ (α - 1)) ≤
        ((reductionFamily q p).slope U (2 ^ p + (p + 1) * (q - 1) - 1)).2 := by
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  have hK1 : 0 < kernel α 1 := kernel_pos hα0 one_pos
  have h2α : 1 < (2 : ℝ) ^ α := one_lt_rpow (by norm_num) hα0
  set c1 : ℝ := (2 ^ α - 1) * kernel α 1 / 4 with hc1def
  have hc1 : 0 < c1 := by rw [hc1def]; have := mul_pos (sub_pos.mpr h2α) hK1; positivity
  have hsmall : ∀ᶠ p : ℕ in atTop, ((((1 : ℝ) / 2) ^ (p + 1)) ^ q) ^ α ≤ c1 * Gamma (α + 1) / 4 :=
    (tendsto_ell_rpow hα0 (by omega)).eventually (Iic_mem_nhds (by positivity))
  filter_upwards [hsmall] with p hp U hU
  have hJ : 1 ≤ (p + 1) * (q - 1) := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  have h := reduction_pc_slope_ge hα0 hα1 hJ hU
  rw [reductionFamily_ell (by omega)] at h
  set X := ((1 : ℝ) / 2) ^ (p + 1) * (((1 / 2) ^ (p + 1)) ^ q) ^ (α - 1)
  have hX : 0 ≤ X := by positivity
  set L := ((((1 : ℝ) / 2) ^ (p + 1)) ^ q) ^ α
  have hL : 2 * L / Gamma (α + 1) ≤ c1 / 2 := by
    rw [div_le_iff₀ hΓ1]; linarith
  have hlow : (2 ^ α - 1) * kernel α 1 / (8 * Gamma (α + 2)) * X ≤
      X / Gamma (α + 2) * ((2 ^ α - 1) * kernel α 1 / 4 - 2 * L / Gamma (α + 1)) := by
    have e1 : (2 ^ α - 1) * kernel α 1 / (8 * Gamma (α + 2)) * X =
        X / Gamma (α + 2) * (c1 / 2) := by rw [hc1def]; ring
    rw [e1, ← hc1def]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact hlow.trans h

/-- **Remark 6.11 (repeated step reductions at a positive time).** Consider
`ᶜDᵅ x = t`, `ᶜDᵅ y = x` with zero initial data on `[0, 1]`, and fix an integer
`q > 1/(1 - α)`. The meshes `reductionFamily q p` (steps `H = 2^{-(p+1)}` up to `1/2`, then
halving at each step down to `ℓ = H^q`, then steps `ℓ`) form a refining family with
`1/2 ≤ h_{i+1}/h_i ≤ 1`, on which the PC slopes of `y` are unbounded near `t = 1/2`: for every
`δ > 0` and every `C`, for all large `p` some cell within `δ` of `1/2` carries a slope of `y`
larger than `C`. -/
theorem pc_step_reductions (hα0 : 0 < α) (hα1 : α < 1) {q : ℕ} (hq : 1 < (q : ℝ) * (1 - α)) :
    Refining (reductionFamily q) ∧
      (∀ p i, i + 1 < (reductionFamily q p).N →
        1 / 2 ≤ (reductionFamily q p).h (i + 1) / (reductionFamily q p).h i ∧
          (reductionFamily q p).h (i + 1) / (reductionFamily q p).h i ≤ 1) ∧
      ∀ U : ℕ → ℕ → ℝ × ℝ, (∀ p, IsPCSolution α (reductionFamily q p) chainForcing 0 (U p)) →
        ∀ δ > 0, ∀ C : ℝ, ∀ᶠ p in atTop, ∃ i < (reductionFamily q p).N,
          |(reductionFamily q p).t i - 1 / 2| ≤ δ ∧
            |(reductionFamily q p).t (i + 1) - 1 / 2| ≤ δ ∧
              C ≤ ((reductionFamily q p).slope (U p) i).2 := by
  have hq2 := two_le_of_one_lt_mul hα0 hq
  refine ⟨?_, ?_, ?_⟩
  · intro η hη
    filter_upwards [tendsto_half_pow_succ.eventually (Iic_mem_nhds hη)] with p hp i _
    rw [reductionFamily, reductionMesh_h]
    exact (reductionStep_le p _ i).trans hp
  · intro p i _
    rw [reductionFamily, reductionMesh_h, reductionMesh_h]
    exact reductionStep_ratio p _ i
  · intro U hU δ hδ C
    have hK1 : 0 < kernel α 1 := kernel_pos hα0 one_pos
    have h2α : 1 < (2 : ℝ) ^ α := one_lt_rpow (by norm_num) hα0
    have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
    set c : ℝ := (2 ^ α - 1) * kernel α 1 / (8 * Gamma (α + 2)) with hc
    have hcpos : 0 < c := by rw [hc]; have := mul_pos (sub_pos.mpr h2α) hK1; positivity
    have hlarge := (tendsto_H_mul_ell_rpow (α := α) hq).eventually_ge_atTop (C / c)
    filter_upwards [reductionFamily_slope_ge hα0 hα1 hq2, hlarge,
      tendsto_half_pow_succ.eventually (Iic_mem_nhds hδ)] with p hslope hX hH
    set J := (p + 1) * (q - 1) with hJdef
    have hJ : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hp1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    set n := 2 ^ p + J - 1 with hn
    have hn1 : n + 1 = 2 ^ p + J := by omega
    refine ⟨n, ?_, ?_, ?_, ?_⟩
    · rw [reductionFamily, reductionMesh_N, reductionN]; omega
    · -- `t_n = 1/2 + H - 2ℓ ∈ [1/2, 1/2 + H]`.
      have ht1 := reductionMesh_t_cell p J
      have hstep := reductionMesh_h_cell p J hJ
      have hrel : (reductionMesh p J).t (n + 1) = (reductionMesh p J).t n +
          (reductionMesh p J).h n := by rw [Mesh.h]; ring
      rw [hn1] at hrel
      have hℓ : ((1 : ℝ) / 2) ^ (p + 1 + J) ≤ (1 / 2) ^ (p + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hℓ0 : (0 : ℝ) ≤ (1 / 2) ^ (p + 1 + J) := by positivity
      have e : ((1 : ℝ) / 2) ^ (p + 2) = (1 / 2) ^ (p + 1) / 2 := by ring
      rw [reductionFamily, abs_le]
      constructor <;> linarith
    · have ht1 := reductionMesh_t_cell p J
      have hℓ0 : (0 : ℝ) ≤ (1 / 2) ^ (p + 1 + J) := by positivity
      have hℓ : ((1 : ℝ) / 2) ^ (p + 1 + J) ≤ (1 / 2) ^ (p + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [reductionFamily, hn1, abs_le]
      constructor <;> linarith
    · refine le_trans ?_ (hslope (U p) (hU p))
      rw [div_le_iff₀ hcpos] at hX
      linarith

/-! ### The exact solution and the failure of local convergence -/

/-- The exact solution of `ᶜDᵅ x = t`, `ᶜDᵅ y = x` with zero initial data:
`x(t) = t^{1+α}/Γ(2+α)` and `y(t) = t^{1+2α}/Γ(2+2α)`. -/
noncomputable def chainSolution (α t : ℝ) : ℝ × ℝ := (kernelIntTwo α t, kernelIntTwo (2 * α) t)

/-- `chainSolution` solves the Volterra form of `ᶜDᵅ x = t`, `ᶜDᵅ y = x`, `x(0) = y(0) = 0`
on `[0, 1]`. -/
theorem chainSolution_isVolterraSolution (hα : 0 < α) :
    IsVolterraSolution α 1 chainForcing 0 (chainSolution α) := by
  have h2α : 0 < 2 * α := by linarith
  have hc1 := continuous_kernelIntTwo hα
  have hc2 := continuous_kernelIntTwo h2α
  refine ⟨(hc1.prodMk hc2).continuousOn, (continuous_id.prodMk hc1).continuousOn,
    fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.1 with h0 | htpos
  · rw [← h0, intervalIntegral.integral_same, add_zero]
    simp [chainSolution, kernelIntTwo_zero hα, kernelIntTwo_zero h2α]
  have hint : IntervalIntegrable (fun s => kernel α (t - s) • chainForcing (chainSolution α s) s)
      volume 0 t :=
    (intervalIntegrable_kernel hα t 0 t).smul_continuousOn
      (continuous_id.prodMk hc1).continuousOn
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hint
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.smul_fst,
    Prod.smul_snd, chainForcing, chainSolution, smul_eq_mul] at hfst hsnd
  rw [zero_add]
  simp only [chainForcing, chainSolution]
  ext
  · rw [← hfst]
    have h := integral_kernel_mul_rpow hα (show (-1 : ℝ) < 1 by norm_num) htpos
    simp only [rpow_one] at h
    rw [h, show (1 : ℝ) + 1 = 2 by norm_num, Gamma_two, show α + 1 + 1 = α + 2 by ring,
      kernelIntTwo]
    ring
  · rw [← hsnd]
    simp only [kernelIntTwo]
    have h := integral_kernel_mul_rpow hα (show (-1 : ℝ) < α + 1 by linarith) htpos
    have e : ∫ s in (0 : ℝ)..t, kernel α (t - s) * (s ^ (α + 1) / Gamma (α + 2)) =
        (∫ s in (0 : ℝ)..t, kernel α (t - s) * s ^ (α + 1)) / Gamma (α + 2) := by
      rw [← intervalIntegral.integral_div]
      congr 1; funext s; ring
    rw [e, h, show α + 1 + 1 = α + 2 by ring, show α + (α + 1) + 1 = 2 * α + 2 by ring,
      show α + (α + 1) = 2 * α + 1 by ring]
    have hΓ : Gamma (α + 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    field_simp

lemma hasDerivAt_chainSolution (hα : 0 < α) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (chainSolution α) (kernelInt α s, kernelInt (2 * α) s) s :=
  (hasDerivAt_kernelIntTwo hα hs).prodMk (hasDerivAt_kernelIntTwo (by linarith) hs)

/-- The derivative of the exact solution is bounded on `(0, 1]`. -/
lemma norm_deriv_chainSolution_le (hα : 0 < α) {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    ‖deriv (chainSolution α) s‖ ≤ kernelInt α 1 + kernelInt (2 * α) 1 := by
  have h2α : 0 < 2 * α := by linarith
  rw [(hasDerivAt_chainSolution hα hs.1).deriv, Prod.norm_def]
  have h1 := kernelInt_nonneg hα hs.1.le
  have h2 := kernelInt_nonneg h2α hs.1.le
  have h1' := kernelInt_le_kernelInt hα hs.1.le hs.2
  have h2' := kernelInt_le_kernelInt h2α hs.1.le hs.2
  simp only [Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2]
  exact max_le (by linarith) (by linarith)

/-- The meshes of Remark 6.11 violate (6.8), `max_{j ≤ i} h_j ≤ B h_i`, for every constant `B`:
on the first cell of length `ℓ = H^q`, the first step `H` is longer than `B ℓ` for all large
`p`. -/
theorem reductionFamily_not_pastSteps {q : ℕ} (hq : 2 ≤ q) (B : ℝ) :
    ∀ᶠ p in atTop, ¬ ∀ i < (reductionFamily q p).N, ∀ j ≤ i,
      (reductionFamily q p).h j ≤ B * (reductionFamily q p).h i := by
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)).eventually_gt_atTop B] with p hp hpast
  simp only [Function.comp_apply] at hp
  set J := (p + 1) * (q - 1) with hJdef
  have hJ : p + 1 ≤ J := by
    rw [hJdef]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hp1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hnN : 2 ^ p + J - 1 < (reductionFamily q p).N := by
    rw [reductionFamily, reductionMesh_N, reductionN]; omega
  have h := hpast (2 ^ p + J - 1) hnN 0 (Nat.zero_le _)
  rw [reductionFamily, reductionMesh_h_cell p J (by omega), reductionMesh_h, reductionStep,
    reductionExp, ite_eq_left (by positivity : 0 < 2 ^ p)] at h
  -- `H ≤ B H/2^J` would give `2^J ≤ B`.
  have hpow : (2 : ℝ) ^ (p + 1) ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hJ
  have e : ((1 : ℝ) / 2) ^ (p + 1 + J) = (1 / 2) ^ (p + 1) * ((2 : ℝ) ^ J)⁻¹ := by
    rw [pow_add, one_div, inv_pow, inv_pow]
  rw [e] at h
  have hH : (0 : ℝ) < (1 / 2) ^ (p + 1) := by positivity
  have h2J : (0 : ℝ) < 2 ^ J := by positivity
  have : (2 : ℝ) ^ J ≤ B := by
    have h' : (1 / 2 : ℝ) ^ (p + 1) * 2 ^ J ≤ B * (1 / 2) ^ (p + 1) := by
      calc (1 / 2 : ℝ) ^ (p + 1) * 2 ^ J ≤ B * ((1 / 2) ^ (p + 1) * (2 ^ J)⁻¹) * 2 ^ J :=
            mul_le_mul_of_nonneg_right h h2J.le
        _ = B * (1 / 2) ^ (p + 1) := by field_simp
    nlinarith
  linarith

/-- **Remark 6.11, failure of local convergence.** On the meshes of Remark 6.11, the PC slopes
do not converge to the derivative of the exact solution on `[δ, 1]`: the conclusion
`DerivativeConvergence` of Theorem 6.10 fails. Theorem 6.10 does not apply because these
meshes violate (6.8) (`reductionFamily_not_pastSteps`). -/
theorem pc_step_reductions_not_derivativeConvergence (hα0 : 0 < α) (hα1 : α < 1) {q : ℕ}
    (hq : 1 < (q : ℝ) * (1 - α)) {U : ℕ → ℕ → ℝ × ℝ}
    (hU : ∀ p, IsPCSolution α (reductionFamily q p) chainForcing 0 (U p)) :
    ¬ DerivativeConvergence α (reductionFamily q) U (chainSolution α) := by
  intro hconv
  set B := kernelInt α 1 + kernelInt (2 * α) 1
  have hnear := hconv.away_from_zero (1 / 4) (by norm_num) 1 one_pos
  have hbig := (pc_step_reductions hα0 hα1 hq).2.2 U hU (1 / 4) (by norm_num) (B + 2)
  obtain ⟨p, hp1, i, hi, hti, hti1, hslope⟩ := (hnear.and hbig).exists
  set m := reductionFamily q p
  have hlt := m.lt_succ i hi
  set s := (m.t i + m.t (i + 1)) / 2
  have hs : s ∈ Ioo (m.t i) (m.t (i + 1)) := ⟨by simp only [s]; linarith,
    by simp only [s]; linarith⟩
  rw [abs_le] at hti hti1
  have hs14 : 1 / 4 ≤ s := by simp only [s]; linarith
  have hs1 : s ∈ Set.Ioc 0 1 := ⟨by linarith, by simp only [s]; linarith⟩
  have h1 := hp1 i hi s hs hs14
  have h2 := norm_deriv_chainSolution_le hα0 hs1
  have h3 : ‖m.slope (U p) i‖ ≤ 1 + B := by
    calc ‖m.slope (U p) i‖ = ‖(m.slope (U p) i - deriv (chainSolution α) s) +
          deriv (chainSolution α) s‖ := by rw [sub_add_cancel]
      _ ≤ ‖m.slope (U p) i - deriv (chainSolution α) s‖ + ‖deriv (chainSolution α) s‖ :=
          norm_add_le _ _
      _ ≤ 1 + B := add_le_add h1 h2
  have h4 : (m.slope (U p) i).2 ≤ ‖m.slope (U p) i‖ :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_snd_le _))
  linarith

end CaputoDiffEq.CounterexamplesAM2PC
