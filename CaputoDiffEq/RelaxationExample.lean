import CaputoDiffEq.Graded
import CaputoDiffEq.Defect

set_option autoImplicit false

/-!
# The relaxation example of Corollary 6.2

Corollary 6.2 of the manuscript states that, in the class of Lemma 6.1, the least grading
that guarantees the maximum nodal order `1 + α` for the predictor–corrector (PC) scheme (3.10)
is `r_* = (1 + α)/(α + σ)`, and that for `σ = α` the relaxation equation `ᶜDᵅu = 1 - u`,
`u(0) = 0`, already requires `r_* = (1 + α)/(2α)`. The last paragraph of its proof expands
the first PC error in equation (6.3). `Graded.lean` proves the corollary for `f(u, t) = t^σ`;
this file proves the claims about relaxation. The states are real, `rhs` is
`f(u, t) = 1 - u`, and `solution α t = 1 - E_α(-t^α)`, where `E_α` is the Mittag-Leffler
function `mittagLeffler` of `Gronwall.lean`.

* `solution_isVolterraSolution`: `u(t) = 1 - E_α(-t^α)` solves the Volterra form (1.2) of the
  relaxation equation on every interval `[0, T]`, for every `α > 0`. The fractional integral
  of the series is taken term by term (`integral_kernel_mul_mittagLeffler`). For
  `0 < α < 1`, `eq_solution_of_isVolterraSolution` shows that it is the only continuous
  solution.
* `pcPredictor_one` and `pcSeq_one`: on any mesh with first step `h₀`, the first predictor is
  `h₀^α/Γ(1+α)` and the first PC value is `U₁ = h₀^α/Γ(1+α) - h₀^{2α}/(Γ(1+α)Γ(2+α))`.
* Equation (6.3). `first_pc_error_eq` proves the identity
  `U₁ - u(h₀) = c_{α,α}/Γ(1+α) h₀^{2α} - h₀^{3α}/Γ(1+3α) + R(h₀)` on any mesh, where
  `R(h) = ∑_{k ≥ 4} (-h^α)^k/Γ(1+kα)` is `remainder α h`, and `abs_remainder_le` proves
  `|R(h)| ≤ E_α(1) h^{4α}` for `0 ≤ h ≤ 1`. `first_pc_error` combines the two.
  `sharpnessConstant_self_div` proves `c_{α,α}/Γ(1+α) = 1/Γ(1+2α) - 1/(Γ(1+α)Γ(2+α))`.
* The leading coefficient of (6.3) is positive for every `0 < α < 1` (`leading_coeff_pos`);
  equivalently, `Γ(1+2α) < Γ(1+α)Γ(2+α)` (`Gamma_one_add_two_mul_lt`).
* Relaxation is in the class of Lemma 6.1 with `σ = α`. `rhs_lipschitz` gives (Lip) with
  `L = 1` on all of `ℝ`, and `forcing_regularity` proves that the forcing (1.3),
  `g(t) = E_α(-t^α)`, is `C²` on `(0, T]` and satisfies (6.2) with `σ = α`. The proof uses
  that `E_α` is analytic on `ℝ` (`analyticOnNhd_mittagLeffler`).
* The conclusion of the corollary for relaxation, on the graded mesh (6.1). For
  `0 < r < (1 + α)/(2α)` and every `C`, `first_node_error_eventually` proves
  `U₁ - u(t₁) > C N^{-(1+α)}` for all sufficiently large `N`, and `graded_not_full_order`
  states this in the form of `pc_graded_not_full_order`. `graded_rates` applies Lemma 6.1
  (`graded_rates_pc`) to relaxation. `graded_full_order_iff` combines the two directions: for
  `r ≥ 1`, the maximum PC nodal error is at most `C N^{-(1+α)}` for all sufficiently large `N`
  if and only if `r ≥ (1 + α)/(2α)`.

## Differences from the manuscript

* As everywhere in the library, the equation is used in its Volterra form (1.2). The Caputo
  derivative of `1 - E_α(-t^α)` is not computed.
* The `O(h₀^{4α})` term of (6.3) is given the explicit bound `E_α(1) h₀^{4α}` for `h₀ ≤ 1`.
* The results on the solution, the first PC step, (6.3) and (6.2) are proved for every
  `α > 0`. The results that use the sign of the leading coefficient, Lemma 6.1 or the
  uniqueness of the solution assume `0 < α < 1`, as the manuscript does. The necessity
  results hold for every grading exponent `r > 0`, not only for `r ≥ 1`.
* The manuscript does not check that relaxation satisfies (6.2) with `σ = α`, which
  "in the class of Lemma 6.1" requires; `forcing_regularity` proves it.
-/

open Real MeasureTheory intervalIntegral Set Finset Filter

namespace CaputoDiffEq.RelaxationExample

variable {T α : ℝ}

/-! ### The Mittag-Leffler function -/

/-- `E_α(0) = 1`. -/
lemma mittagLeffler_zero (α : ℝ) : mittagLeffler α 0 = 1 := by
  rw [mittagLeffler, tsum_eq_single 0]
  · simp
  · intro j hj
    simp [zero_pow hj]

/-- `E_α` is the sum of the scalar power series `∑ zʲ/Γ(1 + jα)`. -/
lemma mittagLeffler_eq_ofScalarsSum (α : ℝ) :
    mittagLeffler α =
      FormalMultilinearSeries.ofScalarsSum (E := ℝ) (fun j : ℕ => (Gamma (1 + j * α))⁻¹) := by
  funext z
  rw [FormalMultilinearSeries.ofScalars_sum_eq, mittagLeffler]
  congr 1
  funext j
  rw [smul_eq_mul, div_eq_inv_mul]

/-- `E_α` is analytic on `ℝ`: by `summable_mittagLeffler`, its power series has infinite
radius of convergence. -/
lemma analyticOnNhd_mittagLeffler (hα : 0 < α) : AnalyticOnNhd ℝ (mittagLeffler α) univ := by
  set p := FormalMultilinearSeries.ofScalars ℝ (fun j : ℕ => (Gamma (1 + j * α))⁻¹) with hp
  have hrad : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    refine (summable_mittagLeffler hα (r : ℝ)).congr fun j => ?_
    have hΓ : 0 < Gamma (1 + j * α) :=
      Gamma_pos_of_pos (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hα.le; linarith)
    rw [hp, FormalMultilinearSeries.ofScalars_norm, norm_inv, Real.norm_of_nonneg hΓ.le,
      div_eq_inv_mul]
  have hps := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  rw [hrad] at hps
  rw [mittagLeffler_eq_ofScalarsSum]
  intro z _
  exact hps.analyticAt_of_mem (by simp)

/-- `E_α` is `C^n` on `ℝ` for every `n`. -/
lemma contDiff_mittagLeffler (hα : 0 < α) {n : WithTop ℕ∞} : ContDiff ℝ n (mittagLeffler α) :=
  (analyticOnNhd_mittagLeffler hα).contDiff

/-- `E_α` is continuous on `ℝ`. -/
lemma continuous_mittagLeffler (hα : 0 < α) : Continuous (mittagLeffler α) :=
  (analyticOnNhd_mittagLeffler hα).continuous

/-- One term of the fractional integral of `E_α(-s^α)`:
`∫₀ᵗ K_α(t - s) (-s^α)ʲ/Γ(1 + jα) ds = -(-t^α)^{j+1}/Γ(1 + (j+1)α)` for `t ≥ 0`. -/
lemma integral_kernel_mul_mittagLeffler_term (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    ∫ s in (0 : ℝ)..t, kernel α (t - s) * ((-(s ^ α)) ^ j / Gamma (1 + j * α)) =
      -((-(t ^ α)) ^ (j + 1) / Gamma (1 + (j + 1 : ℕ) * α)) := by
  have h := mul_integral_mittagLeffler_term_mul_kernel hα (-1) j ht
  have hcongr : (fun s => kernel α (t - s) * ((-(s ^ α)) ^ j / Gamma (1 + j * α))) =
      fun s => ((-1) * s ^ α) ^ j / Gamma (1 + j * α) * kernel α (t - s) := by
    funext s
    ring
  rw [hcongr]
  rw [show (-1 : ℝ) * t ^ α = -(t ^ α) by ring] at h
  linarith

/-- **Term-by-term integration.** `∫₀ᵗ K_α(t - s) E_α(-s^α) ds = 1 - E_α(-t^α)` for `t > 0`,
by dominated convergence with the dominating function `K_α(t - s) (t^α)ʲ/Γ(1 + jα)`. -/
lemma integral_kernel_mul_mittagLeffler (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, kernel α (t - s) * mittagLeffler α (-(s ^ α)) =
      1 - mittagLeffler α (-(t ^ α)) := by
  have hK := intervalIntegrable_kernel hα t 0 t
  have hIoc : uIoc 0 t = Ioc 0 t := uIoc_of_le ht.le
  have hΓ : ∀ j : ℕ, 0 < Gamma (1 + j * α) := fun j =>
    Gamma_pos_of_pos (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hα.le; linarith)
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (j : ℕ) s => kernel α (t - s) * ((-(s ^ α)) ^ j / Gamma (1 + j * α)))
    (f := fun s => kernel α (t - s) * mittagLeffler α (-(s ^ α))) (μ := volume) (a := 0) (b := t)
    (fun j s => kernel α (t - s) * ((t ^ α) ^ j / Gamma (1 + j * α))) ?meas ?bound ?summ ?integr
    ?lim
  · simp only [integral_kernel_mul_mittagLeffler_term hα ht.le] at key
    have hE := (summable_mittagLeffler hα (-(t ^ α))).hasSum
    have h1 := ((hasSum_nat_add_iff' 1).mpr hE).neg
    simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, zero_mul, add_zero, Gamma_one,
      div_one] at h1
    rw [key.unique h1, mittagLeffler]
    ring
  · intro j
    have hcont : ContinuousOn (fun s : ℝ => (-(s ^ α)) ^ j / Gamma (1 + j * α)) (uIcc 0 t) :=
      (((continuous_rpow_const hα.le).neg.pow j).div_const _).continuousOn
    exact (intervalIntegrable_iff.mp (hK.mul_continuousOn hcont)).aestronglyMeasurable
  · intro j
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [hIoc] at hs
    have hK0 := kernel_nonneg hα (by linarith [hs.2] : 0 ≤ t - s)
    rw [norm_mul, Real.norm_of_nonneg hK0, norm_div, norm_pow, norm_neg,
      Real.norm_of_nonneg (rpow_nonneg hs.1.le α), Real.norm_of_nonneg (hΓ j).le]
    apply mul_le_mul_of_nonneg_left _ hK0
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (rpow_nonneg hs.1.le α) (rpow_le_rpow hs.1.le hs.2 hα.le) j) (hΓ j).le
  · exact Filter.Eventually.of_forall fun s _ => (summable_mittagLeffler hα _).mul_left _
  · have : (fun s => ∑' j : ℕ, kernel α (t - s) * ((t ^ α) ^ j / Gamma (1 + j * α))) =
        fun s => kernel α (t - s) * mittagLeffler α (t ^ α) := by
      funext s
      rw [tsum_mul_left, mittagLeffler]
    rw [this]
    exact hK.mul_const _
  · exact Filter.Eventually.of_forall fun s _ =>
      (summable_mittagLeffler hα _).hasSum.mul_left _

/-! ### The relaxation equation and its solution -/

/-- The right-hand side `f(u, t) = 1 - u` of the relaxation equation `ᶜDᵅu = 1 - u`. -/
def rhs (u _t : ℝ) : ℝ := 1 - u

/-- The solution `u(t) = 1 - E_α(-t^α)` of `ᶜDᵅu = 1 - u`, `u(0) = 0`. -/
noncomputable def solution (α t : ℝ) : ℝ := 1 - mittagLeffler α (-(t ^ α))

/-- The forcing (1.3) along the solution is `g(t) = f(u(t), t) = E_α(-t^α)`. -/
lemma rhs_solution (α t : ℝ) : rhs (solution α t) t = mittagLeffler α (-(t ^ α)) := by
  simp [rhs, solution]

/-- `f(u, t) = 1 - u` satisfies (Lip) on all of `ℝ` with `L = 1`. -/
lemma rhs_lipschitz (x y s : ℝ) : |rhs x s - rhs y s| ≤ 1 * |x - y| := by
  rw [rhs, rhs, show 1 - x - (1 - y) = -(x - y) by ring, abs_neg, one_mul]

/-- `u(t) = 1 - E_α(-t^α)` solves the Volterra form (1.2),
`u(t) = ∫₀ᵗ K_α(t - s)(1 - u(s)) ds`, of `ᶜDᵅu = 1 - u`, `u(0) = 0`, on every interval
`[0, T]`. -/
theorem solution_isVolterraSolution (hα : 0 < α) (T : ℝ) :
    IsVolterraSolution α T rhs 0 (solution α) := by
  have hcont : Continuous fun s : ℝ => mittagLeffler α (-(s ^ α)) :=
    (continuous_mittagLeffler hα).comp (continuous_rpow_const hα.le).neg
  refine ⟨(continuous_const.sub hcont).continuousOn, ?_, ?_⟩
  · simp only [rhs_solution]
    exact hcont.continuousOn
  · intro t ht
    rcases ht.1.eq_or_lt with h0 | htpos
    · rw [← h0, intervalIntegral.integral_same, solution, zero_rpow hα.ne', neg_zero,
        mittagLeffler_zero]
      ring
    · simp only [rhs_solution, smul_eq_mul, zero_add]
      rw [integral_kernel_mul_mittagLeffler hα htpos, solution]

/-- For `0 < α < 1`, every continuous solution of the Volterra form (1.2) of
`ᶜDᵅu = 1 - u`, `u(0) = 0`, on `[0, T]` is `1 - E_α(-t^α)`: the case `D_max = 0` of
`volterra_defect_error`, since `f` is `1`-Lipschitz. -/
theorem eq_solution_of_isVolterraSolution (hα0 : 0 < α) (hα1 : α < 1) {u : ℝ → ℝ}
    (hu : IsVolterraSolution α T rhs 0 u) : ∀ t ∈ Icc 0 T, u t = solution α t := by
  have hs := solution_isVolterraSolution hα0 T
  have key := volterra_defect_error (Lu := 1) (Dm := 0) hα0 hα1 zero_le_one le_rfl
    (D := univ) (Ghat := fun s => rhs (solution α s) s) hu hs.1
    (fun t ht => (intervalIntegrable_kernel hα0 t 0 t).smul_continuousOn
      (hs.2.1.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)))
    hs.2.2
    (fun x _ y _ s _ => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact rhs_lipschitz x y s)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun s _ => by simp)
  intro t ht
  have := key t ht
  rw [mul_zero] at this
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp this)).symm

/-! ### The first predictor–corrector step -/

/-- The first AB1 weight is `A_{1,0} = h₀^α/Γ(1+α)`. -/
lemma ab1Weight_one_zero (hα : 0 < α) (m : Mesh T) :
    ab1Weight α m.t 1 0 = m.h 0 ^ α / Gamma (1 + α) := by
  rw [ab1Weight, sub_self, kernelInt_zero hα, sub_zero, kernelInt, Mesh.h, add_comm α 1]

/-- The first PC predictor for relaxation is `V₁ = h₀^α/Γ(1+α)`. -/
theorem pcPredictor_one (hα : 0 < α) (m : Mesh T) :
    pcPredictor α m.t rhs 0 (pcSeq α m.t rhs 0) 1 = m.h 0 ^ α / Gamma (1 + α) := by
  rw [pcPredictor, ab1Sum, Finset.sum_range_one, (pcSeq_isPCSolution α m rhs 0).1, rhs,
    ab1Weight_one_zero hα m, smul_eq_mul, sub_zero, mul_one, zero_add]

/-- The first PC value for relaxation is `U₁ = h₀^α/Γ(1+α) - h₀^{2α}/(Γ(1+α)Γ(2+α))`: the
corrector (3.10) with the predictor of `pcPredictor_one`. -/
theorem pcSeq_one (hα : 0 < α) (m : Mesh T) (hN : 1 ≤ m.N) :
    pcSeq α m.t rhs 0 1 =
      m.h 0 ^ α / Gamma (1 + α) - m.h 0 ^ (2 * α) / (Gamma (1 + α) * Gamma (2 + α)) := by
  have hU := pcSeq_isPCSolution α m rhs 0
  rw [hU.2 1 le_rfl hN, pcPredictor_one hα m]
  simp only [am2Sum, Finset.sum_range_one, hU.1, rhs, smul_eq_mul, zero_add, sub_zero, mul_one]
  have hw0 : am2Weight α m.t 1 0 = am2Left α m.t 1 0 := by simp [am2Weight]
  have hw1 : am2Weight α m.t 1 1 = am2Right α m.t 1 0 := by simp [am2Weight]
  have hsum := m.am2Left_add_am2Right hα (i := 0) (by omega) 1
  have hdiag : am2Right α m.t 1 0 = m.h 0 ^ α / Gamma (α + 2) :=
    m.am2Right_diag hα (i := 0) (by omega)
  have hpos : 0 < m.h 0 := m.h_pos (by omega)
  have h2 : m.h 0 ^ (2 * α) = m.h 0 ^ α * m.h 0 ^ α := by rw [two_mul, rpow_add hpos]
  have hΓ1 : 0 < Gamma (1 + α) := Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Gamma (2 + α) := Gamma_pos_of_pos (by linarith)
  rw [hw0, hw1, show am2Left α m.t 1 0 = ab1Weight α m.t 1 0 - am2Right α m.t 1 0 by linarith,
    ab1Weight_one_zero hα m, hdiag, h2, add_comm α 2]
  field_simp
  ring

/-! ### The expansion (6.3) -/

/-- The tail `R(h) = ∑_{k ≥ 4} (-h^α)^k/Γ(1 + kα)` of the series of `E_α(-h^α)`. -/
noncomputable def remainder (α h : ℝ) : ℝ :=
  ∑' k : ℕ, (-(h ^ α)) ^ (k + 4) / Gamma (1 + ((k + 4 : ℕ) : ℝ) * α)

/-- The series defining `remainder α h` converges. -/
lemma hasSum_remainder (hα : 0 < α) (h : ℝ) :
    HasSum (fun k : ℕ => (-(h ^ α)) ^ (k + 4) / Gamma (1 + ((k + 4 : ℕ) : ℝ) * α))
      (remainder α h) :=
  ((summable_nat_add_iff 4).mpr (summable_mittagLeffler hα (-(h ^ α)))).hasSum

/-- `(h^α)ⁿ = h^{nα}` for `h ≥ 0`. -/
lemma rpow_pow_eq_rpow_mul {h : ℝ} (hh : 0 ≤ h) (α : ℝ) (n : ℕ) :
    (h ^ α) ^ n = h ^ ((n : ℝ) * α) := by
  rw [← rpow_mul_natCast hh, mul_comm]

/-- `E_α(-h^α) = 1 - h^α/Γ(1+α) + h^{2α}/Γ(1+2α) - h^{3α}/Γ(1+3α) + R(h)` for `h ≥ 0`. -/
lemma mittagLeffler_neg_rpow_eq (hα : 0 < α) {h : ℝ} (hh : 0 ≤ h) :
    mittagLeffler α (-(h ^ α)) = 1 - h ^ α / Gamma (1 + α) + h ^ (2 * α) / Gamma (1 + 2 * α) -
      h ^ (3 * α) / Gamma (1 + 3 * α) + remainder α h := by
  have hE := (summable_mittagLeffler hα (-(h ^ α))).hasSum
  have h4 := (hasSum_nat_add_iff' 4).mpr hE
  have heq := h4.unique (hasSum_remainder hα h)
  rw [← mittagLeffler] at heq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.cast_zero, zero_mul,
    add_zero, Gamma_one, div_one, zero_add, pow_one, Nat.cast_one, one_mul] at heq
  have h2 : (-(h ^ α)) ^ 2 = h ^ (2 * α) := by
    rw [neg_sq, rpow_pow_eq_rpow_mul hh]; norm_num
  have h3 : (-(h ^ α)) ^ 3 = -h ^ (3 * α) := by
    rw [Odd.neg_pow (by decide), rpow_pow_eq_rpow_mul hh]; norm_num
  rw [h2, h3] at heq
  linear_combination heq

/-- `c_{α,σ} = Γ(1+σ)/Γ(1+α+σ) - 1/Γ(2+α)` for `σ ≥ 0`, by two Beta integrals. -/
lemma sharpnessConstant_eq (hα : 0 < α) {σ : ℝ} (hσ : 0 ≤ σ) :
    sharpnessConstant α σ = Gamma (1 + σ) / Gamma (1 + α + σ) - 1 / Gamma (2 + α) := by
  have hK := intervalIntegrable_kernel hα 1 0 1
  have h1 : IntervalIntegrable (fun s => kernel α (1 - s) * s ^ σ) volume 0 1 :=
    hK.mul_continuousOn (continuousOn_id.rpow_const fun _ _ => Or.inr hσ)
  have h2 : IntervalIntegrable (fun s => kernel α (1 - s) * s) volume 0 1 :=
    hK.mul_continuousOn continuousOn_id
  have hs : ∫ s in (0 : ℝ)..1, kernel α (1 - s) * s =
      ∫ s in (0 : ℝ)..1, kernel α (1 - s) * s ^ (1 : ℝ) := by
    simp only [rpow_one]
  rw [sharpnessConstant, show (fun s => kernel α (1 - s) * (s ^ σ - s)) =
      fun s => kernel α (1 - s) * s ^ σ - kernel α (1 - s) * s by funext s; ring,
    intervalIntegral.integral_sub h1 h2, hs, integral_kernel_mul_rpow hα (by linarith) one_pos,
    integral_kernel_mul_rpow hα (by norm_num) one_pos, one_rpow, one_rpow, mul_one, mul_one,
    show (1 : ℝ) + 1 = 2 by norm_num, Gamma_two, add_comm σ 1, show α + σ + 1 = 1 + α + σ by ring,
    show α + 1 + 1 = 2 + α by ring]

/-- The leading coefficient of (6.3): `c_{α,α}/Γ(1+α) = 1/Γ(1+2α) - 1/(Γ(1+α)Γ(2+α))`. -/
theorem sharpnessConstant_self_div (hα : 0 < α) :
    sharpnessConstant α α / Gamma (1 + α) =
      1 / Gamma (1 + 2 * α) - 1 / (Gamma (1 + α) * Gamma (2 + α)) := by
  have hΓ1 : 0 < Gamma (1 + α) := Gamma_pos_of_pos (by linarith)
  rw [sharpnessConstant_eq hα hα.le, show 1 + α + α = 1 + 2 * α by ring]
  field_simp

/-- **Equation (6.3)**, exact form. On any mesh, the first PC value for relaxation satisfies
`U₁ - u(t₁) = c_{α,α}/Γ(1+α) h₀^{2α} - h₀^{3α}/Γ(1+3α) + R(h₀)`, with
`R(h) = ∑_{k ≥ 4} (-h^α)^k/Γ(1 + kα)` and `t₁ = h₀`. -/
theorem first_pc_error_eq (hα : 0 < α) (m : Mesh T) (hN : 1 ≤ m.N) :
    pcSeq α m.t rhs 0 1 - solution α (m.t 1) =
      sharpnessConstant α α / Gamma (1 + α) * m.h 0 ^ (2 * α) -
        m.h 0 ^ (3 * α) / Gamma (1 + 3 * α) + remainder α (m.h 0) := by
  have ht1 : m.t 1 = m.h 0 := by rw [Mesh.h, m.t_zero, sub_zero]
  have hpos : 0 < m.h 0 := m.h_pos (by omega)
  rw [pcSeq_one hα m hN, solution, ht1, mittagLeffler_neg_rpow_eq hα hpos.le,
    sharpnessConstant_self_div hα]
  ring

/-- The remainder in (6.3) is `O(h^{4α})`: `|R(h)| ≤ E_α(1) h^{4α}` for `0 ≤ h ≤ 1`. -/
theorem abs_remainder_le (hα : 0 < α) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    |remainder α h| ≤ mittagLeffler α 1 * h ^ (4 * α) := by
  have hΓ : ∀ j : ℕ, 0 < Gamma (1 + j * α) := fun j =>
    Gamma_pos_of_pos (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hα.le; linarith)
  have hE1 := (summable_mittagLeffler hα 1).hasSum
  have htail := (hasSum_nat_add_iff' 4).mpr hE1
  have hx0 : 0 ≤ h ^ α := rpow_nonneg h0 α
  have hx1 : h ^ α ≤ 1 := rpow_le_one h0 h1 hα.le
  have hbound := (hasSum_remainder hα h).norm_le_of_bounded (htail.mul_left (h ^ (4 * α)))
    fun k => by
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg hx0,
        abs_of_nonneg (hΓ (k + 4)).le, one_pow, pow_add, mul_div_assoc']
      apply div_le_div_of_nonneg_right _ (hΓ (k + 4)).le
      have h4 : (h ^ α) ^ 4 = h ^ (4 * α) := by rw [rpow_pow_eq_rpow_mul h0 α 4]; norm_num
      rw [h4, mul_one]
      exact mul_le_of_le_one_left (rpow_nonneg h0 _) (pow_le_one₀ hx0 hx1)
  rw [Real.norm_eq_abs] at hbound
  refine hbound.trans ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg h0 _)
  rw [mittagLeffler]
  have hfin : 0 ≤ ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / Gamma (1 + i * α) :=
    Finset.sum_nonneg fun i _ => div_nonneg (by simp) (hΓ i).le
  linarith

/-- **Equation (6.3)** with an explicit bound on the remainder: on any mesh with `h₀ ≤ 1`,
`|U₁ - u(t₁) - (c_{α,α}/Γ(1+α) h₀^{2α} - h₀^{3α}/Γ(1+3α))| ≤ E_α(1) h₀^{4α}`. -/
theorem first_pc_error (hα : 0 < α) (m : Mesh T) (hN : 1 ≤ m.N) (hh : m.h 0 ≤ 1) :
    |pcSeq α m.t rhs 0 1 - solution α (m.t 1) -
        (sharpnessConstant α α / Gamma (1 + α) * m.h 0 ^ (2 * α) -
          m.h 0 ^ (3 * α) / Gamma (1 + 3 * α))| ≤ mittagLeffler α 1 * m.h 0 ^ (4 * α) := by
  rw [first_pc_error_eq hα m hN, add_sub_cancel_left]
  exact abs_remainder_le hα (m.h_pos (by omega)).le hh

/-- The leading coefficient of (6.3) is positive for every `0 < α < 1`. -/
theorem leading_coeff_pos (hα0 : 0 < α) (hα1 : α < 1) :
    0 < sharpnessConstant α α / Gamma (1 + α) :=
  div_pos (sharpnessConstant_pos hα0 hα0 hα1) (Gamma_pos_of_pos (by linarith))

/-- The positivity of the leading coefficient of (6.3), written as `Γ(1+2α) < Γ(1+α)Γ(2+α)`
for `0 < α < 1`. -/
theorem Gamma_one_add_two_mul_lt (hα0 : 0 < α) (hα1 : α < 1) :
    Gamma (1 + 2 * α) < Gamma (1 + α) * Gamma (2 + α) := by
  have h := leading_coeff_pos hα0 hα1
  rw [sharpnessConstant_self_div hα0, sub_pos] at h
  have hΓ1 : 0 < Gamma (1 + 2 * α) := Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Gamma (1 + α) * Gamma (2 + α) :=
    mul_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos (by linarith))
  rwa [one_div_lt_one_div hΓ2 hΓ1] at h

/-! ### The forcing satisfies (6.2) with `σ = α` -/

/-- **The relaxation forcing satisfies (6.2) with `σ = α`.** The forcing
`g(t) = f(u(t), t) = E_α(-t^α)` is `C²` on `(0, T]`, and there are constants `C₁, C₂` with
`|g'(t)| ≤ C₁ t^{α-1}` and `|g''(t)| ≤ C₂ t^{α-2}` for each `0 < t ≤ T`. The proof writes
`g = E_α ∘ (t ↦ -t^α)` with `E_α` analytic, and bounds `E_α'` and `E_α''` on `[-T^α, 0]`. -/
theorem forcing_regularity (hα : 0 < α) (T : ℝ) :
    ContDiffOn ℝ 2 (fun s => rhs (solution α s) s) (Ioc 0 T) ∧
      ∃ C₁ C₂ : ℝ, ∀ t ∈ Ioc 0 T,
        |derivWithin (fun s => rhs (solution α s) s) (Ioc 0 T) t| ≤ C₁ * t ^ (α - 1) ∧
        |iteratedDerivWithin 2 (fun s => rhs (solution α s) s) (Ioc 0 T) t| ≤
          C₂ * t ^ (α - 2) := by
  have hg : (fun s => rhs (solution α s) s) = fun s => mittagLeffler α (-(s ^ α)) := by
    funext s
    exact rhs_solution α s
  rw [hg]
  set ψ := mittagLeffler α with hψdef
  have hψ : AnalyticOnNhd ℝ ψ univ := analyticOnNhd_mittagLeffler hα
  have hψ1 : AnalyticOnNhd ℝ (deriv ψ) univ := hψ.deriv
  have hψ2 : AnalyticOnNhd ℝ (deriv (deriv ψ)) univ := hψ1.deriv
  set g₁ : ℝ → ℝ := fun s => deriv ψ (-(s ^ α)) * -(α * s ^ (α - 1)) with hg₁
  set g₂ : ℝ → ℝ := fun s => deriv (deriv ψ) (-(s ^ α)) * -(α * s ^ (α - 1)) *
      -(α * s ^ (α - 1)) + deriv ψ (-(s ^ α)) * -(α * ((α - 1) * s ^ (α - 1 - 1))) with hg₂
  have hp : ∀ t, 0 < t → HasDerivAt (fun s => -(s ^ α)) (-(α * t ^ (α - 1))) t := fun t ht =>
    (hasDerivAt_rpow_const (Or.inl ht.ne')).neg
  have hd1 : ∀ t, 0 < t → HasDerivAt (fun s => ψ (-(s ^ α))) (g₁ t) t := fun t ht =>
    ((hψ _ (mem_univ _)).differentiableAt.hasDerivAt).comp t (hp t ht)
  have hd2 : ∀ t, 0 < t → HasDerivAt g₁ (g₂ t) t := by
    intro t ht
    have hq : HasDerivAt (fun s => -(α * s ^ (α - 1))) (-(α * ((α - 1) * t ^ (α - 1 - 1)))) t :=
      ((hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul α).neg
    have hc : HasDerivAt (fun s => deriv ψ (-(s ^ α)))
        (deriv (deriv ψ) (-(t ^ α)) * -(α * t ^ (α - 1))) t :=
      ((hψ1 _ (mem_univ _)).differentiableAt.hasDerivAt).comp t (hp t ht)
    exact hc.mul hq
  refine ⟨fun t ht => ?_, ?_⟩
  · exact (((contDiff_mittagLeffler hα).contDiffAt).comp t
      (contDiffAt_rpow_const_of_ne ht.1.ne').neg).contDiffWithinAt
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := -(T ^ α)) (b := 0)).exists_bound_of_continuousOn
    hψ1.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := -(T ^ α)) (b := 0)).exists_bound_of_continuousOn
    hψ2.continuous.continuousOn
  refine ⟨max M₁ 0 * α, max M₂ 0 * α ^ 2 * T ^ α + max M₁ 0 * (α * |α - 1|), fun t ht => ?_⟩
  have ht0 : 0 < t := ht.1
  have hmem : -(t ^ α) ∈ Icc (-(T ^ α)) 0 :=
    ⟨neg_le_neg (rpow_le_rpow ht0.le ht.2 hα.le), neg_nonpos.mpr (rpow_nonneg ht0.le α)⟩
  have hb1 : |deriv ψ (-(t ^ α))| ≤ max M₁ 0 := (hM₁ _ hmem).trans (le_max_left _ _)
  have hb2 : |deriv (deriv ψ) (-(t ^ α))| ≤ max M₂ 0 := (hM₂ _ hmem).trans (le_max_left _ _)
  have hU : ∀ s ∈ Ioc 0 T, UniqueDiffWithinAt ℝ (Ioc 0 T) s := uniqueDiffOn_Ioc 0 T
  have hdw : ∀ s ∈ Ioc 0 T, derivWithin (fun s => ψ (-(s ^ α))) (Ioc 0 T) s = g₁ s := fun s hs =>
    (hd1 s hs.1).hasDerivWithinAt.derivWithin (hU s hs)
  have hdw2 : iteratedDerivWithin 2 (fun s => ψ (-(s ^ α))) (Ioc 0 T) t = g₂ t := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hdw (hdw t ht)]
    exact (hd2 t ht0).hasDerivWithinAt.derivWithin (hU t ht)
  rw [hdw t ht, hdw2]
  have hA : 0 ≤ t ^ (α - 2) := rpow_nonneg ht0.le _
  have hB : 0 ≤ t ^ (α - 1) := rpow_nonneg ht0.le _
  have hM₁0 : 0 ≤ max M₁ 0 := le_max_right _ _
  have hM₂0 : 0 ≤ max M₂ 0 := le_max_right _ _
  constructor
  · rw [hg₁, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hα.le hB), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb1 hα.le) hB
  · have hpow : t ^ (α - 1) * t ^ (α - 1) = t ^ α * t ^ (α - 2) := by
      rw [← rpow_add ht0, ← rpow_add ht0]
      ring_nf
    have htT : t ^ α ≤ T ^ α := rpow_le_rpow ht0.le ht.2 hα.le
    have e : g₂ t = deriv (deriv ψ) (-(t ^ α)) * (α ^ 2 * (t ^ α * t ^ (α - 2))) -
        deriv ψ (-(t ^ α)) * (α * (α - 1) * t ^ (α - 2)) := by
      rw [hg₂, ← hpow, show α - 1 - 1 = α - 2 by ring]
      ring
    have habs1 : |deriv (deriv ψ) (-(t ^ α)) * (α ^ 2 * (t ^ α * t ^ (α - 2)))| =
        |deriv (deriv ψ) (-(t ^ α))| * (α ^ 2 * (t ^ α * t ^ (α - 2))) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ α ^ 2 * (t ^ α * t ^ (α - 2)))]
    have habs2 : |deriv ψ (-(t ^ α)) * (α * (α - 1) * t ^ (α - 2))| =
        |deriv ψ (-(t ^ α))| * (α * |α - 1| * t ^ (α - 2)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hA, abs_of_pos hα]
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [habs1, habs2]
    have h1 : |deriv (deriv ψ) (-(t ^ α))| * (α ^ 2 * (t ^ α * t ^ (α - 2))) ≤
        max M₂ 0 * α ^ 2 * T ^ α * t ^ (α - 2) := by
      calc |deriv (deriv ψ) (-(t ^ α))| * (α ^ 2 * (t ^ α * t ^ (α - 2)))
          ≤ max M₂ 0 * (α ^ 2 * (T ^ α * t ^ (α - 2))) := by
            apply mul_le_mul hb2 _ (by positivity) hM₂0
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htT hA) (sq_nonneg α)
        _ = max M₂ 0 * α ^ 2 * T ^ α * t ^ (α - 2) := by ring
    have h2 : |deriv ψ (-(t ^ α))| * (α * |α - 1| * t ^ (α - 2)) ≤
        max M₁ 0 * (α * |α - 1|) * t ^ (α - 2) := by
      calc |deriv ψ (-(t ^ α))| * (α * |α - 1| * t ^ (α - 2))
          ≤ max M₁ 0 * (α * |α - 1| * t ^ (α - 2)) :=
            mul_le_mul_of_nonneg_right hb1 (by positivity)
        _ = max M₁ 0 * (α * |α - 1|) * t ^ (α - 2) := by ring
    calc |deriv (deriv ψ) (-(t ^ α))| * (α ^ 2 * (t ^ α * t ^ (α - 2))) +
          |deriv ψ (-(t ^ α))| * (α * |α - 1| * t ^ (α - 2))
        ≤ max M₂ 0 * α ^ 2 * T ^ α * t ^ (α - 2) + max M₁ 0 * (α * |α - 1|) * t ^ (α - 2) :=
          add_le_add h1 h2
      _ = (max M₂ 0 * α ^ 2 * T ^ α + max M₁ 0 * (α * |α - 1|)) * t ^ (α - 2) := by ring

/-! ### Graded meshes: relaxation requires the grading `r_* = (1 + α)/(2α)` -/

/-- Lower bound for the first PC error: on any mesh with `h₀ ≤ 1`,
`U₁ - u(t₁) ≥ h₀^{2α} (c_{α,α}/Γ(1+α) - (1/Γ(1+3α) + E_α(1)) h₀^α)`. -/
lemma first_pc_error_ge (hα : 0 < α) (m : Mesh T) (hN : 1 ≤ m.N) (hh : m.h 0 ≤ 1) :
    m.h 0 ^ (2 * α) * (sharpnessConstant α α / Gamma (1 + α) -
        (1 / Gamma (1 + 3 * α) + mittagLeffler α 1) * m.h 0 ^ α) ≤
      pcSeq α m.t rhs 0 1 - solution α (m.t 1) := by
  have hpos : 0 < m.h 0 := m.h_pos (by omega)
  have hR := abs_remainder_le hα hpos.le hh
  have h43 : m.h 0 ^ (4 * α) ≤ m.h 0 ^ (3 * α) :=
    rpow_le_rpow_of_exponent_ge hpos hh (by linarith)
  have h3 : m.h 0 ^ (3 * α) = m.h 0 ^ (2 * α) * m.h 0 ^ α := by
    rw [← rpow_add hpos]
    ring_nf
  have hE0 := mittagLeffler_nonneg hα zero_le_one
  have hRlow : -(mittagLeffler α 1 * (m.h 0 ^ (2 * α) * m.h 0 ^ α)) ≤ remainder α (m.h 0) := by
    rw [← h3]
    have := neg_abs_le (remainder α (m.h 0))
    nlinarith [mul_le_mul_of_nonneg_left h43 hE0]
  rw [first_pc_error_eq hα m hN, h3]
  have hexp : m.h 0 ^ (2 * α) * (sharpnessConstant α α / Gamma (1 + α) -
        (1 / Gamma (1 + 3 * α) + mittagLeffler α 1) * m.h 0 ^ α) =
      sharpnessConstant α α / Gamma (1 + α) * m.h 0 ^ (2 * α) -
        m.h 0 ^ (2 * α) * m.h 0 ^ α / Gamma (1 + 3 * α) -
          mittagLeffler α 1 * (m.h 0 ^ (2 * α) * m.h 0 ^ α) := by
    ring
  rw [hexp]
  linarith

/-- **Corollary 6.2** for relaxation, necessity, in a strong form. Let `0 < α < 1` and
`0 < r < (1 + α)/(2α)`. For each `C`, for all sufficiently large `N`, the first PC value on
the graded mesh `t_n = T (n/N)^r` exceeds the exact value by more than `C N^{-(1+α)}`. -/
theorem first_node_error_eventually (hα0 : 0 < α) (hα1 : α < 1) {r : ℝ} (hT : 0 < T)
    (hr0 : 0 < r) (hr : r < (1 + α) / (2 * α)) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N, C * (N : ℝ) ^ (-(1 + α)) <
      pcSeq α (gradedMesh hT r hr0 N hN).t rhs 0 1 -
        solution α ((gradedMesh hT r hr0 N hN).t 1) := by
  set c := sharpnessConstant α α / Gamma (1 + α) with hc_def
  have hc : 0 < c := leading_coeff_pos hα0 hα1
  set K := 1 / Gamma (1 + 3 * α) + mittagLeffler α 1 with hK_def
  have hK : 0 < K := by
    have hΓ3 : 0 < Gamma (1 + 3 * α) := Gamma_pos_of_pos (by linarith)
    have := mittagLeffler_nonneg hα0 zero_le_one
    positivity
  have hr' : r * (2 * α) < 1 + α := by rwa [lt_div_iff₀ (by linarith)] at hr
  set γ := 1 + α - r * (2 * α) with hγ
  have hγpos : 0 < γ := by linarith
  -- The first step `h₀ = T N^{-r}` and its power `h₀^α` tend to zero, while `N^γ → ∞`.
  have hh0 : Tendsto (fun N : ℕ => T * (N : ℝ) ^ (-r)) atTop (nhds 0) := by
    have := ((tendsto_rpow_neg_atTop hr0).comp tendsto_natCast_atTop_atTop).const_mul T
    simpa using this
  have hhα : Tendsto (fun N : ℕ => (T * (N : ℝ) ^ (-r)) ^ α) atTop (nhds 0) := by
    have := ((continuous_rpow_const hα0.le).tendsto 0).comp hh0
    simpa [Function.comp_def, zero_rpow hα0.ne'] using this
  have hNγ : Tendsto (fun N : ℕ => (N : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγpos).comp tendsto_natCast_atTop_atTop
  have hT2 : 0 < c / 2 * T ^ (2 * α) := by positivity
  filter_upwards [hh0.eventually (gt_mem_nhds one_pos),
    hhα.eventually (gt_mem_nhds (show 0 < c / (2 * K) by positivity)),
    hNγ.eventually_gt_atTop (C / (c / 2 * T ^ (2 * α)))] with N h1 h2 h3
  intro hN
  set m := gradedMesh hT r hr0 N hN with hm
  have hm0 : m.h 0 = T * (N : ℝ) ^ (-r) := gradedMesh.h_zero hT hr0 hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlow := first_pc_error_ge hα0 m hN (by rw [hm0]; exact h1.le)
  rw [hm0] at hlow
  have hx : 0 < T * (N : ℝ) ^ (-r) := mul_pos hT (rpow_pos_of_pos hNpos _)
  have hsplit : (N : ℝ) ^ (-r * (2 * α)) = (N : ℝ) ^ γ * (N : ℝ) ^ (-(1 + α)) := by
    rw [← rpow_add hNpos, hγ]
    ring_nf
  have hA : (T * (N : ℝ) ^ (-r)) ^ (2 * α) =
      T ^ (2 * α) * (N : ℝ) ^ γ * (N : ℝ) ^ (-(1 + α)) := by
    rw [mul_rpow hT.le (rpow_nonneg hNpos.le _), ← rpow_mul hNpos.le, hsplit]
    ring
  have hKB : K * (T * (N : ℝ) ^ (-r)) ^ α < c / 2 := by
    rw [lt_div_iff₀ (by positivity)] at h2
    linarith
  have hCN : C < c / 2 * T ^ (2 * α) * (N : ℝ) ^ γ := by
    rw [div_lt_iff₀ hT2] at h3
    linarith
  have hApos : 0 < (T * (N : ℝ) ^ (-r)) ^ (2 * α) := rpow_pos_of_pos hx _
  have hNa : 0 < (N : ℝ) ^ (-(1 + α)) := rpow_pos_of_pos hNpos _
  calc C * (N : ℝ) ^ (-(1 + α))
      < c / 2 * T ^ (2 * α) * (N : ℝ) ^ γ * (N : ℝ) ^ (-(1 + α)) :=
        mul_lt_mul_of_pos_right hCN hNa
    _ = c / 2 * (T * (N : ℝ) ^ (-r)) ^ (2 * α) := by rw [hA]; ring
    _ ≤ (T * (N : ℝ) ^ (-r)) ^ (2 * α) * (c - K * (T * (N : ℝ) ^ (-r)) ^ α) := by nlinarith
    _ ≤ _ := hlow

/-- **Corollary 6.2** for relaxation, necessity, in the form of `pc_graded_not_full_order`.
Let `0 < α < 1` and `0 < r < (1 + α)/(2α)`. For each `C` there is `N ≥ 1` such that the
first-node PC error on the graded mesh `t_n = T (n/N)^r` exceeds `C N^{-(1+α)}`. -/
theorem graded_not_full_order (hα0 : 0 < α) (hα1 : α < 1) {r : ℝ} (hT : 0 < T) (hr0 : 0 < r)
    (hr : r < (1 + α) / (2 * α)) (C : ℝ) :
    ∃ N : ℕ, ∃ hN : 0 < N, C * (N : ℝ) ^ (-(1 + α)) <
      |pcSeq α (gradedMesh hT r hr0 N hN).t rhs 0 1 -
        solution α ((gradedMesh hT r hr0 N hN).t 1)| := by
  obtain ⟨N, hN⟩ :=
    ((first_node_error_eventually hα0 hα1 hT hr0 hr C).and (eventually_gt_atTop 0)).exists
  exact ⟨N, hN.2, (hN.1 hN.2).trans_le (le_abs_self _)⟩

/-- **Lemma 6.1** for relaxation, the sufficiency part of Corollary 6.2. By
`forcing_regularity` and `rhs_lipschitz`, relaxation satisfies the hypotheses of
`graded_rates_pc` with `σ = α`, `L = 1` and `D = ℝ`. Hence, for each `r ≥ 1`, the maximum PC
nodal error on the graded mesh is at most `C N^{-min(2rα, 1+α)}` for all sufficiently large
`N`. -/
theorem graded_rates (hα0 : 0 < α) (hα1 : α < 1) {r : ℝ} (hr : 1 ≤ r) (hT : 0 < T) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ hN : 0 < N, ∀ n ≤ N,
      |pcSeq α (gradedMesh hT r (by linarith) N hN).t rhs 0 n -
          solution α ((gradedMesh hT r (by linarith) N hN).t n)| ≤
        C * (N : ℝ) ^ (-min (r * (2 * α)) (1 + α)) := by
  obtain ⟨hcd, C₁, C₂, hb⟩ := forcing_regularity hα0 T
  obtain ⟨C, N₀, hC⟩ := graded_rates_pc (T := T) hα0 hα1 (σ := α) (r := r) (L := 1)
    (C₁ := C₁) (C₂ := C₂) hα0 hα1.le hr hT
  refine ⟨C, N₀, fun N hN₀ hN n hn => ?_⟩
  have key := hC N hN₀ hN rhs 0 (solution α) univ (solution_isVolterraSolution hα0 T)
    (fun x _ y _ s => rhs_lipschitz x y s) hcd hb
    (fun _ _ => ⟨mem_univ _, mem_univ _, mem_univ _⟩) n hn
  rwa [← two_mul] at key

/-- **Corollary 6.2** for relaxation: `ᶜDᵅu = 1 - u`, `u(0) = 0`, requires the grading
`r_* = (1 + α)/(2α)`. For `0 < α < 1` and `r ≥ 1`, the maximum PC nodal error on the graded
mesh `t_n = T (n/N)^r` is at most `C N^{-(1+α)}` for all sufficiently large `N`, for some
constant `C`, if and only if `r ≥ (1 + α)/(2α)`. -/
theorem graded_full_order_iff (hα0 : 0 < α) (hα1 : α < 1) {r : ℝ} (hr : 1 ≤ r) (hT : 0 < T) :
    (∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ hN : 0 < N, ∀ n ≤ N,
      |pcSeq α (gradedMesh hT r (by linarith) N hN).t rhs 0 n -
          solution α ((gradedMesh hT r (by linarith) N hN).t n)| ≤
        C * (N : ℝ) ^ (-(1 + α))) ↔ (1 + α) / (2 * α) ≤ r := by
  constructor
  · rintro ⟨C, N₀, hC⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨N, hN⟩ := ((first_node_error_eventually hα0 hα1 hT (by linarith) hlt C).and
      (eventually_ge_atTop (max N₀ 1))).exists
    have hN1 : 0 < N := by have := le_of_max_le_right hN.2; omega
    have h1 := hN.1 hN1
    have h2 := hC N (le_of_max_le_left hN.2) hN1 1 hN1
    have h3 := le_abs_self (pcSeq α (gradedMesh hT r (by linarith) N hN1).t rhs 0 1 -
      solution α ((gradedMesh hT r (by linarith) N hN1).t 1))
    linarith
  · intro hle
    obtain ⟨C, N₀, hC⟩ := graded_rates hα0 hα1 hr hT
    have hmin : min (r * (2 * α)) (1 + α) = 1 + α :=
      min_eq_right (by rwa [div_le_iff₀ (by linarith)] at hle)
    refine ⟨C, N₀, fun N hN₀ hN n hn => ?_⟩
    have key := hC N hN₀ hN n hn
    rwa [hmin] at key

end CaputoDiffEq.RelaxationExample
