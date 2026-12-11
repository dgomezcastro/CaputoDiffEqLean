import CaputoDiffEq.Defect

set_option autoImplicit false

/-!
# Series solutions of the Riccati equations (Appendices C and D)

Appendices C and D compute reference solutions of the European Riccati equation (1.4) and of
the geometric Asian Riccati equation (11.3) from Taylor series in a fractional power of `t`,
followed by Padé approximants. This file proves the statements about the series. States are
complex numbers: `IsVolterraSolution` is used with `E = ℂ` as a real normed space, so a
solution satisfies the Volterra form (1.2), `u(t) = u₀ + ∫₀ᵗ K_α(t - s) f(u(s), s) ds`, with
`u₀ = 0`. The series `∑ₙ cₙ t^{nβ}` is `fracSeries β c t`.

## Appendix C, European Riccati series

Let `f(u) = a + bu + cu²` with complex `a, b, c`; (1.4) has `a = -(ξ² + iξ)/2`,
`b = iρνξ - κ` and `c = ν²/2`. `IsEuropeanCoeff α a b c d` is the recursion of Appendix C,
`d₁ = a/Γ(1+α)` and `d_{k+1} = Γ(1+kα)/Γ(1+(k+1)α) (b d_k + c ∑_{j=1}^{k-1} d_j d_{k-j})`
for each `k ≥ 1`, with the convention `d₀ = 0`; `europeanCoeff` constructs this sequence
(`isEuropeanCoeff_europeanCoeff`). The results hold for every `α > 0`, not only `α = 3/4`.

* `european_series_isVolterraSolution`: if `∑ |d_k| T^{kα} < ∞`, then
  `u(t) = ∑ d_k t^{kα}` solves (1.2) on `[0, T]`.
* `isEuropeanCoeff_of_isVolterraSolution`: conversely, if `T > 0` and a series of this
  form with `∑ |d_k| T^{kα} < ∞` solves (1.2) on `[0, T]`, then `d` satisfies the recursion.
* `european_solution_eq_series`: for `0 < α < 1`, every continuous solution of (1.2) on
  `[0, T]` equals the series. This uses the uniqueness theorem `eq_of_isVolterraSolution`,
  which follows from Lemma A.1 through `volterra_defect_error`.
* `european_coeff_le_catalan`, `european_coeff_bound`: `|d_k| ≤ σ^k C_k ≤ (4σ)^k` with
  `σ = (|a| + |b| + |c|)/Γ(1+α)` and `C_k` the Catalan numbers, and
  `european_series_local`: for some `T₀ > 0` (one can take `T₀^α = 1/(8σ + 1)`), the series
  converges and solves (1.2) on `[0, T]` for each `0 ≤ T ≤ T₀`.
* `european_one_sided_damping` is (C.1), `Re(conj(x - y)(f(x) - f(y))) ≤ -μ|x - y|²` with
  `μ = -Re b - 2c` on the unit disk for real `c ≥ 0`, and `european_boundary_drift` is the
  bound `Re(η̄ f(η)) ≤ |a| + Re b + c` for `|η| = 1`. `european_benchmark_constants` checks
  `μ = 0.9979` and `|a| + Re b + c < 0` for the parameters of Section 11 with `ξ = 1`.

## Appendix D, geometric Asian series

`asianForcing b κ ρ ν` is the forcing `F_ζ(u, t)` of (11.3) with `z(t) = bt`, where
`b = ζ/T` in the paper; the parameters are complex (real in the paper). `IsAsianCoeff` is
recursion (D.1) with `c_j = 0` for `j < 3` and `c_{n-4} = 0` for `n < 4`, and `asianCoeff`
constructs the sequence (`isAsianCoeff_asianCoeff`). The variable is `x = t^{1/4}` and
`α = 3/4`.

* `asian_series_isVolterraSolution`: if `∑ |cₙ| T^{n/4} < ∞`, then `u(t) = ∑ cₙ t^{n/4}`
  solves the Volterra form of (11.3) on `[0, T]`.
* `isAsianCoeff_of_isVolterraSolution`: conversely, a solution of this form on `[0, T]`,
  `T > 0`, has coefficients satisfying (D.1). Together the two results check (D.1) against
  (11.3): the recursion is exactly the coefficient identity of the equation.
* `asian_solution_eq_series`: every continuous solution of (11.3) on `[0, T]` equals the
  series.
* `asian_coeff_leading`: `cₙ = 0` for `n < 7` and `c₇ = -(b/2)/Γ(11/4)`;
  `asian_series_norm_le` and `asian_forcing_norm_le` give the claims of Section 11.2,
  `u_ζ(t) = O(t^{7/4})` and `F_ζ(u_ζ(t), t) = -ζt/(2T) + O(t^{7/4})`, on `[0, T]`.
* `asian_coeff_le_catalan`, `asian_coeff_bound` and `asian_series_local`: local convergence
  ("the series converges locally"). Instead of the contraction on bounded holomorphic
  functions sketched in Appendix D, the proof bounds the coefficients by Catalan numbers,
  `|cₙ| ≤ σⁿ Cₙ ≤ (4σ)ⁿ`, and takes `T₀ = (8σ)^{-4}`.

## General tools

* `hasSum_integral_kernel_fracSeries`: term-by-term fractional integration,
  `I^α ∑ φₙ t^{nβ} = ∑ φₙ Γ(1+nβ)/Γ(1+nβ+α) t^{α+nβ}`, from `integral_kernel_mul_rpow`
  and dominated convergence.
* `isVolterraSolution_fracSeries` and `coeff_of_isVolterraSolution_fracSeries`: a series
  in `t^β` with `α = pβ` solves the Volterra equation if and only if its coefficients satisfy
  `c_{n+p} = Γ(1+nβ)/Γ(1+nβ+α) φₙ`, where `φₙ` are the coefficients of the forcing.
* `eq_zero_of_tsum_coeff_mul_pow_eq_zero`: a power series vanishing on `(0, R]` has zero
  coefficients. `gamma_ratio_le`: `Γ(1+c)/Γ(1+c+α) ≤ 1/Γ(1+α)` for `c ≥ 0`.

## Not formalized

* The Padé approximants (the `[40/40]` approximant of Appendix C and the `[m/m]` and
  `[96/96]` approximants of Appendix D), the Chebyshev interpolant `w`, the interval
  arithmetic bounds `‖w‖_∞ < 0.783`, `‖ᶜDᵅw - f(w)‖_∞ < 4.46 × 10⁻¹⁸` and
  `|w - R| < 1.1 × 10⁻³⁴`, the PC error bounds and the empirical comparisons. These are
  computations, not theorems.
* The maximum principle for Caputo derivatives cited from Luchko, which Appendix C uses to
  keep `u` in the unit disk and to prove `‖u - w‖_∞ ≤ ‖ᶜDᵅw - f(w)‖_∞/μ`. The library has no
  Caputo derivative; only the algebraic inequalities used there are proved.
* Convergence of the European series at `T = 0.1` and `T = 1`, where Appendix C evaluates
  the degree-96 Taylor polynomial. It depends on the radius of convergence for the benchmark
  parameters, which is a numerical fact; `european_series_local` only gives a smaller `T₀`.
* The derivative bounds of Lemma 7.1 with `σ = 1` for the Asian forcing, which would need
  term-by-term differentiation of the series.
-/

open Real MeasureTheory intervalIntegral Set Finset

namespace CaputoDiffEq.SeriesSolutions

/-! ### Power series in a fractional power of `t` -/

/-- The power series `∑ₙ cₙ xⁿ` in the fractional power `x = t^β`. -/
noncomputable def fracSeries (β : ℝ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑' n, c n * ((t ^ β : ℝ) : ℂ) ^ n

/-- The Cauchy product coefficients `∑_{j=0}^n c_j d_{n-j}`. -/
def cauchyCoeff (c d : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range (n + 1), c j * d (n - j)

/-- The norm of a term `cₙ xⁿ` with `x ≥ 0`. -/
lemma norm_coeff_mul_pow (c : ℕ → ℂ) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ‖c n * (x : ℂ) ^ n‖ = ‖c n‖ * x ^ n := by
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hx]

/-- Absolute convergence of `∑ ‖cₙ‖ Rⁿ` gives absolute convergence of `∑ ‖cₙ‖ rⁿ` for
`0 ≤ r ≤ R`. -/
lemma summable_norm_mul_pow_of_le {c : ℕ → ℂ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (hc : Summable fun n => ‖c n‖ * R ^ n) : Summable fun n => ‖c n‖ * r ^ n :=
  hc.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n))
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrR n) (norm_nonneg _))

/-- The power series `∑ cₙ xⁿ` converges at `x ≥ 0` if `∑ ‖cₙ‖ xⁿ` does. -/
lemma hasSum_coeff_mul_pow {c : ℕ → ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hc : Summable fun n => ‖c n‖ * x ^ n) :
    HasSum (fun n => c n * (x : ℂ) ^ n) (∑' n, c n * (x : ℂ) ^ n) :=
  (Summable.of_norm (by simpa only [norm_coeff_mul_pow c hx] using hc)).hasSum

/-- For `0 ≤ t ≤ T` the series defining `fracSeries β c t` converges. -/
lemma hasSum_fracSeries {β T t : ℝ} (hβ : 0 ≤ β) {c : ℕ → ℂ}
    (hc : Summable fun n => ‖c n‖ * (T ^ β) ^ n) (ht : t ∈ Icc 0 T) :
    HasSum (fun n => c n * ((t ^ β : ℝ) : ℂ) ^ n) (fracSeries β c t) :=
  hasSum_coeff_mul_pow (rpow_nonneg ht.1 β)
    (summable_norm_mul_pow_of_le (rpow_nonneg ht.1 β) (rpow_le_rpow ht.1 ht.2 hβ) hc)

/-- `fracSeries β c` is continuous on `[0, T]` if `∑ ‖cₙ‖ T^{nβ} < ∞` (Weierstrass M-test). -/
lemma continuousOn_fracSeries {β T : ℝ} (hβ : 0 < β) {c : ℕ → ℂ}
    (hc : Summable fun n => ‖c n‖ * (T ^ β) ^ n) : ContinuousOn (fracSeries β c) (Icc 0 T) := by
  refine continuousOn_tsum (u := fun n => ‖c n‖ * (T ^ β) ^ n) (fun n => ?_) hc ?_
  · exact (continuous_const.mul
      ((Complex.continuous_ofReal.comp (continuous_rpow_const hβ.le)).pow n)).continuousOn
  · intro n t ht
    rw [norm_coeff_mul_pow c (rpow_nonneg ht.1 β)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (rpow_nonneg ht.1 β) (rpow_le_rpow ht.1 ht.2 hβ.le) n) (norm_nonneg _)

/-- At `t = 0` the series reduces to its constant term. -/
lemma fracSeries_zero {β : ℝ} (hβ : β ≠ 0) (c : ℕ → ℂ) : fracSeries β c 0 = c 0 := by
  rw [fracSeries, zero_rpow hβ, Complex.ofReal_zero, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- The Cauchy product of two absolutely convergent series is absolutely convergent. -/
lemma summable_cauchyCoeff {c d : ℕ → ℂ} {x : ℝ} (hx : 0 ≤ x) (hc : Summable fun n => ‖c n‖ * x ^ n)
    (hd : Summable fun n => ‖d n‖ * x ^ n) : Summable fun n => ‖cauchyCoeff c d n‖ * x ^ n := by
  have hc' : Summable fun n => ‖‖c n‖ * x ^ n‖ := by
    simpa only [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hx _))] using hc
  have hd' : Summable fun n => ‖‖d n‖ * x ^ n‖ := by
    simpa only [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hx _))] using hd
  have h := summable_norm_sum_mul_range_of_summable_norm hc' hd'
  refine h.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hx _)) (fun n => ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hx _))
      (mul_nonneg (norm_nonneg _) (pow_nonneg hx _)))]
  calc ‖cauchyCoeff c d n‖ * x ^ n ≤ (∑ k ∈ range (n + 1), ‖c k‖ * ‖d (n - k)‖) * x ^ n := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx _)
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun k _ => norm_mul _ _
    _ = ∑ k ∈ range (n + 1), ‖c k‖ * x ^ k * (‖d (n - k)‖ * x ^ (n - k)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show x ^ n = x ^ k * x ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hkn]]
        ring

/-- The square of a power series: `(∑ cₙ xⁿ)(∑ dₙ xⁿ) = ∑ (c ⋆ d)ₙ xⁿ`. -/
lemma tsum_mul_tsum_eq_cauchyCoeff {c d : ℕ → ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hc : Summable fun n => ‖c n‖ * x ^ n) (hd : Summable fun n => ‖d n‖ * x ^ n) :
    (∑' n, c n * (x : ℂ) ^ n) * (∑' n, d n * (x : ℂ) ^ n) =
      ∑' n, cauchyCoeff c d n * (x : ℂ) ^ n := by
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (by simpa only [norm_coeff_mul_pow c hx] using hc)
    (by simpa only [norm_coeff_mul_pow d hx] using hd)]
  congr 1
  funext n
  rw [cauchyCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show (x : ℂ) ^ n = (x : ℂ) ^ k * (x : ℂ) ^ (n - k) by
    rw [← pow_add, Nat.add_sub_cancel' hkn]]
  ring

/-! ### Term-by-term fractional integration -/

/-- `I^α` applied to one term: `∫₀ᵗ K_α(t - s) φ s^{nβ} ds = φ Γ(1+nβ)/Γ(1+nβ+α) t^α t^{nβ}`. -/
lemma integral_kernel_smul_term {α β t : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (ht : 0 < t) (φ : ℂ)
    (n : ℕ) :
    ∫ s in (0 : ℝ)..t, kernel α (t - s) • (φ * ((s ^ β : ℝ) : ℂ) ^ n) =
      φ * ((Gamma (β * n + 1) / Gamma (α + β * n + 1) * t ^ α * (t ^ β) ^ n : ℝ) : ℂ) := by
  have h1 : EqOn (fun s => kernel α (t - s) • (φ * ((s ^ β : ℝ) : ℂ) ^ n))
      (fun s => φ * ((kernel α (t - s) * s ^ (β * n) : ℝ) : ℂ)) (uIcc 0 t) := by
    intro s hs
    rw [uIcc_of_le ht.le] at hs
    simp only
    rw [Complex.real_smul, rpow_mul_natCast hs.1]
    push_cast
    ring
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal,
    integral_kernel_mul_rpow hα
      (by have := mul_nonneg hβ (Nat.cast_nonneg (α := ℝ) n); linarith : -1 < β * n) ht,
    rpow_add ht,
    rpow_mul_natCast ht.le]
  congr 2
  ring

/-- **Term-by-term integration.** If `∑ ‖φₙ‖ t^{nβ} < ∞`, then
`∫₀ᵗ K_α(t - s) ∑ φₙ s^{nβ} ds = ∑ φₙ Γ(1+nβ)/Γ(1+nβ+α) t^α t^{nβ}`, by dominated convergence
with the dominating function `K_α(t - s) ∑ ‖φₙ‖ t^{nβ}`. -/
lemma hasSum_integral_kernel_fracSeries {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t)
    {φ : ℕ → ℂ} (hφ : Summable fun n => ‖φ n‖ * (t ^ β) ^ n) :
    HasSum (fun n => φ n *
        ((Gamma (β * n + 1) / Gamma (α + β * n + 1) * t ^ α * (t ^ β) ^ n : ℝ) : ℂ))
      (∫ s in (0 : ℝ)..t, kernel α (t - s) • fracSeries β φ s) := by
  have hK := intervalIntegrable_kernel hα t 0 t
  have hIoc : uIoc 0 t = Ioc 0 t := uIoc_of_le ht.le
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun n s => kernel α (t - s) • (φ n * ((s ^ β : ℝ) : ℂ) ^ n))
    (f := fun s => kernel α (t - s) • fracSeries β φ s) (μ := volume) (a := 0) (b := t)
    (fun n s => kernel α (t - s) * (‖φ n‖ * (t ^ β) ^ n)) ?meas ?bound ?summ ?integr ?lim
  · simpa only [integral_kernel_smul_term hα hβ.le ht] using key
  · intro n
    have hcont : ContinuousOn (fun s : ℝ => φ n * ((s ^ β : ℝ) : ℂ) ^ n) (uIcc 0 t) :=
      (continuous_const.mul
        ((Complex.continuous_ofReal.comp (continuous_rpow_const hβ.le)).pow n)).continuousOn
    exact (intervalIntegrable_iff.mp (hK.smul_continuousOn hcont)).aestronglyMeasurable
  · intro n
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [hIoc] at hs
    have hK0 := kernel_nonneg hα (by linarith [hs.2] : 0 ≤ t - s)
    rw [norm_smul, Real.norm_of_nonneg hK0, norm_coeff_mul_pow _ (rpow_nonneg hs.1.le β)]
    apply mul_le_mul_of_nonneg_left _ hK0
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rpow_nonneg hs.1.le β)
      (rpow_le_rpow hs.1.le hs.2 hβ.le) n) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun s _ => hφ.mul_left _
  · have : (fun s => ∑' n, kernel α (t - s) * (‖φ n‖ * (t ^ β) ^ n)) =
        fun s => kernel α (t - s) * ∑' n, ‖φ n‖ * (t ^ β) ^ n := by
      funext s
      exact tsum_mul_left
    rw [this]
    exact hK.mul_const _
  · refine Filter.Eventually.of_forall fun s hs => ?_
    rw [hIoc] at hs
    exact (hasSum_fracSeries hβ.le hφ ⟨hs.1.le, hs.2⟩).const_smul (kernel α (t - s))

/-- `Γ(1+c)/Γ(1+c+α) ≤ 1/Γ(1+α)` for `c ≥ 0`: integrate `K_α(1 - s) s^c ≤ K_α(1 - s)`
over `[0, 1]`. -/
lemma gamma_ratio_le {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    Gamma (c + 1) / Gamma (α + c + 1) ≤ 1 / Gamma (α + 1) := by
  have h1 := integral_kernel_mul_rpow hα (by linarith : -1 < c) one_pos
  rw [one_rpow, mul_one] at h1
  have h2 : ∫ s in (0 : ℝ)..1, kernel α (1 - s) = 1 / Gamma (α + 1) := by
    rw [integral_kernel hα]
    simp [kernelInt, zero_rpow hα.ne']
  rw [← h1, ← h2]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (intervalIntegrable_kernel hα 1 0 1).mul_continuousOn
      (continuous_rpow_const hc).continuousOn
  · exact intervalIntegrable_kernel hα 1 0 1
  · intro s hs
    have hK := kernel_nonneg hα (by linarith [hs.2] : 0 ≤ 1 - s)
    calc kernel α (1 - s) * s ^ c ≤ kernel α (1 - s) * 1 :=
          mul_le_mul_of_nonneg_left (rpow_le_one hs.1 hs.2 hc) hK
      _ = kernel α (1 - s) := mul_one _

/-- `Γ(1+c)/Γ(1+c+α) ≥ 0` for `c ≥ 0` and `α > 0`. -/
lemma gamma_ratio_nonneg {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    0 ≤ Gamma (c + 1) / Gamma (α + c + 1) :=
  div_nonneg (Gamma_pos_of_pos (by linarith)).le (Gamma_pos_of_pos (by linarith)).le

/-! ### Uniqueness of the coefficients -/

/-- **Uniqueness of power series coefficients.** If `∑ ‖eₙ‖ Rⁿ < ∞` for some `R > 0` and
`∑ eₙ xⁿ = 0` for each `0 < x ≤ R`, then every `eₙ` vanishes. If `e_j = 0` for `j < m`, then
`|e_m| ≤ x ∑_k |e_{k+m+1}| R^k` for each `0 < x ≤ R`. -/
lemma eq_zero_of_tsum_coeff_mul_pow_eq_zero {e : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (he : Summable fun n => ‖e n‖ * R ^ n)
    (h0 : ∀ x ∈ Ioc 0 R, ∑' n, e n * (x : ℂ) ^ n = 0) : ∀ n, e n = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have htail : Summable fun k => ‖e (k + (m + 1))‖ * R ^ k := by
    have h1 : Summable fun k => ‖e (k + (m + 1))‖ * R ^ (k + (m + 1)) :=
      (summable_nat_add_iff (f := fun n => ‖e n‖ * R ^ n) (m + 1)).mpr he
    refine (h1.mul_right (R ^ (m + 1))⁻¹).congr fun k => ?_
    have hRm : R ^ (m + 1) ≠ 0 := pow_ne_zero _ hR.ne'
    rw [pow_add]
    field_simp
  set B := ∑' k, ‖e (k + (m + 1))‖ * R ^ k with hB
  have hB0 : 0 ≤ B := tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)
  have hbound : ∀ x ∈ Ioc 0 R, ‖e m‖ ≤ x * B := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hsx : Summable fun n => ‖e n‖ * x ^ n := summable_norm_mul_pow_of_le hx0.le hx.2 he
    have hS : HasSum (fun n => e n * (x : ℂ) ^ n) 0 := by
      have := hasSum_coeff_mul_pow hx0.le hsx
      rwa [h0 x hx] at this
    have hS1 : HasSum (fun k => e (k + m) * (x : ℂ) ^ (k + m)) 0 := by
      have := (hasSum_nat_add_iff' (f := fun n => e n * (x : ℂ) ^ n) m).mpr hS
      have hz : ∑ i ∈ range m, e i * (x : ℂ) ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rwa [hz, sub_zero] at this
    have hxm : (x : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hx0.ne')
    have hS2 : HasSum (fun k => e (k + m) * (x : ℂ) ^ k) 0 := by
      convert hS1.mul_left ((x : ℂ) ^ m)⁻¹ using 1
      · funext k
        rw [pow_add]
        field_simp
      · simp
    have hS3 : HasSum (fun k => e (k + (m + 1)) * (x : ℂ) ^ (k + 1)) (-e m) := by
      have := (hasSum_nat_add_iff' (f := fun k => e (k + m) * (x : ℂ) ^ k) 1).mpr hS2
      convert this using 1
      · funext k
        rw [show k + 1 + m = k + (m + 1) by ring]
      · simp
    have hg : HasSum (fun k => x * (‖e (k + (m + 1))‖ * R ^ k)) (x * B) :=
      htail.hasSum.mul_left x
    have := hS3.norm_le_of_bounded hg fun k => by
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg hx0.le, pow_succ]
      calc ‖e (k + (m + 1))‖ * (x ^ k * x) = x * (‖e (k + (m + 1))‖ * x ^ k) := by ring
        _ ≤ x * (‖e (k + (m + 1))‖ * R ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hx0.le hx.2 k) (norm_nonneg _)) hx0.le
    rwa [norm_neg] at this
  by_contra hne
  have hpos : 0 < ‖e m‖ := norm_pos_iff.mpr hne
  set x := min R (‖e m‖ / (2 * (B + 1))) with hxdef
  have hx0 : 0 < x := lt_min hR (by positivity)
  have hxR : x ≤ R := min_le_left _ _
  have hx2 : x ≤ ‖e m‖ / (2 * (B + 1)) := min_le_right _ _
  have h1 := hbound x ⟨hx0, hxR⟩
  have h2 : x * B ≤ ‖e m‖ / (2 * (B + 1)) * B := mul_le_mul_of_nonneg_right hx2 hB0
  have h3 : ‖e m‖ / (2 * (B + 1)) * B < ‖e m‖ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### Series solutions of Volterra equations -/

/-- **Series solutions.** Let `α = pβ` with `p ≥ 1` and `β > 0`, and let `u(t) = ∑ cₘ t^{mβ}`
with `∑ ‖cₘ‖ T^{mβ} < ∞`. Suppose that on `[0, T]` the forcing is a power series in the same
variable, `f(u(s), s) = ∑ φₙ s^{nβ}` with `∑ ‖φₙ‖ T^{nβ} < ∞`. If `cₘ = 0` for `m < p` and
`c_{n+p} = Γ(1+nβ)/Γ(1+nβ+α) φₙ` for each `n`, then `u` solves the Volterra equation
with `u₀ = 0` on `[0, T]`: integrate term by term and use `t^α t^{nβ} = t^{(n+p)β}`. -/
theorem isVolterraSolution_fracSeries {α β T : ℝ} (hβ : 0 < β) {p : ℕ} (hp : 0 < p)
    (hαβ : α = p * β) {c φ : ℕ → ℂ} {f : ℂ → ℝ → ℂ}
    (hc : Summable fun n => ‖c n‖ * (T ^ β) ^ n) (hφ : Summable fun n => ‖φ n‖ * (T ^ β) ^ n)
    (hf : ∀ s ∈ Icc 0 T, f (fracSeries β c s) s = fracSeries β φ s)
    (hlow : ∀ m < p, c m = 0)
    (hrec : ∀ n : ℕ,
      c (n + p) = ((Gamma (β * n + 1) / Gamma (α + β * n + 1) : ℝ) : ℂ) * φ n) :
    IsVolterraSolution α T f 0 (fracSeries β c) := by
  have hα : 0 < α := by rw [hαβ]; exact mul_pos (by exact_mod_cast hp) hβ
  refine ⟨continuousOn_fracSeries hβ hc, (continuousOn_fracSeries hβ hφ).congr hf, ?_⟩
  intro t ht
  rcases ht.1.eq_or_lt with h0 | htpos
  · rw [← h0, fracSeries_zero hβ.ne', hlow 0 hp, intervalIntegral.integral_same, add_zero]
  · have hsub : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    have hint := hasSum_integral_kernel_fracSeries hα hβ htpos
      (summable_norm_mul_pow_of_le (rpow_nonneg ht.1 β) (rpow_le_rpow ht.1 ht.2 hβ.le) hφ)
    rw [intervalIntegral.integral_congr (g := fun s => kernel α (t - s) • fracSeries β φ s)
      (fun s hs => by simp only [hf s (hsub hs)]), zero_add]
    have hx : t ^ α = (t ^ β) ^ p := by rw [hαβ, mul_comm, rpow_mul_natCast ht.1]
    have hshift : HasSum (fun n => c (n + p) * ((t ^ β : ℝ) : ℂ) ^ (n + p))
        (∫ s in (0 : ℝ)..t, kernel α (t - s) • fracSeries β φ s) := by
      convert hint using 1
      funext n
      rw [hrec n, hx]
      push_cast
      ring
    have := (hasSum_nat_add_iff (f := fun m => c m * ((t ^ β : ℝ) : ℂ) ^ m) p).mp hshift
    rw [Finset.sum_eq_zero (fun i hi => by rw [hlow i (Finset.mem_range.mp hi), zero_mul]),
      add_zero] at this
    exact this.tsum_eq

/-- **Converse of `isVolterraSolution_fracSeries`.** If `u(t) = ∑ cₘ t^{mβ}` solves the
Volterra equation with `u₀ = 0` on `[0, T]` with `T > 0`, then its coefficients satisfy the
recursion: comparing the two sides gives two power series in `x = t^β` that agree for
`0 < x ≤ T^β`, so their coefficients agree. -/
theorem coeff_of_isVolterraSolution_fracSeries {α β T : ℝ} (hβ : 0 < β) {p : ℕ} (hp : 0 < p)
    (hαβ : α = p * β) (hT : 0 < T) {c φ : ℕ → ℂ} {f : ℂ → ℝ → ℂ}
    (hc : Summable fun n => ‖c n‖ * (T ^ β) ^ n) (hφ : Summable fun n => ‖φ n‖ * (T ^ β) ^ n)
    (hf : ∀ s ∈ Icc 0 T, f (fracSeries β c s) s = fracSeries β φ s)
    (hu : IsVolterraSolution α T f 0 (fracSeries β c)) :
    (∀ m < p, c m = 0) ∧
      ∀ n : ℕ, c (n + p) = ((Gamma (β * n + 1) / Gamma (α + β * n + 1) : ℝ) : ℂ) * φ n := by
  have hα : 0 < α := by rw [hαβ]; exact mul_pos (by exact_mod_cast hp) hβ
  set G : ℕ → ℝ := fun n => Gamma (β * n + 1) / Gamma (α + β * n + 1) with hG
  set e : ℕ → ℂ := fun m => if p ≤ m then (G (m - p) : ℂ) * φ (m - p) else 0 with he
  set R := T ^ β with hRdef
  have hR : 0 < R := rpow_pos_of_pos hT β
  have hG0 : ∀ n : ℕ, 0 ≤ G n := fun n =>
    gamma_ratio_nonneg hα (mul_nonneg hβ.le (Nat.cast_nonneg n))
  have hGle : ∀ n : ℕ, G n ≤ 1 / Gamma (α + 1) := fun n =>
    gamma_ratio_le hα (mul_nonneg hβ.le (Nat.cast_nonneg n))
  have hesum : Summable fun m => ‖e m‖ * R ^ m := by
    rw [← summable_nat_add_iff p]
    refine (hφ.mul_left (R ^ p / Gamma (α + 1))).of_nonneg_of_le
      (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)) fun n => ?_
    simp only [he, le_add_iff_nonneg_left, zero_le, ite_true, Nat.add_sub_cancel]
    rw [norm_mul, Complex.norm_of_nonneg (hG0 n), pow_add]
    have hΓ := Gamma_pos_of_pos (by linarith : 0 < α + 1)
    calc G n * ‖φ n‖ * (R ^ n * R ^ p) = G n * (R ^ p * (‖φ n‖ * R ^ n)) := by ring
      _ ≤ 1 / Gamma (α + 1) * (R ^ p * (‖φ n‖ * R ^ n)) :=
        mul_le_mul_of_nonneg_right (hGle n)
          (mul_nonneg (pow_nonneg hR.le _) (mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)))
      _ = R ^ p / Gamma (α + 1) * (‖φ n‖ * R ^ n) := by ring
  have hdiff : ∀ x ∈ Ioc 0 R, ∑' m, (c m - e m) * (x : ℂ) ^ m = 0 := by
    intro x hx
    set t := x ^ β⁻¹ with htdef
    have htx : t ^ β = x := rpow_inv_rpow hx.1.le hβ.ne'
    have ht0 : 0 < t := rpow_pos_of_pos hx.1 _
    have htT : t ≤ T := by
      calc t = x ^ β⁻¹ := rfl
        _ ≤ R ^ β⁻¹ := rpow_le_rpow hx.1.le hx.2 (inv_nonneg.mpr hβ.le)
        _ = T := rpow_rpow_inv hT.le hβ.ne'
    have hsub : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht0.le]
      exact Icc_subset_Icc le_rfl htT
    have hv := hu.2.2 t ⟨ht0.le, htT⟩
    rw [intervalIntegral.integral_congr (g := fun s => kernel α (t - s) • fracSeries β φ s)
      (fun s hs => by simp only [hf s (hsub hs)]), zero_add] at hv
    have hint := hasSum_integral_kernel_fracSeries hα hβ ht0
      (summable_norm_mul_pow_of_le (rpow_nonneg ht0.le β) (rpow_le_rpow ht0.le htT hβ.le) hφ)
    rw [← hv] at hint
    have hxp : t ^ α = x ^ p := by rw [hαβ, mul_comm, rpow_mul_natCast ht0.le, htx]
    have hshift : HasSum (fun n => e (n + p) * (x : ℂ) ^ (n + p)) (fracSeries β c t) := by
      convert hint using 1
      funext n
      simp only [he, le_add_iff_nonneg_left, zero_le, ite_true, Nat.add_sub_cancel, hG]
      rw [hxp, htx]
      push_cast
      ring
    have hE := (hasSum_nat_add_iff (f := fun m => e m * (x : ℂ) ^ m) p).mp hshift
    rw [Finset.sum_eq_zero (fun i hi => by
      simp [he, not_le.mpr (Finset.mem_range.mp hi)]), add_zero] at hE
    have hC : HasSum (fun m => c m * (x : ℂ) ^ m) (fracSeries β c t) := by
      have := hasSum_fracSeries hβ.le hc ⟨ht0.le, htT⟩
      rwa [htx] at this
    have := (hC.sub hE).tsum_eq
    rw [sub_self] at this
    rw [← this]
    congr 1
    funext m
    ring
  have hcsum : Summable fun m => ‖c m - e m‖ * R ^ m := by
    refine (hc.add hesum).of_nonneg_of_le
      (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)) fun m => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg hR.le _)
  have hzero := eq_zero_of_tsum_coeff_mul_pow_eq_zero hR hcsum hdiff
  have hce : ∀ m, c m = e m := fun m => sub_eq_zero.mp (hzero m)
  refine ⟨fun m hm => ?_, fun n => ?_⟩
  · rw [hce m]
    simp [he, not_le.mpr hm]
  · rw [hce (n + p)]
    simp [he, hG]

/-! ### Uniqueness of Volterra solutions -/

/-- **Uniqueness.** If `f(·, s)` is Lipschitz on each ball, uniformly for `s ∈ [0, T]`, then
two continuous solutions of the Volterra equation on `[0, T]` agree. This is the case
`D_max = 0` of `volterra_defect_error`, on a ball containing both solutions. -/
theorem eq_of_isVolterraSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {f : E → ℝ → E} {u0 : E}
    {u v : ℝ → E}
    (hlip : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ∀ s ∈ Icc 0 T,
      ‖f x s - f y s‖ ≤ L * ‖x - y‖)
    (hu : IsVolterraSolution α T f u0 u) (hv : IsVolterraSolution α T f u0 v) :
    ∀ t ∈ Icc 0 T, u t = v t := by
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  obtain ⟨Cv, hCv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.1
  obtain ⟨L, hL0, hL⟩ := hlip (max Cu Cv)
  have key := volterra_defect_error hα0 hα1 hL0 le_rfl
    (D := Metric.closedBall 0 (max Cu Cv)) (Ghat := fun s => f (v s) s) hu hv.1
    (fun t ht => (intervalIntegrable_kernel hα0 t 0 t).smul_continuousOn
      (hv.2.1.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)))
    hv.2.2
    (fun x hx y hy s hs => hL x y (mem_closedBall_zero_iff.mp hx)
      (mem_closedBall_zero_iff.mp hy) s hs)
    (fun t ht => mem_closedBall_zero_iff.mpr ((hCu t ht).trans (le_max_left _ _)))
    (fun t ht => mem_closedBall_zero_iff.mpr ((hCv t ht).trans (le_max_right _ _)))
    (fun s _ => by simp)
  intro t ht
  have := key t ht
  rw [mul_zero] at this
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp this)).symm

/-- A quadratic `x ↦ Bx + Cx²` is Lipschitz on the ball of radius `R`, with constant
`‖B‖ + 2‖C‖R`, by the identity `Bx + Cx² - (By + Cy²) = (B + C(x + y))(x - y)`. -/
lemma norm_quadratic_sub_le {B C x y : ℂ} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(B * x + C * x ^ 2) - (B * y + C * y ^ 2)‖ ≤ (‖B‖ + 2 * ‖C‖ * R) * ‖x - y‖ := by
  have h : (B * x + C * x ^ 2) - (B * y + C * y ^ 2) = (B + C * (x + y)) * (x - y) := by ring
  rw [h, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc ‖B + C * (x + y)‖ ≤ ‖B‖ + ‖C‖ * (‖x‖ + ‖y‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        gcongr
        exact norm_add_le _ _
    _ ≤ ‖B‖ + 2 * ‖C‖ * R := by nlinarith [norm_nonneg C]

/-! ### Catalan majorants -/

/-- `C_n ≤ C_{n+1}`: the term `j = n` of `C_{n+1} = ∑_{j=0}^n C_j C_{n-j}` is `C_n C_0`. -/
lemma catalan_le_succ (n : ℕ) : catalan n ≤ catalan (n + 1) := by
  rw [catalan_succ]
  have h : catalan n = catalan ((Fin.last n : Fin (n + 1)) : ℕ) *
      catalan (n - ((Fin.last n : Fin (n + 1)) : ℕ)) := by
    simp [catalan_zero]
  rw [h]
  exact Finset.single_le_sum (f := fun i : Fin (n + 1) => catalan i * catalan (n - i))
    (fun i _ => Nat.zero_le _) (Finset.mem_univ _)

/-- The Catalan numbers are nondecreasing. -/
lemma catalan_mono : Monotone catalan := monotone_nat_of_le_succ catalan_le_succ

/-- `C_n ≥ C_0 = 1`. -/
lemma one_le_catalan (n : ℕ) : 1 ≤ catalan n :=
  catalan_zero ▸ catalan_mono (Nat.zero_le n)

/-- `C_n ≤ 4^n`, since `(n + 1) C_n` is the central binomial coefficient `binom(2n, n) ≤ 2^{2n}`. -/
lemma catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n := by
  have h2 : n.centralBinom ≤ 4 ^ n := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    calc (2 * n).choose n ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow _ _
      _ = 4 ^ n := by rw [pow_mul]; norm_num
  calc catalan n ≤ (n + 1) * catalan n := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    _ = n.centralBinom := succ_mul_catalan_eq_centralBinom n
    _ ≤ 4 ^ n := h2

/-- The Catalan recursion `C_{n+1} = ∑_{j=0}^n C_j C_{n-j}` in `ℝ`. -/
lemma catalan_succ_real (n : ℕ) :
    (catalan (n + 1) : ℝ) = ∑ j ∈ range (n + 1), (catalan j : ℝ) * catalan (n - j) := by
  rw [catalan_succ, ← Fin.sum_univ_eq_sum_range (fun j => (catalan j : ℝ) * catalan (n - j))]
  push_cast
  rfl

/-- If `‖c_j‖ ≤ σ^j C_j` for `j ≤ n`, then `‖(c ⋆ c)_n‖ ≤ σ^n C_{n+1}`. -/
lemma norm_cauchyCoeff_le {c : ℕ → ℂ} {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ}
    (hc : ∀ j ≤ n, ‖c j‖ ≤ σ ^ j * catalan j) : ‖cauchyCoeff c c n‖ ≤ σ ^ n * catalan (n + 1) := by
  rw [catalan_succ_real, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [norm_mul]
  calc ‖c j‖ * ‖c (n - j)‖ ≤ (σ ^ j * catalan j) * (σ ^ (n - j) * catalan (n - j)) :=
        mul_le_mul (hc j hjn) (hc (n - j) (Nat.sub_le n j)) (norm_nonneg _) (by positivity)
    _ = σ ^ n * ((catalan j : ℝ) * catalan (n - j)) := by
        rw [show σ ^ n = σ ^ j * σ ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hjn]]
        ring

/-- Strong induction for the Catalan majorant: if `cₘ = 0` for `m < p` and each step of the
recursion preserves `‖c_j‖ ≤ σ^j C_j`, then the bound holds for every index. -/
lemma norm_le_catalan_of_step {c : ℕ → ℂ} {p : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hlow : ∀ m < p, c m = 0)
    (hstep : ∀ n : ℕ, (∀ j < n + p, ‖c j‖ ≤ σ ^ j * catalan j) →
      ‖c (n + p)‖ ≤ σ ^ (n + p) * catalan (n + p)) :
    ∀ m, ‖c m‖ ≤ σ ^ m * catalan m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  by_cases hm : m < p
  · rw [hlow m hm, norm_zero]
    positivity
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + p := ⟨m - p, (Nat.sub_add_cancel (not_lt.mp hm)).symm⟩
    exact hstep n ih

/-! ### Algebra of absolutely convergent coefficient sequences -/

/-- Absolute convergence at radius `R` is preserved by sums of coefficient sequences. -/
lemma summable_norm_add_mul_pow {φ ψ : ℕ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hφ : Summable fun n => ‖φ n‖ * R ^ n) (hψ : Summable fun n => ‖ψ n‖ * R ^ n) :
    Summable fun n => ‖φ n + ψ n‖ * R ^ n :=
  (hφ.add hψ).of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hR _))
    fun n => by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hR _)

/-- Absolute convergence at radius `R` is preserved by differences of coefficient sequences. -/
lemma summable_norm_sub_mul_pow {φ ψ : ℕ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hφ : Summable fun n => ‖φ n‖ * R ^ n) (hψ : Summable fun n => ‖ψ n‖ * R ^ n) :
    Summable fun n => ‖φ n - ψ n‖ * R ^ n :=
  (hφ.add hψ).of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hR _))
    fun n => by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg hR _)

/-- Absolute convergence at radius `R` is preserved by constant multiples. -/
lemma summable_norm_const_mul_mul_pow (a : ℂ) {φ : ℕ → ℂ} {R : ℝ}
    (hφ : Summable fun n => ‖φ n‖ * R ^ n) : Summable fun n => ‖a * φ n‖ * R ^ n :=
  (hφ.mul_left ‖a‖).congr fun n => by rw [norm_mul, mul_assoc]

/-- A coefficient sequence with a single nonzero term converges absolutely at every radius. -/
lemma summable_norm_ite_eq_mul_pow (k : ℕ) (a : ℂ) (R : ℝ) :
    Summable fun n => ‖(if n = k then a else 0)‖ * R ^ n :=
  summable_of_ne_finset_zero (s := {k}) fun n hn => by
    rw [Finset.mem_singleton] at hn
    simp [hn]

/-- Shifting the coefficients by `p` (multiplication by `x^p`) preserves absolute
convergence at radius `R`. -/
lemma summable_norm_shift_mul_pow {c : ℕ → ℂ} {R : ℝ} (p : ℕ)
    (hc : Summable fun n => ‖c n‖ * R ^ n) :
    Summable fun n => ‖(if p ≤ n then c (n - p) else 0)‖ * R ^ n := by
  rw [← summable_nat_add_iff p]
  refine (hc.mul_left (R ^ p)).congr fun n => ?_
  simp only [le_add_iff_nonneg_left, zero_le, ite_true, Nat.add_sub_cancel, pow_add]
  ring

/-- The series `∑ [n = k] a xⁿ` sums to `a xᵏ`. -/
lemma hasSum_ite_eq_mul_pow (k : ℕ) (a x : ℂ) :
    HasSum (fun n => (if n = k then a else 0) * x ^ n) (a * x ^ k) := by
  convert hasSum_ite_eq k (a * x ^ k) using 1
  funext n
  split_ifs with h
  · rw [h]
  · rw [zero_mul]

/-- Multiplying a series by `x^p` shifts its coefficients by `p`. -/
lemma hasSum_shift_mul_pow {c : ℕ → ℂ} {x S : ℂ} (p : ℕ)
    (hS : HasSum (fun n => c n * x ^ n) S) :
    HasSum (fun n => (if p ≤ n then c (n - p) else 0) * x ^ n) (x ^ p * S) := by
  have h := hS.mul_left (x ^ p)
  have h' : HasSum (fun n => (if p ≤ n + p then c (n + p - p) else 0) * x ^ (n + p))
      (x ^ p * S) := by
    convert h using 1
    funext n
    simp only [le_add_iff_nonneg_left, zero_le, ite_true, Nat.add_sub_cancel, pow_add]
    ring
  have := (hasSum_nat_add_iff
    (f := fun n => (if p ≤ n then c (n - p) else 0) * x ^ n) p).mp h'
  rwa [Finset.sum_eq_zero (fun i hi => by
    simp [not_le.mpr (Finset.mem_range.mp hi)]), add_zero] at this

/-- If `cₘ = 0` for `m < p`, then `|∑ cₙ t^{nβ}| ≤ (∑ |cₙ| T^{nβ}) (t^β/T^β)^p` for
`0 ≤ t ≤ T`, since `t^{nβ} ≤ t^{pβ} T^{(n-p)β}` for `n ≥ p`. -/
lemma norm_fracSeries_le_of_coeff_eq_zero {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) {c : ℕ → ℂ}
    {p : ℕ} (hlow : ∀ m < p, c m = 0) (hc : Summable fun n => ‖c n‖ * (T ^ β) ^ n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    ‖fracSeries β c t‖ ≤ (∑' n, ‖c n‖ * (T ^ β) ^ n) / (T ^ β) ^ p * (t ^ β) ^ p := by
  have hR : 0 < T ^ β := rpow_pos_of_pos hT β
  have hx : 0 ≤ t ^ β := rpow_nonneg ht.1 β
  have hxR : t ^ β ≤ T ^ β := rpow_le_rpow ht.1 ht.2 hβ.le
  have hg : HasSum (fun n => (t ^ β) ^ p / (T ^ β) ^ p * (‖c n‖ * (T ^ β) ^ n))
      ((t ^ β) ^ p / (T ^ β) ^ p * ∑' n, ‖c n‖ * (T ^ β) ^ n) := hc.hasSum.mul_left _
  refine ((hasSum_fracSeries hβ.le hc ht).norm_le_of_bounded hg fun n => ?_).trans
    (le_of_eq (by ring))
  rw [norm_coeff_mul_pow c hx]
  by_cases hn : n < p
  · rw [hlow n hn, norm_zero, zero_mul]
    positivity
  · obtain ⟨k, rfl⟩ : ∃ k, n = p + k := ⟨n - p, (Nat.add_sub_cancel' (not_lt.mp hn)).symm⟩
    have hRk : (t ^ β) ^ p / (T ^ β) ^ p * (T ^ β) ^ (p + k) = (t ^ β) ^ p * (T ^ β) ^ k := by
      rw [pow_add]
      field_simp
    have hpow : (t ^ β) ^ (p + k) ≤ (t ^ β) ^ p / (T ^ β) ^ p * (T ^ β) ^ (p + k) := by
      rw [hRk, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxR k) (pow_nonneg hx p)
    calc ‖c (p + k)‖ * (t ^ β) ^ (p + k)
        ≤ ‖c (p + k)‖ * ((t ^ β) ^ p / (T ^ β) ^ p * (T ^ β) ^ (p + k)) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = (t ^ β) ^ p / (T ^ β) ^ p * (‖c (p + k)‖ * (T ^ β) ^ (p + k)) := by ring

/-! ### Appendix C: the European Riccati series -/

/-- The recursion of Appendix C for the coefficients of `u(t) = ∑_{k ≥ 1} d_k t^{kα}`, with
the convention `d₀ = 0`: `d₁ = a/Γ(1+α)` and, for each `k ≥ 1`,
`d_{k+1} = Γ(1+kα)/Γ(1+(k+1)α) (b d_k + c ∑_{j=1}^{k-1} d_j d_{k-j})`. -/
def IsEuropeanCoeff (α : ℝ) (a b c : ℂ) (d : ℕ → ℂ) : Prop :=
  d 0 = 0 ∧ d 1 = a / (Gamma (1 + α) : ℂ) ∧
    ∀ k : ℕ, 1 ≤ k → d (k + 1) = ((Gamma (1 + k * α) / Gamma (1 + (k + 1) * α) : ℝ) : ℂ) *
      (b * d k + c * ∑ j ∈ Ico 1 k, d j * d (k - j))

/-- The coefficients `φₙ` of `f(u) = a + b u + c u² = ∑ φₙ zⁿ` when `u = ∑ dₙ zⁿ`:
`φₙ = a [n = 0] + b dₙ + c ∑_{j=0}^n d_j d_{n-j}`. -/
noncomputable def europeanForcingCoeff (a b c : ℂ) (d : ℕ → ℂ) (n : ℕ) : ℂ :=
  (if n = 0 then a else 0) + b * d n + c * cauchyCoeff d d n

/-- With `d₀ = 0`, the Cauchy product `∑_{j=0}^k d_j d_{k-j}` is the sum over `1 ≤ j ≤ k - 1`. -/
lemma cauchyCoeff_eq_sum_Ico {d : ℕ → ℂ} (hd0 : d 0 = 0) {k : ℕ} (hk : 1 ≤ k) :
    cauchyCoeff d d k = ∑ j ∈ Ico 1 k, d j * d (k - j) := by
  rw [cauchyCoeff, Finset.sum_range_succ, Nat.sub_self, hd0, mul_zero, add_zero,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k), hd0, zero_mul,
    zero_add]

/-- The recursion of Appendix C in the form `d_{n+1} = Γ(1+nα)/Γ(1+nα+α) φₙ` for each `n ≥ 0`. -/
lemma isEuropeanCoeff_iff {α : ℝ} {a b c : ℂ} {d : ℕ → ℂ} :
    IsEuropeanCoeff α a b c d ↔ d 0 = 0 ∧ ∀ n : ℕ, d (n + 1) =
      ((Gamma (α * n + 1) / Gamma (α + α * n + 1) : ℝ) : ℂ) * europeanForcingCoeff a b c d n := by
  have hG : ∀ k : ℕ, Gamma (1 + k * α) / Gamma (1 + (k + 1) * α) =
      Gamma (α * k + 1) / Gamma (α + α * k + 1) := fun k => by ring_nf
  have h00 : ∀ d : ℕ → ℂ, d 0 = 0 → europeanForcingCoeff a b c d 0 = a := fun d h0 => by
    simp [europeanForcingCoeff, cauchyCoeff, h0]
  have hΓ1 : ((Gamma (α * ((0 : ℕ) : ℝ) + 1) / Gamma (α + α * ((0 : ℕ) : ℝ) + 1) : ℝ) : ℂ) =
      1 / (Gamma (1 + α) : ℂ) := by
    simp [add_comm]
  constructor
  · rintro ⟨h0, h1, hrec⟩
    refine ⟨h0, fun n => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [h00 d h0, hΓ1, h1]
      ring
    · rw [hrec n hn, europeanForcingCoeff, ite_eq_right hn.ne', zero_add,
        cauchyCoeff_eq_sum_Ico h0 hn, hG]
  · rintro ⟨h0, hrec⟩
    refine ⟨h0, ?_, fun k hk => ?_⟩
    · rw [hrec 0, h00 d h0, hΓ1]
      ring
    · rw [hrec k, europeanForcingCoeff, ite_eq_right (by omega), zero_add,
        cauchyCoeff_eq_sum_Ico h0 hk, hG]

/-- On `[0, T]`, `f(u(s)) = a + b u(s) + c u(s)²` is the power series in `s^α` with
coefficients `φₙ = europeanForcingCoeff a b c d n`, by the Cauchy product for `u²`. -/
lemma european_forcing_expansion {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (a b c : ℂ)
    {d : ℕ → ℂ} (hd : Summable fun n => ‖d n‖ * (T ^ α) ^ n) :
    (Summable fun n => ‖europeanForcingCoeff a b c d n‖ * (T ^ α) ^ n) ∧
      ∀ s ∈ Icc 0 T, a + b * fracSeries α d s + c * fracSeries α d s ^ 2 =
        fracSeries α (europeanForcingCoeff a b c d) s := by
  have hR : 0 ≤ T ^ α := rpow_nonneg hT α
  refine ⟨?_, fun s hs => ?_⟩
  · unfold europeanForcingCoeff
    exact summable_norm_add_mul_pow hR
      (summable_norm_add_mul_pow hR (summable_norm_ite_eq_mul_pow 0 a _)
        (summable_norm_const_mul_mul_pow b hd))
      (summable_norm_const_mul_mul_pow c (summable_cauchyCoeff hR hd hd))
  · have hx : 0 ≤ s ^ α := rpow_nonneg hs.1 α
    have hdx := summable_norm_mul_pow_of_le hx (rpow_le_rpow hs.1 hs.2 hα.le) hd
    have h1 := hasSum_ite_eq_mul_pow 0 a ((s ^ α : ℝ) : ℂ)
    rw [pow_zero, mul_one] at h1
    have h2 := hasSum_coeff_mul_pow hx hdx
    have h3 := hasSum_coeff_mul_pow hx (summable_cauchyCoeff hx hdx hdx)
    rw [← tsum_mul_tsum_eq_cauchyCoeff hx hdx hdx] at h3
    have h := (h1.add (h2.mul_left b)).add (h3.mul_left c)
    have hfun : (fun n => europeanForcingCoeff a b c d n * ((s ^ α : ℝ) : ℂ) ^ n) =
        fun n => (if n = 0 then a else 0) * ((s ^ α : ℝ) : ℂ) ^ n +
          b * (d n * ((s ^ α : ℝ) : ℂ) ^ n) + c * (cauchyCoeff d d n * ((s ^ α : ℝ) : ℂ) ^ n) := by
      funext n
      simp only [europeanForcingCoeff]
      ring
    unfold fracSeries
    rw [hfun, h.tsum_eq, sq]

/-- **Appendix C, the European Riccati series.** Let `f(u) = a + bu + cu²` with complex
`a, b, c`, and let `d` satisfy the recursion of Appendix C. If `∑ |d_k| T^{kα} < ∞`, then
`u(t) = ∑_{k ≥ 1} d_k t^{kα}` solves the Volterra equation (1.2) with `u₀ = 0` on `[0, T]`. -/
theorem european_series_isVolterraSolution {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) {a b c : ℂ}
    {d : ℕ → ℂ} (hd : IsEuropeanCoeff α a b c d)
    (hsum : Summable fun k => ‖d k‖ * (T ^ α) ^ k) :
    IsVolterraSolution α T (fun u _ => a + b * u + c * u ^ 2) 0 (fracSeries α d) := by
  obtain ⟨hφ, hf⟩ := european_forcing_expansion hα hT a b c hsum
  obtain ⟨h0, hrec⟩ := isEuropeanCoeff_iff.mp hd
  refine isVolterraSolution_fracSeries hα (p := 1) one_pos (by simp) hsum hφ hf ?_ ?_
  · intro m hm
    obtain rfl : m = 0 := by omega
    exact h0
  · exact hrec

/-- **Converse for Appendix C.** If `T > 0`, `∑ |d_k| T^{kα} < ∞` and
`u(t) = ∑_{k ≥ 0} d_k t^{kα}` solves the Volterra equation with `u₀ = 0` and
`f(u) = a + bu + cu²` on `[0, T]`, then `d₀ = 0` and `d` satisfies the recursion of
Appendix C. -/
theorem isEuropeanCoeff_of_isVolterraSolution {α T : ℝ} (hα : 0 < α) (hT : 0 < T) {a b c : ℂ}
    {d : ℕ → ℂ} (hsum : Summable fun k => ‖d k‖ * (T ^ α) ^ k)
    (hu : IsVolterraSolution α T (fun u _ => a + b * u + c * u ^ 2) 0 (fracSeries α d)) :
    IsEuropeanCoeff α a b c d := by
  obtain ⟨hφ, hf⟩ := european_forcing_expansion hα hT.le a b c hsum
  obtain ⟨hlow, hrec⟩ :=
    coeff_of_isVolterraSolution_fracSeries hα (p := 1) one_pos (by simp) hT hsum hφ hf hu
  exact isEuropeanCoeff_iff.mpr ⟨hlow 0 one_pos, hrec⟩

/-- **The Riccati solution is the series.** For `0 < α < 1`, every continuous solution of the
Volterra equation with `u₀ = 0` and `f(u) = a + bu + cu²` on `[0, T]` equals the series
`∑ d_k t^{kα}` whenever `∑ |d_k| T^{kα} < ∞`. -/
theorem european_solution_eq_series {α T : ℝ} (hα : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    {a b c : ℂ} {d : ℕ → ℂ} (hd : IsEuropeanCoeff α a b c d)
    (hsum : Summable fun k => ‖d k‖ * (T ^ α) ^ k) {u : ℝ → ℂ}
    (hu : IsVolterraSolution α T (fun u _ => a + b * u + c * u ^ 2) 0 u) :
    ∀ t ∈ Icc 0 T, u t = fracSeries α d t := by
  refine eq_of_isVolterraSolution hα hα1 (fun R => ?_) hu
    (european_series_isVolterraSolution hα hT hd hsum)
  refine ⟨‖b‖ + 2 * ‖c‖ * |R|, by positivity, fun x y hx hy s _ => ?_⟩
  rw [show (a + b * x + c * x ^ 2) - (a + b * y + c * y ^ 2) =
    (b * x + c * x ^ 2) - (b * y + c * y ^ 2) by ring]
  exact norm_quadratic_sub_le (hx.trans (le_abs_self R)) (hy.trans (le_abs_self R))

/-- **Growth of the European coefficients.** With `σ = (|a| + |b| + |c|)/Γ(1+α)`, the
coefficients satisfy `|d_k| ≤ σ^k C_k`, where `C_k` is the `k`-th Catalan number: the bound
`Γ(1+kα)/Γ(1+(k+1)α) ≤ 1/Γ(1+α)` and the Catalan recursion `C_{k+1} = ∑ C_j C_{k-j}`
carry the bound through the recursion. -/
theorem european_coeff_le_catalan {α : ℝ} (hα : 0 < α) {a b c : ℂ} {d : ℕ → ℂ}
    (hd : IsEuropeanCoeff α a b c d) (k : ℕ) :
    ‖d k‖ ≤ ((‖a‖ + ‖b‖ + ‖c‖) / Gamma (1 + α)) ^ k * catalan k := by
  obtain ⟨h0, hrec⟩ := isEuropeanCoeff_iff.mp hd
  set σ := (‖a‖ + ‖b‖ + ‖c‖) / Gamma (1 + α) with hσ
  have hΓ : 0 < Gamma (1 + α) := Gamma_pos_of_pos (by linarith)
  have hσ0 : 0 ≤ σ := by positivity
  refine norm_le_catalan_of_step hσ0 (p := 1)
    (fun m hm => by obtain rfl : m = 0 := (by omega); exact h0) (fun n ih => ?_) k
  have hn0 : 0 ≤ α * n := mul_nonneg hα.le (Nat.cast_nonneg n)
  rw [hrec n, norm_mul, Complex.norm_of_nonneg (gamma_ratio_nonneg hα hn0)]
  have hG := gamma_ratio_le hα hn0
  have hCn : (catalan n : ℝ) ≤ catalan (n + 1) := by exact_mod_cast catalan_le_succ n
  have hdn : ‖d n‖ ≤ σ ^ n * catalan (n + 1) :=
    (ih n (by omega)).trans (mul_le_mul_of_nonneg_left hCn (pow_nonneg hσ0 n))
  have hconv : ‖cauchyCoeff d d n‖ ≤ σ ^ n * catalan (n + 1) :=
    norm_cauchyCoeff_le hσ0 fun j hj => ih j (by omega)
  have hA : ‖(if n = 0 then a else 0)‖ ≤ ‖a‖ * (σ ^ n * catalan (n + 1)) := by
    split_ifs with h
    · subst h
      simp [catalan_one]
    · rw [norm_zero]
      positivity
  have hφ : ‖europeanForcingCoeff a b c d n‖ ≤
      (‖a‖ + ‖b‖ + ‖c‖) * (σ ^ n * catalan (n + 1)) := by
    unfold europeanForcingCoeff
    calc ‖(if n = 0 then a else 0) + b * d n + c * cauchyCoeff d d n‖
        ≤ ‖(if n = 0 then a else 0)‖ + ‖b‖ * ‖d n‖ + ‖c‖ * ‖cauchyCoeff d d n‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul c]
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ ‖a‖ * (σ ^ n * catalan (n + 1)) + ‖b‖ * (σ ^ n * catalan (n + 1)) +
          ‖c‖ * (σ ^ n * catalan (n + 1)) := by gcongr
      _ = (‖a‖ + ‖b‖ + ‖c‖) * (σ ^ n * catalan (n + 1)) := by ring
  calc Gamma (α * n + 1) / Gamma (α + α * n + 1) * ‖europeanForcingCoeff a b c d n‖
      ≤ 1 / Gamma (α + 1) * ((‖a‖ + ‖b‖ + ‖c‖) * (σ ^ n * catalan (n + 1))) :=
        mul_le_mul hG hφ (norm_nonneg _) (by positivity)
    _ = σ ^ (n + 1) * catalan (n + 1) := by
        rw [hσ, add_comm α 1, pow_succ]
        field_simp

/-- **Geometric growth of the European coefficients.** `|d_k| ≤ (4σ)^k` with
`σ = (|a| + |b| + |c|)/Γ(1+α)`, since `C_k ≤ 4^k`. -/
theorem european_coeff_bound {α : ℝ} (hα : 0 < α) {a b c : ℂ} {d : ℕ → ℂ}
    (hd : IsEuropeanCoeff α a b c d) (k : ℕ) :
    ‖d k‖ ≤ (4 * ((‖a‖ + ‖b‖ + ‖c‖) / Gamma (1 + α))) ^ k := by
  have hσ0 : 0 ≤ (‖a‖ + ‖b‖ + ‖c‖) / Gamma (1 + α) :=
    div_nonneg (by positivity) (Gamma_pos_of_pos (by linarith)).le
  calc ‖d k‖ ≤ ((‖a‖ + ‖b‖ + ‖c‖) / Gamma (1 + α)) ^ k * catalan k :=
        european_coeff_le_catalan hα hd k
    _ ≤ ((‖a‖ + ‖b‖ + ‖c‖) / Gamma (1 + α)) ^ k * 4 ^ k := by
        gcongr
        exact_mod_cast catalan_le_four_pow k
    _ = (4 * ((‖a‖ + ‖b‖ + ‖c‖) / Gamma (1 + α))) ^ k := by rw [mul_pow, mul_comm]

/-- **Local convergence of the European series.** There is `T₀ > 0` such that for each
`0 ≤ T ≤ T₀` the series `∑ |d_k| T^{kα}` converges and `u(t) = ∑ d_k t^{kα}` solves the
Volterra equation on `[0, T]`. One can take `T₀^α = 1/(8σ + 1)`. -/
theorem european_series_local {α : ℝ} (hα : 0 < α) {a b c : ℂ} {d : ℕ → ℂ}
    (hd : IsEuropeanCoeff α a b c d) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ∈ Set.Icc 0 T₀, (Summable fun k => ‖d k‖ * (T ^ α) ^ k) ∧
      IsVolterraSolution α T (fun u _ => a + b * u + c * u ^ 2) 0 (fracSeries α d) := by
  set σ := (‖a‖ + ‖b‖ + ‖c‖) / Gamma (1 + α) with hσ
  have hσ0 : 0 ≤ σ := div_nonneg (by positivity) (Gamma_pos_of_pos (by linarith)).le
  refine ⟨(8 * σ + 1)⁻¹ ^ α⁻¹, rpow_pos_of_pos (by positivity) _, fun T hT => ?_⟩
  have hTα0 : 0 ≤ T ^ α := rpow_nonneg hT.1 α
  have hTα : T ^ α ≤ (8 * σ + 1)⁻¹ :=
    calc T ^ α ≤ ((8 * σ + 1)⁻¹ ^ α⁻¹) ^ α := rpow_le_rpow hT.1 hT.2 hα.le
      _ = (8 * σ + 1)⁻¹ := rpow_inv_rpow (by positivity) hα.ne'
  have hq : 4 * σ * T ^ α ≤ 1 / 2 :=
    calc 4 * σ * T ^ α ≤ 4 * σ * (8 * σ + 1)⁻¹ := by gcongr
      _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
  have hsum : Summable fun k => ‖d k‖ * (T ^ α) ^ k := by
    refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).of_nonneg_of_le (fun k => by positivity) fun k => ?_
    calc ‖d k‖ * (T ^ α) ^ k ≤ (4 * σ) ^ k * (T ^ α) ^ k :=
          mul_le_mul_of_nonneg_right (european_coeff_bound hα hd k) (pow_nonneg hTα0 k)
      _ = (4 * σ * T ^ α) ^ k := (mul_pow _ _ _).symm
      _ ≤ (1 / 2) ^ k := pow_le_pow_left₀ (by positivity) hq k
  exact ⟨hsum, european_series_isVolterraSolution hα hT.1 hd hsum⟩

/-- The coefficients of Appendix C, defined by the recursion `d₀ = 0`,
`d_{n+1} = Γ(1+nα)/Γ(1+nα+α) (a [n = 0] + b dₙ + c ∑_{j=0}^n d_j d_{n-j})`. -/
noncomputable def europeanCoeff (α : ℝ) (a b c : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => ((Gamma (α * n + 1) / Gamma (α + α * n + 1) : ℝ) : ℂ) *
      ((if n = 0 then a else 0) + b * europeanCoeff α a b c n +
        c * ∑ j : Fin (n + 1), europeanCoeff α a b c j * europeanCoeff α a b c (n - j))

/-- `europeanCoeff` satisfies the recursion of Appendix C. -/
theorem isEuropeanCoeff_europeanCoeff (α : ℝ) (a b c : ℂ) :
    IsEuropeanCoeff α a b c (europeanCoeff α a b c) := by
  refine isEuropeanCoeff_iff.mpr ⟨by rw [europeanCoeff], fun n => ?_⟩
  rw [europeanCoeff, europeanForcingCoeff, cauchyCoeff,
    Fin.sum_univ_eq_sum_range (fun j => europeanCoeff α a b c j * europeanCoeff α a b c (n - j))]

/-- **(C.1), one-sided damping on the unit disk.** Let `f(u) = a + bu + cu²` with real
`c ≥ 0`. For `|x|, |y| ≤ 1`, the identity `f(x) - f(y) = (b + c(x + y))(x - y)` gives
`Re(conj(x - y)(f(x) - f(y))) ≤ -μ|x - y|²` with `μ = -Re b - 2c`. -/
theorem european_one_sided_damping {a b : ℂ} {c : ℝ} (hc : 0 ≤ c) {x y : ℂ} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) :
    (starRingEnd ℂ (x - y) * ((a + b * x + c * x ^ 2) - (a + b * y + c * y ^ 2))).re ≤
      -(-b.re - 2 * c) * ‖x - y‖ ^ 2 := by
  have h : starRingEnd ℂ (x - y) * ((a + b * x + c * x ^ 2) - (a + b * y + c * y ^ 2)) =
      (b + c * (x + y)) * ((Complex.normSq (x - y) : ℝ) : ℂ) := by
    rw [← Complex.mul_conj]
    ring
  rw [h, Complex.re_mul_ofReal, Complex.normSq_eq_norm_sq]
  have hre : (b + c * (x + y)).re ≤ b.re + 2 * c := by
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.add_re]
    have := (Complex.re_le_norm x).trans hx
    have := (Complex.re_le_norm y).trans hy
    nlinarith
  nlinarith [sq_nonneg ‖x - y‖]

/-- **Drift on the unit circle (Appendix C).** Let `f(u) = a + bu + cu²` with real `c ≥ 0`.
For `|η| = 1`, `η̄ f(η) = η̄a + b + cη`, so `Re(η̄ f(η)) ≤ |a| + Re b + c`. -/
theorem european_boundary_drift {a b : ℂ} {c : ℝ} (hc : 0 ≤ c) {η : ℂ} (hη : ‖η‖ = 1) :
    (starRingEnd ℂ η * (a + b * η + c * η ^ 2)).re ≤ ‖a‖ + b.re + c := by
  have hη2 : starRingEnd ℂ η * η = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη]
    simp
  have h : starRingEnd ℂ η * (a + b * η + c * η ^ 2) = starRingEnd ℂ η * a + b + c * η := by
    linear_combination (b + c * η) * hη2
  rw [h, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul]
  have h1 : (starRingEnd ℂ η * a).re ≤ ‖a‖ :=
    (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj, hη, one_mul])
  have h2 : η.re ≤ 1 := (Complex.re_le_norm η).trans hη.le
  nlinarith

/-- **The constants of Appendix C for the benchmark.** For `ξ = 1` and the parameters
`κ = 1.15`, `ν = 0.39` of Section 11, (1.4) has `a = -(ξ² + iξ)/2`, `b = iρνξ - κ` and
`c = ν²/2`. Then `μ = -Re b - 2c = 0.9979` in (C.1), and the drift bound `|a| + Re b + c`
of `european_boundary_drift` is negative. The correlation `ρ` (`-0.64` in Section 11)
enters only `Im b`, so the statement holds for every real `ρ`. -/
theorem european_benchmark_constants {ξ κ ν : ℝ} (ρ : ℝ) (hξ : ξ = 1) (hκ : κ = 1.15)
    (hν : ν = 0.39) :
    -(Complex.I * ρ * ν * ξ - κ).re - 2 * (1 / 2 * ν ^ 2) = 0.9979 ∧
      ‖-(1 / 2) * ((ξ : ℂ) ^ 2 + Complex.I * ξ)‖ + (Complex.I * ρ * ν * ξ - κ).re +
        1 / 2 * ν ^ 2 < 0 := by
  have hb : (Complex.I * ρ * ν * ξ - κ).re = -κ := by
    simp [Complex.mul_re, Complex.sub_re]
  have ha : ‖-(1 / 2) * ((ξ : ℂ) ^ 2 + Complex.I * ξ)‖ ≤ 1 := by
    subst hξ
    rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_two]
    have : ‖((1 : ℝ) : ℂ) ^ 2 + Complex.I * ((1 : ℝ) : ℂ)‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      simp
      norm_num
    linarith
  rw [hb]
  subst hκ hν
  constructor
  · norm_num
  · linarith

/-! ### Appendix D: the geometric Asian series -/

/-- The geometric Asian Riccati forcing (11.3) with transform argument `z(t) = b t`, where
`b = ζ/T` in the paper: `F(u, t) = ½(z(t)² - z(t)) + (ρνz(t) - κ)u + ½ν²u²`. -/
noncomputable def asianForcing (b κ ρ ν : ℂ) (u : ℂ) (t : ℝ) : ℂ :=
  1 / 2 * ((b * t) ^ 2 - b * t) + (ρ * ν * (b * t) - κ) * u + 1 / 2 * ν ^ 2 * u ^ 2

/-- Recursion (D.1) for the coefficients of `u(t) = ∑_{n ≥ 0} cₙ xⁿ`, `x = t^{1/4}`:
`c_j = 0` for `j < 3` and, for each `n ≥ 0`, with `Rₙ = Γ(1+n/4)/Γ(1+(n+3)/4)`,
`c_{n+3} = Rₙ [-(b/2)[n = 4] + (b²/2)[n = 8] - κcₙ + ρνb c_{n-4} + (ν²/2) ∑_{j=0}^n c_j c_{n-j}]`,
where `c_{n-4} = 0` for `n < 4`. -/
def IsAsianCoeff (b κ ρ ν : ℂ) (c : ℕ → ℂ) : Prop :=
  (∀ j < 3, c j = 0) ∧ ∀ n : ℕ, c (n + 3) =
    ((Gamma (1 + n / 4) / Gamma (1 + (n + 3) / 4) : ℝ) : ℂ) *
      ((if n = 4 then -(b / 2) else 0) + (if n = 8 then b ^ 2 / 2 else 0) - κ * c n +
        ρ * ν * b * (if 4 ≤ n then c (n - 4) else 0) +
        ν ^ 2 / 2 * ∑ j ∈ range (n + 1), c j * c (n - j))

/-- The coefficients `φₙ` of `F(u(t), t) = ∑ φₙ xⁿ` when `u = ∑ cₙ xⁿ` and `x = t^{1/4}`; the
bracket of (D.1). -/
noncomputable def asianForcingCoeff (b κ ρ ν : ℂ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  (if n = 4 then -(b / 2) else 0) + (if n = 8 then b ^ 2 / 2 else 0) - κ * c n +
    ρ * ν * b * (if 4 ≤ n then c (n - 4) else 0) + ν ^ 2 / 2 * cauchyCoeff c c n

/-- `Rₙ = Γ(1+n/4)/Γ(1+(n+3)/4)` is the ratio `Γ(1+nβ)/Γ(1+nβ+α)` for `β = 1/4`, `α = 3/4`. -/
lemma asian_gamma_eq (n : ℕ) :
    Gamma (1 + n / 4) / Gamma (1 + (n + 3) / 4) =
      Gamma (1 / 4 * n + 1) / Gamma (3 / 4 + 1 / 4 * n + 1) := by
  rw [show (1 : ℝ) + n / 4 = 1 / 4 * n + 1 by ring,
    show (1 : ℝ) + (n + 3) / 4 = 3 / 4 + 1 / 4 * n + 1 by ring]

/-- Recursion (D.1) in the form `c_{n+3} = Γ(1+n/4)/Γ(1+n/4+3/4) φₙ` used by
`isVolterraSolution_fracSeries`. -/
lemma isAsianCoeff_iff {b κ ρ ν : ℂ} {c : ℕ → ℂ} :
    IsAsianCoeff b κ ρ ν c ↔ (∀ j < 3, c j = 0) ∧ ∀ n : ℕ, c (n + 3) =
      ((Gamma (1 / 4 * n + 1) / Gamma (3 / 4 + 1 / 4 * n + 1) : ℝ) : ℂ) *
        asianForcingCoeff b κ ρ ν c n := by
  simp only [IsAsianCoeff, asianForcingCoeff, cauchyCoeff, asian_gamma_eq]

/-- On `[0, T]`, `F(u(s), s)` is the power series in `x = s^{1/4}` with coefficients
`asianForcingCoeff`: `s = x⁴`, `s² = x⁸`, multiplication by `s` shifts the coefficients by
four, and `u²` is a Cauchy product. -/
lemma asian_forcing_expansion {T : ℝ} (hT : 0 ≤ T) (b κ ρ ν : ℂ) {c : ℕ → ℂ}
    (hc : Summable fun n => ‖c n‖ * (T ^ (1 / 4 : ℝ)) ^ n) :
    (Summable fun n => ‖asianForcingCoeff b κ ρ ν c n‖ * (T ^ (1 / 4 : ℝ)) ^ n) ∧
      ∀ s ∈ Set.Icc 0 T, asianForcing b κ ρ ν (fracSeries (1 / 4) c s) s =
        fracSeries (1 / 4) (asianForcingCoeff b κ ρ ν c) s := by
  have hR : 0 ≤ T ^ (1 / 4 : ℝ) := rpow_nonneg hT _
  refine ⟨?_, fun s hs => ?_⟩
  · unfold asianForcingCoeff
    exact summable_norm_add_mul_pow hR
      (summable_norm_add_mul_pow hR
        (summable_norm_sub_mul_pow hR
          (summable_norm_add_mul_pow hR (summable_norm_ite_eq_mul_pow 4 _ _)
            (summable_norm_ite_eq_mul_pow 8 _ _))
          (summable_norm_const_mul_mul_pow κ hc))
        (summable_norm_const_mul_mul_pow _ (summable_norm_shift_mul_pow 4 hc)))
      (summable_norm_const_mul_mul_pow _ (summable_cauchyCoeff hR hc hc))
  · unfold fracSeries
    set x : ℝ := s ^ (1 / 4 : ℝ) with hxdef
    have hx : 0 ≤ x := rpow_nonneg hs.1 _
    have hs4 : (s : ℂ) = (x : ℂ) ^ 4 := by
      rw [← Complex.ofReal_pow, hxdef, ← rpow_natCast, ← rpow_mul hs.1]
      norm_num
    have hcx := summable_norm_mul_pow_of_le hx (rpow_le_rpow hs.1 hs.2 (by norm_num)) hc
    have h2 := hasSum_coeff_mul_pow hx hcx
    set S := ∑' n, c n * (x : ℂ) ^ n with hS
    have h4 := hasSum_ite_eq_mul_pow 4 (-(b / 2)) (x : ℂ)
    have h8 := hasSum_ite_eq_mul_pow 8 (b ^ 2 / 2) (x : ℂ)
    have hsh := hasSum_shift_mul_pow 4 h2
    have hcv := hasSum_coeff_mul_pow hx (summable_cauchyCoeff hx hcx hcx)
    rw [← tsum_mul_tsum_eq_cauchyCoeff hx hcx hcx] at hcv
    have h := (((h4.add h8).sub (h2.mul_left κ)).add (hsh.mul_left (ρ * ν * b))).add
      (hcv.mul_left (ν ^ 2 / 2))
    have hfun : (fun n => asianForcingCoeff b κ ρ ν c n * (x : ℂ) ^ n) =
        fun n => (if n = 4 then -(b / 2) else 0) * (x : ℂ) ^ n +
          (if n = 8 then b ^ 2 / 2 else 0) * (x : ℂ) ^ n - κ * (c n * (x : ℂ) ^ n) +
          ρ * ν * b * ((if 4 ≤ n then c (n - 4) else 0) * (x : ℂ) ^ n) +
          ν ^ 2 / 2 * (cauchyCoeff c c n * (x : ℂ) ^ n) := by
      funext n
      simp only [asianForcingCoeff]
      ring
    rw [hfun, h.tsum_eq, asianForcing, hs4]
    ring

/-- **Appendix D, the geometric Asian series.** Let `c` satisfy recursion (D.1). If
`∑ |cₙ| T^{n/4} < ∞`, then `u(t) = ∑_{n ≥ 0} cₙ t^{n/4}` solves the Volterra form of
(11.3) with `α = 3/4`, `z(t) = bt` and `u₀ = 0` on `[0, T]`. -/
theorem asian_series_isVolterraSolution {T : ℝ} (hT : 0 ≤ T) {b κ ρ ν : ℂ} {c : ℕ → ℂ}
    (hc : IsAsianCoeff b κ ρ ν c) (hsum : Summable fun n => ‖c n‖ * (T ^ (1 / 4 : ℝ)) ^ n) :
    IsVolterraSolution (3 / 4) T (asianForcing b κ ρ ν) 0 (fracSeries (1 / 4) c) := by
  obtain ⟨hφ, hf⟩ := asian_forcing_expansion hT b κ ρ ν hsum
  obtain ⟨hlow, hrec⟩ := isAsianCoeff_iff.mp hc
  exact isVolterraSolution_fracSeries (by norm_num) (p := 3) (by norm_num) (by norm_num) hsum
    hφ hf hlow hrec

/-- **Converse for Appendix D.** If `T > 0`, `∑ |cₙ| T^{n/4} < ∞` and `u(t) = ∑ cₙ t^{n/4}`
solves the Volterra form of (11.3) on `[0, T]`, then `c` satisfies recursion (D.1),
including `c₀ = c₁ = c₂ = 0`. -/
theorem isAsianCoeff_of_isVolterraSolution {T : ℝ} (hT : 0 < T) {b κ ρ ν : ℂ} {c : ℕ → ℂ}
    (hsum : Summable fun n => ‖c n‖ * (T ^ (1 / 4 : ℝ)) ^ n)
    (hu : IsVolterraSolution (3 / 4) T (asianForcing b κ ρ ν) 0 (fracSeries (1 / 4) c)) :
    IsAsianCoeff b κ ρ ν c := by
  obtain ⟨hφ, hf⟩ := asian_forcing_expansion hT.le b κ ρ ν hsum
  exact isAsianCoeff_iff.mpr (coeff_of_isVolterraSolution_fracSeries (by norm_num) (p := 3)
    (by norm_num) (by norm_num) hT hsum hφ hf hu)

/-- **The Asian Riccati solution is the series.** Every continuous solution of the Volterra
form of (11.3) on `[0, T]` equals `∑ cₙ t^{n/4}` whenever `∑ |cₙ| T^{n/4} < ∞`. -/
theorem asian_solution_eq_series {T : ℝ} (hT : 0 ≤ T) {b κ ρ ν : ℂ} {c : ℕ → ℂ}
    (hc : IsAsianCoeff b κ ρ ν c) (hsum : Summable fun n => ‖c n‖ * (T ^ (1 / 4 : ℝ)) ^ n)
    {u : ℝ → ℂ} (hu : IsVolterraSolution (3 / 4) T (asianForcing b κ ρ ν) 0 u) :
    ∀ t ∈ Set.Icc 0 T, u t = fracSeries (1 / 4) c t := by
  refine eq_of_isVolterraSolution (by norm_num) (by norm_num) (fun R => ?_) hu
    (asian_series_isVolterraSolution hT hc hsum)
  refine ⟨‖ρ * ν * b‖ * T + ‖κ‖ + 2 * ‖1 / 2 * ν ^ 2‖ * |R|, by positivity,
    fun x y hx hy s hs => ?_⟩
  have h := norm_quadratic_sub_le (B := ρ * ν * (b * s) - κ) (C := 1 / 2 * ν ^ 2)
    (hx.trans (le_abs_self R)) (hy.trans (le_abs_self R))
  have hB : ‖ρ * ν * (b * (s : ℂ)) - κ‖ ≤ ‖ρ * ν * b‖ * T + ‖κ‖ :=
    calc ‖ρ * ν * (b * (s : ℂ)) - κ‖ ≤ ‖ρ * ν * (b * (s : ℂ))‖ + ‖κ‖ := norm_sub_le _ _
      _ = ‖ρ * ν * b‖ * s + ‖κ‖ := by
          rw [← mul_assoc, norm_mul, Complex.norm_of_nonneg hs.1]
      _ ≤ ‖ρ * ν * b‖ * T + ‖κ‖ := by gcongr; exact hs.2
  calc ‖asianForcing b κ ρ ν x s - asianForcing b κ ρ ν y s‖
      = ‖((ρ * ν * (b * s) - κ) * x + 1 / 2 * ν ^ 2 * x ^ 2) -
          ((ρ * ν * (b * s) - κ) * y + 1 / 2 * ν ^ 2 * y ^ 2)‖ := by
        congr 1
        unfold asianForcing
        ring
    _ ≤ (‖ρ * ν * (b * s) - κ‖ + 2 * ‖1 / 2 * ν ^ 2‖ * |R|) * ‖x - y‖ := h
    _ ≤ (‖ρ * ν * b‖ * T + ‖κ‖ + 2 * ‖1 / 2 * ν ^ 2‖ * |R|) * ‖x - y‖ := by gcongr

/-- **Leading term of the Asian series.** Recursion (D.1) gives `cₙ = 0` for `n < 7` and
`c₇ = -(b/2)/Γ(11/4)`, so `u(t) = -(b/2) t^{7/4}/Γ(11/4) + O(t²)`. -/
theorem asian_coeff_leading {b κ ρ ν : ℂ} {c : ℕ → ℂ} (hc : IsAsianCoeff b κ ρ ν c) :
    (∀ n < 7, c n = 0) ∧ c 7 = -(b / 2) / (Gamma (11 / 4) : ℂ) := by
  obtain ⟨hlow, hrec⟩ := hc
  have h0 := hlow 0 (by norm_num)
  have h1 := hlow 1 (by norm_num)
  have h2 := hlow 2 (by norm_num)
  have h3 : c 3 = 0 := by
    rw [show c 3 = c (0 + 3) from rfl, hrec 0]
    simp [h0]
  have h4 : c 4 = 0 := by
    rw [show c 4 = c (1 + 3) from rfl, hrec 1]
    simp [h0, h1, Finset.sum_range_succ]
  have h5 : c 5 = 0 := by
    rw [show c 5 = c (2 + 3) from rfl, hrec 2]
    simp [h0, h1, h2, Finset.sum_range_succ]
  have h6 : c 6 = 0 := by
    rw [show c 6 = c (3 + 3) from rfl, hrec 3]
    simp [h0, h1, h2, h3, Finset.sum_range_succ]
  refine ⟨fun n hn => ?_, ?_⟩
  · interval_cases n <;> assumption
  · rw [show c 7 = c (4 + 3) from rfl, hrec 4]
    simp [h0, h1, h2, h3, h4, Finset.sum_range_succ]
    norm_num
    ring

/-- **Order of the Asian solution at zero.** If `∑ |cₙ| T^{n/4} < ∞` with `T > 0`, then
`|u(t)| ≤ C t^{7/4}` on `[0, T]`, since the series starts at `x⁷ = t^{7/4}`
(`asian_coeff_leading`). -/
theorem asian_series_norm_le {T : ℝ} (hT : 0 < T) {b κ ρ ν : ℂ} {c : ℕ → ℂ}
    (hc : IsAsianCoeff b κ ρ ν c) (hsum : Summable fun n => ‖c n‖ * (T ^ (1 / 4 : ℝ)) ^ n) :
    ∃ C, ∀ t ∈ Set.Icc 0 T, ‖fracSeries (1 / 4) c t‖ ≤ C * t ^ (7 / 4 : ℝ) := by
  refine ⟨(∑' n, ‖c n‖ * (T ^ (1 / 4 : ℝ)) ^ n) / (T ^ (1 / 4 : ℝ)) ^ 7, fun t ht => ?_⟩
  have h := norm_fracSeries_le_of_coeff_eq_zero (by norm_num) hT (asian_coeff_leading hc).1
    hsum ht
  rwa [← rpow_mul_natCast ht.1, show (1 / 4 : ℝ) * ((7 : ℕ) : ℝ) = 7 / 4 by norm_num] at h

/-- **Order of the Asian forcing at zero.** Under the hypotheses of `asian_series_norm_le`,
`F(u(t), t) = -bt/2 + O(t^{7/4})` on `[0, T]`; with `b = ζ/T` this is `-ζt/(2T) + O(t^{7/4})`. -/
theorem asian_forcing_norm_le {T : ℝ} (hT : 0 < T) {b κ ρ ν : ℂ} {c : ℕ → ℂ}
    (hc : IsAsianCoeff b κ ρ ν c) (hsum : Summable fun n => ‖c n‖ * (T ^ (1 / 4 : ℝ)) ^ n) :
    ∃ C, ∀ t ∈ Set.Icc 0 T,
      ‖asianForcing b κ ρ ν (fracSeries (1 / 4) c t) t + b * t / 2‖ ≤ C * t ^ (7 / 4 : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := asian_series_norm_le hT hc hsum
  refine ⟨‖b‖ ^ 2 / 2 * T ^ (1 / 4 : ℝ) + (‖ρ * ν * b‖ * T + ‖κ‖) * |C₁| +
    ‖ν‖ ^ 2 / 2 * C₁ ^ 2 * T ^ (7 / 4 : ℝ), fun t ht => ?_⟩
  set u := fracSeries (1 / 4) c t with hudef
  have hu := hC₁ t ht
  have ht74 : 0 ≤ t ^ (7 / 4 : ℝ) := rpow_nonneg ht.1 _
  have ht2 : t ^ 2 = t ^ (1 / 4 : ℝ) * t ^ (7 / 4 : ℝ) := by
    rw [← rpow_add' ht.1 (by norm_num), show (1 / 4 : ℝ) + 7 / 4 = ((2 : ℕ) : ℝ) by norm_num,
      rpow_natCast]
  have h14 : t ^ (1 / 4 : ℝ) ≤ T ^ (1 / 4 : ℝ) := rpow_le_rpow ht.1 ht.2 (by norm_num)
  have h74 : t ^ (7 / 4 : ℝ) ≤ T ^ (7 / 4 : ℝ) := rpow_le_rpow ht.1 ht.2 (by norm_num)
  have hu' : ‖u‖ ≤ |C₁| * t ^ (7 / 4 : ℝ) :=
    hu.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) ht74)
  have hexp : asianForcing b κ ρ ν u t + b * t / 2 =
      b ^ 2 / 2 * ((t : ℂ) ^ 2) + (ρ * ν * (b * t) - κ) * u + ν ^ 2 / 2 * u ^ 2 := by
    unfold asianForcing
    ring
  have n1 : ‖b ^ 2 / 2 * (t : ℂ) ^ 2‖ ≤ ‖b‖ ^ 2 / 2 * T ^ (1 / 4 : ℝ) * t ^ (7 / 4 : ℝ) := by
    rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_two, Complex.norm_of_nonneg ht.1,
      ht2, mul_assoc]
    gcongr
  have n2 : ‖(ρ * ν * (b * t) - κ) * u‖ ≤
      (‖ρ * ν * b‖ * T + ‖κ‖) * |C₁| * t ^ (7 / 4 : ℝ) := by
    rw [norm_mul, show (‖ρ * ν * b‖ * T + ‖κ‖) * |C₁| * t ^ (7 / 4 : ℝ) =
      (‖ρ * ν * b‖ * T + ‖κ‖) * (|C₁| * t ^ (7 / 4 : ℝ)) by ring]
    apply mul_le_mul _ hu' (norm_nonneg _) (by positivity)
    calc ‖ρ * ν * (b * (t : ℂ)) - κ‖ ≤ ‖ρ * ν * (b * (t : ℂ))‖ + ‖κ‖ := norm_sub_le _ _
      _ = ‖ρ * ν * b‖ * t + ‖κ‖ := by
          rw [← mul_assoc, norm_mul, Complex.norm_of_nonneg ht.1]
      _ ≤ ‖ρ * ν * b‖ * T + ‖κ‖ := by gcongr; exact ht.2
  have n3 : ‖ν ^ 2 / 2 * u ^ 2‖ ≤ ‖ν‖ ^ 2 / 2 * C₁ ^ 2 * T ^ (7 / 4 : ℝ) * t ^ (7 / 4 : ℝ) := by
    rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_two]
    have hsq : ‖u‖ ^ 2 ≤ C₁ ^ 2 * T ^ (7 / 4 : ℝ) * t ^ (7 / 4 : ℝ) :=
      calc ‖u‖ ^ 2 ≤ (|C₁| * t ^ (7 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu' 2
        _ = C₁ ^ 2 * t ^ (7 / 4 : ℝ) * t ^ (7 / 4 : ℝ) := by rw [mul_pow, sq_abs]; ring
        _ ≤ C₁ ^ 2 * T ^ (7 / 4 : ℝ) * t ^ (7 / 4 : ℝ) := by gcongr
    calc ‖ν‖ ^ 2 / 2 * ‖u‖ ^ 2 ≤ ‖ν‖ ^ 2 / 2 * (C₁ ^ 2 * T ^ (7 / 4 : ℝ) * t ^ (7 / 4 : ℝ)) := by
          gcongr
      _ = ‖ν‖ ^ 2 / 2 * C₁ ^ 2 * T ^ (7 / 4 : ℝ) * t ^ (7 / 4 : ℝ) := by ring
  rw [hexp]
  calc ‖b ^ 2 / 2 * (t : ℂ) ^ 2 + (ρ * ν * (b * t) - κ) * u + ν ^ 2 / 2 * u ^ 2‖
      ≤ ‖b ^ 2 / 2 * (t : ℂ) ^ 2‖ + ‖(ρ * ν * (b * t) - κ) * u‖ + ‖ν ^ 2 / 2 * u ^ 2‖ :=
        norm_add₃_le
    _ ≤ ‖b‖ ^ 2 / 2 * T ^ (1 / 4 : ℝ) * t ^ (7 / 4 : ℝ) +
          (‖ρ * ν * b‖ * T + ‖κ‖) * |C₁| * t ^ (7 / 4 : ℝ) +
          ‖ν‖ ^ 2 / 2 * C₁ ^ 2 * T ^ (7 / 4 : ℝ) * t ^ (7 / 4 : ℝ) := by gcongr
    _ = _ := by ring

/-- **Growth of the Asian coefficients.** With
`K = |b|/2 + |b|²/2 + |κ| + |ρνb| + |ν|²/2` and `σ = max(1, K/Γ(7/4))`, the coefficients
of (D.1) satisfy `|cₙ| ≤ σⁿ Cₙ`, where `Cₙ` is the `n`-th Catalan number. -/
theorem asian_coeff_le_catalan {b κ ρ ν : ℂ} {c : ℕ → ℂ} (hc : IsAsianCoeff b κ ρ ν c)
    (n : ℕ) :
    ‖c n‖ ≤ (max 1 ((‖b‖ / 2 + ‖b‖ ^ 2 / 2 + ‖κ‖ + ‖ρ * ν * b‖ + ‖ν‖ ^ 2 / 2) /
      Gamma (7 / 4))) ^ n * catalan n := by
  obtain ⟨hlow, hrec⟩ := isAsianCoeff_iff.mp hc
  set K := ‖b‖ / 2 + ‖b‖ ^ 2 / 2 + ‖κ‖ + ‖ρ * ν * b‖ + ‖ν‖ ^ 2 / 2 with hK
  set σ := max 1 (K / Gamma (7 / 4)) with hσ
  have hσ1 : 1 ≤ σ := le_max_left _ _
  have hσ0 : 0 ≤ σ := zero_le_one.trans hσ1
  have hΓ : 0 < Gamma (7 / 4) := Gamma_pos_of_pos (by norm_num)
  have hK0 : 0 ≤ K := by positivity
  refine norm_le_catalan_of_step hσ0 (p := 3) hlow (fun n ih => ?_) n
  have hn0 : 0 ≤ 1 / 4 * (n : ℝ) := by positivity
  rw [hrec n, norm_mul, Complex.norm_of_nonneg (gamma_ratio_nonneg (by norm_num) hn0)]
  have hG := gamma_ratio_le (α := 3 / 4) (by norm_num) hn0
  rw [show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num] at hG
  set W : ℝ := σ ^ n * catalan (n + 3) with hW
  have hC : ∀ m ≤ n + 3, (catalan m : ℝ) ≤ catalan (n + 3) := fun m hm => by
    exact_mod_cast catalan_mono hm
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hσ1)
    (by exact_mod_cast one_le_catalan (n + 3))
  have hW0 : 0 ≤ W := zero_le_one.trans hW1
  have hcn : ‖c n‖ ≤ W :=
    (ih n (by omega)).trans (mul_le_mul_of_nonneg_left (hC n (by omega)) (pow_nonneg hσ0 n))
  have hsh : ‖(if 4 ≤ n then c (n - 4) else 0)‖ ≤ W := by
    split_ifs with h
    · refine (ih (n - 4) (by omega)).trans (mul_le_mul (pow_le_pow_right₀ hσ1 (by omega))
        (hC (n - 4) (by omega)) (by positivity) (pow_nonneg hσ0 n))
    · rw [norm_zero]
      exact hW0
  have hconv : ‖cauchyCoeff c c n‖ ≤ W :=
    (norm_cauchyCoeff_le hσ0 fun j hj => ih j (by omega)).trans
      (mul_le_mul_of_nonneg_left (hC (n + 1) (by omega)) (pow_nonneg hσ0 n))
  have hA4 : ‖(if n = 4 then -(b / 2) else 0)‖ ≤ ‖b‖ / 2 * W := by
    split_ifs
    · rw [norm_neg, norm_div, Complex.norm_two]
      exact le_mul_of_one_le_right (by positivity) hW1
    · rw [norm_zero]
      positivity
  have hA8 : ‖(if n = 8 then b ^ 2 / 2 else 0)‖ ≤ ‖b‖ ^ 2 / 2 * W := by
    split_ifs
    · rw [norm_div, norm_pow, Complex.norm_two]
      exact le_mul_of_one_le_right (by positivity) hW1
    · rw [norm_zero]
      positivity
  have hφ : ‖asianForcingCoeff b κ ρ ν c n‖ ≤ K * W := by
    unfold asianForcingCoeff
    calc ‖(if n = 4 then -(b / 2) else 0) + (if n = 8 then b ^ 2 / 2 else 0) - κ * c n +
          ρ * ν * b * (if 4 ≤ n then c (n - 4) else 0) + ν ^ 2 / 2 * cauchyCoeff c c n‖
        ≤ ‖(if n = 4 then -(b / 2) else 0)‖ + ‖(if n = 8 then b ^ 2 / 2 else 0)‖ +
            ‖κ‖ * ‖c n‖ + ‖ρ * ν * b‖ * ‖(if 4 ≤ n then c (n - 4) else 0)‖ +
            ‖ν‖ ^ 2 / 2 * ‖cauchyCoeff c c n‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul (ν ^ 2 / 2), norm_div, norm_pow, Complex.norm_two]
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul (ρ * ν * b)]
          gcongr
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul κ]
          gcongr
          exact norm_add_le _ _
      _ ≤ ‖b‖ / 2 * W + ‖b‖ ^ 2 / 2 * W + ‖κ‖ * W + ‖ρ * ν * b‖ * W + ‖ν‖ ^ 2 / 2 * W := by
          gcongr
      _ = K * W := by rw [hK]; ring
  calc Gamma (1 / 4 * n + 1) / Gamma (3 / 4 + 1 / 4 * n + 1) * ‖asianForcingCoeff b κ ρ ν c n‖
      ≤ 1 / Gamma (7 / 4) * (K * W) := mul_le_mul hG hφ (norm_nonneg _) (by positivity)
    _ = K / Gamma (7 / 4) * W := by ring
    _ ≤ σ ^ 3 * W := by
        apply mul_le_mul_of_nonneg_right _ hW0
        calc K / Gamma (7 / 4) ≤ σ := le_max_right _ _
          _ = σ ^ 1 := (pow_one σ).symm
          _ ≤ σ ^ 3 := pow_le_pow_right₀ hσ1 (by norm_num)
    _ = σ ^ (n + 3) * catalan (n + 3) := by rw [hW, pow_add]; ring

/-- **Geometric growth of the Asian coefficients.** `|cₙ| ≤ (4σ)ⁿ` with `σ` as in
`asian_coeff_le_catalan`. -/
theorem asian_coeff_bound {b κ ρ ν : ℂ} {c : ℕ → ℂ} (hc : IsAsianCoeff b κ ρ ν c) (n : ℕ) :
    ‖c n‖ ≤ (4 * max 1 ((‖b‖ / 2 + ‖b‖ ^ 2 / 2 + ‖κ‖ + ‖ρ * ν * b‖ + ‖ν‖ ^ 2 / 2) /
      Gamma (7 / 4))) ^ n := by
  set σ := max 1 ((‖b‖ / 2 + ‖b‖ ^ 2 / 2 + ‖κ‖ + ‖ρ * ν * b‖ + ‖ν‖ ^ 2 / 2) / Gamma (7 / 4))
  have hσ0 : 0 ≤ σ := zero_le_one.trans (le_max_left _ _)
  calc ‖c n‖ ≤ σ ^ n * catalan n := asian_coeff_le_catalan hc n
    _ ≤ σ ^ n * 4 ^ n := by
        gcongr
        exact_mod_cast catalan_le_four_pow n
    _ = (4 * σ) ^ n := by rw [mul_pow, mul_comm]

/-- **Local convergence of the Asian series (Appendix D).** There is `T₀ > 0` such that for
each `0 ≤ T ≤ T₀` the series `∑ |cₙ| T^{n/4}` converges and `u(t) = ∑ cₙ t^{n/4}` solves the
Volterra form of (11.3) on `[0, T]`. One can take `T₀ = (8σ)^{-4}`. -/
theorem asian_series_local {b κ ρ ν : ℂ} {c : ℕ → ℂ} (hc : IsAsianCoeff b κ ρ ν c) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ∈ Set.Icc 0 T₀,
      (Summable fun n => ‖c n‖ * (T ^ (1 / 4 : ℝ)) ^ n) ∧
        IsVolterraSolution (3 / 4) T (asianForcing b κ ρ ν) 0 (fracSeries (1 / 4) c) := by
  set σ := max 1 ((‖b‖ / 2 + ‖b‖ ^ 2 / 2 + ‖κ‖ + ‖ρ * ν * b‖ + ‖ν‖ ^ 2 / 2) / Gamma (7 / 4))
    with hσ
  have hσ1 : 1 ≤ σ := le_max_left _ _
  have hσ0 : 0 < σ := zero_lt_one.trans_le hσ1
  refine ⟨(8 * σ)⁻¹ ^ 4, by positivity, fun T hT => ?_⟩
  have hT4 : T ^ (1 / 4 : ℝ) ≤ (8 * σ)⁻¹ :=
    calc T ^ (1 / 4 : ℝ) ≤ ((8 * σ)⁻¹ ^ 4) ^ (1 / 4 : ℝ) :=
          rpow_le_rpow hT.1 hT.2 (by norm_num)
      _ = (8 * σ)⁻¹ := by
          rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
          exact pow_rpow_inv_natCast (by positivity) (by norm_num)
  have hT40 : 0 ≤ T ^ (1 / 4 : ℝ) := rpow_nonneg hT.1 _
  have hq : 4 * σ * T ^ (1 / 4 : ℝ) ≤ 1 / 2 :=
    calc 4 * σ * T ^ (1 / 4 : ℝ) ≤ 4 * σ * (8 * σ)⁻¹ := by gcongr
      _ = 1 / 2 := by field_simp; norm_num
  have hsum : Summable fun n => ‖c n‖ * (T ^ (1 / 4 : ℝ)) ^ n := by
    refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).of_nonneg_of_le (fun n => by positivity) fun n => ?_
    calc ‖c n‖ * (T ^ (1 / 4 : ℝ)) ^ n ≤ (4 * σ) ^ n * (T ^ (1 / 4 : ℝ)) ^ n :=
          mul_le_mul_of_nonneg_right (asian_coeff_bound hc n) (pow_nonneg hT40 n)
      _ = (4 * σ * T ^ (1 / 4 : ℝ)) ^ n := (mul_pow _ _ _).symm
      _ ≤ (1 / 2) ^ n := pow_le_pow_left₀ (by positivity) hq n
  exact ⟨hsum, asian_series_isVolterraSolution hT.1 hc hsum⟩

/-- The coefficients of Appendix D, defined by recursion (D.1). -/
noncomputable def asianCoeff (b κ ρ ν : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | n + 3 => ((Gamma (1 + n / 4) / Gamma (1 + (n + 3) / 4) : ℝ) : ℂ) *
      ((if n = 4 then -(b / 2) else 0) + (if n = 8 then b ^ 2 / 2 else 0) -
        κ * asianCoeff b κ ρ ν n +
        ρ * ν * b * (if 4 ≤ n then asianCoeff b κ ρ ν (n - 4) else 0) +
        ν ^ 2 / 2 * ∑ j : Fin (n + 1), asianCoeff b κ ρ ν j * asianCoeff b κ ρ ν (n - j))

/-- `asianCoeff` satisfies recursion (D.1). -/
theorem isAsianCoeff_asianCoeff (b κ ρ ν : ℂ) : IsAsianCoeff b κ ρ ν (asianCoeff b κ ρ ν) := by
  refine ⟨fun j hj => ?_, fun n => ?_⟩
  · interval_cases j <;> rw [asianCoeff]
  · rw [asianCoeff,
      Fin.sum_univ_eq_sum_range (fun j => asianCoeff b κ ρ ν j * asianCoeff b κ ρ ν (n - j))]

end CaputoDiffEq.SeriesSolutions
