import CaputoDiffEq.Regularity

set_option autoImplicit false

/-!
# The European Riccati reference and its error bound (Appendix C)

Appendix C bounds the error of the rational reference `R(t^{3/4})` for the European Riccati
equation `ᶜDᵅ u = f(u)`, `u(0) = 0`, with `f(u) = a + b u + c u²` from (1.4), `α = 3/4` and
`T = 20`. This file proves the analytic part of that argument. The states are complex numbers,
`c ≥ 0` is real, and `μ = -Re b - 2c`.

## The Caputo derivative

* `caputoDeriv α w t` is `ᶜDᵅ w(t) = ∫₀ᵗ K_{1-α}(t - s) w'(s) ds`, the definition of Section 1.
* `CaputoRegular T w` is the class on which we use it: `w` is continuous on `[0, T]`,
  continuously differentiable on `(0, T]`, and `w'` is integrable on `[0, T]`. These are the
  absolutely continuous functions that are `C¹` on `(0, T]`, the class of the comparison function
  in Appendix C. For such `w`, the integral defining `ᶜDᵅ w(t)` converges absolutely at every
  `t ∈ (0, T]` (`CaputoRegular.intervalIntegrable_integrand`). The bound `‖w'(s)‖ ≤ C s^{β-1}`
  with `β > 0` suffices (`CaputoRegular.of_norm_deriv_le`).
* `caputoDeriv_nonneg_of_isMaxOn` is the extremum principle of Luchko (2009) cited in
  Appendix C: if a real `v` of the class attains its maximum over `[0, t]` at `t ∈ (0, T]`, then
  `ᶜDᵅ v(t) ≥ 0`. The proof integrates by parts on `[0, t - ε]` and lets `ε → 0⁺`.
* `caputoDeriv_rpow` gives `ᶜDᵅ(t^γ) = Γ(γ + 1)/Γ(γ + 1 - α) t^{γ-α}`, and `caputoDeriv_sum_pow`
  and `caputoRegular_sum_pow` prove the claim of Appendix C that the comparison function `w`, a
  polynomial in `x = t^{3/4}/10` with `w(0) = 0`, belongs to the class and that its Caputo
  derivative is a polynomial in `x`.

## The link with the Volterra form

The error bound applies the Caputo equation at one time `t_*`, a first exit time or a maximum
of `|u - w|`. The paper reads (1.1) almost everywhere, which does not give the equation at a
prescribed time. We therefore prove that the solution of the Volterra equation (1.2) used in the
rest of the library satisfies the Caputo equation at every time:

* `caputoDeriv_eq_of_isVolterraSolution`: if `u` satisfies `IsVolterraSolution` and (Sol_1),
  then `ᶜDᵅ u(t) = f(u(t), t)` for each `0 < t ≤ T`. Both sides have the same integral over
  `[0, t]` by the semigroup property `I^a I^b = I^{a+b}` of the Riemann–Liouville integrals
  (`integral_kernel_smul_integral_kernel_smul`, proved by Fubini's theorem), and both are
  continuous on `(0, T]` (`continuousOn_integral_kernel_smul`).
* `isVolterraSolution_of_caputoDeriv_eq` is the converse: a function of the class that satisfies
  the Caputo equation on `(0, T]`, with continuous forcing, solves (1.2).

## The error bound

* `re_conj_sub_mul_riccati_sub_le` is the damping inequality (C.1):
  `Re(conj(x - y)(f(x) - f(y))) ≤ -μ|x - y|²` for `|x|, |y| ≤ 1`.
* `norm_lt_one_of_caputo_riccati` is the bound on the solution: if `|a| + Re b + c < 0` and
  `u(0) = 0`, then `|u| < 1` on `[0, T]`.
* `norm_sub_le_of_caputo_riccati` is the comparison estimate
  `‖u - w‖_∞ ≤ ‖ᶜDᵅ w - f(w)‖_∞ / μ` for `μ > 0` and `w` in the closed unit disk with `w(0) = 0`.
* `riccati_reference_error` combines them: with `μ = 0.9979` and the interval-arithmetic bounds
  `|w| < 0.783`, `|ᶜDᵅ w - f(w)| < 4.46 × 10⁻¹⁸` and `|w(t) - R(t^{3/4})| < 1.1 × 10⁻³⁴` as
  hypotheses, `|u(t) - R(t^{3/4})| < 4.5 × 10⁻¹⁸` on `[0, 20]`.
* `roughHeston_reference_error` states the same bound for (1.4) with `ξ = 1` and the parameters
  `κ = 1.15`, `ν = 0.39`, `ρ = -0.64` of Section 10, for which `|a| + Re b + c < 0` and
  `μ = 0.9979` are proved. `roughHeston_reference_error_of_comparisonPoly` takes for `w` a
  polynomial in `x = t^{3/4}/10` without constant term, as in Appendix C. Its hypotheses then
  concern explicit polynomials in `x`: the class of `w`, `w(0) = 0` and the formula for `ᶜDᵅ w`
  are proved.

## What is not formalized

* The Taylor coefficients `d_k`, the Padé approximant `R`, the Chebyshev interpolant `w` and the
  interval-arithmetic bounds are computations done outside Lean. The three bounds on `w` enter
  as hypotheses, and `R` is an arbitrary function.
* The results here assume a solution of (1.2) on `[0, T]` that satisfies (Sol_1).
  `RiccatiExistence.lean` proves that the solution exists on `[0, 20]`, by a cut-off argument,
  assuming (Sol_1) for the solution of the cut-off equation, which Theorem 2.2 provides.
* The predictor–corrector reference values on the graded mesh, in the last paragraph of
  Appendix C, are numerical results.
-/

open Real MeasureTheory intervalIntegral Set Filter Topology

namespace CaputoDiffEq.RiccatiReference

section RiemannLiouville

/-- `K₁ = 1`. -/
theorem kernel_one (r : ℝ) : kernel 1 r = 1 := by simp [kernel]

/-- For `a > 0`, `c > -1` and `t > 0`, the function `s ↦ K_a(t - s) s^c` is integrable on
`[0, t]`: its integral is the positive Beta value of `integral_kernel_mul_rpow`. -/
theorem intervalIntegrable_kernel_sub_mul_rpow {a c t : ℝ} (ha : 0 < a) (hc : -1 < c) (ht : 0 < t) :
    IntervalIntegrable (fun s => kernel a (t - s) * s ^ c) volume 0 t := by
  by_contra hni
  have h0 := intervalIntegral.integral_undef hni
  rw [integral_kernel_mul_rpow ha hc ht] at h0
  have : 0 < Gamma (c + 1) / Gamma (a + c + 1) * t ^ (a + c) :=
    mul_pos (div_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos (by linarith)))
      (rpow_pos_of_pos ht _)
  linarith

/-- The Beta integral on `[s, t]`: `∫ₛᵗ K_a(t - τ) K_b(τ - s) dτ = K_{a+b}(t - s)` for `s < t`. -/
theorem integral_kernel_mul_kernel_shift {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hst : s < t) :
    ∫ τ in s..t, kernel a (t - τ) * kernel b (τ - s) = kernel (a + b) (t - s) := by
  have h := intervalIntegral.integral_comp_sub_right
    (fun r => kernel a (t - s - r) * kernel b r) s (a := s) (b := t)
  simp only [sub_self, sub_sub_sub_cancel_right] at h
  rw [h]
  exact integral_kernel_mul_kernel ha hb (sub_pos.2 hst)

/-- `τ ↦ K_a(t - τ) K_b(τ - s)` is integrable on `[s, t]` for `s < t`. -/
theorem intervalIntegrable_kernel_mul_kernel_shift {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hst : s < t) :
    IntervalIntegrable (fun τ => kernel a (t - τ) * kernel b (τ - s)) volume s t := by
  by_contra hni
  have h0 := intervalIntegral.integral_undef hni
  rw [integral_kernel_mul_kernel_shift ha hb hst] at h0
  exact (kernel_pos (add_pos ha hb) (sub_pos.2 hst)).ne' h0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Semigroup property of the Riemann–Liouville integrals**, `I^a (I^b h) = I^{a+b} h`:
for `a, b > 0` with `a + b ≥ 1` and `h` integrable on `[0, t]`,
`∫₀ᵗ K_a(t - τ) ∫₀^τ K_b(τ - s) h(s) ds dτ = ∫₀ᵗ K_{a+b}(t - s) h(s) ds`.
The proof exchanges the order of integration (Fubini) on the triangle `0 < s ≤ τ ≤ t` and
evaluates the inner integral by `integral_kernel_mul_kernel_shift`. The condition `a + b ≥ 1`
keeps `K_{a+b}(t - s)` bounded, which suffices here. -/
theorem integral_kernel_smul_integral_kernel_smul {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : 1 ≤ a + b) (ht : 0 < t) {h : ℝ → E} (hh : IntervalIntegrable h volume 0 t) :
    ∫ τ in (0 : ℝ)..t, kernel a (t - τ) • ∫ s in (0 : ℝ)..τ, kernel b (τ - s) • h s =
      ∫ s in (0 : ℝ)..t, kernel (a + b) (t - s) • h s := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 t) with hμ
  set G : ℝ × ℝ → E := fun p => (kernel a (t - p.1) * kernel b (p.1 - p.2)) • h p.2 with hG
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1} with hS
  set F : ℝ × ℝ → E := S.indicator G with hFdef
  have hhm : AEStronglyMeasurable h μ := hh.1.aestronglyMeasurable
  have hmeasS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have hFm : AEStronglyMeasurable F (μ.prod μ) := by
    apply AEStronglyMeasurable.indicator _ hmeasS
    apply AEStronglyMeasurable.smul
    · have : Measurable (fun p : ℝ × ℝ => kernel a (t - p.1) * kernel b (p.1 - p.2)) := by
        unfold kernel; fun_prop
      exact this.aestronglyMeasurable
    · exact hhm.comp_snd
  -- the sections of `F`
  have hsec1 : ∀ τ, (fun s => F (τ, s)) = (Iic τ).indicator (fun s => G (τ, s)) := by
    intro τ; ext s; simp [hFdef, hS, Set.indicator_apply]
  have hsec2 : ∀ s, (fun τ => F (τ, s)) = (Ici s).indicator (fun τ => G (τ, s)) := by
    intro s; ext τ; simp [hFdef, hS, Set.indicator_apply]
  have hIci : ∀ s, 0 < s → Ici s ∩ Ioc 0 t = Icc s t := by
    intro s hs; ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
  have hIic : ∀ τ, τ ≤ t → Iic τ ∩ Ioc 0 t = Ioc 0 τ := by
    intro τ hτ; ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨h1, h2, by linarith⟩
  have hae : ∀ᵐ s ∂μ, s ∈ Ioo 0 t := by
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with s hs hst
    exact ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
  -- integrability of the sections in `τ`, and the inner integrals
  have hsecint : ∀ s ∈ Ioo 0 t, IntegrableOn (fun τ => kernel a (t - τ) * kernel b (τ - s))
      (Icc s t) volume := by
    intro s hs
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2.le).1
      (intervalIntegrable_kernel_mul_kernel_shift ha hb hs.2)
  have hinner : ∀ s ∈ Ioo 0 t, ∫ τ, F (τ, s) ∂μ = kernel (a + b) (t - s) • h s := by
    intro s hs
    rw [show (∫ τ, F (τ, s) ∂μ) = ∫ τ, (Ici s).indicator (fun τ => G (τ, s)) τ ∂μ by
      rw [← hsec2]]
    rw [MeasureTheory.integral_indicator measurableSet_Ici, hμ,
      Measure.restrict_restrict measurableSet_Ici, hIci s hs.1, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hs.2.le]
    simp only [hG]
    rw [intervalIntegral.integral_smul_const, integral_kernel_mul_kernel_shift ha hb hs.2]
  have hinnerNorm : ∀ s ∈ Ioo 0 t, ∫ τ, ‖F (τ, s)‖ ∂μ = kernel (a + b) (t - s) * ‖h s‖ := by
    intro s hs
    have h1 : (fun τ => ‖F (τ, s)‖) =
        (Ici s).indicator (fun τ => ‖G (τ, s)‖) := by
      ext τ; rw [← norm_indicator_eq_indicator_norm, ← hsec2]
    rw [h1, MeasureTheory.integral_indicator measurableSet_Ici, hμ,
      Measure.restrict_restrict measurableSet_Ici, hIci s hs.1]
    have h2 : ∫ τ in Icc s t, ‖G (τ, s)‖ =
        ∫ τ in Icc s t, (kernel a (t - τ) * kernel b (τ - s)) * ‖h s‖ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro τ hτ
      simp only [hG]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (kernel_nonneg ha (by linarith [hτ.2])) (kernel_nonneg hb (by linarith [hτ.1])))]
    rw [h2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2.le,
      intervalIntegral.integral_mul_const, integral_kernel_mul_kernel_shift ha hb hs.2]
  -- integrability of `F` on the square
  have hFint : Integrable F (μ.prod μ) := by
    rw [integrable_prod_iff' hFm]
    constructor
    · filter_upwards [hae] with s hs
      rw [hsec2, integrable_indicator_iff measurableSet_Ici]
      simp only [hG]
      rw [IntegrableOn, hμ, Measure.restrict_restrict measurableSet_Ici, hIci s hs.1]
      exact (hsecint s hs).smul_const (h s)
    · have hcont : ContinuousOn (fun s => kernel (a + b) (t - s)) (uIcc 0 t) := by
        unfold kernel
        exact ((Real.continuous_rpow_const (by linarith)).comp
          (continuous_const.sub continuous_id)).continuousOn.div_const _
      have hint : Integrable (fun s => kernel (a + b) (t - s) * ‖h s‖) μ :=
        (hh.norm.continuousOn_mul hcont).1
      refine hint.congr ?_
      filter_upwards [hae] with s hs
      rw [hinnerNorm s hs]
  -- Fubini
  have hL : ∫ τ in (0 : ℝ)..t, kernel a (t - τ) • ∫ s in (0 : ℝ)..τ, kernel b (τ - s) • h s =
      ∫ τ, ∫ s, F (τ, s) ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le ht.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro τ hτ
    simp only
    rw [hsec1 τ, MeasureTheory.integral_indicator measurableSet_Iic, hμ,
      Measure.restrict_restrict measurableSet_Iic, hIic τ hτ.2,
      ← intervalIntegral.integral_of_le hτ.1.le, ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [hG, mul_smul]
  have hR : ∫ s in (0 : ℝ)..t, kernel (a + b) (t - s) • h s = ∫ s, ∫ τ, F (τ, s) ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le ht.le]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hae] with s hs
    rw [hinner s hs]
  rw [hL, hR]
  exact integral_integral_swap (f := fun τ s => F (τ, s)) hFint


omit [CompleteSpace E] in
/-- Rescaling the Riemann–Liouville integral to `[0, 1]`: for `τ > 0`,
`∫₀^τ K_a(τ - s) h(s) ds = τ^a ∫₀¹ K_a(1 - v) h(τ v) dv`. -/
theorem integral_kernel_smul_eq_rescale {a τ : ℝ} (hτ : 0 < τ) (h : ℝ → E) :
    ∫ s in (0 : ℝ)..τ, kernel a (τ - s) • h s =
      τ ^ a • ∫ v in (0 : ℝ)..1, kernel a (1 - v) • h (τ * v) := by
  have h1 := intervalIntegral.integral_comp_mul_left (fun s => kernel a (τ - s) • h s)
    (a := 0) (b := 1) hτ.ne'
  simp only [mul_zero, mul_one] at h1
  have h2 : ∫ v in (0 : ℝ)..1, kernel a (τ - τ * v) • h (τ * v) =
      ∫ v in (0 : ℝ)..1, τ ^ (a - 1) • (kernel a (1 - v) • h (τ * v)) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    simp only [smul_smul]
    congr 1
    simp only [kernel]
    rw [show τ - τ * v = τ * (1 - v) by ring, mul_rpow hτ.le (by linarith [hv.2])]
    ring
  rw [h2, intervalIntegral.integral_smul] at h1
  have h3 : ∫ s in (0 : ℝ)..τ, kernel a (τ - s) • h s =
      τ • τ ^ (a - 1) • ∫ v in (0 : ℝ)..1, kernel a (1 - v) • h (τ * v) := by
    rw [h1, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
  rw [h3, smul_smul]
  congr 1
  rw [show a = 1 + (a - 1) by ring, rpow_add hτ, rpow_one]
  ring_nf

omit [CompleteSpace E] in
/-- If `‖h(s)‖ ≤ C s^{β-1}` on `(0, τ)`, then
`‖∫₀^τ K_a(τ - s) h(s) ds‖ ≤ C Γ(β)/Γ(a + β) τ^{a+β-1}`. -/
theorem norm_integral_kernel_smul_le {a β C τ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτ : 0 < τ)
    {h : ℝ → E} (hb : ∀ s ∈ Ioo 0 τ, ‖h s‖ ≤ C * s ^ (β - 1)) :
    ‖∫ s in (0 : ℝ)..τ, kernel a (τ - s) • h s‖ ≤
      C * (Gamma β / Gamma (a + β) * τ ^ (a + β - 1)) := by
  have hint := intervalIntegrable_kernel_sub_mul_rpow ha (by linarith : -1 < β - 1) hτ
  calc ‖∫ s in (0 : ℝ)..τ, kernel a (τ - s) • h s‖
      ≤ ∫ s in (0 : ℝ)..τ, C * (kernel a (τ - s) * s ^ (β - 1)) := by
        apply intervalIntegral.norm_integral_le_of_norm_le hτ.le
        · have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ τ := by rw [ae_iff]; simp
          filter_upwards [hne] with s hsτ hs
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg ha (by linarith [hs.2]))]
          calc kernel a (τ - s) * ‖h s‖ ≤ kernel a (τ - s) * (C * s ^ (β - 1)) :=
                mul_le_mul_of_nonneg_left (hb s ⟨hs.1, lt_of_le_of_ne hs.2 hsτ⟩)
                  (kernel_nonneg ha (by linarith [hs.2]))
            _ = C * (kernel a (τ - s) * s ^ (β - 1)) := by ring
        · exact hint.const_mul C
    _ = C * (Gamma β / Gamma (a + β) * τ ^ (a + β - 1)) := by
        rw [intervalIntegral.integral_const_mul, integral_kernel_mul_rpow ha (by linarith) hτ]
        rw [show β - 1 + 1 = β by ring, show a + (β - 1) + 1 = a + β by ring,
          show a + (β - 1) = a + β - 1 by ring]

omit [CompleteSpace E] in
/-- **Continuity of the Riemann–Liouville integral.** Let `a > 0` and `0 < β ≤ 1`. If `h` is
continuous on `(0, T)` and `‖h(s)‖ ≤ C s^{β-1}` there, then `τ ↦ ∫₀^τ K_a(τ - s) h(s) ds` is
continuous on `(0, T]`. After the rescaling `s = τ v` of `integral_kernel_smul_eq_rescale`, the
integrand `K_a(1 - v) h(τ v)` is dominated by a multiple of `K_a(1 - v) v^{β-1}` for `τ ≥ t/2`. -/
theorem continuousOn_integral_kernel_smul {a β C T : ℝ} (ha : 0 < a) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) {h : ℝ → E} (hh : ContinuousOn h (Ioo 0 T))
    (hb : ∀ s ∈ Ioo 0 T, ‖h s‖ ≤ C * s ^ (β - 1)) :
    ContinuousOn (fun τ => ∫ s in (0 : ℝ)..τ, kernel a (τ - s) • h s) (Ioc 0 T) := by
  intro t ht
  have ht0 := ht.1
  set Ψ : ℝ → E := fun τ => ∫ v in (0 : ℝ)..1, kernel a (1 - v) • h (τ * v) with hΨ
  have hcomp : ∀ τ ∈ Ioc 0 T, ∀ v ∈ Ioo (0 : ℝ) 1, τ * v ∈ Ioo 0 T := fun τ hτ v hv =>
    ⟨mul_pos hτ.1 hv.1, by nlinarith [hτ.1, hτ.2, hv.1, hv.2]⟩
  have hne1 : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ 1 := by rw [ae_iff]; simp
  have hΨc : ContinuousWithinAt Ψ (Ioc 0 T) t := by
    apply intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun v => kernel a (1 - v) * (|C| * (t / 2) ^ (β - 1) * v ^ (β - 1)))
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hm : AEStronglyMeasurable (fun v => kernel a (1 - v) • h (τ * v))
          (volume.restrict (Ioo (0 : ℝ) 1)) := by
        apply AEStronglyMeasurable.smul
        · have : Measurable (fun v : ℝ => kernel a (1 - v)) := by unfold kernel; fun_prop
          exact this.aestronglyMeasurable
        · exact (hh.comp (continuous_const.mul continuous_id).continuousOn
            (fun v hv => hcomp τ hτ v hv)).aestronglyMeasurable measurableSet_Ioo
      rwa [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    · have hev : ∀ᶠ τ in 𝓝[Ioc 0 T] t, t / 2 ≤ τ := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self ht0))] with τ hτ
        exact le_of_lt hτ
      filter_upwards [self_mem_nhdsWithin, hev] with τ hτ hτt
      filter_upwards [hne1] with v hv1 hv
      rw [uIoc_of_le zero_le_one] at hv
      have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, lt_of_le_of_ne hv.2 hv1⟩
      have hk := kernel_nonneg ha (by linarith [hv'.2] : (0 : ℝ) ≤ 1 - v)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
      apply mul_le_mul_of_nonneg_left _ hk
      calc ‖h (τ * v)‖ ≤ C * (τ * v) ^ (β - 1) := hb _ (hcomp τ hτ v hv')
        _ ≤ |C| * (τ * v) ^ (β - 1) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (rpow_nonneg (by nlinarith [hτ.1, hv.1]) _)
        _ = |C| * τ ^ (β - 1) * v ^ (β - 1) := by
            rw [mul_rpow hτ.1.le hv.1.le]; ring
        _ ≤ |C| * (t / 2) ^ (β - 1) * v ^ (β - 1) := by
            apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hv.1.le _)
            exact mul_le_mul_of_nonneg_left
              (rpow_le_rpow_of_nonpos (half_pos ht0) hτt (by linarith)) (abs_nonneg C)
    · have := (intervalIntegrable_kernel_sub_mul_rpow ha (by linarith : -1 < β - 1)
        one_pos).const_mul (|C| * (t / 2) ^ (β - 1))
      refine this.congr (fun v _ => ?_)
      ring
    · filter_upwards [hne1] with v hv1 hv
      rw [uIoc_of_le zero_le_one] at hv
      have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, lt_of_le_of_ne hv.2 hv1⟩
      have htv := hcomp t ht v hv'
      have hcont : ContinuousAt h (t * v) := hh.continuousAt (isOpen_Ioo.mem_nhds htv)
      have hmul : ContinuousAt (fun τ : ℝ => τ * v) t :=
        (continuous_id.mul continuous_const).continuousAt
      exact (continuousAt_const.smul (ContinuousAt.comp (g := h) (f := fun τ : ℝ => τ * v)
        hcont hmul)).continuousWithinAt
  have hpow : ContinuousWithinAt (fun τ : ℝ => τ ^ a) (Ioc 0 T) t :=
    (Real.continuousAt_rpow_const _ _ (Or.inl ht0.ne')).continuousWithinAt
  refine (hpow.smul hΨc).congr (fun τ hτ => ?_) ?_
  · exact integral_kernel_smul_eq_rescale hτ.1 h
  · exact integral_kernel_smul_eq_rescale ht0 h

end RiemannLiouville


section Caputo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Caputo derivative of order `α`, `ᶜDᵅ w(t) = ∫₀ᵗ K_{1-α}(t - s) w'(s) ds`. -/
noncomputable def caputoDeriv (α : ℝ) (w : ℝ → E) (t : ℝ) : E :=
  ∫ s in (0 : ℝ)..t, kernel (1 - α) (t - s) • deriv w s

/-- The functions whose Caputo derivative we use on `[0, T]`: `w` is continuous on `[0, T]`,
continuously differentiable on `(0, T]`, and its derivative is integrable on `[0, T]`. Such a
function is absolutely continuous on `[0, T]`, and its Caputo derivative is an absolutely
convergent integral at every `t ∈ (0, T]` (`CaputoRegular.intervalIntegrable_integrand`). -/
structure CaputoRegular (T : ℝ) (w : ℝ → E) : Prop where
  continuousOn : ContinuousOn w (Icc 0 T)
  contDiffOn : ContDiffOn ℝ 1 w (Ioc 0 T)
  intervalIntegrable_deriv : IntervalIntegrable (deriv w) volume 0 T

/-- Inside `(0, T)`, the derivative agrees with the derivative within `(0, T]`. -/
theorem deriv_eq_derivWithin_Ioc {T : ℝ} {w : ℝ → E} {s : ℝ} (hs : s ∈ Ioo 0 T) :
    deriv w s = derivWithin w (Ioc 0 T) s :=
  (derivWithin_of_mem_nhds (Ioc_mem_nhds hs.1 hs.2)).symm

namespace CaputoRegular

variable {T : ℝ} {w : ℝ → E}

/-- Inside `(0, T)`, a function of the class has a derivative in the usual sense. -/
theorem hasDerivAt (hw : CaputoRegular T w) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasDerivAt w (deriv w s) s :=
  ((hw.contDiffOn.differentiableOn (by norm_num) s ⟨hs.1, hs.2.le⟩).differentiableAt
    (Ioc_mem_nhds hs.1 hs.2)).hasDerivAt

/-- The derivative within `(0, T]` is continuous on `(0, T]`. -/
theorem continuousOn_derivWithin (hw : CaputoRegular T w) :
    ContinuousOn (derivWithin w (Ioc 0 T)) (Ioc 0 T) :=
  hw.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 T) le_rfl

/-- For `0 < t ≤ T`, the derivative is bounded on `(t/2, t)`. -/
theorem exists_bound_deriv (hw : CaputoRegular T w) {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    ∃ M : ℝ, ∀ s ∈ Ioo (t / 2) t, ‖deriv w s‖ ≤ M := by
  have hsub : Icc (t / 2) t ⊆ Ioc 0 T := fun s hs => ⟨by linarith [hs.1], hs.2.trans htT⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.continuousOn_derivWithin.mono hsub)
  refine ⟨M, fun s hs => ?_⟩
  rw [deriv_eq_derivWithin_Ioc ⟨by linarith [hs.1], hs.2.trans_le htT⟩]
  exact hM s ⟨hs.1.le, hs.2.le⟩

/-- For `0 < t ≤ T`, the integrand `K_{1-α}(t - s) w'(s)` of the Caputo derivative is
integrable on `[0, t]`. -/
theorem intervalIntegrable_integrand (hw : CaputoRegular T w) {α : ℝ} (hα1 : α < 1) {t : ℝ}
    (ht0 : 0 < t) (htT : t ≤ T) :
    IntervalIntegrable (fun s => kernel (1 - α) (t - s) • deriv w s) volume 0 t := by
  have h1 : IntervalIntegrable (fun s => kernel (1 - α) (t - s) • deriv w s) volume 0 (t / 2) := by
    apply IntervalIntegrable.continuousOn_smul
    · exact hw.intervalIntegrable_deriv.mono_set (by
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc le_rfl (by linarith))
    · rw [uIcc_of_le (by linarith)]
      intro s hs
      have hpos : 0 < t - s := by linarith [hs.2]
      have h1 : ContinuousAt (fun s : ℝ => t - s) s :=
        (continuous_const.sub continuous_id).continuousAt
      exact ((h1.rpow_const (p := 1 - α - 1) (Or.inl hpos.ne')).div_const
        (Gamma (1 - α))).continuousWithinAt
  have h2 : IntervalIntegrable (fun s => kernel (1 - α) (t - s) • deriv w s) volume (t / 2) t := by
    have hk := (intervalIntegrable_kernel (α := 1 - α) (by linarith) t (t / 2) t).smul_continuousOn
      (g := derivWithin w (Ioc 0 T)) (by
        rw [uIcc_of_le (by linarith)]
        exact hw.continuousOn_derivWithin.mono
          (fun s hs => ⟨by linarith [hs.1], hs.2.trans htT⟩))
    refine hk.congr_ae ?_
    rw [uIoc_of_le (by linarith)]
    have hT : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ T := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hT] with s hs hsT
    rw [deriv_eq_derivWithin_Ioc ⟨by linarith [hs.1], lt_of_le_of_ne (hs.2.trans htT) hsT⟩]
  exact h1.trans h2

/-- **A criterion for the class.** If `w` is continuous on `[0, T]`, continuously differentiable
on `(0, T]` and `‖w'(s)‖ ≤ C s^{β-1}` on `(0, T)` for some `β > 0`, then `w` belongs to
`CaputoRegular T`. -/
theorem of_norm_deriv_le [CompleteSpace E] (hT : 0 ≤ T) {β C : ℝ} (hβ : 0 < β)
    (hc : ContinuousOn w (Icc 0 T)) (hd : ContDiffOn ℝ 1 w (Ioc 0 T))
    (hb : ∀ s ∈ Ioo 0 T, ‖deriv w s‖ ≤ C * s ^ (β - 1)) : CaputoRegular T w where
  continuousOn := hc
  contDiffOn := hd
  intervalIntegrable_deriv := by
    apply IntervalIntegrable.mono_fun'
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < β - 1)).const_mul C)
    · exact (stronglyMeasurable_deriv w).aestronglyMeasurable
    · rw [uIoc_of_le hT]
      have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ T := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with s hs hsT
      exact hb s ⟨hs.1, lt_of_le_of_ne hs.2 hsT⟩

/-- The class depends only on the values on `[0, ∞)`. -/
theorem congr (hT : 0 ≤ T) {w₂ : ℝ → E} (hw : CaputoRegular T w) (h : EqOn w w₂ (Ici 0)) :
    CaputoRegular T w₂ where
  continuousOn := hw.continuousOn.congr (fun s hs => (h hs.1).symm)
  contDiffOn := hw.contDiffOn.congr (fun s hs => (h (le_of_lt hs.1)).symm)
  intervalIntegrable_deriv := by
    refine hw.intervalIntegrable_deriv.congr_ae ?_
    rw [uIoc_of_le hT]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs.1)
      (fun x (hx : 0 < x) => h (le_of_lt hx))).deriv_eq

end CaputoRegular

/-- The Caputo derivative at `t ≥ 0` depends only on the values on `(0, ∞)`. -/
theorem caputoDeriv_congr {α t : ℝ} {w₁ w₂ : ℝ → E} (h : EqOn w₁ w₂ (Ioi 0)) (ht : 0 ≤ t) :
    caputoDeriv α w₁ t = caputoDeriv α w₂ t := by
  unfold caputoDeriv
  apply intervalIntegral.integral_congr_ae
  refine Eventually.of_forall (fun s hs => ?_)
  rw [uIoc_of_le ht] at hs
  rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs.1) h).deriv_eq]

section Extremum

/-- **Extremum principle** (Luchko 2009). Let `0 < α < 1` and let `v` be a real function of the
class `CaputoRegular T`. If `v` attains its maximum over `[0, t]` at `t ∈ (0, T]`, then
`ᶜDᵅ v(t) ≥ 0`.

The proof integrates by parts on `[0, t - ε]`: with `φ = v - v(t) ≤ 0` and the nondecreasing
kernel `s ↦ K_{1-α}(t - s)`,
`∫₀^{t-ε} K_{1-α}(t - s) v'(s) ds ≥ K_{1-α}(ε) φ(t - ε)`, because the boundary term at `0` and
the remaining integral are nonnegative. The derivative is bounded near `t`, so
`|φ(t - ε)| ≤ M ε` and `K_{1-α}(ε) φ(t - ε) → 0` as `ε → 0⁺`. -/
theorem caputoDeriv_nonneg_of_isMaxOn {α T t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {v : ℝ → ℝ}
    (hv : CaputoRegular T v) (ht0 : 0 < t) (htT : t ≤ T) (hmax : IsMaxOn v (Icc 0 t) t) :
    0 ≤ caputoDeriv α v t := by
  set F : ℝ → ℝ := fun s => kernel (1 - α) (t - s) • deriv v s with hF
  have hFint : IntervalIntegrable F volume 0 t := hv.intervalIntegrable_integrand hα1 ht0 htT
  obtain ⟨M, hM⟩ := hv.exists_bound_deriv ht0 htT
  have hvle : ∀ s ∈ Icc 0 t, v s ≤ v t := fun s hs => hmax hs
  have hΓ : 0 < Gamma (1 - α) := Gamma_pos_of_pos (by linarith)
  -- Step 1: integration by parts on `[0, t - ε]`.
  have hstep : ∀ ε ∈ Ioo 0 (t / 2),
      -(kernel (1 - α) ε * (v t - v (t - ε))) ≤ ∫ s in (0 : ℝ)..(t - ε), F s := by
    intro ε hε
    have hb0 : 0 < t - ε := by linarith [hε.2]
    have hbt : t - ε < t := by linarith [hε.1]
    set K : ℝ → ℝ := fun s => kernel (1 - α) (t - s) with hK
    set K' : ℝ → ℝ := fun s => -((1 - α - 1) * (t - s) ^ (1 - α - 2) / Gamma (1 - α)) with hK'
    have hKcont : ContinuousOn K' (uIcc 0 (t - ε)) := by
      rw [uIcc_of_le hb0.le]
      intro s hs
      have hpos : 0 < t - s := by linarith [hs.2]
      have h1 : ContinuousAt (fun s : ℝ => t - s) s :=
        (continuous_const.sub continuous_id).continuousAt
      exact ((continuousAt_const.mul (h1.rpow_const (p := 1 - α - 2)
        (Or.inl hpos.ne'))).div_const (Gamma (1 - α))).neg.continuousWithinAt
    have hderK : ∀ s ∈ Icc 0 (t - ε), HasDerivAt K (K' s) s := by
      intro s hs
      have hpos : 0 < t - s := by linarith [hs.2]
      have := (hasDerivAt_kernel_of_pos (α := 1 - α) hpos).comp s ((hasDerivAt_id' s).const_sub t)
      refine this.congr_deriv ?_
      simp only [hK']
      ring
    have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := K) (v := fun s => v s - v t)
      (u' := K') (v' := deriv v)
      (fun s hs => (hderK s (by rwa [uIcc_of_le hb0.le] at hs)).continuousAt.continuousWithinAt)
      ((hv.continuousOn.mono (by
        rw [uIcc_of_le hb0.le]; exact Icc_subset_Icc le_rfl (by linarith))).sub continuousOn_const)
      (fun s hs => hderK s (by
        rw [min_eq_left hb0.le, max_eq_right hb0.le] at hs; exact ⟨hs.1.le, hs.2.le⟩))
      (fun s hs => by
        rw [min_eq_left hb0.le, max_eq_right hb0.le] at hs
        exact (hv.hasDerivAt ⟨hs.1, by linarith [hs.2]⟩).sub_const (v t))
      hKcont.intervalIntegrable
      (hv.intervalIntegrable_deriv.mono_set (by
        rw [uIcc_of_le hb0.le, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc le_rfl (by linarith)))
    have hK'nonneg : ∀ s ∈ Icc 0 (t - ε), 0 ≤ K' s := by
      intro s hs
      have hpos : 0 < t - s := by linarith [hs.2]
      have : 0 ≤ α * (t - s) ^ (1 - α - 2) / Gamma (1 - α) :=
        div_nonneg (mul_nonneg hα0.le (rpow_nonneg hpos.le _)) hΓ.le
      simp only [hK']
      linarith [show -((1 - α - 1) * (t - s) ^ (1 - α - 2) / Gamma (1 - α)) =
        α * (t - s) ^ (1 - α - 2) / Gamma (1 - α) by ring]
    have hrest : 0 ≤ ∫ s in (0 : ℝ)..(t - ε), K' s * (v t - v s) :=
      intervalIntegral.integral_nonneg hb0.le (fun s hs =>
        mul_nonneg (hK'nonneg s hs) (sub_nonneg.2 (hvle s ⟨hs.1, by linarith [hs.2]⟩)))
    have hneg : ∫ s in (0 : ℝ)..(t - ε), K' s * (v s - v t) =
        -∫ s in (0 : ℝ)..(t - ε), K' s * (v t - v s) := by
      rw [← intervalIntegral.integral_neg]
      congr 1; ext s; ring
    have hK0 : 0 ≤ K 0 * (v t - v 0) :=
      mul_nonneg (kernel_nonneg (by linarith) (by simp [ht0.le]))
        (sub_nonneg.2 (hvle 0 ⟨le_rfl, ht0.le⟩))
    have hKb : K (t - ε) = kernel (1 - α) ε := by simp [hK]
    have hFeq : ∫ s in (0 : ℝ)..(t - ε), F s = ∫ s in (0 : ℝ)..(t - ε), K s * deriv v s := rfl
    rw [hFeq, hibp, hneg, hKb]
    nlinarith [hK0, hrest]
  -- Step 2: the boundary term tends to zero.
  have hbd : Tendsto (fun ε => kernel (1 - α) ε * (v t - v (t - ε))) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun ε : ℝ => |M| / Gamma (1 - α) * ε ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun ε : ℝ => ε ^ (1 - α)) (𝓝 0) (𝓝 0) := by
        have := (Real.continuous_rpow_const (q := 1 - α) (by linarith)).tendsto 0
        rwa [Real.zero_rpow (by linarith)] at this
      have := (hc.const_mul (|M| / Gamma (1 - α))).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    apply squeeze_zero' _ _ hlim
    · filter_upwards [Ioo_mem_nhdsGT (half_pos ht0)] with ε hε
      exact mul_nonneg (kernel_nonneg (by linarith) hε.1.le)
        (sub_nonneg.2 (hvle _ ⟨by linarith [hε.2], by linarith [hε.1]⟩))
    · filter_upwards [Ioo_mem_nhdsGT (half_pos ht0)] with ε hε
      have hlt : t - ε < t := by linarith [hε.1]
      obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope v hlt
        (hv.continuousOn.mono (Icc_subset_Icc (by linarith [hε.2]) htT))
        (fun s hs => (hv.hasDerivAt ⟨by linarith [hs.1, hε.2], by linarith [hs.2]⟩)
          |>.differentiableAt.differentiableWithinAt)
      have hsub : v t - v (t - ε) = ε * deriv v c := by
        rw [hcd]; field_simp; ring
      have hdc : deriv v c ≤ |M| :=
        (le_abs_self _).trans ((hM c ⟨by linarith [hc.1, hε.2], hc.2⟩).trans (le_abs_self M))
      have hk : kernel (1 - α) ε = ε ^ (-α) / Gamma (1 - α) := by
        simp only [kernel]; ring_nf
      have hεpow : ε ^ (-α) * ε = ε ^ (1 - α) := by
        rw [show (1 - α) = -α + 1 by ring, rpow_add hε.1, rpow_one]
      rw [hsub, hk]
      have hk0 : 0 ≤ ε ^ (-α) / Gamma (1 - α) := div_nonneg (rpow_nonneg hε.1.le _) hΓ.le
      calc ε ^ (-α) / Gamma (1 - α) * (ε * deriv v c)
          ≤ ε ^ (-α) / Gamma (1 - α) * (ε * |M|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdc hε.1.le) hk0
        _ = |M| / Gamma (1 - α) * (ε ^ (-α) * ε) := by ring
        _ = |M| / Gamma (1 - α) * ε ^ (1 - α) := by rw [hεpow]
  -- Step 3: the truncated integrals converge to the Caputo derivative.
  have hint : Tendsto (fun ε => ∫ s in (0 : ℝ)..(t - ε), F s) (𝓝[>] 0)
      (𝓝 (∫ s in (0 : ℝ)..t, F s)) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t)
      (f := F) (μ := volume)
      (by
        rw [uIcc_of_le ht0.le]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht0.le).1 hFint)
    have hct : ContinuousWithinAt (fun x => ∫ s in (0 : ℝ)..x, F s) (uIcc 0 t) t :=
      hcont t (by rw [uIcc_of_le ht0.le]; exact ⟨ht0.le, le_rfl⟩)
    have hmap : Tendsto (fun ε : ℝ => t - ε) (𝓝[>] 0) (𝓝[uIcc 0 t] t) := by
      apply tendsto_nhdsWithin_iff.2
      constructor
      · have : Tendsto (fun ε : ℝ => t - ε) (𝓝 0) (𝓝 (t - 0)) :=
          (continuous_const.sub continuous_id).tendsto 0
        rw [sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (half_pos ht0)] with ε hε
        rw [uIcc_of_le ht0.le]
        exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
    exact hct.tendsto.comp hmap
  have hsum := hint.add hbd
  rw [add_zero] at hsum
  have : 0 ≤ ∫ s in (0 : ℝ)..t, F s := by
    apply ge_of_tendsto hsum
    filter_upwards [Ioo_mem_nhdsGT (half_pos ht0)] with ε hε
    have := hstep ε hε
    linarith
  exact this

end Extremum

end Caputo


section Volterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- (Sol_1) bounds the derivative: `‖u'(s)‖ ≤ C s^{α-1}` on `(0, T)`. -/
theorem exists_norm_deriv_le_of_solutionRegularity {α T : ℝ} {u : ℝ → E}
    (hsol : SolutionRegularity 1 α T u) :
    ∃ C : ℝ, ∀ s ∈ Ioo 0 T, ‖deriv u s‖ ≤ C * s ^ (α - 1) := by
  obtain ⟨-, C, hC⟩ := hsol
  refine ⟨C, fun s hs => ?_⟩
  have := hC 1 le_rfl le_rfl s ⟨hs.1, hs.2.le⟩
  rwa [iteratedDerivWithin_one, derivWithin_of_mem_nhds (Ioc_mem_nhds hs.1 hs.2),
    Nat.cast_one] at this

variable [CompleteSpace E]

/-- A function continuous on `[0, T]` that satisfies (Sol_1) belongs to the class
`CaputoRegular T`: the bound `‖u'(s)‖ ≤ C s^{α-1}` makes `u'` integrable at zero. -/
theorem caputoRegular_of_solutionRegularity {α T : ℝ} (hα0 : 0 < α) (hT : 0 ≤ T) {u : ℝ → E}
    (hu : ContinuousOn u (Icc 0 T)) (hsol : SolutionRegularity 1 α T u) : CaputoRegular T u := by
  obtain ⟨C, hC⟩ := exists_norm_deriv_le_of_solutionRegularity hsol
  exact CaputoRegular.of_norm_deriv_le hT hα0 hu (by simpa using hsol.1) hC

/-- For a solution `u` of the Volterra equation that satisfies (Sol_1),
`∫₀ᵗ ᶜDᵅ u(τ) dτ = ∫₀ᵗ f(u(τ), τ) dτ` for each `0 < t ≤ T`. Both sides equal
`∫₀ᵗ K_{1-α}(t - τ) (u(τ) - u₀) dτ`: on the right because `u - u₀ = I^α g` and
`I^{1-α} I^α = I^1`; on the left because `u - u₀ = I^1 u'` and
`I^{1-α} I^1 = I^{2-α} = I^1 I^{1-α}` (`integral_kernel_smul_integral_kernel_smul`). -/
theorem integral_caputoDeriv_eq_integral {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} (hu : IsVolterraSolution α T f u0 u)
    (hsol : SolutionRegularity 1 α T u) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∫ τ in (0 : ℝ)..t, caputoDeriv α u τ = ∫ τ in (0 : ℝ)..t, f (u τ) τ := by
  obtain ⟨hucont, hgcont, hvol⟩ := hu
  have hT : 0 < T := ht.1.trans_le ht.2
  have hreg := caputoRegular_of_solutionRegularity hα0 hT.le hucont hsol
  have hu0 : u 0 = u0 := by simpa using hvol 0 ⟨le_rfl, hT.le⟩
  have hftc : ∀ τ ∈ Icc 0 T, ∫ s in (0 : ℝ)..τ, deriv u s = u τ - u0 := by
    intro τ hτ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1
      (hucont.mono (Icc_subset_Icc le_rfl hτ.2))
      (fun s hs => hreg.hasDerivAt ⟨hs.1, hs.2.trans_le hτ.2⟩)
      (hreg.intervalIntegrable_deriv.mono_set (by
        rw [uIcc_of_le hτ.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl hτ.2)), hu0]
  have hgint : IntervalIntegrable (fun s => f (u s) s) volume 0 t :=
    (hgcont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1.le
  have hdint : IntervalIntegrable (deriv u) volume 0 t :=
    hreg.intervalIntegrable_deriv.mono_set (by
      rw [uIcc_of_le ht.1.le, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
  have ha := integral_kernel_smul_integral_kernel_smul (a := 1 - α) (b := α) (by linarith) hα0
    (by linarith) ht.1 hgint
  have hb := integral_kernel_smul_integral_kernel_smul (a := 1 - α) (b := 1) (by linarith) one_pos
    (by linarith) ht.1 hdint
  have hc := integral_kernel_smul_integral_kernel_smul (a := 1) (b := 1 - α) one_pos (by linarith)
    (by linarith) ht.1 hdint
  have hinner : ∀ τ ∈ uIcc 0 t, ∫ s in (0 : ℝ)..τ, kernel α (τ - s) • f (u s) s =
      ∫ s in (0 : ℝ)..τ, kernel 1 (τ - s) • deriv u s := by
    intro τ hτ
    rw [uIcc_of_le ht.1.le] at hτ
    have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
    simp only [kernel_one, one_smul]
    rw [hftc τ hτT, hvol τ hτT]
    abel
  have hab : ∫ τ in (0 : ℝ)..t, kernel (1 - α) (t - τ) •
        ∫ s in (0 : ℝ)..τ, kernel α (τ - s) • f (u s) s =
      ∫ τ in (0 : ℝ)..t, kernel (1 - α) (t - τ) •
        ∫ s in (0 : ℝ)..τ, kernel 1 (τ - s) • deriv u s :=
    intervalIntegral.integral_congr (fun τ hτ => by simp only [hinner τ hτ])
  rw [show 1 - α + α = 1 by ring] at ha
  simp only [kernel_one, one_smul] at ha hc
  rw [show 1 + (1 - α) = 1 - α + 1 by ring] at hc
  rw [← ha, hab, hb, ← hc]
  rfl

/-- **The Volterra solution solves the Caputo equation pointwise.** Let `0 < α < 1` and let `u`
solve the Volterra equation `u(t) = u₀ + ∫₀ᵗ K_α(t - s) f(u(s), s) ds` on `[0, T]` and satisfy
(Sol_1). Then `ᶜDᵅ u(t) = f(u(t), t)` for each `0 < t ≤ T`.

By `integral_caputoDeriv_eq_integral`, both sides have the same integral over `[0, τ]` for each
`τ ∈ (0, T]`. The Caputo derivative is continuous on `(0, T]` by
`continuousOn_integral_kernel_smul`, and bounded by `C Γ(α)`, so differentiating at `t` from the
left gives the identity. -/
theorem caputoDeriv_eq_of_isVolterraSolution {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} (hu : IsVolterraSolution α T f u0 u)
    (hsol : SolutionRegularity 1 α T u) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    caputoDeriv α u t = f (u t) t := by
  have hT : 0 < T := ht.1.trans_le ht.2
  have hreg := caputoRegular_of_solutionRegularity hα0 hT.le hu.1 hsol
  obtain ⟨C, hC⟩ := exists_norm_deriv_le_of_solutionRegularity hsol
  have hgcont := hu.2.1
  have hcd : ContinuousOn (deriv u) (Ioo 0 T) :=
    (hreg.continuousOn_derivWithin.mono Ioo_subset_Ioc_self).congr
      (fun s hs => deriv_eq_derivWithin_Ioc hs)
  have hDcont : ContinuousOn (caputoDeriv α u) (Ioc 0 T) :=
    continuousOn_integral_kernel_smul (a := 1 - α) (β := α) (by linarith) hα0 hα1.le hcd hC
  have hDbound : ∀ τ ∈ Ioc 0 T, ‖caputoDeriv α u τ‖ ≤ C * Gamma α := by
    intro τ hτ
    have := norm_integral_kernel_smul_le (a := 1 - α) (β := α) (C := C) (by linarith) hα0 hτ.1
      (h := deriv u) (fun s hs => hC s ⟨hs.1, hs.2.trans_le hτ.2⟩)
    rw [show 1 - α + α = 1 by ring, Gamma_one, div_one, sub_self, rpow_zero, mul_one] at this
    exact this
  have hDint : IntervalIntegrable (caputoDeriv α u) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
    refine Integrable.of_bound ((hDcont.mono (Ioc_subset_Ioc le_rfl ht.2)).aestronglyMeasurable
      measurableSet_Ioc) (C * Gamma α) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact hDbound τ ⟨hτ.1, hτ.2.trans ht.2⟩
  have hgint : IntervalIntegrable (fun s => f (u s) s) volume 0 t :=
    (hgcont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1.le
  have hmemIcc : Icc 0 T ∈ 𝓝[Iic t] t :=
    mem_of_superset (Ioc_mem_nhdsLE ht.1) (fun x hx => ⟨hx.1.le, hx.2.trans ht.2⟩)
  have hmemIoc : Ioc 0 T ∈ 𝓝[Iic t] t :=
    mem_of_superset (Ioc_mem_nhdsLE ht.1) (fun x hx => ⟨hx.1, hx.2.trans ht.2⟩)
  have hd1 : HasDerivWithinAt (fun τ => ∫ s in (0 : ℝ)..τ, f (u s) s) (f (u t) t) (Iic t) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hgint
      ⟨Ioc 0 t, Ioc_mem_nhdsLE ht.1, (hgcont.mono (show Ioc 0 t ⊆ Icc 0 T from
        fun x hx => ⟨hx.1.le, hx.2.trans ht.2⟩) |>.aestronglyMeasurable measurableSet_Ioc)⟩
      ((hgcont t ⟨ht.1.le, ht.2⟩).mono_of_mem_nhdsWithin hmemIcc)
  have hd2 : HasDerivWithinAt (fun τ => ∫ s in (0 : ℝ)..τ, caputoDeriv α u s)
      (caputoDeriv α u t) (Iic t) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hDint
      ⟨Ioc 0 t, Ioc_mem_nhdsLE ht.1, (hDcont.mono (Ioc_subset_Ioc le_rfl ht.2)
        |>.aestronglyMeasurable measurableSet_Ioc)⟩
      ((hDcont t ht).mono_of_mem_nhdsWithin hmemIoc)
  have heq : (fun τ => ∫ s in (0 : ℝ)..τ, caputoDeriv α u s) =ᶠ[𝓝[Iic t] t]
      (fun τ => ∫ s in (0 : ℝ)..τ, f (u s) s) := by
    filter_upwards [Ioc_mem_nhdsLE ht.1] with τ hτ
    exact integral_caputoDeriv_eq_integral hα0 hα1 hu hsol ⟨hτ.1, hτ.2.trans ht.2⟩
  exact (uniqueDiffWithinAt_Iic t).eq_deriv _ hd2
    (hd1.congr_of_eventuallyEq heq (integral_caputoDeriv_eq_integral hα0 hα1 hu hsol ht))

/-- **Converse link.** Let `0 < α < 1`. If `u` belongs to `CaputoRegular T`, the forcing
`s ↦ f(u(s), s)` is continuous on `[0, T]`, and `ᶜDᵅ u(t) = f(u(t), t)` for each `0 < t ≤ T`,
then `u` solves the Volterra equation with `u₀ = u(0)`. Indeed
`I^α ᶜDᵅ u = I^α I^{1-α} u' = I^1 u' = u - u(0)` by `integral_kernel_smul_integral_kernel_smul`. -/
theorem isVolterraSolution_of_caputoDeriv_eq {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : E → ℝ → E} {u : ℝ → E} (hu : CaputoRegular T u)
    (hg : ContinuousOn (fun s => f (u s) s) (Icc 0 T))
    (heq : ∀ t ∈ Ioc 0 T, caputoDeriv α u t = f (u t) t) :
    IsVolterraSolution α T f (u 0) u := by
  refine ⟨hu.continuousOn, hg, fun t ht => ?_⟩
  rcases ht.1.lt_or_eq with ht0 | ht0
  · have hT : 0 ≤ T := ht0.le.trans ht.2
    have hdint : IntervalIntegrable (deriv u) volume 0 t :=
      hu.intervalIntegrable_deriv.mono_set (by
        rw [uIcc_of_le ht0.le, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2)
    have hsg := integral_kernel_smul_integral_kernel_smul (a := α) (b := 1 - α) hα0
      (by linarith) (by linarith) ht0 hdint
    rw [show α + (1 - α) = 1 by ring] at hsg
    simp only [kernel_one, one_smul] at hsg
    have hcongr : ∫ s in (0 : ℝ)..t, kernel α (t - s) • f (u s) s =
        ∫ s in (0 : ℝ)..t, kernel α (t - s) • caputoDeriv α u s := by
      apply intervalIntegral.integral_congr_ae
      refine Eventually.of_forall (fun s hs => ?_)
      rw [uIoc_of_le ht0.le] at hs
      rw [heq s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [hcongr]
    change u t = u 0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) •
      ∫ r in (0 : ℝ)..s, kernel (1 - α) (s - r) • deriv u r
    rw [hsg, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0.le
      (hu.continuousOn.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs => hu.hasDerivAt ⟨hs.1, hs.2.trans_le ht.2⟩) hdint]
    abel
  · subst ht0
    simp

end Volterra


section Linear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

namespace CaputoRegular

variable {T : ℝ} {u w : ℝ → E}

/-- The class `CaputoRegular T` is closed under subtraction. -/
theorem sub (hT : 0 ≤ T) (hu : CaputoRegular T u) (hw : CaputoRegular T w) :
    CaputoRegular T (fun t => u t - w t) where
  continuousOn := hu.continuousOn.sub hw.continuousOn
  contDiffOn := hu.contDiffOn.sub hw.contDiffOn
  intervalIntegrable_deriv := by
    refine (hu.intervalIntegrable_deriv.sub hw.intervalIntegrable_deriv).congr_ae ?_
    rw [uIoc_of_le hT]
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ T := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with s hs hsT
    have hs' : s ∈ Ioo 0 T := ⟨hs.1, lt_of_le_of_ne hs.2 hsT⟩
    exact ((hu.hasDerivAt hs').sub (hw.hasDerivAt hs')).deriv.symm

/-- The class `CaputoRegular T` is preserved by continuous linear maps. -/
theorem clm_comp (hT : 0 ≤ T) (L : E →L[ℝ] F) (hu : CaputoRegular T u) :
    CaputoRegular T (fun t => L (u t)) where
  continuousOn := L.continuous.comp_continuousOn hu.continuousOn
  contDiffOn := L.contDiff.comp_contDiffOn hu.contDiffOn
  intervalIntegrable_deriv := by
    have hi := hu.intervalIntegrable_deriv
    have hL : IntervalIntegrable (fun s => L (deriv u s)) volume 0 T :=
      ⟨L.integrable_comp hi.1, L.integrable_comp hi.2⟩
    refine hL.congr_ae ?_
    rw [uIoc_of_le hT]
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ T := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with s hs hsT
    have hs' : s ∈ Ioo 0 T := ⟨hs.1, lt_of_le_of_ne hs.2 hsT⟩
    exact (L.hasFDerivAt.comp_hasDerivAt s (hu.hasDerivAt hs')).deriv.symm

/-- The class `CaputoRegular T` is closed under addition. -/
theorem add (hT : 0 ≤ T) (hu : CaputoRegular T u) (hw : CaputoRegular T w) :
    CaputoRegular T (fun t => u t + w t) where
  continuousOn := hu.continuousOn.add hw.continuousOn
  contDiffOn := hu.contDiffOn.add hw.contDiffOn
  intervalIntegrable_deriv := by
    refine (hu.intervalIntegrable_deriv.add hw.intervalIntegrable_deriv).congr_ae ?_
    rw [uIoc_of_le hT]
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ T := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with s hs hsT
    have hs' : s ∈ Ioo 0 T := ⟨hs.1, lt_of_le_of_ne hs.2 hsT⟩
    exact ((hu.hasDerivAt hs').add (hw.hasDerivAt hs')).deriv.symm

/-- The zero function belongs to `CaputoRegular T`. -/
theorem zero : CaputoRegular T (fun _ => (0 : E)) where
  continuousOn := continuousOn_const
  contDiffOn := contDiffOn_const
  intervalIntegrable_deriv := by simp

/-- The class `CaputoRegular T` is closed under finite sums. -/
theorem finset_sum {ι : Type*} (hT : 0 ≤ T) (s : Finset ι) {v : ι → ℝ → E}
    (hv : ∀ i ∈ s, CaputoRegular T (v i)) : CaputoRegular T (fun t => ∑ i ∈ s, v i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : CaputoRegular T (fun _ => (0 : E)))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self i s)).add hT
      (ih (fun j hj => hv j (Finset.mem_insert_of_mem hj)))

end CaputoRegular

/-- The Caputo derivative is additive: `ᶜDᵅ(u - w)(t) = ᶜDᵅ u(t) - ᶜDᵅ w(t)` for
`0 < t ≤ T`. -/
theorem caputoDeriv_sub {α T t : ℝ} (hα1 : α < 1) {u w : ℝ → E} (hu : CaputoRegular T u)
    (hw : CaputoRegular T w) (ht0 : 0 < t) (htT : t ≤ T) :
    caputoDeriv α (fun s => u s - w s) t = caputoDeriv α u t - caputoDeriv α w t := by
  unfold caputoDeriv
  rw [← intervalIntegral.integral_sub (hu.intervalIntegrable_integrand hα1 ht0 htT)
    (hw.intervalIntegrable_integrand hα1 ht0 htT)]
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by rw [ae_iff]; simp
  filter_upwards [hne] with s hst hs
  rw [uIoc_of_le ht0.le] at hs
  have hs' : s ∈ Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hst).trans_le htT⟩
  have hd : HasDerivAt (fun s => u s - w s) (deriv u s - deriv w s) s :=
    (hu.hasDerivAt hs').sub (hw.hasDerivAt hs')
  rw [hd.deriv, smul_sub]

/-- The Caputo derivative of a finite sum is the sum of the Caputo derivatives, for
`0 < t ≤ T`. -/
theorem caputoDeriv_finset_sum {α T t : ℝ} (hα1 : α < 1) {ι : Type*} (s : Finset ι)
    {v : ι → ℝ → E} (hv : ∀ i ∈ s, CaputoRegular T (v i)) (ht0 : 0 < t) (htT : t ≤ T) :
    caputoDeriv α (fun r => ∑ i ∈ s, v i r) t = ∑ i ∈ s, caputoDeriv α (v i) t := by
  unfold caputoDeriv
  rw [← intervalIntegral.integral_finsetSum
    (fun i hi => (hv i hi).intervalIntegrable_integrand hα1 ht0 htT)]
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t := by rw [ae_iff]; simp
  filter_upwards [hne] with r hrt hr
  rw [uIoc_of_le ht0.le] at hr
  have hr' : r ∈ Ioo 0 T := ⟨hr.1, (lt_of_le_of_ne hr.2 hrt).trans_le htT⟩
  have hd : HasDerivAt (fun r => ∑ i ∈ s, v i r) (∑ i ∈ s, deriv (v i) r) r := by
    have := HasDerivAt.sum (u := s) (A := v) (fun i hi => (hv i hi).hasDerivAt hr')
    convert this using 1
    ext x
    simp
  rw [hd.deriv, Finset.smul_sum]

variable [CompleteSpace E] [CompleteSpace F]

/-- The Caputo derivative commutes with continuous linear maps:
`ᶜDᵅ(L ∘ u)(t) = L(ᶜDᵅ u(t))` for `0 < t ≤ T`. -/
theorem caputoDeriv_clm_comp {α T t : ℝ} (hα1 : α < 1) (L : E →L[ℝ] F) {u : ℝ → E}
    (hu : CaputoRegular T u) (ht0 : 0 < t) (htT : t ≤ T) :
    caputoDeriv α (fun s => L (u s)) t = L (caputoDeriv α u t) := by
  unfold caputoDeriv
  rw [← L.intervalIntegral_comp_comm (hu.intervalIntegrable_integrand hα1 ht0 htT)]
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by rw [ae_iff]; simp
  filter_upwards [hne] with s hst hs
  rw [uIoc_of_le ht0.le] at hs
  have hs' : s ∈ Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hst).trans_le htT⟩
  have hd : HasDerivAt (fun s => L (u s)) (L (deriv u s)) s :=
    L.hasFDerivAt.comp_hasDerivAt s (hu.hasDerivAt hs')
  rw [hd.deriv, L.map_smul]

end Linear

section Powers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- For `γ > 0`, the power `s ↦ s^γ` belongs to `CaputoRegular T`. -/
theorem caputoRegular_rpow {γ T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T) :
    CaputoRegular T (fun s : ℝ => s ^ γ) := by
  apply CaputoRegular.of_norm_deriv_le hT hγ (C := γ)
  · exact (Real.continuous_rpow_const hγ.le).continuousOn
  · intro s hs
    exact (Real.contDiffAt_rpow_const_of_ne hs.1.ne').contDiffWithinAt
  · intro s hs
    rw [(Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).deriv, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hγ.le (rpow_nonneg hs.1.le _))]

/-- **Caputo derivative of a power.** For `α < 1`, `γ > 0` and `t > 0`,
`ᶜDᵅ(s^γ)(t) = Γ(γ + 1)/Γ(γ + 1 - α) t^{γ-α}`. -/
theorem caputoDeriv_rpow {α γ t : ℝ} (hα1 : α < 1) (hγ : 0 < γ) (ht : 0 < t) :
    caputoDeriv α (fun s : ℝ => s ^ γ) t = Gamma (γ + 1) / Gamma (γ + 1 - α) * t ^ (γ - α) := by
  unfold caputoDeriv
  have h1 : ∫ s in (0 : ℝ)..t, kernel (1 - α) (t - s) • deriv (fun s : ℝ => s ^ γ) s =
      ∫ s in (0 : ℝ)..t, γ * (kernel (1 - α) (t - s) * s ^ (γ - 1)) := by
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall (fun s hs => ?_)
    rw [uIoc_of_le ht.le] at hs
    rw [(Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).deriv, smul_eq_mul]
    ring
  rw [h1, intervalIntegral.integral_const_mul,
    integral_kernel_mul_rpow (by linarith : 0 < 1 - α) (by linarith : -1 < γ - 1) ht]
  rw [show γ - 1 + 1 = γ by ring, show 1 - α + (γ - 1) + 1 = γ + 1 - α by ring,
    show 1 - α + (γ - 1) = γ - α by ring, Real.Gamma_add_one hγ.ne']
  ring

omit [CompleteSpace E] in
/-- On `[0, ∞)`, a polynomial in `x = s^α/λ` without constant term is a combination of the powers
`s^{(k+1)α}`. -/
theorem eqOn_sum_pow_rpow (α lam : ℝ) (n : ℕ) (c : ℕ → E) :
    EqOn (fun s => ∑ k ∈ Finset.range n, ((s ^ α / lam) ^ (k + 1)) • c k)
      (fun s => ∑ k ∈ Finset.range n,
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ((lam ^ (k + 1))⁻¹ • c k))
          (s ^ (((k : ℝ) + 1) * α))) (Ici 0) := by
  intro s hs
  apply Finset.sum_congr rfl
  intro k _
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_smul, div_pow,
    div_eq_mul_inv, ← Real.rpow_mul_natCast hs]
  congr 3
  push_cast
  ring

omit [CompleteSpace E] in
/-- A polynomial in `x = s^α/λ` without constant term belongs to `CaputoRegular T`. -/
theorem caputoRegular_sum_pow {α lam T : ℝ} (hα0 : 0 < α) (hT : 0 ≤ T) (n : ℕ) (c : ℕ → E) :
    CaputoRegular T (fun s => ∑ k ∈ Finset.range n, ((s ^ α / lam) ^ (k + 1)) • c k) := by
  refine CaputoRegular.congr hT ?_ (eqOn_sum_pow_rpow α lam n c).symm
  exact CaputoRegular.finset_sum hT _ (fun k _ =>
    (caputoRegular_rpow (mul_pos (by positivity) hα0) hT).clm_comp hT _)

/-- **The comparison function and its Caputo derivative are polynomials in `x`.** Let
`0 < α < 1`, `λ > 0` and `w(s) = ∑_{k<n} x(s)^{k+1} c_k` with `x(s) = s^α/λ`, so that
`w(0) = 0`. Then, for `t > 0`,
`ᶜDᵅ w(t) = ∑_{k<n} Γ(1 + (k+1)α)/(λ Γ(1 + kα)) x(t)^k c_k`.
Appendix C uses `α = 3/4` and `λ = 10`. -/
theorem caputoDeriv_sum_pow {α lam t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (ht : 0 < t) (n : ℕ) (c : ℕ → E) :
    caputoDeriv α (fun s => ∑ k ∈ Finset.range n, ((s ^ α / lam) ^ (k + 1)) • c k) t =
      ∑ k ∈ Finset.range n,
        (Gamma (1 + (k + 1) * α) / (lam * Gamma (1 + k * α)) * (t ^ α / lam) ^ k) • c k := by
  rw [caputoDeriv_congr ((eqOn_sum_pow_rpow α lam n c).mono Ioi_subset_Ici_self) ht.le]
  have hγ : ∀ k : ℕ, 0 < ((k : ℝ) + 1) * α := fun k => mul_pos (by positivity) hα0
  rw [caputoDeriv_finset_sum hα1 _ (fun k _ =>
    (caputoRegular_rpow (hγ k) ht.le).clm_comp ht.le _) ht le_rfl]
  apply Finset.sum_congr rfl
  intro k _
  rw [caputoDeriv_clm_comp hα1 _ (caputoRegular_rpow (hγ k) ht.le) ht le_rfl,
    caputoDeriv_rpow hα1 (hγ k) ht, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_smul]
  congr 1
  have hpow : t ^ (((k : ℝ) + 1) * α - α) = (t ^ α) ^ k := by
    rw [← Real.rpow_mul_natCast ht.le]; congr 1; ring
  rw [hpow, show ((k : ℝ) + 1) * α + 1 - α = 1 + k * α by ring,
    show ((k : ℝ) + 1) * α + 1 = 1 + (k + 1) * α by ring, div_pow, pow_succ]
  have hΓ : 0 < Gamma (1 + k * α) := Gamma_pos_of_pos (by positivity)
  field_simp

end Powers

section Riccati

open ComplexConjugate

/-- **Extremum principle along a direction.** Let `u` be a complex function of the class
`CaputoRegular T`, let `0 < t ≤ T` and `η ∈ ℂ`. If `Re(η̄ u(s)) ≤ Re(η̄ u(t))` for each
`s ∈ [0, t]`, then `Re(η̄ ᶜDᵅ u(t)) ≥ 0`. This applies `caputoDeriv_nonneg_of_isMaxOn` to the
real function `s ↦ Re(η̄ u(s))`. -/
theorem re_conj_mul_caputoDeriv_nonneg {α T t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {u : ℝ → ℂ}
    (hu : CaputoRegular T u) (ht0 : 0 < t) (htT : t ≤ T) (η : ℂ)
    (hmax : ∀ s ∈ Icc 0 t, (conj η * u s).re ≤ (conj η * u t).re) :
    0 ≤ (conj η * caputoDeriv α u t).re := by
  set L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj η)) with hL
  have hLapply : ∀ z, L z = (conj η * z).re := fun z => by simp [hL]
  have hv := hu.clm_comp (ht0.le.trans htT) L
  have hnn := caputoDeriv_nonneg_of_isMaxOn hα0 hα1 hv ht0 htT (fun s hs => by
    show L (u s) ≤ L (u t)
    rw [hLapply, hLapply]
    exact hmax s hs)
  rw [caputoDeriv_clm_comp hα1 L hu ht0 htT, hLapply] at hnn
  exact hnn

/-- The Riccati nonlinearity `f(u) = a + b u + c u²` with `a, b ∈ ℂ` and `c ∈ ℝ`. -/
def riccati (a b : ℂ) (c : ℝ) (x : ℂ) : ℂ := a + b * x + c * x ^ 2

/-- **Damping inequality (C.1).** Let `c ≥ 0`. For `x, y` in the closed unit disk,
`Re(conj(x - y) (f(x) - f(y))) ≤ -μ |x - y|²` with `μ = -Re b - 2c`. It follows from
`f(x) - f(y) = (b + c(x + y))(x - y)` and `Re(x + y) ≤ 2`. -/
theorem re_conj_sub_mul_riccati_sub_le {a b : ℂ} {c : ℝ} (hc : 0 ≤ c) {x y : ℂ} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) :
    (conj (x - y) * (riccati a b c x - riccati a b c y)).re ≤ -(-b.re - 2 * c) * ‖x - y‖ ^ 2 := by
  have key : conj (x - y) * (riccati a b c x - riccati a b c y) =
      (b + c * (x + y)) * ((‖x - y‖ ^ 2 : ℝ) : ℂ) := by
    rw [show riccati a b c x - riccati a b c y = (b + c * (x + y)) * (x - y) by
      unfold riccati; ring]
    rw [Complex.ofReal_pow, ← Complex.conj_mul' (x - y)]
    ring
  have hre : (x + y).re ≤ 2 := by
    have := Complex.re_le_norm (x + y)
    have := norm_add_le x y
    linarith
  rw [key, Complex.re_mul_ofReal, Complex.add_re, Complex.re_ofReal_mul]
  have : b.re + c * (x + y).re ≤ b.re + 2 * c := by nlinarith
  nlinarith [sq_nonneg ‖x - y‖]

/-- On the unit circle, `Re(η̄ f(η)) ≤ |a| + Re b + c` when `c ≥ 0`. -/
theorem re_conj_mul_riccati_le {a b : ℂ} {c : ℝ} (hc : 0 ≤ c) {η : ℂ} (hη : ‖η‖ = 1) :
    (conj η * riccati a b c η).re ≤ ‖a‖ + b.re + c := by
  have hηη : conj η * η = 1 := by rw [Complex.conj_mul', hη]; simp
  have key : conj η * riccati a b c η = conj η * a + b + c * η := by
    unfold riccati
    linear_combination (b + c * η) * hηη
  rw [key, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul]
  have h1 : (conj η * a).re ≤ ‖a‖ := by
    have := Complex.re_le_norm (conj η * a)
    rwa [norm_mul, Complex.norm_conj, hη, one_mul] at this
  have h2 : η.re ≤ 1 := hη ▸ Complex.re_le_norm η
  nlinarith

/-- **A priori bound.** Let `0 < α < 1`, `c ≥ 0` and `|a| + Re b + c < 0`. If `u` belongs to
`CaputoRegular T`, `u(0) = 0` and `ᶜDᵅ u = f(u)` on `(0, T]`, then `|u(t)| < 1` on `[0, T]`.

Suppose not and let `t_*` be the first time with `|u(t_*)| ≥ 1`. Then `|u(t_*)| = 1`, and with
`η = u(t_*)` the function `Re(η̄ u)` attains its maximum over `[0, t_*]` at `t_*`. The extremum
principle gives `Re(η̄ f(η)) ≥ 0`, which contradicts `Re(η̄ f(η)) ≤ |a| + Re b + c < 0`. -/
theorem norm_lt_one_of_caputo_riccati {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {a b : ℂ} {c : ℝ}
    (hc : 0 ≤ c) (habc : ‖a‖ + b.re + c < 0) {u : ℝ → ℂ} (hu : CaputoRegular T u)
    (hu0 : u 0 = 0) (heq : ∀ t ∈ Ioc 0 T, caputoDeriv α u t = riccati a b c (u t)) :
    ∀ t ∈ Icc 0 T, ‖u t‖ < 1 := by
  by_contra hcon
  simp only [not_forall, not_lt] at hcon
  obtain ⟨t1, ht1, ht1n⟩ := hcon
  set S : Set ℝ := Icc 0 T ∩ (fun t => ‖u t‖) ⁻¹' Ici 1 with hS
  have hSclosed : IsClosed S :=
    hu.continuousOn.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨t1, ht1, ht1n⟩
  have hSbdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  set ts := sInf S with hts_def
  have hts : ts ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hbefore : ∀ s ∈ Icc 0 T, s < ts → ‖u s‖ < 1 := by
    intro s hs hlt
    by_contra h
    exact (not_le.2 hlt) (csInf_le hSbdd ⟨hs, not_lt.1 h⟩)
  have hts0 : 0 < ts := by
    rcases hts.1.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 : (1 : ℝ) ≤ ‖u ts‖ := hts.2
      rw [← h, hu0, norm_zero] at h2
      linarith
  have hle1 : ‖u ts‖ ≤ 1 := by
    have hcw : ContinuousWithinAt (fun s => ‖u s‖) (Ico 0 ts) ts :=
      (hu.continuousOn ts hts.1).norm.mono (fun s hs => ⟨hs.1, hs.2.le.trans hts.1.2⟩)
    have hmem : ts ∈ closure (Ico 0 ts) := by
      rw [closure_Ico hts0.ne]; exact ⟨hts0.le, le_rfl⟩
    exact hcw.closure_le hmem continuousWithinAt_const
      (fun s hs => (hbefore s ⟨hs.1, hs.2.le.trans hts.1.2⟩ hs.2).le)
  have hη : ‖u ts‖ = 1 := le_antisymm hle1 hts.2
  set η := u ts with hη_def
  have hmax : ∀ s ∈ Icc 0 ts, (conj η * u s).re ≤ (conj η * u ts).re := by
    intro s hs
    have hηη : (conj η * u ts).re = 1 := by
      rw [← hη_def, Complex.conj_mul', hη]; simp
    have hus : ‖u s‖ ≤ 1 := by
      rcases hs.2.lt_or_eq with h | h
      · exact (hbefore s ⟨hs.1, hs.2.trans hts.1.2⟩ h).le
      · rw [h]; exact hle1
    have := Complex.re_le_norm (conj η * u s)
    rw [norm_mul, Complex.norm_conj, hη, one_mul] at this
    linarith
  have hnn := re_conj_mul_caputoDeriv_nonneg hα0 hα1 hu hts0 hts.1.2 η hmax
  rw [heq ts ⟨hts0, hts.1.2⟩] at hnn
  have := re_conj_mul_riccati_le (a := a) (b := b) hc hη
  linarith

/-- **Comparison estimate.** Let `0 < α < 1`, `T > 0`, `c ≥ 0` and `μ = -Re b - 2c > 0`. Let `u`
and `w` belong to `CaputoRegular T`, take values in the closed unit disk on `[0, T]` and vanish
at `0`. If `ᶜDᵅ u = f(u)` on `(0, T]` and `|ᶜDᵅ w - f(w)| ≤ ρ` on `(0, T]`, then
`|u(t) - w(t)| ≤ ρ/μ` on `[0, T]`.

Let `t_*` maximize `|u - w|` over `[0, T]` and `η = u(t_*) - w(t_*)`. If `η ≠ 0`, then
`t_* > 0`, `Re(η̄ (u - w))` attains its maximum over `[0, t_*]` at `t_*`, and the extremum
principle with (C.1) gives `0 ≤ -μ|η|² + |η|ρ`. -/
theorem norm_sub_le_of_caputo_riccati {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {a b : ℂ} {c : ℝ} (hc : 0 ≤ c) (hμ : 0 < -b.re - 2 * c) {u w : ℝ → ℂ}
    (hu : CaputoRegular T u) (hw : CaputoRegular T w) (hu0 : u 0 = 0) (hw0 : w 0 = 0)
    (hu1 : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ 1) (hw1 : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ 1)
    (heq : ∀ t ∈ Ioc 0 T, caputoDeriv α u t = riccati a b c (u t)) {ρ : ℝ}
    (hres : ∀ t ∈ Ioc 0 T, ‖caputoDeriv α w t - riccati a b c (w t)‖ ≤ ρ) :
    ∀ t ∈ Icc 0 T, ‖u t - w t‖ ≤ ρ / (-b.re - 2 * c) := by
  set μ := -b.re - 2 * c with hμ_def
  have he := hu.sub hT.le hw
  obtain ⟨ts, hts, hmaxn⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT.le)
    he.continuousOn.norm
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hres T ⟨hT, le_rfl⟩)
  suffices hsuff : ‖u ts - w ts‖ ≤ ρ / μ by
    intro t ht
    exact (hmaxn ht).trans hsuff
  set η := u ts - w ts with hη_def
  rcases (norm_nonneg η).lt_or_eq with hpos | hzero
  · have hts0 : 0 < ts := by
      rcases hts.1.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [hη_def, ← h, hu0, hw0, sub_self, norm_zero] at hpos
        exact lt_irrefl _ hpos
    have hmax : ∀ s ∈ Icc 0 ts, (conj η * (u s - w s)).re ≤ (conj η * (u ts - w ts)).re := by
      intro s hs
      have h1 : (conj η * (u ts - w ts)).re = ‖η‖ ^ 2 := by
        rw [← hη_def, Complex.conj_mul']; simp [← Complex.ofReal_pow]
      have h2 := Complex.re_le_norm (conj η * (u s - w s))
      rw [norm_mul, Complex.norm_conj] at h2
      have h3 : ‖u s - w s‖ ≤ ‖η‖ := hmaxn ⟨hs.1, hs.2.trans hts.2⟩
      rw [h1]
      nlinarith [norm_nonneg η]
    have hnn := re_conj_mul_caputoDeriv_nonneg hα0 hα1 he hts0 hts.2 η hmax
    rw [caputoDeriv_sub hα1 hu hw hts0 hts.2, heq ts ⟨hts0, hts.2⟩] at hnn
    set r := caputoDeriv α w ts - riccati a b c (w ts) with hr
    have hsplit : riccati a b c (u ts) - caputoDeriv α w ts =
        (riccati a b c (u ts) - riccati a b c (w ts)) - r := by rw [hr]; ring
    rw [hsplit, mul_sub, Complex.sub_re] at hnn
    have hdamp := re_conj_sub_mul_riccati_sub_le (a := a) (b := b) hc
      (hu1 ts hts) (hw1 ts hts)
    rw [← hη_def] at hdamp
    have hrbound : -(conj η * r).re ≤ ‖η‖ * ρ := by
      have := Complex.neg_re (conj η * r) ▸ Complex.re_le_norm (-(conj η * r))
      rw [norm_neg, norm_mul, Complex.norm_conj] at this
      exact this.trans (mul_le_mul_of_nonneg_left (hres ts ⟨hts0, hts.2⟩) (norm_nonneg η))
    have hfinal : μ * ‖η‖ ^ 2 ≤ ‖η‖ * ρ := by
      rw [hμ_def]; nlinarith
    rw [le_div_iff₀ hμ]
    nlinarith
  · rw [← hzero]
    exact div_nonneg hρ hμ.le

end Riccati


section Benchmark

open ComplexConjugate

/-- **The error bound of Appendix C.** Let `α = 3/4`, `T = 20`, `c ≥ 0`,
`|a| + Re b + c < 0` and `μ = -Re b - 2c = 0.9979`. Let `u` solve the Volterra form of
`ᶜDᵅ u = f(u)`, `u(0) = 0`, on `[0, 20]` and satisfy (Sol_1). Let `w` be a comparison function of
the class `CaputoRegular 20` with `w(0) = 0`, and let `R` be any function. The hypotheses
`hw_norm`, `hw_res` and `hwR` are the bounds that the paper obtains by interval arithmetic for the
Chebyshev interpolant `w` of the Padé approximant `R`, evaluated at `z = t^{3/4}`:
`|w| < 0.783`, `|ᶜDᵅ w - f(w)| < 4.46 × 10⁻¹⁸` and `|w(t) - R(t^{3/4})| < 1.1 × 10⁻³⁴`.
Then `|u(t) - R(t^{3/4})| < 4.5 × 10⁻¹⁸` on `[0, 20]`. -/
theorem riccati_reference_error {a b : ℂ} {c : ℝ} (hc : 0 ≤ c) (habc : ‖a‖ + b.re + c < 0)
    (hμ : -b.re - 2 * c = 0.9979) {u w R : ℝ → ℂ}
    (hu : IsVolterraSolution (3 / 4) 20 (fun x _ => riccati a b c x) 0 u)
    (hsol : SolutionRegularity 1 (3 / 4) 20 u) (hw : CaputoRegular 20 w) (hw0 : w 0 = 0)
    -- interval-arithmetic bounds, computed outside Lean
    (hw_norm : ∀ t ∈ Icc (0 : ℝ) 20, ‖w t‖ < 0.783)
    (hw_res : ∀ t ∈ Ioc (0 : ℝ) 20, ‖caputoDeriv (3 / 4) w t - riccati a b c (w t)‖ < 4.46e-18)
    (hwR : ∀ t ∈ Icc (0 : ℝ) 20, ‖w t - R (t ^ (3 / 4 : ℝ))‖ < 1.1e-34) :
    ∀ t ∈ Icc (0 : ℝ) 20, ‖u t - R (t ^ (3 / 4 : ℝ))‖ < 4.5e-18 := by
  have hα0 : (0 : ℝ) < 3 / 4 := by norm_num
  have hα1 : (3 / 4 : ℝ) < 1 := by norm_num
  have hT : (0 : ℝ) < 20 := by norm_num
  have hreg := caputoRegular_of_solutionRegularity hα0 hT.le hu.1 hsol
  have hu0 : u 0 = 0 := by simpa using hu.2.2 0 ⟨le_rfl, hT.le⟩
  have heq : ∀ t ∈ Ioc (0 : ℝ) 20, caputoDeriv (3 / 4) u t = riccati a b c (u t) :=
    fun t ht => caputoDeriv_eq_of_isVolterraSolution hα0 hα1 hu hsol ht
  have hu1 := norm_lt_one_of_caputo_riccati hα0 hα1 hc habc hreg hu0 heq
  have hcmp := norm_sub_le_of_caputo_riccati hα0 hα1 hT hc (by rw [hμ]; norm_num) hreg hw hu0 hw0
    (fun t ht => (hu1 t ht).le) (fun t ht => (hw_norm t ht).le.trans (by norm_num)) heq
    (ρ := 4.46e-18) (fun t ht => (hw_res t ht).le)
  intro t ht
  have h1 := hcmp t ht
  rw [hμ] at h1
  calc ‖u t - R (t ^ (3 / 4 : ℝ))‖ ≤ ‖u t - w t‖ + ‖w t - R (t ^ (3 / 4 : ℝ))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < 4.46e-18 / 0.9979 + 1.1e-34 := add_lt_add_of_le_of_lt h1 (hwR t ht)
    _ < 4.5e-18 := by norm_num

/-- The rough Heston Riccati nonlinearity (1.4),
`f(u) = -½(ξ² + iξ) + (iρνξ - κ) u + ½ν² u²`. -/
noncomputable def roughHestonRiccati (ξ κ ν ρ : ℝ) (x : ℂ) : ℂ :=
  -(1 / 2) * (ξ ^ 2 + Complex.I * ξ) + (Complex.I * ρ * ν * ξ - κ) * x + 1 / 2 * ν ^ 2 * x ^ 2

/-- (1.4) has the form `a + b u + c u²` with `a = -½(ξ² + iξ)`, `b = iρνξ - κ` and
`c = ν²/2`. -/
theorem roughHestonRiccati_eq_riccati (ξ κ ν ρ : ℝ) :
    roughHestonRiccati ξ κ ν ρ =
      riccati (-(1 / 2) * (ξ ^ 2 + Complex.I * ξ)) (Complex.I * ρ * ν * ξ - κ) (ν ^ 2 / 2) := by
  ext x
  simp only [roughHestonRiccati, riccati]
  push_cast
  ring

/-- **The error bound of Appendix C for the benchmark equation.** For (1.4) with `ξ = 1` and the
rough Heston parameters `κ = 1.15`, `ν = 0.39`, `ρ = -0.64` of Section 10, `α = 3/4` and
`T = 20`, the coefficients satisfy `|a| + Re b + c < 0` and `μ = -Re b - 2c = 0.9979`, so
`riccati_reference_error` applies: under the interval-arithmetic bounds on the comparison
function `w`, `|u(t) - R(t^{3/4})| < 4.5 × 10⁻¹⁸` on `[0, 20]`. -/
theorem roughHeston_reference_error {u w R : ℝ → ℂ}
    (hu : IsVolterraSolution (3 / 4) 20 (fun x _ => roughHestonRiccati 1 1.15 0.39 (-0.64) x) 0 u)
    (hsol : SolutionRegularity 1 (3 / 4) 20 u) (hw : CaputoRegular 20 w) (hw0 : w 0 = 0)
    -- interval-arithmetic bounds, computed outside Lean
    (hw_norm : ∀ t ∈ Icc (0 : ℝ) 20, ‖w t‖ < 0.783)
    (hw_res : ∀ t ∈ Ioc (0 : ℝ) 20,
      ‖caputoDeriv (3 / 4) w t - roughHestonRiccati 1 1.15 0.39 (-0.64) (w t)‖ < 4.46e-18)
    (hwR : ∀ t ∈ Icc (0 : ℝ) 20, ‖w t - R (t ^ (3 / 4 : ℝ))‖ < 1.1e-34) :
    ∀ t ∈ Icc (0 : ℝ) 20, ‖u t - R (t ^ (3 / 4 : ℝ))‖ < 4.5e-18 := by
  rw [roughHestonRiccati_eq_riccati] at hu hw_res
  apply riccati_reference_error _ _ _ hu hsol hw hw0 hw_norm hw_res hwR
  · positivity
  · have ha : ‖-(1 / 2 : ℂ) * ((1 : ℝ) ^ 2 + Complex.I * (1 : ℝ))‖ ≤ 1 := by
      rw [norm_mul]
      have h1 : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      have h2 : ‖((1 : ℝ) : ℂ) ^ 2 + Complex.I * ((1 : ℝ) : ℂ)‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        simp
        norm_num
      rw [h1]
      linarith
    have hb : (Complex.I * ((-0.64 : ℝ) : ℂ) * ((0.39 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) -
        ((1.15 : ℝ) : ℂ)).re = -1.15 := by simp
    rw [hb]
    norm_num at ha ⊢
    linarith
  · have hb : (Complex.I * ((-0.64 : ℝ) : ℂ) * ((0.39 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) -
        ((1.15 : ℝ) : ℂ)).re = -1.15 := by simp
    rw [hb]
    norm_num

/-- The comparison function of Appendix C, a polynomial in `x = t^{3/4}/10` without constant
term: `w(t) = ∑_{k<n} x^{k+1} c_k`. -/
noncomputable def comparisonPoly (n : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range n, ((t ^ (3 / 4 : ℝ) / 10) ^ (k + 1)) • c k

/-- The Caputo derivative of `comparisonPoly n c`, a polynomial in `x = t^{3/4}/10`:
`∑_{k<n} Γ(1 + 3(k+1)/4)/(10 Γ(1 + 3k/4)) x^k c_k` (`caputoDeriv_sum_pow`). -/
noncomputable def comparisonPolyCaputo (n : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range n, (Gamma (1 + (k + 1) * (3 / 4 : ℝ)) / (10 * Gamma (1 + k * (3 / 4 : ℝ))) *
    (t ^ (3 / 4 : ℝ) / 10) ^ k) • c k

/-- **The error bound of Appendix C with the comparison polynomial.** Let `w = comparisonPoly n c`
be a polynomial in `x = t^{3/4}/10` without constant term, as in Appendix C. Then `w` belongs to
`CaputoRegular 20`, `w(0) = 0` and `ᶜDᵅ w = comparisonPolyCaputo n c`, so the three hypotheses
below, which the paper obtains by interval arithmetic, concern explicit polynomials in `x`.
Under them, `|u(t) - R(t^{3/4})| < 4.5 × 10⁻¹⁸` on `[0, 20]` for the solution `u` of (1.4) with
`ξ = 1` and the parameters of Section 10. -/
theorem roughHeston_reference_error_of_comparisonPoly {u R : ℝ → ℂ} {n : ℕ} {c : ℕ → ℂ}
    (hu : IsVolterraSolution (3 / 4) 20 (fun x _ => roughHestonRiccati 1 1.15 0.39 (-0.64) x) 0 u)
    (hsol : SolutionRegularity 1 (3 / 4) 20 u)
    -- interval-arithmetic bounds, computed outside Lean
    (hw_norm : ∀ t ∈ Icc (0 : ℝ) 20, ‖comparisonPoly n c t‖ < 0.783)
    (hw_res : ∀ t ∈ Ioc (0 : ℝ) 20, ‖comparisonPolyCaputo n c t -
      roughHestonRiccati 1 1.15 0.39 (-0.64) (comparisonPoly n c t)‖ < 4.46e-18)
    (hwR : ∀ t ∈ Icc (0 : ℝ) 20, ‖comparisonPoly n c t - R (t ^ (3 / 4 : ℝ))‖ < 1.1e-34) :
    ∀ t ∈ Icc (0 : ℝ) 20, ‖u t - R (t ^ (3 / 4 : ℝ))‖ < 4.5e-18 := by
  have hcap : ∀ t ∈ Ioc (0 : ℝ) 20,
      caputoDeriv (3 / 4) (comparisonPoly n c) t = comparisonPolyCaputo n c t := fun t ht =>
    caputoDeriv_sum_pow (by norm_num) (by norm_num) (by norm_num) ht.1 n c
  have hw0 : comparisonPoly n c 0 = 0 := by
    simp [comparisonPoly, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
  have hw : CaputoRegular 20 (comparisonPoly n c) :=
    caputoRegular_sum_pow (by norm_num) (by norm_num) n c
  refine roughHeston_reference_error (w := comparisonPoly n c) hu hsol hw hw0 hw_norm
    (fun t ht => ?_) hwR
  rw [hcap t ht]
  exact hw_res t ht

end Benchmark

end CaputoDiffEq.RiccatiReference
