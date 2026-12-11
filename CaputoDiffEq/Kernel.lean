import Mathlib

/-!
# The fractional kernel

The Caputo problem `ᶜDᵅ u = f(u, t)`, `u(0) = u₀`, is equivalent to the Volterra
equation `u(t) = u₀ + ∫₀ᵗ K_α(t - s) f(u(s), s) ds` with kernel
`K_α(t) = t^(α-1)/Γ(α)` (Section 2 of the manuscript). This file defines `K_α`
and `K_{α+1}(t) = t^α/Γ(α+1)` and proves the identity
`∫_a^b K_α(T - s) ds = K_{α+1}(T - a) - K_{α+1}(T - b)`, which gives the AB1 weights
in closed form. `integral_kernel_mul_kernel` is the Beta integral `K_a * K_b = K_{a+b}`,
and `integral_kernel_mul_rpow` its form `∫₀ᵗ K_a(t - s) s^c ds = Γ(c+1)/Γ(a+c+1) t^{a+c}`.
-/

open Real MeasureTheory intervalIntegral Set

namespace CaputoDiffEq

/-- The kernel `K_α(t) = t^(α-1)/Γ(α)` of the Riemann–Liouville integral of order `α`. -/
noncomputable def kernel (α t : ℝ) : ℝ := t ^ (α - 1) / Gamma α

/-- `K_{α+1}(t) = t^α/Γ(α+1)`, the integral of `K_α` over `[0, t]`. -/
noncomputable def kernelInt (α t : ℝ) : ℝ := t ^ α / Gamma (α + 1)

variable {α : ℝ}

lemma Gamma_add_one_pos (hα : 0 < α) : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)

lemma kernelInt_zero (hα : 0 < α) : kernelInt α 0 = 0 := by
  simp [kernelInt, zero_rpow hα.ne']

lemma kernelInt_nonneg (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ kernelInt α t :=
  div_nonneg (rpow_nonneg ht _) (Gamma_add_one_pos hα).le

/-- `K_{α+1}` is nondecreasing on `[0, ∞)`. -/
lemma kernelInt_le_kernelInt (hα : 0 < α) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    kernelInt α s ≤ kernelInt α t :=
  div_le_div_of_nonneg_right (rpow_le_rpow hs hst hα.le) (Gamma_add_one_pos hα).le

lemma kernel_nonneg (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ kernel α t :=
  div_nonneg (rpow_nonneg ht _) (Gamma_pos_of_pos hα).le

lemma kernel_pos (hα : 0 < α) {t : ℝ} (ht : 0 < t) : 0 < kernel α t :=
  div_pos (rpow_pos_of_pos ht _) (Gamma_pos_of_pos hα)

/-- `s ↦ K_α(T - s)` is integrable on every interval: its singularity at `s = T`
is integrable because `α > 0`. -/
lemma intervalIntegrable_kernel (hα : 0 < α) (T a b : ℝ) :
    IntervalIntegrable (fun s => kernel α (T - s)) volume a b := by
  have h : IntervalIntegrable (fun x : ℝ => x ^ (α - 1)) volume (T - a) (T - b) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have := (h.comp_sub_left T)
  simpa [kernel, sub_sub_cancel] using this.div_const (Gamma α)

/-- The integral of the kernel over a cell,
`∫_a^b K_α(T - s) ds = K_{α+1}(T - a) - K_{α+1}(T - b)`. In the applications
`a ≤ b ≤ T`, but Mathlib's real powers make the identity hold for all `a, b`. -/
theorem integral_kernel (hα : 0 < α) (a b T : ℝ) :
    ∫ s in a..b, kernel α (T - s) = kernelInt α (T - a) - kernelInt α (T - b) := by
  have hG : Gamma (α + 1) = α * Gamma α := Gamma_add_one hα.ne'
  have hΓ : Gamma α ≠ 0 := (Gamma_pos_of_pos hα).ne'
  have key : ∫ s in a..b, (T - s) ^ (α - 1) = ((T - a) ^ α - (T - b) ^ α) / α := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (α - 1)) T,
      integral_rpow (Or.inl (by linarith))]
    simp [sub_add_cancel]
  simp only [kernel, kernelInt]
  rw [intervalIntegral.integral_div, key, hG]
  field_simp

/-- The scaled Beta integral in real form,
`∫₀ᵗ (t - s)^(a-1) s^(b-1) ds = Γ(a)Γ(b)/Γ(a+b) · t^(a+b-1)`. It is transferred from
Mathlib's complex Beta function `Complex.betaIntegral`. -/
lemma integral_sub_rpow_mul_rpow {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ (a - 1) * s ^ (b - 1) =
      Gamma a * Gamma b / Gamma (a + b) * t ^ (a + b - 1) := by
  have hC := Complex.betaIntegral_scaled (b : ℂ) (a : ℂ) ht
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa)] at hC
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hcongr : ∫ s in (0 : ℝ)..t, (((t - s) ^ (a - 1) * s ^ (b - 1) : ℝ) : ℂ) =
      ∫ s in (0 : ℝ)..t, (s : ℂ) ^ ((b : ℂ) - 1) * ((t : ℂ) - s) ^ ((a : ℂ) - 1) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.le] at hs
    simp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (sub_nonneg.mpr hs.2),
      Complex.ofReal_cpow hs.1]
    push_cast
    ring
  rw [hcongr, hC, Complex.ofReal_mul, Complex.ofReal_cpow ht.le, Complex.ofReal_div,
    Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
  push_cast
  rw [add_comm (b : ℂ) (a : ℂ)]
  ring

/-- **Convolution of kernels.** `∫₀ᵗ K_a(t - s) K_b(s) ds = K_{a+b}(t)`, the Beta integral. -/
theorem integral_kernel_mul_kernel {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, kernel a (t - s) * kernel b s = kernel (a + b) t := by
  have hΓa := Gamma_pos_of_pos ha
  have hΓb := Gamma_pos_of_pos hb
  have hΓab := Gamma_pos_of_pos (add_pos ha hb)
  have hfun : (fun s => kernel a (t - s) * kernel b s) =
      fun s => (Gamma a * Gamma b)⁻¹ * ((t - s) ^ (a - 1) * s ^ (b - 1)) := by
    funext s
    simp only [kernel]
    field_simp
  rw [hfun, intervalIntegral.integral_const_mul, integral_sub_rpow_mul_rpow ha hb ht]
  simp only [kernel]
  field_simp

/-- `∫₀ᵗ K_a(t - s) s^c ds = Γ(c+1)/Γ(a+c+1) · t^(a+c)` for `c > -1`: the case `b = c + 1`
of `integral_kernel_mul_kernel`, since `s^c = Γ(c+1) K_{c+1}(s)`. -/
theorem integral_kernel_mul_rpow {a c t : ℝ} (ha : 0 < a) (hc : -1 < c) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, kernel a (t - s) * s ^ c =
      Gamma (c + 1) / Gamma (a + c + 1) * t ^ (a + c) := by
  have hc1 : 0 < c + 1 := by linarith
  have hΓc := Gamma_pos_of_pos hc1
  have hfun : (fun s => kernel a (t - s) * s ^ c) =
      fun s => Gamma (c + 1) * (kernel a (t - s) * kernel (c + 1) s) := by
    funext s
    simp only [kernel, add_sub_cancel_right]
    field_simp
  rw [hfun, intervalIntegral.integral_const_mul, integral_kernel_mul_kernel ha hc1 ht]
  simp only [kernel]
  rw [show a + (c + 1) = a + c + 1 by ring, show a + c + 1 - 1 = a + c by ring]
  ring

end CaputoDiffEq
