import Mathlib

/-!
# The fractional kernel

The Caputo problem `ᶜDᵅ u = f(u, t)`, `u(0) = u₀`, is equivalent to the Volterra
equation `u(t) = u₀ + ∫₀ᵗ K_α(t - s) f(u(s), s) ds` with kernel
`K_α(t) = t^(α-1)/Γ(α)` (Section 2 of the manuscript). This file defines `K_α`
and `K_{α+1}(t) = t^α/Γ(α+1)` and proves the identity
`∫_a^b K_α(T - s) ds = K_{α+1}(T - a) - K_{α+1}(T - b)`, which gives the AB1 weights
in closed form.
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

end CaputoDiffEq
