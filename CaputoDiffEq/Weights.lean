import CaputoDiffEq.Mesh

/-!
# Adams quadrature weights

The weights of Section 3 of the manuscript on a mesh `t`:

* the AB1 weight `A_{k,i} = ∫_{t_i}^{t_{i+1}} K_α(t_k - s) ds`, the mass of the
  kernel on cell `i` seen from node `k`;
* the AM2 weights `B_{k,i}` and `C_{k,i+1}`, the integrals of the two hat
  functions of cell `i` against the kernel.

We prove that the weights are nonnegative, that `B_{k,i} + C_{k,i+1} = A_{k,i}`,
that each row sums to `K_{α+1}(t_k)` (the weights integrate constants exactly),
that the new-node weight is `C_{k,k} = h_{k-1}^α / Γ(α+2)`, and the exponentially
weighted row-sum bound `∑ A_{n,i} e^{-ω(t_n - t_i)} ≤ ω^{-α}` used in the proof of
Theorem 4.3.
-/

open Real MeasureTheory intervalIntegral Set Finset

namespace CaputoDiffEq

variable {α : ℝ}

/-! ## AB1 weights -/

/-- The AB1 weight `A_{k,i} = K_{α+1}(t_k - t_i) - K_{α+1}(t_k - t_{i+1})`. -/
noncomputable def ab1Weight (α : ℝ) (t : ℕ → ℝ) (k i : ℕ) : ℝ :=
  kernelInt α (t k - t i) - kernelInt α (t k - t (i + 1))

/-- The AB1 weight is the mass of the kernel on cell `i`. -/
lemma ab1Weight_eq_integral (hα : 0 < α) (t : ℕ → ℝ) (k i : ℕ) :
    ab1Weight α t k i = ∫ s in t i..t (i + 1), kernel α (t k - s) :=
  (integral_kernel hα _ _ _).symm

namespace Mesh

variable {T : ℝ} (m : Mesh T)

lemma ab1Weight_nonneg (hα : 0 < α) {k i : ℕ} (hik : i < k) (hk : k ≤ m.N) :
    0 ≤ ab1Weight α m.t k i := by
  have h1 : 0 ≤ m.t k - m.t (i + 1) := sub_nonneg.mpr (m.t_le_t hik hk)
  have h2 : m.t k - m.t (i + 1) ≤ m.t k - m.t i := by
    linarith [m.t_le_t (Nat.le_succ i) (by omega : i + 1 ≤ m.N)]
  have := kernelInt_le_kernelInt hα h1 h2
  simp only [ab1Weight]; linarith

/-- The AB1 weights of row `k` add up to `K_{α+1}(t_k)`. -/
theorem sum_ab1Weight (hα : 0 < α) (k : ℕ) :
    ∑ i ∈ range k, ab1Weight α m.t k i = kernelInt α (m.t k) := by
  simp only [ab1Weight]
  rw [Finset.sum_range_sub' (fun i => kernelInt α (m.t k - m.t i)) k]
  simp [m.t_zero, kernelInt_zero hα]

/-- Partial row sums: `∑_{j ≤ i < k} A_{k,i} = K_{α+1}(t_k - t_j)`. -/
theorem sum_ab1Weight_Ico (hα : 0 < α) {j k : ℕ} (hjk : j ≤ k) :
    ∑ i ∈ Ico j k, ab1Weight α m.t k i = kernelInt α (m.t k - m.t j) := by
  have hpre : ∑ i ∈ range j, ab1Weight α m.t k i =
      kernelInt α (m.t k - m.t 0) - kernelInt α (m.t k - m.t j) :=
    Finset.sum_range_sub' (fun i => kernelInt α (m.t k - m.t i)) j
  have htot := m.sum_ab1Weight hα k
  rw [← Finset.sum_range_add_sum_Ico _ hjk, hpre, m.t_zero, sub_zero] at htot
  linarith

end Mesh

/-! ## AM2 weights -/

/-- `B_{k,i} = ∫_{t_i}^{t_{i+1}} (t_{i+1} - s)/h_i K_α(t_k - s) ds`: the weight of the
left node of cell `i`. -/
noncomputable def am2Left (α : ℝ) (t : ℕ → ℝ) (k i : ℕ) : ℝ :=
  ∫ s in t i..t (i + 1), (t (i + 1) - s) / (t (i + 1) - t i) * kernel α (t k - s)

/-- `C_{k,i+1} = ∫_{t_i}^{t_{i+1}} (s - t_i)/h_i K_α(t_k - s) ds`: the weight of the
right node of cell `i`. -/
noncomputable def am2Right (α : ℝ) (t : ℕ → ℝ) (k i : ℕ) : ℝ :=
  ∫ s in t i..t (i + 1), (s - t i) / (t (i + 1) - t i) * kernel α (t k - s)

/-- The AM2 weight `A^{AM2}_{k,i}` of node `i` in row `k`: `B_{k,0}` for `i = 0`,
`B_{k,i} + C_{k,i}` for `0 < i < k` and `C_{k,k}` for `i = k`. -/
noncomputable def am2Weight (α : ℝ) (t : ℕ → ℝ) (k i : ℕ) : ℝ :=
  (if i < k then am2Left α t k i else 0) + (if 0 < i then am2Right α t k (i - 1) else 0)

namespace Mesh

variable {T : ℝ} (m : Mesh T)

lemma intervalIntegrable_hat_kernel (hα : 0 < α) (k i : ℕ) (c : ℝ) :
    IntervalIntegrable (fun s => (c - s) / (m.t (i + 1) - m.t i) * kernel α (m.t k - s))
      volume (m.t i) (m.t (i + 1)) :=
  (intervalIntegrable_kernel hα _ _ _).continuousOn_mul
    ((continuousOn_const.sub continuousOn_id).div_const _)

lemma intervalIntegrable_hat_kernel' (hα : 0 < α) (k i : ℕ) (c : ℝ) :
    IntervalIntegrable (fun s => (s - c) / (m.t (i + 1) - m.t i) * kernel α (m.t k - s))
      volume (m.t i) (m.t (i + 1)) :=
  (intervalIntegrable_kernel hα _ _ _).continuousOn_mul
    ((continuousOn_id.sub continuousOn_const).div_const _)

/-- The two hat functions of a cell add up to one, so `B_{k,i} + C_{k,i+1} = A_{k,i}`. -/
theorem am2Left_add_am2Right (hα : 0 < α) {i : ℕ} (hi : i < m.N) (k : ℕ) :
    am2Left α m.t k i + am2Right α m.t k i = ab1Weight α m.t k i := by
  have hh : m.t (i + 1) - m.t i ≠ 0 := (m.h_pos hi).ne'
  rw [am2Left, am2Right, ← intervalIntegral.integral_add
    (m.intervalIntegrable_hat_kernel hα k i _) (m.intervalIntegrable_hat_kernel' hα k i _),
    ab1Weight_eq_integral hα]
  apply intervalIntegral.integral_congr
  intro s _
  simp only
  field_simp
  ring

lemma am2Left_nonneg (hα : 0 < α) {k i : ℕ} (hik : i < k) (hk : k ≤ m.N) :
    0 ≤ am2Left α m.t k i := by
  have hi1 : m.t i ≤ m.t (i + 1) := (m.lt_succ i (by omega)).le
  apply intervalIntegral.integral_nonneg hi1
  intro s hs
  have hh : 0 < m.t (i + 1) - m.t i := m.h_pos (by omega)
  have hk1 : m.t (i + 1) ≤ m.t k := m.t_le_t hik hk
  exact mul_nonneg (div_nonneg (by linarith [hs.2]) hh.le)
    (kernel_nonneg hα (by linarith [hs.2]))

lemma am2Right_nonneg (hα : 0 < α) {k i : ℕ} (hik : i < k) (hk : k ≤ m.N) :
    0 ≤ am2Right α m.t k i := by
  have hi1 : m.t i ≤ m.t (i + 1) := (m.lt_succ i (by omega)).le
  apply intervalIntegral.integral_nonneg hi1
  intro s hs
  have hh : 0 < m.t (i + 1) - m.t i := m.h_pos (by omega)
  have hk1 : m.t (i + 1) ≤ m.t k := m.t_le_t hik hk
  exact mul_nonneg (div_nonneg (by linarith [hs.1]) hh.le)
    (kernel_nonneg hα (by linarith [hs.2]))

lemma am2Weight_nonneg (hα : 0 < α) {k i : ℕ} (hik : i ≤ k) (hk : k ≤ m.N) :
    0 ≤ am2Weight α m.t k i := by
  unfold am2Weight
  apply add_nonneg
  · split_ifs with h
    · exact m.am2Left_nonneg hα h hk
    · exact le_rfl
  · split_ifs with h
    · exact m.am2Right_nonneg hα (by omega) hk
    · exact le_rfl

/-- The AM2 weights of row `k` (nodes `0, …, k`) add up to `K_{α+1}(t_k)`. -/
theorem sum_am2Weight (hα : 0 < α) {k : ℕ} (hk : k ≤ m.N) :
    ∑ i ∈ range (k + 1), am2Weight α m.t k i = kernelInt α (m.t k) := by
  have hsplit : ∀ i ∈ range (k + 1), am2Weight α m.t k i =
      (if i < k then am2Left α m.t k i else 0) +
        (if 0 < i then am2Right α m.t k (i - 1) else 0) := fun i _ => rfl
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hL : ∑ i ∈ range (k + 1), (if i < k then am2Left α m.t k i else 0) =
      ∑ i ∈ range k, am2Left α m.t k i := by
    rw [Finset.sum_range_succ]
    simp only [lt_irrefl, ite_false, add_zero]
    exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])
  have hR : ∑ i ∈ range (k + 1), (if 0 < i then am2Right α m.t k (i - 1) else 0) =
      ∑ i ∈ range k, am2Right α m.t k i := by
    rw [Finset.sum_range_succ']
    simp only [lt_irrefl, ite_false, add_zero]
    exact Finset.sum_congr rfl (fun i _ => by simp)
  rw [hL, hR, ← Finset.sum_add_distrib, ← m.sum_ab1Weight hα k]
  exact Finset.sum_congr rfl (fun i hi =>
    m.am2Left_add_am2Right hα (by have := Finset.mem_range.mp hi; omega) k)

/-- The right hat function of `[a, b]` integrated against `K_α(b - s)` gives
`(b - a)^α / Γ(α + 2)`. -/
lemma integral_hat_right (hα : 0 < α) {a b : ℝ} (hab : a < b) :
    ∫ s in a..b, (s - a) / (b - a) * kernel α (b - s) = (b - a) ^ α / Gamma (α + 2) := by
  have hh : 0 < b - a := sub_pos.mpr hab
  have hΓ : Gamma α ≠ 0 := (Gamma_pos_of_pos hα).ne'
  have hG2 : Gamma (α + 2) = (α + 1) * (α * Gamma α) := by
    rw [show α + 2 = (α + 1) + 1 by ring, Gamma_add_one (by linarith), Gamma_add_one hα.ne']
  -- Substitute `x = b - s`.
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ => ((b - a) - x) / (b - a) * (x ^ (α - 1) / Gamma α)) b (a := a) (b := b)
  simp only [sub_self] at hsub
  have hlhs : ∫ s in a..b, (s - a) / (b - a) * kernel α (b - s) =
      ∫ s in a..b, ((b - a) - (b - s)) / (b - a) * ((b - s) ^ (α - 1) / Gamma α) := by
    apply intervalIntegral.integral_congr
    intro s _
    simp only [kernel]
    ring
  rw [hlhs, hsub]
  -- Split the integrand into two powers of `x`.
  have hpt : EqOn (fun x : ℝ => ((b - a) - x) / (b - a) * (x ^ (α - 1) / Gamma α))
      (fun x => (1 / ((b - a) * Gamma α)) * ((b - a) * x ^ (α - 1) - x ^ α)) (uIcc 0 (b - a)) := by
    intro x hx
    have hx0 : 0 ≤ x := by
      rcases Set.mem_uIcc.mp hx with h | h <;> linarith [h.1, h.2]
    have hxα : x ^ α = x ^ (α - 1) * x := by
      rw [← rpow_add_one' hx0 (by linarith : α - 1 + 1 ≠ 0)]; ring_nf
    simp only
    rw [hxα]
    field_simp
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (α - 1)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntervalIntegrable (fun x : ℝ => x ^ α) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (h1.const_mul _) h2, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
    show α - 1 + 1 = α by ring, zero_rpow hα.ne', zero_rpow (by linarith : α + 1 ≠ 0),
    rpow_add_one hh.ne' α, hG2]
  field_simp
  ring

/-- The new-node weight of AM2 is `C_{k,k} = h_{k-1}^α / Γ(α + 2)`. -/
theorem am2Right_diag (hα : 0 < α) {i : ℕ} (hi : i < m.N) :
    am2Right α m.t (i + 1) i = m.h i ^ α / Gamma (α + 2) :=
  integral_hat_right hα (m.lt_succ i hi)

/-! ## The exponentially weighted row sum -/

/-- `∫₀ᵗ K_α(r) e^{-ωr} dr ≤ ω^{-α}`, from the Laplace transform of `r^(α-1)`. -/
lemma integral_kernel_exp_le (hα : 0 < α) {ω : ℝ} (hω : 0 < ω) {t : ℝ} (ht : 0 ≤ t) :
    ∫ r in (0 : ℝ)..t, kernel α r * exp (-(ω * r)) ≤ ω ^ (-α) := by
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα
  -- The Laplace transform of `r^(α-1)` converges for `ω > 0`.
  have hint : IntegrableOn (fun r : ℝ => r ^ (α - 1) * exp (-(ω * r))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := α - 1) (by linarith) (by norm_num) hω).congr_fun
      (fun r _ => by simp [rpow_one, neg_mul]) measurableSet_Ioi
  have hle : ∫ r in (0 : ℝ)..t, r ^ (α - 1) * exp (-(ω * r)) ≤
      ∫ r in Ioi 0, r ^ (α - 1) * exp (-(ω * r)) := by
    rw [intervalIntegral.integral_of_le ht]
    apply setIntegral_mono_set hint
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (rpow_nonneg (le_of_lt hr) _) (exp_pos _).le
    · exact Filter.Eventually.of_forall (fun x hx => Set.Ioc_subset_Ioi_self hx)
  have hval := integral_rpow_mul_exp_neg_mul_Ioi hα hω
  have heq : ∫ r in (0 : ℝ)..t, kernel α r * exp (-(ω * r)) =
      (∫ r in (0 : ℝ)..t, r ^ (α - 1) * exp (-(ω * r))) / Gamma α := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [kernel]; ring
  rw [heq, div_le_iff₀ hΓ]
  calc (∫ r in (0 : ℝ)..t, r ^ (α - 1) * exp (-(ω * r))) ≤ (1 / ω) ^ α * Gamma α := hle.trans_eq hval
    _ = ω ^ (-α) * Gamma α := by rw [one_div, inv_rpow hω.le, rpow_neg hω.le]

/-- The exponentially weighted AB1 row sum: `∑_{i<n} A_{n,i} e^{-ω(t_n - t_i)} ≤ ω^{-α}`
(inequality (4.3) of the manuscript). -/
theorem sum_ab1Weight_exp_le (hα : 0 < α) {ω : ℝ} (hω : 0 < ω) {n : ℕ} (hn : n ≤ m.N) :
    ∑ i ∈ range n, ab1Weight α m.t n i * exp (-(ω * (m.t n - m.t i))) ≤ ω ^ (-α) := by
  -- Each term is bounded by the integral of `K_α(t_n - s) e^{-ω(t_n - s)}` over cell `i`.
  have hcell : ∀ i ∈ range n, ab1Weight α m.t n i * exp (-(ω * (m.t n - m.t i))) ≤
      ∫ s in m.t i..m.t (i + 1), kernel α (m.t n - s) * exp (-(ω * (m.t n - s))) := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    have hle : m.t i ≤ m.t (i + 1) := (m.lt_succ i (by omega)).le
    rw [ab1Weight_eq_integral hα, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on hle
    · exact (intervalIntegrable_kernel hα _ _ _).mul_const _
    · exact (intervalIntegrable_kernel hα _ _ _).mul_continuousOn
        (by fun_prop)
    · intro s hs
      have hsn : s ≤ m.t n := hs.2.trans (m.t_le_t hi' hn)
      apply mul_le_mul_of_nonneg_left _ (kernel_nonneg hα (by linarith))
      apply exp_le_exp.mpr
      have : ω * (m.t n - s) ≤ ω * (m.t n - m.t i) :=
        mul_le_mul_of_nonneg_left (by linarith [hs.1]) hω.le
      linarith
  refine (Finset.sum_le_sum hcell).trans ?_
  have hint : ∀ i < n, IntervalIntegrable
      (fun s => kernel α (m.t n - s) * exp (-(ω * (m.t n - s)))) volume (m.t i) (m.t (i + 1)) :=
    fun i _ => (intervalIntegrable_kernel hα _ _ _).mul_continuousOn (by fun_prop)
  rw [intervalIntegral.sum_integral_adjacent_intervals hint, m.t_zero]
  -- Substitute `r = t_n - s`.
  have := intervalIntegral.integral_comp_sub_left
    (fun r => kernel α r * exp (-(ω * r))) (m.t n) (a := 0) (b := m.t n)
  simp only [sub_zero, sub_self] at this
  rw [this]
  exact integral_kernel_exp_le hα hω (m.t_nonneg hn)

end Mesh

end CaputoDiffEq
