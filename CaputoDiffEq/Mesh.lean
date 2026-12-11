import CaputoDiffEq.Kernel

/-!
# Meshes

A mesh `0 = t₀ < t₁ < ⋯ < t_N = T` (Section 3 of the manuscript), its steps
`hᵢ = tᵢ₊₁ - tᵢ`, and the power-graded mesh `tₙ = T (n/N)^r` of Section 6.
For the graded mesh we prove the elementary facts used in the proof of
Lemma 6.1: `h₀ = T N^(-r)`, `hᵢ ≤ T r / N` for `r ≥ 1`, and `tᵢ₊₁ ≤ 2^r tᵢ` for
`i ≥ 1`.
-/

open Real Set Finset

namespace CaputoDiffEq

/-- A mesh `0 = t₀ < t₁ < ⋯ < t_N = T`. Values of `t` beyond `N` play no role. -/
structure Mesh (T : ℝ) where
  /-- The number of intervals. -/
  N : ℕ
  /-- The nodes. -/
  t : ℕ → ℝ
  t_zero : t 0 = 0
  t_last : t N = T
  lt_succ : ∀ i < N, t i < t (i + 1)

namespace Mesh

variable {T : ℝ} (m : Mesh T)

/-- The step `hᵢ = tᵢ₊₁ - tᵢ`. -/
def h (i : ℕ) : ℝ := m.t (i + 1) - m.t i

lemma h_pos {i : ℕ} (hi : i < m.N) : 0 < m.h i := sub_pos.mpr (m.lt_succ i hi)

lemma t_le_t {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m.N) : m.t i ≤ m.t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (m.lt_succ j (by omega)).le

lemma t_lt_t {i j : ℕ} (hij : i < j) (hj : j ≤ m.N) : m.t i < m.t j :=
  (m.lt_succ i (by omega)).trans_le (m.t_le_t (by omega) hj)

lemma t_nonneg {i : ℕ} (hi : i ≤ m.N) : 0 ≤ m.t i := by
  simpa [m.t_zero] using m.t_le_t (Nat.zero_le i) hi

lemma t_le_T {i : ℕ} (hi : i ≤ m.N) : m.t i ≤ T := by
  simpa [m.t_last] using m.t_le_t hi le_rfl

include m in
lemma T_nonneg : 0 ≤ T := by simpa [m.t_last] using m.t_nonneg le_rfl

/-- The steps up to node `k` add up to `t_k`. -/
lemma sum_h (k : ℕ) : ∑ i ∈ range k, m.h i = m.t k := by
  simp only [h]
  rw [Finset.sum_range_sub (fun i => m.t i) k, m.t_zero, sub_zero]

end Mesh

/-! ## The power-graded mesh -/

/-- The power-graded mesh `tₙ = T (n/N)^r` with `N ≥ 1` intervals. -/
noncomputable def gradedMesh {T : ℝ} (hT : 0 < T) (r : ℝ) (hr : 0 < r) (N : ℕ) (hN : 0 < N) :
    Mesh T where
  N := N
  t n := T * ((n : ℝ) / N) ^ r
  t_zero := by simp [zero_rpow hr.ne']
  t_last := by
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp [div_self this]
  lt_succ i _ := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    apply mul_lt_mul_of_pos_left _ hT
    apply rpow_lt_rpow (by positivity) _ hr
    exact div_lt_div_of_pos_right (by norm_cast; omega) hNpos

namespace gradedMesh

variable {T r : ℝ} (hT : 0 < T) (hr : 0 < r) {N : ℕ} (hN : 0 < N)

/-- The first step of the graded mesh is `h₀ = T N^(-r)`. -/
lemma h_zero : (gradedMesh hT r hr N hN).h 0 = T * (N : ℝ) ^ (-r) := by
  simp [Mesh.h, gradedMesh, zero_rpow hr.ne', rpow_neg (Nat.cast_nonneg N), inv_rpow]

/-- For `r ≥ 1`, every step of the graded mesh is at most `T r / N`. -/
lemma h_le (hr1 : 1 ≤ r) {i : ℕ} (hi : i < N) :
    (gradedMesh hT r (by linarith) N hN).h i ≤ T * r / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set x : ℝ := (i : ℝ) / N
  set y : ℝ := ((i + 1 : ℕ) : ℝ) / N
  have hx : 0 ≤ x := by positivity
  have hxy : x ≤ y := by
    apply div_le_div_of_nonneg_right _ hNpos.le
    exact_mod_cast Nat.le_succ i
  have hy1 : y ≤ 1 := by
    rw [div_le_one hNpos]; exact_mod_cast hi
  have hyx : y - x = 1 / N := by
    simp only [x, y]; push_cast; field_simp; ring
  -- Mean value bound: y^r - x^r ≤ r (y - x) on [0, 1] for r ≥ 1.
  have key : y ^ r - x ^ r ≤ r * (y - x) := by
    have hconv := (convexOn_rpow hr1)
    -- The tangent line at y bounds the convex function from below at x.
    have hderiv : ∀ z ∈ Icc x y, HasDerivAt (fun w : ℝ => w ^ r) (r * z ^ (r - 1)) z := by
      intro z _
      exact hasDerivAt_rpow_const (Or.inr hr1)
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ => w ^ r)
      (fun w => r * w ^ (r - 1)) (lt_of_le_of_ne hxy (by
        intro hxy'; rw [hxy'] at hyx; simp at hyx; exact absurd hyx (by positivity)))
      ((continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith))))
      (fun z hz => hderiv z (Ioo_subset_Icc_self hz))
    have hc0 : 0 < c := lt_of_le_of_lt hx hc.1
    have hc1 : c ≤ 1 := (hc.2.le).trans hy1
    have hpow : c ^ (r - 1) ≤ 1 := rpow_le_one hc0.le hc1 (by linarith)
    have hne : y - x ≠ 0 := by rw [hyx]; positivity
    have : y ^ r - x ^ r = r * c ^ (r - 1) * (y - x) := by
      rw [hcd]; field_simp
    rw [this]
    have hyx0 : 0 ≤ y - x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hpow (by linarith : (0:ℝ) ≤ r)]
  simp only [Mesh.h, gradedMesh]
  have : T * y ^ r - T * x ^ r ≤ T * (r * (y - x)) := by
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left key hT.le
  simp only [x, y] at this hyx
  push_cast at this hyx ⊢
  rw [hyx] at this
  calc T * (((i : ℝ) + 1) / N) ^ r - T * ((i : ℝ) / N) ^ r ≤ T * (r * (1 / N)) := this
    _ = T * r / N := by ring

/-- Away from the first cell, consecutive nodes of the graded mesh satisfy
`tᵢ₊₁ ≤ 2^r tᵢ`. -/
lemma t_succ_le {i : ℕ} (hi : 1 ≤ i) :
    (gradedMesh hT r hr N hN).t (i + 1) ≤ 2 ^ r * (gradedMesh hT r hr N hN).t i := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [gradedMesh]
  have h1 : ((i + 1 : ℕ) : ℝ) / N ≤ 2 * ((i : ℝ) / N) := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hNpos.le
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    push_cast; linarith
  calc T * (((i + 1 : ℕ) : ℝ) / N) ^ r ≤ T * (2 * ((i : ℝ) / N)) ^ r := by
        apply mul_le_mul_of_nonneg_left _ hT.le
        exact rpow_le_rpow (by positivity) h1 hr.le
    _ = 2 ^ r * (T * ((i : ℝ) / N) ^ r) := by
        rw [mul_rpow (by norm_num) (by positivity)]; ring

end gradedMesh

end CaputoDiffEq
