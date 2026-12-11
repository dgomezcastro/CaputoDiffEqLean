import CaputoDiffEq.Weights

/-!
# Grönwall inequalities (Appendix A)

* `discrete_gronwall_split` is Lemma A.2, the discrete Grönwall inequality with a
  split history. It is proved in full.
* `summable_mittagLeffler` proves that the Mittag-Leffler series converges, and
  `mittagLeffler_le_mittagLeffler` that `E_α` is nondecreasing on `[0, ∞)`.
* `fractional_gronwall` is Lemma A.1, the fractional Grönwall inequality with the
  Mittag-Leffler function. It is stated only.
-/

open Real Finset

namespace CaputoDiffEq

/-- **Lemma A.2** (discrete Grönwall inequality with a split history).
Let `0 = t₀ ≤ t₁ ≤ ⋯ ≤ t_N` and `B, λ, A_{k+1,i}, U_i ≥ 0` with `U₀ ≤ B` and
`U_{k+1} ≤ B + λ ∑_{i ≤ k} A_{k+1,i} U_i` for each `k < N`. Suppose that `λξ < 1` and
that each row splits at some `ℓ ≤ k + 1` into earlier weights bounded by
`C (t_{i+1} - t_i)` and later weights of total mass at most `ξ`. Then
`U_k ≤ B/(1 - λξ) · exp(λC/(1 - λξ) · t_k)`. -/
theorem discrete_gronwall_split {N : ℕ} {t : ℕ → ℝ} (ht0 : t 0 = 0)
    (ht : ∀ i < N, t i ≤ t (i + 1)) {A : ℕ → ℕ → ℝ} {U : ℕ → ℝ} {B lam ξ C : ℝ}
    (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hA : ∀ k i, 0 ≤ A k i) (hU : ∀ i, 0 ≤ U i)
    (hU0 : U 0 ≤ B)
    (hrec : ∀ k < N, U (k + 1) ≤ B + lam * ∑ i ∈ range (k + 1), A (k + 1) i * U i)
    (hξ : 0 ≤ ξ) (hC : 0 ≤ C) (hlamξ : lam * ξ < 1)
    (hsplit : ∀ k < N, ∃ ℓ ≤ k + 1, (∀ i < ℓ, A (k + 1) i ≤ C * (t (i + 1) - t i)) ∧
      ∑ i ∈ Ico ℓ (k + 1), A (k + 1) i ≤ ξ) :
    ∀ k ≤ N, U k ≤ B / (1 - lam * ξ) * exp (lam * C / (1 - lam * ξ) * t k) := by
  set D := 1 - lam * ξ with hD
  have hDpos : 0 < D := by linarith
  have hlamξ0 : 0 ≤ lam * ξ := mul_nonneg hlam hξ
  set c := lam * C / D with hc
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg hlam hC) hDpos.le
  have hcD : c * D = lam * C := by rw [hc]; field_simp
  -- The comparison sequence `w_k = B/D ∏_{i<k} (1 + c (t_{i+1} - t_i))`.
  set w : ℕ → ℝ := fun k => B / D * ∏ i ∈ range k, (1 + c * (t (i + 1) - t i)) with hw
  have hw0 : w 0 = B / D := by simp [hw]
  have hwsucc : ∀ k, w (k + 1) = w k * (1 + c * (t (k + 1) - t k)) := by
    intro k; simp only [hw, Finset.prod_range_succ]; ring
  have hfac : ∀ i < N, 1 ≤ 1 + c * (t (i + 1) - t i) := by
    intro i hi
    have := mul_nonneg hc0 (sub_nonneg.mpr (ht i hi))
    linarith
  have hwnonneg : ∀ k ≤ N, 0 ≤ w k := by
    intro k hk
    apply mul_nonneg (div_nonneg hB hDpos.le)
    apply Finset.prod_nonneg
    intro i hi
    have := hfac i (by have := Finset.mem_range.mp hi; omega)
    linarith
  have hwmono : ∀ k < N, w k ≤ w (k + 1) := by
    intro k hk
    rw [hwsucc]
    have := hfac k hk
    have := hwnonneg k hk.le
    nlinarith
  have hwmono' : ∀ i k, i ≤ k → k ≤ N → w i ≤ w k := by
    intro i k hik hk
    induction k, hik using Nat.le_induction with
    | base => exact le_rfl
    | succ k hik ih => exact (ih (by omega)).trans (hwmono k (by omega))
  -- `D w_k = B + λ C ∑_{i<k} w_i (t_{i+1} - t_i)`.
  have hwrec : ∀ k, D * w k = B + lam * C * ∑ i ∈ range k, w i * (t (i + 1) - t i) := by
    intro k
    induction k with
    | zero => simp only [hw0, Finset.sum_range_zero, mul_zero, add_zero]; field_simp
    | succ k ih =>
      rw [hwsucc, Finset.sum_range_succ]
      have hexp : D * (w k * (1 + c * (t (k + 1) - t k))) =
          D * w k + (c * D) * (w k * (t (k + 1) - t k)) := by ring
      rw [hexp, ih, hcD]
      ring
  -- Main induction: `U_i ≤ w_i` for every `i ≤ k`.
  have main : ∀ k ≤ N, ∀ i ≤ k, U i ≤ w i := by
    intro k hk
    induction k with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      rw [hw0]
      calc U 0 ≤ B := hU0
        _ ≤ B / D := by
          rw [le_div_iff₀ hDpos]
          nlinarith
    | succ k ih =>
      intro i hi
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · exact ih (by omega) i (by omega)
      obtain rfl : i = k + 1 := by omega
      obtain ⟨ℓ, hℓ, hearly, hlate⟩ := hsplit k (by omega)
      have hUw : ∀ j ≤ k, U j ≤ w j := ih (by omega)
      -- Earlier weights.
      have hE : ∑ j ∈ range ℓ, A (k + 1) j * U j ≤
          C * ∑ j ∈ range ℓ, w j * (t (j + 1) - t j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j < ℓ := Finset.mem_range.mp hj
        have hjN : j < N := by omega
        have h1 := hearly j hj'
        have h2 := hUw j (by omega)
        have hh : 0 ≤ t (j + 1) - t j := sub_nonneg.mpr (ht j hjN)
        calc A (k + 1) j * U j ≤ (C * (t (j + 1) - t j)) * w j :=
              mul_le_mul h1 h2 (hU j) (mul_nonneg hC hh)
          _ = C * (w j * (t (j + 1) - t j)) := by ring
      -- Later weights.
      have hL : ∑ j ∈ Ico ℓ (k + 1), A (k + 1) j * U j ≤ ξ * w k := by
        calc ∑ j ∈ Ico ℓ (k + 1), A (k + 1) j * U j ≤ ∑ j ∈ Ico ℓ (k + 1), A (k + 1) j * w k := by
              apply Finset.sum_le_sum
              intro j hj
              have hj' := Finset.mem_Ico.mp hj
              exact mul_le_mul_of_nonneg_left
                ((hUw j (by omega)).trans (hwmono' j k (by omega) (by omega))) (hA _ _)
          _ = (∑ j ∈ Ico ℓ (k + 1), A (k + 1) j) * w k := by rw [Finset.sum_mul]
          _ ≤ ξ * w k := mul_le_mul_of_nonneg_right hlate (hwnonneg k (by omega))
      -- The earlier sum is part of the full sum in the recurrence for `w`.
      have hsub : ∑ j ∈ range ℓ, w j * (t (j + 1) - t j) ≤
          ∑ j ∈ range (k + 1), w j * (t (j + 1) - t j) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hℓ)
        intro j hj _
        have hj' : j < k + 1 := Finset.mem_range.mp hj
        exact mul_nonneg (hwnonneg j (by omega)) (sub_nonneg.mpr (ht j (by omega)))
      have hsplitsum := Finset.sum_range_add_sum_Ico (fun j => A (k + 1) j * U j) hℓ
      have hrecw := hwrec (k + 1)
      have hwk := hwmono k (by omega)
      have hwk0 := hwnonneg k (by omega)
      have hsum0 : 0 ≤ ∑ j ∈ range (k + 1), w j * (t (j + 1) - t j) := by
        apply Finset.sum_nonneg
        intro j hj
        have hj' : j < k + 1 := Finset.mem_range.mp hj
        exact mul_nonneg (hwnonneg j (by omega)) (sub_nonneg.mpr (ht j (by omega)))
      calc U (k + 1) ≤ B + lam * ∑ j ∈ range (k + 1), A (k + 1) j * U j := hrec k (by omega)
        _ ≤ B + lam * (C * ∑ j ∈ range ℓ, w j * (t (j + 1) - t j) + ξ * w k) := by
            rw [← hsplitsum]
            gcongr
        _ ≤ B + lam * C * ∑ j ∈ range (k + 1), w j * (t (j + 1) - t j) +
              lam * ξ * w (k + 1) := by
            have := mul_le_mul_of_nonneg_left hsub (mul_nonneg hlam hC)
            have := mul_le_mul_of_nonneg_left hwk hlamξ0
            nlinarith
        _ = w (k + 1) := by
            have : D * w (k + 1) = w (k + 1) - lam * ξ * w (k + 1) := by rw [hD]; ring
            linarith
  -- The product is bounded by an exponential.
  intro k hk
  have hprod : ∏ i ∈ range k, (1 + c * (t (i + 1) - t i)) ≤ exp (c * t k) := by
    calc ∏ i ∈ range k, (1 + c * (t (i + 1) - t i))
        ≤ ∏ i ∈ range k, exp (c * (t (i + 1) - t i)) := by
          apply Finset.prod_le_prod₀
          · intro i hi
            have := hfac i (by have := Finset.mem_range.mp hi; omega)
            linarith
          · intro i _
            linarith [add_one_le_exp (c * (t (i + 1) - t i))]
      _ = exp (c * t k) := by
          rw [← exp_sum, ← Finset.mul_sum, Finset.sum_range_sub (fun i => t i) k, ht0, sub_zero]
  calc U k ≤ w k := main k hk k le_rfl
    _ ≤ B / D * exp (c * t k) :=
        mul_le_mul_of_nonneg_left hprod (div_nonneg hB hDpos.le)

/-- The Mittag-Leffler function `E_α(z) = ∑_{j ≥ 0} z^j / Γ(1 + jα)`. -/
noncomputable def mittagLeffler (α z : ℝ) : ℝ := ∑' j : ℕ, z ^ j / Gamma (1 + j * α)

/-- For `s ≥ 1` and `y > 0`, `y^(s-1) e^(-y) ≤ Γ(s)`: restrict the Euler integral to `(y, ∞)`,
where `x^(s-1) ≥ y^(s-1)`. -/
lemma rpow_mul_exp_neg_le_Gamma {s y : ℝ} (hs : 1 ≤ s) (hy : 0 < y) :
    y ^ (s - 1) * exp (-y) ≤ Gamma s := by
  rw [Gamma_eq_integral (by linarith)]
  have hint := GammaIntegral_convergent (s := s) (by linarith)
  calc y ^ (s - 1) * exp (-y) = ∫ x in Set.Ioi y, exp (-x) * y ^ (s - 1) := by
        rw [MeasureTheory.integral_mul_const, integral_exp_neg_Ioi, mul_comm]
    _ ≤ ∫ x in Set.Ioi y, exp (-x) * x ^ (s - 1) := by
        apply MeasureTheory.setIntegral_mono_on
        · exact (integrableOn_exp_neg_Ioi y).mul_const _
        · exact hint.mono_set (Set.Ioi_subset_Ioi hy.le)
        · exact measurableSet_Ioi
        · intro x hx
          apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
          exact rpow_le_rpow hy.le (le_of_lt hx) (by linarith)
    _ ≤ ∫ x in Set.Ioi 0, exp (-x) * x ^ (s - 1) := by
        apply MeasureTheory.setIntegral_mono_set hint
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
          exact mul_nonneg (exp_pos _).le (rpow_nonneg (le_of_lt hx) _)
        · exact (Set.Ioi_subset_Ioi hy.le).eventuallySubset

/-- The Mittag-Leffler series converges for every real argument. With `y^α = |z| + 1`,
`Γ(1 + jα) ≥ (|z| + 1)^j e^(-y)`, so the terms are bounded by a geometric series. -/
theorem summable_mittagLeffler {α : ℝ} (hα : 0 < α) (z : ℝ) :
    Summable (fun j : ℕ => z ^ j / Gamma (1 + j * α)) := by
  set y : ℝ := (|z| + 1) ^ (1 / α) with hy
  have hz1 : 0 < |z| + 1 := by positivity
  have hy0 : 0 < y := rpow_pos_of_pos hz1 _
  have hyα : y ^ α = |z| + 1 := by
    rw [hy, ← rpow_mul hz1.le, one_div_mul_cancel hα.ne', rpow_one]
  set r : ℝ := |z| / (|z| + 1) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one hz1]; linarith
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left (exp y)) ?_
  intro j
  have hjα : 0 ≤ (j : ℝ) * α := mul_nonneg (Nat.cast_nonneg j) hα.le
  have hΓ : 0 < Gamma (1 + j * α) := Gamma_pos_of_pos (by linarith)
  have hlow := rpow_mul_exp_neg_le_Gamma (s := 1 + j * α) (by linarith) hy0
  have hpow : y ^ (1 + j * α - 1) = (|z| + 1) ^ j := by
    rw [add_sub_cancel_left, mul_comm, rpow_mul hy0.le, hyα, rpow_natCast]
  rw [hpow] at hlow
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg hΓ.le, div_le_iff₀ hΓ]
  calc |z| ^ j = exp y * r ^ j * ((|z| + 1) ^ j * exp (-y)) := by
        rw [hr, div_pow, exp_neg]
        field_simp
    _ ≤ exp y * r ^ j * Gamma (1 + j * α) := by gcongr

/-- The Mittag-Leffler function is nondecreasing on `[0, ∞)`: compare the two series term by
term, using `summable_mittagLeffler`. -/
theorem mittagLeffler_le_mittagLeffler {α : ℝ} (hα : 0 < α) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    mittagLeffler α x ≤ mittagLeffler α y := by
  refine Summable.tsum_le_tsum (fun j => ?_) (summable_mittagLeffler hα x)
    (summable_mittagLeffler hα y)
  have hΓ : 0 < Gamma (1 + j * α) :=
    Gamma_pos_of_pos (by have := mul_nonneg (Nat.cast_nonneg j) hα.le; linarith)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy j) hΓ.le

/-- **Lemma A.1** (fractional Grönwall inequality). If `0 ≤ u` is continuous,
`a, g ≥ 0` are bounded and nondecreasing and
`u(t) ≤ a(t) + g(t) ∫₀ᵗ u(s) K_α(t - s) ds` on `[0, T]`, then
`u(t) ≤ a(t) E_α(g(t) t^α)`.

Stated only: the proof iterates the inequality using `K_β * K_γ = K_{β+γ}`. -/
theorem fractional_gronwall {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {u a g : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T)) (hu0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ u t)
    (ha : MonotoneOn a (Set.Icc 0 T)) (ha0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ a t)
    (hg : MonotoneOn g (Set.Icc 0 T)) (hg0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t)
    (h : ∀ t ∈ Set.Icc 0 T, u t ≤ a t + g t * ∫ s in (0 : ℝ)..t, u s * kernel α (t - s)) :
    ∀ t ∈ Set.Icc 0 T, u t ≤ a t * mittagLeffler α (g t * t ^ α) := by
  sorry

end CaputoDiffEq
