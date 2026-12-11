import CaputoDiffEq.Weights

/-!
# Grönwall inequalities (Appendix A)

* `discrete_gronwall_split` is Lemma A.2, the discrete Grönwall inequality with a
  split history. It is proved in full.
* `fractional_gronwall` is Lemma A.1, the fractional Grönwall inequality with the
  Mittag-Leffler function. It is stated; its proof needs the convolution identity
  `K_β * K_γ = K_{β+γ}` and the convergence of the Mittag-Leffler series, which are
  not yet available here.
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
