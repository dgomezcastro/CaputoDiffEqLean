import CaputoDiffEq.Graded
import CaputoDiffEq.StabilityConstants

set_option autoImplicit false

/-!
# Lemma 6.1 for systems

The manuscript states Lemma 6.1 (maximum nodal error on the graded mesh `t_n = T (n/N)^r`)
for states in `ℝ^d`. `CaputoDiffEq/Graded.lean` proves it for scalar equations
(`graded_rates_ab1`, `graded_rates_am2`, `graded_rates_pc`). This file proves it for states
in a complete real normed space `E`, which covers `ℝ^d` with any norm, under the hypotheses
of the scalar theorems with `‖·‖` in place of `|·|`.

* `graded_rates_ab1_system`, `graded_rates_am2_system` and `graded_rates_pc_system` are
  **Lemma 6.1** for AB1, AM2 and the AB1–AM2 predictor–corrector: for all sufficiently large
  `N`, the maximum nodal error is at most `C N^{-min(r(α + σ), p)}` with `p = 1, 2, 1 + α`.
  The constants `C` and `N₀` are chosen before the space `E`, so they depend only on
  `T, r, α, σ, L` and the `C_j`, as the lemma states, and not on the dimension.
* `graded_rates_ab1_scalar`, `graded_rates_am2_scalar` and `graded_rates_pc_scalar` have the
  statements of the three scalar theorems and follow from the case `E = ℝ`.

The proof follows the scalar one. The following parts change.

* Hölder bounds for the forcing `g(t) = f(u(t), t)`. The scalar proofs compare `g` with a
  real bound through monotonicity. `norm_sub_zero_le_of_deriv_rpow_bound` and
  `norm_sub_le_of_deriv_rpow_bound` take a functional `ℓ` with `‖ℓ‖ ≤ 1` and
  `ℓ(g(s) - g(a)) = ‖g(s) - g(a)‖`, and apply the scalar bounds to `ℓ ∘ g`. The library
  already states the consistency bounds (Lemmas 3.1 and 3.4) for `E`, and the graded mesh
  bounds and the convolution with the kernel involve only real numbers, so they are reused
  unchanged in `norm_ab1Residual_graded_le` and `norm_am2Residual_graded_le`.
* The predictor–corrector. The scalar proof extends each `f(·, t)` from `D` to a Lipschitz
  function on `ℝ` (McShane), so that the exact-data predictor `V^P_n[u] = u(t_n) + R^{AB1}_n`
  of (3.11) need not lie in `D`. A Lipschitz map from a subset of a normed space into `E`
  need not extend with the same constant, so this step is replaced.
  `pc_error_le_of_defects` compares the computed values with `W_n = u(t_n)` directly: the
  corrector compares `f(V^P_n[U], t_n)` with `f(u(t_n), t_n)`, and `‖V^P_n[U] - u(t_n)‖` is at
  most the difference of the AB1 histories plus `‖R^{AB1}_n‖`. This gives the error
  recursion of the proof of Theorem 4.3 with the right-hand side of (3.11),
  `‖R^{AM2}_n‖ + L h_{n-1}^α ‖R^{AB1}_n‖ / Γ(α + 2)`, in place of the residual. The
  exact-data predictor is never evaluated. `le_pcStabilityConstant_mul` solves the
  recursion with the mesh-independent constant of `pc_zeroStable`.
* The AM2 stability constant. The scalar proof uses `am2_zeroStable`, whose constant is
  only asserted to exist once `E` is fixed. Here the constant is the explicit `4 e^{ωT}`,
  `ω = (4L)^{1/α}`, of Theorem 4.3 (`StabilityConstants.am2_zeroStable_exp`), which applies
  once `ω T r / N ≤ log 2`.

Nothing of Lemma 6.1 is left out. As in the library, (Lip) is assumed for every time `s`,
although only the nodes `t_n ∈ [0, T]` are used.
-/

open Real Set Finset

namespace CaputoDiffEq.GradedSystems

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

/-! ### Hölder bounds for vector-valued forcing -/

/-- If `g` is differentiable on `(0, T]` and `ℓ` is a continuous linear functional, then
the derivative of `ℓ ∘ g` within `(0, T]` is `ℓ` applied to the derivative of `g`. -/
lemma derivWithin_clm_comp_Ioc {g : ℝ → E} (ℓ : E →L[ℝ] ℝ)
    (hgd : DifferentiableOn ℝ g (Ioc 0 T)) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    derivWithin (fun x => ℓ (g x)) (Ioc 0 T) t = ℓ (derivWithin g (Ioc 0 T) t) :=
  (ℓ.hasFDerivAt.comp_hasDerivWithinAt t (hgd t ht).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Ioc 0 T t ht)

/-- A bound `‖g'(t)‖ ≤ B(t)` on `(0, T]` gives `|(ℓ ∘ g)'(t)| ≤ B(t)` for every functional
`ℓ` of norm at most one. -/
lemma abs_derivWithin_clm_comp_le {g : ℝ → E} (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (hgd : DifferentiableOn ℝ g (Ioc 0 T)) {B : ℝ → ℝ}
    (hbound : ∀ t ∈ Ioc 0 T, ‖derivWithin g (Ioc 0 T) t‖ ≤ B t) :
    ∀ t ∈ Ioc 0 T, |derivWithin (fun x => ℓ (g x)) (Ioc 0 T) t| ≤ B t := by
  intro t ht
  rw [derivWithin_clm_comp_Ioc ℓ hgd ht, ← Real.norm_eq_abs]
  calc ‖ℓ (derivWithin g (Ioc 0 T) t)‖ ≤ ‖ℓ‖ * ‖derivWithin g (Ioc 0 T) t‖ := ℓ.le_opNorm _
    _ ≤ 1 * B t := mul_le_mul hℓ (hbound t ht) (norm_nonneg _) zero_le_one
    _ = B t := one_mul _

/-- Vector-valued form of `abs_sub_zero_le_of_deriv_rpow_bound`: if `g : ℝ → E` is
continuous on `[0, T]`, differentiable on `(0, T]` and `‖g'(t)‖ ≤ C₁ t^(σ-1)` there, then
`‖g(s) - g(0)‖ ≤ (C₁/σ) s^σ` for `0 ≤ s ≤ T`. A norming functional reduces it to the
scalar case. -/
lemma norm_sub_zero_le_of_deriv_rpow_bound {g : ℝ → E} {σ C₁ : ℝ} (hσ : 0 < σ)
    (hg : ContinuousOn g (Icc 0 T)) (hgd : DifferentiableOn ℝ g (Ioc 0 T))
    (hbound : ∀ t ∈ Ioc 0 T, ‖derivWithin g (Ioc 0 T) t‖ ≤ C₁ * t ^ (σ - 1))
    {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) : ‖g s - g 0‖ ≤ C₁ / σ * s ^ σ := by
  obtain ⟨ℓ, hℓ1, hℓx⟩ := exists_dual_vector'' ℝ (g s - g 0)
  have key := abs_sub_zero_le_of_deriv_rpow_bound (g := fun x => ℓ (g x)) hσ
    (ℓ.continuous.comp_continuousOn hg)
    (fun x hx => ℓ.differentiableAt.comp_differentiableWithinAt x (hgd x hx))
    (abs_derivWithin_clm_comp_le ℓ hℓ1 hgd hbound) hs0 hsT
  have heq : ‖g s - g 0‖ = ℓ (g s) - ℓ (g 0) := by
    rw [← map_sub, hℓx]; rfl
  rw [heq]
  exact (le_abs_self _).trans key

/-- Vector-valued form of `abs_sub_le_of_deriv_rpow_bound`: if `g : ℝ → E` is
differentiable on `(0, T]` with `‖g'(t)‖ ≤ C₁ t^(σ-1)` there, `σ ≤ 1` and `C₁ ≥ 0`, then
`‖g(s) - g(a)‖ ≤ C₁ a^(σ-1) (s - a)` for `0 < a ≤ s ≤ T`. -/
lemma norm_sub_le_of_deriv_rpow_bound {g : ℝ → E} {σ C₁ : ℝ} (hσ1 : σ ≤ 1) (hC₁ : 0 ≤ C₁)
    (hgd : DifferentiableOn ℝ g (Ioc 0 T))
    (hbound : ∀ t ∈ Ioc 0 T, ‖derivWithin g (Ioc 0 T) t‖ ≤ C₁ * t ^ (σ - 1))
    {a s : ℝ} (ha : 0 < a) (has : a ≤ s) (hsT : s ≤ T) :
    ‖g s - g a‖ ≤ C₁ * a ^ (σ - 1) * (s - a) := by
  obtain ⟨ℓ, hℓ1, hℓx⟩ := exists_dual_vector'' ℝ (g s - g a)
  have key := abs_sub_le_of_deriv_rpow_bound (g := fun x => ℓ (g x)) hσ1 hC₁
    (fun x hx => ℓ.differentiableAt.comp_differentiableWithinAt x (hgd x hx))
    (abs_derivWithin_clm_comp_le ℓ hℓ1 hgd hbound) ha has hsT
  have heq : ‖g s - g a‖ = ℓ (g s) - ℓ (g a) := by
    rw [← map_sub, hℓx]; rfl
  rw [heq]
  exact (le_abs_self _).trans key

/-! ### Residuals on the graded mesh -/

/-- Vector-valued form of `gradedMesh.ab1Residual_le`: if `g : ℝ → E` is continuous on
`[0, T]`, differentiable on `(0, T]` and `‖g'(t)‖ ≤ C₁ t^(σ-1)` there, the AB1 residual at
each node is at most `C N^(-min(r(α+σ), 1))`, with `C` depending only on `T, r, α, σ, C₁`
and not on the space `E`. -/
lemma norm_ab1Residual_graded_le {r σ C₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hT : 0 < T) (hr : 1 ≤ r) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (hN : 0 < N) (E : Type u) [NormedAddCommGroup E]
      [NormedSpace ℝ E] [CompleteSpace E] (g u : ℝ → E) (u0 : E),
      ContinuousOn g (Icc 0 T) → DifferentiableOn ℝ g (Ioc 0 T) →
      (∀ t ∈ Ioc 0 T, ‖derivWithin g (Ioc 0 T) t‖ ≤ C₁ * t ^ (σ - 1)) →
      ∀ k ≤ N, u ((gradedMesh hT r (by linarith) N hN).t k) =
        u0 + ∫ s in (0 : ℝ)..(gradedMesh hT r (by linarith) N hN).t k,
          kernel α ((gradedMesh hT r (by linarith) N hN).t k - s) • g s →
      ‖ab1Residual α (gradedMesh hT r (by linarith) N hN).t g u0 u k‖ ≤
        C * (N : ℝ) ^ (-min (r * (α + σ)) 1) := by
  obtain ⟨Cc, hCc0, hcells⟩ :=
    gradedMesh.sum_cells_le (α := α) (σ := σ) hα0 hα1 hσ0 hT hr (p := 1) le_rfl
  have hΓ := Gamma_add_one_pos hα0
  refine ⟨C₁ / σ / Gamma (α + 1) * T ^ (α + σ) + C₁ * Cc, by positivity, ?_⟩
  intro N hN E _ _ _ g u u0 hg hgd hbound k hk hu
  set m := gradedMesh hT r (by linarith) N hN with hm
  set q := min (r * (α + σ)) 1 with hq_def
  have hNq : 0 ≤ (N : ℝ) ^ (-q) := rpow_nonneg (Nat.cast_nonneg N) _
  have hmN : m.N = N := rfl
  have hN1 : 1 ≤ m.N := hN
  have ht1T : m.t 1 ≤ T := m.t_le_T hN1
  -- The bound on each cell: Hölder on the first cell, mean value on the others.
  set M : ℕ → ℝ := fun i => if i = 0 then C₁ / σ * m.t 1 ^ σ
    else C₁ * (m.h i ^ 1 * m.t i ^ (σ - (1 : ℕ))) with hM_def
  have hM : ∀ i < k, ∀ s ∈ Icc (m.t i) (m.t (i + 1)), ‖g s - g (m.t i)‖ ≤ M i := by
    intro i hi s hs
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [hM_def, ↓reduceIte]
      rw [m.t_zero] at hs ⊢
      calc ‖g s - g 0‖ ≤ C₁ / σ * s ^ σ :=
            norm_sub_zero_le_of_deriv_rpow_bound hσ0 hg hgd hbound hs.1 (hs.2.trans ht1T)
        _ ≤ C₁ / σ * m.t 1 ^ σ :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow hs.1 hs.2 hσ0.le) (by positivity)
    · simp only [hM_def, hi0.ne', ↓reduceIte, pow_one, Nat.cast_one]
      have hti : 0 < m.t i := by simpa [m.t_zero] using m.t_lt_t hi0 (by omega : i ≤ m.N)
      have hsT : s ≤ T := hs.2.trans (m.t_le_T (by omega))
      calc ‖g s - g (m.t i)‖ ≤ C₁ * m.t i ^ (σ - 1) * (s - m.t i) :=
            norm_sub_le_of_deriv_rpow_bound hσ1 hC₁ hgd hbound hti hs.1 hsT
        _ ≤ C₁ * m.t i ^ (σ - 1) * m.h i :=
            mul_le_mul_of_nonneg_left (by simp only [Mesh.h]; linarith [hs.2]) (by positivity)
        _ = C₁ * (m.h i * m.t i ^ (σ - 1)) := by ring
  refine (ab1_consistency hα0 m hg hk hu hM).trans ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [Finset.range_zero, Finset.sum_empty]; positivity
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk0, zero_add]
  have h0 : ab1Weight α m.t k 0 * M 0 ≤
      C₁ / σ / Gamma (α + 1) * T ^ (α + σ) * (N : ℝ) ^ (-q) := by
    simp only [hM_def, ↓reduceIte]
    exact gradedMesh.ab1Weight_zero_mul_le hα0 hα1 hT hr hN hk0 hk (min_le_left _ _)
      (by positivity)
  have hrest : ∑ i ∈ Finset.Ico 1 k, ab1Weight α m.t k i * M i ≤
      C₁ * Cc * (N : ℝ) ^ (-q) := by
    have := hcells N hN k hk C₁ hC₁ M (fun i hi1 _ => by
      have hi0 : i ≠ 0 := by omega
      simp only [hM_def, hi0, ↓reduceIte]; exact le_rfl)
    rwa [Nat.cast_one] at this
  calc ab1Weight α m.t k 0 * M 0 + ∑ i ∈ Finset.Ico 1 k, ab1Weight α m.t k i * M i
      ≤ C₁ / σ / Gamma (α + 1) * T ^ (α + σ) * (N : ℝ) ^ (-q) + C₁ * Cc * (N : ℝ) ^ (-q) :=
        add_le_add h0 hrest
    _ = (C₁ / σ / Gamma (α + 1) * T ^ (α + σ) + C₁ * Cc) * (N : ℝ) ^ (-q) := by ring

/-- Vector-valued form of `gradedMesh.am2Residual_le`: if `g : ℝ → E` is continuous on
`[0, T]`, `C²` on `(0, T]` and `‖g^{(j)}(t)‖ ≤ C_j t^(σ-j)` there for `j = 1, 2`, the AM2
residual at each node `k ≥ 1` is at most `C N^(-min(r(α+σ), 2))`, with `C` depending only
on `T, r, α, σ, C₁, C₂` and not on the space `E`. -/
lemma norm_am2Residual_graded_le {r σ C₁ C₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hT : 0 < T) (hr : 1 ≤ r) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (hN : 0 < N) (E : Type u) [NormedAddCommGroup E]
      [NormedSpace ℝ E] [CompleteSpace E] (g u : ℝ → E) (u0 : E),
      ContinuousOn g (Icc 0 T) → ContDiffOn ℝ 2 g (Ioc 0 T) →
      (∀ t ∈ Ioc 0 T, ‖derivWithin g (Ioc 0 T) t‖ ≤ C₁ * t ^ (σ - 1) ∧
        ‖iteratedDerivWithin 2 g (Ioc 0 T) t‖ ≤ C₂ * t ^ (σ - 2)) →
      ∀ k, 1 ≤ k → k ≤ N → u ((gradedMesh hT r (by linarith) N hN).t k) =
        u0 + ∫ s in (0 : ℝ)..(gradedMesh hT r (by linarith) N hN).t k,
          kernel α ((gradedMesh hT r (by linarith) N hN).t k - s) • g s →
      ‖am2Residual α (gradedMesh hT r (by linarith) N hN).t g u0 u k‖ ≤
        C * (N : ℝ) ^ (-min (r * (α + σ)) 2) := by
  obtain ⟨Cc, hCc0, hcells⟩ :=
    gradedMesh.sum_cells_le (α := α) (σ := σ) hα0 hα1 hσ0 hT hr (p := 2) (by norm_num)
  have hΓ := Gamma_add_one_pos hα0
  refine ⟨2 * (C₁ / σ / Gamma (α + 1) * T ^ (α + σ)) + 1 / 8 * (C₂ * Cc), by positivity, ?_⟩
  intro N hN E _ _ _ g u u0 hg hg2 hbound k hk1 hk hu
  set m := gradedMesh hT r (by linarith) N hN with hm
  set q := min (r * (α + σ)) 2 with hq_def
  have hNq : 0 ≤ (N : ℝ) ^ (-q) := rpow_nonneg (Nat.cast_nonneg N) _
  have hmN : m.N = N := rfl
  have hN1 : 1 ≤ m.N := hN
  have ht1T : m.t 1 ≤ T := m.t_le_T hN1
  have hgd : DifferentiableOn ℝ g (Ioc 0 T) := hg2.differentiableOn (by norm_num)
  have hM0 : ∀ s ∈ Icc 0 (m.t 1), ‖g s - g 0‖ ≤ C₁ / σ * m.t 1 ^ σ := by
    intro s hs
    calc ‖g s - g 0‖ ≤ C₁ / σ * s ^ σ :=
          norm_sub_zero_le_of_deriv_rpow_bound hσ0 hg hgd (fun t ht => (hbound t ht).1) hs.1
            (hs.2.trans ht1T)
      _ ≤ C₁ / σ * m.t 1 ^ σ :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow hs.1 hs.2 hσ0.le) (by positivity)
  have hG : ∀ i, 1 ≤ i → i < k → ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      ‖iteratedDerivWithin 2 g (Ioc 0 T) s‖ ≤ C₂ * m.t i ^ (σ - 2) := by
    intro i hi1 hik s hs
    have hti : 0 < m.t i := by
      simpa [m.t_zero] using m.t_lt_t (by omega : 0 < i) (by omega : i ≤ m.N)
    have hsT : s ≤ T := hs.2.trans (m.t_le_T (by omega))
    calc ‖iteratedDerivWithin 2 g (Ioc 0 T) s‖ ≤ C₂ * s ^ (σ - 2) :=
          (hbound s ⟨hti.trans_le hs.1, hsT⟩).2
      _ ≤ C₂ * m.t i ^ (σ - 2) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hti hs.1 (by linarith)) hC₂
  refine (am2_consistency hα0 m hg hg2 hk1 hk hu (M0 := C₁ / σ * m.t 1 ^ σ) hM0
    (G := fun i => C₂ * m.t i ^ (σ - 2)) hG).trans ?_
  have h0 : ab1Weight α m.t k 0 * (C₁ / σ * m.t 1 ^ σ) ≤
      C₁ / σ / Gamma (α + 1) * T ^ (α + σ) * (N : ℝ) ^ (-q) :=
    gradedMesh.ab1Weight_zero_mul_le hα0 hα1 hT hr hN hk1 hk (min_le_left _ _) (by positivity)
  have hrest : ∑ i ∈ Finset.Ico 1 k, ab1Weight α m.t k i * m.h i ^ 2 * (C₂ * m.t i ^ (σ - 2)) ≤
      C₂ * Cc * (N : ℝ) ^ (-q) := by
    have := hcells N hN k hk C₂ hC₂ (fun i => m.h i ^ 2 * (C₂ * m.t i ^ (σ - 2)))
      (fun i _ _ => le_of_eq (by push_cast; ring))
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at this
    calc ∑ i ∈ Finset.Ico 1 k, ab1Weight α m.t k i * m.h i ^ 2 * (C₂ * m.t i ^ (σ - 2))
        = ∑ i ∈ Finset.Ico 1 k, ab1Weight α m.t k i * (m.h i ^ 2 * (C₂ * m.t i ^ (σ - 2))) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ C₂ * Cc * (N : ℝ) ^ (-q) := this
  have h0' := mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ) ≤ 2)
  have hrest' := mul_le_mul_of_nonneg_left hrest (by norm_num : (0 : ℝ) ≤ 1 / 8)
  calc 2 * ab1Weight α m.t k 0 * (C₁ / σ * m.t 1 ^ σ) +
        1 / 8 * ∑ i ∈ Finset.Ico 1 k, ab1Weight α m.t k i * m.h i ^ 2 * (C₂ * m.t i ^ (σ - 2))
      ≤ 2 * (C₁ / σ / Gamma (α + 1) * T ^ (α + σ) * (N : ℝ) ^ (-q)) +
          1 / 8 * (C₂ * Cc * (N : ℝ) ^ (-q)) := by
        rw [mul_assoc 2]; exact add_le_add h0' hrest'
    _ = (2 * (C₁ / σ / Gamma (α + 1) * T ^ (α + σ)) + 1 / 8 * (C₂ * Cc)) * (N : ℝ) ^ (-q) := by
        ring

/-! ### The predictor–corrector compared with the exact solution -/

/-- The constant `(4(1 + Q)²)^{⌊T/d⌋ + 1}` that the proof of `pc_zeroStable` gives, with
`Λ = L + L² K_{α+1}(T)`, `Q = Λ K_{α+1}(T)` and `d = (Γ(α + 1)/(2Λ))^{1/α}`, so that
`Λ K_{α+1}(d) = 1/2`. It depends only on `α`, `L` and `T`. -/
noncomputable def pcStabilityConstant (α L T : ℝ) : ℝ :=
  (4 * (1 + (L + L ^ 2 * kernelInt α T) * kernelInt α T) ^ 2) ^
    (⌊T / (Gamma (α + 1) / (2 * (L + L ^ 2 * kernelInt α T))) ^ α⁻¹⌋₊ + 1)

/-- The error recursion of the predictor–corrector. If, for each `n ≤ N`,
`e_n ≤ ε + L ∑_{i<n} A^{AM2}_{n,i} e_i + L² A^{AM2}_{n,n} ∑_{i<n} A^{AB1}_{n,i} e_i`,
then `e_n ≤ C_s ε` for each `n ≤ N`, with `C_s = pcStabilityConstant α L T`. The argument
is that of `pc_zeroStable`: bounds on the row sums and on the weights of short intervals,
followed by `discrete_gronwall_short_intervals`. -/
lemma le_pcStabilityConstant_mul (hα : 0 < α) {L : ℝ} (hL : 0 < L) (m : Mesh T)
    {e : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hrec : ∀ n ≤ m.N, e n ≤ ε + (L * ∑ i ∈ range n, am2Weight α m.t n i * e i +
      L ^ 2 * am2Weight α m.t n n * ∑ i ∈ range n, ab1Weight α m.t n i * e i)) :
    ∀ n ≤ m.N, e n ≤ pcStabilityConstant α L T * ε := by
  set K := kernelInt α T
  set Λ := L + L ^ 2 * K with hΛ
  set Q := Λ * K with hQ
  set d := (Gamma (α + 1) / (2 * Λ)) ^ α⁻¹ with hd
  have hC : pcStabilityConstant α L T = (4 * (1 + Q) ^ 2) ^ (⌊T / d⌋₊ + 1) := rfl
  have hT : 0 ≤ T := m.T_nonneg
  have hK0 : 0 ≤ K := kernelInt_nonneg hα hT
  have hΛ0 : 0 < Λ := add_pos_of_pos_of_nonneg hL (mul_nonneg (sq_nonneg L) hK0)
  have hQ0 : 0 ≤ Q := mul_nonneg hΛ0.le hK0
  have hΓ : 0 < Gamma (α + 1) := Gamma_add_one_pos hα
  have hd0 : 0 < d := rpow_pos_of_pos (div_pos hΓ (by linarith)) _
  have hKd : Λ * kernelInt α d = 1 / 2 := by
    rw [hd, kernelInt_rpow_inv hα (div_nonneg hΓ.le (by linarith))]
    field_simp
  have hKt : ∀ n ≤ m.N, kernelInt α (m.t n) ≤ K := fun n hn =>
    kernelInt_le_kernelInt hα (m.t_nonneg hn) (m.t_le_T hn)
  set w : ℕ → ℕ → ℝ := fun n i =>
    L * am2Weight α m.t n i + L ^ 2 * am2Weight α m.t n n * ab1Weight α m.t n i with hw
  have hw0 : ∀ n i, i < n → n ≤ m.N → 0 ≤ w n i := fun n i hi hn =>
    add_nonneg (mul_nonneg hL.le (m.am2Weight_nonneg hα hi.le hn))
      (mul_nonneg (mul_nonneg (sq_nonneg L) (m.am2Weight_nonneg hα le_rfl hn))
        (m.ab1Weight_nonneg hα hi hn))
  -- The weighted history splits into the corrector part and the predictor part.
  have hwsum : ∀ n (s : Finset ℕ) (x : ℕ → ℝ), ∑ i ∈ s, w n i * x i =
      L * ∑ i ∈ s, am2Weight α m.t n i * x i +
        L ^ 2 * am2Weight α m.t n n * ∑ i ∈ s, ab1Weight α m.t n i * x i := by
    intro n s x
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hw]
    ring
  have hrec' : ∀ n ≤ m.N, e n ≤ ε + ∑ i ∈ range n, w n i * e i := fun n hn => by
    rw [hwsum]; exact hrec n hn
  -- The rows sum to at most `Q`.
  have hsum : ∀ n ≤ m.N, ∑ i ∈ range n, w n i ≤ Q := by
    intro n hn
    have h1 := hwsum n (range n) (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1, m.sum_ab1Weight hα n]
    have hA := (m.sum_range_am2Weight_le hα hn).trans (hKt n hn)
    have ha := (m.am2Weight_self_le hα hn).trans (hKt n hn)
    have hk0 : 0 ≤ kernelInt α (m.t n) := kernelInt_nonneg hα (m.t_nonneg hn)
    have h2 : am2Weight α m.t n n * kernelInt α (m.t n) ≤ K * K :=
      mul_le_mul ha (hKt n hn) hk0 hK0
    calc L * ∑ i ∈ range n, am2Weight α m.t n i +
          L ^ 2 * am2Weight α m.t n n * kernelInt α (m.t n)
        = L * ∑ i ∈ range n, am2Weight α m.t n i +
          L ^ 2 * (am2Weight α m.t n n * kernelInt α (m.t n)) := by ring
      _ ≤ L * K + L ^ 2 * (K * K) :=
          add_le_add (mul_le_mul_of_nonneg_left hA hL.le)
            (mul_le_mul_of_nonneg_left h2 (sq_nonneg L))
      _ = Q := by rw [hQ, hΛ]; ring
  -- The weights of the nodes inside a short interval sum to at most `1/2`.
  have hloc : ∀ j n, j < n → n ≤ m.N → m.t n - m.t j < d →
      ∑ i ∈ Ico (j + 1) n, w n i ≤ 1 / 2 := by
    intro j n hjn hn hdjn
    have h1 := hwsum n (Ico (j + 1) n) (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1]
    have hκ0 : 0 ≤ m.t n - m.t j := sub_nonneg.mpr (m.t_le_t hjn.le hn)
    have hκ : kernelInt α (m.t n - m.t j) ≤ kernelInt α d :=
      kernelInt_le_kernelInt hα hκ0 hdjn.le
    have hA := (m.sum_am2Weight_Ico_succ_le hα hjn hn).trans hκ
    have hB : ∑ i ∈ Ico (j + 1) n, ab1Weight α m.t n i ≤ kernelInt α d := by
      rw [← m.sum_ab1Weight_Ico hα hjn.le] at hκ
      refine le_trans ?_ hκ
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl)
      intro i hi _
      exact m.ab1Weight_nonneg hα (mem_Ico.mp hi).2 hn
    have hB0 : 0 ≤ ∑ i ∈ Ico (j + 1) n, ab1Weight α m.t n i :=
      Finset.sum_nonneg fun i hi => m.ab1Weight_nonneg hα (mem_Ico.mp hi).2 hn
    have ha := (m.am2Weight_self_le hα hn).trans (hKt n hn)
    have h2 : am2Weight α m.t n n * ∑ i ∈ Ico (j + 1) n, ab1Weight α m.t n i ≤
        K * kernelInt α d := mul_le_mul ha hB hB0 hK0
    calc L * ∑ i ∈ Ico (j + 1) n, am2Weight α m.t n i +
          L ^ 2 * am2Weight α m.t n n * ∑ i ∈ Ico (j + 1) n, ab1Weight α m.t n i
        = L * ∑ i ∈ Ico (j + 1) n, am2Weight α m.t n i +
          L ^ 2 * (am2Weight α m.t n n * ∑ i ∈ Ico (j + 1) n, ab1Weight α m.t n i) := by ring
      _ ≤ L * kernelInt α d + L ^ 2 * (K * kernelInt α d) :=
          add_le_add (mul_le_mul_of_nonneg_left hA hL.le)
            (mul_le_mul_of_nonneg_left h2 (sq_nonneg L))
      _ = Λ * kernelInt α d := by rw [hΛ]; ring
      _ = 1 / 2 := hKd
  have hmain := discrete_gronwall_short_intervals (N := m.N) (t := m.t)
    (fun i k hik hk => m.t_le_t hik hk) (fun n hn => m.t_nonneg hn) hε hQ0 hw0 hrec' hsum hloc
    (⌊T / d⌋₊ + 1)
  intro n hn
  have htn : m.t n < ((⌊T / d⌋₊ + 1 : ℕ) : ℝ) * d := by
    have h1 : T / d < ⌊T / d⌋₊ + 1 := Nat.lt_floor_add_one (T / d)
    rw [div_lt_iff₀ hd0] at h1
    push_cast
    linarith [m.t_le_T hn]
  rw [hC]
  exact hmain n hn htn

/-- **Stability of the predictor–corrector against a sequence with AM2 and AB1 defects.**
Let `f(·, t)` be `L`-Lipschitz on `D`, let `U` solve the predictor–corrector scheme with
`U_n` and its predictors in `D`, and let `W_0 = u₀` and `W_n ∈ D`. If the AM2 defect
`δ_n = u₀ + ∑_{i ≤ n} A^{AM2}_{n,i} f(W_i, t_i) - W_n` and the AB1 defect
`γ_n = u₀ + ∑_{i < n} A^{AB1}_{n,i} f(W_i, t_i) - W_n` satisfy
`‖δ_n‖ + L A^{AM2}_{n,n} ‖γ_n‖ ≤ ε` for each `1 ≤ n ≤ N`, then `‖U_n - W_n‖ ≤ C_s ε` with
`C_s = pcStabilityConstant α L T`.

For the exact values `W_n = u(t_n)`, the defects are the AM2 and AB1 residuals and the
hypothesis is the right-hand side of (3.11). Unlike the route through `pc_consistency`
and `pc_zeroStable`, the exact-data predictor `W_n + γ_n` need not lie in `D`, because
`f` is evaluated only at `W_n`: the corrector compares `f(V^P_n[U], t_n)` with
`f(W_n, t_n)` and `‖V^P_n[U] - W_n‖ ≤ L ∑_{i<n} A^{AB1}_{n,i} ‖U_i - W_i‖ + ‖γ_n‖`. -/
theorem pc_error_le_of_defects (hα : 0 < α) {L : ℝ} (hL : 0 < L) (m : Mesh T)
    (f : E → ℝ → E) (u0 : E) {D : Set E}
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ L * ‖x - y‖) {U W : ℕ → E}
    (hU : IsPCSolution α m f u0 U)
    (hUD : ∀ n ≤ m.N, U n ∈ D ∧ pcPredictor α m.t f u0 U n ∈ D) (hWD : ∀ n ≤ m.N, W n ∈ D)
    (hW0 : W 0 = u0) {ε : ℝ} (hε : 0 ≤ ε)
    (hdef : ∀ n, 1 ≤ n → n ≤ m.N →
      ‖u0 + am2Sum α m.t f W n + am2Weight α m.t n n • f (W n) (m.t n) - W n‖ +
        L * am2Weight α m.t n n * ‖pcPredictor α m.t f u0 W n - W n‖ ≤ ε) :
    ∀ n ≤ m.N, ‖U n - W n‖ ≤ pcStabilityConstant α L T * ε := by
  have hUD' : ∀ n ≤ m.N, U n ∈ D := fun n hn => (hUD n hn).1
  refine le_pcStabilityConstant_mul (e := fun n => ‖U n - W n‖) hα hL m hε ?_
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp [hU.1, hW0, hε]
  set δ := u0 + am2Sum α m.t f W n + am2Weight α m.t n n • f (W n) (m.t n) - W n with hδ
  set γ := pcPredictor α m.t f u0 W n - W n with hγ
  set a := am2Weight α m.t n n with ha
  have hdiff : U n - W n = (am2Sum α m.t f U n - am2Sum α m.t f W n) +
      a • (f (pcPredictor α m.t f u0 U n) (m.t n) - f (W n) (m.t n)) + δ := by
    rw [hU.2 n hn1 hn, hδ, smul_sub]; abel
  have hA : ‖am2Sum α m.t f U n - am2Sum α m.t f W n‖ ≤
      L * ∑ i ∈ range n, am2Weight α m.t n i * ‖U i - W i‖ :=
    norm_am2Sum_sub_le hα m f hlip hUD' hWD hn
  have hP : ‖pcPredictor α m.t f u0 U n - W n‖ ≤
      L * ∑ i ∈ range n, ab1Weight α m.t n i * ‖U i - W i‖ + ‖γ‖ := by
    have hsplit : pcPredictor α m.t f u0 U n - W n =
        (ab1Sum α m.t f U n - ab1Sum α m.t f W n) + γ := by
      rw [hγ, pcPredictor, pcPredictor]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans
      (add_le_add_left (norm_ab1Sum_sub_le hα m f hlip hUD' hWD hn) _)
  have hF : ‖f (pcPredictor α m.t f u0 U n) (m.t n) - f (W n) (m.t n)‖ ≤
      L * (L * ∑ i ∈ range n, ab1Weight α m.t n i * ‖U i - W i‖ + ‖γ‖) :=
    (hlip _ (hUD n hn).2 _ (hWD n hn) _).trans (mul_le_mul_of_nonneg_left hP hL.le)
  have ha0 : 0 ≤ a := m.am2Weight_nonneg hα le_rfl hn
  have hd := hdef n hn1 hn
  calc ‖U n - W n‖
      = ‖(am2Sum α m.t f U n - am2Sum α m.t f W n) +
          a • (f (pcPredictor α m.t f u0 U n) (m.t n) - f (W n) (m.t n)) + δ‖ := by
        rw [hdiff]
    _ ≤ ‖am2Sum α m.t f U n - am2Sum α m.t f W n‖ +
          a * ‖f (pcPredictor α m.t f u0 U n) (m.t n) - f (W n) (m.t n)‖ + ‖δ‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
        rw [norm_smul, Real.norm_of_nonneg ha0]
    _ ≤ L * ∑ i ∈ range n, am2Weight α m.t n i * ‖U i - W i‖ +
          a * (L * (L * ∑ i ∈ range n, ab1Weight α m.t n i * ‖U i - W i‖ + ‖γ‖)) + ‖δ‖ :=
        add_le_add (add_le_add hA (mul_le_mul_of_nonneg_left hF ha0)) le_rfl
    _ = (‖δ‖ + L * a * ‖γ‖) + (L * ∑ i ∈ range n, am2Weight α m.t n i * ‖U i - W i‖ +
          L ^ 2 * a * ∑ i ∈ range n, ab1Weight α m.t n i * ‖U i - W i‖) := by ring
    _ ≤ ε + (L * ∑ i ∈ range n, am2Weight α m.t n i * ‖U i - W i‖ +
          L ^ 2 * a * ∑ i ∈ range n, ab1Weight α m.t n i * ‖U i - W i‖) := by linarith

/-! ### Lemma 6.1 -/

/-- **Lemma 6.1** for AB1, for systems. Let the states lie in a complete real normed space
`E`, let `f(·, t)` be `L`-Lipschitz on a set `D` containing the computed values and the
exact nodal values, and let the forcing `g(t) = f(u(t), t)` be `C¹` on `(0, T]` with
`‖g'(t)‖ ≤ C₁ t^{σ-1}` there, for some `0 < σ ≤ 1`. On the graded mesh `t_n = T (n/N)^r`,
`r ≥ 1`, the AB1 nodal error is at most `C N^{-min(r(α + σ), 1)}`. The constant `C`
depends only on `T, r, α, σ, L, C₁`; in particular it does not depend on `E`. -/
theorem graded_rates_ab1_system (hα0 : 0 < α) (hα1 : α < 1) {σ r L C₁ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hr : 1 ≤ r) (hT : 0 < T) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, ∀ hN : N₀ ≤ N, ∀ hN0 : 0 < N,
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (f : E → ℝ → E) (u0 : E) (u : ℝ → E) (D : Set E),
        IsVolterraSolution α T f u0 u →
        (∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ L * ‖x - y‖) →
        ContDiffOn ℝ 1 (fun s => f (u s) s) (Ioc 0 T) →
        (∀ t ∈ Ioc 0 T, ‖derivWithin (fun s => f (u s) s) (Ioc 0 T) t‖ ≤ C₁ * t ^ (σ - 1)) →
        (∀ n ≤ N, ab1Seq α (gradedMesh hT r (by linarith) N hN0).t f u0 n ∈ D ∧
          u ((gradedMesh hT r (by linarith) N hN0).t n) ∈ D) →
        ∀ n ≤ N, ‖ab1Seq α (gradedMesh hT r (by linarith) N hN0).t f u0 n -
            u ((gradedMesh hT r (by linarith) N hN0).t n)‖ ≤
          C * (N : ℝ) ^ (-min (r * (α + σ)) 1) := by
  obtain ⟨Cr, hCr0, hres⟩ :=
    norm_ab1Residual_graded_le.{u} (C₁ := max C₁ 0) hα0 hα1 hσ0 hσ1 hT hr (le_max_right _ _)
  have hL : 0 < max L 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨4 * exp ((4 * max L 1) ^ (1 / α) * T) * Cr, 0, ?_⟩
  intro N _ hN0 E _ _ _ f u0 u D hu hlip hg1 hbound hD
  set m := gradedMesh hT r (by linarith) N hN0 with hm
  obtain ⟨_, hg, hvol⟩ := hu
  have hlip' : ∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ max L 1 * ‖x - y‖ := fun x hx y hy s =>
    (hlip x hx y hy s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hbound' : ∀ t ∈ Ioc 0 T,
      ‖derivWithin (fun s => f (u s) s) (Ioc 0 T) t‖ ≤ max C₁ 0 * t ^ (σ - 1) := fun t ht =>
    (hbound t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg ht.1.le _))
  have hV0 : u (m.t 0) = u0 := by
    have := hvol 0 ⟨le_rfl, hT.le⟩
    simp only [intervalIntegral.integral_same, add_zero] at this
    rw [m.t_zero, this]
  have hVs : ∀ n, 1 ≤ n → n ≤ m.N → u (m.t n) =
      u0 + ab1Sum α m.t f (fun n => u (m.t n)) n +
        -ab1Residual α m.t (fun s => f (u s) s) u0 u n := by
    intro n _ _
    simp only [ab1Residual, ab1Sum]
    abel
  have hδ : ∀ n, 1 ≤ n → n ≤ m.N → ‖-ab1Residual α m.t (fun s => f (u s) s) u0 u n‖ ≤
      Cr * (N : ℝ) ^ (-min (r * (α + σ)) 1) := by
    intro n _ hn
    rw [norm_neg]
    exact hres N hN0 E _ u u0 hg (hg1.differentiableOn (by norm_num)) hbound' n hn
      (hvol _ ⟨m.t_nonneg hn, m.t_le_T hn⟩)
  have hU := ab1Seq_isAB1Solution α m f u0
  intro n hn
  have key := convergence_of_consistency (ab1_zeroStable hα0 m f u0 hL hlip')
    (V := fun n => u (m.t n)) (fun n hn => (hD n hn).1) (fun n hn => (hD n hn).2) hU.1 hV0 hU.2
    hVs hδ (by positivity) n hn
  calc _ ≤ _ := key
    _ = _ := by ring

/-- **Lemma 6.1** for AM2, for systems. Let the states lie in a complete real normed space
`E`, let `U` solve AM2 on the graded mesh `t_n = T (n/N)^r`, `r ≥ 1`, and let `f(·, t)` be
`L`-Lipschitz on a set `D` containing the values `U_n` and the exact nodal values `u(t_n)`.
Let the forcing `g(t) = f(u(t), t)` be `C²` on `(0, T]` with `‖g^{(j)}(t)‖ ≤ C_j t^{σ-j}`
there for `j = 1, 2` and some `0 < σ ≤ 1`. For all sufficiently large `N`, the AM2 nodal
error is at most `C N^{-min(r(α + σ), 2)}`. The constant `C` and the threshold `N₀` depend
only on `T, r, α, σ, L, C₁, C₂`; in particular they do not depend on `E`. Beyond the
threshold, `ω T r / N ≤ log 2` with `ω = (4 max(L, 1))^{1/α}`, so the explicit AM2 constant
`4 e^{ωT}` of Theorem 4.3 applies. -/
theorem graded_rates_am2_system (hα0 : 0 < α) (hα1 : α < 1) {σ r L C₁ C₂ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hr : 1 ≤ r) (hT : 0 < T) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, ∀ hN : N₀ ≤ N, ∀ hN0 : 0 < N,
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (f : E → ℝ → E) (u0 : E) (u : ℝ → E) (D : Set E) (U : ℕ → E),
        IsVolterraSolution α T f u0 u →
        (∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ L * ‖x - y‖) →
        ContDiffOn ℝ 2 (fun s => f (u s) s) (Ioc 0 T) →
        (∀ t ∈ Ioc 0 T, ‖derivWithin (fun s => f (u s) s) (Ioc 0 T) t‖ ≤ C₁ * t ^ (σ - 1) ∧
          ‖iteratedDerivWithin 2 (fun s => f (u s) s) (Ioc 0 T) t‖ ≤ C₂ * t ^ (σ - 2)) →
        IsAM2Solution α (gradedMesh hT r (by linarith) N hN0) f u0 U →
        (∀ n ≤ N, U n ∈ D ∧ u ((gradedMesh hT r (by linarith) N hN0).t n) ∈ D) →
        ∀ n ≤ N, ‖U n - u ((gradedMesh hT r (by linarith) N hN0).t n)‖ ≤
          C * (N : ℝ) ^ (-min (r * (α + σ)) 2) := by
  obtain ⟨Cr, hCr0, hres⟩ := norm_am2Residual_graded_le.{u} (C₁ := max C₁ 0) (C₂ := max C₂ 0)
    hα0 hα1 hσ0 hσ1 hT hr (le_max_right _ _) (le_max_right _ _)
  have hL : 0 < max L 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ω := (4 * max L 1) ^ (1 / α) with hω
  have hω0 : 0 < ω := rpow_pos_of_pos (by linarith) _
  have hlog : 0 < log 2 := log_pos one_lt_two
  refine ⟨4 * exp (ω * T) * Cr, ⌈ω * T * r / log 2⌉₊, ?_⟩
  intro N hN hN0 E _ _ _ f u0 u D U hu hlip hg2 hbound hU hD
  set m := gradedMesh hT r (by linarith) N hN0 with hm
  obtain ⟨_, hg, hvol⟩ := hu
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hlip' : ∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ max L 1 * ‖x - y‖ := fun x hx y hy s =>
    (hlip x hx y hy s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hbound' : ∀ t ∈ Ioc 0 T,
      ‖derivWithin (fun s => f (u s) s) (Ioc 0 T) t‖ ≤ max C₁ 0 * t ^ (σ - 1) ∧
        ‖iteratedDerivWithin 2 (fun s => f (u s) s) (Ioc 0 T) t‖ ≤ max C₂ 0 * t ^ (σ - 2) :=
    fun t ht => ⟨(hbound t ht).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg ht.1.le _)),
      (hbound t ht).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg ht.1.le _))⟩
  -- For `N ≥ N₀` the steps satisfy `ω h_i ≤ log 2`.
  have hsteps : ∀ i < m.N, (4 * max L 1) ^ (1 / α) * m.h i ≤ log 2 := by
    intro i hi
    have h1 : m.h i ≤ T * r / N := gradedMesh.h_le hT (by linarith) hN0 hr hi
    have h2 : ω * T * r / log 2 ≤ N := Nat.ceil_le.mp hN
    rw [div_le_iff₀ hlog] at h2
    calc ω * m.h i ≤ ω * (T * r / N) := mul_le_mul_of_nonneg_left h1 hω0.le
      _ = ω * T * r / N := by ring
      _ ≤ log 2 := by rw [div_le_iff₀ hNpos]; linarith
  have hV0 : u (m.t 0) = u0 := by
    have := hvol 0 ⟨le_rfl, hT.le⟩
    simp only [intervalIntegral.integral_same, add_zero] at this
    rw [m.t_zero, this]
  have hVs : ∀ n, 1 ≤ n → n ≤ m.N → u (m.t n) =
      u0 + (am2Sum α m.t f (fun n => u (m.t n)) n +
        am2Weight α m.t n n • f (u (m.t n)) (m.t n)) +
        -am2Residual α m.t (fun s => f (u s) s) u0 u n := by
    intro n _ _
    simp only [am2Residual, am2Sum, Finset.sum_range_succ]
    abel
  have hδ : ∀ n, 1 ≤ n → n ≤ m.N → ‖-am2Residual α m.t (fun s => f (u s) s) u0 u n‖ ≤
      Cr * (N : ℝ) ^ (-min (r * (α + σ)) 2) := by
    intro n hn1 hn
    rw [norm_neg]
    exact hres N hN0 E _ u u0 hg hg2 hbound' n hn1 hn (hvol _ ⟨m.t_nonneg hn, m.t_le_T hn⟩)
  have hUs : ∀ n, 1 ≤ n → n ≤ m.N →
      U n = u0 + (am2Sum α m.t f U n + am2Weight α m.t n n • f (U n) (m.t n)) :=
    fun n h1 h2 => (hU.2 n h1 h2).trans (add_assoc _ _ _)
  intro n hn
  have key := convergence_of_consistency
    (StabilityConstants.am2_zeroStable_exp hα0 m f u0 hL hlip' hsteps)
    (V := fun n => u (m.t n)) (fun n hn => (hD n hn).1) (fun n hn => (hD n hn).2) hU.1 hV0 hUs
    hVs hδ (by positivity) n hn
  calc _ ≤ _ := key
    _ = _ := by ring

/-- **Lemma 6.1** for the predictor–corrector, for systems. Let the states lie in a
complete real normed space `E`, and let `f(·, t)` be `L`-Lipschitz on a set `D` containing
the computed values, their predictors and the exact nodal values. Let the forcing
`g(t) = f(u(t), t)` be `C²` on `(0, T]` and satisfy `‖g^{(j)}(t)‖ ≤ C_j t^{σ-j}` there for
`j = 1, 2` and some `0 < σ ≤ 1`. On the graded mesh `t_n = T (n/N)^r`, `r ≥ 1`, the
maximum nodal error is at most `C N^{-min(r(α + σ), 1 + α)}`, with `C` depending only on
`T, r, α, σ, L, C₁, C₂`; in particular it does not depend on `E`.

The exact-data predictor need not lie in `D`: `pc_error_le_of_defects` compares the scheme
with the AM2 and AB1 residuals of the exact solution directly. -/
theorem graded_rates_pc_system (hα0 : 0 < α) (hα1 : α < 1) {σ r L C₁ C₂ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hr : 1 ≤ r) (hT : 0 < T) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, ∀ hN : N₀ ≤ N, ∀ hN0 : 0 < N,
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (f : E → ℝ → E) (u0 : E) (u : ℝ → E) (D : Set E),
        IsVolterraSolution α T f u0 u →
        (∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ L * ‖x - y‖) →
        ContDiffOn ℝ 2 (fun s => f (u s) s) (Ioc 0 T) →
        (∀ t ∈ Ioc 0 T, ‖derivWithin (fun s => f (u s) s) (Ioc 0 T) t‖ ≤ C₁ * t ^ (σ - 1) ∧
          ‖iteratedDerivWithin 2 (fun s => f (u s) s) (Ioc 0 T) t‖ ≤ C₂ * t ^ (σ - 2)) →
        (∀ n ≤ N, pcSeq α (gradedMesh hT r (by linarith) N hN0).t f u0 n ∈ D ∧
          pcPredictor α (gradedMesh hT r (by linarith) N hN0).t f u0
            (pcSeq α (gradedMesh hT r (by linarith) N hN0).t f u0) n ∈ D ∧
          u ((gradedMesh hT r (by linarith) N hN0).t n) ∈ D) →
        ∀ n ≤ N, ‖pcSeq α (gradedMesh hT r (by linarith) N hN0).t f u0 n -
            u ((gradedMesh hT r (by linarith) N hN0).t n)‖ ≤
          C * (N : ℝ) ^ (-min (r * (α + σ)) (1 + α)) := by
  obtain ⟨C1, hC10, hres1⟩ :=
    norm_ab1Residual_graded_le.{u} (C₁ := max C₁ 0) hα0 hα1 hσ0 hσ1 hT hr (le_max_right _ _)
  obtain ⟨C2, hC20, hres2⟩ := norm_am2Residual_graded_le.{u} (C₁ := max C₁ 0) (C₂ := max C₂ 0)
    hα0 hα1 hσ0 hσ1 hT hr (le_max_right _ _) (le_max_right _ _)
  have hL : 0 < max L 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  refine ⟨pcStabilityConstant α (max L 1) T *
    (C2 + max L 1 * (T * r) ^ α / Gamma (α + 2) * C1), 0, ?_⟩
  intro N _ hN0 E _ _ _ f u0 u D hu hlip hg2 hbound hD
  set m := gradedMesh hT r (by linarith) N hN0 with hm
  have hmN : m.N = N := rfl
  obtain ⟨_, hg, hvol⟩ := hu
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  set q1 := min (r * (α + σ)) 1 with hq1
  set q2 := min (r * (α + σ)) 2 with hq2
  set qp := min (r * (α + σ)) (1 + α) with hqp
  have hlip' : ∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ max L 1 * ‖x - y‖ := fun x hx y hy s =>
    (hlip x hx y hy s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hbound' : ∀ t ∈ Ioc 0 T,
      ‖derivWithin (fun s => f (u s) s) (Ioc 0 T) t‖ ≤ max C₁ 0 * t ^ (σ - 1) ∧
        ‖iteratedDerivWithin 2 (fun s => f (u s) s) (Ioc 0 T) t‖ ≤ max C₂ 0 * t ^ (σ - 2) :=
    fun t ht => ⟨(hbound t ht).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg ht.1.le _)),
      (hbound t ht).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg ht.1.le _))⟩
  have hV0 : u (m.t 0) = u0 := by
    have := hvol 0 ⟨le_rfl, hT.le⟩
    simp only [intervalIntegral.integral_same, add_zero] at this
    rw [m.t_zero, this]
  -- The defects of the exact nodal values are the AM2 and AB1 residuals.
  have hε : 0 ≤ (C2 + max L 1 * (T * r) ^ α / Gamma (α + 2) * C1) * (N : ℝ) ^ (-qp) := by
    have : 0 ≤ T * r := by nlinarith
    positivity
  have hdef : ∀ n, 1 ≤ n → n ≤ m.N →
      ‖u0 + am2Sum α m.t f (fun n => u (m.t n)) n +
          am2Weight α m.t n n • f (u (m.t n)) (m.t n) - u (m.t n)‖ +
        max L 1 * am2Weight α m.t n n *
          ‖pcPredictor α m.t f u0 (fun n => u (m.t n)) n - u (m.t n)‖ ≤
      (C2 + max L 1 * (T * r) ^ α / Gamma (α + 2) * C1) * (N : ℝ) ^ (-qp) := by
    intro n hn1 hn
    have e2 : u0 + am2Sum α m.t f (fun n => u (m.t n)) n +
        am2Weight α m.t n n • f (u (m.t n)) (m.t n) - u (m.t n) =
        am2Residual α m.t (fun s => f (u s) s) u0 u n := by
      simp only [am2Residual, am2Sum, Finset.sum_range_succ, add_assoc]
    have e1 : pcPredictor α m.t f u0 (fun n => u (m.t n)) n - u (m.t n) =
        ab1Residual α m.t (fun s => f (u s) s) u0 u n := rfl
    rw [e1, e2, m.am2Weight_self hα0 hn1 hn]
    have hR2 := hres2 N hN0 E _ u u0 hg hg2 hbound' n hn1 hn
      (hvol _ ⟨m.t_nonneg hn, m.t_le_T hn⟩)
    have hR1 := hres1 N hN0 E _ u u0 hg (hg2.differentiableOn (by norm_num))
      (fun t ht => (hbound' t ht).1) n hn (hvol _ ⟨m.t_nonneg hn, m.t_le_T hn⟩)
    have hq2p : (N : ℝ) ^ (-q2) ≤ (N : ℝ) ^ (-qp) :=
      rpow_le_rpow_of_exponent_le hN1 (neg_le_neg (min_le_min le_rfl (by linarith)))
    have hq1p : (N : ℝ) ^ (-α) * (N : ℝ) ^ (-q1) ≤ (N : ℝ) ^ (-qp) := by
      rw [← rpow_add hNpos]
      apply rpow_le_rpow_of_exponent_le hN1
      have : qp ≤ α + q1 := by
        rw [hqp, hq1, ← min_add_add_left]
        exact min_le_min (by linarith) (by linarith)
      linarith
    have hh0 : 0 ≤ m.h (n - 1) := (m.h_pos (by omega)).le
    have hpow : m.h (n - 1) ^ α ≤ (T * r) ^ α * (N : ℝ) ^ (-α) := by
      calc m.h (n - 1) ^ α ≤ (T * r / N) ^ α :=
            rpow_le_rpow hh0 (gradedMesh.h_le hT (by linarith) hN0 hr (by omega)) hα0.le
        _ = (T * r) ^ α * (N : ℝ) ^ (-α) := by
            rw [div_rpow (by positivity) hNpos.le, rpow_neg hNpos.le, div_eq_mul_inv]
    have hterm : max L 1 * (m.h (n - 1) ^ α / Gamma (α + 2)) *
        ‖ab1Residual α m.t (fun s => f (u s) s) u0 u n‖ ≤
        max L 1 * (T * r) ^ α / Gamma (α + 2) * C1 * (N : ℝ) ^ (-qp) := by
      calc max L 1 * (m.h (n - 1) ^ α / Gamma (α + 2)) *
            ‖ab1Residual α m.t (fun s => f (u s) s) u0 u n‖
          ≤ max L 1 * ((T * r) ^ α * (N : ℝ) ^ (-α)) / Gamma (α + 2) *
              (C1 * (N : ℝ) ^ (-q1)) := by
            rw [← mul_div_assoc]
            apply mul_le_mul _ hR1 (norm_nonneg _) (by positivity)
            apply div_le_div_of_nonneg_right _ hΓ2.le
            exact mul_le_mul_of_nonneg_left hpow hL.le
        _ = max L 1 * (T * r) ^ α / Gamma (α + 2) * C1 *
              ((N : ℝ) ^ (-α) * (N : ℝ) ^ (-q1)) := by ring
        _ ≤ max L 1 * (T * r) ^ α / Gamma (α + 2) * C1 * (N : ℝ) ^ (-qp) :=
            mul_le_mul_of_nonneg_left hq1p (by positivity)
    calc ‖am2Residual α m.t (fun s => f (u s) s) u0 u n‖ + max L 1 *
          (m.h (n - 1) ^ α / Gamma (α + 2)) * ‖ab1Residual α m.t (fun s => f (u s) s) u0 u n‖
        ≤ C2 * (N : ℝ) ^ (-qp) +
            max L 1 * (T * r) ^ α / Gamma (α + 2) * C1 * (N : ℝ) ^ (-qp) :=
          add_le_add (hR2.trans (mul_le_mul_of_nonneg_left hq2p hC20)) hterm
      _ = (C2 + max L 1 * (T * r) ^ α / Gamma (α + 2) * C1) * (N : ℝ) ^ (-qp) := by ring
  intro n hn
  have key := pc_error_le_of_defects hα0 hL m f u0 hlip' (pcSeq_isPCSolution α m f u0)
    (fun n hn => ⟨(hD n hn).1, (hD n hn).2.1⟩) (fun n hn => (hD n hn).2.2) hV0 hε hdef n hn
  calc _ ≤ _ := key
    _ = _ := by ring

/-! ### The scalar case -/

/-- The scalar `CaputoDiffEq.graded_rates_ab1`, with the same statement, is the case
`E = ℝ` of `graded_rates_ab1_system`. -/
theorem graded_rates_ab1_scalar (hα0 : 0 < α) (hα1 : α < 1) {σ r L C₁ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hr : 1 ≤ r) (hT : 0 < T) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, ∀ hN : N₀ ≤ N, ∀ hN0 : 0 < N,
      ∀ (f : ℝ → ℝ → ℝ) (u0 : ℝ) (u : ℝ → ℝ) (D : Set ℝ),
        IsVolterraSolution α T f u0 u →
        (∀ x ∈ D, ∀ y ∈ D, ∀ s, |f x s - f y s| ≤ L * |x - y|) →
        ContDiffOn ℝ 1 (fun s => f (u s) s) (Ioc 0 T) →
        (∀ t ∈ Ioc 0 T, |derivWithin (fun s => f (u s) s) (Ioc 0 T) t| ≤ C₁ * t ^ (σ - 1)) →
        (∀ n ≤ N, ab1Seq α (gradedMesh hT r (by linarith) N hN0).t f u0 n ∈ D ∧
          u ((gradedMesh hT r (by linarith) N hN0).t n) ∈ D) →
        ∀ n ≤ N, |ab1Seq α (gradedMesh hT r (by linarith) N hN0).t f u0 n -
            u ((gradedMesh hT r (by linarith) N hN0).t n)| ≤
          C * (N : ℝ) ^ (-min (r * (α + σ)) 1) := by
  obtain ⟨C, N₀, h⟩ := graded_rates_ab1_system.{0} hα0 hα1 (L := L) (C₁ := C₁) hσ0 hσ1 hr hT
  refine ⟨C, N₀, fun N hN hN0 f u0 u D hu hlip hg1 hbound hD n hn => ?_⟩
  simpa only [Real.norm_eq_abs] using h N hN hN0 ℝ f u0 u D hu
    (by simpa only [Real.norm_eq_abs] using hlip) hg1
    (by simpa only [Real.norm_eq_abs] using hbound) hD n hn

/-- The scalar `CaputoDiffEq.graded_rates_am2`, with the same statement, is the case
`E = ℝ` of `graded_rates_am2_system`. -/
theorem graded_rates_am2_scalar (hα0 : 0 < α) (hα1 : α < 1) {σ r L C₁ C₂ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hr : 1 ≤ r) (hT : 0 < T) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, ∀ hN : N₀ ≤ N, ∀ hN0 : 0 < N,
      ∀ (f : ℝ → ℝ → ℝ) (u0 : ℝ) (u : ℝ → ℝ) (D : Set ℝ) (U : ℕ → ℝ),
        IsVolterraSolution α T f u0 u →
        (∀ x ∈ D, ∀ y ∈ D, ∀ s, |f x s - f y s| ≤ L * |x - y|) →
        ContDiffOn ℝ 2 (fun s => f (u s) s) (Ioc 0 T) →
        (∀ t ∈ Ioc 0 T, |derivWithin (fun s => f (u s) s) (Ioc 0 T) t| ≤ C₁ * t ^ (σ - 1) ∧
          |iteratedDerivWithin 2 (fun s => f (u s) s) (Ioc 0 T) t| ≤ C₂ * t ^ (σ - 2)) →
        IsAM2Solution α (gradedMesh hT r (by linarith) N hN0) f u0 U →
        (∀ n ≤ N, U n ∈ D ∧ u ((gradedMesh hT r (by linarith) N hN0).t n) ∈ D) →
        ∀ n ≤ N, |U n - u ((gradedMesh hT r (by linarith) N hN0).t n)| ≤
          C * (N : ℝ) ^ (-min (r * (α + σ)) 2) := by
  obtain ⟨C, N₀, h⟩ :=
    graded_rates_am2_system.{0} hα0 hα1 (L := L) (C₁ := C₁) (C₂ := C₂) hσ0 hσ1 hr hT
  refine ⟨C, N₀, fun N hN hN0 f u0 u D U hu hlip hg2 hbound hU hD n hn => ?_⟩
  simpa only [Real.norm_eq_abs] using h N hN hN0 ℝ f u0 u D U hu
    (by simpa only [Real.norm_eq_abs] using hlip) hg2
    (by simpa only [Real.norm_eq_abs] using hbound) hU hD n hn

/-- The scalar `CaputoDiffEq.graded_rates_pc`, with the same statement, is the case `E = ℝ`
of `graded_rates_pc_system`. -/
theorem graded_rates_pc_scalar (hα0 : 0 < α) (hα1 : α < 1) {σ r L C₁ C₂ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hr : 1 ≤ r) (hT : 0 < T) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, ∀ hN : N₀ ≤ N, ∀ hN0 : 0 < N,
      ∀ (f : ℝ → ℝ → ℝ) (u0 : ℝ) (u : ℝ → ℝ) (D : Set ℝ),
        IsVolterraSolution α T f u0 u →
        (∀ x ∈ D, ∀ y ∈ D, ∀ s, |f x s - f y s| ≤ L * |x - y|) →
        ContDiffOn ℝ 2 (fun s => f (u s) s) (Ioc 0 T) →
        (∀ t ∈ Ioc 0 T, |derivWithin (fun s => f (u s) s) (Ioc 0 T) t| ≤ C₁ * t ^ (σ - 1) ∧
          |iteratedDerivWithin 2 (fun s => f (u s) s) (Ioc 0 T) t| ≤ C₂ * t ^ (σ - 2)) →
        (∀ n ≤ N, pcSeq α (gradedMesh hT r (by linarith) N hN0).t f u0 n ∈ D ∧
          pcPredictor α (gradedMesh hT r (by linarith) N hN0).t f u0
            (pcSeq α (gradedMesh hT r (by linarith) N hN0).t f u0) n ∈ D ∧
          u ((gradedMesh hT r (by linarith) N hN0).t n) ∈ D) →
        ∀ n ≤ N, |pcSeq α (gradedMesh hT r (by linarith) N hN0).t f u0 n -
            u ((gradedMesh hT r (by linarith) N hN0).t n)| ≤
          C * (N : ℝ) ^ (-min (r * (α + σ)) (1 + α)) := by
  obtain ⟨C, N₀, h⟩ :=
    graded_rates_pc_system.{0} hα0 hα1 (L := L) (C₁ := C₁) (C₂ := C₂) hσ0 hσ1 hr hT
  refine ⟨C, N₀, fun N hN hN0 f u0 u D hu hlip hg2 hbound hD n hn => ?_⟩
  simpa only [Real.norm_eq_abs] using h N hN hN0 ℝ f u0 u D hu
    (by simpa only [Real.norm_eq_abs] using hlip) hg2
    (by simpa only [Real.norm_eq_abs] using hbound) hD n hn

end CaputoDiffEq.GradedSystems
