import CaputoDiffEq.Acceptance
import CaputoDiffEq.DerivativesAM2PC

/-!
# Error bounds from computable quantities (Corollary 8.4 and Theorem F.1)

`ab1_trajectory_error` (Corollary 8.4) and `pc_error_bound` (Theorem F.1) assume a bound on the
defect `|f(Û(s), s) - Ĝ(s)|`, the continuity of `Û` and the integrability of `K_α(t - ·) Ĝ`,
where `Ĝ` is the interpolated forcing and `Û(t) = u₀ + ∫₀ᵗ K_α(t - s) Ĝ(s) ds`. This file
proves these facts. It derives the defect bound from the quantities `D_i` that the manuscript
computes, so the error bounds hold with these quantities in place of the hypotheses.

## Definitions

* `forcingMax G n` is the running maximum `max_{0 ≤ j ≤ n} |G_j|`.
* `slopeMajorant α t G k` is `F(t_k)`, where
  `F(t) = |G_0| K_{α+1}(t) + ∫₀ᵗ K_{α+1}(t - s) |(I_h G)'(s)| ds`. It is computed with the AB1
  weights of order `α + 1`; `slopeMajorant_eq_integral` shows that it equals the integral.
* `pcIndicator` is the indicator `H_i` of (F.1), and `pcDefectBound` is
  `D_i = H_i + L_u max{d_i, d_{i+1}}`.
* `jump G j` is the jump `J_j`, `ab1Variation` is `V_i`, and `ab1DefectBound` is the quantity
  `D_i` of Corollary 8.4.

## Main results

* `pc_error_bound_computable`: **Theorem F.1**, the error bounds `‖Û - u‖_∞ ≤ C_T D_max` and
  `max_i |U_i - u(t_i)| ≤ d_max + C_T D_max`, with `C_T = K_{α+1}(T) E_α(L_u T^α)`.
* `pc_acceptance_error_computable`: **Theorem F.1**, if every step passes the tests (F.2), then
  `Û` and the computed values have absolute error at most `tol`.
* `pc_error_bound_of_data`: the paragraph "Verification of computed trajectories" of
  Appendix F. For stored data `G_i` with `|f(U_i, t_i) - G_i| ≤ η`, the bounds hold with
  `D_i + η` in place of `D_i`.
* `ab1_trajectory_error_computable`: **Corollary 8.4**,
  `max_i |U_i - u(t_i)| ≤ ‖Û - u‖_∞ ≤ E_α(L_u T^α) K_{α+1}(T) D_max`.
* `pc_nodal_discrepancy`: the identity `d_k = h_{k-1}^α/Γ(2+α) |G_k - f(V^P_k, t_k)|` of (8.5).
  With it, `pc_nodal_discrepancy_le` and `pcIndicator_le` prove the bounds on `d_k` and `H_{k-1}`
  that (8.6) gives and that `pc_acceptance_terminates` assumes.

## Steps of the proofs

* `integral_kernel_linInterp`: on cell `i`, `Û(τ) - u₀` equals
  `K_{α+1}(τ) G_0 + ∑_{j<i} (K_{α+2}(τ - t_j) - K_{α+2}(τ - t_{j+1})) S_j + K_{α+2}(τ - t_i) S_i`,
  where `S_j` are the slopes of `I_h G`. The manuscript differentiates `Û` instead.
* `exists_linInterp`: the interpolant `I_h G` assumed in the statements exists.
* `continuousOn_linInterp`, `continuousOn_pcApprox`: `I_h G` and `Û` are continuous on `[0, T]`.
* `norm_pcApprox_sub_le_slopeMajorant`: on cell `i`, `|Û(τ') - Û(τ)| ≤ F(t_{i+1}) - F(t_i)`.
* `norm_kernelConv_sub_le_two_mul`: if `|Ĝ| ≤ M`, then `|Û(b) - Û(a)| ≤ 2 M K_{α+1}(b - a)`.
* `kernelInt_weighted_le`: the concavity step
  `(1 - θ) K_{α+1}(θ h) + θ K_{α+1}((1 - θ) h) ≤ K_{α+1}(h/2)`.
* `pc_defect_le`: on each cell, `|f(Û(s), s) - (I_h G)(s)| ≤ D_i + η`.
* `norm_cellConv_sub_le_ab1Variation`: for AB1, `|Û(τ) - U_i| ≤ V_i` on cell `i`.

## Not formalized

* Finite acceptance in Theorem F.1 remains `pc_acceptance_terminates` (Acceptance.lean). The
  acceptance rule recomputes the PC values of each trial step from the last accepted node.
  These trials are not modelled as meshes, so the bounds on `d_k` and `H_{k-1}` for a trial of
  length `h` remain hypotheses there; `pc_nodal_discrepancy_le` and `pcIndicator_le` prove them
  on a mesh.
* Floating-point arithmetic. As in the manuscript, the stored `t_i` and `G_i` are exact real
  numbers. `pc_error_bound_of_data` does not use the PC relations, so roundoff in the
  predictor, the corrector or the acceptance decisions does not affect it.
* The cost of evaluating `F` and the combination of (F.2) with Algorithm 2, which the
  manuscript discusses after Theorem F.1.

As in `pc_error_bound`, the maxima `d_max` and `D_max` enter through upper bounds `dmax` and
`Dmax`; choosing the maxima gives the statements of the manuscript.
-/

set_option autoImplicit false

open Real Set Finset MeasureTheory

namespace CaputoDiffEq.ComputableBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

/-! ### Cells of a mesh -/

/-- A function that is continuous on each closed cell of a mesh is continuous on `[0, T]`. -/
lemma continuousOn_Icc_of_forall_cell {F : Type*} [TopologicalSpace F] (m : Mesh T)
    {g : ℝ → F} (hg : ∀ i < m.N, ContinuousOn g (Icc (m.t i) (m.t (i + 1)))) :
    ContinuousOn g (Icc 0 T) := by
  have key : ∀ k ≤ m.N, ContinuousOn g (Icc 0 (m.t k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [m.t_zero, Set.Icc_self]
      exact continuousOn_singleton _ _
    | succ k ih =>
      intro hk
      rw [← Icc_union_Icc_eq_Icc (m.t_nonneg (by omega)) (m.lt_succ k (by omega)).le]
      exact (ih (by omega)).union_of_isClosed (hg k (by omega)) isClosed_Icc isClosed_Icc
  simpa [m.t_last] using key m.N le_rfl

/-- Every time in `[0, t_{i+1}]` lies in a closed cell `[t_j, t_{j+1}]` with `j ≤ i`. -/
lemma exists_cell_Icc_le (m : Mesh T) {i : ℕ} (hi : i < m.N) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ m.t (i + 1)) : ∃ j ≤ i, s ∈ Icc (m.t j) (m.t (j + 1)) := by
  rcases lt_or_eq_of_le hs with hlt | heq
  · obtain ⟨j, hj, hsj⟩ := m.exists_cell hs0 (hlt.trans_le (m.t_le_T (by omega)))
    refine ⟨j, ?_, hsj.1, hsj.2.le⟩
    by_contra hcon
    have := m.t_le_t (show i + 1 ≤ j by omega) hj.le
    linarith [hsj.1]
  · exact ⟨i, le_rfl, by rw [heq]; exact (m.lt_succ i hi).le, heq.le⟩

/-- Every time in `[0, t_{i+1})` lies in a cell `[t_j, t_{j+1})` with `j ≤ i`. -/
lemma exists_cell_Ico_le (m : Mesh T) {i : ℕ} (hi : i < m.N) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < m.t (i + 1)) : ∃ j ≤ i, s ∈ Ico (m.t j) (m.t (j + 1)) := by
  obtain ⟨j, hj, hsj⟩ := m.exists_cell hs0 (hs.trans_le (m.t_le_T (by omega)))
  refine ⟨j, ?_, hsj⟩
  by_contra hcon
  have := m.t_le_t (show i + 1 ≤ j by omega) hj.le
  linarith [hsj.1]

/-! ### Kernel estimates -/

/-- The kernel of order `α + 1` is `K_{α+1}`. -/
lemma kernel_add_one (α x : ℝ) : kernel (α + 1) x = kernelInt α x := by
  simp only [kernel, kernelInt, add_sub_cancel_right]

/-- `K_{α+2}`, written as `kernelInt (α + 1)`, is `kernelIntTwo α`. -/
lemma kernelInt_add_one (α x : ℝ) : kernelInt (α + 1) x = kernelIntTwo α x := by
  simp only [kernelInt, kernelIntTwo]
  rw [show α + 1 + 1 = α + 2 by ring]

/-- The increments of `K_{α+2}` over a fixed interval `[a, b]` grow with the endpoint:
`K_{α+2}(τ - a) - K_{α+2}(τ - b) ≤ K_{α+2}(τ' - a) - K_{α+2}(τ' - b)` for `a ≤ b ≤ τ ≤ τ'`. -/
lemma kernelInt_succ_sub_le_sub (hα : 0 < α) {a b τ τ' : ℝ} (hab : a ≤ b) (hbτ : b ≤ τ)
    (hττ' : τ ≤ τ') :
    kernelInt (α + 1) (τ - a) - kernelInt (α + 1) (τ - b) ≤
      kernelInt (α + 1) (τ' - a) - kernelInt (α + 1) (τ' - b) := by
  have hα1 : 0 < α + 1 := by linarith
  rw [← integral_kernel hα1, ← integral_kernel hα1]
  apply intervalIntegral.integral_mono_on hab (intervalIntegrable_kernel hα1 _ _ _)
    (intervalIntegrable_kernel hα1 _ _ _)
  intro s hs
  rw [kernel_add_one, kernel_add_one]
  exact kernelInt_le_kernelInt hα (by linarith [hs.2]) (by linarith)

/-- Concavity of `K_{α+1}` averaged over a cell: for `a, b ≥ 0` with `a + b > 0`,
`b/(a+b) K_{α+1}(a) + a/(a+b) K_{α+1}(b) ≤ K_{α+1}(2ab/(a+b)) ≤ K_{α+1}((a+b)/2)`. -/
lemma kernelInt_weighted_le (hα0 : 0 < α) (hα1 : α ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) :
    b / (a + b) * kernelInt α a + a / (a + b) * kernelInt α b ≤ kernelInt α ((a + b) / 2) := by
  have hw0 : 0 ≤ b / (a + b) := div_nonneg hb hab.le
  have hw1 : 0 ≤ a / (a + b) := div_nonneg ha hab.le
  have hw : b / (a + b) + a / (a + b) = 1 := by field_simp; ring
  have hc := (concaveOn_rpow hα0.le hα1).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb) hw0 hw1 hw
  simp only [smul_eq_mul] at hc
  have h2 : b / (a + b) * a + a / (a + b) * b ≤ (a + b) / 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_div_iff₀ hab two_pos]
    nlinarith [sq_nonneg (a - b)]
  have h3 : (b / (a + b) * a + a / (a + b) * b) ^ α ≤ ((a + b) / 2) ^ α :=
    rpow_le_rpow (by positivity) h2 hα0.le
  have hΓ := Gamma_add_one_pos hα0
  simp only [kernelInt]
  calc b / (a + b) * (a ^ α / Gamma (α + 1)) + a / (a + b) * (b ^ α / Gamma (α + 1)) =
        (b / (a + b) * a ^ α + a / (a + b) * b ^ α) / Gamma (α + 1) := by ring
    _ ≤ ((a + b) / 2) ^ α / Gamma (α + 1) := div_le_div_of_nonneg_right (hc.trans h3) hΓ.le

/-- **Increment estimate.** If `‖g‖ ≤ M` on `(0, b)`, then for `0 ≤ a ≤ b` the
Riemann–Liouville integrals `(K_α * g)(t) = ∫₀ᵗ K_α(t - s) g(s) ds` satisfy
`‖(K_α * g)(b) - (K_α * g)(a)‖ ≤ 2 M K_{α+1}(b - a)`. -/
lemma norm_kernelConv_sub_le_two_mul [CompleteSpace E] (hα0 : 0 < α) (hα1 : α ≤ 1) {g : ℝ → E}
    {M a b : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hab : a ≤ b)
    (hIb : IntervalIntegrable (fun s => kernel α (b - s) • g s) volume 0 b)
    (hIa : IntervalIntegrable (fun s => kernel α (a - s) • g s) volume 0 a)
    (hg : ∀ s ∈ Ioo 0 b, ‖g s‖ ≤ M) :
    ‖kernelConv α g b - kernelConv α g a‖ ≤ 2 * M * kernelInt α (b - a) := by
  have hb : 0 ≤ b := ha.trans hab
  have hIba : IntervalIntegrable (fun s => kernel α (b - s) • g s) volume 0 a :=
    hIb.mono_set (by rw [uIcc_of_le ha, uIcc_of_le hb]; exact Icc_subset_Icc le_rfl hab)
  have hIab : IntervalIntegrable (fun s => kernel α (b - s) • g s) volume a b :=
    hIb.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hb]; exact Icc_subset_Icc ha le_rfl)
  have hsplit : kernelConv α g b - kernelConv α g a =
      (∫ s in (0 : ℝ)..a, (kernel α (b - s) • g s - kernel α (a - s) • g s)) +
        ∫ s in a..b, kernel α (b - s) • g s := by
    rw [kernelConv, kernelConv, ← intervalIntegral.integral_add_adjacent_intervals hIba hIab,
      intervalIntegral.integral_sub hIba hIa]
    abel
  have hK1 := intervalIntegrable_kernel hα0 a 0 a
  have hK2 := intervalIntegrable_kernel hα0 b 0 a
  have hK3 := intervalIntegrable_kernel hα0 b a b
  -- The history part: the kernel decreases, so its increment has a sign.
  have h1 : ‖∫ s in (0 : ℝ)..a, (kernel α (b - s) • g s - kernel α (a - s) • g s)‖ ≤
      M * (kernelInt α a - (kernelInt α b - kernelInt α (b - a))) := by
    have hval : ∫ s in (0 : ℝ)..a, M * (kernel α (a - s) - kernel α (b - s)) =
        M * (kernelInt α a - (kernelInt α b - kernelInt α (b - a))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hK1 hK2,
        integral_kernel hα0, integral_kernel hα0]
      simp only [sub_self, kernelInt_zero hα0, sub_zero]
    rw [← hval]
    refine (intervalIntegral.norm_integral_le_integral_norm ha).trans ?_
    apply intervalIntegral.integral_mono_on_of_le_Ioo ha (hIba.sub hIa).norm
      ((hK1.sub hK2).const_mul M)
    intro s hs
    have hK : kernel α (b - s) ≤ kernel α (a - s) :=
      kernel_le_kernel hα0 hα1 (by linarith [hs.2]) (by linarith)
    rw [← sub_smul, norm_smul, Real.norm_of_nonpos (by linarith), neg_sub]
    calc (kernel α (a - s) - kernel α (b - s)) * ‖g s‖ ≤
          (kernel α (a - s) - kernel α (b - s)) * M :=
          mul_le_mul_of_nonneg_left (hg s ⟨hs.1, by linarith [hs.2]⟩) (by linarith)
      _ = M * (kernel α (a - s) - kernel α (b - s)) := by ring
  -- The new part.
  have h2 : ‖∫ s in a..b, kernel α (b - s) • g s‖ ≤ M * kernelInt α (b - a) := by
    have hval : ∫ s in a..b, M * kernel α (b - s) = M * kernelInt α (b - a) := by
      rw [intervalIntegral.integral_const_mul, integral_kernel hα0, sub_self, kernelInt_zero hα0,
        sub_zero]
    rw [← hval]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab hIab.norm (hK3.const_mul M)
    intro s hs
    have hK0 := kernel_nonneg hα0 (by linarith [hs.2] : 0 ≤ b - s)
    rw [norm_smul, Real.norm_of_nonneg hK0, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg s ⟨by linarith [hs.1], hs.2⟩) hK0
  have hKab : kernelInt α a ≤ kernelInt α b := kernelInt_le_kernelInt hα0 ha hab
  rw [hsplit]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ M * (kernelInt α a - (kernelInt α b - kernelInt α (b - a))) + M * kernelInt α (b - a) :=
        add_le_add h1 h2
    _ ≤ 2 * M * kernelInt α (b - a) := by nlinarith [mul_le_mul_of_nonneg_left hKab hM]

/-! ### The running maximum of the forcing values -/

/-- The running maximum `max_{0 ≤ j ≤ n} |G_j|`. -/
noncomputable def forcingMax (G : ℕ → E) (n : ℕ) : ℝ :=
  (range (n + 1)).sup' nonempty_range_add_one fun j => ‖G j‖

omit [NormedSpace ℝ E] in
lemma norm_le_forcingMax (G : ℕ → E) {j n : ℕ} (hj : j ≤ n) : ‖G j‖ ≤ forcingMax G n :=
  Finset.le_sup' (fun j => ‖G j‖) (Finset.mem_range.mpr (by omega))

omit [NormedSpace ℝ E] in
lemma forcingMax_nonneg (G : ℕ → E) (n : ℕ) : 0 ≤ forcingMax G n :=
  (norm_nonneg _).trans (norm_le_forcingMax G (Nat.zero_le n))

/-! ### The piecewise linear interpolant -/

/-- A point of a segment is no longer than the longer endpoint:
`‖x + θ (y - x)‖ ≤ max ‖x‖ ‖y‖` for `0 ≤ θ ≤ 1`. -/
lemma norm_add_smul_sub_le_max {x y : E} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖x + θ • (y - x)‖ ≤ max ‖x‖ ‖y‖ := by
  have heq : x + θ • (y - x) = (1 - θ) • x + θ • y := by module
  rw [heq]
  calc ‖(1 - θ) • x + θ • y‖ ≤ (1 - θ) * ‖x‖ + θ * ‖y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0]
    _ ≤ (1 - θ) * max ‖x‖ ‖y‖ + θ * max ‖x‖ ‖y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
    _ = max ‖x‖ ‖y‖ := by ring

/-- The piecewise linear interpolant (3.2) of nodal values exists:
`s ↦ G_0 + ∑_{j<N} min(1, max(0, (s - t_j)/h_j)) (G_{j+1} - G_j)`. -/
lemma exists_linInterp (m : Mesh T) (G : ℕ → E) :
    ∃ Ghat : ℝ → E, ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      Ghat s = G i + ((s - m.t i) / m.h i) • (G (i + 1) - G i) := by
  refine ⟨fun s => G 0 + ∑ j ∈ range m.N,
    min 1 (max 0 ((s - m.t j) / m.h j)) • (G (j + 1) - G j), fun i hi s hs => ?_⟩
  simp only
  have hhi := m.h_pos hi
  -- Cells before `i` are complete, cells after `i` are not reached.
  have hbefore : ∀ j < i, min 1 (max 0 ((s - m.t j) / m.h j)) = 1 := by
    intro j hj
    have hh := m.h_pos (show j < m.N by omega)
    have h1 : 1 ≤ (s - m.t j) / m.h j := by
      rw [le_div_iff₀ hh, one_mul]
      have := m.t_le_t (show j + 1 ≤ i by omega) hi.le
      simp only [Mesh.h]
      linarith [hs.1]
    rw [max_eq_right (by linarith), min_eq_left h1]
  have hafter : ∀ j ∈ Finset.Ico (i + 1) m.N, min 1 (max 0 ((s - m.t j) / m.h j)) = 0 := by
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    have hh := m.h_pos hj'.2
    have h1 : (s - m.t j) / m.h j ≤ 0 := by
      have := m.t_le_t hj'.1 hj'.2.le
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hh.le
    rw [max_eq_left h1, min_eq_right zero_le_one]
  have hθ0 : 0 ≤ (s - m.t i) / m.h i := div_nonneg (by linarith [hs.1]) hhi.le
  have hθ1 : (s - m.t i) / m.h i ≤ 1 := by
    rw [div_le_one hhi]
    simp only [Mesh.h]
    linarith [hs.2]
  have hat : min 1 (max 0 ((s - m.t i) / m.h i)) = (s - m.t i) / m.h i := by
    rw [max_eq_right hθ0, min_eq_right hθ1]
  rw [← Finset.sum_range_add_sum_Ico _ hi.le, Finset.sum_congr rfl
      (fun j hj => by rw [hbefore j (Finset.mem_range.mp hj), one_smul]),
    Finset.sum_range_sub (fun j => G j) i,
    Finset.sum_eq_single_of_mem i (Finset.mem_Ico.mpr ⟨le_rfl, hi⟩) (fun j hj hji => by
      rw [hafter j (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega,
        (Finset.mem_Ico.mp hj).2⟩), zero_smul]), hat]
  abel

/-- The piecewise linear interpolant (3.2) is continuous on `[0, T]`. -/
lemma continuousOn_linInterp (m : Mesh T) {G : ℕ → E} {Ghat : ℝ → E}
    (hGhat : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      Ghat s = G i + ((s - m.t i) / m.h i) • (G (i + 1) - G i)) :
    ContinuousOn Ghat (Icc 0 T) :=
  continuousOn_Icc_of_forall_cell m fun i hi =>
    (show Continuous fun s : ℝ => G i + ((s - m.t i) / m.h i) • (G (i + 1) - G i) by
      fun_prop).continuousOn.congr (hGhat i hi)

/-- On `[0, t_{i+1}]` the interpolant is bounded by `M_i = max_{0 ≤ j ≤ i+1} |G_j|`. -/
lemma norm_linInterp_le (m : Mesh T) {G : ℕ → E} {Ghat : ℝ → E}
    (hGhat : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      Ghat s = G i + ((s - m.t i) / m.h i) • (G (i + 1) - G i))
    {i : ℕ} (hi : i < m.N) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ m.t (i + 1)) :
    ‖Ghat s‖ ≤ forcingMax G (i + 1) := by
  obtain ⟨j, hji, hsj⟩ := exists_cell_Icc_le m hi hs0 hs
  have hj : j < m.N := by omega
  have hh := m.h_pos hj
  rw [hGhat j hj s hsj]
  refine (norm_add_smul_sub_le_max (div_nonneg (by linarith [hsj.1]) hh.le) ?_).trans
    (max_le (norm_le_forcingMax G (by omega)) (norm_le_forcingMax G (by omega)))
  rw [div_le_one hh]
  simp only [Mesh.h]
  linarith [hsj.2]

/-- `∫_a^b K_α(τ - s) (g + (s - a) S) ds` in closed form, for `a ≤ b ≤ τ`. -/
lemma integral_kernel_smul_affine [CompleteSpace E] (hα : 0 < α) {a b τ : ℝ} (hab : a ≤ b)
    (hbτ : b ≤ τ) (g S : E) :
    ∫ s in a..b, kernel α (τ - s) • (g + (s - a) • S) =
      (kernelInt α (τ - a) - kernelInt α (τ - b)) • g +
        (kernelIntTwo α (τ - a) - kernelIntTwo α (τ - b) - (b - a) * kernelInt α (τ - b)) • S := by
  have hK := intervalIntegrable_kernel hα τ a b
  have h1 : IntervalIntegrable (fun s => kernel α (τ - s) • g) volume a b :=
    hK.smul_continuousOn continuousOn_const
  have h2 : IntervalIntegrable (fun s => ((s - a) * kernel α (τ - s)) • S) volume a b :=
    (hK.continuousOn_mul (continuous_id.sub continuous_const).continuousOn).smul_continuousOn
      continuousOn_const
  have hfun : (fun s => kernel α (τ - s) • (g + (s - a) • S)) =
      fun s => kernel α (τ - s) • g + ((s - a) * kernel α (τ - s)) • S := by
    funext s
    rw [smul_add, smul_smul, mul_comm]
  rw [hfun, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, integral_kernel hα, integral_sub_mul_kernel hα hab hbτ]

/-- **The continuous PC approximation on a cell.** For `τ ∈ [t_i, t_{i+1}]`,
`∫₀^τ K_α(τ - s) (I_h G)(s) ds = K_{α+1}(τ) G_0
+ ∑_{j<i} (K_{α+2}(τ - t_j) - K_{α+2}(τ - t_{j+1})) S_j + K_{α+2}(τ - t_i) S_i`,
where `S_j = (G_{j+1} - G_j)/h_j` are the slopes of `I_h G`. The sum is the cell convolution
`cellConv (α + 1)` of the slopes: integrating by parts on each cell writes `K_α * I_h G` as
`K_{α+1} G_0 + K_{α+1} * (I_h G)'`. -/
theorem integral_kernel_linInterp [CompleteSpace E] (hα : 0 < α) (m : Mesh T) {G : ℕ → E}
    {Ghat : ℝ → E}
    (hGhat : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      Ghat s = G i + ((s - m.t i) / m.h i) • (G (i + 1) - G i))
    {i : ℕ} (hi : i < m.N) {τ : ℝ} (hτ : τ ∈ Icc (m.t i) (m.t (i + 1))) :
    ∫ s in (0 : ℝ)..τ, kernel α (τ - s) • Ghat s =
      kernelInt α τ • G 0 + cellConv (α + 1) m.t (m.slope G) i τ := by
  have hGc := continuousOn_linInterp m hGhat
  have hτT : τ ≤ T := hτ.2.trans (m.t_le_T (by omega))
  have hti0 : 0 ≤ m.t i := m.t_nonneg hi.le
  have hint : ∀ c d, 0 ≤ c → c ≤ d → d ≤ T →
      IntervalIntegrable (fun s => kernel α (τ - s) • Ghat s) volume c d := by
    intro c d hc hcd hd
    exact (intervalIntegrable_kernel hα τ c d).smul_continuousOn
      (hGc.mono (by rw [uIcc_of_le hcd]; exact Icc_subset_Icc hc hd))
  -- On cell `j`, the interpolant is `G_j + (s - t_j) S_j`.
  have haff : ∀ j < m.N, ∀ s ∈ Icc (m.t j) (m.t (j + 1)),
      Ghat s = G j + (s - m.t j) • m.slope G j := by
    intro j hj s hs
    rw [hGhat j hj s hs, Mesh.slope, smul_smul, div_eq_mul_inv]
  have hcell : ∀ j < i, ∫ s in m.t j..m.t (j + 1), kernel α (τ - s) • Ghat s =
      (kernelInt α (τ - m.t j) - kernelInt α (τ - m.t (j + 1))) • G j +
        (kernelIntTwo α (τ - m.t j) - kernelIntTwo α (τ - m.t (j + 1)) -
          (m.t (j + 1) - m.t j) * kernelInt α (τ - m.t (j + 1))) • m.slope G j := by
    intro j hj
    have hle : m.t j ≤ m.t (j + 1) := (m.lt_succ j (by omega)).le
    have hj1τ : m.t (j + 1) ≤ τ := (m.t_le_t (show j + 1 ≤ i by omega) hi.le).trans hτ.1
    rw [← integral_kernel_smul_affine hα hle hj1τ]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hle] at hs
    simp only
    rw [haff j (by omega) s hs]
  have hlast : ∫ s in m.t i..τ, kernel α (τ - s) • Ghat s =
      kernelInt α (τ - m.t i) • G i + kernelIntTwo α (τ - m.t i) • m.slope G i := by
    have h := integral_kernel_smul_affine hα hτ.1 le_rfl (τ := τ) (G i) (m.slope G i)
    simp only [sub_self, kernelInt_zero hα, kernelIntTwo_zero hα, sub_zero, mul_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hτ.1] at hs
    simp only
    rw [haff i hi s ⟨hs.1, hs.2.trans hτ.2⟩]
  have hfirst : ∀ j < i, IntervalIntegrable (fun s => kernel α (τ - s) • Ghat s) volume
      (m.t j) (m.t (j + 1)) := fun j hj =>
    hint _ _ (m.t_nonneg (by omega)) (m.lt_succ j (by omega)).le (m.t_le_T (by omega))
  have hsplit : ∫ s in (0 : ℝ)..τ, kernel α (τ - s) • Ghat s =
      ∑ j ∈ range i, (∫ s in m.t j..m.t (j + 1), kernel α (τ - s) • Ghat s) +
        ∫ s in m.t i..τ, kernel α (τ - s) • Ghat s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hfirst, m.t_zero,
      intervalIntegral.integral_add_adjacent_intervals (hint _ _ le_rfl hti0 (m.t_le_T hi.le))
        (hint _ _ hti0 hτ.1 hτT)]
  -- Integrating by parts on each cell telescopes the values `G_j`.
  have hG : ∀ j < i, G (j + 1) = G j + (m.t (j + 1) - m.t j) • m.slope G j := by
    intro j hj
    have hh : m.t (j + 1) - m.t j ≠ 0 := (m.h_pos (by omega)).ne'
    rw [Mesh.slope, Mesh.h, smul_smul, mul_inv_cancel₀ hh, one_smul]
    abel
  have hterm : ∀ j ∈ range i,
      (kernelInt α (τ - m.t j) - kernelInt α (τ - m.t (j + 1))) • G j +
        (kernelIntTwo α (τ - m.t j) - kernelIntTwo α (τ - m.t (j + 1)) -
          (m.t (j + 1) - m.t j) * kernelInt α (τ - m.t (j + 1))) • m.slope G j =
      (kernelInt α (τ - m.t j) • G j - kernelInt α (τ - m.t (j + 1)) • G (j + 1)) +
        (kernelInt (α + 1) (τ - m.t j) - kernelInt (α + 1) (τ - m.t (j + 1))) • m.slope G j := by
    intro j hj
    rw [hG j (Finset.mem_range.mp hj), kernelInt_add_one, kernelInt_add_one]
    module
  have htel := Finset.sum_range_sub' (fun j => kernelInt α (τ - m.t j) • G j) i
  rw [hsplit, Finset.sum_congr rfl (fun j hj => hcell j (Finset.mem_range.mp hj)), hlast,
    Finset.sum_congr rfl hterm, Finset.sum_add_distrib, htel, cellConv, m.t_zero, sub_zero,
    kernelInt_add_one α (τ - m.t i)]
  abel

/-- The continuous PC approximation `Û = u₀ + K_α * I_h G` is continuous on `[0, T]`. -/
lemma continuousOn_pcApprox [CompleteSpace E] (hα : 0 < α) (m : Mesh T) {G : ℕ → E}
    {Ghat Uhat : ℝ → E} {u0 : E}
    (hGhat : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      Ghat s = G i + ((s - m.t i) / m.h i) • (G (i + 1) - G i))
    (hUhat : ∀ t ∈ Icc 0 T, Uhat t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • Ghat s) :
    ContinuousOn Uhat (Icc 0 T) := by
  apply continuousOn_Icc_of_forall_cell m
  intro i hi
  have hc : Continuous fun τ =>
      u0 + (kernelInt α τ • G 0 + cellConv (α + 1) m.t (m.slope G) i τ) :=
    continuous_const.add (((continuous_kernelInt hα).smul continuous_const).add
      (continuous_cellConv (by linarith) _ _ _))
  refine hc.continuousOn.congr fun τ hτ => ?_
  rw [hUhat τ ⟨(m.t_nonneg hi.le).trans hτ.1, hτ.2.trans (m.t_le_T (by omega))⟩,
    integral_kernel_linInterp hα m hGhat hi hτ]

/-! ### The variation of the PC approximation on a cell -/

/-- For `t_i ≤ τ ≤ τ'`, the increment of the cell convolution of order `α + 1` is at most the
increment of the cell convolution of the norms, because its coefficients
`K_{α+2}(τ - t_j) - K_{α+2}(τ - t_{j+1})` and `K_{α+2}(τ - t_i)` grow with `τ`. -/
lemma norm_cellConv_succ_sub_le (hα : 0 < α) (m : Mesh T) (H : ℕ → E) {i : ℕ} (hi : i ≤ m.N)
    {τ τ' : ℝ} (hτ : m.t i ≤ τ) (hττ' : τ ≤ τ') :
    ‖cellConv (α + 1) m.t H i τ' - cellConv (α + 1) m.t H i τ‖ ≤
      cellConv (α + 1) m.t (fun j => ‖H j‖) i τ' -
        cellConv (α + 1) m.t (fun j => ‖H j‖) i τ := by
  have hcnn : ∀ j ∈ range i, 0 ≤
      (kernelInt (α + 1) (τ' - m.t j) - kernelInt (α + 1) (τ' - m.t (j + 1))) -
        (kernelInt (α + 1) (τ - m.t j) - kernelInt (α + 1) (τ - m.t (j + 1))) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have := kernelInt_succ_sub_le_sub hα (m.lt_succ j (by omega)).le
      ((m.t_le_t (show j + 1 ≤ i by omega) hi).trans hτ) hττ'
    linarith
  have hlast : 0 ≤ kernelInt (α + 1) (τ' - m.t i) - kernelInt (α + 1) (τ - m.t i) :=
    sub_nonneg.mpr (kernelInt_le_kernelInt (by linarith) (by linarith) (by linarith))
  have hL : cellConv (α + 1) m.t H i τ' - cellConv (α + 1) m.t H i τ =
      ∑ j ∈ range i, ((kernelInt (α + 1) (τ' - m.t j) - kernelInt (α + 1) (τ' - m.t (j + 1))) -
        (kernelInt (α + 1) (τ - m.t j) - kernelInt (α + 1) (τ - m.t (j + 1)))) • H j +
      (kernelInt (α + 1) (τ' - m.t i) - kernelInt (α + 1) (τ - m.t i)) • H i := by
    simp only [cellConv, sub_smul _ _ (H _), Finset.sum_sub_distrib]
    abel
  have hR : cellConv (α + 1) m.t (fun j => ‖H j‖) i τ' -
      cellConv (α + 1) m.t (fun j => ‖H j‖) i τ =
      ∑ j ∈ range i, ((kernelInt (α + 1) (τ' - m.t j) - kernelInt (α + 1) (τ' - m.t (j + 1))) -
        (kernelInt (α + 1) (τ - m.t j) - kernelInt (α + 1) (τ - m.t (j + 1)))) * ‖H j‖ +
      (kernelInt (α + 1) (τ' - m.t i) - kernelInt (α + 1) (τ - m.t i)) * ‖H i‖ := by
    simp only [cellConv, smul_eq_mul, sub_mul _ _ ‖H _‖, Finset.sum_sub_distrib]
    ring
  rw [hL, hR]
  refine (norm_add_le _ _).trans
    (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)) ?_)
  · rw [norm_smul, Real.norm_of_nonneg (hcnn j hj)]
  · rw [norm_smul, Real.norm_of_nonneg hlast]

/-- The cell convolution of order `α + 1` of nonnegative values is nondecreasing on
`[t_i, ∞)`. -/
lemma cellConv_succ_mono (hα : 0 < α) (m : Mesh T) {σ : ℕ → ℝ} (hσ : ∀ j, 0 ≤ σ j) {i : ℕ}
    (hi : i ≤ m.N) {τ τ' : ℝ} (hτ : m.t i ≤ τ) (hττ' : τ ≤ τ') :
    cellConv (α + 1) m.t σ i τ ≤ cellConv (α + 1) m.t σ i τ' := by
  have h := norm_cellConv_succ_sub_le hα m σ hi hτ hττ'
  have hσ' : (fun j => ‖σ j‖) = σ := funext fun j => Real.norm_of_nonneg (hσ j)
  rw [hσ'] at h
  linarith [norm_nonneg (cellConv (α + 1) m.t σ i τ' - cellConv (α + 1) m.t σ i τ)]

/-- The values at the nodes of
`F(t) = |G_0| K_{α+1}(t) + ∫₀ᵗ K_{α+1}(t - s) |(I_h G)'(s)| ds`, computed with the AB1 weights
of order `α + 1`: `F(t_k) = |G_0| K_{α+1}(t_k) + ∑_{j<k} A^{(α+1)}_{k,j} |G_{j+1} - G_j|/h_j`,
where `A^{(α+1)}_{k,j} = K_{α+2}(t_k - t_j) - K_{α+2}(t_k - t_{j+1})`.
`slopeMajorant_eq_integral` shows that this is the integral. -/
noncomputable def slopeMajorant (α : ℝ) (t : ℕ → ℝ) (G : ℕ → E) (k : ℕ) : ℝ :=
  ‖G 0‖ * kernelInt α (t k) +
    ∑ j ∈ range k, ab1Weight (α + 1) t k j * (‖G (j + 1) - G j‖ / (t (j + 1) - t j))

/-- On cell `j`, `|S_j| = |G_{j+1} - G_j|/h_j`. -/
lemma norm_slope (m : Mesh T) (G : ℕ → E) {j : ℕ} (hj : j < m.N) :
    ‖m.slope G j‖ = ‖G (j + 1) - G j‖ / (m.t (j + 1) - m.t j) := by
  rw [Mesh.slope, norm_smul, norm_inv, Real.norm_of_nonneg (m.h_pos hj).le, Mesh.h,
    inv_mul_eq_div]

/-- `F(t_i)` is the value at `t_i` of `|G_0| K_{α+1} + cellConv (α + 1)` of the slopes. -/
lemma slopeMajorant_eq_cellConv (hα : 0 < α) (m : Mesh T) (G : ℕ → E) {i : ℕ} (hi : i < m.N) :
    slopeMajorant α m.t G i =
      ‖G 0‖ * kernelInt α (m.t i) + cellConv (α + 1) m.t (fun j => ‖m.slope G j‖) i (m.t i) := by
  rw [slopeMajorant, cellConv, sub_self, kernelInt_zero (by linarith : 0 < α + 1), zero_smul,
    add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [norm_slope m G (by have := Finset.mem_range.mp hj; omega), smul_eq_mul]
  rfl

/-- `F(t_{i+1})` is the value at `t_{i+1}` of `|G_0| K_{α+1} + cellConv (α + 1)` of the slopes
on cell `i`. -/
lemma slopeMajorant_succ_eq_cellConv (hα : 0 < α) (m : Mesh T) (G : ℕ → E) {i : ℕ}
    (hi : i < m.N) :
    slopeMajorant α m.t G (i + 1) = ‖G 0‖ * kernelInt α (m.t (i + 1)) +
      cellConv (α + 1) m.t (fun j => ‖m.slope G j‖) i (m.t (i + 1)) := by
  rw [slopeMajorant, cellConv, Finset.sum_range_succ]
  congr 2
  · apply Finset.sum_congr rfl
    intro j hj
    rw [norm_slope m G (by have := Finset.mem_range.mp hj; omega), smul_eq_mul]
    rfl
  · rw [norm_slope m G hi, smul_eq_mul, ab1Weight, sub_self,
      kernelInt_zero (by linarith : 0 < α + 1), sub_zero]

/-- **Variation of the PC approximation on a cell.** For `τ, τ' ∈ [t_i, t_{i+1}]`,
`|Û(τ') - Û(τ)| ≤ F(t_{i+1}) - F(t_i)`. In the manuscript, `|Û'| ≤ F'`; here the closed form
of `Û` on the cell shows that the increments of `Û` are dominated by those of `F`, which is
nondecreasing. -/
theorem norm_pcApprox_sub_le_slopeMajorant [CompleteSpace E] (hα : 0 < α) (m : Mesh T)
    {G : ℕ → E} {Ghat Uhat : ℝ → E} {u0 : E}
    (hGhat : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      Ghat s = G i + ((s - m.t i) / m.h i) • (G (i + 1) - G i))
    (hUhat : ∀ t ∈ Icc 0 T, Uhat t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • Ghat s)
    {i : ℕ} (hi : i < m.N) {τ τ' : ℝ} (hτ : τ ∈ Icc (m.t i) (m.t (i + 1)))
    (hτ' : τ' ∈ Icc (m.t i) (m.t (i + 1))) :
    ‖Uhat τ' - Uhat τ‖ ≤ slopeMajorant α m.t G (i + 1) - slopeMajorant α m.t G i := by
  wlog hle : τ ≤ τ' generalizing τ τ'
  · rw [norm_sub_rev]
    exact this hτ' hτ (le_of_not_ge hle)
  have hrep : ∀ x ∈ Icc (m.t i) (m.t (i + 1)),
      Uhat x = u0 + (kernelInt α x • G 0 + cellConv (α + 1) m.t (m.slope G) i x) := by
    intro x hx
    rw [hUhat x ⟨(m.t_nonneg hi.le).trans hx.1, hx.2.trans (m.t_le_T (by omega))⟩,
      integral_kernel_linInterp hα m hGhat hi hx]
  have hti0 : 0 ≤ m.t i := m.t_nonneg hi.le
  have hK : kernelInt α τ ≤ kernelInt α τ' := kernelInt_le_kernelInt hα (hti0.trans hτ.1) hle
  have hK1 : kernelInt α (m.t i) ≤ kernelInt α τ := kernelInt_le_kernelInt hα hti0 hτ.1
  have hK2 : kernelInt α τ' ≤ kernelInt α (m.t (i + 1)) :=
    kernelInt_le_kernelInt hα (hti0.trans hτ'.1) hτ'.2
  have hcc := norm_cellConv_succ_sub_le hα m (m.slope G) hi.le hτ.1 hle
  have hm1 := cellConv_succ_mono hα m (σ := fun j => ‖m.slope G j‖) (fun j => norm_nonneg _)
    hi.le le_rfl hτ.1
  have hm2 := cellConv_succ_mono hα m (σ := fun j => ‖m.slope G j‖) (fun j => norm_nonneg _)
    hi.le hτ'.1 hτ'.2
  have hG0 := norm_nonneg (G 0)
  rw [hrep τ' hτ', hrep τ hτ, slopeMajorant_succ_eq_cellConv hα m G hi,
    slopeMajorant_eq_cellConv hα m G hi]
  have heq : u0 + (kernelInt α τ' • G 0 + cellConv (α + 1) m.t (m.slope G) i τ') -
      (u0 + (kernelInt α τ • G 0 + cellConv (α + 1) m.t (m.slope G) i τ)) =
      (kernelInt α τ' - kernelInt α τ) • G 0 +
        (cellConv (α + 1) m.t (m.slope G) i τ' - cellConv (α + 1) m.t (m.slope G) i τ) := by
    rw [sub_smul]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hK)]
  nlinarith [mul_le_mul_of_nonneg_left hK1 hG0, mul_le_mul_of_nonneg_left hK2 hG0]

/-! ### The defect of the PC approximation -/

/-- The arithmetic of the defect bound on a cell `[t_i, t_{i+1}]` of length `h = a + b`, where
`s = t_i + a = t_{i+1} - b`. The endpoint estimates `X_0, X_1` are averaged with the weights
`b/h` and `a/h` of the interpolant. The time distances average to `2ab/h ≤ h/2`, and the
concavity bound `hK` turns the kernel-increment estimates into `2 M K_{α+1}(h/2)`. -/
lemma weighted_defect_le {Lu Lt η ΔF M a b d₀ d₁ Y₀ Y₁ X₀ X₁ : ℝ} (hLu : 0 ≤ Lu)
    (hLt : 0 ≤ Lt) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (hM : 0 ≤ M)
    (hX₀ : X₀ ≤ Lu * (Y₀ + d₀) + Lt * a + η) (hX₁ : X₁ ≤ Lu * (Y₁ + d₁) + Lt * b + η)
    (hY₀F : Y₀ ≤ ΔF) (hY₁F : Y₁ ≤ ΔF) (hY₀K : Y₀ ≤ 2 * M * kernelInt α a)
    (hY₁K : Y₁ ≤ 2 * M * kernelInt α b)
    (hK : b / (a + b) * kernelInt α a + a / (a + b) * kernelInt α b ≤
      kernelInt α ((a + b) / 2)) :
    b / (a + b) * X₀ + a / (a + b) * X₁ ≤
      Lu * min ΔF (2 * M * kernelInt α ((a + b) / 2)) + Lt * ((a + b) / 2) +
        Lu * max d₀ d₁ + η := by
  have hw₀ : 0 ≤ b / (a + b) := div_nonneg hb hab.le
  have hw₁ : 0 ≤ a / (a + b) := div_nonneg ha hab.le
  have hw : b / (a + b) + a / (a + b) = 1 := by field_simp; ring
  have hY : b / (a + b) * Y₀ + a / (a + b) * Y₁ ≤ min ΔF (2 * M * kernelInt α ((a + b) / 2)) := by
    apply le_min
    · calc b / (a + b) * Y₀ + a / (a + b) * Y₁ ≤ b / (a + b) * ΔF + a / (a + b) * ΔF :=
            add_le_add (mul_le_mul_of_nonneg_left hY₀F hw₀) (mul_le_mul_of_nonneg_left hY₁F hw₁)
        _ = ΔF := by rw [← add_mul, hw, one_mul]
    · calc b / (a + b) * Y₀ + a / (a + b) * Y₁ ≤
            b / (a + b) * (2 * M * kernelInt α a) + a / (a + b) * (2 * M * kernelInt α b) :=
            add_le_add (mul_le_mul_of_nonneg_left hY₀K hw₀) (mul_le_mul_of_nonneg_left hY₁K hw₁)
        _ = 2 * M * (b / (a + b) * kernelInt α a + a / (a + b) * kernelInt α b) := by ring
        _ ≤ 2 * M * kernelInt α ((a + b) / 2) := mul_le_mul_of_nonneg_left hK (by linarith)
  have hd : b / (a + b) * d₀ + a / (a + b) * d₁ ≤ max d₀ d₁ := by
    calc b / (a + b) * d₀ + a / (a + b) * d₁ ≤ b / (a + b) * max d₀ d₁ + a / (a + b) * max d₀ d₁ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hw₀)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hw₁)
      _ = max d₀ d₁ := by rw [← add_mul, hw, one_mul]
  have ht : b / (a + b) * a + a / (a + b) * b ≤ (a + b) / 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_div_iff₀ hab two_pos]
    nlinarith [sq_nonneg (a - b)]
  calc b / (a + b) * X₀ + a / (a + b) * X₁ ≤
        b / (a + b) * (Lu * (Y₀ + d₀) + Lt * a + η) + a / (a + b) * (Lu * (Y₁ + d₁) + Lt * b + η) :=
        add_le_add (mul_le_mul_of_nonneg_left hX₀ hw₀) (mul_le_mul_of_nonneg_left hX₁ hw₁)
    _ = Lu * (b / (a + b) * Y₀ + a / (a + b) * Y₁) + Lt * (b / (a + b) * a + a / (a + b) * b) +
          Lu * (b / (a + b) * d₀ + a / (a + b) * d₁) + (b / (a + b) + a / (a + b)) * η := by ring
    _ ≤ Lu * min ΔF (2 * M * kernelInt α ((a + b) / 2)) + Lt * ((a + b) / 2) +
          Lu * max d₀ d₁ + 1 * η := by
        rw [hw]
        exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hY hLu)
          (mul_le_mul_of_nonneg_left ht hLt)) (mul_le_mul_of_nonneg_left hd hLu)) le_rfl
    _ = _ := by ring

/-- The indicator (F.1) on cell `i`:
`H_i = L_u min{F(t_{i+1}) - F(t_i), 2 M_i K_{α+1}(h_i/2)} + L_t h_i/2`, with
`M_i = max_{0 ≤ j ≤ i+1} |G_j|`. In the manuscript this is `H_{k-1}` for the trial cell
`[t_{k-1}, t_k]`. -/
noncomputable def pcIndicator (α Lu Lt : ℝ) (t : ℕ → ℝ) (G : ℕ → E) (i : ℕ) : ℝ :=
  Lu * min (slopeMajorant α t G (i + 1) - slopeMajorant α t G i)
      (2 * forcingMax G (i + 1) * kernelInt α ((t (i + 1) - t i) / 2)) +
    Lt * ((t (i + 1) - t i) / 2)

/-- The defect bound `D_i = H_i + L_u max{d_i, d_{i+1}}` of Appendix F, where `d_j` are the
nodal discrepancies `|Û(t_j) - U_j|`. -/
noncomputable def pcDefectBound (α Lu Lt : ℝ) (t : ℕ → ℝ) (G : ℕ → E) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  pcIndicator α Lu Lt t G i + Lu * max (d i) (d (i + 1))

/-- **The defect bound of Appendix F.** Let `Û = u₀ + K_α * I_h G` be formed from data `G_j`
with `|f(U_j, t_j) - G_j| ≤ η`, and assume (Lip_{u,t}) on a set containing the range of `Û`
and the states `U_j`. Then on each cell `i`, `|f(Û(s), s) - (I_h G)(s)| ≤ D_i + η`.

Write `s = t_i + θ h_i`. The defect is the average, with weights `1 - θ` and `θ`, of
`f(Û(s), s) - G_i` and `f(Û(s), s) - G_{i+1}`. Each distance `|Û(s) - Û(t_j)|` is at most
`F(t_{i+1}) - F(t_i)` and at most `2 M_i K_{α+1}(|s - t_j|)`; concavity of `K_{α+1}` bounds the
average of the second bound by `2 M_i K_{α+1}(h_i/2)`. -/
theorem pc_defect_le [CompleteSpace E] {Lu Lt η : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hLu : 0 ≤ Lu) (hLt : 0 ≤ Lt) (m : Mesh T) {f : E → ℝ → E} {u0 : E} {Uhat Ghat : ℝ → E}
    {U G : ℕ → E} {D : Set E}
    (hGhat : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      Ghat s = G i + ((s - m.t i) / m.h i) • (G (i + 1) - G i))
    (hUhat : ∀ t ∈ Icc 0 T, Uhat t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • Ghat s)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ Lu * ‖x - y‖ + Lt * |s - r|)
    (hUD : ∀ t ∈ Icc 0 T, Uhat t ∈ D) (hUiD : ∀ i ≤ m.N, U i ∈ D)
    (hη : ∀ i ≤ m.N, ‖f (U i) (m.t i) - G i‖ ≤ η) {i : ℕ} (hi : i < m.N) {s : ℝ}
    (hs : s ∈ Icc (m.t i) (m.t (i + 1))) :
    ‖f (Uhat s) s - Ghat s‖ ≤
      pcDefectBound α Lu Lt m.t G (fun j => ‖Uhat (m.t j) - U j‖) i + η := by
  have hGc := continuousOn_linInterp m hGhat
  have hti0 : 0 ≤ m.t i := m.t_nonneg hi.le
  have hti1T : m.t (i + 1) ≤ T := m.t_le_T (by omega)
  have hsT : s ∈ Icc 0 T := ⟨hti0.trans hs.1, hs.2.trans hti1T⟩
  have htiT : m.t i ∈ Icc 0 T := ⟨hti0, m.t_le_T hi.le⟩
  have hti1 : m.t (i + 1) ∈ Icc 0 T := ⟨hti0.trans (m.lt_succ i hi).le, hti1T⟩
  have hab : s - m.t i + (m.t (i + 1) - s) = m.t (i + 1) - m.t i := by ring
  have hh : 0 < m.t (i + 1) - m.t i := m.h_pos hi
  have ha : 0 ≤ s - m.t i := by linarith [hs.1]
  have hb : 0 ≤ m.t (i + 1) - s := by linarith [hs.2]
  have hab0 : 0 < s - m.t i + (m.t (i + 1) - s) := by linarith
  -- The interpolant is the average of the endpoint values with weights `b/h` and `a/h`.
  have hsplit : f (Uhat s) s - Ghat s =
      ((m.t (i + 1) - s) / (s - m.t i + (m.t (i + 1) - s))) • (f (Uhat s) s - G i) +
        ((s - m.t i) / (s - m.t i + (m.t (i + 1) - s))) • (f (Uhat s) s - G (i + 1)) := by
    have hw : (m.t (i + 1) - s) / (s - m.t i + (m.t (i + 1) - s)) =
        1 - (s - m.t i) / (s - m.t i + (m.t (i + 1) - s)) := by
      field_simp
      ring
    rw [hGhat i hi s hs, hw, hab]
    simp only [Mesh.h]
    module
  -- Endpoint estimates from (Lip_{u,t}).
  have hX : ∀ j ≤ m.N, ‖f (Uhat s) s - G j‖ ≤
      Lu * (‖Uhat s - Uhat (m.t j)‖ + ‖Uhat (m.t j) - U j‖) + Lt * |s - m.t j| + η := by
    intro j hj
    have htj : m.t j ∈ Icc 0 T := ⟨m.t_nonneg hj, m.t_le_T hj⟩
    have h1 := hlip _ (hUD s hsT) _ (hUiD j hj) s hsT _ htj
    have h2 := norm_sub_le_norm_sub_add_norm_sub (Uhat s) (Uhat (m.t j)) (U j)
    calc ‖f (Uhat s) s - G j‖ ≤ ‖f (Uhat s) s - f (U j) (m.t j)‖ + ‖f (U j) (m.t j) - G j‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Lu * ‖Uhat s - U j‖ + Lt * |s - m.t j| + η := add_le_add h1 (hη j hj)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h2 hLu]
  -- `Û - u₀` is the Riemann–Liouville integral of the interpolant.
  have hconv : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T,
      Uhat x - Uhat y = kernelConv α Ghat x - kernelConv α Ghat y := by
    intro x hx y hy
    rw [hUhat x hx, hUhat y hy, add_sub_add_left_eq_sub]
    rfl
  have hGint : ∀ x ∈ Icc 0 T,
      IntervalIntegrable (fun r => kernel α (x - r) • Ghat r) volume 0 x := by
    intro x hx
    exact (intervalIntegrable_kernel hα0 x 0 x).smul_continuousOn
      (hGc.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2))
  have hGM : ∀ r ∈ Ioo 0 (m.t (i + 1)), ‖Ghat r‖ ≤ forcingMax G (i + 1) := fun r hr =>
    norm_linInterp_le m hGhat hi hr.1.le hr.2.le
  have hM := forcingMax_nonneg G (i + 1)
  -- The two bounds on `|Û(s) - Û(t_j)|`.
  have hY₀F := norm_pcApprox_sub_le_slopeMajorant hα0 m hGhat hUhat hi
    ⟨le_rfl, (m.lt_succ i hi).le⟩ hs
  have hY₁F := norm_pcApprox_sub_le_slopeMajorant hα0 m hGhat hUhat hi
    ⟨(m.lt_succ i hi).le, le_rfl⟩ hs
  have hY₀K : ‖Uhat s - Uhat (m.t i)‖ ≤ 2 * forcingMax G (i + 1) * kernelInt α (s - m.t i) := by
    rw [hconv s hsT (m.t i) htiT]
    exact norm_kernelConv_sub_le_two_mul hα0 hα1 hM hti0 hs.1 (hGint s hsT) (hGint _ htiT)
      (fun r hr => hGM r ⟨hr.1, hr.2.trans_le hs.2⟩)
  have hY₁K : ‖Uhat s - Uhat (m.t (i + 1))‖ ≤
      2 * forcingMax G (i + 1) * kernelInt α (m.t (i + 1) - s) := by
    rw [norm_sub_rev, hconv _ hti1 s hsT]
    exact norm_kernelConv_sub_le_two_mul hα0 hα1 hM (hti0.trans hs.1) hs.2 (hGint _ hti1)
      (hGint s hsT) hGM
  have hX₀ := hX i hi.le
  have hX₁ := hX (i + 1) hi
  rw [abs_of_nonneg ha] at hX₀
  rw [abs_sub_comm, abs_of_nonneg hb] at hX₁
  have key := weighted_defect_le (α := α) hLu hLt ha hb hab0 hM hX₀ hX₁ hY₀F hY₁F hY₀K hY₁K
    (kernelInt_weighted_le hα0 hα1 ha hb hab0)
  rw [hsplit]
  refine ((norm_add_le _ _).trans ?_).trans (key.trans ?_)
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hb hab0.le),
      Real.norm_of_nonneg (div_nonneg ha hab0.le)]
  · rw [pcDefectBound, pcIndicator, hab]

/-! ### Theorem F.1 -/

/-- **Theorem F.1, error bounds, for stored data** (the paragraph "Verification of computed
trajectories" of Appendix F). Let `U_i` be computed states on a mesh and `G_i` stored forcing
values with `|f(U_i, t_i) - G_i| ≤ η`. Let `I_h G` be the piecewise linear interpolant (3.2) of
the `G_i` and `Û(t) = u₀ + ∫₀ᵗ K_α(t - s) (I_h G)(s) ds` the continuous approximation (8.5).
Assume the joint bound (Lip_{u,t}) with `L_u, L_t ≥ 0` on a set containing the ranges of `u`
and `Û` and the states `U_i`. Let `d_max` bound the discrepancies `d_i = |Û(t_i) - U_i|` and
`D_max` bound the computable quantities `D_i` (`pcDefectBound`) on every cell. Then, with
`C_T = K_{α+1}(T) E_α(L_u T^α)`,
`‖Û - u‖_∞ ≤ C_T (D_max + η)` and `|U_i - u(t_i)| ≤ d_max + C_T (D_max + η)`.

The states `U_i` need not satisfy the PC relations: they enter only through `d_i` and `η`. -/
theorem pc_error_bound_of_data [CompleteSpace E] {Lu Lt η dmax Dmax : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hLu : 0 ≤ Lu) (hLt : 0 ≤ Lt) (m : Mesh T) {f : E → ℝ → E} {u0 : E}
    {u Uhat Ghat : ℝ → E} {U G : ℕ → E} {D : Set E} (hu : IsVolterraSolution α T f u0 u)
    (hGhat : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      Ghat s = G i + ((s - m.t i) / m.h i) • (G (i + 1) - G i))
    (hUhat : ∀ t ∈ Icc 0 T, Uhat t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • Ghat s)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ Lu * ‖x - y‖ + Lt * |s - r|)
    (huD : ∀ t ∈ Icc 0 T, u t ∈ D) (hUD : ∀ t ∈ Icc 0 T, Uhat t ∈ D)
    (hUiD : ∀ i ≤ m.N, U i ∈ D) (hη : ∀ i ≤ m.N, ‖f (U i) (m.t i) - G i‖ ≤ η)
    (hd : ∀ i ≤ m.N, ‖Uhat (m.t i) - U i‖ ≤ dmax)
    (hD : ∀ i < m.N, pcDefectBound α Lu Lt m.t G (fun j => ‖Uhat (m.t j) - U j‖) i ≤ Dmax) :
    (∀ t ∈ Icc 0 T,
      ‖Uhat t - u t‖ ≤ kernelInt α T * mittagLeffler α (Lu * T ^ α) * (Dmax + η)) ∧
    ∀ i ≤ m.N,
      ‖U i - u (m.t i)‖ ≤ dmax + kernelInt α T * mittagLeffler α (Lu * T ^ α) * (Dmax + η) := by
  have hGc := continuousOn_linInterp m hGhat
  have hUc : ContinuousOn Uhat (Icc 0 T) := continuousOn_pcApprox hα0 m hGhat hUhat
  have hGint : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun s => kernel α (t - s) • Ghat s) volume 0 t := fun t ht =>
    (intervalIntegrable_kernel hα0 t 0 t).smul_continuousOn
      (hGc.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2))
  have hlip' : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ Lu * ‖x - y‖ :=
    fun x hx y hy s hs => by simpa using hlip x hx y hy s hs s hs
  have hdef : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)), ‖f (Uhat s) s - Ghat s‖ ≤ Dmax + η :=
    fun i hi s hs => (pc_defect_le hα0 hα1.le hLu hLt m hGhat hUhat hlip hUD hUiD hη hi hs).trans
      (by linarith [hD i hi])
  obtain ⟨h1, h2⟩ := pc_error_bound hα0 hα1 hLu (le_max_right (Dmax + η) 0) m hu hUc hGint
    hUhat hlip' huD hUD (fun i hi s hs => (hdef i hi s hs).trans (le_max_left _ _)) hd
  -- `D_max + η ≥ 0` when there is a cell, and `C_T = 0` when there is none.
  have hkey : kernelInt α T * mittagLeffler α (Lu * T ^ α) * max (Dmax + η) 0 =
      kernelInt α T * mittagLeffler α (Lu * T ^ α) * (Dmax + η) := by
    rcases Nat.eq_zero_or_pos m.N with hN | hN
    · have hT : T = 0 := by rw [← m.t_last, hN, m.t_zero]
      rw [hT, kernelInt_zero hα0, zero_mul, zero_mul, zero_mul]
    · have h0 := hdef 0 hN (m.t 0) ⟨le_rfl, (m.lt_succ 0 hN).le⟩
      rw [max_eq_left ((norm_nonneg _).trans h0)]
  rw [hkey] at h1 h2
  exact ⟨h1, h2⟩

/-- **Theorem F.1, error bounds.** Let `U_i` be computed states on a mesh, `G_i = f(U_i, t_i)`,
`I_h G` the piecewise linear interpolant (3.2) and `Û(t) = u₀ + ∫₀ᵗ K_α(t - s) (I_h G)(s) ds`
the continuous approximation (8.5). Assume (Lip_{u,t}) with `L_u, L_t ≥ 0` on a set containing
the ranges of `u` and `Û` and the computed states. Let `d_max` bound
`d_i = |Û(t_i) - U_i|` and `D_max` bound `D_i = H_i + L_u max{d_i, d_{i+1}}`, where `H_i` is the
computable indicator (F.1). Then, with `C_T = K_{α+1}(T) E_α(L_u T^α)`,
`‖Û - u‖_∞ ≤ C_T D_max` and `max_i |U_i - u(t_i)| ≤ d_max + C_T D_max`.

Unlike `pc_error_bound`, the defect bound, the continuity of `Û` and the integrability of
`K_α(t - ·) I_h G` are proved here. -/
theorem pc_error_bound_computable [CompleteSpace E] {Lu Lt dmax Dmax : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hLu : 0 ≤ Lu) (hLt : 0 ≤ Lt) (m : Mesh T) {f : E → ℝ → E} {u0 : E}
    {u Uhat Ghat : ℝ → E} {U G : ℕ → E} {D : Set E} (hu : IsVolterraSolution α T f u0 u)
    (hG : ∀ i ≤ m.N, G i = f (U i) (m.t i))
    (hGhat : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      Ghat s = G i + ((s - m.t i) / m.h i) • (G (i + 1) - G i))
    (hUhat : ∀ t ∈ Icc 0 T, Uhat t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • Ghat s)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ Lu * ‖x - y‖ + Lt * |s - r|)
    (huD : ∀ t ∈ Icc 0 T, u t ∈ D) (hUD : ∀ t ∈ Icc 0 T, Uhat t ∈ D)
    (hUiD : ∀ i ≤ m.N, U i ∈ D) (hd : ∀ i ≤ m.N, ‖Uhat (m.t i) - U i‖ ≤ dmax)
    (hD : ∀ i < m.N, pcDefectBound α Lu Lt m.t G (fun j => ‖Uhat (m.t j) - U j‖) i ≤ Dmax) :
    (∀ t ∈ Icc 0 T, ‖Uhat t - u t‖ ≤ kernelInt α T * mittagLeffler α (Lu * T ^ α) * Dmax) ∧
    ∀ i ≤ m.N, ‖U i - u (m.t i)‖ ≤ dmax + kernelInt α T * mittagLeffler α (Lu * T ^ α) * Dmax := by
  have h := pc_error_bound_of_data (η := 0) hα0 hα1 hLu hLt m hu hGhat hUhat hlip huD hUD hUiD
    (fun i hi => by rw [hG i hi, sub_self, norm_zero]) hd hD
  simpa only [add_zero] using h

/-- **Theorem F.1, guaranteed accuracy.** Under the hypotheses of `pc_error_bound_computable`,
if every node passes the first test (F.2), `d_i ≤ tol/(2(1 + C_T L_u))`, and every cell passes
the second, `C_T H_i ≤ tol/2`, then both `Û` and the computed states have absolute error at
most `tol`. -/
theorem pc_acceptance_error_computable [CompleteSpace E] {Lu Lt tol : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hLu : 0 ≤ Lu) (hLt : 0 ≤ Lt) (m : Mesh T) {f : E → ℝ → E} {u0 : E}
    {u Uhat Ghat : ℝ → E} {U G : ℕ → E} {D : Set E} (hu : IsVolterraSolution α T f u0 u)
    (hG : ∀ i ≤ m.N, G i = f (U i) (m.t i))
    (hGhat : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      Ghat s = G i + ((s - m.t i) / m.h i) • (G (i + 1) - G i))
    (hUhat : ∀ t ∈ Icc 0 T, Uhat t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • Ghat s)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ Lu * ‖x - y‖ + Lt * |s - r|)
    (huD : ∀ t ∈ Icc 0 T, u t ∈ D) (hUD : ∀ t ∈ Icc 0 T, Uhat t ∈ D)
    (hUiD : ∀ i ≤ m.N, U i ∈ D)
    (htest_d : ∀ i ≤ m.N, ‖Uhat (m.t i) - U i‖ ≤
      tol / (2 * (1 + kernelInt α T * mittagLeffler α (Lu * T ^ α) * Lu)))
    (htest_H : ∀ i < m.N,
      kernelInt α T * mittagLeffler α (Lu * T ^ α) * pcIndicator α Lu Lt m.t G i ≤ tol / 2) :
    (∀ t ∈ Icc 0 T, ‖Uhat t - u t‖ ≤ tol) ∧ ∀ i ≤ m.N, ‖U i - u (m.t i)‖ ≤ tol := by
  set CT := kernelInt α T * mittagLeffler α (Lu * T ^ α) with hCTdef
  have hT0 : 0 ≤ T := m.T_nonneg
  have hCT : 0 ≤ CT := mul_nonneg (kernelInt_nonneg hα0 hT0)
    (mittagLeffler_nonneg hα0 (mul_nonneg hLu (rpow_nonneg hT0 α)))
  set δ := tol / (2 * (1 + CT * Lu)) with hδdef
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (htest_d 0 (Nat.zero_le _))
  rcases Nat.eq_zero_or_pos m.N with hN | hN
  · -- Without cells, `T = 0` and `C_T = 0`.
    have hT : T = 0 := by rw [← m.t_last, hN, m.t_zero]
    have hCT0 : CT = 0 := by rw [hCTdef, hT, kernelInt_zero hα0, zero_mul]
    have htol : δ ≤ tol := by
      rw [hδdef, hCT0, zero_mul, add_zero, mul_one]
      have : 0 ≤ tol := by
        have := hδ
        rw [hδdef, hCT0, zero_mul, add_zero, mul_one] at this
        linarith
      linarith
    obtain ⟨h1, h2⟩ := pc_error_bound_computable (Dmax := 0) hα0 hα1 hLu hLt m hu hG hGhat
      hUhat hlip huD hUD hUiD htest_d (fun i hi => absurd hi (by omega))
    rw [← hCTdef, hCT0, zero_mul] at h1 h2
    exact ⟨fun t ht => (h1 t ht).trans (hδ.trans htol),
      fun i hi => (h2 i hi).trans (by linarith)⟩
  · -- `H_max` is attained on some cell `i₀`.
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (range m.N) (pcIndicator α Lu Lt m.t G)
      (nonempty_range_iff.mpr hN.ne')
    have hDH : ∀ i < m.N, pcDefectBound α Lu Lt m.t G (fun j => ‖Uhat (m.t j) - U j‖) i ≤
        pcIndicator α Lu Lt m.t G i₀ + Lu * δ := by
      intro i hi
      have h1 := hmax i (Finset.mem_range.mpr hi)
      have h2 : max ‖Uhat (m.t i) - U i‖ ‖Uhat (m.t (i + 1)) - U (i + 1)‖ ≤ δ :=
        max_le (htest_d i hi.le) (htest_d (i + 1) hi)
      simp only [pcDefectBound]
      nlinarith [mul_le_mul_of_nonneg_left h2 hLu]
    obtain ⟨h1, h2⟩ := pc_error_bound_computable hα0 hα1 hLu hLt m hu hG hGhat hUhat hlip huD
      hUD hUiD htest_d hDH
    have htol := pc_acceptance_tolerance hCT hLu le_rfl le_rfl
      (htest_H i₀ (Finset.mem_range.mp hi₀))
    exact ⟨fun t ht => (h1 t ht).trans (by linarith), fun i hi => (h2 i hi).trans htol⟩

/-! ### Properties of the computable quantities of Appendix F -/

/-- `F(t_k)` is the integral in the definition of `F`: if `I_h G` is the interpolant (3.2), then
`F(t_k) = |G_0| K_{α+1}(t_k) + ∫₀^{t_k} K_{α+1}(t_k - s) |(I_h G)'(s)| ds`. The derivative
exists off the nodes, a null set, and equals the slope `(G_{j+1} - G_j)/h_j` on cell `j`. -/
theorem slopeMajorant_eq_integral (hα : 0 < α) (m : Mesh T) {G : ℕ → E} {Ghat : ℝ → E}
    (hGhat : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      Ghat s = G i + ((s - m.t i) / m.h i) • (G (i + 1) - G i))
    {k : ℕ} (hk : k ≤ m.N) :
    slopeMajorant α m.t G k = ‖G 0‖ * kernelInt α (m.t k) +
      ∫ s in (0 : ℝ)..m.t k, kernelInt α (m.t k - s) * ‖deriv Ghat s‖ := by
  have hα1 : 0 < α + 1 := by linarith
  -- On the open cell `j`, `(I_h G)' = S_j`.
  have hderiv : ∀ j < m.N, ∀ s ∈ Ioo (m.t j) (m.t (j + 1)), deriv Ghat s = m.slope G j := by
    intro j hj s hs
    have hφ : HasDerivAt (fun x => G j + ((x - m.t j) / m.h j) • (G (j + 1) - G j))
        (m.slope G j) s := by
      have h := ((((hasDerivAt_id s).sub_const (m.t j)).div_const (m.h j)).smul_const
        (G (j + 1) - G j)).const_add (G j)
      convert h using 1
      · rfl
      · simp only [Mesh.slope, one_div]
    have heq : Filter.EventuallyEq (nhds s) Ghat
        (fun x => G j + ((x - m.t j) / m.h j) • (G (j + 1) - G j)) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
      exact hGhat j hj x ⟨hx.1.le, hx.2.le⟩
    exact (hφ.congr_of_eventuallyEq heq).deriv
  have hcell : ∀ j < k, IntervalIntegrable (fun s => kernelInt α (m.t k - s) * ‖deriv Ghat s‖)
      volume (m.t j) (m.t (j + 1)) ∧
      ∫ s in m.t j..m.t (j + 1), kernelInt α (m.t k - s) * ‖deriv Ghat s‖ =
        ab1Weight (α + 1) m.t k j * ‖m.slope G j‖ := by
    intro j hj
    have hle := (m.lt_succ j (by omega)).le
    have hφ : IntervalIntegrable (fun s => kernelInt α (m.t k - s)) volume
        (m.t j) (m.t (j + 1)) := by
      simpa only [kernel_add_one] using intervalIntegrable_kernel hα1 (m.t k) (m.t j) (m.t (j + 1))
    obtain ⟨h1, h2⟩ := intervalIntegral_smul_of_eqOn_Ioo (c := ‖m.slope G j‖)
      (Hh := fun s => ‖deriv Ghat s‖) hle hφ (fun r hr => by rw [hderiv j (by omega) r hr])
    simp only [smul_eq_mul] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2, ab1Weight_eq_integral hα1]
    simp only [kernel_add_one]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (fun j hj => (hcell j hj).1)
  rw [m.t_zero] at hsum
  rw [slopeMajorant, ← hsum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [(hcell j (Finset.mem_range.mp hj)).2,
    norm_slope m G (by have := Finset.mem_range.mp hj; omega)]

omit [NormedSpace ℝ E] in
/-- If `|G_j| ≤ M` for `j ≤ i + 1`, as (8.6) gives, the indicator (F.1) satisfies
`H_i ≤ 2 L_u M K_{α+1}(h_i/2) + L_t h_i/2`. This is the bound on `H_{k-1}` that
`pc_acceptance_terminates` assumes for a trial of length `h`. -/
lemma pcIndicator_le {Lu Lt M : ℝ} (hα : 0 < α) (hLu : 0 ≤ Lu) {t : ℕ → ℝ} {G : ℕ → E}
    {i : ℕ} (hti : t i ≤ t (i + 1)) (hG : ∀ j ≤ i + 1, ‖G j‖ ≤ M) :
    pcIndicator α Lu Lt t G i ≤
      2 * Lu * M * kernelInt α ((t (i + 1) - t i) / 2) + Lt * (t (i + 1) - t i) / 2 := by
  have hMax : forcingMax G (i + 1) ≤ M :=
    Finset.sup'_le _ _ fun j hj => hG j (by have := Finset.mem_range.mp hj; omega)
  have hK := kernelInt_nonneg hα (by linarith : 0 ≤ (t (i + 1) - t i) / 2)
  have hmin := min_le_right (slopeMajorant α t G (i + 1) - slopeMajorant α t G i)
    (2 * forcingMax G (i + 1) * kernelInt α ((t (i + 1) - t i) / 2))
  have h1 : Lu * min (slopeMajorant α t G (i + 1) - slopeMajorant α t G i)
      (2 * forcingMax G (i + 1) * kernelInt α ((t (i + 1) - t i) / 2)) ≤
      Lu * (2 * M * kernelInt α ((t (i + 1) - t i) / 2)) :=
    mul_le_mul_of_nonneg_left (hmin.trans (by nlinarith)) hLu
  rw [pcIndicator]
  linarith

/-- At the nodes the continuous PC approximation is the AM2 quadrature of the data:
`Û(t_k) = u₀ + ∑_{j ≤ k} A^{AM2}_{k,j} G_j`. -/
lemma pcApprox_node [CompleteSpace E] (hα : 0 < α) (m : Mesh T) {G : ℕ → E}
    {Ghat Uhat : ℝ → E} {u0 : E}
    (hGhat : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      Ghat s = G i + ((s - m.t i) / m.h i) • (G (i + 1) - G i))
    (hUhat : ∀ t ∈ Icc 0 T, Uhat t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • Ghat s)
    {k : ℕ} (hk : k ≤ m.N) :
    Uhat (m.t k) = u0 + am2Quad α m.t G k := by
  rw [hUhat _ ⟨m.t_nonneg hk, m.t_le_T hk⟩]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [m.t_zero, intervalIntegral.integral_same, am2Quad_zero]
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [integral_kernel_linInterp hα m hGhat (by omega : i < m.N)
      ⟨(m.lt_succ i (by omega)).le, le_rfl⟩, m.am2Quad_eq hα G hk, cellConv,
      Finset.sum_range_succ, sub_self, kernelIntTwo_zero hα, sub_zero]
    simp only [kernelInt_add_one]

/-- **Identity (8.5).** For the PC values, `Û(t_k) - U_k = C_{k,k} (G_k - f(V^P_k, t_k))` with
`C_{k,k} = h_{k-1}^α/Γ(2+α)`, so
`d_k = |Û(t_k) - U_k| = h_{k-1}^α/Γ(2+α) |G_k - f(V^P_k, t_k)|` for `k ≥ 1`. -/
theorem pc_nodal_discrepancy [CompleteSpace E] (hα : 0 < α) (m : Mesh T) {f : E → ℝ → E}
    {u0 : E} {U G : ℕ → E} {Ghat Uhat : ℝ → E} (hU : IsPCSolution α m f u0 U)
    (hG : ∀ i ≤ m.N, G i = f (U i) (m.t i))
    (hGhat : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      Ghat s = G i + ((s - m.t i) / m.h i) • (G (i + 1) - G i))
    (hUhat : ∀ t ∈ Icc 0 T, Uhat t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • Ghat s)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m.N) :
    ‖Uhat (m.t k) - U k‖ =
      m.h (k - 1) ^ α / Gamma (2 + α) * ‖G k - f (pcPredictor α m.t f u0 U k) (m.t k)‖ := by
  have hquad : am2Quad α m.t G k = am2Quad α m.t (fun j => f (U j) (m.t j)) k :=
    Finset.sum_congr rfl fun j hj => by
      rw [hG j (by have := Finset.mem_range.mp hj; omega)]
  have h := hU.sub_am2Quad hk1 hk
  have hw := m.am2Weight_diag hα hk1 hk
  have hw0 : 0 ≤ m.h (k - 1) ^ α / Gamma (α + 2) :=
    div_nonneg (rpow_nonneg (m.h_pos (by omega)).le _) (Gamma_pos_of_pos (by linarith)).le
  rw [pcApprox_node hα m hGhat hUhat hk, hquad]
  have heq : u0 + am2Quad α m.t (fun j => f (U j) (m.t j)) k - U k =
      am2Weight α m.t k k • (f (U k) (m.t k) - f (pcPredictor α m.t f u0 U k) (m.t k)) := by
    rw [← neg_sub, h, ← smul_neg, neg_sub]
  rw [heq, norm_smul, hw, Real.norm_of_nonneg hw0, hG k hk, add_comm 2 α]

/-- Under (8.6), `|f(U_k, t_k)| ≤ M` and `|f(V^P_k, t_k)| ≤ M`, the nodal discrepancy of the PC
values satisfies `d_k ≤ 2 M h_{k-1}^α/Γ(2+α)`. This is the bound on `d_k` that
`pc_acceptance_terminates` assumes for a trial of length `h`. -/
theorem pc_nodal_discrepancy_le [CompleteSpace E] {M : ℝ} (hα : 0 < α) (m : Mesh T)
    {f : E → ℝ → E} {u0 : E} {U G : ℕ → E} {Ghat Uhat : ℝ → E} (hU : IsPCSolution α m f u0 U)
    (hG : ∀ i ≤ m.N, G i = f (U i) (m.t i))
    (hGhat : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      Ghat s = G i + ((s - m.t i) / m.h i) • (G (i + 1) - G i))
    (hUhat : ∀ t ∈ Icc 0 T, Uhat t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • Ghat s)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m.N)
    (hM : ‖f (U k) (m.t k)‖ ≤ M ∧ ‖f (pcPredictor α m.t f u0 U k) (m.t k)‖ ≤ M) :
    ‖Uhat (m.t k) - U k‖ ≤ 2 * M * m.h (k - 1) ^ α / Gamma (2 + α) := by
  rw [pc_nodal_discrepancy hα m hU hG hGhat hUhat hk1 hk, hG k hk]
  have hc : 0 ≤ m.h (k - 1) ^ α / Gamma (2 + α) :=
    div_nonneg (rpow_nonneg (m.h_pos (by omega)).le _) (Gamma_pos_of_pos (by linarith)).le
  have hn : ‖f (U k) (m.t k) - f (pcPredictor α m.t f u0 U k) (m.t k)‖ ≤ 2 * M :=
    (norm_sub_le _ _).trans (by linarith [hM.1, hM.2])
  calc m.h (k - 1) ^ α / Gamma (2 + α) *
        ‖f (U k) (m.t k) - f (pcPredictor α m.t f u0 U k) (m.t k)‖ ≤
        m.h (k - 1) ^ α / Gamma (2 + α) * (2 * M) := mul_le_mul_of_nonneg_left hn hc
    _ = 2 * M * m.h (k - 1) ^ α / Gamma (2 + α) := by ring

/-! ### Corollary 8.4 -/

/-- The jumps of the left-endpoint interpolant: `J_0 = G_0` and `J_j = G_j - G_{j-1}` for
`j ≥ 1`. -/
def jump (G : ℕ → E) : ℕ → E
  | 0 => G 0
  | j + 1 => G (j + 1) - G j

/-- `V_i = ∑_{j ≤ i} |J_j| (K_{α+1}(t_{i+1} - t_j) - K_{α+1}(t_i - t_j))`. -/
noncomputable def ab1Variation (α : ℝ) (t : ℕ → ℝ) (G : ℕ → E) (i : ℕ) : ℝ :=
  ∑ j ∈ range (i + 1), ‖jump G j‖ * (kernelInt α (t (i + 1) - t j) - kernelInt α (t i - t j))

/-- The computable defect bound of Corollary 8.4,
`D_i = L_u min{V_i, 2 M_i K_{α+1}(h_i)} + L_t h_i`, with `M_i = max_{0 ≤ j ≤ i} |G_j|`. -/
noncomputable def ab1DefectBound (α Lu Lt : ℝ) (t : ℕ → ℝ) (G : ℕ → E) (i : ℕ) : ℝ :=
  Lu * min (ab1Variation α t G i) (2 * forcingMax G i * kernelInt α (t (i + 1) - t i)) +
    Lt * (t (i + 1) - t i)

/-- The cell convolution in jump form: on cell `i`,
`∑_{j<i} (K_{α+1}(τ - t_j) - K_{α+1}(τ - t_{j+1})) G_j + K_{α+1}(τ - t_i) G_i
= ∑_{j ≤ i} J_j K_{α+1}(τ - t_j)`. -/
lemma cellConv_eq_sum_jump (t : ℕ → ℝ) (G : ℕ → E) (i : ℕ) (τ : ℝ) :
    cellConv α t G i τ = ∑ j ∈ range (i + 1), kernelInt α (τ - t j) • jump G j := by
  rw [cellConv, sum_range_sub_smul_eq_abel (fun j => kernelInt α (τ - t j)) G i,
    Finset.sum_range_succ']
  simp only [jump]
  abel

/-- On cell `i`, `|Û(τ) - Û(t_i)| ≤ V_i` for the continuous AB1 approximation, written as
`u₀ + cellConv α`. Each kernel factor `K_{α+1}(τ - t_j)` is nondecreasing in `τ`. -/
lemma norm_cellConv_sub_le_ab1Variation (hα : 0 < α) (m : Mesh T) (G : ℕ → E) {i : ℕ}
    (hi : i < m.N) {τ : ℝ} (hτ : τ ∈ Icc (m.t i) (m.t (i + 1))) :
    ‖cellConv α m.t G i τ - cellConv α m.t G i (m.t i)‖ ≤ ab1Variation α m.t G i := by
  rw [cellConv_eq_sum_jump, cellConv_eq_sum_jump, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have htj : m.t j ≤ m.t i := m.t_le_t hj hi.le
  have h1 : kernelInt α (m.t i - m.t j) ≤ kernelInt α (τ - m.t j) :=
    kernelInt_le_kernelInt hα (by linarith) (by linarith [hτ.1])
  have h2 : kernelInt α (τ - m.t j) ≤ kernelInt α (m.t (i + 1) - m.t j) :=
    kernelInt_le_kernelInt hα (by linarith [hτ.1]) (by linarith [hτ.2])
  rw [← sub_smul, norm_smul, Real.norm_of_nonneg (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (sub_le_sub_right h2 (kernelInt α (m.t i - m.t j)))
    (norm_nonneg (jump G j))]

/-- **Corollary 8.4** (a computable error bound for an AB1 trajectory). Let `U` be the AB1
values on a mesh, `G_i = f(U_i, t_i)`, `Ḡ = G_i` on each cell `[t_i, t_{i+1})`, and
`Û(t) = u₀ + ∫₀ᵗ K_α(t - s) Ḡ(s) ds` the continuous AB1 approximation (8.2). Assume
(Lip_{u,t}) with `L_u, L_t ≥ 0` on a set containing the ranges of `u` and `Û`, and let `D_max`
bound the computable quantities `D_i = L_u min{V_i, 2 M_i K_{α+1}(h_i)} + L_t h_i`
(`ab1DefectBound`). Then `Û(t_i) = U_i` and
`max_i |U_i - u(t_i)| ≤ ‖Û - u‖_∞ ≤ E_α(L_u T^α) K_{α+1}(T) D_max`.

Unlike `ab1_trajectory_error`, the defect bound, the continuity of `Û` and the integrability of
`K_α(t - ·) Ḡ` are proved here. -/
theorem ab1_trajectory_error_computable [CompleteSpace E] {Lu Lt Dmax : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hLu : 0 ≤ Lu) (hLt : 0 ≤ Lt) (m : Mesh T) {f : E → ℝ → E} {u0 : E}
    {u Uhat Gbar : ℝ → E} {U : ℕ → E} {D : Set E} (hu : IsVolterraSolution α T f u0 u)
    (hU : IsAB1Solution α m f u0 U)
    (hGbar : ∀ i < m.N, ∀ s ∈ Ico (m.t i) (m.t (i + 1)), Gbar s = f (U i) (m.t i))
    (hUhat : ∀ t ∈ Icc 0 T, Uhat t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • Gbar s)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ Lu * ‖x - y‖ + Lt * |s - r|)
    (huD : ∀ t ∈ Icc 0 T, u t ∈ D) (hUD : ∀ t ∈ Icc 0 T, Uhat t ∈ D)
    (hD : ∀ i < m.N, ab1DefectBound α Lu Lt m.t (fun j => f (U j) (m.t j)) i ≤ Dmax) :
    (∀ n ≤ m.N, Uhat (m.t n) = U n) ∧
    (∀ t ∈ Icc 0 T, ‖Uhat t - u t‖ ≤ mittagLeffler α (Lu * T ^ α) * kernelInt α T * Dmax) ∧
    ∀ n ≤ m.N, ‖U n - u (m.t n)‖ ≤ mittagLeffler α (Lu * T ^ α) * kernelInt α T * Dmax := by
  set G : ℕ → E := fun j => f (U j) (m.t j) with hGdef
  have hGbar' : ∀ i < m.N, ∀ s ∈ Ico (m.t i) (m.t (i + 1)), Gbar s = G i := hGbar
  have hGint : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun s => kernel α (t - s) • Gbar s) volume 0 t := fun t ht =>
    m.intervalIntegrable_smul_cellFun hGbar' ht (intervalIntegrable_kernel hα0 t 0 t)
  -- On cell `i`, `Û = u₀ + cellConv α`.
  have hcellU : ∀ i < m.N, ∀ τ ∈ Icc (m.t i) (m.t (i + 1)),
      Uhat τ = u0 + cellConv α m.t G i τ := by
    intro i hi τ hτ
    rw [hUhat τ ⟨(m.t_nonneg hi.le).trans hτ.1, hτ.2.trans (m.t_le_T (by omega))⟩]
    congr 1
    exact m.kernelConv_eq_cellConv hα0 hGbar' hi hτ
  have hUc : ContinuousOn Uhat (Icc 0 T) := continuousOn_Icc_of_forall_cell m fun i hi =>
    (continuous_const.add (continuous_cellConv hα0 m.t G i)).continuousOn.congr (hcellU i hi)
  -- At the nodes the integral is the AB1 sum.
  have hnode : ∀ n ≤ m.N, Uhat (m.t n) = U n := by
    intro n hn
    rw [hUhat (m.t n) ⟨m.t_nonneg hn, m.t_le_T hn⟩, integral_kernel_piecewise hα0 m hGbar hn]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      rw [Finset.sum_range_zero, add_zero, hU.1]
    · rw [hU.2 n hpos hn, ab1Sum]
  have hlip' : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ Lu * ‖x - y‖ :=
    fun x hx y hy s hs => by simpa using hlip x hx y hy s hs s hs
  -- The defect bound on each cell.
  have hdef : ∀ i < m.N, ∀ s ∈ Ico (m.t i) (m.t (i + 1)),
      ‖f (Uhat s) s - f (U i) (m.t i)‖ ≤ ab1DefectBound α Lu Lt m.t G i := by
    intro i hi s hs
    have hsI : s ∈ Icc (m.t i) (m.t (i + 1)) := ⟨hs.1, hs.2.le⟩
    have hti : m.t i ∈ Icc (m.t i) (m.t (i + 1)) := ⟨le_rfl, (m.lt_succ i hi).le⟩
    have hti0 : 0 ≤ m.t i := m.t_nonneg hi.le
    have hsT : s ∈ Icc 0 T := ⟨hti0.trans hs.1, hs.2.le.trans (m.t_le_T (by omega))⟩
    have htiT : m.t i ∈ Icc 0 T := ⟨hti0, m.t_le_T hi.le⟩
    have hV : ‖Uhat s - U i‖ ≤ ab1Variation α m.t G i := by
      rw [← hnode i hi.le, hcellU i hi s hsI, hcellU i hi (m.t i) hti, add_sub_add_left_eq_sub]
      exact norm_cellConv_sub_le_ab1Variation hα0 m G hi hsI
    have hMi := forcingMax_nonneg G i
    have hK : ‖Uhat s - U i‖ ≤ 2 * forcingMax G i * kernelInt α (m.t (i + 1) - m.t i) := by
      rw [← hnode i hi.le]
      have hconv : Uhat s - Uhat (m.t i) = kernelConv α Gbar s - kernelConv α Gbar (m.t i) := by
        rw [hUhat s hsT, hUhat (m.t i) htiT, add_sub_add_left_eq_sub]
        rfl
      rw [hconv]
      refine (norm_kernelConv_sub_le_two_mul hα0 hα1.le hMi hti0 hs.1 (hGint s hsT) (hGint _ htiT)
        fun r hr => ?_).trans ?_
      · obtain ⟨j, hji, hrj⟩ := exists_cell_Ico_le m hi hr.1.le (hr.2.trans hs.2)
        rw [hGbar' j (by omega) r hrj]
        exact norm_le_forcingMax G hji
      · exact mul_le_mul_of_nonneg_left
          (kernelInt_le_kernelInt hα0 (by linarith [hs.1]) (by linarith [hs.2])) (by linarith)
    have hUiD : U i ∈ D := hnode i hi.le ▸ hUD _ htiT
    calc ‖f (Uhat s) s - f (U i) (m.t i)‖ ≤ Lu * ‖Uhat s - U i‖ + Lt * |s - m.t i| :=
          hlip _ (hUD s hsT) _ hUiD s hsT _ htiT
      _ ≤ Lu * min (ab1Variation α m.t G i)
            (2 * forcingMax G i * kernelInt α (m.t (i + 1) - m.t i)) +
          Lt * (m.t (i + 1) - m.t i) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (le_min hV hK) hLu) ?_
        rw [abs_of_nonneg (by linarith [hs.1])]
        exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hLt
  obtain ⟨-, h1, h2⟩ := ab1_trajectory_error hα0 hα1 hLu (le_max_right Dmax 0) m hu hU hGbar
    hUhat hUc hGint hlip' huD hUD
    (fun i hi s hs => (hdef i hi s hs).trans ((hD i hi).trans (le_max_left _ _)))
  -- `D_max ≥ 0` when there is a cell, and `K_{α+1}(T) = 0` when there is none.
  have hkey : mittagLeffler α (Lu * T ^ α) * kernelInt α T * max Dmax 0 =
      mittagLeffler α (Lu * T ^ α) * kernelInt α T * Dmax := by
    rcases Nat.eq_zero_or_pos m.N with hN | hN
    · have hT : T = 0 := by rw [← m.t_last, hN, m.t_zero]
      rw [hT, kernelInt_zero hα0, mul_zero, zero_mul, zero_mul]
    · have h0 := hdef 0 hN (m.t 0) ⟨le_rfl, m.lt_succ 0 hN⟩
      rw [max_eq_left ((norm_nonneg _).trans (h0.trans (hD 0 hN)))]
  rw [hkey] at h1 h2
  exact ⟨hnode, h1, h2⟩

end CaputoDiffEq.ComputableBounds
