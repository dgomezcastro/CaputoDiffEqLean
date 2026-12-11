import CaputoDiffEq.DerivativesAM2PC
import CaputoDiffEq.SecondDerivativeBound

set_option autoImplicit false

/-!
# Remarks 3.2 and 3.3, and Lemma 3.4 under the hypotheses of the manuscript (Section 3)

`CaputoDiffEq.Consistency` proves Lemma 3.1 (`ab1_consistency`), the bound (3.9) of Lemma 3.4
with hypotheses on the forcing (`am2_consistency`) and inequality (3.11) (`pc_consistency`).
This file proves the two remarks of Section 3 and states Lemma 3.4 with the hypotheses of the
manuscript. The numbering is that of the current manuscript. The forcing is
`g(t) = f(u(t), t)`, the AB1 residual is `R^{AB1}_k = u₀ + ∑_{i<k} A_{k,i} g(t_i) - u(t_k)`, and
`u(t_k) = u₀ + ∫₀^{t_k} K_α(t_k - s) g(s) ds`. The states lie in a real normed space `E`,
complete where integrals appear, which covers `ℝ^d`.

## Remark 3.2

* `IsHolderConst α g a b H` says that `‖g(s) - g(r)‖ ≤ H (s - r)^α` for `a ≤ r ≤ s ≤ b`, and
  `holderSeminorm α g a b` is `[g]_{C^α([a, b])}`, the least such `H` when one exists
  (`isHolderConst_holderSeminorm`, `holderSeminorm_le`).
* Hölder forcing: the cell maximum in (3.3) is at most `h_i^α [g]_{C^α([t_i, t_{i+1}])}`
  (`cell_sub_le_holderSeminorm`), so
  `|R^{AB1}_k| ≤ ∑_{i<k} A_{k,i} h_i^α [g]_{C^α([t_i, t_{i+1}])}` (`ab1_consistency_holder`)
  `≤ K_{α+1}(t_k) max_{i<k} h_i^α [g]_{C^α([t_i, t_{i+1}])}` (`ab1_consistency_holder_max`).
* Weighted derivative bound: for `g` continuous on `[0, T]` and `C¹` on `(0, T]`, with
  `t^{1-α} ‖g'(t)‖ ≤ M_i` on `(t_i, t_{i+1})`, each `t_i < s ≤ t_{i+1}` satisfies
  `‖g(s) - g(t_i)‖ ≤ (M_i/α)(s^α - t_i^α) ≤ (M_i/α) h_i s^{α-1}` (`cell_sub_le_weighted`). On the
  first cell, `norm_sub_le_of_weighted_deriv` uses the continuity of `g` at zero. Bound (3.4) is
  `ab1_consistency_weighted` and `ab1_consistency_weighted_max`; its integral equals
  `Γ(α)/Γ(2α) t_k^{2α-1}` (`integral_rpow_mul_kernel`).
* On `[a, b] ⊆ (0, T]`, `[g]_{C^α([a, b])} ≤ ‖t^{1-α} g'‖_{L^∞(a, b)} a^{α-1} (b - a)^{1-α}`
  (`isHolderConst_of_weighted_deriv`, `holderSeminorm_le_of_weighted_deriv`). On intervals that
  start at zero this bound is infinite; `holderSeminorm_le_div_of_weighted_deriv` gives
  `[g]_{C^α([a, b])} ≤ ‖t^{1-α} g'‖_{L^∞(a, b)}/α` instead.
* Bound (3.5), with Hölder continuity on the first cell and ordinary derivatives on the later
  cells: `ab1_consistency_holder_first_cell`.

## Remark 3.3

* `am2StepMap α m f u0 U k` is the right-hand side of (AM2) at node `k` as a function of `U_k`.
  It depends only on `U_0, …, U_{k-1}` (`am2StepMap_congr`), and `U` solves AM2 exactly when each
  `U_k` is a fixed point (`isAM2Solution_iff`).
* Under (Lip) on `D × [0, T]`, the step map has Lipschitz constant at most `L A^{AM2}_{k,k}` on
  `D` (`am2StepMap_lipschitz`). By (3.7), `L A^{AM2}_{k,k} < 1` exactly when
  `h_{k-1} < h_*^{AM2}`, the critical step (3.8) (`am2CriticalStep`, `mul_am2Weight_lt_one_iff`).
* Under this step restriction there is at most one solution in `D` (`am2_step_unique`). If `E` is
  complete, `D` is closed and nonempty, and the step map sends `D` into itself, there is exactly
  one (`am2_step_exists`); in particular when `D = E` (`am2_step_existsUnique_univ`).
* For `f(x, t) = L x` with `L > 0` and `u₀ = 0`, the first step is the equation
  `(1 - L A^{AM2}_{1,1}) U_1 = 0` (`am2_first_step_linear`), which every `U_1` satisfies when
  `h_0 = h_*^{AM2}` (`am2_first_step_singular`). On the mesh `oneCellMesh` with the single cell
  `[0, h_*^{AM2}]`, every sequence with `U_0 = 0` solves AM2 (`am2_not_unique`).

## Lemma 3.4

`am2_consistency` assumes that `g` is continuous on `[0, T]` and `C²` on `(0, T]`, and takes the
bounds on `‖g(t) - g(0)‖` on the first cell and on `‖g''‖` on the later cells as hypotheses.
Here they are derived from the hypotheses of the manuscript: `f` is `C²` on an open set
containing the graph of `u` (`SecondDerivativeBound.C2NearGraph`, the library's form of
`f ∈ C²(Q̄ × [0, T])`), `u` solves the Volterra equation (`IsVolterraSolution`), and `u`
satisfies (Sol_2) (`SolutionRegularity 2`).

* `forcing_contDiffOn_Ioc`: `g` is `C²` on `(0, T]`; this uses only the `C²` part of (Sol_2).
* `am2_consistency_of_solutionRegularity`: bound (3.9), with
  `max_{0 ≤ t ≤ t_1} ‖g(t) - g(0)‖` (`oscFromZero`) and `‖g''‖_{L^∞(t_i, t_{i+1})}`
  (`secondDerivSup`), both finite (`norm_sub_le_oscFromZero`,
  `norm_deriv_deriv_le_secondDerivSup`).
* `am2_consistency_holder_of_solutionRegularity`: the alternative first term
  `A_{k,0} h_0^α [g]_{C^α([0, t_1])}`, with `[g]_{C^α([0, t_1])}` finite
  (`forcing_isHolderConst`). It uses the first-cell estimate of the proof,
  `‖g - I_h g‖ ≤ [g]_{C^α} h_0^α ((1 - θ) θ^α + θ (1 - θ)^α) ≤ [g]_{C^α} h_0^α`
  (`norm_sub_linearInterp_le_holder`), and `am2Residual_le_of_interp`, the part of the proof of
  `am2_consistency` that bounds the residual by cellwise interpolation errors.
* `am2_consistency_of_partial_bounds`: the later cells bounded explicitly by
  `F_tt + 2 F_ut M₁ t_i^{α-1} + F_uu (M₁ t_i^{α-1})² + F_u M₂ t_i^{α-2}`, through the chain rule
  `SecondDerivativeBound.forcing_second_deriv_bound`, where the `F` bound the partial derivatives
  of `f` on the graph of `u` and `M₁ = sup t^{1-α} ‖u'‖`, `M₂ = sup t^{2-α} ‖u''‖`.

## Comparison with the manuscript

Everything stated in Remarks 3.2 and 3.3 and in Lemma 3.4 is formalized.

* Remark 3.3 obtains existence from the contraction mapping theorem when `D` is closed and the
  step map sends `D` into itself. This also needs `D` nonempty, which the manuscript leaves
  implicit; `am2_step_exists` assumes it.
* Lemma 3.4 uses from (Sol_2) only that `u` is `C²` on `(0, T]`, which makes `g` of class `C²`
  there and its second derivative bounded on each cell `[t_i, t_{i+1}]` with `i ≥ 1`. The
  weighted bound on `u'` is used only to show that `[g]_{C^α([0, t_1])}` in the alternative first
  term is finite, and the weighted bound on `u''` only in the explicit bound
  `am2_consistency_of_partial_bounds`.
* The weighted estimates of Remark 3.2 use `α ≤ 1`, and the alternative first term of Lemma 3.4
  uses `α < 1`, through `forcing_deriv_bounds`; both are part of the standing assumption
  `0 < α < 1`. The bound (3.9) itself holds for every `α > 0`.
-/

open Real MeasureTheory intervalIntegral Set Finset Filter Topology

namespace CaputoDiffEq.SchemeRemarks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

/-! ### Hölder constants and the Hölder seminorm -/

/-- `H` is a Hölder constant of order `α` for `g` on `[a, b]`:
`‖g(s) - g(r)‖ ≤ H (s - r)^α` for `a ≤ r ≤ s ≤ b`. -/
def IsHolderConst (α : ℝ) (g : ℝ → E) (a b H : ℝ) : Prop :=
  ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, r ≤ s → ‖g s - g r‖ ≤ H * (s - r) ^ α

/-- The Hölder quotients `‖g(s) - g(r)‖ / (s - r)^α` for `a ≤ r < s ≤ b`. -/
def holderQuotients (α : ℝ) (g : ℝ → E) (a b : ℝ) : Set ℝ :=
  {q | ∃ r ∈ Icc a b, ∃ s ∈ Icc a b, r < s ∧ q = ‖g s - g r‖ / (s - r) ^ α}

/-- The Hölder seminorm `[g]_{C^α([a, b])}`, the supremum of the Hölder quotients. It is used
only for functions that have a Hölder constant on `[a, b]`. Then the supremum is finite, and it
is the least Hölder constant (`isHolderConst_holderSeminorm`, `holderSeminorm_le`). -/
noncomputable def holderSeminorm (α : ℝ) (g : ℝ → E) (a b : ℝ) : ℝ :=
  sSup (holderQuotients α g a b)

omit [NormedSpace ℝ E] in
/-- A Hölder constant on `[a, b]` is a Hölder constant on every subinterval. -/
lemma IsHolderConst.mono {g : ℝ → E} {a b a' b' H : ℝ} (h : IsHolderConst α g a b H)
    (ha : a ≤ a') (hb : b' ≤ b) : IsHolderConst α g a' b' H :=
  fun r hr s hs hrs => h r ⟨ha.trans hr.1, hr.2.trans hb⟩ s ⟨ha.trans hs.1, hs.2.trans hb⟩ hrs

omit [NormedSpace ℝ E] in
/-- The Hölder seminorm is nonnegative. -/
lemma holderSeminorm_nonneg (α : ℝ) (g : ℝ → E) (a b : ℝ) : 0 ≤ holderSeminorm α g a b := by
  apply Real.sSup_nonneg
  rintro q ⟨r, -, s, -, hrs, rfl⟩
  exact div_nonneg (norm_nonneg _) (rpow_nonneg (sub_nonneg.mpr hrs.le) _)

omit [NormedSpace ℝ E] in
/-- Each Hölder quotient is at most every Hölder constant. -/
lemma holderQuotients_le {g : ℝ → E} {a b H : ℝ} (h : IsHolderConst α g a b H) :
    ∀ q ∈ holderQuotients α g a b, q ≤ H := by
  rintro q ⟨r, hr, s, hs, hrs, rfl⟩
  rw [div_le_iff₀ (rpow_pos_of_pos (sub_pos.mpr hrs) _)]
  exact h r hr s hs hrs.le

omit [NormedSpace ℝ E] in
/-- The Hölder seminorm is at most every nonnegative Hölder constant. -/
lemma holderSeminorm_le {g : ℝ → E} {a b H : ℝ} (h : IsHolderConst α g a b H) (hH : 0 ≤ H) :
    holderSeminorm α g a b ≤ H :=
  Real.sSup_le (holderQuotients_le h) hH

omit [NormedSpace ℝ E] in
/-- If `g` has a Hölder constant on `[a, b]`, then `[g]_{C^α([a, b])}` is a Hölder constant
too, the least one. -/
lemma isHolderConst_holderSeminorm {g : ℝ → E} {a b H : ℝ} (h : IsHolderConst α g a b H) :
    IsHolderConst α g a b (holderSeminorm α g a b) := by
  intro r hr s hs hrs
  rcases hrs.eq_or_lt with rfl | hlt
  · rw [sub_self, norm_zero]
    exact mul_nonneg (holderSeminorm_nonneg α g a b) (rpow_nonneg (sub_self r).ge _)
  · have hq := le_csSup ⟨H, holderQuotients_le h⟩ (⟨r, hr, s, hs, hlt, rfl⟩ :
      ‖g s - g r‖ / (s - r) ^ α ∈ holderQuotients α g a b)
    rwa [div_le_iff₀ (rpow_pos_of_pos (sub_pos.mpr hlt) _)] at hq

omit [NormedSpace ℝ E] in
/-- A function with a Hölder constant of positive order on `[a, b]` is continuous there. -/
lemma IsHolderConst.continuousOn (hα : 0 < α) {g : ℝ → E} {a b H : ℝ}
    (h : IsHolderConst α g a b H) : ContinuousOn g (Icc a b) := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _)
    (g := fun y => H * |y - x| ^ α) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h x hx y hy hxy
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
      exact h y hy x hx hyx
  · have hc : Continuous fun y : ℝ => H * |y - x| ^ α :=
      continuous_const.mul ((continuous_id.sub continuous_const).abs.rpow_const
        fun _ => Or.inr hα.le)
    have := (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := Icc a b))
    simpa [zero_rpow hα.ne'] using this

/-! ### Remark 3.2: Hölder forcing -/

/-- If `x_i ≤ B` for each `i < k`, then `∑_{i<k} A_{k,i} x_i ≤ K_{α+1}(t_k) B`, because the
AB1 weights of row `k` are nonnegative and add up to `K_{α+1}(t_k)`. -/
lemma sum_ab1Weight_mul_le (hα : 0 < α) (m : Mesh T) {k : ℕ} (hk : k ≤ m.N) {x : ℕ → ℝ}
    {B : ℝ} (hx : ∀ i < k, x i ≤ B) :
    ∑ i ∈ range k, ab1Weight α m.t k i * x i ≤ kernelInt α (m.t k) * B := by
  rw [← m.sum_ab1Weight hα k, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i (mem_range.mp hi))
    (m.ab1Weight_nonneg hα (mem_range.mp hi) hk)

omit [NormedSpace ℝ E] in
/-- **Remark 3.2**, Hölder forcing, cell estimate. If `g` has a Hölder constant of order `α` on
`[0, T]`, then for each `t_i ≤ s ≤ t_{i+1}`,
`‖g(s) - g(t_i)‖ ≤ h_i^α [g]_{C^α([t_i, t_{i+1}])}`: the cell maximum in (3.3) is at most
`h_i^α [g]_{C^α([t_i, t_{i+1}])}`. -/
theorem cell_sub_le_holderSeminorm (hα : 0 < α) (m : Mesh T) {g : ℝ → E} {H : ℝ}
    (hg : IsHolderConst α g 0 T H) {i : ℕ} (hi : i < m.N) {s : ℝ}
    (hs : s ∈ Icc (m.t i) (m.t (i + 1))) :
    ‖g s - g (m.t i)‖ ≤ m.h i ^ α * holderSeminorm α g (m.t i) (m.t (i + 1)) := by
  have hcell := hg.mono (m.t_nonneg (i := i) (by omega)) (m.t_le_T (by omega : i + 1 ≤ m.N))
  have h := isHolderConst_holderSeminorm hcell (m.t i) ⟨le_rfl, (m.lt_succ i hi).le⟩ s hs hs.1
  calc ‖g s - g (m.t i)‖ ≤ holderSeminorm α g (m.t i) (m.t (i + 1)) * (s - m.t i) ^ α := h
    _ ≤ holderSeminorm α g (m.t i) (m.t (i + 1)) * m.h i ^ α := by
        apply mul_le_mul_of_nonneg_left _ (holderSeminorm_nonneg _ _ _ _)
        exact rpow_le_rpow (sub_nonneg.mpr hs.1) (by simp only [Mesh.h]; linarith [hs.2]) hα.le
    _ = m.h i ^ α * holderSeminorm α g (m.t i) (m.t (i + 1)) := mul_comm _ _

/-- **Remark 3.2**, Hölder forcing, residual. Let `u(t_k) = u₀ + ∫₀^{t_k} K_α(t_k - s) g(s) ds`,
where `g` has a Hölder constant of order `α` on `[0, T]`. Then
`‖R^{AB1}_k‖ ≤ ∑_{i<k} A_{k,i} h_i^α [g]_{C^α([t_i, t_{i+1}])}`. -/
theorem ab1_consistency_holder [CompleteSpace E] (hα : 0 < α) (m : Mesh T) {g u : ℝ → E}
    {u0 : E} {H : ℝ} (hg : IsHolderConst α g 0 T H) {k : ℕ} (hk : k ≤ m.N)
    (hu : u (m.t k) = u0 + ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) • g s) :
    ‖ab1Residual α m.t g u0 u k‖ ≤
      ∑ i ∈ range k, ab1Weight α m.t k i * (m.h i ^ α * holderSeminorm α g (m.t i) (m.t (i + 1))) :=
  ab1_consistency hα m (hg.continuousOn hα) hk hu fun _ hi _ hs =>
    cell_sub_le_holderSeminorm hα m hg (by omega) hs

/-- **Remark 3.2**, Hölder forcing, with the largest cell error. Since the weights of row `k` add
up to `K_{α+1}(t_k)`, for each `1 ≤ k ≤ N`,
`‖R^{AB1}_k‖ ≤ K_{α+1}(t_k) max_{i<k} h_i^α [g]_{C^α([t_i, t_{i+1}])}`. -/
theorem ab1_consistency_holder_max [CompleteSpace E] (hα : 0 < α) (m : Mesh T) {g u : ℝ → E}
    {u0 : E} {H : ℝ} (hg : IsHolderConst α g 0 T H) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m.N)
    (hu : u (m.t k) = u0 + ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) • g s) :
    ‖ab1Residual α m.t g u0 u k‖ ≤ kernelInt α (m.t k) *
      (range k).sup' (nonempty_range_iff.mpr (by omega))
        (fun i => m.h i ^ α * holderSeminorm α g (m.t i) (m.t (i + 1))) :=
  (ab1_consistency_holder hα m hg hk hu).trans (sum_ab1Weight_mul_le hα m hk fun _ hi =>
    Finset.le_sup' (fun i => m.h i ^ α * holderSeminorm α g (m.t i) (m.t (i + 1)))
      (mem_range.mpr hi))

/-! ### Remark 3.2: the weighted derivative bound -/

/-- A mean value inequality with a comparison function that needs derivatives only on the open
interval. If `g` and `Φ` are continuous on `[r, s]` and `‖g'‖ ≤ Φ'` on `(r, s)`, then
`‖g(s) - g(r)‖ ≤ Φ(s) - Φ(r)`. It is applied on `[r', s]` for `r < r' ≤ s`, and then `r' → r⁺`. -/
lemma norm_sub_le_of_norm_deriv_le_deriv {g g' : ℝ → E} {Φ φ : ℝ → ℝ} {r s : ℝ} (hrs : r ≤ s)
    (hg : ContinuousOn g (Icc r s)) (hg' : ∀ x ∈ Ioo r s, HasDerivAt g (g' x) x)
    (hΦ : ContinuousOn Φ (Icc r s)) (hΦ' : ∀ x ∈ Ioo r s, HasDerivAt Φ (φ x) x)
    (hbound : ∀ x ∈ Ioo r s, ‖g' x‖ ≤ φ x) :
    ‖g s - g r‖ ≤ Φ s - Φ r := by
  rcases hrs.eq_or_lt with rfl | hlt
  · simp
  have step1 : ∀ r' ∈ Ioc r s, ‖g s - g r'‖ ≤ Φ s - Φ r' := by
    intro r' hr'
    have hsub : Icc r' s ⊆ Icc r s := Icc_subset_Icc hr'.1.le le_rfl
    have hIoo : ∀ x ∈ Ico r' s, x ∈ Ioo r s := fun x hx => ⟨hr'.1.trans_le hx.1, hx.2⟩
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun x => g x - g r') (f' := g') (B := fun x => Φ x - Φ r') (B' := φ)
      ((hg.mono hsub).sub continuousOn_const)
      (fun x hx => ((hg' x (hIoo x hx)).sub_const (g r')).hasDerivWithinAt)
      (by simp) ((hΦ.mono hsub).sub continuousOn_const)
      (fun x hx => ((hΦ' x (hIoo x hx)).sub_const (Φ r')).hasDerivWithinAt)
      (fun x hx => hbound x (hIoo x hx)) ⟨hr'.2, le_rfl⟩
  -- Let `r' → r⁺`.
  have hmem : Icc r s ∈ 𝓝[>] r := mem_of_superset (Ioc_mem_nhdsGT hlt) Ioc_subset_Icc_self
  have hgr : ContinuousWithinAt g (Ioi r) r :=
    (hg r (left_mem_Icc.mpr hrs)).mono_of_mem_nhdsWithin hmem
  have hΦr : ContinuousWithinAt Φ (Ioi r) r :=
    (hΦ r (left_mem_Icc.mpr hrs)).mono_of_mem_nhdsWithin hmem
  exact le_of_tendsto_of_tendsto (continuousWithinAt_const.sub hgr).norm.tendsto
    (continuousWithinAt_const.sub hΦr).tendsto (eventually_of_mem (Ioc_mem_nhdsGT hlt) step1)

/-- **Remark 3.2**, the integration step. Let `0 ≤ r ≤ s`, let `g` be continuous on `[r, s]` and
differentiable on `(r, s)`, and let `x^{1-α} ‖g'(x)‖ ≤ M` there. Then
`‖g(s) - g(r)‖ ≤ (M/α)(s^α - r^α)`. For `r = 0` the proof uses the continuity of `g` at zero. -/
lemma norm_sub_le_of_weighted_deriv (hα : 0 < α) {g g' : ℝ → E} {r s M : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) (hg : ContinuousOn g (Icc r s)) (hg' : ∀ x ∈ Ioo r s, HasDerivAt g (g' x) x)
    (hM : ∀ x ∈ Ioo r s, x ^ (1 - α) * ‖g' x‖ ≤ M) :
    ‖g s - g r‖ ≤ M / α * (s ^ α - r ^ α) := by
  have hα0 : α ≠ 0 := hα.ne'
  have h := norm_sub_le_of_norm_deriv_le_deriv hrs hg hg' (Φ := fun x => M / α * x ^ α)
    (φ := fun x => M * x ^ (α - 1))
    (continuous_const.mul (continuous_rpow_const hα.le)).continuousOn
    (fun x hx => by
      have hx0 : 0 < x := hr.trans_lt hx.1
      have := (hasDerivAt_rpow_const (p := α) (Or.inl hx0.ne')).const_mul (M / α)
      convert this using 1
      field_simp)
    (fun x hx => by
      have hx0 : 0 < x := hr.trans_lt hx.1
      have hone : x ^ (α - 1) * x ^ (1 - α) = 1 := by
        rw [← rpow_add hx0, show α - 1 + (1 - α) = (0 : ℝ) by ring, rpow_zero]
      calc ‖g' x‖ = x ^ (α - 1) * (x ^ (1 - α) * ‖g' x‖) := by rw [← mul_assoc, hone, one_mul]
        _ ≤ x ^ (α - 1) * M := mul_le_mul_of_nonneg_left (hM x hx) (rpow_nonneg hx0.le _)
        _ = M * x ^ (α - 1) := mul_comm _ _)
  rw [mul_sub]
  exact h

/-- `C¹` on `(0, T]` gives the derivative at each point of `(0, T)`. -/
lemma hasDerivAt_of_contDiffOn {g : ℝ → E} (hgd : ContDiffOn ℝ 1 g (Ioc 0 T)) {x : ℝ}
    (hx : x ∈ Ioo 0 T) : HasDerivAt g (deriv g x) x :=
  ((hgd.differentiableOn one_ne_zero x ⟨hx.1, hx.2.le⟩).differentiableAt
    (Ioc_mem_nhds hx.1 hx.2)).hasDerivAt

/-- **Remark 3.2**, the weighted cell estimate. Let `0 < α ≤ 1`, let `g` be continuous on
`[0, T]` and `C¹` on `(0, T]`, and let `M_i` bound `t^{1-α} ‖g'(t)‖` on `(t_i, t_{i+1})`. Then
for each `t_i < s ≤ t_{i+1}`,
`‖g(s) - g(t_i)‖ ≤ (M_i/α)(s^α - t_i^α) ≤ (M_i/α) h_i s^{α-1}`.
On the first cell, where `t_0 = 0`, the first inequality uses the continuity of `g` at zero. -/
theorem cell_sub_le_weighted (hα : 0 < α) (hα1 : α ≤ 1) (m : Mesh T) {g : ℝ → E}
    (hgc : ContinuousOn g (Icc 0 T)) (hgd : ContDiffOn ℝ 1 g (Ioc 0 T)) {i : ℕ} (hi : i < m.N)
    {M : ℝ} (hM : ∀ x ∈ Ioo (m.t i) (m.t (i + 1)), x ^ (1 - α) * ‖deriv g x‖ ≤ M) {s : ℝ}
    (hs : s ∈ Ioc (m.t i) (m.t (i + 1))) :
    ‖g s - g (m.t i)‖ ≤ M / α * (s ^ α - m.t i ^ α) ∧
      M / α * (s ^ α - m.t i ^ α) ≤ M / α * m.h i * s ^ (α - 1) := by
  have hti : 0 ≤ m.t i := m.t_nonneg (by omega)
  have htT : m.t (i + 1) ≤ T := m.t_le_T (by omega)
  have hlt : m.t i < m.t (i + 1) := m.lt_succ i hi
  have hs0 : 0 < s := hti.trans_lt hs.1
  have hM0 : 0 ≤ M := by
    have hmid : (m.t i + m.t (i + 1)) / 2 ∈ Ioo (m.t i) (m.t (i + 1)) :=
      ⟨by linarith, by linarith⟩
    exact (mul_nonneg (rpow_nonneg (by linarith [hmid.1]) _) (norm_nonneg _)).trans (hM _ hmid)
  refine ⟨?_, ?_⟩
  · exact norm_sub_le_of_weighted_deriv hα hti hs.1.le
      (hgc.mono (Icc_subset_Icc hti (hs.2.trans htT)))
      (fun x hx => hasDerivAt_of_contDiffOn hgd ⟨hti.trans_lt hx.1, hx.2.trans_le (hs.2.trans htT)⟩)
      (fun x hx => hM x ⟨hx.1, hx.2.trans_le hs.2⟩)
  · have h1 := rpow_sub_rpow_le_mul hti hs.1.le hs0 hα hα1
    have h2 : (s - m.t i) * s ^ (α - 1) ≤ m.h i * s ^ (α - 1) :=
      mul_le_mul_of_nonneg_right (by simp only [Mesh.h]; linarith [hs.2]) (rpow_nonneg hs0.le _)
    calc M / α * (s ^ α - m.t i ^ α) ≤ M / α * (m.h i * s ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (div_nonneg hM0 hα.le)
      _ = M / α * m.h i * s ^ (α - 1) := by ring

/-- The AB1 residual with a pointwise bound on each cell. If `‖g(s) - g(t_i)‖ ≤ φ(s)` for
`t_i < s ≤ t_{i+1}` and `i < k`, and `K_α(t_k - ·) φ` is integrable on `[0, t_k]`, then
`‖R^{AB1}_k‖ ≤ ∫₀^{t_k} K_α(t_k - s) φ(s) ds`. -/
theorem ab1_consistency_pointwise [CompleteSpace E] (hα : 0 < α) (m : Mesh T) {g u : ℝ → E}
    {u0 : E} (hg : ContinuousOn g (Icc 0 T)) {k : ℕ} (hk : k ≤ m.N)
    (hu : u (m.t k) = u0 + ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) • g s) {φ : ℝ → ℝ}
    (hφi : IntervalIntegrable (fun s => kernel α (m.t k - s) * φ s) volume 0 (m.t k))
    (hφ : ∀ i < k, ∀ s ∈ Ioc (m.t i) (m.t (i + 1)), ‖g s - g (m.t i)‖ ≤ φ s) :
    ‖ab1Residual α m.t g u0 u k‖ ≤ ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) * φ s := by
  have hint : ∀ i < k, IntervalIntegrable (fun s => kernel α (m.t k - s) * φ s) volume
      (m.t i) (m.t (i + 1)) := by
    intro i hi
    refine hφi.mono_set ?_
    rw [uIcc_of_le (m.t_nonneg hk), uIcc_of_le (m.lt_succ i (by omega)).le]
    exact Icc_subset_Icc (m.t_nonneg (by omega)) (m.t_le_t (by omega) hk)
  have hsplit : ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) * φ s =
      ∑ i ∈ range k, ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) * φ s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint, m.t_zero]
  rw [ab1Residual_eq_sum_integral hα m hg hk hu, hsplit]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := mem_range.mp hi
  refine intervalIntegral.norm_integral_le_of_norm_le (m.lt_succ i (by omega)).le
    (Eventually.of_forall fun s hs => ?_) (hint i hi')
  have hsk : s ≤ m.t k := hs.2.trans (m.t_le_t hi' hk)
  have hK := kernel_nonneg hα (by linarith : 0 ≤ m.t k - s)
  rw [norm_smul, Real.norm_of_nonneg hK, norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (hφ i hi' s hs) hK

/-- The integral in (3.4): `∫₀ᵗ s^{α-1} K_α(t - s) ds = Γ(α)/Γ(2α) t^{2α-1}` for `t > 0`. -/
theorem integral_rpow_mul_kernel (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, s ^ (α - 1) * kernel α (t - s) =
      Gamma α / Gamma (2 * α) * t ^ (2 * α - 1) := by
  have h := integral_kernel_mul_rpow hα (c := α - 1) (by linarith) ht
  rw [show α - 1 + 1 = α by ring, show α + (α - 1) + 1 = 2 * α by ring,
    show α + (α - 1) = 2 * α - 1 by ring] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro s _
  exact mul_comm _ _

/-- **Remark 3.2**, bound (3.4). Let `0 < α ≤ 1`, let `u(t_k) = u₀ + ∫₀^{t_k} K_α(t_k - s) g(s) ds`
with `g` continuous on `[0, T]` and `C¹` on `(0, T]`, let `M_i` bound `t^{1-α} ‖g'(t)‖` on
`(t_i, t_{i+1})`, and let `h_i M_i ≤ B` for each `i < k`. Then
`‖R^{AB1}_k‖ ≤ (B/α) ∫₀^{t_k} s^{α-1} K_α(t_k - s) ds`. -/
theorem ab1_consistency_weighted [CompleteSpace E] (hα : 0 < α) (hα1 : α ≤ 1) (m : Mesh T)
    {g u : ℝ → E} {u0 : E} (hgc : ContinuousOn g (Icc 0 T)) (hgd : ContDiffOn ℝ 1 g (Ioc 0 T))
    {k : ℕ} (hk : k ≤ m.N)
    (hu : u (m.t k) = u0 + ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) • g s) {M : ℕ → ℝ}
    (hM : ∀ i < k, ∀ x ∈ Ioo (m.t i) (m.t (i + 1)), x ^ (1 - α) * ‖deriv g x‖ ≤ M i)
    {B : ℝ} (hB : ∀ i < k, m.h i * M i ≤ B) :
    ‖ab1Residual α m.t g u0 u k‖ ≤
      B / α * ∫ s in (0 : ℝ)..m.t k, s ^ (α - 1) * kernel α (m.t k - s) := by
  have h := ab1_consistency_pointwise hα m hgc hk hu (φ := fun s => B / α * s ^ (α - 1))
    (by
      rcases (m.t_nonneg hk).eq_or_lt with h0 | hpos
      · rw [← h0]
      · exact intervalIntegrable_kernel_mul_rpow hα hpos (by linarith) (ψ := fun _ => B / α)
          continuousOn_const)
    (fun i hi s hs => by
      have hcell := cell_sub_le_weighted hα hα1 m hgc hgd (by omega) (hM i hi) hs
      have hs0 : 0 < s := (m.t_nonneg (i := i) (by omega)).trans_lt hs.1
      calc ‖g s - g (m.t i)‖ ≤ M i / α * m.h i * s ^ (α - 1) := hcell.1.trans hcell.2
        _ = m.h i * M i / α * s ^ (α - 1) := by ring
        _ ≤ B / α * s ^ (α - 1) := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (hB i hi) hα.le) (rpow_nonneg hs0.le _))
  refine h.trans_eq ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only
  ring

/-- **Remark 3.2**, bound (3.4) with the largest cell quantity: for each `1 ≤ k ≤ N`,
`‖R^{AB1}_k‖ ≤ (max_{i<k} h_i M_i / α) ∫₀^{t_k} s^{α-1} K_α(t_k - s) ds`. The integral equals
`Γ(α)/Γ(2α) t_k^{2α-1}` (`integral_rpow_mul_kernel`). -/
theorem ab1_consistency_weighted_max [CompleteSpace E] (hα : 0 < α) (hα1 : α ≤ 1) (m : Mesh T)
    {g u : ℝ → E} {u0 : E} (hgc : ContinuousOn g (Icc 0 T)) (hgd : ContDiffOn ℝ 1 g (Ioc 0 T))
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m.N)
    (hu : u (m.t k) = u0 + ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) • g s) {M : ℕ → ℝ}
    (hM : ∀ i < k, ∀ x ∈ Ioo (m.t i) (m.t (i + 1)), x ^ (1 - α) * ‖deriv g x‖ ≤ M i) :
    ‖ab1Residual α m.t g u0 u k‖ ≤
      (range k).sup' (nonempty_range_iff.mpr (by omega)) (fun i => m.h i * M i) / α *
        ∫ s in (0 : ℝ)..m.t k, s ^ (α - 1) * kernel α (m.t k - s) :=
  ab1_consistency_weighted hα hα1 m hgc hgd hk hu hM fun _ hi =>
    Finset.le_sup' (fun i => m.h i * M i) (mem_range.mpr hi)

/-- **Remark 3.2**, the Hölder seminorm from the weighted derivative bound, as a Hölder
constant. Let `0 < a`, let `0 < α ≤ 1`, and let `g` be continuous on `[a, b]` and differentiable
on `(a, b)` with `x^{1-α} ‖g'(x)‖ ≤ M` there. Then `M a^{α-1} (b - a)^{1-α}` is a Hölder constant
of order `α` for `g` on `[a, b]`. -/
theorem isHolderConst_of_weighted_deriv (hα : 0 < α) (hα1 : α ≤ 1) {g g' : ℝ → E} {a b M : ℝ}
    (ha : 0 < a) (hg : ContinuousOn g (Icc a b)) (hg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hM : ∀ x ∈ Ioo a b, x ^ (1 - α) * ‖g' x‖ ≤ M) :
    IsHolderConst α g a b (M * a ^ (α - 1) * (b - a) ^ (1 - α)) := by
  intro r hr s hs hrs
  rcases hrs.eq_or_lt with rfl | hlt
  · simp [zero_rpow hα.ne']
  have hM0 : 0 ≤ M := by
    have hmid : (r + s) / 2 ∈ Ioo a b := ⟨by linarith [hr.1], by linarith [hs.2]⟩
    exact (mul_nonneg (rpow_nonneg (by linarith [hmid.1]) _) (norm_nonneg _)).trans (hM _ hmid)
  -- On `(a, b)`, `‖g'(x)‖ ≤ M x^{α-1} ≤ M a^{α-1}`.
  have hlip := norm_sub_le_of_norm_deriv_le_deriv hrs (hg.mono (Icc_subset_Icc hr.1 hs.2))
    (fun x hx => hg' x ⟨hr.1.trans_lt hx.1, hx.2.trans_le hs.2⟩)
    (Φ := fun x => M * a ^ (α - 1) * x) (φ := fun _ => M * a ^ (α - 1))
    (continuous_const.mul continuous_id).continuousOn
    (fun x _ => by simpa using (hasDerivAt_id x).const_mul (M * a ^ (α - 1)))
    (fun x hx => by
      have hxab : x ∈ Ioo a b := ⟨hr.1.trans_lt hx.1, hx.2.trans_le hs.2⟩
      have hx0 : 0 < x := ha.trans hxab.1
      have hone : x ^ (α - 1) * x ^ (1 - α) = 1 := by
        rw [← rpow_add hx0, show α - 1 + (1 - α) = (0 : ℝ) by ring, rpow_zero]
      calc ‖g' x‖ = x ^ (α - 1) * (x ^ (1 - α) * ‖g' x‖) := by rw [← mul_assoc, hone, one_mul]
        _ ≤ x ^ (α - 1) * M := mul_le_mul_of_nonneg_left (hM x hxab) (rpow_nonneg hx0.le _)
        _ ≤ a ^ (α - 1) * M := mul_le_mul_of_nonneg_right
            (rpow_le_rpow_of_nonpos ha hxab.1.le (by linarith)) hM0
        _ = M * a ^ (α - 1) := mul_comm _ _)
  have hsr : 0 < s - r := sub_pos.mpr hlt
  have hlin : s - r ≤ (b - a) ^ (1 - α) * (s - r) ^ α := by
    calc s - r = (s - r) ^ (1 - α) * (s - r) ^ α := by
          rw [← rpow_add hsr, show 1 - α + α = (1 : ℝ) by ring, rpow_one]
      _ ≤ (b - a) ^ (1 - α) * (s - r) ^ α := by
          apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hsr.le _)
          exact rpow_le_rpow hsr.le (by linarith [hr.1, hs.2]) (by linarith)
  have hMa : 0 ≤ M * a ^ (α - 1) := mul_nonneg hM0 (rpow_nonneg ha.le _)
  calc ‖g s - g r‖ ≤ M * a ^ (α - 1) * s - M * a ^ (α - 1) * r := hlip
    _ = M * a ^ (α - 1) * (s - r) := by ring
    _ ≤ M * a ^ (α - 1) * ((b - a) ^ (1 - α) * (s - r) ^ α) :=
        mul_le_mul_of_nonneg_left hlin hMa
    _ = M * a ^ (α - 1) * (b - a) ^ (1 - α) * (s - r) ^ α := by ring

/-- **Remark 3.2**, the Hölder seminorm from the weighted derivative bound. Let `0 < α ≤ 1`, let
`g` be `C¹` on `(0, T]`, and let `[a, b] ⊆ (0, T]` with `a < b`. If `x^{1-α} ‖g'(x)‖ ≤ M` on
`(a, b)`, then `[g]_{C^α([a, b])} ≤ M a^{α-1} (b - a)^{1-α}`. -/
theorem holderSeminorm_le_of_weighted_deriv (hα : 0 < α) (hα1 : α ≤ 1) {g : ℝ → E}
    (hgd : ContDiffOn ℝ 1 g (Ioc 0 T)) {a b M : ℝ} (ha : 0 < a) (hab : a < b) (hbT : b ≤ T)
    (hM : ∀ x ∈ Ioo a b, x ^ (1 - α) * ‖deriv g x‖ ≤ M) :
    holderSeminorm α g a b ≤ M * a ^ (α - 1) * (b - a) ^ (1 - α) := by
  have hM0 : 0 ≤ M := by
    have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    exact (mul_nonneg (rpow_nonneg (by linarith [hmid.1]) _) (norm_nonneg _)).trans (hM _ hmid)
  refine holderSeminorm_le (isHolderConst_of_weighted_deriv hα hα1 ha
    (hgd.continuousOn.mono (Icc_subset_Ioc ha hbT))
    (fun x hx => hasDerivAt_of_contDiffOn hgd ⟨ha.trans hx.1, hx.2.trans_le hbT⟩) hM) ?_
  exact mul_nonneg (mul_nonneg hM0 (rpow_nonneg ha.le _)) (rpow_nonneg (sub_nonneg.mpr hab.le) _)

/-- The Hölder seminorm from the weighted derivative bound on an interval that may start at
zero, where the bound of `holderSeminorm_le_of_weighted_deriv` is infinite. Let `0 < α ≤ 1`, let
`g` be continuous on `[0, T]` and `C¹` on `(0, T]`, and let `0 ≤ a < b ≤ T`. If
`x^{1-α} ‖g'(x)‖ ≤ M` on `(a, b)`, then `M/α` is a Hölder constant of order `α` for `g` on
`[a, b]`, so `[g]_{C^α([a, b])} ≤ M/α` (`holder_of_weighted_derivative`). In particular, under
the hypotheses of (3.4) the first term of (3.5) is finite: `[g]_{C^α([0, t_1])} ≤ M_0/α`. -/
theorem holderSeminorm_le_div_of_weighted_deriv (hα : 0 < α) (hα1 : α ≤ 1) {g : ℝ → E}
    (hgc : ContinuousOn g (Icc 0 T)) (hgd : ContDiffOn ℝ 1 g (Ioc 0 T)) {a b M : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbT : b ≤ T)
    (hM : ∀ x ∈ Ioo a b, x ^ (1 - α) * ‖deriv g x‖ ≤ M) :
    IsHolderConst α g a b (M / α) ∧ holderSeminorm α g a b ≤ M / α := by
  have hM0 : 0 ≤ M := by
    have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    exact (mul_nonneg (rpow_nonneg (by linarith [hmid.1]) _) (norm_nonneg _)).trans (hM _ hmid)
  have h := holder_of_weighted_derivative (g := g) (g' := deriv g) (H := 0) hα hα1 ha hM0
    (hgc.mono (Icc_subset_Icc ha hbT))
    (fun x hx => hasDerivAt_of_contDiffOn hgd ⟨ha.trans_lt hx.1, hx.2.trans_le hbT⟩)
    (fun x hx => by rw [sub_zero]; exact hM x hx)
  have hH : IsHolderConst α g a b (M / α) := fun r hr s hs hrs => by
    simpa using h r hr s hs hrs
  exact ⟨hH, holderSeminorm_le hH (div_nonneg hM0 hα.le)⟩

/-- **Remark 3.2**, bound (3.5): Hölder continuity on the first cell and ordinary derivatives
on the later cells. Let `g` be continuous on `[0, T]` and `C¹` on `(0, T]`, let `g` have a
Hölder constant of order `α` on `[0, t_1]`, let `G_i` bound `‖g'‖` on `(t_i, t_{i+1})`, and let
`h_i G_i ≤ B` for each `1 ≤ i < k`. Then for each `1 ≤ k ≤ N`,
`‖R^{AB1}_k‖ ≤ A_{k,0} h_0^α [g]_{C^α([0, t_1])} + K_{α+1}(t_k - t_1) B`.
For `k = 1` the second term vanishes for every `B`, since `K_{α+1}(0) = 0`; this is the
manuscript's convention that a maximum over an empty index set contributes zero. -/
theorem ab1_consistency_holder_first_cell [CompleteSpace E] (hα : 0 < α) (m : Mesh T)
    {g u : ℝ → E} {u0 : E} (hgc : ContinuousOn g (Icc 0 T)) (hgd : ContDiffOn ℝ 1 g (Ioc 0 T))
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m.N)
    (hu : u (m.t k) = u0 + ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) • g s) {H0 : ℝ}
    (hH0 : IsHolderConst α g 0 (m.t 1) H0) {G : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i < k → ∀ x ∈ Ioo (m.t i) (m.t (i + 1)), ‖deriv g x‖ ≤ G i) {B : ℝ}
    (hB : ∀ i, 1 ≤ i → i < k → m.h i * G i ≤ B) :
    ‖ab1Residual α m.t g u0 u k‖ ≤
      ab1Weight α m.t k 0 * m.h 0 ^ α * holderSeminorm α g 0 (m.t 1) +
        kernelInt α (m.t k - m.t 1) * B := by
  set c0 := m.h 0 ^ α * holderSeminorm α g 0 (m.t 1) with hc0
  have h := ab1_consistency hα m hgc hk hu (M := fun i => if i = 0 then c0 else B) ?_
  · rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < k), ite_eq_left rfl] at h
    have hrest : ∑ i ∈ Ico 1 k, ab1Weight α m.t k i * (if i = 0 then c0 else B) =
        kernelInt α (m.t k - m.t 1) * B := by
      rw [← m.sum_ab1Weight_Ico hα hk1, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ite_eq_right (by have := (mem_Ico.mp hi).1; omega)]
    rw [hrest, ← mul_assoc] at h
    exact h
  · intro i hi s hs
    by_cases hi0 : i = 0
    · subst hi0
      rw [ite_eq_left rfl, m.t_zero]
      have hs' : s ∈ Icc 0 (m.t 1) := by simpa [m.t_zero] using hs
      have hh0 : m.h 0 = m.t 1 := by simp [Mesh.h, m.t_zero]
      have h1 := isHolderConst_holderSeminorm hH0 0 ⟨le_rfl, hs'.1.trans hs'.2⟩ s hs' hs'.1
      calc ‖g s - g 0‖ ≤ holderSeminorm α g 0 (m.t 1) * (s - 0) ^ α := h1
        _ ≤ holderSeminorm α g 0 (m.t 1) * m.h 0 ^ α := by
            apply mul_le_mul_of_nonneg_left _ (holderSeminorm_nonneg _ _ _ _)
            exact rpow_le_rpow (by linarith [hs'.1]) (by rw [hh0]; linarith [hs'.2]) hα.le
        _ = c0 := mul_comm _ _
    · rw [ite_eq_right hi0]
      have hi1 : 1 ≤ i := by omega
      have hti : 0 < m.t i := by
        have := m.t_lt_t (show 0 < i by omega) (show i ≤ m.N by omega)
        rwa [m.t_zero] at this
      have htT : m.t (i + 1) ≤ T := m.t_le_T (by omega)
      have hlt : m.t i < m.t (i + 1) := m.lt_succ i (by omega)
      have hG0 : 0 ≤ G i := by
        have hmid : (m.t i + m.t (i + 1)) / 2 ∈ Ioo (m.t i) (m.t (i + 1)) :=
          ⟨by linarith, by linarith⟩
        exact (norm_nonneg _).trans (hG i hi1 hi _ hmid)
      have hmv := norm_sub_le_of_norm_deriv_le_deriv hs.1
        (hgc.mono (Icc_subset_Icc hti.le (hs.2.trans htT)))
        (fun x hx => hasDerivAt_of_contDiffOn hgd
          ⟨hti.trans hx.1, hx.2.trans_le (hs.2.trans htT)⟩)
        (Φ := fun x => G i * x) (φ := fun _ => G i)
        (continuous_const.mul continuous_id).continuousOn
        (fun x _ => by simpa using (hasDerivAt_id x).const_mul (G i))
        (fun x hx => hG i hi1 hi x ⟨hx.1, hx.2.trans_le hs.2⟩)
      calc ‖g s - g (m.t i)‖ ≤ G i * s - G i * m.t i := hmv
        _ = G i * (s - m.t i) := by ring
        _ ≤ G i * m.h i := mul_le_mul_of_nonneg_left (by simp only [Mesh.h]; linarith [hs.2]) hG0
        _ = m.h i * G i := mul_comm _ _
        _ ≤ B := hB i hi1 hi

/-! ### Remark 3.3: solvability of the implicit AM2 step -/

/-- The critical step `h_*^{AM2}` of (3.8): `(Γ(α + 2)/L)^{1/α}` if `L > 0`, and `+∞` otherwise.
The manuscript takes `L ≥ 0`, with `+∞` for `L = 0`. -/
noncomputable def am2CriticalStep (α L : ℝ) : EReal :=
  if 0 < L then (((Gamma (α + 2) / L) ^ (1 / α) : ℝ) : EReal) else ⊤

/-- The right-hand side of (AM2) at node `k` as a function of `x = U_k`, with the earlier values
`U_0, …, U_{k-1}` fixed: `u₀ + ∑_{i<k} A^{AM2}_{k,i} f(U_i, t_i) + A^{AM2}_{k,k} f(x, t_k)`. -/
noncomputable def am2StepMap (α : ℝ) (m : Mesh T) (f : E → ℝ → E) (u0 : E) (U : ℕ → E) (k : ℕ)
    (x : E) : E :=
  u0 + am2Sum α m.t f U k + am2Weight α m.t k k • f x (m.t k)

/-- The step map at node `k` depends on the nodal values only through `U_0, …, U_{k-1}`. -/
lemma am2StepMap_congr (α : ℝ) (m : Mesh T) (f : E → ℝ → E) (u0 : E) {U V : ℕ → E} {k : ℕ}
    (hUV : ∀ i < k, U i = V i) (x : E) :
    am2StepMap α m f u0 U k x = am2StepMap α m f u0 V k x := by
  simp only [am2StepMap, am2Sum]
  congr 2
  exact Finset.sum_congr rfl fun i hi => by rw [hUV i (mem_range.mp hi)]

/-- `U` solves AM2 exactly when `U_0 = u₀` and, for each `1 ≤ k ≤ N`, `U_k` is a fixed point
of the step map at node `k`. -/
lemma isAM2Solution_iff (α : ℝ) (m : Mesh T) (f : E → ℝ → E) (u0 : E) (U : ℕ → E) :
    IsAM2Solution α m f u0 U ↔
      U 0 = u0 ∧ ∀ k, 1 ≤ k → k ≤ m.N → U k = am2StepMap α m f u0 U k (U k) :=
  Iff.rfl

/-- **Remark 3.3**, the Lipschitz constant of the step map. If `f` satisfies (Lip) on
`D × [0, T]`, then for `x, y ∈ D`,
`‖Φ_k(x) - Φ_k(y)‖ ≤ L A^{AM2}_{k,k} ‖x - y‖`, where `Φ_k` is the step map at node `k`. -/
theorem am2StepMap_lipschitz (hα : 0 < α) (m : Mesh T) {f : E → ℝ → E} {u0 : E} {U : ℕ → E}
    {D : Set E} {L : ℝ} (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L * ‖x - y‖)
    {k : ℕ} (hk : k ≤ m.N) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ‖am2StepMap α m f u0 U k x - am2StepMap α m f u0 U k y‖ ≤
      L * am2Weight α m.t k k * ‖x - y‖ := by
  have hw := m.am2Weight_nonneg hα le_rfl hk
  have htk : m.t k ∈ Icc 0 T := ⟨m.t_nonneg hk, m.t_le_T hk⟩
  simp only [am2StepMap, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hw]
  calc am2Weight α m.t k k * ‖f x (m.t k) - f y (m.t k)‖ ≤
        am2Weight α m.t k k * (L * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hlip x hx y hy _ htk) hw
    _ = L * am2Weight α m.t k k * ‖x - y‖ := by ring

/-- **Remark 3.3**, the step restriction. By (3.7), the Lipschitz bound `L A^{AM2}_{k,k}` is
strictly below one exactly when `h_{k-1} < h_*^{AM2}`, with `h_*^{AM2}` given by (3.8). -/
theorem mul_am2Weight_lt_one_iff (hα : 0 < α) (m : Mesh T) {L : ℝ} (hL : 0 ≤ L) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ m.N) :
    L * am2Weight α m.t k k < 1 ↔ (m.h (k - 1) : EReal) < am2CriticalStep α L := by
  rw [m.am2Weight_self hα hk1 hk]
  have hh : 0 ≤ m.h (k - 1) := (m.h_pos (by omega)).le
  have hΓ : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  unfold am2CriticalStep
  split_ifs with hL0
  · have e : L * (m.h (k - 1) ^ α / Gamma (α + 2)) < 1 ↔
        m.h (k - 1) ^ α < Gamma (α + 2) / L := by
      rw [mul_div_assoc', div_lt_one hΓ, lt_div_iff₀ hL0, mul_comm]
    rw [e, EReal.coe_lt_coe_iff, one_div, lt_rpow_inv_iff_of_pos hh (div_pos hΓ hL0).le hα]
  · have hL' : L = 0 := le_antisymm (not_lt.mp hL0) hL
    simp [hL', EReal.coe_lt_top]

/-- **Remark 3.3**, uniqueness. Under (Lip) on `D × [0, T]` and the step restriction
`h_{k-1} < h_*^{AM2}`, the AM2 equation at node `k`, with `U_0, …, U_{k-1}` fixed, has at most
one solution `U_k ∈ D`. -/
theorem am2_step_unique (hα : 0 < α) (m : Mesh T) {f : E → ℝ → E} {u0 : E} {U : ℕ → E}
    {D : Set E} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L * ‖x - y‖) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ m.N) (hstep : (m.h (k - 1) : EReal) < am2CriticalStep α L)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) (hxf : x = am2StepMap α m f u0 U k x)
    (hyf : y = am2StepMap α m f u0 U k y) : x = y := by
  have hq := (mul_am2Weight_lt_one_iff hα m hL hk1 hk).mpr hstep
  have hlxy := am2StepMap_lipschitz hα m (u0 := u0) (U := U) hlip hk hx hy
  rw [← hxf, ← hyf] at hlxy
  set q := L * am2Weight α m.t k k
  have h0 : ‖x - y‖ ≤ 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- **Remark 3.3**, existence by the contraction mapping theorem. Let `E` be complete, and let
`f` satisfy (Lip) on `D × [0, T]` with `D` closed and nonempty. If `h_{k-1} < h_*^{AM2}` and the
step map at node `k` sends `D` into itself, then the AM2 equation at node `k` has exactly one
solution `U_k ∈ D`. -/
theorem am2_step_exists [CompleteSpace E] (hα : 0 < α) (m : Mesh T) {f : E → ℝ → E} {u0 : E}
    {U : ℕ → E} {D : Set E} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L * ‖x - y‖) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ m.N) (hstep : (m.h (k - 1) : EReal) < am2CriticalStep α L)
    (hD : IsClosed D) (hDne : D.Nonempty) (hmaps : MapsTo (am2StepMap α m f u0 U k) D D) :
    ∃! x, x ∈ D ∧ x = am2StepMap α m f u0 U k x := by
  have hq1 : L * am2Weight α m.t k k < 1 := (mul_am2Weight_lt_one_iff hα m hL hk1 hk).mpr hstep
  have hq0 : 0 ≤ L * am2Weight α m.t k k := mul_nonneg hL (m.am2Weight_nonneg hα le_rfl hk)
  obtain ⟨x0, hx0⟩ := hDne
  let K : NNReal := ⟨L * am2Weight α m.t k k, hq0⟩
  have hK : (K : ℝ) = L * am2Weight α m.t k k := rfl
  have hcontr : ContractingWith K (hmaps.restrict _ D D) := by
    refine ⟨NNReal.coe_lt_coe.mp (by rw [hK, NNReal.coe_one]; exact hq1),
      LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm, hK]
    exact am2StepMap_lipschitz hα m hlip hk x.2 y.2
  obtain ⟨y, hyD, hyfix, -⟩ := hcontr.exists_fixedPoint' hD.isComplete hmaps hx0 (edist_ne_top _ _)
  exact ⟨y, ⟨hyD, hyfix.eq.symm⟩, fun z hz =>
    am2_step_unique hα m hL hlip hk1 hk hstep hz.1 hyD hz.2 hyfix.eq.symm⟩

/-- **Remark 3.3**, the case `D = E`. Let `E` be complete and let `f` satisfy (Lip) on
`E × [0, T]`. If `h_{k-1} < h_*^{AM2}`, the AM2 equation at node `k` has exactly one solution. -/
theorem am2_step_existsUnique_univ [CompleteSpace E] (hα : 0 < α) (m : Mesh T) {f : E → ℝ → E}
    {u0 : E} {U : ℕ → E} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : E, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L * ‖x - y‖) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ m.N) (hstep : (m.h (k - 1) : EReal) < am2CriticalStep α L) :
    ∃! x, x = am2StepMap α m f u0 U k x := by
  obtain ⟨x, ⟨-, hx⟩, huniq⟩ := am2_step_exists hα m hL (D := univ)
    (fun x _ y _ s hs => hlip x y s hs) hk1 hk hstep isClosed_univ ⟨0, mem_univ 0⟩
    (mapsTo_univ _ _)
  exact ⟨x, hx, fun y hy => huniq y ⟨mem_univ y, hy⟩⟩

/-- **Remark 3.3**, the linear example. For `f(x, t) = L x` and `u₀ = 0`, the first AM2 step
`U_1 = u₀ + A^{AM2}_{1,0} f(U_0, t_0) + A^{AM2}_{1,1} f(U_1, t_1)` with `U_0 = 0` is the equation
`(1 - L A^{AM2}_{1,1}) U_1 = 0`. -/
theorem am2_first_step_linear (m : Mesh T) (L : ℝ) (U : ℕ → E) (hU0 : U 0 = 0) :
    U 1 = am2StepMap α m (fun x _ => L • x) 0 U 1 (U 1) ↔
      (1 - L * am2Weight α m.t 1 1) • U 1 = 0 := by
  simp only [am2StepMap, am2Sum, Finset.sum_range_one, hU0, smul_zero, zero_add, smul_smul]
  rw [sub_smul, one_smul, sub_eq_zero, mul_comm]

/-- **Remark 3.3**, the singular first step. For `f(x, t) = L x` with `L > 0` and `u₀ = 0`, if
`h_0 = h_*^{AM2}`, then every value of `U_1` solves the first AM2 step. -/
theorem am2_first_step_singular (hα : 0 < α) (m : Mesh T) (hN : 1 ≤ m.N) {L : ℝ} (hL : 0 < L)
    (hh0 : (m.h 0 : EReal) = am2CriticalStep α L) (U : ℕ → E) (hU0 : U 0 = 0) :
    U 1 = am2StepMap α m (fun x _ => L • x) 0 U 1 (U 1) := by
  rw [am2_first_step_linear m L U hU0]
  have hpos : 0 < Gamma (α + 2) / L := div_pos (Gamma_pos_of_pos (by linarith)) hL
  have hA : L * am2Weight α m.t 1 1 = 1 := by
    rw [m.am2Weight_self hα le_rfl hN]
    simp only [am2CriticalStep, hL, ite_true, EReal.coe_eq_coe_iff] at hh0
    rw [Nat.sub_self, hh0, ← rpow_mul hpos.le, one_div_mul_cancel hα.ne', rpow_one]
    field_simp
  rw [hA, sub_self, zero_smul]

/-- The mesh of `[0, T]` with the single cell `[0, T]`. -/
noncomputable def oneCellMesh (hT : 0 < T) : Mesh T where
  N := 1
  t n := n * T
  t_zero := by simp
  t_last := by simp
  lt_succ i hi := by
    obtain rfl : i = 0 := by omega
    simpa using hT

/-- **Remark 3.3**, the singular example as AM2 solutions. On the mesh with the single cell
`[0, T]`, `T = h_*^{AM2}`, every sequence with `U_0 = 0` solves AM2 for `f(x, t) = L x`,
`L > 0`, and `u₀ = 0`. So the AM2 equations do not determine `U_1`. -/
theorem am2_not_unique (hα : 0 < α) {L : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hTL : (T : EReal) = am2CriticalStep α L) (U : ℕ → E) (hU0 : U 0 = 0) :
    IsAM2Solution α (oneCellMesh hT) (fun x _ => L • x) 0 U := by
  refine ⟨hU0, fun k hk1 hk => ?_⟩
  change k ≤ 1 at hk
  obtain rfl : k = 1 := by omega
  have hh0 : ((oneCellMesh hT).h 0 : EReal) = am2CriticalStep α L := by
    simpa [Mesh.h, oneCellMesh] using hTL
  exact am2_first_step_singular hα (oneCellMesh hT) le_rfl hL hh0 U hU0

/-! ### Lemma 3.4 -/

/-- The AM2 residual is at most `∑_{i<k} A_{k,i} B_i` when `B_i` bounds the error of the linear
interpolant of `g` on cell `i`. This is the first part of the proof of `am2_consistency`, with
the cell bounds left free. -/
theorem am2Residual_le_of_interp [CompleteSpace E] (hα : 0 < α) (m : Mesh T) {g u : ℝ → E}
    {u0 : E} (hg : ContinuousOn g (Icc 0 T)) {k : ℕ} (hk : k ≤ m.N)
    (hu : u (m.t k) = u0 + ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) • g s) {B : ℕ → ℝ}
    (hB : ∀ i < k, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      ‖g s - (((m.t (i + 1) - s) / (m.t (i + 1) - m.t i)) • g (m.t i) +
        ((s - m.t i) / (m.t (i + 1) - m.t i)) • g (m.t (i + 1)))‖ ≤ B i) :
    ‖am2Residual α m.t g u0 u k‖ ≤ ∑ i ∈ range k, ab1Weight α m.t k i * B i := by
  -- `P i s` is the linear interpolant of `g` on cell `i`.
  set P : ℕ → ℝ → E := fun i s => ((m.t (i + 1) - s) / (m.t (i + 1) - m.t i)) • g (m.t i) +
    ((s - m.t i) / (m.t (i + 1) - m.t i)) • g (m.t (i + 1)) with hP
  have hlt : ∀ i < k, m.t i < m.t (i + 1) := fun i hi => m.lt_succ i (by omega)
  have hcell : ∀ i < k, Icc (m.t i) (m.t (i + 1)) ⊆ Icc 0 T := fun i hi =>
    Icc_subset_Icc (m.t_nonneg (by omega)) (m.t_le_T (by omega))
  have hint : ∀ i < k, IntervalIntegrable (fun s => kernel α (m.t k - s) • g s) volume
      (m.t i) (m.t (i + 1)) := fun i hi =>
    (intervalIntegrable_kernel hα _ _ _).smul_continuousOn
      ((hg.mono (hcell i hi)).mono (by rw [uIcc_of_le (hlt i hi).le]))
  have hintP : ∀ i, IntervalIntegrable (fun s => kernel α (m.t k - s) • P i s) volume
      (m.t i) (m.t (i + 1)) := fun i =>
    (intervalIntegrable_kernel hα _ _ _).smul_continuousOn (by simp only [hP]; fun_prop)
  -- The AM2 sum integrates the kernel against the piecewise linear interpolant.
  have hsum : ∑ i ∈ range (k + 1), am2Weight α m.t k i • g (m.t i) =
      ∑ i ∈ range k, ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • P i s := by
    have hsplit : ∀ i ∈ range (k + 1), am2Weight α m.t k i • g (m.t i) =
        (if i < k then am2Left α m.t k i else 0) • g (m.t i) +
          (if 0 < i then am2Right α m.t k (i - 1) else 0) • g (m.t i) := fun i _ => by
      rw [am2Weight, add_smul]
    have hL : ∑ i ∈ range (k + 1), (if i < k then am2Left α m.t k i else 0) • g (m.t i) =
        ∑ i ∈ range k, am2Left α m.t k i • g (m.t i) := by
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ite_false, zero_smul, add_zero]
      exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])
    have hR : ∑ i ∈ range (k + 1),
        (if 0 < i then am2Right α m.t k (i - 1) else 0) • g (m.t i) =
        ∑ i ∈ range k, am2Right α m.t k i • g (m.t (i + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [lt_irrefl, ite_false, zero_smul, add_zero]
      exact Finset.sum_congr rfl (fun i _ => by simp)
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hL, hR, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [am2Left, am2Right, ← intervalIntegral.integral_smul_const,
      ← intervalIntegral.integral_smul_const, ← intervalIntegral.integral_add
        ((m.intervalIntegrable_hat_kernel hα k i _).smul_continuousOn continuousOn_const)
        ((m.intervalIntegrable_hat_kernel' hα k i _).smul_continuousOn continuousOn_const)]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [hP]
    module
  have hsplit : ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) • g s =
      ∑ i ∈ range k, ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • g s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint, m.t_zero]
  -- The residual integrates the kernel against the interpolation error.
  have hres : am2Residual α m.t g u0 u k =
      ∑ i ∈ range k, ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • (P i s - g s) := by
    rw [am2Residual, hu, add_sub_add_left_eq_sub, hsum, hsplit, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← intervalIntegral.integral_sub (hintP i) (hint i (Finset.mem_range.mp hi))]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [smul_sub]
  rw [hres]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := mem_range.mp hi
  calc ‖∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • (P i s - g s)‖
      ≤ ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) * B i := by
        apply intervalIntegral.norm_integral_le_of_norm_le (hlt i hi').le
        · refine Eventually.of_forall fun s hs => ?_
          have hsk : s ≤ m.t k := hs.2.trans (m.t_le_t hi' hk)
          have hK := kernel_nonneg hα (by linarith : 0 ≤ m.t k - s)
          rw [norm_smul, Real.norm_of_nonneg hK, norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (hB i hi' s ⟨hs.1.le, hs.2⟩) hK
        · exact (intervalIntegrable_kernel hα _ _ _).mul_const _
    _ = ab1Weight α m.t k i * B i := by
        rw [intervalIntegral.integral_mul_const, ab1Weight_eq_integral hα]

/-- The interpolation error on a cell from a Hölder constant, as in the proof of Lemma 3.4. Let
`H` be a Hölder constant of order `α` for `g` on `[a, b]`, `a < b`, let `a ≤ s ≤ b`, and let
`θ = (s - a)/(b - a)`. The linear interpolant `(1 - θ) g(a) + θ g(b)` satisfies
`‖g(s) - ((1 - θ) g(a) + θ g(b))‖ ≤ H (b - a)^α ((1 - θ) θ^α + θ (1 - θ)^α) ≤ H (b - a)^α`. -/
lemma norm_sub_linearInterp_le_holder (hα : 0 < α) {g : ℝ → E} {a b H : ℝ} (hab : a < b)
    (hH : IsHolderConst α g a b H) {s : ℝ} (hs : s ∈ Icc a b) :
    ‖g s - (((b - s) / (b - a)) • g a + ((s - a) / (b - a)) • g b)‖ ≤
        H * (b - a) ^ α * ((1 - (s - a) / (b - a)) * ((s - a) / (b - a)) ^ α +
          (s - a) / (b - a) * (1 - (s - a) / (b - a)) ^ α) ∧
      H * (b - a) ^ α * ((1 - (s - a) / (b - a)) * ((s - a) / (b - a)) ^ α +
          (s - a) / (b - a) * (1 - (s - a) / (b - a)) ^ α) ≤ H * (b - a) ^ α := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hH0 : 0 ≤ H := by
    have := hH a (left_mem_Icc.mpr hab.le) b (right_mem_Icc.mpr hab.le) hab.le
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans this) (rpow_pos_of_pos hba _)
  have hμ : (b - s) / (b - a) = 1 - (s - a) / (b - a) := by
    field_simp
    ring
  have hsa : s - a = (s - a) / (b - a) * (b - a) := by field_simp
  have hbs : b - s = (1 - (s - a) / (b - a)) * (b - a) := by
    field_simp
    ring
  set θ := (s - a) / (b - a) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hs.1]) hba.le
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hba]; linarith [hs.2]
  have e1 : ‖g s - g a‖ ≤ H * (b - a) ^ α * θ ^ α := by
    have h := hH a (left_mem_Icc.mpr hab.le) s hs hs.1
    rw [hsa, mul_rpow hθ0 hba.le] at h
    calc ‖g s - g a‖ ≤ H * (θ ^ α * (b - a) ^ α) := h
      _ = H * (b - a) ^ α * θ ^ α := by ring
  have e2 : ‖g s - g b‖ ≤ H * (b - a) ^ α * (1 - θ) ^ α := by
    have h := hH s hs b (right_mem_Icc.mpr hab.le) hs.2
    rw [norm_sub_rev, hbs, mul_rpow (by linarith) hba.le] at h
    calc ‖g s - g b‖ ≤ H * ((1 - θ) ^ α * (b - a) ^ α) := h
      _ = H * (b - a) ^ α * (1 - θ) ^ α := by ring
  have hexp : g s - ((1 - θ) • g a + θ • g b) = (1 - θ) • (g s - g a) + θ • (g s - g b) := by
    module
  rw [hμ]
  refine ⟨?_, ?_⟩
  · calc ‖g s - ((1 - θ) • g a + θ • g b)‖ = ‖(1 - θ) • (g s - g a) + θ • (g s - g b)‖ := by
          rw [hexp]
      _ ≤ (1 - θ) * ‖g s - g a‖ + θ * ‖g s - g b‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0]
      _ ≤ (1 - θ) * (H * (b - a) ^ α * θ ^ α) + θ * (H * (b - a) ^ α * (1 - θ) ^ α) :=
          add_le_add (mul_le_mul_of_nonneg_left e1 (by linarith))
            (mul_le_mul_of_nonneg_left e2 hθ0)
      _ = H * (b - a) ^ α * ((1 - θ) * θ ^ α + θ * (1 - θ) ^ α) := by ring
  · have hC : 0 ≤ H * (b - a) ^ α := mul_nonneg hH0 (rpow_nonneg hba.le _)
    have h1 : θ ^ α ≤ 1 := rpow_le_one hθ0 hθ1 hα.le
    have h2 : (1 - θ) ^ α ≤ 1 := rpow_le_one (by linarith) (by linarith) hα.le
    have h3 : (1 - θ) * θ ^ α + θ * (1 - θ) ^ α ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - θ),
        mul_le_mul_of_nonneg_left h2 hθ0]
    calc H * (b - a) ^ α * ((1 - θ) * θ ^ α + θ * (1 - θ) ^ α) ≤ H * (b - a) ^ α * 1 :=
          mul_le_mul_of_nonneg_left h3 hC
      _ = H * (b - a) ^ α := mul_one _

/-- The bound `h_i² G_i / 8` for the interpolation error on cell `i ≥ 1`, when `G_i` bounds the
one-sided second derivative on `[t_i, t_{i+1}]` (from the proof of `am2_consistency`). -/
lemma interp_later_cell_le (m : Mesh T) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (hg2 : ContDiffOn ℝ 2 g (Ioc 0 T)) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < m.N) {G : ℝ}
    (hG : ∀ s ∈ Icc (m.t i) (m.t (i + 1)), ‖iteratedDerivWithin 2 g (Ioc 0 T) s‖ ≤ G) :
    ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      ‖g s - (((m.t (i + 1) - s) / (m.t (i + 1) - m.t i)) • g (m.t i) +
        ((s - m.t i) / (m.t (i + 1) - m.t i)) • g (m.t (i + 1)))‖ ≤ m.h i ^ 2 / 8 * G := by
  intro s hs
  have hab := m.lt_succ i hi
  have ha0 : 0 < m.t i := by
    have := m.t_lt_t (show 0 < i by omega) (show i ≤ m.N by omega)
    rwa [m.t_zero] at this
  have hsub : Ioo (m.t i) (m.t (i + 1)) ⊆ Ioc 0 T := fun x hx =>
    ⟨ha0.trans hx.1, hx.2.le.trans (m.t_le_T (by omega))⟩
  have hd1 : DifferentiableOn ℝ g (Ioc 0 T) := hg2.differentiableOn (by norm_num)
  have hd2 : DifferentiableOn ℝ (derivWithin g (Ioc 0 T)) (Ioc 0 T) :=
    (hg2.derivWithin (uniqueDiffOn_Ioc 0 T) (m := 1) (by norm_num)).differentiableOn
      (by norm_num)
  have hd2' : iteratedDerivWithin 2 g (Ioc 0 T) =
      derivWithin (derivWithin g (Ioc 0 T)) (Ioc 0 T) := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG (m.t i) ⟨le_rfl, hab.le⟩)
  have hcell : Icc (m.t i) (m.t (i + 1)) ⊆ Icc 0 T :=
    Icc_subset_Icc ha0.le (m.t_le_T (by omega))
  have key := norm_sub_linearInterp_le hab (hg.mono hcell)
    (f1 := derivWithin g (Ioc 0 T)) (f2 := iteratedDerivWithin 2 g (Ioc 0 T))
    (fun x hx => ((hd1 x (hsub hx)).hasDerivWithinAt).mono hsub)
    (fun x hx => by
      rw [hd2']
      exact ((hd2 x (hsub hx)).hasDerivWithinAt).mono hsub)
    (fun x hx => hG x (Ioo_subset_Icc_self hx)) hs
  have hquad : (s - m.t i) * (m.t (i + 1) - s) ≤ m.h i ^ 2 / 4 := by
    simp only [Mesh.h]
    nlinarith [sq_nonneg (2 * s - m.t i - m.t (i + 1))]
  calc _ ≤ G * ((s - m.t i) * (m.t (i + 1) - s)) / 2 := key
    _ ≤ m.h i ^ 2 / 8 * G := by nlinarith [mul_le_mul_of_nonneg_left hquad hG0]

/-- **Lemma 3.4**, the alternative first term, with hypotheses on `g`. Let `g` be continuous on
`[0, T]` and `C²` on `(0, T]`, let `g` have a Hölder constant `H_0` of order `α` on `[0, t_1]`,
and let `G_i` bound the second derivative on `[t_i, t_{i+1}]` for each `1 ≤ i < k`. Then
`‖R^{AM2}_k‖ ≤ A_{k,0} h_0^α H_0 + (1/8) ∑_{1 ≤ i < k} A_{k,i} h_i² G_i`. -/
theorem am2_consistency_holder [CompleteSpace E] (hα : 0 < α) (m : Mesh T) {g u : ℝ → E}
    {u0 : E} (hg : ContinuousOn g (Icc 0 T)) (hg2 : ContDiffOn ℝ 2 g (Ioc 0 T)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ m.N)
    (hu : u (m.t k) = u0 + ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) • g s) {H0 : ℝ}
    (hH0 : IsHolderConst α g 0 (m.t 1) H0) {G : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i < k → ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      ‖iteratedDerivWithin 2 g (Ioc 0 T) s‖ ≤ G i) :
    ‖am2Residual α m.t g u0 u k‖ ≤
      ab1Weight α m.t k 0 * m.h 0 ^ α * H0 +
        1 / 8 * ∑ i ∈ Ico 1 k, ab1Weight α m.t k i * m.h i ^ 2 * G i := by
  have h := am2Residual_le_of_interp hα m hg hk hu
    (B := fun i => if i = 0 then m.h 0 ^ α * H0 else m.h i ^ 2 / 8 * G i) ?_
  · rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < k), ite_eq_left rfl] at h
    refine h.trans_eq ?_
    rw [Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i hi => by
        rw [ite_eq_right (by have := (mem_Ico.mp hi).1; omega)]
        ring
  · intro i hi s hs
    by_cases hi0 : i = 0
    · subst hi0
      rw [ite_eq_left rfl]
      have h01 : m.t 0 < m.t (0 + 1) := m.lt_succ 0 (by omega)
      have hH0' : IsHolderConst α g (m.t 0) (m.t (0 + 1)) H0 := by
        simpa [m.t_zero] using hH0
      have hb := norm_sub_linearInterp_le_holder hα h01 hH0' hs
      calc _ ≤ H0 * (m.t (0 + 1) - m.t 0) ^ α := hb.1.trans hb.2
        _ = m.h 0 ^ α * H0 := by simp only [Mesh.h]; ring
    · rw [ite_eq_right hi0]
      exact interp_later_cell_le m hg hg2 (by omega) (by omega) (hG i (by omega) hi) s hs

/-- `max_{0 ≤ t ≤ b} ‖g(t) - g(0)‖`, written as a supremum. For `g` continuous on `[0, b]` it is
finite and attained (`norm_sub_le_oscFromZero`). -/
noncomputable def oscFromZero (g : ℝ → E) (b : ℝ) : ℝ :=
  sSup ((fun t => ‖g t - g 0‖) '' Icc 0 b)

/-- `‖g''‖_{L^∞(a, b)}`, written as the supremum of `‖g''(t)‖` over `a < t < b`. For `g` of
class `C²` on `(0, T]` and `[a, b] ⊆ (0, T]`, it is finite (`norm_deriv_deriv_le_secondDerivSup`),
and it equals the essential supremum because `g''` is continuous. -/
noncomputable def secondDerivSup (g : ℝ → E) (a b : ℝ) : ℝ :=
  sSup ((fun t => ‖deriv (deriv g) t‖) '' Ioo a b)

omit [NormedSpace ℝ E] in
/-- For `g` continuous on `[0, b]`, `‖g(t) - g(0)‖ ≤ max_{0 ≤ t ≤ b} ‖g(t) - g(0)‖`. -/
lemma norm_sub_le_oscFromZero {g : ℝ → E} {b : ℝ} (hg : ContinuousOn g (Icc 0 b)) :
    ∀ t ∈ Icc 0 b, ‖g t - g 0‖ ≤ oscFromZero g b := by
  have hbdd : BddAbove ((fun t => ‖g t - g 0‖) '' Icc 0 b) :=
    (isCompact_Icc.image_of_continuousOn (hg.sub continuousOn_const).norm).bddAbove
  exact fun t ht => le_csSup hbdd (mem_image_of_mem _ ht)

/-- On `(0, T)`, the one-sided second derivative on `(0, T]` is the second derivative. -/
lemma iteratedDerivWithin_two_eq {g : ℝ → E} (hg2 : ContDiffOn ℝ 2 g (Ioc 0 T)) {s : ℝ}
    (hs : s ∈ Ioo 0 T) : iteratedDerivWithin 2 g (Ioc 0 T) s = deriv (deriv g) s := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioc 0 T)
    (hg2.contDiffAt (Ioc_mem_nhds hs.1 hs.2)) ⟨hs.1, hs.2.le⟩, iteratedDeriv_eq_iterate]
  simp

/-- For `g` of class `C²` on `(0, T]` and `[a, b] ⊆ (0, T]`, `‖g''(t)‖ ≤ ‖g''‖_{L^∞(a, b)}` for
`a < t < b`, and the supremum is finite. -/
lemma norm_deriv_deriv_le_secondDerivSup {g : ℝ → E} (hg2 : ContDiffOn ℝ 2 g (Ioc 0 T))
    {a b : ℝ} (ha : 0 < a) (hbT : b ≤ T) :
    ∀ t ∈ Ioo a b, ‖deriv (deriv g) t‖ ≤ secondDerivSup g a b := by
  have hcont : ContinuousOn (iteratedDerivWithin 2 g (Ioc 0 T)) (Icc a b) :=
    (hg2.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Ioc 0 T)).mono
      (Icc_subset_Ioc ha hbT)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hbdd : BddAbove ((fun t => ‖deriv (deriv g) t‖) '' Ioo a b) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h := hC t (Ioo_subset_Icc_self ht)
    rwa [iteratedDerivWithin_two_eq hg2 ⟨ha.trans ht.1, ht.2.trans_le hbT⟩] at h
  exact fun t ht => le_csSup hbdd (mem_image_of_mem _ ht)

/-- A bound on `‖g''‖` on the open cell `(a, b)` holds for the one-sided second derivative on
`[a, b]`, by continuity. -/
lemma norm_iteratedDerivWithin_le_of_Ioo {g : ℝ → E} (hg2 : ContDiffOn ℝ 2 g (Ioc 0 T))
    {a b G : ℝ} (ha : 0 < a) (hab : a < b) (hbT : b ≤ T)
    (hG : ∀ s ∈ Ioo a b, ‖deriv (deriv g) s‖ ≤ G) :
    ∀ s ∈ Icc a b, ‖iteratedDerivWithin 2 g (Ioc 0 T) s‖ ≤ G := by
  have hcont : ContinuousOn (fun s => ‖iteratedDerivWithin 2 g (Ioc 0 T) s‖) (Icc a b) :=
    ((hg2.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Ioc 0 T)).mono
      (Icc_subset_Ioc ha hbT)).norm
  intro s hs
  rw [← closure_Ioo hab.ne] at hs hcont
  refine le_on_closure (fun x hx => ?_) hcont continuousOn_const hs
  rw [iteratedDerivWithin_two_eq hg2 ⟨ha.trans hx.1, hx.2.trans_le hbT⟩]
  exact hG x hx

/-- If `f` is `C²` near the graph of `u` and `u` is `C²` on `(0, T]`, which is part of (Sol_2),
then the forcing `g(t) = f(u(t), t)` is `C²` on `(0, T]`. -/
theorem forcing_contDiffOn_Ioc {f : E → ℝ → E} {u : ℝ → E}
    (hf : SecondDerivativeBound.C2NearGraph T f u) (hu2 : ContDiffOn ℝ 2 u (Ioc 0 T)) :
    ContDiffOn ℝ 2 (fun s => f (u s) s) (Ioc 0 T) := by
  obtain ⟨O, -, hgraph, hC2⟩ := hf
  have hp : ContDiffOn ℝ 2 (fun s => (u s, s)) (Ioc 0 T) := hu2.prodMk contDiffOn_id
  exact hC2.comp hp (fun s hs => hgraph s ⟨hs.1.le, hs.2⟩)

/-- On each later cell, the one-sided second derivative of a `C²` function on `(0, T]` is
bounded by `‖g''‖_{L^∞(t_i, t_{i+1})}`. -/
lemma norm_iteratedDerivWithin_le_secondDerivSup (m : Mesh T) {g : ℝ → E}
    (hg2 : ContDiffOn ℝ 2 g (Ioc 0 T)) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < m.N) :
    ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      ‖iteratedDerivWithin 2 g (Ioc 0 T) s‖ ≤ secondDerivSup g (m.t i) (m.t (i + 1)) := by
  have ha : 0 < m.t i := by
    have := m.t_lt_t (show 0 < i by omega) (show i ≤ m.N by omega)
    rwa [m.t_zero] at this
  exact norm_iteratedDerivWithin_le_of_Ioo hg2 ha (m.lt_succ i hi) (m.t_le_T (by omega))
    (norm_deriv_deriv_le_secondDerivSup hg2 ha (m.t_le_T (by omega)))

/-- **Lemma 3.4** (consistency error for AM2) under the hypotheses of the manuscript. Let `f` be
`C²` on an open set containing the graph of `u`, and let `u` solve the Volterra equation and
satisfy (Sol_2). Then for each `1 ≤ k ≤ N`, with `g(t) = f(u(t), t)`,
`‖R^{AM2}_k‖ ≤ 2 A_{k,0} max_{0 ≤ t ≤ t_1} ‖g(t) - g(0)‖
  + (1/8) ∑_{1 ≤ i < k} A_{k,i} h_i² ‖g''‖_{L^∞(t_i, t_{i+1})}`.
The maximum and the suprema are finite (`norm_sub_le_oscFromZero`,
`norm_deriv_deriv_le_secondDerivSup`). -/
theorem am2_consistency_of_solutionRegularity [CompleteSpace E] (hα : 0 < α) (m : Mesh T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} (hf : SecondDerivativeBound.C2NearGraph T f u)
    (hu : IsVolterraSolution α T f u0 u) (hsol : SolutionRegularity 2 α T u) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ m.N) :
    ‖am2Residual α m.t (fun s => f (u s) s) u0 u k‖ ≤
      2 * ab1Weight α m.t k 0 * oscFromZero (fun s => f (u s) s) (m.t 1) +
        1 / 8 * ∑ i ∈ Ico 1 k, ab1Weight α m.t k i * m.h i ^ 2 *
          secondDerivSup (fun s => f (u s) s) (m.t i) (m.t (i + 1)) := by
  have hg2 := forcing_contDiffOn_Ioc hf hsol.1
  exact am2_consistency hα m hu.2.1 hg2 hk1 hk (hu.2.2 _ ⟨m.t_nonneg hk, m.t_le_T hk⟩)
    (norm_sub_le_oscFromZero (hu.2.1.mono (Icc_subset_Icc le_rfl (m.t_le_T (by omega)))))
    (fun i hi1 hik => norm_iteratedDerivWithin_le_secondDerivSup m hg2 hi1 (by omega))

/-- `∂f/∂u` and `∂f/∂t` are bounded by the derivative of `F = uncurry f`. -/
lemma norm_partials_le {f : E → ℝ → E} {O : Set (E × ℝ)} (hO : IsOpen O)
    (hC1 : ContDiffOn ℝ 1 (Function.uncurry f) O) {x : E} {t : ℝ} (hp : (x, t) ∈ O) :
    ‖fderiv ℝ (fun y => f y t) x‖ ≤ ‖fderiv ℝ (Function.uncurry f) (x, t)‖ ∧
      ‖deriv (fun s => f x s) t‖ ≤ ‖fderiv ℝ (Function.uncurry f) (x, t)‖ := by
  set D := fderiv ℝ (Function.uncurry f) (x, t)
  refine ⟨?_, ?_⟩
  · rw [fderiv_partial_state_eq hO hC1 hp]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    calc ‖(D.comp (ContinuousLinearMap.inl ℝ E ℝ)) v‖ = ‖D (v, 0)‖ := rfl
      _ ≤ ‖D‖ * ‖((v, 0) : E × ℝ)‖ := D.le_opNorm _
      _ = ‖D‖ * ‖v‖ := by rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg v)]
  · rw [deriv_partial_time_eq hO hC1 hp]
    calc ‖D ((0 : E), (1 : ℝ))‖ ≤ ‖D‖ * ‖((0 : E), (1 : ℝ))‖ := D.le_opNorm _
      _ = ‖D‖ := by rw [Prod.norm_mk, norm_zero, norm_one, max_eq_right zero_le_one, mul_one]

/-- Under `C¹` near the graph of a continuous `u`, the derivative of `F = uncurry f` is bounded
on the graph `{(u(t), t) : 0 ≤ t ≤ T}`, which is compact. -/
lemma exists_bound_fderiv_on_graph {f : E → ℝ → E} {u : ℝ → E} (hf : C1NearGraph T f u)
    (hu : ContinuousOn u (Icc 0 T)) :
    ∃ F, ∀ t ∈ Icc 0 T, ‖fderiv ℝ (Function.uncurry f) (u t, t)‖ ≤ F := by
  obtain ⟨O, hO, hgraph, hC1⟩ := hf
  have hcont : ContinuousOn (fun t => fderiv ℝ (Function.uncurry f) (u t, t)) (Icc 0 T) :=
    (hC1.continuousOn_fderiv_of_isOpen hO le_rfl).comp (hu.prodMk continuousOn_id)
      (fun t ht => hgraph t ht)
  exact isCompact_Icc.exists_bound_of_continuousOn hcont

/-- Under `C¹` near the graph of a continuous `u` and (Sol_1), the forcing `g(t) = f(u(t), t)`
has a Hölder constant of order `α` on `[0, T]`: the bound `t^{1-α} ‖g'(t)‖ ≤ B` of
`forcing_deriv_bounds` gives the Hölder constant `B/α` by `holder_of_weighted_derivative`. -/
theorem forcing_isHolderConst (hα : 0 < α) (hα1 : α < 1) (hT : 0 < T) {f : E → ℝ → E}
    {u : ℝ → E} (hf : C1NearGraph T f u) (hsol : SolutionRegularity 1 α T u)
    (hu : ContinuousOn u (Icc 0 T)) :
    ∃ H, IsHolderConst α (fun s => f (u s) s) 0 T H := by
  obtain ⟨F, hF⟩ := exists_bound_fderiv_on_graph hf hu
  obtain ⟨O, hO, hgraph, hC1⟩ := hf
  have hFu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => f x t) (u t)‖ ≤ F := fun t ht =>
    (norm_partials_le hO hC1 (hgraph t ht)).1.trans (hF t ht)
  have hFt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => f (u t) s) t‖ ≤ F := fun t ht =>
    (norm_partials_le hO hC1 (hgraph t ht)).2.trans (hF t ht)
  obtain ⟨-, B, hB0, -, hgd, -, hgB⟩ :=
    forcing_deriv_bounds hα1 hT ⟨O, hO, hgraph, hC1⟩ hsol hFu hFt
  have hgc : ContinuousOn (fun s => f (u s) s) (Icc 0 T) :=
    hC1.continuousOn.comp (hu.prodMk continuousOn_id) (fun t ht => hgraph t ht)
  have h := holder_of_weighted_derivative (g := fun s => f (u s) s)
    (g' := deriv (fun s => f (u s) s)) (H := 0) (a := 0) (b := T) (Eh := B) hα hα1.le le_rfl
    hB0 hgc (fun x hx => (hgd x hx).differentiableAt.hasDerivAt) (fun x hx => by
      rw [sub_zero]
      calc x ^ (1 - α) * ‖deriv (fun s => f (u s) s) x‖ ≤ x ^ (1 - α) * (B * x ^ (α - 1)) :=
            mul_le_mul_of_nonneg_left (hgB x hx) (rpow_nonneg hx.1.le _)
        _ = B * (x ^ (1 - α) * x ^ (α - 1)) := by ring
        _ = B := by
            rw [← rpow_add hx.1, show 1 - α + (α - 1) = (0 : ℝ) by ring, rpow_zero, mul_one])
  exact ⟨B / α, fun r hr s hs hrs => by simpa using h r hr s hs hrs⟩

/-- **Lemma 3.4**, the alternative first term, under the hypotheses of the manuscript. Let
`0 < α < 1`, let `f` be `C²` on an open set containing the graph of `u`, and let `u` solve the
Volterra equation and satisfy (Sol_2). Then `g(t) = f(u(t), t)` is Hölder continuous of order
`α` on `[0, t_1]`, so `[g]_{C^α([0, t_1])}` is finite, and for each `1 ≤ k ≤ N`,
`‖R^{AM2}_k‖ ≤ A_{k,0} h_0^α [g]_{C^α([0, t_1])}
  + (1/8) ∑_{1 ≤ i < k} A_{k,i} h_i² ‖g''‖_{L^∞(t_i, t_{i+1})}`. -/
theorem am2_consistency_holder_of_solutionRegularity [CompleteSpace E] (hα : 0 < α)
    (hα1 : α < 1) (m : Mesh T) {f : E → ℝ → E} {u0 : E} {u : ℝ → E}
    (hf : SecondDerivativeBound.C2NearGraph T f u) (hu : IsVolterraSolution α T f u0 u)
    (hsol : SolutionRegularity 2 α T u) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m.N) :
    (∃ H, IsHolderConst α (fun s => f (u s) s) 0 (m.t 1) H) ∧
      ‖am2Residual α m.t (fun s => f (u s) s) u0 u k‖ ≤
        ab1Weight α m.t k 0 * m.h 0 ^ α * holderSeminorm α (fun s => f (u s) s) 0 (m.t 1) +
          1 / 8 * ∑ i ∈ Ico 1 k, ab1Weight α m.t k i * m.h i ^ 2 *
            secondDerivSup (fun s => f (u s) s) (m.t i) (m.t (i + 1)) := by
  have hT : 0 < T := by
    have := m.t_lt_t (show 0 < m.N by omega) le_rfl
    rwa [m.t_zero, m.t_last] at this
  obtain ⟨H, hH⟩ := forcing_isHolderConst hα hα1 hT hf.c1NearGraph
    (SecondDerivativeBound.solutionRegularity_mono (by norm_num) hsol) hu.1
  have hH1 : IsHolderConst α (fun s => f (u s) s) 0 (m.t 1) H :=
    hH.mono le_rfl (m.t_le_T (by omega))
  refine ⟨⟨H, hH1⟩, ?_⟩
  have hg2 := forcing_contDiffOn_Ioc hf hsol.1
  exact am2_consistency_holder hα m hu.2.1 hg2 hk1 hk (hu.2.2 _ ⟨m.t_nonneg hk, m.t_le_T hk⟩)
    (isHolderConst_holderSeminorm hH1)
    (fun i hi1 hik => norm_iteratedDerivWithin_le_secondDerivSup m hg2 hi1 (by omega))

/-- **Lemma 3.4** with explicit bounds on the later cells. Under the hypotheses of
`am2_consistency_of_solutionRegularity`, let `F_u, F_uu, F_ut, F_tt` bound the partial
derivatives of `f` on the graph of `u`, and let `M₁ = sup t^{1-α} ‖u'‖`, `M₂ = sup t^{2-α} ‖u''‖`,
finite by (Sol_2). The chain rule `forcing_second_deriv_bound` gives, on cell `i ≥ 1`,
`‖g''‖ ≤ F_tt + 2 F_ut M₁ t_i^{α-1} + F_uu (M₁ t_i^{α-1})² + F_u M₂ t_i^{α-2}`, hence
`‖R^{AM2}_k‖ ≤ 2 A_{k,0} max_{0 ≤ t ≤ t_1} ‖g(t) - g(0)‖ + (1/8) ∑_{1 ≤ i < k} A_{k,i} h_i²
  (F_tt + 2 F_ut M₁ t_i^{α-1} + F_uu (M₁ t_i^{α-1})² + F_u M₂ t_i^{α-2})`. -/
theorem am2_consistency_of_partial_bounds [CompleteSpace E] (hα : 0 < α) (hα1 : α ≤ 1)
    (m : Mesh T) {f : E → ℝ → E} {u0 : E} {u : ℝ → E}
    (hf : SecondDerivativeBound.C2NearGraph T f u) (hu : IsVolterraSolution α T f u0 u)
    (hsol : SolutionRegularity 2 α T u) {Fu Fuu Fut Ftt : ℝ}
    (hFu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => f x t) (u t)‖ ≤ Fu)
    (hFuu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => fderiv ℝ (fun y => f y t) x) (u t)‖ ≤ Fuu)
    (hFut : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => deriv (fun s => f x s) t) (u t)‖ ≤ Fut)
    (hFtt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => deriv (fun r => f (u t) r) s) t‖ ≤ Ftt)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m.N) :
    ‖am2Residual α m.t (fun s => f (u s) s) u0 u k‖ ≤
      2 * ab1Weight α m.t k 0 * oscFromZero (fun s => f (u s) s) (m.t 1) +
        1 / 8 * ∑ i ∈ Ico 1 k, ab1Weight α m.t k i * m.h i ^ 2 *
          (Ftt + 2 * Fut * (SecondDerivativeBound.firstWeightedNorm α T u * m.t i ^ (α - 1)) +
            Fuu * (SecondDerivativeBound.firstWeightedNorm α T u * m.t i ^ (α - 1)) ^ 2 +
            Fu * (SecondDerivativeBound.secondWeightedNorm α T u * m.t i ^ (α - 2))) := by
  have hT : 0 < T := by
    have := m.t_lt_t (show 0 < m.N by omega) le_rfl
    rwa [m.t_zero, m.t_last] at this
  set M₁ := SecondDerivativeBound.firstWeightedNorm α T u
  set M₂ := SecondDerivativeBound.secondWeightedNorm α T u
  obtain ⟨hM1, hu1⟩ := SecondDerivativeBound.norm_deriv_le_firstWeightedNorm hT
    (SecondDerivativeBound.solutionRegularity_mono (by norm_num) hsol)
  obtain ⟨-, hM2, hu2⟩ := SecondDerivativeBound.norm_deriv_deriv_le_secondWeightedNorm hT hsol
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hFu0 : 0 ≤ Fu := (norm_nonneg _).trans (hFu 0 h0)
  have hFuu0 : 0 ≤ Fuu := (norm_nonneg _).trans (hFuu 0 h0)
  have hFut0 : 0 ≤ Fut := (norm_nonneg _).trans (hFut 0 h0)
  refine (am2_consistency_of_solutionRegularity hα m hf hu hsol hk1 hk).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_)
      (by norm_num)))
  have hi' := mem_Ico.mp hi
  have hti : 0 < m.t i := by
    have := m.t_lt_t (show 0 < i by omega) (show i ≤ m.N by omega)
    rwa [m.t_zero] at this
  have hlt : m.t i < m.t (i + 1) := m.lt_succ i (by omega)
  have htT : m.t (i + 1) ≤ T := m.t_le_T (by omega)
  refine mul_le_mul_of_nonneg_left (csSup_le ((Set.nonempty_Ioo.mpr hlt).image _) ?_)
    (mul_nonneg (m.ab1Weight_nonneg hα (by omega) hk) (sq_nonneg _))
  rintro _ ⟨t, ht, rfl⟩
  have htT' : t ∈ Ioo 0 T := ⟨hti.trans ht.1, ht.2.trans_le htT⟩
  have hb := SecondDerivativeBound.forcing_second_deriv_bound hf hsol hFu hFuu hFut hFtt t htT'
  have e1 : ‖deriv u t‖ ≤ M₁ * m.t i ^ (α - 1) :=
    (hu1 t htT').trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hti ht.1.le (by linarith)) hM1)
  have e2 : ‖deriv (deriv u) t‖ ≤ M₂ * m.t i ^ (α - 2) :=
    (hu2 t htT').trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hti ht.1.le (by linarith)) hM2)
  calc ‖deriv (deriv (fun s => f (u s) s)) t‖ ≤
        Ftt + 2 * Fut * ‖deriv u t‖ + Fuu * ‖deriv u t‖ ^ 2 + Fu * ‖deriv (deriv u) t‖ := hb
    _ ≤ Ftt + 2 * Fut * (M₁ * m.t i ^ (α - 1)) + Fuu * (M₁ * m.t i ^ (α - 1)) ^ 2 +
        Fu * (M₂ * m.t i ^ (α - 2)) := by gcongr

end CaputoDiffEq.SchemeRemarks
