import CaputoDiffEq.RiccatiReference
import CaputoDiffEq.ExistenceAndRemarks

set_option autoImplicit false

/-!
# Existence of the European Riccati solution on `[0, 20]` (Appendix C)

`RiccatiReference.lean` proves the error bound of Appendix C for a solution of the Volterra form
(1.2) of the European Riccati equation `ᶜDᵅ u = f(u)`, `u(0) = 0`, with `f(u) = a + b u + c u²`
from (1.4). It assumes a solution on `[0, 20]` that satisfies (Sol_1). Its first-exit argument,
`RiccatiReference.norm_lt_one_of_caputo_riccati`, shows that the solution stays in the open unit
disk while it exists, but not that it exists up to `T = 20`. This file proves existence by the
cut-off argument of the paragraph "Error bound" of Appendix C, so that the final bound no longer
assumes a solution on `[0, 20]`.

## The cut-off equation

* `unitDiskBump` is the cut-off `χ` of Appendix C: a smooth function on `ℂ` with values in
  `[0, 1]`, equal to one on the closed unit disk and to zero outside the open disk of radius 2
  (Mathlib's `ContDiffBump` with inner radius 1 and outer radius 2).
* `diskCutoff F` is the right-hand side `χ F`. If `F` is `C¹`, then `χ F` is bounded
  (`exists_norm_diskCutoff_le`) and Lipschitz (`exists_lipschitzWith_diskCutoff`) on `ℂ`. It is
  `Cⁿ` when `F` is (`contDiff_diskCutoff`). The Riccati nonlinearity is a polynomial, so `χ f` is
  `C^∞` (`contDiff_diskCutoff_riccati`).
* `existsUnique_solution_of_lipschitzWith`: for a bounded right-hand side that is Lipschitz on the
  whole space, the Volterra equation has exactly one continuous solution on `[0, T]` for each
  `T ≥ 0`. Picard iteration as in Section 2.1 runs on the closed ball of radius `M K_{α+1}(T)`
  about `u₀` (`ExistenceAndRemarks.exists_solution_closedBall`), and uniqueness is
  `ExistenceAndRemarks.eq_of_isVolterraSolution_of_lipschitzOn` on the whole space.
  `existsUnique_diskCutoff_solution` applies it to `χ F`.

## The first-exit argument for the cut-off equation

* `norm_lt_one_of_caputo_riccati_of_norm_le_one` extends
  `RiccatiReference.norm_lt_one_of_caputo_riccati`: the Caputo equation `ᶜDᵅ u = f(u)` is needed
  only at the times at which `|u| ≤ 1`. If `t_*` is the first time with `|u(t_*)| ≥ 1`, then `u`
  lies in the closed unit disk on `[0, t_*]`, so the original lemma applies on `[0, t_*]` and gives
  `|u(t_*)| < 1`, a contradiction.
* `norm_lt_one_of_isVolterraSolution`: let `c ≥ 0` and `|a| + Re b + c < 0`. If `v` solves the
  Volterra equation with `v(0) = 0` and a right-hand side `F` that equals `f` on the closed unit
  disk, and `v` satisfies (Sol_1), then `|v| < 1` on `[0, T]`. The Caputo equation at each time
  comes from `RiccatiReference.caputoDeriv_eq_of_isVolterraSolution`.

## Existence and uniqueness for the Riccati equation

* `isVolterraSolution_riccati_of_diskCutoff`: a solution of the cut-off equation that satisfies
  (Sol_1) stays in the open unit disk, where `χ = 1`, so it solves the Riccati equation, and every
  continuous solution of the Riccati equation on `[0, T']` with `T' ≤ T` coincides with it there.
* `eq_of_isVolterraSolution_riccati`: two continuous solutions of the Riccati equation on
  `[0, T]` with the same initial value coincide. Both are bounded on `[0, T]`, and `f` is
  Lipschitz on each closed disk (`norm_riccati_sub_le`).
* `existsUnique_riccati_solution`: let `T ≥ 0`. If the solution of the cut-off equation on
  `[0, T]` satisfies (Sol_1), then the Riccati equation has a continuous solution on `[0, T]`. It
  satisfies (Sol_1), stays in the open unit disk, and every continuous solution on `[0, T']` with
  `T' ≤ T` coincides with it there.
* `roughHeston_reference_error_of_diskCutoff` is the error bound of Appendix C with existence
  proved. For (1.4) with `ξ = 1` and the parameters of Section 11, under the interval-arithmetic
  hypotheses of `RiccatiReference.roughHeston_reference_error_of_comparisonPoly`, the Riccati
  equation has a unique continuous solution `u` on `[0, 20]`, and
  `|u(t) - R(t^{3/4})| < 4.5 × 10⁻¹⁸` there.

## What is not formalized

* Theorem 2.2 is not formalized, as in the rest of the library. The results assume (Sol_1) for
  the solution of the cut-off equation, which Theorem 2.2 provides because `χ f` is smooth
  (`contDiff_diskCutoff_riccati`). In `existsUnique_riccati_solution` and
  `roughHeston_reference_error_of_diskCutoff`, the hypothesis states that every continuous
  solution of the cut-off equation on `[0, T]` satisfies (Sol_1). By
  `existsUnique_diskCutoff_solution`, there is exactly one such solution.
* The interval-arithmetic bounds on the comparison function enter as hypotheses, as in
  `RiccatiReference.lean`.

## Differences from the manuscript

* The manuscript runs Picard iteration on a closed disk about `0` of radius larger than
  `‖χ f‖_∞ K_{α+1}(20)`. Here the radius is `M K_{α+1}(T)` for a bound `M` of `|χ f|`, which
  `ExistenceAndRemarks.exists_solution_closedBall` allows.
* The manuscript ends with "by uniqueness, `u = ũ`", where `u` is the solution of the original
  equation. Here the solution of the Riccati equation is constructed as `ũ`, and uniqueness
  (`eq_of_isVolterraSolution_riccati`) shows that every continuous solution on `[0, T']` with
  `T' ≤ T` coincides with `ũ` there. This uses only that `f` is Lipschitz on bounded sets, not
  (Sol_1) for the other solution.
-/

open Real MeasureTheory intervalIntegral Set Filter Topology Metric
open scoped ContDiff

namespace CaputoDiffEq.RiccatiExistence

open RiccatiReference ExistenceAndRemarks

/-! ### The cut-off right-hand side -/

section Cutoff

/-- The cut-off function `χ` of Appendix C: a smooth bump function on `ℂ` with values in
`[0, 1]`, equal to one on the closed unit disk and to zero outside the open disk of radius `2`. -/
noncomputable def unitDiskBump : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cut-off right-hand side `χ F`, `x ↦ χ(x) F(x)`. -/
noncomputable def diskCutoff (F : ℂ → ℂ) (x : ℂ) : ℂ := unitDiskBump x • F x

/-- `χ = 1` on the closed unit disk. -/
theorem unitDiskBump_eq_one {x : ℂ} (hx : ‖x‖ ≤ 1) : unitDiskBump x = 1 :=
  unitDiskBump.one_of_mem_closedBall (by simpa [unitDiskBump] using hx)

/-- On the closed unit disk, `χ F = F`. -/
theorem diskCutoff_eq {F : ℂ → ℂ} {x : ℂ} (hx : ‖x‖ ≤ 1) : diskCutoff F x = F x := by
  simp [diskCutoff, unitDiskBump_eq_one hx]

/-- `χ F` is `Cⁿ` when `F` is. -/
theorem contDiff_diskCutoff {F : ℂ → ℂ} {n : ℕ∞} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (diskCutoff F) :=
  unitDiskBump.contDiff.smul hF

/-- `χ F` vanishes outside the open disk of radius `2`, so it has compact support. -/
theorem hasCompactSupport_diskCutoff (F : ℂ → ℂ) : HasCompactSupport (diskCutoff F) :=
  unitDiskBump.hasCompactSupport.smul_right

/-- If `F` is continuous, then `χ F` is bounded on `ℂ`. -/
theorem exists_norm_diskCutoff_le {F : ℂ → ℂ} (hF : Continuous F) :
    ∃ M, ∀ x, ‖diskCutoff F x‖ ≤ M :=
  (hasCompactSupport_diskCutoff F).exists_bound_of_continuous (unitDiskBump.continuous.smul hF)

/-- If `F` is `C¹`, then `χ F` is Lipschitz on `ℂ`, because it is `C¹` with compact support. -/
theorem exists_lipschitzWith_diskCutoff {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) :
    ∃ L, LipschitzWith L (diskCutoff F) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (hasCompactSupport_diskCutoff F)
    (contDiff_diskCutoff (n := 1) hF) (by norm_num)

/-- The Riccati nonlinearity `f(u) = a + b u + c u²` is `Cⁿ` on `ℂ`, viewed as a real plane,
for every `n`. -/
theorem contDiff_riccati (a b : ℂ) (c : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (riccati a b c) := by
  unfold riccati
  fun_prop

/-- The Riccati nonlinearity is continuous. -/
theorem continuous_riccati (a b : ℂ) (c : ℝ) : Continuous (riccati a b c) :=
  (contDiff_riccati a b c (n := 0)).continuous

/-- The cut-off Riccati right-hand side `χ f` is `C^∞` on `ℂ`. This is the smoothness with which
Theorem 2.2 gives (Sol_m), for each `m`, for the solution of the cut-off equation: `χ f` is
`C^{m+1}`, which supplies the local Lipschitz bounds on its derivatives through order `m`. -/
theorem contDiff_diskCutoff_riccati (a b : ℂ) (c : ℝ) :
    ContDiff ℝ ∞ (diskCutoff (riccati a b c)) :=
  contDiff_diskCutoff (n := ⊤) (contDiff_riccati a b c)

end Cutoff

/-! ### Existence for a bounded, globally Lipschitz right-hand side -/

section GlobalLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {α : ℝ}

omit [CompleteSpace E] in
/-- A solution of the Volterra equation on `[0, T]` solves it on `[0, T']` for each `T' ≤ T`. -/
theorem isVolterraSolution_mono {T T' : ℝ} (hT' : T' ≤ T) {f : E → ℝ → E} {u0 : E}
    {u : ℝ → E} (hu : IsVolterraSolution α T f u0 u) : IsVolterraSolution α T' f u0 u :=
  ⟨hu.1.mono (Icc_subset_Icc le_rfl hT'), hu.2.1.mono (Icc_subset_Icc le_rfl hT'),
    fun t ht => hu.2.2 t ⟨ht.1, ht.2.trans hT'⟩⟩

/-- **Existence and uniqueness for a bounded, globally Lipschitz right-hand side.** Let
`0 < α < 1` and `T ≥ 0`, and let `G : E → E` be bounded by `M` and `L`-Lipschitz on `E`. Then the
Volterra equation `u(t) = u₀ + ∫₀ᵗ K_α(t - s) G(u(s)) ds` has exactly one continuous solution on
`[0, T]`. Picard iteration on the closed ball of radius `M K_{α+1}(T)` about `u₀` gives the
solution (`exists_solution_closedBall`), and `eq_of_isVolterraSolution_of_lipschitzOn` on the
whole space gives uniqueness. -/
theorem existsUnique_solution_of_lipschitzWith (hα0 : 0 < α) (hα1 : α < 1) {T : ℝ} (hT : 0 ≤ T)
    {G : E → E} {L : NNReal} {M : ℝ} (hG : LipschitzWith L G) (hM : ∀ x, ‖G x‖ ≤ M) (u0 : E) :
    ∃ u : ℝ → E, IsVolterraSolution α T (fun x _ => G x) u0 u ∧
      ∀ w : ℝ → E, ContinuousOn w (Icc 0 T) →
        (∀ t ∈ Icc 0 T, w t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • G (w s)) →
        ∀ t ∈ Icc 0 T, w t = u t := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM u0)
  have hLip : ∀ x ∈ (univ : Set E), ∀ y ∈ (univ : Set E), ∀ t ∈ Icc (0 : ℝ) T,
      ‖(fun x (_ : ℝ) => G x) x t - (fun x (_ : ℝ) => G x) y t‖ ≤ L * ‖x - y‖ :=
    fun x _ y _ _ _ => by simpa [dist_eq_norm] using hG.dist_le_mul x y
  obtain ⟨u, hu, -, hfix⟩ := exists_solution_closedBall (f := fun x _ => G x) (u0 := u0) hα0 hT
    (mul_nonneg hM0 (kernelInt_nonneg hα0 hT)) L.coe_nonneg
    (hG.continuous.comp continuous_fst).continuousOn (fun x _ _ _ => hM x)
    (fun x _ y _ t ht => hLip x trivial y trivial t ht) le_rfl
  have huV : IsVolterraSolution α T (fun x _ => G x) u0 u :=
    ⟨hu, hG.continuous.comp_continuousOn hu, hfix⟩
  refine ⟨u, huV, fun w hwc hw => ?_⟩
  have hwV : IsVolterraSolution α T (fun x _ => G x) u0 w :=
    ⟨hwc, hG.continuous.comp_continuousOn hwc, hw⟩
  exact eq_of_isVolterraSolution_of_lipschitzOn hα0 hα1 L.coe_nonneg huV hwV hLip
    (fun _ _ => trivial) (fun _ _ => trivial)

end GlobalLipschitz

/-- **The cut-off equation has a unique solution on `[0, T]` (Appendix C).** Let `0 < α < 1`,
`T ≥ 0` and `u₀ ∈ ℂ`, and let `F` be `C¹` on `ℂ`. Then the Volterra equation with right-hand side
`χ F` has exactly one continuous solution on `[0, T]`: `χ F` is bounded and Lipschitz on `ℂ`
(`exists_norm_diskCutoff_le`, `exists_lipschitzWith_diskCutoff`). -/
theorem existsUnique_diskCutoff_solution {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) (u0 : ℂ) :
    ∃ u : ℝ → ℂ, IsVolterraSolution α T (fun x _ => diskCutoff F x) u0 u ∧
      ∀ w : ℝ → ℂ, ContinuousOn w (Icc 0 T) →
        (∀ t ∈ Icc 0 T, w t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • diskCutoff F (w s)) →
        ∀ t ∈ Icc 0 T, w t = u t := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_diskCutoff hF
  obtain ⟨M, hM⟩ := exists_norm_diskCutoff_le hF.continuous
  exact existsUnique_solution_of_lipschitzWith hα0 hα1 hT hL hM u0

/-! ### The first-exit argument -/

section FirstExit

/-- The class `CaputoRegular T` restricts to `[0, T']` for `0 ≤ T' ≤ T`. -/
theorem caputoRegular_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T T' : ℝ}
    {w : ℝ → E} (hw : CaputoRegular T w) (hT' : 0 ≤ T') (hT'T : T' ≤ T) :
    CaputoRegular T' w where
  continuousOn := hw.continuousOn.mono (Icc_subset_Icc le_rfl hT'T)
  contDiffOn := hw.contDiffOn.mono (Ioc_subset_Ioc le_rfl hT'T)
  intervalIntegrable_deriv := hw.intervalIntegrable_deriv.mono_set (by
    rw [uIcc_of_le hT', uIcc_of_le (hT'.trans hT'T)]
    exact Icc_subset_Icc le_rfl hT'T)

/-- **First-exit argument with the equation in the unit disk.** Let `0 < α < 1`, `c ≥ 0` and
`|a| + Re b + c < 0`. Let `u` belong to `CaputoRegular T` with `u(0) = 0`, and let
`ᶜDᵅ u(t) = f(u(t))` for each `0 < t ≤ T` with `|u(t)| ≤ 1`. Then `|u(t)| < 1` on `[0, T]`.

Suppose not, and let `t_*` be the first time with `|u(t_*)| ≥ 1`. Then `t_* > 0`, and by
continuity `|u| ≤ 1` on `[0, t_*]`. So the equation holds on `(0, t_*]`, and
`RiccatiReference.norm_lt_one_of_caputo_riccati` on `[0, t_*]` gives `|u(t_*)| < 1`, a
contradiction. -/
theorem norm_lt_one_of_caputo_riccati_of_norm_le_one {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {a b : ℂ} {c : ℝ} (hc : 0 ≤ c) (habc : ‖a‖ + b.re + c < 0) {u : ℝ → ℂ}
    (hu : CaputoRegular T u) (hu0 : u 0 = 0)
    (heq : ∀ t ∈ Ioc 0 T, ‖u t‖ ≤ 1 → caputoDeriv α u t = riccati a b c (u t)) :
    ∀ t ∈ Icc 0 T, ‖u t‖ < 1 := by
  by_contra hcon
  simp only [not_forall, not_lt] at hcon
  obtain ⟨t1, ht1, ht1n⟩ := hcon
  -- the first time `t_*` at which `|u| ≥ 1`
  set S : Set ℝ := Icc 0 T ∩ (fun t => ‖u t‖) ⁻¹' Ici 1 with hS
  have hSclosed : IsClosed S :=
    hu.continuousOn.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSbdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  set ts := sInf S with hts_def
  have hts : ts ∈ S := hSclosed.csInf_mem ⟨t1, ht1, ht1n⟩ hSbdd
  have hts1 : (1 : ℝ) ≤ ‖u ts‖ := hts.2
  have hbefore : ∀ s ∈ Icc 0 T, s < ts → ‖u s‖ < 1 := by
    intro s hs hlt
    by_contra h
    exact (not_le.2 hlt) (csInf_le hSbdd ⟨hs, not_lt.1 h⟩)
  have hts0 : 0 < ts := by
    rcases hts.1.1.lt_or_eq with h | h
    · exact h
    · rw [← h, hu0, norm_zero] at hts1
      linarith
  -- by continuity `|u(t_*)| ≤ 1`, so `u` lies in the closed unit disk on `[0, t_*]`
  have hle1 : ‖u ts‖ ≤ 1 := by
    have hcw : ContinuousWithinAt (fun s => ‖u s‖) (Ico 0 ts) ts :=
      (hu.continuousOn ts hts.1).norm.mono (fun s hs => ⟨hs.1, hs.2.le.trans hts.1.2⟩)
    have hmem : ts ∈ closure (Ico 0 ts) := by
      rw [closure_Ico hts0.ne]
      exact ⟨hts0.le, le_rfl⟩
    exact hcw.closure_le hmem continuousWithinAt_const
      (fun s hs => (hbefore s ⟨hs.1, hs.2.le.trans hts.1.2⟩ hs.2).le)
  have hdisk : ∀ s ∈ Icc 0 ts, ‖u s‖ ≤ 1 := by
    intro s hs
    rcases hs.2.lt_or_eq with h | h
    · exact (hbefore s ⟨hs.1, hs.2.trans hts.1.2⟩ h).le
    · rw [h]
      exact hle1
  -- the first-exit argument on `[0, t_*]`
  have hlt := norm_lt_one_of_caputo_riccati hα0 hα1 hc habc
    (caputoRegular_mono hu hts0.le hts.1.2) hu0
    (fun t ht => heq t ⟨ht.1, ht.2.trans hts.1.2⟩ (hdisk t ⟨ht.1.le, ht.2⟩)) ts
    ⟨hts0.le, le_rfl⟩
  linarith

/-- **The cut-off solution stays in the unit disk (Appendix C).** Let `0 < α < 1`, `c ≥ 0` and
`|a| + Re b + c < 0`, and let `F : ℂ → ℂ` equal `f` on the closed unit disk. If `v` solves the
Volterra equation `v(t) = ∫₀ᵗ K_α(t - s) F(v(s)) ds` on `[0, T]`, so that `v(0) = 0`, and
satisfies (Sol_1), then `|v(t)| < 1` on `[0, T]`.

By `RiccatiReference.caputoDeriv_eq_of_isVolterraSolution`, `ᶜDᵅ v(t) = F(v(t))` for each
`0 < t ≤ T`, and this equals `f(v(t))` whenever `|v(t)| ≤ 1`. So
`norm_lt_one_of_caputo_riccati_of_norm_le_one` applies. -/
theorem norm_lt_one_of_isVolterraSolution {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {a b : ℂ}
    {c : ℝ} (hc : 0 ≤ c) (habc : ‖a‖ + b.re + c < 0) {F : ℂ → ℂ}
    (hF : ∀ x : ℂ, ‖x‖ ≤ 1 → F x = riccati a b c x) {v : ℝ → ℂ}
    (hv : IsVolterraSolution α T (fun x _ => F x) 0 v) (hsol : SolutionRegularity 1 α T v) :
    ∀ t ∈ Icc 0 T, ‖v t‖ < 1 := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hreg := caputoRegular_of_solutionRegularity hα0 hT hv.1 hsol
  have hv0 : v 0 = 0 := by simpa using hv.2.2 0 ⟨le_rfl, hT⟩
  refine norm_lt_one_of_caputo_riccati_of_norm_le_one hα0 hα1 hc habc hreg hv0
    (fun s hs hs1 => ?_) t ht
  rw [caputoDeriv_eq_of_isVolterraSolution hα0 hα1 hv hsol hs]
  exact hF _ hs1

end FirstExit

/-! ### Existence and uniqueness for the Riccati equation -/

section Riccati

/-- **`f` is Lipschitz on each closed disk.** For `|x|, |y| ≤ r`,
`|f(x) - f(y)| ≤ (|b| + 2|c| r)|x - y|`, because `f(x) - f(y) = (b + c(x + y))(x - y)`. -/
theorem norm_riccati_sub_le (a b : ℂ) (c : ℝ) {r : ℝ} {x y : ℂ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖riccati a b c x - riccati a b c y‖ ≤ (‖b‖ + 2 * |c| * r) * ‖x - y‖ := by
  have key : riccati a b c x - riccati a b c y = (b + c * (x + y)) * (x - y) := by
    unfold riccati
    ring
  rw [key, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc ‖b + c * (x + y)‖ ≤ ‖b‖ + ‖(c : ℂ) * (x + y)‖ := norm_add_le _ _
    _ = ‖b‖ + |c| * ‖x + y‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖b‖ + |c| * (2 * r) := by
        gcongr
        linarith [norm_add_le x y]
    _ = ‖b‖ + 2 * |c| * r := by ring

/-- **Uniqueness for the Riccati equation.** Let `0 < α < 1`. Two continuous solutions of the
Volterra form of `ᶜDᵅ u = f(u)` on `[0, T]` with the same initial value coincide on `[0, T]`.
Both are bounded on `[0, T]`, say by `r ≥ 0`, and `f` is Lipschitz on the closed disk of radius
`r` (`norm_riccati_sub_le`), so `eq_of_isVolterraSolution_of_lipschitzOn` applies. -/
theorem eq_of_isVolterraSolution_riccati {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {a b : ℂ}
    {c : ℝ} {u0 : ℂ} {u w : ℝ → ℂ}
    (hu : IsVolterraSolution α T (fun x _ => riccati a b c x) u0 u)
    (hw : IsVolterraSolution α T (fun x _ => riccati a b c x) u0 w) :
    ∀ t ∈ Icc 0 T, w t = u t := by
  obtain ⟨Ru, hRu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  obtain ⟨Rw, hRw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.1
  set r := max (max Ru Rw) 0 with hr
  have hr0 : 0 ≤ r := le_max_right _ _
  exact eq_of_isVolterraSolution_of_lipschitzOn (D := closedBall 0 r) hα0 hα1
    (by positivity : 0 ≤ ‖b‖ + 2 * |c| * r) hu hw
    (fun x hx y hy _ _ => norm_riccati_sub_le a b c (mem_closedBall_zero_iff.1 hx)
      (mem_closedBall_zero_iff.1 hy))
    (fun t ht => mem_closedBall_zero_iff.2
      ((hRu t ht).trans ((le_max_left _ _).trans (le_max_left _ _))))
    (fun t ht => mem_closedBall_zero_iff.2
      ((hRw t ht).trans ((le_max_right _ _).trans (le_max_left _ _))))

/-- **The solution of the cut-off equation solves the Riccati equation (Appendix C).** Let
`0 < α < 1`, `c ≥ 0` and `|a| + Re b + c < 0`. Let `ũ` solve the Volterra equation with
right-hand side `χ f` and `ũ(0) = 0` on `[0, T]`, and let `ũ` satisfy (Sol_1). Then `ũ` stays in
the open unit disk on `[0, T]`, where `χ = 1`, so it solves the Volterra form of `ᶜDᵅ u = f(u)`,
`u(0) = 0`, on `[0, T]`. Every continuous solution of that equation on `[0, T']` with `T' ≤ T`
coincides with `ũ` there (`eq_of_isVolterraSolution_riccati`). -/
theorem isVolterraSolution_riccati_of_diskCutoff {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {a b : ℂ}
    {c : ℝ} (hc : 0 ≤ c) (habc : ‖a‖ + b.re + c < 0) {ũ : ℝ → ℂ}
    (hũ : IsVolterraSolution α T (fun x _ => diskCutoff (riccati a b c) x) 0 ũ)
    (hsol : SolutionRegularity 1 α T ũ) :
    IsVolterraSolution α T (fun x _ => riccati a b c x) 0 ũ ∧ (∀ t ∈ Icc 0 T, ‖ũ t‖ < 1) ∧
      ∀ T' ≤ T, ∀ w : ℝ → ℂ, ContinuousOn w (Icc 0 T') →
        (∀ t ∈ Icc 0 T', w t = ∫ s in (0 : ℝ)..t, kernel α (t - s) • riccati a b c (w s)) →
        ∀ t ∈ Icc 0 T', w t = ũ t := by
  have h1 := norm_lt_one_of_isVolterraSolution hα0 hα1 hc habc (fun x hx => diskCutoff_eq hx) hũ
    hsol
  have hR : IsVolterraSolution α T (fun x _ => riccati a b c x) 0 ũ := by
    refine ⟨hũ.1, (continuous_riccati a b c).comp_continuousOn hũ.1, fun t ht => ?_⟩
    rw [hũ.2.2 t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only [diskCutoff_eq (h1 s ⟨hs.1, hs.2.trans ht.2⟩).le]
  refine ⟨hR, h1, fun T' hT' w hwc hw => ?_⟩
  have hwV : IsVolterraSolution α T' (fun x _ => riccati a b c x) 0 w :=
    ⟨hwc, (continuous_riccati a b c).comp_continuousOn hwc, fun t ht => by
      rw [zero_add]
      exact hw t ht⟩
  exact eq_of_isVolterraSolution_riccati hα0 hα1 (isVolterraSolution_mono hT' hR) hwV

/-- **Existence of the Riccati solution through `T` (Appendix C).** Let `0 < α < 1`, `T ≥ 0`,
`c ≥ 0` and `|a| + Re b + c < 0`. The hypothesis `hsol` states that every continuous solution
`ũ` of the cut-off equation, the Volterra equation with right-hand side `χ f` and `ũ(0) = 0`,
satisfies (Sol_1) on `[0, T]`. Theorem 2.2 provides it because `χ f` is smooth
(`contDiff_diskCutoff_riccati`), and there is exactly one such `ũ`
(`existsUnique_diskCutoff_solution`).

Then the Volterra form of `ᶜDᵅ u = f(u)`, `u(0) = 0`, has a continuous solution `u` on `[0, T]`,
namely `ũ`. It satisfies (Sol_1), `|u| < 1` on `[0, T]`, and every continuous solution on
`[0, T']` with `T' ≤ T` coincides with `u` there. -/
theorem existsUnique_riccati_solution {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    {a b : ℂ} {c : ℝ} (hc : 0 ≤ c) (habc : ‖a‖ + b.re + c < 0)
    -- (Sol_1) for the solution of the cut-off equation, which Theorem 2.2 provides
    (hsol : ∀ ũ : ℝ → ℂ, IsVolterraSolution α T (fun x _ => diskCutoff (riccati a b c) x) 0 ũ →
      SolutionRegularity 1 α T ũ) :
    ∃ u : ℝ → ℂ, IsVolterraSolution α T (fun x _ => riccati a b c x) 0 u ∧
      SolutionRegularity 1 α T u ∧ (∀ t ∈ Icc 0 T, ‖u t‖ < 1) ∧
      ∀ T' ≤ T, ∀ w : ℝ → ℂ, ContinuousOn w (Icc 0 T') →
        (∀ t ∈ Icc 0 T', w t = ∫ s in (0 : ℝ)..t, kernel α (t - s) • riccati a b c (w s)) →
        ∀ t ∈ Icc 0 T', w t = u t := by
  obtain ⟨ũ, hũ, -⟩ := existsUnique_diskCutoff_solution hα0 hα1 hT (contDiff_riccati a b c) 0
  obtain ⟨hR, h1, huniq⟩ := isVolterraSolution_riccati_of_diskCutoff hα0 hα1 hc habc hũ (hsol ũ hũ)
  exact ⟨ũ, hR, hsol ũ hũ, h1, huniq⟩

end Riccati

/-! ### The error bound of Appendix C with existence proved -/

section Benchmark

/-- For (1.4) with `ξ = 1` and the parameters `κ = 1.15`, `ν = 0.39`, `ρ = -0.64` of
Section 11, the coefficients `a = -½(ξ² + iξ)`, `b = iρνξ - κ` and `c = ν²/2` of
`RiccatiReference.roughHestonRiccati_eq_riccati` satisfy `c ≥ 0` and `|a| + Re b + c < 0`. -/
theorem roughHeston_coeff_bounds :
    (0 : ℝ) ≤ 0.39 ^ 2 / 2 ∧
      ‖-(1 / 2) * (((1 : ℝ) : ℂ) ^ 2 + Complex.I * ((1 : ℝ) : ℂ))‖ +
          (Complex.I * ((-0.64 : ℝ) : ℂ) * ((0.39 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) -
            ((1.15 : ℝ) : ℂ)).re + 0.39 ^ 2 / 2 < 0 := by
  refine ⟨by positivity, ?_⟩
  have ha : ‖-(1 / 2 : ℂ) * (((1 : ℝ) : ℂ) ^ 2 + Complex.I * ((1 : ℝ) : ℂ))‖ ≤ 1 := by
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

/-- **The error bound of Appendix C, with existence on `[0, 20]` proved.** Consider (1.4) with
`ξ = 1` and the parameters `κ = 1.15`, `ν = 0.39`, `ρ = -0.64` of Section 11, `α = 3/4` and
`T = 20`. Let `R` be any function and let `w = comparisonPoly n c` be the comparison polynomial
in `x = t^{3/4}/10`. The hypotheses `hw_norm`, `hw_res` and `hwR` are the interval-arithmetic
bounds of `RiccatiReference.roughHeston_reference_error_of_comparisonPoly`. The hypothesis `hsol`
states that every continuous solution `ũ` of the cut-off equation, the Volterra equation with
right-hand side `χ f` and `ũ(0) = 0`, satisfies (Sol_1) on `[0, 20]`. Theorem 2.2 provides it
because `χ f` is smooth (`contDiff_diskCutoff_riccati`), and there is exactly one such `ũ`
(`existsUnique_diskCutoff_solution`).

Then the Riccati equation `ᶜDᵅ u = f(u)`, `u(0) = 0`, has a continuous solution `u` of its
Volterra form on `[0, 20]`, every continuous solution on `[0, T']` with `T' ≤ 20` coincides with
`u` there, and `|u(t) - R(t^{3/4})| < 4.5 × 10⁻¹⁸` on `[0, 20]`. -/
theorem roughHeston_reference_error_of_diskCutoff {R : ℝ → ℂ} {n : ℕ} {c : ℕ → ℂ}
    -- (Sol_1) for the solution of the cut-off equation, which Theorem 2.2 provides
    (hsol : ∀ ũ : ℝ → ℂ, IsVolterraSolution (3 / 4) 20
        (fun x _ => diskCutoff (roughHestonRiccati 1 1.15 0.39 (-0.64)) x) 0 ũ →
      SolutionRegularity 1 (3 / 4) 20 ũ)
    -- interval-arithmetic bounds, computed outside Lean
    (hw_norm : ∀ t ∈ Icc (0 : ℝ) 20, ‖comparisonPoly n c t‖ < 0.783)
    (hw_res : ∀ t ∈ Ioc (0 : ℝ) 20, ‖comparisonPolyCaputo n c t -
      roughHestonRiccati 1 1.15 0.39 (-0.64) (comparisonPoly n c t)‖ < 4.46e-18)
    (hwR : ∀ t ∈ Icc (0 : ℝ) 20, ‖comparisonPoly n c t - R (t ^ (3 / 4 : ℝ))‖ < 1.1e-34) :
    ∃ u : ℝ → ℂ,
      IsVolterraSolution (3 / 4) 20 (fun x _ => roughHestonRiccati 1 1.15 0.39 (-0.64) x) 0 u ∧
      (∀ T' ≤ (20 : ℝ), ∀ w : ℝ → ℂ, ContinuousOn w (Icc 0 T') →
        (∀ t ∈ Icc 0 T', w t = ∫ s in (0 : ℝ)..t,
          kernel (3 / 4) (t - s) • roughHestonRiccati 1 1.15 0.39 (-0.64) (w s)) →
        ∀ t ∈ Icc 0 T', w t = u t) ∧
      ∀ t ∈ Icc (0 : ℝ) 20, ‖u t - R (t ^ (3 / 4 : ℝ))‖ < 4.5e-18 := by
  have hFr := roughHestonRiccati_eq_riccati 1 1.15 0.39 (-0.64)
  obtain ⟨hc, habc⟩ := roughHeston_coeff_bounds
  rw [hFr] at hsol
  obtain ⟨u, hu, hsolu, -, huniq⟩ := existsUnique_riccati_solution (α := 3 / 4) (T := 20)
    (by norm_num) (by norm_num) (by norm_num) hc habc hsol
  rw [← hFr] at hu huniq
  exact ⟨u, hu, huniq, roughHeston_reference_error_of_comparisonPoly hu hsolu hw_norm hw_res hwR⟩

end Benchmark

end CaputoDiffEq.RiccatiExistence
