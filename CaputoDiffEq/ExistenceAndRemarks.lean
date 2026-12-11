import CaputoDiffEq.Regularity
import CaputoDiffEq.Defect

set_option autoImplicit false

/-!
# Existence of solutions and the remarks of Section 2

The rest of the library assumes a solution of the Volterra equation (1.2)
(`IsVolterraSolution` is a hypothesis). This file proves that solutions exist, following the
local existence paragraph of Section 2.1 of the manuscript, and formalizes Remarks 2.1, 2.4
and 2.5.

Throughout, `f : E → ℝ → E` is continuous and bounded by `M` on `closure Q × [0, T]`, and (Lip)
holds locally in `Q`: each point of `Q` has a neighbourhood on which `f(·, t)` is Lipschitz,
uniformly in `t ∈ [0, T]`, with its own constant. `volterraMap α f u₀ v` is the right-hand
side `Φ(v)(t) = u₀ + ∫₀ᵗ K_α(t - s) f(v(s), s) ds` of (1.2).

## Section 2.1: local existence

* `local_existence` is the local argument. There are a closed ball `B` of radius `ρ > 0` about
  `u₀`, contained in `Q` and in a neighbourhood where (Lip) holds with a constant `L`, and a
  time `0 < T₁ ≤ T`, such that `Φ` maps continuous paths in `B` into continuous paths in `B` on
  `[0, T₁]` and is a contraction with constant `L K_{α+1}(T₁) < 1` in the supremum norm. Its
  fixed point is the unique continuous solution of (1.2) on `[0, T₁]` with values in `B`.
* `norm_sub_le_of_solution` is the bound `|u(t) - u₀| ≤ M K_{α+1}(t)` for every solution of
  (1.2) on `[0, T']` with values in `Q`.
* `existsUnique_solution` is the "in particular": if `M K_{α+1}(T') < dist(u₀, Qᶜ)` with
  `0 ≤ T' ≤ T`, then (1.2) has exactly one continuous solution on `[0, T']` with values in `Q`,
  and it satisfies `IsVolterraSolution`. `existsUnique_solution_of_closedBall_subset` assumes
  instead that the closed ball of radius `M K_{α+1}(T')` about `u₀` lies in `Q`.
* The tools: `exists_solution_closedBall` constructs a solution by Picard iteration on a ball
  where `f` is bounded and Lipschitz, `eq_of_isVolterraSolution_of_lipschitzOn` proves
  uniqueness from `volterra_defect_error`, and `exists_lipschitz_of_isCompact` turns the local
  Lipschitz bounds into one Lipschitz bound on a compact subset of `Q`.

## Remark 2.1

`norm_ab1Seq_sub_le_of_mem` proves `|U_k - u₀| ≤ M K_{α+1}(t_k)` for AB1 whenever the preceding
states lie in `Q`, from the nonnegativity of the AB1 weights and their row sum.
`norm_pcPredictor_sub_le_of_mem` and `norm_pcSeq_sub_le_of_mem` prove the same bound for the
predictor and the corrector of the predictor–corrector, whose AM2 weights are nonnegative with
row sum `K_{α+1}(t_k)`. By induction, `ab1Seq_mem` and `pcSeq_mem` show that if
`M K_{α+1}(T') < dist(u₀, Qᶜ)`, all AB1 states and all predictors and corrected values at nodes
`t_k ≤ T'` lie in `Q`; the `_of_closedBall_subset` versions assume the ball condition instead.
With `T' = T` they give the hypotheses of Section 5 that all computed states lie in `Q`.

## Remark 2.4

* `intervalIntegrable_deriv_of_solutionRegularity`: under (Sol_1), `u'` is integrable on
  `[0, T]`.
* `sub_eq_integral_deriv_of_solutionRegularity` and
  `absolutelyContinuousOnInterval_of_solutionRegularity`: if moreover `u` is continuous on
  `[0, T]`, as every solution of (1.2) is, then `u(t) - u(s) = ∫ₛᵗ u'` for `0 ≤ s ≤ t ≤ T` and
  `u` is absolutely continuous on `[0, T]`.
* `u''` and `g''` can grow like `t^{α-2}`. For the system `ᶜDᵅx = 1`, `ᶜDᵅy = x` with zero data
  (`pairRhs`), `pairSolution_isVolterraSolution` shows that
  `u(t) = (t^α/Γ(1+α), t^{2α}/Γ(1+2α))` solves (1.2), and `pairRhs_pairSolution` that
  `g(t) = (1, t^α/Γ(1+α))`. `pairSolution_fst_deriv_deriv` and `pairForcing_snd_deriv_deriv`
  show that the first component of `u''` and the second component of `g''` equal
  `α(α-1)/Γ(α+1) t^{α-2}`, a nonzero multiple of `t^{α-2}` (`pair_coeff_ne_zero`), and
  `not_integrableOn_pairSolution_fst_deriv_deriv` and
  `not_integrableOn_pairForcing_snd_deriv_deriv` show that they are not integrable on `(0, T)`.

## Remark 2.5

`tendsto_rpow_smul_deriv_of_solutionRegularity`: under (Sol_1), `t^β u'(t) → 0` as `t → 0⁺` for
each `β > 1 - α`.

## Differences from the manuscript

* The manuscript continues the local solution to a maximal one in `Q` and applies the bound
  along it. No maximal continuation is constructed here, and no restarted problem at a positive
  time is needed. `existsUnique_solution` builds the solution on all of `[0, T']` at once: `f`
  is Lipschitz on the compact ball of radius `M K_{α+1}(T')`, and the Picard iterates converge
  on `[0, T']` because their successive differences are bounded by the terms
  `ρ (L t^α)^n / Γ(1 + nα)` of a Mittag-Leffler series. This requires no smallness of
  `L K_{α+1}(T')`. Uniqueness among solutions with values in `Q` follows from the a priori bound
  and `volterra_defect_error`.
* In `local_existence`, the fixed point is obtained from the same Picard iteration and its
  uniqueness from `volterra_defect_error`, rather than from Banach's fixed-point theorem. The
  contraction estimate with constant `L K_{α+1}(T₁) < 1` is proved and stated.
* `dist(u₀, ∂Q)` is written `infDist u₀ Qᶜ`; the two agree for `u₀ ∈ Q` open in `ℝ^d` with
  `Q ≠ ℝ^d`. Mathlib sets `infDist u₀ ∅ = 0`, so this form of the condition never holds for
  `Q = E`; the `_of_closedBall_subset` versions cover that case.
* The states lie in a real normed space `E`. `local_existence` needs only completeness, the
  results on `[0, T']` need finite dimension (closed balls are compact), as for `ℝ^d` in the
  manuscript. Openness of `Q` is used only in `local_existence`. `exists_solution_closedBall`
  holds for every `α > 0`; `α < 1` enters only through `volterra_defect_error`, which gives
  uniqueness.
* (Sol_1) does not control `u` at `t = 0`, so the integral identity and the absolute continuity
  of Remark 2.4 also assume that `u` is continuous on `[0, T]`, which holds for every solution of
  (1.2).

## What is not formalized

* The remaining sentences of Remark 2.4 ("a fractional Grönwall inequality can therefore be
  applied after one differentiation", and the splitting at `(1 - θ)t`) and the first sentence
  of Remark 2.5 describe the proofs of Lemma 2.3 and of bound (2.6), which are formalized in
  `Regularity.lean` and `SecondDerivativeBound.lean`.
* The last two sentences of Remark 2.1 fix the notation for the mesh and refer to the
  unit-disk bound of Appendix C, which is `RiccatiReference.norm_lt_one_of_caputo_riccati`.
-/

open Real MeasureTheory intervalIntegral Set Filter Topology Metric

namespace CaputoDiffEq.ExistenceAndRemarks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}

/-- The right-hand side of the Volterra equation (1.2) applied to a path `v`:
`Φ(v)(t) = u₀ + ∫₀ᵗ K_α(t - s) f(v(s), s) ds`. -/
noncomputable def volterraMap (α : ℝ) (f : E → ℝ → E) (u0 : E) (v : ℝ → E) (t : ℝ) : E :=
  u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • f (v s) s

/-- If `‖g(s)‖ ≤ B` on `(0, t]`, then `‖∫₀ᵗ K_α(t - s) g(s) ds‖ ≤ B K_{α+1}(t)`. -/
lemma norm_integral_kernel_smul_le_mul_kernelInt (hα : 0 < α) {g : ℝ → E} {B t : ℝ}
    (ht : 0 ≤ t) (hg : ∀ s ∈ Ioc 0 t, ‖g s‖ ≤ B) :
    ‖∫ s in (0 : ℝ)..t, kernel α (t - s) • g s‖ ≤ B * kernelInt α t := by
  have hK : IntervalIntegrable (fun s => kernel α (t - s)) volume 0 t :=
    intervalIntegrable_kernel hα t 0 t
  calc ‖∫ s in (0 : ℝ)..t, kernel α (t - s) • g s‖
      ≤ ∫ s in (0 : ℝ)..t, kernel α (t - s) * B := by
        apply intervalIntegral.norm_integral_le_of_norm_le ht
        · refine Eventually.of_forall fun s hs => ?_
          have hk := kernel_nonneg hα (sub_nonneg.mpr hs.2)
          rw [norm_smul, Real.norm_of_nonneg hk]
          exact mul_le_mul_of_nonneg_left (hg s hs) hk
        · exact hK.mul_const B
    _ = B * kernelInt α t := by
        rw [intervalIntegral.integral_mul_const, integral_kernel hα 0 t t, sub_zero, sub_self,
          kernelInt_zero hα, sub_zero, mul_comm]

/-- Rescaling the Riemann–Liouville integral to `[0, 1]`: for `t ≥ 0`,
`∫₀ᵗ K_α(t - s) g(s) ds = t^α ∫₀¹ K_α(1 - v) g(t v) dv`. -/
lemma integral_kernel_smul_eq_rpow_smul (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) (g : ℝ → E) :
    ∫ s in (0 : ℝ)..t, kernel α (t - s) • g s =
      t ^ α • ∫ v in (0 : ℝ)..1, kernel α (1 - v) • g (t * v) := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp [zero_rpow hα.ne']
  have h1 := intervalIntegral.integral_comp_mul_left (fun s => kernel α (t - s) • g s)
    (a := 0) (b := 1) htpos.ne'
  simp only [mul_zero, mul_one] at h1
  have h2 : ∫ v in (0 : ℝ)..1, kernel α (t - t * v) • g (t * v) =
      ∫ v in (0 : ℝ)..1, t ^ (α - 1) • (kernel α (1 - v) • g (t * v)) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    simp only [smul_smul]
    congr 1
    simp only [kernel]
    rw [show t - t * v = t * (1 - v) by ring, mul_rpow htpos.le (by linarith [hv.2])]
    ring
  rw [h2, intervalIntegral.integral_smul] at h1
  have h3 : ∫ s in (0 : ℝ)..t, kernel α (t - s) • g s =
      t • t ^ (α - 1) • ∫ v in (0 : ℝ)..1, kernel α (1 - v) • g (t * v) := by
    rw [h1, smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
  rw [h3, smul_smul]
  congr 1
  rw [show α = 1 + (α - 1) by ring, rpow_add htpos, rpow_one]
  ring_nf

/-- **Continuity of the Riemann–Liouville integral up to `t = 0`.** If `g` is continuous on
`[0, T]`, then `t ↦ ∫₀ᵗ K_α(t - s) g(s) ds` is continuous on `[0, T]`. After the rescaling
`s = t v`, the integrand `K_α(1 - v) g(t v)` is dominated by `K_α(1 - v) sup ‖g‖`. -/
lemma continuousOn_integral_kernel_smul_Icc (hα : 0 < α) {g : ℝ → E} {T : ℝ}
    (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, kernel α (t - s) • g s) (Icc 0 T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hmem : ∀ t ∈ Icc 0 T, ∀ v ∈ Icc (0 : ℝ) 1, t * v ∈ Icc 0 T := fun t ht v hv =>
    ⟨mul_nonneg ht.1 hv.1, by nlinarith [ht.1, ht.2, hv.1, hv.2]⟩
  set Ψ : ℝ → E := fun t => ∫ v in (0 : ℝ)..1, kernel α (1 - v) • g (t * v)
  have hΨc : ContinuousOn Ψ (Icc 0 T) := by
    intro t₀ ht₀
    apply intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun v => kernel α (1 - v) * C)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hcont : ContinuousOn (fun v => g (t * v)) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact hg.comp (by fun_prop) (hmem t ht)
      exact ((intervalIntegrable_kernel hα 1 0 1).smul_continuousOn hcont).def'.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine Eventually.of_forall (fun v hv => ?_)
      rw [uIoc_of_le zero_le_one] at hv
      have hk := kernel_nonneg hα (by linarith [hv.2] : (0 : ℝ) ≤ 1 - v)
      rw [norm_smul, Real.norm_of_nonneg hk]
      exact mul_le_mul_of_nonneg_left (hC _ (hmem t ht v ⟨hv.1.le, hv.2⟩)) hk
    · exact (intervalIntegrable_kernel hα 1 0 1).mul_const C
    · refine Eventually.of_forall (fun v hv => ?_)
      rw [uIoc_of_le zero_le_one] at hv
      have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
      have hmaps : MapsTo (fun t : ℝ => t * v) (Icc 0 T) (Icc 0 T) := fun t ht => hmem t ht v hv'
      have h1 : ContinuousWithinAt (fun t : ℝ => t * v) (Icc 0 T) t₀ :=
        (continuous_id.mul continuous_const).continuousWithinAt
      exact continuousWithinAt_const.smul
        (ContinuousWithinAt.comp (f := fun t : ℝ => t * v) (hg (t₀ * v) (hmem t₀ ht₀ v hv'))
          h1 hmaps)
  have hpow : ContinuousOn (fun t : ℝ => t ^ α) (Icc 0 T) :=
    (continuous_rpow_const hα.le).continuousOn
  exact (hpow.smul hΨc).congr fun t ht => integral_kernel_smul_eq_rpow_smul hα ht.1 g

/-! ### The right-hand side of (1.2) on paths with values in a set of states -/

section Paths

variable {S : Set E} {f : E → ℝ → E} {u0 : E} {T' M L : ℝ}

omit [NormedSpace ℝ E] in
/-- If `f` is continuous on `S × [0, T']` and `v` is a continuous path in `S`, then
`s ↦ f(v(s), s)` is continuous on `[0, T']`. -/
lemma continuousOn_comp_path (hfc : ContinuousOn (Function.uncurry f) (S ×ˢ Icc 0 T'))
    {v : ℝ → E} (hv : ContinuousOn v (Icc 0 T')) (hvS : ∀ t ∈ Icc 0 T', v t ∈ S) :
    ContinuousOn (fun s => f (v s) s) (Icc 0 T') :=
  hfc.comp (hv.prodMk continuousOn_id) (fun s hs => ⟨hvS s hs, hs⟩)

/-- `Φ(v)` is continuous on `[0, T']` for every continuous path `v` in `S`. -/
lemma continuousOn_volterraMap (hα : 0 < α)
    (hfc : ContinuousOn (Function.uncurry f) (S ×ˢ Icc 0 T')) {v : ℝ → E}
    (hv : ContinuousOn v (Icc 0 T')) (hvS : ∀ t ∈ Icc 0 T', v t ∈ S) :
    ContinuousOn (volterraMap α f u0 v) (Icc 0 T') :=
  continuousOn_const.add
    (continuousOn_integral_kernel_smul_Icc hα (continuousOn_comp_path hfc hv hvS))

/-- If `‖f‖ ≤ M` on `S × [0, T']` and `v` takes values in `S`, then
`‖Φ(v)(t) - u₀‖ ≤ M K_{α+1}(t)` for `0 ≤ t ≤ T'`. -/
lemma norm_volterraMap_sub_le (hα : 0 < α) (hM : ∀ x ∈ S, ∀ t ∈ Icc 0 T', ‖f x t‖ ≤ M)
    {v : ℝ → E} (hvS : ∀ t ∈ Icc 0 T', v t ∈ S) {t : ℝ} (ht : t ∈ Icc 0 T') :
    ‖volterraMap α f u0 v t - u0‖ ≤ M * kernelInt α t := by
  rw [volterraMap, add_sub_cancel_left]
  exact norm_integral_kernel_smul_le_mul_kernelInt hα ht.1 fun s hs =>
    hM _ (hvS s ⟨hs.1.le, hs.2.trans ht.2⟩) s ⟨hs.1.le, hs.2.trans ht.2⟩

/-- `Φ(v) - Φ(w)` is the integral of `K_α(t - s)(f(v(s), s) - f(w(s), s))`. -/
lemma volterraMap_sub_volterraMap (hα : 0 < α)
    (hfc : ContinuousOn (Function.uncurry f) (S ×ˢ Icc 0 T')) {v w : ℝ → E}
    (hv : ContinuousOn v (Icc 0 T')) (hw : ContinuousOn w (Icc 0 T'))
    (hvS : ∀ t ∈ Icc 0 T', v t ∈ S) (hwS : ∀ t ∈ Icc 0 T', w t ∈ S) {t : ℝ}
    (ht : t ∈ Icc 0 T') :
    volterraMap α f u0 v t - volterraMap α f u0 w t =
      ∫ s in (0 : ℝ)..t, kernel α (t - s) • (f (v s) s - f (w s) s) := by
  have hsub : uIcc 0 t ⊆ Icc 0 T' := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
  have hK := intervalIntegrable_kernel hα t 0 t
  rw [volterraMap, volterraMap, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    (hK.smul_continuousOn ((continuousOn_comp_path hfc hv hvS).mono hsub))
    (hK.smul_continuousOn ((continuousOn_comp_path hfc hw hwS).mono hsub))]
  simp only [smul_sub]

/-- **Contraction estimate in the supremum norm.** If `f(·, t)` is `L`-Lipschitz on `S` and
`‖v - w‖ ≤ D` on `[0, T']`, then `‖Φ(v)(t) - Φ(w)(t)‖ ≤ L D K_{α+1}(t)`. -/
lemma norm_volterraMap_sub_volterraMap_le (hα : 0 < α)
    (hfc : ContinuousOn (Function.uncurry f) (S ×ˢ Icc 0 T'))
    (hLip : ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc 0 T', ‖f x t - f y t‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    {v w : ℝ → E} (hv : ContinuousOn v (Icc 0 T')) (hw : ContinuousOn w (Icc 0 T'))
    (hvS : ∀ t ∈ Icc 0 T', v t ∈ S) (hwS : ∀ t ∈ Icc 0 T', w t ∈ S) {D : ℝ}
    (hD : ∀ s ∈ Icc 0 T', ‖v s - w s‖ ≤ D) {t : ℝ} (ht : t ∈ Icc 0 T') :
    ‖volterraMap α f u0 v t - volterraMap α f u0 w t‖ ≤ L * D * kernelInt α t := by
  rw [volterraMap_sub_volterraMap hα hfc hv hw hvS hwS ht]
  refine norm_integral_kernel_smul_le_mul_kernelInt hα ht.1 fun s hs => ?_
  have hs' : s ∈ Icc 0 T' := ⟨hs.1.le, hs.2.trans ht.2⟩
  exact (hLip _ (hvS s hs') _ (hwS s hs') s hs').trans (mul_le_mul_of_nonneg_left (hD s hs') hL)

/-- **One Picard step with the Mittag-Leffler weights.** If `f(·, t)` is `L`-Lipschitz on `S`
and `‖v(s) - w(s)‖ ≤ D (L s^α)^n / Γ(1 + nα)` on `[0, T']`, then
`‖Φ(v)(t) - Φ(w)(t)‖ ≤ D (L t^α)^{n+1} / Γ(1 + (n+1)α)`. -/
lemma norm_volterraMap_sub_volterraMap_le_pow (hα : 0 < α)
    (hfc : ContinuousOn (Function.uncurry f) (S ×ˢ Icc 0 T'))
    (hLip : ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc 0 T', ‖f x t - f y t‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    {v w : ℝ → E} (hv : ContinuousOn v (Icc 0 T')) (hw : ContinuousOn w (Icc 0 T'))
    (hvS : ∀ t ∈ Icc 0 T', v t ∈ S) (hwS : ∀ t ∈ Icc 0 T', w t ∈ S) {D : ℝ} (n : ℕ)
    (hD : ∀ s ∈ Icc 0 T', ‖v s - w s‖ ≤ D * ((L * s ^ α) ^ n / Gamma (1 + n * α))) {t : ℝ}
    (ht : t ∈ Icc 0 T') :
    ‖volterraMap α f u0 v t - volterraMap α f u0 w t‖ ≤
      D * ((L * t ^ α) ^ (n + 1) / Gamma (1 + (n + 1 : ℕ) * α)) := by
  rw [volterraMap_sub_volterraMap hα hfc hv hw hvS hwS ht]
  set φ : ℝ → ℝ := fun s => (L * s ^ α) ^ n / Gamma (1 + n * α) with hφ
  have hφc : Continuous φ := by
    simp only [hφ]
    exact ((continuous_const.mul (continuous_rpow_const hα.le)).pow n).div_const _
  have hK := intervalIntegrable_kernel hα t 0 t
  calc ‖∫ s in (0 : ℝ)..t, kernel α (t - s) • (f (v s) s - f (w s) s)‖
      ≤ ∫ s in (0 : ℝ)..t, kernel α (t - s) * (L * (D * φ s)) := by
        apply intervalIntegral.norm_integral_le_of_norm_le ht.1
        · refine Eventually.of_forall fun s hs => ?_
          have hs' : s ∈ Icc 0 T' := ⟨hs.1.le, hs.2.trans ht.2⟩
          have hk := kernel_nonneg hα (sub_nonneg.mpr hs.2)
          rw [norm_smul, Real.norm_of_nonneg hk]
          refine mul_le_mul_of_nonneg_left ?_ hk
          exact (hLip _ (hvS s hs') _ (hwS s hs') s hs').trans
            (mul_le_mul_of_nonneg_left (hD s hs') hL)
        · exact hK.mul_continuousOn (continuous_const.mul (continuous_const.mul hφc)).continuousOn
    _ = D * (L * ∫ s in (0 : ℝ)..t, φ s * kernel α (t - s)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        congr 1
        funext s
        ring
    _ = D * ((L * t ^ α) ^ (n + 1) / Gamma (1 + (n + 1 : ℕ) * α)) := by
        rw [mul_integral_mittagLeffler_term_mul_kernel hα L n ht.1]

end Paths

/-! ### Existence by Picard iteration -/

/-- The Picard iterates `v₀ = u₀`, `v_{n+1} = Φ(v_n)` of the right-hand side of (1.2). -/
noncomputable def picardIter (α : ℝ) (f : E → ℝ → E) (u0 : E) : ℕ → ℝ → E
  | 0 => fun _ => u0
  | n + 1 => volterraMap α f u0 (picardIter α f u0 n)

/-- **Existence on a ball.** Let `f` be continuous on `B × [0, T']`, where `B` is the closed
ball of radius `ρ` about `u₀`, bounded there by `M` and `L`-Lipschitz in the state. If
`M K_{α+1}(T') ≤ ρ`, then (1.2) has a continuous solution on `[0, T']` with values in `B`.

The Picard iterates stay in `B` because `‖Φ(v)(t) - u₀‖ ≤ M K_{α+1}(t)`, and
`‖v_{n+1}(t) - v_n(t)‖ ≤ ρ (L t^α)^n / Γ(1 + nα)` by
`norm_volterraMap_sub_volterraMap_le_pow`. These are the terms of the Mittag-Leffler series of
`ρ E_α(L T'^α)`, so the iterates converge uniformly on `[0, T']`. No smallness of `L K_{α+1}(T')`
is needed, and the result holds for every `α > 0`. -/
theorem exists_solution_closedBall [CompleteSpace E] (hα : 0 < α) {f : E → ℝ → E} {u0 : E}
    {T' ρ M L : ℝ} (hT' : 0 ≤ T') (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hfc : ContinuousOn (Function.uncurry f) (closedBall u0 ρ ×ˢ Icc 0 T'))
    (hM : ∀ x ∈ closedBall u0 ρ, ∀ t ∈ Icc 0 T', ‖f x t‖ ≤ M)
    (hLip : ∀ x ∈ closedBall u0 ρ, ∀ y ∈ closedBall u0 ρ, ∀ t ∈ Icc 0 T',
      ‖f x t - f y t‖ ≤ L * ‖x - y‖)
    (hMρ : M * kernelInt α T' ≤ ρ) :
    ∃ u : ℝ → E, ContinuousOn u (Icc 0 T') ∧ (∀ t ∈ Icc 0 T', u t ∈ closedBall u0 ρ) ∧
      ∀ t ∈ Icc 0 T', u t = volterraMap α f u0 u t := by
  set B := closedBall u0 ρ
  have hu0B : u0 ∈ B := mem_closedBall_self hρ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM u0 hu0B 0 ⟨le_rfl, hT'⟩)
  set v := picardIter α f u0
  have hvsucc : ∀ n, v (n + 1) = volterraMap α f u0 (v n) := fun n => rfl
  -- `‖Φ(w)(t) - u₀‖ ≤ M K_{α+1}(t) ≤ ρ`
  have hstep : ∀ w : ℝ → E, (∀ t ∈ Icc 0 T', w t ∈ B) →
      ∀ t ∈ Icc 0 T', ‖volterraMap α f u0 w t - u0‖ ≤ ρ := fun w hw t ht =>
    (norm_volterraMap_sub_le hα hM hw ht).trans
      ((mul_le_mul_of_nonneg_left (kernelInt_le_kernelInt hα ht.1 ht.2) hM0).trans hMρ)
  -- the iterates are continuous paths in `B`
  have hvB : ∀ n, ContinuousOn (v n) (Icc 0 T') ∧ ∀ t ∈ Icc 0 T', v n t ∈ B := by
    intro n
    induction n with
    | zero => exact ⟨continuousOn_const, fun _ _ => hu0B⟩
    | succ n ih =>
      rw [hvsucc]
      exact ⟨continuousOn_volterraMap hα hfc ih.1 ih.2, fun t ht =>
        mem_closedBall_iff_norm.mpr (hstep _ ih.2 t ht)⟩
  -- successive differences are bounded by the terms of the Mittag-Leffler series
  have hdiff : ∀ n, ∀ t ∈ Icc 0 T',
      ‖v (n + 1) t - v n t‖ ≤ ρ * ((L * t ^ α) ^ n / Gamma (1 + n * α)) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rw [hvsucc 0, show v 0 t = u0 from rfl]
      simpa using hstep _ (hvB 0).2 t ht
    | succ n ih =>
      intro t ht
      show ‖volterraMap α f u0 (v (n + 1)) t - volterraMap α f u0 (v n) t‖ ≤ _
      exact norm_volterraMap_sub_volterraMap_le_pow hα hfc hLip hL (hvB (n + 1)).1 (hvB n).1
        (hvB (n + 1)).2 (hvB n).2 n ih ht
  set a : ℕ → ℝ := fun n => ρ * ((L * T' ^ α) ^ n / Gamma (1 + n * α))
  have hsum : Summable a := (summable_mittagLeffler hα (L * T' ^ α)).mul_left ρ
  have hdiff' : ∀ n, ∀ t ∈ Icc 0 T', ‖v (n + 1) t - v n t‖ ≤ a n := by
    intro n t ht
    refine (hdiff n t ht).trans (mul_le_mul_of_nonneg_left ?_ hρ)
    have hΓ : 0 < Gamma (1 + n * α) := Gamma_pos_of_pos (by positivity)
    apply div_le_div_of_nonneg_right _ hΓ.le
    exact pow_le_pow_left₀ (mul_nonneg hL (rpow_nonneg ht.1 _))
      (mul_le_mul_of_nonneg_left (rpow_le_rpow ht.1 ht.2 hα.le) hL) n
  -- uniform convergence of the iterates
  set u : ℝ → E := fun t => u0 + ∑' n, (v (n + 1) t - v n t) with hu
  have hpart := tendstoUniformlyOn_tsum_nat hsum (s := Icc 0 T')
    (f := fun n t => v (n + 1) t - v n t) (fun n t ht => hdiff' n t ht)
  have htel : ∀ N t, ∑ n ∈ Finset.range N, (v (n + 1) t - v n t) = v N t - u0 := by
    intro N t
    rw [Finset.sum_range_sub (fun n => v n t) N]
    rfl
  have hunif : TendstoUniformlyOn v u atTop (Icc 0 T') := by
    rw [Metric.tendstoUniformlyOn_iff] at hpart ⊢
    intro ε hε
    filter_upwards [hpart ε hε] with N hN t ht
    have := hN t ht
    simp only [htel] at this
    rw [dist_eq_norm] at this ⊢
    have e : u t - v N t = ∑' n, (v (n + 1) t - v n t) - (v N t - u0) := by
      simp only [hu]
      abel
    rwa [e]
  have hucont : ContinuousOn u (Icc 0 T') :=
    hunif.continuousOn (Frequently.of_forall fun N => (hvB N).1)
  have huB : ∀ t ∈ Icc 0 T', u t ∈ B := fun t ht =>
    isClosed_closedBall.mem_of_tendsto (hunif.tendsto_at ht)
      (Eventually.of_forall fun N => (hvB N).2 t ht)
  refine ⟨u, hucont, huB, fun t ht => ?_⟩
  -- `v_{n+1}(t) = Φ(v_n)(t)` tends both to `u(t)` and to `Φ(u)(t)`
  have hlim1 : Tendsto (fun N => v (N + 1) t) atTop (𝓝 (u t)) :=
    (hunif.tendsto_at ht).comp (tendsto_add_atTop_nat 1)
  have hlim2 : Tendsto (fun N => v (N + 1) t) atTop (𝓝 (volterraMap α f u0 u t)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set c := L * kernelInt α T' + 1
    have hK0 : 0 ≤ kernelInt α T' := kernelInt_nonneg hα hT'
    have hc0 : 0 < c := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / c) (div_pos hε hc0)] with N hN
    rw [hvsucc, dist_eq_norm]
    have hb := norm_volterraMap_sub_volterraMap_le (u0 := u0) hα hfc hLip hL (hvB N).1 hucont
      (hvB N).2 huB (D := ε / c) (fun s hs => by
        rw [← dist_eq_norm, dist_comm]; exact (hN s hs).le) ht
    calc ‖volterraMap α f u0 (v N) t - volterraMap α f u0 u t‖
        ≤ L * (ε / c) * kernelInt α t := hb
      _ ≤ L * (ε / c) * kernelInt α T' :=
          mul_le_mul_of_nonneg_left (kernelInt_le_kernelInt hα ht.1 ht.2)
            (mul_nonneg hL (div_pos hε hc0).le)
      _ = ε * (L * kernelInt α T' / c) := by ring
      _ < ε * 1 := by
          apply mul_lt_mul_of_pos_left _ hε
          rw [div_lt_one hc0]
          linarith
      _ = ε := mul_one ε
  exact tendsto_nhds_unique hlim1 hlim2

/-! ### Uniqueness, the a priori bound and the Lipschitz constant on a compact set -/

/-- **Uniqueness.** Two solutions of (1.2) on `[0, T']` with values in a set `D` on which
`f(·, t)` is `L`-Lipschitz coincide. This is `volterra_defect_error` with zero defect. -/
theorem eq_of_isVolterraSolution_of_lipschitzOn [CompleteSpace E] (hα0 : 0 < α) (hα1 : α < 1)
    {f : E → ℝ → E} {u0 : E} {u w : ℝ → E} {D : Set E} {L T' : ℝ} (hL : 0 ≤ L)
    (hu : IsVolterraSolution α T' f u0 u) (hw : IsVolterraSolution α T' f u0 w)
    (hLip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T', ‖f x s - f y s‖ ≤ L * ‖x - y‖)
    (huD : ∀ t ∈ Icc 0 T', u t ∈ D) (hwD : ∀ t ∈ Icc 0 T', w t ∈ D) :
    ∀ t ∈ Icc 0 T', w t = u t := by
  have key := volterra_defect_error (Dm := 0) hα0 hα1 hL le_rfl (Ghat := fun s => f (w s) s)
    hu hw.1
    (fun t ht => (intervalIntegrable_kernel hα0 t 0 t).smul_continuousOn
      (hw.2.1.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)))
    hw.2.2 hLip huD hwD (fun s _ => by simp)
  intro t ht
  have := key t ht
  rw [mul_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- **The bound along a solution (Section 2.1).** Let `‖f‖ ≤ M` on `closure Q × [0, T]`. Every
solution of (1.2) on `[0, T']`, `T' ≤ T`, with values in `Q` satisfies
`‖u(t) - u₀‖ ≤ M K_{α+1}(t)`. -/
theorem norm_sub_le_of_solution (hα : 0 < α) {T T' : ℝ} (hT'T : T' ≤ T) {Q : Set E} {u0 : E}
    {f : E → ℝ → E} {M : ℝ} (hM : ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ‖f x t‖ ≤ M) {u : ℝ → E}
    (huQ : ∀ t ∈ Icc 0 T', u t ∈ Q)
    (hu : ∀ t ∈ Icc 0 T', u t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • f (u s) s) :
    ∀ t ∈ Icc 0 T', ‖u t - u0‖ ≤ M * kernelInt α t := by
  intro t ht
  rw [hu t ht, add_sub_cancel_left]
  refine norm_integral_kernel_smul_le_mul_kernelInt hα ht.1 fun s hs => ?_
  have hs' : s ∈ Icc 0 T' := ⟨hs.1.le, hs.2.trans ht.2⟩
  exact hM _ (subset_closure (huQ s hs')) s ⟨hs'.1, hs'.2.trans hT'T⟩

omit [NormedSpace ℝ E] in
/-- **Local Lipschitz bounds give a Lipschitz bound on a compact set.** Let each point of `Q`
have a neighbourhood on which `f(·, t)` is Lipschitz, uniformly in `t ∈ J`, and let `‖f‖ ≤ M`
on `K × J` for a compact `K ⊆ Q`. Then `f(·, t)` is Lipschitz on `K`, uniformly in `t ∈ J`.
Finitely many of the neighbourhoods cover `K`; nearby points lie in a common one by the
Lebesgue number lemma, and points at distance at least `δ` satisfy
`‖f(y, t) - f(z, t)‖ ≤ 2M ≤ (2M/δ) ‖y - z‖`. -/
theorem exists_lipschitz_of_isCompact {Q K : Set E} {J : Set ℝ} {f : E → ℝ → E} {M : ℝ}
    (hK : IsCompact K) (hKQ : K ⊆ Q) (hM : ∀ x ∈ K, ∀ t ∈ J, ‖f x t‖ ≤ M)
    (hlip : ∀ x ∈ Q, ∃ U ∈ 𝓝 x, ∃ L, ∀ y ∈ U, ∀ z ∈ U, ∀ t ∈ J,
      ‖f y t - f z t‖ ≤ L * ‖y - z‖) :
    ∃ L, 0 ≤ L ∧ ∀ y ∈ K, ∀ z ∈ K, ∀ t ∈ J, ‖f y t - f z t‖ ≤ L * ‖y - z‖ := by
  classical
  choose! U hU Lx hLx using hlip
  have hcover : K ⊆ ⋃ x : K, interior (U x) := fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hU x (hKQ hx))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => interior (U x))
    (fun _ => isOpen_interior) hcover
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun i : s => interior (U (i : K))) (fun _ => isOpen_interior) (by
      intro x hx
      have := hs hx
      simp only [mem_iUnion] at this ⊢
      obtain ⟨i, hi, hx⟩ := this
      exact ⟨⟨i, hi⟩, hx⟩)
  set L₀ := ∑ i ∈ s, |Lx (i : E)|
  have hL₀0 : 0 ≤ L₀ := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hMδ : 0 ≤ 2 * |M| / δ := by positivity
  refine ⟨L₀ + 2 * |M| / δ, by positivity, fun y hy z hz t ht => ?_⟩
  by_cases hyz : dist y z < δ
  · obtain ⟨⟨i, his⟩, hi⟩ := hball y hy
    have hyU : y ∈ U (i : E) := interior_subset (hi (mem_ball_self hδ))
    have hzU : z ∈ U (i : E) := interior_subset (hi (mem_ball.2 (by rwa [dist_comm])))
    have h1 := hLx (i : E) (hKQ i.2) y hyU z hzU t ht
    have h2 : Lx (i : E) ≤ L₀ :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun j : K => |Lx (j : E)|)
        (fun j _ => abs_nonneg _) his)
    calc ‖f y t - f z t‖ ≤ Lx (i : E) * ‖y - z‖ := h1
      _ ≤ (L₀ + 2 * |M| / δ) * ‖y - z‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · have hd : δ ≤ ‖y - z‖ := by rw [← dist_eq_norm]; exact not_lt.mp hyz
    calc ‖f y t - f z t‖ ≤ ‖f y t‖ + ‖f z t‖ := norm_sub_le _ _
      _ ≤ 2 * |M| := by linarith [hM y hy t ht, hM z hz t ht, le_abs_self M]
      _ = 2 * |M| / δ * δ := by field_simp
      _ ≤ 2 * |M| / δ * ‖y - z‖ := mul_le_mul_of_nonneg_left hd hMδ
      _ ≤ (L₀ + 2 * |M| / δ) * ‖y - z‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

omit [NormedSpace ℝ E] in
/-- If `r < dist(u₀, Qᶜ)`, the closed ball of radius `r` about `u₀` lies in `Q`. -/
lemma closedBall_subset_of_lt_infDist {Q : Set E} {u0 : E} {r : ℝ} (h : r < infDist u0 Qᶜ) :
    closedBall u0 r ⊆ Q := by
  intro x hx
  by_contra hxQ
  have h1 := infDist_le_dist_of_mem (x := u0) (show x ∈ Qᶜ from hxQ)
  rw [mem_closedBall, dist_comm] at hx
  linarith

/-! ### Local existence and existence on `[0, T']` -/

/-- **Local existence (Section 2.1).** Let `Q` be open with `u₀ ∈ Q`, let `f` be continuous and
bounded by `M` on `closure Q × [0, T]`, and let each point of `Q` have a neighbourhood on which
(Lip) holds, uniformly in `t ∈ [0, T]`, with its own constant. Then there are a closed ball `B`
of radius `ρ > 0` about `u₀`, contained in `Q` and in such a neighbourhood, with Lipschitz
constant `L`, and a time `0 < T₁ ≤ T` such that the right-hand side `Φ` of (1.2) maps continuous
paths in `B` into continuous paths in `B` on `[0, T₁]` and is a contraction with constant
`L K_{α+1}(T₁) < 1` in the supremum norm. Its fixed point is the unique continuous solution of
(1.2) on `[0, T₁]` with values in `B`. -/
theorem local_existence [CompleteSpace E] (hα0 : 0 < α) (hα1 : α < 1) {T : ℝ} (hT : 0 < T)
    {Q : Set E} (hQ : IsOpen Q) {u0 : E} (hu0 : u0 ∈ Q) {f : E → ℝ → E} {M : ℝ}
    (hfc : ContinuousOn (Function.uncurry f) (closure Q ×ˢ Icc 0 T))
    (hM : ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ‖f x t‖ ≤ M)
    (hlip : ∀ x ∈ Q, ∃ U ∈ 𝓝 x, ∃ L, ∀ y ∈ U, ∀ z ∈ U, ∀ t ∈ Icc 0 T,
      ‖f y t - f z t‖ ≤ L * ‖y - z‖) :
    ∃ ρ > 0, ∃ L ≥ 0, ∃ T₁ > 0, T₁ ≤ T ∧ closedBall u0 ρ ⊆ Q ∧
      (∀ y ∈ closedBall u0 ρ, ∀ z ∈ closedBall u0 ρ, ∀ t ∈ Icc 0 T,
        ‖f y t - f z t‖ ≤ L * ‖y - z‖) ∧
      L * kernelInt α T₁ < 1 ∧
      (∀ v : ℝ → E, ContinuousOn v (Icc 0 T₁) → (∀ t ∈ Icc 0 T₁, v t ∈ closedBall u0 ρ) →
        ContinuousOn (volterraMap α f u0 v) (Icc 0 T₁) ∧
          ∀ t ∈ Icc 0 T₁, volterraMap α f u0 v t ∈ closedBall u0 ρ) ∧
      (∀ v w : ℝ → E, ContinuousOn v (Icc 0 T₁) → ContinuousOn w (Icc 0 T₁) →
        (∀ t ∈ Icc 0 T₁, v t ∈ closedBall u0 ρ) → (∀ t ∈ Icc 0 T₁, w t ∈ closedBall u0 ρ) →
        ∀ D : ℝ, (∀ s ∈ Icc 0 T₁, ‖v s - w s‖ ≤ D) →
          ∀ t ∈ Icc 0 T₁,
            ‖volterraMap α f u0 v t - volterraMap α f u0 w t‖ ≤ L * kernelInt α T₁ * D) ∧
      ∃ u : ℝ → E, IsVolterraSolution α T₁ f u0 u ∧ (∀ t ∈ Icc 0 T₁, u t ∈ closedBall u0 ρ) ∧
        ∀ w : ℝ → E, ContinuousOn w (Icc 0 T₁) → (∀ t ∈ Icc 0 T₁, w t ∈ closedBall u0 ρ) →
          (∀ t ∈ Icc 0 T₁, w t = volterraMap α f u0 w t) → ∀ t ∈ Icc 0 T₁, w t = u t := by
  -- the ball
  obtain ⟨U, hU, L', hL'⟩ := hlip u0 hu0
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (hQ.mem_nhds hu0))
  set ρ := ε / 2
  have hρ0 : 0 < ρ := half_pos hε
  have hBsub : closedBall u0 ρ ⊆ U ∩ Q := (closedBall_subset_ball (half_lt_self hε)).trans hεsub
  have hBQ : closedBall u0 ρ ⊆ Q := hBsub.trans inter_subset_right
  have hBQ' : closedBall u0 ρ ⊆ closure Q := hBQ.trans subset_closure
  set L := max L' 0
  have hL0 : 0 ≤ L := le_max_right _ _
  have hLipB : ∀ y ∈ closedBall u0 ρ, ∀ z ∈ closedBall u0 ρ, ∀ t ∈ Icc 0 T,
      ‖f y t - f z t‖ ≤ L * ‖y - z‖ := fun y hy z hz t ht =>
    (hL' y (hBsub hy).1 z (hBsub hz).1 t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM u0 (subset_closure hu0) 0 ⟨le_rfl, hT.le⟩)
  -- the time `T₁`: `K_{α+1}(T₁) < min (ρ/(M+1)) (1/(L+1))`
  set c := min (ρ / (M + 1)) (1 / (L + 1))
  have hc0 : 0 < c := lt_min (div_pos hρ0 (by linarith)) (div_pos one_pos (by linarith))
  have hK : Tendsto (fun t => kernelInt α t) (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuous_rpow_const hα0.le).div_const (Gamma (α + 1))).tendsto 0
    rw [zero_rpow hα0.ne', zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨T₁, hKT₁, hT₁⟩ := ((hK.eventually (gt_mem_nhds hc0)).and (Ioo_mem_nhdsGT hT)).exists
  have hT₁T : T₁ ≤ T := hT₁.2.le
  have hK0 : 0 ≤ kernelInt α T₁ := kernelInt_nonneg hα0 hT₁.1.le
  have hMK : M * kernelInt α T₁ ≤ ρ := by
    have h1 : kernelInt α T₁ < ρ / (M + 1) := hKT₁.trans_le (min_le_left _ _)
    rw [lt_div_iff₀ (by linarith)] at h1
    nlinarith
  have hLK : L * kernelInt α T₁ < 1 := by
    have h1 : kernelInt α T₁ < 1 / (L + 1) := hKT₁.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at h1
    nlinarith
  -- the hypotheses on `B × [0, T₁]`
  have hsub : Icc 0 T₁ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT₁T
  have hfcB : ContinuousOn (Function.uncurry f) (closedBall u0 ρ ×ˢ Icc 0 T₁) :=
    hfc.mono (prod_mono hBQ' hsub)
  have hMB : ∀ x ∈ closedBall u0 ρ, ∀ t ∈ Icc 0 T₁, ‖f x t‖ ≤ M := fun x hx t ht =>
    hM x (hBQ' hx) t (hsub ht)
  have hLipB' : ∀ y ∈ closedBall u0 ρ, ∀ z ∈ closedBall u0 ρ, ∀ t ∈ Icc 0 T₁,
      ‖f y t - f z t‖ ≤ L * ‖y - z‖ := fun y hy z hz t ht => hLipB y hy z hz t (hsub ht)
  refine ⟨ρ, hρ0, L, hL0, T₁, hT₁.1, hT₁T, hBQ, hLipB, hLK, ?_, ?_, ?_⟩
  · -- `Φ` maps continuous paths in `B` into continuous paths in `B`
    intro v hv hvB
    refine ⟨continuousOn_volterraMap hα0 hfcB hv hvB, fun t ht => ?_⟩
    exact mem_closedBall_iff_norm.mpr ((norm_volterraMap_sub_le hα0 hMB hvB ht).trans
      ((mul_le_mul_of_nonneg_left (kernelInt_le_kernelInt hα0 ht.1 ht.2) hM0).trans hMK))
  · -- the contraction estimate
    intro v w hv hw hvB hwB D hD t ht
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨le_rfl, hT₁.1.le⟩)
    calc ‖volterraMap α f u0 v t - volterraMap α f u0 w t‖ ≤ L * D * kernelInt α t :=
          norm_volterraMap_sub_volterraMap_le hα0 hfcB hLipB' hL0 hv hw hvB hwB hD ht
      _ ≤ L * D * kernelInt α T₁ :=
          mul_le_mul_of_nonneg_left (kernelInt_le_kernelInt hα0 ht.1 ht.2) (mul_nonneg hL0 hD0)
      _ = L * kernelInt α T₁ * D := by ring
  · -- the fixed point, and its uniqueness among continuous paths in `B`
    obtain ⟨u, hu, huB, hfix⟩ :=
      exists_solution_closedBall hα0 hT₁.1.le hρ0.le hL0 hfcB hMB hLipB' hMK
    have huV : IsVolterraSolution α T₁ f u0 u :=
      ⟨hu, continuousOn_comp_path hfcB hu huB, hfix⟩
    refine ⟨u, huV, huB, fun w hw hwB hwfix => ?_⟩
    have hwV : IsVolterraSolution α T₁ f u0 w :=
      ⟨hw, continuousOn_comp_path hfcB hw hwB, hwfix⟩
    exact eq_of_isVolterraSolution_of_lipschitzOn hα0 hα1 hL0 huV hwV hLipB' huB hwB

/-- **Existence and uniqueness on `[0, T']`, ball form.** Let `f` be continuous and bounded by
`M` on `closure Q × [0, T]`, let (Lip) hold near each point of `Q`, uniformly in `t ∈ [0, T]`,
and let `u₀ ∈ Q`. If the closed ball of radius `M K_{α+1}(T')` about `u₀` lies in `Q`, with
`0 ≤ T' ≤ T`, then (1.2) has exactly one continuous solution on `[0, T']` with values in `Q`,
and it satisfies `IsVolterraSolution`.

The ball `B` is compact, so `f(·, t)` is Lipschitz on `B` (`exists_lipschitz_of_isCompact`);
`exists_solution_closedBall` gives a solution in `B`; by `norm_sub_le_of_solution` every solution
with values in `Q` lies in `B`, and `eq_of_isVolterraSolution_of_lipschitzOn` gives
uniqueness. Unlike the manuscript, the proof needs no maximal continuation. -/
theorem existsUnique_solution_of_closedBall_subset [FiniteDimensional ℝ E] (hα0 : 0 < α)
    (hα1 : α < 1) {T T' : ℝ} (hT' : 0 ≤ T') (hT'T : T' ≤ T) {Q : Set E} {u0 : E} (hu0 : u0 ∈ Q)
    {f : E → ℝ → E} {M : ℝ}
    (hfc : ContinuousOn (Function.uncurry f) (closure Q ×ˢ Icc 0 T))
    (hM : ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ‖f x t‖ ≤ M)
    (hlip : ∀ x ∈ Q, ∃ U ∈ 𝓝 x, ∃ L, ∀ y ∈ U, ∀ z ∈ U, ∀ t ∈ Icc 0 T,
      ‖f y t - f z t‖ ≤ L * ‖y - z‖)
    (hball : closedBall u0 (M * kernelInt α T') ⊆ Q) :
    ∃ u : ℝ → E, IsVolterraSolution α T' f u0 u ∧ (∀ t ∈ Icc 0 T', u t ∈ Q) ∧
      ∀ w : ℝ → E, ContinuousOn w (Icc 0 T') → (∀ t ∈ Icc 0 T', w t ∈ Q) →
        (∀ t ∈ Icc 0 T', w t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • f (w s) s) →
        ∀ t ∈ Icc 0 T', w t = u t := by
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM u0 (subset_closure hu0) 0 ⟨le_rfl, hT'.trans hT'T⟩)
  set ρ := M * kernelInt α T'
  have hρ0 : 0 ≤ ρ := mul_nonneg hM0 (kernelInt_nonneg hα0 hT')
  have hsub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT'T
  have hBQ : closedBall u0 ρ ⊆ closure Q := hball.trans subset_closure
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_of_isCompact (isCompact_closedBall u0 ρ) hball
    (fun x hx t ht => hM x (hBQ hx) t ht) hlip
  have hLB : ∀ x ∈ closedBall u0 ρ, ∀ y ∈ closedBall u0 ρ, ∀ t ∈ Icc 0 T',
      ‖f x t - f y t‖ ≤ L * ‖x - y‖ := fun x hx y hy t ht => hL x hx y hy t (hsub ht)
  have hfcB : ContinuousOn (Function.uncurry f) (closedBall u0 ρ ×ˢ Icc 0 T') :=
    hfc.mono (prod_mono hBQ hsub)
  obtain ⟨u, hucont, huB, hfix⟩ := exists_solution_closedBall hα0 hT' hρ0 hL0 hfcB
    (fun x hx t ht => hM x (hBQ hx) t (hsub ht)) hLB le_rfl
  have huV : IsVolterraSolution α T' f u0 u :=
    ⟨hucont, continuousOn_comp_path hfcB hucont huB, hfix⟩
  refine ⟨u, huV, fun t ht => hball (huB t ht), fun w hwc hwQ hw => ?_⟩
  -- by the a priori bound, a solution with values in `Q` stays in the ball
  have hwB : ∀ t ∈ Icc 0 T', w t ∈ closedBall u0 ρ := fun t ht =>
    mem_closedBall_iff_norm.mpr ((norm_sub_le_of_solution hα0 hT'T hM hwQ hw t ht).trans
      (mul_le_mul_of_nonneg_left (kernelInt_le_kernelInt hα0 ht.1 ht.2) hM0))
  have hwV : IsVolterraSolution α T' f u0 w :=
    ⟨hwc, continuousOn_comp_path (hfc.mono (prod_mono subset_closure hsub)) hwc hwQ, hw⟩
  exact eq_of_isVolterraSolution_of_lipschitzOn hα0 hα1 hL0 huV hwV hLB huB hwB

/-- **Existence and uniqueness on `[0, T']`.** The "in particular" of Section 2.1: under the
assumptions of `local_existence`, if `M K_{α+1}(T') < dist(u₀, Qᶜ)` with `0 ≤ T' ≤ T`, then (1.2)
has exactly one continuous solution on `[0, T']` with values in `Q`, and it satisfies
`IsVolterraSolution`. Mathlib's `infDist u₀ ∅` is `0`, so this form says nothing for `Q = E`;
`existsUnique_solution_of_closedBall_subset` covers that case. -/
theorem existsUnique_solution [FiniteDimensional ℝ E] (hα0 : 0 < α) (hα1 : α < 1) {T T' : ℝ}
    (hT' : 0 ≤ T') (hT'T : T' ≤ T) {Q : Set E} {u0 : E} (hu0 : u0 ∈ Q) {f : E → ℝ → E} {M : ℝ}
    (hfc : ContinuousOn (Function.uncurry f) (closure Q ×ˢ Icc 0 T))
    (hM : ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ‖f x t‖ ≤ M)
    (hlip : ∀ x ∈ Q, ∃ U ∈ 𝓝 x, ∃ L, ∀ y ∈ U, ∀ z ∈ U, ∀ t ∈ Icc 0 T,
      ‖f y t - f z t‖ ≤ L * ‖y - z‖)
    (hdist : M * kernelInt α T' < infDist u0 Qᶜ) :
    ∃ u : ℝ → E, IsVolterraSolution α T' f u0 u ∧ (∀ t ∈ Icc 0 T', u t ∈ Q) ∧
      ∀ w : ℝ → E, ContinuousOn w (Icc 0 T') → (∀ t ∈ Icc 0 T', w t ∈ Q) →
        (∀ t ∈ Icc 0 T', w t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • f (w s) s) →
        ∀ t ∈ Icc 0 T', w t = u t :=
  existsUnique_solution_of_closedBall_subset hα0 hα1 hT' hT'T hu0 hfc hM hlip
    (closedBall_subset_of_lt_infDist hdist)

/-! ### Remark 2.1: the explicit Adams rules stay in `Q` -/

section Remark21

variable {T : ℝ} (m : Mesh T) {S : Set E} {f : E → ℝ → E} {M : ℝ}

/-- Positivity of the AB1 weights and their row sum: if `‖f‖ ≤ M` on `S × [0, T]` and the
states `U_i`, `i < k`, lie in `S`, then `‖∑_{i<k} A_{k,i} f(U_i, t_i)‖ ≤ M K_{α+1}(t_k)`. -/
lemma norm_ab1Sum_le (hα : 0 < α) (hM : ∀ x ∈ S, ∀ t ∈ Icc 0 T, ‖f x t‖ ≤ M) {U : ℕ → E}
    {k : ℕ} (hk : k ≤ m.N) (hU : ∀ i < k, U i ∈ S) :
    ‖ab1Sum α m.t f U k‖ ≤ M * kernelInt α (m.t k) := by
  unfold ab1Sum
  calc ‖∑ i ∈ Finset.range k, ab1Weight α m.t k i • f (U i) (m.t i)‖
      ≤ ∑ i ∈ Finset.range k, ‖ab1Weight α m.t k i • f (U i) (m.t i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range k, ab1Weight α m.t k i * M := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hw := m.ab1Weight_nonneg hα hi' hk
        rw [norm_smul, Real.norm_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left
          (hM _ (hU i hi') _ ⟨m.t_nonneg (by omega), m.t_le_T (by omega)⟩) hw
    _ = M * kernelInt α (m.t k) := by rw [← Finset.sum_mul, m.sum_ab1Weight hα k, mul_comm]

/-- The corrector analogue: if `U_i ∈ S` for `i < k` and `V ∈ S`, then
`‖∑_{i<k} A^{AM2}_{k,i} f(U_i, t_i) + A^{AM2}_{k,k} f(V, t_k)‖ ≤ M K_{α+1}(t_k)`, by positivity
of the AM2 weights and their row sum. -/
lemma norm_am2Sum_add_le (hα : 0 < α) (hM : ∀ x ∈ S, ∀ t ∈ Icc 0 T, ‖f x t‖ ≤ M)
    {U : ℕ → E} {V : E} {k : ℕ} (hk : k ≤ m.N) (hU : ∀ i < k, U i ∈ S) (hV : V ∈ S) :
    ‖am2Sum α m.t f U k + am2Weight α m.t k k • f V (m.t k)‖ ≤ M * kernelInt α (m.t k) := by
  have hbound : ∀ i ≤ k, ∀ x ∈ S,
      ‖am2Weight α m.t k i • f x (m.t i)‖ ≤ am2Weight α m.t k i * M := by
    intro i hi x hx
    have hw := m.am2Weight_nonneg hα hi hk
    rw [norm_smul, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left
      (hM x hx _ ⟨m.t_nonneg (by omega), m.t_le_T (by omega)⟩) hw
  have hsum : ‖am2Sum α m.t f U k‖ ≤ ∑ i ∈ Finset.range k, am2Weight α m.t k i * M := by
    unfold am2Sum
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    exact hbound i hi'.le _ (hU i hi')
  calc ‖am2Sum α m.t f U k + am2Weight α m.t k k • f V (m.t k)‖
      ≤ ‖am2Sum α m.t f U k‖ + ‖am2Weight α m.t k k • f V (m.t k)‖ := norm_add_le _ _
    _ ≤ ∑ i ∈ Finset.range k, am2Weight α m.t k i * M + am2Weight α m.t k k * M :=
        add_le_add hsum (hbound k le_rfl V hV)
    _ = M * kernelInt α (m.t k) := by
        rw [← Finset.sum_range_succ (fun i => am2Weight α m.t k i * M) k, ← Finset.sum_mul,
          m.sum_am2Weight hα hk, mul_comm]

/-- `U_k = u₀ + ∑_{i<k} A_{k,i} f(U_i, t_i)` for every `k`, including `k = 0`. -/
lemma ab1Seq_eq_add (t : ℕ → ℝ) (f : E → ℝ → E) (u0 : E) (k : ℕ) :
    ab1Seq α t f u0 k = u0 + ab1Sum α t f (ab1Seq α t f u0) k := by
  cases k with
  | zero => simp [ab1Seq, ab1Sum]
  | succ j => exact ab1Seq_succ α t f u0 j

variable {Q : Set E} {u0 : E}

/-- **Remark 2.1, AB1.** `‖U_k - u₀‖ ≤ M K_{α+1}(t_k)` whenever the preceding states lie in `Q`,
where `M` bounds `‖f‖` on `closure Q × [0, T]`. -/
theorem norm_ab1Seq_sub_le_of_mem (hα : 0 < α) (hM : ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ‖f x t‖ ≤ M)
    {k : ℕ} (hk : k ≤ m.N) (hprev : ∀ i < k, ab1Seq α m.t f u0 i ∈ Q) :
    ‖ab1Seq α m.t f u0 k - u0‖ ≤ M * kernelInt α (m.t k) := by
  rw [ab1Seq_eq_add, add_sub_cancel_left]
  exact norm_ab1Sum_le m hα hM hk fun i hi => subset_closure (hprev i hi)

/-- **Remark 2.1, predictor stage.** The AB1 predictor `V_k` of the predictor–corrector satisfies
`‖V_k - u₀‖ ≤ M K_{α+1}(t_k)` whenever the preceding corrected states lie in `Q`. -/
theorem norm_pcPredictor_sub_le_of_mem (hα : 0 < α)
    (hM : ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ‖f x t‖ ≤ M) {k : ℕ} (hk : k ≤ m.N)
    (hprev : ∀ i < k, pcSeq α m.t f u0 i ∈ Q) :
    ‖pcPredictor α m.t f u0 (pcSeq α m.t f u0) k - u0‖ ≤ M * kernelInt α (m.t k) := by
  rw [pcPredictor, add_sub_cancel_left]
  exact norm_ab1Sum_le m hα hM hk fun i hi => subset_closure (hprev i hi)

/-- **Remark 2.1, corrector stage.** The predictor–corrector value satisfies
`‖U_k - u₀‖ ≤ M K_{α+1}(t_k)` whenever the preceding states and the predictor `V_k` lie in `Q`:
the corrector weights are nonnegative and their row sum is again `K_{α+1}(t_k)`. -/
theorem norm_pcSeq_sub_le_of_mem (hα : 0 < α) (hM : ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ‖f x t‖ ≤ M)
    {k : ℕ} (hk : k ≤ m.N) (hprev : ∀ i < k, pcSeq α m.t f u0 i ∈ Q)
    (hpred : pcPredictor α m.t f u0 (pcSeq α m.t f u0) k ∈ Q) :
    ‖pcSeq α m.t f u0 k - u0‖ ≤ M * kernelInt α (m.t k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [pcSeq, m.t_zero, kernelInt_zero hα]
  · rw [(pcSeq_isPCSolution α m f u0).2 k hk1 hk, add_assoc, add_sub_cancel_left]
    exact norm_am2Sum_add_le m hα hM hk (fun i hi => subset_closure (hprev i hi))
      (subset_closure hpred)

/-- **Remark 2.1, conclusion for AB1, ball form.** If the closed ball of radius `M K_{α+1}(T')`
about `u₀ ∈ Q` lies in `Q`, then every AB1 state at a node `t_k ≤ T'` lies in `Q`. -/
theorem ab1Seq_mem_of_closedBall_subset (hα : 0 < α) (hu0 : u0 ∈ Q)
    (hM : ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ‖f x t‖ ≤ M) {T' : ℝ}
    (hball : closedBall u0 (M * kernelInt α T') ⊆ Q) :
    ∀ k ≤ m.N, m.t k ≤ T' → ab1Seq α m.t f u0 k ∈ Q := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM u0 (subset_closure hu0) 0 ⟨le_rfl, m.T_nonneg⟩)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hkT
    apply hball
    rw [mem_closedBall_iff_norm]
    refine (norm_ab1Seq_sub_le_of_mem m hα hM hk fun i hi =>
      ih i hi (by omega) ((m.t_le_t hi.le hk).trans hkT)).trans ?_
    exact mul_le_mul_of_nonneg_left (kernelInt_le_kernelInt hα (m.t_nonneg hk) hkT) hM0

/-- **Remark 2.1, conclusion for the predictor–corrector, ball form.** If the closed ball of
radius `M K_{α+1}(T')` about `u₀ ∈ Q` lies in `Q`, then the predictor and the corrected value at
every node `t_k ≤ T'` lie in `Q`. -/
theorem pcSeq_mem_of_closedBall_subset (hα : 0 < α) (hu0 : u0 ∈ Q)
    (hM : ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ‖f x t‖ ≤ M) {T' : ℝ}
    (hball : closedBall u0 (M * kernelInt α T') ⊆ Q) :
    ∀ k ≤ m.N, m.t k ≤ T' →
      pcPredictor α m.t f u0 (pcSeq α m.t f u0) k ∈ Q ∧ pcSeq α m.t f u0 k ∈ Q := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM u0 (subset_closure hu0) 0 ⟨le_rfl, m.T_nonneg⟩)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hkT
    have hprev : ∀ i < k, pcSeq α m.t f u0 i ∈ Q := fun i hi =>
      (ih i hi (by omega) ((m.t_le_t hi.le hk).trans hkT)).2
    have hKle : M * kernelInt α (m.t k) ≤ M * kernelInt α T' :=
      mul_le_mul_of_nonneg_left (kernelInt_le_kernelInt hα (m.t_nonneg hk) hkT) hM0
    have hpred : pcPredictor α m.t f u0 (pcSeq α m.t f u0) k ∈ Q :=
      hball (mem_closedBall_iff_norm.mpr
        ((norm_pcPredictor_sub_le_of_mem m hα hM hk hprev).trans hKle))
    exact ⟨hpred, hball (mem_closedBall_iff_norm.mpr
      ((norm_pcSeq_sub_le_of_mem m hα hM hk hprev hpred).trans hKle))⟩

/-- **Remark 2.1, conclusion for AB1.** If `M K_{α+1}(T') < dist(u₀, Qᶜ)`, every AB1 state at a
node `t_k ≤ T'` lies in `Q`. -/
theorem ab1Seq_mem (hα : 0 < α) (hu0 : u0 ∈ Q)
    (hM : ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ‖f x t‖ ≤ M) {T' : ℝ}
    (hdist : M * kernelInt α T' < infDist u0 Qᶜ) :
    ∀ k ≤ m.N, m.t k ≤ T' → ab1Seq α m.t f u0 k ∈ Q :=
  ab1Seq_mem_of_closedBall_subset m hα hu0 hM (closedBall_subset_of_lt_infDist hdist)

/-- **Remark 2.1, conclusion for the predictor–corrector.** If `M K_{α+1}(T') < dist(u₀, Qᶜ)`,
the predictor and the corrected value at every node `t_k ≤ T'` lie in `Q`. -/
theorem pcSeq_mem (hα : 0 < α) (hu0 : u0 ∈ Q)
    (hM : ∀ x ∈ closure Q, ∀ t ∈ Icc 0 T, ‖f x t‖ ≤ M) {T' : ℝ}
    (hdist : M * kernelInt α T' < infDist u0 Qᶜ) :
    ∀ k ≤ m.N, m.t k ≤ T' →
      pcPredictor α m.t f u0 (pcSeq α m.t f u0) k ∈ Q ∧ pcSeq α m.t f u0 k ∈ Q :=
  pcSeq_mem_of_closedBall_subset m hα hu0 hM (closedBall_subset_of_lt_infDist hdist)

end Remark21

/-! ### Remarks 2.4 and 2.5: consequences of (Sol_1) -/

section Remark24

variable {T : ℝ} {u : ℝ → E}

/-- Under (Sol_1), `u` has the derivative `deriv u t` at each `t ∈ (0, T)`. -/
lemma hasDerivAt_of_solutionRegularity (hsol : SolutionRegularity 1 α T u)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt u (deriv u t) t :=
  ((hsol.1.differentiableOn (by norm_num) t ⟨ht.1, ht.2.le⟩).differentiableAt
    (Ioc_mem_nhds ht.1 ht.2)).hasDerivAt

/-- Under (Sol_1), `‖u'(t)‖ ≤ C t^{α-1}` on `(0, T)`. -/
lemma exists_norm_deriv_le_rpow (hsol : SolutionRegularity 1 α T u) :
    ∃ C, ∀ t ∈ Ioo 0 T, ‖deriv u t‖ ≤ C * t ^ (α - 1) := by
  obtain ⟨-, C, hC⟩ := hsol
  refine ⟨C, fun t ht => ?_⟩
  have := hC 1 le_rfl le_rfl t ⟨ht.1, ht.2.le⟩
  rwa [iteratedDerivWithin_one, derivWithin_of_mem_nhds (Ioc_mem_nhds ht.1 ht.2),
    Nat.cast_one] at this

/-- **Remark 2.4, integrability.** Under (Sol_1), `u'` is integrable on `[0, T]`: it is
dominated by `C t^{α-1}`, which is integrable at zero because `α > 0`. -/
theorem intervalIntegrable_deriv_of_solutionRegularity [CompleteSpace E] (hα : 0 < α)
    (hT : 0 ≤ T) (hsol : SolutionRegularity 1 α T u) :
    IntervalIntegrable (deriv u) volume 0 T := by
  obtain ⟨C, hC⟩ := exists_norm_deriv_le_rpow hsol
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
  have hg : IntegrableOn (fun t => C * t ^ (α - 1)) (Ioo 0 T) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul C
  exact Integrable.mono' hg (aestronglyMeasurable_deriv u _)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hC t ht)

/-- **Remark 2.4, fundamental theorem of calculus.** If `u` is continuous on `[0, T]` and
satisfies (Sol_1), then `u(t) - u(s) = ∫ₛᵗ u'` for `0 ≤ s ≤ t ≤ T`. A solution of (1.2) is
continuous on `[0, T]` (`IsVolterraSolution`); (Sol_1) alone does not control `u` at `0`. -/
theorem sub_eq_integral_deriv_of_solutionRegularity [CompleteSpace E] (hα : 0 < α)
    (hu : ContinuousOn u (Icc 0 T)) (hsol : SolutionRegularity 1 α T u) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    u t - u s = ∫ τ in s..t, deriv u τ := by
  have hT : 0 ≤ T := hs.trans (hst.trans htT)
  have hint := intervalIntegrable_deriv_of_solutionRegularity hα hT hsol
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    (hu.mono (Icc_subset_Icc hs htT))
    (fun x hx => hasDerivAt_of_solutionRegularity hsol ⟨hs.trans_lt hx.1, hx.2.trans_le htT⟩)
    (hint.mono_set ?_)).symm
  rw [uIcc_of_le hst, uIcc_of_le hT]
  exact Icc_subset_Icc hs htT

/-- **Remark 2.4, absolute continuity.** If `u` is continuous on `[0, T]` and satisfies (Sol_1),
then `u` is absolutely continuous on `[0, T]`. Its increments are dominated by those of the
absolutely continuous function `x ↦ ∫₀ˣ ‖u'‖`. -/
theorem absolutelyContinuousOnInterval_of_solutionRegularity [CompleteSpace E] (hα : 0 < α)
    (hT : 0 ≤ T) (hu : ContinuousOn u (Icc 0 T)) (hsol : SolutionRegularity 1 α T u) :
    AbsolutelyContinuousOnInterval u 0 T := by
  have hint := intervalIntegrable_deriv_of_solutionRegularity hα hT hsol
  set F : ℝ → ℝ := fun x => ∫ τ in (0 : ℝ)..x, ‖deriv u τ‖
  have hFac : AbsolutelyContinuousOnInterval F 0 T :=
    hint.norm.absolutelyContinuousOnInterval_intervalIntegral (by simp [hT])
  have hdom' : ∀ x y, 0 ≤ x → x ≤ y → y ≤ T → dist (u x) (u y) ≤ dist (F x) (F y) := by
    intro x y hx hxy hy
    have hsub : ∀ z, 0 ≤ z → z ≤ T → uIcc 0 z ⊆ uIcc 0 T := fun z hz0 hzT => by
      rw [uIcc_of_le hz0, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl hzT
    have hFxy : F y - F x = ∫ τ in x..y, ‖deriv u τ‖ :=
      intervalIntegral.integral_interval_sub_left
        (hint.norm.mono_set (hsub y (hx.trans hxy) hy))
        (hint.norm.mono_set (hsub x hx (hxy.trans hy)))
    rw [dist_eq_norm, norm_sub_rev,
      sub_eq_integral_deriv_of_solutionRegularity hα hu hsol hx hxy hy, Real.dist_eq, abs_sub_comm]
    calc ‖∫ τ in x..y, deriv u τ‖ ≤ ∫ τ in x..y, ‖deriv u τ‖ :=
          intervalIntegral.norm_integral_le_integral_norm hxy
      _ = F y - F x := hFxy.symm
      _ ≤ |F y - F x| := le_abs_self _
  have hdom : ∀ x ∈ uIcc 0 T, ∀ y ∈ uIcc 0 T, dist (u x) (u y) ≤ dist (F x) (F y) := by
    intro x hx y hy
    rw [uIcc_of_le hT] at hx hy
    rcases le_total x y with hxy | hyx
    · exact hdom' x y hx.1 hxy hy.2
    · rw [dist_comm, dist_comm (F x)]
      exact hdom' y x hy.1 hyx hx.2
  unfold AbsolutelyContinuousOnInterval at hFac ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg)
    ?_ hFac
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with I hI
  exact Finset.sum_le_sum fun i hi => hdom _ (hI.1 i hi).1 _ (hI.1 i hi).2

/-- **Remark 2.5.** Under (Sol_1), `t^β u'(t) → 0` as `t → 0⁺` for each `β > 1 - α`, since
`‖t^β u'(t)‖ ≤ C t^{α+β-1}` on `(0, T)`. -/
theorem tendsto_rpow_smul_deriv_of_solutionRegularity (hT : 0 < T)
    (hsol : SolutionRegularity 1 α T u) {β : ℝ} (hβ : 1 - α < β) :
    Tendsto (fun t => t ^ β • deriv u t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_norm_deriv_le_rpow hsol
  have hγ : 0 < α + β - 1 := by linarith
  apply squeeze_zero_norm' (a := fun t => C * t ^ (α + β - 1))
  · filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    rw [norm_smul, Real.norm_of_nonneg (rpow_nonneg ht.1.le _)]
    calc t ^ β * ‖deriv u t‖ ≤ t ^ β * (C * t ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left (hC t ht) (rpow_nonneg ht.1.le _)
      _ = C * t ^ (α + β - 1) := by
          rw [show α + β - 1 = β + (α - 1) by ring, rpow_add ht.1]; ring
  · have h := (continuousAt_rpow_const 0 (α + β - 1) (Or.inr hγ.le)).tendsto
    rw [zero_rpow hγ.ne'] at h
    simpa using (h.mono_left nhdsWithin_le_nhds).const_mul C

end Remark24

/-! ### Remark 2.4: second derivatives that are not integrable at zero -/

section PairExample

/-- The right-hand side `f((x, y), t) = (1, x)` of the system `ᶜDᵅx = 1`, `ᶜDᵅy = x`. -/
def pairRhs (p : ℝ × ℝ) (_t : ℝ) : ℝ × ℝ := (1, p.1)

/-- `u(t) = (t^α/Γ(1+α), t^{2α}/Γ(1+2α)) = (K_{α+1}(t), K_{2α+1}(t))`, the solution of the
system `ᶜDᵅx = 1`, `ᶜDᵅy = x` with zero data. -/
noncomputable def pairSolution (α t : ℝ) : ℝ × ℝ := (kernelInt α t, kernelInt (2 * α) t)

/-- The forcing (1.3) of the example is `g(t) = (1, t^α/Γ(1+α))`. -/
lemma pairRhs_pairSolution (t : ℝ) : pairRhs (pairSolution α t) t = (1, kernelInt α t) := rfl

/-- `u(t) = (K_{α+1}(t), K_{2α+1}(t))` solves (1.2) for `f((x, y), t) = (1, x)` and `u₀ = 0`, on
every interval `[0, T]`. The second component is the Beta integral
`∫₀ᵗ K_α(t - s) s^α/Γ(1+α) ds = t^{2α}/Γ(1+2α)`. -/
theorem pairSolution_isVolterraSolution (hα : 0 < α) (T : ℝ) :
    IsVolterraSolution α T pairRhs 0 (pairSolution α) := by
  have hc1 : Continuous fun t => kernelInt α t := (continuous_rpow_const hα.le).div_const _
  have hc2 : Continuous fun t => kernelInt (2 * α) t :=
    (continuous_rpow_const (by linarith)).div_const _
  have hg : Continuous fun s => pairRhs (pairSolution α s) s := continuous_const.prodMk hc1
  refine ⟨(hc1.prodMk hc2).continuousOn, hg.continuousOn, fun t ht => ?_⟩
  have hint : IntervalIntegrable (fun s => kernel α (t - s) • pairRhs (pairSolution α s) s)
      volume 0 t := (intervalIntegrable_kernel hα t 0 t).smul_continuousOn hg.continuousOn
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hint
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.smul_fst,
    Prod.smul_snd, pairRhs, pairSolution, smul_eq_mul, mul_one] at h1 h2
  rw [zero_add]
  show (kernelInt α t, kernelInt (2 * α) t) =
    ∫ s in (0 : ℝ)..t, kernel α (t - s) • ((1 : ℝ), kernelInt α s)
  ext
  · -- first component: `∫₀ᵗ K_α(t - s) ds = K_{α+1}(t)`
    rw [← h1, integral_kernel hα 0 t t, sub_zero, sub_self, kernelInt_zero hα, sub_zero]
  · -- second component: the Beta integral
    rw [← h2]
    rcases ht.1.eq_or_lt with h0 | hpos
    · subst h0
      simp [kernelInt_zero (by linarith : 0 < 2 * α)]
    · have hfun : (fun s => kernel α (t - s) * kernelInt α s) =
          fun s => (Gamma (α + 1))⁻¹ * (kernel α (t - s) * s ^ α) := by
        funext s
        simp only [kernelInt]
        ring
      rw [hfun, intervalIntegral.integral_const_mul,
        integral_kernel_mul_rpow hα (by linarith) hpos]
      have hΓ : Gamma (α + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
      simp only [kernelInt]
      rw [show α + α + 1 = 2 * α + 1 by ring, show α + α = 2 * α by ring]
      field_simp

/-- For `t > 0`, `d²/dt² K_{α+1}(t) = α(α-1)/Γ(α+1) t^{α-2}`. -/
lemma deriv_deriv_kernelInt_eq {t : ℝ} (ht : 0 < t) :
    deriv (deriv fun s => kernelInt α s) t = α * (α - 1) / Gamma (α + 1) * t ^ (α - 2) := by
  have h1 : deriv (fun s => kernelInt α s) =ᶠ[𝓝 t]
      fun s => α * s ^ (α - 1) / Gamma (α + 1) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact ((hasDerivAt_rpow_const (p := α) (Or.inl hs.ne')).div_const (Gamma (α + 1))).deriv
  rw [h1.deriv_eq]
  have h2 := ((hasDerivAt_rpow_const (p := α - 1) (Or.inl ht.ne')).const_mul α).div_const
    (Gamma (α + 1))
  rw [h2.deriv, show α - 1 - 1 = α - 2 by ring]
  ring

/-- **Remark 2.4, `u''`.** For `t > 0`, the first component of `u''` is
`α(α-1)/Γ(α+1) t^{α-2}`. -/
theorem pairSolution_fst_deriv_deriv {t : ℝ} (ht : 0 < t) :
    deriv (deriv fun s => (pairSolution α s).1) t =
      α * (α - 1) / Gamma (α + 1) * t ^ (α - 2) :=
  deriv_deriv_kernelInt_eq ht

/-- **Remark 2.4, `g''`.** For `t > 0`, the second component of `g''`, where
`g(t) = f(u(t), t) = (1, t^α/Γ(1+α))`, is `α(α-1)/Γ(α+1) t^{α-2}`. -/
theorem pairForcing_snd_deriv_deriv {t : ℝ} (ht : 0 < t) :
    deriv (deriv fun s => (pairRhs (pairSolution α s) s).2) t =
      α * (α - 1) / Gamma (α + 1) * t ^ (α - 2) :=
  deriv_deriv_kernelInt_eq ht

/-- For `0 < α < 1`, the coefficient `α(α-1)/Γ(α+1)` is not zero. -/
lemma pair_coeff_ne_zero (hα0 : 0 < α) (hα1 : α < 1) : α * (α - 1) / Gamma (α + 1) ≠ 0 :=
  div_ne_zero (mul_ne_zero hα0.ne' (by linarith)) (Gamma_pos_of_pos (by linarith)).ne'

/-- A nonzero multiple of `t^{α-2}` is not integrable on `(0, T)` when `α < 1`. -/
lemma not_integrableOn_mul_rpow (hα1 : α < 1) {T c : ℝ} (hT : 0 < T) (hc : c ≠ 0)
    {φ : ℝ → ℝ} (hφ : ∀ t ∈ Ioo 0 T, φ t = c * t ^ (α - 2)) : ¬ IntegrableOn φ (Ioo 0 T) := by
  intro h
  have h3 : IntegrableOn (fun t => c⁻¹ * φ t) (Ioo 0 T) := Integrable.const_mul h c⁻¹
  have h2 : IntegrableOn (fun t : ℝ => t ^ (α - 2)) (Ioo 0 T) := by
    refine h3.congr_fun (fun t ht => ?_) measurableSet_Ioo
    simp only
    rw [hφ t ht, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [integrableOn_Ioo_rpow_iff hT] at h2
  linarith

/-- **Remark 2.4.** For `0 < α < 1`, the first component of `u''` is not integrable on `(0, T)`. -/
theorem not_integrableOn_pairSolution_fst_deriv_deriv (hα0 : 0 < α) (hα1 : α < 1) {T : ℝ}
    (hT : 0 < T) : ¬ IntegrableOn (deriv (deriv fun s => (pairSolution α s).1)) (Ioo 0 T) :=
  not_integrableOn_mul_rpow hα1 hT (pair_coeff_ne_zero hα0 hα1) fun _ ht =>
    pairSolution_fst_deriv_deriv ht.1

/-- **Remark 2.4.** For `0 < α < 1`, the second component of `g''` is not integrable on
`(0, T)`. -/
theorem not_integrableOn_pairForcing_snd_deriv_deriv (hα0 : 0 < α) (hα1 : α < 1) {T : ℝ}
    (hT : 0 < T) :
    ¬ IntegrableOn (deriv (deriv fun s => (pairRhs (pairSolution α s) s).2)) (Ioo 0 T) :=
  not_integrableOn_mul_rpow hα1 hT (pair_coeff_ne_zero hα0 hα1) fun _ ht =>
    pairForcing_snd_deriv_deriv ht.1

end PairExample

end CaputoDiffEq.ExistenceAndRemarks
