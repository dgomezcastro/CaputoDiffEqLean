import CaputoDiffEq.DerivativesAM2PC

set_option autoImplicit false

/-!
# Localisation on refining prescribed meshes (Remark 4.4)

Theorem 4.3 of the manuscript assumes (Lip) with one constant on a set `D` that contains the
computed values. Remark 4.4 removes this assumption on refining prescribed meshes. Let `f` be
continuous on `Q × [0, T]` for an open set `Q`, and assume (Lip) locally in `Q`: each point of
`Q` has a neighbourhood on which `f(·, t)` is Lipschitz, with a constant independent of
`t ∈ [0, T]`. Let `u` solve the Volterra equation with its trajectory `K = u([0, T])` in `Q`;
`K` is compact because `u` is continuous. Multiplying `f` by a cut-off that equals one near
`K` and vanishes outside a closed neighbourhood of `K` in `Q` gives a right-hand side `F` that
satisfies (Lip) on the whole space. The exact solution also solves the equation with `F`, the
schemes for `F` converge by Theorem 4.3, and on fine meshes their values lie where the cut-off
is one, so they are also the values of the schemes for `f`.

## The cut-off

The manuscript takes a smooth cut-off. The argument only uses that the cut-off is Lipschitz,
takes values in `[0, 1]`, equals one near `K` and vanishes away from `K`. We use
`cutoff K δ x = max(0, min(1, 2 - dist(x, K)/δ))`, which equals one within distance `δ` of `K`,
vanishes at distance at least `2δ` from `K` and is `1/δ`-Lipschitz. It needs no smoothness
and works in any normed space; in finite dimension its support is compact
(`hasCompactSupport_cutoff`). The localised right-hand side is
`localisedRhs f K δ T x s = χ(x) f(x, s)` for `s ∈ [0, T]`. Outside `[0, T]` the time is clamped
to `[0, T]`, so that (Lip) holds for every `s`, as the stability theorems of the library
require; the schemes and the Volterra equation only use times in `[0, T]`.

## Results, in the order of the remark

* `exists_localisation`: for some `δ > 0` the support of the cut-off lies in `Q`, and `F`
  satisfies (Lip) on the whole space with one constant. By compactness of `K`,
  `exists_uniform_lipschitz` gives one Lipschitz constant on balls of a fixed radius about the
  points of `K`, and `exists_bound_near` bounds `f` on these balls; `localisedRhs_lipschitz`
  then bounds the Lipschitz constant of `F`.
* `isVolterraSolution_localisedRhs`: the exact solution is unchanged.
* `ab1Residual_eventually_le`, `am2Residual_eventually_le`: by the continuity of
  `g(t) = f(u(t), t)`, the AB1 and AM2 residuals tend to zero as the largest step tends to
  zero. For AM2 only the continuity of `g` is used, not the bound on `g''` of Lemma 3.4.
* `ab1_nodal_convergence_of_lipschitz`, `pc_nodal_convergence_of_lipschitz`,
  `am2_nodal_convergence_of_lipschitz`: if (Lip) holds on the whole space, Theorem 4.3 and
  Lemma 4.2 give uniform nodal convergence on refining prescribed meshes, for AM2 once the
  steps are at most `h_*^{AM2}/2`, which holds for all fine meshes.
* `norm_pcPredictor_sub_le`, `pcPredictor_exact_sub`: the computed predictor differs from the
  exact-data predictor by at most `L K_{α+1}(T) max_{i<n} |U_i - u(t_i)|`, and the exact-data
  predictor differs from `u(t_n)` by the AB1 residual at `t_n`. Hence the predictors converge
  (`pcPredictor_convergence_of_lipschitz`).
* `ab1_convergence`, `pc_convergence`: the conclusion of the remark for `f`. For all fine
  meshes the nodal and predictor values of the localised schemes lie where the cut-off is one,
  so they solve the original schemes (`isAB1Solution_of_agree`, `isPCSolution_of_agree`). Since
  explicit schemes have unique solutions (`eq_ab1Seq_of_isAB1Solution`,
  `eq_pcSeq_of_isPCSolution`), the AB1 and PC values for `f` converge uniformly at the nodes,
  and so do the PC predictors.
* `am2_convergence`: for implicit AM2, the localised step equation is solvable by the
  contraction of Remark 3.3 once `L A^{AM2}_{k,k} < 1` (`exists_am2Step_solution`, `am2Seq`,
  `am2Seq_isAM2Solution`), and its solution converges. For all fine meshes this solution
  solves the original AM2 scheme, and it is the only solution of the original scheme whose
  nodal values lie within a fixed distance `ρ > 0` of the exact ones
  (`eq_of_isAM2Solution`).
* `eventually_mem_of_tendsto`: nodal values that converge uniformly eventually lie in any open
  set that contains the trajectory, in particular in `Q`.

As in the rest of the library, convergence as `h → 0` is stated for a sequence of meshes whose
largest step tends to zero (`Refining`). The states lie in a real Banach space `E`, which
includes `ℝ^d` with any norm.

## Not formalized

The existence of the exact solution is assumed, as in the remark. A smooth cut-off is not
constructed, because the argument only needs a Lipschitz one.
-/

open Real Set Filter Topology Metric Finset

namespace CaputoDiffEq.Localisation

/-! ## The cut-off -/

section Cutoff

variable {E : Type*} [NormedAddCommGroup E]

/-- The Lipschitz cut-off `χ(x) = max(0, min(1, 2 - dist(x, K)/δ))`. It equals one within
distance `δ` of `K`, vanishes at distance at least `2δ` from `K`, takes values in `[0, 1]`
and is `1/δ`-Lipschitz. -/
noncomputable def cutoff (K : Set E) (δ : ℝ) (x : E) : ℝ :=
  max 0 (min 1 (2 - infDist x K / δ))

lemma cutoff_nonneg (K : Set E) (δ : ℝ) (x : E) : 0 ≤ cutoff K δ x := le_max_left _ _

lemma cutoff_le_one (K : Set E) (δ : ℝ) (x : E) : cutoff K δ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- The cut-off equals one within distance `δ` of `K`. -/
lemma cutoff_eq_one {K : Set E} {δ : ℝ} (hδ : 0 < δ) {x : E} (hx : infDist x K ≤ δ) :
    cutoff K δ x = 1 := by
  have h : 1 ≤ 2 - infDist x K / δ := by
    have : infDist x K / δ ≤ 1 := (div_le_one hδ).mpr hx
    linarith
  rw [cutoff, min_eq_left h, max_eq_right zero_le_one]

/-- The cut-off vanishes at distance at least `2δ` from `K`. -/
lemma cutoff_eq_zero {K : Set E} {δ : ℝ} (hδ : 0 < δ) {x : E} (hx : 2 * δ ≤ infDist x K) :
    cutoff K δ x = 0 := by
  have h : 2 - infDist x K / δ ≤ 0 := by
    have : 2 ≤ infDist x K / δ := (le_div_iff₀ hδ).mpr (by linarith)
    linarith
  exact max_eq_left ((min_le_right _ _).trans h)

/-- The cut-off is `1/δ`-Lipschitz. -/
lemma abs_cutoff_sub_le {K : Set E} {δ : ℝ} (hδ : 0 < δ) (x y : E) :
    |cutoff K δ x - cutoff K δ y| ≤ dist x y / δ := by
  have hclamp : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
    intro a b
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp
  have hinf : |infDist x K - infDist y K| ≤ dist x y := by
    rw [abs_sub_le_iff]
    constructor
    · linarith [infDist_le_infDist_add_dist (s := K) (x := x) (y := y)]
    · linarith [infDist_le_infDist_add_dist (s := K) (x := y) (y := x), dist_comm x y]
  refine (hclamp _ _).trans ?_
  rw [show 2 - infDist x K / δ - (2 - infDist y K / δ) = -((infDist x K - infDist y K) / δ) by
    ring, abs_neg, abs_div, abs_of_pos hδ]
  exact div_le_div_of_nonneg_right hinf hδ.le

/-- Where the cut-off does not vanish, the point lies within `2δ` of `K`. -/
lemma exists_dist_lt_of_cutoff_ne_zero {K : Set E} (hK : K.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    {x : E} (hx : cutoff K δ x ≠ 0) : ∃ y ∈ K, dist x y < 2 * δ := by
  have : infDist x K < 2 * δ := by
    by_contra h
    exact hx (cutoff_eq_zero hδ (not_lt.mp h))
  exact (infDist_lt_iff hK).mp this

/-- The support of the cut-off lies in the closed `2δ`-thickening of `K`. -/
lemma tsupport_cutoff_subset {K : Set E} (hK : K.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    tsupport (cutoff K δ) ⊆ cthickening (2 * δ) K := by
  refine closure_minimal (fun x hx => ?_) isClosed_cthickening
  apply thickening_subset_cthickening
  rw [mem_thickening_iff_infDist_lt hK]
  by_contra h
  exact hx (cutoff_eq_zero hδ (not_lt.mp h))

/-- In finite dimension (more generally, in a proper space), the cut-off of a compact set has
compact support. -/
lemma hasCompactSupport_cutoff [ProperSpace E] {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (cutoff K δ) :=
  (hK.cthickening (r := 2 * δ)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_cutoff_subset hKne hδ)

end Cutoff

/-! ## Uniform bounds near a compact set -/

section Uniform

variable {E : Type*} [NormedAddCommGroup E] {T : ℝ}

/-- **From local to uniform Lipschitz bounds.** If each point of the open set `Q` has a
neighbourhood on which `f(·, t)` is Lipschitz uniformly in `t ∈ [0, T]`, then for a compact
`K ⊆ Q` there are a radius `r > 0` and a single constant `L ≥ 0` such that, for each `y ∈ K`,
the ball of radius `r` about `y` lies in `Q` and `f(·, t)` is `L`-Lipschitz on it. -/
lemma exists_uniform_lipschitz {f : E → ℝ → E} {Q K : Set E} (hQ : IsOpen Q) (hK : IsCompact K)
    (hKQ : K ⊆ Q)
    (hloc : ∀ x ∈ Q, ∃ V ∈ 𝓝 x, ∃ L : ℝ, ∀ y ∈ V, ∀ z ∈ V, ∀ t ∈ Icc 0 T,
      ‖f y t - f z t‖ ≤ L * ‖y - z‖) :
    ∃ r > 0, ∃ L ≥ 0, ∀ y ∈ K, ball y r ⊆ Q ∧ ∀ x ∈ ball y r, ∀ z ∈ ball y r, ∀ t ∈ Icc 0 T,
      ‖f x t - f z t‖ ≤ L * ‖x - z‖ := by
  refine hK.induction_on (p := fun S => ∃ r > 0, ∃ L ≥ 0, ∀ y ∈ S, ball y r ⊆ Q ∧
      ∀ x ∈ ball y r, ∀ z ∈ ball y r, ∀ t ∈ Icc 0 T, ‖f x t - f z t‖ ≤ L * ‖x - z‖)
    ⟨1, one_pos, 0, le_rfl, fun y hy => absurd hy (notMem_empty y)⟩ ?_ ?_ ?_
  · intro s t hst ⟨r, hr, L, hL, h⟩
    exact ⟨r, hr, L, hL, fun y hy => h y (hst hy)⟩
  · intro s t ⟨r₁, hr₁, L₁, hL₁, h₁⟩ ⟨r₂, hr₂, L₂, hL₂, h₂⟩
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, max L₁ L₂, le_max_of_le_left hL₁, fun y hy => ?_⟩
    have key : ∀ (r L : ℝ), min r₁ r₂ ≤ r → L ≤ max L₁ L₂ → (ball y r ⊆ Q ∧
        ∀ x ∈ ball y r, ∀ z ∈ ball y r, ∀ t ∈ Icc 0 T, ‖f x t - f z t‖ ≤ L * ‖x - z‖) →
        ball y (min r₁ r₂) ⊆ Q ∧ ∀ x ∈ ball y (min r₁ r₂), ∀ z ∈ ball y (min r₁ r₂),
          ∀ t ∈ Icc 0 T, ‖f x t - f z t‖ ≤ max L₁ L₂ * ‖x - z‖ := by
      intro r L hr hL ⟨hball, hlip⟩
      have hsub : ball y (min r₁ r₂) ⊆ ball y r := ball_subset_ball hr
      exact ⟨hsub.trans hball, fun x hx z hz t ht => (hlip x (hsub hx) z (hsub hz) t ht).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg _))⟩
    rcases hy with hy | hy
    · exact key r₁ L₁ (min_le_left _ _) (le_max_left _ _) (h₁ y hy)
    · exact key r₂ L₂ (min_le_right _ _) (le_max_right _ _) (h₂ y hy)
  · intro x hx
    obtain ⟨V, hV, L, hL⟩ := hloc x (hKQ hx)
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV (hQ.mem_nhds (hKQ hx)))
    refine ⟨ball x (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)), r / 2,
      by positivity, max L 0, le_max_right _ _, fun y hy => ?_⟩
    have hsub : ball y (r / 2) ⊆ ball x r := by
      intro z hz
      rw [mem_ball] at hy hz ⊢
      calc dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add hz hy
        _ = r := by ring
    refine ⟨fun z hz => (hrV (hsub hz)).2, fun z hz w hw t ht => ?_⟩
    exact (hL z (hrV (hsub hz)).1 w (hrV (hsub hw)).1 t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- **A bound near a compact set.** If `f` is continuous on `Q × [0, T]` and `f(·, t)` is
`L`-Lipschitz on the balls of radius `r` about the points of a compact `K ⊆ Q`, then `f` is
bounded on these balls, for `t ∈ [0, T]`. -/
lemma exists_bound_near {f : E → ℝ → E} {Q K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Q)
    (hf : ContinuousOn (Function.uncurry f) (Q ×ˢ Icc 0 T)) {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hlip : ∀ y ∈ K, ∀ x ∈ ball y r, ∀ z ∈ ball y r, ∀ t ∈ Icc 0 T,
      ‖f x t - f z t‖ ≤ L * ‖x - z‖) :
    ∃ M ≥ 0, ∀ y ∈ K, ∀ x ∈ ball y r, ∀ t ∈ Icc 0 T, ‖f x t‖ ≤ M := by
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
    (hf.mono (prod_mono hKQ subset_rfl))
  refine ⟨max C 0 + L * r, by positivity, fun y hy x hx t ht => ?_⟩
  have h1 : ‖f y t‖ ≤ C := hC (y, t) ⟨hy, ht⟩
  have h2 := hlip y hy x hx y (mem_ball_self hr) t ht
  have h3 : ‖x - y‖ < r := by rw [← dist_eq_norm]; exact hx
  calc ‖f x t‖ ≤ ‖f y t‖ + ‖f x t - f y t‖ := norm_le_insert' _ _
    _ ≤ max C 0 + L * r :=
        add_le_add (h1.trans (le_max_left _ _)) (h2.trans (mul_le_mul_of_nonneg_left h3.le hL))

end Uniform

/-! ## The localised right-hand side -/

section Localised

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}

/-- The localised right-hand side `F(x, s) = χ(x) f(x, s)`, with the cut-off `χ = cutoff K δ`.
The time is clamped to `[0, T]`, so that `F(·, s)` is defined for every `s`; only `s ∈ [0, T]`
enters the schemes and the Volterra equation. -/
noncomputable def localisedRhs (f : E → ℝ → E) (K : Set E) (δ T : ℝ) (x : E) (s : ℝ) : E :=
  cutoff K δ x • f x (max 0 (min s T))

/-- Within distance `δ` of `K`, the localised right-hand side equals `f`. -/
lemma localisedRhs_eq {f : E → ℝ → E} {K : Set E} {δ : ℝ} (hδ : 0 < δ) {x : E}
    (hx : infDist x K ≤ δ) {s : ℝ} (hs : s ∈ Icc 0 T) : localisedRhs f K δ T x s = f x s := by
  rw [localisedRhs, cutoff_eq_one hδ hx, one_smul, min_eq_left hs.2, max_eq_right hs.1]

/-- At distance at least `2δ` from `K`, the localised right-hand side vanishes. -/
lemma localisedRhs_eq_zero {f : E → ℝ → E} {K : Set E} {δ : ℝ} (hδ : 0 < δ) {x : E}
    (hx : 2 * δ ≤ infDist x K) (s : ℝ) : localisedRhs f K δ T x s = 0 := by
  rw [localisedRhs, cutoff_eq_zero hδ hx, zero_smul]

/-- **The localised right-hand side satisfies (Lip) on the whole space.** Suppose that
`f(·, t)` is `L`-Lipschitz and bounded by `M` on the balls of radius `r` about the points of
`K`, for `t ∈ [0, T]`. If `0 < δ` and `4δ ≤ r`, then `F = χ f` is Lipschitz on `E` with the
constant `L + M/δ + 4M/r`, uniformly in time. -/
lemma localisedRhs_lipschitz {f : E → ℝ → E} {K : Set E} (hKne : K.Nonempty) {r L M δ : ℝ}
    (hT : 0 ≤ T) (hr : 0 < r) (hL : 0 ≤ L) (hM : 0 ≤ M) (hδ : 0 < δ) (hδr : 4 * δ ≤ r)
    (hlip : ∀ y ∈ K, ∀ x ∈ ball y r, ∀ z ∈ ball y r, ∀ t ∈ Icc 0 T,
      ‖f x t - f z t‖ ≤ L * ‖x - z‖)
    (hbd : ∀ y ∈ K, ∀ x ∈ ball y r, ∀ t ∈ Icc 0 T, ‖f x t‖ ≤ M) (x z : E) (s : ℝ) :
    ‖localisedRhs f K δ T x s - localisedRhs f K δ T z s‖ ≤
      (L + M / δ + 4 * M / r) * ‖x - z‖ := by
  set t := max 0 (min s T) with htdef
  have ht : t ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  -- The localised values are bounded by `M`.
  have hbound : ∀ w, ‖cutoff K δ w • f w t‖ ≤ M := by
    intro w
    by_cases hw : cutoff K δ w = 0
    · rw [hw, zero_smul, norm_zero]
      exact hM
    obtain ⟨y, hy, hwy⟩ := exists_dist_lt_of_cutoff_ne_zero hKne hδ hw
    rw [norm_smul, Real.norm_of_nonneg (cutoff_nonneg _ _ _)]
    have h1 := hbd y hy w (by rw [mem_ball]; linarith) t ht
    calc cutoff K δ w * ‖f w t‖ ≤ 1 * M :=
          mul_le_mul (cutoff_le_one _ _ _) h1 (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  -- The estimate for close points, one of which lies in the support of the cut-off.
  have hclose : ∀ x z, cutoff K δ x ≠ 0 → ‖x - z‖ < r / 2 →
      ‖cutoff K δ x • f x t - cutoff K δ z • f z t‖ ≤ (L + M / δ) * ‖x - z‖ := by
    intro x z hx hxz
    obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_cutoff_ne_zero hKne hδ hx
    have hxb : x ∈ ball y r := by rw [mem_ball]; linarith
    have hzb : z ∈ ball y r := by
      rw [mem_ball]
      calc dist z y ≤ dist z x + dist x y := dist_triangle _ _ _
        _ < r / 2 + 2 * δ := by
            rw [dist_comm z x, dist_eq_norm]
            exact add_lt_add hxz hxy
        _ ≤ r := by linarith
    have hsplit : cutoff K δ x • f x t - cutoff K δ z • f z t =
        cutoff K δ x • (f x t - f z t) + (cutoff K δ x - cutoff K δ z) • f z t := by
      rw [smul_sub, sub_smul]
      abel
    rw [hsplit]
    have e1 : ‖cutoff K δ x • (f x t - f z t)‖ ≤ L * ‖x - z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (cutoff_nonneg _ _ _)]
      calc cutoff K δ x * ‖f x t - f z t‖ ≤ 1 * (L * ‖x - z‖) :=
            mul_le_mul (cutoff_le_one _ _ _) (hlip y hy x hxb z hzb t ht) (norm_nonneg _)
              zero_le_one
        _ = L * ‖x - z‖ := one_mul _
    have e2 : ‖(cutoff K δ x - cutoff K δ z) • f z t‖ ≤ M / δ * ‖x - z‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |cutoff K δ x - cutoff K δ z| * ‖f z t‖ ≤ (dist x z / δ) * M :=
            mul_le_mul (abs_cutoff_sub_le hδ x z) (hbd y hy z hzb t ht) (norm_nonneg _)
              (by positivity)
        _ = M / δ * ‖x - z‖ := by rw [dist_eq_norm]; ring
    calc _ ≤ ‖cutoff K δ x • (f x t - f z t)‖ + ‖(cutoff K δ x - cutoff K δ z) • f z t‖ :=
          norm_add_le _ _
      _ ≤ L * ‖x - z‖ + M / δ * ‖x - z‖ := add_le_add e1 e2
      _ = (L + M / δ) * ‖x - z‖ := by ring
  have hxz0 := norm_nonneg (x - z)
  have hA : 0 ≤ 4 * M / r * ‖x - z‖ := by positivity
  have hB : 0 ≤ M / δ * ‖x - z‖ := by positivity
  have hLxz : 0 ≤ L * ‖x - z‖ := mul_nonneg hL hxz0
  simp only [localisedRhs, ← htdef]
  by_cases hfar : r / 2 ≤ ‖x - z‖
  · calc ‖cutoff K δ x • f x t - cutoff K δ z • f z t‖
        ≤ ‖cutoff K δ x • f x t‖ + ‖cutoff K δ z • f z t‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hbound x) (hbound z)
      _ ≤ 4 * M / r * ‖x - z‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hr]
          nlinarith
      _ ≤ (L + M / δ + 4 * M / r) * ‖x - z‖ := by nlinarith
  rw [not_le] at hfar
  by_cases hx : cutoff K δ x = 0
  · by_cases hz : cutoff K δ z = 0
    · rw [hx, hz, zero_smul, zero_smul, sub_zero, norm_zero]
      positivity
    · have h := hclose z x hz (by rwa [norm_sub_rev])
      rw [norm_sub_rev, norm_sub_rev z x] at h
      calc _ ≤ (L + M / δ) * ‖x - z‖ := h
        _ ≤ (L + M / δ + 4 * M / r) * ‖x - z‖ := by nlinarith
  · calc _ ≤ (L + M / δ) * ‖x - z‖ := hclose x z hx hfar
      _ ≤ (L + M / δ + 4 * M / r) * ‖x - z‖ := by nlinarith

end Localised

/-! ## The localised problem -/

section LocalisedProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

/-- **Remark 4.4, the localised right-hand side.** Let `Q` be open, let `f` be continuous on
`Q × [0, T]`, and assume (Lip) locally in `Q`: each point of `Q` has a neighbourhood on which
`f(·, t)` is Lipschitz, with a constant independent of `t ∈ [0, T]`. For a nonempty compact
`K ⊆ Q` there is `δ > 0` such that the support of the cut-off `cutoff K δ`, which equals one
within distance `δ` of `K` (`cutoff_eq_one`), lies in `Q`, and such that the localised
right-hand side `localisedRhs f K δ T` satisfies (Lip) on the whole space, with one constant
for all times. In finite dimension the support is compact (`hasCompactSupport_cutoff`). -/
theorem exists_localisation {f : E → ℝ → E} {Q K : Set E} (hQ : IsOpen Q) (hK : IsCompact K)
    (hKne : K.Nonempty) (hKQ : K ⊆ Q) (hT : 0 ≤ T)
    (hf : ContinuousOn (Function.uncurry f) (Q ×ˢ Icc 0 T))
    (hloc : ∀ x ∈ Q, ∃ V ∈ 𝓝 x, ∃ L : ℝ, ∀ y ∈ V, ∀ z ∈ V, ∀ t ∈ Icc 0 T,
      ‖f y t - f z t‖ ≤ L * ‖y - z‖) :
    ∃ δ > 0, tsupport (cutoff K δ) ⊆ Q ∧ ∃ L > 0, ∀ x y : E, ∀ s : ℝ,
      ‖localisedRhs f K δ T x s - localisedRhs f K δ T y s‖ ≤ L * ‖x - y‖ := by
  obtain ⟨r, hr, L, hL, h⟩ := exists_uniform_lipschitz hQ hK hKQ hloc
  have hlip := fun y hy => (h y hy).2
  obtain ⟨M, hM, hbd⟩ := exists_bound_near hK hKQ hf hr hL hlip
  refine ⟨r / 4, by positivity, ?_, L + M / (r / 4) + 4 * M / r + 1, by positivity,
    fun x y s => ?_⟩
  · refine (tsupport_cutoff_subset hKne (by positivity)).trans ?_
    rw [hK.cthickening_eq_biUnion_closedBall (by positivity)]
    refine iUnion₂_subset fun y hy => ?_
    exact (closedBall_subset_ball (by linarith)).trans (h y hy).1
  · refine (localisedRhs_lipschitz hKne hT hr hL hM (by positivity) (by linarith) hlip hbd
      x y s).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- **Remark 4.4, the exact solution is unchanged.** If `u` solves the Volterra equation with
right-hand side `f` and its trajectory lies in `K`, then it solves the Volterra equation with
the localised right-hand side, because the cut-off equals one on `K`. -/
theorem isVolterraSolution_localisedRhs {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {K : Set E}
    {δ : ℝ} (hδ : 0 < δ) (hu : IsVolterraSolution α T f u0 u)
    (huK : ∀ t ∈ Icc 0 T, u t ∈ K) :
    IsVolterraSolution α T (localisedRhs f K δ T) u0 u := by
  have hF : ∀ s ∈ Icc 0 T, localisedRhs f K δ T (u s) s = f (u s) s := fun s hs =>
    localisedRhs_eq hδ ((infDist_zero_of_mem (huK s hs)).le.trans hδ.le) hs
  refine ⟨hu.1, hu.2.1.congr hF, fun t ht => ?_⟩
  rw [hu.2.2 t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  simp only
  rw [hF s ⟨hs.1, hs.2.trans ht.2⟩]

/-- The localisation of Remark 4.4 for the trajectory of a solution: under the hypotheses of
the remark there are `δ > 0` and a right-hand side `F` that satisfies (Lip) on the whole space
with a constant `L > 0`, that has `u` as a solution of its Volterra equation, and that equals
`f` at the times of `[0, T]` and the states within distance `δ` of the trajectory. -/
theorem exists_localised_rhs {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : IsOpen Q)
    (hf : ContinuousOn (Function.uncurry f) (Q ×ˢ Icc 0 T))
    (hloc : ∀ x ∈ Q, ∃ V ∈ 𝓝 x, ∃ L : ℝ, ∀ y ∈ V, ∀ z ∈ V, ∀ t ∈ Icc 0 T,
      ‖f y t - f z t‖ ≤ L * ‖y - z‖)
    (hu : IsVolterraSolution α T f u0 u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) (hT : 0 ≤ T) :
    ∃ δ > 0, ∃ F : E → ℝ → E, ∃ L > 0, (∀ x y : E, ∀ s : ℝ, ‖F x s - F y s‖ ≤ L * ‖x - y‖) ∧
      IsVolterraSolution α T F u0 u ∧
      ∀ t ∈ Icc 0 T, ∀ x : E, ‖x - u t‖ ≤ δ → ∀ s ∈ Icc 0 T, F x s = f x s := by
  set K := u '' Icc 0 T with hKdef
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hu.1
  have hKne : K.Nonempty := ⟨u 0, 0, ⟨le_rfl, hT⟩, rfl⟩
  have hKQ : K ⊆ Q := by
    rintro _ ⟨t, ht, rfl⟩
    exact huQ t ht
  obtain ⟨δ, hδ, -, L, hL, hlip⟩ := exists_localisation hQ hK hKne hKQ hT hf hloc
  refine ⟨δ, hδ, localisedRhs f K δ T, L, hL, hlip,
    isVolterraSolution_localisedRhs hδ hu (fun t ht => ⟨t, ht, rfl⟩), fun t ht x hx s hs => ?_⟩
  apply localisedRhs_eq hδ _ hs
  calc infDist x K ≤ dist x (u t) := infDist_le_dist_of_mem ⟨t, ht, rfl⟩
    _ = ‖x - u t‖ := dist_eq_norm _ _
    _ ≤ δ := hx

end LocalisedProblem

/-! ## Agreement of the schemes -/

section Agreement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

/-- AB1 solutions are unique: they coincide with `ab1Seq` at the nodes. -/
lemma eq_ab1Seq_of_isAB1Solution {m : Mesh T} {f : E → ℝ → E} {u0 : E} {U : ℕ → E}
    (hU : IsAB1Solution α m f u0 U) : ∀ n ≤ m.N, U n = ab1Seq α m.t f u0 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [hU.1, ab1Seq]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hU.2 (k + 1) hn1 hn, ab1Seq_succ]
    congr 1
    simp only [ab1Sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ih i (mem_range.mp hi) (by have := mem_range.mp hi; omega)]

/-- Predictor–corrector solutions are unique: they coincide with `pcSeq` at the nodes. -/
lemma eq_pcSeq_of_isPCSolution {m : Mesh T} {f : E → ℝ → E} {u0 : E} {U : ℕ → E}
    (hU : IsPCSolution α m f u0 U) : ∀ n ≤ m.N, U n = pcSeq α m.t f u0 n := by
  have hV := pcSeq_isPCSolution α m f u0
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [hU.1, hV.1]
    have hsum : am2Sum α m.t f U n = am2Sum α m.t f (pcSeq α m.t f u0) n := by
      simp only [am2Sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (mem_range.mp hi) (by have := mem_range.mp hi; omega)]
    have hpred : pcPredictor α m.t f u0 U n = pcPredictor α m.t f u0 (pcSeq α m.t f u0) n := by
      simp only [pcPredictor, ab1Sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (mem_range.mp hi) (by have := mem_range.mp hi; omega)]
    rw [hU.2 n hn1 hn, hV.2 n hn1 hn, hsum, hpred]

/-- If `F` and `f` agree at the nodal values of an AB1 solution for `F`, these values also
solve AB1 for `f`. -/
lemma isAB1Solution_of_agree {m : Mesh T} {F f : E → ℝ → E} {u0 : E} {U : ℕ → E}
    (hU : IsAB1Solution α m F u0 U) (hagree : ∀ i < m.N, F (U i) (m.t i) = f (U i) (m.t i)) :
    IsAB1Solution α m f u0 U := by
  refine ⟨hU.1, fun k hk1 hkN => ?_⟩
  rw [hU.2 k hk1 hkN]
  congr 1
  simp only [ab1Sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hagree i (by have := mem_range.mp hi; omega)]

/-- If `F` and `f` agree at the nodal values and at the predictors of a predictor–corrector
solution for `F`, these values also solve the predictor–corrector scheme for `f`. -/
lemma isPCSolution_of_agree {m : Mesh T} {F f : E → ℝ → E} {u0 : E} {U : ℕ → E}
    (hU : IsPCSolution α m F u0 U) (hagree : ∀ i < m.N, F (U i) (m.t i) = f (U i) (m.t i))
    (hpagree : ∀ k, 1 ≤ k → k ≤ m.N →
      F (pcPredictor α m.t F u0 U k) (m.t k) = f (pcPredictor α m.t F u0 U k) (m.t k)) :
    IsPCSolution α m f u0 U := by
  have hpred : ∀ k ≤ m.N, pcPredictor α m.t F u0 U k = pcPredictor α m.t f u0 U k := by
    intro k hk
    simp only [pcPredictor, ab1Sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hagree i (by have := mem_range.mp hi; omega)]
  have hsum : ∀ k ≤ m.N, am2Sum α m.t F U k = am2Sum α m.t f U k := by
    intro k hk
    simp only [am2Sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hagree i (by have := mem_range.mp hi; omega)]
  refine ⟨hU.1, fun k hk1 hkN => ?_⟩
  rw [hU.2 k hk1 hkN, hpagree k hk1 hkN, hpred k hkN, hsum k hkN]

/-- If `F` and `f` agree at the nodal values of an AM2 solution for `F`, these values also
solve AM2 for `f`. -/
lemma isAM2Solution_of_agree {m : Mesh T} {F f : E → ℝ → E} {u0 : E} {U : ℕ → E}
    (hU : IsAM2Solution α m F u0 U) (hagree : ∀ i ≤ m.N, F (U i) (m.t i) = f (U i) (m.t i)) :
    IsAM2Solution α m f u0 U := by
  refine ⟨hU.1, fun k hk1 hkN => ?_⟩
  have hsum : am2Sum α m.t F U k = am2Sum α m.t f U k := by
    simp only [am2Sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hagree i (by have := mem_range.mp hi; omega)]
  conv_lhs => rw [hU.2 k hk1 hkN]
  rw [hsum, hagree k hkN]

/-- **Remark 4.4, the predictor estimate.** If `F(·, t)` is `L`-Lipschitz on a set `D` that
contains the nodal values `U_i` and the exact values `u(t_i)`, and `|U_i - u(t_i)| ≤ e` for
each `i < n`, then the computed predictor differs from the exact-data predictor by at most
`L K_{α+1}(T) e`. -/
lemma norm_pcPredictor_sub_le (hα : 0 < α) (m : Mesh T) {F : E → ℝ → E} {u0 : E} {D : Set E}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖F x s - F y s‖ ≤ L * ‖x - y‖)
    {U : ℕ → E} {u : ℝ → E} (hUD : ∀ n ≤ m.N, U n ∈ D) (huD : ∀ n ≤ m.N, u (m.t n) ∈ D)
    {n : ℕ} (hn : n ≤ m.N) {e : ℝ} (he0 : 0 ≤ e) (he : ∀ i < n, ‖U i - u (m.t i)‖ ≤ e) :
    ‖pcPredictor α m.t F u0 U n - pcPredictor α m.t F u0 (fun i => u (m.t i)) n‖ ≤
      L * kernelInt α T * e := by
  rw [pcPredictor, pcPredictor, add_sub_add_left_eq_sub]
  refine (norm_ab1Sum_sub_le hα m F hlip hUD huD hn).trans ?_
  calc L * ∑ i ∈ range n, ab1Weight α m.t n i * ‖U i - u (m.t i)‖
      ≤ L * ∑ i ∈ range n, ab1Weight α m.t n i * e := by
        apply mul_le_mul_of_nonneg_left _ hL
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (he i (mem_range.mp hi))
          (m.ab1Weight_nonneg hα (mem_range.mp hi) hn)
    _ = L * (kernelInt α (m.t n) * e) := by rw [← Finset.sum_mul, m.sum_ab1Weight hα n]
    _ ≤ L * (kernelInt α T * e) := by
        apply mul_le_mul_of_nonneg_left _ hL
        exact mul_le_mul_of_nonneg_right
          (kernelInt_le_kernelInt hα (m.t_nonneg hn) (m.t_le_T hn)) he0
    _ = L * kernelInt α T * e := by ring

/-- **Remark 4.4.** The exact-data predictor `V_n^P[u]` differs from `u(t_n)` by the AB1
residual at `t_n`. -/
lemma pcPredictor_exact_sub (t : ℕ → ℝ) (F : E → ℝ → E) (u0 : E) (u : ℝ → E) (n : ℕ) :
    pcPredictor α t F u0 (fun i => u (t i)) n - u (t n) =
      ab1Residual α t (fun s => F (u s) s) u0 u n := rfl

end Agreement

/-! ## Solvability of the implicit AM2 step -/

section AM2Step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

/-- A solution of the AM2 step equation `x = c + a F(x, t)`, chosen by `Classical.epsilon`.
It is a solution whenever one exists (`am2StepSol_eq`). -/
noncomputable def am2StepSol (F : E → ℝ → E) (a t : ℝ) (c : E) : E :=
  Classical.epsilon fun x : E => x = c + a • F x t

lemma am2StepSol_eq {F : E → ℝ → E} {a t : ℝ} {c : E} (h : ∃ x : E, x = c + a • F x t) :
    am2StepSol F a t c = c + a • F (am2StepSol F a t c) t :=
  Classical.epsilon_spec h

/-- **Remark 3.3** with `D = E`: if `F(·, t)` is `L`-Lipschitz on the whole (complete) space,
`0 ≤ a` and `aL < 1`, the step equation `x = c + a F(x, t)` has a solution, by the contraction
mapping theorem. -/
lemma exists_am2Step_solution [CompleteSpace E] {F : E → ℝ → E} {L a t : ℝ} (hL : 0 ≤ L)
    (ha : 0 ≤ a) (haL : a * L < 1) (hlip : ∀ x y : E, ‖F x t - F y t‖ ≤ L * ‖x - y‖) (c : E) :
    ∃ x : E, x = c + a • F x t := by
  set Φ : E → E := fun x => c + a • F x t with hΦ
  have hK : ((a * L).toNNReal : ℝ) = a * L := Real.coe_toNNReal _ (mul_nonneg ha hL)
  have hcontr : ContractingWith (a * L).toNNReal Φ := by
    refine ⟨Real.toNNReal_lt_one.mpr haL, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [hK, dist_eq_norm, dist_eq_norm, hΦ]
    simp only [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ha]
    calc a * ‖F x t - F y t‖ ≤ a * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hlip x y) ha
      _ = a * L * ‖x - y‖ := by ring
  exact ⟨ContractingWith.fixedPoint Φ hcontr, (ContractingWith.fixedPoint_isFixedPt hcontr).symm⟩

/-- The AM2 values computed step by step: `U_0 = u₀`, and `U_{k+1}` is the chosen solution of
`x = u₀ + ∑_{i ≤ k} A^{AM2}_{k+1,i} F(U_i, t_i) + A^{AM2}_{k+1,k+1} F(x, t_{k+1})`. -/
noncomputable def am2Seq (α : ℝ) (t : ℕ → ℝ) (F : E → ℝ → E) (u0 : E) : ℕ → E
  | 0 => u0
  | k + 1 => am2StepSol F (am2Weight α t (k + 1) (k + 1)) (t (k + 1))
      (u0 + ∑ i : Fin (k + 1), am2Weight α t (k + 1) i • F (am2Seq α t F u0 i) (t i))

lemma am2Seq_succ (α : ℝ) (t : ℕ → ℝ) (F : E → ℝ → E) (u0 : E) (k : ℕ) :
    am2Seq α t F u0 (k + 1) = am2StepSol F (am2Weight α t (k + 1) (k + 1)) (t (k + 1))
      (u0 + am2Sum α t F (am2Seq α t F u0) (k + 1)) := by
  rw [am2Seq, am2Sum, ← Fin.sum_univ_eq_sum_range
    (fun i => am2Weight α t (k + 1) i • F (am2Seq α t F u0 i) (t i))]

/-- **Remark 3.3** on a whole mesh: if `F(·, t)` is `L`-Lipschitz on the whole (complete) space
and `L A^{AM2}_{k,k} < 1` for each `1 ≤ k ≤ N`, then `am2Seq` solves the AM2 scheme. -/
theorem am2Seq_isAM2Solution [CompleteSpace E] (hα : 0 < α) (m : Mesh T) {F : E → ℝ → E}
    {u0 : E} {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y : E, ∀ s, ‖F x s - F y s‖ ≤ L * ‖x - y‖)
    (hstep : ∀ k, 1 ≤ k → k ≤ m.N → am2Weight α m.t k k * L < 1) :
    IsAM2Solution α m F u0 (am2Seq α m.t F u0) := by
  refine ⟨by rw [am2Seq], fun k hk1 hkN => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have ha := m.am2Weight_nonneg hα le_rfl hkN
  rw [am2Seq_succ]
  exact am2StepSol_eq
    (exists_am2Step_solution hL ha (hstep (j + 1) hk1 hkN) (fun x y => hlip x y _) _)

/-- Solutions of the AM2 scheme are unique when `F(·, t)` is `L`-Lipschitz on the whole space
and `L A^{AM2}_{k,k} < 1` for each `1 ≤ k ≤ N`. -/
theorem eq_of_isAM2Solution (hα : 0 < α) {m : Mesh T} {F : E → ℝ → E} {u0 : E} {L : ℝ}
    (hlip : ∀ x y : E, ∀ s, ‖F x s - F y s‖ ≤ L * ‖x - y‖)
    (hstep : ∀ k, 1 ≤ k → k ≤ m.N → am2Weight α m.t k k * L < 1) {V W : ℕ → E}
    (hV : IsAM2Solution α m F u0 V) (hW : IsAM2Solution α m F u0 W) :
    ∀ n ≤ m.N, V n = W n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [hV.1, hW.1]
    have hsum : am2Sum α m.t F V n = am2Sum α m.t F W n := by
      simp only [am2Sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (mem_range.mp hi) (by have := mem_range.mp hi; omega)]
    have ha := m.am2Weight_nonneg hα le_rfl hn
    have hdiff : V n - W n = am2Weight α m.t n n • (F (V n) (m.t n) - F (W n) (m.t n)) := by
      conv_lhs => rw [hV.2 n hn1 hn, hW.2 n hn1 hn]
      rw [hsum, smul_sub]
      abel
    have hle : ‖V n - W n‖ ≤ am2Weight α m.t n n * L * ‖V n - W n‖ :=
      calc ‖V n - W n‖ = ‖am2Weight α m.t n n • (F (V n) (m.t n) - F (W n) (m.t n))‖ := by
            rw [hdiff]
        _ = am2Weight α m.t n n * ‖F (V n) (m.t n) - F (W n) (m.t n)‖ := by
            rw [norm_smul, Real.norm_of_nonneg ha]
        _ ≤ am2Weight α m.t n n * (L * ‖V n - W n‖) :=
            mul_le_mul_of_nonneg_left (hlip _ _ _) ha
        _ = am2Weight α m.t n n * L * ‖V n - W n‖ := by ring
    have h1 := hstep n hn1 hn
    have h0 : ‖V n - W n‖ = 0 := by
      have := norm_nonneg (V n - W n)
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- If every step is at most `h_*/2`, where `h_* = (Γ(α + 2)/L)^{1/α}` is the critical step
(3.8), then `L A^{AM2}_{k,k} ≤ 2^{-α} < 1` for each `1 ≤ k ≤ N`. -/
lemma am2Weight_self_mul_lt_one (hα : 0 < α) (m : Mesh T) {L : ℝ} (hL : 0 < L)
    (hstep : ∀ i < m.N, m.h i ≤ 1 / 2 * (Gamma (α + 2) / L) ^ (1 / α)) :
    ∀ k, 1 ≤ k → k ≤ m.N → am2Weight α m.t k k * L < 1 := by
  intro k hk1 hk
  rw [m.am2Weight_self hα hk1 hk]
  have hh0 : 0 ≤ m.h (k - 1) := (m.h_pos (by omega)).le
  have hG : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  have hGL : 0 ≤ Gamma (α + 2) / L := div_nonneg hG.le hL.le
  have hr1 : (1 / 2 : ℝ) ^ α < 1 := rpow_lt_one (by norm_num) (by norm_num) hα
  have hpow : m.h (k - 1) ^ α ≤ (1 / 2) ^ α * (Gamma (α + 2) / L) := by
    calc m.h (k - 1) ^ α ≤ (1 / 2 * (Gamma (α + 2) / L) ^ (1 / α)) ^ α :=
          rpow_le_rpow hh0 (hstep (k - 1) (by omega)) hα.le
      _ = (1 / 2) ^ α * (Gamma (α + 2) / L) := by
          rw [mul_rpow (by norm_num) (rpow_nonneg hGL _), ← rpow_mul hGL,
            one_div_mul_cancel hα.ne', rpow_one]
  calc m.h (k - 1) ^ α / Gamma (α + 2) * L
      ≤ (1 / 2) ^ α * (Gamma (α + 2) / L) / Gamma (α + 2) * L := by gcongr
    _ = (1 / 2) ^ α := by field_simp
    _ < 1 := hr1

end AM2Step

/-! ## Convergence for a right-hand side that satisfies (Lip) on the whole space -/

section GlobalLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T α : ℝ}

/-- **Vanishing AB1 residuals.** If `g` is continuous on `[0, T]` and `u` solves
`u(t) = u₀ + ∫₀ᵗ K_α(t - s) g(s) ds`, the AB1 residuals tend to zero, uniformly in the node,
on a refining family of meshes (Lemma 3.1). -/
lemma ab1Residual_eventually_le (hα : 0 < α) {g u : ℝ → E} {u0 : E}
    (hg : ContinuousOn g (Icc 0 T))
    (hvol : ∀ t ∈ Icc 0 T, u t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • g s)
    {ms : ℕ → Mesh T} (hrefine : Refining ms) :
    ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ n ≤ (ms ℓ).N, ‖ab1Residual α (ms ℓ).t g u0 u n‖ ≤ η := by
  intro η hη
  have hT : 0 ≤ T := (ms 0).T_nonneg
  set K := kernelInt α T with hK
  have hK0 : 0 ≤ K := kernelInt_nonneg hα hT
  set ω := η / (K + 1) with hω
  have hω0 : 0 < ω := div_pos hη (by linarith)
  obtain ⟨θ, hθ, hosc⟩ := exists_pos_cell_osc_le hg hω0
  filter_upwards [hrefine θ hθ] with ℓ hstep n hn
  set m := ms ℓ
  have hcons := ab1_consistency hα m hg hn (hvol (m.t n) ⟨m.t_nonneg hn, m.t_le_T hn⟩)
    (M := fun _ => ω) (fun i hi s hs => by
      rw [norm_sub_rev]
      exact hosc m hstep i (by omega) s hs)
  calc ‖ab1Residual α m.t g u0 u n‖ ≤ ∑ i ∈ range n, ab1Weight α m.t n i * ω := hcons
    _ = kernelInt α (m.t n) * ω := by rw [← Finset.sum_mul, m.sum_ab1Weight hα n]
    _ ≤ K * ω := mul_le_mul_of_nonneg_right
        (kernelInt_le_kernelInt hα (m.t_nonneg hn) (m.t_le_T hn)) hω0.le
    _ ≤ (K + 1) * ω := mul_le_mul_of_nonneg_right (by linarith) hω0.le
    _ = η := by rw [hω]; field_simp

/-- **Vanishing AM2 residuals.** If `g` is continuous on `[0, T]` and `u` solves
`u(t) = u₀ + ∫₀ᵗ K_α(t - s) g(s) ds`, the AM2 residuals tend to zero, uniformly in the node,
on a refining family of meshes. Only the continuity of `g` is used: the linear interpolant of
`g` on a cell is within the oscillation of `g` on that cell. -/
lemma am2Residual_eventually_le (hα : 0 < α) {g u : ℝ → E} {u0 : E}
    (hg : ContinuousOn g (Icc 0 T))
    (hvol : ∀ t ∈ Icc 0 T, u t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • g s)
    {ms : ℕ → Mesh T} (hrefine : Refining ms) :
    ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ n ≤ (ms ℓ).N, ‖am2Residual α (ms ℓ).t g u0 u n‖ ≤ η := by
  intro η hη
  have hT : 0 ≤ T := (ms 0).T_nonneg
  set K := kernelInt α T with hK
  have hK0 : 0 ≤ K := kernelInt_nonneg hα hT
  set ω := η / (2 * (K + 1)) with hω
  have hω0 : 0 < ω := div_pos hη (by linarith)
  obtain ⟨θ, hθ, hosc⟩ := exists_pos_cell_osc_le hg hω0
  filter_upwards [hrefine θ hθ] with ℓ hstep n hn
  set m := ms ℓ
  have hcell : ∀ i < n, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      ‖g s - g (m.t i)‖ ≤ 2 * ω ∧ ‖g s - g (m.t (i + 1))‖ ≤ 2 * ω := by
    intro i hi s hs
    have hiN : i < m.N := by omega
    have h1 : ‖g s - g (m.t i)‖ ≤ ω := by
      rw [norm_sub_rev]
      exact hosc m hstep i hiN s hs
    have h2 : ‖g (m.t i) - g (m.t (i + 1))‖ ≤ ω :=
      hosc m hstep i hiN _ ⟨(m.lt_succ i hiN).le, le_rfl⟩
    refine ⟨by linarith, ?_⟩
    calc ‖g s - g (m.t (i + 1))‖ ≤ ‖g s - g (m.t i)‖ + ‖g (m.t i) - g (m.t (i + 1))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ω + ω := add_le_add h1 h2
      _ = 2 * ω := by ring
  have hres := m.norm_am2_residual_le hα hg hn (hvol (m.t n) ⟨m.t_nonneg hn, m.t_le_T hn⟩) hcell
  calc ‖am2Residual α m.t g u0 u n‖
      = ‖u0 + am2Quad α m.t (fun j => g (m.t j)) n - u (m.t n)‖ := rfl
    _ ≤ kernelInt α (m.t n) * (2 * ω) := hres
    _ ≤ K * (2 * ω) := mul_le_mul_of_nonneg_right
        (kernelInt_le_kernelInt hα (m.t_nonneg hn) (m.t_le_T hn)) (by positivity)
    _ ≤ (K + 1) * (2 * ω) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = η := by rw [hω]; field_simp

/-- **Uniform nodal convergence of AB1** for a right-hand side `F` that satisfies (Lip) on the
whole space: on a refining family of meshes, `max_n |U_n - u(t_n)| → 0`. This combines the
vanishing residuals with Theorem 4.3 and Lemma 4.2 (`ab1_error_le`). -/
theorem ab1_nodal_convergence_of_lipschitz (hα : 0 < α) {F : E → ℝ → E} {u0 : E} {u : ℝ → E}
    {L : ℝ} (hL : 0 < L) (hlip : ∀ x y : E, ∀ s, ‖F x s - F y s‖ ≤ L * ‖x - y‖)
    (hu : IsVolterraSolution α T F u0 u) {ms : ℕ → Mesh T} (hrefine : Refining ms) :
    ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ n ≤ (ms ℓ).N, ‖ab1Seq α (ms ℓ).t F u0 n - u ((ms ℓ).t n)‖ ≤ η := by
  intro η hη
  have hT : 0 ≤ T := (ms 0).T_nonneg
  set C := 4 * exp ((4 * L) ^ (1 / α) * T) * kernelInt α T with hC
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) (kernelInt_nonneg hα hT)
  set M := η / (C + 1) with hM
  have hM0 : 0 < M := div_pos hη (by linarith)
  obtain ⟨θ, hθ, hosc⟩ := exists_pos_cell_osc_le hu.2.1 hM0
  filter_upwards [hrefine θ hθ] with ℓ hstep n hn
  have key := ab1_error_le hα (ms ℓ) hu hL (D := univ) (fun x _ y _ s => hlip x y s)
    (ab1Seq_isAB1Solution α (ms ℓ) F u0) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) hM0.le
    (fun i hi s hs => by
      rw [norm_sub_rev]
      exact hosc (ms ℓ) hstep i hi s hs) n hn
  calc _ ≤ 4 * exp ((4 * L) ^ (1 / α) * T) * (kernelInt α T * M) := key
    _ = C * M := by rw [hC]; ring
    _ ≤ (C + 1) * M := mul_le_mul_of_nonneg_right (by linarith) hM0.le
    _ = η := by rw [hM]; field_simp

/-- **Uniform nodal convergence of the predictor–corrector** for a right-hand side `F` that
satisfies (Lip) on the whole space, on a refining family of meshes. The residual (3.11) is
bounded through the AM2 and AB1 residuals, and Theorem 4.3 (`pc_zeroStable`) with Lemma 4.2
gives the nodal bound. -/
theorem pc_nodal_convergence_of_lipschitz (hα : 0 < α) {F : E → ℝ → E} {u0 : E} {u : ℝ → E}
    {L : ℝ} (hL : 0 < L) (hlip : ∀ x y : E, ∀ s, ‖F x s - F y s‖ ≤ L * ‖x - y‖)
    (hu : IsVolterraSolution α T F u0 u) {ms : ℕ → Mesh T} (hrefine : Refining ms) :
    ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ n ≤ (ms ℓ).N, ‖pcSeq α (ms ℓ).t F u0 n - u ((ms ℓ).t n)‖ ≤ η := by
  intro η hη
  have hT : 0 ≤ T := (ms 0).T_nonneg
  obtain ⟨Cs, hCs⟩ := pc_zeroStable (T := T) (E := E) hα hL
  obtain ⟨_, hgc, hvol⟩ := hu
  set g : ℝ → E := fun s => F (u s) s with hg
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  set c := 1 + L / Gamma (α + 2) with hc
  have hc0 : 0 < c := by positivity
  set ε := η / ((|Cs| + 1) * c) with hε
  have hε0 : 0 < ε := by positivity
  filter_upwards [ab1Residual_eventually_le hα hgc hvol hrefine ε hε0,
    am2Residual_eventually_le hα hgc hvol hrefine ε hε0, hrefine 1 one_pos]
    with ℓ hab1 ham2 hstep
  set m := ms ℓ
  intro n hn
  have hstab := hCs m F u0 univ (fun x _ y _ s => hlip x y s)
  set U := pcSeq α m.t F u0 with hUdef
  have hUs0 : IsPCSolution α m F u0 U := pcSeq_isPCSolution α m F u0
  set W : ℕ → E := fun k => u (m.t k) with hW
  set Φ : ℕ → (ℕ → E) → E := fun k V => am2Sum α m.t F V k +
    am2Weight α m.t k k • F (pcPredictor α m.t F u0 V k) (m.t k) with hΦ
  set δ : ℕ → E := fun k => W k - (u0 + Φ k W) with hδ
  have hW0 : W 0 = u0 := by
    have := hvol 0 ⟨le_rfl, hT⟩
    simp only [intervalIntegral.integral_same, add_zero] at this
    simp only [hW, m.t_zero, this]
  have hUs : ∀ k, 1 ≤ k → k ≤ m.N → U k = u0 + Φ k U := by
    intro k hk1 hkN
    rw [hUs0.2 k hk1 hkN, add_assoc]
  have hWs : ∀ k, 1 ≤ k → k ≤ m.N → W k = u0 + Φ k W + δ k := fun k _ _ =>
    (add_sub_cancel _ _).symm
  have hδb : ∀ k, 1 ≤ k → k ≤ m.N → ‖δ k‖ ≤ c * ε := by
    intro k hk1 hkN
    have hδeq : δ k = -pcResidual α m.t F u0 u k := by
      simp only [hδ, hΦ, pcResidual, am2Sum, pcPredictor, ab1Sum, ab1Residual, hW]
      abel_nf
    have hpc := pc_consistency hα m F u0 u (D := univ) (L := L) (fun x _ y _ s => hlip x y s)
      hk1 hkN (mem_univ _) (mem_univ _)
    have hhk : m.h (k - 1) ^ α ≤ 1 :=
      rpow_le_one (m.h_pos (by omega)).le (hstep (k - 1) (by omega)) hα.le
    have hcoef : L * m.h (k - 1) ^ α / Gamma (α + 2) ≤ L / Gamma (α + 2) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right hL.le hhk) hΓ2.le
    rw [hδeq, norm_neg]
    calc ‖pcResidual α m.t F u0 u k‖ ≤ ‖am2Residual α m.t g u0 u k‖ +
          L * m.h (k - 1) ^ α / Gamma (α + 2) * ‖ab1Residual α m.t g u0 u k‖ := hpc
      _ ≤ ε + L / Gamma (α + 2) * ε :=
          add_le_add (ham2 k hkN) (mul_le_mul hcoef (hab1 k hkN) (norm_nonneg _)
            (by positivity))
      _ = c * ε := by rw [hc]; ring
  have hfinal := hstab U W δ (c * ε) (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
    (fun _ _ => ⟨mem_univ _, mem_univ _⟩) hUs0.1 hW0 hUs hWs hδb (by positivity) n hn
  calc ‖U n - u (m.t n)‖ ≤ Cs * (c * ε) := hfinal
    _ ≤ |Cs| * (c * ε) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ (|Cs| + 1) * (c * ε) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = η := by rw [hε]; field_simp

/-- **Convergence of the predictors** for a right-hand side `F` that satisfies (Lip) on the
whole space: the computed predictors converge to `u(t_n)`, uniformly in `n`, on a refining
family of meshes. By `norm_pcPredictor_sub_le` and `pcPredictor_exact_sub`, the distance is at
most `L K_{α+1}(T) max_i |U_i - u(t_i)|` plus the AB1 residual at `t_n`. -/
theorem pcPredictor_convergence_of_lipschitz (hα : 0 < α) {F : E → ℝ → E} {u0 : E}
    {u : ℝ → E} {L : ℝ} (hL : 0 < L) (hlip : ∀ x y : E, ∀ s, ‖F x s - F y s‖ ≤ L * ‖x - y‖)
    (hu : IsVolterraSolution α T F u0 u) {ms : ℕ → Mesh T} (hrefine : Refining ms) :
    ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ n ≤ (ms ℓ).N,
      ‖pcPredictor α (ms ℓ).t F u0 (pcSeq α (ms ℓ).t F u0) n - u ((ms ℓ).t n)‖ ≤ η := by
  intro η hη
  have hT : 0 ≤ T := (ms 0).T_nonneg
  set K := kernelInt α T with hK
  have hK0 : 0 ≤ K := kernelInt_nonneg hα hT
  set e := η / (2 * (L * K + 1)) with he
  have he0 : 0 < e := by positivity
  filter_upwards [pc_nodal_convergence_of_lipschitz hα hL hlip hu hrefine e he0,
    ab1Residual_eventually_le hα hu.2.1 hu.2.2 hrefine (η / 2) (by positivity)]
    with ℓ hnod hres n hn
  set m := ms ℓ
  have h1 := norm_pcPredictor_sub_le hα m (u0 := u0) (D := univ) hL.le
    (fun x _ y _ s => hlip x y s) (U := pcSeq α m.t F u0) (u := u) (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _) hn he0.le (fun i hi => hnod i (by omega))
  have h2 := pcPredictor_exact_sub m.t F u0 u n (α := α)
  have hLKe : L * K * e ≤ η / 2 := by
    rw [he, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_nonneg hL.le hK0]
  calc ‖pcPredictor α m.t F u0 (pcSeq α m.t F u0) n - u (m.t n)‖
      = ‖(pcPredictor α m.t F u0 (pcSeq α m.t F u0) n -
          pcPredictor α m.t F u0 (fun i => u (m.t i)) n) +
          (pcPredictor α m.t F u0 (fun i => u (m.t i)) n - u (m.t n))‖ := by
        congr 1
        abel
    _ ≤ ‖pcPredictor α m.t F u0 (pcSeq α m.t F u0) n -
          pcPredictor α m.t F u0 (fun i => u (m.t i)) n‖ +
          ‖pcPredictor α m.t F u0 (fun i => u (m.t i)) n - u (m.t n)‖ := norm_add_le _ _
    _ ≤ η / 2 + η / 2 := by
        refine add_le_add (h1.trans hLKe) ?_
        rw [h2]
        exact hres n hn
    _ = η := by ring

/-- **Uniform nodal convergence of AM2** for a right-hand side `F` that satisfies (Lip) on the
whole space: if `U ℓ` solves AM2 on the meshes of a refining family (for all large `ℓ`), then
`max_n |U_n - u(t_n)| → 0`. Theorem 4.3 (`am2_zeroStable` with `ρ = 1/2`) applies once the
steps are at most `h_*/2`. -/
theorem am2_nodal_convergence_of_lipschitz (hα : 0 < α) {F : E → ℝ → E} {u0 : E} {u : ℝ → E}
    {L : ℝ} (hL : 0 < L) (hlip : ∀ x y : E, ∀ s, ‖F x s - F y s‖ ≤ L * ‖x - y‖)
    (hu : IsVolterraSolution α T F u0 u) {ms : ℕ → Mesh T} (hrefine : Refining ms)
    {U : ℕ → ℕ → E} (hU : ∀ᶠ ℓ in atTop, IsAM2Solution α (ms ℓ) F u0 (U ℓ)) :
    ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ n ≤ (ms ℓ).N, ‖U ℓ n - u ((ms ℓ).t n)‖ ≤ η := by
  intro η hη
  have hT : 0 ≤ T := (ms 0).T_nonneg
  obtain ⟨Cs, hCs⟩ := am2_zeroStable (T := T) (E := E) hα hL (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨_, hgc, hvol⟩ := hu
  set g : ℝ → E := fun s => F (u s) s with hg
  set ε := η / (|Cs| + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  have hθ : 0 < 1 / 2 * (Gamma (α + 2) / L) ^ (1 / α) := by
    have : 0 < (Gamma (α + 2) / L) ^ (1 / α) := rpow_pos_of_pos (by positivity) _
    positivity
  filter_upwards [am2Residual_eventually_le hα hgc hvol hrefine ε hε0, hrefine _ hθ, hU]
    with ℓ ham2 hstep hUℓ
  set m := ms ℓ
  intro n hn
  have hstab := hCs m F u0 univ hstep (fun x _ y _ s => hlip x y s)
  set W : ℕ → E := fun k => u (m.t k) with hW
  set Φ : ℕ → (ℕ → E) → E := fun k V =>
    am2Sum α m.t F V k + am2Weight α m.t k k • F (V k) (m.t k) with hΦ
  set δ : ℕ → E := fun k => W k - (u0 + Φ k W) with hδ
  have hW0 : W 0 = u0 := by
    have := hvol 0 ⟨le_rfl, hT⟩
    simp only [intervalIntegral.integral_same, add_zero] at this
    simp only [hW, m.t_zero, this]
  have hUs : ∀ k, 1 ≤ k → k ≤ m.N → U ℓ k = u0 + Φ k (U ℓ) := by
    intro k hk1 hkN
    rw [hUℓ.2 k hk1 hkN, add_assoc]
  have hWs : ∀ k, 1 ≤ k → k ≤ m.N → W k = u0 + Φ k W + δ k := fun k _ _ =>
    (add_sub_cancel _ _).symm
  have hδb : ∀ k, 1 ≤ k → k ≤ m.N → ‖δ k‖ ≤ ε := by
    intro k _ hkN
    have hΦW : Φ k W = am2Quad α m.t (fun j => g (m.t j)) k := am2Sum_add_eq_am2Quad m.t F W k
    have hδk : δ k = -am2Residual α m.t g u0 u k := by
      show W k - (u0 + Φ k W) = _
      rw [hΦW]
      show u (m.t k) - (u0 + am2Quad α m.t (fun j => g (m.t j)) k) =
        -(u0 + am2Quad α m.t (fun j => g (m.t j)) k - u (m.t k))
      abel
    rw [hδk, norm_neg]
    exact ham2 k hkN
  have hfinal := hstab (U ℓ) W δ ε (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    hUℓ.1 hW0 hUs hWs hδb hε0.le n hn
  calc ‖U ℓ n - u (m.t n)‖ ≤ Cs * ε := hfinal
    _ ≤ |Cs| * ε := mul_le_mul_of_nonneg_right (le_abs_self _) hε0.le
    _ ≤ (|Cs| + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε0.le
    _ = η := by rw [hε]; field_simp

end GlobalLipschitz

/-! ## Remark 4.4 for the original right-hand side -/

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T α : ℝ}

/-- **Remark 4.4 for AB1.** Let `Q` be open, let `f` be continuous on `Q × [0, T]`, and assume
(Lip) locally in `Q`: each point of `Q` has a neighbourhood on which `f(·, t)` is Lipschitz,
with a constant independent of `t ∈ [0, T]`. Let `u` solve the Volterra equation with its
trajectory `u([0, T])` in `Q`. Then on a refining family of prescribed meshes the AB1 values
converge uniformly at the nodes, `max_n |U_n - u(t_n)| → 0`. No assumption is made on where
the computed values lie. -/
theorem ab1_convergence (hα : 0 < α) {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E}
    (hQ : IsOpen Q) (hf : ContinuousOn (Function.uncurry f) (Q ×ˢ Icc 0 T))
    (hloc : ∀ x ∈ Q, ∃ V ∈ 𝓝 x, ∃ L : ℝ, ∀ y ∈ V, ∀ z ∈ V, ∀ t ∈ Icc 0 T,
      ‖f y t - f z t‖ ≤ L * ‖y - z‖)
    (hu : IsVolterraSolution α T f u0 u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q)
    {ms : ℕ → Mesh T} (hrefine : Refining ms) :
    ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ n ≤ (ms ℓ).N, ‖ab1Seq α (ms ℓ).t f u0 n - u ((ms ℓ).t n)‖ ≤ η := by
  have hT : 0 ≤ T := (ms 0).T_nonneg
  obtain ⟨δ, hδ, F, L, hL, hlip, huF, hFf⟩ := exists_localised_rhs hQ hf hloc hu huQ hT
  have hconv := ab1_nodal_convergence_of_lipschitz hα hL hlip huF hrefine
  intro η hη
  filter_upwards [hconv (min η δ) (lt_min hη hδ)] with ℓ hℓ n hn
  set m := ms ℓ
  have hnode : ∀ j ≤ m.N, m.t j ∈ Icc 0 T := fun j hj => ⟨m.t_nonneg hj, m.t_le_T hj⟩
  -- The values of the localised scheme lie where the cut-off is one, so they solve AB1 for `f`.
  have hsol : IsAB1Solution α m f u0 (ab1Seq α m.t F u0) :=
    isAB1Solution_of_agree (ab1Seq_isAB1Solution α m F u0) fun i hi =>
      hFf _ (hnode i hi.le) _ ((hℓ i hi.le).trans (min_le_right _ _)) _ (hnode i hi.le)
  rw [← eq_ab1Seq_of_isAB1Solution hsol n hn]
  exact (hℓ n hn).trans (min_le_left _ _)

/-- **Remark 4.4 for the predictor–corrector.** Under the hypotheses of `ab1_convergence`, on a
refining family of prescribed meshes the predictor–corrector values and their predictors both
converge uniformly to the exact nodal values: `max_n |U_n - u(t_n)| → 0` and
`max_n |V_n^P - u(t_n)| → 0`. No assumption is made on where the computed values or
predictors lie. -/
theorem pc_convergence (hα : 0 < α) {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E}
    (hQ : IsOpen Q) (hf : ContinuousOn (Function.uncurry f) (Q ×ˢ Icc 0 T))
    (hloc : ∀ x ∈ Q, ∃ V ∈ 𝓝 x, ∃ L : ℝ, ∀ y ∈ V, ∀ z ∈ V, ∀ t ∈ Icc 0 T,
      ‖f y t - f z t‖ ≤ L * ‖y - z‖)
    (hu : IsVolterraSolution α T f u0 u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q)
    {ms : ℕ → Mesh T} (hrefine : Refining ms) :
    (∀ η > 0, ∀ᶠ ℓ in atTop, ∀ n ≤ (ms ℓ).N, ‖pcSeq α (ms ℓ).t f u0 n - u ((ms ℓ).t n)‖ ≤ η) ∧
      ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ n ≤ (ms ℓ).N,
        ‖pcPredictor α (ms ℓ).t f u0 (pcSeq α (ms ℓ).t f u0) n - u ((ms ℓ).t n)‖ ≤ η := by
  have hT : 0 ≤ T := (ms 0).T_nonneg
  obtain ⟨δ, hδ, F, L, hL, hlip, huF, hFf⟩ := exists_localised_rhs hQ hf hloc hu huQ hT
  have hnod := pc_nodal_convergence_of_lipschitz hα hL hlip huF hrefine
  have hpred := pcPredictor_convergence_of_lipschitz hα hL hlip huF hrefine
  -- For all fine meshes, the nodal values and predictors of the localised scheme lie where the
  -- cut-off is one, so they are the values and predictors of the original scheme.
  have hsame : ∀ᶠ ℓ in atTop,
      (∀ n ≤ (ms ℓ).N, pcSeq α (ms ℓ).t f u0 n = pcSeq α (ms ℓ).t F u0 n) ∧
      ∀ n ≤ (ms ℓ).N, pcPredictor α (ms ℓ).t f u0 (pcSeq α (ms ℓ).t f u0) n =
        pcPredictor α (ms ℓ).t F u0 (pcSeq α (ms ℓ).t F u0) n := by
    filter_upwards [hnod δ hδ, hpred δ hδ] with ℓ h1 h2
    set m := ms ℓ
    have hnode : ∀ j ≤ m.N, m.t j ∈ Icc 0 T := fun j hj => ⟨m.t_nonneg hj, m.t_le_T hj⟩
    set W := pcSeq α m.t F u0 with hWdef
    have hagree : ∀ i < m.N, F (W i) (m.t i) = f (W i) (m.t i) := fun i hi =>
      hFf _ (hnode i hi.le) _ (h1 i hi.le) _ (hnode i hi.le)
    have hsol : IsPCSolution α m f u0 W :=
      isPCSolution_of_agree (pcSeq_isPCSolution α m F u0) hagree fun k _ hk =>
        hFf _ (hnode k hk) _ (h2 k hk) _ (hnode k hk)
    have heq : ∀ n ≤ m.N, pcSeq α m.t f u0 n = W n := fun n hn =>
      (eq_pcSeq_of_isPCSolution hsol n hn).symm
    refine ⟨heq, fun n hn => ?_⟩
    simp only [pcPredictor, ab1Sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < m.N := by have := mem_range.mp hi; omega
    rw [heq i hi'.le, hagree i hi']
  refine ⟨fun η hη => ?_, fun η hη => ?_⟩
  · filter_upwards [hnod η hη, hsame] with ℓ h hs n hn
    rw [hs.1 n hn]
    exact h n hn
  · filter_upwards [hpred η hη, hsame] with ℓ h hs n hn
    rw [hs.2 n hn]
    exact h n hn

/-- **Remark 4.4 for AM2.** Under the hypotheses of `ab1_convergence`, there are `ρ > 0` and
nodal values `U ℓ` such that, for all sufficiently fine meshes of a refining family, `U ℓ`
solves the original AM2 scheme, `max_n |U_n - u(t_n)| → 0`, and `U ℓ` is the only solution of
the AM2 scheme whose nodal values lie within `ρ` of the exact ones. The values `U ℓ` solve the
localised scheme, which is solvable by the contraction of Remark 3.3 once
`L A^{AM2}_{k,k} < 1`. -/
theorem am2_convergence (hα : 0 < α) {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E}
    (hQ : IsOpen Q) (hf : ContinuousOn (Function.uncurry f) (Q ×ˢ Icc 0 T))
    (hloc : ∀ x ∈ Q, ∃ V ∈ 𝓝 x, ∃ L : ℝ, ∀ y ∈ V, ∀ z ∈ V, ∀ t ∈ Icc 0 T,
      ‖f y t - f z t‖ ≤ L * ‖y - z‖)
    (hu : IsVolterraSolution α T f u0 u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q)
    {ms : ℕ → Mesh T} (hrefine : Refining ms) :
    ∃ ρ > 0, ∃ U : ℕ → ℕ → E, (∀ᶠ ℓ in atTop, IsAM2Solution α (ms ℓ) f u0 (U ℓ)) ∧
      (∀ η > 0, ∀ᶠ ℓ in atTop, ∀ n ≤ (ms ℓ).N, ‖U ℓ n - u ((ms ℓ).t n)‖ ≤ η) ∧
      ∀ᶠ ℓ in atTop, ∀ V : ℕ → E, IsAM2Solution α (ms ℓ) f u0 V →
        (∀ n ≤ (ms ℓ).N, ‖V n - u ((ms ℓ).t n)‖ ≤ ρ) → ∀ n ≤ (ms ℓ).N, V n = U ℓ n := by
  have hT : 0 ≤ T := (ms 0).T_nonneg
  obtain ⟨δ, hδ, F, L, hL, hlip, huF, hFf⟩ := exists_localised_rhs hQ hf hloc hu huQ hT
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  have hθ : 0 < 1 / 2 * (Gamma (α + 2) / L) ^ (1 / α) := by
    have : 0 < (Gamma (α + 2) / L) ^ (1 / α) := rpow_pos_of_pos (by positivity) _
    positivity
  -- For fine meshes, `L A^{AM2}_{k,k} < 1` at every step.
  have hsmall : ∀ᶠ ℓ in atTop, ∀ k, 1 ≤ k → k ≤ (ms ℓ).N → am2Weight α (ms ℓ).t k k * L < 1 := by
    filter_upwards [hrefine _ hθ] with ℓ hℓ
    exact am2Weight_self_mul_lt_one hα (ms ℓ) hL hℓ
  set U : ℕ → ℕ → E := fun ℓ => am2Seq α (ms ℓ).t F u0 with hUdef
  have hUF : ∀ᶠ ℓ in atTop, IsAM2Solution α (ms ℓ) F u0 (U ℓ) := by
    filter_upwards [hsmall] with ℓ hℓ
    exact am2Seq_isAM2Solution hα (ms ℓ) hL.le hlip hℓ
  have hconv := am2_nodal_convergence_of_lipschitz hα hL hlip huF hrefine hUF
  have hnode : ∀ ℓ, ∀ j ≤ (ms ℓ).N, (ms ℓ).t j ∈ Icc 0 T := fun ℓ j hj =>
    ⟨(ms ℓ).t_nonneg hj, (ms ℓ).t_le_T hj⟩
  refine ⟨δ, hδ, U, ?_, hconv, ?_⟩
  · filter_upwards [hUF, hconv δ hδ] with ℓ hsol hclose
    exact isAM2Solution_of_agree hsol fun i hi =>
      hFf _ (hnode ℓ i hi) _ (hclose i hi) _ (hnode ℓ i hi)
  · filter_upwards [hUF, hsmall] with ℓ hsol hℓ V hV hVclose
    have hVF : IsAM2Solution α (ms ℓ) F u0 V := isAM2Solution_of_agree hV fun i hi =>
      (hFf _ (hnode ℓ i hi) _ (hVclose i hi) _ (hnode ℓ i hi)).symm
    exact eq_of_isAM2Solution hα hlip hℓ hVF hsol

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Nodal values that converge uniformly to the exact ones eventually lie in any open set `Q`
that contains the trajectory `u([0, T])`. With `ab1_convergence`, `pc_convergence` and
`am2_convergence`, it shows that for all fine meshes the computed nodal values, and the PC
predictors, lie in `Q`. -/
lemma eventually_mem_of_tendsto {Q : Set E} (hQ : IsOpen Q) {u : ℝ → E}
    (huc : ContinuousOn u (Icc 0 T)) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
    {U : ℕ → ℕ → E}
    (hconv : ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ n ≤ (ms ℓ).N, ‖U ℓ n - u ((ms ℓ).t n)‖ ≤ η) :
    ∀ᶠ ℓ in atTop, ∀ n ≤ (ms ℓ).N, U ℓ n ∈ Q := by
  have hK : IsCompact (u '' Icc 0 T) := isCompact_Icc.image_of_continuousOn huc
  have hKQ : u '' Icc 0 T ⊆ Q := by
    rintro _ ⟨t, ht, rfl⟩
    exact huQ t ht
  obtain ⟨ρ, hρ, hsub⟩ := hK.exists_thickening_subset_open hQ hKQ
  filter_upwards [hconv (ρ / 2) (by positivity)] with ℓ hℓ n hn
  apply hsub
  rw [mem_thickening_iff]
  refine ⟨u ((ms ℓ).t n), ⟨(ms ℓ).t n, ⟨(ms ℓ).t_nonneg hn, (ms ℓ).t_le_T hn⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  linarith [hℓ n hn]

end Main

end CaputoDiffEq.Localisation
