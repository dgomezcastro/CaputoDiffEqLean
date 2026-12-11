import CaputoDiffEq.Regularity

set_option autoImplicit false

/-!
# Second-derivative bound (Section 2, inequality (2.6))

The paragraph after Lemma 2.3 of the manuscript repeats the splitting argument of that lemma
for the second derivative. Assume that `f` is `C²` near the graph of `u` and that `u`
satisfies (Sol_m) with `m = 2`. Differentiating identity (2.3) with `σ` held fixed gives

`u''(t) = g(σ) K_{α-1}(t - σ) + g'(σ) K_α(t - σ) + ∫₀^σ K_{α-2}(t - s) g(s) ds
  + ∫₀^{t-σ} K_α(s) g''(t - s) ds`,

where `g(s) = f(u(s), s)` and `K_{α-1}`, `K_{α-2}` are the first and second derivatives of
`K_α`. Splitting at `σ = (1 - θ) t` and estimating with
`g'' = ∂²f/∂t² + 2 ∂²f/∂u∂t u' + ∂²f/∂u² [u', u'] + ∂f/∂u u''` gives (2.6):

`(1 - F_u ω_T(θ)) M₂ ≤ 2(1-α)θ^{α-2}/Γ(α) F₀ + θ^{α-1}/Γ(α) (T F_t + F_u M₁ q^{α-1} T^α)
  + θ^α/Γ(α+1) (T² F_tt + 2 F_ut M₁ q^{α-1} T^{α+1}) + θ^α/Γ(α+1) F_uu M₁² q^{2α-2} T^{2α}`,

with `q = 1 - θ`, `ω_T(θ) = K_{α+1}(θT) q^{α-2}`, `M₁ = sup t^{1-α} |u'|`,
`M₂ = sup t^{2-α} |u''|`, and `F₀, F_u, F_t, F_uu, F_ut, F_tt` the bounds of `f` and of its
partial derivatives on the graph of `u`.

## Main results

* `C2NearGraph T f u`: `f` is `C²` on an open set containing the graph of `u`, the analogue of
  `C1NearGraph`. `C2NearGraph.differentiableAt_partials` shows that every partial derivative
  bounded below exists at the points of the graph.
* `firstWeightedNorm α T u = sup_{0<t<T} t^{1-α} ‖u'(t)‖` and
  `secondWeightedNorm α T u = sup_{0<t<T} t^{2-α} ‖u''(t)‖` are `M₁` and `M₂`;
  `norm_deriv_le_firstWeightedNorm` and `norm_deriv_deriv_le_secondWeightedNorm` show that they
  are finite under (Sol_1) and (Sol_2). `omegaCoeff α T θ = K_{α+1}(θT) (1 - θ)^{α-2}` is
  `ω_T(θ)`.
* `hasDerivAt_deriv_volterra_split`: the displayed identity for `u''(t)`, for each split point
  `0 < σ < t < T`. The last integral is written after the substitution `s = (t - σ) v`.
* `hasDerivAt_deriv_forcing`: the chain rule
  `g'' = ∂²f/∂t² + 2 ∂²f/∂u∂t u' + ∂²f/∂u² [u', u'] + ∂f/∂u u''` on `(0, T)`, and
  `forcing_second_deriv_bound` the resulting bound for `‖g''‖`.
* `second_derivative_estimate`: inequality (2.6) as stated, for each `0 < θ < 1`.
* `second_derivative_estimate_of_le`: the same inequality with `M₁` replaced by any constant
  `M` such that `‖u'(s)‖ ≤ M s^{α-1}` on `(0, T)`, for instance the bound of Lemma 2.3.
* `tendsto_omegaCoeff` and `exists_omegaCoeff_lt`: `ω_T(θ) → 0` as `θ → 0⁺`, so some
  `0 < θ < 1` makes the coefficient `1 - F_u ω_T(θ)` positive.
* `second_derivative_bound`: the consequence stated in the manuscript. If `F_u ω_T(θ) < 1`,
  then `M₂` is at most the right-hand side of (2.6) divided by `1 - F_u ω_T(θ)`, and hence
  `‖u''(t)‖` is at most that constant times `t^{α-2}` for `0 < t < T`.
  `second_derivative_bound_Ioc` extends the pointwise bound to `0 < t ≤ T`, in the form of
  (Sol_2).

The bounds `F_*` are hypotheses on the graph `{(u(t), t) : 0 ≤ t ≤ T}`, where the manuscript
takes its `L^∞(Γ_T)` norms. The partial derivatives are written with `fderiv` and `deriv` of
the partial maps of `f`. The mixed derivative `∂²f/∂u∂t` is `∂/∂u (∂f/∂t)`;
`deriv_fderiv_partial_state_eq` shows that `∂/∂t (∂f/∂u)` is the same map, so `F_ut` bounds
either order. The second derivative of `u` is `deriv (deriv u)`, which (Sol_2) makes a genuine
second derivative on `(0, T)`.

## Comparison with the manuscript

Inequality (2.6) holds with the constants stated. The proof follows the manuscript: it uses
the identity for `u''` obtained by differentiating (2.3) with `σ` fixed. The library's proof of
Lemma 2.3 differentiates instead the rescaled form `(t - σ)^α ∫₀¹ K_α(v) g(t - (t - σ) v) dv`
(`hasDerivAt_integral_kernel_smul_split`). Differentiating that form once more and estimating
it in the same way would multiply the coefficients of `F_t` and `F_u M₁` by `2/(1 + α) > 1`,
so it would not give (2.6). The integration by parts `rescaled_deriv_conversion` turns the
rescaled form into the manuscript's form. As the manuscript says, the boundary term with
`K_{α-1}` and the integral with `K_{α-2}` contribute at most `2 |K_{α-1}(θt)| F₀`; the proof
keeps the slightly smaller `(2 |K_{α-1}(θt)| - |K_{α-1}(t)|) F₀` until the last step.

## Not formalized

The whole paragraph is formalized. As in `CaputoDiffEq.Regularity`, the regularity of `u` is
the hypothesis (Sol_2); Theorem 2.2, which provides it under the manuscript's assumptions on
`f`, is not formalized.
-/

open Real Set Filter Topology MeasureTheory

namespace CaputoDiffEq.SecondDerivativeBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Definitions -/

/-- `f` is `C²` on an open set containing the graph `{(u(t), t) : 0 ≤ t ≤ T}`. -/
def C2NearGraph (T : ℝ) (f : E → ℝ → E) (u : ℝ → E) : Prop :=
  ∃ O : Set (E × ℝ), IsOpen O ∧ (∀ t ∈ Icc 0 T, (u t, t) ∈ O) ∧
    ContDiffOn ℝ 2 (Function.uncurry f) O

/-- `M₁ = sup_{0<t<T} t^{1-α} ‖u'(t)‖`, finite under (Sol_1). -/
noncomputable def firstWeightedNorm (α T : ℝ) (u : ℝ → E) : ℝ :=
  sSup ((fun t => t ^ (1 - α) * ‖deriv u t‖) '' Ioo 0 T)

/-- `M₂ = sup_{0<t<T} t^{2-α} ‖u''(t)‖`, finite under (Sol_2). -/
noncomputable def secondWeightedNorm (α T : ℝ) (u : ℝ → E) : ℝ :=
  sSup ((fun t => t ^ (2 - α) * ‖deriv (deriv u) t‖) '' Ioo 0 T)

/-- `ω_T(θ) = K_{α+1}(θT) (1 - θ)^{α-2}`, the coefficient of `F_u M₂` in (2.6). -/
noncomputable def omegaCoeff (α T θ : ℝ) : ℝ :=
  kernelInt α (θ * T) * (1 - θ) ^ (α - 2)

/-- `C²` near the graph implies `C¹` near the graph, the hypothesis of Lemma 2.3. -/
theorem C2NearGraph.c1NearGraph {T : ℝ} {f : E → ℝ → E} {u : ℝ → E} (hf : C2NearGraph T f u) :
    C1NearGraph T f u := by
  obtain ⟨O, hO, hgraph, hC2⟩ := hf
  exact ⟨O, hO, hgraph, hC2.of_le (by norm_num)⟩

/-- (Sol_n) implies (Sol_m) for `m ≤ n`. -/
theorem solutionRegularity_mono {m n : ℕ} {α T : ℝ} {u : ℝ → E} (hmn : m ≤ n)
    (h : SolutionRegularity n α T u) : SolutionRegularity m α T u := by
  obtain ⟨hcd, C, hC⟩ := h
  exact ⟨hcd.of_le (by exact_mod_cast hmn), C,
    fun j hj1 hjm t ht => hC j hj1 (hjm.trans hmn) t ht⟩

/-- Consequences of (Sol_2) on the open interval `(0, T)`: `u` is `C²` there, and
`‖u'(s)‖ ≤ C s^{α-1}` and `‖u''(s)‖ ≤ C s^{α-2}`. -/
theorem solutionRegularity_two_bounds {α T : ℝ} {u : ℝ → E} (hsol : SolutionRegularity 2 α T u) :
    ContDiffOn ℝ 2 u (Ioo 0 T) ∧ ∃ C : ℝ,
      (∀ s ∈ Ioo 0 T, ‖deriv u s‖ ≤ C * s ^ (α - 1)) ∧
        ∀ s ∈ Ioo 0 T, ‖deriv (deriv u) s‖ ≤ C * s ^ (α - 2) := by
  obtain ⟨hcd, C, hC⟩ := hsol
  refine ⟨hcd.mono Ioo_subset_Ioc_self, C, fun s hs => ?_, fun s hs => ?_⟩
  · have := hC 1 le_rfl (by norm_num) s ⟨hs.1, hs.2.le⟩
    rwa [iteratedDerivWithin_one, derivWithin_of_mem_nhds (Ioc_mem_nhds hs.1 hs.2),
      Nat.cast_one] at this
  · have := hC 2 (by norm_num) le_rfl s ⟨hs.1, hs.2.le⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioc 0 T)
      (hcd.contDiffAt (Ioc_mem_nhds hs.1 hs.2)) ⟨hs.1, hs.2.le⟩, iteratedDeriv_eq_iterate] at this
    simpa using this

/-- Under (Sol_1), `M₁` is finite, nonnegative and `‖u'(s)‖ ≤ M₁ s^{α-1}` on `(0, T)`. -/
theorem norm_deriv_le_firstWeightedNorm {α T : ℝ} (hT : 0 < T) {u : ℝ → E}
    (hsol : SolutionRegularity 1 α T u) :
    0 ≤ firstWeightedNorm α T u ∧
      ∀ s ∈ Ioo 0 T, ‖deriv u s‖ ≤ firstWeightedNorm α T u * s ^ (α - 1) := by
  obtain ⟨-, C, hC⟩ := hsol
  have hb : ∀ s ∈ Ioo 0 T, s ^ (1 - α) * ‖deriv u s‖ ≤ C := by
    intro s hs
    have h := hC 1 le_rfl le_rfl s ⟨hs.1, hs.2.le⟩
    rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds (Ioc_mem_nhds hs.1 hs.2),
      Nat.cast_one] at h
    calc s ^ (1 - α) * ‖deriv u s‖ ≤ s ^ (1 - α) * (C * s ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left h (rpow_nonneg hs.1.le _)
      _ = C * s ^ (1 - α + (α - 1)) := by rw [rpow_add hs.1]; ring
      _ = C := by norm_num
  have hbdd : BddAbove ((fun t => t ^ (1 - α) * ‖deriv u t‖) '' Ioo 0 T) :=
    ⟨C, by rintro _ ⟨s, hs, rfl⟩; exact hb s hs⟩
  have hhalf : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  refine ⟨le_csSup_of_le hbdd (mem_image_of_mem _ hhalf)
    (mul_nonneg (rpow_nonneg hhalf.1.le _) (norm_nonneg _)), fun s hs => ?_⟩
  have hle : s ^ (1 - α) * ‖deriv u s‖ ≤ firstWeightedNorm α T u :=
    le_csSup hbdd (mem_image_of_mem _ hs)
  calc ‖deriv u s‖ = s ^ (α - 1) * (s ^ (1 - α) * ‖deriv u s‖) := by
        rw [← mul_assoc, ← rpow_add hs.1]; norm_num
    _ ≤ s ^ (α - 1) * firstWeightedNorm α T u :=
        mul_le_mul_of_nonneg_left hle (rpow_nonneg hs.1.le _)
    _ = _ := mul_comm _ _

/-- Under (Sol_2), the set defining `M₂` is bounded above, `M₂ ≥ 0`, and
`‖u''(s)‖ ≤ M₂ s^{α-2}` on `(0, T)`. -/
theorem norm_deriv_deriv_le_secondWeightedNorm {α T : ℝ} (hT : 0 < T) {u : ℝ → E}
    (hsol : SolutionRegularity 2 α T u) :
    BddAbove ((fun t => t ^ (2 - α) * ‖deriv (deriv u) t‖) '' Ioo 0 T) ∧
      0 ≤ secondWeightedNorm α T u ∧
      ∀ s ∈ Ioo 0 T, ‖deriv (deriv u) s‖ ≤ secondWeightedNorm α T u * s ^ (α - 2) := by
  obtain ⟨-, C, -, hC⟩ := solutionRegularity_two_bounds hsol
  have hb : ∀ s ∈ Ioo 0 T, s ^ (2 - α) * ‖deriv (deriv u) s‖ ≤ C := by
    intro s hs
    calc s ^ (2 - α) * ‖deriv (deriv u) s‖ ≤ s ^ (2 - α) * (C * s ^ (α - 2)) :=
          mul_le_mul_of_nonneg_left (hC s hs) (rpow_nonneg hs.1.le _)
      _ = C * s ^ (2 - α + (α - 2)) := by rw [rpow_add hs.1]; ring
      _ = C := by norm_num
  have hbdd : BddAbove ((fun t => t ^ (2 - α) * ‖deriv (deriv u) t‖) '' Ioo 0 T) :=
    ⟨C, by rintro _ ⟨s, hs, rfl⟩; exact hb s hs⟩
  have hhalf : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  refine ⟨hbdd, le_csSup_of_le hbdd (mem_image_of_mem _ hhalf)
    (mul_nonneg (rpow_nonneg hhalf.1.le _) (norm_nonneg _)), fun s hs => ?_⟩
  have hle : s ^ (2 - α) * ‖deriv (deriv u) s‖ ≤ secondWeightedNorm α T u :=
    le_csSup hbdd (mem_image_of_mem _ hs)
  calc ‖deriv (deriv u) s‖ = s ^ (α - 2) * (s ^ (2 - α) * ‖deriv (deriv u) s‖) := by
        rw [← mul_assoc, ← rpow_add hs.1]; norm_num
    _ ≤ s ^ (α - 2) * secondWeightedNorm α T u :=
        mul_le_mul_of_nonneg_left hle (rpow_nonneg hs.1.le _)
    _ = _ := mul_comm _ _

/-- `ω_T(θ) → 0` as `θ → 0⁺`. -/
theorem tendsto_omegaCoeff {α T : ℝ} (hα0 : 0 < α) :
    Tendsto (fun θ => omegaCoeff α T θ) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun θ => omegaCoeff α T θ) 0 := by
    unfold omegaCoeff kernelInt
    apply ContinuousAt.mul
    · exact ((continuousAt_id.mul continuousAt_const).rpow_const (Or.inr hα0.le)).div_const _
    · have h1 : ContinuousAt (fun θ : ℝ => 1 - θ) 0 := continuousAt_const.sub continuousAt_id
      exact h1.rpow_const (Or.inl (by norm_num))
  have h0 : omegaCoeff α T 0 = 0 := by simp [omegaCoeff, kernelInt, zero_rpow hα0.ne']
  have h := hc.tendsto
  rw [h0] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- For every `F_u`, some `0 < θ < 1` makes the coefficient `1 - F_u ω_T(θ)` of (2.6)
positive. -/
theorem exists_omegaCoeff_lt {α T : ℝ} (hα0 : 0 < α) (Fu : ℝ) :
    ∃ θ, 0 < θ ∧ θ < 1 ∧ Fu * omegaCoeff α T θ < 1 := by
  have h := (tendsto_omegaCoeff (T := T) hα0).const_mul Fu
  rw [mul_zero] at h
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), Fu * omegaCoeff α T θ < 1 :=
    h.eventually (eventually_lt_nhds one_pos)
  have hev2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨θ, h1, h2⟩ := (hev.and hev2).exists
  exact ⟨θ, h2.1, h2.2, h1⟩

/-! ### Second derivatives of `f` along the graph -/

section Graph

variable {f : E → ℝ → E} {O : Set (E × ℝ)}

/-- Where `F = uncurry f` is `C²` on an open set, `fderiv F` is differentiable. -/
theorem hasFDerivAt_fderiv_uncurry (hO : IsOpen O) (hf : ContDiffOn ℝ 2 (Function.uncurry f) O)
    {p : E × ℝ} (hp : p ∈ O) :
    HasFDerivAt (fderiv ℝ (Function.uncurry f))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) p) p := by
  have h2 : ContDiffAt ℝ 2 (Function.uncurry f) p := hf.contDiffAt (hO.mem_nhds hp)
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry f)) p := h2.fderiv_right (by norm_num)
  exact (h1.differentiableAt (by norm_num)).hasFDerivAt

omit [NormedSpace ℝ E] in
/-- The states `y` with `(y, s) ∈ O` form a neighbourhood of `x` when `(x, s) ∈ O`. -/
theorem slice_state_mem_nhds (hO : IsOpen O) {x : E} {s : ℝ} (hp : (x, s) ∈ O) :
    {y : E | (y, s) ∈ O} ∈ 𝓝 x :=
  (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds hp)

omit [NormedSpace ℝ E] in
/-- The times `r` with `(x, r) ∈ O` form a neighbourhood of `s` when `(x, s) ∈ O`. -/
theorem slice_time_mem_nhds (hO : IsOpen O) {x : E} {s : ℝ} (hp : (x, s) ∈ O) :
    {r : ℝ | (x, r) ∈ O} ∈ 𝓝 s :=
  (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hO.mem_nhds hp)

/-- `∂f/∂u (x, s) v = DF(x, s)(v, 0)`. -/
theorem fderiv_partial_state_apply (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) O) {x : E} {s : ℝ} (hp : (x, s) ∈ O) (v : E) :
    fderiv ℝ (fun y => f y s) x v = fderiv ℝ (Function.uncurry f) (x, s) (v, 0) := by
  rw [fderiv_partial_state_eq hO (hf.of_le (by norm_num)) hp]
  simp

/-- `∂²f/∂u² (x, s) [w, v] = D²F(x, s)(w, 0)(v, 0)`. -/
theorem fderiv_fderiv_partial_state_apply (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) O) {x : E} {s : ℝ} (hp : (x, s) ∈ O) (w v : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun x' => f x' s) y) x w v =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, s) (w, 0) (v, 0) := by
  have hf1 : ContDiffOn ℝ 1 (Function.uncurry f) O := hf.of_le (by norm_num)
  have hev : (fun y => fderiv ℝ (fun x' => f x' s) y) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ (Function.uncurry f) (y, s)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
    filter_upwards [slice_state_mem_nhds hO hp] with y hy
    exact fderiv_partial_state_eq hO hf1 hy
  rw [hev.fderiv_eq]
  have hD : HasFDerivAt (fun y => fderiv ℝ (Function.uncurry f) (y, s))
      ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
    (hasFDerivAt_fderiv_uncurry hO hf hp).comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)
  have hcomp := hD.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inl ℝ E ℝ) x)
  rw [hcomp.fderiv]
  simp

/-- `∂/∂u (∂f/∂t) (x, s) w = D²F(x, s)(w, 0)(0, 1)`. -/
theorem fderiv_deriv_partial_time_apply (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) O) {x : E} {s : ℝ} (hp : (x, s) ∈ O) (w : E) :
    fderiv ℝ (fun y => deriv (fun r => f y r) s) x w =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, s) (w, 0) (0, 1) := by
  have hf1 : ContDiffOn ℝ 1 (Function.uncurry f) O := hf.of_le (by norm_num)
  have hev : (fun y => deriv (fun r => f y r) s) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (Function.uncurry f) (y, s) ((0 : E), (1 : ℝ)) := by
    filter_upwards [slice_state_mem_nhds hO hp] with y hy
    exact deriv_partial_time_eq hO hf1 hy
  rw [hev.fderiv_eq]
  have hD : HasFDerivAt (fun y => fderiv ℝ (Function.uncurry f) (y, s))
      ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
    (hasFDerivAt_fderiv_uncurry hO hf hp).comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)
  have happ := hD.clm_apply (hasFDerivAt_const ((0 : E), (1 : ℝ)) x)
  rw [happ.fderiv]
  simp

/-- `∂/∂t (∂f/∂u) (x, s) w = D²F(x, s)(0, 1)(w, 0)`. -/
theorem deriv_fderiv_partial_state_apply (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) O) {x : E} {s : ℝ} (hp : (x, s) ∈ O) (w : E) :
    deriv (fun r => fderiv ℝ (fun y => f y r) x) s w =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, s) (0, 1) (w, 0) := by
  have hf1 : ContDiffOn ℝ 1 (Function.uncurry f) O := hf.of_le (by norm_num)
  have hev : (fun r => fderiv ℝ (fun y => f y r) x) =ᶠ[𝓝 s]
      fun r => (fderiv ℝ (Function.uncurry f) (x, r)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
    filter_upwards [slice_time_mem_nhds hO hp] with r hr
    exact fderiv_partial_state_eq hO hf1 hr
  rw [hev.deriv_eq]
  have hpath : HasDerivAt (fun r : ℝ => (x, r)) ((0 : E), (1 : ℝ)) s :=
    (hasDerivAt_const s x).prodMk (hasDerivAt_id' s)
  have hD : HasDerivAt (fun r => fderiv ℝ (Function.uncurry f) (x, r))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, s) ((0 : E), (1 : ℝ))) s :=
    (hasFDerivAt_fderiv_uncurry hO hf hp).comp_hasDerivAt s hpath
  have hcomp := hD.clm_comp (hasDerivAt_const s (ContinuousLinearMap.inl ℝ E ℝ))
  rw [hcomp.deriv]
  simp

/-- `∂²f/∂t² (x, s) = D²F(x, s)(0, 1)(0, 1)`. -/
theorem deriv_deriv_partial_time (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) O) {x : E} {s : ℝ} (hp : (x, s) ∈ O) :
    deriv (fun r => deriv (fun r' => f x r') r) s =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, s) (0, 1) (0, 1) := by
  have hf1 : ContDiffOn ℝ 1 (Function.uncurry f) O := hf.of_le (by norm_num)
  have hev : (fun r => deriv (fun r' => f x r') r) =ᶠ[𝓝 s]
      fun r => fderiv ℝ (Function.uncurry f) (x, r) ((0 : E), (1 : ℝ)) := by
    filter_upwards [slice_time_mem_nhds hO hp] with r hr
    exact deriv_partial_time_eq hO hf1 hr
  rw [hev.deriv_eq]
  have hpath : HasDerivAt (fun r : ℝ => (x, r)) ((0 : E), (1 : ℝ)) s :=
    (hasDerivAt_const s x).prodMk (hasDerivAt_id' s)
  have hD : HasDerivAt (fun r => fderiv ℝ (Function.uncurry f) (x, r))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, s) ((0 : E), (1 : ℝ))) s :=
    (hasFDerivAt_fderiv_uncurry hO hf hp).comp_hasDerivAt s hpath
  have happ := hD.clm_apply (hasDerivAt_const s ((0 : E), (1 : ℝ)))
  rw [happ.deriv]
  simp

/-- Symmetry of the second derivative of a `C²` map. -/
theorem fderiv_fderiv_symm (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) O) {p : E × ℝ} (hp : p ∈ O) (v w : E × ℝ) :
    fderiv ℝ (fderiv ℝ (Function.uncurry f)) p v w =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) p w v :=
  (hf.contDiffAt (hO.mem_nhds hp)).isSymmSndFDerivAt (by simp) v w

/-- The two mixed partial derivatives agree: `∂/∂t (∂f/∂u) = ∂/∂u (∂f/∂t)` for `f` of class
`C²`. So the bound `F_ut` may be taken for either order. -/
theorem deriv_fderiv_partial_state_eq (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) O) {x : E} {s : ℝ} (hp : (x, s) ∈ O) :
    deriv (fun r => fderiv ℝ (fun y => f y r) x) s =
      fderiv ℝ (fun y => deriv (fun r => f y r) s) x := by
  ext w
  rw [deriv_fderiv_partial_state_apply hO hf hp, fderiv_deriv_partial_time_apply hO hf hp,
    fderiv_fderiv_symm hO hf hp]

/-- Second-order chain rule along the graph: `g(τ) = f(u(τ), τ)` satisfies
`g''(s) = D²F(u(s), s)(u'(s), 1)(u'(s), 1) + DF(u(s), s)(u''(s), 0)`. -/
theorem hasDerivAt_deriv_comp_graph (hO : IsOpen O) (hf : ContDiffOn ℝ 2 (Function.uncurry f) O)
    {u : ℝ → E} {s : ℝ}
    (hnear : ∀ᶠ τ in 𝓝 s, (u τ, τ) ∈ O ∧ HasDerivAt u (deriv u τ) τ)
    (hu2 : HasDerivAt (deriv u) (deriv (deriv u) s) s) :
    HasDerivAt (deriv (fun τ => f (u τ) τ))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (u s, s) (deriv u s, 1) (deriv u s, 1) +
        fderiv ℝ (Function.uncurry f) (u s, s) (deriv (deriv u) s, 0)) s := by
  have hf1 : ContDiffOn ℝ 1 (Function.uncurry f) O := hf.of_le (by norm_num)
  have hs := hnear.self_of_nhds
  have hev : deriv (fun τ => f (u τ) τ) =ᶠ[𝓝 s]
      fun τ => fderiv ℝ (Function.uncurry f) (u τ, τ) (deriv u τ, 1) := by
    filter_upwards [hnear] with τ hτ
    have hd : DifferentiableAt ℝ (Function.uncurry f) (u τ, τ) :=
      (hf1.contDiffAt (hO.mem_nhds hτ.1)).differentiableAt (by norm_num)
    have hp : HasDerivAt (fun r => (u r, r)) (deriv u τ, (1 : ℝ)) τ :=
      hτ.2.prodMk (hasDerivAt_id' τ)
    exact (HasFDerivAt.comp_hasDerivAt (l := Function.uncurry f) (f := fun r => (u r, r)) τ
      hd.hasFDerivAt hp).deriv
  have hp : HasDerivAt (fun r => (u r, r)) (deriv u s, (1 : ℝ)) s :=
    hs.2.prodMk (hasDerivAt_id' s)
  have hD : HasDerivAt (fun τ => fderiv ℝ (Function.uncurry f) (u τ, τ))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (u s, s) (deriv u s, 1)) s :=
    HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ (Function.uncurry f)) (f := fun r => (u r, r)) s
      (hasFDerivAt_fderiv_uncurry hO hf hs.1) hp
  have hw : HasDerivAt (fun τ => (deriv u τ, (1 : ℝ))) (deriv (deriv u) s, (0 : ℝ)) s :=
    hu2.prodMk (hasDerivAt_const s 1)
  exact (hD.clm_apply hw).congr_of_eventuallyEq hev

/-- The second-order chain rule in partial derivatives: at `(x, s) ∈ O`,
`D²F(x, s)(w, 1)(w, 1) + DF(x, s)(v, 0) = ∂²f/∂t² + 2 ∂²f/∂u∂t [w] + ∂²f/∂u² [w, w] + ∂f/∂u [v]`.
The factor `2` uses the symmetry of `D²F`. -/
theorem second_deriv_graph_eq_partials (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) O) {x : E} {s : ℝ} (hp : (x, s) ∈ O) (w v : E) :
    fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, s) (w, 1) (w, 1) +
        fderiv ℝ (Function.uncurry f) (x, s) (v, 0) =
      deriv (fun r => deriv (fun r' => f x r') r) s +
        (2 : ℝ) • fderiv ℝ (fun y => deriv (fun r => f y r) s) x w +
        fderiv ℝ (fun y => fderiv ℝ (fun y' => f y' s) y) x w w +
        fderiv ℝ (fun y => f y s) x v := by
  have hsplit : ((w, 1) : E × ℝ) = (w, 0) + (0, 1) := by simp
  rw [deriv_deriv_partial_time hO hf hp, fderiv_deriv_partial_time_apply hO hf hp,
    fderiv_fderiv_partial_state_apply hO hf hp, fderiv_partial_state_apply hO hf hp, hsplit]
  simp only [map_add, add_apply]
  rw [fderiv_fderiv_symm hO hf hp (0, 1) (w, 0), two_smul]
  abel

/-- The bound `‖g''‖ ≤ F_tt + 2 F_ut ‖u'‖ + F_uu ‖u'‖² + F_u ‖u''‖` behind the chain rule. -/
theorem norm_second_deriv_graph_le (hO : IsOpen O) (hf : ContDiffOn ℝ 2 (Function.uncurry f) O)
    {x : E} {s : ℝ} (hp : (x, s) ∈ O) {Fu Fuu Fut Ftt : ℝ}
    (hFu : ‖fderiv ℝ (fun y => f y s) x‖ ≤ Fu)
    (hFuu : ‖fderiv ℝ (fun y => fderiv ℝ (fun y' => f y' s) y) x‖ ≤ Fuu)
    (hFut : ‖fderiv ℝ (fun y => deriv (fun r => f y r) s) x‖ ≤ Fut)
    (hFtt : ‖deriv (fun r => deriv (fun r' => f x r') r) s‖ ≤ Ftt) (w v : E) :
    ‖fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, s) (w, 1) (w, 1) +
        fderiv ℝ (Function.uncurry f) (x, s) (v, 0)‖ ≤
      Ftt + 2 * Fut * ‖w‖ + Fuu * ‖w‖ ^ 2 + Fu * ‖v‖ := by
  rw [second_deriv_graph_eq_partials hO hf hp]
  set A := deriv (fun r => deriv (fun r' => f x r') r) s
  set Bm := fderiv ℝ (fun y => deriv (fun r => f y r) s) x
  set Cm := fderiv ℝ (fun y => fderiv ℝ (fun y' => f y' s) y) x
  set Dm := fderiv ℝ (fun y => f y s) x
  have h2 : ‖(2 : ℝ) • Bm w‖ ≤ 2 * Fut * ‖w‖ := by
    rw [norm_smul, Real.norm_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Bm.le_opNorm w).trans (by gcongr)) (by norm_num)
  have h3 : ‖Cm w w‖ ≤ Fuu * ‖w‖ ^ 2 :=
    calc ‖Cm w w‖ ≤ ‖Cm‖ * ‖w‖ * ‖w‖ := Cm.le_opNorm₂ _ _
      _ ≤ Fuu * ‖w‖ * ‖w‖ := by gcongr
      _ = Fuu * ‖w‖ ^ 2 := by ring
  have h4 : ‖Dm v‖ ≤ Fu * ‖v‖ := (Dm.le_opNorm v).trans (by gcongr)
  have n1 := norm_add_le (A + (2 : ℝ) • Bm w + Cm w w) (Dm v)
  have n2 := norm_add_le (A + (2 : ℝ) • Bm w) (Cm w w)
  have n3 := norm_add_le A ((2 : ℝ) • Bm w)
  linarith

end Graph

/-- Under `C2NearGraph`, the partial derivatives of `f` bounded in (2.6) exist at each point
`(u(t), t)` of the graph: the partial maps below are differentiable there. -/
theorem C2NearGraph.differentiableAt_partials {T : ℝ} {f : E → ℝ → E} {u : ℝ → E}
    (hf : C2NearGraph T f u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    DifferentiableAt ℝ (fun x => f x t) (u t) ∧
      DifferentiableAt ℝ (fun s => f (u t) s) t ∧
      DifferentiableAt ℝ (fun x => fderiv ℝ (fun y => f y t) x) (u t) ∧
      DifferentiableAt ℝ (fun x => deriv (fun s => f x s) t) (u t) ∧
      DifferentiableAt ℝ (fun s => deriv (fun r => f (u t) r) s) t := by
  obtain ⟨O, hO, hgraph, hC2⟩ := hf
  have hp := hgraph t ht
  have hf1 : ContDiffOn ℝ 1 (Function.uncurry f) O := hC2.of_le (by norm_num)
  have hd : DifferentiableAt ℝ (Function.uncurry f) (u t, t) :=
    (hf1.contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num)
  have hpathx : HasFDerivAt (fun y : E => (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) (u t) :=
    hasFDerivAt_prodMk_left (𝕜 := ℝ) (u t) t
  have hpatht : HasDerivAt (fun r : ℝ => (u t, r)) ((0 : E), (1 : ℝ)) t :=
    (hasDerivAt_const t (u t)).prodMk (hasDerivAt_id' t)
  have hDx : HasFDerivAt (fun y => fderiv ℝ (Function.uncurry f) (y, t))
      ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (u t, t)).comp
        (ContinuousLinearMap.inl ℝ E ℝ)) (u t) :=
    (hasFDerivAt_fderiv_uncurry hO hC2 hp).comp (u t) hpathx
  have hDt : HasDerivAt (fun r => fderiv ℝ (Function.uncurry f) (u t, r))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (u t, t) ((0 : E), (1 : ℝ))) t :=
    (hasFDerivAt_fderiv_uncurry hO hC2 hp).comp_hasDerivAt t hpatht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hd.hasFDerivAt.comp (u t) hpathx).differentiableAt
  · exact (HasFDerivAt.comp_hasDerivAt (l := Function.uncurry f) (f := fun r => (u t, r)) t
      hd.hasFDerivAt hpatht).differentiableAt
  · refine ((hDx.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inl ℝ E ℝ)
      (u t))).differentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [slice_state_mem_nhds hO hp] with y hy
    exact fderiv_partial_state_eq hO hf1 hy
  · refine ((hDx.clm_apply (hasFDerivAt_const ((0 : E), (1 : ℝ))
      (u t))).differentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [slice_state_mem_nhds hO hp] with y hy
    exact deriv_partial_time_eq hO hf1 hy
  · refine ((hDt.clm_apply (hasDerivAt_const t ((0 : E), (1 : ℝ)))).differentiableAt
      ).congr_of_eventuallyEq ?_
    filter_upwards [slice_time_mem_nhds hO hp] with r hr
    exact deriv_partial_time_eq hO hf1 hr

/-- The forcing `g(s) = f(u(s), s)` is `C²` on `(0, T)`. -/
theorem forcing_contDiffOn_two {α T : ℝ} {f : E → ℝ → E} {u : ℝ → E} (hf : C2NearGraph T f u)
    (hsol : SolutionRegularity 2 α T u) :
    ContDiffOn ℝ 2 (fun s => f (u s) s) (Ioo 0 T) := by
  obtain ⟨O, hO, hgraph, hC2⟩ := hf
  have hp : ContDiffOn ℝ 2 (fun s => (u s, s)) (Ioo 0 T) :=
    (solutionRegularity_two_bounds hsol).1.prodMk contDiffOn_id
  exact hC2.comp hp (fun s hs => hgraph s ⟨hs.1.le, hs.2.le⟩)

/-- **The chain rule displayed in the manuscript.** For `0 < s < T`, the forcing
`g(s) = f(u(s), s)` satisfies
`g''(s) = ∂²f/∂t² + 2 ∂²f/∂u∂t [u'(s)] + ∂²f/∂u² [u'(s), u'(s)] + ∂f/∂u [u''(s)]`,
with all derivatives of `f` evaluated at `(u(s), s)`; `g'` is differentiable at `s`. -/
theorem hasDerivAt_deriv_forcing {α T : ℝ} {f : E → ℝ → E} {u : ℝ → E}
    (hf : C2NearGraph T f u) (hsol : SolutionRegularity 2 α T u) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasDerivAt (deriv (fun τ => f (u τ) τ))
      (deriv (fun r => deriv (fun r' => f (u s) r') r) s +
        (2 : ℝ) • fderiv ℝ (fun x => deriv (fun r => f x r) s) (u s) (deriv u s) +
        fderiv ℝ (fun x => fderiv ℝ (fun y => f y s) x) (u s) (deriv u s) (deriv u s) +
        fderiv ℝ (fun x => f x s) (u s) (deriv (deriv u) s)) s := by
  have hu2 : ContDiffOn ℝ 2 u (Ioo 0 T) := (solutionRegularity_two_bounds hsol).1
  obtain ⟨O, hO, hgraph, hC2⟩ := hf
  have hu1 : ContDiffOn ℝ 1 (deriv u) (Ioo 0 T) :=
    hu2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hnear : ∀ᶠ τ in 𝓝 s, (u τ, τ) ∈ O ∧ HasDerivAt u (deriv u τ) τ := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
    exact ⟨hgraph τ ⟨hτ.1.le, hτ.2.le⟩, ((hu2.differentiableOn (by norm_num) τ
      hτ).differentiableAt (isOpen_Ioo.mem_nhds hτ)).hasDerivAt⟩
  have hu2' : HasDerivAt (deriv u) (deriv (deriv u) s) s :=
    ((hu1.differentiableOn one_ne_zero s hs).differentiableAt
      (isOpen_Ioo.mem_nhds hs)).hasDerivAt
  have h := hasDerivAt_deriv_comp_graph hO hC2 hnear hu2'
  rwa [second_deriv_graph_eq_partials hO hC2 (hgraph s ⟨hs.1.le, hs.2.le⟩)] at h

/-- The chain-rule bound for the forcing:
`‖g''(s)‖ ≤ F_tt + 2 F_ut ‖u'(s)‖ + F_uu ‖u'(s)‖² + F_u ‖u''(s)‖` on `(0, T)`. -/
theorem forcing_second_deriv_bound {α T : ℝ} {f : E → ℝ → E} {u : ℝ → E}
    (hf : C2NearGraph T f u) (hsol : SolutionRegularity 2 α T u) {Fu Fuu Fut Ftt : ℝ}
    (hFu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => f x t) (u t)‖ ≤ Fu)
    (hFuu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => fderiv ℝ (fun y => f y t) x) (u t)‖ ≤ Fuu)
    (hFut : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => deriv (fun s => f x s) t) (u t)‖ ≤ Fut)
    (hFtt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => deriv (fun r => f (u t) r) s) t‖ ≤ Ftt) :
    ∀ s ∈ Ioo 0 T, ‖deriv (deriv (fun τ => f (u τ) τ)) s‖ ≤
      Ftt + 2 * Fut * ‖deriv u s‖ + Fuu * ‖deriv u s‖ ^ 2 + Fu * ‖deriv (deriv u) s‖ := by
  intro s hs
  have hd := hasDerivAt_deriv_forcing hf hsol hs
  obtain ⟨O, hO, hgraph, hC2⟩ := hf
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
  have hp := hgraph s hsT
  rw [hd.deriv, ← second_deriv_graph_eq_partials hO hC2 hp]
  exact norm_second_deriv_graph_le hO hC2 hp (hFu s hsT) (hFuu s hsT) (hFut s hsT)
    (hFtt s hsT) _ _

/-! ### Kernel lemmas -/

/-- At `r > 0`, the derivative of `K_α'(x) = (α - 1) x^{α-2}/Γ(α)` is
`K_α''(r) = (α - 1)(α - 2) r^{α-3}/Γ(α)`. -/
theorem hasDerivAt_deriv_kernel_of_pos {α r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => (α - 1) * x ^ (α - 2) / Gamma α)
      ((α - 1) * (α - 2) * r ^ (α - 3) / Gamma α) r := by
  have h := ((hasDerivAt_rpow_const (p := α - 2) (Or.inl hr.ne')).const_mul (α - 1)).div_const
    (Gamma α)
  have e : α - 2 - 1 = α - 3 := by ring
  rw [e] at h
  convert h using 1; ring

/-- The kernel-side term of the second derivative:
`‖∫₀^σ K_α''(t - s) g(s) ds‖ ≤ M (|K_α'(t - σ)| - |K_α'(t)|)` when `‖g‖ ≤ M` on `[0, σ]`. -/
theorem norm_integral_second_deriv_kernel_smul_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {g : ℝ → E} {M t σ : ℝ} (hσ0 : 0 ≤ σ) (hσt : σ < t) (hgM : ∀ s ∈ Icc 0 σ, ‖g s‖ ≤ M) :
    ‖∫ s in (0 : ℝ)..σ, ((α - 1) * (α - 2) * (t - s) ^ (α - 3) / Gamma α) • g s‖ ≤
      M * ((1 - α) * (t - σ) ^ (α - 2) / Gamma α - (1 - α) * t ^ (α - 2) / Gamma α) := by
  have hG := Gamma_pos_of_pos hα0
  have hcont : ContinuousOn (fun s => (α - 1) * (α - 2) * (t - s) ^ (α - 3) / Gamma α)
      (uIcc 0 σ) := by
    rw [uIcc_of_le hσ0]
    intro s hs
    have hpos : 0 < t - s := by linarith [hs.2]
    have h1 : ContinuousAt (fun s : ℝ => t - s) s :=
      (continuous_const.sub continuous_id).continuousAt
    exact ((continuousAt_const.mul (h1.rpow_const (p := α - 3)
      (Or.inl hpos.ne'))).div_const (Gamma α)).continuousWithinAt
  have hderiv : ∀ s ∈ uIcc 0 σ, HasDerivAt (fun s => -((α - 1) * (t - s) ^ (α - 2) / Gamma α))
      ((α - 1) * (α - 2) * (t - s) ^ (α - 3) / Gamma α) s := by
    intro s hs
    rw [uIcc_of_le hσ0] at hs
    have := ((hasDerivAt_deriv_kernel_of_pos (α := α) (by linarith [hs.2] : 0 < t - s)).comp s
      ((hasDerivAt_id' s).const_sub t)).neg
    exact this.congr_deriv (by ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hcoef : ∀ s ∈ Ioc 0 σ, 0 ≤ (α - 1) * (α - 2) * (t - s) ^ (α - 3) / Gamma α := by
    intro s hs
    have hpos : 0 < t - s := by linarith [hs.2]
    exact div_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      (rpow_nonneg hpos.le _)) hG.le
  calc ‖∫ s in (0 : ℝ)..σ, ((α - 1) * (α - 2) * (t - s) ^ (α - 3) / Gamma α) • g s‖
      ≤ ∫ s in (0 : ℝ)..σ, (α - 1) * (α - 2) * (t - s) ^ (α - 3) / Gamma α * M := by
        apply intervalIntegral.norm_integral_le_of_norm_le hσ0
        · refine Eventually.of_forall (fun s hs => ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hcoef s hs)]
          exact mul_le_mul_of_nonneg_left (hgM s ⟨hs.1.le, hs.2⟩) (hcoef s hs)
        · exact hcont.intervalIntegrable.mul_const M
    _ = M * ((1 - α) * (t - σ) ^ (α - 2) / Gamma α - (1 - α) * t ^ (α - 2) / Gamma α) := by
        rw [intervalIntegral.integral_mul_const, hFTC]; simp; ring

/-- `τ ↦ ∫₀^σ K_α'(τ - s) g(s) ds` has derivative `∫₀^σ K_α''(t - s) g(s) ds` at `t > σ`. -/
theorem hasDerivAt_integral_deriv_kernel_smul {α σ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {g : ℝ → E} (hg : ContinuousOn g (Icc 0 σ)) (hσ0 : 0 ≤ σ) (hσt : σ < t) :
    HasDerivAt (fun τ => ∫ s in (0 : ℝ)..σ, ((α - 1) * (τ - s) ^ (α - 2) / Gamma α) • g s)
      (∫ s in (0 : ℝ)..σ, ((α - 1) * (α - 2) * (t - s) ^ (α - 3) / Gamma α) • g s) t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set ε := (t - σ) / 2 with hε
  have hεpos : 0 < ε := by linarith
  set N := Ioo (t - ε) (t + ε) with hN
  have hNmem : N ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hNσ : ∀ τ ∈ N, ε < τ - σ := fun τ hτ => by linarith [hτ.1]
  have hG := Gamma_pos_of_pos hα0
  have hcont : ∀ τ ∈ N, ContinuousOn (fun s => ((α - 1) * (τ - s) ^ (α - 2) / Gamma α) • g s)
      (uIcc 0 σ) := by
    intro τ hτ
    rw [uIcc_of_le hσ0]
    apply ContinuousOn.smul _ hg
    intro s hs
    have hpos : 0 < τ - s := by linarith [hNσ τ hτ, hs.2]
    have h1 : ContinuousAt (fun s : ℝ => τ - s) s :=
      (continuous_const.sub continuous_id).continuousAt
    exact ((continuousAt_const.mul (h1.rpow_const (p := α - 2)
      (Or.inl hpos.ne'))).div_const (Gamma α)).continuousWithinAt
  have hcont' : ContinuousOn
      (fun s => ((α - 1) * (α - 2) * (t - s) ^ (α - 3) / Gamma α) • g s) (uIcc 0 σ) := by
    rw [uIcc_of_le hσ0]
    apply ContinuousOn.smul _ hg
    intro s hs
    have hpos : 0 < t - s := by linarith [hs.2]
    have h1 : ContinuousAt (fun s : ℝ => t - s) s :=
      (continuous_const.sub continuous_id).continuousAt
    exact ((continuousAt_const.mul (h1.rpow_const (p := α - 3)
      (Or.inl hpos.ne'))).div_const (Gamma α)).continuousWithinAt
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun τ s => ((α - 1) * (τ - s) ^ (α - 2) / Gamma α) • g s)
    (F' := fun τ s => ((α - 1) * (α - 2) * (τ - s) ^ (α - 3) / Gamma α) • g s)
    (bound := fun _ => (1 - α) * (2 - α) * ε ^ (α - 3) / Gamma α * M)
    (x₀ := t) (a := 0) (b := σ) hNmem ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · filter_upwards [hNmem] with τ hτ
    exact (hcont τ hτ).intervalIntegrable.def'.aestronglyMeasurable
  · exact (hcont t (mem_of_mem_nhds hNmem)).intervalIntegrable
  · exact hcont'.intervalIntegrable.def'.aestronglyMeasurable
  · refine Eventually.of_forall (fun s hs τ hτ => ?_)
    rw [uIoc_of_le hσ0] at hs
    have hτs : ε < τ - s := by linarith [hNσ τ hτ, hs.2]
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |(α - 1) * (α - 2) * (τ - s) ^ (α - 3) / Gamma α| ≤
        (1 - α) * (2 - α) * ε ^ (α - 3) / Gamma α := by
      rw [abs_div, abs_of_pos hG, abs_mul, abs_mul, abs_of_neg (by linarith : α - 1 < 0),
        abs_of_neg (by linarith : α - 2 < 0), abs_of_pos (rpow_pos_of_pos (by linarith) _)]
      apply div_le_div_of_nonneg_right _ hG.le
      rw [neg_sub, neg_sub]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) (by linarith))
      exact rpow_le_rpow_of_nonpos hεpos hτs.le (by linarith)
    exact mul_le_mul h1 (hM s ⟨hs.1.le, hs.2⟩) (norm_nonneg _)
      (div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (rpow_nonneg hεpos.le _)) hG.le)
  · exact intervalIntegrable_const
  · refine Eventually.of_forall (fun s hs τ hτ => ?_)
    rw [uIoc_of_le hσ0] at hs
    have hτs : 0 < τ - s := by linarith [hNσ τ hτ, hs.2]
    have h := (hasDerivAt_deriv_kernel_of_pos (α := α) hτs).comp τ
      ((hasDerivAt_id τ).sub_const s)
    simpa using h.smul_const (g s)

section Split

variable [CompleteSpace E]

/-- Differentiation of the rescaled integral `Ψ_h(τ) = ∫₀¹ K_α(v) h(τ - (τ - σ) v) dv` at
`t > σ`, for `h` of class `C¹` on an open interval containing `[σ, t]`:
`Ψ_h'(t) = ∫₀¹ K_α(v) (1 - v) h'(t - (t - σ) v) dv`. -/
theorem hasDerivAt_integral_kernel_rescaled {α a b σ t : ℝ} (hα0 : 0 < α) {h : ℝ → E}
    (hh : ContDiffOn ℝ 1 h (Ioo a b)) (haσ : a < σ) (hσt : σ < t) (htb : t < b) :
    HasDerivAt (fun τ => ∫ v in (0 : ℝ)..1, kernel α v • h (τ - (τ - σ) * v))
      (∫ v in (0 : ℝ)..1, (kernel α v * (1 - v)) • deriv h (t - (t - σ) * v)) t := by
  set ε := min ((t - σ) / 2) ((b - t) / 2) with hε
  have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ (t - σ) / 2 := min_le_left _ _
  have hε2 : ε ≤ (b - t) / 2 := min_le_right _ _
  set N := Ioo (t - ε) (t + ε) with hN
  have hNmem : N ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hK : Icc σ (t + ε) ⊆ Ioo a b := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hhc : ContinuousOn h (Ioo a b) := hh.continuousOn
  have hdc : ContinuousOn (deriv h) (Ioo a b) :=
    hh.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hdiff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ h s := fun s hs =>
    (hh.differentiableOn one_ne_zero s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hdc.mono hK)
  have hmaps : ∀ τ ∈ N, ∀ v ∈ Icc (0 : ℝ) 1, τ - (τ - σ) * v ∈ Icc σ (t + ε) := by
    intro τ hτ v hv
    have h1 : σ < τ := by linarith [hτ.1]
    constructor <;> nlinarith [hv.1, hv.2, hτ.1, hτ.2]
  have hcont : ∀ τ ∈ N, ContinuousOn (fun v => h (τ - (τ - σ) * v)) (uIcc 0 1) := by
    intro τ hτ
    rw [uIcc_of_le zero_le_one]
    exact (hhc.mono hK).comp (by fun_prop) (hmaps τ hτ)
  have hint : ∀ τ ∈ N,
      IntervalIntegrable (fun v => kernel α v • h (τ - (τ - σ) * v)) volume 0 1 :=
    fun τ hτ => (intervalIntegrable_kernel_self hα0 0 1).smul_continuousOn (hcont τ hτ)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun τ v => kernel α v • h (τ - (τ - σ) * v))
    (F' := fun τ v => (kernel α v * (1 - v)) • deriv h (τ - (τ - σ) * v))
    (bound := fun v => kernel α v * B)
    (x₀ := t) (a := 0) (b := 1) hNmem ?_ (hint t (mem_of_mem_nhds hNmem)) ?_ ?_ ?_ ?_
  · exact key.2
  · filter_upwards [hNmem] with τ hτ
    exact (hint τ hτ).def'.aestronglyMeasurable
  · apply AEStronglyMeasurable.smul
    · have : Measurable (fun v : ℝ => kernel α v * (1 - v)) := by
        unfold kernel; fun_prop
      exact this.aestronglyMeasurable
    · exact ((stronglyMeasurable_deriv h).comp_measurable (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall (fun v hv τ hτ => ?_)
    rw [uIoc_of_le zero_le_one] at hv
    have hk := kernel_nonneg hα0 hv.1.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (by linarith [hv.2]))]
    calc kernel α v * (1 - v) * ‖deriv h (τ - (τ - σ) * v)‖ ≤ kernel α v * 1 * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hv.1]) hk)
            (hB _ (hmaps τ hτ v ⟨hv.1.le, hv.2⟩)) (norm_nonneg _) (by simpa using hk)
      _ = kernel α v * B := by ring
  · exact (intervalIntegrable_kernel_self hα0 0 1).mul_const _
  · refine Eventually.of_forall (fun v hv τ hτ => ?_)
    rw [uIoc_of_le zero_le_one] at hv
    have hs := hK (hmaps τ hτ v ⟨hv.1.le, hv.2⟩)
    have hin : HasDerivAt (fun τ : ℝ => τ - (τ - σ) * v) (1 - v) τ := by
      have := (hasDerivAt_id' τ).sub (((hasDerivAt_id' τ).sub_const σ).mul_const v)
      convert this using 1; ring
    have h' := ((hdiff _ hs).hasDerivAt.scomp τ hin).const_smul (kernel α v)
    exact h'.congr_deriv (by rw [smul_smul])

/-- Integration by parts relating the rescaled form of the derivative of
`∫_σ^t K_α(t - s) h(s) ds` (as in `hasDerivAt_integral_kernel_smul_split`) to the form of the
manuscript, `K_α(t - σ) h(σ) + ∫_σ^t K_α(t - s) h'(s) ds`, written after the substitution
`s = t - (t - σ) v`. -/
theorem rescaled_deriv_conversion {α σ t : ℝ} (hα0 : 0 < α) (hσt : σ < t) {h : ℝ → E}
    (hd : ∀ s ∈ Icc σ t, HasDerivAt h (deriv h s) s)
    (hdc : ContinuousOn (deriv h) (Icc σ t)) :
    (α * (t - σ) ^ (α - 1)) • (∫ v in (0 : ℝ)..1, kernel α v • h (t - (t - σ) * v)) +
        (t - σ) ^ α • (∫ v in (0 : ℝ)..1, (kernel α v * (1 - v)) • deriv h (t - (t - σ) * v)) =
      kernel α (t - σ) • h σ +
        (t - σ) ^ α • ∫ v in (0 : ℝ)..1, kernel α v • deriv h (t - (t - σ) * v) := by
  set c := t - σ with hc_def
  have hc : 0 < c := sub_pos.2 hσt
  have hmaps : ∀ v ∈ Icc (0 : ℝ) 1, t - c * v ∈ Icc σ t := fun v hv =>
    ⟨by nlinarith [hv.2], by nlinarith [hv.1]⟩
  have hhc : ContinuousOn h (Icc σ t) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hcont0 : ContinuousOn (fun v => h (t - c * v)) (Icc 0 1) :=
    hhc.comp (by fun_prop) hmaps
  have hcont1 : ContinuousOn (fun v => deriv h (t - c * v)) (Icc 0 1) :=
    hdc.comp (by fun_prop) hmaps
  -- `P(v) = v^α/Γ(α) = v K_α(v)`, a primitive of `α K_α`
  set P : ℝ → ℝ := fun v => v ^ α / Gamma α with hP_def
  have hPcont : Continuous P := (continuous_rpow_const hα0.le).div_const _
  have hφ : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun v => P v • h (t - c * v))
      ((α * kernel α v) • h (t - c * v) - (c * P v) • deriv h (t - c * v)) v := by
    intro v hv
    have hPd : HasDerivAt P (α * kernel α v) v := by
      have := (hasDerivAt_rpow_const (p := α) (Or.inl hv.1.ne')).div_const (Gamma α)
      convert this using 1; simp only [kernel]; ring
    have hin : HasDerivAt (fun v => t - c * v) (-c) v := by
      simpa using ((hasDerivAt_id v).const_mul c).const_sub t
    have hh' : HasDerivAt (fun v => h (t - c * v)) (-c • deriv h (t - c * v)) v :=
      (hd _ (hmaps v ⟨hv.1.le, hv.2.le⟩)).scomp v hin
    convert hPd.smul hh' using 1
    rw [smul_smul, sub_eq_add_neg, add_comm, ← neg_smul]
    congr 2; ring
  have hint1 : IntervalIntegrable (fun v => (α * kernel α v) • h (t - c * v)) volume 0 1 :=
    ((intervalIntegrable_kernel_self hα0 0 1).const_mul α).smul_continuousOn
      (by rw [uIcc_of_le zero_le_one]; exact hcont0)
  have hint2 : IntervalIntegrable (fun v => (c * P v) • deriv h (t - c * v)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (continuous_const.mul hPcont).continuousOn.smul hcont1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hPcont.continuousOn.smul hcont0) hφ (hint1.sub hint2)
  have hP1 : P 1 = (Gamma α)⁻¹ := by simp [hP_def]
  have hP0 : P 0 = 0 := by simp [hP_def, zero_rpow hα0.ne']
  simp only [Pi.smul_apply'] at hFTC
  rw [intervalIntegral.integral_sub hint1 hint2, hP1, hP0, zero_smul, sub_zero] at hFTC
  simp only [← smul_smul, intervalIntegral.integral_smul] at hFTC
  have hσ' : t - c * 1 = σ := by rw [mul_one, hc_def]; ring
  rw [hσ'] at hFTC
  have hintK : IntervalIntegrable (fun v => kernel α v • deriv h (t - c * v)) volume 0 1 :=
    (intervalIntegrable_kernel_self hα0 0 1).smul_continuousOn
      (by rw [uIcc_of_le zero_le_one]; exact hcont1)
  have hintP : IntervalIntegrable (fun v => P v • deriv h (t - c * v)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hPcont.continuousOn.smul hcont1
  have hIw : ∫ v in (0 : ℝ)..1, (kernel α v * (1 - v)) • deriv h (t - c * v) =
      (∫ v in (0 : ℝ)..1, kernel α v • deriv h (t - c * v)) -
        ∫ v in (0 : ℝ)..1, P v • deriv h (t - c * v) := by
    rw [← intervalIntegral.integral_sub hintK hintP]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    simp only
    rw [← sub_smul]
    congr 1
    rcases hv.1.eq_or_lt with h0 | hpos
    · subst h0; simp [hP_def, zero_rpow hα0.ne']
    · simp only [hP_def, kernel]; rw [rpow_sub_one hpos.ne']; field_simp
  rw [hIw]
  have e1 : c ^ α = c ^ (α - 1) * c := by rw [rpow_sub_one hc.ne']; field_simp
  have e2 : kernel α c = c ^ (α - 1) * (Gamma α)⁻¹ := by simp [kernel, div_eq_mul_inv]
  rw [e2, mul_smul (c ^ (α - 1)) (Gamma α)⁻¹ (h σ), ← hFTC, e1]
  module

/-- **The identity for `u''`.** Let `u(τ) = u₀ + ∫₀^τ K_α(τ - s) g(s) ds` on `[0, T]`, where
`g` is continuous on `[0, T]`, `C²` on `(0, T)` and `‖g'(s)‖ ≤ B s^{α-1}` there. For
`0 < σ < t < T`, `u'` is differentiable at `t` with
`u''(t) = ∫₀^σ K_α''(t - s) g(s) ds + K_α'(t - σ) g(σ) + K_α(t - σ) g'(σ)
  + (t - σ)^α ∫₀¹ K_α(v) g''(t - (t - σ) v) dv`.
The last term is `∫₀^{t-σ} K_α(s) g''(t - s) ds` after the substitution `s = (t - σ) v`, so this
is the identity displayed after Lemma 2.3 of the manuscript. -/
theorem hasDerivAt_deriv_volterra_split {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {g u : ℝ → E}
    {u0 : E} {B : ℝ} (hgc : ContinuousOn g (Icc 0 T)) (hg2 : ContDiffOn ℝ 2 g (Ioo 0 T))
    (hgB : ∀ s ∈ Ioo 0 T, ‖deriv g s‖ ≤ B * s ^ (α - 1))
    (hu : ∀ τ ∈ Icc 0 T, u τ = u0 + ∫ s in (0 : ℝ)..τ, kernel α (τ - s) • g s)
    {t σ : ℝ} (htT : t < T) (hσ0 : 0 < σ) (hσt : σ < t) :
    HasDerivAt (deriv u)
      ((∫ s in (0 : ℝ)..σ, ((α - 1) * (α - 2) * (t - s) ^ (α - 3) / Gamma α) • g s) +
        ((α - 1) * (t - σ) ^ (α - 2) / Gamma α) • g σ + kernel α (t - σ) • deriv g σ +
        (t - σ) ^ α • ∫ v in (0 : ℝ)..1, kernel α v • deriv (deriv g) (t - (t - σ) * v)) t := by
  have hgd : ∀ s ∈ Ioo 0 T, HasDerivAt g (deriv g s) s := fun s hs =>
    ((hg2.differentiableOn (by norm_num) s hs).differentiableAt
      (isOpen_Ioo.mem_nhds hs)).hasDerivAt
  have hg1 : ContDiffOn ℝ 1 (deriv g) (Ioo 0 T) :=
    hg2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hgdd : ∀ s ∈ Ioo 0 T, HasDerivAt (deriv g) (deriv (deriv g) s) s := fun s hs =>
    ((hg1.differentiableOn one_ne_zero s hs).differentiableAt
      (isOpen_Ioo.mem_nhds hs)).hasDerivAt
  have hdgc : ContinuousOn (deriv g) (Ioo 0 T) := hg1.continuousOn
  have hddgc : ContinuousOn (deriv (deriv g)) (Ioo 0 T) :=
    hg1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  set ε := min ((t - σ) / 2) ((T - t) / 2) with hε
  have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ (t - σ) / 2 := min_le_left _ _
  have hε2 : ε ≤ (T - t) / 2 := min_le_right _ _
  set N := Ioo (t - ε) (t + ε) with hN
  have hNmem : N ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hNσ : ∀ τ ∈ N, σ < τ := fun τ hτ => by linarith [hτ.1]
  have hNT : ∀ τ ∈ N, τ < T := fun τ hτ => by linarith [hτ.2]
  have hsub : ∀ τ ∈ N, Icc σ τ ⊆ Ioo 0 T := fun τ hτ s hs =>
    ⟨hσ0.trans_le hs.1, hs.2.trans_lt (hNT τ hτ)⟩
  -- the formula (2.3) for `u'` near `t`, with `σ` fixed
  have hu' : ∀ τ ∈ N, deriv u τ =
      (∫ s in (0 : ℝ)..σ, ((α - 1) * (τ - s) ^ (α - 2) / Gamma α) • g s) +
        (kernel α (τ - σ) • g σ +
          (τ - σ) ^ α • ∫ v in (0 : ℝ)..1, kernel α v • deriv g (τ - (τ - σ) * v)) := by
    intro τ hτ
    have hD := hasDerivAt_integral_kernel_smul_split hα0 hα1 hgc
      (fun s hs => (hgd s hs).differentiableAt) hgB (hNT τ hτ) hσ0.le (hNσ τ hτ)
    have hDu := (hD.const_add u0).congr_of_eventuallyEq (f₁ := u) (by
      filter_upwards [Ioo_mem_nhds (hσ0.trans (hNσ τ hτ)) (hNT τ hτ)] with r hr
      exact hu r ⟨hr.1.le, hr.2.le⟩)
    rw [hDu.deriv]
    congr 1
    exact rescaled_deriv_conversion hα0 (hNσ τ hτ) (fun s hs => hgd s (hsub τ hτ hs))
      (hdgc.mono (hsub τ hτ))
  -- the derivatives of the three terms at `t`
  have hA := hasDerivAt_integral_deriv_kernel_smul hα0 hα1
    (hgc.mono (Icc_subset_Icc le_rfl (by linarith))) hσ0.le hσt
  have hKt : HasDerivAt (fun τ => kernel α (τ - σ) • g σ)
      (((α - 1) * (t - σ) ^ (α - 2) / Gamma α) • g σ) t := by
    have := (hasDerivAt_kernel_of_pos (α := α) (sub_pos.2 hσt)).comp t
      ((hasDerivAt_id t).sub_const σ)
    simpa using this.smul_const (g σ)
  have hpow : HasDerivAt (fun τ => (τ - σ) ^ α) (α * (t - σ) ^ (α - 1)) t := by
    have := ((hasDerivAt_id t).sub_const σ).rpow_const (p := α) (Or.inl (sub_pos.2 hσt).ne')
    simpa using this
  have hΨ := hasDerivAt_integral_kernel_rescaled hα0 hg1 hσ0 hσt htT
  have hsum := hA.add (hKt.add (hpow.smul hΨ))
  have hsubt : Icc σ t ⊆ Ioo 0 T := fun s hs => ⟨hσ0.trans_le hs.1, hs.2.trans_lt htT⟩
  have hconv := rescaled_deriv_conversion hα0 hσt (h := deriv g)
    (fun s hs => hgdd s (hsubt hs)) (hddgc.mono hsubt)
  have heq : deriv u =ᶠ[𝓝 t] fun τ =>
      (∫ s in (0 : ℝ)..σ, ((α - 1) * (τ - s) ^ (α - 2) / Gamma α) • g s) +
        (kernel α (τ - σ) • g σ +
          (τ - σ) ^ α • ∫ v in (0 : ℝ)..1, kernel α v • deriv g (τ - (τ - σ) * v)) := by
    filter_upwards [hNmem] with τ hτ
    exact hu' τ hτ
  refine (hsum.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← sub_eq_zero]
  have h2 := sub_eq_zero.2 hconv
  rw [← h2]
  abel

end Split

/-! ### The estimate (2.6) -/

/-- The scaling step of (2.6): multiplying the sum of the four bounds for `u''(t)` by
`t^{2-α}`, with `σ = (1 - θ) t`, gives the right-hand side of (2.6) at `T = t` plus the term
`θ^α/Γ(α+1) F_u M₂ (1 - θ)^{α-2} t^α`. -/
theorem scaled_second_deriv_bound_eq {α θ t F0 Fu Ft Fuu Fut Ftt M1 M2 : ℝ} (hα0 : 0 < α)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ht : 0 < t) :
    t ^ (2 - α) * (2 * ((1 - α) * (θ * t) ^ (α - 2) / Gamma α * F0) +
      kernel α (θ * t) * (Ft + Fu * (M1 * ((1 - θ) * t) ^ (α - 1))) +
      (θ * t) ^ α * (kernelInt α 1 * (Ftt + 2 * Fut * (M1 * ((1 - θ) * t) ^ (α - 1)) +
        Fuu * (M1 * ((1 - θ) * t) ^ (α - 1)) ^ 2 + Fu * (M2 * ((1 - θ) * t) ^ (α - 2))))) =
    2 * (1 - α) * θ ^ (α - 2) / Gamma α * F0 +
      θ ^ (α - 1) / Gamma α * (t * Ft + Fu * M1 * (1 - θ) ^ (α - 1) * t ^ α) +
      θ ^ α / Gamma (α + 1) * (t ^ 2 * Ftt + 2 * Fut * M1 * (1 - θ) ^ (α - 1) * t ^ (α + 1)) +
      θ ^ α / Gamma (α + 1) * (Fuu * M1 ^ 2 * (1 - θ) ^ (2 * α - 2) * t ^ (2 * α)) +
      θ ^ α / Gamma (α + 1) * (Fu * M2 * (1 - θ) ^ (α - 2) * t ^ α) := by
  have hq : 0 < 1 - θ := by linarith
  have htα := rpow_pos_of_pos ht α
  have hG := Gamma_pos_of_pos hα0
  have hG1 := Gamma_pos_of_pos (by linarith : 0 < α + 1)
  have e1 : t ^ (α - 1) = t ^ α / t := rpow_sub_one ht.ne' α
  have e2 : t ^ (α - 2) = t ^ α / t ^ 2 := by rw [rpow_sub ht, rpow_two]
  have e3 : t ^ (2 - α) = t ^ 2 / t ^ α := by rw [rpow_sub ht, rpow_two]
  have e4 : t ^ (α + 1) = t ^ α * t := by rw [rpow_add ht, rpow_one]
  have e5 : t ^ (2 * α) = (t ^ α) ^ 2 := by rw [mul_comm, rpow_mul ht.le, rpow_two]
  have e6 : (1 - θ) ^ (2 * α - 2) = ((1 - θ) ^ (α - 1)) ^ 2 := by
    rw [← rpow_two, ← rpow_mul hq.le]; congr 1; ring
  simp only [kernel, kernelInt, one_rpow, mul_rpow hθ0.le ht.le, mul_rpow hq.le ht.le, e1, e2, e3,
    e4, e5, e6]
  field_simp
  ring

section Estimate

variable [FiniteDimensional ℝ E]

/-- **Pointwise form of (2.6).** Let `f` be `C²` near the graph of `u`, and let `u` solve the
Volterra equation and satisfy (Sol_2). Let `F₀, F_u, F_t, F_uu, F_ut, F_tt` bound `f` and its
partial derivatives on the graph, and let `‖u'(s)‖ ≤ M₁ s^{α-1}` and `‖u''(s)‖ ≤ M₂ s^{α-2}` on
`(0, T)`. Then for each `0 < θ < 1` and `0 < t < T`, splitting at `σ = (1 - θ) t` gives
`t^{2-α} ‖u''(t)‖ ≤ ` the right-hand side of (2.6) with `T` replaced by `t`, plus
`θ^α/Γ(α+1) F_u M₂ (1 - θ)^{α-2} t^α`. -/
theorem pointwise_second_deriv_estimate {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} (hu : IsVolterraSolution α T f u0 u)
    (hf : C2NearGraph T f u) (hsol : SolutionRegularity 2 α T u)
    {F0 Fu Ft Fuu Fut Ftt M1 M2 θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hF0 : ∀ t ∈ Icc 0 T, ‖f (u t) t‖ ≤ F0)
    (hFu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => f x t) (u t)‖ ≤ Fu)
    (hFt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => f (u t) s) t‖ ≤ Ft)
    (hFuu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => fderiv ℝ (fun y => f y t) x) (u t)‖ ≤ Fuu)
    (hFut : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => deriv (fun s => f x s) t) (u t)‖ ≤ Fut)
    (hFtt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => deriv (fun r => f (u t) r) s) t‖ ≤ Ftt)
    (hM1 : ∀ s ∈ Ioo 0 T, ‖deriv u s‖ ≤ M1 * s ^ (α - 1))
    (hM2 : ∀ s ∈ Ioo 0 T, ‖deriv (deriv u) s‖ ≤ M2 * s ^ (α - 2))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    t ^ (2 - α) * ‖deriv (deriv u) t‖ ≤
      2 * (1 - α) * θ ^ (α - 2) / Gamma α * F0 +
      θ ^ (α - 1) / Gamma α * (t * Ft + Fu * M1 * (1 - θ) ^ (α - 1) * t ^ α) +
      θ ^ α / Gamma (α + 1) * (t ^ 2 * Ftt + 2 * Fut * M1 * (1 - θ) ^ (α - 1) * t ^ (α + 1)) +
      θ ^ α / Gamma (α + 1) * (Fuu * M1 ^ 2 * (1 - θ) ^ (2 * α - 2) * t ^ (2 * α)) +
      θ ^ α / Gamma (α + 1) * (Fu * M2 * (1 - θ) ^ (α - 2) * t ^ α) := by
  obtain ⟨ht0, htT⟩ := ht
  have hsol1 := solutionRegularity_mono (by norm_num : 1 ≤ 2) hsol
  obtain ⟨-, B, -, -, -, hgn, hgB⟩ := forcing_deriv_bounds hα1 hT hf.c1NearGraph hsol1 hFu hFt
  set g : ℝ → E := fun s => f (u s) s with hg_def
  have hgc : ContinuousOn g (Icc 0 T) := hu.2.1
  have hg2 : ContDiffOn ℝ 2 g (Ioo 0 T) := forcing_contDiffOn_two hf hsol
  have hg'' := forcing_second_deriv_bound hf hsol hFu hFuu hFut hFtt
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hF00 : 0 ≤ F0 := (norm_nonneg _).trans (hF0 0 hT0)
  have hFu0 : 0 ≤ Fu := (norm_nonneg _).trans (hFu 0 hT0)
  have hM10 : 0 ≤ M1 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM1 t ⟨ht0, htT⟩))
    (rpow_pos_of_pos ht0 _)
  have hM20 : 0 ≤ M2 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM2 t ⟨ht0, htT⟩))
    (rpow_pos_of_pos ht0 _)
  have hG := Gamma_pos_of_pos hα0
  have hθt : 0 < θ * t := mul_pos hθ0 ht0
  -- the split at `σ = (1 - θ) t`
  have hq : 0 < 1 - θ := by linarith
  set σ := (1 - θ) * t with hσ
  have hσ0 : 0 < σ := mul_pos hq ht0
  have hσt : σ < t := by nlinarith
  have htσ : t - σ = θ * t := by ring
  have hσmem : σ ∈ Ioo 0 T := ⟨hσ0, hσt.trans htT⟩
  have hD := hasDerivAt_deriv_volterra_split hα0 hα1 hgc hg2 hgB (fun τ hτ => hu.2.2 τ hτ) htT
    hσ0 hσt
  rw [hD.deriv, htσ]
  -- the two terms with `g`, the boundary term with `g'` and the integral with `g''`
  have h1 : ‖∫ s in (0 : ℝ)..σ, ((α - 1) * (α - 2) * (t - s) ^ (α - 3) / Gamma α) • g s‖ ≤
      F0 * ((1 - α) * (θ * t) ^ (α - 2) / Gamma α - (1 - α) * t ^ (α - 2) / Gamma α) := by
    have := norm_integral_second_deriv_kernel_smul_le hα0 hα1 (g := g) (M := F0) hσ0.le hσt
      (fun s hs => hF0 s ⟨hs.1, hs.2.trans (hσt.le.trans htT.le)⟩)
    rwa [htσ] at this
  have h2 : ‖((α - 1) * (θ * t) ^ (α - 2) / Gamma α) • g σ‖ ≤
      (1 - α) * (θ * t) ^ (α - 2) / Gamma α * F0 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_neg (by linarith : α - 1 < 0),
      abs_of_pos (rpow_pos_of_pos hθt _), abs_of_pos hG, neg_sub]
    exact mul_le_mul_of_nonneg_left (hF0 σ ⟨hσ0.le, hσt.le.trans htT.le⟩)
      (div_nonneg (mul_nonneg (by linarith) (rpow_nonneg hθt.le _)) hG.le)
  have h3 : ‖kernel α (θ * t) • deriv g σ‖ ≤
      kernel α (θ * t) * (Ft + Fu * (M1 * σ ^ (α - 1))) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hα0 hθt.le)]
    apply mul_le_mul_of_nonneg_left _ (kernel_nonneg hα0 hθt.le)
    calc ‖deriv g σ‖ ≤ Fu * ‖deriv u σ‖ + Ft := hgn σ hσmem
      _ ≤ Fu * (M1 * σ ^ (α - 1)) + Ft := by gcongr; exact hM1 σ hσmem
      _ = Ft + Fu * (M1 * σ ^ (α - 1)) := by ring
  set G := Ftt + 2 * Fut * (M1 * σ ^ (α - 1)) + Fuu * (M1 * σ ^ (α - 1)) ^ 2 +
    Fu * (M2 * σ ^ (α - 2)) with hGdef
  have hgG : ∀ s ∈ Ico σ t, ‖deriv (deriv g) s‖ ≤ G := by
    intro s hs
    have hs0 : 0 < s := hσ0.trans_le hs.1
    have hsT : s ∈ Ioo 0 T := ⟨hs0, hs.2.trans htT⟩
    have hp1 : s ^ (α - 1) ≤ σ ^ (α - 1) := rpow_le_rpow_of_nonpos hσ0 hs.1 (by linarith)
    have hp2 : s ^ (α - 2) ≤ σ ^ (α - 2) := rpow_le_rpow_of_nonpos hσ0 hs.1 (by linarith)
    have hu1 : ‖deriv u s‖ ≤ M1 * σ ^ (α - 1) :=
      (hM1 s hsT).trans (mul_le_mul_of_nonneg_left hp1 hM10)
    have hu2 : ‖deriv (deriv u) s‖ ≤ M2 * σ ^ (α - 2) :=
      (hM2 s hsT).trans (mul_le_mul_of_nonneg_left hp2 hM20)
    have hFut0 : 0 ≤ Fut := (norm_nonneg _).trans (hFut 0 hT0)
    have hFuu0 : 0 ≤ Fuu := (norm_nonneg _).trans (hFuu 0 hT0)
    calc ‖deriv (deriv g) s‖ ≤ Ftt + 2 * Fut * ‖deriv u s‖ + Fuu * ‖deriv u s‖ ^ 2 +
          Fu * ‖deriv (deriv u) s‖ := hg'' s hsT
      _ ≤ G := by rw [hGdef]; gcongr
  have h4 : ‖(θ * t) ^ α • ∫ v in (0 : ℝ)..1, kernel α v • deriv (deriv g) (t - θ * t * v)‖ ≤
      (θ * t) ^ α * (kernelInt α 1 * G) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hθt.le _)]
    apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hθt.le _)
    apply norm_integral_le_kernelInt_one_mul hα0
    refine Eventually.of_forall (fun v hv => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hα0 hv.1.le)]
    apply mul_le_mul_of_nonneg_left _ (kernel_nonneg hα0 hv.1.le)
    apply hgG
    constructor
    · nlinarith [hv.2]
    · nlinarith [hv.1]
  -- adding up, dropping `-|K_α'(t)| F₀ ≤ 0`, and multiplying by `t^{2-α}`
  have hdrop : 0 ≤ F0 * ((1 - α) * t ^ (α - 2) / Gamma α) :=
    mul_nonneg hF00 (div_nonneg (mul_nonneg (by linarith) (rpow_nonneg ht0.le _)) hG.le)
  have n1 := norm_add_le ((∫ s in (0 : ℝ)..σ, ((α - 1) * (α - 2) * (t - s) ^ (α - 3) / Gamma α) •
    g s) + ((α - 1) * (θ * t) ^ (α - 2) / Gamma α) • g σ + kernel α (θ * t) • deriv g σ)
    ((θ * t) ^ α • ∫ v in (0 : ℝ)..1, kernel α v • deriv (deriv g) (t - θ * t * v))
  have n2 := norm_add_le ((∫ s in (0 : ℝ)..σ, ((α - 1) * (α - 2) * (t - s) ^ (α - 3) / Gamma α) •
    g s) + ((α - 1) * (θ * t) ^ (α - 2) / Gamma α) • g σ) (kernel α (θ * t) • deriv g σ)
  have n3 := norm_add_le (∫ s in (0 : ℝ)..σ, ((α - 1) * (α - 2) * (t - s) ^ (α - 3) / Gamma α) •
    g s) (((α - 1) * (θ * t) ^ (α - 2) / Gamma α) • g σ)
  rw [← scaled_second_deriv_bound_eq (F0 := F0) (M2 := M2) hα0 hθ0 hθ1 ht0]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg ht0.le _)
  nlinarith

/-- **Inequality (2.6)**, with `M₁` replaced by any constant `M` such that
`‖u'(s)‖ ≤ M s^{α-1}` on `(0, T)`. Let `f` be `C²` near the graph of `u`, and let `u` solve the
Volterra equation and satisfy (Sol_2). Let `F₀, F_u, F_t, F_uu, F_ut, F_tt` bound `|f|`,
`‖∂f/∂u‖`, `|∂f/∂t|`, `‖∂²f/∂u²‖`, `‖∂²f/∂u∂t‖` and `|∂²f/∂t²|` on the graph of `u`. Then for
each `0 < θ < 1`, with `q = 1 - θ`,
`(1 - F_u ω_T(θ)) M₂ ≤ 2(1-α)θ^{α-2}/Γ(α) F₀ + θ^{α-1}/Γ(α) (T F_t + F_u M q^{α-1} T^α)
  + θ^α/Γ(α+1) (T² F_tt + 2 F_ut M q^{α-1} T^{α+1}) + θ^α/Γ(α+1) F_uu M² q^{2α-2} T^{2α}`. -/
theorem second_derivative_estimate_of_le {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} (hu : IsVolterraSolution α T f u0 u)
    (hf : C2NearGraph T f u) (hsol : SolutionRegularity 2 α T u)
    {F0 Fu Ft Fuu Fut Ftt M1 θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hF0 : ∀ t ∈ Icc 0 T, ‖f (u t) t‖ ≤ F0)
    (hFu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => f x t) (u t)‖ ≤ Fu)
    (hFt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => f (u t) s) t‖ ≤ Ft)
    (hFuu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => fderiv ℝ (fun y => f y t) x) (u t)‖ ≤ Fuu)
    (hFut : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => deriv (fun s => f x s) t) (u t)‖ ≤ Fut)
    (hFtt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => deriv (fun r => f (u t) r) s) t‖ ≤ Ftt)
    (hM1 : ∀ s ∈ Ioo 0 T, ‖deriv u s‖ ≤ M1 * s ^ (α - 1)) :
    (1 - Fu * omegaCoeff α T θ) * secondWeightedNorm α T u ≤
      2 * (1 - α) * θ ^ (α - 2) / Gamma α * F0 +
      θ ^ (α - 1) / Gamma α * (T * Ft + Fu * M1 * (1 - θ) ^ (α - 1) * T ^ α) +
      θ ^ α / Gamma (α + 1) * (T ^ 2 * Ftt + 2 * Fut * M1 * (1 - θ) ^ (α - 1) * T ^ (α + 1)) +
      θ ^ α / Gamma (α + 1) * (Fuu * M1 ^ 2 * (1 - θ) ^ (2 * α - 2) * T ^ (2 * α)) := by
  obtain ⟨hbdd, hM20, hM2⟩ := norm_deriv_deriv_le_secondWeightedNorm hT hsol
  set M2 := secondWeightedNorm α T u with hM2def
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hFu0 : 0 ≤ Fu := (norm_nonneg _).trans (hFu 0 hT0)
  have hFt0 : 0 ≤ Ft := (norm_nonneg _).trans (hFt 0 hT0)
  have hFuu0 : 0 ≤ Fuu := (norm_nonneg _).trans (hFuu 0 hT0)
  have hFut0 : 0 ≤ Fut := (norm_nonneg _).trans (hFut 0 hT0)
  have hFtt0 : 0 ≤ Ftt := (norm_nonneg _).trans (hFtt 0 hT0)
  have hhalf : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hM10 : 0 ≤ M1 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM1 _ hhalf))
    (rpow_pos_of_pos hhalf.1 _)
  have hq : 0 < 1 - θ := by linarith
  have hG := Gamma_pos_of_pos hα0
  have hG1 := Gamma_pos_of_pos (by linarith : 0 < α + 1)
  have hω : omegaCoeff α T θ = θ ^ α / Gamma (α + 1) * T ^ α * (1 - θ) ^ (α - 2) := by
    simp only [omegaCoeff, kernelInt]; rw [mul_rpow hθ0.le hT.le]; ring
  -- the pointwise bound, with `t` replaced by `T`
  have hpt : ∀ t ∈ Ioo 0 T, t ^ (2 - α) * ‖deriv (deriv u) t‖ ≤
      2 * (1 - α) * θ ^ (α - 2) / Gamma α * F0 +
      θ ^ (α - 1) / Gamma α * (T * Ft + Fu * M1 * (1 - θ) ^ (α - 1) * T ^ α) +
      θ ^ α / Gamma (α + 1) * (T ^ 2 * Ftt + 2 * Fut * M1 * (1 - θ) ^ (α - 1) * T ^ (α + 1)) +
      θ ^ α / Gamma (α + 1) * (Fuu * M1 ^ 2 * (1 - θ) ^ (2 * α - 2) * T ^ (2 * α)) +
      Fu * omegaCoeff α T θ * M2 := by
    intro t ht
    refine (pointwise_second_deriv_estimate hα0 hα1 hT hu hf hsol hθ0 hθ1 hF0 hFu hFt hFuu hFut
      hFtt hM1 hM2 ht).trans ?_
    have htT : t ≤ T := ht.2.le
    have p1 : t ^ α ≤ T ^ α := rpow_le_rpow ht.1.le htT hα0.le
    have p2 : t ^ (α + 1) ≤ T ^ (α + 1) := rpow_le_rpow ht.1.le htT (by linarith)
    have p3 : t ^ (2 * α) ≤ T ^ (2 * α) := rpow_le_rpow ht.1.le htT (by linarith)
    have p4 : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht.1.le htT 2
    have c1 : 0 ≤ θ ^ (α - 1) / Gamma α := by positivity
    have c2 : 0 ≤ θ ^ α / Gamma (α + 1) := by positivity
    have k1 : θ ^ (α - 1) / Gamma α * (t * Ft + Fu * M1 * (1 - θ) ^ (α - 1) * t ^ α) ≤
        θ ^ (α - 1) / Gamma α * (T * Ft + Fu * M1 * (1 - θ) ^ (α - 1) * T ^ α) := by
      apply mul_le_mul_of_nonneg_left _ c1
      gcongr
    have k2 : θ ^ α / Gamma (α + 1) *
        (t ^ 2 * Ftt + 2 * Fut * M1 * (1 - θ) ^ (α - 1) * t ^ (α + 1)) ≤
        θ ^ α / Gamma (α + 1) *
          (T ^ 2 * Ftt + 2 * Fut * M1 * (1 - θ) ^ (α - 1) * T ^ (α + 1)) := by
      apply mul_le_mul_of_nonneg_left _ c2
      gcongr
    have k3 : θ ^ α / Gamma (α + 1) * (Fuu * M1 ^ 2 * (1 - θ) ^ (2 * α - 2) * t ^ (2 * α)) ≤
        θ ^ α / Gamma (α + 1) * (Fuu * M1 ^ 2 * (1 - θ) ^ (2 * α - 2) * T ^ (2 * α)) := by
      apply mul_le_mul_of_nonneg_left _ c2
      gcongr
    have k4 : θ ^ α / Gamma (α + 1) * (Fu * M2 * (1 - θ) ^ (α - 2) * t ^ α) ≤
        Fu * omegaCoeff α T θ * M2 := by
      rw [hω]
      calc θ ^ α / Gamma (α + 1) * (Fu * M2 * (1 - θ) ^ (α - 2) * t ^ α)
          ≤ θ ^ α / Gamma (α + 1) * (Fu * M2 * (1 - θ) ^ (α - 2) * T ^ α) := by
            apply mul_le_mul_of_nonneg_left _ c2
            gcongr
        _ = Fu * (θ ^ α / Gamma (α + 1) * T ^ α * (1 - θ) ^ (α - 2)) * M2 := by ring
    linarith
  -- the supremum over `0 < t < T`
  have hhalf' : ((fun t => t ^ (2 - α) * ‖deriv (deriv u) t‖) '' Ioo 0 T).Nonempty :=
    ⟨_, mem_image_of_mem _ hhalf⟩
  have hsup : M2 ≤ 2 * (1 - α) * θ ^ (α - 2) / Gamma α * F0 +
      θ ^ (α - 1) / Gamma α * (T * Ft + Fu * M1 * (1 - θ) ^ (α - 1) * T ^ α) +
      θ ^ α / Gamma (α + 1) * (T ^ 2 * Ftt + 2 * Fut * M1 * (1 - θ) ^ (α - 1) * T ^ (α + 1)) +
      θ ^ α / Gamma (α + 1) * (Fuu * M1 ^ 2 * (1 - θ) ^ (2 * α - 2) * T ^ (2 * α)) +
      Fu * omegaCoeff α T θ * M2 :=
    csSup_le hhalf' (by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht)
  linarith

/-- **Inequality (2.6)** as stated in the manuscript: for each `0 < θ < 1`,
`(1 - F_u ω_T(θ)) M₂ ≤ 2(1-α)θ^{α-2}/Γ(α) F₀ + θ^{α-1}/Γ(α) (T F_t + F_u M₁ q^{α-1} T^α)
  + θ^α/Γ(α+1) (T² F_tt + 2 F_ut M₁ q^{α-1} T^{α+1}) + θ^α/Γ(α+1) F_uu M₁² q^{2α-2} T^{2α}`,
where `q = 1 - θ`, `M₁ = sup_{0<t<T} t^{1-α} ‖u'(t)‖` and `M₂ = sup_{0<t<T} t^{2-α} ‖u''(t)‖`,
and `F₀, F_u, F_t, F_uu, F_ut, F_tt` bound `|f|`, `‖∂f/∂u‖`, `|∂f/∂t|`, `‖∂²f/∂u²‖`,
`‖∂²f/∂u∂t‖` and `|∂²f/∂t²|` on the graph of `u`. -/
theorem second_derivative_estimate {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} (hu : IsVolterraSolution α T f u0 u)
    (hf : C2NearGraph T f u) (hsol : SolutionRegularity 2 α T u)
    {F0 Fu Ft Fuu Fut Ftt θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hF0 : ∀ t ∈ Icc 0 T, ‖f (u t) t‖ ≤ F0)
    (hFu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => f x t) (u t)‖ ≤ Fu)
    (hFt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => f (u t) s) t‖ ≤ Ft)
    (hFuu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => fderiv ℝ (fun y => f y t) x) (u t)‖ ≤ Fuu)
    (hFut : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => deriv (fun s => f x s) t) (u t)‖ ≤ Fut)
    (hFtt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => deriv (fun r => f (u t) r) s) t‖ ≤ Ftt) :
    (1 - Fu * omegaCoeff α T θ) * secondWeightedNorm α T u ≤
      2 * (1 - α) * θ ^ (α - 2) / Gamma α * F0 +
      θ ^ (α - 1) / Gamma α *
        (T * Ft + Fu * firstWeightedNorm α T u * (1 - θ) ^ (α - 1) * T ^ α) +
      θ ^ α / Gamma (α + 1) *
        (T ^ 2 * Ftt + 2 * Fut * firstWeightedNorm α T u * (1 - θ) ^ (α - 1) * T ^ (α + 1)) +
      θ ^ α / Gamma (α + 1) *
        (Fuu * firstWeightedNorm α T u ^ 2 * (1 - θ) ^ (2 * α - 2) * T ^ (2 * α)) :=
  second_derivative_estimate_of_le hα0 hα1 hT hu hf hsol hθ0 hθ1 hF0 hFu hFt hFuu hFut hFtt
    (norm_deriv_le_firstWeightedNorm hT (solutionRegularity_mono (by norm_num) hsol)).2

/-- **The consequence of (2.6).** If `θ` is chosen with `F_u ω_T(θ) < 1` (possible by
`exists_omegaCoeff_lt`), then `M₂ ≤ C₂` and `‖u''(t)‖ ≤ C₂ t^{α-2}` for `0 < t < T`, where `C₂`
is the right-hand side of (2.6) divided by `1 - F_u ω_T(θ)`. Here `M₁` may be any constant with
`‖u'(s)‖ ≤ M₁ s^{α-1}` on `(0, T)`, such as `firstWeightedNorm α T u` or the bound of
Lemma 2.3. -/
theorem second_derivative_bound {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} (hu : IsVolterraSolution α T f u0 u)
    (hf : C2NearGraph T f u) (hsol : SolutionRegularity 2 α T u)
    {F0 Fu Ft Fuu Fut Ftt M1 θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hF0 : ∀ t ∈ Icc 0 T, ‖f (u t) t‖ ≤ F0)
    (hFu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => f x t) (u t)‖ ≤ Fu)
    (hFt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => f (u t) s) t‖ ≤ Ft)
    (hFuu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => fderiv ℝ (fun y => f y t) x) (u t)‖ ≤ Fuu)
    (hFut : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => deriv (fun s => f x s) t) (u t)‖ ≤ Fut)
    (hFtt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => deriv (fun r => f (u t) r) s) t‖ ≤ Ftt)
    (hM1 : ∀ s ∈ Ioo 0 T, ‖deriv u s‖ ≤ M1 * s ^ (α - 1))
    (hκ : Fu * omegaCoeff α T θ < 1) :
    secondWeightedNorm α T u ≤
        (2 * (1 - α) * θ ^ (α - 2) / Gamma α * F0 +
          θ ^ (α - 1) / Gamma α * (T * Ft + Fu * M1 * (1 - θ) ^ (α - 1) * T ^ α) +
          θ ^ α / Gamma (α + 1) *
            (T ^ 2 * Ftt + 2 * Fut * M1 * (1 - θ) ^ (α - 1) * T ^ (α + 1)) +
          θ ^ α / Gamma (α + 1) * (Fuu * M1 ^ 2 * (1 - θ) ^ (2 * α - 2) * T ^ (2 * α))) /
        (1 - Fu * omegaCoeff α T θ) ∧
      ∀ t ∈ Ioo 0 T, ‖deriv (deriv u) t‖ ≤
        (2 * (1 - α) * θ ^ (α - 2) / Gamma α * F0 +
          θ ^ (α - 1) / Gamma α * (T * Ft + Fu * M1 * (1 - θ) ^ (α - 1) * T ^ α) +
          θ ^ α / Gamma (α + 1) *
            (T ^ 2 * Ftt + 2 * Fut * M1 * (1 - θ) ^ (α - 1) * T ^ (α + 1)) +
          θ ^ α / Gamma (α + 1) * (Fuu * M1 ^ 2 * (1 - θ) ^ (2 * α - 2) * T ^ (2 * α))) /
        (1 - Fu * omegaCoeff α T θ) * t ^ (α - 2) := by
  have hest := second_derivative_estimate_of_le hα0 hα1 hT hu hf hsol hθ0 hθ1 hF0 hFu hFt hFuu
    hFut hFtt hM1
  set R := 2 * (1 - α) * θ ^ (α - 2) / Gamma α * F0 +
    θ ^ (α - 1) / Gamma α * (T * Ft + Fu * M1 * (1 - θ) ^ (α - 1) * T ^ α) +
    θ ^ α / Gamma (α + 1) * (T ^ 2 * Ftt + 2 * Fut * M1 * (1 - θ) ^ (α - 1) * T ^ (α + 1)) +
    θ ^ α / Gamma (α + 1) * (Fuu * M1 ^ 2 * (1 - θ) ^ (2 * α - 2) * T ^ (2 * α)) with hR
  have hpos : 0 < 1 - Fu * omegaCoeff α T θ := by linarith
  have hM2le : secondWeightedNorm α T u ≤ R / (1 - Fu * omegaCoeff α T θ) := by
    rw [le_div_iff₀ hpos, mul_comm]; exact hest
  refine ⟨hM2le, fun t ht => ?_⟩
  exact ((norm_deriv_deriv_le_secondWeightedNorm hT hsol).2.2 t ht).trans
    (mul_le_mul_of_nonneg_right hM2le (rpow_nonneg ht.1.le _))

/-- The bound of `second_derivative_bound` holds on `(0, T]` in the form of (Sol_2), for the
second derivative within `(0, T]` (one-sided at `T`): if `F_u ω_T(θ) < 1`, then
`‖u''(t)‖ ≤ C₂ t^{α-2}` for `0 < t ≤ T`, with `C₂` as in `second_derivative_bound`. -/
theorem second_derivative_bound_Ioc {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} (hu : IsVolterraSolution α T f u0 u)
    (hf : C2NearGraph T f u) (hsol : SolutionRegularity 2 α T u)
    {F0 Fu Ft Fuu Fut Ftt M1 θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hF0 : ∀ t ∈ Icc 0 T, ‖f (u t) t‖ ≤ F0)
    (hFu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => f x t) (u t)‖ ≤ Fu)
    (hFt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => f (u t) s) t‖ ≤ Ft)
    (hFuu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => fderiv ℝ (fun y => f y t) x) (u t)‖ ≤ Fuu)
    (hFut : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => deriv (fun s => f x s) t) (u t)‖ ≤ Fut)
    (hFtt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => deriv (fun r => f (u t) r) s) t‖ ≤ Ftt)
    (hM1 : ∀ s ∈ Ioo 0 T, ‖deriv u s‖ ≤ M1 * s ^ (α - 1))
    (hκ : Fu * omegaCoeff α T θ < 1) :
    ∀ t ∈ Ioc 0 T, ‖iteratedDerivWithin 2 u (Ioc 0 T) t‖ ≤
        (2 * (1 - α) * θ ^ (α - 2) / Gamma α * F0 +
          θ ^ (α - 1) / Gamma α * (T * Ft + Fu * M1 * (1 - θ) ^ (α - 1) * T ^ α) +
          θ ^ α / Gamma (α + 1) *
            (T ^ 2 * Ftt + 2 * Fut * M1 * (1 - θ) ^ (α - 1) * T ^ (α + 1)) +
          θ ^ α / Gamma (α + 1) * (Fuu * M1 ^ 2 * (1 - θ) ^ (2 * α - 2) * T ^ (2 * α))) /
        (1 - Fu * omegaCoeff α T θ) * t ^ (α - 2) := by
  have hb := (second_derivative_bound hα0 hα1 hT hu hf hsol hθ0 hθ1 hF0 hFu hFt hFuu hFut hFtt
    hM1 hκ).2
  set C₂ := (2 * (1 - α) * θ ^ (α - 2) / Gamma α * F0 +
          θ ^ (α - 1) / Gamma α * (T * Ft + Fu * M1 * (1 - θ) ^ (α - 1) * T ^ α) +
          θ ^ α / Gamma (α + 1) *
            (T ^ 2 * Ftt + 2 * Fut * M1 * (1 - θ) ^ (α - 1) * T ^ (α + 1)) +
          θ ^ α / Gamma (α + 1) * (Fuu * M1 ^ 2 * (1 - θ) ^ (2 * α - 2) * T ^ (2 * α))) /
        (1 - Fu * omegaCoeff α T θ) with hC₂
  have hcd : ContDiffOn ℝ 2 u (Ioc 0 T) := hsol.1
  have heq : ∀ s ∈ Ioo 0 T, iteratedDerivWithin 2 u (Ioc 0 T) s = deriv (deriv u) s := by
    intro s hs
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioc 0 T)
      (hcd.contDiffAt (Ioc_mem_nhds hs.1 hs.2)) ⟨hs.1, hs.2.le⟩, iteratedDeriv_eq_iterate]
    rfl
  have hint : ∀ s ∈ Ioo 0 T, ‖iteratedDerivWithin 2 u (Ioc 0 T) s‖ ≤ C₂ * s ^ (α - 2) :=
    fun s hs => by rw [heq s hs]; exact hb s hs
  intro t ht
  rcases ht.2.lt_or_eq with htT | rfl
  · exact hint t ⟨ht.1, htT⟩
  · have hcont : ContinuousOn (iteratedDerivWithin 2 u (Ioc 0 t)) (Ioc 0 t) :=
      hcd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ioc 0 t)
    apply ContinuousWithinAt.closure_le (s := Ioo 0 t)
      (f := fun s => ‖iteratedDerivWithin 2 u (Ioc 0 t) s‖) (g := fun s => C₂ * s ^ (α - 2))
    · rw [closure_Ioo ht.1.ne]; exact ⟨ht.1.le, le_rfl⟩
    · exact ((hcont t ⟨ht.1, le_rfl⟩).mono Ioo_subset_Ioc_self).norm
    · exact (continuousAt_const.mul
        (continuousAt_rpow_const t (α - 2) (Or.inl ht.1.ne'))).continuousWithinAt
    · intro s hs
      exact hint s hs

end Estimate

end CaputoDiffEq.SecondDerivativeBound
