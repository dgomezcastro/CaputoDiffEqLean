import CaputoDiffEq.Derivatives

set_option autoImplicit false

/-!
# Examples for AB1 derivative reconstruction (Remarks 6.6 and 6.8, Corollary 6.4)

This file formalizes the three AB1 examples of Section 6 of the manuscript whose proofs are
in Appendix B. In all of them the states are real numbers. Write `F(t) = t^α/Γ(1+α)`,
which is `K_{α+1}(t)` (`kernelInt α t`), `V_i = (U_{i+1} - U_i)/h_i` for the slope of the
interpolant `u_h` on cell `I_i = [t_i, t_{i+1}]`, and `G_i = f(U_i, t_i)`.

## The problem `ᶜDᵅ u = t`, `u(0) = 0`

* `isVolterraSolution_timeForcing`, `hasDerivAt_timeSolution`, `deriv_timeSolution_le`: the
  exact solution is `u(t) = t^{1+α}/Γ(2+α)`, and on `(0, 1]` its derivative
  `u'(t) = t^α/Γ(1+α)` lies between `0` and `1/Γ(1+α)`.
* `solutionRegularity_timeSolution`, `regHyp_timeForcing`, `timeSolution_mem`,
  `ab1Seq_timeForcing_mem`: (Sol_1) and (Reg) hold, and `Q = [0, 1/Γ(1+α)]` contains the
  exact solution and the AB1 values on every mesh of `[0, 1]`.
* `ab1Seq_timeForcing_succ_sub`: the slope identity (B.2) for this problem. Here `G_0 = 0`,
  and the jump `G_{i+1} - G_i` is the step `h_i`.
* `slope_timeForcing_ge`: on every mesh, the newest jump in (B.2) gives
  `V_k ≥ h_{k-1} h_k^{α-1}/Γ(1+α)` for `1 ≤ k < N`.
* `leadingTerm_timeForcing`, `corrected_slope_timeForcing`: since `G_0 = 0`, the leading term
  `S` vanishes and the corrected reconstruction `u_h + S - I_h S` has the slopes of `u_h`.

## Remark 6.6 (an abrupt decrease in the step length)

* `abrupt_decrease_slope_ge`: on every mesh of `[0, 1]` whose first nodes are `t_i = iτ` for
  `i ≤ m`, with `τ = 1/(2m)`, and `t_{m+1} = 1/2 + ℓ`, the slope on cell `m` satisfies
  `V_m ≥ τ ℓ^{α-1}/Γ(1+α)`. AB1 is causal: `V_m` depends only on `t_0, …, t_{m+1}`, so the
  statement holds for every completion of the mesh.
* `abrupt_decrease_slope_tendsto`, `abrupt_decrease`: for `ℓ = τ^p` with `p > 1/(1-α)`, the
  slopes `V_m` tend to infinity as `m → ∞`, uniformly over these meshes. At every point of
  `I_m` the derivatives of `u_h` and of the corrected reconstruction exceed the bounded
  `u'` by an amount that tends to infinity.
* `abruptDecreaseMesh`, `abruptDecreaseMesh_spec`, `abruptDecreaseMesh_h_le`: a completion
  of these nodes to a mesh of `[0, 1]` whose later steps are at most `τ`, as in the remark.
* `abrupt_decrease_no_convergence`, `step_condition_needed`: these meshes refine and violate
  the step condition (6.6) for every `R`. All other hypotheses of Theorem 6.5
  (`ab1_nonuniform_derivatives`) hold, but neither derivative conclusion of Theorem 6.5
  (`DerivativeConvergence`, `CorrectedConvergence`) holds. Hence (6.6) cannot be dropped
  from Theorem 6.5.

## Remark 6.8 (a single step increase)

* `single_increase_slopes`: if the first nodes of a mesh are `t_i = iτ` for `i ≤ k` and
  `t_{k+1} = t_k + 2τ`, then `V_{k-1} = F(t_k - τ)` and
  `V_k = (F(t_k + τ) + F(t_k) - F(τ))/2`, as in the proof in Appendix B.3.
* `single_increase_secondDiff_ge`: hence, for `k ≥ 2`,
  `|2(V_k - V_{k-1})/(h_{k-1} + h_k)| ≥ τ^{α-1}/(3Γ(1+α)) - K_α(t_k - τ)`.
* `singleIncreaseMesh`: the mesh of the remark, with steps `τ = 1/(4m)` up to
  `t_{2m} = 1/2` and steps `2τ` thereafter. Its steps never decrease
  (`singleIncreaseMesh_h_le`), so it satisfies (6.6) with `R = 1`.
* `single_increase_weighted_ge`, `single_increase_tendsto`, `single_increase_unbounded`: at
  `k = 2m` the weighted second divided difference
  `t_{k+1}^{2-α} |2(V_k - V_{k-1})/(h_{k-1} + h_k)|` is at least
  `2^{α-2}((4m)^{1-α}/(3Γ(1+α)) - K_α(1/4))`. It therefore tends to infinity as `m → ∞`,
  and no bound of the form `SecondDiffBound`, which Theorem 6.7 gives on smoothly graded
  meshes, holds uniformly in `m`.

## Corollary 6.4: the example `f(u, t) = u`, `u₀ = 1`

* `stateForcing_weighted_deriv_tendsto`: by Lemma 2.6 (`initial_asymptotics`),
  `t^{1-α} g'(t) → 1/Γ(α)` as `t → 0⁺`, where `g(t) = f(u(t), t) = u(t)`.
* `forcing_derivative_first_cell`: on every mesh and for all nodal values, the slope `H_0`
  of `I_h G` on the first cell is constant, so for each `ε > 0` there is `s` in the first
  cell with `s^{1-α} |g'(s) - H_0| ≥ 1/Γ(α) - ε`.
* `forcing_derivative_bound_ge`, `uniform_forcing_derivative_bound_ge`: hence
  `E_h ≥ 1/Γ(α)`: no `ForcingDerivativeBound` with a constant below `1/Γ(α)` holds, on any
  mesh, and in particular for the AB1 values on any uniform mesh.

## Not formalized

* The solution of `ᶜDᵅ u = u`, `u(0) = 1`, which is `E_α(t^α)` with the Mittag-Leffler
  function `E_α`, is not constructed. As elsewhere in the library, the results on this
  example assume that `u` solves the Volterra equation and satisfies (Sol_1)
  (`SolutionRegularity 1`), the hypothesis of Lemma 2.6 that Theorem 2.2 provides.
* The proof of Remark 6.8 states `V_k - V_{k-1} = -F(τ)/2 + O(τ)`. Here this expansion is
  replaced by the explicit lower bound of `single_increase_secondDiff_ge`, which is the part
  that the conclusion uses.
-/

open Real Set Filter Topology

namespace CaputoDiffEq.CounterexamplesAB1

variable {α : ℝ}

/-! ## The problem `ᶜDᵅ u = t`, `u(0) = 0` -/

/-- The forcing `f(u, t) = t` of Remarks 6.6 and 6.8. -/
def timeForcing : ℝ → ℝ → ℝ := fun _ t => t

/-- The forcing `f(u, t) = u` of the example in Corollary 6.4. -/
def stateForcing : ℝ → ℝ → ℝ := fun u _ => u

/-- The exact solution of `ᶜDᵅ u = t`, `u(0) = 0`: `u(t) = K_{α+2}(t) = t^{α+1}/Γ(α+2)` solves
the Volterra equation `u(t) = ∫₀ᵗ K_α(t - s) s ds` on `[0, T]`. -/
theorem isVolterraSolution_timeForcing (hα : 0 < α) (T : ℝ) :
    IsVolterraSolution α T timeForcing 0 (kernelInt (α + 1)) := by
  refine ⟨?_, continuousOn_id, ?_⟩
  · exact ((continuous_rpow_const (by linarith)).div_const _).continuousOn
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · subst h0
      simp [kernelInt_zero (by linarith : 0 < α + 1)]
    · have h := integral_kernel_mul_rpow hα (c := 1) (by norm_num) hpos
      have hcongr : ∫ s in (0 : ℝ)..t, kernel α (t - s) • timeForcing (kernelInt (α + 1) s) s =
          ∫ s in (0 : ℝ)..t, kernel α (t - s) * s ^ (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s _
        simp [timeForcing]
      rw [zero_add, hcongr, h, kernelInt]
      norm_num
      ring_nf

/-- The derivative of the exact solution of `ᶜDᵅ u = t` is `u'(t) = K_{α+1}(t) = t^α/Γ(α+1)`
for `t > 0`. -/
theorem hasDerivAt_timeSolution (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (kernelInt (α + 1)) (kernelInt α t) t := by
  have h := hasDerivAt_kernelInt (by linarith : 0 < α + 1) ht
  have heq : kernel (α + 1) t = kernelInt α t := by
    simp [kernel, kernelInt]
  rwa [heq] at h

/-- On `(0, 1]` the derivative of the exact solution of `ᶜDᵅ u = t` is bounded:
`0 ≤ u'(t) ≤ 1/Γ(α+1)`. -/
theorem deriv_timeSolution_le (hα : 0 < α) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    0 ≤ deriv (kernelInt (α + 1)) t ∧ deriv (kernelInt (α + 1)) t ≤ 1 / Gamma (α + 1) := by
  rw [(hasDerivAt_timeSolution hα ht.1).deriv]
  refine ⟨kernelInt_nonneg hα ht.1.le, ?_⟩
  exact div_le_div_of_nonneg_right (rpow_le_one ht.1.le ht.2 hα.le) (Gamma_add_one_pos hα).le

/-- (Sol_1) for the exact solution `u(t) = t^{1+α}/Γ(2+α)` of `ᶜDᵅ u = t` on `[0, 1]`:
`u` is `C¹` on `(0, 1]` and `|u'(t)| = t^α/Γ(1+α) ≤ t^{α-1}/Γ(1+α)`. -/
theorem solutionRegularity_timeSolution (hα0 : 0 < α) :
    SolutionRegularity 1 α 1 (kernelInt (α + 1)) := by
  refine ⟨fun t ht => ?_, 1 / Gamma (α + 1), fun j hj1 hj2 t ht => ?_⟩
  · have h : ContDiffAt ℝ 1 (fun x : ℝ => x ^ (α + 1) / Gamma (α + 1 + 1)) t :=
      (contDiffAt_rpow_const_of_ne ht.1.ne').div_const _
    exact h.contDiffWithinAt
  · obtain rfl : j = 1 := le_antisymm hj2 hj1
    rw [iteratedDerivWithin_one, ((hasDerivAt_timeSolution hα0 ht.1).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ioc 0 1 t ht), Nat.cast_one, Real.norm_eq_abs,
      abs_of_nonneg (kernelInt_nonneg hα0 ht.1.le), kernelInt, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith))
      (Gamma_add_one_pos hα0).le

/-- (Reg) holds for `f(u, t) = t` on every set `Q`: `(u, t) ↦ t` is linear, so its first
derivative has norm at most `1` and its second derivative vanishes. -/
theorem regHyp_timeForcing (Q : Set ℝ) (T : ℝ) : RegHyp timeForcing Q T := by
  have huc : Function.uncurry timeForcing = Prod.snd := by
    funext q
    rfl
  refine ⟨univ, isOpen_univ, subset_univ _, ?_, 1, fun q _ => ⟨?_, ?_⟩⟩
  · rw [huc]
    exact contDiff_snd.contDiffOn
  · rw [huc, fderiv_snd]
    exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  · rw [huc]
    show ‖iteratedFDeriv ℝ (1 + 1) Prod.snd q‖ ≤ 1
    rw [← norm_iteratedFDeriv_fderiv]
    have h : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) = fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ := by
      funext x
      exact fderiv_snd
    rw [h, iteratedFDeriv_const_of_ne one_ne_zero]
    simp

/-- The exact solution of `ᶜDᵅ u = t` takes values in `[0, 1/Γ(1+α)]` on `[0, 1]`. -/
theorem timeSolution_mem (hα0 : 0 < α) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    kernelInt (α + 1) t ∈ Icc 0 (1 / Gamma (α + 1)) := by
  refine ⟨kernelInt_nonneg (by linarith) ht.1, ?_⟩
  have hΓ := Gamma_add_one_pos hα0
  have hG : Gamma (α + 1 + 1) = (α + 1) * Gamma (α + 1) := Gamma_add_one (by linarith)
  have hpow : t ^ (α + 1) ≤ 1 := rpow_le_one ht.1 ht.2 (by linarith)
  rw [kernelInt, hG, div_le_div_iff₀ (by positivity) hΓ]
  nlinarith [rpow_nonneg ht.1 (α + 1)]

/-- On every mesh of `[0, 1]`, the AB1 values for `f(u, t) = t` and `u₀ = 0` lie in
`[0, 1/Γ(1+α)]`: `U_n = ∑_{i<n} A_{n,i} t_i` with `0 ≤ t_i ≤ 1` and
`∑_{i<n} A_{n,i} = K_{α+1}(t_n)`. -/
theorem ab1Seq_timeForcing_mem (hα0 : 0 < α) (msh : Mesh 1) {n : ℕ} (hn : n ≤ msh.N) :
    ab1Seq α msh.t timeForcing 0 n ∈ Icc 0 (1 / Gamma (α + 1)) := by
  have h := ab1Seq_sub_eq_sum α msh.t timeForcing 0 n
  rw [sub_zero] at h
  simp only [timeForcing, smul_eq_mul] at h
  rw [h]
  have hA : ∀ i ∈ Finset.range n, 0 ≤ ab1Weight α msh.t n i := fun i hi =>
    msh.ab1Weight_nonneg hα0 (Finset.mem_range.mp hi) hn
  constructor
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hA i hi)
      (msh.t_nonneg (by have := Finset.mem_range.mp hi; omega))
  · calc ∑ i ∈ Finset.range n, ab1Weight α msh.t n i * msh.t i
        ≤ ∑ i ∈ Finset.range n, ab1Weight α msh.t n i := by
          apply Finset.sum_le_sum
          intro i hi
          have := msh.t_le_T (by have := Finset.mem_range.mp hi; omega : i ≤ msh.N)
          nlinarith [hA i hi]
      _ = kernelInt α (msh.t n) := msh.sum_ab1Weight hα0 n
      _ ≤ kernelInt α 1 := kernelInt_le_kernelInt hα0 (msh.t_nonneg hn) (msh.t_le_T hn)
      _ = 1 / Gamma (α + 1) := by simp [kernelInt]

/-- For `f(u, t) = t` and `u₀ = 0` the slope identity (B.2), multiplied by `h_k`, reads
`U_{k+1} - U_k = ∑_{i<k} d_{k,i} (t_{i+1} - t_i)`: the jumps of `G_i = t_i` are the steps. -/
lemma ab1Seq_timeForcing_succ_sub (hα : 0 < α) {t : ℕ → ℝ} (ht0 : t 0 = 0) (k : ℕ) :
    ab1Seq α t timeForcing 0 (k + 1) - ab1Seq α t timeForcing 0 k =
      ∑ i ∈ Finset.range k, slopeWeight α t k i * (t (i + 1) - t i) := by
  rw [ab1Seq_succ_sub_eq hα ht0]
  simp [timeForcing]

/-- **The newest jump.** For `f(u, t) = t` and `u₀ = 0`, every term of the slope identity
(B.2) is nonnegative, and the newest one is `h_{k-1} K_{α+1}(h_k)`. Hence, on every mesh and
for `1 ≤ k < N`, `V_k ≥ h_{k-1} h_k^{α-1}/Γ(α+1)`. -/
lemma slope_timeForcing_ge (hα : 0 < α) {T : ℝ} (msh : Mesh T) {k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k < msh.N) :
    msh.h (k - 1) * msh.h k ^ (α - 1) / Gamma (α + 1) ≤
      msh.slope (ab1Seq α msh.t timeForcing 0) k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hdiff := ab1Seq_timeForcing_succ_sub hα msh.t_zero (j + 1)
  rw [Finset.sum_range_succ] at hdiff
  have hold : 0 ≤ ∑ i ∈ Finset.range j,
      slopeWeight α msh.t (j + 1) i * (msh.t (i + 1) - msh.t i) := by
    apply Finset.sum_nonneg
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact mul_nonneg (msh.slopeWeight_nonneg hα hkN (by omega))
      (sub_nonneg.mpr (msh.lt_succ i (by omega)).le)
  have hnew : slopeWeight α msh.t (j + 1) j * (msh.t (j + 1) - msh.t j) =
      msh.h j * kernelInt α (msh.h (j + 1)) := by
    simp only [slopeWeight, Mesh.h, sub_self, kernelInt_zero hα, sub_zero]
    ring
  have hpos := msh.h_pos hkN
  have hF : (msh.h (j + 1))⁻¹ * (msh.h j * kernelInt α (msh.h (j + 1))) =
      msh.h j * msh.h (j + 1) ^ (α - 1) / Gamma (α + 1) := by
    rw [kernelInt, rpow_sub_one hpos.ne']
    field_simp
  simp only [Mesh.slope, Nat.add_sub_cancel]
  rw [hdiff, hnew, smul_eq_mul, ← hF]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpos.le)
  linarith

/-- For `f(u, t) = t` and `u₀ = 0` the leading singular term vanishes:
`S(t) = f(u₀, 0) t^α/Γ(1+α) = 0`, since `G_0 = f(u₀, 0) = 0`. -/
lemma leadingTerm_timeForcing : leadingTerm α timeForcing 0 = 0 := by
  funext t
  simp [leadingTerm, timeForcing]

/-- Hence, for `f(u, t) = t` and `u₀ = 0`, the derivative of the corrected reconstruction
`u_h + S - I_h S` on cell `i` equals the slope `V_i` of `u_h`. -/
lemma corrected_slope_timeForcing {T : ℝ} (msh : Mesh T) (U : ℕ → ℝ) (i : ℕ) (s : ℝ) :
    msh.slope U i + deriv (leadingTerm α timeForcing 0) s -
      msh.slope (fun j => leadingTerm α timeForcing 0 (msh.t j)) i = msh.slope U i := by
  rw [leadingTerm_timeForcing]
  simp [Mesh.slope]

/-! ## Remark 6.6: an abrupt decrease in the step length -/

/-- A mesh of `[0, 1]` whose nodes up to index `m ≥ 1` are `t_i = i/(2m)` has more than `m`
cells, because `t_m = 1/2 < 1`. -/
lemma abrupt_decrease_lt_N {m : ℕ} (hm : 1 ≤ m) {τ : ℝ} (hτ : τ = 1 / (2 * m)) (msh : Mesh 1)
    (hnodes : ∀ i ≤ m, msh.t i = i * τ) : m < msh.N := by
  by_contra h
  have hNm : msh.N ≤ m := not_lt.mp h
  have h1 := hnodes msh.N hNm
  rw [msh.t_last, hτ] at h1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (msh.N : ℝ) = 2 * m := by
    field_simp at h1
    linarith
  have h3 : msh.N = 2 * m := by exact_mod_cast h2
  omega

/-- **Remark 6.6**, lower bound. Let `m ≥ 1` and `τ = 1/(2m)`, and take any mesh of
`[0, 1]` whose first nodes are `t_i = iτ` for `i ≤ m` and `t_{m+1} = 1/2 + ℓ`. The later
nodes are arbitrary, since the AB1 values up to `U_{m+1}` depend only on `t_0, …, t_{m+1}`.
For `f(u, t) = t` and `u₀ = 0`, the AB1 slope on cell `m` satisfies
`V_m ≥ τ ℓ^{α-1}/Γ(1+α)`. -/
theorem abrupt_decrease_slope_ge (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) {τ ℓ : ℝ}
    (hτ : τ = 1 / (2 * m)) (msh : Mesh 1) (hnodes : ∀ i ≤ m, msh.t i = i * τ)
    (hnext : msh.t (m + 1) = 1 / 2 + ℓ) :
    τ * ℓ ^ (α - 1) / Gamma (α + 1) ≤ msh.slope (ab1Seq α msh.t timeForcing 0) m := by
  have hmN := abrupt_decrease_lt_N hm hτ msh hnodes
  have h := slope_timeForcing_ge hα msh hm hmN
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have htm : msh.t m = 1 / 2 := by
    rw [hnodes m le_rfl, hτ]; field_simp
  have hprev : msh.h (m - 1) = τ := by
    simp only [Mesh.h]
    rw [Nat.sub_add_cancel hm, hnodes m le_rfl, hnodes (m - 1) (Nat.sub_le m 1),
      Nat.cast_sub hm]
    push_cast
    ring
  have hcur : msh.h m = ℓ := by
    simp only [Mesh.h]
    rw [hnext, htm]
    ring
  rwa [hprev, hcur] at h

/-- **Remark 6.6**, divergence of the slopes. Let `p > 1/(1-α)`. For each `C` and all
sufficiently large `m`, every mesh of `[0, 1]` whose first nodes are `t_i = i/(2m)` for
`i ≤ m` and `t_{m+1} = 1/2 + (1/(2m))^p` has AB1 slope `V_m ≥ C` on cell `m`, for
`f(u, t) = t` and `u₀ = 0`. The lower bound `τ ℓ^{α-1}/Γ(1+α)` of
`abrupt_decrease_slope_ge` equals `(2m)^{p(1-α)-1}/Γ(1+α)`. -/
theorem abrupt_decrease_slope_tendsto (hα0 : 0 < α) (hα1 : α < 1) {p : ℝ}
    (hp : 1 / (1 - α) < p) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ msh : Mesh 1, (∀ i ≤ m, msh.t i = i * (1 / (2 * m))) →
      msh.t (m + 1) = 1 / 2 + (1 / (2 * m)) ^ p →
      C ≤ msh.slope (ab1Seq α msh.t timeForcing 0) m := by
  have he : 0 < p * (1 - α) - 1 := by
    have h1α : 0 < 1 - α := by linarith
    rw [div_lt_iff₀ h1α] at hp
    linarith
  have hlim : Tendsto (fun m : ℕ => (2 * (m : ℝ)) ^ (p * (1 - α) - 1) / Gamma (α + 1))
      atTop atTop :=
    Tendsto.atTop_div_const (Gamma_add_one_pos hα0)
      ((tendsto_rpow_atTop he).comp
        (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop))
  filter_upwards [hlim.eventually_ge_atTop C, eventually_ge_atTop 1] with m hmC hm msh
    hnodes hnext
  have hlow := abrupt_decrease_slope_ge hα0 hm rfl msh hnodes hnext
  have h2m : (0 : ℝ) < 2 * m := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    linarith
  have hid : 1 / (2 * (m : ℝ)) * ((1 / (2 * m)) ^ p) ^ (α - 1) =
      (2 * (m : ℝ)) ^ (p * (1 - α) - 1) := by
    rw [one_div, inv_rpow h2m.le, ← rpow_neg h2m.le, ← rpow_mul h2m.le, ← rpow_neg_one,
      ← rpow_add h2m]
    congr 1
    ring
  rw [hid] at hlow
  exact hmC.trans hlow

/-- **Remark 6.6.** Let `f(u, t) = t`, `u₀ = 0`, `T = 1` and `p > 1/(1-α)`. For each `C` and
all sufficiently large `m`, take any mesh of `[0, 1]` that starts with steps `τ = 1/(2m)` up
to `t_m = 1/2` followed by one step `ℓ = τ^p`. At every point `s` of cell `m`, the
derivatives of the AB1 interpolant `u_h` and of the corrected reconstruction
`u_h + S - I_h S` both exceed `u'(s)` by at least `C`. Here `u(t) = t^{1+α}/Γ(2+α)` is the
exact solution (`isVolterraSolution_timeForcing`), and `0 ≤ u'(s) ≤ 1/Γ(1+α)` on `(0, 1]`
(`deriv_timeSolution_le`). -/
theorem abrupt_decrease (hα0 : 0 < α) (hα1 : α < 1) {p : ℝ} (hp : 1 / (1 - α) < p)
    (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ msh : Mesh 1, (∀ i ≤ m, msh.t i = i * (1 / (2 * m))) →
      msh.t (m + 1) = 1 / 2 + (1 / (2 * m)) ^ p →
      ∀ s ∈ Ioo (msh.t m) (msh.t (m + 1)),
        C ≤ msh.slope (ab1Seq α msh.t timeForcing 0) m - deriv (kernelInt (α + 1)) s ∧
        C ≤ msh.slope (ab1Seq α msh.t timeForcing 0) m +
          deriv (leadingTerm α timeForcing 0) s -
          msh.slope (fun j => leadingTerm α timeForcing 0 (msh.t j)) m -
          deriv (kernelInt (α + 1)) s := by
  filter_upwards [abrupt_decrease_slope_tendsto hα0 hα1 hp (C + 1 / Gamma (α + 1)),
    eventually_ge_atTop 1] with m hm hm1 msh hnodes hnext s hs
  have hslope := hm msh hnodes hnext
  have hmN := abrupt_decrease_lt_N hm1 rfl msh hnodes
  have hs0 : 0 < s := (msh.t_nonneg (by omega)).trans_lt hs.1
  have hs1 : s ≤ 1 := hs.2.le.trans (msh.t_le_T (by omega))
  have hu := (deriv_timeSolution_le hα0 ⟨hs0, hs1⟩).2
  rw [corrected_slope_timeForcing]
  constructor <;> linarith

/-- The nodes of a mesh of Remark 6.6, for `m ≥ 1` and `p > 1`. With `τ = 1/(2m)` and
`ℓ = τ^p`: `t_i = iτ` for `i ≤ m`, then `t_{m+1} = 1/2 + ℓ`, followed by `m` equal steps
`(1/2 - ℓ)/m` that end at `t_{2m+1} = 1`. -/
noncomputable def abruptDecreaseNode (m : ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  if i ≤ m then i * (1 / (2 * m))
  else 1 / 2 + (1 / (2 * m)) ^ p + (i - (m + 1)) * ((1 / 2 - (1 / (2 * m)) ^ p) / m)

/-- For `m ≥ 1` and `p > 1`: `0 < ℓ < τ ≤ 1/2`, where `τ = 1/(2m)` and `ℓ = τ^p`. -/
lemma abrupt_step_bounds {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) :
    0 < (1 / (2 * (m : ℝ))) ^ p ∧ (1 / (2 * (m : ℝ))) ^ p < 1 / (2 * m) ∧
      1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hτ0 : 0 < 1 / (2 * (m : ℝ)) := by positivity
  have hτ2 : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have hτ1 : 1 / (2 * (m : ℝ)) < 1 := by linarith
  refine ⟨rpow_pos_of_pos hτ0 _, ?_, hτ2⟩
  have := (rpow_lt_rpow_left_iff_of_base_lt_one hτ0 hτ1).mpr hp
  rwa [rpow_one] at this

/-- For `m ≥ 1` and `p > 1`, the nodes `abruptDecreaseNode m p` form a mesh of `[0, 1]` with
`2m + 1` cells. -/
noncomputable def abruptDecreaseMesh (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : 1 < p) : Mesh 1 where
  N := 2 * m + 1
  t := abruptDecreaseNode m p
  t_zero := by simp [abruptDecreaseNode]
  t_last := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [abruptDecreaseNode, ite_eq_right (show ¬ (2 * m + 1 ≤ m) by omega)]
    push_cast
    field_simp
    ring
  lt_succ := by
    intro i hi
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    obtain ⟨hℓ0, hℓτ, hτ2⟩ := abrupt_step_bounds hm hp
    have hτ0 : 0 < 1 / (2 * (m : ℝ)) := by positivity
    simp only [abruptDecreaseNode]
    by_cases h1 : i + 1 ≤ m
    · rw [ite_eq_left (by omega), ite_eq_left h1]
      push_cast
      nlinarith
    · rw [ite_eq_right h1]
      by_cases h2 : i ≤ m
      · have him : i = m := by omega
        subst him
        rw [ite_eq_left le_rfl]
        have hhalf : (i : ℝ) * (1 / (2 * i)) = 1 / 2 := by field_simp
        push_cast
        rw [hhalf]
        simp only [sub_self, zero_mul, add_zero]
        linarith
      · rw [ite_eq_right h2]
        push_cast
        have hδ : 0 < (1 / 2 - (1 / (2 * (m : ℝ))) ^ p) / m := by
          apply div_pos _ hm'
          linarith
        nlinarith

/-- The mesh `abruptDecreaseMesh m p` is a mesh of Remark 6.6: it has steps `τ = 1/(2m)` up
to `t_m = 1/2`, then one step `ℓ = τ^p`, and all later steps are at most `τ`. -/
theorem abruptDecreaseMesh_spec (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : 1 < p) :
    (∀ i ≤ m, (abruptDecreaseMesh m hm p hp).t i = i * (1 / (2 * m))) ∧
    (abruptDecreaseMesh m hm p hp).t (m + 1) = 1 / 2 + (1 / (2 * m)) ^ p ∧
    ∀ i, m + 1 ≤ i → i < (abruptDecreaseMesh m hm p hp).N →
      (abruptDecreaseMesh m hm p hp).h i ≤ 1 / (2 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨hℓ0, -, -⟩ := abrupt_step_bounds hm hp
  refine ⟨fun i hi => ite_eq_left hi, ?_, fun i hi _ => ?_⟩
  · show abruptDecreaseNode m p (m + 1) = _
    rw [abruptDecreaseNode, ite_eq_right (by omega)]
    push_cast
    ring
  · show abruptDecreaseNode m p (i + 1) - abruptDecreaseNode m p i ≤ _
    rw [abruptDecreaseNode, abruptDecreaseNode, ite_eq_right (by omega), ite_eq_right (by omega)]
    push_cast
    have : (1 / 2 - (1 / (2 * (m : ℝ))) ^ p) / m ≤ 1 / (2 * m) := by
      rw [div_le_div_iff₀ hm' (by positivity)]
      nlinarith
    linarith

/-- Every step of `abruptDecreaseMesh m p` is at most `τ = 1/(2m)`. -/
lemma abruptDecreaseMesh_h_le (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : 1 < p) {i : ℕ}
    (hi : i < (abruptDecreaseMesh m hm p hp).N) :
    (abruptDecreaseMesh m hm p hp).h i ≤ 1 / (2 * m) := by
  obtain ⟨hnodes, hnext, hlate⟩ := abruptDecreaseMesh_spec m hm p hp
  obtain ⟨-, hℓτ, -⟩ := abrupt_step_bounds hm hp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases lt_trichotomy i m with h | h | h
  · simp only [Mesh.h]
    rw [hnodes (i + 1) h, hnodes i h.le]
    push_cast
    linarith
  · subst h
    simp only [Mesh.h]
    rw [hnext, hnodes i le_rfl]
    have hhalf : (i : ℝ) * (1 / (2 * i)) = 1 / 2 := by field_simp
    rw [hhalf]
    linarith
  · exact hlate i h hi

/-- The meshes of Remark 6.6 as a sequence: `abruptDecreaseMesh (ℓ + 1) p` for
`ℓ = 0, 1, …`, so that `m = ℓ + 1`. -/
noncomputable def abruptDecreaseSeq (p : ℝ) (hp : 1 < p) (ℓ : ℕ) : Mesh 1 :=
  abruptDecreaseMesh (ℓ + 1) (by omega) p hp

/-- **Remark 6.6** and Theorem 6.5. Let `0 < α < 1` and `p > 1/(1-α)`; the hypothesis
`1 < p` follows from these and is needed to define the meshes. The meshes of Remark 6.6
refine, but they violate the step condition (6.6) for every `R`. For `f(u, t) = t` and
`u₀ = 0` both derivative conclusions of Theorem 6.5 fail: neither the derivatives of the
AB1 interpolants (`DerivativeConvergence`) nor those of the corrected reconstructions
(`CorrectedConvergence`) converge to `u'`, where `u(t) = t^{1+α}/Γ(2+α)` is the exact
solution. -/
theorem abrupt_decrease_no_convergence (hα0 : 0 < α) (hα1 : α < 1) {p : ℝ}
    (hp : 1 / (1 - α) < p) (hp1 : 1 < p) :
    Refining (abruptDecreaseSeq p hp1) ∧
    (¬ ∃ R : ℝ, ∀ ℓ, ∀ i, i + 1 < (abruptDecreaseSeq p hp1 ℓ).N →
      (abruptDecreaseSeq p hp1 ℓ).h i ≤ R * (abruptDecreaseSeq p hp1 ℓ).h (i + 1)) ∧
    ¬ DerivativeConvergence α (abruptDecreaseSeq p hp1)
      (fun ℓ => ab1Seq α (abruptDecreaseSeq p hp1 ℓ).t timeForcing 0) (kernelInt (α + 1)) ∧
    ¬ CorrectedConvergence α (abruptDecreaseSeq p hp1)
      (fun ℓ => ab1Seq α (abruptDecreaseSeq p hp1 ℓ).t timeForcing 0) (kernelInt (α + 1))
      (leadingTerm α timeForcing 0) := by
  set ms := abruptDecreaseSeq p hp1 with hms
  have hspec : ∀ ℓ, (∀ i ≤ ℓ + 1, (ms ℓ).t i = i * (1 / (2 * ((ℓ + 1 : ℕ) : ℝ)))) ∧
      (ms ℓ).t (ℓ + 1 + 1) = 1 / 2 + (1 / (2 * ((ℓ + 1 : ℕ) : ℝ))) ^ p :=
    fun ℓ => ⟨(abruptDecreaseMesh_spec (ℓ + 1) (by omega) p hp1).1,
      (abruptDecreaseMesh_spec (ℓ + 1) (by omega) p hp1).2.1⟩
  have hτ0 : Tendsto (fun ℓ : ℕ => 1 / (2 * ((ℓ + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
    simp only [zero_div] at h
    refine h.congr fun ℓ => ?_
    push_cast
    field_simp
  -- the derivative errors diverge on the cells `I_m`, `m = ℓ + 1`
  have hdiv : ∀ C : ℝ, ∀ᶠ ℓ in atTop, ∀ s ∈ Ioo ((ms ℓ).t (ℓ + 1)) ((ms ℓ).t (ℓ + 1 + 1)),
      C ≤ (ms ℓ).slope (ab1Seq α (ms ℓ).t timeForcing 0) (ℓ + 1) - deriv (kernelInt (α + 1)) s ∧
      C ≤ (ms ℓ).slope (ab1Seq α (ms ℓ).t timeForcing 0) (ℓ + 1) +
        deriv (leadingTerm α timeForcing 0) s -
        (ms ℓ).slope (fun j => leadingTerm α timeForcing 0 ((ms ℓ).t j)) (ℓ + 1) -
        deriv (kernelInt (α + 1)) s := by
    intro C
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (abrupt_decrease hα0 hα1 hp C)]
      with ℓ h
    exact h (ms ℓ) (hspec ℓ).1 (hspec ℓ).2
  -- the cell `I_m` starts at `1/2`
  have hmid : ∀ ℓ, (ms ℓ).t (ℓ + 1) = 1 / 2 ∧ (ms ℓ).t (ℓ + 1) < (ms ℓ).t (ℓ + 1 + 1) := by
    intro ℓ
    have hm' : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by positivity
    refine ⟨?_, (ms ℓ).lt_succ _ (by show ℓ + 1 < 2 * (ℓ + 1) + 1; omega)⟩
    rw [(hspec ℓ).1 (ℓ + 1) le_rfl]
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- every step is at most `τ = 1/(2m)`, which tends to zero
    intro η hη
    filter_upwards [hτ0.eventually (ge_mem_nhds hη)] with ℓ hℓ i hi
    exact (abruptDecreaseMesh_h_le (ℓ + 1) (by omega) p hp1 hi).trans hℓ
  · -- (6.6) fails at `i = m - 1`: `h_{m-1}/h_m = τ^{1-p} → ∞`
    rintro ⟨R, hR⟩
    have hlim : Tendsto (fun ℓ : ℕ => (1 / (2 * ((ℓ + 1 : ℕ) : ℝ))) ^ (p - 1)) atTop (𝓝 0) := by
      have := (continuousAt_rpow_const 0 (p - 1) (Or.inr (by linarith))).tendsto.comp hτ0
      rwa [zero_rpow (by linarith : p - 1 ≠ 0)] at this
    have hpos : 0 < 1 / (max R 1 + 1) := by positivity
    obtain ⟨ℓ, hℓ⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
    have hτ : (0 : ℝ) < 1 / (2 * ((ℓ + 1 : ℕ) : ℝ)) := by positivity
    have h1 := hR ℓ ℓ (by show ℓ + 1 < 2 * (ℓ + 1) + 1; omega)
    have hprev : (ms ℓ).h ℓ = 1 / (2 * ((ℓ + 1 : ℕ) : ℝ)) := by
      simp only [Mesh.h]
      rw [(hspec ℓ).1 (ℓ + 1) le_rfl, (hspec ℓ).1 ℓ (by omega)]
      push_cast
      ring
    have hcur : (ms ℓ).h (ℓ + 1) = (1 / (2 * ((ℓ + 1 : ℕ) : ℝ))) ^ p := by
      simp only [Mesh.h]
      rw [(hspec ℓ).2, (hmid ℓ).1]
      ring
    rw [hprev, hcur] at h1
    -- `τ ≤ R τ^p` gives `1 ≤ R τ^{p-1} < R/(max R 1 + 1) < 1`
    have hsplit : (1 / (2 * ((ℓ + 1 : ℕ) : ℝ))) ^ p =
        (1 / (2 * ((ℓ + 1 : ℕ) : ℝ))) ^ (p - 1) * (1 / (2 * ((ℓ + 1 : ℕ) : ℝ))) := by
      rw [← rpow_add_one hτ.ne', sub_add_cancel]
    rw [hsplit] at h1
    have hq0 : 0 ≤ (1 / (2 * ((ℓ + 1 : ℕ) : ℝ))) ^ (p - 1) := rpow_nonneg hτ.le _
    have h2 : 1 ≤ R * (1 / (2 * ((ℓ + 1 : ℕ) : ℝ))) ^ (p - 1) := by
      by_contra hc
      have hc' := not_le.mp hc
      nlinarith
    have h3 : R * (1 / (2 * ((ℓ + 1 : ℕ) : ℝ))) ^ (p - 1) ≤
        max R 1 * (1 / (max R 1 + 1)) :=
      mul_le_mul (le_max_left _ _) hℓ.le hq0 (by positivity)
    have h4 : max R 1 * (1 / (max R 1 + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    linarith
  · -- the slopes do not converge to `u'` on `[1/2, 1]`
    intro hconv
    have h1 := hconv.away_from_zero (1 / 2) (by norm_num) 1 one_pos
    obtain ⟨ℓ, hℓ1, hℓ2⟩ := (h1.and (hdiv 2)).exists
    set s := ((ms ℓ).t (ℓ + 1) + (ms ℓ).t (ℓ + 1 + 1)) / 2 with hsdef
    have hs : s ∈ Ioo ((ms ℓ).t (ℓ + 1)) ((ms ℓ).t (ℓ + 1 + 1)) := by
      constructor <;> linarith [(hmid ℓ).2]
    have hs2 : 1 / 2 ≤ s := by linarith [(hmid ℓ).1, hs.1]
    have hN : ℓ + 1 < (ms ℓ).N := by show ℓ + 1 < 2 * (ℓ + 1) + 1; omega
    have hb := hℓ1 (ℓ + 1) hN s hs hs2
    have hd := (hℓ2 s hs).1
    rw [Real.norm_eq_abs] at hb
    linarith [le_abs_self ((ms ℓ).slope (ab1Seq α (ms ℓ).t timeForcing 0) (ℓ + 1) -
      deriv (kernelInt (α + 1)) s)]
  · -- the corrected derivatives do not converge with the weight `t^{1-α}`
    intro hconv
    obtain ⟨ℓ, hℓ1, hℓ2⟩ := ((hconv 1 one_pos).and (hdiv 4)).exists
    set s := ((ms ℓ).t (ℓ + 1) + (ms ℓ).t (ℓ + 1 + 1)) / 2 with hsdef
    have hs : s ∈ Ioo ((ms ℓ).t (ℓ + 1)) ((ms ℓ).t (ℓ + 1 + 1)) := by
      constructor <;> linarith [(hmid ℓ).2]
    have hs2 : 1 / 2 ≤ s := by linarith [(hmid ℓ).1, hs.1]
    have hN : ℓ + 1 < (ms ℓ).N := by show ℓ + 1 < 2 * (ℓ + 1) + 1; omega
    have hb := hℓ1 (ℓ + 1) hN s hs
    have hd := (hℓ2 s hs).2
    have hw : 1 / 2 ≤ s ^ (1 - α) := by
      calc (1 / 2 : ℝ) = (1 / 2) ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ (1 / 2) ^ (1 - α) := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
            (by linarith)
        _ ≤ s ^ (1 - α) := rpow_le_rpow (by norm_num) hs2 (by linarith)
    rw [Real.norm_eq_abs] at hb
    set E := (ms ℓ).slope (ab1Seq α (ms ℓ).t timeForcing 0) (ℓ + 1) +
      deriv (leadingTerm α timeForcing 0) s -
      (ms ℓ).slope (fun j => leadingTerm α timeForcing 0 ((ms ℓ).t j)) (ℓ + 1) -
      deriv (kernelInt (α + 1)) s
    have hE : 4 ≤ |E| := hd.trans (le_abs_self _)
    nlinarith

/-- **The step condition (6.6) cannot be dropped from Theorem 6.5.** For `0 < α < 1`, the
problem of Remark 6.6 (`f(u, t) = t`, `u₀ = 0`, `T = 1`, exact solution
`u(t) = t^{1+α}/Γ(2+α)`), the set `Q = [0, 1/Γ(1+α)]` and the meshes of Remark 6.6 with
`p = 1/(1-α) + 1` satisfy every hypothesis of Theorem 6.5 (`ab1_nonuniform_derivatives`)
except (6.6): `Q` is convex and bounded, (Reg) and (Sol_1) hold, `Q` contains `u([0, 1])` and
all AB1 values, and the meshes refine. Nevertheless (6.6) fails for every `R`, and neither
derivative conclusion of Theorem 6.5 holds. -/
theorem step_condition_needed (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (f : ℝ → ℝ → ℝ) (u0 : ℝ) (u : ℝ → ℝ) (Q : Set ℝ) (ms : ℕ → Mesh 1),
      Convex ℝ Q ∧ Bornology.IsBounded Q ∧ RegHyp f Q 1 ∧ IsVolterraSolution α 1 f u0 u ∧
      SolutionRegularity 1 α 1 u ∧ (∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Q) ∧
      (∀ ℓ, ∀ n ≤ (ms ℓ).N, ab1Seq α (ms ℓ).t f u0 n ∈ Q) ∧ Refining ms ∧
      (¬ ∃ R : ℝ, ∀ ℓ, ∀ i, i + 1 < (ms ℓ).N → (ms ℓ).h i ≤ R * (ms ℓ).h (i + 1)) ∧
      ¬ DerivativeConvergence α ms (fun ℓ => ab1Seq α (ms ℓ).t f u0) u ∧
      ¬ CorrectedConvergence α ms (fun ℓ => ab1Seq α (ms ℓ).t f u0) u (leadingTerm α f u0) := by
  have h1α : 0 < 1 - α := by linarith
  have hp : 1 / (1 - α) < 1 / (1 - α) + 1 := by linarith
  have hp1 : 1 < 1 / (1 - α) + 1 := by
    have : 0 < 1 / (1 - α) := by positivity
    linarith
  obtain ⟨hR, h64, hD, hC⟩ := abrupt_decrease_no_convergence hα0 hα1 hp hp1
  exact ⟨timeForcing, 0, kernelInt (α + 1), Icc 0 (1 / Gamma (α + 1)),
    abruptDecreaseSeq _ hp1, convex_Icc _ _, Metric.isBounded_Icc _ _, regHyp_timeForcing _ _,
    isVolterraSolution_timeForcing hα0 1, solutionRegularity_timeSolution hα0,
    fun t ht => timeSolution_mem hα0 ht, fun ℓ n hn => ab1Seq_timeForcing_mem hα0 _ hn,
    hR, h64, hD, hC⟩

/-! ## Remark 6.8: a single step increase -/

/-- Reversed telescoping sum: `∑_{i<n} (φ(n - i) - φ(n - i - 1)) = φ(n) - φ(0)`. -/
lemma sum_range_sub_rev (φ : ℝ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (φ ((n : ℝ) - i) - φ ((n : ℝ) - i - 1)) = φ n - φ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h : ∀ i ∈ Finset.range n, φ (((n + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) -
        φ (((n + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) - 1) =
          φ ((n : ℝ) - i) - φ ((n : ℝ) - i - 1) := by
      intro i _
      push_cast
      ring_nf
    rw [Finset.sum_congr rfl h, ih]
    push_cast
    ring_nf

/-- Reversed telescoping sum with steps of two:
`∑_{i<n} (φ(n + 1 - i) - φ(n - 1 - i)) = φ(n + 1) + φ(n) - φ(1) - φ(0)`. -/
lemma sum_range_sub_rev_two (φ : ℝ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (φ ((n : ℝ) + 1 - i) - φ ((n : ℝ) - 1 - i)) =
      φ (n + 1) + φ n - φ 1 - φ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h : ∀ i ∈ Finset.range n, φ (((n + 1 : ℕ) : ℝ) + 1 - ((i + 1 : ℕ) : ℝ)) -
        φ (((n + 1 : ℕ) : ℝ) - 1 - ((i + 1 : ℕ) : ℝ)) =
          φ ((n : ℝ) + 1 - i) - φ ((n : ℝ) - 1 - i) := by
      intro i _
      push_cast
      ring_nf
    rw [Finset.sum_congr rfl h, ih]
    push_cast
    ring_nf

/-- For `f(u, t) = t` and `u₀ = 0` on nodes with `t_i = iτ` for `i ≤ j + 1`, the jumps of
size `τ` telescope: `U_{j+1} - U_j = τ K_{α+1}(jτ)`. -/
lemma ab1Seq_timeForcing_succ_sub_of_uniform (hα : 0 < α) {t : ℕ → ℝ} {τ : ℝ} {j : ℕ}
    (ht : ∀ i ≤ j + 1, t i = i * τ) :
    ab1Seq α t timeForcing 0 (j + 1) - ab1Seq α t timeForcing 0 j =
      τ * kernelInt α (j * τ) := by
  have ht0 : t 0 = 0 := by simpa using ht 0 (Nat.zero_le _)
  rw [ab1Seq_timeForcing_succ_sub hα ht0]
  have hterm : ∀ i ∈ Finset.range j, slopeWeight α t j i * (t (i + 1) - t i) =
      τ * ((fun x => kernelInt α (x * τ)) ((j : ℝ) - i) -
        (fun x => kernelInt α (x * τ)) ((j : ℝ) - i - 1)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [slopeWeight]
    rw [ht (j + 1) le_rfl, ht j (by omega), ht (i + 1) (by omega), ht i (by omega)]
    push_cast
    ring_nf
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_range_sub_rev (fun x => kernelInt α (x * τ)) j]
  simp [kernelInt_zero hα]

/-- For `f(u, t) = t` and `u₀ = 0` on nodes with `t_i = iτ` for `i ≤ k` and
`t_{k+1} = (k + 2)τ`, the jumps of size `τ` telescope in pairs:
`U_{k+1} - U_k = τ (K_{α+1}((k+1)τ) + K_{α+1}(kτ) - K_{α+1}(τ))`. -/
lemma ab1Seq_timeForcing_succ_sub_of_increase (hα : 0 < α) {t : ℕ → ℝ} {τ : ℝ} {k : ℕ}
    (ht : ∀ i ≤ k, t i = i * τ) (hnext : t (k + 1) = (k + 2) * τ) :
    ab1Seq α t timeForcing 0 (k + 1) - ab1Seq α t timeForcing 0 k =
      τ * (kernelInt α ((k + 1) * τ) + kernelInt α (k * τ) - kernelInt α τ) := by
  have ht0 : t 0 = 0 := by simpa using ht 0 (Nat.zero_le _)
  rw [ab1Seq_timeForcing_succ_sub hα ht0]
  have hterm : ∀ i ∈ Finset.range k, slopeWeight α t k i * (t (i + 1) - t i) =
      τ * ((fun x => kernelInt α (x * τ)) ((k : ℝ) + 1 - i) -
        (fun x => kernelInt α (x * τ)) ((k : ℝ) - 1 - i)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [slopeWeight]
    rw [hnext, ht k le_rfl, ht (i + 1) (by omega), ht i (by omega)]
    push_cast
    ring_nf
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_range_sub_rev_two (fun x => kernelInt α (x * τ)) k]
  simp [kernelInt_zero hα]

/-- **Remark 6.8**, the slopes next to `t_k`. Let `k ≥ 1` and `τ > 0`, and let the first
nodes of a mesh be `t_i = iτ` for `i ≤ k` and `t_{k+1} = t_k + 2τ`. For `f(u, t) = t` and
`u₀ = 0`, with `F = K_{α+1}`, `F(t) = t^α/Γ(1+α)`, the AB1 slopes on the two cells
adjoining `t_k` are `V_{k-1} = F(t_k - τ)` and `V_k = (F(t_k + τ) + F(t_k) - F(τ))/2`. -/
theorem single_increase_slopes (hα : 0 < α) {T : ℝ} (msh : Mesh T) {k : ℕ} (hk : 1 ≤ k)
    {τ : ℝ} (hτ : 0 < τ) (hnodes : ∀ i ≤ k, msh.t i = i * τ)
    (hnext : msh.t (k + 1) = msh.t k + 2 * τ) :
    msh.slope (ab1Seq α msh.t timeForcing 0) (k - 1) = kernelInt α (msh.t k - τ) ∧
      msh.slope (ab1Seq α msh.t timeForcing 0) k =
        (kernelInt α (msh.t k + τ) + kernelInt α (msh.t k) - kernelInt α τ) / 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have htk : msh.t (j + 1) = (j + 1) * τ := by rw [hnodes (j + 1) le_rfl]; push_cast; ring
  have hnext' : msh.t (j + 1 + 1) = ((j + 1 : ℕ) + 2) * τ := by
    rw [hnext, htk]; push_cast; ring
  constructor
  · have hd := ab1Seq_timeForcing_succ_sub_of_uniform hα (t := msh.t) (τ := τ) (j := j) hnodes
    have hh : msh.h j = τ := by
      simp only [Mesh.h]; rw [htk, hnodes j (by omega)]; ring
    simp only [Mesh.slope, Nat.add_sub_cancel]
    rw [hh, hd, smul_eq_mul, htk, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]
    congr 1
    ring
  · have hd := ab1Seq_timeForcing_succ_sub_of_increase hα (t := msh.t) (τ := τ) (k := j + 1)
      hnodes hnext'
    have hh : msh.h (j + 1) = 2 * τ := by
      simp only [Mesh.h]; rw [hnext]; ring
    simp only [Mesh.slope]
    rw [hh, hd, smul_eq_mul, htk]
    push_cast
    field_simp

/-- **Remark 6.8**, the second divided difference at `t_k`. Under the hypotheses of
`single_increase_slopes` with `k ≥ 2`, `V_k - V_{k-1} = -F(τ)/2 + O(τ)`; precisely,
`|2(V_k - V_{k-1})/(h_{k-1} + h_k)| ≥ τ^{α-1}/(3Γ(1+α)) - K_α(t_k - τ)`. -/
theorem single_increase_secondDiff_ge (hα0 : 0 < α) (hα1 : α < 1) {T : ℝ} (msh : Mesh T)
    {k : ℕ} (hk : 2 ≤ k) {τ : ℝ} (hτ : 0 < τ) (hnodes : ∀ i ≤ k, msh.t i = i * τ)
    (hnext : msh.t (k + 1) = msh.t k + 2 * τ) :
    τ ^ (α - 1) / (3 * Gamma (α + 1)) - kernel α (msh.t k - τ) ≤
      ‖msh.secondDiff (ab1Seq α msh.t timeForcing 0) k‖ := by
  obtain ⟨hV1, hV2⟩ := single_increase_slopes hα0 msh (by omega) hτ hnodes hnext
  set x := msh.t k - τ with hx
  have hx0 : 0 < x := by
    rw [hx, hnodes k le_rfl]
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have htk : msh.t k = x + τ := by rw [hx]; ring
  have hhk : msh.h k = 2 * τ := by simp only [Mesh.h]; rw [hnext]; ring
  have hhk1 : msh.h (k - 1) = τ := by
    simp only [Mesh.h]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k), hnodes k le_rfl, hnodes (k - 1) (by omega),
      Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    ring
  -- the tangent bounds for `F = K_{α+1}` at `x`
  have hb1 := kernelInt_add_sub_le_mul_kernel hα0 hα1.le hx0 hτ.le
  have hb2 := kernelInt_add_sub_le_mul_kernel hα0 hα1.le hx0 (by linarith : 0 ≤ 2 * τ)
  have hF : kernelInt α τ / τ = τ ^ (α - 1) / Gamma (α + 1) := by
    rw [kernelInt, rpow_sub_one hτ.ne']
    field_simp
  have hsd : msh.secondDiff (ab1Seq α msh.t timeForcing 0) k =
      2 / (3 * τ) * ((kernelInt α (x + 2 * τ) + kernelInt α (x + τ) - kernelInt α τ) / 2 -
        kernelInt α x) := by
    simp only [Mesh.secondDiff]
    rw [hV1, hV2, hhk, hhk1, htk, smul_eq_mul]
    congr 1
    · ring
    · ring_nf
  rw [hsd, Real.norm_eq_abs]
  have hlow : τ ^ (α - 1) / (3 * Gamma (α + 1)) - kernel α x ≤
      -(2 / (3 * τ) * ((kernelInt α (x + 2 * τ) + kernelInt α (x + τ) - kernelInt α τ) / 2 -
        kernelInt α x)) := by
    have h3 : τ ^ (α - 1) / (3 * Gamma (α + 1)) = kernelInt α τ / (3 * τ) := by
      rw [div_mul_eq_div_div_swap, mul_comm 3 τ, ← div_div, hF]
    rw [h3]
    have hexp : -(2 / (3 * τ) * ((kernelInt α (x + 2 * τ) + kernelInt α (x + τ) -
        kernelInt α τ) / 2 - kernelInt α x)) =
        kernelInt α τ / (3 * τ) - ((kernelInt α (x + 2 * τ) - kernelInt α x) +
          (kernelInt α (x + τ) - kernelInt α x)) / (3 * τ) := by
      field_simp
      ring
    rw [hexp]
    have hsum : ((kernelInt α (x + 2 * τ) - kernelInt α x) +
        (kernelInt α (x + τ) - kernelInt α x)) / (3 * τ) ≤ kernel α x := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  exact hlow.trans (neg_le_abs _)

/-- The nodes of Remark 6.8: with `τ = 1/(4m)`, `t_i = iτ` for `i ≤ 2m`, so that
`t_{2m} = 1/2`, and steps `2τ` after `t_{2m}`, so that `t_i = (2i - 2m)τ` for `i ≥ 2m`. -/
noncomputable def singleIncreaseNode (m i : ℕ) : ℝ :=
  if i ≤ 2 * m then i * (1 / (4 * m)) else (2 * i - 2 * m) * (1 / (4 * m))

/-- The mesh of Remark 6.8 on `[0, 1]`, for `m ≥ 1`: `3m` cells, with steps `τ = 1/(4m)` up
to `t_{2m} = 1/2` and steps `2τ` thereafter. -/
noncomputable def singleIncreaseMesh (m : ℕ) (hm : 0 < m) : Mesh 1 where
  N := 3 * m
  t := singleIncreaseNode m
  t_zero := by simp [singleIncreaseNode]
  t_last := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [singleIncreaseNode, ite_eq_right (show ¬ (3 * m ≤ 2 * m) by omega)]
    push_cast
    field_simp
    ring
  lt_succ := by
    intro i _
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hτ : 0 < 1 / (4 * (m : ℝ)) := by positivity
    simp only [singleIncreaseNode]
    by_cases h1 : i + 1 ≤ 2 * m
    · rw [ite_eq_left (by omega), ite_eq_left h1]
      push_cast
      nlinarith
    · rw [ite_eq_right h1]
      by_cases h2 : i ≤ 2 * m
      · rw [ite_eq_left h2]
        have hi : (i : ℝ) = 2 * m := by exact_mod_cast (show i = 2 * m by omega)
        push_cast
        rw [hi]
        nlinarith
      · rw [ite_eq_right h2]
        push_cast
        nlinarith

/-- The steps of the mesh of Remark 6.8 never decrease, so it satisfies (6.6) with `R = 1`
and Theorem 6.5 bounds its weighted slopes. -/
theorem singleIncreaseMesh_h_le (m : ℕ) (hm : 0 < m) (i : ℕ) :
    (singleIncreaseMesh m hm).h i ≤ (singleIncreaseMesh m hm).h (i + 1) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hτ : 0 < 1 / (4 * (m : ℝ)) := by positivity
  show singleIncreaseNode m (i + 1) - singleIncreaseNode m i ≤
    singleIncreaseNode m (i + 1 + 1) - singleIncreaseNode m (i + 1)
  simp only [singleIncreaseNode]
  by_cases h1 : i + 1 + 1 ≤ 2 * m
  · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left (by omega)]
    push_cast
    nlinarith
  · rw [ite_eq_right h1]
    by_cases h2 : i + 1 ≤ 2 * m
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
      have hi : (i : ℝ) + 1 = 2 * m := by exact_mod_cast (show i + 1 = 2 * m by omega)
      push_cast
      rw [hi]
      nlinarith
    · rw [ite_eq_right h2]
      by_cases h3 : i ≤ 2 * m
      · rw [ite_eq_left h3]
        have hi : (i : ℝ) = 2 * m := by exact_mod_cast (show i = 2 * m by omega)
        push_cast
        rw [hi]
        nlinarith
      · rw [ite_eq_right h3]
        push_cast
        nlinarith

/-- **Remark 6.8**, quantitative form. On the mesh of Remark 6.8 with `m ≥ 1`, `k = 2m` and
`τ = 1/(4m)`, the AB1 values for `f(u, t) = t` and `u₀ = 0` satisfy
`t_{k+1}^{2-α} |2(V_k - V_{k-1})/(h_{k-1} + h_k)| ≥ 2^{α-2}((4m)^{1-α}/(3Γ(1+α)) - K_α(1/4))`. -/
theorem single_increase_weighted_ge (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) (hm : 0 < m) :
    (1 / 2) ^ (2 - α) * ((4 * m) ^ (1 - α) / (3 * Gamma (α + 1)) - kernel α (1 / 4)) ≤
      (singleIncreaseMesh m hm).t (2 * m + 1) ^ (2 - α) *
        ‖(singleIncreaseMesh m hm).secondDiff
          (ab1Seq α (singleIncreaseMesh m hm).t timeForcing 0) (2 * m)‖ := by
  set msh := singleIncreaseMesh m hm with hmsh
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h4m : (0 : ℝ) < 4 * m := by linarith
  set τ : ℝ := 1 / (4 * m) with hτdef
  have hτ : 0 < τ := by positivity
  have hnodes : ∀ i ≤ 2 * m, msh.t i = i * τ := fun i hi => ite_eq_left hi
  have htk : msh.t (2 * m) = 1 / 2 := by
    rw [hnodes _ le_rfl, hτdef]; push_cast; field_simp; ring
  have hnext : msh.t (2 * m + 1) = msh.t (2 * m) + 2 * τ := by
    show singleIncreaseNode m (2 * m + 1) = _
    rw [htk, singleIncreaseNode, ite_eq_right (by omega), hτdef]
    push_cast
    field_simp
    ring
  have hlow := single_increase_secondDiff_ge hα0 hα1 msh (k := 2 * m) (by omega) hτ hnodes
    hnext
  -- `τ^{α-1} = (4m)^{1-α}` and `K_α(t_k - τ) ≤ K_α(1/4)`
  have hτpow : τ ^ (α - 1) = (4 * (m : ℝ)) ^ (1 - α) := by
    rw [hτdef, one_div, inv_rpow h4m.le, ← rpow_neg h4m.le]
    congr 1
    ring
  have hquarter : (1 : ℝ) / 4 ≤ msh.t (2 * m) - τ := by
    rw [htk, hτdef, div_sub_div _ _ (by norm_num) h4m.ne', div_le_div_iff₀ (by norm_num)
      (by positivity)]
    nlinarith
  have hK := kernel_le_kernel hα0 hα1.le (by norm_num : (0 : ℝ) < 1 / 4) hquarter
  rw [hτpow] at hlow
  set B := (4 * (m : ℝ)) ^ (1 - α) / (3 * Gamma (α + 1)) - kernel α (1 / 4) with hB
  have hBle : B ≤ ‖msh.secondDiff (ab1Seq α msh.t timeForcing 0) (2 * m)‖ := by
    rw [hB]; linarith
  have htk1 : 1 / 2 ≤ msh.t (2 * m + 1) := by rw [hnext, htk]; linarith
  have hpow : (1 / 2 : ℝ) ^ (2 - α) ≤ msh.t (2 * m + 1) ^ (2 - α) :=
    rpow_le_rpow (by norm_num) htk1 (by linarith)
  have hp0 : 0 ≤ (1 / 2 : ℝ) ^ (2 - α) := rpow_nonneg (by norm_num) _
  rcases le_or_gt B 0 with hB0 | hB0
  · calc (1 / 2 : ℝ) ^ (2 - α) * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0 hB0
      _ ≤ _ := mul_nonneg (rpow_nonneg (by linarith) _) (norm_nonneg _)
  · calc (1 / 2 : ℝ) ^ (2 - α) * B ≤ msh.t (2 * m + 1) ^ (2 - α) * B :=
          mul_le_mul_of_nonneg_right hpow hB0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hBle (rpow_nonneg (by linarith) _)

/-- **Remark 6.8**, divergence. For each `C` and all sufficiently large `m`, the weighted
second divided difference `t_{k+1}^{2-α} |2(V_k - V_{k-1})/(h_{k-1} + h_k)|` at `k = 2m` on
the mesh of Remark 6.8 is at least `C`, for `f(u, t) = t` and `u₀ = 0`. -/
theorem single_increase_tendsto (hα0 : 0 < α) (hα1 : α < 1) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ hm : 0 < m, C ≤ (singleIncreaseMesh m hm).t (2 * m + 1) ^ (2 - α) *
      ‖(singleIncreaseMesh m hm).secondDiff
        (ab1Seq α (singleIncreaseMesh m hm).t timeForcing 0) (2 * m)‖ := by
  have hlim : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (2 - α) *
      ((4 * (m : ℝ)) ^ (1 - α) / (3 * Gamma (α + 1)) - kernel α (1 / 4))) atTop atTop := by
    apply Tendsto.const_mul_atTop (rpow_pos_of_pos (by norm_num) _)
    apply tendsto_atTop_add_const_right _ (-kernel α (1 / 4))
    exact Tendsto.atTop_div_const (by have := Gamma_add_one_pos hα0; positivity)
      ((tendsto_rpow_atTop (by linarith)).comp
        (Tendsto.const_mul_atTop four_pos tendsto_natCast_atTop_atTop))
  filter_upwards [hlim.eventually_ge_atTop C] with m hmC hm
  exact hmC.trans (single_increase_weighted_ge hα0 hα1 m hm)

/-- **Remark 6.8.** For `f(u, t) = t`, `u₀ = 0` and `T = 1`, the weighted second divided
differences of the AB1 values on the meshes of Remark 6.8 (steps `τ = 1/(4m)` up to
`t_{2m} = 1/2` and `2τ` thereafter) are not bounded independently of `m`: no bound
`SecondDiffBound`, which Theorem 6.7 gives on smoothly graded meshes, holds for all `m`. -/
theorem single_increase_unbounded (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ ∃ C, ∀ m (hm : 0 < m), SecondDiffBound α (singleIncreaseMesh m hm)
      (ab1Seq α (singleIncreaseMesh m hm).t timeForcing 0) C := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hmC, hm1⟩ :=
    ((single_increase_tendsto hα0 hα1 (C + 1)).and (eventually_ge_atTop 1)).exists
  have h1 := hmC (by omega)
  have h2 := hC m (by omega) (2 * m) (by omega) (show 2 * m < 3 * m by omega)
  linarith

/-! ## Corollary 6.4: the example `f(u, t) = u`, `u₀ = 1` -/

/-- `f(u, t) = u` is `C¹` near the graph of every function. -/
theorem stateForcing_c1NearGraph (T : ℝ) (u : ℝ → ℝ) : C1NearGraph T stateForcing u := by
  refine ⟨univ, isOpen_univ, fun _ _ => mem_univ _, ?_⟩
  have h : Function.uncurry stateForcing = Prod.fst := by
    funext q
    rfl
  rw [h]
  exact contDiff_fst.contDiffOn

/-- Lemma 2.6 for `f(u, t) = u` and `u₀ = 1`: with `g(t) = f(u(t), t) = u(t)`,
`t^{1-α} g'(t) → ∂f/∂u(u₀, 0) f(u₀, 0)/Γ(α) = 1/Γ(α)` as `t → 0⁺`. -/
theorem stateForcing_weighted_deriv_tendsto (hα0 : 0 < α) (hα1 : α < 1) {T : ℝ} (hT : 0 < T)
    {u : ℝ → ℝ} (hu : IsVolterraSolution α T stateForcing 1 u)
    (hsol : SolutionRegularity 1 α T u) :
    Tendsto (fun t => t ^ (1 - α) * deriv (fun s => stateForcing (u s) s) t) (𝓝[>] 0)
      (𝓝 (Gamma α)⁻¹) := by
  have h := (initial_asymptotics hα0 hα1 hT hu (stateForcing_c1NearGraph T u) hsol).2
  have hid : (fun x : ℝ => stateForcing x 0) = id := by
    funext x
    rfl
  have hval : (Gamma α)⁻¹ • (fderiv ℝ (fun x => stateForcing x 0) 1) (stateForcing 1 0) =
      (Gamma α)⁻¹ := by
    rw [hid, fderiv_id]
    simp [stateForcing]
  rw [hval] at h
  simpa only [smul_eq_mul] using h

/-- A mesh of `[0, T]` with `T > 0` has at least one cell. -/
lemma mesh_N_pos {T : ℝ} (hT : 0 < T) (msh : Mesh T) : 0 < msh.N := by
  rcases Nat.eq_zero_or_pos msh.N with h0 | h0
  · have := msh.t_last
    rw [h0, msh.t_zero] at this
    linarith
  · exact h0

/-- **Corollary 6.4**, the example. Let `u` solve `ᶜDᵅ u = u`, `u(0) = 1` (so `f(u, t) = u`
and `u₀ = 1`), and assume (Sol_1) for `u`. On every mesh and for all nodal values `U`, the
slope `H_0 = (G_1 - G_0)/h_0` of `I_h G` on the first cell is a constant, while
`t^{1-α} g'(t) → 1/Γ(α)`. Hence for each `ε > 0` there is `s` in the first cell with
`s^{1-α} |g'(s) - H_0| ≥ 1/Γ(α) - ε`. -/
theorem forcing_derivative_first_cell (hα0 : 0 < α) (hα1 : α < 1) {T : ℝ} (hT : 0 < T)
    {u : ℝ → ℝ} (hu : IsVolterraSolution α T stateForcing 1 u)
    (hsol : SolutionRegularity 1 α T u) (msh : Mesh T) (U : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Ioo (msh.t 0) (msh.t 1), (Gamma α)⁻¹ - ε ≤
      s ^ (1 - α) * ‖deriv (fun r => stateForcing (u r) r) s -
        msh.slope (fun j => stateForcing (U j) (msh.t j)) 0‖ := by
  set H := msh.slope (fun j => stateForcing (U j) (msh.t j)) 0
  have hlim := stateForcing_weighted_deriv_tendsto hα0 hα1 hT hu hsol
  have hH : Tendsto (fun t : ℝ => t ^ (1 - α) * H) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (continuousAt_rpow_const 0 (1 - α) (Or.inr (by linarith))).tendsto
    rw [zero_rpow (by linarith : (1 - α) ≠ 0)] at h0
    simpa using (h0.mono_left nhdsWithin_le_nhds).mul_const H
  have hdiff := (hlim.sub hH).abs
  rw [sub_zero, abs_of_pos (inv_pos.mpr (Gamma_pos_of_pos hα0))] at hdiff
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (Gamma α)⁻¹ - ε <
      |t ^ (1 - α) * deriv (fun s => stateForcing (u s) s) t - t ^ (1 - α) * H| :=
    hdiff.eventually (lt_mem_nhds (by linarith))
  have ht1 : 0 < msh.t 1 := by
    have := msh.lt_succ 0 (mesh_N_pos hT msh)
    rwa [msh.t_zero] at this
  obtain ⟨s, hs1, hs2⟩ := (hev1.and (Ioo_mem_nhdsGT ht1)).exists
  refine ⟨s, by rwa [msh.t_zero], ?_⟩
  rw [← mul_sub, abs_mul, abs_of_pos (rpow_pos_of_pos hs2.1 _), ← Real.norm_eq_abs] at hs1
  exact hs1.le

/-- **Corollary 6.4**, the example: `E_h ≥ 1/Γ(α)`. For `f(u, t) = u` and `u₀ = 1`, if the
weighted error of the forcing derivative is at most `C` on some mesh
(`ForcingDerivativeBound`), then `C ≥ 1/Γ(α)`, whatever the nodal values `U`. -/
theorem forcing_derivative_bound_ge (hα0 : 0 < α) (hα1 : α < 1) {T : ℝ} (hT : 0 < T)
    {u : ℝ → ℝ} (hu : IsVolterraSolution α T stateForcing 1 u)
    (hsol : SolutionRegularity 1 α T u) (msh : Mesh T) (U : ℕ → ℝ) {C : ℝ}
    (hC : ForcingDerivativeBound α msh stateForcing u U C) : (Gamma α)⁻¹ ≤ C := by
  by_contra h
  have hlt : C < (Gamma α)⁻¹ := not_le.mp h
  obtain ⟨s, hs, hle⟩ := forcing_derivative_first_cell hα0 hα1 hT hu hsol msh U
    (ε := ((Gamma α)⁻¹ - C) / 2) (by linarith)
  have := hC 0 (mesh_N_pos hT msh) s hs
  linarith

/-- **Corollary 6.4**, the example on uniform meshes: for `f(u, t) = u` and `u₀ = 1`, the AB1
values on the uniform mesh with `N` cells have `E_τ ≥ 1/Γ(α)`, for every `N`. -/
theorem uniform_forcing_derivative_bound_ge (hα0 : 0 < α) (hα1 : α < 1) {T : ℝ} (hT : 0 < T)
    {u : ℝ → ℝ} (hu : IsVolterraSolution α T stateForcing 1 u)
    (hsol : SolutionRegularity 1 α T u) (N : ℕ) (hN : 0 < N) {C : ℝ}
    (hC : ForcingDerivativeBound α (uniformMesh hT N hN) stateForcing u
      (ab1Seq α (uniformMesh hT N hN).t stateForcing 1) C) :
    (Gamma α)⁻¹ ≤ C :=
  forcing_derivative_bound_ge hα0 hα1 hT hu hsol _ _ hC

end CaputoDiffEq.CounterexamplesAB1
