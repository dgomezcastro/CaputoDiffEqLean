import CaputoDiffEq.Regularity
import CaputoDiffEq.Convergence
import CaputoDiffEq.Defect

/-!
# Convergence of derivatives (Section 6)

On cell `i` the derivative of the piecewise linear interpolant `u_h = I_h U` is the
slope `V_i = (U_{i+1} - U_i)/h_i`. With `S(t) = f(u₀, 0) t^α / Γ(1 + α)`, the derivative
of the corrected reconstruction `u_h + S - I_h S` on cell `i` is
`V_i + S'(t) - (S(t_{i+1}) - S(t_i))/h_i`.

Proved here:

* `ab1Seq_const`: for constant forcing the AB1 values are exact;
* `ab1_constant_first_cell` (Remark 6.2): for constant forcing `c`, the weighted error
  `t^{1-α}(u_h' - u')` on the first cell tends to `-c/Γ(α)` as `t → 0⁺`, on every mesh;
* `holder_of_weighted_derivative`: a weighted bound `t^{1-α} |g' - H_i| ≤ E_h` on a cell
  gives `[g]_{C^α} ≤ h_i^{1-α} |H_i| + E_h/α`, the Hölder estimate of Corollary 6.4 and
  Theorem 6.5.
* `away_from_zero_of_equicontinuous`: slopes that are uniformly equicontinuous away from
  zero converge to `u'` there when the nodal values converge uniformly;
  `derivativeConvergence_of_away_from_zero` adds the weighted convergence near zero.
* Theorem 6.1 (`ab1_uniform_derivatives`), Corollaries 6.3 (`ab1_uniform_corrected`) and
  6.4 (`ab1_uniform_forcing_derivative`), Theorem 6.5 (`ab1_nonuniform_derivatives`) and
  Theorem 6.7 (`ab1_smooth_mesh_second_differences`). Theorems 6.9 and 6.10 are proved in
  `CaputoDiffEq.DerivativesAM2PC`.

The convergence statements are formulated for a sequence of meshes `ms ℓ` whose largest
step tends to zero (`Refining`).

The regularity hypothesis (Reg) asks for `f ∈ C²` with bounded first and second
derivatives on an open set containing `Q × [0, T]`, for a bounded convex set `Q`
containing the exact solution and all computed values (and predictors, for PC). The
regularity of the exact solution enters as the hypothesis `SolutionRegularity 1 α T u`,
which is (Sol_1) of the manuscript. Under (Reg), Theorem 2.2 (the axiom `regularity`, with
`regularityHyp_of_regHyp`) provides it, but no proof here uses that axiom: the results that
need (Sol_1) assume it. Theorems 6.1 and 6.5 and Corollaries 6.3 and 6.4 assume (Reg) and
(Sol_1); Theorem 6.7 assumes only (Reg). The states lie in a finite-dimensional space, as in
the manuscript.
-/

open Real Set Filter Topology

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

/-! ### Definitions -/

/-- Hypothesis (Reg): `f ∈ C²` with bounded first and second derivatives on an open set
containing `Q × [0, T]`. -/
def RegHyp (f : E → ℝ → E) (Q : Set E) (T : ℝ) : Prop :=
  ∃ O : Set (E × ℝ), IsOpen O ∧ Q ×ˢ Icc 0 T ⊆ O ∧
    ContDiffOn ℝ 2 (Function.uncurry f) O ∧ ∃ C : ℝ, ∀ p ∈ O,
      ‖fderiv ℝ (Function.uncurry f) p‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (Function.uncurry f) p‖ ≤ C

/-- The slope `V_i = (U_{i+1} - U_i)/h_i` of the nodal values on cell `i`. -/
noncomputable def Mesh.slope (m : Mesh T) (U : ℕ → E) (i : ℕ) : E :=
  (m.h i)⁻¹ • (U (i + 1) - U i)

/-- The second divided difference `2 (V_k - V_{k-1}) / (h_{k-1} + h_k)`. On a uniform
mesh it equals `(U_{k+1} - 2U_k + U_{k-1})/τ²`. -/
noncomputable def Mesh.secondDiff (m : Mesh T) (U : ℕ → E) (k : ℕ) : E :=
  (2 / (m.h (k - 1) + m.h k)) • (m.slope U k - m.slope U (k - 1))

/-- The weighted slope bound `max_{i<N} t_{i+1}^{1-α} |V_i| ≤ C`. -/
def SlopeBound (α : ℝ) (m : Mesh T) (U : ℕ → E) (C : ℝ) : Prop :=
  ∀ i < m.N, m.t (i + 1) ^ (1 - α) * ‖m.slope U i‖ ≤ C

/-- The weighted second-difference bound
`max_{1≤k<N} t_{k+1}^{2-α} |2(V_k - V_{k-1})/(h_{k-1} + h_k)| ≤ C`. -/
def SecondDiffBound (α : ℝ) (m : Mesh T) (U : ℕ → E) (C : ℝ) : Prop :=
  ∀ k, 1 ≤ k → k < m.N → m.t (k + 1) ^ (2 - α) * ‖m.secondDiff U k‖ ≤ C

/-- The weighted error of the forcing derivative is at most `C`:
`E_h = ‖t^{1-α}(g' - (I_h G)')‖_∞ ≤ C`, where `g(t) = f(u(t), t)`, `G_i = f(U_i, t_i)`
and `(I_h G)' = H_i = (G_{i+1} - G_i)/h_i` on cell `i`. -/
def ForcingDerivativeBound (α : ℝ) (m : Mesh T) (f : E → ℝ → E) (u : ℝ → E) (U : ℕ → E)
    (C : ℝ) : Prop :=
  ∀ i < m.N, ∀ s ∈ Ioo (m.t i) (m.t (i + 1)),
    s ^ (1 - α) * ‖deriv (fun r => f (u r) r) s - m.slope (fun j => f (U j) (m.t j)) i‖ ≤ C

/-- The largest step of the meshes `ms ℓ` tends to zero. -/
def Refining (ms : ℕ → Mesh T) : Prop :=
  ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ i < (ms ℓ).N, (ms ℓ).h i ≤ η

/-- The derivatives of the interpolants converge: `u_h' → u'` in `L^∞(δ, T)` for each
`δ > 0`, and `t^{1-α+ε}(u_h' - u') → 0` in `L^∞(0, T)` for each `ε > 0`. -/
structure DerivativeConvergence (α : ℝ) (ms : ℕ → Mesh T) (U : ℕ → ℕ → E) (u : ℝ → E) :
    Prop where
  away_from_zero : ∀ δ > 0, ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ i < (ms ℓ).N,
    ∀ s ∈ Ioo ((ms ℓ).t i) ((ms ℓ).t (i + 1)), δ ≤ s →
      ‖(ms ℓ).slope (U ℓ) i - deriv u s‖ ≤ η
  weighted : ∀ ε > 0, ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ i < (ms ℓ).N,
    ∀ s ∈ Ioo ((ms ℓ).t i) ((ms ℓ).t (i + 1)),
      s ^ (1 - α + ε) * ‖(ms ℓ).slope (U ℓ) i - deriv u s‖ ≤ η

/-- The derivative of the corrected reconstruction `u_h + S - I_h S` converges with weight
`t^{1-α}`: `‖t^{1-α}((u_h + S - I_h S)' - u')‖_{L^∞(0,T)} → 0`. -/
def CorrectedConvergence (α : ℝ) (ms : ℕ → Mesh T) (U : ℕ → ℕ → E) (u S : ℝ → E) : Prop :=
  ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ i < (ms ℓ).N, ∀ s ∈ Ioo ((ms ℓ).t i) ((ms ℓ).t (i + 1)),
    s ^ (1 - α) * ‖(ms ℓ).slope (U ℓ) i + deriv S s -
      (ms ℓ).slope (fun j => S ((ms ℓ).t j)) i - deriv u s‖ ≤ η

/-- The leading singular term `S(t) = f(u₀, 0) t^α / Γ(1 + α)`. -/
noncomputable def leadingTerm (α : ℝ) (f : E → ℝ → E) (u0 : E) (t : ℝ) : E :=
  kernelInt α t • f u0 0

/-- The uniform mesh `t_i = iT/N`. -/
noncomputable def uniformMesh (hT : 0 < T) (N : ℕ) (hN : 0 < N) : Mesh T :=
  gradedMesh hT 1 one_pos N hN

/-- A mesh map as in (6.7): `φ ∈ C[0, T] ∩ C³(0, T]`, `φ(0) = 0`, `φ(T) = T`, and for
some `r ≥ 1` and `c, C > 0`, `c x^{r-1} ≤ φ'(x) ≤ C x^{r-1}` and `|φ^{(j)}(x)| ≤ C x^{r-j}`
for `j = 2, 3` and `0 < x ≤ T`. -/
structure SmoothMeshMap (T : ℝ) (φ : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn φ (Icc 0 T)
  contDiffOn : ContDiffOn ℝ 3 φ (Ioc 0 T)
  map_zero : φ 0 = 0
  map_T : φ T = T
  bounds : ∃ r ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x ∈ Ioc 0 T,
    c * x ^ (r - 1) ≤ derivWithin φ (Ioc 0 T) x ∧ derivWithin φ (Ioc 0 T) x ≤ C * x ^ (r - 1) ∧
      |iteratedDerivWithin 2 φ (Ioc 0 T) x| ≤ C * x ^ (r - 2) ∧
      |iteratedDerivWithin 3 φ (Ioc 0 T) x| ≤ C * x ^ (r - 3)

/-! ### Proved results -/

lemma hasDerivAt_kernelInt (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (kernelInt α) (kernel α t) t := by
  have h := (hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).div_const (Gamma (α + 1))
  have hfun : kernelInt α = fun x => x ^ α / Gamma (α + 1) := rfl
  rw [hfun]
  convert h using 1
  rw [kernel, Gamma_add_one hα.ne']
  have := (Gamma_pos_of_pos hα).ne'
  field_simp

/-- For constant forcing `f ≡ c`, the AB1 values are exact: `U_n = u₀ + K_{α+1}(t_n) c`. -/
theorem ab1Seq_const (hα : 0 < α) (m : Mesh T) (u0 c : E) (n : ℕ) :
    ab1Seq α m.t (fun _ _ => c) u0 n = u0 + kernelInt α (m.t n) • c := by
  cases n with
  | zero => rw [ab1Seq, m.t_zero, kernelInt_zero hα, zero_smul, add_zero]
  | succ k =>
    rw [ab1Seq_succ]
    simp only [ab1Sum]
    rw [← Finset.sum_smul, m.sum_ab1Weight hα]

/-- **Remark 6.2** (obstruction at the critical weight). For constant forcing `f ≡ c`, the
exact solution is `u(t) = u₀ + K_{α+1}(t) c`, and on every mesh the weighted error of the
AB1 interpolant on the first cell satisfies `t^{1-α}(u_h'(t) - u'(t)) → -c/Γ(α)` as
`t → 0⁺`. Hence `‖t^{1-α}(u_h' - u')‖_{L^∞(0,T)} ≥ |c|/Γ(α)` for every mesh. -/
theorem ab1_constant_first_cell (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T) (u0 c : E) :
    Tendsto (fun t => t ^ (1 - α) • (m.slope (ab1Seq α m.t (fun _ _ => c) u0) 0 -
        deriv (fun s => u0 + kernelInt α s • c) t)) (𝓝[>] 0) (𝓝 ((-(Gamma α)⁻¹) • c)) := by
  have ht1 : m.h 0 = m.t 1 := by simp [Mesh.h, m.t_zero]
  have hslope : m.slope (ab1Seq α m.t (fun _ _ => c) u0) 0 =
      ((m.t 1)⁻¹ * kernelInt α (m.t 1)) • c := by
    show (m.h 0)⁻¹ • (ab1Seq α m.t (fun _ _ => c) u0 1 - ab1Seq α m.t (fun _ _ => c) u0 0) = _
    rw [ab1Seq_const hα0, ab1Seq_const hα0, m.t_zero, kernelInt_zero hα0, zero_smul, add_zero,
      add_sub_cancel_left, smul_smul, ht1]
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      deriv (fun s => u0 + kernelInt α s • c) t = kernel α t • c := fun t ht =>
    (((hasDerivAt_kernelInt hα0 ht).smul_const c).const_add u0).deriv
  have hlim : Tendsto (fun t : ℝ => (t ^ (1 - α) * ((m.t 1)⁻¹ * kernelInt α (m.t 1)) -
      (Gamma α)⁻¹) • c) (𝓝[>] 0) (𝓝 ((-(Gamma α)⁻¹) • c)) := by
    have h0 : Tendsto (fun t : ℝ => t ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
      have := (continuousAt_rpow_const 0 (1 - α) (Or.inr (by linarith))).tendsto
      rw [zero_rpow (by linarith : (1 - α) ≠ 0)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := ((h0.mul_const ((m.t 1)⁻¹ * kernelInt α (m.t 1))).sub_const (Gamma α)⁻¹).smul_const c
    simpa using this
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  have ht' : (0 : ℝ) < t := ht
  beta_reduce
  rw [hslope, hderiv t ht, ← sub_smul, smul_smul, kernel, mul_sub, mul_div_assoc',
    ← rpow_add ht', show 1 - α + (α - 1) = (0 : ℝ) by ring, rpow_zero, one_div]

/-- A weighted derivative bound gives a Hölder bound. Let `0 ≤ a`, let `g` be continuous on
`[a, b]` and differentiable on `(a, b)`, and let `H` be a fixed vector with
`t^{1-α} |g'(t) - H| ≤ E_h` on `(a, b)`. Then for `a ≤ r ≤ s ≤ b`,
`|g(s) - g(r)| ≤ ((b - a)^{1-α} |H| + E_h/α) (s - r)^α`.

On cell `i`, with `H = H_i = (G_{i+1} - G_i)/h_i`, this is the estimate
`[g]_{C^α(I_i)} ≤ h_i^{1-α} |H_i| + E_h/α` of Corollary 6.4 and Theorem 6.5. -/
theorem holder_of_weighted_derivative {g g' : ℝ → E} {H : E} {a b Eh : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (ha : 0 ≤ a) (hEh : 0 ≤ Eh) (hg : ContinuousOn g (Icc a b))
    (hg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hbound : ∀ x ∈ Ioo a b, x ^ (1 - α) * ‖g' x - H‖ ≤ Eh) :
    ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, r ≤ s →
      ‖g s - g r‖ ≤ ((b - a) ^ (1 - α) * ‖H‖ + Eh / α) * (s - r) ^ α := by
  intro r hr s hs hrs
  rcases eq_or_lt_of_le hrs with hEq | hlt
  · subst hEq
    simp [zero_rpow hα0.ne']
  have hr0 : 0 ≤ r := ha.trans hr.1
  -- Comparison on `[r', s]` for `r < r' ≤ s`, where `g` is differentiable.
  have step1 : ∀ r' ∈ Ioc r s,
      ‖(g s - s • H) - (g r' - r' • H)‖ ≤ Eh * (s ^ α - r' ^ α) / α := by
    intro r' hr'
    have hr'pos : 0 < r' := lt_of_le_of_lt hr0 hr'.1
    have hsub : Icc r' s ⊆ Icc a b := Icc_subset_Icc (hr.1.trans hr'.1.le) hs.2
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun x => (g x - x • H) - (g r' - r' • H)) (f' := fun x => g' x - H)
      (B := fun x => Eh * (x ^ α - r' ^ α) / α) (B' := fun x => Eh * x ^ (α - 1))
      ?_ ?_ ?_ ?_ ?_ ?_ ⟨hr'.2, le_rfl⟩
    · exact ((hg.mono hsub).sub (continuousOn_id.smul continuousOn_const)).sub continuousOn_const
    · intro x hx
      have hxab : x ∈ Ioo a b :=
        ⟨lt_of_le_of_lt hr.1 (lt_of_lt_of_le hr'.1 hx.1), lt_of_lt_of_le hx.2 hs.2⟩
      have h1 := ((hg' x hxab).sub ((hasDerivAt_id x).smul_const H)).sub_const (g r' - r' • H)
      simp only [one_smul] at h1
      exact h1.hasDerivWithinAt
    · simp
    · exact ((continuous_const.mul ((continuous_rpow_const hα0.le).sub continuous_const)).div_const
        α).continuousOn
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hr'pos hx.1
      have h1 := (((hasDerivAt_rpow_const (p := α) (Or.inl hx0.ne')).sub_const (r' ^ α)).const_mul
        Eh).div_const α
      convert h1.hasDerivWithinAt using 1
      field_simp
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hr'pos hx.1
      have hxab : x ∈ Ioo a b :=
        ⟨lt_of_le_of_lt hr.1 (lt_of_lt_of_le hr'.1 hx.1), lt_of_lt_of_le hx.2 hs.2⟩
      have hone : x ^ (α - 1) * x ^ (1 - α) = 1 := by
        rw [← rpow_add hx0, show α - 1 + (1 - α) = (0 : ℝ) by ring, rpow_zero]
      calc ‖g' x - H‖ = x ^ (α - 1) * (x ^ (1 - α) * ‖g' x - H‖) := by
            rw [← mul_assoc, hone, one_mul]
        _ ≤ x ^ (α - 1) * Eh := mul_le_mul_of_nonneg_left (hbound x hxab) (rpow_nonneg hx0.le _)
        _ = Eh * x ^ (α - 1) := mul_comm _ _
  -- Let `r' → r⁺`.
  have step2 : ‖(g s - s • H) - (g r - r • H)‖ ≤ Eh * (s ^ α - r ^ α) / α := by
    have hmem : Icc a b ∈ 𝓝[>] r :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT hlt) (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc hr.1 hs.2))
    have hgr : ContinuousWithinAt g (Ioi r) r := (hg r hr).mono_of_mem_nhdsWithin hmem
    have hl : Tendsto (fun r' => ‖(g s - s • H) - (g r' - r' • H)‖) (𝓝[>] r)
        (𝓝 ‖(g s - s • H) - (g r - r • H)‖) :=
      ((continuousWithinAt_const.sub (hgr.sub
        (continuousWithinAt_id.smul continuousWithinAt_const))).norm).tendsto
    have hR : Tendsto (fun r' => Eh * (s ^ α - r' ^ α) / α) (𝓝[>] r)
        (𝓝 (Eh * (s ^ α - r ^ α) / α)) :=
      (((continuous_const.mul (continuous_const.sub (continuous_rpow_const hα0.le))).div_const
        α).tendsto r).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hl hR (Filter.eventually_of_mem (Ioc_mem_nhdsGT hlt) step1)
  have hsr : 0 < s - r := sub_pos.mpr hlt
  have hpow : s ^ α - r ^ α ≤ (s - r) ^ α := by
    have := rpow_add_le_add_rpow hr0 hsr.le hα0.le hα1
    rw [add_sub_cancel] at this
    linarith
  have hlin : s - r ≤ (b - a) ^ (1 - α) * (s - r) ^ α := by
    have hsplit : s - r = (s - r) ^ (1 - α) * (s - r) ^ α := by
      rw [← rpow_add hsr, show 1 - α + α = (1 : ℝ) by ring, rpow_one]
    calc s - r = (s - r) ^ (1 - α) * (s - r) ^ α := hsplit
      _ ≤ (b - a) ^ (1 - α) * (s - r) ^ α := by
          apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hsr.le _)
          exact rpow_le_rpow hsr.le (by linarith [hr.1, hs.2]) (by linarith)
  have hdecomp : g s - g r = ((g s - s • H) - (g r - r • H)) + (s - r) • H := by
    rw [sub_smul]
    abel
  calc ‖g s - g r‖ ≤ ‖(g s - s • H) - (g r - r • H)‖ + ‖(s - r) • H‖ := by
        rw [hdecomp]
        exact norm_add_le _ _
    _ ≤ Eh * (s - r) ^ α / α + (b - a) ^ (1 - α) * (s - r) ^ α * ‖H‖ := by
        apply add_le_add
        · calc _ ≤ Eh * (s ^ α - r ^ α) / α := step2
            _ ≤ Eh * (s - r) ^ α / α :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hEh) hα0.le
        · rw [norm_smul, Real.norm_of_nonneg hsr.le]
          exact mul_le_mul_of_nonneg_right hlin (norm_nonneg _)
    _ = ((b - a) ^ (1 - α) * ‖H‖ + Eh / α) * (s - r) ^ α := by ring

/-- Hypothesis (Reg) gives the hypotheses of Theorem 2.2 with `m = 1` for every solution
with values in `Q`. -/
theorem regularityHyp_of_regHyp {f : E → ℝ → E} {Q : Set E} {u : ℝ → E}
    (hreg : RegHyp f Q T) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) : RegularityHyp 1 T f u := by
  obtain ⟨O, hO, hQO, hf, -⟩ := hreg
  refine ⟨O, hO, fun t ht => hQO ⟨huQ t ht, ht⟩, hf.of_le (by norm_num), ?_⟩
  intro j hj x hx
  have h2 : ContDiffAt ℝ 2 (Function.uncurry f) x := hf.contDiffAt (hO.mem_nhds hx)
  have h1 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ j (Function.uncurry f)) x :=
    h2.iteratedFDeriv_right (by norm_cast; omega)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

/-- Hypothesis (Reg) makes `f` `C¹` near the graph of every solution with values in `Q`. -/
theorem c1NearGraph_of_regHyp {f : E → ℝ → E} {Q : Set E} {u : ℝ → E}
    (hreg : RegHyp f Q T) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) : C1NearGraph T f u := by
  obtain ⟨O, hO, hQO, hf, -⟩ := hreg
  exact ⟨O, hO, fun t ht => hQO ⟨huQ t ht, ht⟩, hf.of_le (by norm_num)⟩

/-! ### Convergence of slopes -/

/-- If every step of `m` is at most `θ`, then each `c ∈ [0, T)` satisfies `t_p ≤ c < t_p + θ`
for some `p < N`. -/
lemma Mesh.exists_node_le_lt_add (m : Mesh T) {θ c : ℝ} (hθ : ∀ i < m.N, m.h i ≤ θ)
    (hc0 : 0 ≤ c) (hcT : c < T) : ∃ p < m.N, m.t p ≤ c ∧ c < m.t p + θ := by
  classical
  have hex : ∃ j, c < m.t j := ⟨m.N, by rw [m.t_last]; exact hcT⟩
  have hj : c < m.t (Nat.find hex) := Nat.find_spec hex
  have hjN : Nat.find hex ≤ m.N := Nat.find_min' hex (by rw [m.t_last]; exact hcT)
  have hj0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, m.t_zero] at hj
    linarith
  obtain ⟨p, hp⟩ : ∃ p, Nat.find hex = p + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hpc : m.t p ≤ c := not_lt.mp (Nat.find_min hex (by omega))
  have hstep := hθ p (by omega)
  rw [hp] at hj
  simp only [Mesh.h] at hstep
  exact ⟨p, by omega, hpc, by linarith⟩

/-- If every step of `m` is at most `θ`, then each `c ∈ (0, T]` satisfies `c ≤ t_q ≤ c + θ`
for some `q ≤ N`. -/
lemma Mesh.exists_node_ge_le_add (m : Mesh T) {θ c : ℝ} (hθ : ∀ i < m.N, m.h i ≤ θ)
    (hc0 : 0 < c) (hcT : c ≤ T) : ∃ q ≤ m.N, c ≤ m.t q ∧ m.t q ≤ c + θ := by
  classical
  have hex : ∃ j, c ≤ m.t j := ⟨m.N, by rw [m.t_last]; exact hcT⟩
  have hq : c ≤ m.t (Nat.find hex) := Nat.find_spec hex
  have hqN : Nat.find hex ≤ m.N := Nat.find_min' hex (by rw [m.t_last]; exact hcT)
  have hq0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, m.t_zero] at hq
    linarith
  obtain ⟨p, hp⟩ : ∃ p, Nat.find hex = p + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hpc : m.t p < c := not_le.mp (Nat.find_min hex (by omega))
  have hstep := hθ p (by omega)
  rw [hp] at hq hqN
  simp only [Mesh.h] at hstep
  exact ⟨p + 1, hqN, hq, by linarith⟩

/-- If the slopes on the cells `p ≤ j < q` lie within `ε` of `W`, then the difference
`U_q - U_p` lies within `ε (t_q - t_p)` of `(t_q - t_p) W`. -/
lemma Mesh.norm_sub_sub_smul_le_of_slope (m : Mesh T) (U : ℕ → E) (W : E) {ε : ℝ}
    {p q : ℕ} (hpq : p ≤ q) (hqN : q ≤ m.N)
    (hslope : ∀ j, p ≤ j → j < q → ‖m.slope U j - W‖ ≤ ε) :
    ‖(U q - U p) - (m.t q - m.t p) • W‖ ≤ ε * (m.t q - m.t p) := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hpq ih =>
    have ih' := ih (by omega) (fun j hj1 hj2 => hslope j hj1 (by omega))
    have hhq : 0 < m.h q := m.h_pos (by omega)
    have hUq : U (q + 1) - U q = m.h q • m.slope U q := by
      simp only [Mesh.slope, smul_smul, mul_inv_cancel₀ hhq.ne', one_smul]
    have key : (U (q + 1) - U p) - (m.t (q + 1) - m.t p) • W =
        ((U q - U p) - (m.t q - m.t p) • W) + m.h q • (m.slope U q - W) := by
      rw [smul_sub, ← hUq]
      simp only [Mesh.h, sub_smul]
      abel
    have hlast : ‖m.h q • (m.slope U q - W)‖ ≤ m.h q * ε := by
      rw [norm_smul, Real.norm_of_nonneg hhq.le]
      exact mul_le_mul_of_nonneg_left (hslope q hpq (by omega)) hhq.le
    rw [key]
    calc _ ≤ ‖(U q - U p) - (m.t q - m.t p) • W‖ + ‖m.h q • (m.slope U q - W)‖ :=
          norm_add_le _ _
      _ ≤ ε * (m.t q - m.t p) + m.h q * ε := add_le_add ih' hlast
      _ = ε * (m.t (q + 1) - m.t p) := by simp only [Mesh.h]; ring

/-- Slopes that are uniformly equicontinuous away from zero converge to `u'` there, when the
nodal values converge uniformly and `u'` is uniformly continuous away from zero. -/
theorem away_from_zero_of_equicontinuous {ms : ℕ → Mesh T} {U : ℕ → ℕ → E} {u : ℝ → E}
    (hrefine : Refining ms)
    (hnodal : ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ n ≤ (ms ℓ).N, ‖U ℓ n - u ((ms ℓ).t n)‖ ≤ η)
    (hcont : ContinuousOn u (Icc 0 T))
    (hdiff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ u s)
    (hderiv : ∀ δ > 0, UniformContinuousOn (deriv u) (Ioo δ T))
    (hequi : ∀ δ > 0, ∀ ε > 0, ∃ ρ > 0, ∀ᶠ ℓ in atTop, ∀ i < (ms ℓ).N, ∀ j < (ms ℓ).N,
      δ ≤ (ms ℓ).t i → δ ≤ (ms ℓ).t j → |(ms ℓ).t i - (ms ℓ).t j| ≤ ρ →
        ‖(ms ℓ).slope (U ℓ) i - (ms ℓ).slope (U ℓ) j‖ ≤ ε) :
    ∀ δ > 0, ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ i < (ms ℓ).N,
      ∀ s ∈ Ioo ((ms ℓ).t i) ((ms ℓ).t (i + 1)), δ ≤ s →
        ‖(ms ℓ).slope (U ℓ) i - deriv u s‖ ≤ η := by
  intro δ hδ η hη
  -- The scale `ρ` of equicontinuity of the slopes and the scale `ω` of uniform continuity
  -- of `u'`, both for the tolerance `η / 3` on `[δ / 4, T]`.
  obtain ⟨ρ, hρ, hequi'⟩ := hequi (δ / 4) (by positivity) (η / 3) (by positivity)
  obtain ⟨ω, hω, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp (hderiv (δ / 4) (by positivity)) (η / 3) (by positivity)
  -- The windows have length between `ρ' / 2` and `ρ'`.
  set ρ' := min (min ρ (ω / 2)) δ
  have hρ'ρ : ρ' ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ'ω : ρ' ≤ ω / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ'δ : ρ' ≤ δ := min_le_right _ _
  have hρ'pos : 0 < ρ' := lt_min (lt_min hρ (by positivity)) hδ
  set θ := min (δ / 4) (ρ' / 4)
  have hθδ : θ ≤ δ / 4 := min_le_left _ _
  have hθρ : θ ≤ ρ' / 4 := min_le_right _ _
  have hθpos : 0 < θ := lt_min (by positivity) (by positivity)
  set μ := η * ρ' / 12 with hμdef
  have hμpos : 0 < μ := by positivity
  filter_upwards [hrefine θ hθpos, hnodal μ hμpos, hequi'] with ℓ hstep hnod heq
  intro k hk s hs hδs
  set m := ms ℓ
  have hk1 : k + 1 ≤ m.N := hk
  have hsT : s < T := hs.2.trans_le (m.t_le_T hk1)
  -- The window `[t_p, t_q]` contains `[c₁, c₁ + ρ' / 2]`, which contains `s`.
  set c₁ := min s (T - ρ' / 2)
  have hc₁s : c₁ ≤ s := min_le_left _ _
  have hc₁T : c₁ ≤ T - ρ' / 2 := min_le_right _ _
  have hc₁δ : δ / 2 ≤ c₁ := le_min (by linarith) (by linarith)
  have hsc₂ : s ≤ c₁ + ρ' / 2 := by
    have : s - ρ' / 2 ≤ c₁ := le_min (by linarith) (by linarith)
    linarith
  obtain ⟨p, hpN, hp1, hp2⟩ := m.exists_node_le_lt_add hstep (by linarith) (by linarith)
  obtain ⟨q, hqN, hq1, hq2⟩ :=
    m.exists_node_ge_le_add hstep (c := c₁ + ρ' / 2) (by linarith) (by linarith)
  have hpk : p ≤ k := by
    by_contra hcon
    have := m.t_le_t (show k + 1 ≤ p by omega) hpN.le
    linarith [hs.2]
  have hkq : k + 1 ≤ q := by
    by_contra hcon
    have := m.t_le_t (show q ≤ k by omega) (by omega)
    linarith [hs.1]
  have hpq : p ≤ q := by omega
  set a := m.t p
  set b := m.t q
  have hak : a ≤ m.t k := m.t_le_t hpk (by omega)
  have hkb : m.t (k + 1) ≤ b := m.t_le_t hkq hqN
  have ha : δ / 4 < a := by linarith
  have hbT : b ≤ T := m.t_le_T hqN
  have hDlow : ρ' / 2 ≤ b - a := by linarith
  have hDup : b - a ≤ ρ' := by linarith
  have hDpos : 0 < b - a := by linarith
  -- The slopes in the window lie within `η / 3` of `V_k`.
  have hwin : ‖(U ℓ q - U ℓ p) - (b - a) • m.slope (U ℓ) k‖ ≤ η / 3 * (b - a) := by
    refine m.norm_sub_sub_smul_le_of_slope (U ℓ) _ hpq hqN fun j hpj hjq => ?_
    have haj : a ≤ m.t j := m.t_le_t hpj (by omega)
    have hjb : m.t j ≤ b := m.t_le_t hjq.le hqN
    refine heq j (by omega) k hk (by linarith) (by linarith) ?_
    rw [abs_sub_le_iff]
    constructor <;> linarith [hs.1, hs.2]
  -- The nodal errors at the ends of the window are at most `μ`.
  have hnodal' : ‖(U ℓ q - U ℓ p) - (u b - u a)‖ ≤ 2 * μ := by
    have h1 := hnod q hqN
    have h2 := hnod p hpN.le
    calc ‖(U ℓ q - U ℓ p) - (u b - u a)‖ = ‖(U ℓ q - u b) - (U ℓ p - u a)‖ := by
          congr 1; abel
      _ ≤ ‖U ℓ q - u b‖ + ‖U ℓ p - u a‖ := norm_sub_le _ _
      _ ≤ 2 * μ := by linarith
  -- Mean value inequality for `x ↦ u x - x • u'(s)` on `[a, b]`.
  have hmvt : ‖(u b - u a) - (b - a) • deriv u s‖ ≤ η / 3 * (b - a) := by
    have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc (by linarith) hbT
    have hsmem : s ∈ Ioo (δ / 4) T := ⟨by linarith, hsT⟩
    have key := norm_image_sub_le_of_norm_deriv_right_le_segment
      (f := fun x => u x - x • deriv u s) (f' := fun x => deriv u x - deriv u s)
      (C := η / 3) ((hcont.mono hsub).sub (continuousOn_id.smul continuousOn_const))
      (fun x hx => by
        have hx0 : x ∈ Ioo 0 T := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have h1 := (hdiff x hx0).hasDerivAt.sub ((hasDerivAt_id x).smul_const (deriv u s))
        simp only [one_smul] at h1
        exact h1.hasDerivWithinAt)
      (fun x hx => by
        have hxmem : x ∈ Ioo (δ / 4) T := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hdist : dist x s < ω := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hx.1, hx.2, hs.1, hs.2]
        have := huc x hxmem s hsmem hdist
        rw [dist_eq_norm] at this
        exact this.le)
      b ⟨by linarith, le_rfl⟩
    have heq' : (u b - b • deriv u s) - (u a - a • deriv u s) =
        (u b - u a) - (b - a) • deriv u s := by
      rw [sub_smul]; abel
    simpa only [heq'] using key
  -- Combine the three estimates.
  have hcomb : (b - a) • (m.slope (U ℓ) k - deriv u s) =
      -((U ℓ q - U ℓ p) - (b - a) • m.slope (U ℓ) k) +
        ((U ℓ q - U ℓ p) - (u b - u a)) + ((u b - u a) - (b - a) • deriv u s) := by
    rw [smul_sub]; abel
  have hbound : (b - a) * ‖m.slope (U ℓ) k - deriv u s‖ ≤ (b - a) * η := by
    calc (b - a) * ‖m.slope (U ℓ) k - deriv u s‖
        = ‖(b - a) • (m.slope (U ℓ) k - deriv u s)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hDpos.le]
      _ ≤ ‖(U ℓ q - U ℓ p) - (b - a) • m.slope (U ℓ) k‖ +
            ‖(U ℓ q - U ℓ p) - (u b - u a)‖ + ‖(u b - u a) - (b - a) • deriv u s‖ := by
          rw [hcomb]
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
          rw [norm_neg]
      _ ≤ η / 3 * (b - a) + 2 * μ + η / 3 * (b - a) := by linarith
      _ ≤ (b - a) * η := by
          have : 2 * μ ≤ η / 3 * (b - a) := by
            rw [hμdef]; nlinarith
          linarith
  exact le_of_mul_le_mul_left hbound hDpos

/-- Convergence away from zero, a weighted bound on the slopes and a weighted bound on `u'`
give the two conclusions of `DerivativeConvergence`. -/
theorem derivativeConvergence_of_away_from_zero (hα1 : α < 1) {ms : ℕ → Mesh T}
    {U : ℕ → ℕ → E} {u : ℝ → E}
    (haway : ∀ δ > 0, ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ i < (ms ℓ).N,
      ∀ s ∈ Ioo ((ms ℓ).t i) ((ms ℓ).t (i + 1)), δ ≤ s →
        ‖(ms ℓ).slope (U ℓ) i - deriv u s‖ ≤ η)
    (hslope : ∃ C, ∀ᶠ ℓ in atTop, SlopeBound α (ms ℓ) (U ℓ) C)
    (hu : ∃ C, ∀ s ∈ Ioo 0 T, s ^ (1 - α) * ‖deriv u s‖ ≤ C) :
    DerivativeConvergence α ms U u := by
  refine ⟨haway, fun ε hε η hη => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hslope
  obtain ⟨C₂, hC₂⟩ := hu
  have hT : 0 ≤ T := (ms 0).T_nonneg
  -- Near zero the factor `s ^ ε ≤ δ ^ ε = η / C` makes the weighted error small.
  set C := max C₁ 0 + max C₂ 0 + 1 with hCdef
  have hCpos : 0 < C := by positivity
  set δ := (η / C) ^ ε⁻¹
  have hδ : 0 < δ := rpow_pos_of_pos (div_pos hη hCpos) _
  have hδε : δ ^ ε = η / C := rpow_inv_rpow (div_pos hη hCpos).le hε.ne'
  -- Away from zero the weight is at most `K = T ^ (1 - α + ε) + 1`.
  set K := T ^ (1 - α + ε) + 1 with hKdef
  have hKpos : 0 < K := by positivity
  filter_upwards [hC₁, haway δ hδ (η / K) (div_pos hη hKpos)] with ℓ hb ha
  intro i hi s hs
  have hs0 : 0 < s := ((ms ℓ).t_nonneg (by omega)).trans_lt hs.1
  have hsT : s < T := hs.2.trans_le ((ms ℓ).t_le_T (by omega))
  have hexp : 0 < 1 - α + ε := by linarith
  rcases le_or_gt δ s with hδs | hsδ
  · calc s ^ (1 - α + ε) * ‖(ms ℓ).slope (U ℓ) i - deriv u s‖
        ≤ T ^ (1 - α + ε) * (η / K) :=
          mul_le_mul (rpow_le_rpow hs0.le hsT.le hexp.le) (ha i hi s hs hδs) (norm_nonneg _)
            (rpow_nonneg hT _)
      _ ≤ K * (η / K) :=
          mul_le_mul_of_nonneg_right (by rw [hKdef]; linarith) (div_pos hη hKpos).le
      _ = η := by field_simp
  · have hV : s ^ (1 - α) * ‖(ms ℓ).slope (U ℓ) i‖ ≤ max C₁ 0 :=
      calc s ^ (1 - α) * ‖(ms ℓ).slope (U ℓ) i‖
          ≤ (ms ℓ).t (i + 1) ^ (1 - α) * ‖(ms ℓ).slope (U ℓ) i‖ :=
            mul_le_mul_of_nonneg_right (rpow_le_rpow hs0.le hs.2.le (by linarith))
              (norm_nonneg _)
        _ ≤ C₁ := hb i hi
        _ ≤ max C₁ 0 := le_max_left _ _
    have hu' : s ^ (1 - α) * ‖deriv u s‖ ≤ max C₂ 0 :=
      (hC₂ s ⟨hs0, hsT⟩).trans (le_max_left _ _)
    have hw : s ^ (1 - α) * ‖(ms ℓ).slope (U ℓ) i - deriv u s‖ ≤ C := by
      calc s ^ (1 - α) * ‖(ms ℓ).slope (U ℓ) i - deriv u s‖
          ≤ s ^ (1 - α) * (‖(ms ℓ).slope (U ℓ) i‖ + ‖deriv u s‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (rpow_nonneg hs0.le _)
        _ ≤ max C₁ 0 + max C₂ 0 := by rw [mul_add]; exact add_le_add hV hu'
        _ ≤ C := by rw [hCdef]; linarith
    have hsε : s ^ ε ≤ η / C := hδε ▸ rpow_le_rpow hs0.le hsδ.le hε.le
    calc s ^ (1 - α + ε) * ‖(ms ℓ).slope (U ℓ) i - deriv u s‖
        = s ^ ε * (s ^ (1 - α) * ‖(ms ℓ).slope (U ℓ) i - deriv u s‖) := by
          rw [rpow_add hs0]; ring
      _ ≤ (η / C) * C :=
          mul_le_mul hsε hw (mul_nonneg (rpow_nonneg hs0.le _) (norm_nonneg _))
            (div_pos hη hCpos).le
      _ = η := by field_simp

/-! ## Theorem 6.5: AB1 on nonuniform meshes -/

/-! ### Elementary inequalities for powers -/

/-- For `0 ≤ x ≤ y` and `α ≤ 1`: `x y^{α-1} ≤ x^α`. -/
lemma mul_rpow_sub_one_le_rpow_of_le {x y : ℝ} (hα1 : α ≤ 1) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * y ^ (α - 1) ≤ x ^ α := by
  rcases hx.eq_or_lt with rfl | hx'
  · rw [zero_mul]; exact rpow_nonneg le_rfl _
  · calc x * y ^ (α - 1) ≤ x * x ^ (α - 1) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx' hxy (by linarith)) hx
      _ = x ^ α := by rw [rpow_sub_one hx'.ne']; field_simp

/-- For `0 ≤ x ≤ y`, `0 < y` and `α ≤ 1`: `y^α - x^α ≤ (y - x) y^{α-1}`. -/
lemma rpow_sub_rpow_le_mul_rpow {x y : ℝ} (hα1 : α ≤ 1) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 0 < y) : y ^ α - x ^ α ≤ (y - x) * y ^ (α - 1) := by
  have h1 := mul_rpow_sub_one_le_rpow_of_le hα1 hx hxy
  have h2 : y ^ α = y * y ^ (α - 1) := by rw [rpow_sub_one hy.ne']; field_simp
  rw [h2, sub_mul]; linarith

/-- For `0 ≤ x ≤ y`, `0 < y` and `0 ≤ α ≤ 1`: `α (y - x) y^{α-1} ≤ y^α - x^α`. -/
lemma mul_rpow_le_rpow_sub_rpow {x y : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : 0 < y) : α * (y - x) * y ^ (α - 1) ≤ y ^ α - x ^ α := by
  have hz0 : 0 ≤ x / y := div_nonneg hx hy.le
  have hz1 : x / y ≤ 1 := (div_le_one hy).mpr hxy
  have hb := rpow_one_add_le_one_add_mul_self (s := x / y - 1) (by linarith) hα0 hα1
  rw [add_sub_cancel] at hb
  have hx' : x = y * (x / y) := by field_simp
  have hxα : x ^ α = y ^ α * (x / y) ^ α := by
    conv_lhs => rw [hx']
    rw [mul_rpow hy.le hz0]
  have hyα : y ^ α = y * y ^ (α - 1) := by rw [rpow_sub_one hy.ne']; field_simp
  have key : y ^ α * (x / y - 1) = -((y - x) * y ^ (α - 1)) := by
    rw [hyα]; field_simp; ring
  have := mul_le_mul_of_nonneg_left hb (rpow_nonneg hy.le α)
  rw [mul_add, mul_one, mul_left_comm, key] at this
  rw [hxα]; nlinarith

/-- The tangent bound for `x ↦ x^α` at `x > 0`: `(x + c)^α - x^α ≤ α c x^{α-1}` for
`c ≥ 0` and `0 ≤ α ≤ 1`. -/
lemma rpow_add_sub_rpow_le_mul {x c : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hx : 0 < x)
    (hc : 0 ≤ c) : (x + c) ^ α - x ^ α ≤ α * c * x ^ (α - 1) := by
  have hb := rpow_one_add_le_one_add_mul_self (s := c / x) (by
    have : 0 ≤ c / x := div_nonneg hc hx.le
    linarith) hα0 hα1
  have hxc : x + c = x * (1 + c / x) := by field_simp
  have hpos : 0 ≤ 1 + c / x := by have : 0 ≤ c / x := div_nonneg hc hx.le; linarith
  rw [hxc, mul_rpow hx.le hpos]
  have := mul_le_mul_of_nonneg_left hb (rpow_nonneg hx.le α)
  have hxα : x ^ α * (α * (c / x)) = α * c * x ^ (α - 1) := by
    rw [rpow_sub_one hx.ne']; field_simp
  rw [mul_add, mul_one, hxα] at this
  linarith

/-- The increments of `x ↦ x^α` over intervals of a fixed length `c ≥ 0` decrease:
`(y + c)^α - y^α ≤ (x + c)^α - x^α` for `0 ≤ x ≤ y` and `0 < α ≤ 1`. -/
lemma rpow_add_sub_rpow_antitone {x y c : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hc : 0 ≤ c) : (y + c) ^ α - y ^ α ≤ (x + c) ^ α - x ^ α := by
  have hanti : AntitoneOn (fun z : ℝ => (z + c) ^ α - z ^ α) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (((continuous_rpow_const hα0.le).comp (continuous_id.add continuous_const)).sub
        (continuous_rpow_const hα0.le)).continuousOn
    · intro z hz
      rw [interior_Ici] at hz
      have hz' : (0 : ℝ) < z := hz
      have h1 : DifferentiableAt ℝ (fun z : ℝ => (z + c) ^ α) z :=
        (((hasDerivAt_id z).add_const c).rpow_const
          (Or.inl (by simp only [id]; linarith))).differentiableAt
      have h2 : DifferentiableAt ℝ (fun z : ℝ => z ^ α) z :=
        (hasDerivAt_rpow_const (p := α) (Or.inl hz'.ne')).differentiableAt
      exact (h1.sub h2).differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz' : (0 : ℝ) < z := hz
      have h1 : HasDerivAt (fun z : ℝ => (z + c) ^ α) (1 * α * (z + c) ^ (α - 1)) z :=
        ((hasDerivAt_id z).add_const c).rpow_const (Or.inl (by simp only [id]; linarith))
      have h2 : HasDerivAt (fun z : ℝ => z ^ α) (α * z ^ (α - 1)) z :=
        hasDerivAt_rpow_const (p := α) (Or.inl hz'.ne')
      have h3 : HasDerivAt (fun z : ℝ => (z + c) ^ α - z ^ α)
          (1 * α * (z + c) ^ (α - 1) - α * z ^ (α - 1)) z := h1.sub h2
      rw [h3.deriv, one_mul]
      have : (z + c) ^ (α - 1) ≤ z ^ (α - 1) :=
        rpow_le_rpow_of_nonpos hz' (by linarith) (by linarith)
      nlinarith
  exact hanti hx (hx.trans hxy) hxy

/-! ### Inequalities for the kernels -/

/-- `K_{α+1}(y) - K_{α+1}(x) ≤ (y - x) y^{α-1} / Γ(α+1)` for `0 ≤ x ≤ y`, `0 < y`. -/
lemma kernelInt_sub_le_mul_rpow (hα0 : 0 < α) (hα1 : α ≤ 1) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : 0 < y) :
    kernelInt α y - kernelInt α x ≤ (y - x) * y ^ (α - 1) / Gamma (α + 1) := by
  have hΓ := Gamma_add_one_pos hα0
  simp only [kernelInt]
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (rpow_sub_rpow_le_mul_rpow hα1 hx hxy hy) hΓ.le

/-- `(y - x) K_α(y) ≤ K_{α+1}(y) - K_{α+1}(x)` for `0 ≤ x ≤ y`, `0 < y`. -/
lemma mul_kernel_le_kernelInt_sub (hα0 : 0 < α) (hα1 : α ≤ 1) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : 0 < y) :
    (y - x) * kernel α y ≤ kernelInt α y - kernelInt α x := by
  have hΓ := Gamma_pos_of_pos hα0
  have hG : Gamma (α + 1) = α * Gamma α := Gamma_add_one hα0.ne'
  have key := mul_rpow_le_rpow_sub_rpow hα0.le hα1 hx hxy hy
  simp only [kernel, kernelInt]
  rw [← sub_div, hG]
  rw [le_div_iff₀ (mul_pos hα0 hΓ)]
  have : (y - x) * (y ^ (α - 1) / Gamma α) * (α * Gamma α) = α * (y - x) * y ^ (α - 1) := by
    field_simp
  linarith

/-- The tangent bound `K_{α+1}(x + c) - K_{α+1}(x) ≤ c K_α(x)` for `x > 0`, `c ≥ 0`. -/
lemma kernelInt_add_sub_le_mul_kernel (hα0 : 0 < α) (hα1 : α ≤ 1) {x c : ℝ} (hx : 0 < x)
    (hc : 0 ≤ c) : kernelInt α (x + c) - kernelInt α x ≤ c * kernel α x := by
  have hΓ := Gamma_pos_of_pos hα0
  have hG : Gamma (α + 1) = α * Gamma α := Gamma_add_one hα0.ne'
  have key := rpow_add_sub_rpow_le_mul hα0.le hα1 hx hc
  simp only [kernel, kernelInt]
  rw [← sub_div, hG, div_le_iff₀ (mul_pos hα0 hΓ)]
  have : c * (x ^ (α - 1) / Gamma α) * (α * Gamma α) = α * c * x ^ (α - 1) := by
    field_simp
  linarith

/-- The increments of `K_{α+1}` over intervals of a fixed length decrease. -/
lemma kernelInt_add_sub_antitone (hα0 : 0 < α) (hα1 : α ≤ 1) {x y c : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hc : 0 ≤ c) :
    kernelInt α (y + c) - kernelInt α y ≤ kernelInt α (x + c) - kernelInt α x := by
  have hΓ := Gamma_add_one_pos hα0
  simp only [kernelInt]
  rw [← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right (rpow_add_sub_rpow_antitone hα0 hα1 hx hxy hc) hΓ.le

/-- `K_α` is nonincreasing on `(0, ∞)`. -/
lemma kernel_le_kernel (hα0 : 0 < α) (hα1 : α ≤ 1) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    kernel α y ≤ kernel α x :=
  div_le_div_of_nonneg_right (rpow_le_rpow_of_nonpos hx hxy (by linarith))
    (Gamma_pos_of_pos hα0).le

/-- If `0 < z ≤ w ≤ c z` with `c ≥ 1`, then `z^{α-1} ≤ c^{1-α} w^{α-1}` for `α ≤ 1`. -/
lemma rpow_sub_one_le_mul_rpow_of_le_mul {z w c : ℝ} (hα1 : α ≤ 1) (hz : 0 < z)
    (hc : 0 < c) (hwz : w ≤ c * z) (hzw : z ≤ w) :
    z ^ (α - 1) ≤ c ^ (1 - α) * w ^ (α - 1) := by
  have hw : 0 < w := hz.trans_le hzw
  have h1 : w / c ≤ z := by rw [div_le_iff₀ hc]; linarith
  have h2 : z ^ (α - 1) ≤ (w / c) ^ (α - 1) :=
    rpow_le_rpow_of_nonpos (div_pos hw hc) h1 (by linarith)
  have h3 : (w / c) ^ (α - 1) = c ^ (1 - α) * w ^ (α - 1) := by
    rw [div_rpow hw.le hc.le, show (1 : ℝ) - α = -(α - 1) by ring, rpow_neg hc.le]
    field_simp
  linarith

/-! ### Summation by parts and the slope identity -/

/-- Summation by parts:
`∑_{i<k} (a_i - a_{i+1}) X_i = a_0 X_0 - a_k X_k + ∑_{i<k} a_{i+1} (X_{i+1} - X_i)`. -/
lemma sum_range_sub_smul_eq_by_parts (a : ℕ → ℝ) (X : ℕ → E) (k : ℕ) :
    ∑ i ∈ Finset.range k, (a i - a (i + 1)) • X i =
      a 0 • X 0 - a k • X k + ∑ i ∈ Finset.range k, a (i + 1) • (X (i + 1) - X i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [sub_smul, smul_sub]
    abel

/-- The AB1 sum in jump form: if `t₀ = 0`, then
`∑_{i<n} A_{n,i} X_i = K_{α+1}(t_n) X_0 + ∑_{i<n} K_{α+1}(t_n - t_{i+1}) (X_{i+1} - X_i)`. -/
lemma sum_ab1Weight_smul_eq_jumps (hα : 0 < α) {t : ℕ → ℝ} (ht0 : t 0 = 0) (X : ℕ → E)
    (n : ℕ) :
    ∑ i ∈ Finset.range n, ab1Weight α t n i • X i =
      kernelInt α (t n) • X 0 +
        ∑ i ∈ Finset.range n, kernelInt α (t n - t (i + 1)) • (X (i + 1) - X i) := by
  have h := sum_range_sub_smul_eq_by_parts (fun i => kernelInt α (t n - t i)) X n
  simp only [ht0, sub_zero, sub_self, kernelInt_zero hα, zero_smul, sub_zero] at h
  exact h

/-- The slope weight `d_{k,i} = K_{α+1}(t_{k+1} - t_{i+1}) - K_{α+1}(t_k - t_{i+1})`, which
is `h_k B_{ki}` in the notation of Appendix B. -/
noncomputable def slopeWeight (α : ℝ) (t : ℕ → ℝ) (k i : ℕ) : ℝ :=
  kernelInt α (t (k + 1) - t (i + 1)) - kernelInt α (t k - t (i + 1))

/-- The difference of consecutive AB1 sums (identity (B.4) of the manuscript, multiplied by
`h_k`): `∑_{i≤k} A_{k+1,i} X_i - ∑_{i<k} A_{k,i} X_i
= (K_{α+1}(t_{k+1}) - K_{α+1}(t_k)) X_0 + ∑_{i<k} d_{k,i} (X_{i+1} - X_i)`. -/
lemma ab1_weight_sum_succ_sub (hα : 0 < α) {t : ℕ → ℝ} (ht0 : t 0 = 0) (X : ℕ → E)
    (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), ab1Weight α t (k + 1) i • X i -
        ∑ i ∈ Finset.range k, ab1Weight α t k i • X i =
      (kernelInt α (t (k + 1)) - kernelInt α (t k)) • X 0 +
        ∑ i ∈ Finset.range k, slopeWeight α t k i • (X (i + 1) - X i) := by
  rw [sum_ab1Weight_smul_eq_jumps hα ht0, sum_ab1Weight_smul_eq_jumps hα ht0,
    Finset.sum_range_succ, sub_self, kernelInt_zero hα, zero_smul, add_zero, sub_smul]
  simp only [slopeWeight, sub_smul, Finset.sum_sub_distrib]
  abel

/-- The AB1 values satisfy `U_n - u₀ = ∑_{i<n} A_{n,i} f(U_i, t_i)` for every `n`. -/
lemma ab1Seq_sub_eq_sum (α : ℝ) (t : ℕ → ℝ) (f : E → ℝ → E) (u0 : E) (n : ℕ) :
    ab1Seq α t f u0 n - u0 =
      ∑ i ∈ Finset.range n, ab1Weight α t n i • f (ab1Seq α t f u0 i) (t i) := by
  cases n with
  | zero => simp [ab1Seq]
  | succ k => rw [ab1Seq_succ, ab1Sum, add_sub_cancel_left]

/-- **Slope identity** (B.4): `h_k V_k = (K_{α+1}(t_{k+1}) - K_{α+1}(t_k)) G_0
+ ∑_{i<k} d_{k,i} (G_{i+1} - G_i)` with `G_i = f(U_i, t_i)`. -/
lemma ab1Seq_succ_sub_eq (hα : 0 < α) {t : ℕ → ℝ} (ht0 : t 0 = 0) (f : E → ℝ → E)
    (u0 : E) (k : ℕ) :
    ab1Seq α t f u0 (k + 1) - ab1Seq α t f u0 k =
      (kernelInt α (t (k + 1)) - kernelInt α (t k)) • f u0 0 +
        ∑ i ∈ Finset.range k, slopeWeight α t k i •
          (f (ab1Seq α t f u0 (i + 1)) (t (i + 1)) - f (ab1Seq α t f u0 i) (t i)) := by
  have h := ab1_weight_sum_succ_sub hα ht0 (fun i => f (ab1Seq α t f u0 i) (t i)) k
  have h0 : ab1Seq α t f u0 0 = u0 := by rw [ab1Seq]
  rw [← ab1Seq_sub_eq_sum, ← ab1Seq_sub_eq_sum, h0, ht0] at h
  rw [← h]
  abel

/-! ### Bounds for the weights on a mesh -/

/-- `x^α ≤ e^x` for `x ≥ 0` and `0 ≤ α ≤ 1`. -/
lemma rpow_le_exp_self {x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hx : 0 ≤ x) : x ^ α ≤ exp x := by
  rcases le_total x 1 with h | h
  · exact (rpow_le_one hx h hα0).trans (one_le_exp hx)
  · calc x ^ α ≤ x ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le h hα1
      _ = x := rpow_one x
      _ ≤ x + 1 := by linarith
      _ ≤ exp x := add_one_le_exp x

/-- `e^{-λb/2} b^α ≤ 2^α λ^{-α}` for `b ≥ 0`, `λ > 0` and `0 ≤ α ≤ 1`. -/
lemma exp_neg_mul_rpow_le {b lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hb : 0 ≤ b) (hlam : 0 < lam) :
    exp (-(lam * (b / 2))) * b ^ α ≤ 2 ^ α * lam ^ (-α) := by
  have h := rpow_le_exp_self hα0 hα1 (by positivity : 0 ≤ lam * (b / 2))
  have hsplit : (lam * (b / 2)) ^ α = (lam / 2) ^ α * b ^ α := by
    rw [← mul_rpow (by positivity) hb]; ring_nf
  rw [hsplit] at h
  have hl2 : 0 < (lam / 2) ^ α := rpow_pos_of_pos (by positivity) _
  have h2 : (lam / 2) ^ α * (2 ^ α * lam ^ (-α)) = 1 := by
    rw [div_rpow hlam.le (by norm_num), rpow_neg hlam.le]
    have : 0 < lam ^ α := rpow_pos_of_pos hlam _
    have : 0 < (2 : ℝ) ^ α := rpow_pos_of_pos (by norm_num) _
    field_simp
  have hexp : exp (-(lam * (b / 2))) * exp (lam * (b / 2)) = 1 := by
    rw [← exp_add]; simp
  have hb' : b ^ α ≤ (2 ^ α * lam ^ (-α)) * exp (lam * (b / 2)) := by
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ α * lam ^ (-α))
    calc b ^ α = (2 ^ α * lam ^ (-α)) * ((lam / 2) ^ α * b ^ α) := by
          rw [← mul_assoc, mul_comm (2 ^ α * lam ^ (-α)), h2, one_mul]
      _ ≤ _ := this
  calc exp (-(lam * (b / 2))) * b ^ α
      ≤ exp (-(lam * (b / 2))) * ((2 ^ α * lam ^ (-α)) * exp (lam * (b / 2))) :=
        mul_le_mul_of_nonneg_left hb' (exp_pos _).le
    _ = 2 ^ α * lam ^ (-α) * (exp (-(lam * (b / 2))) * exp (lam * (b / 2))) := by ring
    _ = 2 ^ α * lam ^ (-α) := by rw [hexp, mul_one]

namespace Mesh

variable {T : ℝ} (m : Mesh T)

/-- The slope weights are nonnegative: `0 ≤ d_{k,i}` for `i < k < N`. -/
lemma slopeWeight_nonneg (hα0 : 0 < α) {k i : ℕ} (hk : k < m.N) (hik : i < k) :
    0 ≤ slopeWeight α m.t k i := by
  have h1 : 0 ≤ m.t k - m.t (i + 1) := sub_nonneg.mpr (m.t_le_t hik (by omega))
  have h2 : m.t k - m.t (i + 1) ≤ m.t (k + 1) - m.t (i + 1) := by linarith [m.lt_succ k hk]
  have := kernelInt_le_kernelInt hα0 h1 h2
  simp only [slopeWeight]; linarith

/-- For `p ≤ t_k` and `k < N`:
`K_{α+1}(t_{k+1} - p) - K_{α+1}(t_k - p) ≤ h_k (t_{k+1} - p)^{α-1}/Γ(α+1)`. -/
lemma kernelInt_succ_sub_le (hα0 : 0 < α) (hα1 : α ≤ 1) {k : ℕ} (hk : k < m.N) {p : ℝ}
    (hp : p ≤ m.t k) :
    kernelInt α (m.t (k + 1) - p) - kernelInt α (m.t k - p) ≤
      m.h k * (m.t (k + 1) - p) ^ (α - 1) / Gamma (α + 1) := by
  have hlt := m.lt_succ k hk
  have := kernelInt_sub_le_mul_rpow hα0 hα1 (x := m.t k - p) (y := m.t (k + 1) - p)
    (by linarith) (by linarith) (by linarith)
  rwa [show m.t (k + 1) - p - (m.t k - p) = m.h k by simp only [Mesh.h]; ring] at this

/-- `h_i K_α(t_n - t_i) ≤ A_{n,i}` for `i < n ≤ N`. -/
lemma mul_kernel_le_ab1Weight (hα0 : 0 < α) (hα1 : α ≤ 1) {n i : ℕ} (hin : i < n)
    (hn : n ≤ m.N) : m.h i * kernel α (m.t n - m.t i) ≤ ab1Weight α m.t n i := by
  have h1 : m.t (i + 1) ≤ m.t n := m.t_le_t hin hn
  have h2 := m.lt_succ i (by omega)
  have := mul_kernel_le_kernelInt_sub hα0 hα1 (x := m.t n - m.t (i + 1)) (y := m.t n - m.t i)
    (by linarith) (by linarith) (by linarith)
  rw [show m.t n - m.t i - (m.t n - m.t (i + 1)) = m.h i by simp only [Mesh.h]; ring] at this
  exact this

/-- Under `h_i ≤ R h_{i+1}`: `t_n - t_i ≤ (1 + R)(t_n - t_{i+1})` for `i + 1 < n ≤ N`. -/
lemma sub_le_one_add_mul_sub {R : ℝ} (hR : 0 ≤ R)
    (hstep : ∀ i, i + 1 < m.N → m.h i ≤ R * m.h (i + 1)) {n i : ℕ} (hin : i + 1 < n)
    (hn : n ≤ m.N) : m.t n - m.t i ≤ (1 + R) * (m.t n - m.t (i + 1)) := by
  have h1 := hstep i (by omega)
  have h2 : m.h (i + 1) ≤ m.t n - m.t (i + 1) := by
    simp only [Mesh.h]; linarith [m.t_le_t (show i + 1 + 1 ≤ n by omega) hn]
  have h3 := mul_le_mul_of_nonneg_left h2 hR
  simp only [Mesh.h] at h1 h3 ⊢
  nlinarith

/-- **Kernel domination** (B.5): `h_i d_{k,i} ≤ h_k ((1+R)^{1-α}/α) A_{k+1,i}` for
`i < k < N`, under `h_j ≤ R h_{j+1}`. -/
lemma mul_slopeWeight_le {R : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hR : 0 ≤ R)
    (hstep : ∀ i, i + 1 < m.N → m.h i ≤ R * m.h (i + 1)) {k i : ℕ} (hk : k < m.N)
    (hik : i < k) :
    m.h i * slopeWeight α m.t k i ≤
      m.h k * ((1 + R) ^ (1 - α) / α) * ab1Weight α m.t (k + 1) i := by
  have hd := m.kernelInt_succ_sub_le hα0 hα1 hk (p := m.t (i + 1)) (m.t_le_t hik (by omega))
  have hz : 0 < m.t (k + 1) - m.t (i + 1) := sub_pos.mpr (m.t_lt_t (by omega) (by omega))
  have hle := m.sub_le_one_add_mul_sub hR hstep (n := k + 1) (i := i) (by omega) (by omega)
  have hzw : m.t (k + 1) - m.t (i + 1) ≤ m.t (k + 1) - m.t i := by
    linarith [m.lt_succ i (by omega)]
  have hpow := rpow_sub_one_le_mul_rpow_of_le_mul hα1 hz (by linarith) hle hzw
  have hA := m.mul_kernel_le_ab1Weight hα0 hα1 (n := k + 1) (i := i) (by omega) (by omega)
  have hhi := (m.h_pos (show i < m.N by omega)).le
  have hhk := (m.h_pos hk).le
  have hΓ := Gamma_pos_of_pos hα0
  have hG : Gamma (α + 1) = α * Gamma α := Gamma_add_one hα0.ne'
  have hCR : 0 ≤ (1 + R) ^ (1 - α) / α := div_nonneg (rpow_nonneg (by linarith) _) hα0.le
  calc m.h i * slopeWeight α m.t k i
      ≤ m.h i * (m.h k * (m.t (k + 1) - m.t (i + 1)) ^ (α - 1) / Gamma (α + 1)) :=
        mul_le_mul_of_nonneg_left hd hhi
    _ ≤ m.h i * (m.h k * ((1 + R) ^ (1 - α) * (m.t (k + 1) - m.t i) ^ (α - 1)) /
          Gamma (α + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hhi
        apply div_le_div_of_nonneg_right _ (Gamma_add_one_pos hα0).le
        exact mul_le_mul_of_nonneg_left hpow hhk
    _ = m.h k * ((1 + R) ^ (1 - α) / α) * (m.h i * kernel α (m.t (k + 1) - m.t i)) := by
        rw [kernel, hG]; field_simp
    _ ≤ m.h k * ((1 + R) ^ (1 - α) / α) * ab1Weight α m.t (k + 1) i :=
        mul_le_mul_of_nonneg_left hA (mul_nonneg hhk hCR)

end Mesh

namespace Mesh

variable {T : ℝ} (m : Mesh T)

/-- Per-term bound for the exponentially weighted history sum. Write `b = t_{k+1}` and
`μ = λ/(1+R)`. For `i < k < N`, the term `(h_i d_{k,i}/h_k) e^{-λ(b - t_{i+1})} t_{i+1}^{α-1}`
is at most `(b/2)^{α-1}` times
`((1+R)^{1-α}/α) A_{k+1,i} e^{-μ(b - t_i)} + e^{-λb/2} (t_{i+1}^α - t_i^α)/(α Γ(α+1))`:
the first case `t_{i+1} ≥ b/2` uses the kernel domination, the second the bound
`h_i t_{i+1}^{α-1} ≤ (t_{i+1}^α - t_i^α)/α`. -/
lemma slope_term_le {R lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hR : 0 ≤ R) (hlam : 0 ≤ lam)
    (hstep : ∀ i, i + 1 < m.N → m.h i ≤ R * m.h (i + 1)) {k i : ℕ} (hk : k < m.N)
    (hik : i < k) :
    m.h i * slopeWeight α m.t k i / m.h k * exp (-(lam * (m.t (k + 1) - m.t (i + 1)))) *
        m.t (i + 1) ^ (α - 1) ≤
      (m.t (k + 1) / 2) ^ (α - 1) *
        ((1 + R) ^ (1 - α) / α * ab1Weight α m.t (k + 1) i *
            exp (-(lam / (1 + R) * (m.t (k + 1) - m.t i))) +
          exp (-(lam * (m.t (k + 1) / 2))) * (m.t (i + 1) ^ α - m.t i ^ α) /
            (α * Gamma (α + 1))) := by
  set b := m.t (k + 1) with hb
  have hhk := m.h_pos hk
  have hhi := m.h_pos (show i < m.N by omega)
  have hti1 : 0 < m.t (i + 1) := by
    have := m.t_lt_t (show 0 < i + 1 by omega) (show i + 1 ≤ m.N by omega)
    rwa [m.t_zero] at this
  have hti : 0 ≤ m.t i := m.t_nonneg (by omega)
  have hti1b : m.t (i + 1) < b := m.t_lt_t (show i + 1 < k + 1 by omega) (by omega)
  have hb0 : 0 < b := hti1.trans hti1b
  have hd0 := m.slopeWeight_nonneg hα0 hk hik
  have hA0 : 0 ≤ ab1Weight α m.t (k + 1) i := m.ab1Weight_nonneg hα0 (by omega) (by omega)
  have hCR : 0 ≤ (1 + R) ^ (1 - α) / α := div_nonneg (rpow_nonneg (by linarith) _) hα0.le
  have hΓ := Gamma_add_one_pos hα0
  have hb2 : 0 < (b / 2) ^ (α - 1) := rpow_pos_of_pos (by linarith) _
  have hinc : 0 ≤ m.t (i + 1) ^ α - m.t i ^ α := by
    have := rpow_le_rpow hti (m.lt_succ i (by omega)).le hα0.le
    linarith
  have hS1 : 0 ≤ (1 + R) ^ (1 - α) / α * ab1Weight α m.t (k + 1) i *
      exp (-(lam / (1 + R) * (b - m.t i))) := mul_nonneg (mul_nonneg hCR hA0) (exp_pos _).le
  have hS2 : 0 ≤ exp (-(lam * (b / 2))) * (m.t (i + 1) ^ α - m.t i ^ α) /
      (α * Gamma (α + 1)) := div_nonneg (mul_nonneg (exp_pos _).le hinc) (mul_pos hα0 hΓ).le
  by_cases hcase : b / 2 ≤ m.t (i + 1)
  · -- The jump lies in the second half of `[0, b]`.
    have h1 : m.h i * slopeWeight α m.t k i / m.h k ≤
        (1 + R) ^ (1 - α) / α * ab1Weight α m.t (k + 1) i := by
      rw [div_le_iff₀ hhk]
      have := m.mul_slopeWeight_le hα0 hα1 hR hstep hk hik
      linarith
    have h2 : exp (-(lam * (b - m.t (i + 1)))) ≤ exp (-(lam / (1 + R) * (b - m.t i))) := by
      apply exp_le_exp.mpr
      have hle := m.sub_le_one_add_mul_sub hR hstep (n := k + 1) (i := i) (by omega) (by omega)
      have : lam / (1 + R) * (b - m.t i) ≤ lam * (b - m.t (i + 1)) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have h3 : m.t (i + 1) ^ (α - 1) ≤ (b / 2) ^ (α - 1) :=
      rpow_le_rpow_of_nonpos (by linarith) hcase (by linarith)
    have hprod : m.h i * slopeWeight α m.t k i / m.h k * exp (-(lam * (b - m.t (i + 1)))) *
        m.t (i + 1) ^ (α - 1) ≤ (1 + R) ^ (1 - α) / α * ab1Weight α m.t (k + 1) i *
          exp (-(lam / (1 + R) * (b - m.t i))) * (b / 2) ^ (α - 1) :=
      mul_le_mul (mul_le_mul h1 h2 (exp_pos _).le (mul_nonneg hCR hA0)) h3
        (rpow_nonneg hti1.le _) hS1
    calc _ ≤ _ := hprod
      _ = (b / 2) ^ (α - 1) * ((1 + R) ^ (1 - α) / α * ab1Weight α m.t (k + 1) i *
          exp (-(lam / (1 + R) * (b - m.t i)))) := by ring
      _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ hb2.le; linarith
  · -- The jump lies in the first half of `[0, b]`.
    rw [not_le] at hcase
    have hd := m.kernelInt_succ_sub_le hα0 hα1 hk (p := m.t (i + 1)) (m.t_le_t hik (by omega))
    have h1 : slopeWeight α m.t k i / m.h k ≤ (b / 2) ^ (α - 1) / Gamma (α + 1) := by
      rw [div_le_iff₀ hhk]
      have : (b - m.t (i + 1)) ^ (α - 1) ≤ (b / 2) ^ (α - 1) :=
        rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      calc slopeWeight α m.t k i ≤ m.h k * (b - m.t (i + 1)) ^ (α - 1) / Gamma (α + 1) := hd
        _ ≤ m.h k * (b / 2) ^ (α - 1) / Gamma (α + 1) := by
            apply div_le_div_of_nonneg_right _ hΓ.le
            exact mul_le_mul_of_nonneg_left this hhk.le
        _ = (b / 2) ^ (α - 1) / Gamma (α + 1) * m.h k := by ring
    have h2 : exp (-(lam * (b - m.t (i + 1)))) ≤ exp (-(lam * (b / 2))) := by
      apply exp_le_exp.mpr
      have : lam * (b / 2) ≤ lam * (b - m.t (i + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hlam
      linarith
    have h3 : m.h i * m.t (i + 1) ^ (α - 1) ≤ (m.t (i + 1) ^ α - m.t i ^ α) / α := by
      rw [le_div_iff₀ hα0]
      have := mul_rpow_le_rpow_sub_rpow hα0.le hα1 hti (m.lt_succ i (by omega)).le hti1
      simp only [Mesh.h]
      linarith
    have hc0 : 0 ≤ (b / 2) ^ (α - 1) / Gamma (α + 1) := div_nonneg hb2.le hΓ.le
    calc m.h i * slopeWeight α m.t k i / m.h k * exp (-(lam * (b - m.t (i + 1)))) *
          m.t (i + 1) ^ (α - 1)
        = (slopeWeight α m.t k i / m.h k) * exp (-(lam * (b - m.t (i + 1)))) *
            (m.h i * m.t (i + 1) ^ (α - 1)) := by ring
      _ ≤ ((b / 2) ^ (α - 1) / Gamma (α + 1)) * exp (-(lam * (b / 2))) *
            ((m.t (i + 1) ^ α - m.t i ^ α) / α) :=
          mul_le_mul (mul_le_mul h1 h2 (exp_pos _).le hc0) h3
            (mul_nonneg hhi.le (rpow_nonneg hti1.le _)) (mul_nonneg hc0 (exp_pos _).le)
      _ = (b / 2) ^ (α - 1) * (exp (-(lam * (b / 2))) * (m.t (i + 1) ^ α - m.t i ^ α) /
            (α * Gamma (α + 1))) := by field_simp
      _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ hb2.le; linarith

/-- `∑_{i<k} h_i d_{k,i}/h_k ≤ ((1+R)^{1-α}/α) K_{α+1}(t_{k+1})`. -/
lemma sum_slopeWeight_le {R : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hR : 0 ≤ R)
    (hstep : ∀ i, i + 1 < m.N → m.h i ≤ R * m.h (i + 1)) {k : ℕ} (hk : k < m.N) :
    ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k ≤
      (1 + R) ^ (1 - α) / α * kernelInt α (m.t (k + 1)) := by
  have hhk := m.h_pos hk
  have hCR : 0 ≤ (1 + R) ^ (1 - α) / α := div_nonneg (rpow_nonneg (by linarith) _) hα0.le
  calc ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k
      ≤ ∑ i ∈ Finset.range k, (1 + R) ^ (1 - α) / α * ab1Weight α m.t (k + 1) i := by
        apply Finset.sum_le_sum
        intro i hi
        have hik := Finset.mem_range.mp hi
        rw [div_le_iff₀ hhk]
        have := m.mul_slopeWeight_le hα0 hα1 hR hstep hk hik
        linarith
    _ = (1 + R) ^ (1 - α) / α * ∑ i ∈ Finset.range k, ab1Weight α m.t (k + 1) i := by
        rw [Finset.mul_sum]
    _ ≤ (1 + R) ^ (1 - α) / α * ∑ i ∈ Finset.range (k + 1), ab1Weight α m.t (k + 1) i := by
        apply mul_le_mul_of_nonneg_left _ hCR
        rw [Finset.sum_range_succ]
        have := m.ab1Weight_nonneg hα0 (show k < k + 1 by omega) (show k + 1 ≤ m.N by omega)
        linarith
    _ = (1 + R) ^ (1 - α) / α * kernelInt α (m.t (k + 1)) := by rw [m.sum_ab1Weight hα0]

/-- `∑_{i<k} (t_{i+1}^α - t_i^α) ≤ t_{k+1}^α` for `k < N`. -/
lemma sum_rpow_sub_le (hα0 : 0 < α) {k : ℕ} (hk : k < m.N) :
    ∑ i ∈ Finset.range k, (m.t (i + 1) ^ α - m.t i ^ α) ≤ m.t (k + 1) ^ α := by
  rw [Finset.sum_range_sub (fun i => m.t i ^ α) k, m.t_zero, zero_rpow hα0.ne', sub_zero]
  exact rpow_le_rpow (m.t_nonneg (by omega)) (m.lt_succ k hk).le hα0.le

/-- The exponentially weighted history sum is `O(λ^{-α})` uniformly in the mesh:
`t_{k+1}^{1-α} ∑_{i<k} (h_i d_{k,i}/h_k) e^{-λ(t_{k+1} - t_{i+1})} t_{i+1}^{α-1}
≤ 2^{1-α} ((1+R)^{1-α}(1+R)^α/α + 2^α/(α Γ(α+1))) λ^{-α}`. -/
lemma slope_sum_le {R lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hR : 0 ≤ R) (hlam : 0 < lam)
    (hstep : ∀ i, i + 1 < m.N → m.h i ≤ R * m.h (i + 1)) {k : ℕ} (hk : k < m.N) :
    m.t (k + 1) ^ (1 - α) * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
        exp (-(lam * (m.t (k + 1) - m.t (i + 1)))) * m.t (i + 1) ^ (α - 1) ≤
      2 ^ (1 - α) * ((1 + R) ^ (1 - α) / α * (1 + R) ^ α + 2 ^ α / (α * Gamma (α + 1))) *
        lam ^ (-α) := by
  set b := m.t (k + 1) with hb
  have hb0 : 0 < b := by
    have := m.t_lt_t (show 0 < k + 1 by omega) (show k + 1 ≤ m.N by omega)
    rwa [m.t_zero] at this
  have hR1 : 0 < 1 + R := by linarith
  set μ := lam / (1 + R) with hμdef
  have hμ : 0 < μ := div_pos hlam hR1
  have hCR : 0 ≤ (1 + R) ^ (1 - α) / α := div_nonneg (rpow_nonneg hR1.le _) hα0.le
  have hΓ := Gamma_add_one_pos hα0
  -- The weighted sum of the AB1 weights.
  have hA : ∑ i ∈ Finset.range k, ab1Weight α m.t (k + 1) i * exp (-(μ * (b - m.t i))) ≤
      μ ^ (-α) := by
    refine le_trans ?_ (m.sum_ab1Weight_exp_le hα0 hμ (n := k + 1) (by omega))
    rw [Finset.sum_range_succ]
    have := mul_nonneg (m.ab1Weight_nonneg hα0 (show k < k + 1 by omega)
      (show k + 1 ≤ m.N by omega)) (exp_pos (-(μ * (m.t (k + 1) - m.t k)))).le
    linarith
  have hT := m.sum_rpow_sub_le hα0 hk
  have hsum : ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
        exp (-(lam * (b - m.t (i + 1)))) * m.t (i + 1) ^ (α - 1) ≤
      (b / 2) ^ (α - 1) * ((1 + R) ^ (1 - α) / α * μ ^ (-α) +
        exp (-(lam * (b / 2))) * b ^ α / (α * Gamma (α + 1))) := by
    calc _ ≤ ∑ i ∈ Finset.range k, (b / 2) ^ (α - 1) *
          ((1 + R) ^ (1 - α) / α * ab1Weight α m.t (k + 1) i * exp (-(μ * (b - m.t i))) +
            exp (-(lam * (b / 2))) * (m.t (i + 1) ^ α - m.t i ^ α) / (α * Gamma (α + 1))) :=
          Finset.sum_le_sum fun i hi =>
            m.slope_term_le hα0 hα1 hR hlam.le hstep hk (Finset.mem_range.mp hi)
      _ = (b / 2) ^ (α - 1) * ((1 + R) ^ (1 - α) / α *
            ∑ i ∈ Finset.range k, ab1Weight α m.t (k + 1) i * exp (-(μ * (b - m.t i))) +
          exp (-(lam * (b / 2))) * (∑ i ∈ Finset.range k, (m.t (i + 1) ^ α - m.t i ^ α)) /
            (α * Gamma (α + 1))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
            Finset.sum_div]
          congr 2
          · apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (by linarith) _)
          apply add_le_add (mul_le_mul_of_nonneg_left hA hCR)
          apply div_le_div_of_nonneg_right _ (mul_pos hα0 hΓ).le
          exact mul_le_mul_of_nonneg_left hT (exp_pos _).le
  have hpow : b ^ (1 - α) * (b / 2) ^ (α - 1) = 2 ^ (1 - α) := by
    rw [div_rpow hb0.le (by norm_num), show (1 : ℝ) - α = -(α - 1) by ring, rpow_neg hb0.le,
      rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have : 0 < b ^ (α - 1) := rpow_pos_of_pos hb0 _
    have : 0 < (2 : ℝ) ^ (α - 1) := rpow_pos_of_pos (by norm_num) _
    field_simp
  have hμα : μ ^ (-α) = (1 + R) ^ α * lam ^ (-α) := by
    rw [hμdef, div_rpow hlam.le hR1.le, rpow_neg hlam.le, rpow_neg hR1.le]
    have : 0 < lam ^ α := rpow_pos_of_pos hlam _
    have : 0 < (1 + R) ^ α := rpow_pos_of_pos hR1 _
    field_simp
  have hexp := exp_neg_mul_rpow_le hα0.le hα1 hb0.le hlam
  calc b ^ (1 - α) * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
        exp (-(lam * (b - m.t (i + 1)))) * m.t (i + 1) ^ (α - 1)
      ≤ b ^ (1 - α) * ((b / 2) ^ (α - 1) * ((1 + R) ^ (1 - α) / α * μ ^ (-α) +
          exp (-(lam * (b / 2))) * b ^ α / (α * Gamma (α + 1)))) :=
        mul_le_mul_of_nonneg_left hsum (rpow_nonneg hb0.le _)
    _ = 2 ^ (1 - α) * ((1 + R) ^ (1 - α) / α * μ ^ (-α) +
          exp (-(lam * (b / 2))) * b ^ α / (α * Gamma (α + 1))) := by
        rw [← mul_assoc, hpow]
    _ ≤ 2 ^ (1 - α) * ((1 + R) ^ (1 - α) / α * ((1 + R) ^ α * lam ^ (-α)) +
          2 ^ α * lam ^ (-α) / (α * Gamma (α + 1))) := by
        rw [hμα]
        apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (by norm_num) _)
        apply add_le_add le_rfl
        exact div_le_div_of_nonneg_right hexp (mul_pos hα0 hΓ).le
    _ = _ := by ring

/-- The history sum without exponential weight:
`t_{k+1}^{1-α} ∑_{i<k} (h_i d_{k,i}/h_k) t_{i+1}^{α-1}
≤ 2^{1-α} ((1+R)^{1-α}/α + 1/α)/Γ(α+1) · t_{k+1}^α`. -/
lemma slope_sum_le_rpow {R : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hR : 0 ≤ R)
    (hstep : ∀ i, i + 1 < m.N → m.h i ≤ R * m.h (i + 1)) {k : ℕ} (hk : k < m.N) :
    m.t (k + 1) ^ (1 - α) * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
        m.t (i + 1) ^ (α - 1) ≤
      2 ^ (1 - α) * ((1 + R) ^ (1 - α) / α + 1 / α) / Gamma (α + 1) * m.t (k + 1) ^ α := by
  set b := m.t (k + 1) with hb
  have hb0 : 0 < b := by
    have := m.t_lt_t (show 0 < k + 1 by omega) (show k + 1 ≤ m.N by omega)
    rwa [m.t_zero] at this
  have hR1 : 0 < 1 + R := by linarith
  have hCR : 0 ≤ (1 + R) ^ (1 - α) / α := div_nonneg (rpow_nonneg hR1.le _) hα0.le
  have hΓ := Gamma_add_one_pos hα0
  have hA : ∑ i ∈ Finset.range k, ab1Weight α m.t (k + 1) i ≤ kernelInt α b := by
    rw [hb, ← m.sum_ab1Weight hα0 (k + 1), Finset.sum_range_succ]
    have := m.ab1Weight_nonneg hα0 (show k < k + 1 by omega) (show k + 1 ≤ m.N by omega)
    linarith
  have hT := m.sum_rpow_sub_le hα0 hk
  have hsum : ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
        m.t (i + 1) ^ (α - 1) ≤
      (b / 2) ^ (α - 1) * ((1 + R) ^ (1 - α) / α * kernelInt α b +
        b ^ α / (α * Gamma (α + 1))) := by
    calc _ ≤ ∑ i ∈ Finset.range k, (b / 2) ^ (α - 1) *
          ((1 + R) ^ (1 - α) / α * ab1Weight α m.t (k + 1) i +
            (m.t (i + 1) ^ α - m.t i ^ α) / (α * Gamma (α + 1))) := by
          apply Finset.sum_le_sum
          intro i hi
          have h := m.slope_term_le hα0 hα1 hR le_rfl hstep hk (Finset.mem_range.mp hi)
          simp only [zero_mul, zero_div, neg_zero, exp_zero, mul_one, one_mul] at h
          exact h
      _ = (b / 2) ^ (α - 1) * ((1 + R) ^ (1 - α) / α *
            ∑ i ∈ Finset.range k, ab1Weight α m.t (k + 1) i +
          (∑ i ∈ Finset.range k, (m.t (i + 1) ^ α - m.t i ^ α)) / (α * Gamma (α + 1))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (by linarith) _)
          apply add_le_add (mul_le_mul_of_nonneg_left hA hCR)
          exact div_le_div_of_nonneg_right hT (mul_pos hα0 hΓ).le
  have hpow : b ^ (1 - α) * (b / 2) ^ (α - 1) = 2 ^ (1 - α) := by
    rw [div_rpow hb0.le (by norm_num), show (1 : ℝ) - α = -(α - 1) by ring, rpow_neg hb0.le,
      rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have : 0 < b ^ (α - 1) := rpow_pos_of_pos hb0 _
    have : 0 < (2 : ℝ) ^ (α - 1) := rpow_pos_of_pos (by norm_num) _
    field_simp
  calc b ^ (1 - α) * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
        m.t (i + 1) ^ (α - 1)
      ≤ b ^ (1 - α) * ((b / 2) ^ (α - 1) * ((1 + R) ^ (1 - α) / α * kernelInt α b +
          b ^ α / (α * Gamma (α + 1)))) :=
        mul_le_mul_of_nonneg_left hsum (rpow_nonneg hb0.le _)
    _ = 2 ^ (1 - α) * ((1 + R) ^ (1 - α) / α * kernelInt α b +
          b ^ α / (α * Gamma (α + 1))) := by rw [← mul_assoc, hpow]
    _ = _ := by rw [kernelInt]; field_simp

end Mesh

/-! ### Lipschitz bounds from (Reg) -/

/-- Hypothesis (Reg) gives differentiability of `f` and a bound `C` on `Df` on
`Q × [0, T]`. -/
lemma RegHyp.exists_fderiv_bound {f : E → ℝ → E} {Q : Set E} (hreg : RegHyp f Q T) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ Q ×ˢ Icc 0 T, DifferentiableAt ℝ (Function.uncurry f) p ∧
      ‖fderiv ℝ (Function.uncurry f) p‖ ≤ C := by
  obtain ⟨O, hO, hQO, hf, C, hC⟩ := hreg
  refine ⟨max C 0, le_max_right _ _, fun p hp => ⟨?_, ?_⟩⟩
  · exact (hf.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds (hQO hp))
  · exact (hC p (hQO hp)).1.trans (le_max_left _ _)

/-- (Reg) and the convexity of `Q` give the joint bound
`|f(x, s) - f(y, r)| ≤ L (|x - y| + |s - r|)` for `x, y ∈ Q` and `s, r ∈ [0, T]`. -/
lemma RegHyp.exists_lipschitz {f : E → ℝ → E} {Q : Set E} (hreg : RegHyp f Q T)
    (hQ : Convex ℝ Q) : ∃ L, 0 ≤ L ∧ ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ L * (‖x - y‖ + |s - r|) := by
  obtain ⟨C, hC0, hC⟩ := hreg.exists_fderiv_bound
  refine ⟨C, hC0, fun x hx y hy s hs r hr => ?_⟩
  have hconv : Convex ℝ (Q ×ˢ Icc 0 T) := hQ.prod (convex_Icc 0 T)
  have := hconv.norm_image_sub_le_of_norm_fderiv_le (f := Function.uncurry f)
    (fun p hp => (hC p hp).1) (fun p hp => (hC p hp).2) (x := (y, r)) (y := (x, s))
    ⟨hy, hr⟩ ⟨hx, hs⟩
  simp only [Function.uncurry_apply_pair] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  exact max_le (by linarith [abs_nonneg (s - r)]) (by linarith [norm_nonneg (x - y)])

/-! ### The weighted slope bound -/

section SlopeBound

variable {f : E → ℝ → E} {u0 : E} {Q : Set E} {L : ℝ}

/-- `|G_{i+1} - G_i| ≤ L h_i (|V_i| + 1)`, from the joint Lipschitz bound. -/
lemma Mesh.norm_forcing_sub_le (m : Mesh T)
    (hlip : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ L * (‖x - y‖ + |s - r|))
    (hU : ∀ n ≤ m.N, ab1Seq α m.t f u0 n ∈ Q) {i : ℕ} (hi : i < m.N) :
    ‖f (ab1Seq α m.t f u0 (i + 1)) (m.t (i + 1)) - f (ab1Seq α m.t f u0 i) (m.t i)‖ ≤
      L * m.h i * (‖m.slope (ab1Seq α m.t f u0) i‖ + 1) := by
  have hhi := m.h_pos hi
  have h := hlip _ (hU (i + 1) hi) _ (hU i hi.le) _ ⟨m.t_nonneg hi, m.t_le_T hi⟩ _
    ⟨m.t_nonneg hi.le, m.t_le_T hi.le⟩
  have hdiff : ab1Seq α m.t f u0 (i + 1) - ab1Seq α m.t f u0 i =
      m.h i • m.slope (ab1Seq α m.t f u0) i := by
    simp only [Mesh.slope, smul_smul, mul_inv_cancel₀ hhi.ne', one_smul]
  have habs : |m.t (i + 1) - m.t i| = m.h i := abs_of_pos hhi
  rw [hdiff, norm_smul, Real.norm_of_nonneg hhi.le, habs] at h
  calc _ ≤ L * (m.h i * ‖m.slope (ab1Seq α m.t f u0) i‖ + m.h i) := h
    _ = L * m.h i * (‖m.slope (ab1Seq α m.t f u0) i‖ + 1) := by ring

/-- The slope recursion: `|V_k| ≤ ⟨K_α⟩_k |G_0| + L ∑_{i<k} (h_i d_{k,i}/h_k)(|V_i| + 1)`,
where `⟨K_α⟩_k = (K_{α+1}(t_{k+1}) - K_{α+1}(t_k))/h_k`. -/
lemma Mesh.norm_slope_le_rec (m : Mesh T) (hα0 : 0 < α)
    (hlip : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ L * (‖x - y‖ + |s - r|))
    (hU : ∀ n ≤ m.N, ab1Seq α m.t f u0 n ∈ Q) {k : ℕ} (hk : k < m.N) :
    ‖m.slope (ab1Seq α m.t f u0) k‖ ≤
      (kernelInt α (m.t (k + 1)) - kernelInt α (m.t k)) / m.h k * ‖f u0 0‖ +
        L * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
          (‖m.slope (ab1Seq α m.t f u0) i‖ + 1) := by
  have hhk := m.h_pos hk
  have hK : 0 ≤ kernelInt α (m.t (k + 1)) - kernelInt α (m.t k) :=
    sub_nonneg.mpr (kernelInt_le_kernelInt hα0 (m.t_nonneg (by omega)) (m.lt_succ k hk).le)
  rw [Mesh.slope, ab1Seq_succ_sub_eq hα0 m.t_zero, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hhk.le)]
  calc (m.h k)⁻¹ * ‖(kernelInt α (m.t (k + 1)) - kernelInt α (m.t k)) • f u0 0 +
        ∑ i ∈ Finset.range k, slopeWeight α m.t k i •
          (f (ab1Seq α m.t f u0 (i + 1)) (m.t (i + 1)) - f (ab1Seq α m.t f u0 i) (m.t i))‖
      ≤ (m.h k)⁻¹ * ((kernelInt α (m.t (k + 1)) - kernelInt α (m.t k)) * ‖f u0 0‖ +
          ∑ i ∈ Finset.range k, slopeWeight α m.t k i *
            (L * m.h i * (‖m.slope (ab1Seq α m.t f u0) i‖ + 1))) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hhk.le)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg hK]
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          have hik := Finset.mem_range.mp hi
          have hd := m.slopeWeight_nonneg hα0 hk hik
          rw [norm_smul, Real.norm_of_nonneg hd]
          exact mul_le_mul_of_nonneg_left (m.norm_forcing_sub_le hlip hU (by omega)) hd
    _ = _ := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · field_simp
        · apply Finset.sum_congr rfl; intro i _; field_simp

/-- **Weighted slope bound** (first assertion of Theorem 6.5): there is a constant `C`,
depending only on `α`, `R`, `L`, `|f(u₀, 0)|` and `T`, such that `t_{k+1}^{1-α} |V_k| ≤ C`
for every mesh with `h_i ≤ R h_{i+1}` whose AB1 values lie in `Q`. -/
theorem ab1_slope_bound_uniform {R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ L * (‖x - y‖ + |s - r|)) :
    ∃ C, ∀ m : Mesh T, (∀ i, i + 1 < m.N → m.h i ≤ R * m.h (i + 1)) →
      (∀ n ≤ m.N, ab1Seq α m.t f u0 n ∈ Q) → SlopeBound α m (ab1Seq α m.t f u0) C := by
  have hΓ := Gamma_add_one_pos hα0
  have hR1 : 0 < 1 + R := by linarith
  set CR := (1 + R) ^ (1 - α) / α with hCRdef
  have hCR : 0 ≤ CR := div_nonneg (rpow_nonneg hR1.le _) hα0.le
  set CG := 2 ^ (1 - α) * (CR * (1 + R) ^ α + 2 ^ α / (α * Gamma (α + 1))) with hCGdef
  have hCG : 0 ≤ CG := mul_nonneg (rpow_nonneg (by norm_num) _)
    (add_nonneg (mul_nonneg hCR (rpow_nonneg hR1.le _))
      (div_nonneg (rpow_nonneg (by norm_num) _) (mul_pos hα0 hΓ).le))
  set lam := (2 * L * CG + 1) ^ (1 / α) with hlamdef
  have hbase : 0 < 2 * L * CG + 1 := by positivity
  have hlam : 0 < lam := rpow_pos_of_pos hbase _
  have hlamα : lam ^ (-α) = (2 * L * CG + 1)⁻¹ := by
    rw [hlamdef, ← rpow_mul hbase.le, show 1 / α * -α = -1 by field_simp, rpow_neg_one]
  have hsmall : L * CG * lam ^ (-α) ≤ 1 / 2 := by
    rw [hlamα, ← div_eq_mul_inv, div_le_iff₀ hbase]; linarith
  set G0 := ‖f u0 0‖ with hG0
  set M0 := 2 * ((G0 + L * CR * T) / Gamma (α + 1)) with hM0def
  refine ⟨M0 * exp (lam * T), fun m hstep hU => ?_⟩
  have hT : 0 ≤ T := m.T_nonneg
  have hM0 : 0 ≤ M0 := by positivity
  set U := ab1Seq α m.t f u0 with hUdef
  have hpos : ∀ j, j ≤ m.N → 0 < j → 0 < m.t j := fun j hj hj0 => by
    have := m.t_lt_t hj0 hj; rwa [m.t_zero] at this
  -- The exponentially weighted slopes are bounded by `M0`, by strong induction.
  have key : ∀ k < m.N,
      exp (-(lam * m.t (k + 1))) * m.t (k + 1) ^ (1 - α) * ‖m.slope U k‖ ≤ M0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      set b := m.t (k + 1) with hb
      have hb0 : 0 < b := hpos (k + 1) hk (by omega)
      have hbT : b ≤ T := m.t_le_T hk
      set w := exp (-(lam * b)) * b ^ (1 - α) with hw
      have hw0 : 0 ≤ w := mul_nonneg (exp_pos _).le (rpow_nonneg hb0.le _)
      have hwb : w ≤ b ^ (1 - α) := by
        have : exp (-(lam * b)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
        calc w ≤ 1 * b ^ (1 - α) := mul_le_mul_of_nonneg_right this (rpow_nonneg hb0.le _)
          _ = b ^ (1 - α) := one_mul _
      have hbb : b ^ (1 - α) * b ^ (α - 1) = 1 := by
        rw [← rpow_add hb0, show 1 - α + (α - 1) = (0 : ℝ) by ring, rpow_zero]
      -- The three parts of the recursion.
      have hrec := m.norm_slope_le_rec hα0 hlip hU hk
      have hfirst : w * ((kernelInt α b - kernelInt α (m.t k)) / m.h k * G0) ≤
          G0 / Gamma (α + 1) := by
        have h1 := m.kernelInt_succ_sub_le hα0 hα1.le hk (p := 0) (m.t_nonneg (by omega))
        simp only [sub_zero] at h1
        have h2 : (kernelInt α b - kernelInt α (m.t k)) / m.h k ≤ b ^ (α - 1) / Gamma (α + 1) := by
          rw [div_le_iff₀ (m.h_pos hk)]
          calc _ ≤ m.h k * b ^ (α - 1) / Gamma (α + 1) := h1
            _ = _ := by ring
        have h3 : 0 ≤ (kernelInt α b - kernelInt α (m.t k)) / m.h k :=
          div_nonneg (sub_nonneg.mpr (kernelInt_le_kernelInt hα0 (m.t_nonneg (by omega))
            (m.lt_succ k hk).le)) (m.h_pos hk).le
        calc w * ((kernelInt α b - kernelInt α (m.t k)) / m.h k * G0)
            ≤ b ^ (1 - α) * (b ^ (α - 1) / Gamma (α + 1) * G0) :=
              mul_le_mul hwb (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
                (mul_nonneg h3 (norm_nonneg _)) (rpow_nonneg hb0.le _)
          _ = (b ^ (1 - α) * b ^ (α - 1)) * G0 / Gamma (α + 1) := by ring
          _ = G0 / Gamma (α + 1) := by rw [hbb, one_mul]
      have hthird : w * (L * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k) ≤
          L * CR * T / Gamma (α + 1) := by
        have hs := m.sum_slopeWeight_le hα0 hα1.le hR hstep hk
        have hs0 : 0 ≤ ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k :=
          Finset.sum_nonneg fun i hi => div_nonneg (mul_nonneg (m.h_pos (by
            have := Finset.mem_range.mp hi; omega)).le
            (m.slopeWeight_nonneg hα0 hk (Finset.mem_range.mp hi))) (m.h_pos hk).le
        calc w * (L * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k)
            ≤ b ^ (1 - α) * (L * (CR * kernelInt α b)) :=
              mul_le_mul hwb (mul_le_mul_of_nonneg_left hs hL) (mul_nonneg hL hs0)
                (rpow_nonneg hb0.le _)
          _ = L * CR * (b ^ (1 - α) * b ^ α) / Gamma (α + 1) := by rw [kernelInt]; ring
          _ = L * CR * b / Gamma (α + 1) := by
              rw [← rpow_add hb0, show 1 - α + α = (1 : ℝ) by ring, rpow_one]
          _ ≤ L * CR * T / Gamma (α + 1) := by
              apply div_le_div_of_nonneg_right _ hΓ.le
              exact mul_le_mul_of_nonneg_left hbT (mul_nonneg hL hCR)
      have hsecond : w * (L * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
          ‖m.slope U i‖) ≤ L * CG * lam ^ (-α) * M0 := by
        have hterm : ∀ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
            (w * ‖m.slope U i‖) ≤ M0 * b ^ (1 - α) * (m.h i * slopeWeight α m.t k i / m.h k *
              exp (-(lam * (b - m.t (i + 1)))) * m.t (i + 1) ^ (α - 1)) := by
          intro i hi
          have hik := Finset.mem_range.mp hi
          have hti := hpos (i + 1) (by omega) (by omega)
          have hih := ih i hik (by omega)
          have hc0 : 0 ≤ m.h i * slopeWeight α m.t k i / m.h k :=
            div_nonneg (mul_nonneg (m.h_pos (by omega)).le (m.slopeWeight_nonneg hα0 hk hik))
              (m.h_pos hk).le
          have htt : m.t (i + 1) ^ (α - 1) * m.t (i + 1) ^ (1 - α) = 1 := by
            rw [← rpow_add hti, show α - 1 + (1 - α) = (0 : ℝ) by ring, rpow_zero]
          have hexp : exp (-(lam * b)) =
              exp (-(lam * (b - m.t (i + 1)))) * exp (-(lam * m.t (i + 1))) := by
            rw [← exp_add]; ring_nf
          have hwV : w * ‖m.slope U i‖ = b ^ (1 - α) * exp (-(lam * (b - m.t (i + 1)))) *
              m.t (i + 1) ^ (α - 1) * (exp (-(lam * m.t (i + 1))) * m.t (i + 1) ^ (1 - α) *
                ‖m.slope U i‖) := by
            rw [hw, hexp]
            calc exp (-(lam * (b - m.t (i + 1)))) * exp (-(lam * m.t (i + 1))) * b ^ (1 - α) *
                  ‖m.slope U i‖
                = exp (-(lam * (b - m.t (i + 1)))) * exp (-(lam * m.t (i + 1))) * b ^ (1 - α) *
                    (m.t (i + 1) ^ (α - 1) * m.t (i + 1) ^ (1 - α)) * ‖m.slope U i‖ := by
                  rw [htt, mul_one]
              _ = _ := by ring
          have hbnd : w * ‖m.slope U i‖ ≤ b ^ (1 - α) * exp (-(lam * (b - m.t (i + 1)))) *
              m.t (i + 1) ^ (α - 1) * M0 := by
            rw [hwV]
            exact mul_le_mul_of_nonneg_left hih (by positivity)
          calc m.h i * slopeWeight α m.t k i / m.h k * (w * ‖m.slope U i‖)
              ≤ m.h i * slopeWeight α m.t k i / m.h k * (b ^ (1 - α) *
                  exp (-(lam * (b - m.t (i + 1)))) * m.t (i + 1) ^ (α - 1) * M0) :=
                mul_le_mul_of_nonneg_left hbnd hc0
            _ = _ := by ring
        have hsum := m.slope_sum_le hα0 hα1.le hR hlam hstep hk
        calc w * (L * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
              ‖m.slope U i‖)
            = L * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
                (w * ‖m.slope U i‖) := by
              rw [mul_left_comm, Finset.mul_sum]
              congr 1
              apply Finset.sum_congr rfl; intro i _; ring
          _ ≤ L * ∑ i ∈ Finset.range k, M0 * b ^ (1 - α) * (m.h i * slopeWeight α m.t k i /
                m.h k * exp (-(lam * (b - m.t (i + 1)))) * m.t (i + 1) ^ (α - 1)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hL
          _ = L * M0 * (b ^ (1 - α) * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i /
                m.h k * exp (-(lam * (b - m.t (i + 1)))) * m.t (i + 1) ^ (α - 1)) := by
              rw [← Finset.mul_sum]; ring
          _ ≤ L * M0 * (CG * lam ^ (-α)) :=
              mul_le_mul_of_nonneg_left hsum (mul_nonneg hL hM0)
          _ = L * CG * lam ^ (-α) * M0 := by ring
      have hsplit : ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
            (‖m.slope U i‖ + 1) =
          ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k * ‖m.slope U i‖ +
            ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      have hhalf : L * CG * lam ^ (-α) * M0 ≤ M0 / 2 := by nlinarith
      have hM0half : G0 / Gamma (α + 1) + L * CR * T / Gamma (α + 1) = M0 / 2 := by
        rw [hM0def]; ring
      calc exp (-(lam * b)) * b ^ (1 - α) * ‖m.slope U k‖ = w * ‖m.slope U k‖ := rfl
        _ ≤ w * ((kernelInt α b - kernelInt α (m.t k)) / m.h k * G0 +
            L * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
              (‖m.slope U i‖ + 1)) := mul_le_mul_of_nonneg_left hrec hw0
        _ = w * ((kernelInt α b - kernelInt α (m.t k)) / m.h k * G0) +
            w * (L * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
              ‖m.slope U i‖) +
            w * (L * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k) := by
          rw [hsplit]; ring
        _ ≤ G0 / Gamma (α + 1) + L * CG * lam ^ (-α) * M0 + L * CR * T / Gamma (α + 1) :=
          add_le_add (add_le_add hfirst hsecond) hthird
        _ ≤ M0 := by linarith
  intro k hk
  have hk' := key k hk
  have hpos' : 0 < exp (lam * m.t (k + 1)) := exp_pos _
  calc m.t (k + 1) ^ (1 - α) * ‖m.slope U k‖
      = exp (lam * m.t (k + 1)) *
          (exp (-(lam * m.t (k + 1))) * m.t (k + 1) ^ (1 - α) * ‖m.slope U k‖) := by
        rw [← mul_assoc, ← mul_assoc, ← exp_add]; simp
    _ ≤ exp (lam * T) * M0 :=
        mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (m.t_le_T hk) hlam.le)) hk'
          (mul_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg (m.t_nonneg hk) _))
            (norm_nonneg _)) (exp_pos _).le
    _ = M0 * exp (lam * T) := mul_comm _ _

end SlopeBound

/-! ### Regularity of the exact solution -/

/-- (Sol_1) in the form used below: `u` is differentiable on `(0, T)`,
`|u'(s)| ≤ C_u s^{α-1}` there, and `u'` is uniformly continuous on `(a, T)` for each
`a > 0`. -/
lemma SolutionRegularity.exists_deriv_bound {u : ℝ → E} (hsol : SolutionRegularity 1 α T u) :
    ∃ Cu, 0 ≤ Cu ∧
      (∀ s ∈ Ioo 0 T, HasDerivAt u (deriv u s) s ∧ ‖deriv u s‖ ≤ Cu * s ^ (α - 1)) ∧
      ∀ a > 0, UniformContinuousOn (deriv u) (Ioo a T) := by
  obtain ⟨hcd, C, hC⟩ := hsol
  have hdiff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ u s := fun s hs =>
    (hcd.differentiableOn (by norm_num)).differentiableAt (Ioc_mem_nhds hs.1 hs.2)
  have hderiv_eq : ∀ s ∈ Ioo 0 T, derivWithin u (Ioc 0 T) s = deriv u s := fun s hs =>
    derivWithin_of_mem_nhds (Ioc_mem_nhds hs.1 hs.2)
  refine ⟨max C 0, le_max_right _ _, fun s hs => ⟨(hdiff s hs).hasDerivAt, ?_⟩, fun a ha => ?_⟩
  · have := hC 1 le_rfl le_rfl s ⟨hs.1, hs.2.le⟩
    rw [iteratedDerivWithin_one, hderiv_eq s hs, Nat.cast_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hs.1.le _))
  · have hcont : ContinuousOn (derivWithin u (Ioc 0 T)) (Ioc 0 T) :=
      hcd.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 T) (by norm_num)
    have huc : UniformContinuousOn (derivWithin u (Ioc 0 T)) (Icc a T) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (hcont.mono fun x hx => ⟨ha.trans_le hx.1, hx.2⟩)
    exact (huc.mono Ioo_subset_Icc_self).congr fun x hx =>
      hderiv_eq x ⟨ha.trans hx.1, hx.2⟩

/-! ### The bound on `E_h` -/

/-- **Bound on `E_h`** (Theorem 6.5): `s^{1-α} |g'(s) - H_i| ≤ C` on each cell, uniformly
over the meshes with `h_i ≤ R h_{i+1}` whose AB1 values lie in `Q`. -/
theorem ab1_forcing_derivative_bound_uniform [FiniteDimensional ℝ E] {R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 ≤ R)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q) (hreg : RegHyp f Q T)
    (hsol : SolutionRegularity 1 α T u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) :
    ∃ C, ∀ m : Mesh T, (∀ i, i + 1 < m.N → m.h i ≤ R * m.h (i + 1)) →
      (∀ n ≤ m.N, ab1Seq α m.t f u0 n ∈ Q) →
        ForcingDerivativeBound α m f u (ab1Seq α m.t f u0) C := by
  obtain ⟨L, hL, hlip⟩ := hreg.exists_lipschitz hQ
  obtain ⟨Cf, hCf, hfd⟩ := hreg.exists_fderiv_bound
  obtain ⟨Cu, hCu, hder, -⟩ := hsol.exists_deriv_bound
  obtain ⟨M, hM⟩ := ab1_slope_bound_uniform (f := f) (u0 := u0) hα0 hα1 hR hL hlip
  refine ⟨Cf * (Cu + T ^ (1 - α)) + L * (M + T ^ (1 - α)), fun m hstep hU => ?_⟩
  intro i hi s hs
  have hT : 0 ≤ T := m.T_nonneg
  have hs0 : 0 < s := (m.t_nonneg hi.le).trans_lt hs.1
  have hsT : s < T := hs.2.trans_le (m.t_le_T hi)
  have hsT' : s ^ (1 - α) ≤ T ^ (1 - α) := rpow_le_rpow hs0.le hsT.le (by linarith)
  -- The derivative of the forcing.
  obtain ⟨hu', hu'b⟩ := hder s ⟨hs0, hsT⟩
  have hmem : (u s, s) ∈ Q ×ˢ Icc 0 T := ⟨huQ s ⟨hs0.le, hsT.le⟩, hs0.le, hsT.le⟩
  have hF : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (u s, s)) (u s, s) :=
    (hfd _ hmem).1.hasFDerivAt
  have hg : HasDerivAt (fun r => f (u r) r)
      (fderiv ℝ (Function.uncurry f) (u s, s) (deriv u s, 1)) s :=
    hF.comp_hasDerivAt (f := fun r => (u r, r)) s (hu'.prodMk (hasDerivAt_id s))
  have hgb : s ^ (1 - α) * ‖deriv (fun r => f (u r) r) s‖ ≤ Cf * (Cu + T ^ (1 - α)) := by
    rw [hg.deriv]
    have h1 : ‖fderiv ℝ (Function.uncurry f) (u s, s) (deriv u s, 1)‖ ≤
        Cf * (‖deriv u s‖ + 1) := by
      refine ((fderiv ℝ (Function.uncurry f) (u s, s)).le_opNorm _).trans ?_
      refine mul_le_mul (hfd _ hmem).2 ?_ (norm_nonneg _) hCf
      rw [Prod.norm_def]
      simp only [norm_one]
      exact max_le (by linarith) (by linarith [norm_nonneg (deriv u s)])
    have hss : s ^ (1 - α) * s ^ (α - 1) = 1 := by
      rw [← rpow_add hs0, show 1 - α + (α - 1) = (0 : ℝ) by ring, rpow_zero]
    calc s ^ (1 - α) * ‖fderiv ℝ (Function.uncurry f) (u s, s) (deriv u s, 1)‖
        ≤ s ^ (1 - α) * (Cf * (‖deriv u s‖ + 1)) :=
          mul_le_mul_of_nonneg_left h1 (rpow_nonneg hs0.le _)
      _ = Cf * (s ^ (1 - α) * ‖deriv u s‖ + s ^ (1 - α)) := by ring
      _ ≤ Cf * (Cu + T ^ (1 - α)) := by
          apply mul_le_mul_of_nonneg_left _ hCf
          apply add_le_add _ hsT'
          calc s ^ (1 - α) * ‖deriv u s‖ ≤ s ^ (1 - α) * (Cu * s ^ (α - 1)) :=
                mul_le_mul_of_nonneg_left hu'b (rpow_nonneg hs0.le _)
            _ = Cu * (s ^ (1 - α) * s ^ (α - 1)) := by ring
            _ = Cu := by rw [hss, mul_one]
  -- The slope of the nodal forcing.
  have hH : s ^ (1 - α) * ‖m.slope (fun j => f (ab1Seq α m.t f u0 j) (m.t j)) i‖ ≤
      L * (M + T ^ (1 - α)) := by
    have hhi := m.h_pos hi
    have hG := m.norm_forcing_sub_le hlip hU hi
    have hslope : ‖m.slope (fun j => f (ab1Seq α m.t f u0 j) (m.t j)) i‖ ≤
        L * (‖m.slope (ab1Seq α m.t f u0) i‖ + 1) := by
      rw [Mesh.slope, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhi.le),
        inv_mul_le_iff₀ hhi]
      calc _ ≤ L * m.h i * (‖m.slope (ab1Seq α m.t f u0) i‖ + 1) := hG
        _ = _ := by ring
    have hti : s ^ (1 - α) ≤ m.t (i + 1) ^ (1 - α) := rpow_le_rpow hs0.le hs.2.le (by linarith)
    have hMi := hM m hstep hU i hi
    calc s ^ (1 - α) * ‖m.slope (fun j => f (ab1Seq α m.t f u0 j) (m.t j)) i‖
        ≤ s ^ (1 - α) * (L * (‖m.slope (ab1Seq α m.t f u0) i‖ + 1)) :=
          mul_le_mul_of_nonneg_left hslope (rpow_nonneg hs0.le _)
      _ = L * (s ^ (1 - α) * ‖m.slope (ab1Seq α m.t f u0) i‖ + s ^ (1 - α)) := by ring
      _ ≤ L * (M + T ^ (1 - α)) := by
          apply mul_le_mul_of_nonneg_left _ hL
          apply add_le_add _ hsT'
          exact (mul_le_mul_of_nonneg_right hti (norm_nonneg _)).trans hMi
  calc s ^ (1 - α) * ‖deriv (fun r => f (u r) r) s -
        m.slope (fun j => f (ab1Seq α m.t f u0 j) (m.t j)) i‖
      ≤ s ^ (1 - α) * (‖deriv (fun r => f (u r) r) s‖ +
          ‖m.slope (fun j => f (ab1Seq α m.t f u0 j) (m.t j)) i‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (rpow_nonneg hs0.le _)
    _ = s ^ (1 - α) * ‖deriv (fun r => f (u r) r) s‖ +
          s ^ (1 - α) * ‖m.slope (fun j => f (ab1Seq α m.t f u0 j) (m.t j)) i‖ := by ring
    _ ≤ _ := add_le_add hgb hH

/-! ### Convergence away from zero: the discrete cutoff -/

/-- **Clamped summation by parts.** Let `0 ≤ w_0 ≤ w_1 ≤ ⋯ ≤ w_{k-1}`, `β ≥ 0` and
`|φ_i| ≤ ε` for `i ≤ k`. Splitting `w_i = min(w_i, β) + (w_i - min(w_i, β))` and summing the
first part by parts gives
`|∑_{i<k} w_i (φ_{i+1} - φ_i)| ≤ 2βε + ∑_{i<k} (w_i - min(w_i, β)) |φ_{i+1} - φ_i|`.
This replaces the smooth kernel cutoff `K^η` of Appendix B. -/
lemma norm_sum_smul_sub_le_clamp {w : ℕ → ℝ} {φ : ℕ → E} {k : ℕ} {β ε : ℝ} (hβ : 0 ≤ β)
    (hw0 : ∀ i < k, 0 ≤ w i) (hmono : ∀ i, i + 1 < k → w i ≤ w (i + 1))
    (hφ : ∀ i ≤ k, ‖φ i‖ ≤ ε) :
    ‖∑ i ∈ Finset.range k, w i • (φ (i + 1) - φ i)‖ ≤
      2 * β * ε + ∑ i ∈ Finset.range k, (w i - min (w i) β) * ‖φ (i + 1) - φ i‖ := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hφ 0 (Nat.zero_le _))
  set a : ℕ → ℝ := fun i => match i with
    | 0 => 0
    | j + 1 => min (w j) β with ha
  have ha0 : a 0 = 0 := rfl
  have haS : ∀ j, a (j + 1) = min (w j) β := fun j => rfl
  have hamono : ∀ i < k, a i ≤ a (i + 1) := by
    intro i hi
    cases i with
    | zero => rw [ha0, haS]; exact le_min (hw0 0 hi) hβ
    | succ j => rw [haS, haS]; exact min_le_min_right _ (hmono j (by omega))
  have hak : 0 ≤ a k ∧ a k ≤ β := by
    cases k with
    | zero => exact ⟨le_rfl, hβ⟩
    | succ j => rw [haS]; exact ⟨le_min (hw0 j (by omega)) hβ, min_le_right _ _⟩
  -- The clamped part, summed by parts.
  have hparts := sum_range_sub_smul_eq_by_parts a φ k
  rw [ha0, zero_smul, zero_sub] at hparts
  have hclamp : ∑ i ∈ Finset.range k, min (w i) β • (φ (i + 1) - φ i) =
      ∑ i ∈ Finset.range k, (a i - a (i + 1)) • φ i + a k • φ k := by
    rw [hparts]; simp only [haS]; abel
  have hclamp_le : ‖∑ i ∈ Finset.range k, min (w i) β • (φ (i + 1) - φ i)‖ ≤ 2 * β * ε := by
    rw [hclamp]
    have h1 : ‖∑ i ∈ Finset.range k, (a i - a (i + 1)) • φ i‖ ≤
        ∑ i ∈ Finset.range k, (a (i + 1) - a i) * ε := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [hamono i hi'])]
      exact (mul_le_mul_of_nonneg_left (hφ i hi'.le) (by linarith [hamono i hi'])).trans_eq
        (by ring)
    have h2 : ∑ i ∈ Finset.range k, (a (i + 1) - a i) * ε = a k * ε := by
      rw [← Finset.sum_mul, Finset.sum_range_sub a k, ha0, sub_zero]
    have h3 : ‖a k • φ k‖ ≤ a k * ε := by
      rw [norm_smul, Real.norm_of_nonneg hak.1]
      exact mul_le_mul_of_nonneg_left (hφ k le_rfl) hak.1
    calc _ ≤ ‖∑ i ∈ Finset.range k, (a i - a (i + 1)) • φ i‖ + ‖a k • φ k‖ := norm_add_le _ _
      _ ≤ a k * ε + a k * ε := add_le_add (h1.trans h2.le) h3
      _ ≤ 2 * β * ε := by nlinarith [hak.2]
  -- The remainder.
  have hrest : ‖∑ i ∈ Finset.range k, (w i - min (w i) β) • (φ (i + 1) - φ i)‖ ≤
      ∑ i ∈ Finset.range k, (w i - min (w i) β) * ‖φ (i + 1) - φ i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (by linarith [min_le_left (w i) β])]
  have hsplit : ∑ i ∈ Finset.range k, w i • (φ (i + 1) - φ i) =
      ∑ i ∈ Finset.range k, min (w i) β • (φ (i + 1) - φ i) +
        ∑ i ∈ Finset.range k, (w i - min (w i) β) • (φ (i + 1) - φ i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [← add_smul]; ring_nf
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hclamp_le hrest)

/-! ### The increment of the AB1 residual -/

open MeasureTheory in
/-- The AB1 residual as a sum of cell integrals,
`R_n = ∑_{i<n} ∫_{t_i}^{t_{i+1}} K_α(t_n - s) (g(t_i) - g(s)) ds` (as in Lemma 3.1). -/
lemma ab1Residual_eq_sum_integral [CompleteSpace E] (hα : 0 < α) (m : Mesh T) {g u : ℝ → E} {u0 : E}
    (hg : ContinuousOn g (Icc 0 T)) {n : ℕ} (hn : n ≤ m.N)
    (hu : u (m.t n) = u0 + ∫ s in (0 : ℝ)..m.t n, kernel α (m.t n - s) • g s) :
    ab1Residual α m.t g u0 u n = ∑ i ∈ Finset.range n,
      ∫ s in m.t i..m.t (i + 1), kernel α (m.t n - s) • (g (m.t i) - g s) := by
  have hcell : ∀ i < n, Icc (m.t i) (m.t (i + 1)) ⊆ Icc 0 T := fun i hi =>
    Icc_subset_Icc (m.t_nonneg (by omega)) (m.t_le_T (by omega))
  have hint : ∀ i < n, IntervalIntegrable (fun s => kernel α (m.t n - s) • g s) volume
      (m.t i) (m.t (i + 1)) := by
    intro i hi
    have hle : m.t i ≤ m.t (i + 1) := (m.lt_succ i (by omega)).le
    exact (intervalIntegrable_kernel hα _ _ _).smul_continuousOn
      ((hg.mono (hcell i hi)).mono (by rw [uIcc_of_le hle]))
  have hsplit : ∫ s in (0 : ℝ)..m.t n, kernel α (m.t n - s) • g s =
      ∑ i ∈ Finset.range n, ∫ s in m.t i..m.t (i + 1), kernel α (m.t n - s) • g s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint, m.t_zero]
  have hweight : ∀ i < n, ab1Weight α m.t n i • g (m.t i) =
      ∫ s in m.t i..m.t (i + 1), kernel α (m.t n - s) • g (m.t i) := by
    intro i _
    rw [intervalIntegral.integral_smul_const, ab1Weight_eq_integral hα]
  rw [ab1Residual, hu, hsplit, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [hweight i hi', ← intervalIntegral.integral_sub
    ((intervalIntegrable_kernel hα (m.t n) (m.t i) (m.t (i + 1))).smul_continuousOn
      continuousOn_const) (hint i hi')]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [smul_sub]

open MeasureTheory in
/-- **Increment of the residual.** If `|g(t_i) - g(s)| ≤ Ψ_i` on cell `i` for `i ≤ k`, then
`|R_{k+1} - R_k| ≤ K_{α+1}(h_k) Ψ_k + ∑_{i<k} (A_{k,i} - A_{k+1,i}) Ψ_i`. -/
lemma norm_ab1Residual_succ_sub_le [CompleteSpace E] (hα0 : 0 < α) (hα1 : α ≤ 1) (m : Mesh T)
    {g u : ℝ → E} {u0 : E} (hg : ContinuousOn g (Icc 0 T))
    (hu : ∀ t ∈ Icc 0 T, u t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • g s)
    {Ψ : ℕ → ℝ} {k : ℕ} (hk : k < m.N)
    (hΨ : ∀ i ≤ k, ∀ s ∈ Icc (m.t i) (m.t (i + 1)), ‖g (m.t i) - g s‖ ≤ Ψ i) :
    ‖ab1Residual α m.t g u0 u (k + 1) - ab1Residual α m.t g u0 u k‖ ≤
      kernelInt α (m.h k) * Ψ k +
        ∑ i ∈ Finset.range k, (ab1Weight α m.t k i - ab1Weight α m.t (k + 1) i) * Ψ i := by
  have hcell : ∀ i ≤ k, Icc (m.t i) (m.t (i + 1)) ⊆ Icc 0 T := fun i hi =>
    Icc_subset_Icc (m.t_nonneg (by omega)) (m.t_le_T (by omega))
  have hψc : ∀ i ≤ k, ContinuousOn (fun s => g (m.t i) - g s) (uIcc (m.t i) (m.t (i + 1))) := by
    intro i hi
    have hle : m.t i ≤ m.t (i + 1) := (m.lt_succ i (by omega)).le
    rw [uIcc_of_le hle]
    exact continuousOn_const.sub (hg.mono (hcell i hi))
  have hint : ∀ n, ∀ i ≤ k, IntervalIntegrable
      (fun s => kernel α (m.t n - s) • (g (m.t i) - g s)) volume (m.t i) (m.t (i + 1)) :=
    fun n i hi => (intervalIntegrable_kernel hα0 _ _ _).smul_continuousOn (hψc i hi)
  rw [ab1Residual_eq_sum_integral hα0 m hg (n := k + 1) hk
      (hu _ ⟨m.t_nonneg hk, m.t_le_T hk⟩),
    ab1Residual_eq_sum_integral hα0 m hg (n := k) hk.le
      (hu _ ⟨m.t_nonneg hk.le, m.t_le_T hk.le⟩), Finset.sum_range_succ]
  have hrw : ((∑ i ∈ Finset.range k,
        ∫ s in m.t i..m.t (i + 1), kernel α (m.t (k + 1) - s) • (g (m.t i) - g s)) +
      ∫ s in m.t k..m.t (k + 1), kernel α (m.t (k + 1) - s) • (g (m.t k) - g s)) -
      (∑ i ∈ Finset.range k,
        ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • (g (m.t i) - g s)) =
      (∫ s in m.t k..m.t (k + 1), kernel α (m.t (k + 1) - s) • (g (m.t k) - g s)) +
      ∑ i ∈ Finset.range k, ∫ s in m.t i..m.t (i + 1),
        (kernel α (m.t (k + 1) - s) - kernel α (m.t k - s)) • (g (m.t i) - g s) := by
    have : ∀ i ∈ Finset.range k, ∫ s in m.t i..m.t (i + 1),
        (kernel α (m.t (k + 1) - s) - kernel α (m.t k - s)) • (g (m.t i) - g s) =
        (∫ s in m.t i..m.t (i + 1), kernel α (m.t (k + 1) - s) • (g (m.t i) - g s)) -
          ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • (g (m.t i) - g s) := by
      intro i hi
      have hi' : i ≤ k := (Finset.mem_range.mp hi).le
      rw [← intervalIntegral.integral_sub (hint (k + 1) i hi') (hint k i hi')]
      apply intervalIntegral.integral_congr
      intro s _
      simp only [sub_smul]
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
    abel
  rw [hrw]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i hi => ?_)))
  · -- The newest cell.
    have hle : m.t k ≤ m.t (k + 1) := (m.lt_succ k hk).le
    calc ‖∫ s in m.t k..m.t (k + 1), kernel α (m.t (k + 1) - s) • (g (m.t k) - g s)‖
        ≤ ∫ s in m.t k..m.t (k + 1), kernel α (m.t (k + 1) - s) * Ψ k := by
          apply intervalIntegral.norm_integral_le_of_norm_le hle
          · refine Filter.Eventually.of_forall fun s hs => ?_
            have hK := kernel_nonneg hα0 (by linarith [hs.2] : 0 ≤ m.t (k + 1) - s)
            rw [norm_smul, Real.norm_of_nonneg hK]
            exact mul_le_mul_of_nonneg_left (hΨ k le_rfl s ⟨hs.1.le, hs.2⟩) hK
          · exact (intervalIntegrable_kernel hα0 _ _ _).mul_const _
      _ = ab1Weight α m.t (k + 1) k * Ψ k := by
          rw [intervalIntegral.integral_mul_const, ab1Weight_eq_integral hα0]
      _ = kernelInt α (m.h k) * Ψ k := by
          rw [ab1Weight, sub_self, kernelInt_zero hα0, sub_zero]; rfl
  · -- The older cells.
    have hik := Finset.mem_range.mp hi
    have hle : m.t i ≤ m.t (i + 1) := (m.lt_succ i (by omega)).le
    have hik1 : m.t (i + 1) ≤ m.t k := m.t_le_t hik (by omega)
    have hkk : m.t k < m.t (k + 1) := m.lt_succ k hk
    calc ‖∫ s in m.t i..m.t (i + 1),
          (kernel α (m.t (k + 1) - s) - kernel α (m.t k - s)) • (g (m.t i) - g s)‖
        ≤ ∫ s in m.t i..m.t (i + 1), (kernel α (m.t k - s) - kernel α (m.t (k + 1) - s)) * Ψ i := by
          apply intervalIntegral.norm_integral_le_of_norm_le hle
          · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) (m.t (i + 1)))]
              with s hs hsI
            have hs' : s < m.t (i + 1) := lt_of_le_of_ne hsI.2 hs
            have hpos : 0 < m.t k - s := by linarith
            have hK := kernel_le_kernel hα0 hα1 hpos (by linarith : m.t k - s ≤ m.t (k + 1) - s)
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
            have := hΨ i hik.le s ⟨hsI.1.le, hsI.2⟩
            calc -(kernel α (m.t (k + 1) - s) - kernel α (m.t k - s)) * ‖g (m.t i) - g s‖
                = (kernel α (m.t k - s) - kernel α (m.t (k + 1) - s)) * ‖g (m.t i) - g s‖ := by
                  ring
              _ ≤ _ := mul_le_mul_of_nonneg_left this (by linarith)
          · exact ((intervalIntegrable_kernel hα0 _ _ _).sub
              (intervalIntegrable_kernel hα0 _ _ _)).mul_const _
      _ = (ab1Weight α m.t k i - ab1Weight α m.t (k + 1) i) * Ψ i := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
            (intervalIntegrable_kernel hα0 _ _ _) (intervalIntegrable_kernel hα0 _ _ _),
            ab1Weight_eq_integral hα0, ab1Weight_eq_integral hα0]

/-! ### Convergence away from zero: the two parts of the slope error -/

namespace Mesh

variable {T : ℝ} (m : Mesh T)

/-- The slope weights increase along the history: `d_{k,i} ≤ d_{k,i+1}` for `i + 1 < k`. -/
lemma slopeWeight_le_succ (hα0 : 0 < α) (hα1 : α ≤ 1) {k i : ℕ} (hk : k < m.N)
    (hik : i + 1 < k) : slopeWeight α m.t k i ≤ slopeWeight α m.t k (i + 1) := by
  have hx : 0 ≤ m.t k - m.t (i + 1 + 1) := sub_nonneg.mpr (m.t_le_t hik (by omega))
  have hxy : m.t k - m.t (i + 1 + 1) ≤ m.t k - m.t (i + 1) := by
    linarith [m.lt_succ (i + 1) (by omega)]
  have := kernelInt_add_sub_antitone hα0 hα1 hx hxy (m.h_pos hk).le
  simp only [slopeWeight]
  have e1 : m.t (k + 1) - m.t (i + 1) = m.t k - m.t (i + 1) + m.h k := by
    simp only [Mesh.h]; ring
  have e2 : m.t (k + 1) - m.t (i + 1 + 1) = m.t k - m.t (i + 1 + 1) + m.h k := by
    simp only [Mesh.h]; ring
  rw [e1, e2]
  exact this

/-- **Part 1** (nodal errors). Let `|φ_i| ≤ ε` for `i ≤ k`, and `|φ_{i+1} - φ_i| ≤ C₁ h_i`
on the cells with `t_{k+1} - t_{i+1} < η`. If every step is at most `θ`, then
`|∑_{i<k} (d_{k,i}/h_k)(φ_{i+1} - φ_i)| ≤ 2 η^{α-1} ε/Γ(α+1)
+ C₁ ((1+R)^{1-α}/α) K_{α+1}(η + θ)`. -/
lemma norm_sum_slopeWeight_smul_le {R : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hR : 0 ≤ R)
    (hstep : ∀ i, i + 1 < m.N → m.h i ≤ R * m.h (i + 1)) {k : ℕ} (hk : k < m.N)
    {φ : ℕ → E} {ε η θ C₁ : ℝ} (hη : 0 < η) (hθ : ∀ i < m.N, m.h i ≤ θ) (hC₁ : 0 ≤ C₁)
    (hφ : ∀ i ≤ k, ‖φ i‖ ≤ ε)
    (hnear : ∀ i < k, m.t (k + 1) - m.t (i + 1) < η → ‖φ (i + 1) - φ i‖ ≤ C₁ * m.h i) :
    ‖∑ i ∈ Finset.range k, (slopeWeight α m.t k i / m.h k) • (φ (i + 1) - φ i)‖ ≤
      2 * (η ^ (α - 1) / Gamma (α + 1)) * ε +
        C₁ * ((1 + R) ^ (1 - α) / α) * kernelInt α (η + θ) := by
  have hhk := m.h_pos hk
  have hΓ := Gamma_add_one_pos hα0
  have hR1 : 0 < 1 + R := by linarith
  have hCR : 0 ≤ (1 + R) ^ (1 - α) / α := div_nonneg (rpow_nonneg hR1.le _) hα0.le
  set β := η ^ (α - 1) / Gamma (α + 1) with hβ
  have hβ0 : 0 ≤ β := div_nonneg (rpow_nonneg hη.le _) hΓ.le
  set b := m.t (k + 1) with hb
  have hw0 : ∀ i < k, 0 ≤ slopeWeight α m.t k i / m.h k := fun i hi =>
    div_nonneg (m.slopeWeight_nonneg hα0 hk hi) hhk.le
  have hmono : ∀ i, i + 1 < k → slopeWeight α m.t k i / m.h k ≤
      slopeWeight α m.t k (i + 1) / m.h k := fun i hi =>
    div_le_div_of_nonneg_right (m.slopeWeight_le_succ hα0 hα1 hk hi) hhk.le
  have hmain := norm_sum_smul_sub_le_clamp (w := fun i => slopeWeight α m.t k i / m.h k)
    (φ := φ) (k := k) hβ0 hw0 hmono hφ
  refine hmain.trans (add_le_add le_rfl ?_)
  -- The clamp `Q(x) = K_{α+1}(min(x, η + θ))` telescopes.
  set Q : ℝ → ℝ := fun x => kernelInt α (min x (η + θ)) with hQ
  have hQmono : ∀ x y, 0 ≤ x → x ≤ y → Q x ≤ Q y := fun x y hx hxy =>
    kernelInt_le_kernelInt hα0
      (le_min hx (by linarith [(hθ 0 (by omega)), m.h_pos (show 0 < m.N by omega)]))
      (min_le_min_right _ hxy)
  have hterm : ∀ i ∈ Finset.range k, (slopeWeight α m.t k i / m.h k -
      min (slopeWeight α m.t k i / m.h k) β) * ‖φ (i + 1) - φ i‖ ≤
      C₁ * ((1 + R) ^ (1 - α) / α) * (Q (b - m.t i) - Q (b - m.t (i + 1))) := by
    intro i hi
    have hik := Finset.mem_range.mp hi
    have hti1 : m.t (i + 1) ≤ m.t k := m.t_le_t hik (by omega)
    have hbi1 : 0 ≤ b - m.t (i + 1) := by linarith [m.lt_succ k hk]
    have hbi : b - m.t (i + 1) ≤ b - m.t i := by linarith [m.lt_succ i (by omega)]
    have hQd : 0 ≤ Q (b - m.t i) - Q (b - m.t (i + 1)) := by
      linarith [hQmono _ _ hbi1 hbi]
    have hRHS : 0 ≤ C₁ * ((1 + R) ^ (1 - α) / α) * (Q (b - m.t i) - Q (b - m.t (i + 1))) :=
      mul_nonneg (mul_nonneg hC₁ hCR) hQd
    by_cases hw : slopeWeight α m.t k i / m.h k ≤ β
    · rw [min_eq_left hw, sub_self, zero_mul]; exact hRHS
    · rw [not_le] at hw
      -- A large weight forces the jump to be close to `b`.
      have hnear' : b - m.t (i + 1) < η := by
        by_contra hfar
        rw [not_lt] at hfar
        have hd := m.kernelInt_succ_sub_le hα0 hα1 hk (p := m.t (i + 1)) hti1
        have hpow : (b - m.t (i + 1)) ^ (α - 1) ≤ η ^ (α - 1) :=
          rpow_le_rpow_of_nonpos hη hfar (by linarith)
        have : slopeWeight α m.t k i / m.h k ≤ β := by
          rw [div_le_iff₀ hhk, hβ]
          calc slopeWeight α m.t k i ≤ m.h k * (b - m.t (i + 1)) ^ (α - 1) / Gamma (α + 1) := hd
            _ ≤ m.h k * η ^ (α - 1) / Gamma (α + 1) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hhk.le) hΓ.le
            _ = η ^ (α - 1) / Gamma (α + 1) * m.h k := by ring
        linarith
      have hφi := hnear i hik hnear'
      have hdom := m.mul_slopeWeight_le hα0 hα1 hR hstep hk hik
      have hQeq : Q (b - m.t i) - Q (b - m.t (i + 1)) = ab1Weight α m.t (k + 1) i := by
        have hθi := hθ i (by omega)
        have h1 : b - m.t i ≤ η + θ := by simp only [Mesh.h] at hθi; linarith
        simp only [hQ, ab1Weight]
        rw [min_eq_left h1, min_eq_left (by linarith)]
      have hmin0 : 0 ≤ min (slopeWeight α m.t k i / m.h k) β := le_min (hw0 i hik) hβ0
      calc (slopeWeight α m.t k i / m.h k - min (slopeWeight α m.t k i / m.h k) β) *
            ‖φ (i + 1) - φ i‖
          ≤ (slopeWeight α m.t k i / m.h k) * (C₁ * m.h i) :=
            mul_le_mul (by linarith) hφi (norm_nonneg _) (hw0 i hik)
        _ = C₁ * (m.h i * slopeWeight α m.t k i) / m.h k := by ring
        _ ≤ C₁ * (m.h k * ((1 + R) ^ (1 - α) / α) * ab1Weight α m.t (k + 1) i) / m.h k :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdom hC₁) hhk.le
        _ = C₁ * ((1 + R) ^ (1 - α) / α) * (Q (b - m.t i) - Q (b - m.t (i + 1))) := by
            rw [hQeq]; field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i => Q (b - m.t i)) k]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC₁ hCR)
  have h1 : Q (b - m.t 0) ≤ kernelInt α (η + θ) :=
    kernelInt_le_kernelInt hα0 (le_min (by rw [m.t_zero, sub_zero]; exact m.t_nonneg hk)
      (by linarith [(hθ 0 (by omega)), m.h_pos (show 0 < m.N by omega)])) (min_le_right _ _)
  have h2 : 0 ≤ Q (b - m.t k) :=
    kernelInt_nonneg hα0 (le_min (by linarith [m.lt_succ k hk])
      (by linarith [(hθ 0 (by omega)), m.h_pos (show 0 < m.N by omega)]))
  linarith

end Mesh

namespace Mesh

variable {T : ℝ} (m : Mesh T)

/-- `A_{k+1,i} ≤ A_{k,i}` for `i < k < N`, by the concavity of `K_{α+1}`. -/
lemma ab1Weight_succ_le (hα0 : 0 < α) (hα1 : α ≤ 1) {k i : ℕ} (hk : k < m.N) (hik : i < k) :
    ab1Weight α m.t (k + 1) i ≤ ab1Weight α m.t k i := by
  have hx : 0 ≤ m.t k - m.t (i + 1) := sub_nonneg.mpr (m.t_le_t hik (by omega))
  have := kernelInt_add_sub_antitone hα0 hα1 hx (by linarith [m.h_pos hk] :
    m.t k - m.t (i + 1) ≤ m.t k - m.t (i + 1) + m.h k) (m.h_pos (show i < m.N by omega)).le
  simp only [ab1Weight]
  have e1 : m.t k - m.t i = m.t k - m.t (i + 1) + m.h i := by simp only [Mesh.h]; ring
  have e2 : m.t (k + 1) - m.t i = m.t k - m.t (i + 1) + m.h k + m.h i := by
    simp only [Mesh.h]; ring
  have e3 : m.t (k + 1) - m.t (i + 1) = m.t k - m.t (i + 1) + m.h k := by
    simp only [Mesh.h]; ring
  rw [e1, e2, e3]
  linarith

/-- `A_{k,i} - A_{k+1,i} ≤ h_k K_α(t_k - t_{i+1})` for `i + 1 < k < N`. -/
lemma ab1Weight_sub_succ_le (hα0 : 0 < α) (hα1 : α ≤ 1) {k i : ℕ} (hk : k < m.N)
    (hik : i + 1 < k) :
    ab1Weight α m.t k i - ab1Weight α m.t (k + 1) i ≤ m.h k * kernel α (m.t k - m.t (i + 1)) := by
  have hx : 0 < m.t k - m.t (i + 1) := sub_pos.mpr (m.t_lt_t hik hk.le)
  set x := m.t k - m.t (i + 1) with hxdef
  have hhi := (m.h_pos (show i < m.N by omega)).le
  have hhk := (m.h_pos hk).le
  have htan := kernelInt_add_sub_le_mul_kernel hα0 hα1 hx hhk
  have hmon := kernelInt_le_kernelInt hα0 (by linarith : 0 ≤ x + m.h i)
    (by linarith : x + m.h i ≤ x + m.h i + m.h k)
  simp only [ab1Weight]
  have e1 : m.t k - m.t i = x + m.h i := by simp only [hxdef, Mesh.h]; ring
  have e2 : m.t (k + 1) - m.t i = x + m.h i + m.h k := by simp only [hxdef, Mesh.h]; ring
  have e3 : m.t (k + 1) - m.t (i + 1) = x + m.h k := by simp only [hxdef, Mesh.h]; ring
  rw [e1, e2, e3]
  linarith

/-- **Part 2** (the residual). Suppose `|g(t_i) - g(s)| ≤ ω` on the cells `i ≤ k`, and
`|g(t_i) - g(s)| ≤ C₂ h_i` on those with `t_i ≥ a`, which include every cell with
`t_k - t_{i+1} < η`. If every step is at most `θ`, then
`|R_{k+1} - R_k| ≤ h_k (C₂(1+R) K_{α+1}(θ) + ω K_α(η) + C₂(1+R)^{1-α} K_{α+1}(η + θ))`. -/
lemma norm_ab1Residual_succ_sub_le_mul [CompleteSpace E] {R : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hR : 0 ≤ R) (hstep : ∀ i, i + 1 < m.N → m.h i ≤ R * m.h (i + 1)) {g u : ℝ → E} {u0 : E}
    (hg : ContinuousOn g (Icc 0 T))
    (hu : ∀ t ∈ Icc 0 T, u t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • g s)
    {k : ℕ} (hk : k < m.N) {ω η θ a C₂ : ℝ} (hω : 0 ≤ ω) (hη : 0 < η)
    (hθ : ∀ i < m.N, m.h i ≤ θ) (hC₂ : 0 ≤ C₂)
    (hosc : ∀ i ≤ k, ∀ s ∈ Icc (m.t i) (m.t (i + 1)), ‖g (m.t i) - g s‖ ≤ ω)
    (hloc : ∀ i ≤ k, a ≤ m.t i → ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      ‖g (m.t i) - g s‖ ≤ C₂ * m.h i)
    (hpos : ∀ i ≤ k, m.t k - m.t (i + 1) < η → a ≤ m.t i) :
    ‖ab1Residual α m.t g u0 u (k + 1) - ab1Residual α m.t g u0 u k‖ ≤
      m.h k * (C₂ * (1 + R) * kernelInt α θ + ω * kernel α η +
        C₂ * (1 + R) ^ (1 - α) * kernelInt α (η + θ)) := by
  have hhk := m.h_pos hk
  have hR1 : 0 < 1 + R := by linarith
  have hθ0 : 0 ≤ θ := (m.h_pos (show 0 < m.N by omega)).le.trans (hθ 0 (by omega))
  set Ψ : ℕ → ℝ := fun i => if a ≤ m.t i then min ω (C₂ * m.h i) else ω with hΨdef
  have hΨω : ∀ i, Ψ i ≤ ω := fun i => by
    simp only [hΨdef]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hΨloc : ∀ i, a ≤ m.t i → Ψ i ≤ C₂ * m.h i := fun i hi => by
    simp only [hΨdef]; split_ifs
    exact min_le_right _ _
  have hΨ0 : ∀ i < m.N, 0 ≤ Ψ i := fun i hi => by
    simp only [hΨdef]; split_ifs
    · exact le_min hω (mul_nonneg hC₂ (m.h_pos hi).le)
    · exact hω
  have hΨ : ∀ i ≤ k, ∀ s ∈ Icc (m.t i) (m.t (i + 1)), ‖g (m.t i) - g s‖ ≤ Ψ i := by
    intro i hi s hs
    simp only [hΨdef]; split_ifs with ha
    · exact le_min (hosc i hi s hs) (hloc i hi ha s hs)
    · exact hosc i hi s hs
  have hmain := norm_ab1Residual_succ_sub_le hα0 hα1 m hg hu hk hΨ
  refine hmain.trans ?_
  -- The newest cell.
  have hak : a ≤ m.t k := hpos k le_rfl (by linarith [m.lt_succ k hk])
  have hfirst : kernelInt α (m.h k) * Ψ k ≤ m.h k * (C₂ * kernelInt α θ) := by
    calc kernelInt α (m.h k) * Ψ k ≤ kernelInt α θ * (C₂ * m.h k) :=
          mul_le_mul (kernelInt_le_kernelInt hα0 hhk.le (hθ k hk)) (hΨloc k hak) (hΨ0 k hk)
            (kernelInt_nonneg hα0 hθ0)
      _ = m.h k * (C₂ * kernelInt α θ) := by ring
  -- The older cells.
  have hsum : ∑ i ∈ Finset.range k, (ab1Weight α m.t k i - ab1Weight α m.t (k + 1) i) * Ψ i ≤
      m.h k * (C₂ * R * kernelInt α θ + ω * kernel α η +
        C₂ * (1 + R) ^ (1 - α) * kernelInt α (η + θ)) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      simp only [Finset.range_zero, Finset.sum_empty]
      have : 0 ≤ C₂ * R * kernelInt α θ + ω * kernel α η +
          C₂ * (1 + R) ^ (1 - α) * kernelInt α (η + θ) :=
        add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC₂ hR) (kernelInt_nonneg hα0 hθ0))
          (mul_nonneg hω (kernel_nonneg hα0 hη.le)))
          (mul_nonneg (mul_nonneg hC₂ (rpow_nonneg hR1.le _)) (kernelInt_nonneg hα0 (by linarith)))
      exact mul_nonneg hhk.le this
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ]
    -- The cell `j = k - 1`.
    have haj : a ≤ m.t j := hpos j (by omega) (by rw [sub_self]; exact hη)
    have hlast : (ab1Weight α m.t (j + 1) j - ab1Weight α m.t (j + 1 + 1) j) * Ψ j ≤
        m.h (j + 1) * (C₂ * R * kernelInt α θ) := by
      have hA1 : ab1Weight α m.t (j + 1) j = kernelInt α (m.h j) := by
        simp only [ab1Weight, sub_self, kernelInt_zero hα0, sub_zero]; rfl
      have hA2 := m.ab1Weight_nonneg hα0 (show j < j + 1 + 1 by omega)
        (show j + 1 + 1 ≤ m.N by omega)
      have hA3 := m.ab1Weight_succ_le hα0 hα1 hk (show j < j + 1 by omega)
      have hhj := m.h_pos (show j < m.N by omega)
      have hsj := hstep j (by omega)
      calc (ab1Weight α m.t (j + 1) j - ab1Weight α m.t (j + 1 + 1) j) * Ψ j
          ≤ kernelInt α (m.h j) * (C₂ * m.h j) :=
            mul_le_mul (by linarith) (hΨloc j haj) (hΨ0 j (by omega)) (kernelInt_nonneg hα0 hhj.le)
        _ ≤ kernelInt α θ * (C₂ * (R * m.h (j + 1))) :=
            mul_le_mul (kernelInt_le_kernelInt hα0 hhj.le (hθ j (by omega)))
              (mul_le_mul_of_nonneg_left hsj hC₂) (mul_nonneg hC₂ hhj.le)
              (kernelInt_nonneg hα0 hθ0)
        _ = m.h (j + 1) * (C₂ * R * kernelInt α θ) := by ring
    -- The cells `i < j`, far from or near `t_k`.
    set c := m.h (j + 1) with hc
    set F : ℝ → ℝ := fun x => kernelInt α (max x η) - kernelInt α (max x η + c) with hF
    set Q : ℝ → ℝ := fun x => kernelInt α (min x (η + θ)) with hQ
    have hFmono : ∀ x y, x ≤ y → F x ≤ F y := by
      intro x y hxy
      have hX : 0 ≤ max x η := le_max_of_le_right hη.le
      have := kernelInt_add_sub_antitone hα0 hα1 hX (max_le_max hxy le_rfl) hhk.le
      simp only [hF]; linarith
    have hQmono : ∀ x y, 0 ≤ x → x ≤ y → Q x ≤ Q y := fun x y hx hxy =>
      kernelInt_le_kernelInt hα0 (le_min hx (by linarith)) (min_le_min_right _ hxy)
    have hterm : ∀ i ∈ Finset.range j,
        (ab1Weight α m.t (j + 1) i - ab1Weight α m.t (j + 1 + 1) i) * Ψ i ≤
          ω * (F (m.t (j + 1) - m.t i) - F (m.t (j + 1) - m.t (i + 1))) +
            c * (C₂ * (1 + R) ^ (1 - α)) *
              (Q (m.t (j + 1) - m.t i) - Q (m.t (j + 1) - m.t (i + 1))) := by
      intro i hi
      have hij := Finset.mem_range.mp hi
      have hx : 0 < m.t (j + 1) - m.t (i + 1) := sub_pos.mpr (m.t_lt_t (by omega) (by omega))
      have hxi : m.t (j + 1) - m.t (i + 1) ≤ m.t (j + 1) - m.t i := by
        linarith [m.lt_succ i (by omega)]
      have hdiff0 : 0 ≤ ab1Weight α m.t (j + 1) i - ab1Weight α m.t (j + 1 + 1) i :=
        sub_nonneg.mpr (m.ab1Weight_succ_le hα0 hα1 hk (by omega))
      have hFd : 0 ≤ F (m.t (j + 1) - m.t i) - F (m.t (j + 1) - m.t (i + 1)) := by
        linarith [hFmono _ _ hxi]
      have hQd : 0 ≤ Q (m.t (j + 1) - m.t i) - Q (m.t (j + 1) - m.t (i + 1)) := by
        linarith [hQmono _ _ hx.le hxi]
      have hcC : 0 ≤ c * (C₂ * (1 + R) ^ (1 - α)) :=
        mul_nonneg hhk.le (mul_nonneg hC₂ (rpow_nonneg hR1.le _))
      by_cases hfar : η ≤ m.t (j + 1) - m.t (i + 1)
      · -- Far cells: the oscillation bound and telescoping through `F`.
        have hFeq : F (m.t (j + 1) - m.t i) - F (m.t (j + 1) - m.t (i + 1)) =
            ab1Weight α m.t (j + 1) i - ab1Weight α m.t (j + 1 + 1) i := by
          simp only [hF, ab1Weight]
          rw [max_eq_left (by linarith), max_eq_left hfar]
          have e1 : m.t (j + 1) - m.t i + c = m.t (j + 1 + 1) - m.t i := by
            simp only [hc, Mesh.h]; ring
          have e2 : m.t (j + 1) - m.t (i + 1) + c = m.t (j + 1 + 1) - m.t (i + 1) := by
            simp only [hc, Mesh.h]; ring
          rw [e1, e2]; ring
        calc (ab1Weight α m.t (j + 1) i - ab1Weight α m.t (j + 1 + 1) i) * Ψ i
            ≤ (ab1Weight α m.t (j + 1) i - ab1Weight α m.t (j + 1 + 1) i) * ω :=
              mul_le_mul_of_nonneg_left (hΨω i) hdiff0
          _ = ω * (F (m.t (j + 1) - m.t i) - F (m.t (j + 1) - m.t (i + 1))) := by rw [hFeq]; ring
          _ ≤ _ := by linarith [mul_nonneg hcC hQd]
      · -- Near cells: the local Lipschitz bound and telescoping through `Q`.
        rw [not_le] at hfar
        have hai : a ≤ m.t i := hpos i (by omega) hfar
        have hsub := m.ab1Weight_sub_succ_le hα0 hα1 hk (show i + 1 < j + 1 by omega)
        have hle := m.sub_le_one_add_mul_sub hR hstep (n := j + 1) (i := i) (by omega) (by omega)
        have hpow := rpow_sub_one_le_mul_rpow_of_le_mul hα1 hx hR1 hle hxi
        have hK : kernel α (m.t (j + 1) - m.t (i + 1)) ≤
            (1 + R) ^ (1 - α) * kernel α (m.t (j + 1) - m.t i) := by
          simp only [kernel]
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right hpow (Gamma_pos_of_pos hα0).le
        have hA := m.mul_kernel_le_ab1Weight hα0 hα1 (n := j + 1) (i := i) (by omega) (by omega)
        have hQeq : Q (m.t (j + 1) - m.t i) - Q (m.t (j + 1) - m.t (i + 1)) =
            ab1Weight α m.t (j + 1) i := by
          have hθi := hθ i (by omega)
          have h1 : m.t (j + 1) - m.t i ≤ η + θ := by simp only [Mesh.h] at hθi; linarith
          simp only [hQ, ab1Weight]
          rw [min_eq_left h1, min_eq_left (by linarith)]
        have hhi := (m.h_pos (show i < m.N by omega)).le
        calc (ab1Weight α m.t (j + 1) i - ab1Weight α m.t (j + 1 + 1) i) * Ψ i
            ≤ (c * kernel α (m.t (j + 1) - m.t (i + 1))) * (C₂ * m.h i) :=
              mul_le_mul hsub (hΨloc i hai) (hΨ0 i (by omega))
                (mul_nonneg hhk.le (kernel_nonneg hα0 hx.le))
          _ = c * C₂ * (m.h i * kernel α (m.t (j + 1) - m.t (i + 1))) := by ring
          _ ≤ c * C₂ * (m.h i * ((1 + R) ^ (1 - α) * kernel α (m.t (j + 1) - m.t i))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK hhi)
                (mul_nonneg hhk.le hC₂)
          _ = c * (C₂ * (1 + R) ^ (1 - α)) * (m.h i * kernel α (m.t (j + 1) - m.t i)) := by ring
          _ ≤ c * (C₂ * (1 + R) ^ (1 - α)) * ab1Weight α m.t (j + 1) i :=
              mul_le_mul_of_nonneg_left hA hcC
          _ = c * (C₂ * (1 + R) ^ (1 - α)) *
                (Q (m.t (j + 1) - m.t i) - Q (m.t (j + 1) - m.t (i + 1))) := by rw [hQeq]
          _ ≤ _ := by linarith [mul_nonneg hω hFd]
    have hsumj := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_range_sub' (fun i => F (m.t (j + 1) - m.t i)) j,
      Finset.sum_range_sub' (fun i => Q (m.t (j + 1) - m.t i)) j] at hsumj
    simp only [m.t_zero, sub_zero] at hsumj
    -- Bounds for the telescoped quantities.
    have hhj : m.t (j + 1) - m.t j = m.h j := rfl
    have hF1 : F (m.t (j + 1)) ≤ 0 := by
      have := kernelInt_le_kernelInt hα0 (le_max_of_le_right hη.le)
        (by linarith : max (m.t (j + 1)) η ≤ max (m.t (j + 1)) η + c)
      simp only [hF]; linarith
    have hF2 : -F (m.t (j + 1) - m.t j) ≤ c * kernel α η := by
      have hX : η ≤ max (m.t (j + 1) - m.t j) η := le_max_right _ _
      have htan := kernelInt_add_sub_le_mul_kernel hα0 hα1 (hη.trans_le hX) hhk.le
      have hKη := kernel_le_kernel hα0 hα1 hη hX
      simp only [hF]
      calc -(kernelInt α (max (m.t (j + 1) - m.t j) η) -
            kernelInt α (max (m.t (j + 1) - m.t j) η + c))
          = kernelInt α (max (m.t (j + 1) - m.t j) η + c) -
              kernelInt α (max (m.t (j + 1) - m.t j) η) := by ring
        _ ≤ c * kernel α (max (m.t (j + 1) - m.t j) η) := htan
        _ ≤ c * kernel α η := mul_le_mul_of_nonneg_left hKη hhk.le
    have hQ1 : Q (m.t (j + 1)) ≤ kernelInt α (η + θ) :=
      kernelInt_le_kernelInt hα0 (le_min (m.t_nonneg hk.le) (by linarith)) (min_le_right _ _)
    have hQ2 : 0 ≤ Q (m.t (j + 1) - m.t j) :=
      kernelInt_nonneg hα0 (le_min (by linarith [m.lt_succ j (by omega)]) (by linarith))
    have hcC : 0 ≤ c * (C₂ * (1 + R) ^ (1 - α)) :=
      mul_nonneg hhk.le (mul_nonneg hC₂ (rpow_nonneg hR1.le _))
    calc ∑ i ∈ Finset.range j, (ab1Weight α m.t (j + 1) i - ab1Weight α m.t (j + 1 + 1) i) * Ψ i +
          (ab1Weight α m.t (j + 1) j - ab1Weight α m.t (j + 1 + 1) j) * Ψ j
        ≤ (ω * (F (m.t (j + 1)) - F (m.t (j + 1) - m.t j)) +
            c * (C₂ * (1 + R) ^ (1 - α)) * (Q (m.t (j + 1)) - Q (m.t (j + 1) - m.t j))) +
          m.h (j + 1) * (C₂ * R * kernelInt α θ) := add_le_add hsumj hlast
      _ ≤ (ω * (c * kernel α η) + c * (C₂ * (1 + R) ^ (1 - α)) * kernelInt α (η + θ)) +
          m.h (j + 1) * (C₂ * R * kernelInt α θ) := by
          gcongr
          · linarith
          · linarith
      _ = m.h (j + 1) * (C₂ * R * kernelInt α θ + ω * kernel α η +
            C₂ * (1 + R) ^ (1 - α) * kernelInt α (η + θ)) := by rw [hc]; ring
  calc kernelInt α (m.h k) * Ψ k + ∑ i ∈ Finset.range k,
        (ab1Weight α m.t k i - ab1Weight α m.t (k + 1) i) * Ψ i
      ≤ m.h k * (C₂ * kernelInt α θ) + m.h k * (C₂ * R * kernelInt α θ + ω * kernel α η +
          C₂ * (1 + R) ^ (1 - α) * kernelInt α (η + θ)) := add_le_add hfirst hsum
    _ = _ := by ring

end Mesh

/-! ### Convergence away from zero: assembling the estimate -/

/-- Mean value bound: if `u` is continuous on `[x, y]`, differentiable on `[x, y)` and
`|u' - v| ≤ ε` there, then `|(u(y) - u(x)) - (y - x) v| ≤ ε (y - x)`. -/
lemma norm_sub_sub_smul_le_of_deriv {u : ℝ → E} {v : E} {x y ε : ℝ} (hxy : x ≤ y)
    (hc : ContinuousOn u (Icc x y)) (hd : ∀ σ ∈ Ico x y, HasDerivAt u (deriv u σ) σ)
    (hb : ∀ σ ∈ Ico x y, ‖deriv u σ - v‖ ≤ ε) :
    ‖(u y - u x) - (y - x) • v‖ ≤ ε * (y - x) := by
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := fun σ => u σ - σ • v) (f' := fun σ => deriv u σ - v) (C := ε)
    (hc.sub (continuousOn_id.smul continuousOn_const))
    (fun σ hσ => by
      have h1 := (hd σ hσ).sub ((hasDerivAt_id σ).smul_const v)
      simp only [one_smul] at h1
      exact h1.hasDerivWithinAt)
    hb y ⟨hxy, le_rfl⟩
  have heq : (u y - y • v) - (u x - x • v) = (u y - u x) - (y - x) • v := by
    rw [sub_smul]; abel
  simpa only [heq] using key

/-- The nodal error of AB1 splits into the propagated forcing errors and the residual:
`U_n - u(t_n) = ∑_{i<n} A_{n,i} (f(U_i, t_i) - f(u(t_i), t_i)) + R_n`. -/
lemma ab1Seq_sub_eq_sum_add_residual (α : ℝ) (t : ℕ → ℝ) (f : E → ℝ → E) (u0 : E)
    (u : ℝ → E) (n : ℕ) :
    ab1Seq α t f u0 n - u (t n) = ∑ i ∈ Finset.range n, ab1Weight α t n i •
        (f (ab1Seq α t f u0 i) (t i) - f (u (t i)) (t i)) +
      ab1Residual α t (fun s => f (u s) s) u0 u n := by
  have h := ab1Seq_sub_eq_sum α t f u0 n
  simp only [ab1Residual, smul_sub, Finset.sum_sub_distrib]
  rw [← h]; abel

/-- **Slope error identity.** With `φ_i = f(U_i, t_i) - f(u(t_i), t_i)` and the residual
`R_n`, `(U_{k+1} - U_k) - (u(t_{k+1}) - u(t_k)) = ∑_{i<k} d_{k,i} (φ_{i+1} - φ_i)
+ (R_{k+1} - R_k)`. -/
lemma ab1_slope_error_eq (hα : 0 < α) (m : Mesh T) (f : E → ℝ → E) (u0 : E) (u : ℝ → E)
    (hu0 : u 0 = u0) (k : ℕ) :
    (ab1Seq α m.t f u0 (k + 1) - ab1Seq α m.t f u0 k) - (u (m.t (k + 1)) - u (m.t k)) =
      ∑ i ∈ Finset.range k, slopeWeight α m.t k i •
          ((f (ab1Seq α m.t f u0 (i + 1)) (m.t (i + 1)) - f (u (m.t (i + 1))) (m.t (i + 1))) -
            (f (ab1Seq α m.t f u0 i) (m.t i) - f (u (m.t i)) (m.t i))) +
        (ab1Residual α m.t (fun s => f (u s) s) u0 u (k + 1) -
          ab1Residual α m.t (fun s => f (u s) s) u0 u k) := by
  have h1 := ab1Seq_sub_eq_sum_add_residual α m.t f u0 u (k + 1)
  have h2 := ab1Seq_sub_eq_sum_add_residual α m.t f u0 u k
  have h3 := ab1_weight_sum_succ_sub hα m.t_zero
    (fun i => f (ab1Seq α m.t f u0 i) (m.t i) - f (u (m.t i)) (m.t i)) k
  have h0 : f (ab1Seq α m.t f u0 0) (m.t 0) - f (u (m.t 0)) (m.t 0) = 0 := by
    rw [m.t_zero, hu0, show ab1Seq α m.t f u0 0 = u0 by rw [ab1Seq], sub_self]
  simp only [h0, smul_zero, zero_add] at h3
  calc (ab1Seq α m.t f u0 (k + 1) - ab1Seq α m.t f u0 k) - (u (m.t (k + 1)) - u (m.t k))
      = (ab1Seq α m.t f u0 (k + 1) - u (m.t (k + 1))) - (ab1Seq α m.t f u0 k - u (m.t k)) := by
        abel
    _ = _ := by rw [h1, h2, ← h3]; abel

/-- **Slopes away from zero**, quantitative form on one mesh. Let every step be at most
`θ ≤ η ≤ δ/8`, let the nodal errors be at most `εₙ`, let `g` oscillate by at most `ω` on
each cell, and let `u'` oscillate by at most `ε_u` over distances `θ` in `(δ/2, T)`. Then on
every cell and every `s ∈ [t_k, t_{k+1})` with `s ≥ δ`, `|V_k - u'(s)|` is bounded by an explicit
quantity that is small when `η` is small and then `θ`, `εₙ`, `ω`, `ε_u` are small. -/
theorem ab1_slope_close_mesh [CompleteSpace E] {R L Cu M : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hCu : 0 ≤ Cu)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E}
    (hlip : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ L * (‖x - y‖ + |s - r|))
    (hu : IsVolterraSolution α T f u0 u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q)
    (hder : ∀ s ∈ Ioo 0 T, HasDerivAt u (deriv u s) s ∧ ‖deriv u s‖ ≤ Cu * s ^ (α - 1))
    (m : Mesh T) (hstep : ∀ i, i + 1 < m.N → m.h i ≤ R * m.h (i + 1))
    (hU : ∀ n ≤ m.N, ab1Seq α m.t f u0 n ∈ Q) (hM : SlopeBound α m (ab1Seq α m.t f u0) M)
    {δ η θ εn ω εu : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hηδ : η ≤ δ / 8) (hθη : θ ≤ η)
    (hθ : ∀ i < m.N, m.h i ≤ θ) (hω : 0 ≤ ω)
    (hnod : ∀ n ≤ m.N, ‖ab1Seq α m.t f u0 n - u (m.t n)‖ ≤ εn)
    (hosc : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      ‖f (u (m.t i)) (m.t i) - f (u s) s‖ ≤ ω)
    (hdu : ∀ σ ∈ Ioo (δ / 2) T, ∀ s ∈ Ioo (δ / 2) T, |σ - s| ≤ θ →
      ‖deriv u σ - deriv u s‖ ≤ εu) :
    ∀ k < m.N, ∀ s ∈ Ico (m.t k) (m.t (k + 1)), δ ≤ s →
      ‖m.slope (ab1Seq α m.t f u0) k - deriv u s‖ ≤
        2 * (η ^ (α - 1) / Gamma (α + 1)) * (L * εn) +
          (L * (M * (δ / 2) ^ (α - 1) + 1) + L * (Cu * (δ / 2) ^ (α - 1) + 1)) *
            ((1 + R) ^ (1 - α) / α) * kernelInt α (η + θ) +
          (L * (Cu * (δ / 2) ^ (α - 1) + 1) * (1 + R) * kernelInt α θ + ω * kernel α η +
            L * (Cu * (δ / 2) ^ (α - 1) + 1) * (1 + R) ^ (1 - α) * kernelInt α (η + θ)) +
          εu := by
  intro k hk s hs hδs
  obtain ⟨huc, hgc, hvol⟩ := hu
  set U := ab1Seq α m.t f u0 with hUdef
  set g : ℝ → E := fun s => f (u s) s with hgdef
  set a := (δ / 2) ^ (α - 1) with ha
  set C₂ := L * (Cu * a + 1) with hC₂
  set C₁ := L * (M * a + 1) + C₂ with hC₁
  have hT : 0 ≤ T := m.T_nonneg
  have hδ2 : 0 < δ / 2 := by positivity
  have hhk := m.h_pos hk
  have hθk := hθ k hk
  have hb : m.t (k + 1) ≤ T := m.t_le_T hk
  have hsT : s < T := hs.2.trans_le hb
  have htk : δ - θ < m.t k := by simp only [Mesh.h] at hθk; linarith [hs.2]
  have hu0 : u 0 = u0 := by
    have := hvol 0 ⟨le_rfl, hT⟩
    simpa using this
  have hM0 : 0 ≤ M :=
    (mul_nonneg (rpow_nonneg (m.t_nonneg hk) _) (norm_nonneg _)).trans (hM k hk)
  have ha0 : 0 ≤ a := rpow_nonneg hδ2.le _
  have hC₂0 : 0 ≤ C₂ := mul_nonneg hL (by positivity)
  have hC₁0 : 0 ≤ C₁ := add_nonneg (mul_nonneg hL (by positivity)) hC₂0
  -- Local Lipschitz bound for `u` on cells away from zero.
  have hu_loc : ∀ i < m.N, δ / 2 ≤ m.t i → ∀ y ∈ Icc (m.t i) (m.t (i + 1)),
      ‖u y - u (m.t i)‖ ≤ Cu * a * (y - m.t i) := by
    intro i hi hai y hy
    have hyT : y ≤ T := hy.2.trans (m.t_le_T hi)
    have hsub : Icc (m.t i) y ⊆ Icc 0 T := Icc_subset_Icc (m.t_nonneg hi.le) hyT
    have := norm_sub_sub_smul_le_of_deriv (v := (0 : E)) (ε := Cu * a) hy.1 (huc.mono hsub)
      (fun σ hσ => (hder σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).1)
      (fun σ hσ => by
        have hσ0 : 0 < σ := by linarith [hσ.1]
        rw [sub_zero]
        refine (hder σ ⟨hσ0, by linarith [hσ.2]⟩).2.trans ?_
        exact mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_nonpos hδ2 (hai.trans hσ.1) (by linarith)) hCu)
    simpa using this
  -- Local Lipschitz bound for `g`.
  have hg_loc : ∀ i < m.N, δ / 2 ≤ m.t i → ∀ y ∈ Icc (m.t i) (m.t (i + 1)),
      ‖g (m.t i) - g y‖ ≤ C₂ * m.h i := by
    intro i hi hai y hy
    have hti : m.t i ∈ Icc 0 T := ⟨m.t_nonneg hi.le, m.t_le_T hi.le⟩
    have hyT : y ∈ Icc 0 T := ⟨(m.t_nonneg hi.le).trans hy.1, hy.2.trans (m.t_le_T hi)⟩
    have h1 := hlip _ (huQ _ hti) _ (huQ _ hyT) _ hti _ hyT
    have h2 := hu_loc i hi hai y hy
    have hyi : y - m.t i ≤ m.h i := by simp only [Mesh.h]; linarith [hy.2]
    have hyi0 : 0 ≤ y - m.t i := by linarith [hy.1]
    rw [norm_sub_rev (u (m.t i)), abs_sub_comm, abs_of_nonneg hyi0] at h1
    calc ‖g (m.t i) - g y‖ ≤ L * (‖u y - u (m.t i)‖ + (y - m.t i)) := h1
      _ ≤ L * (Cu * a * (y - m.t i) + (y - m.t i)) := by gcongr
      _ = C₂ * (y - m.t i) := by rw [hC₂]; ring
      _ ≤ C₂ * m.h i := mul_le_mul_of_nonneg_left hyi hC₂0
  -- Bounds for `φ_i = f(U_i, t_i) - g(t_i)`.
  set φ : ℕ → E := fun i => f (U i) (m.t i) - f (u (m.t i)) (m.t i) with hφdef
  have hφ : ∀ i ≤ k, ‖φ i‖ ≤ L * εn := by
    intro i hi
    have hti : m.t i ∈ Icc 0 T := ⟨m.t_nonneg (by omega), m.t_le_T (by omega)⟩
    have := hlip _ (hU i (by omega)) _ (huQ _ hti) _ hti _ hti
    rw [sub_self, abs_zero, add_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hnod i (by omega)) hL)
  have hnear : ∀ i < k, m.t (k + 1) - m.t (i + 1) < η → ‖φ (i + 1) - φ i‖ ≤ C₁ * m.h i := by
    intro i hik hnr
    have hθi := hθ i (by omega)
    have hai : δ / 2 ≤ m.t i := by simp only [Mesh.h] at hθi; linarith [hs.2]
    have hti1 : 0 < m.t (i + 1) := hδ2.trans_le (hai.trans (m.lt_succ i (by omega)).le)
    have hG := m.norm_forcing_sub_le hlip hU (show i < m.N by omega)
    have hVi : ‖m.slope U i‖ ≤ M * a := by
      have h1 := hM i (by omega)
      have hpow : m.t (i + 1) ^ (α - 1) ≤ a :=
        rpow_le_rpow_of_nonpos hδ2 (hai.trans (m.lt_succ i (by omega)).le) (by linarith)
      have htt : m.t (i + 1) ^ (α - 1) * m.t (i + 1) ^ (1 - α) = 1 := by
        rw [← rpow_add hti1, show α - 1 + (1 - α) = (0 : ℝ) by ring, rpow_zero]
      calc ‖m.slope U i‖ = m.t (i + 1) ^ (α - 1) * (m.t (i + 1) ^ (1 - α) * ‖m.slope U i‖) := by
            rw [← mul_assoc, htt, one_mul]
        _ ≤ a * M := mul_le_mul hpow h1 (mul_nonneg (rpow_nonneg hti1.le _) (norm_nonneg _)) ha0
        _ = M * a := mul_comm _ _
    have hgi := hg_loc i (by omega) hai (m.t (i + 1)) ⟨(m.lt_succ i (by omega)).le, le_rfl⟩
    have hhi := (m.h_pos (show i < m.N by omega)).le
    calc ‖φ (i + 1) - φ i‖ = ‖(f (U (i + 1)) (m.t (i + 1)) - f (U i) (m.t i)) +
          (g (m.t i) - g (m.t (i + 1)))‖ := by
          congr 1; simp only [hφdef, hgdef]; abel
      _ ≤ ‖f (U (i + 1)) (m.t (i + 1)) - f (U i) (m.t i)‖ + ‖g (m.t i) - g (m.t (i + 1))‖ :=
          norm_add_le _ _
      _ ≤ L * m.h i * (‖m.slope U i‖ + 1) + C₂ * m.h i := add_le_add hG hgi
      _ ≤ L * m.h i * (M * a + 1) + C₂ * m.h i := by
          gcongr
      _ = C₁ * m.h i := by rw [hC₁]; ring
  have hpos : ∀ i ≤ k, m.t k - m.t (i + 1) < η → δ / 2 ≤ m.t i := by
    intro i hi hnr
    have hθi := hθ i (by omega)
    simp only [Mesh.h] at hθi
    linarith
  -- Part 1 and Part 2.
  have hP1 := m.norm_sum_slopeWeight_smul_le hα0 hα1.le hR hstep hk hη hθ hC₁0 hφ hnear
  have hP2 := m.norm_ab1Residual_succ_sub_le_mul hα0 hα1.le hR hstep hgc hvol hk hω hη hθ hC₂0
    (fun i hi => hosc i (by omega)) (fun i hi hai => hg_loc i (by omega) hai) hpos
  -- The exact slope is close to `u'(s)`.
  have hW : ‖(u (m.t (k + 1)) - u (m.t k)) - m.h k • deriv u s‖ ≤ εu * m.h k := by
    have hsub : Icc (m.t k) (m.t (k + 1)) ⊆ Icc 0 T :=
      Icc_subset_Icc (m.t_nonneg hk.le) hb
    have := norm_sub_sub_smul_le_of_deriv (v := deriv u s) (ε := εu) (m.lt_succ k hk).le
      (huc.mono hsub)
      (fun σ hσ => (hder σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).1)
      (fun σ hσ => hdu σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ s ⟨by linarith, hsT⟩
        (by
          rw [abs_le]; simp only [Mesh.h] at hθk
          constructor <;> linarith [hσ.1, hσ.2, hs.1, hs.2]))
    simpa only [Mesh.h] using this
  -- Assemble.
  have hdecomp := ab1_slope_error_eq hα0 m f u0 u hu0 k
  have hslope : m.slope U k - deriv u s =
      ∑ i ∈ Finset.range k, (slopeWeight α m.t k i / m.h k) • (φ (i + 1) - φ i) +
        (m.h k)⁻¹ • (ab1Residual α m.t g u0 u (k + 1) - ab1Residual α m.t g u0 u k) +
        (m.h k)⁻¹ • ((u (m.t (k + 1)) - u (m.t k)) - m.h k • deriv u s) := by
    have h1 : m.slope U k = (m.h k)⁻¹ • (U (k + 1) - U k) := rfl
    have h2 : (m.h k)⁻¹ • (U (k + 1) - U k) = (m.h k)⁻¹ •
        (((U (k + 1) - U k) - (u (m.t (k + 1)) - u (m.t k))) + (u (m.t (k + 1)) - u (m.t k))) := by
      congr 1; abel
    rw [h1, h2, hdecomp, smul_add, smul_add, Finset.smul_sum]
    have h3 : ∀ i ∈ Finset.range k, (m.h k)⁻¹ • (slopeWeight α m.t k i • (φ (i + 1) - φ i)) =
        (slopeWeight α m.t k i / m.h k) • (φ (i + 1) - φ i) := by
      intro i _; rw [smul_smul, div_eq_inv_mul]
    rw [Finset.sum_congr rfl h3, smul_sub (m.h k)⁻¹ _ (m.h k • deriv u s), smul_smul,
      inv_mul_cancel₀ hhk.ne', one_smul]
    abel
  rw [hslope]
  have hinv : 0 ≤ (m.h k)⁻¹ := inv_nonneg.mpr hhk.le
  have hR2 : ‖(m.h k)⁻¹ • (ab1Residual α m.t g u0 u (k + 1) - ab1Residual α m.t g u0 u k)‖ ≤
      C₂ * (1 + R) * kernelInt α θ + ω * kernel α η +
        C₂ * (1 + R) ^ (1 - α) * kernelInt α (η + θ) := by
    rw [norm_smul, Real.norm_of_nonneg hinv]
    calc (m.h k)⁻¹ * ‖ab1Residual α m.t g u0 u (k + 1) - ab1Residual α m.t g u0 u k‖
        ≤ (m.h k)⁻¹ * (m.h k * (C₂ * (1 + R) * kernelInt α θ + ω * kernel α η +
          C₂ * (1 + R) ^ (1 - α) * kernelInt α (η + θ))) := mul_le_mul_of_nonneg_left hP2 hinv
      _ = _ := by field_simp
  have hW2 : ‖(m.h k)⁻¹ • ((u (m.t (k + 1)) - u (m.t k)) - m.h k • deriv u s)‖ ≤ εu := by
    rw [norm_smul, Real.norm_of_nonneg hinv]
    calc (m.h k)⁻¹ * ‖(u (m.t (k + 1)) - u (m.t k)) - m.h k • deriv u s‖
        ≤ (m.h k)⁻¹ * (εu * m.h k) := mul_le_mul_of_nonneg_left hW hinv
      _ = εu := by field_simp
  calc ‖∑ i ∈ Finset.range k, (slopeWeight α m.t k i / m.h k) • (φ (i + 1) - φ i) +
        (m.h k)⁻¹ • (ab1Residual α m.t g u0 u (k + 1) - ab1Residual α m.t g u0 u k) +
        (m.h k)⁻¹ • ((u (m.t (k + 1)) - u (m.t k)) - m.h k • deriv u s)‖
      ≤ ‖∑ i ∈ Finset.range k, (slopeWeight α m.t k i / m.h k) • (φ (i + 1) - φ i)‖ +
        ‖(m.h k)⁻¹ • (ab1Residual α m.t g u0 u (k + 1) - ab1Residual α m.t g u0 u k)‖ +
        ‖(m.h k)⁻¹ • ((u (m.t (k + 1)) - u (m.t k)) - m.h k • deriv u s)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hP1 hR2) hW2

/-! ### Convergence on a refining family -/

/-- `K_{α+1}(x) ≤ ε` for small `x ≥ 0`. -/
lemma exists_pos_kernelInt_le (hα0 : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∃ x > 0, ∀ y, 0 ≤ y → y ≤ x → kernelInt α y ≤ ε := by
  have hΓ := Gamma_add_one_pos hα0
  refine ⟨(ε * Gamma (α + 1)) ^ (1 / α), rpow_pos_of_pos (by positivity) _, fun y hy hyx => ?_⟩
  refine (kernelInt_le_kernelInt hα0 hy hyx).trans (le_of_eq ?_)
  rw [kernelInt, ← rpow_mul (by positivity), show 1 / α * α = 1 by field_simp, rpow_one]
  field_simp

omit [NormedSpace ℝ E] in
/-- If `g` is continuous on `[0, T]`, its oscillation on the cells of every mesh with steps
at most `θ` is small when `θ` is small. -/
lemma exists_pos_cell_osc_le {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) {ω : ℝ} (hω : 0 < ω) :
    ∃ θ > 0, ∀ m : Mesh T, (∀ i < m.N, m.h i ≤ θ) →
      ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)), ‖g (m.t i) - g s‖ ≤ ω := by
  obtain ⟨δ, hδ, hδg⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hg) ω hω
  refine ⟨δ / 2, by positivity, fun m hθ i hi s hs => ?_⟩
  have hsT : s ∈ Icc 0 T := ⟨(m.t_nonneg hi.le).trans hs.1, hs.2.trans (m.t_le_T hi)⟩
  have hti : m.t i ∈ Icc 0 T := ⟨m.t_nonneg hi.le, m.t_le_T hi.le⟩
  have hd : dist (m.t i) s < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hs.1])]
    have := hθ i hi; simp only [Mesh.h] at this; linarith [hs.2]
  rw [← dist_eq_norm]
  exact (hδg _ hti _ hsT hd).le

/-- **Uniform nodal convergence** of AB1 (Lemma 3.1, Theorem 5.3 and Lemma 5.2): the nodal
errors are at most `ε` on every mesh with sufficiently small steps whose AB1 values lie in `Q`.
`ab1_error_le` is applied to `f` with its time variable clamped to `[0, T]`, which changes
neither the solution nor the AB1 values. -/
lemma exists_pos_ab1_nodal_error_le [CompleteSpace E] (hα0 : 0 < α) {f : E → ℝ → E}
    {u0 : E} {u : ℝ → E} {Q : Set E} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ L * (‖x - y‖ + |s - r|))
    (hu : IsVolterraSolution α T f u0 u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ > 0, ∀ m : Mesh T, (∀ i < m.N, m.h i ≤ θ) → (∀ n ≤ m.N, ab1Seq α m.t f u0 n ∈ Q) →
      ∀ n ≤ m.N, ‖ab1Seq α m.t f u0 n - u (m.t n)‖ ≤ ε := by
  by_cases hT : 0 ≤ T
  swap
  · exact ⟨1, one_pos, fun m => absurd m.T_nonneg hT⟩
  obtain ⟨huc, hgc, hvol⟩ := hu
  set Cst := 4 * exp ((4 * (L + 1)) ^ (1 / α) * T) * kernelInt α T with hCst
  have hCst0 : 0 ≤ Cst := mul_nonneg (by positivity) (kernelInt_nonneg hα0 hT)
  set M := ε / (Cst + 1) with hM
  have hMpos : 0 < M := div_pos hε (by linarith)
  obtain ⟨θ, hθ, hosc⟩ := exists_pos_cell_osc_le hgc hMpos
  refine ⟨θ, hθ, fun m hθm hU n hn => ?_⟩
  set f' : E → ℝ → E := fun x s => f x (max 0 (min s T)) with hf'def
  have hproj_mem : ∀ s, max 0 (min s T) ∈ Icc 0 T := fun s =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hf' : ∀ x, ∀ s ∈ Icc 0 T, f' x s = f x s := fun x s hs => by
    simp only [hf'def]; rw [min_eq_left hs.2, max_eq_right hs.1]
  have hu' : IsVolterraSolution α T f' u0 u := by
    refine ⟨huc, hgc.congr (fun s hs => hf' (u s) s hs), fun t ht => ?_⟩
    rw [hvol t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only
    rw [hf' (u s) s ⟨hs.1, hs.2.trans ht.2⟩]
  have hlip' : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s, ‖f' x s - f' y s‖ ≤ (L + 1) * ‖x - y‖ := by
    intro x hx y hy s
    have := hlip x hx y hy _ (hproj_mem s) _ (hproj_mem s)
    rw [sub_self, abs_zero, add_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hab1 : IsAB1Solution α m f' u0 (ab1Seq α m.t f u0) := by
    refine ⟨by rw [ab1Seq], fun k hk1 hkN => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [ab1Seq_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hf' _ _ ⟨m.t_nonneg (by omega), m.t_le_T (by omega)⟩]
  have hM' : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      ‖f' (u s) s - f' (u (m.t i)) (m.t i)‖ ≤ M := by
    intro i hi s hs
    have hsT : s ∈ Icc 0 T := ⟨(m.t_nonneg hi.le).trans hs.1, hs.2.trans (m.t_le_T hi)⟩
    have hti : m.t i ∈ Icc 0 T := ⟨m.t_nonneg hi.le, m.t_le_T hi.le⟩
    rw [hf' _ _ hsT, hf' _ _ hti, norm_sub_rev]
    exact hosc m hθm i hi s hs
  have key := ab1_error_le hα0 m hu' (by linarith : (0 : ℝ) < L + 1) hlip' hab1 hU
    (fun n hn => huQ _ ⟨m.t_nonneg hn, m.t_le_T hn⟩) hMpos.le hM' n hn
  calc _ ≤ 4 * exp ((4 * (L + 1)) ^ (1 / α) * T) * (kernelInt α T * M) := key
    _ = Cst * M := by rw [hCst]; ring
    _ ≤ (Cst + 1) * M := mul_le_mul_of_nonneg_right (by linarith) hMpos.le
    _ = ε := by rw [hM]; field_simp

/-- **Convergence away from zero** (Theorem 6.5): on a refining family of meshes with
`h_i ≤ R h_{i+1}`, the slopes converge to `u'` uniformly on `[δ, T)` for each `δ > 0`. The
cells are taken half-open, so that every point of `[δ, T)` lies in one of them. -/
theorem ab1_away_from_zero [FiniteDimensional ℝ E] [CompleteSpace E] {R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 ≤ R)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q) (hreg : RegHyp f Q T)
    (hu : IsVolterraSolution α T f u0 u) (hsol : SolutionRegularity 1 α T u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
    (hstep : ∀ ℓ, ∀ i, i + 1 < (ms ℓ).N → (ms ℓ).h i ≤ R * (ms ℓ).h (i + 1))
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, ab1Seq α (ms ℓ).t f u0 n ∈ Q) (hrefine : Refining ms) :
    ∀ δ > 0, ∀ ε > 0, ∀ᶠ ℓ in atTop, ∀ i < (ms ℓ).N,
      ∀ s ∈ Ico ((ms ℓ).t i) ((ms ℓ).t (i + 1)), δ ≤ s →
        ‖(ms ℓ).slope (ab1Seq α (ms ℓ).t f u0) i - deriv u s‖ ≤ ε := by
  intro δ hδ ε hε
  obtain ⟨L, hL, hlip⟩ := hreg.exists_lipschitz hQ
  obtain ⟨Cu, hCu, hder, hduc⟩ := hsol.exists_deriv_bound
  obtain ⟨M, hM⟩ := ab1_slope_bound_uniform (f := f) (u0 := u0) hα0 hα1 hR hL hlip
  have hΓ := Gamma_add_one_pos hα0
  have hR1 : 0 < 1 + R := by linarith
  have hδ2 : 0 < δ / 2 := by positivity
  set a := (δ / 2) ^ (α - 1) with ha
  have ha0 : 0 ≤ a := rpow_nonneg hδ2.le _
  set M' := max M 0 with hM'
  set C₂ := L * (Cu * a + 1) with hC₂
  set C₁ := L * (M' * a + 1) + C₂ with hC₁
  set CR := (1 + R) ^ (1 - α) / α with hCR
  have hC₂0 : 0 ≤ C₂ := mul_nonneg hL (by positivity)
  have hC₁0 : 0 ≤ C₁ := add_nonneg (mul_nonneg hL (by positivity)) hC₂0
  have hCR0 : 0 ≤ CR := div_nonneg (rpow_nonneg hR1.le _) hα0.le
  set C := C₁ * CR + C₂ * (1 + R) ^ (1 - α) with hC
  have hC0 : 0 ≤ C := add_nonneg (mul_nonneg hC₁0 hCR0) (mul_nonneg hC₂0 (rpow_nonneg hR1.le _))
  -- The cutoff `η`.
  obtain ⟨x₁, hx₁, hK₁⟩ := exists_pos_kernelInt_le hα0 (show 0 < ε / (2 * (C + 1)) by positivity)
  set η := min (δ / 8) (x₁ / 2) with hη
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hηδ : η ≤ δ / 8 := min_le_left _ _
  have hKη : C * kernelInt α (η + η) ≤ ε / 2 := by
    have h1 := hK₁ (η + η) (by linarith) (by linarith [min_le_right (δ / 8) (x₁ / 2)])
    calc C * kernelInt α (η + η) ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left h1 hC0
      _ ≤ (C + 1) * (ε / (2 * (C + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp
  -- The step bound `θ`.
  set β := η ^ (α - 1) / Gamma (α + 1) with hβ
  have hβ0 : 0 ≤ β := div_nonneg (rpow_nonneg hηpos.le _) hΓ.le
  have hKαη : 0 ≤ kernel α η := kernel_nonneg hα0 hηpos.le
  obtain ⟨x₂, hx₂, hK₂⟩ := exists_pos_kernelInt_le hα0
    (show 0 < ε / (8 * (C₂ * (1 + R) + 1)) by positivity)
  obtain ⟨θg, hθg, hosc⟩ := exists_pos_cell_osc_le hu.2.1
    (show 0 < ε / (8 * (kernel α η + 1)) by positivity)
  obtain ⟨θn, hθn, hnod⟩ := exists_pos_ab1_nodal_error_le hα0 hL hlip hu huQ
    (show 0 < ε / (16 * (β * L + 1)) by positivity)
  obtain ⟨θu, hθu, hduθ⟩ :=
    Metric.uniformContinuousOn_iff.mp (hduc (δ / 2) hδ2) (ε / 8) (by positivity)
  set θ := min (min η x₂) (min θg (min θn (θu / 2))) with hθ
  have hθpos : 0 < θ := lt_min (lt_min hηpos hx₂) (lt_min hθg (lt_min hθn (by positivity)))
  have hθη : θ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hθx₂ : θ ≤ x₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hθg' : θ ≤ θg := (min_le_right _ _).trans (min_le_left _ _)
  have hθn' : θ ≤ θn := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθu' : θ ≤ θu / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [hrefine θ hθpos] with ℓ hℓ
  set m := ms ℓ
  have hθm : ∀ i < m.N, m.h i ≤ θ := hℓ
  have hMl : SlopeBound α m (ab1Seq α m.t f u0) M' := fun i hi =>
    (hM m (hstep ℓ) (hUQ ℓ) i hi).trans (le_max_left _ _)
  have hkey := ab1_slope_close_mesh hα0 hα1 hR hL hCu hlip hu huQ hder m (hstep ℓ) (hUQ ℓ) hMl
    hδ hηpos hηδ hθη hθm (by positivity)
    (hnod m (fun i hi => (hθm i hi).trans hθn') (hUQ ℓ))
    (hosc m (fun i hi => (hθm i hi).trans hθg'))
    (fun σ hσ s hs hσs => by
      have := hduθ σ hσ s hs (by rw [Real.dist_eq]; linarith)
      rw [dist_eq_norm] at this
      exact this.le)
  intro i hi s hs hδs
  refine (hkey i hi s hs hδs).trans ?_
  -- Each part of the bound is small.
  have h1 : 2 * β * (L * (ε / (16 * (β * L + 1)))) ≤ ε / 8 := by
    have hβL : 0 ≤ β * L := mul_nonneg hβ0 hL
    rw [show 2 * β * (L * (ε / (16 * (β * L + 1)))) = (β * L) / (β * L + 1) * (ε / 8) by
      field_simp; ring]
    calc (β * L) / (β * L + 1) * (ε / 8) ≤ 1 * (ε / 8) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one (by linarith)]; linarith
      _ = ε / 8 := one_mul _
  have hKθη : kernelInt α (η + θ) ≤ kernelInt α (η + η) :=
    kernelInt_le_kernelInt hα0 (by linarith) (by linarith)
  have h2 : C₁ * CR * kernelInt α (η + θ) + C₂ * (1 + R) ^ (1 - α) * kernelInt α (η + θ) ≤
      ε / 2 := by
    calc C₁ * CR * kernelInt α (η + θ) + C₂ * (1 + R) ^ (1 - α) * kernelInt α (η + θ)
        = C * kernelInt α (η + θ) := by rw [hC]; ring
      _ ≤ C * kernelInt α (η + η) := mul_le_mul_of_nonneg_left hKθη hC0
      _ ≤ ε / 2 := hKη
  have h3 : C₂ * (1 + R) * kernelInt α θ ≤ ε / 8 := by
    have := hK₂ θ hθpos.le hθx₂
    calc C₂ * (1 + R) * kernelInt α θ ≤ C₂ * (1 + R) * (ε / (8 * (C₂ * (1 + R) + 1))) :=
          mul_le_mul_of_nonneg_left this (mul_nonneg hC₂0 hR1.le)
      _ ≤ (C₂ * (1 + R) + 1) * (ε / (8 * (C₂ * (1 + R) + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 8 := by field_simp
  have h4 : ε / (8 * (kernel α η + 1)) * kernel α η ≤ ε / 8 := by
    calc ε / (8 * (kernel α η + 1)) * kernel α η ≤ ε / (8 * (kernel α η + 1)) * (kernel α η + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 8 := by field_simp
  calc 2 * (η ^ (α - 1) / Gamma (α + 1)) * (L * (ε / (16 * (β * L + 1)))) +
        (L * (M' * (δ / 2) ^ (α - 1) + 1) + L * (Cu * (δ / 2) ^ (α - 1) + 1)) *
          ((1 + R) ^ (1 - α) / α) * kernelInt α (η + θ) +
        (L * (Cu * (δ / 2) ^ (α - 1) + 1) * (1 + R) * kernelInt α θ +
          ε / (8 * (kernel α η + 1)) * kernel α η +
          L * (Cu * (δ / 2) ^ (α - 1) + 1) * (1 + R) ^ (1 - α) * kernelInt α (η + θ)) + ε / 8
      = 2 * β * (L * (ε / (16 * (β * L + 1)))) +
          (C₁ * CR * kernelInt α (η + θ) + C₂ * (1 + R) ^ (1 - α) * kernelInt α (η + θ)) +
          C₂ * (1 + R) * kernelInt α θ + ε / (8 * (kernel α η + 1)) * kernel α η + ε / 8 := by
        rw [hβ, hC₁, hC₂, hCR, ha]; ring
    _ ≤ ε / 8 + ε / 2 + ε / 8 + ε / 8 + ε / 8 := by gcongr
    _ = ε := by ring

/-! ### The corrected reconstruction -/

/-- **Corrected slopes near zero.** Subtracting the slope `⟨K_α⟩_k G_0` of `I_h S` leaves
`h_k^{-1} ∑_{i<k} d_{k,i}(G_{i+1} - G_i)`, and
`t_{k+1}^{1-α} |V_k - (I_h S)'| ≤ C t_{k+1}^α` with `C` independent of the mesh. -/
theorem ab1_corrected_slope_bound {R L M : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hM0 : 0 ≤ M) {f : E → ℝ → E} {u0 : E} {Q : Set E}
    (hlip : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ L * (‖x - y‖ + |s - r|))
    (m : Mesh T) (hstep : ∀ i, i + 1 < m.N → m.h i ≤ R * m.h (i + 1))
    (hU : ∀ n ≤ m.N, ab1Seq α m.t f u0 n ∈ Q) (hM : SlopeBound α m (ab1Seq α m.t f u0) M) :
    ∀ k < m.N, m.t (k + 1) ^ (1 - α) *
        ‖m.slope (ab1Seq α m.t f u0) k - m.slope (fun j => leadingTerm α f u0 (m.t j)) k‖ ≤
      L * (M * (2 ^ (1 - α) * ((1 + R) ^ (1 - α) / α + 1 / α) / Gamma (α + 1)) +
        (1 + R) ^ (1 - α) / α * T ^ (1 - α) / Gamma (α + 1)) * m.t (k + 1) ^ α := by
  intro k hk
  set U := ab1Seq α m.t f u0 with hUdef
  have hT : 0 ≤ T := m.T_nonneg
  have hhk := m.h_pos hk
  have hΓ := Gamma_add_one_pos hα0
  have hR1 : 0 < 1 + R := by linarith
  have hCR : 0 ≤ (1 + R) ^ (1 - α) / α := div_nonneg (rpow_nonneg hR1.le _) hα0.le
  have hpos : ∀ j, j ≤ m.N → 0 < j → 0 < m.t j := fun j hj hj0 => by
    have := m.t_lt_t hj0 hj; rwa [m.t_zero] at this
  set b := m.t (k + 1) with hb
  have hb0 : 0 < b := hpos (k + 1) hk (by omega)
  have hbT : b ≤ T := m.t_le_T hk
  -- The corrected slope is the history sum.
  have hY : m.slope U k - m.slope (fun j => leadingTerm α f u0 (m.t j)) k =
      (m.h k)⁻¹ • ∑ i ∈ Finset.range k, slopeWeight α m.t k i •
        (f (U (i + 1)) (m.t (i + 1)) - f (U i) (m.t i)) := by
    simp only [Mesh.slope, leadingTerm]
    rw [hUdef, ab1Seq_succ_sub_eq hα0 m.t_zero, ← smul_sub, ← sub_smul]
    congr 1
    abel
  have hnorm : ‖m.slope U k - m.slope (fun j => leadingTerm α f u0 (m.t j)) k‖ ≤
      L * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k * (‖m.slope U i‖ + 1) := by
    rw [hY, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhk.le)]
    calc (m.h k)⁻¹ * ‖∑ i ∈ Finset.range k, slopeWeight α m.t k i •
          (f (U (i + 1)) (m.t (i + 1)) - f (U i) (m.t i))‖
        ≤ (m.h k)⁻¹ * ∑ i ∈ Finset.range k, slopeWeight α m.t k i *
            (L * m.h i * (‖m.slope U i‖ + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hhk.le)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          have hik := Finset.mem_range.mp hi
          have hd := m.slopeWeight_nonneg hα0 hk hik
          rw [norm_smul, Real.norm_of_nonneg hd]
          exact mul_le_mul_of_nonneg_left (m.norm_forcing_sub_le hlip hU (by omega)) hd
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; field_simp
  -- Bound the history sum with `|V_i| ≤ M t_{i+1}^{α-1}`.
  have hsplit : ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k * (‖m.slope U i‖ + 1) ≤
      M * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k * m.t (i + 1) ^ (α - 1) +
        ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hik := Finset.mem_range.mp hi
    have hti := hpos (i + 1) (by omega) (by omega)
    have hc0 : 0 ≤ m.h i * slopeWeight α m.t k i / m.h k :=
      div_nonneg (mul_nonneg (m.h_pos (by omega)).le (m.slopeWeight_nonneg hα0 hk hik)) hhk.le
    have hVi : ‖m.slope U i‖ ≤ M * m.t (i + 1) ^ (α - 1) := by
      have h1 := hM i (by omega)
      have htt : m.t (i + 1) ^ (α - 1) * m.t (i + 1) ^ (1 - α) = 1 := by
        rw [← rpow_add hti, show α - 1 + (1 - α) = (0 : ℝ) by ring, rpow_zero]
      calc ‖m.slope U i‖ = m.t (i + 1) ^ (α - 1) * (m.t (i + 1) ^ (1 - α) * ‖m.slope U i‖) := by
            rw [← mul_assoc, htt, one_mul]
        _ ≤ m.t (i + 1) ^ (α - 1) * M := mul_le_mul_of_nonneg_left h1 (rpow_nonneg hti.le _)
        _ = M * m.t (i + 1) ^ (α - 1) := mul_comm _ _
    calc m.h i * slopeWeight α m.t k i / m.h k * (‖m.slope U i‖ + 1)
        ≤ m.h i * slopeWeight α m.t k i / m.h k * (M * m.t (i + 1) ^ (α - 1) + 1) := by gcongr
      _ = _ := by ring
  have hS1 := m.slope_sum_le_rpow hα0 hα1.le hR hstep hk
  have hS2 := m.sum_slopeWeight_le hα0 hα1.le hR hstep hk
  have hbα : b ^ (1 - α) * kernelInt α b ≤ T ^ (1 - α) / Gamma (α + 1) * b ^ α := by
    rw [kernelInt]
    calc b ^ (1 - α) * (b ^ α / Gamma (α + 1)) = b ^ (1 - α) / Gamma (α + 1) * b ^ α := by ring
      _ ≤ T ^ (1 - α) / Gamma (α + 1) * b ^ α := by
          apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hb0.le _)
          exact div_le_div_of_nonneg_right (rpow_le_rpow hb0.le hbT (by linarith)) hΓ.le
  calc b ^ (1 - α) * ‖m.slope U k - m.slope (fun j => leadingTerm α f u0 (m.t j)) k‖
      ≤ b ^ (1 - α) * (L * (M * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
          m.t (i + 1) ^ (α - 1) +
            ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k)) := by
        apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hb0.le _)
        exact hnorm.trans (mul_le_mul_of_nonneg_left hsplit hL)
    _ = L * (M * (b ^ (1 - α) * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
          m.t (i + 1) ^ (α - 1)) + b ^ (1 - α) * ∑ i ∈ Finset.range k,
            m.h i * slopeWeight α m.t k i / m.h k) := by ring
    _ ≤ L * (M * (2 ^ (1 - α) * ((1 + R) ^ (1 - α) / α + 1 / α) / Gamma (α + 1) * b ^ α) +
          b ^ (1 - α) * ((1 + R) ^ (1 - α) / α * kernelInt α b)) := by
        apply mul_le_mul_of_nonneg_left _ hL
        exact add_le_add (mul_le_mul_of_nonneg_left hS1 hM0)
          (mul_le_mul_of_nonneg_left hS2 (rpow_nonneg hb0.le _))
    _ = L * (M * (2 ^ (1 - α) * ((1 + R) ^ (1 - α) / α + 1 / α) / Gamma (α + 1) * b ^ α) +
          (1 + R) ^ (1 - α) / α * (b ^ (1 - α) * kernelInt α b)) := by ring
    _ ≤ L * (M * (2 ^ (1 - α) * ((1 + R) ^ (1 - α) / α + 1 / α) / Gamma (α + 1) * b ^ α) +
          (1 + R) ^ (1 - α) / α * (T ^ (1 - α) / Gamma (α + 1) * b ^ α)) := by
        gcongr
    _ = _ := by ring

/-- The slope of `I_h S` on cell `i` is `⟨K_α⟩_i f(u₀, 0)` with
`⟨K_α⟩_i = (K_{α+1}(t_{i+1}) - K_{α+1}(t_i))/h_i`. -/
lemma Mesh.slope_leadingTerm (m : Mesh T) (f : E → ℝ → E) (u0 : E) (i : ℕ) :
    m.slope (fun j => leadingTerm α f u0 (m.t j)) i =
      ((kernelInt α (m.t (i + 1)) - kernelInt α (m.t i)) / m.h i) • f u0 0 := by
  simp only [Mesh.slope, leadingTerm, ← sub_smul, smul_smul, div_eq_inv_mul]

/-- On a cell with `t_i > 0`, the average `⟨K_α⟩_i` lies between `K_α(t_{i+1})` and
`K_α(t_i)`. -/
lemma Mesh.kernel_le_avg_le (m : Mesh T) (hα0 : 0 < α) (hα1 : α ≤ 1) {i : ℕ} (hi : i < m.N)
    (hti : 0 < m.t i) :
    kernel α (m.t (i + 1)) ≤ (kernelInt α (m.t (i + 1)) - kernelInt α (m.t i)) / m.h i ∧
      (kernelInt α (m.t (i + 1)) - kernelInt α (m.t i)) / m.h i ≤ kernel α (m.t i) := by
  have hhi := m.h_pos hi
  constructor
  · rw [le_div_iff₀ hhi]
    have := mul_kernel_le_kernelInt_sub hα0 hα1 hti.le (m.lt_succ i hi).le
      (hti.trans (m.lt_succ i hi))
    rw [show m.t (i + 1) - m.t i = m.h i by rfl] at this
    linarith
  · rw [div_le_iff₀ hhi]
    have := kernelInt_add_sub_le_mul_kernel hα0 hα1 hti hhi.le
    rw [show m.t i + m.h i = m.t (i + 1) by simp only [Mesh.h]; ring] at this
    linarith

/-- **The leading term of `u'`.** For `0 < s < T`,
`s^{1-α} |u'(s) - K_α(s) f(u₀, 0)| ≤ C s^α`, with the constant `C` of
`ab1_corrected_slope_bound`. It follows from that bound and the convergence of the slopes,
by letting the steps of a refining family tend to zero. This is the part of Lemma 2.6 that
the corrected reconstruction needs. -/
theorem norm_deriv_sub_kernel_smul_le [FiniteDimensional ℝ E] [CompleteSpace E] {R L M : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hR : 0 ≤ R) (hL : 0 ≤ L) (hM0 : 0 ≤ M) {f : E → ℝ → E} {u0 : E}
    {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q) (hreg : RegHyp f Q T)
    (hlip : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ L * (‖x - y‖ + |s - r|))
    (hu : IsVolterraSolution α T f u0 u) (hsol : SolutionRegularity 1 α T u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
    (hstep : ∀ ℓ, ∀ i, i + 1 < (ms ℓ).N → (ms ℓ).h i ≤ R * (ms ℓ).h (i + 1))
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, ab1Seq α (ms ℓ).t f u0 n ∈ Q) (hrefine : Refining ms)
    (hM : ∀ ℓ, SlopeBound α (ms ℓ) (ab1Seq α (ms ℓ).t f u0) M) :
    ∀ s ∈ Ioo 0 T, s ^ (1 - α) * ‖deriv u s - kernel α s • f u0 0‖ ≤
      L * (M * (2 ^ (1 - α) * ((1 + R) ^ (1 - α) / α + 1 / α) / Gamma (α + 1)) +
        (1 + R) ^ (1 - α) / α * T ^ (1 - α) / Gamma (α + 1)) * s ^ α := by
  intro s hs
  have hs0 : 0 < s := hs.1
  have hΓ1 := Gamma_add_one_pos hα0
  have hR1 : 0 < 1 + R := by linarith
  set G0 := f u0 0 with hG0
  set CY := L * (M * (2 ^ (1 - α) * ((1 + R) ^ (1 - α) / α + 1 / α) / Gamma (α + 1)) +
    (1 + R) ^ (1 - α) / α * T ^ (1 - α) / Gamma (α + 1)) with hCY
  have hT : 0 < T := hs0.trans hs.2
  have hCY0 : 0 ≤ CY := by
    apply mul_nonneg hL
    apply add_nonneg
    · apply mul_nonneg hM0
      apply div_nonneg _ hΓ1.le
      exact mul_nonneg (rpow_nonneg (by norm_num) _)
        (add_nonneg (div_nonneg (rpow_nonneg hR1.le _) hα0.le) (by positivity))
    · exact div_nonneg (mul_nonneg (div_nonneg (rpow_nonneg hR1.le _) hα0.le)
        (rpow_nonneg hT.le _)) hΓ1.le
  have hsα : 0 ≤ s ^ (1 - α) := rpow_nonneg hs0.le _
  apply le_of_forall_pos_le_add
  intro ε hε
  -- Continuity of `x ↦ x^α` and of `K_α` at `s`.
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.continuousAt_iff.mp
    (continuousAt_rpow_const s α (Or.inl hs0.ne')) (ε / (3 * (CY + 1))) (by positivity)
  set εK := ε / (6 * (s ^ (1 - α) + 1) * (‖G0‖ + 1)) with hεK
  have hKcont : ContinuousAt (kernel α) s :=
    (continuousAt_rpow_const s (α - 1) (Or.inl hs0.ne')).div_const (Gamma α)
  obtain ⟨r₂, hr₂, hr₂'⟩ := Metric.continuousAt_iff.mp hKcont εK (by positivity)
  -- Convergence of the slopes at `s`.
  set ε' := ε / (3 * (s ^ (1 - α) + 1)) with hε'
  have haway := ab1_away_from_zero hα0 hα1 hR hQ hreg hu hsol huQ hstep hUQ hrefine s hs0 ε'
    (by positivity)
  set θ := min (s / 2) (min (r₁ / 2) (r₂ / 2)) with hθdef
  have hθ : 0 < θ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hθs : θ ≤ s / 2 := min_le_left _ _
  have hθr₁ : θ < r₁ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hθr₂ : θ < r₂ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  obtain ⟨ℓ, hA, hB⟩ := (haway.and (hrefine θ hθ)).exists
  set m := ms ℓ
  obtain ⟨i, hi, hsi⟩ := m.exists_cell hs0.le hs.2
  have hθi : m.h i ≤ θ := hB i hi
  have hbs : m.t (i + 1) - θ ≤ s := by
    have : m.t (i + 1) = m.t i + m.h i := by simp only [Mesh.h]; ring
    linarith [hsi.1]
  have hb0 : 0 < m.t (i + 1) := hs0.trans hsi.2
  have hti : 0 < m.t i := by
    have : m.t (i + 1) = m.t i + m.h i := by simp only [Mesh.h]; ring
    linarith [hsi.2]
  have hV := hA i hi s hsi le_rfl
  have hY := ab1_corrected_slope_bound hα0 hα1 hR hL hM0 hlip m (hstep ℓ) (hUQ ℓ) (hM ℓ) i hi
  rw [m.slope_leadingTerm] at hY
  set avg := (kernelInt α (m.t (i + 1)) - kernelInt α (m.t i)) / m.h i with havg
  obtain ⟨hlow, hup⟩ := m.kernel_le_avg_le hα0 hα1.le hi hti
  -- Distances to `s`.
  have hhti : m.t (i + 1) = m.t i + m.h i := by simp only [Mesh.h]; ring
  have hd1 : dist (m.t i) s < r₂ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hsi.1])]
    linarith [hsi.2]
  have hd2 : dist (m.t (i + 1)) s < r₂ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hsi.2])]; linarith
  have hd3 : dist (m.t (i + 1)) s < r₁ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hsi.2])]; linarith
  have hK1 := hr₂' hd1
  have hK2 := hr₂' hd2
  have hP := hr₁' hd3
  rw [Real.dist_eq] at hK1 hK2 hP
  have havgs : |avg - kernel α s| ≤ 2 * εK := by
    rw [abs_lt] at hK1 hK2
    rw [abs_le]
    constructor <;> linarith
  have hbα : m.t (i + 1) ^ α ≤ s ^ α + ε / (3 * (CY + 1)) := by
    rw [abs_lt] at hP; linarith
  -- Combine.
  have heq : deriv u s - kernel α s • G0 =
      -(m.slope (ab1Seq α m.t f u0) i - deriv u s) +
        (m.slope (ab1Seq α m.t f u0) i - avg • G0) + (avg - kernel α s) • G0 := by
    rw [sub_smul]; abel
  have hpart1 : s ^ (1 - α) * ‖m.slope (ab1Seq α m.t f u0) i - deriv u s‖ ≤ ε / 3 := by
    calc s ^ (1 - α) * ‖m.slope (ab1Seq α m.t f u0) i - deriv u s‖ ≤ s ^ (1 - α) * ε' :=
          mul_le_mul_of_nonneg_left hV hsα
      _ = s ^ (1 - α) / (s ^ (1 - α) + 1) * (ε / 3) := by rw [hε']; field_simp
      _ ≤ 1 * (ε / 3) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one (by positivity)]; linarith
      _ = ε / 3 := one_mul _
  have hpart2 : s ^ (1 - α) * ‖m.slope (ab1Seq α m.t f u0) i - avg • G0‖ ≤
      CY * s ^ α + ε / 3 := by
    calc s ^ (1 - α) * ‖m.slope (ab1Seq α m.t f u0) i - avg • G0‖
        ≤ m.t (i + 1) ^ (1 - α) * ‖m.slope (ab1Seq α m.t f u0) i - avg • G0‖ :=
          mul_le_mul_of_nonneg_right (rpow_le_rpow hs0.le hsi.2.le (by linarith))
            (norm_nonneg _)
      _ ≤ CY * m.t (i + 1) ^ α := hY
      _ ≤ CY * (s ^ α + ε / (3 * (CY + 1))) := mul_le_mul_of_nonneg_left hbα hCY0
      _ = CY * s ^ α + CY / (CY + 1) * (ε / 3) := by field_simp
      _ ≤ CY * s ^ α + 1 * (ε / 3) := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
      _ = CY * s ^ α + ε / 3 := by ring
  have hpart3 : s ^ (1 - α) * ‖(avg - kernel α s) • G0‖ ≤ ε / 3 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc s ^ (1 - α) * (|avg - kernel α s| * ‖G0‖) ≤ s ^ (1 - α) * (2 * εK * ‖G0‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right havgs (norm_nonneg _)) hsα
      _ = s ^ (1 - α) / (s ^ (1 - α) + 1) * (‖G0‖ / (‖G0‖ + 1)) * (ε / 3) := by
          rw [hεK]; field_simp; ring
      _ ≤ 1 * 1 * (ε / 3) := by
          have h1 : s ^ (1 - α) / (s ^ (1 - α) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          have h2 : ‖G0‖ / (‖G0‖ + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          gcongr
      _ = ε / 3 := by ring
  rw [heq]
  calc s ^ (1 - α) * ‖-(m.slope (ab1Seq α m.t f u0) i - deriv u s) +
        (m.slope (ab1Seq α m.t f u0) i - avg • G0) + (avg - kernel α s) • G0‖
      ≤ s ^ (1 - α) * (‖m.slope (ab1Seq α m.t f u0) i - deriv u s‖ +
          ‖m.slope (ab1Seq α m.t f u0) i - avg • G0‖ + ‖(avg - kernel α s) • G0‖) := by
        apply mul_le_mul_of_nonneg_left _ hsα
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
        rw [norm_neg]
    _ = s ^ (1 - α) * ‖m.slope (ab1Seq α m.t f u0) i - deriv u s‖ +
          s ^ (1 - α) * ‖m.slope (ab1Seq α m.t f u0) i - avg • G0‖ +
          s ^ (1 - α) * ‖(avg - kernel α s) • G0‖ := by ring
    _ ≤ ε / 3 + (CY * s ^ α + ε / 3) + ε / 3 := add_le_add (add_le_add hpart1 hpart2) hpart3
    _ = CY * s ^ α + ε := by ring

/-- **Convergence of the corrected reconstruction** (Theorem 6.5): on a refining family,
`‖t^{1-α}((u_h + S - I_h S)' - u')‖_{L^∞(0,T)} → 0`. Near zero, both the corrected slopes
(`ab1_corrected_slope_bound`) and `t^{1-α}(u' - S')` (`norm_deriv_sub_kernel_smul_le`) are
`O(t^α)`; away from zero, the slopes converge and `(I_h S)' → S'`. -/
theorem ab1_corrected_convergence_of [FiniteDimensional ℝ E] [CompleteSpace E] {R : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hR : 0 ≤ R)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q) (hreg : RegHyp f Q T)
    (hu : IsVolterraSolution α T f u0 u) (hsol : SolutionRegularity 1 α T u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
    (hstep : ∀ ℓ, ∀ i, i + 1 < (ms ℓ).N → (ms ℓ).h i ≤ R * (ms ℓ).h (i + 1))
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, ab1Seq α (ms ℓ).t f u0 n ∈ Q) (hrefine : Refining ms) :
    CorrectedConvergence α ms (fun ℓ => ab1Seq α (ms ℓ).t f u0) u (leadingTerm α f u0) := by
  intro ε hε
  rcases (ms 0).T_nonneg.eq_or_lt with hT0 | hTpos
  · -- `T = 0`: the meshes have no cells.
    refine Filter.Eventually.of_forall fun ℓ i hi => ?_
    exfalso
    have := (ms ℓ).t_lt_t (show 0 < (ms ℓ).N by omega) le_rfl
    rw [(ms ℓ).t_zero, (ms ℓ).t_last] at this
    linarith
  obtain ⟨L, hL, hlip⟩ := hreg.exists_lipschitz hQ
  obtain ⟨M, hM⟩ := ab1_slope_bound_uniform (f := f) (u0 := u0) hα0 hα1 hR hL hlip
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set G0 := f u0 0 with hG0
  have hΓ := Gamma_pos_of_pos hα0
  have hΓ1 := Gamma_add_one_pos hα0
  have hR1 : 0 < 1 + R := by linarith
  set CY := L * (M' * (2 ^ (1 - α) * ((1 + R) ^ (1 - α) / α + 1 / α) / Gamma (α + 1)) +
    (1 + R) ^ (1 - α) / α * T ^ (1 - α) / Gamma (α + 1)) with hCY
  have hCY0 : 0 ≤ CY := by
    apply mul_nonneg hL
    apply add_nonneg
    · apply mul_nonneg hM'0
      apply div_nonneg _ hΓ1.le
      exact mul_nonneg (rpow_nonneg (by norm_num) _)
        (add_nonneg (div_nonneg (rpow_nonneg hR1.le _) hα0.le) (by positivity))
    · exact div_nonneg (mul_nonneg (div_nonneg (rpow_nonneg hR1.le _) hα0.le)
        (rpow_nonneg hTpos.le _)) hΓ1.le
  -- The leading term of `u'`: `t^{1-α} |u'(t) - K_α(t) G_0| ≤ C_Y t^α`.
  have hlead := norm_deriv_sub_kernel_smul_le hα0 hα1 hR hL hM'0 hQ hreg hlip hu hsol huQ hstep hUQ
    hrefine (fun ℓ i hi => (hM (ms ℓ) (hstep ℓ) (hUQ ℓ) i hi).trans (le_max_left _ _))
  -- The radius `δ` near zero.
  obtain ⟨x₀, hx₀, hK₀⟩ := exists_pos_kernelInt_le hα0
    (show 0 < ε / (4 * (CY * Gamma (α + 1) + 1)) by positivity)
  set δ := x₀ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hnear0 : ∀ b, 0 ≤ b → b ≤ 2 * δ → CY * b ^ α ≤ ε / 4 := by
    intro b hb0 hb
    have hbx : b ≤ x₀ := by linarith
    have h1 := hK₀ b hb0 hbx
    rw [kernelInt, div_le_iff₀ hΓ1] at h1
    calc CY * b ^ α ≤ CY * (ε / (4 * (CY * Gamma (α + 1) + 1)) * Gamma (α + 1)) :=
          mul_le_mul_of_nonneg_left h1 hCY0
      _ = (CY * Gamma (α + 1)) / (CY * Gamma (α + 1) + 1) * (ε / 4) := by field_simp
      _ ≤ 1 * (ε / 4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one (by positivity)]; linarith
      _ = ε / 4 := one_mul _
  -- Away from zero.
  set ε₁ := ε / (4 * (T ^ (1 - α) + 1)) with hε₁
  have hT1 : 0 ≤ T ^ (1 - α) := rpow_nonneg hTpos.le _
  set ε₂ := ε / (4 * (T ^ (1 - α) + 1) * (‖G0‖ + 1)) with hε₂
  have haway := ab1_away_from_zero hα0 hα1 hR hQ hreg hu hsol huQ hstep hUQ hrefine δ hδ ε₁
    (by positivity)
  have hKc : ContinuousOn (kernel α) (Icc (δ / 2) T) := by
    have : ContinuousOn (fun x : ℝ => x ^ (α - 1) / Gamma α) (Icc (δ / 2) T) :=
      (continuousOn_id.rpow_const fun x hx => Or.inl (by
        have : 0 < δ / 2 := by positivity
        exact (this.trans_le hx.1).ne')).div_const _
    exact this
  obtain ⟨θK, hθK, hKuc⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hKc) ε₂
      (by positivity)
  set θ := min (δ / 2) (θK / 2) with hθdef
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  filter_upwards [haway, hrefine θ hθ] with ℓ hA hB
  intro i hi s hs
  set m := ms ℓ
  set U := ab1Seq α m.t f u0 with hUdef
  have hti0 : 0 ≤ m.t i := m.t_nonneg hi.le
  have hs0 : 0 < s := hti0.trans_lt hs.1
  have hb : m.t (i + 1) ≤ T := m.t_le_T hi
  have hsT : s < T := hs.2.trans_le hb
  have hhi := m.h_pos hi
  have hθi : m.h i ≤ θ := hB i hi
  -- The derivative of `S` and the slope of `I_h S`.
  have hS : HasDerivAt (leadingTerm α f u0) (kernel α s • G0) s :=
    (hasDerivAt_kernelInt hα0 hs0).smul_const (f u0 0)
  rw [hS.deriv]
  set avg := (kernelInt α (m.t (i + 1)) - kernelInt α (m.t i)) / m.h i with havg
  have hslopeS : m.slope (fun j => leadingTerm α f u0 (m.t j)) i = avg • G0 := by
    simp only [Mesh.slope, leadingTerm, havg, ← sub_smul, smul_smul, div_eq_inv_mul, hG0]
  have hss : s ^ (1 - α) * s ^ (α - 1) = 1 := by
    rw [← rpow_add hs0, show 1 - α + (α - 1) = (0 : ℝ) by ring, rpow_zero]
  rcases lt_or_ge s δ with hsδ | hδs
  · -- Near zero.
    have hbδ : m.t (i + 1) ≤ 2 * δ := by
      have : m.t (i + 1) = m.t i + m.h i := by simp only [Mesh.h]; ring
      linarith [hs.1, min_le_left (δ / 2) (θK / 2)]
    have hb0 : 0 < m.t (i + 1) := hs0.trans hs.2
    have hY := ab1_corrected_slope_bound hα0 hα1 hR hL hM'0 hlip m (hstep ℓ) (hUQ ℓ)
      (fun j hj => (hM m (hstep ℓ) (hUQ ℓ) j hj).trans (le_max_left _ _)) i hi
    have hY' : s ^ (1 - α) * ‖m.slope U i - m.slope (fun j => leadingTerm α f u0 (m.t j)) i‖ ≤
        ε / 4 := by
      refine le_trans ?_ ((hY.trans_eq (by rw [hCY])).trans (hnear0 _ hb0.le hbδ))
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow hs0.le hs.2.le (by linarith))
        (norm_nonneg _)
    have hu' : s ^ (1 - α) * ‖deriv u s - kernel α s • G0‖ ≤ ε / 4 :=
      (hlead s ⟨hs0, hsT⟩).trans (hnear0 s hs0.le (by linarith))
    have heq : m.slope U i + kernel α s • G0 -
        m.slope (fun j => leadingTerm α f u0 (m.t j)) i - deriv u s =
        (m.slope U i - m.slope (fun j => leadingTerm α f u0 (m.t j)) i) -
          (deriv u s - kernel α s • G0) := by abel
    rw [heq]
    calc s ^ (1 - α) * ‖(m.slope U i - m.slope (fun j => leadingTerm α f u0 (m.t j)) i) -
          (deriv u s - kernel α s • G0)‖
        ≤ s ^ (1 - α) * (‖m.slope U i - m.slope (fun j => leadingTerm α f u0 (m.t j)) i‖ +
          ‖deriv u s - kernel α s • G0‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (rpow_nonneg hs0.le _)
      _ = s ^ (1 - α) * ‖m.slope U i - m.slope (fun j => leadingTerm α f u0 (m.t j)) i‖ +
          s ^ (1 - α) * ‖deriv u s - kernel α s • G0‖ := by ring
      _ ≤ ε / 4 + ε / 4 := add_le_add hY' hu'
      _ ≤ ε := by linarith
  · -- Away from zero.
    have hti : δ / 2 ≤ m.t i := by
      have : m.t (i + 1) = m.t i + m.h i := by simp only [Mesh.h]; ring
      linarith [hs.2, min_le_left (δ / 2) (θK / 2)]
    have htipos : 0 < m.t i := by linarith
    have hV := hA i hi s ⟨hs.1.le, hs.2⟩ hδs
    -- `⟨K_α⟩_i` lies between `K_α(t_{i+1})` and `K_α(t_i)`, as does `K_α(s)`.
    have hup : avg ≤ kernel α (m.t i) := by
      rw [havg, div_le_iff₀ hhi]
      have := kernelInt_add_sub_le_mul_kernel hα0 hα1.le htipos hhi.le
      rw [show m.t i + m.h i = m.t (i + 1) by simp only [Mesh.h]; ring] at this
      linarith
    have hlow : kernel α (m.t (i + 1)) ≤ avg := by
      rw [havg, le_div_iff₀ hhi]
      have := mul_kernel_le_kernelInt_sub hα0 hα1.le hti0 (m.lt_succ i hi).le (htipos.trans
        (m.lt_succ i hi))
      rw [show m.t (i + 1) - m.t i = m.h i by rfl] at this
      linarith
    have hKs1 : kernel α s ≤ kernel α (m.t i) := kernel_le_kernel hα0 hα1.le htipos hs.1.le
    have hKs2 : kernel α (m.t (i + 1)) ≤ kernel α s := kernel_le_kernel hα0 hα1.le hs0 hs.2.le
    have hKd : kernel α (m.t i) - kernel α (m.t (i + 1)) < ε₂ := by
      have hd : dist (m.t i) (m.t (i + 1)) < θK := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (m.lt_succ i hi |> sub_pos.mpr)]
        have : m.h i < θK := by linarith [min_le_right (δ / 2) (θK / 2)]
        exact this
      have := hKuc (m.t i) ⟨hti, (m.lt_succ i hi).le.trans hb |> le_trans (le_refl _) |>
        fun h => by linarith [m.lt_succ i hi]⟩ (m.t (i + 1)) ⟨by linarith [m.lt_succ i hi], hb⟩ hd
      rw [Real.dist_eq] at this
      exact (le_abs_self _).trans_lt this
    have hKavg : |kernel α s - avg| ≤ ε₂ := by
      rw [abs_le]; constructor <;> linarith
    have heq : m.slope U i + kernel α s • G0 -
        m.slope (fun j => leadingTerm α f u0 (m.t j)) i - deriv u s =
        (m.slope U i - deriv u s) + (kernel α s - avg) • G0 := by
      rw [hslopeS, sub_smul]; abel
    rw [heq]
    have hsT' : s ^ (1 - α) ≤ T ^ (1 - α) := rpow_le_rpow hs0.le hsT.le (by linarith)
    calc s ^ (1 - α) * ‖(m.slope U i - deriv u s) + (kernel α s - avg) • G0‖
        ≤ T ^ (1 - α) * (ε₁ + ε₂ * ‖G0‖) := by
          apply mul_le_mul hsT' _ (norm_nonneg _) hT1
          refine (norm_add_le _ _).trans (add_le_add hV ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hKavg (norm_nonneg _)
      _ = T ^ (1 - α) / (T ^ (1 - α) + 1) * (ε / 4) +
          T ^ (1 - α) / (T ^ (1 - α) + 1) * (‖G0‖ / (‖G0‖ + 1)) * (ε / 4) := by
          rw [hε₁, hε₂]; field_simp
      _ ≤ 1 * (ε / 4) + 1 * 1 * (ε / 4) := by
          have h1 : T ^ (1 - α) / (T ^ (1 - α) + 1) ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          have h2 : ‖G0‖ / (‖G0‖ + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          gcongr
      _ ≤ ε := by linarith

/-! ## Theorem 6.1: AB1 on uniform meshes -/

/-! ### Elementary inequalities for powers -/

/-- Bernoulli's inequality gives `x^α - (x - 1)^α ≤ α (x - 1)^(α-1)` for `x > 1`. -/
lemma rpow_sub_rpow_pred_le (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {x : ℝ} (hx : 1 < x) :
    x ^ α - (x - 1) ^ α ≤ α * (x - 1) ^ (α - 1) := by
  have hy : 0 < x - 1 := by linarith
  have hs : -1 ≤ 1 / (x - 1) := by
    have : 0 < 1 / (x - 1) := by positivity
    linarith
  have hb := rpow_one_add_le_one_add_mul_self hs hα0 hα1
  have hx' : (x - 1) * (1 + 1 / (x - 1)) = x := by field_simp; ring
  have hpow : x ^ α = (x - 1) ^ α * (1 + 1 / (x - 1)) ^ α := by
    rw [← mul_rpow hy.le (by positivity), hx']
  have hsub : (x - 1) ^ (α - 1) = (x - 1) ^ α / (x - 1) := rpow_sub_one hy.ne' α
  rw [hpow, hsub]
  have h0 : 0 ≤ (x - 1) ^ α := rpow_nonneg hy.le α
  have h1 : (x - 1) ^ α * (1 + 1 / (x - 1)) ^ α ≤ (x - 1) ^ α * (1 + α * (1 / (x - 1))) :=
    mul_le_mul_of_nonneg_left hb h0
  have h2 : (x - 1) ^ α * (1 + α * (1 / (x - 1))) - (x - 1) ^ α = α * ((x - 1) ^ α / (x - 1)) := by
    field_simp; ring
  linarith

/-- Bernoulli's inequality gives `α x^(α-1) ≤ x^α - (x - 1)^α` for `x ≥ 1`. -/
lemma mul_rpow_pred_le_rpow_sub (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    α * x ^ (α - 1) ≤ x ^ α - (x - 1) ^ α := by
  have hx0 : 0 < x := by linarith
  have hle : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
  have hs : -1 ≤ -(1 / x) := by linarith
  have hb := rpow_one_add_le_one_add_mul_self hs hα0 hα1
  have hx' : x * (1 + -(1 / x)) = x - 1 := by field_simp; ring
  have hpow : (x - 1) ^ α = x ^ α * (1 + -(1 / x)) ^ α := by
    rw [← mul_rpow hx0.le (by linarith), hx']
  have hsub : x ^ (α - 1) = x ^ α / x := rpow_sub_one hx0.ne' α
  rw [hpow, hsub]
  have h0 : 0 ≤ x ^ α := rpow_nonneg hx0.le α
  have h1 : x ^ α * (1 + -(1 / x)) ^ α ≤ x ^ α * (1 + α * -(1 / x)) :=
    mul_le_mul_of_nonneg_left hb h0
  have h2 : x ^ α - x ^ α * (1 + α * -(1 / x)) = α * (x ^ α / x) := by
    field_simp; ring
  linarith

/-- For `x ≥ 1` and `α ≤ 1`, `x^α - (x - 1)^α ≤ x^(α-1)`. -/
lemma rpow_sub_rpow_pred_le_rpow (hα1 : α ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    x ^ α - (x - 1) ^ α ≤ x ^ (α - 1) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 ≤ 1 - 1 / x := by
    have : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
    linarith
  have hy1 : 1 - 1 / x ≤ 1 := by
    have : 0 < 1 / x := by positivity
    linarith
  have hx' : x * (1 - 1 / x) = x - 1 := by field_simp
  have hpow : (x - 1) ^ α = x ^ α * (1 - 1 / x) ^ α := by
    rw [← mul_rpow hx0.le hy0, hx']
  have hge : 1 - 1 / x ≤ (1 - 1 / x) ^ α := by
    rcases eq_or_lt_of_le hy0 with h | h
    · rw [← h]; exact rpow_nonneg le_rfl α
    · calc 1 - 1 / x = (1 - 1 / x) ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ (1 - 1 / x) ^ α := rpow_le_rpow_of_exponent_ge h hy1 hα1
  have hsub : x ^ (α - 1) = x ^ α / x := rpow_sub_one hx0.ne' α
  rw [hpow, hsub]
  have h0 : 0 ≤ x ^ α := rpow_nonneg hx0.le α
  have h1 : x ^ α * (1 - 1 / x) ≤ x ^ α * (1 - 1 / x) ^ α := mul_le_mul_of_nonneg_left hge h0
  have h2 : x ^ α - x ^ α * (1 - 1 / x) = x ^ α / x := by field_simp; ring
  linarith

/-- For `y > 0`, `h ≥ 0` and `0 ≤ α ≤ 1`, `y^(α-1) - (y + h)^(α-1) ≤ (1 - α) h y^(α-2)`. -/
lemma rpow_pred_sub_rpow_pred_le (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {y h : ℝ} (hy : 0 < y)
    (hh : 0 ≤ h) : y ^ (α - 1) - (y + h) ^ (α - 1) ≤ (1 - α) * h * y ^ (α - 2) := by
  have hyh : 0 < y + h := by linarith
  have hs : -1 ≤ h / y := by
    have : 0 ≤ h / y := div_nonneg hh hy.le
    linarith
  have hb := rpow_one_add_le_one_add_mul_self hs (by linarith : (0 : ℝ) ≤ 1 - α) (by linarith)
  set a := y ^ (1 - α) with ha
  have ha0 : 0 < a := rpow_pos_of_pos hy _
  set c := a * ((1 - α) * (h / y)) with hc
  have hc0 : 0 ≤ c := mul_nonneg ha0.le (mul_nonneg (by linarith) (div_nonneg hh hy.le))
  have hyh' : y * (1 + h / y) = y + h := by field_simp
  have hup : (y + h) ^ (1 - α) ≤ a + c := by
    rw [← hyh', mul_rpow hy.le (by linarith)]
    calc y ^ (1 - α) * (1 + h / y) ^ (1 - α) ≤ a * (1 + (1 - α) * (h / y)) :=
          mul_le_mul_of_nonneg_left hb ha0.le
      _ = a + c := by rw [hc]; ring
  have hinv1 : (y + h) ^ (α - 1) = ((y + h) ^ (1 - α))⁻¹ := by
    rw [← rpow_neg hyh.le]; ring_nf
  have hinv2 : y ^ (α - 1) = a⁻¹ := by
    rw [ha, ← rpow_neg hy.le]; ring_nf
  have hpos : 0 < (y + h) ^ (1 - α) := rpow_pos_of_pos hyh _
  have hlow : (a + c)⁻¹ ≤ (y + h) ^ (α - 1) := by
    rw [hinv1]
    exact inv_anti₀ hpos hup
  have hy2 : y ^ (α - 2) = a⁻¹ / y := by
    rw [show α - 2 = (α - 1) - 1 by ring, rpow_sub_one hy.ne', hinv2]
  rw [hinv2, hy2]
  have key : a⁻¹ - (a + c)⁻¹ ≤ (1 - α) * h * (a⁻¹ / y) := by
    have e1 : a⁻¹ - (a + c)⁻¹ = c / (a * (a + c)) := by
      field_simp; ring
    have e2 : (1 - α) * h * (a⁻¹ / y) = c / (a * a) := by
      rw [hc]; field_simp
    rw [e1, e2]
    apply div_le_div_of_nonneg_left hc0 (by positivity)
    nlinarith
  linarith

/-- For `s ≥ 0`, `ω > 0` and `0 ≤ α ≤ 1`, `s^α e^{-ωs} ≤ ω^{-α}`. -/
lemma rpow_mul_exp_neg_le (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {s ω : ℝ} (hs : 0 ≤ s)
    (hω : 0 < ω) : s ^ α * exp (-(ω * s)) ≤ ω ^ (-α) := by
  have h1 : ω ^ α * s ^ α ≤ exp (ω * s) := by
    rw [← mul_rpow hω.le hs]
    exact rpow_le_exp_self hα0 hα1 (mul_nonneg hω.le hs)
  have hωα : 0 < ω ^ α := rpow_pos_of_pos hω α
  rw [rpow_neg hω.le, exp_neg]
  rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _), inv_mul_eq_div, le_div_iff₀ hωα]
  linarith

/-- The two-sided second-difference bound
`0 ≤ 2x^α - (x-1)^α - (x+1)^α ≤ 2 α (1 - α) (x - 1)^(α-2)` for `x > 1`. -/
lemma second_diff_rpow_le (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {x : ℝ} (hx : 1 < x) :
    0 ≤ (x ^ α - (x - 1) ^ α) - ((x + 1) ^ α - x ^ α) ∧
      (x ^ α - (x - 1) ^ α) - ((x + 1) ^ α - x ^ α) ≤ 2 * α * (1 - α) * (x - 1) ^ (α - 2) := by
  constructor
  · have h1 := mul_rpow_pred_le_rpow_sub hα0 hα1 hx.le
    have h2 := rpow_sub_rpow_pred_le hα0 hα1 (show 1 < x + 1 by linarith)
    rw [add_sub_cancel_right] at h2
    linarith
  · have h1 := rpow_sub_rpow_pred_le hα0 hα1 hx
    have h2 := mul_rpow_pred_le_rpow_sub hα0 hα1 (show 1 ≤ x + 1 by linarith)
    rw [add_sub_cancel_right] at h2
    have h3 := rpow_pred_sub_rpow_pred_le hα0 hα1 (show 0 < x - 1 by linarith)
      (show (0 : ℝ) ≤ 2 by norm_num)
    rw [show x - 1 + 2 = x + 1 by ring] at h3
    nlinarith

/-! ### AB1 weights on a uniform mesh -/

/-- On a uniform mesh `t_n = n τ`, the AB1 weight is `τ^α (x^α - (x - 1)^α)/Γ(α + 1)` with
`x = k - i`. -/
lemma ab1Weight_uniform {t : ℕ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (ht : ∀ n, t n = n * τ) {k i : ℕ}
    (hik : i < k) :
    ab1Weight α t k i = τ ^ α / Gamma (α + 1) * (((k : ℝ) - i) ^ α - ((k : ℝ) - i - 1) ^ α) := by
  have hx : (1 : ℝ) ≤ (k : ℝ) - i := by
    have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
    linarith
  simp only [ab1Weight, kernelInt, ht]
  push_cast
  rw [show (k : ℝ) * τ - i * τ = ((k : ℝ) - i) * τ by ring,
    show (k : ℝ) * τ - (i + 1) * τ = ((k : ℝ) - i - 1) * τ by ring,
    mul_rpow (by linarith) hτ, mul_rpow (by linarith) hτ]
  ring

/-- On a uniform mesh the AB1 weights depend only on `k - i`. -/
lemma ab1Weight_uniform_shift {t : ℕ → ℝ} {τ : ℝ} (ht : ∀ n, t n = n * τ) (k i : ℕ) :
    ab1Weight α t (k + 1) (i + 1) = ab1Weight α t k i := by
  simp only [ab1Weight, ht]
  push_cast
  ring_nf

/-- On a uniform mesh the AB1 weights `A_{k,i}`, `i < k`, are nonnegative, for every `k`. -/
lemma ab1Weight_uniform_nonneg (hα : 0 < α) {t : ℕ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (ht : ∀ n, t n = n * τ) {k i : ℕ} (hik : i < k) : 0 ≤ ab1Weight α t k i := by
  rw [ab1Weight_uniform hτ ht hik]
  have hx : (1 : ℝ) ≤ (k : ℝ) - i := by
    have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
    linarith
  apply mul_nonneg (div_nonneg (rpow_nonneg hτ _) (Gamma_add_one_pos hα).le)
  rw [sub_nonneg]
  exact rpow_le_rpow (by linarith) (by linarith) hα.le

/-- On a uniform mesh, `A_{k,i} ≤ τ K_α(t_k - t_{i+1})` for `i + 2 ≤ k`. -/
lemma ab1Weight_uniform_le_kernel (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (ht : ∀ n, t n = n * τ) {k i : ℕ} (hik : i + 2 ≤ k) :
    ab1Weight α t k i ≤ τ * kernel α (t k - t (i + 1)) := by
  have hx : (1 : ℝ) < (k : ℝ) - i := by
    have : (i : ℝ) + 2 ≤ k := by exact_mod_cast hik
    linarith
  rw [ab1Weight_uniform hτ.le ht (by omega)]
  have hb := rpow_sub_rpow_pred_le hα0.le hα1.le hx
  have hΓ : Gamma (α + 1) = α * Gamma α := Gamma_add_one hα0.ne'
  have hΓpos : 0 < Gamma α := Gamma_pos_of_pos hα0
  have harg : t k - t (i + 1) = ((k : ℝ) - i - 1) * τ := by rw [ht, ht]; push_cast; ring
  rw [harg, kernel, mul_rpow (by linarith) hτ.le, rpow_sub_one hτ.ne' α]
  have hτα : 0 ≤ τ ^ α := rpow_nonneg hτ.le α
  calc τ ^ α / Gamma (α + 1) * (((k : ℝ) - i) ^ α - ((k : ℝ) - i - 1) ^ α)
      ≤ τ ^ α / Gamma (α + 1) * (α * ((k : ℝ) - i - 1) ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left hb (div_nonneg hτα (Gamma_add_one_pos hα0).le)
    _ = τ * (((k : ℝ) - i - 1) ^ (α - 1) * (τ ^ α / τ) / Gamma α) := by
        rw [hΓ]; field_simp

/-- On a uniform mesh, `0 ≤ A_{k,i} - A_{k+1,i} ≤ 2(1 - α)/Γ(α) τ² (t_k - t_{i+1})^(α-2)` for
`i + 2 ≤ k`. -/
lemma ab1Weight_uniform_sub_le (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (ht : ∀ n, t n = n * τ) {k i : ℕ} (hik : i + 2 ≤ k) :
    0 ≤ ab1Weight α t k i - ab1Weight α t (k + 1) i ∧
      ab1Weight α t k i - ab1Weight α t (k + 1) i ≤
        2 * (1 - α) / Gamma α * τ ^ 2 * (t k - t (i + 1)) ^ (α - 2) := by
  have hx : (1 : ℝ) < (k : ℝ) - i := by
    have : (i : ℝ) + 2 ≤ k := by exact_mod_cast hik
    linarith
  rw [ab1Weight_uniform hτ.le ht (by omega), ab1Weight_uniform hτ.le ht (by omega)]
  push_cast
  rw [show (k : ℝ) + 1 - i = ((k : ℝ) - i) + 1 by ring,
    show (k : ℝ) - i + 1 - 1 = (k : ℝ) - i by ring]
  obtain ⟨hlo, hhi⟩ := second_diff_rpow_le hα0.le hα1.le hx
  have hΓ : Gamma (α + 1) = α * Gamma α := Gamma_add_one hα0.ne'
  have hΓpos : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hc : 0 ≤ τ ^ α / Gamma (α + 1) := div_nonneg (rpow_nonneg hτ.le α) (Gamma_add_one_pos hα0).le
  have hfac : τ ^ α / Gamma (α + 1) * (((k : ℝ) - i) ^ α - ((k : ℝ) - i - 1) ^ α) -
      τ ^ α / Gamma (α + 1) * (((k : ℝ) - i + 1) ^ α - ((k : ℝ) - i) ^ α) =
      τ ^ α / Gamma (α + 1) * ((((k : ℝ) - i) ^ α - ((k : ℝ) - i - 1) ^ α) -
        (((k : ℝ) - i + 1) ^ α - ((k : ℝ) - i) ^ α)) := by ring
  rw [hfac]
  refine ⟨mul_nonneg hc hlo, ?_⟩
  have harg : t k - t (i + 1) = ((k : ℝ) - i - 1) * τ := by rw [ht, ht]; push_cast; ring
  rw [harg, mul_rpow (by linarith) hτ.le]
  have hτ2 : τ ^ 2 * τ ^ (α - 2) = τ ^ α := by
    rw [← rpow_natCast, ← rpow_add hτ]; norm_num
  calc τ ^ α / Gamma (α + 1) * ((((k : ℝ) - i) ^ α - ((k : ℝ) - i - 1) ^ α) -
        (((k : ℝ) - i + 1) ^ α - ((k : ℝ) - i) ^ α))
      ≤ τ ^ α / Gamma (α + 1) * (2 * α * (1 - α) * ((k : ℝ) - i - 1) ^ (α - 2)) :=
        mul_le_mul_of_nonneg_left hhi hc
    _ = 2 * (1 - α) / Gamma α * (τ ^ 2 * τ ^ (α - 2)) * ((k : ℝ) - i - 1) ^ (α - 2) := by
        rw [hτ2, hΓ]; field_simp
    _ = 2 * (1 - α) / Gamma α * τ ^ 2 * (((k : ℝ) - i - 1) ^ (α - 2) * τ ^ (α - 2)) := by ring

/-- On a uniform mesh, `A_{k+1,0} ≤ τ t_{k+1}^{α-1}/Γ(α + 1)`. -/
lemma ab1Weight_uniform_zero_le (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (ht : ∀ n, t n = n * τ) (k : ℕ) :
    ab1Weight α t (k + 1) 0 ≤ τ * t (k + 1) ^ (α - 1) / Gamma (α + 1) := by
  rw [ab1Weight_uniform hτ.le ht (Nat.succ_pos k)]
  push_cast
  rw [sub_zero, add_sub_cancel_right]
  have hb := rpow_sub_rpow_pred_le_rpow hα1.le (show (1 : ℝ) ≤ (k : ℝ) + 1 by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith)
  rw [add_sub_cancel_right] at hb
  rw [ht, mul_rpow (by positivity) hτ.le, rpow_sub_one hτ.ne' α]
  push_cast
  have hc : 0 ≤ τ ^ α / Gamma (α + 1) :=
    div_nonneg (rpow_nonneg hτ.le α) (Gamma_add_one_pos hα0).le
  calc τ ^ α / Gamma (α + 1) * (((k : ℝ) + 1) ^ α - (k : ℝ) ^ α)
      ≤ τ ^ α / Gamma (α + 1) * (((k : ℝ) + 1) ^ (α - 1)) := mul_le_mul_of_nonneg_left hb hc
    _ = τ * (((k : ℝ) + 1) ^ (α - 1) * (τ ^ α / τ)) / Gamma (α + 1) := by
        field_simp

/-- On a uniform mesh, `∑_{i<p} τ t_{i+1}^{α-1} ≤ t_p^α/α`. -/
lemma sum_uniform_rpow_le (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (ht : ∀ n, t n = n * τ) (p : ℕ) :
    ∑ i ∈ Finset.range p, τ * t (i + 1) ^ (α - 1) ≤ t p ^ α / α := by
  have hterm : ∀ i ∈ Finset.range p, τ * t (i + 1) ^ (α - 1) ≤
      τ ^ α / α * (((i : ℝ) + 1) ^ α - (i : ℝ) ^ α) := by
    intro i _
    have hb := mul_rpow_pred_le_rpow_sub hα0.le hα1.le (show (1 : ℝ) ≤ (i : ℝ) + 1 by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith)
    rw [add_sub_cancel_right] at hb
    rw [ht, mul_rpow (by positivity) hτ.le, rpow_sub_one hτ.ne' α]
    push_cast
    have hτα : 0 < τ ^ α := rpow_pos_of_pos hτ α
    calc τ * (((i : ℝ) + 1) ^ (α - 1) * (τ ^ α / τ))
        = τ ^ α / α * (α * ((i : ℝ) + 1) ^ (α - 1)) := by
          field_simp
      _ ≤ τ ^ α / α * (((i : ℝ) + 1) ^ α - (i : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left hb (div_nonneg hτα.le hα0.le)
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.mul_sum]
  have htel := Finset.sum_range_sub (fun i : ℕ => ((i : ℝ)) ^ α) p
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_rpow hα0.ne', sub_zero] at htel
  rw [htel, ht, mul_rpow (Nat.cast_nonneg p) hτ.le]
  ring


/-! ### Discrete estimates on a uniform mesh -/

/-- `K_α` is nonincreasing on `(0, ∞)` for `α ≤ 1`. -/
lemma kernel_le_kernel_of_le (hα0 : 0 < α) (hα1 : α ≤ 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    kernel α b ≤ kernel α a :=
  div_le_div_of_nonneg_right (rpow_le_rpow_of_nonpos ha hab (by linarith))
    (Gamma_pos_of_pos hα0).le

/-- If `0 ≤ b ≤ c a` with `a > 0` and `e ≥ 0`, then `b^e a^{-e} ≤ c^e`. -/
lemma rpow_mul_rpow_neg_le {a b c e : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hbc : b ≤ c * a)
    (he : 0 ≤ e) : b ^ e * a ^ (-e) ≤ c ^ e := by
  have hc : 0 ≤ c := by
    by_contra h
    have : c * a < 0 := mul_neg_of_neg_of_pos (not_le.mp h) ha
    linarith
  calc b ^ e * a ^ (-e) ≤ (c * a) ^ e * a ^ (-e) :=
        mul_le_mul_of_nonneg_right (rpow_le_rpow hb hbc he) (rpow_nonneg ha.le _)
    _ = c ^ e := by
        rw [mul_rpow hc ha.le, mul_assoc, ← rpow_add ha, add_neg_cancel, rpow_zero, mul_one]

/-- On a mesh with nodes `t_n = n τ`, every step is `τ`. -/
lemma Mesh.h_of_uniform (m : Mesh T) {τ : ℝ} (hm : ∀ n, m.t n = n * τ) (i : ℕ) : m.h i = τ := by
  simp only [Mesh.h, hm]; push_cast; ring

/-- The exponentially weighted AB1 row sum with the singular weight `t_{i+1}^{α-1}` on a
uniform mesh: `t_{k+1}^{1-α} ∑_{i<k} A_{k,i} t_{i+1}^{α-1} e^{-ω(t_k - t_i)} ≤ C ω^{-α}`. -/
lemma uniform_exp_row_le (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T) {τ : ℝ} (hτ : 0 < τ)
    (hm : ∀ n, m.t n = n * τ) {k : ℕ} (hk : k ≤ m.N) {ω : ℝ} (hω : 0 < ω) :
    m.t (k + 1) ^ (1 - α) * ∑ i ∈ Finset.range k,
      ab1Weight α m.t k i * m.t (i + 1) ^ (α - 1) * exp (-(ω * (m.t k - m.t i))) ≤
      4 * (1 + 1 / Gamma (α + 1)) * ω ^ (-α) := by
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_add_one_pos hα0
  have hωα : 0 < ω ^ (-α) := rpow_pos_of_pos hω _
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    positivity
  set s := m.t k with hsdef
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hs : 0 < s := by rw [hsdef, hm]; positivity
  have hsk1 : m.t (k + 1) ≤ 4 * (s / 2) := by
    rw [hsdef, hm, hm]; push_cast; nlinarith
  have hsk1' : 0 ≤ m.t (k + 1) := by rw [hm]; positivity
  -- Each term is nonnegative.
  have hterm0 : ∀ i ∈ Finset.range k,
      0 ≤ ab1Weight α m.t k i * m.t (i + 1) ^ (α - 1) * exp (-(ω * (m.t k - m.t i))) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact mul_nonneg (mul_nonneg (ab1Weight_uniform_nonneg hα0 hτ.le hm hi')
      (rpow_nonneg (by rw [hm]; positivity) _)) (exp_pos _).le
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.div_le_self k 2)]
  -- Far part: `i < k/2`, where `t_k - t_{i+1} ≥ s/2`.
  have hfar : ∑ i ∈ Finset.range (k / 2),
      ab1Weight α m.t k i * m.t (i + 1) ^ (α - 1) * exp (-(ω * (m.t k - m.t i))) ≤
      (s / 2) ^ (α - 1) * ω ^ (-α) / Gamma (α + 1) := by
    have hstep : ∀ i ∈ Finset.range (k / 2),
        ab1Weight α m.t k i * m.t (i + 1) ^ (α - 1) * exp (-(ω * (m.t k - m.t i))) ≤
          kernel α (s / 2) * exp (-(ω * (s / 2))) * (τ * m.t (i + 1) ^ (α - 1)) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hik : i + 2 ≤ k := by omega
      have h2i : 2 * (i + 1) ≤ k := by omega
      have h2i' : (2 : ℝ) * ((i : ℝ) + 1) ≤ k := by exact_mod_cast h2i
      have hgap : s / 2 ≤ m.t k - m.t (i + 1) := by
        rw [hsdef, hm, hm]; push_cast; nlinarith
      have hgap' : s / 2 ≤ m.t k - m.t i := by
        rw [hsdef, hm, hm]; nlinarith
      have hw := ab1Weight_uniform_le_kernel hα0 hα1 hτ hm hik
      have hK := kernel_le_kernel_of_le hα0 hα1.le (by positivity : 0 < s / 2) hgap
      have hw' : ab1Weight α m.t k i ≤ τ * kernel α (s / 2) :=
        hw.trans (mul_le_mul_of_nonneg_left hK hτ.le)
      have he : exp (-(ω * (m.t k - m.t i))) ≤ exp (-(ω * (s / 2))) := by
        apply exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hgap' hω.le
        linarith
      have hp : 0 ≤ m.t (i + 1) ^ (α - 1) := rpow_nonneg (by rw [hm]; positivity) _
      have hw0 := ab1Weight_uniform_nonneg hα0 hτ.le hm (show i < k by omega)
      calc ab1Weight α m.t k i * m.t (i + 1) ^ (α - 1) * exp (-(ω * (m.t k - m.t i)))
          ≤ (τ * kernel α (s / 2)) * m.t (i + 1) ^ (α - 1) * exp (-(ω * (s / 2))) := by
            have hK0 : 0 ≤ τ * kernel α (s / 2) :=
              mul_nonneg hτ.le (kernel_nonneg hα0 (by positivity))
            exact mul_le_mul (mul_le_mul_of_nonneg_right hw' hp) he (exp_pos _).le
              (mul_nonneg hK0 hp)
        _ = kernel α (s / 2) * exp (-(ω * (s / 2))) * (τ * m.t (i + 1) ^ (α - 1)) := by ring
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [← Finset.mul_sum]
    have hsum := sum_uniform_rpow_le hα0 hα1 hτ hm (k / 2)
    have hkhalf : m.t (k / 2) ≤ s / 2 := by
      rw [hsdef, hm, hm]
      have : ((k / 2 : ℕ) : ℝ) * 2 ≤ k := by exact_mod_cast Nat.div_mul_le_self k 2
      nlinarith
    have hpow : m.t (k / 2) ^ α ≤ (s / 2) ^ α :=
      rpow_le_rpow (by rw [hm]; positivity) hkhalf hα0.le
    have hKe : 0 ≤ kernel α (s / 2) * exp (-(ω * (s / 2))) :=
      mul_nonneg (kernel_nonneg hα0 (by positivity)) (exp_pos _).le
    calc kernel α (s / 2) * exp (-(ω * (s / 2))) *
          ∑ i ∈ Finset.range (k / 2), τ * m.t (i + 1) ^ (α - 1)
        ≤ kernel α (s / 2) * exp (-(ω * (s / 2))) * ((s / 2) ^ α / α) :=
          mul_le_mul_of_nonneg_left (hsum.trans (div_le_div_of_nonneg_right hpow hα0.le)) hKe
      _ = (s / 2) ^ (α - 1) * ((s / 2) ^ α * exp (-(ω * (s / 2)))) / Gamma (α + 1) := by
          rw [kernel, Gamma_add_one hα0.ne']
          field_simp
      _ ≤ (s / 2) ^ (α - 1) * ω ^ (-α) / Gamma (α + 1) := by
          apply div_le_div_of_nonneg_right _ hΓ1.le
          exact mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_le hα0.le hα1.le (by positivity) hω)
            (rpow_nonneg (by positivity) _)
  -- Near part: `k/2 ≤ i < k`, where `t_{i+1} ≥ s/2`.
  have hnear : ∑ i ∈ Finset.Ico (k / 2) k,
      ab1Weight α m.t k i * m.t (i + 1) ^ (α - 1) * exp (-(ω * (m.t k - m.t i))) ≤
      (s / 2) ^ (α - 1) * ω ^ (-α) := by
    have hstep : ∀ i ∈ Finset.Ico (k / 2) k,
        ab1Weight α m.t k i * m.t (i + 1) ^ (α - 1) * exp (-(ω * (m.t k - m.t i))) ≤
          (s / 2) ^ (α - 1) * (ab1Weight α m.t k i * exp (-(ω * (m.t k - m.t i)))) := by
      intro i hi
      have hi' := Finset.mem_Ico.mp hi
      have h2i : k ≤ 2 * (i + 1) := by omega
      have h2i' : (k : ℝ) ≤ 2 * ((i : ℝ) + 1) := by exact_mod_cast h2i
      have hlow : s / 2 ≤ m.t (i + 1) := by
        rw [hsdef, hm, hm]; push_cast; nlinarith
      have hp := rpow_le_rpow_of_nonpos (by positivity : 0 < s / 2) hlow (by linarith : α - 1 ≤ 0)
      have hw0 := ab1Weight_uniform_nonneg hα0 hτ.le hm hi'.2
      calc ab1Weight α m.t k i * m.t (i + 1) ^ (α - 1) * exp (-(ω * (m.t k - m.t i)))
          ≤ ab1Weight α m.t k i * (s / 2) ^ (α - 1) * exp (-(ω * (m.t k - m.t i))) := by
            gcongr
        _ = (s / 2) ^ (α - 1) * (ab1Weight α m.t k i * exp (-(ω * (m.t k - m.t i)))) := by ring
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (by positivity) _)
    refine le_trans ?_ (m.sum_ab1Weight_exp_le hα0 hω hk)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
    · intro i hi _
      exact mul_nonneg (ab1Weight_uniform_nonneg hα0 hτ.le hm (Finset.mem_range.mp hi))
        (exp_pos _).le
  -- Combine, using `t_{k+1}^{1-α} (s/2)^{α-1} ≤ 4^{1-α} ≤ 4`.
  have hratio : m.t (k + 1) ^ (1 - α) * (s / 2) ^ (α - 1) ≤ 4 := by
    have h1 := rpow_mul_rpow_neg_le (by positivity : 0 < s / 2) hsk1' hsk1
      (by linarith : (0 : ℝ) ≤ 1 - α)
    rw [show -(1 - α) = α - 1 by ring] at h1
    refine h1.trans ?_
    calc (4 : ℝ) ^ (1 - α) ≤ 4 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := rpow_one 4
  have hsum : ∑ i ∈ Finset.range (k / 2),
        ab1Weight α m.t k i * m.t (i + 1) ^ (α - 1) * exp (-(ω * (m.t k - m.t i))) +
      ∑ i ∈ Finset.Ico (k / 2) k,
        ab1Weight α m.t k i * m.t (i + 1) ^ (α - 1) * exp (-(ω * (m.t k - m.t i))) ≤
      (s / 2) ^ (α - 1) * ((1 + 1 / Gamma (α + 1)) * ω ^ (-α)) := by
    have := add_le_add hfar hnear
    refine this.trans_eq ?_
    field_simp
    ring
  have hp1 : 0 ≤ m.t (k + 1) ^ (1 - α) := rpow_nonneg hsk1' _
  calc m.t (k + 1) ^ (1 - α) * (∑ i ∈ Finset.range (k / 2),
        ab1Weight α m.t k i * m.t (i + 1) ^ (α - 1) * exp (-(ω * (m.t k - m.t i))) +
      ∑ i ∈ Finset.Ico (k / 2) k,
        ab1Weight α m.t k i * m.t (i + 1) ^ (α - 1) * exp (-(ω * (m.t k - m.t i))))
      ≤ m.t (k + 1) ^ (1 - α) * ((s / 2) ^ (α - 1) * ((1 + 1 / Gamma (α + 1)) * ω ^ (-α))) :=
        mul_le_mul_of_nonneg_left hsum hp1
    _ = (m.t (k + 1) ^ (1 - α) * (s / 2) ^ (α - 1)) * ((1 + 1 / Gamma (α + 1)) * ω ^ (-α)) := by
        ring
    _ ≤ 4 * ((1 + 1 / Gamma (α + 1)) * ω ^ (-α)) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = 4 * (1 + 1 / Gamma (α + 1)) * ω ^ (-α) := by ring

/-- The AB1 values satisfy `U_k = u₀ + ∑_{i<k} A_{k,i} f(U_i, t_i)` for every `k`. -/
lemma ab1Seq_eq_sum (α : ℝ) (t : ℕ → ℝ) (f : E → ℝ → E) (u0 : E) (k : ℕ) :
    ab1Seq α t f u0 k =
      u0 + ∑ i ∈ Finset.range k, ab1Weight α t k i • f (ab1Seq α t f u0 i) (t i) := by
  cases k with
  | zero => simp [ab1Seq]
  | succ k => exact ab1Seq_succ α t f u0 k

/-- Summation by parts for AB1 on a uniform mesh:
`V_k = (A_{k+1,0}/τ) G_0 + ∑_{i<k} A_{k,i} H_i`, with `G_i = f(U_i, t_i)` and `H_i` the slopes
of `G`. -/
lemma uniform_ab1_slope_eq (m : Mesh T) {τ : ℝ} (hm : ∀ n, m.t n = n * τ) (f : E → ℝ → E)
    (u0 : E) (k : ℕ) :
    m.slope (ab1Seq α m.t f u0) k =
      (τ⁻¹ * ab1Weight α m.t (k + 1) 0) • f (ab1Seq α m.t f u0 0) (m.t 0) +
      ∑ i ∈ Finset.range k, ab1Weight α m.t k i •
        m.slope (fun j => f (ab1Seq α m.t f u0 j) (m.t j)) i := by
  have hU := ab1Seq_eq_sum α m.t f u0
  simp only [Mesh.slope, Mesh.h_of_uniform m hm]
  rw [hU (k + 1), hU k, Finset.sum_range_succ']
  simp only [ab1Weight_uniform_shift hm]
  have h1 : ∑ i ∈ Finset.range k, ab1Weight α m.t k i •
      (τ⁻¹ • (f (ab1Seq α m.t f u0 (i + 1)) (m.t (i + 1)) - f (ab1Seq α m.t f u0 i) (m.t i))) =
      τ⁻¹ • (∑ i ∈ Finset.range k, ab1Weight α m.t k i •
        f (ab1Seq α m.t f u0 (i + 1)) (m.t (i + 1)) -
        ∑ i ∈ Finset.range k, ab1Weight α m.t k i • f (ab1Seq α m.t f u0 i) (m.t i)) := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, smul_sub]
  rw [h1]
  module

/-- Summation by parts with the history split at `p ≤ k`: if
`V_k = c_{k+1} G_0 + ∑_{i<k} w_{k,i} H_i` with shift-invariant weights, then `V_{k+1} - V_k`
is the sum of the `G_0` term, the far history `∑_{i<p} (w_{k+1,i} - w_{k,i}) H_i`, the
boundary term `w_{k+1,p} H_p` and the near history `∑_{p≤i<k} w_{k,i} (H_{i+1} - H_i)`. -/
lemma slope_succ_sub_of_eq {V H : ℕ → E} {G0 : E} {w : ℕ → ℕ → ℝ} {c : ℕ → ℝ}
    (hshift : ∀ k i, w (k + 1) (i + 1) = w k i)
    (hV : ∀ k, V k = c (k + 1) • G0 + ∑ i ∈ Finset.range k, w k i • H i) {p k : ℕ}
    (hpk : p ≤ k) :
    V (k + 1) - V k = (c (k + 2) - c (k + 1)) • G0 +
      ∑ i ∈ Finset.range p, (w (k + 1) i - w k i) • H i + w (k + 1) p • H p +
      ∑ i ∈ Finset.Ico p k, w k i • (H (i + 1) - H i) := by
  rw [hV (k + 1), hV k]
  have h1 : ∑ i ∈ Finset.range (k + 1), w (k + 1) i • H i =
      ∑ i ∈ Finset.range p, w (k + 1) i • H i +
        (w (k + 1) p • H p + ∑ i ∈ Finset.Ico p k, w k i • H (i + 1)) := by
    rw [← Finset.sum_range_add_sum_Ico _ (show p ≤ k + 1 by omega),
      Finset.sum_eq_sum_Ico_succ_bot (show p < k + 1 by omega)]
    congr 2
    rw [← Finset.sum_Ico_add' (fun i => w (k + 1) i • H i) p k 1]
    exact Finset.sum_congr rfl fun i _ => by rw [hshift]
  have h2 : ∑ i ∈ Finset.range k, w k i • H i = ∑ i ∈ Finset.range p, w k i • H i +
      ∑ i ∈ Finset.Ico p k, w k i • H i := (Finset.sum_range_add_sum_Ico _ hpk).symm
  rw [h1, h2]
  simp only [sub_smul, smul_sub, Finset.sum_sub_distrib]
  abel

/-- **Step 1 of Theorem 6.1** (first differences), abstract form. On a uniform mesh, let
`V_k = (A_{k+1,0}/τ) G_0 + ∑_{i<k} A_{k,i} H_i` with `‖H_i‖ ≤ L (‖V_i‖ + 1)`. Then
`t_{k+1}^{1-α} ‖V_k‖ ≤ 2 e^{ωT} (‖G_0‖/Γ(α+1) + L T^{1-α} K_{α+1}(T))`, with
`ω = (8 L (1 + 1/Γ(α+1)) + 1)^{1/α}` independent of the mesh. The proof bounds the
exponentially weighted maximum `max_k e^{-ω t_{k+1}} t_{k+1}^{1-α} ‖V_k‖`. -/
lemma uniform_first_diff_bound (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T) {τ : ℝ} (hτ : 0 < τ)
    (hm : ∀ n, m.t n = n * τ) {V H : ℕ → E} {G0 : E} {L : ℝ} (hL : 0 ≤ L)
    (hV : ∀ k, V k = (τ⁻¹ * ab1Weight α m.t (k + 1) 0) • G0 +
      ∑ i ∈ Finset.range k, ab1Weight α m.t k i • H i)
    (hH : ∀ i < m.N, ‖H i‖ ≤ L * (‖V i‖ + 1)) :
    ∀ k < m.N, m.t (k + 1) ^ (1 - α) * ‖V k‖ ≤
      2 * exp ((2 * L * (4 * (1 + 1 / Gamma (α + 1))) + 1) ^ (1 / α) * T) *
        (‖G0‖ / Gamma (α + 1) + L * T ^ (1 - α) * kernelInt α T) := by
  set Cs := 4 * (1 + 1 / Gamma (α + 1)) with hCs
  set ω := (2 * L * Cs + 1) ^ (1 / α) with hωdef
  set A := ‖G0‖ / Gamma (α + 1) + L * T ^ (1 - α) * kernelInt α T with hA
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_add_one_pos hα0
  have hCs0 : 0 ≤ Cs := by positivity
  have hD : 0 < 2 * L * Cs + 1 := by positivity
  have hω : 0 < ω := rpow_pos_of_pos hD _
  have hωα : ω ^ (-α) = (2 * L * Cs + 1)⁻¹ := by
    rw [hωdef, ← rpow_mul hD.le, show 1 / α * -α = -1 by field_simp, rpow_neg_one]
  have hT0 : 0 ≤ T := m.T_nonneg
  have hA0 : 0 ≤ A := by
    have := kernelInt_nonneg hα0 hT0
    positivity
  have htpos : ∀ j, 0 < m.t (j + 1) := fun j => by rw [hm]; positivity
  -- The recursion `‖V_k‖ ≤ (A_{k+1,0}/τ) ‖G_0‖ + L ∑ A_{k,i} ‖V_i‖ + L K_{α+1}(t_k)`.
  have hrec : ∀ k < m.N, ‖V k‖ ≤ τ⁻¹ * ab1Weight α m.t (k + 1) 0 * ‖G0‖ +
      L * ∑ i ∈ Finset.range k, ab1Weight α m.t k i * ‖V i‖ + L * kernelInt α (m.t k) := by
    intro k hk
    rw [hV k]
    have hw0 : 0 ≤ τ⁻¹ * ab1Weight α m.t (k + 1) 0 :=
      mul_nonneg (inv_nonneg.mpr hτ.le) (ab1Weight_uniform_nonneg hα0 hτ.le hm (Nat.succ_pos k))
    have hsum : ‖∑ i ∈ Finset.range k, ab1Weight α m.t k i • H i‖ ≤
        ∑ i ∈ Finset.range k, ab1Weight α m.t k i * (L * (‖V i‖ + 1)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      have hwi := ab1Weight_uniform_nonneg hα0 hτ.le hm hi'
      rw [norm_smul, Real.norm_of_nonneg hwi]
      exact mul_le_mul_of_nonneg_left (hH i (by omega)) hwi
    have hsplit : ∑ i ∈ Finset.range k, ab1Weight α m.t k i * (L * (‖V i‖ + 1)) =
        L * ∑ i ∈ Finset.range k, ab1Weight α m.t k i * ‖V i‖ + L * kernelInt α (m.t k) := by
      rw [← m.sum_ab1Weight hα0 k, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    calc ‖(τ⁻¹ * ab1Weight α m.t (k + 1) 0) • G0 +
          ∑ i ∈ Finset.range k, ab1Weight α m.t k i • H i‖
        ≤ ‖(τ⁻¹ * ab1Weight α m.t (k + 1) 0) • G0‖ +
          ‖∑ i ∈ Finset.range k, ab1Weight α m.t k i • H i‖ := norm_add_le _ _
      _ ≤ τ⁻¹ * ab1Weight α m.t (k + 1) 0 * ‖G0‖ +
          ∑ i ∈ Finset.range k, ab1Weight α m.t k i * (L * (‖V i‖ + 1)) := by
          rw [norm_smul, Real.norm_of_nonneg hw0]
          exact add_le_add le_rfl hsum
      _ = _ := by rw [hsplit]; ring
  -- The exponentially weighted bound, by strong induction.
  have hmain : ∀ k < m.N, exp (-(ω * m.t (k + 1))) * (m.t (k + 1) ^ (1 - α) * ‖V k‖) ≤ 2 * A := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hr := hrec k hk
      have htk1 := htpos k
      have htk1T : m.t (k + 1) ≤ T := m.t_le_T (by omega)
      have hp1 : 0 ≤ m.t (k + 1) ^ (1 - α) := rpow_nonneg htk1.le _
      have hexp1 : exp (-(ω * m.t (k + 1))) ≤ 1 := by
        rw [exp_le_one_iff]; nlinarith
      have hexp0 : 0 ≤ exp (-(ω * m.t (k + 1))) := (exp_pos _).le
      -- The `G_0` term.
      have hterm1 : m.t (k + 1) ^ (1 - α) * (τ⁻¹ * ab1Weight α m.t (k + 1) 0 * ‖G0‖) ≤
          ‖G0‖ / Gamma (α + 1) := by
        have hw := ab1Weight_uniform_zero_le hα0 hα1 hτ hm k
        have hone : m.t (k + 1) ^ (1 - α) * m.t (k + 1) ^ (α - 1) = 1 := by
          rw [← rpow_add htk1, show 1 - α + (α - 1) = (0 : ℝ) by ring, rpow_zero]
        calc m.t (k + 1) ^ (1 - α) * (τ⁻¹ * ab1Weight α m.t (k + 1) 0 * ‖G0‖)
            ≤ m.t (k + 1) ^ (1 - α) *
                (τ⁻¹ * (τ * m.t (k + 1) ^ (α - 1) / Gamma (α + 1)) * ‖G0‖) := by
              gcongr
          _ = (m.t (k + 1) ^ (1 - α) * m.t (k + 1) ^ (α - 1)) * ‖G0‖ / Gamma (α + 1) := by
              field_simp
          _ = ‖G0‖ / Gamma (α + 1) := by rw [hone, one_mul]
      -- The constant part of `H`.
      have hterm3 : m.t (k + 1) ^ (1 - α) * (L * kernelInt α (m.t k)) ≤
          L * T ^ (1 - α) * kernelInt α T := by
        have h1 : m.t (k + 1) ^ (1 - α) ≤ T ^ (1 - α) :=
          rpow_le_rpow htk1.le htk1T (by linarith)
        have h2 : kernelInt α (m.t k) ≤ kernelInt α T :=
          kernelInt_le_kernelInt hα0 (m.t_nonneg (by omega)) (m.t_le_T (by omega))
        have h3 : 0 ≤ kernelInt α (m.t k) := kernelInt_nonneg hα0 (m.t_nonneg (by omega))
        calc m.t (k + 1) ^ (1 - α) * (L * kernelInt α (m.t k))
            = L * (m.t (k + 1) ^ (1 - α) * kernelInt α (m.t k)) := by ring
          _ ≤ L * (T ^ (1 - α) * kernelInt α T) := by
              apply mul_le_mul_of_nonneg_left _ hL
              exact mul_le_mul h1 h2 h3 (rpow_nonneg hT0 _)
          _ = L * T ^ (1 - α) * kernelInt α T := by ring
      -- The history, through the induction hypothesis and the row-sum estimate.
      have hterm2 : exp (-(ω * m.t (k + 1))) *
          (m.t (k + 1) ^ (1 - α) * (L * ∑ i ∈ Finset.range k, ab1Weight α m.t k i * ‖V i‖)) ≤
            A := by
        have hVi : ∀ i ∈ Finset.range k, ab1Weight α m.t k i * ‖V i‖ ≤
            2 * A * (ab1Weight α m.t k i * m.t (i + 1) ^ (α - 1) *
              exp (-(ω * (m.t k - m.t i)))) * exp (ω * m.t (k + 1)) := by
          intro i hi
          have hi' := Finset.mem_range.mp hi
          have hih := ih i hi' (by omega)
          have hti := htpos i
          have hwi := ab1Weight_uniform_nonneg hα0 hτ.le hm hi'
          have hone : m.t (i + 1) ^ (α - 1) * m.t (i + 1) ^ (1 - α) = 1 := by
            rw [← rpow_add hti, show α - 1 + (1 - α) = (0 : ℝ) by ring, rpow_zero]
          have hVi' : ‖V i‖ ≤ m.t (i + 1) ^ (α - 1) * (2 * A * exp (ω * m.t (i + 1))) := by
            have h1 : m.t (i + 1) ^ (1 - α) * ‖V i‖ ≤ 2 * A * exp (ω * m.t (i + 1)) := by
              have := mul_le_mul_of_nonneg_left hih (exp_pos (ω * m.t (i + 1))).le
              rwa [← mul_assoc, ← exp_add, show ω * m.t (i + 1) + -(ω * m.t (i + 1)) = 0 by ring,
                exp_zero, one_mul, mul_comm (exp _)] at this
            calc ‖V i‖ = m.t (i + 1) ^ (α - 1) * (m.t (i + 1) ^ (1 - α) * ‖V i‖) := by
                  rw [← mul_assoc, hone, one_mul]
              _ ≤ m.t (i + 1) ^ (α - 1) * (2 * A * exp (ω * m.t (i + 1))) :=
                  mul_le_mul_of_nonneg_left h1 (rpow_nonneg hti.le _)
          have hexpeq : exp (ω * m.t (i + 1)) =
              exp (-(ω * (m.t k - m.t i))) * exp (ω * m.t (k + 1)) := by
            rw [← exp_add]; congr 1; rw [hm, hm, hm, hm]; push_cast; ring
          calc ab1Weight α m.t k i * ‖V i‖
              ≤ ab1Weight α m.t k i * (m.t (i + 1) ^ (α - 1) * (2 * A * exp (ω * m.t (i + 1)))) :=
                mul_le_mul_of_nonneg_left hVi' hwi
            _ = 2 * A * (ab1Weight α m.t k i * m.t (i + 1) ^ (α - 1) *
                exp (-(ω * (m.t k - m.t i)))) * exp (ω * m.t (k + 1)) := by
                rw [hexpeq]; ring
        have hsum := Finset.sum_le_sum hVi
        rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum
        have hrow := uniform_exp_row_le hα0 hα1 m hτ hm (show k ≤ m.N by omega) hω
        rw [← hCs, hωα] at hrow
        have hexpk : exp (-(ω * m.t (k + 1))) * exp (ω * m.t (k + 1)) = 1 := by
          rw [← exp_add]; simp
        calc exp (-(ω * m.t (k + 1))) *
              (m.t (k + 1) ^ (1 - α) * (L * ∑ i ∈ Finset.range k, ab1Weight α m.t k i * ‖V i‖))
            ≤ exp (-(ω * m.t (k + 1))) * (m.t (k + 1) ^ (1 - α) * (L * (2 * A *
                (∑ i ∈ Finset.range k, ab1Weight α m.t k i * m.t (i + 1) ^ (α - 1) *
                  exp (-(ω * (m.t k - m.t i)))) * exp (ω * m.t (k + 1))))) := by
              gcongr
          _ = 2 * A * L * (m.t (k + 1) ^ (1 - α) *
                ∑ i ∈ Finset.range k, ab1Weight α m.t k i * m.t (i + 1) ^ (α - 1) *
                  exp (-(ω * (m.t k - m.t i)))) *
                (exp (-(ω * m.t (k + 1))) * exp (ω * m.t (k + 1))) := by ring
          _ ≤ 2 * A * L * (Cs * (2 * L * Cs + 1)⁻¹) * 1 := by
              rw [hexpk]
              gcongr
          _ ≤ A := by
              have hfrac : 2 * L * (Cs * (2 * L * Cs + 1)⁻¹) ≤ 1 := by
                rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_one hD]
                linarith
              nlinarith
      -- Combine the three terms.
      calc exp (-(ω * m.t (k + 1))) * (m.t (k + 1) ^ (1 - α) * ‖V k‖)
          ≤ exp (-(ω * m.t (k + 1))) * (m.t (k + 1) ^ (1 - α) *
              (τ⁻¹ * ab1Weight α m.t (k + 1) 0 * ‖G0‖ +
                L * ∑ i ∈ Finset.range k, ab1Weight α m.t k i * ‖V i‖ +
                L * kernelInt α (m.t k))) := by gcongr
        _ = exp (-(ω * m.t (k + 1))) * (m.t (k + 1) ^ (1 - α) *
              (τ⁻¹ * ab1Weight α m.t (k + 1) 0 * ‖G0‖) +
              m.t (k + 1) ^ (1 - α) * (L * kernelInt α (m.t k))) +
            exp (-(ω * m.t (k + 1))) * (m.t (k + 1) ^ (1 - α) *
              (L * ∑ i ∈ Finset.range k, ab1Weight α m.t k i * ‖V i‖)) := by ring
        _ ≤ 1 * A + A := by
            have h13 : m.t (k + 1) ^ (1 - α) * (τ⁻¹ * ab1Weight α m.t (k + 1) 0 * ‖G0‖) +
                m.t (k + 1) ^ (1 - α) * (L * kernelInt α (m.t k)) ≤ A := by
              rw [hA]; exact add_le_add hterm1 hterm3
            have h13' : 0 ≤ m.t (k + 1) ^ (1 - α) * (τ⁻¹ * ab1Weight α m.t (k + 1) 0 * ‖G0‖) +
                m.t (k + 1) ^ (1 - α) * (L * kernelInt α (m.t k)) := by
              have hw := ab1Weight_uniform_nonneg hα0 hτ.le hm (Nat.succ_pos k)
              have hK := kernelInt_nonneg hα0 (m.t_nonneg (show k ≤ m.N by omega))
              have hτi : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ.le
              positivity
            exact add_le_add (mul_le_mul hexp1 h13 h13' zero_le_one) hterm2
        _ = 2 * A := by ring
  intro k hk
  have h := hmain k hk
  have htk1T : m.t (k + 1) ≤ T := m.t_le_T (by omega)
  have hexpk : exp (ω * m.t (k + 1)) * exp (-(ω * m.t (k + 1))) = 1 := by
    rw [← exp_add]; simp
  calc m.t (k + 1) ^ (1 - α) * ‖V k‖
      = exp (ω * m.t (k + 1)) * (exp (-(ω * m.t (k + 1))) * (m.t (k + 1) ^ (1 - α) * ‖V k‖)) := by
        rw [← mul_assoc, hexpk, one_mul]
    _ ≤ exp (ω * T) * (2 * A) := by
        apply mul_le_mul (exp_le_exp.mpr (by nlinarith)) h
          (mul_nonneg (exp_pos _).le (mul_nonneg (rpow_nonneg (htpos k).le _) (norm_nonneg _)))
          (exp_pos _).le
    _ = 2 * exp (ω * T) * A := by ring

/-- The `G_0` term of the split identity on a uniform mesh, for `n ≥ 1`:
`‖((A_{n+2,0} - A_{n+1,0})/τ²) G_0‖ ≤ 2(1 - α)/Γ(α) t_n^{α-2} ‖G_0‖`. -/
lemma uniform_first_term_le (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T) {τ : ℝ} (hτ : 0 < τ)
    (hm : ∀ n, m.t n = n * τ) (G0 : E) {n : ℕ} (hn : 1 ≤ n) :
    ‖τ⁻¹ • ((τ⁻¹ * ab1Weight α m.t (n + 2) 0 - τ⁻¹ * ab1Weight α m.t (n + 1) 0) • G0)‖ ≤
      2 * (1 - α) / Gamma α * m.t n ^ (α - 2) * ‖G0‖ := by
  obtain ⟨hlo, hhi⟩ := ab1Weight_uniform_sub_le hα0 hα1 hτ hm (show 0 + 2 ≤ n + 1 by omega)
  have hgap1 : m.t (n + 1) - m.t (0 + 1) = m.t n := by rw [hm, hm, hm]; push_cast; ring
  rw [hgap1] at hhi
  have hτi : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ.le
  have hcoef : |τ⁻¹ * ab1Weight α m.t (n + 2) 0 - τ⁻¹ * ab1Weight α m.t (n + 1) 0| ≤
      τ * (2 * (1 - α) / Gamma α * m.t n ^ (α - 2)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hτi, abs_sub_comm, abs_of_nonneg hlo]
    calc τ⁻¹ * (ab1Weight α m.t (n + 1) 0 - ab1Weight α m.t (n + 1 + 1) 0)
        ≤ τ⁻¹ * (2 * (1 - α) / Gamma α * τ ^ 2 * m.t n ^ (α - 2)) :=
          mul_le_mul_of_nonneg_left hhi hτi
      _ = τ * (2 * (1 - α) / Gamma α * m.t n ^ (α - 2)) := by field_simp
  rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hτi]
  have hC0 : 0 ≤ 2 * (1 - α) / Gamma α * m.t n ^ (α - 2) :=
    mul_nonneg (div_nonneg (by linarith) (Gamma_pos_of_pos hα0).le)
      (rpow_nonneg (by rw [hm]; positivity) _)
  calc τ⁻¹ * |τ⁻¹ * ab1Weight α m.t (n + 2) 0 - τ⁻¹ * ab1Weight α m.t (n + 1) 0| * ‖G0‖
      ≤ τ⁻¹ * (τ * (2 * (1 - α) / Gamma α * m.t n ^ (α - 2))) * ‖G0‖ := by
        gcongr
    _ = 2 * (1 - α) / Gamma α * m.t n ^ (α - 2) * ‖G0‖ := by field_simp

/-- The far history of the split identity on a uniform mesh: if `p + 1 ≤ n`,
`‖H_i‖ ≤ C_H t_{i+1}^{α-1}` and `0 < a ≤ t_n - t_p`, then
`‖τ⁻¹ ∑_{i<p} (A_{n+1,i} - A_{n,i}) H_i‖ ≤ 2(1 - α)/Γ(α) C_H a^{α-2} t_p^α/α`. -/
lemma uniform_far_history_le (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T) {τ : ℝ} (hτ : 0 < τ)
    (hm : ∀ n, m.t n = n * τ) {H : ℕ → E} {CH : ℝ} (hCH : 0 ≤ CH)
    (hHb : ∀ i < m.N, ‖H i‖ ≤ CH * m.t (i + 1) ^ (α - 1)) {n p : ℕ} (hpn : p + 1 ≤ n)
    (hnN : n < m.N) {a : ℝ} (ha : 0 < a) (hgap : a ≤ m.t n - m.t p) :
    ‖τ⁻¹ • ∑ i ∈ Finset.range p, (ab1Weight α m.t (n + 1) i - ab1Weight α m.t n i) • H i‖ ≤
      2 * (1 - α) / Gamma α * CH * a ^ (α - 2) * (m.t p ^ α / α) := by
  set Cα := 2 * (1 - α) / Gamma α with hCα
  have hCα0 : 0 ≤ Cα := div_nonneg (by linarith) (Gamma_pos_of_pos hα0).le
  have hτi : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ.le
  have hterm : ∀ i ∈ Finset.range p,
      ‖(ab1Weight α m.t (n + 1) i - ab1Weight α m.t n i) • H i‖ ≤
        Cα * CH * a ^ (α - 2) * τ * (τ * m.t (i + 1) ^ (α - 1)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    obtain ⟨hlo, hhi⟩ := ab1Weight_uniform_sub_le hα0 hα1 hτ hm (show i + 2 ≤ n by omega)
    have hgapi : a ≤ m.t n - m.t (i + 1) := by
      have : m.t (i + 1) ≤ m.t p := by rw [hm, hm]; gcongr; exact_mod_cast hi'
      linarith
    have hpow := rpow_le_rpow_of_nonpos ha hgapi (show α - 2 ≤ 0 by linarith)
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hlo]
    calc (ab1Weight α m.t n i - ab1Weight α m.t (n + 1) i) * ‖H i‖
        ≤ (Cα * τ ^ 2 * a ^ (α - 2)) * (CH * m.t (i + 1) ^ (α - 1)) := by
          apply mul_le_mul _ (hHb i (by omega)) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hCα0 (sq_nonneg _)) (rpow_nonneg ha.le _))
          exact hhi.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hCα0 (sq_nonneg _)))
      _ = Cα * CH * a ^ (α - 2) * τ * (τ * m.t (i + 1) ^ (α - 1)) := by ring
  have hsum := sum_uniform_rpow_le hα0 hα1 hτ hm p
  have hK0 : 0 ≤ Cα * CH * a ^ (α - 2) := mul_nonneg (mul_nonneg hCα0 hCH) (rpow_nonneg ha.le _)
  rw [norm_smul, Real.norm_of_nonneg hτi]
  calc τ⁻¹ * ‖∑ i ∈ Finset.range p, (ab1Weight α m.t (n + 1) i - ab1Weight α m.t n i) • H i‖
      ≤ τ⁻¹ * ∑ i ∈ Finset.range p, Cα * CH * a ^ (α - 2) * τ * (τ * m.t (i + 1) ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) hτi
    _ = Cα * CH * a ^ (α - 2) * ∑ i ∈ Finset.range p, τ * m.t (i + 1) ^ (α - 1) := by
        rw [← Finset.mul_sum]; field_simp
    _ ≤ Cα * CH * a ^ (α - 2) * (m.t p ^ α / α) := mul_le_mul_of_nonneg_left hsum hK0

/-- The boundary term of the split identity on a uniform mesh: for `p + 2 ≤ n + 1`,
`‖τ⁻¹ A_{n+1,p} H_p‖ ≤ K_α(t_{n+1} - t_{p+1}) ‖H_p‖`. -/
lemma uniform_boundary_term_le (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T) {τ : ℝ} (hτ : 0 < τ)
    (hm : ∀ n, m.t n = n * τ) (H : ℕ → E) {n p : ℕ} (hpn : p + 2 ≤ n + 1) :
    ‖τ⁻¹ • (ab1Weight α m.t (n + 1) p • H p)‖ ≤
      kernel α (m.t (n + 1) - m.t (p + 1)) * ‖H p‖ := by
  have hw := ab1Weight_uniform_le_kernel hα0 hα1 hτ hm hpn
  have hw0 := ab1Weight_uniform_nonneg hα0 hτ.le hm (show p < n + 1 by omega)
  have hτi : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ.le
  rw [smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hτi hw0)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc τ⁻¹ * ab1Weight α m.t (n + 1) p ≤ τ⁻¹ * (τ * kernel α (m.t (n + 1) - m.t (p + 1))) :=
        mul_le_mul_of_nonneg_left hw hτi
    _ = kernel α (m.t (n + 1) - m.t (p + 1)) := by field_simp

/-- The near history of the split identity: if `‖(H_{i+1} - H_i)/τ‖ ≤ B` for `p ≤ i < n`,
then `‖τ⁻¹ ∑_{p≤i<n} A_{n,i} (H_{i+1} - H_i)‖ ≤ B K_{α+1}(t_n - t_p)`. -/
lemma uniform_near_history_le (hα0 : 0 < α) (m : Mesh T) {τ : ℝ} (hτ : 0 < τ)
    (hm : ∀ n, m.t n = n * τ) {H : ℕ → E} {B : ℝ} {n p : ℕ} (hpn : p ≤ n)
    (hB : ∀ i ∈ Finset.Ico p n, ‖τ⁻¹ • (H (i + 1) - H i)‖ ≤ B) :
    ‖τ⁻¹ • ∑ i ∈ Finset.Ico p n, ab1Weight α m.t n i • (H (i + 1) - H i)‖ ≤
      B * kernelInt α (m.t n - m.t p) := by
  have hdτ : τ⁻¹ • ∑ i ∈ Finset.Ico p n, ab1Weight α m.t n i • (H (i + 1) - H i) =
      ∑ i ∈ Finset.Ico p n, ab1Weight α m.t n i • (τ⁻¹ • (H (i + 1) - H i)) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have hterm : ∀ i ∈ Finset.Ico p n,
      ‖ab1Weight α m.t n i • (τ⁻¹ • (H (i + 1) - H i))‖ ≤ ab1Weight α m.t n i * B := by
    intro i hi
    have hw0 := ab1Weight_uniform_nonneg hα0 hτ.le hm (Finset.mem_Ico.mp hi).2
    rw [norm_smul, Real.norm_of_nonneg hw0]
    exact mul_le_mul_of_nonneg_left (hB i hi) hw0
  rw [hdτ]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
  rw [← Finset.sum_mul, m.sum_ab1Weight_Ico hα0 hpn]
  ring

/-- One step of the induction in Step 2 of Theorem 6.1, for `n + 1 ≥ 2M` with `M ≥ 4`: the
history is split at `p = n + 1 - q`, `q = ⌊(n + 1)/M⌋`. If the weighted second differences
before `n` are at most `X`, then the one at `n` is at most an explicit constant plus
`16 L K_{α+1}(T/M) X`. -/
lemma uniform_second_diff_step (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T) {τ : ℝ} (hτ : 0 < τ)
    (hm : ∀ n, m.t n = n * τ) {V H : ℕ → E} {G0 : E} {L CH CJ B0 X : ℝ} (hL : 0 ≤ L)
    (hCH : 0 ≤ CH) (hCJ : 0 ≤ CJ) (hX0 : 0 ≤ X) (hG0 : ‖G0‖ ≤ B0)
    (hV : ∀ k, V k = (τ⁻¹ * ab1Weight α m.t (k + 1) 0) • G0 +
      ∑ i ∈ Finset.range k, ab1Weight α m.t k i • H i)
    (hHb : ∀ i < m.N, ‖H i‖ ≤ CH * m.t (i + 1) ^ (α - 1))
    (hJ : ∀ i, i + 1 < m.N → ‖τ⁻¹ • (H (i + 1) - H i)‖ ≤
      L * ‖τ⁻¹ • (V (i + 1) - V i)‖ + CJ * m.t (i + 1) ^ (2 * α - 2))
    {M n : ℕ} (hM : 4 ≤ M) (hbig : 2 * M ≤ n + 1) (hn : n + 1 < m.N)
    (ih : ∀ i < n, i + 1 < m.N → m.t (i + 2) ^ (2 - α) * ‖τ⁻¹ • (V (i + 1) - V i)‖ ≤ X) :
    m.t (n + 2) ^ (2 - α) * ‖τ⁻¹ • (V (n + 1) - V n)‖ ≤
      2 * (1 - α) / Gamma α * 4 ^ (2 - α) * B0 +
      2 * (1 - α) / Gamma α * CH * (8 * (M : ℝ)) ^ (2 - α) * (T ^ α / α) +
      (8 * (M : ℝ)) ^ (1 - α) * 4 ^ (1 - α) * T ^ α * CH / Gamma α +
      CJ * 4 ^ (2 - 2 * α) * T ^ α * (T ^ α / Gamma (α + 1)) +
      16 * L * kernelInt α (T / M) * X := by
  set Cα := 2 * (1 - α) / Gamma α with hCα
  have hCα0 : 0 ≤ Cα := div_nonneg (by linarith) (Gamma_pos_of_pos hα0).le
  have hT : 0 ≤ T := m.T_nonneg
  have htpos : ∀ j, 0 < m.t (j + 1) := fun j => by rw [hm]; positivity
  have ht0 : ∀ j, 0 ≤ m.t j := fun j => by rw [hm]; positivity
  set s := m.t (n + 1) with hsdef
  have hs : 0 < s := htpos n
  have hsT : s ≤ T := m.t_le_T (by omega)
  have ht2 : 0 < m.t (n + 2) := htpos (n + 1)
  have ht2T : m.t (n + 2) ≤ T := m.t_le_T (by omega)
  have hsτ : s = ((n : ℝ) + 1) * τ := by rw [hsdef, hm]; push_cast; ring
  have ht2s : m.t (n + 2) ≤ 2 * s := by
    rw [hsτ, hm]; push_cast
    have : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hWt0 : 0 ≤ m.t (n + 2) ^ (2 - α) := rpow_nonneg ht2.le _
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM4R : (4 : ℝ) ≤ M := by exact_mod_cast hM
  -- Index facts.
  obtain ⟨q, hqdef⟩ : ∃ q, q = (n + 1) / M := ⟨_, rfl⟩
  have hq2 : 2 ≤ q := by
    rw [hqdef, Nat.le_div_iff_mul_le (by omega)]
    linarith
  have hqM : q * M ≤ n + 1 := hqdef ▸ Nat.div_mul_le_self (n + 1) M
  have hqM' : n + 1 < q * M + M := hqdef ▸ Nat.lt_div_mul_add (by omega)
  have h2q : 2 * q ≤ n + 1 := le_trans (Nat.mul_le_mul_left q (by omega : 2 ≤ M) |>.trans_eq'
    (by ring)) hqM
  obtain ⟨p, hpdef⟩ : ∃ p, p = n + 1 - q := ⟨_, rfl⟩
  have hpn : p + 1 ≤ n := by omega
  have h2p : n + 1 ≤ 2 * p := by omega
  have hn1 : 1 ≤ n := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hqMR : (q : ℝ) * M ≤ n + 1 := by exact_mod_cast hqM
  have hqMR' : (n : ℝ) + 1 < q * M + M := by exact_mod_cast hqM'
  have hpR : (p : ℝ) = n + 1 - q := by
    rw [hpdef, Nat.cast_sub (by omega)]; push_cast; ring
  have h2pR : (n : ℝ) + 1 ≤ 2 * p := by exact_mod_cast h2p
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  -- Time facts.
  have hgapq : m.t n - m.t p = ((q : ℝ) - 1) * τ := by rw [hm, hm, hpR]; ring
  have hgapq' : m.t (n + 1) - m.t (p + 1) = ((q : ℝ) - 1) * τ := by
    rw [hm, hm]; push_cast; rw [hpR]; ring
  have hNq : (n : ℝ) + 1 ≤ 4 * M * ((q : ℝ) - 1) := by
    have h35 : 0 ≤ (M : ℝ) * (3 * q - 5) := mul_nonneg hMpos.le (by linarith)
    linarith
  have hql : s / (4 * M) ≤ ((q : ℝ) - 1) * τ := by
    rw [hsτ, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hNq hτ.le
    linarith
  have hqu : ((q : ℝ) - 1) * τ ≤ T / M := by
    rw [le_div_iff₀ hMpos]
    have h1 : ((q : ℝ) - 1) * M ≤ (n : ℝ) + 1 := by linarith
    have h2 : ((q : ℝ) - 1) * τ * M ≤ s := by
      rw [hsτ]
      have := mul_le_mul_of_nonneg_right h1 hτ.le
      linarith
    linarith
  have hqs : ((q : ℝ) - 1) * τ ≤ s := by
    rw [hsτ]
    have h1 : (q : ℝ) - 1 ≤ (n : ℝ) + 1 := by
      have : (q : ℝ) * 1 ≤ q * M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    exact mul_le_mul_of_nonneg_right h1 hτ.le
  have hpl : s / 2 ≤ m.t p := by
    rw [hsτ, hm]
    have := mul_le_mul_of_nonneg_right h2pR hτ.le
    linarith
  have hp1l : s / 2 ≤ m.t (p + 1) := hpl.trans (m.t_le_t (Nat.le_succ p) (by omega))
  have hp2l : s / 2 ≤ m.t (p + 2) := hp1l.trans (m.t_le_t (Nat.le_succ _) (by omega))
  have hnl : s / 2 ≤ m.t n := by
    rw [hsτ, hm]
    have := mul_le_mul_of_nonneg_right hn1R hτ.le
    linarith
  have hpT : m.t p ≤ T := m.t_le_T (by omega)
  have hs2 : 0 < s / 2 := by positivity
  have hs4M : 0 < s / (4 * M) := by positivity
  -- Ratio bounds for the weight `t_{n+2}^{2-α}`.
  have h4 : m.t (n + 2) ≤ 4 * (s / 2) := by linarith
  have h8 : m.t (n + 2) ≤ 8 * (M : ℝ) * (s / (4 * M)) := by
    rw [show 8 * (M : ℝ) * (s / (4 * M)) = 2 * s by field_simp; ring]; exact ht2s
  have hR1 : m.t (n + 2) ^ (2 - α) * (s / 2) ^ (α - 2) ≤ 4 ^ (2 - α) := by
    have := rpow_mul_rpow_neg_le hs2 ht2.le h4 (show (0 : ℝ) ≤ 2 - α by linarith)
    rwa [show -(2 - α) = α - 2 by ring] at this
  have hR2 : m.t (n + 2) ^ (2 - α) * (s / (4 * M)) ^ (α - 2) ≤ (8 * (M : ℝ)) ^ (2 - α) := by
    have := rpow_mul_rpow_neg_le hs4M ht2.le h8 (show (0 : ℝ) ≤ 2 - α by linarith)
    rwa [show -(2 - α) = α - 2 by ring] at this
  have hR3 : m.t (n + 2) ^ (1 - α) * (s / (4 * M)) ^ (α - 1) ≤ (8 * (M : ℝ)) ^ (1 - α) := by
    have := rpow_mul_rpow_neg_le hs4M ht2.le h8 (show (0 : ℝ) ≤ 1 - α by linarith)
    rwa [show -(1 - α) = α - 1 by ring] at this
  have hR4 : m.t (n + 2) ^ (1 - α) * (s / 2) ^ (α - 1) ≤ 4 ^ (1 - α) := by
    have := rpow_mul_rpow_neg_le hs2 ht2.le h4 (show (0 : ℝ) ≤ 1 - α by linarith)
    rwa [show -(1 - α) = α - 1 by ring] at this
  have hR5 : m.t (n + 2) ^ (2 - 2 * α) * (s / 2) ^ (2 * α - 2) ≤ 4 ^ (2 - 2 * α) := by
    have := rpow_mul_rpow_neg_le hs2 ht2.le h4 (show (0 : ℝ) ≤ 2 - 2 * α by linarith)
    rwa [show -(2 - 2 * α) = 2 * α - 2 by ring] at this
  have hTα : m.t (n + 2) ^ α ≤ T ^ α := rpow_le_rpow ht2.le ht2T hα0.le
  have hsα : s ^ α ≤ T ^ α := rpow_le_rpow hs.le hsT hα0.le
  -- The split identity and the four pieces.
  have hsplit := slope_succ_sub_of_eq (V := V) (H := H) (G0 := G0) (w := ab1Weight α m.t)
    (c := fun j => τ⁻¹ * ab1Weight α m.t j 0) (ab1Weight_uniform_shift hm) hV
    (show p ≤ n by omega)
  have hA := uniform_first_term_le hα0 hα1 m hτ hm G0 hn1
  have hB := uniform_far_history_le hα0 hα1 m hτ hm hCH hHb hpn (by omega) hs4M
    (hgapq ▸ hql)
  have hC := uniform_boundary_term_le hα0 hα1 m hτ hm H (show p + 2 ≤ n + 1 by omega)
  have hBnear : ∀ i ∈ Finset.Ico p n, ‖τ⁻¹ • (H (i + 1) - H i)‖ ≤
      L * X * (s / 2) ^ (α - 2) + CJ * (s / 2) ^ (2 * α - 2) := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have hJi := hJ i (by omega)
    have hih := ih i hi'.2 (by omega)
    have hti2 : s / 2 ≤ m.t (i + 2) := hp2l.trans (m.t_le_t (by omega) (by omega))
    have hti1 : s / 2 ≤ m.t (i + 1) := hp1l.trans (m.t_le_t (by omega) (by omega))
    have hti2pos : 0 < m.t (i + 2) := htpos (i + 1)
    have hWi : ‖τ⁻¹ • (V (i + 1) - V i)‖ ≤ X * (s / 2) ^ (α - 2) := by
      have hone : m.t (i + 2) ^ (α - 2) * m.t (i + 2) ^ (2 - α) = 1 := by
        rw [← rpow_add hti2pos, show α - 2 + (2 - α) = (0 : ℝ) by ring, rpow_zero]
      calc ‖τ⁻¹ • (V (i + 1) - V i)‖
          = m.t (i + 2) ^ (α - 2) * (m.t (i + 2) ^ (2 - α) * ‖τ⁻¹ • (V (i + 1) - V i)‖) := by
            rw [← mul_assoc, hone, one_mul]
        _ ≤ (s / 2) ^ (α - 2) * X := by
            apply mul_le_mul (rpow_le_rpow_of_nonpos hs2 hti2 (by linarith)) hih
              (mul_nonneg (rpow_nonneg hti2pos.le _) (norm_nonneg _))
              (rpow_nonneg hs2.le _)
        _ = X * (s / 2) ^ (α - 2) := by ring
    have hpow := rpow_le_rpow_of_nonpos hs2 hti1 (show 2 * α - 2 ≤ 0 by linarith)
    calc ‖τ⁻¹ • (H (i + 1) - H i)‖
        ≤ L * ‖τ⁻¹ • (V (i + 1) - V i)‖ + CJ * m.t (i + 1) ^ (2 * α - 2) := hJi
      _ ≤ L * (X * (s / 2) ^ (α - 2)) + CJ * (s / 2) ^ (2 * α - 2) := by gcongr
      _ = L * X * (s / 2) ^ (α - 2) + CJ * (s / 2) ^ (2 * α - 2) := by ring
  have hD := uniform_near_history_le hα0 m hτ hm (show p ≤ n by omega) hBnear
  rw [hgapq] at hD
  -- Pointwise bounds of the pieces in terms of `s`.
  have hA' : ‖τ⁻¹ • ((τ⁻¹ * ab1Weight α m.t (n + 2) 0 - τ⁻¹ * ab1Weight α m.t (n + 1) 0) • G0)‖
      ≤ Cα * (s / 2) ^ (α - 2) * B0 := by
    refine hA.trans ?_
    have hpow := rpow_le_rpow_of_nonpos hs2 hnl (show α - 2 ≤ 0 by linarith)
    gcongr
  have hB' : ‖τ⁻¹ • ∑ i ∈ Finset.range p,
      (ab1Weight α m.t (n + 1) i - ab1Weight α m.t n i) • H i‖ ≤
      Cα * CH * (s / (4 * M)) ^ (α - 2) * (T ^ α / α) := by
    refine hB.trans ?_
    have hpα : m.t p ^ α ≤ T ^ α := rpow_le_rpow (ht0 p) hpT hα0.le
    gcongr
  have hC' : ‖τ⁻¹ • (ab1Weight α m.t (n + 1) p • H p)‖ ≤
      (s / (4 * M)) ^ (α - 1) / Gamma α * (CH * (s / 2) ^ (α - 1)) := by
    refine hC.trans ?_
    rw [hgapq']
    have hK := kernel_le_kernel_of_le hα0 hα1.le hs4M hql
    have hHp : ‖H p‖ ≤ CH * (s / 2) ^ (α - 1) := by
      refine (hHb p (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hCH)
      exact rpow_le_rpow_of_nonpos hs2 hp1l (by linarith)
    calc kernel α (((q : ℝ) - 1) * τ) * ‖H p‖ ≤ kernel α (s / (4 * M)) * (CH * (s / 2) ^ (α - 1)) :=
          mul_le_mul hK hHp (norm_nonneg _) (kernel_nonneg hα0 hs4M.le)
      _ = (s / (4 * M)) ^ (α - 1) / Gamma α * (CH * (s / 2) ^ (α - 1)) := by rw [kernel]
  -- Weighted bounds of the four pieces.
  have hwA : m.t (n + 2) ^ (2 - α) * (Cα * (s / 2) ^ (α - 2) * B0) ≤ Cα * 4 ^ (2 - α) * B0 := by
    calc m.t (n + 2) ^ (2 - α) * (Cα * (s / 2) ^ (α - 2) * B0)
        = Cα * (m.t (n + 2) ^ (2 - α) * (s / 2) ^ (α - 2)) * B0 := by ring
      _ ≤ Cα * 4 ^ (2 - α) * B0 := by
          have hB00 : 0 ≤ B0 := (norm_nonneg _).trans hG0
          gcongr
  have hwB : m.t (n + 2) ^ (2 - α) * (Cα * CH * (s / (4 * M)) ^ (α - 2) * (T ^ α / α)) ≤
      Cα * CH * (8 * (M : ℝ)) ^ (2 - α) * (T ^ α / α) := by
    calc m.t (n + 2) ^ (2 - α) * (Cα * CH * (s / (4 * M)) ^ (α - 2) * (T ^ α / α))
        = Cα * CH * (m.t (n + 2) ^ (2 - α) * (s / (4 * M)) ^ (α - 2)) * (T ^ α / α) := by ring
      _ ≤ Cα * CH * (8 * (M : ℝ)) ^ (2 - α) * (T ^ α / α) := by gcongr
  have hwC : m.t (n + 2) ^ (2 - α) *
      ((s / (4 * M)) ^ (α - 1) / Gamma α * (CH * (s / 2) ^ (α - 1))) ≤
      (8 * (M : ℝ)) ^ (1 - α) * 4 ^ (1 - α) * T ^ α * CH / Gamma α := by
    have hsplitpow : m.t (n + 2) ^ (2 - α) =
        m.t (n + 2) ^ (1 - α) * m.t (n + 2) ^ (1 - α) * m.t (n + 2) ^ α := by
      rw [← rpow_add ht2, ← rpow_add ht2]; ring_nf
    rw [hsplitpow]
    calc m.t (n + 2) ^ (1 - α) * m.t (n + 2) ^ (1 - α) * m.t (n + 2) ^ α *
          ((s / (4 * M)) ^ (α - 1) / Gamma α * (CH * (s / 2) ^ (α - 1)))
        = (m.t (n + 2) ^ (1 - α) * (s / (4 * M)) ^ (α - 1)) *
          (m.t (n + 2) ^ (1 - α) * (s / 2) ^ (α - 1)) * m.t (n + 2) ^ α * CH / Gamma α := by
          ring
      _ ≤ (8 * (M : ℝ)) ^ (1 - α) * 4 ^ (1 - α) * T ^ α * CH / Gamma α := by gcongr
  have hwD : m.t (n + 2) ^ (2 - α) * ((L * X * (s / 2) ^ (α - 2) + CJ * (s / 2) ^ (2 * α - 2)) *
      kernelInt α (((q : ℝ) - 1) * τ)) ≤
      16 * L * kernelInt α (T / M) * X +
        CJ * 4 ^ (2 - 2 * α) * T ^ α * (T ^ α / Gamma (α + 1)) := by
    have hq0 : 0 ≤ ((q : ℝ) - 1) * τ := mul_nonneg (by linarith) hτ.le
    have hK1 : kernelInt α (((q : ℝ) - 1) * τ) ≤ kernelInt α (T / M) :=
      kernelInt_le_kernelInt hα0 hq0 hqu
    have hK2 : kernelInt α (((q : ℝ) - 1) * τ) ≤ kernelInt α s :=
      kernelInt_le_kernelInt hα0 hq0 hqs
    have hK0 : 0 ≤ kernelInt α (((q : ℝ) - 1) * τ) := kernelInt_nonneg hα0 hq0
    have h16 : (4 : ℝ) ^ (2 - α) ≤ 16 := by
      calc (4 : ℝ) ^ (2 - α) ≤ 4 ^ (2 : ℝ) :=
            rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 16 := by norm_num
    have hD1 : m.t (n + 2) ^ (2 - α) * (L * X * (s / 2) ^ (α - 2)) *
        kernelInt α (((q : ℝ) - 1) * τ) ≤ 16 * L * kernelInt α (T / M) * X := by
      calc m.t (n + 2) ^ (2 - α) * (L * X * (s / 2) ^ (α - 2)) *
            kernelInt α (((q : ℝ) - 1) * τ)
          = (m.t (n + 2) ^ (2 - α) * (s / 2) ^ (α - 2)) * L * X *
            kernelInt α (((q : ℝ) - 1) * τ) := by ring
        _ ≤ 16 * L * X * kernelInt α (T / M) := by
            gcongr
            exact hR1.trans h16
        _ = 16 * L * kernelInt α (T / M) * X := by ring
    have hD2 : m.t (n + 2) ^ (2 - α) * (CJ * (s / 2) ^ (2 * α - 2)) *
        kernelInt α (((q : ℝ) - 1) * τ) ≤
          CJ * 4 ^ (2 - 2 * α) * T ^ α * (T ^ α / Gamma (α + 1)) := by
      have hsplitpow : m.t (n + 2) ^ (2 - α) = m.t (n + 2) ^ (2 - 2 * α) * m.t (n + 2) ^ α := by
        rw [← rpow_add ht2]; ring_nf
      have hKs : kernelInt α s ≤ T ^ α / Gamma (α + 1) :=
        div_le_div_of_nonneg_right hsα (Gamma_add_one_pos hα0).le
      rw [hsplitpow]
      calc m.t (n + 2) ^ (2 - 2 * α) * m.t (n + 2) ^ α * (CJ * (s / 2) ^ (2 * α - 2)) *
            kernelInt α (((q : ℝ) - 1) * τ)
          = CJ * (m.t (n + 2) ^ (2 - 2 * α) * (s / 2) ^ (2 * α - 2)) * m.t (n + 2) ^ α *
            kernelInt α (((q : ℝ) - 1) * τ) := by ring
        _ ≤ CJ * 4 ^ (2 - 2 * α) * T ^ α * (T ^ α / Gamma (α + 1)) := by
            gcongr
            exact hK2.trans hKs
    calc m.t (n + 2) ^ (2 - α) * ((L * X * (s / 2) ^ (α - 2) + CJ * (s / 2) ^ (2 * α - 2)) *
          kernelInt α (((q : ℝ) - 1) * τ))
        = m.t (n + 2) ^ (2 - α) * (L * X * (s / 2) ^ (α - 2)) *
            kernelInt α (((q : ℝ) - 1) * τ) +
          m.t (n + 2) ^ (2 - α) * (CJ * (s / 2) ^ (2 * α - 2)) *
            kernelInt α (((q : ℝ) - 1) * τ) := by ring
      _ ≤ _ := add_le_add hD1 hD2
  -- Combine.
  have hnorm : ‖τ⁻¹ • (V (n + 1) - V n)‖ ≤
      ‖τ⁻¹ • ((τ⁻¹ * ab1Weight α m.t (n + 2) 0 - τ⁻¹ * ab1Weight α m.t (n + 1) 0) • G0)‖ +
      ‖τ⁻¹ • ∑ i ∈ Finset.range p, (ab1Weight α m.t (n + 1) i - ab1Weight α m.t n i) • H i‖ +
      ‖τ⁻¹ • (ab1Weight α m.t (n + 1) p • H p)‖ +
      ‖τ⁻¹ • ∑ i ∈ Finset.Ico p n, ab1Weight α m.t n i • (H (i + 1) - H i)‖ := by
    rw [hsplit, smul_add, smul_add, smul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_add_le _ _
  have hsum := add_le_add (add_le_add (add_le_add hA' hB') hC') hD
  calc m.t (n + 2) ^ (2 - α) * ‖τ⁻¹ • (V (n + 1) - V n)‖
      ≤ m.t (n + 2) ^ (2 - α) * (Cα * (s / 2) ^ (α - 2) * B0) +
        m.t (n + 2) ^ (2 - α) * (Cα * CH * (s / (4 * M)) ^ (α - 2) * (T ^ α / α)) +
        m.t (n + 2) ^ (2 - α) *
          ((s / (4 * M)) ^ (α - 1) / Gamma α * (CH * (s / 2) ^ (α - 1))) +
        m.t (n + 2) ^ (2 - α) * ((L * X * (s / 2) ^ (α - 2) + CJ * (s / 2) ^ (2 * α - 2)) *
          kernelInt α (((q : ℝ) - 1) * τ)) := by
        rw [← mul_add, ← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left (hnorm.trans hsum) hWt0
    _ ≤ _ := by linarith [hwA, hwB, hwC, hwD]

/-- **Step 2 of Theorem 6.1** (second differences), abstract form. On uniform meshes, let
`V_k = (A_{k+1,0}/τ) G_0 + ∑_{i<k} A_{k,i} H_i` with `t_{k+1}^{1-α} ‖V_k‖ ≤ C_V`,
`‖H_i‖ ≤ C_H t_{i+1}^{α-1}` and
`‖(H_{i+1} - H_i)/τ‖ ≤ L ‖(V_{i+1} - V_i)/τ‖ + C_J t_{i+1}^{2α-2}`. Then
`t_{k+2}^{2-α} ‖(V_{k+1} - V_k)/τ‖` is bounded by a constant independent of the mesh. -/
lemma uniform_second_diff_bound (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) {L CV CH CJ B0 : ℝ}
    (hL : 0 ≤ L) (hCV : 0 ≤ CV) (hCH : 0 ≤ CH) (hCJ : 0 ≤ CJ) :
    ∃ C, ∀ (m : Mesh T) (τ : ℝ) (V H : ℕ → E) (G0 : E), 0 < τ → (∀ n, m.t n = n * τ) →
      ‖G0‖ ≤ B0 →
      (∀ k, V k = (τ⁻¹ * ab1Weight α m.t (k + 1) 0) • G0 +
        ∑ i ∈ Finset.range k, ab1Weight α m.t k i • H i) →
      (∀ k < m.N, m.t (k + 1) ^ (1 - α) * ‖V k‖ ≤ CV) →
      (∀ i < m.N, ‖H i‖ ≤ CH * m.t (i + 1) ^ (α - 1)) →
      (∀ i, i + 1 < m.N → ‖τ⁻¹ • (H (i + 1) - H i)‖ ≤
        L * ‖τ⁻¹ • (V (i + 1) - V i)‖ + CJ * m.t (i + 1) ^ (2 * α - 2)) →
      ∀ k, k + 1 < m.N → m.t (k + 2) ^ (2 - α) * ‖τ⁻¹ • (V (k + 1) - V k)‖ ≤ C := by
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_add_one_pos hα0
  -- Choose `M ≥ 4` with `16 L K_{α+1}(T/M) ≤ 1/2`.
  obtain ⟨M, hM4, hKM⟩ : ∃ M : ℕ, 4 ≤ M ∧ 16 * L * kernelInt α (T / M) ≤ 1 / 2 := by
    set ε := Gamma (α + 1) / (32 * L + 1) with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨M0, hM0⟩ := exists_nat_gt (T / ε ^ (1 / α))
    refine ⟨M0 + 4, by omega, ?_⟩
    have hMpos : (0 : ℝ) < ((M0 + 4 : ℕ) : ℝ) := by positivity
    have hTM : T / ((M0 + 4 : ℕ) : ℝ) ≤ ε ^ (1 / α) := by
      rw [div_le_iff₀ hMpos]
      have h1 : T / ε ^ (1 / α) < ((M0 + 4 : ℕ) : ℝ) := by push_cast; linarith
      rw [div_lt_iff₀ (rpow_pos_of_pos hε0 _)] at h1
      linarith
    have hpow : (T / ((M0 + 4 : ℕ) : ℝ)) ^ α ≤ ε := by
      calc (T / ((M0 + 4 : ℕ) : ℝ)) ^ α ≤ (ε ^ (1 / α)) ^ α :=
            rpow_le_rpow (by positivity) hTM hα0.le
        _ = ε := by rw [← rpow_mul hε0.le, one_div_mul_cancel hα0.ne', rpow_one]
    have hK : kernelInt α (T / ((M0 + 4 : ℕ) : ℝ)) ≤ 1 / (32 * L + 1) := by
      rw [kernelInt, div_le_iff₀ hΓ1]
      calc (T / ((M0 + 4 : ℕ) : ℝ)) ^ α ≤ ε := hpow
        _ = 1 / (32 * L + 1) * Gamma (α + 1) := by rw [hε]; ring
    calc 16 * L * kernelInt α (T / ((M0 + 4 : ℕ) : ℝ)) ≤ 16 * L * (1 / (32 * L + 1)) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith
  -- The constants.
  set Ksmall := 3 * (2 * (M : ℝ) + 2) * CV with hKsmall
  set Kbig := 2 * (1 - α) / Gamma α * 4 ^ (2 - α) * B0 +
      2 * (1 - α) / Gamma α * CH * (8 * (M : ℝ)) ^ (2 - α) * (T ^ α / α) +
      (8 * (M : ℝ)) ^ (1 - α) * 4 ^ (1 - α) * T ^ α * CH / Gamma α +
      CJ * 4 ^ (2 - 2 * α) * T ^ α * (T ^ α / Gamma (α + 1)) with hKbig
  refine ⟨2 * max Ksmall Kbig, ?_⟩
  intro m τ V H G0 hτ hm hG0 hV hVb hHb hJ
  set X := 2 * max Ksmall Kbig with hX
  have hKs0 : 0 ≤ Ksmall := by positivity
  have hXs : Ksmall ≤ X := by rw [hX]; linarith [le_max_left Ksmall Kbig]
  have hX0 : 0 ≤ X := hKs0.trans hXs
  have hXb : Kbig + 16 * L * kernelInt α (T / M) * X ≤ X := by
    have : 16 * L * kernelInt α (T / M) * X ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right hKM hX0
    rw [hX] at this ⊢; linarith [le_max_right Ksmall Kbig]
  have htpos : ∀ j, 0 < m.t (j + 1) := fun j => by rw [hm]; positivity
  intro k
  induction k using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases lt_or_ge (n + 1) (2 * M) with hsmall | hbig
    · -- Few steps: use the first-difference bound twice.
      have hV1 := hVb (n + 1) hn
      have hV0 := hVb n (by omega)
      have ht1 := htpos n
      have ht2 := htpos (n + 1)
      have hWt0 : 0 ≤ m.t (n + 2) ^ (2 - α) := rpow_nonneg ht2.le _
      have ht2s : m.t (n + 2) ≤ 2 * m.t (n + 1) := by
        rw [hm, hm]; push_cast
        have : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        nlinarith
      have hsplitpow : m.t (n + 2) ^ (2 - α) = m.t (n + 2) * m.t (n + 2) ^ (1 - α) := by
        rw [show (2 : ℝ) - α = 1 + (1 - α) by ring, rpow_add ht2, rpow_one]
      have hratio : m.t (n + 2) ^ (1 - α) ≤ 2 * m.t (n + 1) ^ (1 - α) := by
        calc m.t (n + 2) ^ (1 - α) ≤ (2 * m.t (n + 1)) ^ (1 - α) :=
              rpow_le_rpow ht2.le ht2s (by linarith)
          _ = 2 ^ (1 - α) * m.t (n + 1) ^ (1 - α) := mul_rpow (by norm_num) ht1.le
          _ ≤ 2 * m.t (n + 1) ^ (1 - α) := by
              apply mul_le_mul_of_nonneg_right _ (rpow_nonneg ht1.le _)
              calc (2 : ℝ) ^ (1 - α) ≤ 2 ^ (1 : ℝ) :=
                    rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = 2 := rpow_one 2
      have hnum : m.t (n + 2) * τ⁻¹ = (n : ℝ) + 2 := by
        rw [hm]; push_cast; field_simp
      have hn2 : (n : ℝ) + 2 ≤ 2 * (M : ℝ) + 2 := by
        have : ((n + 1 : ℕ) : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast hsmall
        push_cast at this
        linarith
      calc m.t (n + 2) ^ (2 - α) * ‖τ⁻¹ • (V (n + 1) - V n)‖
          ≤ m.t (n + 2) ^ (2 - α) * (τ⁻¹ * (‖V (n + 1)‖ + ‖V n‖)) := by
            apply mul_le_mul_of_nonneg_left _ hWt0
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
            exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hτ.le)
        _ = (m.t (n + 2) * τ⁻¹) * (m.t (n + 2) ^ (1 - α) * ‖V (n + 1)‖ +
              m.t (n + 2) ^ (1 - α) * ‖V n‖) := by rw [hsplitpow]; ring
        _ ≤ ((n : ℝ) + 2) * (CV + 2 * CV) := by
            rw [hnum]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply add_le_add hV1
            calc m.t (n + 2) ^ (1 - α) * ‖V n‖ ≤ (2 * m.t (n + 1) ^ (1 - α)) * ‖V n‖ :=
                  mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
              _ = 2 * (m.t (n + 1) ^ (1 - α) * ‖V n‖) := by ring
              _ ≤ 2 * CV := mul_le_mul_of_nonneg_left hV0 (by norm_num)
        _ ≤ (2 * (M : ℝ) + 2) * (CV + 2 * CV) :=
            mul_le_mul_of_nonneg_right hn2 (by positivity)
        _ = Ksmall := by rw [hKsmall]; ring
        _ ≤ X := hXs
    · -- Many steps: split the history.
      have hstep := uniform_second_diff_step hα0 hα1 m hτ hm hL hCH hCJ hX0 hG0 hV hHb hJ hM4
        hbig hn (fun i hi hiN => ih i hi hiN)
      exact hstep.trans (by rw [hKbig] at hXb; linarith)

/-! ### Consequences of (Reg) -/

/-- Consequences of (Reg) on the convex set `K = Q × [0, T]`: for some `L ≥ 0`, `f` is
differentiable on `K` with `‖Df‖ ≤ L`, `‖f(q) - f(p)‖ ≤ L ‖q - p‖`, and
`‖f(q) - f(p) - Df(p)(q - p)‖ ≤ L ‖q - p‖²` for `p, q ∈ K`. -/
lemma regHyp_bounds {f : E → ℝ → E} {Q : Set E} (hQ : Convex ℝ Q) (hreg : RegHyp f Q T) :
    ∃ L, 0 ≤ L ∧
      (∀ p ∈ Q ×ˢ Icc 0 T, DifferentiableAt ℝ (Function.uncurry f) p ∧
        ‖fderiv ℝ (Function.uncurry f) p‖ ≤ L) ∧
      (∀ p ∈ Q ×ˢ Icc 0 T, ∀ q ∈ Q ×ˢ Icc 0 T,
        ‖Function.uncurry f q - Function.uncurry f p‖ ≤ L * ‖q - p‖) ∧
      (∀ p ∈ Q ×ˢ Icc 0 T, ∀ q ∈ Q ×ˢ Icc 0 T,
        ‖Function.uncurry f q - Function.uncurry f p -
          fderiv ℝ (Function.uncurry f) p (q - p)‖ ≤ L * ‖q - p‖ ^ 2) := by
  obtain ⟨O, hO, hQO, hf, C, hC⟩ := hreg
  set F := Function.uncurry f with hF
  set K := Q ×ˢ Icc (0 : ℝ) T with hK
  have hKc : Convex ℝ K := hQ.prod (convex_Icc 0 T)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  have hdiffO : ∀ p ∈ O, DifferentiableAt ℝ F p := fun p hp =>
    (hf.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hp)
  have hDF : ContDiffOn ℝ 1 (fderiv ℝ F) O := hf.fderiv_of_isOpen hO (by norm_num)
  have hdiffDF : ∀ p ∈ O, DifferentiableAt ℝ (fderiv ℝ F) p := fun p hp =>
    (hDF.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hp)
  have hD2 : ∀ p ∈ O, ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ max C 0 := by
    intro p hp
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hC p hp).2.trans (le_max_left _ _)
  have hD1 : ∀ p ∈ K, DifferentiableAt ℝ F p ∧ ‖fderiv ℝ F p‖ ≤ max C 0 := fun p hp =>
    ⟨hdiffO p (hQO hp), (hC p (hQO hp)).1.trans (le_max_left _ _)⟩
  have hlip : ∀ p ∈ K, ∀ q ∈ K, ‖F q - F p‖ ≤ max C 0 * ‖q - p‖ := fun p hp q hq =>
    hKc.norm_image_sub_le_of_norm_fderiv_le (fun x hx => (hD1 x hx).1)
      (fun x hx => (hD1 x hx).2) hp hq
  refine ⟨hD1, hlip, ?_⟩
  intro p hp q hq
  -- `Df` is Lipschitz on `K`.
  have hDlip : ∀ z ∈ K, ‖fderiv ℝ F z - fderiv ℝ F p‖ ≤ max C 0 * ‖z - p‖ := fun z hz =>
    hKc.norm_image_sub_le_of_norm_fderiv_le (fun x hx => hdiffDF x (hQO hx))
      (fun x hx => hD2 x (hQO hx)) hp hz
  -- Mean value inequality for `φ(z) = F z - Df(p) z` on `K ∩ closedBall p ‖q - p‖`.
  set S := K ∩ Metric.closedBall p ‖q - p‖ with hS
  have hSc : Convex ℝ S := hKc.inter (convex_closedBall _ _)
  have hpS : p ∈ S := ⟨hp, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hqS : q ∈ S := ⟨hq, by rw [Metric.mem_closedBall, dist_eq_norm]⟩
  have hφ : ∀ z ∈ S, HasFDerivAt (fun z => F z - fderiv ℝ F p z)
      (fderiv ℝ F z - fderiv ℝ F p) z := fun z hz =>
    (hdiffO z (hQO hz.1)).hasFDerivAt.sub (fderiv ℝ F p).hasFDerivAt
  have hbound : ∀ z ∈ S, ‖fderiv ℝ (fun z => F z - fderiv ℝ F p z) z‖ ≤ max C 0 * ‖q - p‖ := by
    intro z hz
    rw [(hφ z hz).fderiv]
    refine (hDlip z hz.1).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    have := hz.2
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have key := hSc.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hφ z hz).differentiableAt)
    hbound hpS hqS
  have heq : (F q - fderiv ℝ F p q) - (F p - fderiv ℝ F p p) =
      F q - F p - fderiv ℝ F p (q - p) := by
    rw [map_sub]; abel
  rw [heq] at key
  calc ‖F q - F p - fderiv ℝ F p (q - p)‖ ≤ max C 0 * ‖q - p‖ * ‖q - p‖ := key
    _ = max C 0 * ‖q - p‖ ^ 2 := by ring

/-- The chain rule for the forcing `g(t) = f(u(t), t)`: if `u` is differentiable at `s` and
`(u(s), s)` lies where `‖Df‖ ≤ L`, then `g'(s) = Df(u(s), s)(u'(s), 1)` and
`‖g'(s)‖ ≤ L (‖u'(s)‖ + 1)`. -/
lemma hasDerivAt_forcing {f : E → ℝ → E} {u : ℝ → E} {s L : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (u s, s))
    (hfL : ‖fderiv ℝ (Function.uncurry f) (u s, s)‖ ≤ L) (hu : DifferentiableAt ℝ u s) :
    HasDerivAt (fun r => f (u r) r)
        (fderiv ℝ (Function.uncurry f) (u s, s) (deriv u s, 1)) s ∧
      ‖fderiv ℝ (Function.uncurry f) (u s, s) (deriv u s, 1)‖ ≤ L * (‖deriv u s‖ + 1) := by
  have hpath : HasDerivAt (fun r => (u r, r)) (deriv u s, (1 : ℝ)) s :=
    hu.hasDerivAt.prodMk (hasDerivAt_id s)
  refine ⟨HasFDerivAt.comp_hasDerivAt (f := fun r => (u r, r)) s hf.hasFDerivAt hpath, ?_⟩
  have hL : 0 ≤ L := (norm_nonneg _).trans hfL
  calc ‖fderiv ℝ (Function.uncurry f) (u s, s) (deriv u s, 1)‖
      ≤ ‖fderiv ℝ (Function.uncurry f) (u s, s)‖ * ‖((deriv u s, (1 : ℝ)) : E × ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ L * (‖deriv u s‖ + 1) := by
        apply mul_le_mul hfL _ (norm_nonneg _) hL
        rw [Prod.norm_mk, norm_one]
        exact max_le (by linarith [norm_nonneg (deriv u s)]) (by linarith [norm_nonneg (deriv u s)])

/-! ### Steps 1 and 2 for AB1 on uniform meshes -/

/-- Bounds (6.1) and (6.2) for AB1 on uniform meshes (Steps 1 and 2 of Theorem 6.1), with
the bound `‖H_i‖ ≤ C_H t_{i+1}^{α-1}` for the slopes `H_i` of `G_i = f(U_i, t_i)`. The
constants do not depend on the mesh. -/
lemma uniform_ab1_bounds (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) {f : E → ℝ → E} {u0 : E}
    {Q : Set E} (hQ : Convex ℝ Q) (hreg : RegHyp f Q T) :
    ∃ CV CH CW : ℝ, 0 ≤ CV ∧ 0 ≤ CH ∧ ∀ (m : Mesh T) (τ : ℝ), 0 < τ → (∀ n, m.t n = n * τ) →
      (∀ n ≤ m.N, ab1Seq α m.t f u0 n ∈ Q) →
      (∀ k < m.N, m.t (k + 1) ^ (1 - α) * ‖m.slope (ab1Seq α m.t f u0) k‖ ≤ CV) ∧
      (∀ i < m.N, ‖m.slope (fun j => f (ab1Seq α m.t f u0 j) (m.t j)) i‖ ≤
        CH * m.t (i + 1) ^ (α - 1)) ∧
      (∀ k, k + 1 < m.N → m.t (k + 2) ^ (2 - α) *
        ‖τ⁻¹ • (m.slope (ab1Seq α m.t f u0) (k + 1) - m.slope (ab1Seq α m.t f u0) k)‖ ≤ CW) := by
  obtain ⟨L, hL, hD1, hlip, htaylor⟩ := regHyp_bounds hQ hreg
  set CV := 2 * exp ((2 * L * (4 * (1 + 1 / Gamma (α + 1))) + 1) ^ (1 / α) * T) *
    (‖f u0 0‖ / Gamma (α + 1) + L * T ^ (1 - α) * kernelInt α T) with hCV
  have hCV0 : 0 ≤ CV := by
    have := kernelInt_nonneg hα0 hT.le
    have := Gamma_add_one_pos hα0
    positivity
  set CH := L * (CV + T ^ (1 - α)) with hCH
  have hCH0 : 0 ≤ CH := by positivity
  set CJ := 2 * L * (CV + T ^ (1 - α)) ^ 2 with hCJ
  have hCJ0 : 0 ≤ CJ := by positivity
  obtain ⟨CW, hCW⟩ := uniform_second_diff_bound (E := E) hα0 hα1 hT (L := L) (CV := CV)
    (CH := CH) (CJ := CJ) (B0 := ‖f u0 0‖) hL hCV0 hCH0 hCJ0
  refine ⟨CV, CH, CW, hCV0, hCH0, ?_⟩
  intro m τ hτ hm hUQ
  have hτi : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ.le
  have htpos : ∀ j, 0 < m.t (j + 1) := fun j => by rw [hm]; positivity
  have ht0 : ∀ j, 0 ≤ m.t j := fun j => by rw [hm]; positivity
  have hdt : ∀ j, m.t (j + 1) - m.t j = τ := fun j => by rw [hm, hm]; push_cast; ring
  -- Notation: `U`, `G`, `V`, `H`.
  obtain ⟨U, hU⟩ : ∃ U, U = ab1Seq α m.t f u0 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → E, G = fun j => f (U j) (m.t j) := ⟨_, rfl⟩
  rw [← hU]
  rw [show (fun j => f (U j) (m.t j)) = G from hG.symm]
  have hVeq : ∀ i, m.slope U i = τ⁻¹ • (U (i + 1) - U i) := fun i => by
    simp only [Mesh.slope, Mesh.h_of_uniform m hm]
  have hHeq : ∀ i, m.slope G i = τ⁻¹ • (G (i + 1) - G i) := fun i => by
    simp only [Mesh.slope, Mesh.h_of_uniform m hm]
  have hV : ∀ k, m.slope U k = (τ⁻¹ * ab1Weight α m.t (k + 1) 0) • f u0 0 +
      ∑ i ∈ Finset.range k, ab1Weight α m.t k i • m.slope G i := by
    intro k
    have h := uniform_ab1_slope_eq (α := α) m hm f u0 k
    have hG0 : f (ab1Seq α m.t f u0 0) (m.t 0) = f u0 0 := by rw [m.t_zero, ab1Seq]
    rw [hG0] at h
    rw [hG, hU]
    exact h
  have hPK : ∀ j ≤ m.N, (U j, m.t j) ∈ Q ×ˢ Icc 0 T := fun j hj =>
    ⟨hU ▸ hUQ j hj, ht0 j, m.t_le_T hj⟩
  have hGF : ∀ j, G j = Function.uncurry f (U j, m.t j) := fun j => by rw [hG]; rfl
  -- `‖H_i‖ ≤ L (‖V_i‖ + 1)`.
  have hHV : ∀ i < m.N, ‖m.slope G i‖ ≤ L * (‖m.slope U i‖ + 1) := by
    intro i hi
    have h1 := hlip _ (hPK i hi.le) _ (hPK (i + 1) hi)
    rw [Prod.mk_sub_mk, Prod.norm_mk, hdt, Real.norm_of_nonneg hτ.le, ← hGF, ← hGF] at h1
    have h2 : ‖G (i + 1) - G i‖ ≤ L * (‖U (i + 1) - U i‖ + τ) :=
      h1.trans (mul_le_mul_of_nonneg_left (max_le (by linarith [norm_nonneg (U (i + 1) - U i)])
        (by linarith [norm_nonneg (U (i + 1) - U i)])) hL)
    rw [hHeq, hVeq, norm_smul, norm_smul, Real.norm_of_nonneg hτi]
    calc τ⁻¹ * ‖G (i + 1) - G i‖ ≤ τ⁻¹ * (L * (‖U (i + 1) - U i‖ + τ)) :=
          mul_le_mul_of_nonneg_left h2 hτi
      _ = L * (τ⁻¹ * ‖U (i + 1) - U i‖ + 1) := by field_simp
  -- Step 1.
  have hVb : ∀ k < m.N, m.t (k + 1) ^ (1 - α) * ‖m.slope U k‖ ≤ CV :=
    uniform_first_diff_bound hα0 hα1 m hτ hm hL hV hHV
  -- `‖V_i‖ + 1 ≤ (C_V + T^{1-α}) t_{i+1}^{α-1}`.
  have hV1 : ∀ i < m.N, ‖m.slope U i‖ + 1 ≤ (CV + T ^ (1 - α)) * m.t (i + 1) ^ (α - 1) := by
    intro i hi
    have hti := htpos i
    have htiT : m.t (i + 1) ≤ T := m.t_le_T hi
    have hone : m.t (i + 1) ^ (α - 1) * m.t (i + 1) ^ (1 - α) = 1 := by
      rw [← rpow_add hti, show α - 1 + (1 - α) = (0 : ℝ) by ring, rpow_zero]
    have hVi : ‖m.slope U i‖ ≤ CV * m.t (i + 1) ^ (α - 1) := by
      calc ‖m.slope U i‖ = m.t (i + 1) ^ (α - 1) * (m.t (i + 1) ^ (1 - α) * ‖m.slope U i‖) := by
            rw [← mul_assoc, hone, one_mul]
        _ ≤ m.t (i + 1) ^ (α - 1) * CV :=
            mul_le_mul_of_nonneg_left (hVb i hi) (rpow_nonneg hti.le _)
        _ = CV * m.t (i + 1) ^ (α - 1) := by ring
    have h1 : 1 ≤ T ^ (1 - α) * m.t (i + 1) ^ (α - 1) := by
      calc (1 : ℝ) = m.t (i + 1) ^ (1 - α) * m.t (i + 1) ^ (α - 1) := by rw [mul_comm, hone]
        _ ≤ T ^ (1 - α) * m.t (i + 1) ^ (α - 1) :=
            mul_le_mul_of_nonneg_right (rpow_le_rpow hti.le htiT (by linarith))
              (rpow_nonneg hti.le _)
    linarith
  have hHb : ∀ i < m.N, ‖m.slope G i‖ ≤ CH * m.t (i + 1) ^ (α - 1) := by
    intro i hi
    calc ‖m.slope G i‖ ≤ L * (‖m.slope U i‖ + 1) := hHV i hi
      _ ≤ L * ((CV + T ^ (1 - α)) * m.t (i + 1) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left (hV1 i hi) hL
      _ = CH * m.t (i + 1) ^ (α - 1) := by rw [hCH]; ring
  -- The Taylor bound for `J_i = (H_{i+1} - H_i)/τ`.
  have hJ : ∀ i, i + 1 < m.N → ‖τ⁻¹ • (m.slope G (i + 1) - m.slope G i)‖ ≤
      L * ‖τ⁻¹ • (m.slope U (i + 1) - m.slope U i)‖ + CJ * m.t (i + 1) ^ (2 * α - 2) := by
    intro i hi
    set F := Function.uncurry f with hF
    set V := m.slope U with hVdef
    have hP1 : (U (i + 1 + 1), m.t (i + 1 + 1)) - (U (i + 1), m.t (i + 1)) =
        (τ • V (i + 1), τ) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub]
        rw [hVeq, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
      · simp only [Prod.snd_sub]; exact hdt (i + 1)
    have hP0 : (U i, m.t i) - (U (i + 1), m.t (i + 1)) = (-(τ • V i), -τ) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub]
        rw [hVeq, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, neg_sub]
      · simp only [Prod.snd_sub]; rw [← hdt i, neg_sub]
    have hK1 := hPK (i + 1) hi.le
    have hR1 := htaylor _ hK1 _ (hPK (i + 1 + 1) hi)
    have hR0 := htaylor _ hK1 _ (hPK i (by omega))
    have hDL := (hD1 _ hK1).2
    rw [hP1] at hR1
    rw [hP0] at hR0
    -- Norms of the increments.
    have hn1 : ‖((τ • V (i + 1), τ) : E × ℝ)‖ ≤ τ * (‖V (i + 1)‖ + 1) := by
      rw [Prod.norm_mk, norm_smul, Real.norm_of_nonneg hτ.le]
      exact max_le (by nlinarith [norm_nonneg (V (i + 1))]) (by nlinarith [norm_nonneg (V (i + 1))])
    have hn0 : ‖((-(τ • V i), -τ) : E × ℝ)‖ ≤ τ * (‖V i‖ + 1) := by
      rw [Prod.norm_mk, norm_neg, norm_neg, norm_smul, Real.norm_of_nonneg hτ.le]
      exact max_le (by nlinarith [norm_nonneg (V i)]) (by nlinarith [norm_nonneg (V i)])
    -- The second difference of `G` splits into two Taylor remainders and a linear part.
    have hlin : ((τ • V (i + 1), τ) : E × ℝ) + (-(τ • V i), -τ) =
        (τ • (V (i + 1) - V i), (0 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, smul_sub]; abel
      · simp only [Prod.snd_add]; ring
    have hsecond : G (i + 1 + 1) - 2 • G (i + 1) + G i =
        (F (U (i + 1 + 1), m.t (i + 1 + 1)) - F (U (i + 1), m.t (i + 1)) -
          fderiv ℝ F (U (i + 1), m.t (i + 1)) (τ • V (i + 1), τ)) +
        (F (U i, m.t i) - F (U (i + 1), m.t (i + 1)) -
          fderiv ℝ F (U (i + 1), m.t (i + 1)) (-(τ • V i), -τ)) +
        fderiv ℝ F (U (i + 1), m.t (i + 1)) (τ • (V (i + 1) - V i), (0 : ℝ)) := by
      rw [← hlin, map_add, hGF, hGF, hGF, two_smul]
      abel
    have hlinb : ‖fderiv ℝ F (U (i + 1), m.t (i + 1)) (τ • (V (i + 1) - V i), (0 : ℝ))‖ ≤
        L * (τ * ‖V (i + 1) - V i‖) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hDL ?_ (norm_nonneg _) hL)
      rw [Prod.norm_mk, norm_zero, norm_smul, Real.norm_of_nonneg hτ.le]
      exact max_le le_rfl (by positivity)
    have hsec_bound : ‖G (i + 1 + 1) - 2 • G (i + 1) + G i‖ ≤
        L * (τ * (‖V (i + 1)‖ + 1)) ^ 2 + L * (τ * (‖V i‖ + 1)) ^ 2 +
          L * (τ * ‖V (i + 1) - V i‖) := by
      rw [hsecond]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hlinb)
      · exact hR1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn1 2) hL)
      · exact hR0.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn0 2) hL)
    -- `τ⁻¹ (H_{i+1} - H_i) = τ⁻² (G_{i+2} - 2 G_{i+1} + G_i)`.
    have hJeq : τ⁻¹ • (m.slope G (i + 1) - m.slope G i) =
        (τ⁻¹ * τ⁻¹) • (G (i + 1 + 1) - 2 • G (i + 1) + G i) := by
      rw [hHeq, hHeq, ← smul_sub, smul_smul, two_smul]
      congr 1
      abel
    have hWeq : ‖τ⁻¹ • (V (i + 1) - V i)‖ = τ⁻¹ * ‖V (i + 1) - V i‖ := by
      rw [norm_smul, Real.norm_of_nonneg hτi]
    -- Bounds for `‖V_j‖ + 1`.
    have hVa := hV1 i (by omega)
    have hVb' := hV1 (i + 1) hi
    have hti := htpos i
    have hmono : m.t (i + 1 + 1) ^ (α - 1) ≤ m.t (i + 1) ^ (α - 1) :=
      rpow_le_rpow_of_nonpos hti (m.t_le_t (Nat.le_succ _) (by omega)) (by linarith)
    have hsq : ∀ x : ℝ, 0 ≤ x → x ≤ (CV + T ^ (1 - α)) * m.t (i + 1) ^ (α - 1) →
        x ^ 2 ≤ (CV + T ^ (1 - α)) ^ 2 * m.t (i + 1) ^ (2 * α - 2) := by
      intro x hx0 hx
      have hpow2 : m.t (i + 1) ^ (2 * α - 2) = (m.t (i + 1) ^ (α - 1)) ^ 2 := by
        rw [← rpow_natCast, ← rpow_mul hti.le]; congr 1; push_cast; ring
      rw [hpow2, ← mul_pow]
      exact pow_le_pow_left₀ hx0 hx 2
    have hsqa := hsq (‖V i‖ + 1) (by positivity) hVa
    have hsqb := hsq (‖V (i + 1)‖ + 1) (by positivity) (hVb'.trans
      (mul_le_mul_of_nonneg_left hmono (by positivity)))
    rw [hJeq, norm_smul, Real.norm_of_nonneg (by positivity), hWeq]
    calc τ⁻¹ * τ⁻¹ * ‖G (i + 1 + 1) - 2 • G (i + 1) + G i‖
        ≤ τ⁻¹ * τ⁻¹ * (L * (τ * (‖V (i + 1)‖ + 1)) ^ 2 + L * (τ * (‖V i‖ + 1)) ^ 2 +
          L * (τ * ‖V (i + 1) - V i‖)) := mul_le_mul_of_nonneg_left hsec_bound (by positivity)
      _ = L * (τ⁻¹ * ‖V (i + 1) - V i‖) +
          L * ((‖V (i + 1)‖ + 1) ^ 2 + (‖V i‖ + 1) ^ 2) := by
          field_simp
          ring
      _ ≤ L * (τ⁻¹ * ‖V (i + 1) - V i‖) +
          L * ((CV + T ^ (1 - α)) ^ 2 * m.t (i + 1) ^ (2 * α - 2) +
            (CV + T ^ (1 - α)) ^ 2 * m.t (i + 1) ^ (2 * α - 2)) := by gcongr
      _ = L * (τ⁻¹ * ‖V (i + 1) - V i‖) + CJ * m.t (i + 1) ^ (2 * α - 2) := by rw [hCJ]; ring
  exact ⟨hVb, hHb, hCW m τ (m.slope U) (m.slope G) (f u0 0) hτ hm le_rfl hV hVb hHb hJ⟩

/-! ### Uniform meshes and equicontinuity -/

/-- The nodes of the uniform mesh are `t_n = n T/N`. -/
lemma uniformMesh_t (hT : 0 < T) (N : ℕ) (hN : 0 < N) (n : ℕ) :
    (uniformMesh hT N hN).t n = n * (T / N) := by
  simp only [uniformMesh, gradedMesh, rpow_one]
  ring

/-- `T/(ℓ + 2) ≤ θ` for all large `ℓ`. -/
lemma eventually_div_add_two_le (T : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ ℓ : ℕ in atTop, T / ((ℓ : ℝ) + 2) ≤ θ := by
  obtain ⟨ℓ0, hℓ0⟩ := exists_nat_gt (T / θ)
  refine eventually_atTop.mpr ⟨ℓ0, fun ℓ hℓ => ?_⟩
  have hℓ' : (ℓ0 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hθ] at hℓ0
  nlinarith

/-- The uniform meshes with `ℓ + 2` intervals refine. -/
lemma refining_uniformMesh (hT : 0 < T) :
    Refining (fun ℓ => uniformMesh hT (ℓ + 2) (by omega)) := by
  intro η hη
  filter_upwards [eventually_div_add_two_le T hη] with ℓ hℓ
  intro i _
  rw [Mesh.h_of_uniform _ (uniformMesh_t hT (ℓ + 2) (by omega))]
  push_cast
  exact hℓ

/-- A weighted bound on the second differences gives a Lipschitz bound for the slopes away
from zero: `‖V_i - V_j‖ ≤ C δ^{α-2} (t_i - t_j)` for `j ≤ i` with `t_j ≥ δ`. -/
lemma uniform_slope_lipschitz (hα1 : α < 1) (m : Mesh T) {τ : ℝ} (hτ : 0 < τ)
    (hm : ∀ n, m.t n = n * τ) {V : ℕ → E} {CW : ℝ}
    (hW : ∀ k, k + 1 < m.N → m.t (k + 2) ^ (2 - α) * ‖τ⁻¹ • (V (k + 1) - V k)‖ ≤ CW)
    {δ : ℝ} (hδ : 0 < δ) {i j : ℕ} (hji : j ≤ i) (hiN : i < m.N) (hj : δ ≤ m.t j) :
    ‖V i - V j‖ ≤ CW * δ ^ (α - 2) * (m.t i - m.t j) := by
  induction i, hji using Nat.le_induction with
  | base => simp
  | succ i hji ih =>
    have ih' := ih (by omega)
    have hti2 : δ ≤ m.t (i + 2) := by
      refine hj.trans ?_
      rw [hm, hm]
      gcongr
      exact_mod_cast (show j ≤ i + 2 by omega)
    have hti2pos : 0 < m.t (i + 2) := hδ.trans_le hti2
    have hW' := hW i hiN
    have hone : m.t (i + 2) ^ (α - 2) * m.t (i + 2) ^ (2 - α) = 1 := by
      rw [← rpow_add hti2pos, show α - 2 + (2 - α) = (0 : ℝ) by ring, rpow_zero]
    have hstep : ‖V (i + 1) - V i‖ ≤ τ * (CW * δ ^ (α - 2)) := by
      have h1 : ‖τ⁻¹ • (V (i + 1) - V i)‖ ≤ CW * δ ^ (α - 2) := by
        calc ‖τ⁻¹ • (V (i + 1) - V i)‖
            = m.t (i + 2) ^ (α - 2) * (m.t (i + 2) ^ (2 - α) * ‖τ⁻¹ • (V (i + 1) - V i)‖) := by
              rw [← mul_assoc, hone, one_mul]
          _ ≤ δ ^ (α - 2) * CW :=
              mul_le_mul (rpow_le_rpow_of_nonpos hδ hti2 (by linarith)) hW'
                (mul_nonneg (rpow_nonneg hti2pos.le _) (norm_nonneg _)) (rpow_nonneg hδ.le _)
          _ = CW * δ ^ (α - 2) := by ring
      have h2 : V (i + 1) - V i = τ • (τ⁻¹ • (V (i + 1) - V i)) := by
        rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
      rw [h2, norm_smul, Real.norm_of_nonneg hτ.le]
      exact mul_le_mul_of_nonneg_left h1 hτ.le
    have hdt : m.t (i + 1) - m.t j = τ + (m.t i - m.t j) := by rw [hm, hm, hm]; push_cast; ring
    calc ‖V (i + 1) - V j‖ ≤ ‖V (i + 1) - V i‖ + ‖V i - V j‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ τ * (CW * δ ^ (α - 2)) + CW * δ ^ (α - 2) * (m.t i - m.t j) := add_le_add hstep ih'
      _ = CW * δ ^ (α - 2) * (m.t (i + 1) - m.t j) := by rw [hdt]; ring

/-! ### The leading singular term -/

/-- On a uniform mesh, `τ K_α(t_k - t_i) ≤ A_{k,i}` for `i < k`. -/
lemma ab1Weight_uniform_ge_kernel (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (ht : ∀ n, t n = n * τ) {k i : ℕ} (hik : i < k) :
    τ * kernel α (t k - t i) ≤ ab1Weight α t k i := by
  have hx : (1 : ℝ) ≤ (k : ℝ) - i := by
    have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
    linarith
  rw [ab1Weight_uniform hτ.le ht hik]
  have hb := mul_rpow_pred_le_rpow_sub hα0.le hα1.le hx
  have hΓ : Gamma (α + 1) = α * Gamma α := Gamma_add_one hα0.ne'
  have hΓpos : 0 < Gamma α := Gamma_pos_of_pos hα0
  have harg : t k - t i = ((k : ℝ) - i) * τ := by rw [ht, ht]; ring
  rw [harg, kernel, mul_rpow (by linarith) hτ.le, rpow_sub_one hτ.ne' α]
  have hc : 0 ≤ τ ^ α / Gamma (α + 1) :=
    div_nonneg (rpow_nonneg hτ.le α) (Gamma_add_one_pos hα0).le
  calc τ * (((k : ℝ) - i) ^ (α - 1) * (τ ^ α / τ) / Gamma α)
      = τ ^ α / Gamma (α + 1) * (α * ((k : ℝ) - i) ^ (α - 1)) := by
        rw [hΓ]; field_simp
    _ ≤ τ ^ α / Gamma (α + 1) * (((k : ℝ) - i) ^ α - ((k : ℝ) - i - 1) ^ α) :=
        mul_le_mul_of_nonneg_left hb hc

/-- On a uniform mesh, for `i ≥ 1` and `t_i ≤ s ≤ t_{i+1}`, the slope `A_{i+1,0}/τ` of
`K_{α+1}` on cell `i` is within `(1 - α) τ t_i^{α-2}/Γ(α)` of `K_α(s)`. -/
lemma uniform_kernel_slope_le (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (ht : ∀ n, t n = n * τ) {i : ℕ} (hi : 1 ≤ i) {s : ℝ} (hs1 : t i ≤ s) (hs2 : s ≤ t (i + 1)) :
    |kernel α s - τ⁻¹ * ab1Weight α t (i + 1) 0| ≤ (1 - α) * τ * t i ^ (α - 2) / Gamma α := by
  have hti : 0 < t i := by rw [ht]; have : (1 : ℝ) ≤ i := by exact_mod_cast hi
                           positivity
  have hup := ab1Weight_uniform_le_kernel hα0 hα1 hτ ht (show 0 + 2 ≤ i + 1 by omega)
  have hlo := ab1Weight_uniform_ge_kernel hα0 hα1 hτ ht (show 0 < i + 1 by omega)
  have h1 : t (i + 1) - t (0 + 1) = t i := by rw [ht, ht, ht]; push_cast; ring
  have h0 : t (i + 1) - t 0 = t (i + 1) := by rw [ht 0]; simp
  rw [h1] at hup
  rw [h0] at hlo
  have hti1 : t (i + 1) = t i + τ := by rw [ht, ht]; push_cast; ring
  have hKs1 := kernel_le_kernel_of_le hα0 hα1.le hti hs1
  have hKs2 := kernel_le_kernel_of_le hα0 hα1.le (hti.trans_le hs1) hs2
  have hw1 : τ⁻¹ * ab1Weight α t (i + 1) 0 ≤ kernel α (t i) := by
    rw [inv_mul_le_iff₀ hτ]; exact hup
  have hw2 : kernel α (t (i + 1)) ≤ τ⁻¹ * ab1Weight α t (i + 1) 0 := by
    rw [le_inv_mul_iff₀ hτ]; exact hlo
  have hdiff : kernel α (t i) - kernel α (t (i + 1)) ≤ (1 - α) * τ * t i ^ (α - 2) / Gamma α := by
    rw [kernel, kernel, ← sub_div, hti1]
    exact div_le_div_of_nonneg_right (rpow_pred_sub_rpow_pred_le hα0.le hα1.le hti hτ.le)
      (Gamma_pos_of_pos hα0).le
  rw [abs_le]
  constructor <;> linarith

/-- The slope of `S(t_j) = K_{α+1}(t_j) f(u₀, 0)` on cell `i` of a uniform mesh is
`(A_{i+1,0}/τ) f(u₀, 0)`. -/
lemma uniform_slope_leadingTerm (m : Mesh T) {τ : ℝ} (hm : ∀ n, m.t n = n * τ)
    (f : E → ℝ → E) (u0 : E) (i : ℕ) :
    m.slope (fun j => leadingTerm α f u0 (m.t j)) i =
      (τ⁻¹ * ab1Weight α m.t (i + 1) 0) • f u0 0 := by
  simp only [Mesh.slope, Mesh.h_of_uniform m hm, leadingTerm, ab1Weight]
  have h1 : m.t (i + 1) - m.t 0 = m.t (i + 1) := by rw [m.t_zero, sub_zero]
  have h2 : m.t (i + 1) - m.t (0 + 1) = m.t i := by rw [hm, hm, hm]; push_cast; ring
  rw [h1, h2, ← sub_smul, smul_smul]

/-- The discrete remainder of Corollary 6.3 on a uniform mesh: if `‖H_j‖ ≤ C_H t_{j+1}^{α-1}`,
then `t_{i+1}^{1-α} ‖∑_{j<i} A_{i,j} H_j‖ ≤ 4 e C_H (1 + 1/Γ(α+1)) t_i^α`. -/
lemma uniform_remainder_le (hα0 : 0 < α) (hα1 : α < 1) (m : Mesh T) {τ : ℝ} (hτ : 0 < τ)
    (hm : ∀ n, m.t n = n * τ) {H : ℕ → E} {CH : ℝ} (hCH : 0 ≤ CH)
    (hHb : ∀ j < m.N, ‖H j‖ ≤ CH * m.t (j + 1) ^ (α - 1)) {i : ℕ} (hi : i < m.N) :
    m.t (i + 1) ^ (1 - α) * ‖∑ j ∈ Finset.range i, ab1Weight α m.t i j • H j‖ ≤
      CH * exp 1 * (4 * (1 + 1 / Gamma (α + 1))) * m.t i ^ α := by
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · simp only [Finset.range_zero, Finset.sum_empty, norm_zero, mul_zero]
    have := Gamma_add_one_pos hα0
    have := exp_pos 1
    have : 0 ≤ m.t 0 ^ α := rpow_nonneg (by rw [m.t_zero]) _
    positivity
  have hti : 0 < m.t i := by rw [hm]; have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
                             positivity
  set ω := (m.t i)⁻¹ with hω
  have hω0 : 0 < ω := inv_pos.mpr hti
  have hrow := uniform_exp_row_le hα0 hα1 m hτ hm (show i ≤ m.N by omega) hω0
  have hωα : ω ^ (-α) = m.t i ^ α := by
    rw [hω, inv_rpow hti.le, rpow_neg hti.le, inv_inv]
  rw [hωα] at hrow
  have hterm : ∀ j ∈ Finset.range i, ‖ab1Weight α m.t i j • H j‖ ≤
      CH * exp 1 * (ab1Weight α m.t i j * m.t (j + 1) ^ (α - 1) *
        exp (-(ω * (m.t i - m.t j)))) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hw0 := ab1Weight_uniform_nonneg hα0 hτ.le hm hj'
    have htj : 0 ≤ m.t j := by rw [hm]; positivity
    have hexp : 1 ≤ exp 1 * exp (-(ω * (m.t i - m.t j))) := by
      rw [← exp_add, one_le_exp_iff]
      have : ω * (m.t i - m.t j) ≤ ω * m.t i := by nlinarith
      have h1 : ω * m.t i = 1 := by rw [hω, inv_mul_cancel₀ hti.ne']
      linarith
    rw [norm_smul, Real.norm_of_nonneg hw0]
    calc ab1Weight α m.t i j * ‖H j‖ ≤ ab1Weight α m.t i j * (CH * m.t (j + 1) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left (hHb j (by omega)) hw0
      _ = CH * (ab1Weight α m.t i j * m.t (j + 1) ^ (α - 1)) * 1 := by ring
      _ ≤ CH * (ab1Weight α m.t i j * m.t (j + 1) ^ (α - 1)) *
            (exp 1 * exp (-(ω * (m.t i - m.t j)))) := by
          apply mul_le_mul_of_nonneg_left hexp
          exact mul_nonneg hCH (mul_nonneg hw0 (rpow_nonneg (by rw [hm]; positivity) _))
      _ = CH * exp 1 * (ab1Weight α m.t i j * m.t (j + 1) ^ (α - 1) *
            exp (-(ω * (m.t i - m.t j)))) := by ring
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  rw [← Finset.mul_sum] at hsum
  have hp : 0 ≤ m.t (i + 1) ^ (1 - α) := rpow_nonneg (by rw [hm]; positivity) _
  calc m.t (i + 1) ^ (1 - α) * ‖∑ j ∈ Finset.range i, ab1Weight α m.t i j • H j‖
      ≤ m.t (i + 1) ^ (1 - α) * (CH * exp 1 * ∑ j ∈ Finset.range i,
          ab1Weight α m.t i j * m.t (j + 1) ^ (α - 1) * exp (-(ω * (m.t i - m.t j)))) :=
        mul_le_mul_of_nonneg_left hsum hp
    _ = CH * exp 1 * (m.t (i + 1) ^ (1 - α) * ∑ j ∈ Finset.range i,
          ab1Weight α m.t i j * m.t (j + 1) ^ (α - 1) * exp (-(ω * (m.t i - m.t j)))) := by ring
    _ ≤ CH * exp 1 * (4 * (1 + 1 / Gamma (α + 1)) * m.t i ^ α) :=
        mul_le_mul_of_nonneg_left hrow (mul_nonneg hCH (exp_pos 1).le)
    _ = CH * exp 1 * (4 * (1 + 1 / Gamma (α + 1))) * m.t i ^ α := by ring

/-! ## Theorem 6.7: second differences on smooth meshes -/

/-! ### Proof of Theorem 6.7 -/


/-- For `x/2 ≤ y ≤ 2x`, `y^e ≤ 2^|e| x^e`. -/
lemma rpow_le_two_rpow_abs_mul_of_half_le {x y : ℝ} (hx : 0 < x) (hy1 : x / 2 ≤ y)
    (hy2 : y ≤ 2 * x) (e : ℝ) : y ^ e ≤ 2 ^ |e| * x ^ e := by
  have hy : 0 < y := by linarith
  have hsplit : y ^ e = (y / x) ^ e * x ^ e := by
    rw [← mul_rpow (by positivity) hx.le, div_mul_cancel₀ y hx.ne']
  rw [hsplit]
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hx.le _)
  have h1 : 1 / 2 ≤ y / x := by rw [le_div_iff₀ hx]; linarith
  have h2 : y / x ≤ 2 := by rw [div_le_iff₀ hx]; linarith
  rcases le_or_gt 0 e with he | he
  · rw [abs_of_nonneg he]; exact rpow_le_rpow (by positivity) h2 he
  · rw [abs_of_neg he]
    calc (y / x) ^ e ≤ (1 / 2) ^ e := rpow_le_rpow_of_nonpos (by norm_num) h1 he.le
      _ = 2 ^ (-e) := by rw [one_div, inv_rpow (by norm_num), rpow_neg (by norm_num)]

/-- Second differences are bounded by the second derivative:
`|g(a+h) - 2g(a) + g(a-h)| ≤ B h²` when `|g''| ≤ B` on `(a-h, a+h)`. -/
lemma abs_second_diff_le_of_deriv2 {g g' g'' : ℝ → ℝ} {a h B : ℝ} (hh : 0 < h)
    (hg : ContinuousOn g (Icc (a - h) (a + h)))
    (hg' : ∀ y ∈ Ioo (a - h) (a + h), HasDerivAt g (g' y) y)
    (hg'' : ∀ y ∈ Ioo (a - h) (a + h), HasDerivAt g' (g'' y) y)
    (hB : ∀ y ∈ Ioo (a - h) (a + h), |g'' y| ≤ B) :
    |g (a + h) - 2 * g a + g (a - h)| ≤ B * h ^ 2 := by
  set w : ℝ → ℝ := fun σ => g (a + σ) - g (a - h + σ) with hw
  have hw_cont : ContinuousOn w (Icc 0 h) := by
    apply ContinuousOn.sub
    · refine hg.comp (continuousOn_const.add continuousOn_id) ?_
      intro σ hσ
      simp only [mem_Icc] at hσ ⊢
      constructor <;> linarith
    · refine hg.comp (continuousOn_const.add continuousOn_id) ?_
      intro σ hσ
      simp only [mem_Icc] at hσ ⊢
      constructor <;> linarith
  have hw_deriv : ∀ σ ∈ Ioo 0 h, HasDerivAt w (g' (a + σ) - g' (a - h + σ)) σ := by
    intro σ hσ
    have h1 := HasDerivAt.comp_const_add a σ (hg' (a + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
    have h2 := HasDerivAt.comp_const_add (a - h) σ
      (hg' (a - h + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
    exact h1.sub h2
  obtain ⟨σ, hσ, hσeq⟩ := exists_hasDerivAt_eq_slope w _ hh hw_cont hw_deriv
  have hlt : a - h + σ < a + σ := by linarith
  have hg'_cont : ContinuousOn g' (Icc (a - h + σ) (a + σ)) := by
    intro y hy
    exact (hg'' y ⟨by linarith [hy.1, hσ.1], by linarith [hy.2, hσ.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g' g'' hlt hg'_cont
    (fun y hy => hg'' y ⟨by linarith [hy.1, hσ.1], by linarith [hy.2, hσ.2]⟩)
  have hξB := hB ξ ⟨by linarith [hξ.1, hσ.1], by linarith [hξ.2, hσ.2]⟩
  have hw0 : w 0 = g a - g (a - h) := by simp [hw]
  have hwh : w h = g (a + h) - g a := by simp [hw]
  have key : g (a + h) - 2 * g a + g (a - h) = w h - w 0 := by rw [hw0, hwh]; ring
  have hstep1 : w h - w 0 = (g' (a + σ) - g' (a - h + σ)) * h := by
    rw [hσeq]; field_simp; ring
  have hstep2 : g' (a + σ) - g' (a - h + σ) = g'' ξ * h := by
    rw [hξeq]
    have : a + σ - (a - h + σ) = h := by ring
    rw [this]; field_simp
  rw [key, hstep1, hstep2, abs_mul, abs_mul, abs_of_pos hh]
  have := abs_nonneg (g'' ξ)
  nlinarith

/-- Mean value bound for real functions continuous on `[a, b]` and differentiable inside. -/
lemma abs_sub_le_of_abs_hasDerivAt_le {g g' : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hg' : ∀ y ∈ Ioo a b, HasDerivAt g (g' y) y)
    (hB : ∀ y ∈ Ioo a b, |g' y| ≤ B) : |g b - g a| ≤ B * (b - a) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g g' h hg hg'
    have hba : 0 < b - a := sub_pos.mpr h
    have : g b - g a = g' ξ * (b - a) := by rw [hξeq]; field_simp
    rw [this, abs_mul, abs_of_pos hba]
    exact mul_le_mul_of_nonneg_right (hB ξ hξ) hba.le

/-- Comparison of increments: if `|f'| ≤ E'` on `(a, b)`, then `|f(b) - f(a)| ≤ E(b) - E(a)`. -/
lemma abs_sub_le_sub_of_abs_hasDerivAt_le {f f' F F' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ y ∈ Ioo a b, HasDerivAt f (f' y) y)
    (hF : ContinuousOn F (Icc a b)) (hF' : ∀ y ∈ Ioo a b, HasDerivAt F (F' y) y)
    (hle : ∀ y ∈ Ioo a b, |f' y| ≤ F' y) : |f b - f a| ≤ F b - F a := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun y => F y - f y)
      (fun y => F' y - f' y) h (hF.sub hf) (fun y hy => (hF' y hy).sub (hf' y hy))
    obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope (fun y => F y + f y)
      (fun y => F' y + f' y) h (hF.add hf) (fun y hy => (hF' y hy).add (hf' y hy))
    have hba : 0 < b - a := sub_pos.mpr h
    have h1 := hle ξ hξ
    have h2 := hle η hη
    have e1 : (F b - f b) - (F a - f a) = (F' ξ - f' ξ) * (b - a) := by
      rw [hξeq]; field_simp
    have e2 : (F b + f b) - (F a + f a) = (F' η + f' η) * (b - a) := by
      rw [hηeq]; field_simp
    have p1 : 0 ≤ (F' ξ - f' ξ) * (b - a) :=
      mul_nonneg (by linarith [le_abs_self (f' ξ)]) hba.le
    have p2 : 0 ≤ (F' η + f' η) * (b - a) :=
      mul_nonneg (by linarith [neg_abs_le (f' η)]) hba.le
    rw [abs_le]; constructor <;> linarith

/-- First differences of `ψ^γ` for `γ ≤ 1` and `ψ ≥ δ > 0`. -/
lemma abs_rpow_comp_sub_le {ψ ψ' : ℝ → ℝ} {a b δ A₁ γ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hγ : γ ≤ 1) (hψ : ContinuousOn ψ (Icc a b)) (hψ' : ∀ y ∈ Ioo a b, HasDerivAt ψ (ψ' y) y)
    (hlow : ∀ y ∈ Icc a b, δ ≤ ψ y) (hA₁ : ∀ y ∈ Ioo a b, |ψ' y| ≤ A₁) :
    |ψ b ^ γ - ψ a ^ γ| ≤ |γ| * δ ^ (γ - 1) * A₁ * (b - a) := by
  apply abs_sub_le_of_abs_hasDerivAt_le hab
  · exact hψ.rpow_const (fun y hy => Or.inl (by linarith [hlow y hy]))
  · intro y hy
    exact (hψ' y hy).rpow_const (Or.inl (by linarith [hlow y (Ioo_subset_Icc_self hy)]))
  · intro y hy
    have hpos : δ ≤ ψ y := hlow y (Ioo_subset_Icc_self hy)
    have hA := hA₁ y hy
    rw [abs_mul, abs_mul]
    have h1 : |ψ y ^ (γ - 1)| ≤ δ ^ (γ - 1) := by
      rw [abs_of_pos (rpow_pos_of_pos (by linarith) _)]
      exact rpow_le_rpow_of_nonpos hδ hpos (by linarith)
    have hA0 : 0 ≤ A₁ := (abs_nonneg _).trans hA
    calc |ψ' y| * |γ| * |ψ y ^ (γ - 1)| ≤ A₁ * |γ| * δ ^ (γ - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA (abs_nonneg γ)) h1 (abs_nonneg _)
            (mul_nonneg hA0 (abs_nonneg γ))
      _ = |γ| * δ ^ (γ - 1) * A₁ := by ring

/-- Second differences of `ψ^γ` for `γ ≤ 1` and `ψ ≥ δ > 0`. -/
lemma abs_rpow_comp_second_diff_le {ψ ψ₁ ψ₂ : ℝ → ℝ} {a h δ A₁ A₂ γ : ℝ} (hh : 0 < h)
    (hδ : 0 < δ) (hγ : γ ≤ 1) (hψ : ContinuousOn ψ (Icc (a - h) (a + h)))
    (hψ₁ : ∀ y ∈ Ioo (a - h) (a + h), HasDerivAt ψ (ψ₁ y) y)
    (hψ₂ : ∀ y ∈ Ioo (a - h) (a + h), HasDerivAt ψ₁ (ψ₂ y) y)
    (hlow : ∀ y ∈ Icc (a - h) (a + h), δ ≤ ψ y)
    (hA₁ : ∀ y ∈ Ioo (a - h) (a + h), |ψ₁ y| ≤ A₁)
    (hA₂ : ∀ y ∈ Ioo (a - h) (a + h), |ψ₂ y| ≤ A₂) :
    |ψ (a + h) ^ γ - 2 * ψ a ^ γ + ψ (a - h) ^ γ| ≤
      (|γ * (γ - 1)| * δ ^ (γ - 2) * A₁ ^ 2 + |γ| * δ ^ (γ - 1) * A₂) * h ^ 2 := by
  apply abs_second_diff_le_of_deriv2 (g := fun y => ψ y ^ γ)
    (g' := fun y => ψ₁ y * γ * ψ y ^ (γ - 1))
    (g'' := fun y => ψ₂ y * γ * ψ y ^ (γ - 1) +
      ψ₁ y * γ * (ψ₁ y * (γ - 1) * ψ y ^ (γ - 1 - 1))) hh
  · exact hψ.rpow_const (fun y hy => Or.inl (by linarith [hlow y hy]))
  · intro y hy
    exact (hψ₁ y hy).rpow_const (Or.inl (by linarith [hlow y (Ioo_subset_Icc_self hy)]))
  · intro y hy
    have hne : ψ y ≠ 0 := by linarith [hlow y (Ioo_subset_Icc_self hy)]
    have h1 := ((hψ₂ y hy).mul_const γ).mul ((hψ₁ y hy).rpow_const (p := γ - 1) (Or.inl hne))
    convert h1 using 1
  · intro y hy
    have hpos : δ ≤ ψ y := hlow y (Ioo_subset_Icc_self hy)
    have hψpos : 0 < ψ y := by linarith
    have hA := hA₁ y hy
    have hB := hA₂ y hy
    have hA0 : 0 ≤ A₁ := (abs_nonneg _).trans hA
    have hB0 : 0 ≤ A₂ := (abs_nonneg _).trans hB
    have e1 : |ψ y ^ (γ - 1)| ≤ δ ^ (γ - 1) := by
      rw [abs_of_pos (rpow_pos_of_pos hψpos _)]
      exact rpow_le_rpow_of_nonpos hδ hpos (by linarith)
    have e2 : |ψ y ^ (γ - 1 - 1)| ≤ δ ^ (γ - 2) := by
      rw [abs_of_pos (rpow_pos_of_pos hψpos _), show γ - 1 - 1 = γ - 2 by ring]
      exact rpow_le_rpow_of_nonpos hδ hpos (by linarith)
    have hd1 : 0 ≤ δ ^ (γ - 1) := (rpow_pos_of_pos hδ _).le
    have hd2 : 0 ≤ δ ^ (γ - 2) := (rpow_pos_of_pos hδ _).le
    calc |ψ₂ y * γ * ψ y ^ (γ - 1) + ψ₁ y * γ * (ψ₁ y * (γ - 1) * ψ y ^ (γ - 1 - 1))|
        ≤ |ψ₂ y| * |γ| * |ψ y ^ (γ - 1)| +
          |ψ₁ y| * |γ| * (|ψ₁ y| * |γ - 1| * |ψ y ^ (γ - 1 - 1)|) := by
          refine (abs_add_le _ _).trans ?_
          simp only [abs_mul, le_refl]
      _ ≤ A₂ * |γ| * δ ^ (γ - 1) + A₁ * |γ| * (A₁ * |γ - 1| * δ ^ (γ - 2)) := by
          gcongr
      _ = |γ * (γ - 1)| * δ ^ (γ - 2) * A₁ ^ 2 + |γ| * δ ^ (γ - 1) * A₂ := by
          rw [abs_mul]; ring

/-- Summation by parts with a vanishing last coefficient allowed:
`∑_{l<Q} (D_l - D_{l+1}) g_l = D_0 g_0 + ∑_{l<Q} D_{l+1} (g_{l+1} - g_l) - D_Q g_Q`. -/
lemma sum_range_sub_smul_eq_abel_smooth (D : ℕ → ℝ) (g : ℕ → E) (Q : ℕ) :
    ∑ l ∈ Finset.range Q, (D l - D (l + 1)) • g l =
      D 0 • g 0 + ∑ l ∈ Finset.range Q, D (l + 1) • (g (l + 1) - g l) - D Q • g Q := by
  induction Q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [smul_sub, sub_smul]
    abel


/-! ### The mesh map -/

/-- The data of a mesh map satisfying (6.7): `φ₁, φ₂, φ₃` are its first three derivatives
on `(0, T)`, continuous up to `T`, with the bounds of (6.7). -/
structure PhiData (T : ℝ) (φ φ₁ φ₂ φ₃ : ℝ → ℝ) (r c C : ℝ) : Prop where
  T_pos : 0 < T
  r_ge : 1 ≤ r
  c_pos : 0 < c
  C_pos : 0 < C
  zero : φ 0 = 0
  cont : ContinuousOn φ (Icc 0 T)
  cont₁ : ContinuousOn φ₁ (Ioc 0 T)
  cont₂ : ContinuousOn φ₂ (Ioc 0 T)
  deriv₀ : ∀ y ∈ Ioo 0 T, HasDerivAt φ (φ₁ y) y
  deriv₁ : ∀ y ∈ Ioo 0 T, HasDerivAt φ₁ (φ₂ y) y
  deriv₂ : ∀ y ∈ Ioo 0 T, HasDerivAt φ₂ (φ₃ y) y
  lower : ∀ y ∈ Ioc 0 T, c * y ^ (r - 1) ≤ φ₁ y
  upper : ∀ y ∈ Ioc 0 T, φ₁ y ≤ C * y ^ (r - 1)
  bound₂ : ∀ y ∈ Ioc 0 T, |φ₂ y| ≤ C * y ^ (r - 2)
  bound₃ : ∀ y ∈ Ioc 0 T, |φ₃ y| ≤ C * y ^ (r - 3)

/-- A mesh map satisfying (6.7) on `[0, T]` with `T > 0` gives `PhiData` for its derivatives
within `(0, T]`. -/
lemma SmoothMeshMap.exists_phiData {φ : ℝ → ℝ} (hφ : SmoothMeshMap T φ) (hT : 0 < T) :
    ∃ r c C, PhiData T φ (derivWithin φ (Ioc 0 T))
      (derivWithin (derivWithin φ (Ioc 0 T)) (Ioc 0 T))
      (derivWithin (derivWithin (derivWithin φ (Ioc 0 T)) (Ioc 0 T)) (Ioc 0 T)) r c C := by
  obtain ⟨r, hr, c, hc, C, hC, hb⟩ := hφ.bounds
  set s := Ioc (0 : ℝ) T
  have hU : UniqueDiffOn ℝ s := uniqueDiffOn_Ioc 0 T
  have h0 : ContDiffOn ℝ 3 φ s := hφ.contDiffOn
  have h1 : ContDiffOn ℝ 2 (derivWithin φ s) s := h0.derivWithin hU (by norm_num)
  have h2 : ContDiffOn ℝ 1 (derivWithin (derivWithin φ s) s) s := h1.derivWithin hU (by norm_num)
  have hnhds : ∀ y ∈ Ioo 0 T, s ∈ 𝓝 y := fun y hy =>
    Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Ioc_self
  have hderiv : ∀ {g : ℝ → ℝ} {n : WithTop ℕ∞}, ContDiffOn ℝ n g s → n ≠ 0 →
      ∀ y ∈ Ioo 0 T, HasDerivAt g (derivWithin g s y) y := by
    intro g n hg hn y hy
    exact ((hg.differentiableOn hn) y (Ioo_subset_Ioc_self hy)).hasDerivWithinAt.hasDerivAt
      (hnhds y hy)
  have hi2 : iteratedDerivWithin 2 φ s = derivWithin (derivWithin φ s) s := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hi3 : iteratedDerivWithin 3 φ s = derivWithin (derivWithin (derivWithin φ s) s) s := by
    rw [iteratedDerivWithin_succ, hi2]
  refine ⟨r, c, C, ⟨hT, hr, hc, hC, hφ.map_zero, hφ.continuousOn, h1.continuousOn,
    h2.continuousOn, hderiv h0 (by norm_num), hderiv h1 (by norm_num), hderiv h2 (by norm_num),
    fun y hy => (hb y hy).1, fun y hy => (hb y hy).2.1, fun y hy => ?_, fun y hy => ?_⟩⟩
  · have := (hb y hy).2.2.1; rwa [hi2] at this
  · have := (hb y hy).2.2.2; rwa [hi3] at this

namespace PhiData

variable {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}

/-- Increments of `φ`: `c a^{r-1} (b - a) ≤ φ(b) - φ(a) ≤ C b^{r-1} (b - a)` on `[0, T]`. -/
lemma sub_bounds (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) :
    c * a ^ (r - 1) * (b - a) ≤ φ b - φ a ∧ φ b - φ a ≤ C * b ^ (r - 1) * (b - a) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ φ₁ h
    (hP.cont.mono (Icc_subset_Icc ha hb))
    (fun y hy => hP.deriv₀ y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hba : 0 < b - a := sub_pos.mpr h
  have heq : φ b - φ a = φ₁ ξ * (b - a) := by rw [hξeq]; field_simp
  have hξmem : ξ ∈ Ioc 0 T := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hr1 : 0 ≤ r - 1 := by linarith [hP.r_ge]
  rw [heq]
  constructor
  · apply mul_le_mul_of_nonneg_right _ hba.le
    calc c * a ^ (r - 1) ≤ c * ξ ^ (r - 1) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow ha hξ.1.le hr1) hP.c_pos.le
      _ ≤ φ₁ ξ := hP.lower ξ hξmem
  · apply mul_le_mul_of_nonneg_right _ hba.le
    calc φ₁ ξ ≤ C * ξ ^ (r - 1) := hP.upper ξ hξmem
      _ ≤ C * b ^ (r - 1) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith [hξ.1]) hξ.2.le hr1) hP.C_pos.le

lemma le_of_le (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) : φ a ≤ φ b := by
  have := (hP.sub_bounds ha hab hb).1
  have h0 : 0 ≤ c * a ^ (r - 1) * (b - a) :=
    mul_nonneg (mul_nonneg hP.c_pos.le (rpow_nonneg ha _)) (by linarith)
  linarith

lemma nonneg (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {y : ℝ} (hy : 0 ≤ y) (hyT : y ≤ T) :
    0 ≤ φ y := by
  have := hP.le_of_le le_rfl hy hyT
  rwa [hP.zero] at this

/-- `φ(y) ≥ c 2^{-r} y^r` on `[0, T]`. -/
lemma lower_pow (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {y : ℝ} (hy : 0 ≤ y) (hyT : y ≤ T) :
    c / 2 ^ r * y ^ r ≤ φ y := by
  have h1 := (hP.sub_bounds (a := y / 2) (b := y) (by positivity) (by linarith) hyT).1
  have h2 := hP.nonneg (y := y / 2) (by positivity) (by linarith)
  have hr := hP.r_ge
  have key : c * (y / 2) ^ (r - 1) * (y - y / 2) = c / 2 ^ r * y ^ r := by
    rcases eq_or_lt_of_le hy with h | h
    · subst h; simp [zero_rpow (by linarith : r ≠ 0)]
    rw [div_rpow hy (by norm_num), show y - y / 2 = y / 2 by ring]
    have e1 : y ^ (r - 1) * y = y ^ r := by
      rw [← rpow_add_one h.ne']; ring_nf
    have e2 : (2 : ℝ) ^ (r - 1) * 2 = 2 ^ r := by
      rw [← rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
    rw [← e1, ← e2]
    field_simp
  linarith

/-- `φ(y) ≤ C y^r` on `[0, T]`. -/
lemma upper_pow (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {y : ℝ} (hy : 0 ≤ y) (hyT : y ≤ T) :
    φ y ≤ C * y ^ r := by
  have h1 := (hP.sub_bounds (a := 0) (b := y) le_rfl hy hyT).2
  rw [hP.zero, sub_zero, sub_zero] at h1
  have hr := hP.r_ge
  rcases eq_or_lt_of_le hy with h | h
  · subst h
    have : φ 0 = 0 := hP.zero
    rw [this, zero_rpow (by linarith : r ≠ 0)]; simp
  have e1 : y ^ (r - 1) * y = y ^ r := by
    rw [← rpow_add_one h.ne']; ring_nf
  calc φ y ≤ C * y ^ (r - 1) * y := h1
    _ = C * y ^ r := by rw [mul_assoc, e1]

/-- The constants of the bounds on `φ'`, `φ''`, `φ'''` in a window `[x/2, 2x]`. -/
noncomputable def windowLower (r c : ℝ) : ℝ := c / 2 ^ (r - 1)
noncomputable def windowUpper (r C : ℝ) : ℝ := C * 2 ^ (r + 3)

lemma windowLower_pos (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) : 0 < windowLower r c :=
  div_pos hP.c_pos (by positivity)

lemma windowUpper_pos (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) : 0 < windowUpper r C :=
  mul_pos hP.C_pos (by positivity)

lemma two_rpow_abs_le {e : ℝ} (he : |e| ≤ r + 3) :
    (2 : ℝ) ^ |e| ≤ 2 ^ (r + 3) :=
  rpow_le_rpow_of_exponent_le (by norm_num) he

/-- Bounds of `φ₁` in the window `[x/2, 2x]`. -/
lemma phi₁_window (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {x y : ℝ} (hx : 0 < x) (hy1 : x / 2 ≤ y)
    (hy2 : y ≤ 2 * x) (hyT : y ≤ T) :
    windowLower r c * x ^ (r - 1) ≤ φ₁ y ∧ φ₁ y ≤ windowUpper r C * x ^ (r - 1) := by
  have hr := hP.r_ge
  have hy : y ∈ Ioc 0 T := ⟨by linarith, hyT⟩
  constructor
  · calc windowLower r c * x ^ (r - 1) = c * (x / 2) ^ (r - 1) := by
          rw [windowLower, div_rpow hx.le (by norm_num)]; ring
      _ ≤ c * y ^ (r - 1) := mul_le_mul_of_nonneg_left
          (rpow_le_rpow (by positivity) hy1 (by linarith)) hP.c_pos.le
      _ ≤ φ₁ y := hP.lower y hy
  · calc φ₁ y ≤ C * y ^ (r - 1) := hP.upper y hy
      _ ≤ C * (2 ^ |r - 1| * x ^ (r - 1)) := mul_le_mul_of_nonneg_left
          (rpow_le_two_rpow_abs_mul_of_half_le hx hy1 hy2 _) hP.C_pos.le
      _ ≤ C * (2 ^ (r + 3) * x ^ (r - 1)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (two_rpow_abs_le (by rw [abs_le]; constructor <;> linarith))
            (rpow_nonneg hx.le _)) hP.C_pos.le
      _ = windowUpper r C * x ^ (r - 1) := by rw [windowUpper]; ring

lemma abs_phi₁_window (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {x y : ℝ} (hx : 0 < x)
    (hy1 : x / 2 ≤ y) (hy2 : y ≤ 2 * x) (hyT : y ≤ T) :
    |φ₁ y| ≤ windowUpper r C * x ^ (r - 1) := by
  have h := hP.phi₁_window hx hy1 hy2 hyT
  have : 0 ≤ windowLower r c * x ^ (r - 1) := mul_nonneg hP.windowLower_pos.le (rpow_nonneg hx.le _)
  rw [abs_of_nonneg (by linarith)]; exact h.2

lemma phi₂_window (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {x y : ℝ} (hx : 0 < x) (hy1 : x / 2 ≤ y)
    (hy2 : y ≤ 2 * x) (hyT : y ≤ T) : |φ₂ y| ≤ windowUpper r C * x ^ (r - 2) := by
  have hr := hP.r_ge
  calc |φ₂ y| ≤ C * y ^ (r - 2) := hP.bound₂ y ⟨by linarith, hyT⟩
    _ ≤ C * (2 ^ |r - 2| * x ^ (r - 2)) := mul_le_mul_of_nonneg_left
        (rpow_le_two_rpow_abs_mul_of_half_le hx hy1 hy2 _) hP.C_pos.le
    _ ≤ C * (2 ^ (r + 3) * x ^ (r - 2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (two_rpow_abs_le (by rw [abs_le]; constructor <;> linarith))
          (rpow_nonneg hx.le _)) hP.C_pos.le
    _ = windowUpper r C * x ^ (r - 2) := by rw [windowUpper]; ring

lemma phi₃_window (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {x y : ℝ} (hx : 0 < x) (hy1 : x / 2 ≤ y)
    (hy2 : y ≤ 2 * x) (hyT : y ≤ T) : |φ₃ y| ≤ windowUpper r C * x ^ (r - 3) := by
  have hr := hP.r_ge
  calc |φ₃ y| ≤ C * y ^ (r - 3) := hP.bound₃ y ⟨by linarith, hyT⟩
    _ ≤ C * (2 ^ |r - 3| * x ^ (r - 3)) := mul_le_mul_of_nonneg_left
        (rpow_le_two_rpow_abs_mul_of_half_le hx hy1 hy2 _) hP.C_pos.le
    _ ≤ C * (2 ^ (r + 3) * x ^ (r - 3)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (two_rpow_abs_le (by rw [abs_le]; constructor <;> linarith))
          (rpow_nonneg hx.le _)) hP.C_pos.le
    _ = windowUpper r C * x ^ (r - 3) := by rw [windowUpper]; ring

/-- Increments of `φ` in the window: `c₁ x^{r-1} (b - a) ≤ φ(b) - φ(a) ≤ C₁ x^{r-1} (b - a)`. -/
lemma sub_window (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {x a b : ℝ} (hx : 0 < x) (ha : x / 2 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 2 * x) (hbT : b ≤ T) :
    windowLower r c * x ^ (r - 1) * (b - a) ≤ φ b - φ a ∧ φ b - φ a ≤ windowUpper r C * x ^ (r - 1) * (b - a) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ φ₁ h
    (hP.cont.mono (Icc_subset_Icc (by linarith) hbT))
    (fun y hy => hP.deriv₀ y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hba : 0 < b - a := sub_pos.mpr h
  have heq : φ b - φ a = φ₁ ξ * (b - a) := by rw [hξeq]; field_simp
  have hw := hP.phi₁_window (y := ξ) hx (by linarith [hξ.1]) (by linarith [hξ.2]) (by linarith [hξ.2])
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_right hw.1 hba.le, mul_le_mul_of_nonneg_right hw.2 hba.le⟩

/-- Increments of `φ₁` in the window. -/
lemma abs_sub_phi₁_window (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {x a b : ℝ} (hx : 0 < x)
    (ha : x / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * x) (hbT : b ≤ T) :
    |φ₁ b - φ₁ a| ≤ windowUpper r C * x ^ (r - 2) * (b - a) := by
  apply abs_sub_le_of_abs_hasDerivAt_le hab
  · exact hP.cont₁.mono (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  · exact fun y hy => hP.deriv₁ y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · exact fun y hy => hP.phi₂_window hx (by linarith [hy.1]) (by linarith [hy.2])
      (by linarith [hy.2])

/-- Increments of `φ₂` in the window. -/
lemma abs_sub_phi₂_window (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {x a b : ℝ} (hx : 0 < x)
    (ha : x / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * x) (hbT : b ≤ T) :
    |φ₂ b - φ₂ a| ≤ windowUpper r C * x ^ (r - 3) * (b - a) := by
  apply abs_sub_le_of_abs_hasDerivAt_le hab
  · exact hP.cont₂.mono (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  · exact fun y hy => hP.deriv₂ y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · exact fun y hy => hP.phi₃_window hx (by linarith [hy.1]) (by linarith [hy.2])
      (by linarith [hy.2])

end PhiData

/-! ### Kernel estimates -/

/-- `K_{α+1}' = K_α` at positive arguments. -/
lemma hasDerivAt_kernelInt_of_pos (hα : 0 < α) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (kernelInt α) (kernel α v) v := by
  have h := (hasDerivAt_rpow_const (p := α) (Or.inl hv.ne')).div_const (Gamma (α + 1))
  have hfun : kernelInt α = fun x => x ^ α / Gamma (α + 1) := rfl
  rw [hfun]
  convert h using 1
  rw [kernel, Gamma_add_one hα.ne']
  have := (Gamma_pos_of_pos hα).ne'
  field_simp

lemma continuous_kernelInt_of_pos (hα : 0 < α) : Continuous (kernelInt α) :=
  (continuous_rpow_const hα.le).div_const _

/-- `d/dy K_{α+1}(a - y) = -K_α(a - y)` for `y < a`. -/
lemma hasDerivAt_kernelInt_const_sub (hα : 0 < α) {a y : ℝ} (h : 0 < a - y) :
    HasDerivAt (fun y => kernelInt α (a - y)) (-kernel α (a - y)) y := by
  exact HasDerivAt.comp_const_sub a y (hasDerivAt_kernelInt_of_pos hα h)

namespace PhiData

variable {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}

/-- `φ` is strictly increasing on `[0, T]`. -/
lemma lt_of_lt (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ T) : φ a < φ b := by
  have hm : 0 < (a + b) / 2 := by linarith
  have h1 := (hP.sub_bounds (a := (a + b) / 2) (b := b) hm.le (by linarith) hb).1
  have h2 := hP.le_of_le ha (show a ≤ (a + b) / 2 by linarith) (by linarith)
  have h3 : 0 < c * ((a + b) / 2) ^ (r - 1) * (b - (a + b) / 2) :=
    mul_pos (mul_pos hP.c_pos (rpow_pos_of_pos hm _)) (by linarith)
  linarith

/-- Nodes `t_j = φ(jτ)` are nondecreasing. -/
lemma node_mono (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {τ : ℝ} (hτ : 0 < τ) {t : ℕ → ℝ} {K : ℕ}
    (ht : ∀ j ≤ K, t j = φ (j * τ)) (hKT : (K : ℝ) * τ ≤ T) {i j : ℕ} (hij : i ≤ j)
    (hjK : j ≤ K) : t i ≤ t j := by
  rw [ht i (hij.trans hjK), ht j hjK]
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hjK' : (j : ℝ) ≤ K := by exact_mod_cast hjK
  exact hP.le_of_le (by positivity) (mul_le_mul_of_nonneg_right hij' hτ.le)
    ((mul_le_mul_of_nonneg_right hjK' hτ.le).trans hKT)

/-- Nodes `t_j = φ(jτ)` are strictly increasing. -/
lemma node_strictMono (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {τ : ℝ} (hτ : 0 < τ) {t : ℕ → ℝ}
    {K : ℕ} (ht : ∀ j ≤ K, t j = φ (j * τ)) (hKT : (K : ℝ) * τ ≤ T) {i j : ℕ} (hij : i < j)
    (hjK : j ≤ K) : t i < t j := by
  rw [ht i (hij.le.trans hjK), ht j hjK]
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hjK' : (j : ℝ) ≤ K := by exact_mod_cast hjK
  exact hP.lt_of_lt (by positivity) (mul_lt_mul_of_pos_right hij' hτ)
    ((mul_le_mul_of_nonneg_right hjK' hτ.le).trans hKT)

/-- **History term.** For the rows `n, n+1, n+2` and the cells `i < p < n`, the second
differences of the AB1 weights in the row index have total size at most
`τ²/Γ(α) ((1-α) A₁² δ^{α-2} + A₂ δ^{α-1})`, where `δ = t_n - t_p`,
`A₁ = C₁ x^{r-1}`, `A₂ = C₁ x^{r-2}` and `x = (n+1)τ`. -/
lemma hist_bound (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα0 : 0 < α) (hα1 : α < 1) {τ : ℝ}
    (hτ : 0 < τ) {t : ℕ → ℝ} {n p : ℕ} (ht : ∀ j ≤ n + 2, t j = φ (j * τ))
    (hnT : ((n : ℝ) + 2) * τ ≤ T) (hn : 1 ≤ n) (hpn : p < n) :
    ∑ i ∈ Finset.range p,
        |ab1Weight α t (n + 2) i - 2 * ab1Weight α t (n + 1) i + ab1Weight α t n i| ≤
      τ ^ 2 / Gamma α * ((1 - α) * (windowUpper r C * (((n : ℝ) + 1) * τ) ^ (r - 1)) ^ 2 *
          (t n - t p) ^ (α - 2) +
        windowUpper r C * (((n : ℝ) + 1) * τ) ^ (r - 2) * (t n - t p) ^ (α - 1)) := by
  -- notation
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = ((n : ℝ) + 1) * τ := ⟨_, rfl⟩
  rw [← hxdef]
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = windowUpper r C * x ^ (r - 1) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = windowUpper r C * x ^ (r - 2) := ⟨_, rfl⟩
  rw [← hA₁, ← hA₂]
  have hx : 0 < x := by rw [hxdef]; positivity
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hKT : ((n + 2 : ℕ) : ℝ) * τ ≤ T := by push_cast; exact hnT
  have hmono : ∀ i j, i ≤ j → j ≤ n + 2 → t i ≤ t j := fun i j hij hj =>
    hP.node_mono hτ ht hKT hij hj
  have htn : t n = φ (x - τ) := by rw [ht n (by omega)]; congr 1; rw [hxdef]; ring
  have htn1 : t (n + 1) = φ x := by
    rw [ht (n + 1) (by omega)]; congr 1; rw [hxdef]; push_cast; ring
  have htn2 : t (n + 2) = φ (x + τ) := by
    rw [ht (n + 2) le_rfl]; congr 1; rw [hxdef]; push_cast; ring
  have ht0 : t 0 = 0 := by rw [ht 0 (by omega)]; simp [hP.zero]
  have hpn' : t p < t n := hP.node_strictMono hτ ht hKT hpn (by omega)
  have hlo : 0 ≤ x - τ := by rw [hxdef]; nlinarith
  have hhi : x + τ ≤ T := by rw [hxdef]; linarith
  have hwin : x / 2 ≤ x - τ := by rw [hxdef]; nlinarith
  have hwin2 : x + τ ≤ 2 * x := by rw [hxdef]; nlinarith
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; exact mul_nonneg hP.windowUpper_pos.le (rpow_nonneg hx.le _)
  have hA₂0 : 0 ≤ A₂ := by rw [hA₂]; exact mul_nonneg hP.windowUpper_pos.le (rpow_nonneg hx.le _)
  -- the functions
  let Γf : ℝ → ℝ := fun y => kernelInt α (t (n + 2) - y) - 2 * kernelInt α (t (n + 1) - y) +
    kernelInt α (t n - y)
  let Ef : ℝ → ℝ := fun y => τ ^ 2 / Gamma α * ((1 - α) * A₁ ^ 2 * (t n - y) ^ (α - 2) +
    A₂ * (t n - y) ^ (α - 1))
  have hweight : ∀ i, ab1Weight α t (n + 2) i - 2 * ab1Weight α t (n + 1) i +
      ab1Weight α t n i = Γf (t i) - Γf (t (i + 1)) := by
    intro i; simp only [ab1Weight, Γf]; ring
  have hcell : ∀ i < p, |Γf (t (i + 1)) - Γf (t i)| ≤ Ef (t (i + 1)) - Ef (t i) := by
    intro i hi
    have hab : t i ≤ t (i + 1) := hmono i (i + 1) (by omega) (by omega)
    have hbp : t (i + 1) ≤ t p := hmono (i + 1) p hi (by omega)
    have hpos : ∀ y ∈ Icc (t i) (t (i + 1)), 0 < t n - y := fun y hy => by linarith [hy.2]
    refine abs_sub_le_sub_of_abs_hasDerivAt_le (f' := fun y => -kernel α (t (n + 2) - y) +
        2 * kernel α (t (n + 1) - y) - kernel α (t n - y))
      (F' := fun y => τ ^ 2 / Gamma α * ((1 - α) * A₁ ^ 2 * (-1 * (α - 2) *
        (t n - y) ^ (α - 2 - 1)) + A₂ * (-1 * (α - 1) * (t n - y) ^ (α - 1 - 1)))) hab
      ?_ ?_ ?_ ?_ ?_
    · have hk := continuous_kernelInt_of_pos hα0
      exact (((hk.comp (continuous_const.sub continuous_id)).sub (continuous_const.mul
        (hk.comp (continuous_const.sub continuous_id)))).add
        (hk.comp (continuous_const.sub continuous_id))).continuousOn
    · intro y hy
      have hy1 : 0 < t n - y := hpos y (Ioo_subset_Icc_self hy)
      have hy2 : 0 < t (n + 1) - y := by linarith [hmono n (n + 1) (by omega) (by omega)]
      have hy3 : 0 < t (n + 2) - y := by linarith [hmono (n + 1) (n + 2) (by omega) le_rfl]
      have := ((hasDerivAt_kernelInt_const_sub hα0 hy3).sub
        ((hasDerivAt_kernelInt_const_sub hα0 hy2).const_mul 2)).add
        (hasDerivAt_kernelInt_const_sub hα0 hy1)
      convert this using 1; ring
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.add
      · exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
          (fun y hy => Or.inl (hpos y hy).ne'))
      · exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
          (fun y hy => Or.inl (hpos y hy).ne'))
    · intro y hy
      have hy1 : 0 < t n - y := hpos y (Ioo_subset_Icc_self hy)
      have d1 := ((hasDerivAt_id' y).const_sub (t n)).rpow_const (p := α - 2) (Or.inl hy1.ne')
      have d2 := ((hasDerivAt_id' y).const_sub (t n)).rpow_const (p := α - 1) (Or.inl hy1.ne')
      exact ((d1.const_mul ((1 - α) * A₁ ^ 2)).add (d2.const_mul A₂)).const_mul (τ ^ 2 / Gamma α)
    · intro y hy
      have hy1 : 0 < t n - y := hpos y (Ioo_subset_Icc_self hy)
      have hyp : y ≤ t p := hy.2.le.trans hbp
      -- the second difference in `z` of `(φ z - y)^(α-1)`
      have key := abs_rpow_comp_second_diff_le (ψ := fun z => φ z - y) (ψ₁ := φ₁) (ψ₂ := φ₂)
        (a := x) (δ := t n - y) (A₁ := A₁) (A₂ := A₂) (γ := α - 1) hτ hy1 (by linarith)
        ((hP.cont.mono (Icc_subset_Icc hlo hhi)).sub continuousOn_const)
        (fun z hz => (hP.deriv₀ z ⟨by linarith [hz.1], by linarith [hz.2]⟩).sub_const y)
        (fun z hz => hP.deriv₁ z ⟨by linarith [hz.1], by linarith [hz.2]⟩)
        (fun z hz => by
          have := hP.le_of_le hlo hz.1 (hz.2.trans hhi)
          rw [htn]; linarith)
        (fun z hz => by
          rw [hA₁]
          exact hP.abs_phi₁_window hx (by linarith [hz.1]) (by linarith [hz.2])
            (by linarith [hz.2]))
        (fun z hz => by
          rw [hA₂]
          exact hP.phi₂_window hx (by linarith [hz.1]) (by linarith [hz.2])
            (by linarith [hz.2]))
      have hexp : -kernel α (t (n + 2) - y) + 2 * kernel α (t (n + 1) - y) -
          kernel α (t n - y) = -((φ (x + τ) - y) ^ (α - 1) - 2 * (φ x - y) ^ (α - 1) +
            (φ (x - τ) - y) ^ (α - 1)) / Gamma α := by
        rw [htn, htn1, htn2]; simp only [kernel]; ring
      rw [hexp, abs_div, abs_neg, abs_of_pos hΓ, div_le_iff₀ hΓ]
      refine key.trans (le_of_eq ?_)
      have e1 : |(α - 1) * (α - 1 - 1)| = (1 - α) * (2 - α) := by
        rw [abs_of_pos (by nlinarith)]; ring
      have e2 : |α - 1| = 1 - α := by rw [abs_of_neg (by linarith)]; ring
      rw [e1, e2, show α - 1 - 2 = α - 2 - 1 by ring]
      field_simp
      ring
  calc ∑ i ∈ Finset.range p,
        |ab1Weight α t (n + 2) i - 2 * ab1Weight α t (n + 1) i + ab1Weight α t n i|
      = ∑ i ∈ Finset.range p, |Γf (t (i + 1)) - Γf (t i)| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hweight, abs_sub_comm]
    _ ≤ ∑ i ∈ Finset.range p, (Ef (t (i + 1)) - Ef (t i)) :=
        Finset.sum_le_sum fun i hi => hcell i (Finset.mem_range.mp hi)
    _ = Ef (t p) - Ef (t 0) := Finset.sum_range_sub (fun i => Ef (t i)) p
    _ ≤ Ef (t p) := by
        have : 0 ≤ Ef (t 0) := by
          simp only [Ef, ht0, sub_zero]
          have htn0 : 0 < t n := by
            have := hP.node_strictMono hτ ht hKT (show 0 < n by omega) (by omega)
            rwa [ht0] at this
          apply mul_nonneg (div_nonneg (sq_nonneg τ) hΓ.le)
          apply add_nonneg
          · exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (rpow_nonneg htn0.le _)
          · exact mul_nonneg hA₂0 (rpow_nonneg htn0.le _)
        linarith


/-- A single AB1 weight: for `a ≤ b < m`,
`K_{α+1}(m - a) - K_{α+1}(m - b) ≤ (m - b)^{α-1}/Γ(α) (b - a)`. -/
lemma kernelInt_sub_le (hα0 : 0 < α) (hα1 : α < 1) {a b m : ℝ} (hab : a ≤ b) (hbm : b < m) :
    |kernelInt α (m - a) - kernelInt α (m - b)| ≤ (m - b) ^ (α - 1) / Gamma α * (b - a) := by
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have key := abs_rpow_comp_sub_le (ψ := fun y => m - y) (ψ' := fun _ => -1) (a := a) (b := b)
    (δ := m - b) (A₁ := 1) (γ := α) hab (by linarith) hα1.le
    (continuousOn_const.sub continuousOn_id)
    (fun y _ => by simpa using (hasDerivAt_id' y).const_sub m)
    (fun y hy => by linarith [hy.2]) (fun y _ => by simp)
  have hG : Gamma (α + 1) = α * Gamma α := Gamma_add_one hα0.ne'
  simp only [kernelInt]
  rw [← sub_div, abs_div, abs_of_pos (Gamma_add_one_pos hα0), abs_sub_comm, div_le_iff₀
    (Gamma_add_one_pos hα0)]
  refine key.trans (le_of_eq ?_)
  rw [abs_of_pos hα0, hG]
  field_simp

/-- **Aligned first differences of the cumulative weights.** With `x = (n+1)τ` and the lag
`s = (n - j)τ`, `|K_{α+1}(t_{n+2} - t_{j+2}) - K_{α+1}(t_{n+1} - t_{j+1})| ≤
τ/Γ(α) (c₁ x^{r-1} s)^{α-1} C₁ x^{r-2} s`. -/
lemma theta_diff_bound (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα0 : 0 < α) (hα1 : α < 1) {τ x : ℝ}
    (hτ : 0 < τ) {t : ℕ → ℝ} {n j : ℕ} (ht : ∀ i ≤ n + 2, t i = φ (i * τ))
    (hnT : ((n : ℝ) + 2) * τ ≤ T) (hxdef : x = ((n : ℝ) + 1) * τ) (hjn : j + 1 ≤ n)
    (hwin : x / 2 ≤ ((j : ℝ) + 1) * τ) :
    |kernelInt α (t (n + 2) - t (j + 2)) - kernelInt α (t (n + 1) - t (j + 1))| ≤
      τ / Gamma α * (windowLower r c * x ^ (r - 1) * (((n : ℝ) - j) * τ)) ^ (α - 1) *
        (windowUpper r C * x ^ (r - 2) * (((n : ℝ) - j) * τ)) := by
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hx : 0 < x := by rw [hxdef]; positivity
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  set s : ℝ := ((n : ℝ) - j) * τ with hs
  have hspos : 0 < s := by rw [hs]; nlinarith
  set y₀ : ℝ := ((j : ℝ) + 1) * τ with hy₀
  have hxs : x - y₀ = s := by rw [hxdef, hy₀, hs]; ring
  have hy₀pos : 0 < y₀ := by rw [hy₀]; positivity
  have hτx : τ ≤ x := by rw [hxdef]; nlinarith
  have hxT : x + τ ≤ T := by rw [hxdef]; linarith
  have hδ : 0 < windowLower r c * x ^ (r - 1) * s :=
    mul_pos (mul_pos hP.windowLower_pos (rpow_pos_of_pos hx _)) hspos
  have key := abs_rpow_comp_sub_le (ψ := fun ε => φ (x + ε) - φ (y₀ + ε))
    (ψ' := fun ε => φ₁ (x + ε) - φ₁ (y₀ + ε)) (a := 0) (b := τ)
    (δ := windowLower r c * x ^ (r - 1) * s) (A₁ := windowUpper r C * x ^ (r - 2) * s) (γ := α) hτ.le hδ hα1.le
    (by
      apply ContinuousOn.sub
      · refine hP.cont.comp (continuousOn_const.add continuousOn_id) ?_
        intro ε hε; simp only [mem_Icc] at hε ⊢; constructor <;> linarith
      · refine hP.cont.comp (continuousOn_const.add continuousOn_id) ?_
        intro ε hε; simp only [mem_Icc] at hε ⊢; constructor <;> linarith)
    (fun ε hε => (HasDerivAt.comp_const_add x ε (hP.deriv₀ (x + ε)
      ⟨by linarith [hε.1], by linarith [hε.2]⟩)).sub (HasDerivAt.comp_const_add y₀ ε
        (hP.deriv₀ (y₀ + ε) ⟨by linarith [hε.1], by linarith [hε.2]⟩)))
    (fun ε hε => by
      have h := (hP.sub_window (x := x) (a := y₀ + ε) (b := x + ε) hx (by linarith [hε.1])
        (by linarith) (by linarith [hε.2]) (by linarith [hε.2])).1
      rw [show x + ε - (y₀ + ε) = s by linarith] at h
      exact h)
    (fun ε hε => by
      have h := hP.abs_sub_phi₁_window (x := x) (a := y₀ + ε) (b := x + ε) hx
        (by linarith [hε.1]) (by linarith) (by linarith [hε.2]) (by linarith [hε.2])
      rw [show x + ε - (y₀ + ε) = s by linarith] at h
      exact h)
  have e2 : t (n + 2) - t (j + 2) = φ (x + τ) - φ (y₀ + τ) := by
    rw [ht (n + 2) le_rfl, ht (j + 2) (by omega)]; push_cast
    congr 2 <;> [rw [hxdef]; rw [hy₀]] <;> ring
  have e1 : t (n + 1) - t (j + 1) = φ (x + 0) - φ (y₀ + 0) := by
    rw [ht (n + 1) (by omega), ht (j + 1) (by omega)]; push_cast
    congr 2 <;> [rw [hxdef]; rw [hy₀]] <;> ring
  have hG : Gamma (α + 1) = α * Gamma α := Gamma_add_one hα0.ne'
  rw [e2, e1]
  simp only [kernelInt]
  rw [← sub_div, abs_div, abs_of_pos (Gamma_add_one_pos hα0), div_le_iff₀
    (Gamma_add_one_pos hα0)]
  refine key.trans (le_of_eq ?_)
  rw [abs_of_pos hα0, hG, sub_zero]
  field_simp

/-- **Aligned second differences of the cumulative weights.** With `x = (n+1)τ` and the lag
`s = (n - j)τ`, `|K_{α+1}(t_{n+2} - t_{j+2}) - 2K_{α+1}(t_{n+1} - t_{j+1}) + K_{α+1}(t_n - t_j)|
≤ τ²/Γ(α+1) (α(1-α) δ^{α-2} A₁² + α δ^{α-1} A₂)` with `δ = c₁ x^{r-1} s`,
`A₁ = C₁ x^{r-2} s` and `A₂ = C₁ x^{r-3} s`. -/
lemma theta_second_diff_bound (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα0 : 0 < α) (hα1 : α < 1)
    {τ x : ℝ} (hτ : 0 < τ) {t : ℕ → ℝ} {n j : ℕ} (ht : ∀ i ≤ n + 2, t i = φ (i * τ))
    (hnT : ((n : ℝ) + 2) * τ ≤ T) (hxdef : x = ((n : ℝ) + 1) * τ) (hjn : j + 1 ≤ n)
    (hwin : x / 2 ≤ (j : ℝ) * τ) :
    |kernelInt α (t (n + 2) - t (j + 2)) - 2 * kernelInt α (t (n + 1) - t (j + 1)) +
        kernelInt α (t n - t j)| ≤
      τ ^ 2 / Gamma (α + 1) * (α * (1 - α) * (windowLower r c * x ^ (r - 1) * (((n : ℝ) - j) * τ)) ^
          (α - 2) * (windowUpper r C * x ^ (r - 2) * (((n : ℝ) - j) * τ)) ^ 2 +
        α * (windowLower r c * x ^ (r - 1) * (((n : ℝ) - j) * τ)) ^ (α - 1) *
          (windowUpper r C * x ^ (r - 3) * (((n : ℝ) - j) * τ))) := by
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_add_one_pos hα0
  have hx : 0 < x := by rw [hxdef]; positivity
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  set s : ℝ := ((n : ℝ) - j) * τ with hs
  have hspos : 0 < s := by rw [hs]; nlinarith
  set y₀ : ℝ := ((j : ℝ) + 1) * τ with hy₀
  have hxs : x - y₀ = s := by rw [hxdef, hy₀, hs]; ring
  have hy₀τ : y₀ - τ = (j : ℝ) * τ := by rw [hy₀]; ring
  have hτx : τ ≤ x := by rw [hxdef]; nlinarith
  have hxT : x + τ ≤ T := by rw [hxdef]; linarith
  have hδ : 0 < windowLower r c * x ^ (r - 1) * s :=
    mul_pos (mul_pos hP.windowLower_pos (rpow_pos_of_pos hx _)) hspos
  have key := abs_rpow_comp_second_diff_le (ψ := fun ε => φ (x + ε) - φ (y₀ + ε))
    (ψ₁ := fun ε => φ₁ (x + ε) - φ₁ (y₀ + ε)) (ψ₂ := fun ε => φ₂ (x + ε) - φ₂ (y₀ + ε))
    (a := 0) (h := τ) (δ := windowLower r c * x ^ (r - 1) * s) (A₁ := windowUpper r C * x ^ (r - 2) * s)
    (A₂ := windowUpper r C * x ^ (r - 3) * s) (γ := α) hτ hδ hα1.le
    (by
      apply ContinuousOn.sub
      · refine hP.cont.comp (continuousOn_const.add continuousOn_id) ?_
        intro ε hε; simp only [mem_Icc] at hε ⊢; constructor <;> linarith
      · refine hP.cont.comp (continuousOn_const.add continuousOn_id) ?_
        intro ε hε; simp only [mem_Icc] at hε ⊢; constructor <;> nlinarith)
    (fun ε hε => (HasDerivAt.comp_const_add x ε (hP.deriv₀ (x + ε)
      ⟨by linarith [hε.1], by linarith [hε.2]⟩)).sub (HasDerivAt.comp_const_add y₀ ε
        (hP.deriv₀ (y₀ + ε) ⟨by nlinarith [hε.1], by linarith [hε.2]⟩)))
    (fun ε hε => (HasDerivAt.comp_const_add x ε (hP.deriv₁ (x + ε)
      ⟨by linarith [hε.1], by linarith [hε.2]⟩)).sub (HasDerivAt.comp_const_add y₀ ε
        (hP.deriv₁ (y₀ + ε) ⟨by nlinarith [hε.1], by linarith [hε.2]⟩)))
    (fun ε hε => by
      have h := (hP.sub_window (x := x) (a := y₀ + ε) (b := x + ε) hx (by linarith [hε.1])
        (by linarith) (by linarith [hε.2]) (by linarith [hε.2])).1
      rw [show x + ε - (y₀ + ε) = s by linarith] at h
      exact h)
    (fun ε hε => by
      have h := hP.abs_sub_phi₁_window (x := x) (a := y₀ + ε) (b := x + ε) hx
        (by linarith [hε.1]) (by linarith) (by linarith [hε.2]) (by linarith [hε.2])
      rw [show x + ε - (y₀ + ε) = s by linarith] at h
      exact h)
    (fun ε hε => by
      have h := hP.abs_sub_phi₂_window (x := x) (a := y₀ + ε) (b := x + ε) hx
        (by linarith [hε.1]) (by linarith) (by linarith [hε.2]) (by linarith [hε.2])
      rw [show x + ε - (y₀ + ε) = s by linarith] at h
      exact h)
  have e2 : t (n + 2) - t (j + 2) = φ (x + (0 + τ)) - φ (y₀ + (0 + τ)) := by
    rw [ht (n + 2) le_rfl, ht (j + 2) (by omega)]; push_cast
    congr 2 <;> [rw [hxdef]; rw [hy₀]] <;> ring
  have e1 : t (n + 1) - t (j + 1) = φ (x + 0) - φ (y₀ + 0) := by
    rw [ht (n + 1) (by omega), ht (j + 1) (by omega)]; push_cast
    congr 2 <;> [rw [hxdef]; rw [hy₀]] <;> ring
  have e0 : t n - t j = φ (x + (0 - τ)) - φ (y₀ + (0 - τ)) := by
    rw [ht n (by omega), ht j (by omega)]
    congr 2 <;> [rw [hxdef]; rw [hy₀]] <;> ring
  rw [e2, e1, e0]
  simp only [kernelInt]
  rw [show ∀ a b c : ℝ, a / Gamma (α + 1) - 2 * (b / Gamma (α + 1)) + c / Gamma (α + 1) =
    (a - 2 * b + c) / Gamma (α + 1) from fun a b c => by ring, abs_div, abs_of_pos hΓ1,
    div_le_iff₀ hΓ1]
  refine key.trans (le_of_eq ?_)
  have e3 : |α * (α - 1)| = α * (1 - α) := by
    rw [abs_of_neg (by nlinarith)]; ring
  rw [e3, abs_of_pos hα0]
  field_simp

/-- **Second differences in the column.** For a row `m` and the columns `p, p+1, p+2` in the
window of `x`, `|A_{m,p} - A_{m,p+1}| ≤ τ²/Γ(α+1) (α(1-α) δ^{α-2} A₁² + α δ^{α-1} A₂)` with
`δ = t_m - t_{p+2}`, `A₁ = C₁ x^{r-1}` and `A₂ = C₁ x^{r-2}`. -/
lemma weight_col_second_diff (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα0 : 0 < α) (hα1 : α < 1)
    {τ x : ℝ} (hτ : 0 < τ) {t : ℕ → ℝ} {m p : ℕ} (hx : 0 < x)
    (ht : ∀ i ≤ m, t i = φ (i * τ)) (hmT : (m : ℝ) * τ ≤ T) (hpm : p + 2 < m)
    (hwin1 : x / 2 ≤ (p : ℝ) * τ) (hwin2 : ((p : ℝ) + 2) * τ ≤ 2 * x) :
    |ab1Weight α t m p - ab1Weight α t m (p + 1)| ≤
      τ ^ 2 / Gamma (α + 1) * (α * (1 - α) * (t m - t (p + 2)) ^ (α - 2) *
          (windowUpper r C * x ^ (r - 1)) ^ 2 + α * (t m - t (p + 2)) ^ (α - 1) * (windowUpper r C * x ^ (r - 2))) := by
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_add_one_pos hα0
  have hpm' : (p : ℝ) + 2 < m := by exact_mod_cast hpm
  have hp2T : ((p : ℝ) + 2) * τ ≤ T := (mul_le_mul_of_nonneg_right hpm'.le hτ.le).trans hmT
  set a : ℝ := ((p : ℝ) + 1) * τ with ha
  have hδ : 0 < t m - t (p + 2) := by
    have := hP.node_strictMono hτ ht hmT hpm le_rfl
    linarith
  have htp2 : t (p + 2) = φ (a + τ) := by
    rw [ht (p + 2) (by omega)]; push_cast; congr 1; rw [ha]; ring
  have key := abs_rpow_comp_second_diff_le (ψ := fun y => t m - φ y) (ψ₁ := fun y => -φ₁ y)
    (ψ₂ := fun y => -φ₂ y) (a := a) (h := τ) (δ := t m - t (p + 2))
    (A₁ := windowUpper r C * x ^ (r - 1)) (A₂ := windowUpper r C * x ^ (r - 2)) (γ := α) hτ hδ hα1.le
    (continuousOn_const.sub (hP.cont.mono (fun y hy => ⟨by nlinarith [hy.1], by
      rw [ha] at hy; linarith [hy.2]⟩)))
    (fun y hy => (hP.deriv₀ y ⟨by nlinarith [hy.1], by rw [ha] at hy; linarith [hy.2]⟩).const_sub _)
    (fun y hy => (hP.deriv₁ y ⟨by nlinarith [hy.1], by rw [ha] at hy; linarith [hy.2]⟩).neg)
    (fun y hy => by
      have := hP.le_of_le (by nlinarith [hy.1]) hy.2 (by rw [ha]; linarith)
      rw [htp2]; linarith)
    (fun y hy => by
      rw [abs_neg]
      exact hP.abs_phi₁_window hx (by rw [ha] at hy; linarith [hy.1])
        (by rw [ha] at hy; linarith [hy.2]) (by rw [ha] at hy; linarith [hy.2]))
    (fun y hy => by
      rw [abs_neg]
      exact hP.phi₂_window hx (by rw [ha] at hy; linarith [hy.1])
        (by rw [ha] at hy; linarith [hy.2]) (by rw [ha] at hy; linarith [hy.2]))
  have e0 : t p = φ (a - τ) := by rw [ht p (by omega)]; congr 1; rw [ha]; ring
  have e1 : t (p + 1) = φ a := by rw [ht (p + 1) (by omega)]; push_cast; rw [ha]
  simp only [ab1Weight]
  rw [show p + 1 + 1 = p + 2 by ring, htp2, e1, e0]
  rw [show kernelInt α (t m - φ (a - τ)) - kernelInt α (t m - φ a) -
      (kernelInt α (t m - φ a) - kernelInt α (t m - φ (a + τ))) =
      ((t m - φ (a + τ)) ^ α - 2 * (t m - φ a) ^ α + (t m - φ (a - τ)) ^ α) / Gamma (α + 1) by
    simp only [kernelInt]; ring, abs_div, abs_of_pos hΓ1, div_le_iff₀ hΓ1]
  refine key.trans (le_of_eq ?_)
  have e3 : |α * (α - 1)| = α * (1 - α) := by
    rw [abs_of_neg (by nlinarith)]; ring
  rw [e3, abs_of_pos hα0, htp2]
  field_simp

/-- **First differences in the row.** For the rows `n+1, n+2` and the column `p+1`, with
`x = (n+1)τ`, `|A_{n+2,p+1} - A_{n+1,p+1}| ≤ τ C₁ x^{r-1} (1-α) δ^{α-2} h_{p+1} / Γ(α)` where
`δ = t_{n+1} - t_{p+2}` and `h_{p+1} = t_{p+2} - t_{p+1}`. -/
lemma weight_row_diff (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα0 : 0 < α) (hα1 : α < 1)
    {τ x : ℝ} (hτ : 0 < τ) {t : ℕ → ℝ} {n p : ℕ} (ht : ∀ i ≤ n + 2, t i = φ (i * τ))
    (hnT : ((n : ℝ) + 2) * τ ≤ T) (hxdef : x = ((n : ℝ) + 1) * τ) (hpn : p + 2 < n + 1) :
    |ab1Weight α t (n + 2) (p + 1) - ab1Weight α t (n + 1) (p + 1)| ≤
      τ * (windowUpper r C * x ^ (r - 1) * ((1 - α) * (t (n + 1) - t (p + 2)) ^ (α - 2) *
        (t (p + 2) - t (p + 1)) / Gamma α)) := by
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hx : 0 < x := by rw [hxdef]; positivity
  have hKT : ((n + 2 : ℕ) : ℝ) * τ ≤ T := by push_cast; exact hnT
  have hδ : 0 < t (n + 1) - t (p + 2) := by
    have := hP.node_strictMono hτ ht hKT hpn (by omega)
    linarith
  have h12 : t (p + 1) ≤ t (p + 2) := hP.node_mono hτ ht hKT (by omega) (by omega)
  have htn1 : t (n + 1) = φ x := by
    rw [ht (n + 1) (by omega)]; push_cast; rw [hxdef]
  have htn2 : t (n + 2) = φ (x + τ) := by
    rw [ht (n + 2) le_rfl]; push_cast; rw [hxdef]; ring_nf
  have hxT : x + τ ≤ T := by rw [hxdef]; linarith
  have hlow : ∀ z ∈ Icc x (x + τ), t (n + 1) - t (p + 2) ≤ φ z - t (p + 2) := fun z hz => by
    have := hP.le_of_le hx.le hz.1 (hz.2.trans hxT)
    rw [htn1]; linarith
  set Ψ : ℝ → ℝ := fun z => kernelInt α (φ z - t (p + 1)) - kernelInt α (φ z - t (p + 2))
    with hΨ
  have key := abs_sub_le_of_abs_hasDerivAt_le (g := Ψ)
    (g' := fun z => kernel α (φ z - t (p + 1)) * φ₁ z - kernel α (φ z - t (p + 2)) * φ₁ z)
    (a := x) (b := x + τ)
    (B := windowUpper r C * x ^ (r - 1) * ((1 - α) * (t (n + 1) - t (p + 2)) ^ (α - 2) *
        (t (p + 2) - t (p + 1)) / Gamma α)) (by linarith)
    (by
      have hk := continuous_kernelInt_of_pos hα0
      exact ((hk.comp_continuousOn ((hP.cont.mono (Icc_subset_Icc hx.le hxT)).sub
        continuousOn_const)).sub (hk.comp_continuousOn ((hP.cont.mono
        (Icc_subset_Icc hx.le hxT)).sub continuousOn_const))))
    (fun z hz => by
      have hzT : z ∈ Ioo 0 T := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hl := hlow z (Ioo_subset_Icc_self hz)
      have h1 : 0 < φ z - t (p + 1) := by linarith
      have h2 : 0 < φ z - t (p + 2) := by linarith
      have d1 := (hasDerivAt_kernelInt_of_pos hα0 h1).comp z ((hP.deriv₀ z hzT).sub_const _)
      have d2 := (hasDerivAt_kernelInt_of_pos hα0 h2).comp z ((hP.deriv₀ z hzT).sub_const _)
      exact d1.sub d2)
    (fun z hz => by
      have hl := hlow z (Ioo_subset_Icc_self hz)
      have hφ₁ := hP.abs_phi₁_window (y := z) hx (by linarith [hz.1]) (by
        rw [hxdef] at hz ⊢; nlinarith [hz.2]) (by linarith [hz.2])
      -- the kernel difference, by the first-difference bound for `(φ z - y)^(α-1)`
      have hkd := abs_rpow_comp_sub_le (ψ := fun y => φ z - y) (ψ' := fun _ => -1)
        (a := t (p + 1)) (b := t (p + 2)) (δ := t (n + 1) - t (p + 2)) (A₁ := 1) (γ := α - 1)
        h12 hδ (by linarith) (continuousOn_const.sub continuousOn_id)
        (fun y _ => by simpa using (hasDerivAt_id' y).const_sub (φ z))
        (fun y hy => by linarith [hy.2]) (fun y _ => by simp)
      have e : kernel α (φ z - t (p + 1)) * φ₁ z - kernel α (φ z - t (p + 2)) * φ₁ z =
          φ₁ z * (-((φ z - t (p + 2)) ^ (α - 1) - (φ z - t (p + 1)) ^ (α - 1)) / Gamma α) := by
        simp only [kernel]; ring
      rw [e, abs_mul, abs_div, abs_neg, abs_of_pos hΓ]
      have habs : |α - 1| = 1 - α := by rw [abs_of_neg (by linarith)]; ring
      rw [habs, mul_one, show α - 1 - 1 = α - 2 by ring] at hkd
      have hpos : 0 ≤ (1 - α) * (t (n + 1) - t (p + 2)) ^ (α - 2) *
          (t (p + 2) - t (p + 1)) / Gamma α :=
        div_nonneg (mul_nonneg (mul_nonneg (by linarith) (rpow_nonneg hδ.le _))
          (by linarith)) hΓ.le
      apply mul_le_mul hφ₁ _ (div_nonneg (abs_nonneg _) hΓ.le)
        (mul_nonneg hP.windowUpper_pos.le (rpow_nonneg hx.le _))
      exact div_le_div_of_nonneg_right hkd hΓ.le)
  have e1 : ab1Weight α t (n + 2) (p + 1) - ab1Weight α t (n + 1) (p + 1) =
      Ψ (x + τ) - Ψ x := by
    simp only [ab1Weight, hΨ, htn1, htn2]
  rw [e1]
  calc |Ψ (x + τ) - Ψ x| ≤ _ := key
    _ = _ := by ring

end PhiData

/-! ### Decomposition of the second difference -/

omit [NormedSpace ℝ E] in
lemma sum_range_peel0 (f : ℕ → E) (p Q : ℕ) :
    ∑ i ∈ Finset.range (p + Q), f i =
      ∑ i ∈ Finset.range p, f i + ∑ l ∈ Finset.range Q, f (p + l) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [← add_assoc, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

omit [NormedSpace ℝ E] in
lemma sum_range_peel1 (f : ℕ → E) (p Q : ℕ) :
    ∑ i ∈ Finset.range (p + Q + 1), f i =
      ∑ i ∈ Finset.range p, f i + f p + ∑ l ∈ Finset.range Q, f (p + l + 1) := by
  have h := sum_range_peel0 f (p + 1) Q
  rw [show p + 1 + Q = p + Q + 1 by omega, Finset.sum_range_succ f p] at h
  rw [h]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [show p + 1 + l = p + l + 1 by omega]

omit [NormedSpace ℝ E] in
lemma sum_range_peel2 (f : ℕ → E) (p Q : ℕ) :
    ∑ i ∈ Finset.range (p + Q + 2), f i =
      ∑ i ∈ Finset.range p, f i + f p + f (p + 1) + ∑ l ∈ Finset.range Q, f (p + l + 2) := by
  have h := sum_range_peel0 f (p + 2) Q
  rw [show p + 2 + Q = p + Q + 2 by omega, Finset.sum_range_succ f (p + 1),
    Finset.sum_range_succ f p] at h
  rw [h]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [show p + 2 + l = p + l + 2 by omega]

/-- Summation by parts with the shifted sequences given explicitly and a vanishing last
coefficient. -/
lemma sum_smul_abel (F F' : ℕ → ℝ) (g g' : ℕ → E) (Q : ℕ) (hF' : ∀ l, F' l = F (l + 1))
    (hg' : ∀ l, g' l = g (l + 1) - g l) (hFQ : F Q = 0) :
    ∑ l ∈ Finset.range Q, (F l - F' l) • g l =
      F 0 • g 0 + ∑ l ∈ Finset.range Q, F' l • g' l := by
  have h := sum_range_sub_smul_eq_abel_smooth F g Q
  rw [hFQ, zero_smul, sub_zero] at h
  rw [Finset.sum_congr rfl fun l _ => by rw [hF' l], h]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [hF' l, hg' l]

/-- **Decomposition of the second difference of the AB1 sums.** For the rows `n, n+1, n+2`
with `n = p + Q`, split the history at the column `p`. The recent part is regrouped along
the diagonals and summed by parts in the column index. -/
lemma second_diff_decomp {A K : ℕ → ℕ → ℝ} (G : ℕ → E) (p Q : ℕ)
    (hAK : ∀ m i, A m i = K m i - K m (i + 1))
    (hK0 : K (p + Q) (p + Q) = 0) (hK1 : K (p + Q + 1) (p + Q + 1) = 0)
    (hK2 : K (p + Q + 2) (p + Q + 2) = 0) :
    (∑ i ∈ Finset.range (p + Q + 2), A (p + Q + 2) i • G i) -
        (2 : ℝ) • (∑ i ∈ Finset.range (p + Q + 1), A (p + Q + 1) i • G i) +
        ∑ i ∈ Finset.range (p + Q), A (p + Q) i • G i =
      ∑ i ∈ Finset.range p, (A (p + Q + 2) i - 2 * A (p + Q + 1) i + A (p + Q) i) • G i +
      ∑ l ∈ Finset.range Q, A (p + Q + 2) (p + l + 2) •
        (G (p + l + 2) - (2 : ℝ) • G (p + l + 1) + G (p + l)) +
      (2 : ℝ) • ((K (p + Q + 2) (p + 2) - K (p + Q + 1) (p + 1)) • (G (p + 1) - G p) +
        ∑ l ∈ Finset.range Q, (K (p + Q + 2) (p + l + 3) - K (p + Q + 1) (p + l + 2)) •
          (G (p + l + 2) - (2 : ℝ) • G (p + l + 1) + G (p + l))) +
      ((K (p + Q + 2) (p + 2) - 2 * K (p + Q + 1) (p + 1) + K (p + Q) p) • G p +
        ∑ l ∈ Finset.range Q, (K (p + Q + 2) (p + l + 3) - 2 * K (p + Q + 1) (p + l + 2) +
          K (p + Q) (p + l + 1)) • (G (p + l + 1) - G (p + l))) +
      A (p + Q + 2) (p + 1) • (G (p + 1) - G p) +
      (A (p + Q + 2) p - A (p + Q + 2) (p + 1)) • G p +
      (2 * (A (p + Q + 2) (p + 1) - A (p + Q + 1) p)) • G p := by
  -- summation by parts for the two diagonal sums
  have hab1 := sum_smul_abel (fun l => K (p + Q + 2) (p + l + 2) - K (p + Q + 1) (p + l + 1))
    (fun l => K (p + Q + 2) (p + l + 3) - K (p + Q + 1) (p + l + 2))
    (fun l => G (p + l + 1) - G (p + l))
    (fun l => G (p + l + 2) - (2 : ℝ) • G (p + l + 1) + G (p + l)) Q
    (fun l => by
      rw [show p + (l + 1) + 2 = p + l + 3 by omega, show p + (l + 1) + 1 = p + l + 2 by omega])
    (fun l => by
      rw [show p + (l + 1) + 1 = p + l + 2 by omega, show p + (l + 1) = p + l + 1 by omega]
      module)
    (by rw [hK2, hK1, sub_self])
  have hab2 := sum_smul_abel
    (fun l => K (p + Q + 2) (p + l + 2) - 2 * K (p + Q + 1) (p + l + 1) + K (p + Q) (p + l))
    (fun l => K (p + Q + 2) (p + l + 3) - 2 * K (p + Q + 1) (p + l + 2) + K (p + Q) (p + l + 1))
    (fun l => G (p + l)) (fun l => G (p + l + 1) - G (p + l)) Q
    (fun l => by
      rw [show p + (l + 1) + 2 = p + l + 3 by omega, show p + (l + 1) + 1 = p + l + 2 by omega,
        show p + (l + 1) = p + l + 1 by omega])
    (fun l => by
      rw [show p + (l + 1) = p + l + 1 by omega])
    (by rw [hK2, hK1, hK0]; ring)
  beta_reduce at hab1 hab2
  simp only [add_zero] at hab1 hab2
  rw [← hab1, ← hab2]
  -- split the three row sums
  rw [sum_range_peel2, sum_range_peel1, sum_range_peel0]
  -- the history part
  have hhist : ∑ i ∈ Finset.range p, (A (p + Q + 2) i - 2 * A (p + Q + 1) i + A (p + Q) i) • G i
      = ∑ i ∈ Finset.range p, A (p + Q + 2) i • G i -
        (2 : ℝ) • ∑ i ∈ Finset.range p, A (p + Q + 1) i • G i +
        ∑ i ∈ Finset.range p, A (p + Q) i • G i := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by module
  -- the recent part
  have hrec : ∑ l ∈ Finset.range Q, A (p + Q + 2) (p + l + 2) •
        (G (p + l + 2) - (2 : ℝ) • G (p + l + 1) + G (p + l)) +
      (2 : ℝ) • ∑ l ∈ Finset.range Q, ((K (p + Q + 2) (p + l + 2) - K (p + Q + 1) (p + l + 1)) -
        (K (p + Q + 2) (p + l + 3) - K (p + Q + 1) (p + l + 2))) • (G (p + l + 1) - G (p + l)) +
      ∑ l ∈ Finset.range Q, ((K (p + Q + 2) (p + l + 2) - 2 * K (p + Q + 1) (p + l + 1) +
        K (p + Q) (p + l)) - (K (p + Q + 2) (p + l + 3) - 2 * K (p + Q + 1) (p + l + 2) +
        K (p + Q) (p + l + 1))) • G (p + l)
      = ∑ l ∈ Finset.range Q, A (p + Q + 2) (p + l + 2) • G (p + l + 2) -
        (2 : ℝ) • ∑ l ∈ Finset.range Q, A (p + Q + 1) (p + l + 1) • G (p + l + 1) +
        ∑ l ∈ Finset.range Q, A (p + Q) (p + l) • G (p + l) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hAK (p + Q + 2) (p + l + 2), hAK (p + Q + 1) (p + l + 1), hAK (p + Q) (p + l),
      show p + l + 2 + 1 = p + l + 3 by omega, show p + l + 1 + 1 = p + l + 2 by omega]
    module
  linear_combination (norm := module) -hhist - hrec

/-! ### Bounds on the forcing -/

omit [NormedSpace ℝ E] in
lemma norm_prod_le_norm_add_abs (v : E) (s : ℝ) : ‖(v, s)‖ ≤ ‖v‖ + |s| := by
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (abs_nonneg s)) (le_add_of_nonneg_left (norm_nonneg v))

/-- Consequences of (Reg) on `Q × [0, T]`: `f` is bounded by `M`, Lipschitz with constant `L`
for `‖v‖ + |s|`, and its second differences satisfy a Taylor bound with the same `L`. -/
lemma regHyp_bounds_smooth {f : E → ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) {u0 : E} (hu0 : u0 ∈ Q) (hT : 0 ≤ T) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧
      (∀ v ∈ Q, ∀ s ∈ Icc 0 T, ‖f v s‖ ≤ M) ∧
      (∀ v ∈ Q, ∀ s ∈ Icc 0 T, ∀ v' ∈ Q, ∀ s' ∈ Icc 0 T,
        ‖f v' s' - f v s‖ ≤ L * (‖v' - v‖ + |s' - s|)) ∧
      (∀ v₀ ∈ Q, ∀ s₀ ∈ Icc 0 T, ∀ v₁ ∈ Q, ∀ s₁ ∈ Icc 0 T, ∀ v₂ ∈ Q, ∀ s₂ ∈ Icc 0 T,
        ‖f v₂ s₂ - (2 : ℝ) • f v₁ s₁ + f v₀ s₀‖ ≤
          L * (‖v₂ - (2 : ℝ) • v₁ + v₀‖ + |s₂ - 2 * s₁ + s₀|) +
          L * ((‖v₂ - v₁‖ + |s₂ - s₁|) ^ 2 + (‖v₀ - v₁‖ + |s₀ - s₁|) ^ 2)) := by
  obtain ⟨O, hO, hQO, hf, Cb, hCb⟩ := hreg
  set F := Function.uncurry f with hF
  set S := Q ×ˢ Icc (0 : ℝ) T with hS
  have hSconv : Convex ℝ S := hQ.prod (convex_Icc 0 T)
  have hSO : S ⊆ O := hQO
  have hcd : ∀ p ∈ O, ContDiffAt ℝ 2 F p := fun p hp => hf.contDiffAt (hO.mem_nhds hp)
  have hdiff : ∀ p ∈ O, DifferentiableAt ℝ F p := fun p hp =>
    (hcd p hp).differentiableAt (by norm_num)
  have hdiff2 : ∀ p ∈ O, DifferentiableAt ℝ (fderiv ℝ F) p := fun p hp =>
    ((hcd p hp).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hb1 : ∀ p ∈ O, ‖fderiv ℝ F p‖ ≤ Cb := fun p hp => (hCb p hp).1
  have hb2 : ∀ p ∈ O, ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ Cb := fun p hp => by
    have := (hCb p hp).2
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
  have hu0S : (u0, (0 : ℝ)) ∈ S := ⟨hu0, ⟨le_rfl, hT⟩⟩
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hb1 _ (hSO hu0S))
  have hlip : ∀ p ∈ S, ∀ p' ∈ S, ‖F p' - F p‖ ≤ Cb * ‖p' - p‖ := fun p hp p' hp' =>
    hSconv.norm_image_sub_le_of_norm_fderiv_le (fun w hw => hdiff w (hSO hw))
      (fun w hw => hb1 w (hSO hw)) hp hp'
  have hlip2 : ∀ p ∈ S, ∀ p' ∈ S, ‖fderiv ℝ F p' - fderiv ℝ F p‖ ≤ Cb * ‖p' - p‖ :=
    fun p hp p' hp' => hSconv.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => hdiff2 w (hSO hw)) (fun w hw => hb2 w (hSO hw)) hp hp'
  have htaylor : ∀ p ∈ S, ∀ p' ∈ S,
      ‖F p' - F p - fderiv ℝ F p (p' - p)‖ ≤ Cb * ‖p' - p‖ ^ 2 := by
    intro p hp p' hp'
    have hseg : segment ℝ p p' ⊆ S := hSconv.segment_subset hp hp'
    have key := (convex_segment p p').norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w => F w - fderiv ℝ F p w) (f' := fun w => fderiv ℝ F w - fderiv ℝ F p)
      (C := Cb * ‖p' - p‖)
      (fun w hw => ((hdiff w (hSO (hseg hw))).hasFDerivAt.sub
        (fderiv ℝ F p).hasFDerivAt).hasFDerivWithinAt)
      (fun w hw => (hlip2 p hp w (hseg hw)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hw) hCb0))
      (left_mem_segment ℝ p p') (right_mem_segment ℝ p p')
    have e : F p' - fderiv ℝ F p p' - (F p - fderiv ℝ F p p) =
        F p' - F p - fderiv ℝ F p (p' - p) := by
      rw [map_sub]; abel
    rw [← e]
    calc _ ≤ Cb * ‖p' - p‖ * ‖p' - p‖ := key
      _ = Cb * ‖p' - p‖ ^ 2 := by ring
  obtain ⟨R, hR⟩ := hQb.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR u0 hu0)
  refine ⟨Cb, ‖F (u0, 0)‖ + Cb * (2 * R + T), hCb0, by positivity, ?_, ?_, ?_⟩
  · intro v hv s hs
    have h1 := hlip _ hu0S (v, s) ⟨hv, hs⟩
    have h2 : ‖(v, s) - (u0, (0 : ℝ))‖ ≤ 2 * R + T := by
      rw [Prod.mk_sub_mk]
      refine (norm_prod_le_norm_add_abs _ _).trans ?_
      rw [sub_zero, abs_of_nonneg hs.1]
      have := norm_sub_le v u0
      linarith [hR v hv, hR u0 hu0, hs.2]
    have h3 : ‖F (v, s)‖ ≤ ‖F (u0, 0)‖ + ‖F (v, s) - F (u0, 0)‖ := by
      have := norm_add_le (F (u0, 0)) (F (v, s) - F (u0, 0))
      rwa [add_sub_cancel] at this
    calc ‖f v s‖ = ‖F (v, s)‖ := rfl
      _ ≤ ‖F (u0, 0)‖ + Cb * (2 * R + T) := by
        nlinarith [mul_le_mul_of_nonneg_left h2 hCb0]
  · intro v hv s hs v' hv' s' hs'
    have h1 := hlip (v, s) ⟨hv, hs⟩ (v', s') ⟨hv', hs'⟩
    rw [Prod.mk_sub_mk] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_prod_le_norm_add_abs _ _) hCb0)
  · intro v₀ hv₀ s₀ hs₀ v₁ hv₁ s₁ hs₁ v₂ hv₂ s₂ hs₂
    have hp₀ : (v₀, s₀) ∈ S := ⟨hv₀, hs₀⟩
    have hp₁ : (v₁, s₁) ∈ S := ⟨hv₁, hs₁⟩
    have hp₂ : (v₂, s₂) ∈ S := ⟨hv₂, hs₂⟩
    have t2 := htaylor _ hp₁ _ hp₂
    have t0 := htaylor _ hp₁ _ hp₀
    set Λ := fderiv ℝ F (v₁, s₁)
    have hdec : f v₂ s₂ - (2 : ℝ) • f v₁ s₁ + f v₀ s₀ =
        (F (v₂, s₂) - F (v₁, s₁) - Λ ((v₂, s₂) - (v₁, s₁))) +
        (F (v₀, s₀) - F (v₁, s₁) - Λ ((v₀, s₀) - (v₁, s₁))) +
        Λ ((v₂ - (2 : ℝ) • v₁ + v₀, s₂ - 2 * s₁ + s₀)) := by
      have hlin : Λ ((v₂, s₂) - (v₁, s₁)) + Λ ((v₀, s₀) - (v₁, s₁)) =
          Λ ((v₂ - (2 : ℝ) • v₁ + v₀, s₂ - 2 * s₁ + s₀)) := by
        rw [← map_add]
        congr 1
        rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_add_mk]
        congr 1 <;> [module; ring]
      rw [← hlin]
      show F (v₂, s₂) - (2 : ℝ) • F (v₁, s₁) + F (v₀, s₀) = _
      abel_nf
      module
    have hΛ : ‖Λ‖ ≤ Cb := hb1 _ (hSO hp₁)
    have hn2 : ‖(v₂, s₂) - (v₁, s₁)‖ ≤ ‖v₂ - v₁‖ + |s₂ - s₁| := by
      rw [Prod.mk_sub_mk]; exact norm_prod_le_norm_add_abs _ _
    have hn0 : ‖(v₀, s₀) - (v₁, s₁)‖ ≤ ‖v₀ - v₁‖ + |s₀ - s₁| := by
      rw [Prod.mk_sub_mk]; exact norm_prod_le_norm_add_abs _ _
    have hlinb : ‖Λ ((v₂ - (2 : ℝ) • v₁ + v₀, s₂ - 2 * s₁ + s₀))‖ ≤
        Cb * (‖v₂ - (2 : ℝ) • v₁ + v₀‖ + |s₂ - 2 * s₁ + s₀|) :=
      (Λ.le_opNorm _).trans (mul_le_mul hΛ (norm_prod_le_norm_add_abs _ _) (norm_nonneg _) hCb0)
    have hsq2 : ‖(v₂, s₂) - (v₁, s₁)‖ ^ 2 ≤ (‖v₂ - v₁‖ + |s₂ - s₁|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn2 2
    have hsq0 : ‖(v₀, s₀) - (v₁, s₁)‖ ^ 2 ≤ (‖v₀ - v₁‖ + |s₀ - s₁|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn0 2
    rw [hdec]
    calc _ ≤ ‖F (v₂, s₂) - F (v₁, s₁) - Λ ((v₂, s₂) - (v₁, s₁))‖ +
          ‖F (v₀, s₀) - F (v₁, s₁) - Λ ((v₀, s₀) - (v₁, s₁))‖ +
          ‖Λ ((v₂ - (2 : ℝ) • v₁ + v₀, s₂ - 2 * s₁ + s₀))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsq2 hCb0,
          mul_le_mul_of_nonneg_left hsq0 hCb0]

/-! ### Normalization of the kernel bounds -/

/-- `δ ≥ κ x^r` and `γ ≤ 0` give `δ^γ ≤ κ^γ x^{rγ}`. -/
lemma rpow_le_of_mul_rpow_le {x κ δ r γ : ℝ} (hx : 0 < x) (hκ : 0 < κ) (hδ : κ * x ^ r ≤ δ)
    (hγ : γ ≤ 0) : δ ^ γ ≤ κ ^ γ * x ^ (r * γ) := by
  calc δ ^ γ ≤ (κ * x ^ r) ^ γ :=
        rpow_le_rpow_of_nonpos (mul_pos hκ (rpow_pos_of_pos hx _)) hδ hγ
    _ = κ ^ γ * x ^ (r * γ) := by rw [mul_rpow hκ.le (rpow_nonneg hx.le _), ← rpow_mul hx.le]

/-- Normalization of the history bound and of the column second differences. -/
lemma norm_hist_bound (hα0 : 0 < α) (hα1 : α < 1) {x κ δ τ K r : ℝ} (hx : 0 < x) (hκ : 0 < κ)
    (hδ : κ * x ^ r ≤ δ) (hK : 0 ≤ K) :
    τ ^ 2 / Gamma α * ((1 - α) * (K * x ^ (r - 1)) ^ 2 * δ ^ (α - 2) +
        K * x ^ (r - 2) * δ ^ (α - 1)) ≤
      τ ^ 2 * x ^ (r * α - 2) * (((1 - α) * K ^ 2 * κ ^ (α - 2) + K * κ ^ (α - 1)) / Gamma α) := by
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have h1 := rpow_le_of_mul_rpow_le hx hκ hδ (show α - 2 ≤ 0 by linarith)
  have h2 := rpow_le_of_mul_rpow_le hx hκ hδ (show α - 1 ≤ 0 by linarith)
  have e1 : (K * x ^ (r - 1)) ^ 2 * (κ ^ (α - 2) * x ^ (r * (α - 2))) =
      K ^ 2 * κ ^ (α - 2) * x ^ (r * α - 2) := by
    have : x ^ (r - 1) * x ^ (r - 1) * x ^ (r * (α - 2)) = x ^ (r * α - 2) := by
      rw [← rpow_add hx, ← rpow_add hx]; congr 1; ring
    rw [← this]; ring
  have e2 : K * x ^ (r - 2) * (κ ^ (α - 1) * x ^ (r * (α - 1))) =
      K * κ ^ (α - 1) * x ^ (r * α - 2) := by
    have : x ^ (r - 2) * x ^ (r * (α - 1)) = x ^ (r * α - 2) := by
      rw [← rpow_add hx]; congr 1; ring
    rw [← this]; ring
  have hA : 0 ≤ (1 - α) * (K * x ^ (r - 1)) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hB : 0 ≤ K * x ^ (r - 2) := mul_nonneg hK (rpow_nonneg hx.le _)
  calc τ ^ 2 / Gamma α * ((1 - α) * (K * x ^ (r - 1)) ^ 2 * δ ^ (α - 2) +
        K * x ^ (r - 2) * δ ^ (α - 1))
      ≤ τ ^ 2 / Gamma α * ((1 - α) * (K * x ^ (r - 1)) ^ 2 * (κ ^ (α - 2) * x ^ (r * (α - 2))) +
        K * x ^ (r - 2) * (κ ^ (α - 1) * x ^ (r * (α - 1)))) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg τ) hΓ.le)
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hA) (mul_le_mul_of_nonneg_left h2 hB)
    _ = τ ^ 2 * x ^ (r * α - 2) * (((1 - α) * K ^ 2 * κ ^ (α - 2) + K * κ ^ (α - 1)) /
        Gamma α) := by
        rw [mul_assoc (1 - α), e1, e2]; field_simp

lemma norm_col_bound (hα0 : 0 < α) (hα1 : α < 1) {x κ δ τ K r : ℝ} (hx : 0 < x) (hκ : 0 < κ)
    (hδ : κ * x ^ r ≤ δ) (hK : 0 ≤ K) :
    τ ^ 2 / Gamma (α + 1) * (α * (1 - α) * δ ^ (α - 2) * (K * x ^ (r - 1)) ^ 2 +
        α * δ ^ (α - 1) * (K * x ^ (r - 2))) ≤
      τ ^ 2 * x ^ (r * α - 2) * (((1 - α) * K ^ 2 * κ ^ (α - 2) + K * κ ^ (α - 1)) / Gamma α) := by
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hG : Gamma (α + 1) = α * Gamma α := Gamma_add_one hα0.ne'
  refine le_trans (le_of_eq ?_) (norm_hist_bound hα0 hα1 hx hκ hδ hK)
  rw [hG]; field_simp

/-- Normalization of the row difference bound. -/
lemma norm_row_bound (hα0 : 0 < α) (hα1 : α < 1) {x κ δ τ K r h : ℝ} (hx : 0 < x)
    (hκ : 0 < κ) (hδ : κ * x ^ r ≤ δ) (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hh0 : 0 ≤ h)
    (hh : h ≤ K * x ^ (r - 1) * τ) :
    τ * (K * x ^ (r - 1) * ((1 - α) * δ ^ (α - 2) * h / Gamma α)) ≤
      τ ^ 2 * x ^ (r * α - 2) * ((1 - α) * K ^ 2 * κ ^ (α - 2) / Gamma α) := by
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have h1 := rpow_le_of_mul_rpow_le hx hκ hδ (show α - 2 ≤ 0 by linarith)
  have hδpos : 0 < δ := lt_of_lt_of_le (mul_pos hκ (rpow_pos_of_pos hx _)) hδ
  have e : x ^ (r - 1) * x ^ (r - 1) * x ^ (r * (α - 2)) = x ^ (r * α - 2) := by
    rw [← rpow_add hx, ← rpow_add hx]; congr 1; ring
  have hxr : 0 ≤ x ^ (r - 1) := rpow_nonneg hx.le _
  calc τ * (K * x ^ (r - 1) * ((1 - α) * δ ^ (α - 2) * h / Gamma α))
      ≤ τ * (K * x ^ (r - 1) * ((1 - α) * (κ ^ (α - 2) * x ^ (r * (α - 2))) *
          (K * x ^ (r - 1) * τ) / Gamma α)) := by
        apply mul_le_mul_of_nonneg_left _ hτ
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK hxr)
        apply div_le_div_of_nonneg_right _ hΓ.le
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith)) hh hh0
        exact mul_nonneg (by linarith) (mul_nonneg (rpow_nonneg hκ.le _) (rpow_nonneg hx.le _))
    _ = τ ^ 2 * x ^ (r * α - 2) * ((1 - α) * K ^ 2 * κ ^ (α - 2) / Gamma α) := by
        rw [← e]; field_simp

/-- Normalization of the bound on a single weight. -/
lemma norm_weight_bound (hα0 : 0 < α) (hα1 : α < 1) {x κ δ τ K r h : ℝ} (hx : 0 < x)
    (hκ : 0 < κ) (hδ : κ * x ^ r ≤ δ) (hh0 : 0 ≤ h)
    (hh : h ≤ K * x ^ (r - 1) * τ) :
    δ ^ (α - 1) / Gamma α * h ≤ τ * x ^ (r * α - 1) * (K * κ ^ (α - 1) / Gamma α) := by
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have h1 := rpow_le_of_mul_rpow_le hx hκ hδ (show α - 1 ≤ 0 by linarith)
  have e : x ^ (r * (α - 1)) * x ^ (r - 1) = x ^ (r * α - 1) := by
    rw [← rpow_add hx]; congr 1; ring
  have hδpos : 0 < δ := lt_of_lt_of_le (mul_pos hκ (rpow_pos_of_pos hx _)) hδ
  calc δ ^ (α - 1) / Gamma α * h ≤ κ ^ (α - 1) * x ^ (r * (α - 1)) / Gamma α *
        (K * x ^ (r - 1) * τ) := by
        apply mul_le_mul (div_le_div_of_nonneg_right h1 hΓ.le) hh hh0
        exact div_nonneg (mul_nonneg (rpow_nonneg hκ.le _) (rpow_nonneg hx.le _)) hΓ.le
    _ = τ * x ^ (r * α - 1) * (K * κ ^ (α - 1) / Gamma α) := by
        rw [← e]; field_simp

/-- Normalization of the aligned first differences. -/
lemma norm_theta_diff (hα0 : 0 < α) {x s σ τ k K r : ℝ} (hx : 0 < x)
    (hs : 0 < s) (hsσ : s ≤ σ * x) (hk : 0 < k) (hK : 0 ≤ K) (hτ : 0 ≤ τ) :
    τ / Gamma α * (k * x ^ (r - 1) * s) ^ (α - 1) * (K * x ^ (r - 2) * s) ≤
      τ * x ^ (r * α - 1) * (k ^ (α - 1) * K / Gamma α * σ ^ α) := by
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hσ : 0 < σ := by
    by_contra h; push Not at h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hx.le]
  have e1 : (k * x ^ (r - 1) * s) ^ (α - 1) = k ^ (α - 1) * x ^ ((r - 1) * (α - 1)) *
      s ^ (α - 1) := by
    rw [mul_rpow (mul_pos hk (rpow_pos_of_pos hx _)).le hs.le,
      mul_rpow hk.le (rpow_pos_of_pos hx _).le, ← rpow_mul hx.le]
  have e2 : s ^ (α - 1) * s = s ^ α := by
    rw [← rpow_add_one hs.ne']; ring_nf
  have h3 : s ^ α ≤ σ ^ α * x ^ α := by
    rw [← mul_rpow hσ.le hx.le]; exact rpow_le_rpow hs.le hsσ hα0.le
  have e3 : x ^ ((r - 1) * (α - 1)) * x ^ (r - 2) * x ^ α = x ^ (r * α - 1) := by
    rw [← rpow_add hx, ← rpow_add hx]; congr 1; ring
  rw [e1]
  calc τ / Gamma α * (k ^ (α - 1) * x ^ ((r - 1) * (α - 1)) * s ^ (α - 1)) *
        (K * x ^ (r - 2) * s)
      = τ / Gamma α * k ^ (α - 1) * K * x ^ ((r - 1) * (α - 1)) * x ^ (r - 2) *
          (s ^ (α - 1) * s) := by ring
    _ ≤ τ / Gamma α * k ^ (α - 1) * K * x ^ ((r - 1) * (α - 1)) * x ^ (r - 2) *
          (σ ^ α * x ^ α) := by
        rw [e2]
        apply mul_le_mul_of_nonneg_left h3
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hτ hΓ.le)
          (rpow_nonneg hk.le _)) hK) (rpow_nonneg hx.le _)) (rpow_nonneg hx.le _)
    _ = τ * x ^ (r * α - 1) * (k ^ (α - 1) * K / Gamma α * σ ^ α) := by
        rw [← e3]; field_simp

/-- Normalization of the aligned second differences. -/
lemma norm_theta_second_diff (hα0 : 0 < α) (hα1 : α < 1) {x s σ τ k K r : ℝ} (hx : 0 < x)
    (hs : 0 < s) (hsσ : s ≤ σ * x) (hk : 0 < k) (hK : 0 ≤ K) :
    τ ^ 2 / Gamma (α + 1) * (α * (1 - α) * (k * x ^ (r - 1) * s) ^ (α - 2) *
        (K * x ^ (r - 2) * s) ^ 2 + α * (k * x ^ (r - 1) * s) ^ (α - 1) * (K * x ^ (r - 3) * s)) ≤
      τ ^ 2 * x ^ (r * α - 2) *
        (((1 - α) * k ^ (α - 2) * K ^ 2 + k ^ (α - 1) * K) / Gamma α * σ ^ α) := by
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hG : Gamma (α + 1) = α * Gamma α := Gamma_add_one hα0.ne'
  have hσ : 0 < σ := by
    by_contra h; push Not at h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hx.le]
  have hkx : 0 < k * x ^ (r - 1) := mul_pos hk (rpow_pos_of_pos hx _)
  have e1 : (k * x ^ (r - 1) * s) ^ (α - 2) = k ^ (α - 2) * x ^ ((r - 1) * (α - 2)) *
      s ^ (α - 2) := by
    rw [mul_rpow hkx.le hs.le, mul_rpow hk.le (rpow_pos_of_pos hx _).le, ← rpow_mul hx.le]
  have e2 : (k * x ^ (r - 1) * s) ^ (α - 1) = k ^ (α - 1) * x ^ ((r - 1) * (α - 1)) *
      s ^ (α - 1) := by
    rw [mul_rpow hkx.le hs.le, mul_rpow hk.le (rpow_pos_of_pos hx _).le, ← rpow_mul hx.le]
  have es1 : s ^ (α - 2) * s ^ 2 = s ^ α := by
    rw [show (s ^ 2 : ℝ) = s ^ (2 : ℝ) by norm_cast, ← rpow_add hs]; ring_nf
  have es2 : s ^ (α - 1) * s = s ^ α := by
    rw [← rpow_add_one hs.ne']; ring_nf
  have h3 : s ^ α ≤ σ ^ α * x ^ α := by
    rw [← mul_rpow hσ.le hx.le]; exact rpow_le_rpow hs.le hsσ hα0.le
  have ex1 : x ^ ((r - 1) * (α - 2)) * (x ^ (r - 2) * x ^ (r - 2)) * x ^ α = x ^ (r * α - 2) := by
    rw [← rpow_add hx, ← rpow_add hx, ← rpow_add hx]; congr 1; ring
  have ex2 : x ^ ((r - 1) * (α - 1)) * x ^ (r - 3) * x ^ α = x ^ (r * α - 2) := by
    rw [← rpow_add hx, ← rpow_add hx]; congr 1; ring
  rw [e1, e2]
  have hA : 0 ≤ (1 - α) * k ^ (α - 2) * K ^ 2 * (x ^ ((r - 1) * (α - 2)) *
      (x ^ (r - 2) * x ^ (r - 2))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (rpow_nonneg hk.le _)) (sq_nonneg _))
      (mul_nonneg (rpow_nonneg hx.le _) (mul_nonneg (rpow_nonneg hx.le _) (rpow_nonneg hx.le _)))
  have hB : 0 ≤ k ^ (α - 1) * K * (x ^ ((r - 1) * (α - 1)) * x ^ (r - 3)) :=
    mul_nonneg (mul_nonneg (rpow_nonneg hk.le _) hK)
      (mul_nonneg (rpow_nonneg hx.le _) (rpow_nonneg hx.le _))
  calc τ ^ 2 / Gamma (α + 1) * (α * (1 - α) * (k ^ (α - 2) * x ^ ((r - 1) * (α - 2)) *
        s ^ (α - 2)) * (K * x ^ (r - 2) * s) ^ 2 +
        α * (k ^ (α - 1) * x ^ ((r - 1) * (α - 1)) * s ^ (α - 1)) * (K * x ^ (r - 3) * s))
      = τ ^ 2 / Gamma α * ((1 - α) * k ^ (α - 2) * K ^ 2 * (x ^ ((r - 1) * (α - 2)) *
          (x ^ (r - 2) * x ^ (r - 2))) * (s ^ (α - 2) * s ^ 2) +
          k ^ (α - 1) * K * (x ^ ((r - 1) * (α - 1)) * x ^ (r - 3)) * (s ^ (α - 1) * s)) := by
        rw [hG]; field_simp
    _ ≤ τ ^ 2 / Gamma α * ((1 - α) * k ^ (α - 2) * K ^ 2 * (x ^ ((r - 1) * (α - 2)) *
          (x ^ (r - 2) * x ^ (r - 2))) * (σ ^ α * x ^ α) +
          k ^ (α - 1) * K * (x ^ ((r - 1) * (α - 1)) * x ^ (r - 3)) * (σ ^ α * x ^ α)) := by
        rw [es1, es2]
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg τ) hΓ.le)
        exact add_le_add (mul_le_mul_of_nonneg_left h3 hA) (mul_le_mul_of_nonneg_left h3 hB)
    _ = τ ^ 2 * x ^ (r * α - 2) *
        (((1 - α) * k ^ (α - 2) * K ^ 2 + k ^ (α - 1) * K) / Gamma α * σ ^ α) := by
        calc _ = τ ^ 2 / Gamma α * ((1 - α) * k ^ (α - 2) * K ^ 2 * σ ^ α *
              (x ^ ((r - 1) * (α - 2)) * (x ^ (r - 2) * x ^ (r - 2)) * x ^ α) +
              k ^ (α - 1) * K * σ ^ α * (x ^ ((r - 1) * (α - 1)) * x ^ (r - 3) * x ^ α)) := by
              ring
          _ = τ ^ 2 / Gamma α * ((1 - α) * k ^ (α - 2) * K ^ 2 * σ ^ α * x ^ (r * α - 2) +
              k ^ (α - 1) * K * σ ^ α * x ^ (r * α - 2)) := by rw [ex1, ex2]
          _ = _ := by field_simp

/-- Normalization of the total weight of the recent cells. -/
lemma kernelInt_le_of_le_mul (hα0 : 0 < α) {x D σ K r : ℝ} (hx : 0 < x) (hD0 : 0 ≤ D)
    (hD : D ≤ K * x ^ (r - 1) * (σ * x)) (hK : 0 ≤ K) (hσ : 0 ≤ σ) :
    kernelInt α D ≤ x ^ (r * α) * ((K * σ) ^ α / Gamma (α + 1)) := by
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_add_one_pos hα0
  have e : K * x ^ (r - 1) * (σ * x) = K * σ * x ^ r := by
    rw [show K * x ^ (r - 1) * (σ * x) = K * σ * (x ^ (r - 1) * x) by ring,
      ← rpow_add_one hx.ne']; ring_nf
  rw [e] at hD
  simp only [kernelInt]
  calc D ^ α / Gamma (α + 1) ≤ (K * σ * x ^ r) ^ α / Gamma (α + 1) :=
        div_le_div_of_nonneg_right (rpow_le_rpow hD0 hD hα0.le) hΓ1.le
    _ = x ^ (r * α) * ((K * σ) ^ α / Gamma (α + 1)) := by
        rw [mul_rpow (mul_nonneg hK hσ) (rpow_nonneg hx.le _), ← rpow_mul hx.le]; ring

/-! ### The main estimate -/

lemma split_index_facts {ν k : ℕ} (hν : 4 ≤ ν) (hk : 8 * ν ≤ k) :
    8 ≤ k / ν ∧ k / ν * ν ≤ k ∧ k < (k / ν + 1) * ν ∧ 4 * (k / ν) ≤ k := by
  have hν0 : 0 < ν := by omega
  refine ⟨(Nat.le_div_iff_mul_le hν0).2 (by linarith), Nat.div_mul_le_self k ν, ?_, ?_⟩
  · have h1 := Nat.div_add_mod k ν
    have h2 := Nat.mod_lt k hν0
    nlinarith
  · calc 4 * (k / ν) ≤ ν * (k / ν) := Nat.mul_le_mul_right _ hν
      _ = k / ν * ν := Nat.mul_comm _ _
      _ ≤ k := Nat.div_mul_le_self k ν

lemma split_real_facts {ν k q : ℕ} {τ : ℝ} (hτ : 0 < τ) (hν : 4 ≤ ν) (hk : 8 * ν ≤ k)
    (hqν : q * ν ≤ k) (hqν' : k < (q + 1) * ν) :
    (q : ℝ) * τ ≤ (k : ℝ) * τ / ν ∧ (k : ℝ) * τ / (2 * ν) ≤ ((q : ℝ) - 2) * τ := by
  have hν0 : (0 : ℝ) < ν := by exact_mod_cast (show 0 < ν by omega)
  have h1 : (q : ℝ) * ν ≤ k := by exact_mod_cast hqν
  have h2 : (k : ℝ) < ((q : ℝ) + 1) * ν := by exact_mod_cast hqν'
  have h3 : (8 : ℝ) * ν ≤ k := by exact_mod_cast hk
  constructor
  · rw [le_div_iff₀ hν0]; nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have : (k : ℝ) ≤ 2 * ((q : ℝ) - 2) * ν := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hτ.le]

omit [NormedSpace ℝ E] in
lemma norm_add7_le (a₁ a₂ a₃ a₄ a₅ a₆ a₇ : E) :
    ‖a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇‖ ≤
      ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ + ‖a₇‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact norm_add_le _ _

set_option maxHeartbeats 1000000 in
/-- **Main estimate.** At a centre `k = n + 1 ≥ 8ν`, split the history at `p = k - ⌊k/ν⌋`.
If the second differences at the centres `p+1, …, n` are bounded by `τ² W x_j^{rα-2}`, then
the second difference at `k` is bounded by `τ² x^{rα-2} (K₀ + κ ν^{-α} W)`, where `κ` does not
depend on `ν`. -/
lemma main_second_diff_estimate {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}
    (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα0 : 0 < α) (hα1 : α < 1)
    {L M Pc Gc : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hPc : 0 ≤ Pc) (hGc : 0 ≤ Gc) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ ν : ℕ, 4 ≤ ν → ∃ K₀ : ℝ, ∀ (τ : ℝ) (t : ℕ → ℝ) (U G : ℕ → E) (u0 : E)
      (N n : ℕ) (W : ℝ), 0 < τ → 0 ≤ W →
      (∀ j ≤ N, t j = φ (j * τ)) → (N : ℝ) * τ ≤ T →
      (∀ m ≤ N, U m = u0 + ∑ i ∈ Finset.range m, ab1Weight α t m i • G i) →
      (∀ j ≤ N, ‖G j‖ ≤ M) →
      (∀ j, j + 1 ≤ N → ‖G (j + 1) - G j‖ ≤ τ * Pc * (((j : ℝ) + 1) * τ) ^ (r * α - 1)) →
      (∀ j, 1 ≤ j → j + 2 ≤ N → ‖G (j + 2) - (2 : ℝ) • G (j + 1) + G j‖ ≤
        L * ‖U (j + 2) - (2 : ℝ) • U (j + 1) + U j‖ +
          τ ^ 2 * Gc * (((j : ℝ) + 1) * τ) ^ (r * α - 2)) →
      n + 2 ≤ N → 8 * ν ≤ n + 1 →
      (∀ j, n + 1 - (n + 1) / ν ≤ j → j + 1 ≤ n →
        ‖U (j + 2) - (2 : ℝ) • U (j + 1) + U j‖ ≤ τ ^ 2 * W * (((j : ℝ) + 2) * τ) ^ (r * α - 2)) →
      ‖U (n + 2) - (2 : ℝ) • U (n + 1) + U n‖ ≤
        τ ^ 2 * (((n : ℝ) + 1) * τ) ^ (r * α - 2) * (K₀ + κ * (ν : ℝ) ^ (-α) * W) := by
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_add_one_pos hα0
  have hc₁ := hP.windowLower_pos
  have hC₁ := hP.windowUpper_pos
  have hT := hP.T_pos
  set c₁' := PhiData.windowLower r c with hc₁'
  set C₁' := PhiData.windowUpper r C with hC₁'
  set a₁ : ℝ := (2 : ℝ) ^ |r * α - 1| with ha₁
  set a₂ : ℝ := (2 : ℝ) ^ |r * α - 2| with ha₂
  set Zt : ℝ := T ^ (r * α) with hZt
  set C₂ : ℝ := c₁' ^ (α - 1) * C₁' / Gamma α with hC₂
  set C₃ : ℝ := ((1 - α) * c₁' ^ (α - 2) * C₁' ^ 2 + c₁' ^ (α - 1) * C₁') / Gamma α with hC₃
  have ha₁0 : 0 ≤ a₁ := by positivity
  have ha₂0 : 0 ≤ a₂ := by positivity
  have hZt0 : 0 ≤ Zt := rpow_nonneg hT.le _
  have hC₂0 : 0 ≤ C₂ := div_nonneg (mul_nonneg (rpow_nonneg hc₁.le _) hC₁.le) hΓ.le
  have hC₃0 : 0 ≤ C₃ := div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by linarith)
    (rpow_nonneg hc₁.le _)) (sq_nonneg _)) (mul_nonneg (rpow_nonneg hc₁.le _) hC₁.le)) hΓ.le
  refine ⟨L * a₂ * Zt * (C₁' ^ α / Gamma (α + 1) + 2 * C₂), ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg hL ha₂0) hZt0)
      (add_nonneg (div_nonneg (rpow_nonneg hC₁.le _) hΓ1.le) (by linarith))
  intro ν hν
  have hνpos : (0 : ℝ) < ν := by exact_mod_cast (show 0 < ν by omega)
  have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast (show 1 ≤ ν by omega)
  set σ : ℝ := (ν : ℝ)⁻¹ with hσ
  have hσ0 : 0 < σ := inv_pos.mpr hνpos
  have hσ1 : σ ≤ 1 := inv_le_one_of_one_le₀ hν1
  set κ₀ : ℝ := c₁' / (2 * ν) with hκ₀
  have hκ₀0 : 0 < κ₀ := div_pos hc₁ (by positivity)
  set H₀ : ℝ := ((1 - α) * C₁' ^ 2 * κ₀ ^ (α - 2) + C₁' * κ₀ ^ (α - 1)) / Gamma α with hH₀
  set Hw : ℝ := C₁' * κ₀ ^ (α - 1) / Gamma α with hHw
  set Hr : ℝ := (1 - α) * C₁' ^ 2 * κ₀ ^ (α - 2) / Gamma α with hHr
  have hH₀0 : 0 ≤ H₀ := div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by linarith)
    (sq_nonneg _)) (rpow_nonneg hκ₀0.le _)) (mul_nonneg hC₁.le (rpow_nonneg hκ₀0.le _))) hΓ.le
  have hHw0 : 0 ≤ Hw := div_nonneg (mul_nonneg hC₁.le (rpow_nonneg hκ₀0.le _)) hΓ.le
  have hHr0 : 0 ≤ Hr := div_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
    (rpow_nonneg hκ₀0.le _)) hΓ.le
  refine ⟨M * H₀ + Zt * ((C₁' * σ) ^ α / Gamma (α + 1)) * a₂ * Gc +
    2 * (C₂ * σ ^ α * Pc * a₁ * Zt + σ * Zt * C₂ * σ ^ α * a₂ * Gc) +
    (C₃ * σ ^ α * M + σ * Zt * C₃ * σ ^ α * Pc * a₁) + Hw * Pc * a₁ * Zt + H₀ * M +
    2 * (Hr + H₀) * M, ?_⟩
  intro τ t U G u0 N n W hτ hW ht hNT hU hGM hδG hD2G hn2 hk hIH
  -- indices
  obtain ⟨hq8, hqν, hqν', h4q⟩ := split_index_facts hν hk
  obtain ⟨hqτ, hq2τ⟩ := split_real_facts (τ := τ) hτ hν hk hqν hqν'
  set k := n + 1 with hkdef
  set q := k / ν with hqdef
  set p := k - q with hpdef
  set Q := q - 1 with hQdef
  have hqk : q ≤ k := by omega
  have hnpQ : n = p + Q := by omega
  have hpn : p < n := by omega
  have h4p : 3 * k ≤ 4 * p := by omega
  have hp1 : 1 ≤ p := by omega
  have hQ2 : 2 ≤ Q := by omega
  -- the scale `x = kτ`
  set x : ℝ := ((n : ℝ) + 1) * τ with hxdef
  have hxk : x = (k : ℝ) * τ := by rw [hxdef, hkdef]; push_cast; ring
  have hx : 0 < x := by rw [hxdef]; positivity
  have hn2' : ((n : ℝ) + 2) * τ ≤ T := by
    have : ((n : ℝ) + 2) ≤ N := by exact_mod_cast hn2
    have := mul_le_mul_of_nonneg_right this hτ.le
    linarith
  have hp_real : (p : ℝ) = k - q := by rw [hpdef]; push_cast [hqk]; ring
  have hQ_real : (Q : ℝ) = q - 1 := by rw [hQdef]; push_cast [show 1 ≤ q by omega]; ring
  have hn_real : (n : ℝ) = p + Q := by exact_mod_cast hnpQ
  have hk_real : (k : ℝ) = n + 1 := by rw [hkdef]; push_cast; ring
  have h4p' : 3 * (k : ℝ) ≤ 4 * p := by exact_mod_cast h4p
  have hwinp : x / 2 ≤ (p : ℝ) * τ := by
    have h : (k : ℝ) ≤ 2 * p := by linarith
    have := mul_le_mul_of_nonneg_right h hτ.le
    rw [hxk]; linarith
  have hQτ : (Q : ℝ) * τ ≤ σ * x := by
    rw [hQ_real, hσ, hxk]
    have : (q : ℝ) * τ ≤ (k : ℝ) * τ * (ν : ℝ)⁻¹ := by rw [← div_eq_mul_inv]; exact hqτ
    linarith
  have hQ1τ : x / (2 * ν) ≤ ((Q : ℝ) - 1) * τ := by
    rw [hQ_real, hxk]; linarith
  have hκx : κ₀ * x ^ r ≤ c₁' * x ^ (r - 1) * (((Q : ℝ) - 1) * τ) := by
    have e : κ₀ * x ^ r = c₁' * x ^ (r - 1) * (x / (2 * ν)) := by
      rw [hκ₀, show x ^ r = x ^ (r - 1) * x by rw [← rpow_add_one hx.ne']; ring_nf]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hQ1τ (mul_nonneg hc₁.le (rpow_nonneg hx.le _))
  -- the decomposition
  have hdec := second_diff_decomp (A := ab1Weight α t) (K := fun m i => kernelInt α (t m - t i))
    G p Q (fun m i => rfl)
    (by show kernelInt α (t (p + Q) - t (p + Q)) = 0; rw [sub_self, kernelInt_zero hα0])
    (by show kernelInt α (t (p + Q + 1) - t (p + Q + 1)) = 0; rw [sub_self, kernelInt_zero hα0])
    (by show kernelInt α (t (p + Q + 2) - t (p + Q + 2)) = 0; rw [sub_self, kernelInt_zero hα0])
  rw [← hnpQ] at hdec
  have hUdiff : U (n + 2) - (2 : ℝ) • U (n + 1) + U n =
      (∑ i ∈ Finset.range (n + 2), ab1Weight α t (n + 2) i • G i) -
        (2 : ℝ) • (∑ i ∈ Finset.range (n + 1), ab1Weight α t (n + 1) i • G i) +
        ∑ i ∈ Finset.range n, ab1Weight α t n i • G i := by
    rw [hU (n + 2) hn2, hU (n + 1) (by omega), hU n (by omega)]
    module
  rw [hUdiff, hdec]
  refine (norm_add7_le _ _ _ _ _ _ _).trans ?_
  -- facts about the nodes
  have hxT : x ≤ T := by rw [hxdef]; linarith
  have hn0τ : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ.le
  have hx2 : ((n : ℝ) + 2) * τ ≤ 2 * x := by rw [hxdef]; linarith
  have hpτn : (p : ℝ) * τ ≤ (n : ℝ) * τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hpn.le) hτ.le
  have hnτx : (n : ℝ) * τ ≤ x := by rw [hxdef]; linarith
  have hQτn : (Q : ℝ) * τ = (n : ℝ) * τ - (p : ℝ) * τ := by rw [hn_real]; ring
  have hQ2τ : 2 * τ ≤ (Q : ℝ) * τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hQ2) hτ.le
  have hpτ : x / 2 ≤ (p : ℝ) * τ := hwinp
  have hnp : (p : ℝ) + 2 ≤ n := by
    have : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
    rw [hn_real]; linarith
  have hmono : ∀ i j, i ≤ j → j ≤ N → t i ≤ t j := fun i j hij hj =>
    hP.node_mono hτ ht hNT hij hj
  have ht' : ∀ j ≤ n + 2, t j = φ (j * τ) := fun j hj => ht j (by omega)
  have htn : t n = φ ((n : ℝ) * τ) := ht n (by omega)
  have htp : t p = φ ((p : ℝ) * τ) := ht p (by omega)
  have htn1 : t (n + 1) = φ (((n : ℝ) + 1) * τ) := by rw [ht (n + 1) (by omega)]; push_cast; rfl
  have htn2 : t (n + 2) = φ (((n : ℝ) + 2) * τ) := by rw [ht (n + 2) hn2]; push_cast; rfl
  have htp1 : t (p + 1) = φ (((p : ℝ) + 1) * τ) := by rw [ht (p + 1) (by omega)]; push_cast; rfl
  have htp2 : t (p + 2) = φ (((p : ℝ) + 2) * τ) := by rw [ht (p + 2) (by omega)]; push_cast; rfl
  have hQτ' : ((n : ℝ) + 2) * τ - ((p : ℝ) + 2) * τ = (Q : ℝ) * τ := by rw [hn_real]; ring
  have hxr0 : 0 ≤ x ^ (r - 1) := rpow_nonneg hx.le _
  have hδ1 : κ₀ * x ^ r ≤ t n - t p := by
    have h := (hP.sub_window (x := x) (a := (p : ℝ) * τ) (b := (n : ℝ) * τ) hx hpτ
      hpτn (by linarith) (by linarith)).1
    rw [htn, htp]
    have e : (n : ℝ) * τ - (p : ℝ) * τ = (Q : ℝ) * τ := by rw [hn_real]; ring
    rw [e] at h
    have : c₁' * x ^ (r - 1) * (((Q : ℝ) - 1) * τ) ≤ c₁' * x ^ (r - 1) * ((Q : ℝ) * τ) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc₁.le hxr0)
    linarith
  have hδ2 : κ₀ * x ^ r ≤ t (n + 2) - t (p + 2) := by
    have h := (hP.sub_window (x := x) (a := ((p : ℝ) + 2) * τ) (b := ((n : ℝ) + 2) * τ) hx
      (by linarith) (by linarith) hx2 hn2').1
    rw [htn2, htp2]
    rw [hQτ'] at h
    have : c₁' * x ^ (r - 1) * (((Q : ℝ) - 1) * τ) ≤ c₁' * x ^ (r - 1) * ((Q : ℝ) * τ) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc₁.le hxr0)
    linarith
  have hδ3 : κ₀ * x ^ r ≤ t (n + 1) - t (p + 2) := by
    have h := (hP.sub_window (x := x) (a := ((p : ℝ) + 2) * τ) (b := ((n : ℝ) + 1) * τ) hx
      (by linarith) (by linarith) (by linarith) (by linarith)).1
    rw [htn1, htp2]
    have e : ((n : ℝ) + 1) * τ - ((p : ℝ) + 2) * τ = ((Q : ℝ) - 1) * τ := by rw [hn_real]; ring
    rw [e] at h
    linarith
  have hh1 : t (p + 2) - t (p + 1) ≤ C₁' * x ^ (r - 1) * τ := by
    have h := (hP.sub_window (x := x) (a := ((p : ℝ) + 1) * τ) (b := ((p : ℝ) + 2) * τ) hx
      (by linarith) (by linarith) (by linarith) (by linarith)).2
    rw [htp2, htp1]
    have e : ((p : ℝ) + 2) * τ - ((p : ℝ) + 1) * τ = τ := by ring
    rwa [e] at h
  have hh1' : 0 ≤ t (p + 2) - t (p + 1) := sub_nonneg.mpr (hmono _ _ (by omega) (by omega))
  have hD2 : t (n + 2) - t (p + 2) ≤ C₁' * x ^ (r - 1) * (σ * x) := by
    have h := (hP.sub_window (x := x) (a := ((p : ℝ) + 2) * τ) (b := ((n : ℝ) + 2) * τ) hx
      (by linarith) (by linarith) hx2 hn2').2
    rw [htn2, htp2]
    rw [hQτ'] at h
    exact h.trans (mul_le_mul_of_nonneg_left hQτ (mul_nonneg hC₁.le hxr0))
  have hxZ : x ^ (r * α) ≤ Zt :=
    rpow_le_rpow hx.le hxT (mul_nonneg (by linarith [hP.r_ge]) hα0.le)
  have hxx : x ^ (r * α - 1) * x ^ (r * α - 1) = x ^ (r * α - 2) * x ^ (r * α) := by
    rw [← rpow_add hx, ← rpow_add hx]; congr 1; ring
  have hxx' : x * x ^ (r * α - 1) = x ^ (r * α) := by
    rw [mul_comm, ← rpow_add_one hx.ne']; ring_nf
  -- window bounds for the powers of the nodes
  have hwin_pow : ∀ (y : ℝ) (e : ℝ), x / 2 ≤ y → y ≤ 2 * x → y ^ e ≤ 2 ^ |e| * x ^ e :=
    fun y e h1 h2 => rpow_le_two_rpow_abs_mul_of_half_le hx h1 h2 e
  -- first differences of `G` near `x`
  have hδGb : ∀ j, p ≤ j → j ≤ n → ‖G (j + 1) - G j‖ ≤ τ * x ^ (r * α - 1) * (Pc * a₁) := by
    intro j hpj hjn
    have h := hδG j (by omega)
    have hj1 : (p : ℝ) * τ ≤ (j : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hpj) hτ.le
    have hj2 : (j : ℝ) * τ ≤ (n : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) hτ.le
    have hw := hwin_pow (((j : ℝ) + 1) * τ) (r * α - 1) (by linarith) (by linarith)
    calc ‖G (j + 1) - G j‖ ≤ τ * Pc * (((j : ℝ) + 1) * τ) ^ (r * α - 1) := h
      _ ≤ τ * Pc * (2 ^ |r * α - 1| * x ^ (r * α - 1)) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg hτ.le hPc)
      _ = τ * x ^ (r * α - 1) * (Pc * a₁) := by rw [ha₁]; ring
  -- second differences of `G` near `x`
  have hD2Gb : ∀ l < Q, ‖G (p + l + 2) - (2 : ℝ) • G (p + l + 1) + G (p + l)‖ ≤
      τ ^ 2 * x ^ (r * α - 2) * (a₂ * (L * W + Gc)) := by
    intro l hl
    have h1 := hD2G (p + l) (by omega) (by omega)
    have h2 := hIH (p + l) (by omega) (by omega)
    have hc1 : (p : ℝ) * τ ≤ ((p + l : ℕ) : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show p ≤ p + l by omega)) hτ.le
    have hc2 : (((p + l : ℕ) : ℝ) + 2) * τ ≤ ((n : ℝ) + 1) * τ :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show p + l + 2 ≤ n + 1 by omega)) hτ.le
    have hw1 := hwin_pow ((((p + l : ℕ) : ℝ) + 1) * τ) (r * α - 2) (by linarith) (by linarith)
    have hw2 := hwin_pow ((((p + l : ℕ) : ℝ) + 2) * τ) (r * α - 2) (by linarith) (by linarith)
    have hxa : 0 ≤ x ^ (r * α - 2) := rpow_nonneg hx.le _
    calc ‖G (p + l + 2) - (2 : ℝ) • G (p + l + 1) + G (p + l)‖
        ≤ L * ‖U (p + l + 2) - (2 : ℝ) • U (p + l + 1) + U (p + l)‖ +
          τ ^ 2 * Gc * ((((p + l : ℕ) : ℝ) + 1) * τ) ^ (r * α - 2) := h1
      _ ≤ L * (τ ^ 2 * W * (2 ^ |r * α - 2| * x ^ (r * α - 2))) +
          τ ^ 2 * Gc * (2 ^ |r * α - 2| * x ^ (r * α - 2)) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left (h2.trans _) hL
            exact mul_le_mul_of_nonneg_left hw2 (mul_nonneg (sq_nonneg τ) hW)
          · exact mul_le_mul_of_nonneg_left hw1 (mul_nonneg (sq_nonneg τ) hGc)
      _ = τ ^ 2 * x ^ (r * α - 2) * (a₂ * (L * W + Gc)) := by rw [ha₂]; ring
  -- the seven pieces
  have b1 : ‖∑ i ∈ Finset.range p, (ab1Weight α t (n + 2) i - 2 * ab1Weight α t (n + 1) i +
      ab1Weight α t n i) • G i‖ ≤ τ ^ 2 * x ^ (r * α - 2) * (M * H₀) := by
    have hb := hP.hist_bound hα0 hα1 hτ (t := t) (n := n) (p := p) ht' hn2' (by omega) hpn
    have hn := norm_hist_bound (τ := τ) (K := C₁') hα0 hα1 hx hκ₀0 hδ1 hC₁.le
    calc _ ≤ ∑ i ∈ Finset.range p, ‖(ab1Weight α t (n + 2) i - 2 * ab1Weight α t (n + 1) i +
          ab1Weight α t n i) • G i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range p, |ab1Weight α t (n + 2) i - 2 * ab1Weight α t (n + 1) i +
          ab1Weight α t n i| * M := by
          apply Finset.sum_le_sum; intro i hi
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (hGM i (by have := Finset.mem_range.mp hi; omega)) (abs_nonneg _)
      _ = (∑ i ∈ Finset.range p, |ab1Weight α t (n + 2) i - 2 * ab1Weight α t (n + 1) i +
          ab1Weight α t n i|) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ (τ ^ 2 * x ^ (r * α - 2) * H₀) * M := mul_le_mul_of_nonneg_right (hb.trans hn) hM
      _ = _ := by ring
  have b2 : ‖∑ l ∈ Finset.range Q, ab1Weight α t (n + 2) (p + l + 2) •
      (G (p + l + 2) - (2 : ℝ) • G (p + l + 1) + G (p + l))‖ ≤
      τ ^ 2 * x ^ (r * α - 2) * (Zt * ((C₁' * σ) ^ α / Gamma (α + 1)) * a₂ * (L * W + Gc)) := by
    have hA0 : ∀ l < Q, 0 ≤ ab1Weight α t (n + 2) (p + l + 2) := by
      intro l hl
      simp only [ab1Weight]
      have h1 := hmono (p + l + 2) (p + l + 2 + 1) (by omega) (by omega)
      have h2 := hmono (p + l + 2 + 1) (n + 2) (by omega) hn2
      exact sub_nonneg.mpr (kernelInt_le_kernelInt hα0 (sub_nonneg.mpr h2)
        (sub_le_sub_left h1 (t (n + 2))))
    have hsum : ∑ l ∈ Finset.range Q, ab1Weight α t (n + 2) (p + l + 2) =
        kernelInt α (t (n + 2) - t (p + 2)) := by
      have h := Finset.sum_range_sub' (fun l => kernelInt α (t (n + 2) - t (p + l + 2))) Q
      rw [show p + 0 + 2 = p + 2 by ring, show p + Q + 2 = n + 2 by omega, sub_self,
        kernelInt_zero hα0, sub_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [ab1Weight]
      rw [show p + l + 2 + 1 = p + (l + 1) + 2 by ring]
    have hK := kernelInt_le_of_le_mul hα0 hx (sub_nonneg.mpr (hmono _ _ (by omega) hn2)) hD2
      hC₁.le hσ0.le
    have hcoef : 0 ≤ τ ^ 2 * x ^ (r * α - 2) * (a₂ * (L * W + Gc)) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (rpow_nonneg hx.le _))
        (mul_nonneg ha₂0 (add_nonneg (mul_nonneg hL hW) hGc))
    calc _ ≤ ∑ l ∈ Finset.range Q, ‖ab1Weight α t (n + 2) (p + l + 2) •
          (G (p + l + 2) - (2 : ℝ) • G (p + l + 1) + G (p + l))‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.range Q, ab1Weight α t (n + 2) (p + l + 2) *
          (τ ^ 2 * x ^ (r * α - 2) * (a₂ * (L * W + Gc))) := by
          apply Finset.sum_le_sum; intro l hl
          have hl' := Finset.mem_range.mp hl
          rw [norm_smul, Real.norm_of_nonneg (hA0 l hl')]
          exact mul_le_mul_of_nonneg_left (hD2Gb l hl') (hA0 l hl')
      _ = kernelInt α (t (n + 2) - t (p + 2)) *
          (τ ^ 2 * x ^ (r * α - 2) * (a₂ * (L * W + Gc))) := by rw [← Finset.sum_mul, hsum]
      _ ≤ (x ^ (r * α) * ((C₁' * σ) ^ α / Gamma (α + 1))) *
          (τ ^ 2 * x ^ (r * α - 2) * (a₂ * (L * W + Gc))) :=
          mul_le_mul_of_nonneg_right hK hcoef
      _ ≤ (Zt * ((C₁' * σ) ^ α / Gamma (α + 1))) *
          (τ ^ 2 * x ^ (r * α - 2) * (a₂ * (L * W + Gc))) := by
          apply mul_le_mul_of_nonneg_right _ hcoef
          exact mul_le_mul_of_nonneg_right hxZ
            (div_nonneg (rpow_nonneg (mul_nonneg hC₁.le hσ0.le) _) hΓ1.le)
      _ = _ := by ring
  have hjs : ∀ j, p ≤ j → j + 1 ≤ n → 0 < ((n : ℝ) - j) * τ ∧ ((n : ℝ) - j) * τ ≤ σ * x := by
    intro j hpj hjn
    have h1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
    have h2 : (p : ℝ) ≤ j := by exact_mod_cast hpj
    refine ⟨mul_pos (by linarith) hτ, ?_⟩
    have : ((n : ℝ) - j) * τ ≤ (Q : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by rw [hn_real]; linarith) hτ.le
    exact this.trans hQτ
  have hΔΘ : ∀ j, p ≤ j → j ≤ n → |kernelInt α (t (n + 2) - t (j + 2)) -
      kernelInt α (t (n + 1) - t (j + 1))| ≤ τ * x ^ (r * α - 1) * (C₂ * σ ^ α) := by
    intro j hpj hjn
    have hnn : 0 ≤ τ * x ^ (r * α - 1) * (C₂ * σ ^ α) :=
      mul_nonneg (mul_nonneg hτ.le (rpow_nonneg hx.le _))
        (mul_nonneg hC₂0 (rpow_nonneg hσ0.le _))
    rcases eq_or_lt_of_le hjn with hj | hj
    · rw [hj, sub_self, sub_self, sub_self, abs_zero]; exact hnn
    · have hjn' : j + 1 ≤ n := hj
      have hw : x / 2 ≤ ((j : ℝ) + 1) * τ := by
        have : (p : ℝ) * τ ≤ (j : ℝ) * τ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hpj) hτ.le
        linarith
      have h := hP.theta_diff_bound hα0 hα1 hτ (t := t) (n := n) (j := j) ht' hn2' hxdef hjn' hw
      obtain ⟨hs, hsσ⟩ := hjs j hpj hjn'
      exact h.trans (norm_theta_diff hα0 hx hs hsσ hc₁ hC₁.le hτ.le)
  have hΔ2Θ : ∀ j, p ≤ j → j ≤ n → |kernelInt α (t (n + 2) - t (j + 2)) -
      2 * kernelInt α (t (n + 1) - t (j + 1)) + kernelInt α (t n - t j)| ≤
      τ ^ 2 * x ^ (r * α - 2) * (C₃ * σ ^ α) := by
    intro j hpj hjn
    have hnn : 0 ≤ τ ^ 2 * x ^ (r * α - 2) * (C₃ * σ ^ α) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (rpow_nonneg hx.le _))
        (mul_nonneg hC₃0 (rpow_nonneg hσ0.le _))
    rcases eq_or_lt_of_le hjn with hj | hj
    · rw [hj, sub_self, sub_self, sub_self, kernelInt_zero hα0]; simpa using hnn
    · have hjn' : j + 1 ≤ n := hj
      have hw : x / 2 ≤ (j : ℝ) * τ := by
        have : (p : ℝ) * τ ≤ (j : ℝ) * τ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hpj) hτ.le
        linarith
      have h := hP.theta_second_diff_bound hα0 hα1 hτ (t := t) (n := n) (j := j) ht' hn2' hxdef
        hjn' hw
      obtain ⟨hs, hsσ⟩ := hjs j hpj hjn'
      exact h.trans (norm_theta_second_diff hα0 hα1 hx hs hsσ hc₁ hC₁.le)
  have hQx : (Q : ℝ) * (τ * x ^ (r * α - 1)) ≤ σ * Zt := by
    calc (Q : ℝ) * (τ * x ^ (r * α - 1)) = ((Q : ℝ) * τ) * x ^ (r * α - 1) := by ring
      _ ≤ (σ * x) * x ^ (r * α - 1) := mul_le_mul_of_nonneg_right hQτ (rpow_nonneg hx.le _)
      _ = σ * x ^ (r * α) := by rw [mul_assoc, hxx']
      _ ≤ σ * Zt := mul_le_mul_of_nonneg_left hxZ hσ0.le
  have hxxZ : x ^ (r * α - 1) * x ^ (r * α - 1) ≤ x ^ (r * α - 2) * Zt := by
    rw [hxx]; exact mul_le_mul_of_nonneg_left hxZ (rpow_nonneg hx.le _)
  have b3 : ‖(2 : ℝ) • ((kernelInt α (t (n + 2) - t (p + 2)) - kernelInt α (t (n + 1) - t (p + 1))) •
      (G (p + 1) - G p) + ∑ l ∈ Finset.range Q, (kernelInt α (t (n + 2) - t (p + l + 3)) -
        kernelInt α (t (n + 1) - t (p + l + 2))) •
        (G (p + l + 2) - (2 : ℝ) • G (p + l + 1) + G (p + l)))‖ ≤
      τ ^ 2 * x ^ (r * α - 2) * (2 * (C₂ * σ ^ α * Pc * a₁ * Zt +
        σ * Zt * C₂ * σ ^ α * a₂ * (L * W + Gc))) := by
    have hA : ‖(kernelInt α (t (n + 2) - t (p + 2)) - kernelInt α (t (n + 1) - t (p + 1))) •
        (G (p + 1) - G p)‖ ≤ τ ^ 2 * x ^ (r * α - 2) * (C₂ * σ ^ α * Pc * a₁ * Zt) := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := hΔΘ p le_rfl hpn.le
      have h2 := hδGb p le_rfl hpn.le
      calc _ ≤ (τ * x ^ (r * α - 1) * (C₂ * σ ^ α)) * (τ * x ^ (r * α - 1) * (Pc * a₁)) :=
            mul_le_mul h1 h2 (norm_nonneg _) ((abs_nonneg _).trans h1)
        _ = τ ^ 2 * (x ^ (r * α - 1) * x ^ (r * α - 1)) * (C₂ * σ ^ α * Pc * a₁) := by ring
        _ ≤ τ ^ 2 * (x ^ (r * α - 2) * Zt) * (C₂ * σ ^ α * Pc * a₁) := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxxZ (sq_nonneg τ))
            exact mul_nonneg (mul_nonneg (mul_nonneg hC₂0 (rpow_nonneg hσ0.le _)) hPc) ha₁0
        _ = _ := by ring
    have hB : ‖∑ l ∈ Finset.range Q, (kernelInt α (t (n + 2) - t (p + l + 3)) -
        kernelInt α (t (n + 1) - t (p + l + 2))) •
        (G (p + l + 2) - (2 : ℝ) • G (p + l + 1) + G (p + l))‖ ≤
        τ ^ 2 * x ^ (r * α - 2) * (σ * Zt * C₂ * σ ^ α * a₂ * (L * W + Gc)) := by
      have hc : 0 ≤ (τ * x ^ (r * α - 1) * (C₂ * σ ^ α)) *
          (τ ^ 2 * x ^ (r * α - 2) * (a₂ * (L * W + Gc))) :=
        mul_nonneg (mul_nonneg (mul_nonneg hτ.le (rpow_nonneg hx.le _))
          (mul_nonneg hC₂0 (rpow_nonneg hσ0.le _))) (mul_nonneg (mul_nonneg (sq_nonneg _)
            (rpow_nonneg hx.le _)) (mul_nonneg ha₂0 (add_nonneg (mul_nonneg hL hW) hGc)))
      calc _ ≤ ∑ l ∈ Finset.range Q, ‖(kernelInt α (t (n + 2) - t (p + l + 3)) -
            kernelInt α (t (n + 1) - t (p + l + 2))) •
            (G (p + l + 2) - (2 : ℝ) • G (p + l + 1) + G (p + l))‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.range Q, (τ * x ^ (r * α - 1) * (C₂ * σ ^ α)) *
            (τ ^ 2 * x ^ (r * α - 2) * (a₂ * (L * W + Gc))) := by
            apply Finset.sum_le_sum; intro l hl
            have hl' := Finset.mem_range.mp hl
            rw [norm_smul, Real.norm_eq_abs]
            have h1 := hΔΘ (p + l + 1) (by omega) (by omega)
            exact mul_le_mul h1 (hD2Gb l hl') (norm_nonneg _) ((abs_nonneg _).trans h1)
        _ = (Q : ℝ) * (τ * x ^ (r * α - 1)) * (C₂ * σ ^ α) *
            (τ ^ 2 * x ^ (r * α - 2) * (a₂ * (L * W + Gc))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ (σ * Zt) * (C₂ * σ ^ α) * (τ ^ 2 * x ^ (r * α - 2) * (a₂ * (L * W + Gc))) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg (sq_nonneg _)
              (rpow_nonneg hx.le _)) (mul_nonneg ha₂0 (add_nonneg (mul_nonneg hL hW) hGc)))
            exact mul_le_mul_of_nonneg_right hQx (mul_nonneg hC₂0 (rpow_nonneg hσ0.le _))
        _ = _ := by ring
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc _ ≤ 2 * (τ ^ 2 * x ^ (r * α - 2) * (C₂ * σ ^ α * Pc * a₁ * Zt) +
          τ ^ 2 * x ^ (r * α - 2) * (σ * Zt * C₂ * σ ^ α * a₂ * (L * W + Gc))) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hA hB)) (by norm_num)
      _ = _ := by ring
  have b4 : ‖(kernelInt α (t (n + 2) - t (p + 2)) - 2 * kernelInt α (t (n + 1) - t (p + 1)) +
      kernelInt α (t n - t p)) • G p + ∑ l ∈ Finset.range Q,
      (kernelInt α (t (n + 2) - t (p + l + 3)) - 2 * kernelInt α (t (n + 1) - t (p + l + 2)) +
        kernelInt α (t n - t (p + l + 1))) • (G (p + l + 1) - G (p + l))‖ ≤
      τ ^ 2 * x ^ (r * α - 2) * (C₃ * σ ^ α * M + σ * Zt * C₃ * σ ^ α * Pc * a₁) := by
    have hA : ‖(kernelInt α (t (n + 2) - t (p + 2)) - 2 * kernelInt α (t (n + 1) - t (p + 1)) +
        kernelInt α (t n - t p)) • G p‖ ≤ τ ^ 2 * x ^ (r * α - 2) * (C₃ * σ ^ α * M) := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := hΔ2Θ p le_rfl hpn.le
      calc _ ≤ (τ ^ 2 * x ^ (r * α - 2) * (C₃ * σ ^ α)) * M :=
            mul_le_mul h1 (hGM p (by omega)) (norm_nonneg _) ((abs_nonneg _).trans h1)
        _ = _ := by ring
    have hB : ‖∑ l ∈ Finset.range Q, (kernelInt α (t (n + 2) - t (p + l + 3)) -
        2 * kernelInt α (t (n + 1) - t (p + l + 2)) + kernelInt α (t n - t (p + l + 1))) •
        (G (p + l + 1) - G (p + l))‖ ≤
        τ ^ 2 * x ^ (r * α - 2) * (σ * Zt * C₃ * σ ^ α * Pc * a₁) := by
      calc _ ≤ ∑ l ∈ Finset.range Q, ‖(kernelInt α (t (n + 2) - t (p + l + 3)) -
            2 * kernelInt α (t (n + 1) - t (p + l + 2)) + kernelInt α (t n - t (p + l + 1))) •
            (G (p + l + 1) - G (p + l))‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.range Q, (τ ^ 2 * x ^ (r * α - 2) * (C₃ * σ ^ α)) *
            (τ * x ^ (r * α - 1) * (Pc * a₁)) := by
            apply Finset.sum_le_sum; intro l hl
            have hl' := Finset.mem_range.mp hl
            rw [norm_smul, Real.norm_eq_abs]
            have h1 := hΔ2Θ (p + l + 1) (by omega) (by omega)
            exact mul_le_mul h1 (hδGb (p + l) (by omega) (by omega)) (norm_nonneg _)
              ((abs_nonneg _).trans h1)
        _ = (Q : ℝ) * (τ * x ^ (r * α - 1)) * (τ ^ 2 * x ^ (r * α - 2) * (C₃ * σ ^ α)) *
            (Pc * a₁) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ (σ * Zt) * (τ ^ 2 * x ^ (r * α - 2) * (C₃ * σ ^ α)) * (Pc * a₁) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg hPc ha₁0)
            exact mul_le_mul_of_nonneg_right hQx (mul_nonneg (mul_nonneg (sq_nonneg _)
              (rpow_nonneg hx.le _)) (mul_nonneg hC₃0 (rpow_nonneg hσ0.le _)))
        _ = _ := by ring
    calc _ ≤ τ ^ 2 * x ^ (r * α - 2) * (C₃ * σ ^ α * M) +
          τ ^ 2 * x ^ (r * α - 2) * (σ * Zt * C₃ * σ ^ α * Pc * a₁) :=
          (norm_add_le _ _).trans (add_le_add hA hB)
      _ = _ := by ring
  have b5 : ‖ab1Weight α t (n + 2) (p + 1) • (G (p + 1) - G p)‖ ≤
      τ ^ 2 * x ^ (r * α - 2) * (Hw * Pc * a₁ * Zt) := by
    have hlt : t (p + 2) < t (n + 2) := by
      have := hδ2; have : 0 < κ₀ * x ^ r := mul_pos hκ₀0 (rpow_pos_of_pos hx _); linarith
    have hw := PhiData.kernelInt_sub_le hα0 hα1 (hmono (p + 1) (p + 2) (by omega) (by omega)) hlt
      (m := t (n + 2))
    have hw' := hw.trans (norm_weight_bound hα0 hα1 hx hκ₀0 hδ2 hh1' hh1)
    have h2 := hδGb p le_rfl hpn.le
    rw [norm_smul, Real.norm_eq_abs]
    have hA : ab1Weight α t (n + 2) (p + 1) =
        kernelInt α (t (n + 2) - t (p + 1)) - kernelInt α (t (n + 2) - t (p + 2)) := rfl
    rw [hA]
    calc _ ≤ (τ * x ^ (r * α - 1) * Hw) * (τ * x ^ (r * α - 1) * (Pc * a₁)) :=
          mul_le_mul hw' h2 (norm_nonneg _) ((abs_nonneg _).trans hw')
      _ = τ ^ 2 * (x ^ (r * α - 1) * x ^ (r * α - 1)) * (Hw * Pc * a₁) := by ring
      _ ≤ τ ^ 2 * (x ^ (r * α - 2) * Zt) * (Hw * Pc * a₁) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxxZ (sq_nonneg τ))
          exact mul_nonneg (mul_nonneg hHw0 hPc) ha₁0
      _ = _ := by ring
  have b6 : ‖(ab1Weight α t (n + 2) p - ab1Weight α t (n + 2) (p + 1)) • G p‖ ≤
      τ ^ 2 * x ^ (r * α - 2) * (H₀ * M) := by
    have hmT : ((n + 2 : ℕ) : ℝ) * τ ≤ T := by push_cast; exact hn2'
    have h := hP.weight_col_second_diff hα0 hα1 hτ (t := t) (m := n + 2) (p := p) hx ht' hmT
      (by omega) hpτ (by linarith)
    have h' := h.trans (norm_col_bound hα0 hα1 hx hκ₀0 hδ2 hC₁.le)
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ (τ ^ 2 * x ^ (r * α - 2) * H₀) * M :=
          mul_le_mul h' (hGM p (by omega)) (norm_nonneg _) ((abs_nonneg _).trans h')
      _ = _ := by ring
  have b7 : ‖(2 * (ab1Weight α t (n + 2) (p + 1) - ab1Weight α t (n + 1) p)) • G p‖ ≤
      τ ^ 2 * x ^ (r * α - 2) * (2 * (Hr + H₀) * M) := by
    have hrow := (hP.weight_row_diff hα0 hα1 hτ (t := t) (n := n) (p := p) ht' hn2' hxdef
      (by omega)).trans (norm_row_bound hα0 hα1 hx hκ₀0 hδ3 hC₁.le hτ.le hh1' hh1)
    have hmT : ((n + 1 : ℕ) : ℝ) * τ ≤ T := by push_cast; linarith
    have hcol := (hP.weight_col_second_diff hα0 hα1 hτ (t := t) (m := n + 1) (p := p) hx
      (fun j hj => ht j (by omega)) hmT (by omega) hpτ (by linarith)).trans
      (norm_col_bound hα0 hα1 hx hκ₀0 hδ3 hC₁.le)
    have hsum : |ab1Weight α t (n + 2) (p + 1) - ab1Weight α t (n + 1) p| ≤
        τ ^ 2 * x ^ (r * α - 2) * Hr + τ ^ 2 * x ^ (r * α - 2) * H₀ := by
      calc _ = |(ab1Weight α t (n + 2) (p + 1) - ab1Weight α t (n + 1) (p + 1)) +
            (ab1Weight α t (n + 1) (p + 1) - ab1Weight α t (n + 1) p)| := by ring_nf
        _ ≤ |ab1Weight α t (n + 2) (p + 1) - ab1Weight α t (n + 1) (p + 1)| +
            |ab1Weight α t (n + 1) (p + 1) - ab1Weight α t (n + 1) p| := abs_add_le _ _
        _ ≤ _ := by
            apply add_le_add hrow
            rw [abs_sub_comm]; exact hcol
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc _ ≤ 2 * (τ ^ 2 * x ^ (r * α - 2) * Hr + τ ^ 2 * x ^ (r * α - 2) * H₀) * M := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hsum (by norm_num)) (hGM p (by omega))
            (norm_nonneg _)
          exact mul_nonneg (by norm_num) ((abs_nonneg _).trans hsum)
      _ = _ := by ring
  -- combine
  have hσα : σ ^ α = (ν : ℝ) ^ (-α) := by
    rw [hσ, inv_rpow hνpos.le, rpow_neg hνpos.le]
  have hCσ : (C₁' * σ) ^ α = C₁' ^ α * σ ^ α := mul_rpow hC₁.le hσ0.le
  have hτx : 0 ≤ τ ^ 2 * x ^ (r * α - 2) := mul_nonneg (sq_nonneg _) (rpow_nonneg hx.le _)
  have hW1 : σ * Zt * C₂ * σ ^ α * a₂ * (L * W) ≤ Zt * C₂ * σ ^ α * a₂ * (L * W) := by
    have : 0 ≤ Zt * C₂ * σ ^ α * a₂ * (L * W) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hZt0 hC₂0) (rpow_nonneg hσ0.le _)) ha₂0)
        (mul_nonneg hL hW)
    calc σ * Zt * C₂ * σ ^ α * a₂ * (L * W) = σ * (Zt * C₂ * σ ^ α * a₂ * (L * W)) := by ring
      _ ≤ 1 * (Zt * C₂ * σ ^ α * a₂ * (L * W)) := mul_le_mul_of_nonneg_right hσ1 this
      _ = _ := one_mul _
  rw [← hσα]
  have key : M * H₀ + Zt * ((C₁' * σ) ^ α / Gamma (α + 1)) * a₂ * (L * W + Gc) +
      2 * (C₂ * σ ^ α * Pc * a₁ * Zt + σ * Zt * C₂ * σ ^ α * a₂ * (L * W + Gc)) +
      (C₃ * σ ^ α * M + σ * Zt * C₃ * σ ^ α * Pc * a₁) + Hw * Pc * a₁ * Zt + H₀ * M +
      2 * (Hr + H₀) * M ≤
      M * H₀ + Zt * ((C₁' * σ) ^ α / Gamma (α + 1)) * a₂ * Gc +
      2 * (C₂ * σ ^ α * Pc * a₁ * Zt + σ * Zt * C₂ * σ ^ α * a₂ * Gc) +
      (C₃ * σ ^ α * M + σ * Zt * C₃ * σ ^ α * Pc * a₁) + Hw * Pc * a₁ * Zt + H₀ * M +
      2 * (Hr + H₀) * M + L * a₂ * Zt * (C₁' ^ α / Gamma (α + 1) + 2 * C₂) * σ ^ α * W := by
    rw [hCσ]
    have e : Zt * (C₁' ^ α * σ ^ α / Gamma (α + 1)) * a₂ * (L * W) =
        L * a₂ * Zt * (C₁' ^ α / Gamma (α + 1)) * σ ^ α * W := by ring
    linarith [e, hW1]
  calc _ ≤ τ ^ 2 * x ^ (r * α - 2) * (M * H₀) +
        τ ^ 2 * x ^ (r * α - 2) * (Zt * ((C₁' * σ) ^ α / Gamma (α + 1)) * a₂ * (L * W + Gc)) +
        τ ^ 2 * x ^ (r * α - 2) * (2 * (C₂ * σ ^ α * Pc * a₁ * Zt +
          σ * Zt * C₂ * σ ^ α * a₂ * (L * W + Gc))) +
        τ ^ 2 * x ^ (r * α - 2) * (C₃ * σ ^ α * M + σ * Zt * C₃ * σ ^ α * Pc * a₁) +
        τ ^ 2 * x ^ (r * α - 2) * (Hw * Pc * a₁ * Zt) +
        τ ^ 2 * x ^ (r * α - 2) * (H₀ * M) +
        τ ^ 2 * x ^ (r * α - 2) * (2 * (Hr + H₀) * M) := by
        linarith [b1, b2, b3, b4, b5, b6, b7]
    _ ≤ _ := by
        rw [← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add]
        apply mul_le_mul_of_nonneg_left _ hτx
        linarith [key]

/-! ### Absorption: the uniform bound on the second differences -/

/-- There is `ν ≥ 4` with `A ν^{-α} ≤ 1/2`. -/
lemma exists_nat_rpow_neg_le_half (hα0 : 0 < α) {A : ℝ} (hA : 0 ≤ A) :
    ∃ ν : ℕ, 4 ≤ ν ∧ A * (ν : ℝ) ^ (-α) ≤ 1 / 2 := by
  refine ⟨max 4 ⌈(2 * A) ^ α⁻¹⌉₊, le_max_left _ _, ?_⟩
  set ν := max 4 ⌈(2 * A) ^ α⁻¹⌉₊
  have hν : (4 : ℝ) ≤ ν := by exact_mod_cast le_max_left 4 ⌈(2 * A) ^ α⁻¹⌉₊
  have hνpos : (0 : ℝ) < ν := by linarith
  have h1 : (2 * A) ^ α⁻¹ ≤ (ν : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 ⌈(2 * A) ^ α⁻¹⌉₊)
  have h2 : 2 * A ≤ (ν : ℝ) ^ α := by
    have := rpow_le_rpow (rpow_nonneg (by linarith) _) h1 hα0.le
    rwa [← rpow_mul (by linarith), inv_mul_cancel₀ hα0.ne', rpow_one] at this
  have hνα : 0 < (ν : ℝ) ^ α := rpow_pos_of_pos hνpos _
  rw [rpow_neg hνpos.le, ← div_eq_mul_inv, div_le_iff₀ hνα]
  linarith

/-- **Uniform bound** on the second differences `U_{n+2} - 2U_{n+1} + U_n` of a single mesh,
`‖·‖ ≤ τ² B x_{n+2}^{rα-2}`, with `B` independent of the mesh. -/
lemma second_diff_uniform {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}
    (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα0 : 0 < α) (hα1 : α < 1)
    {L M Pc Gc Fc : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hPc : 0 ≤ Pc) (hGc : 0 ≤ Gc)
    (hFc : 0 ≤ Fc) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ : ℝ) (t : ℕ → ℝ) (U G : ℕ → E) (u0 : E) (N : ℕ), 0 < τ →
      (∀ j ≤ N, t j = φ (j * τ)) → (N : ℝ) * τ ≤ T →
      (∀ m ≤ N, U m = u0 + ∑ i ∈ Finset.range m, ab1Weight α t m i • G i) →
      (∀ j ≤ N, ‖G j‖ ≤ M) →
      (∀ j, j + 1 ≤ N → ‖G (j + 1) - G j‖ ≤ τ * Pc * (((j : ℝ) + 1) * τ) ^ (r * α - 1)) →
      (∀ j, 1 ≤ j → j + 2 ≤ N → ‖G (j + 2) - (2 : ℝ) • G (j + 1) + G j‖ ≤
        L * ‖U (j + 2) - (2 : ℝ) • U (j + 1) + U j‖ +
          τ ^ 2 * Gc * (((j : ℝ) + 1) * τ) ^ (r * α - 2)) →
      (∀ j, j + 1 ≤ N → ‖U (j + 1) - U j‖ ≤ τ * Fc * (((j : ℝ) + 1) * τ) ^ (r * α - 1)) →
      ∀ n, n + 2 ≤ N → ‖U (n + 2) - (2 : ℝ) • U (n + 1) + U n‖ ≤
        τ ^ 2 * B * (((n : ℝ) + 2) * τ) ^ (r * α - 2) := by
  obtain ⟨κ, hκ, hmain⟩ := main_second_diff_estimate (E := E) hP hα0 hα1 hL hM hPc hGc
  set a₁ : ℝ := (2 : ℝ) ^ |r * α - 1| with ha₁
  set a₂ : ℝ := (2 : ℝ) ^ |r * α - 2| with ha₂
  have ha₁0 : 0 ≤ a₁ := by positivity
  have ha₂0 : 0 ≤ a₂ := by positivity
  obtain ⟨ν, hν4, hνsmall⟩ := exists_nat_rpow_neg_le_half hα0 (mul_nonneg ha₂0 hκ)
  obtain ⟨K₀, hK₀⟩ := hmain ν hν4
  set B : ℝ := max (Fc * (1 + a₁) * (8 * ν + 1)) (2 * a₂ * max K₀ 0) with hB
  have hB1 : Fc * (1 + a₁) * (8 * ν + 1) ≤ B := le_max_left _ _
  have hB2 : 2 * a₂ * max K₀ 0 ≤ B := le_max_right _ _
  have hB0 : 0 ≤ B :=
    le_trans (mul_nonneg (mul_nonneg (by norm_num) ha₂0) (le_max_right _ _)) hB2
  refine ⟨B, hB0, ?_⟩
  intro τ t U G u0 N hτ ht hNT hU hGM hδG hD2G hδU n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn2
    set z : ℝ := ((n : ℝ) + 2) * τ with hz
    have hz0 : 0 < z := by positivity
    have hzτ : τ ≤ z := by rw [hz]; have := Nat.cast_nonneg (α := ℝ) n; nlinarith
    have hw : ∀ e : ℝ, (((n : ℝ) + 1) * τ) ^ e ≤ 2 ^ |e| * z ^ e := fun e =>
      rpow_le_two_rpow_abs_mul_of_half_le hz0 (by rw [hz]; nlinarith) (by rw [hz]; nlinarith) e
    by_cases hsmall : n + 1 < 8 * ν
    · -- few cells: the first differences suffice
      have h1 := hδU (n + 1) hn2
      have h2 := hδU n (by omega)
      have e1 : (((n + 1 : ℕ) : ℝ) + 1) * τ = z := by rw [hz]; push_cast; ring
      rw [e1] at h1
      have hsplit : U (n + 2) - (2 : ℝ) • U (n + 1) + U n =
          (U (n + 1 + 1) - U (n + 1)) - (U (n + 1) - U n) := by module
      have hzz : τ * z ^ (r * α - 1) = τ ^ 2 * ((n : ℝ) + 2) * z ^ (r * α - 2) := by
        have : z ^ (r * α - 1) = z * z ^ (r * α - 2) := by
          rw [show r * α - 1 = 1 + (r * α - 2) by ring, rpow_add hz0, rpow_one]
        rw [this, hz]; ring
      have hn8 : ((n : ℝ) + 2) ≤ 8 * ν + 1 := by
        have : n + 2 ≤ 8 * ν + 1 := by omega
        exact_mod_cast this
      rw [hsplit]
      calc ‖U (n + 1 + 1) - U (n + 1) - (U (n + 1) - U n)‖
          ≤ ‖U (n + 1 + 1) - U (n + 1)‖ + ‖U (n + 1) - U n‖ := norm_sub_le _ _
        _ ≤ τ * Fc * z ^ (r * α - 1) + τ * Fc * (2 ^ |r * α - 1| * z ^ (r * α - 1)) :=
            add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left (hw _)
              (mul_nonneg hτ.le hFc)))
        _ = Fc * (1 + a₁) * (τ * z ^ (r * α - 1)) := by rw [ha₁]; ring
        _ = Fc * (1 + a₁) * ((n : ℝ) + 2) * (τ ^ 2 * z ^ (r * α - 2)) := by rw [hzz]; ring
        _ ≤ Fc * (1 + a₁) * (8 * ν + 1) * (τ ^ 2 * z ^ (r * α - 2)) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg _)
              (rpow_nonneg hz0.le _))
            exact mul_le_mul_of_nonneg_left hn8 (mul_nonneg hFc (by linarith))
        _ ≤ B * (τ ^ 2 * z ^ (r * α - 2)) :=
            mul_le_mul_of_nonneg_right hB1 (mul_nonneg (sq_nonneg _) (rpow_nonneg hz0.le _))
        _ = τ ^ 2 * B * z ^ (r * α - 2) := by ring
    · -- many cells: the main estimate and absorption
      have hk : 8 * ν ≤ n + 1 := by omega
      have hIH : ∀ j, n + 1 - (n + 1) / ν ≤ j → j + 1 ≤ n →
          ‖U (j + 2) - (2 : ℝ) • U (j + 1) + U j‖ ≤
            τ ^ 2 * B * (((j : ℝ) + 2) * τ) ^ (r * α - 2) :=
        fun j _ hj => ih j (by omega) (by omega)
      have h := hK₀ τ t U G u0 N n B hτ hB0 ht hNT hU hGM hδG hD2G hn2 hk hIH
      have hbr : 0 ≤ max K₀ 0 + κ * (ν : ℝ) ^ (-α) * B :=
        add_nonneg (le_max_right _ _) (mul_nonneg (mul_nonneg hκ
          (rpow_nonneg (Nat.cast_nonneg ν) _)) hB0)
      calc ‖U (n + 2) - (2 : ℝ) • U (n + 1) + U n‖
          ≤ τ ^ 2 * (((n : ℝ) + 1) * τ) ^ (r * α - 2) * (K₀ + κ * (ν : ℝ) ^ (-α) * B) := h
        _ ≤ τ ^ 2 * (((n : ℝ) + 1) * τ) ^ (r * α - 2) *
            (max K₀ 0 + κ * (ν : ℝ) ^ (-α) * B) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _)
              (rpow_nonneg (by positivity) _))
            linarith [le_max_left K₀ 0]
        _ ≤ τ ^ 2 * (a₂ * z ^ (r * α - 2)) * (max K₀ 0 + κ * (ν : ℝ) ^ (-α) * B) := by
            apply mul_le_mul_of_nonneg_right _ hbr
            exact mul_le_mul_of_nonneg_left (hw _) (sq_nonneg _)
        _ = τ ^ 2 * z ^ (r * α - 2) * (a₂ * max K₀ 0 + a₂ * κ * (ν : ℝ) ^ (-α) * B) := by ring
        _ ≤ τ ^ 2 * z ^ (r * α - 2) * (B / 2 + B / 2) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (rpow_nonneg hz0.le _))
            have e1 : a₂ * max K₀ 0 ≤ B / 2 := by linarith
            have e2 : a₂ * κ * (ν : ℝ) ^ (-α) * B ≤ B / 2 := by
              have := mul_le_mul_of_nonneg_right hνsmall hB0
              linarith
            linarith
        _ = τ ^ 2 * B * z ^ (r * α - 2) := by ring

/-! ### From second differences to second divided differences -/

namespace PhiData

variable {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}

/-- Lower bound for a step of the mesh `t_j = φ(jτ)`: if `(i+1)τ ≥ y/2` then
`t_{i+1} - t_i ≥ c (y/4)^{r-1} τ/2`. -/
lemma step_lower (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {τ y : ℝ} (hτ : 0 < τ) (i : ℕ)
    (hi : ((i : ℝ) + 1) * τ ≤ T) (hy : 0 < y) (hiy : y / 2 ≤ ((i : ℝ) + 1) * τ)
    (hτy : τ ≤ y / 2) :
    c / (2 * 4 ^ (r - 1)) * y ^ (r - 1) * τ ≤ φ (((i : ℝ) + 1) * τ) - φ ((i : ℝ) * τ) := by
  have hr := hP.r_ge
  set b : ℝ := ((i : ℝ) + 1) * τ
  have ha : 0 ≤ b - τ / 2 := by linarith
  have h1 := (hP.sub_bounds (a := b - τ / 2) (b := b) ha (by linarith) hi).1
  have h2 := hP.le_of_le (a := (i : ℝ) * τ) (b := b - τ / 2) (by positivity)
    (by simp only [b]; linarith) (by linarith)
  have h3 : y / 4 ≤ b - τ / 2 := by linarith
  have h4 : (y / 4) ^ (r - 1) ≤ (b - τ / 2) ^ (r - 1) :=
    rpow_le_rpow (by positivity) h3 (by linarith)
  have e : (y / 4) ^ (r - 1) = y ^ (r - 1) / 4 ^ (r - 1) := div_rpow hy.le (by norm_num) _
  have h4pos : (0 : ℝ) < 4 ^ (r - 1) := by positivity
  calc c / (2 * 4 ^ (r - 1)) * y ^ (r - 1) * τ = c * (y / 4) ^ (r - 1) * (τ / 2) := by
        rw [e]; field_simp
    _ ≤ c * (b - τ / 2) ^ (r - 1) * (τ / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hP.c_pos.le) (by linarith)
    _ = c * (b - τ / 2) ^ (r - 1) * (b - (b - τ / 2)) := by ring
    _ ≤ φ b - φ (b - τ / 2) := h1
    _ ≤ φ b - φ ((i : ℝ) * τ) := by linarith

/-- Upper bound for a step of the mesh: if `(i+1)τ ≤ y` then `t_{i+1} - t_i ≤ C y^{r-1} τ`. -/
lemma step_upper (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) {τ y : ℝ} (hτ : 0 < τ) (i : ℕ)
    (hi : ((i : ℝ) + 1) * τ ≤ T) (hiy : ((i : ℝ) + 1) * τ ≤ y) :
    φ (((i : ℝ) + 1) * τ) - φ ((i : ℝ) * τ) ≤ C * y ^ (r - 1) * τ := by
  have hr := hP.r_ge
  have h := (hP.sub_bounds (a := (i : ℝ) * τ) (b := ((i : ℝ) + 1) * τ) (by positivity)
    (by nlinarith) hi).2
  have e : ((i : ℝ) + 1) * τ - (i : ℝ) * τ = τ := by ring
  rw [e] at h
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ hτ.le
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hiy (by linarith))
    hP.C_pos.le

end PhiData

set_option maxHeartbeats 400000 in
/-- **Second divided differences.** On the meshes `t_j = φ(jT/N)`, bounds
`‖U_{j+1} - U_j‖ ≤ τ F x_{j+1}^{rα-1}` and `‖U_{n+2} - 2U_{n+1} + U_n‖ ≤ τ² B x_{n+2}^{rα-2}`
give the weighted bound on the second divided differences, uniformly in `N`. -/
lemma secondDiffBound_of_second_diff {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}
    (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα0 : 0 < α) (hα1 : α < 1) {B Fc : ℝ}
    (hFc : 0 ≤ Fc) :
    ∃ C' : ℝ, ∀ (m : Mesh T) (U : ℕ → E), (∀ j ≤ m.N, m.t j = φ (j * (T / m.N))) →
      (∀ j, j + 1 ≤ m.N → ‖U (j + 1) - U j‖ ≤
        (T / m.N) * Fc * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1)) →
      (∀ n, n + 2 ≤ m.N → ‖U (n + 2) - (2 : ℝ) • U (n + 1) + U n‖ ≤
        (T / m.N) ^ 2 * B * (((n : ℝ) + 2) * (T / m.N)) ^ (r * α - 2)) →
      SecondDiffBound α m U C' := by
  have hT := hP.T_pos
  have hr := hP.r_ge
  set cl : ℝ := c / (2 * 4 ^ (r - 1)) with hcl
  have hcl0 : 0 < cl := div_pos hP.c_pos (by positivity)
  set Cd : ℝ := PhiData.windowUpper r C * 2 ^ |r - 2| + 4 * C with hCd
  have hCd0 : 0 ≤ Cd := add_nonneg (mul_nonneg hP.windowUpper_pos.le (by positivity))
    (by linarith [hP.C_pos])
  set a₁ : ℝ := (2 : ℝ) ^ |r * α - 1| with ha₁
  have ha₁0 : 0 ≤ a₁ := by positivity
  refine ⟨C ^ (2 - α) * (B / cl ^ 2 + Cd * Fc * a₁ / cl ^ 3), ?_⟩
  intro m U hm hδU hD2U k hk1 hkN
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hNpos : 0 < m.N := by omega
  set τ : ℝ := T / m.N with hτdef
  have hNr : (0 : ℝ) < m.N := Nat.cast_pos.mpr hNpos
  have hτ : 0 < τ := div_pos hT hNr
  have hNτ : (m.N : ℝ) * τ = T := by rw [hτdef]; field_simp
  have hn2N : ((n : ℝ) + 2) ≤ m.N := by exact_mod_cast (show n + 2 ≤ m.N by omega)
  set y : ℝ := ((n : ℝ) + 2) * τ with hydef
  have hy : 0 < y := by positivity
  have hyT : y ≤ T := by rw [← hNτ]; exact mul_le_mul_of_nonneg_right hn2N hτ.le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnτ0 : 0 ≤ (n : ℝ) * τ := mul_nonneg hn0 hτ.le
  have hyeq : y = (n : ℝ) * τ + 2 * τ := by rw [hydef]; ring
  have hτy : τ ≤ y / 2 := by linarith
  -- nodes
  have htn : m.t n = φ ((n : ℝ) * τ) := hm n (by omega)
  have htn1 : m.t (n + 1) = φ (((n : ℝ) + 1) * τ) := by
    rw [hm (n + 1) (by omega)]; congr 1; push_cast; ring
  have htn2 : m.t (n + 2) = φ (((n : ℝ) + 1 + 1) * τ) := by
    rw [hm (n + 2) (by omega)]; congr 1; push_cast; ring
  have hhn : m.h n = φ (((n : ℝ) + 1) * τ) - φ ((n : ℝ) * τ) := by
    simp only [Mesh.h]; rw [htn1, htn]
  have hhn1 : m.h (n + 1) = φ ((((n + 1 : ℕ) : ℝ) + 1) * τ) - φ (((n + 1 : ℕ) : ℝ) * τ) := by
    simp only [Mesh.h]; rw [hm (n + 1 + 1) (by omega), hm (n + 1) (by omega)]
    congr 2; push_cast; ring
  have hc1 : (((n + 1 : ℕ) : ℝ) + 1) * τ = y := by rw [hydef]; push_cast; ring
  have hc0 : ((n : ℝ) + 1) * τ = (n : ℝ) * τ + τ := by ring
  -- step bounds
  have hlo1 : cl * y ^ (r - 1) * τ ≤ m.h n := by
    rw [hhn]; exact hP.step_lower hτ n (by linarith) hy (by linarith) hτy
  have hlo2 : cl * y ^ (r - 1) * τ ≤ m.h (n + 1) := by
    rw [hhn1]
    exact hP.step_lower hτ (n + 1) (by rw [hc1]; exact hyT) hy (by rw [hc1]; linarith) hτy
  have hup1 : m.h n ≤ C * y ^ (r - 1) * τ := by
    rw [hhn]; exact hP.step_upper hτ n (by linarith) (by linarith)
  have hup2 : m.h (n + 1) ≤ C * y ^ (r - 1) * τ := by
    rw [hhn1]; exact hP.step_upper hτ (n + 1) (by rw [hc1]; exact hyT) (by rw [hc1])
  set ℓ : ℝ := cl * y ^ (r - 1) * τ with hℓ
  have hℓ0 : 0 < ℓ := mul_pos (mul_pos hcl0 (rpow_pos_of_pos hy _)) hτ
  have ha0 : 0 < m.h n := hℓ0.trans_le hlo1
  have hb0 : 0 < m.h (n + 1) := hℓ0.trans_le hlo2
  -- difference of consecutive steps
  have hdiff : |m.h n - m.h (n + 1)| ≤ Cd * τ ^ 2 * y ^ (r - 2) := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · -- `n = 0`: both steps are at most `C y^{r-1} τ` and `y = 2τ`
      have hy2 : y = 2 * τ := by rw [hydef, h0]; simp
      have e : y ^ (r - 1) * τ = τ ^ 2 * y ^ (r - 2) * 2 := by
        rw [show r - 1 = (r - 2) + 1 by ring, rpow_add_one hy.ne', hy2]; ring
      have h1 : |m.h n - m.h (n + 1)| ≤ 2 * (C * y ^ (r - 1) * τ) := by
        rw [abs_le]; constructor <;> linarith
      have h2 : 2 * (C * y ^ (r - 1) * τ) ≤ Cd * τ ^ 2 * y ^ (r - 2) := by
        rw [mul_assoc C, e]
        have : 0 ≤ PhiData.windowUpper r C * 2 ^ |r - 2| * (τ ^ 2 * y ^ (r - 2)) :=
          mul_nonneg (mul_nonneg hP.windowUpper_pos.le (by positivity))
            (mul_nonneg (sq_nonneg _) (rpow_nonneg hy.le _))
        rw [hCd]; nlinarith
      linarith
    · -- `n ≥ 1`: the second difference of `φ`
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
      have hn1τ : τ ≤ (n : ℝ) * τ := by nlinarith
      set z : ℝ := ((n : ℝ) + 1) * τ with hz
      have hzeq : z = (n : ℝ) * τ + τ := by rw [hz]; ring
      have hz0 : 0 < z := by linarith
      have hzT : z + τ ≤ T := by linarith
      have key := abs_second_diff_le_of_deriv2 (g := φ) (g' := φ₁) (g'' := φ₂) (a := z) (h := τ)
        (B := PhiData.windowUpper r C * z ^ (r - 2)) hτ
        (hP.cont.mono (Icc_subset_Icc (by linarith) hzT))
        (fun w hw => hP.deriv₀ w ⟨by linarith [hw.1], by linarith [hw.2]⟩)
        (fun w hw => hP.deriv₁ w ⟨by linarith [hw.1], by linarith [hw.2]⟩)
        (fun w hw => hP.phi₂_window hz0 (by linarith [hw.1]) (by linarith [hw.2])
          (by linarith [hw.2]))
      have e : m.h n - m.h (n + 1) = -(φ (z + τ) - 2 * φ z + φ (z - τ)) := by
        rw [hhn, hhn1]; push_cast
        rw [show ((n : ℝ) + 1 + 1) * τ = z + τ by rw [hz]; ring,
          show ((n : ℝ) + 1) * τ = z by rw [hz], show (n : ℝ) * τ = z - τ by rw [hz]; ring]
        ring
      rw [e, abs_neg]
      refine key.trans ?_
      have hzy : z ^ (r - 2) ≤ 2 ^ |r - 2| * y ^ (r - 2) :=
        rpow_le_two_rpow_abs_mul_of_half_le hy (by linarith) (by linarith) _
      have h4 : 0 ≤ 4 * C * τ ^ 2 * y ^ (r - 2) :=
        mul_nonneg (mul_nonneg (by linarith [hP.C_pos]) (sq_nonneg _)) (rpow_nonneg hy.le _)
      calc PhiData.windowUpper r C * z ^ (r - 2) * τ ^ 2
          ≤ PhiData.windowUpper r C * (2 ^ |r - 2| * y ^ (r - 2)) * τ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzy hP.windowUpper_pos.le)
              (sq_nonneg _)
        _ ≤ Cd * τ ^ 2 * y ^ (r - 2) := by rw [hCd]; nlinarith
  -- bounds on `U`
  have hD : ‖U (n + 2) - (2 : ℝ) • U (n + 1) + U n‖ ≤ τ ^ 2 * B * y ^ (r * α - 2) :=
    hD2U n (by omega)
  have hδ : ‖U (n + 1) - U n‖ ≤ τ * Fc * (a₁ * y ^ (r * α - 1)) := by
    refine (hδU n (by omega)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hτ.le hFc)
    exact rpow_le_two_rpow_abs_mul_of_half_le hy (by linarith) (by linarith) _
  -- the second divided difference
  have hexpr : m.secondDiff U (n + 1) = (2 / (m.h n + m.h (n + 1))) •
      ((m.h (n + 1))⁻¹ • (U (n + 2) - (2 : ℝ) • U (n + 1) + U n) +
        ((m.h (n + 1))⁻¹ - (m.h n)⁻¹) • (U (n + 1) - U n)) := by
    simp only [Mesh.secondDiff, Mesh.slope, Nat.add_sub_cancel]
    congr 1
    module
  have hinv : |(m.h (n + 1))⁻¹ - (m.h n)⁻¹| = |m.h n - m.h (n + 1)| / (m.h n * m.h (n + 1)) := by
    rw [inv_sub_inv hb0.ne' ha0.ne', abs_div, abs_of_pos (mul_pos hb0 ha0), mul_comm]
  have hf1 : 2 / (m.h n + m.h (n + 1)) ≤ ℓ⁻¹ := by
    rw [div_le_iff₀ (by linarith), ← div_eq_inv_mul, le_div_iff₀ hℓ0]; linarith
  have hf2 : (m.h (n + 1))⁻¹ ≤ ℓ⁻¹ := inv_anti₀ hℓ0 hlo2
  have hf3 : |(m.h (n + 1))⁻¹ - (m.h n)⁻¹| ≤ Cd * τ ^ 2 * y ^ (r - 2) / ℓ ^ 2 := by
    rw [hinv]
    apply div_le_div₀ (by positivity) hdiff (by positivity)
    rw [sq]; exact mul_le_mul hlo1 hlo2 hℓ0.le ha0.le
  have hsd : ‖m.secondDiff U (n + 1)‖ ≤ ℓ⁻¹ * (ℓ⁻¹ * (τ ^ 2 * B * y ^ (r * α - 2)) +
      Cd * τ ^ 2 * y ^ (r - 2) / ℓ ^ 2 * (τ * Fc * (a₁ * y ^ (r * α - 1)))) := by
    rw [hexpr, norm_smul, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul hf1 _ (norm_nonneg _) (inv_nonneg.mpr hℓ0.le)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb0.le)]
      exact mul_le_mul hf2 hD (norm_nonneg _) (inv_nonneg.mpr hℓ0.le)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hf3 hδ (norm_nonneg _) (by positivity)
  -- the weight `t_{n+2}^{2-α}`
  have ht2 : m.t (n + 1 + 1) ^ (2 - α) ≤ C ^ (2 - α) * y ^ (r * (2 - α)) := by
    have hle : m.t (n + 1 + 1) ≤ C * y ^ r := by
      rw [show n + 1 + 1 = n + 2 by ring, htn2]
      have := hP.upper_pow (y := ((n : ℝ) + 1 + 1) * τ) (by positivity)
        (by rw [show ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 by ring]; exact hyT)
      rw [show ((n : ℝ) + 1 + 1) * τ = y by rw [hydef]; ring] at this ⊢
      exact this
    have h0 : 0 ≤ m.t (n + 1 + 1) := m.t_nonneg (by omega)
    calc m.t (n + 1 + 1) ^ (2 - α) ≤ (C * y ^ r) ^ (2 - α) :=
          rpow_le_rpow h0 hle (by linarith)
      _ = C ^ (2 - α) * y ^ (r * (2 - α)) := by
          rw [mul_rpow hP.C_pos.le (rpow_nonneg hy.le _), ← rpow_mul hy.le]
  -- exponent bookkeeping
  set w : ℝ := y ^ (r - 1) with hw
  have hw0 : 0 < w := rpow_pos_of_pos hy _
  have e1 : y ^ (r * (2 - α)) * y ^ (r * α - 2) = w ^ 2 := by
    rw [hw, ← rpow_natCast, ← rpow_mul hy.le, ← rpow_add hy]; congr 1; push_cast; ring
  have e2 : y ^ (r * (2 - α)) * (y ^ (r - 2) * y ^ (r * α - 1)) = w ^ 3 := by
    rw [hw, ← rpow_natCast, ← rpow_mul hy.le, ← rpow_add hy, ← rpow_add hy]; congr 1
    push_cast; ring
  have hCα : 0 ≤ C ^ (2 - α) := rpow_nonneg hP.C_pos.le _
  have hY : 0 ≤ y ^ (r * (2 - α)) := rpow_nonneg hy.le _
  calc m.t (n + 1 + 1) ^ (2 - α) * ‖m.secondDiff U (n + 1)‖
      ≤ (C ^ (2 - α) * y ^ (r * (2 - α))) * (ℓ⁻¹ * (ℓ⁻¹ * (τ ^ 2 * B * y ^ (r * α - 2)) +
        Cd * τ ^ 2 * y ^ (r - 2) / ℓ ^ 2 * (τ * Fc * (a₁ * y ^ (r * α - 1))))) :=
        mul_le_mul ht2 hsd (norm_nonneg _) (mul_nonneg hCα hY)
    _ = C ^ (2 - α) * (τ ^ 2 * B * (y ^ (r * (2 - α)) * y ^ (r * α - 2)) / ℓ ^ 2 +
        Cd * Fc * a₁ * τ ^ 3 * (y ^ (r * (2 - α)) * (y ^ (r - 2) * y ^ (r * α - 1))) /
          ℓ ^ 3) := by
        field_simp
    _ = C ^ (2 - α) * (B / cl ^ 2 + Cd * Fc * a₁ / cl ^ 3) := by
        rw [e1, e2, hℓ]
        field_simp

/-! ### The AB1 values on the meshes `t_j = φ(jT/N)` -/

lemma ab1Seq_eq_u0_add_sum (t : ℕ → ℝ) (f : E → ℝ → E) (u0 : E) (n : ℕ) :
    ab1Seq α t f u0 n =
      u0 + ∑ i ∈ Finset.range n, ab1Weight α t n i • f (ab1Seq α t f u0 i) (t i) := by
  cases n with
  | zero => simp [ab1Seq]
  | succ k => rw [ab1Seq_succ]; rfl

namespace PhiData

variable {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}

/-- `x^{r-1} ≤ T^{r - rα} x^{rα-1}` on `(0, T]`. -/
lemma rpow_r_sub_one_le (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα1 : α < 1) {x : ℝ} (hx : 0 < x)
    (hxT : x ≤ T) : x ^ (r - 1) ≤ T ^ (r - r * α) * x ^ (r * α - 1) := by
  have hr := hP.r_ge
  have e : x ^ (r - 1) = x ^ (r - r * α) * x ^ (r * α - 1) := by
    rw [← rpow_add hx]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow hx.le hxT (by nlinarith))
    (rpow_nonneg hx.le _)

/-- `x^{r-2} ≤ T^{r - rα} x^{rα-2}` on `(0, T]`. -/
lemma rpow_r_sub_two_le (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα1 : α < 1) {x : ℝ} (hx : 0 < x)
    (hxT : x ≤ T) : x ^ (r - 2) ≤ T ^ (r - r * α) * x ^ (r * α - 2) := by
  have hr := hP.r_ge
  have e : x ^ (r - 2) = x ^ (r - r * α) * x ^ (r * α - 2) := by
    rw [← rpow_add hx]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow hx.le hxT (by nlinarith))
    (rpow_nonneg hx.le _)

/-- The steps of the mesh `t_j = φ(jτ)`: `t_{j+1} - t_j ≤ C x_{j+1}^{r-1} τ`. -/
lemma mesh_step_le (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (m : Mesh T)
    (hm : ∀ j ≤ m.N, m.t j = φ (j * (T / m.N))) {j : ℕ} (hj : j + 1 ≤ m.N) :
    m.h j ≤ C * (((j : ℝ) + 1) * (T / m.N)) ^ (r - 1) * (T / m.N) := by
  have hNpos : 0 < m.N := by omega
  have hτ : 0 < T / m.N := div_pos hP.T_pos (Nat.cast_pos.mpr hNpos)
  have hNτ : (m.N : ℝ) * (T / m.N) = T := by field_simp
  have hj' : (j : ℝ) + 1 ≤ m.N := by exact_mod_cast hj
  have hxT : ((j : ℝ) + 1) * (T / m.N) ≤ T :=
    (mul_le_mul_of_nonneg_right hj' hτ.le).trans_eq hNτ
  have h := (hP.sub_bounds (a := (j : ℝ) * (T / m.N)) (b := ((j : ℝ) + 1) * (T / m.N))
    (by positivity) (by nlinarith) hxT).2
  simp only [Mesh.h]
  rw [hm (j + 1) hj, hm j (by omega)]
  push_cast
  rw [show ((j : ℝ) + 1) * (T / m.N) - (j : ℝ) * (T / m.N) = T / m.N by ring] at h
  exact h

/-- The first differences of `U` from the weighted slope bound of Theorem 6.5:
`‖U_{j+1} - U_j‖ ≤ τ F x_{j+1}^{rα-1}` with `F = C max(C_V, 0) (c/2^r)^{α-1}`. -/
lemma mesh_first_diff (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα1 : α < 1) {CV : ℝ}
    (m : Mesh T) (U : ℕ → E) (hm : ∀ j ≤ m.N, m.t j = φ (j * (T / m.N)))
    (hCV : SlopeBound α m U CV) {j : ℕ} (hj : j + 1 ≤ m.N) :
    ‖U (j + 1) - U j‖ ≤ (T / m.N) * (C * max CV 0 * (c / 2 ^ r) ^ (α - 1)) *
      (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1) := by
  have hNpos : 0 < m.N := by omega
  set τ : ℝ := T / m.N with hτdef
  have hτ : 0 < τ := div_pos hP.T_pos (Nat.cast_pos.mpr hNpos)
  have hNτ : (m.N : ℝ) * τ = T := by rw [hτdef]; field_simp
  have hj' : (j : ℝ) + 1 ≤ m.N := by exact_mod_cast hj
  set x : ℝ := ((j : ℝ) + 1) * τ with hxdef
  have hx : 0 < x := by positivity
  have hxT : x ≤ T := (mul_le_mul_of_nonneg_right hj' hτ.le).trans_eq hNτ
  have hh0 : 0 < m.h j := m.h_pos (by omega)
  have hhle : m.h j ≤ C * x ^ (r - 1) * τ := hP.mesh_step_le m hm hj
  have ht1 : m.t (j + 1) = φ x := by rw [hm (j + 1) hj]; push_cast; rfl
  have htlow : c / 2 ^ r * x ^ r ≤ m.t (j + 1) := by rw [ht1]; exact hP.lower_pow hx.le hxT
  have hcr : 0 < c / 2 ^ r := div_pos hP.c_pos (by positivity)
  have htpos : 0 < m.t (j + 1) := lt_of_lt_of_le (mul_pos hcr (rpow_pos_of_pos hx _)) htlow
  have hslope : ‖m.slope U j‖ ≤ max CV 0 * m.t (j + 1) ^ (α - 1) := by
    have h := hCV j (by omega)
    have e : ‖m.slope U j‖ = m.t (j + 1) ^ (α - 1) * (m.t (j + 1) ^ (1 - α) * ‖m.slope U j‖) := by
      rw [← mul_assoc, ← rpow_add htpos, show α - 1 + (1 - α) = (0 : ℝ) by ring, rpow_zero,
        one_mul]
    rw [e, mul_comm (max CV 0)]
    exact mul_le_mul_of_nonneg_left (h.trans (le_max_left _ _)) (rpow_nonneg htpos.le _)
  have htα : m.t (j + 1) ^ (α - 1) ≤ (c / 2 ^ r) ^ (α - 1) * x ^ (r * (α - 1)) := by
    calc m.t (j + 1) ^ (α - 1) ≤ (c / 2 ^ r * x ^ r) ^ (α - 1) :=
          rpow_le_rpow_of_nonpos (mul_pos hcr (rpow_pos_of_pos hx _)) htlow (by linarith)
      _ = (c / 2 ^ r) ^ (α - 1) * x ^ (r * (α - 1)) := by
          rw [mul_rpow hcr.le (rpow_nonneg hx.le _), ← rpow_mul hx.le]
  have hU : U (j + 1) - U j = m.h j • m.slope U j := by
    simp only [Mesh.slope, smul_smul, mul_inv_cancel₀ hh0.ne', one_smul]
  have ex : x ^ (r - 1) * x ^ (r * (α - 1)) = x ^ (r * α - 1) := by
    rw [← rpow_add hx]; ring_nf
  rw [hU, norm_smul, Real.norm_of_nonneg hh0.le]
  calc m.h j * ‖m.slope U j‖ ≤ (C * x ^ (r - 1) * τ) *
        (max CV 0 * ((c / 2 ^ r) ^ (α - 1) * x ^ (r * (α - 1)))) := by
        apply mul_le_mul hhle (hslope.trans (mul_le_mul_of_nonneg_left htα (le_max_right _ _)))
          (norm_nonneg _)
        exact mul_nonneg (mul_nonneg hP.C_pos.le (rpow_nonneg hx.le _)) hτ.le
    _ = τ * (C * max CV 0 * (c / 2 ^ r) ^ (α - 1)) * (x ^ (r - 1) * x ^ (r * (α - 1))) := by
        ring
    _ = _ := by rw [ex]

/-- Second differences of the nodes: `|t_{j+2} - 2t_{j+1} + t_j| ≤ τ² C₁ x_{j+1}^{r-2}` for
`j ≥ 1`. -/
lemma mesh_node_second_diff (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (m : Mesh T)
    (hm : ∀ j ≤ m.N, m.t j = φ (j * (T / m.N))) {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 2 ≤ m.N) :
    |m.t (j + 2) - 2 * m.t (j + 1) + m.t j| ≤
      (T / m.N) ^ 2 * windowUpper r C * (((j : ℝ) + 1) * (T / m.N)) ^ (r - 2) := by
  have hNpos : 0 < m.N := by omega
  set τ : ℝ := T / m.N with hτdef
  have hτ : 0 < τ := div_pos hP.T_pos (Nat.cast_pos.mpr hNpos)
  have hNτ : (m.N : ℝ) * τ = T := by rw [hτdef]; field_simp
  have hj' : (j : ℝ) + 2 ≤ m.N := by exact_mod_cast hj
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  set z : ℝ := ((j : ℝ) + 1) * τ with hz
  have hjτ : τ ≤ (j : ℝ) * τ := by nlinarith
  have hzeq : z = (j : ℝ) * τ + τ := by rw [hz]; ring
  have hz0 : 0 < z := by linarith
  have hzT : z + τ ≤ T := by
    have := (mul_le_mul_of_nonneg_right hj' hτ.le).trans_eq hNτ
    linarith
  have key := abs_second_diff_le_of_deriv2 (g := φ) (g' := φ₁) (g'' := φ₂) (a := z) (h := τ)
    (B := windowUpper r C * z ^ (r - 2)) hτ (hP.cont.mono (Icc_subset_Icc (by linarith) hzT))
    (fun w hw => hP.deriv₀ w ⟨by linarith [hw.1], by linarith [hw.2]⟩)
    (fun w hw => hP.deriv₁ w ⟨by linarith [hw.1], by linarith [hw.2]⟩)
    (fun w hw => hP.phi₂_window hz0 (by linarith [hw.1]) (by linarith [hw.2])
      (by linarith [hw.2]))
  have e : m.t (j + 2) - 2 * m.t (j + 1) + m.t j = φ (z + τ) - 2 * φ z + φ (z - τ) := by
    rw [hm (j + 2) hj, hm (j + 1) (by omega), hm j (by omega)]
    push_cast
    rw [show ((j : ℝ) + 2) * τ = z + τ by rw [hz]; ring, show (j : ℝ) * τ = z - τ by
      rw [hz]; ring]
  rw [e]
  calc _ ≤ windowUpper r C * z ^ (r - 2) * τ ^ 2 := key
    _ = _ := by ring

end PhiData

/-- Per-mesh hypotheses of the uniform second-difference bound, for the AB1 values on a mesh
`t_j = φ(jT/N)` with values in `Q`. -/
lemma mesh_forcing_bounds {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}
    (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα0 : 0 < α) (hα1 : α < 1)
    {f : E → ℝ → E} {Q : Set E} {L Fc : ℝ} (hL : 0 ≤ L) (hFc : 0 ≤ Fc)
    (hfL : ∀ v ∈ Q, ∀ s ∈ Icc 0 T, ∀ v' ∈ Q, ∀ s' ∈ Icc 0 T,
      ‖f v' s' - f v s‖ ≤ L * (‖v' - v‖ + |s' - s|))
    (hf2 : ∀ v₀ ∈ Q, ∀ s₀ ∈ Icc 0 T, ∀ v₁ ∈ Q, ∀ s₁ ∈ Icc 0 T, ∀ v₂ ∈ Q, ∀ s₂ ∈ Icc 0 T,
      ‖f v₂ s₂ - (2 : ℝ) • f v₁ s₁ + f v₀ s₀‖ ≤
        L * (‖v₂ - (2 : ℝ) • v₁ + v₀‖ + |s₂ - 2 * s₁ + s₀|) +
        L * ((‖v₂ - v₁‖ + |s₂ - s₁|) ^ 2 + (‖v₀ - v₁‖ + |s₀ - s₁|) ^ 2))
    (m : Mesh T) (U : ℕ → E) (hm : ∀ j ≤ m.N, m.t j = φ (j * (T / m.N)))
    (hUQ : ∀ n ≤ m.N, U n ∈ Q)
    (hδU : ∀ j, j + 1 ≤ m.N → ‖U (j + 1) - U j‖ ≤
      (T / m.N) * Fc * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1)) :
    (∀ j, j + 1 ≤ m.N → ‖f (U (j + 1)) (m.t (j + 1)) - f (U j) (m.t j)‖ ≤
      (T / m.N) * (L * (Fc + C * T ^ (r - r * α))) *
        (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1)) ∧
    (∀ j, 1 ≤ j → j + 2 ≤ m.N →
      ‖f (U (j + 2)) (m.t (j + 2)) - (2 : ℝ) • f (U (j + 1)) (m.t (j + 1)) + f (U j) (m.t j)‖ ≤
        L * ‖U (j + 2) - (2 : ℝ) • U (j + 1) + U j‖ +
        (T / m.N) ^ 2 * (L * PhiData.windowUpper r C * T ^ (r - r * α) +
          L * (Fc + C * T ^ (r - r * α)) ^ 2 * ((2 ^ |r * α - 1|) ^ 2 + 1) * T ^ (r * α)) *
          (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 2)) := by
  have hT := hP.T_pos
  have hr := hP.r_ge
  set P₀ : ℝ := Fc + C * T ^ (r - r * α) with hP₀
  have hP₀0 : 0 ≤ P₀ := add_nonneg hFc (mul_nonneg hP.C_pos.le (rpow_nonneg hT.le _))
  have htmem : ∀ j ≤ m.N, m.t j ∈ Icc 0 T := fun j hj => ⟨m.t_nonneg hj, m.t_le_T hj⟩
  -- the steps plus the first differences of `U`, at the scale `x_{j+1}`
  have hstep : ∀ j, j + 1 ≤ m.N →
      ‖U (j + 1) - U j‖ + |m.t (j + 1) - m.t j| ≤
        (T / m.N) * P₀ * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1) := by
    intro j hj
    have hNpos : 0 < m.N := by omega
    have hτ : 0 < T / m.N := div_pos hT (Nat.cast_pos.mpr hNpos)
    have hNτ : (m.N : ℝ) * (T / m.N) = T := by field_simp
    have hj' : (j : ℝ) + 1 ≤ m.N := by exact_mod_cast hj
    have hx : 0 < ((j : ℝ) + 1) * (T / m.N) := by positivity
    have hxT : ((j : ℝ) + 1) * (T / m.N) ≤ T :=
      (mul_le_mul_of_nonneg_right hj' hτ.le).trans_eq hNτ
    have hh := hP.mesh_step_le m hm hj
    have hh0 : 0 ≤ m.t (j + 1) - m.t j := (m.h_pos (by omega)).le
    have h1 := hP.rpow_r_sub_one_le hα1 hx hxT
    have hδ := hδU j hj
    rw [abs_of_nonneg hh0]
    have hh' : m.t (j + 1) - m.t j ≤ (T / m.N) * (C * T ^ (r - r * α)) *
        (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1) := by
      calc m.t (j + 1) - m.t j = m.h j := rfl
        _ ≤ C * (((j : ℝ) + 1) * (T / m.N)) ^ (r - 1) * (T / m.N) := hh
        _ ≤ C * (T ^ (r - r * α) * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1)) * (T / m.N) := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hP.C_pos.le) hτ.le
        _ = _ := by ring
    calc _ ≤ (T / m.N) * Fc * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1) +
          (T / m.N) * (C * T ^ (r - r * α)) * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1) :=
          add_le_add hδ hh'
      _ = _ := by rw [hP₀]; ring
  refine ⟨fun j hj => ?_, fun j hj1 hj => ?_⟩
  · have h := hfL (U j) (hUQ j (by omega)) (m.t j) (htmem j (by omega)) (U (j + 1))
      (hUQ (j + 1) hj) (m.t (j + 1)) (htmem (j + 1) hj)
    refine h.trans ?_
    calc L * (‖U (j + 1) - U j‖ + |m.t (j + 1) - m.t j|)
        ≤ L * ((T / m.N) * P₀ * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1)) :=
          mul_le_mul_of_nonneg_left (hstep j hj) hL
      _ = _ := by rw [hP₀]; ring
  · have hNpos : 0 < m.N := by omega
    set τ : ℝ := T / m.N with hτdef
    have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hNpos)
    have hNτ : (m.N : ℝ) * τ = T := by rw [hτdef]; field_simp
    have hj' : (j : ℝ) + 2 ≤ m.N := by exact_mod_cast hj
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    set x : ℝ := ((j : ℝ) + 1) * τ with hxdef
    have hx : 0 < x := by positivity
    have hxT : x ≤ T :=
      (mul_le_mul_of_nonneg_right (by linarith : (j : ℝ) + 1 ≤ m.N) hτ.le).trans_eq hNτ
    have hf := hf2 (U j) (hUQ j (by omega)) (m.t j) (htmem j (by omega)) (U (j + 1))
      (hUQ (j + 1) (by omega)) (m.t (j + 1)) (htmem (j + 1) (by omega)) (U (j + 2))
      (hUQ (j + 2) hj) (m.t (j + 2)) (htmem (j + 2) hj)
    -- the three remainder terms
    have hnode := hP.mesh_node_second_diff m hm hj1 hj
    have hnode' : |m.t (j + 2) - 2 * m.t (j + 1) + m.t j| ≤
        τ ^ 2 * (PhiData.windowUpper r C * T ^ (r - r * α)) * x ^ (r * α - 2) := by
      refine hnode.trans ?_
      have := hP.rpow_r_sub_two_le hα1 hx hxT
      calc τ ^ 2 * PhiData.windowUpper r C * x ^ (r - 2) ≤
            τ ^ 2 * PhiData.windowUpper r C * (T ^ (r - r * α) * x ^ (r * α - 2)) :=
            mul_le_mul_of_nonneg_left this (mul_nonneg (sq_nonneg _) hP.windowUpper_pos.le)
        _ = _ := by ring
    have hs1 := hstep (j + 1) hj
    have hs0 := hstep j (by omega)
    have hy1 : (((j + 1 : ℕ) : ℝ) + 1) * τ ≤ 2 * x ∧ x / 2 ≤ (((j + 1 : ℕ) : ℝ) + 1) * τ := by
      push_cast; constructor <;> nlinarith
    have hw := rpow_le_two_rpow_abs_mul_of_half_le hx hy1.2 hy1.1 (r * α - 1)
    have hxx : (x ^ (r * α - 1)) ^ 2 ≤ T ^ (r * α) * x ^ (r * α - 2) := by
      have e : (x ^ (r * α - 1)) ^ 2 = x ^ (r * α) * x ^ (r * α - 2) := by
        rw [sq, ← rpow_add hx, ← rpow_add hx]; ring_nf
      rw [e]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow hx.le hxT (by nlinarith))
        (rpow_nonneg hx.le _)
    have hq1 : (‖U (j + 2) - U (j + 1)‖ + |m.t (j + 2) - m.t (j + 1)|) ^ 2 ≤
        τ ^ 2 * (P₀ ^ 2 * (2 ^ |r * α - 1|) ^ 2) * (x ^ (r * α - 1)) ^ 2 := by
      have h := hs1.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hτ.le hP₀0))
      calc _ ≤ (τ * P₀ * (2 ^ |r * α - 1| * x ^ (r * α - 1))) ^ 2 :=
            pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (abs_nonneg _)) h 2
        _ = _ := by ring
    have hq0 : (‖U j - U (j + 1)‖ + |m.t j - m.t (j + 1)|) ^ 2 ≤
        τ ^ 2 * P₀ ^ 2 * (x ^ (r * α - 1)) ^ 2 := by
      rw [norm_sub_rev, abs_sub_comm]
      calc _ ≤ (τ * P₀ * x ^ (r * α - 1)) ^ 2 :=
            pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (abs_nonneg _)) hs0 2
        _ = _ := by ring
    have hxa : 0 ≤ x ^ (r * α - 2) := rpow_nonneg hx.le _
    calc _ ≤ L * (‖U (j + 2) - (2 : ℝ) • U (j + 1) + U j‖ +
          |m.t (j + 2) - 2 * m.t (j + 1) + m.t j|) +
          L * ((‖U (j + 2) - U (j + 1)‖ + |m.t (j + 2) - m.t (j + 1)|) ^ 2 +
          (‖U j - U (j + 1)‖ + |m.t j - m.t (j + 1)|) ^ 2) := hf
      _ ≤ L * (‖U (j + 2) - (2 : ℝ) • U (j + 1) + U j‖ +
          τ ^ 2 * (PhiData.windowUpper r C * T ^ (r - r * α)) * x ^ (r * α - 2)) +
          L * (τ ^ 2 * (P₀ ^ 2 * (2 ^ |r * α - 1|) ^ 2) * (T ^ (r * α) * x ^ (r * α - 2)) +
          τ ^ 2 * P₀ ^ 2 * (T ^ (r * α) * x ^ (r * α - 2))) := by
          apply add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hnode') hL)
          apply mul_le_mul_of_nonneg_left _ hL
          apply add_le_add
          · exact hq1.trans (mul_le_mul_of_nonneg_left hxx (mul_nonneg (sq_nonneg _)
              (mul_nonneg (sq_nonneg _) (sq_nonneg _))))
          · exact hq0.trans (mul_le_mul_of_nonneg_left hxx (mul_nonneg (sq_nonneg _)
              (sq_nonneg _)))
      _ = _ := by rw [hP₀]; ring

namespace PhiData

variable {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}

/-- On the meshes `t_j = φ(jT/N)`, adjacent steps satisfy `h_i ≤ max(1, C/c) h_{i+1}`, the
step condition of Theorem 6.5. -/
lemma mesh_step_ratio (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (m : Mesh T)
    (hm : ∀ j ≤ m.N, m.t j = φ (j * (T / m.N))) {i : ℕ} (hi : i + 1 < m.N) :
    m.h i ≤ max 1 (C / c) * m.h (i + 1) := by
  have hNpos : 0 < m.N := by omega
  set τ : ℝ := T / m.N with hτdef
  have hτ : 0 < τ := div_pos hP.T_pos (Nat.cast_pos.mpr hNpos)
  have hNτ : (m.N : ℝ) * τ = T := by rw [hτdef]; field_simp
  have hi' : (i : ℝ) + 2 ≤ m.N := by exact_mod_cast hi
  set x : ℝ := ((i : ℝ) + 1) * τ with hxdef
  have hx : 0 < x := by positivity
  have hx2T : x + τ ≤ T := by
    have := (mul_le_mul_of_nonneg_right hi' hτ.le).trans_eq hNτ
    rw [hxdef]; linarith
  have h1 : m.h i ≤ C * x ^ (r - 1) * τ := hP.mesh_step_le m hm (by omega)
  have h2 : c * x ^ (r - 1) * τ ≤ m.h (i + 1) := by
    have h := (hP.sub_bounds (a := x) (b := x + τ) hx.le (by linarith) hx2T).1
    rw [show x + τ - x = τ by ring] at h
    simp only [Mesh.h]
    rw [hm (i + 1 + 1) (by omega), hm (i + 1) (by omega)]
    push_cast
    rw [show ((i : ℝ) + 1 + 1) * τ = x + τ by rw [hxdef]; ring]
    exact h
  have hc := hP.c_pos
  have hb0 : 0 < m.h (i + 1) := m.h_pos (by omega)
  calc m.h i ≤ C * x ^ (r - 1) * τ := h1
    _ = C / c * (c * x ^ (r - 1) * τ) := by field_simp
    _ ≤ C / c * m.h (i + 1) := mul_le_mul_of_nonneg_left h2 (div_nonneg hP.C_pos.le hc.le)
    _ ≤ max 1 (C / c) * m.h (i + 1) := mul_le_mul_of_nonneg_right (le_max_right _ _) hb0.le

end PhiData

/-! ### Statements of the derivative theorems -/

variable [FiniteDimensional ℝ E]

/-! ### Regularity of the solution and nodal convergence -/

omit [FiniteDimensional ℝ E] in
/-- Consequences of (Sol_1) under (Reg): `u` is differentiable on `(0, T)`, `u'` is
uniformly continuous on `(δ, T)` for each `δ > 0`, `‖u'(s)‖ ≤ C_u s^{α-1}`, and the forcing
`g(t) = f(u(t), t)` is differentiable on `(0, T)` with `‖g'(s)‖ ≤ C_g s^{α-1}`. -/
lemma solution_deriv_facts (hα1 : α < 1) (hT : 0 < T) {f : E → ℝ → E}
    {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q) (hreg : RegHyp f Q T)
    (hsol : SolutionRegularity 1 α T u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) :
    (∀ s ∈ Ioo 0 T, DifferentiableAt ℝ u s) ∧
    (∀ δ > 0, UniformContinuousOn (deriv u) (Ioo δ T)) ∧
    ∃ Cu Cg : ℝ, 0 ≤ Cu ∧ 0 ≤ Cg ∧ (∀ s ∈ Ioo 0 T, ‖deriv u s‖ ≤ Cu * s ^ (α - 1)) ∧
      ∀ s ∈ Ioo 0 T, HasDerivAt (fun r => f (u r) r) (deriv (fun r => f (u r) r) s) s ∧
        ‖deriv (fun r => f (u r) r) s‖ ≤ Cg * s ^ (α - 1) := by
  obtain ⟨hcd, C, hC⟩ := hsol
  have hnhds : ∀ s ∈ Ioo 0 T, Ioc 0 T ∈ 𝓝 s := fun s hs =>
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Ioc_self
  have hdiff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ u s := fun s hs =>
    ((hcd.differentiableOn (by norm_num)) s (Ioo_subset_Ioc_self hs)).differentiableAt (hnhds s hs)
  have hderiv_eq : ∀ s ∈ Ioo 0 T, deriv u s = derivWithin u (Ioc 0 T) s := fun s hs =>
    (derivWithin_of_mem_nhds (hnhds s hs)).symm
  have hcont : ContinuousOn (derivWithin u (Ioc 0 T)) (Ioc 0 T) :=
    hcd.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 T) le_rfl
  refine ⟨hdiff, ?_, ?_⟩
  · intro δ hδ
    rcases le_or_gt T δ with hTδ | hδT
    · rw [Ioo_eq_empty (by linarith), Metric.uniformContinuousOn_iff]
      exact fun ε _ => ⟨1, one_pos, fun x hx => absurd hx (Set.notMem_empty x)⟩
    · have huc : UniformContinuousOn (derivWithin u (Ioc 0 T)) (Icc δ T) :=
        isCompact_Icc.uniformContinuousOn_of_continuous
          (hcont.mono (Icc_subset_Ioc hδ le_rfl))
      have huc' := huc.mono Ioo_subset_Icc_self
      rw [Metric.uniformContinuousOn_iff] at huc' ⊢
      intro ε hε
      obtain ⟨r, hr, h⟩ := huc' ε hε
      refine ⟨r, hr, fun x hx y hy hxy => ?_⟩
      rw [hderiv_eq x ⟨hδ.trans hx.1, hx.2⟩, hderiv_eq y ⟨hδ.trans hy.1, hy.2⟩]
      exact h x hx y hy hxy
  · obtain ⟨L, hL, hD1, -, -⟩ := regHyp_bounds hQ hreg
    have hub : ∀ s ∈ Ioo 0 T, ‖deriv u s‖ ≤ max C 0 * s ^ (α - 1) := by
      intro s hs
      have h := hC 1 le_rfl le_rfl s (Ioo_subset_Ioc_self hs)
      rw [iteratedDerivWithin_one, ← hderiv_eq s hs, Nat.cast_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hs.1.le _))
    refine ⟨max C 0, L * (max C 0 + T ^ (1 - α)), le_max_right _ _, by positivity, hub, ?_⟩
    intro s hs
    have hsQ : (u s, s) ∈ Q ×ˢ Icc 0 T := ⟨huQ s (Ioo_subset_Icc_self hs), Ioo_subset_Icc_self hs⟩
    obtain ⟨hdf, hfL⟩ := hD1 _ hsQ
    obtain ⟨hg, hgb⟩ := hasDerivAt_forcing hdf hfL (hdiff s hs)
    refine ⟨hg.differentiableAt.hasDerivAt, ?_⟩
    rw [hg.deriv]
    have hs0 := hs.1
    have hone : s ^ (1 - α) * s ^ (α - 1) = 1 := by
      rw [← rpow_add hs0, show 1 - α + (α - 1) = (0 : ℝ) by ring, rpow_zero]
    have h1 : (1 : ℝ) ≤ T ^ (1 - α) * s ^ (α - 1) := by
      calc (1 : ℝ) = s ^ (1 - α) * s ^ (α - 1) := hone.symm
        _ ≤ T ^ (1 - α) * s ^ (α - 1) :=
            mul_le_mul_of_nonneg_right (rpow_le_rpow hs0.le hs.2.le (by linarith))
              (rpow_nonneg hs0.le _)
    calc ‖fderiv ℝ (Function.uncurry f) (u s, s) (deriv u s, 1)‖ ≤ L * (‖deriv u s‖ + 1) := hgb
      _ ≤ L * (max C 0 * s ^ (α - 1) + T ^ (1 - α) * s ^ (α - 1)) := by
          gcongr
          exact hub s hs
      _ = L * (max C 0 + T ^ (1 - α)) * s ^ (α - 1) := by ring

/-- Uniform convergence of the AB1 nodal values on the uniform meshes, from
`ab1_error_holder`: the Hölder bound for `g` follows from `‖g'(s)‖ ≤ C_g s^{α-1}`. The forcing
is first extended constantly in time outside `[0, T]`, which changes neither the scheme nor
the Volterra equation. -/
lemma uniform_ab1_nodal_convergence (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) {f : E → ℝ → E}
    {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q) (hreg : RegHyp f Q T)
    (hu : IsVolterraSolution α T f u0 u) (hsol : SolutionRegularity 1 α T u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q)
    (hUQ : ∀ N (hN : 0 < N), ∀ n ≤ N, ab1Seq α (uniformMesh hT N hN).t f u0 n ∈ Q) :
    ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ n ≤ (uniformMesh hT (ℓ + 2) (by omega)).N,
      ‖ab1Seq α (uniformMesh hT (ℓ + 2) (by omega)).t f u0 n -
        u ((uniformMesh hT (ℓ + 2) (by omega)).t n)‖ ≤ η := by
  obtain ⟨-, -, Cu, Cg, -, hCg0, -, hg⟩ := solution_deriv_facts hα1 hT hQ hreg hsol huQ
  obtain ⟨L, hL, -, hlip, -⟩ := regHyp_bounds hQ hreg
  -- The Hölder bound for `g`.
  have hhol : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, r ≤ s →
      ‖f (u s) s - f (u r) r‖ ≤ Cg / α * (s - r) ^ α := by
    have h := holder_of_weighted_derivative (g := fun r => f (u r) r)
      (g' := deriv (fun r => f (u r) r)) (H := 0) (a := 0) (b := T) (Eh := Cg) hα0 hα1.le le_rfl
      hCg0 hu.2.1 (fun x hx => (hg x hx).1) (fun x hx => by
        rw [sub_zero]
        have hx0 := hx.1
        calc x ^ (1 - α) * ‖deriv (fun r => f (u r) r) x‖ ≤ x ^ (1 - α) * (Cg * x ^ (α - 1)) :=
              mul_le_mul_of_nonneg_left (hg x hx).2 (rpow_nonneg hx0.le _)
          _ = Cg * (x ^ (1 - α) * x ^ (α - 1)) := by ring
          _ = Cg := by rw [← rpow_add hx0, show 1 - α + (α - 1) = (0 : ℝ) by ring, rpow_zero,
                mul_one])
    intro s hs r hr hrs
    have h' := h r hr s hs hrs
    simpa using h'
  -- The forcing extended constantly in time outside `[0, T]`.
  set fc : E → ℝ → E := fun x s => f x (max 0 (min s T)) with hfcdef
  have hclamp : ∀ s, max 0 (min s T) ∈ Icc 0 T := fun s =>
    ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hfc : ∀ x, ∀ s ∈ Icc 0 T, fc x s = f x s := by
    intro x s hs
    simp only [hfcdef, min_eq_left hs.2, max_eq_right hs.1]
  have hlipc : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s, ‖fc x s - fc y s‖ ≤ (L + 1) * ‖x - y‖ := by
    intro x hx y hy s
    have h := hlip (y, max 0 (min s T)) ⟨hy, hclamp s⟩ (x, max 0 (min s T)) ⟨hx, hclamp s⟩
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at h
    exact h.trans (by nlinarith [norm_nonneg (x - y)])
  have huc : IsVolterraSolution α T fc u0 u := by
    refine ⟨hu.1, hu.2.1.congr (fun s hs => hfc (u s) s hs), fun t ht => ?_⟩
    rw [hu.2.2 t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only
    rw [hfc _ s ⟨hs.1, hs.2.trans ht.2⟩]
  have hholc : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, r ≤ s →
      ‖fc (u s) s - fc (u r) r‖ ≤ Cg / α * (s - r) ^ α := by
    intro s hs r hr hrs
    rw [hfc _ s hs, hfc _ r hr]
    exact hhol s hs r hr hrs
  intro η hη
  set K := 4 * exp ((4 * (L + 1)) ^ (1 / α) * T) * (kernelInt α T * (Cg / α)) with hK
  have hK0 : 0 ≤ K := by
    have := kernelInt_nonneg hα0 hT.le
    positivity
  have hθ : 0 < (η / (K + 1)) ^ (1 / α) := rpow_pos_of_pos (by positivity) _
  filter_upwards [eventually_div_add_two_le T hθ] with ℓ hℓ
  intro n hn
  set m := uniformMesh hT (ℓ + 2) (by omega) with hmdef
  have hm := uniformMesh_t hT (ℓ + 2) (by omega)
  have hτ : (T / (((ℓ + 2 : ℕ)) : ℝ)) = T / ((ℓ : ℝ) + 2) := by push_cast; ring
  have hab : IsAB1Solution α m fc u0 (ab1Seq α m.t f u0) := by
    refine ⟨by rw [ab1Seq], fun k hk1 hkN => ?_⟩
    rw [(ab1Seq_isAB1Solution α m f u0).2 k hk1 hkN]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hfc _ _ ⟨m.t_nonneg (by omega), m.t_le_T (by omega)⟩]
  have herr := ab1_error_holder hα0 m huc (D := Q) (L := L + 1) (by linarith) hlipc hab
    (hUQ (ℓ + 2) (by omega)) (fun j hj => huQ _ ⟨m.t_nonneg hj, m.t_le_T hj⟩)
    (H := Cg / α) (h := T / ((ℓ : ℝ) + 2)) (by positivity) (by positivity) hholc
    (fun i _ => by rw [Mesh.h_of_uniform m hm, hτ]) n hn
  have hpow : (T / ((ℓ : ℝ) + 2)) ^ α ≤ η / (K + 1) := by
    calc (T / ((ℓ : ℝ) + 2)) ^ α ≤ ((η / (K + 1)) ^ (1 / α)) ^ α :=
          rpow_le_rpow (by positivity) hℓ hα0.le
      _ = η / (K + 1) := by
          rw [← rpow_mul (by positivity), one_div_mul_cancel hα0.ne', rpow_one]
  calc ‖ab1Seq α m.t f u0 n - u (m.t n)‖
      ≤ 4 * exp ((4 * (L + 1)) ^ (1 / α) * T) *
          (kernelInt α T * (Cg / α * (T / ((ℓ : ℝ) + 2)) ^ α)) :=
        herr
    _ = K * (T / ((ℓ : ℝ) + 2)) ^ α := by rw [hK]; ring
    _ ≤ K * (η / (K + 1)) := mul_le_mul_of_nonneg_left hpow hK0
    _ ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-! ### Theorem 6.1 and Corollaries 6.3 and 6.4 -/

set_option linter.unusedVariables false in
/-- **Theorem 6.1** (AB1 on uniform meshes). Assume (Reg) and (Sol_1). On the uniform meshes
with `N ≥ 2` intervals, the AB1 values satisfy, with constants independent of `N`, the
weighted slope bound (6.1) and the weighted second-difference bound (6.2). As `τ = T/N → 0`,
the interpolant derivatives converge in `L^∞(δ, T)` for each `δ > 0`, and with weight
`t^{1-α+ε}` on `(0, T)` for each `ε > 0` (6.3). -/
theorem ab1_uniform_derivatives (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (hsol : SolutionRegularity 1 α T u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q)
    (hUQ : ∀ N (hN : 0 < N), ∀ n ≤ N, ab1Seq α (uniformMesh hT N hN).t f u0 n ∈ Q) :
    (∃ C, ∀ N (hN : 2 ≤ N), SlopeBound α (uniformMesh hT N (by omega))
      (ab1Seq α (uniformMesh hT N (by omega)).t f u0) C) ∧
    (∃ C, ∀ N (hN : 2 ≤ N), SecondDiffBound α (uniformMesh hT N (by omega))
      (ab1Seq α (uniformMesh hT N (by omega)).t f u0) C) ∧
    DerivativeConvergence α (fun ℓ => uniformMesh hT (ℓ + 2) (by omega))
      (fun ℓ => ab1Seq α (uniformMesh hT (ℓ + 2) (by omega)).t f u0) u := by
  obtain ⟨CV, CH, CW, hCV0, -, hb⟩ := uniform_ab1_bounds (u0 := u0) hα0 hα1 hT hQ hreg
  have hbN := fun N (hN : 0 < N) => hb (uniformMesh hT N hN) (T / N)
    (div_pos hT (Nat.cast_pos.mpr hN)) (uniformMesh_t hT N hN) (hUQ N hN)
  -- Steps 1 and 2: the bounds (6.1) and (6.2).
  have hsd : ∀ N (hN : 0 < N), ∀ k, 1 ≤ k → k < N →
      (uniformMesh hT N hN).t (k + 1) ^ (2 - α) *
        ‖(uniformMesh hT N hN).secondDiff (ab1Seq α (uniformMesh hT N hN).t f u0) k‖ ≤ CW := by
    intro N hN k hk1 hkN
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := (hbN N hN).2.2 j hkN
    have hτ : (0 : ℝ) < T / N := div_pos hT (Nat.cast_pos.mpr hN)
    have heq : (uniformMesh hT N hN).secondDiff (ab1Seq α (uniformMesh hT N hN).t f u0) (j + 1) =
        (T / N)⁻¹ • ((uniformMesh hT N hN).slope (ab1Seq α (uniformMesh hT N hN).t f u0) (j + 1) -
          (uniformMesh hT N hN).slope (ab1Seq α (uniformMesh hT N hN).t f u0) j) := by
      simp only [Mesh.secondDiff, Nat.add_sub_cancel,
        Mesh.h_of_uniform _ (uniformMesh_t hT N hN)]
      congr 1
      field_simp
      ring
    rw [heq]
    exact h
  refine ⟨⟨CV, fun N hN => (hbN N (by omega)).1⟩, ⟨CW, fun N hN => hsd N (by omega)⟩, ?_⟩
  -- Steps 3 and 4: convergence away from zero, then with the weight `t^{1-α+ε}`.
  obtain ⟨hdiff, hderiv, Cu, -, hCu0, -, hub, -⟩ := solution_deriv_facts hα1 hT hQ hreg hsol huQ
  refine derivativeConvergence_of_away_from_zero hα1
    (away_from_zero_of_equicontinuous (refining_uniformMesh hT)
      (uniform_ab1_nodal_convergence hα0 hα1 hT hQ hreg hu hsol huQ hUQ) hu.1 hdiff hderiv ?_)
    ⟨CV, Filter.Eventually.of_forall fun ℓ => (hbN (ℓ + 2) (by omega)).1⟩ ⟨Cu, fun s hs => ?_⟩
  · -- Equicontinuity of the slopes away from zero, from the second-difference bound.
    intro δ hδ ε hε
    set K := max CW 0 * δ ^ (α - 2) with hK
    have hK0 : 0 ≤ K := mul_nonneg (le_max_right _ _) (rpow_nonneg hδ.le _)
    refine ⟨ε / (K + 1), by positivity, Filter.Eventually.of_forall fun ℓ => ?_⟩
    intro i hi j hj hδi hδj hij
    have hτ : (0 : ℝ) < T / ((ℓ + 2 : ℕ) : ℝ) := div_pos hT (by positivity)
    have hm := uniformMesh_t hT (ℓ + 2) (by omega)
    have hW := fun k (hk : k + 1 < (uniformMesh hT (ℓ + 2) (by omega)).N) =>
      ((hbN (ℓ + 2) (by omega)).2.2 k hk).trans (le_max_left CW 0)
    have key := fun a b (ha : a < (uniformMesh hT (ℓ + 2) (by omega)).N) (hba : b ≤ a)
      (hb : δ ≤ (uniformMesh hT (ℓ + 2) (by omega)).t b) =>
      uniform_slope_lipschitz hα1 _ hτ hm (V := (uniformMesh hT (ℓ + 2) (by omega)).slope
        (ab1Seq α (uniformMesh hT (ℓ + 2) (by omega)).t f u0)) (CW := max CW 0) hW hδ hba ha hb
    have hfin : K * |(uniformMesh hT (ℓ + 2) (by omega)).t i -
        (uniformMesh hT (ℓ + 2) (by omega)).t j| ≤ ε := by
      calc K * |(uniformMesh hT (ℓ + 2) (by omega)).t i - (uniformMesh hT (ℓ + 2) (by omega)).t j|
          ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hij hK0
        _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
    rcases le_total j i with hji | hij'
    · calc _ ≤ K * ((uniformMesh hT (ℓ + 2) (by omega)).t i -
            (uniformMesh hT (ℓ + 2) (by omega)).t j) := key i j hi hji hδj
        _ ≤ K * |(uniformMesh hT (ℓ + 2) (by omega)).t i -
            (uniformMesh hT (ℓ + 2) (by omega)).t j| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hK0
        _ ≤ ε := hfin
    · rw [norm_sub_rev]
      calc _ ≤ K * ((uniformMesh hT (ℓ + 2) (by omega)).t j -
            (uniformMesh hT (ℓ + 2) (by omega)).t i) := key j i hj hij' hδi
        _ ≤ K * |(uniformMesh hT (ℓ + 2) (by omega)).t i -
            (uniformMesh hT (ℓ + 2) (by omega)).t j| := by
            rw [abs_sub_comm]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) hK0
        _ ≤ ε := hfin
  · -- The weighted bound for `u'`, from (Sol_1).
    have hs0 := hs.1
    calc s ^ (1 - α) * ‖deriv u s‖ ≤ s ^ (1 - α) * (Cu * s ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left (hub s hs) (rpow_nonneg hs0.le _)
      _ = Cu * (s ^ (1 - α) * s ^ (α - 1)) := by ring
      _ = Cu := by
          rw [← rpow_add hs0, show 1 - α + (α - 1) = (0 : ℝ) by ring, rpow_zero, mul_one]

/-- The continuous remainder of Corollary 6.3:
`s^{1-α} ‖K_α(s) f(u₀, 0) - u'(s)‖ ≤ K s^α` on `(0, T)`. It is the limit of the same bound
for the discrete remainder `V_i - (I_τ S)'`, which holds on every uniform mesh, since the
slopes converge to `u'` away from zero (Theorem 6.1) and `u'` is continuous on `(0, T)`. -/
lemma ab1_uniform_continuous_remainder (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (hsol : SolutionRegularity 1 α T u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q)
    (hUQ : ∀ N (hN : 0 < N), ∀ n ≤ N, ab1Seq α (uniformMesh hT N hN).t f u0 n ∈ Q) :
    ∃ K, 0 ≤ K ∧ ∀ s ∈ Ioo 0 T,
      s ^ (1 - α) * ‖kernel α s • f u0 0 - deriv u s‖ ≤ K * s ^ α := by
  obtain ⟨-, -, hconv⟩ := ab1_uniform_derivatives hα0 hα1 hT hQ hQb hreg hu hsol huQ hUQ
  obtain ⟨CV, CH, CW, -, hCH0, hb⟩ := uniform_ab1_bounds (u0 := u0) hα0 hα1 hT hQ hreg
  obtain ⟨-, hderiv, -⟩ := solution_deriv_facts hα1 hT hQ hreg hsol huQ
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  set K := CH * exp 1 * (4 * (1 + 1 / Gamma (α + 1))) with hK
  have hK0 : 0 ≤ K := by have := exp_pos 1; have := Gamma_add_one_pos hα0; positivity
  refine ⟨K, hK0, fun s hs => ?_⟩
  have hs0 := hs.1
  set F : ℝ → ℝ := fun x => x ^ (1 - α) * ‖kernel α x • f u0 0 - deriv u x‖ - K * x ^ α
    with hFdef
  -- `F` is continuous at `s`.
  have hFc : ContinuousAt F s := by
    have hdu : ContinuousAt (deriv u) s :=
      ((hderiv (s / 2) (by positivity)).continuousOn).continuousAt
        (isOpen_Ioo.mem_nhds ⟨by linarith, hs.2⟩)
    have hker : ContinuousAt (kernel α) s :=
      ((continuousAt_rpow_const s (α - 1) (Or.inl hs0.ne')).div_const (Gamma α))
    exact ((continuousAt_rpow_const s (1 - α) (Or.inl hs0.ne')).mul
      ((hker.smul continuousAt_const).sub hdu).norm).sub
      (continuousAt_const.mul (continuousAt_rpow_const s α (Or.inl hs0.ne')))
  suffices key : ∀ ε > 0, F s ≤ ε by
    have h : F s ≤ 0 := le_of_forall_pos_le_add (fun ε hε => by rw [zero_add]; exact key ε hε)
    simp only [hFdef] at h
    linarith
  intro ε hε
  obtain ⟨r, hr, hFr⟩ := Metric.continuousAt_iff.mp hFc (ε / 2) (by positivity)
  set η' := ε / (4 * (T ^ (1 - α) + 1)) with hη'
  have hη'pos : 0 < η' := by positivity
  set c := (1 - α) * (s / 2) ^ (α - 2) * ‖f u0 0‖ with hc
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg (by linarith) (rpow_nonneg (by positivity) _))
    (norm_nonneg _)
  set θ := min (min (s / 2) (r / 2)) (η' * Gamma α / (c + 1)) with hθ
  have hθpos : 0 < θ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨ℓ, haway, hτθ⟩ := ((hconv.away_from_zero (s / 2) (by positivity) η' hη'pos).and
    (eventually_div_add_two_le T hθpos)).exists
  -- The mesh `m` with step `τ`, and the cell `[t_p, t_{p+1})` containing `s`.
  set m := uniformMesh hT (ℓ + 2) (by omega) with hmdef
  set τ := T / ((ℓ + 2 : ℕ) : ℝ) with hτdef
  have hτ : 0 < τ := div_pos hT (by positivity)
  have hτθ' : τ ≤ θ := by rw [hτdef]; push_cast; exact hτθ
  have hτs : τ ≤ s / 2 := hτθ'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτr : τ ≤ r / 2 := hτθ'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hm : ∀ n, m.t n = n * τ := uniformMesh_t hT (ℓ + 2) (by omega)
  obtain ⟨-, hHb, -⟩ := hb m τ hτ hm (hUQ (ℓ + 2) (by omega))
  obtain ⟨p, hpN, hp1, hp2⟩ := m.exists_node_le_lt_add (θ := τ)
    (fun i _ => (Mesh.h_of_uniform m hm i).le) hs0.le hs.2
  have htp1 : m.t (p + 1) = m.t p + τ := by rw [hm, hm]; push_cast; ring
  set s' := m.t p + τ / 2 with hs'def
  have hs'1 : m.t p < s' := by linarith
  have hs'2 : s' < m.t (p + 1) := by linarith
  have htp : s / 2 ≤ m.t p := by linarith
  have hs'0 : 0 < s' := by linarith
  have hs'T : s' < T := hs'2.trans_le (m.t_le_T hpN)
  have hdist : dist s' s < r := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hp1' : 1 ≤ p := by
    by_contra h0
    have : p = 0 := by omega
    rw [this, m.t_zero] at htp
    linarith
  -- `F s' ≤ ε/2`.
  have hFs' : F s' ≤ ε / 2 := by
    have h1 := haway p hpN s' ⟨hs'1, hs'2⟩ (by linarith)
    have hV := uniform_ab1_slope_eq (α := α) m hm f u0 p
    have hG0 : f (ab1Seq α m.t f u0 0) (m.t 0) = f u0 0 := by rw [m.t_zero, ab1Seq]
    rw [hG0] at hV
    set D := ∑ j ∈ Finset.range p, ab1Weight α m.t p j •
      m.slope (fun j => f (ab1Seq α m.t f u0 j) (m.t j)) j with hD
    have hrem := uniform_remainder_le hα0 hα1 m hτ hm hCH0 hHb hpN
    have hDs' : s' ^ (1 - α) * ‖D‖ ≤ K * s' ^ α := by
      have htp0 : 0 ≤ m.t p := m.t_nonneg hpN.le
      calc s' ^ (1 - α) * ‖D‖ ≤ m.t (p + 1) ^ (1 - α) * ‖D‖ :=
            mul_le_mul_of_nonneg_right (rpow_le_rpow hs'0.le hs'2.le (by linarith))
              (norm_nonneg _)
        _ ≤ K * m.t p ^ α := hrem
        _ ≤ K * s' ^ α := mul_le_mul_of_nonneg_left (rpow_le_rpow htp0 hs'1.le hα0.le) hK0
    have hslope := uniform_kernel_slope_le hα0 hα1 hτ hm hp1' hs'1.le hs'2.le
    have h2 : ‖kernel α s' • f u0 0 - (τ⁻¹ * ab1Weight α m.t (p + 1) 0) • f u0 0‖ ≤ η' := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hpow := rpow_le_rpow_of_nonpos (by positivity : 0 < s / 2) htp
        (show α - 2 ≤ 0 by linarith)
      calc |kernel α s' - τ⁻¹ * ab1Weight α m.t (p + 1) 0| * ‖f u0 0‖
          ≤ (1 - α) * τ * m.t p ^ (α - 2) / Gamma α * ‖f u0 0‖ :=
            mul_le_mul_of_nonneg_right hslope (norm_nonneg _)
        _ ≤ (1 - α) * τ * (s / 2) ^ (α - 2) / Gamma α * ‖f u0 0‖ := by gcongr
        _ = τ * c / Gamma α := by rw [hc]; ring
        _ ≤ (η' * Gamma α / (c + 1)) * c / Gamma α := by
            gcongr
            exact hτθ'.trans (min_le_right _ _)
        _ ≤ η' := by
            rw [div_le_iff₀ hΓ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg hη'pos.le hΓ.le]
    have hsplit : kernel α s' • f u0 0 - deriv u s' =
        (kernel α s' • f u0 0 - (τ⁻¹ * ab1Weight α m.t (p + 1) 0) • f u0 0) +
          (m.slope (ab1Seq α m.t f u0) p - deriv u s') - D := by
      rw [hV]; abel
    have hpowT : s' ^ (1 - α) ≤ T ^ (1 - α) := rpow_le_rpow hs'0.le hs'T.le (by linarith)
    have hnorm : ‖kernel α s' • f u0 0 - deriv u s'‖ ≤ η' + η' + ‖D‖ := by
      rw [hsplit]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h2 h1))
        le_rfl)
    have hT2 : T ^ (1 - α) * (η' + η') ≤ ε / 2 := by
      rw [hη']
      have hT0 : 0 ≤ T ^ (1 - α) := rpow_nonneg hT.le _
      rw [show T ^ (1 - α) * (ε / (4 * (T ^ (1 - α) + 1)) + ε / (4 * (T ^ (1 - α) + 1))) =
        ε / 2 * (T ^ (1 - α) / (T ^ (1 - α) + 1)) by field_simp; ring]
      calc ε / 2 * (T ^ (1 - α) / (T ^ (1 - α) + 1)) ≤ ε / 2 * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one (by positivity)]; linarith
        _ = ε / 2 := mul_one _
    show s' ^ (1 - α) * ‖kernel α s' • f u0 0 - deriv u s'‖ - K * s' ^ α ≤ ε / 2
    calc s' ^ (1 - α) * ‖kernel α s' • f u0 0 - deriv u s'‖ - K * s' ^ α
        ≤ s' ^ (1 - α) * (η' + η' + ‖D‖) - K * s' ^ α := by
          gcongr
      _ = s' ^ (1 - α) * (η' + η') + (s' ^ (1 - α) * ‖D‖ - K * s' ^ α) := by ring
      _ ≤ T ^ (1 - α) * (η' + η') + 0 := by
          apply add_le_add (mul_le_mul_of_nonneg_right hpowT (by positivity))
          linarith
      _ ≤ ε / 2 := by linarith
  have h := hFr hdist
  rw [Real.dist_eq, abs_lt] at h
  linarith [h.1]

/-- **Corollary 6.3** (reconstruction of the leading singular term). Under the hypotheses
of Theorem 6.1, (Reg) and (Sol_1), the corrected reconstruction `u_τ + S - I_τ S` satisfies
`‖t^{1-α}((u_τ + S - I_τ S)' - u')‖_{L^∞(0,T)} → 0`. -/
theorem ab1_uniform_corrected (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (hsol : SolutionRegularity 1 α T u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q)
    (hUQ : ∀ N (hN : 0 < N), ∀ n ≤ N, ab1Seq α (uniformMesh hT N hN).t f u0 n ∈ Q) :
    CorrectedConvergence α (fun ℓ => uniformMesh hT (ℓ + 2) (by omega))
      (fun ℓ => ab1Seq α (uniformMesh hT (ℓ + 2) (by omega)).t f u0) u
      (leadingTerm α f u0) := by
  obtain ⟨-, -, hconv⟩ := ab1_uniform_derivatives hα0 hα1 hT hQ hQb hreg hu hsol huQ hUQ
  obtain ⟨CV, CH, CW, -, hCH0, hb⟩ := uniform_ab1_bounds (u0 := u0) hα0 hα1 hT hQ hreg
  obtain ⟨K', hK'0, hcont⟩ :=
    ab1_uniform_continuous_remainder hα0 hα1 hT hQ hQb hreg hu hsol huQ hUQ
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  intro η hη
  -- Near zero: both remainders are at most a constant times `s^α`.
  set K := CH * exp 1 * (4 * (1 + 1 / Gamma (α + 1))) with hK
  have hK0 : 0 ≤ K := by have := exp_pos 1; have := Gamma_add_one_pos hα0; positivity
  set δ := min T ((η / 3 / (K + K' + 1)) ^ (1 / α)) with hδ
  have hδ0 : 0 < (η / 3 / (K + K' + 1)) ^ (1 / α) := rpow_pos_of_pos (by positivity) _
  have hδpos : 0 < δ := lt_min hT hδ0
  have hδα : (K + K') * δ ^ α ≤ η / 3 := by
    have h1 : δ ^ α ≤ η / 3 / (K + K' + 1) := by
      calc δ ^ α ≤ ((η / 3 / (K + K' + 1)) ^ (1 / α)) ^ α :=
            rpow_le_rpow hδpos.le (min_le_right _ _) hα0.le
        _ = η / 3 / (K + K' + 1) := by
            rw [← rpow_mul (by positivity), one_div_mul_cancel hα0.ne', rpow_one]
    calc (K + K') * δ ^ α ≤ (K + K') * (η / 3 / (K + K' + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ η / 3 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  -- Away from zero: `η'` for the slopes and the step size `θ` for the slopes of `S`.
  set η' := η / (2 * (T ^ (1 - α) + 1)) with hη'
  have hη'pos : 0 < η' := by positivity
  set c := (1 - α) * (δ / 2) ^ (α - 2) * ‖f u0 0‖ with hc
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg (by linarith) (rpow_nonneg (by positivity) _))
    (norm_nonneg _)
  set θ := min (δ / 2) (η' * Gamma α / (c + 1)) with hθ
  have hθpos : 0 < θ := lt_min (by positivity) (by positivity)
  filter_upwards [hconv.away_from_zero δ hδpos η' hη'pos, eventually_div_add_two_le T hθpos]
    with ℓ haway hτθ
  intro i hi s hs
  -- Notation for the mesh `m` with step `τ`.
  set m := uniformMesh hT (ℓ + 2) (by omega) with hmdef
  set τ := T / ((ℓ + 2 : ℕ) : ℝ) with hτdef
  have hτ : 0 < τ := div_pos hT (by positivity)
  have hτθ' : τ ≤ θ := by rw [hτdef]; push_cast; exact hτθ
  have hm : ∀ n, m.t n = n * τ := uniformMesh_t hT (ℓ + 2) (by omega)
  obtain ⟨-, hHb, -⟩ := hb m τ hτ hm (hUQ (ℓ + 2) (by omega))
  have hs0 : 0 < s := (m.t_nonneg (by omega)).trans_lt hs.1
  have hsT : s < T := hs.2.trans_le (m.t_le_T hi)
  -- The error splits into the discrete remainder and the continuous one.
  have hV := uniform_ab1_slope_eq (α := α) m hm f u0 i
  have hG0 : f (ab1Seq α m.t f u0 0) (m.t 0) = f u0 0 := by rw [m.t_zero, ab1Seq]
  rw [hG0] at hV
  have hS := uniform_slope_leadingTerm (α := α) m hm f u0 i
  have hderS : deriv (leadingTerm α f u0) s = kernel α s • f u0 0 :=
    ((hasDerivAt_kernelInt hα0 hs0).smul_const (f u0 0)).deriv
  set D := ∑ j ∈ Finset.range i, ab1Weight α m.t i j •
    m.slope (fun j => f (ab1Seq α m.t f u0 j) (m.t j)) j with hD
  have hsplit : m.slope (ab1Seq α m.t f u0) i + deriv (leadingTerm α f u0) s -
      m.slope (fun j => leadingTerm α f u0 (m.t j)) i - deriv u s =
      D + (kernel α s • f u0 0 - deriv u s) := by
    rw [hV, hS, hderS]; abel
  have hpow1 : s ^ (1 - α) ≤ T ^ (1 - α) := rpow_le_rpow hs0.le hsT.le (by linarith)
  rcases lt_or_ge s δ with hsδ | hsδ
  · -- Near zero.
    have hrem := uniform_remainder_le hα0 hα1 m hτ hm hCH0 hHb hi
    have hsα : s ^ α ≤ δ ^ α := rpow_le_rpow hs0.le hsδ.le hα0.le
    have hD1 : s ^ (1 - α) * ‖D‖ ≤ K * s ^ α := by
      have hti : m.t i ≤ s := hs.1.le
      have hti0 : 0 ≤ m.t i := m.t_nonneg (by omega)
      calc s ^ (1 - α) * ‖D‖ ≤ m.t (i + 1) ^ (1 - α) * ‖D‖ :=
            mul_le_mul_of_nonneg_right (rpow_le_rpow hs0.le hs.2.le (by linarith))
              (norm_nonneg _)
        _ ≤ K * m.t i ^ α := hrem
        _ ≤ K * s ^ α := mul_le_mul_of_nonneg_left (rpow_le_rpow hti0 hti hα0.le) hK0
    have hD2 := hcont s ⟨hs0, hsT⟩
    rw [hsplit]
    calc s ^ (1 - α) * ‖D + (kernel α s • f u0 0 - deriv u s)‖
        ≤ s ^ (1 - α) * ‖D‖ + s ^ (1 - α) * ‖kernel α s • f u0 0 - deriv u s‖ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (rpow_nonneg hs0.le _)
      _ ≤ K * s ^ α + K' * s ^ α := add_le_add hD1 hD2
      _ = (K + K') * s ^ α := by ring
      _ ≤ (K + K') * δ ^ α := mul_le_mul_of_nonneg_left hsα (by positivity)
      _ ≤ η := by linarith
  · -- Away from zero.
    have h1 := haway i hi s hs hsδ
    have hτδ : τ ≤ δ / 2 := hτθ'.trans (min_le_left _ _)
    have hti1 : m.t (i + 1) = m.t i + τ := by rw [hm, hm]; push_cast; ring
    have htiδ : δ / 2 ≤ m.t i := by linarith [hs.2]
    have hi1 : 1 ≤ i := by
      by_contra h0
      have : i = 0 := by omega
      rw [this, m.t_zero] at htiδ
      linarith
    have hslope := uniform_kernel_slope_le hα0 hα1 hτ hm hi1 hs.1.le hs.2.le
    have h2 : ‖kernel α s • f u0 0 - (τ⁻¹ * ab1Weight α m.t (i + 1) 0) • f u0 0‖ ≤ η' := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hpow := rpow_le_rpow_of_nonpos (by positivity : 0 < δ / 2) htiδ
        (show α - 2 ≤ 0 by linarith)
      calc |kernel α s - τ⁻¹ * ab1Weight α m.t (i + 1) 0| * ‖f u0 0‖
          ≤ (1 - α) * τ * m.t i ^ (α - 2) / Gamma α * ‖f u0 0‖ :=
            mul_le_mul_of_nonneg_right hslope (norm_nonneg _)
        _ ≤ (1 - α) * τ * (δ / 2) ^ (α - 2) / Gamma α * ‖f u0 0‖ := by gcongr
        _ = τ * c / Gamma α := by rw [hc]; ring
        _ ≤ (η' * Gamma α / (c + 1)) * c / Gamma α := by
            gcongr
            exact hτθ'.trans (min_le_right _ _)
        _ ≤ η' := by
            rw [div_le_iff₀ hΓ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg hη'pos.le hΓ.le]
    rw [hsplit, show D + (kernel α s • f u0 0 - deriv u s) =
        (m.slope (ab1Seq α m.t f u0) i - deriv u s) +
          (kernel α s • f u0 0 - (τ⁻¹ * ab1Weight α m.t (i + 1) 0) • f u0 0) by
        rw [hV]; abel]
    calc s ^ (1 - α) * ‖(m.slope (ab1Seq α m.t f u0) i - deriv u s) +
          (kernel α s • f u0 0 - (τ⁻¹ * ab1Weight α m.t (i + 1) 0) • f u0 0)‖
        ≤ T ^ (1 - α) * (η' + η') :=
          mul_le_mul hpow1 ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)
            (rpow_nonneg hT.le _)
      _ = η * (T ^ (1 - α) / (T ^ (1 - α) + 1)) := by rw [hη']; field_simp; ring
      _ ≤ η * 1 := by
          apply mul_le_mul_of_nonneg_left _ hη.le
          rw [div_le_one (by positivity)]
          linarith
      _ = η := mul_one η

-- The proof does not use `hQb`, `hu` or the finite dimension of `E`; the statement keeps the
-- hypotheses of the manuscript.
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
/-- **Corollary 6.4** (local Hölder estimates for the forcing), main estimate. Under the
hypotheses of Theorem 6.1, (Reg) and (Sol_1), the weighted error `E_τ` of the forcing
derivative is bounded independently of `N`. With `holder_of_weighted_derivative` this gives
`[g]_{C^α(t_i, t_{i+1})} ≤ |G_{i+1} - G_i|/τ^α + E_τ/α`. -/
theorem ab1_uniform_forcing_derivative (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (hsol : SolutionRegularity 1 α T u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q)
    (hUQ : ∀ N (hN : 0 < N), ∀ n ≤ N, ab1Seq α (uniformMesh hT N hN).t f u0 n ∈ Q) :
    ∃ C, ∀ N (hN : 2 ≤ N), ForcingDerivativeBound α (uniformMesh hT N (by omega)) f u
      (ab1Seq α (uniformMesh hT N (by omega)).t f u0) C := by
  obtain ⟨CV, CH, CW, -, hCH0, hb⟩ := uniform_ab1_bounds (u0 := u0) hα0 hα1 hT hQ hreg
  obtain ⟨-, -, Cu, Cg, -, hCg0, -, hg⟩ := solution_deriv_facts hα1 hT hQ hreg hsol huQ
  refine ⟨Cg + CH, fun N hN => ?_⟩
  intro i hi s hs
  have hN0 : 0 < N := by omega
  have hHb := (hb (uniformMesh hT N hN0) (T / N) (div_pos hT (Nat.cast_pos.mpr hN0))
    (uniformMesh_t hT N hN0) (hUQ N hN0)).2.1 i hi
  have hs0 : 0 < s := ((uniformMesh hT N hN0).t_nonneg (by omega)).trans_lt hs.1
  have hsT : s < T := hs.2.trans_le ((uniformMesh hT N hN0).t_le_T hi)
  have hgs := (hg s ⟨hs0, hsT⟩).2
  have hpow : (uniformMesh hT N hN0).t (i + 1) ^ (α - 1) ≤ s ^ (α - 1) :=
    rpow_le_rpow_of_nonpos hs0 hs.2.le (by linarith)
  have hone : s ^ (1 - α) * s ^ (α - 1) = 1 := by
    rw [← rpow_add hs0, show 1 - α + (α - 1) = (0 : ℝ) by ring, rpow_zero]
  calc s ^ (1 - α) * ‖deriv (fun r => f (u r) r) s -
        (uniformMesh hT N hN0).slope (fun j => f (ab1Seq α (uniformMesh hT N hN0).t f u0 j)
          ((uniformMesh hT N hN0).t j)) i‖
      ≤ s ^ (1 - α) * (Cg * s ^ (α - 1) + CH * s ^ (α - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hs0.le _)
        refine (norm_sub_le _ _).trans (add_le_add hgs (hHb.trans ?_))
        exact mul_le_mul_of_nonneg_left hpow hCH0
    _ = (Cg + CH) * (s ^ (1 - α) * s ^ (α - 1)) := by ring
    _ = Cg + CH := by rw [hone, mul_one]

/-- **Theorem 6.5** (AB1 on nonuniform meshes). Assume (Reg), (Sol_1) and `h_i ≤ R h_{i+1}`
for a fixed `R ≥ 1`. Then the weighted slopes and the weighted forcing-derivative error `E_h`
are bounded independently of the mesh, and on a refining family the derivatives of `u_h` and
of `u_h + S - I_h S` converge as in Theorem 6.1 and Corollary 6.3. -/
theorem ab1_nonuniform_derivatives {R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 1 ≤ R)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (hsol : SolutionRegularity 1 α T u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
    (hstep : ∀ ℓ, ∀ i, i + 1 < (ms ℓ).N → (ms ℓ).h i ≤ R * (ms ℓ).h (i + 1))
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, ab1Seq α (ms ℓ).t f u0 n ∈ Q) :
    (∃ C, ∀ ℓ, SlopeBound α (ms ℓ) (ab1Seq α (ms ℓ).t f u0) C) ∧
    (∃ C, ∀ ℓ, ForcingDerivativeBound α (ms ℓ) f u (ab1Seq α (ms ℓ).t f u0) C) ∧
    (Refining ms → DerivativeConvergence α ms (fun ℓ => ab1Seq α (ms ℓ).t f u0) u ∧
      CorrectedConvergence α ms (fun ℓ => ab1Seq α (ms ℓ).t f u0) u (leadingTerm α f u0)) := by
  -- The boundedness of `Q` is not needed: all the points where `f` is evaluated lie in `Q`.
  have _ := hQb
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨L, hL, hlip⟩ := hreg.exists_lipschitz hQ
  obtain ⟨M, hM⟩ := ab1_slope_bound_uniform (f := f) (u0 := u0) hα0 hα1 hR0 hL hlip
  obtain ⟨C, hC⟩ := ab1_forcing_derivative_bound_uniform hα0 hα1 hR0 hQ hreg hsol huQ
  refine ⟨⟨M, fun ℓ => hM (ms ℓ) (hstep ℓ) (hUQ ℓ)⟩, ⟨C, fun ℓ => hC (ms ℓ) (hstep ℓ) (hUQ ℓ)⟩,
    fun hrefine => ⟨?_, ab1_corrected_convergence_of hα0 hα1 hR0 hQ hreg hu hsol huQ hstep hUQ
      hrefine⟩⟩
  obtain ⟨Cu, hCu, hder, -⟩ := hsol.exists_deriv_bound
  refine derivativeConvergence_of_away_from_zero hα1
    (fun δ hδ ε hε => (ab1_away_from_zero hα0 hα1 hR0 hQ hreg hu hsol huQ hstep hUQ hrefine δ hδ
      ε hε).mono fun ℓ h i hi s hs hδs => h i hi s ⟨hs.1.le, hs.2⟩ hδs)
    ⟨M, Filter.Eventually.of_forall fun ℓ => hM (ms ℓ) (hstep ℓ) (hUQ ℓ)⟩
    ⟨Cu, fun s hs => ?_⟩
  have hss : s ^ (1 - α) * s ^ (α - 1) = 1 := by
    rw [← rpow_add hs.1, show 1 - α + (α - 1) = (0 : ℝ) by ring, rpow_zero]
  calc s ^ (1 - α) * ‖deriv u s‖ ≤ s ^ (1 - α) * (Cu * s ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left (hder s hs).2 (rpow_nonneg hs.1.le _)
    _ = Cu * (s ^ (1 - α) * s ^ (α - 1)) := by ring
    _ = Cu := by rw [hss, mul_one]

-- The proof does not use the finite dimension of `E`; the statement keeps the setting of the
-- manuscript.
set_option linter.unusedSectionVars false in
/-- **Theorem 6.7** (second divided differences on smoothly varying meshes). Assume (Reg)
and let the meshes be `t_j = φ(jT/N)` for a mesh map `φ` satisfying (6.7). Then the
weighted second divided differences of the AB1 values are bounded independently of `N`. -/
theorem ab1_smooth_mesh_second_differences {φ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hφ : SmoothMeshMap T φ) {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E}
    (hQ : Convex ℝ Q) (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T)
    (hu : IsVolterraSolution α T f u0 u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
    (hms : ∀ ℓ, ∀ j ≤ (ms ℓ).N, (ms ℓ).t j = φ (j * (T / (ms ℓ).N)))
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, ab1Seq α (ms ℓ).t f u0 n ∈ Q) :
    ∃ C, ∀ ℓ, SecondDiffBound α (ms ℓ) (ab1Seq α (ms ℓ).t f u0) C := by
  -- The exact solution is not needed: the bound concerns only the AB1 values.
  have _ := hu
  have _ := huQ
  rcases le_or_gt T 0 with hT | hT
  · -- no mesh has an interior node
    refine ⟨0, fun ℓ k hk1 hkN => absurd ?_ (not_lt.mpr hT)⟩
    have := (ms ℓ).t_lt_t (show 0 < (ms ℓ).N by omega) le_rfl
    rwa [(ms ℓ).t_zero, (ms ℓ).t_last] at this
  obtain ⟨r, c, Cφ, hP⟩ := hφ.exists_phiData hT
  have hu0 : u0 ∈ Q := by
    have := hUQ 0 0 (Nat.zero_le _)
    rwa [ab1Seq] at this
  obtain ⟨L, M, hL, hM, hfM, hfL, hf2⟩ := regHyp_bounds_smooth hQ hQb hreg hu0 hT.le
  -- the weighted slope bound of Theorem 6.5
  have hstep : ∀ ℓ, ∀ i, i + 1 < (ms ℓ).N → (ms ℓ).h i ≤ max 1 (Cφ / c) * (ms ℓ).h (i + 1) :=
    fun ℓ i hi => hP.mesh_step_ratio (ms ℓ) (hms ℓ) hi
  obtain ⟨L₁, hL₁, hlip₁⟩ := hreg.exists_lipschitz hQ
  obtain ⟨CV, hCV'⟩ := ab1_slope_bound_uniform (f := f) (u0 := u0) (R := max 1 (Cφ / c)) hα0
    hα1 (zero_le_one.trans (le_max_left _ _)) hL₁ hlip₁
  have hCV : ∀ ℓ, SlopeBound α (ms ℓ) (ab1Seq α (ms ℓ).t f u0) CV :=
    fun ℓ => hCV' (ms ℓ) (hstep ℓ) (hUQ ℓ)
  -- the constants of the per-mesh bounds
  set Fc : ℝ := Cφ * max CV 0 * (c / 2 ^ r) ^ (α - 1) with hFcdef
  have hFc : 0 ≤ Fc := mul_nonneg (mul_nonneg hP.C_pos.le (le_max_right _ _))
    (rpow_nonneg (div_pos hP.c_pos (by positivity)).le _)
  have hP₀ : 0 ≤ Fc + Cφ * T ^ (r - r * α) :=
    add_nonneg hFc (mul_nonneg hP.C_pos.le (rpow_nonneg hT.le _))
  set Pc : ℝ := L * (Fc + Cφ * T ^ (r - r * α)) with hPcdef
  have hPc : 0 ≤ Pc := mul_nonneg hL hP₀
  set Gc : ℝ := L * PhiData.windowUpper r Cφ * T ^ (r - r * α) +
    L * (Fc + Cφ * T ^ (r - r * α)) ^ 2 * ((2 ^ |r * α - 1|) ^ 2 + 1) * T ^ (r * α) with hGcdef
  have hGc : 0 ≤ Gc := add_nonneg
    (mul_nonneg (mul_nonneg hL hP.windowUpper_pos.le) (rpow_nonneg hT.le _))
    (mul_nonneg (mul_nonneg (mul_nonneg hL (sq_nonneg _)) (by positivity)) (rpow_nonneg hT.le _))
  obtain ⟨B, hB0, hB⟩ := second_diff_uniform (E := E) hP hα0 hα1 hL hM hPc hGc hFc
  obtain ⟨C', hC'⟩ := secondDiffBound_of_second_diff (E := E) hP hα0 hα1 (B := B) hFc
  refine ⟨C', fun ℓ => ?_⟩
  have hδU : ∀ j, j + 1 ≤ (ms ℓ).N → ‖ab1Seq α (ms ℓ).t f u0 (j + 1) - ab1Seq α (ms ℓ).t f u0 j‖ ≤
      (T / (ms ℓ).N) * Fc * (((j : ℝ) + 1) * (T / (ms ℓ).N)) ^ (r * α - 1) :=
    fun j hj => hP.mesh_first_diff hα1 (ms ℓ) _ (hms ℓ) (hCV ℓ) hj
  have hD2U : ∀ n, n + 2 ≤ (ms ℓ).N →
      ‖ab1Seq α (ms ℓ).t f u0 (n + 2) - (2 : ℝ) • ab1Seq α (ms ℓ).t f u0 (n + 1) +
        ab1Seq α (ms ℓ).t f u0 n‖ ≤
      (T / (ms ℓ).N) ^ 2 * B * (((n : ℝ) + 2) * (T / (ms ℓ).N)) ^ (r * α - 2) := by
    intro n hn
    have hNpos : 0 < (ms ℓ).N := by omega
    have hτ : 0 < T / (ms ℓ).N := div_pos hT (Nat.cast_pos.mpr hNpos)
    obtain ⟨hδG, hD2G⟩ := mesh_forcing_bounds hP hα0 hα1 hL hFc hfL hf2 (ms ℓ) _ (hms ℓ)
      (hUQ ℓ) hδU
    exact hB (T / (ms ℓ).N) (ms ℓ).t (ab1Seq α (ms ℓ).t f u0)
      (fun j => f (ab1Seq α (ms ℓ).t f u0 j) ((ms ℓ).t j)) u0 (ms ℓ).N hτ (hms ℓ)
      (le_of_eq (by field_simp)) (fun k _ => ab1Seq_eq_u0_add_sum (ms ℓ).t f u0 k)
      (fun j hj => hfM _ (hUQ ℓ j hj) _ ⟨(ms ℓ).t_nonneg hj, (ms ℓ).t_le_T hj⟩)
      hδG hD2G hδU n hn
  exact hC' (ms ℓ) _ (hms ℓ) hδU hD2U

end CaputoDiffEq
