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

Stated only, since their proofs (Appendix B) rest on discrete weighted derivative
estimates that are not formalized: Theorems 6.1, 6.5, 6.7, 6.9 and 6.10 and
Corollaries 6.3 and 6.4. The convergence statements are formulated for a sequence of
meshes `ms ℓ` whose largest step tends to zero (`Refining`).

The regularity hypothesis (Reg) asks for `f ∈ C²` with bounded first and second
derivatives on an open set containing `Q × [0, T]`, for a bounded convex set `Q`
containing the exact solution and all computed values (and predictors, for PC). The
states lie in a finite-dimensional space, as in the manuscript.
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

/-- Theorem 2.2 with `m = 1`, in the form used below: `u` is differentiable on `(0, T)`,
`|u'(s)| ≤ C_u s^{α-1}` there, and `u'` is uniformly continuous on `(a, T)` for each
`a > 0`. -/
lemma exists_deriv_bound_of_regHyp [FiniteDimensional ℝ E] (hα0 : 0 < α) (hα1 : α < 1) {f : E → ℝ → E} {u0 : E}
    {u : ℝ → E} {Q : Set E} (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) :
    ∃ Cu, 0 ≤ Cu ∧
      (∀ s ∈ Ioo 0 T, HasDerivAt u (deriv u s) s ∧ ‖deriv u s‖ ≤ Cu * s ^ (α - 1)) ∧
      ∀ a > 0, UniformContinuousOn (deriv u) (Ioo a T) := by
  obtain ⟨hcd, C, hC⟩ := regularity hα0 hα1 (le_refl 1) hu (regularityHyp_of_regHyp hreg huQ)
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
    (hu : IsVolterraSolution α T f u0 u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) :
    ∃ C, ∀ m : Mesh T, (∀ i, i + 1 < m.N → m.h i ≤ R * m.h (i + 1)) →
      (∀ n ≤ m.N, ab1Seq α m.t f u0 n ∈ Q) →
        ForcingDerivativeBound α m f u (ab1Seq α m.t f u0) C := by
  obtain ⟨L, hL, hlip⟩ := hreg.exists_lipschitz hQ
  obtain ⟨Cf, hCf, hfd⟩ := hreg.exists_fderiv_bound
  obtain ⟨Cu, hCu, hder, -⟩ := exists_deriv_bound_of_regHyp hα0 hα1 hreg hu huQ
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
    (hu : IsVolterraSolution α T f u0 u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
    (hstep : ∀ ℓ, ∀ i, i + 1 < (ms ℓ).N → (ms ℓ).h i ≤ R * (ms ℓ).h (i + 1))
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, ab1Seq α (ms ℓ).t f u0 n ∈ Q) (hrefine : Refining ms) :
    ∀ δ > 0, ∀ ε > 0, ∀ᶠ ℓ in atTop, ∀ i < (ms ℓ).N,
      ∀ s ∈ Ico ((ms ℓ).t i) ((ms ℓ).t (i + 1)), δ ≤ s →
        ‖(ms ℓ).slope (ab1Seq α (ms ℓ).t f u0) i - deriv u s‖ ≤ ε := by
  intro δ hδ ε hε
  obtain ⟨L, hL, hlip⟩ := hreg.exists_lipschitz hQ
  obtain ⟨Cu, hCu, hder, hduc⟩ := exists_deriv_bound_of_regHyp hα0 hα1 hreg hu huQ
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
    (hu : IsVolterraSolution α T f u0 u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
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
  have haway := ab1_away_from_zero hα0 hα1 hR hQ hreg hu huQ hstep hUQ hrefine s hs0 ε'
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
    (hu : IsVolterraSolution α T f u0 u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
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
  have hlead := norm_deriv_sub_kernel_smul_le hα0 hα1 hR hL hM'0 hQ hreg hlip hu huQ hstep hUQ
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
  have haway := ab1_away_from_zero hα0 hα1 hR hQ hreg hu huQ hstep hUQ hrefine δ hδ ε₁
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

/-! ### Statements of the derivative theorems -/

variable [FiniteDimensional ℝ E]

/-- **Theorem 6.1** (AB1 on uniform meshes). Assume (Reg). On the uniform meshes with
`N ≥ 2` intervals, the AB1 values satisfy, with constants independent of `N`, the weighted
slope bound (6.1) and the weighted second-difference bound (6.2). As `τ = T/N → 0`, the
interpolant derivatives converge in `L^∞(δ, T)` for each `δ > 0`, and with weight
`t^{1-α+ε}` on `(0, T)` for each `ε > 0` (6.3). -/
theorem ab1_uniform_derivatives (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q)
    (hUQ : ∀ N (hN : 0 < N), ∀ n ≤ N, ab1Seq α (uniformMesh hT N hN).t f u0 n ∈ Q) :
    (∃ C, ∀ N (hN : 2 ≤ N), SlopeBound α (uniformMesh hT N (by omega))
      (ab1Seq α (uniformMesh hT N (by omega)).t f u0) C) ∧
    (∃ C, ∀ N (hN : 2 ≤ N), SecondDiffBound α (uniformMesh hT N (by omega))
      (ab1Seq α (uniformMesh hT N (by omega)).t f u0) C) ∧
    DerivativeConvergence α (fun ℓ => uniformMesh hT (ℓ + 2) (by omega))
      (fun ℓ => ab1Seq α (uniformMesh hT (ℓ + 2) (by omega)).t f u0) u := by
  sorry

/-- **Corollary 6.3** (reconstruction of the leading singular term). Under the hypotheses
of Theorem 6.1, the corrected reconstruction `u_τ + S - I_τ S` satisfies
`‖t^{1-α}((u_τ + S - I_τ S)' - u')‖_{L^∞(0,T)} → 0`. -/
theorem ab1_uniform_corrected (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q)
    (hUQ : ∀ N (hN : 0 < N), ∀ n ≤ N, ab1Seq α (uniformMesh hT N hN).t f u0 n ∈ Q) :
    CorrectedConvergence α (fun ℓ => uniformMesh hT (ℓ + 2) (by omega))
      (fun ℓ => ab1Seq α (uniformMesh hT (ℓ + 2) (by omega)).t f u0) u
      (leadingTerm α f u0) := by
  sorry

/-- **Corollary 6.4** (local Hölder estimates for the forcing), main estimate. Under the
hypotheses of Theorem 6.1, the weighted error `E_τ` of the forcing derivative is bounded
independently of `N`. With `holder_of_weighted_derivative` this gives
`[g]_{C^α(t_i, t_{i+1})} ≤ |G_{i+1} - G_i|/τ^α + E_τ/α`. -/
theorem ab1_uniform_forcing_derivative (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q)
    (hUQ : ∀ N (hN : 0 < N), ∀ n ≤ N, ab1Seq α (uniformMesh hT N hN).t f u0 n ∈ Q) :
    ∃ C, ∀ N (hN : 2 ≤ N), ForcingDerivativeBound α (uniformMesh hT N (by omega)) f u
      (ab1Seq α (uniformMesh hT N (by omega)).t f u0) C := by
  sorry

/-- **Theorem 6.5** (AB1 on nonuniform meshes). Assume (Reg) and `h_i ≤ R h_{i+1}` for a
fixed `R ≥ 1`. Then the weighted slopes and the weighted forcing-derivative error `E_h` are
bounded independently of the mesh, and on a refining family the derivatives of `u_h` and
of `u_h + S - I_h S` converge as in Theorem 6.1 and Corollary 6.3. -/
theorem ab1_nonuniform_derivatives {R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 1 ≤ R)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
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
  obtain ⟨C, hC⟩ := ab1_forcing_derivative_bound_uniform hα0 hα1 hR0 hQ hreg hu huQ
  refine ⟨⟨M, fun ℓ => hM (ms ℓ) (hstep ℓ) (hUQ ℓ)⟩, ⟨C, fun ℓ => hC (ms ℓ) (hstep ℓ) (hUQ ℓ)⟩,
    fun hrefine => ⟨?_, ab1_corrected_convergence_of hα0 hα1 hR0 hQ hreg hu huQ hstep hUQ
      hrefine⟩⟩
  obtain ⟨Cu, hCu, hder, -⟩ := exists_deriv_bound_of_regHyp hα0 hα1 hreg hu huQ
  refine derivativeConvergence_of_away_from_zero hα1
    (fun δ hδ ε hε => (ab1_away_from_zero hα0 hα1 hR0 hQ hreg hu huQ hstep hUQ hrefine δ hδ ε
      hε).mono fun ℓ h i hi s hs hδs => h i hi s ⟨hs.1.le, hs.2⟩ hδs)
    ⟨M, Filter.Eventually.of_forall fun ℓ => hM (ms ℓ) (hstep ℓ) (hUQ ℓ)⟩
    ⟨Cu, fun s hs => ?_⟩
  have hss : s ^ (1 - α) * s ^ (α - 1) = 1 := by
    rw [← rpow_add hs.1, show 1 - α + (α - 1) = (0 : ℝ) by ring, rpow_zero]
  calc s ^ (1 - α) * ‖deriv u s‖ ≤ s ^ (1 - α) * (Cu * s ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left (hder s hs).2 (rpow_nonneg hs.1.le _)
    _ = Cu * (s ^ (1 - α) * s ^ (α - 1)) := by ring
    _ = Cu := by rw [hss, mul_one]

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
  sorry

/-- **Theorem 6.9** (derivatives of AM2). Assume (Reg). On any refining family, AM2
solutions satisfy the weighted slope bound for sufficiently small steps, and the
derivatives of `u_h` and of `u_h + S - I_h S` converge. If the ratios of adjacent steps
lie in `[R⁻¹, R]`, the weighted second divided differences are bounded. -/
theorem am2_derivatives (hα0 : 0 < α) (hα1 : α < 1)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T} {U : ℕ → ℕ → E} (hrefine : Refining ms)
    (hU : ∀ ℓ, IsAM2Solution α (ms ℓ) f u0 (U ℓ)) (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, U ℓ n ∈ Q) :
    (∃ C, ∀ᶠ ℓ in atTop, SlopeBound α (ms ℓ) (U ℓ) C) ∧
    DerivativeConvergence α ms U u ∧ CorrectedConvergence α ms U u (leadingTerm α f u0) ∧
    ∀ R ≥ (1 : ℝ), (∀ ℓ, ∀ i, 1 ≤ i → i < (ms ℓ).N →
      R⁻¹ * (ms ℓ).h (i - 1) ≤ (ms ℓ).h i ∧ (ms ℓ).h i ≤ R * (ms ℓ).h (i - 1)) →
      ∃ C, ∀ᶠ ℓ in atTop, SecondDiffBound α (ms ℓ) (U ℓ) C := by
  sorry

/-- **Theorem 6.10** (derivatives of the predictor–corrector). Assume (Reg) and condition
(6.8), `max_{j ≤ i} h_j ≤ B h_i` for a fixed `B ≥ 1`. On a refining family the corrected
PC values satisfy the conclusions of Theorem 6.9. If the meshes come from a mesh map
satisfying (6.7), the weighted second divided differences are bounded. -/
theorem pc_derivatives {B : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 1 ≤ B)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
    (hpast : ∀ ℓ, ∀ i < (ms ℓ).N, ∀ j ≤ i, (ms ℓ).h j ≤ B * (ms ℓ).h i)
    (hrefine : Refining ms)
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, pcSeq α (ms ℓ).t f u0 n ∈ Q ∧
      pcPredictor α (ms ℓ).t f u0 (pcSeq α (ms ℓ).t f u0) n ∈ Q) :
    (∃ C, ∀ᶠ ℓ in atTop, SlopeBound α (ms ℓ) (pcSeq α (ms ℓ).t f u0) C) ∧
    DerivativeConvergence α ms (fun ℓ => pcSeq α (ms ℓ).t f u0) u ∧
    CorrectedConvergence α ms (fun ℓ => pcSeq α (ms ℓ).t f u0) u (leadingTerm α f u0) ∧
    ∀ φ, SmoothMeshMap T φ → (∀ ℓ, ∀ j ≤ (ms ℓ).N, (ms ℓ).t j = φ (j * (T / (ms ℓ).N))) →
      ∃ C, ∀ᶠ ℓ in atTop, SecondDiffBound α (ms ℓ) (pcSeq α (ms ℓ).t f u0) C := by
  sorry

end CaputoDiffEq
