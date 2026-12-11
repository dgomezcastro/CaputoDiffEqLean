import CaputoDiffEq.Regularity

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
  sorry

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
