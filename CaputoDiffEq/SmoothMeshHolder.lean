import CaputoDiffEq.Derivatives

set_option autoImplicit false

/-!
# Hölder estimate on the preceding cell (Theorem 6.7, second part)

The second part of Theorem 6.7 of the manuscript bounds the Hölder seminorm of the forcing
`g(t) = f(u(t), t)` of (1.3) on the cell `I_i = [t_i, t_{i+1}]` through the preceding cell.
Assume (Reg) and (Sol_1), and let the meshes be `t_j = φ(jT/N)` for a mesh map `φ` satisfying
(6.7). Let `U_i` be the AB1 values, `V_i = (U_{i+1} - U_i)/h_i`, `G_i = f(U_i, t_i)`
(`nodalForcing`) and `H_i = (G_{i+1} - G_i)/h_i`, and let `E_h` bound `t^{1-α} |g' - (I_h G)'|`
on the cells (`ForcingDerivativeBound`). Then for each `1 ≤ i < N`,
`[g]_{C^α(I_i)} ≤ (h_i/h_{i-1})^{1-α} |G_i - G_{i-1}|/h_{i-1}^α + h_i^{1-α} |H_i - H_{i-1}|
+ E_h/α`, where `h_i^{1-α} |H_i - H_{i-1}| ≤ C (h_i/t_i)^{2-α}`, and both remainder terms are
bounded independently of the mesh. The proof is the last paragraph of the proof of
Theorem 6.7 in Appendix B.3.

## Main results

* `ab1_smooth_mesh_holder`: the second part of Theorem 6.7, as stated above.
* `ab1_smooth_mesh_slope_jump`: under the hypotheses of Theorem 6.7, without (Sol_1),
  `|H_i - H_{i-1}| ≤ C (h_{i-1} + h_i) t_i^{α-2}`,
  `h_i^{1-α} |H_i - H_{i-1}| ≤ C (h_i/t_i)^{2-α}` and `h_i^{1-α} |H_i - H_{i-1}| ≤ C` for
  `1 ≤ i < N`, with constants independent of the mesh.

## Steps of the proof

* `holder_previous_cell`: on any mesh, writing `H_i = H_{i-1} + (H_i - H_{i-1})` in the
  same-cell estimate (6.4) of Corollary 6.4 and Theorem 6.5 (`holder_of_weighted_derivative`)
  gives the estimate, since `h_i^{1-α} |H_{i-1}| = (h_i/h_{i-1})^{1-α} |G_i - G_{i-1}|/h_{i-1}^α`
  (`rpow_one_sub_mul_norm_inv_smul`).
* `exists_norm_slope_forcing_sub_le`: Taylor expansion of `f` about `(U_i, t_i)`
  (`norm_divided_diff_sub_le`) gives
  `|H_i - H_{i-1}| ≤ L |V_i - V_{i-1}| + L ∑_{j=i-1}^{i} h_j (1 + |V_j|)²` on any mesh whose
  nodal values lie in `Q`.
* `norm_slope_sub_le_of_taylor`: the weighted slope bound of Theorem 6.5 and the weighted
  second-difference bound of Theorem 6.7 turn this into
  `|H_i - H_{i-1}| ≤ K (h_{i-1} + h_i) t_i^{α-2}`. With the step ratio `h_{i-1} ≤ R h_i`,
  `step_rpow_mul_le_of_le` gives `h_i^{1-α} |H_i - H_{i-1}| ≤ K (R + 1) (h_i/t_i)^{2-α}`.
* `step_le_mul_node_of_phiData`: `h_i ≤ K t_i` for `i ≥ 1` on the meshes `t_j = φ(jT/N)`, so
  `(h_i/t_i)^{2-α}` is bounded.
* The bound on `E_h` is that of Theorem 6.5 (`ab1_nonuniform_derivatives`), whose step
  condition (6.6) holds on these meshes (`PhiData.mesh_step_ratio`).

## Formulation and what is not formalized

* As in `holder_of_weighted_derivative`, the bound on `[g]_{C^α(I_i)}` is stated as
  `|g(s) - g(r)| ≤ K (s - r)^α` for `t_i ≤ r ≤ s ≤ t_{i+1}`; the seminorm is not defined.
* The quantity `E_h`, a supremum in the manuscript, is any bound as in
  `ForcingDerivativeBound`; the supremum is one of them.
* As in the library statement of Theorem 6.7, the states lie in a finite-dimensional space.
* The estimate on the preceding cell itself (`holder_previous_cell`) holds on every mesh; only
  the bounds on the remainder terms use the meshes `t_j = φ(jT/N)`.

Every step of the paragraph of the manuscript is formalized; nothing is left out.

## Remarks on the argument of the manuscript

* The bounds on `h_i^{1-α} |H_i - H_{i-1}|` use only (Reg). Hypothesis (Sol_1) enters only
  through `g'` and `E_h`.
* The last inequality of the displayed estimate, `|H_i - H_{i-1}| ≤ C (h_{i-1} + h_i) t_i^{α-2}`,
  needs only `t_i ≤ t_{i+1}`. The comparison `t_{i+1} ≤ C t_i`, that is `h_i ≤ C t_i`, is what
  bounds `(h_i/t_i)^{2-α}`, and the step ratio `h_{i-1} ≤ R h_i` replaces `h_{i-1} + h_i` by
  `h_i`.
* The constant `L` bounds the full first derivative of `f`, not only the derivative `L_u` in
  the state, and also its second derivative. This changes only the constant.
-/

open Real Set

namespace CaputoDiffEq.SmoothMeshHolder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

/-- The forcing values `G_j = f(U_j, t_j)` at the nodes of a mesh. -/
def nodalForcing (m : Mesh T) (f : E → ℝ → E) (U : ℕ → E) : ℕ → E :=
  fun j => f (U j) (m.t j)

/-- A bound `E_h` as in `ForcingDerivativeBound` on a mesh with at least one cell is
nonnegative. -/
lemma forcingDerivativeBound_nonneg {m : Mesh T} {f : E → ℝ → E} {u : ℝ → E} {U : ℕ → E}
    {Eh : ℝ} (hE : ForcingDerivativeBound α m f u U Eh) (hN : 0 < m.N) : 0 ≤ Eh := by
  have h01 := m.lt_succ 0 hN
  have hmem : (m.t 0 + m.t (0 + 1)) / 2 ∈ Ioo (m.t 0) (m.t (0 + 1)) :=
    ⟨by linarith, by linarith⟩
  have hs0 : 0 ≤ (m.t 0 + m.t (0 + 1)) / 2 := by rw [m.t_zero] at hmem ⊢; linarith [hmem.1]
  exact (mul_nonneg (rpow_nonneg hs0 _) (norm_nonneg _)).trans (hE 0 hN _ hmem)

/-- `h^{1-α} ‖b⁻¹ D‖ = (h/b)^{1-α} ‖D‖/b^α` for `h, b > 0`: the first term of the
estimate on the preceding cell is `h_i^{1-α} |H_{i-1}|`. -/
lemma rpow_one_sub_mul_norm_inv_smul (h b : ℝ) (hh : 0 < h) (hb : 0 < b) (D : E) :
    h ^ (1 - α) * ‖b⁻¹ • D‖ = (h / b) ^ (1 - α) * (‖D‖ / b ^ α) := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le), div_rpow hh.le hb.le]
  have hb1 : b ^ (1 - α) * b ^ α = b := by
    rw [← rpow_add hb, show 1 - α + α = (1 : ℝ) by ring, rpow_one]
  have hbα : 0 < b ^ α := rpow_pos_of_pos hb _
  have hb1α : 0 < b ^ (1 - α) := rpow_pos_of_pos hb _
  field_simp
  rw [mul_assoc, hb1, mul_comm]

/-- **Hölder estimate on the preceding cell.** On any mesh, let `g(t) = f(u(t), t)` be
continuous on the cell `I_i = [t_i, t_{i+1}]` and differentiable inside it, and let `E_h` be a
bound as in `ForcingDerivativeBound`. For `1 ≤ i < N`, writing `H_i = H_{i-1} + (H_i - H_{i-1})`
in the same-cell estimate (6.4) gives, for `t_i ≤ r ≤ s ≤ t_{i+1}`,
`|g(s) - g(r)| ≤ ((h_i/h_{i-1})^{1-α} |G_i - G_{i-1}|/h_{i-1}^α + h_i^{1-α} |H_i - H_{i-1}|
+ E_h/α) (s - r)^α`. -/
theorem holder_previous_cell (hα0 : 0 < α) (hα1 : α ≤ 1) (m : Mesh T) {f : E → ℝ → E}
    {u : ℝ → E} {U : ℕ → E} {Eh : ℝ} (hE : ForcingDerivativeBound α m f u U Eh) {i : ℕ}
    (hi1 : 1 ≤ i) (hiN : i < m.N)
    (hg : ContinuousOn (fun r => f (u r) r) (Icc (m.t i) (m.t (i + 1))))
    (hg' : ∀ s ∈ Ioo (m.t i) (m.t (i + 1)), DifferentiableAt ℝ (fun r => f (u r) r) s) :
    ∀ r ∈ Icc (m.t i) (m.t (i + 1)), ∀ s ∈ Icc (m.t i) (m.t (i + 1)), r ≤ s →
      ‖f (u s) s - f (u r) r‖ ≤
        ((m.h i / m.h (i - 1)) ^ (1 - α) *
            (‖nodalForcing m f U i - nodalForcing m f U (i - 1)‖ / m.h (i - 1) ^ α) +
          m.h i ^ (1 - α) *
            ‖m.slope (nodalForcing m f U) i - m.slope (nodalForcing m f U) (i - 1)‖ +
          Eh / α) * (s - r) ^ α := by
  intro r hr s hs hrs
  have hE0 : 0 ≤ Eh := forcingDerivativeBound_nonneg hE (by omega)
  -- the same-cell estimate (6.4) with `H = H_i`
  have hsame := holder_of_weighted_derivative (g := fun r => f (u r) r)
    (g' := deriv (fun r => f (u r) r)) (H := m.slope (nodalForcing m f U) i)
    (a := m.t i) (b := m.t (i + 1)) (Eh := Eh) hα0 hα1 (m.t_nonneg hiN.le) hE0 hg
    (fun x hx => (hg' x hx).hasDerivAt) (fun x hx => hE i hiN x hx) r hr s hs hrs
  have hhi : 0 < m.h i := m.h_pos hiN
  have hhi1 : 0 < m.h (i - 1) := m.h_pos (by omega)
  -- `H_{i-1} = (G_i - G_{i-1})/h_{i-1}`
  have hprev : m.h i ^ (1 - α) * ‖m.slope (nodalForcing m f U) (i - 1)‖ =
      (m.h i / m.h (i - 1)) ^ (1 - α) *
        (‖nodalForcing m f U i - nodalForcing m f U (i - 1)‖ / m.h (i - 1) ^ α) := by
    have e : m.slope (nodalForcing m f U) (i - 1) =
        (m.h (i - 1))⁻¹ • (nodalForcing m f U i - nodalForcing m f U (i - 1)) := by
      simp only [Mesh.slope, Nat.sub_add_cancel hi1]
    rw [e]
    exact rpow_one_sub_mul_norm_inv_smul _ _ hhi hhi1 _
  have hsplit : ‖m.slope (nodalForcing m f U) i‖ ≤ ‖m.slope (nodalForcing m f U) (i - 1)‖ +
      ‖m.slope (nodalForcing m f U) i - m.slope (nodalForcing m f U) (i - 1)‖ := by
    have := norm_add_le (m.slope (nodalForcing m f U) (i - 1))
      (m.slope (nodalForcing m f U) i - m.slope (nodalForcing m f U) (i - 1))
    rwa [add_sub_cancel] at this
  have hsr : 0 ≤ (s - r) ^ α := rpow_nonneg (by linarith) _
  have hhα : 0 ≤ m.h i ^ (1 - α) := rpow_nonneg hhi.le _
  calc ‖f (u s) s - f (u r) r‖
      ≤ ((m.t (i + 1) - m.t i) ^ (1 - α) * ‖m.slope (nodalForcing m f U) i‖ + Eh / α) *
          (s - r) ^ α := hsame
    _ = (m.h i ^ (1 - α) * ‖m.slope (nodalForcing m f U) i‖ + Eh / α) * (s - r) ^ α := rfl
    _ ≤ (m.h i ^ (1 - α) * (‖m.slope (nodalForcing m f U) (i - 1)‖ +
          ‖m.slope (nodalForcing m f U) i - m.slope (nodalForcing m f U) (i - 1)‖) + Eh / α) *
          (s - r) ^ α := by gcongr
    _ = _ := by rw [mul_add, hprev]

/-! ### Taylor expansion of the forcing about the middle node -/

/-- Taylor expansion about the middle point `p₁`. Let `Λ` be a linear map with `‖Λ‖ ≤ L` and
let the remainders `F p - F p₁ - Λ (p - p₁)` at `p = p₀, p₂` be at most `L ‖p - p₁‖²`. Then
for `a, b > 0`, `‖(F p₂ - F p₁)/a - (F p₁ - F p₀)/b‖ ≤ L ‖(p₂ - p₁)/a - (p₁ - p₀)/b‖
+ L (‖p₂ - p₁‖²/a + ‖p₁ - p₀‖²/b)`. -/
lemma norm_divided_diff_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → E} (Λ : X →L[ℝ] E) {L a b : ℝ} {p₀ p₁ p₂ : X} (ha : 0 < a) (hb : 0 < b)
    (hΛ : ‖Λ‖ ≤ L)
    (h₂ : ‖F p₂ - F p₁ - Λ (p₂ - p₁)‖ ≤ L * ‖p₂ - p₁‖ ^ 2)
    (h₀ : ‖F p₀ - F p₁ - Λ (p₀ - p₁)‖ ≤ L * ‖p₀ - p₁‖ ^ 2) :
    ‖a⁻¹ • (F p₂ - F p₁) - b⁻¹ • (F p₁ - F p₀)‖ ≤
      L * ‖a⁻¹ • (p₂ - p₁) - b⁻¹ • (p₁ - p₀)‖ + L * (‖p₂ - p₁‖ ^ 2 / a + ‖p₁ - p₀‖ ^ 2 / b) := by
  have hdec : a⁻¹ • (F p₂ - F p₁) - b⁻¹ • (F p₁ - F p₀) =
      Λ (a⁻¹ • (p₂ - p₁) - b⁻¹ • (p₁ - p₀)) + a⁻¹ • (F p₂ - F p₁ - Λ (p₂ - p₁)) +
        b⁻¹ • (F p₀ - F p₁ - Λ (p₀ - p₁)) := by
    simp only [map_sub, map_smul]
    module
  have hlin : ‖Λ (a⁻¹ • (p₂ - p₁) - b⁻¹ • (p₁ - p₀))‖ ≤
      L * ‖a⁻¹ • (p₂ - p₁) - b⁻¹ • (p₁ - p₀)‖ :=
    (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hΛ (norm_nonneg _))
  have hr₂ : ‖a⁻¹ • (F p₂ - F p₁ - Λ (p₂ - p₁))‖ ≤ L * (‖p₂ - p₁‖ ^ 2 / a) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), mul_div_assoc', div_eq_inv_mul,
      mul_comm L]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ha.le)
  have hr₀ : ‖b⁻¹ • (F p₀ - F p₁ - Λ (p₀ - p₁))‖ ≤ L * (‖p₁ - p₀‖ ^ 2 / b) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le), mul_div_assoc', div_eq_inv_mul,
      mul_comm L, norm_sub_rev p₁]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hb.le)
  rw [hdec]
  calc _ ≤ ‖Λ (a⁻¹ • (p₂ - p₁) - b⁻¹ • (p₁ - p₀))‖ + ‖a⁻¹ • (F p₂ - F p₁ - Λ (p₂ - p₁))‖ +
        ‖b⁻¹ • (F p₀ - F p₁ - Λ (p₀ - p₁))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

/-- **Taylor estimate for the slopes of the forcing** (proof of Theorem 6.7). There is
`L ≥ 0`, which bounds the first and second derivatives of `f` on `Q × [0, T]` by (Reg), such
that on every mesh whose nodal values lie in `Q`, for `1 ≤ i < N`,
`|H_i - H_{i-1}| ≤ L |V_i - V_{i-1}| + L ∑_{j=i-1}^{i} h_j (1 + |V_j|)²`. Here
`V_j = (U_{j+1} - U_j)/h_j` and `H_j = (G_{j+1} - G_j)/h_j` with `G_j = f(U_j, t_j)`. -/
lemma exists_norm_slope_forcing_sub_le {f : E → ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hreg : RegHyp f Q T) :
    ∃ L, 0 ≤ L ∧ ∀ (m : Mesh T) (U : ℕ → E), (∀ n ≤ m.N, U n ∈ Q) → ∀ i, 1 ≤ i → i < m.N →
      ‖m.slope (nodalForcing m f U) i - m.slope (nodalForcing m f U) (i - 1)‖ ≤
        L * ‖m.slope U i - m.slope U (i - 1)‖ +
          L * (m.h (i - 1) * (1 + ‖m.slope U (i - 1)‖) ^ 2 + m.h i * (1 + ‖m.slope U i‖) ^ 2) := by
  obtain ⟨L, hL, hD1, -, hTay⟩ := regHyp_bounds hQ hreg
  refine ⟨L, hL, fun m U hUQ i hi1 hiN => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set F := Function.uncurry f with hF
  have hmem : ∀ j ≤ m.N, (U j, m.t j) ∈ Q ×ˢ Icc 0 T := fun j hj =>
    ⟨hUQ j hj, m.t_nonneg hj, m.t_le_T hj⟩
  have ha : 0 < m.h (k + 1) := m.h_pos hiN
  have hb : 0 < m.h k := m.h_pos (by omega)
  set p₀ : E × ℝ := (U k, m.t k)
  set p₁ : E × ℝ := (U (k + 1), m.t (k + 1))
  set p₂ : E × ℝ := (U (k + 2), m.t (k + 2))
  have h₀ : p₀ ∈ Q ×ˢ Icc 0 T := hmem k (by omega)
  have h₁ : p₁ ∈ Q ×ˢ Icc 0 T := hmem (k + 1) (by omega)
  have h₂ : p₂ ∈ Q ×ˢ Icc 0 T := hmem (k + 2) (by omega)
  have key := norm_divided_diff_sub_le (F := F) (fderiv ℝ F p₁) ha hb (hD1 p₁ h₁).2
    (hTay p₁ h₁ p₂ h₂) (hTay p₁ h₁ p₀ h₀)
  -- the slopes of `G` are the divided differences of `F` at the points `p_j`
  have hG : m.slope (nodalForcing m f U) (k + 1) - m.slope (nodalForcing m f U) k =
      (m.h (k + 1))⁻¹ • (F p₂ - F p₁) - (m.h k)⁻¹ • (F p₁ - F p₀) := rfl
  -- the time components cancel
  have hp : (m.h (k + 1))⁻¹ • (p₂ - p₁) - (m.h k)⁻¹ • (p₁ - p₀) =
      (m.slope U (k + 1) - m.slope U k, (0 : ℝ)) := by
    simp only [p₀, p₁, p₂, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Mesh.slope]
    congr 1
    simp only [Mesh.h] at ha hb ⊢
    field_simp
    ring
  have hpn : ‖(m.h (k + 1))⁻¹ • (p₂ - p₁) - (m.h k)⁻¹ • (p₁ - p₀)‖ =
      ‖m.slope U (k + 1) - m.slope U k‖ := by
    rw [hp, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  -- the squared increments
  have hinc : ∀ j, j < m.N → ‖((U (j + 1), m.t (j + 1)) : E × ℝ) - (U j, m.t j)‖ ^ 2 / m.h j ≤
      m.h j * (1 + ‖m.slope U j‖) ^ 2 := by
    intro j hj
    have hhj : 0 < m.h j := m.h_pos hj
    have hU : U (j + 1) - U j = m.h j • m.slope U j := by
      simp only [Mesh.slope, smul_smul, mul_inv_cancel₀ hhj.ne', one_smul]
    have hn : ‖((U (j + 1), m.t (j + 1)) : E × ℝ) - (U j, m.t j)‖ ≤
        m.h j * (1 + ‖m.slope U j‖) := by
      rw [Prod.mk_sub_mk]
      refine (norm_prod_le_norm_add_abs _ _).trans ?_
      rw [hU, norm_smul, Real.norm_of_nonneg hhj.le, show m.t (j + 1) - m.t j = m.h j from rfl,
        abs_of_pos hhj]
      linarith
    rw [div_le_iff₀ hhj]
    calc _ ≤ (m.h j * (1 + ‖m.slope U j‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = _ := by ring
  have hinc₂ : ‖p₂ - p₁‖ ^ 2 / m.h (k + 1) ≤ m.h (k + 1) * (1 + ‖m.slope U (k + 1)‖) ^ 2 :=
    hinc (k + 1) hiN
  have hinc₀ : ‖p₁ - p₀‖ ^ 2 / m.h k ≤ m.h k * (1 + ‖m.slope U k‖) ^ 2 := hinc k (by omega)
  rw [hG]
  refine key.trans ?_
  rw [hpn]
  have := mul_le_mul_of_nonneg_left (add_le_add hinc₂ hinc₀) hL
  linarith

/-! ### The jump of the forcing slopes -/

/-- From the weighted slope bound `t_{j+1}^{1-α} |V_j| ≤ C_V` and the weighted
second-difference bound `t_{k+1}^{2-α} |2(V_k - V_{k-1})/(h_{k-1} + h_k)| ≤ C_2`, the Taylor
estimate gives `|H_i - H_{i-1}| ≤ K (h_{i-1} + h_i) t_i^{α-2}` for `1 ≤ i < N`, with
`K = L max(C_2, 0)/2 + L (max(C_V, 0) + T^{1-α})² T^α`. -/
lemma norm_slope_sub_le_of_taylor (hα0 : 0 < α) (hα1 : α < 1) {m : Mesh T} {U G : ℕ → E}
    {L CV C₂ : ℝ} (hL : 0 ≤ L) (hCV : SlopeBound α m U CV) (hC₂ : SecondDiffBound α m U C₂) {i : ℕ}
    (hi1 : 1 ≤ i) (hiN : i < m.N)
    (hTay : ‖m.slope G i - m.slope G (i - 1)‖ ≤ L * ‖m.slope U i - m.slope U (i - 1)‖ +
      L * (m.h (i - 1) * (1 + ‖m.slope U (i - 1)‖) ^ 2 + m.h i * (1 + ‖m.slope U i‖) ^ 2)) :
    ‖m.slope G i - m.slope G (i - 1)‖ ≤
      (L * max C₂ 0 / 2 + L * (max CV 0 + T ^ (1 - α)) ^ 2 * T ^ α) * (m.h (i - 1) + m.h i) *
        m.t i ^ (α - 2) := by
  have hti : 0 < m.t i := by
    have := m.t_lt_t (show 0 < i by omega) hiN.le
    rwa [m.t_zero] at this
  have htiT : m.t i ≤ T := m.t_le_T hiN.le
  have hT0 : 0 < T := hti.trans_le htiT
  have hti1 : m.t i ≤ m.t (i + 1) := (m.lt_succ i hiN).le
  have hhi : 0 < m.h i := m.h_pos hiN
  have hhi1 : 0 < m.h (i - 1) := m.h_pos (by omega)
  set CV' := max CV 0 with hCV'
  set C₂' := max C₂ 0 with hC₂'
  have hCV0 : 0 ≤ CV' := le_max_right _ _
  have hC₂0 : 0 ≤ C₂' := le_max_right _ _
  -- the weighted bounds at `t_i`
  have hV : ∀ j, j < m.N → m.t i ≤ m.t (j + 1) → ‖m.slope U j‖ ≤ CV' * m.t i ^ (α - 1) := by
    intro j hj hij
    have htj : 0 < m.t (j + 1) := hti.trans_le hij
    have h1 : ‖m.slope U j‖ = m.t (j + 1) ^ (1 - α) * ‖m.slope U j‖ * m.t (j + 1) ^ (α - 1) := by
      rw [mul_comm (m.t (j + 1) ^ (1 - α)), mul_assoc, ← rpow_add htj,
        show 1 - α + (α - 1) = (0 : ℝ) by ring, rpow_zero, mul_one]
    rw [h1]
    exact mul_le_mul ((hCV j hj).trans (le_max_left _ _))
      (rpow_le_rpow_of_nonpos hti hij (by linarith)) (rpow_nonneg htj.le _) hCV0
  have hsd : ‖m.secondDiff U i‖ ≤ C₂' * m.t i ^ (α - 2) := by
    have hti1' : 0 < m.t (i + 1) := hti.trans_le hti1
    have h1 : ‖m.secondDiff U i‖ =
        m.t (i + 1) ^ (2 - α) * ‖m.secondDiff U i‖ * m.t (i + 1) ^ (α - 2) := by
      rw [mul_comm (m.t (i + 1) ^ (2 - α)), mul_assoc, ← rpow_add hti1',
        show 2 - α + (α - 2) = (0 : ℝ) by ring, rpow_zero, mul_one]
    rw [h1]
    exact mul_le_mul ((hC₂ i hi1 hiN).trans (le_max_left _ _))
      (rpow_le_rpow_of_nonpos hti hti1 (by linarith)) (rpow_nonneg hti1'.le _) hC₂0
  -- `V_i - V_{i-1} = ((h_{i-1} + h_i)/2) • secondDiff`
  have hdV : ‖m.slope U i - m.slope U (i - 1)‖ =
      (m.h (i - 1) + m.h i) / 2 * ‖m.secondDiff U i‖ := by
    have e : m.slope U i - m.slope U (i - 1) =
        ((m.h (i - 1) + m.h i) / 2) • m.secondDiff U i := by
      rw [Mesh.secondDiff, smul_smul, div_mul_div_comm, mul_comm (m.h (i - 1) + m.h i) 2,
        div_self (by positivity), one_smul]
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  -- `(1 + |V_j|)² ≤ (C_V + T^{1-α})² T^α t_i^{α-2}`
  have hone : 1 ≤ T ^ (1 - α) * m.t i ^ (α - 1) := by
    have e : m.t i ^ (1 - α) * m.t i ^ (α - 1) = 1 := by
      rw [← rpow_add hti, show 1 - α + (α - 1) = (0 : ℝ) by ring, rpow_zero]
    calc (1 : ℝ) = m.t i ^ (1 - α) * m.t i ^ (α - 1) := e.symm
      _ ≤ T ^ (1 - α) * m.t i ^ (α - 1) :=
        mul_le_mul_of_nonneg_right (rpow_le_rpow hti.le htiT (by linarith))
          (rpow_nonneg hti.le _)
  have hsq : (m.t i ^ (α - 1)) ^ 2 ≤ T ^ α * m.t i ^ (α - 2) := by
    have e : (m.t i ^ (α - 1)) ^ 2 = m.t i ^ α * m.t i ^ (α - 2) := by
      rw [sq, ← rpow_add hti, ← rpow_add hti]; ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow hti.le htiT hα0.le)
      (rpow_nonneg hti.le _)
  have hP : ∀ j, j < m.N → m.t i ≤ m.t (j + 1) →
      (1 + ‖m.slope U j‖) ^ 2 ≤ (CV' + T ^ (1 - α)) ^ 2 * T ^ α * m.t i ^ (α - 2) := by
    intro j hj hij
    have h1 : 1 + ‖m.slope U j‖ ≤ (CV' + T ^ (1 - α)) * m.t i ^ (α - 1) := by
      have := hV j hj hij
      linarith
    calc (1 + ‖m.slope U j‖) ^ 2 ≤ ((CV' + T ^ (1 - α)) * m.t i ^ (α - 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = (CV' + T ^ (1 - α)) ^ 2 * (m.t i ^ (α - 1)) ^ 2 := by ring
      _ ≤ (CV' + T ^ (1 - α)) ^ 2 * (T ^ α * m.t i ^ (α - 2)) :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = _ := by ring
  have hP1 := hP (i - 1) (by omega) (by rw [Nat.sub_add_cancel hi1])
  have hP2 := hP i hiN hti1
  refine hTay.trans ?_
  rw [hdV]
  calc L * ((m.h (i - 1) + m.h i) / 2 * ‖m.secondDiff U i‖) +
        L * (m.h (i - 1) * (1 + ‖m.slope U (i - 1)‖) ^ 2 + m.h i * (1 + ‖m.slope U i‖) ^ 2)
      ≤ L * ((m.h (i - 1) + m.h i) / 2 * (C₂' * m.t i ^ (α - 2))) +
        L * (m.h (i - 1) * ((CV' + T ^ (1 - α)) ^ 2 * T ^ α * m.t i ^ (α - 2)) +
          m.h i * ((CV' + T ^ (1 - α)) ^ 2 * T ^ α * m.t i ^ (α - 2))) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsd (by positivity)) hL
        · exact mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hP1 hhi1.le) (mul_le_mul_of_nonneg_left hP2 hhi.le)) hL
    _ = _ := by ring

/-- With `h_{i-1} ≤ R h_i`, a bound `|H_i - H_{i-1}| ≤ K (h_{i-1} + h_i) t_i^{α-2}` gives
`h_i^{1-α} |H_i - H_{i-1}| ≤ K (R + 1) (h_i/t_i)^{2-α}`. -/
lemma step_rpow_mul_le_of_le {m : Mesh T} {J K R : ℝ} (hK : 0 ≤ K) {i : ℕ}
    (hi1 : 1 ≤ i) (hiN : i < m.N) (hR : m.h (i - 1) ≤ R * m.h i)
    (hJ : J ≤ K * (m.h (i - 1) + m.h i) * m.t i ^ (α - 2)) :
    m.h i ^ (1 - α) * J ≤ K * (R + 1) * (m.h i / m.t i) ^ (2 - α) := by
  have hti : 0 < m.t i := by
    have := m.t_lt_t (show 0 < i by omega) hiN.le
    rwa [m.t_zero] at this
  have hhi : 0 < m.h i := m.h_pos hiN
  have hhα : 0 ≤ m.h i ^ (1 - α) := rpow_nonneg hhi.le _
  have hA : 0 ≤ m.t i ^ (α - 2) := rpow_nonneg hti.le _
  have e : (m.h i / m.t i) ^ (2 - α) = m.h i ^ (1 - α) * m.h i * m.t i ^ (α - 2) := by
    rw [div_rpow hhi.le hti.le, ← rpow_add_one hhi.ne', show 1 - α + 1 = 2 - α by ring,
      show α - 2 = -(2 - α) by ring, rpow_neg hti.le, div_eq_mul_inv]
  rw [e]
  calc m.h i ^ (1 - α) * J ≤ m.h i ^ (1 - α) * (K * (m.h (i - 1) + m.h i) * m.t i ^ (α - 2)) :=
        mul_le_mul_of_nonneg_left hJ hhα
    _ ≤ m.h i ^ (1 - α) * (K * ((R + 1) * m.h i) * m.t i ^ (α - 2)) := by
        apply mul_le_mul_of_nonneg_left _ hhα
        apply mul_le_mul_of_nonneg_right _ hA
        apply mul_le_mul_of_nonneg_left _ hK
        linarith
    _ = _ := by ring

/-! ### The meshes `t_j = φ(jT/N)` -/

/-- On the meshes `t_j = φ(jT/N)` of Theorem 6.7, `h_i ≤ K t_i` for `1 ≤ i < N`, with
`K = C 2^{r-1}/(c/2^r)` independent of `N` and `i`. -/
lemma step_le_mul_node_of_phiData {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}
    (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (m : Mesh T)
    (hm : ∀ j ≤ m.N, m.t j = φ (j * (T / m.N))) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i < m.N) :
    m.h i ≤ C * 2 ^ (r - 1) / (c / 2 ^ r) * m.t i := by
  have hr := hP.r_ge
  have hNpos : 0 < m.N := by omega
  set τ : ℝ := T / m.N with hτdef
  have hτ : 0 < τ := div_pos hP.T_pos (Nat.cast_pos.mpr hNpos)
  have hNτ : (m.N : ℝ) * τ = T := by rw [hτdef]; field_simp
  have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hiN' : (i : ℝ) + 1 ≤ m.N := by exact_mod_cast hiN
  set x : ℝ := (i : ℝ) * τ with hxdef
  have hx : 0 < x := by positivity
  have hxτ : τ ≤ x := by rw [hxdef]; nlinarith
  have hxT : x ≤ T := by
    have := (mul_le_mul_of_nonneg_right hiN' hτ.le).trans_eq hNτ
    rw [hxdef]; nlinarith
  -- the step
  have hh : m.h i ≤ C * (((i : ℝ) + 1) * τ) ^ (r - 1) * τ := hP.mesh_step_le m hm hiN
  have h2x : ((i : ℝ) + 1) * τ ≤ 2 * x := by rw [hxdef]; nlinarith
  have hpow : (((i : ℝ) + 1) * τ) ^ (r - 1) ≤ 2 ^ (r - 1) * x ^ (r - 1) := by
    rw [← mul_rpow (by norm_num) hx.le]
    exact rpow_le_rpow (by positivity) h2x (by linarith)
  -- the node
  have hti : c / 2 ^ r * x ^ r ≤ m.t i := by
    rw [hm i hiN.le]
    exact hP.lower_pow hx.le hxT
  have hxr : x ^ (r - 1) * τ ≤ x ^ r := by
    calc x ^ (r - 1) * τ ≤ x ^ (r - 1) * x := mul_le_mul_of_nonneg_left hxτ (rpow_nonneg hx.le _)
      _ = x ^ r := by rw [← rpow_add_one hx.ne', sub_add_cancel]
  have hcr : 0 < c / 2 ^ r := div_pos hP.c_pos (by positivity)
  have hK : 0 ≤ C * 2 ^ (r - 1) / (c / 2 ^ r) :=
    div_nonneg (mul_nonneg hP.C_pos.le (by positivity)) hcr.le
  calc m.h i ≤ C * (2 ^ (r - 1) * x ^ (r - 1)) * τ := by
        refine hh.trans (mul_le_mul_of_nonneg_right ?_ hτ.le)
        exact mul_le_mul_of_nonneg_left hpow hP.C_pos.le
    _ = C * 2 ^ (r - 1) / (c / 2 ^ r) * (c / 2 ^ r * (x ^ (r - 1) * τ)) := by
        have hc0 : c ≠ 0 := hP.c_pos.ne'
        field_simp
    _ ≤ C * 2 ^ (r - 1) / (c / 2 ^ r) * (c / 2 ^ r * x ^ r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxr hcr.le) hK
    _ ≤ _ := mul_le_mul_of_nonneg_left hti hK

/-! ### Theorem 6.7: the jump of the forcing slopes -/

-- The proof does not use `hu` and `huQ` except to call `ab1_smooth_mesh_second_differences`,
-- whose hypotheses are copied here.
/-- **Theorem 6.7**, bound on the jump of the forcing slopes. Under the hypotheses of
Theorem 6.7, (Reg) and the meshes `t_j = φ(jT/N)` of (6.7), let `U_i` be the AB1 values,
`G_i = f(U_i, t_i)` and `H_i = (G_{i+1} - G_i)/h_i`. With constants independent of the mesh,
for each `1 ≤ i < N`:

1. `|H_i - H_{i-1}| ≤ C (h_{i-1} + h_i) t_i^{α-2}`;
2. `h_i^{1-α} |H_i - H_{i-1}| ≤ C (h_i/t_i)^{2-α}`;
3. `h_i^{1-α} |H_i - H_{i-1}| ≤ C`.

These bounds concern only the AB1 values and do not need (Sol_1). -/
theorem ab1_smooth_mesh_slope_jump [FiniteDimensional ℝ E] {φ : ℝ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hφ : SmoothMeshMap T φ) {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E}
    (hQ : Convex ℝ Q) (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T)
    (hu : IsVolterraSolution α T f u0 u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
    (hms : ∀ ℓ, ∀ j ≤ (ms ℓ).N, (ms ℓ).t j = φ (j * (T / (ms ℓ).N)))
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, ab1Seq α (ms ℓ).t f u0 n ∈ Q) :
    (∃ C, ∀ ℓ, ∀ i, 1 ≤ i → i < (ms ℓ).N →
      ‖(ms ℓ).slope (nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0)) i -
          (ms ℓ).slope (nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0)) (i - 1)‖ ≤
        C * ((ms ℓ).h (i - 1) + (ms ℓ).h i) * (ms ℓ).t i ^ (α - 2)) ∧
    (∃ C, ∀ ℓ, ∀ i, 1 ≤ i → i < (ms ℓ).N →
      (ms ℓ).h i ^ (1 - α) *
          ‖(ms ℓ).slope (nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0)) i -
            (ms ℓ).slope (nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0)) (i - 1)‖ ≤
        C * ((ms ℓ).h i / (ms ℓ).t i) ^ (2 - α)) ∧
    (∃ C, ∀ ℓ, ∀ i, 1 ≤ i → i < (ms ℓ).N →
      (ms ℓ).h i ^ (1 - α) *
          ‖(ms ℓ).slope (nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0)) i -
            (ms ℓ).slope (nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0)) (i - 1)‖ ≤ C) := by
  rcases le_or_gt T 0 with hT | hT
  · -- no mesh has a cell
    have hN : ∀ ℓ, (ms ℓ).N = 0 := fun ℓ => by
      by_contra h
      have := (ms ℓ).t_lt_t (show 0 < (ms ℓ).N by omega) le_rfl
      rw [(ms ℓ).t_zero, (ms ℓ).t_last] at this
      linarith
    exact ⟨⟨0, fun ℓ i _ hiN => absurd hiN (by rw [hN ℓ]; omega)⟩,
      ⟨0, fun ℓ i _ hiN => absurd hiN (by rw [hN ℓ]; omega)⟩,
      ⟨0, fun ℓ i _ hiN => absurd hiN (by rw [hN ℓ]; omega)⟩⟩
  obtain ⟨r, c, Cφ, hP⟩ := hφ.exists_phiData hT
  -- the step condition (6.6) of Theorem 6.5 holds on these meshes
  set R : ℝ := max 1 (Cφ / c) with hRdef
  have hR0 : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  have hstep : ∀ ℓ, ∀ i, i + 1 < (ms ℓ).N → (ms ℓ).h i ≤ R * (ms ℓ).h (i + 1) :=
    fun ℓ i hi => hP.mesh_step_ratio (ms ℓ) (hms ℓ) hi
  -- the weighted slope bound of Theorem 6.5, which needs only the Lipschitz bound from (Reg)
  obtain ⟨L₁, hL₁, hlip₁⟩ := hreg.exists_lipschitz hQ
  obtain ⟨CV, hCV'⟩ := ab1_slope_bound_uniform (f := f) (u0 := u0) hα0 hα1 hR0 hL₁ hlip₁
  have hCV : ∀ ℓ, SlopeBound α (ms ℓ) (ab1Seq α (ms ℓ).t f u0) CV :=
    fun ℓ => hCV' (ms ℓ) (hstep ℓ) (hUQ ℓ)
  -- the weighted second-difference bound of Theorem 6.7
  obtain ⟨C₂, hC₂⟩ := ab1_smooth_mesh_second_differences hα0 hα1 hφ hQ hQb hreg hu huQ hms hUQ
  -- the Taylor estimate
  obtain ⟨L, hL, hTay⟩ := exists_norm_slope_forcing_sub_le hQ hreg
  set K : ℝ := L * max C₂ 0 / 2 + L * (max CV 0 + T ^ (1 - α)) ^ 2 * T ^ α with hKdef
  have hK : 0 ≤ K := by
    have h1 : 0 ≤ max C₂ 0 := le_max_right _ _
    positivity
  -- Part 1
  have part1 : ∀ ℓ, ∀ i, 1 ≤ i → i < (ms ℓ).N →
      ‖(ms ℓ).slope (nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0)) i -
          (ms ℓ).slope (nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0)) (i - 1)‖ ≤
        K * ((ms ℓ).h (i - 1) + (ms ℓ).h i) * (ms ℓ).t i ^ (α - 2) :=
    fun ℓ i hi1 hiN => norm_slope_sub_le_of_taylor hα0 hα1 hL (hCV ℓ) (hC₂ ℓ) hi1 hiN
      (hTay (ms ℓ) _ (hUQ ℓ) i hi1 hiN)
  -- Part 2, from the step ratio `h_{i-1} ≤ R h_i`
  have part2 : ∀ ℓ, ∀ i, 1 ≤ i → i < (ms ℓ).N →
      (ms ℓ).h i ^ (1 - α) *
          ‖(ms ℓ).slope (nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0)) i -
            (ms ℓ).slope (nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0)) (i - 1)‖ ≤
        K * (R + 1) * ((ms ℓ).h i / (ms ℓ).t i) ^ (2 - α) := by
    intro ℓ i hi1 hiN
    have hRi : (ms ℓ).h (i - 1) ≤ R * (ms ℓ).h i := by
      have := hstep ℓ (i - 1) (by omega)
      rwa [Nat.sub_add_cancel hi1] at this
    exact step_rpow_mul_le_of_le hK hi1 hiN hRi (part1 ℓ i hi1 hiN)
  refine ⟨⟨K, part1⟩, ⟨K * (R + 1), part2⟩, ?_⟩
  -- Part 3: `h_i/t_i` is bounded on these meshes
  set Kφ : ℝ := Cφ * 2 ^ (r - 1) / (c / 2 ^ r) with hKφ
  refine ⟨K * (R + 1) * Kφ ^ (2 - α), fun ℓ i hi1 hiN => (part2 ℓ i hi1 hiN).trans ?_⟩
  have hti : 0 < (ms ℓ).t i := by
    have := (ms ℓ).t_lt_t (show 0 < i by omega) hiN.le
    rwa [(ms ℓ).t_zero] at this
  have hhi : 0 < (ms ℓ).h i := (ms ℓ).h_pos hiN
  have hratio : (ms ℓ).h i / (ms ℓ).t i ≤ Kφ := by
    rw [div_le_iff₀ hti]
    exact step_le_mul_node_of_phiData hP (ms ℓ) (hms ℓ) hi1 hiN
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (by linarith))
  exact rpow_le_rpow (div_nonneg hhi.le hti.le) hratio (by linarith)

/-! ### Theorem 6.7: the Hölder estimate -/

/-- **Theorem 6.7**, Hölder estimate on the preceding cell. Assume (Reg) and (Sol_1), and let
the meshes be `t_j = φ(jT/N)` for a mesh map `φ` satisfying (6.7). Let `g(t) = f(u(t), t)`,
let `U_i` be the AB1 values, `G_i = f(U_i, t_i)`, `H_i = (G_{i+1} - G_i)/h_i`, and let `E_h`
be a bound as in `ForcingDerivativeBound`. Then:

1. for each mesh, each `1 ≤ i < N` and `t_i ≤ r ≤ s ≤ t_{i+1}`,
   `|g(s) - g(r)| ≤ ((h_i/h_{i-1})^{1-α} |G_i - G_{i-1}|/h_{i-1}^α + h_i^{1-α} |H_i - H_{i-1}|
   + E_h/α) (s - r)^α`, which is the bound on `[g]_{C^α(I_i)}`;
2. `h_i^{1-α} |H_i - H_{i-1}| ≤ C (h_i/t_i)^{2-α}` for `1 ≤ i < N`, with `C` independent of
   the mesh;
3. both remainder terms are bounded independently of the mesh and of `i`: the term
   `h_i^{1-α} |H_i - H_{i-1}|`, and `E_h`, which can be chosen independent of the mesh. -/
theorem ab1_smooth_mesh_holder [FiniteDimensional ℝ E] {φ : ℝ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hφ : SmoothMeshMap T φ) {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E}
    (hQ : Convex ℝ Q) (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T)
    (hu : IsVolterraSolution α T f u0 u) (hsol : SolutionRegularity 1 α T u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
    (hms : ∀ ℓ, ∀ j ≤ (ms ℓ).N, (ms ℓ).t j = φ (j * (T / (ms ℓ).N)))
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, ab1Seq α (ms ℓ).t f u0 n ∈ Q) :
    (∀ ℓ Eh, ForcingDerivativeBound α (ms ℓ) f u (ab1Seq α (ms ℓ).t f u0) Eh →
      ∀ i, 1 ≤ i → i < (ms ℓ).N →
        ∀ r ∈ Icc ((ms ℓ).t i) ((ms ℓ).t (i + 1)), ∀ s ∈ Icc ((ms ℓ).t i) ((ms ℓ).t (i + 1)),
          r ≤ s → ‖f (u s) s - f (u r) r‖ ≤
            (((ms ℓ).h i / (ms ℓ).h (i - 1)) ^ (1 - α) *
                (‖nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0) i -
                    nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0) (i - 1)‖ /
                  (ms ℓ).h (i - 1) ^ α) +
              (ms ℓ).h i ^ (1 - α) *
                ‖(ms ℓ).slope (nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0)) i -
                  (ms ℓ).slope (nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0)) (i - 1)‖ +
              Eh / α) * (s - r) ^ α) ∧
    (∃ C, ∀ ℓ, ∀ i, 1 ≤ i → i < (ms ℓ).N →
      (ms ℓ).h i ^ (1 - α) *
          ‖(ms ℓ).slope (nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0)) i -
            (ms ℓ).slope (nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0)) (i - 1)‖ ≤
        C * ((ms ℓ).h i / (ms ℓ).t i) ^ (2 - α)) ∧
    (∃ C, ∀ ℓ, ∀ i, 1 ≤ i → i < (ms ℓ).N →
      (ms ℓ).h i ^ (1 - α) *
          ‖(ms ℓ).slope (nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0)) i -
            (ms ℓ).slope (nodalForcing (ms ℓ) f (ab1Seq α (ms ℓ).t f u0)) (i - 1)‖ ≤ C) ∧
    (∃ C, ∀ ℓ, ForcingDerivativeBound α (ms ℓ) f u (ab1Seq α (ms ℓ).t f u0) C) := by
  -- a mesh with a cell has `T > 0`
  have hTpos : ∀ ℓ, 0 < (ms ℓ).N → 0 < T := fun ℓ hN => by
    have := (ms ℓ).t_lt_t hN le_rfl
    rwa [(ms ℓ).t_zero, (ms ℓ).t_last] at this
  -- Parts 2 and 3 for the jump term
  obtain ⟨-, hjump, hjump'⟩ :=
    ab1_smooth_mesh_slope_jump hα0 hα1 hφ hQ hQb hreg hu huQ hms hUQ
  refine ⟨?_, hjump, hjump', ?_⟩
  · -- Part 1: the same-cell estimate (6.4) with `H_i = H_{i-1} + (H_i - H_{i-1})`
    intro ℓ Eh hE i hi1 hiN
    have hT := hTpos ℓ (by omega)
    -- (Sol_1) and the chain rule make `g` differentiable on `(0, T)`
    obtain ⟨-, -, Cu, Cg, -, -, -, hg⟩ := solution_deriv_facts hα1 hT hQ hreg hsol huQ
    refine holder_previous_cell hα0 hα1.le (ms ℓ) hE hi1 hiN
      (hu.2.1.mono (Icc_subset_Icc ((ms ℓ).t_nonneg (by omega)) ((ms ℓ).t_le_T hiN))) ?_
    intro s hs
    have hs0 : 0 < s := ((ms ℓ).t_nonneg (by omega)).trans_lt hs.1
    have hsT : s < T := hs.2.trans_le ((ms ℓ).t_le_T hiN)
    exact (hg s ⟨hs0, hsT⟩).1.differentiableAt
  · -- Part 3 for `E_h`: Theorem 6.5, since the step condition (6.6) holds on these meshes
    rcases le_or_gt T 0 with hT | hT
    · exact ⟨0, fun ℓ i hi => absurd (hTpos ℓ (by omega)) (not_lt.mpr hT)⟩
    obtain ⟨r, c, Cφ, hP⟩ := hφ.exists_phiData hT
    exact (ab1_nonuniform_derivatives hα0 hα1 (le_max_left 1 (Cφ / c)) hQ hQb hreg hu hsol huQ
      (fun ℓ i hi => hP.mesh_step_ratio (ms ℓ) (hms ℓ) hi) hUQ).2.1

end CaputoDiffEq.SmoothMeshHolder
