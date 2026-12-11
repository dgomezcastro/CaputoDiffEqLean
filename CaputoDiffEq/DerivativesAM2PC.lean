import CaputoDiffEq.Derivatives

/-!
# Derivatives of AM2 and of the predictor–corrector (Theorems 6.9 and 6.10)

* `am2_derivatives` proves Theorem 6.9. The AM2 values are the quadrature values
  `u₀ + (K_α * I_h G)(t_i)` (`IsAM2Solution.eq_am2Quad`), whose slopes are averages of
  `K_α G₀ + K_α * H_h` (`Mesh.slope_am2Quad_eq_average`). This gives the weighted slope
  bound, equicontinuity of the slopes and, with `away_from_zero_of_equicontinuous`, their
  convergence; the second-difference bound splits the convolution at a node before
  `t_{k-1}`.
* `pc_derivatives` proves Theorem 6.10 from the same estimates, with the predictor entering
  through the endpoint weight. Its last part, the second-difference bound on smooth meshes,
  is `pc_secondDiffBound_smooth`: the quadrature part is bounded as for AM2, and the
  endpoint part `a_n e_n` with a discrete product rule in the mesh variable.

Nodal convergence uses Theorem 5.3 applied to a Lipschitz extension of `f(·, s)`.

The regularity of the exact solution enters as the hypothesis `SolutionRegularity 1 α T u`,
which is (Sol_1) of the manuscript. Under (Reg), Theorem 2.2 (the axiom `regularity`)
provides it, but no proof here uses that axiom: Theorems 6.9 and 6.10 assume (Reg) and
(Sol_1). The bounds on the second divided differences (`am2_secondDiffBound` and
`pc_secondDiffBound_smooth`) need only (Reg).
-/

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

/-! ### The kernel `K_{α+2}` -/

/-- `K_{α+2}(t) = t^{α+1}/Γ(α+2)`, the integral of `K_{α+1}` over `[0, t]`. -/
noncomputable def kernelIntTwo (α t : ℝ) : ℝ := t ^ (α + 1) / Gamma (α + 2)

lemma kernelIntTwo_zero (hα : 0 < α) : kernelIntTwo α 0 = 0 := by
  simp [kernelIntTwo, zero_rpow (by linarith : α + 1 ≠ 0)]

lemma continuous_kernelIntTwo (hα : 0 < α) : Continuous (kernelIntTwo α) :=
  (continuous_rpow_const (by linarith : (0:ℝ) ≤ α + 1)).div_const _

lemma continuous_kernelInt (hα : 0 < α) : Continuous (kernelInt α) :=
  (continuous_rpow_const hα.le).div_const _

lemma hasDerivAt_kernelIntTwo (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (kernelIntTwo α) (kernelInt α t) t := by
  have h := (hasDerivAt_rpow_const (p := α + 1) (Or.inl ht.ne')).div_const (Gamma (α + 2))
  have hfun : kernelIntTwo α = fun x => x ^ (α + 1) / Gamma (α + 2) := rfl
  rw [hfun]
  convert h using 1
  rw [kernelInt, show α + 2 = (α + 1) + 1 by ring, Gamma_add_one (by linarith : α + 1 ≠ 0),
    add_sub_cancel_right]
  have := (Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne'
  have : α + 1 ≠ 0 := by linarith
  field_simp

lemma hasDerivAt_kernelIntTwo_sub (hα : 0 < α) {c τ : ℝ} (h : c < τ) :
    HasDerivAt (fun y => kernelIntTwo α (y - c)) (kernelInt α (τ - c)) τ := by
  exact (hasDerivAt_kernelIntTwo hα (sub_pos.mpr h)).comp_sub_const τ c

lemma kernel_antitone (hα0 : 0 < α) (hα1 : α < 1) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    kernel α y ≤ kernel α x :=
  div_le_div_of_nonneg_right (rpow_le_rpow_of_nonpos hx hxy (by linarith))
    (Gamma_pos_of_pos hα0).le

lemma intervalIntegrable_kernel_self_am2 (hα : 0 < α) (a b : ℝ) :
    IntervalIntegrable (fun τ => kernel α τ) volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).div_const (Gamma α)

/-- `∫_a^b K_α = K_{α+1}(b) - K_{α+1}(a)` for `0 ≤ a ≤ b`. -/
lemma integral_kernel_self (hα : 0 < α) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ τ in a..b, kernel α τ = kernelInt α b - kernelInt α a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (continuous_kernelInt hα).continuousOn
  · intro τ hτ
    exact hasDerivAt_kernelInt hα (ha.trans_lt hτ.1)
  · exact intervalIntegrable_kernel_self_am2 hα a b

/-- `∫_a^b (s - a) K_α(c - s) ds = K_{α+2}(c - a) - K_{α+2}(c - b) - (b - a) K_{α+1}(c - b)`
for `a ≤ b ≤ c`. -/
lemma integral_sub_mul_kernel (hα : 0 < α) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ s in a..b, (s - a) * kernel α (c - s) =
      kernelIntTwo α (c - a) - kernelIntTwo α (c - b) - (b - a) * kernelInt α (c - b) := by
  have hF : ∀ s ∈ Ioo a b, HasDerivAt
      (fun s => -((s - a) * kernelInt α (c - s)) - kernelIntTwo α (c - s))
      ((s - a) * kernel α (c - s)) s := by
    intro s hs
    have hcs : 0 < c - s := by linarith [hs.2]
    have h1 : HasDerivAt (fun s => kernelInt α (c - s)) (kernel α (c - s) * (-1)) s :=
      (hasDerivAt_kernelInt hα hcs).comp s ((hasDerivAt_id s).const_sub c)
    have h2 : HasDerivAt (fun s => kernelIntTwo α (c - s)) (kernelInt α (c - s) * (-1)) s :=
      (hasDerivAt_kernelIntTwo hα hcs).comp s ((hasDerivAt_id s).const_sub c)
    have h3 := (((hasDerivAt_id' s).sub_const a).fun_mul h1).fun_neg.fun_sub h2
    convert h3 using 1
    ring
  have hK1 := continuous_kernelInt hα
  have hK2 := continuous_kernelIntTwo hα
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (by fun_prop) hF]
  · ring
  · exact (intervalIntegrable_kernel hα c a b).continuousOn_mul
      ((continuous_id.sub continuous_const).continuousOn)

/-- The AM2 weight of the right node, in closed form:
`h_i C_{k,i+1} = K_{α+2}(t_k - t_i) - K_{α+2}(t_k - t_{i+1}) - h_i K_{α+1}(t_k - t_{i+1})`. -/
lemma Mesh.h_mul_am2Right (m : Mesh T) (hα : 0 < α) {i k : ℕ} (hik : i < k) (hk : k ≤ m.N) :
    m.h i * am2Right α m.t k i =
      kernelIntTwo α (m.t k - m.t i) - kernelIntTwo α (m.t k - m.t (i + 1)) -
        m.h i * kernelInt α (m.t k - m.t (i + 1)) := by
  have hh : 0 < m.h i := m.h_pos (by omega)
  have hle : m.t (i + 1) ≤ m.t k := m.t_le_t hik hk
  rw [am2Right, ← intervalIntegral.integral_const_mul]
  have hcongr : ∫ s in m.t i..m.t (i + 1),
      m.h i * ((s - m.t i) / (m.t (i + 1) - m.t i) * kernel α (m.t k - s)) =
      ∫ s in m.t i..m.t (i + 1), (s - m.t i) * kernel α (m.t k - s) := by
    apply intervalIntegral.integral_congr
    intro s _
    have hh' : m.t (i + 1) - m.t i ≠ 0 := hh.ne'
    simp only [Mesh.h]
    field_simp
  rw [hcongr, integral_sub_mul_kernel hα (m.lt_succ i (by omega)).le hle]
  rfl

/-! ### The AM2 quadrature and its slopes -/

/-- Abel summation: `∑_{i<k} (a_i - a_{i+1}) G_i = a_0 G_0 - a_k G_k + ∑_{j<k} a_{j+1} (G_{j+1} - G_j)`. -/
lemma sum_range_sub_smul_eq_abel {F : Type*} [AddCommGroup F] [Module ℝ F] (a : ℕ → ℝ)
    (G : ℕ → F) (k : ℕ) :
    ∑ i ∈ range k, (a i - a (i + 1)) • G i =
      a 0 • G 0 - a k • G k + ∑ j ∈ range k, a (j + 1) • (G (j + 1) - G j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [sub_smul, smul_sub]
    abel

/-- The AM2 quadrature `∑_{i ≤ k} A^{AM2}_{k,i} G_i` of nodal data `G`. -/
noncomputable def am2Quad (α : ℝ) (t : ℕ → ℝ) (G : ℕ → E) (k : ℕ) : E :=
  ∑ i ∈ range (k + 1), am2Weight α t k i • G i

lemma am2Quad_eq_sum_left_right (t : ℕ → ℝ) (G : ℕ → E) (k : ℕ) :
    am2Quad α t G k = ∑ i ∈ range k, (am2Left α t k i • G i + am2Right α t k i • G (i + 1)) := by
  have hsplit : ∀ i ∈ range (k + 1), am2Weight α t k i • G i =
      (if i < k then am2Left α t k i else 0) • G i +
        (if 0 < i then am2Right α t k (i - 1) else 0) • G i := fun i _ => by
    rw [am2Weight, add_smul]
  have hL : ∑ i ∈ range (k + 1), (if i < k then am2Left α t k i else 0) • G i =
      ∑ i ∈ range k, am2Left α t k i • G i := by
    rw [Finset.sum_range_succ]
    simp only [lt_irrefl, ite_false, zero_smul, add_zero]
    exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])
  have hR : ∑ i ∈ range (k + 1), (if 0 < i then am2Right α t k (i - 1) else 0) • G i =
      ∑ i ∈ range k, am2Right α t k i • G (i + 1) := by
    rw [Finset.sum_range_succ']
    simp only [lt_irrefl, ite_false, zero_smul, add_zero]
    exact Finset.sum_congr rfl (fun i _ => by simp)
  rw [am2Quad, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hL, hR,
    ← Finset.sum_add_distrib]

/-- The AM2 quadrature as `K_{α+1}(t_k) G_0` plus the slopes `H_j` of `G` weighted by
`K_{α+2}(t_k - t_j) - K_{α+2}(t_k - t_{j+1})`. -/
theorem Mesh.am2Quad_eq (m : Mesh T) (hα : 0 < α) (G : ℕ → E) {k : ℕ} (hk : k ≤ m.N) :
    am2Quad α m.t G k = kernelInt α (m.t k) • G 0 +
      ∑ j ∈ range k, (kernelIntTwo α (m.t k - m.t j) - kernelIntTwo α (m.t k - m.t (j + 1))) •
        m.slope G j := by
  rw [am2Quad_eq_sum_left_right]
  have h1 : ∀ i ∈ range k, am2Left α m.t k i • G i + am2Right α m.t k i • G (i + 1) =
      ab1Weight α m.t k i • G i + am2Right α m.t k i • (G (i + 1) - G i) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := m.am2Left_add_am2Right hα (show i < m.N by omega) k
    rw [← this, add_smul, smul_sub]
    abel
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have habel := sum_range_sub_smul_eq_abel (fun i => kernelInt α (m.t k - m.t i)) G k
  have h2 : ∑ i ∈ range k, ab1Weight α m.t k i • G i = kernelInt α (m.t k) • G 0 +
      ∑ j ∈ range k, kernelInt α (m.t k - m.t (j + 1)) • (G (j + 1) - G j) := by
    have e1 : ∑ i ∈ range k, ab1Weight α m.t k i • G i =
        ∑ i ∈ range k, (kernelInt α (m.t k - m.t i) - kernelInt α (m.t k - m.t (i + 1))) • G i :=
      rfl
    rw [e1, habel, m.t_zero, sub_zero, sub_self, kernelInt_zero hα, zero_smul, sub_zero]
  rw [h2, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hh := m.h_pos (show j < m.N by omega)
  have hC := m.h_mul_am2Right hα hj' hk
  have hG : G (j + 1) - G j = m.h j • m.slope G j := by
    simp only [Mesh.slope, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  rw [← add_smul, hG, smul_smul]
  congr 1
  linear_combination hC

/-- On `[t_i, t_{i+1}]`, the convolution of `K_α` with the piecewise constant function equal to
`H_j` on cell `j`. -/
noncomputable def cellConv {F : Type*} [AddCommGroup F] [Module ℝ F] (α : ℝ) (t : ℕ → ℝ)
    (H : ℕ → F) (i : ℕ) (τ : ℝ) : F :=
  ∑ j ∈ range i, (kernelInt α (τ - t j) - kernelInt α (τ - t (j + 1))) • H j +
    kernelInt α (τ - t i) • H i

lemma continuous_cellConv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hα : 0 < α)
    (t : ℕ → ℝ) (H : ℕ → F) (i : ℕ) : Continuous (cellConv α t H i) := by
  have hK1 := continuous_kernelInt hα
  unfold cellConv
  fun_prop

/-- Fundamental theorem of calculus on cell `i`: the increment of the AM2 quadrature is the
integral of `K_α G_0 + (K_α * H_h)`. -/
theorem Mesh.am2Quad_succ_sub (m : Mesh T) [CompleteSpace E] (hα : 0 < α) (G : ℕ → E) {i : ℕ}
    (hi : i < m.N) :
    am2Quad α m.t G (i + 1) - am2Quad α m.t G i =
      ∫ τ in m.t i..m.t (i + 1), (kernel α τ • G 0 + cellConv α m.t (m.slope G) i τ) := by
  set F : ℝ → E := fun τ => kernelInt α τ • G 0 +
    (∑ j ∈ range i, (kernelIntTwo α (τ - m.t j) - kernelIntTwo α (τ - m.t (j + 1))) • m.slope G j +
      kernelIntTwo α (τ - m.t i) • m.slope G i) with hF
  have hti0 : 0 ≤ m.t i := m.t_nonneg (by omega)
  have hlt := m.lt_succ i hi
  have hFb : F (m.t (i + 1)) = am2Quad α m.t G (i + 1) := by
    rw [m.am2Quad_eq hα G hi, Finset.sum_range_succ, sub_self, kernelIntTwo_zero hα, sub_zero]
  have hFa : F (m.t i) = am2Quad α m.t G i := by
    rw [m.am2Quad_eq hα G hi.le]
    simp only [hF, sub_self, kernelIntTwo_zero hα, zero_smul, add_zero]
  rw [← hFb, ← hFa]
  symm
  have hK1 := continuous_kernelInt hα
  have hK2 := continuous_kernelIntTwo hα
  have hFc : Continuous F := by
    simp only [hF]
    apply Continuous.add (hK1.smul continuous_const)
    apply Continuous.add
    · exact continuous_finsetSum _ (fun j _ => ((hK2.comp (continuous_id.sub continuous_const)).sub
        (hK2.comp (continuous_id.sub continuous_const))).smul continuous_const)
    · exact (hK2.comp (continuous_id.sub continuous_const)).smul continuous_const
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hFc.continuousOn
  · intro τ hτ
    have hτ0 : 0 < τ := hti0.trans_lt hτ.1
    have ha := (hasDerivAt_kernelInt hα hτ0).smul_const (G 0)
    have hsum : HasDerivAt (fun y => ∑ j ∈ range i,
        (kernelIntTwo α (y - m.t j) - kernelIntTwo α (y - m.t (j + 1))) • m.slope G j)
        (∑ j ∈ range i, (kernelInt α (τ - m.t j) - kernelInt α (τ - m.t (j + 1))) •
          m.slope G j) τ := by
      apply HasDerivAt.fun_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have h1 : m.t j < τ := (m.t_le_t (show j ≤ i by omega) hi.le).trans_lt hτ.1
      have h2 : m.t (j + 1) < τ := (m.t_le_t (show j + 1 ≤ i by omega) hi.le).trans_lt hτ.1
      exact ((hasDerivAt_kernelIntTwo_sub hα h1).sub
        (hasDerivAt_kernelIntTwo_sub hα h2)).smul_const _
    have hlast := (hasDerivAt_kernelIntTwo_sub hα hτ.1).smul_const (m.slope G i)
    exact ha.add (hsum.add hlast)
  · exact ((intervalIntegrable_kernel_self_am2 hα _ _).smul_continuousOn continuousOn_const).add
      ((continuous_cellConv hα _ _ _).intervalIntegrable _ _)

/-! ### The convolution with a piecewise constant function -/

/-- The convolution `(K_α * H)(τ) = ∫_0^τ K_α(τ - r) H(r) dr`. -/
noncomputable def kernelConv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ)
    (Hh : ℝ → F) (τ : ℝ) : F :=
  ∫ r in (0 : ℝ)..τ, kernel α (τ - r) • Hh r

/-- If `Hh` equals `c` on `(a, b)`, then `φ • Hh` is integrable on `[a, b]` with integral
`(∫ φ) • c`. -/
lemma intervalIntegral_smul_of_eqOn_Ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {φ : ℝ → ℝ} {Hh : ℝ → F} {c : F} {a b : ℝ} (hab : a ≤ b)
    (hφ : IntervalIntegrable φ volume a b) (hH : ∀ r ∈ Ioo a b, Hh r = c) :
    IntervalIntegrable (fun r => φ r • Hh r) volume a b ∧
      ∫ r in a..b, φ r • Hh r = (∫ r in a..b, φ r) • c := by
  constructor
  · have h := hφ.smul_continuousOn (g := fun _ => c) continuousOn_const
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at h ⊢
    exact h.congr_fun (fun r hr => by simp only; rw [hH r hr]) measurableSet_Ioo
  · rw [← intervalIntegral.integral_smul_const]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) b)] with r hr hrI
    rw [uIoc_of_le hab] at hrI
    rw [hH r ⟨hrI.1, lt_of_le_of_ne hrI.2 hr⟩]

/-- A piecewise constant function with prescribed values on the cells exists. -/
lemma Mesh.exists_cellFun {F : Type*} [AddCommGroup F] (m : Mesh T) (H : ℕ → F) :
    ∃ Hh : ℝ → F, ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), Hh r = H j := by
  classical
  refine ⟨fun r => ∑ j ∈ range m.N, (Ico (m.t j) (m.t (j + 1))).indicator (fun _ => H j) r,
    fun j hj r hr => ?_⟩
  simp only
  rw [Finset.sum_eq_single j]
  · simp [Set.indicator_of_mem hr]
  · intro j' hj' hne
    have hj'N := Finset.mem_range.mp hj'
    apply Set.indicator_of_notMem
    intro hr'
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := m.t_le_t (show j' + 1 ≤ j by omega) hj.le
      linarith [hr.1, hr'.2]
    · have := m.t_le_t (show j + 1 ≤ j' by omega) hj'N.le
      linarith [hr.2, hr'.1]
  · intro hj'
    exact absurd (Finset.mem_range.mpr hj) hj'

/-- On `[t_i, t_{i+1}]`, the convolution of `K_α` with a function equal to `H_j` on each cell
`[t_j, t_{j+1})` is `cellConv`. -/
theorem Mesh.kernelConv_eq_cellConv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (m : Mesh T) (hα : 0 < α) {H : ℕ → F} {Hh : ℝ → F}
    (hHh : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), Hh r = H j) {i : ℕ} (hi : i < m.N)
    {τ : ℝ} (hτ : τ ∈ Icc (m.t i) (m.t (i + 1))) :
    kernelConv α Hh τ = cellConv α m.t H i τ := by
  have hcell : ∀ j < i, IntervalIntegrable (fun r => kernel α (τ - r) • Hh r) volume
      (m.t j) (m.t (j + 1)) ∧ ∫ r in m.t j..m.t (j + 1), kernel α (τ - r) • Hh r =
        (kernelInt α (τ - m.t j) - kernelInt α (τ - m.t (j + 1))) • H j := by
    intro j hj
    have hle : m.t j ≤ m.t (j + 1) := (m.lt_succ j (by omega)).le
    obtain ⟨h1, h2⟩ := intervalIntegral_smul_of_eqOn_Ioo (c := H j) hle
      (intervalIntegrable_kernel hα τ _ _) (fun r hr => hHh j (by omega) r ⟨hr.1.le, hr.2⟩)
    exact ⟨h1, by rw [h2, integral_kernel hα]⟩
  have hlast : IntervalIntegrable (fun r => kernel α (τ - r) • Hh r) volume (m.t i) τ ∧
      ∫ r in m.t i..τ, kernel α (τ - r) • Hh r = kernelInt α (τ - m.t i) • H i := by
    obtain ⟨h1, h2⟩ := intervalIntegral_smul_of_eqOn_Ioo (c := H i) hτ.1
      (intervalIntegrable_kernel hα τ _ _)
      (fun r hr => hHh i hi r ⟨hr.1.le, hr.2.trans_le hτ.2⟩)
    refine ⟨h1, ?_⟩
    rw [h2, integral_kernel hα, sub_self, kernelInt_zero hα, sub_zero]
  have hfirst : IntervalIntegrable (fun r => kernel α (τ - r) • Hh r) volume (m.t 0) (m.t i) :=
    IntervalIntegrable.trans_iterate (fun j hj => (hcell j hj).1)
  rw [kernelConv, ← m.t_zero, ← intervalIntegral.integral_add_adjacent_intervals hfirst hlast.1,
    ← intervalIntegral.sum_integral_adjacent_intervals (fun j hj => (hcell j hj).1), hlast.2,
    cellConv]
  congr 1
  exact Finset.sum_congr rfl (fun j hj => (hcell j (Finset.mem_range.mp hj)).2)

/-- **Slope identity** (B.13): the increment of the AM2 quadrature over cell `i` is
`(K_{α+1}(t_{i+1}) - K_{α+1}(t_i)) G_0 + ∫_{I_i} (K_α * H_h)`. -/
theorem Mesh.am2Quad_succ_sub_eq (m : Mesh T) [CompleteSpace E] (hα : 0 < α) (G : ℕ → E)
    {Hh : ℝ → E} (hHh : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), Hh r = m.slope G j)
    {i : ℕ} (hi : i < m.N) :
    am2Quad α m.t G (i + 1) - am2Quad α m.t G i =
      (kernelInt α (m.t (i + 1)) - kernelInt α (m.t i)) • G 0 +
        ∫ τ in m.t i..m.t (i + 1), kernelConv α Hh τ := by
  have hle : m.t i ≤ m.t (i + 1) := (m.lt_succ i hi).le
  rw [m.am2Quad_succ_sub hα G hi, intervalIntegral.integral_add
    ((intervalIntegrable_kernel_self_am2 hα _ _).smul_continuousOn continuousOn_const)
    ((continuous_cellConv hα _ _ _).intervalIntegrable _ _), intervalIntegral.integral_smul_const,
    integral_kernel_self hα (m.t_nonneg (by omega)) hle]
  congr 1
  apply intervalIntegral.integral_congr
  intro τ hτ
  rw [uIcc_of_le hle] at hτ
  exact (m.kernelConv_eq_cellConv hα hHh hi hτ).symm

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option linter.unusedSectionVars false

lemma Mesh.N_pos (m : Mesh T) (hT : 0 < T) : 0 < m.N := by
  by_contra hN
  have h0 : m.N = 0 := by omega
  have h1 := m.t_last
  rw [h0, m.t_zero] at h1
  linarith

/-- Every time in `[0, T]` lies in some closed cell. -/
lemma Mesh.exists_cell_Icc (m : Mesh T) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (hT : 0 < T) :
    ∃ i < m.N, τ ∈ Icc (m.t i) (m.t (i + 1)) := by
  rcases lt_or_eq_of_le hτT with h | h
  · obtain ⟨i, hi, hmem⟩ := m.exists_cell hτ0 h
    exact ⟨i, hi, hmem.1, hmem.2.le⟩
  · have hN := m.N_pos hT
    refine ⟨m.N - 1, by omega, ?_, ?_⟩
    · rw [h]; exact m.t_le_T (by omega)
    · rw [show m.N - 1 + 1 = m.N by omega, m.t_last, h]

/-- `φ • Hh` is integrable on `[0, τ]` when `φ` is and `Hh` is constant on each cell. -/
lemma Mesh.intervalIntegrable_smul_cellFun (m : Mesh T) {H : ℕ → F} {Hh : ℝ → F}
    (hHh : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), Hh r = H j) {τ : ℝ} (hτ : τ ∈ Icc 0 T)
    {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 τ) :
    IntervalIntegrable (fun r => φ r • Hh r) volume 0 τ := by
  rcases eq_or_lt_of_le hτ.1 with h0 | hpos
  · rw [← h0]
  obtain ⟨i, hi, hτi⟩ := m.exists_cell_Icc hτ.1 hτ.2 (hpos.trans_le hτ.2)
  have hsub : ∀ c d, 0 ≤ c → c ≤ d → d ≤ τ → IntervalIntegrable φ volume c d :=
    fun c d hc hcd hd =>
      hφ.mono_set (by rw [Set.uIcc_of_le hcd, Set.uIcc_of_le hτ.1]; exact Icc_subset_Icc hc hd)
  have hcell : ∀ j < i, IntervalIntegrable (fun r => φ r • Hh r) volume (m.t j) (m.t (j + 1)) := by
    intro j hj
    have hle : m.t j ≤ m.t (j + 1) := (m.lt_succ j (by omega)).le
    exact (intervalIntegral_smul_of_eqOn_Ioo hle (hsub _ _ (m.t_nonneg (by omega)) hle
      ((m.t_le_t (show j + 1 ≤ i by omega) hi.le).trans hτi.1))
      (fun r hr => hHh j (by omega) r ⟨hr.1.le, hr.2⟩)).1
  have hlast : IntervalIntegrable (fun r => φ r • Hh r) volume (m.t i) τ :=
    (intervalIntegral_smul_of_eqOn_Ioo hτi.1 (hsub _ _ (m.t_nonneg hi.le) hτi.1 le_rfl)
      (fun r hr => hHh i hi r ⟨hr.1.le, hr.2.trans_le hτi.2⟩)).1
  have hfirst := IntervalIntegrable.trans_iterate hcell
  rw [m.t_zero] at hfirst
  exact hfirst.trans hlast

/-- A cellwise bound on `‖H_j‖` is a pointwise bound on `‖Hh‖`. -/
lemma Mesh.norm_cellFun_le (m : Mesh T) {H : ℕ → F} {Hh : ℝ → F}
    (hHh : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), Hh r = H j) {φ : ℝ → ℝ}
    (hH : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), 0 < r → ‖H j‖ ≤ φ r) :
    ∀ r ∈ Ioo 0 T, ‖Hh r‖ ≤ φ r := by
  intro r hr
  obtain ⟨j, hj, hrj⟩ := m.exists_cell hr.1.le hr.2
  rw [hHh j hj r hrj]
  exact hH j hj r hrj hr.1

/-- `‖(K_α * Hh)(τ)‖ ≤ ∫_0^τ K_α(τ - r) φ(r) dr` when `‖Hh‖ ≤ φ`. -/
lemma Mesh.norm_kernelConv_le (m : Mesh T) (hα : 0 < α) {H : ℕ → F} {Hh : ℝ → F}
    (hHh : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), Hh r = H j) {τ : ℝ} (hτ : τ ∈ Icc 0 T)
    {φ : ℝ → ℝ} (hφint : IntervalIntegrable (fun r => kernel α (τ - r) * φ r) volume 0 τ)
    (hφ : ∀ r ∈ Ioo 0 τ, ‖Hh r‖ ≤ φ r) :
    ‖kernelConv α Hh τ‖ ≤ ∫ r in (0 : ℝ)..τ, kernel α (τ - r) * φ r := by
  have hint := m.intervalIntegrable_smul_cellFun hHh hτ (intervalIntegrable_kernel hα τ 0 τ)
  refine (intervalIntegral.norm_integral_le_integral_norm hτ.1).trans ?_
  apply intervalIntegral.integral_mono_on_of_le_Ioo hτ.1 hint.norm hφint
  intro r hr
  have hK := kernel_nonneg hα (by linarith [hr.2] : 0 ≤ τ - r)
  rw [norm_smul, Real.norm_of_nonneg hK]
  exact mul_le_mul_of_nonneg_left (hφ r hr) hK

lemma continuousAt_kernel_sub {τ r : ℝ} (h : r < τ) :
    ContinuousAt (fun r => kernel α (τ - r)) r := by
  have hne : τ - r ≠ 0 := by linarith
  exact ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl hne)).div_const _

/-- `r ↦ K_α(τ - r) ψ(r) r^β` is integrable on `[0, τ]` for `β > -1` and continuous `ψ`. -/
lemma intervalIntegrable_kernel_mul_rpow (hα : 0 < α) {τ β : ℝ} (hτ : 0 < τ) (hβ : -1 < β)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 τ)) :
    IntervalIntegrable (fun r => kernel α (τ - r) * (ψ r * r ^ β)) volume 0 τ := by
  have hτ2 : 0 < τ / 2 := by linarith
  have h1 : IntervalIntegrable (fun r => kernel α (τ - r) * (ψ r * r ^ β)) volume 0 (τ / 2) := by
    have hcont : ContinuousOn (fun r => kernel α (τ - r) * ψ r) (uIcc 0 (τ / 2)) := by
      rw [Set.uIcc_of_le hτ2.le]
      apply ContinuousOn.mul
      · intro r hr
        exact (continuousAt_kernel_sub (α := α) (by linarith [hr.2])).continuousWithinAt
      · exact hψ.mono (Icc_subset_Icc le_rfl (by linarith))
    have := (intervalIntegral.intervalIntegrable_rpow' hβ (a := 0) (b := τ / 2)).continuousOn_mul
      hcont
    convert this using 1
    funext r
    ring
  have h2 : IntervalIntegrable (fun r => kernel α (τ - r) * (ψ r * r ^ β)) volume (τ / 2) τ := by
    apply (intervalIntegrable_kernel hα τ (τ / 2) τ).mul_continuousOn
    rw [Set.uIcc_of_le (by linarith)]
    apply ContinuousOn.mul (hψ.mono (Icc_subset_Icc hτ2.le le_rfl))
    intro r hr
    exact (continuousAt_rpow_const r β (Or.inl (by linarith [hr.1]))).continuousWithinAt
  exact h1.trans h2

/-- The Beta integral `∫_0^τ K_α(τ - r) r^{α-1} dr = Γ(α)/Γ(2α) τ^{2α-1}`. -/
lemma integral_kernel_mul_rpow_self (hα : 0 < α) {τ : ℝ} (hτ : 0 < τ) :
    ∫ r in (0 : ℝ)..τ, kernel α (τ - r) * r ^ (α - 1) =
      Gamma α / Gamma (2 * α) * τ ^ (2 * α - 1) := by
  rw [integral_kernel_mul_rpow hα (by linarith) hτ]
  rw [show α - 1 + 1 = α by ring, show α + (α - 1) + 1 = 2 * α by ring,
    show α + (α - 1) = 2 * α - 1 by ring]

lemma rpow_le_exp_self_am2 {y : ℝ} (hy : 0 ≤ y) (hα0 : 0 < α) (hα1 : α ≤ 1) : y ^ α ≤ exp y := by
  rcases le_or_gt y 1 with h | h
  · calc y ^ α ≤ 1 := rpow_le_one hy h hα0.le
      _ ≤ exp y := one_le_exp hy
  · calc y ^ α ≤ y ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le h.le hα1
      _ = y := rpow_one y
      _ ≤ y + 1 := by linarith
      _ ≤ exp y := add_one_le_exp y

/-- A Laplace-type bound: `∫_0^τ K_α(τ - r) e^{λr} r^{α-1} dr ≤ c_α λ^{-α} e^{λτ} τ^{α-1}`. -/
lemma integral_kernel_mul_exp_rpow_le (hα0 : 0 < α) (hα1 : α < 1) {lam τ : ℝ} (hlam : 0 < lam)
    (hτ : 0 < τ) :
    ∫ r in (0 : ℝ)..τ, kernel α (τ - r) * (exp (lam * r) * r ^ (α - 1)) ≤
      2 * (1 + 1 / Gamma (α + 1)) * lam ^ (-α) * exp (lam * τ) * τ ^ (α - 1) := by
  set c := τ / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcτ : τ - c = c := by rw [hc]; ring
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  have hΓe : Gamma (α + 1) = α * Gamma α := Gamma_add_one hα0.ne'
  have hint := intervalIntegrable_kernel_mul_rpow hα0 hτ (β := α - 1) (by linarith)
    (ψ := fun r => exp (lam * r)) (by fun_prop)
  have hint1 : IntervalIntegrable (fun r => kernel α (τ - r) * (exp (lam * r) * r ^ (α - 1)))
      volume 0 c :=
    hint.mono_set (by rw [Set.uIcc_of_le hc0.le, Set.uIcc_of_le hτ.le]; exact Icc_subset_Icc le_rfl (by linarith))
  have hint2 : IntervalIntegrable (fun r => kernel α (τ - r) * (exp (lam * r) * r ^ (α - 1)))
      volume c τ :=
    hint.mono_set (by rw [Set.uIcc_of_le (by linarith : c ≤ τ), Set.uIcc_of_le hτ.le]; exact Icc_subset_Icc hc0.le le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hcpow : 0 < c ^ (α - 1) := rpow_pos_of_pos hc0 _
  have hlampow : 0 < lam ^ (-α) := rpow_pos_of_pos hlam _
  -- The key inequality `c^α e^{λc} ≤ λ^{-α} e^{λτ}`.
  have hkey : c ^ α * exp (lam * c) ≤ lam ^ (-α) * exp (lam * τ) := by
    have h1 : (lam * c) ^ α ≤ exp (lam * c) := rpow_le_exp_self_am2 (by positivity) hα0 hα1.le
    rw [mul_rpow hlam.le hc0.le] at h1
    have h2 : lam ^ (-α) * lam ^ α = 1 := by
      rw [← rpow_add hlam]; simp
    have hτ2 : exp (lam * τ) = exp (lam * c) * exp (lam * c) := by
      rw [← exp_add]; congr 1; rw [hc]; ring
    calc c ^ α * exp (lam * c) = lam ^ (-α) * (lam ^ α * c ^ α) * exp (lam * c) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ lam ^ (-α) * exp (lam * c) * exp (lam * c) := by gcongr
      _ = lam ^ (-α) * exp (lam * τ) := by rw [hτ2]; ring
  -- First half: `K_α(τ - r) ≤ K_α(c)` and `e^{λr} ≤ e^{λc}`.
  have p1 : ∫ r in (0 : ℝ)..c, kernel α (τ - r) * (exp (lam * r) * r ^ (α - 1)) ≤
      c ^ (α - 1) / Gamma (α + 1) * (lam ^ (-α) * exp (lam * τ)) := by
    calc ∫ r in (0 : ℝ)..c, kernel α (τ - r) * (exp (lam * r) * r ^ (α - 1))
        ≤ ∫ r in (0 : ℝ)..c, (kernel α c * exp (lam * c)) * r ^ (α - 1) := by
          apply intervalIntegral.integral_mono_on_of_le_Ioo hc0.le hint1
            ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
          intro r hr
          have hK : kernel α (τ - r) ≤ kernel α c :=
            kernel_antitone hα0 hα1 hc0 (by linarith [hr.2])
          have hE : exp (lam * r) ≤ exp (lam * c) := exp_le_exp.mpr (by nlinarith [hr.2])
          have hr0 : 0 ≤ r ^ (α - 1) := rpow_nonneg hr.1.le _
          have hK0 : 0 ≤ kernel α (τ - r) := kernel_nonneg hα0 (by linarith [hr.2])
          calc kernel α (τ - r) * (exp (lam * r) * r ^ (α - 1))
              = (kernel α (τ - r) * exp (lam * r)) * r ^ (α - 1) := by ring
            _ ≤ (kernel α c * exp (lam * c)) * r ^ (α - 1) := by
                apply mul_le_mul_of_nonneg_right _ hr0
                exact mul_le_mul hK hE (exp_pos _).le (kernel_nonneg hα0 hc0.le)
      _ = kernel α c * exp (lam * c) * (c ^ α / α) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
          rw [show α - 1 + 1 = α by ring, zero_rpow hα0.ne', sub_zero]
      _ = c ^ (α - 1) / Gamma (α + 1) * (c ^ α * exp (lam * c)) := by
          rw [kernel, hΓe]; field_simp
      _ ≤ c ^ (α - 1) / Gamma (α + 1) * (lam ^ (-α) * exp (lam * τ)) := by
          gcongr
  -- Second half: `r^{α-1} ≤ c^{α-1}` and the Laplace transform of `K_α`.
  have p2 : ∫ r in c..τ, kernel α (τ - r) * (exp (lam * r) * r ^ (α - 1)) ≤
      c ^ (α - 1) * (lam ^ (-α) * exp (lam * τ)) := by
    have hint3 : IntervalIntegrable (fun r => kernel α (τ - r) * exp (-(lam * (τ - r)))) volume c τ :=
      (intervalIntegrable_kernel hα0 τ c τ).mul_continuousOn (by fun_prop)
    calc ∫ r in c..τ, kernel α (τ - r) * (exp (lam * r) * r ^ (α - 1))
        ≤ ∫ r in c..τ, (c ^ (α - 1) * exp (lam * τ)) *
            (kernel α (τ - r) * exp (-(lam * (τ - r)))) := by
          apply intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) hint2 (hint3.const_mul _)
          intro r hr
          have hr0 : 0 < r := hc0.trans hr.1
          have hK0 : 0 ≤ kernel α (τ - r) := kernel_nonneg hα0 (by linarith [hr.2])
          have hpow : r ^ (α - 1) ≤ c ^ (α - 1) :=
            rpow_le_rpow_of_nonpos hc0 hr.1.le (by linarith)
          have hexp : exp (lam * r) = exp (lam * τ) * exp (-(lam * (τ - r))) := by
            rw [← exp_add]; congr 1; ring
          rw [hexp]
          calc kernel α (τ - r) * (exp (lam * τ) * exp (-(lam * (τ - r))) * r ^ (α - 1))
              = (exp (lam * τ) * (kernel α (τ - r) * exp (-(lam * (τ - r))))) * r ^ (α - 1) := by
                ring
            _ ≤ (exp (lam * τ) * (kernel α (τ - r) * exp (-(lam * (τ - r))))) * c ^ (α - 1) := by
                apply mul_le_mul_of_nonneg_left hpow
                exact mul_nonneg (exp_pos _).le (mul_nonneg hK0 (exp_pos _).le)
            _ = (c ^ (α - 1) * exp (lam * τ)) * (kernel α (τ - r) * exp (-(lam * (τ - r)))) := by
                ring
      _ = (c ^ (α - 1) * exp (lam * τ)) * ∫ x in (0 : ℝ)..c, kernel α x * exp (-(lam * x)) := by
          rw [intervalIntegral.integral_const_mul]
          congr 1
          have := intervalIntegral.integral_comp_sub_left
            (fun x => kernel α x * exp (-(lam * x))) τ (a := c) (b := τ)
          simp only [sub_self, hcτ] at this
          exact this
      _ ≤ (c ^ (α - 1) * exp (lam * τ)) * lam ^ (-α) := by
          gcongr
          exact Mesh.integral_kernel_exp_le hα0 hlam hc0.le
      _ = c ^ (α - 1) * (lam ^ (-α) * exp (lam * τ)) := by ring
  -- Combine, using `c^{α-1} = 2^{1-α} τ^{α-1} ≤ 2 τ^{α-1}`.
  have hc2 : c ^ (α - 1) ≤ 2 * τ ^ (α - 1) := by
    rw [hc, div_rpow hτ.le (by norm_num)]
    have h2 : (2 : ℝ) ^ (α - 1) ≥ 1 / 2 := by
      have : (2 : ℝ) ^ (-1 : ℝ) ≤ 2 ^ (α - 1) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [rpow_neg_one] at this
      linarith
    have hτp : 0 < τ ^ (α - 1) := rpow_pos_of_pos hτ _
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpos : 0 ≤ lam ^ (-α) * exp (lam * τ) := by positivity
  have hG : 0 ≤ 1 / Gamma (α + 1) := by positivity
  calc _ ≤ c ^ (α - 1) / Gamma (α + 1) * (lam ^ (-α) * exp (lam * τ)) +
        c ^ (α - 1) * (lam ^ (-α) * exp (lam * τ)) := add_le_add p1 p2
    _ = c ^ (α - 1) * (1 + 1 / Gamma (α + 1)) * (lam ^ (-α) * exp (lam * τ)) := by ring
    _ ≤ (2 * τ ^ (α - 1)) * (1 + 1 / Gamma (α + 1)) * (lam ^ (-α) * exp (lam * τ)) := by
        gcongr
    _ = 2 * (1 + 1 / Gamma (α + 1)) * lam ^ (-α) * exp (lam * τ) * τ ^ (α - 1) := by ring

/-- For `0 ≤ a ≤ b`, `b > 0` and `0 < β ≤ 1`: `b^β - a^β ≤ (b - a) b^{β-1}`. -/
lemma rpow_sub_rpow_le_mul {a b β : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) : b ^ β - a ^ β ≤ (b - a) * b ^ (β - 1) := by
  have hbb : b * b ^ (β - 1) = b ^ β := by
    rw [rpow_sub_one hb.ne']; field_simp
  rcases eq_or_lt_of_le ha with h0 | hapos
  · rw [← h0, zero_rpow hβ0.ne', sub_zero, sub_zero, hbb]
  · have haa : a * a ^ (β - 1) = a ^ β := by
      rw [rpow_sub_one hapos.ne']; field_simp
    have h1 : b ^ (β - 1) ≤ a ^ (β - 1) := rpow_le_rpow_of_nonpos hapos hab (by linarith)
    have h2 : a * b ^ (β - 1) ≤ a ^ β := by
      rw [← haa]; exact mul_le_mul_of_nonneg_left h1 hapos.le
    nlinarith

/-- `∫_a^b τ^{α-1} dτ ≤ (b - a) b^{α-1}/α` for `0 ≤ a ≤ b`, `b > 0`. -/
lemma integral_rpow_sub_one_le (hα0 : 0 < α) (hα1 : α ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : 0 < b) : ∫ τ in a..b, τ ^ (α - 1) ≤ (b - a) * b ^ (α - 1) / α := by
  rw [integral_rpow (Or.inl (by linarith)), show α - 1 + 1 = α by ring]
  exact div_le_div_of_nonneg_right (rpow_sub_rpow_le_mul ha hab hb hα0 hα1) hα0.le

/-- `K_{α+1}(b) - K_{α+1}(a) ≤ (b - a) b^{α-1}/Γ(α+1)` for `0 ≤ a ≤ b`, `b > 0`. -/
lemma kernelInt_sub_le (hα0 : 0 < α) (hα1 : α ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : 0 < b) : kernelInt α b - kernelInt α a ≤ (b - a) * b ^ (α - 1) / Gamma (α + 1) := by
  rw [kernelInt, kernelInt, ← sub_div]
  exact div_le_div_of_nonneg_right (rpow_sub_rpow_le_mul ha hab hb hα0 hα1)
    (Gamma_pos_of_pos (by linarith)).le

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option linter.unusedSectionVars false

/-- Modulus of continuity of `K_α * Hh` away from zero when `‖Hh(r)‖ ≤ C r^{α-1}`:
`‖(K_α * Hh)(τ') - (K_α * Hh)(τ)‖ ≤ C (Γ(α)/Γ(2α) |τ^{2α-1} - τ'^{2α-1}| + 2 τ^{α-1} K_{α+1}(τ' - τ))`. -/
lemma Mesh.norm_kernelConv_sub_le (m : Mesh T) (hα0 : 0 < α) (hα1 : α < 1) {H : ℕ → F}
    {Hh : ℝ → F} (hHh : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), Hh r = H j) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ r ∈ Ioo 0 T, ‖Hh r‖ ≤ C * r ^ (α - 1)) {τ τ' : ℝ} (hτ : 0 < τ)
    (hττ' : τ ≤ τ') (hτ'T : τ' ≤ T) :
    ‖kernelConv α Hh τ' - kernelConv α Hh τ‖ ≤
      C * (Gamma α / Gamma (2 * α) * |τ ^ (2 * α - 1) - τ' ^ (2 * α - 1)| +
        2 * τ ^ (α - 1) * kernelInt α (τ' - τ)) := by
  have hτ' : 0 < τ' := hτ.trans_le hττ'
  have hτT : τ ≤ T := hττ'.trans hτ'T
  have hI' := m.intervalIntegrable_smul_cellFun hHh ⟨hτ'.le, hτ'T⟩
    (intervalIntegrable_kernel hα0 τ' 0 τ')
  have hI := m.intervalIntegrable_smul_cellFun hHh ⟨hτ.le, hτT⟩
    (intervalIntegrable_kernel hα0 τ 0 τ)
  have hI'a : IntervalIntegrable (fun r => kernel α (τ' - r) • Hh r) volume 0 τ :=
    hI'.mono_set (by rw [Set.uIcc_of_le hτ.le, Set.uIcc_of_le hτ'.le]; exact Icc_subset_Icc le_rfl hττ')
  have hI'b : IntervalIntegrable (fun r => kernel α (τ' - r) • Hh r) volume τ τ' :=
    hI'.mono_set (by rw [Set.uIcc_of_le hττ', Set.uIcc_of_le hτ'.le]; exact Icc_subset_Icc hτ.le le_rfl)
  have hsplit : kernelConv α Hh τ' - kernelConv α Hh τ =
      (∫ r in (0 : ℝ)..τ, (kernel α (τ' - r) • Hh r - kernel α (τ - r) • Hh r)) +
        ∫ r in τ..τ', kernel α (τ' - r) • Hh r := by
    rw [kernelConv, kernelConv, ← intervalIntegral.integral_add_adjacent_intervals hI'a hI'b,
      intervalIntegral.integral_sub hI'a hI]
    abel
  -- Integrability of the scalar majorants.
  have hJ := intervalIntegrable_kernel_mul_rpow hα0 hτ (β := α - 1) (by linarith)
    (ψ := fun _ => 1) continuousOn_const
  have hJ' := intervalIntegrable_kernel_mul_rpow hα0 hτ' (β := α - 1) (by linarith)
    (ψ := fun _ => 1) continuousOn_const
  simp only [one_mul] at hJ hJ'
  have hJ'a : IntervalIntegrable (fun r => kernel α (τ' - r) * r ^ (α - 1)) volume 0 τ :=
    hJ'.mono_set (by rw [Set.uIcc_of_le hτ.le, Set.uIcc_of_le hτ'.le]; exact Icc_subset_Icc le_rfl hττ')
  have hJ'b : IntervalIntegrable (fun r => kernel α (τ' - r) * r ^ (α - 1)) volume τ τ' :=
    hJ'.mono_set (by rw [Set.uIcc_of_le hττ', Set.uIcc_of_le hτ'.le]; exact Icc_subset_Icc hτ.le le_rfl)
  -- The first integral.
  have h1 : ‖∫ r in (0 : ℝ)..τ, (kernel α (τ' - r) • Hh r - kernel α (τ - r) • Hh r)‖ ≤
      C * ((∫ r in (0 : ℝ)..τ, kernel α (τ - r) * r ^ (α - 1)) -
        ∫ r in (0 : ℝ)..τ, kernel α (τ' - r) * r ^ (α - 1)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hτ.le).trans ?_
    rw [← intervalIntegral.integral_sub hJ hJ'a, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hτ.le (hI'a.sub hI).norm
      ((hJ.sub hJ'a).const_mul C)
    intro r hr
    have hr0 : 0 < r := hr.1
    have hK : kernel α (τ' - r) ≤ kernel α (τ - r) :=
      kernel_antitone hα0 hα1 (by linarith [hr.2]) (by linarith)
    rw [← sub_smul, norm_smul, Real.norm_of_nonpos (by linarith), neg_sub]
    have hb := hC r ⟨hr0, hr.2.trans_le hτT⟩
    calc (kernel α (τ - r) - kernel α (τ' - r)) * ‖Hh r‖
        ≤ (kernel α (τ - r) - kernel α (τ' - r)) * (C * r ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hb (by linarith)
      _ = C * (kernel α (τ - r) * r ^ (α - 1) - kernel α (τ' - r) * r ^ (α - 1)) := by ring
  -- The second integral.
  have hJb : ∫ r in τ..τ', kernel α (τ' - r) * r ^ (α - 1) ≤ τ ^ (α - 1) * kernelInt α (τ' - τ) := by
    calc ∫ r in τ..τ', kernel α (τ' - r) * r ^ (α - 1)
        ≤ ∫ r in τ..τ', τ ^ (α - 1) * kernel α (τ' - r) := by
          apply intervalIntegral.integral_mono_on_of_le_Ioo hττ' hJ'b
            ((intervalIntegrable_kernel hα0 τ' τ τ').const_mul _)
          intro r hr
          have hK := kernel_nonneg hα0 (by linarith [hr.2] : 0 ≤ τ' - r)
          rw [mul_comm (τ ^ (α - 1))]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hτ hr.1.le (by linarith)) hK
      _ = τ ^ (α - 1) * kernelInt α (τ' - τ) := by
          rw [intervalIntegral.integral_const_mul, integral_kernel hα0, sub_self, kernelInt_zero hα0,
            sub_zero]
  have h2 : ‖∫ r in τ..τ', kernel α (τ' - r) • Hh r‖ ≤
      C * ∫ r in τ..τ', kernel α (τ' - r) * r ^ (α - 1) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hττ').trans ?_
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hττ' hI'b.norm (hJ'b.const_mul C)
    intro r hr
    have hK := kernel_nonneg hα0 (by linarith [hr.2] : 0 ≤ τ' - r)
    rw [norm_smul, Real.norm_of_nonneg hK]
    have hb := hC r ⟨hτ.trans hr.1, hr.2.trans_le hτ'T⟩
    calc kernel α (τ' - r) * ‖Hh r‖ ≤ kernel α (τ' - r) * (C * r ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hb hK
      _ = C * (kernel α (τ' - r) * r ^ (α - 1)) := by ring
  -- The Beta integrals.
  have hB : ∫ r in (0 : ℝ)..τ, kernel α (τ' - r) * r ^ (α - 1) =
      Gamma α / Gamma (2 * α) * τ' ^ (2 * α - 1) -
        ∫ r in τ..τ', kernel α (τ' - r) * r ^ (α - 1) := by
    rw [← integral_kernel_mul_rpow_self hα0 hτ', ← intervalIntegral.integral_add_adjacent_intervals
      hJ'a hJ'b]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [integral_kernel_mul_rpow_self hα0 hτ, hB] at h1
  have habs := le_abs_self (τ ^ (2 * α - 1) - τ' ^ (2 * α - 1))
  have hΓ : 0 ≤ Gamma α / Gamma (2 * α) :=
    div_nonneg (Gamma_pos_of_pos hα0).le (Gamma_pos_of_pos (by linarith)).le
  have e1 : Gamma α / Gamma (2 * α) * (τ ^ (2 * α - 1) - τ' ^ (2 * α - 1)) ≤
      Gamma α / Gamma (2 * α) * |τ ^ (2 * α - 1) - τ' ^ (2 * α - 1)| :=
    mul_le_mul_of_nonneg_left habs hΓ
  have e2 := mul_le_mul_of_nonneg_left hJb hC0
  nlinarith

/-- If `Φ` stays within `ε` of `Φ(a)` on `[a, b]`, its average over `[a, b]` lies within `ε`
of `Φ(a)`. -/
lemma norm_average_sub_le {Φ : ℝ → F} {a b ε : ℝ} (hab : a < b)
    (hΦ : IntervalIntegrable Φ volume a b) (hε : ∀ τ ∈ Icc a b, ‖Φ τ - Φ a‖ ≤ ε) :
    ‖(b - a)⁻¹ • (∫ τ in a..b, Φ τ) - Φ a‖ ≤ ε := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : (b - a)⁻¹ • (∫ τ in a..b, Φ τ) - Φ a = (b - a)⁻¹ • ∫ τ in a..b, (Φ τ - Φ a) := by
    rw [intervalIntegral.integral_sub hΦ intervalIntegrable_const, intervalIntegral.integral_const,
      smul_sub, smul_smul, inv_mul_cancel₀ hba.ne', one_smul]
  rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hba.le)]
  have h2 : ‖∫ τ in a..b, (Φ τ - Φ a)‖ ≤ ε * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro τ hτ
    rw [uIoc_of_le hab.le] at hτ
    exact hε τ ⟨hτ.1.le, hτ.2⟩
  rw [abs_of_pos hba] at h2
  calc (b - a)⁻¹ * ‖∫ τ in a..b, (Φ τ - Φ a)‖ ≤ (b - a)⁻¹ * (ε * (b - a)) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hba.le)
    _ = ε := by field_simp

/-! ### Consequences of hypothesis (Reg) -/

/-- (Reg) gives a joint Lipschitz bound for `f` on `Q × [0, T]`. -/
lemma RegHyp.exists_lipschitz_am2 {f : E → ℝ → E} {Q : Set E} (hreg : RegHyp f Q T)
    (hQ : Convex ℝ Q) :
    ∃ L > 0, ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ L * (‖x - y‖ + |s - r|) := by
  obtain ⟨O, hO, hQO, hf, C, hC⟩ := hreg
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro x hx y hy s hs r hr
  have hconv : Convex ℝ (Q ×ˢ Icc 0 T) := hQ.prod (convex_Icc 0 T)
  have hderiv : ∀ z ∈ Q ×ˢ Icc 0 T, HasFDerivWithinAt (Function.uncurry f)
      (fderiv ℝ (Function.uncurry f) z) (Q ×ˢ Icc 0 T) z := by
    intro z hz
    have hzO := hQO hz
    exact ((hf.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hzO)).hasFDerivAt.hasFDerivWithinAt
  have hbound : ∀ z ∈ Q ×ˢ Icc 0 T, ‖fderiv ℝ (Function.uncurry f) z‖ ≤ max C 0 + 1 :=
    fun z hz => ((hC z (hQO hz)).1.trans (le_max_left _ _)).trans (by linarith)
  have key := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
    (show (y, r) ∈ Q ×ˢ Icc 0 T from ⟨hy, hr⟩) (show (x, s) ∈ Q ×ˢ Icc 0 T from ⟨hx, hs⟩)
  simp only [Function.uncurry_apply_pair] at key
  have hnorm : ‖(x, s) - (y, r)‖ ≤ ‖x - y‖ + |s - r| := by
    rw [Prod.mk_sub_mk, Prod.norm_def]
    simp only [Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact key.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))

/-- (Reg) and boundedness of `Q` bound `f` on `Q × [0, T]`. -/
lemma RegHyp.exists_bound {f : E → ℝ → E} {Q : Set E} (hreg : RegHyp f Q T) (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) {x0 : E} (hx0 : x0 ∈ Q) (hT : 0 ≤ T) :
    ∃ Fb ≥ 0, ∀ x ∈ Q, ∀ s ∈ Icc 0 T, ‖f x s‖ ≤ Fb := by
  obtain ⟨L, hL, hlip⟩ := hreg.exists_lipschitz_am2 hQ
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hQb
  refine ⟨‖f x0 0‖ + L * (2 * max R 0 + T), by
    have := norm_nonneg (f x0 0); positivity, fun x hx s hs => ?_⟩
  have h1 := hlip x hx x0 hx0 s hs 0 ⟨le_rfl, hT⟩
  have h2 : ‖x - x0‖ ≤ 2 * max R 0 := by
    calc ‖x - x0‖ ≤ ‖x‖ + ‖x0‖ := norm_sub_le _ _
      _ ≤ max R 0 + max R 0 := add_le_add ((hR x hx).trans (le_max_left _ _))
          ((hR x0 hx0).trans (le_max_left _ _))
      _ = 2 * max R 0 := by ring
  have h3 : |s - 0| ≤ T := by rw [sub_zero, abs_of_nonneg hs.1]; exact hs.2
  calc ‖f x s‖ ≤ ‖f x0 0‖ + ‖f x s - f x0 0‖ := by
        have := norm_add_le (f x0 0) (f x s - f x0 0)
        simpa using this
    _ ≤ ‖f x0 0‖ + L * (2 * max R 0 + T) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hL.le)

/-- A Lipschitz extension: `f(·, s)` restricted to `Q` extends to a globally Lipschitz map, with
a constant independent of `s`, which agrees with `f` on `Q × [0, T]`. -/
lemma exists_lipschitz_extension [FiniteDimensional ℝ E] {f : E → ℝ → E} {Q : Set E} {L : ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hlip : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L * ‖x - y‖) :
    ∃ L' > 0, ∃ fh : E → ℝ → E, (∀ x ∈ Q, ∀ s ∈ Icc 0 T, fh x s = f x s) ∧
      ∀ x y : E, ∀ s, ‖fh x s - fh y s‖ ≤ L' * ‖x - y‖ := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let eL : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := e
  let eS : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E := e.symm
  have heSL : ∀ x, eS (eL x) = x := fun x => e.symm_apply_apply x
  let K : NNReal := Real.toNNReal (‖eL‖ * L)
  have hKc : (K : ℝ) = ‖eL‖ * L := Real.coe_toNNReal _ (by positivity)
  have hext : ∀ s : ℝ, ∃ g : E → Fin (Module.finrank ℝ E) → ℝ, LipschitzWith K g ∧
      EqOn (fun x => eL (f x (max 0 (min s T)))) g Q := by
    intro s
    apply LipschitzOnWith.extend_pi
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hs' : max 0 (min s T) ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hKc]
    calc ‖eL (f x (max 0 (min s T)) - f y (max 0 (min s T)))‖
        ≤ ‖eL‖ * ‖f x (max 0 (min s T)) - f y (max 0 (min s T))‖ := eL.le_opNorm _
      _ ≤ ‖eL‖ * (L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hlip x hx y hy _ hs') (norm_nonneg _)
      _ = ‖eL‖ * L * ‖x - y‖ := by ring
  choose g hg using hext
  refine ⟨‖eS‖ * K + 1, by positivity, fun x s => eS (g s x), ?_, ?_⟩
  · intro x hx s hs
    have hs' : max 0 (min s T) = s := by rw [min_eq_left hs.2, max_eq_right hs.1]
    have h1 : eL (f x (max 0 (min s T))) = g s x := (hg s).2 hx
    show eS (g s x) = f x s
    rw [← h1, hs', heSL]
  · intro x y s
    show ‖eS (g s x) - eS (g s y)‖ ≤ _
    rw [← map_sub]
    calc ‖eS (g s x - g s y)‖ ≤ ‖eS‖ * ‖g s x - g s y‖ := eS.le_opNorm _
      _ ≤ ‖eS‖ * (K * ‖x - y‖) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          have := (hg s).1.dist_le_mul x y
          rwa [dist_eq_norm, dist_eq_norm] at this
      _ ≤ (‖eS‖ * K + 1) * ‖x - y‖ := by
          nlinarith [norm_nonneg (x - y), NNReal.coe_nonneg K, norm_nonneg eS]

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

set_option linter.unusedSectionVars false

/-- The error of linear interpolation at `s ∈ [a, b]` is at most `ε` when `g(s)` lies within
`ε` of both endpoint values. -/
lemma norm_linearInterp_sub_le {g : ℝ → E} {a b s ε : ℝ} (hab : a < b) (hs : s ∈ Icc a b)
    (h1 : ‖g s - g a‖ ≤ ε) (h2 : ‖g s - g b‖ ≤ ε) :
    ‖((b - s) / (b - a)) • g a + ((s - a) / (b - a)) • g b - g s‖ ≤ ε := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set μ := (b - s) / (b - a) with hμdef
  set ν := (s - a) / (b - a) with hνdef
  have hμ : 0 ≤ μ := div_nonneg (by linarith [hs.2]) hba.le
  have hν : 0 ≤ ν := div_nonneg (by linarith [hs.1]) hba.le
  have hμν : μ + ν = 1 := by rw [hμdef, hνdef]; field_simp; ring
  have hexp : μ • g a + ν • g b - g s = μ • (g a - g s) + ν • (g b - g s) := by
    have hgs : g s = μ • g s + ν • g s := by rw [← add_smul, hμν, one_smul]
    conv_lhs => rw [hgs]
    simp only [smul_sub]
    abel
  rw [hexp]
  calc _ ≤ ‖μ • (g a - g s)‖ + ‖ν • (g b - g s)‖ := norm_add_le _ _
    _ = μ * ‖g s - g a‖ + ν * ‖g s - g b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hμ, Real.norm_of_nonneg hν,
          norm_sub_rev (g a), norm_sub_rev (g b)]
    _ ≤ μ * ε + ν * ε := by gcongr
    _ = ε := by rw [← add_mul, hμν, one_mul]

/-- The AM2 residual of a Volterra solution is at most `K_{α+1}(t_k) ε` when the forcing
varies by at most `ε` on each cell. -/
theorem Mesh.norm_am2_residual_le [CompleteSpace E] (m : Mesh T) (hα : 0 < α) {g u : ℝ → E}
    {u0 : E} (hg : ContinuousOn g (Icc 0 T)) {k : ℕ} (hk : k ≤ m.N)
    (hu : u (m.t k) = u0 + ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) • g s) {ε : ℝ}
    (hε : ∀ i < k, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      ‖g s - g (m.t i)‖ ≤ ε ∧ ‖g s - g (m.t (i + 1))‖ ≤ ε) :
    ‖u0 + am2Quad α m.t (fun j => g (m.t j)) k - u (m.t k)‖ ≤ kernelInt α (m.t k) * ε := by
  set P : ℕ → ℝ → E := fun i s => ((m.t (i + 1) - s) / (m.t (i + 1) - m.t i)) • g (m.t i) +
    ((s - m.t i) / (m.t (i + 1) - m.t i)) • g (m.t (i + 1)) with hP
  have hlt : ∀ i < k, m.t i < m.t (i + 1) := fun i hi => m.lt_succ i (by omega)
  have hcell : ∀ i < k, Icc (m.t i) (m.t (i + 1)) ⊆ Icc 0 T := fun i hi =>
    Icc_subset_Icc (m.t_nonneg (by omega)) (m.t_le_T (by omega))
  have hint : ∀ i < k, IntervalIntegrable (fun s => kernel α (m.t k - s) • g s) volume
      (m.t i) (m.t (i + 1)) := by
    intro i hi
    exact (intervalIntegrable_kernel hα _ _ _).smul_continuousOn
      ((hg.mono (hcell i hi)).mono (by rw [Set.uIcc_of_le (hlt i hi).le]))
  have hintP : ∀ i, IntervalIntegrable (fun s => kernel α (m.t k - s) • P i s) volume
      (m.t i) (m.t (i + 1)) := fun i =>
    (intervalIntegrable_kernel hα _ _ _).smul_continuousOn (by simp only [hP]; fun_prop)
  have hsum : am2Quad α m.t (fun j => g (m.t j)) k =
      ∑ i ∈ range k, ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • P i s := by
    rw [am2Quad_eq_sum_left_right]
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
  have hres : u0 + am2Quad α m.t (fun j => g (m.t j)) k - u (m.t k) =
      ∑ i ∈ range k, ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • (P i s - g s) := by
    rw [hu, add_sub_add_left_eq_sub, hsum, hsplit, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← intervalIntegral.integral_sub (hintP i) (hint i (Finset.mem_range.mp hi))]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [smul_sub]
  rw [hres]
  calc ‖∑ i ∈ range k, ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • (P i s - g s)‖
      ≤ ∑ i ∈ range k, ab1Weight α m.t k i * ε := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi' := Finset.mem_range.mp hi
        calc ‖∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) • (P i s - g s)‖
            ≤ ∫ s in m.t i..m.t (i + 1), kernel α (m.t k - s) * ε := by
              apply intervalIntegral.norm_integral_le_of_norm_le (hlt i hi').le
              · refine Filter.Eventually.of_forall fun s hs => ?_
                have hsk : s ≤ m.t k := hs.2.trans (m.t_le_t hi' hk)
                have hK := kernel_nonneg hα (by linarith : 0 ≤ m.t k - s)
                rw [norm_smul, Real.norm_of_nonneg hK]
                apply mul_le_mul_of_nonneg_left _ hK
                have hs' : s ∈ Icc (m.t i) (m.t (i + 1)) := ⟨hs.1.le, hs.2⟩
                exact norm_linearInterp_sub_le (hlt i hi') hs' (hε i hi' s hs').1
                  (hε i hi' s hs').2
              · exact (intervalIntegrable_kernel hα _ _ _).mul_const _
          _ = ab1Weight α m.t k i * ε := by
              rw [intervalIntegral.integral_mul_const, ab1Weight_eq_integral hα]
    _ = kernelInt α (m.t k) * ε := by rw [← Finset.sum_mul, m.sum_ab1Weight hα k]

/-- The scheme map of AM2 is the AM2 quadrature of the data `f(V_j, t_j)`. -/
lemma am2Sum_add_eq_am2Quad (t : ℕ → ℝ) (f : E → ℝ → E) (V : ℕ → E) (n : ℕ) :
    am2Sum α t f V n + am2Weight α t n n • f (V n) (t n) =
      am2Quad α t (fun j => f (V j) (t j)) n := by
  rw [am2Quad, Finset.sum_range_succ]
  rfl

lemma am2Quad_zero (t : ℕ → ℝ) (G : ℕ → E) : am2Quad α t G 0 = 0 := by
  simp [am2Quad, am2Weight]

/-- `K_α * Hh` is integrable on each cell. -/
lemma Mesh.intervalIntegrable_kernelConv_cell [CompleteSpace E] (m : Mesh T) (hα : 0 < α)
    {H : ℕ → E} {Hh : ℝ → E}
    (hHh : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), Hh r = H j) {i : ℕ} (hi : i < m.N) :
    IntervalIntegrable (kernelConv α Hh) volume (m.t i) (m.t (i + 1)) := by
  have hle : m.t i ≤ m.t (i + 1) := (m.lt_succ i hi).le
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hle]
  exact (continuous_cellConv hα m.t H i).continuousOn.congr
    (fun τ hτ => m.kernelConv_eq_cellConv hα hHh hi hτ)

/-- **Weighted slope bound for the AM2 quadrature.** If the slopes `H_j` of the data satisfy
`‖H_j‖ ≤ A + B e^{λr} r^{α-1}` on cell `j`, then
`e^{-λ t_{i+1}} t_{i+1}^{1-α} ‖δ_i M‖ ≤ ‖G_0‖/Γ(α+1) + T^{1-α} A K_{α+1}(T) + B c_α λ^{-α}/α`. -/
theorem Mesh.slope_am2Quad_weighted_le [CompleteSpace E] (m : Mesh T) (hα0 : 0 < α)
    (hα1 : α < 1) (G : ℕ → E) {A B lam : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam)
    (hH : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), 0 < r →
      ‖m.slope G j‖ ≤ A + B * (exp (lam * r) * r ^ (α - 1))) {i : ℕ} (hi : i < m.N) :
    exp (-(lam * m.t (i + 1))) * m.t (i + 1) ^ (1 - α) * ‖m.slope (am2Quad α m.t G) i‖ ≤
      ‖G 0‖ / Gamma (α + 1) + T ^ (1 - α) * (A * kernelInt α T) +
        B * (2 * (1 + 1 / Gamma (α + 1)) * lam ^ (-α)) / α := by
  obtain ⟨Hh, hHh⟩ := m.exists_cellFun (m.slope G)
  set a := m.t i with ha
  set b := m.t (i + 1) with hb
  set cα := 2 * (1 + 1 / Gamma (α + 1)) with hcα
  have hab : a < b := m.lt_succ i hi
  have ha0 : 0 ≤ a := m.t_nonneg hi.le
  have hb0 : 0 < b := ha0.trans_lt hab
  have hbT : b ≤ T := m.t_le_T hi
  have hT : 0 < T := hb0.trans_le hbT
  have hh : 0 < b - a := sub_pos.mpr hab
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  have hcα0 : 0 ≤ cα := by positivity
  have hK1T : 0 ≤ kernelInt α T := kernelInt_nonneg hα0 hT.le
  -- Pointwise bound on the convolution.
  have hconv : ∀ τ ∈ Ioo a b, ‖kernelConv α Hh τ‖ ≤
      A * kernelInt α T + B * (cα * lam ^ (-α) * exp (lam * b)) * τ ^ (α - 1) := by
    intro τ hτ
    have hτ0 : 0 < τ := ha0.trans_lt hτ.1
    have hτT : τ ≤ T := hτ.2.le.trans hbT
    have hφint : IntervalIntegrable
        (fun r => kernel α (τ - r) * (A + B * (exp (lam * r) * r ^ (α - 1)))) volume 0 τ := by
      have h1 := (intervalIntegrable_kernel hα0 τ 0 τ).mul_const A
      have h2 := (intervalIntegrable_kernel_mul_rpow hα0 hτ0 (β := α - 1) (by linarith)
        (ψ := fun r => exp (lam * r)) (by fun_prop)).const_mul B
      convert h1.add h2 using 1
      funext r
      ring
    have hb1 := m.norm_kernelConv_le hα0 hHh ⟨hτ0.le, hτT⟩ hφint
      (fun r hr => m.norm_cellFun_le hHh hH r ⟨hr.1, hr.2.trans_le hτT⟩)
    have hsplit : ∫ r in (0 : ℝ)..τ, kernel α (τ - r) * (A + B * (exp (lam * r) * r ^ (α - 1))) =
        A * kernelInt α τ +
          B * ∫ r in (0 : ℝ)..τ, kernel α (τ - r) * (exp (lam * r) * r ^ (α - 1)) := by
      have h1 := (intervalIntegrable_kernel hα0 τ 0 τ).mul_const A
      have h2 := intervalIntegrable_kernel_mul_rpow hα0 hτ0 (β := α - 1) (by linarith)
        (ψ := fun r => exp (lam * r)) (by fun_prop)
      have hfun : (fun r => kernel α (τ - r) * (A + B * (exp (lam * r) * r ^ (α - 1)))) =
          fun r => kernel α (τ - r) * A + B * (kernel α (τ - r) * (exp (lam * r) * r ^ (α - 1))) := by
        funext r; ring
      rw [hfun, intervalIntegral.integral_add h1 (h2.const_mul B), intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul, integral_kernel hα0, sub_zero, sub_self,
        kernelInt_zero hα0, sub_zero]
      ring
    have hlap := integral_kernel_mul_exp_rpow_le hα0 hα1 hlam hτ0
    have hK1 : kernelInt α τ ≤ kernelInt α T := kernelInt_le_kernelInt hα0 hτ0.le hτT
    have hexp : exp (lam * τ) ≤ exp (lam * b) := exp_le_exp.mpr (by nlinarith [hτ.2])
    have hτpow : 0 ≤ τ ^ (α - 1) := rpow_nonneg hτ0.le _
    have hlpow : 0 ≤ lam ^ (-α) := (rpow_pos_of_pos hlam _).le
    rw [hsplit] at hb1
    calc ‖kernelConv α Hh τ‖ ≤ A * kernelInt α τ +
          B * ∫ r in (0 : ℝ)..τ, kernel α (τ - r) * (exp (lam * r) * r ^ (α - 1)) := hb1
      _ ≤ A * kernelInt α T + B * (cα * lam ^ (-α) * exp (lam * τ) * τ ^ (α - 1)) := by
          gcongr
      _ ≤ A * kernelInt α T + B * (cα * lam ^ (-α) * exp (lam * b)) * τ ^ (α - 1) := by
          have : cα * lam ^ (-α) * exp (lam * τ) * τ ^ (α - 1) ≤
              cα * lam ^ (-α) * exp (lam * b) * τ ^ (α - 1) := by gcongr
          nlinarith
  -- Integrate over the cell.
  have hint := m.intervalIntegrable_kernelConv_cell hα0 hHh hi
  have hcell : ‖∫ τ in a..b, kernelConv α Hh τ‖ ≤
      A * kernelInt α T * (b - a) +
        B * (cα * lam ^ (-α) * exp (lam * b)) * ((b - a) * b ^ (α - 1) / α) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab.le).trans ?_
    have hrp : IntervalIntegrable (fun τ : ℝ => τ ^ (α - 1)) volume a b :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    calc ∫ τ in a..b, ‖kernelConv α Hh τ‖
        ≤ ∫ τ in a..b, (A * kernelInt α T + B * (cα * lam ^ (-α) * exp (lam * b)) * τ ^ (α - 1)) :=
          intervalIntegral.integral_mono_on_of_le_Ioo hab.le hint.norm
            (intervalIntegrable_const.add (hrp.const_mul _)) hconv
      _ = A * kernelInt α T * (b - a) +
            B * (cα * lam ^ (-α) * exp (lam * b)) * ∫ τ in a..b, τ ^ (α - 1) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const (hrp.const_mul _),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
          ring
      _ ≤ A * kernelInt α T * (b - a) +
            B * (cα * lam ^ (-α) * exp (lam * b)) * ((b - a) * b ^ (α - 1) / α) := by
          gcongr
          exact integral_rpow_sub_one_le hα0 hα1.le ha0 hab.le hb0
  -- The slope.
  have hslope : m.slope (am2Quad α m.t G) i =
      (b - a)⁻¹ • ((kernelInt α b - kernelInt α a) • G 0 + ∫ τ in a..b, kernelConv α Hh τ) := by
    rw [Mesh.slope, Mesh.h, m.am2Quad_succ_sub_eq hα0 G hHh hi]
  have hK1ab := kernelInt_sub_le hα0 hα1.le ha0 hab.le hb0
  have hK1ab0 : 0 ≤ kernelInt α b - kernelInt α a :=
    sub_nonneg.mpr (kernelInt_le_kernelInt hα0 ha0 hab.le)
  have hnorm : ‖m.slope (am2Quad α m.t G) i‖ ≤
      ‖G 0‖ * b ^ (α - 1) / Gamma (α + 1) + A * kernelInt α T +
        B * (cα * lam ^ (-α) * exp (lam * b)) * (b ^ (α - 1) / α) := by
    rw [hslope, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    have h1 : ‖(kernelInt α b - kernelInt α a) • G 0 + ∫ τ in a..b, kernelConv α Hh τ‖ ≤
        (b - a) * b ^ (α - 1) / Gamma (α + 1) * ‖G 0‖ + (A * kernelInt α T * (b - a) +
          B * (cα * lam ^ (-α) * exp (lam * b)) * ((b - a) * b ^ (α - 1) / α)) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ hcell)
      rw [norm_smul, Real.norm_of_nonneg hK1ab0]
      exact mul_le_mul_of_nonneg_right hK1ab (norm_nonneg _)
    calc (b - a)⁻¹ * ‖(kernelInt α b - kernelInt α a) • G 0 + ∫ τ in a..b, kernelConv α Hh τ‖
        ≤ (b - a)⁻¹ * ((b - a) * b ^ (α - 1) / Gamma (α + 1) * ‖G 0‖ + (A * kernelInt α T * (b - a) +
          B * (cα * lam ^ (-α) * exp (lam * b)) * ((b - a) * b ^ (α - 1) / α))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh.le)
      _ = _ := by field_simp; ring
  -- Multiply by the weight.
  have hw0 : 0 ≤ exp (-(lam * b)) * b ^ (1 - α) := by positivity
  have hbb : b ^ (1 - α) * b ^ (α - 1) = 1 := by
    rw [← rpow_add hb0]; simp
  have hexpb : exp (-(lam * b)) * exp (lam * b) = 1 := by rw [← exp_add]; simp
  have hexp1 : exp (-(lam * b)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hbT' : b ^ (1 - α) ≤ T ^ (1 - α) := rpow_le_rpow hb0.le hbT (by linarith)
  have hbα : 0 ≤ b ^ (1 - α) := rpow_nonneg hb0.le _
  calc exp (-(lam * b)) * b ^ (1 - α) * ‖m.slope (am2Quad α m.t G) i‖
      ≤ exp (-(lam * b)) * b ^ (1 - α) * (‖G 0‖ * b ^ (α - 1) / Gamma (α + 1) +
          A * kernelInt α T + B * (cα * lam ^ (-α) * exp (lam * b)) * (b ^ (α - 1) / α)) :=
        mul_le_mul_of_nonneg_left hnorm hw0
    _ = exp (-(lam * b)) * (‖G 0‖ / Gamma (α + 1)) * (b ^ (1 - α) * b ^ (α - 1)) +
          exp (-(lam * b)) * b ^ (1 - α) * (A * kernelInt α T) +
          B * (cα * lam ^ (-α)) / α * (exp (-(lam * b)) * exp (lam * b)) *
            (b ^ (1 - α) * b ^ (α - 1)) := by ring
    _ ≤ 1 * (‖G 0‖ / Gamma (α + 1)) * 1 + 1 * T ^ (1 - α) * (A * kernelInt α T) +
          B * (cα * lam ^ (-α)) / α * 1 * 1 := by
        rw [hbb, hexpb]
        have hG : 0 ≤ ‖G 0‖ / Gamma (α + 1) := by positivity
        have hAK : 0 ≤ A * kernelInt α T := mul_nonneg hA hK1T
        gcongr
    _ = ‖G 0‖ / Gamma (α + 1) + T ^ (1 - α) * (A * kernelInt α T) +
          B * (cα * lam ^ (-α)) / α := by ring

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

set_option linter.unusedSectionVars false

/-- The slope of the data `f(V_k, t_k)` is at most `L + L ‖δ_j V‖`. -/
lemma Mesh.norm_slope_comp_le (m : Mesh T) {f : E → ℝ → E} {Q : Set E} {L : ℝ}
    (hlip : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ L * (‖x - y‖ + |s - r|))
    {V : ℕ → E} (hVQ : ∀ n ≤ m.N, V n ∈ Q) {j : ℕ} (hj : j < m.N) :
    ‖m.slope (fun k => f (V k) (m.t k)) j‖ ≤ L + L * ‖m.slope V j‖ := by
  have hh : 0 < m.h j := m.h_pos hj
  have h1 := hlip (V (j + 1)) (hVQ _ hj) (V j) (hVQ _ hj.le) (m.t (j + 1))
    ⟨m.t_nonneg hj, m.t_le_T hj⟩ (m.t j) ⟨m.t_nonneg hj.le, m.t_le_T hj.le⟩
  have habs : |m.t (j + 1) - m.t j| = m.h j := abs_of_pos hh
  rw [habs] at h1
  simp only [Mesh.slope, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  calc (m.h j)⁻¹ * ‖f (V (j + 1)) (m.t (j + 1)) - f (V j) (m.t j)‖
      ≤ (m.h j)⁻¹ * (L * (‖V (j + 1) - V j‖ + m.h j)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh.le)
    _ = L + L * ((m.h j)⁻¹ * ‖V (j + 1) - V j‖) := by field_simp; ring

/-- Absorption in a finite maximum: if every value is at most `C₀ + κ X` whenever `X` bounds all
values, with `κ ≤ 1/2`, then every value is at most `2 C₀`. -/
lemma absorb_max {N : ℕ} (val : ℕ → ℝ) {C₀ κ : ℝ} (hC₀ : 0 ≤ C₀) (hκ : κ ≤ 1 / 2)
    (h : ∀ X, (∀ j < N, val j ≤ X) → ∀ i < N, val i ≤ C₀ + κ * X) :
    ∀ i < N, val i ≤ 2 * C₀ := by
  intro i hi
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (range N) val ⟨i, Finset.mem_range.mpr hi⟩
  have hall : ∀ j < N, val j ≤ val k := fun j hj => hmax j (Finset.mem_range.mpr hj)
  have hk' := h (val k) hall k (Finset.mem_range.mp hk)
  have hX : val k ≤ 2 * C₀ := by nlinarith
  exact (hall i hi).trans hX

/-- The slope of the AM2 quadrature is the average of `K_α G_0 + K_α * H_h` over the cell. -/
lemma Mesh.slope_am2Quad_eq_average [CompleteSpace E] (m : Mesh T) (hα : 0 < α) (G : ℕ → E)
    {Hh : ℝ → E} (hHh : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), Hh r = m.slope G j)
    {i : ℕ} (hi : i < m.N) :
    m.slope (am2Quad α m.t G) i = (m.t (i + 1) - m.t i)⁻¹ •
      ∫ τ in m.t i..m.t (i + 1), (kernel α τ • G 0 + kernelConv α Hh τ) := by
  have hle : m.t i ≤ m.t (i + 1) := (m.lt_succ i hi).le
  rw [Mesh.slope, Mesh.h, m.am2Quad_succ_sub_eq hα G hHh hi, intervalIntegral.integral_add
    ((intervalIntegrable_kernel_self_am2 hα _ _).smul_continuousOn continuousOn_const)
    (m.intervalIntegrable_kernelConv_cell hα hHh hi), intervalIntegral.integral_smul_const,
    integral_kernel_self hα (m.t_nonneg hi.le) hle]

/-- **Equicontinuity of the slopes of the AM2 quadrature away from zero.** If the slopes of
the data satisfy `‖H_j‖ ≤ C_H r^{α-1}` on cell `j`, every step is at most `ρ`, and the
modulus `‖G_0‖ |K_α(τ') - K_α(τ)| + C_H (Γ(α)/Γ(2α) |τ^{2α-1} - τ'^{2α-1}| + 2δ^{α-1} K_{α+1}(τ' - τ))`
is at most `ε` for `δ ≤ τ ≤ τ' ≤ min(τ + ρ, T)`, then slopes on cells starting after `δ` at
distance at most `ρ` differ by at most `3ε`. -/
theorem Mesh.norm_slope_am2Quad_sub_le [CompleteSpace E] (m : Mesh T) (hα0 : 0 < α)
    (hα1 : α < 1) (G : ℕ → E) {CH δ ρ ε : ℝ} (hCH : 0 ≤ CH) (hδ : 0 < δ)
    (hH : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), 0 < r → ‖m.slope G j‖ ≤ CH * r ^ (α - 1))
    (hstep : ∀ i < m.N, m.h i ≤ ρ)
    (hmod : ∀ τ ∈ Icc δ T, ∀ τ' ∈ Icc δ T, τ ≤ τ' → τ' - τ ≤ ρ →
      ‖G 0‖ * |kernel α τ' - kernel α τ| + CH * (Gamma α / Gamma (2 * α) *
        |τ ^ (2 * α - 1) - τ' ^ (2 * α - 1)| + 2 * δ ^ (α - 1) * kernelInt α (τ' - τ)) ≤ ε)
    {i j : ℕ} (hi : i < m.N) (hj : j < m.N) (hδi : δ ≤ m.t i) (hδj : δ ≤ m.t j)
    (hij : |m.t i - m.t j| ≤ ρ) :
    ‖m.slope (am2Quad α m.t G) i - m.slope (am2Quad α m.t G) j‖ ≤ 3 * ε := by
  obtain ⟨Hh, hHh⟩ := m.exists_cellFun (m.slope G)
  set Φ : ℝ → E := fun τ => kernel α τ • G 0 + kernelConv α Hh τ with hΦ
  have hHh' : ∀ r ∈ Ioo 0 T, ‖Hh r‖ ≤ CH * r ^ (α - 1) := m.norm_cellFun_le hHh hH
  -- The modulus of `Φ` on `[δ, T]`.
  have hΦmod : ∀ τ ∈ Icc δ T, ∀ τ' ∈ Icc δ T, τ ≤ τ' → τ' - τ ≤ ρ → ‖Φ τ' - Φ τ‖ ≤ ε := by
    intro τ hτ τ' hτ' hle hρ
    have hτ0 : 0 < τ := hδ.trans_le hτ.1
    have hconv := m.norm_kernelConv_sub_le hα0 hα1 hHh hCH hHh' hτ0 hle hτ'.2
    have hpow : τ ^ (α - 1) ≤ δ ^ (α - 1) := rpow_le_rpow_of_nonpos hδ hτ.1 (by linarith)
    have hK1 : 0 ≤ kernelInt α (τ' - τ) := kernelInt_nonneg hα0 (by linarith)
    have hdiff : Φ τ' - Φ τ = (kernel α τ' - kernel α τ) • G 0 +
        (kernelConv α Hh τ' - kernelConv α Hh τ) := by
      simp only [hΦ, sub_smul]; abel
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h2 : CH * (Gamma α / Gamma (2 * α) * |τ ^ (2 * α - 1) - τ' ^ (2 * α - 1)| +
        2 * τ ^ (α - 1) * kernelInt α (τ' - τ)) ≤ CH * (Gamma α / Gamma (2 * α) *
        |τ ^ (2 * α - 1) - τ' ^ (2 * α - 1)| + 2 * δ ^ (α - 1) * kernelInt α (τ' - τ)) := by
      gcongr
    have := hmod τ hτ τ' hτ' hle hρ
    rw [mul_comm] at this
    linarith
  -- Each slope is within `ε` of `Φ` at the left node.
  have havg : ∀ k < m.N, δ ≤ m.t k → ‖m.slope (am2Quad α m.t G) k - Φ (m.t k)‖ ≤ ε := by
    intro k hk hδk
    have hlt := m.lt_succ k hk
    rw [m.slope_am2Quad_eq_average hα0 G hHh hk]
    apply norm_average_sub_le hlt
    · exact ((intervalIntegrable_kernel_self_am2 hα0 _ _).smul_continuousOn continuousOn_const).add
        (m.intervalIntegrable_kernelConv_cell hα0 hHh hk)
    · intro τ hτ
      have hstepk := hstep k hk
      simp only [Mesh.h] at hstepk
      exact hΦmod (m.t k) ⟨hδk, m.t_le_T hk.le⟩ τ ⟨hδk.trans hτ.1, hτ.2.trans (m.t_le_T hk)⟩
        hτ.1 (by linarith [hτ.2])
  have hnode : ‖Φ (m.t i) - Φ (m.t j)‖ ≤ ε := by
    rcases le_total (m.t i) (m.t j) with h | h
    · rw [norm_sub_rev]
      exact hΦmod _ ⟨hδi, m.t_le_T hi.le⟩ _ ⟨hδj, m.t_le_T hj.le⟩ h
        (by rw [abs_le] at hij; linarith [hij.1])
    · exact hΦmod _ ⟨hδj, m.t_le_T hj.le⟩ _ ⟨hδi, m.t_le_T hi.le⟩ h
        (by rw [abs_le] at hij; linarith [hij.2])
  have e1 := havg i hi hδi
  have e2 := havg j hj hδj
  calc ‖m.slope (am2Quad α m.t G) i - m.slope (am2Quad α m.t G) j‖
      = ‖(m.slope (am2Quad α m.t G) i - Φ (m.t i)) + (Φ (m.t i) - Φ (m.t j)) -
          (m.slope (am2Quad α m.t G) j - Φ (m.t j))‖ := by congr 1; abel
    _ ≤ ‖m.slope (am2Quad α m.t G) i - Φ (m.t i)‖ + ‖Φ (m.t i) - Φ (m.t j)‖ +
          ‖m.slope (am2Quad α m.t G) j - Φ (m.t j)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ ε + ε + ε := by gcongr
    _ = 3 * ε := by ring

/-- For each `δ > 0`, the modulus in `Mesh.norm_slope_am2Quad_sub_le` can be made small by
choosing `ρ` small. -/
lemma exists_modulus_small (hα0 : 0 < α) (hα1 : α < 1) (g0 : ℝ) (CH : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ τ ∈ Icc δ T, ∀ τ' ∈ Icc δ T, τ ≤ τ' → τ' - τ ≤ ρ →
      |g0| * |kernel α τ' - kernel α τ| + |CH| * (Gamma α / Gamma (2 * α) *
        |τ ^ (2 * α - 1) - τ' ^ (2 * α - 1)| + 2 * δ ^ (α - 1) * kernelInt α (τ' - τ)) ≤ ε := by
  have hK : UniformContinuousOn (fun τ => kernel α τ) (Icc δ T) := by
    apply isCompact_Icc.uniformContinuousOn_of_continuous
    intro τ hτ
    exact (((continuousAt_id).rpow_const (Or.inl (by linarith [hτ.1] : τ ≠ 0))).div_const
      _).continuousWithinAt
  have hP : UniformContinuousOn (fun τ : ℝ => τ ^ (2 * α - 1)) (Icc δ T) := by
    apply isCompact_Icc.uniformContinuousOn_of_continuous
    intro τ hτ
    exact (continuousAt_rpow_const τ _ (Or.inl (by linarith [hτ.1]))).continuousWithinAt
  set B := Gamma α / Gamma (2 * α) with hB
  have hB0 : 0 ≤ B := div_nonneg (Gamma_pos_of_pos hα0).le (Gamma_pos_of_pos (by linarith)).le
  set ε' := ε / (3 * (|g0| + 1) * (|CH| + 1) * (B + 1) * (2 * δ ^ (α - 1) + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨d1, hd1, hK'⟩ := Metric.uniformContinuousOn_iff.mp hK ε' hε'0
  obtain ⟨d2, hd2, hP'⟩ := Metric.uniformContinuousOn_iff.mp hP ε' hε'0
  -- `K_{α+1}` is continuous at `0` with value `0`.
  have hK1 : Tendsto (kernelInt α) (𝓝 0) (𝓝 0) := by
    have := (continuous_kernelInt hα0).tendsto 0
    rwa [kernelInt_zero hα0] at this
  obtain ⟨d3, hd3, hK1'⟩ := Metric.tendsto_nhds_nhds.mp hK1 ε' hε'0
  refine ⟨min (min d1 d2) d3 / 2, by positivity, ?_⟩
  intro τ hτ τ' hτ' hle hρ
  have hd : τ' - τ < min (min d1 d2) d3 := by
    have : 0 < min (min d1 d2) d3 := by positivity
    linarith
  have hdist : dist τ' τ < d1 := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    exact hd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdist2 : dist τ τ' < d2 := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    have := hd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hdist3 : dist (τ' - τ) 0 < d3 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
    exact hd.trans_le (min_le_right _ _)
  have e1 : |kernel α τ' - kernel α τ| ≤ ε' := by
    have := hK' τ' hτ' τ hτ hdist
    rw [Real.dist_eq] at this
    exact this.le
  have e2 : |τ ^ (2 * α - 1) - τ' ^ (2 * α - 1)| ≤ ε' := by
    have := hP' τ hτ τ' hτ' hdist2
    rw [Real.dist_eq] at this
    exact this.le
  have e3 : kernelInt α (τ' - τ) ≤ ε' := by
    have := hK1' hdist3
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  have hK1n : 0 ≤ kernelInt α (τ' - τ) := kernelInt_nonneg hα0 (by linarith)
  have hδp : 0 ≤ δ ^ (α - 1) := rpow_nonneg hδ.le _
  have hg0 : 0 ≤ |g0| := abs_nonneg _
  have hCH : 0 ≤ |CH| := abs_nonneg _
  calc |g0| * |kernel α τ' - kernel α τ| + |CH| * (B * |τ ^ (2 * α - 1) - τ' ^ (2 * α - 1)| +
        2 * δ ^ (α - 1) * kernelInt α (τ' - τ))
      ≤ (|g0| + 1) * ε' + (|CH| + 1) * ((B + 1) * ε' + (2 * δ ^ (α - 1) + 1) * ε') := by
        gcongr
        · linarith
        · linarith
        · nlinarith
        · nlinarith
    _ ≤ 3 * ((|g0| + 1) * (|CH| + 1) * (B + 1) * (2 * δ ^ (α - 1) + 1)) * ε' := by
        set a := |g0| + 1
        set c := |CH| + 1
        set b := B + 1
        set d := 2 * δ ^ (α - 1) + 1
        have ha : 1 ≤ a := by simp only [a]; linarith
        have hc : 1 ≤ c := by simp only [c]; linarith
        have hb : 1 ≤ b := by simp only [b]; linarith
        have hd : 1 ≤ d := by simp only [d]; linarith
        have hcbd : 1 ≤ c * b * d := one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hc hb) hd
        have had : 1 ≤ a * d := one_le_mul_of_one_le_of_one_le ha hd
        have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
        have k1 : a * 1 ≤ a * (c * b * d) := mul_le_mul_of_nonneg_left hcbd (by linarith)
        have k2 : c * b * 1 ≤ c * b * (a * d) :=
          mul_le_mul_of_nonneg_left had (by nlinarith)
        have k3 : c * d * 1 ≤ c * d * (a * b) :=
          mul_le_mul_of_nonneg_left hab (by nlinarith)
        have hsum : a + c * b + c * d ≤ 3 * (a * c * b * d) := by nlinarith
        calc a * ε' + c * (b * ε' + d * ε') = (a + c * b + c * d) * ε' := by ring
          _ ≤ 3 * (a * c * b * d) * ε' := mul_le_mul_of_nonneg_right hsum hε'0.le
    _ = ε := by rw [hε']; field_simp

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

set_option linter.unusedSectionVars false

/-- A slope bound `t_{i+1}^{1-α} ‖δ_i V‖ ≤ C₁` bounds the slopes of the data `f(V_k, t_k)` by
`C_H r^{α-1}` on each cell. -/
lemma Mesh.data_slope_le_of_slopeBound (m : Mesh T) (hα1 : α < 1) {f : E → ℝ → E} {Q : Set E}
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ L * (‖x - y‖ + |s - r|))
    {V : ℕ → E} (hVQ : ∀ n ≤ m.N, V n ∈ Q) {C₁ : ℝ} (hC₁ : SlopeBound α m V C₁) :
    ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), 0 < r →
      ‖m.slope (fun k => f (V k) (m.t k)) j‖ ≤
        (L * T ^ (1 - α) + L * max C₁ 0) * r ^ (α - 1) := by
  intro j hj r hr hr0
  have hb0 : 0 < m.t (j + 1) := hr0.trans_le hr.2.le
  have hbT : m.t (j + 1) ≤ T := m.t_le_T hj
  have hone : m.t (j + 1) ^ (1 - α) * m.t (j + 1) ^ (α - 1) = 1 := by
    rw [← rpow_add hb0]; simp
  have hpow : m.t (j + 1) ^ (α - 1) ≤ r ^ (α - 1) :=
    rpow_le_rpow_of_nonpos hr0 hr.2.le (by linarith)
  have hp0 : 0 ≤ m.t (j + 1) ^ (α - 1) := rpow_nonneg hb0.le _
  have hTb : 1 ≤ T ^ (1 - α) * m.t (j + 1) ^ (α - 1) :=
    calc (1 : ℝ) = m.t (j + 1) ^ (1 - α) * m.t (j + 1) ^ (α - 1) := hone.symm
      _ ≤ T ^ (1 - α) * m.t (j + 1) ^ (α - 1) :=
          mul_le_mul_of_nonneg_right (rpow_le_rpow hb0.le hbT (by linarith)) hp0
  have hs : ‖m.slope V j‖ ≤ max C₁ 0 * m.t (j + 1) ^ (α - 1) := by
    have h1 := hC₁ j hj
    calc ‖m.slope V j‖ = m.t (j + 1) ^ (α - 1) * (m.t (j + 1) ^ (1 - α) * ‖m.slope V j‖) := by
          rw [← mul_assoc, mul_comm (m.t (j + 1) ^ (α - 1)), hone, one_mul]
      _ ≤ m.t (j + 1) ^ (α - 1) * max C₁ 0 :=
          mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) hp0
      _ = max C₁ 0 * m.t (j + 1) ^ (α - 1) := mul_comm _ _
  have h2 := m.norm_slope_comp_le hlip hVQ hj
  have hC : 0 ≤ max C₁ 0 := le_max_right _ _
  calc ‖m.slope (fun k => f (V k) (m.t k)) j‖ ≤ L + L * ‖m.slope V j‖ := h2
    _ ≤ L * (T ^ (1 - α) * m.t (j + 1) ^ (α - 1)) + L * (max C₁ 0 * m.t (j + 1) ^ (α - 1)) :=
        add_le_add (le_mul_of_one_le_right hL hTb) (mul_le_mul_of_nonneg_left hs hL)
    _ = (L * T ^ (1 - α) + L * max C₁ 0) * m.t (j + 1) ^ (α - 1) := by ring
    _ ≤ (L * T ^ (1 - α) + L * max C₁ 0) * r ^ (α - 1) := by
        apply mul_le_mul_of_nonneg_left hpow
        have := rpow_nonneg (m.T_nonneg) (1 - α)
        positivity

/-- AM2 values are the AM2 quadrature of their data. -/
lemma IsAM2Solution.eq_am2Quad {m : Mesh T} {f : E → ℝ → E} {u0 : E} {U : ℕ → E}
    (hU : IsAM2Solution α m f u0 U) :
    ∀ k ≤ m.N, U k = u0 + am2Quad α m.t (fun j => f (U j) (m.t j)) k := by
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [am2Quad_zero, add_zero, hU.1]
  · rw [hU.2 k hk0 hk, add_assoc, am2Sum_add_eq_am2Quad]

/-- If `U_k = u₀ + M_k` for all `k ≤ N`, the slopes of `U` and `M` agree. -/
lemma Mesh.slope_eq_of_eq_add (m : Mesh T) {U M : ℕ → E} {u0 : E}
    (h : ∀ k ≤ m.N, U k = u0 + M k) {i : ℕ} (hi : i < m.N) : m.slope U i = m.slope M i := by
  simp only [Mesh.slope]
  rw [h (i + 1) hi, h i hi.le, add_sub_add_left_eq_sub]

set_option maxHeartbeats 400000 in
/-- **Theorem 6.9, slope bound.** AM2 slopes satisfy the weighted bound for all sufficiently
small steps. -/
theorem am2_slopeBound_eventually [CompleteSpace E] (hα0 : 0 < α) (hα1 : α < 1)
    {f : E → ℝ → E} {u0 : E} {Q : Set E} (hQ : Convex ℝ Q) (hQb : Bornology.IsBounded Q)
    (hreg : RegHyp f Q T) (hu0Q : u0 ∈ Q) {ms : ℕ → Mesh T} {U : ℕ → ℕ → E}
    (hrefine : Refining ms) (hU : ∀ ℓ, IsAM2Solution α (ms ℓ) f u0 (U ℓ))
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, U ℓ n ∈ Q) :
    ∃ C, ∀ᶠ ℓ in atTop, SlopeBound α (ms ℓ) (U ℓ) C := by
  have hT0 : 0 ≤ T := (ms 0).T_nonneg
  obtain ⟨L, hL, hlip⟩ := hreg.exists_lipschitz_am2 hQ
  obtain ⟨Fb, hFb0, hFb⟩ := hreg.exists_bound hQ hQb hu0Q hT0
  set cα := 2 * (1 + 1 / Gamma (α + 1)) with hcα
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  have hcα0 : 0 < cα := by positivity
  set lam := (4 * L * cα / α) ^ (1 / α) with hlam
  have hlam0 : 0 < lam := rpow_pos_of_pos (by positivity) _
  have hlampow : lam ^ (-α) = α / (4 * L * cα) := by
    rw [hlam, ← rpow_mul (by positivity), show 1 / α * -α = -1 by field_simp, rpow_neg_one,
      inv_div]
  set C₀ := Fb / Gamma (α + 1) + T ^ (1 - α) * (L * kernelInt α T) with hC₀
  have hK1T : 0 ≤ kernelInt α T := kernelInt_nonneg hα0 hT0
  have hC₀0 : 0 ≤ C₀ := by
    have := rpow_nonneg hT0 (1 - α)
    positivity
  refine ⟨exp (lam * T) * (2 * C₀), ?_⟩
  filter_upwards [hrefine (log 2 / lam) (div_pos (log_pos one_lt_two) hlam0)] with ℓ hstep
  set m := ms ℓ
  set V := U ℓ
  set G : ℕ → E := fun k => f (V k) (m.t k) with hG
  have hVq := (hU ℓ).eq_am2Quad
  have hslopeV : ∀ i < m.N, m.slope V i = m.slope (am2Quad α m.t G) i :=
    fun i hi => m.slope_eq_of_eq_add hVq hi
  set val : ℕ → ℝ := fun i => exp (-(lam * m.t (i + 1))) * m.t (i + 1) ^ (1 - α) *
    ‖m.slope V i‖ with hval
  have hV0 : V 0 = u0 := (hU ℓ).1
  have hG0 : ‖G 0‖ ≤ Fb := by
    simp only [hG, hV0, m.t_zero]
    exact hFb u0 hu0Q 0 ⟨le_rfl, hT0⟩
  have habs := absorb_max (N := m.N) val hC₀0 (κ := 1 / 2) le_rfl (by
    intro X hX i hi
    have hX0 : 0 ≤ X := (mul_nonneg (mul_nonneg (exp_pos _).le
      (rpow_nonneg (m.t_nonneg hi) _)) (norm_nonneg _) : 0 ≤ val i).trans (hX i hi)
    have hH : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), 0 < r →
        ‖m.slope G j‖ ≤ L + 2 * L * X * (exp (lam * r) * r ^ (α - 1)) := by
      intro j hj r hr hr0
      have hb0 : 0 < m.t (j + 1) := hr0.trans_le hr.2.le
      have hone : m.t (j + 1) ^ (1 - α) * m.t (j + 1) ^ (α - 1) = 1 := by
        rw [← rpow_add hb0]; simp
      have hexp1 : exp (-(lam * m.t (j + 1))) * exp (lam * m.t (j + 1)) = 1 := by
        rw [← exp_add]; simp
      have hsV : ‖m.slope V j‖ ≤ X * (exp (lam * m.t (j + 1)) * m.t (j + 1) ^ (α - 1)) := by
        have h1 := hX j hj
        have hw : 0 ≤ exp (lam * m.t (j + 1)) * m.t (j + 1) ^ (α - 1) := by positivity
        calc ‖m.slope V j‖ = (exp (lam * m.t (j + 1)) * m.t (j + 1) ^ (α - 1)) * val j := by
              simp only [hval]
              calc ‖m.slope V j‖ = (exp (-(lam * m.t (j + 1))) * exp (lam * m.t (j + 1))) *
                    (m.t (j + 1) ^ (1 - α) * m.t (j + 1) ^ (α - 1)) * ‖m.slope V j‖ := by
                    rw [hexp1, hone]; ring
                _ = _ := by ring
          _ ≤ (exp (lam * m.t (j + 1)) * m.t (j + 1) ^ (α - 1)) * X :=
              mul_le_mul_of_nonneg_left h1 hw
          _ = X * (exp (lam * m.t (j + 1)) * m.t (j + 1) ^ (α - 1)) := mul_comm _ _
      have hstepj := hstep j hj
      simp only [Mesh.h] at hstepj
      have he : exp (lam * m.t (j + 1)) ≤ 2 * exp (lam * r) := by
        have : lam * m.t (j + 1) ≤ lam * r + log 2 := by
          have h1 : m.t (j + 1) - r ≤ log 2 / lam := by linarith [hr.1]
          have h2 := mul_le_mul_of_nonneg_left h1 hlam0.le
          rw [mul_div_cancel₀ _ hlam0.ne'] at h2
          linarith
        calc exp (lam * m.t (j + 1)) ≤ exp (lam * r + log 2) := exp_le_exp.mpr this
          _ = 2 * exp (lam * r) := by rw [exp_add, exp_log two_pos]; ring
      have hp : m.t (j + 1) ^ (α - 1) ≤ r ^ (α - 1) :=
        rpow_le_rpow_of_nonpos hr0 hr.2.le (by linarith)
      have h2 := m.norm_slope_comp_le hlip (hUQ ℓ) hj
      calc ‖m.slope G j‖ ≤ L + L * ‖m.slope V j‖ := h2
        _ ≤ L + L * (X * (exp (lam * m.t (j + 1)) * m.t (j + 1) ^ (α - 1))) := by gcongr
        _ ≤ L + L * (X * ((2 * exp (lam * r)) * r ^ (α - 1))) := by gcongr
        _ = L + 2 * L * X * (exp (lam * r) * r ^ (α - 1)) := by ring
    have hq := m.slope_am2Quad_weighted_le hα0 hα1 G hL.le (by positivity) hlam0 hH hi
    rw [← hslopeV i hi] at hq
    calc val i ≤ ‖G 0‖ / Gamma (α + 1) + T ^ (1 - α) * (L * kernelInt α T) +
          2 * L * X * (cα * lam ^ (-α)) / α := hq
      _ ≤ Fb / Gamma (α + 1) + T ^ (1 - α) * (L * kernelInt α T) +
          2 * L * X * (cα * lam ^ (-α)) / α := by gcongr
      _ = C₀ + 1 / 2 * X := by
          rw [hlampow, hC₀]
          field_simp
          ring)
  intro i hi
  have hb0 : 0 < m.t (i + 1) := (m.t_nonneg hi.le).trans_lt (m.lt_succ i hi)
  have hexp1 : exp (lam * m.t (i + 1)) * exp (-(lam * m.t (i + 1))) = 1 := by
    rw [← exp_add]; simp
  calc m.t (i + 1) ^ (1 - α) * ‖m.slope V i‖ = exp (lam * m.t (i + 1)) * val i := by
        simp only [hval]
        rw [← mul_assoc, ← mul_assoc, hexp1, one_mul]
    _ ≤ exp (lam * T) * (2 * C₀) := by
        apply mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (m.t_le_T hi) hlam0.le))
          (habs i hi) (mul_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg (m.t_nonneg hi) _))
            (norm_nonneg _)) (exp_pos _).le

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Consequences of (Sol_1): `u` is differentiable on `(0, T)`, `|u'(s)| ≤ C s^{α-1}`, and
`u'` is uniformly continuous on `(δ, T)` for each `δ > 0`. -/
lemma regularity_consequences {u : ℝ → E} (hsol : SolutionRegularity 1 α T u) :
    (∀ s ∈ Ioo 0 T, DifferentiableAt ℝ u s) ∧
      (∃ C, ∀ s ∈ Ioo 0 T, ‖deriv u s‖ ≤ C * s ^ (α - 1)) ∧
      (∀ δ > 0, UniformContinuousOn (deriv u) (Ioo δ T)) := by
  obtain ⟨hC1, C, hC⟩ := hsol
  have hnhds : ∀ s ∈ Ioo 0 T, Ioc 0 T ∈ 𝓝 s := fun s hs =>
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Ioc_self
  have hdiff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ u s := fun s hs =>
    ((hC1.differentiableOn (by norm_num)) s (Ioo_subset_Ioc_self hs)).differentiableAt
      (hnhds s hs)
  have hderiv_eq : ∀ s ∈ Ioo 0 T, deriv u s = derivWithin u (Ioc 0 T) s := fun s hs =>
    (derivWithin_of_mem_nhds (hnhds s hs)).symm
  refine ⟨hdiff, ⟨C, fun s hs => ?_⟩, fun δ hδ => ?_⟩
  · have := hC 1 le_rfl le_rfl s (Ioo_subset_Ioc_self hs)
    rw [iteratedDerivWithin_one, Nat.cast_one] at this
    rw [hderiv_eq s hs]
    exact this
  · have hcont : ContinuousOn (derivWithin u (Ioc 0 T)) (Ioc 0 T) :=
      hC1.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 T) (by norm_num)
    have huc : UniformContinuousOn (derivWithin u (Ioc 0 T)) (Icc δ T) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (hcont.mono (fun x hx => ⟨hδ.trans_le hx.1, hx.2⟩))
    rw [Metric.uniformContinuousOn_iff] at huc ⊢
    intro ε hε
    obtain ⟨d, hd, hd'⟩ := huc ε hε
    refine ⟨d, hd, fun x hx y hy hxy => ?_⟩
    have hx' : x ∈ Ioo 0 T := ⟨hδ.trans hx.1, hx.2⟩
    have hy' : y ∈ Ioo 0 T := ⟨hδ.trans hy.1, hy.2⟩
    rw [hderiv_eq x hx', hderiv_eq y hy']
    exact hd' x ⟨hx.1.le, hx.2.le⟩ y ⟨hy.1.le, hy.2.le⟩ hxy

/-- **Nodal convergence of AM2** on a refining family, from consistency and the 0-stability
of Theorem 5.3. -/
theorem am2_nodal_convergence (hα0 : 0 < α) {f : E → ℝ → E} {u0 : E} {u : ℝ → E}
    {Q : Set E} (hQ : Convex ℝ Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T} {U : ℕ → ℕ → E} (hrefine : Refining ms)
    (hU : ∀ ℓ, IsAM2Solution α (ms ℓ) f u0 (U ℓ)) (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, U ℓ n ∈ Q) :
    ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ n ≤ (ms ℓ).N, ‖U ℓ n - u ((ms ℓ).t n)‖ ≤ η := by
  intro η hη
  have hT0 : 0 ≤ T := (ms 0).T_nonneg
  obtain ⟨L, hL, hlip⟩ := hreg.exists_lipschitz_am2 hQ
  have hlip' : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy s hs
    have := hlip x hx y hy s hs s hs
    simpa using this
  obtain ⟨L', hL', fh, hfh, hfhlip⟩ := exists_lipschitz_extension hL.le hT0 hlip'
  obtain ⟨Cs, hCs⟩ := am2_zeroStable (T := T) (E := E) hα0 hL' (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨_, hgc, hvol⟩ := hu
  set g : ℝ → E := fun s => f (u s) s with hg
  have hguc : UniformContinuousOn g (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hgc
  set K := kernelInt α T with hK
  have hK0 : 0 ≤ K := kernelInt_nonneg hα0 hT0
  set ε := η / ((|Cs| + 1) * (K + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.mp hguc ε hε0
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  set hm := min (d / 2) (1 / 2 * (Gamma (α + 2) / L') ^ (1 / α)) with hhm
  have hm0 : 0 < hm := by
    have : 0 < (Gamma (α + 2) / L') ^ (1 / α) := rpow_pos_of_pos (by positivity) _
    positivity
  filter_upwards [hrefine hm hm0] with ℓ hstep
  set m := ms ℓ
  intro n hn
  have hstab := hCs m fh u0 univ (fun i hi => (hstep i hi).trans (min_le_right _ _))
    (fun x _ y _ s => hfhlip x y s)
  set W : ℕ → E := fun k => u (m.t k) with hW
  set Φ : ℕ → (ℕ → E) → E := fun k V => am2Sum α m.t fh V k + am2Weight α m.t k k • fh (V k) (m.t k)
    with hΦ
  set δ : ℕ → E := fun k => W k - (u0 + Φ k W) with hδ
  have hW0 : W 0 = u0 := by
    have := hvol 0 ⟨le_rfl, hT0⟩
    simp only [intervalIntegral.integral_same, add_zero] at this
    simp only [hW, m.t_zero, this]
  have hfhU : ∀ j ≤ m.N, fh (U ℓ j) (m.t j) = f (U ℓ j) (m.t j) := fun j hj =>
    hfh _ (hUQ ℓ j hj) _ ⟨m.t_nonneg hj, m.t_le_T hj⟩
  have hfhW : ∀ j ≤ m.N, fh (W j) (m.t j) = g (m.t j) := fun j hj =>
    hfh _ (huQ _ ⟨m.t_nonneg hj, m.t_le_T hj⟩) _ ⟨m.t_nonneg hj, m.t_le_T hj⟩
  have hUs : ∀ k, 1 ≤ k → k ≤ m.N → U ℓ k = u0 + Φ k (U ℓ) := by
    intro k hk1 hkN
    rw [(hU ℓ).2 k hk1 hkN, add_assoc]
    congr 1
    simp only [hΦ, am2Sum]
    rw [hfhU k hkN]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => by
      rw [hfhU j (by have := Finset.mem_range.mp hj; omega)])
  have hWs : ∀ k, 1 ≤ k → k ≤ m.N → W k = u0 + Φ k W + δ k := fun k _ _ =>
    (add_sub_cancel _ _).symm
  have hδb : ∀ k, 1 ≤ k → k ≤ m.N → ‖δ k‖ ≤ K * ε := by
    intro k _ hkN
    have hΦW : Φ k W = am2Quad α m.t (fun j => g (m.t j)) k := by
      simp only [hΦ]
      rw [am2Sum_add_eq_am2Quad]
      simp only [am2Quad]
      exact Finset.sum_congr rfl (fun j hj => by
        rw [hfhW j (by have := Finset.mem_range.mp hj; omega)])
    have hres := m.norm_am2_residual_le hα0 hgc hkN
      (hvol (m.t k) ⟨m.t_nonneg hkN, m.t_le_T hkN⟩) (ε := ε) (fun i hi s hs => by
        have hiN : i < m.N := by omega
        have hsT : s ∈ Icc 0 T := ⟨(m.t_nonneg hiN.le).trans hs.1, hs.2.trans (m.t_le_T hiN)⟩
        have hstepi := (hstep i hiN).trans (min_le_left _ _)
        simp only [Mesh.h] at hstepi
        constructor
        · have := hd' s hsT (m.t i) ⟨m.t_nonneg hiN.le, m.t_le_T hiN.le⟩
            (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2])
          rw [dist_eq_norm] at this
          exact this.le
        · have := hd' s hsT (m.t (i + 1)) ⟨m.t_nonneg hiN, m.t_le_T hiN⟩
            (by rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1])
          rw [dist_eq_norm] at this
          exact this.le)
    have hδk : δ k = -(u0 + am2Quad α m.t (fun j => g (m.t j)) k - u (m.t k)) := by
      show W k - (u0 + Φ k W) = _
      rw [hΦW]
      simp only [hW]
      abel
    rw [hδk, norm_neg]
    exact hres.trans (mul_le_mul_of_nonneg_right
      (kernelInt_le_kernelInt hα0 (m.t_nonneg hkN) (m.t_le_T hkN)) hε0.le)
  have hfinal := hstab (U ℓ) W δ (K * ε) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (hU ℓ).1 hW0 hUs hWs hδb (by positivity) n hn
  calc ‖U ℓ n - u (m.t n)‖ ≤ Cs * (K * ε) := hfinal
    _ ≤ |Cs| * (K * ε) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ η := by
        have h2 : 0 < (|Cs| + 1) * (K + 1) := by positivity
        have h1 : |Cs| * K ≤ (|Cs| + 1) * (K + 1) := by nlinarith [abs_nonneg Cs]
        rw [hε, ← mul_assoc, mul_div_assoc', div_le_iff₀ h2]
        nlinarith [mul_le_mul_of_nonneg_right h1 hη.le]

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

set_option linter.unusedSectionVars false

lemma Mesh.N_eq_zero_of_T_eq_zero (m : Mesh T) (hT : T = 0) : m.N = 0 := by
  by_contra h
  have := m.t_lt_t (Nat.pos_of_ne_zero h) le_rfl
  rw [m.t_zero, m.t_last] at this
  linarith

/-- Near zero, the slope of the AM2 quadrature minus the slope of `K_{α+1} G_0` satisfies
`t_{i+1}^{1-α} ‖δ_i M - ⟨K_α⟩_i G_0‖ ≤ C_H Γ(α)/(α Γ(2α)) t_{i+1}^α`. -/
lemma Mesh.weighted_slope_am2Quad_sub_leading_le [CompleteSpace E] (m : Mesh T) (hα0 : 0 < α)
    (hα1 : α < 1) (G : ℕ → E) {CH : ℝ} (hCH : 0 ≤ CH)
    (hH : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), 0 < r → ‖m.slope G j‖ ≤ CH * r ^ (α - 1))
    {i : ℕ} (hi : i < m.N) :
    m.t (i + 1) ^ (1 - α) * ‖m.slope (am2Quad α m.t G) i -
      ((m.t (i + 1) - m.t i)⁻¹ * (kernelInt α (m.t (i + 1)) - kernelInt α (m.t i))) • G 0‖ ≤
      CH * (Gamma α / Gamma (2 * α)) / α * m.t (i + 1) ^ α := by
  obtain ⟨Hh, hHh⟩ := m.exists_cellFun (m.slope G)
  set a := m.t i with ha
  set b := m.t (i + 1) with hb
  set B := Gamma α / Gamma (2 * α) with hB
  have hB0 : 0 ≤ B := div_nonneg (Gamma_pos_of_pos hα0).le (Gamma_pos_of_pos (by linarith)).le
  have hab : a < b := m.lt_succ i hi
  have ha0 : 0 ≤ a := m.t_nonneg hi.le
  have hb0 : 0 < b := ha0.trans_lt hab
  have hbT : b ≤ T := m.t_le_T hi
  have hh : 0 < b - a := sub_pos.mpr hab
  have hHh' : ∀ r ∈ Ioo 0 T, ‖Hh r‖ ≤ CH * r ^ (α - 1) := m.norm_cellFun_le hHh hH
  have hconv : ∀ τ ∈ Ioo a b, ‖kernelConv α Hh τ‖ ≤ CH * B * b ^ α * τ ^ (α - 1) := by
    intro τ hτ
    have hτ0 : 0 < τ := ha0.trans_lt hτ.1
    have hτT : τ ≤ T := hτ.2.le.trans hbT
    have hint := (intervalIntegrable_kernel_mul_rpow hα0 hτ0 (β := α - 1) (by linarith)
      (ψ := fun _ => CH) continuousOn_const)
    have h1 := m.norm_kernelConv_le hα0 hHh ⟨hτ0.le, hτT⟩ hint
      (fun r hr => hHh' r ⟨hr.1, hr.2.trans_le hτT⟩)
    have h2 : ∫ r in (0 : ℝ)..τ, kernel α (τ - r) * (CH * r ^ (α - 1)) = CH * (B * τ ^ (2 * α - 1)) := by
      rw [← integral_kernel_mul_rpow_self hα0 hτ0, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r _
      ring
    have h3 : τ ^ (2 * α - 1) = τ ^ α * τ ^ (α - 1) := by
      rw [← rpow_add hτ0]; ring_nf
    have h4 : τ ^ α ≤ b ^ α := rpow_le_rpow hτ0.le hτ.2.le hα0.le
    rw [h2, h3] at h1
    calc ‖kernelConv α Hh τ‖ ≤ CH * (B * (τ ^ α * τ ^ (α - 1))) := h1
      _ ≤ CH * (B * (b ^ α * τ ^ (α - 1))) := by
          have := rpow_nonneg hτ0.le (α - 1)
          gcongr
      _ = CH * B * b ^ α * τ ^ (α - 1) := by ring
  have hint := m.intervalIntegrable_kernelConv_cell hα0 hHh hi
  have hrp : IntervalIntegrable (fun τ : ℝ => τ ^ (α - 1)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hcell : ‖∫ τ in a..b, kernelConv α Hh τ‖ ≤ CH * B * b ^ α * ((b - a) * b ^ (α - 1) / α) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab.le).trans ?_
    calc ∫ τ in a..b, ‖kernelConv α Hh τ‖ ≤ ∫ τ in a..b, CH * B * b ^ α * τ ^ (α - 1) :=
          intervalIntegral.integral_mono_on_of_le_Ioo hab.le hint.norm (hrp.const_mul _) hconv
      _ = CH * B * b ^ α * ∫ τ in a..b, τ ^ (α - 1) := intervalIntegral.integral_const_mul _ _
      _ ≤ CH * B * b ^ α * ((b - a) * b ^ (α - 1) / α) := by
          have := rpow_nonneg hb0.le α
          gcongr
          exact integral_rpow_sub_one_le hα0 hα1.le ha0 hab.le hb0
  have hslope : m.slope (am2Quad α m.t G) i -
      ((b - a)⁻¹ * (kernelInt α b - kernelInt α a)) • G 0 =
      (b - a)⁻¹ • ∫ τ in a..b, kernelConv α Hh τ := by
    rw [Mesh.slope, Mesh.h, m.am2Quad_succ_sub_eq hα0 G hHh hi, smul_add, smul_smul]
    abel
  rw [hslope, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  have hbb : b ^ (1 - α) * b ^ (α - 1) = 1 := by rw [← rpow_add hb0]; simp
  calc b ^ (1 - α) * ((b - a)⁻¹ * ‖∫ τ in a..b, kernelConv α Hh τ‖)
      ≤ b ^ (1 - α) * ((b - a)⁻¹ * (CH * B * b ^ α * ((b - a) * b ^ (α - 1) / α))) := by
        have := rpow_nonneg hb0.le (1 - α)
        gcongr
    _ = CH * B / α * b ^ α * (b ^ (1 - α) * b ^ (α - 1)) := by field_simp
    _ = CH * B / α * b ^ α := by rw [hbb, mul_one]

variable [FiniteDimensional ℝ E]

/-- **Theorem 6.9, convergence of derivatives** for AM2, under (Reg) and (Sol_1). -/
theorem am2_derivativeConvergence (hα0 : 0 < α) (hα1 : α < 1)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (hsol : SolutionRegularity 1 α T u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T} {U : ℕ → ℕ → E} (hrefine : Refining ms)
    (hU : ∀ ℓ, IsAM2Solution α (ms ℓ) f u0 (U ℓ)) (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, U ℓ n ∈ Q) :
    DerivativeConvergence α ms U u := by
  have hT0 : 0 ≤ T := (ms 0).T_nonneg
  have hu00 : u 0 = u0 := by
    have := hu.2.2 0 ⟨le_rfl, hT0⟩
    simpa using this
  have hu0Q : u0 ∈ Q := hu00 ▸ huQ 0 ⟨le_rfl, hT0⟩
  have hslope := am2_slopeBound_eventually hα0 hα1 hQ hQb hreg hu0Q hrefine hU hUQ
  have hnodal := am2_nodal_convergence hα0 hQ hreg hu huQ hrefine hU hUQ
  obtain ⟨hdiff, ⟨Cu, hCu⟩, huc⟩ := regularity_consequences hsol
  obtain ⟨L, hL, hlip⟩ := hreg.exists_lipschitz_am2 hQ
  have hequi : ∀ δ > 0, ∀ ε > 0, ∃ ρ > 0, ∀ᶠ ℓ in atTop, ∀ i < (ms ℓ).N, ∀ j < (ms ℓ).N,
      δ ≤ (ms ℓ).t i → δ ≤ (ms ℓ).t j → |(ms ℓ).t i - (ms ℓ).t j| ≤ ρ →
        ‖(ms ℓ).slope (U ℓ) i - (ms ℓ).slope (U ℓ) j‖ ≤ ε := by
    intro δ hδ ε hε
    obtain ⟨C₁, hC₁⟩ := hslope
    set CH := L * T ^ (1 - α) + L * max C₁ 0 with hCH
    have hCH0 : 0 ≤ CH := by
      have := rpow_nonneg hT0 (1 - α)
      have := le_max_right C₁ 0
      positivity
    obtain ⟨ρ, hρ, hmod⟩ := exists_modulus_small (T := T) hα0 hα1 ‖f u0 0‖ CH hδ
      (ε := ε / 3) (by positivity)
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [hC₁, hrefine ρ hρ] with ℓ hb hstep
    intro i hi j hj hδi hδj hij
    set G : ℕ → E := fun k => f (U ℓ k) ((ms ℓ).t k) with hG
    have hH := (ms ℓ).data_slope_le_of_slopeBound hα1 hL.le hlip (hUQ ℓ) hb
    have hVq := (hU ℓ).eq_am2Quad
    have hG0 : G 0 = f u0 0 := by simp only [hG, (hU ℓ).1, (ms ℓ).t_zero]
    rw [(ms ℓ).slope_eq_of_eq_add hVq hi, (ms ℓ).slope_eq_of_eq_add hVq hj]
    have key := (ms ℓ).norm_slope_am2Quad_sub_le hα0 hα1 G hCH0 hδ hH hstep
      (fun τ hτ τ' hτ' hle hρ' => by
        have := hmod τ hτ τ' hτ' hle hρ'
        rwa [abs_norm, abs_of_nonneg hCH0, ← hG0] at this) hi hj hδi hδj hij
    linarith
  have haway := away_from_zero_of_equicontinuous hrefine hnodal hu.1 hdiff huc hequi
  refine derivativeConvergence_of_away_from_zero hα1 haway hslope ⟨max Cu 0, fun s hs => ?_⟩
  have hs0 := hs.1
  have h1 := hCu s hs
  have hone : s ^ (1 - α) * s ^ (α - 1) = 1 := by rw [← rpow_add hs0]; simp
  calc s ^ (1 - α) * ‖deriv u s‖ ≤ s ^ (1 - α) * (max Cu 0 * s ^ (α - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hs0.le _)
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hs0.le _))
    _ = max Cu 0 := by rw [mul_comm (max Cu 0), ← mul_assoc, hone, one_mul]

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

set_option linter.unusedSectionVars false

/-- The nodal slope of the leading term `S = K_{α+1} f(u₀, 0)`. -/
lemma Mesh.slope_leadingTerm_am2 (m : Mesh T) (f : E → ℝ → E) (u0 : E) (i : ℕ) :
    m.slope (fun j => leadingTerm α f u0 (m.t j)) i =
      ((m.t (i + 1) - m.t i)⁻¹ * (kernelInt α (m.t (i + 1)) - kernelInt α (m.t i))) • f u0 0 := by
  simp only [Mesh.slope, Mesh.h, leadingTerm, ← sub_smul, smul_smul]

lemma deriv_leadingTerm (hα : 0 < α) (f : E → ℝ → E) (u0 : E) {s : ℝ} (hs : 0 < s) :
    deriv (leadingTerm α f u0) s = kernel α s • f u0 0 :=
  ((hasDerivAt_kernelInt hα hs).smul_const (f u0 0)).deriv

/-- **Corrected reconstruction from a near-zero estimate.** If the slopes converge away from
zero, `u'(t)/K_α(t) → f(u₀, 0)`, and near zero the slopes minus those of the leading term
satisfy `t_{i+1}^{1-α} ‖δ_i U - ⟨K_α⟩_i f(u₀, 0)‖ ≤ C_n t_{i+1}^α + ε` for all small steps,
then the corrected reconstruction converges with the critical weight. -/
theorem correctedConvergence_of_near {f : E → ℝ → E} {u0 : E} {u : ℝ → E} (hα0 : 0 < α)
    (hα1 : α < 1) {ms : ℕ → Mesh T} {U : ℕ → ℕ → E} (hrefine : Refining ms)
    (hDC : DerivativeConvergence α ms U u)
    (hasym : Tendsto (fun t => (kernel α t)⁻¹ • deriv u t) (𝓝[>] 0) (𝓝 (f u0 0)))
    {Cn : ℝ} (hnear : ∀ ε > 0, ∀ᶠ ℓ in atTop, ∀ i < (ms ℓ).N,
      (ms ℓ).t (i + 1) ^ (1 - α) * ‖(ms ℓ).slope (U ℓ) i -
        (((ms ℓ).t (i + 1) - (ms ℓ).t i)⁻¹ *
          (kernelInt α ((ms ℓ).t (i + 1)) - kernelInt α ((ms ℓ).t i))) • f u0 0‖ ≤
        Cn * (ms ℓ).t (i + 1) ^ α + ε) :
    CorrectedConvergence α ms U u (leadingTerm α f u0) := by
  intro η hη
  have hT0 : 0 ≤ T := (ms 0).T_nonneg
  set G0 := f u0 0 with hG0
  set Tw := T ^ (1 - α) with hTw
  have hTw0 : 0 ≤ Tw := rpow_nonneg hT0 _
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  set η₁ := η / (4 * (Tw + 1)) with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  -- Step 1: initial asymptotics.
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.tendsto_nhdsWithin_nhds.mp hasym (Gamma α * (η / 4))
    (by positivity)
  -- Step 2: the near-zero window.
  set δ₁ := min δ₀ ((η / (4 * (|Cn| + 1))) ^ (1 / α) / 2) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ₀ (by
    have : 0 < (η / (4 * (|Cn| + 1))) ^ (1 / α) := rpow_pos_of_pos (by positivity) _
    positivity)
  have hδ₁pow : |Cn| * (2 * δ₁) ^ α ≤ η / 4 := by
    have h1 : 2 * δ₁ ≤ (η / (4 * (|Cn| + 1))) ^ (1 / α) := by
      have := min_le_right δ₀ ((η / (4 * (|Cn| + 1))) ^ (1 / α) / 2)
      linarith
    have h2 : (2 * δ₁) ^ α ≤ η / (4 * (|Cn| + 1)) := by
      calc (2 * δ₁) ^ α ≤ ((η / (4 * (|Cn| + 1))) ^ (1 / α)) ^ α :=
            rpow_le_rpow (by positivity) h1 hα0.le
        _ = η / (4 * (|Cn| + 1)) := by
            rw [← rpow_mul (by positivity), one_div_mul_cancel hα0.ne', rpow_one]
    have h3 : 0 ≤ (2 * δ₁) ^ α := rpow_nonneg (by positivity) _
    calc |Cn| * (2 * δ₁) ^ α ≤ (|Cn| + 1) * (η / (4 * (|Cn| + 1))) := by
          apply mul_le_mul (by linarith) h2 h3 (by positivity)
      _ = η / 4 := by field_simp
  -- Step 3: uniform continuity of `K_α` on `[δ₁/2, T]`.
  have hK : UniformContinuousOn (fun τ => kernel α τ) (Icc (δ₁ / 2) T) := by
    apply isCompact_Icc.uniformContinuousOn_of_continuous
    intro τ hτ
    exact (((continuousAt_id).rpow_const (Or.inl (by
      have : 0 < δ₁ / 2 := by positivity
      linarith [hτ.1] : τ ≠ 0))).div_const _).continuousWithinAt
  obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.mp hK (η₁ / (‖G0‖ + 1)) (by positivity)
  have hhm : 0 < min (δ₁ / 2) (d / 2) := by positivity
  filter_upwards [hDC.away_from_zero δ₁ hδ₁0 η₁ hη₁0, hrefine _ hhm, hnear (η / 4) (by positivity)]
    with ℓ haway hstep hnr
  intro i hi s hs
  set m := ms ℓ
  have hti0 : 0 ≤ m.t i := m.t_nonneg hi.le
  have hs0 : 0 < s := hti0.trans_lt hs.1
  have hsT : s ≤ T := hs.2.le.trans (m.t_le_T hi)
  have hstepi := hstep i hi
  simp only [Mesh.h] at hstepi
  have hh1 : m.t (i + 1) - m.t i ≤ δ₁ / 2 := hstepi.trans (min_le_left _ _)
  have hh2 : m.t (i + 1) - m.t i ≤ d / 2 := hstepi.trans (min_le_right _ _)
  set Kav := (m.t (i + 1) - m.t i)⁻¹ * (kernelInt α (m.t (i + 1)) - kernelInt α (m.t i))
    with hKav
  rw [deriv_leadingTerm hα0 f u0 hs0, m.slope_leadingTerm_am2]
  have hsplit : m.slope (U ℓ) i + kernel α s • G0 - Kav • G0 - deriv u s =
      (m.slope (U ℓ) i - Kav • G0) + (kernel α s • G0 - deriv u s) := by abel
  rw [hsplit]
  have hsα : 0 ≤ s ^ (1 - α) := rpow_nonneg hs0.le _
  rcases lt_or_ge s δ₁ with hsδ | hsδ
  · -- Near zero.
    have hb : m.t (i + 1) < 2 * δ₁ := by linarith [hs.1]
    have hb0 : 0 < m.t (i + 1) := hs0.trans hs.2
    have e1 : s ^ (1 - α) * ‖m.slope (U ℓ) i - Kav • G0‖ ≤ η / 2 := by
      have h1 : s ^ (1 - α) ≤ m.t (i + 1) ^ (1 - α) := rpow_le_rpow hs0.le hs.2.le (by linarith)
      have h2 := hnr i hi
      have h3 : Cn * m.t (i + 1) ^ α ≤ |Cn| * (2 * δ₁) ^ α :=
        (mul_le_mul_of_nonneg_right (le_abs_self Cn) (rpow_nonneg hb0.le _)).trans
          (mul_le_mul_of_nonneg_left (rpow_le_rpow hb0.le hb.le hα0.le) (abs_nonneg _))
      calc s ^ (1 - α) * ‖m.slope (U ℓ) i - Kav • G0‖
          ≤ m.t (i + 1) ^ (1 - α) * ‖m.slope (U ℓ) i - Kav • G0‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ Cn * m.t (i + 1) ^ α + η / 4 := h2
        _ ≤ η / 2 := by linarith
    have e2 : s ^ (1 - α) * ‖kernel α s • G0 - deriv u s‖ ≤ η / 4 := by
      have hK0 : 0 < kernel α s := kernel_pos hα0 hs0
      have hmem : s ∈ Ioi (0 : ℝ) := hs0
      have hdist : dist s 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
        exact hsδ.trans_le (min_le_left _ _)
      have h1 := hδ₀' hmem hdist
      rw [dist_eq_norm] at h1
      have heq : kernel α s • G0 - deriv u s = -(kernel α s • ((kernel α s)⁻¹ • deriv u s - G0)) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hK0.ne', one_smul]; abel
      have hsK : s ^ (1 - α) * kernel α s = (Gamma α)⁻¹ := by
        rw [kernel, mul_div_assoc', ← rpow_add hs0, show 1 - α + (α - 1) = (0 : ℝ) by ring,
          rpow_zero, one_div]
      rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg hK0.le, ← mul_assoc, hsK]
      calc (Gamma α)⁻¹ * ‖(kernel α s)⁻¹ • deriv u s - G0‖ ≤ (Gamma α)⁻¹ * (Gamma α * (η / 4)) :=
            mul_le_mul_of_nonneg_left h1.le (inv_nonneg.mpr hΓ.le)
        _ = η / 4 := by field_simp
    calc s ^ (1 - α) * ‖(m.slope (U ℓ) i - Kav • G0) + (kernel α s • G0 - deriv u s)‖
        ≤ s ^ (1 - α) * ‖m.slope (U ℓ) i - Kav • G0‖ + s ^ (1 - α) * ‖kernel α s • G0 - deriv u s‖ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hsα
      _ ≤ η := by linarith
  · -- Away from zero.
    have hti : δ₁ / 2 ≤ m.t i := by linarith [hs.2]
    have hlt := m.lt_succ i hi
    have hKs : |kernel α s - kernel α (m.t i)| ≤ η₁ / (‖G0‖ + 1) := by
      have := hd' s ⟨by linarith, hsT⟩ (m.t i) ⟨hti, m.t_le_T hi.le⟩
        (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2])
      rw [Real.dist_eq] at this
      exact this.le
    have hKav : |Kav - kernel α (m.t i)| ≤ η₁ / (‖G0‖ + 1) := by
      have hint := intervalIntegrable_kernel_self_am2 hα0 (m.t i) (m.t (i + 1))
      have := norm_average_sub_le (Φ := fun τ => kernel α τ) hlt hint (fun τ hτ => by
        have h := hd' τ ⟨hti.trans hτ.1, hτ.2.trans (m.t_le_T hi)⟩ (m.t i) ⟨hti, m.t_le_T hi.le⟩
          (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2])
        rw [Real.dist_eq] at h
        rw [Real.norm_eq_abs]
        exact h.le)
      rw [integral_kernel_self hα0 hti0 hlt.le, smul_eq_mul, Real.norm_eq_abs] at this
      exact this
    have e1 := haway i hi s hs hsδ
    have e2 : ‖kernel α s • G0 - Kav • G0‖ ≤ 2 * η₁ := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have h1 : |kernel α s - Kav| ≤ 2 * (η₁ / (‖G0‖ + 1)) := by
        calc |kernel α s - Kav| = |(kernel α s - kernel α (m.t i)) - (Kav - kernel α (m.t i))| := by
              ring_nf
          _ ≤ |kernel α s - kernel α (m.t i)| + |Kav - kernel α (m.t i)| := abs_sub _ _
          _ ≤ 2 * (η₁ / (‖G0‖ + 1)) := by linarith
      calc |kernel α s - Kav| * ‖G0‖ ≤ 2 * (η₁ / (‖G0‖ + 1)) * (‖G0‖ + 1) := by
            apply mul_le_mul h1 (by linarith) (norm_nonneg _) (by positivity)
        _ = 2 * η₁ := by field_simp
    have hsw : s ^ (1 - α) ≤ Tw := rpow_le_rpow hs0.le hsT (by linarith)
    have hX : ‖(m.slope (U ℓ) i - Kav • G0) + (kernel α s • G0 - deriv u s)‖ ≤ 3 * η₁ := by
      have heq : (m.slope (U ℓ) i - Kav • G0) + (kernel α s • G0 - deriv u s) =
          (m.slope (U ℓ) i - deriv u s) + (kernel α s • G0 - Kav • G0) := by abel
      rw [heq]
      linarith [norm_add_le (m.slope (U ℓ) i - deriv u s) (kernel α s • G0 - Kav • G0)]
    calc s ^ (1 - α) * ‖(m.slope (U ℓ) i - Kav • G0) + (kernel α s • G0 - deriv u s)‖
        ≤ Tw * (3 * η₁) := mul_le_mul hsw hX (norm_nonneg _) hTw0
      _ ≤ η := by
          rw [hη₁]
          have h4 : 0 < 4 * (Tw + 1) := by positivity
          rw [show Tw * (3 * (η / (4 * (Tw + 1)))) = 3 * Tw / (4 * (Tw + 1)) * η by field_simp]
          have : 3 * Tw / (4 * (Tw + 1)) ≤ 1 := by
            rw [div_le_one h4]; linarith
          nlinarith

variable [FiniteDimensional ℝ E]

/-- **Theorem 6.9, corrected reconstruction** for AM2, under (Reg) and (Sol_1). -/
theorem am2_correctedConvergence (hα0 : 0 < α) (hα1 : α < 1)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (hsol : SolutionRegularity 1 α T u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T} {U : ℕ → ℕ → E} (hrefine : Refining ms)
    (hU : ∀ ℓ, IsAM2Solution α (ms ℓ) f u0 (U ℓ)) (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, U ℓ n ∈ Q) :
    CorrectedConvergence α ms U u (leadingTerm α f u0) := by
  have hT0 : 0 ≤ T := (ms 0).T_nonneg
  rcases eq_or_lt_of_le hT0 with hT | hT
  · intro η _
    exact Filter.Eventually.of_forall (fun ℓ i hi => by
      have := (ms ℓ).N_eq_zero_of_T_eq_zero hT.symm
      omega)
  have hu00 : u 0 = u0 := by
    have := hu.2.2 0 ⟨le_rfl, hT0⟩
    simpa using this
  have hu0Q : u0 ∈ Q := hu00 ▸ huQ 0 ⟨le_rfl, hT0⟩
  have hDC := am2_derivativeConvergence hα0 hα1 hQ hQb hreg hu hsol huQ hrefine hU hUQ
  have hasym := (initial_asymptotics hα0 hα1 hT hu (c1NearGraph_of_regHyp hreg huQ) hsol).1
  obtain ⟨C₁, hC₁⟩ := am2_slopeBound_eventually hα0 hα1 hQ hQb hreg hu0Q hrefine hU hUQ
  obtain ⟨L, hL, hlip⟩ := hreg.exists_lipschitz_am2 hQ
  set CH := L * T ^ (1 - α) + L * max C₁ 0 with hCH
  have hCH0 : 0 ≤ CH := by
    have := rpow_nonneg hT0 (1 - α)
    have := le_max_right C₁ 0
    positivity
  refine correctedConvergence_of_near hα0 hα1 hrefine hDC hasym
    (Cn := CH * (Gamma α / Gamma (2 * α)) / α) (fun ε hε => ?_)
  filter_upwards [hC₁] with ℓ hb
  intro i hi
  set G : ℕ → E := fun k => f (U ℓ k) ((ms ℓ).t k) with hG
  have hH := (ms ℓ).data_slope_le_of_slopeBound hα1 hL.le hlip (hUQ ℓ) hb
  have hVq := (hU ℓ).eq_am2Quad
  have hG0 : G 0 = f u0 0 := by simp only [hG, (hU ℓ).1, (ms ℓ).t_zero]
  rw [(ms ℓ).slope_eq_of_eq_add hVq hi, ← hG0]
  exact ((ms ℓ).weighted_slope_am2Quad_sub_leading_le hα0 hα1 G hCH0 hH hi).trans
    (le_add_of_nonneg_right hε.le)

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option linter.unusedSectionVars false

/-! ### Tools for the second differences -/

/-- Mean value bound for the kernel: `K_α(x) - K_α(y) ≤ (1-α)/Γ(α) x^{α-2} (y - x)` for
`0 < x ≤ y`. -/
lemma kernel_sub_kernel_le (hα0 : 0 < α) (hα1 : α < 1) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    kernel α x - kernel α y ≤ (1 - α) / Gamma α * x ^ (α - 2) * (y - x) := by
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  rcases eq_or_lt_of_le hxy with h | h
  · subst h; simp
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ (α - 1))
    (fun z => (α - 1) * z ^ (α - 1 - 1)) h
    (fun z hz => (continuousAt_rpow_const z _ (Or.inl (by linarith [hz.1]))).continuousWithinAt)
    (fun z hz => hasDerivAt_rpow_const (Or.inl (by linarith [hz.1])))
  have hc0 : 0 < c := hx.trans hc.1
  have hpow : c ^ (α - 2) ≤ x ^ (α - 2) := rpow_le_rpow_of_nonpos hx hc.1.le (by linarith)
  have hyx : 0 < y - x := by linarith
  have heq : x ^ (α - 1) - y ^ (α - 1) = (1 - α) * c ^ (α - 2) * (y - x) := by
    rw [show α - 1 - 1 = α - 2 by ring] at hcd
    field_simp at hcd
    linarith
  rw [kernel, kernel, ← sub_div, heq]
  rw [div_eq_mul_inv]
  have : (1 - α) * c ^ (α - 2) * (y - x) ≤ (1 - α) * x ^ (α - 2) * (y - x) := by
    have := mul_le_mul_of_nonneg_left hpow (by linarith : (0 : ℝ) ≤ 1 - α)
    exact mul_le_mul_of_nonneg_right this hyx.le
  calc (1 - α) * c ^ (α - 2) * (y - x) * (Gamma α)⁻¹ ≤ (1 - α) * x ^ (α - 2) * (y - x) * (Gamma α)⁻¹ :=
        mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hΓ.le)
    _ = (1 - α) / Gamma α * x ^ (α - 2) * (y - x) := by ring

/-- `K_{α+1}(y) - K_{α+1}(x) ≤ (y - x) K_α(x)` for `0 < x ≤ y`. -/
lemma kernelInt_sub_le_mul_kernel (hα0 : 0 < α) (hα1 : α < 1) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) : kernelInt α y - kernelInt α x ≤ (y - x) * kernel α x := by
  rw [← integral_kernel_self hα0 hx.le hxy]
  calc ∫ τ in x..y, kernel α τ ≤ ∫ τ in x..y, kernel α x :=
        intervalIntegral.integral_mono_on hxy (intervalIntegrable_kernel_self_am2 hα0 x y)
          intervalIntegrable_const (fun τ hτ => kernel_antitone hα0 hα1 hx hτ.1)
    _ = (y - x) * kernel α x := by simp

/-- `(y - x) K_α(y) ≤ K_{α+1}(y) - K_{α+1}(x)` for `0 < x ≤ y`. -/
lemma mul_kernel_le_kernelInt_sub_am2 (hα0 : 0 < α) (hα1 : α < 1) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) : (y - x) * kernel α y ≤ kernelInt α y - kernelInt α x := by
  rw [← integral_kernel_self hα0 hx.le hxy]
  calc (y - x) * kernel α y = ∫ τ in x..y, kernel α y := by simp
    _ ≤ ∫ τ in x..y, kernel α τ :=
        intervalIntegral.integral_mono_on hxy intervalIntegrable_const
          (intervalIntegrable_kernel_self_am2 hα0 x y)
          (fun τ hτ => kernel_antitone hα0 hα1 (hx.trans_le hτ.1) hτ.2)

/-- `K_{α+1}(d) - K_{α+1}(max(d - ℓ, 0)) ≤ (2/α) ℓ K_α(d)` for `d, ℓ > 0`. -/
lemma kernelInt_sub_kernelInt_max_le (hα0 : 0 < α) (hα1 : α < 1) {d ℓ : ℝ} (hd : 0 < d)
    (hℓ : 0 < ℓ) : kernelInt α d - kernelInt α (max (d - ℓ) 0) ≤ 2 / α * ℓ * kernel α d := by
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hK1 : kernelInt α d = d * kernel α d / α := by
    rw [kernelInt, kernel, Gamma_add_one hα0.ne']
    have : d ^ α = d * d ^ (α - 1) := by
      rw [← rpow_one_add' hd.le (by linarith)]; ring_nf
    rw [this]
    field_simp
  have hKd : 0 < kernel α d := kernel_pos hα0 hd
  rcases le_or_gt d (2 * ℓ) with h | h
  · have h0 : 0 ≤ kernelInt α (max (d - ℓ) 0) := kernelInt_nonneg hα0 (le_max_right _ _)
    calc kernelInt α d - kernelInt α (max (d - ℓ) 0) ≤ kernelInt α d := by linarith
      _ = d * kernel α d / α := hK1
      _ ≤ 2 * ℓ * kernel α d / α := by gcongr
      _ = 2 / α * ℓ * kernel α d := by ring
  · have hdl : 0 < d - ℓ := by linarith
    rw [max_eq_left hdl.le]
    have h1 := kernelInt_sub_le_mul_kernel hα0 hα1 hdl (by linarith : d - ℓ ≤ d)
    have h2 : kernel α (d - ℓ) ≤ kernel α (d / 2) := kernel_antitone hα0 hα1 (by linarith) (by linarith)
    have h3 : kernel α (d / 2) ≤ 2 * kernel α d := by
      rw [kernel, kernel, div_rpow hd.le (by norm_num : (0:ℝ) ≤ 2)]
      have h4 : (2 : ℝ) ^ (α - 1) ≥ 1 / 2 := by
        have : (2 : ℝ) ^ (-1 : ℝ) ≤ 2 ^ (α - 1) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [rpow_neg_one] at this
        linarith
      have hdp : 0 < d ^ (α - 1) := rpow_pos_of_pos hd _
      rw [div_div, div_le_iff₀ (by positivity)]
      have : d ^ (α - 1) ≤ 2 * (2 ^ (α - 1)) * d ^ (α - 1) := by nlinarith
      calc d ^ (α - 1) ≤ 2 * (2 ^ (α - 1)) * d ^ (α - 1) := this
        _ = 2 * (d ^ (α - 1) / Gamma α) * (2 ^ (α - 1) * Gamma α) := by field_simp
    calc kernelInt α d - kernelInt α (d - ℓ) ≤ (d - (d - ℓ)) * kernel α (d - ℓ) := h1
      _ ≤ ℓ * (2 * kernel α d) := by
          rw [show d - (d - ℓ) = ℓ by ring]
          exact mul_le_mul_of_nonneg_left (h2.trans h3) hℓ.le
      _ ≤ 2 / α * ℓ * kernel α d := by
          have h5 : 2 ≤ 2 / α := by rw [le_div_iff₀ hα0]; linarith
          calc ℓ * (2 * kernel α d) = 2 * (ℓ * kernel α d) := by ring
            _ ≤ 2 / α * (ℓ * kernel α d) := mul_le_mul_of_nonneg_right h5 (by positivity)
            _ = 2 / α * ℓ * kernel α d := by ring

/-- If `Φ` stays within `ε` of `v` on `[a, b]`, its average over `[a, b]` lies within `ε` of
`v`. -/
lemma norm_average_sub_le' {Φ : ℝ → F} {a b ε : ℝ} {v : F} (hab : a < b)
    (hΦ : IntervalIntegrable Φ volume a b) (hε : ∀ τ ∈ Icc a b, ‖Φ τ - v‖ ≤ ε) :
    ‖(b - a)⁻¹ • (∫ τ in a..b, Φ τ) - v‖ ≤ ε := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : (b - a)⁻¹ • (∫ τ in a..b, Φ τ) - v = (b - a)⁻¹ • ∫ τ in a..b, (Φ τ - v) := by
    rw [intervalIntegral.integral_sub hΦ intervalIntegrable_const, intervalIntegral.integral_const,
      smul_sub, smul_smul, inv_mul_cancel₀ hba.ne', one_smul]
  rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hba.le)]
  have h2 : ‖∫ τ in a..b, (Φ τ - v)‖ ≤ ε * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro τ hτ
    rw [uIoc_of_le hab.le] at hτ
    exact hε τ ⟨hτ.1.le, hτ.2⟩
  rw [abs_of_pos hba] at h2
  calc (b - a)⁻¹ * ‖∫ τ in a..b, (Φ τ - v)‖ ≤ (b - a)⁻¹ * (ε * (b - a)) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hba.le)
    _ = ε := by field_simp

/-- The averages over two adjacent intervals of a Lipschitz function differ by at most
`Λ (b - a)`. -/
lemma norm_average_diff_le {Φ : ℝ → F} {a c b Λ : ℝ} (hac : a < c) (hcb : c < b)
    (hint1 : IntervalIntegrable Φ volume a c) (hint2 : IntervalIntegrable Φ volume c b)
    (hΦ : ∀ τ ∈ Icc a b, ‖Φ τ - Φ c‖ ≤ Λ * |τ - c|) :
    ‖(b - c)⁻¹ • (∫ τ in c..b, Φ τ) - (c - a)⁻¹ • ∫ τ in a..c, Φ τ‖ ≤ Λ * (b - a) := by
  have hΛ : 0 ≤ Λ := by
    have := hΦ b ⟨by linarith, le_rfl⟩
    have hp : 0 < |b - c| := abs_pos.mpr (by linarith)
    by_contra hneg
    push Not at hneg
    have : Λ * |b - c| < 0 := mul_neg_of_neg_of_pos hneg hp
    linarith [norm_nonneg (Φ b - Φ c)]
  have e2 := norm_average_sub_le' (v := Φ c) (ε := Λ * (b - c)) hcb hint2 (fun τ hτ =>
    (hΦ τ ⟨by linarith [hτ.1], hτ.2⟩).trans (mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2]) hΛ))
  have e1 := norm_average_sub_le' (v := Φ c) (ε := Λ * (c - a)) hac hint1 (fun τ hτ =>
    (hΦ τ ⟨hτ.1, by linarith [hτ.2]⟩).trans (mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonpos (by linarith [hτ.2])]; linarith [hτ.1]) hΛ))
  calc ‖(b - c)⁻¹ • (∫ τ in c..b, Φ τ) - (c - a)⁻¹ • ∫ τ in a..c, Φ τ‖
      = ‖((b - c)⁻¹ • (∫ τ in c..b, Φ τ) - Φ c) - ((c - a)⁻¹ • (∫ τ in a..c, Φ τ) - Φ c)‖ := by
        congr 1; abel
    _ ≤ Λ * (b - c) + Λ * (c - a) := (norm_sub_le _ _).trans (add_le_add e2 e1)
    _ = Λ * (b - a) := by ring

/-- For a function nondecreasing on `[a, b]`, the difference of its averages over `[c, b]`
and `[a, c]` lies in `[0, F(b) - F(a)]`. -/
lemma average_diff_mono {G : ℝ → ℝ} {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hG : MonotoneOn G (Icc a b)) (hint1 : IntervalIntegrable G volume a c)
    (hint2 : IntervalIntegrable G volume c b) :
    0 ≤ (b - c)⁻¹ * (∫ τ in c..b, G τ) - (c - a)⁻¹ * (∫ τ in a..c, G τ) ∧
      (b - c)⁻¹ * (∫ τ in c..b, G τ) - (c - a)⁻¹ * (∫ τ in a..c, G τ) ≤ G b - G a := by
  have hbc : 0 < b - c := by linarith
  have hca : 0 < c - a := by linarith
  have ha : a ∈ Icc a b := ⟨le_rfl, by linarith⟩
  have hb : b ∈ Icc a b := ⟨by linarith, le_rfl⟩
  have hc : c ∈ Icc a b := ⟨hac.le, hcb.le⟩
  have u1 : ∫ τ in c..b, G τ ≤ (b - c) * G b := by
    calc ∫ τ in c..b, G τ ≤ ∫ τ in c..b, G b :=
          intervalIntegral.integral_mono_on hcb.le hint2 intervalIntegrable_const
            (fun τ hτ => hG ⟨by linarith [hτ.1], hτ.2⟩ hb hτ.2)
      _ = (b - c) * G b := by simp
  have l1 : (b - c) * G c ≤ ∫ τ in c..b, G τ := by
    calc (b - c) * G c = ∫ τ in c..b, G c := by simp
      _ ≤ ∫ τ in c..b, G τ :=
          intervalIntegral.integral_mono_on hcb.le intervalIntegrable_const hint2
            (fun τ hτ => hG hc ⟨by linarith [hτ.1], hτ.2⟩ hτ.1)
  have u2 : ∫ τ in a..c, G τ ≤ (c - a) * G c := by
    calc ∫ τ in a..c, G τ ≤ ∫ τ in a..c, G c :=
          intervalIntegral.integral_mono_on hac.le hint1 intervalIntegrable_const
            (fun τ hτ => hG ⟨hτ.1, by linarith [hτ.2]⟩ hc hτ.2)
      _ = (c - a) * G c := by simp
  have l2 : (c - a) * G a ≤ ∫ τ in a..c, G τ := by
    calc (c - a) * G a = ∫ τ in a..c, G a := by simp
      _ ≤ ∫ τ in a..c, G τ :=
          intervalIntegral.integral_mono_on hac.le intervalIntegrable_const hint1
            (fun τ hτ => hG ha ⟨hτ.1, by linarith [hτ.2]⟩ hτ.1)
  have e1 : G c ≤ (b - c)⁻¹ * ∫ τ in c..b, G τ := by
    rw [le_inv_mul_iff₀ hbc]; linarith
  have e2 : (b - c)⁻¹ * ∫ τ in c..b, G τ ≤ G b := by
    rw [inv_mul_le_iff₀ hbc]; linarith
  have e3 : (c - a)⁻¹ * ∫ τ in a..c, G τ ≤ G c := by
    rw [inv_mul_le_iff₀ hca]; linarith
  have e4 : G a ≤ (c - a)⁻¹ * ∫ τ in a..c, G τ := by
    rw [le_inv_mul_iff₀ hca]; linarith
  constructor <;> linarith

/-- Abel summation on `[p, i]`:
`∑_{p ≤ j < i} (c_j - c_{j+1}) H_j + c_i H_i = c_p H_p + ∑_{p < j ≤ i} c_j (H_j - H_{j-1})`. -/
lemma sum_Ico_sub_smul_add_eq {G : Type*} [AddCommGroup G] [Module ℝ G] (c : ℕ → ℝ)
    (H : ℕ → G) {p i : ℕ} (hpi : p ≤ i) :
    ∑ j ∈ Ico p i, (c j - c (j + 1)) • H j + c i • H i =
      c p • H p + ∑ j ∈ Ioc p i, c j • (H j - H (j - 1)) := by
  induction i, hpi using Nat.le_induction with
  | base => simp
  | succ i hpi ih =>
    rw [Finset.sum_Ico_succ_top hpi, Finset.sum_Ioc_succ_top hpi, Nat.add_sub_cancel]
    have : ∑ j ∈ Ico p i, (c j - c (j + 1)) • H j =
        c p • H p + ∑ j ∈ Ioc p i, c j • (H j - H (j - 1)) - c i • H i := by
      rw [← ih]; abel
    rw [this]
    simp only [sub_smul, smul_sub]
    abel

/-- The convolution started at the node `t_p`, on cell `i ≥ p`:
`∫_{t_p}^τ K_α(τ - r) H_h(r) dr = K_{α+1}(τ - t_p) H_p + ∑_{p < j ≤ i} K_{α+1}(τ - t_j) (H_j - H_{j-1})`. -/
theorem Mesh.integral_from_node_eq (m : Mesh T) (hα : 0 < α) {H : ℕ → F} {Hh : ℝ → F}
    (hHh : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), Hh r = H j) {p i : ℕ} (hpi : p ≤ i)
    (hi : i < m.N) {τ : ℝ} (hτ : τ ∈ Icc (m.t i) (m.t (i + 1))) :
    ∫ r in m.t p..τ, kernel α (τ - r) • Hh r =
      kernelInt α (τ - m.t p) • H p + ∑ j ∈ Ioc p i, kernelInt α (τ - m.t j) • (H j - H (j - 1)) := by
  have hcell : ∀ j < i, IntervalIntegrable (fun r => kernel α (τ - r) • Hh r) volume
      (m.t j) (m.t (j + 1)) ∧ ∫ r in m.t j..m.t (j + 1), kernel α (τ - r) • Hh r =
        (kernelInt α (τ - m.t j) - kernelInt α (τ - m.t (j + 1))) • H j := by
    intro j hj
    have hle : m.t j ≤ m.t (j + 1) := (m.lt_succ j (by omega)).le
    obtain ⟨h1, h2⟩ := intervalIntegral_smul_of_eqOn_Ioo (c := H j) hle
      (intervalIntegrable_kernel hα τ _ _) (fun r hr => hHh j (by omega) r ⟨hr.1.le, hr.2⟩)
    exact ⟨h1, by rw [h2, integral_kernel hα]⟩
  have hlast : IntervalIntegrable (fun r => kernel α (τ - r) • Hh r) volume (m.t i) τ ∧
      ∫ r in m.t i..τ, kernel α (τ - r) • Hh r = kernelInt α (τ - m.t i) • H i := by
    obtain ⟨h1, h2⟩ := intervalIntegral_smul_of_eqOn_Ioo (c := H i) hτ.1
      (intervalIntegrable_kernel hα τ _ _)
      (fun r hr => hHh i hi r ⟨hr.1.le, hr.2.trans_le hτ.2⟩)
    refine ⟨h1, ?_⟩
    rw [h2, integral_kernel hα, sub_self, kernelInt_zero hα, sub_zero]
  have hfirst : IntervalIntegrable (fun r => kernel α (τ - r) • Hh r) volume (m.t p) (m.t i) := by
    exact IntervalIntegrable.trans_iterate_Ico hpi (fun j hj => (hcell j (Set.mem_Ico.mp hj).2).1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hfirst hlast.1,
    ← intervalIntegral.sum_integral_adjacent_intervals_Ico hpi
      (fun j hj => (hcell j (Set.mem_Ico.mp hj).2).1), hlast.2,
    Finset.sum_congr rfl (fun j hj => (hcell j (Finset.mem_Ico.mp hj).2).2)]
  exact sum_Ico_sub_smul_add_eq (fun j => kernelInt α (τ - m.t j)) H hpi

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option linter.unusedSectionVars false

/-- Telescoping over `(p, k]`. -/
lemma sum_Ioc_sub_telescope (g : ℕ → ℝ) {p k : ℕ} (hpk : p ≤ k) :
    ∑ j ∈ Finset.Ioc p k, (g (j - 1) - g j) = g p - g k := by
  induction k, hpk using Nat.le_induction with
  | base => simp
  | succ k hpk ih =>
    rw [Finset.sum_Ioc_succ_top hpk, ih, Nat.add_sub_cancel]
    ring

/-- **Recent kernel mass.** Under the two-sided step ratio condition,
`∑_{p < j ≤ k} m_j K_α(t_{k+1} - t_j) ≤ (1+R)^{2-α}/2 · K_{α+1}(t_{k+1} - t_p)`, where
`m_j = (h_{j-1} + h_j)/2`. -/
lemma Mesh.sum_hat_kernel_le (m : Mesh T) (hα0 : 0 < α) (hα1 : α < 1) {R : ℝ} (hR : 1 ≤ R)
    (hratio : ∀ i, 1 ≤ i → i < m.N → R⁻¹ * m.h (i - 1) ≤ m.h i ∧ m.h i ≤ R * m.h (i - 1))
    {p k : ℕ} (hpk : p ≤ k) (hk : k < m.N) :
    ∑ j ∈ Finset.Ioc p k, (m.h (j - 1) + m.h j) / 2 * kernel α (m.t (k + 1) - m.t j) ≤
      (1 + R) ^ (2 - α) / 2 * kernelInt α (m.t (k + 1) - m.t p) := by
  set b := m.t (k + 1) with hb
  have hterm : ∀ j ∈ Finset.Ioc p k, (m.h (j - 1) + m.h j) / 2 * kernel α (b - m.t j) ≤
      (1 + R) ^ (2 - α) / 2 * (kernelInt α (b - m.t (j - 1)) - kernelInt α (b - m.t j)) := by
    intro j hj
    have hj' := Finset.mem_Ioc.mp hj
    have hj1 : 1 ≤ j := by omega
    have hjN : j < m.N := by omega
    have hjj : j - 1 + 1 = j := by omega
    set d := b - m.t j with hd
    set h' := m.h (j - 1) with hh'
    have hh'eq : h' = m.t j - m.t (j - 1) := by simp only [hh', Mesh.h, hjj]
    have hh'pos : 0 < h' := by rw [hh'eq]; have := m.lt_succ (j - 1) (by omega); rw [hjj] at this; linarith
    have hhj : m.h j ≤ d := by
      simp only [Mesh.h, hd, hb]
      linarith [m.t_le_t (show j + 1 ≤ k + 1 by omega) hk]
    have hhj0 : 0 < m.h j := m.h_pos hjN
    have hd0 : 0 < d := hhj0.trans_le hhj
    obtain ⟨_, hr2⟩ := hratio j hj1 hjN
    have hr1 := (hratio j hj1 hjN).1
    have hh'R : h' ≤ R * m.h j := by
      have : R⁻¹ * h' ≤ m.h j := hr1
      rw [inv_mul_le_iff₀ (by linarith)] at this
      linarith
    have hdh : d + h' ≤ (1 + R) * d := by nlinarith
    have hbj1 : b - m.t (j - 1) = d + h' := by rw [hd, hh'eq]; ring
    have i1 := mul_kernel_le_kernelInt_sub_am2 hα0 hα1 hd0 (show d ≤ d + h' by linarith)
    rw [show d + h' - d = h' by ring] at i1
    have hK1R : kernel α ((1 + R) * d) = (1 + R) ^ (α - 1) * kernel α d := by
      rw [kernel, kernel, mul_rpow (by linarith) hd0.le]; ring
    have i2 : kernel α ((1 + R) * d) ≤ kernel α (d + h') :=
      kernel_antitone hα0 hα1 (by linarith) hdh
    have hRpos : 0 < 1 + R := by linarith
    have hR1 : (1 + R) ^ (1 - α) * (1 + R) ^ (α - 1) = 1 := by
      rw [← rpow_add hRpos]; simp
    have i3 : kernel α d ≤ (1 + R) ^ (1 - α) * kernel α (d + h') := by
      calc kernel α d = (1 + R) ^ (1 - α) * ((1 + R) ^ (α - 1) * kernel α d) := by
            rw [← mul_assoc, hR1, one_mul]
        _ = (1 + R) ^ (1 - α) * kernel α ((1 + R) * d) := by rw [hK1R]
        _ ≤ (1 + R) ^ (1 - α) * kernel α (d + h') :=
            mul_le_mul_of_nonneg_left i2 (rpow_nonneg hRpos.le _)
    have i4 : (h' + m.h j) / 2 ≤ (1 + R) * h' / 2 := by nlinarith
    have hRR : (1 + R) * (1 + R) ^ (1 - α) = (1 + R) ^ (2 - α) := by
      rw [← rpow_one_add' hRpos.le (by linarith)]; ring_nf
    have hK0 : 0 ≤ kernel α d := kernel_nonneg hα0 hd0.le
    rw [hbj1]
    calc (h' + m.h j) / 2 * kernel α d ≤ (1 + R) * h' / 2 * ((1 + R) ^ (1 - α) * kernel α (d + h')) :=
          mul_le_mul i4 i3 hK0 (by positivity)
      _ = (1 + R) ^ (2 - α) / 2 * (h' * kernel α (d + h')) := by rw [← hRR]; ring
      _ ≤ (1 + R) ^ (2 - α) / 2 * (kernelInt α (d + h') - kernelInt α d) :=
          mul_le_mul_of_nonneg_left i1 (by positivity)
  calc ∑ j ∈ Finset.Ioc p k, (m.h (j - 1) + m.h j) / 2 * kernel α (b - m.t j)
      ≤ ∑ j ∈ Finset.Ioc p k, (1 + R) ^ (2 - α) / 2 *
          (kernelInt α (b - m.t (j - 1)) - kernelInt α (b - m.t j)) := Finset.sum_le_sum hterm
    _ = (1 + R) ^ (2 - α) / 2 * (kernelInt α (b - m.t p) - kernelInt α (b - m.t k)) := by
        rw [← Finset.mul_sum, sum_Ioc_sub_telescope (fun j => kernelInt α (b - m.t j)) hpk]
    _ ≤ (1 + R) ^ (2 - α) / 2 * kernelInt α (b - m.t p) := by
        have : 0 ≤ kernelInt α (b - m.t k) := kernelInt_nonneg hα0 (by
          linarith [m.lt_succ k hk])
        have : 0 ≤ (1 + R) ^ (2 - α) / 2 := by
          have := rpow_nonneg (show (0:ℝ) ≤ 1 + R by linarith) (2 - α); positivity
        nlinarith

/-- **Lipschitz bound for the old history.** If all lags are at least `λ₀`, the convolution
of the history up to `t_p` is Lipschitz in time:
`‖∫_0^{t_p} (K_α(τ' - r) - K_α(τ - r)) H_h(r) dr‖ ≤ (1-α)/Γ(α) λ₀^{α-2} (τ' - τ) C_H t_p^α/α`. -/
lemma Mesh.norm_old_sub_le (m : Mesh T) (hα0 : 0 < α) (hα1 : α < 1) {H : ℕ → F} {Hh : ℝ → F}
    (hHh : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), Hh r = H j) {CH : ℝ}
    (hHb : ∀ r ∈ Ioo 0 T, ‖Hh r‖ ≤ CH * r ^ (α - 1)) {p : ℕ} (hp : p ≤ m.N) {lam τ τ' : ℝ}
    (hlam : 0 < lam) (hτ : m.t p + lam ≤ τ) (hττ' : τ ≤ τ') :
    ‖(∫ r in (0 : ℝ)..m.t p, kernel α (τ' - r) • Hh r) -
        ∫ r in (0 : ℝ)..m.t p, kernel α (τ - r) • Hh r‖ ≤
      (1 - α) / Gamma α * lam ^ (α - 2) * (τ' - τ) * (CH * m.t p ^ α / α) := by
  have htp0 : 0 ≤ m.t p := m.t_nonneg hp
  have htpT : m.t p ≤ T := m.t_le_T hp
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hI1 := m.intervalIntegrable_smul_cellFun hHh ⟨htp0, htpT⟩
    (intervalIntegrable_kernel hα0 τ' 0 (m.t p))
  have hI2 := m.intervalIntegrable_smul_cellFun hHh ⟨htp0, htpT⟩
    (intervalIntegrable_kernel hα0 τ 0 (m.t p))
  rw [← intervalIntegral.integral_sub hI1 hI2]
  refine (intervalIntegral.norm_integral_le_integral_norm htp0).trans ?_
  have hrp : IntervalIntegrable (fun r : ℝ => r ^ (α - 1)) volume 0 (m.t p) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  set Λ := (1 - α) / Gamma α * lam ^ (α - 2) * (τ' - τ) with hΛ
  have hΛ0 : 0 ≤ Λ := by
    have := rpow_nonneg hlam.le (α - 2)
    have : 0 ≤ (1 - α) / Gamma α := div_nonneg (by linarith) hΓ.le
    have : 0 ≤ τ' - τ := by linarith
    positivity
  calc ∫ r in (0 : ℝ)..m.t p, ‖kernel α (τ' - r) • Hh r - kernel α (τ - r) • Hh r‖
      ≤ ∫ r in (0 : ℝ)..m.t p, Λ * (CH * r ^ (α - 1)) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo htp0 (hI1.sub hI2).norm
          ((hrp.const_mul CH).const_mul Λ)
        intro r hr
        have hrτ : lam ≤ τ - r := by linarith [hr.2]
        have hpos : 0 < τ - r := hlam.trans_le hrτ
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        have hK : |kernel α (τ' - r) - kernel α (τ - r)| ≤ Λ := by
          have h1 := kernel_sub_kernel_le hα0 hα1 hpos (show τ - r ≤ τ' - r by linarith)
          have h2 := kernel_antitone hα0 hα1 hpos (show τ - r ≤ τ' - r by linarith)
          rw [abs_of_nonpos (by linarith), neg_sub]
          calc kernel α (τ - r) - kernel α (τ' - r) ≤ (1 - α) / Gamma α * (τ - r) ^ (α - 2) *
                (τ' - r - (τ - r)) := h1
            _ ≤ (1 - α) / Gamma α * lam ^ (α - 2) * (τ' - r - (τ - r)) := by
                have : (τ - r) ^ (α - 2) ≤ lam ^ (α - 2) :=
                  rpow_le_rpow_of_nonpos hlam hrτ (by linarith)
                have : 0 ≤ (1 - α) / Gamma α := div_nonneg (by linarith) hΓ.le
                have : 0 ≤ τ' - r - (τ - r) := by linarith
                gcongr
            _ = Λ := by rw [hΛ]; ring_nf
        have hHr := hHb r ⟨hr.1, hr.2.trans_le htpT⟩
        exact mul_le_mul hK hHr (norm_nonneg _) hΛ0
    _ = Λ * (CH * (m.t p ^ α / α)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith)), show α - 1 + 1 = α by ring, zero_rpow hα0.ne',
          sub_zero]
    _ = (1 - α) / Gamma α * lam ^ (α - 2) * (τ' - τ) * (CH * m.t p ^ α / α) := by
        rw [hΛ]; ring

/-- On `[t_{k-1}, t_{k+1}]`, the convolution splits into the old history up to `t_p` and an
explicit recent part:
`(K_α * H_h)(τ) = ∫_0^{t_p} K_α(τ - r) H_h(r) dr + K_{α+1}(τ - t_p) H_p +
  ∑_{p < j ≤ k} K_{α+1}((τ - t_j)⁺) (H_j - H_{j-1})`. -/
theorem Mesh.kernelConv_eq_old_add_new (m : Mesh T) (hα : 0 < α) {H : ℕ → F} {Hh : ℝ → F}
    (hHh : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), Hh r = H j) {p k : ℕ} (hpk : p + 1 ≤ k)
    (hk : k < m.N) {τ : ℝ} (hτ : τ ∈ Icc (m.t (k - 1)) (m.t (k + 1))) :
    kernelConv α Hh τ = (∫ r in (0 : ℝ)..m.t p, kernel α (τ - r) • Hh r) +
      (kernelInt α (τ - m.t p) • H p +
        ∑ j ∈ Finset.Ioc p k, kernelInt α (max (τ - m.t j) 0) • (H j - H (j - 1))) := by
  have hkk : k - 1 + 1 = k := by omega
  have hτ0 : 0 ≤ τ := (m.t_nonneg (by omega)).trans hτ.1
  have hτT : τ ≤ T := hτ.2.trans (m.t_le_T hk)
  have htp : m.t p ≤ τ := (m.t_le_t (show p ≤ k - 1 by omega) (by omega)).trans hτ.1
  have hint := m.intervalIntegrable_smul_cellFun hHh ⟨hτ0, hτT⟩ (intervalIntegrable_kernel hα τ 0 τ)
  have htp0 : 0 ≤ m.t p := m.t_nonneg (by omega)
  have hsub1 : Set.uIcc 0 (m.t p) ⊆ Set.uIcc 0 τ := by
    rw [Set.uIcc_of_le htp0, Set.uIcc_of_le hτ0]
    exact Icc_subset_Icc le_rfl htp
  have hsub2 : Set.uIcc (m.t p) τ ⊆ Set.uIcc 0 τ := by
    rw [Set.uIcc_of_le htp, Set.uIcc_of_le hτ0]
    exact Icc_subset_Icc htp0 le_rfl
  have hint1 : IntervalIntegrable (fun r => kernel α (τ - r) • Hh r) volume 0 (m.t p) :=
    hint.mono_set hsub1
  have hint2 : IntervalIntegrable (fun r => kernel α (τ - r) • Hh r) volume (m.t p) τ :=
    hint.mono_set hsub2
  rw [kernelConv, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  congr 1
  rcases le_total τ (m.t k) with hτk | hτk
  · -- `τ` lies in cell `k - 1`.
    have hτc : τ ∈ Icc (m.t (k - 1)) (m.t (k - 1 + 1)) := ⟨hτ.1, by rw [hkk]; exact hτk⟩
    rw [m.integral_from_node_eq hα hHh (show p ≤ k - 1 by omega) (by omega) hτc]
    congr 1
    conv_rhs => rw [show k = k - 1 + 1 from hkk.symm]
    rw [Finset.sum_Ioc_succ_top (show p ≤ k - 1 by omega), hkk]
    have hlast : kernelInt α (max (τ - m.t k) 0) • (H k - H (k - 1)) = 0 := by
      rw [max_eq_right (by linarith), kernelInt_zero hα, zero_smul]
    rw [hlast, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_Ioc.mp hj
    rw [max_eq_left (by linarith [m.t_le_t hj'.2 (show k - 1 ≤ m.N by omega), hτ.1])]
  · -- `τ` lies in cell `k`.
    have hτc : τ ∈ Icc (m.t k) (m.t (k + 1)) := ⟨hτk, hτ.2⟩
    rw [m.integral_from_node_eq hα hHh (show p ≤ k by omega) hk hτc]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_Ioc.mp hj
    rw [max_eq_left (by linarith [m.t_le_t hj'.2 hk.le])]

/-- (Reg) gives a second-order Taylor bound for `F = uncurry f` on `Q × [0, T]`. -/
lemma RegHyp.exists_taylor {f : E → ℝ → E} {Q : Set E} (hreg : RegHyp f Q T)
    (hQ : Convex ℝ Q) :
    ∃ L > 0, ∃ C₂ ≥ 0, ∀ z ∈ Q ×ˢ Icc 0 T, ‖fderiv ℝ (Function.uncurry f) z‖ ≤ L ∧
      ∀ w ∈ Q ×ˢ Icc 0 T, ‖Function.uncurry f w - Function.uncurry f z -
        fderiv ℝ (Function.uncurry f) z (w - z)‖ ≤ C₂ * ‖w - z‖ ^ 2 := by
  obtain ⟨O, hO, hQO, hf, C, hC⟩ := hreg
  set Fu := Function.uncurry f with hFu
  have hS : Convex ℝ (Q ×ˢ Icc (0 : ℝ) T) := hQ.prod (convex_Icc 0 T)
  have hd1 : ∀ z ∈ O, HasFDerivAt Fu (fderiv ℝ Fu z) z := fun z hz =>
    ((hf.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hz)).hasFDerivAt
  have hf2 : ContDiffOn ℝ 1 (fderiv ℝ Fu) O := hf.fderiv_of_isOpen hO (by norm_num)
  have hd2 : ∀ z ∈ O, HasFDerivAt (fderiv ℝ Fu) (fderiv ℝ (fderiv ℝ Fu) z) z := fun z hz =>
    ((hf2.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hz)).hasFDerivAt
  have hn2 : ∀ z ∈ O, ‖fderiv ℝ (fderiv ℝ Fu) z‖ ≤ C := fun z hz => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hC z hz).2
  have hlipD : ∀ z ∈ Q ×ˢ Icc 0 T, ∀ w ∈ Q ×ˢ Icc 0 T,
      ‖fderiv ℝ Fu w - fderiv ℝ Fu z‖ ≤ C * ‖w - z‖ := fun z hz w hw =>
    hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy => (hd2 y (hQO hy)).hasFDerivWithinAt) (fun y hy => hn2 y (hQO hy)) hz hw
  refine ⟨max C 0 + 1, by positivity, max C 0, le_max_right _ _, fun z hz =>
    ⟨(hC z (hQO hz)).1.trans (by linarith [le_max_left C 0]), fun w hw => ?_⟩⟩
  have hseg : segment ℝ z w ⊆ Q ×ˢ Icc 0 T := hS.segment_subset hz hw
  have hg : ∀ y ∈ segment ℝ z w, HasFDerivWithinAt (fun y => Fu y - fderiv ℝ Fu z y)
      (fderiv ℝ Fu y - fderiv ℝ Fu z) (segment ℝ z w) y := fun y hy =>
    ((hd1 y (hQO (hseg hy))).sub (fderiv ℝ Fu z).hasFDerivAt).hasFDerivWithinAt
  have hgb : ∀ y ∈ segment ℝ z w, ‖fderiv ℝ Fu y - fderiv ℝ Fu z‖ ≤ max C 0 * ‖w - z‖ := by
    intro y hy
    have h1 := hlipD z hz y (hseg hy)
    have h2 : ‖y - z‖ ≤ ‖w - z‖ := by
      rw [segment_eq_image'] at hy
      obtain ⟨θ, hθ, rfl⟩ := hy
      simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
    calc ‖fderiv ℝ Fu y - fderiv ℝ Fu z‖ ≤ C * ‖y - z‖ := h1
      _ ≤ max C 0 * ‖y - z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max C 0 * ‖w - z‖ := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
  have key := (convex_segment z w).norm_image_sub_le_of_norm_hasFDerivWithin_le hg hgb
    (left_mem_segment ℝ z w) (right_mem_segment ℝ z w)
  have heq : (Fu w - fderiv ℝ Fu z w) - (Fu z - fderiv ℝ Fu z z) =
      Fu w - Fu z - fderiv ℝ Fu z (w - z) := by
    rw [map_sub]; abel
  rw [heq] at key
  calc _ ≤ max C 0 * ‖w - z‖ * ‖w - z‖ := key
    _ = max C 0 * ‖w - z‖ ^ 2 := by ring

/-- **Second-order Taylor bound for the data slopes.** With `G_k = f(V_k, t_k)`,
`‖H_j - H_{j-1}‖ ≤ L ‖δ_j V - δ_{j-1} V‖ + C₂ h_j (‖δ_j V‖ + 1)² + C₂ h_{j-1} (‖δ_{j-1} V‖ + 1)²`. -/
lemma Mesh.norm_slope_comp_sub_le (m : Mesh T) {f : E → ℝ → E} {Q : Set E} {L C₂ : ℝ}
    (hC₂ : 0 ≤ C₂)
    (hTay : ∀ z ∈ Q ×ˢ Icc 0 T, ‖fderiv ℝ (Function.uncurry f) z‖ ≤ L ∧
      ∀ w ∈ Q ×ˢ Icc 0 T, ‖Function.uncurry f w - Function.uncurry f z -
        fderiv ℝ (Function.uncurry f) z (w - z)‖ ≤ C₂ * ‖w - z‖ ^ 2)
    {V : ℕ → E} (hVQ : ∀ n ≤ m.N, V n ∈ Q) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j < m.N) :
    ‖m.slope (fun k => f (V k) (m.t k)) j - m.slope (fun k => f (V k) (m.t k)) (j - 1)‖ ≤
      L * ‖m.slope V j - m.slope V (j - 1)‖ +
        C₂ * m.h j * (‖m.slope V j‖ + 1) ^ 2 + C₂ * m.h (j - 1) * (‖m.slope V (j - 1)‖ + 1) ^ 2 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set Fu := Function.uncurry f with hFu
  have hmem : ∀ k ≤ m.N, (V k, m.t k) ∈ Q ×ˢ Icc 0 T := fun k hk =>
    ⟨hVQ k hk, m.t_nonneg hk, m.t_le_T hk⟩
  set z : E × ℝ := (V (i + 1), m.t (i + 1)) with hz
  set zp : E × ℝ := (V (i + 1 + 1), m.t (i + 1 + 1)) with hzp
  set zm : E × ℝ := (V i, m.t i) with hzm
  obtain ⟨hDL, hR⟩ := hTay z (hmem _ hjN.le)
  set DF := fderiv ℝ Fu z with hDF
  have hRp := hR zp (hmem _ hjN)
  have hRm := hR zm (hmem _ (by omega))
  have hhj : 0 < m.h (i + 1) := m.h_pos hjN
  have hhi : 0 < m.h i := m.h_pos (by omega)
  set Rp := Fu zp - Fu z - DF (zp - z) with hRpdef
  set Rm := Fu zm - Fu z - DF (zm - z) with hRmdef
  set w : E × ℝ := (m.h (i + 1))⁻¹ • (zp - z) + (m.h i)⁻¹ • (zm - z) with hw
  have hsj : m.slope (fun k => f (V k) (m.t k)) (i + 1) = (m.h (i + 1))⁻¹ • (Fu zp - Fu z) := rfl
  have hsi : m.slope (fun k => f (V k) (m.t k)) i = (m.h i)⁻¹ • (Fu z - Fu zm) := rfl
  have hexp : m.slope (fun k => f (V k) (m.t k)) (i + 1) - m.slope (fun k => f (V k) (m.t k)) i =
      DF w + ((m.h (i + 1))⁻¹ • Rp + (m.h i)⁻¹ • Rm) := by
    rw [hsj, hsi, hw, map_add, map_smul, map_smul, hRpdef, hRmdef]
    simp only [smul_sub]
    abel
  have hwv : w = (m.slope V (i + 1) - m.slope V i, 0) := by
    rw [hw, hzp, hz, hzm]
    simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    congr 1
    · simp only [Mesh.slope, smul_sub]; abel
    · have e1 : (m.h (i + 1))⁻¹ * (m.t (i + 1 + 1) - m.t (i + 1)) = 1 := inv_mul_cancel₀ hhj.ne'
      have e2 : (m.h i)⁻¹ * (m.t i - m.t (i + 1)) = -1 := by
        rw [show m.t i - m.t (i + 1) = -(m.h i) by simp [Mesh.h], mul_neg, inv_mul_cancel₀ hhi.ne']
      rw [e1, e2]
      ring
  have hnw : ‖w‖ = ‖m.slope V (i + 1) - m.slope V i‖ := by
    rw [hwv, Prod.norm_def]; simp
  have hzpz : ‖zp - z‖ ≤ m.h (i + 1) * (‖m.slope V (i + 1)‖ + 1) := by
    rw [hzp, hz, Prod.mk_sub_mk, Prod.norm_def]
    have h1 : ‖V (i + 1 + 1) - V (i + 1)‖ = m.h (i + 1) * ‖m.slope V (i + 1)‖ := by
      simp only [Mesh.slope, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhj.le)]
      field_simp
    have h2 : ‖m.t (i + 1 + 1) - m.t (i + 1)‖ = m.h (i + 1) := by
      rw [Real.norm_eq_abs]; exact abs_of_pos hhj
    rw [h1, h2]
    apply max_le <;> nlinarith [norm_nonneg (m.slope V (i + 1))]
  have hzmz : ‖zm - z‖ ≤ m.h i * (‖m.slope V i‖ + 1) := by
    rw [hzm, hz, Prod.mk_sub_mk, Prod.norm_def]
    have h1 : ‖V i - V (i + 1)‖ = m.h i * ‖m.slope V i‖ := by
      rw [norm_sub_rev]
      simp only [Mesh.slope, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhi.le)]
      field_simp
    have h2 : ‖m.t i - m.t (i + 1)‖ = m.h i := by
      rw [Real.norm_eq_abs, abs_sub_comm]; exact abs_of_pos hhi
    rw [h1, h2]
    apply max_le <;> nlinarith [norm_nonneg (m.slope V i)]
  have e1 : ‖DF w‖ ≤ L * ‖m.slope V (i + 1) - m.slope V i‖ := by
    rw [← hnw]
    exact (DF.le_opNorm w).trans (mul_le_mul_of_nonneg_right hDL (norm_nonneg _))
  have e2 : ‖(m.h (i + 1))⁻¹ • Rp‖ ≤ C₂ * m.h (i + 1) * (‖m.slope V (i + 1)‖ + 1) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhj.le)]
    have h3 : ‖zp - z‖ ^ 2 ≤ (m.h (i + 1) * (‖m.slope V (i + 1)‖ + 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hzpz 2
    calc (m.h (i + 1))⁻¹ * ‖Rp‖ ≤ (m.h (i + 1))⁻¹ * (C₂ * (m.h (i + 1) * (‖m.slope V (i + 1)‖ + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left (hRp.trans (mul_le_mul_of_nonneg_left h3 hC₂))
            (inv_nonneg.mpr hhj.le)
      _ = C₂ * m.h (i + 1) * (‖m.slope V (i + 1)‖ + 1) ^ 2 := by field_simp
  have e3 : ‖(m.h i)⁻¹ • Rm‖ ≤ C₂ * m.h i * (‖m.slope V i‖ + 1) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhi.le)]
    have h3 : ‖zm - z‖ ^ 2 ≤ (m.h i * (‖m.slope V i‖ + 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hzmz 2
    calc (m.h i)⁻¹ * ‖Rm‖ ≤ (m.h i)⁻¹ * (C₂ * (m.h i * (‖m.slope V i‖ + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left (hRm.trans (mul_le_mul_of_nonneg_left h3 hC₂))
            (inv_nonneg.mpr hhi.le)
      _ = C₂ * m.h i * (‖m.slope V i‖ + 1) ^ 2 := by field_simp
  rw [hexp]
  calc ‖DF w + ((m.h (i + 1))⁻¹ • Rp + (m.h i)⁻¹ • Rm)‖
      ≤ ‖DF w‖ + (‖(m.h (i + 1))⁻¹ • Rp‖ + ‖(m.h i)⁻¹ • Rm‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by linarith

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

set_option linter.unusedSectionVars false

/-- The constant of the recent-history term in the second-difference estimate. -/
noncomputable def secondDiffConst (α R : ℝ) : ℝ :=
  2 / α * (1 + R) ^ (2 - α) * (2 * (1 + R)) ^ α / Gamma (α + 1)

lemma secondDiffConst_nonneg {R : ℝ} (hα : 0 < α) (hR : 1 ≤ R) : 0 ≤ secondDiffConst α R := by
  unfold secondDiffConst
  have h1 : 0 ≤ (1 + R) ^ (2 - α) := rpow_nonneg (by linarith) _
  have h2 : 0 ≤ (2 * (1 + R)) ^ α := rpow_nonneg (by linarith) _
  have h3 : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  positivity

lemma two_rpow_le_two {x : ℝ} (hx : x ≤ 1) : (2 : ℝ) ^ x ≤ 2 := by
  calc (2 : ℝ) ^ x ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hx
    _ = 2 := rpow_one 2

lemma two_rpow_le_four {x : ℝ} (hx : x ≤ 2) : (2 : ℝ) ^ x ≤ 4 := by
  calc (2 : ℝ) ^ x ≤ 2 ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hx
    _ = 4 := by norm_num

/-- `(b/2)^x = 2^{-x} b^x`. -/
lemma half_rpow {b : ℝ} (hb : 0 < b) (x : ℝ) : (b / 2) ^ x = (2 : ℝ) ^ (-x) * b ^ x := by
  rw [div_rpow hb.le (by norm_num), rpow_neg (by norm_num)]; ring

/-- **Second differences, case `h_{k-1} + h_k ≥ θ t_{k+1}`**: the first-slope bound suffices. -/
lemma Mesh.secondDiff_case_one (m : Mesh T) (hα1 : α < 1) {V : ℕ → E} {C₁ R θ : ℝ}
    (hC₁ : 0 ≤ C₁) (hR : 1 ≤ R) (hθ0 : 0 < θ)
    (hs1 : ∀ j < m.N, ‖m.slope V j‖ ≤ C₁ * m.t (j + 1) ^ (α - 1))
    (hratio : ∀ i, 1 ≤ i → i < m.N → R⁻¹ * m.h (i - 1) ≤ m.h i ∧ m.h i ≤ R * m.h (i - 1))
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < m.N) (hℓ : θ * m.t (k + 1) ≤ m.h (k - 1) + m.h k) :
    m.t (k + 1) ^ (2 - α) * ‖m.secondDiff V k‖ ≤ 2 * C₁ * (1 + (1 + R) ^ (1 - α)) / θ := by
  have hkk : k - 1 + 1 = k := by omega
  set b := m.t (k + 1) with hb
  set c := m.t k with hc
  have hcb : c < b := m.lt_succ k hkN
  have hc0 : 0 < c := by
    have := m.t_lt_t (show 0 < k by omega) hkN.le
    rwa [m.t_zero] at this
  have hb0 : 0 < b := hc0.trans hcb
  have hh0 : 0 < m.h (k - 1) := m.h_pos (by omega)
  have hhk : 0 < m.h k := m.h_pos hkN
  have hℓ0 : 0 < m.h (k - 1) + m.h k := by linarith
  -- `t_{k+1} ≤ (1 + R) t_k`.
  have hbc : b ≤ (1 + R) * c := by
    have h1 := (hratio k hk1 hkN).2
    have h2 : m.h (k - 1) ≤ c := by
      simp only [Mesh.h, hkk, hc]
      linarith [m.t_nonneg (show k - 1 ≤ m.N by omega)]
    simp only [Mesh.h, hb, hc] at h1 h2 ⊢
    nlinarith
  have hs1k := hs1 k hkN
  have hs1k1 := hs1 (k - 1) (by omega)
  rw [hkk] at hs1k1
  have hpowc : c ^ (α - 1) ≤ (1 + R) ^ (1 - α) * b ^ (α - 1) := by
    have h1 : b / (1 + R) ≤ c := by rw [div_le_iff₀ (by linarith)]; linarith
    calc c ^ (α - 1) ≤ (b / (1 + R)) ^ (α - 1) :=
          rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      _ = (1 + R) ^ (1 - α) * b ^ (α - 1) := by
          rw [div_rpow hb0.le (by linarith), div_eq_mul_inv, ← rpow_neg (by linarith)]
          ring_nf
  have hdiff : ‖m.slope V k - m.slope V (k - 1)‖ ≤ C₁ * (1 + (1 + R) ^ (1 - α)) * b ^ (α - 1) := by
    calc ‖m.slope V k - m.slope V (k - 1)‖ ≤ ‖m.slope V k‖ + ‖m.slope V (k - 1)‖ := norm_sub_le _ _
      _ ≤ C₁ * b ^ (α - 1) + C₁ * c ^ (α - 1) := add_le_add hs1k hs1k1
      _ ≤ C₁ * b ^ (α - 1) + C₁ * ((1 + R) ^ (1 - α) * b ^ (α - 1)) := by gcongr
      _ = C₁ * (1 + (1 + R) ^ (1 - α)) * b ^ (α - 1) := by ring
  have hsd : ‖m.secondDiff V k‖ = 2 / (m.h (k - 1) + m.h k) * ‖m.slope V k - m.slope V (k - 1)‖ := by
    rw [Mesh.secondDiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hsd]
  have hbb : b ^ (2 - α) * b ^ (α - 1) = b := by
    rw [← rpow_add hb0, show 2 - α + (α - 1) = (1 : ℝ) by ring, rpow_one]
  have hK : 0 ≤ C₁ * (1 + (1 + R) ^ (1 - α)) := by
    have := rpow_nonneg (show (0 : ℝ) ≤ 1 + R by linarith) (1 - α)
    positivity
  calc b ^ (2 - α) * (2 / (m.h (k - 1) + m.h k) * ‖m.slope V k - m.slope V (k - 1)‖)
      ≤ b ^ (2 - α) * (2 / (θ * b) * (C₁ * (1 + (1 + R) ^ (1 - α)) * b ^ (α - 1))) := by
        apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hb0.le _)
        apply mul_le_mul _ hdiff (norm_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hℓ
    _ = 2 * C₁ * (1 + (1 + R) ^ (1 - α)) / θ * (b ^ (2 - α) * b ^ (α - 1) / b) := by
        field_simp
    _ = 2 * C₁ * (1 + (1 + R) ^ (1 - α)) / θ := by
        rw [hbb, div_self hb0.ne', mul_one]

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

set_option linter.unusedSectionVars false

lemma monotoneOn_kernelInt_max_sub (hα : 0 < α) (s : ℝ) (A : Set ℝ) :
    MonotoneOn (fun τ => kernelInt α (max (τ - s) 0)) A := by
  intro x _ y _ hxy
  exact kernelInt_le_kernelInt hα (le_max_right _ _) (max_le_max (by linarith) le_rfl)

/-- **The recent part of the second difference.** For
`NF(τ) = K_{α+1}(τ - s_p) H_p + ∑_{j ∈ S} K_{α+1}((τ - s_j)⁺) J_j`, the averages over `[c, b]`
and `[a, c]` differ by at most
`(b - a) K_α(a - s_p) ‖H_p‖ + ∑_{j ∈ S} (2/α) (b - a) K_α(b - s_j) ‖J_j‖`. -/
lemma norm_avgDiff_new_le [CompleteSpace E] (hα0 : 0 < α) (hα1 : α < 1) {a c b : ℝ} (hac : a < c)
    (hcb : c < b) (s : ℕ → ℝ) (Hp : E) (J : ℕ → E) (p : ℕ) (S : Finset ℕ) (hsp : s p < a)
    (hs : ∀ j ∈ S, s j < b) :
    ‖(b - c)⁻¹ • (∫ τ in c..b, (kernelInt α (τ - s p) • Hp +
        ∑ j ∈ S, kernelInt α (max (τ - s j) 0) • J j)) -
      (c - a)⁻¹ • ∫ τ in a..c, (kernelInt α (τ - s p) • Hp +
        ∑ j ∈ S, kernelInt α (max (τ - s j) 0) • J j)‖ ≤
      (b - a) * kernel α (a - s p) * ‖Hp‖ + ∑ j ∈ S, 2 / α * (b - a) * kernel α (b - s j) * ‖J j‖ := by
  have hK1 := continuous_kernelInt hα0
  have hcont0 : Continuous (fun τ => kernelInt α (τ - s p)) := by fun_prop
  have hcontj : ∀ j, Continuous (fun τ => kernelInt α (max (τ - s j) 0)) := fun j => by fun_prop
  have hint : ∀ x y : ℝ, ∫ τ in x..y, (kernelInt α (τ - s p) • Hp +
      ∑ j ∈ S, kernelInt α (max (τ - s j) 0) • J j) =
      (∫ τ in x..y, kernelInt α (τ - s p)) • Hp +
        ∑ j ∈ S, (∫ τ in x..y, kernelInt α (max (τ - s j) 0)) • J j := by
    intro x y
    have hc1 : Continuous (fun τ => kernelInt α (τ - s p) • Hp) := hcont0.smul continuous_const
    have hc2 : Continuous (fun τ => ∑ j ∈ S, kernelInt α (max (τ - s j) 0) • J j) :=
      continuous_finsetSum _ (fun j _ => (hcontj j).smul continuous_const)
    have hc3 : ∀ j ∈ S, IntervalIntegrable (fun τ => kernelInt α (max (τ - s j) 0) • J j) volume x y :=
      fun j _ => ((hcontj j).smul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_smul_const, intervalIntegral.integral_finsetSum hc3]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => intervalIntegral.integral_smul_const _ _)
  rw [hint, hint]
  set DA := (b - c)⁻¹ * (∫ τ in c..b, kernelInt α (τ - s p)) -
    (c - a)⁻¹ * ∫ τ in a..c, kernelInt α (τ - s p) with hDA
  set DB : ℕ → ℝ := fun j => (b - c)⁻¹ * (∫ τ in c..b, kernelInt α (max (τ - s j) 0)) -
    (c - a)⁻¹ * ∫ τ in a..c, kernelInt α (max (τ - s j) 0) with hDB
  have halg : (b - c)⁻¹ • ((∫ τ in c..b, kernelInt α (τ - s p)) • Hp +
        ∑ j ∈ S, (∫ τ in c..b, kernelInt α (max (τ - s j) 0)) • J j) -
      (c - a)⁻¹ • ((∫ τ in a..c, kernelInt α (τ - s p)) • Hp +
        ∑ j ∈ S, (∫ τ in a..c, kernelInt α (max (τ - s j) 0)) • J j) =
      DA • Hp + ∑ j ∈ S, DB j • J j := by
    rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, hDA, sub_smul, smul_smul, smul_smul]
    have : ∑ j ∈ S, DB j • J j = ∑ j ∈ S, (b - c)⁻¹ • (∫ τ in c..b, kernelInt α (max (τ - s j) 0)) • J j -
        ∑ j ∈ S, (c - a)⁻¹ • (∫ τ in a..c, kernelInt α (max (τ - s j) 0)) • J j := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [hDB, sub_smul, smul_smul]
    rw [this]
    abel
  rw [halg]
  -- Bounds for `DA` and `DB`.
  have hmono0 : MonotoneOn (fun τ => kernelInt α (τ - s p)) (Icc a b) := by
    intro x hx y _ hxy
    exact kernelInt_le_kernelInt hα0 (by linarith [hx.1]) (by linarith)
  obtain ⟨hDA0, hDA1⟩ := average_diff_mono hac hcb hmono0 (hcont0.intervalIntegrable _ _)
    (hcont0.intervalIntegrable _ _)
  have hapos : 0 < a - s p := by linarith
  have hDAb : |DA| ≤ (b - a) * kernel α (a - s p) := by
    rw [abs_of_nonneg hDA0]
    refine hDA1.trans ?_
    have := kernelInt_sub_le_mul_kernel hα0 hα1 hapos (show a - s p ≤ b - s p by linarith)
    rw [show b - s p - (a - s p) = b - a by ring] at this
    exact this
  have hDBb : ∀ j ∈ S, 0 ≤ DB j ∧ DB j ≤ 2 / α * (b - a) * kernel α (b - s j) := by
    intro j hj
    obtain ⟨h0, h1⟩ := average_diff_mono hac hcb (monotoneOn_kernelInt_max_sub hα0 (s j) _)
      ((hcontj j).intervalIntegrable _ _) ((hcontj j).intervalIntegrable _ _)
    refine ⟨h0, h1.trans ?_⟩
    have hd : 0 < b - s j := by linarith [hs j hj]
    have hℓ : 0 < b - a := by linarith
    have := kernelInt_sub_kernelInt_max_le hα0 hα1 hd hℓ
    rw [max_eq_left hd.le, show a - s j = b - s j - (b - a) by ring]
    exact this
  calc ‖DA • Hp + ∑ j ∈ S, DB j • J j‖ ≤ ‖DA • Hp‖ + ∑ j ∈ S, ‖DB j • J j‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ (b - a) * kernel α (a - s p) * ‖Hp‖ + ∑ j ∈ S, 2 / α * (b - a) * kernel α (b - s j) * ‖J j‖ := by
        apply add_le_add
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hDAb (norm_nonneg _)
        · apply Finset.sum_le_sum
          intro j hj
          rw [norm_smul, Real.norm_of_nonneg (hDBb j hj).1]
          exact mul_le_mul_of_nonneg_right (hDBb j hj).2 (norm_nonneg _)

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

set_option linter.unusedSectionVars false

/-- Term 1 of the second-difference bound. -/
lemma secondDiff_term_one (hα0 : 0 < α) (hα1 : α < 1) {a b Fb : ℝ} (hb0 : 0 < b) (hab : b / 2 ≤ a)
    (hFb0 : 0 ≤ Fb) :
    b ^ (2 - α) * (2 * ((1 - α) / Gamma α * a ^ (α - 2) * Fb)) ≤ 8 * Fb / Gamma α := by
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hb2pos : 0 < b / 2 := by positivity
  have hbb2 : b ^ (2 - α) * b ^ (α - 2) = 1 := by rw [← rpow_add hb0]; simp
  have ha2 : a ^ (α - 2) ≤ (b / 2) ^ (α - 2) :=
    rpow_le_rpow_of_nonpos hb2pos hab (by linarith)
  have hh2 : (b / 2) ^ (α - 2) = (2 : ℝ) ^ (-(α - 2)) * b ^ (α - 2) := half_rpow hb0 _
  have h4 : (2 : ℝ) ^ (-(α - 2)) ≤ 4 := two_rpow_le_four (by linarith)
  have hpow0 : 0 ≤ a ^ (α - 2) := rpow_nonneg (by linarith) _
  have hw : 0 ≤ b ^ (2 - α) := rpow_nonneg hb0.le _
  have hc1 : (1 - α) / Gamma α ≤ 1 / Gamma α := by gcongr; linarith
  have hc0 : 0 ≤ (1 - α) / Gamma α := div_nonneg (by linarith) hΓ.le
  calc b ^ (2 - α) * (2 * ((1 - α) / Gamma α * a ^ (α - 2) * Fb))
      ≤ b ^ (2 - α) * (2 * (1 / Gamma α * ((2 : ℝ) ^ (-(α - 2)) * b ^ (α - 2)) * Fb)) := by
        rw [← hh2]
        apply mul_le_mul_of_nonneg_left _ hw
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul hc1 ha2 hpow0 (by positivity)) hFb0
    _ = 2 * (2 : ℝ) ^ (-(α - 2)) * Fb / Gamma α * (b ^ (2 - α) * b ^ (α - 2)) := by ring
    _ ≤ 2 * 4 * Fb / Gamma α * 1 := by
        rw [hbb2]
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        apply div_le_div_of_nonneg_right _ hΓ.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) hFb0
    _ = 8 * Fb / Gamma α := by ring

/-- Term 2 of the second-difference bound. -/
lemma secondDiff_term_two (hα0 : 0 < α) (hα1 : α < 1) {b θ CH tp : ℝ} (hb0 : 0 < b)
    (hθ0 : 0 < θ) (hCH : 0 ≤ CH) (htp0 : 0 ≤ tp) (htpT : tp ≤ T) :
    b ^ (2 - α) * (2 * ((1 - α) / Gamma α * (θ * b) ^ (α - 2) * (CH * tp ^ α / α))) ≤
      2 * CH * θ ^ (α - 2) * T ^ α / (α * Gamma α) := by
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hbb2 : b ^ (2 - α) * b ^ (α - 2) = 1 := by rw [← rpow_add hb0]; simp
  rw [mul_rpow hθ0.le hb0.le]
  have htpα : tp ^ α ≤ T ^ α := rpow_le_rpow htp0 htpT hα0.le
  have hθp : 0 ≤ θ ^ (α - 2) := rpow_nonneg hθ0.le _
  have htp' : 0 ≤ tp ^ α := rpow_nonneg htp0 _
  calc b ^ (2 - α) * (2 * ((1 - α) / Gamma α * (θ ^ (α - 2) * b ^ (α - 2)) * (CH * tp ^ α / α)))
      = 2 * (1 - α) * CH * θ ^ (α - 2) * tp ^ α / (α * Gamma α) *
          (b ^ (2 - α) * b ^ (α - 2)) := by field_simp
    _ = 2 * (1 - α) * CH * θ ^ (α - 2) * tp ^ α / (α * Gamma α) := by rw [hbb2, mul_one]
    _ ≤ 2 * 1 * CH * θ ^ (α - 2) * T ^ α / (α * Gamma α) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul _ htpα htp' (by positivity)
        apply mul_le_mul_of_nonneg_right _ hθp
        apply mul_le_mul_of_nonneg_right _ hCH
        linarith
    _ = 2 * CH * θ ^ (α - 2) * T ^ α / (α * Gamma α) := by ring

/-- Term 3 of the second-difference bound. -/
lemma secondDiff_term_three (hα0 : 0 < α) {b θ CH : ℝ} (hb0 : 0 < b)
    (hbT : b ≤ T) (hθ0 : 0 < θ) (hCH : 0 ≤ CH) :
    b ^ (2 - α) * (2 * (kernel α (θ * b) * (CH * (b / 2) ^ (α - 1)))) ≤
      4 * θ ^ (α - 1) * CH * T ^ α / Gamma α := by
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  rw [kernel, mul_rpow hθ0.le hb0.le, half_rpow hb0]
  have h2 : (2 : ℝ) ^ (-(α - 1)) ≤ 2 := two_rpow_le_two (by linarith)
  have hbbb : b ^ (2 - α) * b ^ (α - 1) * b ^ (α - 1) = b ^ α := by
    rw [← rpow_add hb0, ← rpow_add hb0]; ring_nf
  have hθp : 0 ≤ θ ^ (α - 1) := rpow_nonneg hθ0.le _
  have hbα : b ^ α ≤ T ^ α := rpow_le_rpow hb0.le hbT hα0.le
  have hp0 : 0 ≤ (2 : ℝ) ^ (-(α - 1)) := rpow_nonneg (by norm_num) _
  calc b ^ (2 - α) * (2 * (θ ^ (α - 1) * b ^ (α - 1) / Gamma α *
        (CH * ((2 : ℝ) ^ (-(α - 1)) * b ^ (α - 1)))))
      = 2 * (2 : ℝ) ^ (-(α - 1)) * θ ^ (α - 1) * CH / Gamma α *
          (b ^ (2 - α) * b ^ (α - 1) * b ^ (α - 1)) := by ring
    _ = 2 * (2 : ℝ) ^ (-(α - 1)) * θ ^ (α - 1) * CH / Gamma α * b ^ α := by rw [hbbb]
    _ ≤ 2 * 2 * θ ^ (α - 1) * CH / Gamma α * T ^ α := by
        apply mul_le_mul _ hbα (rpow_nonneg hb0.le _) (by positivity)
        apply div_le_div_of_nonneg_right _ hΓ.le
        apply mul_le_mul_of_nonneg_right _ hCH
        apply mul_le_mul_of_nonneg_right _ hθp
        linarith
    _ = 4 * θ ^ (α - 1) * CH * T ^ α / Gamma α := by ring

/-- Term 4 of the second-difference bound. -/
lemma secondDiff_term_four (hα0 : 0 < α) (hα1 : α < 1) {b θ R L X C₁ C₂ : ℝ} (hb0 : 0 < b)
    (hbT : b ≤ T) (hθ0 : 0 < θ) (hR : 1 ≤ R) (hL : 0 ≤ L) (hX : 0 ≤ X) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) :
    b ^ (2 - α) * (4 / α * (L * X * (b / 2) ^ (α - 2) + 4 * C₂ * (C₁ * (b / 2) ^ (α - 1) + 1) ^ 2) *
      ((1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b))) ≤
      secondDiffConst α R * θ ^ α * (4 * L * T ^ α * X + 4 * C₂ * (2 * C₁ * T ^ α + T) ^ 2) := by
  set Z := L * X * (b / 2) ^ (α - 2) + 4 * C₂ * (C₁ * (b / 2) ^ (α - 1) + 1) ^ 2 with hZ
  have hR1 : 0 < 1 + R := by linarith
  have hbα : b ^ α ≤ T ^ α := rpow_le_rpow hb0.le hbT hα0.le
  have hK1 : kernelInt α (2 * (1 + R) * θ * b) =
      (2 * (1 + R)) ^ α * θ ^ α * b ^ α / Gamma (α + 1) := by
    rw [kernelInt, mul_rpow (by positivity) hb0.le, mul_rpow (by positivity) hθ0.le]
  have hb2α : b ^ (2 - α) * b ^ α = b ^ 2 := by
    rw [← rpow_add hb0, show 2 - α + α = (2 : ℝ) by ring, rpow_two]
  have e1 : b ^ 2 * (b / 2) ^ (α - 2) = (2 : ℝ) ^ (-(α - 2)) * b ^ α := by
    rw [half_rpow hb0, ← rpow_two, show b ^ (2 : ℝ) * ((2 : ℝ) ^ (-(α - 2)) * b ^ (α - 2)) =
      (2 : ℝ) ^ (-(α - 2)) * (b ^ (2 : ℝ) * b ^ (α - 2)) by ring, ← rpow_add hb0]
    ring_nf
  have e2 : b * (b / 2) ^ (α - 1) = (2 : ℝ) ^ (-(α - 1)) * b ^ α := by
    rw [half_rpow hb0, show b * ((2 : ℝ) ^ (-(α - 1)) * b ^ (α - 1)) =
      (2 : ℝ) ^ (-(α - 1)) * (b ^ (1 : ℝ) * b ^ (α - 1)) by rw [rpow_one]; ring, ← rpow_add hb0]
    ring_nf
  have h4 : (2 : ℝ) ^ (-(α - 2)) ≤ 4 := two_rpow_le_four (by linarith)
  have h2 : (2 : ℝ) ^ (-(α - 1)) ≤ 2 := two_rpow_le_two (by linarith)
  have hbα0 : 0 ≤ b ^ α := rpow_nonneg hb0.le _
  have f1 : b ^ 2 * (L * X * (b / 2) ^ (α - 2)) ≤ 4 * L * T ^ α * X := by
    calc b ^ 2 * (L * X * (b / 2) ^ (α - 2)) = L * X * (b ^ 2 * (b / 2) ^ (α - 2)) := by ring
      _ = L * X * ((2 : ℝ) ^ (-(α - 2)) * b ^ α) := by rw [e1]
      _ ≤ L * X * (4 * T ^ α) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h4 hbα hbα0 (by norm_num)) (mul_nonneg hL hX)
      _ = 4 * L * T ^ α * X := by ring
  have f2 : b ^ 2 * (4 * C₂ * (C₁ * (b / 2) ^ (α - 1) + 1) ^ 2) ≤
      4 * C₂ * (2 * C₁ * T ^ α + T) ^ 2 := by
    have hsq : b ^ 2 * (C₁ * (b / 2) ^ (α - 1) + 1) ^ 2 =
        (C₁ * (b * (b / 2) ^ (α - 1)) + b) ^ 2 := by ring
    have hle : C₁ * (b * (b / 2) ^ (α - 1)) + b ≤ 2 * C₁ * T ^ α + T := by
      rw [e2]
      have h5 : (2 : ℝ) ^ (-(α - 1)) * b ^ α ≤ 2 * T ^ α :=
        mul_le_mul h2 hbα hbα0 (by norm_num)
      have h6 := mul_le_mul_of_nonneg_left h5 hC₁
      linarith
    have hnn : 0 ≤ C₁ * (b * (b / 2) ^ (α - 1)) + b := by
      have : 0 ≤ (b / 2) ^ (α - 1) := rpow_nonneg (by positivity) _
      positivity
    calc b ^ 2 * (4 * C₂ * (C₁ * (b / 2) ^ (α - 1) + 1) ^ 2)
        = 4 * C₂ * (b ^ 2 * (C₁ * (b / 2) ^ (α - 1) + 1) ^ 2) := by ring
      _ = 4 * C₂ * (C₁ * (b * (b / 2) ^ (α - 1)) + b) ^ 2 := by rw [hsq]
      _ ≤ 4 * C₂ * (2 * C₁ * T ^ α + T) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle 2) (by positivity)
  have hZb : b ^ (2 - α) * b ^ α * Z ≤ 4 * L * T ^ α * X + 4 * C₂ * (2 * C₁ * T ^ α + T) ^ 2 := by
    rw [hb2α, hZ, mul_add]
    exact add_le_add f1 f2
  rw [hK1]
  have hcR : secondDiffConst α R = 2 / α * (1 + R) ^ (2 - α) * (2 * (1 + R)) ^ α /
      Gamma (α + 1) := rfl
  have hc0 : 0 ≤ 2 / α * (1 + R) ^ (2 - α) * (2 * (1 + R)) ^ α / Gamma (α + 1) * θ ^ α := by
    have := secondDiffConst_nonneg hα0 hR
    rw [hcR] at this
    exact mul_nonneg this (rpow_nonneg hθ0.le _)
  calc b ^ (2 - α) * (4 / α * Z * ((1 + R) ^ (2 - α) / 2 *
        ((2 * (1 + R)) ^ α * θ ^ α * b ^ α / Gamma (α + 1))))
      = 2 / α * (1 + R) ^ (2 - α) * (2 * (1 + R)) ^ α / Gamma (α + 1) * θ ^ α *
          (b ^ (2 - α) * b ^ α * Z) := by ring
    _ ≤ 2 / α * (1 + R) ^ (2 - α) * (2 * (1 + R)) ^ α / Gamma (α + 1) * θ ^ α *
          (4 * L * T ^ α * X + 4 * C₂ * (2 * C₁ * T ^ α + T) ^ 2) :=
        mul_le_mul_of_nonneg_left hZb hc0
    _ = _ := by rw [hcR]

set_option maxHeartbeats 1000000 in
/-- **Second differences, case `h_{k-1} + h_k < θ t_{k+1}`.** The weighted second difference of
the AM2 quadrature is bounded by a constant depending on `θ` plus `C θ^α X`, where `X` bounds all
weighted second differences. -/
theorem Mesh.secondDiff_am2Quad_case_two [CompleteSpace E] (m : Mesh T) (hα0 : 0 < α)
    (hα1 : α < 1) (G : ℕ → E) {Fb CH L C₁ C₂ X R θ : ℝ} (hFb : ‖G 0‖ ≤ Fb) (hCH : 0 ≤ CH)
    (hL : 0 ≤ L) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hX : 0 ≤ X) (hR : 1 ≤ R) (hθ0 : 0 < θ)
    (hθ : θ ≤ 1 / (4 * (1 + R)))
    (hH : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), 0 < r → ‖m.slope G j‖ ≤ CH * r ^ (α - 1))
    (hs1 : ∀ j < m.N, ‖m.slope (am2Quad α m.t G) j‖ ≤ C₁ * m.t (j + 1) ^ (α - 1))
    (hJ : ∀ j, 1 ≤ j → j < m.N → ‖m.slope G j - m.slope G (j - 1)‖ ≤
      L * ‖m.slope (am2Quad α m.t G) j - m.slope (am2Quad α m.t G) (j - 1)‖ +
        C₂ * m.h j * (‖m.slope (am2Quad α m.t G) j‖ + 1) ^ 2 +
        C₂ * m.h (j - 1) * (‖m.slope (am2Quad α m.t G) (j - 1)‖ + 1) ^ 2)
    (hXb : ∀ j, 1 ≤ j → j < m.N →
      m.t (j + 1) ^ (2 - α) * ‖m.secondDiff (am2Quad α m.t G) j‖ ≤ X)
    (hratio : ∀ i, 1 ≤ i → i < m.N → R⁻¹ * m.h (i - 1) ≤ m.h i ∧ m.h i ≤ R * m.h (i - 1))
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < m.N) (hℓ : m.h (k - 1) + m.h k < θ * m.t (k + 1)) :
    m.t (k + 1) ^ (2 - α) * ‖m.secondDiff (am2Quad α m.t G) k‖ ≤
      8 * Fb / Gamma α + 2 * CH * θ ^ (α - 2) * T ^ α / (α * Gamma α) +
        4 * θ ^ (α - 1) * CH * T ^ α / Gamma α +
        secondDiffConst α R * θ ^ α * (4 * L * T ^ α * X + 4 * C₂ * (2 * C₁ * T ^ α + T) ^ 2) := by
  set V := am2Quad α m.t G with hV
  have hkk : k - 1 + 1 = k := by omega
  set b := m.t (k + 1) with hb
  set c := m.t k with hc
  set a := m.t (k - 1) with ha
  have hac : a < c := by
    have := m.lt_succ (k - 1) (by omega); rw [hkk] at this; exact this
  have hcb : c < b := m.lt_succ k hkN
  have hℓab : m.h (k - 1) + m.h k = b - a := by simp only [Mesh.h, hkk, hb, ha]; ring
  rw [hℓab] at hℓ
  have ha0 : 0 ≤ a := m.t_nonneg (by omega)
  have hb0 : 0 < b := ha0.trans_lt (hac.trans hcb)
  have hbT : b ≤ T := m.t_le_T hkN
  have hT0 : 0 ≤ T := hb0.le.trans hbT
  have hR1 : 0 < 1 + R := by linarith
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hθR : 2 * (1 + R) * θ ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hθ (show (0 : ℝ) ≤ 2 * (1 + R) by positivity)
    have h2 : 2 * (1 + R) * (1 / (4 * (1 + R))) = 1 / 2 := by field_simp; ring
    linarith
  have hθ8 : θ ≤ 1 / 8 := by nlinarith
  have hθb : 0 < θ * b := mul_pos hθ0 hb0
  have hapos : b / 2 < a := by nlinarith
  have ha0' : 0 < a := by linarith
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk : k = 1 := by omega
    have h0 : a = 0 := by simp only [ha, hk, Nat.sub_self, m.t_zero]
    linarith
  -- The index `p`: the last node at least `θ b` before `a`.
  classical
  have hexP : ∃ j, a - θ * b < m.t (j + 1) := ⟨k - 1, by rw [hkk]; linarith⟩
  set p := Nat.find hexP with hpdef
  have hp1 : a - θ * b < m.t (p + 1) := Nat.find_spec hexP
  have hpk : p ≤ k - 2 := Nat.find_min' hexP (by rw [show k - 2 + 1 = k - 1 by omega]; linarith)
  have htp : m.t p ≤ a - θ * b := by
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · rw [h0, m.t_zero]; nlinarith
    · have := Nat.find_min hexP (show p - 1 < p by omega)
      rw [show p - 1 + 1 = p by omega] at this
      exact not_lt.mp this
  have hpN : p < m.N := by omega
  have hhp1 : m.h (p + 1) ≤ b - m.t (p + 1) := by
    simp only [Mesh.h]
    linarith [m.t_le_t (show p + 1 + 1 ≤ k + 1 by omega) hkN]
  have hhp : m.h p ≤ R * m.h (p + 1) := by
    have := (hratio (p + 1) (by omega) (by omega)).1
    rw [Nat.add_sub_cancel, inv_mul_le_iff₀ (by linarith)] at this
    exact this
  have hbp : b - m.t p ≤ 2 * (1 + R) * θ * b := by
    have e1 : b - m.t p = (b - m.t (p + 1)) + m.h p := by simp only [Mesh.h]; ring
    have e2 : b - m.t (p + 1) ≤ 2 * θ * b := by linarith
    have e3 : m.h p ≤ R * (2 * θ * b) :=
      hhp.trans (mul_le_mul_of_nonneg_left (hhp1.trans e2) (by linarith))
    nlinarith
  have htpb : b / 2 ≤ m.t p := by nlinarith
  have htp0 : 0 < m.t p := by linarith
  have hlag : m.t p + θ * b ≤ a := by linarith
  have htp1b : b / 2 ≤ m.t (p + 1) := by linarith [m.lt_succ p hpN]
  -- The cell function.
  obtain ⟨Hh, hHh⟩ := m.exists_cellFun (m.slope G)
  have hHb := m.norm_cellFun_le hHh hH
  set NF : ℝ → E := fun τ => kernelInt α (τ - m.t p) • m.slope G p +
    ∑ j ∈ Finset.Ioc p k, kernelInt α (max (τ - m.t j) 0) • (m.slope G j - m.slope G (j - 1))
    with hNF
  set Old : ℝ → E := fun τ => ∫ r in (0 : ℝ)..m.t p, kernel α (τ - r) • Hh r with hOld
  have hsplitC : ∀ τ ∈ Icc a b, kernelConv α Hh τ - NF τ = Old τ := by
    intro τ hτ
    rw [m.kernelConv_eq_old_add_new hα0 hHh (show p + 1 ≤ k by omega) hkN hτ]
    simp only [hNF, hOld]
    abel
  -- Averages over the two cells.
  have hsk : m.slope V k = (b - c)⁻¹ • ∫ τ in c..b, (kernel α τ • G 0 + kernelConv α Hh τ) :=
    m.slope_am2Quad_eq_average hα0 G hHh hkN
  have hsk1 : m.slope V (k - 1) =
      (c - a)⁻¹ • ∫ τ in a..c, (kernel α τ • G 0 + kernelConv α Hh τ) := by
    have := m.slope_am2Quad_eq_average hα0 G hHh (show k - 1 < m.N by omega)
    simp only [hkk] at this
    exact this
  -- Integrability.
  have hK1c := continuous_kernelInt hα0
  have hNFc : Continuous NF := by
    simp only [hNF]
    apply Continuous.add (((hK1c.comp (continuous_id.sub continuous_const))).smul continuous_const)
    exact continuous_finsetSum _ (fun j _ =>
      (hK1c.comp ((continuous_id.sub continuous_const).max continuous_const)).smul continuous_const)
  have hCi1 : IntervalIntegrable (kernelConv α Hh) volume a c := by
    have := m.intervalIntegrable_kernelConv_cell hα0 hHh (show k - 1 < m.N by omega)
    simp only [hkk] at this; exact this
  have hCi2 : IntervalIntegrable (kernelConv α Hh) volume c b :=
    m.intervalIntegrable_kernelConv_cell hα0 hHh hkN
  have hKi : ∀ x y : ℝ, IntervalIntegrable (fun τ => kernel α τ • G 0) volume x y := fun x y =>
    (intervalIntegrable_kernel_self_am2 hα0 x y).smul_continuousOn continuousOn_const
  -- Decomposition of the slope difference.
  set DK := (b - c)⁻¹ * (∫ τ in c..b, kernel α τ) - (c - a)⁻¹ * ∫ τ in a..c, kernel α τ with hDK
  set DO := (b - c)⁻¹ • (∫ τ in c..b, (kernelConv α Hh τ - NF τ)) -
    (c - a)⁻¹ • ∫ τ in a..c, (kernelConv α Hh τ - NF τ) with hDO
  set DN := (b - c)⁻¹ • (∫ τ in c..b, NF τ) - (c - a)⁻¹ • ∫ τ in a..c, NF τ with hDN
  have hint_eq : ∀ x y : ℝ, IntervalIntegrable (kernelConv α Hh) volume x y →
      ∫ τ in x..y, (kernel α τ • G 0 + kernelConv α Hh τ) =
        (∫ τ in x..y, kernel α τ) • G 0 + ((∫ τ in x..y, (kernelConv α Hh τ - NF τ)) +
          ∫ τ in x..y, NF τ) := by
    intro x y hC
    rw [intervalIntegral.integral_add (hKi x y) hC, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_sub hC (hNFc.intervalIntegrable _ _), sub_add_cancel]
  have hdecomp : m.slope V k - m.slope V (k - 1) = DK • G 0 + DO + DN := by
    rw [hsk, hsk1, hint_eq c b hCi2, hint_eq a c hCi1, hDK, hDO, hDN]
    module
  -- (B1) The kernel term.
  have hB1 : |DK| ≤ (1 - α) / Gamma α * a ^ (α - 2) * (b - a) := by
    have hmono : MonotoneOn (fun τ => -kernel α τ) (Icc a b) := by
      intro x hx y _ hxy
      simp only [neg_le_neg_iff]
      exact kernel_antitone hα0 hα1 (ha0'.trans_le hx.1) hxy
    obtain ⟨h0, h1⟩ := average_diff_mono hac hcb hmono
      (intervalIntegrable_kernel_self_am2 hα0 a c).neg (intervalIntegrable_kernel_self_am2 hα0 c b).neg
    simp only [intervalIntegral.integral_neg, mul_neg] at h0 h1
    have hDKn : DK ≤ 0 := by rw [hDK]; linarith
    rw [abs_of_nonpos hDKn]
    have := kernel_sub_kernel_le hα0 hα1 ha0' (show a ≤ b by linarith)
    rw [hDK]
    linarith
  -- (B2) The old history.
  set Λ := (1 - α) / Gamma α * (θ * b) ^ (α - 2) * (CH * m.t p ^ α / α) with hΛ
  have hB2 : ‖DO‖ ≤ Λ * (b - a) := by
    rw [hDO]
    apply norm_average_diff_le hac hcb (hCi1.sub (hNFc.intervalIntegrable _ _))
      (hCi2.sub (hNFc.intervalIntegrable _ _))
    intro τ hτ
    rw [hsplitC τ hτ, hsplitC c ⟨hac.le, hcb.le⟩]
    rcases le_total τ c with h | h
    · rw [norm_sub_rev, abs_of_nonpos (by linarith)]
      have := m.norm_old_sub_le hα0 hα1 hHh hHb hpN.le hθb (hlag.trans hτ.1) h
      simp only [hOld]
      calc _ ≤ (1 - α) / Gamma α * (θ * b) ^ (α - 2) * (c - τ) * (CH * m.t p ^ α / α) := this
        _ = Λ * -(τ - c) := by rw [hΛ]; ring
    · rw [abs_of_nonneg (by linarith)]
      have := m.norm_old_sub_le hα0 hα1 hHh hHb hpN.le hθb (hlag.trans hac.le) h
      simp only [hOld]
      calc _ ≤ (1 - α) / Gamma α * (θ * b) ^ (α - 2) * (τ - c) * (CH * m.t p ^ α / α) := this
        _ = Λ * (τ - c) := by rw [hΛ]; ring
  -- (B3) The recent part.
  have hB3 : ‖DN‖ ≤ (b - a) * kernel α (a - m.t p) * ‖m.slope G p‖ +
      ∑ j ∈ Finset.Ioc p k, 2 / α * (b - a) * kernel α (b - m.t j) *
        ‖m.slope G j - m.slope G (j - 1)‖ := by
    rw [hDN]
    exact norm_avgDiff_new_le hα0 hα1 hac hcb m.t (m.slope G p)
      (fun j => m.slope G j - m.slope G (j - 1)) p (Finset.Ioc p k) (by linarith)
      (fun j hj => (m.t_le_t (Finset.mem_Ioc.mp hj).2 hkN.le).trans_lt hcb)
  -- (B4)-(B6) Pointwise bounds.
  have hB4 : kernel α (a - m.t p) ≤ kernel α (θ * b) :=
    kernel_antitone hα0 hα1 hθb (by linarith)
  have hB5 : ‖m.slope G p‖ ≤ CH * (b / 2) ^ (α - 1) := by
    have := hH p hpN (m.t p) ⟨le_rfl, m.lt_succ p hpN⟩ htp0
    exact this.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (by positivity) htpb (by linarith)) hCH)
  set Z := L * X * (b / 2) ^ (α - 2) + 4 * C₂ * (C₁ * (b / 2) ^ (α - 1) + 1) ^ 2 with hZ
  have hb2pos : 0 < b / 2 := by positivity
  have hB6 : ∀ j ∈ Finset.Ioc p k, ‖m.slope G j - m.slope G (j - 1)‖ ≤
      (m.h (j - 1) + m.h j) / 2 * Z := by
    intro j hj
    have hj' := Finset.mem_Ioc.mp hj
    have hj1 : 1 ≤ j := by omega
    have hjN : j < m.N := by omega
    have hjj : j - 1 + 1 = j := by omega
    have htj : b / 2 ≤ m.t j := htp1b.trans (m.t_le_t (show p + 1 ≤ j by omega) hjN.le)
    have htj1 : b / 2 ≤ m.t (j + 1) := htj.trans (m.lt_succ j hjN).le
    have hhj := m.h_pos hjN
    have hhj1 := m.h_pos (show j - 1 < m.N by omega)
    -- First slopes.
    have hsj : ‖m.slope V j‖ ≤ C₁ * (b / 2) ^ (α - 1) :=
      (hs1 j hjN).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos hb2pos htj1 (by linarith)) hC₁)
    have hsj1 : ‖m.slope V (j - 1)‖ ≤ C₁ * (b / 2) ^ (α - 1) := by
      have := hs1 (j - 1) (by omega)
      rw [hjj] at this
      exact this.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos hb2pos htj (by linarith)) hC₁)
    -- The second difference at `j`.
    have hsd : ‖m.slope V j - m.slope V (j - 1)‖ ≤
        (m.h (j - 1) + m.h j) / 2 * (X * (b / 2) ^ (α - 2)) := by
      have h1 := hXb j hj1 hjN
      have hsdeq : ‖m.secondDiff V j‖ = 2 / (m.h (j - 1) + m.h j) *
          ‖m.slope V j - m.slope V (j - 1)‖ := by
        rw [Mesh.secondDiff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have htpos : 0 < m.t (j + 1) := by linarith
      have h2 : ‖m.secondDiff V j‖ ≤ X * m.t (j + 1) ^ (α - 2) := by
        have hone : m.t (j + 1) ^ (α - 2) * m.t (j + 1) ^ (2 - α) = 1 := by
          rw [← rpow_add htpos]; simp
        calc ‖m.secondDiff V j‖ = m.t (j + 1) ^ (α - 2) *
              (m.t (j + 1) ^ (2 - α) * ‖m.secondDiff V j‖) := by rw [← mul_assoc, hone, one_mul]
          _ ≤ m.t (j + 1) ^ (α - 2) * X :=
              mul_le_mul_of_nonneg_left h1 (rpow_nonneg htpos.le _)
          _ = X * m.t (j + 1) ^ (α - 2) := mul_comm _ _
      have h3 : X * m.t (j + 1) ^ (α - 2) ≤ X * (b / 2) ^ (α - 2) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hb2pos htj1 (by linarith)) hX
      rw [hsdeq] at h2
      have hpos : 0 < (m.h (j - 1) + m.h j) / 2 := by positivity
      calc ‖m.slope V j - m.slope V (j - 1)‖
          = (m.h (j - 1) + m.h j) / 2 * (2 / (m.h (j - 1) + m.h j) *
              ‖m.slope V j - m.slope V (j - 1)‖) := by field_simp
        _ ≤ (m.h (j - 1) + m.h j) / 2 * (X * (b / 2) ^ (α - 2)) :=
            mul_le_mul_of_nonneg_left (h2.trans h3) hpos.le
    have hJj := hJ j hj1 hjN
    set S1 := C₁ * (b / 2) ^ (α - 1) with hS1
    have hS10 : 0 ≤ S1 := by positivity
    have q1 : (‖m.slope V j‖ + 1) ^ 2 ≤ (S1 + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have q2 : (‖m.slope V (j - 1)‖ + 1) ^ 2 ≤ (S1 + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hhsum : m.h j ≤ 2 * ((m.h (j - 1) + m.h j) / 2) := by linarith
    have hhsum1 : m.h (j - 1) ≤ 2 * ((m.h (j - 1) + m.h j) / 2) := by linarith
    have hq : 0 ≤ (S1 + 1) ^ 2 := sq_nonneg _
    calc ‖m.slope G j - m.slope G (j - 1)‖
        ≤ L * ‖m.slope V j - m.slope V (j - 1)‖ + C₂ * m.h j * (‖m.slope V j‖ + 1) ^ 2 +
            C₂ * m.h (j - 1) * (‖m.slope V (j - 1)‖ + 1) ^ 2 := hJj
      _ ≤ L * ((m.h (j - 1) + m.h j) / 2 * (X * (b / 2) ^ (α - 2))) +
            C₂ * (2 * ((m.h (j - 1) + m.h j) / 2)) * (S1 + 1) ^ 2 +
            C₂ * (2 * ((m.h (j - 1) + m.h j) / 2)) * (S1 + 1) ^ 2 := by
          gcongr
      _ = (m.h (j - 1) + m.h j) / 2 * Z := by rw [hZ]; ring
  -- (B7) The recent kernel mass.
  have hB7 : ∑ j ∈ Finset.Ioc p k, (m.h (j - 1) + m.h j) / 2 * kernel α (b - m.t j) ≤
      (1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b) := by
    refine (m.sum_hat_kernel_le hα0 hα1 hR hratio (show p ≤ k by omega) hkN).trans ?_
    have := rpow_nonneg hR1.le (2 - α)
    gcongr
    exact kernelInt_le_kernelInt hα0 (by linarith [m.t_le_T hpN.le]) hbp
  -- Assemble.
  have hba : 0 < b - a := by linarith
  have hsdk : ‖m.secondDiff V k‖ = 2 / (b - a) * ‖m.slope V k - m.slope V (k - 1)‖ := by
    rw [Mesh.secondDiff, norm_smul, hℓab, Real.norm_of_nonneg (div_nonneg (by norm_num) hba.le)]
  have hZ0 : 0 ≤ Z := by positivity
  have hsum : ∑ j ∈ Finset.Ioc p k, 2 / α * (b - a) * kernel α (b - m.t j) *
      ‖m.slope G j - m.slope G (j - 1)‖ ≤
      2 / α * (b - a) * Z * ((1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b)) := by
    calc ∑ j ∈ Finset.Ioc p k, 2 / α * (b - a) * kernel α (b - m.t j) *
          ‖m.slope G j - m.slope G (j - 1)‖
        ≤ ∑ j ∈ Finset.Ioc p k, 2 / α * (b - a) * Z *
            ((m.h (j - 1) + m.h j) / 2 * kernel α (b - m.t j)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' := Finset.mem_Ioc.mp hj
          have hK0 : 0 ≤ kernel α (b - m.t j) := kernel_nonneg hα0 (by
            linarith [m.t_le_t hj'.2 hkN.le])
          calc 2 / α * (b - a) * kernel α (b - m.t j) * ‖m.slope G j - m.slope G (j - 1)‖
              ≤ 2 / α * (b - a) * kernel α (b - m.t j) * ((m.h (j - 1) + m.h j) / 2 * Z) := by
                apply mul_le_mul_of_nonneg_left (hB6 j hj)
                exact mul_nonneg (mul_nonneg (by positivity) hba.le) hK0
            _ = 2 / α * (b - a) * Z * ((m.h (j - 1) + m.h j) / 2 * kernel α (b - m.t j)) := by ring
      _ = 2 / α * (b - a) * Z * ∑ j ∈ Finset.Ioc p k,
            (m.h (j - 1) + m.h j) / 2 * kernel α (b - m.t j) := by rw [Finset.mul_sum]
      _ ≤ 2 / α * (b - a) * Z * ((1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b)) := by
          apply mul_le_mul_of_nonneg_left hB7
          exact mul_nonneg (mul_nonneg (by positivity) hba.le) hZ0
  have hdiff : ‖m.slope V k - m.slope V (k - 1)‖ ≤
      (1 - α) / Gamma α * a ^ (α - 2) * (b - a) * Fb + Λ * (b - a) +
        (b - a) * kernel α (θ * b) * (CH * (b / 2) ^ (α - 1)) +
        2 / α * (b - a) * Z * ((1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b)) := by
    rw [hdecomp]
    have hKθ : 0 ≤ kernel α (θ * b) := kernel_nonneg hα0 hθb.le
    calc ‖DK • G 0 + DO + DN‖ ≤ |DK| * ‖G 0‖ + ‖DO‖ + ‖DN‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (1 - α) / Gamma α * a ^ (α - 2) * (b - a) * Fb + Λ * (b - a) +
            ((b - a) * kernel α (θ * b) * (CH * (b / 2) ^ (α - 1)) +
              2 / α * (b - a) * Z * ((1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b))) := by
          have e1 : |DK| * ‖G 0‖ ≤ (1 - α) / Gamma α * a ^ (α - 2) * (b - a) * Fb :=
            mul_le_mul hB1 hFb (norm_nonneg _) ((abs_nonneg _).trans hB1)
          have e3 : (b - a) * kernel α (a - m.t p) * ‖m.slope G p‖
              ≤ (b - a) * kernel α (θ * b) * (CH * (b / 2) ^ (α - 1)) := by
            have := kernel_nonneg hα0 (show (0 : ℝ) ≤ a - m.t p by linarith)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hB4 hba.le) hB5 (norm_nonneg _)
              (mul_nonneg hba.le hKθ)
          have e4 := hB3.trans (add_le_add e3 hsum)
          linarith [hB2]
      _ = _ := by ring
  -- Multiply by `b^{2-α}` and simplify each term.
  rw [hsdk]
  have hw : 0 ≤ b ^ (2 - α) := rpow_nonneg hb0.le _
  have hmain : b ^ (2 - α) * (2 / (b - a) * ‖m.slope V k - m.slope V (k - 1)‖) ≤
      b ^ (2 - α) * (2 * ((1 - α) / Gamma α * a ^ (α - 2) * Fb) + 2 * Λ +
        2 * (kernel α (θ * b) * (CH * (b / 2) ^ (α - 1))) +
        4 / α * Z * ((1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b))) := by
    apply mul_le_mul_of_nonneg_left _ hw
    calc 2 / (b - a) * ‖m.slope V k - m.slope V (k - 1)‖
        ≤ 2 / (b - a) * ((1 - α) / Gamma α * a ^ (α - 2) * (b - a) * Fb + Λ * (b - a) +
          (b - a) * kernel α (θ * b) * (CH * (b / 2) ^ (α - 1)) +
          2 / α * (b - a) * Z * ((1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b))) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = _ := by field_simp; ring
  refine hmain.trans ?_
  -- Term-by-term bounds.
  have hFb0 : 0 ≤ Fb := (norm_nonneg _).trans hFb
  have t1 := secondDiff_term_one hα0 hα1 hb0 hapos.le hFb0
  have t2 : b ^ (2 - α) * (2 * Λ) ≤ 2 * CH * θ ^ (α - 2) * T ^ α / (α * Gamma α) := by
    rw [hΛ]
    exact secondDiff_term_two hα0 hα1 hb0 hθ0 hCH htp0.le (m.t_le_T hpN.le)
  have t3 := secondDiff_term_three (CH := CH) hα0 hb0 hbT hθ0 hCH
  have t4 : b ^ (2 - α) * (4 / α * Z * ((1 + R) ^ (2 - α) / 2 *
      kernelInt α (2 * (1 + R) * θ * b))) ≤
      secondDiffConst α R * θ ^ α * (4 * L * T ^ α * X + 4 * C₂ * (2 * C₁ * T ^ α + T) ^ 2) := by
    rw [hZ]
    exact secondDiff_term_four hα0 hα1 hb0 hbT hθ0 hR hL hX hC₁ hC₂
  calc b ^ (2 - α) * (2 * ((1 - α) / Gamma α * a ^ (α - 2) * Fb) + 2 * Λ +
        2 * (kernel α (θ * b) * (CH * (b / 2) ^ (α - 1))) +
        4 / α * Z * ((1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b)))
      = b ^ (2 - α) * (2 * ((1 - α) / Gamma α * a ^ (α - 2) * Fb)) + b ^ (2 - α) * (2 * Λ) +
          b ^ (2 - α) * (2 * (kernel α (θ * b) * (CH * (b / 2) ^ (α - 1)))) +
          b ^ (2 - α) * (4 / α * Z * ((1 + R) ^ (2 - α) / 2 *
            kernelInt α (2 * (1 + R) * θ * b))) := by ring
    _ ≤ _ := by linarith [t1, t2, t3, t4]

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

set_option linter.unusedSectionVars false

/-- If the slopes of `U` and `M` agree, so do their second divided differences. -/
lemma Mesh.secondDiff_eq_of_slope_eq (m : Mesh T) {U M : ℕ → E}
    (h : ∀ i < m.N, m.slope U i = m.slope M i) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < m.N) :
    m.secondDiff U k = m.secondDiff M k := by
  simp only [Mesh.secondDiff]
  rw [h k hk, h (k - 1) (by omega)]

/-- **Uniform second-difference bound for the AM2 quadrature.** Given a uniform first-slope
bound, a uniform Taylor bound and the two-sided step ratio condition, for each small `θ` every
weighted second difference is at most a constant plus `κ(θ) X`, where `X` bounds all weighted
second differences; absorbing gives a mesh-independent bound. -/
theorem Mesh.secondDiff_am2Quad_le [CompleteSpace E] (m : Mesh T) (hα0 : 0 < α) (hα1 : α < 1)
    (G : ℕ → E) {Fb CH L C₁ C₂ R θ : ℝ} (hFb : ‖G 0‖ ≤ Fb) (hCH : 0 ≤ CH) (hL : 0 ≤ L)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hR : 1 ≤ R) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / (4 * (1 + R)))
    (hκ : secondDiffConst α R * θ ^ α * (4 * L * T ^ α) ≤ 1 / 2)
    (hH : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), 0 < r → ‖m.slope G j‖ ≤ CH * r ^ (α - 1))
    (hs1 : ∀ j < m.N, ‖m.slope (am2Quad α m.t G) j‖ ≤ C₁ * m.t (j + 1) ^ (α - 1))
    (hJ : ∀ j, 1 ≤ j → j < m.N → ‖m.slope G j - m.slope G (j - 1)‖ ≤
      L * ‖m.slope (am2Quad α m.t G) j - m.slope (am2Quad α m.t G) (j - 1)‖ +
        C₂ * m.h j * (‖m.slope (am2Quad α m.t G) j‖ + 1) ^ 2 +
        C₂ * m.h (j - 1) * (‖m.slope (am2Quad α m.t G) (j - 1)‖ + 1) ^ 2)
    (hratio : ∀ i, 1 ≤ i → i < m.N → R⁻¹ * m.h (i - 1) ≤ m.h i ∧ m.h i ≤ R * m.h (i - 1)) :
    ∀ k, 1 ≤ k → k < m.N → m.t (k + 1) ^ (2 - α) * ‖m.secondDiff (am2Quad α m.t G) k‖ ≤
      2 * max (2 * C₁ * (1 + (1 + R) ^ (1 - α)) / θ)
        (8 * Fb / Gamma α + 2 * CH * θ ^ (α - 2) * T ^ α / (α * Gamma α) +
          4 * θ ^ (α - 1) * CH * T ^ α / Gamma α +
          secondDiffConst α R * θ ^ α * (4 * C₂ * (2 * C₁ * T ^ α + T) ^ 2)) := by
  have hT0 : 0 ≤ T := m.T_nonneg
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hFb0 : 0 ≤ Fb := (norm_nonneg _).trans hFb
  set C1θ := 2 * C₁ * (1 + (1 + R) ^ (1 - α)) / θ with hC1θ
  set C2θ := 8 * Fb / Gamma α + 2 * CH * θ ^ (α - 2) * T ^ α / (α * Gamma α) +
    4 * θ ^ (α - 1) * CH * T ^ α / Gamma α +
    secondDiffConst α R * θ ^ α * (4 * C₂ * (2 * C₁ * T ^ α + T) ^ 2) with hC2θ
  have hcR := secondDiffConst_nonneg hα0 hR
  have hθα : 0 ≤ θ ^ α := rpow_nonneg hθ0.le _
  have hC1θ0 : 0 ≤ C1θ := by
    have := rpow_nonneg (show (0 : ℝ) ≤ 1 + R by linarith) (1 - α)
    positivity
  have hC2θ0 : 0 ≤ C2θ := by
    have := rpow_nonneg hθ0.le (α - 2)
    have := rpow_nonneg hθ0.le (α - 1)
    have := rpow_nonneg hT0 α
    positivity
  set val : ℕ → ℝ := fun k => if 1 ≤ k then
    m.t (k + 1) ^ (2 - α) * ‖m.secondDiff (am2Quad α m.t G) k‖ else 0 with hval
  have hval0 : ∀ k < m.N, 0 ≤ val k := by
    intro k hk
    simp only [hval]
    split_ifs
    · exact mul_nonneg (rpow_nonneg (m.t_nonneg hk) _) (norm_nonneg _)
    · exact le_rfl
  have habs := absorb_max (N := m.N) val (le_max_of_le_left hC1θ0 : 0 ≤ max C1θ C2θ)
    (κ := secondDiffConst α R * θ ^ α * (4 * L * T ^ α)) hκ (by
      intro X hX k hk
      have hX0 : 0 ≤ X := (hval0 k hk).trans (hX k hk)
      have hκ0 : 0 ≤ secondDiffConst α R * θ ^ α * (4 * L * T ^ α) := by
        have := rpow_nonneg hT0 α; positivity
      by_cases hk1 : 1 ≤ k
      · have hvk : val k = m.t (k + 1) ^ (2 - α) * ‖m.secondDiff (am2Quad α m.t G) k‖ := by
          simp only [hval, hk1, ↓reduceIte]
        rw [hvk]
        have hXb : ∀ j, 1 ≤ j → j < m.N →
            m.t (j + 1) ^ (2 - α) * ‖m.secondDiff (am2Quad α m.t G) j‖ ≤ X := by
          intro j hj1 hjN
          have := hX j hjN
          simp only [hval, hj1, ↓reduceIte] at this
          exact this
        rcases le_or_gt (θ * m.t (k + 1)) (m.h (k - 1) + m.h k) with hℓ | hℓ
        · have := m.secondDiff_case_one hα1 hC₁ hR hθ0 hs1 hratio hk1 hk hℓ
          calc _ ≤ C1θ := this
            _ ≤ max C1θ C2θ := le_max_left _ _
            _ ≤ max C1θ C2θ + secondDiffConst α R * θ ^ α * (4 * L * T ^ α) * X := by
                nlinarith
        · have := m.secondDiff_am2Quad_case_two hα0 hα1 G hFb hCH hL hC₁ hC₂ hX0 hR hθ0 hθ hH hs1
            hJ hXb hratio hk1 hk hℓ
          calc _ ≤ 8 * Fb / Gamma α + 2 * CH * θ ^ (α - 2) * T ^ α / (α * Gamma α) +
                4 * θ ^ (α - 1) * CH * T ^ α / Gamma α +
                secondDiffConst α R * θ ^ α * (4 * L * T ^ α * X +
                  4 * C₂ * (2 * C₁ * T ^ α + T) ^ 2) := this
            _ = C2θ + secondDiffConst α R * θ ^ α * (4 * L * T ^ α) * X := by rw [hC2θ]; ring
            _ ≤ max C1θ C2θ + secondDiffConst α R * θ ^ α * (4 * L * T ^ α) * X := by
                gcongr; exact le_max_right _ _
      · have hvk : val k = 0 := by simp only [hval, hk1, ↓reduceIte]
        rw [hvk]
        have h0 : 0 ≤ max C1θ C2θ := le_max_of_le_left hC1θ0
        nlinarith)
  intro k hk1 hk
  have := habs k hk
  simp only [hval, hk1, ↓reduceIte] at this
  exact this

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

set_option linter.unusedSectionVars false

/-- A weighted slope bound gives `‖δ_j V‖ ≤ max C 0 · t_{j+1}^{α-1}`. -/
lemma SlopeBound.norm_le {m : Mesh T} {V : ℕ → E} {C : ℝ} (h : SlopeBound α m V C) {j : ℕ}
    (hj : j < m.N) : ‖m.slope V j‖ ≤ max C 0 * m.t (j + 1) ^ (α - 1) := by
  have hb0 : 0 < m.t (j + 1) := (m.t_nonneg hj.le).trans_lt (m.lt_succ j hj)
  have hone : m.t (j + 1) ^ (1 - α) * m.t (j + 1) ^ (α - 1) = 1 := by
    rw [← rpow_add hb0]; simp
  have hp0 : 0 ≤ m.t (j + 1) ^ (α - 1) := rpow_nonneg hb0.le _
  calc ‖m.slope V j‖ = m.t (j + 1) ^ (α - 1) * (m.t (j + 1) ^ (1 - α) * ‖m.slope V j‖) := by
        rw [← mul_assoc, mul_comm (m.t (j + 1) ^ (α - 1)), hone, one_mul]
    _ ≤ m.t (j + 1) ^ (α - 1) * max C 0 :=
        mul_le_mul_of_nonneg_left ((h j hj).trans (le_max_left _ _)) hp0
    _ = max C 0 * m.t (j + 1) ^ (α - 1) := mul_comm _ _

variable [FiniteDimensional ℝ E]

/-- **Theorem 6.9, second divided differences** for AM2 under the two-sided step ratio
condition. -/
theorem am2_secondDiffBound (hα0 : 0 < α) (hα1 : α < 1)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T} {U : ℕ → ℕ → E} (hrefine : Refining ms)
    (hU : ∀ ℓ, IsAM2Solution α (ms ℓ) f u0 (U ℓ)) (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, U ℓ n ∈ Q) :
    ∀ R ≥ (1 : ℝ), (∀ ℓ, ∀ i, 1 ≤ i → i < (ms ℓ).N →
      R⁻¹ * (ms ℓ).h (i - 1) ≤ (ms ℓ).h i ∧ (ms ℓ).h i ≤ R * (ms ℓ).h (i - 1)) →
      ∃ C, ∀ᶠ ℓ in atTop, SecondDiffBound α (ms ℓ) (U ℓ) C := by
  intro R hR hratio
  have hT0 : 0 ≤ T := (ms 0).T_nonneg
  have hu00 : u 0 = u0 := by
    have := hu.2.2 0 ⟨le_rfl, hT0⟩
    simpa using this
  have hu0Q : u0 ∈ Q := hu00 ▸ huQ 0 ⟨le_rfl, hT0⟩
  obtain ⟨C₁', hC₁'⟩ := am2_slopeBound_eventually hα0 hα1 hQ hQb hreg hu0Q hrefine hU hUQ
  set C₁ := max C₁' 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  obtain ⟨L₀, hL₀, hlip⟩ := hreg.exists_lipschitz_am2 hQ
  set CH := L₀ * T ^ (1 - α) + L₀ * max C₁' 0 with hCH
  have hCH0 : 0 ≤ CH := by
    have := rpow_nonneg hT0 (1 - α)
    positivity
  obtain ⟨Fb, hFb0, hFb⟩ := hreg.exists_bound hQ hQb hu0Q hT0
  obtain ⟨L, hL, C₂, hC₂, hTay⟩ := hreg.exists_taylor hQ
  set cR := secondDiffConst α R with hcR
  have hcR0 : 0 ≤ cR := secondDiffConst_nonneg hα0 hR
  have hTα : 0 ≤ T ^ α := rpow_nonneg hT0 _
  set M := 8 * ((cR + 1) * (L + 1) * (T ^ α + 1)) with hM
  have hM0 : 0 < M := by positivity
  set θ₀ := (1 / M) ^ (1 / α) with hθ₀
  have hθ₀0 : 0 < θ₀ := rpow_pos_of_pos (by positivity) _
  set θ := min (1 / (4 * (1 + R))) θ₀ with hθdef
  have hR1 : (0 : ℝ) < 1 + R := by linarith
  have hθ0 : 0 < θ := lt_min (by positivity) hθ₀0
  have hθ : θ ≤ 1 / (4 * (1 + R)) := min_le_left _ _
  have hκ : cR * θ ^ α * (4 * L * T ^ α) ≤ 1 / 2 := by
    have h1 : θ ^ α ≤ 1 / M := by
      calc θ ^ α ≤ θ₀ ^ α := rpow_le_rpow hθ0.le (min_le_right _ _) hα0.le
        _ = 1 / M := by
            rw [hθ₀, ← rpow_mul (by positivity), one_div_mul_cancel hα0.ne', rpow_one]
    have h2 : cR * (4 * L * T ^ α) ≤ M / 2 := by
      rw [hM]
      nlinarith [mul_nonneg hcR0 hL.le, mul_nonneg (mul_nonneg hcR0 hL.le) hTα,
        mul_nonneg hL.le hTα]
    have hθα : 0 ≤ θ ^ α := rpow_nonneg hθ0.le _
    calc cR * θ ^ α * (4 * L * T ^ α) = θ ^ α * (cR * (4 * L * T ^ α)) := by ring
      _ ≤ (1 / M) * (M / 2) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 / 2 := by field_simp
  refine ⟨2 * max (2 * C₁ * (1 + (1 + R) ^ (1 - α)) / θ)
        (8 * Fb / Gamma α + 2 * CH * θ ^ (α - 2) * T ^ α / (α * Gamma α) +
          4 * θ ^ (α - 1) * CH * T ^ α / Gamma α +
          cR * θ ^ α * (4 * C₂ * (2 * C₁ * T ^ α + T) ^ 2)), ?_⟩
  filter_upwards [hC₁'] with ℓ hb
  set m := ms ℓ
  set V := U ℓ
  set G : ℕ → E := fun k => f (V k) (m.t k) with hG
  have hVq := (hU ℓ).eq_am2Quad
  have hsl : ∀ i < m.N, m.slope V i = m.slope (am2Quad α m.t G) i :=
    fun i hi => m.slope_eq_of_eq_add hVq hi
  have hV0 : V 0 = u0 := (hU ℓ).1
  have hFbG : ‖G 0‖ ≤ Fb := by
    simp only [hG, hV0, m.t_zero]
    exact hFb u0 hu0Q 0 ⟨le_rfl, hT0⟩
  have hH := m.data_slope_le_of_slopeBound hα1 hL₀.le hlip (hUQ ℓ) hb
  have hs1 : ∀ j < m.N, ‖m.slope (am2Quad α m.t G) j‖ ≤ C₁ * m.t (j + 1) ^ (α - 1) := by
    intro j hj
    rw [← hsl j hj]
    exact hb.norm_le hj
  have hJ : ∀ j, 1 ≤ j → j < m.N → ‖m.slope G j - m.slope G (j - 1)‖ ≤
      L * ‖m.slope (am2Quad α m.t G) j - m.slope (am2Quad α m.t G) (j - 1)‖ +
        C₂ * m.h j * (‖m.slope (am2Quad α m.t G) j‖ + 1) ^ 2 +
        C₂ * m.h (j - 1) * (‖m.slope (am2Quad α m.t G) (j - 1)‖ + 1) ^ 2 := by
    intro j hj1 hjN
    rw [← hsl j hjN, ← hsl (j - 1) (by omega)]
    exact m.norm_slope_comp_sub_le hC₂ hTay (hUQ ℓ) hj1 hjN
  have key := m.secondDiff_am2Quad_le hα0 hα1 G hFbG hCH0 hL.le hC₁0 hC₂ hR hθ0 hθ hκ hH hs1 hJ
    (hratio ℓ)
  intro k hk1 hk
  rw [m.secondDiff_eq_of_slope_eq hsl hk1 hk]
  exact key k hk1 hk

/-- **Theorem 6.9** (derivatives of AM2), under (Reg) and (Sol_1). -/
theorem am2_derivatives_proof (hα0 : 0 < α) (hα1 : α < 1)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (hsol : SolutionRegularity 1 α T u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T} {U : ℕ → ℕ → E} (hrefine : Refining ms)
    (hU : ∀ ℓ, IsAM2Solution α (ms ℓ) f u0 (U ℓ)) (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, U ℓ n ∈ Q) :
    (∃ C, ∀ᶠ ℓ in atTop, SlopeBound α (ms ℓ) (U ℓ) C) ∧
    DerivativeConvergence α ms U u ∧ CorrectedConvergence α ms U u (leadingTerm α f u0) ∧
    ∀ R ≥ (1 : ℝ), (∀ ℓ, ∀ i, 1 ≤ i → i < (ms ℓ).N →
      R⁻¹ * (ms ℓ).h (i - 1) ≤ (ms ℓ).h i ∧ (ms ℓ).h i ≤ R * (ms ℓ).h (i - 1)) →
      ∃ C, ∀ᶠ ℓ in atTop, SecondDiffBound α (ms ℓ) (U ℓ) C := by
  have hT0 : 0 ≤ T := (ms 0).T_nonneg
  have hu00 : u 0 = u0 := by
    have := hu.2.2 0 ⟨le_rfl, hT0⟩
    simpa using this
  have hu0Q : u0 ∈ Q := hu00 ▸ huQ 0 ⟨le_rfl, hT0⟩
  exact ⟨am2_slopeBound_eventually hα0 hα1 hQ hQb hreg hu0Q hrefine hU hUQ,
    am2_derivativeConvergence hα0 hα1 hQ hQb hreg hu hsol huQ hrefine hU hUQ,
    am2_correctedConvergence hα0 hα1 hQ hQb hreg hu hsol huQ hrefine hU hUQ,
    am2_secondDiffBound hα0 hα1 hQ hQb hreg hu huQ hrefine hU hUQ⟩

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

set_option linter.unusedSectionVars false

/-! ### The predictor–corrector as a perturbed AM2 quadrature -/

/-- The new-node AM2 weight is `a_k = h_{k-1}^α / Γ(α + 2)`. -/
lemma Mesh.am2Weight_diag (m : Mesh T) (hα : 0 < α) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m.N) :
    am2Weight α m.t k k = m.h (k - 1) ^ α / Gamma (α + 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [am2Weight, lt_irrefl, ite_false, zero_add, show 0 < j + 1 by omega, ite_true,
    Nat.add_sub_cancel]
  exact m.am2Right_diag hα (by omega)

/-- The PC values differ from the AM2 quadrature of their data by the endpoint term
`E_k = a_k (f(V^P_k, t_k) - f(U_k, t_k))`. -/
lemma IsPCSolution.sub_am2Quad {m : Mesh T} {f : E → ℝ → E} {u0 : E} {U : ℕ → E}
    (hU : IsPCSolution α m f u0 U) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m.N) :
    U k - (u0 + am2Quad α m.t (fun j => f (U j) (m.t j)) k) =
      am2Weight α m.t k k • (f (pcPredictor α m.t f u0 U k) (m.t k) - f (U k) (m.t k)) := by
  rw [← am2Sum_add_eq_am2Quad]
  nth_rewrite 1 [hU.2 k hk1 hk]
  rw [smul_sub]
  abel

/-- The AM2 quadrature minus the AB1 sum is `∑_{i<k} C_{k,i+1} (G_{i+1} - G_i)`. -/
lemma Mesh.am2Quad_sub_ab1_eq (m : Mesh T) (hα : 0 < α) (G : ℕ → E) {k : ℕ} (hk : k ≤ m.N) :
    am2Quad α m.t G k - ∑ i ∈ range k, ab1Weight α m.t k i • G i =
      ∑ i ∈ range k, am2Right α m.t k i • (G (i + 1) - G i) := by
  rw [am2Quad_eq_sum_left_right, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have := m.am2Left_add_am2Right hα (show i < m.N by omega) k
  rw [← this, add_smul, smul_sub]
  abel

lemma Mesh.am2Right_le_ab1Weight (m : Mesh T) (hα : 0 < α) {i k : ℕ} (hik : i < k)
    (hk : k ≤ m.N) : am2Right α m.t k i ≤ ab1Weight α m.t k i := by
  have := m.am2Left_add_am2Right hα (show i < m.N by omega) k
  have := m.am2Left_nonneg hα hik hk
  linarith

/-- `‖M_k - V^P_k‖ ≤ ∑_{i<k} A_{k,i} h_i ‖H_i‖`. -/
lemma Mesh.norm_am2Quad_sub_ab1_le (m : Mesh T) (hα : 0 < α) (G : ℕ → E) {k : ℕ}
    (hk : k ≤ m.N) :
    ‖am2Quad α m.t G k - ∑ i ∈ range k, ab1Weight α m.t k i • G i‖ ≤
      ∑ i ∈ range k, ab1Weight α m.t k i * (m.h i * ‖m.slope G i‖) := by
  rw [m.am2Quad_sub_ab1_eq hα G hk]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have hh := m.h_pos (show i < m.N by omega)
  have hC0 : 0 ≤ am2Right α m.t k i := m.am2Right_nonneg hα hi' hk
  have hG : ‖G (i + 1) - G i‖ = m.h i * ‖m.slope G i‖ := by
    simp only [Mesh.slope, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    field_simp
  rw [norm_smul, Real.norm_of_nonneg hC0, hG]
  exact mul_le_mul_of_nonneg_right (m.am2Right_le_ab1Weight hα hi' hk)
    (mul_nonneg hh.le (norm_nonneg _))

/-- `∑_{i<k} A_{k,i} ‖H_i‖ ≤ ∫_0^{t_k} K_α(t_k - r) φ(r) dr` when `‖H_i‖ ≤ φ` on cell `i`. -/
lemma Mesh.sum_ab1Weight_norm_le (m : Mesh T) (hα : 0 < α) (H : ℕ → E) {φ : ℝ → ℝ} {k : ℕ}
    (hk : k ≤ m.N)
    (hH : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), 0 < r → ‖H j‖ ≤ φ r)
    (hφint : IntervalIntegrable (fun r => kernel α (m.t k - r) * φ r) volume 0 (m.t k)) :
    ∑ i ∈ range k, ab1Weight α m.t k i * ‖H i‖ ≤
      ∫ r in (0 : ℝ)..m.t k, kernel α (m.t k - r) * φ r := by
  obtain ⟨Hh, hHh⟩ := m.exists_cellFun (fun j => ‖H j‖)
  have hpw := integral_kernel_piecewise hα m (Gbar := Hh) (G := fun j => ‖H j‖) hHh hk
  simp only [smul_eq_mul] at hpw
  rw [← hpw]
  have htk : m.t k ∈ Icc 0 T := ⟨m.t_nonneg hk, m.t_le_T hk⟩
  have hint := m.intervalIntegrable_smul_cellFun hHh htk (intervalIntegrable_kernel hα (m.t k) 0 (m.t k))
  simp only [smul_eq_mul] at hint
  apply intervalIntegral.integral_mono_on_of_le_Ioo htk.1 hint hφint
  intro r hr
  have hK := kernel_nonneg hα (by linarith [hr.2] : 0 ≤ m.t k - r)
  apply mul_le_mul_of_nonneg_left _ hK
  have hr' : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le htk.2⟩
  obtain ⟨j, hj, hrj⟩ := m.exists_cell hr'.1.le hr'.2
  rw [hHh j hj r hrj]
  exact hH j hj r hrj hr.1

/-- Weights for the endpoint terms: for `i ≥ 1`, with `W = h_{i-1}^{1+α}/h_i · t_{i+1}^{1-α}`,
`W t_i^α ≤ 2 B h^α T` and `W t_i^{2α-1} ≤ 2 B h^α T^α`. -/
lemma Mesh.endpoint_weight_le (m : Mesh T) (hα0 : 0 < α) (hα1 : α < 1) {B h : ℝ} (hB : 1 ≤ B)
    (hpast : ∀ i < m.N, ∀ j ≤ i, m.h j ≤ B * m.h i) (hh : ∀ i < m.N, m.h i ≤ h) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i < m.N) :
    m.h (i - 1) ^ (1 + α) / m.h i * m.t (i + 1) ^ (1 - α) * m.t i ^ α ≤ 2 * B * h ^ α * T ∧
      m.h (i - 1) ^ (1 + α) / m.h i * m.t (i + 1) ^ (1 - α) * m.t i ^ (2 * α - 1) ≤
        2 * B * h ^ α * T ^ α := by
  have hii : i - 1 + 1 = i := by omega
  set h0 := m.h (i - 1) with hh0
  set h1 := m.h i with hh1
  set ti := m.t i with hti
  have hh0p : 0 < h0 := m.h_pos (by omega)
  have hh1p : 0 < h1 := m.h_pos hi
  have hti0 : 0 < ti := by
    have := m.t_lt_t (show 0 < i by omega) hi.le; rwa [m.t_zero] at this
  have htiT : ti ≤ T := m.t_le_T hi.le
  have hT0 : 0 < T := hti0.trans_le htiT
  have hti1 : m.t (i + 1) = ti + h1 := by simp only [hti, hh1, Mesh.h]; ring
  have hh0ti : h0 ≤ ti := by
    simp only [hh0, Mesh.h, hii, hti]; linarith [m.t_nonneg (show i - 1 ≤ m.N by omega)]
  have hh0h : h0 ≤ h := hh (i - 1) (by omega)
  have hh0α : h0 ^ α ≤ h ^ α := rpow_le_rpow hh0p.le hh0h hα0.le
  have h0pow : h0 ^ (1 + α) = h0 * h0 ^ α := by
    rw [rpow_add hh0p, rpow_one]
  have hB0 : h0 ≤ B * h1 := hpast i hi (i - 1) (by omega)
  have htiα : ti ^ α ≤ T ^ α := rpow_le_rpow hti0.le htiT hα0.le
  have htone : ti ^ (1 - α) * ti ^ (2 * α - 1) = ti ^ α := by
    rw [← rpow_add hti0]; ring_nf
  have htone' : ti ^ (1 - α) * ti ^ α = ti := by
    rw [← rpow_add hti0, show 1 - α + α = (1 : ℝ) by ring, rpow_one]
  -- A bound for the weight in each case.
  rcases le_or_gt h1 ti with hcase | hcase
  · -- `h_i ≤ t_i`: `W ≤ 2 B h^α t_i^{1-α}`.
    have hW : h0 ^ (1 + α) / h1 * m.t (i + 1) ^ (1 - α) ≤ 2 * B * h ^ α * ti ^ (1 - α) := by
      have e1 : h0 ^ (1 + α) / h1 ≤ B * h0 ^ α := by
        rw [h0pow, div_le_iff₀ hh1p]
        have := mul_le_mul_of_nonneg_right hB0 (rpow_nonneg hh0p.le α)
        linarith
      have e2 : m.t (i + 1) ^ (1 - α) ≤ 2 * ti ^ (1 - α) := by
        rw [hti1]
        calc (ti + h1) ^ (1 - α) ≤ (2 * ti) ^ (1 - α) :=
              rpow_le_rpow (by positivity) (by linarith) (by linarith)
          _ = 2 ^ (1 - α) * ti ^ (1 - α) := mul_rpow (by norm_num) hti0.le
          _ ≤ 2 * ti ^ (1 - α) := by
              gcongr
              exact two_rpow_le_two (by linarith)
      have hBα : B * h0 ^ α ≤ B * h ^ α := mul_le_mul_of_nonneg_left hh0α (by linarith)
      calc h0 ^ (1 + α) / h1 * m.t (i + 1) ^ (1 - α) ≤ (B * h ^ α) * (2 * ti ^ (1 - α)) :=
            mul_le_mul (e1.trans hBα) e2 (rpow_nonneg (by linarith [m.t_nonneg hi]) _)
              (mul_nonneg (by linarith) (rpow_nonneg (hh0p.le.trans hh0h) _))
        _ = 2 * B * h ^ α * ti ^ (1 - α) := by ring
    have hc : 0 ≤ 2 * B * h ^ α := by
      have := rpow_nonneg (hh0p.le.trans hh0h) α; positivity
    constructor
    · calc h0 ^ (1 + α) / h1 * m.t (i + 1) ^ (1 - α) * ti ^ α
          ≤ 2 * B * h ^ α * ti ^ (1 - α) * ti ^ α :=
            mul_le_mul_of_nonneg_right hW (rpow_nonneg hti0.le _)
        _ = 2 * B * h ^ α * ti := by rw [mul_assoc, htone']
        _ ≤ 2 * B * h ^ α * T := mul_le_mul_of_nonneg_left htiT hc
    · calc h0 ^ (1 + α) / h1 * m.t (i + 1) ^ (1 - α) * ti ^ (2 * α - 1)
          ≤ 2 * B * h ^ α * ti ^ (1 - α) * ti ^ (2 * α - 1) :=
            mul_le_mul_of_nonneg_right hW (rpow_nonneg hti0.le _)
        _ = 2 * B * h ^ α * ti ^ α := by rw [mul_assoc, htone]
        _ ≤ 2 * B * h ^ α * T ^ α := mul_le_mul_of_nonneg_left htiα hc
  · -- `h_i > t_i`: `W ≤ 2 h_{i-1}`.
    have hW : h0 ^ (1 + α) / h1 * m.t (i + 1) ^ (1 - α) ≤ 2 * h0 := by
      have e2 : m.t (i + 1) ^ (1 - α) ≤ 2 * h1 ^ (1 - α) := by
        rw [hti1]
        calc (ti + h1) ^ (1 - α) ≤ (2 * h1) ^ (1 - α) :=
              rpow_le_rpow (by positivity) (by linarith) (by linarith)
          _ = 2 ^ (1 - α) * h1 ^ (1 - α) := mul_rpow (by norm_num) hh1p.le
          _ ≤ 2 * h1 ^ (1 - α) := by
              gcongr
              exact two_rpow_le_two (by linarith)
      have e3 : h1 ^ (1 - α) / h1 ≤ h0 ^ (1 - α) / h0 := by
        have k1 : h1 ^ (1 - α) / h1 = h1 ^ (-α) := by
          rw [← rpow_sub_one hh1p.ne']; ring_nf
        have k0 : h0 ^ (1 - α) / h0 = h0 ^ (-α) := by
          rw [← rpow_sub_one hh0p.ne']; ring_nf
        rw [k1, k0]
        exact rpow_le_rpow_of_nonpos hh0p (by linarith) (by linarith)
      have e4 : h0 ^ (1 + α) * (h0 ^ (1 - α) / h0) = h0 := by
        rw [mul_div_assoc', ← rpow_add hh0p, show 1 + α + (1 - α) = (2 : ℝ) by ring, rpow_two]
        field_simp
      calc h0 ^ (1 + α) / h1 * m.t (i + 1) ^ (1 - α) ≤ h0 ^ (1 + α) / h1 * (2 * h1 ^ (1 - α)) :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = 2 * (h0 ^ (1 + α) * (h1 ^ (1 - α) / h1)) := by ring
        _ ≤ 2 * (h0 ^ (1 + α) * (h0 ^ (1 - α) / h0)) := by gcongr
        _ = 2 * h0 := by rw [e4]
    have h0ti : h0 ^ (1 - α) ≤ ti ^ (1 - α) := rpow_le_rpow hh0p.le hh0ti (by linarith)
    have h0split : h0 = h0 ^ α * h0 ^ (1 - α) := by
      rw [← rpow_add hh0p, show α + (1 - α) = (1 : ℝ) by ring, rpow_one]
    have hc : 0 ≤ 2 * h ^ α := by have := rpow_nonneg (hh0p.le.trans hh0h) α; positivity
    constructor
    · calc h0 ^ (1 + α) / h1 * m.t (i + 1) ^ (1 - α) * ti ^ α ≤ 2 * h0 * ti ^ α :=
            mul_le_mul_of_nonneg_right hW (rpow_nonneg hti0.le _)
        _ = 2 * h0 ^ α * (h0 ^ (1 - α) * ti ^ α) := by
            rw [show 2 * h0 ^ α * (h0 ^ (1 - α) * ti ^ α) = 2 * (h0 ^ α * h0 ^ (1 - α)) * ti ^ α by
              ring, ← h0split]
        _ ≤ 2 * h ^ α * (ti ^ (1 - α) * ti ^ α) := by
            have := rpow_nonneg hti0.le α
            have := rpow_nonneg hh0p.le (1 - α)
            gcongr
        _ = 2 * h ^ α * ti := by rw [htone']
        _ ≤ 2 * B * h ^ α * T := by
            have e1 := mul_le_mul_of_nonneg_left htiT hc
            have e3 : 0 ≤ 2 * h ^ α * T := mul_nonneg hc hT0.le
            have e2 : 2 * h ^ α * T ≤ 2 * B * h ^ α * T := by nlinarith
            linarith
    · calc h0 ^ (1 + α) / h1 * m.t (i + 1) ^ (1 - α) * ti ^ (2 * α - 1)
          ≤ 2 * h0 * ti ^ (2 * α - 1) := mul_le_mul_of_nonneg_right hW (rpow_nonneg hti0.le _)
        _ = 2 * h0 ^ α * (h0 ^ (1 - α) * ti ^ (2 * α - 1)) := by
            rw [show 2 * h0 ^ α * (h0 ^ (1 - α) * ti ^ (2 * α - 1)) =
              2 * (h0 ^ α * h0 ^ (1 - α)) * ti ^ (2 * α - 1) by ring, ← h0split]
        _ ≤ 2 * h ^ α * (ti ^ (1 - α) * ti ^ (2 * α - 1)) := by
            have := rpow_nonneg hti0.le (2 * α - 1)
            have := rpow_nonneg hh0p.le (1 - α)
            gcongr
        _ = 2 * h ^ α * ti ^ α := by rw [htone]
        _ ≤ 2 * B * h ^ α * T ^ α := by
            have e1 := mul_le_mul_of_nonneg_left htiα hc
            have e3 : 0 ≤ 2 * h ^ α * T ^ α := mul_nonneg hc (rpow_nonneg hT0.le _)
            have e2 : 2 * h ^ α * T ^ α ≤ 2 * B * h ^ α * T ^ α := by nlinarith
            linarith

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

set_option linter.unusedSectionVars false

/-- **Weighted slopes of the endpoint terms.** If `E_0 = 0` and
`‖E_k‖ ≤ h_{k-1}^{1+α} (c₁ K_{α+1}(t_k) + c₂ e^{λ t_k} t_k^{2α-1})`, then under (6.8)
`e^{-λ t_{i+1}} t_{i+1}^{1-α} ‖δ_i E‖ ≤ (1 + 2B) h^α (c₁ T/Γ(α+1) + c₂ T^α)`. -/
lemma Mesh.weighted_slope_endpoint_le (m : Mesh T) (hα0 : 0 < α) (hα1 : α < 1)
    {B lam c₁ c₂ h : ℝ} (hB : 1 ≤ B) (hlam : 0 ≤ lam) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hpast : ∀ i < m.N, ∀ j ≤ i, m.h j ≤ B * m.h i) (hh : ∀ i < m.N, m.h i ≤ h)
    {Er : ℕ → E} (hE0 : Er 0 = 0)
    (hE : ∀ k, 1 ≤ k → k ≤ m.N → ‖Er k‖ ≤ m.h (k - 1) ^ (1 + α) *
      (c₁ * kernelInt α (m.t k) + c₂ * exp (lam * m.t k) * m.t k ^ (2 * α - 1)))
    {i : ℕ} (hi : i < m.N) :
    exp (-(lam * m.t (i + 1))) * m.t (i + 1) ^ (1 - α) * ‖m.slope Er i‖ ≤
      (1 + 2 * B) * h ^ α * (c₁ * T / Gamma (α + 1) + c₂ * T ^ α) := by
  set b := m.t (i + 1) with hb
  have hhi : 0 < m.h i := m.h_pos hi
  have hb0 : 0 < b := (m.t_nonneg hi.le).trans_lt (m.lt_succ i hi)
  have hbT : b ≤ T := m.t_le_T hi
  have hT0 : 0 < T := hb0.trans_le hbT
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  have hh0 : 0 ≤ h := hhi.le.trans (hh i hi)
  have hhα : 0 ≤ h ^ α := rpow_nonneg hh0 _
  have hexpb : exp (-(lam * b)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hexpb0 : 0 ≤ exp (-(lam * b)) := (exp_pos _).le
  have hbα1 : 0 ≤ b ^ (1 - α) := rpow_nonneg hb0.le _
  set Cst := c₁ * T / Gamma (α + 1) + c₂ * T ^ α with hCst
  have hCst0 : 0 ≤ Cst := by have := rpow_nonneg hT0.le α; positivity
  -- The slope splits into the two endpoint values.
  have hslope : ‖m.slope Er i‖ ≤ (m.h i)⁻¹ * ‖Er (i + 1)‖ + (m.h i)⁻¹ * ‖Er i‖ := by
    simp only [Mesh.slope, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhi.le)]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hhi.le)
  -- Part A: the new endpoint.
  have hA : exp (-(lam * b)) * b ^ (1 - α) * ((m.h i)⁻¹ * ‖Er (i + 1)‖) ≤ h ^ α * Cst := by
    have h1 := hE (i + 1) (by omega) hi
    simp only [Nat.add_sub_cancel] at h1
    have hhpow : (m.h i)⁻¹ * m.h i ^ (1 + α) = m.h i ^ α := by
      rw [rpow_add hhi, rpow_one]; field_simp
    have hbK : b ^ (1 - α) * kernelInt α b = b / Gamma (α + 1) := by
      rw [kernelInt, mul_div_assoc', ← rpow_add hb0, show 1 - α + α = (1 : ℝ) by ring, rpow_one]
    have hbb : b ^ (1 - α) * b ^ (2 * α - 1) = b ^ α := by
      rw [← rpow_add hb0]; ring_nf
    have hee : exp (-(lam * b)) * exp (lam * b) = 1 := by rw [← exp_add]; simp
    have hK1 : 0 ≤ kernelInt α b := kernelInt_nonneg hα0 hb0.le
    calc exp (-(lam * b)) * b ^ (1 - α) * ((m.h i)⁻¹ * ‖Er (i + 1)‖)
        ≤ exp (-(lam * b)) * b ^ (1 - α) * ((m.h i)⁻¹ * (m.h i ^ (1 + α) *
          (c₁ * kernelInt α b + c₂ * exp (lam * b) * b ^ (2 * α - 1)))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hexpb0 hbα1)
          exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hhi.le)
      _ = m.h i ^ α * (c₁ * exp (-(lam * b)) * (b ^ (1 - α) * kernelInt α b) +
            c₂ * (exp (-(lam * b)) * exp (lam * b)) * (b ^ (1 - α) * b ^ (2 * α - 1))) := by
          rw [← mul_assoc ((m.h i)⁻¹), hhpow]; ring
      _ = m.h i ^ α * (c₁ * exp (-(lam * b)) * (b / Gamma (α + 1)) + c₂ * b ^ α) := by
          rw [hbK, hee, hbb]; ring
      _ ≤ h ^ α * Cst := by
          apply mul_le_mul (rpow_le_rpow hhi.le (hh i hi) hα0.le) _ (by positivity) hhα
          rw [hCst]
          have e1 : c₁ * exp (-(lam * b)) * (b / Gamma (α + 1)) ≤ c₁ * T / Gamma (α + 1) := by
            calc c₁ * exp (-(lam * b)) * (b / Gamma (α + 1)) ≤ c₁ * 1 * (T / Gamma (α + 1)) := by
                  gcongr
              _ = c₁ * T / Gamma (α + 1) := by ring
          have e2 : c₂ * b ^ α ≤ c₂ * T ^ α :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow hb0.le hbT hα0.le) hc₂
          linarith
  -- Part B: the old endpoint.
  have hB' : exp (-(lam * b)) * b ^ (1 - α) * ((m.h i)⁻¹ * ‖Er i‖) ≤ 2 * B * h ^ α * Cst := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0, hE0, norm_zero, mul_zero, mul_zero]
      positivity
    have h1 := hE i hpos hi.le
    obtain ⟨w1, w2⟩ := m.endpoint_weight_le hα0 hα1 hB hpast hh hpos hi
    have hti0 : 0 < m.t i := by
      have := m.t_lt_t hpos hi.le; rwa [m.t_zero] at this
    have hee : exp (-(lam * b)) * exp (lam * m.t i) ≤ 1 := by
      rw [← exp_add]
      exact exp_le_one_iff.mpr (by nlinarith [m.lt_succ i hi])
    set W := m.h (i - 1) ^ (1 + α) / m.h i * b ^ (1 - α) with hW
    have hW0 : 0 ≤ W := by
      have := rpow_nonneg (m.h_pos (show i - 1 < m.N by omega)).le (1 + α)
      positivity
    have hK1 : kernelInt α (m.t i) = m.t i ^ α / Gamma (α + 1) := rfl
    calc exp (-(lam * b)) * b ^ (1 - α) * ((m.h i)⁻¹ * ‖Er i‖)
        ≤ exp (-(lam * b)) * b ^ (1 - α) * ((m.h i)⁻¹ * (m.h (i - 1) ^ (1 + α) *
          (c₁ * kernelInt α (m.t i) + c₂ * exp (lam * m.t i) * m.t i ^ (2 * α - 1)))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hexpb0 hbα1)
          exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hhi.le)
      _ = c₁ / Gamma (α + 1) * exp (-(lam * b)) * (W * m.t i ^ α) +
            c₂ * (exp (-(lam * b)) * exp (lam * m.t i)) * (W * m.t i ^ (2 * α - 1)) := by
          rw [hW, hK1]; ring
      _ ≤ c₁ / Gamma (α + 1) * 1 * (2 * B * h ^ α * T) + c₂ * 1 * (2 * B * h ^ α * T ^ α) := by
          have := rpow_nonneg hti0.le α
          have := rpow_nonneg hti0.le (2 * α - 1)
          have hp1 : 0 ≤ exp (-(lam * b)) * exp (lam * m.t i) := by positivity
          gcongr
      _ = 2 * B * h ^ α * Cst := by rw [hCst]; ring
  calc exp (-(lam * b)) * b ^ (1 - α) * ‖m.slope Er i‖
      ≤ exp (-(lam * b)) * b ^ (1 - α) * ((m.h i)⁻¹ * ‖Er (i + 1)‖ + (m.h i)⁻¹ * ‖Er i‖) :=
        mul_le_mul_of_nonneg_left hslope (mul_nonneg hexpb0 hbα1)
    _ = exp (-(lam * b)) * b ^ (1 - α) * ((m.h i)⁻¹ * ‖Er (i + 1)‖) +
          exp (-(lam * b)) * b ^ (1 - α) * ((m.h i)⁻¹ * ‖Er i‖) := by ring
    _ ≤ h ^ α * Cst + 2 * B * h ^ α * Cst := add_le_add hA hB'
    _ = (1 + 2 * B) * h ^ α * Cst := by ring

/-- **The endpoint term of the predictor–corrector.** If `a_k L ≤ 1/2` and the data slopes are
at most `A + B_c e^{λr} r^{α-1}`, the PC values `U` and the AM2 quadrature `M` of their data
satisfy `‖U_k - M_k‖ ≤ h_{k-1}^{1+α} (2 L B/Γ(α+2)) (A K_{α+1}(t_k) +
B_c Γ(α)/Γ(2α) e^{λ t_k} t_k^{2α-1})`. -/
lemma Mesh.norm_pc_sub_am2Quad_le [CompleteSpace E] (m : Mesh T) (hα0 : 0 < α) (hα1 : α < 1)
    {f : E → ℝ → E} {u0 : E} {Q : Set E} {L B A Bc lam : ℝ} (hL : 0 ≤ L) (hB : 1 ≤ B)
    (hBc : 0 ≤ Bc) (hlam : 0 ≤ lam)
    (hlip : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L * ‖x - y‖)
    {U : ℕ → E} (hU : IsPCSolution α m f u0 U)
    (hUQ : ∀ n ≤ m.N, U n ∈ Q ∧ pcPredictor α m.t f u0 U n ∈ Q)
    (hpast : ∀ i < m.N, ∀ j ≤ i, m.h j ≤ B * m.h i)
    (hsmall : ∀ k, 1 ≤ k → k ≤ m.N → am2Weight α m.t k k * L ≤ 1 / 2)
    (hH : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), 0 < r →
      ‖m.slope (fun k => f (U k) (m.t k)) j‖ ≤ A + Bc * (exp (lam * r) * r ^ (α - 1)))
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m.N) :
    ‖U k - (u0 + am2Quad α m.t (fun j => f (U j) (m.t j)) k)‖ ≤
      m.h (k - 1) ^ (1 + α) * (2 * L * B / Gamma (α + 2) * (A * kernelInt α (m.t k) +
        Bc * (Gamma α / Gamma (2 * α)) * exp (lam * m.t k) * m.t k ^ (2 * α - 1))) := by
  set G : ℕ → E := fun j => f (U j) (m.t j) with hG
  set Ek := U k - (u0 + am2Quad α m.t G k) with hEk
  set VP := pcPredictor α m.t f u0 U k with hVP
  set ak := am2Weight α m.t k k with hak
  have hak_eq : ak = m.h (k - 1) ^ α / Gamma (α + 2) := m.am2Weight_diag hα0 hk1 hk
  have hak0 : 0 ≤ ak := by
    rw [hak_eq]
    exact div_nonneg (rpow_nonneg (m.h_pos (by omega)).le _) (Gamma_pos_of_pos (by linarith)).le
  have htk : m.t k ∈ Icc 0 T := ⟨m.t_nonneg hk, m.t_le_T hk⟩
  have htk0 : 0 < m.t k := by
    have := m.t_lt_t (show 0 < k by omega) hk; rwa [m.t_zero] at this
  -- `‖E_k‖ ≤ 2 a_k L ‖V^P_k - M_k‖`.
  have hEform : Ek = ak • (f VP (m.t k) - f (U k) (m.t k)) := hU.sub_am2Quad hk1 hk
  have hVPM : VP - (u0 + am2Quad α m.t G k) =
      -(am2Quad α m.t G k - ∑ i ∈ range k, ab1Weight α m.t k i • G i) := by
    rw [hVP, pcPredictor, ab1Sum]; abel
  have hE1 : ‖Ek‖ ≤ 2 * (ak * L) * ‖am2Quad α m.t G k - ∑ i ∈ range k, ab1Weight α m.t k i • G i‖ := by
    have h1 : ‖Ek‖ ≤ ak * (L * ‖VP - U k‖) := by
      rw [hEform, norm_smul, Real.norm_of_nonneg hak0]
      exact mul_le_mul_of_nonneg_left (hlip _ (hUQ k hk).2 _ (hUQ k hk).1 _ htk) hak0
    have h2 : ‖VP - U k‖ ≤ ‖am2Quad α m.t G k - ∑ i ∈ range k, ab1Weight α m.t k i • G i‖ + ‖Ek‖ := by
      have : VP - U k = (VP - (u0 + am2Quad α m.t G k)) - Ek := by rw [hEk]; abel
      rw [this, hVPM]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg]
    have hs := hsmall k hk1 hk
    rw [← hak] at hs
    have hL' : 0 ≤ ak * L := mul_nonneg hak0 hL
    nlinarith [norm_nonneg Ek, norm_nonneg (am2Quad α m.t G k - ∑ i ∈ range k, ab1Weight α m.t k i • G i)]
  -- `‖V^P_k - M_k‖ ≤ B h_{k-1} ∫_0^{t_k} K_α(t_k - r) φ(r) dr`.
  have hφint : IntervalIntegrable
      (fun r => kernel α (m.t k - r) * (A + Bc * (exp (lam * r) * r ^ (α - 1)))) volume 0 (m.t k) := by
    have h1 := (intervalIntegrable_kernel hα0 (m.t k) 0 (m.t k)).mul_const A
    have h2 := (intervalIntegrable_kernel_mul_rpow hα0 htk0 (β := α - 1) (by linarith)
      (ψ := fun r => exp (lam * r)) (by fun_prop)).const_mul Bc
    convert h1.add h2 using 1
    funext r; ring
  have hsumH := m.sum_ab1Weight_norm_le hα0 (m.slope G) hk hH hφint
  have hint_eval : ∫ r in (0 : ℝ)..m.t k, kernel α (m.t k - r) * (A + Bc * (exp (lam * r) * r ^ (α - 1))) ≤
      A * kernelInt α (m.t k) + Bc * (Gamma α / Gamma (2 * α)) * exp (lam * m.t k) * m.t k ^ (2 * α - 1) := by
    have hJ := intervalIntegrable_kernel_mul_rpow hα0 htk0 (β := α - 1) (by linarith)
      (ψ := fun r => exp (lam * r)) (by fun_prop)
    have hJ1 := intervalIntegrable_kernel_mul_rpow hα0 htk0 (β := α - 1) (by linarith)
      (ψ := fun _ => exp (lam * m.t k)) continuousOn_const
    have hfun : (fun r => kernel α (m.t k - r) * (A + Bc * (exp (lam * r) * r ^ (α - 1)))) =
        fun r => kernel α (m.t k - r) * A + Bc * (kernel α (m.t k - r) * (exp (lam * r) * r ^ (α - 1))) := by
      funext r; ring
    rw [hfun, intervalIntegral.integral_add ((intervalIntegrable_kernel hα0 _ _ _).mul_const A)
      (hJ.const_mul Bc), intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_kernel hα0, sub_zero, sub_self, kernelInt_zero hα0, sub_zero]
    have hmono : ∫ r in (0 : ℝ)..m.t k, kernel α (m.t k - r) * (exp (lam * r) * r ^ (α - 1)) ≤
        ∫ r in (0 : ℝ)..m.t k, kernel α (m.t k - r) * (exp (lam * m.t k) * r ^ (α - 1)) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo htk0.le hJ hJ1
      intro r hr
      have hK := kernel_nonneg hα0 (by linarith [hr.2] : 0 ≤ m.t k - r)
      apply mul_le_mul_of_nonneg_left _ hK
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hr.1.le _)
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2.le hlam)
    have heval : ∫ r in (0 : ℝ)..m.t k, kernel α (m.t k - r) * (exp (lam * m.t k) * r ^ (α - 1)) =
        exp (lam * m.t k) * (Gamma α / Gamma (2 * α) * m.t k ^ (2 * α - 1)) := by
      rw [← integral_kernel_mul_rpow_self hα0 htk0, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r _; ring
    rw [heval] at hmono
    have := mul_le_mul_of_nonneg_left hmono hBc
    nlinarith
  have hsum2 : ∑ i ∈ range k, ab1Weight α m.t k i * (m.h i * ‖m.slope G i‖) ≤
      B * m.h (k - 1) * ∑ i ∈ range k, ab1Weight α m.t k i * ‖m.slope G i‖ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hA0 := m.ab1Weight_nonneg hα0 hi' hk
    have hhi : m.h i ≤ B * m.h (k - 1) := hpast (k - 1) (by omega) i (by omega)
    calc ab1Weight α m.t k i * (m.h i * ‖m.slope G i‖)
        ≤ ab1Weight α m.t k i * (B * m.h (k - 1) * ‖m.slope G i‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhi (norm_nonneg _)) hA0
      _ = B * m.h (k - 1) * (ab1Weight α m.t k i * ‖m.slope G i‖) := by ring
  have hhk : 0 < m.h (k - 1) := m.h_pos (by omega)
  have hVPMb : ‖am2Quad α m.t G k - ∑ i ∈ range k, ab1Weight α m.t k i • G i‖ ≤
      B * m.h (k - 1) * (A * kernelInt α (m.t k) +
        Bc * (Gamma α / Gamma (2 * α)) * exp (lam * m.t k) * m.t k ^ (2 * α - 1)) := by
    refine (m.norm_am2Quad_sub_ab1_le hα0 G hk).trans (hsum2.trans ?_)
    apply mul_le_mul_of_nonneg_left (hsumH.trans hint_eval)
    exact mul_nonneg (by linarith) hhk.le
  calc ‖Ek‖ ≤ 2 * (ak * L) * ‖am2Quad α m.t G k - ∑ i ∈ range k, ab1Weight α m.t k i • G i‖ := hE1
    _ ≤ 2 * (ak * L) * (B * m.h (k - 1) * (A * kernelInt α (m.t k) +
        Bc * (Gamma α / Gamma (2 * α)) * exp (lam * m.t k) * m.t k ^ (2 * α - 1))) :=
        mul_le_mul_of_nonneg_left hVPMb (by have := mul_nonneg hak0 hL; positivity)
    _ = m.h (k - 1) ^ (1 + α) * (2 * L * B / Gamma (α + 2) * (A * kernelInt α (m.t k) +
        Bc * (Gamma α / Gamma (2 * α)) * exp (lam * m.t k) * m.t k ^ (2 * α - 1))) := by
        rw [hak_eq, rpow_add hhk, rpow_one]
        field_simp

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

set_option linter.unusedSectionVars false

lemma Mesh.slope_add (m : Mesh T) (U V : ℕ → E) (i : ℕ) :
    m.slope (fun k => U k + V k) i = m.slope U i + m.slope V i := by
  simp only [Mesh.slope, ← smul_add]; congr 1; abel

/-- PC values split as `U = u₀ + M + E`, with `M` the AM2 quadrature of the data. -/
lemma Mesh.slope_pc_eq (m : Mesh T) {f : E → ℝ → E} {u0 : E} {U : ℕ → E} {i : ℕ} :
    m.slope U i = m.slope (am2Quad α m.t (fun j => f (U j) (m.t j))) i +
      m.slope (fun k => U k - (u0 + am2Quad α m.t (fun j => f (U j) (m.t j)) k)) i := by
  rw [← m.slope_add]
  simp only [Mesh.slope]
  congr 1
  abel

lemma pc_endpoint_zero {m : Mesh T} {f : E → ℝ → E} {u0 : E} {U : ℕ → E}
    (hU : IsPCSolution α m f u0 U) : U 0 - (u0 + am2Quad α m.t (fun j => f (U j) (m.t j)) 0) = 0 := by
  rw [am2Quad_zero, add_zero, hU.1, sub_self]

/-- `a_k L ≤ 1/2` once `h^α ≤ Γ(α + 2)/(2 L)`. -/
lemma Mesh.am2Weight_diag_mul_le (m : Mesh T) (hα : 0 < α) {L h : ℝ} (hL : 0 ≤ L)
    (hh : ∀ i < m.N, m.h i ≤ h) (hhα : h ^ α * L ≤ Gamma (α + 2) / 2) :
    ∀ k, 1 ≤ k → k ≤ m.N → am2Weight α m.t k k * L ≤ 1 / 2 := by
  intro k hk1 hk
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  rw [m.am2Weight_diag hα hk1 hk]
  have hhk := m.h_pos (show k - 1 < m.N by omega)
  have h1 : m.h (k - 1) ^ α ≤ h ^ α := rpow_le_rpow hhk.le (hh (k - 1) (by omega)) hα.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hΓ2]
  nlinarith [mul_le_mul_of_nonneg_right h1 hL]

set_option maxHeartbeats 400000 in
/-- **Theorem 6.10, slope bound.** -/
theorem pc_slopeBound_eventually [CompleteSpace E] {B : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hB : 1 ≤ B) {f : E → ℝ → E} {u0 : E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu0Q : u0 ∈ Q) {ms : ℕ → Mesh T}
    (hpast : ∀ ℓ, ∀ i < (ms ℓ).N, ∀ j ≤ i, (ms ℓ).h j ≤ B * (ms ℓ).h i)
    (hrefine : Refining ms)
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, pcSeq α (ms ℓ).t f u0 n ∈ Q ∧
      pcPredictor α (ms ℓ).t f u0 (pcSeq α (ms ℓ).t f u0) n ∈ Q) :
    ∃ C, ∀ᶠ ℓ in atTop, SlopeBound α (ms ℓ) (pcSeq α (ms ℓ).t f u0) C := by
  have hT0 : 0 ≤ T := (ms 0).T_nonneg
  obtain ⟨L, hL, hlip⟩ := hreg.exists_lipschitz_am2 hQ
  have hlip' : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy s hs
    have := hlip x hx y hy s hs s hs
    simpa using this
  obtain ⟨Fb, hFb0, hFb⟩ := hreg.exists_bound hQ hQb hu0Q hT0
  set cα := 2 * (1 + 1 / Gamma (α + 1)) with hcα
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  have hΓ2α : 0 < Gamma (2 * α) := Gamma_pos_of_pos (by linarith)
  have hcα0 : 0 < cα := by positivity
  set lam := (8 * L * cα / α) ^ (1 / α) with hlam
  have hlam0 : 0 < lam := rpow_pos_of_pos (by positivity) _
  have hlampow : lam ^ (-α) = α / (8 * L * cα) := by
    rw [hlam, ← rpow_mul (by positivity), show 1 / α * -α = -1 by field_simp, rpow_neg_one,
      inv_div]
  set Bα := Gamma α / Gamma (2 * α) with hBα
  have hBα0 : 0 ≤ Bα := by positivity
  set PB := 2 * L * B / Gamma (α + 2) with hPB
  have hB0 : 0 ≤ B := by linarith
  have hPB0 : 0 ≤ PB := by positivity
  set K₁ := (1 + 2 * B) * (PB * L * T / Gamma (α + 1)) with hK₁
  set K₂ := (1 + 2 * B) * (PB * (2 * L) * Bα * T ^ α) with hK₂
  have hTα : 0 ≤ T ^ α := rpow_nonneg hT0 _
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  set η₀ := min (1 / (4 * (K₂ + 1))) (min (1 / (K₁ + 1)) (Gamma (α + 2) / (2 * (L + 1))))
    with hη₀
  have hη₀0 : 0 < η₀ := by
    apply lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set h₀ := min (log 2 / lam) (η₀ ^ (1 / α)) with hh₀
  have hh₀0 : 0 < h₀ := lt_min (div_pos (log_pos one_lt_two) hlam0) (rpow_pos_of_pos hη₀0 _)
  have hh₀α : h₀ ^ α ≤ η₀ := by
    calc h₀ ^ α ≤ (η₀ ^ (1 / α)) ^ α := rpow_le_rpow hh₀0.le (min_le_right _ _) hα0.le
      _ = η₀ := by rw [← rpow_mul hη₀0.le, one_div_mul_cancel hα0.ne', rpow_one]
  have hη₁ : h₀ ^ α * K₂ ≤ 1 / 4 := by
    have h1 : h₀ ^ α ≤ 1 / (4 * (K₂ + 1)) := hh₀α.trans (min_le_left _ _)
    have h2 : 0 ≤ h₀ ^ α := rpow_nonneg hh₀0.le _
    calc h₀ ^ α * K₂ ≤ 1 / (4 * (K₂ + 1)) * (K₂ + 1) :=
          mul_le_mul h1 (by linarith) hK₂0 (by positivity)
      _ = 1 / 4 := by field_simp
  have hη₂ : h₀ ^ α * K₁ ≤ 1 := by
    have h1 : h₀ ^ α ≤ 1 / (K₁ + 1) := hh₀α.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc h₀ ^ α * K₁ ≤ 1 / (K₁ + 1) * (K₁ + 1) := mul_le_mul h1 (by linarith) hK₁0 (by positivity)
      _ = 1 := by field_simp
  have hη₃ : h₀ ^ α * L ≤ Gamma (α + 2) / 2 := by
    have h1 : h₀ ^ α ≤ Gamma (α + 2) / (2 * (L + 1)) :=
      hh₀α.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc h₀ ^ α * L ≤ Gamma (α + 2) / (2 * (L + 1)) * (L + 1) :=
          mul_le_mul h1 (by linarith) hL.le (by positivity)
      _ = Gamma (α + 2) / 2 := by field_simp
  set C₀ := Fb / Gamma (α + 1) + T ^ (1 - α) * (L * kernelInt α T) + 1 with hC₀
  have hK1T : 0 ≤ kernelInt α T := kernelInt_nonneg hα0 hT0
  have hC₀0 : 0 ≤ C₀ := by have := rpow_nonneg hT0 (1 - α); positivity
  refine ⟨exp (lam * T) * (2 * C₀), ?_⟩
  filter_upwards [hrefine h₀ hh₀0] with ℓ hstep
  set m := ms ℓ
  set V := pcSeq α m.t f u0 with hVdef
  have hV := pcSeq_isPCSolution α m f u0
  set G : ℕ → E := fun k => f (V k) (m.t k) with hG
  set Er : ℕ → E := fun k => V k - (u0 + am2Quad α m.t G k) with hEr
  have hVQ : ∀ n ≤ m.N, V n ∈ Q := fun n hn => (hUQ ℓ n hn).1
  have hsmall := m.am2Weight_diag_mul_le hα0 hL.le hstep hη₃
  set val : ℕ → ℝ := fun i => exp (-(lam * m.t (i + 1))) * m.t (i + 1) ^ (1 - α) *
    ‖m.slope V i‖ with hval
  have hV0 : V 0 = u0 := hV.1
  have hG0 : ‖G 0‖ ≤ Fb := by
    simp only [hG, hV0, m.t_zero]
    exact hFb u0 hu0Q 0 ⟨le_rfl, hT0⟩
  have habs := absorb_max (N := m.N) val hC₀0 (κ := 1 / 2) le_rfl (by
    intro X hX i hi
    have hX0 : 0 ≤ X := (mul_nonneg (mul_nonneg (exp_pos _).le
      (rpow_nonneg (m.t_nonneg hi) _)) (norm_nonneg _) : 0 ≤ val i).trans (hX i hi)
    have hH : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), 0 < r →
        ‖m.slope G j‖ ≤ L + 2 * L * X * (exp (lam * r) * r ^ (α - 1)) := by
      intro j hj r hr hr0
      have hb0 : 0 < m.t (j + 1) := hr0.trans_le hr.2.le
      have hone : m.t (j + 1) ^ (1 - α) * m.t (j + 1) ^ (α - 1) = 1 := by
        rw [← rpow_add hb0]; simp
      have hexp1 : exp (-(lam * m.t (j + 1))) * exp (lam * m.t (j + 1)) = 1 := by
        rw [← exp_add]; simp
      have hsV : ‖m.slope V j‖ ≤ X * (exp (lam * m.t (j + 1)) * m.t (j + 1) ^ (α - 1)) := by
        have h1 := hX j hj
        have hw : 0 ≤ exp (lam * m.t (j + 1)) * m.t (j + 1) ^ (α - 1) := by positivity
        calc ‖m.slope V j‖ = (exp (lam * m.t (j + 1)) * m.t (j + 1) ^ (α - 1)) * val j := by
              simp only [hval]
              calc ‖m.slope V j‖ = (exp (-(lam * m.t (j + 1))) * exp (lam * m.t (j + 1))) *
                    (m.t (j + 1) ^ (1 - α) * m.t (j + 1) ^ (α - 1)) * ‖m.slope V j‖ := by
                    rw [hexp1, hone]; ring
                _ = _ := by ring
          _ ≤ (exp (lam * m.t (j + 1)) * m.t (j + 1) ^ (α - 1)) * X :=
              mul_le_mul_of_nonneg_left h1 hw
          _ = X * (exp (lam * m.t (j + 1)) * m.t (j + 1) ^ (α - 1)) := mul_comm _ _
      have hstepj := hstep j hj
      simp only [Mesh.h] at hstepj
      have he : exp (lam * m.t (j + 1)) ≤ 2 * exp (lam * r) := by
        have : lam * m.t (j + 1) ≤ lam * r + log 2 := by
          have h1 : m.t (j + 1) - r ≤ log 2 / lam := by
            linarith [hr.1, min_le_left (log 2 / lam) (η₀ ^ (1 / α))]
          have h2 := mul_le_mul_of_nonneg_left h1 hlam0.le
          rw [mul_div_cancel₀ _ hlam0.ne'] at h2
          linarith
        calc exp (lam * m.t (j + 1)) ≤ exp (lam * r + log 2) := exp_le_exp.mpr this
          _ = 2 * exp (lam * r) := by rw [exp_add, exp_log two_pos]; ring
      have hp : m.t (j + 1) ^ (α - 1) ≤ r ^ (α - 1) :=
        rpow_le_rpow_of_nonpos hr0 hr.2.le (by linarith)
      have h2 := m.norm_slope_comp_le hlip hVQ hj
      calc ‖m.slope G j‖ ≤ L + L * ‖m.slope V j‖ := h2
        _ ≤ L + L * (X * (exp (lam * m.t (j + 1)) * m.t (j + 1) ^ (α - 1))) := by gcongr
        _ ≤ L + L * (X * ((2 * exp (lam * r)) * r ^ (α - 1))) := by gcongr
        _ = L + 2 * L * X * (exp (lam * r) * r ^ (α - 1)) := by ring
    -- The quadrature part.
    have hq := m.slope_am2Quad_weighted_le hα0 hα1 G hL.le (by positivity) hlam0 hH hi
    have hqM : exp (-(lam * m.t (i + 1))) * m.t (i + 1) ^ (1 - α) *
        ‖m.slope (am2Quad α m.t G) i‖ ≤ C₀ - 1 + 1 / 4 * X := by
      calc _ ≤ ‖G 0‖ / Gamma (α + 1) + T ^ (1 - α) * (L * kernelInt α T) +
            2 * L * X * (cα * lam ^ (-α)) / α := hq
        _ ≤ Fb / Gamma (α + 1) + T ^ (1 - α) * (L * kernelInt α T) +
            2 * L * X * (cα * lam ^ (-α)) / α := by gcongr
        _ = C₀ - 1 + 1 / 4 * X := by
            rw [hlampow, hC₀]
            field_simp
            ring
    -- The endpoint part.
    have hE' : ∀ k, 1 ≤ k → k ≤ m.N → ‖Er k‖ ≤ m.h (k - 1) ^ (1 + α) *
        (PB * L * kernelInt α (m.t k) + PB * (2 * L * X) * Bα * exp (lam * m.t k) *
          m.t k ^ (2 * α - 1)) := by
      intro k hk1 hk
      have := m.norm_pc_sub_am2Quad_le hα0 hα1 (A := L) (Bc := 2 * L * X)
        hL.le hB (by positivity) hlam0.le hlip' hV (hUQ ℓ) (hpast ℓ) hsmall hH hk1 hk
      calc ‖Er k‖ ≤ _ := this
        _ = _ := by rw [hPB, hBα]; ring
    have hEs := m.weighted_slope_endpoint_le hα0 hα1 hB hlam0.le (by positivity) (by positivity)
      (hpast ℓ) hstep (Er := Er) (pc_endpoint_zero hV) hE' hi
    have hEs' : exp (-(lam * m.t (i + 1))) * m.t (i + 1) ^ (1 - α) * ‖m.slope Er i‖ ≤
        1 + 1 / 4 * X := by
      calc _ ≤ (1 + 2 * B) * h₀ ^ α * (PB * L * T / Gamma (α + 1) +
            PB * (2 * L * X) * Bα * T ^ α) := hEs
        _ = h₀ ^ α * K₁ + h₀ ^ α * K₂ * X := by rw [hK₁, hK₂]; ring
        _ ≤ 1 + 1 / 4 * X := by nlinarith
    -- Combine.
    have hsplit := m.slope_pc_eq (α := α) (f := f) (u0 := u0) (U := V) (i := i)
    calc val i = exp (-(lam * m.t (i + 1))) * m.t (i + 1) ^ (1 - α) *
          ‖m.slope (am2Quad α m.t G) i + m.slope Er i‖ := by simp only [hval]; rw [hsplit]
      _ ≤ exp (-(lam * m.t (i + 1))) * m.t (i + 1) ^ (1 - α) *
          (‖m.slope (am2Quad α m.t G) i‖ + ‖m.slope Er i‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _)
            (mul_nonneg (exp_pos _).le (rpow_nonneg (m.t_nonneg hi) _))
      _ ≤ (C₀ - 1 + 1 / 4 * X) + (1 + 1 / 4 * X) := by
          rw [mul_add]; exact add_le_add hqM hEs'
      _ = C₀ + 1 / 2 * X := by ring)
  intro i hi
  have hb0 : 0 < m.t (i + 1) := (m.t_nonneg hi.le).trans_lt (m.lt_succ i hi)
  have hexp1 : exp (lam * m.t (i + 1)) * exp (-(lam * m.t (i + 1))) = 1 := by
    rw [← exp_add]; simp
  calc m.t (i + 1) ^ (1 - α) * ‖m.slope V i‖ = exp (lam * m.t (i + 1)) * val i := by
        simp only [hval]
        rw [← mul_assoc, ← mul_assoc, hexp1, one_mul]
    _ ≤ exp (lam * T) * (2 * C₀) := by
        apply mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (m.t_le_T hi) hlam0.le))
          (habs i hi) (mul_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg (m.t_nonneg hi) _))
            (norm_nonneg _)) (exp_pos _).le

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

set_option linter.unusedSectionVars false

variable [FiniteDimensional ℝ E]

/-- **Nodal convergence of the predictor–corrector** on a refining family, from the consistency
inequality (3.11) and the 0-stability of Theorem 5.3. -/
theorem pc_nodal_convergence (hα0 : 0 < α) {f : E → ℝ → E} {u0 : E} {u : ℝ → E}
    {Q : Set E} (hQ : Convex ℝ Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T} (hrefine : Refining ms)
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, pcSeq α (ms ℓ).t f u0 n ∈ Q ∧
      pcPredictor α (ms ℓ).t f u0 (pcSeq α (ms ℓ).t f u0) n ∈ Q) :
    ∀ η > 0, ∀ᶠ ℓ in atTop, ∀ n ≤ (ms ℓ).N,
      ‖pcSeq α (ms ℓ).t f u0 n - u ((ms ℓ).t n)‖ ≤ η := by
  intro η hη
  have hT0 : 0 ≤ T := (ms 0).T_nonneg
  obtain ⟨L, hL, hlip⟩ := hreg.exists_lipschitz_am2 hQ
  have hlip' : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy s hs
    have := hlip x hx y hy s hs s hs
    simpa using this
  obtain ⟨L', hL', fh, hfh, hfhlip⟩ := exists_lipschitz_extension hL.le hT0 hlip'
  obtain ⟨Cs, hCs⟩ := pc_zeroStable (T := T) (E := E) hα0 hL'
  obtain ⟨_, hgc, hvol⟩ := hu
  set g : ℝ → E := fun s => f (u s) s with hg
  have hguc : UniformContinuousOn g (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hgc
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  set K := kernelInt α T with hK
  have hK0 : 0 ≤ K := kernelInt_nonneg hα0 hT0
  set K' := K * (1 + L' / Gamma (α + 2)) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set ε := η / ((|Cs| + 1) * (K' + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.mp hguc ε hε0
  have hm0 : 0 < min (d / 2) 1 := by positivity
  filter_upwards [hrefine _ hm0] with ℓ hstep
  set m := ms ℓ
  set U := pcSeq α m.t f u0 with hUdef
  have hUs0 : IsPCSolution α m f u0 U := pcSeq_isPCSolution α m f u0
  intro n hn
  have hstab := hCs m fh u0 univ (fun x _ y _ s => hfhlip x y s)
  set W : ℕ → E := fun k => u (m.t k) with hW
  set Φ : ℕ → (ℕ → E) → E := fun k V => am2Sum α m.t fh V k +
    am2Weight α m.t k k • fh (pcPredictor α m.t fh u0 V k) (m.t k) with hΦ
  set δ : ℕ → E := fun k => W k - (u0 + Φ k W) with hδ
  have hW0 : W 0 = u0 := by
    have := hvol 0 ⟨le_rfl, hT0⟩
    simp only [intervalIntegral.integral_same, add_zero] at this
    simp only [hW, m.t_zero, this]
  have hnode : ∀ j ≤ m.N, m.t j ∈ Icc 0 T := fun j hj => ⟨m.t_nonneg hj, m.t_le_T hj⟩
  have hfhU : ∀ j ≤ m.N, fh (U j) (m.t j) = f (U j) (m.t j) := fun j hj =>
    hfh _ (hUQ ℓ j hj).1 _ (hnode j hj)
  have hpredU : ∀ k ≤ m.N, pcPredictor α m.t fh u0 U k = pcPredictor α m.t f u0 U k := by
    intro k hk
    simp only [pcPredictor, ab1Sum]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => by
      rw [hfhU j (by have := Finset.mem_range.mp hj; omega)])
  have hUs : ∀ k, 1 ≤ k → k ≤ m.N → U k = u0 + Φ k U := by
    intro k hk1 hkN
    rw [hUs0.2 k hk1 hkN, add_assoc]
    congr 1
    simp only [hΦ, am2Sum]
    rw [hpredU k hkN, hfh _ (hUQ ℓ k hkN).2 _ (hnode k hkN)]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => by
      rw [hfhU j (by have := Finset.mem_range.mp hj; omega)])
  have hWs : ∀ k, 1 ≤ k → k ≤ m.N → W k = u0 + Φ k W + δ k := fun k _ _ =>
    (add_sub_cancel _ _).symm
  -- The residual bound.
  have hcell : ∀ k ≤ m.N, ∀ i < k, ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      ‖g s - g (m.t i)‖ ≤ ε ∧ ‖g s - g (m.t (i + 1))‖ ≤ ε := by
    intro k hk i hi s hs
    have hiN : i < m.N := by omega
    have hsT : s ∈ Icc 0 T := ⟨(m.t_nonneg hiN.le).trans hs.1, hs.2.trans (m.t_le_T hiN)⟩
    have hstepi := (hstep i hiN).trans (min_le_left _ _)
    simp only [Mesh.h] at hstepi
    constructor
    · have := hd' s hsT (m.t i) (hnode i hiN.le)
        (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2])
      rw [dist_eq_norm] at this
      exact this.le
    · have := hd' s hsT (m.t (i + 1)) (hnode (i + 1) hiN)
        (by rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1])
      rw [dist_eq_norm] at this
      exact this.le
  have hδb : ∀ k, 1 ≤ k → k ≤ m.N → ‖δ k‖ ≤ K' * ε := by
    intro k hk1 hkN
    set g' : ℝ → E := fun s => fh (u s) s with hg'
    have hg'node : ∀ j ≤ m.N, g' (m.t j) = g (m.t j) := fun j hj =>
      hfh _ (huQ _ (hnode j hj)) _ (hnode j hj)
    have hδeq : δ k = -pcResidual α m.t fh u0 u k := by
      simp only [hδ, hΦ, pcResidual, am2Sum, pcPredictor, ab1Sum, ab1Residual, hW]
      abel_nf
    have hpc := pc_consistency hα0 m fh u0 u (D := univ) (L := L') (fun x _ y _ s => hfhlip x y s)
      hk1 hkN (mem_univ _) (mem_univ _)
    have ham2 : am2Residual α m.t g' u0 u k = u0 + am2Quad α m.t (fun j => g (m.t j)) k - u (m.t k) := by
      simp only [am2Residual, am2Quad]
      congr 2
      exact Finset.sum_congr rfl (fun j hj => by
        rw [hg'node j (by have := Finset.mem_range.mp hj; omega)])
    have hab1 : ab1Residual α m.t g' u0 u k = ab1Residual α m.t g u0 u k := by
      simp only [ab1Residual]
      congr 2
      exact Finset.sum_congr rfl (fun j hj => by
        rw [hg'node j (by have := Finset.mem_range.mp hj; omega)])
    have hvk := hvol (m.t k) (hnode k hkN)
    have e1 : ‖am2Residual α m.t g' u0 u k‖ ≤ K * ε := by
      rw [ham2]
      refine (m.norm_am2_residual_le hα0 hgc hkN hvk (hcell k hkN)).trans ?_
      exact mul_le_mul_of_nonneg_right (kernelInt_le_kernelInt hα0 (m.t_nonneg hkN)
        (m.t_le_T hkN)) hε0.le
    have e2 : ‖ab1Residual α m.t g' u0 u k‖ ≤ K * ε := by
      rw [hab1]
      have := ab1_consistency hα0 m hgc hkN hvk (M := fun _ => ε)
        (fun i hi s hs => (hcell k hkN i hi s hs).1)
      refine this.trans ?_
      rw [← Finset.sum_mul, m.sum_ab1Weight hα0 k]
      exact mul_le_mul_of_nonneg_right (kernelInt_le_kernelInt hα0 (m.t_nonneg hkN)
        (m.t_le_T hkN)) hε0.le
    have hhk : m.h (k - 1) ^ α ≤ 1 := by
      apply rpow_le_one (m.h_pos (by omega)).le _ hα0.le
      exact (hstep (k - 1) (by omega)).trans (min_le_right _ _)
    have hcoef : L' * m.h (k - 1) ^ α / Gamma (α + 2) ≤ L' / Gamma (α + 2) := by
      apply div_le_div_of_nonneg_right _ hΓ2.le
      exact mul_le_of_le_one_right hL'.le hhk
    have hcoef0 : 0 ≤ L' * m.h (k - 1) ^ α / Gamma (α + 2) := by
      have := rpow_nonneg (m.h_pos (show k - 1 < m.N by omega)).le α
      positivity
    rw [hδeq, norm_neg]
    calc ‖pcResidual α m.t fh u0 u k‖ ≤ ‖am2Residual α m.t g' u0 u k‖ +
          L' * m.h (k - 1) ^ α / Gamma (α + 2) * ‖ab1Residual α m.t g' u0 u k‖ := hpc
      _ ≤ K * ε + L' / Gamma (α + 2) * (K * ε) := by
          gcongr
      _ = K' * ε := by rw [hK']; ring
  have hfinal := hstab U W δ (K' * ε) (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
    (fun _ _ => ⟨mem_univ _, mem_univ _⟩) hUs0.1 hW0 hUs hWs hδb (by positivity) n hn
  calc ‖U n - u (m.t n)‖ ≤ Cs * (K' * ε) := hfinal
    _ ≤ |Cs| * (K' * ε) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ η := by
        have h2 : 0 < (|Cs| + 1) * (K' + 1) := by positivity
        have h1 : |Cs| * K' ≤ (|Cs| + 1) * (K' + 1) := by nlinarith [abs_nonneg Cs]
        rw [hε, ← mul_assoc, mul_div_assoc', div_le_iff₀ h2]
        nlinarith [mul_le_mul_of_nonneg_right h1 hη.le]

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

set_option linter.unusedSectionVars false

/-- **The endpoint terms are small.** Under (6.8), `a_k L ≤ 1/2` and a data slope bound
`‖H_j‖ ≤ C_H r^{α-1}`, the PC endpoint terms `E = U - u₀ - M` satisfy
`t_{i+1}^{1-α} ‖δ_i E‖ ≤ K_E h^α`. -/
lemma Mesh.pc_endpoint_slope_le [CompleteSpace E] (m : Mesh T) (hα0 : 0 < α) (hα1 : α < 1)
    {f : E → ℝ → E} {u0 : E} {Q : Set E} {L B CH h : ℝ} (hL : 0 ≤ L) (hB : 1 ≤ B)
    (hCH : 0 ≤ CH) (hlip : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L * ‖x - y‖)
    (hUQ : ∀ n ≤ m.N, pcSeq α m.t f u0 n ∈ Q ∧
      pcPredictor α m.t f u0 (pcSeq α m.t f u0) n ∈ Q)
    (hpast : ∀ i < m.N, ∀ j ≤ i, m.h j ≤ B * m.h i) (hh : ∀ i < m.N, m.h i ≤ h)
    (hhα : h ^ α * L ≤ Gamma (α + 2) / 2)
    (hH : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), 0 < r →
      ‖m.slope (fun k => f (pcSeq α m.t f u0 k) (m.t k)) j‖ ≤ CH * r ^ (α - 1))
    {i : ℕ} (hi : i < m.N) :
    m.t (i + 1) ^ (1 - α) * ‖m.slope (fun k => pcSeq α m.t f u0 k -
      (u0 + am2Quad α m.t (fun j => f (pcSeq α m.t f u0 j) (m.t j)) k)) i‖ ≤
      (1 + 2 * B) * h ^ α * (2 * L * B / Gamma (α + 2) * CH * (Gamma α / Gamma (2 * α)) *
        T ^ α) := by
  have hV := pcSeq_isPCSolution α m f u0
  have hsmall := m.am2Weight_diag_mul_le hα0 hL hh hhα
  have hH' : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), 0 < r →
      ‖m.slope (fun k => f (pcSeq α m.t f u0 k) (m.t k)) j‖ ≤
        0 + CH * (exp (0 * r) * r ^ (α - 1)) := by
    intro j hj r hr hr0
    simpa using hH j hj r hr hr0
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  have hΓ2α : 0 < Gamma (2 * α) := Gamma_pos_of_pos (by linarith)
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hc₂ : 0 ≤ 2 * L * B / Gamma (α + 2) * CH * (Gamma α / Gamma (2 * α)) := by
    have : 0 ≤ B := by linarith
    positivity
  have hE' : ∀ k, 1 ≤ k → k ≤ m.N → ‖pcSeq α m.t f u0 k -
      (u0 + am2Quad α m.t (fun j => f (pcSeq α m.t f u0 j) (m.t j)) k)‖ ≤
      m.h (k - 1) ^ (1 + α) * (0 * kernelInt α (m.t k) +
        2 * L * B / Gamma (α + 2) * CH * (Gamma α / Gamma (2 * α)) * exp (0 * m.t k) *
          m.t k ^ (2 * α - 1)) := by
    intro k hk1 hk
    have := m.norm_pc_sub_am2Quad_le hα0 hα1 (A := 0) (Bc := CH) (lam := 0) hL hB hCH
      le_rfl hlip hV hUQ hpast hsmall hH' hk1 hk
    refine this.trans (le_of_eq ?_)
    ring
  have := m.weighted_slope_endpoint_le hα0 hα1 hB le_rfl le_rfl hc₂ hpast hh
    (pc_endpoint_zero hV) hE' hi
  simp only [zero_mul, neg_zero, exp_zero, one_mul, zero_div, zero_add] at this
  exact this

variable [FiniteDimensional ℝ E]

/-- **Theorem 6.10, convergence of derivatives** for the predictor–corrector, under (Reg),
(Sol_1) and (6.8). -/
theorem pc_derivativeConvergence {B : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 1 ≤ B)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (hsol : SolutionRegularity 1 α T u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
    (hpast : ∀ ℓ, ∀ i < (ms ℓ).N, ∀ j ≤ i, (ms ℓ).h j ≤ B * (ms ℓ).h i)
    (hrefine : Refining ms)
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, pcSeq α (ms ℓ).t f u0 n ∈ Q ∧
      pcPredictor α (ms ℓ).t f u0 (pcSeq α (ms ℓ).t f u0) n ∈ Q) :
    DerivativeConvergence α ms (fun ℓ => pcSeq α (ms ℓ).t f u0) u := by
  have hT0 : 0 ≤ T := (ms 0).T_nonneg
  have hu00 : u 0 = u0 := by
    have := hu.2.2 0 ⟨le_rfl, hT0⟩
    simpa using this
  have hu0Q : u0 ∈ Q := hu00 ▸ huQ 0 ⟨le_rfl, hT0⟩
  have hslope := pc_slopeBound_eventually hα0 hα1 hB hQ hQb hreg hu0Q hpast hrefine hUQ
  have hnodal := pc_nodal_convergence hα0 hQ hreg hu huQ hrefine hUQ
  obtain ⟨hdiff, ⟨Cu, hCu⟩, huc⟩ := regularity_consequences hsol
  obtain ⟨L, hL, hlip⟩ := hreg.exists_lipschitz_am2 hQ
  have hlip' : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy s hs
    have := hlip x hx y hy s hs s hs
    simpa using this
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  have hequi : ∀ δ > 0, ∀ ε > 0, ∃ ρ > 0, ∀ᶠ ℓ in atTop, ∀ i < (ms ℓ).N, ∀ j < (ms ℓ).N,
      δ ≤ (ms ℓ).t i → δ ≤ (ms ℓ).t j → |(ms ℓ).t i - (ms ℓ).t j| ≤ ρ →
        ‖(ms ℓ).slope (pcSeq α (ms ℓ).t f u0) i - (ms ℓ).slope (pcSeq α (ms ℓ).t f u0) j‖ ≤ ε := by
    intro δ hδ ε hε
    obtain ⟨C₁, hC₁⟩ := hslope
    set CH := L * T ^ (1 - α) + L * max C₁ 0 with hCH
    have hCH0 : 0 ≤ CH := by
      have := rpow_nonneg hT0 (1 - α)
      have := le_max_right C₁ 0
      positivity
    set KE := (1 + 2 * B) * (2 * L * B / Gamma (α + 2) * CH * (Gamma α / Gamma (2 * α)) *
      T ^ α) with hKE
    have hKE0 : 0 ≤ KE := by
      have : 0 ≤ B := by linarith
      have := rpow_nonneg hT0 α
      have := Gamma_pos_of_pos hα0
      have := Gamma_pos_of_pos (show 0 < 2 * α by linarith)
      positivity
    obtain ⟨ρ, hρ, hmod⟩ := exists_modulus_small (T := T) hα0 hα1 ‖f u0 0‖ CH hδ
      (ε := ε / 6) (by positivity)
    set X₀ := min (ε / (4 * (KE + 1) * (δ ^ (α - 1) + 1))) (Gamma (α + 2) / (2 * (L + 1)))
      with hX₀
    have hX₀0 : 0 < X₀ := lt_min (by positivity) (by positivity)
    set h₁ := min ρ (X₀ ^ (1 / α)) with hh₁
    have hh₁0 : 0 < h₁ := lt_min hρ (rpow_pos_of_pos hX₀0 _)
    have hh₁α : h₁ ^ α ≤ X₀ := by
      calc h₁ ^ α ≤ (X₀ ^ (1 / α)) ^ α := rpow_le_rpow hh₁0.le (min_le_right _ _) hα0.le
        _ = X₀ := by rw [← rpow_mul hX₀0.le, one_div_mul_cancel hα0.ne', rpow_one]
    have hhL : h₁ ^ α * L ≤ Gamma (α + 2) / 2 := by
      have h1 : h₁ ^ α ≤ Gamma (α + 2) / (2 * (L + 1)) := hh₁α.trans (min_le_right _ _)
      calc h₁ ^ α * L ≤ Gamma (α + 2) / (2 * (L + 1)) * (L + 1) :=
            mul_le_mul h1 (by linarith) hL.le (by positivity)
        _ = Gamma (α + 2) / 2 := by field_simp
    have hEsmall : KE * h₁ ^ α * δ ^ (α - 1) ≤ ε / 4 := by
      have h1 : h₁ ^ α ≤ ε / (4 * (KE + 1) * (δ ^ (α - 1) + 1)) := hh₁α.trans (min_le_left _ _)
      have hδp : 0 ≤ δ ^ (α - 1) := rpow_nonneg hδ.le _
      have hh0 : 0 ≤ h₁ ^ α := rpow_nonneg hh₁0.le _
      calc KE * h₁ ^ α * δ ^ (α - 1) ≤ (KE + 1) * (ε / (4 * (KE + 1) * (δ ^ (α - 1) + 1))) *
            (δ ^ (α - 1) + 1) := by
            apply mul_le_mul (mul_le_mul (by linarith) h1 hh0 (by positivity)) (by linarith) hδp
              (by positivity)
        _ = ε / 4 := by field_simp
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [hC₁, hrefine h₁ hh₁0] with ℓ hb hstep
    intro i hi j hj hδi hδj hij
    set m := ms ℓ
    set V := pcSeq α m.t f u0 with hVdef
    set G : ℕ → E := fun k => f (V k) (m.t k) with hG
    have hVQ : ∀ n ≤ m.N, V n ∈ Q := fun n hn => (hUQ ℓ n hn).1
    have hH := m.data_slope_le_of_slopeBound hα1 hL.le hlip hVQ hb
    have hV0 : V 0 = u0 := (pcSeq_isPCSolution α m f u0).1
    have hG0 : G 0 = f u0 0 := by simp only [hG, hV0, m.t_zero]
    have hstepρ : ∀ k < m.N, m.h k ≤ ρ := fun k hk => (hstep k hk).trans (min_le_left _ _)
    have hM := m.norm_slope_am2Quad_sub_le hα0 hα1 G hCH0 hδ hH hstepρ
      (fun τ hτ τ' hτ' hle hρ' => by
        have := hmod τ hτ τ' hτ' hle hρ'
        rwa [abs_norm, abs_of_nonneg hCH0, ← hG0] at this) hi hj hδi hδj hij
    have hEi := m.pc_endpoint_slope_le hα0 hα1 hL.le hB hCH0 hlip' (hUQ ℓ) (hpast ℓ) hstep hhL
      hH hi
    have hEj := m.pc_endpoint_slope_le hα0 hα1 hL.le hB hCH0 hlip' (hUQ ℓ) (hpast ℓ) hstep hhL
      hH hj
    have hEi' := hEi.trans (le_of_eq (show (1 + 2 * B) * h₁ ^ α * (2 * L * B / Gamma (α + 2) * CH *
      (Gamma α / Gamma (2 * α)) * T ^ α) = KE * h₁ ^ α by rw [hKE]; ring))
    have hEj' := hEj.trans (le_of_eq (show (1 + 2 * B) * h₁ ^ α * (2 * L * B / Gamma (α + 2) * CH *
      (Gamma α / Gamma (2 * α)) * T ^ α) = KE * h₁ ^ α by rw [hKE]; ring))
    -- Each endpoint slope is small.
    have hsmallE : ∀ k < m.N, δ ≤ m.t k →
        m.t (k + 1) ^ (1 - α) * ‖m.slope (fun n => V n - (u0 + am2Quad α m.t G n)) k‖ ≤
          KE * h₁ ^ α → ‖m.slope (fun n => V n - (u0 + am2Quad α m.t G n)) k‖ ≤ ε / 4 := by
      intro k hk hδk hEk
      have hb0 : 0 < m.t (k + 1) := hδ.trans_le (hδk.trans (m.lt_succ k hk).le)
      have hone : m.t (k + 1) ^ (α - 1) * m.t (k + 1) ^ (1 - α) = 1 := by
        rw [← rpow_add hb0]; simp
      have hpow : m.t (k + 1) ^ (α - 1) ≤ δ ^ (α - 1) :=
        rpow_le_rpow_of_nonpos hδ (hδk.trans (m.lt_succ k hk).le) (by linarith)
      have hp0 : 0 ≤ m.t (k + 1) ^ (α - 1) := rpow_nonneg hb0.le _
      calc ‖m.slope (fun n => V n - (u0 + am2Quad α m.t G n)) k‖
          = m.t (k + 1) ^ (α - 1) * (m.t (k + 1) ^ (1 - α) *
              ‖m.slope (fun n => V n - (u0 + am2Quad α m.t G n)) k‖) := by
            rw [← mul_assoc, hone, one_mul]
        _ ≤ δ ^ (α - 1) * (KE * h₁ ^ α) :=
            mul_le_mul hpow hEk (by positivity) (rpow_nonneg hδ.le _)
        _ = KE * h₁ ^ α * δ ^ (α - 1) := by ring
        _ ≤ ε / 4 := hEsmall
    have e1 := hsmallE i hi hδi hEi'
    have e2 := hsmallE j hj hδj hEj'
    rw [m.slope_pc_eq (α := α) (f := f) (u0 := u0) (U := V) (i := i),
      m.slope_pc_eq (α := α) (f := f) (u0 := u0) (U := V) (i := j)]
    calc ‖m.slope (am2Quad α m.t G) i + m.slope (fun n => V n - (u0 + am2Quad α m.t G n)) i -
          (m.slope (am2Quad α m.t G) j + m.slope (fun n => V n - (u0 + am2Quad α m.t G n)) j)‖
        = ‖(m.slope (am2Quad α m.t G) i - m.slope (am2Quad α m.t G) j) +
            m.slope (fun n => V n - (u0 + am2Quad α m.t G n)) i -
            m.slope (fun n => V n - (u0 + am2Quad α m.t G n)) j‖ := by congr 1; abel
      _ ≤ ‖m.slope (am2Quad α m.t G) i - m.slope (am2Quad α m.t G) j‖ +
            ‖m.slope (fun n => V n - (u0 + am2Quad α m.t G n)) i‖ +
            ‖m.slope (fun n => V n - (u0 + am2Quad α m.t G n)) j‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ 3 * (ε / 6) + ε / 4 + ε / 4 := by gcongr
      _ = ε := by ring
  have haway := away_from_zero_of_equicontinuous hrefine hnodal hu.1 hdiff huc hequi
  refine derivativeConvergence_of_away_from_zero hα1 haway hslope ⟨max Cu 0, fun s hs => ?_⟩
  have hs0 := hs.1
  have h1 := hCu s hs
  have hone : s ^ (1 - α) * s ^ (α - 1) = 1 := by rw [← rpow_add hs0]; simp
  calc s ^ (1 - α) * ‖deriv u s‖ ≤ s ^ (1 - α) * (max Cu 0 * s ^ (α - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hs0.le _)
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hs0.le _))
    _ = max Cu 0 := by rw [mul_comm (max Cu 0), ← mul_assoc, hone, one_mul]

end CaputoDiffEq

open Real Set Filter Topology MeasureTheory Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

set_option linter.unusedSectionVars false

variable [FiniteDimensional ℝ E]

/-- **Theorem 6.10, corrected reconstruction** for the predictor–corrector, under (Reg),
(Sol_1) and (6.8). -/
theorem pc_correctedConvergence {B : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 1 ≤ B)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (hsol : SolutionRegularity 1 α T u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
    (hpast : ∀ ℓ, ∀ i < (ms ℓ).N, ∀ j ≤ i, (ms ℓ).h j ≤ B * (ms ℓ).h i)
    (hrefine : Refining ms)
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, pcSeq α (ms ℓ).t f u0 n ∈ Q ∧
      pcPredictor α (ms ℓ).t f u0 (pcSeq α (ms ℓ).t f u0) n ∈ Q) :
    CorrectedConvergence α ms (fun ℓ => pcSeq α (ms ℓ).t f u0) u (leadingTerm α f u0) := by
  have hT0 : 0 ≤ T := (ms 0).T_nonneg
  rcases eq_or_lt_of_le hT0 with hT | hT
  · intro η _
    exact Filter.Eventually.of_forall (fun ℓ i hi => by
      have := (ms ℓ).N_eq_zero_of_T_eq_zero hT.symm
      omega)
  have hu00 : u 0 = u0 := by
    have := hu.2.2 0 ⟨le_rfl, hT0⟩
    simpa using this
  have hu0Q : u0 ∈ Q := hu00 ▸ huQ 0 ⟨le_rfl, hT0⟩
  have hDC := pc_derivativeConvergence hα0 hα1 hB hQ hQb hreg hu hsol huQ hpast hrefine hUQ
  have hasym := (initial_asymptotics hα0 hα1 hT hu (c1NearGraph_of_regHyp hreg huQ) hsol).1
  obtain ⟨C₁, hC₁⟩ := pc_slopeBound_eventually hα0 hα1 hB hQ hQb hreg hu0Q hpast hrefine hUQ
  obtain ⟨L, hL, hlip⟩ := hreg.exists_lipschitz_am2 hQ
  have hlip' : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy s hs
    have := hlip x hx y hy s hs s hs
    simpa using this
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  set CH := L * T ^ (1 - α) + L * max C₁ 0 with hCH
  have hCH0 : 0 ≤ CH := by
    have := rpow_nonneg hT0 (1 - α)
    have := le_max_right C₁ 0
    positivity
  set KE := (1 + 2 * B) * (2 * L * B / Gamma (α + 2) * CH * (Gamma α / Gamma (2 * α)) *
    T ^ α) with hKE
  have hKE0 : 0 ≤ KE := by
    have : 0 ≤ B := by linarith
    have := rpow_nonneg hT0 α
    have := Gamma_pos_of_pos hα0
    have := Gamma_pos_of_pos (show 0 < 2 * α by linarith)
    positivity
  refine correctedConvergence_of_near hα0 hα1 hrefine hDC hasym
    (Cn := CH * (Gamma α / Gamma (2 * α)) / α) (fun ε hε => ?_)
  set X₀ := min (ε / (KE + 1)) (Gamma (α + 2) / (2 * (L + 1))) with hX₀
  have hX₀0 : 0 < X₀ := lt_min (by positivity) (by positivity)
  set h₁ := X₀ ^ (1 / α) with hh₁
  have hh₁0 : 0 < h₁ := rpow_pos_of_pos hX₀0 _
  have hh₁α : h₁ ^ α = X₀ := by rw [hh₁, ← rpow_mul hX₀0.le, one_div_mul_cancel hα0.ne', rpow_one]
  have hhL : h₁ ^ α * L ≤ Gamma (α + 2) / 2 := by
    rw [hh₁α]
    calc X₀ * L ≤ Gamma (α + 2) / (2 * (L + 1)) * (L + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) hL.le (by positivity)
      _ = Gamma (α + 2) / 2 := by field_simp
  have hEsmall : KE * h₁ ^ α ≤ ε := by
    rw [hh₁α]
    calc KE * X₀ ≤ (KE + 1) * (ε / (KE + 1)) :=
          mul_le_mul (by linarith) (min_le_left _ _) hX₀0.le (by positivity)
      _ = ε := by field_simp
  filter_upwards [hC₁, hrefine h₁ hh₁0] with ℓ hb hstep
  intro i hi
  set m := ms ℓ
  set V := pcSeq α m.t f u0 with hVdef
  set G : ℕ → E := fun k => f (V k) (m.t k) with hG
  have hVQ : ∀ n ≤ m.N, V n ∈ Q := fun n hn => (hUQ ℓ n hn).1
  have hH := m.data_slope_le_of_slopeBound hα1 hL.le hlip hVQ hb
  have hV0 : V 0 = u0 := (pcSeq_isPCSolution α m f u0).1
  have hG0 : G 0 = f u0 0 := by simp only [hG, hV0, m.t_zero]
  have hM := m.weighted_slope_am2Quad_sub_leading_le hα0 hα1 G hCH0 hH hi
  rw [hG0] at hM
  have hE := m.pc_endpoint_slope_le hα0 hα1 hL.le hB hCH0 hlip' (hUQ ℓ) (hpast ℓ) hstep hhL hH hi
  have hE' := hE.trans (le_of_eq (show (1 + 2 * B) * h₁ ^ α * (2 * L * B / Gamma (α + 2) * CH *
      (Gamma α / Gamma (2 * α)) * T ^ α) = KE * h₁ ^ α by rw [hKE]; ring))
  have hsplit := m.slope_pc_eq (α := α) (f := f) (u0 := u0) (U := V) (i := i)
  have hw : 0 ≤ m.t (i + 1) ^ (1 - α) := rpow_nonneg (m.t_nonneg hi) _
  calc m.t (i + 1) ^ (1 - α) * ‖m.slope V i -
        ((m.t (i + 1) - m.t i)⁻¹ * (kernelInt α (m.t (i + 1)) - kernelInt α (m.t i))) • f u0 0‖
      = m.t (i + 1) ^ (1 - α) * ‖(m.slope (am2Quad α m.t G) i -
          ((m.t (i + 1) - m.t i)⁻¹ * (kernelInt α (m.t (i + 1)) - kernelInt α (m.t i))) • f u0 0) +
          m.slope (fun k => V k - (u0 + am2Quad α m.t G k)) i‖ := by
        rw [hsplit]; congr 2; abel
    _ ≤ m.t (i + 1) ^ (1 - α) * ‖m.slope (am2Quad α m.t G) i -
          ((m.t (i + 1) - m.t i)⁻¹ * (kernelInt α (m.t (i + 1)) - kernelInt α (m.t i))) • f u0 0‖ +
          m.t (i + 1) ^ (1 - α) * ‖m.slope (fun k => V k - (u0 + am2Quad α m.t G k)) i‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
    _ ≤ CH * (Gamma α / Gamma (2 * α)) / α * m.t (i + 1) ^ α + KE * h₁ ^ α := add_le_add hM hE'
    _ ≤ CH * (Gamma α / Gamma (2 * α)) / α * m.t (i + 1) ^ α + ε := by linarith

end CaputoDiffEq


open Real Set Filter Topology

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

variable [FiniteDimensional ℝ E]

section PCSecondDifferences

open MeasureTheory Finset

set_option linter.unusedSectionVars false

/-- The second divided difference is linear in the nodal values: scaling. -/
lemma Mesh.secondDiff_smul_seq (m : Mesh T) (U : ℕ → E) (s : ℝ) (k : ℕ) :
    m.secondDiff (fun j => s • U j) k = s • m.secondDiff U k := by
  simp only [Mesh.secondDiff, Mesh.slope]
  module

/-- **Scaled form of `secondDiffBound_of_second_diff`.** On the meshes `t_j = φ(jT/N)`, first and
second differences bounded by `τ s x^{rα-1}` and `τ² s x^{rα-2}` give weighted second divided
differences at most `s C'`, with `C'` independent of the mesh and of `s`. -/
lemma secondDiffBound_scaled {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}
    (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (m : Mesh T) (U : ℕ → E) (s : ℝ), 0 < s →
      (∀ j ≤ m.N, m.t j = φ (j * (T / m.N))) →
      (∀ j, j + 1 ≤ m.N → ‖U (j + 1) - U j‖ ≤
        (T / m.N) * s * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1)) →
      (∀ n, n + 2 ≤ m.N → ‖U (n + 2) - (2 : ℝ) • U (n + 1) + U n‖ ≤
        (T / m.N) ^ 2 * s * (((n : ℝ) + 2) * (T / m.N)) ^ (r * α - 2)) →
      ∀ k, 1 ≤ k → k < m.N → m.t (k + 1) ^ (2 - α) * ‖m.secondDiff U k‖ ≤ s * C' := by
  obtain ⟨C', hC'⟩ := secondDiffBound_of_second_diff (E := E) hP hα0 hα1 (B := 1) (Fc := 1)
    zero_le_one
  refine ⟨max C' 0, le_max_right _ _, fun m U s hs hm hδ hD2 k hk1 hk => ?_⟩
  have hs' : 0 < s⁻¹ := inv_pos.mpr hs
  have hb := hC' m (fun j => s⁻¹ • U j) hm (fun j hj => ?_) (fun n hn => ?_) k hk1 hk
  · rw [m.secondDiff_smul_seq, norm_smul, Real.norm_of_nonneg hs'.le] at hb
    have hw : 0 ≤ m.t (k + 1) ^ (2 - α) := rpow_nonneg (m.t_nonneg (by omega)) _
    have e : m.t (k + 1) ^ (2 - α) * ‖m.secondDiff U k‖ =
        s * (m.t (k + 1) ^ (2 - α) * (s⁻¹ * ‖m.secondDiff U k‖)) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (hb.trans (le_max_left _ _)) hs.le
  · have e : s⁻¹ • U (j + 1) - s⁻¹ • U j = s⁻¹ • (U (j + 1) - U j) := by rw [smul_sub]
    rw [e, norm_smul, Real.norm_of_nonneg hs'.le]
    have h := hδ j hj
    calc s⁻¹ * ‖U (j + 1) - U j‖ ≤ s⁻¹ * ((T / m.N) * s * (((j : ℝ) + 1) * (T / m.N)) ^
          (r * α - 1)) := mul_le_mul_of_nonneg_left h hs'.le
      _ = (T / m.N) * 1 * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1) := by field_simp
  · have e : s⁻¹ • U (n + 2) - (2 : ℝ) • s⁻¹ • U (n + 1) + s⁻¹ • U n =
        s⁻¹ • (U (n + 2) - (2 : ℝ) • U (n + 1) + U n) := by module
    rw [e, norm_smul, Real.norm_of_nonneg hs'.le]
    have h := hD2 n hn
    calc s⁻¹ * ‖U (n + 2) - (2 : ℝ) • U (n + 1) + U n‖ ≤ s⁻¹ * ((T / m.N) ^ 2 * s *
          (((n : ℝ) + 2) * (T / m.N)) ^ (r * α - 2)) := mul_le_mul_of_nonneg_left h hs'.le
      _ = (T / m.N) ^ 2 * 1 * (((n : ℝ) + 2) * (T / m.N)) ^ (r * α - 2) := by field_simp

/-- **Scaled form of `second_diff_uniform` for AB1 sums of data.** If the data have
second differences at most `τ² Λ x^{rα-2}`, the AB1 sums have second differences at most
`τ² (1 + Λ) B x^{rα-2}`, with `B` independent of the mesh and of `Λ`. -/
lemma second_diff_uniform_scaled {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}
    (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα0 : 0 < α) (hα1 : α < 1)
    {M Pc Fc : ℝ} (hM : 0 ≤ M) (hPc : 0 ≤ Pc) (hFc : 0 ≤ Fc) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ : ℝ) (t : ℕ → ℝ) (U G : ℕ → E) (u0 : E) (N : ℕ) (Λ : ℝ),
      0 < τ → 0 ≤ Λ → (∀ j ≤ N, t j = φ (j * τ)) → (N : ℝ) * τ ≤ T →
      (∀ m ≤ N, U m = u0 + ∑ i ∈ Finset.range m, ab1Weight α t m i • G i) →
      (∀ j ≤ N, ‖G j‖ ≤ M) →
      (∀ j, j + 1 ≤ N → ‖G (j + 1) - G j‖ ≤ τ * Pc * (((j : ℝ) + 1) * τ) ^ (r * α - 1)) →
      (∀ j, 1 ≤ j → j + 2 ≤ N → ‖G (j + 2) - (2 : ℝ) • G (j + 1) + G j‖ ≤
        τ ^ 2 * Λ * (((j : ℝ) + 1) * τ) ^ (r * α - 2)) →
      (∀ j, j + 1 ≤ N → ‖U (j + 1) - U j‖ ≤ τ * Fc * (((j : ℝ) + 1) * τ) ^ (r * α - 1)) →
      ∀ n, n + 2 ≤ N → ‖U (n + 2) - (2 : ℝ) • U (n + 1) + U n‖ ≤
        τ ^ 2 * ((1 + Λ) * B) * (((n : ℝ) + 2) * τ) ^ (r * α - 2) := by
  obtain ⟨B, hB0, hB⟩ := second_diff_uniform (E := E) hP hα0 hα1 (L := 0) le_rfl hM hPc
    zero_le_one hFc
  refine ⟨B, hB0, fun τ t U G u0 N Λ hτ hΛ ht hNT hU hGM hδG hD2G hδU n hn => ?_⟩
  set s : ℝ := 1 + Λ with hsdef
  have hs : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hs' : 0 < s⁻¹ := inv_pos.mpr hs
  have hsinv1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have key := hB τ t (fun j => s⁻¹ • U j) (fun j => s⁻¹ • G j) (s⁻¹ • u0) N hτ ht hNT
    (fun m hm => by
      rw [hU m hm, smul_add, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _)
    (fun j hj => by
      rw [norm_smul, Real.norm_of_nonneg hs'.le]
      calc s⁻¹ * ‖G j‖ ≤ 1 * M := mul_le_mul hsinv1 (hGM j hj) (norm_nonneg _) zero_le_one
        _ = M := one_mul M)
    (fun j hj => by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs'.le]
      have h0 : 0 ≤ τ * Pc * (((j : ℝ) + 1) * τ) ^ (r * α - 1) :=
        mul_nonneg (mul_nonneg hτ.le hPc) (rpow_nonneg (by positivity) _)
      calc s⁻¹ * ‖G (j + 1) - G j‖ ≤ 1 * (τ * Pc * (((j : ℝ) + 1) * τ) ^ (r * α - 1)) :=
            mul_le_mul hsinv1 (hδG j hj) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _)
    (fun j hj1 hj => by
      have e : s⁻¹ • G (j + 2) - (2 : ℝ) • s⁻¹ • G (j + 1) + s⁻¹ • G j =
          s⁻¹ • (G (j + 2) - (2 : ℝ) • G (j + 1) + G j) := by module
      rw [e, norm_smul, Real.norm_of_nonneg hs'.le]
      have h := hD2G j hj1 hj
      have hx0 : 0 ≤ (((j : ℝ) + 1) * τ) ^ (r * α - 2) := rpow_nonneg (by positivity) _
      calc s⁻¹ * ‖G (j + 2) - (2 : ℝ) • G (j + 1) + G j‖
          ≤ s⁻¹ * (τ ^ 2 * Λ * (((j : ℝ) + 1) * τ) ^ (r * α - 2)) :=
            mul_le_mul_of_nonneg_left h hs'.le
        _ = (Λ / s) * (τ ^ 2 * (((j : ℝ) + 1) * τ) ^ (r * α - 2)) := by
            rw [div_eq_inv_mul]; ring
        _ ≤ 1 * (τ ^ 2 * (((j : ℝ) + 1) * τ) ^ (r * α - 2)) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg _) hx0)
            rw [div_le_one hs]; linarith
        _ = 0 * ‖s⁻¹ • U (j + 2) - (2 : ℝ) • s⁻¹ • U (j + 1) + s⁻¹ • U j‖ +
            τ ^ 2 * 1 * (((j : ℝ) + 1) * τ) ^ (r * α - 2) := by ring)
    (fun j hj => by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs'.le]
      have h0 : 0 ≤ τ * Fc * (((j : ℝ) + 1) * τ) ^ (r * α - 1) :=
        mul_nonneg (mul_nonneg hτ.le hFc) (rpow_nonneg (by positivity) _)
      calc s⁻¹ * ‖U (j + 1) - U j‖ ≤ 1 * (τ * Fc * (((j : ℝ) + 1) * τ) ^ (r * α - 1)) :=
            mul_le_mul hsinv1 (hδU j hj) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _) n hn
  have e : s⁻¹ • U (n + 2) - (2 : ℝ) • s⁻¹ • U (n + 1) + s⁻¹ • U n =
      s⁻¹ • (U (n + 2) - (2 : ℝ) • U (n + 1) + U n) := by module
  rw [e, norm_smul, Real.norm_of_nonneg hs'.le] at key
  calc ‖U (n + 2) - (2 : ℝ) • U (n + 1) + U n‖
      = s * (s⁻¹ * ‖U (n + 2) - (2 : ℝ) • U (n + 1) + U n‖) := by field_simp
    _ ≤ s * (τ ^ 2 * B * (((n : ℝ) + 2) * τ) ^ (r * α - 2)) :=
        mul_le_mul_of_nonneg_left key hs.le
    _ = τ ^ 2 * (s * B) * (((n : ℝ) + 2) * τ) ^ (r * α - 2) := by ring


/-- **Slopes of AB1 sums of data.** If `‖G_0‖ ≤ F_b`, `‖G_{i+1} - G_i‖ ≤ C_H h_i t_{i+1}^{α-1}`
and `h_i ≤ R h_{i+1}`, the AB1 sums `u₀ + ∑_{i<n} A_{n,i} G_i` satisfy the weighted slope
bound. -/
lemma Mesh.ab1Sum_slopeBound (m : Mesh T) (hα0 : 0 < α) (hα1 : α < 1) {R Fb CH : ℝ}
    (hR : 0 ≤ R) (hstep : ∀ i, i + 1 < m.N → m.h i ≤ R * m.h (i + 1)) (G : ℕ → E) (u0 : E)
    (hG0 : ‖G 0‖ ≤ Fb) (hCH : 0 ≤ CH)
    (hH : ∀ i < m.N, ‖G (i + 1) - G i‖ ≤ CH * m.h i * m.t (i + 1) ^ (α - 1)) :
    SlopeBound α m (fun n => u0 + ∑ i ∈ Finset.range n, ab1Weight α m.t n i • G i)
      (Fb / Gamma (α + 1) + CH * (2 ^ (1 - α) * ((1 + R) ^ (1 - α) / α + 1 / α) /
        Gamma (α + 1)) * T ^ α) := by
  intro k hk
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_add_one_pos hα0
  have hFb0 : 0 ≤ Fb := (norm_nonneg _).trans hG0
  set b := m.t (k + 1) with hb
  have hb0 : 0 < b := (m.t_nonneg hk.le).trans_lt (m.lt_succ k hk)
  have hbT : b ≤ T := m.t_le_T hk
  have hhk := m.h_pos hk
  have hK : 0 ≤ kernelInt α b - kernelInt α (m.t k) :=
    sub_nonneg.mpr (kernelInt_le_kernelInt hα0 (m.t_nonneg hk.le) (m.lt_succ k hk).le)
  have hdiff : (u0 + ∑ i ∈ Finset.range (k + 1), ab1Weight α m.t (k + 1) i • G i) -
      (u0 + ∑ i ∈ Finset.range k, ab1Weight α m.t k i • G i) =
      (kernelInt α b - kernelInt α (m.t k)) • G 0 +
        ∑ i ∈ Finset.range k, slopeWeight α m.t k i • (G (i + 1) - G i) := by
    rw [add_sub_add_left_eq_sub]; exact ab1_weight_sum_succ_sub hα0 m.t_zero G k
  have hnorm : ‖m.slope (fun n => u0 + ∑ i ∈ Finset.range n, ab1Weight α m.t n i • G i) k‖ ≤
      (kernelInt α b - kernelInt α (m.t k)) / m.h k * Fb +
        CH * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
          m.t (i + 1) ^ (α - 1) := by
    simp only [Mesh.slope]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhk.le)]
    calc (m.h k)⁻¹ * ‖(kernelInt α b - kernelInt α (m.t k)) • G 0 +
          ∑ i ∈ Finset.range k, slopeWeight α m.t k i • (G (i + 1) - G i)‖
        ≤ (m.h k)⁻¹ * ((kernelInt α b - kernelInt α (m.t k)) * Fb +
          ∑ i ∈ Finset.range k, slopeWeight α m.t k i *
            (CH * m.h i * m.t (i + 1) ^ (α - 1))) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hhk.le)
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg hK]
            exact mul_le_mul_of_nonneg_left hG0 hK
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
            have hik := Finset.mem_range.mp hi
            have hd := m.slopeWeight_nonneg hα0 hk hik
            rw [norm_smul, Real.norm_of_nonneg hd]
            exact mul_le_mul_of_nonneg_left (hH i (by omega)) hd
      _ = _ := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · field_simp
          · apply Finset.sum_congr rfl; intro i _; field_simp
  have hbw : 0 ≤ b ^ (1 - α) := rpow_nonneg hb0.le _
  have hbb : b ^ (1 - α) * b ^ (α - 1) = 1 := by
    rw [← rpow_add hb0, show 1 - α + (α - 1) = (0 : ℝ) by ring, rpow_zero]
  have hfirst : b ^ (1 - α) * ((kernelInt α b - kernelInt α (m.t k)) / m.h k * Fb) ≤
      Fb / Gamma (α + 1) := by
    have h1 := m.kernelInt_succ_sub_le hα0 hα1.le hk (p := 0) (m.t_nonneg hk.le)
    simp only [sub_zero] at h1
    have h2 : (kernelInt α b - kernelInt α (m.t k)) / m.h k ≤ b ^ (α - 1) / Gamma (α + 1) := by
      rw [div_le_iff₀ hhk]
      calc _ ≤ m.h k * b ^ (α - 1) / Gamma (α + 1) := h1
        _ = _ := by ring
    calc b ^ (1 - α) * ((kernelInt α b - kernelInt α (m.t k)) / m.h k * Fb)
        ≤ b ^ (1 - α) * (b ^ (α - 1) / Gamma (α + 1) * Fb) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hFb0) hbw
      _ = (b ^ (1 - α) * b ^ (α - 1)) * Fb / Gamma (α + 1) := by ring
      _ = Fb / Gamma (α + 1) := by rw [hbb, one_mul]
  have hsecond := m.slope_sum_le_rpow hα0 hα1.le hR hstep hk
  have hbα : b ^ α ≤ T ^ α := rpow_le_rpow hb0.le hbT hα0.le
  have hc0 : 0 ≤ 2 ^ (1 - α) * ((1 + R) ^ (1 - α) / α + 1 / α) / Gamma (α + 1) := by
    have := rpow_nonneg (show (0 : ℝ) ≤ 1 + R by linarith) (1 - α)
    have := rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (1 - α)
    positivity
  calc b ^ (1 - α) * ‖m.slope (fun n => u0 + ∑ i ∈ Finset.range n,
        ab1Weight α m.t n i • G i) k‖
      ≤ b ^ (1 - α) * ((kernelInt α b - kernelInt α (m.t k)) / m.h k * Fb +
        CH * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
          m.t (i + 1) ^ (α - 1)) := mul_le_mul_of_nonneg_left hnorm hbw
    _ = b ^ (1 - α) * ((kernelInt α b - kernelInt α (m.t k)) / m.h k * Fb) +
        CH * (b ^ (1 - α) * ∑ i ∈ Finset.range k, m.h i * slopeWeight α m.t k i / m.h k *
          m.t (i + 1) ^ (α - 1)) := by ring
    _ ≤ Fb / Gamma (α + 1) + CH * (2 ^ (1 - α) * ((1 + R) ^ (1 - α) / α + 1 / α) /
          Gamma (α + 1) * b ^ α) :=
        add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond hCH)
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hbα (mul_nonneg hCH hc0)
        nlinarith

namespace PhiData

variable {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}

/-- On the meshes `t_j = φ(jT/N)`, adjacent steps satisfy the two-sided ratio condition with
`R = max(1, 2·4^{r-1} C/c)`. -/
lemma mesh_step_ratio_two (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (m : Mesh T)
    (hm : ∀ j ≤ m.N, m.t j = φ (j * (T / m.N))) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < m.N) :
    (max 1 (2 * 4 ^ (r - 1) * C / c))⁻¹ * m.h (i - 1) ≤ m.h i ∧
      m.h i ≤ max 1 (2 * 4 ^ (r - 1) * C / c) * m.h (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hNpos : 0 < m.N := by omega
  set τ : ℝ := T / m.N with hτdef
  have hτ : 0 < τ := div_pos hP.T_pos (Nat.cast_pos.mpr hNpos)
  have hNτ : (m.N : ℝ) * τ = T := by rw [hτdef]; field_simp
  have hj' : (j : ℝ) + 2 ≤ m.N := by exact_mod_cast hi
  set y : ℝ := ((j : ℝ) + 2) * τ with hydef
  have hy : 0 < y := by positivity
  have hyT : y ≤ T := by rw [← hNτ]; exact mul_le_mul_of_nonneg_right hj' hτ.le
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set cl : ℝ := c / (2 * 4 ^ (r - 1)) with hcl
  have hcl0 : 0 < cl := div_pos hP.c_pos (by positivity)
  have hh0 : m.h j = φ (((j : ℝ) + 1) * τ) - φ ((j : ℝ) * τ) := by
    simp only [Mesh.h]; rw [hm (j + 1) (by omega), hm j (by omega)]; push_cast; ring_nf
  have hh1 : m.h (j + 1) = φ ((((j + 1 : ℕ) : ℝ) + 1) * τ) - φ (((j + 1 : ℕ) : ℝ) * τ) := by
    simp only [Mesh.h]; rw [hm (j + 1 + 1) (by omega), hm (j + 1) (by omega)]; push_cast; ring_nf
  have hc1 : (((j + 1 : ℕ) : ℝ) + 1) * τ = y := by rw [hydef]; push_cast; ring
  have lo0 : cl * y ^ (r - 1) * τ ≤ m.h j := by
    rw [hh0]; exact hP.step_lower hτ j (by nlinarith) hy (by rw [hydef]; nlinarith)
      (by rw [hydef]; nlinarith)
  have lo1 : cl * y ^ (r - 1) * τ ≤ m.h (j + 1) := by
    rw [hh1]; exact hP.step_lower hτ (j + 1) (by rw [hc1]; exact hyT) hy (by rw [hc1]; linarith)
      (by rw [hydef]; nlinarith)
  have up0 : m.h j ≤ C * y ^ (r - 1) * τ := by
    rw [hh0]; exact hP.step_upper hτ j (by nlinarith) (by rw [hydef]; nlinarith)
  have up1 : m.h (j + 1) ≤ C * y ^ (r - 1) * τ := by
    rw [hh1]; exact hP.step_upper hτ (j + 1) (by rw [hc1]; exact hyT) (by rw [hc1])
  set R := max 1 (2 * 4 ^ (r - 1) * C / c) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hw : 0 ≤ cl * y ^ (r - 1) * τ := by positivity
  have key : C * y ^ (r - 1) * τ ≤ R * (cl * y ^ (r - 1) * τ) := by
    calc C * y ^ (r - 1) * τ = (2 * 4 ^ (r - 1) * C / c) * (cl * y ^ (r - 1) * τ) := by
          rw [hcl]; have := hP.c_pos; field_simp
      _ ≤ R * (cl * y ^ (r - 1) * τ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hw
  constructor
  · rw [inv_mul_le_iff₀ hR0]
    calc m.h j ≤ C * y ^ (r - 1) * τ := up0
      _ ≤ R * (cl * y ^ (r - 1) * τ) := key
      _ ≤ R * m.h (j + 1) := mul_le_mul_of_nonneg_left lo1 hR0.le
  · calc m.h (j + 1) ≤ C * y ^ (r - 1) * τ := up1
      _ ≤ R * (cl * y ^ (r - 1) * τ) := key
      _ ≤ R * m.h j := mul_le_mul_of_nonneg_left lo0 hR0.le

/-- Consecutive steps of the mesh `t_j = φ(jT/N)` differ by at most `C_d τ² x_{n+2}^{r-2}`. -/
lemma mesh_step_sub_le (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (m : Mesh T)
    (hm : ∀ j ≤ m.N, m.t j = φ (j * (T / m.N))) {n : ℕ} (hn : n + 2 ≤ m.N) :
    |m.h n - m.h (n + 1)| ≤ (windowUpper r C * 2 ^ |r - 2| + 4 * C) * (T / m.N) ^ 2 *
      (((n : ℝ) + 2) * (T / m.N)) ^ (r - 2) := by
  have hT := hP.T_pos
  have hr := hP.r_ge
  have hNpos : 0 < m.N := by omega
  set τ : ℝ := T / m.N with hτdef
  have hNr : (0 : ℝ) < m.N := Nat.cast_pos.mpr hNpos
  have hτ : 0 < τ := div_pos hT hNr
  have hNτ : (m.N : ℝ) * τ = T := by rw [hτdef]; field_simp
  have hn2N : ((n : ℝ) + 2) ≤ m.N := by exact_mod_cast hn
  set y : ℝ := ((n : ℝ) + 2) * τ with hydef
  have hy : 0 < y := by positivity
  have hyT : y ≤ T := by rw [← hNτ]; exact mul_le_mul_of_nonneg_right hn2N hτ.le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnτ0 : 0 ≤ (n : ℝ) * τ := mul_nonneg hn0 hτ.le
  have hyeq : y = (n : ℝ) * τ + 2 * τ := by rw [hydef]; ring
  have hhn : m.h n = φ (((n : ℝ) + 1) * τ) - φ ((n : ℝ) * τ) := by
    simp only [Mesh.h]; rw [hm (n + 1) (by omega), hm n (by omega)]; push_cast; ring_nf
  have hhn1 : m.h (n + 1) = φ ((((n + 1 : ℕ) : ℝ) + 1) * τ) - φ (((n + 1 : ℕ) : ℝ) * τ) := by
    simp only [Mesh.h]; rw [hm (n + 1 + 1) (by omega), hm (n + 1) (by omega)]
    congr 2; push_cast; ring
  have hc1 : (((n + 1 : ℕ) : ℝ) + 1) * τ = y := by rw [hydef]; push_cast; ring
  have hup1 : m.h n ≤ C * y ^ (r - 1) * τ := by
    rw [hhn]; exact hP.step_upper hτ n (by linarith) (by linarith)
  have hup2 : m.h (n + 1) ≤ C * y ^ (r - 1) * τ := by
    rw [hhn1]; exact hP.step_upper hτ (n + 1) (by rw [hc1]; exact hyT) (by rw [hc1])
  have ha0 : 0 < m.h n := m.h_pos (by omega)
  have hb0 : 0 < m.h (n + 1) := m.h_pos (by omega)
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have hy2 : y = 2 * τ := by rw [hydef, h0]; simp
    have e : y ^ (r - 1) * τ = τ ^ 2 * y ^ (r - 2) * 2 := by
      rw [show r - 1 = (r - 2) + 1 by ring, rpow_add_one hy.ne', hy2]; ring
    have h1 : |m.h n - m.h (n + 1)| ≤ 2 * (C * y ^ (r - 1) * τ) := by
      rw [abs_le]; constructor <;> linarith
    have h2 : 2 * (C * y ^ (r - 1) * τ) ≤ (windowUpper r C * 2 ^ |r - 2| + 4 * C) * τ ^ 2 *
        y ^ (r - 2) := by
      rw [mul_assoc C, e]
      have : 0 ≤ windowUpper r C * 2 ^ |r - 2| * (τ ^ 2 * y ^ (r - 2)) :=
        mul_nonneg (mul_nonneg hP.windowUpper_pos.le (by positivity))
          (mul_nonneg (sq_nonneg _) (rpow_nonneg hy.le _))
      nlinarith
    linarith
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
    have hn1τ : τ ≤ (n : ℝ) * τ := by nlinarith
    set z : ℝ := ((n : ℝ) + 1) * τ with hz
    have hzeq : z = (n : ℝ) * τ + τ := by rw [hz]; ring
    have hz0 : 0 < z := by linarith
    have hzT : z + τ ≤ T := by linarith
    have key := abs_second_diff_le_of_deriv2 (g := φ) (g' := φ₁) (g'' := φ₂) (a := z) (h := τ)
      (B := windowUpper r C * z ^ (r - 2)) hτ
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
    calc windowUpper r C * z ^ (r - 2) * τ ^ 2
        ≤ windowUpper r C * (2 ^ |r - 2| * y ^ (r - 2)) * τ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzy hP.windowUpper_pos.le)
            (sq_nonneg _)
      _ ≤ (windowUpper r C * 2 ^ |r - 2| + 4 * C) * τ ^ 2 * y ^ (r - 2) := by nlinarith

end PhiData

/-- **From second divided differences to second differences in the mesh variable.** On the
meshes `t_j = φ(jT/N)`, the slope bound `‖δ_j U‖ ≤ C₁ t_{j+1}^{α-1}` and a bound `X` on the
weighted second divided differences give
`‖U_{n+2} - 2U_{n+1} + U_n‖ ≤ τ² (K_a X + K_b) x_{n+2}^{rα-2}`. -/
lemma second_diff_of_secondDiff {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}
    (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα0 : 0 < α) (hα1 : α < 1) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ Ka Kb : ℝ, 0 ≤ Ka ∧ 0 ≤ Kb ∧ ∀ (m : Mesh T) (U : ℕ → E) (X : ℝ),
      (∀ j ≤ m.N, m.t j = φ (j * (T / m.N))) →
      (∀ j < m.N, ‖m.slope U j‖ ≤ C₁ * m.t (j + 1) ^ (α - 1)) →
      (∀ k, 1 ≤ k → k < m.N → m.t (k + 1) ^ (2 - α) * ‖m.secondDiff U k‖ ≤ X) →
      ∀ n, n + 2 ≤ m.N → ‖U (n + 2) - (2 : ℝ) • U (n + 1) + U n‖ ≤
        (T / m.N) ^ 2 * (Ka * X + Kb) * (((n : ℝ) + 2) * (T / m.N)) ^ (r * α - 2) := by
  have hT := hP.T_pos
  have hr := hP.r_ge
  set κ : ℝ := c / 2 ^ r / 2 ^ r with hκ
  have hκ0 : 0 < κ := by have := hP.c_pos; positivity
  set Cd : ℝ := PhiData.windowUpper r C * 2 ^ |r - 2| + 4 * C with hCd
  have hCd0 : 0 ≤ Cd := add_nonneg (mul_nonneg hP.windowUpper_pos.le (by positivity))
    (by linarith [hP.C_pos])
  refine ⟨C ^ 2 * κ ^ (α - 2), Cd * C₁ * κ ^ (α - 1), by positivity, by positivity,
    fun m U X hm hs1 hX n hn => ?_⟩
  have hNpos : 0 < m.N := by omega
  set τ : ℝ := T / m.N with hτdef
  have hNr : (0 : ℝ) < m.N := Nat.cast_pos.mpr hNpos
  have hτ : 0 < τ := div_pos hT hNr
  have hNτ : (m.N : ℝ) * τ = T := by rw [hτdef]; field_simp
  have hn2N : ((n : ℝ) + 2) ≤ m.N := by exact_mod_cast hn
  set y : ℝ := ((n : ℝ) + 2) * τ with hydef
  have hy : 0 < y := by positivity
  have hyT : y ≤ T := by rw [← hNτ]; exact mul_le_mul_of_nonneg_right hn2N hτ.le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the steps
  have hstep : ∀ j, j + 1 ≤ n + 2 → m.h j ≤ C * y ^ (r - 1) * τ := by
    intro j hj
    have h := hP.mesh_step_le m hm (j := j) (by omega)
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_right _ hτ.le
    apply mul_le_mul_of_nonneg_left _ hP.C_pos.le
    have hj' : (j : ℝ) + 1 ≤ (n : ℝ) + 2 := by exact_mod_cast hj
    exact rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hj' hτ.le) (by linarith)
  have hh0 : 0 < m.h n := m.h_pos (by omega)
  have hh1 : 0 < m.h (n + 1) := m.h_pos (by omega)
  have hdiff := hP.mesh_step_sub_le m hm hn
  rw [← hydef, ← hτdef] at hdiff
  -- lower bounds for the nodes
  have hκle : κ ≤ c / 2 ^ r := by
    rw [hκ]; exact div_le_self (div_pos hP.c_pos (by positivity)).le
      (one_le_rpow (by norm_num) (by linarith))
  have htn2 : κ * y ^ r ≤ m.t (n + 2) := by
    rw [hm (n + 2) hn]
    have h := hP.lower_pow (y := ((n + 2 : ℕ) : ℝ) * τ) (by positivity)
      (by push_cast; rw [← hydef]; exact hyT)
    push_cast at h ⊢
    rw [← hydef] at h ⊢
    calc κ * y ^ r ≤ c / 2 ^ r * y ^ r := mul_le_mul_of_nonneg_right hκle (rpow_nonneg hy.le _)
      _ ≤ _ := h
  have htn1 : κ * y ^ r ≤ m.t (n + 1) := by
    rw [hm (n + 1) (by omega)]
    have hx1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * τ := by positivity
    have h := hP.lower_pow (y := ((n + 1 : ℕ) : ℝ) * τ) hx1
      (by push_cast; nlinarith)
    have hhalf : y / 2 ≤ ((n + 1 : ℕ) : ℝ) * τ := by push_cast; rw [hydef]; nlinarith
    have hpow : (y / 2) ^ r ≤ (((n + 1 : ℕ) : ℝ) * τ) ^ r :=
      rpow_le_rpow (by positivity) hhalf (by linarith)
    have e : κ * y ^ r = c / 2 ^ r * (y / 2) ^ r := by
      rw [hκ, div_rpow hy.le (by norm_num)]; field_simp
    rw [e]
    calc c / 2 ^ r * (y / 2) ^ r ≤ c / 2 ^ r * (((n + 1 : ℕ) : ℝ) * τ) ^ r :=
          mul_le_mul_of_nonneg_left hpow (div_pos hP.c_pos (by positivity)).le
      _ ≤ _ := h
  have hκy : 0 < κ * y ^ r := mul_pos hκ0 (rpow_pos_of_pos hy _)
  have htn2pos : 0 < m.t (n + 2) := hκy.trans_le htn2
  have htn1pos : 0 < m.t (n + 1) := hκy.trans_le htn1
  -- the second divided difference at `n + 1`
  have hsd := hX (n + 1) (by omega) (by omega)
  rw [show n + 1 + 1 = n + 2 by ring] at hsd
  have hX0 : 0 ≤ X := le_trans (mul_nonneg (rpow_nonneg htn2pos.le _) (norm_nonneg _)) hsd
  have hsd' : ‖m.secondDiff U (n + 1)‖ ≤ X * (κ ^ (α - 2) * y ^ (r * (α - 2))) := by
    have hpow : m.t (n + 2) ^ (α - 2) ≤ κ ^ (α - 2) * y ^ (r * (α - 2)) := by
      calc m.t (n + 2) ^ (α - 2) ≤ (κ * y ^ r) ^ (α - 2) :=
            rpow_le_rpow_of_nonpos hκy htn2 (by linarith)
        _ = κ ^ (α - 2) * y ^ (r * (α - 2)) := by
            rw [mul_rpow hκ0.le (rpow_nonneg hy.le _), ← rpow_mul hy.le]
    have hone : m.t (n + 2) ^ (α - 2) * m.t (n + 2) ^ (2 - α) = 1 := by
      rw [← rpow_add htn2pos]; simp
    calc ‖m.secondDiff U (n + 1)‖ = m.t (n + 2) ^ (α - 2) *
          (m.t (n + 2) ^ (2 - α) * ‖m.secondDiff U (n + 1)‖) := by
          rw [← mul_assoc, hone, one_mul]
      _ ≤ (κ ^ (α - 2) * y ^ (r * (α - 2))) * X :=
          mul_le_mul hpow hsd (mul_nonneg (rpow_nonneg htn2pos.le _) (norm_nonneg _))
            (by positivity)
      _ = X * (κ ^ (α - 2) * y ^ (r * (α - 2))) := mul_comm _ _
  -- the slope at `n`
  have hsn : ‖m.slope U n‖ ≤ C₁ * (κ ^ (α - 1) * y ^ (r * (α - 1))) := by
    refine (hs1 n (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hC₁)
    calc m.t (n + 1) ^ (α - 1) ≤ (κ * y ^ r) ^ (α - 1) :=
          rpow_le_rpow_of_nonpos hκy htn1 (by linarith)
      _ = κ ^ (α - 1) * y ^ (r * (α - 1)) := by
          rw [mul_rpow hκ0.le (rpow_nonneg hy.le _), ← rpow_mul hy.le]
  -- the identity
  have hident : U (n + 2) - (2 : ℝ) • U (n + 1) + U n =
      (m.h (n + 1) * ((m.h n + m.h (n + 1)) / 2)) • m.secondDiff U (n + 1) +
        (m.h (n + 1) - m.h n) • m.slope U n := by
    have hsum : 0 < m.h n + m.h (n + 1) := by linarith
    simp only [Mesh.secondDiff, Mesh.slope, Nat.add_sub_cancel, smul_smul]
    rw [show n + 1 + 1 = n + 2 by ring]
    have e1 : m.h (n + 1) * ((m.h n + m.h (n + 1)) / 2) * (2 / (m.h n + m.h (n + 1))) =
        m.h (n + 1) := by field_simp
    rw [smul_sub, smul_smul, smul_smul, e1, mul_inv_cancel₀ hh1.ne']
    have e2 : (m.h (n + 1) - m.h n) * (m.h n)⁻¹ = m.h (n + 1) * (m.h n)⁻¹ - 1 := by
      field_simp
    rw [e2]
    module
  rw [hident]
  have hy2 : y ^ (r - 1) * y ^ (r - 1) * y ^ (r * (α - 2)) = y ^ (r * α - 2) := by
    rw [← rpow_add hy, ← rpow_add hy]; ring_nf
  have hy3 : y ^ (r - 2) * y ^ (r * (α - 1)) = y ^ (r * α - 2) := by
    rw [← rpow_add hy]; ring_nf
  have hA : m.h (n + 1) * ((m.h n + m.h (n + 1)) / 2) ≤ (C * y ^ (r - 1) * τ) ^ 2 := by
    have h1 := hstep n (by omega)
    have h2 := hstep (n + 1) (by omega)
    rw [sq]
    apply mul_le_mul h2 (by linarith) (by linarith)
      (mul_nonneg (mul_nonneg hP.C_pos.le (rpow_nonneg hy.le _)) hτ.le)
  calc ‖(m.h (n + 1) * ((m.h n + m.h (n + 1)) / 2)) • m.secondDiff U (n + 1) +
        (m.h (n + 1) - m.h n) • m.slope U n‖
      ≤ m.h (n + 1) * ((m.h n + m.h (n + 1)) / 2) * ‖m.secondDiff U (n + 1)‖ +
        |m.h n - m.h (n + 1)| * ‖m.slope U n‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        · rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    _ ≤ (C * y ^ (r - 1) * τ) ^ 2 * (X * (κ ^ (α - 2) * y ^ (r * (α - 2)))) +
        Cd * τ ^ 2 * y ^ (r - 2) * (C₁ * (κ ^ (α - 1) * y ^ (r * (α - 1)))) := by
        apply add_le_add
        · exact mul_le_mul hA hsd' (norm_nonneg _) (sq_nonneg _)
        · exact mul_le_mul hdiff hsn (norm_nonneg _) (by positivity)
    _ = τ ^ 2 * (C ^ 2 * κ ^ (α - 2) * X) * (y ^ (r - 1) * y ^ (r - 1) * y ^ (r * (α - 2))) +
        τ ^ 2 * (Cd * C₁ * κ ^ (α - 1)) * (y ^ (r - 2) * y ^ (r * (α - 1))) := by ring
    _ = τ ^ 2 * (C ^ 2 * κ ^ (α - 2) * X + Cd * C₁ * κ ^ (α - 1)) * y ^ (r * α - 2) := by
        rw [hy2, hy3]; ring


/-- **The endpoint coefficients on smooth meshes.** On the meshes `t_j = φ(jτ)`, for `n ≥ 3` the
steps `h_{j-1} = φ(jτ) - φ((j-1)τ)`, `j = n, n+1, n+2`, are samples of `ψ(z) = φ(z) - φ(z - τ)`.
With `x = (n+1)τ` and `S = x^{r-1} τ`, `ψ ≍ S` and the first two differences of `ψ^α` are at
most `C S^α (τ/x)` and `C S^α (τ/x)²`. -/
lemma PhiData.endpoint_coeff_bounds {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}
    (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα0 : 0 < α) (hα1 : α < 1)
    (m : Mesh T) (hm : ∀ j ≤ m.N, m.t j = φ (j * (T / m.N))) {n : ℕ} (hn3 : 3 ≤ n)
    (hn : n + 2 ≤ m.N) {τ x S : ℝ} (hτ : τ = T / m.N) (hx : x = ((n : ℝ) + 1) * τ)
    (hS : S = x ^ (r - 1) * τ) :
    PhiData.windowLower r c * S ≤ m.h n ∧
    m.h n ^ α ≤ (PhiData.windowUpper r C * S) ^ α ∧
    |m.h (n + 1) ^ α - m.h n ^ α| ≤
      α * PhiData.windowLower r c ^ (α - 1) * PhiData.windowUpper r C * S ^ α * (τ / x) ∧
    |m.h n ^ α - m.h (n - 1) ^ α| ≤
      α * PhiData.windowLower r c ^ (α - 1) * PhiData.windowUpper r C * S ^ α * (τ / x) ∧
    |m.h (n + 1) ^ α - 2 * m.h n ^ α + m.h (n - 1) ^ α| ≤
      (α * (1 - α) * PhiData.windowLower r c ^ (α - 2) * PhiData.windowUpper r C ^ 2 +
        α * PhiData.windowLower r c ^ (α - 1) * PhiData.windowUpper r C) * S ^ α *
          (τ / x) ^ 2 := by
  set c₁ := PhiData.windowLower r c with hc₁def
  set C₁ := PhiData.windowUpper r C with hC₁def
  have hc₁ : 0 < c₁ := hP.windowLower_pos
  have hC₁ : 0 < C₁ := hP.windowUpper_pos
  have hNpos : 0 < m.N := by omega
  have hτ0 : 0 < τ := by rw [hτ]; exact div_pos hP.T_pos (Nat.cast_pos.mpr hNpos)
  have hNτ : (m.N : ℝ) * τ = T := by rw [hτ]; field_simp
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnN : (n : ℝ) + 2 ≤ m.N := by exact_mod_cast hn
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxT : x + τ ≤ T := by
    rw [hx, ← hNτ]; nlinarith [mul_le_mul_of_nonneg_right hnN hτ0.le]
  have hwin1 : x / 2 ≤ x - 2 * τ := by rw [hx]; nlinarith
  have hwin2 : x + τ ≤ 2 * x := by rw [hx]; nlinarith
  have hS0 : 0 < S := by rw [hS]; exact mul_pos (rpow_pos_of_pos hx0 _) hτ0
  have hSx : x ^ (r - 2) * τ = S / x := by
    rw [hS, show r - 2 = (r - 1) - 1 by ring, rpow_sub_one hx0.ne']; field_simp
  have hSx2 : x ^ (r - 3) * τ = S / x ^ 2 := by
    rw [hS, show r - 3 = ((r - 1) - 1) - 1 by ring, rpow_sub_one hx0.ne',
      rpow_sub_one hx0.ne']; field_simp
  -- the function `ψ` and its derivatives
  set ψ : ℝ → ℝ := fun z => φ z - φ (z - τ) with hψ
  set ψ₁ : ℝ → ℝ := fun z => φ₁ z - φ₁ (z - τ) with hψ₁
  set ψ₂ : ℝ → ℝ := fun z => φ₂ z - φ₂ (z - τ) with hψ₂
  have ht : ∀ j ≤ m.N, m.t j = φ ((j : ℝ) * τ) := fun j hj => by rw [hm j hj, hτ]
  have hstep : ∀ j, j + 1 ≤ m.N → m.h j = ψ (((j : ℝ) + 1) * τ) := by
    intro j hj
    simp only [Mesh.h, hψ]
    rw [ht (j + 1) hj, ht j (by omega)]
    push_cast
    congr 2; ring
  have hh0 : m.h (n - 1) = ψ (x - τ) := by
    rw [hstep (n - 1) (by omega), hx, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring_nf
  have hh1 : m.h n = ψ x := by rw [hstep n (by omega), hx]
  have hh2 : m.h (n + 1) = ψ (x + τ) := by rw [hstep (n + 1) (by omega), hx]; push_cast; ring_nf
  have hmemT : ∀ z ∈ Ioo (x - τ) (x + τ), z ∈ Ioo 0 T ∧ z - τ ∈ Ioo 0 T := by
    intro z hz
    refine ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  have hψlow : ∀ z ∈ Icc (x - τ) (x + τ), c₁ * S ≤ ψ z := by
    intro z hz
    have h := (hP.sub_window (x := x) (a := z - τ) (b := z) hx0 (by linarith [hz.1])
      (by linarith) (by linarith [hz.2]) (by linarith [hz.2])).1
    rw [show z - (z - τ) = τ by ring] at h
    calc c₁ * S = c₁ * x ^ (r - 1) * τ := by rw [hS]; ring
      _ ≤ _ := h
  have hψup : ψ x ≤ C₁ * S := by
    have h := (hP.sub_window (x := x) (a := x - τ) (b := x) hx0 (by linarith)
      (by linarith) (by linarith) (by linarith)).2
    rw [show x - (x - τ) = τ by ring] at h
    calc ψ x ≤ C₁ * x ^ (r - 1) * τ := h
      _ = C₁ * S := by rw [hS]; ring
  have hψ₁b : ∀ z ∈ Ioo (x - τ) (x + τ), |ψ₁ z| ≤ C₁ * (S / x) := by
    intro z hz
    have h := hP.abs_sub_phi₁_window (x := x) (a := z - τ) (b := z) hx0 (by linarith [hz.1])
      (by linarith) (by linarith [hz.2]) (by linarith [hz.2])
    rw [show z - (z - τ) = τ by ring] at h
    calc |ψ₁ z| ≤ C₁ * x ^ (r - 2) * τ := h
      _ = C₁ * (S / x) := by rw [← hSx]; ring
  have hψ₂b : ∀ z ∈ Ioo (x - τ) (x + τ), |ψ₂ z| ≤ C₁ * (S / x ^ 2) := by
    intro z hz
    have h := hP.abs_sub_phi₂_window (x := x) (a := z - τ) (b := z) hx0 (by linarith [hz.1])
      (by linarith) (by linarith [hz.2]) (by linarith [hz.2])
    rw [show z - (z - τ) = τ by ring] at h
    calc |ψ₂ z| ≤ C₁ * x ^ (r - 3) * τ := h
      _ = C₁ * (S / x ^ 2) := by rw [← hSx2]; ring
  have hψd : ∀ z ∈ Ioo (x - τ) (x + τ), HasDerivAt ψ (ψ₁ z) z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hmemT z hz
    exact (hP.deriv₀ z h1).sub ((hP.deriv₀ (z - τ) h2).comp_sub_const z τ)
  have hψ₁d : ∀ z ∈ Ioo (x - τ) (x + τ), HasDerivAt ψ₁ (ψ₂ z) z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hmemT z hz
    exact (hP.deriv₁ z h1).sub ((hP.deriv₁ (z - τ) h2).comp_sub_const z τ)
  have hψc : ContinuousOn ψ (Icc (x - τ) (x + τ)) := by
    apply ContinuousOn.sub
    · exact hP.cont.mono fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · exact hP.cont.comp (continuousOn_id.sub continuousOn_const)
        fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hδ : 0 < c₁ * S := mul_pos hc₁ hS0
  -- the exponents
  have e1 : (c₁ * S) ^ (α - 1) * (C₁ * (S / x)) = c₁ ^ (α - 1) * C₁ * S ^ α / x := by
    rw [mul_rpow hc₁.le hS0.le]
    have : S ^ (α - 1) * S = S ^ α := by rw [← rpow_add_one hS0.ne']; ring_nf
    rw [← this]; field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hh1]; exact hψlow x ⟨by linarith, by linarith⟩
  · rw [hh1]
    exact rpow_le_rpow (hδ.le.trans (hψlow x ⟨by linarith, by linarith⟩)) hψup hα0.le
  · have h := abs_rpow_comp_sub_le (ψ := ψ) (ψ' := ψ₁) (a := x) (b := x + τ) (δ := c₁ * S)
      (A₁ := C₁ * (S / x)) (γ := α) (by linarith) hδ hα1.le
      (hψc.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun z hz => hψd z ⟨by linarith [hz.1], hz.2⟩)
      (fun z hz => hψlow z ⟨by linarith [hz.1], hz.2⟩)
      (fun z hz => hψ₁b z ⟨by linarith [hz.1], hz.2⟩)
    rw [hh2, hh1]
    refine h.trans (le_of_eq ?_)
    rw [abs_of_pos hα0, show x + τ - x = τ by ring, mul_assoc α, e1]
    field_simp
  · have h := abs_rpow_comp_sub_le (ψ := ψ) (ψ' := ψ₁) (a := x - τ) (b := x) (δ := c₁ * S)
      (A₁ := C₁ * (S / x)) (γ := α) (by linarith) hδ hα1.le
      (hψc.mono (Icc_subset_Icc le_rfl (by linarith)))
      (fun z hz => hψd z ⟨hz.1, by linarith [hz.2]⟩)
      (fun z hz => hψlow z ⟨hz.1, by linarith [hz.2]⟩)
      (fun z hz => hψ₁b z ⟨hz.1, by linarith [hz.2]⟩)
    rw [hh1, hh0]
    refine h.trans (le_of_eq ?_)
    rw [abs_of_pos hα0, show x - (x - τ) = τ by ring, mul_assoc α, e1]
    field_simp
  · have h := abs_rpow_comp_second_diff_le (ψ := ψ) (ψ₁ := ψ₁) (ψ₂ := ψ₂) (a := x) (h := τ)
      (δ := c₁ * S) (A₁ := C₁ * (S / x)) (A₂ := C₁ * (S / x ^ 2)) (γ := α) hτ0 hδ hα1.le
      hψc hψd hψ₁d hψlow hψ₁b hψ₂b
    rw [hh2, hh1, hh0]
    refine h.trans (le_of_eq ?_)
    have e3 : |α * (α - 1)| = α * (1 - α) := by
      rw [abs_of_neg (by nlinarith)]; ring
    rw [e3, abs_of_pos hα0, mul_rpow hc₁.le hS0.le, mul_rpow hc₁.le hS0.le]
    have g1 : S ^ (α - 2) = S ^ α / S ^ 2 := by rw [rpow_sub hS0, rpow_two]
    have g2 : S ^ (α - 1) = S ^ α / S := rpow_sub_one hS0.ne' α
    rw [g1, g2]
    field_simp

set_option maxHeartbeats 1000000 in
/-- **Second differences of the endpoint terms.** On the meshes `t_j = φ(jT/N)`, let
`E_j = a_j e_j` with `a_j = h_{j-1}^α / Γ(α+2)` for `j = n, n+1, n+2` and `n ≥ 3`. Bounds
`‖e_{n+1}‖ ≤ K_e x_{n+1}^{rα}`, `‖e_{j+1} - e_j‖ ≤ τ F_e x_{j+1}^{rα-1}` and
`‖e_{n+2} - 2e_{n+1} + e_n‖ ≤ τ² W_e x_{n+2}^{rα-2}` give, by the discrete product rule,
`‖E_{n+2} - 2E_{n+1} + E_n‖ ≤ h_n^α τ² (K₁ W_e + K₂ F_e + K₃ K_e) x_{n+2}^{rα-2}`. -/
lemma endpoint_second_diff_le {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}
    (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ K₁ K₂ K₃ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K₃ ∧ ∀ (m : Mesh T) (Er e : ℕ → E) (n : ℕ)
      (We Fe Ke : ℝ), (∀ j ≤ m.N, m.t j = φ (j * (T / m.N))) → 3 ≤ n → n + 2 ≤ m.N →
      (∀ j, n ≤ j → j ≤ n + 2 → Er j = (m.h (j - 1) ^ α / Gamma (α + 2)) • e j) →
      ‖e (n + 1)‖ ≤ Ke * (((n : ℝ) + 1) * (T / m.N)) ^ (r * α) →
      ‖e (n + 1) - e n‖ ≤ (T / m.N) * Fe * (((n : ℝ) + 1) * (T / m.N)) ^ (r * α - 1) →
      ‖e (n + 2) - e (n + 1)‖ ≤ (T / m.N) * Fe * (((n : ℝ) + 2) * (T / m.N)) ^ (r * α - 1) →
      ‖e (n + 2) - (2 : ℝ) • e (n + 1) + e n‖ ≤
        (T / m.N) ^ 2 * We * (((n : ℝ) + 2) * (T / m.N)) ^ (r * α - 2) →
      ‖Er (n + 2) - (2 : ℝ) • Er (n + 1) + Er n‖ ≤
        m.h n ^ α * ((T / m.N) ^ 2 * (K₁ * We + K₂ * Fe + K₃ * Ke) *
          (((n : ℝ) + 2) * (T / m.N)) ^ (r * α - 2)) := by
  set c₁ := PhiData.windowLower r c with hc₁def
  set C₁ := PhiData.windowUpper r C with hC₁def
  have hc₁ : 0 < c₁ := hP.windowLower_pos
  have hC₁ : 0 < C₁ := hP.windowUpper_pos
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  set a₁ : ℝ := (2 : ℝ) ^ |r * α - 1| with ha₁
  set a₂ : ℝ := (2 : ℝ) ^ |r * α - 2| with ha₂
  have ha₁0 : 0 ≤ a₁ := by positivity
  have ha₂0 : 0 ≤ a₂ := by positivity
  set Kd : ℝ := α * (1 - α) * c₁ ^ (α - 2) * C₁ ^ 2 + α * c₁ ^ (α - 1) * C₁ with hKd
  have hKd0 : 0 ≤ Kd := by
    have := rpow_nonneg hc₁.le (α - 2); have := rpow_nonneg hc₁.le (α - 1)
    have : 0 ≤ 1 - α := by linarith
    positivity
  set Kf : ℝ := α * c₁ ^ (α - 1) * C₁ with hKf
  have hKf0 : 0 ≤ Kf := by have := rpow_nonneg hc₁.le (α - 1); positivity
  have hcα : 0 < c₁ ^ α := rpow_pos_of_pos hc₁ _
  refine ⟨C₁ ^ α / Gamma (α + 2) / c₁ ^ α, Kf * (a₁ + 1) * a₂ / Gamma (α + 2) / c₁ ^ α,
    Kd * a₂ / Gamma (α + 2) / c₁ ^ α, by positivity, by positivity, by positivity,
    fun m Er e n We Fe Ke hm hn3 hn hEr he1 hδ1 hδ2 hD2 => ?_⟩
  have hNpos : 0 < m.N := by omega
  set τ : ℝ := T / m.N with hτdef
  have hτ0 : 0 < τ := div_pos hP.T_pos (Nat.cast_pos.mpr hNpos)
  set x : ℝ := ((n : ℝ) + 1) * τ with hxdef
  set y : ℝ := ((n : ℝ) + 2) * τ with hydef
  set S : ℝ := x ^ (r - 1) * τ with hSdef
  have hx0 : 0 < x := by positivity
  have hy0 : 0 < y := by positivity
  have hS0 : 0 < S := mul_pos (rpow_pos_of_pos hx0 _) hτ0
  have hxy1 : x / 2 ≤ y := by rw [hxdef, hydef]; nlinarith
  have hxy2 : y ≤ 2 * x := by rw [hxdef, hydef]; nlinarith
  have hyx1 : y / 2 ≤ x := by rw [hxdef, hydef]; nlinarith
  have hyx2 : x ≤ 2 * y := by rw [hxdef, hydef]; nlinarith
  obtain ⟨hlow, hA1, hA21, hA10, hD2A⟩ :=
    hP.endpoint_coeff_bounds hα0 hα1 m hm hn3 hn hτdef hxdef hSdef
  -- nonnegativity of the constants in the hypotheses
  have hKe : 0 ≤ Ke * x ^ (r * α) := (norm_nonneg _).trans he1
  have hFe : 0 ≤ τ * Fe * x ^ (r * α - 1) := (norm_nonneg _).trans hδ1
  have hWe : 0 ≤ τ ^ 2 * We * y ^ (r * α - 2) := (norm_nonneg _).trans hD2
  have hFe0 : 0 ≤ Fe := by
    by_contra hneg
    exact absurd hFe (not_le.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hτ0
      (not_le.mp hneg)) (rpow_pos_of_pos hx0 _)))
  have hWe0 : 0 ≤ We := by
    by_contra hneg
    exact absurd hWe (not_le.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (pow_pos hτ0 2) (not_le.mp hneg)) (rpow_pos_of_pos hy0 _)))
  have hKe0 : 0 ≤ Ke := by
    by_contra hneg
    exact absurd hKe (not_le.mpr (mul_neg_of_neg_of_pos (not_le.mp hneg)
      (rpow_pos_of_pos hx0 _)))
  -- the identity
  set A0 : ℝ := m.h (n - 1) ^ α / Gamma (α + 2) with hA0def
  set A1 : ℝ := m.h n ^ α / Gamma (α + 2) with hA1def
  set A2 : ℝ := m.h (n + 1) ^ α / Gamma (α + 2) with hA2def
  have hE0 : Er n = A0 • e n := hEr n le_rfl (by omega)
  have hE1 : Er (n + 1) = A1 • e (n + 1) := by
    rw [hEr (n + 1) (by omega) (by omega), Nat.add_sub_cancel]
  have hE2 : Er (n + 2) = A2 • e (n + 2) := by
    rw [hEr (n + 2) (by omega) le_rfl, show n + 2 - 1 = n + 1 by omega]
  have hident : Er (n + 2) - (2 : ℝ) • Er (n + 1) + Er n =
      A1 • (e (n + 2) - (2 : ℝ) • e (n + 1) + e n) + (A2 - A1) • (e (n + 2) - e (n + 1)) +
        (A1 - A0) • (e (n + 1) - e n) + (A2 - 2 * A1 + A0) • e (n + 1) := by
    rw [hE0, hE1, hE2]; module
  -- the coefficient bounds
  have hA1b : |A1| ≤ C₁ ^ α * S ^ α / Gamma (α + 2) := by
    rw [hA1def, abs_of_nonneg (div_nonneg (rpow_nonneg (m.h_pos (by omega)).le _) hΓ2.le)]
    apply div_le_div_of_nonneg_right _ hΓ2.le
    rw [← mul_rpow hC₁.le hS0.le]; exact hA1
  have hA21b : |A2 - A1| ≤ Kf * S ^ α * (τ / x) / Gamma (α + 2) := by
    rw [hA2def, hA1def, ← sub_div, abs_div, abs_of_pos hΓ2]
    exact div_le_div_of_nonneg_right hA21 hΓ2.le
  have hA10b : |A1 - A0| ≤ Kf * S ^ α * (τ / x) / Gamma (α + 2) := by
    rw [hA1def, hA0def, ← sub_div, abs_div, abs_of_pos hΓ2]
    exact div_le_div_of_nonneg_right hA10 hΓ2.le
  have hD2Ab : |A2 - 2 * A1 + A0| ≤ Kd * S ^ α * (τ / x) ^ 2 / Gamma (α + 2) := by
    rw [hA2def, hA1def, hA0def, show m.h (n + 1) ^ α / Gamma (α + 2) -
      2 * (m.h n ^ α / Gamma (α + 2)) + m.h (n - 1) ^ α / Gamma (α + 2) =
      (m.h (n + 1) ^ α - 2 * m.h n ^ α + m.h (n - 1) ^ α) / Gamma (α + 2) by ring,
      abs_div, abs_of_pos hΓ2]
    exact div_le_div_of_nonneg_right hD2A hΓ2.le
  -- the powers of `x` and `y`
  have hy1x : y ^ (r * α - 1) ≤ a₁ * x ^ (r * α - 1) :=
    rpow_le_two_rpow_abs_mul_of_half_le hx0 hxy1 hxy2 _
  have hx2y : x ^ (r * α - 2) ≤ a₂ * y ^ (r * α - 2) :=
    rpow_le_two_rpow_abs_mul_of_half_le hy0 hyx1 hyx2 _
  have hxx1 : x ^ (r * α - 1) / x = x ^ (r * α - 2) := by
    rw [← rpow_sub_one hx0.ne']; ring_nf
  have hxx2 : x ^ (r * α) / x ^ 2 = x ^ (r * α - 2) := by
    rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_cast, ← rpow_sub hx0]
  have hSα : S ^ α ≤ m.h n ^ α / c₁ ^ α := by
    rw [← div_rpow (m.h_pos (by omega)).le hc₁.le]
    apply rpow_le_rpow hS0.le _ hα0.le
    rw [le_div_iff₀ hc₁]; linarith
  have hSα0 : 0 ≤ S ^ α := rpow_nonneg hS0.le _
  have hy2 : 0 ≤ y ^ (r * α - 2) := rpow_nonneg hy0.le _
  -- the four terms
  have t1 : ‖A1 • (e (n + 2) - (2 : ℝ) • e (n + 1) + e n)‖ ≤
      S ^ α * (τ ^ 2 * (C₁ ^ α / Gamma (α + 2) * We) * y ^ (r * α - 2)) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |A1| * ‖e (n + 2) - (2 : ℝ) • e (n + 1) + e n‖
        ≤ (C₁ ^ α * S ^ α / Gamma (α + 2)) * (τ ^ 2 * We * y ^ (r * α - 2)) :=
          mul_le_mul hA1b hD2 (norm_nonneg _) ((abs_nonneg _).trans hA1b)
      _ = _ := by ring
  have t23 : ‖(A2 - A1) • (e (n + 2) - e (n + 1))‖ + ‖(A1 - A0) • (e (n + 1) - e n)‖ ≤
      S ^ α * (τ ^ 2 * (Kf * (a₁ + 1) * a₂ / Gamma (α + 2) * Fe) * y ^ (r * α - 2)) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 : ‖e (n + 2) - e (n + 1)‖ ≤ τ * Fe * (a₁ * x ^ (r * α - 1)) :=
      hδ2.trans (mul_le_mul_of_nonneg_left hy1x (mul_nonneg hτ0.le hFe0))
    have hc : 0 ≤ Kf * S ^ α * (τ / x) / Gamma (α + 2) := by positivity
    calc |A2 - A1| * ‖e (n + 2) - e (n + 1)‖ + |A1 - A0| * ‖e (n + 1) - e n‖
        ≤ (Kf * S ^ α * (τ / x) / Gamma (α + 2)) * (τ * Fe * (a₁ * x ^ (r * α - 1))) +
          (Kf * S ^ α * (τ / x) / Gamma (α + 2)) * (τ * Fe * x ^ (r * α - 1)) :=
          add_le_add (mul_le_mul hA21b h2 (norm_nonneg _) hc)
            (mul_le_mul hA10b hδ1 (norm_nonneg _) hc)
      _ = S ^ α * (τ ^ 2 * (Kf * (a₁ + 1) / Gamma (α + 2) * Fe) * (x ^ (r * α - 1) / x)) := by
          field_simp
      _ = S ^ α * (τ ^ 2 * (Kf * (a₁ + 1) / Gamma (α + 2) * Fe) * x ^ (r * α - 2)) := by
          rw [hxx1]
      _ ≤ S ^ α * (τ ^ 2 * (Kf * (a₁ + 1) / Gamma (α + 2) * Fe) * (a₂ * y ^ (r * α - 2))) := by
          apply mul_le_mul_of_nonneg_left _ hSα0
          apply mul_le_mul_of_nonneg_left hx2y
          have : 0 ≤ Kf * (a₁ + 1) / Gamma (α + 2) * Fe := by positivity
          positivity
      _ = _ := by ring
  have t4 : ‖(A2 - 2 * A1 + A0) • e (n + 1)‖ ≤
      S ^ α * (τ ^ 2 * (Kd * a₂ / Gamma (α + 2) * Ke) * y ^ (r * α - 2)) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hc : 0 ≤ Kd * S ^ α * (τ / x) ^ 2 / Gamma (α + 2) := by positivity
    calc |A2 - 2 * A1 + A0| * ‖e (n + 1)‖
        ≤ (Kd * S ^ α * (τ / x) ^ 2 / Gamma (α + 2)) * (Ke * x ^ (r * α)) :=
          mul_le_mul hD2Ab he1 (norm_nonneg _) hc
      _ = S ^ α * (τ ^ 2 * (Kd / Gamma (α + 2) * Ke) * (x ^ (r * α) / x ^ 2)) := by
          field_simp
      _ = S ^ α * (τ ^ 2 * (Kd / Gamma (α + 2) * Ke) * x ^ (r * α - 2)) := by rw [hxx2]
      _ ≤ S ^ α * (τ ^ 2 * (Kd / Gamma (α + 2) * Ke) * (a₂ * y ^ (r * α - 2))) := by
          apply mul_le_mul_of_nonneg_left _ hSα0
          apply mul_le_mul_of_nonneg_left hx2y
          have : 0 ≤ Kd / Gamma (α + 2) * Ke := by positivity
          positivity
      _ = _ := by ring
  rw [hident]
  have hsum : ‖A1 • (e (n + 2) - (2 : ℝ) • e (n + 1) + e n) + (A2 - A1) • (e (n + 2) - e (n + 1)) +
      (A1 - A0) • (e (n + 1) - e n) + (A2 - 2 * A1 + A0) • e (n + 1)‖ ≤
      S ^ α * (τ ^ 2 * (C₁ ^ α / Gamma (α + 2) * We +
        Kf * (a₁ + 1) * a₂ / Gamma (α + 2) * Fe + Kd * a₂ / Gamma (α + 2) * Ke) *
          y ^ (r * α - 2)) := by
    have h : ‖A1 • (e (n + 2) - (2 : ℝ) • e (n + 1) + e n) + (A2 - A1) • (e (n + 2) - e (n + 1)) +
        (A1 - A0) • (e (n + 1) - e n) + (A2 - 2 * A1 + A0) • e (n + 1)‖ ≤
        ‖A1 • (e (n + 2) - (2 : ℝ) • e (n + 1) + e n)‖ + ‖(A2 - A1) • (e (n + 2) - e (n + 1))‖ +
        ‖(A1 - A0) • (e (n + 1) - e n)‖ + ‖(A2 - 2 * A1 + A0) • e (n + 1)‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact norm_add_le _ _
    refine h.trans ?_
    calc _ ≤ S ^ α * (τ ^ 2 * (C₁ ^ α / Gamma (α + 2) * We) * y ^ (r * α - 2)) +
          S ^ α * (τ ^ 2 * (Kf * (a₁ + 1) * a₂ / Gamma (α + 2) * Fe) * y ^ (r * α - 2)) +
          S ^ α * (τ ^ 2 * (Kd * a₂ / Gamma (α + 2) * Ke) * y ^ (r * α - 2)) := by
          linarith [t1, t23, t4]
      _ = _ := by ring
  refine hsum.trans ?_
  have hbr : 0 ≤ τ ^ 2 * (C₁ ^ α / Gamma (α + 2) * We +
      Kf * (a₁ + 1) * a₂ / Gamma (α + 2) * Fe + Kd * a₂ / Gamma (α + 2) * Ke) *
        y ^ (r * α - 2) := by positivity
  calc S ^ α * (τ ^ 2 * (C₁ ^ α / Gamma (α + 2) * We +
        Kf * (a₁ + 1) * a₂ / Gamma (α + 2) * Fe + Kd * a₂ / Gamma (α + 2) * Ke) *
          y ^ (r * α - 2))
      ≤ (m.h n ^ α / c₁ ^ α) * (τ ^ 2 * (C₁ ^ α / Gamma (α + 2) * We +
        Kf * (a₁ + 1) * a₂ / Gamma (α + 2) * Fe + Kd * a₂ / Gamma (α + 2) * Ke) *
          y ^ (r * α - 2)) := mul_le_mul_of_nonneg_right hSα hbr
    _ = _ := by ring


set_option maxHeartbeats 1000000 in
/-- **Second differences of the AM2 quadrature of data, case `h_{k-1} + h_k < θ t_{k+1}`.**
As `Mesh.secondDiff_am2Quad_case_two`, but the data `G` are controlled through a sequence `U`
that need not be the AM2 quadrature of `G` (for the predictor–corrector, `U` is the corrected
sequence and `G_j = f(U_j, t_j)`): `X` bounds the weighted second differences of `U`. -/
theorem Mesh.secondDiff_am2Quad_case_two_data [CompleteSpace E] (m : Mesh T) (hα0 : 0 < α)
    (hα1 : α < 1) (G U : ℕ → E) {Fb CH L C₁ C₂ X R θ : ℝ} (hFb : ‖G 0‖ ≤ Fb) (hCH : 0 ≤ CH)
    (hL : 0 ≤ L) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hX : 0 ≤ X) (hR : 1 ≤ R) (hθ0 : 0 < θ)
    (hθ : θ ≤ 1 / (4 * (1 + R)))
    (hH : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), 0 < r → ‖m.slope G j‖ ≤ CH * r ^ (α - 1))
    (hs1 : ∀ j < m.N, ‖m.slope U j‖ ≤ C₁ * m.t (j + 1) ^ (α - 1))
    (hJ : ∀ j, 1 ≤ j → j < m.N → ‖m.slope G j - m.slope G (j - 1)‖ ≤
      L * ‖m.slope U j - m.slope U (j - 1)‖ +
        C₂ * m.h j * (‖m.slope U j‖ + 1) ^ 2 +
        C₂ * m.h (j - 1) * (‖m.slope U (j - 1)‖ + 1) ^ 2)
    (hXb : ∀ j, 1 ≤ j → j < m.N →
      m.t (j + 1) ^ (2 - α) * ‖m.secondDiff U j‖ ≤ X)
    (hratio : ∀ i, 1 ≤ i → i < m.N → R⁻¹ * m.h (i - 1) ≤ m.h i ∧ m.h i ≤ R * m.h (i - 1))
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < m.N) (hℓ : m.h (k - 1) + m.h k < θ * m.t (k + 1)) :
    m.t (k + 1) ^ (2 - α) * ‖m.secondDiff (am2Quad α m.t G) k‖ ≤
      8 * Fb / Gamma α + 2 * CH * θ ^ (α - 2) * T ^ α / (α * Gamma α) +
        4 * θ ^ (α - 1) * CH * T ^ α / Gamma α +
        secondDiffConst α R * θ ^ α * (4 * L * T ^ α * X + 4 * C₂ * (2 * C₁ * T ^ α + T) ^ 2) := by
  set V := am2Quad α m.t G with hV
  have hkk : k - 1 + 1 = k := by omega
  set b := m.t (k + 1) with hb
  set c := m.t k with hc
  set a := m.t (k - 1) with ha
  have hac : a < c := by
    have := m.lt_succ (k - 1) (by omega); rw [hkk] at this; exact this
  have hcb : c < b := m.lt_succ k hkN
  have hℓab : m.h (k - 1) + m.h k = b - a := by simp only [Mesh.h, hkk, hb, ha]; ring
  rw [hℓab] at hℓ
  have ha0 : 0 ≤ a := m.t_nonneg (by omega)
  have hb0 : 0 < b := ha0.trans_lt (hac.trans hcb)
  have hbT : b ≤ T := m.t_le_T hkN
  have hT0 : 0 ≤ T := hb0.le.trans hbT
  have hR1 : 0 < 1 + R := by linarith
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hθR : 2 * (1 + R) * θ ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hθ (show (0 : ℝ) ≤ 2 * (1 + R) by positivity)
    have h2 : 2 * (1 + R) * (1 / (4 * (1 + R))) = 1 / 2 := by field_simp; ring
    linarith
  have hθ8 : θ ≤ 1 / 8 := by nlinarith
  have hθb : 0 < θ * b := mul_pos hθ0 hb0
  have hapos : b / 2 < a := by nlinarith
  have ha0' : 0 < a := by linarith
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk : k = 1 := by omega
    have h0 : a = 0 := by simp only [ha, hk, Nat.sub_self, m.t_zero]
    linarith
  -- The index `p`: the last node at least `θ b` before `a`.
  classical
  have hexP : ∃ j, a - θ * b < m.t (j + 1) := ⟨k - 1, by rw [hkk]; linarith⟩
  set p := Nat.find hexP with hpdef
  have hp1 : a - θ * b < m.t (p + 1) := Nat.find_spec hexP
  have hpk : p ≤ k - 2 := Nat.find_min' hexP (by rw [show k - 2 + 1 = k - 1 by omega]; linarith)
  have htp : m.t p ≤ a - θ * b := by
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · rw [h0, m.t_zero]; nlinarith
    · have := Nat.find_min hexP (show p - 1 < p by omega)
      rw [show p - 1 + 1 = p by omega] at this
      exact not_lt.mp this
  have hpN : p < m.N := by omega
  have hhp1 : m.h (p + 1) ≤ b - m.t (p + 1) := by
    simp only [Mesh.h]
    linarith [m.t_le_t (show p + 1 + 1 ≤ k + 1 by omega) hkN]
  have hhp : m.h p ≤ R * m.h (p + 1) := by
    have := (hratio (p + 1) (by omega) (by omega)).1
    rw [Nat.add_sub_cancel, inv_mul_le_iff₀ (by linarith)] at this
    exact this
  have hbp : b - m.t p ≤ 2 * (1 + R) * θ * b := by
    have e1 : b - m.t p = (b - m.t (p + 1)) + m.h p := by simp only [Mesh.h]; ring
    have e2 : b - m.t (p + 1) ≤ 2 * θ * b := by linarith
    have e3 : m.h p ≤ R * (2 * θ * b) :=
      hhp.trans (mul_le_mul_of_nonneg_left (hhp1.trans e2) (by linarith))
    nlinarith
  have htpb : b / 2 ≤ m.t p := by nlinarith
  have htp0 : 0 < m.t p := by linarith
  have hlag : m.t p + θ * b ≤ a := by linarith
  have htp1b : b / 2 ≤ m.t (p + 1) := by linarith [m.lt_succ p hpN]
  -- The cell function.
  obtain ⟨Hh, hHh⟩ := m.exists_cellFun (m.slope G)
  have hHb := m.norm_cellFun_le hHh hH
  set NF : ℝ → E := fun τ => kernelInt α (τ - m.t p) • m.slope G p +
    ∑ j ∈ Finset.Ioc p k, kernelInt α (max (τ - m.t j) 0) • (m.slope G j - m.slope G (j - 1))
    with hNF
  set Old : ℝ → E := fun τ => ∫ r in (0 : ℝ)..m.t p, kernel α (τ - r) • Hh r with hOld
  have hsplitC : ∀ τ ∈ Icc a b, kernelConv α Hh τ - NF τ = Old τ := by
    intro τ hτ
    rw [m.kernelConv_eq_old_add_new hα0 hHh (show p + 1 ≤ k by omega) hkN hτ]
    simp only [hNF, hOld]
    abel
  -- Averages over the two cells.
  have hsk : m.slope V k = (b - c)⁻¹ • ∫ τ in c..b, (kernel α τ • G 0 + kernelConv α Hh τ) :=
    m.slope_am2Quad_eq_average hα0 G hHh hkN
  have hsk1 : m.slope V (k - 1) =
      (c - a)⁻¹ • ∫ τ in a..c, (kernel α τ • G 0 + kernelConv α Hh τ) := by
    have := m.slope_am2Quad_eq_average hα0 G hHh (show k - 1 < m.N by omega)
    simp only [hkk] at this
    exact this
  -- Integrability.
  have hK1c := continuous_kernelInt hα0
  have hNFc : Continuous NF := by
    simp only [hNF]
    apply Continuous.add (((hK1c.comp (continuous_id.sub continuous_const))).smul continuous_const)
    exact continuous_finsetSum _ (fun j _ =>
      (hK1c.comp ((continuous_id.sub continuous_const).max continuous_const)).smul continuous_const)
  have hCi1 : IntervalIntegrable (kernelConv α Hh) volume a c := by
    have := m.intervalIntegrable_kernelConv_cell hα0 hHh (show k - 1 < m.N by omega)
    simp only [hkk] at this; exact this
  have hCi2 : IntervalIntegrable (kernelConv α Hh) volume c b :=
    m.intervalIntegrable_kernelConv_cell hα0 hHh hkN
  have hKi : ∀ x y : ℝ, IntervalIntegrable (fun τ => kernel α τ • G 0) volume x y := fun x y =>
    (intervalIntegrable_kernel_self_am2 hα0 x y).smul_continuousOn continuousOn_const
  -- Decomposition of the slope difference.
  set DK := (b - c)⁻¹ * (∫ τ in c..b, kernel α τ) - (c - a)⁻¹ * ∫ τ in a..c, kernel α τ with hDK
  set DO := (b - c)⁻¹ • (∫ τ in c..b, (kernelConv α Hh τ - NF τ)) -
    (c - a)⁻¹ • ∫ τ in a..c, (kernelConv α Hh τ - NF τ) with hDO
  set DN := (b - c)⁻¹ • (∫ τ in c..b, NF τ) - (c - a)⁻¹ • ∫ τ in a..c, NF τ with hDN
  have hint_eq : ∀ x y : ℝ, IntervalIntegrable (kernelConv α Hh) volume x y →
      ∫ τ in x..y, (kernel α τ • G 0 + kernelConv α Hh τ) =
        (∫ τ in x..y, kernel α τ) • G 0 + ((∫ τ in x..y, (kernelConv α Hh τ - NF τ)) +
          ∫ τ in x..y, NF τ) := by
    intro x y hC
    rw [intervalIntegral.integral_add (hKi x y) hC, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_sub hC (hNFc.intervalIntegrable _ _), sub_add_cancel]
  have hdecomp : m.slope V k - m.slope V (k - 1) = DK • G 0 + DO + DN := by
    rw [hsk, hsk1, hint_eq c b hCi2, hint_eq a c hCi1, hDK, hDO, hDN]
    module
  -- (B1) The kernel term.
  have hB1 : |DK| ≤ (1 - α) / Gamma α * a ^ (α - 2) * (b - a) := by
    have hmono : MonotoneOn (fun τ => -kernel α τ) (Icc a b) := by
      intro x hx y _ hxy
      simp only [neg_le_neg_iff]
      exact kernel_antitone hα0 hα1 (ha0'.trans_le hx.1) hxy
    obtain ⟨h0, h1⟩ := average_diff_mono hac hcb hmono
      (intervalIntegrable_kernel_self_am2 hα0 a c).neg (intervalIntegrable_kernel_self_am2 hα0 c b).neg
    simp only [intervalIntegral.integral_neg, mul_neg] at h0 h1
    have hDKn : DK ≤ 0 := by rw [hDK]; linarith
    rw [abs_of_nonpos hDKn]
    have := kernel_sub_kernel_le hα0 hα1 ha0' (show a ≤ b by linarith)
    rw [hDK]
    linarith
  -- (B2) The old history.
  set Λ := (1 - α) / Gamma α * (θ * b) ^ (α - 2) * (CH * m.t p ^ α / α) with hΛ
  have hB2 : ‖DO‖ ≤ Λ * (b - a) := by
    rw [hDO]
    apply norm_average_diff_le hac hcb (hCi1.sub (hNFc.intervalIntegrable _ _))
      (hCi2.sub (hNFc.intervalIntegrable _ _))
    intro τ hτ
    rw [hsplitC τ hτ, hsplitC c ⟨hac.le, hcb.le⟩]
    rcases le_total τ c with h | h
    · rw [norm_sub_rev, abs_of_nonpos (by linarith)]
      have := m.norm_old_sub_le hα0 hα1 hHh hHb hpN.le hθb (hlag.trans hτ.1) h
      simp only [hOld]
      calc _ ≤ (1 - α) / Gamma α * (θ * b) ^ (α - 2) * (c - τ) * (CH * m.t p ^ α / α) := this
        _ = Λ * -(τ - c) := by rw [hΛ]; ring
    · rw [abs_of_nonneg (by linarith)]
      have := m.norm_old_sub_le hα0 hα1 hHh hHb hpN.le hθb (hlag.trans hac.le) h
      simp only [hOld]
      calc _ ≤ (1 - α) / Gamma α * (θ * b) ^ (α - 2) * (τ - c) * (CH * m.t p ^ α / α) := this
        _ = Λ * (τ - c) := by rw [hΛ]; ring
  -- (B3) The recent part.
  have hB3 : ‖DN‖ ≤ (b - a) * kernel α (a - m.t p) * ‖m.slope G p‖ +
      ∑ j ∈ Finset.Ioc p k, 2 / α * (b - a) * kernel α (b - m.t j) *
        ‖m.slope G j - m.slope G (j - 1)‖ := by
    rw [hDN]
    exact norm_avgDiff_new_le hα0 hα1 hac hcb m.t (m.slope G p)
      (fun j => m.slope G j - m.slope G (j - 1)) p (Finset.Ioc p k) (by linarith)
      (fun j hj => (m.t_le_t (Finset.mem_Ioc.mp hj).2 hkN.le).trans_lt hcb)
  -- (B4)-(B6) Pointwise bounds.
  have hB4 : kernel α (a - m.t p) ≤ kernel α (θ * b) :=
    kernel_antitone hα0 hα1 hθb (by linarith)
  have hB5 : ‖m.slope G p‖ ≤ CH * (b / 2) ^ (α - 1) := by
    have := hH p hpN (m.t p) ⟨le_rfl, m.lt_succ p hpN⟩ htp0
    exact this.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (by positivity) htpb (by linarith)) hCH)
  set Z := L * X * (b / 2) ^ (α - 2) + 4 * C₂ * (C₁ * (b / 2) ^ (α - 1) + 1) ^ 2 with hZ
  have hb2pos : 0 < b / 2 := by positivity
  have hB6 : ∀ j ∈ Finset.Ioc p k, ‖m.slope G j - m.slope G (j - 1)‖ ≤
      (m.h (j - 1) + m.h j) / 2 * Z := by
    intro j hj
    have hj' := Finset.mem_Ioc.mp hj
    have hj1 : 1 ≤ j := by omega
    have hjN : j < m.N := by omega
    have hjj : j - 1 + 1 = j := by omega
    have htj : b / 2 ≤ m.t j := htp1b.trans (m.t_le_t (show p + 1 ≤ j by omega) hjN.le)
    have htj1 : b / 2 ≤ m.t (j + 1) := htj.trans (m.lt_succ j hjN).le
    have hhj := m.h_pos hjN
    have hhj1 := m.h_pos (show j - 1 < m.N by omega)
    -- First slopes.
    have hsj : ‖m.slope U j‖ ≤ C₁ * (b / 2) ^ (α - 1) :=
      (hs1 j hjN).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos hb2pos htj1 (by linarith)) hC₁)
    have hsj1 : ‖m.slope U (j - 1)‖ ≤ C₁ * (b / 2) ^ (α - 1) := by
      have := hs1 (j - 1) (by omega)
      rw [hjj] at this
      exact this.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos hb2pos htj (by linarith)) hC₁)
    -- The second difference at `j`.
    have hsd : ‖m.slope U j - m.slope U (j - 1)‖ ≤
        (m.h (j - 1) + m.h j) / 2 * (X * (b / 2) ^ (α - 2)) := by
      have h1 := hXb j hj1 hjN
      have hsdeq : ‖m.secondDiff U j‖ = 2 / (m.h (j - 1) + m.h j) *
          ‖m.slope U j - m.slope U (j - 1)‖ := by
        rw [Mesh.secondDiff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have htpos : 0 < m.t (j + 1) := by linarith
      have h2 : ‖m.secondDiff U j‖ ≤ X * m.t (j + 1) ^ (α - 2) := by
        have hone : m.t (j + 1) ^ (α - 2) * m.t (j + 1) ^ (2 - α) = 1 := by
          rw [← rpow_add htpos]; simp
        calc ‖m.secondDiff U j‖ = m.t (j + 1) ^ (α - 2) *
              (m.t (j + 1) ^ (2 - α) * ‖m.secondDiff U j‖) := by rw [← mul_assoc, hone, one_mul]
          _ ≤ m.t (j + 1) ^ (α - 2) * X :=
              mul_le_mul_of_nonneg_left h1 (rpow_nonneg htpos.le _)
          _ = X * m.t (j + 1) ^ (α - 2) := mul_comm _ _
      have h3 : X * m.t (j + 1) ^ (α - 2) ≤ X * (b / 2) ^ (α - 2) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hb2pos htj1 (by linarith)) hX
      rw [hsdeq] at h2
      have hpos : 0 < (m.h (j - 1) + m.h j) / 2 := by positivity
      calc ‖m.slope U j - m.slope U (j - 1)‖
          = (m.h (j - 1) + m.h j) / 2 * (2 / (m.h (j - 1) + m.h j) *
              ‖m.slope U j - m.slope U (j - 1)‖) := by field_simp
        _ ≤ (m.h (j - 1) + m.h j) / 2 * (X * (b / 2) ^ (α - 2)) :=
            mul_le_mul_of_nonneg_left (h2.trans h3) hpos.le
    have hJj := hJ j hj1 hjN
    set S1 := C₁ * (b / 2) ^ (α - 1) with hS1
    have hS10 : 0 ≤ S1 := by positivity
    have q1 : (‖m.slope U j‖ + 1) ^ 2 ≤ (S1 + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have q2 : (‖m.slope U (j - 1)‖ + 1) ^ 2 ≤ (S1 + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hhsum : m.h j ≤ 2 * ((m.h (j - 1) + m.h j) / 2) := by linarith
    have hhsum1 : m.h (j - 1) ≤ 2 * ((m.h (j - 1) + m.h j) / 2) := by linarith
    have hq : 0 ≤ (S1 + 1) ^ 2 := sq_nonneg _
    calc ‖m.slope G j - m.slope G (j - 1)‖
        ≤ L * ‖m.slope U j - m.slope U (j - 1)‖ + C₂ * m.h j * (‖m.slope U j‖ + 1) ^ 2 +
            C₂ * m.h (j - 1) * (‖m.slope U (j - 1)‖ + 1) ^ 2 := hJj
      _ ≤ L * ((m.h (j - 1) + m.h j) / 2 * (X * (b / 2) ^ (α - 2))) +
            C₂ * (2 * ((m.h (j - 1) + m.h j) / 2)) * (S1 + 1) ^ 2 +
            C₂ * (2 * ((m.h (j - 1) + m.h j) / 2)) * (S1 + 1) ^ 2 := by
          gcongr
      _ = (m.h (j - 1) + m.h j) / 2 * Z := by rw [hZ]; ring
  -- (B7) The recent kernel mass.
  have hB7 : ∑ j ∈ Finset.Ioc p k, (m.h (j - 1) + m.h j) / 2 * kernel α (b - m.t j) ≤
      (1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b) := by
    refine (m.sum_hat_kernel_le hα0 hα1 hR hratio (show p ≤ k by omega) hkN).trans ?_
    have := rpow_nonneg hR1.le (2 - α)
    gcongr
    exact kernelInt_le_kernelInt hα0 (by linarith [m.t_le_T hpN.le]) hbp
  -- Assemble.
  have hba : 0 < b - a := by linarith
  have hsdk : ‖m.secondDiff V k‖ = 2 / (b - a) * ‖m.slope V k - m.slope V (k - 1)‖ := by
    rw [Mesh.secondDiff, norm_smul, hℓab, Real.norm_of_nonneg (div_nonneg (by norm_num) hba.le)]
  have hZ0 : 0 ≤ Z := by positivity
  have hsum : ∑ j ∈ Finset.Ioc p k, 2 / α * (b - a) * kernel α (b - m.t j) *
      ‖m.slope G j - m.slope G (j - 1)‖ ≤
      2 / α * (b - a) * Z * ((1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b)) := by
    calc ∑ j ∈ Finset.Ioc p k, 2 / α * (b - a) * kernel α (b - m.t j) *
          ‖m.slope G j - m.slope G (j - 1)‖
        ≤ ∑ j ∈ Finset.Ioc p k, 2 / α * (b - a) * Z *
            ((m.h (j - 1) + m.h j) / 2 * kernel α (b - m.t j)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' := Finset.mem_Ioc.mp hj
          have hK0 : 0 ≤ kernel α (b - m.t j) := kernel_nonneg hα0 (by
            linarith [m.t_le_t hj'.2 hkN.le])
          calc 2 / α * (b - a) * kernel α (b - m.t j) * ‖m.slope G j - m.slope G (j - 1)‖
              ≤ 2 / α * (b - a) * kernel α (b - m.t j) * ((m.h (j - 1) + m.h j) / 2 * Z) := by
                apply mul_le_mul_of_nonneg_left (hB6 j hj)
                exact mul_nonneg (mul_nonneg (by positivity) hba.le) hK0
            _ = 2 / α * (b - a) * Z * ((m.h (j - 1) + m.h j) / 2 * kernel α (b - m.t j)) := by ring
      _ = 2 / α * (b - a) * Z * ∑ j ∈ Finset.Ioc p k,
            (m.h (j - 1) + m.h j) / 2 * kernel α (b - m.t j) := by rw [Finset.mul_sum]
      _ ≤ 2 / α * (b - a) * Z * ((1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b)) := by
          apply mul_le_mul_of_nonneg_left hB7
          exact mul_nonneg (mul_nonneg (by positivity) hba.le) hZ0
  have hdiff : ‖m.slope V k - m.slope V (k - 1)‖ ≤
      (1 - α) / Gamma α * a ^ (α - 2) * (b - a) * Fb + Λ * (b - a) +
        (b - a) * kernel α (θ * b) * (CH * (b / 2) ^ (α - 1)) +
        2 / α * (b - a) * Z * ((1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b)) := by
    rw [hdecomp]
    have hKθ : 0 ≤ kernel α (θ * b) := kernel_nonneg hα0 hθb.le
    calc ‖DK • G 0 + DO + DN‖ ≤ |DK| * ‖G 0‖ + ‖DO‖ + ‖DN‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (1 - α) / Gamma α * a ^ (α - 2) * (b - a) * Fb + Λ * (b - a) +
            ((b - a) * kernel α (θ * b) * (CH * (b / 2) ^ (α - 1)) +
              2 / α * (b - a) * Z * ((1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b))) := by
          have e1 : |DK| * ‖G 0‖ ≤ (1 - α) / Gamma α * a ^ (α - 2) * (b - a) * Fb :=
            mul_le_mul hB1 hFb (norm_nonneg _) ((abs_nonneg _).trans hB1)
          have e3 : (b - a) * kernel α (a - m.t p) * ‖m.slope G p‖
              ≤ (b - a) * kernel α (θ * b) * (CH * (b / 2) ^ (α - 1)) := by
            have := kernel_nonneg hα0 (show (0 : ℝ) ≤ a - m.t p by linarith)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hB4 hba.le) hB5 (norm_nonneg _)
              (mul_nonneg hba.le hKθ)
          have e4 := hB3.trans (add_le_add e3 hsum)
          linarith [hB2]
      _ = _ := by ring
  -- Multiply by `b^{2-α}` and simplify each term.
  rw [hsdk]
  have hw : 0 ≤ b ^ (2 - α) := rpow_nonneg hb0.le _
  have hmain : b ^ (2 - α) * (2 / (b - a) * ‖m.slope V k - m.slope V (k - 1)‖) ≤
      b ^ (2 - α) * (2 * ((1 - α) / Gamma α * a ^ (α - 2) * Fb) + 2 * Λ +
        2 * (kernel α (θ * b) * (CH * (b / 2) ^ (α - 1))) +
        4 / α * Z * ((1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b))) := by
    apply mul_le_mul_of_nonneg_left _ hw
    calc 2 / (b - a) * ‖m.slope V k - m.slope V (k - 1)‖
        ≤ 2 / (b - a) * ((1 - α) / Gamma α * a ^ (α - 2) * (b - a) * Fb + Λ * (b - a) +
          (b - a) * kernel α (θ * b) * (CH * (b / 2) ^ (α - 1)) +
          2 / α * (b - a) * Z * ((1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b))) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = _ := by field_simp; ring
  refine hmain.trans ?_
  -- Term-by-term bounds.
  have hFb0 : 0 ≤ Fb := (norm_nonneg _).trans hFb
  have t1 := secondDiff_term_one hα0 hα1 hb0 hapos.le hFb0
  have t2 : b ^ (2 - α) * (2 * Λ) ≤ 2 * CH * θ ^ (α - 2) * T ^ α / (α * Gamma α) := by
    rw [hΛ]
    exact secondDiff_term_two hα0 hα1 hb0 hθ0 hCH htp0.le (m.t_le_T hpN.le)
  have t3 := secondDiff_term_three (CH := CH) hα0 hb0 hbT hθ0 hCH
  have t4 : b ^ (2 - α) * (4 / α * Z * ((1 + R) ^ (2 - α) / 2 *
      kernelInt α (2 * (1 + R) * θ * b))) ≤
      secondDiffConst α R * θ ^ α * (4 * L * T ^ α * X + 4 * C₂ * (2 * C₁ * T ^ α + T) ^ 2) := by
    rw [hZ]
    exact secondDiff_term_four hα0 hα1 hb0 hbT hθ0 hR hL hX hC₁ hC₂
  calc b ^ (2 - α) * (2 * ((1 - α) / Gamma α * a ^ (α - 2) * Fb) + 2 * Λ +
        2 * (kernel α (θ * b) * (CH * (b / 2) ^ (α - 1))) +
        4 / α * Z * ((1 + R) ^ (2 - α) / 2 * kernelInt α (2 * (1 + R) * θ * b)))
      = b ^ (2 - α) * (2 * ((1 - α) / Gamma α * a ^ (α - 2) * Fb)) + b ^ (2 - α) * (2 * Λ) +
          b ^ (2 - α) * (2 * (kernel α (θ * b) * (CH * (b / 2) ^ (α - 1)))) +
          b ^ (2 - α) * (4 / α * Z * ((1 + R) ^ (2 - α) / 2 *
            kernelInt α (2 * (1 + R) * θ * b))) := by ring
    _ ≤ _ := by linarith [t1, t2, t3, t4]


/-- The AB1 predictor stays within `F_b K_{α+1}(t_k)` of `u₀` when the data are bounded by
`F_b`. -/
lemma Mesh.norm_pcPredictor_sub_le (m : Mesh T) (hα0 : 0 < α) {f : E → ℝ → E} {u0 : E}
    {U : ℕ → E} {Fb : ℝ} (hG : ∀ i ≤ m.N, ‖f (U i) (m.t i)‖ ≤ Fb) {k : ℕ} (hk : k ≤ m.N) :
    ‖pcPredictor α m.t f u0 U k - u0‖ ≤ Fb * kernelInt α (m.t k) := by
  rw [pcPredictor, add_sub_cancel_left, ab1Sum, ← m.sum_ab1Weight hα0 k, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hik := Finset.mem_range.mp hi
  have hw := m.ab1Weight_nonneg hα0 hik hk
  rw [norm_smul, Real.norm_of_nonneg hw, mul_comm Fb]
  exact mul_le_mul_of_nonneg_left (hG i (by omega)) hw

/-- The predictor–corrector values stay within `F_b K_{α+1}(t_k)` of `u₀` when `f` is bounded
by `F_b` on `Q × [0, T]`. -/
lemma Mesh.norm_pcSeq_sub_le (m : Mesh T) (hα0 : 0 < α) {f : E → ℝ → E} {u0 : E} {Q : Set E}
    {Fb : ℝ} (hfb : ∀ v ∈ Q, ∀ s ∈ Icc 0 T, ‖f v s‖ ≤ Fb)
    (hUQ : ∀ n ≤ m.N, pcSeq α m.t f u0 n ∈ Q ∧
      pcPredictor α m.t f u0 (pcSeq α m.t f u0) n ∈ Q)
    {k : ℕ} (hk : k ≤ m.N) :
    ‖pcSeq α m.t f u0 k - u0‖ ≤ Fb * kernelInt α (m.t k) := by
  have hV := pcSeq_isPCSolution α m f u0
  rcases Nat.eq_zero_or_pos k with h0 | hk1
  · subst h0; rw [hV.1, sub_self, norm_zero, m.t_zero, kernelInt_zero hα0, mul_zero]
  · rw [hV.2 k hk1 hk, add_assoc, add_sub_cancel_left, am2Sum, ← m.sum_am2Weight hα0 hk,
      Finset.sum_range_succ, mul_add, Finset.mul_sum]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i hi => ?_)) ?_)
    · have hik := Finset.mem_range.mp hi
      have hw := m.am2Weight_nonneg hα0 hik.le hk
      rw [norm_smul, Real.norm_of_nonneg hw, mul_comm Fb]
      exact mul_le_mul_of_nonneg_left (hfb _ (hUQ i (by omega)).1 _
        ⟨m.t_nonneg (by omega), m.t_le_T (by omega)⟩) hw
    · have hw := m.am2Weight_nonneg hα0 le_rfl hk
      rw [norm_smul, Real.norm_of_nonneg hw, mul_comm Fb]
      exact mul_le_mul_of_nonneg_left (hfb _ (hUQ k hk).2 _ ⟨m.t_nonneg hk, m.t_le_T hk⟩) hw

/-- Neighbouring mesh points `x_{j+1} = (j+1)τ` and `x_{j+2} = (j+2)τ` are comparable. -/
lemma window_rpow_facts (r α : ℝ) (j : ℕ) {τ' : ℝ} (hτ' : 0 < τ') :
    (((j : ℝ) + 2) * τ') ^ (r * α - 2) ≤ (2 : ℝ) ^ |r * α - 2| * (((j : ℝ) + 1) * τ') ^ (r * α - 2) ∧
    (((j : ℝ) + 1) * τ') ^ (r * α - 2) ≤ (2 : ℝ) ^ |r * α - 2| * (((j : ℝ) + 2) * τ') ^ (r * α - 2) ∧
    (((j : ℝ) + 1) * τ') ^ (r * α - 1) ≤
      (2 : ℝ) ^ |r * α - 1| * (((j : ℝ) + 2) * τ') ^ (r * α - 1) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : 0 < ((j : ℝ) + 1) * τ' := by positivity
  have h2 : 0 < ((j : ℝ) + 2) * τ' := by positivity
  have h3 : ((j : ℝ) + 1) * τ' / 2 ≤ ((j : ℝ) + 2) * τ' := by nlinarith
  have h4 : ((j : ℝ) + 2) * τ' ≤ 2 * (((j : ℝ) + 1) * τ') := by nlinarith
  have h5 : ((j : ℝ) + 2) * τ' / 2 ≤ ((j : ℝ) + 1) * τ' := by nlinarith
  have h6 : ((j : ℝ) + 1) * τ' ≤ 2 * (((j : ℝ) + 2) * τ') := by nlinarith
  exact ⟨rpow_le_two_rpow_abs_mul_of_half_le h1 h3 h4 _,
    rpow_le_two_rpow_abs_mul_of_half_le h2 h5 h6 _,
    rpow_le_two_rpow_abs_mul_of_half_le h2 h5 h6 _⟩

set_option maxHeartbeats 4000000 in
/-- **The endpoint terms in the mesh variable.** On the meshes `t_j = φ(jT/N)` with steps at most
`h₀`, let `U` be the predictor–corrector values with the weighted slope bound `C₁`, let `X` bound
their weighted second divided differences, and let `E_k = U_k - u₀ - M_k` be the endpoint terms.
Then the first and second differences of `E` in the mesh variable are at most
`τ s x^{rα-1}` and `τ² s x^{rα-2}` with `s = h₀^α (K₀ + K₁ X)`. -/
lemma pc_endpoint_x_bounds {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {r c C : ℝ}
    (hP : PhiData T φ φ₁ φ₂ φ₃ r c C) (hα0 : 0 < α) (hα1 : α < 1) {B : ℝ} (hB : 1 ≤ B)
    {f : E → ℝ → E} {u0 : E} {Q : Set E} (hQ : Convex ℝ Q) (hQb : Bornology.IsBounded Q)
    (hreg : RegHyp f Q T) (hu0Q : u0 ∈ Q) (C₁ : ℝ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ K₀ K₁ : ℝ, 0 < K₀ ∧ 0 ≤ K₁ ∧ ∀ (m : Mesh T) (Er : ℕ → E) (h₀ X : ℝ),
      0 < h₀ → h₀ ^ α ≤ η₀ → 0 ≤ X → (∀ i < m.N, m.h i ≤ h₀) →
      (∀ j ≤ m.N, m.t j = φ (j * (T / m.N))) →
      (∀ n ≤ m.N, pcSeq α m.t f u0 n ∈ Q ∧
        pcPredictor α m.t f u0 (pcSeq α m.t f u0) n ∈ Q) →
      (∀ i < m.N, ∀ j ≤ i, m.h j ≤ B * m.h i) →
      SlopeBound α m (pcSeq α m.t f u0) C₁ →
      (∀ k, 1 ≤ k → k < m.N →
        m.t (k + 1) ^ (2 - α) * ‖m.secondDiff (pcSeq α m.t f u0) k‖ ≤ X) →
      (∀ k, Er k = pcSeq α m.t f u0 k -
        (u0 + am2Quad α m.t (fun i => f (pcSeq α m.t f u0 i) (m.t i)) k)) →
      (∀ j, j + 1 ≤ m.N → ‖Er (j + 1) - Er j‖ ≤
        (T / m.N) * (h₀ ^ α * (K₀ + K₁ * X)) * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1)) ∧
      (∀ n, n + 2 ≤ m.N → ‖Er (n + 2) - (2 : ℝ) • Er (n + 1) + Er n‖ ≤
        (T / m.N) ^ 2 * (h₀ ^ α * (K₀ + K₁ * X)) *
          (((n : ℝ) + 2) * (T / m.N)) ^ (r * α - 2)) := by
  have hT := hP.T_pos
  have hr := hP.r_ge
  have hc := hP.c_pos
  have hCφ := hP.C_pos
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_add_one_pos hα0
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hΓ2α : 0 < Gamma (2 * α) := Gamma_pos_of_pos (by linarith)
  obtain ⟨L, Fb, hL, hFb0, hfM, hfL, hf2⟩ := regHyp_bounds_smooth hQ hQb hreg hu0Q hT.le
  have hlip : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ L * (‖x - y‖ + |s - r|) :=
    fun x hx y hy s hs r' hr' => hfL y hy r' hr' x hx s hs
  have hlip' : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy s hs
    simpa using hlip x hx y hy s hs s hs
  -- the constants
  set C₁' : ℝ := max C₁ 0 with hC₁'
  have hC₁'0 : 0 ≤ C₁' := le_max_right _ _
  set κr : ℝ := (c / 2 ^ r) ^ (α - 1) with hκr
  have hκr0 : 0 ≤ κr := rpow_nonneg (by positivity) _
  set Tr : ℝ := T ^ (r - r * α) with hTr
  have hTr0 : 0 ≤ Tr := rpow_nonneg hT.le _
  set a₁ : ℝ := (2 : ℝ) ^ |r * α - 1| with ha₁
  set a₂ : ℝ := (2 : ℝ) ^ |r * α - 2| with ha₂
  have ha₁0 : 0 ≤ a₁ := by positivity
  have ha₂0 : 0 ≤ a₂ := by positivity
  set FU : ℝ := C * C₁' * κr with hFU
  have hFU0 : 0 ≤ FU := by positivity
  set PcU : ℝ := L * (FU + C * Tr) with hPcU
  have hPcU0 : 0 ≤ PcU := by positivity
  set GcU : ℝ := L * PhiData.windowUpper r C * Tr +
    L * (FU + C * Tr) ^ 2 * (a₁ ^ 2 + 1) * T ^ (r * α) with hGcU
  have hGcU0 : 0 ≤ GcU := by
    have := hP.windowUpper_pos; have := rpow_nonneg hT.le (r * α); positivity
  set CH : ℝ := L * (C₁' + T ^ (1 - α)) with hCH
  have hCH0 : 0 ≤ CH := by have := rpow_nonneg hT.le (1 - α); positivity
  set Rst : ℝ := max 1 (C / c) with hRst
  have hRst0 : 0 ≤ Rst := le_trans zero_le_one (le_max_left _ _)
  set CP : ℝ := Fb / Gamma (α + 1) + CH * (2 ^ (1 - α) * ((1 + Rst) ^ (1 - α) / α + 1 / α) /
    Gamma (α + 1)) * T ^ α with hCP
  set FP : ℝ := C * max CP 0 * κr with hFP
  have hFP0 : 0 ≤ FP := by have := le_max_right CP 0; positivity
  set PcP : ℝ := L * (FP + C * Tr) with hPcP
  have hPcP0 : 0 ≤ PcP := by positivity
  set GcP : ℝ := L * PhiData.windowUpper r C * Tr +
    L * (FP + C * Tr) ^ 2 * (a₁ ^ 2 + 1) * T ^ (r * α) with hGcP
  have hGcP0 : 0 ≤ GcP := by
    have := hP.windowUpper_pos; have := rpow_nonneg hT.le (r * α); positivity
  obtain ⟨Ka, Kb, hKa, hKb, hconv⟩ := second_diff_of_secondDiff (E := E) hP hα0 hα1 hC₁'0
  obtain ⟨BP, hBP0, hBP⟩ := second_diff_uniform_scaled (E := E) hP hα0 hα1 hFb0 hPcU0 hFP0
  obtain ⟨K₁e, K₂e, K₃e, hK₁e, hK₂e, hK₃e, hend⟩ := endpoint_second_diff_le (E := E) hP hα0 hα1
  set CHd : ℝ := L * T ^ (1 - α) + L * C₁' with hCHd
  have hCHd0 : 0 ≤ CHd := by have := rpow_nonneg hT.le (1 - α); positivity
  set KE : ℝ := (1 + 2 * B) * (2 * L * B / Gamma (α + 2) * CHd * (Gamma α / Gamma (2 * α)) *
    T ^ α) with hKE
  have hKE0 : 0 ≤ KE := by
    have := rpow_nonneg hT.le α; have : 0 ≤ B := by linarith
    positivity
  set FE₀ : ℝ := C * KE * κr with hFE₀
  have hFE₀0 : 0 ≤ FE₀ := by positivity
  set Ke : ℝ := 2 * L * Fb * C ^ α / Gamma (α + 1) with hKe
  have hKe0 : 0 ≤ Ke := by have := rpow_nonneg hCφ.le α; positivity
  set Fe : ℝ := PcP + PcU with hFe
  have hFe0 : 0 ≤ Fe := by positivity
  set Λ₀ : ℝ := L * a₂ * Kb + GcU with hΛ₀
  set Λ₁ : ℝ := L * a₂ * Ka with hΛ₁
  have hΛ₀0 : 0 ≤ Λ₀ := by positivity
  have hΛ₁0 : 0 ≤ Λ₁ := by positivity
  set We₀ : ℝ := L * BP + GcP * a₂ + (L * BP + a₂) * Λ₀ with hWe₀
  set We₁ : ℝ := (L * BP + a₂) * Λ₁ with hWe₁
  have hWe₀0 : 0 ≤ We₀ := by positivity
  have hWe₁0 : 0 ≤ We₁ := by positivity
  set K₀ : ℝ := FE₀ * (5 + 4 * a₁) + (K₁e * We₀ + K₂e * Fe + K₃e * Ke) + 1 with hK₀
  set K₁ : ℝ := K₁e * We₁ with hK₁
  refine ⟨Gamma (α + 2) / (2 * (L + 1)), by positivity, K₀, K₁, by positivity, by positivity, ?_⟩
  intro m Er h₀ X hh₀ hη hX hstep hm hUQ hpast hC₁b hXb hEr
  -- the mesh
  have hN : ∀ n, n + 2 ≤ m.N → 0 < m.N := fun n hn => by omega
  set U := pcSeq α m.t f u0 with hUdef
  set G : ℕ → E := fun k => f (U k) (m.t k) with hGdef
  set Pv : ℕ → E := pcPredictor α m.t f u0 U with hPvdef
  have hV := pcSeq_isPCSolution α m f u0
  have hUQ1 : ∀ n ≤ m.N, U n ∈ Q := fun n hn => (hUQ n hn).1
  have hPQ : ∀ n ≤ m.N, Pv n ∈ Q := fun n hn => (hUQ n hn).2
  have htmem : ∀ j ≤ m.N, m.t j ∈ Icc 0 T := fun j hj => ⟨m.t_nonneg hj, m.t_le_T hj⟩
  -- first differences of `U` and the forcing bounds
  have hδU : ∀ j, j + 1 ≤ m.N → ‖U (j + 1) - U j‖ ≤
      (T / m.N) * FU * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1) :=
    fun j hj => hP.mesh_first_diff hα1 m U hm hC₁b hj
  obtain ⟨hδG, hD2G⟩ := mesh_forcing_bounds hP hα0 hα1 hL hFU0 hfL hf2 m U hm hUQ1 hδU
  -- the data increments
  have hGinc : ∀ i < m.N, ‖G (i + 1) - G i‖ ≤ CH * m.h i * m.t (i + 1) ^ (α - 1) := by
    intro i hi
    have hhi := m.h_pos hi
    have hb0 : 0 < m.t (i + 1) := (m.t_nonneg hi.le).trans_lt (m.lt_succ i hi)
    have hbT : m.t (i + 1) ≤ T := m.t_le_T hi
    have h1 := hlip (U (i + 1)) (hUQ1 _ hi) (U i) (hUQ1 _ hi.le) (m.t (i + 1)) (htmem _ hi)
      (m.t i) (htmem _ hi.le)
    have hUi : ‖U (i + 1) - U i‖ = m.h i * ‖m.slope U i‖ := by
      simp only [Mesh.slope, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhi.le)]
      field_simp
    have habs : |m.t (i + 1) - m.t i| = m.h i := abs_of_pos hhi
    rw [hUi, habs] at h1
    have hs := hC₁b.norm_le hi
    have hone : 1 ≤ T ^ (1 - α) * m.t (i + 1) ^ (α - 1) := by
      have e : m.t (i + 1) ^ (1 - α) * m.t (i + 1) ^ (α - 1) = 1 := by
        rw [← rpow_add hb0]; simp
      calc (1 : ℝ) = m.t (i + 1) ^ (1 - α) * m.t (i + 1) ^ (α - 1) := e.symm
        _ ≤ T ^ (1 - α) * m.t (i + 1) ^ (α - 1) :=
            mul_le_mul_of_nonneg_right (rpow_le_rpow hb0.le hbT (by linarith))
              (rpow_nonneg hb0.le _)
    calc ‖G (i + 1) - G i‖ ≤ L * (m.h i * ‖m.slope U i‖ + m.h i) := h1
      _ ≤ L * (m.h i * (C₁' * m.t (i + 1) ^ (α - 1)) +
          m.h i * (T ^ (1 - α) * m.t (i + 1) ^ (α - 1))) := by
          apply mul_le_mul_of_nonneg_left _ hL
          apply add_le_add (mul_le_mul_of_nonneg_left hs hhi.le)
          exact le_mul_of_one_le_right hhi.le hone
      _ = CH * m.h i * m.t (i + 1) ^ (α - 1) := by rw [hCH]; ring
  -- the slopes and first differences of the predictor
  have hstepR : ∀ i, i + 1 < m.N → m.h i ≤ Rst * m.h (i + 1) :=
    fun i hi => hP.mesh_step_ratio m hm hi
  have hG0 : ‖G 0‖ ≤ Fb := hfM _ (hUQ1 0 (Nat.zero_le _)) _ (htmem 0 (Nat.zero_le _))
  have hPslope := m.ab1Sum_slopeBound hα0 hα1 hRst0 hstepR G u0 hG0 hCH0 hGinc
  have hPeq : Pv = fun n => u0 + ∑ i ∈ Finset.range n, ab1Weight α m.t n i • G i := by
    funext n; simp only [hPvdef, pcPredictor, ab1Sum, hGdef]
  rw [← hPeq] at hPslope
  have hδP : ∀ j, j + 1 ≤ m.N → ‖Pv (j + 1) - Pv j‖ ≤
      (T / m.N) * FP * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1) :=
    fun j hj => hP.mesh_first_diff hα1 m Pv hm hPslope hj
  obtain ⟨hδfP, hD2fP⟩ := mesh_forcing_bounds hP hα0 hα1 hL hFP0 hfL hf2 m Pv hm hPQ hδP
  -- second differences of `U`, of the data and of the predictor
  have hs1U : ∀ j < m.N, ‖m.slope U j‖ ≤ C₁' * m.t (j + 1) ^ (α - 1) :=
    fun j hj => hC₁b.norm_le hj
  have hD2U := hconv m U X hm hs1U hXb
  set Λ : ℝ := Λ₀ + Λ₁ * X with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hwin : ∀ j : ℕ, ∀ τ' : ℝ, 0 < τ' →
      (((j : ℝ) + 2) * τ') ^ (r * α - 2) ≤ a₂ * (((j : ℝ) + 1) * τ') ^ (r * α - 2) ∧
      (((j : ℝ) + 1) * τ') ^ (r * α - 2) ≤ a₂ * (((j : ℝ) + 2) * τ') ^ (r * α - 2) ∧
      (((j : ℝ) + 1) * τ') ^ (r * α - 1) ≤ a₁ * (((j : ℝ) + 2) * τ') ^ (r * α - 1) :=
    fun j τ' hτ' => window_rpow_facts r α j hτ'
  have hτpos : ∀ n, n + 2 ≤ m.N → 0 < T / m.N := fun n hn =>
    div_pos hT (Nat.cast_pos.mpr (hN n hn))
  have hD2G' : ∀ j, 1 ≤ j → j + 2 ≤ m.N → ‖G (j + 2) - (2 : ℝ) • G (j + 1) + G j‖ ≤
      (T / m.N) ^ 2 * Λ * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 2) := by
    intro j hj1 hj
    have h1 := hD2G j hj1 hj
    have h2 := hD2U j hj
    have hτ := hτpos j hj
    have hw := (hwin j (T / m.N) hτ).1
    have hx1 : 0 ≤ (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 2) := rpow_nonneg (by positivity) _
    calc ‖G (j + 2) - (2 : ℝ) • G (j + 1) + G j‖
        ≤ L * ((T / m.N) ^ 2 * (Ka * X + Kb) * (((j : ℝ) + 2) * (T / m.N)) ^ (r * α - 2)) +
          (T / m.N) ^ 2 * GcU * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 2) :=
          h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 hL) le_rfl)
      _ ≤ L * ((T / m.N) ^ 2 * (Ka * X + Kb) * (a₂ * (((j : ℝ) + 1) * (T / m.N)) ^
            (r * α - 2))) + (T / m.N) ^ 2 * GcU * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 2) := by
          gcongr
      _ = (T / m.N) ^ 2 * Λ * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 2) := by
          rw [hΛ, hΛ₀, hΛ₁]; ring
  have hNτ : (m.N : ℝ) * (T / m.N) ≤ T := by
    rcases Nat.eq_zero_or_pos m.N with h0 | h0
    · rw [h0]; simp; exact hT.le
    · have : (m.N : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      rw [mul_div_cancel₀ _ this]
  have hD2P : ∀ n, n + 2 ≤ m.N → ‖Pv (n + 2) - (2 : ℝ) • Pv (n + 1) + Pv n‖ ≤
      (T / m.N) ^ 2 * ((1 + Λ) * BP) * (((n : ℝ) + 2) * (T / m.N)) ^ (r * α - 2) := by
    intro n hn
    exact hBP (T / m.N) m.t Pv G u0 m.N Λ (hτpos n hn) hΛ0 hm hNτ
      (fun k hk => by rw [hPeq]) (fun j hj => hfM _ (hUQ1 j hj) _ (htmem j hj)) hδG hD2G' hδP n hn
  -- the differences `e_k = f(V^P_k, t_k) - f(U_k, t_k)`
  set e : ℕ → E := fun k => f (Pv k) (m.t k) - G k with hedef
  have he_norm : ∀ k ≤ m.N, ‖e k‖ ≤ Ke * ((k : ℝ) * (T / m.N)) ^ (r * α) := by
    intro k hk
    have h1 := hlip' (Pv k) (hPQ k hk) (U k) (hUQ1 k hk) (m.t k) (htmem k hk)
    have h2 : ‖Pv k - U k‖ ≤ ‖Pv k - u0‖ + ‖U k - u0‖ := by
      have := norm_sub_le (Pv k - u0) (U k - u0)
      rwa [sub_sub_sub_cancel_right] at this
    have h3 := m.norm_pcPredictor_sub_le (u0 := u0) hα0
      (fun i hi => hfM _ (hUQ1 i hi) _ (htmem i hi)) hk
    have h4 := m.norm_pcSeq_sub_le hα0 hfM hUQ hk
    have hK : kernelInt α (m.t k) ≤ C ^ α * ((k : ℝ) * (T / m.N)) ^ (r * α) / Gamma (α + 1) := by
      rcases Nat.eq_zero_or_pos m.N with hN0 | hN0
      · have hk0 : k = 0 := by omega
        subst hk0; rw [m.t_zero, kernelInt_zero hα0]
        have := rpow_nonneg hCφ.le α
        have : 0 ≤ ((0 : ℕ) : ℝ) * (T / m.N) := by simp
        positivity
      have hτ : 0 < T / m.N := div_pos hT (Nat.cast_pos.mpr hN0)
      have hxk : (0 : ℝ) ≤ (k : ℝ) * (T / m.N) := by positivity
      have hxkT : (k : ℝ) * (T / m.N) ≤ T := by
        have hk' : (k : ℝ) ≤ m.N := by exact_mod_cast hk
        exact (mul_le_mul_of_nonneg_right hk' hτ.le).trans hNτ
      have hup := hP.upper_pow hxk hxkT
      rw [← hm k hk] at hup
      simp only [kernelInt]
      apply div_le_div_of_nonneg_right _ hΓ1.le
      calc m.t k ^ α ≤ (C * ((k : ℝ) * (T / m.N)) ^ r) ^ α :=
            rpow_le_rpow (m.t_nonneg hk) hup hα0.le
        _ = C ^ α * ((k : ℝ) * (T / m.N)) ^ (r * α) := by
            rw [mul_rpow hCφ.le (rpow_nonneg hxk _), ← rpow_mul hxk]
    calc ‖e k‖ ≤ L * ‖Pv k - U k‖ := h1
      _ ≤ L * (Fb * kernelInt α (m.t k) + Fb * kernelInt α (m.t k)) :=
          mul_le_mul_of_nonneg_left (h2.trans (add_le_add h3 h4)) hL
      _ = 2 * L * Fb * kernelInt α (m.t k) := by ring
      _ ≤ 2 * L * Fb * (C ^ α * ((k : ℝ) * (T / m.N)) ^ (r * α) / Gamma (α + 1)) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ = Ke * ((k : ℝ) * (T / m.N)) ^ (r * α) := by rw [hKe]; ring
  have he_inc : ∀ j, j + 1 ≤ m.N → ‖e (j + 1) - e j‖ ≤
      (T / m.N) * Fe * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1) := by
    intro j hj
    have h1 := hδfP j hj
    have h2 := hδG j hj
    have e1 : e (j + 1) - e j = (f (Pv (j + 1)) (m.t (j + 1)) - f (Pv j) (m.t j)) -
        (G (j + 1) - G j) := by simp only [hedef]; abel
    rw [e1]
    calc _ ≤ ‖f (Pv (j + 1)) (m.t (j + 1)) - f (Pv j) (m.t j)‖ + ‖G (j + 1) - G j‖ :=
          norm_sub_le _ _
      _ ≤ (T / m.N) * (L * (FP + C * T ^ (r - r * α))) *
            (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1) +
          (T / m.N) * (L * (FU + C * T ^ (r - r * α))) *
            (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1) := add_le_add h1 h2
      _ = _ := by rw [hFe, hPcP, hPcU]; ring
  have he_D2 : ∀ j, 1 ≤ j → j + 2 ≤ m.N → ‖e (j + 2) - (2 : ℝ) • e (j + 1) + e j‖ ≤
      (T / m.N) ^ 2 * (We₀ + We₁ * X) * (((j : ℝ) + 2) * (T / m.N)) ^ (r * α - 2) := by
    intro j hj1 hj
    have hτ := hτpos j hj
    have h1 := hD2fP j hj1 hj
    have h2 := hD2P j hj
    have h3 := hD2G' j hj1 hj
    obtain ⟨-, hw2, -⟩ := hwin j (T / m.N) hτ
    have hy0 : 0 ≤ (((j : ℝ) + 2) * (T / m.N)) ^ (r * α - 2) := rpow_nonneg (by positivity) _
    have e1 : e (j + 2) - (2 : ℝ) • e (j + 1) + e j =
        (f (Pv (j + 2)) (m.t (j + 2)) - (2 : ℝ) • f (Pv (j + 1)) (m.t (j + 1)) +
          f (Pv j) (m.t j)) - (G (j + 2) - (2 : ℝ) • G (j + 1) + G j) := by
      simp only [hedef]; module
    rw [e1]
    calc _ ≤ ‖f (Pv (j + 2)) (m.t (j + 2)) - (2 : ℝ) • f (Pv (j + 1)) (m.t (j + 1)) +
            f (Pv j) (m.t j)‖ + ‖G (j + 2) - (2 : ℝ) • G (j + 1) + G j‖ := norm_sub_le _ _
      _ ≤ (L * ((T / m.N) ^ 2 * ((1 + Λ) * BP) * (((j : ℝ) + 2) * (T / m.N)) ^ (r * α - 2)) +
            (T / m.N) ^ 2 * GcP * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 2)) +
          (T / m.N) ^ 2 * Λ * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 2) :=
          add_le_add (h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 hL) le_rfl)) h3
      _ ≤ (L * ((T / m.N) ^ 2 * ((1 + Λ) * BP) * (((j : ℝ) + 2) * (T / m.N)) ^ (r * α - 2)) +
            (T / m.N) ^ 2 * GcP * (a₂ * (((j : ℝ) + 2) * (T / m.N)) ^ (r * α - 2))) +
          (T / m.N) ^ 2 * Λ * (a₂ * (((j : ℝ) + 2) * (T / m.N)) ^ (r * α - 2)) := by
          gcongr
      _ = (T / m.N) ^ 2 * (We₀ + We₁ * X) * (((j : ℝ) + 2) * (T / m.N)) ^ (r * α - 2) := by
          rw [hWe₀, hWe₁, hΛ]; ring
  -- the endpoint terms as products
  have hErform : ∀ j, 1 ≤ j → j ≤ m.N → Er j = (m.h (j - 1) ^ α / Gamma (α + 2)) • e j := by
    intro j hj1 hj
    rw [hEr j, hV.sub_am2Quad hj1 hj, m.am2Weight_diag hα0 hj1 hj]
  -- the slope bound and the first differences of the endpoint terms
  have hhα : h₀ ^ α * L ≤ Gamma (α + 2) / 2 := by
    calc h₀ ^ α * L ≤ Gamma (α + 2) / (2 * (L + 1)) * (L + 1) :=
          mul_le_mul hη (by linarith) hL (by positivity)
      _ = Gamma (α + 2) / 2 := by field_simp
  have hHdata := m.data_slope_le_of_slopeBound hα1 hL hlip hUQ1 hC₁b
  have hErSB : SlopeBound α m Er (h₀ ^ α * KE) := by
    intro i hi
    have h := m.pc_endpoint_slope_le hα0 hα1 hL hB hCHd0 hlip' hUQ hpast hstep hhα hHdata hi
    have hEreq : Er = fun k => pcSeq α m.t f u0 k -
        (u0 + am2Quad α m.t (fun j => f (pcSeq α m.t f u0 j) (m.t j)) k) := funext hEr
    rw [hEreq]
    refine h.trans (le_of_eq ?_)
    rw [hKE]; ring
  have hhα0 : 0 ≤ h₀ ^ α := rpow_nonneg hh₀.le _
  have hδEr : ∀ j, j + 1 ≤ m.N → ‖Er (j + 1) - Er j‖ ≤
      (T / m.N) * (h₀ ^ α * FE₀) * (((j : ℝ) + 1) * (T / m.N)) ^ (r * α - 1) := by
    intro j hj
    have h := hP.mesh_first_diff hα1 m Er hm hErSB hj
    rw [max_eq_left (mul_nonneg hhα0 hKE0)] at h
    refine h.trans (le_of_eq ?_)
    rw [hFE₀]; ring
  have hK₀FE : FE₀ * (5 + 4 * a₁) ≤ K₀ + K₁ * X := by
    have h1 : 0 ≤ K₁e * We₀ + K₂e * Fe + K₃e * Ke := by positivity
    have h2 : 0 ≤ K₁ * X := by positivity
    rw [hK₀]
    linarith only [h1, h2]
  refine ⟨fun j hj => (hδEr j hj).trans ?_, fun n hn => ?_⟩
  · have hτ : 0 < T / m.N := div_pos hT (Nat.cast_pos.mpr (by omega))
    apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (by positivity) _)
    apply mul_le_mul_of_nonneg_left _ hτ.le
    apply mul_le_mul_of_nonneg_left _ hhα0
    have : FE₀ ≤ FE₀ * (5 + 4 * a₁) := le_mul_of_one_le_right hFE₀0 (by linarith only [ha₁0])
    linarith only [this, hK₀FE]
  have hτ := hτpos n hn
  set y : ℝ := ((n : ℝ) + 2) * (T / m.N) with hydef
  have hy0 : 0 < y := by positivity
  have hyα : 0 ≤ y ^ (r * α - 2) := rpow_nonneg hy0.le _
  by_cases hn3 : 3 ≤ n
  · -- the product rule
    have hcast1 : (((n + 1 : ℕ) : ℝ) * (T / m.N)) = ((n : ℝ) + 1) * (T / m.N) := by push_cast; ring
    have hcast2 : ((((n + 1 : ℕ) : ℝ) + 1) * (T / m.N)) = ((n : ℝ) + 2) * (T / m.N) := by
      push_cast; ring
    have he1 := he_norm (n + 1) (by omega)
    rw [hcast1] at he1
    have hinc2 := he_inc (n + 1) (by omega)
    rw [hcast2] at hinc2
    have h := hend m Er e n (We₀ + We₁ * X) Fe Ke hm hn3 hn
      (fun j hj1 hj2 => hErform j (by omega) (by omega)) he1 (he_inc n (by omega)) hinc2
      (he_D2 n (by omega) hn)
    refine h.trans ?_
    have hhn : m.h n ^ α ≤ h₀ ^ α :=
      rpow_le_rpow (m.h_pos (by omega)).le (hstep n (by omega)) hα0.le
    have hbr : K₁e * (We₀ + We₁ * X) + K₂e * Fe + K₃e * Ke ≤ K₀ + K₁ * X := by
      have h0 : 0 ≤ FE₀ * (5 + 4 * a₁) := by positivity
      have e : K₁e * (We₀ + We₁ * X) + K₂e * Fe + K₃e * Ke =
          (K₁e * We₀ + K₂e * Fe + K₃e * Ke) + K₁ * X := by rw [hK₁]; ring
      rw [e, hK₀]
      linarith only [h0]
    have hbr0 : 0 ≤ K₁e * (We₀ + We₁ * X) + K₂e * Fe + K₃e * Ke := by positivity
    calc m.h n ^ α * ((T / m.N) ^ 2 * (K₁e * (We₀ + We₁ * X) + K₂e * Fe + K₃e * Ke) *
          y ^ (r * α - 2))
        ≤ h₀ ^ α * ((T / m.N) ^ 2 * (K₀ + K₁ * X) * y ^ (r * α - 2)) := by
          apply mul_le_mul hhn _ (by positivity) hhα0
          apply mul_le_mul_of_nonneg_right _ hyα
          exact mul_le_mul_of_nonneg_left hbr (sq_nonneg _)
      _ = (T / m.N) ^ 2 * (h₀ ^ α * (K₀ + K₁ * X)) * y ^ (r * α - 2) := by ring
  · -- few cells: the first differences suffice
    have h1 := hδEr (n + 1) (by omega)
    have h2 := hδEr n (by omega)
    have hcast2 : ((((n + 1 : ℕ) : ℝ) + 1) * (T / m.N)) = y := by rw [hydef]; push_cast; ring
    rw [hcast2] at h1
    obtain ⟨-, -, hw3⟩ := hwin n (T / m.N) hτ
    rw [← hydef] at hw3
    have hsplit : Er (n + 2) - (2 : ℝ) • Er (n + 1) + Er n =
        (Er (n + 1 + 1) - Er (n + 1)) - (Er (n + 1) - Er n) := by module
    have hyy : (T / m.N) * y ^ (r * α - 1) = (T / m.N) ^ 2 * ((n : ℝ) + 2) * y ^ (r * α - 2) := by
      have : y ^ (r * α - 1) = y * y ^ (r * α - 2) := by
        rw [show r * α - 1 = 1 + (r * α - 2) by ring, rpow_add hy0, rpow_one]
      rw [this, hydef]; ring
    have hn4 : ((n : ℝ) + 2) ≤ 4 := by
      have : n ≤ 2 := by omega
      have : (n : ℝ) ≤ 2 := by exact_mod_cast this
      linarith only [this]
    have hc0 : 0 ≤ h₀ ^ α * FE₀ := by positivity
    rw [hsplit]
    calc ‖Er (n + 1 + 1) - Er (n + 1) - (Er (n + 1) - Er n)‖
        ≤ ‖Er (n + 1 + 1) - Er (n + 1)‖ + ‖Er (n + 1) - Er n‖ := norm_sub_le _ _
      _ ≤ (T / m.N) * (h₀ ^ α * FE₀) * y ^ (r * α - 1) +
          (T / m.N) * (h₀ ^ α * FE₀) * (a₁ * y ^ (r * α - 1)) :=
          add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left hw3 (by positivity)))
      _ = (h₀ ^ α * FE₀) * (1 + a₁) * ((T / m.N) * y ^ (r * α - 1)) := by ring
      _ = (h₀ ^ α * FE₀) * (1 + a₁) * ((n : ℝ) + 2) * ((T / m.N) ^ 2 * y ^ (r * α - 2)) := by
          rw [hyy]; ring
      _ ≤ (h₀ ^ α * FE₀) * (1 + a₁) * 4 * ((T / m.N) ^ 2 * y ^ (r * α - 2)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg _) hyα)
          exact mul_le_mul_of_nonneg_left hn4 (mul_nonneg hc0 (by linarith only [ha₁0]))
      _ = h₀ ^ α * (FE₀ * (4 + 4 * a₁)) * ((T / m.N) ^ 2 * y ^ (r * α - 2)) := by ring
      _ ≤ h₀ ^ α * (K₀ + K₁ * X) * ((T / m.N) ^ 2 * y ^ (r * α - 2)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg _) hyα)
          apply mul_le_mul_of_nonneg_left _ hhα0
          have : FE₀ * (4 + 4 * a₁) ≤ FE₀ * (5 + 4 * a₁) :=
            mul_le_mul_of_nonneg_left (by linarith only) hFE₀0
          linarith only [this, hK₀FE]
      _ = (T / m.N) ^ 2 * (h₀ ^ α * (K₀ + K₁ * X)) * y ^ (r * α - 2) := by ring


/-- The second divided differences of the predictor–corrector values split into those of the AM2
quadrature of their data and those of the endpoint terms. -/
lemma Mesh.secondDiff_pc_eq (m : Mesh T) {f : E → ℝ → E} {u0 : E} {U : ℕ → E} (k : ℕ) :
    m.secondDiff U k = m.secondDiff (am2Quad α m.t (fun j => f (U j) (m.t j))) k +
      m.secondDiff (fun i => U i - (u0 + am2Quad α m.t (fun j => f (U j) (m.t j)) i)) k := by
  simp only [Mesh.secondDiff]
  rw [m.slope_pc_eq (α := α) (f := f) (u0 := u0) (U := U) (i := k),
    m.slope_pc_eq (α := α) (f := f) (u0 := u0) (U := U) (i := k - 1)]
  module

end PCSecondDifferences

set_option maxHeartbeats 4000000 in
/-- **Theorem 6.10, second divided differences on smoothly varying meshes.** On the meshes
`t_j = φ(jT/N)` with `φ` satisfying (6.7), the weighted second divided differences of the
predictor–corrector values are bounded independently of the mesh, for all sufficiently fine
meshes of a refining family. Write `U = u₀ + M + E` with `M` the AM2 quadrature of the data
`G_j = f(U_j, t_j)` and `E_j = a_j (f(V^P_j, t_j) - G_j)` the endpoint terms. The AM2 estimate
bounds the weighted second differences of `M` by `C_θ + C θ^α X`, where `X` bounds those of
`U`; the endpoint estimate in the mesh variable bounds those of `E` by `C h^α (1 + X)`.
The predictor needs only the linear bound `Y(V^P) ≤ C (1 + Y(U))` on the weighted second
differences `Y`, because it enters through `a_n = O(h^α)`; the manuscript's proof of
Theorem 6.10 now states this bound as (B.9). Absorbing with `θ` and then `h` small gives the
bound. -/
theorem pc_secondDiffBound_smooth_proof {B : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 1 ≤ B)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
    (hpast : ∀ ℓ, ∀ i < (ms ℓ).N, ∀ j ≤ i, (ms ℓ).h j ≤ B * (ms ℓ).h i)
    (hrefine : Refining ms)
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, pcSeq α (ms ℓ).t f u0 n ∈ Q ∧
      pcPredictor α (ms ℓ).t f u0 (pcSeq α (ms ℓ).t f u0) n ∈ Q) :
    ∀ φ, SmoothMeshMap T φ → (∀ ℓ, ∀ j ≤ (ms ℓ).N, (ms ℓ).t j = φ (j * (T / (ms ℓ).N))) →
      ∃ C, ∀ᶠ ℓ in atTop, SecondDiffBound α (ms ℓ) (pcSeq α (ms ℓ).t f u0) C := by
  intro φ hφ hms
  have hT0 : 0 ≤ T := (ms 0).T_nonneg
  have hu00 : u 0 = u0 := by
    have := hu.2.2 0 ⟨le_rfl, hT0⟩
    simpa using this
  have hu0Q : u0 ∈ Q := hu00 ▸ huQ 0 ⟨le_rfl, hT0⟩
  rcases eq_or_lt_of_le hT0 with hT | hT
  · -- no mesh has an interior node
    refine ⟨0, Filter.Eventually.of_forall fun ℓ k hk1 hkN => ?_⟩
    exfalso
    have := (ms ℓ).t_lt_t (show 0 < (ms ℓ).N by omega) le_rfl
    rw [(ms ℓ).t_zero, (ms ℓ).t_last, ← hT] at this
    exact lt_irrefl _ this
  obtain ⟨r, c, Cφ, hP⟩ := hφ.exists_phiData hT
  have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα0
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  have hΓ2α : 0 < Gamma (2 * α) := Gamma_pos_of_pos (by linarith)
  have hTα : 0 ≤ T ^ α := rpow_nonneg hT0 _
  have hB0 : 0 ≤ B := by linarith
  -- the slope bound for the predictor–corrector values
  obtain ⟨C₁, hC₁ev⟩ := pc_slopeBound_eventually hα0 hα1 hB hQ hQb hreg hu0Q hpast hrefine hUQ
  set C₁' : ℝ := max C₁ 0 with hC₁'
  have hC₁'0 : 0 ≤ C₁' := le_max_right _ _
  -- the constants of (Reg)
  obtain ⟨L₀, hL₀, hlip⟩ := hreg.exists_lipschitz_am2 hQ
  have hlip' : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ L₀ * ‖x - y‖ := by
    intro x hx y hy s hs
    simpa using hlip x hx y hy s hs s hs
  set CH : ℝ := L₀ * T ^ (1 - α) + L₀ * C₁' with hCH
  have hCH0 : 0 ≤ CH := by have := rpow_nonneg hT0 (1 - α); positivity
  obtain ⟨Fb, hFb0, hFb⟩ := hreg.exists_bound hQ hQb hu0Q hT0
  obtain ⟨Lt, hLt, C₂, hC₂, hTay⟩ := hreg.exists_taylor hQ
  set R : ℝ := max 1 (2 * 4 ^ (r - 1) * Cφ / c) with hRdef
  have hR : 1 ≤ R := le_max_left _ _
  set cR : ℝ := secondDiffConst α R with hcR
  have hcR0 : 0 ≤ cR := secondDiffConst_nonneg hα0 hR
  set KE₁ : ℝ := (1 + 2 * B) * (2 * L₀ * B / Gamma (α + 2) * CH * (Gamma α / Gamma (2 * α)) *
    T ^ α) with hKE₁
  have hKE₁0 : 0 ≤ KE₁ := by positivity
  set C₁M : ℝ := C₁' + KE₁ with hC₁M
  have hC₁M0 : 0 ≤ C₁M := by positivity
  -- the endpoint estimate and the passage to second divided differences
  obtain ⟨η₀, hη₀, K₀, K₁, hK₀, hK₁, hEnd⟩ :=
    pc_endpoint_x_bounds hP hα0 hα1 hB hQ hQb hreg hu0Q C₁
  obtain ⟨C', hC'0, hC'⟩ := secondDiffBound_scaled (E := E) hP hα0 hα1
  -- the choice of `θ`
  set Mθ : ℝ := 16 * ((cR + 1) * (Lt + 1) * (T ^ α + 1)) with hMθ
  have hMθ0 : 0 < Mθ := by positivity
  set θ₀ : ℝ := (1 / Mθ) ^ (1 / α) with hθ₀
  have hθ₀0 : 0 < θ₀ := rpow_pos_of_pos (by positivity) _
  set θ : ℝ := min (1 / (4 * (1 + R))) θ₀ with hθdef
  have hθ0 : 0 < θ := lt_min (by positivity) hθ₀0
  have hθ : θ ≤ 1 / (4 * (1 + R)) := min_le_left _ _
  have hκθ : cR * θ ^ α * (4 * Lt * T ^ α) ≤ 1 / 4 := by
    have h1 : θ ^ α ≤ 1 / Mθ := by
      calc θ ^ α ≤ θ₀ ^ α := rpow_le_rpow hθ0.le (min_le_right _ _) hα0.le
        _ = 1 / Mθ := by
            rw [hθ₀, ← rpow_mul (by positivity), one_div_mul_cancel hα0.ne', rpow_one]
    have h2 : cR * (4 * Lt * T ^ α) ≤ Mθ / 4 := by
      have h3 : cR * Lt * T ^ α ≤ (cR + 1) * (Lt + 1) * (T ^ α + 1) :=
        mul_le_mul (mul_le_mul (by linarith) (by linarith) hLt.le (by linarith))
          (by linarith) hTα (by positivity)
      rw [hMθ]; linarith
    have hθα : 0 ≤ θ ^ α := rpow_nonneg hθ0.le _
    calc cR * θ ^ α * (4 * Lt * T ^ α) = θ ^ α * (cR * (4 * Lt * T ^ α)) := by ring
      _ ≤ (1 / Mθ) * (Mθ / 4) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 / 4 := by field_simp
  -- the choice of `h₀`
  set η : ℝ := min (min η₀ 1) (min (Gamma (α + 2) / (2 * (L₀ + 1))) (1 / (4 * (C' * K₁ + 1))))
    with hηdef
  have hη0 : 0 < η := lt_min (lt_min hη₀ one_pos) (lt_min (by positivity) (by positivity))
  set h₀ : ℝ := η ^ (1 / α) with hh₀def
  have hh₀0 : 0 < h₀ := rpow_pos_of_pos hη0 _
  have hh₀α : h₀ ^ α = η := by
    rw [hh₀def, ← rpow_mul hη0.le, one_div_mul_cancel hα0.ne', rpow_one]
  have hηη₀ : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hηL : η * L₀ ≤ Gamma (α + 2) / 2 := by
    have h1 : η ≤ Gamma (α + 2) / (2 * (L₀ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc η * L₀ ≤ Gamma (α + 2) / (2 * (L₀ + 1)) * (L₀ + 1) :=
          mul_le_mul h1 (by linarith) hL₀.le (by positivity)
      _ = Gamma (α + 2) / 2 := by field_simp
  have hηK : C' * η * K₁ ≤ 1 / 4 := by
    have h1 : η ≤ 1 / (4 * (C' * K₁ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hCK : 0 ≤ C' * K₁ := mul_nonneg hC'0 hK₁
    calc C' * η * K₁ = η * (C' * K₁) := by ring
      _ ≤ 1 / (4 * (C' * K₁ + 1)) * (C' * K₁ + 1) :=
          mul_le_mul h1 (by linarith) hCK (by positivity)
      _ = 1 / 4 := by field_simp
  -- the constants of the absorption
  set C1θ : ℝ := 2 * C₁M * (1 + (1 + R) ^ (1 - α)) / θ with hC1θ
  set C2θ : ℝ := 8 * Fb / Gamma α + 2 * CH * θ ^ (α - 2) * T ^ α / (α * Gamma α) +
    4 * θ ^ (α - 1) * CH * T ^ α / Gamma α +
    cR * θ ^ α * (4 * C₂ * (2 * C₁' * T ^ α + T) ^ 2) with hC2θ
  have hC1θ0 : 0 ≤ C1θ := by
    have := rpow_nonneg (show (0 : ℝ) ≤ 1 + R by linarith) (1 - α)
    positivity
  have hC2θ0 : 0 ≤ C2θ := by
    have := rpow_nonneg hθ0.le (α - 2)
    have := rpow_nonneg hθ0.le (α - 1)
    have := rpow_nonneg hθ0.le α
    positivity
  set C₀ : ℝ := C1θ + C2θ + C' * K₀ with hC₀
  have hC₀0 : 0 ≤ C₀ := by have := mul_nonneg hC'0 hK₀.le; positivity
  set κ : ℝ := cR * θ ^ α * (4 * Lt * T ^ α) + C' * η * K₁ with hκ
  have hκ2 : κ ≤ 1 / 2 := by rw [hκ]; linarith only [hκθ, hηK]
  have hκ0 : 0 ≤ κ := by
    have := rpow_nonneg hθ0.le α
    have := mul_nonneg (mul_nonneg hC'0 hη0.le) hK₁
    positivity
  refine ⟨2 * C₀, ?_⟩
  filter_upwards [hC₁ev, hrefine h₀ hh₀0] with ℓ hb hstep
  set m := ms ℓ with hmdef
  set U := pcSeq α m.t f u0 with hUdef
  set G : ℕ → E := fun k => f (U k) (m.t k) with hGdef
  set Er : ℕ → E := fun k => U k - (u0 + am2Quad α m.t G k) with hErdef
  have hUQ1 : ∀ n ≤ m.N, U n ∈ Q := fun n hn => (hUQ ℓ n hn).1
  have hratio : ∀ i, 1 ≤ i → i < m.N → R⁻¹ * m.h (i - 1) ≤ m.h i ∧ m.h i ≤ R * m.h (i - 1) :=
    fun i hi1 hi => hP.mesh_step_ratio_two m (hms ℓ) hi1 hi
  have hH : ∀ j < m.N, ∀ r ∈ Ico (m.t j) (m.t (j + 1)), 0 < r →
      ‖m.slope G j‖ ≤ CH * r ^ (α - 1) :=
    m.data_slope_le_of_slopeBound hα1 hL₀.le hlip hUQ1 hb
  have hs1U : ∀ j < m.N, ‖m.slope U j‖ ≤ C₁' * m.t (j + 1) ^ (α - 1) :=
    fun j hj => hb.norm_le hj
  have hJ : ∀ j, 1 ≤ j → j < m.N → ‖m.slope G j - m.slope G (j - 1)‖ ≤
      Lt * ‖m.slope U j - m.slope U (j - 1)‖ + C₂ * m.h j * (‖m.slope U j‖ + 1) ^ 2 +
        C₂ * m.h (j - 1) * (‖m.slope U (j - 1)‖ + 1) ^ 2 :=
    fun j hj1 hjN => m.norm_slope_comp_sub_le hC₂ hTay hUQ1 hj1 hjN
  have hFbG : ‖G 0‖ ≤ Fb :=
    hFb _ (hUQ1 0 (Nat.zero_le _)) _ ⟨m.t_nonneg (Nat.zero_le _), m.t_le_T (Nat.zero_le _)⟩
  have hhα : h₀ ^ α * L₀ ≤ Gamma (α + 2) / 2 := by rw [hh₀α]; exact hηL
  -- the slopes of the endpoint terms and of the AM2 quadrature
  have hErSB : ∀ i < m.N, m.t (i + 1) ^ (1 - α) * ‖m.slope Er i‖ ≤ η * KE₁ := by
    intro i hi
    have h := m.pc_endpoint_slope_le (CH := CH) hα0 hα1 hL₀.le hB hCH0 hlip' (hUQ ℓ) (hpast ℓ)
      hstep hhα hH hi
    refine h.trans (le_of_eq ?_)
    rw [hh₀α, hKE₁]; ring
  have hs1M : ∀ j < m.N, ‖m.slope (am2Quad α m.t G) j‖ ≤ C₁M * m.t (j + 1) ^ (α - 1) := by
    intro j hj
    have hsplit := m.slope_pc_eq (α := α) (f := f) (u0 := u0) (U := U) (i := j)
    have e : m.slope (am2Quad α m.t G) j = m.slope U j - m.slope Er j := by
      rw [hsplit]; abel
    have hb0 : 0 < m.t (j + 1) := (m.t_nonneg hj.le).trans_lt (m.lt_succ j hj)
    have hEj : ‖m.slope Er j‖ ≤ KE₁ * m.t (j + 1) ^ (α - 1) := by
      have h1 := hErSB j hj
      have hone : m.t (j + 1) ^ (α - 1) * m.t (j + 1) ^ (1 - α) = 1 := by
        rw [← rpow_add hb0]; simp
      have hp : 0 ≤ m.t (j + 1) ^ (α - 1) := rpow_nonneg hb0.le _
      calc ‖m.slope Er j‖ = m.t (j + 1) ^ (α - 1) *
            (m.t (j + 1) ^ (1 - α) * ‖m.slope Er j‖) := by rw [← mul_assoc, hone, one_mul]
        _ ≤ m.t (j + 1) ^ (α - 1) * (η * KE₁) := mul_le_mul_of_nonneg_left h1 hp
        _ ≤ m.t (j + 1) ^ (α - 1) * (1 * KE₁) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη1 hKE₁0) hp
        _ = KE₁ * m.t (j + 1) ^ (α - 1) := by ring
    rw [e]
    calc ‖m.slope U j - m.slope Er j‖ ≤ ‖m.slope U j‖ + ‖m.slope Er j‖ := norm_sub_le _ _
      _ ≤ C₁' * m.t (j + 1) ^ (α - 1) + KE₁ * m.t (j + 1) ^ (α - 1) :=
          add_le_add (hs1U j hj) hEj
      _ = C₁M * m.t (j + 1) ^ (α - 1) := by rw [hC₁M]; ring
  -- absorption
  set val : ℕ → ℝ := fun k => if 1 ≤ k then m.t (k + 1) ^ (2 - α) * ‖m.secondDiff U k‖ else 0
    with hval
  have habs := absorb_max (N := m.N) val hC₀0 hκ2 (by
    intro X hX k hk
    have hv0 : val 0 = 0 := ite_eq_right (by omega)
    have hX0 : 0 ≤ X := by have := hX 0 (by omega); rwa [hv0] at this
    by_cases hk1 : 1 ≤ k
    · have hvk : val k = m.t (k + 1) ^ (2 - α) * ‖m.secondDiff U k‖ := ite_eq_left hk1
      have hXb : ∀ j, 1 ≤ j → j < m.N →
          m.t (j + 1) ^ (2 - α) * ‖m.secondDiff U j‖ ≤ X := by
        intro j hj1 hjN
        have h := hX j hjN
        have hvj : val j = m.t (j + 1) ^ (2 - α) * ‖m.secondDiff U j‖ := ite_eq_left hj1
        rwa [hvj] at h
      -- the endpoint terms
      obtain ⟨hδE, hD2E⟩ := hEnd m Er h₀ X hh₀0 (by rw [hh₀α]; exact hηη₀) hX0 hstep (hms ℓ)
        (hUQ ℓ) (hpast ℓ) hb hXb (fun i => rfl)
      have hs : 0 < h₀ ^ α * (K₀ + K₁ * X) :=
        mul_pos (rpow_pos_of_pos hh₀0 _) (by have := mul_nonneg hK₁ hX0; linarith)
      have hEk := hC' m Er _ hs (hms ℓ) hδE hD2E k hk1 hk
      rw [hh₀α] at hEk
      -- the AM2 quadrature
      have hMk : m.t (k + 1) ^ (2 - α) * ‖m.secondDiff (am2Quad α m.t G) k‖ ≤
          C1θ + C2θ + cR * θ ^ α * (4 * Lt * T ^ α) * X := by
        have hX' : 0 ≤ cR * θ ^ α * (4 * Lt * T ^ α) * X := by
          have := rpow_nonneg hθ0.le α
          positivity
        rcases le_or_gt (θ * m.t (k + 1)) (m.h (k - 1) + m.h k) with hℓ | hℓ
        · have h := m.secondDiff_case_one (V := am2Quad α m.t G) hα1 hC₁M0 hR hθ0 hs1M hratio
            hk1 hk hℓ
          rw [← hC1θ] at h
          linarith only [h, hC2θ0, hX']
        · have h := m.secondDiff_am2Quad_case_two_data (Fb := Fb) (CH := CH) (L := Lt)
            (C₁ := C₁') (C₂ := C₂) (X := X) (R := R) (θ := θ) hα0 hα1 G U hFbG hCH0 hLt.le
            hC₁'0 hC₂ hX0 hR hθ0 hθ hH hs1U hJ hXb hratio hk1 hk hℓ
          have e : 8 * Fb / Gamma α + 2 * CH * θ ^ (α - 2) * T ^ α / (α * Gamma α) +
              4 * θ ^ (α - 1) * CH * T ^ α / Gamma α +
              secondDiffConst α R * θ ^ α * (4 * Lt * T ^ α * X +
                4 * C₂ * (2 * C₁' * T ^ α + T) ^ 2) =
              C2θ + cR * θ ^ α * (4 * Lt * T ^ α) * X := by
            rw [hC2θ, hcR]; ring
          rw [e] at h
          linarith only [h, hC1θ0]
      rw [hvk, m.secondDiff_pc_eq (α := α) (f := f) (u0 := u0) (U := U) k]
      have hw : 0 ≤ m.t (k + 1) ^ (2 - α) := rpow_nonneg (m.t_nonneg (by omega)) _
      have hEk' : (η * (K₀ + K₁ * X)) * C' ≤ C' * K₀ + C' * η * K₁ * X := by
        have h1 : η * K₀ * C' ≤ 1 * K₀ * C' :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη1 hK₀.le) hC'0
        linarith only [h1]
      calc m.t (k + 1) ^ (2 - α) * ‖m.secondDiff (am2Quad α m.t G) k + m.secondDiff Er k‖
          ≤ m.t (k + 1) ^ (2 - α) * ‖m.secondDiff (am2Quad α m.t G) k‖ +
            m.t (k + 1) ^ (2 - α) * ‖m.secondDiff Er k‖ := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
        _ ≤ (C1θ + C2θ + cR * θ ^ α * (4 * Lt * T ^ α) * X) + (η * (K₀ + K₁ * X)) * C' :=
            add_le_add hMk hEk
        _ ≤ C₀ + κ * X := by
            rw [hC₀, hκ]; linarith only [hEk']
    · have hvk : val k = 0 := ite_eq_right hk1
      rw [hvk]
      have := mul_nonneg hκ0 hX0
      linarith only [this, hC₀0])
  intro k hk1 hkN
  have h := habs k hkN
  have hvk : val k = m.t (k + 1) ^ (2 - α) * ‖m.secondDiff U k‖ := ite_eq_left hk1
  rw [hvk] at h
  exact h

/-- **Theorem 6.10, second divided differences on smoothly varying meshes.** On meshes
`t_j = φ(jT/N)` with `φ` satisfying (6.7), the weighted second divided differences of the
predictor–corrector values are bounded for sufficiently fine meshes. The proof writes
`U_n = M_n + a_n e_n`, bounds the quadrature part as for AM2, and treats `a_n` as samples of
`[φ(z) - φ(z - τ)]^α/Γ(α+2)` with a discrete product rule (`pc_secondDiffBound_smooth_proof`). -/
theorem pc_secondDiffBound_smooth {B : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 1 ≤ B)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
    (hpast : ∀ ℓ, ∀ i < (ms ℓ).N, ∀ j ≤ i, (ms ℓ).h j ≤ B * (ms ℓ).h i)
    (hrefine : Refining ms)
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, pcSeq α (ms ℓ).t f u0 n ∈ Q ∧
      pcPredictor α (ms ℓ).t f u0 (pcSeq α (ms ℓ).t f u0) n ∈ Q) :
    ∀ φ, SmoothMeshMap T φ → (∀ ℓ, ∀ j ≤ (ms ℓ).N, (ms ℓ).t j = φ (j * (T / (ms ℓ).N))) →
      ∃ C, ∀ᶠ ℓ in atTop, SecondDiffBound α (ms ℓ) (pcSeq α (ms ℓ).t f u0) C :=
  pc_secondDiffBound_smooth_proof hα0 hα1 hB hQ hQb hreg hu huQ hpast hrefine hUQ

/-- **Theorem 6.9** (derivatives of AM2). Assume (Reg) and (Sol_1). On any refining family,
AM2 solutions satisfy the weighted slope bound for sufficiently small steps, and the
derivatives of `u_h` and of `u_h + S - I_h S` converge. If the ratios of adjacent steps
lie in `[R⁻¹, R]`, the weighted second divided differences are bounded. -/
theorem am2_derivatives (hα0 : 0 < α) (hα1 : α < 1)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (hsol : SolutionRegularity 1 α T u)
    (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T} {U : ℕ → ℕ → E} (hrefine : Refining ms)
    (hU : ∀ ℓ, IsAM2Solution α (ms ℓ) f u0 (U ℓ)) (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, U ℓ n ∈ Q) :
    (∃ C, ∀ᶠ ℓ in atTop, SlopeBound α (ms ℓ) (U ℓ) C) ∧
    DerivativeConvergence α ms U u ∧ CorrectedConvergence α ms U u (leadingTerm α f u0) ∧
    ∀ R ≥ (1 : ℝ), (∀ ℓ, ∀ i, 1 ≤ i → i < (ms ℓ).N →
      R⁻¹ * (ms ℓ).h (i - 1) ≤ (ms ℓ).h i ∧ (ms ℓ).h i ≤ R * (ms ℓ).h (i - 1)) →
      ∃ C, ∀ᶠ ℓ in atTop, SecondDiffBound α (ms ℓ) (U ℓ) C :=
  am2_derivatives_proof hα0 hα1 hQ hQb hreg hu hsol huQ hrefine hU hUQ

/-- **Theorem 6.10** (derivatives of the predictor–corrector). Assume (Reg), (Sol_1) and
condition (6.8), `max_{j ≤ i} h_j ≤ B h_i` for a fixed `B ≥ 1`. On a refining family the
corrected PC values satisfy the conclusions of Theorem 6.9. If the meshes come from a mesh map
satisfying (6.7), the weighted second divided differences are bounded. -/
theorem pc_derivatives {B : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 1 ≤ B)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E} (hQ : Convex ℝ Q)
    (hQb : Bornology.IsBounded Q) (hreg : RegHyp f Q T) (hu : IsVolterraSolution α T f u0 u)
    (hsol : SolutionRegularity 1 α T u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q) {ms : ℕ → Mesh T}
    (hpast : ∀ ℓ, ∀ i < (ms ℓ).N, ∀ j ≤ i, (ms ℓ).h j ≤ B * (ms ℓ).h i)
    (hrefine : Refining ms)
    (hUQ : ∀ ℓ, ∀ n ≤ (ms ℓ).N, pcSeq α (ms ℓ).t f u0 n ∈ Q ∧
      pcPredictor α (ms ℓ).t f u0 (pcSeq α (ms ℓ).t f u0) n ∈ Q) :
    (∃ C, ∀ᶠ ℓ in atTop, SlopeBound α (ms ℓ) (pcSeq α (ms ℓ).t f u0) C) ∧
    DerivativeConvergence α ms (fun ℓ => pcSeq α (ms ℓ).t f u0) u ∧
    CorrectedConvergence α ms (fun ℓ => pcSeq α (ms ℓ).t f u0) u (leadingTerm α f u0) ∧
    ∀ φ, SmoothMeshMap T φ → (∀ ℓ, ∀ j ≤ (ms ℓ).N, (ms ℓ).t j = φ (j * (T / (ms ℓ).N))) →
      ∃ C, ∀ᶠ ℓ in atTop, SecondDiffBound α (ms ℓ) (pcSeq α (ms ℓ).t f u0) C := by
  have hT0 : 0 ≤ T := (ms 0).T_nonneg
  have hu00 : u 0 = u0 := by
    have := hu.2.2 0 ⟨le_rfl, hT0⟩
    simpa using this
  have hu0Q : u0 ∈ Q := hu00 ▸ huQ 0 ⟨le_rfl, hT0⟩
  exact ⟨pc_slopeBound_eventually hα0 hα1 hB hQ hQb hreg hu0Q hpast hrefine hUQ,
    pc_derivativeConvergence hα0 hα1 hB hQ hQb hreg hu hsol huQ hpast hrefine hUQ,
    pc_correctedConvergence hα0 hα1 hB hQ hQb hreg hu hsol huQ hpast hrefine hUQ,
    pc_secondDiffBound_smooth hα0 hα1 hB hQ hQb hreg hu huQ hpast hrefine hUQ⟩

end CaputoDiffEq
