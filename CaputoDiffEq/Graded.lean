import CaputoDiffEq.Consistency

/-!
# Graded meshes (Section 7)

* `graded_rates_ab1`, `graded_rates_am2` and `graded_rates_pc` prove Lemma 7.1 for the
  AB1, AM2 and predictor–corrector schemes on `t_n = T (n/N)^r`. The bound on `g'` gives
  Hölder bounds for `g`, the cell estimate `i h_i ≤ r 2^{r-1} t_i` turns the interpolation
  errors into `C N^{-q} s^{σ-q/r}`, a Beta integral convolves them with the kernel, and
  Lemma 5.2 with Theorem 5.3 gives the nodal errors. For PC, `f(·, t)` is first extended
  from `D` to a Lipschitz function on `ℝ`, so the exact-data predictor needs no
  membership hypothesis.
* For Corollary 7.2 we prove that `c_{α,σ} = ∫₀¹ K_α(1 - s)(s^σ - s) ds > 0`
  (`sharpnessConstant_pos`), that for `f(u, t) = t^σ` and `u₀ = 0` the first PC step
  misses the exact value by exactly `c_{α,σ} h₀^{α+σ}` (`pc_first_step_error`), and
  hence that a grading `r < (1 + α)/(α + σ)` loses the order `1 + α`
  (`pc_graded_not_full_order`).
-/

open Real MeasureTheory intervalIntegral Set Finset Filter

namespace CaputoDiffEq

variable {T α : ℝ}

/-- The constant `c_{α,σ} = ∫₀¹ K_α(1 - s)(s^σ - s) ds` of Corollary 7.2. -/
noncomputable def sharpnessConstant (α σ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, kernel α (1 - s) * (s ^ σ - s)

/-- `c_{α,σ} > 0` for `0 < σ < 1`: the chord of the strictly concave `s^σ` lies below it. -/
theorem sharpnessConstant_pos (hα : 0 < α) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    0 < sharpnessConstant α σ := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (intervalIntegrable_kernel hα 1 0 1).mul_continuousOn
      ((continuousOn_id.rpow_const fun _ _ => Or.inr hσ0.le).sub continuousOn_id)
  · intro s hs
    apply mul_pos (kernel_pos hα (by linarith [hs.2]))
    have := rpow_lt_rpow_of_exponent_gt hs.1 hs.2 hσ1
    rw [rpow_one] at this
    linarith
  · norm_num

/-- The first predictor–corrector step for `f(u, t) = t^σ` from `u(0) = 0` on the cell
`[0, h]`: the exact value `∫₀^h K_α(h - s) s^σ ds` exceeds the corrected value
`∫₀^h K_α(h - s) (s/h) h^σ ds` by `c_{α,σ} h^{α+σ}`. -/
theorem pc_first_step_error (hα : 0 < α) {σ : ℝ} (hσ : 0 < σ) {h : ℝ} (hh : 0 < h) :
    (∫ s in (0 : ℝ)..h, kernel α (h - s) * s ^ σ) -
        ∫ s in (0 : ℝ)..h, kernel α (h - s) * (s / h * h ^ σ) =
      sharpnessConstant α σ * h ^ (α + σ) := by
  have hint1 : IntervalIntegrable (fun s => kernel α (h - s) * s ^ σ) volume 0 h :=
    (intervalIntegrable_kernel hα h 0 h).mul_continuousOn
      (continuousOn_id.rpow_const fun _ _ => Or.inr hσ.le)
  have hint2 : IntervalIntegrable (fun s => kernel α (h - s) * (s / h * h ^ σ)) volume 0 h :=
    (intervalIntegrable_kernel hα h 0 h).mul_continuousOn
      ((continuousOn_id.div_const h).mul continuousOn_const)
  rw [← intervalIntegral.integral_sub hint1 hint2]
  -- Substitute `s = h x`.
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun s => kernel α (h - s) * s ^ σ - kernel α (h - s) * (s / h * h ^ σ)) hh.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one] at hsub
  have hmain : (∫ s in (0 : ℝ)..h, kernel α (h - s) * s ^ σ - kernel α (h - s) * (s / h * h ^ σ)) =
      h * ∫ x in (0 : ℝ)..1, kernel α (h - h * x) * (h * x) ^ σ -
        kernel α (h - h * x) * (h * x / h * h ^ σ) := by
    rw [hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  rw [hmain, sharpnessConstant, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
  simp only [kernel]
  have h1 : h - h * x = h * (1 - x) := by ring
  rw [h1, mul_rpow hh.le hx1, mul_rpow hh.le hx0]
  have hpow : h ^ (α + σ) = h ^ (α - 1) * h ^ σ * h := by
    rw [← rpow_add hh, ← rpow_add_one hh.ne']; ring_nf
  rw [hpow]
  field_simp

/-- For `f(u, t) = t^σ` and `u₀ = 0`, the exact solution at the first node exceeds the
first predictor–corrector value `pcSeq … 1` by `c_{α,σ} h₀^{α+σ}`. -/
theorem pc_tpow_first_node_error (hα : 0 < α) {σ : ℝ} (hσ : 0 < σ) (m : Mesh T)
    (hN : 1 ≤ m.N) :
    (∫ s in (0 : ℝ)..m.t 1, kernel α (m.t 1 - s) * s ^ σ) -
        pcSeq α m.t (fun _ t => t ^ σ) 0 1 =
      sharpnessConstant α σ * m.h 0 ^ (α + σ) := by
  have h1 : 0 < m.t 1 := by simpa [m.t_zero] using m.lt_succ 0 (by omega)
  have hpc : pcSeq α m.t (fun _ t => t ^ σ) 0 1 =
      ∫ s in (0 : ℝ)..m.t 1, kernel α (m.t 1 - s) * (s / m.t 1 * m.t 1 ^ σ) := by
    rw [(pcSeq_isPCSolution α m (fun _ t => t ^ σ) 0).2 1 le_rfl hN]
    simp only [am2Sum, Finset.sum_range_one, m.t_zero, zero_rpow hσ.ne', smul_eq_mul, mul_zero,
      zero_add]
    have hw : am2Weight α m.t 1 1 = am2Right α m.t 1 0 := by simp [am2Weight]
    rw [hw, am2Right, m.t_zero, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [sub_zero, zero_add]
    ring
  rw [hpc, pc_first_step_error hα hσ h1, Mesh.h, m.t_zero, sub_zero]

/-- **Corollary 7.2**, necessity. Let `0 < σ < 1` and let `r ≥ 1` be below the threshold,
`r (α + σ) < 1 + α`. For `f(u, t) = t^σ` and `u₀ = 0`, the first-node error
`c_{α,σ} h₀^{α+σ}` of the predictor–corrector on the graded mesh with `N` intervals,
`h₀ = T N^{-r}`, is not `O(N^{-(1+α)})`. -/
theorem pc_graded_not_full_order (hα : 0 < α) {σ r : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hT : 0 < T) (hr : r * (α + σ) < 1 + α) (C : ℝ) :
    ∃ N : ℕ, 0 < N ∧
      C * (N : ℝ) ^ (-(1 + α)) < sharpnessConstant α σ * (T * (N : ℝ) ^ (-r)) ^ (α + σ) := by
  have hc := sharpnessConstant_pos hα hσ0 hσ1
  set c := sharpnessConstant α σ
  set γ := 1 + α - r * (α + σ) with hγ
  have hγpos : 0 < γ := by linarith
  -- `N^γ → ∞`, so eventually `N^γ > C / (c T^{α+σ})`.
  have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγpos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop (C / (c * T ^ (α + σ)))).and
    (eventually_gt_atTop 0) |>.exists
  refine ⟨N, hN.2, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN.2
  have hcT : 0 < c * T ^ (α + σ) := mul_pos hc (rpow_pos_of_pos hT _)
  have hkey : C < c * T ^ (α + σ) * (N : ℝ) ^ γ := by
    have := hN.1
    rw [div_lt_iff₀ hcT] at this
    linarith
  -- Rewrite both sides with a common power of `N`.
  have hlhs : (T * (N : ℝ) ^ (-r)) ^ (α + σ) = T ^ (α + σ) * (N : ℝ) ^ (-(r * (α + σ))) := by
    rw [mul_rpow hT.le (rpow_nonneg hNpos.le _), ← rpow_mul hNpos.le]; ring_nf
  have hsplit : (N : ℝ) ^ (-(r * (α + σ))) = (N : ℝ) ^ γ * (N : ℝ) ^ (-(1 + α)) := by
    rw [← rpow_add hNpos, hγ]; ring_nf
  rw [hlhs, hsplit]
  have hNa : 0 < (N : ℝ) ^ (-(1 + α)) := rpow_pos_of_pos hNpos _
  nlinarith

/-! ### Lemma 7.1 -/

/-- Comparison form of the mean value inequality: if `|g'| ≤ B'` on `(a, b)` and `g`, `B`
are continuous on `[a, b]`, then `|g(b) - g(a)| ≤ B(b) - B(a)`. -/
lemma abs_sub_le_sub_of_abs_deriv_le {g B : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hgd : DifferentiableOn ℝ g (Ioo a b)) (hBd : DifferentiableOn ℝ B (Ioo a b))
    (hbound : ∀ x ∈ Ioo a b, |deriv g x| ≤ deriv B x) :
    |g b - g a| ≤ B b - B a := by
  have hint : interior (Icc a b) = Ioo a b := interior_Icc
  have hmono1 : MonotoneOn (fun x => B x - g x) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hB.sub hg)
    · rw [hint]; exact hBd.sub hgd
    · intro x hx
      rw [hint] at hx
      have hgx := hgd.differentiableAt (Ioo_mem_nhds hx.1 hx.2)
      have hBx := hBd.differentiableAt (Ioo_mem_nhds hx.1 hx.2)
      rw [deriv_sub hBx hgx]
      linarith [(abs_le.mp (hbound x hx)).2]
  have hmono2 : MonotoneOn (fun x => B x + g x) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hB.add hg)
    · rw [hint]; exact hBd.add hgd
    · intro x hx
      rw [hint] at hx
      have hgx := hgd.differentiableAt (Ioo_mem_nhds hx.1 hx.2)
      have hBx := hBd.differentiableAt (Ioo_mem_nhds hx.1 hx.2)
      rw [deriv_add hBx hgx]
      linarith [(abs_le.mp (hbound x hx)).1]
  have h1 := hmono1 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have h2 := hmono2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- If `g` is continuous on `[0, T]`, differentiable on `(0, T]` and
`|g'(t)| ≤ C₁ t^(σ-1)` there, then `|g(s) - g(0)| ≤ (C₁/σ) s^σ` for `0 ≤ s ≤ T`. -/
lemma abs_sub_zero_le_of_deriv_rpow_bound {g : ℝ → ℝ} {σ C₁ : ℝ} (hσ : 0 < σ)
    (hg : ContinuousOn g (Icc 0 T)) (hgd : DifferentiableOn ℝ g (Ioc 0 T))
    (hbound : ∀ t ∈ Ioc 0 T, |derivWithin g (Ioc 0 T) t| ≤ C₁ * t ^ (σ - 1))
    {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) : |g s - g 0| ≤ C₁ / σ * s ^ σ := by
  have hBd : ∀ x ∈ Ioo 0 s, HasDerivAt (fun x => C₁ / σ * x ^ σ) (C₁ / σ * (σ * x ^ (σ - 1))) x :=
    fun x hx => (hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_mul _
  have key := abs_sub_le_sub_of_abs_deriv_le (g := g) (B := fun x => C₁ / σ * x ^ σ) hs0
    (hg.mono (Icc_subset_Icc le_rfl hsT))
    ((continuousOn_id.rpow_const (fun _ _ => Or.inr hσ.le)).const_smul (C₁ / σ))
    (hgd.mono (fun x hx => ⟨hx.1, hx.2.le.trans hsT⟩))
    (fun x hx => (hBd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hxT : x ∈ Ioo 0 T := ⟨hx.1, hx.2.trans_le hsT⟩
      rw [(hBd x hx).deriv, ← derivWithin_of_mem_nhds (Ioc_mem_nhds hxT.1 hxT.2)]
      calc |derivWithin g (Ioc 0 T) x| ≤ C₁ * x ^ (σ - 1) := hbound x ⟨hxT.1, hxT.2.le⟩
        _ = C₁ / σ * (σ * x ^ (σ - 1)) := by field_simp)
  simpa [zero_rpow hσ.ne'] using key

/-- If `g` is differentiable on `(0, T]` with `|g'(t)| ≤ C₁ t^(σ-1)` there, `σ ≤ 1` and
`C₁ ≥ 0`, then `|g(s) - g(a)| ≤ C₁ a^(σ-1) (s - a)` for `0 < a ≤ s ≤ T`. -/
lemma abs_sub_le_of_deriv_rpow_bound {g : ℝ → ℝ} {σ C₁ : ℝ} (hσ1 : σ ≤ 1) (hC₁ : 0 ≤ C₁)
    (hgd : DifferentiableOn ℝ g (Ioc 0 T))
    (hbound : ∀ t ∈ Ioc 0 T, |derivWithin g (Ioc 0 T) t| ≤ C₁ * t ^ (σ - 1))
    {a s : ℝ} (ha : 0 < a) (has : a ≤ s) (hsT : s ≤ T) :
    |g s - g a| ≤ C₁ * a ^ (σ - 1) * (s - a) := by
  have hsub : Icc a s ⊆ Ioc 0 T := fun x hx => ⟨ha.trans_le hx.1, hx.2.trans hsT⟩
  have hBd : ∀ x, HasDerivAt (fun x => C₁ * a ^ (σ - 1) * x) (C₁ * a ^ (σ - 1)) x :=
    fun x => by simpa using (hasDerivAt_id x).const_mul (C₁ * a ^ (σ - 1))
  have key := abs_sub_le_sub_of_abs_deriv_le (g := g) (B := fun x => C₁ * a ^ (σ - 1) * x) has
    (hgd.continuousOn.mono hsub) (continuousOn_const.mul continuousOn_id)
    (hgd.mono (Ioo_subset_Icc_self.trans hsub))
    (fun x _ => (hBd x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hxT : x ∈ Ioo 0 T := ⟨ha.trans hx.1, hx.2.trans_le hsT⟩
      rw [(hBd x).deriv, ← derivWithin_of_mem_nhds (Ioc_mem_nhds hxT.1 hxT.2)]
      calc |derivWithin g (Ioc 0 T) x| ≤ C₁ * x ^ (σ - 1) := hbound x ⟨hxT.1, hxT.2.le⟩
        _ ≤ C₁ * a ^ (σ - 1) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ha hx.1.le (by linarith)) hC₁)
  linarith

/-- For `α ≤ 1`, the first AB1 weight of row `n ≥ 1` is at most `K_{α+1}(t_1)`, by the
subadditivity of `x ↦ x^α`. -/
lemma Mesh.ab1Weight_zero_le_kernelInt (hα0 : 0 < α) (hα1 : α ≤ 1) (m : Mesh T) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ m.N) : ab1Weight α m.t n 0 ≤ kernelInt α (m.t 1) := by
  simp only [ab1Weight, kernelInt, m.t_zero, sub_zero, zero_add]
  have h1 : m.t 1 ≤ m.t n := m.t_le_t hn1 hn
  have h0 : 0 ≤ m.t 1 := m.t_nonneg (by omega)
  have hsub := rpow_add_le_add_rpow (sub_nonneg.mpr h1) h0 hα0.le hα1
  rw [sub_add_cancel] at hsub
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (Gamma_add_one_pos hα0).le
  linarith

/-- On the graded mesh with `r ≥ 1`, `i h_i ≤ r 2^(r-1) t_i` for every `i ≥ 1`. -/
lemma gradedMesh.natCast_mul_h_le {r : ℝ} (hT : 0 < T) (hr : 1 ≤ r) {N : ℕ} (hN : 0 < N)
    {i : ℕ} (hi : 1 ≤ i) :
    (i : ℝ) * (gradedMesh hT r (by linarith) N hN).h i ≤
      r * 2 ^ (r - 1) * (gradedMesh hT r (by linarith) N hN).t i := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have ha1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have ha0 : (0 : ℝ) < i := by linarith
  set a : ℝ := (i : ℝ) with ha_def
  have hb0 : 0 < a + 1 := by linarith
  -- Bernoulli: `1 - r/(a+1) ≤ (a/(a+1))^r`.
  have hbern := one_add_mul_self_le_rpow_one_add (s := -1 / (a + 1))
    (by rw [neg_div, neg_le_neg_iff, div_le_one hb0]; linarith) hr
  have hfrac : 1 + -1 / (a + 1) = a / (a + 1) := by field_simp; ring
  rw [hfrac, div_rpow ha0.le hb0.le] at hbern
  -- Hence `(a+1)^r - a^r ≤ r (a+1)^(r-1)`.
  have hbr : 0 < (a + 1) ^ r := rpow_pos_of_pos hb0 r
  have hdiff : (a + 1) ^ r - a ^ r ≤ r * (a + 1) ^ (r - 1) := by
    rw [rpow_sub_one hb0.ne']
    have := mul_le_mul_of_nonneg_right hbern hbr.le
    rw [div_mul_cancel₀ _ hbr.ne'] at this
    have e : (1 + r * (-1 / (a + 1))) * (a + 1) ^ r =
        (a + 1) ^ r - r * ((a + 1) ^ r / (a + 1)) := by
      field_simp; ring
    linarith
  -- And `a (a+1)^(r-1) ≤ 2^(r-1) a^r`.
  have hpow : a * (a + 1) ^ (r - 1) ≤ 2 ^ (r - 1) * a ^ r := by
    have h2a : (a + 1) ^ (r - 1) ≤ (2 * a) ^ (r - 1) :=
      rpow_le_rpow hb0.le (by linarith) (by linarith)
    rw [mul_rpow (by norm_num) ha0.le] at h2a
    have hsplit : a ^ r = a ^ (r - 1) * a := by
      rw [rpow_sub_one ha0.ne']; field_simp
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_left h2a ha0.le]
  have hkey : a * ((a + 1) ^ r - a ^ r) ≤ r * 2 ^ (r - 1) * a ^ r := by
    have h1 := mul_le_mul_of_nonneg_left hdiff ha0.le
    have hr0 : (0 : ℝ) ≤ r := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hpow hr0]
  simp only [Mesh.h, gradedMesh]
  push_cast
  rw [div_rpow (by linarith) hNpos.le, div_rpow ha0.le hNpos.le]
  have hNr : 0 < (N : ℝ) ^ r := rpow_pos_of_pos hNpos r
  have e1 : a * (T * ((a + 1) ^ r / (N : ℝ) ^ r) - T * (a ^ r / (N : ℝ) ^ r)) =
      T / (N : ℝ) ^ r * (a * ((a + 1) ^ r - a ^ r)) := by field_simp
  have e2 : r * 2 ^ (r - 1) * (T * (a ^ r / (N : ℝ) ^ r)) =
      T / (N : ℝ) ^ r * (r * 2 ^ (r - 1) * a ^ r) := by field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hkey (div_nonneg hT.le hNr.le)

/-- Cellwise bound on the graded mesh: for `i ≥ 1`, `0 ≤ q ≤ p` and `s ∈ [t_i, t_{i+1}]`,
`h_i^p t_i^(σ-p) ≤ (r 2^(r-1))^p 2^q T^(q/r) N^(-q) s^(σ - q/r)`. -/
lemma gradedMesh.h_pow_mul_rpow_le {r : ℝ} (hT : 0 < T) (hr : 1 ≤ r) {N : ℕ} (hN : 0 < N)
    {σ q : ℝ} (hσ : 0 ≤ σ) (hq : 0 ≤ q) {p : ℕ} (hqp : q ≤ p) {i : ℕ} (hi : 1 ≤ i) {s : ℝ}
    (hs : s ∈ Icc ((gradedMesh hT r (by linarith) N hN).t i)
      ((gradedMesh hT r (by linarith) N hN).t (i + 1))) :
    (gradedMesh hT r (by linarith) N hN).h i ^ p *
        (gradedMesh hT r (by linarith) N hN).t i ^ (σ - p) ≤
      (r * 2 ^ (r - 1)) ^ p * 2 ^ q * T ^ (q / r) * (N : ℝ) ^ (-q) * s ^ (σ - q / r) := by
  set m := gradedMesh hT r (by linarith) N hN with hm
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have ha1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have ha0 : (0 : ℝ) < i := by linarith
  have hr0 : 0 < r := by linarith
  have hti : m.t i = T * ((i : ℝ) / N) ^ r := rfl
  have htpos : 0 < m.t i := by rw [hti]; positivity
  have hs0 : 0 < s := htpos.trans_le hs.1
  have hh0 : 0 ≤ m.h i := by simp only [Mesh.h]; linarith [hs.1, hs.2]
  -- `h_i ≤ r 2^(r-1) t_i / i`
  have hhi : m.h i ≤ r * 2 ^ (r - 1) * m.t i / i := by
    rw [le_div_iff₀ ha0, mul_comm]; exact gradedMesh.natCast_mul_h_le hT hr hN hi
  -- `h_i^p t_i^(σ-p) ≤ (r 2^(r-1))^p t_i^σ / i^p`
  have h1 : m.h i ^ p * m.t i ^ (σ - p) ≤ (r * 2 ^ (r - 1)) ^ p * m.t i ^ σ / (i : ℝ) ^ p := by
    rw [rpow_sub htpos, rpow_natCast]
    calc m.h i ^ p * (m.t i ^ σ / m.t i ^ p)
        ≤ (r * 2 ^ (r - 1) * m.t i / i) ^ p * (m.t i ^ σ / m.t i ^ p) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh0 hhi p) (by positivity)
      _ = (r * 2 ^ (r - 1)) ^ p * m.t i ^ σ / (i : ℝ) ^ p := by
          rw [div_pow, mul_pow]; field_simp
  -- `i^q ≤ i^p`
  have h2 : (i : ℝ) ^ q ≤ (i : ℝ) ^ p := by
    rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le ha1 hqp
  -- `t_i^σ ≤ s^σ`
  have h3 : m.t i ^ σ ≤ s ^ σ := rpow_le_rpow htpos.le hs.1 hσ
  -- `N^q s^(q/r) ≤ 2^q T^(q/r) i^q`, since `s ≤ t_{i+1} ≤ T (2i/N)^r`
  have hNq : 0 < (N : ℝ) ^ q := rpow_pos_of_pos hNpos q
  have h4 : (N : ℝ) ^ q * s ^ (q / r) ≤ 2 ^ q * T ^ (q / r) * (i : ℝ) ^ q := by
    have hsi : s ≤ T * (2 * (i : ℝ) / N) ^ r := by
      calc s ≤ m.t (i + 1) := hs.2
        _ = T * (((i : ℝ) + 1) / N) ^ r := by simp [hm, gradedMesh]
        _ ≤ T * (2 * (i : ℝ) / N) ^ r := by
          apply mul_le_mul_of_nonneg_left _ hT.le
          apply rpow_le_rpow (by positivity) _ hr0.le
          apply div_le_div_of_nonneg_right _ hNpos.le; linarith
    have := rpow_le_rpow hs0.le hsi (by positivity : 0 ≤ q / r)
    rw [mul_rpow hT.le (by positivity), ← rpow_mul (by positivity), mul_div_cancel₀ q hr0.ne',
      div_rpow (by positivity) hNpos.le, mul_rpow (by norm_num) ha0.le] at this
    calc (N : ℝ) ^ q * s ^ (q / r)
        ≤ (N : ℝ) ^ q * (T ^ (q / r) * (2 ^ q * (i : ℝ) ^ q / (N : ℝ) ^ q)) :=
          mul_le_mul_of_nonneg_left this hNq.le
      _ = 2 ^ q * T ^ (q / r) * (i : ℝ) ^ q := by field_simp
  -- Combine.
  have hiq : 0 < (i : ℝ) ^ q := rpow_pos_of_pos ha0 q
  have hsq : 0 < s ^ (q / r) := rpow_pos_of_pos hs0 _
  have hratio : 1 ≤ 2 ^ q * T ^ (q / r) * (i : ℝ) ^ q / ((N : ℝ) ^ q * s ^ (q / r)) := by
    rw [one_le_div (by positivity)]; exact h4
  have hCX : 0 ≤ (r * 2 ^ (r - 1)) ^ p * s ^ σ := by positivity
  rw [rpow_sub hs0, rpow_neg hNpos.le]
  calc m.h i ^ p * m.t i ^ (σ - p) ≤ (r * 2 ^ (r - 1)) ^ p * m.t i ^ σ / (i : ℝ) ^ p := h1
    _ ≤ (r * 2 ^ (r - 1)) ^ p * s ^ σ / (i : ℝ) ^ q :=
        div_le_div₀ hCX (mul_le_mul_of_nonneg_left h3 (by positivity)) hiq h2
    _ ≤ (r * 2 ^ (r - 1)) ^ p * s ^ σ / (i : ℝ) ^ q *
          (2 ^ q * T ^ (q / r) * (i : ℝ) ^ q / ((N : ℝ) ^ q * s ^ (q / r))) :=
        le_mul_of_one_le_right (by positivity) hratio
    _ = (r * 2 ^ (r - 1)) ^ p * 2 ^ q * T ^ (q / r) * ((N : ℝ) ^ q)⁻¹ * (s ^ σ / s ^ (q / r)) := by
        field_simp

/-- Convolution bound on any mesh: if `M_i ≤ c s^γ` for `s ∈ [t_i, t_{i+1}]` and `1 ≤ i < n`,
with `-1 < γ` and `0 ≤ α + γ`, then
`∑_{1 ≤ i < n} A_{n,i} M_i ≤ c Γ(γ+1)/Γ(α+γ+1) T^(α+γ)`. -/
lemma Mesh.sum_Ico_ab1Weight_mul_le_rpow (hα : 0 < α) (m : Mesh T) {γ c : ℝ} (hγ : -1 < γ)
    (hαγ : 0 ≤ α + γ) (hc : 0 ≤ c) {n : ℕ} (hn : n ≤ m.N) {M : ℕ → ℝ}
    (hM : ∀ i, 1 ≤ i → i < n → ∀ s ∈ Icc (m.t i) (m.t (i + 1)), M i ≤ c * s ^ γ) :
    ∑ i ∈ Finset.Ico 1 n, ab1Weight α m.t n i * M i ≤
      c * (Gamma (γ + 1) / Gamma (α + γ + 1) * T ^ (α + γ)) := by
  have hΓ1 : 0 < Gamma (γ + 1) := Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Gamma (α + γ + 1) := Gamma_pos_of_pos (by linarith)
  have hT0 : 0 ≤ T := m.T_nonneg
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
    exact mul_nonneg hc (mul_nonneg (div_nonneg hΓ1.le hΓ2.le) (rpow_nonneg hT0 _))
  set F : ℝ → ℝ := fun s => kernel α (m.t n - s) * s ^ γ with hF
  have htn : 0 < m.t n := by simpa [m.t_zero] using m.t_lt_t (by omega : 0 < n) hn
  have hval : ∫ s in (0 : ℝ)..m.t n, F s =
      Gamma (γ + 1) / Gamma (α + γ + 1) * m.t n ^ (α + γ) :=
    integral_kernel_mul_rpow hα hγ htn
  have hFint : IntervalIntegrable F volume 0 (m.t n) := by
    apply intervalIntegrable_of_integral_ne_zero
    rw [hval]
    exact (mul_pos (div_pos hΓ1 hΓ2) (rpow_pos_of_pos htn _)).ne'
  have hcell_int : ∀ i, 1 ≤ i → i < n → IntervalIntegrable F volume (m.t i) (m.t (i + 1)) := by
    intro i hi1 hin
    apply hFint.mono_set
    rw [uIcc_of_le (m.lt_succ i (by omega)).le, uIcc_of_le htn.le]
    exact Icc_subset_Icc (m.t_nonneg (by omega)) (m.t_le_t (by omega) hn)
  have hcmp : ∀ i ∈ Finset.Ico 1 n,
      ab1Weight α m.t n i * M i ≤ c * ∫ s in m.t i..m.t (i + 1), F s := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have hle : m.t i ≤ m.t (i + 1) := (m.lt_succ i (by omega)).le
    rw [ab1Weight_eq_integral hα, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hle
    · exact (intervalIntegrable_kernel hα _ _ _).mul_const _
    · exact (hcell_int i hi'.1 hi'.2).const_mul c
    · intro s hs
      have hsn : s ≤ m.t n := hs.2.trans (m.t_le_t (by omega) hn)
      have hK := kernel_nonneg hα (sub_nonneg.mpr hsn)
      calc kernel α (m.t n - s) * M i ≤ kernel α (m.t n - s) * (c * s ^ γ) :=
            mul_le_mul_of_nonneg_left (hM i hi'.1 hi'.2 s hs) hK
        _ = c * F s := by simp only [hF]; ring
  calc ∑ i ∈ Finset.Ico 1 n, ab1Weight α m.t n i * M i
      ≤ ∑ i ∈ Finset.Ico 1 n, c * ∫ s in m.t i..m.t (i + 1), F s := Finset.sum_le_sum hcmp
    _ = c * ∫ s in m.t 1..m.t n, F s := by
        rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals_Ico (by omega)
          (fun k hk => hcell_int k hk.1 hk.2)]
    _ ≤ c * ∫ s in (0 : ℝ)..m.t n, F s := by
        apply mul_le_mul_of_nonneg_left _ hc
        apply intervalIntegral.integral_mono_interval (m.t_nonneg (by omega))
          (m.t_le_t (by omega) hn) le_rfl _ hFint
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact mul_nonneg (kernel_nonneg hα (by linarith [hs.2])) (rpow_nonneg hs.1.le _)
    _ = c * (Gamma (γ + 1) / Gamma (α + γ + 1) * m.t n ^ (α + γ)) := by rw [hval]
    _ ≤ c * (Gamma (γ + 1) / Gamma (α + γ + 1) * T ^ (α + γ)) := by
        apply mul_le_mul_of_nonneg_left _ hc
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hΓ1.le hΓ2.le)
        exact rpow_le_rpow htn.le (m.t_le_T hn) hαγ

/-- First-cell term on the graded mesh: for `1 ≤ k ≤ N`, `B ≥ 0` and `q ≤ r (α + σ)`,
`A_{k,0} B t_1^σ ≤ B/Γ(α+1) T^(α+σ) N^(-q)`. -/
lemma gradedMesh.ab1Weight_zero_mul_le {r σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hr : 1 ≤ r) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N)
    {q : ℝ} (hq : q ≤ r * (α + σ)) {B : ℝ} (hB : 0 ≤ B) :
    ab1Weight α (gradedMesh hT r (by linarith) N hN).t k 0 *
        (B * (gradedMesh hT r (by linarith) N hN).t 1 ^ σ) ≤
      B / Gamma (α + 1) * T ^ (α + σ) * (N : ℝ) ^ (-q) := by
  set m := gradedMesh hT r (by linarith) N hN with hm
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ht1 : m.t 1 = T * (N : ℝ) ^ (-r) := by
    have : m.h 0 = T * (N : ℝ) ^ (-r) := gradedMesh.h_zero hT (by linarith) hN
    simpa [Mesh.h, m.t_zero] using this
  have ht1pos : 0 < m.t 1 := by rw [ht1]; positivity
  have hA := m.ab1Weight_zero_le_kernelInt hα0 hα1.le hk1 hk
  have hΓ := Gamma_add_one_pos hα0
  calc ab1Weight α m.t k 0 * (B * m.t 1 ^ σ) ≤ kernelInt α (m.t 1) * (B * m.t 1 ^ σ) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
    _ = B / Gamma (α + 1) * m.t 1 ^ (α + σ) := by
        rw [kernelInt, rpow_add ht1pos]; ring
    _ = B / Gamma (α + 1) * T ^ (α + σ) * (N : ℝ) ^ (-(r * (α + σ))) := by
        rw [ht1, mul_rpow hT.le (by positivity), ← rpow_mul hNpos.le, neg_mul]; ring
    _ ≤ B / Gamma (α + 1) * T ^ (α + σ) * (N : ℝ) ^ (-q) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact rpow_le_rpow_of_exponent_le hN1 (by linarith)

/-- Sum over the cells `1 ≤ i < n` of the graded mesh: if `M_i ≤ K h_i^p t_i^(σ-p)`, then
`∑_{1 ≤ i < n} A_{n,i} M_i ≤ K C N^(-min(r(α+σ), p))`, where `C` depends only on
`T, r, α, σ, p`. -/
lemma gradedMesh.sum_cells_le {r σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hσ0 : 0 < σ)
    (hT : 0 < T) (hr : 1 ≤ r) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (hN : 0 < N) (n : ℕ), n ≤ N → ∀ K : ℝ, 0 ≤ K →
      ∀ M : ℕ → ℝ, (∀ i, 1 ≤ i → i < n →
        M i ≤ K * ((gradedMesh hT r (by linarith) N hN).h i ^ p *
          (gradedMesh hT r (by linarith) N hN).t i ^ (σ - p))) →
      ∑ i ∈ Finset.Ico 1 n, ab1Weight α (gradedMesh hT r (by linarith) N hN).t n i * M i ≤
        K * C * (N : ℝ) ^ (-min (r * (α + σ)) p) := by
  set q := min (r * (α + σ)) (p : ℝ) with hq_def
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := lt_min (by positivity) (by exact_mod_cast hp)
  have hqp : q ≤ p := min_le_right _ _
  have hqr : q ≤ r * (α + σ) := min_le_left _ _
  have hqr' : q / r ≤ α + σ := by rw [div_le_iff₀ hr0]; linarith
  set γ := σ - q / r with hγ_def
  have hγ : -1 < γ := by linarith
  have hαγ : 0 ≤ α + γ := by linarith
  set K₀ := (r * 2 ^ (r - 1)) ^ p * 2 ^ q * T ^ (q / r) with hK₀
  have hΓ1 : 0 < Gamma (γ + 1) := Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Gamma (α + γ + 1) := Gamma_pos_of_pos (by linarith)
  refine ⟨K₀ * (Gamma (γ + 1) / Gamma (α + γ + 1) * T ^ (α + γ)), by positivity, ?_⟩
  intro N hN n hn K hK M hM
  set m := gradedMesh hT r (by linarith) N hN with hm
  have hNq : 0 ≤ (N : ℝ) ^ (-q) := rpow_nonneg (Nat.cast_nonneg N) _
  have key := m.sum_Ico_ab1Weight_mul_le_rpow hα0 (c := K * K₀ * (N : ℝ) ^ (-q)) hγ hαγ
    (by positivity) hn (M := M) (fun i hi1 hin s hs => by
      calc M i ≤ K * (m.h i ^ p * m.t i ^ (σ - p)) := hM i hi1 hin
        _ ≤ K * (K₀ * (N : ℝ) ^ (-q) * s ^ γ) :=
          mul_le_mul_of_nonneg_left
            (gradedMesh.h_pow_mul_rpow_le hT hr hN hσ0.le hq0.le hqp hi1 hs) hK
        _ = K * K₀ * (N : ℝ) ^ (-q) * s ^ γ := by ring)
  calc ∑ i ∈ Finset.Ico 1 n, ab1Weight α m.t n i * M i
      ≤ K * K₀ * (N : ℝ) ^ (-q) * (Gamma (γ + 1) / Gamma (α + γ + 1) * T ^ (α + γ)) := key
    _ = K * (K₀ * (Gamma (γ + 1) / Gamma (α + γ + 1) * T ^ (α + γ))) * (N : ℝ) ^ (-q) := by ring

/-- AB1 residual on the graded mesh: if `g` is continuous on `[0, T]`, differentiable on
`(0, T]` and `|g'(t)| ≤ C₁ t^(σ-1)` there, the AB1 residual at each node is at most
`C N^(-min(r(α+σ), 1))`, with `C` depending only on `T, r, α, σ, C₁`. -/
lemma gradedMesh.ab1Residual_le {r σ C₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hT : 0 < T) (hr : 1 ≤ r) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (hN : 0 < N) (g u : ℝ → ℝ) (u0 : ℝ),
      ContinuousOn g (Icc 0 T) → DifferentiableOn ℝ g (Ioc 0 T) →
      (∀ t ∈ Ioc 0 T, |derivWithin g (Ioc 0 T) t| ≤ C₁ * t ^ (σ - 1)) →
      ∀ k ≤ N, u ((gradedMesh hT r (by linarith) N hN).t k) =
        u0 + ∫ s in (0 : ℝ)..(gradedMesh hT r (by linarith) N hN).t k,
          kernel α ((gradedMesh hT r (by linarith) N hN).t k - s) • g s →
      ‖ab1Residual α (gradedMesh hT r (by linarith) N hN).t g u0 u k‖ ≤
        C * (N : ℝ) ^ (-min (r * (α + σ)) 1) := by
  obtain ⟨Cc, hCc0, hcells⟩ :=
    gradedMesh.sum_cells_le (α := α) (σ := σ) hα0 hα1 hσ0 hT hr (p := 1) le_rfl
  have hΓ := Gamma_add_one_pos hα0
  refine ⟨C₁ / σ / Gamma (α + 1) * T ^ (α + σ) + C₁ * Cc, by positivity, ?_⟩
  intro N hN g u u0 hg hgd hbound k hk hu
  set m := gradedMesh hT r (by linarith) N hN with hm
  set q := min (r * (α + σ)) 1 with hq_def
  have hNq : 0 ≤ (N : ℝ) ^ (-q) := rpow_nonneg (Nat.cast_nonneg N) _
  have hmN : m.N = N := rfl
  have hN1 : 1 ≤ m.N := hN
  have ht1T : m.t 1 ≤ T := m.t_le_T hN1
  -- The bound on each cell: Hölder on the first cell, mean value on the others.
  set M : ℕ → ℝ := fun i => if i = 0 then C₁ / σ * m.t 1 ^ σ
    else C₁ * (m.h i ^ 1 * m.t i ^ (σ - (1 : ℕ))) with hM_def
  have hM : ∀ i < k, ∀ s ∈ Icc (m.t i) (m.t (i + 1)), ‖g s - g (m.t i)‖ ≤ M i := by
    intro i hi s hs
    rw [Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [hM_def, ↓reduceIte]
      rw [m.t_zero] at hs ⊢
      calc |g s - g 0| ≤ C₁ / σ * s ^ σ :=
            abs_sub_zero_le_of_deriv_rpow_bound hσ0 hg hgd hbound hs.1 (hs.2.trans ht1T)
        _ ≤ C₁ / σ * m.t 1 ^ σ :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow hs.1 hs.2 hσ0.le) (by positivity)
    · simp only [hM_def, hi0.ne', ↓reduceIte, pow_one, Nat.cast_one]
      have hti : 0 < m.t i := by simpa [m.t_zero] using m.t_lt_t hi0 (by omega : i ≤ m.N)
      have hsT : s ≤ T := hs.2.trans (m.t_le_T (by omega))
      calc |g s - g (m.t i)| ≤ C₁ * m.t i ^ (σ - 1) * (s - m.t i) :=
            abs_sub_le_of_deriv_rpow_bound hσ1 hC₁ hgd hbound hti hs.1 hsT
        _ ≤ C₁ * m.t i ^ (σ - 1) * m.h i :=
            mul_le_mul_of_nonneg_left (by simp only [Mesh.h]; linarith [hs.2]) (by positivity)
        _ = C₁ * (m.h i * m.t i ^ (σ - 1)) := by ring
  refine (ab1_consistency hα0 m hg hk hu hM).trans ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [Finset.range_zero, Finset.sum_empty]; positivity
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk0, zero_add]
  have h0 : ab1Weight α m.t k 0 * M 0 ≤ C₁ / σ / Gamma (α + 1) * T ^ (α + σ) * (N : ℝ) ^ (-q) := by
    simp only [hM_def, ↓reduceIte]
    exact gradedMesh.ab1Weight_zero_mul_le hα0 hα1 hT hr hN hk0 hk (min_le_left _ _)
      (by positivity)
  have hrest : ∑ i ∈ Finset.Ico 1 k, ab1Weight α m.t k i * M i ≤ C₁ * Cc * (N : ℝ) ^ (-q) := by
    have := hcells N hN k hk C₁ hC₁ M (fun i hi1 _ => by
      have hi0 : i ≠ 0 := by omega
      simp only [hM_def, hi0, ↓reduceIte]; exact le_rfl)
    rwa [Nat.cast_one] at this
  calc ab1Weight α m.t k 0 * M 0 + ∑ i ∈ Finset.Ico 1 k, ab1Weight α m.t k i * M i
      ≤ C₁ / σ / Gamma (α + 1) * T ^ (α + σ) * (N : ℝ) ^ (-q) + C₁ * Cc * (N : ℝ) ^ (-q) :=
        add_le_add h0 hrest
    _ = (C₁ / σ / Gamma (α + 1) * T ^ (α + σ) + C₁ * Cc) * (N : ℝ) ^ (-q) := by ring

/-- AM2 residual on the graded mesh: if `g` is continuous on `[0, T]`, `C²` on `(0, T]` and
`|g^{(j)}(t)| ≤ C_j t^(σ-j)` there for `j = 1, 2`, the AM2 residual at each node `k ≥ 1` is
at most `C N^(-min(r(α+σ), 2))`, with `C` depending only on `T, r, α, σ, C₁, C₂`. -/
lemma gradedMesh.am2Residual_le {r σ C₁ C₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hT : 0 < T) (hr : 1 ≤ r) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (hN : 0 < N) (g u : ℝ → ℝ) (u0 : ℝ),
      ContinuousOn g (Icc 0 T) → ContDiffOn ℝ 2 g (Ioc 0 T) →
      (∀ t ∈ Ioc 0 T, |derivWithin g (Ioc 0 T) t| ≤ C₁ * t ^ (σ - 1) ∧
        |iteratedDerivWithin 2 g (Ioc 0 T) t| ≤ C₂ * t ^ (σ - 2)) →
      ∀ k, 1 ≤ k → k ≤ N → u ((gradedMesh hT r (by linarith) N hN).t k) =
        u0 + ∫ s in (0 : ℝ)..(gradedMesh hT r (by linarith) N hN).t k,
          kernel α ((gradedMesh hT r (by linarith) N hN).t k - s) • g s →
      ‖am2Residual α (gradedMesh hT r (by linarith) N hN).t g u0 u k‖ ≤
        C * (N : ℝ) ^ (-min (r * (α + σ)) 2) := by
  obtain ⟨Cc, hCc0, hcells⟩ :=
    gradedMesh.sum_cells_le (α := α) (σ := σ) hα0 hα1 hσ0 hT hr (p := 2) (by norm_num)
  have hΓ := Gamma_add_one_pos hα0
  refine ⟨2 * (C₁ / σ / Gamma (α + 1) * T ^ (α + σ)) + 1 / 8 * (C₂ * Cc), by positivity, ?_⟩
  intro N hN g u u0 hg hg2 hbound k hk1 hk hu
  set m := gradedMesh hT r (by linarith) N hN with hm
  set q := min (r * (α + σ)) 2 with hq_def
  have hNq : 0 ≤ (N : ℝ) ^ (-q) := rpow_nonneg (Nat.cast_nonneg N) _
  have hmN : m.N = N := rfl
  have hN1 : 1 ≤ m.N := hN
  have ht1T : m.t 1 ≤ T := m.t_le_T hN1
  have hgd : DifferentiableOn ℝ g (Ioc 0 T) := hg2.differentiableOn (by norm_num)
  have hM0 : ∀ s ∈ Icc 0 (m.t 1), ‖g s - g 0‖ ≤ C₁ / σ * m.t 1 ^ σ := by
    intro s hs
    rw [Real.norm_eq_abs]
    calc |g s - g 0| ≤ C₁ / σ * s ^ σ :=
          abs_sub_zero_le_of_deriv_rpow_bound hσ0 hg hgd (fun t ht => (hbound t ht).1) hs.1
            (hs.2.trans ht1T)
      _ ≤ C₁ / σ * m.t 1 ^ σ :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow hs.1 hs.2 hσ0.le) (by positivity)
  have hG : ∀ i, 1 ≤ i → i < k → ∀ s ∈ Icc (m.t i) (m.t (i + 1)),
      ‖iteratedDerivWithin 2 g (Ioc 0 T) s‖ ≤ C₂ * m.t i ^ (σ - 2) := by
    intro i hi1 hik s hs
    rw [Real.norm_eq_abs]
    have hti : 0 < m.t i := by
      simpa [m.t_zero] using m.t_lt_t (by omega : 0 < i) (by omega : i ≤ m.N)
    have hsT : s ≤ T := hs.2.trans (m.t_le_T (by omega))
    calc |iteratedDerivWithin 2 g (Ioc 0 T) s| ≤ C₂ * s ^ (σ - 2) :=
          (hbound s ⟨hti.trans_le hs.1, hsT⟩).2
      _ ≤ C₂ * m.t i ^ (σ - 2) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hti hs.1 (by linarith)) hC₂
  refine (am2_consistency hα0 m hg hg2 hk1 hk hu (M0 := C₁ / σ * m.t 1 ^ σ) hM0
    (G := fun i => C₂ * m.t i ^ (σ - 2)) hG).trans ?_
  have h0 : ab1Weight α m.t k 0 * (C₁ / σ * m.t 1 ^ σ) ≤
      C₁ / σ / Gamma (α + 1) * T ^ (α + σ) * (N : ℝ) ^ (-q) :=
    gradedMesh.ab1Weight_zero_mul_le hα0 hα1 hT hr hN hk1 hk (min_le_left _ _) (by positivity)
  have hrest : ∑ i ∈ Finset.Ico 1 k, ab1Weight α m.t k i * m.h i ^ 2 * (C₂ * m.t i ^ (σ - 2)) ≤
      C₂ * Cc * (N : ℝ) ^ (-q) := by
    have := hcells N hN k hk C₂ hC₂ (fun i => m.h i ^ 2 * (C₂ * m.t i ^ (σ - 2)))
      (fun i _ _ => le_of_eq (by push_cast; ring))
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at this
    calc ∑ i ∈ Finset.Ico 1 k, ab1Weight α m.t k i * m.h i ^ 2 * (C₂ * m.t i ^ (σ - 2))
        = ∑ i ∈ Finset.Ico 1 k, ab1Weight α m.t k i * (m.h i ^ 2 * (C₂ * m.t i ^ (σ - 2))) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ C₂ * Cc * (N : ℝ) ^ (-q) := this
  have h0' := mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ) ≤ 2)
  have hrest' := mul_le_mul_of_nonneg_left hrest (by norm_num : (0 : ℝ) ≤ 1 / 8)
  calc 2 * ab1Weight α m.t k 0 * (C₁ / σ * m.t 1 ^ σ) +
        1 / 8 * ∑ i ∈ Finset.Ico 1 k, ab1Weight α m.t k i * m.h i ^ 2 * (C₂ * m.t i ^ (σ - 2))
      ≤ 2 * (C₁ / σ / Gamma (α + 1) * T ^ (α + σ) * (N : ℝ) ^ (-q)) +
          1 / 8 * (C₂ * Cc * (N : ℝ) ^ (-q)) := by
        rw [mul_assoc 2]; exact add_le_add h0' hrest'
    _ = (2 * (C₁ / σ / Gamma (α + 1) * T ^ (α + σ)) + 1 / 8 * (C₂ * Cc)) * (N : ℝ) ^ (-q) := by
        ring

/-- **Lemma 7.1** for AB1: under the hypotheses of `graded_rates_pc` with `j = 1` only, so
that `g` need only be continuously differentiable on `(0, T]`, the AB1 nodal error on the
graded mesh is at most `C N^{-min(r(α + σ), 1)}`. -/
theorem graded_rates_ab1 (hα0 : 0 < α) (hα1 : α < 1) {σ r L C₁ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hr : 1 ≤ r) (hT : 0 < T) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, ∀ hN : N₀ ≤ N, ∀ hN0 : 0 < N,
      ∀ (f : ℝ → ℝ → ℝ) (u0 : ℝ) (u : ℝ → ℝ) (D : Set ℝ),
        IsVolterraSolution α T f u0 u →
        (∀ x ∈ D, ∀ y ∈ D, ∀ s, |f x s - f y s| ≤ L * |x - y|) →
        ContDiffOn ℝ 1 (fun s => f (u s) s) (Ioc 0 T) →
        (∀ t ∈ Ioc 0 T, |derivWithin (fun s => f (u s) s) (Ioc 0 T) t| ≤ C₁ * t ^ (σ - 1)) →
        (∀ n ≤ N, ab1Seq α (gradedMesh hT r (by linarith) N hN0).t f u0 n ∈ D ∧
          u ((gradedMesh hT r (by linarith) N hN0).t n) ∈ D) →
        ∀ n ≤ N, |ab1Seq α (gradedMesh hT r (by linarith) N hN0).t f u0 n -
            u ((gradedMesh hT r (by linarith) N hN0).t n)| ≤
          C * (N : ℝ) ^ (-min (r * (α + σ)) 1) := by
  obtain ⟨Cr, hCr0, hres⟩ :=
    gradedMesh.ab1Residual_le (C₁ := max C₁ 0) hα0 hα1 hσ0 hσ1 hT hr (le_max_right _ _)
  have hL : 0 < max L 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨4 * exp ((4 * max L 1) ^ (1 / α) * T) * Cr, 0, ?_⟩
  intro N _ hN0 f u0 u D hu hlip hg1 hbound hD
  set m := gradedMesh hT r (by linarith) N hN0 with hm
  obtain ⟨_, hg, hvol⟩ := hu
  have hlip' : ∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ max L 1 * ‖x - y‖ := by
    intro x hx y hy s
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hlip x hx y hy s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hbound' : ∀ t ∈ Ioc 0 T,
      |derivWithin (fun s => f (u s) s) (Ioc 0 T) t| ≤ max C₁ 0 * t ^ (σ - 1) := fun t ht =>
    (hbound t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg ht.1.le _))
  have hV0 : u (m.t 0) = u0 := by
    have := hvol 0 ⟨le_rfl, hT.le⟩
    simp only [intervalIntegral.integral_same, add_zero] at this
    rw [m.t_zero, this]
  have hVs : ∀ n, 1 ≤ n → n ≤ m.N → u (m.t n) =
      u0 + ab1Sum α m.t f (fun n => u (m.t n)) n +
        -ab1Residual α m.t (fun s => f (u s) s) u0 u n := by
    intro n _ _
    simp only [ab1Residual, ab1Sum]
    abel
  have hδ : ∀ n, 1 ≤ n → n ≤ m.N → ‖-ab1Residual α m.t (fun s => f (u s) s) u0 u n‖ ≤
      Cr * (N : ℝ) ^ (-min (r * (α + σ)) 1) := by
    intro n _ hn
    rw [norm_neg]
    exact hres N hN0 _ u u0 hg (hg1.differentiableOn (by norm_num)) hbound' n hn
      (hvol _ ⟨m.t_nonneg hn, m.t_le_T hn⟩)
  have hU := ab1Seq_isAB1Solution α m f u0
  intro n hn
  have key := convergence_of_consistency (ab1_zeroStable hα0 m f u0 hL hlip')
    (V := fun n => u (m.t n)) (fun n hn => (hD n hn).1) (fun n hn => (hD n hn).2) hU.1 hV0 hU.2
    hVs hδ (by positivity) n hn
  rw [Real.norm_eq_abs] at key
  calc _ ≤ _ := key
    _ = _ := by ring

/-- **Lemma 7.1** for AM2: under the hypotheses of `graded_rates_pc`, every AM2 solution on
the graded mesh whose values lie in `D` has nodal error at most `C N^{-min(r(α + σ), 2)}`. -/
theorem graded_rates_am2 (hα0 : 0 < α) (hα1 : α < 1) {σ r L C₁ C₂ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hr : 1 ≤ r) (hT : 0 < T) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, ∀ hN : N₀ ≤ N, ∀ hN0 : 0 < N,
      ∀ (f : ℝ → ℝ → ℝ) (u0 : ℝ) (u : ℝ → ℝ) (D : Set ℝ) (U : ℕ → ℝ),
        IsVolterraSolution α T f u0 u →
        (∀ x ∈ D, ∀ y ∈ D, ∀ s, |f x s - f y s| ≤ L * |x - y|) →
        ContDiffOn ℝ 2 (fun s => f (u s) s) (Ioc 0 T) →
        (∀ t ∈ Ioc 0 T, |derivWithin (fun s => f (u s) s) (Ioc 0 T) t| ≤ C₁ * t ^ (σ - 1) ∧
          |iteratedDerivWithin 2 (fun s => f (u s) s) (Ioc 0 T) t| ≤ C₂ * t ^ (σ - 2)) →
        IsAM2Solution α (gradedMesh hT r (by linarith) N hN0) f u0 U →
        (∀ n ≤ N, U n ∈ D ∧ u ((gradedMesh hT r (by linarith) N hN0).t n) ∈ D) →
        ∀ n ≤ N, |U n - u ((gradedMesh hT r (by linarith) N hN0).t n)| ≤
          C * (N : ℝ) ^ (-min (r * (α + σ)) 2) := by
  obtain ⟨Cr, hCr0, hres⟩ := gradedMesh.am2Residual_le (C₁ := max C₁ 0) (C₂ := max C₂ 0)
    hα0 hα1 hσ0 hσ1 hT hr (le_max_right _ _) (le_max_right _ _)
  have hL : 0 < max L 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨Cs, hCs⟩ := am2_zeroStable (E := ℝ) (T := T) hα0 hL (ρ := 1 / 2) (by norm_num)
    (by norm_num)
  have hstar : 0 < (Gamma (α + 2) / max L 1) ^ (1 / α) :=
    rpow_pos_of_pos (div_pos (Gamma_pos_of_pos (by linarith)) hL) _
  refine ⟨Cs * Cr, ⌈2 * T * r / (Gamma (α + 2) / max L 1) ^ (1 / α)⌉₊, ?_⟩
  intro N hN hN0 f u0 u D U hu hlip hg2 hbound hU hD
  set m := gradedMesh hT r (by linarith) N hN0 with hm
  obtain ⟨_, hg, hvol⟩ := hu
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hlip' : ∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ max L 1 * ‖x - y‖ := by
    intro x hx y hy s
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hlip x hx y hy s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hbound' : ∀ t ∈ Ioc 0 T,
      |derivWithin (fun s => f (u s) s) (Ioc 0 T) t| ≤ max C₁ 0 * t ^ (σ - 1) ∧
        |iteratedDerivWithin 2 (fun s => f (u s) s) (Ioc 0 T) t| ≤ max C₂ 0 * t ^ (σ - 2) :=
    fun t ht => ⟨(hbound t ht).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg ht.1.le _)),
      (hbound t ht).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg ht.1.le _))⟩
  -- The steps are below half the critical step for `N ≥ N₀`.
  have hsteps : ∀ i < m.N, m.h i ≤ 1 / 2 * (Gamma (α + 2) / max L 1) ^ (1 / α) := by
    intro i hi
    have h1 : m.h i ≤ T * r / N := gradedMesh.h_le hT (by linarith) hN0 hr hi
    have h2 := Nat.ceil_le.mp hN
    rw [div_le_iff₀ hstar] at h2
    calc m.h i ≤ T * r / N := h1
      _ ≤ 1 / 2 * (Gamma (α + 2) / max L 1) ^ (1 / α) := by
          rw [div_le_iff₀ hNpos]; linarith
  have hV0 : u (m.t 0) = u0 := by
    have := hvol 0 ⟨le_rfl, hT.le⟩
    simp only [intervalIntegral.integral_same, add_zero] at this
    rw [m.t_zero, this]
  have hVs : ∀ n, 1 ≤ n → n ≤ m.N → u (m.t n) =
      u0 + (am2Sum α m.t f (fun n => u (m.t n)) n + am2Weight α m.t n n • f (u (m.t n)) (m.t n)) +
        -am2Residual α m.t (fun s => f (u s) s) u0 u n := by
    intro n _ _
    simp only [am2Residual, am2Sum, Finset.sum_range_succ]
    abel
  have hδ : ∀ n, 1 ≤ n → n ≤ m.N → ‖-am2Residual α m.t (fun s => f (u s) s) u0 u n‖ ≤
      Cr * (N : ℝ) ^ (-min (r * (α + σ)) 2) := by
    intro n hn1 hn
    rw [norm_neg]
    exact hres N hN0 _ u u0 hg hg2 hbound' n hn1 hn (hvol _ ⟨m.t_nonneg hn, m.t_le_T hn⟩)
  have hUs : ∀ n, 1 ≤ n → n ≤ m.N →
      U n = u0 + (am2Sum α m.t f U n + am2Weight α m.t n n • f (U n) (m.t n)) :=
    fun n h1 h2 => (hU.2 n h1 h2).trans (add_assoc _ _ _)
  intro n hn
  have key := convergence_of_consistency (hCs m f u0 D hsteps hlip')
    (V := fun n => u (m.t n)) (fun n hn => (hD n hn).1) (fun n hn => (hD n hn).2) hU.1 hV0 hUs
    hVs hδ (by positivity) n hn
  rw [Real.norm_eq_abs] at key
  calc _ ≤ _ := key
    _ = _ := by ring

/-- **Lemma 7.1** for the predictor–corrector scheme. Let `f(·, t)` be `L`-Lipschitz on a
set `D` containing the computed values, their predictors and the exact values. Let the
forcing `g(t) = f(u(t), t)` be twice continuously differentiable on `(0, T]` and satisfy
`|g^{(j)}(t)| ≤ C_j t^{σ-j}` there for `j = 1, 2` and some `0 < σ ≤ 1`. On the graded mesh `t_n = T (n/N)^r`, `r ≥ 1`, for all
sufficiently large `N`, the maximum nodal error is at most
`C N^{-min(r(α + σ), 1 + α)}`, with `C` depending only on `T, r, α, σ, L, C₁, C₂`. -/
theorem graded_rates_pc (hα0 : 0 < α) (hα1 : α < 1) {σ r L C₁ C₂ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hr : 1 ≤ r) (hT : 0 < T) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, ∀ hN : N₀ ≤ N, ∀ hN0 : 0 < N,
      ∀ (f : ℝ → ℝ → ℝ) (u0 : ℝ) (u : ℝ → ℝ) (D : Set ℝ),
        IsVolterraSolution α T f u0 u →
        (∀ x ∈ D, ∀ y ∈ D, ∀ s, |f x s - f y s| ≤ L * |x - y|) →
        ContDiffOn ℝ 2 (fun s => f (u s) s) (Ioc 0 T) →
        (∀ t ∈ Ioc 0 T, |derivWithin (fun s => f (u s) s) (Ioc 0 T) t| ≤ C₁ * t ^ (σ - 1) ∧
          |iteratedDerivWithin 2 (fun s => f (u s) s) (Ioc 0 T) t| ≤ C₂ * t ^ (σ - 2)) →
        (∀ n ≤ N, pcSeq α (gradedMesh hT r (by linarith) N hN0).t f u0 n ∈ D ∧
          pcPredictor α (gradedMesh hT r (by linarith) N hN0).t f u0
            (pcSeq α (gradedMesh hT r (by linarith) N hN0).t f u0) n ∈ D ∧
          u ((gradedMesh hT r (by linarith) N hN0).t n) ∈ D) →
        ∀ n ≤ N, |pcSeq α (gradedMesh hT r (by linarith) N hN0).t f u0 n -
            u ((gradedMesh hT r (by linarith) N hN0).t n)| ≤
          C * (N : ℝ) ^ (-min (r * (α + σ)) (1 + α)) := by
  obtain ⟨C1, hC10, hres1⟩ :=
    gradedMesh.ab1Residual_le (C₁ := max C₁ 0) hα0 hα1 hσ0 hσ1 hT hr (le_max_right _ _)
  obtain ⟨C2, hC20, hres2⟩ := gradedMesh.am2Residual_le (C₁ := max C₁ 0) (C₂ := max C₂ 0)
    hα0 hα1 hσ0 hσ1 hT hr (le_max_right _ _) (le_max_right _ _)
  have hL : 0 < max L 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨Cs, hCs⟩ := pc_zeroStable (E := ℝ) (T := T) hα0 hL
  have hΓ2 : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
  refine ⟨Cs * (C2 + max L 1 * (T * r) ^ α / Gamma (α + 2) * C1), 0, ?_⟩
  intro N _ hN0 f u0 u D hu hlip hg2 hbound hD
  set m := gradedMesh hT r (by linarith) N hN0 with hm
  have hmN : m.N = N := rfl
  obtain ⟨_, hg, hvol⟩ := hu
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  set q1 := min (r * (α + σ)) 1 with hq1
  set q2 := min (r * (α + σ)) 2 with hq2
  set qp := min (r * (α + σ)) (1 + α) with hqp
  have hbound' : ∀ t ∈ Ioc 0 T,
      |derivWithin (fun s => f (u s) s) (Ioc 0 T) t| ≤ max C₁ 0 * t ^ (σ - 1) ∧
        |iteratedDerivWithin 2 (fun s => f (u s) s) (Ioc 0 T) t| ≤ max C₂ 0 * t ^ (σ - 2) :=
    fun t ht => ⟨(hbound t ht).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg ht.1.le _)),
      (hbound t ht).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg ht.1.le _))⟩
  -- Extend each `f(·, s)` from `D` to a `max L 1`-Lipschitz function `f'(·, s)` on `ℝ`.
  -- The computed values, their predictors and the exact nodal values lie in `D`, where
  -- `f' = f`, so `f'` defines the same scheme and the same residuals.
  have hext : ∀ s, ∃ φ : ℝ → ℝ,
      LipschitzWith (Real.toNNReal (max L 1)) φ ∧ EqOn (fun x => f x s) φ D := by
    intro s
    apply LipschitzOnWith.extend_real
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.coe_toNNReal _ hL.le, Real.dist_eq, Real.dist_eq]
    exact (hlip x hx y hy s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  choose F hFlip hFeq using hext
  set f' : ℝ → ℝ → ℝ := fun x s => F s x with hf'
  have hf'eq : ∀ x ∈ D, ∀ s, f' x s = f x s := fun x hx s => (hFeq s hx).symm
  have hlip' : ∀ x ∈ (univ : Set ℝ), ∀ y ∈ (univ : Set ℝ), ∀ s,
      ‖f' x s - f' y s‖ ≤ max L 1 * ‖x - y‖ := by
    intro x _ y _ s
    have := (hFlip s).dist_le_mul x y
    rwa [Real.coe_toNNReal _ hL.le, Real.dist_eq, Real.dist_eq] at this
  set U := pcSeq α m.t f u0 with hUdef
  have hU : IsPCSolution α m f u0 U := pcSeq_isPCSolution α m f u0
  -- `f'` and `f` agree along the computed values and the exact nodal values.
  have hUD : ∀ i ≤ N, f' (U i) (m.t i) = f (U i) (m.t i) := fun i hi =>
    hf'eq _ (hD i hi).1 _
  have huD : ∀ i ≤ N, f' (u (m.t i)) (m.t i) = f (u (m.t i)) (m.t i) := fun i hi =>
    hf'eq _ (hD i hi).2.2 _
  have hab1U : ∀ n ≤ N, ab1Sum α m.t f' U n = ab1Sum α m.t f U n := fun n hn =>
    Finset.sum_congr rfl fun i hi => by
      rw [hUD i (by have := Finset.mem_range.mp hi; omega)]
  have ham2U : ∀ n ≤ N, am2Sum α m.t f' U n = am2Sum α m.t f U n := fun n hn =>
    Finset.sum_congr rfl fun i hi => by
      rw [hUD i (by have := Finset.mem_range.mp hi; omega)]
  have hUs : ∀ n, 1 ≤ n → n ≤ m.N → U n = u0 + (am2Sum α m.t f' U n +
      am2Weight α m.t n n • f' (pcPredictor α m.t f' u0 U n) (m.t n)) := by
    intro n h1 h2
    have hP : pcPredictor α m.t f' u0 U n = pcPredictor α m.t f u0 U n := by
      simp only [pcPredictor, hab1U n h2]
    rw [hP, ham2U n h2, hf'eq _ (hD n h2).2.1]
    exact (hU.2 n h1 h2).trans (add_assoc _ _ _)
  -- Consistency of the exact nodal values for the scheme with `f'`.
  have hpred : ∀ n, u (m.t n) + ab1Residual α m.t (fun s => f' (u s) s) u0 u n =
      pcPredictor α m.t f' u0 (fun n => u (m.t n)) n := by
    intro n
    simp only [ab1Residual, pcPredictor, ab1Sum]
    abel
  have hV0 : u (m.t 0) = u0 := by
    have := hvol 0 ⟨le_rfl, hT.le⟩
    simp only [intervalIntegral.integral_same, add_zero] at this
    rw [m.t_zero, this]
  have hVs : ∀ n, 1 ≤ n → n ≤ m.N → u (m.t n) =
      u0 + (am2Sum α m.t f' (fun n => u (m.t n)) n +
        am2Weight α m.t n n • f' (pcPredictor α m.t f' u0 (fun n => u (m.t n)) n) (m.t n)) +
        -pcResidual α m.t f' u0 u n := by
    intro n _ _
    rw [← hpred n]
    simp only [pcResidual, am2Sum]
    abel
  -- The residual bound.
  have hδ : ∀ n, 1 ≤ n → n ≤ m.N → ‖-pcResidual α m.t f' u0 u n‖ ≤
      (C2 + max L 1 * (T * r) ^ α / Gamma (α + 2) * C1) * (N : ℝ) ^ (-qp) := by
    intro n hn1 hn
    rw [norm_neg]
    have hpc := pc_consistency hα0 m f' u0 u hlip' hn1 hn (mem_univ _) (mem_univ _)
    have ham2 : am2Residual α m.t (fun s => f' (u s) s) u0 u n =
        am2Residual α m.t (fun s => f (u s) s) u0 u n := by
      simp only [am2Residual]
      congr 2
      exact Finset.sum_congr rfl fun i hi => by
        rw [huD i (by have := Finset.mem_range.mp hi; omega)]
    have hab1 : ab1Residual α m.t (fun s => f' (u s) s) u0 u n =
        ab1Residual α m.t (fun s => f (u s) s) u0 u n := by
      simp only [ab1Residual]
      congr 2
      exact Finset.sum_congr rfl fun i hi => by
        rw [huD i (by have := Finset.mem_range.mp hi; omega)]
    rw [ham2, hab1] at hpc
    have hR2 := hres2 N hN0 _ u u0 hg hg2 hbound' n hn1 hn (hvol _ ⟨m.t_nonneg hn, m.t_le_T hn⟩)
    have hR1 := hres1 N hN0 _ u u0 hg (hg2.differentiableOn (by norm_num))
      (fun t ht => (hbound' t ht).1) n hn (hvol _ ⟨m.t_nonneg hn, m.t_le_T hn⟩)
    have hq2p : (N : ℝ) ^ (-q2) ≤ (N : ℝ) ^ (-qp) :=
      rpow_le_rpow_of_exponent_le hN1 (neg_le_neg (min_le_min le_rfl (by linarith)))
    have hq1p : (N : ℝ) ^ (-α) * (N : ℝ) ^ (-q1) ≤ (N : ℝ) ^ (-qp) := by
      rw [← rpow_add hNpos]
      apply rpow_le_rpow_of_exponent_le hN1
      have : qp ≤ α + q1 := by
        rw [hqp, hq1, ← min_add_add_left]
        exact min_le_min (by linarith) (by linarith)
      linarith
    have hh0 : 0 ≤ m.h (n - 1) := (m.h_pos (by omega)).le
    have hpow : m.h (n - 1) ^ α ≤ (T * r) ^ α * (N : ℝ) ^ (-α) := by
      calc m.h (n - 1) ^ α ≤ (T * r / N) ^ α :=
            rpow_le_rpow hh0 (gradedMesh.h_le hT (by linarith) hN0 hr (by omega)) hα0.le
        _ = (T * r) ^ α * (N : ℝ) ^ (-α) := by
            rw [div_rpow (by positivity) hNpos.le, rpow_neg hNpos.le, div_eq_mul_inv]
    have hterm : max L 1 * m.h (n - 1) ^ α / Gamma (α + 2) *
        ‖ab1Residual α m.t (fun s => f (u s) s) u0 u n‖ ≤
        max L 1 * (T * r) ^ α / Gamma (α + 2) * C1 * (N : ℝ) ^ (-qp) := by
      calc max L 1 * m.h (n - 1) ^ α / Gamma (α + 2) *
            ‖ab1Residual α m.t (fun s => f (u s) s) u0 u n‖
          ≤ max L 1 * ((T * r) ^ α * (N : ℝ) ^ (-α)) / Gamma (α + 2) *
              (C1 * (N : ℝ) ^ (-q1)) := by
            apply mul_le_mul _ hR1 (norm_nonneg _) (by positivity)
            apply div_le_div_of_nonneg_right _ hΓ2.le
            exact mul_le_mul_of_nonneg_left hpow hL.le
        _ = max L 1 * (T * r) ^ α / Gamma (α + 2) * C1 *
              ((N : ℝ) ^ (-α) * (N : ℝ) ^ (-q1)) := by ring
        _ ≤ max L 1 * (T * r) ^ α / Gamma (α + 2) * C1 * (N : ℝ) ^ (-qp) :=
            mul_le_mul_of_nonneg_left hq1p (by positivity)
    calc ‖pcResidual α m.t f' u0 u n‖
        ≤ ‖am2Residual α m.t (fun s => f (u s) s) u0 u n‖ + max L 1 * m.h (n - 1) ^ α /
            Gamma (α + 2) * ‖ab1Residual α m.t (fun s => f (u s) s) u0 u n‖ := hpc
      _ ≤ C2 * (N : ℝ) ^ (-qp) + max L 1 * (T * r) ^ α / Gamma (α + 2) * C1 * (N : ℝ) ^ (-qp) :=
          add_le_add (hR2.trans (mul_le_mul_of_nonneg_left hq2p hC20)) hterm
      _ = (C2 + max L 1 * (T * r) ^ α / Gamma (α + 2) * C1) * (N : ℝ) ^ (-qp) := by ring
  have hε : 0 ≤ (C2 + max L 1 * (T * r) ^ α / Gamma (α + 2) * C1) * (N : ℝ) ^ (-qp) := by
    have : 0 ≤ T * r := by nlinarith
    positivity
  intro n hn
  have key := convergence_of_consistency (hCs m f' u0 univ hlip')
    (U := U) (V := fun n => u (m.t n)) (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
    (fun _ _ => ⟨mem_univ _, mem_univ _⟩) hU.1 hV0 hUs hVs hδ hε n hn
  rw [Real.norm_eq_abs] at key
  calc _ ≤ _ := key
    _ = _ := by ring

end CaputoDiffEq
