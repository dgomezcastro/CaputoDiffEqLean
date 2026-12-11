import CaputoDiffEq.Consistency

/-!
# From a defect bound to an error bound

The error bounds of Corollary 8.4 and Theorem F.1 share one argument. Let
`Û(t) = u₀ + ∫₀ᵗ K_α(t - s) Ĝ(s) ds` for some forcing approximation `Ĝ`. If
`|f(Û(s), s) - Ĝ(s)| ≤ D` and `f(·, s)` is `L_u`-Lipschitz, then `|Û - u|` satisfies a
Volterra inequality, and Lemma A.1 gives `‖Û - u‖_∞ ≤ E_α(L_u T^α) K_{α+1}(T) D`.

* `volterra_defect_error` proves this bound from Lemma A.1 (`fractional_gronwall`) and
  the monotonicity of `E_α` (`mittagLeffler_le_mittagLeffler`), both stated only.
* `Mesh.exists_cell` finds the cell containing a time in `[0, T)`.
* `integral_kernel_piecewise` shows that integrating a piecewise constant forcing
  against `K_α(t_k - s)` gives the AB1 sum, so the continuous AB1 approximation
  agrees with the AB1 values at the nodes.
-/

open Real Set Finset MeasureTheory

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

lemma mittagLeffler_nonneg (hα : 0 < α) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ mittagLeffler α z :=
  tsum_nonneg fun j => div_nonneg (pow_nonneg hz j)
    (Gamma_pos_of_pos (by have := mul_nonneg (Nat.cast_nonneg j) hα.le; linarith)).le

/-- The Mittag-Leffler function is nondecreasing on `[0, ∞)`.

Stated only: the series is compared term by term, which needs its summability, and
summability rests on the growth of `Γ(1 + jα)`. -/
theorem mittagLeffler_le_mittagLeffler (hα : 0 < α) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    mittagLeffler α x ≤ mittagLeffler α y := by
  sorry

/-- **Defect to error.** Let `u` solve the Volterra equation and let
`Û(t) = u₀ + ∫₀ᵗ K_α(t - s) Ĝ(s) ds` be continuous on `[0, T]`. If `f(·, s)` is
`L_u`-Lipschitz on a set `D` containing the ranges of `u` and `Û`, and
`|f(Û(s), s) - Ĝ(s)| ≤ D_max` for `0 < s < T`, then
`‖Û - u‖_{L^∞(0,T)} ≤ E_α(L_u T^α) K_{α+1}(T) D_max`. -/
theorem volterra_defect_error [CompleteSpace E] (hα0 : 0 < α) (hα1 : α < 1) {Lu Dm : ℝ}
    (hLu : 0 ≤ Lu) (hDm : 0 ≤ Dm) {f : E → ℝ → E} {u0 : E} {u Uhat Ghat : ℝ → E} {D : Set E}
    (hu : IsVolterraSolution α T f u0 u) (hUc : ContinuousOn Uhat (Icc 0 T))
    (hGint : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun s => kernel α (t - s) • Ghat s) volume 0 t)
    (hUhat : ∀ t ∈ Icc 0 T, Uhat t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • Ghat s)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ Lu * ‖x - y‖)
    (huD : ∀ t ∈ Icc 0 T, u t ∈ D) (hUD : ∀ t ∈ Icc 0 T, Uhat t ∈ D)
    (hdefect : ∀ s ∈ Ioo 0 T, ‖f (Uhat s) s - Ghat s‖ ≤ Dm) :
    ∀ t ∈ Icc 0 T, ‖Uhat t - u t‖ ≤ mittagLeffler α (Lu * T ^ α) * kernelInt α T * Dm := by
  obtain ⟨huc, hgc, hvol⟩ := hu
  set e : ℝ → ℝ := fun t => ‖Uhat t - u t‖ with he
  have hec : ContinuousOn e (Icc 0 T) := (hUc.sub huc).norm
  have hineq : ∀ t ∈ Icc 0 T,
      e t ≤ Dm * kernelInt α t + Lu * ∫ s in (0 : ℝ)..t, e s * kernel α (t - s) := by
    intro t ht
    have hsub : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    have hK : IntervalIntegrable (fun s => kernel α (t - s)) volume 0 t :=
      intervalIntegrable_kernel hα0 t 0 t
    have hg : IntervalIntegrable (fun s => kernel α (t - s) • f (u s) s) volume 0 t :=
      hK.smul_continuousOn (hgc.mono hsub)
    have hdiff : Uhat t - u t =
        ∫ s in (0 : ℝ)..t, (kernel α (t - s) • Ghat s - kernel α (t - s) • f (u s) s) := by
      rw [hUhat t ht, hvol t ht, add_sub_add_left_eq_sub,
        intervalIntegral.integral_sub (hGint t ht) hg]
    have hrhs : IntervalIntegrable (fun s => kernel α (t - s) * (Dm + Lu * e s)) volume 0 t :=
      hK.mul_continuousOn (continuousOn_const.add (continuousOn_const.mul (hec.mono hsub)))
    have hes : IntervalIntegrable (fun s => e s * kernel α (t - s)) volume 0 t :=
      hK.continuousOn_mul (hec.mono hsub)
    calc e t = ‖∫ s in (0 : ℝ)..t,
          (kernel α (t - s) • Ghat s - kernel α (t - s) • f (u s) s)‖ := by
            simp only [he]
            rw [hdiff]
      _ ≤ ∫ s in (0 : ℝ)..t, ‖kernel α (t - s) • Ghat s - kernel α (t - s) • f (u s) s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, kernel α (t - s) * (Dm + Lu * e s) := by
          apply intervalIntegral.integral_mono_on_of_le_Ioo ht.1 ((hGint t ht).sub hg).norm hrhs
          intro s hs
          have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
          have hK0 := kernel_nonneg hα0 (by linarith [hs.2] : 0 ≤ t - s)
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hK0]
          apply mul_le_mul_of_nonneg_left _ hK0
          calc ‖Ghat s - f (u s) s‖
              ≤ ‖Ghat s - f (Uhat s) s‖ + ‖f (Uhat s) s - f (u s) s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ Dm + Lu * e s := by
                apply add_le_add
                · rw [norm_sub_rev]
                  exact hdefect s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
                · exact hlip _ (hUD s hsT) _ (huD s hsT) s hsT
      _ = Dm * kernelInt α t + Lu * ∫ s in (0 : ℝ)..t, e s * kernel α (t - s) := by
          have hsplit : (fun s => kernel α (t - s) * (Dm + Lu * e s)) =
              fun s => Dm * kernel α (t - s) + Lu * (e s * kernel α (t - s)) := by
            funext s
            ring
          rw [hsplit, intervalIntegral.integral_add (hK.const_mul Dm) (hes.const_mul Lu),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_kernel hα0 0 t t, sub_zero, sub_self, kernelInt_zero hα0, sub_zero]
  have ha : MonotoneOn (fun t => Dm * kernelInt α t) (Icc 0 T) := fun x hx y _ hxy =>
    mul_le_mul_of_nonneg_left (kernelInt_le_kernelInt hα0 hx.1 hxy) hDm
  have hgron := fractional_gronwall hα0 hα1 (u := e) (a := fun t => Dm * kernelInt α t)
    (g := fun _ => Lu) hec (fun t _ => norm_nonneg _) ha
    (fun t ht => mul_nonneg hDm (kernelInt_nonneg hα0 ht.1)) monotoneOn_const (fun _ _ => hLu)
    hineq
  intro t ht
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hEt := mittagLeffler_nonneg hα0 (mul_nonneg hLu (rpow_nonneg ht.1 α))
  have hEle : mittagLeffler α (Lu * t ^ α) ≤ mittagLeffler α (Lu * T ^ α) :=
    mittagLeffler_le_mittagLeffler hα0 (mul_nonneg hLu (rpow_nonneg ht.1 α))
      (mul_le_mul_of_nonneg_left (rpow_le_rpow ht.1 ht.2 hα0.le) hLu)
  have hKle := kernelInt_le_kernelInt hα0 ht.1 ht.2
  calc ‖Uhat t - u t‖ = e t := rfl
    _ ≤ Dm * kernelInt α t * mittagLeffler α (Lu * t ^ α) := hgron t ht
    _ = Dm * (kernelInt α t * mittagLeffler α (Lu * t ^ α)) := by ring
    _ ≤ Dm * (kernelInt α T * mittagLeffler α (Lu * T ^ α)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hKle hEle hEt (kernelInt_nonneg hα0 hT0)) hDm
    _ = mittagLeffler α (Lu * T ^ α) * kernelInt α T * Dm := by ring

/-- Every time in `[0, T)` lies in some cell `[t_i, t_{i+1})`. -/
lemma Mesh.exists_cell (m : Mesh T) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s < T) :
    ∃ i < m.N, s ∈ Ico (m.t i) (m.t (i + 1)) := by
  classical
  have hex : ∃ j, s < m.t j := ⟨m.N, by rw [m.t_last]; exact hsT⟩
  set j := Nat.find hex with hjdef
  have hj : s < m.t j := Nat.find_spec hex
  have hjN : j ≤ m.N := Nat.find_min' hex (by rw [m.t_last]; exact hsT)
  have hj0 : j ≠ 0 := by
    intro h
    rw [h, m.t_zero] at hj
    linarith
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  refine ⟨i, by omega, not_lt.mp (Nat.find_min hex (by omega)), ?_⟩
  rw [← hi]
  exact hj

/-- Integrating a forcing that equals `G_i` on each cell `[t_i, t_{i+1})` against
`K_α(t_k - s)` gives the AB1 sum `∑_{i<k} A_{k,i} G_i`. -/
theorem integral_kernel_piecewise [CompleteSpace E] (hα : 0 < α) (m : Mesh T)
    {Gbar : ℝ → E} {G : ℕ → E}
    (hGbar : ∀ i < m.N, ∀ s ∈ Ico (m.t i) (m.t (i + 1)), Gbar s = G i) {k : ℕ}
    (hk : k ≤ m.N) :
    ∫ s in (0 : ℝ)..m.t k, kernel α (m.t k - s) • Gbar s =
      ∑ i ∈ range k, ab1Weight α m.t k i • G i := by
  have hle : ∀ i < k, m.t i ≤ m.t (i + 1) := fun i hi => (m.lt_succ i (by omega)).le
  have hconst : ∀ i < k, IntervalIntegrable (fun s => kernel α (m.t k - s) • G i) volume
      (m.t i) (m.t (i + 1)) := fun i _ =>
    (intervalIntegrable_kernel hα _ _ _).smul_continuousOn continuousOn_const
  have hint : ∀ i < k, IntervalIntegrable (fun s => kernel α (m.t k - s) • Gbar s) volume
      (m.t i) (m.t (i + 1)) := by
    intro i hi
    have h := hconst i hi
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (hle i hi)] at h ⊢
    refine h.congr_fun (fun s hs => ?_) measurableSet_Ioo
    simp only
    rw [hGbar i (by omega) s ⟨hs.1.le, hs.2⟩]
  rw [← m.t_zero, ← intervalIntegral.sum_integral_adjacent_intervals hint]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [ab1Weight_eq_integral hα, ← intervalIntegral.integral_smul_const]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) (m.t (i + 1)))]
    with s hs hsI
  rw [uIoc_of_le (hle i hi')] at hsI
  rw [hGbar i (by omega) s ⟨hsI.1.le, lt_of_le_of_ne hsI.2 hs⟩]

end CaputoDiffEq
