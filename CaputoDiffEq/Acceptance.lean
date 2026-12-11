import CaputoDiffEq.Adaptive

/-!
# The predictor–corrector acceptance test (Appendix F)

Theorem F.1 has three parts, formalized as follows.

* Error bounds: `pc_error_bound` proves `‖Û - u‖_∞ ≤ C_T D_max` and
  `max_i |U_i - u(t_i)| ≤ d_max + C_T D_max`, with `C_T = K_{α+1}(T) E_α(L_u T^α)`, from
  `volterra_defect_error`. The defect bound `|f(Û(s), s) - (I_h G)(s)| ≤ D_i` on each cell
  is a hypothesis; the manuscript derives it from the computable indicator (F.1).
* Tolerance: `pc_acceptance_tolerance` shows that the two tests (F.2) give
  `d_max + C_T D_max ≤ tol`, and `pc_acceptance_error` combines this with the error
  bounds.
* Finite acceptance: `halving_accepts` shows that halving finds an acceptable step,
  `acceptance_terminates` that the accepted steps reach `T`, `pc_trials_pass` that every
  short enough trial passes both tests, and `pc_acceptance_terminates` combines them.
-/

open Real Set Filter Topology MeasureTheory

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

/-- **Theorem F.1**, error bounds. Let `Û(t) = u₀ + ∫₀ᵗ K_α(t - s) Ĝ(s) ds` be the
continuous PC approximation (7.5), with `Ĝ = I_h G`. Suppose `f(·, s)` is `L_u`-Lipschitz
on a set containing the ranges of `u` and `Û`, that `|f(Û(s), s) - Ĝ(s)| ≤ D_max` on every
cell, and that the nodal discrepancies `d_i = |Û(t_i) - U_i|` are at most `d_max`. Then
`‖Û - u‖_∞ ≤ C_T D_max` and `|U_i - u(t_i)| ≤ d_max + C_T D_max`. -/
theorem pc_error_bound [CompleteSpace E] {Lu Dmax dmax : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hLu : 0 ≤ Lu) (hD : 0 ≤ Dmax) (m : Mesh T) {f : E → ℝ → E} {u0 : E}
    {u Uhat Ghat : ℝ → E} {U : ℕ → E} {D : Set E} (hu : IsVolterraSolution α T f u0 u)
    (hUc : ContinuousOn Uhat (Icc 0 T))
    (hGint : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun s => kernel α (t - s) • Ghat s) volume 0 t)
    (hUhat : ∀ t ∈ Icc 0 T, Uhat t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • Ghat s)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ Lu * ‖x - y‖)
    (huD : ∀ t ∈ Icc 0 T, u t ∈ D) (hUD : ∀ t ∈ Icc 0 T, Uhat t ∈ D)
    (hdefect : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)), ‖f (Uhat s) s - Ghat s‖ ≤ Dmax)
    (hd : ∀ i ≤ m.N, ‖Uhat (m.t i) - U i‖ ≤ dmax) :
    (∀ t ∈ Icc 0 T, ‖Uhat t - u t‖ ≤ kernelInt α T * mittagLeffler α (Lu * T ^ α) * Dmax) ∧
    ∀ i ≤ m.N, ‖U i - u (m.t i)‖ ≤ dmax + kernelInt α T * mittagLeffler α (Lu * T ^ α) * Dmax := by
  have hcont : ∀ t ∈ Icc 0 T,
      ‖Uhat t - u t‖ ≤ kernelInt α T * mittagLeffler α (Lu * T ^ α) * Dmax := by
    intro t ht
    have h := volterra_defect_error hα0 hα1 hLu hD hu hUc hGint hUhat hlip huD hUD
      (fun s hs => by
        obtain ⟨i, hi, hsi⟩ := m.exists_cell hs.1.le hs.2
        exact hdefect i hi s ⟨hsi.1, hsi.2.le⟩) t ht
    calc ‖Uhat t - u t‖ ≤ mittagLeffler α (Lu * T ^ α) * kernelInt α T * Dmax := h
      _ = kernelInt α T * mittagLeffler α (Lu * T ^ α) * Dmax := by ring
  refine ⟨hcont, fun i hi => ?_⟩
  calc ‖U i - u (m.t i)‖ ≤ ‖U i - Uhat (m.t i)‖ + ‖Uhat (m.t i) - u (m.t i)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ dmax + kernelInt α T * mittagLeffler α (Lu * T ^ α) * Dmax := by
        apply add_le_add
        · rw [norm_sub_rev]
          exact hd i hi
        · exact hcont (m.t i) ⟨m.t_nonneg hi, m.t_le_T hi⟩

/-- **Theorem F.1**, tolerance. Let `D_max ≤ H_max + L_u d_max`, as for
`D_i = H_i + L_u max(d_i, d_{i+1})`. If the accepted steps pass both tests (F.2),
`d ≤ tol / (2(1 + C_T L_u))` and `C_T H ≤ tol/2`, then `d_max + C_T D_max ≤ tol`. -/
theorem pc_acceptance_tolerance {CT Lu tol dmax Hmax Dmax : ℝ} (hCT : 0 ≤ CT) (hLu : 0 ≤ Lu)
    (hDH : Dmax ≤ Hmax + Lu * dmax) (hd : dmax ≤ tol / (2 * (1 + CT * Lu)))
    (hH : CT * Hmax ≤ tol / 2) :
    dmax + CT * Dmax ≤ tol := by
  have hpos : 0 < 2 * (1 + CT * Lu) := by
    have := mul_nonneg hCT hLu
    linarith
  have h1 : dmax * (2 * (1 + CT * Lu)) ≤ tol := (le_div_iff₀ hpos).mp hd
  have h2 : CT * Dmax ≤ CT * (Hmax + Lu * dmax) := mul_le_mul_of_nonneg_left hDH hCT
  nlinarith [h1, h2, hH]

/-- **Theorem F.1**, guaranteed accuracy. Under the hypotheses of `pc_error_bound`, if
`D_max ≤ H_max + L_u d_max` and the accepted steps pass both tests (F.2), then both `Û`
and the PC nodal values have absolute error at most `tol`. -/
theorem pc_acceptance_error [CompleteSpace E] {Lu Dmax dmax Hmax tol : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hLu : 0 ≤ Lu) (hD : 0 ≤ Dmax) (hd0 : 0 ≤ dmax) (m : Mesh T)
    {f : E → ℝ → E} {u0 : E} {u Uhat Ghat : ℝ → E} {U : ℕ → E} {D : Set E}
    (hu : IsVolterraSolution α T f u0 u) (hUc : ContinuousOn Uhat (Icc 0 T))
    (hGint : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun s => kernel α (t - s) • Ghat s) volume 0 t)
    (hUhat : ∀ t ∈ Icc 0 T, Uhat t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • Ghat s)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ Lu * ‖x - y‖)
    (huD : ∀ t ∈ Icc 0 T, u t ∈ D) (hUD : ∀ t ∈ Icc 0 T, Uhat t ∈ D)
    (hdefect : ∀ i < m.N, ∀ s ∈ Icc (m.t i) (m.t (i + 1)), ‖f (Uhat s) s - Ghat s‖ ≤ Dmax)
    (hd : ∀ i ≤ m.N, ‖Uhat (m.t i) - U i‖ ≤ dmax) (hDH : Dmax ≤ Hmax + Lu * dmax)
    (htest_d : dmax ≤ tol / (2 * (1 + kernelInt α T * mittagLeffler α (Lu * T ^ α) * Lu)))
    (htest_H : kernelInt α T * mittagLeffler α (Lu * T ^ α) * Hmax ≤ tol / 2) :
    (∀ t ∈ Icc 0 T, ‖Uhat t - u t‖ ≤ tol) ∧ ∀ i ≤ m.N, ‖U i - u (m.t i)‖ ≤ tol := by
  have hT0 : 0 ≤ T := m.T_nonneg
  have hCT : 0 ≤ kernelInt α T * mittagLeffler α (Lu * T ^ α) :=
    mul_nonneg (kernelInt_nonneg hα0 hT0)
      (mittagLeffler_nonneg hα0 (mul_nonneg hLu (rpow_nonneg hT0 α)))
  have htol := pc_acceptance_tolerance hCT hLu hDH htest_d htest_H
  obtain ⟨hcont, hnode⟩ :=
    pc_error_bound hα0 hα1 hLu hD m hu hUc hGint hUhat hlip huD hUD hdefect hd
  exact ⟨fun t ht => (hcont t ht).trans (by linarith),
    fun i hi => (hnode i hi).trans htol⟩

/-- Halving finds an acceptable step. If every trial length in `(0, δ]` passes, halving a
trial length `L > 0` reaches a passing length `L/2^j`, and the first passing length is at
least `min(L, δ/2)`. -/
theorem halving_accepts {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) {pass : ℝ → Prop}
    (hpass : ∀ h, 0 < h → h ≤ δ → pass h) :
    ∃ j : ℕ, pass (L / 2 ^ j) ∧ (∀ i < j, ¬ pass (L / 2 ^ i)) ∧ min L (δ / 2) ≤ L / 2 ^ j := by
  classical
  have hex : ∃ j : ℕ, pass (L / 2 ^ j) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (L / δ) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨n, hpass _ (by positivity) ?_⟩
    rw [div_lt_iff₀ hδ] at hn
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, div_one]
    exact min_le_left _ _
  · obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hfail := Nat.find_min hex (show i < Nat.find hex by omega)
    have hgt : δ < L / 2 ^ i := by
      by_contra hle
      exact hfail (hpass _ (by positivity) (not_lt.mp hle))
    rw [hi, pow_succ, ← div_div]
    exact (min_le_right _ _).trans (by linarith)

/-- The accepted steps reach `T`. Let `t_{k+1} = t_k + h_k` with `h_k > 0`, where `h_k` is
accepted after halving a trial length `L_k`, so that `h_k ≥ min(L_k, δ/2)`. If the first
trial length is `L_0 = T` and each later one satisfies `L_{k+1} ≥ min(T - t_{k+1}, h_k)`,
then the times reach `T` after at most `⌈2T/δ⌉` accepted steps. -/
theorem acceptance_terminates {δ : ℝ} (hδ : 0 < δ) {t h L : ℕ → ℝ} (ht0 : t 0 = 0)
    (hstep : ∀ k, t (k + 1) = t k + h k) (hpos : ∀ k, 0 < h k) (hL0 : L 0 = T)
    (hLnext : ∀ k, t (k + 1) < T → min (T - t (k + 1)) (h k) ≤ L (k + 1))
    (hacc : ∀ k, t k < T → min (L k) (δ / 2) ≤ h k) :
    ∃ k ≤ ⌈T / (δ / 2)⌉₊, T ≤ t k := by
  have claim : ∀ k, t k < T → min (T - t k) (δ / 2) ≤ h k := by
    intro k
    induction k with
    | zero =>
      intro h0
      have := hacc 0 h0
      rw [hL0] at this
      rwa [ht0, sub_zero]
    | succ j ih =>
      intro hj1
      have hjT : t j < T := by
        have := hstep j
        have := hpos j
        linarith
      have hδj : δ / 2 ≤ h j := by
        have hj := ih hjT
        rcases le_total (T - t j) (δ / 2) with hle | hle
        · rw [min_eq_left hle] at hj
          have := hstep j
          linarith
        · rwa [min_eq_right hle] at hj
      refine le_trans (le_min ?_ (min_le_right _ _)) (hacc (j + 1) hj1)
      calc min (T - t (j + 1)) (δ / 2) ≤ min (T - t (j + 1)) (h j) := min_le_min le_rfl hδj
        _ ≤ L (j + 1) := hLnext j hj1
  apply reaches_of_step_ge (by positivity) ht0
  intro k hk
  have hc := claim k hk
  rw [hstep k]
  rcases le_total (T - t k) (δ / 2) with hle | hle
  · rw [min_eq_left hle] at hc
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right hle] at hc
    exact (min_le_right _ _).trans (by linarith)

/-- Short trials pass both tests. There is `δ > 0` such that for every `h ∈ (0, δ]`,
`2M h^α/Γ(2+α) < tol/(2(1 + C_T L_u))` and
`C_T (2 L_u M K_{α+1}(h/2) + L_t h/2) < tol/2`. These are the bounds on `d_k` and
`H_{k-1}` that (7.6) gives for a trial of length `h`. -/
theorem pc_trials_pass {M Lu Lt CT tol : ℝ} (hα : 0 < α) (htol : 0 < tol) (hCT : 0 ≤ CT)
    (hLu : 0 ≤ Lu) :
    ∃ δ > 0, ∀ h, 0 < h → h ≤ δ →
      2 * M * h ^ α / Gamma (2 + α) < tol / (2 * (1 + CT * Lu)) ∧
      CT * (2 * Lu * M * kernelInt α (h / 2) + Lt * h / 2) < tol / 2 := by
  have hpos : 0 < 2 * (1 + CT * Lu) := by
    have := mul_nonneg hCT hLu
    linarith
  have hc1 : Continuous (fun h : ℝ => 2 * M * h ^ α / Gamma (2 + α)) :=
    (continuous_const.mul (continuous_rpow_const hα.le)).div_const _
  have hk : Continuous (fun h : ℝ => kernelInt α (h / 2)) :=
    ((continuous_rpow_const hα.le).comp (continuous_id.div_const 2)).div_const _
  have hc2 : Continuous (fun h : ℝ => CT * (2 * Lu * M * kernelInt α (h / 2) + Lt * h / 2)) :=
    continuous_const.mul ((continuous_const.mul hk).add
      ((continuous_const.mul continuous_id).div_const 2))
  have h1 : ∀ᶠ h in 𝓝 (0 : ℝ), 2 * M * h ^ α / Gamma (2 + α) < tol / (2 * (1 + CT * Lu)) :=
    hc1.continuousAt.eventually_lt continuousAt_const (by
      simp only [zero_rpow hα.ne', mul_zero, zero_div]
      exact div_pos htol hpos)
  have h2 : ∀ᶠ h in 𝓝 (0 : ℝ),
      CT * (2 * Lu * M * kernelInt α (h / 2) + Lt * h / 2) < tol / 2 :=
    hc2.continuousAt.eventually_lt continuousAt_const (by
      simp only [zero_div, kernelInt_zero hα, mul_zero, add_zero]
      linarith)
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  refine ⟨ε / 2, by positivity, fun h hh0 hhδ => hall ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hh0]
  linarith

/-- **Theorem F.1**, finite acceptance. Suppose that every trial of length `h` at step `k`
has test quantities `d_k(h) ≤ 2M h^α/Γ(2+α)` and
`H_k(h) ≤ 2 L_u M K_{α+1}(h/2) + L_t h/2`, as (7.6) gives with one `M` for all trials.
Let the first trial length be `T`, let each rejected trial be halved, and let the next
trial length after an acceptance be at least `min(T - t_{k+1}, h_k)`. Then the rule
reaches `T` after finitely many accepted steps, each needing finitely many trials. -/
theorem pc_acceptance_terminates {M Lu Lt CT tol : ℝ} (hα : 0 < α) (htol : 0 < tol)
    (hCT : 0 ≤ CT) (hLu : 0 ≤ Lu) {d H : ℕ → ℝ → ℝ}
    (hd : ∀ k h, 0 < h → d k h ≤ 2 * M * h ^ α / Gamma (2 + α))
    (hH : ∀ k h, 0 < h → H k h ≤ 2 * Lu * M * kernelInt α (h / 2) + Lt * h / 2)
    {t hacc L : ℕ → ℝ} (ht0 : t 0 = 0) (hstep : ∀ k, t (k + 1) = t k + hacc k)
    (hpos : ∀ k, 0 < hacc k) (hL0 : L 0 = T) (hLpos : ∀ k, 0 < L k)
    (hLnext : ∀ k, t (k + 1) < T → min (T - t (k + 1)) (hacc k) ≤ L (k + 1))
    (hhalve : ∀ k, t k < T → ∃ j : ℕ, hacc k = L k / 2 ^ j ∧ ∀ i < j,
      ¬ (d k (L k / 2 ^ i) ≤ tol / (2 * (1 + CT * Lu)) ∧
        CT * H k (L k / 2 ^ i) ≤ tol / 2)) :
    ∃ k, T ≤ t k := by
  obtain ⟨δ, hδ, hshort⟩ := pc_trials_pass (M := M) (Lt := Lt) hα htol hCT hLu
  have hacc' : ∀ k, t k < T → min (L k) (δ / 2) ≤ hacc k := by
    intro k hk
    obtain ⟨j, hj, hfail⟩ := hhalve k hk
    rw [hj]
    rcases Nat.eq_zero_or_pos j with h0 | hjpos
    · rw [h0, pow_zero, div_one]
      exact min_le_left _ _
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hgt : δ < L k / 2 ^ i := by
        by_contra hle
        have hhpos : 0 < L k / 2 ^ i := by have := hLpos k; positivity
        obtain ⟨h1, h2⟩ := hshort _ hhpos (not_lt.mp hle)
        exact hfail i (Nat.lt_succ_self i)
          ⟨(hd k _ hhpos).trans h1.le,
            (mul_le_mul_of_nonneg_left (hH k _ hhpos) hCT).trans h2.le⟩
      rw [pow_succ, ← div_div]
      exact (min_le_right _ _).trans (by linarith)
  obtain ⟨k, _, hk⟩ := acceptance_terminates hδ ht0 hstep hpos hL0 hLnext hacc'
  exact ⟨k, hk⟩

end CaputoDiffEq
