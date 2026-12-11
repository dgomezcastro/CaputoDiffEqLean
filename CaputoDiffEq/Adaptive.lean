import CaputoDiffEq.Convergence
import CaputoDiffEq.Defect

/-!
# Adaptive step-size rules (Section 8)

* `reaches_of_step_ge`: a sequence of times whose steps are bounded below, unless they
  end at `T`, reaches `T` after at most `⌈T / h_min⌉` steps.
* `ab1Proposal` is the step of Algorithm 1, `min(T - t, Δt_max, (ε/q)^{1/α})`, with
  `(ε/0)^{1/α} = ∞`; `ab1_rule_terminates` shows that the rule reaches `T` whenever the
  indicators stay bounded. This is the final step of the proof of Lemma 8.1.
* `ab1_adaptive_terminates` states Lemma 8.1 itself, in which the indicator bound
  follows from the Lipschitz bound and a bound on `f`.
* `ab1_trajectory_error` proves Corollary 8.4 from `volterra_defect_error`, given a bound
  on the defect `|f(Û(s), s) - G_i|`.
* `pc_adaptive_terminates` states Lemma 8.5.
-/

open Real Set Finset MeasureTheory

namespace CaputoDiffEq

/-- If every step from a time `t_k < T` reaches at least `min(T, t_k + h_min)`, the times
reach `T` within `⌈T / h_min⌉` steps. -/
theorem reaches_of_step_ge {T hmin : ℝ} (hpos : 0 < hmin) {t : ℕ → ℝ}
    (ht0 : t 0 = 0) (hstep : ∀ k, t k < T → min T (t k + hmin) ≤ t (k + 1)) :
    ∃ k ≤ ⌈T / hmin⌉₊, T ≤ t k := by
  -- Either some earlier time has reached `T`, or the times grow by `h_min` per step.
  have key : ∀ k, (∃ j ≤ k, T ≤ t j) ∨ (k : ℝ) * hmin ≤ t k := by
    intro k
    induction k with
    | zero => right; simp [ht0]
    | succ k ih =>
      rcases ih with ⟨j, hj, hTj⟩ | hk
      · exact Or.inl ⟨j, by omega, hTj⟩
      by_cases hTk : T ≤ t k
      · exact Or.inl ⟨k, by omega, hTk⟩
      rw [not_le] at hTk
      have hs := hstep k hTk
      rcases le_total T (t k + hmin) with hmin' | hmin'
      · rw [min_eq_left hmin'] at hs
        exact Or.inl ⟨k + 1, le_rfl, hs⟩
      · rw [min_eq_right hmin'] at hs
        right
        push_cast
        linarith
  rcases key ⌈T / hmin⌉₊ with ⟨j, hj, hTj⟩ | hk
  · exact ⟨j, hj, hTj⟩
  · refine ⟨⌈T / hmin⌉₊, le_rfl, ?_⟩
    have : T ≤ (⌈T / hmin⌉₊ : ℝ) * hmin := by
      have := Nat.le_ceil (T / hmin)
      rwa [div_le_iff₀ hpos] at this
    linarith

/-- The step proposed by Algorithm 1 at time `t` with indicator `q ≥ 0`:
`min(T - t, Δt_max, (ε/q)^{1/α})`, where a zero indicator imposes no restriction. -/
noncomputable def ab1Proposal (α ε dtmax T t q : ℝ) : ℝ :=
  if q = 0 then min (T - t) dtmax else min (min (T - t) dtmax) ((ε / q) ^ (1 / α))

/-- Algorithm 1 reaches `T` if its indicators stay bounded. Let the times follow
`t_{k+1} = t_k + min(T - t_k, Δt_max, (ε/q_k)^{1/α})` while `t_k < T`, with
`0 ≤ q_k ≤ Q`. Then the run reaches `T` after finitely many steps. -/
theorem ab1_rule_terminates {α ε dtmax T Q : ℝ} (hα : 0 < α) (hε : 0 < ε) (hdt : 0 < dtmax)
    {t q : ℕ → ℝ} (ht0 : t 0 = 0)
    (hrule : ∀ k, t k < T → t (k + 1) = t k + ab1Proposal α ε dtmax T (t k) (q k))
    (hq0 : ∀ k, 0 ≤ q k) (hqQ : ∀ k, q k ≤ Q) :
    ∃ k, T ≤ t k := by
  have hQ : 0 ≤ Q := (hq0 0).trans (hqQ 0)
  -- A step length that every proposal exceeds, unless it ends at `T`.
  set hmin := if Q = 0 then dtmax else min dtmax ((ε / Q) ^ (1 / α)) with hhmin
  have hminpos : 0 < hmin := by
    simp only [hhmin]
    split_ifs with hQ0
    · exact hdt
    · exact lt_min hdt (rpow_pos_of_pos (div_pos hε (lt_of_le_of_ne hQ (Ne.symm hQ0))) _)
  have hmin_le_dt : hmin ≤ dtmax := by
    simp only [hhmin]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hmin_le_q : ∀ k, q k ≠ 0 → hmin ≤ (ε / q k) ^ (1 / α) := by
    intro k hq
    have hqpos : 0 < q k := lt_of_le_of_ne (hq0 k) (Ne.symm hq)
    simp only [hhmin]
    split_ifs with hQ0
    · exact absurd (hQ0 ▸ hqQ k) (not_le.mpr hqpos)
    · exact (min_le_right _ _).trans (rpow_le_rpow (div_nonneg hε.le hQ)
        (div_le_div_of_nonneg_left hε.le hqpos (hqQ k)) (by positivity))
  have hprop : ∀ k, t k < T → min (T - t k) hmin ≤ ab1Proposal α ε dtmax T (t k) (q k) := by
    intro k _
    simp only [ab1Proposal]
    split_ifs with hq
    · exact min_le_min le_rfl hmin_le_dt
    · exact le_min (min_le_min le_rfl hmin_le_dt) ((min_le_right _ _).trans (hmin_le_q k hq))
  obtain ⟨k, _, hk⟩ := reaches_of_step_ge hminpos ht0 (fun k hk => by
    rw [hrule k hk]
    have := hprop k hk
    rcases le_total (T - t k) hmin with h | h
    · rw [min_eq_left h] at this
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h] at this
      exact (min_le_right _ _).trans (by linarith))
  exact ⟨k, hk⟩

/-- **Lemma 8.1** (finite termination of adaptive AB1). Let `f` satisfy the space–time
Lipschitz bound `|f(x, t) - f(y, s)| ≤ L_u |x - y| + L_t |t - s|` and `|f| ≤ M` on a set `D`
containing the generated states, and let `q₀ ≥ 0` be finite. Then Algorithm 1 reaches `T`
in finitely many steps. A run is given by its times `t`, values `U` and indicators `q`:
while `t_k < T`, `t_{k+1} = t_k + min(T - t_k, Δt_max, (ε/q_k)^{1/α})`, `U_{k+1}` is the AB1
value on the generated nodes and `q_{k+1} = |G_{k+1} - G_k| / h_k^α`.

The proof bounds each increment by `|U_{k+1} - U_k| ≤ 2M K_{α+1}(h_k)`, so every indicator
is at most `max(q₀, 2 L_u M / Γ(1 + α) + L_t T^{1-α})`, and applies
`ab1_rule_terminates`. -/
theorem ab1_adaptive_terminates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α ε dtmax T Lu Lt M : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) (hdt : 0 < dtmax)
    (hT : 0 < T) (hLu : 0 ≤ Lu) (hLt : 0 ≤ Lt) {f : E → ℝ → E} {u0 : E} {D : Set E}
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ Lu * ‖x - y‖ + Lt * |s - r|)
    (hbound : ∀ x ∈ D, ∀ s ∈ Icc 0 T, ‖f x s‖ ≤ M) {t q : ℕ → ℝ} {U : ℕ → E}
    (ht0 : t 0 = 0) (hU0 : U 0 = u0) (hUD : ∀ k, U k ∈ D)
    (hrule : ∀ k, t k < T → t (k + 1) = t k + ab1Proposal α ε dtmax T (t k) (q k))
    (hU : ∀ k, t k < T →
      U (k + 1) = u0 + ∑ i ∈ range (k + 1), ab1Weight α t (k + 1) i • f (U i) (t i))
    (hq : ∀ k, t k < T → q (k + 1) = ‖f (U (k + 1)) (t (k + 1)) - f (U k) (t k)‖ /
      (t (k + 1) - t k) ^ α)
    (hq0 : 0 ≤ q 0) :
    ∃ k, t k = T := by
  classical
  have hprop_le : ∀ k, ab1Proposal α ε dtmax T (t k) (q k) ≤ T - t k := by
    intro k
    simp only [ab1Proposal]
    split_ifs
    · exact min_le_left _ _
    · exact (min_le_left _ _).trans (min_le_left _ _)
  by_cases hex : ∃ k, T ≤ t k
  · -- The first time that reaches `T` equals `T`, since no step overshoots.
    refine ⟨Nat.find hex, le_antisymm ?_ (Nat.find_spec hex)⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, ht0]
      exact hT.le
    · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
      have htj : t j < T := not_le.mp (Nat.find_min hex (by omega))
      rw [hj, hrule j htj]
      linarith [hprop_le j]
  -- Otherwise the run never reaches `T`; we derive a contradiction.
  have hall : ∀ k, t k < T := fun k => not_le.mp fun h => hex ⟨k, h⟩
  have hstep_of : ∀ k, 0 ≤ q k → t k < t (k + 1) := by
    intro k hqk
    have hpos : 0 < ab1Proposal α ε dtmax T (t k) (q k) := by
      have h1 : 0 < T - t k := sub_pos.mpr (hall k)
      simp only [ab1Proposal]
      split_ifs with hq'
      · exact lt_min h1 hdt
      · exact lt_min (lt_min h1 hdt)
          (rpow_pos_of_pos (div_pos hε (lt_of_le_of_ne hqk (Ne.symm hq'))) _)
    rw [hrule k (hall k)]
    linarith
  have hboth : ∀ k, 0 ≤ q k ∧ t k < t (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨hq0, hstep_of 0 hq0⟩
    | succ k ih =>
      have hq1 : 0 ≤ q (k + 1) := by
        rw [hq k (hall k)]
        exact div_nonneg (norm_nonneg _) (rpow_nonneg (sub_nonneg.mpr ih.2.le) _)
      exact ⟨hq1, hstep_of (k + 1) hq1⟩
  have hqnn : ∀ k, 0 ≤ q k := fun k => (hboth k).1
  have hstep_pos : ∀ k, t k < t (k + 1) := fun k => (hboth k).2
  have htmono : Monotone t := monotone_nat_of_le_succ fun k => (hstep_pos k).le
  have ht_nonneg : ∀ k, 0 ≤ t k := fun k => ht0 ▸ htmono (Nat.zero_le k)
  have htI : ∀ k, t k ∈ Icc 0 T := fun k => ⟨ht_nonneg k, (hall k).le⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound _ (hUD 0) _ (htI 0))
  have hG : ∀ k, ‖f (U k) (t k)‖ ≤ M := fun k => hbound _ (hUD k) _ (htI k)
  -- The generated nodes form a mesh of `[0, t_n]` for each `n`.
  let mesh : ∀ n, Mesh (t n) := fun n => ⟨n, t, ht0, rfl, fun i _ => hstep_pos i⟩
  have hUk : ∀ k, U k = u0 + ∑ i ∈ range k, ab1Weight α t k i • f (U i) (t i) := by
    intro k
    cases k with
    | zero => simp [hU0]
    | succ k => exact hU k (hall k)
  -- The weights of a fixed cell decrease as the row index grows.
  have hmono : ∀ k, ∀ i < k, ab1Weight α t (k + 1) i ≤ ab1Weight α t k i := by
    intro k i hi
    rw [ab1Weight_eq_integral hα0, ab1Weight_eq_integral hα0]
    apply intervalIntegral.integral_mono_on_of_le_Ioo (hstep_pos i).le
      (intervalIntegrable_kernel hα0 _ _ _) (intervalIntegrable_kernel hα0 _ _ _)
    intro s hs
    have hsk : s < t k := lt_of_lt_of_le hs.2 (htmono (by omega : i + 1 ≤ k))
    simp only [kernel]
    apply div_le_div_of_nonneg_right _ (Gamma_pos_of_pos hα0).le
    exact rpow_le_rpow_of_nonpos (by linarith) (by linarith [hstep_pos k]) (by linarith)
  -- Increment bound `|U_{k+1} - U_k| ≤ 2M K_{α+1}(h_k)`.
  have hinc : ∀ k, ‖U (k + 1) - U k‖ ≤ 2 * M * kernelInt α (t (k + 1) - t k) := by
    intro k
    have hsumk := (mesh (k + 1)).sum_ab1Weight hα0 k
    have hsumk1 := (mesh (k + 1)).sum_ab1Weight hα0 (k + 1)
    simp only [mesh] at hsumk hsumk1
    rw [Finset.sum_range_succ] at hsumk1
    have hlast : ab1Weight α t (k + 1) k = kernelInt α (t (k + 1) - t k) := by
      simp [ab1Weight, kernelInt_zero hα0]
    have hA0 : 0 ≤ ab1Weight α t (k + 1) k := by
      rw [hlast]
      exact kernelInt_nonneg hα0 (sub_nonneg.mpr (hstep_pos k).le)
    have hdiff : U (k + 1) - U k = ∑ i ∈ range k,
        (ab1Weight α t (k + 1) i - ab1Weight α t k i) • f (U i) (t i) +
        ab1Weight α t (k + 1) k • f (U k) (t k) := by
      conv_lhs => rw [hUk (k + 1), hUk k, Finset.sum_range_succ]
      simp only [sub_smul, Finset.sum_sub_distrib]
      abel
    have hKle := kernelInt_le_kernelInt hα0 (ht_nonneg k) (hstep_pos k).le
    calc ‖U (k + 1) - U k‖
        ≤ ∑ i ∈ range k, (ab1Weight α t k i - ab1Weight α t (k + 1) i) * M +
          ab1Weight α t (k + 1) k * M := by
          rw [hdiff]
          refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i hi => ?_)) ?_)
          · have hmi := hmono k i (Finset.mem_range.mp hi)
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
            exact mul_le_mul_of_nonneg_left (hG i) (by linarith)
          · rw [norm_smul, Real.norm_of_nonneg hA0]
            exact mul_le_mul_of_nonneg_left (hG k) hA0
      _ = (kernelInt α (t k) - kernelInt α (t (k + 1))) * M +
          2 * (ab1Weight α t (k + 1) k * M) := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsumk]
          rw [show ∑ i ∈ range k, ab1Weight α t (k + 1) i =
            kernelInt α (t (k + 1)) - ab1Weight α t (k + 1) k by linarith]
          ring
      _ ≤ 2 * M * kernelInt α (t (k + 1) - t k) := by
          rw [hlast]
          nlinarith [mul_le_mul_of_nonneg_right hKle hM]
  -- Every indicator is bounded.
  set Q := max (q 0) (2 * Lu * M / Gamma (α + 1) + Lt * T ^ (1 - α))
  have hqQ : ∀ k, q k ≤ Q := by
    intro k
    cases k with
    | zero => exact le_max_left _ _
    | succ k =>
      refine le_trans ?_ (le_max_right _ _)
      rw [hq k (hall k)]
      set h := t (k + 1) - t k with hhdef
      have hh : 0 < h := sub_pos.mpr (hstep_pos k)
      have hhT : h ≤ T := by linarith [ht_nonneg k, hall (k + 1)]
      have hpow : 0 < h ^ α := rpow_pos_of_pos hh α
      have hΓ : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
      have hsplit : h = h ^ (1 - α) * h ^ α := by
        rw [← rpow_add hh, show 1 - α + α = (1 : ℝ) by ring, rpow_one]
      have hcmp : h ^ (1 - α) ≤ T ^ (1 - α) := rpow_le_rpow hh.le hhT (by linarith)
      rw [div_le_iff₀ hpow]
      calc ‖f (U (k + 1)) (t (k + 1)) - f (U k) (t k)‖
          ≤ Lu * ‖U (k + 1) - U k‖ + Lt * |t (k + 1) - t k| :=
            hlip _ (hUD (k + 1)) _ (hUD k) _ (htI (k + 1)) _ (htI k)
        _ ≤ Lu * (2 * M * kernelInt α h) + Lt * h := by
            rw [← hhdef, abs_of_pos hh]
            exact add_le_add (mul_le_mul_of_nonneg_left (hinc k) hLu) le_rfl
        _ = 2 * Lu * M / Gamma (α + 1) * h ^ α + Lt * (h ^ (1 - α) * h ^ α) := by
            rw [kernelInt, ← hsplit]
            field_simp
        _ ≤ 2 * Lu * M / Gamma (α + 1) * h ^ α + Lt * (T ^ (1 - α) * h ^ α) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcmp hpow.le) hLt)
        _ = (2 * Lu * M / Gamma (α + 1) + Lt * T ^ (1 - α)) * h ^ α := by ring
  obtain ⟨k, hk⟩ := ab1_rule_terminates hα0 hε hdt ht0 hrule hqnn hqQ
  exact absurd hk (not_le.mpr (hall k))

/-- The step proposed by Algorithm 2 from the three newest nodes `t₀ < t₁ < t₂` and their
forcing values: with `η₁ = (G₂ - G₁)/(t₂ - t₁)` and
`η₂ = 2 (η₁ - (G₁ - G₀)/(t₁ - t₀)) / (t₂ - t₀)`, it is
`min(T - t₂, Δt_max, Γ(α+1) ε/|η₁|, (Γ(α+1) ε/|η₂|)^{1/2})`, where a zero divided
difference imposes no restriction. -/
noncomputable def pcProposal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α ε dtmax T t₀ t₁ t₂ : ℝ) (G₀ G₁ G₂ : E) : ℝ :=
  let η₁ := (t₂ - t₁)⁻¹ • (G₂ - G₁)
  let η₂ := (2 / (t₂ - t₀)) • (η₁ - (t₁ - t₀)⁻¹ • (G₁ - G₀))
  let base := min (T - t₂) dtmax
  let withAB1 := if ‖η₁‖ = 0 then base else min base (Gamma (α + 1) * ε / ‖η₁‖)
  if ‖η₂‖ = 0 then withAB1 else min withAB1 (Real.sqrt (Gamma (α + 1) * ε / ‖η₂‖))

/-- **Lemma 8.5** (finite termination of the divided-difference PC rule). Let `f` satisfy
the space–time Lipschitz bound on the computed nodal states, and let a single `M` bound
the forcing at every computed value and predictor. Then Algorithm 2 reaches `T` in
finitely many steps. A run is given by its times `t`, corrected values `U` and
predictors `V`: the first step is `min(T, Δt_max, (ε/q₀)^{1/α})`, the second repeats it,
later steps follow `pcProposal`, and `U`, `V` satisfy the predictor–corrector relations
on the generated nodes.

Stated only. -/
theorem pc_adaptive_terminates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α ε dtmax T Lu Lt M q₀ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) (hdt : 0 < dtmax)
    (hT : 0 < T) (hq₀ : 0 ≤ q₀) {f : E → ℝ → E} {u0 : E} {D : Set E}
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x s - f y r‖ ≤ Lu * ‖x - y‖ + Lt * |s - r|)
    {t : ℕ → ℝ} {U V : ℕ → E} (ht0 : t 0 = 0) (hU0 : U 0 = u0) (hUD : ∀ k, U k ∈ D)
    (hbound : ∀ k, t k ≤ T → ‖f (U k) (t k)‖ ≤ M ∧ ‖f (V k) (t k)‖ ≤ M)
    (h1 : t 1 = if q₀ = 0 then min T dtmax else min (min T dtmax) ((ε / q₀) ^ (1 / α)))
    (h2 : t 1 < T → t 2 = t 1 + min (min (T - t 1) dtmax) (t 1 - t 0))
    (hk : ∀ k, t (k + 2) < T → t (k + 3) = t (k + 2) +
      pcProposal α ε dtmax T (t k) (t (k + 1)) (t (k + 2))
        (f (U k) (t k)) (f (U (k + 1)) (t (k + 1))) (f (U (k + 2)) (t (k + 2))))
    (hV : ∀ k, 1 ≤ k → t (k - 1) < T →
      V k = u0 + ∑ i ∈ range k, ab1Weight α t k i • f (U i) (t i))
    (hUk : ∀ k, 1 ≤ k → t (k - 1) < T →
      U k = u0 + ∑ i ∈ range k, am2Weight α t k i • f (U i) (t i) +
        am2Weight α t k k • f (V k) (t k)) :
    ∃ k, t k = T := by
  sorry

/-- **Corollary 8.4** (a computable error bound for an AB1 trajectory). Let `U` be the AB1
values on a mesh, `G_i = f(U_i, t_i)`, `Ḡ = G_i` on each cell `[t_i, t_{i+1})`, and
`Û(t) = u₀ + ∫₀ᵗ K_α(t - s) Ḡ(s) ds` the continuous AB1 approximation (8.2). Suppose
`f(·, s)` is `L_u`-Lipschitz on a set containing the ranges of `u` and `Û`, and
`|f(Û(s), s) - G_i| ≤ D_max` on each cell. Then `Û(t_i) = U_i` and
`max_i |U_i - u(t_i)| ≤ ‖Û - u‖_∞ ≤ E_α(L_u T^α) K_{α+1}(T) D_max`.

The manuscript shows that the computable quantities `D_i` bound the defect on cell `i`;
here the defect bound is a hypothesis. The continuity of `Û` and the integrability of
`K_α(t - ·) Ḡ` are also assumed. The proof uses `volterra_defect_error`, which depends on
Lemma A.1. -/
theorem ab1_trajectory_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α T Lu Dmax : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hLu : 0 ≤ Lu)
    (hD : 0 ≤ Dmax) (m : Mesh T) {f : E → ℝ → E} {u0 : E} {u Uhat Gbar : ℝ → E}
    {U : ℕ → E} {D : Set E} (hu : IsVolterraSolution α T f u0 u)
    (hU : IsAB1Solution α m f u0 U)
    (hGbar : ∀ i < m.N, ∀ s ∈ Ico (m.t i) (m.t (i + 1)), Gbar s = f (U i) (m.t i))
    (hUhat : ∀ t ∈ Icc 0 T, Uhat t = u0 + ∫ s in (0 : ℝ)..t, kernel α (t - s) • Gbar s)
    (hUc : ContinuousOn Uhat (Icc 0 T))
    (hGint : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun s => kernel α (t - s) • Gbar s) volume 0 t)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ Icc 0 T, ‖f x s - f y s‖ ≤ Lu * ‖x - y‖)
    (huD : ∀ t ∈ Icc 0 T, u t ∈ D) (hUD : ∀ t ∈ Icc 0 T, Uhat t ∈ D)
    (hdefect : ∀ i < m.N, ∀ s ∈ Ico (m.t i) (m.t (i + 1)),
      ‖f (Uhat s) s - f (U i) (m.t i)‖ ≤ Dmax) :
    (∀ n ≤ m.N, Uhat (m.t n) = U n) ∧
    (∀ t ∈ Icc 0 T, ‖Uhat t - u t‖ ≤ mittagLeffler α (Lu * T ^ α) * kernelInt α T * Dmax) ∧
    ∀ n ≤ m.N, ‖U n - u (m.t n)‖ ≤ mittagLeffler α (Lu * T ^ α) * kernelInt α T * Dmax := by
  have hnode : ∀ n ≤ m.N, Uhat (m.t n) = U n := by
    intro n hn
    rw [hUhat (m.t n) ⟨m.t_nonneg hn, m.t_le_T hn⟩,
      integral_kernel_piecewise hα0 m hGbar hn]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      rw [Finset.sum_range_zero, add_zero, hU.1]
    · rw [hU.2 n hpos hn, ab1Sum]
  have hcont : ∀ t ∈ Icc 0 T,
      ‖Uhat t - u t‖ ≤ mittagLeffler α (Lu * T ^ α) * kernelInt α T * Dmax := by
    apply volterra_defect_error hα0 hα1 hLu hD hu hUc hGint hUhat hlip huD hUD
    intro s hs
    obtain ⟨i, hi, hsi⟩ := m.exists_cell hs.1.le hs.2
    rw [hGbar i hi s hsi]
    exact hdefect i hi s hsi
  refine ⟨hnode, hcont, fun n hn => ?_⟩
  rw [← hnode n hn]
  exact hcont (m.t n) ⟨m.t_nonneg hn, m.t_le_T hn⟩

end CaputoDiffEq
