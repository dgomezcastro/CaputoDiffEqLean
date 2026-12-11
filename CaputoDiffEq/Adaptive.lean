import CaputoDiffEq.Convergence
import CaputoDiffEq.Defect

/-!
# Adaptive step-size rules (Section 8)

* `reaches_of_step_ge`: a sequence of times whose steps are bounded below, unless they
  end at `T`, reaches `T` after at most `⌈T / h_min⌉` steps.
* `ab1Proposal` is the step of Algorithm 1, `min(T - t, Δt_max, (ε/q)^{1/α})`, with
  `(ε/0)^{1/α} = ∞`; `ab1_rule_terminates` shows that the rule reaches `T` whenever the
  indicators stay bounded. This is the final step of the proof of Lemma 8.1.
* `ab1_adaptive_terminates` proves Lemma 8.1 itself: the Lipschitz bound and the bound on
  `f` keep the indicators bounded.
* `ab1_trajectory_error` proves Corollary 8.4 from `volterra_defect_error`, given a bound
  on the defect `|f(Û(s), s) - G_i|`.
* `pc_adaptive_terminates` proves Lemma 8.5. If the run never reached `T`, its steps would
  tend to zero, the divided differences would become small and the proposed steps would
  have a positive lower bound.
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

/-- The step proposed by Algorithm 2 never passes `T`. -/
lemma pcProposal_le_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α ε dtmax T t₀ t₁ t₂ : ℝ) (G₀ G₁ G₂ : E) :
    pcProposal α ε dtmax T t₀ t₁ t₂ G₀ G₁ G₂ ≤ T - t₂ := by
  simp only [pcProposal]
  split_ifs
  · exact min_le_left _ _
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))

/-- The step proposed by Algorithm 2 is positive while `t₂ < T`. -/
lemma pcProposal_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α ε dtmax T t₀ t₁ t₂ : ℝ} (G₀ G₁ G₂ : E) (hα : 0 < α) (hε : 0 < ε) (hdt : 0 < dtmax)
    (ht₂ : t₂ < T) :
    0 < pcProposal α ε dtmax T t₀ t₁ t₂ G₀ G₁ G₂ := by
  have hc : 0 < Gamma (α + 1) * ε := mul_pos (Gamma_add_one_pos hα) hε
  have hbase : 0 < min (T - t₂) dtmax := lt_min (sub_pos.mpr ht₂) hdt
  simp only [pcProposal]
  split_ifs with h₂ h₁ h₁
  · exact hbase
  · exact lt_min hbase (div_pos hc (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₁)))
  · exact lt_min hbase
      (Real.sqrt_pos.mpr (div_pos hc (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₂))))
  · exact lt_min (lt_min hbase (div_pos hc (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₁))))
      (Real.sqrt_pos.mpr (div_pos hc (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₂))))

/-- If both forcing differences are at most `Γ(α+1) ε / 2`, the step proposed by Algorithm 2
is at least the smaller of `min(T - t₂, Δt_max)` and the two previous steps: then
`|η₁| ≤ Γ(α+1) ε / (2 (t₂ - t₁))` and `|η₂| ≤ Γ(α+1) ε / ((t₁ - t₀)(t₂ - t₁))`. -/
lemma pcProposal_ge_of_differences_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α ε dtmax T t₀ t₁ t₂ : ℝ} {G₀ G₁ G₂ : E} (hα : 0 < α) (hε : 0 < ε)
    (h01 : t₀ < t₁) (h12 : t₁ < t₂)
    (hG01 : ‖G₁ - G₀‖ ≤ Gamma (α + 1) * ε / 2) (hG12 : ‖G₂ - G₁‖ ≤ Gamma (α + 1) * ε / 2) :
    min (min (T - t₂) dtmax) (min (t₁ - t₀) (t₂ - t₁)) ≤
      pcProposal α ε dtmax T t₀ t₁ t₂ G₀ G₁ G₂ := by
  set c := Gamma (α + 1) * ε
  have hc : 0 < c := mul_pos (Gamma_add_one_pos hα) hε
  set a := t₁ - t₀ with hadef
  set b := t₂ - t₁ with hbdef
  have ha : 0 < a := sub_pos.mpr h01
  have hb : 0 < b := sub_pos.mpr h12
  have hab : t₂ - t₀ = a + b := by rw [hadef, hbdef]; ring
  set m := min a b
  have hm0 : 0 ≤ m := le_min ha.le hb.le
  have hma : m ≤ a := min_le_left _ _
  have hmb : m ≤ b := min_le_right _ _
  -- The first divided difference and its predecessor.
  have hη₁ : ‖b⁻¹ • (G₂ - G₁)‖ ≤ b⁻¹ * (c / 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
    exact mul_le_mul_of_nonneg_left hG12 (inv_nonneg.mpr hb.le)
  have hη₀ : ‖a⁻¹ • (G₁ - G₀)‖ ≤ a⁻¹ * (c / 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact mul_le_mul_of_nonneg_left hG01 (inv_nonneg.mpr ha.le)
  -- The second divided difference.
  have hη₂ : ‖(2 / (t₂ - t₀)) • (b⁻¹ • (G₂ - G₁) - a⁻¹ • (G₁ - G₀))‖ ≤ c / (a * b) := by
    rw [hab, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc 2 / (a + b) * ‖b⁻¹ • (G₂ - G₁) - a⁻¹ • (G₁ - G₀)‖
        ≤ 2 / (a + b) * (b⁻¹ * (c / 2) + a⁻¹ * (c / 2)) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hη₁ hη₀))
            (by positivity)
      _ = c / (a * b) := by field_simp
  -- The two restrictions are at least `m`.
  have hm₁ : ‖b⁻¹ • (G₂ - G₁)‖ ≠ 0 → m ≤ c / ‖b⁻¹ • (G₂ - G₁)‖ := by
    intro hne
    have hpos : 0 < ‖b⁻¹ • (G₂ - G₁)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    rw [le_div_iff₀ hpos]
    calc m * ‖b⁻¹ • (G₂ - G₁)‖ ≤ b * (b⁻¹ * (c / 2)) :=
          mul_le_mul hmb hη₁ (norm_nonneg _) hb.le
      _ = c / 2 := by field_simp
      _ ≤ c := by linarith
  have hm₂ : ‖(2 / (t₂ - t₀)) • (b⁻¹ • (G₂ - G₁) - a⁻¹ • (G₁ - G₀))‖ ≠ 0 →
      m ≤ Real.sqrt (c / ‖(2 / (t₂ - t₀)) • (b⁻¹ • (G₂ - G₁) - a⁻¹ • (G₁ - G₀))‖) := by
    intro hne
    have hpos : 0 < ‖(2 / (t₂ - t₀)) • (b⁻¹ • (G₂ - G₁) - a⁻¹ • (G₁ - G₀))‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    rw [Real.le_sqrt hm0 (div_nonneg hc.le hpos.le), le_div_iff₀ hpos]
    calc m ^ 2 * ‖(2 / (t₂ - t₀)) • (b⁻¹ • (G₂ - G₁) - a⁻¹ • (G₁ - G₀))‖
        ≤ (a * b) * (c / (a * b)) :=
          mul_le_mul (by rw [sq]; exact mul_le_mul hma hmb hm0 ha.le) hη₂ (norm_nonneg _)
            (by positivity)
      _ = c := by field_simp
  simp only [pcProposal]
  split_ifs with h₂ h₁ h₁
  · exact min_le_left _ _
  · exact min_le_min le_rfl (hm₁ h₁)
  · exact le_min (min_le_left _ _) ((min_le_right _ _).trans (hm₂ h₂))
  · exact le_min (min_le_min le_rfl (hm₁ h₁)) ((min_le_right _ _).trans (hm₂ h₂))

/-- The AM2 sum of row `k` regrouped by cells:
`∑_{i ≤ k} A^{AM2}_{k,i} G_i = ∑_{j < k} (B_{k,j} G_j + C_{k,j+1} G_{j+1})`. -/
lemma sum_am2Weight_smul_eq_sum_cells {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (t : ℕ → ℝ) (G : ℕ → E) (k : ℕ) :
    ∑ i ∈ range (k + 1), am2Weight α t k i • G i =
      ∑ j ∈ range k, (am2Left α t k j • G j + am2Right α t k j • G (j + 1)) := by
  simp only [am2Weight, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ]
    simp only [lt_irrefl, ite_false, add_zero]
    exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])
  · rw [Finset.sum_range_succ']
    simp

/-- Increment of the AM2 hat sums. For nodes `0 = t₀ < t₁ < ⋯` and `‖G_i‖ ≤ M`, the sums
`Û_k = ∑_{j<k} (B_{k,j} G_j + C_{k,j+1} G_{j+1})` satisfy
`‖Û_{k+1} - Û_k‖ ≤ 2 M K_{α+1}(t_{k+1} - t_k)`. -/
lemma norm_am2_cell_sum_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α M : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {t : ℕ → ℝ} (ht0 : t 0 = 0)
    (hstep : ∀ i, t i < t (i + 1)) {G : ℕ → E} (hG : ∀ i, ‖G i‖ ≤ M) (k : ℕ) :
    ‖∑ j ∈ range (k + 1), (am2Left α t (k + 1) j • G j + am2Right α t (k + 1) j • G (j + 1)) -
      ∑ j ∈ range k, (am2Left α t k j • G j + am2Right α t k j • G (j + 1))‖ ≤
      2 * M * kernelInt α (t (k + 1) - t k) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hG 0)
  have htmono : Monotone t := monotone_nat_of_le_succ fun i => (hstep i).le
  have ht_nonneg : ∀ i, 0 ≤ t i := fun i => ht0 ▸ htmono (Nat.zero_le i)
  -- The nodes `t₀, …, t_{k+1}` form a mesh of `[0, t_{k+1}]`.
  let mesh : Mesh (t (k + 1)) := ⟨k + 1, t, ht0, rfl, fun i _ => hstep i⟩
  have hrow : ∀ n j, j < k + 1 → am2Left α t n j + am2Right α t n j = ab1Weight α t n j :=
    fun n j hj => mesh.am2Left_add_am2Right hα0 hj n
  -- Moving the row index forward does not increase the kernel on earlier cells.
  have hker : ∀ j < k, ∀ s ∈ Ioo (t j) (t (j + 1)),
      kernel α (t (k + 1) - s) ≤ kernel α (t k - s) := by
    intro j hj s hs
    have hsk : s < t k := lt_of_lt_of_le hs.2 (htmono (by omega : j + 1 ≤ k))
    simp only [kernel]
    apply div_le_div_of_nonneg_right _ (Gamma_pos_of_pos hα0).le
    exact rpow_le_rpow_of_nonpos (by linarith) (by linarith [hstep k]) (by linarith)
  have hmonoL : ∀ j < k, am2Left α t (k + 1) j ≤ am2Left α t k j := by
    intro j hj
    apply intervalIntegral.integral_mono_on_of_le_Ioo (hstep j).le
      (mesh.intervalIntegrable_hat_kernel hα0 _ _ _)
      (mesh.intervalIntegrable_hat_kernel hα0 _ _ _)
    intro s hs
    exact mul_le_mul_of_nonneg_left (hker j hj s hs)
      (div_nonneg (by linarith [hs.2]) (by linarith [hstep j]))
  have hmonoR : ∀ j < k, am2Right α t (k + 1) j ≤ am2Right α t k j := by
    intro j hj
    apply intervalIntegral.integral_mono_on_of_le_Ioo (hstep j).le
      (mesh.intervalIntegrable_hat_kernel' hα0 _ _ _)
      (mesh.intervalIntegrable_hat_kernel' hα0 _ _ _)
    intro s hs
    exact mul_le_mul_of_nonneg_left (hker j hj s hs)
      (div_nonneg (by linarith [hs.1]) (by linarith [hstep j]))
  have hL0 : 0 ≤ am2Left α t (k + 1) k := mesh.am2Left_nonneg hα0 (Nat.lt_succ_self k) le_rfl
  have hR0 : 0 ≤ am2Right α t (k + 1) k := mesh.am2Right_nonneg hα0 (Nat.lt_succ_self k) le_rfl
  -- Row sums of the AB1 weights.
  have hsumk : ∑ j ∈ range k, ab1Weight α t k j = kernelInt α (t k) := mesh.sum_ab1Weight hα0 k
  have hsumk1 : ∑ j ∈ range (k + 1), ab1Weight α t (k + 1) j = kernelInt α (t (k + 1)) :=
    mesh.sum_ab1Weight hα0 (k + 1)
  rw [Finset.sum_range_succ] at hsumk1
  have hlast : ab1Weight α t (k + 1) k = kernelInt α (t (k + 1) - t k) := by
    simp [ab1Weight, kernelInt_zero hα0]
  have hdiff : ∑ j ∈ range (k + 1),
      (am2Left α t (k + 1) j • G j + am2Right α t (k + 1) j • G (j + 1)) -
      ∑ j ∈ range k, (am2Left α t k j • G j + am2Right α t k j • G (j + 1)) =
      ∑ j ∈ range k, ((am2Left α t (k + 1) j - am2Left α t k j) • G j +
        (am2Right α t (k + 1) j - am2Right α t k j) • G (j + 1)) +
      (am2Left α t (k + 1) k • G k + am2Right α t (k + 1) k • G (k + 1)) := by
    rw [Finset.sum_range_succ]
    simp only [sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  have hKle := kernelInt_le_kernelInt hα0 (ht_nonneg k) (hstep k).le
  calc _ = ‖∑ j ∈ range k, ((am2Left α t (k + 1) j - am2Left α t k j) • G j +
        (am2Right α t (k + 1) j - am2Right α t k j) • G (j + 1)) +
      (am2Left α t (k + 1) k • G k + am2Right α t (k + 1) k • G (k + 1))‖ := by rw [hdiff]
    _ ≤ ∑ j ∈ range k, (ab1Weight α t k j - ab1Weight α t (k + 1) j) * M +
        ab1Weight α t (k + 1) k * M := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j hj => ?_)) ?_)
      · have hjk := Finset.mem_range.mp hj
        have hL := hmonoL j hjk
        have hR := hmonoR j hjk
        rw [← hrow k j (by omega), ← hrow (k + 1) j (by omega)]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left (hG j) (by linarith : 0 ≤ am2Left α t k j -
          am2Left α t (k + 1) j), mul_le_mul_of_nonneg_left (hG (j + 1))
          (by linarith : 0 ≤ am2Right α t k j - am2Right α t (k + 1) j)]
      · rw [← hrow (k + 1) k (Nat.lt_succ_self k)]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hL0, Real.norm_of_nonneg hR0]
        nlinarith [mul_le_mul_of_nonneg_left (hG k) hL0,
          mul_le_mul_of_nonneg_left (hG (k + 1)) hR0]
    _ = (kernelInt α (t k) - kernelInt α (t (k + 1))) * M +
        2 * (ab1Weight α t (k + 1) k * M) := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsumk]
      rw [show ∑ j ∈ range k, ab1Weight α t (k + 1) j =
        kernelInt α (t (k + 1)) - ab1Weight α t (k + 1) k by linarith]
      ring
    _ ≤ 2 * M * kernelInt α (t (k + 1) - t k) := by
      rw [hlast]
      nlinarith [mul_le_mul_of_nonneg_right hKle hM]

set_option linter.unusedVariables false in
/-- **Lemma 8.5** (finite termination of the divided-difference PC rule). Let `f` satisfy
the space–time Lipschitz bound on the computed nodal states, and let a single `M` bound
the forcing at every computed value and predictor. Then Algorithm 2 reaches `T` in
finitely many steps. A run is given by its times `t`, corrected values `U` and
predictors `V`: the first step is `min(T, Δt_max, (ε/q₀)^{1/α})`, the second repeats it,
later steps follow `pcProposal`, and `U`, `V` satisfy the predictor–corrector relations
on the generated nodes.

If the run never reaches `T`, the steps tend to zero. Writing `U_k` as the hat sum
`Û_k = ∑_{j<k} (B_{k,j} G_j + C_{k,j+1} G_{j+1})` plus the predictor correction
`C_{k,k} (f(V_k, t_k) - G_k)` gives `‖U_{k+2} - U_{k+1}‖ ≤ 4 M K_{α+1}(h_{k+1}) +
2 M K_{α+1}(h_k)`, so the forcing differences tend to zero. Eventually each step is at least
`min(Δt_max, h_{k-2}, h_{k-3})`, which bounds the steps below by a positive constant. The
predictor formula `hV` is not used, since `hbound` bounds the forcing at the predictors. -/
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
  classical
  -- No step passes `T`.
  have hover : ∀ k, t k < T → t (k + 1) ≤ T := by
    intro k hkT
    match k with
    | 0 =>
      rw [h1]
      split_ifs
      · exact min_le_left _ _
      · exact (min_le_left _ _).trans (min_le_left _ _)
    | 1 =>
      rw [h2 hkT]
      linarith [min_le_left (min (T - t 1) dtmax) (t 1 - t 0), min_le_left (T - t 1) dtmax]
    | j + 2 =>
      rw [hk j hkT]
      linarith [pcProposal_le_sub α ε dtmax T (t j) (t (j + 1)) (t (j + 2))
        (f (U j) (t j)) (f (U (j + 1)) (t (j + 1))) (f (U (j + 2)) (t (j + 2)))]
  by_cases hex : ∃ k, T ≤ t k
  · -- The first time that reaches `T` equals `T`.
    refine ⟨Nat.find hex, le_antisymm ?_ (Nat.find_spec hex)⟩
    have hne : Nat.find hex ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [h0, ht0] at this
      linarith
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    have htj : t j < T := not_le.mp (Nat.find_min hex (by omega))
    rw [hj]
    exact hover j htj
  -- Otherwise the run never reaches `T`; we derive a contradiction.
  exfalso
  have hall : ∀ k, t k < T := fun k => not_le.mp fun h => hex ⟨k, h⟩
  -- Every step is positive.
  have ht1 : 0 < t 1 := by
    rw [h1]
    split_ifs with hq
    · exact lt_min hT hdt
    · exact lt_min (lt_min hT hdt)
        (rpow_pos_of_pos (div_pos hε (lt_of_le_of_ne hq₀ (Ne.symm hq))) _)
  have hstep_pos : ∀ k, t k < t (k + 1) := by
    intro k
    match k with
    | 0 => rw [ht0]; exact ht1
    | 1 =>
      rw [h2 (hall 1)]
      have : 0 < min (min (T - t 1) dtmax) (t 1 - t 0) :=
        lt_min (lt_min (sub_pos.mpr (hall 1)) hdt) (by rw [ht0]; linarith)
      linarith
    | j + 2 =>
      rw [hk j (hall (j + 2))]
      linarith [pcProposal_pos (α := α) (ε := ε) (dtmax := dtmax) (t₀ := t j) (t₁ := t (j + 1))
        (f (U j) (t j)) (f (U (j + 1)) (t (j + 1))) (f (U (j + 2)) (t (j + 2))) hα0 hε hdt
        (hall (j + 2))]
  have htmono : Monotone t := monotone_nat_of_le_succ fun k => (hstep_pos k).le
  have ht_nonneg : ∀ k, 0 ≤ t k := fun k => ht0 ▸ htmono (Nat.zero_le k)
  have htI : ∀ k, t k ∈ Icc 0 T := fun k => ⟨ht_nonneg k, (hall k).le⟩
  -- The steps tend to zero, and so does `K_{α+1}` of the steps.
  have hh0 : Filter.Tendsto (fun k => t (k + 1) - t k) Filter.atTop (nhds 0) := by
    have hconv := tendsto_atTop_ciSup htmono ⟨T, by rintro _ ⟨k, rfl⟩; exact (hall k).le⟩
    simpa using (hconv.comp (Filter.tendsto_add_atTop_nat 1)).sub hconv
  have hK0 : Filter.Tendsto (fun k => kernelInt α (t (k + 1) - t k)) Filter.atTop (nhds 0) := by
    have hc : ContinuousAt (fun x => kernelInt α x) 0 :=
      (Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).div_const _
    have h : Filter.Tendsto (fun k => kernelInt α (t (k + 1) - t k)) Filter.atTop
        (nhds (kernelInt α 0)) := hc.tendsto.comp hh0
    rwa [kernelInt_zero hα0] at h
  -- The forcing at the computed values and predictors is bounded by `M`.
  have hG : ∀ k, ‖f (U k) (t k)‖ ≤ M := fun k => (hbound k (hall k).le).1
  have hF : ∀ k, ‖f (V k) (t k)‖ ≤ M := fun k => (hbound k (hall k).le).2
  -- `U_k` is the hat sum `S_k` plus the predictor correction `c_k`.
  obtain ⟨S, hS⟩ : ∃ S : ℕ → E, S = fun k => ∑ j ∈ range k,
      (am2Left α t k j • f (U j) (t j) + am2Right α t k j • f (U (j + 1)) (t (j + 1))) :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → E,
      c = fun k => am2Weight α t k k • (f (V k) (t k) - f (U k) (t k)) := ⟨_, rfl⟩
  have hUrep : ∀ k, U k = u0 + S k + c k := by
    intro k
    have hsum := sum_am2Weight_smul_eq_sum_cells α t (fun i => f (U i) (t i)) k
    rw [hS, hc]
    dsimp only
    rw [← hsum, Finset.sum_range_succ, smul_sub]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [hU0, am2Weight]
    · conv_lhs => rw [hUk k hkpos (hall _)]
      abel
  have hSinc : ∀ k, ‖S (k + 1) - S k‖ ≤ 2 * M * kernelInt α (t (k + 1) - t k) := by
    intro k
    rw [hS]
    exact norm_am2_cell_sum_sub_le hα0 hα1 ht0 hstep_pos (G := fun i => f (U i) (t i)) hG k
  -- The correction at node `k + 1` is at most `2 M C_{k+1,k+1} ≤ 2 M K_{α+1}(h_k)`.
  have hcinc : ∀ k, ‖c (k + 1)‖ ≤ 2 * M * kernelInt α (t (k + 1) - t k) := by
    intro k
    let mesh : Mesh (t (k + 1)) := ⟨k + 1, t, ht0, rfl, fun i _ => hstep_pos i⟩
    have hw : am2Weight α t (k + 1) (k + 1) = am2Right α t (k + 1) k := by
      simp [am2Weight]
    have hL0 : 0 ≤ am2Left α t (k + 1) k :=
      mesh.am2Left_nonneg hα0 (Nat.lt_succ_self k) le_rfl
    have hR0 : 0 ≤ am2Right α t (k + 1) k :=
      mesh.am2Right_nonneg hα0 (Nat.lt_succ_self k) le_rfl
    have hrow : am2Left α t (k + 1) k + am2Right α t (k + 1) k = ab1Weight α t (k + 1) k :=
      mesh.am2Left_add_am2Right hα0 (Nat.lt_succ_self k) (k + 1)
    have hlast : ab1Weight α t (k + 1) k = kernelInt α (t (k + 1) - t k) := by
      simp [ab1Weight, kernelInt_zero hα0]
    have hFG : ‖f (V (k + 1)) (t (k + 1)) - f (U (k + 1)) (t (k + 1))‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hF (k + 1), hG (k + 1)])
    rw [hc]
    dsimp only
    rw [hw, norm_smul, Real.norm_of_nonneg hR0]
    calc am2Right α t (k + 1) k * ‖f (V (k + 1)) (t (k + 1)) - f (U (k + 1)) (t (k + 1))‖
        ≤ kernelInt α (t (k + 1) - t k) * (2 * M) :=
          mul_le_mul (by linarith) hFG (norm_nonneg _)
            (kernelInt_nonneg hα0 (sub_nonneg.mpr (hstep_pos k).le))
      _ = 2 * M * kernelInt α (t (k + 1) - t k) := by ring
  -- Increments of the corrected values.
  have hincU : ∀ k, ‖U (k + 2) - U (k + 1)‖ ≤
      4 * M * kernelInt α (t (k + 2) - t (k + 1)) + 2 * M * kernelInt α (t (k + 1) - t k) := by
    intro k
    rw [hUrep (k + 2), hUrep (k + 1)]
    calc ‖u0 + S (k + 2) + c (k + 2) - (u0 + S (k + 1) + c (k + 1))‖
        = ‖S (k + 1 + 1) - S (k + 1) + c (k + 1 + 1) - c (k + 1)‖ := by
          congr 1
          abel
      _ ≤ ‖S (k + 1 + 1) - S (k + 1)‖ + ‖c (k + 1 + 1)‖ + ‖c (k + 1)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 2 * M * kernelInt α (t (k + 1 + 1) - t (k + 1)) +
          2 * M * kernelInt α (t (k + 1 + 1) - t (k + 1)) +
          2 * M * kernelInt α (t (k + 1) - t k) :=
          add_le_add (add_le_add (hSinc (k + 1)) (hcinc (k + 1))) (hcinc k)
      _ = 4 * M * kernelInt α (t (k + 2) - t (k + 1)) +
          2 * M * kernelInt α (t (k + 1) - t k) := by ring
  -- Increments of the forcing; `|L_u|` and `|L_t|` allow constants of either sign.
  have hGinc : ∀ k, ‖f (U (k + 2)) (t (k + 2)) - f (U (k + 1)) (t (k + 1))‖ ≤
      |Lu| * (4 * M * kernelInt α (t (k + 2) - t (k + 1)) +
        2 * M * kernelInt α (t (k + 1) - t k)) + |Lt| * (t (k + 2) - t (k + 1)) := by
    intro k
    have hl := hlip _ (hUD (k + 2)) _ (hUD (k + 1)) _ (htI (k + 2)) _ (htI (k + 1))
    rw [abs_of_pos (sub_pos.mpr (hstep_pos (k + 1)))] at hl
    have hu : Lu * ‖U (k + 2) - U (k + 1)‖ ≤ |Lu| * ‖U (k + 2) - U (k + 1)‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self Lu) (norm_nonneg _)
    have ht : Lt * (t (k + 2) - t (k + 1)) ≤ |Lt| * (t (k + 2) - t (k + 1)) :=
      mul_le_mul_of_nonneg_right (le_abs_self Lt) (sub_nonneg.mpr (hstep_pos (k + 1)).le)
    have hU' := mul_le_mul_of_nonneg_left (hincU k) (abs_nonneg Lu)
    linarith
  have hβ : Filter.Tendsto (fun k => |Lu| * (4 * M * kernelInt α (t (k + 2) - t (k + 1)) +
      2 * M * kernelInt α (t (k + 1) - t k)) + |Lt| * (t (k + 2) - t (k + 1)))
      Filter.atTop (nhds 0) := by
    have hK1 : Filter.Tendsto (fun k => kernelInt α (t (k + 2) - t (k + 1))) Filter.atTop
        (nhds 0) := hK0.comp (Filter.tendsto_add_atTop_nat 1)
    have hh1 : Filter.Tendsto (fun k => t (k + 2) - t (k + 1)) Filter.atTop (nhds 0) :=
      hh0.comp (Filter.tendsto_add_atTop_nat 1)
    simpa using (((hK1.const_mul (4 * M)).add (hK0.const_mul (2 * M))).const_mul |Lu|).add
      (hh1.const_mul |Lt|)
  -- Eventually both forcing differences entering a proposal are at most `Γ(α+1) ε / 2`.
  have hc0 : 0 < Gamma (α + 1) * ε / 2 := half_pos (mul_pos (Gamma_add_one_pos hα0) hε)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hβ.eventually_lt_const hc0)
  have hsmall : ∀ k, K₀ + 1 ≤ k →
      ‖f (U (k + 1)) (t (k + 1)) - f (U k) (t k)‖ ≤ Gamma (α + 1) * ε / 2 := by
    intro k hkK
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact (hGinc j).trans (hK₀ j (by omega)).le
  -- From then on each step is at least `min(Δt_max, h_k, h_{k+1})`.
  have hlow : ∀ k, K₀ + 1 ≤ k →
      min dtmax (min (t (k + 1) - t k) (t (k + 2) - t (k + 1))) ≤ t (k + 3) - t (k + 2) := by
    intro k hkK
    have hp := pcProposal_ge_of_differences_le (T := T) (dtmax := dtmax) hα0 hε
      (hstep_pos k) (hstep_pos (k + 1)) (hsmall k hkK) (hsmall (k + 1) (by omega))
    have heq := hk k (hall (k + 2))
    have hlt := hall (k + 3)
    rcases le_or_gt (T - t (k + 2)) (min dtmax (min (t (k + 1) - t k) (t (k + 2) - t (k + 1))))
      with hR | hR
    · exfalso
      have : min (min (T - t (k + 2)) dtmax) (min (t (k + 1) - t k) (t (k + 2) - t (k + 1))) =
          T - t (k + 2) := by
        rw [min_assoc]
        exact min_eq_left hR
      linarith
    · have : min (min (T - t (k + 2)) dtmax) (min (t (k + 1) - t k) (t (k + 2) - t (k + 1))) =
          min dtmax (min (t (k + 1) - t k) (t (k + 2) - t (k + 1))) := by
        rw [min_assoc]
        exact min_eq_right hR.le
      linarith
  -- By induction, the steps after `K₀ + 1` are bounded below by `b > 0`.
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = K₀ + 1 := ⟨_, rfl⟩
  set b := min dtmax (min (t (K₁ + 1) - t K₁) (t (K₁ + 2) - t (K₁ + 1)))
  have hb : 0 < b := lt_min hdt (lt_min (sub_pos.mpr (hstep_pos _)) (sub_pos.mpr (hstep_pos _)))
  have hind : ∀ n, b ≤ t (K₁ + n + 1) - t (K₁ + n) ∧ b ≤ t (K₁ + n + 2) - t (K₁ + n + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [add_zero]
      exact ⟨(min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    | succ n ih =>
      have hl := hlow (K₁ + n) (by omega)
      have hbd : b ≤ dtmax := min_le_left _ _
      rw [show K₁ + (n + 1) + 1 = K₁ + n + 2 by omega, show K₁ + (n + 1) = K₁ + n + 1 by omega,
        show K₁ + n + 1 + 2 = K₁ + n + 3 by omega]
      exact ⟨ih.2, le_trans (le_min hbd (le_min ih.1 ih.2)) hl⟩
  -- This contradicts `h_k → 0`.
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hh0.eventually_lt_const hb)
  have hlt := hN (K₁ + N) (by omega)
  have hge := (hind N).1
  linarith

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
