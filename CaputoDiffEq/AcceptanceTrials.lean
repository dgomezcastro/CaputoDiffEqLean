import CaputoDiffEq.ComputableBounds

/-!
# The trial steps of the acceptance rule (Theorem F.1)

`pc_acceptance_terminates` (Acceptance.lean) proves the finite acceptance of Theorem F.1 for
abstract test quantities `d k h` and `H k h`, and assumes the bounds
`d_k ≤ 2M h^α/Γ(2+α)` and `H_{k-1} ≤ 2 L_u M K_{α+1}(h/2) + L_t h/2` for every trial length `h`.
This file models the trial steps and the accept-or-halve rule, derives these bounds from
(7.6), and proves Theorem F.1 for the mesh that the rule generates. The trial node `t_k` of the
manuscript is `t_{n+1}` here, where `n = k - 1` is the index of the last accepted node.

## The trial step

* `trialNodes`, `trialValues`: the accepted nodes and values, followed by the trial node
  `t_n + h` and the trial value.
* `trialPredictor`, `trialCorrector`: the AB1 predictor `V^P_{n+1}` and the AM2 corrector
  `U_{n+1}` of (3.10), recomputed from the accepted history for each trial length `h`.
* `trialDiscrepancy`: `d_{n+1} = h^α/Γ(2+α) |G_{n+1} - f(V^P_{n+1}, t_{n+1})|`, computed with
  (7.5). `trialDiscrepancy_eq_norm_sub` proves that it equals `|Û(t_{n+1}) - U_{n+1}|` for the
  continuous approximation `Û` of the trial.
* `trialIndicator`: the indicator `H_n` of (F.1) on the trial cell `[t_n, t_n + h]`, with the
  provisional value `G_{n+1}`.
* `IsPCHistory.trial`, `trialMesh`: the accepted nodes followed by the trial node form a mesh of
  `[0, t_n + h]`, and the trial values are the PC values on it.

## Main results

* `trialDiscrepancy_le`, `norm_trialApprox_sub_le`, `trialIndicator_le`: under (7.6), a trial of
  length `h` has `d_{n+1} ≤ 2M h^α/Γ(2+α)` and `H_n ≤ 2 L_u M K_{α+1}(h/2) + L_t h/2`, the two
  bounds in the proof of Theorem F.1. The last two apply
  `ComputableBounds.pc_nodal_discrepancy_le` and `ComputableBounds.pcIndicator_le` to the last
  cell of the trial mesh.
* `step`, `run`: the rule of Theorem F.1, one trial at a time. The first trial has length `T`.
  A rejected length is halved. After an acceptance, the next length is the accepted one,
  doubled if both tests (F.2) pass with half their limits, and limited to `T - t_{n+1}`.
* `run_invariant`: in every state of the rule, the accepted nodes and values are PC values on a
  mesh of `[0, t_n]`, and every accepted cell passed both tests (F.2).
* `run_reaches_T`: **Theorem F.1, finite acceptance.** If (7.6) holds with one `M` for every
  trial that the rule performs, including rejected trials, and `|f(u₀, 0)| ≤ M`, then the rule
  reaches `T` after finitely many trials. The proof applies `pc_acceptance_terminates` to the
  accepted states.
* `RunInvariant.error_le`: **Theorem F.1, accuracy.** When the rule has reached `T`, `Û` and the
  computed values have absolute error at most `tol`, by
  `ComputableBounds.pc_acceptance_error_computable`. This part does not use (7.6).
* `pc_acceptance_rule`: **Theorem F.1** for the generated mesh. Under (7.6) the rule reaches
  `T` after finitely many trials; its accepted nodes form a mesh of `[0, T]`, its accepted
  values are the PC values on that mesh, and their errors are at most `tol`.

The tests at acceptance carry over to the final mesh because `d_k` and `H_{k-1}` depend only on
`t_0, …, t_k` and `G_0, …, G_k` (`pcPredictor_congr`, `pcIndicator_congr`).

## Not formalized

* Floating-point arithmetic. As in the manuscript, the rule runs in exact arithmetic.
* The cost discussion after Theorem F.1, which first tests `H_{k-1}` with its local bound
  `2 M_{k-1} K_{α+1}(h_{k-1}/2)` and computes `F(t_k) - F(t_{k-1})` only if needed. Since
  `L_u, C_T ≥ 0`, this two-stage test accepts exactly when `C_T H_{k-1} ≤ tol/2`, which is the
  test modelled here.
* The combination of (F.2) with the step proposal of Algorithm 2, and the derivation of (7.6)
  from (Lip) on `ℝ^d` with Theorem 4.3, both discussed after Theorem F.1. Here (7.6) is a
  hypothesis, as in the statement of Theorem F.1.
-/

set_option autoImplicit false

open Real Set Finset MeasureTheory

namespace CaputoDiffEq.AcceptanceTrials

open ComputableBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The quantities at node `k` depend only on the nodes and values up to `k` -/

/-- The AB1 weight `A_{k,i}`, `i < k`, depends only on the nodes `t_0, …, t_k`. -/
lemma ab1Weight_congr {α : ℝ} {t t' : ℕ → ℝ} {k i : ℕ} (hi : i < k)
    (ht : ∀ j ≤ k, t j = t' j) : ab1Weight α t k i = ab1Weight α t' k i := by
  rw [ab1Weight, ab1Weight, ht k le_rfl, ht i hi.le, ht (i + 1) hi]

/-- The AM2 weight `B_{k,i}`, `i < k`, depends only on the nodes `t_0, …, t_k`. -/
lemma am2Left_congr {α : ℝ} {t t' : ℕ → ℝ} {k i : ℕ} (hi : i < k)
    (ht : ∀ j ≤ k, t j = t' j) : am2Left α t k i = am2Left α t' k i := by
  rw [am2Left, am2Left, ht k le_rfl, ht i hi.le, ht (i + 1) hi]

/-- The AM2 weight `C_{k,i+1}`, `i < k`, depends only on the nodes `t_0, …, t_k`. -/
lemma am2Right_congr {α : ℝ} {t t' : ℕ → ℝ} {k i : ℕ} (hi : i < k)
    (ht : ∀ j ≤ k, t j = t' j) : am2Right α t k i = am2Right α t' k i := by
  rw [am2Right, am2Right, ht k le_rfl, ht i hi.le, ht (i + 1) hi]

/-- The AM2 weight `A^{AM2}_{k,i}`, `i ≤ k`, depends only on the nodes `t_0, …, t_k`. -/
lemma am2Weight_congr {α : ℝ} {t t' : ℕ → ℝ} {k i : ℕ} (hi : i ≤ k)
    (ht : ∀ j ≤ k, t j = t' j) : am2Weight α t k i = am2Weight α t' k i := by
  unfold am2Weight
  split_ifs with h1 h2 h2
  · rw [am2Left_congr h1 ht, am2Right_congr (by omega) ht]
  · rw [am2Left_congr h1 ht]
  · rw [am2Right_congr (by omega) ht]
  · rfl

/-- The AB1 history sum at node `k` depends only on `t_0, …, t_k` and `U_0, …, U_{k-1}`. -/
lemma ab1Sum_congr {α : ℝ} {f : E → ℝ → E} {t t' : ℕ → ℝ} {U U' : ℕ → E} {k : ℕ}
    (ht : ∀ j ≤ k, t j = t' j) (hU : ∀ j < k, U j = U' j) :
    ab1Sum α t f U k = ab1Sum α t' f U' k := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [ab1Weight_congr hi' ht, hU i hi', ht i hi'.le]

/-- The AM2 history sum at node `k` depends only on `t_0, …, t_k` and `U_0, …, U_{k-1}`. -/
lemma am2Sum_congr {α : ℝ} {f : E → ℝ → E} {t t' : ℕ → ℝ} {U U' : ℕ → E} {k : ℕ}
    (ht : ∀ j ≤ k, t j = t' j) (hU : ∀ j < k, U j = U' j) :
    am2Sum α t f U k = am2Sum α t' f U' k := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [am2Weight_congr hi'.le ht, hU i hi', ht i hi'.le]

/-- The AB1 predictor `V^P_k` depends only on `t_0, …, t_k` and `U_0, …, U_{k-1}`. -/
lemma pcPredictor_congr {α : ℝ} {f : E → ℝ → E} {u0 : E} {t t' : ℕ → ℝ} {U U' : ℕ → E}
    {k : ℕ} (ht : ∀ j ≤ k, t j = t' j) (hU : ∀ j < k, U j = U' j) :
    pcPredictor α t f u0 U k = pcPredictor α t' f u0 U' k := by
  rw [pcPredictor, pcPredictor, ab1Sum_congr ht hU]

omit [NormedSpace ℝ E] in
/-- `F(t_k)` depends only on `t_0, …, t_k` and `G_0, …, G_k`. -/
lemma slopeMajorant_congr {α : ℝ} {t t' : ℕ → ℝ} {G G' : ℕ → E} {k : ℕ}
    (ht : ∀ j ≤ k, t j = t' j) (hG : ∀ j ≤ k, G j = G' j) :
    slopeMajorant α t G k = slopeMajorant α t' G' k := by
  unfold slopeMajorant
  rw [hG 0 (Nat.zero_le _), ht k le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [ab1Weight_congr hj' ht, hG j hj'.le, hG (j + 1) hj', ht j hj'.le, ht (j + 1) hj']

omit [NormedSpace ℝ E] in
/-- The running maximum `max_{j ≤ n} |G_j|` depends only on `G_0, …, G_n`. -/
lemma forcingMax_congr {G G' : ℕ → E} {n : ℕ} (hG : ∀ j ≤ n, G j = G' j) :
    forcingMax G n = forcingMax G' n := by
  unfold forcingMax
  exact Finset.sup'_congr _ rfl fun j hj => by
    rw [hG j (by have := Finset.mem_range.mp hj; omega)]

omit [NormedSpace ℝ E] in
/-- The indicator `H_i` of (F.1) depends only on `t_0, …, t_{i+1}` and `G_0, …, G_{i+1}`. -/
lemma pcIndicator_congr {α Lu Lt : ℝ} {t t' : ℕ → ℝ} {G G' : ℕ → E} {i : ℕ}
    (ht : ∀ j ≤ i + 1, t j = t' j) (hG : ∀ j ≤ i + 1, G j = G' j) :
    pcIndicator α Lu Lt t G i = pcIndicator α Lu Lt t' G' i := by
  unfold pcIndicator
  rw [slopeMajorant_congr ht hG,
    slopeMajorant_congr (fun j hj => ht j (by omega)) (fun j hj => hG j (by omega)),
    forcingMax_congr hG, ht i (by omega), ht (i + 1) le_rfl]

/-! ### The trial step -/

/-- The nodes of a trial step of length `h` from the last accepted node `t_n`: the accepted
nodes `t_0, …, t_n`, then the trial node `t_n + h`. -/
def trialNodes (t : ℕ → ℝ) (n : ℕ) (h : ℝ) (i : ℕ) : ℝ :=
  if i ≤ n then t i else t n + h

/-- The values of a trial step: the accepted values `U_0, …, U_n`, then the trial value `W`. -/
def trialValues (U : ℕ → E) (n : ℕ) (W : E) (i : ℕ) : E :=
  if i ≤ n then U i else W

/-- The trial nodes up to `n` are the accepted nodes. -/
lemma trialNodes_of_le (t : ℕ → ℝ) {n i : ℕ} (h : ℝ) (hi : i ≤ n) : trialNodes t n h i = t i :=
  ite_eq_left hi

/-- The trial node is `t_{n+1} = t_n + h`. -/
lemma trialNodes_succ (t : ℕ → ℝ) (n : ℕ) (h : ℝ) : trialNodes t n h (n + 1) = t n + h :=
  ite_eq_right (by omega)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The trial values up to `n` are the accepted values. -/
lemma trialValues_of_le (U : ℕ → E) {n i : ℕ} (W : E) (hi : i ≤ n) : trialValues U n W i = U i :=
  ite_eq_left hi

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The trial value at the trial node is `W`. -/
lemma trialValues_succ (U : ℕ → E) (n : ℕ) (W : E) : trialValues U n W (n + 1) = W :=
  ite_eq_right (by omega)

/-- The AB1 predictor `V^P_{n+1}` of the trial step of length `h`, computed from the accepted
nodes `t_0, …, t_n` and values `U_0, …, U_n`. -/
noncomputable def trialPredictor (α : ℝ) (f : E → ℝ → E) (u0 : E) (t : ℕ → ℝ) (U : ℕ → E)
    (n : ℕ) (h : ℝ) : E :=
  pcPredictor α (trialNodes t n h) f u0 U (n + 1)

/-- The AM2 corrector `U_{n+1}` (3.10) of the trial step of length `h`, computed from the
accepted history and the predictor. -/
noncomputable def trialCorrector (α : ℝ) (f : E → ℝ → E) (u0 : E) (t : ℕ → ℝ) (U : ℕ → E)
    (n : ℕ) (h : ℝ) : E :=
  u0 + am2Sum α (trialNodes t n h) f U (n + 1) +
    am2Weight α (trialNodes t n h) (n + 1) (n + 1) • f (trialPredictor α f u0 t U n h) (t n + h)

/-- The forcing values `G_i = f(U_i, t_i)`, `i ≤ n + 1`, of the trial step: the accepted values
followed by `G_{n+1} = f(U_{n+1}, t_n + h)`. -/
noncomputable def trialForcing (α : ℝ) (f : E → ℝ → E) (u0 : E) (t : ℕ → ℝ) (U : ℕ → E)
    (n : ℕ) (h : ℝ) (i : ℕ) : E :=
  f (trialValues U n (trialCorrector α f u0 t U n h) i) (trialNodes t n h i)

/-- The nodal discrepancy `d_{n+1} = h^α/Γ(2+α) |G_{n+1} - f(V^P_{n+1}, t_{n+1})|` of the trial
step, computed with (7.5). This is `d_k` of (F.2) with `k = n + 1`;
`trialDiscrepancy_eq_norm_sub` shows that it equals `|Û(t_{n+1}) - U_{n+1}|`. -/
noncomputable def trialDiscrepancy (α : ℝ) (f : E → ℝ → E) (u0 : E) (t : ℕ → ℝ) (U : ℕ → E)
    (n : ℕ) (h : ℝ) : ℝ :=
  h ^ α / Gamma (2 + α) *
    ‖f (trialCorrector α f u0 t U n h) (t n + h) - f (trialPredictor α f u0 t U n h) (t n + h)‖

/-- The indicator (F.1) on the trial cell `[t_n, t_n + h]`, with the provisional value
`G_{n+1}`. This is `H_{k-1}` of (F.2) with `k = n + 1`. -/
noncomputable def trialIndicator (α Lu Lt : ℝ) (f : E → ℝ → E) (u0 : E) (t : ℕ → ℝ) (U : ℕ → E)
    (n : ℕ) (h : ℝ) : ℝ :=
  pcIndicator α Lu Lt (trialNodes t n h) (trialForcing α f u0 t U n h) n

/-! ### Accepted histories -/

/-- An accepted history: nodes `0 = t_0 < t_1 < ⋯ < t_n` and values `U_0 = u₀, U_1, …, U_n`
that satisfy the predictor–corrector relations (3.10) on these nodes. -/
def IsPCHistory (α : ℝ) (f : E → ℝ → E) (u0 : E) (t : ℕ → ℝ) (U : ℕ → E) (n : ℕ) : Prop :=
  t 0 = 0 ∧ (∀ i < n, t i < t (i + 1)) ∧ U 0 = u0 ∧
    ∀ k, 1 ≤ k → k ≤ n →
      U k = u0 + am2Sum α t f U k + am2Weight α t k k • f (pcPredictor α t f u0 U k) (t k)

/-- The mesh `0 = t_0 < ⋯ < t_n = T` of an accepted history that ends at `T`. -/
def IsPCHistory.mesh {α : ℝ} {f : E → ℝ → E} {u0 : E} {t : ℕ → ℝ} {U : ℕ → E} {n : ℕ}
    (hist : IsPCHistory α f u0 t U n) {T : ℝ} (hT : t n = T) : Mesh T where
  N := n
  t := t
  t_zero := hist.1
  t_last := hT
  lt_succ := hist.2.1

/-- The values of an accepted history are the PC values on its mesh. -/
lemma IsPCHistory.isPCSolution {α : ℝ} {f : E → ℝ → E} {u0 : E} {t : ℕ → ℝ} {U : ℕ → E}
    {n : ℕ} (hist : IsPCHistory α f u0 t U n) {T : ℝ} (hT : t n = T) :
    IsPCSolution α (hist.mesh hT) f u0 U :=
  ⟨hist.2.2.1, hist.2.2.2⟩

/-- **The mesh of a trial.** A trial step of length `h > 0` extends an accepted history: the
accepted nodes followed by `t_n + h`, and the accepted values followed by the trial corrector,
form an accepted history with `n + 1` cells. -/
theorem IsPCHistory.trial {α : ℝ} {f : E → ℝ → E} {u0 : E} {t : ℕ → ℝ} {U : ℕ → E} {n : ℕ}
    (hist : IsPCHistory α f u0 t U n) {h : ℝ} (hh : 0 < h) :
    IsPCHistory α f u0 (trialNodes t n h) (trialValues U n (trialCorrector α f u0 t U n h))
      (n + 1) := by
  obtain ⟨ht0, hmono, hU0, hpc⟩ := hist
  set W := trialCorrector α f u0 t U n h
  have hpre : ∀ k ≤ n, ∀ j ≤ k, t j = trialNodes t n h j := fun k hk j hj =>
    (trialNodes_of_le t h (hj.trans hk)).symm
  have hpreU : ∀ k ≤ n + 1, ∀ j < k, U j = trialValues U n W j := fun k hk j hj =>
    (trialValues_of_le U W (by omega)).symm
  refine ⟨by rw [trialNodes_of_le t h (Nat.zero_le n), ht0], fun i hi => ?_,
    by rw [trialValues_of_le U W (Nat.zero_le n), hU0], fun k hk1 hk => ?_⟩
  · rcases Nat.lt_or_ge i n with hin | hin
    · rw [trialNodes_of_le t h hin.le, trialNodes_of_le t h hin]
      exact hmono i hin
    · have hi' : i = n := by omega
      subst hi'
      rw [trialNodes_of_le t h le_rfl, trialNodes_succ]
      linarith
  · rcases Nat.lt_or_ge k (n + 1) with hkn | hkn
    · have hk' : k ≤ n := by omega
      rw [trialValues_of_le U W hk', hpc k hk1 hk', am2Sum_congr (hpre k hk') (hpreU k hk),
        am2Weight_congr le_rfl (hpre k hk'), pcPredictor_congr (hpre k hk') (hpreU k hk),
        trialNodes_of_le t h hk']
    · have hk' : k = n + 1 := by omega
      subst hk'
      rw [trialValues_succ, trialNodes_succ,
        ← am2Sum_congr (fun j _ => rfl) (hpreU (n + 1) le_rfl),
        ← pcPredictor_congr (fun j _ => rfl) (hpreU (n + 1) le_rfl)]
      rfl

/-- The mesh `0 = t_0 < ⋯ < t_n < t_n + h` of `[0, t_n + h]` formed by the accepted nodes and
the node of a trial step of length `h > 0`. -/
noncomputable def trialMesh {α h : ℝ} {f : E → ℝ → E} {u0 : E} {t : ℕ → ℝ} {U : ℕ → E} {n : ℕ}
    (hist : IsPCHistory α f u0 t U n) (hh : 0 < h) : Mesh (t n + h) :=
  (hist.trial hh).mesh (trialNodes_succ t n h)

/-- The accepted values followed by the trial corrector are the PC values on the trial mesh. -/
lemma trialMesh_isPCSolution {α h : ℝ} {f : E → ℝ → E} {u0 : E} {t : ℕ → ℝ} {U : ℕ → E}
    {n : ℕ} (hist : IsPCHistory α f u0 t U n) (hh : 0 < h) :
    IsPCSolution α (trialMesh hist hh) f u0 (trialValues U n (trialCorrector α f u0 t U n h)) :=
  (hist.trial hh).isPCSolution _

/-! ### The bounds on `d_k` and `H_{k-1}` for a trial -/

/-- **Identity (7.5) for a trial.** Let `I_h G` be the piecewise linear interpolant of the
forcing values of a trial step of length `h > 0` on the trial mesh, and
`Û(τ) = u₀ + ∫₀^τ K_α(τ - s) (I_h G)(s) ds` the continuous approximation (7.5). Then the
discrepancy computed by (7.5) is `d_{n+1} = |Û(t_n + h) - U_{n+1}|`. -/
theorem trialDiscrepancy_eq_norm_sub [CompleteSpace E] {α h : ℝ} (hα : 0 < α) {f : E → ℝ → E}
    {u0 : E} {t : ℕ → ℝ} {U : ℕ → E} {n : ℕ} (hist : IsPCHistory α f u0 t U n) (hh : 0 < h)
    {Ghat Uhat : ℝ → E}
    (hGhat : ∀ i < (trialMesh hist hh).N, ∀ s ∈ Icc ((trialMesh hist hh).t i)
        ((trialMesh hist hh).t (i + 1)),
      Ghat s = trialForcing α f u0 t U n h i + ((s - (trialMesh hist hh).t i) /
        (trialMesh hist hh).h i) • (trialForcing α f u0 t U n h (i + 1) -
          trialForcing α f u0 t U n h i))
    (hUhat : ∀ τ ∈ Icc 0 (t n + h), Uhat τ = u0 + ∫ s in (0 : ℝ)..τ, kernel α (τ - s) • Ghat s) :
    trialDiscrepancy α f u0 t U n h = ‖Uhat (t n + h) - trialCorrector α f u0 t U n h‖ := by
  have key := pc_nodal_discrepancy hα (trialMesh hist hh) (trialMesh_isPCSolution hist hh)
    (fun i _ => rfl) hGhat hUhat (k := n + 1) (by omega) le_rfl
  have hpred : pcPredictor α (trialNodes t n h) f u0
      (trialValues U n (trialCorrector α f u0 t U n h)) (n + 1) = trialPredictor α f u0 t U n h :=
    pcPredictor_congr (fun j _ => rfl) fun j hj => trialValues_of_le U _ (by omega)
  have hstep : (trialMesh hist hh).h (n + 1 - 1) = h := by
    simp only [Mesh.h, trialMesh, IsPCHistory.mesh, Nat.add_sub_cancel, trialNodes_succ,
      trialNodes_of_le t h le_rfl, add_sub_cancel_left]
  simp only [trialMesh, IsPCHistory.mesh] at key hstep
  rw [hstep, hpred, trialNodes_succ, trialValues_succ] at key
  rw [key, trialDiscrepancy]

/-- **The bound on `d_k` for a trial.** If (7.6) holds for a trial of length `h ≥ 0`, that is,
`|f(U_{n+1}, t_{n+1})| ≤ M` and `|f(V^P_{n+1}, t_{n+1})| ≤ M` for its corrector and predictor at
`t_{n+1} = t_n + h`, then `d_{n+1} ≤ 2 M h^α/Γ(2+α)`. -/
theorem trialDiscrepancy_le {α h M : ℝ} (hα : 0 < α) (hh : 0 ≤ h) {f : E → ℝ → E} {u0 : E}
    {t : ℕ → ℝ} {U : ℕ → E} {n : ℕ}
    (hW : ‖f (trialCorrector α f u0 t U n h) (t n + h)‖ ≤ M)
    (hV : ‖f (trialPredictor α f u0 t U n h) (t n + h)‖ ≤ M) :
    trialDiscrepancy α f u0 t U n h ≤ 2 * M * h ^ α / Gamma (2 + α) := by
  have hc : 0 ≤ h ^ α / Gamma (2 + α) :=
    div_nonneg (rpow_nonneg hh _) (Gamma_pos_of_pos (by linarith)).le
  calc trialDiscrepancy α f u0 t U n h ≤ h ^ α / Gamma (2 + α) * (M + M) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hW hV)) hc
    _ = 2 * M * h ^ α / Gamma (2 + α) := by ring

/-- The bound on `d_k` for a trial, stated for `d_{n+1} = |Û(t_n + h) - U_{n+1}|` with the
continuous approximation `Û` of the trial mesh. This is
`ComputableBounds.pc_nodal_discrepancy_le` on the last cell of the trial mesh. -/
theorem norm_trialApprox_sub_le [CompleteSpace E] {α h M : ℝ} (hα : 0 < α) {f : E → ℝ → E}
    {u0 : E} {t : ℕ → ℝ} {U : ℕ → E} {n : ℕ} (hist : IsPCHistory α f u0 t U n) (hh : 0 < h)
    {Ghat Uhat : ℝ → E}
    (hGhat : ∀ i < (trialMesh hist hh).N, ∀ s ∈ Icc ((trialMesh hist hh).t i)
        ((trialMesh hist hh).t (i + 1)),
      Ghat s = trialForcing α f u0 t U n h i + ((s - (trialMesh hist hh).t i) /
        (trialMesh hist hh).h i) • (trialForcing α f u0 t U n h (i + 1) -
          trialForcing α f u0 t U n h i))
    (hUhat : ∀ τ ∈ Icc 0 (t n + h), Uhat τ = u0 + ∫ s in (0 : ℝ)..τ, kernel α (τ - s) • Ghat s)
    (hW : ‖f (trialCorrector α f u0 t U n h) (t n + h)‖ ≤ M)
    (hV : ‖f (trialPredictor α f u0 t U n h) (t n + h)‖ ≤ M) :
    ‖Uhat (t n + h) - trialCorrector α f u0 t U n h‖ ≤ 2 * M * h ^ α / Gamma (2 + α) := by
  have hpred : pcPredictor α (trialNodes t n h) f u0
      (trialValues U n (trialCorrector α f u0 t U n h)) (n + 1) = trialPredictor α f u0 t U n h :=
    pcPredictor_congr (fun j _ => rfl) fun j hj => trialValues_of_le U _ (by omega)
  have key := pc_nodal_discrepancy_le hα (trialMesh hist hh) (trialMesh_isPCSolution hist hh)
    (fun i _ => rfl) hGhat hUhat (k := n + 1) (by omega) le_rfl (M := M) (by
      simp only [trialMesh, IsPCHistory.mesh]
      rw [hpred, trialValues_succ, trialNodes_succ]
      exact ⟨hW, hV⟩)
  have hstep : (trialMesh hist hh).h (n + 1 - 1) = h := by
    simp only [Mesh.h, trialMesh, IsPCHistory.mesh, Nat.add_sub_cancel, trialNodes_succ,
      trialNodes_of_le t h le_rfl, add_sub_cancel_left]
  rw [hstep] at key
  simp only [trialMesh, IsPCHistory.mesh] at key
  rwa [trialNodes_succ, trialValues_succ] at key

/-- **The bound on `H_{k-1}` for a trial.** If the forcing values of the accepted history and of
the trial corrector are at most `M`, as (7.6) gives, then a trial of length `h ≥ 0` has
`H_n ≤ 2 L_u M K_{α+1}(h/2) + L_t h/2`. This is `ComputableBounds.pcIndicator_le` on the last
cell of the trial mesh. -/
theorem trialIndicator_le {α Lu Lt M h : ℝ} (hα : 0 < α) (hLu : 0 ≤ Lu) (hh : 0 ≤ h)
    {f : E → ℝ → E} {u0 : E} {t : ℕ → ℝ} {U : ℕ → E} {n : ℕ}
    (hU : ∀ j ≤ n, ‖f (U j) (t j)‖ ≤ M)
    (hW : ‖f (trialCorrector α f u0 t U n h) (t n + h)‖ ≤ M) :
    trialIndicator α Lu Lt f u0 t U n h ≤ 2 * Lu * M * kernelInt α (h / 2) + Lt * h / 2 := by
  have hti : trialNodes t n h n ≤ trialNodes t n h (n + 1) := by
    rw [trialNodes_of_le t h le_rfl, trialNodes_succ]
    linarith
  have hG : ∀ j ≤ n + 1, ‖trialForcing α f u0 t U n h j‖ ≤ M := by
    intro j hj
    rcases Nat.lt_or_ge j (n + 1) with hjn | hjn
    · rw [trialForcing, trialValues_of_le U _ (by omega : j ≤ n),
        trialNodes_of_le t h (by omega : j ≤ n)]
      exact hU j (by omega)
    · obtain rfl : j = n + 1 := by omega
      rw [trialForcing, trialValues_succ, trialNodes_succ]
      exact hW
  have key := pcIndicator_le (Lt := Lt) hα hLu hti hG
  rw [trialNodes_succ, trialNodes_of_le t h le_rfl, add_sub_cancel_left] at key
  exact key

/-! ### The acceptance rule -/

/-- The constant `C_T = K_{α+1}(T) E_α(L_u T^α)` of Theorem F.1. -/
noncomputable def errorConst (α Lu T : ℝ) : ℝ :=
  kernelInt α T * mittagLeffler α (Lu * T ^ α)

/-- `C_T ≥ 0`. -/
lemma errorConst_nonneg {α Lu T : ℝ} (hα : 0 < α) (hLu : 0 ≤ Lu) (hT : 0 ≤ T) :
    0 ≤ errorConst α Lu T :=
  mul_nonneg (kernelInt_nonneg hα hT) (mittagLeffler_nonneg hα (mul_nonneg hLu (rpow_nonneg hT α)))

/-- The tests (F.2) for a trial with discrepancy `d` and indicator `H`:
`d ≤ tol/(2(1 + C_T L_u))` and `C_T H ≤ tol/2`. -/
def PassesTests (α T Lu tol d H : ℝ) : Prop :=
  d ≤ tol / (2 * (1 + errorConst α Lu T * Lu)) ∧ errorConst α Lu T * H ≤ tol / 2

/-- The doubling test: both left-hand sides of (F.2) are at most half their limits. -/
def PassesHalfTests (α T Lu tol d H : ℝ) : Prop :=
  d ≤ tol / (2 * (1 + errorConst α Lu T * Lu)) / 2 ∧ errorConst α Lu T * H ≤ tol / 2 / 2

open Classical in
/-- The length of the first trial after accepting a trial of length `h`, with discrepancy `d`
and indicator `H`, at the new node `t_{n+1}`: the accepted length `h`, doubled if both tests
pass with half their limits, and limited to the remaining time `T - t_{n+1}`. -/
noncomputable def nextLength (α T Lu tol d H tnew h : ℝ) : ℝ :=
  min (T - tnew) (if PassesHalfTests α T Lu tol d H then 2 * h else h)

/-- The next length does not pass `T`. -/
lemma nextLength_le_sub (α T Lu tol d H tnew h : ℝ) :
    nextLength α T Lu tol d H tnew h ≤ T - tnew :=
  min_le_left _ _

/-- The next length is at least the accepted one unless it is limited by `T - t_{n+1}`. -/
lemma min_le_nextLength (α T Lu tol d H tnew : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    min (T - tnew) h ≤ nextLength α T Lu tol d H tnew h := by
  unfold nextLength
  split_ifs
  · exact min_le_min le_rfl (by linarith)
  · exact le_rfl

/-- The next length is positive before `T`. -/
lemma nextLength_pos (α T Lu tol d H : ℝ) {tnew h : ℝ} (htnew : tnew < T) (hh : 0 < h) :
    0 < nextLength α T Lu tol d H tnew h :=
  (lt_min (sub_pos.mpr htnew) hh).trans_le (min_le_nextLength α T Lu tol d H tnew hh.le)

/-- A state of the acceptance rule: the accepted nodes `t_0, …, t_n` and values
`U_0, …, U_n`, and the length `L` of the next trial. The values of `t` and `U` after `n` play
no role. -/
structure RunState (E : Type*) where
  /-- The index of the last accepted node. -/
  n : ℕ
  /-- The accepted nodes. -/
  t : ℕ → ℝ
  /-- The accepted values. -/
  U : ℕ → E
  /-- The length of the next trial. -/
  L : ℝ

open Classical in
/-- One trial of the acceptance rule of Theorem F.1. If `t_n ≥ T`, the rule has stopped and the
state does not change. Otherwise the predictor and the corrector of the trial step of length
`L` are computed from the last accepted node. If the trial passes the tests (F.2), it is
accepted: the node `t_n + L` and the corrector join the history, and the next trial length is
`nextLength`. Otherwise `L` is halved. -/
noncomputable def step (α T Lu Lt tol : ℝ) (f : E → ℝ → E) (u0 : E) (s : RunState E) :
    RunState E :=
  if T ≤ s.t s.n then s
  else if PassesTests α T Lu tol (trialDiscrepancy α f u0 s.t s.U s.n s.L)
      (trialIndicator α Lu Lt f u0 s.t s.U s.n s.L) then
    { n := s.n + 1
      t := trialNodes s.t s.n s.L
      U := trialValues s.U s.n (trialCorrector α f u0 s.t s.U s.n s.L)
      L := nextLength α T Lu tol (trialDiscrepancy α f u0 s.t s.U s.n s.L)
        (trialIndicator α Lu Lt f u0 s.t s.U s.n s.L) (s.t s.n + s.L) s.L }
  else { s with L := s.L / 2 }

/-- The initial state: `t_0 = 0`, `U_0 = u₀`, and a first trial of length `T`. -/
def initState (T : ℝ) (u0 : E) : RunState E where
  n := 0
  t := fun _ => 0
  U := fun _ => u0
  L := T

/-- The state of the rule after `m` trials. -/
noncomputable def run (α T Lu Lt tol : ℝ) (f : E → ℝ → E) (u0 : E) (m : ℕ) : RunState E :=
  (step α T Lu Lt tol f u0)^[m] (initState T u0)

/-- Hypothesis (7.6) for the trial performed at state `s`, if `t_n < T`: the forcing at the
trial corrector and at the trial predictor at `t_n + L` is at most `M`. -/
def TrialForcingLe (α T : ℝ) (f : E → ℝ → E) (u0 : E) (M : ℝ) (s : RunState E) : Prop :=
  s.t s.n < T → ‖f (trialCorrector α f u0 s.t s.U s.n s.L) (s.t s.n + s.L)‖ ≤ M ∧
    ‖f (trialPredictor α f u0 s.t s.U s.n s.L) (s.t s.n + s.L)‖ ≤ M

/-- The discrepancy `d_{i+1} = h_i^α/Γ(2+α) |G_{i+1} - f(V^P_{i+1}, t_{i+1})|` (7.5) at the right
end of cell `i` of a history. -/
noncomputable def cellDiscrepancy (α : ℝ) (f : E → ℝ → E) (u0 : E) (t : ℕ → ℝ) (U : ℕ → E)
    (i : ℕ) : ℝ :=
  (t (i + 1) - t i) ^ α / Gamma (2 + α) *
    ‖f (U (i + 1)) (t (i + 1)) - f (pcPredictor α t f u0 U (i + 1)) (t (i + 1))‖

/-- The invariant of the rule: the accepted data form a history, its last node does not pass
`T`, the next trial length is positive and does not pass `T`, and every accepted cell passed
the tests (F.2). -/
structure RunInvariant (α T Lu Lt tol : ℝ) (f : E → ℝ → E) (u0 : E) (s : RunState E) :
    Prop where
  /-- The accepted nodes and values form a history. -/
  hist : IsPCHistory α f u0 s.t s.U s.n
  /-- The last accepted node does not pass `T`. -/
  le_T : s.t s.n ≤ T
  /-- Before `T`, the next trial length is positive. -/
  L_pos : s.t s.n < T → 0 < s.L
  /-- Before `T`, the next trial does not pass `T`. -/
  L_le : s.t s.n < T → s.L ≤ T - s.t s.n
  /-- Every accepted cell passed the tests (F.2). -/
  tests : ∀ i < s.n, PassesTests α T Lu tol (cellDiscrepancy α f u0 s.t s.U i)
    (pcIndicator α Lu Lt s.t (fun j => f (s.U j) (s.t j)) i)

section Rule

variable {α T Lu Lt tol : ℝ} {f : E → ℝ → E} {u0 : E}

/-- Once `t_n ≥ T`, the rule has stopped. -/
lemma step_of_le {s : RunState E} (hs : T ≤ s.t s.n) : step α T Lu Lt tol f u0 s = s := by
  rw [step, ite_eq_left hs]

/-- A trial that passes (F.2) is accepted. -/
lemma step_of_passes {s : RunState E} (hs : s.t s.n < T)
    (hp : PassesTests α T Lu tol (trialDiscrepancy α f u0 s.t s.U s.n s.L)
      (trialIndicator α Lu Lt f u0 s.t s.U s.n s.L)) :
    step α T Lu Lt tol f u0 s =
      { n := s.n + 1
        t := trialNodes s.t s.n s.L
        U := trialValues s.U s.n (trialCorrector α f u0 s.t s.U s.n s.L)
        L := nextLength α T Lu tol (trialDiscrepancy α f u0 s.t s.U s.n s.L)
          (trialIndicator α Lu Lt f u0 s.t s.U s.n s.L) (s.t s.n + s.L) s.L } := by
  rw [step, ite_eq_right (not_le.mpr hs), ite_eq_left hp]

/-- A trial that fails (F.2) is rejected, and its length is halved. -/
lemma step_of_not_passes {s : RunState E} (hs : s.t s.n < T)
    (hp : ¬ PassesTests α T Lu tol (trialDiscrepancy α f u0 s.t s.U s.n s.L)
      (trialIndicator α Lu Lt f u0 s.t s.U s.n s.L)) :
    step α T Lu Lt tol f u0 s = { s with L := s.L / 2 } := by
  rw [step, ite_eq_right (not_le.mpr hs), ite_eq_right hp]

/-- The rule starts from `initState`. -/
lemma run_zero : run α T Lu Lt tol f u0 0 = initState T u0 := rfl

/-- Each trial applies `step`. -/
lemma run_succ (m : ℕ) :
    run α T Lu Lt tol f u0 (m + 1) = step α T Lu Lt tol f u0 (run α T Lu Lt tol f u0 m) :=
  Function.iterate_succ_apply' _ _ _

/-- The state after `m + i` trials is `i` trials after the state after `m` trials. -/
lemma run_add (m i : ℕ) :
    run α T Lu Lt tol f u0 (m + i) =
      (step α T Lu Lt tol f u0)^[i] (run α T Lu Lt tol f u0 m) := by
  rw [run, run, add_comm, Function.iterate_add_apply]

/-- The discrepancy at the new node of an accepted trial is the trial discrepancy. -/
lemma cellDiscrepancy_trial (t : ℕ → ℝ) (U : ℕ → E) (n : ℕ) (h : ℝ) :
    cellDiscrepancy α f u0 (trialNodes t n h) (trialValues U n (trialCorrector α f u0 t U n h)) n =
      trialDiscrepancy α f u0 t U n h := by
  have hpred : pcPredictor α (trialNodes t n h) f u0
      (trialValues U n (trialCorrector α f u0 t U n h)) (n + 1) = trialPredictor α f u0 t U n h :=
    pcPredictor_congr (fun j _ => rfl) fun j hj => trialValues_of_le U _ (by omega)
  rw [cellDiscrepancy, trialDiscrepancy, hpred, trialNodes_succ, trialNodes_of_le t h le_rfl,
    trialValues_succ, add_sub_cancel_left]

/-- Accepting a trial does not change the discrepancies of the earlier cells. -/
lemma cellDiscrepancy_trial_of_lt (t : ℕ → ℝ) (U : ℕ → E) (n : ℕ) (h : ℝ) (W : E) {i : ℕ}
    (hi : i < n) :
    cellDiscrepancy α f u0 (trialNodes t n h) (trialValues U n W) i =
      cellDiscrepancy α f u0 t U i := by
  rw [cellDiscrepancy, cellDiscrepancy,
    pcPredictor_congr (t' := t) (U' := U) (fun j hj => trialNodes_of_le t h (by omega))
      (fun j hj => trialValues_of_le U W (by omega)),
    trialNodes_of_le t h (by omega : i + 1 ≤ n), trialNodes_of_le t h hi.le,
    trialValues_of_le U W (by omega : i + 1 ≤ n)]

omit [NormedSpace ℝ E] in
/-- Accepting a trial does not change the indicators of the earlier cells. -/
lemma pcIndicator_trial_of_lt (t : ℕ → ℝ) (U : ℕ → E) (n : ℕ) (h : ℝ) (W : E) {i : ℕ}
    (hi : i < n) :
    pcIndicator α Lu Lt (trialNodes t n h) (fun j => f (trialValues U n W j) (trialNodes t n h j))
      i = pcIndicator α Lu Lt t (fun j => f (U j) (t j)) i :=
  pcIndicator_congr (fun j hj => trialNodes_of_le t h (by omega)) fun j hj => by
    rw [trialValues_of_le U W (by omega), trialNodes_of_le t h (by omega)]

/-- The initial state satisfies the invariant. -/
lemma RunInvariant.init (hT : 0 ≤ T) : RunInvariant α T Lu Lt tol f u0 (initState T u0) where
  hist := ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), rfl,
    fun k hk1 hk => absurd hk (by simp only [initState]; omega)⟩
  le_T := hT
  L_pos := fun h => h
  L_le := fun _ => by simp only [initState, sub_zero, le_refl]
  tests := fun i hi => absurd hi (Nat.not_lt_zero _)

/-- One trial preserves the invariant. -/
lemma RunInvariant.step {s : RunState E} (hs : RunInvariant α T Lu Lt tol f u0 s) :
    RunInvariant α T Lu Lt tol f u0 (step α T Lu Lt tol f u0 s) := by
  by_cases hT : T ≤ s.t s.n
  · rw [step_of_le hT]
    exact hs
  have hlt : s.t s.n < T := not_le.mp hT
  have hL := hs.L_pos hlt
  by_cases hp : PassesTests α T Lu tol (trialDiscrepancy α f u0 s.t s.U s.n s.L)
      (trialIndicator α Lu Lt f u0 s.t s.U s.n s.L)
  · rw [step_of_passes hlt hp]
    refine ⟨hs.hist.trial hL, ?_, fun h1 => ?_, fun h1 => ?_, fun i hi => ?_⟩
    · show trialNodes s.t s.n s.L (s.n + 1) ≤ T
      rw [trialNodes_succ]
      linarith [hs.L_le hlt]
    · change trialNodes s.t s.n s.L (s.n + 1) < T at h1
      rw [trialNodes_succ] at h1
      exact nextLength_pos _ _ _ _ _ _ h1 hL
    · show _ ≤ T - trialNodes s.t s.n s.L (s.n + 1)
      rw [trialNodes_succ]
      exact nextLength_le_sub _ _ _ _ _ _ _ _
    · change i < s.n + 1 at hi
      rcases Nat.lt_or_ge i s.n with his | his
      · show PassesTests α T Lu tol
          (cellDiscrepancy α f u0 (trialNodes s.t s.n s.L) (trialValues s.U s.n _) i) _
        rw [cellDiscrepancy_trial_of_lt _ _ _ _ _ his, pcIndicator_trial_of_lt _ _ _ _ _ his]
        exact hs.tests i his
      · obtain rfl : i = s.n := by omega
        show PassesTests α T Lu tol
          (cellDiscrepancy α f u0 (trialNodes s.t s.n s.L) (trialValues s.U s.n _) s.n) _
        rw [cellDiscrepancy_trial]
        exact hp
  · rw [step_of_not_passes hlt hp]
    exact ⟨hs.hist, hs.le_T, fun _ => by positivity, fun h => by linarith [hs.L_le h], hs.tests⟩

/-- Every state of the rule satisfies the invariant. -/
theorem run_invariant (hT : 0 ≤ T) (m : ℕ) :
    RunInvariant α T Lu Lt tol f u0 (run α T Lu Lt tol f u0 m) := by
  induction m with
  | zero => exact RunInvariant.init hT
  | succ m ih =>
    rw [run_succ]
    exact ih.step

/-- Under (7.6) for every trial performed and `|f(u₀, 0)| ≤ M`, every accepted forcing value
is at most `M`. -/
theorem run_forcing_le {M : ℝ} (hM0 : ‖f u0 0‖ ≤ M)
    (hM : ∀ m, TrialForcingLe α T f u0 M (run α T Lu Lt tol f u0 m)) (m : ℕ) :
    ∀ j ≤ (run α T Lu Lt tol f u0 m).n,
      ‖f ((run α T Lu Lt tol f u0 m).U j) ((run α T Lu Lt tol f u0 m).t j)‖ ≤ M := by
  induction m with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := hj.antisymm (Nat.zero_le _)
    exact hM0
  | succ m ih =>
    rw [run_succ]
    by_cases hT : T ≤ (run α T Lu Lt tol f u0 m).t (run α T Lu Lt tol f u0 m).n
    · rw [step_of_le hT]
      exact ih
    have hlt := not_le.mp hT
    set s := run α T Lu Lt tol f u0 m with hs
    by_cases hp : PassesTests α T Lu tol (trialDiscrepancy α f u0 s.t s.U s.n s.L)
        (trialIndicator α Lu Lt f u0 s.t s.U s.n s.L)
    · rw [step_of_passes hlt hp]
      intro j hj
      change j ≤ s.n + 1 at hj
      show ‖f (trialValues s.U s.n _ j) (trialNodes s.t s.n s.L j)‖ ≤ M
      rcases Nat.lt_or_ge j (s.n + 1) with hjn | hjn
      · rw [trialValues_of_le _ _ (by omega), trialNodes_of_le _ _ (by omega)]
        exact ih j (by omega)
      · obtain rfl : j = s.n + 1 := by omega
        rw [trialValues_succ, trialNodes_succ]
        exact (hM m hlt).1
    · rw [step_of_not_passes hlt hp]
      exact ih

/-- Under (7.6), the trial performed at each state before the rule stops satisfies the bounds
`d_{n+1} ≤ 2 M L^α/Γ(2+α)` and `H_n ≤ 2 L_u M K_{α+1}(L/2) + L_t L/2`, where `L` is its
length. -/
theorem run_trial_bounds (hα : 0 < α) (hLu : 0 ≤ Lu) (hT : 0 ≤ T) {M : ℝ} (hM0 : ‖f u0 0‖ ≤ M)
    (hM : ∀ m, TrialForcingLe α T f u0 M (run α T Lu Lt tol f u0 m)) {m : ℕ}
    (hm : (run α T Lu Lt tol f u0 m).t (run α T Lu Lt tol f u0 m).n < T) :
    trialDiscrepancy α f u0 (run α T Lu Lt tol f u0 m).t (run α T Lu Lt tol f u0 m).U
        (run α T Lu Lt tol f u0 m).n (run α T Lu Lt tol f u0 m).L ≤
      2 * M * (run α T Lu Lt tol f u0 m).L ^ α / Gamma (2 + α) ∧
    trialIndicator α Lu Lt f u0 (run α T Lu Lt tol f u0 m).t (run α T Lu Lt tol f u0 m).U
        (run α T Lu Lt tol f u0 m).n (run α T Lu Lt tol f u0 m).L ≤
      2 * Lu * M * kernelInt α ((run α T Lu Lt tol f u0 m).L / 2) +
        Lt * (run α T Lu Lt tol f u0 m).L / 2 := by
  have hL := (run_invariant (Lu := Lu) (Lt := Lt) (tol := tol) (f := f) (u0 := u0) hT m).L_pos hm
  exact ⟨trialDiscrepancy_le hα hL.le (hM m hm).1 (hM m hm).2,
    trialIndicator_le hα hLu hL.le (run_forcing_le hM0 hM m) (hM m hm).1⟩

/-- While the trials fail, the rule halves the length: if the trials of lengths `L/2^{i'}`,
`i' < i`, from an unfinished state all fail, then `i` trials lead to length `L/2^i`. -/
lemma iterate_step_of_fail {s : RunState E} (hs : s.t s.n < T) {i : ℕ}
    (hfail : ∀ i' < i, ¬ PassesTests α T Lu tol (trialDiscrepancy α f u0 s.t s.U s.n (s.L / 2 ^ i'))
      (trialIndicator α Lu Lt f u0 s.t s.U s.n (s.L / 2 ^ i'))) :
    (step α T Lu Lt tol f u0)^[i] s = { s with L := s.L / 2 ^ i } := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, div_one]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih fun i' hi' => hfail i' (by omega),
      step_of_not_passes (s := { s with L := s.L / 2 ^ i }) hs (hfail i (by omega)), pow_succ,
      ← div_div]

open Classical in
/-- The number of trials that the rule rejects at state `s` before it accepts one: the least
`j` such that the trial of length `L/2^j` passes (F.2), or `0` if none passes. -/
noncomputable def numRejected (α T Lu Lt tol : ℝ) (f : E → ℝ → E) (u0 : E) (s : RunState E) :
    ℕ :=
  if h : ∃ j : ℕ, PassesTests α T Lu tol (trialDiscrepancy α f u0 s.t s.U s.n (s.L / 2 ^ j))
      (trialIndicator α Lu Lt f u0 s.t s.U s.n (s.L / 2 ^ j)) then Nat.find h else 0

/-- If some halving passes, `numRejected` is the first that does. -/
lemma numRejected_spec {s : RunState E}
    (h : ∃ j : ℕ, PassesTests α T Lu tol (trialDiscrepancy α f u0 s.t s.U s.n (s.L / 2 ^ j))
      (trialIndicator α Lu Lt f u0 s.t s.U s.n (s.L / 2 ^ j))) :
    PassesTests α T Lu tol
        (trialDiscrepancy α f u0 s.t s.U s.n (s.L / 2 ^ numRejected α T Lu Lt tol f u0 s))
        (trialIndicator α Lu Lt f u0 s.t s.U s.n (s.L / 2 ^ numRejected α T Lu Lt tol f u0 s)) ∧
      ∀ i < numRejected α T Lu Lt tol f u0 s,
        ¬ PassesTests α T Lu tol (trialDiscrepancy α f u0 s.t s.U s.n (s.L / 2 ^ i))
          (trialIndicator α Lu Lt f u0 s.t s.U s.n (s.L / 2 ^ i)) := by
  classical
  unfold numRejected
  rw [dite_eq_left h]
  exact ⟨Nat.find_spec h, fun i hi => Nat.find_min h hi⟩

/-- After `j` rejections, the trial of length `L/2^j` passes, and the rule accepts it. -/
lemma iterate_step_accept {s : RunState E} (hs : s.t s.n < T) {j : ℕ}
    (hfail : ∀ i' < j, ¬ PassesTests α T Lu tol (trialDiscrepancy α f u0 s.t s.U s.n (s.L / 2 ^ i'))
      (trialIndicator α Lu Lt f u0 s.t s.U s.n (s.L / 2 ^ i')))
    (hpass : PassesTests α T Lu tol (trialDiscrepancy α f u0 s.t s.U s.n (s.L / 2 ^ j))
      (trialIndicator α Lu Lt f u0 s.t s.U s.n (s.L / 2 ^ j))) :
    (step α T Lu Lt tol f u0)^[j + 1] s =
      { n := s.n + 1
        t := trialNodes s.t s.n (s.L / 2 ^ j)
        U := trialValues s.U s.n (trialCorrector α f u0 s.t s.U s.n (s.L / 2 ^ j))
        L := nextLength α T Lu tol (trialDiscrepancy α f u0 s.t s.U s.n (s.L / 2 ^ j))
          (trialIndicator α Lu Lt f u0 s.t s.U s.n (s.L / 2 ^ j)) (s.t s.n + s.L / 2 ^ j)
          (s.L / 2 ^ j) } := by
  rw [Function.iterate_succ_apply', iterate_step_of_fail hs hfail]
  exact step_of_passes hs hpass

/-- The number of trials after which the rule has accepted `k` steps, provided that it has not
stopped and that every halving before has stopped: `acceptIndex (k + 1)` adds to
`acceptIndex k` the rejected trials and the accepted trial of step `k + 1`. -/
noncomputable def acceptIndex (α T Lu Lt tol : ℝ) (f : E → ℝ → E) (u0 : E) : ℕ → ℕ
  | 0 => 0
  | k + 1 => acceptIndex α T Lu Lt tol f u0 k +
      (numRejected α T Lu Lt tol f u0 (run α T Lu Lt tol f u0 (acceptIndex α T Lu Lt tol f u0 k))
        + 1)

/-- **Theorem F.1, finite acceptance.** Let `α > 0`, `T ≥ 0`, `tol > 0` and `L_u ≥ 0`. Suppose that
(7.6) holds with one `M` for all trials, including rejected trials: `|f(u₀, 0)| ≤ M`, and every
trial that the rule performs has `|f(U_{n+1}, t_{n+1})| ≤ M` and `|f(V^P_{n+1}, t_{n+1})| ≤ M`.
Then the rule reaches `T` after finitely many trials: some state has `t_n = T`.

If the rule never stopped, every halving would stop: by `trialDiscrepancy_le` and
`trialIndicator_le`, the trials of length at most `δ` pass (`pc_trials_pass`). The accepted
states would then satisfy the hypotheses of `pc_acceptance_terminates`, with the test
quantities `min(d_{n+1}, 2 M h^α/Γ(2+α))` and `min(H_n, 2 L_u M K_{α+1}(h/2) + L_t h/2)`; these
agree with `d_{n+1}` and `H_n` on the trials that the rule performs. That theorem gives an
accepted node at `T`, a contradiction. -/
theorem run_reaches_T (hα : 0 < α) (hT : 0 ≤ T) (htol : 0 < tol) (hLu : 0 ≤ Lu) {M : ℝ}
    (hM0 : ‖f u0 0‖ ≤ M) (hM : ∀ m, TrialForcingLe α T f u0 M (run α T Lu Lt tol f u0 m)) :
    ∃ m, (run α T Lu Lt tol f u0 m).t (run α T Lu Lt tol f u0 m).n = T := by
  set R := run α T Lu Lt tol f u0 with hR
  set A := acceptIndex α T Lu Lt tol f u0 with hA
  set CT := errorConst α Lu T with hCTdef
  have hCT : 0 ≤ CT := errorConst_nonneg hα hLu hT
  have hinv : ∀ m, RunInvariant α T Lu Lt tol f u0 (R m) := run_invariant hT
  by_contra hne
  have hlt : ∀ m, (R m).t (R m).n < T :=
    fun m => lt_of_le_of_ne (hinv m).le_T fun h => hne ⟨m, h⟩
  obtain ⟨δ, hδ, hshort⟩ := pc_trials_pass (M := M) (Lt := Lt) hα htol hCT hLu
  have hbd : ∀ m,
      trialDiscrepancy α f u0 (R m).t (R m).U (R m).n (R m).L ≤
        2 * M * (R m).L ^ α / Gamma (2 + α) ∧
      trialIndicator α Lu Lt f u0 (R m).t (R m).U (R m).n (R m).L ≤
        2 * Lu * M * kernelInt α ((R m).L / 2) + Lt * (R m).L / 2 :=
    fun m => run_trial_bounds hα hLu hT hM0 hM (hlt m)
  -- A trial of length at most `δ` passes.
  have hpassδ : ∀ m, (R m).L ≤ δ → PassesTests α T Lu tol
      (trialDiscrepancy α f u0 (R m).t (R m).U (R m).n (R m).L)
      (trialIndicator α Lu Lt f u0 (R m).t (R m).U (R m).n (R m).L) := by
    intro m hm
    obtain ⟨h1, h2⟩ := hshort _ ((hinv m).L_pos (hlt m)) hm
    exact ⟨(hbd m).1.trans h1.le, (mul_le_mul_of_nonneg_left (hbd m).2 hCT).trans h2.le⟩
  -- The trials from the `k`-th accepted state.
  have hfrom : ∀ k i, (∀ i' < i, ¬ PassesTests α T Lu tol
      (trialDiscrepancy α f u0 (R (A k)).t (R (A k)).U (R (A k)).n ((R (A k)).L / 2 ^ i'))
      (trialIndicator α Lu Lt f u0 (R (A k)).t (R (A k)).U (R (A k)).n ((R (A k)).L / 2 ^ i'))) →
      R (A k + i) = { R (A k) with L := (R (A k)).L / 2 ^ i } := by
    intro k i hfail
    rw [hR, run_add]
    exact iterate_step_of_fail (hlt _) hfail
  -- Every halving stops.
  have hex : ∀ k, ∃ j : ℕ, PassesTests α T Lu tol
      (trialDiscrepancy α f u0 (R (A k)).t (R (A k)).U (R (A k)).n ((R (A k)).L / 2 ^ j))
      (trialIndicator α Lu Lt f u0 (R (A k)).t (R (A k)).U (R (A k)).n ((R (A k)).L / 2 ^ j)) := by
    intro k
    by_contra hnone
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ((R (A k)).L / δ) (one_lt_two : (1 : ℝ) < 2)
    have hiδ : (R (A k + i)).L ≤ δ := by
      rw [hfrom k i fun i' _ hp => hnone ⟨i', hp⟩]
      show (R (A k)).L / 2 ^ i ≤ δ
      rw [div_lt_iff₀ hδ] at hi
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hp := hpassδ _ hiδ
    rw [hfrom k i fun i' _ hp => hnone ⟨i', hp⟩] at hp
    exact hnone ⟨i, hp⟩
  -- The next accepted state.
  have hnext : ∀ k, R (A (k + 1)) =
      { n := (R (A k)).n + 1
        t := trialNodes (R (A k)).t (R (A k)).n
          ((R (A k)).L / 2 ^ numRejected α T Lu Lt tol f u0 (R (A k)))
        U := trialValues (R (A k)).U (R (A k)).n (trialCorrector α f u0 (R (A k)).t (R (A k)).U
          (R (A k)).n ((R (A k)).L / 2 ^ numRejected α T Lu Lt tol f u0 (R (A k))))
        L := nextLength α T Lu tol
          (trialDiscrepancy α f u0 (R (A k)).t (R (A k)).U (R (A k)).n
            ((R (A k)).L / 2 ^ numRejected α T Lu Lt tol f u0 (R (A k))))
          (trialIndicator α Lu Lt f u0 (R (A k)).t (R (A k)).U (R (A k)).n
            ((R (A k)).L / 2 ^ numRejected α T Lu Lt tol f u0 (R (A k))))
          ((R (A k)).t (R (A k)).n + (R (A k)).L / 2 ^ numRejected α T Lu Lt tol f u0 (R (A k)))
          ((R (A k)).L / 2 ^ numRejected α T Lu Lt tol f u0 (R (A k))) } := by
    intro k
    obtain ⟨hpass, hfail⟩ := numRejected_spec (hex k)
    show R (A k + (numRejected α T Lu Lt tol f u0 (R (A k)) + 1)) = _
    rw [hR, run_add]
    exact iterate_step_accept (hlt _) hfail hpass
  -- The sequences of `pc_acceptance_terminates`.
  set hacc : ℕ → ℝ := fun k => (R (A k)).L / 2 ^ numRejected α T Lu Lt tol f u0 (R (A k))
    with hhacc
  have hpos : ∀ k, 0 < hacc k := fun k => by
    have := (hinv (A k)).L_pos (hlt _)
    positivity
  obtain ⟨k, hk⟩ := pc_acceptance_terminates (T := T) (M := M) (Lu := Lu) (Lt := Lt) (CT := CT)
    (tol := tol) hα htol hCT hLu
    (d := fun k h => min (trialDiscrepancy α f u0 (R (A k)).t (R (A k)).U (R (A k)).n h)
      (2 * M * h ^ α / Gamma (2 + α)))
    (H := fun k h => min (trialIndicator α Lu Lt f u0 (R (A k)).t (R (A k)).U (R (A k)).n h)
      (2 * Lu * M * kernelInt α (h / 2) + Lt * h / 2))
    (fun _ _ _ => min_le_right _ _) (fun _ _ _ => min_le_right _ _)
    (t := fun k => (R (A k)).t (R (A k)).n) (hacc := hacc) (L := fun k => (R (A k)).L)
    rfl
    (fun k => by
      rw [hnext k]
      exact trialNodes_succ _ _ _)
    hpos rfl (fun k => (hinv (A k)).L_pos (hlt _))
    (fun k _ => by
      rw [hnext k]
      show min (T - trialNodes _ _ _ ((R (A k)).n + 1)) (hacc k) ≤ _
      rw [trialNodes_succ]
      exact min_le_nextLength _ _ _ _ _ _ _ (hpos k).le)
    (fun k _ => ⟨numRejected α T Lu Lt tol f u0 (R (A k)), rfl, fun i hi hpass => by
      obtain ⟨-, hfail⟩ := numRejected_spec (hex k)
      have hRi := hfrom k i fun i' hi' => hfail i' (by omega)
      have hb := hbd (A k + i)
      rw [hRi] at hb
      rw [min_eq_left hb.1, min_eq_left hb.2] at hpass
      exact hfail i hi hpass⟩)
  exact absurd hk (not_le.mpr (hlt (A k)))

/-- **Theorem F.1, accuracy of a finished run.** Let `s` be a state that satisfies the invariant
and has reached `T`, such as a state of the rule with `t_n = T` (`run_invariant`). Its accepted
nodes form a mesh of `[0, T]`, and its accepted values `U_i` are the PC values on it. Let
`G_i = f(U_i, t_i)`, let `I_h G` be their piecewise linear interpolant (3.2) and
`Û(τ) = u₀ + ∫₀^τ K_α(τ - r) (I_h G)(r) dr` the continuous approximation (7.5). Assume
(Lip_{u,t}) with `L_u, L_t ≥ 0` on a set `D` containing the ranges of `u` and `Û` and the
accepted values. Then `|Û - u| ≤ tol` on `[0, T]` and `|U_i - u(t_i)| ≤ tol` at every accepted
node. This needs no bound on the forcing: every accepted cell passed (F.2), and
`ComputableBounds.pc_acceptance_error_computable` applies. -/
theorem RunInvariant.error_le [CompleteSpace E] {s : RunState E}
    (hs : RunInvariant α T Lu Lt tol f u0 s) (hsT : s.t s.n = T) (hα0 : 0 < α) (hα1 : α < 1)
    (htol : 0 < tol) (hLu : 0 ≤ Lu) (hLt : 0 ≤ Lt) {u : ℝ → E} {D : Set E}
    (hu : IsVolterraSolution α T f u0 u)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ σ ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x σ - f y r‖ ≤ Lu * ‖x - y‖ + Lt * |σ - r|)
    (huD : ∀ τ ∈ Icc 0 T, u τ ∈ D) {Ghat Uhat : ℝ → E}
    (hGhat : ∀ i < s.n, ∀ τ ∈ Icc (s.t i) (s.t (i + 1)),
      Ghat τ = f (s.U i) (s.t i) + ((τ - s.t i) / (s.t (i + 1) - s.t i)) •
        (f (s.U (i + 1)) (s.t (i + 1)) - f (s.U i) (s.t i)))
    (hUhat : ∀ τ ∈ Icc 0 T, Uhat τ = u0 + ∫ r in (0 : ℝ)..τ, kernel α (τ - r) • Ghat r)
    (hUD : ∀ τ ∈ Icc 0 T, Uhat τ ∈ D) (hUiD : ∀ i ≤ s.n, s.U i ∈ D) :
    (∀ τ ∈ Icc 0 T, ‖Uhat τ - u τ‖ ≤ tol) ∧ ∀ i ≤ s.n, ‖s.U i - u (s.t i)‖ ≤ tol := by
  set m := hs.hist.mesh hsT
  have hT0 : 0 ≤ T := m.T_nonneg
  have hpc : IsPCSolution α m f u0 s.U := hs.hist.isPCSolution hsT
  have hG : ∀ i ≤ m.N, (fun j => f (s.U j) (s.t j)) i = f (s.U i) (m.t i) := fun _ _ => rfl
  have hden : 0 < 2 * (1 + kernelInt α T * mittagLeffler α (Lu * T ^ α) * Lu) := by
    have := mul_nonneg (errorConst_nonneg hα0 hLu hT0) hLu
    unfold errorConst at this
    linarith
  have htest_d : ∀ i ≤ m.N, ‖Uhat (m.t i) - s.U i‖ ≤
      tol / (2 * (1 + kernelInt α T * mittagLeffler α (Lu * T ^ α) * Lu)) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · have h0 : Uhat (m.t 0) = u0 := by
        rw [m.t_zero, hUhat 0 ⟨le_rfl, hT0⟩, intervalIntegral.integral_same, add_zero]
      rw [h0, hs.hist.2.2.1, sub_self, norm_zero]
      exact div_nonneg htol.le hden.le
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : j < s.n := hi
      rw [pc_nodal_discrepancy hα0 m hpc hG hGhat hUhat (by omega) hi, Nat.add_sub_cancel]
      exact (hs.tests j hj).1
  exact pc_acceptance_error_computable hα0 hα1 hLu hLt m hu hG hGhat hUhat hlip huD hUD hUiD
    htest_d fun i hi => (hs.tests i hi).2

/-- **Theorem F.1, finite acceptance and accuracy, for the generated mesh.** Let `0 < α < 1`,
`0 ≤ T`, `tol > 0` and `L_u, L_t ≥ 0`. Suppose that (7.6) holds with one `M` for all trials,
including rejected trials: `|f(u₀, 0)| ≤ M`, and every trial that the rule performs has
`|f(U_{n+1}, t_{n+1})| ≤ M` and `|f(V^P_{n+1}, t_{n+1})| ≤ M`. Assume (Lip_{u,t}) on a set `D`
containing the range of the solution `u`.

Then, after some number `m` of trials, the rule reaches `T`. Its accepted nodes form a mesh of
`[0, T]` and its accepted values are the PC values on it. If `D` also contains the range of the
continuous approximation `Û` (7.5) of these data and the accepted values, then
`|Û - u| ≤ tol` on `[0, T]` and `|U_i - u(t_i)| ≤ tol` at every node. -/
theorem pc_acceptance_rule [CompleteSpace E] (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    (htol : 0 < tol) (hLu : 0 ≤ Lu) (hLt : 0 ≤ Lt) {M : ℝ} (hM0 : ‖f u0 0‖ ≤ M)
    (hM : ∀ m, TrialForcingLe α T f u0 M (run α T Lu Lt tol f u0 m)) {u : ℝ → E} {D : Set E}
    (hu : IsVolterraSolution α T f u0 u)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ σ ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖f x σ - f y r‖ ≤ Lu * ‖x - y‖ + Lt * |σ - r|)
    (huD : ∀ τ ∈ Icc 0 T, u τ ∈ D) :
    ∃ m, let s := run α T Lu Lt tol f u0 m
      ∃ mesh : Mesh T, mesh.N = s.n ∧ mesh.t = s.t ∧ IsPCSolution α mesh f u0 s.U ∧
        ∀ Ghat Uhat : ℝ → E,
          (∀ i < mesh.N, ∀ τ ∈ Icc (mesh.t i) (mesh.t (i + 1)),
            Ghat τ = f (s.U i) (mesh.t i) + ((τ - mesh.t i) / mesh.h i) •
              (f (s.U (i + 1)) (mesh.t (i + 1)) - f (s.U i) (mesh.t i))) →
          (∀ τ ∈ Icc 0 T, Uhat τ = u0 + ∫ r in (0 : ℝ)..τ, kernel α (τ - r) • Ghat r) →
          (∀ τ ∈ Icc 0 T, Uhat τ ∈ D) → (∀ i ≤ mesh.N, s.U i ∈ D) →
          (∀ τ ∈ Icc 0 T, ‖Uhat τ - u τ‖ ≤ tol) ∧ ∀ i ≤ mesh.N, ‖s.U i - u (mesh.t i)‖ ≤ tol := by
  obtain ⟨m, hm⟩ := run_reaches_T hα0 hT htol hLu hM0 hM
  have hinv := run_invariant (α := α) (Lu := Lu) (Lt := Lt) (tol := tol) (f := f) (u0 := u0) hT m
  exact ⟨m, hinv.hist.mesh hm, rfl, rfl, hinv.hist.isPCSolution hm,
    fun Ghat Uhat hGhat hUhat hUD hUiD =>
      hinv.error_le hm hα0 hα1 htol hLu hLt hu hlip huD hGhat hUhat hUD hUiD⟩

end Rule

end CaputoDiffEq.AcceptanceTrials
