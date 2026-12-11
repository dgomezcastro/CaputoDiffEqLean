import CaputoDiffEq.Schemes

/-!
# Stability and convergence (Section 5)

* `ZeroStable` is Definition 5.1: a perturbation `δ_n` added at every step changes
  the nodal values by at most `C_s max |δ_n|`.
* `convergence_of_consistency` is Lemma 5.2.
* `ab1_zeroStable` is the AB1 part of Theorem 5.3: with a Lipschitz constant
  `L > 0` and `ω = (4L)^{1/α}`, AB1 is 0-stable on arbitrary meshes with constant
  `C_s = 4 e^{ωT}`. `ab1_zeroStable_of_const` covers `L = 0` with `C_s = 1`.
* `pc_zeroStable` and `am2_zeroStable` are the predictor–corrector and AM2 parts. Their
  constants depend on `T`, `L`, `α` and, for AM2, on `ρ`, but not on the mesh. After the
  history coefficients are bounded, `discrete_gronwall_short_intervals` inducts over
  intervals of length `d` with `Λ K_{α+1}(d) = 1/2`, where `Λ` bounds the history
  coefficients, as in the manuscript.
-/

open Real Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

/-- **Definition 5.1** (0-stability). The scheme `U_n = u₀ + Φ_n(U)` is 0-stable with
constant `Cs` on the sequences satisfying `adm` (for instance, all nodal values in a
set `D`) if, whenever `U` solves the scheme and `W` solves it up to residuals
`‖δ_n‖ ≤ ε`, we have `‖U_n - W_n‖ ≤ Cs ε` for every `n ≤ N`. -/
def ZeroStable (N : ℕ) (u0 : E) (Φ : ℕ → (ℕ → E) → E) (adm : (ℕ → E) → Prop)
    (Cs : ℝ) : Prop :=
  ∀ (U W δ : ℕ → E) (ε : ℝ), adm U → adm W → U 0 = u0 → W 0 = u0 →
    (∀ n, 1 ≤ n → n ≤ N → U n = u0 + Φ n U) →
    (∀ n, 1 ≤ n → n ≤ N → W n = u0 + Φ n W + δ n) →
    (∀ n, 1 ≤ n → n ≤ N → ‖δ n‖ ≤ ε) → 0 ≤ ε →
    ∀ n ≤ N, ‖U n - W n‖ ≤ Cs * ε

omit [NormedSpace ℝ E] in
/-- **Lemma 5.2** (consistency and stability imply convergence). If the exact nodal
values `V_n = u(t_n)` satisfy the scheme up to residuals of size at most `ε`, the
computed values are within `Cs ε` of them. -/
theorem convergence_of_consistency {N : ℕ} {u0 : E} {Φ : ℕ → (ℕ → E) → E}
    {adm : (ℕ → E) → Prop} {Cs : ℝ} (hs : ZeroStable N u0 Φ adm Cs)
    {U V δ : ℕ → E} {ε : ℝ} (hU : adm U) (hV : adm V) (hU0 : U 0 = u0) (hV0 : V 0 = u0)
    (hUs : ∀ n, 1 ≤ n → n ≤ N → U n = u0 + Φ n U)
    (hcons : ∀ n, 1 ≤ n → n ≤ N → V n = u0 + Φ n V + δ n)
    (hδ : ∀ n, 1 ≤ n → n ≤ N → ‖δ n‖ ≤ ε) (hε : 0 ≤ ε) :
    ∀ n ≤ N, ‖U n - V n‖ ≤ Cs * ε :=
  hs U V δ ε hU hV hU0 hV0 hUs hcons hδ hε

/-- The AB1 history sums of two sequences differ by at most `L ∑ A_{n,i} ‖U_i - W_i‖`. -/
lemma norm_ab1Sum_sub_le (hα : 0 < α) (m : Mesh T) (f : E → ℝ → E) {D : Set E} {L : ℝ}
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ L * ‖x - y‖) {U W : ℕ → E}
    (hU : ∀ n ≤ m.N, U n ∈ D) (hW : ∀ n ≤ m.N, W n ∈ D) {n : ℕ} (hn : n ≤ m.N) :
    ‖ab1Sum α m.t f U n - ab1Sum α m.t f W n‖ ≤
      L * ∑ i ∈ range n, ab1Weight α m.t n i * ‖U i - W i‖ := by
  rw [ab1Sum, ab1Sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i < n := Finset.mem_range.mp hi
  have hA := m.ab1Weight_nonneg hα hi' hn
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hA]
  calc ab1Weight α m.t n i * ‖f (U i) (m.t i) - f (W i) (m.t i)‖
      ≤ ab1Weight α m.t n i * (L * ‖U i - W i‖) :=
        mul_le_mul_of_nonneg_left (hlip _ (hU i (by omega)) _ (hW i (by omega)) _) hA
    _ = L * (ab1Weight α m.t n i * ‖U i - W i‖) := by ring

/-- **Theorem 5.3**, AB1 part. If `f(·, t)` is `L`-Lipschitz on `D` with `L > 0`, then AB1
is 0-stable on every mesh with constant `4 e^{ωT}`, where `ω = (4L)^{1/α}`. The constant
does not depend on the mesh. -/
theorem ab1_zeroStable (hα : 0 < α) (m : Mesh T) (f : E → ℝ → E) (u0 : E) {D : Set E}
    {L : ℝ} (hL : 0 < L) (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ L * ‖x - y‖) :
    ZeroStable m.N u0 (fun n U => ab1Sum α m.t f U n) (fun U => ∀ n ≤ m.N, U n ∈ D)
      (4 * exp ((4 * L) ^ (1 / α) * T)) := by
  intro U W δ ε hU hW hU0 hW0 hUs hWs hδ hε
  set ω := (4 * L) ^ (1 / α) with hω
  have hωpos : 0 < ω := rpow_pos_of_pos (by linarith) _
  have hLω : L * ω ^ (-α) = 1 / 4 := by
    rw [hω, ← rpow_mul (by linarith), show 1 / α * -α = -1 by field_simp, rpow_neg_one]
    field_simp
  set e : ℕ → ℝ := fun n => ‖U n - W n‖ with he
  have he0 : e 0 = 0 := by simp [he, hU0, hW0]
  -- One step of the error recursion.
  have hrec : ∀ n, 1 ≤ n → n ≤ m.N →
      e n ≤ ε + L * ∑ i ∈ range n, ab1Weight α m.t n i * e i := by
    intro n hn1 hnN
    have hdiff : U n - W n = (ab1Sum α m.t f U n - ab1Sum α m.t f W n) - δ n := by
      rw [hUs n hn1 hnN, hWs n hn1 hnN]; abel
    calc e n = ‖(ab1Sum α m.t f U n - ab1Sum α m.t f W n) - δ n‖ := by rw [he]; simp [hdiff]
      _ ≤ ‖ab1Sum α m.t f U n - ab1Sum α m.t f W n‖ + ‖δ n‖ := norm_sub_le _ _
      _ ≤ L * ∑ i ∈ range n, ab1Weight α m.t n i * e i + ε :=
          add_le_add (norm_ab1Sum_sub_le hα m f hlip hU hW hnN) (hδ n hn1 hnN)
      _ = ε + L * ∑ i ∈ range n, ab1Weight α m.t n i * e i := by ring
  -- The exponentially weighted errors stay below `4ε/3`.
  have hweighted : ∀ n ≤ m.N, exp (-(ω * m.t n)) * e n ≤ 4 / 3 * ε := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hnN
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [he0]; linarith
      have htn : 0 ≤ m.t n := m.t_nonneg hnN
      have hexp1 : exp (-(ω * m.t n)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
      have hsum : ∑ i ∈ range n, ab1Weight α m.t n i * (exp (-(ω * m.t n)) * e i) ≤
          4 / 3 * ε * ω ^ (-α) := by
        calc ∑ i ∈ range n, ab1Weight α m.t n i * (exp (-(ω * m.t n)) * e i)
            = ∑ i ∈ range n, (ab1Weight α m.t n i * exp (-(ω * (m.t n - m.t i)))) *
                (exp (-(ω * m.t i)) * e i) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [show exp (-(ω * m.t n)) = exp (-(ω * (m.t n - m.t i))) * exp (-(ω * m.t i)) by
                rw [← exp_add]; ring_nf]
              ring
          _ ≤ ∑ i ∈ range n, (ab1Weight α m.t n i * exp (-(ω * (m.t n - m.t i)))) * (4 / 3 * ε) := by
              apply Finset.sum_le_sum
              intro i hi
              have hi' : i < n := Finset.mem_range.mp hi
              apply mul_le_mul_of_nonneg_left (ih i hi' (by omega))
              exact mul_nonneg (m.ab1Weight_nonneg hα hi' hnN) (exp_pos _).le
          _ = (∑ i ∈ range n, ab1Weight α m.t n i * exp (-(ω * (m.t n - m.t i)))) * (4 / 3 * ε) := by
              rw [Finset.sum_mul]
          _ ≤ ω ^ (-α) * (4 / 3 * ε) :=
              mul_le_mul_of_nonneg_right (m.sum_ab1Weight_exp_le hα hωpos hnN) (by positivity)
          _ = 4 / 3 * ε * ω ^ (-α) := by ring
      have hstep := hrec n hn hnN
      calc exp (-(ω * m.t n)) * e n
          ≤ exp (-(ω * m.t n)) * (ε + L * ∑ i ∈ range n, ab1Weight α m.t n i * e i) :=
            mul_le_mul_of_nonneg_left hstep (exp_pos _).le
        _ = exp (-(ω * m.t n)) * ε +
            L * ∑ i ∈ range n, ab1Weight α m.t n i * (exp (-(ω * m.t n)) * e i) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ ≤ ε + L * (4 / 3 * ε * ω ^ (-α)) := by
            have : exp (-(ω * m.t n)) * ε ≤ ε := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_left hsum hL.le]
        _ = 4 / 3 * ε := by
            have : L * (4 / 3 * ε * ω ^ (-α)) = 4 / 3 * ε * (L * ω ^ (-α)) := by ring
            rw [this, hLω]; ring
  intro n hnN
  have htn : m.t n ≤ T := m.t_le_T hnN
  have h1 := hweighted n hnN
  have hexp : e n = exp (ω * m.t n) * (exp (-(ω * m.t n)) * e n) := by
    rw [← mul_assoc, ← exp_add]; simp
  calc ‖U n - W n‖ = e n := rfl
    _ = exp (ω * m.t n) * (exp (-(ω * m.t n)) * e n) := hexp
    _ ≤ exp (ω * T) * (4 / 3 * ε) := by
        apply mul_le_mul (exp_le_exp.mpr (by nlinarith)) h1
          (mul_nonneg (exp_pos _).le (norm_nonneg _)) (exp_pos _).le
    _ ≤ 4 * exp (ω * T) * ε := by nlinarith [exp_pos (ω * T)]

/-- **Theorem 5.3**, AB1 part with `L = 0`: if `f(·, t)` is constant on `D`, AB1 is
0-stable with constant `1`. -/
theorem ab1_zeroStable_of_const (m : Mesh T) (f : E → ℝ → E) (u0 : E) {D : Set E}
    (hconst : ∀ x ∈ D, ∀ y ∈ D, ∀ s, f x s = f y s) :
    ZeroStable m.N u0 (fun n U => ab1Sum α m.t f U n) (fun U => ∀ n ≤ m.N, U n ∈ D) 1 := by
  intro U W δ ε hU hW hU0 hW0 hUs hWs hδ hε n hnN
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hU0, hW0, hε]
  have hsum : ab1Sum α m.t f U n = ab1Sum α m.t f W n := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    rw [hconst _ (hU i (by omega)) _ (hW i (by omega))]
  have hδn := hδ n hn hnN
  rw [hUs n hn hnN, hWs n hn hnN]
  simp only [hsum, one_mul]
  rw [show u0 + ab1Sum α m.t f W n - (u0 + ab1Sum α m.t f W n + δ n) = -δ n by abel, norm_neg]
  exact hδn

/-! ## Auxiliary results for the predictor–corrector and AM2 parts -/

/-- `K_{α+1}(x^{1/α}) = x / Γ(α + 1)` for `x ≥ 0`. -/
lemma kernelInt_rpow_inv (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) :
    kernelInt α (x ^ α⁻¹) = x / Gamma (α + 1) := by
  rw [kernelInt, rpow_inv_rpow hx hα.ne']

namespace Mesh

variable (m : Mesh T)

/-- For `1 ≤ n`, the new-node AM2 weight is `A^{AM2}_{n,n} = h_{n-1}^α / Γ(α + 2)`. -/
lemma am2Weight_self (hα : 0 < α) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ m.N) :
    am2Weight α m.t n n = m.h (n - 1) ^ α / Gamma (α + 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [am2Weight, lt_irrefl, ite_false, zero_add, Nat.succ_pos, ite_true,
    Nat.add_sub_cancel]
  exact m.am2Right_diag hα (by omega)

/-- The AM2 weights of the old nodes `0, …, n - 1` add up to at most `K_{α+1}(t_n)`. -/
lemma sum_range_am2Weight_le (hα : 0 < α) {n : ℕ} (hn : n ≤ m.N) :
    ∑ i ∈ range n, am2Weight α m.t n i ≤ kernelInt α (m.t n) := by
  rw [← m.sum_am2Weight hα hn, Finset.sum_range_succ]
  linarith [m.am2Weight_nonneg hα le_rfl hn]

/-- The new-node AM2 weight is at most `K_{α+1}(t_n)`. -/
lemma am2Weight_self_le (hα : 0 < α) {n : ℕ} (hn : n ≤ m.N) :
    am2Weight α m.t n n ≤ kernelInt α (m.t n) := by
  rw [← m.sum_am2Weight hα hn, Finset.sum_range_succ]
  have : 0 ≤ ∑ i ∈ range n, am2Weight α m.t n i :=
    Finset.sum_nonneg fun i hi => m.am2Weight_nonneg hα (mem_range.mp hi).le hn
  linarith

/-- The AM2 weights of the nodes strictly between `t_j` and `t_n` add up to at most
`K_{α+1}(t_n - t_j)`, because their hat functions are supported in `[t_j, t_n]`. -/
theorem sum_am2Weight_Ico_succ_le (hα : 0 < α) {j n : ℕ} (hjn : j < n) (hn : n ≤ m.N) :
    ∑ i ∈ Ico (j + 1) n, am2Weight α m.t n i ≤ kernelInt α (m.t n - m.t j) := by
  rw [← m.sum_ab1Weight_Ico hα hjn.le]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : ∀ i ∈ Ico (j + 1) (k + 1), am2Weight α m.t (k + 1) i =
      am2Left α m.t (k + 1) i + am2Right α m.t (k + 1) (i - 1) := by
    intro i hi
    have hi' := mem_Ico.mp hi
    simp [am2Weight, hi'.2, show 0 < i by omega]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  -- Shift the index of the right weights.
  have h2 : ∑ i ∈ Ico (j + 1) (k + 1), am2Right α m.t (k + 1) (i - 1) =
      ∑ i ∈ Ico j k, am2Right α m.t (k + 1) i := by
    rw [← Finset.sum_Ico_add' (fun i => am2Right α m.t (k + 1) (i - 1)) j k 1]
    simp
  rw [h2]
  -- Each cell weight splits into a left and a right weight.
  have h3 : ∑ i ∈ Ico j (k + 1), ab1Weight α m.t (k + 1) i =
      ∑ i ∈ Ico j (k + 1), am2Left α m.t (k + 1) i +
        ∑ i ∈ Ico j (k + 1), am2Right α m.t (k + 1) i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact (m.am2Left_add_am2Right hα (by have := mem_Ico.mp hi; omega) _).symm
  rw [h3]
  apply add_le_add
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl)
    intro i hi _
    exact m.am2Left_nonneg hα (mem_Ico.mp hi).2 hn
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
    intro i hi _
    exact m.am2Right_nonneg hα (mem_Ico.mp hi).2 hn

end Mesh

/-- A discrete Grönwall inequality for weights that are small on short time intervals.
Let `0 ≤ t_0 ≤ t_1 ≤ ⋯ ≤ t_N` and `e_n ≤ η + ∑_{i<n} w_{n,i} e_i` for each `n ≤ N`, with
nonnegative weights whose rows sum to at most `Q`. Suppose that the weights of the nodes
strictly between `t_j` and `t_n` sum to at most `1/2` whenever `t_n - t_j < d`. Then
`e_n ≤ (4(1 + Q)²)^p η` for each `p` and each `n ≤ N` with `t_n < p d`.

The proof is the induction over the intervals `[p d, (p + 1) d)` in the proof of
Theorem 5.3: the first node `t_j` of an interval is bounded through the earlier errors,
and the later nodes see the earlier errors and the errors inside the interval. -/
lemma discrete_gronwall_short_intervals {N : ℕ} {t : ℕ → ℝ}
    (ht : ∀ i k, i ≤ k → k ≤ N → t i ≤ t k) (ht0 : ∀ n ≤ N, 0 ≤ t n)
    {e : ℕ → ℝ} {w : ℕ → ℕ → ℝ} {η Q d : ℝ} (hη : 0 ≤ η) (hQ : 0 ≤ Q)
    (hw : ∀ n i, i < n → n ≤ N → 0 ≤ w n i)
    (hrec : ∀ n ≤ N, e n ≤ η + ∑ i ∈ range n, w n i * e i)
    (hsum : ∀ n ≤ N, ∑ i ∈ range n, w n i ≤ Q)
    (hloc : ∀ j n, j < n → n ≤ N → t n - t j < d → ∑ i ∈ Ico (j + 1) n, w n i ≤ 1 / 2) :
    ∀ p : ℕ, ∀ n ≤ N, t n < p * d → e n ≤ (4 * (1 + Q) ^ 2) ^ p * η := by
  set R := 4 * (1 + Q) ^ 2 with hR
  have hR1 : 1 ≤ R := by nlinarith
  intro p
  induction p with
  | zero =>
    intro n hn htn
    simp only [Nat.cast_zero, zero_mul] at htn
    linarith [ht0 n hn]
  | succ p ih =>
    intro n hn htn
    -- `c` bounds the errors at the nodes before `p d`.
    set c := R ^ p * η with hc
    have hRp : 1 ≤ R ^ p := one_le_pow₀ hR1
    have hc0 : 0 ≤ c := mul_nonneg (by positivity) hη
    have hηc : η ≤ c := by nlinarith
    have hcR : R ^ (p + 1) * η = R * c := by rw [hc, pow_succ]; ring
    rw [hcR]
    by_cases hlt : t n < p * d
    · calc e n ≤ c := ih n hn hlt
        _ ≤ R * c := le_mul_of_one_le_left hc0 hR1
    rw [not_lt] at hlt
    classical
    -- The first node `t_j ≥ p d`.
    have hex : ∃ j, j ≤ N ∧ (p : ℝ) * d ≤ t j := ⟨n, hn, hlt⟩
    obtain ⟨hjN, hjt⟩ : Nat.find hex ≤ N ∧ (p : ℝ) * d ≤ t (Nat.find hex) := Nat.find_spec hex
    have hjn : Nat.find hex ≤ n := Nat.find_min' hex ⟨hn, hlt⟩
    have hbefore : ∀ i < Nat.find hex, e i ≤ c := by
      intro i hi
      have hmin := Nat.find_min hex hi
      have hiN : i ≤ N := by omega
      apply ih i hiN
      by_contra h
      exact hmin ⟨hiN, not_lt.mp h⟩
    set j := Nat.find hex
    have hej : e j ≤ η + Q * c := by
      calc e j ≤ η + ∑ i ∈ range j, w j i * e i := hrec j hjN
        _ ≤ η + ∑ i ∈ range j, w j i * c := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_)
            exact mul_le_mul_of_nonneg_left (hbefore i (mem_range.mp hi))
              (hw j i (mem_range.mp hi) hjN)
        _ = η + (∑ i ∈ range j, w j i) * c := by rw [Finset.sum_mul]
        _ ≤ η + Q * c := by gcongr; exact hsum j hjN
    -- `B` bounds the errors at the nodes up to `t_j`.
    set B := η + (1 + Q) * c with hB
    have hB0 : 0 ≤ B := by positivity
    have hBle : ∀ i ≤ j, e i ≤ B := by
      intro i hi
      rcases lt_or_eq_of_le hi with hi | rfl
      · have := hbefore i hi; nlinarith
      · nlinarith
    -- `S` bounds the errors at the nodes in `[t_j, (p + 1) d)`.
    set S := 2 * (η + Q * B) with hS
    have hS0 : 0 ≤ S := by positivity
    have inner : ∀ k, k ≤ N → j ≤ k → t k < ((p + 1 : ℕ) : ℝ) * d → e k ≤ S := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        intro hkN hjk htk
        rcases lt_or_eq_of_le hjk with hjk | rfl
        · have hsplit := Finset.sum_range_add_sum_Ico (fun i => w k i * e i)
            (show j + 1 ≤ k by omega)
          have hearly : ∑ i ∈ range (j + 1), w k i * e i ≤ Q * B := by
            calc ∑ i ∈ range (j + 1), w k i * e i ≤ ∑ i ∈ range (j + 1), w k i * B := by
                  apply Finset.sum_le_sum
                  intro i hi
                  have hi' := mem_range.mp hi
                  exact mul_le_mul_of_nonneg_left (hBle i (by omega)) (hw k i (by omega) hkN)
              _ = (∑ i ∈ range (j + 1), w k i) * B := by rw [Finset.sum_mul]
              _ ≤ Q * B := by
                  apply mul_le_mul_of_nonneg_right _ hB0
                  have hlate0 : 0 ≤ ∑ i ∈ Ico (j + 1) k, w k i :=
                    Finset.sum_nonneg fun i hi => hw k i (mem_Ico.mp hi).2 hkN
                  have hwsplit := Finset.sum_range_add_sum_Ico (fun i => w k i)
                    (show j + 1 ≤ k by omega)
                  have := hsum k hkN
                  linarith
          have hlate : ∑ i ∈ Ico (j + 1) k, w k i * e i ≤ S / 2 := by
            calc ∑ i ∈ Ico (j + 1) k, w k i * e i ≤ ∑ i ∈ Ico (j + 1) k, w k i * S := by
                  apply Finset.sum_le_sum
                  intro i hi
                  have hi' := mem_Ico.mp hi
                  apply mul_le_mul_of_nonneg_left _ (hw k i hi'.2 hkN)
                  exact ihk i hi'.2 (by omega) (by omega) ((ht i k hi'.2.le hkN).trans_lt htk)
              _ = (∑ i ∈ Ico (j + 1) k, w k i) * S := by rw [Finset.sum_mul]
              _ ≤ 1 / 2 * S := by
                  apply mul_le_mul_of_nonneg_right _ hS0
                  apply hloc j k hjk hkN
                  push_cast at htk
                  linarith
              _ = S / 2 := by ring
          calc e k ≤ η + ∑ i ∈ range k, w k i * e i := hrec k hkN
            _ = η + (∑ i ∈ range (j + 1), w k i * e i + ∑ i ∈ Ico (j + 1) k, w k i * e i) := by
                rw [hsplit]
            _ ≤ η + (Q * B + S / 2) := by gcongr
            _ = S := by rw [hS]; ring
        · have : Q * c ≤ Q * B := by
            apply mul_le_mul_of_nonneg_left _ hQ
            nlinarith
          nlinarith
    calc e n ≤ S := inner n hn hjn htn
      _ ≤ R * c := by
          have h1 : 0 ≤ (1 + Q) * (c - η) := mul_nonneg (by linarith) (by linarith)
          have h2 : 0 ≤ (1 + Q) ^ 2 * c := by positivity
          rw [hS, hB, hR]
          nlinarith

/-- The AM2 history sums of two sequences differ by at most `L ∑ A^{AM2}_{n,i} ‖U_i - W_i‖`. -/
lemma norm_am2Sum_sub_le (hα : 0 < α) (m : Mesh T) (f : E → ℝ → E) {D : Set E} {L : ℝ}
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ L * ‖x - y‖) {U W : ℕ → E}
    (hU : ∀ n ≤ m.N, U n ∈ D) (hW : ∀ n ≤ m.N, W n ∈ D) {n : ℕ} (hn : n ≤ m.N) :
    ‖am2Sum α m.t f U n - am2Sum α m.t f W n‖ ≤
      L * ∑ i ∈ range n, am2Weight α m.t n i * ‖U i - W i‖ := by
  rw [am2Sum, am2Sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i < n := Finset.mem_range.mp hi
  have hA := m.am2Weight_nonneg hα hi'.le hn
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hA]
  calc am2Weight α m.t n i * ‖f (U i) (m.t i) - f (W i) (m.t i)‖
      ≤ am2Weight α m.t n i * (L * ‖U i - W i‖) :=
        mul_le_mul_of_nonneg_left (hlip _ (hU i (by omega)) _ (hW i (by omega)) _) hA
    _ = L * (am2Weight α m.t n i * ‖U i - W i‖) := by ring

/-- **Theorem 5.3**, predictor–corrector part: if `f(·, t)` is `L`-Lipschitz on `D` and
the computed predictors also lie in `D`, the predictor–corrector scheme is 0-stable on
arbitrary meshes, with a constant that depends only on `L`, `α` and `T`. The proof gives
`C_s = (4(1 + Q)²)^P` with `Λ = L + L² K_{α+1}(T)`, `Q = Λ K_{α+1}(T)` and
`P = ⌊T/d⌋ + 1`, where `Λ K_{α+1}(d) = 1/2`. The manuscript also notes that, with
`ω = (4L)^{1/α}`, the constant `4 e^{ωT}` works whenever `ω max_i h_i ≤ log 2`; this
is `StabilityConstants.pc_zeroStable_exp`. -/
theorem pc_zeroStable (hα : 0 < α) {L : ℝ} (hL : 0 < L) :
    ∃ Cs : ℝ, ∀ (m : Mesh T) (f : E → ℝ → E) (u0 : E) (D : Set E),
      (∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ L * ‖x - y‖) →
      ZeroStable m.N u0
        (fun n U => am2Sum α m.t f U n +
          am2Weight α m.t n n • f (pcPredictor α m.t f u0 U n) (m.t n))
        (fun U => ∀ n ≤ m.N, U n ∈ D ∧ pcPredictor α m.t f u0 U n ∈ D) Cs := by
  -- `Λ` bounds the history coefficients, `Q` the row sums, and `Λ K_{α+1}(d) = 1/2`.
  set K := kernelInt α T
  set Λ := L + L ^ 2 * K with hΛ
  set Q := Λ * K with hQ
  set d := (Gamma (α + 1) / (2 * Λ)) ^ α⁻¹ with hd
  refine ⟨(4 * (1 + Q) ^ 2) ^ (⌊T / d⌋₊ + 1), ?_⟩
  intro m f u0 D hlip U W δ ε hU hW hU0 hW0 hUs hWs hδ hε
  beta_reduce at hUs hWs
  have hT : 0 ≤ T := m.T_nonneg
  have hK0 : 0 ≤ K := kernelInt_nonneg hα hT
  have hΛ0 : 0 < Λ := add_pos_of_pos_of_nonneg hL (mul_nonneg (sq_nonneg L) hK0)
  have hQ0 : 0 ≤ Q := mul_nonneg hΛ0.le hK0
  have hΓ : 0 < Gamma (α + 1) := Gamma_add_one_pos hα
  have hd0 : 0 < d := rpow_pos_of_pos (div_pos hΓ (by linarith)) _
  have hKd : Λ * kernelInt α d = 1 / 2 := by
    rw [hd, kernelInt_rpow_inv hα (div_nonneg hΓ.le (by linarith))]
    field_simp
  have hKt : ∀ n ≤ m.N, kernelInt α (m.t n) ≤ K := fun n hn =>
    kernelInt_le_kernelInt hα (m.t_nonneg hn) (m.t_le_T hn)
  have hUD : ∀ n ≤ m.N, U n ∈ D := fun n hn => (hU n hn).1
  have hWD : ∀ n ≤ m.N, W n ∈ D := fun n hn => (hW n hn).1
  set e : ℕ → ℝ := fun n => ‖U n - W n‖ with he
  set w : ℕ → ℕ → ℝ := fun n i =>
    L * am2Weight α m.t n i + L ^ 2 * am2Weight α m.t n n * ab1Weight α m.t n i with hw
  have hw0 : ∀ n i, i < n → n ≤ m.N → 0 ≤ w n i := fun n i hi hn =>
    add_nonneg (mul_nonneg hL.le (m.am2Weight_nonneg hα hi.le hn))
      (mul_nonneg (mul_nonneg (sq_nonneg L) (m.am2Weight_nonneg hα le_rfl hn))
        (m.ab1Weight_nonneg hα hi hn))
  -- The weighted history splits into the corrector part and the predictor part.
  have hwsum : ∀ n (s : Finset ℕ) (x : ℕ → ℝ), ∑ i ∈ s, w n i * x i =
      L * ∑ i ∈ s, am2Weight α m.t n i * x i +
        L ^ 2 * am2Weight α m.t n n * ∑ i ∈ s, ab1Weight α m.t n i * x i := by
    intro n s x
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hw]
    ring
  -- One step of the error recursion.
  have hrec : ∀ n ≤ m.N, e n ≤ ε + ∑ i ∈ range n, w n i * e i := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · simp [he, hU0, hW0, hε]
    have hdiff : U n - W n = (am2Sum α m.t f U n - am2Sum α m.t f W n) +
        am2Weight α m.t n n • (f (pcPredictor α m.t f u0 U n) (m.t n) -
          f (pcPredictor α m.t f u0 W n) (m.t n)) - δ n := by
      conv_lhs => rw [hUs n hn1 hn, hWs n hn1 hn]
      rw [smul_sub]; abel
    have hA : ‖am2Sum α m.t f U n - am2Sum α m.t f W n‖ ≤
        L * ∑ i ∈ range n, am2Weight α m.t n i * e i :=
      norm_am2Sum_sub_le hα m f hlip hUD hWD hn
    have hP : ‖f (pcPredictor α m.t f u0 U n) (m.t n) -
        f (pcPredictor α m.t f u0 W n) (m.t n)‖ ≤
          L * (L * ∑ i ∈ range n, ab1Weight α m.t n i * e i) := by
      calc ‖f (pcPredictor α m.t f u0 U n) (m.t n) - f (pcPredictor α m.t f u0 W n) (m.t n)‖
          ≤ L * ‖pcPredictor α m.t f u0 U n - pcPredictor α m.t f u0 W n‖ :=
            hlip _ (hU n hn).2 _ (hW n hn).2 _
        _ = L * ‖ab1Sum α m.t f U n - ab1Sum α m.t f W n‖ := by
            rw [pcPredictor, pcPredictor, add_sub_add_left_eq_sub]
        _ ≤ L * (L * ∑ i ∈ range n, ab1Weight α m.t n i * e i) :=
            mul_le_mul_of_nonneg_left (norm_ab1Sum_sub_le hα m f hlip hUD hWD hn) hL.le
    have ha0 : 0 ≤ am2Weight α m.t n n := m.am2Weight_nonneg hα le_rfl hn
    have hδn := hδ n hn1 hn
    calc e n = ‖(am2Sum α m.t f U n - am2Sum α m.t f W n) +
          am2Weight α m.t n n • (f (pcPredictor α m.t f u0 U n) (m.t n) -
            f (pcPredictor α m.t f u0 W n) (m.t n)) - δ n‖ := by rw [← hdiff]
      _ ≤ ‖am2Sum α m.t f U n - am2Sum α m.t f W n‖ +
          am2Weight α m.t n n * ‖f (pcPredictor α m.t f u0 U n) (m.t n) -
            f (pcPredictor α m.t f u0 W n) (m.t n)‖ + ‖δ n‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
          rw [norm_smul, Real.norm_of_nonneg ha0]
      _ ≤ L * ∑ i ∈ range n, am2Weight α m.t n i * e i +
          am2Weight α m.t n n * (L * (L * ∑ i ∈ range n, ab1Weight α m.t n i * e i)) + ε := by
          gcongr
      _ = ε + ∑ i ∈ range n, w n i * e i := by rw [hwsum]; ring
  -- The rows sum to at most `Q`.
  have hsum : ∀ n ≤ m.N, ∑ i ∈ range n, w n i ≤ Q := by
    intro n hn
    have h1 := hwsum n (range n) (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1, m.sum_ab1Weight hα n]
    have hA := (m.sum_range_am2Weight_le hα hn).trans (hKt n hn)
    have ha := (m.am2Weight_self_le hα hn).trans (hKt n hn)
    have ha0 : 0 ≤ am2Weight α m.t n n := m.am2Weight_nonneg hα le_rfl hn
    have hk0 : 0 ≤ kernelInt α (m.t n) := kernelInt_nonneg hα (m.t_nonneg hn)
    have h2 : am2Weight α m.t n n * kernelInt α (m.t n) ≤ K * K := mul_le_mul ha (hKt n hn) hk0 hK0
    calc L * ∑ i ∈ range n, am2Weight α m.t n i +
          L ^ 2 * am2Weight α m.t n n * kernelInt α (m.t n)
        = L * ∑ i ∈ range n, am2Weight α m.t n i +
          L ^ 2 * (am2Weight α m.t n n * kernelInt α (m.t n)) := by ring
      _ ≤ L * K + L ^ 2 * (K * K) :=
          add_le_add (mul_le_mul_of_nonneg_left hA hL.le)
            (mul_le_mul_of_nonneg_left h2 (sq_nonneg L))
      _ = Q := by rw [hQ, hΛ]; ring
  -- The weights of the nodes inside a short interval sum to at most `1/2`.
  have hloc : ∀ j n, j < n → n ≤ m.N → m.t n - m.t j < d →
      ∑ i ∈ Ico (j + 1) n, w n i ≤ 1 / 2 := by
    intro j n hjn hn hdjn
    have h1 := hwsum n (Ico (j + 1) n) (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1]
    have hκ0 : 0 ≤ m.t n - m.t j := sub_nonneg.mpr (m.t_le_t hjn.le hn)
    have hκ : kernelInt α (m.t n - m.t j) ≤ kernelInt α d :=
      kernelInt_le_kernelInt hα hκ0 hdjn.le
    have hA := (m.sum_am2Weight_Ico_succ_le hα hjn hn).trans hκ
    have hB : ∑ i ∈ Ico (j + 1) n, ab1Weight α m.t n i ≤ kernelInt α d := by
      rw [← m.sum_ab1Weight_Ico hα hjn.le] at hκ
      refine le_trans ?_ hκ
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl)
      intro i hi _
      exact m.ab1Weight_nonneg hα (mem_Ico.mp hi).2 hn
    have hB0 : 0 ≤ ∑ i ∈ Ico (j + 1) n, ab1Weight α m.t n i :=
      Finset.sum_nonneg fun i hi => m.ab1Weight_nonneg hα (mem_Ico.mp hi).2 hn
    have ha := (m.am2Weight_self_le hα hn).trans (hKt n hn)
    have h2 : am2Weight α m.t n n * ∑ i ∈ Ico (j + 1) n, ab1Weight α m.t n i ≤
        K * kernelInt α d := mul_le_mul ha hB hB0 hK0
    calc L * ∑ i ∈ Ico (j + 1) n, am2Weight α m.t n i +
          L ^ 2 * am2Weight α m.t n n * ∑ i ∈ Ico (j + 1) n, ab1Weight α m.t n i
        = L * ∑ i ∈ Ico (j + 1) n, am2Weight α m.t n i +
          L ^ 2 * (am2Weight α m.t n n * ∑ i ∈ Ico (j + 1) n, ab1Weight α m.t n i) := by ring
      _ ≤ L * kernelInt α d + L ^ 2 * (K * kernelInt α d) :=
          add_le_add (mul_le_mul_of_nonneg_left hA hL.le)
            (mul_le_mul_of_nonneg_left h2 (sq_nonneg L))
      _ = Λ * kernelInt α d := by rw [hΛ]; ring
      _ = 1 / 2 := hKd
  have hmain := discrete_gronwall_short_intervals (N := m.N) (t := m.t)
    (fun i k hik hk => m.t_le_t hik hk) (fun n hn => m.t_nonneg hn) hε hQ0 hw0 hrec hsum hloc
    (⌊T / d⌋₊ + 1)
  intro n hn
  have htn : m.t n < ((⌊T / d⌋₊ + 1 : ℕ) : ℝ) * d := by
    have h1 : T / d < ⌊T / d⌋₊ + 1 := Nat.lt_floor_add_one (T / d)
    rw [div_lt_iff₀ hd0] at h1
    push_cast
    linarith [m.t_le_T hn]
  exact hmain n hn htn

/-- **Theorem 5.3**, AM2 part: for each `0 < ρ < 1`, AM2 is 0-stable, with a constant
independent of the mesh, on meshes whose steps satisfy `L h^α / Γ(α + 2) ≤ ρ^α`, that is
`h ≤ ρ h_*` with the critical step `h_* = (Γ(α + 2)/L)^{1/α}` of (3.8).

The proof gives `C_s = (4(1 + Q)²)^P / (1 - ρ^α)` with `Λ = L / (1 - ρ^α)`,
`Q = Λ K_{α+1}(T)` and `P = ⌊T/d⌋ + 1`, where `Λ K_{α+1}(d) = 1/2`. -/
theorem am2_zeroStable (hα : 0 < α) {L ρ : ℝ} (hL : 0 < L) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ Cs : ℝ, ∀ (m : Mesh T) (f : E → ℝ → E) (u0 : E) (D : Set E),
      (∀ i < m.N, m.h i ≤ ρ * (Gamma (α + 2) / L) ^ (1 / α)) →
      (∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ L * ‖x - y‖) →
      ZeroStable m.N u0 (fun n U => am2Sum α m.t f U n + am2Weight α m.t n n • f (U n) (m.t n))
        (fun U => ∀ n ≤ m.N, U n ∈ D) Cs := by
  -- `r = ρ^α` bounds the new-node coefficient, `Λ` the history coefficients and `Q` the
  -- row sums; `Λ K_{α+1}(d) = 1/2`.
  set r := ρ ^ α with hr
  have hr1 : r < 1 := rpow_lt_one hρ0.le hρ1 hα
  have hr1' : 0 < 1 - r := by linarith
  set Λ := L / (1 - r) with hΛ
  set K := kernelInt α T
  set Q := Λ * K with hQ
  set d := (Gamma (α + 1) / (2 * Λ)) ^ α⁻¹ with hd
  refine ⟨(4 * (1 + Q) ^ 2) ^ (⌊T / d⌋₊ + 1) / (1 - r), ?_⟩
  intro m f u0 D hh hlip U W δ ε hU hW hU0 hW0 hUs hWs hδ hε
  beta_reduce at hUs hWs
  have hT : 0 ≤ T := m.T_nonneg
  have hK0 : 0 ≤ K := kernelInt_nonneg hα hT
  have hΛ0 : 0 < Λ := div_pos hL hr1'
  have hQ0 : 0 ≤ Q := mul_nonneg hΛ0.le hK0
  have hΓ : 0 < Gamma (α + 1) := Gamma_add_one_pos hα
  have hd0 : 0 < d := rpow_pos_of_pos (div_pos hΓ (by linarith)) _
  have hKd : Λ * kernelInt α d = 1 / 2 := by
    rw [hd, kernelInt_rpow_inv hα (div_nonneg hΓ.le (by linarith))]
    field_simp
  have hKt : ∀ n ≤ m.N, kernelInt α (m.t n) ≤ K := fun n hn =>
    kernelInt_le_kernelInt hα (m.t_nonneg hn) (m.t_le_T hn)
  -- The step restriction makes the new-node coefficient `L A^{AM2}_{n,n}` at most `ρ^α`.
  have hdiag : ∀ n, 1 ≤ n → n ≤ m.N → L * am2Weight α m.t n n ≤ r := by
    intro n hn1 hn
    rw [m.am2Weight_self hα hn1 hn]
    have hh0 : 0 ≤ m.h (n - 1) := (m.h_pos (by omega)).le
    have hG : 0 < Gamma (α + 2) := Gamma_pos_of_pos (by linarith)
    have hGL : 0 ≤ Gamma (α + 2) / L := div_nonneg hG.le hL.le
    have hpow : m.h (n - 1) ^ α ≤ r * (Gamma (α + 2) / L) := by
      calc m.h (n - 1) ^ α ≤ (ρ * (Gamma (α + 2) / L) ^ (1 / α)) ^ α :=
            rpow_le_rpow hh0 (hh (n - 1) (by omega)) hα.le
        _ = r * (Gamma (α + 2) / L) := by
            rw [mul_rpow hρ0.le (rpow_nonneg hGL _), ← rpow_mul hGL,
              one_div_mul_cancel hα.ne', rpow_one]
    calc L * (m.h (n - 1) ^ α / Gamma (α + 2))
        ≤ L * (r * (Gamma (α + 2) / L) / Gamma (α + 2)) := by gcongr
      _ = r := by field_simp
  set e : ℕ → ℝ := fun n => ‖U n - W n‖ with he
  set w : ℕ → ℕ → ℝ := fun n i => Λ * am2Weight α m.t n i with hw
  have hw0 : ∀ n i, i < n → n ≤ m.N → 0 ≤ w n i := fun n i hi hn =>
    mul_nonneg hΛ0.le (m.am2Weight_nonneg hα hi.le hn)
  have hwsum : ∀ n (s : Finset ℕ) (x : ℕ → ℝ), ∑ i ∈ s, w n i * x i =
      Λ * ∑ i ∈ s, am2Weight α m.t n i * x i := by
    intro n s x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hw]
    ring
  -- One step of the error recursion, with the new-node term moved to the left.
  have hrec : ∀ n ≤ m.N, e n ≤ ε / (1 - r) + ∑ i ∈ range n, w n i * e i := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · simp only [he, hU0, hW0, sub_self, norm_zero, Finset.range_zero, Finset.sum_empty,
        add_zero]
      exact div_nonneg hε hr1'.le
    have hdiff : U n - W n = (am2Sum α m.t f U n - am2Sum α m.t f W n) +
        am2Weight α m.t n n • (f (U n) (m.t n) - f (W n) (m.t n)) - δ n := by
      conv_lhs => rw [hUs n hn1 hn, hWs n hn1 hn]
      rw [smul_sub]; abel
    have hA : ‖am2Sum α m.t f U n - am2Sum α m.t f W n‖ ≤
        L * ∑ i ∈ range n, am2Weight α m.t n i * e i :=
      norm_am2Sum_sub_le hα m f hlip hU hW hn
    have hF : ‖f (U n) (m.t n) - f (W n) (m.t n)‖ ≤ L * e n := hlip _ (hU n hn) _ (hW n hn) _
    have ha0 : 0 ≤ am2Weight α m.t n n := m.am2Weight_nonneg hα le_rfl hn
    have hδn := hδ n hn1 hn
    have hLa := hdiag n hn1 hn
    have he0 : 0 ≤ e n := norm_nonneg _
    have h1 : e n ≤ ε + L * ∑ i ∈ range n, am2Weight α m.t n i * e i +
        (L * am2Weight α m.t n n) * e n := by
      calc e n = ‖(am2Sum α m.t f U n - am2Sum α m.t f W n) +
            am2Weight α m.t n n • (f (U n) (m.t n) - f (W n) (m.t n)) - δ n‖ := by
            rw [← hdiff]
        _ ≤ ‖am2Sum α m.t f U n - am2Sum α m.t f W n‖ +
            am2Weight α m.t n n * ‖f (U n) (m.t n) - f (W n) (m.t n)‖ + ‖δ n‖ := by
            refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
            rw [norm_smul, Real.norm_of_nonneg ha0]
        _ ≤ L * ∑ i ∈ range n, am2Weight α m.t n i * e i +
            am2Weight α m.t n n * (L * e n) + ε := by
            gcongr
        _ = ε + L * ∑ i ∈ range n, am2Weight α m.t n i * e i +
            (L * am2Weight α m.t n n) * e n := by ring
    have h2 : (1 - r) * e n ≤ ε + L * ∑ i ∈ range n, am2Weight α m.t n i * e i := by
      nlinarith [mul_le_mul_of_nonneg_right hLa he0]
    have h3 : ε / (1 - r) + Λ * ∑ i ∈ range n, am2Weight α m.t n i * e i =
        (ε + L * ∑ i ∈ range n, am2Weight α m.t n i * e i) / (1 - r) := by
      rw [hΛ]; field_simp
    rw [hwsum, h3, le_div_iff₀ hr1']
    linarith
  -- The rows sum to at most `Q`.
  have hsum : ∀ n ≤ m.N, ∑ i ∈ range n, w n i ≤ Q := by
    intro n hn
    have h1 := hwsum n (range n) (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1, hQ]
    exact mul_le_mul_of_nonneg_left ((m.sum_range_am2Weight_le hα hn).trans (hKt n hn)) hΛ0.le
  -- The weights of the nodes inside a short interval sum to at most `1/2`.
  have hloc : ∀ j n, j < n → n ≤ m.N → m.t n - m.t j < d →
      ∑ i ∈ Ico (j + 1) n, w n i ≤ 1 / 2 := by
    intro j n hjn hn hdjn
    have h1 := hwsum n (Ico (j + 1) n) (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1, ← hKd]
    have hκ0 : 0 ≤ m.t n - m.t j := sub_nonneg.mpr (m.t_le_t hjn.le hn)
    exact mul_le_mul_of_nonneg_left ((m.sum_am2Weight_Ico_succ_le hα hjn hn).trans
      (kernelInt_le_kernelInt hα hκ0 hdjn.le)) hΛ0.le
  have hmain := discrete_gronwall_short_intervals (N := m.N) (t := m.t)
    (fun i k hik hk => m.t_le_t hik hk) (fun n hn => m.t_nonneg hn)
    (div_nonneg hε hr1'.le) hQ0 hw0 hrec hsum hloc (⌊T / d⌋₊ + 1)
  intro n hn
  have htn : m.t n < ((⌊T / d⌋₊ + 1 : ℕ) : ℝ) * d := by
    have h1 : T / d < ⌊T / d⌋₊ + 1 := Nat.lt_floor_add_one (T / d)
    rw [div_lt_iff₀ hd0] at h1
    push_cast
    linarith [m.t_le_T hn]
  calc ‖U n - W n‖ ≤ (4 * (1 + Q) ^ 2) ^ (⌊T / d⌋₊ + 1) * (ε / (1 - r)) := hmain n hn htn
    _ = (4 * (1 + Q) ^ 2) ^ (⌊T / d⌋₊ + 1) / (1 - r) * ε := by ring

end CaputoDiffEq
