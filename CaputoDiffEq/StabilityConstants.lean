import CaputoDiffEq.Stability

set_option autoImplicit false

/-!
# Explicit stability constants for AM2 and the predictor–corrector (Theorem 5.3)

Theorem 5.3 of the manuscript assumes (Lip) on a set `D` with a constant `L`. For `L > 0`
it sets `ω = (4L)^{1/α}` and states that AB1 admits `C_s = 4 e^{ωT}` on arbitrary meshes,
that the same constant works for AM2 and AB1–AM2 if `ω h ≤ log 2`, where `h = max_i h_i`,
and that all three schemes admit `C_s = 1` if `L = 0`. The AB1 statements are
`ab1_zeroStable` and `ab1_zeroStable_of_const` in `CaputoDiffEq/Stability.lean`. This file
proves the statements for AM2 and AB1–AM2.

* `sum_am2Weight_exp_le` is inequality (5.4): if every step is at most `h`, then
  `∑_{i=0}^{n} A^{AM2}_{n,i} e^{-ω(t_n - t_i)} ≤ e^{ωh} ω^{-α}`.
* `am2_zeroStable_exp` and `pc_zeroStable_exp`: if `L > 0` and `ω h_i ≤ log 2` for each
  step, AM2 and AB1–AM2 are 0-stable with `C_s = 4 e^{ωT}`. The proofs give the smaller
  constants `2 e^{ωT}` (`am2_zeroStable_two_exp`) and `(8/3) e^{ωT}`
  (`pc_zeroStable_eight_thirds_exp`).
* `am2_zeroStable_of_const` and `pc_zeroStable_of_const`: if `f(·, t)` is constant on `D`,
  which is the case `L = 0`, AM2 and AB1–AM2 are 0-stable with `C_s = 1` on every mesh.

The proofs follow the manuscript. With `ε` bounding the residuals, they show that the
weighted maximum `E = max_n e^{-ω t_n} ‖U_n - W_n‖` satisfies `E ≤ ε + q E`, with `q = 1/2`
for AM2 and `q = 5/8` for AB1–AM2, so that `E ≤ ε / (1 - q)`. Since `E` is a maximum over
all nodes, the new-node term of AM2, which contains `‖U_n - W_n‖` itself, is bounded in the
same way as the history terms. For AB1–AM2, the new-node term of (5.4) gives
`L A^{AM2}_{n,n} ≤ 1/2` for each `n`.

The manuscript proves (5.4) by bounding the integrand: both nodes of the cell that contains
`s` satisfy `t_i ≤ s + h`. Here each cell is compared with its AB1 weight instead,
`B_{n,i} e^{-ω(t_n - t_i)} + C_{n,i+1} e^{-ω(t_n - t_{i+1})} ≤ e^{ωh} A_{n,i} e^{-ω(t_n - t_i)}`,
and (5.3) bounds the sum of the right-hand sides.

As in `ab1_zeroStable`, (Lip) is assumed for every time `s`, although only the nodes
`t_i ∈ [0, T]` are used. Nothing in the explicit constants of Theorem 5.3 is left out. The
mesh-independent constants for AM2 with `h ≤ ρ h_*` and for AB1–AM2 on arbitrary meshes are
`am2_zeroStable` and `pc_zeroStable` in `CaputoDiffEq/Stability.lean`.
-/

open Real Finset

namespace CaputoDiffEq.StabilityConstants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

/-! ## Inequality (5.4) -/

/-- **Inequality (5.4)**. If every step of the mesh is at most `h`, the exponentially
weighted AM2 row sum, including the new node `i = n`, satisfies
`∑_{i ≤ n} A^{AM2}_{n,i} e^{-ω(t_n - t_i)} ≤ e^{ωh} ω^{-α}`. -/
theorem sum_am2Weight_exp_le (hα : 0 < α) (m : Mesh T) {ω h : ℝ} (hω : 0 < ω)
    (hh : ∀ i < m.N, m.h i ≤ h) {n : ℕ} (hn : n ≤ m.N) :
    ∑ i ∈ range (n + 1), am2Weight α m.t n i * exp (-(ω * (m.t n - m.t i))) ≤
      exp (ω * h) * ω ^ (-α) := by
  set g : ℕ → ℝ := fun i => exp (-(ω * (m.t n - m.t i))) with hg
  -- Regroup the row by cells: cell `i` carries `B_{n,i}` at `t_i` and `C_{n,i+1}` at `t_{i+1}`.
  have hsplit : ∑ i ∈ range (n + 1), am2Weight α m.t n i * g i =
      ∑ i ∈ range n, (am2Left α m.t n i * g i + am2Right α m.t n i * g (i + 1)) := by
    have h1 : ∀ i ∈ range (n + 1), am2Weight α m.t n i * g i =
        (if i < n then am2Left α m.t n i * g i else 0) +
          (if 0 < i then am2Right α m.t n (i - 1) * g i else 0) := by
      intro i _
      simp only [am2Weight]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [lt_irrefl, ite_false, add_zero, Nat.succ_pos, ite_true, Nat.add_sub_cancel]
    congr 1
    exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])
  rw [hsplit]
  -- Each cell contributes at most `e^{ωh} A_{n,i} e^{-ω(t_n - t_i)}`.
  have hcell : ∀ i ∈ range n, am2Left α m.t n i * g i + am2Right α m.t n i * g (i + 1) ≤
      exp (ω * h) * (ab1Weight α m.t n i * g i) := by
    intro i hi
    have hi' : i < n := mem_range.mp hi
    have hiN : i < m.N := by omega
    have hhi : 0 < m.h i := m.h_pos hiN
    have hB := m.am2Left_nonneg hα hi' hn
    have hC := m.am2Right_nonneg hα hi' hn
    have hg0 : 0 ≤ g i := (exp_pos _).le
    have hexp1 : 1 ≤ exp (ω * h) := one_le_exp (by nlinarith [hh i hiN])
    have hgsucc : g (i + 1) ≤ exp (ω * h) * g i := by
      simp only [hg]
      rw [← exp_add]
      apply exp_le_exp.mpr
      have : m.t (i + 1) = m.t i + m.h i := by simp [Mesh.h]
      rw [this]
      nlinarith [hh i hiN]
    rw [← m.am2Left_add_am2Right hα hiN n]
    nlinarith [mul_le_mul_of_nonneg_left hgsucc hC,
      mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hB hg0)]
  calc ∑ i ∈ range n, (am2Left α m.t n i * g i + am2Right α m.t n i * g (i + 1))
      ≤ ∑ i ∈ range n, exp (ω * h) * (ab1Weight α m.t n i * g i) := Finset.sum_le_sum hcell
    _ = exp (ω * h) * ∑ i ∈ range n, ab1Weight α m.t n i * g i := by rw [Finset.mul_sum]
    _ ≤ exp (ω * h) * ω ^ (-α) :=
        mul_le_mul_of_nonneg_left (m.sum_ab1Weight_exp_le hα hω hn) (exp_pos _).le

/-- Inequality (5.4) when `ω h_i ≤ log 2` for each step:
`∑_{i ≤ n} A^{AM2}_{n,i} e^{-ω(t_n - t_i)} ≤ 2 ω^{-α}`. -/
lemma sum_am2Weight_exp_le_two (hα : 0 < α) (m : Mesh T) {ω : ℝ} (hω : 0 < ω)
    (hh : ∀ i < m.N, ω * m.h i ≤ log 2) {n : ℕ} (hn : n ≤ m.N) :
    ∑ i ∈ range (n + 1), am2Weight α m.t n i * exp (-(ω * (m.t n - m.t i))) ≤
      2 * ω ^ (-α) := by
  have hh' : ∀ i < m.N, m.h i ≤ log 2 / ω := fun i hi => by
    rw [le_div_iff₀ hω]; linarith [hh i hi]
  have h2 : exp (ω * (log 2 / ω)) = 2 := by
    rw [mul_div_cancel₀ _ hω.ne', exp_log two_pos]
  simpa [h2] using sum_am2Weight_exp_le hα m hω hh' hn

/-! ## Exponentially weighted errors -/

/-- With `ω = (4L)^{1/α}`, we have `L ω^{-α} = 1/4`. -/
lemma mul_rpow_neg_eq_quarter (hα : 0 < α) {L : ℝ} (hL : 0 < L) :
    L * ((4 * L) ^ (1 / α)) ^ (-α) = 1 / 4 := by
  rw [← rpow_mul (by linarith), show 1 / α * -α = -1 by field_simp, rpow_neg_one]
  field_simp

/-- If the weighted errors satisfy `e^{-ω t_i} e_i ≤ B` for each `i ∈ s`, then for
nonnegative weights `e^{-ω t_n} ∑_{i ∈ s} w_i e_i ≤ (∑_{i ∈ s} w_i e^{-ω(t_n - t_i)}) B`. -/
lemma exp_neg_mul_sum_le {s : Finset ℕ} {w e t : ℕ → ℝ} {ω tn B : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hB : ∀ i ∈ s, exp (-(ω * t i)) * e i ≤ B) :
    exp (-(ω * tn)) * ∑ i ∈ s, w i * e i ≤
      (∑ i ∈ s, w i * exp (-(ω * (tn - t i)))) * B := by
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hsplit : exp (-(ω * tn)) * (w i * e i) =
      (w i * exp (-(ω * (tn - t i)))) * (exp (-(ω * t i)) * e i) := by
    have : exp (-(ω * tn)) = exp (-(ω * (tn - t i))) * exp (-(ω * t i)) := by
      rw [← exp_add]; ring_nf
    rw [this]; ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left (hB i hi) (mul_nonneg (hw i hi) (exp_pos _).le)

/-- The step from `E ≤ ε + q E` to `E ≤ ε / (1 - q)` for `E = max_{n ≤ N} x_n`. If
`x_n ≤ ε + q B` for each `n ≤ N` and each common upper bound `B` of `x_0, …, x_N`, and
`q < 1`, then `x_n ≤ ε / (1 - q)` for each `n ≤ N`. -/
lemma le_div_of_le_add_mul_bound {N : ℕ} {x : ℕ → ℝ} {ε q : ℝ} (hq : q < 1)
    (hx : ∀ B, (∀ k ≤ N, x k ≤ B) → ∀ n ≤ N, x n ≤ ε + q * B) :
    ∀ n ≤ N, x n ≤ ε / (1 - q) := by
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (range (N + 1)) x ⟨0, by simp⟩
  have hk₀N : k₀ ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk₀)
  have hB : ∀ k ≤ N, x k ≤ x k₀ := fun k hk => hmax k (mem_range.mpr (by omega))
  have h1 := hx (x k₀) hB k₀ hk₀N
  have h2 : x k₀ ≤ ε / (1 - q) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact fun n hn => (hB n hn).trans h2

/-- Removing the exponential weight: if `e^{-ω t} x ≤ c` with `0 ≤ ω`, `t ≤ T` and
`0 ≤ c`, then `x ≤ e^{ωT} c`. -/
lemma le_exp_mul_of_exp_neg_mul_le {ω t x c : ℝ} (hω : 0 ≤ ω) (htT : t ≤ T) (hc : 0 ≤ c)
    (hx : exp (-(ω * t)) * x ≤ c) : x ≤ exp (ω * T) * c := by
  have h1 : x = exp (ω * t) * (exp (-(ω * t)) * x) := by
    rw [← mul_assoc, ← exp_add]; simp
  calc x = exp (ω * t) * (exp (-(ω * t)) * x) := h1
    _ ≤ exp (ω * t) * c := mul_le_mul_of_nonneg_left hx (exp_pos _).le
    _ ≤ exp (ω * T) * c := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) hc

omit [NormedSpace ℝ E] in
/-- A 0-stability constant can be enlarged. -/
lemma zeroStable_of_le {N : ℕ} {u0 : E} {Φ : ℕ → (ℕ → E) → E} {adm : (ℕ → E) → Prop}
    {C C' : ℝ} (hs : ZeroStable N u0 Φ adm C) (hCC' : C ≤ C') :
    ZeroStable N u0 Φ adm C' := by
  intro U W δ ε hU hW hU0 hW0 hUs hWs hδ hε n hn
  exact (hs U W δ ε hU hW hU0 hW0 hUs hWs hδ hε n hn).trans
    (mul_le_mul_of_nonneg_right hCC' hε)

/-! ## AM2 and the predictor–corrector with `L > 0` -/

/-- **Theorem 5.3**, AM2 with `L > 0`, with the constant that the proof gives. If `f(·, t)`
is `L`-Lipschitz on `D` and every step satisfies `ω h_i ≤ log 2` with `ω = (4L)^{1/α}`, then
AM2 is 0-stable with constant `2 e^{ωT}`: the weighted maximum
`E = max_n e^{-ω t_n} ‖U_n - W_n‖` satisfies `E ≤ ε + E/2`. -/
theorem am2_zeroStable_two_exp (hα : 0 < α) (m : Mesh T) (f : E → ℝ → E) (u0 : E)
    {D : Set E} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ L * ‖x - y‖)
    (hh : ∀ i < m.N, (4 * L) ^ (1 / α) * m.h i ≤ log 2) :
    ZeroStable m.N u0 (fun n U => am2Sum α m.t f U n + am2Weight α m.t n n • f (U n) (m.t n))
      (fun U => ∀ n ≤ m.N, U n ∈ D) (2 * exp ((4 * L) ^ (1 / α) * T)) := by
  intro U W δ ε hU hW hU0 hW0 hUs hWs hδ hε
  beta_reduce at hUs hWs
  have hLω := mul_rpow_neg_eq_quarter hα hL
  set ω := (4 * L) ^ (1 / α) with hω
  have hωpos : 0 < ω := rpow_pos_of_pos (by linarith) _
  set e : ℕ → ℝ := fun n => ‖U n - W n‖ with he
  -- One step of the error recursion, with the new node in the sum.
  have hrec : ∀ n, 1 ≤ n → n ≤ m.N →
      e n ≤ ε + L * ∑ i ∈ range (n + 1), am2Weight α m.t n i * e i := by
    intro n hn1 hn
    have hdiff : U n - W n = (am2Sum α m.t f U n - am2Sum α m.t f W n) +
        am2Weight α m.t n n • (f (U n) (m.t n) - f (W n) (m.t n)) - δ n := by
      conv_lhs => rw [hUs n hn1 hn, hWs n hn1 hn]
      rw [smul_sub]; abel
    have hA : ‖am2Sum α m.t f U n - am2Sum α m.t f W n‖ ≤
        L * ∑ i ∈ range n, am2Weight α m.t n i * e i :=
      norm_am2Sum_sub_le hα m f hlip hU hW hn
    have hF : ‖f (U n) (m.t n) - f (W n) (m.t n)‖ ≤ L * e n := hlip _ (hU n hn) _ (hW n hn) _
    have ha0 : 0 ≤ am2Weight α m.t n n := m.am2Weight_nonneg hα le_rfl hn
    calc e n = ‖(am2Sum α m.t f U n - am2Sum α m.t f W n) +
          am2Weight α m.t n n • (f (U n) (m.t n) - f (W n) (m.t n)) - δ n‖ := by
          rw [← hdiff]
      _ ≤ ‖am2Sum α m.t f U n - am2Sum α m.t f W n‖ +
          am2Weight α m.t n n * ‖f (U n) (m.t n) - f (W n) (m.t n)‖ + ‖δ n‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
          rw [norm_smul, Real.norm_of_nonneg ha0]
      _ ≤ L * ∑ i ∈ range n, am2Weight α m.t n i * e i +
          am2Weight α m.t n n * (L * e n) + ε :=
          add_le_add (add_le_add hA (mul_le_mul_of_nonneg_left hF ha0)) (hδ n hn1 hn)
      _ = ε + L * ∑ i ∈ range (n + 1), am2Weight α m.t n i * e i := by
          rw [Finset.sum_range_succ]; ring
  -- The weighted maximum satisfies `E ≤ ε + E/2`.
  have hweighted : ∀ n ≤ m.N, exp (-(ω * m.t n)) * e n ≤ ε / (1 - 1 / 2) := by
    apply le_div_of_le_add_mul_bound (by norm_num)
    intro B hB n hn
    have hB0 : 0 ≤ B := by simpa [he, hU0, hW0] using hB 0 (Nat.zero_le _)
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · simp only [he, hU0, hW0, sub_self, norm_zero, mul_zero]
      positivity
    have htn : 0 ≤ m.t n := m.t_nonneg hn
    have hexp1 : exp (-(ω * m.t n)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have hsum := exp_neg_mul_sum_le (s := range (n + 1)) (w := fun i => am2Weight α m.t n i)
      (e := e) (t := m.t) (ω := ω) (tn := m.t n) (B := B)
      (fun i hi => m.am2Weight_nonneg hα (Nat.lt_succ_iff.mp (mem_range.mp hi)) hn)
      (fun i hi => hB i ((Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hn))
    have h54 := sum_am2Weight_exp_le_two hα m hωpos hh hn
    calc exp (-(ω * m.t n)) * e n
        ≤ exp (-(ω * m.t n)) * (ε + L * ∑ i ∈ range (n + 1), am2Weight α m.t n i * e i) :=
          mul_le_mul_of_nonneg_left (hrec n hn1 hn) (exp_pos _).le
      _ = exp (-(ω * m.t n)) * ε +
          L * (exp (-(ω * m.t n)) * ∑ i ∈ range (n + 1), am2Weight α m.t n i * e i) := by
          ring
      _ ≤ ε + L * (2 * ω ^ (-α) * B) := by
          apply add_le_add (by nlinarith)
          exact mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right h54 hB0))
            hL.le
      _ = ε + 1 / 2 * B := by
          rw [show L * (2 * ω ^ (-α) * B) = 2 * (L * ω ^ (-α)) * B by ring, hLω]; ring
  intro n hn
  calc ‖U n - W n‖ = e n := rfl
    _ ≤ exp (ω * T) * (ε / (1 - 1 / 2)) :=
        le_exp_mul_of_exp_neg_mul_le hωpos.le (m.t_le_T hn) (by positivity) (hweighted n hn)
    _ = 2 * exp (ω * T) * ε := by ring

/-- **Theorem 5.3**, AM2 with `L > 0`. If `f(·, t)` is `L`-Lipschitz on `D` and every step
satisfies `ω h_i ≤ log 2` with `ω = (4L)^{1/α}`, then AM2 is 0-stable with the AB1 constant
`4 e^{ωT}`. -/
theorem am2_zeroStable_exp (hα : 0 < α) (m : Mesh T) (f : E → ℝ → E) (u0 : E)
    {D : Set E} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ L * ‖x - y‖)
    (hh : ∀ i < m.N, (4 * L) ^ (1 / α) * m.h i ≤ log 2) :
    ZeroStable m.N u0 (fun n U => am2Sum α m.t f U n + am2Weight α m.t n n • f (U n) (m.t n))
      (fun U => ∀ n ≤ m.N, U n ∈ D) (4 * exp ((4 * L) ^ (1 / α) * T)) :=
  zeroStable_of_le (am2_zeroStable_two_exp hα m f u0 hL hlip hh)
    (by nlinarith [exp_pos ((4 * L) ^ (1 / α) * T)])

/-- **Theorem 5.3**, predictor–corrector with `L > 0`, with the constant that the proof
gives. If `f(·, t)` is `L`-Lipschitz on `D`, the computed predictors lie in `D`, and every step
satisfies `ω h_i ≤ log 2` with `ω = (4L)^{1/α}`, then AB1–AM2 is 0-stable with constant
`(8/3) e^{ωT}`: the weighted maximum `E = max_n e^{-ω t_n} ‖U_n - W_n‖` satisfies
`E ≤ ε + (5/8) E`, because `L a_n ≤ 1/2` for the new-node weight `a_n = A^{AM2}_{n,n}`. -/
theorem pc_zeroStable_eight_thirds_exp (hα : 0 < α) (m : Mesh T) (f : E → ℝ → E) (u0 : E)
    {D : Set E} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ L * ‖x - y‖)
    (hh : ∀ i < m.N, (4 * L) ^ (1 / α) * m.h i ≤ log 2) :
    ZeroStable m.N u0
      (fun n U => am2Sum α m.t f U n +
        am2Weight α m.t n n • f (pcPredictor α m.t f u0 U n) (m.t n))
      (fun U => ∀ n ≤ m.N, U n ∈ D ∧ pcPredictor α m.t f u0 U n ∈ D)
      (8 / 3 * exp ((4 * L) ^ (1 / α) * T)) := by
  intro U W δ ε hU hW hU0 hW0 hUs hWs hδ hε
  beta_reduce at hUs hWs
  have hLω := mul_rpow_neg_eq_quarter hα hL
  set ω := (4 * L) ^ (1 / α) with hω
  have hωpos : 0 < ω := rpow_pos_of_pos (by linarith) _
  have hUD : ∀ n ≤ m.N, U n ∈ D := fun n hn => (hU n hn).1
  have hWD : ∀ n ≤ m.N, W n ∈ D := fun n hn => (hW n hn).1
  set e : ℕ → ℝ := fun n => ‖U n - W n‖ with he
  -- One step of the error recursion: the corrector history and the predictor history.
  have hrec : ∀ n, 1 ≤ n → n ≤ m.N →
      e n ≤ ε + L * ∑ i ∈ range n, am2Weight α m.t n i * e i +
        L ^ 2 * am2Weight α m.t n n * ∑ i ∈ range n, ab1Weight α m.t n i * e i := by
    intro n hn1 hn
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
    calc e n = ‖(am2Sum α m.t f U n - am2Sum α m.t f W n) +
          am2Weight α m.t n n • (f (pcPredictor α m.t f u0 U n) (m.t n) -
            f (pcPredictor α m.t f u0 W n) (m.t n)) - δ n‖ := by rw [← hdiff]
      _ ≤ ‖am2Sum α m.t f U n - am2Sum α m.t f W n‖ +
          am2Weight α m.t n n * ‖f (pcPredictor α m.t f u0 U n) (m.t n) -
            f (pcPredictor α m.t f u0 W n) (m.t n)‖ + ‖δ n‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
          rw [norm_smul, Real.norm_of_nonneg ha0]
      _ ≤ L * ∑ i ∈ range n, am2Weight α m.t n i * e i +
          am2Weight α m.t n n * (L * (L * ∑ i ∈ range n, ab1Weight α m.t n i * e i)) + ε :=
          add_le_add (add_le_add hA (mul_le_mul_of_nonneg_left hP ha0)) (hδ n hn1 hn)
      _ = ε + L * ∑ i ∈ range n, am2Weight α m.t n i * e i +
          L ^ 2 * am2Weight α m.t n n * ∑ i ∈ range n, ab1Weight α m.t n i * e i := by ring
  -- Split (5.4) into the history part and the new-node weight `a_n = A^{AM2}_{n,n}`.
  have h54 : ∀ n ≤ m.N,
      ∑ i ∈ range n, am2Weight α m.t n i * exp (-(ω * (m.t n - m.t i))) +
        am2Weight α m.t n n ≤ 2 * ω ^ (-α) := by
    intro n hn
    have h := sum_am2Weight_exp_le_two hα m hωpos hh hn
    rwa [Finset.sum_range_succ, sub_self, mul_zero, neg_zero, exp_zero, mul_one] at h
  have hhist : ∀ n ≤ m.N,
      ∑ i ∈ range n, am2Weight α m.t n i * exp (-(ω * (m.t n - m.t i))) ≤ 2 * ω ^ (-α) := by
    intro n hn
    linarith [h54 n hn, m.am2Weight_nonneg hα le_rfl hn]
  -- The new-node term of (5.4) gives `L a_n ≤ 1/2`.
  have hdiag : ∀ n ≤ m.N, L * am2Weight α m.t n n ≤ 1 / 2 := by
    intro n hn
    have hrest : 0 ≤ ∑ i ∈ range n, am2Weight α m.t n i * exp (-(ω * (m.t n - m.t i))) :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (m.am2Weight_nonneg hα (mem_range.mp hi).le hn) (exp_pos _).le
    have ha : am2Weight α m.t n n ≤ 2 * ω ^ (-α) := by linarith [h54 n hn]
    calc L * am2Weight α m.t n n ≤ L * (2 * ω ^ (-α)) := mul_le_mul_of_nonneg_left ha hL.le
      _ = 2 * (L * ω ^ (-α)) := by ring
      _ = 1 / 2 := by rw [hLω]; norm_num
  -- The weighted maximum satisfies `E ≤ ε + (5/8) E`.
  have hweighted : ∀ n ≤ m.N, exp (-(ω * m.t n)) * e n ≤ ε / (1 - 5 / 8) := by
    apply le_div_of_le_add_mul_bound (by norm_num)
    intro B hB n hn
    have hB0 : 0 ≤ B := by simpa [he, hU0, hW0] using hB 0 (Nat.zero_le _)
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · simp only [he, hU0, hW0, sub_self, norm_zero, mul_zero]
      positivity
    have htn : 0 ≤ m.t n := m.t_nonneg hn
    have hexp1 : exp (-(ω * m.t n)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have ha0 : 0 ≤ am2Weight α m.t n n := m.am2Weight_nonneg hα le_rfl hn
    have hS1 := exp_neg_mul_sum_le (s := range n) (w := fun i => am2Weight α m.t n i)
      (e := e) (t := m.t) (ω := ω) (tn := m.t n) (B := B)
      (fun i hi => m.am2Weight_nonneg hα (mem_range.mp hi).le hn)
      (fun i hi => hB i ((mem_range.mp hi).le.trans hn))
    have hS2 := exp_neg_mul_sum_le (s := range n) (w := fun i => ab1Weight α m.t n i)
      (e := e) (t := m.t) (ω := ω) (tn := m.t n) (B := B)
      (fun i hi => m.ab1Weight_nonneg hα (mem_range.mp hi) hn)
      (fun i hi => hB i ((mem_range.mp hi).le.trans hn))
    have h53 := m.sum_ab1Weight_exp_le hα hωpos hn
    have hLa := hdiag n hn
    have hc : 0 ≤ L ^ 2 * am2Weight α m.t n n := mul_nonneg (sq_nonneg L) ha0
    calc exp (-(ω * m.t n)) * e n
        ≤ exp (-(ω * m.t n)) * (ε + L * ∑ i ∈ range n, am2Weight α m.t n i * e i +
            L ^ 2 * am2Weight α m.t n n * ∑ i ∈ range n, ab1Weight α m.t n i * e i) :=
          mul_le_mul_of_nonneg_left (hrec n hn1 hn) (exp_pos _).le
      _ = exp (-(ω * m.t n)) * ε +
          L * (exp (-(ω * m.t n)) * ∑ i ∈ range n, am2Weight α m.t n i * e i) +
          L ^ 2 * am2Weight α m.t n n *
            (exp (-(ω * m.t n)) * ∑ i ∈ range n, ab1Weight α m.t n i * e i) := by ring
      _ ≤ ε + L * (2 * ω ^ (-α) * B) + L ^ 2 * am2Weight α m.t n n * (ω ^ (-α) * B) := by
          apply add_le_add (add_le_add (by nlinarith) _) _
          · exact mul_le_mul_of_nonneg_left
              (hS1.trans (mul_le_mul_of_nonneg_right (hhist n hn) hB0)) hL.le
          · exact mul_le_mul_of_nonneg_left
              (hS2.trans (mul_le_mul_of_nonneg_right h53 hB0)) hc
      _ = ε + 2 * (L * ω ^ (-α)) * B + (L * am2Weight α m.t n n) * (L * ω ^ (-α)) * B := by
          ring
      _ ≤ ε + 2 * (1 / 4) * B + 1 / 2 * (1 / 4) * B := by
          rw [hLω]
          have := mul_le_mul_of_nonneg_right hLa (by positivity : (0 : ℝ) ≤ 1 / 4 * B)
          nlinarith
      _ = ε + 5 / 8 * B := by ring
  intro n hn
  calc ‖U n - W n‖ = e n := rfl
    _ ≤ exp (ω * T) * (ε / (1 - 5 / 8)) :=
        le_exp_mul_of_exp_neg_mul_le hωpos.le (m.t_le_T hn) (by positivity) (hweighted n hn)
    _ = 8 / 3 * exp (ω * T) * ε := by ring

/-- **Theorem 5.3**, predictor–corrector with `L > 0`. If `f(·, t)` is `L`-Lipschitz on `D`,
the computed predictors lie in `D`, and every step satisfies `ω h_i ≤ log 2` with
`ω = (4L)^{1/α}`, then AB1–AM2 is 0-stable with the AB1 constant `4 e^{ωT}`. -/
theorem pc_zeroStable_exp (hα : 0 < α) (m : Mesh T) (f : E → ℝ → E) (u0 : E)
    {D : Set E} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ L * ‖x - y‖)
    (hh : ∀ i < m.N, (4 * L) ^ (1 / α) * m.h i ≤ log 2) :
    ZeroStable m.N u0
      (fun n U => am2Sum α m.t f U n +
        am2Weight α m.t n n • f (pcPredictor α m.t f u0 U n) (m.t n))
      (fun U => ∀ n ≤ m.N, U n ∈ D ∧ pcPredictor α m.t f u0 U n ∈ D)
      (4 * exp ((4 * L) ^ (1 / α) * T)) :=
  zeroStable_of_le (pc_zeroStable_eight_thirds_exp hα m f u0 hL hlip hh)
    (by nlinarith [exp_pos ((4 * L) ^ (1 / α) * T)])

/-! ## AM2 and the predictor–corrector with `L = 0` -/

/-- **Theorem 5.3**, AM2 with `L = 0`: if `f(·, t)` is constant on `D`, AM2 is 0-stable
with constant `1` on every mesh. -/
theorem am2_zeroStable_of_const (m : Mesh T) (f : E → ℝ → E) (u0 : E) {D : Set E}
    (hconst : ∀ x ∈ D, ∀ y ∈ D, ∀ s, f x s = f y s) :
    ZeroStable m.N u0 (fun n U => am2Sum α m.t f U n + am2Weight α m.t n n • f (U n) (m.t n))
      (fun U => ∀ n ≤ m.N, U n ∈ D) 1 := by
  intro U W δ ε hU hW hU0 hW0 hUs hWs hδ hε n hnN
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hU0, hW0, hε]
  have hsum : am2Sum α m.t f U n = am2Sum α m.t f W n := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    rw [hconst _ (hU i (by omega)) _ (hW i (by omega))]
  have hnew : f (U n) (m.t n) = f (W n) (m.t n) := hconst _ (hU n hnN) _ (hW n hnN) _
  have hdiff : U n - W n = -δ n := by
    conv_lhs => rw [hUs n hn hnN, hWs n hn hnN]
    simp only [hsum, hnew]
    abel
  rw [hdiff, norm_neg, one_mul]
  exact hδ n hn hnN

/-- **Theorem 5.3**, predictor–corrector with `L = 0`: if `f(·, t)` is constant on `D` and
the computed predictors lie in `D`, AB1–AM2 is 0-stable with constant `1` on every mesh. -/
theorem pc_zeroStable_of_const (m : Mesh T) (f : E → ℝ → E) (u0 : E) {D : Set E}
    (hconst : ∀ x ∈ D, ∀ y ∈ D, ∀ s, f x s = f y s) :
    ZeroStable m.N u0
      (fun n U => am2Sum α m.t f U n +
        am2Weight α m.t n n • f (pcPredictor α m.t f u0 U n) (m.t n))
      (fun U => ∀ n ≤ m.N, U n ∈ D ∧ pcPredictor α m.t f u0 U n ∈ D) 1 := by
  intro U W δ ε hU hW hU0 hW0 hUs hWs hδ hε n hnN
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hU0, hW0, hε]
  have hsum : am2Sum α m.t f U n = am2Sum α m.t f W n := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    rw [hconst _ (hU i (by omega)).1 _ (hW i (by omega)).1]
  have hnew : f (pcPredictor α m.t f u0 U n) (m.t n) = f (pcPredictor α m.t f u0 W n) (m.t n) :=
    hconst _ (hU n hnN).2 _ (hW n hnN).2 _
  have hdiff : U n - W n = -δ n := by
    conv_lhs => rw [hUs n hn hnN, hWs n hn hnN]
    simp only [hsum, hnew]
    abel
  rw [hdiff, norm_neg, one_mul]
  exact hδ n hn hnN

end CaputoDiffEq.StabilityConstants
