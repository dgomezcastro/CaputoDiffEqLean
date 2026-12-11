import CaputoDiffEq.Schemes

/-!
# Stability and convergence (Section 5)

* `ZeroStable` is Definition 5.1: a perturbation `δ_n` added at every step changes
  the nodal values by at most `C_s max |δ_n|`.
* `convergence_of_consistency` is Lemma 5.2.
* `ab1_zeroStable` is the AB1 part of Theorem 5.3: with a Lipschitz constant
  `L > 0` and `ω = (4L)^{1/α}`, AB1 is 0-stable on arbitrary meshes with constant
  `C_s = 4 e^{ωT}`. `ab1_zeroStable_of_const` covers `L = 0` with `C_s = 1`.
* `pc_zeroStable` and `am2_zeroStable` state the predictor–corrector and AM2 parts.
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

/-- **Theorem 5.3**, predictor–corrector part: if `f(·, t)` is `L`-Lipschitz on `D` and
the computed predictors also lie in `D`, the predictor–corrector scheme is 0-stable on
arbitrary meshes, with a constant that depends only on `L`, `α` and `T`. With
`ω = (4L)^{1/α}` the constant `4 e^{ωT}` works whenever `ω max_i h_i ≤ log 2`.

Stated only. -/
theorem pc_zeroStable (hα : 0 < α) {L : ℝ} (hL : 0 < L) :
    ∃ Cs : ℝ, ∀ (m : Mesh T) (f : E → ℝ → E) (u0 : E) (D : Set E),
      (∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ L * ‖x - y‖) →
      ZeroStable m.N u0
        (fun n U => am2Sum α m.t f U n +
          am2Weight α m.t n n • f (pcPredictor α m.t f u0 U n) (m.t n))
        (fun U => ∀ n ≤ m.N, U n ∈ D ∧ pcPredictor α m.t f u0 U n ∈ D) Cs := by
  sorry

/-- **Theorem 5.3**, AM2 part: for each `0 < ρ < 1`, AM2 is 0-stable, with a constant
independent of the mesh, on meshes whose steps satisfy `L h^α / Γ(α + 2) ≤ ρ^α`, that is
`h ≤ ρ h_*` with the critical step `h_* = (Γ(α + 2)/L)^{1/α}` of (3.8).

Stated only. -/
theorem am2_zeroStable (hα : 0 < α) {L ρ : ℝ} (hL : 0 < L) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ Cs : ℝ, ∀ (m : Mesh T) (f : E → ℝ → E) (u0 : E) (D : Set E),
      (∀ i < m.N, m.h i ≤ ρ * (Gamma (α + 2) / L) ^ (1 / α)) →
      (∀ x ∈ D, ∀ y ∈ D, ∀ s, ‖f x s - f y s‖ ≤ L * ‖x - y‖) →
      ZeroStable m.N u0 (fun n U => am2Sum α m.t f U n + am2Weight α m.t n n • f (U n) (m.t n))
        (fun U => ∀ n ≤ m.N, U n ∈ D) Cs := by
  sorry

end CaputoDiffEq
