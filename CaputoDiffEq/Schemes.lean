import CaputoDiffEq.Gronwall

/-!
# The Adams schemes

The schemes of Section 3 of the manuscript for `ᶜDᵅ u = f(u, t)`, `u(0) = u₀`, with
values in a real normed space `E`:

* AB1 `U_k = u₀ + ∑_{i<k} A_{k,i} f(U_i, t_i)`;
* AM2 `U_k = u₀ + ∑_{i≤k} A^{AM2}_{k,i} f(U_i, t_i)`, an implicit relation;
* the AB1–AM2 predictor–corrector, which replaces `U_k` in the last AM2 term by
  the AB1 predictor `V_k = u₀ + ∑_{i<k} A_{k,i} f(U_i, t_i)`.

Each scheme is a relation `IsAB1Solution`, `IsAM2Solution` or `IsPCSolution` on the
nodal values; `ab1Seq` and `pcSeq` construct the explicit solutions.
-/

open Real Finset

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The AB1 history sum `∑_{i<k} A_{k,i} f(U_i, t_i)`. -/
noncomputable def ab1Sum (α : ℝ) (t : ℕ → ℝ) (f : E → ℝ → E) (U : ℕ → E) (k : ℕ) : E :=
  ∑ i ∈ range k, ab1Weight α t k i • f (U i) (t i)

/-- The AM2 history sum without the new node, `∑_{i<k} A^{AM2}_{k,i} f(U_i, t_i)`. -/
noncomputable def am2Sum (α : ℝ) (t : ℕ → ℝ) (f : E → ℝ → E) (U : ℕ → E) (k : ℕ) : E :=
  ∑ i ∈ range k, am2Weight α t k i • f (U i) (t i)

/-- The AB1 predictor `V_k = u₀ + ∑_{i<k} A_{k,i} f(U_i, t_i)`. -/
noncomputable def pcPredictor (α : ℝ) (t : ℕ → ℝ) (f : E → ℝ → E) (u0 : E) (U : ℕ → E)
    (k : ℕ) : E :=
  u0 + ab1Sum α t f U k

variable {T : ℝ}

/-- `U` solves AB1 on the mesh `m`. -/
def IsAB1Solution (α : ℝ) (m : Mesh T) (f : E → ℝ → E) (u0 : E) (U : ℕ → E) : Prop :=
  U 0 = u0 ∧ ∀ k, 1 ≤ k → k ≤ m.N → U k = u0 + ab1Sum α m.t f U k

/-- `U` solves the implicit AM2 scheme on the mesh `m`. -/
def IsAM2Solution (α : ℝ) (m : Mesh T) (f : E → ℝ → E) (u0 : E) (U : ℕ → E) : Prop :=
  U 0 = u0 ∧ ∀ k, 1 ≤ k → k ≤ m.N →
    U k = u0 + am2Sum α m.t f U k + am2Weight α m.t k k • f (U k) (m.t k)

/-- `U` solves the AB1–AM2 predictor–corrector scheme on the mesh `m`. -/
def IsPCSolution (α : ℝ) (m : Mesh T) (f : E → ℝ → E) (u0 : E) (U : ℕ → E) : Prop :=
  U 0 = u0 ∧ ∀ k, 1 ≤ k → k ≤ m.N →
    U k = u0 + am2Sum α m.t f U k +
      am2Weight α m.t k k • f (pcPredictor α m.t f u0 U k) (m.t k)

/-- The AB1 solution, defined by recursion over the full history. -/
noncomputable def ab1Seq (α : ℝ) (t : ℕ → ℝ) (f : E → ℝ → E) (u0 : E) : ℕ → E
  | 0 => u0
  | k + 1 => u0 + ∑ i : Fin (k + 1), ab1Weight α t (k + 1) i • f (ab1Seq α t f u0 i) (t i)

lemma ab1Seq_succ (α : ℝ) (t : ℕ → ℝ) (f : E → ℝ → E) (u0 : E) (k : ℕ) :
    ab1Seq α t f u0 (k + 1) = u0 + ab1Sum α t f (ab1Seq α t f u0) (k + 1) := by
  rw [ab1Seq, ab1Sum, ← Fin.sum_univ_eq_sum_range
    (fun i => ab1Weight α t (k + 1) i • f (ab1Seq α t f u0 i) (t i))]

/-- `ab1Seq` solves AB1. -/
theorem ab1Seq_isAB1Solution (α : ℝ) (m : Mesh T) (f : E → ℝ → E) (u0 : E) :
    IsAB1Solution α m f u0 (ab1Seq α m.t f u0) := by
  refine ⟨by rw [ab1Seq], fun k hk _ => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact ab1Seq_succ α m.t f u0 j

/-- The predictor–corrector solution, defined by recursion over the full history. -/
noncomputable def pcSeq (α : ℝ) (t : ℕ → ℝ) (f : E → ℝ → E) (u0 : E) : ℕ → E
  | 0 => u0
  | k + 1 =>
    u0 + ∑ i : Fin (k + 1), am2Weight α t (k + 1) i • f (pcSeq α t f u0 i) (t i) +
      am2Weight α t (k + 1) (k + 1) •
        f (u0 + ∑ i : Fin (k + 1), ab1Weight α t (k + 1) i • f (pcSeq α t f u0 i) (t i))
          (t (k + 1))

/-- `pcSeq` solves the predictor–corrector scheme. -/
theorem pcSeq_isPCSolution (α : ℝ) (m : Mesh T) (f : E → ℝ → E) (u0 : E) :
    IsPCSolution α m f u0 (pcSeq α m.t f u0) := by
  refine ⟨by rw [pcSeq], fun k hk _ => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pcSeq, am2Sum, pcPredictor, ab1Sum,
    ← Fin.sum_univ_eq_sum_range (fun i => am2Weight α m.t (j + 1) i • f (pcSeq α m.t f u0 i) (m.t i)),
    ← Fin.sum_univ_eq_sum_range (fun i => ab1Weight α m.t (j + 1) i • f (pcSeq α m.t f u0 i) (m.t i))]

end CaputoDiffEq
