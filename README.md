# CaputoDiffEqLean

A Lean 4 formalization of the theoretical results of the manuscript *Time-step selection
and derivative reconstruction for fractional Adams methods*. It uses Mathlib. The methods
are implemented in the Julia package
[CaputoDiffEq.jl](https://github.com/dgomezcastro/CaputoDiffEq.jl).

Every theorem, lemma and corollary of the manuscript is stated and proved in Lean, with no
`sorry` and no assumption beyond Lean's standard axioms. As in the manuscript, the results
that need the regularity of the exact solution assume it as the labelled hypothesis
(Sol_m), `SolutionRegularity m α T u` in Lean. Theorem 2.2, which the manuscript cites from
Brunner, Pedas and Vainikko and which gives (Sol_m), is recorded as an axiom that no proof
uses. The tables below give the status of each result.

## Building

Install Lean with [elan](https://github.com/leanprover/elan), then run

```sh
git clone https://github.com/dgomezcastro/CaputoDiffEqLean.git
cd CaputoDiffEqLean
lake exe cache get   # download precompiled Mathlib files
lake build
```

The project uses Lean v4.36.0 and Mathlib v4.36.0. The file `lake-manifest.json` pins the
exact Mathlib commit. The build succeeds without warnings.

To see whether a proved result depends on an unproved one, print its axioms. For example,

```lean
import CaputoDiffEq
#print axioms CaputoDiffEq.ab1_adaptive_terminates
```

lists only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and
Mathlib. The same holds for every theorem and lemma of the library. A result that used
Theorem 2.2 would also list `CaputoDiffEq.regularity`; none does.

## Setting

* The states lie in a real normed space `E`, which is complete wherever Bochner integrals
  appear. This covers `ℝ^d` with any norm, including the weighted norms used for pricing.
  Sections 2 and 6 assume, as the manuscript does, that `E` is finite-dimensional.
* `kernel α t = t^(α-1)/Γ(α)` is `K_α`, and `kernelInt α t = t^α/Γ(α+1)` is `K_{α+1}`.
* `Mesh T` is a mesh `0 = t₀ < ⋯ < t_N = T`. `gradedMesh` is `t_n = T (n/N)^r`, and
  `uniformMesh` is the case `r = 1`.
* `IsVolterraSolution α T f u0 u` says that `u` and `g(t) = f(u(t), t)` are continuous on
  `[0, T]` and `u(t) = u₀ + ∫₀ᵗ K_α(t - s) f(u(s), s) ds`, the integral form of the Caputo
  problem.
* `ab1Weight` and `am2Weight` are the AB1 and AM2 weights. `IsAB1Solution`,
  `IsAM2Solution` and `IsPCSolution` say that nodal values satisfy a scheme. `ab1Seq` and
  `pcSeq` construct the explicit AB1 and predictor–corrector solutions.
* `SolutionRegularity m α T u` is hypothesis (Sol_m): `u` is `C^m` on `(0, T]` and
  `‖u^{(j)}(t)‖ ≤ C t^{α-j}` for `1 ≤ j ≤ m`. `C1NearGraph T f u` says that `f` is `C¹` on an
  open set containing the graph of `u`.

## Status of the results

"Proved" means proved in Lean from its standard axioms. "Trusted" means a published
result taken as an axiom; no proof uses it.

### Section 2: the continuous problem

| Result | Lean name | Status |
| --- | --- | --- |
| Theorem 2.2 (regularity; Brunner, Pedas and Vainikko): `RegularityHyp m` gives (Sol_m) | `regularity` | Trusted |
| Lemma 2.3 (weighted derivative bound) | `weighted_derivative_bound` | Proved |
| Lemma 2.6 (initial asymptotics) | `initial_asymptotics` | Proved |

### Section 3: weights and consistency

| Result | Lean name | Status |
| --- | --- | --- |
| AB1 weights as kernel integrals, row sums | `ab1Weight_eq_integral`, `Mesh.sum_ab1Weight`, `Mesh.ab1Weight_nonneg` | Proved |
| AM2 weights (3.6), row sums, diagonal weight (3.7) | `Mesh.sum_am2Weight`, `Mesh.am2Weight_nonneg`, `Mesh.am2Right_diag` | Proved |
| Lemma 3.1 (AB1 consistency) | `ab1_consistency` | Proved |
| Lemma 3.4 (AM2 consistency) | `am2_consistency` | Proved |
| Inequality (3.11) (PC consistency) | `pc_consistency` | Proved |

### Section 5: stability

| Result | Lean name | Status |
| --- | --- | --- |
| Definition 5.1 (0-stability) | `ZeroStable` | Definition |
| Lemma 5.2 | `convergence_of_consistency` | Proved |
| Inequality (5.3) (exponentially weighted row sum) | `Mesh.sum_ab1Weight_exp_le` | Proved |
| Theorem 5.3, AB1 with `C_s = 4e^{ωT}`, and with `C_s = 1` when `L = 0` | `ab1_zeroStable`, `ab1_zeroStable_of_const` | Proved |
| Theorem 5.3, AM2 and PC | `am2_zeroStable`, `pc_zeroStable` | Proved |

### Section 6: convergence of derivatives

| Result | Lean name | Status |
| --- | --- | --- |
| Theorem 6.1 (AB1, uniform mesh) | `ab1_uniform_derivatives` | Proved |
| Remark 6.2 (error at the critical weight) | `ab1_constant_first_cell` | Proved, on every mesh |
| Corollary 6.3 (corrected reconstruction) | `ab1_uniform_corrected` | Proved |
| Corollary 6.4, bound on `E_τ` | `ab1_uniform_forcing_derivative` | Proved |
| Corollary 6.4 and Theorem 6.5, Hölder estimate from the bound on `E_h` | `holder_of_weighted_derivative` | Proved |
| Theorem 6.5 (AB1, nonuniform meshes) | `ab1_nonuniform_derivatives` | Proved |
| Theorem 6.7 (second differences on smooth meshes) | `ab1_smooth_mesh_second_differences` | Proved |
| Theorem 6.9 (AM2) | `am2_derivatives` | Proved |
| Theorem 6.10 (PC) | `pc_derivatives` | Proved |
| Theorem 6.10, second differences on smooth meshes | `pc_secondDiffBound_smooth` | Proved |

### Section 7: graded meshes

| Result | Lean name | Status |
| --- | --- | --- |
| Graded mesh step bounds used in Lemma 7.1 | `gradedMesh.h_zero`, `gradedMesh.h_le`, `gradedMesh.t_succ_le` | Proved |
| Lemma 7.1 (AB1, AM2, PC) | `graded_rates_ab1`, `graded_rates_am2`, `graded_rates_pc` | Proved |
| Corollary 7.2, `c_{α,σ} > 0` and the first PC error `c_{α,σ} h₀^{α+σ}` | `sharpnessConstant_pos`, `pc_first_step_error`, `pc_tpow_first_node_error` | Proved |
| Corollary 7.2, gradings below `r_*` lose the order `1 + α` | `pc_graded_not_full_order` | Proved |

### Section 8: adaptive schemes

| Result | Lean name | Status |
| --- | --- | --- |
| Lemma 8.1 (finite termination of adaptive AB1) | `ab1_adaptive_terminates` | Proved |
| Theorem 8.2, nodal error for Hölder forcing | `ab1_error_holder` | Proved |
| Theorem 8.2, bound (8.4) | `adaptive_ab1_error` | Proved |
| Corollary 8.4 (error bound for an AB1 trajectory) | `ab1_trajectory_error` | Proved |
| Lemma 8.5 (finite termination of the PC rule) | `pc_adaptive_terminates` | Proved |

### Appendices A and F

| Result | Lean name | Status |
| --- | --- | --- |
| Convergence of the Mittag-Leffler series, `E_α` nondecreasing on `[0, ∞)` | `summable_mittagLeffler`, `mittagLeffler_le_mittagLeffler` | Proved |
| Beta integral `K_a * K_b = K_{a+b}` | `integral_kernel_mul_kernel`, `integral_kernel_mul_rpow` | Proved |
| Lemma A.1 (fractional Grönwall) | `fractional_gronwall` | Proved |
| Lemma A.2 (discrete Grönwall with a split history) | `discrete_gronwall_split` | Proved |
| Theorem F.1, error bounds | `pc_error_bound` | Proved |
| Theorem F.1, the tests (F.2) give the tolerance | `pc_acceptance_tolerance`, `pc_acceptance_error` | Proved |
| Theorem F.1, finite acceptance | `pc_acceptance_terminates` | Proved |

Corollary 8.4 and Theorem F.1 share the argument of `volterra_defect_error`: a bound on
`|f(Û(s), s) - Ĝ(s)|` gives a bound on `‖Û - u‖_∞` through Lemma A.1.

## Differences from the manuscript

* **Regularity of the solution.** Lemmas 2.3 and 2.6 assume `C1NearGraph` and
  `SolutionRegularity 1`. Theorems 6.1, 6.5, 6.9 and 6.10 and Corollaries 6.3 and 6.4
  assume (Reg) and `SolutionRegularity 1`. Lemma 3.4 replaces `f ∈ C²` and (Sol_2) by the
  bounds on `g` and `g''` that its proof uses, and Theorem 8.2 assumes the Hölder bound on
  `g` that (Sol_1) gives. The axiom for Theorem 2.2 asks for `RegularityHyp m`: on an open
  set containing the graph of `u`, `f` is `C^m` with locally Lipschitz derivatives of
  order at most `m`. A smooth cut-off that equals one near the graph reduces this to the
  manuscript's hypotheses without changing `u`.
* **Limits as `h → 0`.** The statements of Section 6 use a sequence of meshes whose
  largest step tends to zero. An `L^∞` bound is written as a bound at every time inside
  the cells, where the interpolant is differentiable. The Hölder part of Theorem 6.7 is
  not stated.
* **Theorem 8.2.** The first assertion is stated at the nodes, for forcing that is
  Hölder of order `α`. The interpolation term of the bound for the interpolant is not
  formalized. Lemma 8.1 is proved for finite `ε` and `Δt_max`.
* **Corollary 8.4 and Theorem F.1.** The manuscript shows that the computable quantities
  `D_i` bound `|f(Û(s), s) - Ĝ(s)|` on each cell. In Lean this bound is a hypothesis,
  together with the continuity of `Û` and the integrability of `K_α(t - ·) Ĝ`. For finite
  acceptance, the bounds `d_k ≤ 2M h^α/Γ(2+α)` and
  `H_{k-1} ≤ 2 L_u M K_{α+1}(h/2) + L_t h/2` that (8.6) gives for a trial of length `h`
  are hypotheses.
* **Theorem 5.3.** For AM2 and PC, the statements assert a constant independent of the
  mesh, and the proofs give one through an induction over short intervals. The explicit
  constant `4e^{ωT}` under `ωh ≤ log 2` is not stated.
* **Lemma 7.1** is stated for scalar equations. It assumes that `g` is `C¹` on `(0, T]` for
  AB1 and `C²` for AM2 and PC; the manuscript now states this explicitly.
* **Hypotheses that the proofs do not use.** The statements keep the manuscript's
  hypotheses, but some are not needed: Lemma A.1 holds without `α < 1` and `u ≥ 0`; Lemma 8.5
  uses the bound on the forcing at the predictors but not the predictor formula; Theorem 6.1
  and Corollary 6.4 do not use that `Q` is bounded; and the second-difference bound of
  Theorem 6.7, the part formalized here, does not use (Sol_1).

## Files

| File | Contents |
| --- | --- |
| `CaputoDiffEq/Kernel.lean` | The kernels `K_α` and `K_{α+1}` and their integrals |
| `CaputoDiffEq/Mesh.lean` | Meshes and graded meshes |
| `CaputoDiffEq/Weights.lean` | AB1 and AM2 weights, row sums, inequality (5.3) |
| `CaputoDiffEq/Gronwall.lean` | Lemmas A.1 and A.2, the Mittag-Leffler function |
| `CaputoDiffEq/Schemes.lean` | AB1, AM2 and the predictor–corrector |
| `CaputoDiffEq/Stability.lean` | Definition 5.1, Lemma 5.2, Theorem 5.3 |
| `CaputoDiffEq/Consistency.lean` | Lemmas 3.1 and 3.4, inequality (3.11) |
| `CaputoDiffEq/Graded.lean` | Lemma 7.1, Corollary 7.2 |
| `CaputoDiffEq/Convergence.lean` | AB1 error bounds, Theorem 8.2 |
| `CaputoDiffEq/Defect.lean` | From a defect bound to an error bound |
| `CaputoDiffEq/Adaptive.lean` | Lemmas 8.1 and 8.5, Corollary 8.4 |
| `CaputoDiffEq/Acceptance.lean` | Theorem F.1 |
| `CaputoDiffEq/Regularity.lean` | Theorem 2.2, Lemmas 2.3 and 2.6 |
| `CaputoDiffEq/Derivatives.lean` | Section 6: definitions, Theorems 6.1, 6.5 and 6.7, Corollaries 6.3 and 6.4 |
| `CaputoDiffEq/DerivativesAM2PC.lean` | Theorems 6.9 and 6.10 |
