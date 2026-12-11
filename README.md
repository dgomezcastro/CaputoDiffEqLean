# CaputoDiffEqLean

A Lean 4 formalization of the theoretical results of the manuscript *Time-step selection
and derivative reconstruction for fractional Adams methods*. It uses Mathlib. The methods
are implemented in the Julia package
[CaputoDiffEq.jl](https://github.com/dgomezcastro/CaputoDiffEq.jl).

Every theorem, lemma and corollary of the manuscript is stated in Lean. Proofs that rest
on elementary estimates for the weights, discrete Grönwall arguments or explicit
calculations are complete. Some proofs need analysis that Mathlib does not yet provide,
such as the fractional Grönwall inequality, the regularity theory of weakly singular
Volterra equations and the discrete derivative estimates of Appendix B. Those results are
stated with `sorry`. Theorem 2.2, which the manuscript cites from Brunner, Pedas and
Vainikko, is trusted: it is an axiom in Lean. The tables below give the status of each
result.

## Building

Install Lean with [elan](https://github.com/leanprover/elan), then run

```sh
git clone https://github.com/dgomezcastro/CaputoDiffEqLean.git
cd CaputoDiffEqLean
lake exe cache get   # download precompiled Mathlib files
lake build
```

The project uses Lean v4.36.0 and Mathlib v4.36.0. The file `lake-manifest.json` pins the
exact Mathlib commit. The build succeeds and prints one `declaration uses 'sorry'`
warning for each of the 18 results that are stated but not yet proved.

To see whether a proved result depends on an unproved one, print its axioms. For example,

```lean
import CaputoDiffEq
#print axioms CaputoDiffEq.ab1_adaptive_terminates
```

lists only `propext`, `Classical.choice` and `Quot.sound`. If a result depends on an
unproved statement, the list also contains `sorryAx`. If it depends on Theorem 2.2, the
list contains `CaputoDiffEq.regularity`.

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

## Status of the results

"Proved" means proved in Lean without `sorry`. "Proved from A.1" means proved, but the
proof uses two stated results: Lemma A.1 and the monotonicity of the Mittag-Leffler
function (`mittagLeffler_le_mittagLeffler`). "Trusted" means a published result taken as
an axiom. "Stated" means stated with `sorry`.

### Section 2: the continuous problem

| Result | Lean name | Status |
| --- | --- | --- |
| Theorem 2.2 (regularity; Brunner, Pedas and Vainikko) | `regularity`, under `RegularityHyp` | Trusted |
| Lemma 2.3 (weighted derivative bound) | `weighted_derivative_bound` | Stated |
| Lemma 2.6 (initial asymptotics) | `initial_asymptotics` | Stated |

### Section 3: weights and consistency

| Result | Lean name | Status |
| --- | --- | --- |
| AB1 weights as kernel integrals, row sums | `ab1Weight_eq_integral`, `Mesh.sum_ab1Weight`, `Mesh.ab1Weight_nonneg` | Proved |
| AM2 weights (3.6), row sums, diagonal weight (3.7) | `Mesh.sum_am2Weight`, `Mesh.am2Weight_nonneg`, `Mesh.am2Right_diag` | Proved |
| Lemma 3.1 (AB1 consistency) | `ab1_consistency` | Proved |
| Lemma 3.4 (AM2 consistency) | `am2_consistency` | Stated |
| Inequality (3.11) (PC consistency) | `pc_consistency` | Proved |

### Section 5: stability

| Result | Lean name | Status |
| --- | --- | --- |
| Definition 5.1 (0-stability) | `ZeroStable` | Definition |
| Lemma 5.2 | `convergence_of_consistency` | Proved |
| Inequality (5.3) (exponentially weighted row sum) | `Mesh.sum_ab1Weight_exp_le` | Proved |
| Theorem 5.3, AB1 with `C_s = 4e^{ωT}`, and with `C_s = 1` when `L = 0` | `ab1_zeroStable`, `ab1_zeroStable_of_const` | Proved |
| Theorem 5.3, AM2 and PC | `am2_zeroStable`, `pc_zeroStable` | Stated |

### Section 6: convergence of derivatives

| Result | Lean name | Status |
| --- | --- | --- |
| Theorem 6.1 (AB1, uniform mesh) | `ab1_uniform_derivatives` | Stated |
| Remark 6.2 (error at the critical weight) | `ab1_constant_first_cell` | Proved, on every mesh |
| Corollary 6.3 (corrected reconstruction) | `ab1_uniform_corrected` | Stated |
| Corollary 6.4, bound on `E_τ` | `ab1_uniform_forcing_derivative` | Stated |
| Corollary 6.4 and Theorem 6.5, Hölder estimate from the bound on `E_h` | `holder_of_weighted_derivative` | Proved |
| Theorem 6.5 (AB1, nonuniform meshes) | `ab1_nonuniform_derivatives` | Stated |
| Theorem 6.7 (second differences on smooth meshes) | `ab1_smooth_mesh_second_differences` | Stated |
| Theorem 6.9 (AM2) | `am2_derivatives` | Stated |
| Theorem 6.10 (PC) | `pc_derivatives` | Stated |

### Section 7: graded meshes

| Result | Lean name | Status |
| --- | --- | --- |
| Graded mesh step bounds used in Lemma 7.1 | `gradedMesh.h_zero`, `gradedMesh.h_le`, `gradedMesh.t_succ_le` | Proved |
| Lemma 7.1 (AB1, AM2, PC) | `graded_rates_ab1`, `graded_rates_am2`, `graded_rates_pc` | Stated |
| Corollary 7.2, `c_{α,σ} > 0` and the first PC error `c_{α,σ} h₀^{α+σ}` | `sharpnessConstant_pos`, `pc_first_step_error`, `pc_tpow_first_node_error` | Proved |
| Corollary 7.2, gradings below `r_*` lose the order `1 + α` | `pc_graded_not_full_order` | Proved |

### Section 8: adaptive schemes

| Result | Lean name | Status |
| --- | --- | --- |
| Lemma 8.1 (finite termination of adaptive AB1) | `ab1_adaptive_terminates` | Proved |
| Theorem 8.2, nodal error for Hölder forcing | `ab1_error_holder` | Proved |
| Theorem 8.2, bound (8.4) | `adaptive_ab1_error` | Proved |
| Corollary 8.4 (error bound for an AB1 trajectory) | `ab1_trajectory_error` | Proved from A.1 |
| Lemma 8.5 (finite termination of the PC rule) | `pc_adaptive_terminates` | Stated |

### Appendices A and F

| Result | Lean name | Status |
| --- | --- | --- |
| Lemma A.1 (fractional Grönwall) | `fractional_gronwall` | Stated |
| Lemma A.2 (discrete Grönwall with a split history) | `discrete_gronwall_split` | Proved |
| Theorem F.1, error bounds | `pc_error_bound` | Proved from A.1 |
| Theorem F.1, the tests (F.2) give the tolerance | `pc_acceptance_tolerance`, `pc_acceptance_error` | Proved; the second from A.1 |
| Theorem F.1, finite acceptance | `pc_acceptance_terminates` | Proved |

Corollary 8.4 and Theorem F.1 share the argument of `volterra_defect_error`: a bound on
`|f(Û(s), s) - Ĝ(s)|` gives a bound on `‖Û - u‖_∞` through Lemma A.1. This lemma is proved
from Lemma A.1 and `mittagLeffler_le_mittagLeffler`.

## Differences from the manuscript

* **Hypotheses of Theorem 2.2.** `RegularityHyp m` asks that, on an open set containing
  the graph of `u`, `f` be `C^m` with locally Lipschitz derivatives of order at most `m`.
  A smooth cut-off that equals one near the graph reduces this to the manuscript's
  hypotheses without changing `u`. Lemmas 2.3 and 2.6 assume `RegularityHyp 1`, the
  hypotheses of Theorem 2.2 with `m = 1`. Lemma 3.4 replaces the hypotheses of Theorem 2.2
  by the bounds on `g` and `g''` that its proof uses.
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
  mesh. The explicit constant `4e^{ωT}` under `ωh ≤ log 2` is not stated.
* **Lemma 7.1** is stated for scalar equations. It assumes that `g` is `C¹` on `(0, T]` for
  AB1 and `C²` for AM2 and PC; the manuscript now states this explicitly.

## What the remaining proofs need

* **Mittag-Leffler function and Lemma A.1.** Mathlib has no Mittag-Leffler function, and
  its Beta integral is stated for complex arguments. The monotonicity of `E_α` needs the
  convergence of its series, which follows from the growth of `Γ`. Lemma A.1 follows by
  iterating the inequality, with the Beta integral `K_α * K_{kα+1} = K_{(k+1)α+1}` at each
  step. These two results complete Corollary 8.4 and the error bounds of Theorem F.1.
* **Lemmas 2.3 and 2.6.** Their proofs differentiate `u(t) = u₀ + ∫₀ᵗ K_α(t - s) g(s) ds`
  after splitting the integral at `σ = (1 - θ)t`, as in (2.3), and use Theorem 2.2 for the
  a priori bound on `u'`.
* **Lemma 3.4 and Theorem 5.3 for AM2 and PC.** No new theory is needed. The AM2 sum is
  the integral of the piecewise linear interpolant, whose error on a cell is at most
  `h²‖g''‖/8`. Stability uses the exponential weight when `ωh ≤ log 2`, and otherwise an
  induction over a fixed partition of `[0, T]`.
* **Lemma 7.1.** A Hölder bound for `g`, interpolation errors on graded cells, a Beta
  integral and stability.
* **Section 6.** Discrete Volterra equations for the slopes, bounds in exponentially
  weighted norms and a comparison with `u'`, following Appendix B. This is the largest
  part.
* **Lemma 8.5.** A contradiction argument: an infinite run has steps tending to zero, so
  the divided differences become small and the proposed steps have a positive lower
  bound.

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
| `CaputoDiffEq/Derivatives.lean` | Section 6 |
