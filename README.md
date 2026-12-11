# CaputoDiffEqLean

A Lean 4 formalization of the theoretical results of the manuscript *Time-step selection
and derivative reconstruction for fractional Adams methods*. It uses Mathlib. The methods
are implemented in the Julia package
[CaputoDiffEq.jl](https://github.com/dgomezcastro/CaputoDiffEq.jl).

Every theorem, lemma, corollary and remark of the manuscript, except the cited Theorem 2.2,
is stated and proved in Lean, with no `sorry` and no assumption beyond Lean's standard
axioms. So are the existence argument of Section 2, the examples of Section 5 and the sharpness examples of Corollary 6.2, and the
arguments of the appendices: the analytic parts of Appendices C, D and E, and the computable
error bounds and the acceptance rule of Appendix F. The appendices also report computations
done outside Lean, such as Padé approximants, interval-arithmetic bounds and measured errors.
These are not formalized; where an argument uses one of their results, that result is a
hypothesis of the Lean statement.

As in the manuscript, the results that need the regularity of the exact solution assume it
as the labelled hypothesis (Sol_m), `SolutionRegularity m α T u` in Lean. Theorem 2.2, which
the manuscript cites from Brunner, Pedas and Vainikko and which gives (Sol_m), is not
formalized. The tables below give the status of each result.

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
Mathlib. The same holds for every theorem and lemma of the library, which declares no
axioms of its own.

## Setting

* The states lie in a real normed space `E`, which is complete wherever Bochner integrals
  appear. This covers `ℝ^d` with any norm, including the weighted norms used for pricing.
  Sections 2 and 5 assume, as the manuscript does, that `E` is finite-dimensional.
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
* `RiccatiReference.caputoDeriv α w t = ∫₀ᵗ K_{1-α}(t - s) w'(s) ds` is the Caputo
  derivative. It is used for functions in the class `RiccatiReference.CaputoRegular T`:
  continuous on `[0, T]`, `C¹` on `(0, T]`, with `w'` integrable on `[0, T]`.
* Declarations of the files on the appendices live in sub-namespaces named after the file,
  such as `CaputoDiffEq.ComputableBounds`; the tables give their names relative to
  `CaputoDiffEq`.

## Status of the results

"Proved" means proved in Lean from its standard axioms.

### Section 2: the continuous problem

| Result | Lean name | Status |
| --- | --- | --- |
| Local existence (Section 2.1): a unique solution near `u₀` for small times | `ExistenceAndRemarks.local_existence` | Proved |
| Section 2.1: `‖u(t) - u₀‖ ≤ M K_{α+1}(t)`, and a unique solution on `[0, T']` when `M K_{α+1}(T') < dist(u₀, ∂Q)` | `ExistenceAndRemarks.norm_sub_le_of_solution`, `ExistenceAndRemarks.existsUnique_solution`, `ExistenceAndRemarks.existsUnique_solution_of_closedBall_subset` | Proved |
| Remark 2.1 (AB1 and PC states stay in `Q`) | `ExistenceAndRemarks.ab1Seq_mem`, `ExistenceAndRemarks.pcSeq_mem` | Proved |
| Theorem 2.2 (regularity; Brunner, Pedas and Vainikko) | — | Cited, not formalized; results assume its conclusion, `SolutionRegularity` |
| Lemma 2.3 (weighted derivative bound) | `weighted_derivative_bound` | Proved |
| Remark 2.4: `u` is absolutely continuous, and `u''` and `g''` can grow like `t^{α-2}` | `ExistenceAndRemarks.absolutelyContinuousOnInterval_of_solutionRegularity`, `ExistenceAndRemarks.not_integrableOn_pairSolution_fst_deriv_deriv`, `ExistenceAndRemarks.not_integrableOn_pairForcing_snd_deriv_deriv` | Proved |
| Remark 2.5: `t^β u'(t) → 0` for each `β > 1 - α` | `ExistenceAndRemarks.tendsto_rpow_smul_deriv_of_solutionRegularity` | Proved |
| Bound (2.6) on the second derivative, and the bound on `M₂` it gives | `SecondDerivativeBound.second_derivative_estimate`, `SecondDerivativeBound.second_derivative_bound` | Proved |
| Lemma 2.6 (initial asymptotics) | `initial_asymptotics` | Proved |

### Section 3: weights and consistency

| Result | Lean name | Status |
| --- | --- | --- |
| AB1 weights as kernel integrals, row sums | `ab1Weight_eq_integral`, `Mesh.sum_ab1Weight`, `Mesh.ab1Weight_nonneg` | Proved |
| AM2 weights (3.6), row sums, diagonal weight (3.7) | `Mesh.sum_am2Weight`, `Mesh.am2Weight_nonneg`, `Mesh.am2Right_diag` | Proved |
| Lemma 3.1 (AB1 consistency) | `ab1_consistency` | Proved |
| Remark 3.2: residual bounds for Hölder forcing and for weighted derivative bounds, (3.4) and (3.5) | `SchemeRemarks.ab1_consistency_holder_max`, `SchemeRemarks.ab1_consistency_weighted_max`, `SchemeRemarks.ab1_consistency_holder_first_cell`, `SchemeRemarks.holderSeminorm_le_of_weighted_deriv` | Proved |
| Remark 3.3 (solvability of the AM2 step) and its singular example | `SchemeRemarks.am2_step_unique`, `SchemeRemarks.am2_step_exists`, `SchemeRemarks.am2_first_step_singular` | Proved |
| Lemma 3.4 (AM2 consistency) under `f ∈ C²` and (Sol_2) | `SchemeRemarks.am2_consistency_of_solutionRegularity`, `SchemeRemarks.am2_consistency_holder_of_solutionRegularity` | Proved |
| Lemma 3.4 from bounds on `g` and `g''` | `am2_consistency` | Proved |
| Inequality (3.11) (PC consistency) | `pc_consistency` | Proved |

### Section 4: stability

| Result | Lean name | Status |
| --- | --- | --- |
| Definition 4.1 (0-stability) | `ZeroStable` | Definition |
| Lemma 4.2 | `convergence_of_consistency` | Proved |
| Inequality (4.3) (exponentially weighted row sum) | `Mesh.sum_ab1Weight_exp_le` | Proved |
| Theorem 4.3, AB1 with `C_s = 4e^{ωT}`, and with `C_s = 1` when `L = 0` | `ab1_zeroStable`, `ab1_zeroStable_of_const` | Proved |
| Theorem 4.3, AM2 and PC | `am2_zeroStable`, `pc_zeroStable` | Proved |
| Inequality (4.4) (exponentially weighted AM2 row sum) | `StabilityConstants.sum_am2Weight_exp_le` | Proved |
| Theorem 4.3, AM2 and PC with `C_s = 4e^{ωT}` when `ωh ≤ log 2` | `StabilityConstants.am2_zeroStable_exp`, `StabilityConstants.pc_zeroStable_exp` | Proved; the proof gives `2e^{ωT}` and `(8/3)e^{ωT}` (`StabilityConstants.am2_zeroStable_two_exp`, `StabilityConstants.pc_zeroStable_eight_thirds_exp`) |
| Theorem 4.3, AM2 and PC with `C_s = 1` when `L = 0` | `StabilityConstants.am2_zeroStable_of_const`, `StabilityConstants.pc_zeroStable_of_const` | Proved |
| Remark 4.4 (localisation on refining prescribed meshes): nodal convergence of AB1, PC and its predictors, and a locally unique AM2 solution near the exact values | `Localisation.ab1_convergence`, `Localisation.pc_convergence`, `Localisation.am2_convergence` | Proved, with a Lipschitz cut-off |

### Section 5: convergence of derivatives

| Result | Lean name | Status |
| --- | --- | --- |
| Theorem 5.1 (AB1, uniform mesh) | `ab1_uniform_derivatives` | Proved |
| Remark 5.2 (error at the critical weight) | `ab1_constant_first_cell` | Proved, on every mesh |
| Corollary 5.3 (corrected reconstruction) | `ab1_uniform_corrected` | Proved |
| Corollary 5.4, bound on `E_τ` | `ab1_uniform_forcing_derivative` | Proved |
| Corollary 5.4 and Theorem 5.5, Hölder estimate from the bound on `E_h` | `holder_of_weighted_derivative` | Proved |
| Theorem 5.5 (AB1, nonuniform meshes) | `ab1_nonuniform_derivatives` | Proved |
| Theorem 5.7 (second differences on smooth meshes) | `ab1_smooth_mesh_second_differences` | Proved |
| Theorem 5.7, Hölder estimate on the preceding cell | `SmoothMeshHolder.ab1_smooth_mesh_holder` | Proved |
| Theorem 5.9 (AM2) | `am2_derivatives` | Proved |
| Theorem 5.10 (PC) | `pc_derivatives` | Proved |
| Theorem 5.10, second differences on smooth meshes | `pc_secondDiffBound_smooth` | Proved |

### Section 5: examples and remarks proved in Appendix B

| Result | Lean name | Status |
| --- | --- | --- |
| Corollary 5.4, example `f(u, t) = u`, `u₀ = 1`: `E_τ ≥ 1/Γ(α)` | `CounterexamplesAB1.forcing_derivative_first_cell`, `CounterexamplesAB1.uniform_forcing_derivative_bound_ge` | Proved, on every mesh |
| Remark 5.6 (abrupt decrease of the step) | `CounterexamplesAB1.abrupt_decrease_slope_ge`, `CounterexamplesAB1.abrupt_decrease` | Proved |
| Remark 5.6: condition (5.6) cannot be dropped from Theorem 5.5 | `CounterexamplesAB1.step_condition_needed` | Proved |
| Remark 5.8 (a single step increase) | `CounterexamplesAB1.single_increase_slopes`, `CounterexamplesAB1.single_increase_unbounded` | Proved |
| AM2 two-step example (after Theorem 5.9) | `CounterexamplesAM2PC.am2_two_step_example`, `CounterexamplesAM2PC.am2_secondDiffBound_fails` | Proved |
| Remark 5.11 (repeated step reductions for PC) | `CounterexamplesAM2PC.pc_step_reductions`, `CounterexamplesAM2PC.pc_step_reductions_not_derivativeConvergence` | Proved |

### Section 6: graded meshes

| Result | Lean name | Status |
| --- | --- | --- |
| Graded mesh step bounds used in Lemma 6.1 | `gradedMesh.h_zero`, `gradedMesh.h_le`, `gradedMesh.t_succ_le` | Proved |
| Lemma 6.1 (AB1, AM2, PC), for systems | `GradedSystems.graded_rates_ab1_system`, `GradedSystems.graded_rates_am2_system`, `GradedSystems.graded_rates_pc_system` | Proved |
| Lemma 6.1 for scalar equations | `graded_rates_ab1`, `graded_rates_am2`, `graded_rates_pc` | Proved; special cases of the above |
| Corollary 6.2, `c_{α,σ} > 0` and the first PC error `c_{α,σ} h₀^{α+σ}` | `sharpnessConstant_pos`, `pc_first_step_error`, `pc_tpow_first_node_error` | Proved |
| Corollary 6.2, gradings below `r_*` lose the order `1 + α` | `pc_graded_not_full_order` | Proved |
| Corollary 6.2, relaxation `ᶜDᵅu = 1 - u`: the solution `1 - E_α(-t^α)`, expansion (6.3) and its positive leading coefficient | `RelaxationExample.solution_isVolterraSolution`, `RelaxationExample.first_pc_error`, `RelaxationExample.leading_coeff_pos` | Proved |
| Corollary 6.2, relaxation is in the class of Lemma 6.1 with `σ = α` and needs `r ≥ (1+α)/(2α)` | `RelaxationExample.forcing_regularity`, `RelaxationExample.graded_full_order_iff` | Proved |

### Section 7: adaptive schemes

| Result | Lean name | Status |
| --- | --- | --- |
| Lemma 7.1 (finite termination of adaptive AB1), with `ε` and `Δt_max` possibly infinite | `AdaptiveGeneral.ab1_adaptive_terminates_of_caps`, `AdaptiveGeneral.ab1_adaptive_terminates_of_C1` | Proved |
| Lemma 7.1 for finite `ε` and `Δt_max` | `ab1_adaptive_terminates` | Proved |
| Theorem 7.2 with `f` of class `C¹` near the compact set `D` | `AdaptiveGeneral.ab1_error_of_C1`, `AdaptiveGeneral.adaptive_ab1_error_of_C1`, `AdaptiveGeneral.adaptive_ab1_interpolant_error_of_solutionRegularity_of_C1` | Proved |
| Theorem 7.2, bound (7.4) on meshes generated by Algorithm 1 | `AdaptiveGeneral.adaptive_ab1_run_error_of_C1` | Proved |
| Theorem 7.2, nodal error for Hölder forcing | `ab1_error_holder` | Proved |
| Theorem 7.2, bound (7.4) | `adaptive_ab1_error` | Proved |
| Theorem 7.2, first assertion: nodal and interpolant errors at most `C(T) h^α` | `AdaptiveInterpolant.ab1_nodal_error`, `AdaptiveInterpolant.ab1_interpolant_error`, `AdaptiveInterpolant.ab1_interpolant_error_exists` | Proved |
| Theorem 7.2, bound (7.4) for the interpolant, with the term `[u]_{C^α} h^α` | `AdaptiveInterpolant.adaptive_ab1_interpolant_error_of_solutionRegularity` | Proved |
| Corollary 7.4 (error bound for an AB1 trajectory) | `ComputableBounds.ab1_trajectory_error_computable` | Proved |
| Corollary 7.4 from a bound on `\|f(Û(s), s) - Ĝ(s)\|` | `ab1_trajectory_error` | Proved |
| Identity (7.5) for the nodal discrepancy `d_k` | `ComputableBounds.pc_nodal_discrepancy` | Proved |
| Lemma 7.5 (finite termination of the PC rule), with `ε` and `Δt_max` possibly infinite | `AdaptiveGeneral.pc_adaptive_terminates_of_caps`, `AdaptiveGeneral.pc_adaptive_terminates_of_C1` | Proved |
| Lemma 7.5 for finite `ε` and `Δt_max` | `pc_adaptive_terminates` | Proved |
| Remark 7.3 (a zero indicator can miss the forcing) | `AdaptiveGeneral.ab1_zero_indicator`, `AdaptiveGeneral.ab1_zero_indicator_not_tendsto`, `AdaptiveGeneral.reliability_of_holder` | Proved |
| Remark 7.6 (choice of the maximum step) | `AdaptiveGeneral.pc_zero_indicator`, `AdaptiveGeneral.ab1_refining_of_eps`, `AdaptiveGeneral.pc_refining_of_eps`, `AdaptiveGeneral.pc_run_nodal_convergence` | Proved |

### Appendices A and F

| Result | Lean name | Status |
| --- | --- | --- |
| Convergence of the Mittag-Leffler series, `E_α` nondecreasing on `[0, ∞)` | `summable_mittagLeffler`, `mittagLeffler_le_mittagLeffler` | Proved |
| Beta integral `K_a * K_b = K_{a+b}` | `integral_kernel_mul_kernel`, `integral_kernel_mul_rpow` | Proved |
| Lemma A.1 (fractional Grönwall) | `fractional_gronwall` | Proved |
| Lemma A.2 (discrete Grönwall with a split history) | `discrete_gronwall_split` | Proved |
| Theorem F.1, error bounds | `ComputableBounds.pc_error_bound_computable` | Proved |
| Theorem F.1, error bounds from a bound on `\|f(Û(s), s) - Ĝ(s)\|` | `pc_error_bound` | Proved |
| Theorem F.1, the tests (F.2) give the tolerance | `ComputableBounds.pc_acceptance_error_computable`, `pc_acceptance_tolerance` | Proved |
| Theorem F.1, finite acceptance: the rule, with trials recomputed from the last accepted node, reaches `T`, and its errors are at most `tol` | `AcceptanceTrials.run_reaches_T`, `AcceptanceTrials.pc_acceptance_rule` | Proved |
| Theorem F.1, finite acceptance from bounds on each trial | `pc_acceptance_terminates` | Proved |
| Appendix F, verification of computed trajectories | `ComputableBounds.pc_error_bound_of_data` | Proved |

Corollary 7.4 and Theorem F.1 share the argument of `volterra_defect_error`: a bound on
`|f(Û(s), s) - Ĝ(s)|` gives a bound on `‖Û - u‖_∞` through Lemma A.1. The file
`ComputableBounds.lean` derives that bound from the computable quantities `D_i` of the
manuscript and proves the continuity of `Û` and the integrability of `K_α(t - ·) Ĝ`.

### Appendix C: the European Riccati reference

| Result | Lean name | Status |
| --- | --- | --- |
| The Taylor series with the recursion for `d_k` solves (1.2) when it converges absolutely, and every solution equals it | `SeriesSolutions.european_series_isVolterraSolution`, `SeriesSolutions.isEuropeanCoeff_of_isVolterraSolution`, `SeriesSolutions.european_solution_eq_series` | Proved, for every `α` |
| `\|d_k\| ≤ (4σ)^k`, local convergence | `SeriesSolutions.european_coeff_bound`, `SeriesSolutions.european_series_local` | Proved |
| Extremum principle for the Caputo derivative (Luchko) | `RiccatiReference.caputoDeriv_nonneg_of_isMaxOn` | Proved |
| A solution of (1.2) satisfying (Sol_1) satisfies the Caputo equation at every `t ∈ (0, T]` | `RiccatiReference.caputoDeriv_eq_of_isVolterraSolution` | Proved |
| Bound on the solution, `\|u\| < 1` | `RiccatiReference.norm_lt_one_of_caputo_riccati` | Proved |
| Inequality (C.1) | `RiccatiReference.re_conj_sub_mul_riccati_sub_le` | Proved |
| Comparison estimate `‖u - w‖_∞ ≤ ‖ᶜDᵅ w - f(w)‖_∞/μ` | `RiccatiReference.norm_sub_le_of_caputo_riccati` | Proved |
| Existence and uniqueness of the solution on `[0, 20]`, by a smooth cut-off equal to one on the unit disk | `RiccatiExistence.existsUnique_riccati_solution` | Proved; assumes (Sol_1) for the solution of the cut-off equation |
| Error of the reference, `\|u(t) - R(t^{3/4})\| < 4.5 × 10⁻¹⁸` on `[0, 20]`, for the solution shown to exist | `RiccatiExistence.roughHeston_reference_error_of_diskCutoff` | Proved; the three interval-arithmetic bounds and (Sol_1) for the cut-off solution are hypotheses |
| Error of the reference for a given solution | `RiccatiReference.riccati_reference_error`, `RiccatiReference.roughHeston_reference_error_of_comparisonPoly` | Proved; the three interval-arithmetic bounds are hypotheses |

### Appendix D: the geometric Asian series

| Result | Lean name | Status |
| --- | --- | --- |
| The series with recursion (D.1) solves the Volterra form of (10.3) when it converges absolutely, and every solution equals it | `SeriesSolutions.asian_series_isVolterraSolution`, `SeriesSolutions.isAsianCoeff_of_isVolterraSolution`, `SeriesSolutions.asian_solution_eq_series` | Proved |
| Local convergence | `SeriesSolutions.asian_coeff_bound`, `SeriesSolutions.asian_series_local` | Proved |
| The expansion starts at order `t^{7/4}` | `SeriesSolutions.asian_coeff_leading`, `SeriesSolutions.asian_series_norm_le`, `SeriesSolutions.asian_forcing_norm_le` | Proved |

### Appendix E: weak-Markovian approximation

| Result | Lean name | Status |
| --- | --- | --- |
| Factor equations: the Volterra equation with kernel `K_α^{(M)}` is equivalent to the factor system | `Multifactor.volterra_expSumKernel_iff_factors` | Proved |
| Kernel replacement error, `max \|u^{(M)} - u\| ≤ E_α(L T^α) B_M ‖K_α - K_α^{(M)}‖_{L¹(0,T)}` | `Multifactor.kernel_replacement_error_sSup`, `Multifactor.factor_solution_error` | Proved, for every integrable kernel |
| Uniform convergence of the factor solutions | `Multifactor.factor_solutions_tendstoUniformlyOn` | Proved |

## Differences from the manuscript

* **Regularity of the solution.** Lemmas 2.3 and 2.6 assume `C1NearGraph` and
  `SolutionRegularity 1`. Theorems 5.1, 5.5, 5.9 and 5.10 and Corollaries 5.3 and 5.4
  assume (Reg) and `SolutionRegularity 1`. Lemma 3.4 and bound (2.6) assume `C2NearGraph`,
  that `f` is `C²` on an open set containing the graph of `u`, and (Sol_2). Theorem 7.2
  assumes (Sol_1) and that `f` is `C¹` on `O × [0, T]` for an open set `O` containing the
  compact set `D`; this gives the bound on `f` and (Lip_{u,t}) on `D × [0, T]`
  (`AdaptiveGeneral.C1OnCylinder.exists_lipschitz`).
* **Limits as `h → 0`.** The statements of Section 5 use a sequence of meshes whose
  largest step tends to zero. An `L^∞` bound is written as a bound at every time inside
  the cells, where the interpolant is differentiable.
* **Finite acceptance in Theorem F.1** assumes (7.6) at every trial and also
  `|f(u₀, 0)| ≤ M` at the initial node, which is not a trial; the manuscript now states this.
* **Computations in Appendices C, D and E.** The Padé approximants, the Chebyshev
  interpolant `w`, the interval-arithmetic bounds, the choice of rates and weights for the
  factor kernels and the measured errors are not formalized. The error bound of Appendix C
  assumes the three interval-arithmetic bounds on `w`, and (Sol_1) for the solution of the
  cut-off equation, which Theorem 2.2 provides. It proves that the solution exists on
  `[0, 20]`, and that `|a| + Re b + c < 0` and `μ = 0.9979` for the benchmark parameters.
* **Convergence of the series.** The local convergence claimed in Appendix D is proved by
  bounding the coefficients with Catalan numbers, `|c_n| ≤ (4σ)^n`, instead of the
  contraction argument sketched there. The same bound gives the local convergence of the
  series of Appendix C. Convergence of that series at `T = 0.1` and `T = 1`, where the
  manuscript evaluates its Taylor polynomial, is not proved.
* **Remark 5.8.** The expansion `V_k - V_{k-1} = -F(τ)/2 + O(τ)` is replaced by the explicit
  lower bound `CounterexamplesAB1.single_increase_secondDiff_ge`, which is what the conclusion
  uses.
* **Lemma 6.1** assumes that `g` is `C¹` on `(0, T]` for AB1 and `C²` for AM2 and PC; the
  manuscript now states this explicitly.
* **Hypotheses that the proofs do not use.** The statements keep the manuscript's
  hypotheses, but some are not needed: Lemma A.1 holds without `α < 1` and `u ≥ 0`; Lemma 7.5
  uses the bound on the forcing at the predictors but not the predictor formula; and
  Theorem 5.1 and Corollary 5.4 do not use that `Q` is bounded. The error bounds of
  Theorem F.1 hold for any nodal values `U_i`, not only for PC values. The bound of
  Appendix E holds for any integrable kernel, with no condition on the signs of the weights
  and rates. The AM2 two-step example holds on every mesh whose first two steps are `ℓ²`
  and `ℓ`, whether or not the later steps are nondecreasing. For the predictor–corrector,
  Lemma 6.1 does not need the predictors computed from the exact values to lie in `D`.
  Theorem 7.2 needs `f` only of class `C¹`, not `C²`, and bound (7.4) does not use (Sol_1).

## Files

| File | Contents |
| --- | --- |
| `CaputoDiffEq/Kernel.lean` | The kernels `K_α` and `K_{α+1}` and their integrals |
| `CaputoDiffEq/Mesh.lean` | Meshes and graded meshes |
| `CaputoDiffEq/Weights.lean` | AB1 and AM2 weights, row sums, inequality (4.3) |
| `CaputoDiffEq/Gronwall.lean` | Lemmas A.1 and A.2, the Mittag-Leffler function |
| `CaputoDiffEq/Schemes.lean` | AB1, AM2 and the predictor–corrector |
| `CaputoDiffEq/Stability.lean` | Definition 4.1, Lemma 4.2, Theorem 4.3 |
| `CaputoDiffEq/Consistency.lean` | Lemmas 3.1 and 3.4, inequality (3.11) |
| `CaputoDiffEq/Graded.lean` | Lemma 6.1, Corollary 6.2 |
| `CaputoDiffEq/Convergence.lean` | AB1 error bounds, Theorem 7.2 |
| `CaputoDiffEq/Defect.lean` | From a defect bound to an error bound |
| `CaputoDiffEq/Adaptive.lean` | Lemmas 7.1 and 7.5, Corollary 7.4 |
| `CaputoDiffEq/Acceptance.lean` | Theorem F.1 |
| `CaputoDiffEq/Regularity.lean` | Theorem 2.2, Lemmas 2.3 and 2.6 |
| `CaputoDiffEq/Derivatives.lean` | Section 5: definitions, Theorems 5.1, 5.5 and 5.7, Corollaries 5.3 and 5.4 |
| `CaputoDiffEq/DerivativesAM2PC.lean` | Theorems 5.9 and 5.10 |
| `CaputoDiffEq/StabilityConstants.lean` | Theorem 4.3: the explicit constants for AM2 and PC, inequality (4.4) |
| `CaputoDiffEq/SmoothMeshHolder.lean` | Theorem 5.7: the Hölder estimate |
| `CaputoDiffEq/AdaptiveInterpolant.lean` | Theorem 7.2: the bounds for the interpolant |
| `CaputoDiffEq/RelaxationExample.lean` | Corollary 6.2: the relaxation example |
| `CaputoDiffEq/SecondDerivativeBound.lean` | Bound (2.6) on the second derivative |
| `CaputoDiffEq/GradedSystems.lean` | Lemma 6.1 for systems |
| `CaputoDiffEq/Localisation.lean` | Remark 4.4: localisation on refining prescribed meshes |
| `CaputoDiffEq/ExistenceAndRemarks.lean` | Existence and uniqueness of solutions, Remarks 2.1, 2.4 and 2.5 |
| `CaputoDiffEq/AcceptanceTrials.lean` | Theorem F.1: the acceptance rule with its trial steps |
| `CaputoDiffEq/SchemeRemarks.lean` | Remarks 3.2 and 3.3, Lemma 3.4 under its stated hypotheses |
| `CaputoDiffEq/AdaptiveGeneral.lean` | Lemmas 7.1 and 7.5 with infinite caps, Theorem 7.2 for `C¹` forcing, Remarks 7.3 and 7.6 |
| `CaputoDiffEq/CounterexamplesAB1.lean` | Remarks 5.6 and 5.8, the example in Corollary 5.4 |
| `CaputoDiffEq/CounterexamplesAM2PC.lean` | The AM2 two-step example, Remark 5.11 |
| `CaputoDiffEq/ComputableBounds.lean` | Corollary 7.4 and Theorem F.1 with the computable quantities `D_i` |
| `CaputoDiffEq/RiccatiReference.lean` | Appendix C: the Caputo derivative, the extremum principle and the error bound |
| `CaputoDiffEq/RiccatiExistence.lean` | Appendix C: existence of the Riccati solution on `[0, 20]` |
| `CaputoDiffEq/SeriesSolutions.lean` | Appendices C and D: the series solutions |
| `CaputoDiffEq/Multifactor.lean` | Appendix E: factor equations and the kernel replacement error |
