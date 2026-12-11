import CaputoDiffEq.Consistency

/-!
# Regularity of the solution (Section 2)

* `RegularityHyp` is the hypothesis of Theorem 2.2 near the graph of `u`.
* `regularity` is Theorem 2.2, which the manuscript cites from Brunner, Pedas and
  Vainikko. It is an axiom: we trust the published result and do not prove it.
* `weighted_derivative_bound` is the final estimate of Lemma 2.3:
  `|u'(t)| ≤ C_θ K_α(t)`. Stated only.
* `initial_asymptotics` is Lemma 2.6: `u'(t)/K_α(t) → f(u₀, 0)` and
  `t^{1-α} g'(t) → ∂f/∂u(u₀, 0) f(u₀, 0) / Γ(α)` as `t → 0⁺`. Stated only.

The states lie in a finite-dimensional space, as in the manuscript.
-/

open Real Set Filter Topology Metric

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The hypotheses of Theorem 2.2 near the graph of `u`. On an open set containing the
graph `{(u(t), t) : 0 ≤ t ≤ T}`, `f` is `C^m` and its derivatives of order at most `m` are
locally Lipschitz. This holds, for example, if `f` is `C^{m+1}` near the graph. -/
def RegularityHyp (m : ℕ) (T : ℝ) (f : E → ℝ → E) (u : ℝ → E) : Prop :=
  ∃ O : Set (E × ℝ), IsOpen O ∧ (∀ t ∈ Icc 0 T, (u t, t) ∈ O) ∧
    ContDiffOn ℝ m (Function.uncurry f) O ∧
    ∀ j ≤ m, LocallyLipschitzOn O (iteratedFDeriv ℝ j (Function.uncurry f))

variable [FiniteDimensional ℝ E]

/-- **Theorem 2.2** (regularity; Brunner, Pedas and Vainikko, Theorem 2.1). Let
`0 < α < 1` and `m ≥ 1`, and let `u` solve the Volterra equation. If `f` satisfies
`RegularityHyp m`, then `u ∈ C^m((0, T])` and `|u^{(j)}(t)| ≤ C t^{α-j}` for `1 ≤ j ≤ m` and
`0 < t ≤ T`.

This is an axiom: we trust the published theorem. The manuscript assumes that `f` is
`C^m` on `Q̄ × [0, T]` and that its derivatives through order `m` are locally Lipschitz in
the state near the graph of `u`. Multiplying `f` by a smooth cut-off that equals one near
the graph reduces `RegularityHyp m` to that setting without changing `u`. -/
axiom regularity {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hm : 1 ≤ m)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} (hu : IsVolterraSolution α T f u0 u)
    (hreg : RegularityHyp m T f u) :
    ContDiffOn ℝ m u (Ioc 0 T) ∧
      ∃ C : ℝ, ∀ j, 1 ≤ j → j ≤ m → ∀ t ∈ Ioc 0 T,
        ‖iteratedDerivWithin j u (Ioc 0 T) t‖ ≤ C * t ^ (α - j)

/-- **Lemma 2.3**, final estimate. Assume the hypotheses of Theorem 2.2 with `m = 1`. Let
`F`, `F_u` and `F_t` bound `|f|`, `‖∂f/∂u‖` and `|∂f/∂t|` on the graph of `u`. For
`0 < θ < 1` with `κ = F_u K_{α+1}(θT) (1 - θ)^{α-1} < 1`, the derivative satisfies
`|u'(t)| ≤ C_θ K_α(t)` on `(0, T]`, with
`C_θ = (2 θ^{α-1} F + K_{α+1}(θT)(1 - θ)^{α-1} F_t / K_α(T)) / (1 - κ)`. -/
theorem weighted_derivative_bound {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} (hu : IsVolterraSolution α T f u0 u)
    (hreg : RegularityHyp 1 T f u) {F Fu Ft θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hF : ∀ t ∈ Icc 0 T, ‖f (u t) t‖ ≤ F)
    (hFu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => f x t) (u t)‖ ≤ Fu)
    (hFt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => f (u t) s) t‖ ≤ Ft)
    (hκ : Fu * kernelInt α (θ * T) * (1 - θ) ^ (α - 1) < 1) :
    ∀ t ∈ Ioc 0 T, ‖deriv u t‖ ≤
      (2 * θ ^ (α - 1) * F + kernelInt α (θ * T) * (1 - θ) ^ (α - 1) / kernel α T * Ft) /
        (1 - Fu * kernelInt α (θ * T) * (1 - θ) ^ (α - 1)) * kernel α t := by
  sorry

/-- **Lemma 2.6** (initial asymptotics). Under the hypotheses of Theorem 2.2 with `m = 1`,
`u'(t)/K_α(t) → f(u₀, 0)` and `t^{1-α} g'(t) → ∂f/∂u(u₀, 0) f(u₀, 0) / Γ(α)` as `t → 0⁺`,
where `g(t) = f(u(t), t)`. -/
theorem initial_asymptotics {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} (hu : IsVolterraSolution α T f u0 u)
    (hreg : RegularityHyp 1 T f u) :
    Tendsto (fun t => (kernel α t)⁻¹ • deriv u t) (𝓝[>] 0) (𝓝 (f u0 0)) ∧
      Tendsto (fun t => t ^ (1 - α) • deriv (fun s => f (u s) s) t) (𝓝[>] 0)
        (𝓝 ((Gamma α)⁻¹ • fderiv ℝ (fun x => f x 0) u0 (f u0 0))) := by
  sorry

end CaputoDiffEq
