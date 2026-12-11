import CaputoDiffEq.Consistency

/-!
# Regularity of the solution (Section 2)

These results are stated only. Their proofs need differentiation of weakly singular
Volterra integrals, which is not developed here.

* `regularity` is Theorem 2.2 (Brunner, Pedas and Vainikko): for `f ∈ C^m`, the solution
  is `C^m` on `(0, T]` with `|u^{(j)}(t)| ≤ C t^{α-j}`.
* `weighted_derivative_bound` is the final estimate of Lemma 2.3:
  `|u'(t)| ≤ C_θ K_α(t)`.
* `initial_asymptotics` is Lemma 2.6: `u'(t)/K_α(t) → f(u₀, 0)` and
  `t^{1-α} g'(t) → ∂f/∂u(u₀, 0) f(u₀, 0) / Γ(α)` as `t → 0⁺`.

For Lemmas 2.3 and 2.6 we assume that `f` is `C¹`, respectively `C²`, on all of `E × ℝ`.
These are sufficient conditions for the hypotheses of Theorem 2.2 used there.
-/

open Real Set Filter Topology Metric

namespace CaputoDiffEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Theorem 2.2** (regularity). Let `0 < α < 1` and `m ≥ 1`, let `f` be `C^m` on
`Q̄ × [0, T]`, and let `u` solve the Volterra equation with values in `Q`. Suppose that
near each point of the graph of `u`, every derivative of `f` of order at most `m` is
Lipschitz in the state variable. Then `u ∈ C^m((0, T])` and `|u^{(j)}(t)| ≤ C t^{α-j}` for
`1 ≤ j ≤ m` and `0 < t ≤ T`. -/
theorem regularity {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hm : 1 ≤ m)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E} {Q : Set E}
    (hf : ContDiffOn ℝ m (Function.uncurry f) (closure Q ×ˢ Icc 0 T))
    (hu : IsVolterraSolution α T f u0 u) (huQ : ∀ t ∈ Icc 0 T, u t ∈ Q)
    (hlip : ∀ j ≤ m, ∀ t ∈ Icc 0 T, ∃ ε > 0, ∃ L : ℝ,
      ∀ x ∈ ball (u t) ε ∩ closure Q, ∀ y ∈ ball (u t) ε ∩ closure Q,
        ∀ s ∈ ball t ε ∩ Icc 0 T,
          ‖iteratedFDerivWithin ℝ j (Function.uncurry f) (closure Q ×ˢ Icc 0 T) (x, s) -
            iteratedFDerivWithin ℝ j (Function.uncurry f) (closure Q ×ˢ Icc 0 T) (y, s)‖ ≤
            L * ‖x - y‖) :
    ContDiffOn ℝ m u (Ioc 0 T) ∧
      ∃ C : ℝ, ∀ j, 1 ≤ j → j ≤ m → ∀ t ∈ Ioc 0 T,
        ‖iteratedDerivWithin j u (Ioc 0 T) t‖ ≤ C * t ^ (α - j) := by
  sorry

/-- **Lemma 2.3**, final estimate. Let `F`, `F_u` and `F_t` bound `|f|`, `‖∂f/∂u‖` and
`|∂f/∂t|` on the graph of `u`. For `0 < θ < 1` with
`κ = F_u K_{α+1}(θT) (1 - θ)^{α-1} < 1`, the derivative satisfies
`|u'(t)| ≤ C_θ K_α(t)` on `(0, T]`, with
`C_θ = (2 θ^{α-1} F + K_{α+1}(θT)(1 - θ)^{α-1} F_t / K_α(T)) / (1 - κ)`. -/
theorem weighted_derivative_bound {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hu : IsVolterraSolution α T f u0 u)
    {F Fu Ft θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hF : ∀ t ∈ Icc 0 T, ‖f (u t) t‖ ≤ F)
    (hFu : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x => f x t) (u t)‖ ≤ Fu)
    (hFt : ∀ t ∈ Icc 0 T, ‖deriv (fun s => f (u t) s) t‖ ≤ Ft)
    (hκ : Fu * kernelInt α (θ * T) * (1 - θ) ^ (α - 1) < 1) :
    ∀ t ∈ Ioc 0 T, ‖deriv u t‖ ≤
      (2 * θ ^ (α - 1) * F + kernelInt α (θ * T) * (1 - θ) ^ (α - 1) / kernel α T * Ft) /
        (1 - Fu * kernelInt α (θ * T) * (1 - θ) ^ (α - 1)) * kernel α t := by
  sorry

/-- **Lemma 2.6** (initial asymptotics). For `f ∈ C²`, `u'(t)/K_α(t) → f(u₀, 0)` and
`t^{1-α} g'(t) → ∂f/∂u(u₀, 0) f(u₀, 0) / Γ(α)` as `t → 0⁺`, where `g(t) = f(u(t), t)`. -/
theorem initial_asymptotics {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {f : E → ℝ → E} {u0 : E} {u : ℝ → E}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hu : IsVolterraSolution α T f u0 u) :
    Tendsto (fun t => (kernel α t)⁻¹ • deriv u t) (𝓝[>] 0) (𝓝 (f u0 0)) ∧
      Tendsto (fun t => t ^ (1 - α) • deriv (fun s => f (u s) s) t) (𝓝[>] 0)
        (𝓝 ((Gamma α)⁻¹ • fderiv ℝ (fun x => f x 0) u0 (f u0 0))) := by
  sorry

end CaputoDiffEq
