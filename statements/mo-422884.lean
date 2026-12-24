import Mathlib

/-!
# What the Lyapunov function does in the controlled SIRS model

Source: https://mathoverflow.net/questions/422884
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks what a Lyapunov function is used for in the near-optimal control
analysis of an SIRS model with vaccination control u and treatment control v.

Scope: stochastic calculus with Markovian switching is not in Mathlib, so main
formalizes the use of the Lyapunov function on the drift (one regime, no
noise) of the controlled SIRS system
  S' = L - mu S - beta S I + delta R - u S,
  I' = beta S I - (mu + a + gamma) I - v I,
  R' = gamma I - (mu + delta) R + u S + v I.
The total population V = S + I + R is a Lyapunov function: along every
solution with I >= 0 it satisfies V' <= L - mu V, which gives the a priori
bound V(t) <= L/mu + (V(0) - L/mu) exp(-mu t). The bound does not depend on
the controls u and v at all (no regularity of the controls is assumed), and
this control-independent a priori estimate of the state is exactly the role
such a function plays in the necessary and sufficient conditions. The second
part of the post, about the regularity of the particular function chosen in
the cited article, is not formalized.
-/

namespace OMA.S_mo_422884

theorem main :
    ∀ (Λ μ β δ γ a : ℝ) (u v S I R : ℝ → ℝ), 0 < μ → 0 ≤ a →
      (∀ t, 0 ≤ t → 0 ≤ I t) →
      (∀ t, 0 ≤ t →
        HasDerivAt S (Λ - μ * S t - β * S t * I t + δ * R t - u t * S t) t) →
      (∀ t, 0 ≤ t →
        HasDerivAt I (β * S t * I t - (μ + a + γ) * I t - v t * I t) t) →
      (∀ t, 0 ≤ t →
        HasDerivAt R (γ * I t - (μ + δ) * R t + u t * S t + v t * I t) t) →
      ∀ t, 0 ≤ t →
        S t + I t + R t ≤ Λ / μ + (S 0 + I 0 + R 0 - Λ / μ) * Real.exp (-μ * t) := by
  sorry

end OMA.S_mo_422884
