import Mathlib

/-
Cancellation of off-diagonal poles and diagonal double pole of the Bergman kernel
from a Riemann theta function

Source: https://mathoverflow.net/questions/282833
(Bergman kernel via Riemann Theta function, question body and answer score 2)

What is formalized:
For the Bergman kernel B(p, q) = d_q d_p log θ(u(p) - u(q) - Δ, τ) on a Riemann
surface, the answer explains why the zeros p_0 ∈ D_Δ of θ(u(·) - u(q) - Δ, τ)
other than p = q do not produce poles of B(p, q): because D_Δ does not depend
on q, near (p_0, q_0) the logarithmic derivative ∂_p log θ has the Laurent-Taylor
expansion m / (p - p_0) + Taylor(p - p_0, q - q_0) (with m = 1 for simple zeros),
so differentiating with respect to q kills the singular term and yields a jointly
holomorphic function.

We formalize three exact analytic statements in local complex coordinates (ℂ × ℂ):
1. Off-diagonal pole cancellation: if θ(p, q) = (p - p_0)^m * g(p, q) near (p_0, q_0)
   with g jointly analytic at (p_0, q_0) and g(p_0, q_0) ≠ 0, then near (p_0, q_0)
   for p ≠ p_0, logDeriv (θ(·, q)) p = m / (p - p_0) + h(p, q) with h jointly
   analytic at (p_0, q_0), and ∂_q (logDeriv (θ(·, q)) p) agrees with a function
   B(p, q) that is jointly analytic at (p_0, q_0).
2. Diagonal double pole: if θ(p, q) = (p - q) * g(p, q) near (p_0, p_0) with g
   jointly analytic at (p_0, p_0) and g(p_0, p_0) ≠ 0, then near (p_0, p_0) for
   p ≠ q, ∂_q (logDeriv (θ(·, q)) p) = 1 / (p - q)^2 + R(p, q) with R jointly
   analytic at (p_0, p_0).
3. Quasi-periodicity invariance: if θ(p + ω, q) = c(q) * exp(a * p) * θ(p, q)
   with c nonvanishing and a independent of p and q (the Riemann theta automorphy
   factor under lattice shifts), then ∂_q (logDeriv (θ(·, q)) p) is invariant under
   p ↦ p + ω; similarly if θ(p, q + ω) = c(q) * exp(a * p) * θ(p, q), it is
   invariant under q ↦ q + ω.

Conventions:
- Joint holomorphicity on ℂ × ℂ is AnalyticAt ℂ (Function.uncurry f) x.
- Partial logarithmic derivative ∂_p log θ is logDeriv (fun z ↦ θ z q) p.
- Mixed derivative ∂_q ∂_p log θ is deriv (fun w ↦ logDeriv (fun z ↦ θ z w) p) q.

What is not formalized:
- Construction of compact Riemann surfaces of genus g ≥ 2, the Abel map u,
  the Riemann constant K, Riemann's vanishing theorem showing the zero divisor is
  {p = q} ∪ D_Δ, and the genus-g Riemann theta series itself.

Credit: @yhay81
-/

namespace OMA.S_mo_282833

open Filter Topology

theorem main :
    (∀ (θ g : ℂ → ℂ → ℂ) (p₀ q₀ : ℂ) (m : ℕ),
      AnalyticAt ℂ (Function.uncurry g) (p₀, q₀) →
      g p₀ q₀ ≠ 0 →
      (∀ᶠ x : ℂ × ℂ in 𝓝 (p₀, q₀), θ x.1 x.2 = (x.1 - p₀) ^ m * g x.1 x.2) →
      (∃ h : ℂ → ℂ → ℂ,
        AnalyticAt ℂ (Function.uncurry h) (p₀, q₀) ∧
        ∀ᶠ x : ℂ × ℂ in 𝓝 (p₀, q₀), x.1 ≠ p₀ →
          logDeriv (fun z ↦ θ z x.2) x.1 = (m : ℂ) / (x.1 - p₀) + h x.1 x.2) ∧
      (∃ B : ℂ → ℂ → ℂ,
        AnalyticAt ℂ (Function.uncurry B) (p₀, q₀) ∧
        ∀ᶠ x : ℂ × ℂ in 𝓝 (p₀, q₀), x.1 ≠ p₀ →
          deriv (fun w ↦ logDeriv (fun z ↦ θ z w) x.1) x.2 = B x.1 x.2)) ∧
    (∀ (θ g : ℂ → ℂ → ℂ) (p₀ : ℂ),
      AnalyticAt ℂ (Function.uncurry g) (p₀, p₀) →
      g p₀ p₀ ≠ 0 →
      (∀ᶠ x : ℂ × ℂ in 𝓝 (p₀, p₀), θ x.1 x.2 = (x.1 - x.2) * g x.1 x.2) →
      ∃ R : ℂ → ℂ → ℂ,
        AnalyticAt ℂ (Function.uncurry R) (p₀, p₀) ∧
        ∀ᶠ x : ℂ × ℂ in 𝓝 (p₀, p₀), x.1 ≠ x.2 →
          deriv (fun w ↦ logDeriv (fun z ↦ θ z w) x.1) x.2 = ((x.1 - x.2) ^ 2)⁻¹ + R x.1 x.2) ∧
    (∀ (θ : ℂ → ℂ → ℂ) (p q ω a : ℂ) (c : ℂ → ℂ),
      (∀ w, c w ≠ 0) →
      (∀ᶠ x : ℂ × ℂ in 𝓝 (p, q), θ (x.1 + ω) x.2 = c x.2 * Complex.exp (a * x.1) * θ x.1 x.2) →
      (∀ᶠ w : ℂ in 𝓝 q, DifferentiableAt ℂ (fun z ↦ θ z w) p ∧ θ p w ≠ 0) →
      deriv (fun w ↦ logDeriv (fun z ↦ θ z w) (p + ω)) q =
        deriv (fun w ↦ logDeriv (fun z ↦ θ z w) p) q) ∧
    (∀ (θ : ℂ → ℂ → ℂ) (p q ω a : ℂ) (c : ℂ → ℂ),
      (∀ w, c w ≠ 0) →
      (∀ᶠ x : ℂ × ℂ in 𝓝 (p, q), θ x.1 (x.2 + ω) = c x.2 * Complex.exp (a * x.1) * θ x.1 x.2) →
      (∀ᶠ w : ℂ in 𝓝 q, DifferentiableAt ℂ (fun z ↦ θ z w) p ∧ θ p w ≠ 0) →
      deriv (fun w ↦ logDeriv (fun z ↦ θ z w) p) (q + ω) =
        deriv (fun w ↦ logDeriv (fun z ↦ θ z w) p) q) := by sorry

end OMA.S_mo_282833
