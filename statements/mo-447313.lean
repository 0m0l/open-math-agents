import Mathlib

/-!
# Regularity of a solution to a 1D viscous Burgers PDE from spatial smoothness and temporal absolute continuity

Source: https://mathoverflow.net/questions/447313
Credit: @dzako

Let $f(t, x) : [0, 1]^2 \to \mathbb{R}$ be a function which is $C^\infty$ in $x \in [0, 1]$ for
each fixed $t \in [0, 1]$, and whose $x$-derivatives of all orders are absolutely continuous in
$t \in [0, 1]$ for each fixed $x \in [0, 1]$. Assume that $\frac{\partial^2 f}{\partial t \, \partial x}$
has a continuous version on $[0, 1]^2$, and that
$$\frac{\partial f}{\partial t}(t, x) = -\frac{\partial^2 f}{\partial x^2}(t, x) + 3 f(t, x) \frac{\partial f}{\partial x}(t, x)$$
holds almost everywhere on $[0, 1]^2$.

Can we conclude that $\frac{\partial f}{\partial t}$ has a continuous version on $[0, 1]^2$,
and moreover that $f$ is jointly $C^\infty$ in $(t, x)$ on $[0, 1]^2$?
-/

namespace OMA.S_mo_447313

open MeasureTheory Set

theorem main :
    ∀ (f : ℝ → ℝ → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f t x) (Icc (0 : ℝ) 1)) →
      (∀ (k : ℕ), ∀ x ∈ Icc (0 : ℝ) 1,
        AbsolutelyContinuousOnInterval (fun t => iteratedDerivWithin k (f t) (Icc (0 : ℝ) 1) x) 0 1) →
      (∃ h : ℝ × ℝ → ℝ,
        ContinuousOn h (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
        ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)),
          deriv (fun t => iteratedDerivWithin 1 (f t) (Icc (0 : ℝ) 1) p.2) p.1 = h p) →
      (∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)),
        deriv (fun t => f t p.2) p.1 =
          -(iteratedDerivWithin 2 (f p.1) (Icc (0 : ℝ) 1) p.2) +
            3 * f p.1 p.2 * iteratedDerivWithin 1 (f p.1) (Icc (0 : ℝ) 1) p.2) →
      (∃ g : ℝ × ℝ → ℝ,
        ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
        ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)),
          deriv (fun t => f t p.2) p.1 = g p) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => f p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  sorry

end OMA.S_mo_447313
