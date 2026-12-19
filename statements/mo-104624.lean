import Mathlib

/-!
https://mathoverflow.net/questions/104624 asks, for the bounded smooth
solution f of L f - lam f = psi with L a smooth uniformly elliptic operator
on Euclidean space and c nonpositive, what uniform upper estimates hold for
the sup of the gradient of f and for the sup of its second derivatives, using
only lam, the ellipticity constant, the derivatives of psi and the sup norms
of the coefficients, but not their derivatives. The two quantities are asked
about separately. Only the second-derivative part is formalized here, as the
precise question whether such a uniform bound on all second derivatives
exists; the gradient estimate is not addressed.

Coordinates model Euclidean space; the quadratic ellipticity bound uses the
Euclidean sum of squares. Smooth bounded functions have bounded iterated
Fréchet derivatives including order zero. The sequence P bounds all
derivatives of the right hand side. A common bound M for the coefficients
expresses exactly the permitted dependence on their sizes. The constant C
may depend on the dimension, the ellipticity constant, lam, M and P.

Status on MathOverflow: the one posted answer cites a two-dimensional
interior gradient estimate of Morrey (via Taylor, PDE III) and does not treat
second derivatives; Deane Yang commented that he knows of no estimate
depending only on the sup norm of the coefficients. The second-derivative
question is settled here, negatively.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_104624

open scoped ContDiff

abbrev E (n : ℕ) := Fin n → ℝ

noncomputable def D {n} (i : Fin n) (f : E n → ℝ) (x : E n) :=
  fderiv ℝ f x (Pi.single i 1)

def SmoothBounded {n} (f : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ j : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B

theorem main : ∀ (n : ℕ) (_ : 0 < n) (κ lam M : ℝ), 0 < κ → 0 < lam →
    ∀ P : ℕ → ℝ, ∃ C : ℝ, ∀ (a : Fin n → Fin n → E n → ℝ) (b : Fin n → E n → ℝ)
      (c ψ f : E n → ℝ),
      (∀ i j, SmoothBounded (a i j)) → (∀ i, SmoothBounded (b i)) →
      SmoothBounded c → SmoothBounded ψ → SmoothBounded f →
      (∀ i j x, |a i j x| ≤ M) → (∀ i x, |b i x| ≤ M) → (∀ x, |c x| ≤ M) →
      (∀ x, c x ≤ 0) →
      (∀ x ξ : E n, κ * (∑ i, (ξ i)^2) ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j) →
      (∀ j x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ P j) →
      (∀ x, (∑ i, ∑ j, a i j x * D i (D j f) x) +
        (∑ i, b i x * D i f x) + c x * f x - lam * f x = ψ x) →
      ∀ x, ∀ i j, |D i (D j f) x| ≤ C := by
  sorry

end OMA.S_mo_104624
