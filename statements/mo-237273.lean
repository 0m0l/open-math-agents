import Mathlib

/-!
# Zeroes of global sections killed by differential operators
Source: https://mathoverflow.net/questions/237273

QUESTION: Is the number of isolated zeros of a smooth section killed by
an elliptic operator bounded uniformly when the compact connected Riemann
surface and the operator are fixed?
ANSWER: No. On a flat complex torus a fixed Laplacian plus a smooth
first-order term annihilates sections with arbitrarily many isolated zeros.
HOW THE LEAN STATEMENT ENCODES IT: Smooth functions periodic in both real
coordinates describe sections of the trivial complex line bundle on the
square torus. The coefficient is periodic, and the explicit Laplacian
principal part gives ellipticity. Each zero is isolated in the covering
plane, and points in the half-open fundamental square represent distinct
torus points. The statement concerns smooth coefficients. The supplied
answer, by Liviu Nicolaescu, proves that a uniform bound does hold when the bundles and
the coefficients of the operator are real analytic, via o-minimality. The example
shows that this analyticity cannot be dropped: here the sections all lie in the
2-dimensional span of `1` and `G(x) + e^{iy}` inside the kernel, where `G` is a flat,
non-analytic function.
-/

namespace OMA.S_mo_237273

open scoped ContDiff
open Set

def DoublyPeriodic (f : ℝ × ℝ → ℂ) : Prop :=
  (∀ x y, f (x + 2 * Real.pi, y) = f (x, y)) ∧
  (∀ x y, f (x, y + 2 * Real.pi) = f (x, y))

noncomputable def torusOperator (c f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (deriv (fun x => f (x, p.2))) p.1 +
  deriv (deriv (fun y => f (p.1, y))) p.2 +
  c p * deriv (fun y => f (p.1, y)) p.2

theorem main :
    ∃ c : ℝ × ℝ → ℂ, ContDiff ℝ ∞ c ∧ DoublyPeriodic c ∧
      ∀ n : ℕ, ∃ f : ℝ × ℝ → ℂ,
        ContDiff ℝ ∞ f ∧ DoublyPeriodic f ∧ (∀ p, torusOperator c f p = 0) ∧
        (∀ p, f p = 0 →
          ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p ∈ U ∧ (∀ q ∈ U, f q = 0 → q = p)) ∧
        ∃ z : Fin n → ℝ × ℝ, Function.Injective z ∧
          ∀ i, (z i).1 ∈ Ico 0 (2 * Real.pi) ∧ (z i).2 ∈ Ico 0 (2 * Real.pi) ∧ f (z i) = 0 := by
  sorry

end OMA.S_mo_237273
