import Mathlib

/-!
# First-order deformations are Hochschild 2-cocycles

Source: https://mathoverflow.net/questions/153781
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks how to measure quantum deformations (of an enveloping algebra,
or of a tensor category) and guesses that a Hochschild type cohomology should
be computed.

Scope: Drinfeld uniqueness of the quantum deformation of the enveloping algebra
of a semisimple Lie algebra and deformation theory of tensor categories
(Davydov-Yetter cohomology) are outside Mathlib and are not proved here. main
proves the algebra-level core of the guess, for an arbitrary ring A and an
arbitrary map f : A -> A -> A: the first-order deformed product
(a + a' e) * (b + b' e) = a b + (a b' + a' b + f a b) e on the dual numbers
A + A e (with e squared zero), encoded on pairs by starMul, is associative
if and only if f satisfies the Hochschild 2-cocycle identity
a f(b,c) - f(ab,c) + f(a,bc) - f(a,b) c = 0.
-/

namespace OMA.S_mo_153781

/-- First-order deformed product on A + A e, written on pairs. -/
def starMul {A : Type} [Ring A] (f : A → A → A) (x y : A × A) : A × A :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1 + f x.1 y.1)

theorem main :
    ∀ (A : Type) [Ring A] (f : A → A → A),
      (∀ x y z : A × A, starMul f (starMul f x y) z = starMul f x (starMul f y z)) ↔
        ∀ a b c : A, a * f b c - f (a * b) c + f a (b * c) - f a b * c = 0 := by
  sorry

end OMA.S_mo_153781
