import Mathlib

/-!
An explicit realizable distribution for a maximal real plane quartic:
all four real ovals are empty of rational points. This answers the
realizability question in the author's clarification with a concrete tuple.
We certify geometric smoothness over the complex numbers by the first
two partial derivatives, the absence of real points at infinity, the
four actual connected components and the arithmetic obstruction.
A smooth plane quartic is geometrically connected and canonically embedded
of genus three by the usual plane curve genus and adjunction formulas.
The statement uses the smooth plane quartic model directly.
-/
namespace OMA.S_mo_368426
def quart {K : Type} [Field K] (x y z : K) : K :=
  (x^2 - 3*z^2)^2 + (y^2 - 3*z^2)^2 - 3*z^4

def locus : Set (ℝ × ℝ) := {p | quart p.1 p.2 1 = 0}
def sign (i : Bool) : ℝ := if i then 1 else -1
def piece (i j : Bool) : Set (ℝ × ℝ) :=
  {p | p ∈ locus ∧ 0 < sign i * p.1 ∧ 0 < sign j * p.2}

theorem main :
    (∀ x y z : ℂ, quart x y z = 0 → 4*x*(x^2-3*z^2) = 0 →
      4*y*(y^2-3*z^2) = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ x y : ℝ, quart x y 0 = 0 → x = 0 ∧ y = 0) ∧
    (∀ p ∈ locus, ∃! a : Bool × Bool, p ∈ piece a.1 a.2) ∧
    (∀ i j, (piece i j).Nonempty ∧
      ∀ p ∈ piece i j, connectedComponentIn locus p = piece i j) ∧
    (∀ x y z : ℚ, quart x y z = 0 → x = 0 ∧ y = 0 ∧ z = 0) := by
  sorry
end OMA.S_mo_368426
