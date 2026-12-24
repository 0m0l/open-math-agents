import Mathlib

/-!
# A counterexample to simultaneous local minimality of a short Weierstrass model

Wei Pin Wong, MathOverflow 294423 (CC BY-SA).
https://mathoverflow.net/questions/294423
Formalization: @manolosake

Take the smooth projective completion of C : y² = x³ − x over ℂ, with
O at infinity and T = (0,0). Over its function field use the quadratic
twist Y² = X³ + x²X + x³. We encode the negative answer by this witness.

The affine ideal I of T satisfies I² = (x). At O the function x has
pole order two. Thus the local orders of the two coefficients are 4d and
6d, where d is the coefficient of (T) − (O). A change between short
models divides the coefficients by the fourth and sixth powers of its
scale u. The question's four alternatives reduce to ord(u) ≥ d,
including at places where the resulting equation has a pole.

On the affine chart this says that u belongs to I localized at each
maximal ideal. At O it says that u has pole order at most one. The order
at O of a quotient a/b is deg N(b) − deg N(a), where N is the norm down
to ℂ[x]. Indeed x has a unique point above infinity with residue degree
one, and deg N(p(x)+q(x)y) = max(2 deg p, 3+2 deg q).
-/

namespace OMA.S_mo_294423

noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine

def base : WeierstrassCurve ℂ := ⟨0, 0, 0, -1, 0⟩
abbrev R := base.toAffine.CoordinateRing
abbrev F := base.toAffine.FunctionField
abbrev intoField : R →+* F := algebraMap R F
def xCoord : R := CoordinateRing.XClass base.toAffine 0
def atT : Ideal R := CoordinateRing.XYIdeal base.toAffine 0 0
def poleDegree (a : R) : ℕ := (Algebra.norm ℂ[X] a).natDegree

def twist : WeierstrassCurve F := ⟨0, 0, 0, (intoField xCoord)^2, (intoField xCoord)^3⟩

/-- The local condition u ∈ I R_m, expressed with an invertible denominator
at the affine prime m. -/
def atAffinePrime (m : Ideal R) (u : F) : Prop :=
  ∃ s a : R, s ∉ m ∧ a ∈ atT ∧ intoField s * u = intoField a

/-- The scale has pole order at most one at the point at infinity. -/
def atInfinity (u : F) : Prop :=
  ∃ a b : R, b ≠ 0 ∧ u * intoField b = intoField a ∧ poleDegree a ≤ poleDegree b + 1

/-- This includes all admissible changes whose target is another short equation. -/
def shortChanges : Prop :=
  ∀ c : VariableChange F, (c • twist).a₁ = 0 → (c • twist).a₂ = 0 →
    (c • twist).a₃ = 0 →
    c.r = 0 ∧ c.s = 0 ∧ c.t = 0 ∧
      (c • twist).a₄ = (↑(c.u⁻¹) : F)^4 * (intoField xCoord)^2 ∧
      (c • twist).a₆ = (↑(c.u⁻¹) : F)^6 * (intoField xCoord)^3

theorem main :
    base.Δ ≠ 0 ∧ twist.Δ ≠ 0 ∧
    atT ^ 2 = Ideal.span {xCoord} ∧ poleDegree xCoord = 2 ∧
    (∀ d n : ℤ, (4*d - 4*n < 4 ∨ 6*d - 6*n < 6) ↔ d ≤ n) ∧ shortChanges ∧
    ∀ u : Fˣ, ¬ ((∀ m : Ideal R, m.IsMaximal → atAffinePrime m u) ∧ atInfinity u) := by
  sorry

end
end OMA.S_mo_294423
