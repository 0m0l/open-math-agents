import Mathlib

namespace OMA.S_mo_143118

/-- A finite alphabet of generators and a computable identity test on signed words.
The surjection evaluates words via the chosen generators. -/
def SolvableWP (G : Type) [Group G] : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Primcodable A) (π : FreeGroup A →* G),
    Function.Surjective π ∧
    ComputablePred (fun w : List (A × Bool) => π (FreeGroup.mk w) = 1)


/-- The twice punctured complex line. -/
abbrev P (a b : ℝ) := {z : ℂ // z ≠ (a : ℂ) ∧ z ≠ (b : ℂ)}

/-- In every positive dimension take X = ℂ × ℂⁿ and the reduced divisor
D = {z = a} ∪ {z = b} of (z-a)(z-b). These affine hyperplanes are disjoint,
so the arrangement is not central. The complement is written in product coordinates. -/
theorem main : ∀ (n : ℕ) (a b : ℝ), a < b → ∀ x : P a b × (Fin n → ℂ),
    SolvableWP (FundamentalGroup (P a b × (Fin n → ℂ)) x) := by sorry

end OMA.S_mo_143118
