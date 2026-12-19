import Mathlib
/-! # When is an intersection of quadrics empty
https://mathoverflow.net/questions/219151
-/
namespace OMA.S_mo_219151
open MvPolynomial
/-- A finite radical-membership test for emptiness in homogeneous coordinates. -/
theorem main : ∀ (n m : ℕ) (q : Fin m → MvPolynomial (Fin (n+1)) ℂ), (∀ j, (q j).IsHomogeneous 2) →
    ((¬ ∃ x : Fin (n+1) → ℂ, x ≠ 0 ∧ ∀ j, eval x (q j) = 0) ↔
    ∀ i : Fin (n+1), X i ∈ (Ideal.span (Set.range q)).radical) := by sorry
end OMA.S_mo_219151
