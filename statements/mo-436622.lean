import Mathlib.GroupTheory.PresentedGroup

/-!
# The endomorphism `x ↦ x⁶, y ↦ y` of `BS(2,3)` is surjective

Source: https://mathoverflow.net/questions/436622, question body (the question has no
answer). Asking about the cohomology of a countable directed union of groups, the asker uses
the Baumslag–Solitar group `BS(2,3) = ⟨x, y | y⁻¹x²y = x³⟩` and the directed system whose maps
are the endomorphism determined by `x ↦ x⁶`, `y ↦ y`.
Credit: @yhay81

Conventions. `BS(2,3)` is the presented group on the generators `0 ↦ x`, `1 ↦ y` of
`FreeGroup (Fin 2)` with the single relator `y⁻¹x²y x⁻³`.

Stated here: there is a group endomorphism `f` of `BS(2,3)` with `f x = x⁶` and `f y = y`, and
it is surjective.

Not stated: that `f` is not injective (`BS(2,3)` is non-Hopfian), the directed union, and the
question's cohomological ask.
-/

namespace OMA.S_mo_436622

/-- The Baumslag–Solitar group `BS(2,3) = ⟨x, y | y⁻¹x²y = x³⟩`. -/
abbrev BS23 : Type :=
  PresentedGroup ({(FreeGroup.of 1)⁻¹ * FreeGroup.of 0 ^ 2 * FreeGroup.of 1 *
    (FreeGroup.of 0 ^ 3)⁻¹} : Set (FreeGroup (Fin 2)))

/-- The generator `x`. -/
def x : BS23 := PresentedGroup.of 0

/-- The generator `y`. -/
def y : BS23 := PresentedGroup.of 1

/-- `x ↦ x⁶`, `y ↦ y` extends to a surjective endomorphism of `BS(2,3)`. -/
theorem main : ∃ f : BS23 →* BS23, f x = x ^ 6 ∧ f y = y ∧ Function.Surjective f := by
  sorry

end OMA.S_mo_436622
