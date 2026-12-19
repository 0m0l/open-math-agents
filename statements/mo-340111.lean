import Mathlib

/-!
# MathOverflow 340111: Significance of some expected results when defining Grothendieck topology

Source: https://mathoverflow.net/questions/340111
Credit: @YevhenDiachenko0

The question asks: is it always true (for every Grothendieck topology `J` on a category `C` and
every object `U`) that the representable functor `h_U = Hom(-, U)` is a sheaf, and is it always
true that the category fibred in groupoids `Φ_U : C/U → C` is a stack? The statement asserts that
at least one of the two always holds (it is refuted in the proof file).
Conventions: categories are small (`SmallCategory C`); sheaves are Mathlib's `Presieve.IsSheaf`;
`Φ_U` is encoded, as usual, by its pseudofunctor of fibres `X ↦ Discrete (X ⟶ U)` (the fibre of
`C/U → C` over `X` is the discrete category on `X ⟶ U`, pullback is precomposition), and stacks
are Mathlib's `Pseudofunctor.IsStack`.
-/

namespace OMA.S_mo_340111

open CategoryTheory

/-- The pseudofunctor of fibres of `Φ_U : C/U → C`: `X ↦ Discrete (X ⟶ U)`. -/
def fibresOfOver {C : Type} [SmallCategory C] (U : C) : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0, 0} :=
  (yoneda.obj U ⋙ typeToCat).toPseudofunctor'

theorem main :
    (∀ (C : Type) [SmallCategory C] (J : GrothendieckTopology C) (U : C),
      Presieve.IsSheaf J (yoneda.obj U)) ∨
    (∀ (C : Type) [SmallCategory C] (J : GrothendieckTopology C) (U : C),
      (fibresOfOver U).IsStack J) := by
  sorry

end OMA.S_mo_340111
