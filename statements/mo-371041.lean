import Mathlib
/-! # Geometric stacks, groupoids and étendues
https://mathoverflow.net/questions/371041

On the terminal site the only representable small topos is Set. Take the
presheaf topos on the delooping of the cyclic group of order two. -/
namespace OMA.S_mo_371041
open CategoryTheory CategoryTheory.Limits
abbrev B := SingleObj (Multiplicative (ZMod 2))
abbrev E := Bᵒᵖ ⥤ Type
theorem main : ∃ (F : E) (p : F ⟶ ⊤_ E), Epi p ∧ Nonempty (Over F ≌ Type) ∧
    ¬ Nonempty (Over (F ⨯ F) ≌ Type) := by sorry
end OMA.S_mo_371041
