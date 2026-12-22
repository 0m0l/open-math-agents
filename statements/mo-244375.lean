import Mathlib

/-!
# Galois categories and the connected components functor

Source: https://mathoverflow.net/questions/244375
Credit: @marcusbuffett
-/

namespace OMA.S_mo_244375

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory

/-- Having finite decompositions into connected objects, as in the
definition in the question. -/
def HasConnectedDecompositions (C : Type*) [Category C] : Prop :=
  ∀ X : C, ∃ (ι : Type) (_ : Finite ι) (f : ι → C) (g : (i : ι) → f i ⟶ X),
    Nonempty (IsColimit (Cofan.mk X g)) ∧ ∀ i, IsConnected (f i)

/-- Finite exactness and conservativity of the fiber functor imply
finite extensivity. The fiber functor can send a connected object to
a set with several elements, whereas the connected-components assignment
sends any connected object to a singleton. -/
theorem main :
    (∀ (C : Type*) [Category C] [HasFiniteLimits C] [HasFiniteColimits C]
      (F : C ⥤ FintypeCat) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
      [F.ReflectsIsomorphisms], HasConnectedDecompositions C → FinitaryExtensive C) ∧
    (∃ (C : Type 1) (_ : Category.{0} C) (_ : HasFiniteLimits C) (_ : HasFiniteColimits C)
      (F : C ⥤ FintypeCat.{0}) (_ : PreservesFiniteLimits F) (_ : PreservesFiniteColimits F)
      (_ : F.ReflectsIsomorphisms) (X : C),
      HasConnectedDecompositions C ∧ IsConnected X ∧ 1 < Nat.card (F.obj X)) := by
  sorry

end OMA.S_mo_244375
