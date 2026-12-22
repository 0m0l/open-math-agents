import Mathlib

/-!
# The internal Yoneda functor B -> B^(-) need not be full
Source: https://mathoverflow.net/questions/105776
In a cartesian closed category C, the functor sending B to the functor A -> (A ⟶[C] B) (with the
contravariant action of f : A ⟶ A' given by `pre f`) is faithful. The asker only proves it full when the terminal
object is a separator and asks for further conditions. We show fullness is not automatic: in the cartesian closed
category of Z/2-sets (functors from the one-object category of Z/2 to Type) there is an object B and a natural
family `η A : (A ⟶[C] B) ⟶ (A ⟶[C] B)`, natural in A for all morphisms of C, that is not of the form
`(ihom A).map g` (i.e. `g^A`) for any `g : B ⟶ B`. (There the terminal object is not a separator.)
Likewise the second functor A -> (-)^A is not full: there are A, A' and a natural transformation
`θ : ihom A ⟶ ihom A'` of endofunctors that is not `pre f` for any `f : A' ⟶ A`.
-/

namespace OMA.S_mo_105776

open CategoryTheory MonoidalCategory MonoidalClosed

/-- Z/2 as a group. -/
abbrev G2 : Type := Multiplicative (ZMod 2)

/-- The category of Z/2-sets, a cartesian closed category. -/
abbrev ZSet : Type 1 := SingleObj G2 ⥤ Type

theorem main :
    (∃ (B B' : ZSet) (η : ∀ A : ZSet, (ihom A).obj B ⟶ (ihom A).obj B'),
      (∀ {A A' : ZSet} (f : A ⟶ A'), (pre f).app B ≫ η A = η A' ≫ (pre f).app B') ∧
        ¬ ∃ g : B ⟶ B', ∀ A : ZSet, η A = (ihom A).map g) ∧
    (∃ (A A' : ZSet) (θ : ihom A ⟶ ihom A'), ¬ ∃ f : A' ⟶ A, θ = pre f) := by
  sorry

end OMA.S_mo_105776
