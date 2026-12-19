import Mathlib

/-!
# MathOverflow 431492: Finite groups with number of generators strictly less than number of relations

Source: https://mathoverflow.net/questions/431492
Credit: @YevhenDiachenko0

The post asks for examples of a finite group `G` such that for any presentation of `G` the number
of relations is strictly bigger than the number of generators. `main` states that such a finite
group exists.

Conventions: a presentation is a finite one, given by a number `n` of generators (the free group on
`Fin n`) and a finite set `R` of relators (elements of that free group) with
`PresentedGroup R ≃* G`; the number of relations is `R.ncard`, the number of distinct relators.
Presentations with infinitely many generators or relators are not considered (the comparison of the
two numbers is meant for finite presentations).
-/

namespace OMA.S_mo_431492

theorem main : ∃ (G : Type) (_ : Group G) (_ : Finite G),
    ∀ (n : ℕ) (R : Set (FreeGroup (Fin n))), R.Finite →
      Nonempty (PresentedGroup R ≃* G) → n < R.ncard := by
  sorry

end OMA.S_mo_431492
