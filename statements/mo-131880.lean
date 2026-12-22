import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The first homology of `S³/2O` is not `ℤ/8`

Source: https://mathoverflow.net/questions/131880, comments on the question. Ryan Budney writes
"I think the manifold you're interested in has homology `ℤ₈`, you can derive it from a
presentation for the fundamental group", for the quotient `Spin(3)/2O` of the 3-sphere by the
binary octahedral group `2O`. Another comment says the abelianization of `2O` has order two.

Conventions: `π₁(S³/2O) = 2O`, so the first homology of the quotient is the abelianization of
`2O`. The group `2O` is given by its von Dyck presentation `⟨s, t | (st)² = s³ = t⁴⟩` (generators
`FreeGroup.of 0`, `FreeGroup.of 1`) as a Mathlib `PresentedGroup`, and its abelianization is
Mathlib's `Abelianization`.

Stated here: the claim as made, `H₁ = ℤ/8`, in the weak form that the abelianization of this
presented group has exactly 8 elements. It is false (the abelianization has order 2).

Credit: @yhay81

Not stated here: that this presentation defines a group of order 48 isomorphic to `2O`, the
higher homology of the quotient, and the question's main ask (the topology and geometry of
`Spin(3)/2O`).
-/

namespace OMA.S_mo_131880

/-- The relators of `⟨s, t | (st)² = s³ = t⁴⟩`. -/
def rels : Set (FreeGroup (Fin 2)) :=
  {(FreeGroup.of 0 * FreeGroup.of 1) ^ 2 * (FreeGroup.of 0 ^ 3)⁻¹,
    FreeGroup.of 0 ^ 3 * (FreeGroup.of 1 ^ 4)⁻¹}

/-- The binary octahedral group `2O`, by its von Dyck presentation. -/
abbrev BinOct : Type := PresentedGroup rels

theorem main : Nat.card (Abelianization BinOct) = 8 := by
  sorry

end OMA.S_mo_131880
