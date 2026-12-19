import Mathlib

/-!
# Recursive presentability of the outer automorphism group

Source: https://mathoverflow.net/questions/126392 (ADL, 2013-04-03; CC BY-SA).
Credit: @Toolbloxindex

Is it possible for a finitely generated, recursively presented group to have a non-recursively presented outer automorphism group? The statement asserts the existence of such a group.

Conventions: A recursive presentation has a recursively enumerable predicate `REPred` on finite lists of signed generators. The signs are `true` for a generator and `false` for its inverse, and words are multiplied in list order in Mathlib's `FreeGroup`. Mathlib's `PresentedGroup` imposes the resulting relators, and `MulEquiv` identifies that group with the presented group. The input group has a presentation on `Fin n` for some `n : ℕ`, allowing `n = 0`. In the recursive presentability test for the outer group, the generator alphabet may be `Fin n` or `ℕ`. The outer group is Mathlib's quotient of `MulAut G` by the inner automorphisms, expressed as the normal closure of the image of `MulAut.conj`. Groups are represented by small types with Mathlib's `Group` structure.

Not stated here: The universal implication offered as the other answer to the question, the background realization results for prescribed outer automorphism groups, or the comments' claims about computable presentability and enumeration of automorphisms.
-/

namespace OMA.S_mo_126392

/-- Multiply a signed generator list in the free group on its alphabet. -/
def wordValue {α : Type} (word : List (α × Bool)) : FreeGroup α :=
  word.foldr
    (fun (a, positive) value =>
      (if positive then FreeGroup.of a else (FreeGroup.of a)⁻¹) * value)
    1

/-- A recursively enumerable family of relator words on `α` presents `G` up to isomorphism. -/
def HasRecursivePresentation (α : Type) [Primcodable α] (G : Type) [Group G] : Prop :=
  ∃ relators : List (α × Bool) → Prop,
    REPred relators ∧
      Nonempty (PresentedGroup (wordValue '' {w | relators w}) ≃* G)

/-- A recursive presentation on a finite or countably infinite alphabet. -/
def RecursivelyPresented (G : Type) [Group G] : Prop :=
  (∃ n : ℕ, HasRecursivePresentation (Fin n) G) ∨ HasRecursivePresentation ℕ G

/-- The automorphism group modulo the subgroup of inner automorphisms. -/
abbrev OuterAut (G : Type) [Group G] : Type :=
  MulAut G ⧸ Subgroup.normalClosure (Set.range (MulAut.conj : G →* MulAut G))

theorem main :
    ∃ (G : Type) (_ : Group G),
      (∃ n : ℕ, HasRecursivePresentation (Fin n) G) ∧
        ¬ RecursivelyPresented (OuterAut G) := by
  sorry

end OMA.S_mo_126392
