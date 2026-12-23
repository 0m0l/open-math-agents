import Mathlib

/-!
For https://mathoverflow.net/questions/291437, this formalizes the alternative
question about a word commuting with the first Artin generator. It was answered
affirmatively on MathOverflow by Al Tal, who cited a result of Gurzo.

We use the Artin presentation with `m` generators, so there are `m + 1` strands.
Generator indices start at zero. Membership in `tail m k` means that the group
element has a word representative using only generators with index at least
`k` and their inverses. The question allows this narrower conclusion in place
of a description of the whole centralizer.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_291437

def rels (m : ℕ) : Set (FreeGroup (Fin m)) := {r |
  (∃ i j : Fin m, i.val + 1 < j.val ∧
    r = (FreeGroup.of i * FreeGroup.of j) * (FreeGroup.of j * FreeGroup.of i)⁻¹) ∨
  (∃ i j : Fin m, i.val + 1 = j.val ∧
    r = (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹)}

abbrev Braid (m : ℕ) := PresentedGroup (rels m)

def tail (m k : ℕ) : Subgroup (Braid m) :=
  Subgroup.closure {x | ∃ i : Fin m, k ≤ i.val ∧ x = PresentedGroup.of i}

theorem main : ∀ (m : ℕ) (hm : 4 ≤ m) (w : Braid m), w ∈ tail m 1 →
    Commute (PresentedGroup.of (⟨0, by omega⟩ : Fin m)) w → w ∈ tail m 2 := by
  sorry

end OMA.S_mo_291437
