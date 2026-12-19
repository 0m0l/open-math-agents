import Mathlib

/-!
# Change of generators and shortest product in groups

Source: https://mathoverflow.net/questions/263770
Credit: @harryxo

For each fixed finite generating set B of a group, the question asks for a
function bounding the word length of every element of B in any other generating
set B' by a function of the sum of the B-word lengths of the elements of B'.

Formalization notes:
* The generating sets are finite sets. A finite total word length forces
  finiteness even if arbitrary generating sets are considered, since only
  the identity has length zero.
* A word is a list whose letters are members of the generating set or inverses
  of such members. The least length exists under the generating hypotheses.
* The bound may depend on the group and on B, which are fixed before the
  function is chosen. The rank-two free group mentioned in the question is
  covered by this quantification.

`main` asserts the existence of this bound. A disproof would show that some
finite generating set admits no such function.
-/

namespace OMA.S_mo_263770

/-- The shortest length of a signed word in the given generators representing x. -/
noncomputable def wordLength {G : Type*} [Group G] (B : Finset G) (x : G) : ℕ :=
  sInf {n : ℕ | ∃ w : List G, w.length = n ∧ w.prod = x ∧
    ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B}

theorem main : ∀ (G : Type*) [Group G] (B : Finset G),
    Subgroup.closure (B : Set G) = ⊤ →
    ∃ f : ℕ → ℕ, ∀ B' : Finset G, Subgroup.closure (B' : Set G) = ⊤ →
      ∀ b ∈ B, wordLength B' b ≤ f (∑ x ∈ B', wordLength B x) := by
  sorry

end OMA.S_mo_263770
