import Mathlib.Order.Hom.Basic
import Mathlib.Order.WithBot
import Mathlib.Data.Sum.Order

/-!
# A family of posets

Source: https://mathoverflow.net/questions/207749 (Stephan Wagner, 27 May 2015).
Credit: @yhay81

The question considers the finite posets obtained from the empty poset by repeatedly applying
(O1) disjoint union of posets obtained before, (O2) adding a new greatest element, and
(O3) adding a new least element, and asks whether this family has a name.

Comments on the question settle that the family is a proper one: the poset on four elements
`a, b, c, d` in which `a, b < c, d` are the only strict relations, and the N-poset with
`a < b`, `c < b`, `c < d` as the only strict relations, cannot be obtained this way. That claim
is stated here. The family is the least class of posets that contains the empty poset and is
closed under order isomorphism, disjoint union `α ⊕ β` (binary unions give every finite union
of one or more posets), `WithTop` (O2) and `WithBot` (O3). A poset lies outside the least such
class exactly when some class with these closure properties omits it, so the claim says: there
is a class `C` of posets with these closure properties that contains no poset of either shape.
Both shapes are described up to isomorphism: any poset with four distinct elements
`a, b, c, d` covering it and with the given order relation.

Not stated here: the conjecture in the comments that these two posets are the only forbidden
induced subposets, and the question of a name for the family.
-/

namespace OMA.S_mo_207749

/-- Some class of posets containing the empty poset and closed under isomorphism, disjoint
union, adding a greatest element and adding a least element contains neither the four-element
poset `a, b < c, d` nor the N-poset. -/
theorem main :
    ∃ C : (α : Type) → PartialOrder α → Prop,
      (∀ (α : Type) [PartialOrder α], IsEmpty α → C α inferInstance) ∧
      (∀ (α β : Type) [PartialOrder α] [PartialOrder β], (α ≃o β) →
        C α inferInstance → C β inferInstance) ∧
      (∀ (α β : Type) [PartialOrder α] [PartialOrder β],
        C α inferInstance → C β inferInstance → C (α ⊕ β) inferInstance) ∧
      (∀ (α : Type) [PartialOrder α], C α inferInstance → C (WithTop α) inferInstance) ∧
      (∀ (α : Type) [PartialOrder α], C α inferInstance → C (WithBot α) inferInstance) ∧
      (∀ (α : Type) [PartialOrder α] (a b c d : α),
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (∀ x, x = a ∨ x = b ∨ x = c ∨ x = d) →
        (∀ x y, x ≤ y ↔ x = y ∨ ((x = a ∨ x = b) ∧ (y = c ∨ y = d))) →
        ¬ C α inferInstance) ∧
      (∀ (α : Type) [PartialOrder α] (a b c d : α),
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (∀ x, x = a ∨ x = b ∨ x = c ∨ x = d) →
        (∀ x y, x ≤ y ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = c ∧ y = b) ∨ (x = c ∧ y = d)) →
        ¬ C α inferInstance) := by
  sorry

end OMA.S_mo_207749
