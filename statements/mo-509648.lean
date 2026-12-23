import Mathlib

/-!
# A modular proof of the normal-complement property

Source: https://mathoverflow.net/questions/509648/the-principal-block-of-a-frobenius-group

This formalizes the main question. A Sylow subgroup meeting each of its
outside conjugates trivially has a normal complement of order prime to `p`.
The accompanying proof works over the prime field and constructs a modular
representation whose kernel is the complement. It uses no character theory.
-/

namespace OMA.S_mo_509648

theorem main :
    ∀ {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] (P : Sylow p G),
      (∀ g ∉ (P : Subgroup G),
        (P : Subgroup G) ⊓ (P : Subgroup G).map (MulAut.conj g).toMonoidHom = ⊥) →
      ∃ N : Subgroup G, N.Normal ∧ N.IsComplement' P.1 ∧ ¬p ∣ Nat.card N := by
  sorry

end OMA.S_mo_509648
