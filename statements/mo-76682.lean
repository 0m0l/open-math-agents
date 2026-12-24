import Mathlib

/-!
# Disjoint copies of a Boolean algebra in principal ideals

Asher M. Kach asks whether arbitrarily large finite families of disjoint copies
imply a countably infinite family. The restriction of B to b is its interval
of elements below b. An order isomorphism of Boolean algebras preserves all
Boolean operations, which are determined by the order.

Source: https://mathoverflow.net/q/76682
-/

namespace OMA.S_mo_76682

def disjointCopies (A : Type*) {B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    {ι : Type*} (b : ι → B) : Prop :=
  (∀ i, Nonempty (A ≃o Set.Iic (b i))) ∧ Pairwise (fun i j => b i ⊓ b j = ⊥)

theorem main :
    ∀ (A : Type*) (B : Type*) [BooleanAlgebra A] [BooleanAlgebra B],
      (∀ n : ℕ, ∃ b : Fin n → B, disjointCopies A b) →
      ∃ b : ℕ → B, disjointCopies A b := by
  sorry

end OMA.S_mo_76682
