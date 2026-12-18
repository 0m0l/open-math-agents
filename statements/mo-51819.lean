import Mathlib

/-!
# Lattice join has no residual; meet sometimes does

Source: https://mathoverflow.net/questions/51819

The question asks whether lattice join can satisfy a Galois (residuation) equivalence
(x ∨ y) ≤ z ⟺ x ≤ y / z for some binary operation /, and (edit) whether lattice meet has such an adjoint
in any lattice. Formalized with the standard non-strict order of Galois connections: join is residuated only
in a lattice with at most one element; meet is residuated in some nontrivial lattices (Prop, via implication)
but not in all of them (ℕ).
-/

namespace OMA.S_mo_51819
theorem main :
    (∀ (L : Type*) [Lattice L] (r : L → L → L),
      (∀ x y z : L, x ⊔ y ≤ z ↔ x ≤ r y z) → Subsingleton L) ∧
    (∃ r : Prop → Prop → Prop, ∀ x y z : Prop, x ⊓ y ≤ z ↔ x ≤ r y z) ∧
    (¬ ∃ r : ℕ → ℕ → ℕ, ∀ x y z : ℕ, x ⊓ y ≤ z ↔ x ≤ r y z) := by
  sorry
end OMA.S_mo_51819
