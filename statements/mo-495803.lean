import Mathlib

/-!
# Irreducible representation with kernel avoiding a given cyclic subgroup

Source: https://mathoverflow.net/questions/495803

Geoffrey Janssens asks whether a finite nonabelian group and an element
generating a nonnormal cyclic subgroup admit an irreducible complex
representation of degree at least two whose kernel intersects the
cyclic subgroup in central elements. The answer is yes. The proof gives
a trivial intersection by using the group algebra element attached to a
faithful character of the cyclic subgroup.

The statement uses `Subgroup.zpowers` for the cyclic subgroup and tests
membership in the representation kernel by equality with the identity
linear map. Degree is complex vector-space dimension. The question
about adding hypotheses is conditional on a negative answer. The source
page has no posted answer.
-/

namespace OMA.S_mo_495803

universe u

theorem main :
    ∀ (G : Type u) [Group G] [Finite G],
      (∃ a b : G, a * b ≠ b * a) →
      ∀ g : G, ¬ (Subgroup.zpowers g).Normal →
        ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
          (ρ : Representation ℂ G V),
          ρ.IsIrreducible ∧ 2 ≤ Module.finrank ℂ V ∧
          ∀ x ∈ Subgroup.zpowers g, ρ x = 1 → x ∈ Subgroup.center G := by
  sorry

end OMA.S_mo_495803
