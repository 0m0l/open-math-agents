import Mathlib

/-!
# Abelian approximation of fields
Source: https://mathoverflow.net/questions/411952

What is the smallest real radius that approximates every element of a finite extension
by an element of the maximal abelian extension in a normed algebraic closure?
The theorem gives the set of all admissible radii. Its least element is zero when the
finite extension is abelian inside the given closure, and one for a trivial norm when
that containment fails. For a nontrivial norm and failed containment, the set of radii
is the open positive ray if topological containment holds, and empty otherwise.
The proof uses scaling by a base-field element. The theorem addresses the first
question of the post.
-/

namespace OMA.S_mo_411952

open Set

theorem main :
    ∀ {k L : Type*} [Field k] [NormedField L] [Algebra k L] [IsAlgClosure k L]
      (K A : IntermediateField k L) [FiniteDimensional k K],
      IsGreatest {E : IntermediateField k L | IsAbelianGalois k E} A →
      let bounds : Set ℝ := {r | ∀ z ∈ K, ∃ a ∈ A, ‖z - a‖ ≤ r}
      (K ≤ A → bounds = Ici 0) ∧
      (¬ K ≤ A →
        ((∀ x : L, x ≠ 0 → ‖x‖ = 1) → bounds = Ici 1) ∧
        ((∃ x : L, x ≠ 0 ∧ ‖x‖ ≠ 1) →
          (((K : Set L) ⊆ closure (A : Set L) → bounds = Ioi 0) ∧
           (¬ (K : Set L) ⊆ closure (A : Set L) → bounds = ∅)))) := by
  sorry

end OMA.S_mo_411952
