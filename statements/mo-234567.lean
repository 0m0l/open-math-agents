import Mathlib
/-! # Sheaf on a filtered topological space?
https://mathoverflow.net/questions/234567

Use one site of stage-labelled relatively open subsets. An abelian-group sheaf
on this site has ordinary open-cover descent and has restriction homomorphisms
also along inclusions from earlier stages.
-/
namespace OMA.S_mo_234567
open CategoryTheory
variable {X : Type} [TopologicalSpace X] {k : ℕ}
structure Patch (D : Fin (k+1) → Set X) where
  stage : Fin (k+1)
  carrier : Set X
  relOpen : ∃ O : Set X, IsOpen O ∧ carrier = D stage ∩ O
variable {D : Fin (k+1) → Set X}
instance : Preorder (Patch D) where
  le A B := A.stage ≤ B.stage ∧ A.carrier ⊆ B.carrier
  le_refl _ := ⟨le_rfl, Set.Subset.rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.trans g.2⟩
def Covers (A : Patch D) (S : Sieve A) : Prop :=
  ∀ x ∈ A.carrier, ∃ (B : Patch D) (f : B ⟶ A), B.stage = A.stage ∧ x ∈ B.carrier ∧ S.arrows f
/-- The combined sheaf category, for the topology characterized below. -/
abbrev FilteredSheaf (J : GrothendieckTopology (Patch D)) := Sheaf J AddCommGrpCat

theorem main : ∀ (D : Fin (k+1) → Set X), Monotone D → D (Fin.last k) = Set.univ →
    ∃ J : GrothendieckTopology (Patch D), ∀ A (S : Sieve A), S ∈ J A ↔ Covers A S := by sorry
end OMA.S_mo_234567
