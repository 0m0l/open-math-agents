import OMAStatements.S_mo_262884
import Mathlib.CategoryTheory.LiftingProperties.Basic
import Mathlib.CategoryTheory.Comma.Arrow

open CategoryTheory OMA.S_mo_262884

theorem OMA.solution : type_of% @OMA.S_mo_262884.main := by
  intro C _ S T
  have hgal : ∀ A B : Set (Arrow C), A ⊆ llp B ↔ B ⊆ rlp A := by
    intro A B
    constructor
    · intro h g hg f hf
      exact h hf g hg
    · intro h f hf g hg
      exact h hg f hf
  have hllp_anti : ∀ {A B : Set (Arrow C)}, A ⊆ B → llp B ⊆ llp A :=
    fun hAB f hf g hg => hf g (hAB hg)
  have hrlp_anti : ∀ {A B : Set (Arrow C)}, A ⊆ B → rlp B ⊆ rlp A :=
    fun hAB g hg f hf => hg f (hAB hf)
  refine ⟨hgal S T, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · exact hllp_anti ((hgal (llp S) S).mp (Set.Subset.refl _))
    · exact (hgal (llp S) (rlp (llp S))).mpr (Set.Subset.refl _)
  · apply Set.Subset.antisymm
    · exact hrlp_anti ((hgal S (rlp S)).mpr (Set.Subset.refl _))
    · exact (hgal (llp (rlp S)) (rlp S)).mp (Set.Subset.refl _)
