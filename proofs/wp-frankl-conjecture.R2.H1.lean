import OMAReductions.R_wp_frankl_conjecture_R2
import Mathlib

open Classical in
theorem OMA.solution : OMA.R_wp_frankl_conjecture_R2.H1 := by
  intro α F huc _ ⟨x, hx⟩
  refine ⟨x, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun A : Set α => x ∈ A)
  have hle : (F.filter (fun A : Set α => x ∉ A)).card ≤ (F.filter (fun A : Set α => x ∈ A)).card := by
    apply Finset.card_le_card_of_injOn (fun A : Set α => A ∪ {x})
    · intro A hA
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hA ⊢
      exact ⟨huc A hA.1 _ hx, by simp⟩
    · intro A hA B hB hAB
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hA hB
      have h1 : A ∪ {x} = B ∪ {x} := hAB
      ext y
      by_cases hy : y = x
      · subst hy; exact ⟨fun h => absurd h hA.2, fun h => absurd h hB.2⟩
      · have := congrArg (fun S : Set α => y ∈ S) h1
        simpa [hy] using this
  have : (F.filter (fun A : Set α => ¬ x ∈ A)).card = (F.filter (fun A : Set α => x ∉ A)).card := rfl
  convert (show F.card ≤ 2 * (F.filter (fun A : Set α => x ∈ A)).card by omega) using 3
