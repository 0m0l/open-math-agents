import OMAReductions.R_wp_frankl_conjecture_R2
import Mathlib

namespace WpFranklR2H1

private theorem solve_H1 : OMA.R_wp_frankl_conjecture_R2.H1 := by
  rintro α F hclosed _ ⟨x, hxF⟩
  refine ⟨x, ?_⟩
  letI : DecidablePred (fun A : Set α => x ∈ A) := fun _ => Classical.propDecidable _
  have hpart : (F.filter (fun A => x ∈ A)).card + (F.filter (fun A => x ∉ A)).card = F.card :=
    Finset.card_filter_add_card_filter_not (s := F) (p := fun A => x ∈ A)
  have hle : (F.filter (fun A => x ∉ A)).card ≤ (F.filter (fun A => x ∈ A)).card := by
    refine Finset.card_le_card_of_injOn (fun A => A ∪ {x}) ?_ ?_
    · intro A hA
      rw [Finset.mem_coe, Finset.mem_filter] at hA ⊢
      exact ⟨hclosed A hA.1 {x} hxF, Set.mem_union_right A (Set.mem_singleton x)⟩
    · intro A hA B hB hAB
      dsimp only at hAB
      rw [Finset.mem_coe, Finset.mem_filter] at hA hB
      ext y
      constructor
      · intro hyA
        have hy : y ∈ B ∪ {x} := by rw [← hAB]; exact Set.mem_union_left {x} hyA
        rcases hy with hyB | hyx
        · exact hyB
        · exfalso
          rw [Set.mem_singleton_iff] at hyx
          exact hA.2 (hyx ▸ hyA)
      · intro hyB
        have hy : y ∈ A ∪ {x} := by rw [hAB]; exact Set.mem_union_left {x} hyB
        rcases hy with hyA | hyx
        · exact hyA
        · exfalso
          rw [Set.mem_singleton_iff] at hyx
          exact hB.2 (hyx ▸ hyB)
  change F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card
  omega

end WpFranklR2H1

theorem OMA.solution : OMA.R_wp_frankl_conjecture_R2.H1 :=
  WpFranklR2H1.solve_H1
