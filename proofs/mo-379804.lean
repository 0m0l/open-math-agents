import OMAStatements.S_mo_379804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379804.main := by
  intro α A B C
  unfold OMA.S_mo_379804.unionStar
  refine ⟨fun X => ?_, ?_, ?_, Set.image2_union_right, Set.image2_empty_right, Set.image2_empty_left⟩
  · simp only [Set.mem_image2]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rw [Set.image2_swap]; simp only [Set.union_comm]
  · exact Set.image2_assoc (fun a b c => Set.union_assoc a b c)
