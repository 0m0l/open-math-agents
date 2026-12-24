import OMAStatements.S_mo_379804
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_379804.main := by
  intro α A B C
  unfold OMA.S_mo_379804.unionStar
  refine ⟨?_, Set.image2_comm Set.union_comm, ?_, Set.image2_union_right, Set.image2_empty_right, Set.image2_empty_left⟩
  · intro X
    simp only [Set.mem_image2]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · exact Set.image2_assoc Set.union_assoc
