import OMAStatements.S_mo_466066
open Finset

open OMA.S_mo_466066

theorem OMA.solution : type_of% @OMA.S_mo_466066.main := by
  classical
  intro d ι _ _ c e
  ext x
  let s := univ.image (term c e x)
  have hs : s.Nonempty := univ_nonempty.image _
  change s.max' hs = 0 ↔ x ∈ ⋃ i : ι,
    {x | (∀ j, term c e x j ≤ 0) ∧ term c e x i = 0}
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · intro h
    have hm := s.max'_mem hs
    rw [h] at hm
    obtain ⟨i, _, hi⟩ := mem_image.mp hm
    refine ⟨i, fun j => ?_, hi⟩
    rw [← h]
    exact s.le_max' _ (mem_image_of_mem _ (mem_univ j))
  · rintro ⟨i, h, hi⟩
    apply le_antisymm
    · apply s.max'_le
      intro j hj
      obtain ⟨k, _, rfl⟩ := mem_image.mp hj
      exact h k
    · rw [← hi]
      exact s.le_max' _ (mem_image_of_mem _ (mem_univ i))
