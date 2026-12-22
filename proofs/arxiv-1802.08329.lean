import OMAStatements.S_arxiv_1802_08329
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08329.main := by
  intro R _ I m n i A
  unfold OMA.S_arxiv_1802_08329.fitting
  split_ifs with h
  · exact (Ideal.map_top _).symm
  · rw [Ideal.map_span]
    congr 1
    ext x
    simp only [OMA.S_arxiv_1802_08329.minors, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨r, c, rfl⟩
      refine ⟨(A.submatrix r c).det, ⟨r, c, rfl⟩, ?_⟩
      rw [RingHom.map_det]
      rfl
    · rintro ⟨y, ⟨r, c, rfl⟩, rfl⟩
      refine ⟨r, c, ?_⟩
      rw [RingHom.map_det]
      rfl
