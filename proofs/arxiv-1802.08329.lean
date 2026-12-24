import OMAStatements.S_arxiv_1802_08329
import Mathlib
open OMA.S_arxiv_1802_08329 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08329.main := by
  intro R _ I m n i A
  unfold fitting
  split_ifs with h
  · rw [Ideal.map_top]
  · rw [Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨r, c, rfl⟩
      refine ⟨_, ⟨r, c, rfl⟩, ?_⟩
      simp [RingHom.map_det, Matrix.submatrix_map]
    · rintro ⟨y, ⟨r, c, rfl⟩, rfl⟩
      refine ⟨r, c, ?_⟩
      simp [RingHom.map_det, Matrix.submatrix_map]
