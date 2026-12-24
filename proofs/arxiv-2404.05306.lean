import OMAStatements.S_arxiv_2404_05306
import Mathlib

open OMA.S_arxiv_2404_05306 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05306.main := by
  intro n k m E _ _ i j K _ _ _ _ f _ hdet
  have key : ∀ t : Parameters E → ℝ,
      ((covariance t).submatrix (Fin.cons i K) (Fin.cons j K)).det
        = ∏ l, MvPolynomial.eval t (f l) := by
    intro t
    rw [← map_prod, ← hdet, RingHom.map_det]
    rfl
  ext A
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨hPD, ⟨t, rfl⟩, h0⟩
    rw [key, Finset.prod_eq_zero_iff] at h0
    obtain ⟨l, -, hl⟩ := h0
    exact ⟨⟨l, t, hl, rfl⟩, hPD⟩
  · rintro ⟨⟨l, t, hl, rfl⟩, hPD⟩
    refine ⟨hPD, ⟨t, rfl⟩, ?_⟩
    rw [key]
    exact Finset.prod_eq_zero (Finset.mem_univ l) hl
