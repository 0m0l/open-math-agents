import OMAStatements.S_mo_439692
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_439692.main := by
  refine ⟨0, ⟨Polynomial.leval 0, Polynomial.leval 0 + (Polynomial.leval 0).comp Polynomial.derivative,
    (Polynomial.leval 0), fun p => ?_⟩, fun p => ?_, ?_⟩
  · simp
  · simp
  · rintro ⟨q, _, hq⟩
    have h1 := hq X
    have h2 := hq (X ^ 2)
    simp at h1 h2
    rw [← h1] at h2
    norm_num at h2
