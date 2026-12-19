import OMAStatements.S_mo_264483
import Mathlib.Tactic.Ring

open OMA.S_mo_264483

theorem OMA.solution : type_of% @OMA.S_mo_264483.main := by
  intro R _
  have hscale : ∀ (A : Matrix (Fin 2) (Fin 2) R) (v w : Fin 2 → R),
      areaForm (A.mulVec v) (A.mulVec w) = A.det * areaForm v w := by
    intro A v w
    simp [areaForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  refine ⟨hscale, fun A => ⟨fun h => ?_, fun hdet v w => ?_⟩, fun A v w => ?_⟩
  · have h01 := h (Pi.single 0 1) (Pi.single 1 1)
    rw [hscale] at h01
    simpa [areaForm] using h01
  · rw [hscale, hdet, one_mul]
  · rw [hscale, A.prop, one_mul]
