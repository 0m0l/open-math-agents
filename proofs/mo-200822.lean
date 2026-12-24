import OMAStatements.S_mo_200822
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_200822

theorem OMA.solution : type_of% @OMA.S_mo_200822.main := by
  intro m n q hn d h
  simp only []
  rw [PMF.toOuterMeasure_uniformOfFinset_apply]
  have e : ∀ inst : DecidablePred (fun x => x ∈ {c | agrees d h c}),
      (@Finset.filter _ (fun x => x ∈ {c | agrees d h c}) inst (colorings m n q)) =
        ((colorings m n q).filter (agrees d h)) := by
    intro inst; ext x; simp
  rw [e]
  refine ⟨rfl, ?_⟩
  rw [ENNReal.div_pos_iff]
  simp [colorings]
