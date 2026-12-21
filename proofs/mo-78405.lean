import OMAStatements.S_mo_78405

namespace OMA.S_mo_78405

def kinkD : Diagram where
  n := 1
  outside := Equiv.swap ((0 : Fin 1), (0 : Fin 4)) ((0 : Fin 1), (3 : Fin 4)) *
    Equiv.swap ((0 : Fin 1), (1 : Fin 4)) ((0 : Fin 1), (2 : Fin 4))
  incoming := fun d => decide (d.2.val < 2)
  overInfo := fun _ => true
  resolution := fun _ => none

lemma kinkD_planar : kinkD.planarKnot := by
  unfold Diagram.planarKnot Diagram.oriented Diagram.knot faceCount
  decide

lemma kinkD_smooth_oriented : (kinkD.smooth (0 : Fin 1) false).oriented := by
  unfold Diagram.oriented
  decide

lemma kinkD_smooth_not_knot : ¬ (kinkD.smooth (0 : Fin 1) false).knot := by
  unfold Diagram.knot
  decide

end OMA.S_mo_78405

open OMA.S_mo_78405 in
theorem OMA.solution : type_of% @OMA.S_mo_78405.main := by
  rintro ⟨C, _, diagram, hknot, hall, hsm⟩
  obtain ⟨X, hX⟩ := hall kinkD kinkD_planar
  have h := hsm X
  have hk := fun Y => hknot Y
  generalize diagram X = E at h hX
  subst hX
  obtain ⟨Y, hY, _⟩ := h (0 : Fin 1) false rfl kinkD_smooth_oriented
  have := hknot Y
  rw [hY] at this
  exact kinkD_smooth_not_knot this
