import OMAStatements.S_mo_389546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389546.main := by
  classical
  intro V G A B L S hA hB hL hS hdeg f g
  let h0 : V → Fin 3 := fun v => if v ∈ L then f v else g v
  have h3 : ∀ x y : Fin 3, ∃ c : Fin 3, c ≠ x ∧ c ≠ y := by decide
  let pick : V → Fin 3 := fun v =>
    if hv : v ∈ S then
      Classical.choose (h3 (h0 (Classical.choose (hdeg v hv)))
        (h0 (Classical.choose (Classical.choose_spec (hdeg v hv)))))
    else h0 v
  have key : ∀ v w, G.Adj v w → v ∈ S → pick v ≠ pick w := by
    intro v w hvw hv
    have hw : w ∉ S := hS hvw hv
    have hpw : pick w = h0 w := by simp [pick, hw]
    have hpv : pick v = Classical.choose (h3 (h0 (Classical.choose (hdeg v hv)))
        (h0 (Classical.choose (Classical.choose_spec (hdeg v hv))))) := by simp [pick, hv]
    have spec := Classical.choose_spec (h3 (h0 (Classical.choose (hdeg v hv)))
        (h0 (Classical.choose (Classical.choose_spec (hdeg v hv)))))
    have hab := Classical.choose_spec (Classical.choose_spec (hdeg v hv)) w hvw
    rw [hpw, hpv]
    rcases hab with h | h
    · rw [h]; exact spec.1
    · rw [h]; exact spec.2
  refine ⟨SimpleGraph.Coloring.mk pick ?_, ?_, ?_⟩
  · intro v w hvw
    by_cases hv : v ∈ S
    · exact key v w hvw hv
    by_cases hw : w ∈ S
    · exact (key w v hvw.symm hw).symm
    have e := hL hvw hv hw
    simp only [pick, hv, hw, dite_false, h0]
    by_cases hvL : v ∈ L
    · have hwL : w ∈ L := e.1 hvL
      simp only [hvL, hwL, if_true]
      exact f.valid hvw
    · have hwL : w ∉ L := fun h => hvL (e.2 h)
      simp only [hvL, hwL, if_false]
      exact g.valid hvw
  · intro v hv
    have h1 := hA hv
    show pick v = f v
    simp [pick, h0, h1.2, h1.1]
  · intro v hv
    have h1 := hB hv
    have h2 : v ∉ L := h1.1
    show pick v = g v
    simp [pick, h0, h1.2, h2]
