import OMAStatements.S_mo_229254
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_229254.main := by
  constructor
  · intro a1 a2 a3 a4 p q r h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    norm_num at h0 h1 h2 h3 h4 h5
    dsimp [OMA.S_mo_229254.P5]
    grind
  · intro a1 a2 a3 a4 a5 p q r s h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    norm_num at h0 h1 h2 h3 h4 h5 h6
    dsimp [OMA.S_mo_229254.P6]
    grind
