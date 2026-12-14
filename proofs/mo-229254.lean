import OMAStatements.S_mo_229254
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229254.main := by
  refine ⟨?_, ?_⟩
  · intro a1 a2 a3 a4 p q r h
    have h0 := h 1
    have h1 := h (-1)
    have h2 := h 2
    have h3 := h (-2)
    have e1 : a1 = -p - r - 5 := by
      linear_combination (1/6) * h0 + (1/6) * h1 + (-1/24) * h2 + (-1/24) * h3
    have e2 : a2 = p * r + q - 9 := by
      linear_combination (-1/6) * h0 + (1/6) * h1 + (1/12) * h2 + (-1/12) * h3
    have e3 : a3 = -p - q * r - 9 := by
      linear_combination (-2/3) * h0 + (-2/3) * h1 + (1/24) * h2 + (1/24) * h3
    have e4 : a4 = q - r - 5 := by
      linear_combination (2/3) * h0 + (-2/3) * h1 + (-1/12) * h2 + (1/12) * h3
    subst e1 e2 e3 e4
    unfold OMA.S_mo_229254.P5
    ring
  · intro a1 a2 a3 a4 a5 p q r s h
    have h0 := h 1
    have h1 := h (-1)
    have h2 := h 2
    have h3 := h (-2)
    have h4 := h 3
    have e1 : a1 = -p - r - 6 := by
      linear_combination (-1/12) * h0 + (-1/24) * h1 + (1/24) * h2 + (1/120) * h3 + (-1/120) * h4
    have e2 : a2 = p * r + q + s - 15 := by
      linear_combination (-1/6) * h0 + (-1/6) * h1 + (1/24) * h2 + (1/24) * h3
    have e3 : a3 = -(p * s + q * r - 2) - 20 := by
      linear_combination (7/12) * h0 + (1/24) * h1 + (-7/24) * h2 + (1/24) * h3 + (1/24) * h4
    have e4 : a4 = -p + q * s - r - 15 := by
      linear_combination (2/3) * h0 + (2/3) * h1 + (-1/24) * h2 + (-1/24) * h3
    have e5 : a5 = q + s - 6 := by
      linear_combination (-1) * h0 + (1/2) * h1 + (1/4) * h2 + (-1/20) * h3 + (-1/30) * h4
    subst e1 e2 e3 e4 e5
    unfold OMA.S_mo_229254.P6
    ring
