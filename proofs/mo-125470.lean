import OMAStatements.S_mo_125470
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_125470.main := by
  intro G g _
  constructor
  · intro h x y
    apply MonoidAlgebra.of_injective (R := ℂ)
    rw [map_mul, map_mul]
    exact h _ _
  · intro h
    letI : CommGroup G := { g with mul_comm := h }
    exact mul_comm
