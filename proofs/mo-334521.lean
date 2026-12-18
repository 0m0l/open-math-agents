import OMAStatements.S_mo_334521
import Mathlib

open OMA.S_mo_334521


theorem OMA.solution : type_of% @OMA.S_mo_334521.main := by
  intro f l
  have e : ∀ x, osc f l x = osc f 0 (x + l) := by
    intro x; unfold osc; congr 1; funext y; rw [show y*x+l*y = y*(x+l)+0*y by ring]
  simp_rw [e]
  exact MeasureTheory.integral_add_right_eq_self (fun x => ‖osc f 0 x‖) l
