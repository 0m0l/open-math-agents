import OMAStatements.S_mo_90421
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_90421.main := by
  intro C _ premises conclusion h hp
  apply CategoryTheory.NatTrans.ext
  funext x
  exact h x (fun e he => by
    have := hp e he
    unfold OMA.S_mo_90421.Equation.holds at this
    unfold OMA.S_mo_90421.Equation.atObj
    rw [this])
