import OMAStatements.S_mo_371570
import Mathlib
-- Credit: @pankajarm

theorem OMA.disproof_aux_b4 : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371570.main) := by
  intro h
  have := h 1 1 [1] [2] (by norm_num) (by norm_num) (by simp) (by simp) (by simp)
  simp [OMA.S_mo_371570.connectedGW, OMA.S_mo_371570.disconnectedGW,
    OMA.S_mo_371570.hookCharacterProduct, OMA.S_mo_371570.hookCoefficient,
    OMA.S_mo_371570.vacuumCoefficient, OMA.S_mo_371570.profileFactor,
    OMA.disproof_aux_b4, Nat.factorial] at this
  norm_num at this
