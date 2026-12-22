import OMAStatements.S_mo_105713
import Mathlib

-- Problem: mo-105713
-- Upstream: https://mathoverflow.net/questions/105713
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open UpperHalfPlane MatrixGroups Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105713.main) := by
  intro h
  have ht : OMA.S_mo_105713.IsHecke 12 1 1 := by
    intro f m
    simp
  have hs := h 12 1 Nat.one_pos 1 ht
  have hr : Module.rank ℂ (ModularForm 𝒮ℒ 12) = 2 := by
    simpa [Nat.ModEq] using ModularForm.dimension_level_one 12 (by decide)
  have hd : Module.finrank ℂ (ModularForm 𝒮ℒ 12) = 2 := by
    simp [Module.finrank, hr]
  rw [LinearMap.charpoly_one, hd] at hs
  have hu : ¬ IsUnit (X - 1 : ℂ[X]) := by
    simpa using not_isUnit_X_sub_C (1 : ℂ)
  exact (by decide : (2 : ℕ) ≠ 1) (hs.of_pow hu two_ne_zero).2
