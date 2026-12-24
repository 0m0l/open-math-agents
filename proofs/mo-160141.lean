import OMAStatements.S_mo_160141
import Mathlib.Algebra.Module.Equiv.Basic

open OMA.S_mo_160141

theorem OMA.solution : type_of% @OMA.S_mo_160141.main := by
  intro R L _ _ _
  constructor
  · intro c
    unfold rescaledBracket
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intros
      rw [add_lie, smul_add]
    · intros
      rw [lie_add, smul_add]
    · intro r x y
      rw [smul_lie, smul_comm c r]
    · intro r x y
      rw [lie_smul, smul_comm c r]
    · intro x
      rw [lie_self, smul_zero]
    · intro x y z
      simp only [lie_smul, ← smul_add, lie_jacobi, smul_zero]
  · intro u
    refine ⟨LinearEquiv.smulOfUnit u⁻¹, ?_⟩
    intro x y
    change (↑(u⁻¹) : R) • ⁅x, y⁆ = (u : R) • ⁅(↑(u⁻¹) : R) • x, (↑(u⁻¹) : R) • y⁆
    rw [smul_lie, lie_smul, smul_smul (u : R), Units.mul_inv, one_smul]
