import OMAStatements.S_mo_247923
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Tactic.Module

theorem OMA.solution : type_of% @OMA.S_mo_247923.main := by
  intro A _ _ _ _
  constructor
  · intro p hp hsp
    dsimp only
    have hmul : ∀ z w : ℂ,
        1 + (z * w - 1) • p = (1 + (z - 1) • p) * (1 + (w - 1) • p) := by
      intro z w
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, hp]
      module
    refine ⟨by simp, hmul, fun z hz => ?_⟩
    have hstar : star (1 + (z - 1) • p) = 1 + (star z - 1) • p := by
      rw [star_add, star_one, star_smul, star_sub, star_one, hsp]
    have hzz : z * star z = 1 := by rw [mul_comm]; exact hz
    constructor
    · rw [hstar, ← hmul, hz, sub_self, zero_smul, add_zero]
    · rw [hstar, ← hmul, hzz, sub_self, zero_smul, add_zero]
  · intro p q _ _ hpq _ z
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, hpq, smul_zero, add_zero,
      smul_add, add_assoc]
