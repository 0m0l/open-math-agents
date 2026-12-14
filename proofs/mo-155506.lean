import OMAStatements.S_mo_155506
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155506.main) := by
  intro h
  have hc : OMA.S_mo_155506.y₁ * OMA.S_mo_155506.y₂ = OMA.S_mo_155506.y₂ * OMA.S_mo_155506.y₁ := by
    ext m
    simp only [Equiv.Perm.mul_apply, OMA.S_mo_155506.y₁, OMA.S_mo_155506.y₂, Equiv.coe_fn_mk]
    split_ifs <;> omega
  have hne : OMA.S_mo_155506.y₁ * OMA.S_mo_155506.s₁ ≠ OMA.S_mo_155506.s₁ * OMA.S_mo_155506.y₁ := by
    intro e
    have := congrArg (fun p : Equiv.Perm ℤ => p 0) e
    simp [Equiv.Perm.mul_apply, OMA.S_mo_155506.y₁, OMA.S_mo_155506.s₁] at this
  simp only [OMA.S_mo_155506.x₁, OMA.S_mo_155506.x₂, mul_add, add_mul, MonoidAlgebra.of_apply,
    MonoidAlgebra.single_mul_single, one_mul, hc, add_right_inj] at h
  exact hne ((MonoidAlgebra.single_left_inj one_ne_zero).1 h)
