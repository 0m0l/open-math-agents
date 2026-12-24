import OMAStatements.S_mo_258659

open OMA.S_mo_258659

theorem OMA.solution : type_of% @OMA.S_mo_258659.main := by
  constructor
  · intro B _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y z
      simp only [dualMul, mul_assoc, mul_add, add_mul, add_assoc]
    · intro x
      simp only [dualMul, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, and_self]
    · intro x y z
      simp only [dualMul, mul_add]
      ext
      · rfl
      · simp only [add_assoc, add_left_comm]
    · intro x y z
      simp only [dualMul, add_mul]
      ext
      · rfl
      · simp only [add_assoc, add_left_comm]
    · simp only [dualMul, zero_mul, mul_zero, add_zero]
  · intro G F _ _ φ σ hσ
    constructor
    · intro t a
      rw [MonoidHom.mem_ker]
      simp only [cocycle, map_mul, map_inv, hσ, mul_inv_cancel]
    · intro t a b
      simp only [cocycle, map_mul, mul_assoc, inv_mul_cancel_left]
