import OMAStatements.S_mo_415081

/-!
Source: https://mathoverflow.net/questions/415081
Credit: @Kay0k1

A finite evaluation method for closed equational reasoning with addition, multiplication and exponentiation. Parity is compositional once a zero flag is tracked, even for arbitrary nesting and zero exponents. This is a fragment, not internal EA consistency.
-/

open OMA.S_mo_415081

theorem OMA.solution : type_of% @OMA.S_mo_415081.main := by
  rintro a b c d ⟨ha,pa⟩ ⟨hb,pb⟩
  refine ⟨⟨by omega, by omega⟩, ⟨by simp [mul_eq_zero,ha,hb], ?_⟩, ?_⟩
  · rw [Nat.mul_mod, Nat.mul_mod c, pa,pb]
  · by_cases z : b = 0
    · simp [z,hb.mp z]
    have w : d ≠ 0 := mt hb.mpr z
    constructor
    · simp [pow_eq_zero_iff,z,w,ha]
    · rw [Nat.pow_mod, Nat.pow_mod c, pa]
      have k : c%2 = 0 ∨ c%2 = 1 := by omega
      rcases k with k | k <;> simp [k,z,w]
