import OMAStatements.S_mo_171634

open Matrix OMA.S_mo_171634

-- simp computes the entries of (weyl a b)ᴴ * weyl a' b' directly; the trace for a = a' is a character
-- sum closed by AddChar.sum_mulShift via convert.
theorem OMA.solution : type_of% @OMA.S_mo_171634.main := fun n _ U hU => by
  refine ⟨fun p => mul_mem hU ?_, fun ⟨a, b⟩ ⟨a', b'⟩ => ?_⟩
  · rw [mem_unitaryGroup_iff']; ext i j
    simp +contextual [one_apply, mul_apply, weyl, apply_ite, ite_mul, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, eq_comm]
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc Uᴴ, ← star_eq_conjTranspose U, Unitary.star_mul_self_of_mem hU, one_mul]
  obtain rfl | h := eq_or_ne a a' <;> simp [trace, mul_apply, weyl, apply_ite star, ite_mul, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, *, Ne.symm]
  convert AddChar.sum_mulShift (b' - b) (ZMod.isPrimitive_stdAddChar n) using 4
  ring
  simp [sub_eq_zero, eq_comm]
