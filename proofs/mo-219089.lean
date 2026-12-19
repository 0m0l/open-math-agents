import OMAStatements.S_mo_219089

open OMA.S_mo_219089

/-- Right multiplication by the shift pairs the two sets of roots. -/
theorem OMA.solution : type_of% @OMA.S_mo_219089.main := by
  intro n k _ _ p
  let s := indexShift n k
  have square_eq (q : Equiv.Perm (ZMod n)) :
      (q * s) ^ 2 = shiftProduct k q * s := by
    simp only [pow_two, shiftProduct, s, mul_assoc]
  let e : {q : Equiv.Perm (ZMod n) // shiftProduct k q = p} ≃
      {r : Equiv.Perm (ZMod n) // r ^ 2 = p * s} :=
    { toFun := fun q ↦ ⟨q.val * s, by rw [square_eq, q.property]⟩
      invFun := fun r ↦ ⟨r.val * s⁻¹, by
        apply mul_right_cancel (b := s)
        rw [← square_eq, inv_mul_cancel_right, r.property]⟩
      left_inv := fun q ↦ Subtype.ext (mul_inv_cancel_right q.val s)
      right_inv := fun r ↦ Subtype.ext (inv_mul_cancel_right r.val s) }
  exact ⟨e, fun _ ↦ rfl, fun _ ↦ rfl⟩
