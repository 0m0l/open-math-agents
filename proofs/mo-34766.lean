import OMAStatements.S_mo_34766

theorem OMA.solution : type_of% @OMA.S_mo_34766.main := by
  intro G inst
  constructor
  · constructor
    · intro h
      refine ⟨{ toFun := fun p => p.1 * p.2
                map_one' := one_mul (1 : G)
                map_mul' := ?_ }, fun _ => rfl⟩
      intro p q
      change (p.1 * q.1) * (p.2 * q.2) = (p.1 * p.2) * (q.1 * q.2)
      rw [mul_assoc, ← mul_assoc q.1, h q.1 p.2, mul_assoc, mul_assoc]
    · rintro ⟨m, hm⟩ x y
      have e := m.map_mul (1, y) (x, 1)
      simpa only [hm, Prod.fst_mul, Prod.snd_mul, one_mul, mul_one] using e
  · constructor
    · intro h
      exact ⟨{ toFun := fun x => x⁻¹
               map_one' := inv_one
               map_mul' := fun x y => (mul_inv_rev x y).trans (h _ _) }, fun _ => rfl⟩
    · rintro ⟨i, hi⟩ x y
      have e := i.map_mul y⁻¹ x⁻¹
      simpa only [hi, mul_inv_rev, inv_inv] using e
