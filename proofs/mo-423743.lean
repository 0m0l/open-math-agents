import OMAStatements.S_mo_423743

theorem OMA.solution : type_of% @OMA.S_mo_423743.main := by
  intro K I _ roots a b A B
  have lift (c t : K) (h : c * t ^ 2 = 0) : c * t = 0 := by
    rw [sq, ← mul_assoc] at h
    exact (mul_eq_zero.mp h).elim id (fun ht => by rw [ht, mul_zero])
  constructor
  · intro reg u v hu hv h
    obtain ⟨y, rfl⟩ := roots u
    obtain ⟨z, rfl⟩ := roots v
    obtain ⟨_, rfl, rfl⟩ := reg 0 y z (by simp [hu, hv]) rfl (lift a y hu) (lift b z hv) h
    simp
  · intro lin x y z _ hx hy hz h
    have h' := lin (y^2) (z^2) (by rw [sq, ← mul_assoc, hy, zero_mul])
      (by rw [sq, ← mul_assoc, hz, zero_mul]) h
    exact ⟨hx, eq_zero_of_pow_eq_zero h'.1, eq_zero_of_pow_eq_zero h'.2⟩
