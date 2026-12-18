import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R3

/-! For positive k, write D as m * (k - 1) plus a remainder.
The hypothesis places that remainder below m and determines its complement. -/

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3.H1 := by
  rintro m D q (_ | k) hm hq h
  · grind
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_mul_le_mul_left
    (show q * (m * k) ≤ q * D by grind [Nat.mul_le_mul_left m hq]) (by omega))
  have : q * r + m = q * m + 1 := by grind
  simp [Nat.mod_eq_of_lt (Nat.lt_of_mul_lt_mul_left (by omega : q * r < q * m)), Nat.mul_sub] <;> omega
