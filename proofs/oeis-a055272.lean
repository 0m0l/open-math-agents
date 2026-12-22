import OMAStatements.S_oeis_a055272

/- De Koninck and Mercier's period formula, first proved here in #25154.
   Eiver Rodríguez observed on A055272 that the order lifts from modulus 7.
   Writing 10^6 as 1 + 7 * 142857 identifies the order of the sixth power
   directly, since 142857 is a unit modulo 7. -/

open OMA.S_oeis_a055272

theorem OMA.solution : type_of% @OMA.S_oeis_a055272.main := by
  rintro (_ | n) hn
  · omega
  have base : orderOf (10 : ZMod 7) = 6 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, ?_⟩
    intro m hm hpos
    interval_cases m <;> decide
  have red := orderOf_map_dvd
    (ZMod.castHom (dvd_pow_self 7 (Nat.succ_ne_zero n)) (ZMod 7)).toMonoidHom
    (10 : ZMod (7 ^ (n + 1)))
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_ofNat, base] at red
  have lift := ZMod.orderOf_one_add_mul_prime (p := 7) (by decide) (by decide)
    142857 (by decide) n
  have eqn : (10 : ZMod (7 ^ (n + 1))) ^ 6 = 1 + (7 : ℕ) * (142857 : ℤ) := by
    norm_num
  rw [← eqn, orderOf_pow_of_dvd (by decide) red] at lift
  have h := Nat.div_mul_cancel red
  rw [lift] at h
  simp [period, a]
  omega

