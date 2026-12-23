import OMAReductions.R_oeis_a328375_R1_H3_R1

-- Credit: @manolosake

private theorem order_five_pow (d : ℕ) : orderOf (2 : ZMod (5 ^ (d + 1))) = 4 * 5 ^ d := by
  have ofive : orderOf (2 : ZMod 5) = 4 := by
    apply (orderOf_eq_iff (by decide : 0 < 4)).2
    refine ⟨by decide, ?_⟩
    intro m hm hm'
    interval_cases m <;> decide
  let f := ZMod.castHom (dvd_pow_self 5 (by omega : d + 1 ≠ 0)) (ZMod 5)
  have div4 : 4 ∣ orderOf (2 : ZMod (5 ^ (d + 1))) := by
    have hd := orderOf_map_dvd f.toMonoidHom (2 : ZMod (5 ^ (d + 1)))
    simpa only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_ofNat, ofive] using hd
  have h16 : orderOf ((2 : ZMod (5 ^ (d + 1))) ^ 4) = 5 ^ d := by
    have h := ZMod.orderOf_one_add_mul_prime (p := 5) (by decide) (by decide) 3 (by norm_num) d
    convert h using 2
    norm_num
  have hx := orderOf_pow_of_dvd (x := (2 : ZMod (5 ^ (d + 1)))) (by decide : (4 : ℕ) ≠ 0) div4
  rw [h16] at hx
  rw [hx]
  exact (Nat.mul_div_cancel' div4).symm

theorem OMA.solution : OMA.R_oeis_a328375_R1_H3_R1.H1 := by
  intro d i j hi hj
  have hfin : IsOfFinOrder (2 : ZMod (5 ^ (d + 1))) :=
    orderOf_pos_iff.mp (by rw [order_five_pow]; positivity)
  have h5 : 2 ^ i ≡ 2 ^ j [MOD 5 ^ (d + 1)] ↔ i ≡ j [MOD 4 * 5 ^ d] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [Nat.cast_pow, Nat.cast_ofNat, order_five_pow] using
      (hfin.pow_eq_pow_iff_modEq (n := i) (m := j))
  have h2 : 2 ^ i ≡ 2 ^ j [MOD 2 ^ (d + 1)] :=
    (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hi)).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hj)).symm
  have hc := (show Nat.Coprime 2 5 by decide).pow (d + 1) (d + 1)
  rw [show (10 : ℕ) ^ (d + 1) = 2 ^ (d + 1) * 5 ^ (d + 1) by rw [← mul_pow]; rfl,
      ← Nat.modEq_and_modEq_iff_modEq_mul hc]
  exact ⟨fun v => h5.mp v.2, fun v => ⟨h2, h5.mpr v⟩⟩
