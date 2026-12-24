import OMAReductions.R_oeis_a350755_R1_H1_R1

/-!
Work in `ZMod p`. From `p ∣ 10 ^ m - 1` we get `10 ^ m = 1`, so `10 ≠ 0`, and `p ∤ 9` gives
`10 ≠ 1`. The order of `10` divides the prime `m` and is not `1`, so it equals `m`. By Fermat,
`10 ^ (p - 1) = 1`, hence the order `m` divides `p - 1`.
-/

theorem OMA.solution : OMA.R_oeis_a350755_R1_H1_R1.H1 := by
  intro m p hm hp hdvd h9
  have hp' : Fact p.Prime := ⟨hp⟩
  have h1 : (10 : ZMod p) ^ m = 1 := by
    have h : ((10 ^ m - 1 : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdvd
    rw [Nat.cast_sub (Nat.one_le_pow m 10 (by norm_num))] at h
    push_cast at h
    exact sub_eq_zero.mp h
  have h10 : (10 : ZMod p) ≠ 1 := by
    intro h
    apply h9
    have h9z : ((9 : ℕ) : ZMod p) = 0 := by
      have e : ((9 : ℕ) : ZMod p) = (10 : ZMod p) - 1 := by push_cast; ring
      rw [e, h, sub_self]
    exact (CharP.cast_eq_zero_iff (ZMod p) p 9).mp h9z
  have h0 : (10 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow hm.ne_zero] at h1
    exact zero_ne_one h1
  have hord : orderOf (10 : ZMod p) = m := by
    rcases (Nat.dvd_prime hm).mp (orderOf_dvd_of_pow_eq_one h1) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) h10
    · exact h
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
