import OMAReductions.R_oeis_a350755_R1_H1_R1

-- Step oeis-a350755.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a350755.R1.H1.R1
-- Credit: @survexman
-- H1 := ∀ m p : ℕ, m.Prime → p.Prime → p ∣ 10 ^ m - 1 → ¬ p ∣ 9 → m ∣ p - 1
-- Proof: the order of 10 in (ZMod p)ˣ divides the prime m; order 1 forces p ∣ 9,
-- so the order is m, and it divides p - 1 (Fermat).

theorem OMA.solution : OMA.R_oeis_a350755_R1_H1_R1.H1 := by
  intro m p hm hp hd h9
  have := Fact.mk hp
  have hpos : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h0 : ((10 ^ m - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have h1 : (10 : ZMod p) ^ m = 1 := by
    rw [Nat.cast_sub hpos] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hne : (10 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow hm.ne_zero] at h1
    exact zero_ne_one h1
  have hord : orderOf (10 : ZMod p) ∣ m := orderOf_dvd_of_pow_eq_one h1
  rcases (Nat.dvd_prime hm).1 hord with h | h
  · exfalso
    rw [orderOf_eq_one_iff] at h
    apply h9
    have : ((9 : ℕ) : ZMod p) = 0 := by
      have : (10 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h
      push_cast
      linear_combination this
    exact (ZMod.natCast_eq_zero_iff _ _).1 this
  · rw [← h]
    exact ZMod.orderOf_dvd_card_sub_one hne
