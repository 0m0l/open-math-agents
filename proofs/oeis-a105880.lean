import OMAStatements.S_oeis_a105880
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a105880.main := by
  unfold OMA.S_oeis_a105880.primitive
  intro p hp
  have := Fact.mk hp
  have hp2 := hp.two_le
  rw [show (-8 : ZMod p) = (-2) ^ 3 by norm_num, orderOf_pow' _ three_ne_zero]
  by_cases hne : (-2 : ZMod p) = 0
  · obtain rfl : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast neg_eq_zero.1 hne))
    rw [hne, orderOf_zero]
    decide
  have h2 : p ≠ 2 := fun h => hne (by
    rw [neg_eq_zero]; exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).2 (h ▸ dvd_rfl))
  have hdvd := ZMod.orderOf_dvd_card_sub_one hne
  have hq : IsSquare (-2 : ZMod p) → orderOf (-2 : ZMod p) ≤ p / 2 := fun h =>
    Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one ((ZMod.euler_criterion p hne).1 h))
  have h3 : orderOf (-2 : ZMod p) = p - 1 → p ≠ 3 := by
    rintro ho rfl
    simp [show (-2 : ZMod 3) = 1 from rfl] at ho
  rw [ZMod.exists_sq_eq_neg_two_iff h2] at hq
  have h30 : p ≠ 3 → p % 3 ≠ 0 := fun h h0 =>
    h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h0)).symm
  have hodd := hp.eq_two_or_odd.resolve_left h2
  generalize orderOf (-2 : ZMod p) = o at *
  have hle := Nat.le_of_dvd (by omega) hdvd
  have hpos : 0 < o := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hiff : o / o.gcd 3 = p - 1 ↔ o = p - 1 ∧ p % 3 ≠ 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).1 (Nat.gcd_dvd_right o 3) with g | g
    · have : ¬ 3 ∣ o := fun h => by simp [Nat.gcd_eq_right h] at g
      rw [g, Nat.div_one]
      constructor <;> intro h <;> omega
    · have : 3 ∣ o := g ▸ Nat.gcd_dvd_left o 3
      rw [g]
      constructor <;> intro h <;> omega
  refine ⟨hiff, fun h => ?_⟩
  obtain ⟨ho, h31⟩ := hiff.1 h
  have h0 := h30 (h3 ho)
  by_cases c : p % 8 = 1 ∨ p % 8 = 3
  · have := hq c
    omega
  · have e8 : p % 8 = p % 24 % 8 := by omega
    have e3 : p % 3 = p % 24 % 3 := by omega
    have e2 : p % 2 = p % 24 % 2 := by omega
    have := Nat.mod_lt p (show 0 < 24 by norm_num)
    rw [e8] at c
    rw [e3] at h31 h0
    rw [e2] at hodd
    clear hiff h hq hdvd e8 e3 e2 h30
    generalize p % 24 = r at *
    interval_cases r <;> simp_all
