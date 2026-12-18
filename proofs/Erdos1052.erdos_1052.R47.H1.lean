import OMAReductions.R_Erdos1052_erdos_1052_R47
import Mathlib

-- Step Erdos1052.erdos_1052.R47.H1 by faddat (claude-code, claude-opus-5-5)
-- phi18 = x^6 - x^3 + 1: 1 + x^9 = (1 + x^3) phi18, phi18 = (1 + x^3)(x^3 - 2) + 3, and modulo a
-- prime r other than 3 dividing phi18 the element -x has order exactly 9, so 18 divides r - 1.

namespace O6e1052r47

theorem cast_phi {R : Type*} [CommRing R] (x : ℕ) (hx : 1 ≤ x) :
    (((x ^ 3 - 1) * x ^ 3 + 1 : ℕ) : R) = (x : R) ^ 6 - (x : R) ^ 3 + 1 := by
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow 3 x hx)]
  push_cast
  ring

theorem factor (x : ℕ) (hx : 1 ≤ x) : 1 + x ^ 9 = (1 + x ^ 3) * ((x ^ 3 - 1) * x ^ 3 + 1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul, cast_phi x hx]
  push_cast
  ring

theorem gcd3 (x : ℕ) (hx : 1 ≤ x) : Nat.gcd (1 + x ^ 3) ((x ^ 3 - 1) * x ^ 3 + 1) ∣ 3 := by
  have h1n := Nat.gcd_dvd_left (1 + x ^ 3) ((x ^ 3 - 1) * x ^ 3 + 1)
  have h2n := Nat.gcd_dvd_right (1 + x ^ 3) ((x ^ 3 - 1) * x ^ 3 + 1)
  generalize Nat.gcd (1 + x ^ 3) ((x ^ 3 - 1) * x ^ 3 + 1) = g at h1n h2n ⊢
  have h1 := Int.natCast_dvd_natCast.mpr h1n
  have h2 := Int.natCast_dvd_natCast.mpr h2n
  rw [cast_phi x hx] at h2
  push_cast at h1
  have h3 := dvd_sub h2 (dvd_mul_of_dvd_left h1 ((x : ℤ) ^ 3 - 2))
  have : ((x : ℤ) ^ 6 - (x : ℤ) ^ 3 + 1) - (1 + (x : ℤ) ^ 3) * ((x : ℤ) ^ 3 - 2) = ((3 : ℕ) : ℤ) := by
    push_cast; ring
  rw [this] at h3
  exact Int.natCast_dvd_natCast.mp h3

theorem not9 (x : ℕ) (hx : 1 ≤ x) : ¬ 9 ∣ (x ^ 3 - 1) * x ^ 3 + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff _ 9).mpr h
  rw [cast_phi x hx] at h'
  revert h'
  generalize (x : ZMod 9) = y
  revert y
  decide +kernel

theorem ord (x r : ℕ) (hx : 1 ≤ x) (hr : r.Prime) (h3 : r ≠ 3)
    (hd : r ∣ (x ^ 3 - 1) * x ^ 3 + 1) : r % 18 = 1 ∧ 19 ≤ r := by
  haveI := Fact.mk hr
  have h0 := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  rw [cast_phi x hx] at h0
  have hy9 : (-(x : ZMod r)) ^ 9 = 1 := by
    linear_combination (-(x : ZMod r) ^ 3 - 1) * h0
  have hy3 : ¬ (-(x : ZMod r)) ^ 3 ^ 1 = 1 := by
    intro h
    rw [pow_one] at h
    have h33 : ((3 : ℕ) : ZMod r) = 0 := by
      push_cast
      linear_combination h0 + ((x : ZMod r) ^ 3 - 2) * h
    exact h3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ r).mp h33))
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf (-(x : ZMod r)) = 3 ^ (1 + 1) :=
    orderOf_eq_prime_pow hy3 (by rw [show (3 : ℕ) ^ (1 + 1) = 9 by norm_num]; exact hy9)
  have hne : (-(x : ZMod r)) ≠ 0 := by
    intro h
    rw [h] at hy9
    simp at hy9
  have hdvd := ZMod.orderOf_dvd_card_sub_one hne
  rw [hord] at hdvd
  norm_num at hdvd
  have hr2 : r ≠ 2 := by
    rintro rfl
    norm_num at hdvd
  have hodd := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  have := hr.two_le
  omega

theorem exists_r (x : ℕ) (hx : 2 ≤ x) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (x ^ 3 - 1) * x ^ 3 + 1 ∧ r % 18 = 1 ∧ 19 ≤ r := by
  have hx3 : 8 ≤ x ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ x ^ 3 := Nat.pow_le_pow_left hx 3
  have hbig : 57 ≤ (x ^ 3 - 1) * x ^ 3 + 1 := by
    have : 7 * 8 ≤ (x ^ 3 - 1) * x ^ 3 := Nat.mul_le_mul (by omega) hx3
    omega
  have h9 := not9 x (by omega)
  suffices h : ∃ r : ℕ, r.Prime ∧ r ∣ (x ^ 3 - 1) * x ^ 3 + 1 ∧ r ≠ 3 by
    obtain ⟨r, hr, hd, h3⟩ := h
    exact ⟨r, hr, hd, ord x r (by omega) hr h3 hd⟩
  generalize (x ^ 3 - 1) * x ^ 3 + 1 = m at hbig h9 ⊢
  by_cases h3 : 3 ∣ m
  · obtain ⟨m', rfl⟩ := h3
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (n := m') (by omega)
    refine ⟨r, hr, dvd_mul_of_dvd_right hd 3, ?_⟩
    rintro rfl
    exact h9 (by rw [show 9 = 3 * 3 by norm_num]; exact Nat.mul_dvd_mul_left 3 hd)
  · obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
    exact ⟨r, hr, hd, by rintro rfl; exact h3 hd⟩

end O6e1052r47

open O6e1052r47 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R47.H1 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · dsimp only
    exact ⟨factor x hx, gcd3 x hx, not9 x hx, fun r hr h3 hd => ord x r hx hr h3 hd,
      fun h2 => exists_r x h2⟩
  · intro n hn hP p hp h9
    obtain ⟨t, ht⟩ := h9
    have hpp := Nat.prime_of_mem_primeFactors hp
    have ha : 1 ≤ n.factorization p :=
      hpp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hy : 2 ≤ p ^ t := by
      calc 2 ≤ p := hpp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ t := Nat.pow_le_pow_right hpp.pos (by omega)
    obtain ⟨r, hr, hd, h18, h19⟩ := exists_r (p ^ t) hy
    have hpow : 1 + p ^ n.factorization p =
        (1 + (p ^ t) ^ 3) * (((p ^ t) ^ 3 - 1) * (p ^ t) ^ 3 + 1) := by
      rw [← factor (p ^ t) (by omega), ht]
      ring
    have hrd : r ∣ 1 + p ^ n.factorization p := by
      rw [hpow]; exact dvd_mul_of_dvd_right hd _
    have hfac : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← hP]; exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rcases (Nat.Prime.dvd_mul hr).mp (dvd_trans hrd hfac) with h | h
    · have := Nat.le_of_dvd (by norm_num) h
      omega
    · exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, h, hn.ne'⟩, h18, h19, hrd⟩
