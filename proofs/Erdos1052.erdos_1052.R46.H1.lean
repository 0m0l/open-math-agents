import OMAReductions.R_Erdos1052_erdos_1052_R46
import Mathlib

-- Step Erdos1052.erdos_1052.R46.H1 by faddat (claude-code, claude-opus-5-5)
-- phi14 = x^6 - x^5 + x^4 - x^3 + x^2 - x + 1: 1 + x^7 = (1 + x) phi14, phi14 = (1 + x) Q + 7, and
-- modulo a prime r other than 7 dividing phi14 the element -x has order exactly 7, so 14 divides r - 1.

namespace O6e1052r46

theorem cast_phi {R : Type*} [CommRing R] (x : ℕ) (hx : 1 ≤ x) :
    (((x - 1) * (x ^ 5 + x ^ 3 + x) + 1 : ℕ) : R) =
      (x : R) ^ 6 - (x : R) ^ 5 + (x : R) ^ 4 - (x : R) ^ 3 + (x : R) ^ 2 - (x : R) + 1 := by
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hx]
  push_cast
  ring

theorem factor (x : ℕ) (hx : 1 ≤ x) : 1 + x ^ 7 = (1 + x) * ((x - 1) * (x ^ 5 + x ^ 3 + x) + 1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul, cast_phi x hx]
  push_cast
  ring

theorem gcd7 (x : ℕ) (hx : 1 ≤ x) : Nat.gcd (1 + x) ((x - 1) * (x ^ 5 + x ^ 3 + x) + 1) ∣ 7 := by
  have h1n := Nat.gcd_dvd_left (1 + x) ((x - 1) * (x ^ 5 + x ^ 3 + x) + 1)
  have h2n := Nat.gcd_dvd_right (1 + x) ((x - 1) * (x ^ 5 + x ^ 3 + x) + 1)
  generalize Nat.gcd (1 + x) ((x - 1) * (x ^ 5 + x ^ 3 + x) + 1) = g at h1n h2n ⊢
  have h1 := Int.natCast_dvd_natCast.mpr h1n
  have h2 := Int.natCast_dvd_natCast.mpr h2n
  rw [cast_phi x hx] at h2
  push_cast at h1
  have h3 := dvd_sub h2 (dvd_mul_of_dvd_left h1
    ((x : ℤ) ^ 5 - 2 * (x : ℤ) ^ 4 + 3 * (x : ℤ) ^ 3 - 4 * (x : ℤ) ^ 2 + 5 * (x : ℤ) - 6))
  have : ((x : ℤ) ^ 6 - (x : ℤ) ^ 5 + (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - (x : ℤ) + 1) -
      (1 + (x : ℤ)) * ((x : ℤ) ^ 5 - 2 * (x : ℤ) ^ 4 + 3 * (x : ℤ) ^ 3 - 4 * (x : ℤ) ^ 2 +
        5 * (x : ℤ) - 6) = ((7 : ℕ) : ℤ) := by
    push_cast; ring
  rw [this] at h3
  exact Int.natCast_dvd_natCast.mp h3

theorem not49 (x : ℕ) (hx : 1 ≤ x) : ¬ 49 ∣ (x - 1) * (x ^ 5 + x ^ 3 + x) + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff _ 49).mpr h
  rw [cast_phi x hx] at h'
  revert h'
  generalize (x : ZMod 49) = y
  revert y
  decide +kernel

theorem ord (x r : ℕ) (hx : 1 ≤ x) (hr : r.Prime) (h7 : r ≠ 7)
    (hd : r ∣ (x - 1) * (x ^ 5 + x ^ 3 + x) + 1) : r % 14 = 1 ∧ 29 ≤ r := by
  haveI := Fact.mk hr
  have h0 := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  rw [cast_phi x hx] at h0
  have hy7 : (-(x : ZMod r)) ^ 7 = 1 := by
    linear_combination (-(x : ZMod r) - 1) * h0
  have hy1 : (-(x : ZMod r)) ≠ 1 := by
    intro h
    have h77 : ((7 : ℕ) : ZMod r) = 0 := by
      have hx' : (x : ZMod r) = -1 := by linear_combination -h
      rw [hx'] at h0
      push_cast
      linear_combination h0
    exact h7 ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp
      ((ZMod.natCast_eq_zero_iff _ r).mp h77))
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hord : orderOf (-(x : ZMod r)) = 7 := orderOf_eq_prime hy7 hy1
  have hne : (-(x : ZMod r)) ≠ 0 := by
    intro h
    rw [h] at hy7
    simp at hy7
  have hdvd := ZMod.orderOf_dvd_card_sub_one hne
  rw [hord] at hdvd
  have hr2 : r ≠ 2 := by
    rintro rfl
    norm_num at hdvd
  have h15 : r ≠ 15 := by
    rintro rfl
    norm_num at hr
  have hodd := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  have := hr.two_le
  omega

theorem exists_r (x : ℕ) (hx : 2 ≤ x) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (x - 1) * (x ^ 5 + x ^ 3 + x) + 1 ∧ r % 14 = 1 ∧ 29 ≤ r := by
  have h5 : 32 ≤ x ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ x ^ 5 := Nat.pow_le_pow_left hx 5
  have h3 : 8 ≤ x ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ x ^ 3 := Nat.pow_le_pow_left hx 3
  have hbig : 43 ≤ (x - 1) * (x ^ 5 + x ^ 3 + x) + 1 := by
    have : 1 * 42 ≤ (x - 1) * (x ^ 5 + x ^ 3 + x) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h49 := not49 x (by omega)
  suffices h : ∃ r : ℕ, r.Prime ∧ r ∣ (x - 1) * (x ^ 5 + x ^ 3 + x) + 1 ∧ r ≠ 7 by
    obtain ⟨r, hr, hd, h7⟩ := h
    exact ⟨r, hr, hd, ord x r (by omega) hr h7 hd⟩
  generalize (x - 1) * (x ^ 5 + x ^ 3 + x) + 1 = m at hbig h49 ⊢
  by_cases h7 : 7 ∣ m
  · obtain ⟨m', rfl⟩ := h7
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (n := m') (by omega)
    refine ⟨r, hr, dvd_mul_of_dvd_right hd 7, ?_⟩
    rintro rfl
    exact h49 (by rw [show 49 = 7 * 7 by norm_num]; exact Nat.mul_dvd_mul_left 7 hd)
  · obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
    exact ⟨r, hr, hd, by rintro rfl; exact h7 hd⟩

end O6e1052r46

open O6e1052r46 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R46.H1 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · dsimp only
    exact ⟨factor x hx, gcd7 x hx, not49 x hx, fun r hr h7 hd => ord x r hx hr h7 hd,
      fun h2 => exists_r x h2⟩
  · intro n hn hP p hp h7
    obtain ⟨t, ht⟩ := h7
    have hpp := Nat.prime_of_mem_primeFactors hp
    have ha : 1 ≤ n.factorization p :=
      hpp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hy : 2 ≤ p ^ t := by
      calc 2 ≤ p := hpp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ t := Nat.pow_le_pow_right hpp.pos (by omega)
    obtain ⟨r, hr, hd, h14, h29⟩ := exists_r (p ^ t) hy
    have hpow : 1 + p ^ n.factorization p =
        (1 + p ^ t) * ((p ^ t - 1) * ((p ^ t) ^ 5 + (p ^ t) ^ 3 + p ^ t) + 1) := by
      rw [← factor (p ^ t) (by omega), ht]
      ring
    have hrd : r ∣ 1 + p ^ n.factorization p := by
      rw [hpow]; exact dvd_mul_of_dvd_right hd _
    have hfac : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← hP]; exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rcases (Nat.Prime.dvd_mul hr).mp (dvd_trans hrd hfac) with h | h
    · have := Nat.le_of_dvd (by norm_num) h
      omega
    · exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, h, hn.ne'⟩, h14, h29, hrd⟩
