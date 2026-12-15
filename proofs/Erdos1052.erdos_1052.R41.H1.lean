import OMAReductions.R_Erdos1052_erdos_1052_R41
import Mathlib

-- Step Erdos1052.erdos_1052.R41.H1 by faddat (claude-code, claude-opus-5-5)
-- phi12 = x^4 - x^2 + 1: 1 + x^6 = (1 + x^2) phi12; modulo a prime r dividing phi12 the class of x
-- has order exactly 12, so r is 1 mod 12; odd primes dividing 1 + x^2 see -1 as a square.

namespace O6e1052r41

theorem le42 (x : ℕ) : x ^ 2 ≤ x ^ 4 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · exact Nat.pow_le_pow_right hx (by norm_num)

theorem cast_phi {R : Type*} [CommRing R] (x : ℕ) :
    ((x ^ 4 - x ^ 2 + 1 : ℕ) : R) = (x : R) ^ 4 - (x : R) ^ 2 + 1 := by
  rw [Nat.cast_add, Nat.cast_sub (le42 x)]
  push_cast
  ring

theorem factor (x : ℕ) : 1 + x ^ 6 = (1 + x ^ 2) * (x ^ 4 - x ^ 2 + 1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul, cast_phi x]
  push_cast
  ring

theorem mod3 (x : ℕ) : (x ^ 4 - x ^ 2 + 1) % 3 = 1 := by
  have h : 3 ∣ x ^ 4 - x ^ 2 := by
    apply (ZMod.natCast_eq_zero_iff _ 3).mp
    rw [Nat.cast_sub (le42 x)]
    push_cast
    generalize (x : ZMod 3) = y
    revert y
    decide
  omega

theorem not2 (x : ℕ) : ¬ 2 ∣ x ^ 4 - x ^ 2 + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff _ 2).mpr h
  rw [cast_phi x] at h'
  revert h'
  generalize (x : ZMod 2) = y
  revert y
  decide

theorem coprime (x : ℕ) : Nat.Coprime (1 + x ^ 2) (x ^ 4 - x ^ 2 + 1) := by
  apply Nat.coprime_of_dvd
  intro k hk h1 h2
  haveI := Fact.mk hk
  have e1 := (ZMod.natCast_eq_zero_iff _ k).mpr h1
  have e2 := (ZMod.natCast_eq_zero_iff _ k).mpr h2
  rw [cast_phi x] at e2
  push_cast at e1
  have h3 : ((3 : ℕ) : ZMod k) = 0 := by
    push_cast
    linear_combination e2 + (2 - (x : ZMod k) ^ 2) * e1
  have hk3 := (Nat.prime_dvd_prime_iff_eq hk Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff _ k).mp h3)
  subst hk3
  have := mod3 x
  omega

theorem ord (x r : ℕ) (hr : r.Prime) (hd : r ∣ x ^ 4 - x ^ 2 + 1) : r % 12 = 1 := by
  haveI := Fact.mk hr
  have hr2 : r ≠ 2 := by rintro rfl; exact not2 x hd
  have hr3 : r ≠ 3 := by rintro rfl; have := mod3 x; omega
  have h0 := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  rw [cast_phi x] at h0
  have h6 : (x : ZMod r) ^ 6 = -1 := by
    linear_combination ((x : ZMod r) ^ 2 + 1) * h0
  have h12 : (x : ZMod r) ^ 12 = 1 := by
    rw [show 12 = 6 * 2 by norm_num, pow_mul, h6]; norm_num
  have hn6 : ¬ (x : ZMod r) ^ 6 = 1 := by
    rw [h6]
    intro h
    have h0' : ((2 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination -h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ r).mp h0'))
  have hn4 : ¬ (x : ZMod r) ^ 4 = 1 := by
    intro h
    have h0' : ((3 : ℕ) : ZMod r) = 0 := by
      push_cast
      linear_combination ((x : ZMod r) ^ 2 + 2) * h0 - ((x : ZMod r) ^ 2 + 1) * h
    exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ r).mp h0'))
  have hd12 := orderOf_dvd_of_pow_eq_one h12
  have hd6 : ¬ orderOf (x : ZMod r) ∣ 6 := fun h => hn6 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hd4 : ¬ orderOf (x : ZMod r) ∣ 4 := fun h => hn4 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hx0 : (x : ZMod r) ≠ 0 := by
    intro h
    rw [h] at h12
    simp at h12
  have hdr := ZMod.orderOf_dvd_card_sub_one hx0
  have hle := Nat.le_of_dvd (by norm_num) hd12
  generalize orderOf (x : ZMod r) = d at hd12 hd6 hd4 hdr hle
  have hd : d = 12 := by
    interval_cases d <;> omega
  subst hd
  have := hr.two_le
  omega

theorem sq_mod4 (x r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ 1 + x ^ 2) : r % 4 = 1 := by
  haveI := Fact.mk hr
  have h0 := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at h0
  have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one (p := r) (y := (x : ZMod r))
    (by linear_combination h0)
  have hodd := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  omega

theorem exists_two (x : ℕ) (hx : 2 ≤ x) : ∃ r₁ r₂ : ℕ, r₁.Prime ∧ r₂.Prime ∧ r₁ ≠ r₂ ∧
    r₁ ∣ x ^ 4 - x ^ 2 + 1 ∧ r₂ ∣ 1 + x ^ 2 ∧ r₁ % 12 = 1 ∧ r₂ % 4 = 1 := by
  have h2 : 4 ≤ x ^ 2 := by nlinarith
  have h4 : x ^ 2 * 4 ≤ x ^ 4 := by
    rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]; exact Nat.mul_le_mul_left _ h2
  obtain ⟨r₁, hr₁, hd₁⟩ := Nat.exists_prime_and_dvd (n := x ^ 4 - x ^ 2 + 1) (by omega)
  -- an odd prime factor of 1 + x ^ 2
  have hodd : ∃ r, r.Prime ∧ r ≠ 2 ∧ r ∣ 1 + x ^ 2 := by
    have hn4 : ¬ 4 ∣ 1 + x ^ 2 := by
      intro h
      have h' := (ZMod.natCast_eq_zero_iff _ 4).mpr h
      push_cast at h'
      revert h'
      generalize (x : ZMod 4) = y
      revert y
      decide
    by_cases he : 2 ∣ 1 + x ^ 2
    · obtain ⟨m, hm⟩ := he
      obtain ⟨r, hr, hdr⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
      refine ⟨r, hr, ?_, hm ▸ dvd_mul_of_dvd_right hdr 2⟩
      rintro rfl
      exact hn4 (by rw [hm, show 4 = 2 * 2 by norm_num]; exact Nat.mul_dvd_mul_left 2 hdr)
    · obtain ⟨r, hr, hdr⟩ := Nat.exists_prime_and_dvd (n := 1 + x ^ 2) (by omega)
      exact ⟨r, hr, by rintro rfl; exact he hdr, hdr⟩
  obtain ⟨r₂, hr₂, hr₂2, hd₂⟩ := hodd
  refine ⟨r₁, r₂, hr₁, hr₂, ?_, hd₁, hd₂, ord x r₁ hr₁ hd₁, sq_mod4 x r₂ hr₂ hr₂2 hd₂⟩
  rintro rfl
  have := Nat.dvd_gcd hd₂ hd₁
  rw [(coprime x).gcd_eq_one] at this
  exact hr₁.ne_one (Nat.dvd_one.mp this)

end O6e1052r41

open O6e1052r41 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R41.H1 := by
  refine ⟨fun x _ => ⟨factor x, mod3 x, coprime x, fun r hr hd => ord x r hr hd, exists_two x⟩, ?_⟩
  intro n hn hP p hp h6
  obtain ⟨t, ht⟩ := h6
  have hpp := Nat.prime_of_mem_primeFactors hp
  have ha : 1 ≤ n.factorization p :=
    hpp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hy : 2 ≤ p ^ t := by
    calc 2 ≤ p := hpp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ t := Nat.pow_le_pow_right hpp.pos (by omega)
  obtain ⟨r₁, r₂, hr₁, hr₂, hne, hd₁, hd₂, h₁, h₂⟩ := exists_two (p ^ t) hy
  have hpow : 1 + p ^ n.factorization p =
      ((p ^ t) ^ 4 - (p ^ t) ^ 2 + 1) * (1 + (p ^ t) ^ 2) := by
    rw [mul_comm, ← factor (p ^ t), ht]
    ring
  have hdiv : r₁ * r₂ ∣ 1 + p ^ n.factorization p := by
    rw [hpow]; exact Nat.mul_dvd_mul hd₁ hd₂
  have hfac : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← hP]; exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  have hmem : ∀ r, r.Prime → r % 2 = 1 → r ∣ 1 + p ^ n.factorization p → r ∈ n.primeFactors := by
    intro r hr hr2 hd
    rcases (Nat.Prime.dvd_mul hr).mp (dvd_trans hd hfac) with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h
      omega
    · exact Nat.mem_primeFactors.mpr ⟨hr, h, hn.ne'⟩
  have := hr₁.two_le
  exact ⟨r₁, hmem r₁ hr₁ (by omega) (dvd_trans (dvd_mul_right _ _) hdiv),
    r₂, hmem r₂ hr₂ (by omega) (dvd_trans (dvd_mul_left _ _) hdiv), hne, h₁, by omega, h₂, hdiv⟩
