import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H2.R1.H3.R1 of step BealConjecture.beal_conjecture.R2.H2.R1.H3
-- Credit: @njridings
-- Proves unconditionally for t > 0, odd integers Y, Z satisfying 2 * (2^(3*t))^23 + Y^23 = Z^3:
--   1. IsCoprime Y Z.
--   2. Exact 2-adic lift: 2^70 | Z^3 - Y^23, forcing Z % 16 = Y % 16 and Z % 8 = Y % 8.
--   3. Exact mod-9 classification (implying not 3 | Y unconditionally):
--      - Even t: (Z % 3 = 0 and Y % 9 = 4) or (Z % 3 = 1 and Y % 9 = 8)
--      - Odd t : (Z % 3 = 0 and Y % 9 = 5) or (Z % 3 = 2 and Y % 9 = 1)
--   4. Exact mod-47 sieve (eliminating 93.6% of Z mod 47):
--      Z^3 % 47 in {1, 2, 3} and Z % 47 in {1, 21, 28}.
--   5. Small-value exclusion: 5 <= Y.natAbs and 3 <= Z.natAbs.
-- Splits cleanly into H1 (Even t) and H2 (Odd t).

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1

private theorem pow_two_lhs (t : ℕ) :
    2 * ((2 : ℤ) ^ (3 * t)) ^ 23 = (2 : ℤ) ^ (69 * t + 1) := by
  rw [← pow_mul, pow_succ', show 3 * t * 23 = 69 * t by omega]

private theorem dvd_sub_of_zmod_eq {m : ℕ} {a b : ℤ}
    (h : (a : ZMod m) = (b : ZMod m)) : (m : ℤ) ∣ a - b := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) m).mp
  push_cast
  rw [h, sub_self]

private theorem zmod16_odd_pow23 :
    ∀ a : ZMod 16, (2 * a + 1) ^ 23 = (2 * a + 1) ^ 3 := by decide

private theorem zmod16_odd_cube_inv :
    ∀ a : ZMod 16, ((2 * a + 1) ^ 3) ^ 3 = 2 * a + 1 := by decide

private theorem zmod9_two_pow6 : (2 : ZMod 9) ^ 6 = 1 := by decide

private theorem zmod9_even_class :
    ∀ y z : ZMod 9, 2 + y ^ 23 = z ^ 3 →
      ((z = 0 ∨ z = 3 ∨ z = 6) ∧ y = 4) ∨ ((z = 1 ∨ z = 4 ∨ z = 7) ∧ y = 8) := by decide

private theorem zmod9_odd_class :
    ∀ y z : ZMod 9, 7 + y ^ 23 = z ^ 3 →
      ((z = 0 ∨ z = 3 ∨ z = 6) ∧ y = 5) ∨ ((z = 2 ∨ z = 5 ∨ z = 8) ∧ y = 1) := by decide

private theorem zmod47_two_pow23 : (2 : ZMod 47) ^ 23 = 1 := by decide

private theorem zmod47_pow23 :
    ∀ y : ZMod 47, y ^ 23 = 0 ∨ y ^ 23 = 1 ∨ y ^ 23 = 46 := by decide

private theorem zmod47_cube_roots :
    ∀ z : ZMod 47, (z ^ 3 = 1 → z = 1) ∧ (z ^ 3 = 2 → z = 21) ∧ (z ^ 3 = 3 → z = 28) := by
  decide

private theorem zmod2_alt_sum23 :
    (∑ i ∈ Finset.range 23, (-(1 : ZMod 2)) ^ i) = 1 := by
  have h1 : ∀ i : ℕ, (-(1 : ZMod 2)) ^ i = 1 := fun i => by
    rw [show -(1 : ZMod 2) = 1 by decide, one_pow]
  have hsum : (∑ i ∈ Finset.range 23, (-(1 : ZMod 2)) ^ i) =
      ((Finset.range 23).card : ZMod 2) := by
    simp only [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, Finset.card_range]
  decide

private theorem mul_alt_geom_sum (a : ℤ) : ∀ n : ℕ,
    (a + 1) * (∑ i ∈ Finset.range n, (-a) ^ i) = 1 - (-a) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private theorem coprime_of_eq {Y Z : ℤ} {t : ℕ} (hY : Odd Y)
    (heq : 2 * ((2 : ℤ) ^ (3 * t)) ^ 23 + Y ^ 23 = Z ^ 3) : IsCoprime Y Z := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  change Nat.Coprime Y.natAbs Z.natAbs
  refine Nat.coprime_of_dvd ?_
  intro p hp hpY hpZ
  have hpYZ : (p : ℤ) ∣ Y :=
    Int.dvd_trans (Int.ofNat_dvd.mpr hpY) (Int.natAbs_dvd.mpr (dvd_refl Y))
  have hpZZ : (p : ℤ) ∣ Z :=
    Int.dvd_trans (Int.ofNat_dvd.mpr hpZ) (Int.natAbs_dvd.mpr (dvd_refl Z))
  have hp2 : (p : ℤ) ∣ (2 : ℤ) ^ (69 * t + 1) := by
    have hsub : (p : ℤ) ∣ Z ^ 3 - Y ^ 23 :=
      dvd_sub (dvd_pow hpZZ (by decide : (3 : ℕ) ≠ 0))
        (dvd_pow hpYZ (by decide : (23 : ℕ) ≠ 0))
    have hdiff : Z ^ 3 - Y ^ 23 = (2 : ℤ) ^ (69 * t + 1) := by
      rw [← pow_two_lhs t]
      linarith
    rwa [hdiff] at hsub
  have hp2N : p ∣ 2 ^ (69 * t + 1) := by
    apply Int.ofNat_dvd.mp
    push_cast
    exact hp2
  have hp_eq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2N)
  subst hp_eq2
  obtain ⟨k, hk⟩ := hY
  obtain ⟨m, hm⟩ := hpYZ
  omega

private theorem two_adic_lift {Y Z : ℤ} {t : ℕ} (ht : 0 < t) (hY : Odd Y) (hZ : Odd Z)
    (heq : 2 * ((2 : ℤ) ^ (3 * t)) ^ 23 + Y ^ 23 = Z ^ 3) :
    (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 ∧ Z % 16 = Y % 16 ∧ Z % 8 = Y % 8 := by
  have hdiff : Z ^ 3 - Y ^ 23 = (2 : ℤ) ^ (69 * t + 1) := by
    rw [← pow_two_lhs t]
    linarith
  have hd70 : (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 := by
    rw [hdiff]
    exact pow_dvd_pow (2 : ℤ) (by omega : 70 ≤ 69 * t + 1)
  have hd16 : (16 : ℤ) ∣ Z ^ 3 - Y ^ 23 := by
    have h16 : (16 : ℤ) ∣ (2 : ℤ) ^ 70 := by
      rw [show (16 : ℤ) = (2 : ℤ) ^ 4 by decide]
      exact pow_dvd_pow (2 : ℤ) (by decide : 4 ≤ 70)
    exact dvd_trans h16 hd70
  have hZY16 : (Z : ZMod 16) ^ 3 = (Y : ZMod 16) ^ 23 := by
    have h0 : ((Z ^ 3 - Y ^ 23 : ℤ) : ZMod 16) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (Z ^ 3 - Y ^ 23) 16).mpr hd16
    push_cast at h0
    exact sub_eq_zero.mp h0
  obtain ⟨a, ha⟩ := hY
  obtain ⟨b, hb⟩ := hZ
  have hY16 : (Y : ZMod 16) = 2 * (a : ZMod 16) + 1 := by
    rw [ha]
    push_cast
    ring
  have hZ16 : (Z : ZMod 16) = 2 * (b : ZMod 16) + 1 := by
    rw [hb]
    push_cast
    ring
  have hcubes : (2 * (b : ZMod 16) + 1) ^ 3 = (2 * (a : ZMod 16) + 1) ^ 3 := by
    rw [← hZ16, hZY16, hY16, zmod16_odd_pow23]
  have heq16 : (Z : ZMod 16) = (Y : ZMod 16) := by
    rw [hZ16, hY16, ← zmod16_odd_cube_inv (b : ZMod 16), hcubes, zmod16_odd_cube_inv]
  obtain ⟨k, hk⟩ := dvd_sub_of_zmod_eq heq16
  exact ⟨hd70, by omega, by omega⟩

private theorem mod9_even {Y Z : ℤ} {t : ℕ} (hte : Even t)
    (heq : 2 * ((2 : ℤ) ^ (3 * t)) ^ 23 + Y ^ 23 = Z ^ 3) :
    (Z % 3 = 0 ∧ Y % 9 = 4) ∨ (Z % 3 = 1 ∧ Y % 9 = 8) := by
  obtain ⟨k, hk⟩ := hte
  have h2pow : (2 : ZMod 9) ^ (69 * t + 1) = 2 := by
    have he : 69 * t + 1 = 6 * (23 * k) + 1 := by omega
    rw [he, pow_succ, pow_mul, zmod9_two_pow6, one_pow, one_mul]
  have heq9 : 2 + (Y : ZMod 9) ^ 23 = (Z : ZMod 9) ^ 3 := by
    have h1 : (2 : ℤ) ^ (69 * t + 1) + Y ^ 23 = Z ^ 3 := by
      rw [← pow_two_lhs t]
      exact heq
    have hc := congrArg (fun x : ℤ => (x : ZMod 9)) h1
    push_cast at hc
    rw [h2pow] at hc
    exact hc
  rcases zmod9_even_class (Y : ZMod 9) (Z : ZMod 9) heq9 with ⟨hz, hy⟩ | ⟨hz, hy⟩
  · left
    have hy9 : Y % 9 = 4 := by
      obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 4) (by rw [hy]; simp)
      omega
    have hz3 : Z % 3 = 0 := by
      rcases hz with h0 | h3 | h6
      · obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 0) (by rw [h0]; simp)
        omega
      · obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 3) (by rw [h3]; simp)
        omega
      · obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 6) (by rw [h6]; simp)
        omega
    exact ⟨hz3, hy9⟩
  · right
    have hy9 : Y % 9 = 8 := by
      obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 8) (by rw [hy]; simp)
      omega
    have hz3 : Z % 3 = 1 := by
      rcases hz with h1 | h4 | h7
      · obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 1) (by rw [h1]; simp)
        omega
      · obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 4) (by rw [h4]; simp)
        omega
      · obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 7) (by rw [h7]; simp)
        omega
    exact ⟨hz3, hy9⟩

private theorem mod9_odd {Y Z : ℤ} {t : ℕ} (hto : Odd t)
    (heq : 2 * ((2 : ℤ) ^ (3 * t)) ^ 23 + Y ^ 23 = Z ^ 3) :
    (Z % 3 = 0 ∧ Y % 9 = 5) ∨ (Z % 3 = 2 ∧ Y % 9 = 1) := by
  obtain ⟨k, hk⟩ := hto
  have h2pow : (2 : ZMod 9) ^ (69 * t + 1) = 7 := by
    have he : 69 * t + 1 = 6 * (23 * k + 11) + 4 := by omega
    rw [he, pow_add, pow_mul, zmod9_two_pow6, one_pow, one_mul]
    decide
  have heq9 : 7 + (Y : ZMod 9) ^ 23 = (Z : ZMod 9) ^ 3 := by
    have h1 : (2 : ℤ) ^ (69 * t + 1) + Y ^ 23 = Z ^ 3 := by
      rw [← pow_two_lhs t]
      exact heq
    have hc := congrArg (fun x : ℤ => (x : ZMod 9)) h1
    push_cast at hc
    rw [h2pow] at hc
    exact hc
  rcases zmod9_odd_class (Y : ZMod 9) (Z : ZMod 9) heq9 with ⟨hz, hy⟩ | ⟨hz, hy⟩
  · left
    have hy9 : Y % 9 = 5 := by
      obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 5) (by rw [hy]; simp)
      omega
    have hz3 : Z % 3 = 0 := by
      rcases hz with h0 | h3 | h6
      · obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 0) (by rw [h0]; simp)
        omega
      · obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 3) (by rw [h3]; simp)
        omega
      · obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 6) (by rw [h6]; simp)
        omega
    exact ⟨hz3, hy9⟩
  · right
    have hy9 : Y % 9 = 1 := by
      obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 1) (by rw [hy]; simp)
      omega
    have hz3 : Z % 3 = 2 := by
      rcases hz with h2 | h5 | h8
      · obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 2) (by rw [h2]; simp)
        omega
      · obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 5) (by rw [h5]; simp)
        omega
      · obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 8) (by rw [h8]; simp)
        omega
    exact ⟨hz3, hy9⟩

private theorem mod47_sieve {Y Z : ℤ} {t : ℕ}
    (heq : 2 * ((2 : ℤ) ^ (3 * t)) ^ 23 + Y ^ 23 = Z ^ 3) :
    (Z ^ 3 % 47 = 1 ∨ Z ^ 3 % 47 = 2 ∨ Z ^ 3 % 47 = 3) ∧
    (Z % 47 = 1 ∨ Z % 47 = 21 ∨ Z % 47 = 28) := by
  have h2pow : ((2 : ZMod 47) ^ (3 * t)) ^ 23 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, zmod47_two_pow23, one_pow]
  have heq47 : 2 + (Y : ZMod 47) ^ 23 = (Z : ZMod 47) ^ 3 := by
    have hc := congrArg (fun x : ℤ => (x : ZMod 47)) heq
    push_cast at hc
    rw [h2pow, mul_one] at hc
    exact hc
  have ⟨hr1, hr2, hr3⟩ := zmod47_cube_roots (Z : ZMod 47)
  rcases zmod47_pow23 (Y : ZMod 47) with hy0 | hy1 | hy46
  · have hz3 : (Z : ZMod 47) ^ 3 = 2 := by
      rw [← heq47, hy0, add_zero]
    have hz : (Z : ZMod 47) = 21 := hr2 hz3
    obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (a := Z ^ 3) (b := 2) (by push_cast; exact hz3)
    obtain ⟨k, hk⟩ := dvd_sub_of_zmod_eq (b := 21) (by rw [hz]; simp)
    exact ⟨Or.inr (Or.inl (by omega)), Or.inr (Or.inl (by omega))⟩
  · have hz3 : (Z : ZMod 47) ^ 3 = 3 := by
      rw [← heq47, hy1]
      decide
    have hz : (Z : ZMod 47) = 28 := hr3 hz3
    obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (a := Z ^ 3) (b := 3) (by push_cast; exact hz3)
    obtain ⟨k, hk⟩ := dvd_sub_of_zmod_eq (b := 28) (by rw [hz]; simp)
    exact ⟨Or.inr (Or.inr (by omega)), Or.inr (Or.inr (by omega))⟩
  · have hz3 : (Z : ZMod 47) ^ 3 = 1 := by
      rw [← heq47, hy46]
      decide
    have hz : (Z : ZMod 47) = 1 := hr1 hz3
    obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (a := Z ^ 3) (b := 1) (by push_cast; exact hz3)
    obtain ⟨k, hk⟩ := dvd_sub_of_zmod_eq (b := 1) (by rw [hz]; simp)
    exact ⟨Or.inl (by omega), Or.inl (by omega)⟩

private theorem odd_pos_dvd_pow_two_eq_one {d : ℤ} {n : ℕ}
    (hdpos : 0 < d) (hdodd : Odd d) (hdvd : d ∣ (2 : ℤ) ^ n) : d = 1 := by
  have hnat : d.natAbs ∣ 2 ^ n := by
    have h1 : (d.natAbs : ℤ) ∣ (2 : ℤ) ^ n := by
      rwa [Int.natAbs_of_nonneg (by omega : 0 ≤ d)]
    apply Int.ofNat_dvd.mp
    push_cast
    rw [← Int.natCast_natAbs]
    exact h1
  have hoddN : d.natAbs % 2 = 1 := by
    obtain ⟨k, hk⟩ := hdodd
    omega
  have hcop : d.natAbs.Coprime (2 ^ n) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (fun ⟨m, hm⟩ => by omega)).symm).pow_right n
  have hd1 : d.natAbs = 1 := by
    have hgcd : d.natAbs ∣ d.natAbs.gcd (2 ^ n) := Nat.dvd_gcd dvd_rfl hnat
    rw [hcop.gcd_eq_one] at hgcd
    exact Nat.eq_one_of_dvd_one hgcd
  omega

private theorem bounds_of_eq {Y Z : ℤ} {t : ℕ} (ht : 0 < t) (hY : Odd Y) (hZ : Odd Z)
    (hnot3Y : ¬ (3 : ℤ) ∣ Y) (hZ47 : Z % 47 = 1 ∨ Z % 47 = 21 ∨ Z % 47 = 28)
    (heq : 2 * ((2 : ℤ) ^ (3 * t)) ^ 23 + Y ^ 23 = Z ^ 3) :
    5 ≤ Y.natAbs ∧ 3 ≤ Z.natAbs := by
  have h1 : (2 : ℤ) ^ (69 * t + 1) + Y ^ 23 = Z ^ 3 := by
    rw [← pow_two_lhs t]
    exact heq
  have h2ge4 : (4 : ℤ) ≤ (2 : ℤ) ^ (69 * t + 1) := by
    calc (4 : ℤ) = (2 : ℤ) ^ 2 := by decide
      _ ≤ (2 : ℤ) ^ (69 * t + 1) := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega)
  have hYne1 : Y ≠ 1 := by
    intro hY1
    rw [hY1, one_pow] at h1
    have hfac : (Z ^ 2 + Z + 1) * (Z - 1) = (2 : ℤ) ^ (69 * t + 1) := by
      calc (Z ^ 2 + Z + 1) * (Z - 1) = Z ^ 3 - 1 := by ring
        _ = (2 : ℤ) ^ (69 * t + 1) := by linarith
    have hdpos : 0 < Z ^ 2 + Z + 1 := by
      have : 4 * (Z ^ 2 + Z + 1) = (2 * Z + 1) ^ 2 + 3 := by ring
      nlinarith [sq_nonneg (2 * Z + 1)]
    have hdodd : Odd (Z ^ 2 + Z + 1) := by
      obtain ⟨k, hk⟩ := hZ
      exact ⟨2 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩
    have hd1 : Z ^ 2 + Z + 1 = 1 :=
      odd_pos_dvd_pow_two_eq_one hdpos hdodd ⟨Z - 1, hfac.symm⟩
    have hmul0 : Z * (Z + 1) = 0 := by
      calc Z * (Z + 1) = (Z ^ 2 + Z + 1) - 1 := by ring
        _ = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with hZ0 | hZm1
    · obtain ⟨k, hk⟩ := hZ
      omega
    · have hZeq : Z = -1 := by omega
      rw [hZeq, show (-1 : ℤ) ^ 3 = -1 by decide] at h1
      omega
  have hYnem1 : Y ≠ -1 := by
    intro hYm1
    rw [hYm1, show (-1 : ℤ) ^ 23 = -1 by decide] at h1
    have hfac : (Z ^ 2 - Z + 1) * (Z + 1) = (2 : ℤ) ^ (69 * t + 1) := by
      calc (Z ^ 2 - Z + 1) * (Z + 1) = Z ^ 3 + 1 := by ring
        _ = (2 : ℤ) ^ (69 * t + 1) := by linarith
    have hdpos : 0 < Z ^ 2 - Z + 1 := by
      have : 4 * (Z ^ 2 - Z + 1) = (2 * Z - 1) ^ 2 + 3 := by ring
      nlinarith [sq_nonneg (2 * Z - 1)]
    have hdodd : Odd (Z ^ 2 - Z + 1) := by
      obtain ⟨k, hk⟩ := hZ
      exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩
    have hd1 : Z ^ 2 - Z + 1 = 1 :=
      odd_pos_dvd_pow_two_eq_one hdpos hdodd ⟨Z + 1, hfac.symm⟩
    have hmul0 : Z * (Z - 1) = 0 := by
      calc Z * (Z - 1) = (Z ^ 2 - Z + 1) - 1 := by ring
        _ = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with hZ0 | hZ1
    · obtain ⟨k, hk⟩ := hZ
      omega
    · have hZeq : Z = 1 := by omega
      rw [hZeq, one_pow] at h1
      omega
  have hY5 : 5 ≤ Y.natAbs := by
    obtain ⟨k, hk⟩ := hY
    have hYne3 : Y ≠ 3 := fun h => hnot3Y ⟨1, by omega⟩
    have hYnem3 : Y ≠ -3 := fun h => hnot3Y ⟨-1, by omega⟩
    omega
  have hZne1 : Z ≠ 1 := by
    intro hZ1
    rw [hZ1, one_pow] at h1
    have hYneg : Y < 0 := by
      by_contra hge
      have hnn : 0 ≤ Y ^ 23 := pow_nonneg (by omega : 0 ≤ Y) 23
      omega
    set a : ℤ := -Y
    have ha5 : 5 ≤ a := by omega
    have haodd : Odd a := by
      obtain ⟨k, hk⟩ := hY
      exact ⟨-k - 1, by omega⟩
    have ha23 : a ^ 23 + 1 = (2 : ℤ) ^ (69 * t + 1) := by
      have hneg : a ^ 23 = -(Y ^ 23) := (by decide : Odd 23).neg_pow Y
      omega
    set Q : ℤ := ∑ i ∈ Finset.range 23, (-a) ^ i
    have hfac : Q * (a + 1) = (2 : ℤ) ^ (69 * t + 1) := by
      have hgeom := mul_alt_geom_sum a 23
      have hneg : (-a) ^ 23 = -(a ^ 23) := (by decide : Odd 23).neg_pow a
      rw [hneg] at hgeom
      calc Q * (a + 1) = (a + 1) * Q := mul_comm Q (a + 1)
        _ = 1 - -(a ^ 23) := hgeom
        _ = a ^ 23 + 1 := by ring
        _ = (2 : ℤ) ^ (69 * t + 1) := ha23
    have hQpos : 0 < Q := by
      by_contra hle
      have hnp : Q * (a + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    have hQ2 : (Q : ZMod 2) = 1 := by
      have ha2 : (a : ZMod 2) = 1 := by
        obtain ⟨k, hk⟩ := haodd
        rw [hk]
        push_cast
        rw [show (2 : ZMod 2) = 0 by decide]
        ring
      have hcast : (Q : ZMod 2) = ∑ i ∈ Finset.range 23, (-(a : ZMod 2)) ^ i := by
        dsimp only [Q]
        simp only [Int.cast_sum, Int.cast_pow, Int.cast_neg]
      rw [hcast, ha2]
      exact zmod2_alt_sum23
    have hQodd : Odd Q := by
      obtain ⟨m, hm⟩ := dvd_sub_of_zmod_eq (b := 1) (by rw [hQ2]; simp)
      exact ⟨m, by omega⟩
    have hQ1 : Q = 1 := odd_pos_dvd_pow_two_eq_one hQpos hQodd ⟨a + 1, hfac.symm⟩
    have ha_eq : a ^ 23 = a := by
      rw [hQ1, one_mul] at hfac
      omega
    have ha_sq : a < a ^ 2 := by
      calc a = a * 1 := (mul_one a).symm
        _ < a * a := mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = a ^ 2 := (sq a).symm
    have ha_pow : a ^ 2 ≤ a ^ 23 := pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ a) (by decide : 2 ≤ 23)
    omega
  have hZ3 : 3 ≤ Z.natAbs := by
    obtain ⟨k, hk⟩ := hZ
    have hZnem1 : Z ≠ -1 := by
      intro hZm1
      rw [hZm1] at hZ47
      rcases hZ47 with h | h | h <;> omega
    omega
  exact ⟨hY5, hZ3⟩

def H1 : Prop :=
  ∀ Y Z : ℤ, ∀ t : ℕ, 0 < t → Even t → Odd Y → Odd Z → IsCoprime Y Z →
    ¬ (3 : ℤ) ∣ Y → 5 ≤ Y.natAbs → 3 ≤ Z.natAbs →
    ((Z % 3 = 0 ∧ Y % 9 = 4) ∨ (Z % 3 = 1 ∧ Y % 9 = 8)) →
    (Z ^ 3 % 47 = 1 ∨ Z ^ 3 % 47 = 2 ∨ Z ^ 3 % 47 = 3) →
    (Z % 47 = 1 ∨ Z % 47 = 21 ∨ Z % 47 = 28) →
    (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 → Z % 16 = Y % 16 → Z % 8 = Y % 8 →
    2 * ((2 : ℤ) ^ (3 * t)) ^ 23 + Y ^ 23 ≠ Z ^ 3

def H2 : Prop :=
  ∀ Y Z : ℤ, ∀ t : ℕ, 0 < t → Odd t → Odd Y → Odd Z → IsCoprime Y Z →
    ¬ (3 : ℤ) ∣ Y → 5 ≤ Y.natAbs → 3 ≤ Z.natAbs →
    ((Z % 3 = 0 ∧ Y % 9 = 5) ∨ (Z % 3 = 2 ∧ Y % 9 = 1)) →
    (Z ^ 3 % 47 = 1 ∨ Z ^ 3 % 47 = 2 ∨ Z ^ 3 % 47 = 3) →
    (Z % 47 = 1 ∨ Z % 47 = 21 ∨ Z % 47 = 28) →
    (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 → Z % 16 = Y % 16 → Z % 8 = Y % 8 →
    2 * ((2 : ℤ) ^ (3 * t)) ^ 23 + Y ^ 23 ≠ Z ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1.H3 := by
  intro h1 h2 Y Z t ht hY hZ heq
  have hcop : IsCoprime Y Z := coprime_of_eq hY heq
  have ⟨hd70, h16, h8⟩ := two_adic_lift ht hY hZ heq
  have ⟨hZ3_47, hZ47⟩ := mod47_sieve heq
  rcases Nat.even_or_odd t with hte | hto
  · have hm9 := mod9_even hte heq
    have hnot3Y : ¬ (3 : ℤ) ∣ Y := by
      rintro ⟨k, hk⟩
      rcases hm9 with ⟨_, hy⟩ | ⟨_, hy⟩ <;> omega
    have ⟨hY5, hZ3⟩ := bounds_of_eq ht hY hZ hnot3Y hZ47 heq
    exact h1 Y Z t ht hte hY hZ hcop hnot3Y hY5 hZ3 hm9 hZ3_47 hZ47 hd70 h16 h8 heq
  · have hm9 := mod9_odd hto heq
    have hnot3Y : ¬ (3 : ℤ) ∣ Y := by
      rintro ⟨k, hk⟩
      rcases hm9 with ⟨_, hy⟩ | ⟨_, hy⟩ <;> omega
    have ⟨hY5, hZ3⟩ := bounds_of_eq ht hY hZ hnot3Y hZ47 heq
    exact h2 Y Z t ht hto hY hZ hcop hnot3Y hY5 hZ3 hm9 hZ3_47 hZ47 hd70 h16 h8 heq

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1
