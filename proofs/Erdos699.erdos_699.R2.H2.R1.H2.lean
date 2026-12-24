import OMAReductions.R_Erdos699_erdos_699_R2_H2_R1

-- Step Erdos699.erdos_699.R2.H2.R1.H2: hypothesis H2 of reduction Erdos699.erdos_699.R2.H2.R1
-- Credit: @RainRat
-- H2 := ∀ n j : ℕ, 4 ≤ j → j ≤ n / 2 →   (n / 2 - 1).primeFactors.card ≤ 2 → ¬ 3 ∣ n.choose 3 →   ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)

import Mathlib

/- ===== from Erdos699Partial ===== -/

/-!
Partial results for Erdős 699. This file does not prove the bounty target.
The main result covers i = 3 when 16 does not divide n.choose 3.
-/

namespace Erdos699Partial

/-- A divisor of one binomial coefficient, coprime to another, transfers
to a binomial coefficient with a smaller upper argument. -/
theorem divisor_transfer {n i j d : ℕ} (hij : i ≤ j)
    (hd : d ∣ n.choose i) (hc : d.Coprime (n.choose j)) : d ∣ j.choose i := by
  apply hc.dvd_mul_left.mp
  rw [Nat.choose_mul hij]
  exact dvd_mul_of_dvd_left hd _

/-- The same divisor transfers to both complementary upper arguments. -/
theorem divisor_transfer_both {n i j d : ℕ} (hij : i ≤ j) (hik : i ≤ n - j)
    (hjn : j ≤ n) (hd : d ∣ n.choose i) (hc : d.Coprime (n.choose j)) :
    d ∣ (j.choose i).gcd ((n - j).choose i) := by
  apply Nat.dvd_gcd (divisor_transfer hij hd hc)
  apply divisor_transfer hik hd
  rwa [Nat.choose_symm hjn]

/-- The full conjectured conclusion for i = 1 and i = 2. -/
theorem small_index {n i j : ℕ} (hi : 1 ≤ i) (hi2 : i ≤ 2)
    (hij : i < j) (hjn : j ≤ n / 2) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hnc : ¬(n.choose i).Coprime (n.choose j) := by
    intro hc
    have hle := Nat.le_of_dvd (Nat.choose_pos (Nat.le_of_lt hij))
      (divisor_transfer (Nat.le_of_lt hij) (dvd_refl _) hc)
    have hpos := Nat.choose_pos (by omega : i - 1 ≤ j)
    have hstep := Nat.choose_succ_left j i (by omega)
    have hmono := Nat.choose_le_choose i (by omega : j + 1 ≤ n)
    omega
  obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  exact ⟨p, hp, hi2.trans hp.two_le, Nat.dvd_gcd hpi hpj⟩

theorem six_mul_choose_three (n : ℕ) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  simpa [Nat.descFactorial_succ, Nat.factorial, mul_comm, mul_left_comm, mul_assoc]
    using h.symm

/-- Doubling the upper argument increases a third binomial coefficient
by strictly more than a factor of eight. -/
theorem eight_mul_choose_three_lt {n j : ℕ} (hj : 3 ≤ j) (hjn : 2 * j ≤ n) :
    8 * j.choose 3 < n.choose 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
  have h1 := six_mul_choose_three (2 * (k + 3))
  have h2 := six_mul_choose_three (k + 3)
  rw [show 2 * (k + 3) - 1 = 2 * k + 5 by omega,
    show 2 * (k + 3) - 2 = 2 * k + 4 by omega] at h1
  rw [show k + 3 - 1 = k + 2 by omega,
    show k + 3 - 2 = k + 1 by omega] at h2
  have hs : 8 * (k + 3).choose 3 < (2 * (k + 3)).choose 3 := by
    nlinarith
  exact hs.trans_le (Nat.choose_le_choose 3 hjn)

/-- An odd divisor larger than j.choose 3 forces an eligible common prime. -/
theorem common_prime_of_large_odd_divisor {n j v : ℕ}
    (hj : 3 ≤ j) (hv : Odd v) (hvn : v ∣ n.choose 3)
    (hlarge : j.choose 3 < v) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  have hnc : ¬v.Coprime (n.choose j) := by
    intro hc
    have hle := Nat.le_of_dvd (Nat.choose_pos hj) (divisor_transfer hj hvn hc)
    omega
  obtain ⟨p, hp, hpv, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hp2 : p ≠ 2 := by
    intro heq
    subst p
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hv.coprime_two_left) hpv
  exact ⟨p, hp, by have := hp.two_le; omega, Nat.dvd_gcd (hpv.trans hvn) hpj⟩

/-- A cofactor at most eight gives the size condition in the preceding lemma. -/
theorem i3_of_small_cofactor {n j d v : ℕ} (hj : 3 < j) (hjn : j ≤ n / 2)
    (hd : d ≤ 8) (hv : Odd v) (heq : n.choose 3 = d * v) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  have hsize := eight_mul_choose_three_lt (by omega : 3 ≤ j) (by omega : 2 * j ≤ n)
  apply common_prime_of_large_odd_divisor (by omega) hv
    (by rw [heq]; exact dvd_mul_left v d)
  by_contra h
  have hle : d * v ≤ 8 * j.choose 3 := Nat.mul_le_mul hd (by omega)
  omega

/-- The i = 3 case of Erdős 699 outside the multiples of 16 in n.choose 3. -/
theorem i3_of_not_sixteen_dvd {n j : ℕ} (hj : 3 < j) (hjn : j ≤ n / 2)
    (h16 : ¬16 ∣ n.choose 3) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  obtain ⟨k, v, hv, heq⟩ := Nat.exists_eq_two_pow_mul_odd
    (Nat.ne_of_gt (Nat.choose_pos (by omega : 3 ≤ n)))
  have hk : k ≤ 3 := by
    by_contra h
    have h4k : 4 ≤ k := by omega
    apply h16
    rw [heq]
    exact dvd_mul_of_dvd_left (show 16 ∣ 2 ^ k from pow_dvd_pow 2 h4k) _
  exact i3_of_small_cofactor hj hjn
    (show 2 ^ k ≤ 8 from (Nat.pow_le_pow_right (by decide : 0 < 2) hk)) hv heq

end Erdos699Partial


/- ===== from Erdos699CentralBand ===== -/

/-!
Formalization of the `i = 3` central-band theorem from V3R1T4S PR #464:
for `n ≥ 65536`, `4 ≤ j ≤ n / 2`, and `2 ^ 36 * (n - 2 * j) ^ 6 ≤ n ^ 5`,
an odd prime divides both `n.choose 3` and `n.choose j`.

Our proof avoids Lucas's theorem and prime-power factorizations by combining
`divisor_transfer_both` from `Erdos699Partial` with exact polynomial eliminations.
We also prove the exact `n = 2 * j` center theorem for all `n ≥ 8` and the
disjointness bound `11 ≤ t` showing that the central band is disjoint from
all low-`v₂` (`4 ≤ t ≤ 10`, in particular the `t ∈ {4, 5}` genus-1) families.
-/

namespace Erdos699Partial

/-- An odd divisor of `n * (n - 1) * (n - 2)` divides `3 * v`, where `v` is the
cofactor in `n.choose 3 = 2 ^ t * v`. -/
theorem odd_dvd_three_mul_of_choose_three {n t v m : ℕ}
    (heq : n.choose 3 = 2 ^ t * v) (hm : Odd m)
    (hdvd : m ∣ n * (n - 1) * (n - 2)) : m ∣ 3 * v := by
  have h6 := six_mul_choose_three n
  have hmul : n * (n - 1) * (n - 2) = 2 ^ (t + 1) * (3 * v) := by
    rw [← h6, heq]; ring
  rw [hmul] at hdvd
  have hcop : m.Coprime (2 ^ (t + 1)) := hm.coprime_two_right.pow_right (t + 1)
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Cancelling a factor of 2 in `ℤ` when dividing by an odd natural number. -/
theorem int_odd_dvd_of_dvd_two_mul {m : ℕ} {x : ℤ} (hm : Odd m)
    (h : (m : ℤ) ∣ 2 * x) : (m : ℤ) ∣ x := by
  rw [← Int.natAbs_dvd_natAbs] at h ⊢
  rw [Int.natAbs_mul] at h
  have h2 : m ∣ 2 * x.natAbs := by simpa using h
  have h3 : m ∣ x.natAbs := hm.coprime_two_right.dvd_of_dvd_mul_left h2
  simpa using h3

/-- Divisibility of `j.choose 3` transfers to the integer cubic polynomial. -/
theorem int_three_mul_dvd_cubic {j v : ℕ} (hj : 3 ≤ j) (hv : v ∣ j.choose 3) :
    (3 * (v : ℤ)) ∣ (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2) := by
  have h6 := six_mul_choose_three j
  have hd : 3 * v ∣ j * (j - 1) * (j - 2) := by
    rw [← h6]
    exact (mul_dvd_mul_left 3 hv).trans ⟨2, by ring⟩
  have hcast : ((3 * v : ℕ) : ℤ) ∣ ((j * (j - 1) * (j - 2) : ℕ) : ℤ) :=
    Int.ofNat_dvd.mpr hd
  obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 2 := ⟨j - 2, by omega⟩
  rw [show j0 + 2 - 1 = j0 + 1 by omega, show j0 + 2 - 2 = j0 by omega] at hcast
  have heq : (((j0 + 2) * (j0 + 1) * j0 : ℕ) : ℤ) =
      ((j0 + 2 : ℕ) : ℤ) * (((j0 + 2 : ℕ) : ℤ) - 1) * (((j0 + 2 : ℕ) : ℤ) - 2) := by
    push_cast; ring
  rw [heq] at hcast
  simpa using hcast

/-- Polynomial specialization of the two-sided cubic divisibilities modulo `N`, `N - 1`, `N - 2`. -/
theorem cubic_mod_relations {M N J : ℤ}
    (hj : M ∣ J * (J - 1) * (J - 2))
    (hk : M ∣ (N - J) * (N - J - 1) * (N - J - 2)) :
    (M ∣ N → M ∣ 6 * (N - 2 * J) ^ 2) ∧
    (M ∣ N - 1 → M ∣ 3 * ((N - 2 * J) ^ 2 - 1)) ∧
    (M ∣ N - 2 → M ∣ (N - 2 * J) * ((N - 2 * J) ^ 2 - 4)) := by
  have hsum : M ∣ 4 * (J * (J - 1) * (J - 2)) + 4 * ((N - J) * (N - J - 1) * (N - J - 2)) :=
    dvd_add (dvd_mul_of_dvd_right hj 4) (dvd_mul_of_dvd_right hk 4)
  refine ⟨?_, ?_, ?_⟩
  · intro hN
    have hid : 6 * (N - 2 * J) ^ 2 =
        N * ((N - 2) * (N - 4) + 3 * (N - 2 * J) ^ 2) -
        (4 * (J * (J - 1) * (J - 2)) + 4 * ((N - J) * (N - J - 1) * (N - J - 2))) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_left hN _) hsum
  · intro hN1
    have hid : 3 * ((N - 2 * J) ^ 2 - 1) =
        (N - 1) * ((N - 1) ^ 2 - 3 * (N - 1) - 1 + 3 * (N - 2 * J) ^ 2) -
        (4 * (J * (J - 1) * (J - 2)) + 4 * ((N - J) * (N - J - 1) * (N - J - 2))) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_left hN1 _) hsum
  · intro hN2
    have hid : (N - 2 * J) * ((N - 2 * J) ^ 2 - 4) =
        (N - 2) * ((N - 2) ^ 2 - 3 * (N - 2) * (N - 2 * J) + 3 * (N - 2 * J) ^ 2 - 4) -
        8 * (J * (J - 1) * (J - 2)) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_left hN2 _) (dvd_mul_of_dvd_right hj 8)

/-- Combined modular divisibilities for any odd divisor `m` of `n * (n - 1) * (n - 2)`. -/
theorem odd_factor_mod_relations {n j t v m : ℕ}
    (hj : 3 ≤ j) (hjn : 2 * j ≤ n) (heq : n.choose 3 = 2 ^ t * v)
    (hvj : v ∣ j.choose 3) (hvk : v ∣ (n - j).choose 3)
    (hm : Odd m) (hmdvd : m ∣ n * (n - 1) * (n - 2)) :
    ((m : ℤ) ∣ (n : ℤ) → (m : ℤ) ∣ 6 * ((n : ℤ) - 2 * (j : ℤ)) ^ 2) ∧
    ((m : ℤ) ∣ (n : ℤ) - 1 → (m : ℤ) ∣ 3 * (((n : ℤ) - 2 * (j : ℤ)) ^ 2 - 1)) ∧
    ((m : ℤ) ∣ (n : ℤ) - 2 → (m : ℤ) ∣ ((n : ℤ) - 2 * (j : ℤ)) * (((n : ℤ) - 2 * (j : ℤ)) ^ 2 - 4)) := by
  have hm3v : (m : ℤ) ∣ 3 * (v : ℤ) := by
    simpa using Int.ofNat_dvd.mpr (odd_dvd_three_mul_of_choose_three heq hm hmdvd)
  have hcubj := hm3v.trans (int_three_mul_dvd_cubic hj hvj)
  have hcubk0 := hm3v.trans (int_three_mul_dvd_cubic (by omega : 3 ≤ n - j) hvk)
  have hcast : ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) := by omega
  rw [hcast] at hcubk0
  exact cubic_mod_relations hcubj hcubk0

/-- The `i = 3`, `n = 2 * j` center case for all `j ≥ 4`. -/
theorem i3_even_center {n j : ℕ} (hj : 4 ≤ j) (hcenter : n = 2 * j) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  by_contra hno
  obtain ⟨t, v, hv, heq⟩ := Nat.exists_eq_two_pow_mul_odd
    (Nat.ne_of_gt (Nat.choose_pos (by omega : 3 ≤ n)))
  have hcop : v.Coprime (n.choose j) := by
    by_contra hnc
    obtain ⟨p, hp, hpv, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp2 : p ≠ 2 := by
      intro heq2; subst heq2
      exact (Nat.prime_two.coprime_iff_not_dvd.mp hv.coprime_two_left) hpv
    exact hno ⟨p, hp, by have := hp.two_le; omega,
      Nat.dvd_gcd (hpv.trans (heq ▸ dvd_mul_left v _)) hpj⟩
  have hdvd := divisor_transfer_both (n := n) (i := 3) (j := j) (d := v)
    (by omega) (by omega) (by omega) (heq ▸ dvd_mul_left v _) hcop
  have hvj : v ∣ j.choose 3 := hdvd.trans (Nat.gcd_dvd_left _ _)
  have hvk : v ∣ (n - j).choose 3 := hdvd.trans (Nat.gcd_dvd_right _ _)
  have hn1_odd : Odd (n - 1) := Nat.odd_iff.mpr (by omega)
  have hrel := odd_factor_mod_relations (by omega) (by omega) heq hvj hvk hn1_odd
    ⟨n * (n - 2), by ring⟩
  obtain ⟨k, hk⟩ := hrel.2.1 ⟨1, by omega⟩
  have hN1 : (n - 1 : ℕ) * k.natAbs = 3 := by
    have h1 : (((n - 1 : ℕ) : ℤ) * k).natAbs =
        (3 * (((n : ℤ) - 2 * (j : ℤ)) ^ 2 - 1)).natAbs := by rw [hk]
    rw [Int.natAbs_mul, Int.natAbs_natCast, show (n : ℤ) - 2 * (j : ℤ) = 0 by omega] at h1
    simpa using h1
  rcases Nat.eq_zero_or_pos k.natAbs with h0 | hpos
  · rw [h0, mul_zero] at hN1; omega
  · have : 7 * 1 ≤ (n - 1) * k.natAbs := Nat.mul_le_mul (by omega) hpos
    omega

/-- The central band implies the linear bound `256 * d ≤ n`. -/
theorem band_linear_bound {n d : ℕ} (hn : 65536 ≤ n) (hband : 2 ^ 36 * d ^ 6 ≤ n ^ 5) :
    256 * d ≤ n := by
  have h6 : (256 * d) ^ 6 ≤ n ^ 6 := by
    calc (256 * d) ^ 6 = 4096 * (2 ^ 36 * d ^ 6) := by ring
      _ ≤ 4096 * n ^ 5 := Nat.mul_le_mul_left 4096 hband
      _ ≤ n * n ^ 5 := Nat.mul_le_mul_right (n ^ 5) (by omega)
      _ = n ^ 6 := by ring
  by_contra hlt
  have hpow : n ^ 6 < (256 * d) ^ 6 :=
    Nat.pow_lt_pow_left (by omega : n < 256 * d) (by decide : 6 ≠ 0)
  omega

/-- Sharp linear bound `406 * d ≤ n` on the central band for `n ≥ 65536`. -/
theorem band_sharp_linear_bound {n d : ℕ} (hn : 65536 ≤ n) (hband : 2 ^ 36 * d ^ 6 ≤ n ^ 5) :
    406 * d ≤ n := by
  have h6 : (406 * d) ^ 6 ≤ n ^ 6 := by
    calc (406 * d) ^ 6 = 406 ^ 6 * d ^ 6 := by ring
      _ ≤ (65536 * 2 ^ 36) * d ^ 6 :=
        Nat.mul_le_mul_right (d ^ 6) (by decide : 406 ^ 6 ≤ 65536 * 2 ^ 36)
      _ = 65536 * (2 ^ 36 * d ^ 6) := by ring
      _ ≤ 65536 * n ^ 5 := Nat.mul_le_mul_left 65536 hband
      _ ≤ n * n ^ 5 := Nat.mul_le_mul_right (n ^ 5) hn
      _ = n ^ 6 := by ring
  by_contra hlt
  have hpow : n ^ 6 < (406 * d) ^ 6 :=
    Nat.pow_lt_pow_left (by omega : n < 406 * d) (by decide : 6 ≠ 0)
  omega

/-- Any solution to the dyadic ratio equation `c * n.choose 3 = 2 ^ t * j.choose 3`
with `1 ≤ c` and `8 * c < 2 ^ t` inside the central band (`n ≥ 65536`,
`2 ^ 36 * (n - 2 * j) ^ 6 ≤ n ^ 5`) must have `11 ≤ t`. In particular, the central
band is completely disjoint from the `t ∈ {4, 5}` genus-1 families and all `t ≤ 10`. -/
theorem central_band_requires_t_ge_11 {n j t c : ℕ}
    (hn : 65536 ≤ n) (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hband : 2 ^ 36 * (n - 2 * j) ^ 6 ≤ n ^ 5)
    (hc : 1 ≤ c) (h8c : 8 * c < 2 ^ t)
    (hce : c * n.choose 3 = 2 ^ t * j.choose 3) : 11 ≤ t := by
  by_contra hlt
  have ht10 : t ≤ 10 := by omega
  have hratio : 128 * (8 * (6 * j.choose 3)) ≤ 127 * (6 * n.choose 3) := by
    have hc_bound : 8 * c ≤ 2 ^ t - 8 := by
      interval_cases t <;> omega
    have hmul : (8 * c) * n.choose 3 ≤ (2 ^ t - 8) * n.choose 3 :=
      Nat.mul_le_mul_right _ hc_bound
    have hce8 : (8 * c) * n.choose 3 = 8 * (2 ^ t * j.choose 3) := by
      calc (8 * c) * n.choose 3 = 8 * (c * n.choose 3) := by ring
        _ = 8 * (2 ^ t * j.choose 3) := by rw [hce]
    interval_cases t <;> omega
  have hsharp := band_sharp_linear_bound hn hband
  have h6n := six_mul_choose_three n
  have h6j := six_mul_choose_three j
  have h8j : 8 * (6 * j.choose 3) = (2 * j) * (2 * j - 2) * (2 * j - 4) := by
    obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 2 := ⟨j - 2, by omega⟩
    rw [h6j, show j0 + 2 - 1 = j0 + 1 by omega, show j0 + 2 - 2 = j0 by omega,
      show 2 * (j0 + 2) - 2 = 2 * j0 + 2 by omega, show 2 * (j0 + 2) - 4 = 2 * j0 by omega]
    ring
  rw [h6n, h8j] at hratio
  have hl1 : 40400 * n ≤ 40500 * (2 * j) := by omega
  have hl2 : 40398 * (n - 1) ≤ 40500 * (2 * j - 2) := by omega
  have hl3 : 40396 * (n - 2) ≤ 40500 * (2 * j - 4) := by omega
  have hm12 := Nat.mul_le_mul hl1 hl2
  have hm123 := Nat.mul_le_mul hm12 hl3
  have hpos : 0 < n * (n - 1) * (n - 2) := by
    rw [← h6n]
    exact Nat.mul_pos (by decide) (Nat.choose_pos (by omega : 3 ≤ n))
  have hcomb : (40400 * 40398 * 40396) * (n * (n - 1) * (n - 2)) ≤
      40500 ^ 3 * ((2 * j) * (2 * j - 2) * (2 * j - 4)) := by
    calc (40400 * 40398 * 40396) * (n * (n - 1) * (n - 2)) =
          (40400 * n * (40398 * (n - 1))) * (40396 * (n - 2)) := by ring
      _ ≤ (40500 * (2 * j) * (40500 * (2 * j - 2))) * (40500 * (2 * j - 4)) := hm123
      _ = 40500 ^ 3 * ((2 * j) * (2 * j - 2) * (2 * j - 4)) := by ring
  omega

/-- Elimination of `n ≡ 2 (mod 4)` (and the even center `d = 0`). -/
theorem elim_mod4_two {N D : ℤ} (hN : 65536 ≤ N) (hD0 : 0 ≤ D) (hDlin : 256 * D ≤ N)
    (hNmod : N % 4 = 2) (hDmod : D % 2 = 0)
    (hN1 : N - 1 ∣ 3 * (D ^ 2 - 1)) (hN0 : N ∣ 6 * D ^ 2) : False := by
  obtain ⟨k1, hk1⟩ := hN1
  obtain ⟨k0, hk0⟩ := hN0
  have hDpos : 2 ≤ D := by
    by_contra hlt
    have hD_eq : D = 0 := by omega
    rw [hD_eq] at hk1
    rcases le_or_gt k1 (-1) with hle | hgt
    · nlinarith
    · have : 0 ≤ k1 := by omega
      nlinarith
  have hk1_pos : 1 ≤ k1 := by
    by_contra hle
    have : k1 ≤ 0 := by omega
    nlinarith
  have hD2_lt : 6 * (D ^ 2 - 1) < (N - 1) * (N + 6) := by nlinarith
  have hk1_lt : 2 * k1 < N + 6 := by nlinarith
  have hrel : N * (2 * k1 - k0) = 2 * k1 - 6 := by
    linear_combination -2 * hk1 + hk0
  have hzero : 2 * k1 - k0 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * k1 - k0 ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ 2 * k1 - k0 := by omega
      nlinarith
  rw [hzero, mul_zero] at hrel
  have hk1_eq : k1 = 3 := by omega
  have hk0_eq : k0 = 6 := by omega
  have hND : D ^ 2 = N := by nlinarith
  obtain ⟨d0, rfl⟩ : ∃ d0, D = 2 * d0 := ⟨D / 2, by omega⟩
  have hN4 : N = 4 * d0 ^ 2 := by linear_combination -hND
  omega

/-- Elimination of odd `n` in the central band. -/
theorem elim_odd {n : ℕ} {D : ℤ} (hn : 65536 ≤ n) (hn_odd : n % 2 = 1)
    (hD0 : 1 ≤ D) (hD_odd : D % 2 = 1)
    (hDlin : 256 * D ≤ (n : ℤ)) (hD6 : 65536 * D ^ 6 ≤ (n : ℤ) ^ 5)
    (hN0 : (n : ℤ) ∣ 3 * D ^ 2)
    (hN2 : ((n : ℤ) - 2) ∣ D * (D ^ 2 - 4)) : False := by
  obtain ⟨N, hN_def⟩ : ∃ N : ℤ, N = (n : ℤ) := ⟨(n : ℤ), rfl⟩
  rw [← hN_def] at hDlin hD6 hN0 hN2
  have hN : 65536 ≤ N := by omega
  obtain ⟨k0, hk0⟩ := hN0
  have hk0_pos : 1 ≤ k0 := by
    by_contra hle
    have : k0 ≤ 0 := by omega
    nlinarith
  have hk0_ne6 : k0 ≠ 6 := by
    intro hk6
    subst hk6
    obtain ⟨d0, rfl⟩ : ∃ d0, D = 2 * d0 + 1 := ⟨D / 2, by omega⟩
    have : 12 * (d0 ^ 2 + d0) + 3 = 6 * N := by linear_combination hk0
    omega
  have hdvd2 : ((n - 2 : ℕ) : ℤ) ∣ 2 * (D * (k0 - 6)) := by
    rw [show ((n - 2 : ℕ) : ℤ) = N - 2 by omega]
    obtain ⟨q, hq⟩ := hN2
    refine ⟨3 * q - D * k0, ?_⟩
    linear_combination 3 * hq - D * hk0
  have hn2_odd : Odd (n - 2) := Nat.odd_iff.mpr (by omega)
  have hdvd1 : ((n - 2 : ℕ) : ℤ) ∣ D * (k0 - 6) :=
    int_odd_dvd_of_dvd_two_mul hn2_odd hdvd2
  rw [show ((n - 2 : ℕ) : ℤ) = N - 2 by omega] at hdvd1
  obtain ⟨l0, hl0⟩ := hdvd1
  have hk0_ge12 : 12 ≤ k0 := by
    by_contra hlt
    rcases lt_or_gt_of_ne hk0_ne6 with hlt6 | hgt6
    · have hl0_neg : l0 ≤ -1 := by
        by_contra hge
        have : 0 ≤ l0 := by omega
        nlinarith
      have : (N - 2) * (-l0) = D * (6 - k0) := by linear_combination hl0
      nlinarith
    · have hl0_pos : 1 ≤ l0 := by
        by_contra hle
        have : l0 ≤ 0 := by omega
        nlinarith
      nlinarith
  obtain ⟨v0, hv0⟩ : ∃ v0 : ℤ, (N - 2) ^ 2 * v0 = 4 * k0 * (k0 - 6) ^ 2 := by
    refine ⟨6 * l0 ^ 2 - (3 * D * l0 - k0 * (k0 - 6)) * (k0 - 6), ?_⟩
    linear_combination -6 * ((N - 2) * l0 + D * (k0 - 6)) * hl0
      + (N - 2) * (k0 - 6) * (3 * D * hl0 - (k0 - 6) * hk0)
      + 2 * (k0 - 6) ^ 2 * hk0
  have hv0_pos : 1 ≤ v0 := by
    by_contra hle
    have : v0 ≤ 0 := by omega
    have hpos : 0 < 4 * k0 * (k0 - 6) ^ 2 := by nlinarith
    nlinarith
  have hle_k0 : (N - 2) ^ 2 < 4 * k0 ^ 3 := by
    have : 4 * k0 * (k0 - 6) ^ 2 < 4 * k0 ^ 3 := by nlinarith
    nlinarith
  have hN_pos : 0 < N := by omega
  have hN3_lt : N ^ 3 * (N - 2) ^ 2 < 108 * D ^ 6 := by
    have hmul : N ^ 3 * (N - 2) ^ 2 < N ^ 3 * (4 * k0 ^ 3) :=
      mul_lt_mul_of_pos_left hle_k0 (by positivity)
    have hcube : N ^ 3 * (4 * k0 ^ 3) = 108 * D ^ 6 := by
      calc N ^ 3 * (4 * k0 ^ 3) = 4 * (N * k0) ^ 3 := by ring
        _ = 4 * (3 * D ^ 2) ^ 3 := by rw [← hk0]
        _ = 108 * D ^ 6 := by ring
    linarith
  have hN2_ge : N ^ 2 ≤ 4 * (N - 2) ^ 2 := by nlinarith
  have hN5_le : N ^ 5 ≤ 4 * (N ^ 3 * (N - 2) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hN2_ge (by positivity : 0 ≤ N ^ 3)
    linarith [show N ^ 3 * N ^ 2 = N ^ 5 by ring,
      show N ^ 3 * (4 * (N - 2) ^ 2) = 4 * (N ^ 3 * (N - 2) ^ 2) by ring]
  have hN5_pos : 0 < N ^ 5 := by positivity
  linarith

/-- Elimination of `4 ∣ n` in the central band. -/
theorem elim_mod4_zero {N D B : ℤ} (hN : 65536 ≤ N) (hD0 : 0 ≤ D) (hDlin : 256 * D ≤ N)
    (hD6 : 65536 * D ^ 6 ≤ N ^ 5)
    (hNmod : N % 4 = 0) (hDmod : D % 2 = 0) (hNB : N = 2 * B + 2)
    (hN1 : N - 1 ∣ 3 * (D ^ 2 - 1))
    (hB : B ∣ D * (D ^ 2 - 4)) : False := by
  have hN1_eq : N - 1 = 2 * B + 1 := by omega
  have hN3_eq : N - 3 = 2 * B - 1 := by omega
  obtain ⟨k, hk⟩ := hN1
  have hDpos : 2 ≤ D := by
    by_contra hlt
    have hD_eq : D = 0 := by omega
    rw [hD_eq] at hk
    rcases le_or_gt k (-1) with hle | hgt
    · nlinarith
    · have : 0 ≤ k := by omega
      nlinarith
  have hk_pos : 1 ≤ k := by
    by_contra hle
    have : k ≤ 0 := by omega
    nlinarith
  have hk_ne9 : k ≠ 9 := by
    intro hk9
    subst hk9
    obtain ⟨d0, rfl⟩ : ∃ d0, D = 2 * d0 := ⟨D / 2, by omega⟩
    obtain ⟨n0, hN0⟩ : ∃ n0, N = 4 * n0 := ⟨N / 4, by omega⟩
    rw [hN0] at hk
    have : 12 * d0 ^ 2 - 3 = 36 * n0 - 9 := by linear_combination hk
    omega
  rw [hN1_eq] at hk
  have hdvdB : B ∣ D * (k - 9) := by
    obtain ⟨q, hq⟩ := hB
    refine ⟨3 * q - 2 * D * k, ?_⟩
    linear_combination 3 * hq - D * hk
  obtain ⟨l, hl⟩ := hdvdB
  have hk_ge18 : 18 ≤ k := by
    by_contra hlt
    rcases lt_or_gt_of_ne hk_ne9 with hlt9 | hgt9
    · have hl_neg : l ≤ -1 := by
        by_contra hge
        have : 0 ≤ l := by omega
        nlinarith
      have : B * (-l) = D * (9 - k) := by linear_combination hl
      nlinarith
    · have hl_pos : 1 ≤ l := by
        by_contra hle
        have : l ≤ 0 := by omega
        nlinarith
      nlinarith
  obtain ⟨v2, hv2⟩ : ∃ v2 : ℤ, B ^ 2 * v2 = (k - 9) * ((k - 3) ^ 2 + 36 * (N - 3)) := by
    refine ⟨3 * l ^ 2 - 2 * (3 * D * l - 2 * k * (k - 9)) * (k - 12), ?_⟩
    rw [hN3_eq]
    linear_combination -3 * (B * l + D * (k - 9)) * hl
      + 2 * B * (k - 12) * (3 * D * hl - (k - 9) * hk)
      + (k - 9) ^ 2 * hk
  have hv2_pos : 1 ≤ v2 := by
    by_contra hle
    have : v2 ≤ 0 := by omega
    have hpos : 0 < (k - 9) * ((k - 3) ^ 2 + 36 * (N - 3)) := by nlinarith
    nlinarith
  have hB2_lt : B ^ 2 < k ^ 3 + 36 * N * k := by
    have : (k - 9) * ((k - 3) ^ 2 + 36 * (N - 3)) < k ^ 3 + 36 * N * k := by nlinarith
    nlinarith
  rw [← hN1_eq] at hk
  have hN_pos : 0 < N := by omega
  have hN1_pos : 0 < N - 1 := by omega
  have hmul : (N - 1) ^ 3 * B ^ 2 < 27 * D ^ 6 + 108 * (N * (N - 1) ^ 2 * D ^ 2) := by
    have h1 : (N - 1) ^ 3 * B ^ 2 < (N - 1) ^ 3 * (k ^ 3 + 36 * N * k) :=
      mul_lt_mul_of_pos_left hB2_lt (by positivity)
    have h2 : (N - 1) * k < 3 * D ^ 2 := by linarith
    have h3 : ((N - 1) * k) ^ 2 < (3 * D ^ 2) ^ 2 := by nlinarith
    have h4 : ((N - 1) * k) ^ 3 < (3 * D ^ 2) ^ 3 := by nlinarith
    have h5 : 36 * N * (N - 1) ^ 2 * ((N - 1) * k) < 36 * N * (N - 1) ^ 2 * (3 * D ^ 2) :=
      mul_lt_mul_of_pos_left h2 (by positivity)
    linarith [show (N - 1) ^ 3 * (k ^ 3 + 36 * N * k) =
        ((N - 1) * k) ^ 3 + 36 * N * (N - 1) ^ 2 * ((N - 1) * k) by ring,
      show (3 * D ^ 2) ^ 3 = 27 * D ^ 6 by ring,
      show 36 * N * (N - 1) ^ 2 * (3 * D ^ 2) = 108 * (N * (N - 1) ^ 2 * D ^ 2) by ring]
  have hD2 : 65536 * D ^ 2 ≤ N ^ 2 := by nlinarith
  have hN1_le : (N - 1) ^ 2 ≤ N ^ 2 := by nlinarith
  have hterm2 : 65536 * (N * (N - 1) ^ 2 * D ^ 2) ≤ N ^ 5 := by
    have ha : N * (N - 1) ^ 2 * (65536 * D ^ 2) ≤ N * (N - 1) ^ 2 * N ^ 2 :=
      mul_le_mul_of_nonneg_left hD2 (by positivity)
    have hb : N ^ 3 * (N - 1) ^ 2 ≤ N ^ 3 * N ^ 2 :=
      mul_le_mul_of_nonneg_left hN1_le (by positivity)
    linarith [show 65536 * (N * (N - 1) ^ 2 * D ^ 2) = N * (N - 1) ^ 2 * (65536 * D ^ 2) by ring,
      show N * (N - 1) ^ 2 * N ^ 2 = N ^ 3 * (N - 1) ^ 2 by ring,
      show N ^ 3 * N ^ 2 = N ^ 5 by ring]
  have hB_ge : N ^ 2 ≤ 9 * B ^ 2 := by nlinarith
  have hN1_ge1 : N ≤ 2 * (N - 1) := by linarith
  have hN1_ge2 : N ^ 2 ≤ 4 * (N - 1) ^ 2 := by nlinarith
  have hN1_ge3 : N ^ 3 ≤ 8 * (N - 1) ^ 3 := by nlinarith
  have hLHS : N ^ 5 ≤ 72 * ((N - 1) ^ 3 * B ^ 2) := by
    have ha : N ^ 3 * N ^ 2 ≤ N ^ 3 * (9 * B ^ 2) :=
      mul_le_mul_of_nonneg_left hB_ge (by positivity)
    have hb : N ^ 3 * (9 * B ^ 2) ≤ (8 * (N - 1) ^ 3) * (9 * B ^ 2) :=
      mul_le_mul_of_nonneg_right hN1_ge3 (by positivity)
    linarith [show N ^ 3 * N ^ 2 = N ^ 5 by ring,
      show (8 * (N - 1) ^ 3) * (9 * B ^ 2) = 72 * ((N - 1) ^ 3 * B ^ 2) by ring]
  have hN5_pos : 0 < N ^ 5 := by positivity
  linarith

/-- The `i = 3` central-band theorem (V3R1T4S PR #464): for `n ≥ 65536`, `4 ≤ j ≤ n / 2`,
and `2 ^ 36 * (n - 2 * j) ^ 6 ≤ n ^ 5`, an odd prime divides both `n.choose 3` and `n.choose j`. -/
theorem i3_central_band {n j : ℕ} (hn : 65536 ≤ n) (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hband : 2 ^ 36 * (n - 2 * j) ^ 6 ≤ n ^ 5) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  by_contra hno
  obtain ⟨t, v, hv, heq⟩ := Nat.exists_eq_two_pow_mul_odd
    (Nat.ne_of_gt (Nat.choose_pos (by omega : 3 ≤ n)))
  have hcop : v.Coprime (n.choose j) := by
    by_contra hnc
    obtain ⟨p, hp, hpv, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp2 : p ≠ 2 := by
      intro heq2
      subst heq2
      exact (Nat.prime_two.coprime_iff_not_dvd.mp hv.coprime_two_left) hpv
    exact hno ⟨p, hp, by have := hp.two_le; omega,
      Nat.dvd_gcd (hpv.trans (heq ▸ dvd_mul_left v _)) hpj⟩
  have hdvd := divisor_transfer_both (n := n) (i := 3) (j := j) (d := v)
    (by omega) (by omega) (by omega) (heq ▸ dvd_mul_left v _) hcop
  have hvj : v ∣ j.choose 3 := hdvd.trans (Nat.gcd_dvd_left _ _)
  have hvk : v ∣ (n - j).choose 3 := hdvd.trans (Nat.gcd_dvd_right _ _)
  have hdlin := band_linear_bound hn hband
  have hband16 : 65536 * (n - 2 * j) ^ 6 ≤ n ^ 5 :=
    (Nat.mul_le_mul_right _ (by decide : 65536 ≤ 2 ^ 36)).trans hband
  let N : ℤ := (n : ℤ)
  let J : ℤ := (j : ℤ)
  let D : ℤ := N - 2 * J
  have hD_cast : ((n - 2 * j : ℕ) : ℤ) = D := by omega
  have hN : 65536 ≤ N := by omega
  have hD0 : 0 ≤ D := by omega
  have hDlin' : 256 * D ≤ N := by omega
  have hD6 : 65536 * D ^ 6 ≤ N ^ 5 := by
    have hcast : ((65536 * (n - 2 * j) ^ 6 : ℕ) : ℤ) ≤ ((n ^ 5 : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hband16
    simpa [hD_cast] using hcast
  rcases (show n % 2 = 1 ∨ n % 4 = 2 ∨ n % 4 = 0 by omega) with hodd | hmod2 | hmod0
  · have hn_odd : Odd n := Nat.odd_iff.mpr hodd
    have hn2_odd : Odd (n - 2) := Nat.odd_iff.mpr (by omega)
    have hrel_n := odd_factor_mod_relations (by omega) (by omega) heq hvj hvk hn_odd
      ⟨(n - 1) * (n - 2), by ring⟩
    have hrel_n2 := odd_factor_mod_relations (by omega) (by omega) heq hvj hvk hn2_odd
      ⟨n * (n - 1), by ring⟩
    have hN0_6 : (n : ℤ) ∣ 2 * (3 * D ^ 2) := by
      have h1 := hrel_n.1 (dvd_refl _)
      rwa [show 6 * ((n : ℤ) - 2 * (j : ℤ)) ^ 2 = 2 * (3 * D ^ 2) by dsimp [D, N, J]; ring] at h1
    have hN0 : (n : ℤ) ∣ 3 * D ^ 2 := int_odd_dvd_of_dvd_two_mul hn_odd hN0_6
    have hN2 : (n : ℤ) - 2 ∣ D * (D ^ 2 - 4) := by
      have hcast2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
      rw [← hcast2]
      exact hrel_n2.2.2 ⟨1, by omega⟩
    exact elim_odd hn hodd (by omega) (by omega) hDlin' hD6 hN0 hN2
  · have hn1_odd : Odd (n - 1) := Nat.odd_iff.mpr (by omega)
    have hnh_odd : Odd (n / 2) := Nat.odd_iff.mpr (by omega)
    have hrel_n1 := odd_factor_mod_relations (by omega) (by omega) heq hvj hvk hn1_odd
      ⟨n * (n - 2), by ring⟩
    have hdvd_nh : n / 2 ∣ n * (n - 1) * (n - 2) :=
      dvd_trans (dvd_trans ⟨2, by omega⟩ (dvd_mul_right n (n - 1))) (dvd_mul_right _ (n - 2))
    have hrel_nh := odd_factor_mod_relations (by omega) (by omega) heq hvj hvk hnh_odd hdvd_nh
    have hN1 : N - 1 ∣ 3 * (D ^ 2 - 1) := by
      have hcast1 : ((n - 1 : ℕ) : ℤ) = N - 1 := by omega
      rw [← hcast1]
      exact hrel_n1.2.1 ⟨1, by omega⟩
    have hnh6 : ((n / 2 : ℕ) : ℤ) ∣ 2 * (3 * D ^ 2) := by
      have hdvdN : ((n / 2 : ℕ) : ℤ) ∣ N := ⟨2, by omega⟩
      have h1 := hrel_nh.1 hdvdN
      rwa [show 6 * ((n : ℤ) - 2 * (j : ℤ)) ^ 2 = 2 * (3 * D ^ 2) by dsimp [D, N, J]; ring] at h1
    have hnh3 : ((n / 2 : ℕ) : ℤ) ∣ 3 * D ^ 2 := int_odd_dvd_of_dvd_two_mul hnh_odd hnh6
    have hN0 : N ∣ 6 * D ^ 2 := by
      obtain ⟨q, hq⟩ := hnh3
      refine ⟨q, ?_⟩
      have : N = 2 * ((n / 2 : ℕ) : ℤ) := by omega
      linear_combination 2 * hq - q * this
    exact elim_mod4_two hN hD0 hDlin' (by omega) (by omega) hN1 hN0
  · have hn1_odd : Odd (n - 1) := Nat.odd_iff.mpr (by omega)
    have hB_odd : Odd ((n - 2) / 2) := Nat.odd_iff.mpr (by omega)
    have hrel_n1 := odd_factor_mod_relations (by omega) (by omega) heq hvj hvk hn1_odd
      ⟨n * (n - 2), by ring⟩
    have hdvd_B : (n - 2) / 2 ∣ n * (n - 1) * (n - 2) :=
      dvd_trans ⟨2, by omega⟩ (dvd_mul_left (n - 2) (n * (n - 1)))
    have hrel_B := odd_factor_mod_relations (by omega) (by omega) heq hvj hvk hB_odd hdvd_B
    have hN1 : N - 1 ∣ 3 * (D ^ 2 - 1) := by
      have hcast1 : ((n - 1 : ℕ) : ℤ) = N - 1 := by omega
      rw [← hcast1]
      exact hrel_n1.2.1 ⟨1, by omega⟩
    have hB : (((n - 2) / 2 : ℕ) : ℤ) ∣ D * (D ^ 2 - 4) :=
      hrel_B.2.2 ⟨2, by omega⟩
    exact elim_mod4_zero hN hD0 hDlin' hD6 (by omega) (by omega) (by omega) hN1 hB

end Erdos699Partial


/- ===== from Erdos699I3Sixteen ===== -/

/-!
Local follow-up to `Erdos699Partial` for the remaining case i = 3, 16 ∣ C(n,3).
This file does NOT prove the bounty target and does not close that case.  It proves
(1) the residue classes of n forced by `16 ∣ C(n,3)`, and (2) an exact structure
statement that any counterexample in that case must satisfy.
-/

namespace Erdos699Partial

/-- `16 ∣ C(n,3)` forces `n % 32 ∈ {0,1,2,16,18}` (for `n ≥ 3`). -/
theorem sixteen_dvd_choose_three_residue {n : ℕ} (hn : 3 ≤ n) (h : 16 ∣ n.choose 3) :
    n % 32 = 0 ∨ n % 32 = 1 ∨ n % 32 = 2 ∨ n % 32 = 16 ∨ n % 32 = 18 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h6 := six_mul_choose_three (k + 2)
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at h6
  have h32 : (k + 2) * (k + 1) * k % 32 = 0 := by omega
  have key : (k + 2) * (k + 1) * k % 32 =
      ((k % 32 + 2) * (k % 32 + 1) * (k % 32)) % 32 := by
    simp [Nat.mul_mod, Nat.add_mod]
  rw [key] at h32
  have hr : k % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have hn32 : (k + 2) % 32 = (k % 32 + 2) % 32 := by omega
  generalize k % 32 = r at *
  interval_cases r <;> omega

/-- Exact structure of a counterexample to the `i = 3` case with `16 ∣ C(n,3)`:
if no prime `p ≥ 3` divides both `C(n,3)` and `C(n,j)`, then writing `C(n,3) = 2^t v`
with `v` odd, we have `t ≥ 4`, `C(j,3) = c v` with `1 ≤ c` and `8 c < 2^t`, and also
`v ∣ C(n-j,3)`. -/
theorem i3_sixteen_structure {n j : ℕ} (hj : 3 < j) (hjn : j ≤ n / 2)
    (h16 : 16 ∣ n.choose 3)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    ∃ t v c : ℕ, 4 ≤ t ∧ Odd v ∧ n.choose 3 = 2 ^ t * v ∧
      j.choose 3 = c * v ∧ 1 ≤ c ∧ 8 * c < 2 ^ t ∧ v ∣ (n - j).choose 3 := by
  obtain ⟨t, v, hv, heq⟩ := Nat.exists_eq_two_pow_mul_odd
    (Nat.ne_of_gt (Nat.choose_pos (by omega : 3 ≤ n)))
  have ht : 4 ≤ t := by
    by_contra hlt
    have h8 : 2 ^ t ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t ≤ 3) |>.trans
      (by norm_num)
    have hcop : Nat.Coprime 16 v := by
      have : Nat.Coprime 2 v := hv.coprime_two_left
      simpa using this.pow_left 4
    rw [heq] at h16
    have h16t : 16 ∣ 2 ^ t := hcop.dvd_of_dvd_mul_right h16
    have := Nat.le_of_dvd (by positivity) h16t
    omega
  have hcop : v.Coprime (n.choose j) := by
    by_contra hnc
    obtain ⟨p, hp, hpv, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp2 : p ≠ 2 := by
      intro heq2
      subst heq2
      exact (Nat.prime_two.coprime_iff_not_dvd.mp hv.coprime_two_left) hpv
    exact hno ⟨p, hp, by have := hp.two_le; omega,
      Nat.dvd_gcd (hpv.trans (heq ▸ dvd_mul_left v _)) hpj⟩
  have hdvd := divisor_transfer_both (n := n) (i := 3) (j := j) (d := v)
    (by omega) (by omega) (by omega) (heq ▸ dvd_mul_left v _) hcop
  obtain ⟨c, hc⟩ := hdvd.trans (Nat.gcd_dvd_left _ _)
  have hvpos : 0 < v := hv.pos
  have hcpos : 0 < c := by
    have := Nat.choose_pos (by omega : 3 ≤ j)
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · simp [h0] at hc; omega
    · exact h0
  have hsize := eight_mul_choose_three_lt (by omega : 3 ≤ j) (by omega : 2 * j ≤ n)
  refine ⟨t, v, c, ht, hv, heq, by rw [hc, mul_comm], hcpos, ?_,
    hdvd.trans (Nat.gcd_dvd_right _ _)⟩
  rw [heq, hc] at hsize
  by_contra hge
  have : 2 ^ t * v ≤ 8 * c * v := Nat.mul_le_mul_right v (by omega)
  nlinarith

end Erdos699Partial


/- ===== from Erdos699I3Reduction ===== -/


/-!
Unconditional structural reductions and low-valuation (`v₂(C(n,3)) ≤ 10`) closure
for the `i = 3` case of Erdős problem 699.

Main results proved in this file without `sorry`, `admit`, new axioms, or `native_decide`:

1. `i3_sum_diff_identities`:
   Exact polynomial identities combining both forced conditions `2^t C(j,3) = c C(n,3)`
   and `2^t C(n-j,3) = c' C(n,3)`:
   - `(T - c - cp) * N * (N - 1) = 3 * T * J * (N - J)`
   - `N * ((2 * T + c + cp) * (N - 2 * J) - 3 * (cp - c) * (N - 2)) = 6 * T * (N - 2 * J)`.

2. `erdos_699_i3_of_not_four_dvd`:
   Unconditional proof of Erdős 699 for `i = 3` whenever `¬ (4 ∣ n)` (all `n` odd and
   all `n ≡ 2 (mod 4)`), for all `n` and `j` with `1 ≤ 3 < j ≤ n / 2`.
   In particular, residue classes `1, 2, 18 (mod 32)` from `sixteen_dvd_choose_three_residue`
   are completely eliminated for all `n`.

3. `i3_four_dvd_reduction`:
   Exact 0-dimensional Diophantine reduction for `4 ∣ n` and any fixed `t = v₂(C(n,3)) ≥ 4`:
   writing `K = 2^(t-1)`, we have `n = 2 * K * u` with `u` odd, `3 * j = a * u` with
   `1 ≤ a < 3 * K`, and positive integers `M0, m ≥ 1` such that
   `(2 * K * u - 1) * M0 = a * (6 * K - a)` and `(K * u - 1) * m = (3 * K - a) * M0`,
   with `4 * u * (K * u - 1) < 27 * K ^ 2`.

4. `no_counterexample_i3_not_dvd_2048`:
   Complete unconditional proof of Erdős 699 for `i = 3` whenever `¬ (2048 ∣ n.choose 3)`
   (i.e. `v₂(C(n,3)) ≤ 10`), closing all `t ∈ {4, 5}` ("genus-1") families and all
   `6 ≤ t ≤ 10` families up to the threshold `t = 11` of the PR #464 central band.

5. `i3_counterexample_requires_2048_and_outside_band`:
   Any counterexample `(n, j)` for `i = 3` with `n ≥ 65536` and `4 ≤ j ≤ n / 2` must satisfy
   `4 ∣ n`, `2048 ∣ n.choose 3`, and `n ^ 5 < 2 ^ 36 * (n - 2 * j) ^ 6`.
-/

namespace Erdos699Partial

/-- Cubic polynomial evaluation on `ℤ` agrees with six times the binomial coefficient. -/
lemma int_cubic_eq_six_mul_choose_three (n : ℕ) (hn : 3 ≤ n) :
    (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) = 6 * (n.choose 3 : ℤ) := by
  obtain ⟨n0, rfl⟩ : ∃ n0, n = n0 + 2 := ⟨n - 2, by omega⟩
  have h6 := six_mul_choose_three (n0 + 2)
  rw [show n0 + 2 - 1 = n0 + 1 by omega, show n0 + 2 - 2 = n0 by omega] at h6
  have hcast := congrArg (Nat.cast : ℕ → ℤ) h6
  push_cast at hcast ⊢
  linear_combination -hcast

/-- Iterated Euclid's lemma in `ℤ` for powers of `2` against an odd integer `M`. -/
lemma int_odd_dvd_of_dvd_two_pow_mul {M X : ℤ} (k : ℕ) {m : ℕ} (hm : Odd m) (hmM : (m : ℤ) = M)
    (h : M ∣ (2 : ℤ) ^ k * X) : M ∣ X := by
  subst hmM
  induction' k with k ih generalizing X
  · simpa using h
  · apply ih
    apply int_odd_dvd_of_dvd_two_mul hm
    have hpow : (2 : ℤ) ^ (k + 1) * X = 2 * ((2 : ℤ) ^ k * X) := by ring
    rwa [← hpow]

/-- Exact sum (Vandermonde) and difference identities for `i = 3` counterexample candidates. -/
lemma i3_sum_diff_identities {N J T c cp : ℤ} (hN : 3 ≤ N)
    (hc : T * J * (J - 1) * (J - 2) = c * N * (N - 1) * (N - 2))
    (hcp : T * (N - J) * (N - J - 1) * (N - J - 2) = cp * N * (N - 1) * (N - 2)) :
    (T - c - cp) * N * (N - 1) = 3 * T * J * (N - J) ∧
    N * ((2 * T + c + cp) * (N - 2 * J) - 3 * (cp - c) * (N - 2)) = 6 * T * (N - 2 * J) := by
  have h1 : (N - 2) * ((T - c - cp) * N * (N - 1) - 3 * T * J * (N - J)) = 0 := by
    linear_combination hc + hcp
  have h2 : (N - 1) * (N - 2) *
      (N * ((2 * T + c + cp) * (N - 2 * J) - 3 * (cp - c) * (N - 2)) - 6 * T * (N - 2 * J)) = 0 := by
    linear_combination -(N - 2 * J) * (hc + hcp) + 3 * (N - 2) * (hcp - hc)
  have hne1 : N - 2 ≠ 0 := by omega
  have hne2 : (N - 1) * (N - 2) ≠ 0 := by nlinarith
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.mp h1 with h | h
    · exact False.elim (hne1 h)
    · linarith
  · rcases mul_eq_zero.mp h2 with h | h
    · exact False.elim (hne2 h)
    · linarith

/-- Elimination of any `i = 3` counterexample satisfying `N ∣ 3 * (N - 2 * J)` and `2 * J < N`. -/
lemma elim_dvd_three_mul_sub {n j t : ℕ} {c cp : ℤ} (hj : 4 ≤ j) (hjn : 2 * j < n)
    (hc : (2 : ℤ) ^ t * (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2) =
      c * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2))
    (hEq1 : ((2 : ℤ) ^ t - c - cp) * (n : ℤ) * ((n : ℤ) - 1) =
      3 * (2 : ℤ) ^ t * (j : ℤ) * ((n : ℤ) - (j : ℤ)))
    (hdvd : (n : ℤ) ∣ 3 * ((n : ℤ) - 2 * (j : ℤ))) : False := by
  let N : ℤ := (n : ℤ)
  let J : ℤ := (j : ℤ)
  let T : ℤ := (2 : ℤ) ^ t
  obtain ⟨q, hq⟩ := hdvd
  have hq_ge : 1 ≤ q := by
    by_contra hle
    have : q ≤ 0 := by omega
    nlinarith
  have hq_le : q ≤ 2 := by
    by_contra hgt
    have : 3 ≤ q := by omega
    nlinarith
  have hJ_ne : J ≠ 0 := by omega
  rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
  · have hN3J : N = 3 * J := by linarith
    rcases (show j % 2 = 1 ∨ j % 2 = 0 by omega) with hjodd | hjeven
    · have hm_odd : Odd (3 * j - 2) := Nat.odd_iff.mpr (by omega)
      have hm_cast : ((3 * j - 2 : ℕ) : ℤ) = 3 * J - 2 := by omega
      have hid : J * ((3 * J - 2) * (27 * c * (3 * J - 1) - T * (3 * J - 7)) -
          (2 : ℤ) ^ (t + 2) * 1) = 0 := by
        have hc' : T * J * (J - 1) * (J - 2) = c * (3 * J) * (3 * J - 1) * (3 * J - 2) := by
          simpa [N, J, T, hN3J] using hc
        have hpow : (2 : ℤ) ^ (t + 2) * 1 = 4 * T := by dsimp [T]; ring
        rw [hpow]
        linear_combination -9 * hc'
      have hdvd_pow : 3 * J - 2 ∣ (2 : ℤ) ^ (t + 2) * 1 := by
        rcases mul_eq_zero.mp hid with h | h
        · exact False.elim (hJ_ne h)
        · refine ⟨27 * c * (3 * J - 1) - T * (3 * J - 7), ?_⟩
          linarith
      have hdvd1 := int_odd_dvd_of_dvd_two_pow_mul (t + 2) hm_odd hm_cast hdvd_pow
      have hle1 := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdvd1
      omega
    · have hm_odd : Odd (3 * j - 1) := Nat.odd_iff.mpr (by omega)
      have hm_cast : ((3 * j - 1 : ℕ) : ℤ) = 3 * J - 1 := by omega
      have hid : J * ((3 * J - 1) * (T - 3 * c - 3 * cp) - (2 : ℤ) ^ (t + 1) * 1) = 0 := by
        have hEq1' : (T - c - cp) * (3 * J) * (3 * J - 1) = 3 * T * J * (3 * J - J) := by
          simpa [N, J, T, hN3J] using hEq1
        have hpow : (2 : ℤ) ^ (t + 1) * 1 = 2 * T := by dsimp [T]; ring
        rw [hpow]
        linear_combination hEq1'
      have hdvd_pow : 3 * J - 1 ∣ (2 : ℤ) ^ (t + 1) * 1 := by
        rcases mul_eq_zero.mp hid with h | h
        · exact False.elim (hJ_ne h)
        · refine ⟨T - 3 * c - 3 * cp, ?_⟩
          linarith
      have hdvd1 := int_odd_dvd_of_dvd_two_pow_mul (t + 1) hm_odd hm_cast hdvd_pow
      have hle1 := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdvd1
      omega
  · have hN6J : N = 6 * J := by linarith
    have hm_odd : Odd (6 * j - 1) := Nat.odd_iff.mpr (by omega)
    have hm_cast : ((6 * j - 1 : ℕ) : ℤ) = 6 * J - 1 := by omega
    have hid : J * ((6 * J - 1) * (7 * T - 12 * c - 12 * cp) - (2 : ℤ) ^ t * 5) = 0 := by
      have hEq1' : (T - c - cp) * (6 * J) * (6 * J - 1) = 3 * T * J * (6 * J - J) := by
        simpa [N, J, T, hN6J] using hEq1
      change J * ((6 * J - 1) * (7 * T - 12 * c - 12 * cp) - T * 5) = 0
      linear_combination 2 * hEq1'
    have hdvd_pow : 6 * J - 1 ∣ (2 : ℤ) ^ t * 5 := by
      rcases mul_eq_zero.mp hid with h | h
      · exact False.elim (hJ_ne h)
      · refine ⟨7 * T - 12 * c - 12 * cp, ?_⟩
        linarith
    have hdvd5 := int_odd_dvd_of_dvd_two_pow_mul t hm_odd hm_cast hdvd_pow
    have hle5 := Int.le_of_dvd (by decide : (0 : ℤ) < 5) hdvd5
    omega

/-- Unconditional elimination of all `i = 3` cases with `¬ (4 ∣ n)`:
for all `n, j` with `4 ≤ j ≤ n / 2` and `¬ (4 ∣ n)`, an odd prime divides `gcd(C(n,3), C(n,j))`. -/
theorem erdos_699_i3_of_not_four_dvd {n j : ℕ} (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hnot4 : ¬ (4 ∣ n)) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  rcases eq_or_lt_of_le (by omega : 2 * j ≤ n) with heq | hlt
  · exact i3_even_center hj heq.symm
  · by_contra hno
    obtain ⟨t, v, hv, heq⟩ := Nat.exists_eq_two_pow_mul_odd
      (Nat.ne_of_gt (Nat.choose_pos (by omega : 3 ≤ n)))
    have hcop : v.Coprime (n.choose j) := by
      by_contra hnc
      obtain ⟨p, hp, hpv, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hp2 : p ≠ 2 := by
        intro heq2
        subst heq2
        exact (Nat.prime_two.coprime_iff_not_dvd.mp hv.coprime_two_left) hpv
      exact hno ⟨p, hp, by have := hp.two_le; omega,
        Nat.dvd_gcd (hpv.trans (heq ▸ dvd_mul_left v _)) hpj⟩
    have hdvd := divisor_transfer_both (n := n) (i := 3) (j := j) (d := v)
      (by omega) (by omega) (by omega) (heq ▸ dvd_mul_left v _) hcop
    obtain ⟨c, hc_nat⟩ := hdvd.trans (Nat.gcd_dvd_left _ _)
    obtain ⟨cp, hcp_nat⟩ := hdvd.trans (Nat.gcd_dvd_right _ _)
    let N : ℤ := (n : ℤ)
    let J : ℤ := (j : ℤ)
    let T : ℤ := (2 : ℤ) ^ t
    have h3 : N * (N - 1) * (N - 2) = 6 * (n.choose 3 : ℤ) :=
      int_cubic_eq_six_mul_choose_three n (by omega)
    have h4 : J * (J - 1) * (J - 2) = 6 * (j.choose 3 : ℤ) :=
      int_cubic_eq_six_mul_choose_three j (by omega)
    have h4k : (N - J) * (N - J - 1) * (N - J - 2) = 6 * ((n - j).choose 3 : ℤ) := by
      have hcast := int_cubic_eq_six_mul_choose_three (n - j) (by omega)
      have : ((n - j : ℕ) : ℤ) = N - J := by omega
      rwa [this] at hcast
    have h1 : (n.choose 3 : ℤ) = T * (v : ℤ) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) heq; push_cast at h ⊢; exact h
    have h2 : (j.choose 3 : ℤ) = (v : ℤ) * (c : ℤ) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) hc_nat; push_cast at h ⊢; exact h
    have h2k : ((n - j).choose 3 : ℤ) = (v : ℤ) * (cp : ℤ) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) hcp_nat; push_cast at h ⊢; exact h
    have hc : T * J * (J - 1) * (J - 2) = (c : ℤ) * N * (N - 1) * (N - 2) := by
      linear_combination T * h4 - (c : ℤ) * h3 + 6 * T * h2 - 6 * (c : ℤ) * h1
    have hcp : T * (N - J) * (N - J - 1) * (N - J - 2) = (cp : ℤ) * N * (N - 1) * (N - 2) := by
      linear_combination T * h4k - (cp : ℤ) * h3 + 6 * T * h2k - 6 * (cp : ℤ) * h1
    obtain ⟨hEq1, hEq2⟩ := i3_sum_diff_identities (by omega : 3 ≤ N) hc hcp
    rcases (show n % 2 = 1 ∨ n % 4 = 2 by omega) with hodd | hmod2
    · have hn_odd : Odd n := Nat.odd_iff.mpr hodd
      have hdvd_pow : N ∣ (2 : ℤ) ^ (t + 1) * (3 * (N - 2 * J)) := by
        refine ⟨(2 * T + (c : ℤ) + (cp : ℤ)) * (N - 2 * J) - 3 * ((cp : ℤ) - (c : ℤ)) * (N - 2), ?_⟩
        have hpow : (2 : ℤ) ^ (t + 1) * (3 * (N - 2 * J)) = 6 * T * (N - 2 * J) := by
          dsimp [T]; ring
        rw [hpow, ← hEq2]
      have hdvd3 := int_odd_dvd_of_dvd_two_pow_mul (t + 1) hn_odd rfl hdvd_pow
      exact elim_dvd_three_mul_sub hj hlt hc hEq1 hdvd3
    · have hnh_odd : Odd (n / 2) := Nat.odd_iff.mpr (by omega)
      let M : ℤ := ((n / 2 : ℕ) : ℤ)
      have hNM : N = 2 * M := by omega
      have hdvd_pow : M ∣ (2 : ℤ) ^ (t + 1) * (3 * (M - J)) := by
        refine ⟨(2 * T + (c : ℤ) + (cp : ℤ)) * (N - 2 * J) - 3 * ((cp : ℤ) - (c : ℤ)) * (N - 2), ?_⟩
        have hpow : (2 : ℤ) ^ (t + 1) = 2 * T := by
          dsimp [T]; rw [pow_succ', mul_comm]
        have h2 : 2 * (M * ((2 * T + (c : ℤ) + (cp : ℤ)) * (N - 2 * J) - 3 * ((cp : ℤ) - (c : ℤ)) * (N - 2))) =
            2 * ((2 : ℤ) ^ (t + 1) * (3 * (M - J))) := by
          calc 2 * (M * ((2 * T + (c : ℤ) + (cp : ℤ)) * (N - 2 * J) - 3 * ((cp : ℤ) - (c : ℤ)) * (N - 2)))
              = (2 * M) * ((2 * T + (c : ℤ) + (cp : ℤ)) * (N - 2 * J) - 3 * ((cp : ℤ) - (c : ℤ)) * (N - 2)) := by ring
            _ = N * ((2 * T + (c : ℤ) + (cp : ℤ)) * (N - 2 * J) - 3 * ((cp : ℤ) - (c : ℤ)) * (N - 2)) := by rw [← hNM]
            _ = 6 * T * (N - 2 * J) := hEq2
            _ = 6 * T * (2 * M - 2 * J) := by rw [hNM]
            _ = 2 * ((2 * T) * (3 * (M - J))) := by ring
            _ = 2 * ((2 : ℤ) ^ (t + 1) * (3 * (M - J))) := by rw [← hpow]
        exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h2.symm
      have hdvdM := int_odd_dvd_of_dvd_two_pow_mul (t + 1) hnh_odd rfl hdvd_pow
      have hdvd3 : N ∣ 3 * (N - 2 * J) := by
        obtain ⟨q, hq⟩ := hdvdM
        refine ⟨q, ?_⟩
        linear_combination 2 * hq + (3 - q) * hNM
      exact elim_dvd_three_mul_sub hj hlt hc hEq1 hdvd3

/-- When `4 ∣ n` and `n.choose 3 = 2 ^ t * v` with `Odd v` (`t ≥ 4`), we have `n = 2 ^ t * u`
with `Odd u`. -/
lemma two_pow_mul_odd_of_four_dvd_choose_three {n t v : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n)
    (ht : 4 ≤ t) (hv : Odd v) (heq : n.choose 3 = 2 ^ t * v) :
    ∃ u : ℕ, Odd u ∧ n = 2 ^ t * u := by
  obtain ⟨s, u, hu, hnu⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hs2 : 2 ≤ s := by
    by_contra hlt
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · obtain ⟨k, hk⟩ := hu
      omega
    · obtain ⟨k, hk⟩ := hu
      omega
  have h6 := six_mul_choose_three n
  rw [heq] at h6
  have hn1_odd : Odd (n - 1) := by
    obtain ⟨k, hk⟩ := h4
    exact Nat.odd_iff.mpr (by omega)
  have hn2_half_odd : Odd ((n - 2) / 2) := by
    obtain ⟨k, hk⟩ := h4
    exact Nat.odd_iff.mpr (by omega)
  have hprod_eq : 2 ^ (s + 1) * (u * (n - 1) * ((n - 2) / 2)) = 2 ^ (t + 1) * (3 * v) := by
    have hn2_eq : n - 2 = 2 * ((n - 2) / 2) := by omega
    calc 2 ^ (s + 1) * (u * (n - 1) * ((n - 2) / 2))
        = (2 ^ s * u) * (n - 1) * (2 * ((n - 2) / 2)) := by ring
      _ = n * (n - 1) * (n - 2) := by rw [← hnu, ← hn2_eq]
      _ = 6 * (2 ^ t * v) := h6.symm
      _ = 2 ^ (t + 1) * (3 * v) := by ring
  have hW1_odd : Odd (u * (n - 1) * ((n - 2) / 2)) := (hu.mul hn1_odd).mul hn2_half_odd
  have hW2_odd : Odd (3 * v) := (by decide : Odd 3).mul hv
  have hst : s = t := by
    rcases lt_trichotomy s t with hlt | heq_st | hgt
    · have hpow : 2 ^ (t + 1) = 2 ^ (s + 1) * 2 ^ (t - s) := by
        rw [← pow_add, show s + 1 + (t - s) = t + 1 by omega]
      have hprod' : 2 ^ (s + 1) * (u * (n - 1) * ((n - 2) / 2)) =
          2 ^ (s + 1) * (2 ^ (t - s) * (3 * v)) := by
        calc 2 ^ (s + 1) * (u * (n - 1) * ((n - 2) / 2)) = 2 ^ (t + 1) * (3 * v) := hprod_eq
          _ = (2 ^ (s + 1) * 2 ^ (t - s)) * (3 * v) := by rw [← hpow]
          _ = 2 ^ (s + 1) * (2 ^ (t - s) * (3 * v)) := by ring
      have hpos : 0 < 2 ^ (s + 1) := by positivity
      have hcancel := Nat.eq_of_mul_eq_mul_left hpos hprod'
      have heven : Even (2 ^ (t - s) * (3 * v)) := by
        obtain ⟨d, hd⟩ : ∃ d, t - s = d + 1 := ⟨t - s - 1, by omega⟩
        rw [hd, pow_succ', mul_assoc]
        exact even_two_mul _
      rw [← hcancel] at heven
      exact False.elim (Nat.not_even_iff_odd.mpr hW1_odd heven)
    · exact heq_st
    · have hpow : 2 ^ (s + 1) = 2 ^ (t + 1) * 2 ^ (s - t) := by
        rw [← pow_add, show t + 1 + (s - t) = s + 1 by omega]
      have hprod' : 2 ^ (t + 1) * (2 ^ (s - t) * (u * (n - 1) * ((n - 2) / 2))) =
          2 ^ (t + 1) * (3 * v) := by
        calc 2 ^ (t + 1) * (2 ^ (s - t) * (u * (n - 1) * ((n - 2) / 2)))
            = (2 ^ (t + 1) * 2 ^ (s - t)) * (u * (n - 1) * ((n - 2) / 2)) := by ring
          _ = 2 ^ (s + 1) * (u * (n - 1) * ((n - 2) / 2)) := by rw [← hpow]
          _ = 2 ^ (t + 1) * (3 * v) := hprod_eq
      have hpos : 0 < 2 ^ (t + 1) := by positivity
      have hcancel := Nat.eq_of_mul_eq_mul_left hpos hprod'
      have heven : Even (2 ^ (s - t) * (u * (n - 1) * ((n - 2) / 2))) := by
        obtain ⟨d, hd⟩ : ∃ d, s - t = d + 1 := ⟨s - t - 1, by omega⟩
        rw [hd, pow_succ', mul_assoc]
        exact even_two_mul _
      rw [hcancel] at heven
      exact False.elim (Nat.not_even_iff_odd.mpr hW2_odd heven)
  subst hst
  exact ⟨u, hu, hnu⟩

/-- Squares modulo 16 lie in `{0, 1, 4, 9}`. -/
lemma sq_mod_sixteen (w : ℕ) :
    w ^ 2 % 16 = 0 ∨ w ^ 2 % 16 = 1 ∨ w ^ 2 % 16 = 4 ∨ w ^ 2 % 16 = 9 := by
  have h : w ^ 2 % 16 = (w % 16) * (w % 16) % 16 := by
    rw [sq, Nat.mul_mod]
  rw [h]
  have hr : w % 16 < 16 := Nat.mod_lt w (by decide)
  generalize w % 16 = r at *
  interval_cases r <;> omega

/-- Exact Diophantine reduction for `i = 3` counterexample candidates with `4 ∣ n` and
`n.choose 3 = 2 ^ t * v` (`t ≥ 4`, `v` odd). -/
theorem i3_four_dvd_reduction {n j t v : ℕ} (hj : 4 ≤ j) (hjn : 2 * j < n)
    (h4 : 4 ∣ n) (ht : 4 ≤ t) (hv : Odd v) (heq : n.choose 3 = 2 ^ t * v)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    let K := 2 ^ (t - 1)
    ∃ u M0 : ℕ,
      u % 2 = 1 ∧
      n = 2 * K * u ∧
      4 * u * (K * u - 1) < 27 * K ^ 2 ∧
      1 ≤ M0 ∧
      (2 * K * u - 1) * M0 < 9 * K ^ 2 ∧
      10 ≤ u ^ 2 * M0 ∧
      (M0 * u) % 3 = 0 ∧
      (M0 % 16 = 0 ∨ M0 % 16 = 1 ∨ M0 % 16 = 4 ∨ M0 % 16 = 9) ∧
      (K * u - 1) ^ 2 ∣ M0 ^ 2 * (9 * K ^ 2 - (2 * K * u - 1) * M0) ∧
      729 * (K * u - 1) ^ 2 ∣ u ^ 6 * M0 ^ 2 * (9 * K ^ 2 - (2 * K * u - 1) * M0) := by
  intro K
  obtain ⟨u, hu_odd, hnu⟩ := two_pow_mul_odd_of_four_dvd_choose_three (by omega) h4 ht hv heq
  have h2t : 2 ^ t = 2 * K := by
    dsimp [K]
    rw [← pow_succ', show t - 1 + 1 = t by omega]
  have hn_eq : n = 2 * K * u := by rw [h2t] at hnu; exact hnu
  have hK_ge : 8 ≤ K := by
    dsimp [K]
    have : 2 ^ 3 ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hu_pos : 1 ≤ u := hu_odd.pos
  have hcop : v.Coprime (n.choose j) := by
    by_contra hnc
    obtain ⟨p, hp, hpv, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp2 : p ≠ 2 := by
      intro heq2
      subst heq2
      exact (Nat.prime_two.coprime_iff_not_dvd.mp hv.coprime_two_left) hpv
    exact hno ⟨p, hp, by have := hp.two_le; omega,
      Nat.dvd_gcd (hpv.trans (heq ▸ dvd_mul_left v _)) hpj⟩
  have hdvd := divisor_transfer_both (n := n) (i := 3) (j := j) (d := v)
    (by omega) (by omega) (by omega) (heq ▸ dvd_mul_left v _) hcop
  obtain ⟨c_nat, hc_nat⟩ := hdvd.trans (Nat.gcd_dvd_left _ _)
  obtain ⟨cp_nat, hcp_nat⟩ := hdvd.trans (Nat.gcd_dvd_right _ _)
  let N : ℤ := (n : ℤ)
  let J : ℤ := (j : ℤ)
  let U : ℤ := (u : ℤ)
  let KZ : ℤ := (K : ℤ)
  let T : ℤ := 2 * KZ
  let c : ℤ := (c_nat : ℤ)
  let cp : ℤ := (cp_nat : ℤ)
  have hN_eq : N = 2 * KZ * U := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hn_eq; push_cast at h ⊢; exact h
  have hT_eq : (2 ^ t : ℤ) = T := by
    have h := congrArg (Nat.cast : ℕ → ℤ) h2t; push_cast at h ⊢; exact h
  have h3 : N * (N - 1) * (N - 2) = 6 * (n.choose 3 : ℤ) :=
    int_cubic_eq_six_mul_choose_three n (by omega)
  have h4' : J * (J - 1) * (J - 2) = 6 * (j.choose 3 : ℤ) :=
    int_cubic_eq_six_mul_choose_three j (by omega)
  have h4k : (N - J) * (N - J - 1) * (N - J - 2) = 6 * ((n - j).choose 3 : ℤ) := by
    have hcast := int_cubic_eq_six_mul_choose_three (n - j) (by omega)
    have : ((n - j : ℕ) : ℤ) = N - J := by omega
    rwa [this] at hcast
  have h1 : (n.choose 3 : ℤ) = T * (v : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) heq
    push_cast at h ⊢; rw [← hT_eq]; exact h
  have h2 : (j.choose 3 : ℤ) = (v : ℤ) * c := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hc_nat; push_cast at h ⊢; exact h
  have h2k : ((n - j).choose 3 : ℤ) = (v : ℤ) * cp := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hcp_nat; push_cast at h ⊢; exact h
  have hc : T * J * (J - 1) * (J - 2) = c * N * (N - 1) * (N - 2) := by
    linear_combination T * h4' - c * h3 + 6 * T * h2 - 6 * c * h1
  have hcp' : T * (N - J) * (N - J - 1) * (N - J - 2) = cp * N * (N - 1) * (N - 2) := by
    linear_combination T * h4k - cp * h3 + 6 * T * h2k - 6 * cp * h1
  obtain ⟨hEq1, hEq2⟩ := i3_sum_diff_identities (by omega : 3 ≤ N) hc hcp'
  have hU_dvd2 : U ∣ 2 * (3 * J) := by
    refine ⟨6 * KZ - (4 * KZ + c + cp) * (KZ * U - J) + 3 * (cp - c) * (KZ * U - 1), ?_⟩
    have hmul : 4 * KZ * (2 * (3 * J) - U * (6 * KZ - (4 * KZ + c + cp) * (KZ * U - J) +
        3 * (cp - c) * (KZ * U - 1))) = 0 := by
      have hEq2' : (2 * KZ * U) * ((2 * (2 * KZ) + c + cp) * (2 * KZ * U - 2 * J) -
          3 * (cp - c) * (2 * KZ * U - 2)) = 6 * (2 * KZ) * (2 * KZ * U - 2 * J) := by
        simpa [T, hN_eq] using hEq2
      linear_combination hEq2'
    have hK_ne : 4 * KZ ≠ 0 := by omega
    rcases mul_eq_zero.mp hmul with h | h
    · exact False.elim (hK_ne h)
    · linarith
  have hU_dvd : U ∣ 3 * J := int_odd_dvd_of_dvd_two_mul hu_odd hU_dvd2
  obtain ⟨A, hA_eq⟩ := hU_dvd
  have h3J : 3 * J = A * U := by linarith
  have hA_pos : 1 ≤ A := by
    have : 0 < A * U := by linarith [show 4 ≤ J by omega, h3J]
    have : 0 < A := pos_of_mul_pos_left this (by omega)
    omega
  have hA_lt : A < 3 * KZ := by
    have h1 : 2 * A * U < 6 * KZ * U := by
      calc 2 * A * U = 2 * (A * U) := by ring
        _ = 2 * (3 * J) := by rw [← h3J]
        _ = 3 * (2 * J) := by ring
        _ < 3 * (2 * KZ * U) := by
          have : 2 * J < 2 * KZ * U := by
            linarith [show (2 * j : ℤ) < (n : ℤ) by exact_mod_cast hjn, hN_eq]
          linarith
        _ = 6 * KZ * U := by ring
    have h2 : 2 * A < 6 * KZ := by
      exact lt_of_mul_lt_mul_right h1 (by omega)
    omega
  have hAU_ge : 12 ≤ A * U := by linarith [show 4 ≤ J by omega]
  have heq1_u : 3 * (2 * KZ - c - cp) * (2 * KZ * U - 1) - A * (6 * KZ - A) * U = 0 := by
    have hmul : 2 * KZ * U * (3 * (2 * KZ - c - cp) * (2 * KZ * U - 1) - A * (6 * KZ - A) * U) = 0 := by
      have hEq1' : (2 * KZ - c - cp) * (2 * KZ * U) * (2 * KZ * U - 1) =
          3 * (2 * KZ) * J * (2 * KZ * U - J) := by
        simpa [T, hN_eq] using hEq1
      linear_combination 3 * hEq1' + 2 * KZ * (6 * KZ * U - 3 * J - A * U) * h3J
    have hne : 2 * KZ * U ≠ 0 := by
      have h1 : 0 < KZ := by omega
      have h2 : 0 < U := by omega
      exact ne_of_gt (by positivity)
    rcases mul_eq_zero.mp hmul with h | h
    · exact False.elim (hne h)
    · exact h
  have heq2_u : (4 * KZ + c + cp) * (3 * KZ - A) * U - 9 * (cp - c) * (KZ * U - 1) -
      6 * (3 * KZ - A) = 0 := by
    have hmul : 4 * KZ * U * ((4 * KZ + c + cp) * (3 * KZ - A) * U -
        9 * (cp - c) * (KZ * U - 1) - 6 * (3 * KZ - A)) = 0 := by
      have hEq2' : (2 * KZ * U) * ((2 * (2 * KZ) + c + cp) * (2 * KZ * U - 2 * J) -
          3 * (cp - c) * (2 * KZ * U - 2)) = 6 * (2 * KZ) * (2 * KZ * U - 2 * J) := by
        simpa [T, hN_eq] using hEq2
      linear_combination 3 * hEq2' + (4 * KZ * U * (4 * KZ + c + cp) - 24 * KZ) * h3J
    have hne : 4 * KZ * U ≠ 0 := by
      have h1 : 0 < KZ := by omega
      have h2 : 0 < U := by omega
      exact ne_of_gt (by positivity)
    rcases mul_eq_zero.mp hmul with h | h
    · exact False.elim (hne h)
    · exact h
  obtain ⟨M0Z, hM0Z_def⟩ : ∃ M0Z : ℤ, M0Z = 6 * KZ * (2 * KZ - c - cp) - A * (6 * KZ - A) :=
    ⟨_, rfl⟩
  have hM0 : (2 * KZ * U - 1) * M0Z = A * (6 * KZ - A) := by
    linear_combination (2 * KZ * U - 1) * hM0Z_def + 2 * KZ * heq1_u
  have hM0_U : M0Z * U = 3 * (2 * KZ - c - cp) := by
    linear_combination U * hM0Z_def + heq1_u
  have hrel_B : (3 * KZ - A) * M0Z * U ^ 2 -
      9 * (KZ * U - 1) * (2 * (3 * KZ - A) - 3 * (cp - c)) = 0 := by
    linear_combination (3 * KZ - A) * U ^ 2 * hM0Z_def + (3 * KZ - A) * U * heq1_u - 3 * heq2_u
  obtain ⟨mZ, hmZ_def⟩ : ∃ mZ : ℤ,
      mZ = 9 * KZ ^ 2 * (2 * (3 * KZ - A) - 3 * (cp - c)) - (KZ * U + 1) * (3 * KZ - A) * M0Z :=
    ⟨_, rfl⟩
  have hm : (KZ * U - 1) * mZ = (3 * KZ - A) * M0Z := by
    linear_combination (KZ * U - 1) * hmZ_def - KZ ^ 2 * hrel_B
  have hm_U2 : mZ * U ^ 2 = 9 * (2 * (3 * KZ - A) - 3 * (cp - c)) := by
    have hmul : (KZ * U - 1) * (mZ * U ^ 2 - 9 * (2 * (3 * KZ - A) - 3 * (cp - c))) = 0 := by
      linear_combination U ^ 2 * hm + hrel_B
    have hne : KZ * U - 1 ≠ 0 := by
      have : 8 ≤ KZ * U := mul_le_mul (by omega : 8 ≤ KZ) (by omega : 1 ≤ U) (by omega) (by omega)
      omega
    rcases mul_eq_zero.mp hmul with h | h
    · exact False.elim (hne h)
    · linarith
  have hm_U3 : mZ * U ^ 3 = 27 * (2 * KZ * U - 2 * J - (cp - c) * U) := by
    linear_combination U * hm_U2 + 18 * h3J
  have hKU8 : 8 ≤ KZ * U := mul_le_mul (by omega : 8 ≤ KZ) (by omega : 1 ≤ U) (by omega) (by omega)
  have hM0_pos : 1 ≤ M0Z := by
    have hpos : 0 < A * (6 * KZ - A) := by
      have h1 : 0 < A := by omega
      have h2 : 0 < 6 * KZ - A := by omega
      exact mul_pos h1 h2
    have hprod : 0 < (2 * KZ * U - 1) * M0Z := by rw [hM0]; exact hpos
    have : 0 < M0Z := pos_of_mul_pos_right hprod (by omega)
    omega
  have hm_pos : 1 ≤ mZ := by
    have hpos : 0 < (3 * KZ - A) * M0Z := by
      have h1 : 0 < 3 * KZ - A := by omega
      have h2 : 0 < M0Z := by omega
      exact mul_pos h1 h2
    have hprod : 0 < (KZ * U - 1) * mZ := by rw [hm]; exact hpos
    have : 0 < mZ := pos_of_mul_pos_right hprod (by omega)
    omega
  have hz1 : (2 * KZ * U - 1) * (3 * A - U * M0Z) = A * (A * U - 3) := by
    linear_combination -U * hM0
  have hUM0_lt : U * M0Z < 3 * A := by
    have hpos : 0 < A * (A * U - 3) := by
      have h1 : 0 < A := by omega
      have h2 : 0 < A * U - 3 := by omega
      exact mul_pos h1 h2
    have hprod : 0 < (2 * KZ * U - 1) * (3 * A - U * M0Z) := by rw [hz1]; exact hpos
    have : 0 < 3 * A - U * M0Z := pos_of_mul_pos_right hprod (by omega)
    omega
  have hub_u : 4 * U * (KZ * U - 1) < 27 * KZ ^ 2 := by
    have h1 : 4 * U * (KZ * U - 1) * mZ = 4 * (3 * KZ - A) * (U * M0Z) := by
      linear_combination 4 * U * hm
    have h2 : 4 * (3 * KZ - A) * (U * M0Z) < 4 * (3 * KZ - A) * (3 * A) := by
      have : 0 < 4 * (3 * KZ - A) := by omega
      exact mul_lt_mul_of_pos_left hUM0_lt this
    have h3 : 4 * (3 * KZ - A) * (3 * A) ≤ 27 * KZ ^ 2 := by
      have : 0 ≤ 3 * (2 * A - 3 * KZ) ^ 2 := by positivity
      linarith [show 27 * KZ ^ 2 - 4 * (3 * KZ - A) * (3 * A) = 3 * (2 * A - 3 * KZ) ^ 2 by ring]
    have h4 : 4 * U * (KZ * U - 1) ≤ 4 * U * (KZ * U - 1) * mZ := by
      have hnonneg : 0 ≤ 4 * U * (KZ * U - 1) := by
        have : 0 ≤ KZ * U - 1 := by omega
        positivity
      have : 4 * U * (KZ * U - 1) * 1 ≤ 4 * U * (KZ * U - 1) * mZ :=
        mul_le_mul_of_nonneg_left hm_pos hnonneg
      linarith
    linarith
  have hu2M0 : (2 * KZ * U - 1) * (U ^ 2 * M0Z - 9) = (A * U - 3) * (6 * KZ * U - 3 - A * U) := by
    linear_combination U ^ 2 * hM0
  have hu2M0_ge : 10 ≤ U ^ 2 * M0Z := by
    have hpos1 : 0 < A * U - 3 := by omega
    have hpos2 : 0 < 6 * KZ * U - 3 - A * U := by
      have hAU : A * U < 3 * (KZ * U) := by
        calc A * U < (3 * KZ) * U := mul_lt_mul_of_pos_right hA_lt (by omega)
          _ = 3 * (KZ * U) := by ring
      have h6 : 6 * KZ * U = 6 * (KZ * U) := by ring
      rw [h6]
      omega
    have hpos : 0 < (A * U - 3) * (6 * KZ * U - 3 - A * U) := mul_pos hpos1 hpos2
    have hpos4 : 0 < 2 * KZ * U - 1 := by
      have h2 : 2 * KZ * U = 2 * (KZ * U) := by ring
      rw [h2]
      omega
    have hprod : 0 < (2 * KZ * U - 1) * (U ^ 2 * M0Z - 9) := by rw [hu2M0]; exact hpos
    have : 0 < U ^ 2 * M0Z - 9 := pos_of_mul_pos_right hprod (by omega)
    omega
  have hid_m2 : M0Z ^ 2 * (9 * KZ ^ 2 - (2 * KZ * U - 1) * M0Z) = (KZ * U - 1) ^ 2 * mZ ^ 2 := by
    linear_combination -M0Z ^ 2 * hM0 - ((3 * KZ - A) * M0Z + (KZ * U - 1) * mZ) * hm
  have hid_729 : U ^ 6 * M0Z ^ 2 * (9 * KZ ^ 2 - (2 * KZ * U - 1) * M0Z) =
      729 * (KZ * U - 1) ^ 2 * (2 * KZ * U - 2 * J - (cp - c) * U) ^ 2 := by
    linear_combination U ^ 6 * hid_m2 +
      (KZ * U - 1) ^ 2 * (mZ * U ^ 3 + 27 * (2 * KZ * U - 2 * J - (cp - c) * U)) * hm_U3
  have hM0_lt : (2 * KZ * U - 1) * M0Z < 9 * KZ ^ 2 := by
    have : 0 < (3 * KZ - A) ^ 2 := by positivity
    linarith [hM0, show 9 * KZ ^ 2 - A * (6 * KZ - A) = (3 * KZ - A) ^ 2 by ring]
  let M0 : ℕ := M0Z.toNat
  have hM0_cast : (M0 : ℤ) = M0Z := Int.toNat_of_nonneg (by omega)
  let w : ℕ := (3 * KZ - A).toNat
  have hw_cast : (w : ℤ) = 3 * KZ - A := Int.toNat_of_nonneg (by omega)
  have hK8 : 8 ∣ K := by
    dsimp [K]
    refine ⟨2 ^ (t - 4), ?_⟩
    rw [show 8 = 2 ^ 3 from rfl, ← pow_add, show 3 + (t - 4) = t - 1 by omega]
  obtain ⟨K0, hK0⟩ := hK8
  have hK0Z : KZ = 8 * (K0 : ℤ) := by
    change (K : ℤ) = 8 * (K0 : ℤ)
    exact_mod_cast hK0
  have hZ : (M0 : ℤ) - (w : ℤ) ^ 2 =
      16 * ((K0 : ℤ) * U * (M0 : ℤ) - 36 * (K0 : ℤ) ^ 2) := by
    rw [hM0_cast, hw_cast, hK0Z]
    have hM0' : (2 * (8 * (K0 : ℤ)) * U - 1) * M0Z = A * (6 * (8 * (K0 : ℤ)) - A) := by
      rw [← hK0Z]
      exact hM0
    linear_combination -hM0'
  have hM0_mod16 : M0 % 16 = w ^ 2 % 16 := by
    have hdvd : (16 : ℤ) ∣ (M0 : ℤ) - (w ^ 2 : ℤ) := ⟨_, hZ⟩
    have hmod : (M0 : ℤ) % 16 = (w ^ 2 : ℤ) % 16 :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hdvd)
    exact_mod_cast hmod
  have h2Ku : 1 ≤ 2 * K * u := by
    have : 0 < K := by omega
    have : 0 < u := by omega
    have : 0 < 2 * K * u := by positivity
    omega
  have h2Ku_sub : ((2 * K * u - 1 : ℕ) : ℤ) = 2 * KZ * U - 1 :=
    Int.ofNat_sub h2Ku
  have hprod_cast : (((2 * K * u - 1) * M0 : ℕ) : ℤ) = (2 * KZ * U - 1) * M0Z := by
    push_cast [h2Ku_sub, hM0_cast]; rfl
  have h9K : ((9 * K ^ 2 : ℕ) : ℤ) = 9 * KZ ^ 2 := by
    push_cast; rfl
  have hM0_lt_nat : (2 * K * u - 1) * M0 < 9 * K ^ 2 :=
    Int.ofNat_lt.mp (by rw [hprod_cast, h9K]; exact hM0_lt)
  have hsub : ((9 * K ^ 2 - (2 * K * u - 1) * M0 : ℕ) : ℤ) =
      9 * KZ ^ 2 - (2 * KZ * U - 1) * M0Z := by
    rw [Int.ofNat_sub (le_of_lt hM0_lt_nat), h9K, hprod_cast]
  have hKu : ((K * u - 1 : ℕ) : ℤ) = KZ * U - 1 := by
    have : 1 ≤ K * u := by
      have : 0 < K := by omega
      have : 0 < u := by omega
      have : 0 < K * u := by positivity
      omega
    exact Int.ofNat_sub this
  have hcast_ub : ((4 * u * (K * u - 1) : ℕ) : ℤ) = 4 * U * (KZ * U - 1) := by
    push_cast [hKu]; rfl
  have hcast_27K : ((27 * K ^ 2 : ℕ) : ℤ) = 27 * KZ ^ 2 := by
    push_cast; rfl
  have hcast_u2M0 : ((u ^ 2 * M0 : ℕ) : ℤ) = U ^ 2 * M0Z := by
    push_cast [hM0_cast]; rfl
  refine ⟨u, M0, Nat.odd_iff.mp hu_odd, hn_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Int.ofNat_lt.mp (by rw [hcast_ub, hcast_27K]; exact hub_u)
  · omega
  · exact hM0_lt_nat
  · exact Int.ofNat_le.mp (by rw [hcast_u2M0]; exact hu2M0_ge)
  · have h3 : ((M0 * u : ℕ) : ℤ) = 3 * (2 * KZ - c - cp) := by
      push_cast; rw [hM0_cast]; exact hM0_U
    omega
  · rw [hM0_mod16]
    exact sq_mod_sixteen w
  · refine ⟨mZ.toNat ^ 2, ?_⟩
    have hm_cast : (mZ.toNat : ℤ) = mZ := Int.toNat_of_nonneg (by omega)
    zify
    rw [hsub, hKu, hM0_cast, hm_cast]
    exact hid_m2
  · refine ⟨(2 * KZ * U - 2 * J - (cp - c) * U).natAbs ^ 2, ?_⟩
    zify
    rw [hsub, hKu, hM0_cast, sq_abs]
    exact hid_729

set_option maxRecDepth 2000000 in
/-- Finite verification that the reduced Diophantine system has no solutions for `4 ≤ t ≤ 10`. -/
lemma no_valid_u_M0_le_10 :
    ∀ t ∈ Finset.Icc 4 10,
    ∀ u ∈ Finset.Icc 1 58,
    ∀ M0 ∈ Finset.Icc 1 ((9 * (2 ^ (t - 1)) ^ 2 - 1) / (2 * 2 ^ (t - 1) * u - 1)),
      ¬ (u % 2 = 1 ∧ 4 * u * (2 ^ (t - 1) * u - 1) < 27 * (2 ^ (t - 1)) ^ 2 ∧
         10 ≤ u ^ 2 * M0 ∧ (M0 * u) % 3 = 0 ∧
         (M0 % 16 = 0 ∨ M0 % 16 = 1 ∨ M0 % 16 = 4 ∨ M0 % 16 = 9) ∧
         (2 ^ (t - 1) * u - 1) ^ 2 ∣
           M0 ^ 2 * (9 * (2 ^ (t - 1)) ^ 2 - (2 * 2 ^ (t - 1) * u - 1) * M0) ∧
         729 * (2 ^ (t - 1) * u - 1) ^ 2 ∣
           u ^ 6 * M0 ^ 2 * (9 * (2 ^ (t - 1)) ^ 2 - (2 * 2 ^ (t - 1) * u - 1) * M0)) := by
  decide

/-- Complete unconditional proof of Erdős 699 for `i = 3` whenever `¬ (2048 ∣ n.choose 3)`
(i.e. `v₂(C(n,3)) ≤ 10`, closing all `t ∈ {4, 5}` genus-1 families and `6 ≤ t ≤ 10`). -/
theorem no_counterexample_i3_not_dvd_2048 {n j : ℕ} (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (h2048 : ¬ (2048 ∣ n.choose 3)) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  by_cases h16 : 16 ∣ n.choose 3
  · by_cases h4 : 4 ∣ n
    · rcases eq_or_lt_of_le (by omega : 2 * j ≤ n) with heq | hlt
      · exact i3_even_center hj heq.symm
      · by_contra hno
        obtain ⟨t, v, c, ht, hv, heq, _, _, _, _⟩ := i3_sixteen_structure hj hjn h16 hno
        have ht_le : t ≤ 10 := by
          by_contra hgt
          apply h2048
          rw [heq]
          refine dvd_mul_of_dvd_left ?_ v
          have : 2 ^ 11 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
          exact ⟨2 ^ (t - 11), by rw [show (2048 : ℕ) = 2 ^ 11 from rfl, ← pow_add, show 11 + (t - 11) = t by omega]⟩
        obtain ⟨u, M0, hu_odd, _, hub_u, hM0_pos, hM0_lt, hu2M0, hM03, hM016, hdvd1, hdvd2⟩ :=
          i3_four_dvd_reduction hj hlt h4 ht hv heq hno
        let K := 2 ^ (t - 1)
        have hK_eq : 2 ^ (t - 1) = K := rfl
        have hK_le : K ≤ 512 := by
          dsimp [K]
          have : 2 ^ (t - 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hu_le : u ≤ 58 := by
          by_contra hgt
          have h59 : 59 ≤ u := by omega
          have hK_pos : 8 ≤ K := by
            dsimp [K]
            have : 2 ^ 3 ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          rw [hK_eq] at hub_u
          have hKu : 1 ≤ K * u := by
            have : 8 * 59 ≤ K * u := Nat.mul_le_mul hK_pos h59
            omega
          have hsub : ((K * u - 1 : ℕ) : ℤ) = (K : ℤ) * (u : ℤ) - 1 :=
            Int.ofNat_sub hKu
          have hcast0 : ((4 * u * (K * u - 1) : ℕ) : ℤ) < ((27 * K ^ 2 : ℕ) : ℤ) :=
            Int.ofNat_lt.mpr hub_u
          have hcast : (4 : ℤ) * (u : ℤ) * ((K : ℤ) * (u : ℤ) - 1) < 27 * (K : ℤ) ^ 2 := by
            have hL : ((4 * u * (K * u - 1) : ℕ) : ℤ) = (4 : ℤ) * (u : ℤ) * ((K : ℤ) * (u : ℤ) - 1) := by
              push_cast [hsub]; rfl
            have hR : ((27 * K ^ 2 : ℕ) : ℤ) = 27 * (K : ℤ) ^ 2 := by
              push_cast; rfl
            linarith [hcast0, hL, hR]
          have h1 : 27 * (K : ℤ) ^ 2 ≤ 13824 * (K : ℤ) := by
            nlinarith [show (K : ℤ) ≤ 512 by omega]
          have h2 : 13824 * (K : ℤ) < (4 : ℤ) * (u : ℤ) * ((K : ℤ) * (u : ℤ) - 1) := by
            nlinarith [show 8 ≤ (K : ℤ) by omega, show 59 ≤ (u : ℤ) by omega]
          linarith
        have hM0_le : M0 ≤ (9 * K ^ 2 - 1) / (2 * K * u - 1) := by
          have hK_pos : 8 ≤ K := by
            dsimp [K]
            have : 2 ^ 3 ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hu_pos : 1 ≤ u := by omega
          rw [hK_eq] at hM0_lt
          have hdenom : 0 < 2 * K * u - 1 := by
            have : 2 * 8 * 1 ≤ 2 * K * u := by nlinarith
            omega
          rw [Nat.le_div_iff_mul_le hdenom]
          rw [mul_comm]
          omega
        exact no_valid_u_M0_le_10 t (Finset.mem_Icc.mpr ⟨ht, ht_le⟩)
          u (Finset.mem_Icc.mpr ⟨by omega, hu_le⟩)
          M0 (Finset.mem_Icc.mpr ⟨hM0_pos, hM0_le⟩)
          ⟨hu_odd, hub_u, hu2M0, hM03, hM016, hdvd1, hdvd2⟩
    · exact erdos_699_i3_of_not_four_dvd hj hjn h4
  · exact i3_of_not_sixteen_dvd (by omega) hjn h16

/-- Master structural theorem for `i = 3`: for `n ≥ 65536` and `4 ≤ j ≤ n / 2`, any
counterexample must simultaneously have `4 ∣ n`, `2048 ∣ n.choose 3`, and lie strictly
outside the PR #464 central band (`n ^ 5 < 2 ^ 36 * (n - 2 * j) ^ 6`). -/
theorem i3_counterexample_requires_2048_and_outside_band {n j : ℕ} (hn : 65536 ≤ n)
    (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    4 ∣ n ∧ 2048 ∣ n.choose 3 ∧ n ^ 5 < 2 ^ 36 * (n - 2 * j) ^ 6 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra h4
    exact hno (erdos_699_i3_of_not_four_dvd hj hjn h4)
  · by_contra h2048
    exact hno (no_counterexample_i3_not_dvd_2048 hj hjn h2048)
  · by_contra hle
    push Not at hle
    exact hno (i3_central_band hn hj hjn hle)

end Erdos699Partial


/- ===== from Erdos699I3PrimePower ===== -/

/-!
The `i = 3` case of Erdős 699 when `n / 2 - 1` is an odd prime power.
This is a conditional family of the original conjecture, not its full solution.
-/

namespace Erdos699Partial

/-- An odd prime power dividing three consecutive integers divides one of them. -/
lemma odd_prime_power_dvd_cubic {p e : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    {J : ℤ} (h : (p : ℤ) ^ e ∣ J * (J - 1) * (J - 2)) :
    (p : ℤ) ^ e ∣ J ∨ (p : ℤ) ^ e ∣ J - 1 ∨ (p : ℤ) ^ e ∣ J - 2 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases h0 : (p : ℤ) ∣ J
  · have h1 : ¬ (p : ℤ) ∣ J - 1 := by
      intro hd
      have hd1 : (p : ℤ) ∣ 1 := by simpa only [sub_sub_cancel] using dvd_sub h0 hd
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hd1
      omega
    have h2 : ¬ (p : ℤ) ∣ J - 2 := by
      intro hd
      have hd2 : (p : ℤ) ∣ 2 := by simpa only [sub_sub_cancel] using dvd_sub h0 hd
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hd2
      omega
    exact Or.inl (hpZ.pow_dvd_of_dvd_mul_right e h1
      (hpZ.pow_dvd_of_dvd_mul_right e h2 h))
  · by_cases h1 : (p : ℤ) ∣ J - 1
    · have h2 : ¬ (p : ℤ) ∣ J - 2 := by
        intro hd
        have hdiff : J - 1 - (J - 2) = 1 := by ring
        have hd1 : (p : ℤ) ∣ 1 := by simpa only [hdiff] using dvd_sub h1 hd
        have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hd1
        omega
      exact Or.inr (Or.inl (hpZ.pow_dvd_of_dvd_mul_left e h0
        (hpZ.pow_dvd_of_dvd_mul_right e h2 h)))
    · exact Or.inr (Or.inr (hpZ.pow_dvd_of_dvd_mul_left e h1
        (hpZ.pow_dvd_of_dvd_mul_left e h0 (by simpa only [mul_assoc] using h))))

/-- If `n = 2 * (p^e + 1)` for an odd prime `p`, every admissible `i = 3`
pair has a common prime at least three. There is no bound on `n` or `e`. -/
theorem i3_of_half_sub_one_odd_prime_power {n j p e : ℕ}
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hn : n = 2 * (p ^ e + 1))
    (hj : 4 ≤ j) (hjn : j ≤ n / 2) :
    ∃ r, Nat.Prime r ∧ 3 ≤ r ∧ r ∣ (n.choose 3).gcd (n.choose j) := by
  rcases eq_or_lt_of_le (by omega : 2 * j ≤ n) with hcenter | hstrict
  · exact i3_even_center hj hcenter.symm
  · by_contra hno
    obtain ⟨t, v, hv, heq⟩ := Nat.exists_eq_two_pow_mul_odd
      (Nat.ne_of_gt (Nat.choose_pos (by omega : 3 ≤ n)))
    have hcop : v.Coprime (n.choose j) := by
      by_contra hnc
      obtain ⟨r, hr, hrv, hrj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hr2 : r ≠ 2 := by
        intro hr2
        subst hr2
        exact (Nat.prime_two.coprime_iff_not_dvd.mp hv.coprime_two_left) hrv
      exact hno ⟨r, hr, by have := hr.two_le; omega,
        Nat.dvd_gcd (hrv.trans (heq ▸ dvd_mul_left v _)) hrj⟩
    have hdvd := divisor_transfer_both (n := n) (i := 3) (j := j) (d := v)
      (by omega) (by omega) (by omega) (heq ▸ dvd_mul_left v _) hcop
    have hvj := hdvd.trans (Nat.gcd_dvd_left _ _)
    have hvk := hdvd.trans (Nat.gcd_dvd_right _ _)
    have hpodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
    have hqodd : Odd (p ^ e) := hpodd.pow
    have hq3v : p ^ e ∣ 3 * v := odd_dvd_three_mul_of_choose_three heq hqodd
      (dvd_mul_of_dvd_right (show p ^ e ∣ n - 2 from ⟨2, by omega⟩) _)
    have hq3vZ : (p : ℤ) ^ e ∣ 3 * (v : ℤ) := by exact_mod_cast hq3v
    have hcubic : (p : ℤ) ^ e ∣ (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2) :=
      hq3vZ.trans (int_three_mul_dvd_cubic (by omega) hvj)
    have hjq : j = p ^ e := by
      have hjle : j ≤ p ^ e := by omega
      have hpow : (p : ℤ) ^ e = (p ^ e : ℕ) := by norm_cast
      rcases odd_prime_power_dvd_cubic hp hp3 hcubic with h | h | h
      · have := Int.le_of_dvd (by omega : (0 : ℤ) < (j : ℤ)) h
        rw [hpow] at this
        omega
      · have := Int.le_of_dvd (by omega : (0 : ℤ) < (j : ℤ) - 1) h
        rw [hpow] at this
        omega
      · have := Int.le_of_dvd (by omega : (0 : ℤ) < (j : ℤ) - 2) h
        rw [hpow] at this
        omega
    have hn1odd : Odd (n - 1) := Nat.odd_iff.mpr (by omega)
    have hm : n - 1 ∣ n * (n - 1) * (n - 2) :=
      dvd_mul_of_dvd_left (dvd_mul_left (n - 1) n) _
    have hmod := (odd_factor_mod_relations (m := n - 1) (by omega) (by omega)
      heq hvj hvk hn1odd hm).2.1
    have hmcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hmcast] at hmod
    have hD : (n : ℤ) - 2 * (j : ℤ) = 2 := by omega
    have h9 : (n : ℤ) - 1 ∣ 9 := by
      simpa only [hD, show (3 : ℤ) * (2 ^ 2 - 1) = 9 by norm_num] using hmod (dvd_refl _)
    have hsmall := Int.le_of_dvd (by decide : (0 : ℤ) < 9) h9
    have hjodd : Odd j := hjq ▸ hqodd
    obtain ⟨a, ha⟩ := hjodd
    omega

/-- Every `i = 3` counterexample needs at least two distinct prime factors in
`n / 2 - 1`. In particular the odd part of `n - 2` cannot be a prime power. -/
theorem i3_counterexample_half_sub_one_nontrivial {n j : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hno : ¬ ∃ r, Nat.Prime r ∧ 3 ≤ r ∧ r ∣ (n.choose 3).gcd (n.choose j)) :
    (n / 2 - 1).primeFactors.Nontrivial := by
  have h4 : 4 ∣ n := by
    by_contra hn4
    exact hno (erdos_699_i3_of_not_four_dvd hj hjn hn4)
  have hqodd : Odd (n / 2 - 1) := Nat.odd_iff.mpr (by omega)
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ n / 2 - 1)).mp
  intro hpp
  obtain ⟨p, e, hp, he, heq⟩ := (isPrimePow_nat_iff _).mp hpp
  have hpdvd : p ∣ n / 2 - 1 := heq ▸ dvd_pow_self p (by omega)
  have hp2 : p ≠ 2 := by
    intro hp2
    subst p
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hqodd.coprime_two_left) hpdvd
  exact hno (i3_of_half_sub_one_odd_prime_power (e := e) hp (by have := hp.two_le; omega)
    (by omega) hj hjn)

/-- A convenient form including prime powers of two and odd values of `n`. -/
theorem i3_of_half_sub_one_prime_power {n j : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2) (hpp : IsPrimePow (n / 2 - 1)) :
    ∃ r, Nat.Prime r ∧ 3 ≤ r ∧ r ∣ (n.choose 3).gcd (n.choose j) := by
  by_contra hno
  exact ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ n / 2 - 1)).mpr
    (i3_counterexample_half_sub_one_nontrivial hj hjn hno)) hpp

end Erdos699Partial


/- ===== from Erdos699I3Split ===== -/

/-! Constraints on how the odd prime powers in `n / 2 - 1` can split between
the factors `j`, `j-1`, and `j-2` in an `i = 3` counterexample. -/

namespace Erdos699Partial

/-- Both complementary cubic divisibilities forced by a counterexample. -/
lemma i3_counterexample_transfers {n j : ℕ} (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    ∃ t v : ℕ, Odd v ∧ n.choose 3 = 2 ^ t * v ∧
      v ∣ j.choose 3 ∧ v ∣ (n - j).choose 3 := by
  obtain ⟨t, v, hv, heq⟩ := Nat.exists_eq_two_pow_mul_odd
    (Nat.ne_of_gt (Nat.choose_pos (by omega : 3 ≤ n)))
  have hcop : v.Coprime (n.choose j) := by
    by_contra hnc
    obtain ⟨p, hp, hpv, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp2 : p ≠ 2 := by
      intro hp2
      subst p
      exact (Nat.prime_two.coprime_iff_not_dvd.mp hv.coprime_two_left) hpv
    exact hno ⟨p, hp, by have := hp.two_le; omega,
      Nat.dvd_gcd (hpv.trans (heq ▸ dvd_mul_left v _)) hpj⟩
  have hdvd := divisor_transfer_both (n := n) (i := 3) (j := j) (d := v)
    (by omega) (by omega) (by omega) (heq ▸ dvd_mul_left v _) hcop
  exact ⟨t, v, hv, heq, hdvd.trans (Nat.gcd_dvd_left _ _),
    hdvd.trans (Nat.gcd_dvd_right _ _)⟩

/-- Counterexamples give a cubic congruence modulo `q` and a quadratic
congruence modulo the coprime neighbor `2q+1`. -/
theorem i3_counterexample_half_moduli {n j q : ℕ}
    (hn : n = 2 * (q + 1)) (hq : Odd q) (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    q ∣ j * (j - 1) * (j - 2) ∧ 2 * q + 1 ∣ 3 * j * (j - 1) := by
  obtain ⟨t, v, hv, heq, hvj, hvk⟩ := i3_counterexample_transfers hj hjn hno
  have hq3v : q ∣ 3 * v := odd_dvd_three_mul_of_choose_three heq hq
    (dvd_mul_of_dvd_right (show q ∣ n - 2 from ⟨2, by omega⟩) _)
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
  have hj2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
  have hcub : (q : ℤ) ∣ (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2) :=
    (Int.ofNat_dvd.mpr hq3v).trans (int_three_mul_dvd_cubic (by omega) hvj)
  have hqdiv : q ∣ j * (j - 1) * (j - 2) := by
    apply Int.ofNat_dvd.mp
    push_cast
    rwa [hj1, hj2]
  have hmodd : Odd (2 * q + 1) := Nat.odd_iff.mpr (by omega)
  have hm : 2 * q + 1 ∣ n * (n - 1) * (n - 2) := by
    have hn1 : n - 1 = 2 * q + 1 := by omega
    rw [← hn1]
    exact dvd_mul_of_dvd_left (dvd_mul_left (n - 1) n) _
  have hmself : ((2 * q + 1 : ℕ) : ℤ) ∣ (n : ℤ) - 1 := ⟨1, by omega⟩
  have hrel := (odd_factor_mod_relations (by omega) (by omega)
    heq hvj hvk hmodd hm).2.1 hmself
  have hid : 4 * (3 * (j : ℤ) * ((j : ℤ) - 1)) =
      3 * (((n : ℤ) - 2 * (j : ℤ)) ^ 2 - 1) -
      ((n : ℤ) - 1) * (3 * ((n : ℤ) + 1 - 4 * (j : ℤ))) := by ring
  have h4 : ((2 * q + 1 : ℕ) : ℤ) ∣ 4 * (3 * (j : ℤ) * ((j : ℤ) - 1)) := by
    rw [hid]
    exact dvd_sub hrel (dvd_mul_of_dvd_left hmself _)
  rw [show 4 * (3 * (j : ℤ) * ((j : ℤ) - 1)) =
    2 * (2 * (3 * (j : ℤ) * ((j : ℤ) - 1))) by ring] at h4
  have hpair := int_odd_dvd_of_dvd_two_mul hmodd
    (int_odd_dvd_of_dvd_two_mul hmodd h4)
  refine ⟨hqdiv, Int.ofNat_dvd.mp ?_⟩
  push_cast
  rwa [hj1]

/-- The first two factors alone cannot absorb the odd modulus `q`. -/
lemma odd_pair_divisibility_impossible {q j : ℕ} (hq : Odd q)
    (hj : 4 ≤ j) (hjq : j ≤ q) (hqdvd : q ∣ j * (j - 1))
    (hmdvd : 2 * q + 1 ∣ 3 * j * (j - 1)) : False := by
  have hcop : q.Coprime (2 * q + 1) := by
    simpa only [add_comm] using
      (Nat.coprime_add_mul_right_right q 1 2).mpr (Nat.coprime_one_right q)
  have hq3 : q ∣ 3 * j * (j - 1) := by
    simpa only [mul_assoc] using dvd_mul_of_dvd_right hqdvd 3
  have hprod := hcop.mul_dvd_of_dvd_of_dvd hq3 hmdvd
  have hodd : Odd (q * (2 * q + 1)) := hq.mul (Nat.odd_iff.mpr (by omega))
  have htwo : 2 ∣ 3 * j * (j - 1) := by
    simpa only [mul_assoc] using dvd_mul_of_dvd_right (Nat.even_mul_pred_self j).two_dvd 3
  have htwoprod := hodd.coprime_two_left.mul_dvd_of_dvd_of_dvd htwo hprod
  have hpos : 0 < 3 * j * (j - 1) := by
    have : 0 < j - 1 := by omega
    positivity
  have hle := Nat.le_of_dvd hpos htwoprod
  have hquad : j * (j - 1) ≤ q * (q - 1) :=
    Nat.mul_le_mul hjq (Nat.sub_le_sub_right hjq 1)
  have hqsub : q - 1 + 1 = q := by omega
  nlinarith

/-- Every counterexample forces a prime power of `n/2-1` outside `j(j-1)`. -/
theorem i3_counterexample_half_sub_one_not_dvd_pair {n j : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    ¬ (n / 2 - 1) ∣ j * (j - 1) := by
  have hn4 : 4 ∣ n := by
    by_contra hn4
    exact hno (erdos_699_i3_of_not_four_dvd hj hjn hn4)
  have hq : Odd (n / 2 - 1) := Nat.odd_iff.mpr (by omega)
  have hn : n = 2 * (n / 2 - 1 + 1) := by omega
  have hjq : j ≤ n / 2 - 1 := by
    by_contra hgt
    exact hno (i3_even_center hj (by omega))
  have hmod := i3_counterexample_half_moduli hn hq hj hjn hno
  intro hdvd
  exact odd_pair_divisibility_impossible hq hj hjq hdvd hmod.2

/-- If three does not divide the neighboring modulus, `q` cannot be absorbed
by the zeroth and second factors either. -/
lemma pair_zero_two_impossible {q j : ℕ} (hj : 4 ≤ j) (hjq : j ≤ q)
    (hnot3 : ¬ 3 ∣ 2 * q + 1) (hqdvd : q ∣ j * (j - 2))
    (hmdvd : 2 * q + 1 ∣ 3 * j * (j - 1)) : False := by
  have hcop : (2 * q + 1).Coprime 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).symm
  have hm : 2 * q + 1 ∣ j * (j - 1) :=
    hcop.dvd_of_dvd_mul_left (by simpa only [mul_assoc] using hmdvd)
  obtain ⟨c, hc⟩ := hqdvd
  obtain ⟨b, hb⟩ := hm
  have hc_le : c ≤ j := by
    by_contra hgt
    have h1 := Nat.mul_le_mul_left q (show j + 1 ≤ c by omega)
    have h2 := Nat.mul_le_mul_left j (show j - 2 ≤ q by omega)
    nlinarith
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
  have hj2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
  have hcZ : (j : ℤ) * ((j : ℤ) - 2) = (q : ℤ) * (c : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hc
    push_cast at h
    rwa [hj2] at h
  have hbZ : (j : ℤ) * ((j : ℤ) - 1) = (2 * (q : ℤ) + 1) * (b : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hb
    push_cast at h
    rwa [hj1] at h
  have hdvd : (2 * (q : ℤ) + 1) ∣ 2 * (j : ℤ) - (c : ℤ) := by
    refine ⟨2 * (b : ℤ) - (c : ℤ), ?_⟩
    linear_combination 2 * hbZ - 2 * hcZ
  have hle := Int.le_of_dvd (by omega : 0 < 2 * (j : ℤ) - (c : ℤ)) hdvd
  omega

/-- With an odd `q`, parity also excludes absorption by the last two factors
when three does not divide `2q+1`. -/
lemma odd_pair_one_two_impossible {q j : ℕ} (hq : Odd q) (hj : 4 ≤ j)
    (hjq : j ≤ q) (hnot3 : ¬ 3 ∣ 2 * q + 1) (hqdvd : q ∣ (j - 1) * (j - 2))
    (hmdvd : 2 * q + 1 ∣ 3 * j * (j - 1)) : False := by
  have hcop : (2 * q + 1).Coprime 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).symm
  have hm : 2 * q + 1 ∣ j * (j - 1) :=
    hcop.dvd_of_dvd_mul_left (by simpa only [mul_assoc] using hmdvd)
  obtain ⟨c, hc⟩ := hqdvd
  obtain ⟨b, hb⟩ := hm
  have hc_le : c ≤ j - 2 := by
    by_contra hgt
    have h1 := Nat.mul_le_mul_left q (show j - 2 + 1 ≤ c by omega)
    have h2 := Nat.mul_le_mul_right (j - 2) (show j - 1 ≤ q by omega)
    nlinarith
  have hceven : Even c := by
    apply even_iff_two_dvd.mpr
    apply hq.coprime_two_left.dvd_of_dvd_mul_left
    rw [← hc]
    simpa only [show j - 1 - 1 = j - 2 by omega] using (Nat.even_mul_pred_self (j - 1)).two_dvd
  obtain ⟨d, hd⟩ := hceven
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
  have hj2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
  have hcZ : ((j : ℤ) - 1) * ((j : ℤ) - 2) = (q : ℤ) * (c : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hc
    push_cast at h
    rwa [hj1, hj2] at h
  have hbZ : (j : ℤ) * ((j : ℤ) - 1) = (2 * (q : ℤ) + 1) * (b : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hb
    push_cast at h
    rwa [hj1] at h
  have hdZ : (c : ℤ) = 2 * (d : ℤ) := by omega
  have hdvd : ((2 * q + 1 : ℕ) : ℤ) ∣ 2 * (2 * (j : ℤ) - 2 - (d : ℤ)) := by
    refine ⟨2 * (b : ℤ) - (c : ℤ), ?_⟩
    push_cast
    linear_combination 2 * hbZ - 2 * hcZ + hdZ
  have hhalf := int_odd_dvd_of_dvd_two_mul (Nat.odd_iff.mpr (by omega) : Odd (2 * q + 1)) hdvd
  have hle := Int.le_of_dvd (by omega : 0 < 2 * (j : ℤ) - 2 - (d : ℤ)) hhalf
  omega

/-- Three excluded pair products force three distinct prime factors. -/
theorem odd_cubic_requires_three_primes {q j : ℕ} (hq : Odd q)
    (hj : 4 ≤ j) (hjq : j ≤ q) (hnot3 : ¬ 3 ∣ 2 * q + 1)
    (hqdvd : q ∣ j * (j - 1) * (j - 2)) (hmdvd : 2 * q + 1 ∣ 3 * j * (j - 1)) :
    3 ≤ q.primeFactors.card := by
  have hcp0 : ¬ q.Coprime j := by
    intro hcop
    exact odd_pair_one_two_impossible hq hj hjq hnot3
      (hcop.dvd_of_dvd_mul_left (by simpa only [mul_assoc] using hqdvd)) hmdvd
  have hcp1 : ¬ q.Coprime (j - 1) := by
    intro hcop
    exact pair_zero_two_impossible hj hjq hnot3
      (hcop.dvd_of_dvd_mul_left (by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hqdvd)) hmdvd
  have hcp2 : ¬ q.Coprime (j - 2) := by
    intro hcop
    exact odd_pair_divisibility_impossible hq hj hjq
      (hcop.dvd_of_dvd_mul_right hqdvd) hmdvd
  obtain ⟨a, ha, haq, haj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcp0
  obtain ⟨b, hb, hbq, hbj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcp1
  obtain ⟨c, hc, hcq, hcj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcp2
  have ha3 : 3 ≤ a := by
    have ha2 : a ≠ 2 := by
      intro heq
      subst a
      exact hq.not_two_dvd_nat haq
    have := ha.two_le
    omega
  have hab : a ≠ b := by
    intro heq
    have hd : a ∣ 1 := by
      have hd := Nat.dvd_sub haj (heq ▸ hbj)
      rwa [show j - (j - 1) = 1 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  have hac : a ≠ c := by
    intro heq
    have hd : a ∣ 2 := by
      have hd := Nat.dvd_sub haj (heq ▸ hcj)
      rwa [show j - (j - 2) = 2 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hbc : b ≠ c := by
    intro heq
    have hd : b ∣ 1 := by
      have hd := Nat.dvd_sub hbj (heq ▸ hcj)
      rwa [show j - 1 - (j - 2) = 1 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    have := hb.two_le
    omega
  have hmem_a : a ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨ha, haq, by omega⟩
  have hmem_b : b ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hb, hbq, by omega⟩
  have hmem_c : c ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hc, hcq, by omega⟩
  have hsubset : ({a, b, c} : Finset ℕ) ⊆ q.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hmem_a
    · exact hmem_b
    · exact hmem_c
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    simp [hab, hac, hbc]
  have := Finset.card_le_card hsubset
  omega

/-- In the branch `3 ∤ n-1`, every counterexample needs at least three distinct
prime factors in the odd part of `n-2`. -/
theorem i3_counterexample_half_sub_one_three_primes {n j : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2) (hnot3 : ¬ 3 ∣ n - 1)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    3 ≤ (n / 2 - 1).primeFactors.card := by
  have hn4 : 4 ∣ n := by
    by_contra hn4
    exact hno (erdos_699_i3_of_not_four_dvd hj hjn hn4)
  have hq : Odd (n / 2 - 1) := Nat.odd_iff.mpr (by omega)
  have hn : n = 2 * (n / 2 - 1 + 1) := by omega
  have hjq : j ≤ n / 2 - 1 := by
    by_contra hgt
    exact hno (i3_even_center hj (by omega))
  have hmod := i3_counterexample_half_moduli hn hq hj hjn hno
  apply odd_cubic_requires_three_primes hq hj hjq ?_ hmod.1 hmod.2
  rwa [show 2 * (n / 2 - 1) + 1 = n - 1 by omega]

/-- An unbounded sufficient condition covering odd half-parts with at most two
distinct primes, provided `3 ∤ n-1`. -/
theorem i3_of_half_sub_one_at_most_two_primes {n j : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2) (hnot3 : ¬ 3 ∣ n - 1)
    (hcard : (n / 2 - 1).primeFactors.card ≤ 2) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  by_contra hno
  have := i3_counterexample_half_sub_one_three_primes hj hjn hnot3 hno
  omega

end Erdos699Partial


/- ===== from Erdos699I3ModEight ===== -/

/-! A modulo-eight exclusion for the zeroth/second factor assignment in
the `i = 3` case. The full Erdős 699 conjecture remains open. -/

namespace Erdos699Partial

/-- The zeroth/second assignment forces an exact quadratic equation. -/
lemma pair_zero_two_quadratic {Q J C : ℤ} (hQ : 5 ≤ Q) (hJ : 4 ≤ J)
    (hJQ : J ≤ Q) (hC : J * (J - 2) = Q * C)
    (hM : 2 * Q + 1 ∣ 3 * J * (J - 1)) :
    3 * (Q + 1 - J) ^ 2 = Q ^ 2 + 5 * Q + 3 := by
  have hCle : C ≤ J := by
    by_contra hgt
    have hmul := mul_lt_mul_of_pos_left (show J < C by omega) (by omega : 0 < Q)
    have hprod := mul_le_mul_of_nonneg_left (show J - 2 ≤ Q by omega) (by omega : 0 ≤ J)
    nlinarith
  have hFpos : 0 < 2 * J - C := by omega
  have hFle : 2 * J - C ≤ Q + 2 := by
    by_contra hgt
    have hmul := mul_lt_mul_of_pos_left (show Q + 2 < 2 * J - C by omega) (by omega : 0 < Q)
    nlinarith [sq_nonneg (Q - J)]
  obtain ⟨b, hb⟩ := hM
  have hdiv : 2 * Q + 1 ∣ 3 * (2 * J - C) := by
    refine ⟨2 * b - 3 * C, ?_⟩
    linear_combination 2 * hb - 6 * hC
  obtain ⟨k, hk⟩ := hdiv
  have hkpos : 0 < k := by
    have hprod : 0 < (2 * Q + 1) * k := by rw [← hk]; omega
    exact pos_of_mul_pos_right hprod (by omega)
  have hklt : k < 2 := by
    by_contra hgt
    have hmul := mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) (by omega : 0 ≤ 2 * Q + 1)
    nlinarith
  have hk1 : k = 1 := by omega
  rw [hk1, mul_one] at hk
  linear_combination -Q * hk + 3 * hC

/-- Three times a square cannot equal the indicated polynomial at `Q ≡ 7 mod 8`. -/
lemma no_three_square_mod_eight {Q D : ℤ} (hQ : Q % 8 = 7)
    (heq : 3 * D ^ 2 = Q ^ 2 + 5 * Q + 3) : False := by
  have hmod := congrArg (fun x : ℤ => x % 8) heq
  norm_num [sq, Int.add_emod, Int.mul_emod, hQ] at hmod
  have h0 : 0 ≤ D % 8 := Int.emod_nonneg _ (by decide)
  have hlt : D % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  generalize D % 8 = d at *
  interval_cases d <;> norm_num at hmod

/-- No exception for the prime three remains when `q ≡ 7 mod 8`. -/
theorem pair_zero_two_impossible_mod_eight {q j : ℕ} (hq : q % 8 = 7)
    (hj : 4 ≤ j) (hjq : j ≤ q) (hqdvd : q ∣ j * (j - 2))
    (hmdvd : 2 * q + 1 ∣ 3 * j * (j - 1)) : False := by
  obtain ⟨c, hc⟩ := hqdvd
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
  have hj2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
  have hC : (j : ℤ) * ((j : ℤ) - 2) = (q : ℤ) * (c : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hc
    push_cast at h
    rwa [hj2] at h
  have hM : 2 * (q : ℤ) + 1 ∣ 3 * (j : ℤ) * ((j : ℤ) - 1) := by
    have h := Int.ofNat_dvd.mpr hmdvd
    push_cast at h
    rwa [hj1] at h
  have heq := pair_zero_two_quadratic (by omega : 5 ≤ (q : ℤ))
    (by omega : 4 ≤ (j : ℤ)) (by omega : (j : ℤ) ≤ (q : ℤ)) hC hM
  exact no_three_square_mod_eight (by exact_mod_cast hq) heq

/-- All remaining counterexamples have `n/2-1 ≡ 7 mod 8`. -/
theorem i3_counterexample_half_mod_eight {n j : ℕ} (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    (n / 2 - 1) % 8 = 7 := by
  have h4 : 4 ∣ n := by
    by_contra h4
    exact hno (erdos_699_i3_of_not_four_dvd hj hjn h4)
  have h16 : 16 ∣ n.choose 3 := by
    by_contra h16
    exact hno (i3_of_not_sixteen_dvd (by omega) hjn h16)
  have hres := sixteen_dvd_choose_three_residue (by omega) h16
  omega

/-- Every counterexample excludes absorption by `j(j-2)`, including `3 ∣ n-1`. -/
theorem i3_counterexample_half_sub_one_not_dvd_zero_two {n j : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    ¬ (n / 2 - 1) ∣ j * (j - 2) := by
  have hq8 := i3_counterexample_half_mod_eight hj hjn hno
  have hqodd : Odd (n / 2 - 1) := Nat.odd_iff.mpr (by omega)
  have h4 : 4 ∣ n := by
    by_contra h4
    exact hno (erdos_699_i3_of_not_four_dvd hj hjn h4)
  have hn : n = 2 * (n / 2 - 1 + 1) := by omega
  have hjq : j ≤ n / 2 - 1 := by
    by_contra hgt
    exact hno (i3_even_center hj (by omega))
  have hmod := i3_counterexample_half_moduli hn hqodd hj hjn hno
  intro hdiv
  exact pair_zero_two_impossible_mod_eight hq8 hj hjq hdiv hmod.2

end Erdos699Partial


/- ===== from Erdos699I3LastPair ===== -/

/-! Retain the odd-divisor condition in the last-two-factor assignment.
These are partial results for `i = 3`, not a solution of the full conjecture. -/

namespace Erdos699Partial

/-- The last-two-factor assignment has only two possible small multipliers. -/
lemma pair_one_two_multipliers {Q J C : ℤ} (hQ : 5 ≤ Q) (hodd : Odd Q)
    (hJ : 4 ≤ J) (hJQ : J ≤ Q) (hC : (J - 1) * (J - 2) = Q * C)
    (hM : 2 * Q + 1 ∣ 3 * J * (J - 1)) :
    3 * (4 * J - 4 - C) = 2 * (2 * Q + 1) ∨
      3 * (4 * J - 4 - C) = 4 * (2 * Q + 1) := by
  have hCpos : 0 < C := by
    have hp : 0 < Q * C := by
      rw [← hC]
      exact mul_pos (by omega) (by omega)
    exact pos_of_mul_pos_right hp (by omega)
  have hCle : C ≤ J - 2 := by
    by_contra hgt
    have hm := mul_lt_mul_of_pos_left (show J - 2 < C by omega) (by omega : 0 < Q)
    have hprod := mul_le_mul_of_nonneg_right (show J - 1 ≤ Q by omega) (by omega : 0 ≤ J - 2)
    nlinarith
  have hQnot2 : ¬ (2 : ℤ) ∣ Q := by
    rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := hodd
    omega
  have hp2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hC2 : (2 : ℤ) ∣ C := by
    apply (hp2.dvd_or_dvd ?_).resolve_left hQnot2
    rw [← hC]
    simpa only [show J - 1 - 1 = J - 2 by ring] using (Int.even_mul_pred_self (J - 1)).two_dvd
  obtain ⟨d, hd⟩ := hC2
  obtain ⟨b, hb⟩ := hM
  have hdiv : 2 * Q + 1 ∣ 3 * (4 * J - 4 - C) := by
    refine ⟨2 * b - 3 * C, ?_⟩
    linear_combination 2 * hb - 6 * hC
  obtain ⟨k, hk⟩ := hdiv
  have hFpos : 0 < 4 * J - 4 - C := by omega
  have hkpos : 0 < k := by
    have hp : 0 < (2 * Q + 1) * k := by rw [← hk]; omega
    exact pos_of_mul_pos_right hp (by omega)
  have hklt : k < 6 := by
    by_contra hgt
    have hm := mul_le_mul_of_nonneg_left (show 6 ≤ k by omega) (by omega : 0 ≤ 2 * Q + 1)
    nlinarith
  have hk2 : (2 : ℤ) ∣ k := by
    have hprod : (2 : ℤ) ∣ (2 * Q + 1) * k := by
      rw [← hk]
      refine ⟨3 * (2 * J - 2 - d), ?_⟩
      rw [hd]
      ring
    apply (hp2.dvd_or_dvd hprod).resolve_left
    rintro ⟨a, ha⟩
    omega
  obtain ⟨a, ha⟩ := hk2
  rcases (show k = 2 ∨ k = 4 by omega) with hk2 | hk4
  · left
    simpa only [hk2, mul_comm] using hk
  · right
    simpa only [hk4, mul_comm] using hk

/-- The two multiplier alternatives give exact Pell-type equations. -/
theorem pair_one_two_pell {Q J C : ℤ} (hQ : 5 ≤ Q) (hodd : Odd Q)
    (hJ : 4 ≤ J) (hJQ : J ≤ Q) (hC : (J - 1) * (J - 2) = Q * C)
    (hM : 2 * Q + 1 ∣ 3 * J * (J - 1)) :
    3 * (4 * Q + 1 - 2 * (J - 1)) ^ 2 - 2 * (4 * Q + 1) ^ 2 = 1 ∨
      3 * (4 * Q + 1 - 2 * (J - 1)) ^ 2 - (4 * Q + 1) ^ 2 = 2 := by
  rcases pair_one_two_multipliers hQ hodd hJ hJQ hC hM with h2 | h4
  · left
    linear_combination -4 * Q * h2 + 12 * hC
  · right
    linear_combination -4 * Q * h4 + 12 * hC

/-- Every odd divisor of `n` divides `3j` in an `i = 3` counterexample. -/
theorem i3_counterexample_odd_divisor_n {n j u : ℕ} (hu : Odd u) (hun : u ∣ n)
    (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    u ∣ 3 * j := by
  obtain ⟨t, v, hv, heq⟩ := Nat.exists_eq_two_pow_mul_odd
    (Nat.ne_of_gt (Nat.choose_pos (by omega : 3 ≤ n)))
  have hcop : v.Coprime (n.choose j) := by
    by_contra hnc
    obtain ⟨p, hp, hpv, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp2 : p ≠ 2 := by
      intro hp2
      subst p
      exact (Nat.prime_two.coprime_iff_not_dvd.mp hv.coprime_two_left) hpv
    exact hno ⟨p, hp, by have := hp.two_le; omega,
      Nat.dvd_gcd (hpv.trans (heq ▸ dvd_mul_left v _)) hpj⟩
  have hu3v : u ∣ 3 * v := odd_dvd_three_mul_of_choose_three heq hu
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hun _) _)
  have hchoose : (n.choose j) * j = n * (n - 1).choose (j - 1) := by
    simpa only [Nat.choose_one_right] using (Nat.choose_mul (n := n) (s := 1) (k := j) (by omega))
  have huBj : u ∣ (n.choose j) * j := by
    rw [hchoose]
    exact dvd_mul_of_dvd_left hun _
  have huv : u ∣ (3 * j) * v := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using dvd_mul_of_dvd_left hu3v j
  have huB : u ∣ (3 * j) * (n.choose j) := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using dvd_mul_of_dvd_right huBj 3
  have h := Nat.dvd_gcd huv huB
  rwa [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at h

/-- The retained odd-divisor condition collapses the odd part to a divisor of three. -/
lemma last_pair_odd_divisor {q j u : ℕ} (hq : Odd q) (hj : 4 ≤ j) (hjq : j ≤ q)
    (hqdvd : q ∣ (j - 1) * (j - 2)) (hmdvd : 2 * q + 1 ∣ 3 * j * (j - 1))
    (hu : Odd u) (huq : u ∣ q + 1) (huj : u ∣ 3 * j) : u ∣ 3 := by
  obtain ⟨c, hc⟩ := hqdvd
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
  have hj2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
  have hC : ((j : ℤ) - 1) * ((j : ℤ) - 2) = (q : ℤ) * (c : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hc
    push_cast at h
    rwa [hj1, hj2] at h
  have hM : 2 * (q : ℤ) + 1 ∣ 3 * (j : ℤ) * ((j : ℤ) - 1) := by
    have h := Int.ofNat_dvd.mpr hmdvd
    push_cast at h
    rwa [hj1] at h
  have hqpos : 5 ≤ q := by obtain ⟨a, ha⟩ := hq; omega
  have huQ : (u : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast huq
  have huJ : (u : ℤ) ∣ 3 * (j : ℤ) := by exact_mod_cast huj
  have hdiv (k : ℤ) (hF : 3 * (4 * (j : ℤ) - 4 - (c : ℤ)) = (2 * (q : ℤ) + 1) * k) :
      (u : ℤ) ∣ 18 - 3 * k := by
    have hid : 18 - 3 * k = (3 * (j : ℤ)) * (3 * (j : ℤ) + 3) -
        ((q : ℤ) + 1) * (9 * (c : ℤ) + 6 * k) := by
      linear_combination -3 * hF - 9 * hC
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_left huJ _) (dvd_mul_of_dvd_left huQ _)
  rcases pair_one_two_multipliers (by omega : 5 ≤ (q : ℤ)) (by exact_mod_cast hq)
      (by omega : 4 ≤ (j : ℤ)) (by omega : (j : ℤ) ≤ (q : ℤ)) hC hM with h2 | h4
  · have h12 : u ∣ 4 * 3 := by
      have h12Z : (u : ℤ) ∣ 12 := by
        simpa only [show (18 : ℤ) - 3 * 2 = 12 by norm_num] using
          (hdiv 2 (by simpa only [mul_comm] using h2))
      exact_mod_cast h12Z
    exact (hu.coprime_two_right.pow_right 2).dvd_of_dvd_mul_left h12
  · have h6 : u ∣ 2 * 3 := by
      have h6Z : (u : ℤ) ∣ 6 := by
        simpa only [show (18 : ℤ) - 3 * 4 = 6 by norm_num] using
          (hdiv 4 (by simpa only [mul_comm] using h4))
      exact_mod_cast h6Z
    exact hu.coprime_two_right.dvd_of_dvd_mul_left h6

/-- A counterexample using the last-two-factor assignment must have `n` a power of two. -/
theorem i3_last_pair_requires_power_two {n j : ℕ} (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hlast : (n / 2 - 1) ∣ (j - 1) * (j - 2))
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    ∃ t : ℕ, n = 2 ^ t := by
  have hq8 := i3_counterexample_half_mod_eight hj hjn hno
  have hq : Odd (n / 2 - 1) := Nat.odd_iff.mpr (by omega)
  have h4 : 4 ∣ n := by
    by_contra h4
    exact hno (erdos_699_i3_of_not_four_dvd hj hjn h4)
  have hn : n = 2 * (n / 2 - 1 + 1) := by omega
  have hjq : j ≤ n / 2 - 1 := by
    by_contra hgt
    exact hno (i3_even_center hj (by omega))
  have hmod := i3_counterexample_half_moduli hn hq hj hjn hno
  have h3m : 3 ∣ n - 1 := by
    by_contra hnot3
    apply odd_pair_one_two_impossible hq hj hjq ?_ hlast hmod.2
    rwa [show 2 * (n / 2 - 1) + 1 = n - 1 by omega]
  have h3n : ¬ 3 ∣ n := by omega
  obtain ⟨t, u, hu, hnu⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hun : u ∣ n := hnu ▸ dvd_mul_left u _
  have huq : u ∣ n / 2 - 1 + 1 := by
    apply hu.coprime_two_right.dvd_of_dvd_mul_left
    rwa [← hn]
  have huj := i3_counterexample_odd_divisor_n hu hun hj hjn hno
  have hu3 := last_pair_odd_divisor hq hj hjq hlast hmod.2 hu huq huj
  have hu1 : u = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hu3 with h1 | h3
    · exact h1
    · exact False.elim (h3n (h3 ▸ hun))
  exact ⟨t, by simpa only [hu1, mul_one] using hnu⟩

/-- If no pair can absorb an odd divisor of a cubic, its support has size at least three. -/
lemma odd_cubic_pair_exclusions_three_primes {q j : ℕ} (hq : Odd q) (hj : 4 ≤ j)
    (hdiv : q ∣ j * (j - 1) * (j - 2))
    (h01 : ¬ q ∣ j * (j - 1)) (h02 : ¬ q ∣ j * (j - 2))
    (h12 : ¬ q ∣ (j - 1) * (j - 2)) : 3 ≤ q.primeFactors.card := by
  have hcp0 : ¬ q.Coprime j := by
    intro hcop
    exact h12 (hcop.dvd_of_dvd_mul_left (by simpa only [mul_assoc] using hdiv))
  have hcp1 : ¬ q.Coprime (j - 1) := by
    intro hcop
    exact h02 (hcop.dvd_of_dvd_mul_left (by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hdiv))
  have hcp2 : ¬ q.Coprime (j - 2) := fun hcop => h01 (hcop.dvd_of_dvd_mul_right hdiv)
  obtain ⟨a, ha, haq, haj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcp0
  obtain ⟨b, hb, hbq, hbj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcp1
  obtain ⟨c, hc, hcq, hcj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcp2
  have ha3 : 3 ≤ a := by
    have h2 : a ≠ 2 := by rintro rfl; exact hq.not_two_dvd_nat haq
    have := ha.two_le
    omega
  have hab : a ≠ b := by
    intro h
    have hd : a ∣ 1 := by
      have hd := Nat.dvd_sub haj (h ▸ hbj)
      rwa [show j - (j - 1) = 1 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  have hac : a ≠ c := by
    intro h
    have hd : a ∣ 2 := by
      have hd := Nat.dvd_sub haj (h ▸ hcj)
      rwa [show j - (j - 2) = 2 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hbc : b ≠ c := by
    intro h
    have hd : b ∣ 1 := by
      have hd := Nat.dvd_sub hbj (h ▸ hcj)
      rwa [show j - 1 - (j - 2) = 1 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    have := hb.two_le
    omega
  have hq0 : q ≠ 0 := by have := hq.pos; omega
  have hmem_a := Nat.mem_primeFactors.mpr ⟨ha, haq, hq0⟩
  have hmem_b := Nat.mem_primeFactors.mpr ⟨hb, hbq, hq0⟩
  have hmem_c := Nat.mem_primeFactors.mpr ⟨hc, hcq, hq0⟩
  have hsubset : ({a, b, c} : Finset ℕ) ⊆ q.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hmem_a
    · exact hmem_b
    · exact hmem_c
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by simp [hab, hac, hbc]
  have := Finset.card_le_card hsubset
  omega

/-- With at most two prime factors, only the last-two-factor assignment remains. -/
theorem i3_two_primes_force_last_pair {n j : ℕ} (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hcard : (n / 2 - 1).primeFactors.card ≤ 2)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    (n / 2 - 1) ∣ (j - 1) * (j - 2) := by
  by_contra h12
  have hq8 := i3_counterexample_half_mod_eight hj hjn hno
  have hq : Odd (n / 2 - 1) := Nat.odd_iff.mpr (by omega)
  have h4 : 4 ∣ n := by
    by_contra h4
    exact hno (erdos_699_i3_of_not_four_dvd hj hjn h4)
  have hn : n = 2 * (n / 2 - 1 + 1) := by omega
  have hmod := i3_counterexample_half_moduli hn hq hj hjn hno
  have h01 := i3_counterexample_half_sub_one_not_dvd_pair hj hjn hno
  have h02 := i3_counterexample_half_sub_one_not_dvd_zero_two hj hjn hno
  have := odd_cubic_pair_exclusions_three_primes hq hj hmod.1 h01 h02 h12
  omega

/-- Any counterexample with at most two primes in `n/2-1` has `n` a power of two. -/
theorem i3_two_primes_require_power_two {n j : ℕ} (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hcard : (n / 2 - 1).primeFactors.card ≤ 2)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    ∃ t : ℕ, n = 2 ^ t :=
  i3_last_pair_requires_power_two hj hjn (i3_two_primes_force_last_pair hj hjn hcard hno) hno

/-- The two-prime case is proved whenever `n` has a nontrivial odd part. -/
theorem i3_of_two_primes_not_power_two {n j : ℕ} (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hcard : (n / 2 - 1).primeFactors.card ≤ 2) (hn : ¬ ∃ t : ℕ, n = 2 ^ t) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  by_contra hno
  exact hn (i3_two_primes_require_power_two hj hjn hcard hno)

/-- A form with a directly checkable odd prime divisor of `n`. -/
theorem i3_of_two_primes_odd_prime_factor {n j p : ℕ} (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hcard : (n / 2 - 1).primeFactors.card ≤ 2)
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hpn : p ∣ n) :
    ∃ r, Nat.Prime r ∧ 3 ≤ r ∧ r ∣ (n.choose 3).gcd (n.choose j) := by
  apply i3_of_two_primes_not_power_two hj hjn hcard
  rintro ⟨t, ht⟩
  have hd : p ∣ 2 := hp.dvd_of_dvd_pow (ht ▸ hpn)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

end Erdos699Partial


/- ===== from Erdos699I3ThreeFactor ===== -/

/-! Restore the factor of three in the neighbor modulus when it occurs
in `n.choose 3`. These are partial results; the full target remains open. -/

namespace Erdos699Partial

lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 2
  simpa [Nat.descFactorial_succ, Nat.factorial, mul_comm] using h.symm

/-- Once three occurs in the first binomial, every odd divisor of its
uncancelled cubic is coprime to the second binomial in a counterexample. -/
theorem i3_counterexample_odd_cubic_coprime {n j m : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2) (hm : Odd m)
    (hmc : m ∣ n * (n - 1) * (n - 2)) (h3 : 3 ∣ n.choose 3)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    m.Coprime (n.choose j) := by
  obtain ⟨t, v, _, heq⟩ := Nat.exists_eq_two_pow_mul_odd
    (Nat.ne_of_gt (Nat.choose_pos (by omega : 3 ≤ n)))
  have hm3v := odd_dvd_three_mul_of_choose_three heq hm hmc
  by_contra hnc
  obtain ⟨p, hp, hpm, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hm.coprime_two_left) hpm
  have hpge : 3 ≤ p := by have := hp.two_le; omega
  have hpn : p ∣ n.choose 3 := by
    rcases hp.dvd_mul.mp (hpm.trans hm3v) with hp3 | hpv
    · have hple := Nat.le_of_dvd (by decide : 0 < 3) hp3
      have heq3 : p = 3 := by omega
      simpa only [heq3] using h3
    · exact hpv.trans (heq ▸ dvd_mul_left v _)
  exact hno ⟨p, hp, hpge, Nat.dvd_gcd hpn hpj⟩

/-- Under the same hypothesis the odd part of `n` divides `j`, improving
the earlier necessary divisibility by `3j`. -/
theorem i3_counterexample_odd_divisor_n_of_three_dvd {n j u : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2) (hu : Odd u) (hun : u ∣ n)
    (h3 : 3 ∣ n.choose 3)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    u ∣ j := by
  have huc : u ∣ n * (n - 1) * (n - 2) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hun _) _
  have hc := i3_counterexample_odd_cubic_coprime hj hjn hu huc h3 hno
  simpa only [Nat.choose_one_right] using
    (divisor_transfer (by omega : 1 ≤ j) (by simpa only [Nat.choose_one_right] using hun) hc)

/-- The neighbor congruence loses no factor of three when three divides
the first binomial. This follows from divisor transfer at index two. -/
theorem i3_counterexample_full_neighbor {n j : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2) (hn : Even n) (h3 : 3 ∣ n.choose 3)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    n - 1 ∣ j * (j - 1) := by
  have hm : Odd (n - 1) := Nat.odd_iff.mpr (by
    obtain ⟨a, ha⟩ := hn
    omega)
  have hmc : n - 1 ∣ n * (n - 1) * (n - 2) :=
    dvd_mul_of_dvd_left (dvd_mul_left (n - 1) n) _
  have hc := i3_counterexample_odd_cubic_coprime hj hjn hm hmc h3 hno
  have hchoose : n - 1 ∣ n.choose 2 := by
    apply hm.coprime_two_right.dvd_of_dvd_mul_left
    rw [two_mul_choose_two]
    exact dvd_mul_left (n - 1) n
  have hsmall := divisor_transfer (by omega : 2 ≤ j) hchoose hc
  rw [← two_mul_choose_two]
  exact dvd_mul_of_dvd_right hsmall 2

/-- Neither small multiplier is possible if the full neighbor divides
the pair product. No Pell or integral-point classification is needed. -/
theorem last_pair_full_neighbor_impossible {q j : ℕ} (hq : Odd q)
    (hj : 4 ≤ j) (hjq : j ≤ q)
    (hqdvd : q ∣ (j - 1) * (j - 2)) (hmdvd : 2 * q + 1 ∣ j * (j - 1)) : False := by
  obtain ⟨c, hc⟩ := hqdvd
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
  have hj2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
  have hC : ((j : ℤ) - 1) * ((j : ℤ) - 2) = (q : ℤ) * (c : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hc
    push_cast at h
    rwa [hj1, hj2] at h
  have hM : 2 * (q : ℤ) + 1 ∣ (j : ℤ) * ((j : ℤ) - 1) := by
    have h := Int.ofNat_dvd.mpr hmdvd
    push_cast at h
    rwa [hj1] at h
  obtain ⟨b, hb⟩ := hM
  have hF : 2 * (q : ℤ) + 1 ∣ 4 * (j : ℤ) - 4 - (c : ℤ) := by
    refine ⟨2 * b - c, ?_⟩
    linear_combination 2 * hb - 2 * hC
  obtain ⟨d, hd⟩ := hF
  have h3M : 2 * (q : ℤ) + 1 ∣ 3 * (j : ℤ) * ((j : ℤ) - 1) := by
    exact ⟨3 * b, by linear_combination 3 * hb⟩
  have hqpos : 5 ≤ q := by obtain ⟨a, ha⟩ := hq; omega
  have hmul := pair_one_two_multipliers (by omega : 5 ≤ (q : ℤ))
    (by exact_mod_cast hq) (by omega : 4 ≤ (j : ℤ)) (by omega) hC h3M
  have hmne : 2 * (q : ℤ) + 1 ≠ 0 := by omega
  rcases hmul with h2 | h4
  · have hcancel : (2 * (q : ℤ) + 1) * (3 * d) = (2 * (q : ℤ) + 1) * 2 := by
      linear_combination h2 - 3 * hd
    have := mul_left_cancel₀ hmne hcancel
    omega
  · have hcancel : (2 * (q : ℤ) + 1) * (3 * d) = (2 * (q : ℤ) + 1) * 4 := by
      linear_combination h4 - 3 * hd
    have := mul_left_cancel₀ hmne hcancel
    omega

/-- An unconditional result with no bound on `n`: the two-prime slice holds
whenever three divides the first binomial. -/
theorem i3_of_two_primes_three_dvd_choose {n j : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hcard : (n / 2 - 1).primeFactors.card ≤ 2) (h3 : 3 ∣ n.choose 3) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  by_contra hno
  have hq8 := i3_counterexample_half_mod_eight hj hjn hno
  have hq : Odd (n / 2 - 1) := Nat.odd_iff.mpr (by omega)
  have hn4 : 4 ∣ n := by
    by_contra hnot4
    exact hno (erdos_699_i3_of_not_four_dvd hj hjn hnot4)
  have hneven : Even n := by
    obtain ⟨s, hs⟩ := hn4
    exact ⟨2 * s, by omega⟩
  have hneighbor := i3_counterexample_full_neighbor hj hjn hneven h3 hno
  have hn1 : n - 1 = 2 * (n / 2 - 1) + 1 := by omega
  rw [hn1] at hneighbor
  have hjq : j ≤ n / 2 - 1 := by
    by_contra hgt
    exact hno (i3_even_center hj (by omega))
  exact last_pair_full_neighbor_impossible hq hj hjq
    (i3_two_primes_force_last_pair hj hjn hcard hno) hneighbor

/-- A residue condition sufficient for three to divide the first binomial. -/
lemma three_dvd_choose_of_nine_dvd_neighbor {n : ℕ} (h9 : 9 ∣ n - 1) :
    3 ∣ n.choose 3 := by
  have h9c : 9 ∣ 6 * n.choose 3 := by
    rw [six_mul_choose_three]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h9 n) _
  omega

/-- The two-prime slice holds for every admissible pair with `n ≡ 1 mod 9`. -/
theorem i3_of_two_primes_nine_dvd_neighbor {n j : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hcard : (n / 2 - 1).primeFactors.card ≤ 2) (h9 : 9 ∣ n - 1) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) :=
  i3_of_two_primes_three_dvd_choose hj hjn hcard (three_dvd_choose_of_nine_dvd_neighbor h9)

/-- Every remaining two-prime counterexample has one of two residues modulo nine. -/
theorem i3_two_primes_neighbor_mod_nine {n j : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hcard : (n / 2 - 1).primeFactors.card ≤ 2)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    n % 9 = 4 ∨ n % 9 = 7 := by
  have h3 : 3 ∣ n - 1 := by
    by_contra hnot3
    have := i3_counterexample_half_sub_one_three_primes hj hjn hnot3 hno
    omega
  have hnot9 : ¬ 9 ∣ n - 1 := by
    intro h9
    exact hno (i3_of_two_primes_nine_dvd_neighbor hj hjn hcard h9)
  omega

/-- The retained power-of-two branch is settled whenever its exponent
is divisible by six, without any bound on that exponent. -/
theorem i3_power_two_two_primes_six_dvd_exponent {n j t : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hcard : (n / 2 - 1).primeFactors.card ≤ 2) (hn : n = 2 ^ t) (ht : 6 ∣ t) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  apply i3_of_two_primes_nine_dvd_neighbor hj hjn hcard
  have hm : n % 9 = 1 := by
    obtain ⟨k, hk⟩ := ht
    rw [hn, hk, pow_mul, Nat.pow_mod, show 2 ^ 6 % 9 = 1 by decide]
    simp
  omega

/-- The remaining power-of-two exponents occupy only two residue classes. -/
theorem i3_two_primes_exponent_mod_six {n j t : ℕ}
    (hj : 4 ≤ j) (hjn : j ≤ n / 2)
    (hcard : (n / 2 - 1).primeFactors.card ≤ 2) (hn : n = 2 ^ t)
    (hno : ¬ ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j)) :
    t % 6 = 2 ∨ t % 6 = 4 := by
  have hres := i3_two_primes_neighbor_mod_nine hj hjn hcard hno
  have hpow : 2 ^ t = 2 ^ (t % 6) * (2 ^ 6) ^ (t / 6) := by
    calc
      _ = 2 ^ (t % 6 + 6 * (t / 6)) := congrArg (fun k : ℕ => 2 ^ k) (Nat.mod_add_div t 6).symm
      _ = _ := by rw [pow_add, pow_mul]
  have hm : n % 9 = 2 ^ (t % 6) % 9 := by
    have hblock : (2 ^ 6) ^ (t / 6) % 9 = 1 := by
      rw [Nat.pow_mod, show 2 ^ 6 % 9 = 1 by decide]
      simp
    rw [hn, hpow, Nat.mul_mod, hblock]
    simp
  have htlt : t % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases h : t % 6 <;> norm_num [h] at hm <;> omega

end Erdos699Partial


namespace Erdos699Partial

/-- A square modulo b cannot have Jacobi symbol -1. -/
private lemma excludes_square {a b : ℕ} {x : ℤ}
    (hs : jacobiSym (a : ℤ) b = -1) (hd : (b : ℤ) ∣ x ^ 2 - (a : ℤ)) : False := by
  have hm : (a : ℤ) ≡ x ^ 2 [ZMOD (b : ℤ)] := Int.modEq_iff_dvd.mpr hd
  have h := jacobiSym.mod_left' (b := b) hm
  rw [hs, jacobiSym.pow_left] at h
  nlinarith [sq_nonneg (jacobiSym x b)]

private lemma exclude_first_pell {y : ℕ} {D : ℤ}
    (hy4 : y % 4 = 1) (hy3 : y % 3 = 2)
    (hpell : 3 * D ^ 2 - 2 * (y : ℤ) ^ 2 = 1) : False := by
  have hr : (y : ℤ) % 3 = 2 := by exact_mod_cast hy3
  have hs : jacobiSym 3 y = -1 := calc
    _ = jacobiSym (y : ℤ) 3 := jacobiSym.quadratic_reciprocity_one_mod_four'
      (a := 3) (by decide) hy4
    _ = jacobiSym ((y : ℤ) % 3) 3 := jacobiSym.mod_left _ _
    _ = -1 := by rw [hr] <;> norm_num
  apply excludes_square (a := 3) (x := 3 * D) hs
  exact ⟨6 * (y : ℤ), by linear_combination 3 * hpell⟩

private def inOrbit41 (r : ℕ) : Prop :=
  r = 23 ∨ r = 37 ∨ r = 16 ∨ r = 10 ∨ r = 18

/-- Repeated squaring starts at 64 modulo 41 and stays in these five residues. -/
private lemma block_residue (s : ℕ) : inOrbit41 (64 ^ (2 ^ s) % 41) := by
  induction s with
  | zero => exact Or.inl (by decide)
  | succ s ih =>
    rw [pow_succ (2 : ℕ) s, pow_mul, Nat.pow_mod]
    rcases ih with h | h | h | h | h <;> rw [h] <;> unfold inOrbit41 <;> decide

private lemma block_character (s : ℕ) : jacobiSym 41 (64 ^ (2 ^ s) + 1) = -1 := by
  let b : ℕ := 64 ^ (2 ^ s)
  have he : Even b := (by decide : Even (64 : ℕ)).pow_of_ne_zero (by positivity : (2 : ℕ) ^ s ≠ 0)
  have ho : Odd (b + 1) := by
    obtain ⟨v, hv⟩ := he
    exact ⟨v, by omega⟩
  have hr : inOrbit41 (b % 41) := block_residue s
  change jacobiSym 41 (b + 1) = -1
  calc
    _ = jacobiSym ((b + 1 : ℕ) : ℤ) 41 :=
      jacobiSym.quadratic_reciprocity_one_mod_four (a := 41) (by decide) ho
    _ = jacobiSym (((b + 1 : ℕ) : ℤ) % 41) 41 := jacobiSym.mod_left _ _
    _ = -1 := by
      have hrZ : ((b + 1 : ℕ) : ℤ) % 41 = ((b % 41 : ℕ) : ℤ) + 1 := by
        rcases hr with h | h | h | h | h <;> omega
      rw [hrZ]
      rcases hr with h | h | h | h | h <;> rw [h] <;> norm_num

private lemma power_blocks {n t r : ℕ} (hn : n = 2 ^ t) (hr : t % 6 = r) :
    n = 2 ^ r * 64 ^ (t / 6) := calc
  n = 2 ^ t := hn
  _ = 2 ^ (r + 6 * (t / 6)) := congrArg (fun e : ℕ => 2 ^ e) (by omega)
  _ = _ := by rw [pow_add, pow_mul] <;> rfl

private lemma exclude_second_mod_nine {D Y : ℤ} (hy : Y % 9 = 2)
    (hpell : 3 * D ^ 2 - Y ^ 2 = 2) : False := by
  have hbad : ∀ d : ZMod 9, 3 * d ^ 2 - 2 ^ 2 ≠ 2 := by decide
  have hyZ : (Y : ZMod 9) = 2 := (ZMod.intCast_eq_intCast_iff' Y 2 9).mpr (by omega)
  apply hbad (D : ZMod 9)
  have h := congrArg (fun z : ℤ => (z : ZMod 9)) hpell
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hyZ] using h

/-- For t = 6m+2, the odd part of m supplies a divisor of n+4
modulo which the Pell equation would make 41 a square. -/
private lemma exclude_second_pell {n t : ℕ} {D : ℤ} (hn8 : 8 ≤ n)
    (hn : n = 2 ^ t) (ht : t % 6 = 2 ∨ t % 6 = 4) (hn3 : n % 3 = 1)
    (hpell : 3 * D ^ 2 - (2 * (n : ℤ) - 3) ^ 2 = 2) : False := by
  rcases ht with h2 | h4
  · have hblocks : n = 4 * 64 ^ (t / 6) := power_blocks hn h2
    have hm : t / 6 ≠ 0 := by
      intro hz
      simp [hz] at hblocks
      omega
    obtain ⟨s, u, hu, hs⟩ := Nat.exists_eq_two_pow_mul_odd hm
    let b : ℕ := 64 ^ (2 ^ s)
    have hnb : n = 4 * b ^ u := by
      simpa only [hs, pow_mul, b] using hblocks
    have hb : b + 1 ∣ b ^ u + 1 := by simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow b 1
    obtain ⟨v, hv⟩ := hb
    have hvN : n + 4 = (b + 1) * (4 * v) := by
      calc
        n + 4 = 4 * (b ^ u + 1) := by rw [hnb] <;> ring
        _ = _ := by rw [hv] <;> ring
    have hvZ : (n : ℤ) + 4 = ((b + 1 : ℕ) : ℤ) * (4 * (v : ℤ)) := by exact_mod_cast hvN
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (n : ℤ) - 7 = 3 * z := ⟨((n : ℤ) - 7) / 3, by omega⟩
    apply excludes_square (a := 41) (b := b + 1) (x := D) (block_character s)
    refine ⟨16 * (v : ℤ) * z, ?_⟩
    have hid : 3 * (D ^ 2 - 41) = 3 * (((b + 1 : ℕ) : ℤ) * (16 * (v : ℤ) * z)) := calc
      _ = 4 * ((n : ℤ) + 4) * ((n : ℤ) - 7) := by linear_combination hpell
      _ = _ := by rw [hvZ, hz] <;> ring
    omega
  · have hblocks : n = 16 * 64 ^ (t / 6) := power_blocks hn h4
    have hperiod : 64 ^ (t / 6) % 9 = 1 := by
      rw [Nat.pow_mod, show 64 % 9 = 1 by decide] <;> simp
    have hn7 : n % 9 = 7 := by rw [hblocks, Nat.mul_mod, hperiod] <;> decide
    exact exclude_second_mod_nine (by omega) hpell

end Erdos699Partial

open Erdos699Partial in
theorem OMA.solution : OMA.R_Erdos699_erdos_699_R2_H2_R1.H2 := by
  intro n j hj hjn hcard _h3
  by_contra hno
  obtain ⟨t, hnt⟩ := i3_two_primes_require_power_two hj hjn hcard hno
  have ht := i3_two_primes_exponent_mod_six hj hjn hcard hnt hno
  have hres := i3_two_primes_neighbor_mod_nine hj hjn hcard hno
  have hn3 : n % 3 = 1 := by
    rw [← Nat.mod_mod_of_dvd n (by decide : 3 ∣ 9)]
    rcases hres with h | h <;> rw [h] <;> decide
  have hq8 := i3_counterexample_half_mod_eight hj hjn hno
  have hq : Odd (n / 2 - 1) := Nat.odd_iff.mpr (by omega)
  have h4 : 4 ∣ n := by
    by_contra hn4
    exact hno (erdos_699_i3_of_not_four_dvd hj hjn hn4)
  have hn : n = 2 * (n / 2 - 1 + 1) := by omega
  have hjq : j ≤ n / 2 - 1 := by
    by_contra hgt
    exact hno (i3_even_center hj (by omega))
  have hmod := i3_counterexample_half_moduli hn hq hj hjn hno
  obtain ⟨c, hc⟩ := i3_two_primes_force_last_pair hj hjn hcard hno
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
  have hj2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
  have hC : ((j : ℤ) - 1) * ((j : ℤ) - 2) = ((n / 2 - 1 : ℕ) : ℤ) * (c : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hc
    push_cast at h
    rwa [hj1, hj2] at h
  have hM : 2 * ((n / 2 - 1 : ℕ) : ℤ) + 1 ∣ 3 * (j : ℤ) * ((j : ℤ) - 1) := by
    have h := Int.ofNat_dvd.mpr hmod.2
    push_cast at h
    rwa [hj1] at h
  have hpell := pair_one_two_pell (by omega : 5 ≤ ((n / 2 - 1 : ℕ) : ℤ))
    (by exact_mod_cast hq) (by omega : 4 ≤ (j : ℤ)) (by omega) hC hM
  rw [show 4 * ((n / 2 - 1 : ℕ) : ℤ) + 1 = 2 * (n : ℤ) - 3 by omega] at hpell
  rcases hpell with h | h
  · have hy : (((2 * n - 3 : ℕ) : ℤ)) = 2 * (n : ℤ) - 3 := by omega
    apply exclude_first_pell (y := 2 * n - 3)
      (D := 2 * (n : ℤ) - 3 - 2 * ((j : ℤ) - 1)) (by omega) (by omega)
    simpa only [hy] using h
  · exact exclude_second_pell (by omega) hnt ht hn3 h
