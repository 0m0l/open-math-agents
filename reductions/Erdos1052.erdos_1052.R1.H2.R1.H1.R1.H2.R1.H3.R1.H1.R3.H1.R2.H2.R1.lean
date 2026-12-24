import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R2
import Mathlib.Tactic.ReduceModChar

/-!
# Decoupling the five-core and binary parts in the prime-power many-supplier case

Credit: @perturbedmuffin

Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R3.H1.R2 (unique repeated
odd prime 5, prime-power odd exponent e = p^k with p >= 853 and p = 1 mod 6, a = 2 mod 4,
5 not dividing a, and at least two simple five-suppliers) into two decoupled problems:
  - H1: bound the residual five-exponent h left after cancelling the successor closure T of 1 + 5^e.
  - H2: for bounded h, bound the non-five-supplier primes in the complementary binary support U = S \ T.

Proved unconditionally here:
  1. Aurifeuillean binary-exponent exclusion (aurifeuillean_mod8): every odd divisor d of a
     satisfies d % 8 = 1 or d % 8 = 3 (using the identity 4^(2r+1) + 1 = (2^(2r+1) - 2^(r+1) + 1) *
     (2^(2r+1) + 2^(r+1) + 1) and the mod-3 / mod-5 residues of the factor coprime to 5).
  2. Additional small binary divisor exclusions for d in {9, 17, 19, 41, 43, 59, 67, 73, 97, 107, 139}.
  3. Complete T / U decoupling of the unitary balance equation (adapted from the closure method
     in R3.H2.R1).
  4. Sharp lower bound 7 <= h for prime-power exponents e = p^k (p >= 853, p = 1 mod 6), using
     one large root q >= 5119 from (1 + 5^p) / 6 and the exact two-adic budget on T at h = 4, j = 10.
-/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul two_pow_mul_pow_of_odd_primes_eq
    five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (hK5 setup mod_of_dvd_odd mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3
  (coprime_shift_of_dvd)

-- Section 1. Aurifeuillean and small binary-exponent exclusions.

private theorem aurifeuillean_mul (r : ℕ) :
    (2 ^ (2 * r + 1) + 1 - 2 ^ (r + 1)) * (2 ^ (2 * r + 1) + 2 ^ (r + 1) + 1) =
      2 ^ (2 * (2 * r + 1)) + 1 := by
  have hle : 2 ^ (r + 1) ≤ 2 ^ (2 * r + 1) + 1 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r + 1 ≤ 2 * r + 1)).trans (Nat.le_succ _)
  zify [hle]
  ring

/-- Every odd divisor d of a = v_2(n) satisfies d % 8 = 1 or d % 8 = 3. -/
theorem aurifeuillean_mod8 {a e d : ℕ} {S : Finset ℕ}
    (ha4 : a % 4 = 2) (he : Odd e)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hbal : (2 ^ a + 1) * (1 + 5 ^ e) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p))
    (hd : d ∣ a) (hdOdd : Odd d) : d % 8 = 1 ∨ d % 8 = 3 := by
  obtain ⟨_, hbin, _, _, _, _, _, hocc⟩ := facts hS (hK5 e) hbal
  have h3 : 3 ∣ 1 + 5 ^ e := (by decide : (3 : ℕ) ∣ 1 + 5).trans
    (by simpa only [one_pow] using he.nat_add_dvd_pow_add_pow 1 5)
  have hnoMod2 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
      (hqdiv : q ∣ 2 ^ a + 1) (hq3 : q % 3 = 2) : False := by
    have hqS := hbin q hq hq2 (by simpa using hq5) hqdiv
    exact hocc 3 Nat.prime_three (by decide) (by decide) h3 q hqS (by omega)
  have hdOddM : d % 2 = 1 := Nat.odd_iff.mp hdOdd
  have hpow : 2 ^ (2 * d) + 1 ∣ 2 ^ a + 1 := by
    have h := one_add_pow_dvd_of_odd_mul (z := 2) (mod_of_dvd_two_mod_four hd hdOddM ha4)
    simpa only [add_comm 1] using h
  obtain ⟨r, hr⟩ : ∃ r, d = 2 * r + 1 := ⟨d / 2, by omega⟩
  have hfac := aurifeuillean_mul r
  rw [← hr] at hfac
  by_contra hbad
  have hcase : d % 8 = 5 ∨ d % 8 = 7 := by omega
  rcases hcase with h5 | h7
  · obtain ⟨t, ht⟩ : ∃ t, r = 4 * t + 2 := ⟨r / 4, by omega⟩
    let B := 2 ^ (2 * r + 1) + 2 ^ (r + 1) + 1
    have hBdiv : B ∣ 2 ^ a + 1 := by
      simpa only [B, ← hr] using (Dvd.intro_left _ hfac).trans hpow
    have h1 : 2 ^ (2 * r + 1) = 32 * 256 ^ t := by
      rw [ht, show 2 * (4 * t + 2) + 1 = 5 + 8 * t by omega, pow_add, pow_mul]; norm_num
    have h2 : 2 ^ (r + 1) = 8 * 16 ^ t := by
      rw [ht, show 4 * t + 2 + 1 = 3 + 4 * t by omega, pow_add, pow_mul]; norm_num
    have hB2 : B % 2 = 1 := by
      dsimp [B]; rw [h1, h2]; omega
    have hB3 : B % 3 = 2 := by
      dsimp [B]; rw [h1, h2]
      have p1 : (256 : ℕ) ^ t % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      have p2 : (16 : ℕ) ^ t % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    have hB5 : B % 5 = 1 := by
      dsimp [B]; rw [h1, h2]
      have p1 : (256 : ℕ) ^ t % 5 = 1 := by rw [Nat.pow_mod]; norm_num
      have p2 : (16 : ℕ) ^ t % 5 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    obtain ⟨q, hq, hqB, hq3⟩ := exists_prime_mod3 B hB3
    have hq2 : q ≠ 2 := by rintro rfl; omega
    have hq5 : q ≠ 5 := by rintro rfl; omega
    exact hnoMod2 hq hq2 hq5 (hqB.trans hBdiv) hq3
  · obtain ⟨t, ht⟩ : ∃ t, r = 4 * t + 3 := ⟨r / 4, by omega⟩
    let A := 2 ^ (2 * r + 1) + 1 - 2 ^ (r + 1)
    have hAdiv : A ∣ 2 ^ a + 1 := by
      simpa only [A, ← hr] using (Dvd.intro _ hfac).trans hpow
    have hle : 2 ^ (r + 1) ≤ 2 ^ (2 * r + 1) + 1 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r + 1 ≤ 2 * r + 1)).trans (Nat.le_succ _)
    have hsum : A + 2 ^ (r + 1) = 2 ^ (2 * r + 1) + 1 := Nat.sub_add_cancel hle
    have h1 : 2 ^ (2 * r + 1) = 128 * 256 ^ t := by
      rw [ht, show 2 * (4 * t + 3) + 1 = 7 + 8 * t by omega, pow_add, pow_mul]; norm_num
    have h2 : 2 ^ (r + 1) = 16 * 16 ^ t := by
      rw [ht, show 4 * t + 3 + 1 = 4 + 4 * t by omega, pow_add, pow_mul]; norm_num
    have hA2 : A % 2 = 1 := by
      rw [h1, h2] at hsum; omega
    have hA3 : A % 3 = 2 := by
      rw [h1, h2] at hsum
      have p1 : (256 : ℕ) ^ t % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      have p2 : (16 : ℕ) ^ t % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    have hA5 : A % 5 = 3 := by
      rw [h1, h2] at hsum
      have p1 : (256 : ℕ) ^ t % 5 = 1 := by rw [Nat.pow_mod]; norm_num
      have p2 : (16 : ℕ) ^ t % 5 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    obtain ⟨q, hq, hqA, hq3⟩ := exists_prime_mod3 A hA3
    have hq2 : q ≠ 2 := by rintro rfl; omega
    have hq5 : q ≠ 5 := by rintro rfl; omega
    exact hnoMod2 hq hq2 hq5 (hqA.trans hAdiv) hq3

private theorem dvd_two_pow_add_one_of_zmod {m q : ℕ}
    (hz : ((2 : ZMod q) ^ m + 1) = 0) : q ∣ 2 ^ m + 1 := by
  apply (ZMod.natCast_eq_zero_iff (2 ^ m + 1) q).mp
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hz

private theorem kill_binary_div_mod3 {a e d q : ℕ} {S : Finset ℕ}
    (ha4 : a % 4 = 2) (he : Odd e) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hbal : (2 ^ a + 1) * (1 + 5 ^ e) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p))
    (hdOdd : d % 2 = 1) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq3 : q % 3 = 2)
    (hz : ((2 : ZMod q) ^ (2 * d) + 1) = 0) : ¬ d ∣ a := by
  intro hd
  obtain ⟨_, hbin, _, _, _, _, _, hocc⟩ := facts hS (hK5 e) hbal
  have h3 : 3 ∣ 1 + 5 ^ e := (by decide : (3 : ℕ) ∣ 1 + 5).trans
    (by simpa only [one_pow] using he.nat_add_dvd_pow_add_pow 1 5)
  have hpow : 2 ^ (2 * d) + 1 ∣ 2 ^ a + 1 := by
    have h := one_add_pow_dvd_of_odd_mul (z := 2) (mod_of_dvd_two_mod_four hd hdOdd ha4)
    simpa only [add_comm 1] using h
  have hqS := hbin q hq hq2 (by simpa using hq5) ((dvd_two_pow_add_one_of_zmod hz).trans hpow)
  exact hocc 3 Nat.prime_three (by decide) (by decide) h3 q hqS (by omega)

/-- Eleven small divisors of a with residue 1 or 3 mod 8 are also excluded. -/
theorem excluded_binary_divisors {a e : ℕ} {S : Finset ℕ}
    (ha4 : a % 4 = 2) (he : Odd e) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hbal : (2 ^ a + 1) * (1 + 5 ^ e) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p)) :
    ∀ d ∈ ({9, 17, 19, 41, 43, 59, 67, 73, 97, 107, 139} : Finset ℕ), ¬ d ∣ a := by
  intro d hdmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdmem
  rcases hdmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro hd
    obtain ⟨hchild, hbin, _, _, _, _, _, hocc⟩ := facts hS (hK5 e) hbal
    have h3 : 3 ∣ 1 + 5 ^ e := (by decide : (3 : ℕ) ∣ 1 + 5).trans
      (by simpa only [one_pow] using he.nat_add_dvd_pow_add_pow 1 5)
    have hpow : 2 ^ 18 + 1 ∣ 2 ^ a + 1 := by
      have h := one_add_pow_dvd_of_odd_mul (z := 2) (mod_of_dvd_two_mod_four hd (by decide) ha4)
      simpa only [add_comm 1] using h
    have h109 : 109 ∈ S := hbin 109 (by norm_num) (by decide) (by decide)
      ((by decide : 109 ∣ 2 ^ 18 + 1).trans hpow)
    have h11 : 11 ∈ S := hchild 11 (by norm_num) (by decide) (by decide) 109 h109 (by decide)
    exact hocc 3 Nat.prime_three (by decide) (by decide) h3 11 h11 (by decide)
  · exact kill_binary_div_mod3 ha4 he hS hbal (by decide) (by norm_num : Nat.Prime 137)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · intro hd
    obtain ⟨_, hbin, _, hdisj, _, _, _, _⟩ := facts hS (hK5 e) hbal
    have hpow : 2 ^ 38 + 1 ∣ 2 ^ a + 1 := by
      have h := one_add_pow_dvd_of_odd_mul (z := 2) (mod_of_dvd_two_mod_four hd (by decide) ha4)
      simpa only [add_comm 1] using h
    have h229 : 229 ∣ 2 ^ a + 1 := (dvd_two_pow_add_one_of_zmod (q := 229) (m := 38) (by reduce_mod_char)).trans hpow
    have h457 : 457 ∈ S := hbin 457 (by norm_num) (by decide) (by decide)
      ((dvd_two_pow_add_one_of_zmod (q := 457) (m := 38) (by reduce_mod_char)).trans hpow)
    exact hdisj 229 (by norm_num) (by decide) (by decide) h229 457 h457 (by decide)
  · exact kill_binary_div_mod3 ha4 he hS hbal (by decide) (by norm_num : Nat.Prime 10169)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact kill_binary_div_mod3 ha4 he hS hbal (by decide) (by norm_num : Nat.Prime 173)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact kill_binary_div_mod3 ha4 he hS hbal (by decide) (by norm_num : Nat.Prime 1181)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact kill_binary_div_mod3 ha4 he hS hbal (by decide) (by norm_num : Nat.Prime 269)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact kill_binary_div_mod3 ha4 he hS hbal (by decide) (by norm_num : Nat.Prime 293)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact kill_binary_div_mod3 ha4 he hS hbal (by decide) (by norm_num : Nat.Prime 389)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact kill_binary_div_mod3 ha4 he hS hbal (by decide) (by norm_num : Nat.Prime 857)
      (by decide) (by decide) (by decide) (by reduce_mod_char)
  · exact kill_binary_div_mod3 ha4 he hS hbal (by decide) (by norm_num : Nat.Prime 557)
      (by decide) (by decide) (by decide) (by reduce_mod_char)

-- Section 2. Decoupling the five-core closure T from the complementary binary support U.

private theorem primeProduct_pos {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hs p hp).pos

private theorem product_le_successors (S : Finset ℕ) :
    (∏ p ∈ S, p) ≤ ∏ p ∈ S, (p + 1) :=
  Finset.prod_le_prod' fun p _ => Nat.le_succ p

private theorem coprime_primeProduct {q : ℕ} {S : Finset ℕ} (hq : q.Prime)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≠ q) : Nat.Coprime q (∏ p ∈ S, p) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  exact (hq.coprime_iff_not_dvd.mpr fun d =>
    (hs p hp).2 ((Nat.prime_dvd_prime_iff_eq hq (hs p hp).1).mp d).symm)

private theorem power_dvd_successors {q : ℕ} {S : Finset ℕ}
    (hd : ∀ p ∈ S, q ∣ p + 1) : q ^ S.card ∣ ∏ p ∈ S, (p + 1) := by
  simpa using (Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => q) (fun p => p + 1) hd)

private theorem ratio_bounds {a e j v h : ℕ} {T U : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hU : ∀ p ∈ U, p.Prime) (three : 3 ∈ T)
    (he : e = v + h)
    (left : (1 + 5 ^ e) * (∏ p ∈ T, (p + 1)) = 2 ^ j * 5 ^ v * (∏ p ∈ T, p))
    (right : (2 ^ a + 1) * 2 ^ j * (∏ p ∈ U, (p + 1)) = 2 ^ (a + 1) * 5 ^ h * (∏ p ∈ U, p)) :
    4 * 5 ^ h < 3 * 2 ^ j ∧ 2 ^ j < 2 * 5 ^ h := by
  have hTP := primeProduct_pos hT
  have hUP := primeProduct_pos hU
  have hfour : 4 * (∏ p ∈ T, p) ≤ 3 * (∏ p ∈ T, (p + 1)) := by
    have hp := Finset.mul_prod_erase T (fun p : ℕ => p) three
    have hs := Finset.mul_prod_erase T (fun p : ℕ => p + 1) three
    rw [← hp, ← hs]
    have hle := product_le_successors (T.erase 3)
    omega
  have hsu : 0 < ∏ p ∈ T, (p + 1) := lt_of_lt_of_le hTP (product_le_successors T)
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := 5 ^ v * (∏ p ∈ T, p))
    calc
      4 * 5 ^ h * (5 ^ v * (∏ p ∈ T, p)) = 5 ^ e * (4 * (∏ p ∈ T, p)) := by rw [he, pow_add]; ring
      _ ≤ 5 ^ e * (3 * (∏ p ∈ T, (p + 1))) := Nat.mul_le_mul_left _ hfour
      _ < 3 * ((1 + 5 ^ e) * (∏ p ∈ T, (p + 1))) := by nlinarith
      _ = 3 * 2 ^ j * (5 ^ v * (∏ p ∈ T, p)) := by rw [left]; ring
  · apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ a * (∏ p ∈ U, p))
    calc
      2 ^ j * (2 ^ a * (∏ p ∈ U, p)) = 2 ^ a * (2 ^ j * (∏ p ∈ U, p)) := by ring
      _ < (2 ^ a + 1) * (2 ^ j * (∏ p ∈ U, p)) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by positivity) hUP)
      _ ≤ (2 ^ a + 1) * 2 ^ j * (∏ p ∈ U, (p + 1)) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (product_le_successors U)
      _ = (2 * 5 ^ h) * (2 ^ a * (∏ p ∈ U, p)) := by rw [right, pow_succ]; ring

private theorem two_adic_five_part {e j v : ℕ} {T : Finset ℕ}
    (oddExp : Odd e) (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (balance : (1 + 5 ^ e) * (∏ p ∈ T, (p + 1)) = 2 ^ j * 5 ^ v * (∏ p ∈ T, p)) :
    1 + ∑ p ∈ T, (p + 1).factorization 2 = j := by
  have hP0 : (∏ p ∈ T, p) ≠ 0 := (primeProduct_pos fun p hp => (prime p hp).1).ne'
  have hS0 : (∏ p ∈ T, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _
  have hseed1 : (1 + 5 ^ e).factorization 2 = 1 := by
    obtain ⟨m, rfl⟩ := oddExp
    have hpow : (5 : ℕ) ^ (2 * m + 1) % 8 = 5 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have h2 : 2 ∣ 1 + 5 ^ (2 * m + 1) := by omega
    have h4 : ¬ 2 ^ 2 ∣ 1 + 5 ^ (2 * m + 1) := by omega
    have hge := Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by positivity) h2
    have hlt : (1 + 5 ^ (2 * m + 1)).factorization 2 < 2 := by
      by_contra! hle
      exact h4 ((pow_dvd_pow 2 hle).trans (Nat.ordProj_dvd _ 2))
    omega
  have hcop : Nat.Coprime 2 (∏ p ∈ T, p) := coprime_primeProduct Nat.prime_two prime
  have hnot2P : ¬ 2 ∣ ∏ p ∈ T, p := Nat.prime_two.coprime_iff_not_dvd.mp hcop
  have hnot25 : ¬ 2 ∣ 5 ^ v := fun hd =>
    (by decide : ¬ 2 ∣ 5) (Nat.prime_two.dvd_of_dvd_pow hd)
  have h := congrArg (fun m : ℕ => m.factorization 2) balance
  rw [Nat.factorization_mul (by positivity) hS0, Nat.factorization_mul (by positivity) hP0,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply, hseed1, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hnot25, Nat.factorization_eq_zero_of_not_dvd hnot2P,
    Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _)] at h
  omega

private theorem cancel_five_part {a e : ℕ} {S T : Finset ℕ} (sub : T ⊆ S)
    (oddExp : Odd e) (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (three : 3 ∈ T)
    (support : ∀ p ∈ S, p ∣ (1 + 5 ^ e) * (∏ q ∈ T, (q + 1)) ↔ p ∈ T)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p)) :
    ∃ j v h : ℕ, e = v + h ∧ T.card + 2 ≤ j ∧
      (1 + 5 ^ e) * (∏ p ∈ T, (p + 1)) = 2 ^ j * 5 ^ v * (∏ p ∈ T, p) ∧
      (2 ^ a + 1) * 2 ^ j * (∏ p ∈ S \ T, (p + 1)) =
        2 ^ (a + 1) * 5 ^ h * (∏ p ∈ S \ T, p) := by
  let U := S \ T
  let L := (1 + 5 ^ e) * (∏ p ∈ T, (p + 1))
  let P := ∏ p ∈ T, p
  have hP : 0 < P := primeProduct_pos fun p hp => (prime p (sub hp)).1
  have hL : 0 < L := Nat.mul_pos (by positivity) (hP.trans_le (product_le_successors T))
  have pSplit : (∏ p ∈ U, p) * P = ∏ p ∈ S, p := Finset.prod_sdiff (f := fun p : ℕ => p) sub
  have sSplit : (∏ p ∈ U, (p + 1)) * (∏ p ∈ T, (p + 1)) = ∏ p ∈ S, (p + 1) :=
    Finset.prod_sdiff (f := fun p : ℕ => p + 1) sub
  have pDiv : P ∣ L := Finset.prod_primes_dvd L (fun p hp => (prime p (sub hp)).1.prime)
    fun p hp => (support p (sub hp)).mpr hp
  have cop : Nat.Coprime L (∏ p ∈ U, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hp
    exact ((prime p hs).1.coprime_iff_not_dvd.mpr fun hd => ht ((support p hs).mp hd)).symm
  have whole : L * ((2 ^ a + 1) * (∏ p ∈ U, (p + 1))) =
      (2 ^ (a + 1) * 5 ^ e * P) * (∏ p ∈ U, p) := by
    dsimp only [L]
    rw [← pSplit, ← sSplit] at balance
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using balance
  obtain ⟨b, hb⟩ := pDiv
  have hbpos : 0 < b := Nat.pos_of_ne_zero fun hz => hL.ne' (by simpa [hz] using hb)
  have bDiv : b ∣ 2 ^ (a + 1) * 5 ^ e := by
    apply Nat.dvd_of_mul_dvd_mul_left hP
    rw [← hb, Nat.mul_comm P]
    apply cop.dvd_of_dvd_mul_left
    exact Dvd.intro _ (whole.trans (Nat.mul_comm _ _))
  obtain ⟨j, v, hshape⟩ := two_pow_mul_pow_of_odd_primes_eq (z := 5) hbpos.ne' (fun q hq hq2 hit => by
    rcases hq.dvd_mul.mp (hit.trans bDiv) with ht | hf
    · exact False.elim (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow ht)))
    · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow hf))
  have hv : v ≤ e := by
    apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (5 : ℕ))).mp
    have cop52 : Nat.Coprime (5 ^ v) (2 ^ (a + 1)) :=
      ((by decide : Nat.Coprime 5 2).pow_left v).pow_right _
    exact cop52.dvd_of_dvd_mul_left ((dvd_mul_left (5 ^ v) (2 ^ j)).trans (hshape ▸ bDiv))
  let h := e - v
  have he : e = v + h := by dsimp [h]; omega
  have left : L = 2 ^ j * 5 ^ v * P := by rw [hb, hshape]; ac_rfl
  have h2sum := two_adic_five_part oddExp (fun p hp => prime p (sub hp)) left
  have h3val : (3 + 1).factorization 2 = 2 := by
    have : (3 + 1 : ℕ) = 2 ^ 2 := by decide
    rw [this, Nat.factorization_pow_self Nat.prime_two]
  have hcard : T.card + 2 ≤ j := by
    have hsplit := Finset.add_sum_erase T (fun p => (p + 1).factorization 2) three
    have hrest : (T.erase 3).card ≤ ∑ p ∈ T.erase 3, (p + 1).factorization 2 := by
      calc (T.erase 3).card = ∑ _p ∈ T.erase 3, 1 := by simp
        _ ≤ ∑ p ∈ T.erase 3, (p + 1).factorization 2 := Finset.sum_le_sum fun p hp => by
          have hp' := prime p (sub (Finset.mem_of_mem_erase hp))
          exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (Nat.succ_ne_zero _)
            (even_iff_two_dvd.mp ((hp'.1.odd_of_ne_two hp'.2).add_one))
    have hcer := Finset.card_erase_of_mem three
    have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨3, three⟩
    omega
  refine ⟨j, v, h, he, hcard, left, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity : 0 < (5 : ℕ) ^ v) hP)
  rw [left, he, pow_add (5 : ℕ)] at whole
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using whole

theorem binary_five_exponent {a j h : ℕ} {U : Finset ℕ} (primes : ∀ p ∈ U, p.Prime ∧ p % 3 = 1)
    (residue : a % 4 = 2) (noFive : ¬ 5 ∣ a)
    (balance : (2 ^ a + 1) * 2 ^ j * (∏ p ∈ U, (p + 1)) = 2 ^ (a + 1) * 5 ^ h * (∏ p ∈ U, p)) :
    1 + (∏ p ∈ U, (p + 1)).factorization 5 = h := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let k := a / 2
  have hk : a = 2 * k := by dsimp [k]; omega
  have hkOdd : Odd k := Nat.odd_iff.mpr (by dsimp [k]; omega)
  have unk : ¬ 5 ∣ k := fun hd => noFive (hk ▸ dvd_mul_of_dvd_right hd _)
  have seed : (2 ^ a + 1).factorization 5 = 1 := by
    have lift := padicValNat.pow_add_pow (p := 5) (x := 4) (y := 1) (by decide : Odd 5)
      (by decide) (by decide) hkOdd
    rw [one_pow, padicValNat.eq_zero_of_not_dvd unk, add_zero] at lift
    rw [Nat.factorization_def _ (by decide : Nat.Prime 5), hk, pow_mul]
    simpa using lift
  have copU : Nat.Coprime 5 (∏ p ∈ U, p) := by
    apply coprime_primeProduct (by decide)
    intro p hp
    have := (primes p hp).2
    exact ⟨(primes p hp).1, by omega⟩
  have oddU := primeProduct_pos (fun p hp => (primes p hp).1)
  have shifted := oddU.trans_le (product_le_successors U)
  have notInU := Nat.prime_five.coprime_iff_not_dvd.mp copU
  have two (i : ℕ) : ((2 : ℕ) ^ i).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
    (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow hd)
  have eqn := congrArg (fun m : ℕ => m.factorization 5) balance
  rw [Nat.factorization_mul (by positivity) shifted.ne', Nat.factorization_mul (by positivity) oddU.ne',
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
    seed, two, two, Nat.factorization_eq_zero_of_not_dvd notInU, Nat.prime_five.factorization_pow,
    Finsupp.single_eq_same] at eqn
  omega

theorem five_supplier_count {a j h : ℕ} {U : Finset ℕ} (primes : ∀ p ∈ U, p.Prime ∧ p % 3 = 1)
    (residue : a % 4 = 2)
    (balance : (2 ^ a + 1) * 2 ^ j * (∏ p ∈ U, (p + 1)) = 2 ^ (a + 1) * 5 ^ h * (∏ p ∈ U, p)) :
    (U.filter (fun p => 5 ∣ p + 1)).card + 1 ≤ h := by
  let V := U.filter fun p => 5 ∣ p + 1
  have hV : V ⊆ U := Finset.filter_subset _ _
  have hd : 5 ^ V.card ∣ ∏ p ∈ U, (p + 1) :=
    (power_dvd_successors (fun _ hp => (Finset.mem_filter.mp hp).2)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p + 1) hV)
  have seed := five_dvd_two_pow_add_one residue
  have whole : 5 ^ (V.card + 1) ∣ 2 ^ (a + 1) * 5 ^ h * (∏ p ∈ U, p) := by
    rw [← balance, pow_succ]
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (mul_dvd_mul hd seed).mul_left (2 ^ j)
  have copU : Nat.Coprime 5 (∏ p ∈ U, p) := by
    apply coprime_primeProduct (by decide)
    intro p hp
    have := (primes p hp).2
    exact ⟨(primes p hp).1, by omega⟩
  have cop2 : Nat.Coprime 5 (2 ^ (a + 1)) := (by decide : Nat.Coprime 5 2).pow_right _
  apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (5 : ℕ))).mp
  apply ((cop2.mul_right copU).pow_left _).dvd_of_dvd_mul_left
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using whole

private theorem split_balance {a e : ℕ} {S : Finset ℕ} (oddExp : Odd e)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (five : 5 ∉ S)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p)) :
    ∃ (T U : Finset ℕ) (j v h : ℕ), S = T ∪ U ∧
      (∀ q : ℕ, q ∈ T ↔ q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ (1 + 5 ^ e) * (∏ p ∈ T, (p + 1))) ∧
      (∀ p ∈ T, p = 3 ∨ p % 3 = 1) ∧ e = v + h ∧
      (1 + 5 ^ e) * (∏ p ∈ T, (p + 1)) = 2 ^ j * 5 ^ v * (∏ p ∈ T, p) ∧
      T.card + 2 ≤ j ∧ 4 * 5 ^ h < 3 * 2 ^ j ∧ 2 ^ j < 2 * 5 ^ h ∧
      (∀ p ∈ U, p.Prime ∧ p % 3 = 1) ∧
      (2 ^ a + 1) * 2 ^ j * (∏ p ∈ U, (p + 1)) = 2 ^ (a + 1) * 5 ^ h * (∏ p ∈ U, p) := by
  classical
  obtain ⟨child, _, _, _, _, _, fiveSeed, occupied⟩ := facts prime (hK5 e) balance
  have seed3 : 3 ∣ 1 + 5 ^ e := (by decide : (3 : ℕ) ∣ 1 + 5).trans
    (by simpa only [one_pow] using oddExp.nat_add_dvd_pow_add_pow 1 5)
  have closed3 := occupied 3 Nat.prime_three (by decide) (by decide) seed3
  have res (p : ℕ) (hp : p ∈ S) : p = 3 ∨ p % 3 = 1 := by
    by_cases hd : 3 ∣ p
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime p hp).1).mp hd).symm
    · have hn := closed3 p hp
      omega
  let edge (p q : ℕ) := q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ p + 1
  have reach_mem {p : ℕ} (path : Relation.TransGen edge (5 ^ e) p) : p ∈ S := by
    induction path with
    | @single q hit =>
      obtain ⟨qp, q2, q5, hd⟩ := hit
      exact fiveSeed q qp q2 (by simpa using q5) (by simpa [add_comm] using hd)
    | @tail p q _ hit ih =>
      obtain ⟨qp, q2, q5, hd⟩ := hit
      exact child q qp q2 (by simpa using q5) p ih hd
  let T := S.filter (Relation.TransGen edge (5 ^ e))
  let U := S \ T
  have sub : T ⊆ S := Finset.filter_subset _ _
  have mem (p : ℕ) : p ∈ T ↔ Relation.TransGen edge (5 ^ e) p :=
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨reach_mem h, h⟩⟩
  have closure (q : ℕ) :
      q ∈ T ↔ q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ (1 + 5 ^ e) * (∏ p ∈ T, (p + 1)) := by
    constructor
    · intro hq
      cases (mem q).mp hq with
      | single hit =>
        obtain ⟨qp, q2, q5, hd⟩ := hit
        exact ⟨qp, q2, q5, dvd_mul_of_dvd_left (by simpa [add_comm] using hd : q ∣ 1 + 5 ^ e) _⟩
      | @tail p _ path hit =>
        obtain ⟨qp, q2, q5, hd⟩ := hit
        have divisor := hd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) ((mem p).mpr path))
        exact ⟨qp, q2, q5, dvd_mul_of_dvd_right divisor _⟩
    · rintro ⟨qp, q2, q5, hit⟩
      apply (mem q).mpr
      rcases qp.dvd_mul.mp hit with root | successor
      · exact Relation.TransGen.single ⟨qp, q2, q5, by simpa [add_comm] using root⟩
      · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp successor
        exact ((mem p).mp hp).tail ⟨qp, q2, q5, hd⟩
  have three : 3 ∈ T := (closure 3).mpr
    ⟨Nat.prime_three, by decide, by decide, dvd_mul_of_dvd_left seed3 _⟩
  have support (p : ℕ) (hp : p ∈ S) : p ∣ (1 + 5 ^ e) * (∏ q ∈ T, (q + 1)) ↔ p ∈ T := by
    have spec := prime p hp
    exact ⟨fun hd => (closure p).mpr ⟨spec.1, spec.2, fun eq => five (eq ▸ hp), hd⟩,
      fun ht => ((closure p).mp ht).2.2.2⟩
  obtain ⟨j, v, h, he, hcard, left, right⟩ := cancel_five_part sub oddExp prime three support balance
  have hU (p : ℕ) (hp : p ∈ U) : p.Prime ∧ p % 3 = 1 := by
    obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hp
    exact ⟨(prime p hs).1, (res p hs).resolve_left (fun eq => ht (eq ▸ three))⟩
  obtain ⟨lower, upper⟩ := ratio_bounds (fun p hp => (prime p (sub hp)).1)
    (fun p hp => (hU p hp).1) three he left right
  exact ⟨T, U, j, v, h, (Finset.union_sdiff_of_subset sub).symm,
    closure, fun p hp => res p (sub hp), he, left, hcard, lower, upper, hU, right⟩

-- Section 3. Sharp lower bound 7 <= h for prime-power exponents e = p^k (p >= 853, p = 1 mod 6).

private theorem large_five_root {e p : ℕ} {T : Finset ℕ}
    (hp : p.Prime) (hp853 : 853 ≤ p) (hp6 : p % 6 = 1) (hpe : p ∣ e) (oddExp : Odd e)
    (closure : ∀ q : ℕ, q ∈ T ↔ q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ (1 + 5 ^ e) * (∏ r ∈ T, (r + 1)))
    (residues : ∀ r ∈ T, r = 3 ∨ r % 3 = 1) :
    ∃ q ∈ T, 5119 ≤ q := by
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  have h5p6 : (5 : ℕ) ^ p % 6 = 5 := by
    obtain ⟨m, hm⟩ : ∃ m, p = 6 * m + 1 := ⟨p / 6, by omega⟩
    rw [hm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h5p18 : (5 : ℕ) ^ p % 18 = 5 := by
    obtain ⟨m, hm⟩ : ∃ m, p = 6 * m + 1 := ⟨p / 6, by omega⟩
    rw [hm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h5p8 : (5 : ℕ) ^ p % 8 = 5 := by
    obtain ⟨m, hm⟩ := hpOdd
    rw [hm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h6div : 6 ∣ 1 + 5 ^ p := by omega
  let c := (1 + 5 ^ p) / 6
  have hc_mul : 6 * c = 1 + 5 ^ p := Nat.mul_div_cancel' h6div
  have hc_gt1 : 1 < c := by
    have hbig : 12 < 1 + 5 ^ p := by
      have : 5 ^ 2 ≤ 5 ^ p := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega)
      omega
    omega
  obtain ⟨q, hq, hqc⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by omega)
  have hq_div_p : q ∣ 1 + 5 ^ p := hqc.trans ⟨6, by linarith⟩
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have hq3 : q ≠ 3 := by rintro rfl; omega
  have hq5 : q ≠ 5 := by
    rintro rfl
    exact (by decide : ¬ 5 ∣ 1) ((Nat.dvd_add_left (dvd_pow_self 5 (by omega))).mp hq_div_p)
  have hlift : 1 + 5 ^ p ∣ 1 + 5 ^ e :=
    one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd hpe (Nat.odd_iff.mp oddExp))
  have hqT : q ∈ T := (closure q).mpr ⟨hq, hq2, hq5, dvd_mul_of_dvd_left (hq_div_p.trans hlift) _⟩
  have hqmod3 : q % 3 = 1 := (residues q hqT).resolve_left hq3
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have h6q : 6 ∣ q - 1 := by omega
  let _ : Fact q.Prime := ⟨hq⟩
  have hz : (1 : ZMod q) + (5 : ZMod q) ^ p = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (1 + 5 ^ p) q).mpr hq_div_p
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h
  have hneg : (-(5 : ZMod q)) ^ p = 1 := by
    rw [hpOdd.neg_pow]
    linear_combination -hz
  have hne1 : (-(5 : ZMod q)) ≠ 1 := by
    intro eq
    have hsix : (6 : ZMod q) = 0 := by linear_combination -eq
    have hd : q ∣ 2 * 3 := (ZMod.natCast_eq_zero_iff 6 q).mp hsix
    rcases hq.dvd_mul.mp hd with h | h
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)
  have hnz : (-(5 : ZMod q)) ≠ 0 := by
    intro h
    have z : (5 : ZMod q) = 0 := neg_eq_zero.mp h
    exact hq5 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp
      ((ZMod.natCast_eq_zero_iff 5 q).mp z))
  have hord := orderOf_dvd_of_pow_eq_one hneg
  have hpq : p ∣ q - 1 := by
    rcases (Nat.dvd_prime hp).mp hord with one | full
    · exact False.elim (hne1 (orderOf_eq_one_iff.mp one))
    · rw [← full]
      exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnz)
  have hcop6p : Nat.Coprime 6 p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 6) hd
      omega
  have h6pq : 6 * p ∣ q - 1 := hcop6p.mul_dvd_of_dvd_of_dvd h6q hpq
  have hle : 6 * p ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) h6pq
  exact ⟨q, hqT, by omega⟩

private theorem ratio_at_least_one {p : ℕ} (hp : 0 < p) : 1 ≤ ((p : ℚ) + 1) / p := by
  have hp' : 0 < (p : ℚ) := by exact_mod_cast hp
  exact (le_div_iff₀ hp').mpr (by linarith)

private theorem ratio_antitone {m p : ℕ} (hm : 0 < m) (hmp : m ≤ p) :
    ((p : ℚ) + 1) / p ≤ ((m : ℚ) + 1) / m := by
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  have hp' : 0 < (p : ℚ) := by exact_mod_cast hm.trans_le hmp
  have hmp' : (m : ℚ) ≤ p := by exact_mod_cast hmp
  apply (div_le_div_iff₀ hp' hm').mpr
  linarith

private theorem ratio_product_bound {T : Finset ℕ} {b k : ℕ} (hb : 0 < b)
    (hc : T.card ≤ k) (floor : ∀ p ∈ T, b ≤ p) :
    (∏ p ∈ T, ((p : ℚ) + 1) / p) ≤ (((b : ℚ) + 1) / b) ^ k := by
  calc
    _ ≤ ∏ _p ∈ T, ((b : ℚ) + 1) / b := Finset.prod_le_prod
      (fun p hp => zero_le_one.trans (ratio_at_least_one (hb.trans_le (floor p hp))))
      (fun p hp => ratio_antitone hb (floor p hp))
    _ = _ ^ T.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ (ratio_at_least_one hb) hc

private theorem five_ratio {e j v h : ℕ} {T : Finset ℕ} (primes : ∀ p ∈ T, p.Prime)
    (exponent : e = v + h)
    (balance : (1 + 5 ^ e) * (∏ p ∈ T, (p + 1)) = 2 ^ j * 5 ^ v * (∏ p ∈ T, p)) :
    (((5 : ℚ) ^ e + 1) / 5 ^ e) * (∏ p ∈ T, ((p : ℚ) + 1) / p) = (2 : ℚ) ^ j / 5 ^ h := by
  have hp := primeProduct_pos primes
  have hp' : ((∏ p ∈ T, p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have prod_eq : (∏ p ∈ T, ((p : ℚ) + 1) / p) =
      ((∏ p ∈ T, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ) := by
    simp [Finset.prod_div_distrib]
  have eqn : (1 + (5 : ℚ) ^ e) * ((∏ p ∈ T, (p + 1) : ℕ) : ℚ) =
      2 ^ j * 5 ^ v * ((∏ p ∈ T, p : ℕ) : ℚ) := by
    exact_mod_cast balance
  rw [prod_eq]
  field_simp
  rw [exponent, pow_add] at eqn ⊢
  linear_combination (5 : ℚ) ^ h * eqn

private theorem sieve_37 : ∀ x : Fin 37, x.val.Prime → x.val % 3 = 1 →
    x.val ≠ 7 → x.val ≠ 13 → x.val ≠ 19 → x.val ≠ 31 → False := by
  decide

private theorem sieve_31 : ∀ x : Fin 31, x.val.Prime → x.val % 3 = 1 →
    x.val ≠ 7 → x.val ≠ 13 → x.val ≠ 19 → False := by
  decide

private theorem sieve_61 : ∀ x : Fin 61, x.val.Prime → x.val % 3 = 1 →
    x.val ≠ 7 → x.val ≠ 13 → x.val ≠ 19 → x.val ≠ 31 → x.val ≠ 37 → x.val ≠ 43 → False := by
  intro ⟨x, hx⟩ hp hm3 h7 h13 h19 h31 h37 h43
  have hmid : ∀ y : Fin 61, 37 ≤ y.val → y.val.Prime → y.val % 3 = 1 →
      y.val ≠ 37 → y.val ≠ 43 → False := by
    decide
  by_cases hlt : x < 37
  · exact sieve_37 ⟨x, hlt⟩ hp hm3 h7 h13 h19 h31
  · exact hmid ⟨x, hx⟩ (Nat.le_of_not_lt hlt) hp hm3 h37 h43

/-- In the prime-power case e = p^k (p >= 853, p = 1 mod 6), the residual five-exponent
satisfies 7 <= h. -/
theorem residual_ge_seven {e p k j v h : ℕ} {T : Finset ℕ}
    (hp : p.Prime) (hp853 : 853 ≤ p) (hp6 : p % 6 = 1) (hk : 0 < k) (hpk : p ^ k = e)
    (closure : ∀ q : ℕ, q ∈ T ↔ q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ (1 + 5 ^ e) * (∏ r ∈ T, (r + 1)))
    (residues : ∀ r ∈ T, r = 3 ∨ r % 3 = 1) (exponent : e = v + h)
    (balance : (1 + 5 ^ e) * (∏ r ∈ T, (r + 1)) = 2 ^ j * 5 ^ v * (∏ r ∈ T, r))
    (cost : T.card + 2 ≤ j) (lower : 4 * 5 ^ h < 3 * 2 ^ j) (upper : 2 ^ j < 2 * 5 ^ h) :
    7 ≤ h := by
  classical
  have oddExp : Odd e := hpk ▸ (Nat.odd_iff.mpr (by omega : p % 2 = 1)).pow
  have hpe : p ∣ e := hpk ▸ dvd_pow_self p hk.ne'
  have he853 : 853 ≤ e := by
    have : p ≤ p ^ k := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hk
    omega
  obtain ⟨q₀, hq₀T, hq₀big⟩ := large_five_root hp hp853 hp6 hpe oddExp closure residues
  have seed3 : 3 ∣ 1 + 5 ^ e := (by decide : (3 : ℕ) ∣ 1 + 5).trans
    (by simpa only [one_pow] using oddExp.nat_add_dvd_pow_add_pow 1 5)
  have three : 3 ∈ T := (closure 3).mpr
    ⟨Nat.prime_three, by decide, by decide, dvd_mul_of_dvd_left seed3 _⟩
  have hq₀3 : q₀ ≠ 3 := by omega
  have hj4 : 4 ≤ j := by
    have hsub : ({3, q₀} : Finset ℕ) ⊆ T :=
      Finset.insert_subset three (Finset.singleton_subset_iff.mpr hq₀T)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hq₀3.symm] at hcard
    omega
  by_contra! hsix
  have hj15 : j < 15 := by
    by_contra! hj
    have lo := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj
    have hi := Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) (show h ≤ 6 by omega)
    norm_num at lo hi
    omega
  have table : ∀ x : Fin 7, ∀ y : Fin 15, 4 ≤ y.val →
      4 * 5 ^ x.val < 3 * 2 ^ y.val → 2 ^ y.val < 2 * 5 ^ x.val → x.val = 4 ∧ y.val = 10 := by
    decide +kernel
  obtain ⟨rfl, rfl⟩ := table ⟨h, hsix⟩ ⟨j, hj15⟩ hj4 lower upper
  have tprime (r : ℕ) (hr : r ∈ T) := (closure r).mp hr
  let weight (r : ℕ) : ℚ := ((r : ℚ) + 1) / r
  have wt : weight (5 ^ e) * (∏ r ∈ T, weight r) = (2 : ℚ) ^ 10 / 5 ^ 4 := by
    simpa [weight] using five_ratio (fun r hr => (tprime r hr).1) exponent balance
  have wtNonneg : 0 ≤ ∏ r ∈ T, weight r :=
    Finset.prod_nonneg fun r hr => zero_le_one.trans (ratio_at_least_one (tprime r hr).1.pos)
  have seedOne : 1 ≤ weight (5 ^ e) := ratio_at_least_one (by positivity)
  have seedCap : weight (5 ^ e) ≤ weight 15625 :=
    ratio_antitone (by decide) (Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) (by omega : 6 ≤ e))
  have no13 : 13 ∉ T := by
    intro hit
    have hit7 : 7 ∣ ∏ r ∈ T, (r + 1) :=
      (by decide : (7 : ℕ) ∣ 13 + 1).trans (Finset.dvd_prod_of_mem (fun r : ℕ => r + 1) hit)
    have seven : 7 ∈ T := (closure 7).mpr
      ⟨by decide, by decide, by decide, dvd_mul_of_dvd_right hit7 _⟩
    have sub : ({3, 7, 13} : Finset ℕ) ⊆ T := Finset.insert_subset three
      (Finset.insert_subset seven (Finset.singleton_subset_iff.mpr hit))
    have leT : (∏ r ∈ ({3, 7, 13} : Finset ℕ), weight r) ≤ ∏ r ∈ T, weight r :=
      Finset.prod_le_prod_of_subset_of_one_le sub
        (fun r hr => zero_le_one.trans (ratio_at_least_one (tprime r (sub hr)).1.pos))
        (fun r hr _ => ratio_at_least_one (tprime r hr).1.pos)
    have ord := leT.trans ((le_mul_of_one_le_left wtNonneg seedOne).trans_eq wt)
    norm_num [Finset.prod_insert, weight] at ord
  have no43 : 43 ∉ T := by
    intro hit
    have hit11 : 11 ∣ ∏ r ∈ T, (r + 1) :=
      (by decide : (11 : ℕ) ∣ 43 + 1).trans (Finset.dvd_prod_of_mem (fun r : ℕ => r + 1) hit)
    have h11 : 11 ∈ T := (closure 11).mpr
      ⟨by decide, by decide, by decide, dvd_mul_of_dvd_right hit11 _⟩
    rcases residues 11 h11 with h1 | h1 <;> omega
  have h2sum := two_adic_five_part oddExp (fun r hr => ⟨(tprime r hr).1, (tprime r hr).2.1⟩) balance
  have hval_ge1 : ∀ r ∈ T, 1 ≤ (r + 1).factorization 2 := fun r hr =>
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two (Nat.succ_ne_zero _)
      (even_iff_two_dvd.mp (((tprime r hr).1.odd_of_ne_two (tprime r hr).2.1).add_one))
  have hval3 : (3 + 1).factorization 2 = 2 := by
    rw [show (3 + 1 : ℕ) = 2 ^ 2 by decide, Nat.factorization_pow_self Nat.prime_two]
  have hval7 : (7 + 1).factorization 2 = 3 := by
    rw [show (7 + 1 : ℕ) = 2 ^ 3 by decide, Nat.factorization_pow_self Nat.prime_two]
  have hval19 : (19 + 1).factorization 2 = 2 := by
    have : 19 + 1 = 2 ^ 2 * 5 := by decide
    rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5)]
  have hval31 : (31 + 1).factorization 2 = 5 := by
    rw [show (31 + 1 : ℕ) = 2 ^ 5 by decide, Nat.factorization_pow_self Nat.prime_two]
  let R := (T.erase 3).erase q₀
  have hq₀er : q₀ ∈ T.erase 3 := Finset.mem_erase.mpr ⟨hq₀3, hq₀T⟩
  have hR_sum : ∑ r ∈ R, (r + 1).factorization 2 ≤ 6 := by
    have s1 := Finset.add_sum_erase T (fun r => (r + 1).factorization 2) three
    have s2 := Finset.add_sum_erase (T.erase 3) (fun r => (r + 1).factorization 2) hq₀er
    have hq₀v := hval_ge1 q₀ hq₀T
    dsimp [R]; omega
  have hcard_le_sum : ∀ A : Finset ℕ, A ⊆ T → A.card ≤ ∑ r ∈ A, (r + 1).factorization 2 := by
    intro A hAT
    calc A.card = ∑ _r ∈ A, 1 := by simp
      _ ≤ ∑ r ∈ A, (r + 1).factorization 2 := Finset.sum_le_sum fun r hr => hval_ge1 r (hAT hr)
  have hRT : R ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hT_prod : ∏ r ∈ T, weight r = weight 3 * weight q₀ * ∏ r ∈ R, weight r := by
    rw [← Finset.mul_prod_erase T weight three, ← Finset.mul_prod_erase (T.erase 3) weight hq₀er]
    dsimp [R]; ring
  have hq₀_wt : weight q₀ ≤ weight 5119 := ratio_antitone (by decide) hq₀big
  have h_kill {B : ℚ} (hB : ∏ r ∈ R, weight r ≤ B)
      (hnum : weight 15625 * (weight 3 * weight 5119 * B) < (2 : ℚ) ^ 10 / 5 ^ 4) : False := by
    have hRnn : 0 ≤ ∏ r ∈ R, weight r :=
      Finset.prod_nonneg fun r hr => zero_le_one.trans (ratio_at_least_one (tprime r (hRT hr)).1.pos)
    have h3nn : 0 ≤ weight 3 := by norm_num [weight]
    have h5119nn : 0 ≤ weight 5119 := by norm_num [weight]
    have hstep1 : weight 3 * weight q₀ * (∏ r ∈ R, weight r) ≤ weight 3 * weight 5119 * B := by
      have h1 : weight 3 * weight q₀ ≤ weight 3 * weight 5119 := mul_le_mul_of_nonneg_left hq₀_wt h3nn
      exact mul_le_mul h1 hB hRnn (mul_nonneg h3nn h5119nn)
    have hstep2 : weight (5 ^ e) * (∏ r ∈ T, weight r) ≤
        weight 15625 * (weight 3 * weight 5119 * B) := by
      rw [hT_prod]
      exact mul_le_mul seedCap hstep1
        (mul_nonneg (mul_nonneg h3nn (zero_le_one.trans (ratio_at_least_one (tprime q₀ hq₀T).1.pos))) hRnn)
        (by norm_num [weight])
    exact lt_irrefl _ ((wt ▸ hstep2).trans_lt hnum)
  by_cases h7 : 7 ∈ T
  · have h7R : 7 ∈ R := Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by decide, h7⟩⟩
    let R₁ := R.erase 7
    have hR₁T : R₁ ⊆ T := (Finset.erase_subset _ _).trans hRT
    have hR₁_sum : ∑ r ∈ R₁, (r + 1).factorization 2 ≤ 3 := by
      have s := Finset.add_sum_erase R (fun r => (r + 1).factorization 2) h7R
      dsimp [R₁]; omega
    have no31 : 31 ∉ R₁ := by
      intro h31
      have s := Finset.add_sum_erase R₁ (fun r => (r + 1).factorization 2) h31
      omega
    have hR_prod : ∏ r ∈ R, weight r = weight 7 * ∏ r ∈ R₁, weight r := by
      rw [← Finset.mul_prod_erase R weight h7R]
    by_cases h19 : 19 ∈ R₁
    · let R₂ := R₁.erase 19
      have hR₂T : R₂ ⊆ T := (Finset.erase_subset _ _).trans hR₁T
      have hR₂_sum : ∑ r ∈ R₂, (r + 1).factorization 2 ≤ 1 := by
        have s := Finset.add_sum_erase R₁ (fun r => (r + 1).factorization 2) h19
        dsimp [R₂]; omega
      have hR₂_card : R₂.card ≤ 1 := (hcard_le_sum R₂ hR₂T).trans hR₂_sum
      by_cases h37 : 37 ∈ R₂
      · have h37T : 37 ∈ T := hR₂T h37
        have h19T : 19 ∈ T := hR₁T h19
        have sub : ({3, 7, 19, 37} : Finset ℕ) ⊆ T :=
          Finset.insert_subset three (Finset.insert_subset h7
            (Finset.insert_subset h19T (Finset.singleton_subset_iff.mpr h37T)))
        have leT : (∏ r ∈ ({3, 7, 19, 37} : Finset ℕ), weight r) ≤ ∏ r ∈ T, weight r :=
          Finset.prod_le_prod_of_subset_of_one_le sub
            (fun r hr => zero_le_one.trans (ratio_at_least_one (tprime r (sub hr)).1.pos))
            (fun r hr _ => ratio_at_least_one (tprime r hr).1.pos)
        have ord := leT.trans ((le_mul_of_one_le_left wtNonneg seedOne).trans_eq wt)
        norm_num [Finset.prod_insert, weight] at ord
      · have floor61 : ∀ r ∈ R₂, 61 ≤ r := by
          intro r hr
          have hrT := hR₂T hr
          have hrR₁ : r ∈ R₁ := Finset.mem_of_mem_erase hr
          have hrR : r ∈ R := Finset.mem_of_mem_erase hrR₁
          have hr3 : r ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hrR)).1
          have hr7 : r ≠ 7 := (Finset.mem_erase.mp hrR₁).1
          have hr13 : r ≠ 13 := fun eq => no13 (eq ▸ hrT)
          have hr19 : r ≠ 19 := (Finset.mem_erase.mp hr).1
          have hr31 : r ≠ 31 := fun eq => no31 (eq ▸ hrR₁)
          have hr37 : r ≠ 37 := fun eq => h37 (eq ▸ hr)
          have hr43 : r ≠ 43 := fun eq => no43 (eq ▸ hrT)
          have hp' := (tprime r hrT).1
          have hm3 := (residues r hrT).resolve_left hr3
          by_contra! hlt
          exact sieve_61 ⟨r, hlt⟩ hp' hm3 hr7 hr13 hr19 hr31 hr37 hr43
        have hR₂_wt := ratio_product_bound (by decide : 0 < 61) hR₂_card floor61
        have hR_wt : ∏ r ∈ R, weight r ≤ weight 7 * (weight 19 * weight 61 ^ 1) := by
          rw [hR_prod, ← Finset.mul_prod_erase R₁ weight h19]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hR₂_wt (by norm_num [weight])) (by norm_num [weight])
        exact h_kill hR_wt (by norm_num [weight])
    · have no37 : 37 ∉ R₁ := by
        intro h37
        have h37T := hR₁T h37
        have hit19 : 19 ∣ ∏ r ∈ T, (r + 1) :=
          (by decide : (19 : ℕ) ∣ 37 + 1).trans (Finset.dvd_prod_of_mem (fun r : ℕ => r + 1) h37T)
        have h19T : 19 ∈ T := (closure 19).mpr
          ⟨by decide, by decide, by decide, dvd_mul_of_dvd_right hit19 _⟩
        exact h19 (Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by omega,
          Finset.mem_erase.mpr ⟨by decide, h19T⟩⟩⟩)
      have hR₁_card : R₁.card ≤ 3 := (hcard_le_sum R₁ hR₁T).trans hR₁_sum
      have floor61 : ∀ r ∈ R₁, 61 ≤ r := by
        intro r hr
        have hrT := hR₁T hr
        have hrR : r ∈ R := Finset.mem_of_mem_erase hr
        have hr3 : r ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hrR)).1
        have hr7 : r ≠ 7 := (Finset.mem_erase.mp hr).1
        have hr13 : r ≠ 13 := fun eq => no13 (eq ▸ hrT)
        have hr19 : r ≠ 19 := fun eq => h19 (eq ▸ hr)
        have hr31 : r ≠ 31 := fun eq => no31 (eq ▸ hr)
        have hr37 : r ≠ 37 := fun eq => no37 (eq ▸ hr)
        have hr43 : r ≠ 43 := fun eq => no43 (eq ▸ hrT)
        have hp' := (tprime r hrT).1
        have hm3 := (residues r hrT).resolve_left hr3
        by_contra! hlt
        exact sieve_61 ⟨r, hlt⟩ hp' hm3 hr7 hr13 hr19 hr31 hr37 hr43
      have hR₁_wt := ratio_product_bound (by decide : 0 < 61) hR₁_card floor61
      have hR_wt : ∏ r ∈ R, weight r ≤ weight 7 * weight 61 ^ 3 := by
        rw [hR_prod]
        exact mul_le_mul_of_nonneg_left hR₁_wt (by norm_num [weight])
      exact h_kill hR_wt (by norm_num [weight])
  · by_cases h19 : 19 ∈ R
    · let R₁ := R.erase 19
      have hR₁T : R₁ ⊆ T := (Finset.erase_subset _ _).trans hRT
      have hR₁_sum : ∑ r ∈ R₁, (r + 1).factorization 2 ≤ 4 := by
        have s := Finset.add_sum_erase R (fun r => (r + 1).factorization 2) h19
        dsimp [R₁]; omega
      have hR₁_card : R₁.card ≤ 4 := (hcard_le_sum R₁ hR₁T).trans hR₁_sum
      have floor31 : ∀ r ∈ R₁, 31 ≤ r := by
        intro r hr
        have hrT := hR₁T hr
        have hrR : r ∈ R := Finset.mem_of_mem_erase hr
        have hr3 : r ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hrR)).1
        have hr7 : r ≠ 7 := fun eq => h7 (eq ▸ hrT)
        have hr13 : r ≠ 13 := fun eq => no13 (eq ▸ hrT)
        have hr19 : r ≠ 19 := (Finset.mem_erase.mp hr).1
        have hp' := (tprime r hrT).1
        have hm3 := (residues r hrT).resolve_left hr3
        by_contra! hlt
        exact sieve_31 ⟨r, hlt⟩ hp' hm3 hr7 hr13 hr19
      have hR₁_wt := ratio_product_bound (by decide : 0 < 31) hR₁_card floor31
      have hR_wt : ∏ r ∈ R, weight r ≤ weight 19 * weight 31 ^ 4 := by
        rw [← Finset.mul_prod_erase R weight h19]
        exact mul_le_mul_of_nonneg_left hR₁_wt (by norm_num [weight])
      exact h_kill hR_wt (by norm_num [weight])
    · by_cases h31 : 31 ∈ R
      · let R₁ := R.erase 31
        have hR₁T : R₁ ⊆ T := (Finset.erase_subset _ _).trans hRT
        have hR₁_sum : ∑ r ∈ R₁, (r + 1).factorization 2 ≤ 1 := by
          have s := Finset.add_sum_erase R (fun r => (r + 1).factorization 2) h31
          dsimp [R₁]; omega
        have hR₁_card : R₁.card ≤ 1 := (hcard_le_sum R₁ hR₁T).trans hR₁_sum
        have floor37 : ∀ r ∈ R₁, 37 ≤ r := by
          intro r hr
          have hrT := hR₁T hr
          have hrR : r ∈ R := Finset.mem_of_mem_erase hr
          have hr3 : r ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hrR)).1
          have hr7 : r ≠ 7 := fun eq => h7 (eq ▸ hrT)
          have hr13 : r ≠ 13 := fun eq => no13 (eq ▸ hrT)
          have hr19 : r ≠ 19 := fun eq => h19 (eq ▸ hrR)
          have hr31 : r ≠ 31 := (Finset.mem_erase.mp hr).1
          have hp' := (tprime r hrT).1
          have hm3 := (residues r hrT).resolve_left hr3
          by_contra! hlt
          exact sieve_37 ⟨r, hlt⟩ hp' hm3 hr7 hr13 hr19 hr31
        have hR₁_wt := ratio_product_bound (by decide : 0 < 37) hR₁_card floor37
        have hR_wt : ∏ r ∈ R, weight r ≤ weight 31 * weight 37 ^ 1 := by
          rw [← Finset.mul_prod_erase R weight h31]
          exact mul_le_mul_of_nonneg_left hR₁_wt (by norm_num [weight])
        exact h_kill hR_wt (by norm_num [weight])
      · have hR_card : R.card ≤ 6 := (hcard_le_sum R hRT).trans hR_sum
        have floor37 : ∀ r ∈ R, 37 ≤ r := by
          intro r hr
          have hrT := hRT hr
          have hr3 : r ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
          have hr7 : r ≠ 7 := fun eq => h7 (eq ▸ hrT)
          have hr13 : r ≠ 13 := fun eq => no13 (eq ▸ hrT)
          have hr19 : r ≠ 19 := fun eq => h19 (eq ▸ hr)
          have hr31 : r ≠ 31 := fun eq => h31 (eq ▸ hr)
          have hp' := (tprime r hrT).1
          have hm3 := (residues r hrT).resolve_left hr3
          by_contra! hlt
          exact sieve_37 ⟨r, hlt⟩ hp' hm3 hr7 hr13 hr19 hr31
        have hR_wt := ratio_product_bound (by decide : 0 < 37) hR_card floor37
        exact h_kill hR_wt (by norm_num [weight])

-- Section 4. Decoupled hypotheses and reduction theorem.

/-- Bound the residual five-exponent h left after cancelling the five-core closure T
for prime-power odd exponents e = p^k (p >= 853, p = 1 mod 6). -/
def H1 : Prop :=
  ∃ H : ℕ, ∀ e j v h : ℕ, ∀ T : Finset ℕ,
    (∃ p k : ℕ, p.Prime ∧ 853 ≤ p ∧ p % 6 = 1 ∧ 0 < k ∧ (p = 853 → k ≤ 4) ∧ p ^ k = e) →
    (∀ d, d ∣ e → Nat.Coprime e (1 + 5 ^ d)) →
    (∀ q : ℕ, q ∈ T ↔ q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ (1 + 5 ^ e) * (∏ p ∈ T, (p + 1))) →
    (∀ p ∈ T, p = 3 ∨ p % 3 = 1) → e = v + h →
    (1 + 5 ^ e) * (∏ p ∈ T, (p + 1)) = 2 ^ j * 5 ^ v * (∏ p ∈ T, p) →
    T.card + 2 ≤ j → 4 * 5 ^ h < 3 * 2 ^ j → 2 ^ j < 2 * 5 ^ h → 7 ≤ h → h ≤ H

/-- With bounded residual exponent h, bound the non-five-supplier primes in the
complementary binary support U, given the Aurifeuillean mod-8 and small-divisor
exclusions on a. -/
def H2 : Prop :=
  ∀ H : ℕ, ∃ K : ℕ, ∀ a j h : ℕ, ∀ U : Finset ℕ,
    7 ≤ h → h ≤ H → (∀ p ∈ U, p.Prime ∧ p % 3 = 1) → a % 4 = 2 →
    (∀ d, d ∣ a → Odd d → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ d ∈ ({9, 17, 19, 41, 43, 59, 67, 73, 97, 107, 139} : Finset ℕ), ¬ d ∣ a) →
    (2 ^ a + 1) * 2 ^ j * (∏ p ∈ U, (p + 1)) = 2 ^ (a + 1) * 5 ^ h * (∏ p ∈ U, p) →
    4 * 5 ^ h < 3 * 2 ^ j → 2 ^ j < 2 * 5 ^ h →
    1 + (∏ p ∈ U, (p + 1)).factorization 5 = h →
    (U.filter (fun p => ¬ 5 ∣ p + 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R2.H2 := by
  classical
  rintro ⟨H, hH⟩ binaryCount
  obtain ⟨K, hK⟩ := binaryCount H
  let M := 2 * 5 ^ H + H + K + 2
  let family : Set ℕ :=
    ⋃ k ∈ Set.Iic M, {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}
  have finite : family.Finite := (Set.finite_Iic M).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  refine ⟨finite.toFinset.sup (padicValNat 2), ?_⟩
  intro n perfect onlyFive shape mod4 no5 _many
  have hOnly : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5 := onlyFive
  have hShape : ∃ p k : ℕ, p.Prime ∧ 853 ≤ p ∧ p % 6 = 1 ∧ 0 < k ∧
      (p = 853 → k ≤ 4) ∧ p ^ k = n.factorization 5 := shape
  obtain ⟨p, k, hp, hp853, hp6, hk, hcap, hpk⟩ := hShape
  have oddExp : Odd (n.factorization 5) :=
    hpk ▸ (Nat.odd_iff.mpr (by omega : p % 2 = 1)).pow
  let S := (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ))
  obtain ⟨prime, five, balance⟩ := setup perfect hOnly
  have cop : ∀ d, d ∣ n.factorization 5 → Nat.Coprime (n.factorization 5) (1 + 5 ^ d) :=
    fun _ hd => coprime_shift_of_dvd prime oddExp balance hd
  obtain ⟨T, U, j, v, h, union, closure, residues, he, left, cost, lower, upper, uPrime, right⟩ :=
    split_balance (S := S) oddExp prime five balance
  have seven := residual_ge_seven hp hp853 hp6 hk hpk closure residues he left cost lower upper
  have hh := hH _ j v h T ⟨p, k, hp, hp853, hp6, hk, hcap, hpk⟩ cop closure residues he left cost
    lower upper seven
  have hmod8 : ∀ d, d ∣ padicValNat 2 n → Odd d → d % 8 = 1 ∨ d % 8 = 3 :=
    fun _ hd hdOdd => aurifeuillean_mod8 mod4 oddExp prime balance hd hdOdd
  have hsmall := excluded_binary_divisors mod4 oddExp prime balance
  have withFive := five_supplier_count uPrime mod4 right
  have spent := binary_five_exponent uPrime mod4 no5 right
  have withoutFive := hK _ j h U seven hh uPrime mod4 hmod8 hsmall right lower upper spent
  have hcounts := Finset.card_filter_add_card_filter_not (s := U) (fun p : ℕ => 5 ∣ p + 1)
  have hU : U.card ≤ H + K := by omega
  have hj : j ≤ 2 * 5 ^ H := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) hh
    have grow := j.lt_pow_self (by decide : 1 < (2 : ℕ))
    omega
  have cover : n.primeFactors ⊆ insert 2 (insert 5 S) := by
    intro q hq
    by_cases h2 : q = 2
    · simp [h2]
    by_cases h5 : q = 5
    · simp [h5]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨h2, hq⟩, by simpa using h5⟩))
  have bound : n.primeFactors.card ≤ M := by
    have hS : S.card ≤ T.card + U.card := union ▸ Finset.card_union_le T U
    have := Finset.card_le_card cover
    have := Finset.card_insert_le 2 (insert 5 S)
    have := Finset.card_insert_le 5 S
    dsimp [M]
    omega
  have member : n ∈ family := Set.mem_iUnion.mpr
    ⟨n.primeFactors.card, Set.mem_iUnion.mpr ⟨bound, perfect, rfl⟩⟩
  exact Finset.le_sup (f := padicValNat 2) (finite.mem_toFinset.mpr member)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R2_H2_R1
