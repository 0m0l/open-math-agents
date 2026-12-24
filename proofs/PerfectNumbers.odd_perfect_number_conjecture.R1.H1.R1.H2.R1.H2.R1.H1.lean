import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1

-- Step PerfectNumbers.odd_perfect_number_conjecture.R1.H1.R1.H2.R1.H2.R1.H1.
-- Euler's structure theorem for odd perfect numbers, proved via divisor sums modulo 4:
-- sigma(n) = 2n is 2 mod 4, so exactly one prime power factor p^e has even divisor sum,
-- which must be 2 mod 4, forcing p = 1 mod 4 and e = 1 mod 4; all other exponents are even.
-- Then n = 1 mod 4, the exponent of 3 is even and positive, so 9 divides n and n = 9 mod 36.

namespace OMA.OPNEuler

open ArithmeticFunction Finset

/-- `S p a = 1 + p + ... + p^a`. -/
def S (p a : ℕ) : ℕ := ∑ i ∈ range (a + 1), p ^ i

lemma S_succ (p a : ℕ) : S p (a + 1) = p * S p a + 1 := by
  unfold S
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ']

lemma S_mod4_one (p a : ℕ) (hp : p % 4 = 1) : S p a % 4 = (a + 1) % 4 := by
  induction a with
  | zero => simp [S]
  | succ a ih =>
    rw [S_succ]
    have h1 : (p * S p a) % 4 = S p a % 4 := by
      rw [Nat.mul_mod, hp]
      simp
    omega

lemma S_mod4_three (p a : ℕ) (hp : p % 4 = 3) :
    S p a % 4 = if a % 2 = 0 then 1 else 0 := by
  induction a with
  | zero => simp [S]
  | succ a ih =>
    rw [S_succ]
    have h1 : (p * S p a) % 4 = (3 * (S p a % 4)) % 4 := by
      rw [Nat.mul_mod, hp]
    split_ifs at ih ⊢ <;> omega

lemma S_parity (p a : ℕ) (hp : p % 2 = 1) : S p a % 2 = (a + 1) % 2 := by
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h
  · have := S_mod4_one p a h
    omega
  · have := S_mod4_three p a h
    split_ifs at this <;> omega

lemma sigma_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d = ∏ q ∈ n.primeFactors, S q (n.factorization q) := by
  rw [← sigma_one_apply,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hn,
    Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun q hq => ?_
  rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)]
  rfl

lemma prod_mod2 (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, f x % 2 = 1) :
    (∏ x ∈ s, f x) % 2 = 1 :=
  Finset.prod_induction f (fun m => m % 2 = 1)
    (fun a b ha hb => by rw [Nat.mul_mod, ha, hb]) rfl h

lemma prod_mod4 (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, f x % 4 = 1) :
    (∏ x ∈ s, f x) % 4 = 1 :=
  Finset.prod_induction f (fun m => m % 4 = 1)
    (fun a b ha hb => by rw [Nat.mul_mod, ha, hb]) rfl h

end OMA.OPNEuler

open OMA.OPNEuler

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h n hperf hodd hcard hmin
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hn0 : n ≠ 0 := by omega
  have hpos : 0 < n := by omega
  have hsig : ∑ d ∈ n.divisors, d = 2 * n := by
    have h1 : ∑ d ∈ n.properDivisors, d = n := hperf.1
    have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    omega
  have hprod := sigma_eq_prod hn0
  rw [hsig] at hprod
  have hodd_q : ∀ q ∈ n.primeFactors, q % 2 = 1 := by
    intro q hq
    exact Nat.odd_iff.mp (Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hq))
  have hex : ∃ p ∈ n.primeFactors, n.factorization p % 2 = 1 := by
    by_contra hne
    push_neg at hne
    have hpm : (∏ q ∈ n.primeFactors, S q (n.factorization q)) % 2 = 1 :=
      prod_mod2 _ _ (fun q hq => by
        rw [S_parity _ _ (hodd_q q hq)]
        have := hne q hq
        omega)
    rw [← hprod] at hpm
    omega
  obtain ⟨p, hpF, hpe⟩ := hex
  have hsplit := Finset.mul_prod_erase n.primeFactors (fun q => S q (n.factorization q)) hpF
  rw [← hprod] at hsplit
  have hSp2 : S p (n.factorization p) % 2 = 0 := by
    rw [S_parity _ _ (hodd_q p hpF)]
    omega
  have hothers : ∀ q ∈ n.primeFactors.erase p, n.factorization q % 2 = 0 := by
    intro q hq
    by_contra hc
    have hqF := Finset.mem_of_mem_erase hq
    have hSq : S q (n.factorization q) % 2 = 0 := by
      rw [S_parity _ _ (hodd_q q hqF)]
      omega
    obtain ⟨c, hc'⟩ : S q (n.factorization q) ∣
        ∏ x ∈ n.primeFactors.erase p, S x (n.factorization x) :=
      Finset.dvd_prod_of_mem (fun x => S x (n.factorization x)) hq
    obtain ⟨a, ha⟩ : 2 ∣ S p (n.factorization p) := Nat.dvd_of_mod_eq_zero hSp2
    obtain ⟨b, hb⟩ : 2 ∣ S q (n.factorization q) := Nat.dvd_of_mod_eq_zero hSq
    rw [hc', ha, hb] at hsplit
    have : 2 * n = 4 * (a * b * c) := by rw [← hsplit]; ring
    omega
  have hSp4 : S p (n.factorization p) % 4 = 2 := by
    rcases (show S p (n.factorization p) % 4 = 0 ∨ S p (n.factorization p) % 4 = 2 by omega)
      with h0 | h2
    · exfalso
      obtain ⟨a, ha⟩ : 4 ∣ S p (n.factorization p) := Nat.dvd_of_mod_eq_zero h0
      rw [ha] at hsplit
      have : 2 * n = 4 * (a * ∏ x ∈ n.primeFactors.erase p, S x (n.factorization x)) := by
        rw [← hsplit]; ring
      omega
    · exact h2
  have hp4 : p % 4 = 1 := by
    have hpo := hodd_q p hpF
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h1 | h3
    · exact h1
    · exfalso
      have := S_mod4_three p (n.factorization p) h3
      rw [if_neg (by omega)] at this
      omega
  have hep : n.factorization p % 4 = 1 := by
    have := S_mod4_one p (n.factorization p) hp4
    omega
  -- the prime 3
  have h3d : 3 ∣ n := hmin ▸ Nat.minFac_dvd n
  have h3F : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3d, hn0⟩
  have h3p : (3 : ℕ) ≠ p := by
    intro h3
    rw [← h3] at hp4
    omega
  have h3e : n.factorization 3 % 2 = 0 := hothers 3 (Finset.mem_erase.mpr ⟨h3p, h3F⟩)
  have h3pos : 0 < n.factorization 3 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn0 h3d
  have h3two : 2 ≤ n.factorization 3 := by omega
  have h9 : 9 ∣ n :=
    (Nat.pow_dvd_pow 3 h3two).trans (Nat.ordProj_dvd n 3)
  -- n is 1 mod 4
  have hnprod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
  have hfac : ∀ q ∈ n.primeFactors, (q ^ n.factorization q) % 4 = 1 := by
    intro q hq
    by_cases hqp : q = p
    · rw [hqp, Nat.pow_mod, hp4]
      simp
    · have hev := hothers q (Finset.mem_erase.mpr ⟨hqp, hq⟩)
      obtain ⟨m, hm⟩ : 2 ∣ n.factorization q := Nat.dvd_of_mod_eq_zero hev
      have hq2 : q ^ 2 % 4 = 1 := by
        have := hodd_q q hq
        rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with hh | hh
        · rw [Nat.pow_mod, hh]
        · rw [Nat.pow_mod, hh]
      rw [hm, pow_mul, Nat.pow_mod, hq2]
      simp
  have hn4 : n % 4 = 1 := by
    have := prod_mod4 _ _ hfac
    rw [hnprod] at this
    exact this
  obtain ⟨c, hc⟩ := h9
  exact h n hpos hsig (by omega) hcard hmin (Nat.even_iff.mpr h3e) h3two
    ⟨p, hpF, hp4, hep, fun q hq hqp =>
      Nat.even_iff.mpr (hothers q (Finset.mem_erase.mpr ⟨hqp, hq⟩))⟩
