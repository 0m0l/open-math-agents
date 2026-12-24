import OMAReductions.R_oeis_a376337_R1_H2_R1

/-!
The plus-one totient equation for twice an odd prime power forces the
successor to have at least four distinct prime factors. An odd exponent
forces a large power of two to divide the successor of the base. For even
exponents the two classes modulo four determine the base modulo thirty-two.
-/

-- Credit: @TheBeems

namespace OMA.R_oeis_a376337_R1_H2_R1_H1_R1

open OMA.S_oeis_a376337
open scoped BigOperators

private theorem odd_prime_factor_ne_two {m q : ℕ} (hm : Odd m)
    (hq : q ∈ m.primeFactors) : q ≠ 2 := by
  intro h
  exact hm.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hq)

/-- The Euler product for an odd number has each factor at least two thirds. -/
private theorem odd_companion_totient_bound {m : ℕ} (hm : Odd m) :
    2 ^ m.primeFactors.card * m ≤ 3 ^ m.primeFactors.card * m.totient := by
  let s := m.primeFactors
  let radical := ∏ q ∈ s, q
  let factors := ∏ q ∈ s, (q - 1)
  have hPhi : m.totient = (m / radical) * factors := Nat.totient_eq_div_primeFactors_mul m
  have hScale : (m / radical) * radical = m := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd m)
  have hPoint (q : ℕ) (hq : q ∈ s) : 2 * q ≤ 3 * (q - 1) := by
    have hPrime := Nat.prime_of_mem_primeFactors hq
    have hTwo := hPrime.two_le
    have hNe := odd_prime_factor_ne_two hm hq
    omega
  have hProduct : 2 ^ s.card * radical ≤ 3 ^ s.card * factors := by
    have hLeft : (∏ q ∈ s, (2 : ℕ) * q) = 2 ^ s.card * radical := by
      simpa only [Finset.prod_const, radical] using
        (Finset.prod_mul_distrib (s := s) (f := fun _ : ℕ => (2 : ℕ)) (g := fun q => q))
    have hRight : (∏ q ∈ s, (3 : ℕ) * (q - 1)) = 3 ^ s.card * factors := by
      simpa only [Finset.prod_const, factors] using
        (Finset.prod_mul_distrib (s := s) (f := fun _ : ℕ => (3 : ℕ)) (g := fun q => q - 1))
    rw [← hLeft, ← hRight]
    exact Finset.prod_le_prod' hPoint
  calc
    _ = 2 ^ s.card * ((m / radical) * radical) :=
      congrArg (fun x => 2 ^ s.card * x) hScale.symm
    _ = (m / radical) * (2 ^ s.card * radical) := by ring
    _ ≤ (m / radical) * (3 ^ s.card * factors) := Nat.mul_le_mul_left _ hProduct
    _ = _ := by rw [hPhi]; ring

/-- Each distinct prime factor of an odd integer supplies a factor of two to its totient. -/
private theorem two_pow_card_dvd_odd_totient {m : ℕ} (hm : Odd m) :
    2 ^ m.primeFactors.card ∣ m.totient := by
  let s := m.primeFactors
  let radical := ∏ q ∈ s, q
  let factors := ∏ q ∈ s, (q - 1)
  have hPhi : m.totient = (m / radical) * factors := Nat.totient_eq_div_primeFactors_mul m
  have hPoint (q : ℕ) (hq : q ∈ s) : 2 ∣ q - 1 := by
    have hPrime := Nat.prime_of_mem_primeFactors hq
    obtain ⟨j, hj⟩ := hPrime.odd_of_ne_two (odd_prime_factor_ne_two hm hq)
    exact ⟨j, by omega⟩
  have hProduct : 2 ^ s.card ∣ factors := by
    simpa only [Finset.prod_const, factors] using
      (Finset.prod_dvd_prod_of_dvd (s := s) (fun _ => (2 : ℕ)) (fun q => q - 1) hPoint)
  rw [hPhi]
  exact dvd_mul_of_dvd_right hProduct _

private theorem four_factors_of_totient_value {m P : ℕ} (hm : Odd m) (hm7 : 7 ≤ m)
    (hP : 0 < P) (hGain : 4 * m.totient + 2 * P = m + 3) : 4 ≤ m.primeFactors.card := by
  by_contra! hCount
  have hEuler := odd_companion_totient_bound hm
  have hBound : 8 * m ≤ 27 * m.totient := by
    revert hEuler hCount
    generalize m.primeFactors.card = n
    intro hEuler hCount
    interval_cases n <;> norm_num at hEuler <;> omega
  omega

/-- A twice-prime-power solution forces four distinct successor primes and
a corresponding power of two in the successor's totient. -/
private theorem twice_prime_power_companion_structure {p a : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 3) (ha : 0 < a)
    (hTerm : (Nat.totient (2 * p ^ a) : ℚ) / 2 + 1 =
      (Nat.totient (2 * p ^ a + 1) : ℚ)) :
    let m := 2 * p ^ a + 1
    2 * m.totient = (p - 1) * p ^ (a - 1) + 2 ∧
    4 ≤ m.primeFactors.card ∧ 2 ^ m.primeFactors.card ∣ m.totient := by
  let m := 2 * p ^ a + 1
  let P := p ^ (a - 1)
  have hm : Odd m := ⟨p ^ a, rfl⟩
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hp3 : 3 ≤ p := by omega
  have hPowMin : 3 ≤ p ^ a := calc
    _ ≤ p ^ 1 := by simpa only [pow_one] using hp3
    _ ≤ _ := Nat.pow_le_pow_right hp.pos ha
  have hm7 : 7 ≤ m := by dsimp [m]; omega
  have hP : 0 < P := Nat.pow_pos hp.pos
  have hPow : p ^ a = p * P := by
    calc
      p ^ a = p ^ (a - 1 + 1) := congrArg (fun n => p ^ n) (by omega)
      _ = _ := by simp [P, pow_succ, mul_comm]
  have hProd : m = 2 * (p * P) + 1 := by dsimp [m]; rw [hPow]
  have hRational : (Nat.totient (2 * p ^ a) : ℚ) + 2 = 2 * (m.totient : ℚ) := by
    change (Nat.totient (2 * p ^ a) : ℚ) + 2 =
      2 * (Nat.totient (2 * p ^ a + 1) : ℚ)
    linear_combination 2 * hTerm
  have hIntegral : Nat.totient (2 * p ^ a) + 2 = 2 * m.totient := by
    exact_mod_cast hRational
  have hEq : 2 * m.totient = (p - 1) * P + 2 := by
    rw [Nat.totient_two_mul_of_odd (hpOdd.pow (n := a)), Nat.totient_prime_pow hp ha] at hIntegral
    simpa only [P, mul_comm] using hIntegral.symm
  have hExpand : p * P = (p - 1) * P + P := by
    calc
      _ = (p - 1 + 1) * P := by rw [Nat.sub_add_cancel hp.pos]
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have hGain : 4 * m.totient + 2 * P = m + 3 := by omega
  exact ⟨hEq, four_factors_of_totient_value hm hm7 hP hGain, two_pow_card_dvd_odd_totient hm⟩

/-- For an odd exponent the full power of two in twice the totient
divides the successor of the base. -/
private theorem twice_prime_odd_exponent_succ_dvd {p a f k : ℕ} (hp : Odd p) (ha : Odd a)
    (hEq : 2 * f = (p - 1) * p ^ (a - 1) + 2)
    (hDvd : 2 ^ k ∣ f) : 2 ^ (k + 1) ∣ p + 1 := by
  let b := a - 1
  have hpPos : 0 < p := by obtain ⟨j, hj⟩ := hp; omega
  have hb : Even b := by
    obtain ⟨j, hj⟩ := ha
    exact ⟨j, by dsimp [b]; omega⟩
  have hNeg : (-1 : ℤ) ^ b = 1 := hb.neg_one_pow
  obtain ⟨c, hc⟩ : (p : ℤ) + 1 ∣ (p : ℤ) ^ b - 1 := by
    simpa only [sub_neg_eq_add, hNeg] using sub_dvd_pow_sub_pow (p : ℤ) (-1) b
  let Q : ℤ := (p : ℤ) ^ b - 2 * c
  have hpZ : Odd (p : ℤ) := by
    obtain ⟨j, hj⟩ := hp
    exact ⟨(j : ℤ), by exact_mod_cast hj⟩
  have hQOdd : Odd Q := by
    obtain ⟨w, hw⟩ := hpZ.pow (n := b)
    exact ⟨w - c, by dsimp [Q]; omega⟩
  have hCoprimeTwo : IsCoprime (2 : ℤ) Q := by
    obtain ⟨w, hw⟩ := hQOdd
    exact ⟨-w, 1, by omega⟩
  have hCoprime : IsCoprime ((2 : ℤ) ^ (k + 1)) Q := hCoprimeTwo.pow_left
  have hEqZ : 2 * (f : ℤ) = ((p - 1 : ℕ) : ℤ) * (p : ℤ) ^ b + 2 := by
    exact_mod_cast hEq
  rw [Nat.cast_sub hpPos, Nat.cast_one] at hEqZ
  have hFactor : 2 * (f : ℤ) = ((p : ℤ) + 1) * Q := calc
    _ = ((p : ℤ) - 1) * (p : ℤ) ^ b + 2 := hEqZ
    _ = ((p : ℤ) + 1) * (p : ℤ) ^ b - 2 * ((p : ℤ) ^ b - 1) := by ring
    _ = _ := by rw [hc]; dsimp [Q]; ring
  have hDivTwo : 2 ^ (k + 1) ∣ 2 * f := by
    rw [pow_succ, mul_comm ((2 : ℕ) ^ k) 2]
    exact mul_dvd_mul_left 2 hDvd
  have hDivZ : (2 : ℤ) ^ (k + 1) ∣ 2 * (f : ℤ) := by exact_mod_cast hDivTwo
  rw [hFactor] at hDivZ
  exact_mod_cast hCoprime.dvd_of_dvd_mul_right hDivZ

private theorem residue_table (j : Fin 16) :
    ((j.val * (2 * j.val + 1) ^ 1 + 1) % 16 = 0 → j.val = 13) ∧
    ((j.val * (2 * j.val + 1) ^ 3 + 1) % 16 = 0 → j.val = 5) := by
  fin_cases j <;> decide +kernel

/-- For an even exponent the exact exponent class modulo four fixes
the base modulo thirty-two. -/
private theorem twice_prime_even_exponent_base_class {p a f : ℕ} (hp : Odd p) (ha : 0 < a)
    (hEven : Even a) (hEq : 2 * f = (p - 1) * p ^ (a - 1) + 2)
    (hDvd : 16 ∣ f) :
    (a % 4 = 0 ∧ p % 32 = 11) ∨ (a % 4 = 2 ∧ p % 32 = 27) := by
  obtain ⟨j, hj⟩ := hp
  obtain ⟨u, hu⟩ := hEven
  obtain ⟨v, hv⟩ := Nat.even_mul_succ_self j
  have hSq : p ^ 2 = 8 * v + 1 := by
    rw [hj]
    linear_combination 4 * hv
  have hFourth : p ^ 4 ≡ 1 [MOD 16] := by
    have hValue : p ^ 4 = 16 * (4 * v ^ 2 + v) + 1 := by
      rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, hSq]
      ring
    change p ^ 4 % 16 = 1
    rw [hValue]
    omega
  have hF : f = j * p ^ (a - 1) + 1 := by
    rw [show p - 1 = 2 * j by omega, Nat.mul_assoc] at hEq
    omega
  have hjMod : j ≡ j % 16 [MOD 16] := by simp [Nat.ModEq]
  have hpMod : p ≡ 2 * (j % 16) + 1 [MOD 16] := by
    rw [hj]
    exact (hjMod.mul_left 2).add_right 1
  have hResidue (t s : ℕ) (hb : a - 1 = 4 * t + s) :
      ((j % 16) * (2 * (j % 16) + 1) ^ s + 1) % 16 = 0 := by
    have hPow : p ^ (a - 1) ≡ p ^ s [MOD 16] := by
      rw [hb, pow_add, pow_mul]
      simpa using (hFourth.pow t).mul_right (p ^ s)
    have hCong : f ≡ j % 16 * (2 * (j % 16) + 1) ^ s + 1 [MOD 16] := by
      rw [hF]
      exact (hjMod.mul (hPow.trans (hpMod.pow s))).add_right 1
    change f % 16 = ((j % 16) * (2 * (j % 16) + 1) ^ s + 1) % 16 at hCong
    exact hCong.symm.trans (Nat.mod_eq_zero_of_dvd hDvd)
  let jj : Fin 16 := ⟨j % 16, Nat.mod_lt _ (by decide)⟩
  rcases (show a % 4 = 0 ∨ a % 4 = 2 by omega) with hz | ht
  · have hJ := (residue_table jj).2 (hResidue (a / 4 - 1) 3 (by omega))
    change j % 16 = 5 at hJ
    exact Or.inl ⟨hz, by omega⟩
  · have hJ := (residue_table jj).1 (hResidue (a / 4) 1 (by omega))
    change j % 16 = 13 at hJ
    exact Or.inr ⟨ht, by omega⟩

def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → p % 4 = 3 → Odd a →
    4 ≤ (2 * p ^ a + 1).primeFactors.card →
    2 ^ ((2 * p ^ a + 1).primeFactors.card + 1) ∣ p + 1 →
    ¬ IsTerm (2 * p ^ a)

def H2 : Prop :=
  ∀ p a : ℕ, p.Prime → 0 < a → a % 4 = 0 → p % 32 = 11 →
    4 ≤ (2 * p ^ a + 1).primeFactors.card → ¬ IsTerm (2 * p ^ a)

def H3 : Prop :=
  ∀ p a : ℕ, p.Prime → 0 < a → a % 4 = 2 → p % 32 = 27 →
    4 ≤ (2 * p ^ a + 1).primeFactors.card → ¬ IsTerm (2 * p ^ a)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a376337_R1_H2_R1.H1 := by
  intro h1 h2 h3 p a hp hp4 ha hTerm
  have hpOdd := hp.odd_of_ne_two (by omega)
  obtain ⟨hEq, hCount, hDvd⟩ := twice_prime_power_companion_structure hp hp4 ha hTerm.2
  rcases Nat.even_or_odd a with hEven | hOdd
  · have hPower : (2 : ℕ) ^ 4 ∣ 2 ^ (2 * p ^ a + 1).primeFactors.card :=
      Nat.pow_dvd_pow 2 hCount
    have hSixteen : 16 ∣ (2 * p ^ a + 1).totient := hPower.trans hDvd
    rcases twice_prime_even_exponent_base_class hpOdd ha hEven hEq hSixteen with
      ⟨ha0, hp11⟩ | ⟨ha2, hp27⟩
    · exact h2 p a hp ha ha0 hp11 hCount hTerm
    · exact h3 p a hp ha ha2 hp27 hCount hTerm
  · exact h1 p a hp hp4 hOdd hCount
      (twice_prime_odd_exponent_succ_dvd hpOdd hOdd hEq hDvd) hTerm

end OMA.R_oeis_a376337_R1_H2_R1_H1_R1

