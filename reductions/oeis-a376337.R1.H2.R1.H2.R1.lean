import OMAReductions.R_oeis_a376337_R1_H2_R1

/-!
For a prime power whose exponent is twice an odd integer, the prime
`(p² + 1) / 2` in the odd half of the successor forces the base to be three.
Even powers of three above the square are excluded by the totient equation.
Exponent four is excluded by the size and residue of the odd half and the quartic discriminant. The remaining exponent is divisible by four, and the base is 3 modulo 8.
-/

-- Credit: @TheBeems

namespace OMA.R_oeis_a376337_R1_H2_R1_H2_R1

open OMA.S_oeis_a376337
open scoped BigOperators

private theorem four_dvd_prime_pred_of_dvd_square_add_one {q x : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hDiv : q ∣ x ^ 2 + 1) : 4 ∣ q - 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hSum : (x : ZMod q) ^ 2 + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (x ^ 2 + 1) q).mpr hDiv
  have hSquare : (x : ZMod q) ^ 2 = -1 := by linear_combination hSum
  have hNeZero : (x : ZMod q) ≠ 0 := by
    intro h
    simp [h] at hSum
  have hNe : (-1 : ZMod q) ≠ 1 := by
    intro h
    have hZeroTwo : (2 : ZMod q) = 0 := by linear_combination -h
    have hTwoDvd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hZeroTwo)
    exact hq2 ((Nat.dvd_prime_two_le Nat.prime_two hq.two_le).mp hTwoDvd)
  obtain ⟨r, hr⟩ := hq.odd_of_ne_two hq2
  have hPred : q - 1 = 2 * r := by omega
  have hPower := ZMod.pow_card_sub_one_eq_one hNeZero
  rw [hPred, pow_mul, hSquare] at hPower
  by_contra hFour
  have hrUneven : Odd r := ⟨r / 2, by omega⟩
  rw [hrUneven.neg_one_pow] at hPower
  exact hNe hPower

private theorem odd_half_sq_add_one {x : ℕ} (hx : 1 < x) (hOdd : Odd x) :
    ∃ m : ℕ, 1 < m ∧ Odd m ∧ x ^ 2 + 1 = 2 * m := by
  obtain ⟨k, hk⟩ := hOdd
  have hK : 1 ≤ k := by omega
  refine ⟨2 * k ^ 2 + 2 * k + 1, ?_, ?_, ?_⟩
  · have := Nat.zero_le (2 * k ^ 2)
    omega
  · exact ⟨k ^ 2 + k, by ring⟩
  · rw [hk]
    ring

private theorem four_dvd_totient_odd_square_add_one {x : ℕ} (hx : 1 < x) (hOdd : Odd x) :
    4 ∣ Nat.totient (x ^ 2 + 1) := by
  obtain ⟨m, hm, hmOdd, hProduct⟩ := odd_half_sq_add_one hx hOdd
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime hm.ne'
  have hDivM : q ∣ m := Nat.minFac_dvd m
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hDivM
    exact hmOdd.not_two_dvd_nat hDivM
  have hDivSum : q ∣ x ^ 2 + 1 := by
    rw [hProduct]
    exact dvd_mul_of_dvd_right hDivM 2
  have hStep := four_dvd_prime_pred_of_dvd_square_add_one hq hq2 hDivSum
  rw [← Nat.totient_prime hq] at hStep
  exact hStep.trans (Nat.totient_dvd_of_dvd hDivSum)

private theorem totient_prime_multiple_upper {q : ℕ} (hq : q.Prime) (s : ℕ) :
    (q * s).totient ≤ (q - 1) * s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hDiv : q ∣ s
    · obtain ⟨t, rfl⟩ := hDiv
      by_cases ht : 0 < t
      · have hlt : t < q * t := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt ht
        rw [Nat.totient_mul_of_prime_of_dvd hq (dvd_mul_right q t)]
        exact (Nat.mul_le_mul_left q (ih t hlt)).trans_eq (by ring)
      · have hZero : t = 0 := by omega
        simp [hZero]
    · rw [Nat.totient_mul_of_prime_of_not_dvd hq hDiv]
      exact Nat.mul_le_mul_left _ (Nat.totient_le s)


private theorem above_base_of_plus_one_loss {p P m q : ℕ}
    (hProduct : 2 * m = p * P + 1) (hLoss : 2 * m + 1 = 2 * m.totient + P)
    (hq : q.Prime) (hqM : q ∣ m) : p < q := by
  obtain ⟨s, hs⟩ := hqM
  have hUpper : m.totient ≤ (q - 1) * s := by
    rw [hs]
    exact totient_prime_multiple_upper hq s
  have hSum : m.totient + s ≤ m := calc
    _ ≤ (q - 1) * s + s := Nat.add_le_add_right hUpper s
    _ = (q - 1 + 1) * s := by rw [Nat.add_mul, Nat.one_mul]
    _ = m := by rw [Nat.sub_add_cancel hq.pos, hs]
  have hBound : 2 * s ≤ P := by omega
  by_contra! hNo
  have hSmall : 2 * m ≤ p * P := calc
    _ = q * (2 * s) := by rw [hs]; ring
    _ ≤ _ := Nat.mul_le_mul hNo hBound
  omega

private theorem successor_dvd_four_of_dvd_totient {p b N : ℕ}
    (hp : 0 < p) (hb : Odd b) (hTot : 2 * N = (p - 1) * p ^ b + 2)
    (hDiv : p + 1 ∣ N) : p + 1 ∣ 4 := by
  have hDivZ : (p : ℤ) + 1 ∣ (N : ℤ) := by exact_mod_cast hDiv
  have hTwice : (p : ℤ) + 1 ∣ 2 * (N : ℤ) := dvd_mul_of_dvd_right hDivZ 2
  obtain ⟨c, hc⟩ : (p : ℤ) + 1 ∣ (p : ℤ) ^ b + 1 := by
    simpa using hb.add_dvd_pow_add_pow (p : ℤ) 1
  have hTotZ : 2 * (N : ℤ) = ((p - 1 : ℕ) : ℤ) * (p : ℤ) ^ b + 2 := by
    exact_mod_cast hTot
  rw [Nat.cast_sub hp, Nat.cast_one] at hTotZ
  have hDiff : (p : ℤ) + 1 ∣ 2 * (N : ℤ) - 4 := by
    refine ⟨(p : ℤ) ^ b - 2 * c, ?_⟩
    linear_combination hTotZ - 2 * hc
  have hFour : (p : ℤ) + 1 ∣ (4 : ℤ) := by
    have hIdentity : 2 * (N : ℤ) - (2 * (N : ℤ) - 4) = 4 := by ring
    rw [← hIdentity]
    exact dvd_sub hTwice hDiff
  exact_mod_cast hFour

/-- The plus-one totient equality at twice an odd exponent forces the base to be three. -/
private theorem plus_one_twice_odd_power_forces_three {p u : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 3) (huOdd : Odd u)
    (hTerm : (Nat.totient (p ^ (2 * u)) : ℚ) / 2 + 1 =
      (Nat.totient (p ^ (2 * u) + 1) : ℚ)) : p = 3 := by
  let a := 2 * u
  let P := p ^ (a - 1)
  change (Nat.totient (p ^ a) : ℚ) / 2 + 1 = (Nat.totient (p ^ a + 1) : ℚ) at hTerm
  have hp3 : 3 ≤ p := by omega
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hu : 0 < u := by obtain ⟨j, hj⟩ := huOdd; omega
  have ha : 0 < a := by dsimp [a]; omega
  have hb : Odd (a - 1) := ⟨u - 1, by dsimp [a]; omega⟩
  have hpPower : 1 < p ^ u := by
    have hLower : p ^ 1 ≤ p ^ u := Nat.pow_le_pow_right hp.pos (by omega)
    rw [pow_one] at hLower
    exact lt_of_lt_of_le hp.one_lt hLower
  obtain ⟨m, _, hmOdd, hmSq⟩ := odd_half_sq_add_one hpPower (hpOdd.pow (n := u))
  have hHalf : p ^ a + 1 = 2 * m := by simpa [a, pow_mul, Nat.mul_comm 2 u] using hmSq
  obtain ⟨q, hqOne, _, hQHalf⟩ := odd_half_sq_add_one (show 1 < p by omega) hpOdd
  have hQDivM : q ∣ m := by
    have hZ : (p : ℤ) ^ 2 + 1 ∣ (p : ℤ) ^ a + 1 := by
      simpa [a, pow_mul] using huOdd.add_dvd_pow_add_pow ((p : ℤ) ^ 2) 1
    have hN : p ^ 2 + 1 ∣ p ^ a + 1 := by exact_mod_cast hZ
    obtain ⟨k, hk⟩ := hN
    rw [hQHalf, hHalf, Nat.mul_assoc] at hk
    exact ⟨k, by omega⟩
  have hPow : p ^ a = p * P := by
    calc
      p ^ a = p ^ (a - 1 + 1) := congrArg (fun n => p ^ n) (by omega)
      _ = _ := by simp [P, pow_succ, mul_comm]
  have hProduct : 2 * m = p * P + 1 := by rw [← hHalf, hPow]
  have hRational : (Nat.totient (p ^ a) : ℚ) + 2 = 2 * (Nat.totient (p ^ a + 1) : ℚ) := by
    linear_combination 2 * hTerm
  have hIntegral : Nat.totient (p ^ a) + 2 = 2 * Nat.totient (p ^ a + 1) := by
    exact_mod_cast hRational
  have hTot : 2 * m.totient = (p - 1) * P + 2 := by
    rw [hHalf, Nat.totient_two_mul_of_odd hmOdd, Nat.totient_prime_pow hp ha] at hIntegral
    simpa only [P, mul_comm] using hIntegral.symm
  have hExpand : p * P = (p - 1) * P + P := by
    calc
      p * P = (p - 1 + 1) * P := by rw [Nat.sub_add_cancel hp.pos]
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have hLoss : 2 * m + 1 = 2 * m.totient + P := by omega
  have hQPrime : q.Prime := by
    by_contra hQComp
    have hFacPrime := Nat.minFac_prime (show q ≠ 1 by omega)
    have hFacM := (Nat.minFac_dvd q).trans hQDivM
    have hGt := above_base_of_plus_one_loss hProduct hLoss hFacPrime hFacM
    have hSmall := Nat.minFac_sq_le_self (show 0 < q by omega) hQComp
    have hBig := Nat.pow_le_pow_left hGt.le 2
    have hpSq : 9 ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
    omega
  have hSuccDvd : p + 1 ∣ q - 1 := by
    obtain ⟨w, hw⟩ := hpOdd
    have hFac : p ^ 2 + 1 = 2 * ((p + 1) * w + 1) := by rw [hw]; ring
    exact ⟨w, by omega⟩
  have hSuccDvdPhi : p + 1 ∣ q.totient := by rwa [Nat.totient_prime hQPrime]
  have hFour := successor_dvd_four_of_dvd_totient hp.pos hb hTot
    (hSuccDvdPhi.trans (Nat.totient_dvd_of_dvd hQDivM))
  have hLe := Nat.le_of_dvd (show 0 < 4 by decide) hFour
  omega

/-- The only possible positive even exponent for the base three in the
plus-one totient equality is two. -/
private theorem plus_one_even_power_three_excluded {a : ℕ} (hEven : Even a) (ha : 4 ≤ a) :
    (Nat.totient (3 ^ a) : ℚ) / 2 + 1 ≠ (Nat.totient (3 ^ a + 1) : ℚ) := by
  intro hTerm
  obtain ⟨u, hu⟩ := hEven
  have haDouble : a = 2 * u := by omega
  have huPos : 0 < u := by omega
  have hBasePower : 1 < (3 : ℕ) ^ u := by
    have hLower : (3 : ℕ) ^ 1 ≤ 3 ^ u := Nat.pow_le_pow_right (by decide) huPos
    omega
  obtain ⟨m, hm, hmOdd, hmSq⟩ := odd_half_sq_add_one hBasePower
    ((by decide : Odd (3 : ℕ)).pow (n := u))
  have hHalf : (3 : ℕ) ^ a + 1 = 2 * m := by
    rw [haDouble, Nat.mul_comm 2 u, pow_mul]
    exact hmSq
  let P := (3 : ℕ) ^ (a - 1)
  have hPow : (3 : ℕ) ^ a = 3 * P := by
    calc
      3 ^ a = 3 ^ (a - 1 + 1) := congrArg (fun n => (3 : ℕ) ^ n) (by omega)
      _ = _ := by simp [P, pow_succ, mul_comm]
  have hProd : 2 * m = 3 * P + 1 := by rw [← hHalf, hPow]
  have hRational : (Nat.totient (3 ^ a) : ℚ) + 2 = 2 * (Nat.totient (3 ^ a + 1) : ℚ) := by
    linear_combination 2 * hTerm
  have hIntegral : Nat.totient (3 ^ a) + 2 = 2 * Nat.totient (3 ^ a + 1) := by
    exact_mod_cast hRational
  have hPhi : m.totient = P + 1 := by
    rw [hHalf, Nat.totient_two_mul_of_odd hmOdd,
      Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < a)] at hIntegral
    change P * 2 + 2 = 2 * m.totient at hIntegral
    omega
  have hExp : a - 1 = 2 * (u - 1) + 1 := by omega
  have hSmallPower : (3 : ℕ) ^ 2 ≡ 1 [MOD 8] := by decide
  have hRefl : (3 : ℕ) ≡ 3 [MOD 8] := rfl
  have hPMod : P % 8 = 3 := by
    dsimp [P]
    rw [hExp, pow_succ, pow_mul]
    simpa [Nat.ModEq] using (hSmallPower.pow (u - 1)).mul hRefl
  have hAvoid (q : ℕ) (hq : q.Prime) (hqM : q ∣ m) : ¬ q ∣ m.totient := by
    intro hqPhi
    have hThree : q ∣ 3 * m.totient := dvd_mul_of_dvd_right hqPhi 3
    have hTwo : q ∣ 2 * m := dvd_mul_of_dvd_right hqM 2
    have hDvd : q ∣ 2 := by
      rw [← show 3 * m.totient - 2 * m = 2 by omega]
      exact Nat.dvd_sub hThree hTwo
    have hqEq := (Nat.dvd_prime_two_le Nat.prime_two hq.two_le).mp hDvd
    exact hmOdd.not_two_dvd_nat (hqEq ▸ hqM)
  have hSquarefree : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hSq
    have hqM : q ∣ m := (dvd_mul_right q q).trans hSq
    have hqTot : q ∣ (q * q).totient := by
      rw [Nat.totient_mul_of_prime_of_dvd hq (dvd_refl q)]
      exact dvd_mul_right q _
    exact hAvoid q hq hqM (hqTot.trans (Nat.totient_dvd_of_dvd hSq))
  have hFour (q : ℕ) (hqMem : q ∈ m.primeFactors) : 4 ∣ q - 1 := by
    have hq := Nat.prime_of_mem_primeFactors hqMem
    have hqM := Nat.dvd_of_mem_primeFactors hqMem
    have hq2 : q ≠ 2 := by
      intro hqEq
      exact hmOdd.not_two_dvd_nat (hqEq ▸ hqM)
    have hqSum : q ∣ ((3 : ℕ) ^ u) ^ 2 + 1 := by
      rw [hmSq]
      exact dvd_mul_of_dvd_right hqM 2
    exact four_dvd_prime_pred_of_dvd_square_add_one hq hq2 hqSum
  have hAtMost : m.primeFactors.card ≤ 1 := by
    by_contra! hMore
    obtain ⟨q, hqMem, r, hrMem, hNe⟩ := Finset.one_lt_card.mp hMore
    have hq := Nat.prime_of_mem_primeFactors hqMem
    have hr := Nat.prime_of_mem_primeFactors hrMem
    have hCo := (Nat.coprime_primes hq hr).mpr hNe
    have hMul := hCo.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hqMem)
      (Nat.dvd_of_mem_primeFactors hrMem)
    have hDiv : 16 ∣ (q * r).totient := by
      rw [Nat.totient_mul hCo, Nat.totient_prime hq, Nat.totient_prime hr]
      exact mul_dvd_mul (hFour q hqMem) (hFour r hrMem)
    obtain ⟨t, ht⟩ := hDiv.trans (Nat.totient_dvd_of_dvd hMul)
    omega
  have hNonempty : 0 < m.primeFactors.card := by
    by_contra! hNo
    have hEmpty : m.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    have hSmall := Nat.primeFactors_eq_empty.mp hEmpty
    omega
  obtain ⟨q, hSet⟩ := Finset.card_eq_one.mp (show m.primeFactors.card = 1 by omega)
  have hqMem : q ∈ m.primeFactors := by simp [hSet]
  have hq := Nat.prime_of_mem_primeFactors hqMem
  have hProdSq := Nat.prod_primeFactors_of_squarefree hSquarefree
  have hMQ : m = q := by simpa [hSet] using hProdSq.symm
  have hMPrime : m.Prime := hMQ.symm ▸ hq
  have hMValue := Nat.totient_prime hMPrime
  have hPLower : (3 : ℕ) ^ 3 ≤ P := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem plus_one_even_power_base_mod_eight {p a : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 3) (ha : 0 < a) (hEven : Even a)
    (hTerm : (Nat.totient (p ^ a) : ℚ) / 2 + 1 =
      (Nat.totient (p ^ a + 1) : ℚ)) : p % 8 = 3 := by
  obtain ⟨k, hk⟩ := hEven
  have hK : 1 ≤ k := by omega
  have hpOdd := hp.odd_of_ne_two (by omega : p ≠ 2)
  have hx : 1 < p ^ k := by
    have hLower : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hK
    rw [pow_one] at hLower
    exact hp.one_lt.trans_le hLower
  have hPow : p ^ a = (p ^ k) ^ 2 := by rw [← pow_mul, hk]; congr 1; omega
  have hFour : 4 ∣ Nat.totient (p ^ a + 1) := by
    rw [hPow]
    exact four_dvd_totient_odd_square_add_one hx hpOdd.pow
  obtain ⟨u, hu⟩ := hpOdd
  have hRational : (Nat.totient (p ^ a) : ℚ) + 2 =
      2 * (Nat.totient (p ^ a + 1) : ℚ) := by
    linear_combination 2 * hTerm
  have hIntegral : Nat.totient (p ^ a) + 2 = 2 * Nat.totient (p ^ a + 1) := by
    exact_mod_cast hRational
  have hTotient : Nat.totient (p ^ a) = 2 * (p ^ (a - 1) * u) := by
    rw [Nat.totient_prime_pow hp ha, show p - 1 = 2 * u by omega]
    ring
  have hF : Nat.totient (p ^ a + 1) = p ^ (a - 1) * u + 1 := by omega
  by_contra hNo
  have hpMod : p ≡ 3 [MOD 4] := hp4
  have huMod : u ≡ 3 [MOD 4] := by change u % 4 = 3; omega
  have hpSq : p ^ 2 ≡ 1 [MOD 4] := (hpMod.pow 2).trans (by decide)
  have hOddExp : p ^ (a - 1) ≡ 3 [MOD 4] := by
    rw [show a - 1 = 2 * (k - 1) + 1 by omega, pow_add, pow_mul, pow_one]
    simpa using (hpSq.pow (k - 1)).mul hpMod
  have hResidue : (p ^ (a - 1) * u) % 4 = 1 := by
    simpa [Nat.ModEq] using hOddExp.mul huMod
  omega

/-- An integer in the open interval between the indicated consecutive
squares cannot be this quartic case's discriminant. -/
private theorem quartic_discriminant_not_square (p : ℤ) (hp : 11 ≤ p) :
    ¬ ∃ d : ℤ, d ^ 2 = p ^ 6 - 8 * p ^ 4 + 2 * p ^ 3 - 7 := by
  rintro ⟨d, hd⟩
  let b := p ^ 3 - 4 * p
  let x := |d|
  have hx : 0 ≤ x := abs_nonneg d
  have hxAbs : x ^ 2 = d ^ 2 := sq_abs d
  have hpSq : 121 ≤ p ^ 2 := by nlinarith only [hp, sq_nonneg (p - 11)]
  have hCubic : 0 ≤ (p - 11) * p ^ 2 := mul_nonneg (by omega) (sq_nonneg p)
  have hPosProd : 0 ≤ p * (p - 11) := mul_nonneg (by omega) (by omega)
  have hPos : 0 ≤ b := by
    dsimp [b]
    nlinarith only [hCubic, hPosProd, hp]
  have hLower : b ^ 2 < x ^ 2 := by
    dsimp [b]
    nlinarith only [hd, hxAbs, hCubic, hpSq]
  have hUpper : x ^ 2 < (b + 1) ^ 2 := by
    dsimp [b]
    nlinarith only [hd, hxAbs, hPosProd, hp, hpSq]
  have hBelow : b < x := by
    by_contra! hLe
    have hSq : x * x ≤ b * b := mul_le_mul hLe hLe hx hPos
    nlinarith only [hLower, hSq]
  have hAbove : x < b + 1 := by
    by_contra! hLe
    have hOne : 0 ≤ b + 1 := by omega
    have hSq : (b + 1) * (b + 1) ≤ x * x := mul_le_mul hLe hLe hOne hx
    nlinarith only [hUpper, hSq]
  omega

/-- The fourth-power companion cannot have just two distinct prime factors
if their product and totient satisfy the exact plus-one equations. -/
private theorem plus_one_quartic_two_factors_impossible {p q r : ℤ} (hp : 11 ≤ p)
    (hProd : 2 * q * r = p ^ 4 + 1)
    (hPhi : 2 * (q - 1) * (r - 1) = (p - 1) * p ^ 3 + 2) : False := by
  have hSum : 2 * (q + r) = p ^ 3 + 1 := by linear_combination hProd - hPhi
  have hSixteen : 16 * q * r = 8 * (p ^ 4 + 1) := by linear_combination 8 * hProd
  apply quartic_discriminant_not_square p hp
  refine ⟨2 * (q - r), ?_⟩
  calc
    _ = (2 * (q + r)) ^ 2 - 16 * q * r := by ring
    _ = _ := by rw [hSum, hSixteen]; ring

private theorem fourth_residues (p m f : ZMod 3)
    (hp : p ≠ 0) (hM : 2 * m = p ^ 4 + 1) (hF : 2 * f = (p - 1) * p ^ 3 + 2) :
    m = 1 ∧ f ≠ 0 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpSq : p ^ 2 = 1 := by simpa using ZMod.pow_card_sub_one_eq_one hp
  have hpFourth : p ^ 4 = 1 := calc
    _ = (p ^ 2) ^ 2 := by ring
    _ = _ := by rw [hpSq]; norm_num
  have hpCubic : p ^ 3 = p := calc
    _ = p ^ 2 * p := by ring
    _ = _ := by rw [hpSq, one_mul]
  have hTwo : (2 : ZMod 3) * m = 2 * 1 := by rw [hM, hpFourth]; norm_num
  refine ⟨mul_left_cancel₀ (by decide : (2 : ZMod 3) ≠ 0) hTwo, ?_⟩
  intro hf
  rw [hf, hpCubic, mul_zero] at hF
  have hZero : p ^ 2 - p + 2 = 0 := calc
    _ = (p - 1) * p + 2 := by ring
    _ = 0 := hF.symm
  rw [hpSq] at hZero
  have hThree : (1 : ZMod 3) + 2 = 0 := by decide
  apply hp
  linear_combination hThree - hZero

private theorem factor_residue (q : ZMod 3) (h0 : q ≠ 0) (h1 : q ≠ 1) : q = 2 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hSq : q ^ 2 = 1 := by simpa using ZMod.pow_card_sub_one_eq_one h0
  have hMul : (q - 1) * (q + 1) = 0 := by linear_combination hSq
  have hAdd : q + 1 = 0 := (mul_eq_zero.mp hMul).resolve_left (sub_ne_zero.mpr h1)
  have hTwo : (2 : ZMod 3) + 1 = 0 := by decide
  linear_combination hAdd - hTwo

/-- At exponent four the size bound and the residue of the odd half force two
factors. The quartic discriminant excludes that case. -/
private theorem plus_one_quartic_impossible_of_squarefree_prime_above {p m : ℕ}
    (hp : 11 ≤ p) (hp3 : ¬ 3 ∣ p) (hHalf : 2 * m = p ^ 4 + 1)
    (hTot : 2 * m.totient = (p - 1) * p ^ 3 + 2)
    (hSq : Squarefree m) (hAbove : ∀ q ∈ m.primeFactors, p < q) : False := by
  have hp0 : (p : ZMod 3) ≠ 0 := fun h => hp3 ((ZMod.natCast_eq_zero_iff p 3).mp h)
  have hMCast : (2 : ZMod 3) * m = (p : ZMod 3) ^ 4 + 1 := by
    simpa using congrArg (fun x : ℕ => (x : ZMod 3)) hHalf
  have hFCast : (2 : ZMod 3) * m.totient = ((p : ZMod 3) - 1) * (p : ZMod 3) ^ 3 + 2 := by
    simpa [Nat.cast_sub (show 1 ≤ p by omega)] using
      congrArg (fun x : ℕ => (x : ZMod 3)) hTot
  obtain ⟨hm1, hf0⟩ := fourth_residues p m m.totient hp0 hMCast hFCast
  have hResidue (q : ℕ) (hqMem : q ∈ m.primeFactors) : (q : ZMod 3) = 2 := by
    have hq := Nat.prime_of_mem_primeFactors hqMem
    have hqD := Nat.dvd_of_mem_primeFactors hqMem
    have hq0 : (q : ZMod 3) ≠ 0 := by
      intro hZero
      obtain ⟨t, ht⟩ := hqD
      have hCast : (m : ZMod 3) = (q : ZMod 3) * (t : ZMod 3) := by
        simpa using congrArg (fun x : ℕ => (x : ZMod 3)) ht
      rw [hm1, hZero, zero_mul] at hCast
      exact one_ne_zero hCast
    have hq1 : (q : ZMod 3) ≠ 1 := by
      intro hOne
      have hqTot : q - 1 ∣ m.totient := by
        rw [← Nat.totient_prime hq]
        exact Nat.totient_dvd_of_dvd hqD
      obtain ⟨t, ht⟩ := hqTot
      have hCast : (m.totient : ZMod 3) = ((q : ZMod 3) - 1) * (t : ZMod 3) := by
        simpa [Nat.cast_sub hq.pos] using congrArg (fun x : ℕ => (x : ZMod 3)) ht
      rw [hOne, sub_self, zero_mul] at hCast
      exact hf0 hCast
    exact factor_residue q hq0 hq1
  have hPrimeProd := Nat.prod_primeFactors_of_squarefree hSq
  have hCardResidue : (2 : ZMod 3) ^ m.primeFactors.card = 1 := calc
    _ = ∏ q ∈ m.primeFactors, (2 : ZMod 3) := by simp
    _ = ∏ q ∈ m.primeFactors, (q : ZMod 3) :=
      Finset.prod_congr rfl (fun q hq => (hResidue q hq).symm)
    _ = (m : ZMod 3) := by
      simpa only [Nat.cast_prod] using congrArg (fun x : ℕ => (x : ZMod 3)) hPrimeProd
    _ = 1 := hm1
  have hpPow : (11 : ℕ) ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp 4
  have hmGt : 1 < m := by omega
  have hmLt : m < p ^ 4 := by omega
  have hCardLow : 0 < m.primeFactors.card := by
    by_contra! hNo
    have hEmpty : m.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    have hSmall := Nat.primeFactors_eq_empty.mp hEmpty
    omega
  have hCardHigh : m.primeFactors.card < 4 := by
    by_contra! hMore
    have hProdBound : p ^ m.primeFactors.card ≤ m := calc
      _ = ∏ q ∈ m.primeFactors, p := by simp
      _ ≤ ∏ q ∈ m.primeFactors, q := Finset.prod_le_prod' (fun q hq => (hAbove q hq).le)
      _ = m := hPrimeProd
    have hpLe := Nat.pow_le_pow_right (show 0 < p by omega) hMore
    omega
  have hTwo : m.primeFactors.card = 2 := by
    by_contra hNo
    rcases (show m.primeFactors.card = 1 ∨ m.primeFactors.card = 3 by omega) with h | h
    · rw [h] at hCardResidue
      exact (by decide : ¬ (2 : ZMod 3) ^ 1 = 1) hCardResidue
    · rw [h] at hCardResidue
      exact (by decide : ¬ (2 : ZMod 3) ^ 3 = 1) hCardResidue
  obtain ⟨q, r, hNe, hSet⟩ := Finset.card_eq_two.mp hTwo
  have hqMem : q ∈ m.primeFactors := by simp [hSet]
  have hrMem : r ∈ m.primeFactors := by simp [hSet]
  have hq := Nat.prime_of_mem_primeFactors hqMem
  have hr := Nat.prime_of_mem_primeFactors hrMem
  have hQM : m = q * r := by simpa [hSet, hNe] using hPrimeProd.symm
  have hQT : m.totient = (q - 1) * (r - 1) := by
    rw [hQM, Nat.totient_mul ((Nat.coprime_primes hq hr).mpr hNe),
      Nat.totient_prime hq, Nat.totient_prime hr]
  have hProdN : 2 * q * r = p ^ 4 + 1 := by simpa [hQM, Nat.mul_assoc] using hHalf
  have hPhiN : 2 * (q - 1) * (r - 1) = (p - 1) * p ^ 3 + 2 := by
    simpa [hQT, Nat.mul_assoc] using hTot
  have hProdZ : 2 * (q : ℤ) * (r : ℤ) = (p : ℤ) ^ 4 + 1 := by exact_mod_cast hProdN
  have hPhiZ : 2 * ((q - 1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) =
      ((p - 1 : ℕ) : ℤ) * (p : ℤ) ^ 3 + 2 := by exact_mod_cast hPhiN
  simp only [Nat.cast_sub hq.pos, Nat.cast_sub hr.pos, Nat.cast_sub (show 1 ≤ p by omega),
    Nat.cast_one] at hPhiZ
  exact plus_one_quartic_two_factors_impossible (by exact_mod_cast hp) hProdZ hPhiZ

/-- For the plus-one equation, the base at exponent four cannot be an odd
prime at least eleven. -/
private theorem plus_one_quartic_excluded {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    (Nat.totient (p ^ 4) : ℚ) / 2 + 1 ≠ (Nat.totient (p ^ 4 + 1) : ℚ) := by
  intro hTerm
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hpSq : 1 < p ^ 2 := by
    have hLower : p ^ 1 ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos (by decide)
    rw [pow_one] at hLower
    exact lt_of_lt_of_le hp.one_lt hLower
  obtain ⟨m, _, hmOdd, hmSq⟩ := odd_half_sq_add_one hpSq (hpOdd.pow (n := 2))
  have hHalf : 2 * m = p ^ 4 + 1 := by
    simpa only [← pow_mul] using hmSq.symm
  have hProd : 2 * m = p * p ^ 3 + 1 := by
    calc
      _ = p ^ 4 + 1 := hHalf
      _ = _ := by ring
  have hRational : (Nat.totient (p ^ 4) : ℚ) + 2 = 2 * (Nat.totient (p ^ 4 + 1) : ℚ) := by
    linear_combination 2 * hTerm
  have hIntegral : Nat.totient (p ^ 4) + 2 = 2 * Nat.totient (p ^ 4 + 1) := by
    exact_mod_cast hRational
  have hTot : 2 * m.totient = (p - 1) * p ^ 3 + 2 := by
    rw [← hHalf, Nat.totient_two_mul_of_odd hmOdd,
      Nat.totient_prime_pow hp (by decide : 0 < (4 : ℕ))] at hIntegral
    simpa only [Nat.mul_comm (p ^ 3) (p - 1)] using hIntegral.symm
  have hExpand : p * p ^ 3 = (p - 1) * p ^ 3 + p ^ 3 := by
    calc
      p * p ^ 3 = (p - 1 + 1) * p ^ 3 := by rw [Nat.sub_add_cancel hp.pos]
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have hLoss : 2 * m + 1 = 2 * m.totient + p ^ 3 := by omega
  have hAbove (q : ℕ) (hq : q.Prime) (hqM : q ∣ m) : p < q :=
    above_base_of_plus_one_loss hProd hLoss hq hqM
  have hProdZ : 2 * (m : ℤ) = (p : ℤ) * (p : ℤ) ^ 3 + 1 := by exact_mod_cast hProd
  have hTotZ : 2 * (m.totient : ℤ) = ((p - 1 : ℕ) : ℤ) * (p : ℤ) ^ 3 + 2 := by exact_mod_cast hTot
  rw [Nat.cast_sub hp.pos, Nat.cast_one] at hTotZ
  have hLinear : (p : ℤ) * (2 * (m.totient : ℤ)) - ((p : ℤ) - 1) * (2 * (m : ℤ)) =
      (p : ℤ) + 1 := by
    linear_combination (p : ℤ) * hTotZ - ((p : ℤ) - 1) * hProdZ
  have hAvoid (q : ℕ) (hq : q.Prime) (hqM : q ∣ m) : ¬ q ∣ m.totient := by
    intro hqF
    have hqMZ : (q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hqM
    have hqFZ : (q : ℤ) ∣ (m.totient : ℤ) := by exact_mod_cast hqF
    have hL : (q : ℤ) ∣ (p : ℤ) * (2 * (m.totient : ℤ)) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqFZ 2) _
    have hR : (q : ℤ) ∣ ((p : ℤ) - 1) * (2 * (m : ℤ)) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqMZ 2) _
    have hSuccZ : (q : ℤ) ∣ (p : ℤ) + 1 := by rw [← hLinear]; exact dvd_sub hL hR
    have hSucc : q ∣ p + 1 := by exact_mod_cast hSuccZ
    have hLe := Nat.le_of_dvd (show 0 < p + 1 by omega) hSucc
    have hGt := hAbove q hq hqM
    obtain ⟨a, ha⟩ := hpOdd
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have hSq : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hSquare
    have hqM : q ∣ m := (dvd_mul_right q q).trans hSquare
    have hqTot : q ∣ (q * q).totient := by
      rw [Nat.totient_mul_of_prime_of_dvd hq (dvd_refl q)]
      exact dvd_mul_right q _
    exact hAvoid q hq hqM (hqTot.trans (Nat.totient_dvd_of_dvd hSquare))
  have hp3 : ¬ 3 ∣ p := by
    intro hDvd
    have hEq := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp hDvd
    omega
  exact plus_one_quartic_impossible_of_squarefree_prime_above hp11 hp3 hHalf hTot hSq
    (fun q hq => hAbove q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq))

def H1 : Prop :=
  ∀ p u : ℕ, p.Prime → p % 8 = 3 → 11 ≤ p → Odd u → 3 ≤ u → ¬ IsTerm (p ^ (4 * u))

def H2 : Prop :=
  ∀ p u : ℕ, p.Prime → p % 8 = 3 → 11 ≤ p → 0 < u → ¬ IsTerm (p ^ (8 * u))

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R1.H2 := by
  intro h1 h2 p a hp hp4 hEven ha hTerm
  have hEq : (Nat.totient (p ^ a) : ℚ) / 2 + 1 = (Nat.totient (p ^ a + 1) : ℚ) :=
    hTerm.2
  by_cases hpThree : p = 3
  · subst p
    exact plus_one_even_power_three_excluded hEven ha hEq
  have hp8 := plus_one_even_power_base_mod_eight hp hp4 (by omega) hEven hEq
  have hp11 : 11 ≤ p := by omega
  obtain ⟨u, hu⟩ := hEven
  have hDouble : a = 2 * u := by omega
  rcases Nat.even_or_odd u with huEven | huOdd
  · obtain ⟨v, hv⟩ := huEven
    have hFour : a = 4 * v := by omega
    rcases Nat.even_or_odd v with hvEven | hvOdd
    · obtain ⟨w, hw⟩ := hvEven
      have hEight : a = 8 * w := by omega
      exact h2 p w hp hp8 hp11 (by omega) (by simpa only [hEight] using hTerm)
    · by_cases hv1 : v = 1
      · have haFour : a = 4 := by omega
        exact plus_one_quartic_excluded hp hp11 (by simpa only [haFour] using hEq)
      · have hvLarge : 3 ≤ v := by
          obtain ⟨j, hj⟩ := hvOdd
          omega
        exact h1 p v hp hp8 hp11 hvOdd hvLarge (by simpa only [hFour] using hTerm)
  · apply hpThree
    exact plus_one_twice_odd_power_forces_three hp hp4 huOdd
      (by simpa only [hDouble] using hEq)

end OMA.R_oeis_a376337_R1_H2_R1_H2_R1
