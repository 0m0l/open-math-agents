import OMAReductions.R_oeis_a376338_R1_H2_R4
import Mathlib.NumberTheory.Multiplicity

-- Reduction oeis-a376338.R1.H2.R4.H2.R1
-- Credit: @TheBeems

namespace TotientNeighbour

open scoped BigOperators

private theorem odd_prime_factor_ne_two {m q : ℕ} (hm : Odd m)
    (hq : q ∈ m.primeFactors) : q ≠ 2 := by
  intro h
  exact hm.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hq)

/-- Each distinct prime factor of an odd integer supplies a factor of two to its totient. -/
theorem two_pow_card_dvd_odd_totient {m : ℕ} (hm : Odd m) :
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

end TotientNeighbour

namespace TotientNeighbour

open scoped BigOperators

private def eulerRatio (q : ℕ) : ℚ := ((q - 1 : ℕ) : ℚ) / (q : ℚ)

private theorem ratio_nonneg (q : ℕ) : 0 ≤ eulerRatio q :=
  div_nonneg (by positivity) (by positivity)

private theorem ratio_le_one {q : ℕ} (hq : 1 ≤ q) : eulerRatio q ≤ 1 := by
  have hqQ : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  apply (div_le_iff₀ hqQ).mpr
  rw [one_mul]
  exact_mod_cast (Nat.sub_le q 1)

private theorem ratio_mono {b q : ℕ} (hb : 1 ≤ b) (h : b ≤ q) :
    eulerRatio b ≤ eulerRatio q := by
  have hq : 1 ≤ q := hb.trans h
  have hbQ : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have hqQ : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hBQ : (b : ℚ) ≤ q := by exact_mod_cast h
  simp only [eulerRatio, Nat.cast_sub hb, Nat.cast_sub hq, Nat.cast_one]
  exact (div_le_div_iff₀ hbQ hqQ).mpr (by nlinarith only [hBQ])

/-- Replacing small primes by no fewer large factors can only lower this
Euler-product lower bound. -/
private theorem ratio_compare {s t : Finset ℕ} {b : ℕ} (hb : 1 ≤ b)
    (htPos : ∀ q ∈ t, 1 ≤ q)
    (hLarge : ∀ q ∈ s \ t, b ≤ q) (hSmall : ∀ q ∈ t \ s, q ≤ b)
    (hCount : s.card ≤ t.card) :
    (∏ q ∈ t, eulerRatio q) ≤ ∏ q ∈ s, eulerRatio q := by
  have hsCard := Finset.card_sdiff_add_card_inter s t
  have htCard := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at htCard
  have hCountDiff : (s \ t).card ≤ (t \ s).card := by omega
  have hLeft : (∏ q ∈ t \ s, eulerRatio q) ≤ eulerRatio b ^ (t \ s).card := calc
    _ ≤ ∏ _q ∈ t \ s, eulerRatio b :=
      Finset.prod_le_prod (fun q _ => ratio_nonneg q)
        (fun q hq => ratio_mono (htPos q ((Finset.mem_sdiff.mp hq).1)) (hSmall q hq))
    _ = _ := by simp
  have hMiddle : eulerRatio b ^ (t \ s).card ≤ eulerRatio b ^ (s \ t).card :=
    pow_le_pow_of_le_one (ratio_nonneg b) (ratio_le_one hb) hCountDiff
  have hRight : eulerRatio b ^ (s \ t).card ≤ ∏ q ∈ s \ t, eulerRatio q := calc
    _ = ∏ _q ∈ s \ t, eulerRatio b := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => ratio_nonneg b) (fun q hq => ratio_mono hb (hLarge q hq))
  have hInter : 0 ≤ ∏ q ∈ s ∩ t, eulerRatio q :=
    Finset.prod_nonneg (fun q _ => ratio_nonneg q)
  calc
    _ = (∏ q ∈ s ∩ t, eulerRatio q) * (∏ q ∈ t \ s, eulerRatio q) := by
      simpa only [Finset.inter_comm t s] using (Finset.prod_inter_mul_prod_sdiff t s eulerRatio).symm
    _ ≤ (∏ q ∈ s ∩ t, eulerRatio q) * (∏ q ∈ s \ t, eulerRatio q) :=
      mul_le_mul_of_nonneg_left (hLeft.trans (hMiddle.trans hRight)) hInter
    _ = _ := Finset.prod_inter_mul_prod_sdiff s t eulerRatio

private theorem totient_ratio_eq {m : ℕ} (hm : 0 < m) :
    (m.totient : ℚ) / (m : ℚ) = ∏ q ∈ m.primeFactors, eulerRatio q := by
  let s := m.primeFactors
  let radical := ∏ q ∈ s, q
  let factors := ∏ q ∈ s, (q - 1)
  have hScale : (m / radical) * radical = m := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd m)
  have hRad : radical ≠ 0 := by
    intro h
    simp [h] at hScale
    omega
  have hEq : m.totient = (m / radical) * factors := Nat.totient_eq_div_primeFactors_mul m
  have hCross : m.totient * radical = factors * m := calc
    _ = (m / radical) * radical * factors := by rw [hEq]; ring
    _ = _ := by rw [hScale]; ring
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hRadQ : (radical : ℚ) ≠ 0 := by exact_mod_cast hRad
  calc
    _ = ((factors : ℕ) : ℚ) / (radical : ℚ) :=
      (div_eq_div_iff hmQ hRadQ).mpr (by exact_mod_cast hCross)
    _ = _ := by
      simp only [eulerRatio, Finset.prod_div_distrib, factors, radical, Nat.cast_prod, s]

private def firstTwelve : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}
private def firstTwenty : Finset ℕ :=
  {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73}

private theorem firstTwelve_cover (q : Fin 42) :
    q.val.Prime → q.val ≠ 2 → q.val ∈ firstTwelve := by
  fin_cases q <;> decide +kernel

private theorem firstTwenty_cover (q : Fin 74) :
    q.val.Prime → q.val ≠ 2 → q.val ∈ firstTwenty := by
  fin_cases q <;> decide +kernel

private theorem lower_of_cover {m b : ℕ} {t : Finset ℕ} (hm : 0 < m) (hmOdd : Odd m)
    (hb : 1 ≤ b) (ht : ∀ q ∈ t, 1 ≤ q ∧ q ≤ b)
    (hCover : ∀ q < b, q.Prime → q ≠ 2 → q ∈ t)
    (hCount : m.primeFactors.card ≤ t.card) :
    (∏ q ∈ t, eulerRatio q) ≤ (m.totient : ℚ) / (m : ℚ) := by
  rw [totient_ratio_eq hm]
  apply ratio_compare hb (fun q hq => (ht q hq).1) ?_ ?_ hCount
  · intro q hq
    by_contra! hLt
    have hMem := Finset.mem_sdiff.mp hq
    have hqPrime := Nat.prime_of_mem_primeFactors hMem.1
    have hqNe : q ≠ 2 := by
      intro hqTwo
      exact hmOdd.not_two_dvd_nat (hqTwo ▸ Nat.dvd_of_mem_primeFactors hMem.1)
    exact hMem.2 (hCover q hLt hqPrime hqNe)
  · intro q hq
    exact (ht q ((Finset.mem_sdiff.mp hq).1)).2

/-- The first-prime products give sharp integer lower bounds at the two
rational thresholds used in the twice-prime-power equation. -/
theorem twice_prime_power_large_factor_bounds {m P : ℕ} (hmOdd : Odd m) (hm7 : 7 ≤ m)
    (hP : 0 < P) (hGain : 4 * m.totient + 2 * P = m + 3) :
    21 ≤ m.primeFactors.card := by
  have hm : 0 < m := by omega
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have hThirteen : 13 ≤ m.primeFactors.card := by
    by_contra! hFew
    have hBound : (m.totient : ℚ) / (m : ℚ) ≤ 2 / 7 := by
      apply (div_le_iff₀ hmQ).mpr
      have h : (7 : ℚ) * (m.totient : ℚ) ≤ 2 * (m : ℚ) := by
        exact_mod_cast (show 7 * m.totient ≤ 2 * m by omega)
      linarith only [h]
    have hTwelve : firstTwelve.card = 12 := by decide +kernel
    have hLower := lower_of_cover (b := 42) (t := firstTwelve) hm hmOdd (by decide)
      (by intro q hq; simp [firstTwelve] at hq; omega)
      (fun q hq => firstTwelve_cover ⟨q, hq⟩) (by rw [hTwelve]; omega)
    have hCertificate : (2 : ℚ) / 7 < ∏ q ∈ firstTwelve, eulerRatio q := by decide +kernel
    exact (not_lt_of_ge hBound) (hCertificate.trans_le hLower)
  let s := m.primeFactors
  have hs : 13 ≤ s.card := hThirteen
  have hEach (q : ℕ) (hq : q ∈ s) : 3 ≤ q := by
    have hPrime := Nat.prime_of_mem_primeFactors hq
    have hTwo := hPrime.two_le
    have hNe : q ≠ 2 := by
      intro hqTwo
      exact hmOdd.not_two_dvd_nat (hqTwo ▸ Nat.dvd_of_mem_primeFactors hq)
    omega
  have hProd : 3 ^ s.card ≤ ∏ q ∈ s, q := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod' hEach
  have hLargeM : 128 ≤ m := calc
    _ ≤ (3 : ℕ) ^ 5 := by decide
    _ ≤ 3 ^ s.card := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∏ q ∈ s, q := hProd
    _ ≤ _ := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  by_contra! hFew
  have hBound : (m.totient : ℚ) / (m : ℚ) ≤ 129 / 512 := by
    apply (div_le_iff₀ hmQ).mpr
    have h : (512 : ℚ) * (m.totient : ℚ) ≤ 129 * (m : ℚ) := by
      exact_mod_cast (show 512 * m.totient ≤ 129 * m by omega)
    linarith only [h]
  have hTwenty : firstTwenty.card = 20 := by decide +kernel
  have hLower := lower_of_cover (b := 74) (t := firstTwenty) hm hmOdd (by decide)
    (by intro q hq; simp [firstTwenty] at hq; omega)
    (fun q hq => firstTwenty_cover ⟨q, hq⟩) (by rw [hTwenty]; omega)
  have hCertificate : (129 : ℚ) / 512 < ∏ q ∈ firstTwenty, eulerRatio q := by decide +kernel
  exact (not_lt_of_ge hBound) (hCertificate.trans_le hLower)


end TotientNeighbour

namespace A376338Companion

theorem twice_minus_formula {p a : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (ha : 0 < a)
    (hTerm : ((2 * p ^ a).totient : ℚ) / 2 - 1 = (2 * p ^ a + 1).totient) :
    (p - 1) * p ^ (a - 1) = 2 * (2 * p ^ a + 1).totient + 2 := by
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hRat : ((2 * p ^ a).totient : ℚ) = 2 * ((2 * p ^ a + 1).totient : ℚ) + 2 := by
    linear_combination 2 * hTerm
  have hNat : (2 * p ^ a).totient = 2 * (2 * p ^ a + 1).totient + 2 := by
    exact_mod_cast hRat
  rw [Nat.totient_two_mul_of_odd (hpOdd.pow (n := a)), Nat.totient_prime_pow hp ha] at hNat
  simpa only [mul_comm (p ^ (a - 1)) (p - 1)] using hNat

private theorem linear_identity {p a f : ℕ} (hp : 0 < p) (ha : 0 < a)
    (heq : (p - 1) * p ^ (a - 1) = 2 * f + 2) :
    (p - 1) * (2 * p ^ a + 1) = 4 * p * f + (5 * p - 1) := by
  have hsplit : p ^ a = p * p ^ (a - 1) := by
    calc
      p ^ a = p ^ (a - 1 + 1) := congrArg (p ^ ·) (by omega)
      _ = _ := by rw [pow_succ, mul_comm]
  have hsum : (p - 1) * (2 * p ^ a + 1) + 1 = 4 * p * f + 5 * p := by
    rw [hsplit]
    calc
      _ = 2 * p * ((p - 1) * p ^ (a - 1)) + (p - 1 + 1) := by ring
      _ = _ := by rw [heq, Nat.sub_add_cancel hp]; ring
  omega

/-- The companion and its totient share factors only among the divisors of
both a linear expression in the base and an exponential expression in the exponent. -/
theorem common_divisors {p a f d : ℕ} (hp : 0 < p) (ha : 0 < a)
    (heq : (p - 1) * p ^ (a - 1) = 2 * f + 2)
    (hm : d ∣ 2 * p ^ a + 1) (hf : d ∣ f) :
    d ∣ 5 * p - 1 ∧ d ∣ 5 ^ a + 2 := by
  have hmul := dvd_mul_of_dvd_right hm (p - 1)
  have hfMul := dvd_mul_of_dvd_right hf (4 * p)
  rw [linear_identity hp ha heq] at hmul
  have hlin := Nat.dvd_sub hmul hfMul
  rw [Nat.add_sub_cancel_left] at hlin
  have hsucc : 5 * p - 1 + 1 = 5 * p := Nat.sub_add_cancel (by omega)
  have hpmod : (5 : ZMod d) * (p : ZMod d) = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff (5 * p - 1) d).2 hlin
    have hz1 : ((5 * p : ℕ) : ZMod d) = 1 := calc
      _ = ((5 * p - 1 + 1 : ℕ) : ZMod d) := by rw [hsucc]
      _ = _ := by rw [Nat.cast_add, hz, zero_add, Nat.cast_one]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hz1
  have hmmod : (2 : ZMod d) * (p : ZMod d) ^ a + 1 = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff (2 * p ^ a + 1) d).2 hm
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hz
  have hz : (5 : ZMod d) ^ a + 2 = 0 := by
    calc
      _ = (5 : ZMod d) ^ a + 2 * ((5 : ZMod d) * (p : ZMod d)) ^ a := by
        rw [hpmod, one_pow, mul_one]
      _ = (5 : ZMod d) ^ a * (2 * (p : ZMod d) ^ a + 1) := by rw [mul_pow]; ring
      _ = _ := by rw [hmmod, mul_zero]
  refine ⟨hlin, (ZMod.natCast_eq_zero_iff (5 ^ a + 2) d).1 ?_⟩
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hz

theorem companion_gcd {p a : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (ha : 0 < a)
    (hTerm : ((2 * p ^ a).totient : ℚ) / 2 - 1 = (2 * p ^ a + 1).totient) :
    let m := 2 * p ^ a + 1
    m.gcd m.totient ∣ (5 * p - 1).gcd (5 ^ a + 2) := by
  let m := 2 * p ^ a + 1
  let d := m.gcd m.totient
  have h := common_divisors hp.pos ha (twice_minus_formula hp hp4 ha hTerm)
    (Nat.gcd_dvd_left m m.totient) (Nat.gcd_dvd_right m m.totient)
  exact Nat.dvd_gcd h.1 h.2

private theorem seven_not_dvd {m : ℕ} (h3 : ¬ 3 ∣ m.totient) : ¬ 7 ∣ m := by
  intro h7
  have h := Nat.totient_dvd_of_dvd h7
  have h37 : 3 ∣ (7 : ℕ).totient := by decide
  exact h3 (h37.trans h)

private theorem squarefree_of_coprime_totient {m : ℕ} (h : m.Coprime m.totient) :
    Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hq2
  have hqD : q ∣ m := (dvd_mul_left q q).trans hq2
  have hqMul : q ∣ (q ^ 2).totient := by
    rw [Nat.totient_prime_pow hq (by decide : 0 < 2), show 2 - 1 = 1 by decide, pow_one]
    exact dvd_mul_right q (q - 1)
  have hq2' : q ^ 2 ∣ m := by simpa only [pow_two] using hq2
  have hqPhi := hqMul.trans (Nat.totient_dvd_of_dvd hq2')
  have hone : q ∣ 1 := h ▸ Nat.dvd_gcd hqD hqPhi
  exact hq.ne_one (Nat.dvd_one.mp hone)

/-- At exponent one the companion is coprime to its totient and has no repeated
prime factors, in particular no pair of factors with one dividing the other minus one. -/
theorem exponent_one_structure {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hTerm : ((2 * p).totient : ℚ) / 2 - 1 = (2 * p + 1).totient) :
    let m := 2 * p + 1
    m.Coprime m.totient ∧ Squarefree m := by
  let m := 2 * p + 1
  have hmPos : 0 < m := by dsimp [m]; omega
  have hfPos := Nat.totient_pos.mpr hmPos
  have hTerm1 : ((2 * p ^ 1).totient : ℚ) / 2 - 1 = (2 * p ^ 1 + 1).totient := by
    simpa only [pow_one] using hTerm
  have heq : p - 1 = 2 * m.totient + 2 := by
    simpa [m] using twice_minus_formula hp hp4 (by decide : 0 < 1) hTerm1
  have heqp : p = 2 * m.totient + 3 := by omega
  have hNotThree : ¬ 3 ∣ m.totient := by
    rintro ⟨k, hk⟩
    have hd : 3 ∣ p := ⟨2 * k + 1, by omega⟩
    have h3p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).1 hd
    omega
  have hg7 : m.gcd m.totient ∣ 7 := by
    have hg := companion_gcd hp hp4 (by decide : 0 < 1) hTerm1
    rw [show (5 : ℕ) ^ 1 + 2 = 7 by decide] at hg
    simpa only [m, pow_one] using hg.trans (Nat.gcd_dvd_right (5 * p - 1) 7)
  have hc : m.Coprime m.totient := by
    change m.gcd m.totient = 1
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).1 hg7 with h | h
    · exact h
    · exact (seven_not_dvd hNotThree (h ▸ Nat.gcd_dvd_left m m.totient)).elim
  exact ⟨hc, squarefree_of_coprime_totient hc⟩

/-- The base-three companion is also coprime to its totient and squarefree. -/
theorem base_three_structure {a : ℕ} (ha : 0 < a)
    (hTerm : ((2 * (3 : ℕ) ^ a).totient : ℚ) / 2 - 1 =
      (2 * (3 : ℕ) ^ a + 1).totient) :
    let m := 2 * (3 : ℕ) ^ a + 1
    m.Coprime m.totient ∧ Squarefree m := by
  let m := 2 * (3 : ℕ) ^ a + 1
  have hp : Nat.Prime 3 := by decide
  have heq := twice_minus_formula hp (by decide) ha hTerm
  have hrel : (3 : ℕ) ^ (a - 1) = m.totient + 1 := by
    change 2 * (3 : ℕ) ^ (a - 1) = 2 * m.totient + 2 at heq
    omega
  have hfPos : 0 < m.totient := Nat.totient_pos.mpr (by dsimp [m]; omega)
  have ha2 : 2 ≤ a := by
    by_contra! h
    have he : a = 1 := by omega
    rw [he] at hrel
    norm_num at hrel
    omega
  have hNotThree : ¬ 3 ∣ m.totient := by
    rintro ⟨k, hk⟩
    have h3p : (3 : ℕ) ∣ 3 ^ (a - 1) := dvd_pow_self 3 (by omega)
    rcases h3p with ⟨l, hl⟩
    omega
  let d := m.gcd m.totient
  have hg14 : d ∣ 14 := by
    have hg := companion_gcd hp (by decide) ha hTerm
    exact hg.trans (Nat.gcd_dvd_left _ _)
  have hdM : d ∣ m := Nat.gcd_dvd_left _ _
  have hNo2 : ¬ 2 ∣ d := by
    intro h2
    have : 2 ∣ m := h2.trans hdM
    rcases this with ⟨j, hj⟩
    dsimp [m] at hj
    omega
  have hg7 : d ∣ 7 := by
    have hcop : d.Coprime 2 := by
      exact ((Nat.prime_two).coprime_iff_not_dvd.mpr hNo2).symm
    exact hcop.dvd_of_dvd_mul_left (show d ∣ 2 * 7 from hg14)
  have hc : m.Coprime m.totient := by
    change d = 1
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).1 hg7 with h | h
    · exact h
    · exact (seven_not_dvd hNotThree (h ▸ hdM)).elim
  exact ⟨hc, squarefree_of_coprime_totient hc⟩


end A376338Companion

namespace A376338Companion

private theorem two_power_in_base_three_exponent {b k : ℕ} (hb : 0 < b) (hk : 2 ≤ k)
    (hd : 2 ^ k ∣ 3 ^ b - 1) : 2 ^ (k - 2) ∣ b := by
  have hPos : 1 < (3 : ℕ) ^ b := calc
    _ < (3 : ℕ) ^ 1 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hb
  have h4 : 4 ∣ (3 : ℕ) ^ b - 1 := (pow_dvd_pow 2 hk).trans hd
  have hEven : Even b := by
    by_contra h
    obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp h
    have hZ := (ZMod.natCast_eq_zero_iff ((3 : ℕ) ^ b - 1) 4).mpr h4
    have hZ' : (3 : ZMod 4) ^ b - 1 = 0 := by
      simpa only [Nat.cast_sub hPos.le, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hZ
    have hP := sub_eq_zero.mp hZ'
    rw [hj, pow_add, pow_mul, show (3 : ZMod 4) ^ 2 = 1 by decide, one_pow, one_mul, pow_one]
      at hP
    exact (by decide : (3 : ZMod 4) ≠ 1) hP
  have hLTE := Nat.two_pow_sub_pow (x := 3) (y := 1) (by decide) (by decide) hEven
  simp only [one_pow, show (3 : ℕ) + 1 = 4 by decide, show (3 : ℕ) - 1 = 2 by decide] at hLTE
  have hFour : emultiplicity (2 : ℕ) 4 = ((2 : ℕ) : ℕ∞) :=
    emultiplicity_eq_coe.mpr ⟨by decide, by decide⟩
  have hTwo : emultiplicity (2 : ℕ) 2 = ((1 : ℕ) : ℕ∞) :=
    emultiplicity_eq_coe.mpr ⟨by decide, by decide⟩
  have hFin : FiniteMultiplicity (2 : ℕ) (3 ^ b - 1) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.sub_pos_of_lt hPos⟩
  have hbFin : FiniteMultiplicity (2 : ℕ) b := Nat.finiteMultiplicity_iff.mpr ⟨by decide, hb⟩
  rw [hFour, hTwo, hFin.emultiplicity_eq_multiplicity, hbFin.emultiplicity_eq_multiplicity] at hLTE
  have hLTE' : multiplicity (2 : ℕ) (3 ^ b - 1) + 1 = 2 + 1 + multiplicity (2 : ℕ) b := by
    exact_mod_cast hLTE
  have he := hFin.pow_dvd_iff_le_multiplicity.mp hd
  exact hbFin.pow_dvd_iff_le_multiplicity.mpr (by omega)

/-- A base-three solution must have a positive exponent offset divisible by a
power of two controlled by the number of distinct primes in its companion. -/
theorem base_three_exponent {a : ℕ} (ha : 0 < a)
    (hTerm : ((2 * (3 : ℕ) ^ a).totient : ℚ) / 2 - 1 =
      (2 * (3 : ℕ) ^ a + 1).totient) :
    let m := 2 * (3 : ℕ) ^ a + 1
    2 ^ (m.primeFactors.card - 2) ∣ a - 1 ∧ 524289 ≤ a := by
  let m := 2 * (3 : ℕ) ^ a + 1
  let b := a - 1
  have heq := twice_minus_formula (by decide : Nat.Prime 3) (by decide) ha hTerm
  have hrel : (3 : ℕ) ^ b = m.totient + 1 := by
    change 2 * (3 : ℕ) ^ b = 2 * m.totient + 2 at heq
    omega
  have hpow : 3 ≤ (3 : ℕ) ^ a := calc
    _ = (3 : ℕ) ^ 1 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) ha
  have hm7 : 7 ≤ m := by dsimp [m]; omega
  have hfPos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  have hb : 0 < b := by
    by_contra! h
    have hb0 : b = 0 := by omega
    rw [hb0, pow_zero] at hrel
    omega
  have hsplit : (3 : ℕ) ^ a = 3 * 3 ^ b := by
    calc
      _ = 3 ^ (b + 1) := congrArg (fun n => (3 : ℕ) ^ n) (by dsimp [b]; omega)
      _ = _ := by rw [pow_succ, mul_comm]
  have hSum : 4 * m.totient + 2 * ((3 : ℕ) ^ b + 4) = m + 3 := by
    have hm : m = 2 * (3 * (3 : ℕ) ^ b) + 1 := by dsimp [m]; rw [hsplit]
    omega
  have hmOdd : Odd m := ⟨3 ^ a, rfl⟩
  have hCard := TotientNeighbour.twice_prime_power_large_factor_bounds hmOdd hm7 (by omega) hSum
  have hdiv := TotientNeighbour.two_pow_card_dvd_odd_totient hmOdd
  have hfEq : m.totient = (3 : ℕ) ^ b - 1 := by omega
  rw [hfEq] at hdiv
  have hStrong := two_power_in_base_three_exponent hb (by omega) hdiv
  have hNineteen : (2 : ℕ) ^ 19 ∣ b := (pow_dvd_pow 2 (show 19 ≤ m.primeFactors.card - 2 by omega)).trans hStrong
  have hBound := Nat.le_of_dvd hb hNineteen
  norm_num at hBound
  exact ⟨hStrong, by dsimp [b] at hBound; omega⟩


end A376338Companion

namespace OMA.R_oeis_a376338_R1_H2_R4_H2_R1

open A376338Companion

/-- At exponent one, the companion is squarefree and coprime to its totient. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 3 →
    let m := 2 * p + 1
    m.Coprime m.totient → Squarefree m → 2 ^ m.primeFactors.card ∣ m.totient →
    p = 2 * m.totient + 3 → False

/-- At base three, the exponent is large and its offset obeys a power-of-two condition. -/
def H2 : Prop := ∀ a : ℕ, 524289 ≤ a →
    let m := 2 * (3 : ℕ) ^ a + 1
    m.Coprime m.totient → Squarefree m → 2 ^ (m.primeFactors.card - 2) ∣ a - 1 →
    (3 : ℕ) ^ (a - 1) = m.totient + 1 → False

/-- In the remaining case, common factors of the companion and its totient
must divide both arithmetic expressions. -/
def H3 : Prop := ∀ p a : ℕ, p.Prime → 3 < p → p % 4 = 3 → 2 ≤ a →
    let m := 2 * p ^ a + 1
    m.gcd m.totient ∣ (5 * p - 1).gcd (5 ^ a + 2) →
    2 ^ m.primeFactors.card ∣ m.totient →
    (p - 1) * p ^ (a - 1) = 2 * m.totient + 2 → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a376338_R1_H2_R4.H2 := by
  intro hOne hThree hOther p a hp hp4 ha hTerm
  have hEq := twice_minus_formula hp hp4 ha hTerm.2
  have hPowDiv := TotientNeighbour.two_pow_card_dvd_odd_totient
    (show Odd (2 * p ^ a + 1) from ⟨p ^ a, rfl⟩)
  by_cases haOne : a = 1
  · subst a
    have hTermOne : ((2 * p).totient : ℚ) / 2 - 1 = (2 * p + 1).totient := by
      simpa only [pow_one] using hTerm.2
    have hS := exponent_one_structure hp hp4 hTermOne
    have hP : p = 2 * (2 * p + 1).totient + 3 := by
      rw [pow_one, show (1 : ℕ) - 1 = 0 by decide, pow_zero, mul_one] at hEq
      omega
    exact hOne p hp hp4 hS.1 hS.2 (by simpa only [pow_one] using hPowDiv) hP
  · by_cases hpThree : p = 3
    · subst p
      have hS := base_three_structure ha hTerm.2
      have hB := base_three_exponent ha hTerm.2
      have hP : (3 : ℕ) ^ (a - 1) = (2 * (3 : ℕ) ^ a + 1).totient + 1 := by
        change 2 * (3 : ℕ) ^ (a - 1) = 2 * (2 * (3 : ℕ) ^ a + 1).totient + 2 at hEq
        omega
      exact hThree a hB.2 hS.1 hS.2 hB.1 hP
    · exact hOther p a hp (by omega) hp4 (by omega)
        (companion_gcd hp hp4 ha hTerm.2) hPowDiv hEq

end OMA.R_oeis_a376338_R1_H2_R4_H2_R1
