import OMAStatements.S_oeis_a086811

-- Credit: @nixhound
-- Sherry Gong proved integrality in J. Number Theory 129 (2009), 2924–2932,
-- https://doi.org/10.1016/j.jnt.2009.04.008. See @NOELOO6's desk note #540862
-- for the normalization and @k-irona's #547744 for the integrality/nonnegativity
-- decomposition. The proof here pairs weighted divisors modulo 2.

open scoped ArithmeticFunction.Moebius
open Finset

noncomputable section

namespace OMA.R_oeis_a086811_R1

open OMA.S_oeis_a086811

private abbrev S (R : Type) := PowerSeries R

variable {R : Type} [CommRing R]

private def eulerFactor (R : Type) [CommRing R] (j : ℕ) : (S R)ˣ :=
  if h : j = 0 then 1 else
    ((PowerSeries.isUnit_iff_constantCoeff (φ := (1 : S R) - PowerSeries.X ^ j)).2
      (by simp [h])).unit

private theorem coe_base {j : ℕ} (hj : j ≠ 0) :
    (↑(eulerFactor R j) : S R) = (1 : S R) - PowerSeries.X ^ j := by
  rw [eulerFactor, dif_neg hj, IsUnit.unit_spec]

private def geometricSeries (R : Type) [CommRing R] (j : ℕ) : S R := PowerSeries.mk fun i => if j ∣ i then 1 else 0

private theorem coe_base_inv {j : ℕ} (hj : j ≠ 0) :
    ↑((eulerFactor R j)⁻¹) = geometricSeries R j := by
  apply (Units.mul_left_inj (eulerFactor R j)).1
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_comm, coe_base hj, sub_mul, one_mul]
  apply PowerSeries.ext
  intro i
  simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul', geometricSeries,
    PowerSeries.coeff_mk]
  by_cases hi : j ≤ i
  · have hdvd : j ∣ i - j ↔ j ∣ i := Nat.dvd_sub_iff_left hi (dvd_refl j)
    simp [hi, hdvd, show i ≠ 0 by omega]
  · have h : j ∣ i ↔ i = 0 := by
      refine ⟨fun hdiv => ?_, fun hzero => hzero ▸ dvd_zero j⟩
      by_contra hzero
      exact hi (Nat.le_of_dvd (Nat.pos_of_ne_zero hzero) hdiv)
    simp [hi, h]

private theorem moebius_values (d : ℕ) : μ d = -1 ∨ μ d = 0 ∨ μ d = 1 := by
  rcases ArithmeticFunction.moebius_eq_or d with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

private def factorCoeff (R : Type) [CommRing R] (j : ℕ) (e : ℤ) (i : ℕ) : R :=
  if i = 0 then 1 else if e = 1 then (if i = j then -1 else 0)
  else if e = -1 then (if j ∣ i then 1 else 0) else 0

private theorem coeff_zpow {j : ℕ} (hj : j ≠ 0) {e : ℤ}
    (he : e = -1 ∨ e = 0 ∨ e = 1) (i : ℕ) :
    PowerSeries.coeff i (↑(eulerFactor R j ^ e) : S R) = factorCoeff R j e i := by
  rcases he with rfl | rfl | rfl
  · by_cases hi : i = 0 <;> simp [coe_base_inv hj, factorCoeff, geometricSeries, hi]
  · simp [PowerSeries.coeff_one, factorCoeff]
  · simp only [zpow_one, coe_base hj, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_X_pow, factorCoeff]
    by_cases hi : i = 0
    · simp [hi, Ne.symm hj]
    · simp only [hi, if_false, if_true]
      split_ifs <;> simp

-- The sign at d = 1 gives every factor constant coefficient 1.
private def normalizedCyclotomic (R : Type) [CommRing R] (d : ℕ) : Polynomial R :=
  (if d = 1 then -1 else 1) * Polynomial.cyclotomic d R

private def cycloUnit (R : Type) [CommRing R] (d : ℕ) : (S R)ˣ :=
  if h : d = 0 then 1 else
    ((PowerSeries.isUnit_iff_constantCoeff (φ := (normalizedCyclotomic R d : S R))).2
      (by
        rw [Polynomial.constantCoeff_coe]
        rcases (show d = 1 ∨ 1 < d by omega) with hd | hd
        · simp [hd, normalizedCyclotomic, Polynomial.cyclotomic_one, Polynomial.coeff_sub]
        · simp [normalizedCyclotomic, hd.ne', Polynomial.cyclotomic_coeff_zero R hd])).unit

private theorem coe_cycloUnit {d : ℕ} (hd : d ≠ 0) :
    (↑(cycloUnit R d) : S R) = normalizedCyclotomic R d := by
  rw [cycloUnit, dif_neg hd, IsUnit.unit_spec]

private theorem normalized_prod {n : ℕ} (hn : 0 < n) :
    ∏ j ∈ n.divisors, normalizedCyclotomic R j = (1 : Polynomial R) - Polynomial.X ^ n := by
  unfold normalizedCyclotomic
  rw [Finset.prod_mul_distrib]
  have hsign : ∏ j ∈ n.divisors, (if j = 1 then -1 else 1 : Polynomial R) = -1 := by
    rw [Finset.prod_eq_single 1]
    · simp
    · intro j hj hne
      simp [hne]
    · intro hn1
      exact (hn1 (Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩)).elim
  rw [hsign, Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn]
  ring

-- Möbius inversion applies in the commutative group of power series units.
private theorem cyclo_moebius {d : ℕ} (hd : 0 < d) :
    cycloUnit R d = ∏ j ∈ d.divisorsAntidiagonal, eulerFactor R j.2 ^ μ j.1 := by
  symm
  apply (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq (f := cycloUnit R) (g := eulerFactor R)).1 ?_ d hd
  intro n hn
  apply Units.ext
  rw [Units.coe_prod, coe_base hn.ne']
  calc
    _ = ∏ i ∈ n.divisors, (normalizedCyclotomic R i : S R) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact coe_cycloUnit (Nat.pos_of_mem_divisors hi).ne'
    _ = Polynomial.coeToPowerSeries.ringHom (∏ i ∈ n.divisors, normalizedCyclotomic R i) := by
      rw [map_prod]
      rfl
    _ = _ := by
      rw [normalized_prod hn]
      simp

private def moebiusExponent (d j : ℕ) : ℤ := if j ∣ d then μ (d / j) else 0

private theorem exponent_trichotomy (d j : ℕ) :
    moebiusExponent d j = -1 ∨ moebiusExponent d j = 0 ∨ moebiusExponent d j = 1 := by
  by_cases h : j ∣ d
  · simpa [moebiusExponent, h] using moebius_values (d / j)
  · simp [moebiusExponent, h]

private theorem fCoeff_below {j i : ℕ} (hi : 0 < i) (hij : i < j) (e : ℤ) :
    factorCoeff R j e i = 0 := by
  have hdiv : ¬ j ∣ i := fun h => (not_le_of_gt hij) (Nat.le_of_dvd hi h)
  simp [factorCoeff, hi.ne', hij.ne, hdiv]

private theorem low_coeff_mul (a b c : S R) (n : ℕ)
    (h : ∀ i ≤ n, PowerSeries.coeff i b = PowerSeries.coeff i c) :
    PowerSeries.coeff n (a * b) = PowerSeries.coeff n (a * c) := by
  simp only [PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [h x.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega)]

private theorem remove_high_factors {n d : ℕ} {s : Finset ℕ}
    (hs : ∀ j ∈ s, n < j) (a : S R) :
    PowerSeries.coeff n (a * ∏ j ∈ s, (↑(eulerFactor R j ^ moebiusExponent d j) : S R)) =
      PowerSeries.coeff n a := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | insert j s hj ih =>
    have hjn := hs j (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hj, mul_left_comm, mul_comm]
    rw [low_coeff_mul _ _ 1 n (fun i hi => ?_), mul_one]
    exact ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)) a
    rw [coeff_zpow (by omega) (exponent_trichotomy d j)]
    rcases Nat.eq_zero_or_pos i with rfl | hip
    · simp [factorCoeff]
    · rw [PowerSeries.coeff_one, if_neg hip.ne', fCoeff_below hip (by omega)]

private def coefficientTerm (R : Type) [CommRing R] (n d : ℕ) (l : ℕ →₀ ℕ) (ε : ℤ) : R :=
    ∏ j ∈ Icc 1 n, factorCoeff R j (ε * moebiusExponent d j) (l j)

-- Only factors of degree at most n can contribute to the coefficient at n.
private theorem coeff_cyclotomic_sum {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) :
    (Polynomial.cyclotomic d R).coeff n = ∑ l ∈ (Icc 1 n).finsuppAntidiag n, coefficientTerm R n d l 1 := by
  have hnorm : (normalizedCyclotomic R d).coeff n = (Polynomial.cyclotomic d R).coeff n := by
    by_cases h : d = 1
    · subst d
      simp [normalizedCyclotomic, Polynomial.cyclotomic_one, Polynomial.coeff_sub, Polynomial.coeff_X,
        Polynomial.coeff_one, show 1 ≠ n by omega, show n ≠ 0 by omega]
    · simp [normalizedCyclotomic, h]
  rw [← hnorm, ← Polynomial.coeff_coe]
  rw [← coe_cycloUnit hd.ne', cyclo_moebius hd, Nat.prod_divisorsAntidiagonal' (fun a b => eulerFactor R b ^ μ a)]
  have heq : ∏ j ∈ d.divisors, eulerFactor R j ^ μ (d / j) =
      ∏ j ∈ Icc 1 (max n d), eulerFactor R j ^ moebiusExponent d j := by
    calc
      _ = ∏ j ∈ d.divisors, eulerFactor R j ^ moebiusExponent d j := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [moebiusExponent, (Nat.mem_divisors.mp hj).1]
      _ = _ := by
        apply Finset.prod_subset
        · intro j hj
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hj,
            (Nat.le_of_dvd hd (Nat.mem_divisors.mp hj).1).trans (le_max_right _ _)⟩
        · intro j hj hnot
          have hjd : ¬ j ∣ d := fun h => hnot (Nat.mem_divisors.mpr ⟨h, hd.ne'⟩)
          simp [moebiusExponent, hjd]
  rw [heq, Units.coe_prod]
  have hsub : Icc 1 n ⊆ Icc 1 (max n d) := fun j hj =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans (le_max_left _ _)⟩
  rw [← Finset.prod_sdiff hsub, mul_comm]
  rw [remove_high_factors (fun j hj => ?_), PowerSeries.coeff_prod]
  · apply Finset.sum_congr rfl
    intro l hl
    unfold coefficientTerm
    apply Finset.prod_congr rfl
    intro j hj
    simp only [one_mul]
    exact coeff_zpow (by have := (Finset.mem_Icc.mp hj).1; omega) (exponent_trichotomy d j) _
  · obtain ⟨hj, hnot⟩ := Finset.mem_sdiff.mp hj
    have hjpos := (Finset.mem_Icc.mp hj).1
    by_contra! hle
    exact hnot (Finset.mem_Icc.mpr ⟨hjpos, hle⟩)


private abbrev F := ZMod 2

private def oddPrimes (n : ℕ) : Finset ℕ := n.primesLE.erase 2

private theorem mem_oddPrimes {p n : ℕ} : p ∈ oddPrimes n ↔ p ≠ 2 ∧ p ≤ n ∧ p.Prime := by
  simp [oddPrimes, Nat.mem_primesLE, and_comm]

private theorem prime_sum_mono {m n : ℕ} (h : m ≤ n) :
    ∑ p ∈ oddPrimes m, p ≤ ∑ p ∈ oddPrimes n, p := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨h2, hle, hp⟩ := mem_oddPrimes.mp hp
    exact mem_oddPrimes.mpr ⟨h2, hle.trans h, hp⟩
  · intros; positivity

private theorem prime_sum_prime (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    2 * p ≤ ∑ q ∈ oddPrimes p, q := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p < 15
    · interval_cases p <;> first | decide | contradiction
    · obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (p / 2) (by omega)
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
      have hq_lt : q < p := by omega
      have hq7 : 7 ≤ q := by omega
      have hsub : insert p (oddPrimes q) ⊆ oddPrimes p := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact mem_oddPrimes.mpr ⟨by omega, le_rfl, hp⟩
        · obtain ⟨h2, hle, hpri⟩ := mem_oddPrimes.mp hr
          exact mem_oddPrimes.mpr ⟨h2, hle.trans hq_lt.le, hpri⟩
      have hnot : p ∉ oddPrimes q := fun hh => (not_le_of_gt hq_lt) (mem_oddPrimes.mp hh).2.1
      have hsum : ∑ r ∈ insert p (oddPrimes q), r ≤ ∑ r ∈ oddPrimes p, r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      rw [Finset.sum_insert hnot] at hsum
      have := ih q hq_lt hq hq7
      omega

private theorem odd_prime_sum_gt (n : ℕ) (hn : 5 ≤ n) : n < ∑ p ∈ oddPrimes n, p := by
  by_cases h : n < 14
  · interval_cases n <;> decide
  · obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
    have hsum := prime_sum_prime p hp (by omega)
    have hmono := prime_sum_mono (m := p) (n := n) (by omega)
    omega

private theorem sum_le_prod_of_two_le (s : Finset ℕ) (hs : ∀ a ∈ s, 2 ≤ a) :
    ∑ a ∈ s, a ≤ ∏ a ∈ s, a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha2 := hs a (Finset.mem_insert_self _ _)
    have hs2 := fun b hb => hs b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    by_cases he : s = ∅
    · simp [he]
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hb2 := hs2 b hb
    have hprod1 : ∀ x ∈ s, 1 ≤ x := fun x hx => (show 1 ≤ 2 by decide).trans (hs2 x hx)
    have hbprod : b ≤ ∏ x ∈ s, x := Finset.single_le_prod' hprod1 hb
    have hsum := ih hs2
    have hineq : a + (∏ x ∈ s, x) ≤ a * (∏ x ∈ s, x) := by
      nlinarith [Nat.zero_le ((a - 2) * ((∏ x ∈ s, x) - 2)),
        Nat.sub_add_cancel ha2, Nat.sub_add_cancel (hb2.trans hbprod)]
    omega

private theorem sum_prime_factors_le {j : ℕ} (hj : 0 < j) :
    ∑ p ∈ j.primeFactors, p ≤ j := by
  refine (sum_le_prod_of_two_le _ fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le).trans ?_
  exact Nat.le_of_dvd hj (Nat.prod_primeFactors_dvd j)

-- If all the odd primes were used, their sum would exceed the degree budget.
private theorem exists_unused_prime (n : ℕ) (hn : 5 ≤ n) (s : Finset ℕ)
    (hs : ∀ j ∈ s, 0 < j) (hsum : ∑ j ∈ s, j ≤ n) :
    ∃ p ∈ oddPrimes n, ∀ j ∈ s, ¬p ∣ j := by
  classical
  by_contra! h
  have hsum_le : ∑ p ∈ oddPrimes n, p ≤ ∑ j ∈ s, j := by
    calc
      _ ≤ ∑ p ∈ oddPrimes n, ∑ j ∈ s, if p ∣ j then p else 0 := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨j, hj, hjp⟩ := h p hp
        simpa [if_pos hjp] using
          (Finset.single_le_sum (f := fun a => if p ∣ a then p else 0)
            (fun a ha => Nat.zero_le _) hj)
      _ = ∑ j ∈ s, ∑ p ∈ oddPrimes n, if p ∣ j then p else 0 := Finset.sum_comm
      _ ≤ ∑ j ∈ s, j := by
        apply Finset.sum_le_sum
        intro j hj
        rw [← Finset.sum_filter]
        refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)).trans
          (sum_prime_factors_le (hs j hj))
        intro p hp
        obtain ⟨hp, hdvd⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨(mem_oddPrimes.mp hp).2.2, hdvd, (hs j hj).ne'⟩
  exact (not_lt_of_ge (hsum_le.trans hsum)) (odd_prime_sum_gt n hn)


private theorem exponent_mul_neg {d p j : ℕ} (hp : p.Prime) (hpd : ¬p ∣ d)
    (hpj : ¬p ∣ j) : moebiusExponent (d * p) j = - moebiusExponent d j := by
  have hcop := (hp.coprime_iff_not_dvd.mpr hpj).symm
  unfold moebiusExponent
  simp only [hcop.dvd_mul_right]
  split_ifs with h
  · have hdiv : d * p / j = d / j * p := by
      simpa only [mul_comm] using Nat.mul_div_assoc p h
    have hpd' : ¬p ∣ d / j := fun hd => hpd (hd.trans (Nat.div_dvd_of_dvd h))
    rw [hdiv, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hp.coprime_iff_not_dvd.mpr hpd').symm, ArithmeticFunction.moebius_apply_prime hp, mul_neg_one]
  · simp

private theorem exponent_square_zero {d p j : ℕ} (hp : p.Prime)
    (hpj : ¬p ∣ j) (hsq : p * p ∣ d) : moebiusExponent d j = 0 := by
  unfold moebiusExponent
  split_ifs with h
  · have hcop := (hp.coprime_iff_not_dvd.mpr hpj).symm
    have hcop' : j.Coprime (p * p) := by simpa only [pow_two] using hcop.pow_right 2
    have hd := (Nat.dvd_div_iff_mul_dvd h).mpr (hcop'.mul_dvd_of_dvd_of_dvd h hsq)
    exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      (fun hh => (Nat.squarefree_iff_prime_squarefree.mp hh p hp) hd)
  · rfl

private theorem coefficientTerm_mul_neg {R : Type} [CommRing R] {n d p : ℕ} {l : ℕ →₀ ℕ} (hp : p.Prime) (hpd : ¬p ∣ d)
    (hpj : ∀ j ∈ l.support, ¬p ∣ j) (ε : ℤ) :
    coefficientTerm R n (d * p) l ε = coefficientTerm R n d l (-ε) := by
  unfold coefficientTerm
  apply Finset.prod_congr rfl
  intro j hj
  by_cases hl : l j = 0
  · simp [factorCoeff, hl]
  · rw [exponent_mul_neg hp hpd (hpj j (Finsupp.mem_support_iff.mpr hl)), mul_neg, neg_mul]

private theorem coefficientTerm_square_zero {R : Type} [CommRing R] {n d p : ℕ} {l : ℕ →₀ ℕ} (hp : p.Prime) (hsq : p * p ∣ d)
    (hpj : ∀ j ∈ l.support, ¬p ∣ j) (hls : l.support ⊆ Icc 1 n)
    (hln : l.support.Nonempty) (ε : ℤ) : coefficientTerm R n d l ε = 0 := by
  obtain ⟨j, hj⟩ := hln
  apply Finset.prod_eq_zero (hls hj)
  rw [exponent_square_zero hp (hpj j hj) hsq, mul_zero]
  simp [factorCoeff, Finsupp.mem_support_iff.mp hj]

private def weightedTerm (R : Type) [CommRing R] (n m d : ℕ) (l : ℕ →₀ ℕ) : R :=
    (m / d : ℕ) * (coefficientTerm R n d l 1 + coefficientTerm R n d l (-1))

private theorem add_self_zero (x : F) : x + x = 0 := by
  rw [← two_mul, show (2 : F) = 0 by decide, zero_mul]

private theorem weightedTerm_pair {n m d p : ℕ} {l : ℕ →₀ ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpd : ¬p ∣ d) (hd0 : 0 < d)
    (hdp : d * p ∣ m) (hpj : ∀ j ∈ l.support, ¬p ∣ j) :
    weightedTerm F n m d l + weightedTerm F n m (d * p) l = 0 := by
  have hd : d ∣ m := (Nat.dvd_mul_right d p).trans hdp
  have hw : m / d = m / (d * p) * p := by
    apply Nat.mul_right_cancel hd0
    calc
      m / d * d = m := Nat.div_mul_cancel hd
      _ = m / (d * p) * (d * p) := (Nat.div_mul_cancel hdp).symm
      _ = _ := by ac_rfl
  have hpF : (p : F) = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    rw [hk, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : F) = 0 by decide, zero_mul, zero_add]
    rfl
  have hwF : ((m / d : ℕ) : F) = (m / (d * p) : ℕ) := by
    rw [hw, Nat.cast_mul, hpF, mul_one]
  have heq : weightedTerm F n m (d * p) l = weightedTerm F n m d l := by
    simp only [weightedTerm, coefficientTerm_mul_neg (l := l) hp hpd hpj, neg_neg, hwF]
    rw [add_comm (coefficientTerm F n d l (-1))]
  rw [heq, add_self_zero]

private def pairDivisor (p d : ℕ) : ℕ :=
    if p * p ∣ d then d else if p ∣ d then d / p else d * p

private theorem not_dvd_div_of_not_sq {p d : ℕ} (h : p ∣ d) (hsq : ¬p * p ∣ d) : ¬p ∣ d / p :=
  fun hdiv => hsq ((Nat.dvd_div_iff_mul_dvd h).mp hdiv)

private theorem not_sq_dvd_of_not_dvd {p d : ℕ} (h : ¬p ∣ d) : ¬p * p ∣ d :=
  fun hh => h ((Nat.dvd_mul_right p p).trans hh)

private theorem not_sq_dvd_mul_of_not_dvd {p d : ℕ} (hp : 0 < p) (h : ¬p ∣ d) : ¬p * p ∣ d * p :=
  fun hh => h ((Nat.mul_dvd_mul_iff_right hp).mp hh)

private theorem pairDivisor_mem {m p d : ℕ} (hp : p.Prime) (hpm : p ∣ m) (hd : d ∈ m.divisors) :
    pairDivisor p d ∈ m.divisors := by
  obtain ⟨hdiv, hm⟩ := Nat.mem_divisors.mp hd
  unfold pairDivisor
  split_ifs with hsq hpd
  · exact hd
  · exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hpd).trans hdiv, hm⟩
  · exact Nat.mem_divisors.mpr ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.mul_dvd_of_dvd_of_dvd hdiv hpm, hm⟩

private theorem pairDivisor_involutive {p : ℕ} (hp : p.Prime) (d : ℕ) :
    pairDivisor p (pairDivisor p d) = d := by
  by_cases hsq : p * p ∣ d
  · simp [pairDivisor, hsq]
  · by_cases hpd : p ∣ d
    · have hnot := not_dvd_div_of_not_sq hpd hsq
      simp [pairDivisor, hsq, hpd, hnot, not_sq_dvd_of_not_dvd hnot, Nat.div_mul_cancel hpd]
    · have hnot := not_sq_dvd_mul_of_not_dvd hp.pos hpd
      simp [pairDivisor, hsq, hpd, hnot, dvd_mul_left p d, Nat.mul_div_cancel d hp.pos]

private theorem pairDivisor_ne {p d : ℕ} (hp : p.Prime) (hd0 : 0 < d) (hsq : ¬p * p ∣ d) :
    pairDivisor p d ≠ d := by
  by_cases hpd : p ∣ d
  · simp only [pairDivisor, hsq, ↓reduceIte, hpd]
    exact (Nat.div_lt_self hd0 hp.one_lt).ne
  · simp only [pairDivisor, hsq, ↓reduceIte, hpd]
    nlinarith [hp.one_lt]

-- Multiplication by p pairs divisors with p-exponents zero and one.
-- Divisors with larger p-exponent already have zero contribution.
private theorem weightedTerm_sum {n m p : ℕ} {l : ℕ →₀ ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpm : p ∣ m) (hpj : ∀ j ∈ l.support, ¬p ∣ j)
    (hls : l.support ⊆ Icc 1 n) (hln : l.support.Nonempty) :
    ∑ d ∈ m.divisors, weightedTerm F n m d l = 0 := by
  have hsquare : ∀ d, p * p ∣ d → weightedTerm F n m d l = 0 := by
    intro d hd
    simp [weightedTerm, coefficientTerm_square_zero hp hd hpj hls hln]
  apply Finset.sum_involution (fun d _ => pairDivisor p d)
  · intro d hd
    by_cases hsq : p * p ∣ d
    · simp [pairDivisor, hsq, hsquare _ hsq]
    · by_cases hpd : p ∣ d
      · have hd0 : 0 < d / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) hpd) hp.pos
        have hdp : d / p * p ∣ m := by rw [Nat.div_mul_cancel hpd]; exact (Nat.mem_divisors.mp hd).1
        have hpair := weightedTerm_pair (n := n) hp hp2 (not_dvd_div_of_not_sq hpd hsq) hd0 hdp hpj
        rw [Nat.div_mul_cancel hpd, add_comm] at hpair
        simpa [pairDivisor, hsq, hpd] using hpair
      · have hdp : d * p ∣ m := (hp.coprime_iff_not_dvd.mpr hpd).symm.mul_dvd_of_dvd_of_dvd
          (Nat.mem_divisors.mp hd).1 hpm
        simpa [pairDivisor, hsq, hpd] using weightedTerm_pair hp hp2 hpd
          (Nat.pos_of_mem_divisors hd) hdp hpj
  · intro d hd hne
    exact pairDivisor_ne hp (Nat.pos_of_mem_divisors hd) (fun h => hne (hsquare _ h))
  · exact fun _ hd => pairDivisor_mem hp hpm hd
  · exact fun d _ => pairDivisor_involutive hp d
private theorem q_not_dvd_M {n q : ℕ} (hq : q.Prime) (hn : 0 < n) (hnq : n < q) :
    ¬q ∣ M n := by
  intro h
  rcases hq.dvd_mul.mp h with h | h
  · exact (not_le_of_gt hnq) (Nat.le_of_dvd hn h)
  · exact (not_le_of_gt hnq) (hq.dvd_primorial_iff.mp h)

private theorem weightedTerm_total_small {n : ℕ} (hn : 2 ≤ n) (hn5 : n < 5) :
    ∑ d ∈ (M n).divisors, ∑ l ∈ (Icc 1 n).finsuppAntidiag n, weightedTerm F n (M n) d l = 0 := by
  interval_cases n <;> with_unfolding_all rfl

private theorem weightedTerm_total {n : ℕ} (hn : 2 ≤ n) :
    ∑ d ∈ (M n).divisors, ∑ l ∈ (Icc 1 n).finsuppAntidiag n, weightedTerm F n (M n) d l = 0 := by
  by_cases hn5 : n < 5
  · exact weightedTerm_total_small hn hn5
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l hl
  obtain ⟨hl_sum, hl_support⟩ := Finset.mem_finsuppAntidiag.mp hl
  by_cases h : ∀ j ∈ l.support, j ≤ l j
  · have hl_nonempty : l.support.Nonempty := by
      by_contra! h_empty
      have hl_zero (j : ℕ) : l j = 0 := Finsupp.notMem_support_iff.mp (by simp [h_empty])
      simp only [hl_zero, Finset.sum_const_zero] at hl_sum
      omega
    have hl_supp_sum : ∑ j ∈ l.support, j ≤ n := by
      apply (Finset.sum_le_sum h).trans
      rw [← hl_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hl_support fun _ _ _ => Nat.zero_le _
    have hl_j_pos : ∀ j ∈ l.support, 0 < j := fun j hj => (Finset.mem_Icc.mp (hl_support hj)).1
    obtain ⟨p, hp, hpj⟩ := exists_unused_prime n (by omega) l.support hl_j_pos hl_supp_sum
    obtain ⟨hp2, hpn, hppri⟩ := mem_oddPrimes.mp hp
    have hpm : p ∣ M n := dvd_mul_of_dvd_right (hppri.dvd_primorial_iff.mpr hpn) n
    exact weightedTerm_sum hppri hp2 hpm hpj hl_support hl_nonempty
  · push Not at h
    obtain ⟨j, hj, hj_lt⟩ := h
    have hpart (d : ℕ) (ε : ℤ) : coefficientTerm F n d l ε = 0 := by
      apply Finset.prod_eq_zero (hl_support hj)
      exact fCoeff_below (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)) hj_lt _
    simp [weightedTerm, hpart]

private def numerator (n q : ℕ) : ℤ :=
    ∑ d ∈ (M n).divisors, ((M n / d : ℕ) : ℤ) *
      ((Polynomial.cyclotomic d ℤ).coeff n + (Polynomial.cyclotomic (d * q) ℤ).coeff n)

private theorem two_mul_value (n q : ℕ) : 2 * b n q = (numerator n q : ℚ) := by
  unfold b numerator
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_add]
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hd' : d ∣ M n := (Nat.mem_divisors.mp hd).1
  have hcast (k : ℕ) : ((Polynomial.cyclotomic k ℤ).coeff n : ℚ) =
      (Polynomial.cyclotomic k ℚ).coeff n := by
    rw [← Polynomial.map_cyclotomic k (Int.castRingHom ℚ), Polynomial.coeff_map]
    rfl
  simp only [hcast]
  have heq : ((M n / d : ℕ) : ℚ) * (d : ℚ) = (M n : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hd'
  rw [← heq]
  field_simp

-- The auxiliary prime is coprime to d and every j in the coefficient expansion.
-- Its only effect through degree n is to reverse the Möbius exponents.
private theorem weighted_coeffs (R : Type) [CommRing R] {n q : ℕ}
    (hn : 2 ≤ n) (hq : q.Prime) (hnq : n < q) :
    ∑ d ∈ (M n).divisors, ((M n / d : ℕ) : R) * ((Polynomial.cyclotomic d R).coeff n +
        (Polynomial.cyclotomic (d * q) R).coeff n) =
      ∑ d ∈ (M n).divisors, ∑ l ∈ (Icc 1 n).finsuppAntidiag n, weightedTerm R n (M n) d l := by
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos := Nat.pos_of_mem_divisors hd
  have hddiv := (Nat.mem_divisors.mp hd).1
  have hqd : ¬q ∣ d := fun h => q_not_dvd_M hq (by omega) hnq (h.trans hddiv)
  rw [coeff_cyclotomic_sum hn hdpos, coeff_cyclotomic_sum hn (Nat.mul_pos hdpos hq.pos),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  unfold weightedTerm
  rw [coefficientTerm_mul_neg hq hqd (fun j hj hqj => ?_) 1]
  have hj_mem := (Finset.mem_finsuppAntidiag.mp hl).2 hj
  exact (not_le_of_gt hnq) ((Nat.le_of_dvd (Finset.mem_Icc.mp hj_mem).1 hqj).trans
    (Finset.mem_Icc.mp hj_mem).2)

private theorem numerator_even {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (hnq : n < q) :
    (2 : ℤ) ∣ numerator n q := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (numerator n q) 2).mp
  unfold numerator
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_add]
  have hcast (k : ℕ) : ((Polynomial.cyclotomic k ℤ).coeff n : F) =
      (Polynomial.cyclotomic k F).coeff n := by
    rw [← Polynomial.map_cyclotomic k (Int.castRingHom F), Polynomial.coeff_map]
    rfl
  simp only [hcast]
  rw [weighted_coeffs F hn hq hnq]
  exact weightedTerm_total hn

private theorem integrality {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (hnq : n < q) :
    ∃ z : ℤ, b n q = (z : ℚ) := by
  obtain ⟨z, hz⟩ := numerator_even hn hq hnq
  refine ⟨z, ?_⟩
  have h := two_mul_value n q
  rw [hz] at h
  push_cast at h
  linarith only [h]

private theorem value_independent {n q r : ℕ} (hn : 2 ≤ n)
    (hq : q.Prime) (hr : r.Prime) (hnq : n < q) (hnr : n < r) : b n q = b n r := by
  have hqv := two_mul_value n q
  have hrv := two_mul_value n r
  unfold numerator at hqv hrv
  rw [weighted_coeffs ℤ hn hq hnq] at hqv
  rw [weighted_coeffs ℤ hn hr hnr] at hrv
  linarith only [hqv, hrv]

private theorem value_small_nonneg {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime)
    (hnq : n < q) (hn5 : n < 5) : 0 ≤ b n q := by
  have hval := two_mul_value n q
  unfold numerator at hval
  rw [weighted_coeffs ℤ hn hq hnq] at hval
  have hsmall : (∑ d ∈ (M n).divisors,
      ∑ l ∈ (Icc 1 n).finsuppAntidiag n, weightedTerm ℤ n (M n) d l) =
      (if n = 2 then 6 else if n = 3 then 12 else 32) := by
    interval_cases n <;> with_unfolding_all rfl
  rw [hsmall] at hval
  interval_cases n <;> norm_num at hval <;> linarith only [hval]

/-- Möller's nonnegativity conjecture for odd indices, with one prime above each index. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → Odd n → ∃ q : ℕ, q.Prime ∧ n < q ∧ 0 ≤ b n q

/-- Möller's nonnegativity conjecture for even indices, with one prime above each index. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → Even n → ∃ q : ℕ, q.Prime ∧ n < q ∧ 0 ≤ b n q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086811.main := by
  intro h1 h2 n q hn hq hnq
  refine ⟨integrality hn hq hnq, ?_⟩
  by_cases hn5 : n < 5
  · exact value_small_nonneg hn hq hnq hn5
  · obtain ⟨r, hr, hnr, hrnonneg⟩ : ∃ r : ℕ, r.Prime ∧ n < r ∧ 0 ≤ b n r := by
      rcases Nat.even_or_odd n with he | ho
      · have hn6 : 6 ≤ n := by obtain ⟨k, hk⟩ := he; omega
        exact h2 n hn6 he
      · exact h1 n (by omega) ho
    rwa [value_independent hn hq hr hnq hnr]

end OMA.R_oeis_a086811_R1
