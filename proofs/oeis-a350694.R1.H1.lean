import OMAReductions.R_oeis_a350694_R1
import Mathlib

open OMA.S_oeis_a350694

-- Trial division by a verified list of small primes follows the proof by @caa1982
-- in GoldbachConjecture.goldbach.R2.H1.
private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97]

private lemma smallPrimes_spec :
    (∀ p ∈ smallPrimes, p.Prime) ∧ (∀ p : ℕ, p < 101 → p.Prime → p ∈ smallPrimes) := by
  decide +kernel

private def primeFlag (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all fun d => decide (n < d * d) || decide (n % d ≠ 0)

private lemma primeFlag_iff {n : ℕ} (hn : n < 101 ^ 2) : primeFlag n = true ↔ n.Prime := by
  simp only [primeFlag, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hn2, hdiv⟩
    by_contra hnp
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hsq : n.minFac * n.minFac ≤ n := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hlt : n.minFac < 101 := by
      by_contra! h
      have := Nat.mul_le_mul h h
      norm_num at this hn
      omega
    have hm := smallPrimes_spec.2 _ hlt hp
    exact ((hdiv _ hm).resolve_left (not_lt_of_ge hsq))
      (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun d hd => or_iff_not_imp_left.mpr fun h => ?_⟩
    have hds := Nat.le_sqrt.mpr (le_of_not_gt h)
    have hd2 := (smallPrimes_spec.1 d hd).two_le
    exact fun hmod => (Nat.prime_def_le_sqrt.mp hp).2 d hd2 hds (Nat.dvd_of_mod_eq_zero hmod)

private def hasTerm (n : ℕ) : Bool :=
  smallPrimes.any fun q => smallPrimes.any fun p =>
    let r := n - p * q
    decide (p ≤ q) && primeFlag r && primeFlag (p + q + r)

private lemma hasTerm_sound {n : ℕ} (hn : n ≤ 10000) (h : hasTerm n = true) : IsTerm n := by
  simp only [hasTerm, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨q, hq, p, hp, ⟨-, hr⟩, hs⟩ := h
  have hp' := smallPrimes_spec.1 p hp
  have hq' := smallPrimes_spec.1 q hq
  have hr' := (primeFlag_iff (n := n - p * q) (by omega)).mp hr
  have hnr : n = p * q + (n - p * q) := by
    have := hr'.two_le
    omega
  have hsum : p + q + (n - p * q) < 101 ^ 2 := by
    have := add_le_mul hp'.two_le hq'.two_le
    omega
  exact ⟨p, q, _, hp', hq', hr', (primeFlag_iff hsum).mp hs, hnr⟩

-- For n at most 60, both factors in any representation are at most 30.
private lemma hasTerm_complete_small {n : ℕ} (hn : n ≤ 60) (h : IsTerm n) : hasTerm n = true := by
  obtain ⟨p, q, r, hp, hq, hr, hs, he⟩ := h
  have ordered (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b)
      (hsum : (a + b + r).Prime) (heq : n = a * b + r) : hasTerm n = true := by
    have ha_lt : a < 101 := by
      have := Nat.mul_le_mul_left a hb.two_le
      omega
    have hb_lt : b < 101 := by
      have := Nat.mul_le_mul_right b ha.two_le
      omega
    have hr_lt : r < 101 ^ 2 := by omega
    have hsum_lt : a + b + r < 101 ^ 2 := by
      have := add_le_mul ha.two_le hb.two_le
      omega
    have heq' : n - a * b = r := by omega
    simp only [hasTerm, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨b, smallPrimes_spec.2 _ hb_lt hb, a, smallPrimes_spec.2 _ ha_lt ha, ?_⟩
    rw [heq']
    exact ⟨⟨hab, (primeFlag_iff hr_lt).mpr hr⟩, (primeFlag_iff hsum_lt).mpr hsum⟩
  rcases le_total p q with hpq | hqp
  · exact ordered p q hp hq hpq hs he
  · exact ordered q p hq hp hqp (by simpa only [Nat.add_comm q p] using hs)
      (by simpa only [Nat.mul_comm q p] using he)

private def exceptions : List ℕ := [2, 4, 6, 10, 12, 30, 48, 60]

private lemma exception_properties : ∀ n ∈ exceptions, 0 < n ∧ Even n ∧ n ≤ 60 := by
  decide +kernel

private def testEven (k : ℕ) : Bool := hasTerm (2 * k) == !(exceptions.contains (2 * k))

private def checkBlock (block : ℕ) : Bool := (List.range' (1 + 100 * block) 100).all testEven

set_option maxHeartbeats 0 in
private lemma checkBlock_correct (block : ℕ) (hb : block < 50) : checkBlock block = true := by
  interval_cases block <;> decide +kernel

private lemma hasTerm_eq {n : ℕ} (hn : n ≤ 10000) (h0 : 0 < n) (he : Even n) :
    hasTerm n = !(exceptions.contains n) := by
  obtain ⟨k, hk⟩ := he
  have hnk : n = 2 * k := by omega
  have hb := checkBlock_correct ((k - 1) / 100) (by omega)
  have hk_mem : k ∈ List.range' (1 + 100 * ((k - 1) / 100)) 100 :=
    List.mem_range'_1.mpr (by omega)
  rw [hnk]
  exact beq_iff_eq.mp (List.all_eq_true.mp hb k hk_mem)

theorem OMA.solution : OMA.R_oeis_a350694_R1.H1 := by
  intro n hn
  have hmem : n ∈ exceptions ↔ n ∈ ({2, 4, 6, 10, 12, 30, 48, 60} : Set ℕ) := by
    simp [exceptions]
  rw [← hmem]
  constructor
  · rintro ⟨h0, he, hnt⟩
    by_contra hm
    have hf : exceptions.contains n = false := Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hm)
    have ht : hasTerm n = true := by simpa only [hf, Bool.not_false] using hasTerm_eq hn h0 he
    exact hnt (hasTerm_sound hn ht)
  · intro hm
    obtain ⟨h0, he, h60⟩ := exception_properties n hm
    refine ⟨h0, he, fun ht => ?_⟩
    have hf : exceptions.contains n = true := List.contains_iff_mem.mpr hm
    have hfalse : hasTerm n = false := by simpa only [hf, Bool.not_true] using hasTerm_eq hn h0 he
    rw [hasTerm_complete_small h60 ht] at hfalse
    cases hfalse
