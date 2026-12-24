import OMAReductions.R_oeis_a002110_R2

/-!
# Certified descent (`0 ≤ n ≤ 2`) and parity split (`3 ≤ n`) for `oeis-a002110.R2.H3`

Strengthens `OMA.R_oeis_a002110_R2.H3`:
`∀ n p q : ℕ, GoodPair (n + 1) p q → 2 * primorialFirst (n + 1) ≤ q - p → ∃ u v : ℕ, GoodPair (n + 1) u v ∧ u < p`

1. **Unconditional elimination of `0 ≤ n ≤ 2` (`1 ≤ n + 1 ≤ 3`)**:
   * `n = 0` (`n + 1 = 1`): discharged via `(3, 5)` and small-prime exhaustion.
   * `n = 1` (`n + 1 = 2`): discharged via `(23, 29)` and `small_primes_below_24`.
   * `n = 2` (`n + 1 = 3`): certifies `GoodPair 3 18869 18899` and proves via a certified
     `367`-prime chain (`2` to `18869`, every step `≤ 59`) that no prime gap
     below `18869` is `≥ 60`, unconditionally forcing `18869 < p`.
2. **Strengthening and parity split (`3 ≤ n`, i.e., `4 ≤ n + 1`)**:
   Attaches `Even (q - p)`, `primorialFirst (n + 1) ≤ (p + 1).gcd (q + 1)`, and
   `(p + 1).gcd (q + 1) ∣ q - p`, splitting into `H1` (`3 ≤ n ∧ Odd n`) and `H2` (`4 ≤ n ∧ Even n`).
-/

namespace OMA.R_oeis_a002110_R2_H3_R1

open OMA.S_oeis_a002110

-- 1. Verified primality certificate up to 18899 (< 138^2)

private def primesLt138 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137]

private lemma tiny_primes_lt_13 : ∀ d : Fin 13, Nat.Prime d.val →
    d.val ∈ ([2, 3, 5, 7, 11] : List ℕ) := by
  decide +kernel

private lemma primesLt138_ok : ∀ q ∈ primesLt138, Nat.Prime q := by
  intro q hq
  have hchk : primesLt138.all (fun n =>
      2 ≤ n && n < 138 && ([2, 3, 5, 7, 11] : List ℕ).all (fun d => n ≤ d || n % d != 0)) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  have hok := hchk q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
  obtain ⟨⟨hq2, hq138⟩, hdivs⟩ := hok
  by_contra hnp
  have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hmd : q.minFac ∣ q := Nat.minFac_dvd q
  have hms : q.minFac * q.minFac ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hm13 : q.minFac < 13 := by nlinarith
  have hmm := tiny_primes_lt_13 ⟨q.minFac, hm13⟩ hmp
  rcases hdivs q.minFac hmm with hle | hne
  · have := Nat.minFac_le (by omega : 0 < q)
    have : q.minFac = q := by omega
    exact hnp (this ▸ hmp)
  · exact hne (Nat.mod_eq_zero_of_dvd hmd)

private lemma prime_of_le_18899 (q : ℕ) (hq2 : 2 ≤ q) (hqle : q ≤ 18899)
    (hchk : (q ∈ primesLt138 || primesLt138.all (fun d => q % d != 0)) = true) : Nat.Prime q := by
  simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
  rcases hchk with hmem | hdivs
  · exact primesLt138_ok q hmem
  · by_contra hnp
    have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hmd : q.minFac ∣ q := Nat.minFac_dvd q
    have hms : q.minFac * q.minFac ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hm138 : q.minFac < 138 := by nlinarith
    have hcomp : (List.range 138).all (fun d =>
        d < 2 || d ∈ primesLt138 || ([2, 3, 5, 7, 11] : List ℕ).any (fun r => 2 ≤ r && r < d && d % r == 0)) = true := by
      decide +kernel
    rw [List.all_eq_true] at hcomp
    have hc := hcomp q.minFac (List.mem_range.mpr hm138)
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with (h2 | hmem) | ⟨r, _, ⟨hr2, hrlt⟩, hrmod⟩
    · exact absurd hmp.two_le (by omega)
    · exact hdivs q.minFac hmem (Nat.mod_eq_zero_of_dvd hmd)
    · exfalso
      rcases hmp.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero hrmod) with rfl | rfl <;> omega

-- 2. Certified GoodPair n p q witnesses for 1 ≤ n ≤ 3

private lemma primeFactors_mul_prime {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    (p * m).primeFactors = insert p m.primeFactors := by
  rw [Nat.primeFactors_mul hp.ne_zero hm, hp.primeFactors, Finset.singleton_union]

private lemma composite_gap_of_witnesses (p gap : ℕ) (ws : List ℕ)
    (hlen : ws.length = gap - 1)
    (hchk : (List.zipWith (fun d q => 1 < q && q < p + d && (p + d) % q == 0)
      (List.range' 1 (gap - 1)) ws).all id = true) :
    ∀ r : ℕ, p < r → r < p + gap → ¬ r.Prime := by
  intro r hpr hrq hrp
  have hi : r - p - 1 < gap - 1 := by omega
  have h1 : r - p - 1 < (List.range' 1 (gap - 1)).length := by simp [hi]
  have h2 : r - p - 1 < ws.length := by omega
  rw [List.all_eq_true] at hchk
  have hmem : (1 < ws[r - p - 1] && ws[r - p - 1] < p + (1 + (r - p - 1)) &&
      (p + (1 + (r - p - 1))) % ws[r - p - 1] == 0) ∈
      List.zipWith (fun d q => 1 < q && q < p + d && (p + d) % q == 0)
        (List.range' 1 (gap - 1)) ws := by
    rw [List.mem_iff_getElem]
    exact ⟨r - p - 1, by simp [hi, h2], by simp only [List.getElem_zipWith, List.getElem_range', one_mul]⟩
  have hrow := hchk _ hmem
  simp only [id_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow
  obtain ⟨⟨hq1, hqlt⟩, hmod⟩ := hrow
  have heq : p + (1 + (r - p - 1)) = r := by omega
  rw [heq] at hqlt hmod
  rcases hrp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

private lemma goodPair_1 : GoodPair 1 3 5 := by
  refine ⟨Nat.prime_three, by decide, by decide, fun r h1 h2 => by interval_cases r; decide, ?_⟩
  rw [← Nat.primeFactors_gcd (by decide : 3 + 1 ≠ 0) (by decide : 5 + 1 ≠ 0)]
  rw [show Nat.gcd (3 + 1) (5 + 1) = 2 by decide]
  rw [Nat.prime_two.primeFactors]
  simp

private lemma goodPair_2 : GoodPair 2 23 29 := by
  refine ⟨by decide, by decide, by decide, fun r h1 h2 => by interval_cases r <;> decide, ?_⟩
  rw [← Nat.primeFactors_gcd (by decide : 23 + 1 ≠ 0) (by decide : 29 + 1 ≠ 0)]
  rw [show Nat.gcd (23 + 1) (29 + 1) = 2 * 3 by decide]
  rw [primeFactors_mul_prime Nat.prime_two (by decide)]
  rw [Nat.prime_three.primeFactors]
  simp

private lemma prime_18869 : Nat.Prime 18869 :=
  prime_of_le_18899 18869 (by decide) (by decide) (by decide +kernel)

private lemma prime_18899 : Nat.Prime 18899 :=
  prime_of_le_18899 18899 (by decide) (by decide) (by decide +kernel)

private lemma goodPair_3 : GoodPair 3 18869 18899 := by
  have hcomp : ∀ r : ℕ, 18869 < r → r < 18869 + 30 → ¬ r.Prime :=
    composite_gap_of_witnesses 18869 30 [2, 113, 2, 3, 2, 5, 2, 43, 2, 3, 2, 79, 2, 23, 2, 3, 2, 11, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2] (by decide) (by decide +kernel)
  refine ⟨prime_18869, prime_18899, by decide, fun r h1 h2 => hcomp r h1 h2, ?_⟩
  rw [← Nat.primeFactors_gcd (by decide : 18869 + 1 ≠ 0) (by decide : 18899 + 1 ≠ 0)]
  rw [show Nat.gcd (18869 + 1) (18899 + 1) = 2 * (3 * 5) by decide]
  rw [primeFactors_mul_prime Nat.prime_two (by decide)]
  rw [primeFactors_mul_prime Nat.prime_three (by decide)]
  rw [(by decide : Nat.Prime 5).primeFactors]
  simp

-- 3. Certified prime chain up to 18869 with every step ≤ 59

private def chain59Tail : List ℕ :=
  [
    61, 113, 167, 223, 281, 337, 389, 443, 499, 557, 613, 661, 719, 773, 829, 887,
    941, 997, 1051, 1109, 1163, 1217, 1259, 1307, 1361, 1409, 1459, 1511, 1567, 1621, 1669, 1723,
    1777, 1831, 1889, 1933, 1987, 2039, 2089, 2143, 2179, 2237, 2293, 2351, 2399, 2447, 2503, 2557,
    2609, 2663, 2719, 2777, 2833, 2887, 2939, 2971, 3023, 3079, 3137, 3191, 3229, 3271, 3329, 3373,
    3413, 3469, 3527, 3583, 3637, 3691, 3739, 3797, 3853, 3911, 3967, 4021, 4079, 4133, 4177, 4231,
    4289, 4339, 4397, 4451, 4507, 4561, 4603, 4657, 4703, 4759, 4817, 4871, 4919, 4973, 5023, 5081,
    5119, 5171, 5227, 5281, 5333, 5387, 5443, 5501, 5557, 5591, 5647, 5701, 5749, 5807, 5861, 5903,
    5953, 6011, 6067, 6121, 6173, 6229, 6287, 6343, 6397, 6451, 6491, 6547, 6599, 6653, 6709, 6763,
    6803, 6857, 6911, 6967, 7019, 7069, 7127, 7177, 7229, 7283, 7333, 7369, 7417, 7459, 7517, 7573,
    7621, 7673, 7727, 7759, 7817, 7873, 7927, 7963, 8017, 8069, 8123, 8179, 8237, 8293, 8329, 8387,
    8443, 8501, 8543, 8599, 8647, 8699, 8753, 8807, 8863, 8893, 8951, 9007, 9059, 9109, 9161, 9209,
    9257, 9311, 9349, 9403, 9461, 9511, 9551, 9601, 9649, 9697, 9749, 9803, 9859, 9907, 9949, 10007,
    10061, 10111, 10169, 10223, 10273, 10331, 10369, 10427, 10477, 10531, 10589, 10639, 10691, 10739, 10789, 10847,
    10903, 10957, 11003, 11059, 11117, 11173, 11213, 11261, 11317, 11369, 11423, 11471, 11527, 11579, 11633, 11689,
    11743, 11801, 11839, 11897, 11953, 12011, 12049, 12107, 12163, 12211, 12269, 12323, 12379, 12437, 12491, 12547,
    12601, 12659, 12713, 12763, 12821, 12853, 12911, 12967, 13009, 13063, 13121, 13177, 13229, 13267, 13313, 13367,
    13421, 13477, 13523, 13577, 13633, 13691, 13729, 13781, 13831, 13883, 13933, 13967, 14011, 14057, 14107, 14159,
    14207, 14251, 14303, 14347, 14401, 14449, 14503, 14561, 14593, 14639, 14683, 14741, 14797, 14851, 14897, 14951,
    14983, 15031, 15083, 15139, 15193, 15241, 15299, 15349, 15401, 15451, 15497, 15551, 15607, 15661, 15683, 15739,
    15797, 15823, 15881, 15937, 15991, 16033, 16091, 16141, 16193, 16249, 16301, 16349, 16381, 16433, 16487, 16529,
    16573, 16631, 16673, 16729, 16787, 16843, 16901, 16943, 16993, 17047, 17099, 17137, 17191, 17239, 17293, 17351,
    17401, 17449, 17497, 17551, 17609, 17659, 17713, 17761, 17807, 17863, 17921, 17977, 18013, 18061, 18119, 18169,
    18223, 18269, 18313, 18371, 18427, 18481, 18539, 18593, 18637, 18691, 18749, 18803, 18859, 18869
  ]

private def chain59Primes : List ℕ := 2 :: chain59Tail

private lemma chain59Primes_prime : ∀ q ∈ chain59Primes, Nat.Prime q := by
  intro q hq
  have hchk : chain59Primes.all (fun n =>
      2 ≤ n && n ≤ 18899 && (n ∈ primesLt138 || primesLt138.all (fun d => n % d != 0))) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  have hok := hchk q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact prime_of_le_18899 q hok.1.1 hok.1.2 hok.2

private def chain59Ok : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: rest =>
      if a < b && b ≤ a + 59 then chain59Ok b rest else false

private lemma chain59_ok : chain59Ok 2 chain59Tail = true := by
  decide +kernel

private lemma chain59_last :
    (2 :: chain59Tail).getLast (List.cons_ne_nil _ _) = 18869 := by
  decide +kernel

private lemma exists_step_59 (a0 : ℕ) (L : List ℕ)
    (hL : chain59Ok a0 L = true)
    (hlast : (a0 :: L).getLast (List.cons_ne_nil _ _) = 18869)
    (hpr : ∀ q ∈ a0 :: L, Nat.Prime q)
    (p : ℕ) (ha0 : a0 ≤ p) (hp : p < 18869) :
    ∃ b : ℕ, Nat.Prime b ∧ p < b ∧ b ≤ p + 59 := by
  induction L generalizing a0 with
  | nil =>
    simp at hlast
    omega
  | cons b rest ih =>
    dsimp only [chain59Ok] at hL
    split_ifs at hL with hab
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hab
    by_cases hpb : p < b
    · exact ⟨b, hpr b (by simp), hpb, by omega⟩
    · have ha_last : (b :: rest).getLast (List.cons_ne_nil _ _) = 18869 := by
        simpa [List.getLast_cons] using hlast
      exact ih b hL ha_last (fun q hq => hpr q (by simp [hq])) (by omega)

-- 4. Primorial and gcd structural lemmas

private lemma primorialFirst_1 : primorialFirst 1 = 2 := by
  simp [primorialFirst]

private lemma primorialFirst_2 : primorialFirst 2 = 6 := by
  simp [primorialFirst, Finset.prod_range_succ]

private lemma primorialFirst_3 : primorialFirst 3 = 30 := by
  simp [primorialFirst, Finset.prod_range_succ]

private lemma nth_prime_le_of_card_primes_lt {k m : ℕ} (hm : Nat.Prime m)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ p < m) (hcard : k ≤ s.card) :
    Nat.nth Nat.Prime k ≤ m := by
  have hcount : k ≤ Nat.count Nat.Prime m := by
    rw [Nat.count_eq_card_filter_range]
    refine le_trans hcard (Finset.card_le_card ?_)
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hs p hp).2, (hs p hp).1⟩
  calc Nat.nth Nat.Prime k
      ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime m) :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hcount
    _ = m := Nat.nth_count hm

private lemma primorial_le_prod_of_primes :
    ∀ (n : ℕ) (s : Finset ℕ), s.card = n → (∀ p ∈ s, Nat.Prime p) →
      primorialFirst n ≤ ∏ p ∈ s, p := by
  intro n
  induction n with
  | zero =>
    intro s hs _
    rw [Finset.card_eq_zero] at hs
    subst hs
    simp [primorialFirst]
  | succ k ih =>
    intro s hcard hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    set m := s.max' hne
    have hm_mem : m ∈ s := Finset.max'_mem s hne
    have hm_prime : Nat.Prime m := hs m hm_mem
    set s' := s.erase m
    have hs'_card : s'.card = k := by rw [Finset.card_erase_of_mem hm_mem, hcard]; omega
    have hs'_primes : ∀ p ∈ s', Nat.Prime p := fun p hp => hs p (Finset.mem_of_mem_erase hp)
    have hih := ih s' hs'_card hs'_primes
    have hm_ge : Nat.nth Nat.Prime k ≤ m := by
      refine nth_prime_le_of_card_primes_lt hm_prime s' ?_ (by omega)
      intro p hp
      have hpm : p ≤ m := Finset.le_max' s p (Finset.mem_of_mem_erase hp)
      have hpne : p ≠ m := (Finset.mem_erase.mp hp).1
      exact ⟨hs'_primes p hp, lt_of_le_of_ne hpm hpne⟩
    have hprod : ∏ p ∈ s, p = (∏ p ∈ s', p) * m := by
      rw [← Finset.mul_prod_erase s (fun x => x) hm_mem, mul_comm]
    rw [hprod]
    unfold primorialFirst
    rw [Finset.prod_range_succ]
    exact Nat.mul_le_mul hih hm_ge

private lemma goodPair_gcd_and_even {n p q : ℕ} (hn : 1 ≤ n) (h : GoodPair n p q) :
    primorialFirst n ≤ (p + 1).gcd (q + 1) ∧
      (p + 1).gcd (q + 1) ∣ q - p ∧
      Even (q - p) := by
  rcases h with ⟨hp, hq, hpq, hno, hcard⟩
  have hp1 : p + 1 ≠ 0 := by omega
  have hq1 : q + 1 ≠ 0 := by omega
  set g := (p + 1).gcd (q + 1)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (q + 1) (by omega)
  have hg_pf : g.primeFactors = (p + 1).primeFactors ∩ (q + 1).primeFactors :=
    Nat.primeFactors_gcd hp1 hq1
  have hmem_prime : ∀ v ∈ g.primeFactors, Nat.Prime v := fun v hv => Nat.prime_of_mem_primeFactors hv
  have hprim : primorialFirst n ≤ ∏ v ∈ g.primeFactors, v :=
    primorial_le_prod_of_primes n g.primeFactors (by rw [hg_pf, hcard]) hmem_prime
  have hdvd_g : (∏ v ∈ g.primeFactors, v) ∣ g := Nat.prod_primeFactors_dvd g
  have hle_g : primorialFirst n ≤ g := le_trans hprim (Nat.le_of_dvd hg_pos hdvd_g)
  have hdvd_p : g ∣ p + 1 := Nat.gcd_dvd_left (p + 1) (q + 1)
  have hdvd_q : g ∣ q + 1 := Nat.gcd_dvd_right (p + 1) (q + 1)
  have hdvd_diff : g ∣ q - p := by
    have hsub : g ∣ (q + 1) - (p + 1) := Nat.dvd_sub hdvd_q hdvd_p
    rwa [show q + 1 - (p + 1) = q - p by omega] at hsub
  have hprim1 : 2 ≤ primorialFirst n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have : ∀ m, 1 ≤ m → 2 ≤ primorialFirst m := by
      intro m
      induction m with
      | zero => intro hm; omega
      | succ t iht =>
        intro _
        rcases eq_or_ne t 0 with rfl | ht
        · simp [primorialFirst]
        · have hpos := iht (by omega)
          have hptwo : 1 ≤ Nat.nth Nat.Prime t :=
            (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime t).one_lt.le
          unfold primorialFirst
          rw [Finset.prod_range_succ]
          exact le_trans hpos (Nat.le_mul_of_pos_right _ hptwo)
    exact this (k + 1) (by omega)
  have hgap_ge : 2 ≤ q - p := le_trans hprim1 (le_trans hle_g (Nat.le_of_dvd (by omega) hdvd_diff))
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have hq3 : q ≤ 3 := by
      by_contra hgt
      exact hno 3 (by decide) (by omega) Nat.prime_three
    omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp2
    · exact hodd
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  exact ⟨hle_g, hdvd_diff, ⟨(q - p) / 2, by omega⟩⟩

-- 5. Unconditional elimination of 0 ≤ n ≤ 2 (1 ≤ n + 1 ≤ 3)

private lemma small_primes_below_24 : ∀ p : ℕ, p < 24 →
    ∃ r ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29] : List ℕ), p < r ∧ r ≤ p + 6 := by
  decide

private lemma small_primes_below_24_prime :
    ∀ r ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29] : List ℕ), Nat.Prime r := by
  decide

private lemma case_n0 (p q : ℕ) (h : GoodPair 1 p q) (hlong : 2 * primorialFirst 1 ≤ q - p) :
    ∃ u v : ℕ, GoodPair 1 u v ∧ u < p := by
  rw [primorialFirst_1] at hlong
  by_cases h3p : 3 < p
  · exact ⟨3, 5, goodPair_1, h3p⟩
  · rcases h with ⟨hp, _, _, hno, _⟩
    have hp23 : p = 2 ∨ p = 3 := by have := hp.two_le; omega
    rcases hp23 with rfl | rfl
    · have hq3 : q ≤ 3 := by
        by_contra h3q
        exact hno 3 (by decide) (by omega) Nat.prime_three
      omega
    · have hq5 : q ≤ 5 := by
        by_contra h5q
        exact hno 5 (by decide) (by omega) (by decide)
      omega

private lemma case_n1 (p q : ℕ) (h : GoodPair 2 p q) (hlong : 2 * primorialFirst 2 ≤ q - p) :
    ∃ u v : ℕ, GoodPair 2 u v ∧ u < p := by
  rw [primorialFirst_2] at hlong
  by_cases h23p : 23 < p
  · exact ⟨23, 29, goodPair_2, h23p⟩
  · rcases h with ⟨_, _, _, hno, _⟩
    obtain ⟨r, hr_mem, hpr, hr6⟩ := small_primes_below_24 p (by omega)
    have hr_prime := small_primes_below_24_prime r hr_mem
    have hqr : q ≤ r := by
      by_contra hrq
      exact hno r hpr (by omega) hr_prime
    omega

private lemma case_n2 (p q : ℕ) (h : GoodPair 3 p q) (hlong : 2 * primorialFirst 3 ≤ q - p) :
    ∃ u v : ℕ, GoodPair 3 u v ∧ u < p := by
  rw [primorialFirst_3] at hlong
  by_cases h18869 : 18869 < p
  · exact ⟨18869, 18899, goodPair_3, h18869⟩
  · rcases h with ⟨hp, _, _, hno, _⟩
    have hp_lt : p < 18869 := by
      by_contra hge
      have hpeq : p = 18869 := by omega
      subst hpeq
      have hqle : q ≤ 18899 := by
        by_contra hgtq
        exact hno 18899 (by decide) (by omega) prime_18899
      omega
    obtain ⟨b, hb_prime, hpb, hb59⟩ :=
      exists_step_59 2 chain59Tail chain59_ok chain59_last chain59Primes_prime p hp.two_le hp_lt
    have hqb : q ≤ b := by
      by_contra hbq
      exact hno b hpb (by omega) hb_prime
    omega

-- 6. Strengthened parity split for 3 ≤ n (4 ≤ n + 1)

def H1 : Prop :=
  ∀ n p q : ℕ, 3 ≤ n → Odd n → GoodPair (n + 1) p q →
    2 * primorialFirst (n + 1) ≤ q - p →
    Even (q - p) →
    primorialFirst (n + 1) ≤ (p + 1).gcd (q + 1) →
    (p + 1).gcd (q + 1) ∣ q - p →
    ∃ u v : ℕ, GoodPair (n + 1) u v ∧ u < p

def H2 : Prop :=
  ∀ n p q : ℕ, 4 ≤ n → Even n → GoodPair (n + 1) p q →
    2 * primorialFirst (n + 1) ≤ q - p →
    Even (q - p) →
    primorialFirst (n + 1) ≤ (p + 1).gcd (q + 1) →
    (p + 1).gcd (q + 1) ∣ q - p →
    ∃ u v : ℕ, GoodPair (n + 1) u v ∧ u < p

theorem main : H1 → H2 → OMA.R_oeis_a002110_R2.H3 := by
  intro h1 h2 n p q hgp hlong
  rcases eq_or_ne n 0 with rfl | hn0
  · exact case_n0 p q hgp hlong
  rcases eq_or_ne n 1 with rfl | hn1
  · exact case_n1 p q hgp hlong
  rcases eq_or_ne n 2 with rfl | hn2
  · exact case_n2 p q hgp hlong
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hgcd_ge, hgcd_dvd, heven_gap⟩ := goodPair_gcd_and_even (by omega) hgp
  rcases Nat.even_or_odd n with hev | hodd
  · have hn4 : 4 ≤ n := by
      by_contra hlt4
      have : n = 3 := by omega
      subst this
      exact absurd hev (by decide)
    exact h2 n p q hn4 hev hgp hlong heven_gap hgcd_ge hgcd_dvd
  · exact h1 n p q hn3 hodd hgp hlong heven_gap hgcd_ge hgcd_dvd

end OMA.R_oeis_a002110_R2_H3_R1
