import OMAReductions.R_oeis_a376338_R1_H2_R4_H2_R1_H1_R1

-- Reduction target: https://lefttosolve.com/p/oeis-a376338.R1.H2.R4.H2.R1.H1.R1.H1

/-!
Strengthen the prime-support bound for companions divisible by three.
Coprimality with the totient gives additional exclusions when the companion
is divisible by five. Exact product certificates below 4000 and a uniform
bound for all larger factors yield two separate support bounds.
-/

namespace OMA.R_oeis_a376338_R1_H2_R4_H2_R1_H1_R1_H1_R1

private def factor (q : ℕ) : ℚ := 1 - (q : ℚ)⁻¹

private theorem factor_nonneg (q : ℕ) : 0 ≤ factor q := by
  by_cases h : q = 0
  · simp [factor, h]
  · have hq : (1 : ℚ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero h
    have hpos : (0 : ℚ) < q := by linarith
    have hi : (1 : ℚ) / q ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using hq)
    simpa [factor, one_div] using sub_nonneg.mpr hi

private theorem factor_le_one (q : ℕ) : factor q ≤ 1 :=
  sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg q))

private theorem factor_lower {q : ℕ} (hq : 4000 ≤ q) :
    (3999 / 4000 : ℚ) ≤ factor q := by
  have hcast : (4000 : ℚ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℚ) < q := by linarith
  have hi : (1 : ℚ) / q ≤ 1 / 4000 := (div_le_iff₀ hpos).2 (by linarith)
  unfold factor
  rw [← one_div]
  linarith

private def trialDivisors : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def eligible (withFive : Bool) (q : ℕ) : Prop :=
  3 ≤ q ∧ q % 2 = 1 ∧ q % 3 ≠ 1 ∧ q % 7 ≠ 1 ∧
    ((withFive = true ∧ q % 5 ≠ 1) ∨ (withFive = false ∧ q ≠ 5)) ∧
    trialDivisors.all (fun d => decide (q ≤ d ∨ q % d ≠ 0)) = true

private instance (withFive : Bool) (q : ℕ) : Decidable (eligible withFive q) := by
  unfold eligible
  infer_instance

/-- Admissible primes grouped into intervals of length 250. -/
private def primeBlock (withFive : Bool) : Fin 16 → List ℕ :=
  if withFive then
    ![
      [3, 5, 17, 23, 47, 53, 59, 83, 89, 107, 137, 149, 167, 173, 179, 227, 233],
      [257, 263, 269, 293, 317, 347, 353, 359, 383, 389, 419, 443, 467, 479],
      [503, 509, 557, 563, 569, 587, 593, 599, 647, 653, 677, 683, 719],
      [773, 797, 809, 839, 857, 863, 887, 929, 947, 977, 983],
      [1013, 1019, 1049, 1097, 1103, 1109, 1187, 1193, 1217, 1223, 1229],
      [1259, 1277, 1283, 1307, 1319, 1367, 1409, 1427, 1433, 1439, 1487, 1493],
      [1523, 1553, 1559, 1607, 1613, 1619, 1637, 1697, 1733],
      [1787, 1823, 1847, 1889, 1907, 1913, 1949, 1973, 1979, 1997],
      [2027, 2039, 2063, 2069, 2099, 2153, 2207, 2237, 2243],
      [2267, 2273, 2309, 2333, 2357, 2393, 2399, 2417, 2447, 2459, 2477],
      [2543, 2579, 2609, 2657, 2663, 2687, 2693, 2699, 2729],
      [2753, 2777, 2789, 2819, 2837, 2879, 2897, 2903, 2909, 2939, 2957, 2963, 2999],
      [3023, 3083, 3089, 3119, 3167, 3203, 3209],
      [3257, 3299, 3323, 3329, 3359, 3407, 3413, 3449, 3467],
      [3527, 3533, 3539, 3593, 3617, 3623, 3659, 3677, 3719],
      [3779, 3797, 3803, 3833, 3863, 3917, 3923, 3929, 3947, 3989]
    ]
  else
    ![
      [3, 11, 17, 23, 41, 47, 53, 59, 83, 89, 101, 107, 131, 137, 149, 167, 173, 179, 191, 227, 233],
      [251, 257, 263, 269, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 461, 467, 479],
      [503, 509, 521, 557, 563, 569, 587, 593, 599, 641, 647, 653, 677, 683, 719],
      [761, 773, 797, 809, 821, 839, 857, 863, 881, 887, 929, 941, 947, 971, 977, 983],
      [1013, 1019, 1031, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1181, 1187, 1193, 1217, 1223, 1229],
      [1259, 1277, 1283, 1301, 1307, 1319, 1361, 1367, 1409, 1427, 1433, 1439, 1451, 1481, 1487, 1493],
      [1511, 1523, 1553, 1559, 1571, 1601, 1607, 1613, 1619, 1637, 1697, 1721, 1733],
      [1787, 1811, 1823, 1847, 1871, 1889, 1901, 1907, 1913, 1931, 1949, 1973, 1979, 1997],
      [2027, 2039, 2063, 2069, 2081, 2099, 2111, 2141, 2153, 2207, 2237, 2243],
      [2267, 2273, 2309, 2333, 2351, 2357, 2393, 2399, 2411, 2417, 2441, 2447, 2459, 2477],
      [2531, 2543, 2579, 2609, 2621, 2657, 2663, 2687, 2693, 2699, 2711, 2729, 2741],
      [2753, 2777, 2789, 2819, 2837, 2861, 2879, 2897, 2903, 2909, 2939, 2957, 2963, 2999],
      [3023, 3041, 3083, 3089, 3119, 3167, 3191, 3203, 3209],
      [3251, 3257, 3299, 3323, 3329, 3359, 3371, 3407, 3413, 3449, 3461, 3467, 3491],
      [3527, 3533, 3539, 3581, 3593, 3617, 3623, 3659, 3671, 3677, 3701, 3719],
      [3761, 3779, 3797, 3803, 3821, 3833, 3863, 3881, 3911, 3917, 3923, 3929, 3947, 3989]
    ]

private def blockBound (withFive : Bool) (i : Fin 16) : ℚ :=
  (if withFive then
    (![42133, 96021, 97846, 98746, 99026, 99127, 99443, 99476, 99576, 99537, 99660, 99549, 99776, 99732, 99750, 99742] : Fin 16 → ℚ) i
  else
    (![45655, 94667, 97506, 98179, 98577, 98843, 99194, 99264, 99435, 99413, 99510, 99514, 99712, 99615, 99668, 99638] : Fin 16 → ℚ) i) / 100000

private def screenedBlock (withFive : Bool) (i : Fin 16) : List ℕ :=
  ((List.range 250).map fun j => i.val * 250 + j).filter fun q => decide (eligible withFive q)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem block_sieve (withFive : Bool) (i : Fin 16) :
    screenedBlock withFive i = primeBlock withFive i := by
  cases withFive <;> fin_cases i <;> decide +kernel

private def allCandidates (withFive : Bool) : List ℕ :=
  (List.ofFn (primeBlock withFive)).flatten

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem all_nodup (withFive : Bool) : (allCandidates withFive).Nodup := by
  cases withFive <;> decide +kernel

private theorem small_prime_covered (withFive : Bool) {q : ℕ} (hq : q < 4000)
    (hel : eligible withFive q) : q ∈ allCandidates withFive := by
  let i : Fin 16 := ⟨q / 250, by omega⟩
  let j : Fin 250 := ⟨q % 250, by omega⟩
  have hq' : i.val * 250 + j.val = q := by dsimp [i, j]; omega
  have hc : q ∈ screenedBlock withFive i := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, hq'⟩, decide_eq_true hel⟩
  rw [block_sieve] at hc
  exact List.mem_flatten_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩) hc

private def listProduct (qs : List ℕ) : ℚ := (qs.map factor).prod

private theorem listProduct_append (qs rs : List ℕ) :
    listProduct (qs ++ rs) = listProduct qs * listProduct rs := by
  simp [listProduct, List.prod_append]

private theorem listProduct_flatten (blocks : List (List ℕ)) :
    listProduct blocks.flatten = (blocks.map listProduct).prod := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
    rw [List.flatten_cons, listProduct_append, ih, List.map_cons, List.prod_cons]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem block_product (withFive : Bool) (i : Fin 16) :
    blockBound withFive i ≤ listProduct (primeBlock withFive i) := by
  cases withFive <;> fin_cases i <;>
    first | decide +kernel | norm_num [blockBound, primeBlock, listProduct, factor]

private def prefixBound (withFive : Bool) : ℚ :=
  if withFive then 369 / 1000 else 19 / 50

private theorem blockBound_nonneg (withFive : Bool) (i : Fin 16) :
    0 ≤ blockBound withFive i := by
  cases withFive <;> fin_cases i <;> norm_num [blockBound]

set_option maxRecDepth 4096 in
private theorem prefix_const (withFive : Bool) :
    prefixBound withFive ≤ ∏ i : Fin 16, blockBound withFive i := by
  cases withFive <;> norm_num [Fin.prod_univ_succ, prefixBound, blockBound]

private theorem prefix_product (withFive : Bool) :
    prefixBound withFive ≤ ∏ q ∈ (allCandidates withFive).toFinset, factor q := by
  rw [List.prod_toFinset factor (all_nodup withFive)]
  change prefixBound withFive ≤ listProduct (allCandidates withFive)
  rw [allCandidates, listProduct_flatten, List.map_ofFn]
  have hprod :
      (List.ofFn (listProduct ∘ primeBlock withFive)).prod =
        ∏ i : Fin 16, listProduct (primeBlock withFive i) := by
    rw [Fin.prod_univ_def]
    simp [List.finRange, Function.comp_def]
  rw [hprod]
  exact (prefix_const withFive).trans
    (Finset.prod_le_prod (fun i _ => blockBound_nonneg withFive i)
      (fun i _ => block_product withFive i))

private def tailBlocks (withFive : Bool) : ℕ := if withFive then 15 else 16

private theorem combined_bound (withFive : Bool) :
    (1 / 4 : ℚ) < prefixBound withFive * (3999 / 4000 : ℚ) ^ (100 * tailBlocks withFive) := by
  have hb : 0 ≤ prefixBound withFive := by cases withFive <;> norm_num [prefixBound]
  have h100 : (39 / 40 : ℚ) ≤ (3999 / 4000 : ℚ) ^ 100 := by norm_num
  rw [pow_mul]
  calc
    (1 / 4 : ℚ) < prefixBound withFive * (39 / 40 : ℚ) ^ tailBlocks withFive := by
      cases withFive <;> norm_num [prefixBound, tailBlocks]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h100 _) hb

private theorem product_lower {s : Finset ℕ} (withFive : Bool)
    (hsub : s.filter (fun q => q < 4000) ⊆ (allCandidates withFive).toFinset)
    (count : s.card ≤ 100 * tailBlocks withFive) :
    (1 / 4 : ℚ) < ∏ q ∈ s, factor q := by
  let small := s.filter (fun q => q < 4000)
  let large := s.filter (fun q => ¬ q < 4000)
  have hsmall : prefixBound withFive ≤ ∏ q ∈ small, factor q :=
    (prefix_product withFive).trans (Finset.prod_le_prod_of_subset_of_le_one hsub
      (fun q _ => factor_nonneg q) (fun q _ _ => factor_le_one q))
  have hlargeCard : large.card ≤ 100 * tailBlocks withFive :=
    (Finset.card_filter_le s (fun q => ¬ q < 4000)).trans count
  have hlarge : (3999 / 4000 : ℚ) ^ (100 * tailBlocks withFive) ≤ ∏ q ∈ large, factor q := by
    calc
      (3999 / 4000 : ℚ) ^ (100 * tailBlocks withFive) ≤ (3999 / 4000 : ℚ) ^ large.card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hlargeCard
      _ = ∏ q ∈ large, (3999 / 4000 : ℚ) := by simp only [Finset.prod_const]
      _ ≤ ∏ q ∈ large, factor q := by
        apply Finset.prod_le_prod (fun _ _ => by norm_num)
        intro q hq
        exact factor_lower (Nat.le_of_not_gt (Finset.mem_filter.mp hq).2)
  calc
    (1 / 4 : ℚ) < prefixBound withFive * (3999 / 4000 : ℚ) ^ (100 * tailBlocks withFive) :=
      combined_bound withFive
    _ ≤ (∏ q ∈ small, factor q) * ∏ q ∈ large, factor q :=
      mul_le_mul hsmall hlarge (by positivity) (Finset.prod_nonneg fun q _ => factor_nonneg q)
    _ = ∏ q ∈ s, factor q := Finset.prod_filter_mul_prod_filter_not s (fun q => q < 4000) factor

private theorem support_bound (withFive : Bool) {p : ℕ} (hp : p.Prime)
    (hc : (2 * p + 1).Coprime (2 * p + 1).totient)
    (he : p = 2 * (2 * p + 1).totient + 3)
    (hcase : (withFive = true ∧ 5 ∣ 2*p+1) ∨ (withFive = false ∧ ¬ 5 ∣ 2*p+1)) :
    100 * tailBlocks withFive < (2 * p + 1).primeFactors.card := by
  let m := 2 * p + 1
  change m.Coprime m.totient at hc
  change p = 2 * m.totient + 3 at he
  change (withFive = true ∧ 5 ∣ m) ∨ (withFive = false ∧ ¬ 5 ∣ m) at hcase
  change 100 * tailBlocks withFive < m.primeFactors.card
  have hmpos : 0 < m := by dsimp [m]; omega
  have hphiPos := Nat.totient_pos.mpr hmpos
  have heq : m = 4 * m.totient + 7 := by
    change 2 * p + 1 = 4 * m.totient + 7
    omega
  have hNotThree : ¬ 3 ∣ m.totient := by
    rintro ⟨k, hk⟩
    have hd : 3 ∣ p := ⟨2 * k + 1, by omega⟩
    have h3p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).1 hd
    omega
  have hNotSeven : ¬ 7 ∣ m.totient := by
    rintro ⟨k, hk⟩
    have hd : 7 ∣ m := ⟨4 * k + 1, by omega⟩
    have hone : 7 ∣ 1 := hc ▸ Nat.dvd_gcd hd ⟨k, hk⟩
    norm_num at hone
  have hgood (q : ℕ) (hq : q ∈ m.primeFactors) : eligible withFive q := by
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hdiv
      dsimp [m] at hk
      omega
    have ht : q - 1 ∣ m.totient := by
      simpa only [Nat.totient_prime hprime] using Nat.totient_dvd_of_dvd hdiv
    refine ⟨by have := hprime.two_le; omega, hprime.eq_two_or_odd.resolve_left hq2, ?_, ?_, ?_, ?_⟩
    · intro h
      exact hNotThree ((show 3 ∣ q - 1 from ⟨q / 3, by omega⟩).trans ht)
    · intro h
      exact hNotSeven ((show 7 ∣ q - 1 from ⟨q / 7, by omega⟩).trans ht)
    · rcases hcase with ⟨hb, hfive⟩ | ⟨hb, hfive⟩
      · refine Or.inl ⟨hb, ?_⟩
        intro h
        have htot : 5 ∣ m.totient := (show 5 ∣ q - 1 from ⟨q / 5, by omega⟩).trans ht
        have hone : 5 ∣ 1 := hc ▸ Nat.dvd_gcd hfive htot
        norm_num at hone
      · exact Or.inr ⟨hb, fun he => hfive (he ▸ hdiv)⟩
    · apply List.all_eq_true.mpr
      intro d hd
      apply decide_eq_true
      by_cases hle : q ≤ d
      · exact Or.inl hle
      · refine Or.inr fun hm => ?_
        rcases (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero hm) with rfl | rfl
        · simp [trialDivisors] at hd
        · exact hle le_rfl
  have hsub : m.primeFactors.filter (fun q => q < 4000) ⊆ (allCandidates withFive).toFinset := by
    intro q hq
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (small_prime_covered withFive hlt (hgood q hmem))
  have htot := Nat.totient_eq_mul_prod_factors m
  change (m.totient : ℚ) = (m : ℚ) * ∏ q ∈ m.primeFactors, factor q at htot
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hmpos
  have heqQ : (m : ℚ) = 4 * (m.totient : ℚ) + 7 := by exact_mod_cast heq
  by_contra! hcount
  have hlt := mul_lt_mul_of_pos_left (product_lower withFive hsub hcount) hmQ
  rw [← htot] at hlt
  linarith

/-- If five divides the companion, it has at least 1501 distinct prime factors. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 3 →
    let m := 2 * p + 1
    m.Coprime m.totient → Squarefree m → 2 ^ m.primeFactors.card ∣ m.totient →
    p = 2 * m.totient + 3 → 3 ∣ m → 5 ∣ m → 1500 < m.primeFactors.card → False

/-- If five is absent, the companion has at least 1601 distinct prime factors. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 3 →
    let m := 2 * p + 1
    m.Coprime m.totient → Squarefree m → 2 ^ m.primeFactors.card ∣ m.totient →
    p = 2 * m.totient + 3 → 3 ∣ m → ¬ 5 ∣ m → 1600 < m.primeFactors.card → False

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R4_H2_R1_H1_R1.H1 := by
  intro hwith hwithout p hp hp4 m hc hs hd he hthree _
  by_cases hfive : 5 ∣ m
  · have hcount := support_bound true hp hc he (Or.inl ⟨rfl, hfive⟩)
    exact hwith p hp hp4 hc hs hd he hthree hfive (by simpa [tailBlocks] using hcount)
  · have hcount := support_bound false hp hc he (Or.inr ⟨rfl, hfive⟩)
    exact hwithout p hp hp4 hc hs hd he hthree hfive (by simpa [tailBlocks] using hcount)

end OMA.R_oeis_a376338_R1_H2_R4_H2_R1_H1_R1_H1_R1
