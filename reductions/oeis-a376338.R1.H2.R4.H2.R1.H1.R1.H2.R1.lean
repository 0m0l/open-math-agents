import OMAReductions.R_oeis_a376338_R1_H2_R4_H2_R1_H1_R1

/-! Remove 3 from the already certified small-prime product.
Bernoulli blocks of 25 larger factors give stronger lower bounds on the
size of the squarefree companion's support. Its odd support size and the
base residue modulo 12 follow from the totient equation modulo 3. -/

namespace OMA.R_oeis_a376338_R1_H2_R4_H2_R1_H1_R1_H2_R1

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

private def smallWithoutThree (withFive : Bool) : Finset ℕ := (allCandidates withFive).toFinset.erase 3

set_option maxRecDepth 8192 in
private theorem product_without_three (withFive : Bool) :
    (3 / 2 : ℚ) * prefixBound withFive ≤ ∏ q ∈ smallWithoutThree withFive, factor q := by
  have h3 : (3 : ℕ) ∈ (allCandidates withFive).toFinset := by cases withFive <;> decide +kernel
  have hProd := prefix_product withFive
  rw [← Finset.mul_prod_erase _ factor h3, show factor 3 = (2 / 3 : ℚ) by norm_num [factor]] at hProd
  change (3 / 2 : ℚ) * prefixBound withFive ≤ ∏ q ∈ (allCandidates withFive).toFinset.erase 3, factor q
  linarith only [hProd]

private def groups (withFive : Bool) : ℕ := if withFive then 126 else 131

private theorem combined_bound (withFive : Bool) :
    (1 / 4 : ℚ) < ((3 / 2 : ℚ) * prefixBound withFive) * (3999 / 4000 : ℚ)^(25*groups withFive) := by
  have hNonneg : 0 ≤ (3 / 2 : ℚ) * prefixBound withFive := by cases withFive <;> norm_num [prefixBound]
  have h25 : (159 / 160 : ℚ) ≤ (3999 / 4000 : ℚ)^25 := by norm_num
  rw [pow_mul]
  calc
    (1 / 4 : ℚ) < ((3 / 2 : ℚ) * prefixBound withFive) * (159 / 160 : ℚ)^groups withFive := by
      cases withFive <;> norm_num [prefixBound, groups]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h25 _) hNonneg

private theorem product_lower {s : Finset ℕ} (withFive : Bool)
    (hsub : s.filter (fun q => q < 4000) ⊆ smallWithoutThree withFive)
    (hCount : s.card ≤ 25*groups withFive) : (1 / 4 : ℚ) < ∏ q ∈ s, factor q := by
  let small := s.filter (fun q => q < 4000)
  let large := s.filter (fun q => ¬ q < 4000)
  have hSmall : (3 / 2 : ℚ) * prefixBound withFive ≤ ∏ q ∈ small, factor q :=
    (product_without_three withFive).trans (Finset.prod_le_prod_of_subset_of_le_one hsub
      (fun q _ => factor_nonneg q) (fun q _ _ => factor_le_one q))
  have hLargeCard : large.card ≤ 25*groups withFive :=
    (Finset.card_filter_le s (fun q => ¬ q < 4000)).trans hCount
  have hLarge : (3999 / 4000 : ℚ)^(25*groups withFive) ≤ ∏ q ∈ large, factor q := by
    calc
      (3999 / 4000 : ℚ)^(25*groups withFive) ≤ (3999 / 4000 : ℚ)^large.card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hLargeCard
      _ = ∏ q ∈ large, (3999 / 4000 : ℚ) := by simp only [Finset.prod_const]
      _ ≤ _ := by
        apply Finset.prod_le_prod (fun _ _ => by norm_num)
        intro q hq
        exact factor_lower (Nat.le_of_not_gt (Finset.mem_filter.mp hq).2)
  calc
    (1 / 4 : ℚ) < ((3 / 2 : ℚ) * prefixBound withFive) * (3999 / 4000 : ℚ)^(25*groups withFive) :=
      combined_bound withFive
    _ ≤ (∏ q ∈ small, factor q) * ∏ q ∈ large, factor q :=
      mul_le_mul hSmall hLarge (by positivity) (Finset.prod_nonneg fun q _ => factor_nonneg q)
    _ = _ := Finset.prod_filter_mul_prod_filter_not s (fun q => q < 4000) factor

private theorem support_bound (withFive : Bool) {p : ℕ} (hp : p.Prime)
    (hc : (2 * p + 1).Coprime (2 * p + 1).totient)
    (he : p = 2 * (2 * p + 1).totient + 3)
    (hn3 : ¬ 3 ∣ 2*p+1)
    (hcase : (withFive = true ∧ 5 ∣ 2*p+1) ∨ (withFive = false ∧ ¬ 5 ∣ 2*p+1)) :
    25 * groups withFive < (2 * p + 1).primeFactors.card := by
  let m := 2 * p + 1
  change m.Coprime m.totient at hc
  change ¬ 3 ∣ m at hn3
  change p = 2 * m.totient + 3 at he
  change (withFive = true ∧ 5 ∣ m) ∨ (withFive = false ∧ ¬ 5 ∣ m) at hcase
  change 25 * groups withFive < m.primeFactors.card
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
  have hsub : m.primeFactors.filter (fun q => q < 4000) ⊆ smallWithoutThree withFive := by
    intro q hq
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_erase.mpr ⟨?_, List.mem_toFinset.mpr (small_prime_covered withFive hlt (hgood q hmem))⟩
    intro heq
    exact hn3 (heq ▸ Nat.dvd_of_mem_primeFactors hmem)
  have htot := Nat.totient_eq_mul_prod_factors m
  change (m.totient : ℚ) = (m : ℚ) * ∏ q ∈ m.primeFactors, factor q at htot
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hmpos
  have heqQ : (m : ℚ) = 4 * (m.totient : ℚ) + 7 := by exact_mod_cast heq
  by_contra! hcount
  have hlt := mul_lt_mul_of_pos_left (product_lower withFive hsub hcount) hmQ
  rw [← htot] at hlt
  linarith

private theorem companion_residues {p : ℕ} (hp : p.Prime) (hp4 : p%4=3)
    (he : p=2*(2*p+1).totient+3) (hn3 : ¬ 3 ∣ 2*p+1) (hs : Squarefree (2*p+1)) :
    p%12=11 ∧ Odd (2*p+1).primeFactors.card := by
  let m := 2*p+1
  change p=2*m.totient+3 at he
  change ¬ 3 ∣ m at hn3
  change Squarefree m at hs
  have hmPos : 0 < m := by dsimp [m]; omega
  have hPhiPos := Nat.totient_pos.mpr hmPos
  have hp3 : p ≠ 3 := by omega
  have hp0 : p%3 ≠ 0 := by
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  have hp1 : p%3 ≠ 1 := by
    intro h
    exact hn3 ⟨2*(p/3)+1, by dsimp [m]; omega⟩
  have hp2 : p%3=2 := by omega
  have hpMod : p%12=11 := by
    have h3 : (p%12)%3=2 := by
      simpa only [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 12)] using hp2
    have h4 : (p%12)%4=3 := by
      simpa only [Nat.mod_mod_of_dvd p (by decide : 4 ∣ 12)] using hp4
    have hCRT (i : Fin 12) : i.val%3=2 → i.val%4=3 → i.val=11 := by fin_cases i <;> decide
    exact hCRT ⟨p%12, Nat.mod_lt _ (by decide)⟩ h3 h4
  have hNotPhi : ¬ 3 ∣ m.totient := by
    rintro ⟨k,hk⟩
    have hD : 3 ∣ p := ⟨2*k+1,by omega⟩
    exact hp3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hD).symm
  have hEach (q : ℕ) (hq : q ∈ m.primeFactors) : q%3=2 := by
    have hqP := Nat.prime_of_mem_primeFactors hq
    have hqD := Nat.dvd_of_mem_primeFactors hq
    have hq0 : q%3 ≠ 0 := by
      intro h
      have h := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hqP).mp
        (Nat.dvd_of_mod_eq_zero h)
      exact hn3 (h.symm ▸ hqD)
    have hq1 : q%3 ≠ 1 := by
      intro h
      have hPhi : q-1 ∣ m.totient := by
        simpa only [Nat.totient_prime hqP] using Nat.totient_dvd_of_dvd hqD
      exact hNotPhi ((show 3 ∣ q-1 from ⟨q/3,by omega⟩).trans hPhi)
    omega
  have hmMod : (m : ZMod 3) = -1 := by
    have h : m%3=2 := by dsimp [m]; omega
    rw [← ZMod.natCast_mod m 3, h] <;> decide
  have hProd := congrArg (fun n : ℕ => (n : ZMod 3)) (Nat.prod_primeFactors_of_squarefree hs)
  rw [Nat.cast_prod,hmMod] at hProd
  have hPow : (∏ q ∈ m.primeFactors, (q : ZMod 3)) = (-1 : ZMod 3)^m.primeFactors.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro q hq
    rw [← ZMod.natCast_mod q 3, hEach q hq] <;> decide
  refine ⟨hpMod, ?_⟩
  rcases Nat.even_or_odd m.primeFactors.card with hv | ho
  · rw [hPow, hv.neg_one_pow] at hProd
    exact ((by decide : (1 : ZMod 3) ≠ -1) hProd).elim
  · exact ho

/-- With five present, an odd support of size at least 3151 is necessary. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p%12=11 →
  let m := 2*p+1
  m.Coprime m.totient → Squarefree m → 2^m.primeFactors.card ∣ m.totient →
  p=2*m.totient+3 → ¬ 3 ∣ m → 5 ∣ m → Odd m.primeFactors.card →
  3151 ≤ m.primeFactors.card → False

/-- With five absent, an odd support of size at least 3277 is necessary. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p%12=11 →
  let m := 2*p+1
  m.Coprime m.totient → Squarefree m → 2^m.primeFactors.card ∣ m.totient →
  p=2*m.totient+3 → ¬ 3 ∣ m → ¬ 5 ∣ m → Odd m.primeFactors.card →
  3277 ≤ m.primeFactors.card → False

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R4_H2_R1_H1_R1.H2 := by
  intro hOne hTwo p hp hp4 m hc hs hd he hnot _
  obtain ⟨hp12,ho⟩ := companion_residues hp hp4 he hnot hs
  by_cases hf : 5 ∣ m
  · have hBound := support_bound true hp hc he hnot (Or.inl ⟨rfl,hf⟩)
    change 3150 < m.primeFactors.card at hBound
    exact hOne p hp hp12 hc hs hd he hnot hf ho hBound
  · have hBound := support_bound false hp hc he hnot (Or.inr ⟨rfl,hf⟩)
    change 3275 < m.primeFactors.card at hBound
    have hpar := Nat.odd_iff.mp ho
    change m.primeFactors.card%2=1 at hpar
    have hlarge : 3277 ≤ m.primeFactors.card := by omega
    exact hTwo p hp hp12 hc hs hd he hnot hf ho hlarge

end OMA.R_oeis_a376338_R1_H2_R4_H2_R1_H1_R1_H2_R1
