import OMAReductions.R_oeis_a361301_R1

-- Step oeis-a361301.R1.H1: hypothesis H1 of reduction oeis-a361301.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 10000 → ∃ r p : ℕ, IsPrimitivePractical r ∧ p.Prime ∧ 2 * n + 1 = r + p
-- Witnesses r come from a fixed list of 26 primitive practical numbers. Practicality is certified by greedy
-- representation over the descending divisor list; non-practicality of r / p by a gap k (k ∤ M and the divisors of M
-- below k sum to less than k); primality of 2n+1-r by trial division up to 141.

namespace OMA.A361301H1

open OMA.S_oeis_a361301

/-- Greedy representation of `k` along a list of divisors. -/
def greedy : List ℕ → ℕ → List ℕ
  | [], _ => []
  | d :: ds, k => if d ≤ k then d :: greedy ds (k - d) else greedy ds k

theorem greedy_sublist : ∀ (D : List ℕ) (k : ℕ), (greedy D k).Sublist D
  | [], _ => by simp [greedy]
  | d :: ds, k => by
    unfold greedy
    split_ifs
    · exact (greedy_sublist ds _).cons_cons d
    · exact (greedy_sublist ds _).cons d

/-- Sum of the divisors of `M` below `k`. -/
def smallSum (M k : ℕ) : ℕ := ∑ d ∈ Finset.range k, if d ∣ M then d else 0

/-- `M` has a gap: some `k ≤ M` is not a divisor and exceeds the sum of the smaller divisors. -/
def npB (M : ℕ) : Bool := (List.range (M + 1)).any fun k => M % k != 0 && decide (smallSum M k < k)

theorem not_practical_of_gap (M k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M) (hnd : ¬ k ∣ M) (hs : smallSum M k < k) :
    ¬ IsPractical M := by
  rintro ⟨_, h⟩
  obtain ⟨s, hsub, hsum⟩ := h k hk1 hkM
  by_cases hbig : ∃ d ∈ s, k ≤ d
  · obtain ⟨d, hd, hkd⟩ := hbig
    have hdM : d ∣ M := (Nat.mem_divisors.mp (hsub hd)).1
    have hne : d ≠ k := fun e => hnd (e ▸ hdM)
    have : d ≤ ∑ x ∈ s, x := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
    omega
  · simp only [not_exists, not_and, not_le] at hbig
    have hsub' : s ⊆ (Finset.range k).filter (· ∣ M) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hbig x hx, (Nat.mem_divisors.mp (hsub hx)).1⟩
    have h1 : ∑ x ∈ s, x ≤ ∑ x ∈ (Finset.range k).filter (· ∣ M), x :=
      Finset.sum_le_sum_of_subset hsub'
    rw [Finset.sum_filter] at h1
    unfold smallSum at hs
    omega

theorem npB_sound (M : ℕ) (h : npB M = true) : ¬ IsPractical M := by
  unfold npB at h
  rw [List.any_eq_true] at h
  obtain ⟨k, hk, hb⟩ := h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hb
  rw [List.mem_range] at hk
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp [smallSum] at hb
    · exact h0
  exact not_practical_of_gap M k hk1 (by omega) (fun hd => hb.1 (Nat.mod_eq_zero_of_dvd hd)) hb.2

/-- Certificate that `r` is primitive practical, given its descending divisor list `D`. -/
def ppB (r : ℕ) (D : List ℕ) : Bool :=
  decide (0 < r) && decide (r < 1600) && decide D.Nodup && D.all (fun d => r % d == 0) &&
    (List.range r).all (fun k => (greedy D (k + 1)).sum == k + 1) &&
    (List.range 40).all (fun p => !(decide (2 ≤ p) && r % (p * p) == 0) || npB (r / p))

theorem ppB_sound (r : ℕ) (D : List ℕ) (h : ppB r D = true) : IsPrimitivePractical r := by
  unfold ppB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hr0, hr1⟩, hnd⟩, hdiv⟩, hg⟩, hp⟩ := h
  refine ⟨⟨hr0, fun k hk1 hkr => ?_⟩, fun p hpr hp2 => ?_⟩
  · refine ⟨(greedy D k).toFinset, ?_, ?_⟩
    · intro x hx
      rw [List.mem_toFinset] at hx
      have hxD := (greedy_sublist D k).subset hx
      have := hdiv x hxD
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero this, by omega⟩
    · rw [List.sum_toFinset _ ((greedy_sublist D k).nodup hnd), List.map_id']
      have := hg (k - 1) (by omega)
      rwa [Nat.sub_add_cancel hk1] at this
  · have hle : p * p ≤ r := Nat.le_of_dvd hr0 (by simpa [pow_two] using hp2)
    have h2 := hpr.two_le
    have hp40 : p < 40 := by nlinarith
    have := hp p hp40
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      ] at this
    rcases this with (h | h) | h
    · omega
    · exact absurd (Nat.mod_eq_zero_of_dvd (by simpa [pow_two] using hp2)) (by simpa using h)
    · exact npB_sound _ h

/-- The primes below 142. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

theorem L_cover : (List.range 142).all (fun m => decide (m < 2) || L.any fun q => m % q == 0) = true := by decide +kernel

theorem L_cover' (m : ℕ) (h2 : 2 ≤ m) (h : m < 142) : ∃ q ∈ L, q ∣ m := by
  have := List.all_eq_true.mp L_cover m (List.mem_range.mpr h)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at this
  rcases this with h' | ⟨q, hq, hm⟩
  · omega
  · exact ⟨q, hq, Nat.dvd_of_mod_eq_zero hm⟩

/-- Trial division by the primes below 142, valid below 20164. -/
def primeB (p : ℕ) : Bool := decide (2 ≤ p) && decide (p < 20164) && L.all fun q => decide (p < q * q) || p % q != 0

theorem primeB_sound (p : ℕ) (h : primeB p = true) : p.Prime := by
  unfold primeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hlt⟩, hm⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨h2, fun m hm2 hms hd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hm142 : m < 142 := by nlinarith
  obtain ⟨q, hqL, hqm⟩ := L_cover' m hm2 hm142
  have hqle : q ≤ m := Nat.le_of_dvd (by omega) hqm
  rcases hm q hqL with h | h
  · have : q * q ≤ m * m := Nat.mul_le_mul hqle hqle
    omega
  · exact h (Nat.mod_eq_zero_of_dvd (hqm.trans hd))

theorem pp_1 : IsPrimitivePractical 1 := ppB_sound 1 [1] (by decide +kernel)
theorem pp_2 : IsPrimitivePractical 2 := ppB_sound 2 [2, 1] (by decide +kernel)
theorem pp_6 : IsPrimitivePractical 6 := ppB_sound 6 [6, 3, 2, 1] (by decide +kernel)
theorem pp_20 : IsPrimitivePractical 20 := ppB_sound 20 [20, 10, 5, 4, 2, 1] (by decide +kernel)
theorem pp_28 : IsPrimitivePractical 28 := ppB_sound 28 [28, 14, 7, 4, 2, 1] (by decide +kernel)
theorem pp_42 : IsPrimitivePractical 42 := ppB_sound 42 [42, 21, 14, 7, 6, 3, 2, 1] (by decide +kernel)
theorem pp_78 : IsPrimitivePractical 78 := ppB_sound 78 [78, 39, 26, 13, 6, 3, 2, 1] (by decide +kernel)
theorem pp_88 : IsPrimitivePractical 88 := ppB_sound 88 [88, 44, 22, 11, 8, 4, 2, 1] (by decide +kernel)
theorem pp_104 : IsPrimitivePractical 104 := ppB_sound 104 [104, 52, 26, 13, 8, 4, 2, 1] (by decide +kernel)
theorem pp_220 : IsPrimitivePractical 220 := ppB_sound 220 [220, 110, 55, 44, 22, 20, 11, 10, 5, 4, 2, 1] (by decide +kernel)
theorem pp_260 : IsPrimitivePractical 260 := ppB_sound 260 [260, 130, 65, 52, 26, 20, 13, 10, 5, 4, 2, 1] (by decide +kernel)
theorem pp_304 : IsPrimitivePractical 304 := ppB_sound 304 [304, 152, 76, 38, 19, 16, 8, 4, 2, 1] (by decide +kernel)
theorem pp_364 : IsPrimitivePractical 364 := ppB_sound 364 [364, 182, 91, 52, 28, 26, 14, 13, 7, 4, 2, 1] (by decide +kernel)
theorem pp_476 : IsPrimitivePractical 476 := ppB_sound 476 [476, 238, 119, 68, 34, 28, 17, 14, 7, 4, 2, 1] (by decide +kernel)
theorem pp_522 : IsPrimitivePractical 522 := ppB_sound 522 [522, 261, 174, 87, 58, 29, 18, 9, 6, 3, 2, 1] (by decide +kernel)
theorem pp_558 : IsPrimitivePractical 558 := ppB_sound 558 [558, 279, 186, 93, 62, 31, 18, 9, 6, 3, 2, 1] (by decide +kernel)
theorem pp_620 : IsPrimitivePractical 620 := ppB_sound 620 [620, 310, 155, 124, 62, 31, 20, 10, 5, 4, 2, 1] (by decide +kernel)
theorem pp_820 : IsPrimitivePractical 820 := ppB_sound 820 [820, 410, 205, 164, 82, 41, 20, 10, 5, 4, 2, 1] (by decide +kernel)
theorem pp_868 : IsPrimitivePractical 868 := ppB_sound 868 [868, 434, 217, 124, 62, 31, 28, 14, 7, 4, 2, 1] (by decide +kernel)
theorem pp_1122 : IsPrimitivePractical 1122 := ppB_sound 1122 [1122, 561, 374, 187, 102, 66, 51, 34, 33, 22, 17, 11, 6, 3, 2, 1] (by decide +kernel)
theorem pp_1128 : IsPrimitivePractical 1128 := ppB_sound 1128 [1128, 564, 376, 282, 188, 141, 94, 47, 24, 12, 8, 6, 4, 3, 2, 1] (by decide +kernel)
theorem pp_1184 : IsPrimitivePractical 1184 := ppB_sound 1184 [1184, 592, 296, 148, 74, 37, 32, 16, 8, 4, 2, 1] (by decide +kernel)
theorem pp_1290 : IsPrimitivePractical 1290 := ppB_sound 1290 [1290, 645, 430, 258, 215, 129, 86, 43, 30, 15, 10, 6, 5, 3, 2, 1] (by decide +kernel)
theorem pp_1312 : IsPrimitivePractical 1312 := ppB_sound 1312 [1312, 656, 328, 164, 82, 41, 32, 16, 8, 4, 2, 1] (by decide +kernel)
theorem pp_1376 : IsPrimitivePractical 1376 := ppB_sound 1376 [1376, 688, 344, 172, 86, 43, 32, 16, 8, 4, 2, 1] (by decide +kernel)
theorem pp_1496 : IsPrimitivePractical 1496 := ppB_sound 1496 [1496, 748, 374, 187, 136, 88, 68, 44, 34, 22, 17, 11, 8, 4, 2, 1] (by decide +kernel)

/-- The witness list. -/
def R : List ℕ := [1, 2, 6, 20, 28, 42, 78, 88, 104, 220, 260, 304, 364, 476, 522, 558, 620, 820, 868, 1122, 1128, 1184, 1290, 1312, 1376, 1496]

theorem memR : ∀ r ∈ R, IsPrimitivePractical r := by
  intro r hr
  simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pp_1
  · exact pp_2
  · exact pp_6
  · exact pp_20
  · exact pp_28
  · exact pp_42
  · exact pp_78
  · exact pp_88
  · exact pp_104
  · exact pp_220
  · exact pp_260
  · exact pp_304
  · exact pp_364
  · exact pp_476
  · exact pp_522
  · exact pp_558
  · exact pp_620
  · exact pp_820
  · exact pp_868
  · exact pp_1122
  · exact pp_1128
  · exact pp_1184
  · exact pp_1290
  · exact pp_1312
  · exact pp_1376
  · exact pp_1496

/-- Some listed `r` leaves a prime `2n+1-r`. -/
def good (n : ℕ) : Bool := R.any fun r => decide (r + 2 ≤ 2 * n + 1) && primeB (2 * n + 1 - r)

theorem of_all (a len : ℕ) (h : (List.range' a len).all good = true) : ∀ n, a ≤ n → n < a + len → good n = true := by
  intro n h1 h2
  rw [List.all_eq_true] at h
  exact h n (List.mem_range'_1.mpr ⟨h1, h2⟩)

theorem c0 : ∀ n, 1 ≤ n → n < 1+500 → good n = true := of_all 1 500 (by decide +kernel)
theorem c1 : ∀ n, 501 ≤ n → n < 501+500 → good n = true := of_all 501 500 (by decide +kernel)
theorem c2 : ∀ n, 1001 ≤ n → n < 1001+500 → good n = true := of_all 1001 500 (by decide +kernel)
theorem c3 : ∀ n, 1501 ≤ n → n < 1501+500 → good n = true := of_all 1501 500 (by decide +kernel)
theorem c4 : ∀ n, 2001 ≤ n → n < 2001+500 → good n = true := of_all 2001 500 (by decide +kernel)
theorem c5 : ∀ n, 2501 ≤ n → n < 2501+500 → good n = true := of_all 2501 500 (by decide +kernel)
theorem c6 : ∀ n, 3001 ≤ n → n < 3001+500 → good n = true := of_all 3001 500 (by decide +kernel)
theorem c7 : ∀ n, 3501 ≤ n → n < 3501+500 → good n = true := of_all 3501 500 (by decide +kernel)
theorem c8 : ∀ n, 4001 ≤ n → n < 4001+500 → good n = true := of_all 4001 500 (by decide +kernel)
theorem c9 : ∀ n, 4501 ≤ n → n < 4501+500 → good n = true := of_all 4501 500 (by decide +kernel)
theorem c10 : ∀ n, 5001 ≤ n → n < 5001+500 → good n = true := of_all 5001 500 (by decide +kernel)
theorem c11 : ∀ n, 5501 ≤ n → n < 5501+500 → good n = true := of_all 5501 500 (by decide +kernel)
theorem c12 : ∀ n, 6001 ≤ n → n < 6001+500 → good n = true := of_all 6001 500 (by decide +kernel)
theorem c13 : ∀ n, 6501 ≤ n → n < 6501+500 → good n = true := of_all 6501 500 (by decide +kernel)
theorem c14 : ∀ n, 7001 ≤ n → n < 7001+500 → good n = true := of_all 7001 500 (by decide +kernel)
theorem c15 : ∀ n, 7501 ≤ n → n < 7501+500 → good n = true := of_all 7501 500 (by decide +kernel)
theorem c16 : ∀ n, 8001 ≤ n → n < 8001+500 → good n = true := of_all 8001 500 (by decide +kernel)
theorem c17 : ∀ n, 8501 ≤ n → n < 8501+500 → good n = true := of_all 8501 500 (by decide +kernel)
theorem c18 : ∀ n, 9001 ≤ n → n < 9001+500 → good n = true := of_all 9001 500 (by decide +kernel)
theorem c19 : ∀ n, 9501 ≤ n → n < 9501+500 → good n = true := of_all 9501 500 (by decide +kernel)

theorem goodAll (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 10000) : good n = true := by
  by_cases h0 : n < 501
  · exact c0 n (by omega) h0
  by_cases h1 : n < 1001
  · exact c1 n (by omega) h1
  by_cases h2 : n < 1501
  · exact c2 n (by omega) h2
  by_cases h3 : n < 2001
  · exact c3 n (by omega) h3
  by_cases h4 : n < 2501
  · exact c4 n (by omega) h4
  by_cases h5 : n < 3001
  · exact c5 n (by omega) h5
  by_cases h6 : n < 3501
  · exact c6 n (by omega) h6
  by_cases h7 : n < 4001
  · exact c7 n (by omega) h7
  by_cases h8 : n < 4501
  · exact c8 n (by omega) h8
  by_cases h9 : n < 5001
  · exact c9 n (by omega) h9
  by_cases h10 : n < 5501
  · exact c10 n (by omega) h10
  by_cases h11 : n < 6001
  · exact c11 n (by omega) h11
  by_cases h12 : n < 6501
  · exact c12 n (by omega) h12
  by_cases h13 : n < 7001
  · exact c13 n (by omega) h13
  by_cases h14 : n < 7501
  · exact c14 n (by omega) h14
  by_cases h15 : n < 8001
  · exact c15 n (by omega) h15
  by_cases h16 : n < 8501
  · exact c16 n (by omega) h16
  by_cases h17 : n < 9001
  · exact c17 n (by omega) h17
  by_cases h18 : n < 9501
  · exact c18 n (by omega) h18
  by_cases h19 : n < 10001
  · exact c19 n (by omega) h19
  omega

end OMA.A361301H1

theorem OMA.solution : OMA.R_oeis_a361301_R1.H1 := by
  intro n h1 h2
  obtain ⟨r, hr, hb⟩ := List.any_eq_true.mp (OMA.A361301H1.goodAll n h1 h2)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact ⟨r, 2 * n + 1 - r, OMA.A361301H1.memR r hr, OMA.A361301H1.primeB_sound _ hb.2, by omega⟩
