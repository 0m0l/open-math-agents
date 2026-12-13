import OMAReductions.R_oeis_a261345_R1

namespace OMA.P_oeis_a261345_R1_H1

open OMA.S_oeis_a261345

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181]

private def isPrimeB (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private def tinyPrimes : List ℕ := [2, 3, 5, 7, 11, 13]

private def isPrime185 (v : ℕ) : Bool :=
  decide (2 ≤ v) && tinyPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma prime_mem_tiny {d : ℕ} (hd : d.Prime) (hle : d ≤ 13) : d ∈ tinyPrimes := by
  have hd2 : 2 ≤ d := hd.two_le
  interval_cases d
  all_goals first | (exact absurd hd (by decide)) | (simp [tinyPrimes])

private lemma mem_tiny_prime {p : ℕ} (hp : p ∈ tinyPrimes) : p.Prime := by
  simp only [tinyPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private lemma isPrime185_of_prime {d : ℕ} (hd : d.Prime) : isPrime185 d = true := by
  simp only [isPrime185, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨hd.two_le, fun p hp => ?_⟩
  by_cases hmod : d % p = 0
  · left
    rcases hd.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
    · have := (mem_tiny_prime hp).two_le; omega
    · exact hself
  · right; exact hmod

private def checkSmallPrimes : Bool :=
  (List.range 186).all fun d => !isPrime185 d || smallPrimes.contains d

set_option maxRecDepth 4000 in
private lemma checkSmallPrimes_eq : checkSmallPrimes = true := by rfl

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 185) : d ∈ smallPrimes := by
  have hchk := checkSmallPrimes_eq
  unfold checkSmallPrimes at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with hf | hmem
  · rw [isPrime185_of_prime hd] at hf; exact absurd hf (by decide)
  · exact hmem

private lemma isPrimeB_sound {v : ℕ} (hv : v ≤ 33857) (h : isPrimeB v = true) : v.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨hv2, hall⟩ := h
  by_contra hnp
  have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : v.minFac ≤ 185 := by nlinarith
  have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  rcases hall v.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def pairs : List (ℕ × ℕ) := [(2, 1), (5, 2), (13, 5), (17, 4), (29, 12), (37, 6), (41, 9), (53, 23), (61, 11), (73, 27), (89, 34), (97, 22), (101, 10), (109, 33), (113, 15), (137, 37), (149, 44), (157, 28), (173, 80), (181, 19), (193, 81), (197, 14), (229, 107), (233, 89), (241, 64), (257, 16), (269, 82), (277, 60), (281, 53), (293, 138), (313, 25), (317, 114), (337, 148), (349, 136), (353, 42), (373, 104), (389, 115), (397, 63), (401, 20), (409, 143), (421, 29), (433, 179), (449, 67), (457, 109), (461, 48), (541, 52), (557, 118), (569, 86), (577, 24), (593, 77), (601, 125), (613, 35), (617, 194), (641, 154), (653, 149), (661, 106), (673, 58), (677, 26), (701, 135), (709, 96), (757, 87), (761, 39), (769, 62), (877, 151), (937, 196), (941, 97), (997, 161), (1013, 45), (1061, 103), (1129, 168), (1153, 140), (1193, 186), (1201, 49), (1217, 78), (1277, 113), (1297, 36), (1301, 51), (1549, 88), (1601, 40), (1613, 127), (1621, 166), (1693, 92), (1741, 59), (1861, 61), (1877, 137), (2069, 164), (2081, 102), (2113, 65), (2161, 147), (2333, 108), (2341, 153), (2381, 69), (2521, 71), (2657, 163), (2777, 190), (2789, 167), (2917, 54), (3121, 79), (3137, 56), (3613, 85), (3881, 197), (4357, 66), (4513, 95), (4621, 152), (4993, 158), (5101, 101), (5477, 74), (6337, 178), (7057, 84), (7069, 188), (7321, 121), (7841, 198), (8101, 90), (8581, 131), (8837, 94), (9661, 139), (9941, 141), (10513, 145), (12101, 110), (12641, 159), (13457, 116), (13613, 165), (14281, 169), (14401, 120), (14621, 171), (15313, 175), (15377, 124), (15877, 126), (16381, 181), (16901, 130), (17957, 134), (19013, 195), (19801, 199), (21317, 146), (22501, 150), (24337, 156), (25601, 160), (28901, 170), (30977, 176), (32401, 180), (33857, 184)]

private def isSortedStrict : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isSortedStrict (b :: rest)

private lemma lt_of_sorted : ∀ (a : ℕ) (L : List ℕ), isSortedStrict (a :: L) = true → ∀ x ∈ L, a < x
  | _, [], _, _, hx => by simp at hx
  | a, b :: rest, h, x, hx => by
    simp only [isSortedStrict, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact h.1
    · exact Nat.lt_trans h.1 (lt_of_sorted b rest h.2 x hmem)

private lemma nodup_of_sorted : ∀ L : List ℕ, isSortedStrict L = true → L.Nodup
  | [], _ => List.nodup_nil
  | [a], _ => List.nodup_singleton a
  | a :: b :: rest, h => by
    have hlt := lt_of_sorted a (b :: rest) h
    simp only [isSortedStrict, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.nodup_cons]
    exact ⟨fun hm => Nat.lt_irrefl a (hlt a hm), nodup_of_sorted (b :: rest) h.2⟩

private def validPairs : Bool :=
  isSortedStrict (pairs.map Prod.fst) &&
  pairs.all fun pk =>
    decide (pk.1 ≤ 33857) && isPrimeB pk.1 &&
    decide (1 ≤ pk.2) && decide ((pk.2 ^ 2 + 1) % pk.1 = 0)

private def checkAll : Bool :=
  (List.range 201).all fun n =>
    decide (n = 0) || decide (5 * n ≤ 8 * ((pairs.filter (fun pk => decide (pk.2 ≤ n))).length))

set_option maxRecDepth 4000 in
private lemma validPairs_eq : validPairs = true := by rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private lemma checkAll_eq : checkAll = true := by rfl

set_option maxHeartbeats 800000 in
private lemma five_n_le_eight_a {n : ℕ} (h1 : 1 ≤ n) (hle : n ≤ 200) : 5 * n ≤ 8 * a n := by
  have hv := validPairs_eq
  unfold validPairs at hv
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hsort, hvalid⟩ := hv
  have hnd_all : (pairs.map Prod.fst).Nodup := nodup_of_sorted _ hsort
  let L := pairs.filter (fun pk => decide (pk.2 ≤ n))
  have hsublist : (L.map Prod.fst).Sublist (pairs.map Prod.fst) := (List.filter_sublist).map Prod.fst
  have hnd : (L.map Prod.fst).Nodup := hnd_all.sublist hsublist
  have hsub : (L.map Prod.fst).toFinset ⊆
      (Finset.Icc 1 n).biUnion fun k => (k ^ 2 + 1).primeFactors := by
    intro p hp
    rw [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨⟨p', k⟩, hmem, rfl⟩ := hp
    simp only [L, List.mem_filter, decide_eq_true_eq] at hmem
    obtain ⟨hmem_p, hkle⟩ := hmem
    have hvp := hvalid (p', k) hmem_p
    obtain ⟨⟨⟨hp_le, hp_b⟩, hk1⟩, hmod⟩ := hvp
    have hprime : p'.Prime := isPrimeB_sound hp_le hp_b
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkle⟩, ?_⟩
    rw [Nat.mem_primeFactors]
    exact ⟨hprime, Nat.dvd_of_mod_eq_zero hmod, by omega⟩
  have hcard_le : L.length ≤ a n := by
    unfold a
    have h1' : L.length = (L.map Prod.fst).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, List.length_map]
    rw [h1']
    exact Finset.card_le_card hsub
  have hchk := checkAll_eq
  unfold checkAll at hchk
  rw [List.all_eq_true] at hchk
  have hc := hchk n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with h0 | h5
  · omega
  · dsimp [L] at hcard_le; omega

end OMA.P_oeis_a261345_R1_H1

theorem OMA.solution : OMA.R_oeis_a261345_R1.H1 := by
  intro n h1 hle
  have h58 := OMA.P_oeis_a261345_R1_H1.five_n_le_eight_a h1 hle
  have ha_pos : (0 : ℚ) < (OMA.S_oeis_a261345.a n : ℚ) := by
    have : 0 < OMA.S_oeis_a261345.a n := by omega
    exact Nat.cast_pos.mpr this
  rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℚ) < 5)]
  have hq : ((5 * n : ℕ) : ℚ) ≤ ((8 * OMA.S_oeis_a261345.a n : ℕ) : ℚ) := Nat.cast_le.mpr h58
  push_cast at hq
  linarith
