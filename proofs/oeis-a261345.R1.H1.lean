import OMAReductions.R_oeis_a261345_R1

/-!
Michel Lagneau's OEIS A261345 counts the distinct primes dividing at least one
of the integers k²+1 for 1 ≤ k ≤ n. Its table and nijv's computation in the
parent discussion give the finite range of this reduction. Each entry below
supplies a prime and a witnessing index. Counting just the eligible entries
suffices, so completeness of the factorization table is unnecessary.
Source: https://oeis.org/A261345
-/

namespace QuadraticPrimeDivisors

/-- Pairs `(p, k)` with `p` prime and `p ∣ k² + 1`, sorted by `p`. -/
private def witnesses : List (ℕ × ℕ) :=
  [(2, 1), (5, 2), (13, 5), (17, 4), (29, 12), (37, 6),
   (41, 9), (53, 23), (61, 11), (73, 27), (89, 34), (97, 22),
   (101, 10), (109, 33), (113, 15), (137, 37), (149, 44), (157, 28),
   (173, 80), (181, 19), (193, 81), (197, 14), (229, 107), (233, 89),
   (241, 64), (257, 16), (269, 82), (277, 60), (281, 53), (293, 138),
   (313, 25), (317, 114), (337, 148), (349, 136), (353, 42), (373, 104),
   (389, 115), (397, 63), (401, 20), (409, 143), (421, 29), (433, 179),
   (449, 67), (457, 109), (461, 48), (541, 52), (557, 118), (569, 86),
   (577, 24), (593, 77), (601, 125), (613, 35), (617, 194), (641, 154),
   (653, 149), (661, 106), (673, 58), (677, 26), (701, 135), (709, 96),
   (757, 87), (761, 39), (769, 62), (877, 151), (937, 196), (941, 97),
   (997, 161), (1013, 45), (1061, 103), (1129, 168), (1153, 140), (1193, 186),
   (1201, 49), (1217, 78), (1277, 113), (1297, 36), (1301, 51), (1549, 88),
   (1601, 40), (1613, 127), (1621, 166), (1693, 92), (1741, 59), (1861, 61),
   (1877, 137), (2069, 164), (2081, 102), (2113, 65), (2161, 147), (2333, 108),
   (2341, 153), (2381, 69), (2521, 71), (2657, 163), (2777, 190), (2789, 167),
   (2917, 54), (3121, 79), (3137, 56), (3613, 85), (3881, 197), (4357, 66),
   (4513, 95), (4621, 152), (4993, 158), (5101, 101), (5477, 74), (6337, 178),
   (7057, 84), (7069, 188), (7321, 121), (7841, 198), (8101, 90), (8581, 131),
   (8837, 94), (9661, 139), (9941, 141), (10513, 145), (12101, 110), (12641, 159),
   (13457, 116), (13613, 165), (14281, 169), (14401, 120), (14621, 171), (15313, 175),
   (15377, 124), (15877, 126), (16381, 181), (16901, 130), (17957, 134), (19013, 195),
   (19801, 199), (21317, 146), (22501, 150), (24337, 156), (25601, 160), (28901, 170),
   (30977, 176), (32401, 180), (33857, 184)]

/-- Trial division through the square root certifies primality of each witness. -/
private def trial (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt + 1)).all fun d => d < 2 || p % d != 0

private theorem prime_of_trial {p : ℕ} (h : trial p = true) : p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, fun d hd hds hdiv => ?_⟩
  have ht := h.2 d (List.mem_range.mpr (by omega))
  simp [show ¬d < 2 by omega, Nat.mod_eq_zero_of_dvd hdiv] at ht

private def valid (w : ℕ × ℕ) : Bool :=
  trial w.1 && decide (1 ≤ w.2) && decide (w.1 ∣ w.2 ^ 2 + 1)

set_option maxRecDepth 16000 in
private theorem witnesses_valid : witnesses.all valid = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem primes_distinct : (witnesses.map Prod.fst).Nodup := by decide +kernel

private def eligible (n : ℕ) : List ℕ :=
  (witnesses.filter fun w => decide (w.2 ≤ n)).map Prod.fst

set_option maxRecDepth 16000 in
private theorem counts : (List.range 201).all (fun n => decide (5*n ≤ 8*(eligible n).length)) = true := by
  decide +kernel

private theorem lower_bound (n : ℕ) : (eligible n).length ≤ OMA.S_oeis_a261345.a n := by
  have distinct : (eligible n).Nodup := (List.filter_sublist.map Prod.fst).nodup primes_distinct
  rw [← List.toFinset_card_of_nodup distinct]
  apply Finset.card_le_card
  intro p hp
  have hlist : p ∈ eligible n := List.mem_toFinset.mp hp
  obtain ⟨⟨q,k⟩, hw, rfl⟩ := List.mem_map.mp hlist
  obtain ⟨hw, hkn⟩ := List.mem_filter.mp hw
  have good := List.all_eq_true.mp witnesses_valid (q,k) hw
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at good
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨good.1.2, of_decide_eq_true hkn⟩,
    Nat.mem_primeFactors.mpr ⟨prime_of_trial good.1.1, good.2, by positivity⟩⟩

end QuadraticPrimeDivisors

open QuadraticPrimeDivisors in
theorem OMA.solution : OMA.R_oeis_a261345_R1.H1 := by
  intro n hn hmax
  have hc := List.all_eq_true.mp counts n (List.mem_range.mpr (by omega))
  have hc' : 5 * n ≤ 8 * (eligible n).length := of_decide_eq_true hc
  have hb := lower_bound n
  have hpos : 0 < OMA.S_oeis_a261345.a n := by omega
  apply (div_le_div_iff₀ (by exact_mod_cast hpos) (by norm_num)).mpr
  exact_mod_cast (show n * 5 ≤ 8 * OMA.S_oeis_a261345.a n by omega)
