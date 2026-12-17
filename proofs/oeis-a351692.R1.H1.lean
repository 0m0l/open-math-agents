import OMAReductions.R_oeis_a351692_R1
import Mathlib.Tactic.IntervalCases

/-!
The proof checks a table of the primes below 3000 and reduces prime-index lookup to
that table. A bounded decision over `k < n` then finds the seventeen zero indices
recorded in OEIS A351692.
-/

namespace A351692Finite

open OMA.S_oeis_a351692


private def primesBelow (b : ℕ) : List ℕ := (List.range b).filter fun p => decide p.Prime

private theorem bounded_prime_rank {b j : ℕ} (hj : j < (primesBelow b).length) :
    Nat.nth Nat.Prime j = (primesBelow b)[j] := by
  let f : ℕ → Prop := fun p => p < b ∧ p.Prime
  have hfin : (Set.ofPred f).Finite := (Set.finite_lt_nat b).subset fun _ h => h.1
  have hset : hfin.toFinset = (primesBelow b).toFinset := by
    ext p
    simp [primesBelow, Set.Finite.mem_toFinset, f]
  have hsorted : hfin.toFinset.sort = primesBelow b := by
    rw [hset]
    exact (List.toFinset_sort (r := (· ≤ ·)) (List.nodup_range.filter _)).mpr
      ((List.pairwise_lt_range.filter _).imp Nat.le_of_lt)
  have hj' : j < hfin.toFinset.card := by
    rw [← Finset.length_sort (r := (· ≤ ·)), hsorted]
    exact hj
  have hnth : Nat.nth f j = (primesBelow b)[j] := by
    rw [Nat.nth_eq_getD_sort hfin, hsorted, List.getD_eq_getElem _ _ hj]
  have hpar := Nat.nth_mem_of_lt_card hfin hj'
  have hprime : (Nat.nth f j).Prime := hpar.2
  have hcount : Nat.count Nat.Prime (Nat.nth f j) = j := by
    calc
      _ = Nat.count f (Nat.nth f j) := by
        simp only [Nat.count_eq_card_filter_range]
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨hlt, hprime'⟩ => ⟨hlt, hlt.trans hpar.1, hprime'⟩,
          fun ⟨hlt, _, hprime'⟩ => ⟨hlt, hprime'⟩⟩
      _ = j := Nat.count_nth_of_lt_card_finite hfin hj'
  have h := Nat.nth_count hprime
  rwa [hcount, hnth] at h

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
    53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private theorem smallPrimes_eq :
    smallPrimes = (List.range 113).filter (fun p => decide p.Prime) := by
  decide +kernel

private def quickPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all fun q => decide (q = n ∨ n % q ≠ 0)

private theorem quickPrime_eq {n : ℕ} (hn : n < 12600) : quickPrime n = decide n.Prime := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [quickPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, smallPrimes_eq,
    List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hn2, h⟩
    by_contra hnot
    have hm := Nat.minFac_sq_le_self (show 0 < n by omega) hnot
    have hbound : n.minFac < 113 := by
      by_contra hlarge
      have hsq := Nat.pow_le_pow_left (show 113 ≤ n.minFac by omega) 2
      omega
    have hprime := Nat.minFac_prime (show n ≠ 1 by omega)
    obtain hself | hrem := h n.minFac ⟨hbound, hprime⟩
    · exact hnot (hself ▸ hprime)
    · exact hrem (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun q ⟨_, hq⟩ => ?_⟩
    by_cases hmod : n % q = 0
    · exact Or.inl ((Nat.dvd_prime_two_le hp hq.two_le).mp (Nat.dvd_iff_mod_eq_zero.mpr hmod))
    · exact Or.inr hmod



private def primeData : ℕ → List ℕ
  | 0 => [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]
  | 1 => [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]
  | 2 => [307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449]
  | 3 => [457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
  | 4 => [601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743]
  | 5 => [751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887]
  | 6 => [907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049]
  | 7 => [1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193]
  | 8 => [1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327]
  | 9 => [1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499]
  | 10 => [1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637]
  | 11 => [1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789]
  | 12 => [1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949]
  | 13 => [1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099]
  | 14 => [2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243]
  | 15 => [2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399]
  | 16 => [2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549]
  | 17 => [2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699]
  | 18 => [2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843]
  | 19 => [2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999]
  | _ => []

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem primeData_block (b : ℕ) (hb : b < 20) :
    primeData b = (List.range' (b * 150) 150).filter quickPrime := by
  interval_cases b
  all_goals decide +kernel

private theorem blocks_range (w c : ℕ) :
    (List.range c).flatMap (fun i => List.range' (i * w) w) = List.range' 0 (c * w) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]
    simpa using (List.range'_append_1 (s := 0) (m := c * w) (n := w))

private def primeTable : List ℕ := (List.range 20).flatMap primeData

private theorem primeTable_eq : primeTable = primesBelow 3000 := by
  unfold primeTable primesBelow
  rw [List.range_eq_range' (n := 3000)]
  change _ = (List.range' 0 (20 * 150)).filter (fun p => decide p.Prime)
  rw [← blocks_range 150 20, List.filter_flatMap]
  apply List.flatMap_congr
  intro b hb
  have hbound := List.mem_range.mp hb
  rw [primeData_block b hbound]
  apply List.filter_congr
  intro n hn
  have hmem := List.mem_range'_1.mp hn
  exact quickPrime_eq (by omega)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem primeListLength : primeTable.length = 430 := by
  decide +kernel



private def tablePrime (i : ℕ) : ℕ := primeTable.getD (i - 1) 0

private theorem tablePrime_spec {i : ℕ} (hi : i ≤ 400) :
    tablePrime i = prime i ∧ tablePrime i < 3000 := by
  have hj : i - 1 < (primesBelow 3000).length := by
    rw [← primeTable_eq, primeListLength]
    omega
  have ht : tablePrime i = (primesBelow 3000)[i - 1] := by
    rw [tablePrime, primeTable_eq, List.getD_eq_getElem _ _ hj]
  refine ⟨ht.trans (bounded_prime_rank hj).symm, ?_⟩
  have hmem := List.getElem_mem (l := primesBelow 3000) (n := i - 1) hj
  rw [ht]
  exact List.mem_range.mp (List.mem_filter.mp hmem).1

private def valid (n k : ℕ) : Bool :=
  decide (1 ≤ k ∧ k < n) && quickPrime (tablePrime n + 2 * tablePrime (n - k)) &&
    quickPrime (tablePrime n + 2 * tablePrime (n + k))

private theorem valid_iff {n k : ℕ} (hn : n ≤ 200) : valid n k = true ↔ IsWitness n k := by
  by_cases h : 1 ≤ k ∧ k < n
  · have h0 := tablePrime_spec (i := n) (by omega)
    have h1 := tablePrime_spec (i := n - k) (by omega)
    have h2 := tablePrime_spec (i := n + k) (by omega)
    have hp1 : tablePrime n + 2 * tablePrime (n - k) < 12600 := by omega
    have hp2 : tablePrime n + 2 * tablePrime (n + k) < 12600 := by omega
    rw [valid, quickPrime_eq hp1, quickPrime_eq hp2, h0.1, h1.1, h2.1]
    simp [h.1, h.2, IsWitness]
  · simp [valid, h, IsWitness, ← and_assoc]

private def hasWitness (n : ℕ) : Bool := (List.range n).any (valid n)

private theorem hasWitness_iff {n : ℕ} (hn : n ≤ 200) :
    hasWitness n = true ↔ ∃ k, IsWitness n k := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
    exact ⟨k, (valid_iff hn).mp hk⟩
  · rintro ⟨k, hk⟩
    exact List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk.2.1, (valid_iff hn).mpr hk⟩

private def listed (n : ℕ) : Bool :=
  ([1, 5, 7, 14, 16, 17, 18, 19, 33, 34, 43, 54, 77, 78, 80, 101, 127] : List ℕ).contains n

private def zeroAt (n : ℕ) : Bool := decide (1 ≤ n) && !hasWitness n

private def coverage (n : ℕ) : Bool := if n ≤ 200 then zeroAt n == listed n else true

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem coverage_checked (b : ℕ) (hb : b < 21) :
    ((List.range' (b * 10) 10).all coverage) = true := by
  interval_cases b
  all_goals decide +kernel

theorem bounded_classification : OMA.R_oeis_a351692_R1.H1 := by
  intro n hn
  have hmem : n ∈ List.range' (n / 10 * 10) 10 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hc := List.all_eq_true.mp (coverage_checked (n / 10) (by omega)) n hmem
  have hc' : zeroAt n = listed n := by
    apply beq_iff_eq.mp
    simpa only [coverage, if_pos hn] using hc
  have hzero : zeroAt n = true ↔ 1 ≤ n ∧ ¬ ∃ k, IsWitness n k := by
    simp only [zeroAt, Bool.and_eq_true, decide_eq_true_eq, ← hasWitness_iff hn]
    cases hasWitness n <;> simp
  have hl : listed n = true ↔
      n ∈ ({1, 5, 7, 14, 16, 17, 18, 19, 33, 34, 43, 54, 77, 78, 80, 101, 127} : Set ℕ) := by
    simp [listed]
  rw [← hzero, ← hl, hc']

end A351692Finite

theorem OMA.solution : OMA.R_oeis_a351692_R1.H1 := by
  exact A351692Finite.bounded_classification
