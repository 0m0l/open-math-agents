import OMAReductions.R_oeis_a213047_R1

-- Credit: @damred
-- Check the prime table including all intervening gaps.
open OMA.S_oeis_a213047

private def passes (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt + 1)).all fun d => decide (2 ≤ d → ¬ d ∣ p)

private theorem passes_iff (p : ℕ) : passes p = true ↔ p.Prime := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Nat.lt_succ_iff, Nat.prime_def_le_sqrt]
  exact ⟨fun ⟨h, f⟩ => ⟨h, fun d a b => f d b a⟩, fun ⟨h, f⟩ => ⟨h, fun d a b => f d b a⟩⟩

private def validFrom (a : ℕ) (ps : List ℕ) : Bool :=
  match ps with
  | [] => true
  | p :: rest =>
    (decide (a ≤ p) && passes p &&
      (List.range (p-a)).all (fun i => !(passes (a+i)))) && validFrom (p+1) rest

private theorem primeIndex (ps : List ℕ) (a i : ℕ) (hv : validFrom a ps = true)
    (hi : i < ps.length) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime a + i) = ps.getD i 0 := by
  induction ps generalizing a i with
  | nil => simp at hi
  | cons p rest ih =>
    simp only [validFrom, Bool.and_eq_true, decide_eq_true_eq, passes_iff, List.all_eq_true,
      List.mem_range, Bool.not_eq_true', Bool.eq_false_iff] at hv
    obtain ⟨⟨⟨hle, hp⟩, gap⟩, tail⟩ := hv
    have same (j : ℕ) (hj : j ≤ p-a) : Nat.count Nat.Prime (a+j) = Nat.count Nat.Prime a := by
      induction j with
      | zero => rfl
      | succ j step =>
        rw [← Nat.add_assoc, Nat.count_succ, if_neg (fun h => gap j (by omega) ((passes_iff _).mpr h)), Nat.add_zero]
        exact step (by omega)
    have hcount := same (p-a) le_rfl
    rw [Nat.add_sub_of_le hle] at hcount
    cases i with
    | zero =>
      rw [Nat.add_zero, ← hcount, Nat.nth_count hp, List.getD_cons_zero]
    | succ i =>
      have next := ih (p+1) i tail (by simpa using hi)
      rw [Nat.count_succ, if_pos hp, hcount] at next
      rw [List.getD_cons_succ, show Nat.count Nat.Prime a + (i+1) =
        Nat.count Nat.Prime a + 1 + i by omega]
      exact next

private def primes : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
  383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
  577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
  769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
  877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977,
  983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187,
  1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
  1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
  1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613,
  1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733,
  1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867,
  1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
  1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087,
  2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213,
  2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333,
  2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
  2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557,
  2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687,
  2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789,
  2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
  2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037,
  3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181,
  3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307,
  3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
  3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539,
  3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643,
  3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769,
  3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907,
  3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019,
  4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139,
  4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261,
  4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409,
  4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523,
  4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637]

-- The differences to the right of column zero come from a single
-- triangle on the primes. All starting indices share those rows.
private def dif : List ℕ → List ℕ
  | x :: y :: xs => (x - y + (y - x)) :: dif (y :: xs)
  | _ => []

private def triangle : ℕ → List ℕ
  | 0 => primes
  | k+1 => dif (triangle k)

-- By row 23, columns arising from the odd primes have entries
-- zero or two. After dividing by two, each difference is XOR.
private def pack : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.bit (a == 2) (pack l)

private def bits : ℕ → ℕ
  | 0 => pack (triangle 23)
  | k+1 => let b := bits k; b ^^^ (b >>> 1)

private def digit (b : Bool) : ℕ := if b then 2 else 0

private def entry (m i : ℕ) : ℕ :=
  if i < 23 then (triangle i).getD (m-1) 0
  else digit ((bits (i-23)).testBit (m-1))

private def lead (m : ℕ) : ℕ → ℕ
  | 0 => 2
  | k+1 =>
    let x := lead m k
    let y := entry m k
    x - y + (y - x)
-- A positive entry is a witness row at which the left edge equals one.
-- Zero entries are simply left out of the lower bound.
private def hits : List ℕ := [
  0, 2, 1, 2, 2, 9, 7, 14, 10, 17, 21, 27, 32, 0, 35,
  32, 43, 48, 50, 54, 59, 0, 71, 69, 48, 75, 74, 100, 80, 85,
  77, 115, 105, 110, 102, 137, 139, 147, 148, 159, 156, 0, 151, 144, 156,
  166, 167, 148, 222, 0, 209, 0, 214, 219, 249, 245, 226, 241, 234, 267,
  243, 233, 256, 292, 290, 269, 283, 0, 297, 321, 346, 344, 324, 352, 0,
  376, 378, 349, 376, 385, 0, 370, 398, 414, 416, 405, 417, 419, 0, 437,
  443, 0, 451, 0, 463, 495, 450, 458, 0, 0, 524]

private def checkHit (m : ℕ) : Bool :=
  let t := hits.getD m 0
  t == 0 || (decide ((m = 1 → t ≤ 23) ∧ m - 1 + t < primes.length) &&
    decide (t ≤ primes.getD (m-1) 0) && lead m t == 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem certified : (List.range 101).all checkHit = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem tableOK : validFrom 0 primes = true := by
  decide +kernel

private theorem indexOK {j : ℕ} (hj : j < primes.length) :
    primes.getD j 0 = Nat.nth Nat.Prime j := by
  simpa only [Nat.count_zero, Nat.zero_add] using (primeIndex primes 0 j tableOK hj).symm

private theorem difAt (l : List ℕ) (j : ℕ) (hj : j + 1 < l.length) :
    (dif l).getD j 0 =
      l.getD j 0 - l.getD (j+1) 0 + (l.getD (j+1) 0 - l.getD j 0) := by
  induction j generalizing l with
  | zero =>
    match l with
    | [] | [_] => simp at hj
    | x :: y :: xs => rfl
  | succ j ih =>
    match l with
    | [] | [_] => simp at hj
    | x :: y :: xs =>
      rw [dif, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
      apply ih
      simp only [List.length_cons] at hj ⊢
      omega

private theorem difLength (l : List ℕ) : (dif l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y ys =>
      rw [dif, List.length_cons, ih]
      simp

private theorem triLength (i : ℕ) : (triangle i).length = primes.length - i := by
  induction i with
  | zero => rw [triangle, Nat.sub_zero]
  | succ i ih => rw [triangle, difLength, ih]; omega

private theorem tailOK (m i j : ℕ) (h : m - 1 + j + i < primes.length) :
    (triangle i).getD (m - 1 + j) 0 = row m i (j+1) := by
  induction i generalizing j with
  | zero =>
    rw [Nat.add_zero] at h
    rw [triangle, indexOK h, row, if_neg (by omega), Nat.add_sub_cancel]
  | succ i ih =>
    rw [triangle, difAt _ _ (by rw [triLength]; omega), Nat.add_assoc,
      ih j (by omega), ih (j+1) (by omega), row]
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem small : (triangle 23).tail.all (fun a => a == 0 || a == 2) = true := by
  decide +kernel

private theorem packed (l : List ℕ) (j : ℕ) (hj : j < l.length)
    (h : l.all (fun a => a == 0 || a == 2) = true) :
    digit ((pack l).testBit j) = l.getD j 0 := by
  induction j generalizing l with
  | zero =>
    cases l with
    | nil => simp at hj
    | cons x xs =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      rw [pack, Nat.testBit_bit_zero, List.getD_cons_zero]
      rcases h.1 with rfl | rfl <;> decide
  | succ j ih =>
    cases l with
    | nil => simp at hj
    | cons x xs =>
      rw [pack, Nat.testBit_bit_succ, List.getD_cons_succ]
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact ih xs (by simpa using hj) h.2

private theorem bitsOK (k j : ℕ) (hj : 0 < j) (h : j + (23+k) < primes.length) :
    digit ((bits k).testBit j) = (triangle (23+k)).getD j 0 := by
  induction k generalizing j with
  | zero =>
    have len : j < (triangle 23).length := by rw [triLength]; omega
    have H := small
    rw [bits, Nat.add_zero]
    generalize triangle 23 = l at H len ⊢
    cases l with
    | nil => simp at len
    | cons x xs =>
      obtain _ | j := j
      · omega
      rw [pack, Nat.testBit_bit_succ, List.getD_cons_succ]
      exact packed xs j (by simpa using len) H
  | succ k ih =>
    rw [show 23 + (k+1) = (23+k)+1 by omega, triangle, difAt _ _ (by rw [triLength]; omega),
      ← ih j hj (by omega), ← ih (j+1) (by omega) (by omega)]
    simp only [bits, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm 1 j]
    cases (bits k).testBit j <;> cases (bits k).testBit (j+1) <;> decide

private theorem entryOK (m i : ℕ) (h : m - 1 + i < primes.length) (hm : 1 < m ∨ i < 23) :
    entry m i = row m i 1 := by
  have ht := tailOK m i 0 (by omega)
  simp only [Nat.add_zero] at ht
  rw [← ht]
  unfold entry
  split
  · rfl
  · rw [bitsOK _ _ (by omega) (by omega), show 23 + (i - 23) = i by omega]

private theorem leadOK (m i : ℕ) (h : m - 1 + i < primes.length) (hm : 1 < m ∨ i ≤ 23) :
    lead m i = row m i 0 := by
  induction i with
  | zero => simp [lead, row]
  | succ i ih =>
    rw [lead, row]
    rw [entryOK m i (by omega) (by omega), ih (by omega) (by omega)]
    exact (show ∀ x y : ℕ, x - y + (y - x) = ((y : ℤ) - x).natAbs by
      intro x y; omega) (row m i 0) (row m i 1)

private def wins (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m => hits.getD m 0 ≠ 0)

open Classical in
private theorem wins_le (N : ℕ) (hN : N ≤ 100) :
    (wins N).card ≤ ((Finset.Icc 1 N).filter (fun m =>
      1 ≤ A212990 m ∧ A212990 m ≤ Nat.nth Nat.Prime (m - 1))).card := by
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hb, hn⟩ := Finset.mem_filter.mp hm
  have hmN := (Finset.mem_Icc.mp hb).2
  have ok := List.all_eq_true.mp certified m (List.mem_range.mpr (by omega))
  simp only [checkHit, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨one, hs⟩, hp⟩, ht⟩ := ok.resolve_left hn
  rw [indexOK (by omega)] at hp
  have hm1 := (Finset.mem_Icc.mp hb).1
  rw [leadOK m _ hs (by omega)] at ht
  exact Finset.mem_filter.mpr ⟨hb, (OMA.R_oeis_a213047_R1.exists_hit_le_iff _ _).mp
    ⟨hits.getD m 0, by omega, hp, ht⟩⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prefixes : ∀ i : Fin 101, 7 ≤ i.val → i.val < 2 * (wins i.val).card := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a213047_R1.H2 := by
  unfold OMA.R_oeis_a213047_R1.H2
  constructor
  · intro N lo hi
    have h : N < 2 * (wins N).card := prefixes ⟨N, by omega⟩ lo
    exact h.trans_le (Nat.mul_le_mul_left 2 (wins_le N hi))
  · have h : (wins 100).card = 87 := by decide +kernel
    have hle := wins_le 100 le_rfl
    omega
