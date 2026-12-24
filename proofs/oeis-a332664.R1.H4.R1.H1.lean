import OMAReductions.R_oeis_a332664_R1_H4_R1
import Mathlib

open OMA.S_oeis_a332664

/-- Shift a mask by each element of a list and take the union. -/
private def spread (l : List Nat) (bits : Nat) : Nat :=
  l.foldr (fun q acc => (bits <<< q) ||| acc) 0

private theorem spread_bit (l : List Nat) (bits m : Nat) :
    (spread l bits).testBit m = true ↔
      ∃ q ∈ l, q ≤ m ∧ bits.testBit (m - q) = true := by
  induction l with
  | nil => simp [spread]
  | cons p l ih =>
    change ((bits <<< p) ||| spread l bits).testBit m = true ↔ _
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (⟨hle, hbit⟩ | ⟨q, hq, hle, hbit⟩)
      · exact ⟨p, Or.inl rfl, hle, hbit⟩
      · exact ⟨q, Or.inr hq, hle, hbit⟩
    · rintro ⟨q, (rfl | hq), hle, hbit⟩
      · exact Or.inl ⟨hle, hbit⟩
      · exact Or.inr ⟨q, hq, hle, hbit⟩

private theorem list_bits (l : List Nat) (m : Nat) :
    (spread l 1).testBit m = true ↔ m ∈ l := by
  rw [spread_bit]
  constructor
  · rintro ⟨q, hq, hle, hbit⟩
    change (2 ^ 0 : Nat).testBit (m - q) = true at hbit
    have hzero : 0 = m - q := by
      simpa only [Nat.testBit_two_pow, decide_eq_true_eq] using hbit
    have hmq : m = q := by omega
    exact hmq ▸ hq
  · intro hm
    exact ⟨m, hm, Nat.le_refl _, by simp⟩

private def powers (d cap : Nat) : List Nat :=
  (List.range cap).map fun t => t ^ d

private theorem powers_bit (d cap bits m : Nat) :
    (spread (powers d cap) bits).testBit m = true ↔
      ∃ t < cap, t ^ d ≤ m ∧ bits.testBit (m - t ^ d) = true := by
  rw [spread_bit]
  constructor
  · rintro ⟨q, hq, hle, hbit⟩
    rcases List.mem_map.1 hq with ⟨t, ht, rfl⟩
    exact ⟨t, List.mem_range.1 ht, hle, hbit⟩
  · rintro ⟨t, ht, hle, hbit⟩
    exact ⟨t ^ d, List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩, hle, hbit⟩

private def repMask (d side fifth other : Nat) : Nat :=
  spread (powers d other) (spread (powers 5 fifth)
    (spread (powers 2 side) (spread (powers 2 side) 1)))

private theorem base_lt {t e n cut cap : Nat} (ht : t ^ e ≤ n)
    (hn : n < cut) (hc : cut ≤ cap ^ e) : t < cap := by
  by_cases hle : cap ≤ t
  · have hpow := Nat.pow_le_pow_left hle e
    omega
  · omega

private theorem rep_bit (d side fifth other cut m : Nat) (hm : m < cut)
    (hside : cut ≤ side ^ 2) (hfifth : cut ≤ fifth ^ 5) (hother : cut ≤ other ^ d) :
    (repMask d side fifth other).testBit m = true ↔
      ∃ x y z w : Nat, m = x ^ 2 + y ^ 2 + z ^ 5 + w ^ d := by
  unfold repMask
  simp only [powers_bit]
  constructor
  · rintro ⟨w, _, hw, z, _, hz, y, _, hy, x, _, hx, hb⟩
    change (2 ^ 0 : Nat).testBit (m - w ^ d - z ^ 5 - y ^ 2 - x ^ 2) = true at hb
    have hzero : 0 = m - w ^ d - z ^ 5 - y ^ 2 - x ^ 2 := by
      simpa only [Nat.testBit_two_pow, decide_eq_true_eq] using hb
    exact ⟨x, y, z, w, by omega⟩
  · rintro ⟨x, y, z, w, hsum⟩
    have hx := base_lt (show x ^ 2 ≤ m by omega) hm hside
    have hy := base_lt (show y ^ 2 ≤ m by omega) hm hside
    have hz := base_lt (show z ^ 5 ≤ m by omega) hm hfifth
    have hw := base_lt (show w ^ d ≤ m by omega) hm hother
    refine ⟨w, hw, by omega, z, hz, by omega, y, hy, by omega, x, hx, by omega, ?_⟩
    have hzero : m - w ^ d - z ^ 5 - y ^ 2 - x ^ 2 = 0 := by omega
    rw [hzero]
    decide

private theorem classify (d side fifth other cut m : Nat) (l : List Nat) (hm : m < cut)
    (hside : cut ≤ side ^ 2) (hfifth : cut ≤ fifth ^ 5) (hother : cut ≤ other ^ d)
    (hc : repMask d side fifth other % 2 ^ cut = (2 ^ cut - 1) ^^^ spread l 1) :
    (¬ ∃ x y z w : Nat, m = x ^ 2 + y ^ 2 + z ^ 5 + w ^ d) ↔ m ∈ l := by
  rw [← rep_bit d side fifth other cut m hm hside hfifth hother, ← list_bits l m]
  have hbit := congrArg (fun t : Nat => t.testBit m) hc
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    hm, decide_true, Bool.true_and] at hbit
  rw [hbit]
  cases (spread l 1).testBit m <;> decide

private theorem finite_count (d side fifth other cut count : Nat) (l : List Nat)
    (hside : cut ≤ side ^ 2) (hfifth : cut ≤ fifth ^ 5) (hother : cut ≤ other ^ d)
    (hc : repMask d side fifth other % 2 ^ cut = (2 ^ cut - 1) ^^^ spread l 1)
    (hb : l.all (fun t => decide (t < cut)) = true) (hcard : l.toFinset.card = count) :
    Set.ncard {m : ℕ | m < cut ∧ m ∈ NotRep d} = count := by
  have hset : {m : ℕ | m < cut ∧ m ∈ NotRep d} = (l.toFinset : Set ℕ) := by
    ext m
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨hm, hnot⟩
      exact (classify d side fifth other cut m l hm hside hfifth hother hc).mp hnot
    · intro hm
      have hlt : m < cut := of_decide_eq_true (List.all_eq_true.mp hb m hm)
      exact ⟨hlt, (classify d side fifth other cut m l hlt hside hfifth hother hc).mpr hm⟩
  rw [hset, Set.ncard_coe_finset, hcard]

private theorem card_of_chain (l : List Nat) (hs : l.IsChain (· < ·)) :
    l.toFinset.card = l.length :=
  List.toFinset_card_of_nodup (List.isChain_iff_pairwise.mp hs).nodup

private def exceptions9 : List Nat := [23, 24, 44, 56, 71, 79, 88, 95, 120, 135, 140, 143, 152, 156, 167, 184, 188, 191, 215, 216, 224,
  239, 255, 286, 287, 303, 336, 376, 383, 384, 415, 431, 471, 480, 519, 527, 575, 591, 623, 671,
  716, 719, 750, 751, 783, 814, 815, 863, 887, 888, 895, 959, 975, 991, 992, 1007, 1087, 1103,
  1112, 1135, 1151, 1199, 1247, 1295, 1311, 1359, 1391, 1439, 1443, 1487, 1503, 1535, 1542, 1560,
  1580, 1583, 1607, 1647, 1663, 1679, 1727, 1759, 1784, 1823, 1836, 1839, 1871, 1895, 1916, 1919,
  1959, 1967, 1983, 2014, 2015, 2079, 2095, 2111, 2135, 2159, 2191, 2255, 2303, 2319, 2367, 2399,
  2415, 2431, 2432, 2444, 2447, 2463, 2543, 2567, 2575, 2591, 2631, 2655, 2672, 2687, 2719, 2732,
  2735, 2767, 2783, 2823, 2831, 2879, 2895, 2903, 2904, 2975, 3008, 3023, 3055, 3071, 3103, 3119,
  3324, 3455, 3596, 3599, 3660, 3808, 3819, 3884, 3939, 4044, 4156, 4268, 4320, 4462, 4463, 4556,
  4940, 4992, 5296, 5420, 5471, 5612, 5615, 5639, 5804, 6040, 6143, 6183, 6264, 6348, 6360, 6476,
  6528, 6936, 6943, 6987, 6988, 7039, 7040, 7052, 7063, 7151, 7212, 7295, 7340, 7500, 7608, 7628,
  8159, 8204, 8396, 8495, 8559, 8952, 8972, 9016, 9167, 9203, 9260, 9503, 9528, 9644, 9708, 9935,
  10111, 10175, 10220, 10316, 10392, 10511, 10540, 10716, 10908, 10940, 10968, 10988, 11007,
  11183, 11276, 11295, 11372, 11519, 11640, 11743, 11744, 11772, 12024, 12236, 12364, 12527,
  12695, 12732, 12767, 12839, 13031, 13068, 13100, 13199, 13372, 13388, 13631, 13676, 13823,
  13871, 13884, 14104, 14143, 14207, 14335, 14412, 14488, 14720, 14808, 14816, 14860, 14972,
  14988, 14999, 15000, 15116, 15160, 15196, 15215, 15224, 15308, 15423, 15439, 15487, 15500,
  15551, 15564, 15692, 15964, 16056, 16076, 16207, 16223, 16391, 16412, 16428, 16556, 16559,
  16620, 16655, 16991, 17503, 17567, 18647, 19583, 20255, 20703, 20927, 22271, 22815, 23615,
  24334, 25631, 26303, 26911, 28319, 29535, 29663, 29878, 30335, 30623, 30847, 31231, 31263,
  31679, 33023, 34367, 34870, 35711, 36159, 36383, 38307, 38446, 40062, 40767, 43775, 45791,
  48479, 52783, 53407, 53855, 56518, 56543, 61855, 66335, 67839, 69775, 74623, 84383, 85119,
  85711, 87391, 91951, 92447, 92831, 95071, 96351, 96415, 97583, 97839, 100063, 100223, 101887,
  102511, 104479, 105151, 105294, 106943, 107935, 108511, 110303, 110863, 121983, 122415, 134719,
  137887, 138527, 141439, 143711, 147039, 148918, 150463, 152639, 152671, 153967, 155327, 164719,
  165887, 171007, 180639, 201774, 217727, 254072, 255311, 256415, 263519, 299807, 344095, 606239]

set_option maxHeartbeats 300000 in
set_option maxRecDepth 8192 in
private theorem certificate9 : repMask 9 784 15 5 % 2 ^ 614400 =
    (2 ^ 614400 - 1) ^^^ spread exceptions9 1 := by
  decide +kernel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a332664_R1_H4_R1.H1 := by
  have hcard : exceptions9.toFinset.card = 381 := by
    rw [card_of_chain _ (by decide +kernel)] <;> decide +kernel
  exact finite_count 9 784 15 5 614400 381 exceptions9
    (by decide) (by decide) (by decide) certificate9
    (by decide +kernel) hcard
