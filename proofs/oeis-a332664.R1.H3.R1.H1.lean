import OMAReductions.R_oeis_a332664_R1_H3_R1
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
    simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨hm, hnot⟩
      exact (classify d side fifth other cut m l hm hside hfifth hother hc).mp hnot
    · intro hm
      have hlt : m < cut := of_decide_eq_true (List.all_eq_true.mp hb m hm)
      exact ⟨hlt, (classify d side fifth other cut m l hlt hside hfifth hother hc).mpr hm⟩
  rw [hset, Set.ncard_coe_finset, hcard]

private def exceptions7 : List Nat := [23, 24, 44, 56, 71, 79, 88, 95, 120, 135, 140, 143, 152, 156, 167, 184, 188, 191, 215, 216, 239,
  255, 287, 303, 383, 415, 431, 527, 575, 591, 623, 671, 716, 719, 750, 751, 783, 815, 863, 887,
  888, 895, 908, 959, 975, 991, 1007, 1079, 1087, 1103, 1112, 1135, 1151, 1199, 1247, 1295, 1311,
  1359, 1376, 1391, 1439, 1487, 1503, 1535, 1580, 1583, 1607, 1647, 1663, 1679, 1727, 1759, 1772,
  1823, 1839, 1871, 1895, 1911, 1916, 1919, 1948, 1967, 1983, 2015, 2060, 2079, 2095, 2110, 2111,
  2159, 2231, 2903, 2924, 3095, 3192, 3939, 4247, 4462, 5799, 5806, 7041, 7052, 7318, 10294,
  10392, 11928, 15214, 15991, 63703]

set_option maxHeartbeats 300000 in
set_option maxRecDepth 8192 in
private theorem certificate7 : repMask 7 264 10 5 % 2 ^ 69632 =
    (2 ^ 69632 - 1) ^^^ spread exceptions7 1 := by
  decide +kernel

private def exceptions8 : List Nat := [23, 24, 44, 56, 71, 79, 88, 95, 120, 135, 140, 143, 152, 156, 167, 184, 188, 191, 215, 216, 224,
  239, 255, 287, 303, 376, 383, 415, 431, 471, 480, 527, 575, 591, 623, 671, 716, 719, 751, 783,
  807, 815, 838, 863, 895, 959, 975, 991, 1006, 1007, 1080, 1087, 1103, 1135, 1151, 1164, 1199,
  1247, 1248, 1255, 1295, 1311, 1335, 1359, 1391, 1439, 1487, 1503, 1535, 1580, 1583, 1647, 1663,
  1679, 1727, 1759, 1772, 1823, 1836, 1839, 1871, 1919, 1948, 1967, 1983, 2014, 2015, 2060, 2079,
  2095, 2111, 2159, 2191, 2200, 2255, 2303, 2319, 2367, 2392, 2399, 2415, 2431, 2447, 2455, 2463,
  2486, 2487, 2543, 2567, 2575, 2591, 2655, 2686, 2687, 2699, 2700, 2719, 2732, 2735, 2767, 2783,
  2823, 2831, 2879, 2895, 2915, 2975, 3004, 3023, 3055, 3064, 3071, 3084, 3095, 3103, 3119, 3180,
  3552, 3596, 3808, 3939, 3951, 4156, 4524, 5327, 5420, 5471, 5644, 5740, 5843, 5856, 6040, 6047,
  6136, 6476, 6540, 6975, 6988, 7063, 7647, 8272, 8952, 9016, 9048, 9228, 9516, 9644, 10223,
  10348, 10511, 10924, 11212, 11928, 12364, 12447, 12588, 13036, 13356, 13804, 13919, 14380,
  15052, 15116, 15564, 16620, 19439, 20440, 20703, 22552, 22655, 23711, 24479, 24719, 24895,
  26080, 27359, 30847, 31199, 33695, 38796, 43775, 44015, 44607, 46319, 46623, 46943, 47103,
  47320, 49983, 51071, 51543, 51640, 52351, 52575, 53015, 54239, 56543, 57752, 58508, 58559,
  60095, 60920, 62207, 63079, 63615, 63791, 65375, 72448, 73752, 96856, 115295, 117855, 118104,
  127679, 133016, 133311, 149580, 155992, 158680, 174460, 201063, 215007, 314943, 352375, 353087]

set_option maxHeartbeats 300000 in
set_option maxRecDepth 8192 in
private theorem certificate8 : repMask 8 601 13 5 % 2 ^ 360448 =
    (2 ^ 360448 - 1) ^^^ spread exceptions8 1 := by
  decide +kernel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a332664_R1_H3_R1.H1 := by
  constructor
  · exact finite_count 7 264 10 5 69632 109 exceptions7
      (by decide) (by decide) (by decide) certificate7
      (by decide +kernel) (by decide +kernel)
  · exact finite_count 8 601 13 5 360448 245 exceptions8
      (by decide) (by decide) (by decide) certificate8
      (by decide +kernel) (by decide +kernel)
