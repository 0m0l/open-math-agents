import OMAReductions.R_oeis_a332664_R1_H2_R1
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

private def exceptions5 : List Nat := [23, 24, 44, 56, 71, 79, 88, 95, 120, 135, 140, 143, 152, 156, 167, 184, 188, 191, 215, 216, 239,
  255, 286, 287, 303, 383, 415, 431, 591, 750, 783, 807, 815, 838, 908, 959, 975, 1080, 1135,
  1151, 1164, 1199, 1311, 1366, 1487, 1542, 1647, 1663, 1759, 1784, 1823, 1839, 1916, 1948, 1983,
  2014, 2015, 2079, 2110, 2159, 2191, 2303, 2319, 2367, 2415, 2463, 2631, 2686, 2687, 2719, 2831,
  2895, 2915, 2975, 3023, 3055, 3071, 3819, 3839, 3840, 4303, 4556, 5327, 5843, 5948, 6943, 6987,
  7064, 7548, 7768, 9048, 9152, 9528, 10111, 11244, 11279, 11928, 12047, 13388, 13884, 14412,
  14467, 15000, 15864, 15996, 16271, 26303, 31231, 41932, 42163, 69599, 79807, 79948, 126623,
  146687]

set_option maxHeartbeats 150000 in
set_option maxRecDepth 8192 in
private theorem certificate5 : repMask 5 384 11 11 % 2 ^ 147456 =
    (2 ^ 147456 - 1) ^^^ spread exceptions5 1 := by
  decide +kernel

private def exceptions6 : List Nat := [23, 24, 44, 56, 71, 79, 88, 95, 120, 135, 140, 143, 152, 156, 167, 184, 188, 191, 215, 216, 239,
  255, 287, 303, 376, 383, 415, 431, 527, 575, 591, 623, 671, 719, 751, 760, 863, 888, 895, 1048,
  1087, 1112, 1199, 1247, 1255, 1311, 1535, 1542, 1560, 1647, 1663, 1759, 1784, 1836, 1871, 1983,
  2079, 2095, 2136, 2191, 2200, 2319, 2392, 2431, 2455, 2496, 2508, 2655, 2687, 2767, 2831, 2879,
  3004, 3055, 3064, 3103, 3504, 4127, 4156, 5471, 6136, 6540, 6844, 6988, 7512, 8152, 8159, 9340,
  9503, 9519, 9880, 10924, 11007, 11743, 12527, 13068, 13372, 14380, 15052, 15096, 15196, 15224,
  15423, 16559, 20255, 22815, 22904, 23615, 26303, 27647, 28319, 32351, 37484, 42431, 46463,
  55871]

set_option maxHeartbeats 150000 in
set_option maxRecDepth 8192 in
private theorem certificate6 : repMask 6 240 9 7 % 2 ^ 57344 =
    (2 ^ 57344 - 1) ^^^ spread exceptions6 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a332664_R1_H2_R1.H1 := by
  constructor
  · intro m hm
    exact classify 5 384 11 11 147456 m exceptions5 hm
      (by decide) (by decide) (by decide) certificate5
  · intro m hm
    exact classify 6 240 9 7 57344 m exceptions6 hm
      (by decide) (by decide) (by decide) certificate6
