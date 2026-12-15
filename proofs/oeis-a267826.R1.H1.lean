import OMAReductions.R_oeis_a267826_R1

namespace OMA.A267826Bits

open OMA.S_oeis_a267826

def orShift (M : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: L => orShift M L ||| (M <<< c)

theorem testBit_orShift (M n : ℕ) (L : List ℕ) :
    (orShift M L).testBit n = true ↔ ∃ c ∈ L, c ≤ n ∧ M.testBit (n - c) = true := by
  induction L with
  | nil => simp [orShift]
  | cons c L ih =>
    simp only [orShift, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (⟨d, hd, h⟩ | ⟨h1, h2⟩)
      · exact ⟨d, Or.inr hd, h⟩
      · exact ⟨c, Or.inl rfl, h1, h2⟩
    · rintro ⟨d, rfl | hd, h⟩
      · exact Or.inr h
      · exact Or.inl ⟨d, hd, h⟩

def cub (k : ℕ) : List ℕ := (List.range 36).map (fun w => k * w ^ 3)

def M4 : ℕ := orShift (orShift (orShift (orShift 1 (cub 1)) (cub 2)) (cub 3)) (cub 4)

def EL : List ℕ := [18, 22, 39, 60, 63, 74, 76, 77, 100, 103, 106, 107, 117, 126, 178, 180, 201, 215, 228, 230, 245, 271, 289, 291, 295, 315, 341, 356, 357, 393, 413, 419, 420, 480, 481, 523, 559, 606, 616, 671, 673, 705, 854, 855, 963, 980, 981, 998, 1103, 1121, 1130, 1298, 1484, 1510, 1643, 1729, 1849, 1916, 1934, 1946, 1950, 1951, 1975, 1991, 2070, 2168, 2506, 2621, 2799, 2836, 2848, 2850, 2965, 3092, 3171, 3182, 3323, 3339, 3393, 3414, 3667, 3788, 3846, 3938, 4094, 4184, 4606, 4981, 4988, 4990, 5310, 5338, 5822, 6130, 6398, 6502, 7419, 7420, 7522, 8119, 9297, 9411, 10185, 10305, 10580, 11267, 11722, 11871, 13465, 13860, 14844, 15928, 15951, 21015, 21053, 22149, 22688, 23884, 27093, 29137, 34974, 41405]

def Z : ℕ := (EL.map (2 ^ ·)).sum

set_option maxRecDepth 100000 in
theorem check1 : M4 &&& Z = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem check2 : (M4 ||| Z) &&& (2 ^ 41406 - 1) = 2 ^ 41406 - 1 := by decide +kernel


theorem cub_mem {k c : ℕ} : c ∈ cub k ↔ ∃ w < 36, k * w ^ 3 = c := by
  simp [cub]

theorem rep_iff (n : ℕ) (hn : n ≤ 41405) : Rep n ↔ M4.testBit n = true := by
  have one_bit : ∀ k, (1 : ℕ).testBit k = true ↔ k = 0 := by
    intro k
    rw [show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
    simp [eq_comm]
  simp only [M4, testBit_orShift, cub_mem, one_bit]
  constructor
  · rintro ⟨w, x, y, z, h⟩
    have bw : w < 36 := by
      by_contra hc
      have : 36 ^ 3 ≤ w ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have bx : x < 36 := by
      by_contra hc
      have : 36 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have byy : y < 36 := by
      by_contra hc
      have : 36 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have bz : z < 36 := by
      by_contra hc
      have : 36 ^ 3 ≤ z ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    refine ⟨4 * z ^ 3, ⟨z, bz, rfl⟩, by omega, 3 * y ^ 3, ⟨y, byy, rfl⟩, by omega,
      2 * x ^ 3, ⟨x, bx, rfl⟩, by omega, 1 * w ^ 3, ⟨w, bw, rfl⟩, by omega, by omega⟩
  · rintro ⟨_, ⟨z, -, rfl⟩, h4, _, ⟨y, -, rfl⟩, h3, _, ⟨x, -, rfl⟩, h2, _, ⟨w, -, rfl⟩, h1, h0⟩
    exact ⟨w, x, y, z, by omega⟩

theorem EL_sorted : EL.SortedLT := by decide +kernel

theorem mem_EL (n : ℕ) : n ∈ EL ↔ Z.testBit n = true := by
  rw [← Nat.mem_bitIndices, Z, Nat.bitIndices_sum_map_two_pow EL_sorted]

theorem EL_le : ∀ n ∈ EL, n ≤ 41405 := by decide +kernel

theorem key (n : ℕ) : (n ≤ 41405 ∧ ¬ Rep n) ↔ n ∈ EL := by
  constructor
  · rintro ⟨hn, hr⟩
    rw [rep_iff n hn] at hr
    rw [mem_EL]
    have h2 := congrArg (fun t => Nat.testBit t n) check2
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one] at h2
    have : n < 41406 := by omega
    simp [this] at h2
    simp_all
  · intro h
    have hn := EL_le n h
    refine ⟨hn, ?_⟩
    rw [rep_iff n hn]
    rw [mem_EL] at h
    have h1 := congrArg (fun t => Nat.testBit t n) check1
    simp only [Nat.testBit_and, Nat.zero_testBit] at h1
    simp_all

theorem card_EL : EL.toFinset.card = 122 := by decide +kernel

theorem H1' : Set.ncard {n : ℕ | n ≤ 41405 ∧ ¬ Rep n} = 122 ∧ ¬ Rep 41405 := by
  have hs : {n : ℕ | n ≤ 41405 ∧ ¬ Rep n} = ↑EL.toFinset := by
    ext n
    simp [key]
  refine ⟨by rw [hs, Set.ncard_coe_finset, card_EL], ((key 41405).mpr (by decide)).2⟩

end OMA.A267826Bits

theorem OMA.solution : OMA.R_oeis_a267826_R1.H1 := OMA.A267826Bits.H1'
