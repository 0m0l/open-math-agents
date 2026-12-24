import OMAReductions.R_oeis_a209320_R1
import Mathlib

/-
  Every n with 3000 < n ≤ 3150 has 2n = p+q with p, q prime and p+1, q-1 practical.
  The leftover is every n > 3150.
-/

namespace OMA.R_oeis_a209320_R1_H2_R1

open OMA.S_oeis_a209320

private def covering : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ∉ ds ∧ d ≤ ds.sum + 1) && covering ds

private theorem covers (ds : List ℕ) (h : covering ds = true) (k : ℕ) (hk : k ≤ ds.sum) :
    ∃ s : Finset ℕ, s ⊆ ds.toFinset ∧ ∑ d ∈ s, d = k := by
  induction ds generalizing k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    simp only [covering, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hf, hd⟩, hds⟩ := h
    simp only [List.sum_cons] at hk
    rw [List.toFinset_cons]
    by_cases ht : k ≤ ds.sum
    · obtain ⟨s, hs, he⟩ := ih hds k ht
      exact ⟨s, hs.trans (Finset.subset_insert _ _), he⟩
    · obtain ⟨s, hs, he⟩ := ih hds (k - d) (by omega)
      have hn : d ∉ s := fun hm => hf (List.mem_toFinset.mp (hs hm))
      exact ⟨insert d s, Finset.insert_subset_insert _ hs, by rw [Finset.sum_insert hn, he]; omega⟩

private def Complete (S : Finset ℕ) : Prop :=
  ∀ k ≤ ∑ d ∈ S, d, ∃ t : Finset ℕ, t ⊆ S ∧ ∑ d ∈ t, d = k

private theorem grow (A E : Finset ℕ) (ha : Complete A)
    (hb : ∀ d ∈ E, d ≤ (∑ x ∈ A, x) + 1) : Complete (E ∪ A) := by
  induction E using Finset.induction_on with
  | empty => simpa using ha
  | @insert d E hd ih =>
    have h := ih (fun x hx => hb x (Finset.mem_insert_of_mem hx))
    rw [Finset.insert_union]
    by_cases hd' : d ∈ E ∪ A
    · simpa only [Finset.insert_eq_of_mem hd'] using h
    intro k hk
    rw [Finset.sum_insert hd'] at hk
    by_cases hk' : k ≤ ∑ x ∈ E ∪ A, x
    · obtain ⟨t, ht, hv⟩ := h k hk'
      exact ⟨t, ht.trans (Finset.subset_insert _ _), hv⟩
    · have hd0 := hb d (Finset.mem_insert_self d E)
      have hs : (∑ x ∈ A, x) ≤ ∑ x ∈ E ∪ A, x :=
        Finset.sum_le_sum_of_subset Finset.subset_union_right
      obtain ⟨t, ht, hv⟩ := h (k - d) (by omega)
      have hdt : d ∉ t := fun hh => hd' (ht hh)
      exact ⟨insert d t, Finset.insert_subset_insert _ ht, by rw [Finset.sum_insert hdt, hv]; omega⟩

private theorem covered_sum {ds : List ℕ} (h : covering ds = true) :
    (∑ d ∈ ds.toFinset, d) = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [covering, Bool.and_eq_true, decide_eq_true_eq] at h
    have hd : d ∉ ds.toFinset := fun hmem => h.1.1 (List.mem_toFinset.mp hmem)
    rw [List.toFinset_cons, Finset.sum_insert hd, List.sum_cons, ih h.2]

private def checkDivs (m : ℕ) (ds : List ℕ) := covering ds &&
  decide (0 < m ∧ m ≤ ds.sum) && ds.all (fun d => decide (d ∣ m))

private theorem practicalOf_sum {m : ℕ} {ds : List ℕ} (h : checkDivs m ds = true) :
    0 < m ∧ ∀ k ≤ ∑ d ∈ m.divisors, d, ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k := by
  simp only [checkDivs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hc, hm, hsum⟩, hdiv⟩ := h
  have htotal := covered_sum hc
  rw [← htotal] at hsum
  have hsub : ds.toFinset ⊆ m.divisors := fun x hx =>
    Nat.mem_divisors.mpr ⟨hdiv x (List.mem_toFinset.mp hx), hm.ne'⟩
  have hcover : Complete ds.toFinset := fun k hk => covers ds hc k (hk.trans htotal.le)
  have he := grow ds.toFinset m.divisors hcover (fun d hd =>
    (Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1).trans (by omega))
  rw [Finset.union_eq_left.mpr hsub] at he
  exact ⟨hm, he⟩

private theorem isPracticalOf {m : ℕ} {ds : List ℕ} (h : checkDivs m ds = true) : IsPractical m := by
  obtain ⟨hm, he⟩ := practicalOf_sum h
  refine ⟨hm, fun k hk => he k (hk.trans ?_)⟩
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self m hm.ne')

private theorem prac_4 : IsPractical 4 := isPracticalOf (ds := [4, 2, 1]) (by decide)
private theorem prac_6 : IsPractical 6 := isPracticalOf (ds := [3, 2, 1]) (by decide)
private theorem prac_8 : IsPractical 8 := isPracticalOf (ds := [8, 4, 2, 1]) (by decide)
private theorem prac_12 : IsPractical 12 := isPracticalOf (ds := [6, 4, 3, 2, 1]) (by decide)
private theorem prac_18 : IsPractical 18 := isPracticalOf (ds := [9, 6, 3, 2, 1]) (by decide)
private theorem prac_20 : IsPractical 20 := isPracticalOf (ds := [10, 5, 4, 2, 1]) (by decide)
private theorem prac_24 : IsPractical 24 := isPracticalOf (ds := [8, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_30 : IsPractical 30 := isPracticalOf (ds := [15, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_32 : IsPractical 32 := isPracticalOf (ds := [32, 16, 8, 4, 2, 1]) (by decide)
private theorem prac_42 : IsPractical 42 := isPracticalOf (ds := [21, 14, 7, 6, 3, 2, 1]) (by decide)
private theorem prac_48 : IsPractical 48 := isPracticalOf (ds := [16, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_54 : IsPractical 54 := isPracticalOf (ds := [27, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem prac_60 : IsPractical 60 := isPracticalOf (ds := [20, 15, 12, 10, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem prac_72 : IsPractical 72 := isPracticalOf (ds := [24, 18, 12, 9, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_80 : IsPractical 80 := isPracticalOf (ds := [40, 20, 16, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem prac_84 : IsPractical 84 := isPracticalOf (ds := [28, 21, 14, 12, 7, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_90 : IsPractical 90 := isPracticalOf (ds := [30, 18, 15, 10, 9, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_104 : IsPractical 104 := isPracticalOf (ds := [52, 26, 13, 8, 4, 2, 1]) (by decide)
private theorem prac_108 : IsPractical 108 := isPracticalOf (ds := [36, 27, 18, 12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_128 : IsPractical 128 := isPracticalOf (ds := [128, 64, 32, 16, 8, 4, 2, 1]) (by decide)
private theorem prac_132 : IsPractical 132 := isPracticalOf (ds := [44, 33, 22, 12, 11, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_140 : IsPractical 140 := isPracticalOf (ds := [70, 35, 28, 20, 14, 10, 7, 5, 4, 2, 1]) (by decide)
private theorem prac_150 : IsPractical 150 := isPracticalOf (ds := [75, 50, 30, 25, 15, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_192 : IsPractical 192 := isPracticalOf (ds := [64, 48, 32, 24, 16, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_198 : IsPractical 198 := isPracticalOf (ds := [99, 66, 33, 22, 18, 11, 9, 6, 3, 2, 1]) (by decide)
private theorem prac_200 : IsPractical 200 := isPracticalOf (ds := [100, 50, 40, 25, 20, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem prac_224 : IsPractical 224 := isPracticalOf (ds := [112, 56, 32, 28, 16, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem prac_264 : IsPractical 264 := isPracticalOf (ds := [88, 66, 44, 33, 24, 22, 12, 11, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_308 : IsPractical 308 := isPracticalOf (ds := [154, 77, 44, 28, 22, 14, 11, 7, 4, 2, 1]) (by decide)
private theorem prac_360 : IsPractical 360 := isPracticalOf (ds := [72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem prac_368 : IsPractical 368 := isPracticalOf (ds := [184, 92, 46, 23, 16, 8, 4, 2, 1]) (by decide)
private theorem prac_462 : IsPractical 462 := isPracticalOf (ds := [231, 154, 77, 66, 42, 33, 22, 21, 14, 11, 7, 6, 3, 2, 1]) (by decide)
private theorem prac_464 : IsPractical 464 := isPracticalOf (ds := [232, 116, 58, 29, 16, 8, 4, 2, 1]) (by decide)
private theorem prac_558 : IsPractical 558 := isPracticalOf (ds := [279, 186, 93, 62, 31, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem prac_570 : IsPractical 570 := isPracticalOf (ds := [190, 114, 95, 57, 38, 30, 19, 15, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_798 : IsPractical 798 := isPracticalOf (ds := [399, 266, 133, 114, 57, 42, 38, 21, 19, 14, 7, 6, 3, 2, 1]) (by decide)
private theorem prac_930 : IsPractical 930 := isPracticalOf (ds := [465, 310, 186, 155, 93, 62, 31, 30, 15, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_1040 : IsPractical 1040 := isPracticalOf (ds := [260, 208, 130, 104, 80, 65, 52, 40, 26, 20, 16, 13, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem prac_1908 : IsPractical 1908 := isPracticalOf (ds := [636, 477, 318, 212, 159, 106, 53, 36, 18, 12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_4288 : IsPractical 4288 := isPracticalOf (ds := [2144, 1072, 536, 268, 134, 67, 64, 32, 16, 8, 4, 2, 1]) (by decide)
private theorem prac_5076 : IsPractical 5076 := isPracticalOf (ds := [1692, 1269, 846, 564, 423, 282, 188, 141, 108, 94, 54, 47, 36, 27, 18, 12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_5152 : IsPractical 5152 := isPracticalOf (ds := [2576, 1288, 736, 644, 368, 322, 224, 184, 161, 112, 92, 56, 46, 32, 28, 23, 16, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem prac_5440 : IsPractical 5440 := isPracticalOf (ds := [1360, 1088, 680, 544, 340, 320, 272, 170, 160, 136, 85, 80, 68, 64, 40, 34, 32, 20, 17, 16, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem prac_5500 : IsPractical 5500 := isPracticalOf (ds := [2750, 1375, 1100, 550, 500, 275, 250, 220, 125, 110, 100, 55, 50, 44, 25, 22, 20, 11, 10, 5, 4, 2, 1]) (by decide)
private theorem prac_5656 : IsPractical 5656 := isPracticalOf (ds := [2828, 1414, 808, 707, 404, 202, 101, 56, 28, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem prac_5700 : IsPractical 5700 := isPracticalOf (ds := [1425, 1140, 950, 570, 475, 380, 300, 285, 228, 190, 150, 114, 100, 95, 76, 75, 60, 57, 50, 38, 30, 25, 20, 19, 15, 12, 10, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem prac_5740 : IsPractical 5740 := isPracticalOf (ds := [2870, 1435, 1148, 820, 574, 410, 287, 205, 164, 140, 82, 70, 41, 35, 28, 20, 14, 10, 7, 5, 4, 2, 1]) (by decide)
private theorem prac_5820 : IsPractical 5820 := isPracticalOf (ds := [1940, 1455, 1164, 970, 582, 485, 388, 291, 194, 97, 60, 30, 20, 15, 12, 10, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem prac_5850 : IsPractical 5850 := isPracticalOf (ds := [1170, 975, 650, 585, 450, 390, 325, 234, 225, 195, 150, 130, 117, 90, 78, 75, 65, 50, 45, 39, 30, 26, 25, 18, 15, 13, 10, 9, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_5880 : IsPractical 5880 := isPracticalOf (ds := [840, 735, 588, 490, 420, 392, 294, 280, 245, 210, 196, 168, 147, 140, 120, 105, 98, 84, 70, 60, 56, 49, 42, 40, 35, 30, 28, 24, 21, 20, 15, 14, 12, 10, 8, 7, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem prac_5896 : IsPractical 5896 := isPracticalOf (ds := [2948, 1474, 737, 536, 268, 134, 88, 67, 44, 22, 11, 8, 4, 2, 1]) (by decide)
private theorem prac_5922 : IsPractical 5922 := isPracticalOf (ds := [1974, 987, 846, 658, 423, 329, 282, 141, 126, 94, 63, 47, 42, 21, 18, 14, 9, 7, 6, 3, 2, 1]) (by decide)
private theorem prac_5952 : IsPractical 5952 := isPracticalOf (ds := [1984, 1488, 992, 744, 496, 372, 248, 192, 186, 124, 96, 93, 64, 62, 48, 32, 31, 24, 16, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_5980 : IsPractical 5980 := isPracticalOf (ds := [2990, 1495, 1196, 598, 460, 299, 260, 230, 130, 115, 92, 65, 52, 46, 26, 23, 20, 13, 10, 5, 4, 2, 1]) (by decide)
private theorem prac_6006 : IsPractical 6006 := isPracticalOf (ds := [2002, 1001, 858, 546, 462, 429, 286, 273, 231, 182, 154, 143, 91, 78, 77, 66, 42, 39, 33, 26, 22, 21, 14, 13, 11, 7, 6, 3, 2, 1]) (by decide)
private theorem prac_6072 : IsPractical 6072 := isPracticalOf (ds := [1518, 1012, 759, 552, 506, 276, 264, 253, 184, 138, 132, 92, 88, 69, 66, 46, 44, 33, 24, 23, 22, 12, 11, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_6090 : IsPractical 6090 := isPracticalOf (ds := [1218, 1015, 870, 609, 435, 406, 290, 210, 203, 174, 145, 105, 87, 70, 58, 42, 35, 30, 29, 21, 15, 14, 10, 7, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_6100 : IsPractical 6100 := isPracticalOf (ds := [3050, 1525, 1220, 610, 305, 244, 122, 100, 61, 50, 25, 20, 10, 5, 4, 2, 1]) (by decide)
private theorem prac_6120 : IsPractical 6120 := isPracticalOf (ds := [1020, 765, 680, 612, 510, 408, 360, 340, 306, 255, 204, 180, 170, 153, 136, 120, 102, 90, 85, 72, 68, 60, 51, 45, 40, 36, 34, 30, 24, 20, 18, 17, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem prac_6132 : IsPractical 6132 := isPracticalOf (ds := [2044, 1533, 1022, 876, 511, 438, 292, 219, 146, 84, 73, 42, 28, 21, 14, 12, 7, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_6150 : IsPractical 6150 := isPracticalOf (ds := [2050, 1230, 1025, 615, 410, 246, 205, 150, 123, 82, 75, 50, 41, 30, 25, 15, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_6162 : IsPractical 6162 := isPracticalOf (ds := [3081, 2054, 1027, 474, 237, 158, 79, 78, 39, 26, 13, 6, 3, 2, 1]) (by decide)
private theorem prac_6210 : IsPractical 6210 := isPracticalOf (ds := [2070, 1242, 1035, 690, 621, 414, 345, 270, 230, 207, 138, 135, 115, 90, 69, 54, 46, 45, 30, 27, 23, 18, 15, 10, 9, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_6216 : IsPractical 6216 := isPracticalOf (ds := [1554, 1036, 888, 777, 518, 444, 296, 259, 222, 168, 148, 111, 84, 74, 56, 42, 37, 28, 24, 21, 14, 12, 8, 7, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_6256 : IsPractical 6256 := isPracticalOf (ds := [3128, 1564, 782, 391, 368, 272, 184, 136, 92, 68, 46, 34, 23, 17, 16, 8, 4, 2, 1]) (by decide)
private theorem prac_6270 : IsPractical 6270 := isPracticalOf (ds := [2090, 1254, 1045, 627, 570, 418, 330, 285, 209, 190, 165, 114, 110, 95, 66, 57, 55, 38, 33, 30, 22, 19, 15, 11, 10, 6, 5, 3, 2, 1]) (by decide)

private theorem exists_3001 : ∃ p q : ℕ, p + q = 2 * 3001 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨79, 5923, by norm_num, by norm_num, by norm_num, prac_80, prac_5922⟩
private theorem exists_3002 : ∃ p q : ℕ, p + q = 2 * 3002 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨23, 5981, by norm_num, by norm_num, by norm_num, prac_24, prac_5980⟩
private theorem exists_3003 : ∃ p q : ℕ, p + q = 2 * 3003 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨53, 5953, by norm_num, by norm_num, by norm_num, prac_54, prac_5952⟩
private theorem exists_3004 : ∃ p q : ℕ, p + q = 2 * 3004 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨127, 5881, by norm_num, by norm_num, by norm_num, prac_128, prac_5880⟩
private theorem exists_3005 : ∃ p q : ℕ, p + q = 2 * 3005 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6007, by norm_num, by norm_num, by norm_num, prac_4, prac_6006⟩
private theorem exists_3006 : ∃ p q : ℕ, p + q = 2 * 3006 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6007, by norm_num, by norm_num, by norm_num, prac_6, prac_6006⟩
private theorem exists_3007 : ∃ p q : ℕ, p + q = 2 * 3007 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6007, by norm_num, by norm_num, by norm_num, prac_8, prac_6006⟩
private theorem exists_3008 : ∃ p q : ℕ, p + q = 2 * 3008 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨359, 5657, by norm_num, by norm_num, by norm_num, prac_360, prac_5656⟩
private theorem exists_3009 : ∃ p q : ℕ, p + q = 2 * 3009 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨11, 6007, by norm_num, by norm_num, by norm_num, prac_12, prac_6006⟩
private theorem exists_3010 : ∃ p q : ℕ, p + q = 2 * 3010 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨139, 5881, by norm_num, by norm_num, by norm_num, prac_140, prac_5880⟩
private theorem exists_3011 : ∃ p q : ℕ, p + q = 2 * 3011 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨41, 5981, by norm_num, by norm_num, by norm_num, prac_42, prac_5980⟩
private theorem exists_3012 : ∃ p q : ℕ, p + q = 2 * 3012 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨17, 6007, by norm_num, by norm_num, by norm_num, prac_18, prac_6006⟩
private theorem exists_3013 : ∃ p q : ℕ, p + q = 2 * 3013 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨19, 6007, by norm_num, by norm_num, by norm_num, prac_20, prac_6006⟩
private theorem exists_3014 : ∃ p q : ℕ, p + q = 2 * 3014 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨47, 5981, by norm_num, by norm_num, by norm_num, prac_48, prac_5980⟩
private theorem exists_3015 : ∃ p q : ℕ, p + q = 2 * 3015 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨23, 6007, by norm_num, by norm_num, by norm_num, prac_24, prac_6006⟩
private theorem exists_3016 : ∃ p q : ℕ, p + q = 2 * 3016 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨79, 5953, by norm_num, by norm_num, by norm_num, prac_80, prac_5952⟩
private theorem exists_3017 : ∃ p q : ℕ, p + q = 2 * 3017 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨53, 5981, by norm_num, by norm_num, by norm_num, prac_54, prac_5980⟩
private theorem exists_3018 : ∃ p q : ℕ, p + q = 2 * 3018 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨29, 6007, by norm_num, by norm_num, by norm_num, prac_30, prac_6006⟩
private theorem exists_3019 : ∃ p q : ℕ, p + q = 2 * 3019 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨31, 6007, by norm_num, by norm_num, by norm_num, prac_32, prac_6006⟩
private theorem exists_3020 : ∃ p q : ℕ, p + q = 2 * 3020 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨59, 5981, by norm_num, by norm_num, by norm_num, prac_60, prac_5980⟩
private theorem exists_3021 : ∃ p q : ℕ, p + q = 2 * 3021 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨89, 5953, by norm_num, by norm_num, by norm_num, prac_90, prac_5952⟩
private theorem exists_3022 : ∃ p q : ℕ, p + q = 2 * 3022 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨223, 5821, by norm_num, by norm_num, by norm_num, prac_224, prac_5820⟩
private theorem exists_3023 : ∃ p q : ℕ, p + q = 2 * 3023 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨149, 5897, by norm_num, by norm_num, by norm_num, prac_150, prac_5896⟩
private theorem exists_3024 : ∃ p q : ℕ, p + q = 2 * 3024 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨41, 6007, by norm_num, by norm_num, by norm_num, prac_42, prac_6006⟩
private theorem exists_3025 : ∃ p q : ℕ, p + q = 2 * 3025 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨127, 5923, by norm_num, by norm_num, by norm_num, prac_128, prac_5922⟩
private theorem exists_3026 : ∃ p q : ℕ, p + q = 2 * 3026 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨71, 5981, by norm_num, by norm_num, by norm_num, prac_72, prac_5980⟩
private theorem exists_3027 : ∃ p q : ℕ, p + q = 2 * 3027 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨47, 6007, by norm_num, by norm_num, by norm_num, prac_48, prac_6006⟩
private theorem exists_3028 : ∃ p q : ℕ, p + q = 2 * 3028 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨103, 5953, by norm_num, by norm_num, by norm_num, prac_104, prac_5952⟩
private theorem exists_3029 : ∃ p q : ℕ, p + q = 2 * 3029 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨557, 5501, by norm_num, by norm_num, by norm_num, prac_558, prac_5500⟩
private theorem exists_3030 : ∃ p q : ℕ, p + q = 2 * 3030 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨53, 6007, by norm_num, by norm_num, by norm_num, prac_54, prac_6006⟩
private theorem exists_3031 : ∃ p q : ℕ, p + q = 2 * 3031 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨139, 5923, by norm_num, by norm_num, by norm_num, prac_140, prac_5922⟩
private theorem exists_3032 : ∃ p q : ℕ, p + q = 2 * 3032 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨83, 5981, by norm_num, by norm_num, by norm_num, prac_84, prac_5980⟩
private theorem exists_3033 : ∃ p q : ℕ, p + q = 2 * 3033 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨59, 6007, by norm_num, by norm_num, by norm_num, prac_60, prac_6006⟩
private theorem exists_3034 : ∃ p q : ℕ, p + q = 2 * 3034 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨367, 5701, by norm_num, by norm_num, by norm_num, prac_368, prac_5700⟩
private theorem exists_3035 : ∃ p q : ℕ, p + q = 2 * 3035 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨89, 5981, by norm_num, by norm_num, by norm_num, prac_90, prac_5980⟩
private theorem exists_3036 : ∃ p q : ℕ, p + q = 2 * 3036 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨149, 5923, by norm_num, by norm_num, by norm_num, prac_150, prac_5922⟩
private theorem exists_3037 : ∃ p q : ℕ, p + q = 2 * 3037 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨223, 5851, by norm_num, by norm_num, by norm_num, prac_224, prac_5850⟩
private theorem exists_3038 : ∃ p q : ℕ, p + q = 2 * 3038 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6073, by norm_num, by norm_num, by norm_num, prac_4, prac_6072⟩
private theorem exists_3039 : ∃ p q : ℕ, p + q = 2 * 3039 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6073, by norm_num, by norm_num, by norm_num, prac_6, prac_6072⟩
private theorem exists_3040 : ∃ p q : ℕ, p + q = 2 * 3040 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6073, by norm_num, by norm_num, by norm_num, prac_8, prac_6072⟩
private theorem exists_3041 : ∃ p q : ℕ, p + q = 2 * 3041 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨929, 5153, by norm_num, by norm_num, by norm_num, prac_930, prac_5152⟩
private theorem exists_3042 : ∃ p q : ℕ, p + q = 2 * 3042 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨11, 6073, by norm_num, by norm_num, by norm_num, prac_12, prac_6072⟩
private theorem exists_3043 : ∃ p q : ℕ, p + q = 2 * 3043 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨79, 6007, by norm_num, by norm_num, by norm_num, prac_80, prac_6006⟩
private theorem exists_3044 : ∃ p q : ℕ, p + q = 2 * 3044 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨107, 5981, by norm_num, by norm_num, by norm_num, prac_108, prac_5980⟩
private theorem exists_3045 : ∃ p q : ℕ, p + q = 2 * 3045 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨17, 6073, by norm_num, by norm_num, by norm_num, prac_18, prac_6072⟩
private theorem exists_3046 : ∃ p q : ℕ, p + q = 2 * 3046 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨19, 6073, by norm_num, by norm_num, by norm_num, prac_20, prac_6072⟩
private theorem exists_3047 : ∃ p q : ℕ, p + q = 2 * 3047 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6091, by norm_num, by norm_num, by norm_num, prac_4, prac_6090⟩
private theorem exists_3048 : ∃ p q : ℕ, p + q = 2 * 3048 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6091, by norm_num, by norm_num, by norm_num, prac_6, prac_6090⟩
private theorem exists_3049 : ∃ p q : ℕ, p + q = 2 * 3049 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6091, by norm_num, by norm_num, by norm_num, prac_8, prac_6090⟩
private theorem exists_3050 : ∃ p q : ℕ, p + q = 2 * 3050 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨359, 5741, by norm_num, by norm_num, by norm_num, prac_360, prac_5740⟩
private theorem exists_3051 : ∃ p q : ℕ, p + q = 2 * 3051 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨11, 6091, by norm_num, by norm_num, by norm_num, prac_12, prac_6090⟩
private theorem exists_3052 : ∃ p q : ℕ, p + q = 2 * 3052 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6101, by norm_num, by norm_num, by norm_num, prac_4, prac_6100⟩
private theorem exists_3053 : ∃ p q : ℕ, p + q = 2 * 3053 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6101, by norm_num, by norm_num, by norm_num, prac_6, prac_6100⟩
private theorem exists_3054 : ∃ p q : ℕ, p + q = 2 * 3054 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6101, by norm_num, by norm_num, by norm_num, prac_8, prac_6100⟩
private theorem exists_3055 : ∃ p q : ℕ, p + q = 2 * 3055 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨19, 6091, by norm_num, by norm_num, by norm_num, prac_20, prac_6090⟩
private theorem exists_3056 : ∃ p q : ℕ, p + q = 2 * 3056 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨11, 6101, by norm_num, by norm_num, by norm_num, prac_12, prac_6100⟩
private theorem exists_3057 : ∃ p q : ℕ, p + q = 2 * 3057 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨23, 6091, by norm_num, by norm_num, by norm_num, prac_24, prac_6090⟩
private theorem exists_3058 : ∃ p q : ℕ, p + q = 2 * 3058 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨1039, 5077, by norm_num, by norm_num, by norm_num, prac_1040, prac_5076⟩
private theorem exists_3059 : ∃ p q : ℕ, p + q = 2 * 3059 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨17, 6101, by norm_num, by norm_num, by norm_num, prac_18, prac_6100⟩
private theorem exists_3060 : ∃ p q : ℕ, p + q = 2 * 3060 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨19, 6101, by norm_num, by norm_num, by norm_num, prac_20, prac_6100⟩
private theorem exists_3061 : ∃ p q : ℕ, p + q = 2 * 3061 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨31, 6091, by norm_num, by norm_num, by norm_num, prac_32, prac_6090⟩
private theorem exists_3062 : ∃ p q : ℕ, p + q = 2 * 3062 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6121, by norm_num, by norm_num, by norm_num, prac_4, prac_6120⟩
private theorem exists_3063 : ∃ p q : ℕ, p + q = 2 * 3063 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6121, by norm_num, by norm_num, by norm_num, prac_6, prac_6120⟩
private theorem exists_3064 : ∃ p q : ℕ, p + q = 2 * 3064 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6121, by norm_num, by norm_num, by norm_num, prac_8, prac_6120⟩
private theorem exists_3065 : ∃ p q : ℕ, p + q = 2 * 3065 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨29, 6101, by norm_num, by norm_num, by norm_num, prac_30, prac_6100⟩
private theorem exists_3066 : ∃ p q : ℕ, p + q = 2 * 3066 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨11, 6121, by norm_num, by norm_num, by norm_num, prac_12, prac_6120⟩
private theorem exists_3067 : ∃ p q : ℕ, p + q = 2 * 3067 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨127, 6007, by norm_num, by norm_num, by norm_num, prac_128, prac_6006⟩
private theorem exists_3068 : ∃ p q : ℕ, p + q = 2 * 3068 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6133, by norm_num, by norm_num, by norm_num, prac_4, prac_6132⟩
private theorem exists_3069 : ∃ p q : ℕ, p + q = 2 * 3069 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6133, by norm_num, by norm_num, by norm_num, prac_6, prac_6132⟩
private theorem exists_3070 : ∃ p q : ℕ, p + q = 2 * 3070 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6133, by norm_num, by norm_num, by norm_num, prac_8, prac_6132⟩
private theorem exists_3071 : ∃ p q : ℕ, p + q = 2 * 3071 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨41, 6101, by norm_num, by norm_num, by norm_num, prac_42, prac_6100⟩
private theorem exists_3072 : ∃ p q : ℕ, p + q = 2 * 3072 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨11, 6133, by norm_num, by norm_num, by norm_num, prac_12, prac_6132⟩
private theorem exists_3073 : ∃ p q : ℕ, p + q = 2 * 3073 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨139, 6007, by norm_num, by norm_num, by norm_num, prac_140, prac_6006⟩
private theorem exists_3074 : ∃ p q : ℕ, p + q = 2 * 3074 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨47, 6101, by norm_num, by norm_num, by norm_num, prac_48, prac_6100⟩
private theorem exists_3075 : ∃ p q : ℕ, p + q = 2 * 3075 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨17, 6133, by norm_num, by norm_num, by norm_num, prac_18, prac_6132⟩
private theorem exists_3076 : ∃ p q : ℕ, p + q = 2 * 3076 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨19, 6133, by norm_num, by norm_num, by norm_num, prac_20, prac_6132⟩
private theorem exists_3077 : ∃ p q : ℕ, p + q = 2 * 3077 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6151, by norm_num, by norm_num, by norm_num, prac_4, prac_6150⟩
private theorem exists_3078 : ∃ p q : ℕ, p + q = 2 * 3078 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6151, by norm_num, by norm_num, by norm_num, prac_6, prac_6150⟩
private theorem exists_3079 : ∃ p q : ℕ, p + q = 2 * 3079 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6151, by norm_num, by norm_num, by norm_num, prac_8, prac_6150⟩
private theorem exists_3080 : ∃ p q : ℕ, p + q = 2 * 3080 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨59, 6101, by norm_num, by norm_num, by norm_num, prac_60, prac_6100⟩
private theorem exists_3081 : ∃ p q : ℕ, p + q = 2 * 3081 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨11, 6151, by norm_num, by norm_num, by norm_num, prac_12, prac_6150⟩
private theorem exists_3082 : ∃ p q : ℕ, p + q = 2 * 3082 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨31, 6133, by norm_num, by norm_num, by norm_num, prac_32, prac_6132⟩
private theorem exists_3083 : ∃ p q : ℕ, p + q = 2 * 3083 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6163, by norm_num, by norm_num, by norm_num, prac_4, prac_6162⟩
private theorem exists_3084 : ∃ p q : ℕ, p + q = 2 * 3084 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6163, by norm_num, by norm_num, by norm_num, prac_6, prac_6162⟩
private theorem exists_3085 : ∃ p q : ℕ, p + q = 2 * 3085 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6163, by norm_num, by norm_num, by norm_num, prac_8, prac_6162⟩
private theorem exists_3086 : ∃ p q : ℕ, p + q = 2 * 3086 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨71, 6101, by norm_num, by norm_num, by norm_num, prac_72, prac_6100⟩
private theorem exists_3087 : ∃ p q : ℕ, p + q = 2 * 3087 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨11, 6163, by norm_num, by norm_num, by norm_num, prac_12, prac_6162⟩
private theorem exists_3088 : ∃ p q : ℕ, p + q = 2 * 3088 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨103, 6073, by norm_num, by norm_num, by norm_num, prac_104, prac_6072⟩
private theorem exists_3089 : ∃ p q : ℕ, p + q = 2 * 3089 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨197, 5981, by norm_num, by norm_num, by norm_num, prac_198, prac_5980⟩
private theorem exists_3090 : ∃ p q : ℕ, p + q = 2 * 3090 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨17, 6163, by norm_num, by norm_num, by norm_num, prac_18, prac_6162⟩
private theorem exists_3091 : ∃ p q : ℕ, p + q = 2 * 3091 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨19, 6163, by norm_num, by norm_num, by norm_num, prac_20, prac_6162⟩
private theorem exists_3092 : ∃ p q : ℕ, p + q = 2 * 3092 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨83, 6101, by norm_num, by norm_num, by norm_num, prac_84, prac_6100⟩
private theorem exists_3093 : ∃ p q : ℕ, p + q = 2 * 3093 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨23, 6163, by norm_num, by norm_num, by norm_num, prac_24, prac_6162⟩
private theorem exists_3094 : ∃ p q : ℕ, p + q = 2 * 3094 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨307, 5881, by norm_num, by norm_num, by norm_num, prac_308, prac_5880⟩
private theorem exists_3095 : ∃ p q : ℕ, p + q = 2 * 3095 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨89, 6101, by norm_num, by norm_num, by norm_num, prac_90, prac_6100⟩
private theorem exists_3096 : ∃ p q : ℕ, p + q = 2 * 3096 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨29, 6163, by norm_num, by norm_num, by norm_num, prac_30, prac_6162⟩
private theorem exists_3097 : ∃ p q : ℕ, p + q = 2 * 3097 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨31, 6163, by norm_num, by norm_num, by norm_num, prac_32, prac_6162⟩
private theorem exists_3098 : ∃ p q : ℕ, p + q = 2 * 3098 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨1907, 4289, by norm_num, by norm_num, by norm_num, prac_1908, prac_4288⟩
private theorem exists_3099 : ∃ p q : ℕ, p + q = 2 * 3099 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨47, 6151, by norm_num, by norm_num, by norm_num, prac_48, prac_6150⟩
private theorem exists_3100 : ∃ p q : ℕ, p + q = 2 * 3100 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨79, 6121, by norm_num, by norm_num, by norm_num, prac_80, prac_6120⟩
private theorem exists_3101 : ∃ p q : ℕ, p + q = 2 * 3101 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨461, 5741, by norm_num, by norm_num, by norm_num, prac_462, prac_5740⟩
private theorem exists_3102 : ∃ p q : ℕ, p + q = 2 * 3102 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨41, 6163, by norm_num, by norm_num, by norm_num, prac_42, prac_6162⟩
private theorem exists_3103 : ∃ p q : ℕ, p + q = 2 * 3103 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨199, 6007, by norm_num, by norm_num, by norm_num, prac_200, prac_6006⟩
private theorem exists_3104 : ∃ p q : ℕ, p + q = 2 * 3104 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨107, 6101, by norm_num, by norm_num, by norm_num, prac_108, prac_6100⟩
private theorem exists_3105 : ∃ p q : ℕ, p + q = 2 * 3105 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨47, 6163, by norm_num, by norm_num, by norm_num, prac_48, prac_6162⟩
private theorem exists_3106 : ∃ p q : ℕ, p + q = 2 * 3106 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨79, 6133, by norm_num, by norm_num, by norm_num, prac_80, prac_6132⟩
private theorem exists_3107 : ∃ p q : ℕ, p + q = 2 * 3107 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6211, by norm_num, by norm_num, by norm_num, prac_4, prac_6210⟩
private theorem exists_3108 : ∃ p q : ℕ, p + q = 2 * 3108 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6211, by norm_num, by norm_num, by norm_num, prac_6, prac_6210⟩
private theorem exists_3109 : ∃ p q : ℕ, p + q = 2 * 3109 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6211, by norm_num, by norm_num, by norm_num, prac_8, prac_6210⟩
private theorem exists_3110 : ∃ p q : ℕ, p + q = 2 * 3110 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6217, by norm_num, by norm_num, by norm_num, prac_4, prac_6216⟩
private theorem exists_3111 : ∃ p q : ℕ, p + q = 2 * 3111 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6217, by norm_num, by norm_num, by norm_num, prac_6, prac_6216⟩
private theorem exists_3112 : ∃ p q : ℕ, p + q = 2 * 3112 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6217, by norm_num, by norm_num, by norm_num, prac_8, prac_6216⟩
private theorem exists_3113 : ∃ p q : ℕ, p + q = 2 * 3113 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨569, 5657, by norm_num, by norm_num, by norm_num, prac_570, prac_5656⟩
private theorem exists_3114 : ∃ p q : ℕ, p + q = 2 * 3114 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨11, 6217, by norm_num, by norm_num, by norm_num, prac_12, prac_6216⟩
private theorem exists_3115 : ∃ p q : ℕ, p + q = 2 * 3115 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨19, 6211, by norm_num, by norm_num, by norm_num, prac_20, prac_6210⟩
private theorem exists_3116 : ∃ p q : ℕ, p + q = 2 * 3116 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨131, 6101, by norm_num, by norm_num, by norm_num, prac_132, prac_6100⟩
private theorem exists_3117 : ∃ p q : ℕ, p + q = 2 * 3117 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨17, 6217, by norm_num, by norm_num, by norm_num, prac_18, prac_6216⟩
private theorem exists_3118 : ∃ p q : ℕ, p + q = 2 * 3118 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨19, 6217, by norm_num, by norm_num, by norm_num, prac_20, prac_6216⟩
private theorem exists_3119 : ∃ p q : ℕ, p + q = 2 * 3119 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨797, 5441, by norm_num, by norm_num, by norm_num, prac_798, prac_5440⟩
private theorem exists_3120 : ∃ p q : ℕ, p + q = 2 * 3120 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨23, 6217, by norm_num, by norm_num, by norm_num, prac_24, prac_6216⟩
private theorem exists_3121 : ∃ p q : ℕ, p + q = 2 * 3121 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨31, 6211, by norm_num, by norm_num, by norm_num, prac_32, prac_6210⟩
private theorem exists_3122 : ∃ p q : ℕ, p + q = 2 * 3122 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨263, 5981, by norm_num, by norm_num, by norm_num, prac_264, prac_5980⟩
private theorem exists_3123 : ∃ p q : ℕ, p + q = 2 * 3123 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨29, 6217, by norm_num, by norm_num, by norm_num, prac_30, prac_6216⟩
private theorem exists_3124 : ∃ p q : ℕ, p + q = 2 * 3124 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨31, 6217, by norm_num, by norm_num, by norm_num, prac_32, prac_6216⟩
private theorem exists_3125 : ∃ p q : ℕ, p + q = 2 * 3125 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨149, 6101, by norm_num, by norm_num, by norm_num, prac_150, prac_6100⟩
private theorem exists_3126 : ∃ p q : ℕ, p + q = 2 * 3126 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨41, 6211, by norm_num, by norm_num, by norm_num, prac_42, prac_6210⟩
private theorem exists_3127 : ∃ p q : ℕ, p + q = 2 * 3127 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨103, 6151, by norm_num, by norm_num, by norm_num, prac_104, prac_6150⟩
private theorem exists_3128 : ∃ p q : ℕ, p + q = 2 * 3128 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨359, 5897, by norm_num, by norm_num, by norm_num, prac_360, prac_5896⟩
private theorem exists_3129 : ∃ p q : ℕ, p + q = 2 * 3129 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨41, 6217, by norm_num, by norm_num, by norm_num, prac_42, prac_6216⟩
private theorem exists_3130 : ∃ p q : ℕ, p + q = 2 * 3130 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6257, by norm_num, by norm_num, by norm_num, prac_4, prac_6256⟩
private theorem exists_3131 : ∃ p q : ℕ, p + q = 2 * 3131 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6257, by norm_num, by norm_num, by norm_num, prac_6, prac_6256⟩
private theorem exists_3132 : ∃ p q : ℕ, p + q = 2 * 3132 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6257, by norm_num, by norm_num, by norm_num, prac_8, prac_6256⟩
private theorem exists_3133 : ∃ p q : ℕ, p + q = 2 * 3133 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨103, 6163, by norm_num, by norm_num, by norm_num, prac_104, prac_6162⟩
private theorem exists_3134 : ∃ p q : ℕ, p + q = 2 * 3134 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨11, 6257, by norm_num, by norm_num, by norm_num, prac_12, prac_6256⟩
private theorem exists_3135 : ∃ p q : ℕ, p + q = 2 * 3135 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨53, 6217, by norm_num, by norm_num, by norm_num, prac_54, prac_6216⟩
private theorem exists_3136 : ∃ p q : ℕ, p + q = 2 * 3136 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨139, 6133, by norm_num, by norm_num, by norm_num, prac_140, prac_6132⟩
private theorem exists_3137 : ∃ p q : ℕ, p + q = 2 * 3137 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6271, by norm_num, by norm_num, by norm_num, prac_4, prac_6270⟩
private theorem exists_3138 : ∃ p q : ℕ, p + q = 2 * 3138 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6271, by norm_num, by norm_num, by norm_num, prac_6, prac_6270⟩
private theorem exists_3139 : ∃ p q : ℕ, p + q = 2 * 3139 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6271, by norm_num, by norm_num, by norm_num, prac_8, prac_6270⟩
private theorem exists_3140 : ∃ p q : ℕ, p + q = 2 * 3140 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨23, 6257, by norm_num, by norm_num, by norm_num, prac_24, prac_6256⟩
private theorem exists_3141 : ∃ p q : ℕ, p + q = 2 * 3141 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨11, 6271, by norm_num, by norm_num, by norm_num, prac_12, prac_6270⟩
private theorem exists_3142 : ∃ p q : ℕ, p + q = 2 * 3142 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨463, 5821, by norm_num, by norm_num, by norm_num, prac_464, prac_5820⟩
private theorem exists_3143 : ∃ p q : ℕ, p + q = 2 * 3143 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨29, 6257, by norm_num, by norm_num, by norm_num, prac_30, prac_6256⟩
private theorem exists_3144 : ∃ p q : ℕ, p + q = 2 * 3144 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨17, 6271, by norm_num, by norm_num, by norm_num, prac_18, prac_6270⟩
private theorem exists_3145 : ∃ p q : ℕ, p + q = 2 * 3145 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨19, 6271, by norm_num, by norm_num, by norm_num, prac_20, prac_6270⟩
private theorem exists_3146 : ∃ p q : ℕ, p + q = 2 * 3146 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨191, 6101, by norm_num, by norm_num, by norm_num, prac_192, prac_6100⟩
private theorem exists_3147 : ∃ p q : ℕ, p + q = 2 * 3147 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨23, 6271, by norm_num, by norm_num, by norm_num, prac_24, prac_6270⟩
private theorem exists_3148 : ∃ p q : ℕ, p + q = 2 * 3148 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨79, 6217, by norm_num, by norm_num, by norm_num, prac_80, prac_6216⟩
private theorem exists_3149 : ∃ p q : ℕ, p + q = 2 * 3149 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨41, 6257, by norm_num, by norm_num, by norm_num, prac_42, prac_6256⟩
private theorem exists_3150 : ∃ p q : ℕ, p + q = 2 * 3150 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨29, 6271, by norm_num, by norm_num, by norm_num, prac_30, prac_6270⟩
private theorem exists_block_3001_3020 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) := by
  interval_cases n
  · exact exists_3001
  · exact exists_3002
  · exact exists_3003
  · exact exists_3004
  · exact exists_3005
  · exact exists_3006
  · exact exists_3007
  · exact exists_3008
  · exact exists_3009
  · exact exists_3010
  · exact exists_3011
  · exact exists_3012
  · exact exists_3013
  · exact exists_3014
  · exact exists_3015
  · exact exists_3016
  · exact exists_3017
  · exact exists_3018
  · exact exists_3019
  · exact exists_3020
private theorem exists_block_3021_3040 (n : ℕ) (hlo : 3021 ≤ n) (hhi : n ≤ 3040) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) := by
  interval_cases n
  · exact exists_3021
  · exact exists_3022
  · exact exists_3023
  · exact exists_3024
  · exact exists_3025
  · exact exists_3026
  · exact exists_3027
  · exact exists_3028
  · exact exists_3029
  · exact exists_3030
  · exact exists_3031
  · exact exists_3032
  · exact exists_3033
  · exact exists_3034
  · exact exists_3035
  · exact exists_3036
  · exact exists_3037
  · exact exists_3038
  · exact exists_3039
  · exact exists_3040
private theorem exists_block_3041_3060 (n : ℕ) (hlo : 3041 ≤ n) (hhi : n ≤ 3060) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) := by
  interval_cases n
  · exact exists_3041
  · exact exists_3042
  · exact exists_3043
  · exact exists_3044
  · exact exists_3045
  · exact exists_3046
  · exact exists_3047
  · exact exists_3048
  · exact exists_3049
  · exact exists_3050
  · exact exists_3051
  · exact exists_3052
  · exact exists_3053
  · exact exists_3054
  · exact exists_3055
  · exact exists_3056
  · exact exists_3057
  · exact exists_3058
  · exact exists_3059
  · exact exists_3060
private theorem exists_block_3061_3080 (n : ℕ) (hlo : 3061 ≤ n) (hhi : n ≤ 3080) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) := by
  interval_cases n
  · exact exists_3061
  · exact exists_3062
  · exact exists_3063
  · exact exists_3064
  · exact exists_3065
  · exact exists_3066
  · exact exists_3067
  · exact exists_3068
  · exact exists_3069
  · exact exists_3070
  · exact exists_3071
  · exact exists_3072
  · exact exists_3073
  · exact exists_3074
  · exact exists_3075
  · exact exists_3076
  · exact exists_3077
  · exact exists_3078
  · exact exists_3079
  · exact exists_3080
private theorem exists_block_3081_3100 (n : ℕ) (hlo : 3081 ≤ n) (hhi : n ≤ 3100) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) := by
  interval_cases n
  · exact exists_3081
  · exact exists_3082
  · exact exists_3083
  · exact exists_3084
  · exact exists_3085
  · exact exists_3086
  · exact exists_3087
  · exact exists_3088
  · exact exists_3089
  · exact exists_3090
  · exact exists_3091
  · exact exists_3092
  · exact exists_3093
  · exact exists_3094
  · exact exists_3095
  · exact exists_3096
  · exact exists_3097
  · exact exists_3098
  · exact exists_3099
  · exact exists_3100
private theorem exists_block_3101_3120 (n : ℕ) (hlo : 3101 ≤ n) (hhi : n ≤ 3120) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) := by
  interval_cases n
  · exact exists_3101
  · exact exists_3102
  · exact exists_3103
  · exact exists_3104
  · exact exists_3105
  · exact exists_3106
  · exact exists_3107
  · exact exists_3108
  · exact exists_3109
  · exact exists_3110
  · exact exists_3111
  · exact exists_3112
  · exact exists_3113
  · exact exists_3114
  · exact exists_3115
  · exact exists_3116
  · exact exists_3117
  · exact exists_3118
  · exact exists_3119
  · exact exists_3120
private theorem exists_block_3121_3140 (n : ℕ) (hlo : 3121 ≤ n) (hhi : n ≤ 3140) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) := by
  interval_cases n
  · exact exists_3121
  · exact exists_3122
  · exact exists_3123
  · exact exists_3124
  · exact exists_3125
  · exact exists_3126
  · exact exists_3127
  · exact exists_3128
  · exact exists_3129
  · exact exists_3130
  · exact exists_3131
  · exact exists_3132
  · exact exists_3133
  · exact exists_3134
  · exact exists_3135
  · exact exists_3136
  · exact exists_3137
  · exact exists_3138
  · exact exists_3139
  · exact exists_3140
private theorem exists_block_3141_3150 (n : ℕ) (hlo : 3141 ≤ n) (hhi : n ≤ 3150) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) := by
  interval_cases n
  · exact exists_3141
  · exact exists_3142
  · exact exists_3143
  · exact exists_3144
  · exact exists_3145
  · exact exists_3146
  · exact exists_3147
  · exact exists_3148
  · exact exists_3149
  · exact exists_3150

private theorem exists_of_range (n : ℕ) (hn : 3000 < n) (hN : n ≤ 3150) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) := by
  rcases Nat.lt_or_ge n 3021 with h3021 | h3021
  · exact exists_block_3001_3020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h3021)
  rcases Nat.lt_or_ge n 3041 with h3041 | h3041
  · exact exists_block_3021_3040 n h3021 (Nat.lt_succ_iff.mp h3041)
  rcases Nat.lt_or_ge n 3061 with h3061 | h3061
  · exact exists_block_3041_3060 n h3041 (Nat.lt_succ_iff.mp h3061)
  rcases Nat.lt_or_ge n 3081 with h3081 | h3081
  · exact exists_block_3061_3080 n h3061 (Nat.lt_succ_iff.mp h3081)
  rcases Nat.lt_or_ge n 3101 with h3101 | h3101
  · exact exists_block_3081_3100 n h3081 (Nat.lt_succ_iff.mp h3101)
  rcases Nat.lt_or_ge n 3121 with h3121 | h3121
  · exact exists_block_3101_3120 n h3101 (Nat.lt_succ_iff.mp h3121)
  rcases Nat.lt_or_ge n 3141 with h3141 | h3141
  · exact exists_block_3121_3140 n h3121 (Nat.lt_succ_iff.mp h3141)
  exact exists_block_3141_3150 n h3141 hN

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 3150 → ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1)

def H2 : Prop :=
  ∀ n : ℕ, 3150 < n → ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a209320_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 3150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a209320_R1_H2_R1
