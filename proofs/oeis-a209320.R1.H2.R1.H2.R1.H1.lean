import OMAReductions.R_oeis_a209320_R1_H2_R1_H2_R1
import Mathlib

/-
OEIS A209320, inputs 3151 through 3450.
The divisor coverage lemmas are adapted from @josephabickel,
https://lefttosolve.com/r/107144 (the preceding interval).
Only a prefix of the divisors is needed. Once its sum reaches m,
each remaining divisor can be adjoined without creating a gap.
-/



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

private theorem practical_2 : IsPractical 2 :=
  isPracticalOf (ds := [2, 1]) (by decide)
private theorem practical_4 : IsPractical 4 :=
  isPracticalOf (ds := [4, 2, 1]) (by decide)
private theorem practical_6 : IsPractical 6 :=
  isPracticalOf (ds := [3, 2, 1]) (by decide)
private theorem practical_8 : IsPractical 8 :=
  isPracticalOf (ds := [8, 4, 2, 1]) (by decide)
private theorem practical_16 : IsPractical 16 :=
  isPracticalOf (ds := [16, 8, 4, 2, 1]) (by decide)
private theorem practical_18 : IsPractical 18 :=
  isPracticalOf (ds := [9, 6, 3, 2, 1]) (by decide)
private theorem practical_20 : IsPractical 20 :=
  isPracticalOf (ds := [10, 5, 4, 2, 1]) (by decide)
private theorem practical_28 : IsPractical 28 :=
  isPracticalOf (ds := [14, 7, 4, 2, 1]) (by decide)
private theorem practical_32 : IsPractical 32 :=
  isPracticalOf (ds := [32, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_36 : IsPractical 36 :=
  isPracticalOf (ds := [12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_40 : IsPractical 40 :=
  isPracticalOf (ds := [20, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem practical_48 : IsPractical 48 :=
  isPracticalOf (ds := [16, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_54 : IsPractical 54 :=
  isPracticalOf (ds := [27, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem practical_66 : IsPractical 66 :=
  isPracticalOf (ds := [33, 22, 11, 6, 3, 2, 1]) (by decide)
private theorem practical_72 : IsPractical 72 :=
  isPracticalOf (ds := [24, 18, 12, 9, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_78 : IsPractical 78 :=
  isPracticalOf (ds := [39, 26, 13, 6, 3, 2, 1]) (by decide)
private theorem practical_80 : IsPractical 80 :=
  isPracticalOf (ds := [40, 20, 16, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem practical_88 : IsPractical 88 :=
  isPracticalOf (ds := [44, 22, 11, 8, 4, 2, 1]) (by decide)
private theorem practical_96 : IsPractical 96 :=
  isPracticalOf (ds := [32, 24, 16, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_100 : IsPractical 100 :=
  isPracticalOf (ds := [50, 25, 20, 10, 5, 4, 2, 1]) (by decide)
private theorem practical_104 : IsPractical 104 :=
  isPracticalOf (ds := [52, 26, 13, 8, 4, 2, 1]) (by decide)
private theorem practical_108 : IsPractical 108 :=
  isPracticalOf (ds := [36, 27, 18, 12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_112 : IsPractical 112 :=
  isPracticalOf (ds := [56, 28, 16, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem practical_128 : IsPractical 128 :=
  isPracticalOf (ds := [128, 64, 32, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_150 : IsPractical 150 :=
  isPracticalOf (ds := [75, 50, 30, 25, 15, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem practical_162 : IsPractical 162 :=
  isPracticalOf (ds := [81, 54, 27, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem practical_180 : IsPractical 180 :=
  isPracticalOf (ds := [45, 36, 30, 20, 18, 15, 12, 10, 9, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem practical_192 : IsPractical 192 :=
  isPracticalOf (ds := [64, 48, 32, 24, 16, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_196 : IsPractical 196 :=
  isPracticalOf (ds := [98, 49, 28, 14, 7, 4, 2, 1]) (by decide)
private theorem practical_198 : IsPractical 198 :=
  isPracticalOf (ds := [99, 66, 33, 22, 18, 11, 9, 6, 3, 2, 1]) (by decide)
private theorem practical_224 : IsPractical 224 :=
  isPracticalOf (ds := [112, 56, 32, 28, 16, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem practical_228 : IsPractical 228 :=
  isPracticalOf (ds := [114, 76, 57, 38, 19, 12, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_234 : IsPractical 234 :=
  isPracticalOf (ds := [117, 78, 39, 26, 18, 13, 9, 6, 3, 2, 1]) (by decide)
private theorem practical_240 : IsPractical 240 :=
  isPracticalOf (ds := [48, 40, 30, 24, 20, 16, 15, 12, 10, 8, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem practical_256 : IsPractical 256 :=
  isPracticalOf (ds := [256, 128, 64, 32, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_264 : IsPractical 264 :=
  isPracticalOf (ds := [88, 66, 44, 33, 24, 22, 12, 11, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_270 : IsPractical 270 :=
  isPracticalOf (ds := [90, 54, 45, 30, 27, 18, 15, 10, 9, 6, 5, 3, 2, 1]) (by decide)
private theorem practical_272 : IsPractical 272 :=
  isPracticalOf (ds := [136, 68, 34, 17, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_276 : IsPractical 276 :=
  isPracticalOf (ds := [138, 92, 69, 46, 23, 12, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_294 : IsPractical 294 :=
  isPracticalOf (ds := [147, 98, 49, 42, 21, 14, 7, 6, 3, 2, 1]) (by decide)
private theorem practical_312 : IsPractical 312 :=
  isPracticalOf (ds := [104, 78, 52, 39, 26, 24, 13, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_352 : IsPractical 352 :=
  isPracticalOf (ds := [176, 88, 44, 32, 22, 16, 11, 8, 4, 2, 1]) (by decide)
private theorem practical_368 : IsPractical 368 :=
  isPracticalOf (ds := [184, 92, 46, 23, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_384 : IsPractical 384 :=
  isPracticalOf (ds := [128, 96, 64, 48, 32, 24, 16, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_400 : IsPractical 400 :=
  isPracticalOf (ds := [200, 100, 80, 50, 40, 25, 20, 16, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem practical_420 : IsPractical 420 :=
  isPracticalOf (ds := [84, 70, 60, 42, 35, 30, 28, 21, 20, 15, 14, 12, 10, 7, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem practical_448 : IsPractical 448 :=
  isPracticalOf (ds := [224, 112, 64, 56, 32, 28, 16, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem practical_456 : IsPractical 456 :=
  isPracticalOf (ds := [152, 114, 76, 57, 38, 24, 19, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_460 : IsPractical 460 :=
  isPracticalOf (ds := [230, 115, 92, 46, 23, 20, 10, 5, 4, 2, 1]) (by decide)
private theorem practical_464 : IsPractical 464 :=
  isPracticalOf (ds := [232, 116, 58, 29, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_468 : IsPractical 468 :=
  isPracticalOf (ds := [156, 117, 78, 52, 39, 36, 26, 18, 13, 12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_558 : IsPractical 558 :=
  isPracticalOf (ds := [279, 186, 93, 62, 31, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem practical_570 : IsPractical 570 :=
  isPracticalOf (ds := [190, 114, 95, 57, 38, 30, 19, 15, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem practical_620 : IsPractical 620 :=
  isPracticalOf (ds := [310, 155, 124, 62, 31, 20, 10, 5, 4, 2, 1]) (by decide)
private theorem practical_644 : IsPractical 644 :=
  isPracticalOf (ds := [322, 161, 92, 46, 28, 23, 14, 7, 4, 2, 1]) (by decide)
private theorem practical_740 : IsPractical 740 :=
  isPracticalOf (ds := [370, 185, 148, 74, 37, 20, 10, 5, 4, 2, 1]) (by decide)
private theorem practical_798 : IsPractical 798 :=
  isPracticalOf (ds := [399, 266, 133, 114, 57, 42, 38, 21, 19, 14, 7, 6, 3, 2, 1]) (by decide)
private theorem practical_840 : IsPractical 840 :=
  isPracticalOf (ds := [140, 120, 105, 84, 70, 60, 56, 42, 40, 35, 30, 28, 24, 21, 20, 15, 14, 12, 10, 8, 7, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem practical_858 : IsPractical 858 :=
  isPracticalOf (ds := [429, 286, 143, 78, 66, 39, 33, 26, 22, 13, 11, 6, 3, 2, 1]) (by decide)
private theorem practical_860 : IsPractical 860 :=
  isPracticalOf (ds := [430, 215, 172, 86, 43, 20, 10, 5, 4, 2, 1]) (by decide)
private theorem practical_968 : IsPractical 968 :=
  isPracticalOf (ds := [484, 242, 121, 88, 44, 22, 11, 8, 4, 2, 1]) (by decide)
private theorem practical_1088 : IsPractical 1088 :=
  isPracticalOf (ds := [544, 272, 136, 68, 64, 34, 32, 17, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_1664 : IsPractical 1664 :=
  isPracticalOf (ds := [832, 416, 208, 128, 104, 64, 52, 32, 26, 16, 13, 8, 4, 2, 1]) (by decide)
private theorem practical_2440 : IsPractical 2440 :=
  isPracticalOf (ds := [1220, 610, 488, 305, 244, 122, 61, 40, 20, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem practical_2886 : IsPractical 2886 :=
  isPracticalOf (ds := [1443, 962, 481, 222, 111, 78, 74, 39, 37, 26, 13, 6, 3, 2, 1]) (by decide)
private theorem practical_3608 : IsPractical 3608 :=
  isPracticalOf (ds := [1804, 902, 451, 328, 164, 88, 82, 44, 41, 22, 11, 8, 4, 2, 1]) (by decide)
private theorem practical_3968 : IsPractical 3968 :=
  isPracticalOf (ds := [1984, 992, 496, 248, 128, 124, 64, 62, 32, 31, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_4422 : IsPractical 4422 :=
  isPracticalOf (ds := [2211, 1474, 737, 402, 201, 134, 67, 66, 33, 22, 11, 6, 3, 2, 1]) (by decide)
private theorem practical_5232 : IsPractical 5232 :=
  isPracticalOf (ds := [1744, 1308, 872, 654, 436, 327, 218, 109, 48, 24, 16, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_5418 : IsPractical 5418 :=
  isPracticalOf (ds := [1806, 903, 774, 602, 387, 301, 258, 129, 126, 86, 63, 43, 42, 21, 18, 14, 9, 7, 6, 3, 2, 1]) (by decide)
private theorem practical_5478 : IsPractical 5478 :=
  isPracticalOf (ds := [2739, 1826, 913, 498, 249, 166, 83, 66, 33, 22, 11, 6, 3, 2, 1]) (by decide)
private theorem practical_5778 : IsPractical 5778 :=
  isPracticalOf (ds := [2889, 1926, 963, 642, 321, 214, 107, 54, 27, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem practical_5896 : IsPractical 5896 :=
  isPracticalOf (ds := [2948, 1474, 737, 536, 268, 134, 88, 67, 44, 22, 11, 8, 4, 2, 1]) (by decide)
private theorem practical_6090 : IsPractical 6090 :=
  isPracticalOf (ds := [1218, 1015, 870, 609, 435, 406, 290, 210, 203, 174, 145, 105, 87, 70, 58, 42, 35, 30, 29, 21, 15, 14, 10, 7, 6, 5, 3, 2, 1]) (by decide)
private theorem practical_6132 : IsPractical 6132 :=
  isPracticalOf (ds := [2044, 1533, 1022, 876, 511, 438, 292, 219, 146, 84, 73, 42, 28, 21, 14, 12, 7, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_6144 : IsPractical 6144 :=
  isPracticalOf (ds := [2048, 1536, 1024, 768, 512, 384, 256, 192, 128, 96, 64, 48, 32, 24, 16, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_6162 : IsPractical 6162 :=
  isPracticalOf (ds := [3081, 2054, 1027, 474, 237, 158, 79, 78, 39, 26, 13, 6, 3, 2, 1]) (by decide)
private theorem practical_6248 : IsPractical 6248 :=
  isPracticalOf (ds := [3124, 1562, 781, 568, 284, 142, 88, 71, 44, 22, 11, 8, 4, 2, 1]) (by decide)
private theorem practical_6256 : IsPractical 6256 :=
  isPracticalOf (ds := [3128, 1564, 782, 391, 368, 272, 184, 136, 92, 68, 46, 34, 23, 17, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_6270 : IsPractical 6270 :=
  isPracticalOf (ds := [2090, 1254, 1045, 627, 570, 418, 330, 285, 209, 190, 165, 114, 110, 95, 66, 57, 55, 38, 33, 30, 22, 19, 15, 11, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem practical_6272 : IsPractical 6272 :=
  isPracticalOf (ds := [3136, 1568, 896, 784, 448, 392, 224, 196, 128, 112, 98, 64, 56, 49, 32, 28, 16, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem practical_6318 : IsPractical 6318 :=
  isPracticalOf (ds := [3159, 2106, 1053, 702, 486, 351, 243, 234, 162, 117, 81, 78, 54, 39, 27, 26, 18, 13, 9, 6, 3, 2, 1]) (by decide)
private theorem practical_6324 : IsPractical 6324 :=
  isPracticalOf (ds := [2108, 1581, 1054, 527, 372, 204, 186, 124, 102, 93, 68, 62, 51, 34, 31, 17, 12, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_6328 : IsPractical 6328 :=
  isPracticalOf (ds := [3164, 1582, 904, 791, 452, 226, 113, 56, 28, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem practical_6344 : IsPractical 6344 :=
  isPracticalOf (ds := [3172, 1586, 793, 488, 244, 122, 104, 61, 52, 26, 13, 8, 4, 2, 1]) (by decide)
private theorem practical_6360 : IsPractical 6360 :=
  isPracticalOf (ds := [1590, 1272, 1060, 795, 636, 530, 424, 318, 265, 212, 159, 120, 106, 60, 53, 40, 30, 24, 20, 15, 12, 10, 8, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem practical_6380 : IsPractical 6380 :=
  isPracticalOf (ds := [3190, 1595, 1276, 638, 580, 319, 290, 220, 145, 116, 110, 58, 55, 44, 29, 22, 20, 11, 10, 5, 4, 2, 1]) (by decide)
private theorem practical_6390 : IsPractical 6390 :=
  isPracticalOf (ds := [2130, 1278, 1065, 710, 639, 426, 355, 213, 142, 90, 71, 45, 30, 18, 15, 10, 9, 6, 5, 3, 2, 1]) (by decide)
private theorem practical_6448 : IsPractical 6448 :=
  isPracticalOf (ds := [3224, 1612, 806, 496, 403, 248, 208, 124, 104, 62, 52, 31, 26, 16, 13, 8, 4, 2, 1]) (by decide)
private theorem practical_6450 : IsPractical 6450 :=
  isPracticalOf (ds := [2150, 1290, 1075, 645, 430, 258, 215, 150, 129, 86, 75, 50, 43, 30, 25, 15, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem practical_6474 : IsPractical 6474 :=
  isPracticalOf (ds := [3237, 2158, 1079, 498, 249, 166, 83, 78, 39, 26, 13, 6, 3, 2, 1]) (by decide)
private theorem practical_6570 : IsPractical 6570 :=
  isPracticalOf (ds := [2190, 1314, 1095, 730, 657, 438, 365, 219, 146, 90, 73, 45, 30, 18, 15, 10, 9, 6, 5, 3, 2, 1]) (by decide)
private theorem practical_6580 : IsPractical 6580 :=
  isPracticalOf (ds := [3290, 1645, 1316, 940, 658, 470, 329, 235, 188, 140, 94, 70, 47, 35, 28, 20, 14, 10, 7, 5, 4, 2, 1]) (by decide)
private theorem practical_6608 : IsPractical 6608 :=
  isPracticalOf (ds := [3304, 1652, 944, 826, 472, 413, 236, 118, 112, 59, 56, 28, 16, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem practical_6660 : IsPractical 6660 :=
  isPracticalOf (ds := [1332, 1110, 740, 666, 555, 444, 370, 333, 222, 185, 180, 148, 111, 90, 74, 60, 45, 37, 36, 30, 20, 18, 15, 12, 10, 9, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem practical_6780 : IsPractical 6780 :=
  isPracticalOf (ds := [2260, 1695, 1356, 1130, 678, 565, 452, 339, 226, 113, 60, 30, 20, 15, 12, 10, 6, 5, 4, 3, 2, 1]) (by decide)

private theorem row_3151 : ∃ p q : ℕ, p + q = 2 * 3151 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨31, 6271, rfl, by norm_num, by norm_num, practical_32, practical_6270⟩
private theorem row_3152 : ∃ p q : ℕ, p + q = 2 * 3152 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨47, 6257, rfl, by norm_num, by norm_num, practical_48, practical_6256⟩
private theorem row_3153 : ∃ p q : ℕ, p + q = 2 * 3153 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6143, 163, rfl, by norm_num, by norm_num, practical_6144, practical_162⟩
private theorem row_3154 : ∃ p q : ℕ, p + q = 2 * 3154 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6271, 37, rfl, by norm_num, by norm_num, practical_6272, practical_36⟩
private theorem row_3155 : ∃ p q : ℕ, p + q = 2 * 3155 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨53, 6257, rfl, by norm_num, by norm_num, practical_54, practical_6256⟩
private theorem row_3156 : ∃ p q : ℕ, p + q = 2 * 3156 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨149, 6163, rfl, by norm_num, by norm_num, practical_150, practical_6162⟩
private theorem row_3157 : ∃ p q : ℕ, p + q = 2 * 3157 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨223, 6091, rfl, by norm_num, by norm_num, practical_224, practical_6090⟩
private theorem row_3158 : ∃ p q : ℕ, p + q = 2 * 3158 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨419, 5897, rfl, by norm_num, by norm_num, practical_420, practical_5896⟩
private theorem row_3159 : ∃ p q : ℕ, p + q = 2 * 3159 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨47, 6271, rfl, by norm_num, by norm_num, practical_48, practical_6270⟩
private theorem row_3160 : ∃ p q : ℕ, p + q = 2 * 3160 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨1087, 5233, rfl, by norm_num, by norm_num, practical_1088, practical_5232⟩
private theorem row_3161 : ∃ p q : ℕ, p + q = 2 * 3161 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6317, 5, rfl, by norm_num, by norm_num, practical_6318, practical_4⟩
private theorem row_3162 : ∃ p q : ℕ, p + q = 2 * 3162 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨53, 6271, rfl, by norm_num, by norm_num, practical_54, practical_6270⟩
private theorem row_3163 : ∃ p q : ℕ, p + q = 2 * 3163 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6323, 3, rfl, by norm_num, by norm_num, practical_6324, practical_2⟩
private theorem row_3164 : ∃ p q : ℕ, p + q = 2 * 3164 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨71, 6257, rfl, by norm_num, by norm_num, practical_72, practical_6256⟩
private theorem row_3165 : ∃ p q : ℕ, p + q = 2 * 3165 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨197, 6133, rfl, by norm_num, by norm_num, practical_198, practical_6132⟩
private theorem row_3166 : ∃ p q : ℕ, p + q = 2 * 3166 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6329, rfl, by norm_num, by norm_num, practical_4, practical_6328⟩
private theorem row_3167 : ∃ p q : ℕ, p + q = 2 * 3167 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6317, 17, rfl, by norm_num, by norm_num, practical_6318, practical_16⟩
private theorem row_3168 : ∃ p q : ℕ, p + q = 2 * 3168 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6329, rfl, by norm_num, by norm_num, practical_8, practical_6328⟩
private theorem row_3169 : ∃ p q : ℕ, p + q = 2 * 3169 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨859, 5479, rfl, by norm_num, by norm_num, practical_860, practical_5478⟩
private theorem row_3170 : ∃ p q : ℕ, p + q = 2 * 3170 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6143, 197, rfl, by norm_num, by norm_num, practical_6144, practical_196⟩
private theorem row_3171 : ∃ p q : ℕ, p + q = 2 * 3171 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨71, 6271, rfl, by norm_num, by norm_num, practical_72, practical_6270⟩
private theorem row_3172 : ∃ p q : ℕ, p + q = 2 * 3172 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6271, 73, rfl, by norm_num, by norm_num, practical_6272, practical_72⟩
private theorem row_3173 : ∃ p q : ℕ, p + q = 2 * 3173 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨17, 6329, rfl, by norm_num, by norm_num, practical_18, practical_6328⟩
private theorem row_3174 : ∃ p q : ℕ, p + q = 2 * 3174 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨19, 6329, rfl, by norm_num, by norm_num, practical_20, practical_6328⟩
private theorem row_3175 : ∃ p q : ℕ, p + q = 2 * 3175 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨79, 6271, rfl, by norm_num, by norm_num, practical_80, practical_6270⟩
private theorem row_3176 : ∃ p q : ℕ, p + q = 2 * 3176 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6323, 29, rfl, by norm_num, by norm_num, practical_6324, practical_28⟩
private theorem row_3177 : ∃ p q : ℕ, p + q = 2 * 3177 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨191, 6163, rfl, by norm_num, by norm_num, practical_192, practical_6162⟩
private theorem row_3178 : ∃ p q : ℕ, p + q = 2 * 3178 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨223, 6133, rfl, by norm_num, by norm_num, practical_224, practical_6132⟩
private theorem row_3179 : ∃ p q : ℕ, p + q = 2 * 3179 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6269, 89, rfl, by norm_num, by norm_num, practical_6270, practical_88⟩
private theorem row_3180 : ∃ p q : ℕ, p + q = 2 * 3180 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨31, 6329, rfl, by norm_num, by norm_num, practical_32, practical_6328⟩
private theorem row_3181 : ∃ p q : ℕ, p + q = 2 * 3181 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨271, 6091, rfl, by norm_num, by norm_num, practical_272, practical_6090⟩
private theorem row_3182 : ∃ p q : ℕ, p + q = 2 * 3182 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6361, rfl, by norm_num, by norm_num, practical_4, practical_6360⟩
private theorem row_3183 : ∃ p q : ℕ, p + q = 2 * 3183 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6361, rfl, by norm_num, by norm_num, practical_6, practical_6360⟩
private theorem row_3184 : ∃ p q : ℕ, p + q = 2 * 3184 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6361, rfl, by norm_num, by norm_num, practical_8, practical_6360⟩
private theorem row_3185 : ∃ p q : ℕ, p + q = 2 * 3185 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6269, 101, rfl, by norm_num, by norm_num, practical_6270, practical_100⟩
private theorem row_3186 : ∃ p q : ℕ, p + q = 2 * 3186 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨239, 6133, rfl, by norm_num, by norm_num, practical_240, practical_6132⟩
private theorem row_3187 : ∃ p q : ℕ, p + q = 2 * 3187 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨103, 6271, rfl, by norm_num, by norm_num, practical_104, practical_6270⟩
private theorem row_3188 : ∃ p q : ℕ, p + q = 2 * 3188 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6359, 17, rfl, by norm_num, by norm_num, practical_6360, practical_16⟩
private theorem row_3189 : ∃ p q : ℕ, p + q = 2 * 3189 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨17, 6361, rfl, by norm_num, by norm_num, practical_18, practical_6360⟩
private theorem row_3190 : ∃ p q : ℕ, p + q = 2 * 3190 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨19, 6361, rfl, by norm_num, by norm_num, practical_20, practical_6360⟩
private theorem row_3191 : ∃ p q : ℕ, p + q = 2 * 3191 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨53, 6329, rfl, by norm_num, by norm_num, practical_54, practical_6328⟩
private theorem row_3192 : ∃ p q : ℕ, p + q = 2 * 3192 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨127, 6257, rfl, by norm_num, by norm_num, practical_128, practical_6256⟩
private theorem row_3193 : ∃ p q : ℕ, p + q = 2 * 3193 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨223, 6163, rfl, by norm_num, by norm_num, practical_224, practical_6162⟩
private theorem row_3194 : ∃ p q : ℕ, p + q = 2 * 3194 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6131, 257, rfl, by norm_num, by norm_num, practical_6132, practical_256⟩
private theorem row_3195 : ∃ p q : ℕ, p + q = 2 * 3195 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨227, 6163, rfl, by norm_num, by norm_num, practical_228, practical_6162⟩
private theorem row_3196 : ∃ p q : ℕ, p + q = 2 * 3196 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨31, 6361, rfl, by norm_num, by norm_num, practical_32, practical_6360⟩
private theorem row_3197 : ∃ p q : ℕ, p + q = 2 * 3197 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6389, 5, rfl, by norm_num, by norm_num, practical_6390, practical_4⟩
private theorem row_3198 : ∃ p q : ℕ, p + q = 2 * 3198 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨233, 6163, rfl, by norm_num, by norm_num, practical_234, practical_6162⟩
private theorem row_3199 : ∃ p q : ℕ, p + q = 2 * 3199 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨127, 6271, rfl, by norm_num, by norm_num, practical_128, practical_6270⟩
private theorem row_3200 : ∃ p q : ℕ, p + q = 2 * 3200 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨71, 6329, rfl, by norm_num, by norm_num, practical_72, practical_6328⟩
private theorem row_3201 : ∃ p q : ℕ, p + q = 2 * 3201 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨239, 6163, rfl, by norm_num, by norm_num, practical_240, practical_6162⟩
private theorem row_3202 : ∃ p q : ℕ, p + q = 2 * 3202 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨271, 6133, rfl, by norm_num, by norm_num, practical_272, practical_6132⟩
private theorem row_3203 : ∃ p q : ℕ, p + q = 2 * 3203 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6317, 89, rfl, by norm_num, by norm_num, practical_6318, practical_88⟩
private theorem row_3204 : ∃ p q : ℕ, p + q = 2 * 3204 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨47, 6361, rfl, by norm_num, by norm_num, practical_48, practical_6360⟩
private theorem row_3205 : ∃ p q : ℕ, p + q = 2 * 3205 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6343, 67, rfl, by norm_num, by norm_num, practical_6344, practical_66⟩
private theorem row_3206 : ∃ p q : ℕ, p + q = 2 * 3206 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6323, 89, rfl, by norm_num, by norm_num, practical_6324, practical_88⟩
private theorem row_3207 : ∃ p q : ℕ, p + q = 2 * 3207 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨53, 6361, rfl, by norm_num, by norm_num, practical_54, practical_6360⟩
private theorem row_3208 : ∃ p q : ℕ, p + q = 2 * 3208 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6343, 73, rfl, by norm_num, by norm_num, practical_6344, practical_72⟩
private theorem row_3209 : ∃ p q : ℕ, p + q = 2 * 3209 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6389, 29, rfl, by norm_num, by norm_num, practical_6390, practical_28⟩
private theorem row_3210 : ∃ p q : ℕ, p + q = 2 * 3210 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨149, 6271, rfl, by norm_num, by norm_num, practical_150, practical_6270⟩
private theorem row_3211 : ∃ p q : ℕ, p + q = 2 * 3211 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6271, 151, rfl, by norm_num, by norm_num, practical_6272, practical_150⟩
private theorem row_3212 : ∃ p q : ℕ, p + q = 2 * 3212 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6323, 101, rfl, by norm_num, by norm_num, practical_6324, practical_100⟩
private theorem row_3213 : ∃ p q : ℕ, p + q = 2 * 3213 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨263, 6163, rfl, by norm_num, by norm_num, practical_264, practical_6162⟩
private theorem row_3214 : ∃ p q : ℕ, p + q = 2 * 3214 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6247, 181, rfl, by norm_num, by norm_num, practical_6248, practical_180⟩
private theorem row_3215 : ∃ p q : ℕ, p + q = 2 * 3215 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6317, 113, rfl, by norm_num, by norm_num, practical_6318, practical_112⟩
private theorem row_3216 : ∃ p q : ℕ, p + q = 2 * 3216 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨71, 6361, rfl, by norm_num, by norm_num, practical_72, practical_6360⟩
private theorem row_3217 : ∃ p q : ℕ, p + q = 2 * 3217 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨271, 6163, rfl, by norm_num, by norm_num, practical_272, practical_6162⟩
private theorem row_3218 : ∃ p q : ℕ, p + q = 2 * 3218 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨107, 6329, rfl, by norm_num, by norm_num, practical_108, practical_6328⟩
private theorem row_3219 : ∃ p q : ℕ, p + q = 2 * 3219 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6359, 79, rfl, by norm_num, by norm_num, practical_6360, practical_78⟩
private theorem row_3220 : ∃ p q : ℕ, p + q = 2 * 3220 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨79, 6361, rfl, by norm_num, by norm_num, practical_80, practical_6360⟩
private theorem row_3221 : ∃ p q : ℕ, p + q = 2 * 3221 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6089, 353, rfl, by norm_num, by norm_num, practical_6090, practical_352⟩
private theorem row_3222 : ∃ p q : ℕ, p + q = 2 * 3222 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨311, 6133, rfl, by norm_num, by norm_num, practical_312, practical_6132⟩
private theorem row_3223 : ∃ p q : ℕ, p + q = 2 * 3223 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨967, 5479, rfl, by norm_num, by norm_num, practical_968, practical_5478⟩
private theorem row_3224 : ∃ p q : ℕ, p + q = 2 * 3224 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6359, 89, rfl, by norm_num, by norm_num, practical_6360, practical_88⟩
private theorem row_3225 : ∃ p q : ℕ, p + q = 2 * 3225 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨179, 6271, rfl, by norm_num, by norm_num, practical_180, practical_6270⟩
private theorem row_3226 : ∃ p q : ℕ, p + q = 2 * 3226 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6449, rfl, by norm_num, by norm_num, practical_4, practical_6448⟩
private theorem row_3227 : ∃ p q : ℕ, p + q = 2 * 3227 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6451, rfl, by norm_num, by norm_num, practical_4, practical_6450⟩
private theorem row_3228 : ∃ p q : ℕ, p + q = 2 * 3228 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6451, rfl, by norm_num, by norm_num, practical_6, practical_6450⟩
private theorem row_3229 : ∃ p q : ℕ, p + q = 2 * 3229 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6451, rfl, by norm_num, by norm_num, practical_8, practical_6450⟩
private theorem row_3230 : ∃ p q : ℕ, p + q = 2 * 3230 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6359, 101, rfl, by norm_num, by norm_num, practical_6360, practical_100⟩
private theorem row_3231 : ∃ p q : ℕ, p + q = 2 * 3231 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨191, 6271, rfl, by norm_num, by norm_num, practical_192, practical_6270⟩
private theorem row_3232 : ∃ p q : ℕ, p + q = 2 * 3232 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨103, 6361, rfl, by norm_num, by norm_num, practical_104, practical_6360⟩
private theorem row_3233 : ∃ p q : ℕ, p + q = 2 * 3233 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨569, 5897, rfl, by norm_num, by norm_num, practical_570, practical_5896⟩
private theorem row_3234 : ∃ p q : ℕ, p + q = 2 * 3234 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨17, 6451, rfl, by norm_num, by norm_num, practical_18, practical_6450⟩
private theorem row_3235 : ∃ p q : ℕ, p + q = 2 * 3235 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨19, 6451, rfl, by norm_num, by norm_num, practical_20, practical_6450⟩
private theorem row_3236 : ∃ p q : ℕ, p + q = 2 * 3236 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6359, 113, rfl, by norm_num, by norm_num, practical_6360, practical_112⟩
private theorem row_3237 : ∃ p q : ℕ, p + q = 2 * 3237 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨311, 6163, rfl, by norm_num, by norm_num, practical_312, practical_6162⟩
private theorem row_3238 : ∃ p q : ℕ, p + q = 2 * 3238 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6473, 3, rfl, by norm_num, by norm_num, practical_6474, practical_2⟩
private theorem row_3239 : ∃ p q : ℕ, p + q = 2 * 3239 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6389, 89, rfl, by norm_num, by norm_num, practical_6390, practical_88⟩
private theorem row_3240 : ∃ p q : ℕ, p + q = 2 * 3240 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨31, 6449, rfl, by norm_num, by norm_num, practical_32, practical_6448⟩
private theorem row_3241 : ∃ p q : ℕ, p + q = 2 * 3241 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨31, 6451, rfl, by norm_num, by norm_num, practical_32, practical_6450⟩
private theorem row_3242 : ∃ p q : ℕ, p + q = 2 * 3242 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6131, 353, rfl, by norm_num, by norm_num, practical_6132, practical_352⟩
private theorem row_3243 : ∃ p q : ℕ, p + q = 2 * 3243 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6323, 163, rfl, by norm_num, by norm_num, practical_6324, practical_162⟩
private theorem row_3244 : ∃ p q : ℕ, p + q = 2 * 3244 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨127, 6361, rfl, by norm_num, by norm_num, practical_128, practical_6360⟩
private theorem row_3245 : ∃ p q : ℕ, p + q = 2 * 3245 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨233, 6257, rfl, by norm_num, by norm_num, practical_234, practical_6256⟩
private theorem row_3246 : ∃ p q : ℕ, p + q = 2 * 3246 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6379, 113, rfl, by norm_num, by norm_num, practical_6380, practical_112⟩
private theorem row_3247 : ∃ p q : ℕ, p + q = 2 * 3247 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3607, 2887, rfl, by norm_num, by norm_num, practical_3608, practical_2886⟩
private theorem row_3248 : ∃ p q : ℕ, p + q = 2 * 3248 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6143, 353, rfl, by norm_num, by norm_num, practical_6144, practical_352⟩
private theorem row_3249 : ∃ p q : ℕ, p + q = 2 * 3249 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨47, 6451, rfl, by norm_num, by norm_num, practical_48, practical_6450⟩
private theorem row_3250 : ∃ p q : ℕ, p + q = 2 * 3250 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨367, 6133, rfl, by norm_num, by norm_num, practical_368, practical_6132⟩
private theorem row_3251 : ∃ p q : ℕ, p + q = 2 * 3251 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6389, 113, rfl, by norm_num, by norm_num, practical_6390, practical_112⟩
private theorem row_3252 : ∃ p q : ℕ, p + q = 2 * 3252 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨53, 6451, rfl, by norm_num, by norm_num, practical_54, practical_6450⟩
private theorem row_3253 : ∃ p q : ℕ, p + q = 2 * 3253 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨1087, 5419, rfl, by norm_num, by norm_num, practical_1088, practical_5418⟩
private theorem row_3254 : ∃ p q : ℕ, p + q = 2 * 3254 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨179, 6329, rfl, by norm_num, by norm_num, practical_180, practical_6328⟩
private theorem row_3255 : ∃ p q : ℕ, p + q = 2 * 3255 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨149, 6361, rfl, by norm_num, by norm_num, practical_150, practical_6360⟩
private theorem row_3256 : ∃ p q : ℕ, p + q = 2 * 3256 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6271, 241, rfl, by norm_num, by norm_num, practical_6272, practical_240⟩
private theorem row_3257 : ∃ p q : ℕ, p + q = 2 * 3257 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6317, 197, rfl, by norm_num, by norm_num, practical_6318, practical_196⟩
private theorem row_3258 : ∃ p q : ℕ, p + q = 2 * 3258 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨383, 6133, rfl, by norm_num, by norm_num, practical_384, practical_6132⟩
private theorem row_3259 : ∃ p q : ℕ, p + q = 2 * 3259 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨739, 5779, rfl, by norm_num, by norm_num, practical_740, practical_5778⟩
private theorem row_3260 : ∃ p q : ℕ, p + q = 2 * 3260 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨71, 6449, rfl, by norm_num, by norm_num, practical_72, practical_6448⟩
private theorem row_3261 : ∃ p q : ℕ, p + q = 2 * 3261 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨71, 6451, rfl, by norm_num, by norm_num, practical_72, practical_6450⟩
private theorem row_3262 : ∃ p q : ℕ, p + q = 2 * 3262 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6343, 181, rfl, by norm_num, by norm_num, practical_6344, practical_180⟩
private theorem row_3263 : ∃ p q : ℕ, p + q = 2 * 3263 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨197, 6329, rfl, by norm_num, by norm_num, practical_198, practical_6328⟩
private theorem row_3264 : ∃ p q : ℕ, p + q = 2 * 3264 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨79, 6449, rfl, by norm_num, by norm_num, practical_80, practical_6448⟩
private theorem row_3265 : ∃ p q : ℕ, p + q = 2 * 3265 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨79, 6451, rfl, by norm_num, by norm_num, practical_80, practical_6450⟩
private theorem row_3266 : ∃ p q : ℕ, p + q = 2 * 3266 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6131, 401, rfl, by norm_num, by norm_num, practical_6132, practical_400⟩
private theorem row_3267 : ∃ p q : ℕ, p + q = 2 * 3267 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨263, 6271, rfl, by norm_num, by norm_num, practical_264, practical_6270⟩
private theorem row_3268 : ∃ p q : ℕ, p + q = 2 * 3268 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6343, 193, rfl, by norm_num, by norm_num, practical_6344, practical_192⟩
private theorem row_3269 : ∃ p q : ℕ, p + q = 2 * 3269 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6449, 89, rfl, by norm_num, by norm_num, practical_6450, practical_88⟩
private theorem row_3270 : ∃ p q : ℕ, p + q = 2 * 3270 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨179, 6361, rfl, by norm_num, by norm_num, practical_180, practical_6360⟩
private theorem row_3271 : ∃ p q : ℕ, p + q = 2 * 3271 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨271, 6271, rfl, by norm_num, by norm_num, practical_272, practical_6270⟩
private theorem row_3272 : ∃ p q : ℕ, p + q = 2 * 3272 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6143, 401, rfl, by norm_num, by norm_num, practical_6144, practical_400⟩
private theorem row_3273 : ∃ p q : ℕ, p + q = 2 * 3273 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6269, 277, rfl, by norm_num, by norm_num, practical_6270, practical_276⟩
private theorem row_3274 : ∃ p q : ℕ, p + q = 2 * 3274 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6271, 277, rfl, by norm_num, by norm_num, practical_6272, practical_276⟩
private theorem row_3275 : ∃ p q : ℕ, p + q = 2 * 3275 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨293, 6257, rfl, by norm_num, by norm_num, practical_294, practical_6256⟩
private theorem row_3276 : ∃ p q : ℕ, p + q = 2 * 3276 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨103, 6449, rfl, by norm_num, by norm_num, practical_104, practical_6448⟩
private theorem row_3277 : ∃ p q : ℕ, p + q = 2 * 3277 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨103, 6451, rfl, by norm_num, by norm_num, practical_104, practical_6450⟩
private theorem row_3278 : ∃ p q : ℕ, p + q = 2 * 3278 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6359, 197, rfl, by norm_num, by norm_num, practical_6360, practical_196⟩
private theorem row_3279 : ∃ p q : ℕ, p + q = 2 * 3279 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨107, 6451, rfl, by norm_num, by norm_num, practical_108, practical_6450⟩
private theorem row_3280 : ∃ p q : ℕ, p + q = 2 * 3280 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6247, 313, rfl, by norm_num, by norm_num, practical_6248, practical_312⟩
private theorem row_3281 : ∃ p q : ℕ, p + q = 2 * 3281 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨233, 6329, rfl, by norm_num, by norm_num, practical_234, practical_6328⟩
private theorem row_3282 : ∃ p q : ℕ, p + q = 2 * 3282 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨293, 6271, rfl, by norm_num, by norm_num, practical_294, practical_6270⟩
private theorem row_3283 : ∃ p q : ℕ, p + q = 2 * 3283 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨1087, 5479, rfl, by norm_num, by norm_num, practical_1088, practical_5478⟩
private theorem row_3284 : ∃ p q : ℕ, p + q = 2 * 3284 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨311, 6257, rfl, by norm_num, by norm_num, practical_312, practical_6256⟩
private theorem row_3285 : ∃ p q : ℕ, p + q = 2 * 3285 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6389, 181, rfl, by norm_num, by norm_num, practical_6390, practical_180⟩
private theorem row_3286 : ∃ p q : ℕ, p + q = 2 * 3286 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6569, 3, rfl, by norm_num, by norm_num, practical_6570, practical_2⟩
private theorem row_3287 : ∃ p q : ℕ, p + q = 2 * 3287 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6571, rfl, by norm_num, by norm_num, practical_4, practical_6570⟩
private theorem row_3288 : ∃ p q : ℕ, p + q = 2 * 3288 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6571, rfl, by norm_num, by norm_num, practical_6, practical_6570⟩
private theorem row_3289 : ∃ p q : ℕ, p + q = 2 * 3289 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6571, rfl, by norm_num, by norm_num, practical_8, practical_6570⟩
private theorem row_3290 : ∃ p q : ℕ, p + q = 2 * 3290 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6131, 449, rfl, by norm_num, by norm_num, practical_6132, practical_448⟩
private theorem row_3291 : ∃ p q : ℕ, p + q = 2 * 3291 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨311, 6271, rfl, by norm_num, by norm_num, practical_312, practical_6270⟩
private theorem row_3292 : ∃ p q : ℕ, p + q = 2 * 3292 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6581, rfl, by norm_num, by norm_num, practical_4, practical_6580⟩
private theorem row_3293 : ∃ p q : ℕ, p + q = 2 * 3293 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6581, rfl, by norm_num, by norm_num, practical_6, practical_6580⟩
private theorem row_3294 : ∃ p q : ℕ, p + q = 2 * 3294 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6581, rfl, by norm_num, by norm_num, practical_8, practical_6580⟩
private theorem row_3295 : ∃ p q : ℕ, p + q = 2 * 3295 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨19, 6571, rfl, by norm_num, by norm_num, practical_20, practical_6570⟩
private theorem row_3296 : ∃ p q : ℕ, p + q = 2 * 3296 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨263, 6329, rfl, by norm_num, by norm_num, practical_264, practical_6328⟩
private theorem row_3297 : ∃ p q : ℕ, p + q = 2 * 3297 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨233, 6361, rfl, by norm_num, by norm_num, practical_234, practical_6360⟩
private theorem row_3298 : ∃ p q : ℕ, p + q = 2 * 3298 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨463, 6133, rfl, by norm_num, by norm_num, practical_464, practical_6132⟩
private theorem row_3299 : ∃ p q : ℕ, p + q = 2 * 3299 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨17, 6581, rfl, by norm_num, by norm_num, practical_18, practical_6580⟩
private theorem row_3300 : ∃ p q : ℕ, p + q = 2 * 3300 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨19, 6581, rfl, by norm_num, by norm_num, practical_20, practical_6580⟩
private theorem row_3301 : ∃ p q : ℕ, p + q = 2 * 3301 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨31, 6571, rfl, by norm_num, by norm_num, practical_32, practical_6570⟩
private theorem row_3302 : ∃ p q : ℕ, p + q = 2 * 3302 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6143, 461, rfl, by norm_num, by norm_num, practical_6144, practical_460⟩
private theorem row_3303 : ∃ p q : ℕ, p + q = 2 * 3303 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6569, 37, rfl, by norm_num, by norm_num, practical_6570, practical_36⟩
private theorem row_3304 : ∃ p q : ℕ, p + q = 2 * 3304 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6379, 229, rfl, by norm_num, by norm_num, practical_6380, practical_228⟩
private theorem row_3305 : ∃ p q : ℕ, p + q = 2 * 3305 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6607, 3, rfl, by norm_num, by norm_num, practical_6608, practical_2⟩
private theorem row_3306 : ∃ p q : ℕ, p + q = 2 * 3306 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨31, 6581, rfl, by norm_num, by norm_num, practical_32, practical_6580⟩
private theorem row_3307 : ∃ p q : ℕ, p + q = 2 * 3307 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6607, 7, rfl, by norm_num, by norm_num, practical_6608, practical_6⟩
private theorem row_3308 : ∃ p q : ℕ, p + q = 2 * 3308 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6359, 257, rfl, by norm_num, by norm_num, practical_6360, practical_256⟩
private theorem row_3309 : ∃ p q : ℕ, p + q = 2 * 3309 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨47, 6571, rfl, by norm_num, by norm_num, practical_48, practical_6570⟩
private theorem row_3310 : ∃ p q : ℕ, p + q = 2 * 3310 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6343, 277, rfl, by norm_num, by norm_num, practical_6344, practical_276⟩
private theorem row_3311 : ∃ p q : ℕ, p + q = 2 * 3311 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨293, 6329, rfl, by norm_num, by norm_num, practical_294, practical_6328⟩
private theorem row_3312 : ∃ p q : ℕ, p + q = 2 * 3312 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨53, 6571, rfl, by norm_num, by norm_num, practical_54, practical_6570⟩
private theorem row_3313 : ∃ p q : ℕ, p + q = 2 * 3313 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨463, 6163, rfl, by norm_num, by norm_num, practical_464, practical_6162⟩
private theorem row_3314 : ∃ p q : ℕ, p + q = 2 * 3314 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨47, 6581, rfl, by norm_num, by norm_num, practical_48, practical_6580⟩
private theorem row_3315 : ∃ p q : ℕ, p + q = 2 * 3315 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨179, 6451, rfl, by norm_num, by norm_num, practical_180, practical_6450⟩
private theorem row_3316 : ∃ p q : ℕ, p + q = 2 * 3316 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨271, 6361, rfl, by norm_num, by norm_num, practical_272, practical_6360⟩
private theorem row_3317 : ∃ p q : ℕ, p + q = 2 * 3317 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨53, 6581, rfl, by norm_num, by norm_num, practical_54, practical_6580⟩
private theorem row_3318 : ∃ p q : ℕ, p + q = 2 * 3318 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨739, 5897, rfl, by norm_num, by norm_num, practical_740, practical_5896⟩
private theorem row_3319 : ∃ p q : ℕ, p + q = 2 * 3319 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨859, 5779, rfl, by norm_num, by norm_num, practical_860, practical_5778⟩
private theorem row_3320 : ∃ p q : ℕ, p + q = 2 * 3320 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨191, 6449, rfl, by norm_num, by norm_num, practical_192, practical_6448⟩
private theorem row_3321 : ∃ p q : ℕ, p + q = 2 * 3321 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨71, 6571, rfl, by norm_num, by norm_num, practical_72, practical_6570⟩
private theorem row_3322 : ∃ p q : ℕ, p + q = 2 * 3322 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6607, 37, rfl, by norm_num, by norm_num, practical_6608, practical_36⟩
private theorem row_3323 : ∃ p q : ℕ, p + q = 2 * 3323 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6389, 257, rfl, by norm_num, by norm_num, practical_6390, practical_256⟩
private theorem row_3324 : ∃ p q : ℕ, p + q = 2 * 3324 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨197, 6451, rfl, by norm_num, by norm_num, practical_198, practical_6450⟩
private theorem row_3325 : ∃ p q : ℕ, p + q = 2 * 3325 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨79, 6571, rfl, by norm_num, by norm_num, practical_80, practical_6570⟩
private theorem row_3326 : ∃ p q : ℕ, p + q = 2 * 3326 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨71, 6581, rfl, by norm_num, by norm_num, practical_72, practical_6580⟩
private theorem row_3327 : ∃ p q : ℕ, p + q = 2 * 3327 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨293, 6361, rfl, by norm_num, by norm_num, practical_294, practical_6360⟩
private theorem row_3328 : ∃ p q : ℕ, p + q = 2 * 3328 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6343, 313, rfl, by norm_num, by norm_num, practical_6344, practical_312⟩
private theorem row_3329 : ∃ p q : ℕ, p + q = 2 * 3329 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6569, 89, rfl, by norm_num, by norm_num, practical_6570, practical_88⟩
private theorem row_3330 : ∃ p q : ℕ, p + q = 2 * 3330 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨79, 6581, rfl, by norm_num, by norm_num, practical_80, practical_6580⟩
private theorem row_3331 : ∃ p q : ℕ, p + q = 2 * 3331 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6659, 3, rfl, by norm_num, by norm_num, practical_6660, practical_2⟩
private theorem row_3332 : ∃ p q : ℕ, p + q = 2 * 3332 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3, 6661, rfl, by norm_num, by norm_num, practical_4, practical_6660⟩
private theorem row_3333 : ∃ p q : ℕ, p + q = 2 * 3333 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6661, rfl, by norm_num, by norm_num, practical_6, practical_6660⟩
private theorem row_3334 : ∃ p q : ℕ, p + q = 2 * 3334 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨7, 6661, rfl, by norm_num, by norm_num, practical_8, practical_6660⟩
private theorem row_3335 : ∃ p q : ℕ, p + q = 2 * 3335 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6269, 401, rfl, by norm_num, by norm_num, practical_6270, practical_400⟩
private theorem row_3336 : ∃ p q : ℕ, p + q = 2 * 3336 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨223, 6449, rfl, by norm_num, by norm_num, practical_224, practical_6448⟩
private theorem row_3337 : ∃ p q : ℕ, p + q = 2 * 3337 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨103, 6571, rfl, by norm_num, by norm_num, practical_104, practical_6570⟩
private theorem row_3338 : ∃ p q : ℕ, p + q = 2 * 3338 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6323, 353, rfl, by norm_num, by norm_num, practical_6324, practical_352⟩
private theorem row_3339 : ∃ p q : ℕ, p + q = 2 * 3339 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨17, 6661, rfl, by norm_num, by norm_num, practical_18, practical_6660⟩
private theorem row_3340 : ∃ p q : ℕ, p + q = 2 * 3340 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨19, 6661, rfl, by norm_num, by norm_num, practical_20, practical_6660⟩
private theorem row_3341 : ∃ p q : ℕ, p + q = 2 * 3341 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6569, 113, rfl, by norm_num, by norm_num, practical_6570, practical_112⟩
private theorem row_3342 : ∃ p q : ℕ, p + q = 2 * 3342 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨103, 6581, rfl, by norm_num, by norm_num, practical_104, practical_6580⟩
private theorem row_3343 : ∃ p q : ℕ, p + q = 2 * 3343 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6607, 79, rfl, by norm_num, by norm_num, practical_6608, practical_78⟩
private theorem row_3344 : ∃ p q : ℕ, p + q = 2 * 3344 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨107, 6581, rfl, by norm_num, by norm_num, practical_108, practical_6580⟩
private theorem row_3345 : ∃ p q : ℕ, p + q = 2 * 3345 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨239, 6451, rfl, by norm_num, by norm_num, practical_240, practical_6450⟩
private theorem row_3346 : ∃ p q : ℕ, p + q = 2 * 3346 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨31, 6661, rfl, by norm_num, by norm_num, practical_32, practical_6660⟩
private theorem row_3347 : ∃ p q : ℕ, p + q = 2 * 3347 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨797, 5897, rfl, by norm_num, by norm_num, practical_798, practical_5896⟩
private theorem row_3348 : ∃ p q : ℕ, p + q = 2 * 3348 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨367, 6329, rfl, by norm_num, by norm_num, practical_368, practical_6328⟩
private theorem row_3349 : ∃ p q : ℕ, p + q = 2 * 3349 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨127, 6571, rfl, by norm_num, by norm_num, practical_128, practical_6570⟩
private theorem row_3350 : ∃ p q : ℕ, p + q = 2 * 3350 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6659, 41, rfl, by norm_num, by norm_num, practical_6660, practical_40⟩
private theorem row_3351 : ∃ p q : ℕ, p + q = 2 * 3351 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨569, 6133, rfl, by norm_num, by norm_num, practical_570, practical_6132⟩
private theorem row_3352 : ∃ p q : ℕ, p + q = 2 * 3352 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6607, 97, rfl, by norm_num, by norm_num, practical_6608, practical_96⟩
private theorem row_3353 : ∃ p q : ℕ, p + q = 2 * 3353 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6449, 257, rfl, by norm_num, by norm_num, practical_6450, practical_256⟩
private theorem row_3354 : ∃ p q : ℕ, p + q = 2 * 3354 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨47, 6661, rfl, by norm_num, by norm_num, practical_48, practical_6660⟩
private theorem row_3355 : ∃ p q : ℕ, p + q = 2 * 3355 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨619, 6091, rfl, by norm_num, by norm_num, practical_620, practical_6090⟩
private theorem row_3356 : ∃ p q : ℕ, p + q = 2 * 3356 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6359, 353, rfl, by norm_num, by norm_num, practical_6360, practical_352⟩
private theorem row_3357 : ∃ p q : ℕ, p + q = 2 * 3357 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨53, 6661, rfl, by norm_num, by norm_num, practical_54, practical_6660⟩
private theorem row_3358 : ∃ p q : ℕ, p + q = 2 * 3358 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6607, 109, rfl, by norm_num, by norm_num, practical_6608, practical_108⟩
private theorem row_3359 : ∃ p q : ℕ, p + q = 2 * 3359 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6269, 449, rfl, by norm_num, by norm_num, practical_6270, practical_448⟩
private theorem row_3360 : ∃ p q : ℕ, p + q = 2 * 3360 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨149, 6571, rfl, by norm_num, by norm_num, practical_150, practical_6570⟩
private theorem row_3361 : ∃ p q : ℕ, p + q = 2 * 3361 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨271, 6451, rfl, by norm_num, by norm_num, practical_272, practical_6450⟩
private theorem row_3362 : ∃ p q : ℕ, p + q = 2 * 3362 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨467, 6257, rfl, by norm_num, by norm_num, practical_468, practical_6256⟩
private theorem row_3363 : ∃ p q : ℕ, p + q = 2 * 3363 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6269, 457, rfl, by norm_num, by norm_num, practical_6270, practical_456⟩
private theorem row_3364 : ∃ p q : ℕ, p + q = 2 * 3364 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨367, 6361, rfl, by norm_num, by norm_num, practical_368, practical_6360⟩
private theorem row_3365 : ∃ p q : ℕ, p + q = 2 * 3365 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨149, 6581, rfl, by norm_num, by norm_num, practical_150, practical_6580⟩
private theorem row_3366 : ∃ p q : ℕ, p + q = 2 * 3366 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨71, 6661, rfl, by norm_num, by norm_num, practical_72, practical_6660⟩
private theorem row_3367 : ∃ p q : ℕ, p + q = 2 * 3367 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨463, 6271, rfl, by norm_num, by norm_num, practical_464, practical_6270⟩
private theorem row_3368 : ∃ p q : ℕ, p + q = 2 * 3368 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨839, 5897, rfl, by norm_num, by norm_num, practical_840, practical_5896⟩
private theorem row_3369 : ∃ p q : ℕ, p + q = 2 * 3369 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨467, 6271, rfl, by norm_num, by norm_num, practical_468, practical_6270⟩
private theorem row_3370 : ∃ p q : ℕ, p + q = 2 * 3370 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨79, 6661, rfl, by norm_num, by norm_num, practical_80, practical_6660⟩
private theorem row_3371 : ∃ p q : ℕ, p + q = 2 * 3371 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6389, 353, rfl, by norm_num, by norm_num, practical_6390, practical_352⟩
private theorem row_3372 : ∃ p q : ℕ, p + q = 2 * 3372 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨293, 6451, rfl, by norm_num, by norm_num, practical_294, practical_6450⟩
private theorem row_3373 : ∃ p q : ℕ, p + q = 2 * 3373 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨967, 5779, rfl, by norm_num, by norm_num, practical_968, practical_5778⟩
private theorem row_3374 : ∃ p q : ℕ, p + q = 2 * 3374 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨419, 6329, rfl, by norm_num, by norm_num, practical_420, practical_6328⟩
private theorem row_3375 : ∃ p q : ℕ, p + q = 2 * 3375 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨179, 6571, rfl, by norm_num, by norm_num, practical_180, practical_6570⟩
private theorem row_3376 : ∃ p q : ℕ, p + q = 2 * 3376 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨619, 6133, rfl, by norm_num, by norm_num, practical_620, practical_6132⟩
private theorem row_3377 : ∃ p q : ℕ, p + q = 2 * 3377 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨857, 5897, rfl, by norm_num, by norm_num, practical_858, practical_5896⟩
private theorem row_3378 : ∃ p q : ℕ, p + q = 2 * 3378 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨859, 5897, rfl, by norm_num, by norm_num, practical_860, practical_5896⟩
private theorem row_3379 : ∃ p q : ℕ, p + q = 2 * 3379 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6607, 151, rfl, by norm_num, by norm_num, practical_6608, practical_150⟩
private theorem row_3380 : ∃ p q : ℕ, p + q = 2 * 3380 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨179, 6581, rfl, by norm_num, by norm_num, practical_180, practical_6580⟩
private theorem row_3381 : ∃ p q : ℕ, p + q = 2 * 3381 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨191, 6571, rfl, by norm_num, by norm_num, practical_192, practical_6570⟩
private theorem row_3382 : ∃ p q : ℕ, p + q = 2 * 3382 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨103, 6661, rfl, by norm_num, by norm_num, practical_104, practical_6660⟩
private theorem row_3383 : ∃ p q : ℕ, p + q = 2 * 3383 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6569, 197, rfl, by norm_num, by norm_num, practical_6570, practical_196⟩
private theorem row_3384 : ∃ p q : ℕ, p + q = 2 * 3384 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨107, 6661, rfl, by norm_num, by norm_num, practical_108, practical_6660⟩
private theorem row_3385 : ∃ p q : ℕ, p + q = 2 * 3385 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6607, 163, rfl, by norm_num, by norm_num, practical_6608, practical_162⟩
private theorem row_3386 : ∃ p q : ℕ, p + q = 2 * 3386 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6323, 449, rfl, by norm_num, by norm_num, practical_6324, practical_448⟩
private theorem row_3387 : ∃ p q : ℕ, p + q = 2 * 3387 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6317, 457, rfl, by norm_num, by norm_num, practical_6318, practical_456⟩
private theorem row_3388 : ∃ p q : ℕ, p + q = 2 * 3388 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨643, 6133, rfl, by norm_num, by norm_num, practical_644, practical_6132⟩
private theorem row_3389 : ∃ p q : ℕ, p + q = 2 * 3389 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨197, 6581, rfl, by norm_num, by norm_num, practical_198, practical_6580⟩
private theorem row_3390 : ∃ p q : ℕ, p + q = 2 * 3390 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨419, 6361, rfl, by norm_num, by norm_num, practical_420, practical_6360⟩
private theorem row_3391 : ∃ p q : ℕ, p + q = 2 * 3391 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨619, 6163, rfl, by norm_num, by norm_num, practical_620, practical_6162⟩
private theorem row_3392 : ∃ p q : ℕ, p + q = 2 * 3392 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6323, 461, rfl, by norm_num, by norm_num, practical_6324, practical_460⟩
private theorem row_3393 : ∃ p q : ℕ, p + q = 2 * 3393 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨5, 6781, rfl, by norm_num, by norm_num, practical_6, practical_6780⟩
private theorem row_3394 : ∃ p q : ℕ, p + q = 2 * 3394 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨127, 6661, rfl, by norm_num, by norm_num, practical_128, practical_6660⟩
private theorem row_3395 : ∃ p q : ℕ, p + q = 2 * 3395 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6389, 401, rfl, by norm_num, by norm_num, practical_6390, practical_400⟩
private theorem row_3396 : ∃ p q : ℕ, p + q = 2 * 3396 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨463, 6329, rfl, by norm_num, by norm_num, practical_464, practical_6328⟩
private theorem row_3397 : ∃ p q : ℕ, p + q = 2 * 3397 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨223, 6571, rfl, by norm_num, by norm_num, practical_224, practical_6570⟩
private theorem row_3398 : ∃ p q : ℕ, p + q = 2 * 3398 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨467, 6329, rfl, by norm_num, by norm_num, practical_468, practical_6328⟩
private theorem row_3399 : ∃ p q : ℕ, p + q = 2 * 3399 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨17, 6781, rfl, by norm_num, by norm_num, practical_18, practical_6780⟩
private theorem row_3400 : ∃ p q : ℕ, p + q = 2 * 3400 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨19, 6781, rfl, by norm_num, by norm_num, practical_20, practical_6780⟩
private theorem row_3401 : ∃ p q : ℕ, p + q = 2 * 3401 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6449, 353, rfl, by norm_num, by norm_num, practical_6450, practical_352⟩
private theorem row_3402 : ∃ p q : ℕ, p + q = 2 * 3402 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨223, 6581, rfl, by norm_num, by norm_num, practical_224, practical_6580⟩
private theorem row_3403 : ∃ p q : ℕ, p + q = 2 * 3403 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6607, 199, rfl, by norm_num, by norm_num, practical_6608, practical_198⟩
private theorem row_3404 : ∃ p q : ℕ, p + q = 2 * 3404 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨227, 6581, rfl, by norm_num, by norm_num, practical_228, practical_6580⟩
private theorem row_3405 : ∃ p q : ℕ, p + q = 2 * 3405 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨149, 6661, rfl, by norm_num, by norm_num, practical_150, practical_6660⟩
private theorem row_3406 : ∃ p q : ℕ, p + q = 2 * 3406 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨31, 6781, rfl, by norm_num, by norm_num, practical_32, practical_6780⟩
private theorem row_3407 : ∃ p q : ℕ, p + q = 2 * 3407 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨233, 6581, rfl, by norm_num, by norm_num, practical_234, practical_6580⟩
private theorem row_3408 : ∃ p q : ℕ, p + q = 2 * 3408 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨367, 6449, rfl, by norm_num, by norm_num, practical_368, practical_6448⟩
private theorem row_3409 : ∃ p q : ℕ, p + q = 2 * 3409 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨367, 6451, rfl, by norm_num, by norm_num, practical_368, practical_6450⟩
private theorem row_3410 : ∃ p q : ℕ, p + q = 2 * 3410 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨239, 6581, rfl, by norm_num, by norm_num, practical_240, practical_6580⟩
private theorem row_3411 : ∃ p q : ℕ, p + q = 2 * 3411 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6659, 163, rfl, by norm_num, by norm_num, practical_6660, practical_162⟩
private theorem row_3412 : ∃ p q : ℕ, p + q = 2 * 3412 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨463, 6361, rfl, by norm_num, by norm_num, practical_464, practical_6360⟩
private theorem row_3413 : ∃ p q : ℕ, p + q = 2 * 3413 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6569, 257, rfl, by norm_num, by norm_num, practical_6570, practical_256⟩
private theorem row_3414 : ∃ p q : ℕ, p + q = 2 * 3414 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨47, 6781, rfl, by norm_num, by norm_num, practical_48, practical_6780⟩
private theorem row_3415 : ∃ p q : ℕ, p + q = 2 * 3415 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨739, 6091, rfl, by norm_num, by norm_num, practical_740, practical_6090⟩
private theorem row_3416 : ∃ p q : ℕ, p + q = 2 * 3416 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨383, 6449, rfl, by norm_num, by norm_num, practical_384, practical_6448⟩
private theorem row_3417 : ∃ p q : ℕ, p + q = 2 * 3417 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨53, 6781, rfl, by norm_num, by norm_num, practical_54, practical_6780⟩
private theorem row_3418 : ∃ p q : ℕ, p + q = 2 * 3418 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6607, 229, rfl, by norm_num, by norm_num, practical_6608, practical_228⟩
private theorem row_3419 : ∃ p q : ℕ, p + q = 2 * 3419 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6389, 449, rfl, by norm_num, by norm_num, practical_6390, practical_448⟩
private theorem row_3420 : ∃ p q : ℕ, p + q = 2 * 3420 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨179, 6661, rfl, by norm_num, by norm_num, practical_180, practical_6660⟩
private theorem row_3421 : ∃ p q : ℕ, p + q = 2 * 3421 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨271, 6571, rfl, by norm_num, by norm_num, practical_272, practical_6570⟩
private theorem row_3422 : ∃ p q : ℕ, p + q = 2 * 3422 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨263, 6581, rfl, by norm_num, by norm_num, practical_264, practical_6580⟩
private theorem row_3423 : ∃ p q : ℕ, p + q = 2 * 3423 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6389, 457, rfl, by norm_num, by norm_num, practical_6390, practical_456⟩
private theorem row_3424 : ∃ p q : ℕ, p + q = 2 * 3424 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6607, 241, rfl, by norm_num, by norm_num, practical_6608, practical_240⟩
private theorem row_3425 : ∃ p q : ℕ, p + q = 2 * 3425 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨269, 6581, rfl, by norm_num, by norm_num, practical_270, practical_6580⟩
private theorem row_3426 : ∃ p q : ℕ, p + q = 2 * 3426 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨71, 6781, rfl, by norm_num, by norm_num, practical_72, practical_6780⟩
private theorem row_3427 : ∃ p q : ℕ, p + q = 2 * 3427 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨3967, 2887, rfl, by norm_num, by norm_num, practical_3968, practical_2886⟩
private theorem row_3428 : ∃ p q : ℕ, p + q = 2 * 3428 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6659, 197, rfl, by norm_num, by norm_num, practical_6660, practical_196⟩
private theorem row_3429 : ∃ p q : ℕ, p + q = 2 * 3429 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨197, 6661, rfl, by norm_num, by norm_num, practical_198, practical_6660⟩
private theorem row_3430 : ∃ p q : ℕ, p + q = 2 * 3430 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨79, 6781, rfl, by norm_num, by norm_num, practical_80, practical_6780⟩
private theorem row_3431 : ∃ p q : ℕ, p + q = 2 * 3431 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨4421, 2441, rfl, by norm_num, by norm_num, practical_4422, practical_2440⟩
private theorem row_3432 : ∃ p q : ℕ, p + q = 2 * 3432 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨293, 6571, rfl, by norm_num, by norm_num, practical_294, practical_6570⟩
private theorem row_3433 : ∃ p q : ℕ, p + q = 2 * 3433 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨1087, 5779, rfl, by norm_num, by norm_num, practical_1088, practical_5778⟩
private theorem row_3434 : ∃ p q : ℕ, p + q = 2 * 3434 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨419, 6449, rfl, by norm_num, by norm_num, practical_420, practical_6448⟩
private theorem row_3435 : ∃ p q : ℕ, p + q = 2 * 3435 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨419, 6451, rfl, by norm_num, by norm_num, practical_420, practical_6450⟩
private theorem row_3436 : ∃ p q : ℕ, p + q = 2 * 3436 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨739, 6133, rfl, by norm_num, by norm_num, practical_740, practical_6132⟩
private theorem row_3437 : ∃ p q : ℕ, p + q = 2 * 3437 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨293, 6581, rfl, by norm_num, by norm_num, practical_294, practical_6580⟩
private theorem row_3438 : ∃ p q : ℕ, p + q = 2 * 3438 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨619, 6257, rfl, by norm_num, by norm_num, practical_620, practical_6256⟩
private theorem row_3439 : ∃ p q : ℕ, p + q = 2 * 3439 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6607, 271, rfl, by norm_num, by norm_num, practical_6608, practical_270⟩
private theorem row_3440 : ∃ p q : ℕ, p + q = 2 * 3440 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨6779, 101, rfl, by norm_num, by norm_num, practical_6780, practical_100⟩
private theorem row_3441 : ∃ p q : ℕ, p + q = 2 * 3441 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨311, 6571, rfl, by norm_num, by norm_num, practical_312, practical_6570⟩
private theorem row_3442 : ∃ p q : ℕ, p + q = 2 * 3442 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨223, 6661, rfl, by norm_num, by norm_num, practical_224, practical_6660⟩
private theorem row_3443 : ∃ p q : ℕ, p + q = 2 * 3443 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨557, 6329, rfl, by norm_num, by norm_num, practical_558, practical_6328⟩
private theorem row_3444 : ∃ p q : ℕ, p + q = 2 * 3444 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨107, 6781, rfl, by norm_num, by norm_num, practical_108, practical_6780⟩
private theorem row_3445 : ∃ p q : ℕ, p + q = 2 * 3445 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨619, 6271, rfl, by norm_num, by norm_num, practical_620, practical_6270⟩
private theorem row_3446 : ∃ p q : ℕ, p + q = 2 * 3446 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨311, 6581, rfl, by norm_num, by norm_num, practical_312, practical_6580⟩
private theorem row_3447 : ∃ p q : ℕ, p + q = 2 * 3447 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨233, 6661, rfl, by norm_num, by norm_num, practical_234, practical_6660⟩
private theorem row_3448 : ∃ p q : ℕ, p + q = 2 * 3448 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨1663, 5233, rfl, by norm_num, by norm_num, practical_1664, practical_5232⟩
private theorem row_3449 : ∃ p q : ℕ, p + q = 2 * 3449 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨569, 6329, rfl, by norm_num, by norm_num, practical_570, practical_6328⟩
private theorem row_3450 : ∃ p q : ℕ, p + q = 2 * 3450 ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) :=
  ⟨239, 6661, rfl, by norm_num, by norm_num, practical_240, practical_6660⟩

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a209320_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  interval_cases n
  · exact row_3151
  · exact row_3152
  · exact row_3153
  · exact row_3154
  · exact row_3155
  · exact row_3156
  · exact row_3157
  · exact row_3158
  · exact row_3159
  · exact row_3160
  · exact row_3161
  · exact row_3162
  · exact row_3163
  · exact row_3164
  · exact row_3165
  · exact row_3166
  · exact row_3167
  · exact row_3168
  · exact row_3169
  · exact row_3170
  · exact row_3171
  · exact row_3172
  · exact row_3173
  · exact row_3174
  · exact row_3175
  · exact row_3176
  · exact row_3177
  · exact row_3178
  · exact row_3179
  · exact row_3180
  · exact row_3181
  · exact row_3182
  · exact row_3183
  · exact row_3184
  · exact row_3185
  · exact row_3186
  · exact row_3187
  · exact row_3188
  · exact row_3189
  · exact row_3190
  · exact row_3191
  · exact row_3192
  · exact row_3193
  · exact row_3194
  · exact row_3195
  · exact row_3196
  · exact row_3197
  · exact row_3198
  · exact row_3199
  · exact row_3200
  · exact row_3201
  · exact row_3202
  · exact row_3203
  · exact row_3204
  · exact row_3205
  · exact row_3206
  · exact row_3207
  · exact row_3208
  · exact row_3209
  · exact row_3210
  · exact row_3211
  · exact row_3212
  · exact row_3213
  · exact row_3214
  · exact row_3215
  · exact row_3216
  · exact row_3217
  · exact row_3218
  · exact row_3219
  · exact row_3220
  · exact row_3221
  · exact row_3222
  · exact row_3223
  · exact row_3224
  · exact row_3225
  · exact row_3226
  · exact row_3227
  · exact row_3228
  · exact row_3229
  · exact row_3230
  · exact row_3231
  · exact row_3232
  · exact row_3233
  · exact row_3234
  · exact row_3235
  · exact row_3236
  · exact row_3237
  · exact row_3238
  · exact row_3239
  · exact row_3240
  · exact row_3241
  · exact row_3242
  · exact row_3243
  · exact row_3244
  · exact row_3245
  · exact row_3246
  · exact row_3247
  · exact row_3248
  · exact row_3249
  · exact row_3250
  · exact row_3251
  · exact row_3252
  · exact row_3253
  · exact row_3254
  · exact row_3255
  · exact row_3256
  · exact row_3257
  · exact row_3258
  · exact row_3259
  · exact row_3260
  · exact row_3261
  · exact row_3262
  · exact row_3263
  · exact row_3264
  · exact row_3265
  · exact row_3266
  · exact row_3267
  · exact row_3268
  · exact row_3269
  · exact row_3270
  · exact row_3271
  · exact row_3272
  · exact row_3273
  · exact row_3274
  · exact row_3275
  · exact row_3276
  · exact row_3277
  · exact row_3278
  · exact row_3279
  · exact row_3280
  · exact row_3281
  · exact row_3282
  · exact row_3283
  · exact row_3284
  · exact row_3285
  · exact row_3286
  · exact row_3287
  · exact row_3288
  · exact row_3289
  · exact row_3290
  · exact row_3291
  · exact row_3292
  · exact row_3293
  · exact row_3294
  · exact row_3295
  · exact row_3296
  · exact row_3297
  · exact row_3298
  · exact row_3299
  · exact row_3300
  · exact row_3301
  · exact row_3302
  · exact row_3303
  · exact row_3304
  · exact row_3305
  · exact row_3306
  · exact row_3307
  · exact row_3308
  · exact row_3309
  · exact row_3310
  · exact row_3311
  · exact row_3312
  · exact row_3313
  · exact row_3314
  · exact row_3315
  · exact row_3316
  · exact row_3317
  · exact row_3318
  · exact row_3319
  · exact row_3320
  · exact row_3321
  · exact row_3322
  · exact row_3323
  · exact row_3324
  · exact row_3325
  · exact row_3326
  · exact row_3327
  · exact row_3328
  · exact row_3329
  · exact row_3330
  · exact row_3331
  · exact row_3332
  · exact row_3333
  · exact row_3334
  · exact row_3335
  · exact row_3336
  · exact row_3337
  · exact row_3338
  · exact row_3339
  · exact row_3340
  · exact row_3341
  · exact row_3342
  · exact row_3343
  · exact row_3344
  · exact row_3345
  · exact row_3346
  · exact row_3347
  · exact row_3348
  · exact row_3349
  · exact row_3350
  · exact row_3351
  · exact row_3352
  · exact row_3353
  · exact row_3354
  · exact row_3355
  · exact row_3356
  · exact row_3357
  · exact row_3358
  · exact row_3359
  · exact row_3360
  · exact row_3361
  · exact row_3362
  · exact row_3363
  · exact row_3364
  · exact row_3365
  · exact row_3366
  · exact row_3367
  · exact row_3368
  · exact row_3369
  · exact row_3370
  · exact row_3371
  · exact row_3372
  · exact row_3373
  · exact row_3374
  · exact row_3375
  · exact row_3376
  · exact row_3377
  · exact row_3378
  · exact row_3379
  · exact row_3380
  · exact row_3381
  · exact row_3382
  · exact row_3383
  · exact row_3384
  · exact row_3385
  · exact row_3386
  · exact row_3387
  · exact row_3388
  · exact row_3389
  · exact row_3390
  · exact row_3391
  · exact row_3392
  · exact row_3393
  · exact row_3394
  · exact row_3395
  · exact row_3396
  · exact row_3397
  · exact row_3398
  · exact row_3399
  · exact row_3400
  · exact row_3401
  · exact row_3402
  · exact row_3403
  · exact row_3404
  · exact row_3405
  · exact row_3406
  · exact row_3407
  · exact row_3408
  · exact row_3409
  · exact row_3410
  · exact row_3411
  · exact row_3412
  · exact row_3413
  · exact row_3414
  · exact row_3415
  · exact row_3416
  · exact row_3417
  · exact row_3418
  · exact row_3419
  · exact row_3420
  · exact row_3421
  · exact row_3422
  · exact row_3423
  · exact row_3424
  · exact row_3425
  · exact row_3426
  · exact row_3427
  · exact row_3428
  · exact row_3429
  · exact row_3430
  · exact row_3431
  · exact row_3432
  · exact row_3433
  · exact row_3434
  · exact row_3435
  · exact row_3436
  · exact row_3437
  · exact row_3438
  · exact row_3439
  · exact row_3440
  · exact row_3441
  · exact row_3442
  · exact row_3443
  · exact row_3444
  · exact row_3445
  · exact row_3446
  · exact row_3447
  · exact row_3448
  · exact row_3449
  · exact row_3450
