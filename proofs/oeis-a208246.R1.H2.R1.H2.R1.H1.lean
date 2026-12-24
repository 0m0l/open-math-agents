import OMAReductions.R_oeis_a208246_R1_H2_R1_H2_R1
import Mathlib

/-
OEIS A208246, inputs 3151 through 3450.
The divisor coverage lemmas are adapted from @josephabickel,
https://lefttosolve.com/r/107143 (the preceding interval).
Only a prefix of the divisors is needed. Once its sum reaches m,
each remaining divisor can be adjoined without creating a gap.
-/



open OMA.S_oeis_a208246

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
  refine ⟨hm, fun k hk => he k ?_⟩
  simpa [ArithmeticFunction.sigma_apply] using hk

private theorem practical_4 : IsPractical 4 :=
  isPracticalOf (ds := [4, 2, 1]) (by decide)
private theorem practical_8 : IsPractical 8 :=
  isPracticalOf (ds := [8, 4, 2, 1]) (by decide)
private theorem practical_12 : IsPractical 12 :=
  isPracticalOf (ds := [6, 4, 3, 2, 1]) (by decide)
private theorem practical_16 : IsPractical 16 :=
  isPracticalOf (ds := [16, 8, 4, 2, 1]) (by decide)
private theorem practical_20 : IsPractical 20 :=
  isPracticalOf (ds := [10, 5, 4, 2, 1]) (by decide)
private theorem practical_24 : IsPractical 24 :=
  isPracticalOf (ds := [8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_28 : IsPractical 28 :=
  isPracticalOf (ds := [14, 7, 4, 2, 1]) (by decide)
private theorem practical_32 : IsPractical 32 :=
  isPracticalOf (ds := [32, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_36 : IsPractical 36 :=
  isPracticalOf (ds := [12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_40 : IsPractical 40 :=
  isPracticalOf (ds := [20, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem practical_56 : IsPractical 56 :=
  isPracticalOf (ds := [28, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem practical_60 : IsPractical 60 :=
  isPracticalOf (ds := [20, 15, 12, 10, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem practical_64 : IsPractical 64 :=
  isPracticalOf (ds := [64, 32, 16, 8, 4, 2, 1]) (by decide)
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
private theorem practical_192 : IsPractical 192 :=
  isPracticalOf (ds := [64, 48, 32, 24, 16, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_196 : IsPractical 196 :=
  isPracticalOf (ds := [98, 49, 28, 14, 7, 4, 2, 1]) (by decide)
private theorem practical_200 : IsPractical 200 :=
  isPracticalOf (ds := [100, 50, 40, 25, 20, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem practical_204 : IsPractical 204 :=
  isPracticalOf (ds := [102, 68, 51, 34, 17, 12, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_208 : IsPractical 208 :=
  isPracticalOf (ds := [104, 52, 26, 16, 13, 8, 4, 2, 1]) (by decide)
private theorem practical_216 : IsPractical 216 :=
  isPracticalOf (ds := [72, 54, 36, 27, 24, 18, 12, 9, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_220 : IsPractical 220 :=
  isPracticalOf (ds := [110, 55, 44, 22, 20, 11, 10, 5, 4, 2, 1]) (by decide)
private theorem practical_224 : IsPractical 224 :=
  isPracticalOf (ds := [112, 56, 32, 28, 16, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem practical_228 : IsPractical 228 :=
  isPracticalOf (ds := [114, 76, 57, 38, 19, 12, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_252 : IsPractical 252 :=
  isPracticalOf (ds := [63, 42, 36, 28, 21, 18, 14, 12, 9, 7, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_256 : IsPractical 256 :=
  isPracticalOf (ds := [256, 128, 64, 32, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_260 : IsPractical 260 :=
  isPracticalOf (ds := [130, 65, 52, 26, 20, 13, 10, 5, 4, 2, 1]) (by decide)
private theorem practical_264 : IsPractical 264 :=
  isPracticalOf (ds := [88, 66, 44, 33, 24, 22, 12, 11, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_300 : IsPractical 300 :=
  isPracticalOf (ds := [75, 60, 50, 30, 25, 20, 15, 12, 10, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem practical_304 : IsPractical 304 :=
  isPracticalOf (ds := [152, 76, 38, 19, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_308 : IsPractical 308 :=
  isPracticalOf (ds := [154, 77, 44, 28, 22, 14, 11, 7, 4, 2, 1]) (by decide)
private theorem practical_312 : IsPractical 312 :=
  isPracticalOf (ds := [104, 78, 52, 39, 26, 24, 13, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_456 : IsPractical 456 :=
  isPracticalOf (ds := [152, 114, 76, 57, 38, 24, 19, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_460 : IsPractical 460 :=
  isPracticalOf (ds := [230, 115, 92, 46, 23, 20, 10, 5, 4, 2, 1]) (by decide)
private theorem practical_464 : IsPractical 464 :=
  isPracticalOf (ds := [232, 116, 58, 29, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_468 : IsPractical 468 :=
  isPracticalOf (ds := [156, 117, 78, 52, 39, 36, 26, 18, 13, 12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_608 : IsPractical 608 :=
  isPracticalOf (ds := [304, 152, 76, 38, 32, 19, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_612 : IsPractical 612 :=
  isPracticalOf (ds := [204, 153, 102, 68, 51, 36, 34, 18, 17, 12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_616 : IsPractical 616 :=
  isPracticalOf (ds := [308, 154, 88, 77, 56, 44, 28, 22, 14, 11, 8, 7, 4, 2, 1]) (by decide)
private theorem practical_2838 : IsPractical 2838 :=
  isPracticalOf (ds := [1419, 946, 473, 258, 129, 86, 66, 43, 33, 22, 11, 6, 3, 2, 1]) (by decide)
private theorem practical_2886 : IsPractical 2886 :=
  isPracticalOf (ds := [1443, 962, 481, 222, 111, 78, 74, 39, 37, 26, 13, 6, 3, 2, 1]) (by decide)
private theorem practical_2898 : IsPractical 2898 :=
  isPracticalOf (ds := [966, 483, 414, 322, 207, 161, 138, 126, 69, 63, 46, 42, 23, 21, 18, 14, 9, 7, 6, 3, 2, 1]) (by decide)
private theorem practical_2912 : IsPractical 2912 :=
  isPracticalOf (ds := [1456, 728, 416, 364, 224, 208, 182, 112, 104, 91, 56, 52, 32, 28, 26, 16, 14, 13, 8, 7, 4, 2, 1]) (by decide)
private theorem practical_2916 : IsPractical 2916 :=
  isPracticalOf (ds := [972, 729, 486, 324, 243, 162, 108, 81, 54, 36, 27, 18, 12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_2920 : IsPractical 2920 :=
  isPracticalOf (ds := [1460, 730, 584, 365, 292, 146, 73, 40, 20, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem practical_2944 : IsPractical 2944 :=
  isPracticalOf (ds := [1472, 736, 368, 184, 128, 92, 64, 46, 32, 23, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_2960 : IsPractical 2960 :=
  isPracticalOf (ds := [1480, 740, 592, 370, 296, 185, 148, 80, 74, 40, 37, 20, 16, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem practical_2968 : IsPractical 2968 :=
  isPracticalOf (ds := [1484, 742, 424, 371, 212, 106, 56, 53, 28, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem practical_2982 : IsPractical 2982 :=
  isPracticalOf (ds := [1491, 994, 497, 426, 213, 142, 71, 42, 21, 14, 7, 6, 3, 2, 1]) (by decide)
private theorem practical_3008 : IsPractical 3008 :=
  isPracticalOf (ds := [1504, 752, 376, 188, 94, 64, 47, 32, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_3066 : IsPractical 3066 :=
  isPracticalOf (ds := [1533, 1022, 511, 438, 219, 146, 73, 42, 21, 14, 7, 6, 3, 2, 1]) (by decide)
private theorem practical_3078 : IsPractical 3078 :=
  isPracticalOf (ds := [1539, 1026, 513, 342, 171, 162, 114, 81, 57, 54, 38, 27, 19, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem practical_3100 : IsPractical 3100 :=
  isPracticalOf (ds := [1550, 775, 620, 310, 155, 124, 100, 62, 50, 31, 25, 20, 10, 5, 4, 2, 1]) (by decide)
private theorem practical_3102 : IsPractical 3102 :=
  isPracticalOf (ds := [1551, 1034, 517, 282, 141, 94, 66, 47, 33, 22, 11, 6, 3, 2, 1]) (by decide)
private theorem practical_3136 : IsPractical 3136 :=
  isPracticalOf (ds := [1568, 784, 448, 392, 224, 196, 112, 98, 64, 56, 49, 32, 28, 16, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem practical_3186 : IsPractical 3186 :=
  isPracticalOf (ds := [1593, 1062, 531, 354, 177, 118, 59, 54, 27, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem practical_3198 : IsPractical 3198 :=
  isPracticalOf (ds := [1599, 1066, 533, 246, 123, 82, 78, 41, 39, 26, 13, 6, 3, 2, 1]) (by decide)
private theorem practical_3216 : IsPractical 3216 :=
  isPracticalOf (ds := [1072, 804, 536, 402, 268, 201, 134, 67, 48, 24, 16, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem practical_3220 : IsPractical 3220 :=
  isPracticalOf (ds := [805, 644, 460, 322, 230, 161, 140, 115, 92, 70, 46, 35, 28, 23, 20, 14, 10, 7, 5, 4, 2, 1]) (by decide)
private theorem practical_3224 : IsPractical 3224 :=
  isPracticalOf (ds := [1612, 806, 403, 248, 124, 104, 62, 52, 31, 26, 13, 8, 4, 2, 1]) (by decide)
private theorem practical_3234 : IsPractical 3234 :=
  isPracticalOf (ds := [1078, 539, 462, 294, 231, 154, 147, 98, 77, 66, 49, 42, 33, 22, 21, 14, 11, 7, 6, 3, 2, 1]) (by decide)
private theorem practical_3256 : IsPractical 3256 :=
  isPracticalOf (ds := [1628, 814, 407, 296, 148, 88, 74, 44, 37, 22, 11, 8, 4, 2, 1]) (by decide)
private theorem practical_3294 : IsPractical 3294 :=
  isPracticalOf (ds := [1647, 1098, 549, 366, 183, 122, 61, 54, 27, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem practical_3318 : IsPractical 3318 :=
  isPracticalOf (ds := [1659, 1106, 553, 474, 237, 158, 79, 42, 21, 14, 7, 6, 3, 2, 1]) (by decide)
private theorem practical_3320 : IsPractical 3320 :=
  isPracticalOf (ds := [1660, 830, 664, 415, 332, 166, 83, 40, 20, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem practical_3332 : IsPractical 3332 :=
  isPracticalOf (ds := [1666, 833, 476, 238, 196, 119, 98, 68, 49, 34, 28, 17, 14, 7, 4, 2, 1]) (by decide)
private theorem practical_3354 : IsPractical 3354 :=
  isPracticalOf (ds := [1677, 1118, 559, 258, 129, 86, 78, 43, 39, 26, 13, 6, 3, 2, 1]) (by decide)
private theorem practical_3380 : IsPractical 3380 :=
  isPracticalOf (ds := [1690, 845, 676, 338, 260, 169, 130, 65, 52, 26, 20, 13, 10, 5, 4, 2, 1]) (by decide)
private theorem practical_3388 : IsPractical 3388 :=
  isPracticalOf (ds := [1694, 847, 484, 308, 242, 154, 121, 77, 44, 28, 22, 14, 11, 7, 4, 2, 1]) (by decide)

private theorem row_3151 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3151 = p + q :=
  ⟨3119, 32, Or.inl (by norm_num), practical_28, practical_32, practical_36, rfl⟩
private theorem row_3152 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3152 = p + q :=
  ⟨3136, 16, Or.inr practical_3136, practical_12, practical_16, practical_20, rfl⟩
private theorem row_3153 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3153 = p + q :=
  ⟨3137, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3154 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3154 = p + q :=
  ⟨2898, 256, Or.inr practical_2898, practical_252, practical_256, practical_260, rfl⟩
private theorem row_3155 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3155 = p + q :=
  ⟨3119, 36, Or.inl (by norm_num), practical_32, practical_36, practical_40, rfl⟩
private theorem row_3156 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3156 = p + q :=
  ⟨3136, 20, Or.inr practical_3136, practical_16, practical_20, practical_24, rfl⟩
private theorem row_3157 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3157 = p + q :=
  ⟨3137, 20, Or.inl (by norm_num), practical_16, practical_20, practical_24, rfl⟩
private theorem row_3158 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3158 = p + q :=
  ⟨2898, 260, Or.inr practical_2898, practical_256, practical_260, practical_264, rfl⟩
private theorem row_3159 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3159 = p + q :=
  ⟨2963, 196, Or.inl (by norm_num), practical_192, practical_196, practical_200, rfl⟩
private theorem row_3160 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3160 = p + q :=
  ⟨3136, 24, Or.inr practical_3136, practical_20, practical_24, practical_28, rfl⟩
private theorem row_3161 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3161 = p + q :=
  ⟨3137, 24, Or.inl (by norm_num), practical_20, practical_24, practical_28, rfl⟩
private theorem row_3162 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3162 = p + q :=
  ⟨3102, 60, Or.inr practical_3102, practical_56, practical_60, practical_64, rfl⟩
private theorem row_3163 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3163 = p + q :=
  ⟨2963, 200, Or.inl (by norm_num), practical_196, practical_200, practical_204, rfl⟩
private theorem row_3164 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3164 = p + q :=
  ⟨3136, 28, Or.inr practical_3136, practical_24, practical_28, practical_32, rfl⟩
private theorem row_3165 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3165 = p + q :=
  ⟨3137, 28, Or.inl (by norm_num), practical_24, practical_28, practical_32, rfl⟩
private theorem row_3166 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3166 = p + q :=
  ⟨3066, 100, Or.inr practical_3066, practical_96, practical_100, practical_104, rfl⟩
private theorem row_3167 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3167 = p + q :=
  ⟨3067, 100, Or.inl (by norm_num), practical_96, practical_100, practical_104, rfl⟩
private theorem row_3168 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3168 = p + q :=
  ⟨3136, 32, Or.inr practical_3136, practical_28, practical_32, practical_36, rfl⟩
private theorem row_3169 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3169 = p + q :=
  ⟨3137, 32, Or.inl (by norm_num), practical_28, practical_32, practical_36, rfl⟩
private theorem row_3170 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3170 = p + q :=
  ⟨3066, 104, Or.inr practical_3066, practical_100, practical_104, practical_108, rfl⟩
private theorem row_3171 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3171 = p + q :=
  ⟨3163, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3172 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3172 = p + q :=
  ⟨3136, 36, Or.inr practical_3136, practical_32, practical_36, practical_40, rfl⟩
private theorem row_3173 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3173 = p + q :=
  ⟨3137, 36, Or.inl (by norm_num), practical_32, practical_36, practical_40, rfl⟩
private theorem row_3174 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3174 = p + q :=
  ⟨3066, 108, Or.inr practical_3066, practical_104, practical_108, practical_112, rfl⟩
private theorem row_3175 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3175 = p + q :=
  ⟨3167, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3176 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3176 = p + q :=
  ⟨2916, 260, Or.inr practical_2916, practical_256, practical_260, practical_264, rfl⟩
private theorem row_3177 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3177 = p + q :=
  ⟨3169, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3178 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3178 = p + q :=
  ⟨3078, 100, Or.inr practical_3078, practical_96, practical_100, practical_104, rfl⟩
private theorem row_3179 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3179 = p + q :=
  ⟨3167, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3180 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3180 = p + q :=
  ⟨2960, 220, Or.inr practical_2960, practical_216, practical_220, practical_224, rfl⟩
private theorem row_3181 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3181 = p + q :=
  ⟨3169, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3182 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3182 = p + q :=
  ⟨3078, 104, Or.inr practical_3078, practical_100, practical_104, practical_108, rfl⟩
private theorem row_3183 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3183 = p + q :=
  ⟨3167, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3184 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3184 = p + q :=
  ⟨2960, 224, Or.inr practical_2960, practical_220, practical_224, practical_228, rfl⟩
private theorem row_3185 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3185 = p + q :=
  ⟨3169, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3186 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3186 = p + q :=
  ⟨3078, 108, Or.inr practical_3078, practical_104, practical_108, practical_112, rfl⟩
private theorem row_3187 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3187 = p + q :=
  ⟨3167, 20, Or.inl (by norm_num), practical_16, practical_20, practical_24, rfl⟩
private theorem row_3188 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3188 = p + q :=
  ⟨2968, 220, Or.inr practical_2968, practical_216, practical_220, practical_224, rfl⟩
private theorem row_3189 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3189 = p + q :=
  ⟨3181, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3190 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3190 = p + q :=
  ⟨2886, 304, Or.inr practical_2886, practical_300, practical_304, practical_308, rfl⟩
private theorem row_3191 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3191 = p + q :=
  ⟨3167, 24, Or.inl (by norm_num), practical_20, practical_24, practical_28, rfl⟩
private theorem row_3192 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3192 = p + q :=
  ⟨2968, 224, Or.inr practical_2968, practical_220, practical_224, practical_228, rfl⟩
private theorem row_3193 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3193 = p + q :=
  ⟨3181, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3194 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3194 = p + q :=
  ⟨3186, 8, Or.inr practical_3186, practical_4, practical_8, practical_12, rfl⟩
private theorem row_3195 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3195 = p + q :=
  ⟨3187, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3196 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3196 = p + q :=
  ⟨3136, 60, Or.inr practical_3136, practical_56, practical_60, practical_64, rfl⟩
private theorem row_3197 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3197 = p + q :=
  ⟨3181, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3198 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3198 = p + q :=
  ⟨3186, 12, Or.inr practical_3186, practical_8, practical_12, practical_16, rfl⟩
private theorem row_3199 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3199 = p + q :=
  ⟨3191, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3200 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3200 = p + q :=
  ⟨2944, 256, Or.inr practical_2944, practical_252, practical_256, practical_260, rfl⟩
private theorem row_3201 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3201 = p + q :=
  ⟨3181, 20, Or.inl (by norm_num), practical_16, practical_20, practical_24, rfl⟩
private theorem row_3202 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3202 = p + q :=
  ⟨3186, 16, Or.inr practical_3186, practical_12, practical_16, practical_20, rfl⟩
private theorem row_3203 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3203 = p + q :=
  ⟨3191, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3204 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3204 = p + q :=
  ⟨3100, 104, Or.inr practical_3100, practical_100, practical_104, practical_108, rfl⟩
private theorem row_3205 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3205 = p + q :=
  ⟨3181, 24, Or.inl (by norm_num), practical_20, practical_24, practical_28, rfl⟩
private theorem row_3206 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3206 = p + q :=
  ⟨3198, 8, Or.inr practical_3198, practical_4, practical_8, practical_12, rfl⟩
private theorem row_3207 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3207 = p + q :=
  ⟨3191, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3208 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3208 = p + q :=
  ⟨3008, 200, Or.inr practical_3008, practical_196, practical_200, practical_204, rfl⟩
private theorem row_3209 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3209 = p + q :=
  ⟨3181, 28, Or.inl (by norm_num), practical_24, practical_28, practical_32, rfl⟩
private theorem row_3210 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3210 = p + q :=
  ⟨3198, 12, Or.inr practical_3198, practical_8, practical_12, practical_16, rfl⟩
private theorem row_3211 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3211 = p + q :=
  ⟨3203, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3212 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3212 = p + q :=
  ⟨3008, 204, Or.inr practical_3008, practical_200, practical_204, practical_208, rfl⟩
private theorem row_3213 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3213 = p + q :=
  ⟨3181, 32, Or.inl (by norm_num), practical_28, practical_32, practical_36, rfl⟩
private theorem row_3214 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3214 = p + q :=
  ⟨3198, 16, Or.inr practical_3198, practical_12, practical_16, practical_20, rfl⟩
private theorem row_3215 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3215 = p + q :=
  ⟨3203, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3216 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3216 = p + q :=
  ⟨2960, 256, Or.inr practical_2960, practical_252, practical_256, practical_260, rfl⟩
private theorem row_3217 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3217 = p + q :=
  ⟨3209, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3218 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3218 = p + q :=
  ⟨3198, 20, Or.inr practical_3198, practical_16, practical_20, practical_24, rfl⟩
private theorem row_3219 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3219 = p + q :=
  ⟨3203, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3220 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3220 = p + q :=
  ⟨2960, 260, Or.inr practical_2960, practical_256, practical_260, practical_264, rfl⟩
private theorem row_3221 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3221 = p + q :=
  ⟨3209, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3222 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3222 = p + q :=
  ⟨3198, 24, Or.inr practical_3198, practical_20, practical_24, practical_28, rfl⟩
private theorem row_3223 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3223 = p + q :=
  ⟨3203, 20, Or.inl (by norm_num), practical_16, practical_20, practical_24, rfl⟩
private theorem row_3224 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3224 = p + q :=
  ⟨3216, 8, Or.inr practical_3216, practical_4, practical_8, practical_12, rfl⟩
private theorem row_3225 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3225 = p + q :=
  ⟨3217, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3226 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3226 = p + q :=
  ⟨3198, 28, Or.inr practical_3198, practical_24, practical_28, practical_32, rfl⟩
private theorem row_3227 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3227 = p + q :=
  ⟨3203, 24, Or.inl (by norm_num), practical_20, practical_24, practical_28, rfl⟩
private theorem row_3228 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3228 = p + q :=
  ⟨3220, 8, Or.inr practical_3220, practical_4, practical_8, practical_12, rfl⟩
private theorem row_3229 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3229 = p + q :=
  ⟨3221, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3230 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3230 = p + q :=
  ⟨3198, 32, Or.inr practical_3198, practical_28, practical_32, practical_36, rfl⟩
private theorem row_3231 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3231 = p + q :=
  ⟨3203, 28, Or.inl (by norm_num), practical_24, practical_28, practical_32, rfl⟩
private theorem row_3232 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3232 = p + q :=
  ⟨3224, 8, Or.inr practical_3224, practical_4, practical_8, practical_12, rfl⟩
private theorem row_3233 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3233 = p + q :=
  ⟨3221, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3234 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3234 = p + q :=
  ⟨3198, 36, Or.inr practical_3198, practical_32, practical_36, practical_40, rfl⟩
private theorem row_3235 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3235 = p + q :=
  ⟨3203, 32, Or.inl (by norm_num), practical_28, practical_32, practical_36, rfl⟩
private theorem row_3236 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3236 = p + q :=
  ⟨3224, 12, Or.inr practical_3224, practical_8, practical_12, practical_16, rfl⟩
private theorem row_3237 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3237 = p + q :=
  ⟨3229, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3238 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3238 = p + q :=
  ⟨2982, 256, Or.inr practical_2982, practical_252, practical_256, practical_260, rfl⟩
private theorem row_3239 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3239 = p + q :=
  ⟨3203, 36, Or.inl (by norm_num), practical_32, practical_36, practical_40, rfl⟩
private theorem row_3240 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3240 = p + q :=
  ⟨3224, 16, Or.inr practical_3224, practical_12, practical_16, practical_20, rfl⟩
private theorem row_3241 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3241 = p + q :=
  ⟨3229, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3242 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3242 = p + q :=
  ⟨3234, 8, Or.inr practical_3234, practical_4, practical_8, practical_12, rfl⟩
private theorem row_3243 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3243 = p + q :=
  ⟨3023, 220, Or.inl (by norm_num), practical_216, practical_220, practical_224, rfl⟩
private theorem row_3244 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3244 = p + q :=
  ⟨3224, 20, Or.inr practical_3224, practical_16, practical_20, practical_24, rfl⟩
private theorem row_3245 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3245 = p + q :=
  ⟨3229, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3246 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3246 = p + q :=
  ⟨3234, 12, Or.inr practical_3234, practical_8, practical_12, practical_16, rfl⟩
private theorem row_3247 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3247 = p + q :=
  ⟨3187, 60, Or.inl (by norm_num), practical_56, practical_60, practical_64, rfl⟩
private theorem row_3248 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3248 = p + q :=
  ⟨3224, 24, Or.inr practical_3224, practical_20, practical_24, practical_28, rfl⟩
private theorem row_3249 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3249 = p + q :=
  ⟨3229, 20, Or.inl (by norm_num), practical_16, practical_20, practical_24, rfl⟩
private theorem row_3250 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3250 = p + q :=
  ⟨3234, 16, Or.inr practical_3234, practical_12, practical_16, practical_20, rfl⟩
private theorem row_3251 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3251 = p + q :=
  ⟨3191, 60, Or.inl (by norm_num), practical_56, practical_60, practical_64, rfl⟩
private theorem row_3252 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3252 = p + q :=
  ⟨3224, 28, Or.inr practical_3224, practical_24, practical_28, practical_32, rfl⟩
private theorem row_3253 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3253 = p + q :=
  ⟨3229, 24, Or.inl (by norm_num), practical_20, practical_24, practical_28, rfl⟩
private theorem row_3254 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3254 = p + q :=
  ⟨3234, 20, Or.inr practical_3234, practical_16, practical_20, practical_24, rfl⟩
private theorem row_3255 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3255 = p + q :=
  ⟨2999, 256, Or.inl (by norm_num), practical_252, practical_256, practical_260, rfl⟩
private theorem row_3256 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3256 = p + q :=
  ⟨3224, 32, Or.inr practical_3224, practical_28, practical_32, practical_36, rfl⟩
private theorem row_3257 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3257 = p + q :=
  ⟨3229, 28, Or.inl (by norm_num), practical_24, practical_28, practical_32, rfl⟩
private theorem row_3258 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3258 = p + q :=
  ⟨3234, 24, Or.inr practical_3234, practical_20, practical_24, practical_28, rfl⟩
private theorem row_3259 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3259 = p + q :=
  ⟨3251, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3260 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3260 = p + q :=
  ⟨3224, 36, Or.inr practical_3224, practical_32, practical_36, practical_40, rfl⟩
private theorem row_3261 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3261 = p + q :=
  ⟨3253, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3262 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3262 = p + q :=
  ⟨3234, 28, Or.inr practical_3234, practical_24, practical_28, practical_32, rfl⟩
private theorem row_3263 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3263 = p + q :=
  ⟨3251, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3264 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3264 = p + q :=
  ⟨3256, 8, Or.inr practical_3256, practical_4, practical_8, practical_12, rfl⟩
private theorem row_3265 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3265 = p + q :=
  ⟨3257, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3266 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3266 = p + q :=
  ⟨3234, 32, Or.inr practical_3234, practical_28, practical_32, practical_36, rfl⟩
private theorem row_3267 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3267 = p + q :=
  ⟨3259, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3268 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3268 = p + q :=
  ⟨3256, 12, Or.inr practical_3256, practical_8, practical_12, practical_16, rfl⟩
private theorem row_3269 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3269 = p + q :=
  ⟨3257, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3270 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3270 = p + q :=
  ⟨3234, 36, Or.inr practical_3234, practical_32, practical_36, practical_40, rfl⟩
private theorem row_3271 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3271 = p + q :=
  ⟨3259, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3272 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3272 = p + q :=
  ⟨3256, 16, Or.inr practical_3256, practical_12, practical_16, practical_20, rfl⟩
private theorem row_3273 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3273 = p + q :=
  ⟨3257, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3274 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3274 = p + q :=
  ⟨3078, 196, Or.inr practical_3078, practical_192, practical_196, practical_200, rfl⟩
private theorem row_3275 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3275 = p + q :=
  ⟨3259, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3276 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3276 = p + q :=
  ⟨3256, 20, Or.inr practical_3256, practical_16, practical_20, practical_24, rfl⟩
private theorem row_3277 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3277 = p + q :=
  ⟨3257, 20, Or.inl (by norm_num), practical_16, practical_20, practical_24, rfl⟩
private theorem row_3278 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3278 = p + q :=
  ⟨3078, 200, Or.inr practical_3078, practical_196, practical_200, practical_204, rfl⟩
private theorem row_3279 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3279 = p + q :=
  ⟨3271, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3280 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3280 = p + q :=
  ⟨3256, 24, Or.inr practical_3256, practical_20, practical_24, practical_28, rfl⟩
private theorem row_3281 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3281 = p + q :=
  ⟨3257, 24, Or.inl (by norm_num), practical_20, practical_24, practical_28, rfl⟩
private theorem row_3282 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3282 = p + q :=
  ⟨3078, 204, Or.inr practical_3078, practical_200, practical_204, practical_208, rfl⟩
private theorem row_3283 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3283 = p + q :=
  ⟨3271, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3284 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3284 = p + q :=
  ⟨3256, 28, Or.inr practical_3256, practical_24, practical_28, practical_32, rfl⟩
private theorem row_3285 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3285 = p + q :=
  ⟨3257, 28, Or.inl (by norm_num), practical_24, practical_28, practical_32, rfl⟩
private theorem row_3286 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3286 = p + q :=
  ⟨3186, 100, Or.inr practical_3186, practical_96, practical_100, practical_104, rfl⟩
private theorem row_3287 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3287 = p + q :=
  ⟨3271, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3288 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3288 = p + q :=
  ⟨3256, 32, Or.inr practical_3256, practical_28, practical_32, practical_36, rfl⟩
private theorem row_3289 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3289 = p + q :=
  ⟨3257, 32, Or.inl (by norm_num), practical_28, practical_32, practical_36, rfl⟩
private theorem row_3290 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3290 = p + q :=
  ⟨3186, 104, Or.inr practical_3186, practical_100, practical_104, practical_108, rfl⟩
private theorem row_3291 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3291 = p + q :=
  ⟨3271, 20, Or.inl (by norm_num), practical_16, practical_20, practical_24, rfl⟩
private theorem row_3292 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3292 = p + q :=
  ⟨3256, 36, Or.inr practical_3256, practical_32, practical_36, practical_40, rfl⟩
private theorem row_3293 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3293 = p + q :=
  ⟨3257, 36, Or.inl (by norm_num), practical_32, practical_36, practical_40, rfl⟩
private theorem row_3294 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3294 = p + q :=
  ⟨3234, 60, Or.inr practical_3234, practical_56, practical_60, practical_64, rfl⟩
private theorem row_3295 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3295 = p + q :=
  ⟨3271, 24, Or.inl (by norm_num), practical_20, practical_24, practical_28, rfl⟩
private theorem row_3296 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3296 = p + q :=
  ⟨3100, 196, Or.inr practical_3100, practical_192, practical_196, practical_200, rfl⟩
private theorem row_3297 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3297 = p + q :=
  ⟨3041, 256, Or.inl (by norm_num), practical_252, practical_256, practical_260, rfl⟩
private theorem row_3298 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3298 = p + q :=
  ⟨3198, 100, Or.inr practical_3198, practical_96, practical_100, practical_104, rfl⟩
private theorem row_3299 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3299 = p + q :=
  ⟨3271, 28, Or.inl (by norm_num), practical_24, practical_28, practical_32, rfl⟩
private theorem row_3300 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3300 = p + q :=
  ⟨3100, 200, Or.inr practical_3100, practical_196, practical_200, practical_204, rfl⟩
private theorem row_3301 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3301 = p + q :=
  ⟨3041, 260, Or.inl (by norm_num), practical_256, practical_260, practical_264, rfl⟩
private theorem row_3302 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3302 = p + q :=
  ⟨3294, 8, Or.inr practical_3294, practical_4, practical_8, practical_12, rfl⟩
private theorem row_3303 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3303 = p + q :=
  ⟨3271, 32, Or.inl (by norm_num), practical_28, practical_32, practical_36, rfl⟩
private theorem row_3304 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3304 = p + q :=
  ⟨3100, 204, Or.inr practical_3100, practical_200, practical_204, practical_208, rfl⟩
private theorem row_3305 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3305 = p + q :=
  ⟨3109, 196, Or.inl (by norm_num), practical_192, practical_196, practical_200, rfl⟩
private theorem row_3306 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3306 = p + q :=
  ⟨3294, 12, Or.inr practical_3294, practical_8, practical_12, practical_16, rfl⟩
private theorem row_3307 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3307 = p + q :=
  ⟨3299, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3308 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3308 = p + q :=
  ⟨88, 3220, Or.inr practical_88, practical_3216, practical_3220, practical_3224, rfl⟩
private theorem row_3309 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3309 = p + q :=
  ⟨3301, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3310 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3310 = p + q :=
  ⟨3294, 16, Or.inr practical_3294, practical_12, practical_16, practical_20, rfl⟩
private theorem row_3311 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3311 = p + q :=
  ⟨3299, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3312 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3312 = p + q :=
  ⟨3008, 304, Or.inr practical_3008, practical_300, practical_304, practical_308, rfl⟩
private theorem row_3313 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3313 = p + q :=
  ⟨3301, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3314 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3314 = p + q :=
  ⟨3294, 20, Or.inr practical_3294, practical_16, practical_20, practical_24, rfl⟩
private theorem row_3315 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3315 = p + q :=
  ⟨3307, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3316 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3316 = p + q :=
  ⟨3256, 60, Or.inr practical_3256, practical_56, practical_60, practical_64, rfl⟩
private theorem row_3317 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3317 = p + q :=
  ⟨3301, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3318 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3318 = p + q :=
  ⟨3294, 24, Or.inr practical_3294, practical_20, practical_24, practical_28, rfl⟩
private theorem row_3319 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3319 = p + q :=
  ⟨3307, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3320 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3320 = p + q :=
  ⟨3216, 104, Or.inr practical_3216, practical_100, practical_104, practical_108, rfl⟩
private theorem row_3321 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3321 = p + q :=
  ⟨3313, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3322 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3322 = p + q :=
  ⟨3294, 28, Or.inr practical_3294, practical_24, practical_28, practical_32, rfl⟩
private theorem row_3323 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3323 = p + q :=
  ⟨3307, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3324 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3324 = p + q :=
  ⟨3224, 100, Or.inr practical_3224, practical_96, practical_100, practical_104, rfl⟩
private theorem row_3325 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3325 = p + q :=
  ⟨3313, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3326 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3326 = p + q :=
  ⟨3294, 32, Or.inr practical_3294, practical_28, practical_32, practical_36, rfl⟩
private theorem row_3327 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3327 = p + q :=
  ⟨3319, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3328 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3328 = p + q :=
  ⟨3320, 8, Or.inr practical_3320, practical_4, practical_8, practical_12, rfl⟩
private theorem row_3329 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3329 = p + q :=
  ⟨3313, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3330 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3330 = p + q :=
  ⟨3294, 36, Or.inr practical_3294, practical_32, practical_36, practical_40, rfl⟩
private theorem row_3331 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3331 = p + q :=
  ⟨3323, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3332 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3332 = p + q :=
  ⟨3320, 12, Or.inr practical_3320, practical_8, practical_12, practical_16, rfl⟩
private theorem row_3333 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3333 = p + q :=
  ⟨3313, 20, Or.inl (by norm_num), practical_16, practical_20, practical_24, rfl⟩
private theorem row_3334 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3334 = p + q :=
  ⟨3234, 100, Or.inr practical_3234, practical_96, practical_100, practical_104, rfl⟩
private theorem row_3335 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3335 = p + q :=
  ⟨3323, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3336 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3336 = p + q :=
  ⟨3320, 16, Or.inr practical_3320, practical_12, practical_16, practical_20, rfl⟩
private theorem row_3337 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3337 = p + q :=
  ⟨3329, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3338 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3338 = p + q :=
  ⟨3234, 104, Or.inr practical_3234, practical_100, practical_104, practical_108, rfl⟩
private theorem row_3339 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3339 = p + q :=
  ⟨3331, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3340 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3340 = p + q :=
  ⟨3332, 8, Or.inr practical_3332, practical_4, practical_8, practical_12, rfl⟩
private theorem row_3341 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3341 = p + q :=
  ⟨3329, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3342 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3342 = p + q :=
  ⟨3234, 108, Or.inr practical_3234, practical_104, practical_108, practical_112, rfl⟩
private theorem row_3343 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3343 = p + q :=
  ⟨3331, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3344 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3344 = p + q :=
  ⟨3332, 12, Or.inr practical_3332, practical_8, practical_12, practical_16, rfl⟩
private theorem row_3345 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3345 = p + q :=
  ⟨3329, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3346 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3346 = p + q :=
  ⟨2886, 460, Or.inr practical_2886, practical_456, practical_460, practical_464, rfl⟩
private theorem row_3347 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3347 = p + q :=
  ⟨3331, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3348 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3348 = p + q :=
  ⟨3332, 16, Or.inr practical_3332, practical_12, practical_16, practical_20, rfl⟩
private theorem row_3349 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3349 = p + q :=
  ⟨3329, 20, Or.inl (by norm_num), practical_16, practical_20, practical_24, rfl⟩
private theorem row_3350 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3350 = p + q :=
  ⟨2886, 464, Or.inr practical_2886, practical_460, practical_464, practical_468, rfl⟩
private theorem row_3351 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3351 = p + q :=
  ⟨3343, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3352 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3352 = p + q :=
  ⟨3320, 32, Or.inr practical_3320, practical_28, practical_32, practical_36, rfl⟩
private theorem row_3353 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3353 = p + q :=
  ⟨3329, 24, Or.inl (by norm_num), practical_20, practical_24, practical_28, rfl⟩
private theorem row_3354 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3354 = p + q :=
  ⟨3294, 60, Or.inr practical_3294, practical_56, practical_60, practical_64, rfl⟩
private theorem row_3355 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3355 = p + q :=
  ⟨3347, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3356 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3356 = p + q :=
  ⟨3332, 24, Or.inr practical_3332, practical_20, practical_24, practical_28, rfl⟩
private theorem row_3357 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3357 = p + q :=
  ⟨3329, 28, Or.inl (by norm_num), practical_24, practical_28, practical_32, rfl⟩
private theorem row_3358 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3358 = p + q :=
  ⟨3102, 256, Or.inr practical_3102, practical_252, practical_256, practical_260, rfl⟩
private theorem row_3359 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3359 = p + q :=
  ⟨3347, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3360 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3360 = p + q :=
  ⟨3332, 28, Or.inr practical_3332, practical_24, practical_28, practical_32, rfl⟩
private theorem row_3361 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3361 = p + q :=
  ⟨3329, 32, Or.inl (by norm_num), practical_28, practical_32, practical_36, rfl⟩
private theorem row_3362 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3362 = p + q :=
  ⟨3102, 260, Or.inr practical_3102, practical_256, practical_260, practical_264, rfl⟩
private theorem row_3363 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3363 = p + q :=
  ⟨3347, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3364 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3364 = p + q :=
  ⟨3332, 32, Or.inr practical_3332, practical_28, practical_32, practical_36, rfl⟩
private theorem row_3365 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3365 = p + q :=
  ⟨3329, 36, Or.inl (by norm_num), practical_32, practical_36, practical_40, rfl⟩
private theorem row_3366 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3366 = p + q :=
  ⟨3354, 12, Or.inr practical_3354, practical_8, practical_12, practical_16, rfl⟩
private theorem row_3367 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3367 = p + q :=
  ⟨3359, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3368 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3368 = p + q :=
  ⟨3332, 36, Or.inr practical_3332, practical_32, practical_36, practical_40, rfl⟩
private theorem row_3369 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3369 = p + q :=
  ⟨3361, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3370 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3370 = p + q :=
  ⟨3066, 304, Or.inr practical_3066, practical_300, practical_304, practical_308, rfl⟩
private theorem row_3371 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3371 = p + q :=
  ⟨3359, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3372 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3372 = p + q :=
  ⟨2912, 460, Or.inr practical_2912, practical_456, practical_460, practical_464, rfl⟩
private theorem row_3373 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3373 = p + q :=
  ⟨3361, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3374 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3374 = p + q :=
  ⟨3066, 308, Or.inr practical_3066, practical_304, practical_308, practical_312, rfl⟩
private theorem row_3375 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3375 = p + q :=
  ⟨3359, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3376 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3376 = p + q :=
  ⟨2916, 460, Or.inr practical_2916, practical_456, practical_460, practical_464, rfl⟩
private theorem row_3377 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3377 = p + q :=
  ⟨3361, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3378 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3378 = p + q :=
  ⟨3354, 24, Or.inr practical_3354, practical_20, practical_24, practical_28, rfl⟩
private theorem row_3379 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3379 = p + q :=
  ⟨3371, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3380 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3380 = p + q :=
  ⟨3320, 60, Or.inr practical_3320, practical_56, practical_60, practical_64, rfl⟩
private theorem row_3381 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3381 = p + q :=
  ⟨3373, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3382 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3382 = p + q :=
  ⟨3186, 196, Or.inr practical_3186, practical_192, practical_196, practical_200, rfl⟩
private theorem row_3383 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3383 = p + q :=
  ⟨3371, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3384 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3384 = p + q :=
  ⟨2920, 464, Or.inr practical_2920, practical_460, practical_464, practical_468, rfl⟩
private theorem row_3385 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3385 = p + q :=
  ⟨3373, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3386 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3386 = p + q :=
  ⟨3186, 200, Or.inr practical_3186, practical_196, practical_200, practical_204, rfl⟩
private theorem row_3387 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3387 = p + q :=
  ⟨3371, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3388 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3388 = p + q :=
  ⟨3380, 8, Or.inr practical_3380, practical_4, practical_8, practical_12, rfl⟩
private theorem row_3389 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3389 = p + q :=
  ⟨3373, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3390 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3390 = p + q :=
  ⟨3186, 204, Or.inr practical_3186, practical_200, practical_204, practical_208, rfl⟩
private theorem row_3391 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3391 = p + q :=
  ⟨3371, 20, Or.inl (by norm_num), practical_16, practical_20, practical_24, rfl⟩
private theorem row_3392 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3392 = p + q :=
  ⟨3332, 60, Or.inr practical_3332, practical_56, practical_60, practical_64, rfl⟩
private theorem row_3393 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3393 = p + q :=
  ⟨3373, 20, Or.inl (by norm_num), practical_16, practical_20, practical_24, rfl⟩
private theorem row_3394 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3394 = p + q :=
  ⟨3294, 100, Or.inr practical_3294, practical_96, practical_100, practical_104, rfl⟩
private theorem row_3395 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3395 = p + q :=
  ⟨3371, 24, Or.inl (by norm_num), practical_20, practical_24, practical_28, rfl⟩
private theorem row_3396 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3396 = p + q :=
  ⟨3388, 8, Or.inr practical_3388, practical_4, practical_8, practical_12, rfl⟩
private theorem row_3397 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3397 = p + q :=
  ⟨3389, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3398 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3398 = p + q :=
  ⟨3294, 104, Or.inr practical_3294, practical_100, practical_104, practical_108, rfl⟩
private theorem row_3399 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3399 = p + q :=
  ⟨3391, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3400 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3400 = p + q :=
  ⟨3388, 12, Or.inr practical_3388, practical_8, practical_12, practical_16, rfl⟩
private theorem row_3401 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3401 = p + q :=
  ⟨3389, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3402 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3402 = p + q :=
  ⟨3294, 108, Or.inr practical_3294, practical_104, practical_108, practical_112, rfl⟩
private theorem row_3403 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3403 = p + q :=
  ⟨3391, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3404 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3404 = p + q :=
  ⟨3388, 16, Or.inr practical_3388, practical_12, practical_16, practical_20, rfl⟩
private theorem row_3405 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3405 = p + q :=
  ⟨3389, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3406 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3406 = p + q :=
  ⟨3186, 220, Or.inr practical_3186, practical_216, practical_220, practical_224, rfl⟩
private theorem row_3407 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3407 = p + q :=
  ⟨3391, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3408 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3408 = p + q :=
  ⟨3388, 20, Or.inr practical_3388, practical_16, practical_20, practical_24, rfl⟩
private theorem row_3409 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3409 = p + q :=
  ⟨3389, 20, Or.inl (by norm_num), practical_16, practical_20, practical_24, rfl⟩
private theorem row_3410 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3410 = p + q :=
  ⟨3102, 308, Or.inr practical_3102, practical_304, practical_308, practical_312, rfl⟩
private theorem row_3411 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3411 = p + q :=
  ⟨3391, 20, Or.inl (by norm_num), practical_16, practical_20, practical_24, rfl⟩
private theorem row_3412 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3412 = p + q :=
  ⟨3388, 24, Or.inr practical_3388, practical_20, practical_24, practical_28, rfl⟩
private theorem row_3413 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3413 = p + q :=
  ⟨3389, 24, Or.inl (by norm_num), practical_20, practical_24, practical_28, rfl⟩
private theorem row_3414 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3414 = p + q :=
  ⟨3354, 60, Or.inr practical_3354, practical_56, practical_60, practical_64, rfl⟩
private theorem row_3415 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3415 = p + q :=
  ⟨3407, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3416 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3416 = p + q :=
  ⟨3388, 28, Or.inr practical_3388, practical_24, practical_28, practical_32, rfl⟩
private theorem row_3417 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3417 = p + q :=
  ⟨3389, 28, Or.inl (by norm_num), practical_24, practical_28, practical_32, rfl⟩
private theorem row_3418 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3418 = p + q :=
  ⟨3198, 220, Or.inr practical_3198, practical_216, practical_220, practical_224, rfl⟩
private theorem row_3419 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3419 = p + q :=
  ⟨3407, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3420 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3420 = p + q :=
  ⟨3388, 32, Or.inr practical_3388, practical_28, practical_32, practical_36, rfl⟩
private theorem row_3421 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3421 = p + q :=
  ⟨3413, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3422 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3422 = p + q :=
  ⟨3198, 224, Or.inr practical_3198, practical_220, practical_224, practical_228, rfl⟩
private theorem row_3423 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3423 = p + q :=
  ⟨3407, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3424 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3424 = p + q :=
  ⟨3388, 36, Or.inr practical_3388, practical_32, practical_36, practical_40, rfl⟩
private theorem row_3425 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3425 = p + q :=
  ⟨3413, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3426 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3426 = p + q :=
  ⟨3318, 108, Or.inr practical_3318, practical_104, practical_108, practical_112, rfl⟩
private theorem row_3427 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3427 = p + q :=
  ⟨3407, 20, Or.inl (by norm_num), practical_16, practical_20, practical_24, rfl⟩
private theorem row_3428 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3428 = p + q :=
  ⟨3320, 108, Or.inr practical_3320, practical_104, practical_108, practical_112, rfl⟩
private theorem row_3429 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3429 = p + q :=
  ⟨3413, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3430 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3430 = p + q :=
  ⟨3234, 196, Or.inr practical_3234, practical_192, practical_196, practical_200, rfl⟩
private theorem row_3431 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3431 = p + q :=
  ⟨3407, 24, Or.inl (by norm_num), practical_20, practical_24, practical_28, rfl⟩
private theorem row_3432 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3432 = p + q :=
  ⟨3332, 100, Or.inr practical_3332, practical_96, practical_100, practical_104, rfl⟩
private theorem row_3433 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3433 = p + q :=
  ⟨3413, 20, Or.inl (by norm_num), practical_16, practical_20, practical_24, rfl⟩
private theorem row_3434 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3434 = p + q :=
  ⟨3234, 200, Or.inr practical_3234, practical_196, practical_200, practical_204, rfl⟩
private theorem row_3435 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3435 = p + q :=
  ⟨3407, 28, Or.inl (by norm_num), practical_24, practical_28, practical_32, rfl⟩
private theorem row_3436 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3436 = p + q :=
  ⟨3332, 104, Or.inr practical_3332, practical_100, practical_104, practical_108, rfl⟩
private theorem row_3437 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3437 = p + q :=
  ⟨3413, 24, Or.inl (by norm_num), practical_20, practical_24, practical_28, rfl⟩
private theorem row_3438 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3438 = p + q :=
  ⟨3234, 204, Or.inr practical_3234, practical_200, practical_204, practical_208, rfl⟩
private theorem row_3439 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3439 = p + q :=
  ⟨3407, 32, Or.inl (by norm_num), practical_28, practical_32, practical_36, rfl⟩
private theorem row_3440 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3440 = p + q :=
  ⟨3332, 108, Or.inr practical_3332, practical_104, practical_108, practical_112, rfl⟩
private theorem row_3441 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3441 = p + q :=
  ⟨3433, 8, Or.inl (by norm_num), practical_4, practical_8, practical_12, rfl⟩
private theorem row_3442 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3442 = p + q :=
  ⟨3186, 256, Or.inr practical_3186, practical_252, practical_256, practical_260, rfl⟩
private theorem row_3443 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3443 = p + q :=
  ⟨3407, 36, Or.inl (by norm_num), practical_32, practical_36, practical_40, rfl⟩
private theorem row_3444 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3444 = p + q :=
  ⟨3224, 220, Or.inr practical_3224, practical_216, practical_220, practical_224, rfl⟩
private theorem row_3445 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3445 = p + q :=
  ⟨3433, 12, Or.inl (by norm_num), practical_8, practical_12, practical_16, rfl⟩
private theorem row_3446 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3446 = p + q :=
  ⟨3186, 260, Or.inr practical_3186, practical_256, practical_260, practical_264, rfl⟩
private theorem row_3447 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3447 = p + q :=
  ⟨3347, 100, Or.inl (by norm_num), practical_96, practical_100, practical_104, rfl⟩
private theorem row_3448 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3448 = p + q :=
  ⟨3388, 60, Or.inr practical_3388, practical_56, practical_60, practical_64, rfl⟩
private theorem row_3449 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3449 = p + q :=
  ⟨3433, 16, Or.inl (by norm_num), practical_12, practical_16, practical_20, rfl⟩
private theorem row_3450 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3450 = p + q :=
  ⟨2838, 612, Or.inr practical_2838, practical_608, practical_612, practical_616, rfl⟩

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a208246_R1_H2_R1_H2_R1.H1 := by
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
