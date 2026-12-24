import OMAReductions.R_oeis_a208246_R1
import Mathlib

/-
  Every n with 3000 < n ≤ 3150 has n = p+q with p prime and q-4, q, q+4 practical.
  The leftover is every n > 3150.
-/

namespace OMA.R_oeis_a208246_R1_H2_R1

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

private theorem prac_4 : IsPractical 4 := isPracticalOf (ds := [4, 2, 1]) (by decide)
private theorem prac_8 : IsPractical 8 := isPracticalOf (ds := [8, 4, 2, 1]) (by decide)
private theorem prac_12 : IsPractical 12 := isPracticalOf (ds := [6, 4, 3, 2, 1]) (by decide)
private theorem prac_16 : IsPractical 16 := isPracticalOf (ds := [16, 8, 4, 2, 1]) (by decide)
private theorem prac_20 : IsPractical 20 := isPracticalOf (ds := [10, 5, 4, 2, 1]) (by decide)
private theorem prac_24 : IsPractical 24 := isPracticalOf (ds := [8, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_28 : IsPractical 28 := isPracticalOf (ds := [14, 7, 4, 2, 1]) (by decide)
private theorem prac_32 : IsPractical 32 := isPracticalOf (ds := [32, 16, 8, 4, 2, 1]) (by decide)
private theorem prac_36 : IsPractical 36 := isPracticalOf (ds := [12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_40 : IsPractical 40 := isPracticalOf (ds := [20, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem prac_42 : IsPractical 42 := isPracticalOf (ds := [21, 14, 7, 6, 3, 2, 1]) (by decide)
private theorem prac_48 : IsPractical 48 := isPracticalOf (ds := [16, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_54 : IsPractical 54 := isPracticalOf (ds := [27, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem prac_56 : IsPractical 56 := isPracticalOf (ds := [28, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem prac_60 : IsPractical 60 := isPracticalOf (ds := [20, 15, 12, 10, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem prac_64 : IsPractical 64 := isPracticalOf (ds := [64, 32, 16, 8, 4, 2, 1]) (by decide)
private theorem prac_66 : IsPractical 66 := isPracticalOf (ds := [33, 22, 11, 6, 3, 2, 1]) (by decide)
private theorem prac_72 : IsPractical 72 := isPracticalOf (ds := [24, 18, 12, 9, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_78 : IsPractical 78 := isPracticalOf (ds := [39, 26, 13, 6, 3, 2, 1]) (by decide)
private theorem prac_80 : IsPractical 80 := isPracticalOf (ds := [40, 20, 16, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem prac_84 : IsPractical 84 := isPracticalOf (ds := [28, 21, 14, 12, 7, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_88 : IsPractical 88 := isPracticalOf (ds := [44, 22, 11, 8, 4, 2, 1]) (by decide)
private theorem prac_90 : IsPractical 90 := isPracticalOf (ds := [30, 18, 15, 10, 9, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_96 : IsPractical 96 := isPracticalOf (ds := [32, 24, 16, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_100 : IsPractical 100 := isPracticalOf (ds := [50, 25, 20, 10, 5, 4, 2, 1]) (by decide)
private theorem prac_104 : IsPractical 104 := isPracticalOf (ds := [52, 26, 13, 8, 4, 2, 1]) (by decide)
private theorem prac_108 : IsPractical 108 := isPracticalOf (ds := [36, 27, 18, 12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_112 : IsPractical 112 := isPracticalOf (ds := [56, 28, 16, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem prac_120 : IsPractical 120 := isPracticalOf (ds := [30, 24, 20, 15, 12, 10, 8, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem prac_126 : IsPractical 126 := isPracticalOf (ds := [63, 42, 21, 18, 14, 9, 7, 6, 3, 2, 1]) (by decide)
private theorem prac_128 : IsPractical 128 := isPracticalOf (ds := [128, 64, 32, 16, 8, 4, 2, 1]) (by decide)
private theorem prac_132 : IsPractical 132 := isPracticalOf (ds := [44, 33, 22, 12, 11, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_140 : IsPractical 140 := isPracticalOf (ds := [70, 35, 28, 20, 14, 10, 7, 5, 4, 2, 1]) (by decide)
private theorem prac_144 : IsPractical 144 := isPracticalOf (ds := [48, 36, 24, 18, 16, 12, 9, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_150 : IsPractical 150 := isPracticalOf (ds := [75, 50, 30, 25, 15, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_156 : IsPractical 156 := isPracticalOf (ds := [52, 39, 26, 13, 12, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_160 : IsPractical 160 := isPracticalOf (ds := [80, 40, 32, 20, 16, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem prac_162 : IsPractical 162 := isPracticalOf (ds := [81, 54, 27, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem prac_168 : IsPractical 168 := isPracticalOf (ds := [42, 28, 24, 21, 14, 12, 8, 7, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_176 : IsPractical 176 := isPracticalOf (ds := [88, 44, 22, 16, 11, 8, 4, 2, 1]) (by decide)
private theorem prac_180 : IsPractical 180 := isPracticalOf (ds := [45, 36, 30, 20, 18, 15, 12, 10, 9, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem prac_196 : IsPractical 196 := isPracticalOf (ds := [98, 49, 28, 14, 7, 4, 2, 1]) (by decide)
private theorem prac_200 : IsPractical 200 := isPracticalOf (ds := [100, 50, 40, 25, 20, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem prac_220 : IsPractical 220 := isPracticalOf (ds := [110, 55, 44, 22, 20, 11, 10, 5, 4, 2, 1]) (by decide)
private theorem prac_234 : IsPractical 234 := isPracticalOf (ds := [117, 78, 39, 26, 18, 13, 9, 6, 3, 2, 1]) (by decide)
private theorem prac_380 : IsPractical 380 := isPracticalOf (ds := [190, 95, 76, 38, 20, 19, 10, 5, 4, 2, 1]) (by decide)
private theorem prac_450 : IsPractical 450 := isPracticalOf (ds := [150, 90, 75, 50, 45, 30, 25, 18, 15, 10, 9, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_460 : IsPractical 460 := isPracticalOf (ds := [230, 115, 92, 46, 23, 20, 10, 5, 4, 2, 1]) (by decide)
private theorem prac_462 : IsPractical 462 := isPracticalOf (ds := [231, 154, 77, 66, 42, 33, 22, 21, 14, 11, 7, 6, 3, 2, 1]) (by decide)
private theorem prac_476 : IsPractical 476 := isPracticalOf (ds := [238, 119, 68, 34, 28, 17, 14, 7, 4, 2, 1]) (by decide)
private theorem prac_486 : IsPractical 486 := isPracticalOf (ds := [243, 162, 81, 54, 27, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem prac_500 : IsPractical 500 := isPracticalOf (ds := [250, 125, 100, 50, 25, 20, 10, 5, 4, 2, 1]) (by decide)
private theorem prac_510 : IsPractical 510 := isPracticalOf (ds := [170, 102, 85, 51, 34, 30, 17, 15, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_520 : IsPractical 520 := isPracticalOf (ds := [260, 130, 104, 65, 52, 40, 26, 20, 13, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem prac_522 : IsPractical 522 := isPracticalOf (ds := [261, 174, 87, 58, 29, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem prac_528 : IsPractical 528 := isPracticalOf (ds := [176, 132, 88, 66, 48, 44, 33, 24, 22, 16, 12, 11, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_544 : IsPractical 544 := isPracticalOf (ds := [272, 136, 68, 34, 32, 17, 16, 8, 4, 2, 1]) (by decide)
private theorem prac_546 : IsPractical 546 := isPracticalOf (ds := [273, 182, 91, 78, 42, 39, 26, 21, 14, 13, 7, 6, 3, 2, 1]) (by decide)
private theorem prac_558 : IsPractical 558 := isPracticalOf (ds := [279, 186, 93, 62, 31, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem prac_570 : IsPractical 570 := isPracticalOf (ds := [190, 114, 95, 57, 38, 30, 19, 15, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_594 : IsPractical 594 := isPracticalOf (ds := [297, 198, 99, 66, 54, 33, 27, 22, 18, 11, 9, 6, 3, 2, 1]) (by decide)
private theorem prac_726 : IsPractical 726 := isPracticalOf (ds := [363, 242, 121, 66, 33, 22, 11, 6, 3, 2, 1]) (by decide)
private theorem prac_740 : IsPractical 740 := isPracticalOf (ds := [370, 185, 148, 74, 37, 20, 10, 5, 4, 2, 1]) (by decide)
private theorem prac_750 : IsPractical 750 := isPracticalOf (ds := [375, 250, 150, 125, 75, 50, 30, 25, 15, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_1230 : IsPractical 1230 := isPracticalOf (ds := [615, 410, 246, 205, 123, 82, 41, 30, 15, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_1326 : IsPractical 1326 := isPracticalOf (ds := [663, 442, 221, 102, 78, 51, 39, 34, 26, 17, 13, 6, 3, 2, 1]) (by decide)
private theorem prac_1350 : IsPractical 1350 := isPracticalOf (ds := [450, 270, 225, 150, 135, 90, 75, 54, 50, 45, 30, 27, 25, 18, 15, 10, 9, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_1372 : IsPractical 1372 := isPracticalOf (ds := [686, 343, 196, 98, 49, 28, 14, 7, 4, 2, 1]) (by decide)
private theorem prac_1376 : IsPractical 1376 := isPracticalOf (ds := [688, 344, 172, 86, 43, 32, 16, 8, 4, 2, 1]) (by decide)
private theorem prac_1380 : IsPractical 1380 := isPracticalOf (ds := [345, 276, 230, 138, 115, 92, 69, 60, 46, 30, 23, 20, 15, 12, 10, 6, 5, 4, 3, 2, 1]) (by decide)
private theorem prac_1386 : IsPractical 1386 := isPracticalOf (ds := [462, 231, 198, 154, 126, 99, 77, 66, 63, 42, 33, 22, 21, 18, 14, 11, 9, 7, 6, 3, 2, 1]) (by decide)
private theorem prac_1476 : IsPractical 1476 := isPracticalOf (ds := [492, 369, 246, 164, 123, 82, 41, 36, 18, 12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_1480 : IsPractical 1480 := isPracticalOf (ds := [740, 370, 296, 185, 148, 74, 40, 37, 20, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem prac_1484 : IsPractical 1484 := isPracticalOf (ds := [742, 371, 212, 106, 53, 28, 14, 7, 4, 2, 1]) (by decide)
private theorem prac_1650 : IsPractical 1650 := isPracticalOf (ds := [550, 330, 275, 165, 150, 110, 75, 66, 55, 50, 33, 30, 25, 22, 15, 11, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_1692 : IsPractical 1692 := isPracticalOf (ds := [564, 423, 282, 188, 141, 94, 47, 36, 18, 12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_1696 : IsPractical 1696 := isPracticalOf (ds := [848, 424, 212, 106, 53, 32, 16, 8, 4, 2, 1]) (by decide)
private theorem prac_1700 : IsPractical 1700 := isPracticalOf (ds := [850, 425, 340, 170, 100, 85, 68, 50, 34, 25, 20, 17, 10, 5, 4, 2, 1]) (by decide)
private theorem prac_1710 : IsPractical 1710 := isPracticalOf (ds := [570, 342, 285, 190, 171, 114, 95, 90, 57, 45, 38, 30, 19, 18, 15, 10, 9, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_1900 : IsPractical 1900 := isPracticalOf (ds := [950, 475, 380, 190, 100, 95, 76, 50, 38, 25, 20, 19, 10, 5, 4, 2, 1]) (by decide)
private theorem prac_1904 : IsPractical 1904 := isPracticalOf (ds := [952, 476, 272, 238, 136, 119, 112, 68, 56, 34, 28, 17, 16, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem prac_1908 : IsPractical 1908 := isPracticalOf (ds := [636, 477, 318, 212, 159, 106, 53, 36, 18, 12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_2296 : IsPractical 2296 := isPracticalOf (ds := [1148, 574, 328, 287, 164, 82, 56, 41, 28, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem prac_2300 : IsPractical 2300 := isPracticalOf (ds := [1150, 575, 460, 230, 115, 100, 92, 50, 46, 25, 23, 20, 10, 5, 4, 2, 1]) (by decide)
private theorem prac_2304 : IsPractical 2304 := isPracticalOf (ds := [576, 384, 288, 256, 192, 144, 128, 96, 72, 64, 48, 36, 32, 24, 18, 16, 12, 9, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_2544 : IsPractical 2544 := isPracticalOf (ds := [848, 636, 424, 318, 212, 159, 106, 53, 48, 24, 16, 12, 8, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_2548 : IsPractical 2548 := isPracticalOf (ds := [1274, 637, 364, 196, 182, 98, 91, 52, 49, 28, 26, 14, 13, 7, 4, 2, 1]) (by decide)
private theorem prac_2552 : IsPractical 2552 := isPracticalOf (ds := [1276, 638, 319, 232, 116, 88, 58, 44, 29, 22, 11, 8, 4, 2, 1]) (by decide)
private theorem prac_2556 : IsPractical 2556 := isPracticalOf (ds := [852, 639, 426, 284, 213, 142, 71, 36, 18, 12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_2560 : IsPractical 2560 := isPracticalOf (ds := [1280, 640, 512, 320, 256, 160, 128, 80, 64, 40, 32, 20, 16, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem prac_2624 : IsPractical 2624 := isPracticalOf (ds := [1312, 656, 328, 164, 82, 64, 41, 32, 16, 8, 4, 2, 1]) (by decide)
private theorem prac_2628 : IsPractical 2628 := isPracticalOf (ds := [876, 657, 438, 292, 219, 146, 73, 36, 18, 12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_2632 : IsPractical 2632 := isPracticalOf (ds := [1316, 658, 376, 329, 188, 94, 56, 47, 28, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem prac_2912 : IsPractical 2912 := isPracticalOf (ds := [1456, 728, 416, 364, 224, 208, 182, 112, 104, 91, 56, 52, 32, 28, 26, 16, 14, 13, 8, 7, 4, 2, 1]) (by decide)
private theorem prac_2916 : IsPractical 2916 := isPracticalOf (ds := [972, 729, 486, 324, 243, 162, 108, 81, 54, 36, 27, 18, 12, 9, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_2920 : IsPractical 2920 := isPracticalOf (ds := [1460, 730, 584, 365, 292, 146, 73, 40, 20, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem prac_2960 : IsPractical 2960 := isPracticalOf (ds := [1480, 740, 592, 370, 296, 185, 148, 80, 74, 40, 37, 20, 16, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem prac_2964 : IsPractical 2964 := isPracticalOf (ds := [988, 741, 494, 247, 228, 156, 114, 78, 76, 57, 52, 39, 38, 26, 19, 13, 12, 6, 4, 3, 2, 1]) (by decide)
private theorem prac_2968 : IsPractical 2968 := isPracticalOf (ds := [1484, 742, 424, 371, 212, 106, 56, 53, 28, 14, 8, 7, 4, 2, 1]) (by decide)

private theorem exists_3001 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3001 = p + q :=
  ⟨2969, 32, Or.inl (by norm_num), prac_28, prac_32, prac_36, by norm_num⟩
private theorem exists_3002 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3002 = p + q :=
  ⟨450, 2552, Or.inr prac_450, prac_2548, prac_2552, prac_2556, by norm_num⟩
private theorem exists_3003 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3003 = p + q :=
  ⟨2971, 32, Or.inl (by norm_num), prac_28, prac_32, prac_36, by norm_num⟩
private theorem exists_3004 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3004 = p + q :=
  ⟨40, 2964, Or.inr prac_40, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3005 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3005 = p + q :=
  ⟨2969, 36, Or.inl (by norm_num), prac_32, prac_36, prac_40, by norm_num⟩
private theorem exists_3006 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3006 = p + q :=
  ⟨42, 2964, Or.inr prac_42, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3007 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3007 = p + q :=
  ⟨2999, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3008 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3008 = p + q :=
  ⟨380, 2628, Or.inr prac_380, prac_2624, prac_2628, prac_2632, by norm_num⟩
private theorem exists_3009 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3009 = p + q :=
  ⟨3001, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3010 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3010 = p + q :=
  ⟨462, 2548, Or.inr prac_462, prac_2544, prac_2548, prac_2552, by norm_num⟩
private theorem exists_3011 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3011 = p + q :=
  ⟨2999, 12, Or.inl (by norm_num), prac_8, prac_12, prac_16, by norm_num⟩
private theorem exists_3012 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3012 = p + q :=
  ⟨48, 2964, Or.inr prac_48, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3013 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3013 = p + q :=
  ⟨3001, 12, Or.inl (by norm_num), prac_8, prac_12, prac_16, by norm_num⟩
private theorem exists_3014 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3014 = p + q :=
  ⟨462, 2552, Or.inr prac_462, prac_2548, prac_2552, prac_2556, by norm_num⟩
private theorem exists_3015 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3015 = p + q :=
  ⟨2999, 16, Or.inl (by norm_num), prac_12, prac_16, prac_20, by norm_num⟩
private theorem exists_3016 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3016 = p + q :=
  ⟨100, 2916, Or.inr prac_100, prac_2912, prac_2916, prac_2920, by norm_num⟩
private theorem exists_3017 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3017 = p + q :=
  ⟨3001, 16, Or.inl (by norm_num), prac_12, prac_16, prac_20, by norm_num⟩
private theorem exists_3018 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3018 = p + q :=
  ⟨54, 2964, Or.inr prac_54, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3019 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3019 = p + q :=
  ⟨3011, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3020 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3020 = p + q :=
  ⟨56, 2964, Or.inr prac_56, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3021 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3021 = p + q :=
  ⟨3001, 20, Or.inl (by norm_num), prac_16, prac_20, prac_24, by norm_num⟩
private theorem exists_3022 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3022 = p + q :=
  ⟨1326, 1696, Or.inr prac_1326, prac_1692, prac_1696, prac_1700, by norm_num⟩
private theorem exists_3023 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3023 = p + q :=
  ⟨3011, 12, Or.inl (by norm_num), prac_8, prac_12, prac_16, by norm_num⟩
private theorem exists_3024 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3024 = p + q :=
  ⟨60, 2964, Or.inr prac_60, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3025 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3025 = p + q :=
  ⟨3001, 24, Or.inl (by norm_num), prac_20, prac_24, prac_28, by norm_num⟩
private theorem exists_3026 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3026 = p + q :=
  ⟨726, 2300, Or.inr prac_726, prac_2296, prac_2300, prac_2304, by norm_num⟩
private theorem exists_3027 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3027 = p + q :=
  ⟨3019, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3028 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3028 = p + q :=
  ⟨64, 2964, Or.inr prac_64, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3029 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3029 = p + q :=
  ⟨3001, 28, Or.inl (by norm_num), prac_24, prac_28, prac_32, by norm_num⟩
private theorem exists_3030 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3030 = p + q :=
  ⟨66, 2964, Or.inr prac_66, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3031 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3031 = p + q :=
  ⟨3023, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3032 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3032 = p + q :=
  ⟨476, 2556, Or.inr prac_476, prac_2552, prac_2556, prac_2560, by norm_num⟩
private theorem exists_3033 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3033 = p + q :=
  ⟨3001, 32, Or.inl (by norm_num), prac_28, prac_32, prac_36, by norm_num⟩
private theorem exists_3034 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3034 = p + q :=
  ⟨486, 2548, Or.inr prac_486, prac_2544, prac_2548, prac_2552, by norm_num⟩
private theorem exists_3035 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3035 = p + q :=
  ⟨3023, 12, Or.inl (by norm_num), prac_8, prac_12, prac_16, by norm_num⟩
private theorem exists_3036 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3036 = p + q :=
  ⟨72, 2964, Or.inr prac_72, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3037 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3037 = p + q :=
  ⟨3001, 36, Or.inl (by norm_num), prac_32, prac_36, prac_40, by norm_num⟩
private theorem exists_3038 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3038 = p + q :=
  ⟨486, 2552, Or.inr prac_486, prac_2548, prac_2552, prac_2556, by norm_num⟩
private theorem exists_3039 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3039 = p + q :=
  ⟨3023, 16, Or.inl (by norm_num), prac_12, prac_16, prac_20, by norm_num⟩
private theorem exists_3040 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3040 = p + q :=
  ⟨740, 2300, Or.inr prac_740, prac_2296, prac_2300, prac_2304, by norm_num⟩
private theorem exists_3041 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3041 = p + q :=
  ⟨2957, 84, Or.inl (by norm_num), prac_80, prac_84, prac_88, by norm_num⟩
private theorem exists_3042 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3042 = p + q :=
  ⟨78, 2964, Or.inr prac_78, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3043 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3043 = p + q :=
  ⟨3023, 20, Or.inl (by norm_num), prac_16, prac_20, prac_24, by norm_num⟩
private theorem exists_3044 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3044 = p + q :=
  ⟨80, 2964, Or.inr prac_80, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3045 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3045 = p + q :=
  ⟨3037, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3046 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3046 = p + q :=
  ⟨1350, 1696, Or.inr prac_1350, prac_1692, prac_1696, prac_1700, by norm_num⟩
private theorem exists_3047 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3047 = p + q :=
  ⟨3023, 24, Or.inl (by norm_num), prac_20, prac_24, prac_28, by norm_num⟩
private theorem exists_3048 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3048 = p + q :=
  ⟨84, 2964, Or.inr prac_84, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3049 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3049 = p + q :=
  ⟨3041, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3050 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3050 = p + q :=
  ⟨750, 2300, Or.inr prac_750, prac_2296, prac_2300, prac_2304, by norm_num⟩
private theorem exists_3051 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3051 = p + q :=
  ⟨3023, 28, Or.inl (by norm_num), prac_24, prac_28, prac_32, by norm_num⟩
private theorem exists_3052 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3052 = p + q :=
  ⟨88, 2964, Or.inr prac_88, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3053 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3053 = p + q :=
  ⟨3041, 12, Or.inl (by norm_num), prac_8, prac_12, prac_16, by norm_num⟩
private theorem exists_3054 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3054 = p + q :=
  ⟨90, 2964, Or.inr prac_90, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3055 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3055 = p + q :=
  ⟨3023, 32, Or.inl (by norm_num), prac_28, prac_32, prac_36, by norm_num⟩
private theorem exists_3056 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3056 = p + q :=
  ⟨140, 2916, Or.inr prac_140, prac_2912, prac_2916, prac_2920, by norm_num⟩
private theorem exists_3057 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3057 = p + q :=
  ⟨3049, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3058 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3058 = p + q :=
  ⟨510, 2548, Or.inr prac_510, prac_2544, prac_2548, prac_2552, by norm_num⟩
private theorem exists_3059 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3059 = p + q :=
  ⟨3023, 36, Or.inl (by norm_num), prac_32, prac_36, prac_40, by norm_num⟩
private theorem exists_3060 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3060 = p + q :=
  ⟨96, 2964, Or.inr prac_96, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3061 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3061 = p + q :=
  ⟨3049, 12, Or.inl (by norm_num), prac_8, prac_12, prac_16, by norm_num⟩
private theorem exists_3062 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3062 = p + q :=
  ⟨510, 2552, Or.inr prac_510, prac_2548, prac_2552, prac_2556, by norm_num⟩
private theorem exists_3063 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3063 = p + q :=
  ⟨2963, 100, Or.inl (by norm_num), prac_96, prac_100, prac_104, by norm_num⟩
private theorem exists_3064 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3064 = p + q :=
  ⟨100, 2964, Or.inr prac_100, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3065 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3065 = p + q :=
  ⟨3049, 16, Or.inl (by norm_num), prac_12, prac_16, prac_20, by norm_num⟩
private theorem exists_3066 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3066 = p + q :=
  ⟨150, 2916, Or.inr prac_150, prac_2912, prac_2916, prac_2920, by norm_num⟩
private theorem exists_3067 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3067 = p + q :=
  ⟨2963, 104, Or.inl (by norm_num), prac_100, prac_104, prac_108, by norm_num⟩
private theorem exists_3068 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3068 = p + q :=
  ⟨104, 2964, Or.inr prac_104, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3069 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3069 = p + q :=
  ⟨3061, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3070 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3070 = p + q :=
  ⟨522, 2548, Or.inr prac_522, prac_2544, prac_2548, prac_2552, by norm_num⟩
private theorem exists_3071 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3071 = p + q :=
  ⟨3011, 60, Or.inl (by norm_num), prac_56, prac_60, prac_64, by norm_num⟩
private theorem exists_3072 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3072 = p + q :=
  ⟨108, 2964, Or.inr prac_108, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3073 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3073 = p + q :=
  ⟨3061, 12, Or.inl (by norm_num), prac_8, prac_12, prac_16, by norm_num⟩
private theorem exists_3074 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3074 = p + q :=
  ⟨522, 2552, Or.inr prac_522, prac_2548, prac_2552, prac_2556, by norm_num⟩
private theorem exists_3075 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3075 = p + q :=
  ⟨3067, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3076 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3076 = p + q :=
  ⟨112, 2964, Or.inr prac_112, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3077 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3077 = p + q :=
  ⟨3061, 16, Or.inl (by norm_num), prac_12, prac_16, prac_20, by norm_num⟩
private theorem exists_3078 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3078 = p + q :=
  ⟨162, 2916, Or.inr prac_162, prac_2912, prac_2916, prac_2920, by norm_num⟩
private theorem exists_3079 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3079 = p + q :=
  ⟨3067, 12, Or.inl (by norm_num), prac_8, prac_12, prac_16, by norm_num⟩
private theorem exists_3080 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3080 = p + q :=
  ⟨528, 2552, Or.inr prac_528, prac_2548, prac_2552, prac_2556, by norm_num⟩
private theorem exists_3081 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3081 = p + q :=
  ⟨3061, 20, Or.inl (by norm_num), prac_16, prac_20, prac_24, by norm_num⟩
private theorem exists_3082 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3082 = p + q :=
  ⟨1386, 1696, Or.inr prac_1386, prac_1692, prac_1696, prac_1700, by norm_num⟩
private theorem exists_3083 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3083 = p + q :=
  ⟨3067, 16, Or.inl (by norm_num), prac_12, prac_16, prac_20, by norm_num⟩
private theorem exists_3084 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3084 = p + q :=
  ⟨120, 2964, Or.inr prac_120, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3085 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3085 = p + q :=
  ⟨3061, 24, Or.inl (by norm_num), prac_20, prac_24, prac_28, by norm_num⟩
private theorem exists_3086 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3086 = p + q :=
  ⟨1710, 1376, Or.inr prac_1710, prac_1372, prac_1376, prac_1380, by norm_num⟩
private theorem exists_3087 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3087 = p + q :=
  ⟨3079, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3088 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3088 = p + q :=
  ⟨460, 2628, Or.inr prac_460, prac_2624, prac_2628, prac_2632, by norm_num⟩
private theorem exists_3089 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3089 = p + q :=
  ⟨3061, 28, Or.inl (by norm_num), prac_24, prac_28, prac_32, by norm_num⟩
private theorem exists_3090 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3090 = p + q :=
  ⟨126, 2964, Or.inr prac_126, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3091 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3091 = p + q :=
  ⟨3083, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3092 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3092 = p + q :=
  ⟨128, 2964, Or.inr prac_128, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3093 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3093 = p + q :=
  ⟨3061, 32, Or.inl (by norm_num), prac_28, prac_32, prac_36, by norm_num⟩
private theorem exists_3094 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3094 = p + q :=
  ⟨546, 2548, Or.inr prac_546, prac_2544, prac_2548, prac_2552, by norm_num⟩
private theorem exists_3095 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3095 = p + q :=
  ⟨3083, 12, Or.inl (by norm_num), prac_8, prac_12, prac_16, by norm_num⟩
private theorem exists_3096 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3096 = p + q :=
  ⟨132, 2964, Or.inr prac_132, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3097 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3097 = p + q :=
  ⟨3089, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3098 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3098 = p + q :=
  ⟨546, 2552, Or.inr prac_546, prac_2548, prac_2552, prac_2556, by norm_num⟩
private theorem exists_3099 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3099 = p + q :=
  ⟨3083, 16, Or.inl (by norm_num), prac_12, prac_16, prac_20, by norm_num⟩
private theorem exists_3100 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3100 = p + q :=
  ⟨544, 2556, Or.inr prac_544, prac_2552, prac_2556, prac_2560, by norm_num⟩
private theorem exists_3101 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3101 = p + q :=
  ⟨3089, 12, Or.inl (by norm_num), prac_8, prac_12, prac_16, by norm_num⟩
private theorem exists_3102 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3102 = p + q :=
  ⟨546, 2556, Or.inr prac_546, prac_2552, prac_2556, prac_2560, by norm_num⟩
private theorem exists_3103 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3103 = p + q :=
  ⟨3083, 20, Or.inl (by norm_num), prac_16, prac_20, prac_24, by norm_num⟩
private theorem exists_3104 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3104 = p + q :=
  ⟨140, 2964, Or.inr prac_140, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3105 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3105 = p + q :=
  ⟨3089, 16, Or.inl (by norm_num), prac_12, prac_16, prac_20, by norm_num⟩
private theorem exists_3106 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3106 = p + q :=
  ⟨558, 2548, Or.inr prac_558, prac_2544, prac_2548, prac_2552, by norm_num⟩
private theorem exists_3107 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3107 = p + q :=
  ⟨3083, 24, Or.inl (by norm_num), prac_20, prac_24, prac_28, by norm_num⟩
private theorem exists_3108 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3108 = p + q :=
  ⟨144, 2964, Or.inr prac_144, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3109 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3109 = p + q :=
  ⟨3089, 20, Or.inl (by norm_num), prac_16, prac_20, prac_24, by norm_num⟩
private theorem exists_3110 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3110 = p + q :=
  ⟨558, 2552, Or.inr prac_558, prac_2548, prac_2552, prac_2556, by norm_num⟩
private theorem exists_3111 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3111 = p + q :=
  ⟨3083, 28, Or.inl (by norm_num), prac_24, prac_28, prac_32, by norm_num⟩
private theorem exists_3112 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3112 = p + q :=
  ⟨196, 2916, Or.inr prac_196, prac_2912, prac_2916, prac_2920, by norm_num⟩
private theorem exists_3113 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3113 = p + q :=
  ⟨3089, 24, Or.inl (by norm_num), prac_20, prac_24, prac_28, by norm_num⟩
private theorem exists_3114 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3114 = p + q :=
  ⟨150, 2964, Or.inr prac_150, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3115 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3115 = p + q :=
  ⟨3083, 32, Or.inl (by norm_num), prac_28, prac_32, prac_36, by norm_num⟩
private theorem exists_3116 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3116 = p + q :=
  ⟨200, 2916, Or.inr prac_200, prac_2912, prac_2916, prac_2920, by norm_num⟩
private theorem exists_3117 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3117 = p + q :=
  ⟨3109, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3118 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3118 = p + q :=
  ⟨570, 2548, Or.inr prac_570, prac_2544, prac_2548, prac_2552, by norm_num⟩
private theorem exists_3119 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3119 = p + q :=
  ⟨3083, 36, Or.inl (by norm_num), prac_32, prac_36, prac_40, by norm_num⟩
private theorem exists_3120 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3120 = p + q :=
  ⟨156, 2964, Or.inr prac_156, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3121 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3121 = p + q :=
  ⟨3109, 12, Or.inl (by norm_num), prac_8, prac_12, prac_16, by norm_num⟩
private theorem exists_3122 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3122 = p + q :=
  ⟨570, 2552, Or.inr prac_570, prac_2548, prac_2552, prac_2556, by norm_num⟩
private theorem exists_3123 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3123 = p + q :=
  ⟨3023, 100, Or.inl (by norm_num), prac_96, prac_100, prac_104, by norm_num⟩
private theorem exists_3124 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3124 = p + q :=
  ⟨160, 2964, Or.inr prac_160, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3125 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3125 = p + q :=
  ⟨3109, 16, Or.inl (by norm_num), prac_12, prac_16, prac_20, by norm_num⟩
private theorem exists_3126 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3126 = p + q :=
  ⟨162, 2964, Or.inr prac_162, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3127 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3127 = p + q :=
  ⟨3119, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3128 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3128 = p + q :=
  ⟨500, 2628, Or.inr prac_500, prac_2624, prac_2628, prac_2632, by norm_num⟩
private theorem exists_3129 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3129 = p + q :=
  ⟨3121, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3130 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3130 = p + q :=
  ⟨1650, 1480, Or.inr prac_1650, prac_1476, prac_1480, prac_1484, by norm_num⟩
private theorem exists_3131 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3131 = p + q :=
  ⟨3119, 12, Or.inl (by norm_num), prac_8, prac_12, prac_16, by norm_num⟩
private theorem exists_3132 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3132 = p + q :=
  ⟨168, 2964, Or.inr prac_168, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3133 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3133 = p + q :=
  ⟨3121, 12, Or.inl (by norm_num), prac_8, prac_12, prac_16, by norm_num⟩
private theorem exists_3134 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3134 = p + q :=
  ⟨1230, 1904, Or.inr prac_1230, prac_1900, prac_1904, prac_1908, by norm_num⟩
private theorem exists_3135 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3135 = p + q :=
  ⟨3119, 16, Or.inl (by norm_num), prac_12, prac_16, prac_20, by norm_num⟩
private theorem exists_3136 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3136 = p + q :=
  ⟨220, 2916, Or.inr prac_220, prac_2912, prac_2916, prac_2920, by norm_num⟩
private theorem exists_3137 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3137 = p + q :=
  ⟨3121, 16, Or.inl (by norm_num), prac_12, prac_16, prac_20, by norm_num⟩
private theorem exists_3138 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3138 = p + q :=
  ⟨510, 2628, Or.inr prac_510, prac_2624, prac_2628, prac_2632, by norm_num⟩
private theorem exists_3139 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3139 = p + q :=
  ⟨3119, 20, Or.inl (by norm_num), prac_16, prac_20, prac_24, by norm_num⟩
private theorem exists_3140 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3140 = p + q :=
  ⟨176, 2964, Or.inr prac_176, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3141 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3141 = p + q :=
  ⟨3121, 20, Or.inl (by norm_num), prac_16, prac_20, prac_24, by norm_num⟩
private theorem exists_3142 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3142 = p + q :=
  ⟨594, 2548, Or.inr prac_594, prac_2544, prac_2548, prac_2552, by norm_num⟩
private theorem exists_3143 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3143 = p + q :=
  ⟨3119, 24, Or.inl (by norm_num), prac_20, prac_24, prac_28, by norm_num⟩
private theorem exists_3144 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3144 = p + q :=
  ⟨180, 2964, Or.inr prac_180, prac_2960, prac_2964, prac_2968, by norm_num⟩
private theorem exists_3145 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3145 = p + q :=
  ⟨3137, 8, Or.inl (by norm_num), prac_4, prac_8, prac_12, by norm_num⟩
private theorem exists_3146 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3146 = p + q :=
  ⟨594, 2552, Or.inr prac_594, prac_2548, prac_2552, prac_2556, by norm_num⟩
private theorem exists_3147 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3147 = p + q :=
  ⟨3119, 28, Or.inl (by norm_num), prac_24, prac_28, prac_32, by norm_num⟩
private theorem exists_3148 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3148 = p + q :=
  ⟨520, 2628, Or.inr prac_520, prac_2624, prac_2628, prac_2632, by norm_num⟩
private theorem exists_3149 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3149 = p + q :=
  ⟨3137, 12, Or.inl (by norm_num), prac_8, prac_12, prac_16, by norm_num⟩
private theorem exists_3150 : ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ 3150 = p + q :=
  ⟨234, 2916, Or.inr prac_234, prac_2912, prac_2916, prac_2920, by norm_num⟩
private theorem exists_block_3001_3020 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) :
    ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ n = p + q := by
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
    ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ n = p + q := by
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
    ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ n = p + q := by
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
    ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ n = p + q := by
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
    ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ n = p + q := by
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
    ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ n = p + q := by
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
    ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ n = p + q := by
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
    ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ n = p + q := by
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
    ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ n = p + q := by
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
  ∀ n : ℕ, 3000 < n → n ≤ 3150 → ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ n = p + q

def H2 : Prop :=
  ∀ n : ℕ, 3150 < n → ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ n = p + q

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a208246_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 3150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a208246_R1_H2_R1
