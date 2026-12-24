import OMAReductions.R_oeis_a208243_R1
import Mathlib

/-
  Every n with 3000 < n ≤ 3150 has 2n-1 = p+q with p prime and q, q+2 practical.
  The leftover is every n > 3150.
-/

namespace OMA.R_oeis_a208243_R1_H2_R1

open OMA.S_oeis_a208243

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

private theorem prac_2 : IsPractical 2 := isPracticalOf (ds := [2, 1]) (by decide)
private theorem prac_4 : IsPractical 4 := isPracticalOf (ds := [4, 2, 1]) (by decide)
private theorem prac_6 : IsPractical 6 := isPracticalOf (ds := [3, 2, 1]) (by decide)
private theorem prac_8 : IsPractical 8 := isPracticalOf (ds := [8, 4, 2, 1]) (by decide)
private theorem prac_16 : IsPractical 16 := isPracticalOf (ds := [16, 8, 4, 2, 1]) (by decide)
private theorem prac_18 : IsPractical 18 := isPracticalOf (ds := [9, 6, 3, 2, 1]) (by decide)
private theorem prac_20 : IsPractical 20 := isPracticalOf (ds := [10, 5, 4, 2, 1]) (by decide)
private theorem prac_28 : IsPractical 28 := isPracticalOf (ds := [14, 7, 4, 2, 1]) (by decide)
private theorem prac_30 : IsPractical 30 := isPracticalOf (ds := [15, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_32 : IsPractical 32 := isPracticalOf (ds := [32, 16, 8, 4, 2, 1]) (by decide)
private theorem prac_40 : IsPractical 40 := isPracticalOf (ds := [20, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem prac_42 : IsPractical 42 := isPracticalOf (ds := [21, 14, 7, 6, 3, 2, 1]) (by decide)
private theorem prac_54 : IsPractical 54 := isPracticalOf (ds := [27, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem prac_56 : IsPractical 56 := isPracticalOf (ds := [28, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem prac_64 : IsPractical 64 := isPracticalOf (ds := [64, 32, 16, 8, 4, 2, 1]) (by decide)
private theorem prac_66 : IsPractical 66 := isPracticalOf (ds := [33, 22, 11, 6, 3, 2, 1]) (by decide)
private theorem prac_78 : IsPractical 78 := isPracticalOf (ds := [39, 26, 13, 6, 3, 2, 1]) (by decide)
private theorem prac_80 : IsPractical 80 := isPracticalOf (ds := [40, 20, 16, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem prac_88 : IsPractical 88 := isPracticalOf (ds := [44, 22, 11, 8, 4, 2, 1]) (by decide)
private theorem prac_90 : IsPractical 90 := isPracticalOf (ds := [30, 18, 15, 10, 9, 6, 5, 3, 2, 1]) (by decide)
private theorem prac_198 : IsPractical 198 := isPracticalOf (ds := [99, 66, 33, 22, 18, 11, 9, 6, 3, 2, 1]) (by decide)
private theorem prac_200 : IsPractical 200 := isPracticalOf (ds := [100, 50, 40, 25, 20, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem prac_208 : IsPractical 208 := isPracticalOf (ds := [104, 52, 26, 16, 13, 8, 4, 2, 1]) (by decide)
private theorem prac_210 : IsPractical 210 := isPracticalOf (ds := [70, 42, 35, 30, 21, 15, 14, 10, 7, 6, 5, 3, 2, 1]) (by decide)

private theorem exists_3001 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3001 - 1 = p + q :=
  ⟨5923, 78, by norm_num, prac_78, prac_80, by norm_num⟩
private theorem exists_3002 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3002 - 1 = p + q :=
  ⟨5987, 16, by norm_num, prac_16, prac_18, by norm_num⟩
private theorem exists_3003 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3003 - 1 = p + q :=
  ⟨5987, 18, by norm_num, prac_18, prac_20, by norm_num⟩
private theorem exists_3004 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3004 - 1 = p + q :=
  ⟨5953, 54, by norm_num, prac_54, prac_56, by norm_num⟩
private theorem exists_3005 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3005 - 1 = p + q :=
  ⟨6007, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3006 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3006 - 1 = p + q :=
  ⟨6007, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3007 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3007 - 1 = p + q :=
  ⟨6011, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3008 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3008 - 1 = p + q :=
  ⟨6011, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3009 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3009 - 1 = p + q :=
  ⟨6011, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3010 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3010 - 1 = p + q :=
  ⟨5821, 198, by norm_num, prac_198, prac_200, by norm_num⟩
private theorem exists_3011 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3011 - 1 = p + q :=
  ⟨5981, 40, by norm_num, prac_40, prac_42, by norm_num⟩
private theorem exists_3012 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3012 - 1 = p + q :=
  ⟨6007, 16, by norm_num, prac_16, prac_18, by norm_num⟩
private theorem exists_3013 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3013 - 1 = p + q :=
  ⟨6007, 18, by norm_num, prac_18, prac_20, by norm_num⟩
private theorem exists_3014 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3014 - 1 = p + q :=
  ⟨6011, 16, by norm_num, prac_16, prac_18, by norm_num⟩
private theorem exists_3015 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3015 - 1 = p + q :=
  ⟨6011, 18, by norm_num, prac_18, prac_20, by norm_num⟩
private theorem exists_3016 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3016 - 1 = p + q :=
  ⟨6029, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3017 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3017 - 1 = p + q :=
  ⟨6029, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3018 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3018 - 1 = p + q :=
  ⟨6029, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3019 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3019 - 1 = p + q :=
  ⟨6007, 30, by norm_num, prac_30, prac_32, by norm_num⟩
private theorem exists_3020 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3020 - 1 = p + q :=
  ⟨6037, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3021 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3021 - 1 = p + q :=
  ⟨6037, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3022 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3022 - 1 = p + q :=
  ⟨6037, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3023 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3023 - 1 = p + q :=
  ⟨6043, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3024 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3024 - 1 = p + q :=
  ⟨6043, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3025 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3025 - 1 = p + q :=
  ⟨6047, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3026 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3026 - 1 = p + q :=
  ⟨6047, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3027 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3027 - 1 = p + q :=
  ⟨6047, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3028 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3028 - 1 = p + q :=
  ⟨6053, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3029 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3029 - 1 = p + q :=
  ⟨6053, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3030 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3030 - 1 = p + q :=
  ⟨6053, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3031 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3031 - 1 = p + q :=
  ⟨6043, 18, by norm_num, prac_18, prac_20, by norm_num⟩
private theorem exists_3032 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3032 - 1 = p + q :=
  ⟨6047, 16, by norm_num, prac_16, prac_18, by norm_num⟩
private theorem exists_3033 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3033 - 1 = p + q :=
  ⟨6047, 18, by norm_num, prac_18, prac_20, by norm_num⟩
private theorem exists_3034 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3034 - 1 = p + q :=
  ⟨6037, 30, by norm_num, prac_30, prac_32, by norm_num⟩
private theorem exists_3035 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3035 - 1 = p + q :=
  ⟨6067, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3036 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3036 - 1 = p + q :=
  ⟨6067, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3037 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3037 - 1 = p + q :=
  ⟨6067, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3038 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3038 - 1 = p + q :=
  ⟨6073, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3039 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3039 - 1 = p + q :=
  ⟨6073, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3040 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3040 - 1 = p + q :=
  ⟨6073, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3041 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3041 - 1 = p + q :=
  ⟨6079, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3042 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3042 - 1 = p + q :=
  ⟨6079, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3043 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3043 - 1 = p + q :=
  ⟨6079, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3044 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3044 - 1 = p + q :=
  ⟨6047, 40, by norm_num, prac_40, prac_42, by norm_num⟩
private theorem exists_3045 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3045 - 1 = p + q :=
  ⟨6073, 16, by norm_num, prac_16, prac_18, by norm_num⟩
private theorem exists_3046 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3046 - 1 = p + q :=
  ⟨6089, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3047 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3047 - 1 = p + q :=
  ⟨6091, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3048 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3048 - 1 = p + q :=
  ⟨6091, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3049 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3049 - 1 = p + q :=
  ⟨6091, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3050 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3050 - 1 = p + q :=
  ⟨6011, 88, by norm_num, prac_88, prac_90, by norm_num⟩
private theorem exists_3051 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3051 - 1 = p + q :=
  ⟨6073, 28, by norm_num, prac_28, prac_30, by norm_num⟩
private theorem exists_3052 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3052 - 1 = p + q :=
  ⟨6101, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3053 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3053 - 1 = p + q :=
  ⟨6101, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3054 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3054 - 1 = p + q :=
  ⟨6101, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3055 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3055 - 1 = p + q :=
  ⟨6091, 18, by norm_num, prac_18, prac_20, by norm_num⟩
private theorem exists_3056 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3056 - 1 = p + q :=
  ⟨6047, 64, by norm_num, prac_64, prac_66, by norm_num⟩
private theorem exists_3057 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3057 - 1 = p + q :=
  ⟨6073, 40, by norm_num, prac_40, prac_42, by norm_num⟩
private theorem exists_3058 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3058 - 1 = p + q :=
  ⟨6113, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3059 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3059 - 1 = p + q :=
  ⟨6113, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3060 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3060 - 1 = p + q :=
  ⟨6113, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3061 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3061 - 1 = p + q :=
  ⟨6091, 30, by norm_num, prac_30, prac_32, by norm_num⟩
private theorem exists_3062 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3062 - 1 = p + q :=
  ⟨6121, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3063 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3063 - 1 = p + q :=
  ⟨6121, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3064 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3064 - 1 = p + q :=
  ⟨6121, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3065 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3065 - 1 = p + q :=
  ⟨6113, 16, by norm_num, prac_16, prac_18, by norm_num⟩
private theorem exists_3066 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3066 - 1 = p + q :=
  ⟨6113, 18, by norm_num, prac_18, prac_20, by norm_num⟩
private theorem exists_3067 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3067 - 1 = p + q :=
  ⟨6131, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3068 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3068 - 1 = p + q :=
  ⟨6133, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3069 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3069 - 1 = p + q :=
  ⟨6133, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3070 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3070 - 1 = p + q :=
  ⟨6133, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3071 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3071 - 1 = p + q :=
  ⟨6113, 28, by norm_num, prac_28, prac_30, by norm_num⟩
private theorem exists_3072 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3072 - 1 = p + q :=
  ⟨6113, 30, by norm_num, prac_30, prac_32, by norm_num⟩
private theorem exists_3073 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3073 - 1 = p + q :=
  ⟨6143, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3074 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3074 - 1 = p + q :=
  ⟨6143, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3075 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3075 - 1 = p + q :=
  ⟨6143, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3076 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3076 - 1 = p + q :=
  ⟨6133, 18, by norm_num, prac_18, prac_20, by norm_num⟩
private theorem exists_3077 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3077 - 1 = p + q :=
  ⟨6151, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3078 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3078 - 1 = p + q :=
  ⟨6151, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3079 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3079 - 1 = p + q :=
  ⟨6151, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3080 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3080 - 1 = p + q :=
  ⟨6143, 16, by norm_num, prac_16, prac_18, by norm_num⟩
private theorem exists_3081 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3081 - 1 = p + q :=
  ⟨6143, 18, by norm_num, prac_18, prac_20, by norm_num⟩
private theorem exists_3082 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3082 - 1 = p + q :=
  ⟨6133, 30, by norm_num, prac_30, prac_32, by norm_num⟩
private theorem exists_3083 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3083 - 1 = p + q :=
  ⟨6163, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3084 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3084 - 1 = p + q :=
  ⟨6163, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3085 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3085 - 1 = p + q :=
  ⟨6163, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3086 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3086 - 1 = p + q :=
  ⟨6143, 28, by norm_num, prac_28, prac_30, by norm_num⟩
private theorem exists_3087 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3087 - 1 = p + q :=
  ⟨6143, 30, by norm_num, prac_30, prac_32, by norm_num⟩
private theorem exists_3088 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3088 - 1 = p + q :=
  ⟨6173, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3089 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3089 - 1 = p + q :=
  ⟨6173, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3090 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3090 - 1 = p + q :=
  ⟨6173, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3091 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3091 - 1 = p + q :=
  ⟨6163, 18, by norm_num, prac_18, prac_20, by norm_num⟩
private theorem exists_3092 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3092 - 1 = p + q :=
  ⟨6143, 40, by norm_num, prac_40, prac_42, by norm_num⟩
private theorem exists_3093 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3093 - 1 = p + q :=
  ⟨6131, 54, by norm_num, prac_54, prac_56, by norm_num⟩
private theorem exists_3094 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3094 - 1 = p + q :=
  ⟨6133, 54, by norm_num, prac_54, prac_56, by norm_num⟩
private theorem exists_3095 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3095 - 1 = p + q :=
  ⟨6173, 16, by norm_num, prac_16, prac_18, by norm_num⟩
private theorem exists_3096 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3096 - 1 = p + q :=
  ⟨6173, 18, by norm_num, prac_18, prac_20, by norm_num⟩
private theorem exists_3097 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3097 - 1 = p + q :=
  ⟨6163, 30, by norm_num, prac_30, prac_32, by norm_num⟩
private theorem exists_3098 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3098 - 1 = p + q :=
  ⟨6131, 64, by norm_num, prac_64, prac_66, by norm_num⟩
private theorem exists_3099 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3099 - 1 = p + q :=
  ⟨6143, 54, by norm_num, prac_54, prac_56, by norm_num⟩
private theorem exists_3100 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3100 - 1 = p + q :=
  ⟨6197, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3101 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3101 - 1 = p + q :=
  ⟨6199, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3102 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3102 - 1 = p + q :=
  ⟨6199, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3103 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3103 - 1 = p + q :=
  ⟨6203, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3104 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3104 - 1 = p + q :=
  ⟨6203, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3105 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3105 - 1 = p + q :=
  ⟨6203, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3106 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3106 - 1 = p + q :=
  ⟨6133, 78, by norm_num, prac_78, prac_80, by norm_num⟩
private theorem exists_3107 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3107 - 1 = p + q :=
  ⟨6211, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3108 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3108 - 1 = p + q :=
  ⟨6211, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3109 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3109 - 1 = p + q :=
  ⟨6211, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3110 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3110 - 1 = p + q :=
  ⟨6217, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3111 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3111 - 1 = p + q :=
  ⟨6217, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3112 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3112 - 1 = p + q :=
  ⟨6221, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3113 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3113 - 1 = p + q :=
  ⟨6221, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3114 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3114 - 1 = p + q :=
  ⟨6221, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3115 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3115 - 1 = p + q :=
  ⟨6211, 18, by norm_num, prac_18, prac_20, by norm_num⟩
private theorem exists_3116 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3116 - 1 = p + q :=
  ⟨6229, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3117 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3117 - 1 = p + q :=
  ⟨6229, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3118 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3118 - 1 = p + q :=
  ⟨6229, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3119 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3119 - 1 = p + q :=
  ⟨6221, 16, by norm_num, prac_16, prac_18, by norm_num⟩
private theorem exists_3120 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3120 - 1 = p + q :=
  ⟨6221, 18, by norm_num, prac_18, prac_20, by norm_num⟩
private theorem exists_3121 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3121 - 1 = p + q :=
  ⟨6211, 30, by norm_num, prac_30, prac_32, by norm_num⟩
private theorem exists_3122 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3122 - 1 = p + q :=
  ⟨6203, 40, by norm_num, prac_40, prac_42, by norm_num⟩
private theorem exists_3123 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3123 - 1 = p + q :=
  ⟨6229, 16, by norm_num, prac_16, prac_18, by norm_num⟩
private theorem exists_3124 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3124 - 1 = p + q :=
  ⟨6229, 18, by norm_num, prac_18, prac_20, by norm_num⟩
private theorem exists_3125 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3125 - 1 = p + q :=
  ⟨6247, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3126 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3126 - 1 = p + q :=
  ⟨6247, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3127 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3127 - 1 = p + q :=
  ⟨6247, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3128 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3128 - 1 = p + q :=
  ⟨6047, 208, by norm_num, prac_208, prac_210, by norm_num⟩
private theorem exists_3129 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3129 - 1 = p + q :=
  ⟨6229, 28, by norm_num, prac_28, prac_30, by norm_num⟩
private theorem exists_3130 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3130 - 1 = p + q :=
  ⟨6257, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3131 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3131 - 1 = p + q :=
  ⟨6257, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3132 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3132 - 1 = p + q :=
  ⟨6257, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3133 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3133 - 1 = p + q :=
  ⟨6263, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3134 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3134 - 1 = p + q :=
  ⟨6263, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3135 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3135 - 1 = p + q :=
  ⟨6263, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3136 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3136 - 1 = p + q :=
  ⟨6269, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3137 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3137 - 1 = p + q :=
  ⟨6271, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3138 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3138 - 1 = p + q :=
  ⟨6271, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3139 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3139 - 1 = p + q :=
  ⟨6271, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3140 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3140 - 1 = p + q :=
  ⟨6277, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3141 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3141 - 1 = p + q :=
  ⟨6277, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3142 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3142 - 1 = p + q :=
  ⟨6277, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3143 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3143 - 1 = p + q :=
  ⟨6269, 16, by norm_num, prac_16, prac_18, by norm_num⟩
private theorem exists_3144 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3144 - 1 = p + q :=
  ⟨6271, 16, by norm_num, prac_16, prac_18, by norm_num⟩
private theorem exists_3145 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3145 - 1 = p + q :=
  ⟨6287, 2, by norm_num, prac_2, prac_4, by norm_num⟩
private theorem exists_3146 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3146 - 1 = p + q :=
  ⟨6287, 4, by norm_num, prac_4, prac_6, by norm_num⟩
private theorem exists_3147 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3147 - 1 = p + q :=
  ⟨6287, 6, by norm_num, prac_6, prac_8, by norm_num⟩
private theorem exists_3148 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3148 - 1 = p + q :=
  ⟨6277, 18, by norm_num, prac_18, prac_20, by norm_num⟩
private theorem exists_3149 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3149 - 1 = p + q :=
  ⟨6269, 28, by norm_num, prac_28, prac_30, by norm_num⟩
private theorem exists_3150 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3150 - 1 = p + q :=
  ⟨6271, 28, by norm_num, prac_28, prac_30, by norm_num⟩
private theorem exists_block_3001_3020 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) :
    ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q := by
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
    ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q := by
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
    ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q := by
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
    ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q := by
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
    ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q := by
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
    ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q := by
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
    ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q := by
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
    ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q := by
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
    ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q := by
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
  ∀ n : ℕ, 3000 < n → n ≤ 3150 → ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q

def H2 : Prop :=
  ∀ n : ℕ, 3150 < n → ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a208243_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 3150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a208243_R1_H2_R1
