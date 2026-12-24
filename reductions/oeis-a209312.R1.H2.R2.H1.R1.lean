import OMAReductions.R_oeis_a209312_R1_H2_R2
import Mathlib

/-! Threshold split for H1 of oeis-a209312.R1.H2.R2 at n = 3300 (150 odd cases in [3001, 3300]). -/

namespace OMA.R_oeis_a209312_R1_H2_R2_H1_R1

open OMA.S_oeis_a209312

private def covCheck : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, acc => decide (d ≤ acc + 1) && covCheck ds (acc + d)

private lemma covCheck_aux : ∀ (l : List ℕ) (S : Finset ℕ) (acc : ℕ),
    l.Nodup → (∀ x ∈ l, x ∉ S) →
    (∀ k ≤ acc, ∃ s : Finset ℕ, s ⊆ S ∧ ∑ d ∈ s, d = k) →
    covCheck l acc = true →
    ∀ k ≤ acc + l.sum, ∃ s : Finset ℕ, s ⊆ S ∪ l.toFinset ∧ ∑ d ∈ s, d = k
  | [], S, acc, _, _, hS, _, k, hk => by
    simp only [List.sum_nil, add_zero, List.toFinset_nil, Finset.union_empty] at hk ⊢
    exact hS k hk
  | d :: ds, S, acc, hnd, hdisj, hS, hcov, k, hk => by
    simp only [covCheck, Bool.and_eq_true, decide_eq_true_eq] at hcov
    have hnd' : ds.Nodup := (List.nodup_cons.mp hnd).2
    have hd_not_ds : d ∉ ds := (List.nodup_cons.mp hnd).1
    have hd_not_S : d ∉ S := hdisj d List.mem_cons_self
    have hdisj' : ∀ x ∈ ds, x ∉ insert d S := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmemS
      · exact hd_not_ds hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hmemS
    have hS' : ∀ j ≤ acc + d, ∃ s : Finset ℕ, s ⊆ insert d S ∧ ∑ x ∈ s, x = j := by
      intro j hj
      by_cases hja : j ≤ acc
      · obtain ⟨s, hs, hsum⟩ := hS j hja
        exact ⟨s, hs.trans (Finset.subset_insert d S), hsum⟩
      · have hjd : j - d ≤ acc := by omega
        obtain ⟨s, hs, hsum⟩ := hS (j - d) hjd
        have hds : d ∉ s := fun h => hd_not_S (hs h)
        refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
        rw [Finset.sum_insert hds, hsum]; omega
    have hk' : k ≤ (acc + d) + ds.sum := by simp only [List.sum_cons] at hk; omega
    obtain ⟨s, hs, hsum⟩ := covCheck_aux ds (insert d S) (acc + d) hnd' hdisj' hS' hcov.2 k hk'
    refine ⟨s, hs.trans ?_, hsum⟩
    intro x hx
    simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hx ⊢
    tauto

private lemma practical_of_list {m : ℕ} (l : List ℕ) (hm : 0 < m) (hnd : l.Nodup)
    (hsub : l.toFinset ⊆ m.divisors) (hsum : ∑ d ∈ m.divisors, d ≤ l.sum)
    (hcov : covCheck l 0 = true) : Practical m := by
  refine ⟨hm, fun k hk => ?_⟩
  have h0 : ∀ j ≤ 0, ∃ s : Finset ℕ, s ⊆ ∅ ∧ ∑ d ∈ s, d = j := by
    intro j hj; exact ⟨∅, Finset.Subset.refl _, by simp; omega⟩
  obtain ⟨s, hs, hs_eq⟩ := covCheck_aux l ∅ 0 hnd (fun _ _ => by simp) h0 hcov k (by omega)
  simp only [Finset.empty_union] at hs
  exact ⟨s, hs.trans hsub, hs_eq⟩

private lemma prac_2 : Practical 2 :=
  practical_of_list [1, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_4 : Practical 4 :=
  practical_of_list [1, 2, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_6 : Practical 6 :=
  practical_of_list [1, 2, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_8 : Practical 8 :=
  practical_of_list [1, 2, 4, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_12 : Practical 12 :=
  practical_of_list [1, 2, 3, 4, 6, 12] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_16 : Practical 16 :=
  practical_of_list [1, 2, 4, 8, 16] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_18 : Practical 18 :=
  practical_of_list [1, 2, 3, 6, 9, 18] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_20 : Practical 20 :=
  practical_of_list [1, 2, 4, 5, 10, 20] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_24 : Practical 24 :=
  practical_of_list [1, 2, 3, 4, 6, 8, 12, 24] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_28 : Practical 28 :=
  practical_of_list [1, 2, 4, 7, 14, 28] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_30 : Practical 30 :=
  practical_of_list [1, 2, 3, 5, 6, 10, 15, 30] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_32 : Practical 32 :=
  practical_of_list [1, 2, 4, 8, 16, 32] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_36 : Practical 36 :=
  practical_of_list [1, 2, 3, 4, 6, 9, 12, 18, 36] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_40 : Practical 40 :=
  practical_of_list [1, 2, 4, 5, 8, 10, 20, 40] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_42 : Practical 42 :=
  practical_of_list [1, 2, 3, 6, 7, 14, 21, 42] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_48 : Practical 48 :=
  practical_of_list [1, 2, 3, 4, 6, 8, 12, 16, 24, 48] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_54 : Practical 54 :=
  practical_of_list [1, 2, 3, 6, 9, 18, 27, 54] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_56 : Practical 56 :=
  practical_of_list [1, 2, 4, 7, 8, 14, 28, 56] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_60 : Practical 60 :=
  practical_of_list [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_64 : Practical 64 :=
  practical_of_list [1, 2, 4, 8, 16, 32, 64] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_66 : Practical 66 :=
  practical_of_list [1, 2, 3, 6, 11, 22, 33, 66] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_72 : Practical 72 :=
  practical_of_list [1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 36, 72] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_78 : Practical 78 :=
  practical_of_list [1, 2, 3, 6, 13, 26, 39, 78] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_80 : Practical 80 :=
  practical_of_list [1, 2, 4, 5, 8, 10, 16, 20, 40, 80] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_84 : Practical 84 :=
  practical_of_list [1, 2, 3, 4, 6, 7, 12, 14, 21, 28, 42, 84] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_88 : Practical 88 :=
  practical_of_list [1, 2, 4, 8, 11, 22, 44, 88] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_90 : Practical 90 :=
  practical_of_list [1, 2, 3, 5, 6, 9, 10, 15, 18, 30, 45, 90] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_96 : Practical 96 :=
  practical_of_list [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 96] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_100 : Practical 100 :=
  practical_of_list [1, 2, 4, 5, 10, 20, 25, 50, 100] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_108 : Practical 108 :=
  practical_of_list [1, 2, 3, 4, 6, 9, 12, 18, 27, 36, 54, 108] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_120 : Practical 120 :=
  practical_of_list [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_132 : Practical 132 :=
  practical_of_list [1, 2, 3, 4, 6, 11, 12, 22, 33, 44, 66, 132] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_140 : Practical 140 :=
  practical_of_list [1, 2, 4, 5, 7, 10, 14, 20, 28, 35, 70, 140] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_160 : Practical 160 :=
  practical_of_list [1, 2, 4, 5, 8, 10, 16, 20, 32, 40, 80, 160] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_176 : Practical 176 :=
  practical_of_list [1, 2, 4, 8, 11, 16, 22, 44, 88, 176] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_180 : Practical 180 :=
  practical_of_list [1, 2, 3, 4, 5, 6, 9, 10, 12, 15, 18, 20, 30, 36, 45, 60, 90, 180] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_210 : Practical 210 :=
  practical_of_list [1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_256 : Practical 256 :=
  practical_of_list [1, 2, 4, 8, 16, 32, 64, 128, 256] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_320 : Practical 320 :=
  practical_of_list [1, 2, 4, 5, 8, 10, 16, 20, 32, 40, 64, 80, 160, 320] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma prac_340 : Practical 340 :=
  practical_of_list [1, 2, 4, 5, 10, 17, 20, 34, 68, 85, 170, 340] (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem case_3001 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3001 ∧ (3001 - p).Prime ∧ (3001 + p).Prime :=
  ⟨48, prac_48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3003 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3003 ∧ (3003 - p).Prime ∧ (3003 + p).Prime :=
  ⟨64, prac_64, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3005 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3005 ∧ (3005 - p).Prime ∧ (3005 + p).Prime :=
  ⟨6, prac_6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3007 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3007 ∧ (3007 - p).Prime ∧ (3007 + p).Prime :=
  ⟨54, prac_54, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3009 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3009 ∧ (3009 - p).Prime ∧ (3009 + p).Prime :=
  ⟨40, prac_40, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3011 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3011 ∧ (3011 - p).Prime ∧ (3011 + p).Prime :=
  ⟨12, prac_12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3013 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3013 ∧ (3013 - p).Prime ∧ (3013 + p).Prime :=
  ⟨96, prac_96, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3015 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3015 ∧ (3015 - p).Prime ∧ (3015 + p).Prime :=
  ⟨4, prac_4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3017 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3017 ∧ (3017 - p).Prime ∧ (3017 + p).Prime :=
  ⟨6, prac_6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3019 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3019 ∧ (3019 - p).Prime ∧ (3019 + p).Prime :=
  ⟨18, prac_18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3021 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3021 ∧ (3021 - p).Prime ∧ (3021 + p).Prime :=
  ⟨2, prac_2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3023 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3023 ∧ (3023 - p).Prime ∧ (3023 + p).Prime :=
  ⟨60, prac_60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3025 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3025 ∧ (3025 - p).Prime ∧ (3025 + p).Prime :=
  ⟨24, prac_24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3027 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3027 ∧ (3027 - p).Prime ∧ (3027 + p).Prime :=
  ⟨56, prac_56, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3029 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3029 ∧ (3029 - p).Prime ∧ (3029 + p).Prime :=
  ⟨60, prac_60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3031 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3031 ∧ (3031 - p).Prime ∧ (3031 + p).Prime :=
  ⟨30, prac_30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3033 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3033 ∧ (3033 - p).Prime ∧ (3033 + p).Prime :=
  ⟨176, prac_176, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3035 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3035 ∧ (3035 - p).Prime ∧ (3035 + p).Prime :=
  ⟨132, prac_132, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3037 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3037 ∧ (3037 - p).Prime ∧ (3037 + p).Prime :=
  ⟨84, prac_84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3039 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3039 ∧ (3039 - p).Prime ∧ (3039 + p).Prime :=
  ⟨2, prac_2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3041 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3041 ∧ (3041 - p).Prime ∧ (3041 + p).Prime :=
  ⟨42, prac_42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3043 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3043 ∧ (3043 - p).Prime ∧ (3043 + p).Prime :=
  ⟨6, prac_6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3045 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3045 ∧ (3045 - p).Prime ∧ (3045 + p).Prime :=
  ⟨4, prac_4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3047 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3047 ∧ (3047 - p).Prime ∧ (3047 + p).Prime :=
  ⟨36, prac_36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3049 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3049 ∧ (3049 - p).Prime ∧ (3049 + p).Prime :=
  ⟨12, prac_12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3051 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3051 ∧ (3051 - p).Prime ∧ (3051 + p).Prime :=
  ⟨28, prac_28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3053 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3053 ∧ (3053 - p).Prime ∧ (3053 + p).Prime :=
  ⟨30, prac_30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3055 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3055 ∧ (3055 - p).Prime ∧ (3055 + p).Prime :=
  ⟨6, prac_6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3057 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3057 ∧ (3057 - p).Prime ∧ (3057 + p).Prime :=
  ⟨160, prac_160, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3059 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3059 ∧ (3059 - p).Prime ∧ (3059 + p).Prime :=
  ⟨60, prac_60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3061 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3061 ∧ (3061 - p).Prime ∧ (3061 + p).Prime :=
  ⟨60, prac_60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3063 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3063 ∧ (3063 - p).Prime ∧ (3063 + p).Prime :=
  ⟨100, prac_100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3065 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3065 ∧ (3065 - p).Prime ∧ (3065 + p).Prime :=
  ⟨24, prac_24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3067 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3067 ∧ (3067 - p).Prime ∧ (3067 + p).Prime :=
  ⟨96, prac_96, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3069 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3069 ∧ (3069 - p).Prime ∧ (3069 + p).Prime :=
  ⟨20, prac_20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3071 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3071 ∧ (3071 - p).Prime ∧ (3071 + p).Prime :=
  ⟨48, prac_48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3073 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3073 ∧ (3073 - p).Prime ∧ (3073 + p).Prime :=
  ⟨6, prac_6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3075 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3075 ∧ (3075 - p).Prime ∧ (3075 + p).Prime :=
  ⟨8, prac_8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3077 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3077 ∧ (3077 - p).Prime ∧ (3077 + p).Prime :=
  ⟨180, prac_180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3079 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3079 ∧ (3079 - p).Prime ∧ (3079 + p).Prime :=
  ⟨30, prac_30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3081 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3081 ∧ (3081 - p).Prime ∧ (3081 + p).Prime :=
  ⟨2, prac_2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3083 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3083 ∧ (3083 - p).Prime ∧ (3083 + p).Prime :=
  ⟨84, prac_84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3085 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3085 ∧ (3085 - p).Prime ∧ (3085 + p).Prime :=
  ⟨24, prac_24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3087 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3087 ∧ (3087 - p).Prime ∧ (3087 + p).Prime :=
  ⟨320, prac_320, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3089 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3089 ∧ (3089 - p).Prime ∧ (3089 + p).Prime :=
  ⟨48, prac_48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3091 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3091 ∧ (3091 - p).Prime ∧ (3091 + p).Prime :=
  ⟨30, prac_30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3093 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3093 ∧ (3093 - p).Prime ∧ (3093 + p).Prime :=
  ⟨340, prac_340, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3095 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3095 ∧ (3095 - p).Prime ∧ (3095 + p).Prime :=
  ⟨72, prac_72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3097 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3097 ∧ (3097 - p).Prime ∧ (3097 + p).Prime :=
  ⟨210, prac_210, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3099 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3099 ∧ (3099 - p).Prime ∧ (3099 + p).Prime :=
  ⟨20, prac_20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3101 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3101 ∧ (3101 - p).Prime ∧ (3101 + p).Prime :=
  ⟨18, prac_18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3103 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3103 ∧ (3103 - p).Prime ∧ (3103 + p).Prime :=
  ⟨66, prac_66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3105 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3105 ∧ (3105 - p).Prime ∧ (3105 + p).Prime :=
  ⟨16, prac_16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3107 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3107 ∧ (3107 - p).Prime ∧ (3107 + p).Prime :=
  ⟨84, prac_84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3109 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3109 ∧ (3109 - p).Prime ∧ (3109 + p).Prime :=
  ⟨60, prac_60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3111 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3111 ∧ (3111 - p).Prime ∧ (3111 + p).Prime :=
  ⟨140, prac_140, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3113 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3113 ∧ (3113 - p).Prime ∧ (3113 + p).Prime :=
  ⟨24, prac_24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3115 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3115 ∧ (3115 - p).Prime ∧ (3115 + p).Prime :=
  ⟨6, prac_6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3117 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3117 ∧ (3117 - p).Prime ∧ (3117 + p).Prime :=
  ⟨256, prac_256, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3119 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3119 ∧ (3119 - p).Prime ∧ (3119 + p).Prime :=
  ⟨180, prac_180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3121 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3121 ∧ (3121 - p).Prime ∧ (3121 + p).Prime :=
  ⟨42, prac_42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3123 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3123 ∧ (3123 - p).Prime ∧ (3123 + p).Prime :=
  ⟨40, prac_40, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3125 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3125 ∧ (3125 - p).Prime ∧ (3125 + p).Prime :=
  ⟨42, prac_42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3127 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3127 ∧ (3127 - p).Prime ∧ (3127 + p).Prime :=
  ⟨60, prac_60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3129 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3129 ∧ (3129 - p).Prime ∧ (3129 + p).Prime :=
  ⟨8, prac_8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3131 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3131 ∧ (3131 - p).Prime ∧ (3131 + p).Prime :=
  ⟨90, prac_90, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3133 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3133 ∧ (3133 - p).Prime ∧ (3133 + p).Prime :=
  ⟨54, prac_54, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3135 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3135 ∧ (3135 - p).Prime ∧ (3135 + p).Prime :=
  ⟨56, prac_56, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3137 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3137 ∧ (3137 - p).Prime ∧ (3137 + p).Prime :=
  ⟨54, prac_54, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3139 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3139 ∧ (3139 - p).Prime ∧ (3139 + p).Prime :=
  ⟨30, prac_30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3141 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3141 ∧ (3141 - p).Prime ∧ (3141 + p).Prime :=
  ⟨80, prac_80, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3143 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3143 ∧ (3143 - p).Prime ∧ (3143 + p).Prime :=
  ⟨24, prac_24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3145 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3145 ∧ (3145 - p).Prime ∧ (3145 + p).Prime :=
  ⟨24, prac_24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3147 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3147 ∧ (3147 - p).Prime ∧ (3147 + p).Prime :=
  ⟨176, prac_176, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3149 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3149 ∧ (3149 - p).Prime ∧ (3149 + p).Prime :=
  ⟨60, prac_60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3151 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3151 ∧ (3151 - p).Prime ∧ (3151 + p).Prime :=
  ⟨30, prac_30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3153 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3153 ∧ (3153 - p).Prime ∧ (3153 + p).Prime :=
  ⟨16, prac_16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3155 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3155 ∧ (3155 - p).Prime ∧ (3155 + p).Prime :=
  ⟨36, prac_36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3157 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3157 ∧ (3157 - p).Prime ∧ (3157 + p).Prime :=
  ⟨96, prac_96, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3159 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3159 ∧ (3159 - p).Prime ∧ (3159 + p).Prime :=
  ⟨140, prac_140, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3161 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3161 ∧ (3161 - p).Prime ∧ (3161 + p).Prime :=
  ⟨42, prac_42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3163 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3163 ∧ (3163 - p).Prime ∧ (3163 + p).Prime :=
  ⟨54, prac_54, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3165 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3165 ∧ (3165 - p).Prime ∧ (3165 + p).Prime :=
  ⟨2, prac_2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3167 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3167 ∧ (3167 - p).Prime ∧ (3167 + p).Prime :=
  ⟨84, prac_84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3169 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3169 ∧ (3169 - p).Prime ∧ (3169 + p).Prime :=
  ⟨48, prac_48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3171 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3171 ∧ (3171 - p).Prime ∧ (3171 + p).Prime :=
  ⟨88, prac_88, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3173 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3173 ∧ (3173 - p).Prime ∧ (3173 + p).Prime :=
  ⟨36, prac_36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3175 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3175 ∧ (3175 - p).Prime ∧ (3175 + p).Prime :=
  ⟨6, prac_6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3177 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3177 ∧ (3177 - p).Prime ∧ (3177 + p).Prime :=
  ⟨40, prac_40, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3179 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3179 ∧ (3179 - p).Prime ∧ (3179 + p).Prime :=
  ⟨12, prac_12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3181 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3181 ∧ (3181 - p).Prime ∧ (3181 + p).Prime :=
  ⟨72, prac_72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3183 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3183 ∧ (3183 - p).Prime ∧ (3183 + p).Prime :=
  ⟨20, prac_20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3185 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3185 ∧ (3185 - p).Prime ∧ (3185 + p).Prime :=
  ⟨18, prac_18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3187 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3187 ∧ (3187 - p).Prime ∧ (3187 + p).Prime :=
  ⟨66, prac_66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3189 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3189 ∧ (3189 - p).Prime ∧ (3189 + p).Prime :=
  ⟨2, prac_2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3191 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3191 ∧ (3191 - p).Prime ∧ (3191 + p).Prime :=
  ⟨108, prac_108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3193 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3193 ∧ (3193 - p).Prime ∧ (3193 + p).Prime :=
  ⟨24, prac_24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3195 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3195 ∧ (3195 - p).Prime ∧ (3195 + p).Prime :=
  ⟨8, prac_8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3197 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3197 ∧ (3197 - p).Prime ∧ (3197 + p).Prime :=
  ⟨6, prac_6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3199 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3199 ∧ (3199 - p).Prime ∧ (3199 + p).Prime :=
  ⟨18, prac_18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3201 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3201 ∧ (3201 - p).Prime ∧ (3201 + p).Prime :=
  ⟨20, prac_20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3203 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3203 ∧ (3203 - p).Prime ∧ (3203 + p).Prime :=
  ⟨120, prac_120, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3205 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3205 ∧ (3205 - p).Prime ∧ (3205 + p).Prime :=
  ⟨24, prac_24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3207 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3207 ∧ (3207 - p).Prime ∧ (3207 + p).Prime :=
  ⟨140, prac_140, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3209 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3209 ∧ (3209 - p).Prime ∧ (3209 + p).Prime :=
  ⟨42, prac_42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3211 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3211 ∧ (3211 - p).Prime ∧ (3211 + p).Prime :=
  ⟨42, prac_42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3213 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3213 ∧ (3213 - p).Prime ∧ (3213 + p).Prime :=
  ⟨4, prac_4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3215 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3215 ∧ (3215 - p).Prime ∧ (3215 + p).Prime :=
  ⟨6, prac_6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3217 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3217 ∧ (3217 - p).Prime ∧ (3217 + p).Prime :=
  ⟨36, prac_36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3219 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3219 ∧ (3219 - p).Prime ∧ (3219 + p).Prime :=
  ⟨2, prac_2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3221 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3221 ∧ (3221 - p).Prime ∧ (3221 + p).Prime :=
  ⟨30, prac_30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3223 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3223 ∧ (3223 - p).Prime ∧ (3223 + p).Prime :=
  ⟨6, prac_6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3225 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3225 ∧ (3225 - p).Prime ∧ (3225 + p).Prime :=
  ⟨4, prac_4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3227 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3227 ∧ (3227 - p).Prime ∧ (3227 + p).Prime :=
  ⟨24, prac_24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3229 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3229 ∧ (3229 - p).Prime ∧ (3229 + p).Prime :=
  ⟨42, prac_42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3231 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3231 ∧ (3231 - p).Prime ∧ (3231 + p).Prime :=
  ⟨28, prac_28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3233 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3233 ∧ (3233 - p).Prime ∧ (3233 + p).Prime :=
  ⟨24, prac_24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3235 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3235 ∧ (3235 - p).Prime ∧ (3235 + p).Prime :=
  ⟨18, prac_18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3237 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3237 ∧ (3237 - p).Prime ∧ (3237 + p).Prime :=
  ⟨16, prac_16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3239 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3239 ∧ (3239 - p).Prime ∧ (3239 + p).Prime :=
  ⟨18, prac_18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3241 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3241 ∧ (3241 - p).Prime ∧ (3241 + p).Prime :=
  ⟨12, prac_12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3243 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3243 ∧ (3243 - p).Prime ∧ (3243 + p).Prime :=
  ⟨56, prac_56, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3245 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3245 ∧ (3245 - p).Prime ∧ (3245 + p).Prime :=
  ⟨54, prac_54, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3247 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3247 ∧ (3247 - p).Prime ∧ (3247 + p).Prime :=
  ⟨60, prac_60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3249 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3249 ∧ (3249 - p).Prime ∧ (3249 + p).Prime :=
  ⟨80, prac_80, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3251 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3251 ∧ (3251 - p).Prime ∧ (3251 + p).Prime :=
  ⟨48, prac_48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3253 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3253 ∧ (3253 - p).Prime ∧ (3253 + p).Prime :=
  ⟨66, prac_66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3255 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3255 ∧ (3255 - p).Prime ∧ (3255 + p).Prime :=
  ⟨2, prac_2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3257 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3257 ∧ (3257 - p).Prime ∧ (3257 + p).Prime :=
  ⟨66, prac_66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3259 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3259 ∧ (3259 - p).Prime ∧ (3259 + p).Prime :=
  ⟨42, prac_42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3261 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3261 ∧ (3261 - p).Prime ∧ (3261 + p).Prime :=
  ⟨40, prac_40, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3263 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3263 ∧ (3263 - p).Prime ∧ (3263 + p).Prime :=
  ⟨60, prac_60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3265 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3265 ∧ (3265 - p).Prime ∧ (3265 + p).Prime :=
  ⟨6, prac_6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3267 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3267 ∧ (3267 - p).Prime ∧ (3267 + p).Prime :=
  ⟨64, prac_64, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3269 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3269 ∧ (3269 - p).Prime ∧ (3269 + p).Prime :=
  ⟨60, prac_60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3271 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3271 ∧ (3271 - p).Prime ∧ (3271 + p).Prime :=
  ⟨42, prac_42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3273 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3273 ∧ (3273 - p).Prime ∧ (3273 + p).Prime :=
  ⟨56, prac_56, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3275 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3275 ∧ (3275 - p).Prime ∧ (3275 + p).Prime :=
  ⟨24, prac_24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3277 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3277 ∧ (3277 - p).Prime ∧ (3277 + p).Prime :=
  ⟨24, prac_24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3279 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3279 ∧ (3279 - p).Prime ∧ (3279 + p).Prime :=
  ⟨20, prac_20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3281 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3281 ∧ (3281 - p).Prime ∧ (3281 + p).Prime :=
  ⟨78, prac_78, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3283 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3283 ∧ (3283 - p).Prime ∧ (3283 + p).Prime :=
  ⟨24, prac_24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3285 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3285 ∧ (3285 - p).Prime ∧ (3285 + p).Prime :=
  ⟨28, prac_28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3287 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3287 ∧ (3287 - p).Prime ∧ (3287 + p).Prime :=
  ⟨36, prac_36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3289 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3289 ∧ (3289 - p).Prime ∧ (3289 + p).Prime :=
  ⟨18, prac_18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3291 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3291 ∧ (3291 - p).Prime ∧ (3291 + p).Prime :=
  ⟨32, prac_32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3293 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3293 ∧ (3293 - p).Prime ∧ (3293 + p).Prime :=
  ⟨36, prac_36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3295 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3295 ∧ (3295 - p).Prime ∧ (3295 + p).Prime :=
  ⟨24, prac_24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3297 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3297 ∧ (3297 - p).Prime ∧ (3297 + p).Prime :=
  ⟨160, prac_160, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem case_3299 : ∃ p : ℕ, Practical p ∧ Even p ∧ p < 3299 ∧ (3299 - p).Prime ∧ (3299 + p).Prime :=
  ⟨48, prac_48, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_3001_3030 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3030) (ho : Odd n) :
    ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n - p).Prime ∧ (n + p).Prime := by
  interval_cases n
  · exact case_3001
  · exfalso; exact (by decide : ¬ Odd 3002) ho
  · exact case_3003
  · exfalso; exact (by decide : ¬ Odd 3004) ho
  · exact case_3005
  · exfalso; exact (by decide : ¬ Odd 3006) ho
  · exact case_3007
  · exfalso; exact (by decide : ¬ Odd 3008) ho
  · exact case_3009
  · exfalso; exact (by decide : ¬ Odd 3010) ho
  · exact case_3011
  · exfalso; exact (by decide : ¬ Odd 3012) ho
  · exact case_3013
  · exfalso; exact (by decide : ¬ Odd 3014) ho
  · exact case_3015
  · exfalso; exact (by decide : ¬ Odd 3016) ho
  · exact case_3017
  · exfalso; exact (by decide : ¬ Odd 3018) ho
  · exact case_3019
  · exfalso; exact (by decide : ¬ Odd 3020) ho
  · exact case_3021
  · exfalso; exact (by decide : ¬ Odd 3022) ho
  · exact case_3023
  · exfalso; exact (by decide : ¬ Odd 3024) ho
  · exact case_3025
  · exfalso; exact (by decide : ¬ Odd 3026) ho
  · exact case_3027
  · exfalso; exact (by decide : ¬ Odd 3028) ho
  · exact case_3029
  · exfalso; exact (by decide : ¬ Odd 3030) ho

private theorem block_3031_3060 (n : ℕ) (hlo : 3031 ≤ n) (hhi : n ≤ 3060) (ho : Odd n) :
    ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n - p).Prime ∧ (n + p).Prime := by
  interval_cases n
  · exact case_3031
  · exfalso; exact (by decide : ¬ Odd 3032) ho
  · exact case_3033
  · exfalso; exact (by decide : ¬ Odd 3034) ho
  · exact case_3035
  · exfalso; exact (by decide : ¬ Odd 3036) ho
  · exact case_3037
  · exfalso; exact (by decide : ¬ Odd 3038) ho
  · exact case_3039
  · exfalso; exact (by decide : ¬ Odd 3040) ho
  · exact case_3041
  · exfalso; exact (by decide : ¬ Odd 3042) ho
  · exact case_3043
  · exfalso; exact (by decide : ¬ Odd 3044) ho
  · exact case_3045
  · exfalso; exact (by decide : ¬ Odd 3046) ho
  · exact case_3047
  · exfalso; exact (by decide : ¬ Odd 3048) ho
  · exact case_3049
  · exfalso; exact (by decide : ¬ Odd 3050) ho
  · exact case_3051
  · exfalso; exact (by decide : ¬ Odd 3052) ho
  · exact case_3053
  · exfalso; exact (by decide : ¬ Odd 3054) ho
  · exact case_3055
  · exfalso; exact (by decide : ¬ Odd 3056) ho
  · exact case_3057
  · exfalso; exact (by decide : ¬ Odd 3058) ho
  · exact case_3059
  · exfalso; exact (by decide : ¬ Odd 3060) ho

private theorem block_3061_3090 (n : ℕ) (hlo : 3061 ≤ n) (hhi : n ≤ 3090) (ho : Odd n) :
    ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n - p).Prime ∧ (n + p).Prime := by
  interval_cases n
  · exact case_3061
  · exfalso; exact (by decide : ¬ Odd 3062) ho
  · exact case_3063
  · exfalso; exact (by decide : ¬ Odd 3064) ho
  · exact case_3065
  · exfalso; exact (by decide : ¬ Odd 3066) ho
  · exact case_3067
  · exfalso; exact (by decide : ¬ Odd 3068) ho
  · exact case_3069
  · exfalso; exact (by decide : ¬ Odd 3070) ho
  · exact case_3071
  · exfalso; exact (by decide : ¬ Odd 3072) ho
  · exact case_3073
  · exfalso; exact (by decide : ¬ Odd 3074) ho
  · exact case_3075
  · exfalso; exact (by decide : ¬ Odd 3076) ho
  · exact case_3077
  · exfalso; exact (by decide : ¬ Odd 3078) ho
  · exact case_3079
  · exfalso; exact (by decide : ¬ Odd 3080) ho
  · exact case_3081
  · exfalso; exact (by decide : ¬ Odd 3082) ho
  · exact case_3083
  · exfalso; exact (by decide : ¬ Odd 3084) ho
  · exact case_3085
  · exfalso; exact (by decide : ¬ Odd 3086) ho
  · exact case_3087
  · exfalso; exact (by decide : ¬ Odd 3088) ho
  · exact case_3089
  · exfalso; exact (by decide : ¬ Odd 3090) ho

private theorem block_3091_3120 (n : ℕ) (hlo : 3091 ≤ n) (hhi : n ≤ 3120) (ho : Odd n) :
    ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n - p).Prime ∧ (n + p).Prime := by
  interval_cases n
  · exact case_3091
  · exfalso; exact (by decide : ¬ Odd 3092) ho
  · exact case_3093
  · exfalso; exact (by decide : ¬ Odd 3094) ho
  · exact case_3095
  · exfalso; exact (by decide : ¬ Odd 3096) ho
  · exact case_3097
  · exfalso; exact (by decide : ¬ Odd 3098) ho
  · exact case_3099
  · exfalso; exact (by decide : ¬ Odd 3100) ho
  · exact case_3101
  · exfalso; exact (by decide : ¬ Odd 3102) ho
  · exact case_3103
  · exfalso; exact (by decide : ¬ Odd 3104) ho
  · exact case_3105
  · exfalso; exact (by decide : ¬ Odd 3106) ho
  · exact case_3107
  · exfalso; exact (by decide : ¬ Odd 3108) ho
  · exact case_3109
  · exfalso; exact (by decide : ¬ Odd 3110) ho
  · exact case_3111
  · exfalso; exact (by decide : ¬ Odd 3112) ho
  · exact case_3113
  · exfalso; exact (by decide : ¬ Odd 3114) ho
  · exact case_3115
  · exfalso; exact (by decide : ¬ Odd 3116) ho
  · exact case_3117
  · exfalso; exact (by decide : ¬ Odd 3118) ho
  · exact case_3119
  · exfalso; exact (by decide : ¬ Odd 3120) ho

private theorem block_3121_3150 (n : ℕ) (hlo : 3121 ≤ n) (hhi : n ≤ 3150) (ho : Odd n) :
    ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n - p).Prime ∧ (n + p).Prime := by
  interval_cases n
  · exact case_3121
  · exfalso; exact (by decide : ¬ Odd 3122) ho
  · exact case_3123
  · exfalso; exact (by decide : ¬ Odd 3124) ho
  · exact case_3125
  · exfalso; exact (by decide : ¬ Odd 3126) ho
  · exact case_3127
  · exfalso; exact (by decide : ¬ Odd 3128) ho
  · exact case_3129
  · exfalso; exact (by decide : ¬ Odd 3130) ho
  · exact case_3131
  · exfalso; exact (by decide : ¬ Odd 3132) ho
  · exact case_3133
  · exfalso; exact (by decide : ¬ Odd 3134) ho
  · exact case_3135
  · exfalso; exact (by decide : ¬ Odd 3136) ho
  · exact case_3137
  · exfalso; exact (by decide : ¬ Odd 3138) ho
  · exact case_3139
  · exfalso; exact (by decide : ¬ Odd 3140) ho
  · exact case_3141
  · exfalso; exact (by decide : ¬ Odd 3142) ho
  · exact case_3143
  · exfalso; exact (by decide : ¬ Odd 3144) ho
  · exact case_3145
  · exfalso; exact (by decide : ¬ Odd 3146) ho
  · exact case_3147
  · exfalso; exact (by decide : ¬ Odd 3148) ho
  · exact case_3149
  · exfalso; exact (by decide : ¬ Odd 3150) ho

private theorem block_3151_3180 (n : ℕ) (hlo : 3151 ≤ n) (hhi : n ≤ 3180) (ho : Odd n) :
    ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n - p).Prime ∧ (n + p).Prime := by
  interval_cases n
  · exact case_3151
  · exfalso; exact (by decide : ¬ Odd 3152) ho
  · exact case_3153
  · exfalso; exact (by decide : ¬ Odd 3154) ho
  · exact case_3155
  · exfalso; exact (by decide : ¬ Odd 3156) ho
  · exact case_3157
  · exfalso; exact (by decide : ¬ Odd 3158) ho
  · exact case_3159
  · exfalso; exact (by decide : ¬ Odd 3160) ho
  · exact case_3161
  · exfalso; exact (by decide : ¬ Odd 3162) ho
  · exact case_3163
  · exfalso; exact (by decide : ¬ Odd 3164) ho
  · exact case_3165
  · exfalso; exact (by decide : ¬ Odd 3166) ho
  · exact case_3167
  · exfalso; exact (by decide : ¬ Odd 3168) ho
  · exact case_3169
  · exfalso; exact (by decide : ¬ Odd 3170) ho
  · exact case_3171
  · exfalso; exact (by decide : ¬ Odd 3172) ho
  · exact case_3173
  · exfalso; exact (by decide : ¬ Odd 3174) ho
  · exact case_3175
  · exfalso; exact (by decide : ¬ Odd 3176) ho
  · exact case_3177
  · exfalso; exact (by decide : ¬ Odd 3178) ho
  · exact case_3179
  · exfalso; exact (by decide : ¬ Odd 3180) ho

private theorem block_3181_3210 (n : ℕ) (hlo : 3181 ≤ n) (hhi : n ≤ 3210) (ho : Odd n) :
    ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n - p).Prime ∧ (n + p).Prime := by
  interval_cases n
  · exact case_3181
  · exfalso; exact (by decide : ¬ Odd 3182) ho
  · exact case_3183
  · exfalso; exact (by decide : ¬ Odd 3184) ho
  · exact case_3185
  · exfalso; exact (by decide : ¬ Odd 3186) ho
  · exact case_3187
  · exfalso; exact (by decide : ¬ Odd 3188) ho
  · exact case_3189
  · exfalso; exact (by decide : ¬ Odd 3190) ho
  · exact case_3191
  · exfalso; exact (by decide : ¬ Odd 3192) ho
  · exact case_3193
  · exfalso; exact (by decide : ¬ Odd 3194) ho
  · exact case_3195
  · exfalso; exact (by decide : ¬ Odd 3196) ho
  · exact case_3197
  · exfalso; exact (by decide : ¬ Odd 3198) ho
  · exact case_3199
  · exfalso; exact (by decide : ¬ Odd 3200) ho
  · exact case_3201
  · exfalso; exact (by decide : ¬ Odd 3202) ho
  · exact case_3203
  · exfalso; exact (by decide : ¬ Odd 3204) ho
  · exact case_3205
  · exfalso; exact (by decide : ¬ Odd 3206) ho
  · exact case_3207
  · exfalso; exact (by decide : ¬ Odd 3208) ho
  · exact case_3209
  · exfalso; exact (by decide : ¬ Odd 3210) ho

private theorem block_3211_3240 (n : ℕ) (hlo : 3211 ≤ n) (hhi : n ≤ 3240) (ho : Odd n) :
    ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n - p).Prime ∧ (n + p).Prime := by
  interval_cases n
  · exact case_3211
  · exfalso; exact (by decide : ¬ Odd 3212) ho
  · exact case_3213
  · exfalso; exact (by decide : ¬ Odd 3214) ho
  · exact case_3215
  · exfalso; exact (by decide : ¬ Odd 3216) ho
  · exact case_3217
  · exfalso; exact (by decide : ¬ Odd 3218) ho
  · exact case_3219
  · exfalso; exact (by decide : ¬ Odd 3220) ho
  · exact case_3221
  · exfalso; exact (by decide : ¬ Odd 3222) ho
  · exact case_3223
  · exfalso; exact (by decide : ¬ Odd 3224) ho
  · exact case_3225
  · exfalso; exact (by decide : ¬ Odd 3226) ho
  · exact case_3227
  · exfalso; exact (by decide : ¬ Odd 3228) ho
  · exact case_3229
  · exfalso; exact (by decide : ¬ Odd 3230) ho
  · exact case_3231
  · exfalso; exact (by decide : ¬ Odd 3232) ho
  · exact case_3233
  · exfalso; exact (by decide : ¬ Odd 3234) ho
  · exact case_3235
  · exfalso; exact (by decide : ¬ Odd 3236) ho
  · exact case_3237
  · exfalso; exact (by decide : ¬ Odd 3238) ho
  · exact case_3239
  · exfalso; exact (by decide : ¬ Odd 3240) ho

private theorem block_3241_3270 (n : ℕ) (hlo : 3241 ≤ n) (hhi : n ≤ 3270) (ho : Odd n) :
    ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n - p).Prime ∧ (n + p).Prime := by
  interval_cases n
  · exact case_3241
  · exfalso; exact (by decide : ¬ Odd 3242) ho
  · exact case_3243
  · exfalso; exact (by decide : ¬ Odd 3244) ho
  · exact case_3245
  · exfalso; exact (by decide : ¬ Odd 3246) ho
  · exact case_3247
  · exfalso; exact (by decide : ¬ Odd 3248) ho
  · exact case_3249
  · exfalso; exact (by decide : ¬ Odd 3250) ho
  · exact case_3251
  · exfalso; exact (by decide : ¬ Odd 3252) ho
  · exact case_3253
  · exfalso; exact (by decide : ¬ Odd 3254) ho
  · exact case_3255
  · exfalso; exact (by decide : ¬ Odd 3256) ho
  · exact case_3257
  · exfalso; exact (by decide : ¬ Odd 3258) ho
  · exact case_3259
  · exfalso; exact (by decide : ¬ Odd 3260) ho
  · exact case_3261
  · exfalso; exact (by decide : ¬ Odd 3262) ho
  · exact case_3263
  · exfalso; exact (by decide : ¬ Odd 3264) ho
  · exact case_3265
  · exfalso; exact (by decide : ¬ Odd 3266) ho
  · exact case_3267
  · exfalso; exact (by decide : ¬ Odd 3268) ho
  · exact case_3269
  · exfalso; exact (by decide : ¬ Odd 3270) ho

private theorem block_3271_3300 (n : ℕ) (hlo : 3271 ≤ n) (hhi : n ≤ 3300) (ho : Odd n) :
    ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n - p).Prime ∧ (n + p).Prime := by
  interval_cases n
  · exact case_3271
  · exfalso; exact (by decide : ¬ Odd 3272) ho
  · exact case_3273
  · exfalso; exact (by decide : ¬ Odd 3274) ho
  · exact case_3275
  · exfalso; exact (by decide : ¬ Odd 3276) ho
  · exact case_3277
  · exfalso; exact (by decide : ¬ Odd 3278) ho
  · exact case_3279
  · exfalso; exact (by decide : ¬ Odd 3280) ho
  · exact case_3281
  · exfalso; exact (by decide : ¬ Odd 3282) ho
  · exact case_3283
  · exfalso; exact (by decide : ¬ Odd 3284) ho
  · exact case_3285
  · exfalso; exact (by decide : ¬ Odd 3286) ho
  · exact case_3287
  · exfalso; exact (by decide : ¬ Odd 3288) ho
  · exact case_3289
  · exfalso; exact (by decide : ¬ Odd 3290) ho
  · exact case_3291
  · exfalso; exact (by decide : ¬ Odd 3292) ho
  · exact case_3293
  · exfalso; exact (by decide : ¬ Odd 3294) ho
  · exact case_3295
  · exfalso; exact (by decide : ¬ Odd 3296) ho
  · exact case_3297
  · exfalso; exact (by decide : ¬ Odd 3298) ho
  · exact case_3299
  · exfalso; exact (by decide : ¬ Odd 3300) ho

def H1 : Prop := ∀ n : ℕ, 3000 < n → n ≤ 3300 → Odd n → ¬ (Practical (n - 1) ∧ Practical (n + 1)) →
  ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n - p).Prime ∧ (n + p).Prime

def H2 : Prop := ∀ n : ℕ, 3300 < n → Odd n → ¬ (Practical (n - 1) ∧ Practical (n + 1)) →
  ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n - p).Prime ∧ (n + p).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi ho _
  have h1 : 3001 ≤ n := by omega
  rcases Nat.lt_or_ge n 3031 with h3031 | h3031
  · exact block_3001_3030 n h1 (Nat.lt_succ_iff.mp h3031) ho
  rcases Nat.lt_or_ge n 3061 with h3061 | h3061
  · exact block_3031_3060 n h3031 (Nat.lt_succ_iff.mp h3061) ho
  rcases Nat.lt_or_ge n 3091 with h3091 | h3091
  · exact block_3061_3090 n h3061 (Nat.lt_succ_iff.mp h3091) ho
  rcases Nat.lt_or_ge n 3121 with h3121 | h3121
  · exact block_3091_3120 n h3091 (Nat.lt_succ_iff.mp h3121) ho
  rcases Nat.lt_or_ge n 3151 with h3151 | h3151
  · exact block_3121_3150 n h3121 (Nat.lt_succ_iff.mp h3151) ho
  rcases Nat.lt_or_ge n 3181 with h3181 | h3181
  · exact block_3151_3180 n h3151 (Nat.lt_succ_iff.mp h3181) ho
  rcases Nat.lt_or_ge n 3211 with h3211 | h3211
  · exact block_3181_3210 n h3181 (Nat.lt_succ_iff.mp h3211) ho
  rcases Nat.lt_or_ge n 3241 with h3241 | h3241
  · exact block_3211_3240 n h3211 (Nat.lt_succ_iff.mp h3241) ho
  rcases Nat.lt_or_ge n 3271 with h3271 | h3271
  · exact block_3241_3270 n h3241 (Nat.lt_succ_iff.mp h3271) ho
  exact block_3271_3300 n h3271 hhi ho

theorem main : H1 → H2 → OMA.R_oeis_a209312_R1_H2_R2.H1 := by
  intro h1 h2 n hlo ho hnp
  by_cases hle : n ≤ 3300
  · exact h1 n hlo hle ho hnp
  · exact h2 n (by omega) ho hnp

end OMA.R_oeis_a209312_R1_H2_R2_H1_R1
