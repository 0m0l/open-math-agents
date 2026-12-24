import OMAReductions.R_oeis_a208243_R1_H2_R1_H2_R1
import Mathlib

/-
OEIS A208243, inputs 3151 through 3450.
The divisor coverage lemmas are adapted from @josephabickel,
https://lefttosolve.com/r/107142 (the preceding interval).
Only a prefix of the divisors is needed. Once its sum reaches m,
each remaining divisor can be adjoined without creating a gap.
-/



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
private theorem practical_30 : IsPractical 30 :=
  isPracticalOf (ds := [15, 10, 6, 5, 3, 2, 1]) (by decide)
private theorem practical_32 : IsPractical 32 :=
  isPracticalOf (ds := [32, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_40 : IsPractical 40 :=
  isPracticalOf (ds := [20, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem practical_42 : IsPractical 42 :=
  isPracticalOf (ds := [21, 14, 7, 6, 3, 2, 1]) (by decide)
private theorem practical_54 : IsPractical 54 :=
  isPracticalOf (ds := [27, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem practical_56 : IsPractical 56 :=
  isPracticalOf (ds := [28, 14, 8, 7, 4, 2, 1]) (by decide)
private theorem practical_78 : IsPractical 78 :=
  isPracticalOf (ds := [39, 26, 13, 6, 3, 2, 1]) (by decide)
private theorem practical_80 : IsPractical 80 :=
  isPracticalOf (ds := [40, 20, 16, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem practical_88 : IsPractical 88 :=
  isPracticalOf (ds := [44, 22, 11, 8, 4, 2, 1]) (by decide)
private theorem practical_90 : IsPractical 90 :=
  isPracticalOf (ds := [30, 18, 15, 10, 9, 6, 5, 3, 2, 1]) (by decide)
private theorem practical_126 : IsPractical 126 :=
  isPracticalOf (ds := [63, 42, 21, 18, 14, 9, 7, 6, 3, 2, 1]) (by decide)
private theorem practical_128 : IsPractical 128 :=
  isPracticalOf (ds := [128, 64, 32, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_196 : IsPractical 196 :=
  isPracticalOf (ds := [98, 49, 28, 14, 7, 4, 2, 1]) (by decide)
private theorem practical_198 : IsPractical 198 :=
  isPracticalOf (ds := [99, 66, 33, 22, 18, 11, 9, 6, 3, 2, 1]) (by decide)
private theorem practical_200 : IsPractical 200 :=
  isPracticalOf (ds := [100, 50, 40, 25, 20, 10, 8, 5, 4, 2, 1]) (by decide)
private theorem practical_304 : IsPractical 304 :=
  isPracticalOf (ds := [152, 76, 38, 19, 16, 8, 4, 2, 1]) (by decide)
private theorem practical_306 : IsPractical 306 :=
  isPracticalOf (ds := [153, 102, 51, 34, 18, 17, 9, 6, 3, 2, 1]) (by decide)
private theorem practical_308 : IsPractical 308 :=
  isPracticalOf (ds := [154, 77, 44, 28, 22, 14, 11, 7, 4, 2, 1]) (by decide)
private theorem practical_340 : IsPractical 340 :=
  isPracticalOf (ds := [170, 85, 68, 34, 20, 17, 10, 5, 4, 2, 1]) (by decide)
private theorem practical_342 : IsPractical 342 :=
  isPracticalOf (ds := [171, 114, 57, 38, 19, 18, 9, 6, 3, 2, 1]) (by decide)
private theorem practical_460 : IsPractical 460 :=
  isPracticalOf (ds := [230, 115, 92, 46, 23, 20, 10, 5, 4, 2, 1]) (by decide)
private theorem practical_462 : IsPractical 462 :=
  isPracticalOf (ds := [231, 154, 77, 66, 42, 33, 22, 21, 14, 11, 7, 6, 3, 2, 1]) (by decide)

private theorem row_3151 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3151 - 1 = p + q :=
  ⟨6299, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3152 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3152 - 1 = p + q :=
  ⟨6301, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3153 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3153 - 1 = p + q :=
  ⟨6301, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3154 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3154 - 1 = p + q :=
  ⟨6301, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3155 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3155 - 1 = p + q :=
  ⟨6221, 88, by norm_num, practical_88, practical_90, rfl⟩
private theorem row_3156 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3156 - 1 = p + q :=
  ⟨6271, 40, by norm_num, practical_40, practical_42, rfl⟩
private theorem row_3157 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3157 - 1 = p + q :=
  ⟨6311, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3158 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3158 - 1 = p + q :=
  ⟨6311, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3159 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3159 - 1 = p + q :=
  ⟨6311, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3160 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3160 - 1 = p + q :=
  ⟨6317, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3161 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3161 - 1 = p + q :=
  ⟨6317, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3162 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3162 - 1 = p + q :=
  ⟨6317, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3163 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3163 - 1 = p + q :=
  ⟨6323, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3164 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3164 - 1 = p + q :=
  ⟨6323, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3165 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3165 - 1 = p + q :=
  ⟨6323, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3166 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3166 - 1 = p + q :=
  ⟨6329, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3167 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3167 - 1 = p + q :=
  ⟨6329, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3168 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3168 - 1 = p + q :=
  ⟨6329, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3169 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3169 - 1 = p + q :=
  ⟨6211, 126, by norm_num, practical_126, practical_128, rfl⟩
private theorem row_3170 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3170 - 1 = p + q :=
  ⟨6337, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3171 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3171 - 1 = p + q :=
  ⟨6337, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3172 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3172 - 1 = p + q :=
  ⟨6337, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3173 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3173 - 1 = p + q :=
  ⟨6343, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3174 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3174 - 1 = p + q :=
  ⟨6343, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3175 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3175 - 1 = p + q :=
  ⟨6343, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3176 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3176 - 1 = p + q :=
  ⟨6263, 88, by norm_num, practical_88, practical_90, rfl⟩
private theorem row_3177 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3177 - 1 = p + q :=
  ⟨6337, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3178 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3178 - 1 = p + q :=
  ⟨6353, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3179 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3179 - 1 = p + q :=
  ⟨6353, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3180 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3180 - 1 = p + q :=
  ⟨6353, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3181 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3181 - 1 = p + q :=
  ⟨6359, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3182 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3182 - 1 = p + q :=
  ⟨6361, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3183 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3183 - 1 = p + q :=
  ⟨6361, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3184 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3184 - 1 = p + q :=
  ⟨6361, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3185 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3185 - 1 = p + q :=
  ⟨6367, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3186 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3186 - 1 = p + q :=
  ⟨6367, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3187 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3187 - 1 = p + q :=
  ⟨6367, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3188 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3188 - 1 = p + q :=
  ⟨6373, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3189 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3189 - 1 = p + q :=
  ⟨6373, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3190 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3190 - 1 = p + q :=
  ⟨6373, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3191 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3191 - 1 = p + q :=
  ⟨6379, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3192 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3192 - 1 = p + q :=
  ⟨6379, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3193 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3193 - 1 = p + q :=
  ⟨6379, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3194 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3194 - 1 = p + q :=
  ⟨6299, 88, by norm_num, practical_88, practical_90, rfl⟩
private theorem row_3195 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3195 - 1 = p + q :=
  ⟨6373, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3196 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3196 - 1 = p + q :=
  ⟨6389, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3197 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3197 - 1 = p + q :=
  ⟨6389, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3198 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3198 - 1 = p + q :=
  ⟨6389, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3199 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3199 - 1 = p + q :=
  ⟨6379, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3200 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3200 - 1 = p + q :=
  ⟨6397, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3201 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3201 - 1 = p + q :=
  ⟨6397, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3202 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3202 - 1 = p + q :=
  ⟨6397, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3203 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3203 - 1 = p + q :=
  ⟨6389, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3204 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3204 - 1 = p + q :=
  ⟨6389, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3205 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3205 - 1 = p + q :=
  ⟨6379, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3206 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3206 - 1 = p + q :=
  ⟨6323, 88, by norm_num, practical_88, practical_90, rfl⟩
private theorem row_3207 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3207 - 1 = p + q :=
  ⟨6397, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3208 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3208 - 1 = p + q :=
  ⟨6361, 54, by norm_num, practical_54, practical_56, rfl⟩
private theorem row_3209 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3209 - 1 = p + q :=
  ⟨6329, 88, by norm_num, practical_88, practical_90, rfl⟩
private theorem row_3210 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3210 - 1 = p + q :=
  ⟨6389, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3211 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3211 - 1 = p + q :=
  ⟨6367, 54, by norm_num, practical_54, practical_56, rfl⟩
private theorem row_3212 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3212 - 1 = p + q :=
  ⟨6421, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3213 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3213 - 1 = p + q :=
  ⟨6421, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3214 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3214 - 1 = p + q :=
  ⟨6421, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3215 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3215 - 1 = p + q :=
  ⟨6427, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3216 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3216 - 1 = p + q :=
  ⟨6427, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3217 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3217 - 1 = p + q :=
  ⟨6427, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3218 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3218 - 1 = p + q :=
  ⟨6131, 304, by norm_num, practical_304, practical_306, rfl⟩
private theorem row_3219 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3219 - 1 = p + q :=
  ⟨6421, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3220 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3220 - 1 = p + q :=
  ⟨6361, 78, by norm_num, practical_78, practical_80, rfl⟩
private theorem row_3221 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3221 - 1 = p + q :=
  ⟨6101, 340, by norm_num, practical_340, practical_342, rfl⟩
private theorem row_3222 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3222 - 1 = p + q :=
  ⟨6427, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3223 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3223 - 1 = p + q :=
  ⟨6247, 198, by norm_num, practical_198, practical_200, rfl⟩
private theorem row_3224 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3224 - 1 = p + q :=
  ⟨6143, 304, by norm_num, practical_304, practical_306, rfl⟩
private theorem row_3225 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3225 - 1 = p + q :=
  ⟨6361, 88, by norm_num, practical_88, practical_90, rfl⟩
private theorem row_3226 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3226 - 1 = p + q :=
  ⟨6449, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3227 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3227 - 1 = p + q :=
  ⟨6451, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3228 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3228 - 1 = p + q :=
  ⟨6451, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3229 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3229 - 1 = p + q :=
  ⟨6451, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3230 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3230 - 1 = p + q :=
  ⟨6263, 196, by norm_num, practical_196, practical_198, rfl⟩
private theorem row_3231 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3231 - 1 = p + q :=
  ⟨6421, 40, by norm_num, practical_40, practical_42, rfl⟩
private theorem row_3232 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3232 - 1 = p + q :=
  ⟨6337, 126, by norm_num, practical_126, practical_128, rfl⟩
private theorem row_3233 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3233 - 1 = p + q :=
  ⟨6449, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3234 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3234 - 1 = p + q :=
  ⟨6451, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3235 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3235 - 1 = p + q :=
  ⟨6451, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3236 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3236 - 1 = p + q :=
  ⟨6469, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3237 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3237 - 1 = p + q :=
  ⟨6469, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3238 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3238 - 1 = p + q :=
  ⟨6473, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3239 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3239 - 1 = p + q :=
  ⟨6473, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3240 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3240 - 1 = p + q :=
  ⟨6473, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3241 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3241 - 1 = p + q :=
  ⟨6451, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3242 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3242 - 1 = p + q :=
  ⟨6481, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3243 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3243 - 1 = p + q :=
  ⟨6481, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3244 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3244 - 1 = p + q :=
  ⟨6481, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3245 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3245 - 1 = p + q :=
  ⟨6473, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3246 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3246 - 1 = p + q :=
  ⟨6473, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3247 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3247 - 1 = p + q :=
  ⟨6491, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3248 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3248 - 1 = p + q :=
  ⟨6491, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3249 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3249 - 1 = p + q :=
  ⟨6491, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3250 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3250 - 1 = p + q :=
  ⟨6469, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3251 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3251 - 1 = p + q :=
  ⟨6197, 304, by norm_num, practical_304, practical_306, rfl⟩
private theorem row_3252 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3252 - 1 = p + q :=
  ⟨6473, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3253 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3253 - 1 = p + q :=
  ⟨6451, 54, by norm_num, practical_54, practical_56, rfl⟩
private theorem row_3254 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3254 - 1 = p + q :=
  ⟨6491, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3255 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3255 - 1 = p + q :=
  ⟨6491, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3256 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3256 - 1 = p + q :=
  ⟨6481, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3257 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3257 - 1 = p + q :=
  ⟨6317, 196, by norm_num, practical_196, practical_198, rfl⟩
private theorem row_3258 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3258 - 1 = p + q :=
  ⟨6427, 88, by norm_num, practical_88, practical_90, rfl⟩
private theorem row_3259 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3259 - 1 = p + q :=
  ⟨6211, 306, by norm_num, practical_306, practical_308, rfl⟩
private theorem row_3260 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3260 - 1 = p + q :=
  ⟨6323, 196, by norm_num, practical_196, practical_198, rfl⟩
private theorem row_3261 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3261 - 1 = p + q :=
  ⟨6491, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3262 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3262 - 1 = p + q :=
  ⟨6521, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3263 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3263 - 1 = p + q :=
  ⟨6521, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3264 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3264 - 1 = p + q :=
  ⟨6521, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3265 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3265 - 1 = p + q :=
  ⟨6451, 78, by norm_num, practical_78, practical_80, rfl⟩
private theorem row_3266 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3266 - 1 = p + q :=
  ⟨6529, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3267 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3267 - 1 = p + q :=
  ⟨6529, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3268 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3268 - 1 = p + q :=
  ⟨6529, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3269 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3269 - 1 = p + q :=
  ⟨6521, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3270 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3270 - 1 = p + q :=
  ⟨6521, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3271 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3271 - 1 = p + q :=
  ⟨6343, 198, by norm_num, practical_198, practical_200, rfl⟩
private theorem row_3272 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3272 - 1 = p + q :=
  ⟨6203, 340, by norm_num, practical_340, practical_342, rfl⟩
private theorem row_3273 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3273 - 1 = p + q :=
  ⟨6529, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3274 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3274 - 1 = p + q :=
  ⟨6529, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3275 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3275 - 1 = p + q :=
  ⟨6547, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3276 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3276 - 1 = p + q :=
  ⟨6547, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3277 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3277 - 1 = p + q :=
  ⟨6551, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3278 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3278 - 1 = p + q :=
  ⟨6553, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3279 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3279 - 1 = p + q :=
  ⟨6553, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3280 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3280 - 1 = p + q :=
  ⟨6553, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3281 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3281 - 1 = p + q :=
  ⟨6521, 40, by norm_num, practical_40, practical_42, rfl⟩
private theorem row_3282 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3282 - 1 = p + q :=
  ⟨6547, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3283 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3283 - 1 = p + q :=
  ⟨6563, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3284 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3284 - 1 = p + q :=
  ⟨6563, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3285 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3285 - 1 = p + q :=
  ⟨6563, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3286 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3286 - 1 = p + q :=
  ⟨6569, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3287 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3287 - 1 = p + q :=
  ⟨6571, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3288 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3288 - 1 = p + q :=
  ⟨6571, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3289 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3289 - 1 = p + q :=
  ⟨6571, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3290 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3290 - 1 = p + q :=
  ⟨6577, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3291 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3291 - 1 = p + q :=
  ⟨6577, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3292 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3292 - 1 = p + q :=
  ⟨6581, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3293 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3293 - 1 = p + q :=
  ⟨6581, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3294 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3294 - 1 = p + q :=
  ⟨6581, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3295 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3295 - 1 = p + q :=
  ⟨6571, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3296 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3296 - 1 = p + q :=
  ⟨6287, 304, by norm_num, practical_304, practical_306, rfl⟩
private theorem row_3297 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3297 - 1 = p + q :=
  ⟨6577, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3298 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3298 - 1 = p + q :=
  ⟨6469, 126, by norm_num, practical_126, practical_128, rfl⟩
private theorem row_3299 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3299 - 1 = p + q :=
  ⟨6581, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3300 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3300 - 1 = p + q :=
  ⟨6581, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3301 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3301 - 1 = p + q :=
  ⟨6599, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3302 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3302 - 1 = p + q :=
  ⟨6599, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3303 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3303 - 1 = p + q :=
  ⟨6599, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3304 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3304 - 1 = p + q :=
  ⟨6577, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3305 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3305 - 1 = p + q :=
  ⟨6607, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3306 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3306 - 1 = p + q :=
  ⟨6607, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3307 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3307 - 1 = p + q :=
  ⟨6607, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3308 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3308 - 1 = p + q :=
  ⟨6599, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3309 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3309 - 1 = p + q :=
  ⟨6599, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3310 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3310 - 1 = p + q :=
  ⟨6421, 198, by norm_num, practical_198, practical_200, rfl⟩
private theorem row_3311 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3311 - 1 = p + q :=
  ⟨6619, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3312 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3312 - 1 = p + q :=
  ⟨6619, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3313 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3313 - 1 = p + q :=
  ⟨6619, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3314 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3314 - 1 = p + q :=
  ⟨6323, 304, by norm_num, practical_304, practical_306, rfl⟩
private theorem row_3315 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3315 - 1 = p + q :=
  ⟨6599, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3316 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3316 - 1 = p + q :=
  ⟨6577, 54, by norm_num, practical_54, practical_56, rfl⟩
private theorem row_3317 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3317 - 1 = p + q :=
  ⟨6329, 304, by norm_num, practical_304, practical_306, rfl⟩
private theorem row_3318 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3318 - 1 = p + q :=
  ⟨6619, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3319 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3319 - 1 = p + q :=
  ⟨6619, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3320 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3320 - 1 = p + q :=
  ⟨6637, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3321 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3321 - 1 = p + q :=
  ⟨6637, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3322 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3322 - 1 = p + q :=
  ⟨6637, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3323 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3323 - 1 = p + q :=
  ⟨6449, 196, by norm_num, practical_196, practical_198, rfl⟩
private theorem row_3324 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3324 - 1 = p + q :=
  ⟨6607, 40, by norm_num, practical_40, practical_42, rfl⟩
private theorem row_3325 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3325 - 1 = p + q :=
  ⟨6619, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3326 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3326 - 1 = p + q :=
  ⟨6311, 340, by norm_num, practical_340, practical_342, rfl⟩
private theorem row_3327 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3327 - 1 = p + q :=
  ⟨6637, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3328 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3328 - 1 = p + q :=
  ⟨6653, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3329 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3329 - 1 = p + q :=
  ⟨6653, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3330 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3330 - 1 = p + q :=
  ⟨6653, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3331 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3331 - 1 = p + q :=
  ⟨6659, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3332 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3332 - 1 = p + q :=
  ⟨6661, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3333 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3333 - 1 = p + q :=
  ⟨6661, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3334 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3334 - 1 = p + q :=
  ⟨6661, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3335 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3335 - 1 = p + q :=
  ⟨6653, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3336 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3336 - 1 = p + q :=
  ⟨6653, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3337 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3337 - 1 = p + q :=
  ⟨6619, 54, by norm_num, practical_54, practical_56, rfl⟩
private theorem row_3338 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3338 - 1 = p + q :=
  ⟨6673, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3339 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3339 - 1 = p + q :=
  ⟨6673, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3340 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3340 - 1 = p + q :=
  ⟨6673, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3341 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3341 - 1 = p + q :=
  ⟨6679, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3342 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3342 - 1 = p + q :=
  ⟨6679, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3343 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3343 - 1 = p + q :=
  ⟨6679, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3344 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3344 - 1 = p + q :=
  ⟨6599, 88, by norm_num, practical_88, practical_90, rfl⟩
private theorem row_3345 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3345 - 1 = p + q :=
  ⟨6673, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3346 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3346 - 1 = p + q :=
  ⟨6689, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3347 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3347 - 1 = p + q :=
  ⟨6691, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3348 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3348 - 1 = p + q :=
  ⟨6691, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3349 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3349 - 1 = p + q :=
  ⟨6691, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3350 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3350 - 1 = p + q :=
  ⟨6359, 340, by norm_num, practical_340, practical_342, rfl⟩
private theorem row_3351 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3351 - 1 = p + q :=
  ⟨6661, 40, by norm_num, practical_40, practical_42, rfl⟩
private theorem row_3352 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3352 - 1 = p + q :=
  ⟨6701, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3353 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3353 - 1 = p + q :=
  ⟨6703, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3354 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3354 - 1 = p + q :=
  ⟨6703, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3355 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3355 - 1 = p + q :=
  ⟨6703, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3356 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3356 - 1 = p + q :=
  ⟨6709, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3357 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3357 - 1 = p + q :=
  ⟨6709, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3358 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3358 - 1 = p + q :=
  ⟨6709, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3359 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3359 - 1 = p + q :=
  ⟨6701, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3360 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3360 - 1 = p + q :=
  ⟨6703, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3361 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3361 - 1 = p + q :=
  ⟨6719, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3362 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3362 - 1 = p + q :=
  ⟨6719, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3363 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3363 - 1 = p + q :=
  ⟨6719, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3364 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3364 - 1 = p + q :=
  ⟨6673, 54, by norm_num, practical_54, practical_56, rfl⟩
private theorem row_3365 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3365 - 1 = p + q :=
  ⟨6389, 340, by norm_num, practical_340, practical_342, rfl⟩
private theorem row_3366 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3366 - 1 = p + q :=
  ⟨6701, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3367 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3367 - 1 = p + q :=
  ⟨6703, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3368 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3368 - 1 = p + q :=
  ⟨6733, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3369 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3369 - 1 = p + q :=
  ⟨6733, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3370 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3370 - 1 = p + q :=
  ⟨6737, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3371 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3371 - 1 = p + q :=
  ⟨6737, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3372 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3372 - 1 = p + q :=
  ⟨6737, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3373 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3373 - 1 = p + q :=
  ⟨6691, 54, by norm_num, practical_54, practical_56, rfl⟩
private theorem row_3374 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3374 - 1 = p + q :=
  ⟨6659, 88, by norm_num, practical_88, practical_90, rfl⟩
private theorem row_3375 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3375 - 1 = p + q :=
  ⟨6733, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3376 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3376 - 1 = p + q :=
  ⟨6673, 78, by norm_num, practical_78, practical_80, rfl⟩
private theorem row_3377 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3377 - 1 = p + q :=
  ⟨6737, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3378 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3378 - 1 = p + q :=
  ⟨6737, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3379 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3379 - 1 = p + q :=
  ⟨6703, 54, by norm_num, practical_54, practical_56, rfl⟩
private theorem row_3380 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3380 - 1 = p + q :=
  ⟨6563, 196, by norm_num, practical_196, practical_198, rfl⟩
private theorem row_3381 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3381 - 1 = p + q :=
  ⟨6673, 88, by norm_num, practical_88, practical_90, rfl⟩
private theorem row_3382 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3382 - 1 = p + q :=
  ⟨6761, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3383 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3383 - 1 = p + q :=
  ⟨6763, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3384 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3384 - 1 = p + q :=
  ⟨6763, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3385 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3385 - 1 = p + q :=
  ⟨6763, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3386 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3386 - 1 = p + q :=
  ⟨6311, 460, by norm_num, practical_460, practical_462, rfl⟩
private theorem row_3387 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3387 - 1 = p + q :=
  ⟨6733, 40, by norm_num, practical_40, practical_42, rfl⟩
private theorem row_3388 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3388 - 1 = p + q :=
  ⟨6577, 198, by norm_num, practical_198, practical_200, rfl⟩
private theorem row_3389 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3389 - 1 = p + q :=
  ⟨6761, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3390 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3390 - 1 = p + q :=
  ⟨6763, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3391 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3391 - 1 = p + q :=
  ⟨6779, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3392 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3392 - 1 = p + q :=
  ⟨6781, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3393 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3393 - 1 = p + q :=
  ⟨6781, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3394 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3394 - 1 = p + q :=
  ⟨6781, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3395 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3395 - 1 = p + q :=
  ⟨6701, 88, by norm_num, practical_88, practical_90, rfl⟩
private theorem row_3396 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3396 - 1 = p + q :=
  ⟨6761, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3397 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3397 - 1 = p + q :=
  ⟨6791, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3398 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3398 - 1 = p + q :=
  ⟨6793, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3399 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3399 - 1 = p + q :=
  ⟨6793, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3400 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3400 - 1 = p + q :=
  ⟨6793, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3401 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3401 - 1 = p + q :=
  ⟨6761, 40, by norm_num, practical_40, practical_42, rfl⟩
private theorem row_3402 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3402 - 1 = p + q :=
  ⟨6763, 40, by norm_num, practical_40, practical_42, rfl⟩
private theorem row_3403 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3403 - 1 = p + q :=
  ⟨6803, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3404 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3404 - 1 = p + q :=
  ⟨6803, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3405 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3405 - 1 = p + q :=
  ⟨6803, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3406 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3406 - 1 = p + q :=
  ⟨6781, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3407 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3407 - 1 = p + q :=
  ⟨6473, 340, by norm_num, practical_340, practical_342, rfl⟩
private theorem row_3408 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3408 - 1 = p + q :=
  ⟨6761, 54, by norm_num, practical_54, practical_56, rfl⟩
private theorem row_3409 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3409 - 1 = p + q :=
  ⟨6763, 54, by norm_num, practical_54, practical_56, rfl⟩
private theorem row_3410 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3410 - 1 = p + q :=
  ⟨6803, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3411 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3411 - 1 = p + q :=
  ⟨6803, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3412 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3412 - 1 = p + q :=
  ⟨6793, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3413 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3413 - 1 = p + q :=
  ⟨6823, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3414 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3414 - 1 = p + q :=
  ⟨6823, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3415 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3415 - 1 = p + q :=
  ⟨6827, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3416 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3416 - 1 = p + q :=
  ⟨6829, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3417 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3417 - 1 = p + q :=
  ⟨6829, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3418 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3418 - 1 = p + q :=
  ⟨6833, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3419 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3419 - 1 = p + q :=
  ⟨6833, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3420 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3420 - 1 = p + q :=
  ⟨6833, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3421 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3421 - 1 = p + q :=
  ⟨6823, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3422 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3422 - 1 = p + q :=
  ⟨6841, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3423 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3423 - 1 = p + q :=
  ⟨6841, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3424 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3424 - 1 = p + q :=
  ⟨6841, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3425 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3425 - 1 = p + q :=
  ⟨6833, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3426 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3426 - 1 = p + q :=
  ⟨6833, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3427 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3427 - 1 = p + q :=
  ⟨6823, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3428 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3428 - 1 = p + q :=
  ⟨6659, 196, by norm_num, practical_196, practical_198, rfl⟩
private theorem row_3429 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3429 - 1 = p + q :=
  ⟨6841, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3430 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3430 - 1 = p + q :=
  ⟨6857, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3431 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3431 - 1 = p + q :=
  ⟨6857, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3432 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3432 - 1 = p + q :=
  ⟨6857, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3433 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3433 - 1 = p + q :=
  ⟨6863, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3434 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3434 - 1 = p + q :=
  ⟨6863, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3435 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3435 - 1 = p + q :=
  ⟨6863, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3436 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3436 - 1 = p + q :=
  ⟨6869, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3437 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3437 - 1 = p + q :=
  ⟨6871, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3438 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3438 - 1 = p + q :=
  ⟨6871, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3439 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3439 - 1 = p + q :=
  ⟨6871, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3440 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3440 - 1 = p + q :=
  ⟨6863, 16, by norm_num, practical_16, practical_18, rfl⟩
private theorem row_3441 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3441 - 1 = p + q :=
  ⟨6863, 18, by norm_num, practical_18, practical_20, rfl⟩
private theorem row_3442 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3442 - 1 = p + q :=
  ⟨6829, 54, by norm_num, practical_54, practical_56, rfl⟩
private theorem row_3443 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3443 - 1 = p + q :=
  ⟨6883, 2, by norm_num, practical_2, practical_4, rfl⟩
private theorem row_3444 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3444 - 1 = p + q :=
  ⟨6883, 4, by norm_num, practical_4, practical_6, rfl⟩
private theorem row_3445 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3445 - 1 = p + q :=
  ⟨6883, 6, by norm_num, practical_6, practical_8, rfl⟩
private theorem row_3446 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3446 - 1 = p + q :=
  ⟨6803, 88, by norm_num, practical_88, practical_90, rfl⟩
private theorem row_3447 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3447 - 1 = p + q :=
  ⟨6863, 30, by norm_num, practical_30, practical_32, rfl⟩
private theorem row_3448 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3448 - 1 = p + q :=
  ⟨6841, 54, by norm_num, practical_54, practical_56, rfl⟩
private theorem row_3449 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3449 - 1 = p + q :=
  ⟨6857, 40, by norm_num, practical_40, practical_42, rfl⟩
private theorem row_3450 : ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * 3450 - 1 = p + q :=
  ⟨6883, 16, by norm_num, practical_16, practical_18, rfl⟩

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a208243_R1_H2_R1_H2_R1.H1 := by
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
