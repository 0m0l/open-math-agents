import OMAStatements.S_mo_93736
import Mathlib

namespace OMA.P_mo_93736

open OMA.S_mo_93736

private lemma cs6 (a : Fin 6 → ℤ) : (∑ i : Fin 6, a i) ^ 2 ≤ 6 * ∑ i : Fin 6, a i ^ 2 := by
  have h : 0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : Fin 6, ∑ j : Fin 6, (a i - a j) ^ 2 =
      12 * ∑ i : Fin 6, a i ^ 2 - 2 * (∑ i : Fin 6, a i) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma sum_eq_card_of_bool_neg (a : Fin 6 → ℤ)
    (h1 : ∑ i : Fin 6, a i = -∑ i : Fin 6, a i ^ 2) :
    ∀ i : Fin 6, a i = 0 ∨ a i = -1 := by
  have hsum : ∑ i : Fin 6, a i * (a i + 1) = 0 := by
    have : ∑ i : Fin 6, a i * (a i + 1) = ∑ i : Fin 6, a i ^ 2 + ∑ i : Fin 6, a i := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    linarith
  have hnn : ∀ i : Fin 6, 0 ≤ a i * (a i + 1) := fun i => by
    by_cases h : a i ≥ 0
    · nlinarith
    · have : a i ≤ -1 := by omega
      nlinarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hsum
  intro i
  have hi := hall i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with h0 | h1'
  · left; exact h0
  · right; omega

private lemma sum_eq_card_of_bool_pos (a : Fin 6 → ℤ)
    (h1 : ∑ i : Fin 6, a i = ∑ i : Fin 6, a i ^ 2) :
    ∀ i : Fin 6, a i = 0 ∨ a i = 1 := by
  have h := sum_eq_card_of_bool_neg (fun i => -a i) (by simp [Finset.sum_neg_distrib, h1])
  intro i; rcases h i with h0 | h1'
  · left; omega
  · right; omega

private lemma sum_sq_eq_one_imp (a : Fin 6 → ℤ) (hs : ∑ i : Fin 6, a i = 1)
    (hsq : ∑ i : Fin 6, a i ^ 2 = 1) : ∃ i0 : Fin 6, ∀ k : Fin 6, a k = if k = i0 then 1 else 0 := by
  have hb := sum_eq_card_of_bool_pos a (by linarith)
  let S := Finset.univ.filter (fun k : Fin 6 => a k = 1)
  have hcard : (S.card : ℤ) = 1 := by
    rw [← hs]
    have : ∑ k : Fin 6, a k = ∑ k ∈ S, (1 : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 6 => a k = 1)]
      have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => a k ≠ 1), a k = 0 :=
        Finset.sum_eq_zero fun k hk => (hb k).resolve_right (Finset.mem_filter.mp hk).2
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
    rw [this]; simp
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
  refine ⟨i0, fun k => ?_⟩
  by_cases hk : k = i0
  · subst hk; rw [if_pos rfl]
    have : k ∈ S := hi0 ▸ Finset.mem_singleton_self k
    exact (Finset.mem_filter.mp this).2
  · rw [if_neg hk]
    have : k ∉ S := hi0 ▸ by simp [hk]
    have hne : a k ≠ 1 := fun h => this (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    exact (hb k).resolve_right hne

private lemma sum_sq_eq_two_neg_imp (a : Fin 6 → ℤ) (hs : ∑ i : Fin 6, a i = -2)
    (hsq : ∑ i : Fin 6, a i ^ 2 = 2) :
    ∃ i j : Fin 6, i < j ∧ ∀ k : Fin 6, a k = if k = i ∨ k = j then -1 else 0 := by
  have hb := sum_eq_card_of_bool_neg a (by linarith)
  let S := Finset.univ.filter (fun k : Fin 6 => a k = -1)
  have hcard : S.card = 2 := by
    have hz : (S.card : ℤ) = 2 := by
      have : ∑ k : Fin 6, a k = ∑ k ∈ S, (-1 : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 6 => a k = -1)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => a k ≠ -1), a k = 0 :=
          Finset.sum_eq_zero fun k hk => (hb k).resolve_right (Finset.mem_filter.mp hk).2
        rw [h0, add_zero]
        exact Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
      simp at this; linarith
    omega
  obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp hcard
  have hpair : ∃ i j : Fin 6, i < j ∧ S = {i, j} := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x, y, hlt, hS⟩
    · exact ⟨y, x, hgt, by rw [hS, Finset.pair_comm]⟩
  rcases hpair with ⟨i, j, hij, hSij⟩
  refine ⟨i, j, hij, fun k => ?_⟩
  by_cases hk : k = i ∨ k = j
  · rw [if_pos hk]
    have : k ∈ S := hSij ▸ by simp [hk]
    exact (Finset.mem_filter.mp this).2
  · rw [if_neg hk]
    have : k ∉ S := hSij ▸ by simp [hk]
    have hne : a k ≠ -1 := fun h => this (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    exact (hb k).resolve_right hne

private lemma sum_sq_eq_five_neg_imp (a : Fin 6 → ℤ) (hs : ∑ i : Fin 6, a i = -5)
    (hsq : ∑ i : Fin 6, a i ^ 2 = 5) :
    ∃ i0 : Fin 6, ∀ k : Fin 6, a k = if k = i0 then 0 else -1 := by
  have hb := sum_eq_card_of_bool_neg a (by linarith)
  let S := Finset.univ.filter (fun k : Fin 6 => a k = 0)
  have hcard : S.card = 1 := by
    have hz : (S.card : ℤ) = 1 := by
      have : ∑ k : Fin 6, (a k + 1) = ∑ k ∈ S, (1 : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 6 => a k = 0)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => a k ≠ 0), (a k + 1) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have := (hb k).resolve_left (Finset.mem_filter.mp hk).2; omega
        rw [h0, add_zero]
        exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2]
      simp [Finset.sum_add_distrib] at this; linarith
    omega
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hcard
  refine ⟨i0, fun k => ?_⟩
  by_cases hk : k = i0
  · subst hk; rw [if_pos rfl]
    have hmem : k ∈ S := by rw [hi0]; exact Finset.mem_singleton_self k
    exact (Finset.mem_filter.mp hmem).2
  · rw [if_neg hk]
    have : k ∉ S := hi0 ▸ by simp [hk]
    have hne : a k ≠ 0 := fun h => this (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    exact (hb k).resolve_left hne

private lemma sum_sq_eq_three_neg_imp (a : Fin 6 → ℤ) (hs : ∑ i : Fin 6, a i = -3)
    (hsq : ∑ i : Fin 6, a i ^ 2 = 3) :
    ∃ x y z : Fin 6, x < y ∧ y < z ∧ ∀ k : Fin 6, a k = if k = x ∨ k = y ∨ k = z then -1 else 0 := by
  have hb := sum_eq_card_of_bool_neg a (by linarith)
  let S := Finset.univ.filter (fun k : Fin 6 => a k = -1)
  have hcard : S.card = 3 := by
    have hz : (S.card : ℤ) = 3 := by
      have : ∑ k : Fin 6, a k = ∑ k ∈ S, (-1 : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 6 => a k = -1)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => a k ≠ -1), a k = 0 :=
          Finset.sum_eq_zero fun k hk => (hb k).resolve_right (Finset.mem_filter.mp hk).2
        rw [h0, add_zero]
        exact Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
      simp at this; linarith
    omega
  let l := S.sort (· ≤ ·)
  have hlen : l.length = 3 := by rw [Finset.length_sort, hcard]
  have hnd : l.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hpw := Finset.pairwise_sort S (· ≤ ·)
  match hl : l with
  | [x, y, z] =>
    change l.Pairwise (· ≤ ·) at hpw
    rw [hl] at hpw
    have hxy : x < y := lt_of_le_of_ne ((List.pairwise_cons.mp hpw).1 y List.mem_cons_self)
      (by intro h; simp [h] at hnd)
    have hyz : y < z := by
      have h1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 z List.mem_cons_self
      have h2 : y ≠ z := by intro h; simp [h] at hnd
      exact lt_of_le_of_ne h1 h2
    refine ⟨x, y, z, hxy, hyz, fun k => ?_⟩
    have hm : k ∈ S ↔ k = x ∨ k = y ∨ k = z := by
      rw [← Finset.mem_sort (· ≤ ·), show S.sort (· ≤ ·) = [x, y, z] from hl]; simp
    by_cases hk : k = x ∨ k = y ∨ k = z
    · rw [if_pos hk]; exact (Finset.mem_filter.mp (hm.mpr hk)).2
    · rw [if_neg hk]
      have hne : a k ≠ -1 := fun h => hk (hm.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
      exact (hb k).resolve_right hne
  | [] => simp [hl] at hlen
  | [_] => simp [hl] at hlen
  | [_, _] => simp [hl] at hlen
  | _ :: _ :: _ :: _ :: _ => simp [hl] at hlen

private lemma mem_lines27_iff (v : Fin 7 → ℤ) :
    v ∈ lines27 ↔ picDot v v = -1 ∧ picDot antiK v = 1 := by
  constructor
  · intro hv
    simp only [lines27, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hv
    have hak : ∀ k : Fin 6, antiK k.succ = -1 := fun k => by fin_cases k <;> rfl
    rcases hv with (⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩) | ⟨i, rfl⟩
    · have hs : ∑ k : Fin 6, excVec i k.succ * excVec i k.succ = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [excVec]
        · intro b _ hb; simp [excVec, Fin.succ_ne_zero, hb]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hka : ∑ k : Fin 6, antiK k.succ * excVec i k.succ = -1 := by
        rw [Finset.sum_eq_single i]
        · simp [hak, excVec, Fin.succ_ne_zero]
        · intro b _ hb; simp [excVec, Fin.succ_ne_zero, hb]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp only [picDot, hs, hka]
      have h0ne : (0 : Fin 7) ≠ i.succ := (Fin.succ_ne_zero i).symm
      have he0 : excVec i 0 = 0 := by simp [excVec, h0ne]
      have ha0 : antiK 0 = 3 := rfl
      rw [he0, ha0]; norm_num
    · have hne : i ≠ j := ne_of_lt hij
      have hs : ∑ k : Fin 6, lineVec i j k.succ * lineVec i j k.succ = 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 6 => k = i ∨ k = j)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => ¬ (k = i ∨ k = j)),
            lineVec i j k.succ * lineVec i j k.succ = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have := (Finset.mem_filter.mp hk).2
            simp [lineVec, Fin.succ_ne_zero, Fin.succ_inj, this]
        rw [h0, add_zero]
        have hf : Finset.univ.filter (fun k : Fin 6 => k = i ∨ k = j) = {i, j} := by ext k; simp
        rw [hf, Finset.sum_pair hne]; simp [lineVec, Fin.succ_ne_zero, Fin.succ_inj]
      have hka : ∑ k : Fin 6, antiK k.succ * lineVec i j k.succ = 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 6 => k = i ∨ k = j)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => ¬ (k = i ∨ k = j)),
            antiK k.succ * lineVec i j k.succ = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have := (Finset.mem_filter.mp hk).2
            simp [lineVec, Fin.succ_ne_zero, Fin.succ_inj, this]
        rw [h0, add_zero]
        have hf : Finset.univ.filter (fun k : Fin 6 => k = i ∨ k = j) = {i, j} := by ext k; simp
        rw [hf, Finset.sum_pair hne]; simp [hak, lineVec, Fin.succ_ne_zero, Fin.succ_inj]
      simp only [picDot, hs, hka]
      have hl0 : lineVec i j 0 = 1 := rfl
      have ha0 : antiK 0 = 3 := rfl
      rw [hl0, ha0]; norm_num
    · have hs : ∑ k : Fin 6, conicVec i k.succ * conicVec i k.succ = 5 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have : ∑ k ∈ Finset.univ.erase i, conicVec i k.succ * conicVec i k.succ =
            ∑ k ∈ Finset.univ.erase i, (1 : ℤ) :=
          Finset.sum_congr rfl fun k hk => by
            simp [conicVec, Fin.succ_ne_zero, Fin.succ_inj, (Finset.mem_erase.mp hk).1]
        rw [this]; simp [conicVec, Fin.succ_ne_zero, Fin.succ_inj]
      have hka : ∑ k : Fin 6, antiK k.succ * conicVec i k.succ = 5 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have : ∑ k ∈ Finset.univ.erase i, antiK k.succ * conicVec i k.succ =
            ∑ k ∈ Finset.univ.erase i, (1 : ℤ) :=
          Finset.sum_congr rfl fun k hk => by
            simp [hak, conicVec, Fin.succ_ne_zero, Fin.succ_inj, (Finset.mem_erase.mp hk).1]
        rw [this]; simp [hak, conicVec, Fin.succ_ne_zero, Fin.succ_inj]
      simp only [picDot, hs, hka]
      have hc0 : conicVec i 0 = 2 := rfl
      have ha0 : antiK 0 = 3 := rfl
      rw [hc0, ha0]; norm_num
  · rintro ⟨hvv, hkv⟩
    have hak : ∀ k : Fin 6, antiK k.succ = -1 := fun k => by fin_cases k <;> rfl
    have hsum : ∑ i : Fin 6, v i.succ = 1 - 3 * v 0 := by
      simp only [picDot, hak, neg_one_mul, Finset.sum_neg_distrib, sub_neg_eq_add] at hkv
      change 3 * v 0 + ∑ i : Fin 6, v i.succ = 1 at hkv
      linarith
    have hsq : ∑ i : Fin 6, v i.succ ^ 2 = v 0 ^ 2 + 1 := by
      simp only [picDot] at hvv
      have : ∑ i : Fin 6, v i.succ ^ 2 = ∑ i : Fin 6, v i.succ * v i.succ :=
        Finset.sum_congr rfl fun _ _ => sq _
      linarith
    have hcs := cs6 (fun i => v i.succ)
    rw [hsum, hsq] at hcs
    have hlo : 0 ≤ v 0 := by nlinarith
    have hhi : v 0 ≤ 2 := by nlinarith
    interval_cases hv0 : v 0
    · obtain ⟨i0, hi0⟩ := sum_sq_eq_one_imp (fun i => v i.succ) (by linarith) (by linarith)
      have hv : v = excVec i0 := by
        funext k; refine Fin.cases ?_ (fun i => ?_) k
        · simp [excVec, (Fin.succ_ne_zero i0).symm, hv0]
        · simpa [excVec, Fin.succ_ne_zero] using hi0 i
      rw [hv]; simp [lines27]
    · obtain ⟨i, j, hij, hij_eq⟩ := sum_sq_eq_two_neg_imp (fun i => v i.succ) (by linarith) (by linarith)
      have hv : v = lineVec i j := by
        funext k; refine Fin.cases ?_ (fun m => ?_) k
        · simpa [lineVec] using hv0
        · simpa [lineVec, Fin.succ_ne_zero] using hij_eq m
      rw [hv]; simp only [lines27, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      left; right; exact ⟨(i, j), hij, rfl⟩
    · obtain ⟨i0, hi0⟩ := sum_sq_eq_five_neg_imp (fun i => v i.succ) (by linarith) (by linarith)
      have hv : v = conicVec i0 := by
        funext k; refine Fin.cases ?_ (fun i => ?_) k
        · simpa [conicVec] using hv0
        · simpa [conicVec, Fin.succ_ne_zero] using hi0 i
      rw [hv]; simp [lines27]

private lemma mem_rootsE6_iff (α : Fin 7 → ℤ) :
    α ∈ rootsE6 ↔ picDot α α = -2 ∧ picDot antiK α = 0 := by
  have hak : ∀ k : Fin 6, antiK k.succ = -1 := fun k => by fin_cases k <;> rfl
  constructor
  · intro hα
    simp only [rootsE6, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with ((⟨⟨i, j⟩, hij, rfl⟩ | ⟨⟨a, b, c⟩, ⟨hab, hbc⟩, rfl⟩) |
        ⟨⟨a, b, c⟩, ⟨hab, hbc⟩, rfl⟩) | (rfl | rfl)
    · have hs : ∑ k : Fin 6, rootA i j k.succ * rootA i j k.succ = 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 6 => k = i ∨ k = j)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => ¬ (k = i ∨ k = j)),
            rootA i j k.succ * rootA i j k.succ = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hnk := (Finset.mem_filter.mp hk).2; push Not at hnk
            simp [rootA, Fin.succ_inj, hnk.1, hnk.2]
        rw [h0, add_zero, show Finset.univ.filter (fun k : Fin 6 => k = i ∨ k = j) = {i, j} by ext k; simp,
            Finset.sum_pair hij]; simp [rootA, Fin.succ_inj, hij, hij.symm]
      have hka : ∑ k : Fin 6, antiK k.succ * rootA i j k.succ = 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 6 => k = i ∨ k = j)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => ¬ (k = i ∨ k = j)),
            antiK k.succ * rootA i j k.succ = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hnk := (Finset.mem_filter.mp hk).2; push Not at hnk
            simp [rootA, Fin.succ_inj, hnk.1, hnk.2]
        rw [h0, add_zero, show Finset.univ.filter (fun k : Fin 6 => k = i ∨ k = j) = {i, j} by ext k; simp,
            Finset.sum_pair hij]; simp [hak, rootA, Fin.succ_inj, hij, hij.symm]
      simp only [picDot, hs, hka]
      have hr0 : rootA i j 0 = 0 := by
        simp [rootA, (Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm]
      have ha0 : antiK 0 = 3 := rfl
      rw [hr0, ha0]; norm_num
    · have hcard : ({a, b, c} : Finset (Fin 6)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hab, ne_of_lt (lt_trans hab hbc)]),
            Finset.card_pair (ne_of_lt hbc)]
      have hs : ∑ k : Fin 6, rootB 1 a b c k.succ * rootB 1 a b c k.succ = 3 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 6 => k ∈ ({a, b, c} : Finset (Fin 6)))]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => k ∉ ({a, b, c} : Finset (Fin 6))),
            rootB 1 a b c k.succ * rootB 1 a b c k.succ = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hnk : ¬ (k = a ∨ k = b ∨ k = c) := by
              simpa [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp hk).2
            push Not at hnk
            simp [rootB, Fin.succ_ne_zero, Fin.succ_inj, hnk.1, hnk.2.1, hnk.2.2]
        have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => k ∈ ({a, b, c} : Finset (Fin 6))),
            rootB 1 a b c k.succ * rootB 1 a b c k.succ = ∑ _ ∈ ({a, b, c} : Finset (Fin 6)), (1 : ℤ) := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          apply Finset.sum_congr rfl; intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          simp only [rootB, Fin.succ_ne_zero, Fin.succ_inj, ↓reduceIte, if_pos hk]; norm_num
        rw [h0, add_zero, h1]; simp [hcard]
      have hka : ∑ k : Fin 6, antiK k.succ * rootB 1 a b c k.succ = 3 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 6 => k ∈ ({a, b, c} : Finset (Fin 6)))]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => k ∉ ({a, b, c} : Finset (Fin 6))),
            antiK k.succ * rootB 1 a b c k.succ = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hnk : ¬ (k = a ∨ k = b ∨ k = c) := by
              simpa [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp hk).2
            push Not at hnk
            simp [rootB, Fin.succ_ne_zero, Fin.succ_inj, hnk.1, hnk.2.1, hnk.2.2]
        have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => k ∈ ({a, b, c} : Finset (Fin 6))),
            antiK k.succ * rootB 1 a b c k.succ = ∑ _ ∈ ({a, b, c} : Finset (Fin 6)), (1 : ℤ) := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          apply Finset.sum_congr rfl; intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          simp only [hak, rootB, Fin.succ_ne_zero, Fin.succ_inj, ↓reduceIte, if_pos hk]; norm_num
        rw [h0, add_zero, h1]; simp [hcard]
      simp only [picDot, hs, hka]
      have hr0 : rootB 1 a b c 0 = 1 := rfl
      have ha0 : antiK 0 = 3 := rfl
      rw [hr0, ha0]; norm_num
    · have hcard : ({a, b, c} : Finset (Fin 6)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hab, ne_of_lt (lt_trans hab hbc)]),
            Finset.card_pair (ne_of_lt hbc)]
      have hneg : rootB (-1) a b c = fun k => -rootB 1 a b c k := by
        funext k; dsimp [rootB]; split_ifs <;> ring
      have hpos : picDot (rootB 1 a b c) (rootB 1 a b c) = -2 ∧ picDot antiK (rootB 1 a b c) = 0 := by
        have hs : ∑ k : Fin 6, rootB 1 a b c k.succ * rootB 1 a b c k.succ = 3 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 6 => k ∈ ({a, b, c} : Finset (Fin 6)))]
          have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => k ∉ ({a, b, c} : Finset (Fin 6))),
              rootB 1 a b c k.succ * rootB 1 a b c k.succ = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hnk : ¬ (k = a ∨ k = b ∨ k = c) := by
                simpa [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp hk).2
              push Not at hnk
              simp [rootB, Fin.succ_ne_zero, Fin.succ_inj, hnk.1, hnk.2.1, hnk.2.2]
          have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => k ∈ ({a, b, c} : Finset (Fin 6))),
              rootB 1 a b c k.succ * rootB 1 a b c k.succ = ∑ _ ∈ ({a, b, c} : Finset (Fin 6)), (1 : ℤ) := by
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
            apply Finset.sum_congr rfl; intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            simp only [rootB, Fin.succ_ne_zero, Fin.succ_inj, ↓reduceIte, if_pos hk]; norm_num
          rw [h0, add_zero, h1]; simp [hcard]
        have hka : ∑ k : Fin 6, antiK k.succ * rootB 1 a b c k.succ = 3 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 6 => k ∈ ({a, b, c} : Finset (Fin 6)))]
          have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => k ∉ ({a, b, c} : Finset (Fin 6))),
              antiK k.succ * rootB 1 a b c k.succ = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hnk : ¬ (k = a ∨ k = b ∨ k = c) := by
                simpa [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp hk).2
              push Not at hnk
              simp [rootB, Fin.succ_ne_zero, Fin.succ_inj, hnk.1, hnk.2.1, hnk.2.2]
          have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => k ∈ ({a, b, c} : Finset (Fin 6))),
              antiK k.succ * rootB 1 a b c k.succ = ∑ _ ∈ ({a, b, c} : Finset (Fin 6)), (1 : ℤ) := by
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
            apply Finset.sum_congr rfl; intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            simp only [hak, rootB, Fin.succ_ne_zero, Fin.succ_inj, ↓reduceIte, if_pos hk]; norm_num
          rw [h0, add_zero, h1]; simp [hcard]
        simp only [picDot, hs, hka]
        have hr0 : rootB 1 a b c 0 = 1 := rfl
        have ha0 : antiK 0 = 3 := rfl
        rw [hr0, ha0]; norm_num
      rw [hneg]
      simp only [picDot, neg_mul_neg, mul_neg, Finset.sum_neg_distrib, neg_neg]
      have h1 : picDot (rootB 1 a b c) (rootB 1 a b c) = -2 := hpos.1
      have h2 : picDot antiK (rootB 1 a b c) = 0 := hpos.2
      simp only [picDot, rootB, Fin.succ_ne_zero, ↓reduceIte, one_mul, neg_mul, mul_neg, neg_neg,
        Fin.succ_inj, Finset.sum_neg_distrib] at h1 h2 ⊢
      exact ⟨by linarith [h1], by linarith [h2]⟩
    · simp only [picDot, rootC, Fin.succ_ne_zero, ↓reduceIte, hak, antiK]; decide
    · simp only [picDot, rootC, Fin.succ_ne_zero, ↓reduceIte, hak, antiK]; decide
  · rintro ⟨hαα, hkα⟩
    have hsum : ∑ i : Fin 6, α i.succ = -3 * α 0 := by
      simp only [picDot, hak, neg_one_mul, Finset.sum_neg_distrib, sub_neg_eq_add] at hkα
      change 3 * α 0 + ∑ i : Fin 6, α i.succ = 0 at hkα
      linarith
    have hsq : ∑ i : Fin 6, α i.succ ^ 2 = α 0 ^ 2 + 2 := by
      simp only [picDot] at hαα
      have : ∑ i : Fin 6, α i.succ ^ 2 = ∑ i : Fin 6, α i.succ * α i.succ :=
        Finset.sum_congr rfl fun _ _ => sq _
      linarith
    have hcs := cs6 (fun i => α i.succ)
    rw [hsum, hsq] at hcs
    have hlo : -2 ≤ α 0 := by nlinarith
    have hhi : α 0 ≤ 2 := by nlinarith
    interval_cases h0 : α 0
    · have hαeq : α = rootC (-1) := by
        have hpos : ∑ i : Fin 6, (α i.succ - 1) ^ 2 = 0 := by
          simp_rw [sub_sq, mul_one, one_pow]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum, hsq]
          norm_num
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hpos
        funext k; refine Fin.cases ?_ (fun i => ?_) k
        · simpa [rootC] using h0
        · have hi := hall i (Finset.mem_univ i); simp [rootC, Fin.succ_ne_zero]; nlinarith
      rw [hαeq]; simp [rootsE6]
    · obtain ⟨a, b, c, hab, hbc, heq⟩ := sum_sq_eq_three_neg_imp (fun i => -α i.succ)
        (by simp [Finset.sum_neg_distrib]; linarith) (by simp; linarith)
      have hαeq : α = rootB (-1) a b c := by
        funext k; refine Fin.cases ?_ (fun i => ?_) k
        · simpa [rootB] using h0
        · have := heq i; simp [rootB, Fin.succ_ne_zero]; split_ifs at this ⊢ <;> omega
      rw [hαeq]; simp only [rootsE6, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      left; right; exact ⟨(a, b, c), ⟨hab, hbc⟩, rfl⟩
    · have hb : ∀ i : Fin 6, α i.succ = 0 ∨ α i.succ = 1 ∨ α i.succ = -1 := by
        intro i
        have hle : α i.succ ^ 2 ≤ 2 := by
          have := Finset.single_le_sum (f := fun j : Fin 6 => α j.succ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          linarith
        have h1 : -1 ≤ α i.succ := by nlinarith
        have h2 : α i.succ ≤ 1 := by nlinarith
        omega
      let P := Finset.univ.filter (fun k : Fin 6 => α k.succ = 1)
      let N := Finset.univ.filter (fun k : Fin 6 => α k.succ = -1)
      have hdisj : Disjoint P N := Finset.disjoint_left.mpr fun k hp hn => by
        have h1 := (Finset.mem_filter.mp hp).2; have h2 := (Finset.mem_filter.mp hn).2; omega
      have hp_sub_n : (P.card : ℤ) - N.card = 0 := by
        have : ∑ k : Fin 6, α k.succ = (P.card : ℤ) - N.card := by
          rw [← Finset.sum_subset (Finset.subset_univ (P ∪ N))]
          · rw [Finset.sum_union hdisj]
            have h1 : ∑ k ∈ P, α k.succ = P.card := by
              have : ∑ k ∈ P, α k.succ = ∑ _ ∈ P, (1 : ℤ) :=
                Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
              rw [this]; simp
            have h2 : ∑ k ∈ N, α k.succ = -(N.card : ℤ) := by
              have : ∑ k ∈ N, α k.succ = ∑ _ ∈ N, (-1 : ℤ) :=
                Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
              rw [this]; simp
            rw [h1, h2]; ring
          · intro k _ hk; simp [P, N] at hk
            rcases hb k with hz | h1 | hm1
            · exact hz
            · exfalso; exact hk.1 h1
            · exfalso; exact hk.2 hm1
        linarith
      have hp_add_n : (P.card : ℤ) + N.card = 2 := by
        have : ∑ k : Fin 6, α k.succ ^ 2 = (P.card : ℤ) + N.card := by
          rw [← Finset.sum_subset (Finset.subset_univ (P ∪ N))]
          · rw [Finset.sum_union hdisj]
            have h1 : ∑ k ∈ P, α k.succ ^ 2 = P.card := by
              have : ∑ k ∈ P, α k.succ ^ 2 = ∑ _ ∈ P, (1 : ℤ) :=
                Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2]
              rw [this]; simp
            have h2 : ∑ k ∈ N, α k.succ ^ 2 = N.card := by
              have : ∑ k ∈ N, α k.succ ^ 2 = ∑ _ ∈ N, (1 : ℤ) :=
                Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2]
              rw [this]; simp
            rw [h1, h2]
          · intro k _ hk; simp [P, N] at hk
            rcases hb k with hz | h1 | hm1
            · simp [hz]
            · exfalso; exact hk.1 h1
            · exfalso; exact hk.2 hm1
        linarith
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : P.card = 1)
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (by omega : N.card = 1)
      have hij : i ≠ j := fun h => Finset.disjoint_left.mp hdisj
        (hi ▸ Finset.mem_singleton_self i) (h ▸ hj ▸ Finset.mem_singleton_self j)
      have hαeq : α = rootA i j := by
        funext k; refine Fin.cases ?_ (fun m => ?_) k
        · simp [rootA, (Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm, h0]
        · by_cases hmi : m = i
          · subst hmi; simp [rootA]
            have hmP : m ∈ P := by rw [hi]; exact Finset.mem_singleton_self m
            exact (Finset.mem_filter.mp hmP).2
          · by_cases hmj : m = j
            · subst hmj; simp [rootA, hij.symm]
              have hmN : m ∈ N := by rw [hj]; exact Finset.mem_singleton_self m
              exact (Finset.mem_filter.mp hmN).2
            · simp [rootA, hmi, hmj]
              have hnp : m ∉ P := hi ▸ by simp [hmi]
              have hnn : m ∉ N := hj ▸ by simp [hmj]
              rcases hb m with hz | h1 | hm1
              · exact hz
              · exfalso; exact hnp (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h1⟩)
              · exfalso; exact hnn (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm1⟩)
      rw [hαeq]; simp only [rootsE6, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      left; left; left; exact ⟨(i, j), hij, rfl⟩
    · obtain ⟨a, b, c, hab, hbc, heq⟩ := sum_sq_eq_three_neg_imp (fun i => α i.succ)
        (by linarith) (by linarith)
      have hαeq : α = rootB 1 a b c := by
        funext k; refine Fin.cases ?_ (fun i => ?_) k
        · simpa [rootB] using h0
        · simpa [rootB, Fin.succ_ne_zero] using heq i
      rw [hαeq]; simp only [rootsE6, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      left; left; right; exact ⟨(a, b, c), ⟨hab, hbc⟩, rfl⟩
    · have hαeq : α = rootC 1 := by
        have hpos : ∑ i : Fin 6, (α i.succ + 1) ^ 2 = 0 := by
          simp_rw [add_sq, mul_one, one_pow]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum, hsq]
          norm_num
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hpos
        funext k; refine Fin.cases ?_ (fun i => ?_) k
        · simpa [rootC] using h0
        · have hi := hall i (Finset.mem_univ i); simp [rootC, Fin.succ_ne_zero]; nlinarith
      rw [hαeq]; simp [rootsE6]

private lemma picDot_symm (u v : Fin 7 → ℤ) : picDot u v = picDot v u := by
  simp only [picDot, mul_comm]

private lemma picDot_add_left (u v w : Fin 7 → ℤ) :
    picDot (fun k => u k + v k) w = picDot u w + picDot v w := by
  simp only [picDot, add_mul, Finset.sum_add_distrib]; ring

private lemma picDot_add_right (u v w : Fin 7 → ℤ) :
    picDot u (fun k => v k + w k) = picDot u v + picDot u w := by
  rw [picDot_symm, picDot_add_left, picDot_symm v u, picDot_symm w u]

private lemma picDot_sub_left (u v w : Fin 7 → ℤ) :
    picDot (fun k => u k - v k) w = picDot u w - picDot v w := by
  simp only [picDot, sub_mul, Finset.sum_sub_distrib]; ring

private lemma picDot_sub_right (u v w : Fin 7 → ℤ) :
    picDot u (fun k => v k - w k) = picDot u v - picDot u w := by
  rw [picDot_symm, picDot_sub_left, picDot_symm v u, picDot_symm w u]

private lemma picDot_smul_left (c : ℤ) (u v : Fin 7 → ℤ) :
    picDot (fun k => c * u k) v = c * picDot u v := by
  simp only [picDot, mul_assoc, ← Finset.mul_sum]; ring

private lemma picDot_smul_right (c : ℤ) (u v : Fin 7 → ℤ) :
    picDot u (fun k => c * v k) = c * picDot u v := by
  rw [picDot_symm, picDot_smul_left, picDot_symm]

private lemma lines27_card : lines27.card = 27 := by
  have hexc_inj : Function.Injective excVec := fun i j h => by
    have := congrFun h i.succ; simp [excVec] at this; exact this
  have hcon_inj : Function.Injective conicVec := fun i j h => by
    have := congrFun h i.succ; simp [conicVec, Fin.succ_ne_zero] at this; exact this
  have hlin_inj : Set.InjOn (fun p : Fin 6 × Fin 6 => lineVec p.1 p.2)
      {p | p.1 < p.2} := by
    rintro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 hEq
    simp only [Set.mem_ofPred_eq] at h1 h2
    have hm : ∀ k : Fin 6, (k = i1 ∨ k = j1) ↔ (k = i2 ∨ k = j2) := fun k => by
      have := congrFun hEq k.succ; simp [lineVec, Fin.succ_ne_zero] at this
      constructor <;> intro hk <;> by_contra hc <;> simp [hk, hc] at this
    have hi1 := (hm i1).mp (Or.inl rfl)
    have hj1 := (hm j1).mp (Or.inr rfl)
    have hi2 := (hm i2).mpr (Or.inl rfl)
    rcases hi1 with rfl | rfl <;> rcases hj1 with rfl | rfl
    · exfalso; exact lt_irrefl _ h1
    · rfl
    · rcases hi2 with h3 | h3 <;> omega
    · exfalso; exact lt_irrefl _ h1
  have hdis12 : Disjoint (Finset.univ.image excVec)
      (((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 < p.2)).image
        (fun p => lineVec p.1 p.2)) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 => by
      rcases Finset.mem_image.mp hv1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨p, _, hp⟩
      have := congrFun hp 0; simp [excVec, lineVec, (Fin.succ_ne_zero i).symm] at this
  have hdis13 : Disjoint (Finset.univ.image excVec) (Finset.univ.image conicVec) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 => by
      rcases Finset.mem_image.mp hv1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨j, _, hj⟩
      have := congrFun hj 0; simp [excVec, conicVec, (Fin.succ_ne_zero i).symm] at this
  have hdis23 : Disjoint (((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 < p.2)).image
        (fun p => lineVec p.1 p.2)) (Finset.univ.image conicVec) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 => by
      rcases Finset.mem_image.mp hv1 with ⟨p, _, hp⟩
      rcases Finset.mem_image.mp hv2 with ⟨j, _, hj⟩
      have := congrFun (hp.trans hj.symm) 0; simp [lineVec, conicVec] at this
  have hc2 : ((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 < p.2)).card = 15 := by
    decide
  unfold lines27
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis13, hdis23⟩),
      Finset.card_union_of_disjoint hdis12,
      Finset.card_image_of_injective _ hexc_inj,
      Finset.card_image_of_injOn (hlin_inj.mono fun p hp => by simpa using hp),
      Finset.card_image_of_injective _ hcon_inj,
      hc2]
  simp

private lemma rootsE6_card : rootsE6.card = 72 := by
  have hA_inj : Set.InjOn (fun p : Fin 6 × Fin 6 => rootA p.1 p.2) {p | p.1 ≠ p.2} := by
    rintro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 hEq
    simp only [Set.mem_ofPred_eq] at h1 h2
    have hpos := congrFun hEq i1.succ
    have hneg := congrFun hEq j1.succ
    simp [rootA, h1, h1.symm] at hpos hneg
    have hi : i1 = i2 := by by_contra h; simp [h] at hpos; split_ifs at hpos <;> norm_num at hpos
    have hj : j1 = j2 := by subst hi; by_contra h; simp [h, h1.symm] at hneg
    exact Prod.ext hi hj
  have hB_inj : ∀ s : ℤ, s ≠ 0 →
      Set.InjOn (fun p : Fin 6 × Fin 6 × Fin 6 => rootB s p.1 p.2.1 p.2.2)
        {p | p.1 < p.2.1 ∧ p.2.1 < p.2.2} := by
    intro s hs; rintro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 hEq
    simp only [Set.mem_ofPred_eq] at h1 h2
    have hm : ∀ k : Fin 6, (k = a1 ∨ k = b1 ∨ k = c1) ↔ (k = a2 ∨ k = b2 ∨ k = c2) := fun k => by
      have hk := congrFun hEq k.succ; simp [rootB, Fin.succ_ne_zero] at hk
      by_cases h1' : k = a1 ∨ k = b1 ∨ k = c1 <;> by_cases h2' : k = a2 ∨ k = b2 ∨ k = c2 <;>
        simp [h1', h2', hs] at hk ⊢
    have hset : ({a1, b1, c1} : Finset (Fin 6)) = {a2, b2, c2} := by ext k; simpa using hm k
    have ha : a1 = a2 := by
      have h1a : a1 ∈ ({a2, b2, c2} : Finset _) := hset ▸ by simp
      have h2a : a2 ∈ ({a1, b1, c1} : Finset _) := hset.symm ▸ by simp
      simp at h1a h2a; omega
    subst ha
    have hbc : ({b1, c1} : Finset (Fin 6)) = {b2, c2} := by
      ext k; have := Finset.ext_iff.mp hset k
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      constructor <;> intro hk
      · have hne : k ≠ a1 := by rcases hk with rfl | rfl <;> omega
        exact (this.mp (Or.inr hk)).resolve_left hne
      · have hne : k ≠ a1 := by rcases hk with rfl | rfl <;> omega
        exact (this.mpr (Or.inr hk)).resolve_left hne
    have hb : b1 = b2 := by
      have h1b : b1 ∈ ({b2, c2} : Finset _) := hbc ▸ by simp
      have h2b : b2 ∈ ({b1, c1} : Finset _) := hbc.symm ▸ by simp
      simp at h1b h2b; omega
    subst hb
    have hc : c1 = c2 := by
      have : c1 ∈ ({b1, c2} : Finset _) := hbc ▸ by simp
      simp at this; rcases this with rfl | rfl
      · omega
      · rfl
    exact Prod.ext rfl (Prod.ext rfl hc)
  have h0_val : ∀ (α : Fin 7 → ℤ),
      (α ∈ (((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 ≠ p.2)).image (fun p => rootA p.1 p.2)) → α 0 = 0) ∧
      (α ∈ (((Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6)).filter (fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2)).image (fun p => rootB 1 p.1 p.2.1 p.2.2)) → α 0 = 1) ∧
      (α ∈ (((Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6)).filter (fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2)).image (fun p => rootB (-1) p.1 p.2.1 p.2.2)) → α 0 = -1) := by
    intro α; refine ⟨?_, ?_, ?_⟩
    · intro h; rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩
      simp [rootA, (Fin.succ_ne_zero p.1).symm, (Fin.succ_ne_zero p.2).symm]
    · intro h; rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; simp [rootB]
    · intro h; rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; simp [rootB]
  have hcA : ((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 ≠ p.2)).card = 30 := by decide
  have hcB : ((Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6)).filter (fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2)).card = 20 := by decide
  have hcC : ({rootC 1, rootC (-1)} : Finset (Fin 7 → ℤ)).card = 2 := by
    rw [Finset.card_pair]; intro h; have := congrFun h 0; simp [rootC] at this
  unfold rootsE6
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_image_of_injOn (hA_inj.mono fun p hp => by simpa using hp),
      Finset.card_image_of_injOn ((hB_inj 1 (by norm_num)).mono fun p hp => by simpa using hp),
      Finset.card_image_of_injOn ((hB_inj (-1) (by norm_num)).mono fun p hp => by simpa using hp),
      hcA, hcB, hcC]
  · exact Finset.disjoint_left.mpr fun α h1 h2 => by
      have := (h0_val α).1 h1; have := (h0_val α).2.1 h2; omega
  · exact Finset.disjoint_left.mpr fun α h1 h2 => by
      have h20 := (h0_val α).2.2 h2
      rcases Finset.mem_union.mp h1 with ha | hb
      · have := (h0_val α).1 ha; omega
      · have := (h0_val α).2.1 hb; omega
  · exact Finset.disjoint_left.mpr fun α h1 h2 => by
      have h20 : α 0 = 2 ∨ α 0 = -2 := by
        simp at h2; rcases h2 with rfl | rfl <;> simp [rootC]
      rcases Finset.mem_union.mp h1 with h12 | h3
      · rcases Finset.mem_union.mp h12 with ha | hb
        · have := (h0_val α).1 ha; omega
        · have := (h0_val α).2.1 hb; omega
      · have := (h0_val α).2.2 h3; omega

private lemma hdot_ee (i j : Fin 6) : picDot (excVec i) (excVec j) = if i = j then -1 else 0 := by
  simp only [picDot, excVec, Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_sub, Fin.succ_inj,
    (Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [h]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma hdot_el (i a b : Fin 6) :
    picDot (excVec i) (lineVec a b) = if i = a ∨ i = b then 1 else 0 := by
  simp only [picDot, excVec, lineVec, Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_sub, Fin.succ_inj,
    (Fin.succ_ne_zero i).symm]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = a ∨ i = b <;> simp [h]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma hdot_ec (i j : Fin 6) :
    picDot (excVec i) (conicVec j) = if i = j then 0 else 1 := by
  simp only [picDot, excVec, conicVec, Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_sub, Fin.succ_inj,
    (Fin.succ_ne_zero i).symm]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [h]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma hdot_ll (a b c d : Fin 6) :
    picDot (lineVec a b) (lineVec c d) =
      1 - (({a, b} : Finset (Fin 6)) ∩ {c, d}).card := by
  simp only [picDot, lineVec, Fin.succ_ne_zero, ↓reduceIte, one_mul, Fin.succ_inj]
  have hs : ∑ k : Fin 6, (if k = a ∨ k = b then (-1 : ℤ) else 0) *
      (if k = c ∨ k = d then (-1 : ℤ) else 0) =
      (({a, b} : Finset (Fin 6)) ∩ {c, d}).card := by
    have : ∑ k : Fin 6, (if k = a ∨ k = b then (-1 : ℤ) else 0) *
        (if k = c ∨ k = d then (-1 : ℤ) else 0) =
        ∑ k ∈ ({a, b} : Finset (Fin 6)) ∩ {c, d}, (1 : ℤ) := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · apply Finset.sum_congr rfl; intro k hk
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hk
        simp [hk.1, hk.2]
      · intro k _ hk; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hk
        by_cases h1 : k = a ∨ k = b <;> by_cases h2 : k = c ∨ k = d <;> simp_all
    rw [this]; simp
  rw [hs]

private lemma hdot_lc (a b j : Fin 6) (hab : a < b) :
    picDot (lineVec a b) (conicVec j) = if j = a ∨ j = b then 1 else 0 := by
  simp only [picDot, lineVec, conicVec, Fin.succ_ne_zero, ↓reduceIte, one_mul, Fin.succ_inj]
  have hs : ∑ k : Fin 6, (if k = a ∨ k = b then (-1 : ℤ) else 0) *
      (if k = j then 0 else (-1 : ℤ)) =
      if j = a ∨ j = b then 1 else 2 := by
    have hf : Finset.univ.filter (fun k : Fin 6 => k = a ∨ k = b) = {a, b} := by ext k; simp
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 6 => k = a ∨ k = b)]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => ¬ (k = a ∨ k = b)),
        (if k = a ∨ k = b then (-1 : ℤ) else 0) * (if k = j then 0 else -1) = 0 :=
      Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
    rw [h0, add_zero, hf, Finset.sum_pair (ne_of_lt hab)]
    by_cases hja : j = a
    · subst hja; simp [ne_of_lt hab, ne_of_gt hab]
    · by_cases hjb : j = b
      · subst hjb; simp [ne_of_lt hab]
      · simp [hja, hjb, Ne.symm hja, Ne.symm hjb]
  rw [hs]; split_ifs <;> norm_num

private lemma hdot_cc (i j : Fin 6) : picDot (conicVec i) (conicVec j) = if i = j then -1 else 0 := by
  simp only [picDot, conicVec, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
  by_cases hij : i = j
  · subst hij
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : ∑ k ∈ Finset.univ.erase i, (if k = i then (0 : ℤ) else -1) * (if k = i then 0 else -1) = 5 := by
      have : ∑ k ∈ Finset.univ.erase i, (if k = i then (0 : ℤ) else -1) * (if k = i then 0 else -1) =
          ∑ _ ∈ Finset.univ.erase i, (1 : ℤ) :=
        Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
      rw [this]; simp
    rw [this]; simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : ∑ k ∈ Finset.univ.erase i, (if k = i then (0 : ℤ) else -1) * (if k = j then 0 else -1) = 4 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
          (if k = i then (0 : ℤ) else -1) * (if k = j then 0 else -1) = 4 := by
        have : ∑ k ∈ (Finset.univ.erase i).erase j,
            (if k = i then (0 : ℤ) else -1) * (if k = j then 0 else -1) =
            ∑ _ ∈ (Finset.univ.erase i).erase j, (1 : ℤ) :=
          Finset.sum_congr rfl fun k hk => by
            have h1 := (Finset.mem_erase.mp hk).1
            have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [h1, h2]
        rw [this]; simp [Finset.card_erase_of_mem, Finset.mem_erase, Ne.symm hij]
      rw [hrest]; simp [Ne.symm hij]
    rw [this]; simp [hij]

private lemma lineVec_injOn {P : Fin 6 × Fin 6 → Prop} (hP : ∀ p, P p → p.1 < p.2) :
    Set.InjOn (fun p : Fin 6 × Fin 6 => lineVec p.1 p.2) {p | P p} := by
  rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hEq
  have lt1 := hP (a1, b1) h1
  have lt2 := hP (a2, b2) h2
  have hm : ∀ k : Fin 6, (k = a1 ∨ k = b1) ↔ (k = a2 ∨ k = b2) := fun k => by
    have := congrFun hEq k.succ; simp [lineVec, Fin.succ_ne_zero] at this
    constructor <;> intro hk <;> by_contra hc <;> simp [hk, hc] at this
  have ha1 := (hm a1).mp (Or.inl rfl); have hb1 := (hm b1).mp (Or.inr rfl)
  have ha2 := (hm a2).mpr (Or.inl rfl)
  rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
  · exfalso; exact lt_irrefl _ lt1
  · rfl
  · exfalso; exact lt_irrefl _ (lt_trans lt1 lt2)
  · exfalso; exact lt_irrefl _ lt1

private lemma excVec_inj : Function.Injective excVec := fun i j h => by
  have := congrFun h i.succ; simp [excVec] at this; exact this

private lemma conicVec_inj : Function.Injective conicVec := fun i j h => by
  have := congrFun h i.succ; simp [conicVec, Fin.succ_ne_zero] at this; exact this

private lemma lines27_dot_eq_zero_or_one (u v : Fin 7 → ℤ)
    (hu : u ∈ lines27) (hv : v ∈ lines27) (hne : u ≠ v) :
    picDot u v = 0 ∨ picDot u v = 1 := by
  simp only [lines27, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_filter] at hu hv
  rcases hu with (⟨i, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩) | ⟨i, rfl⟩ <;>
    rcases hv with (⟨j, rfl⟩ | ⟨⟨c, d⟩, hcd, rfl⟩) | ⟨j, rfl⟩
  · rw [hdot_ee, if_neg (fun h => hne (by subst h; rfl))]; left; rfl
  · rw [hdot_el]; split_ifs <;> simp
  · rw [hdot_ec]; split_ifs <;> simp
  · rw [picDot_symm, hdot_el]; split_ifs <;> simp
  · rw [hdot_ll]
    have hle : (({a, b} : Finset (Fin 6)) ∩ {c, d}).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hsub1 : ({a, b} : Finset (Fin 6)) ∩ {c, d} ⊆ {a, b} := Finset.inter_subset_left
      have hsub2 : ({a, b} : Finset (Fin 6)) ∩ {c, d} ⊆ {c, d} := Finset.inter_subset_right
      have hc1 : ({a, b} : Finset (Fin 6)).card = 2 := Finset.card_pair (ne_of_lt hab)
      have hc2 : ({c, d} : Finset (Fin 6)).card = 2 := Finset.card_pair (ne_of_lt hcd)
      have he1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
      have he2 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
      have hpair : ({a, b} : Finset (Fin 6)) = {c, d} := he1.symm.trans he2
      apply hne
      have hme : ∀ k : Fin 6, (k = a ∨ k = b) ↔ (k = c ∨ k = d) := fun k => by
        simpa using Finset.ext_iff.mp hpair k
      funext k; refine Fin.cases rfl (fun m => ?_) k
      simp [lineVec, Fin.succ_ne_zero, hme m]
    have hcard_le : (({a, b} : Finset (Fin 6)) ∩ {c, d}).card ≤ 1 := hle
    by_cases hc : (({a, b} : Finset (Fin 6)) ∩ {c, d}).card = 0
    · exact Or.inr (by simp [hc])
    · have hc1 : (({a, b} : Finset (Fin 6)) ∩ {c, d}).card = 1 := by omega
      exact Or.inl (by simp [hc1])
  · rw [hdot_lc a b j hab]; split_ifs <;> simp
  · rw [picDot_symm, hdot_ec]; split_ifs <;> simp
  · rw [picDot_symm, hdot_lc c d i hcd]; split_ifs <;> simp
  · rw [hdot_cc, if_neg (fun h => hne (by subst h; rfl))]; left; rfl

private lemma deg_lines27 (u : Fin 7 → ℤ) (hu : u ∈ lines27) :
    ((lines27.erase u).filter (fun v => picDot u v = 1)).card = 10 ∧
    ((lines27.erase u).filter (fun v => picDot u v = 0)).card = 16 := by
  have hcnt10 : ((lines27.erase u).filter (fun v => picDot u v = 1)).card = 10 := by
    simp only [lines27, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hu
    rcases hu with (⟨i, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩) | ⟨i, rfl⟩
    · have htot : ((lines27.erase (excVec i)).filter (fun v => picDot (excVec i) v = 1)) =
          (((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 < p.2 ∧ (i = p.1 ∨ i = p.2))).image
            (fun p => lineVec p.1 p.2)) ∪
          ((Finset.univ.erase i).image conicVec) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, lines27]
        constructor
        · rintro ⟨⟨hne, (⟨j, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩) | ⟨j, rfl⟩⟩, h1⟩
          · rw [hdot_ee] at h1; split_ifs at h1 <;> norm_num at h1
          · rw [hdot_el] at h1; left
            exact ⟨(a, b), ⟨hab, by by_contra hc; simp [hc] at h1⟩, rfl⟩
          · rw [hdot_ec] at h1; right
            exact ⟨j, ⟨fun h => by rw [h] at h1; simp at h1, trivial⟩, rfl⟩
        · rintro (⟨⟨a, b⟩, ⟨hab, hmem⟩, rfl⟩ | ⟨j, hne, rfl⟩)
          · refine ⟨⟨fun h => by have := congrFun h 0; simp [excVec, lineVec, (Fin.succ_ne_zero i).symm] at this,
              Or.inl (Or.inr ⟨(a, b), hab, rfl⟩)⟩, ?_⟩
            rw [hdot_el, if_pos hmem]
          · refine ⟨⟨fun h => by have := congrFun h 0; simp [excVec, conicVec, (Fin.succ_ne_zero i).symm] at this,
              Or.inr ⟨j, rfl⟩⟩, ?_⟩
            rw [hdot_ec, if_neg (Ne.symm hne.1)]
      rw [htot, Finset.card_union_of_disjoint]
      · have hinj : Set.InjOn (fun p : Fin 6 × Fin 6 => lineVec p.1 p.2)
            ↑((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 < p.2 ∧ (i = p.1 ∨ i = p.2))) :=
          fun p1 h1 p2 h2 heq => lineVec_injOn (P := fun p => p.1 < p.2) (fun _ h => h)
            (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1 heq
        rw [Finset.card_image_of_injOn hinj, Finset.card_image_of_injective _ conicVec_inj]
        have hc5 : ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
            (fun p => p.1 < p.2 ∧ (i = p.1 ∨ i = p.2))).card = 5 := by fin_cases i <;> decide
        simp [hc5]
      · exact Finset.disjoint_left.mpr fun v h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨p, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
          have := congrFun hj 0; simp [lineVec, conicVec] at this
    · let S1 := (({a, b} : Finset (Fin 6))).image excVec
      let S2 := ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
        (fun p => p.1 < p.2 ∧ Disjoint ({a, b} : Finset (Fin 6)) {p.1, p.2})).image
          (fun p => lineVec p.1 p.2)
      let S3 := (({a, b} : Finset (Fin 6))).image conicVec
      have htot : ((lines27.erase (lineVec a b)).filter (fun v => picDot (lineVec a b) v = 1)) =
          S1 ∪ S2 ∪ S3 := by
        ext v; simp only [S1, S2, S3, Finset.mem_filter, Finset.mem_erase, Finset.mem_union,
          Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, lines27]
        constructor
        · rintro ⟨⟨hne, (⟨j, rfl⟩ | ⟨⟨c, d⟩, hcd, rfl⟩) | ⟨j, rfl⟩⟩, h1⟩
          · rw [picDot_symm, hdot_el] at h1; left; left
            exact ⟨j, by by_contra hc; simp [hc] at h1, rfl⟩
          · rw [hdot_ll] at h1; left; right
            have h0 : (({a, b} : Finset (Fin 6)) ∩ {c, d}).card = 0 := by
              exact_mod_cast (by linarith : ((({a, b} : Finset (Fin 6)) ∩ {c, d}).card : ℤ) = 0)
            exact ⟨(c, d), ⟨hcd, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)⟩, rfl⟩
          · rw [hdot_lc a b j hab] at h1; right
            exact ⟨j, by by_contra hc; simp [hc] at h1, rfl⟩
        · rintro ((⟨j, hj, rfl⟩ | ⟨⟨c, d⟩, ⟨hcd, hdis⟩, rfl⟩) | ⟨j, hj, rfl⟩)
          · refine ⟨⟨fun h => by have := congrFun h 0; simp [excVec, lineVec, (Fin.succ_ne_zero j).symm] at this,
              Or.inl (Or.inl ⟨j, rfl⟩)⟩, ?_⟩
            rw [picDot_symm, hdot_el, if_pos hj]
          · have hne_ab : lineVec c d ≠ lineVec a b := fun h => by
              have := congrFun h c.succ; simp [lineVec, Fin.succ_ne_zero] at this
              have hcm : c ∈ ({a, b} : Finset (Fin 6)) := by
                by_contra hc; simp at hc; simp [hc] at this
              exact Finset.disjoint_left.mp hdis hcm (by simp)
            refine ⟨⟨hne_ab, Or.inl (Or.inr ⟨(c, d), hcd, rfl⟩)⟩, ?_⟩
            rw [hdot_ll, Finset.disjoint_iff_inter_eq_empty.mp hdis]; simp
          · refine ⟨⟨fun h => by have := congrFun h 0; simp [lineVec, conicVec] at this,
              Or.inr ⟨j, rfl⟩⟩, ?_⟩
            rw [hdot_lc a b j hab, if_pos hj]
      have h0_s1 : ∀ v ∈ S1, v 0 = 0 := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩; simp [excVec, (Fin.succ_ne_zero j).symm]
      have h0_s2 : ∀ v ∈ S2, v 0 = 1 := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨p, _, rfl⟩; simp [lineVec]
      have h0_s3 : ∀ v ∈ S3, v 0 = 2 := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩; simp [conicVec]
      rw [htot, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · have hc6 : ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
            (fun p => p.1 < p.2 ∧ Disjoint ({a, b} : Finset (Fin 6)) {p.1, p.2})).card = 6 := by
          fin_cases a <;> fin_cases b <;> first | contradiction | decide
        have hinj : Set.InjOn (fun p : Fin 6 × Fin 6 => lineVec p.1 p.2)
            ↑((Finset.univ : Finset (Fin 6 × Fin 6)).filter
              (fun p => p.1 < p.2 ∧ Disjoint ({a, b} : Finset (Fin 6)) {p.1, p.2})) :=
          fun p1 h1 p2 h2 heq => lineVec_injOn (P := fun p => p.1 < p.2) (fun _ h => h)
            (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1 heq
        rw [Finset.card_image_of_injective _ excVec_inj,
            Finset.card_image_of_injOn hinj,
            Finset.card_image_of_injective _ conicVec_inj,
            Finset.card_pair (ne_of_lt hab), hc6]
      · exact Finset.disjoint_left.mpr fun v h1 h2 => by
          have := h0_s1 v h1; have := h0_s2 v h2; omega
      · exact Finset.disjoint_left.mpr fun v h12 h3 => by
          have h30 := h0_s3 v h3
          rcases Finset.mem_union.mp h12 with h1 | h2
          · have := h0_s1 v h1; omega
          · have := h0_s2 v h2; omega
    · have htot : ((lines27.erase (conicVec i)).filter (fun v => picDot (conicVec i) v = 1)) =
          ((Finset.univ.erase i).image excVec) ∪
          (((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 < p.2 ∧ (i = p.1 ∨ i = p.2))).image
            (fun p => lineVec p.1 p.2)) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, lines27]
        constructor
        · rintro ⟨⟨hne, (⟨j, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩) | ⟨j, rfl⟩⟩, h1⟩
          · rw [picDot_symm, hdot_ec] at h1; left
            exact ⟨j, ⟨fun h => by rw [h] at h1; simp at h1, trivial⟩, rfl⟩
          · rw [picDot_symm, hdot_lc a b i hab] at h1; right
            exact ⟨(a, b), ⟨hab, by by_contra hc; simp [hc] at h1⟩, rfl⟩
          · rw [hdot_cc] at h1; split_ifs at h1 <;> norm_num at h1
        · rintro (⟨j, hne, rfl⟩ | ⟨⟨a, b⟩, ⟨hab, hmem⟩, rfl⟩)
          · refine ⟨⟨fun h => by have := congrFun h 0; simp [excVec, conicVec, (Fin.succ_ne_zero j).symm] at this,
              Or.inl (Or.inl ⟨j, rfl⟩)⟩, ?_⟩
            rw [picDot_symm, hdot_ec, if_neg hne.1]
          · refine ⟨⟨fun h => by have := congrFun h 0; simp [lineVec, conicVec] at this,
              Or.inl (Or.inr ⟨(a, b), hab, rfl⟩)⟩, ?_⟩
            rw [picDot_symm, hdot_lc a b i hab, if_pos hmem]
      rw [htot, Finset.card_union_of_disjoint]
      · have hinj : Set.InjOn (fun p : Fin 6 × Fin 6 => lineVec p.1 p.2)
            ↑((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 < p.2 ∧ (i = p.1 ∨ i = p.2))) :=
          fun p1 h1 p2 h2 heq => lineVec_injOn (P := fun p => p.1 < p.2) (fun _ h => h)
            (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1 heq
        rw [Finset.card_image_of_injective _ excVec_inj, Finset.card_image_of_injOn hinj]
        have hc5 : ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
            (fun p => p.1 < p.2 ∧ (i = p.1 ∨ i = p.2))).card = 5 := by fin_cases i <;> decide
        simp [hc5]
      · exact Finset.disjoint_left.mpr fun v h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨p, _, hp⟩
          have := congrFun hp 0; simp [excVec, lineVec, (Fin.succ_ne_zero j).symm] at this
  have hsum_part : ((lines27.erase u).filter (fun v => picDot u v = 1)).card +
      ((lines27.erase u).filter (fun v => picDot u v = 0)).card = 26 := by
    have hsub : ((lines27.erase u).filter (fun v => picDot u v = 1)) ∪
        ((lines27.erase u).filter (fun v => picDot u v = 0)) = lines27.erase u := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ⟨hne, hv⟩; rcases lines27_dot_eq_zero_or_one u v hu hv hne.symm with h0 | h1
        · exact Or.inr ⟨⟨hne, hv⟩, h0⟩
        · exact Or.inl ⟨⟨hne, hv⟩, h1⟩
    have hdisj : Disjoint ((lines27.erase u).filter (fun v => picDot u v = 1))
        ((lines27.erase u).filter (fun v => picDot u v = 0)) :=
      Finset.disjoint_left.mpr fun v h1 h0 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h0).2; omega
    rw [← Finset.card_union_of_disjoint hdisj, hsub, Finset.card_erase_of_mem hu, lines27_card]
  exact ⟨hcnt10, by omega⟩

private lemma picDot_antiK_self : picDot antiK antiK = 3 := by
  decide

private lemma tritangent_third (u v : Fin 7 → ℤ)
    (hu : u ∈ lines27) (hv : v ∈ lines27) (huv : picDot u v = 1) :
    let w : Fin 7 → ℤ := fun k => antiK k - u k - v k
    w ∈ lines27 ∧ w ≠ u ∧ w ≠ v ∧
    picDot u w = 1 ∧ picDot v w = 1 ∧
    (∀ w' ∈ lines27, (fun k => u k + v k + w' k) = antiK → w' = w) := by
  intro w
  have hu' := (mem_lines27_iff u).mp hu
  have hv' := (mem_lines27_iff v).mp hv
  have hww : picDot w w = -1 := by
    simp only [w]
    simp only [picDot_sub_left, picDot_sub_right, picDot_antiK_self, hu'.1, hv'.1, hu'.2, hv'.2,
      picDot_symm u antiK, picDot_symm v antiK, picDot_symm v u, huv]
    norm_num
  have hkw : picDot antiK w = 1 := by
    simp only [w]; rw [picDot_sub_right, picDot_sub_right, picDot_antiK_self, hu'.2, hv'.2]; norm_num
  have hw : w ∈ lines27 := (mem_lines27_iff w).mpr ⟨hww, hkw⟩
  have huw : picDot u w = 1 := by
    simp only [w]; rw [picDot_sub_right, picDot_sub_right, picDot_symm u antiK, hu'.2, hu'.1, huv]
    norm_num
  have hvw : picDot v w = 1 := by
    simp only [w]; rw [picDot_sub_right, picDot_sub_right, picDot_symm v antiK, hv'.2, picDot_symm v u, huv, hv'.1]
    norm_num
  have hwu : w ≠ u := fun h => by rw [h, hu'.1] at huw; norm_num at huw
  have hwv : w ≠ v := fun h => by rw [h, hv'.1] at hvw; norm_num at hvw
  refine ⟨hw, hwu, hwv, huw, hvw, fun w' _ hsum => ?_⟩
  funext k; have hk := congrFun hsum k; simp only [w]; linarith

private lemma tritangentPlanes_card_aux (L : Finset (Fin 7 → ℤ))
    (hL_card : L.card = 27)
    (hL_mem : ∀ v, v ∈ L ↔ picDot v v = -1 ∧ picDot antiK v = 1)
    (hL_deg : ∀ u ∈ L, ((L.erase u).filter (fun v => picDot u v = 1)).card = 10) :
    ((L.powersetCard 3).filter (fun T => ∑ x ∈ T, x = antiK)).card = 45 := by
  let TP := (L.powersetCard 3).filter (fun T => ∑ x ∈ T, x = antiK)
  let P := L.sigma (fun u => (L.erase u).filter (fun v => picDot u v = 1))
  let Q := TP.sigma (fun T => T.offDiag)
  have hP_card : P.card = 270 := by
    rw [Finset.card_sigma]
    have : ∑ u ∈ L, ((L.erase u).filter (fun v => picDot u v = 1)).card =
        ∑ _ ∈ L, 10 :=
      Finset.sum_congr rfl fun u hu => hL_deg u hu
    rw [this, Finset.sum_const, hL_card]; norm_num
  have hQ_card : Q.card = 6 * TP.card := by
    rw [Finset.card_sigma]
    have : ∑ T ∈ TP, T.offDiag.card = ∑ _ ∈ TP, 6 := by
      apply Finset.sum_congr rfl; intro T hT
      have hc : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
      rw [Finset.offDiag_card, hc]
    rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
  have hbij : P.card = Q.card := by
    refine Finset.card_bij
      (fun (p : Σ _ : Fin 7 → ℤ, Fin 7 → ℤ) _ =>
        (⟨{p.1, p.2, fun k => antiK k - p.1 k - p.2 k}, (p.1, p.2)⟩ :
          Σ _ : Finset (Fin 7 → ℤ), (Fin 7 → ℤ) × (Fin 7 → ℤ))) ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      have hu : u ∈ L := (Finset.mem_sigma.mp hp).1
      have hv_f := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
      have hne : v ≠ u := (Finset.mem_erase.mp hv_f.1).1
      have hv : v ∈ L := (Finset.mem_erase.mp hv_f.1).2
      have h1 : picDot u v = 1 := hv_f.2
      have hu' := (hL_mem u).mp hu
      have hv' := (hL_mem v).mp hv
      let w : Fin 7 → ℤ := fun k => antiK k - u k - v k
      have hww : picDot w w = -1 := by
        simp only [w, picDot_sub_left, picDot_sub_right, picDot_antiK_self, hu'.1, hv'.1,
          hu'.2, hv'.2, picDot_symm u antiK, picDot_symm v antiK, picDot_symm v u, h1]; norm_num
      have hkw : picDot antiK w = 1 := by
        simp only [w, picDot_sub_right, picDot_antiK_self, hu'.2, hv'.2]; norm_num
      have hw : w ∈ L := (hL_mem w).mpr ⟨hww, hkw⟩
      have huw : picDot u w = 1 := by
        simp only [w, picDot_sub_right, picDot_symm u antiK, hu'.2, hu'.1, h1]; norm_num
      have hvw : picDot v w = 1 := by
        simp only [w, picDot_sub_right, picDot_symm v antiK, hv'.2, picDot_symm v u, h1, hv'.1]; norm_num
      have hwu : w ≠ u := fun h => by rw [h, hu'.1] at huw; norm_num at huw
      have hwv : w ≠ v := fun h => by rw [h, hv'.1] at hvw; norm_num at hvw
      have hT_card : ({u, v, w} : Finset (Fin 7 → ℤ)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne.symm, hwu.symm]),
            Finset.card_pair hwv.symm]
      have hT_sum : ∑ x ∈ ({u, v, w} : Finset (Fin 7 → ℤ)), x = antiK := by
        rw [Finset.sum_insert (by simp [hne.symm, hwu.symm]),
            Finset.sum_pair hwv.symm]
        funext k; simp [w]
      have hT_mem : ({u, v, w} : Finset (Fin 7 → ℤ)) ∈ TP :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> [exact hu; exact hv; exact hw],
          hT_card⟩, hT_sum⟩
      exact Finset.mem_sigma.mpr ⟨hT_mem, Finset.mem_offDiag.mpr ⟨by simp, by simp, hne.symm⟩⟩
    · rintro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
      have h2 : (u1, v1) = (u2, v2) := congrArg Sigma.snd h
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      rfl
    · rintro ⟨T, ⟨u, v⟩⟩ hQ
      have hT := Finset.mem_sigma.mp hQ
      have hT_sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT.1).1).1
      have hT_card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT.1).1).2
      have hT_sum := (Finset.mem_filter.mp hT.1).2
      have huv_off := Finset.mem_offDiag.mp hT.2
      have hu : u ∈ L := hT_sub huv_off.1
      have hv : v ∈ L := hT_sub huv_off.2.1
      have hne : u ≠ v := huv_off.2.2
      have her : ((T.erase u).erase v).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, huv_off.2.1⟩),
            Finset.card_erase_of_mem huv_off.1, hT_card]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp her
      have hw_mem : w ∈ (T.erase u).erase v := hw_eq ▸ Finset.mem_singleton_self w
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).1
      have hwv : w ≠ v := (Finset.mem_erase.mp hw_mem).1
      have hwT : w ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).2
      have hT_eq : T = {u, v, w} := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          by_cases hxu : x = u
          · simp [hxu]
          · by_cases hxv : x = v
            · simp [hxv]
            · have : x ∈ (T.erase u).erase v := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
              rw [hw_eq, Finset.mem_singleton] at this; simp [this]
        · rw [hT_card, Finset.card_insert_of_notMem (by simp [hne, hwu.symm]),
              Finset.card_pair hwv.symm]
      have hw_sum : w = fun k => antiK k - u k - v k := by
        rw [hT_eq, Finset.sum_insert (by simp [hne, hwu.symm]), Finset.sum_pair hwv.symm] at hT_sum
        funext k; have hk := congrFun hT_sum k; simp at hk; linarith
      have hw_dot := ((hL_mem w).mp (hT_sub hwT)).1
      have hu' := (hL_mem u).mp hu
      have hv' := (hL_mem v).mp hv
      have h1 : picDot u v = 1 := by
        rw [hw_sum] at hw_dot
        simp only [picDot_sub_left, picDot_sub_right, picDot_antiK_self, hu'.1, hv'.1, hu'.2, hv'.2,
          picDot_symm u antiK, picDot_symm v antiK, picDot_symm v u] at hw_dot
        linarith
      refine ⟨⟨u, v⟩, Finset.mem_sigma.mpr ⟨hu, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hne.symm, hv⟩, h1⟩⟩, ?_⟩
      exact Sigma.ext (by rw [hT_eq, hw_sum]) (by rfl)
  change TP.card = 45
  omega

private lemma tritangentPlanes_card : tritangentPlanes.card = 45 :=
  tritangentPlanes_card_aux lines27 lines27_card mem_lines27_iff (fun u hu => (deg_lines27 u hu).1)

end OMA.P_mo_93736

open OMA.P_mo_93736 OMA.S_mo_93736 in
theorem OMA.solution : type_of% @OMA.S_mo_93736.main := by
  refine ⟨⟨by decide, by decide, by decide, fun n hn => by dsimp only; omega⟩,
    picDot_antiK_self, lines27_card, mem_lines27_iff, deg_lines27,
    fun u hu v hv _ huv => tritangent_third u v hu hv huv,
    tritangentPlanes_card, rootsE6_card, mem_rootsE6_iff, ?_, by decide⟩
  intro α hα u v
  have hα' := (mem_rootsE6_iff α).mp hα
  have hinv : reflE6 α (reflE6 α u) = u := by
    have hd : picDot (reflE6 α u) α = -picDot u α := by
      unfold reflE6; rw [picDot_add_left, picDot_smul_left, hα'.1]; ring
    funext k; simp only [reflE6, hd]; ring
  have hiso : ∀ a b, picDot (reflE6 α a) (reflE6 α b) = picDot a b := fun a b => by
    unfold reflE6
    rw [picDot_add_left, picDot_add_right, picDot_add_right, picDot_smul_left,
        picDot_smul_right, picDot_smul_right, picDot_smul_left, hα'.1, picDot_symm α b]
    ring
  have hfix : reflE6 α antiK = antiK := by
    funext k; simp [reflE6, hα'.2]
  refine ⟨hinv, hiso u v, hfix, fun hu => ?_⟩
  have hu' := (mem_lines27_iff u).mp hu
  exact (mem_lines27_iff (reflE6 α u)).mpr
    ⟨by rw [hiso u u, hu'.1], by rw [← hfix, hiso antiK u, hu'.2]⟩
