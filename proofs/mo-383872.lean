import OMAStatements.S_mo_383872
import Mathlib

open Nat Finset Function Int
/-!
# Proof of mo-383872
-/

namespace OMA.P_mo_383872

lemma brown_of_subset_sums (n : ℕ) (k : ℕ → ℕ)
    (hk_pos : ∀ i < n, 0 < k i)
    (hk_mono : ∀ i j, i ≤ j → j < n → k i ≤ k j)
    (hsum : ∀ m : ℕ, m ≤ ∑ i ∈ Finset.range n, k i →
      ∃ T ⊆ Finset.range n, ∑ i ∈ T, k i = m) :
    ∀ j < n, k j ≤ 1 + ∑ i ∈ Finset.range j, k i := by
  intro j hj
  have hle : ∑ i ∈ Finset.range j, k i + 1 ≤ ∑ i ∈ Finset.range n, k i := by
    have hsplit : ∑ i ∈ Finset.range j, k i + k j ≤ ∑ i ∈ Finset.range n, k i := by
      have hsub : Finset.range (j + 1) ⊆ Finset.range n := range_mono hj
      have hsum_le := sum_le_sum_of_subset (f := k) hsub
      rwa [sum_range_succ] at hsum_le
    have hpos := hk_pos j hj
    omega
  obtain ⟨T, hTn, hTm⟩ := hsum (∑ i ∈ Finset.range j, k i + 1) hle
  have hnot_sub : ¬ T ⊆ Finset.range j := by
    intro hsub
    have hle_j : ∑ i ∈ T, k i ≤ ∑ i ∈ Finset.range j, k i := sum_le_sum_of_subset hsub
    omega
  rw [not_subset] at hnot_sub
  obtain ⟨l, hlT, hl_not⟩ := hnot_sub
  have hl_lt : l < n := mem_range.mp (hTn hlT)
  have hj_le_l : j ≤ l := le_of_not_gt (by simpa [mem_range] using hl_not)
  have hkj_le_kl : k j ≤ k l := hk_mono j l hj_le_l hl_lt
  have hkl_le_sum : k l ≤ ∑ i ∈ T, k i :=
    single_le_sum (fun _ _ => zero_le _) hlT
  omega

lemma partition_of_brown (n : ℕ) (k : ℕ → ℕ)
    (hk_pos : ∀ i < n, 0 < k i)
    (hbrown : ∀ j < n, k j ≤ 1 + ∑ i ∈ Finset.range j, k i) :
    ∀ A : Finset ℤ, A.card = ∑ i ∈ Finset.range n, k i →
      ∃ f : ℤ → ℕ, (∀ x ∈ A, f x < n) ∧ ∀ i < n,
        (A.filter (fun x => f x = i)).card = k i ∧
        ((k i : ℕ) : ℤ) ∣ ∑ x ∈ A.filter (fun x => f x = i), x := by
  induction n with
  | zero =>
    intro A hA
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro x hx
      simp only [range_zero, sum_empty, Finset.card_eq_zero] at hA
      subst hA
      simp at hx
    · intro i hi
      omega
  | succ n ih =>
    intro A hA
    have hk_pos' : ∀ i < n, 0 < k i := fun i hi => hk_pos i (lt_succ_of_lt hi)
    have hbrown' : ∀ j < n, k j ≤ 1 + ∑ i ∈ Finset.range j, k i :=
      fun j hj => hbrown j (lt_succ_of_lt hj)
    have hbrown_n : k n ≤ 1 + ∑ i ∈ Finset.range n, k i := hbrown n (lt_succ_self n)
    have hk_n_pos : 0 < k n := hk_pos n (lt_succ_self n)
    have hA_sum : A.card = ∑ i ∈ Finset.range n, k i + k n := by
      simpa [sum_range_succ] using hA
    have h_egz_size : 2 * k n - 1 ≤ A.card := by omega
    obtain ⟨t, htA, ht_card, ht_dvd⟩ :=
      erdos_ginzburg_ziv (s := A) (n := k n) id h_egz_size
    have hA'_card : (A \ t).card = ∑ i ∈ Finset.range n, k i := by
      rw [Finset.card_sdiff_of_subset htA, hA_sum, ht_card, Nat.add_sub_cancel]
    obtain ⟨f', hf'_lt, hf'_parts⟩ := ih hk_pos' hbrown' (A \ t) hA'_card
    let f : ℤ → ℕ := fun x => if x ∈ t then n else f' x
    refine ⟨f, ?_, ?_⟩
    · intro x hx
      by_cases hxt : x ∈ t
      · simp [f, hxt]
      · have hx' : x ∈ A \ t := mem_sdiff.mpr ⟨hx, hxt⟩
        have hlt := hf'_lt x hx'
        simp only [f, hxt, ↓reduceIte]
        omega
    · intro i hi
      by_cases hin : i = n
      · subst hin
        have hfilt : A.filter (fun x => f x = i) = t := by
          ext x
          simp only [mem_filter, f]
          constructor
          · rintro ⟨hxA, hfx⟩
            by_cases hxt : x ∈ t
            · exact hxt
            · exfalso
              simp only [hxt, ↓reduceIte] at hfx
              have hlt := hf'_lt x (mem_sdiff.mpr ⟨hxA, hxt⟩)
              omega
          · intro hxt
            exact ⟨htA hxt, by simp [hxt]⟩
        rw [hfilt]
        exact ⟨ht_card, by simpa using ht_dvd⟩
      · have hin_lt : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hin
        have hfilt : A.filter (fun x => f x = i) = (A \ t).filter (fun x => f' x = i) := by
          ext x
          simp only [mem_filter, mem_sdiff, f]
          constructor
          · rintro ⟨hxA, hfx⟩
            by_cases hxt : x ∈ t
            · exfalso
              simp only [hxt, ↓reduceIte] at hfx
              omega
            · simp only [hxt, ↓reduceIte] at hfx
              exact ⟨⟨hxA, hxt⟩, hfx⟩
          · rintro ⟨⟨hxA, hxt⟩, hfx⟩
            exact ⟨hxA, by simp [hxt, hfx]⟩
        rw [hfilt]
        exact hf'_parts i hin_lt

lemma subset_sums_of_partition (n : ℕ) (k : ℕ → ℕ)
    (hk_pos : ∀ i < n, 0 < k i)
    (hpart : ∀ A : Finset ℤ, A.card = ∑ i ∈ Finset.range n, k i →
      ∃ f : ℤ → ℕ, (∀ x ∈ A, f x < n) ∧ ∀ i < n,
        (A.filter (fun x => f x = i)).card = k i ∧
        ((k i : ℕ) : ℤ) ∣ ∑ x ∈ A.filter (fun x => f x = i), x) :
    ∀ m : ℕ, m ≤ ∑ i ∈ Finset.range n, k i →
      ∃ T ⊆ Finset.range n, ∑ i ∈ T, k i = m := by
  intro m hm
  let P : ℕ := 2 * ∏ i ∈ Finset.range n, k i
  have hprod_pos : 0 < ∏ i ∈ Finset.range n, k i :=
    prod_pos (fun i hi => hk_pos i (mem_range.mp hi))
  have hP_ge : 2 ≤ P := by
    dsimp only [P]
    omega
  have hP_pos : (0 : ℤ) < (P : ℤ) := by exact_mod_cast (by omega : 0 < P)
  have hP_ne : (P : ℤ) ≠ 0 := ne_of_gt hP_pos
  let g1 : ℕ → ℤ := fun j => 1 + (j : ℤ) * (P : ℤ)
  let g0 : ℕ → ℤ := fun j => (j : ℤ) * (P : ℤ)
  have hg1_inj : Injective g1 := by
    intro a b hab
    have hmul : (a : ℤ) * (P : ℤ) = (b : ℤ) * (P : ℤ) := add_left_cancel hab
    exact cast_injective (mul_right_cancel₀ hP_ne hmul)
  have hg0_inj : Injective g0 := by
    intro a b hab
    exact cast_injective (mul_right_cancel₀ hP_ne hab)
  let A1 : Finset ℤ := (Finset.range m).image g1
  let A0 : Finset ℤ := (Finset.range (∑ i ∈ Finset.range n, k i - m)).image g0
  have hA1_card : A1.card = m := by
    rw [card_image_of_injective _ hg1_inj, card_range]
  have hA0_card : A0.card = ∑ i ∈ Finset.range n, k i - m := by
    rw [card_image_of_injective _ hg0_inj, card_range]
  have hdisj : Disjoint A1 A0 := by
    rw [disjoint_left]
    intro x hx1 hx0
    rw [mem_image] at hx1 hx0
    rcases hx1 with ⟨a, _, rfl⟩
    rcases hx0 with ⟨b, _, hxb⟩
    have hdvd : (P : ℤ) ∣ 1 := by
      refine ⟨(b : ℤ) - (a : ℤ), ?_⟩
      linarith [hxb]
    have hP1 : (P : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
    omega
  let A : Finset ℤ := A1 ∪ A0
  have hA_card : A.card = ∑ i ∈ Finset.range n, k i := by
    rw [card_union_of_disjoint hdisj, hA1_card, hA0_card]
    omega
  obtain ⟨f, hf_lt, hf_parts⟩ := hpart A hA_card
  let B : ℕ → Finset ℤ := fun i => A.filter (fun x => f x = i)
  have hki_dvd_P : ∀ i < n, ((k i : ℕ) : ℤ) ∣ (P : ℤ) := by
    intro i hi
    have hki_dvd_prod : k i ∣ ∏ j ∈ Finset.range n, k j :=
      dvd_prod_of_mem k (mem_range.mpr hi)
    have hki_dvd_nat : k i ∣ P := dvd_mul_of_dvd_right hki_dvd_prod 2
    exact natCast_dvd_natCast.mpr hki_dvd_nat
  have hpart_count : ∀ i < n, (B i ∩ A1).card = 0 ∨ (B i ∩ A1).card = k i := by
    intro i hi
    have hcard_Bi : (B i).card = k i := (hf_parts i hi).1
    have hdvd_Bi : ((k i : ℕ) : ℤ) ∣ ∑ x ∈ B i, x := (hf_parts i hi).2
    have hsum_split : ∑ x ∈ B i, x = (∑ x ∈ B i ∩ A1, x) + ∑ x ∈ B i \ A1, x := by
      have hd : Disjoint (B i ∩ A1) (B i \ A1) :=
        disjoint_left.mpr fun x hx1 hx2 =>
          (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2
      have hu : (B i ∩ A1) ∪ (B i \ A1) = B i := by
        ext x
        simp only [mem_union, mem_inter, mem_sdiff]
        tauto
      rw [← sum_union hd, hu]
    have hdvd_1 : ((k i : ℕ) : ℤ) ∣ ∑ x ∈ B i ∩ A1, (x - 1) := by
      refine dvd_sum fun x hx => ?_
      have hxA1 : x ∈ A1 := (mem_inter.mp hx).2
      rw [mem_image] at hxA1
      rcases hxA1 with ⟨j, _, rfl⟩
      have heq : g1 j - 1 = (j : ℤ) * (P : ℤ) := by simp [g1]
      rw [heq]
      exact dvd_mul_of_dvd_right (hki_dvd_P i hi) (j : ℤ)
    have hdvd_0 : ((k i : ℕ) : ℤ) ∣ ∑ x ∈ B i \ A1, x := by
      refine dvd_sum fun x hx => ?_
      rw [mem_sdiff] at hx
      have hxA : x ∈ A := (mem_filter.mp hx.1).1
      have hxA0 : x ∈ A0 := (mem_union.mp hxA).resolve_left hx.2
      rw [mem_image] at hxA0
      rcases hxA0 with ⟨j, _, rfl⟩
      exact dvd_mul_of_dvd_right (hki_dvd_P i hi) (j : ℤ)
    have hid_sum : ∑ x ∈ B i ∩ A1, (x - 1) = (∑ x ∈ B i ∩ A1, x) - ((B i ∩ A1).card : ℤ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    have hdvd_card : ((k i : ℕ) : ℤ) ∣ ((B i ∩ A1).card : ℤ) := by
      have hcomb : ((B i ∩ A1).card : ℤ) =
          (∑ x ∈ B i, x) - ∑ x ∈ B i ∩ A1, (x - 1) - ∑ x ∈ B i \ A1, x := by
        linarith [hsum_split, hid_sum]
      rw [hcomb]
      exact dvd_sub (dvd_sub hdvd_Bi hdvd_1) hdvd_0
    have hdvd_nat : k i ∣ (B i ∩ A1).card := natCast_dvd_natCast.mp hdvd_card
    have hle_ki : (B i ∩ A1).card ≤ k i := by
      calc (B i ∩ A1).card ≤ (B i).card := card_le_card inter_subset_left
        _ = k i := hcard_Bi
    rcases Nat.eq_zero_or_pos (B i ∩ A1).card with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (le_antisymm hle_ki (Nat.le_of_dvd hpos hdvd_nat))
  let T : Finset ℕ := (Finset.range n).filter (fun i => (B i ∩ A1).card = k i)
  refine ⟨T, filter_subset _ _, ?_⟩
  have hA1_eq : A1 = (Finset.range n).biUnion (fun i => B i ∩ A1) := by
    ext x
    simp only [mem_biUnion, mem_range, mem_inter, B, mem_filter]
    constructor
    · intro hx1
      have hxA : x ∈ A := mem_union_left A0 hx1
      exact ⟨f x, hf_lt x hxA, ⟨⟨hxA, rfl⟩, hx1⟩⟩
    · rintro ⟨_, _, ⟨_, hx1⟩⟩
      exact hx1
  have hpairwise : (Finset.range n : Set ℕ).PairwiseDisjoint (fun i => B i ∩ A1) := by
    intro i _ j _ hij
    dsimp only [onFun]
    rw [disjoint_left]
    intro x hxi hxj
    have hfi : f x = i := (mem_filter.mp (mem_inter.mp hxi).1).2
    have hfj : f x = j := (mem_filter.mp (mem_inter.mp hxj).1).2
    exact hij (hfi.symm.trans hfj)
  have hsum_card : m = ∑ i ∈ Finset.range n, (B i ∩ A1).card := by
    calc m = A1.card := hA1_card.symm
      _ = ((Finset.range n).biUnion (fun i => B i ∩ A1)).card := congrArg card hA1_eq
      _ = ∑ i ∈ Finset.range n, (B i ∩ A1).card := card_biUnion hpairwise
  rw [hsum_card, ← sum_filter_add_sum_filter_not (Finset.range n)
    (fun i => (B i ∩ A1).card = k i)]
  have hsum_not : ∑ i ∈ (Finset.range n).filter (fun i => ¬(B i ∩ A1).card = k i),
      (B i ∩ A1).card = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [mem_filter, mem_range] at hi
    exact (hpart_count i hi.1).resolve_right hi.2
  have hsum_yes : ∑ i ∈ T, (B i ∩ A1).card = ∑ i ∈ T, k i := by
    refine sum_congr rfl fun i hi => ?_
    exact (mem_filter.mp hi).2
  rw [hsum_not, add_zero]
  exact hsum_yes.symm

theorem solution_aux (n : ℕ) (k : ℕ → ℕ) (hk_pos : ∀ i < n, 0 < k i)
    (hk_mono : ∀ i j, i ≤ j → j < n → k i ≤ k j) :
    (∀ m : ℕ, m ≤ ∑ i ∈ Finset.range n, k i →
        ∃ T ⊆ Finset.range n, ∑ i ∈ T, k i = m) ↔
      (∀ A : Finset ℤ, A.card = ∑ i ∈ Finset.range n, k i →
        ∃ f : ℤ → ℕ, (∀ x ∈ A, f x < n) ∧ ∀ i < n,
          (A.filter (fun x => f x = i)).card = k i ∧
          ((k i : ℕ) : ℤ) ∣ ∑ x ∈ A.filter (fun x => f x = i), x) :=
  ⟨fun hsum => partition_of_brown n k hk_pos (brown_of_subset_sums n k hk_pos hk_mono hsum),
   fun hpart => subset_sums_of_partition n k hk_pos hpart⟩

end OMA.P_mo_383872

theorem OMA.solution : type_of% @OMA.S_mo_383872.main :=
  OMA.P_mo_383872.solution_aux
