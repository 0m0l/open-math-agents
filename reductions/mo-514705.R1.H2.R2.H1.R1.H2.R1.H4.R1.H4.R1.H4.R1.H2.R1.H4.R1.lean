import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1

open Finset

private lemma filter_card_le_powerset {α : Type*} [DecidableEq α]
    (D : Finset (Finset α)) (M : Finset α) (hsub : ∀ A ∈ D, A ⊆ M) (k : ℕ) :
    (D.filter (fun A => A.card = k)).card ≤ M.card.choose k := by
  have hs : D.filter (fun A => A.card = k) ⊆ M.powersetCard k := by
    intro A hA
    obtain ⟨hAD, hk⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_powersetCard.mpr ⟨hsub A hAD, hk⟩
  simpa [Finset.card_powersetCard] using Finset.card_le_card hs

private lemma partition_card_le_eight {α : Type*} [DecidableEq α]
    (D : Finset (Finset α)) (M : Finset α) (hsub : ∀ A ∈ D, A ⊆ M) (hM : M.card ≤ 7) :
    D.card = ∑ k ∈ Finset.range 8, (D.filter (fun A => A.card = k)).card := by
  have hmaps : ∀ A ∈ D, A.card ∈ Finset.range 8 := by
    intro A hA
    exact Finset.mem_range.mpr (by have := (Finset.card_le_card (hsub A hA)).trans hM; omega)
  have h1 : D.card = (D.filter (fun A => A.card ∈ Finset.range 8)).card :=
    (congrArg Finset.card (Finset.filter_true_of_mem hmaps)).symm
  rw [h1, ← Finset.sum_card_fiberwise_eq_card_filter D (Finset.range 8) Finset.card]

private lemma card_four_bound_seven {m : ℕ} (F D : Finset (Finset (Fin m)))
    (hDF : D ⊆ F) (M : Finset (Fin m)) (hsub : ∀ A ∈ D, A ⊆ M) (hM : M.card = 7)
    (hfc46 : ∀ U : Finset (Fin m), U.card = 6 →
      (F.filter (fun A => A.card = 4 ∧ A ⊆ U)).card ≤ 6) :
    (D.filter (fun A => A.card = 4)).card ≤ 14 := by
  classical
  let D4 := D.filter (fun A => A.card = 4)
  have h1 : ∀ A ∈ D4, (M.filter (· ∉ A)).card = 3 := by
    intro A hA
    obtain ⟨hAD, hA4⟩ := Finset.mem_filter.mp hA
    have hAM : A ⊆ M := hsub A hAD
    have heq : M.filter (· ∉ A) = M \ A := by
      ext x
      simp [Finset.mem_sdiff]
    rw [heq, Finset.card_sdiff_of_subset hAM, hM, hA4]
  have hsum : 3 * D4.card = ∑ x ∈ M, (D4.filter (x ∉ ·)).card := by
    calc
      3 * D4.card = ∑ _ ∈ D4, 3 := by simp [Nat.mul_comm]
      _ = ∑ A ∈ D4, (M.filter (· ∉ A)).card := Finset.sum_congr rfl (fun A hA => (h1 A hA).symm)
      _ = ∑ A ∈ D4, ∑ x ∈ M, if x ∉ A then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        rw [Finset.card_filter]
      _ = ∑ x ∈ M, ∑ A ∈ D4, if x ∉ A then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ M, (D4.filter (x ∉ ·)).card := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.card_filter]
  have hpt : ∀ x ∈ M, (D4.filter (x ∉ ·)).card ≤ 6 := by
    intro x hx
    have hU : (M.erase x).card = 6 := by
      rw [Finset.card_erase_of_mem hx, hM]
    have hs : D4.filter (x ∉ ·) ⊆ F.filter (fun A => A.card = 4 ∧ A ⊆ M.erase x) := by
      intro A hA
      obtain ⟨hAD4, hxA⟩ := Finset.mem_filter.mp hA
      obtain ⟨hAD, hA4⟩ := Finset.mem_filter.mp hAD4
      exact Finset.mem_filter.mpr ⟨hDF hAD, hA4, Finset.subset_erase.mpr ⟨hsub A hAD, hxA⟩⟩
    exact (Finset.card_le_card hs).trans (hfc46 (M.erase x) hU)
  have hle : ∑ x ∈ M, (D4.filter (x ∉ ·)).card ≤ 42 := by
    calc
      ∑ x ∈ M, (D4.filter (x ∉ ·)).card ≤ ∑ _ ∈ M, 6 := Finset.sum_le_sum hpt
      _ = 42 := by simp [hM]
  have hfinal : 3 * D4.card ≤ 42 := hsum ▸ hle
  dsimp [D4] at hfinal
  omega

private lemma few_missing_fives {n : ℕ} (F D : Finset (Finset (Fin n)))
    (hDF : D ⊆ F) (M : Finset (Fin n)) (hsub : ∀ A ∈ D, A ⊆ M) (hM : M.card = 7)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (ht4 : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ E ∈ F,
      A.card = 3 → B.card = 3 → C.card = 3 → E.card = 3 →
      A ≠ B → A ≠ C → A ≠ E → B ≠ C → B ≠ E → C ≠ E → 8 ≤ (A ∪ B ∪ C ∪ E).card)
    (h46 : ∀ U : Finset (Fin n), U.card = 6 →
      (F.filter (fun A => A.card = 4 ∧ A ⊆ U)).card ≤ 6)
    (hlarge : 43 ≤ D.card) : (M.powersetCard 5 \ F).card ≤ 4 := by
  classical
  have hzero (k : ℕ) (hk₁ : 0 < k) (hk₂ : k < 3) :
      (D.filter (fun A => A.card = k)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro A hA hcard
    have := hmin A (hDF hA) (card_pos.mp (by omega))
    omega
  have hthree : (D.filter (fun A => A.card = 3)).card ≤ 3 := by
    by_contra! hgt
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hgt
    have proper (A) (hA : A ∈ T) : A ∈ F ∧ A.card = 3 ∧ A ⊆ M := by
      obtain ⟨hAD, hAc⟩ := mem_filter.mp (hTsub hA)
      exact ⟨hDF hAD, hAc, hsub A hAD⟩
    obtain ⟨A, B, C, E, ab, ac, ae, bc, be, ce, rfl⟩ := card_eq_four.mp hTcard
    obtain ⟨aF, a3, aM⟩ := proper A (by simp)
    obtain ⟨bF, b3, bM⟩ := proper B (by simp)
    obtain ⟨cF, c3, cM⟩ := proper C (by simp)
    obtain ⟨eF, e3, eM⟩ := proper E (by simp)
    have := ht4 A aF B bF C cF E eF a3 b3 c3 e3 ab ac ae bc be ce
    have := card_le_card (union_subset (union_subset (union_subset aM bM) cM) eM)
    omega
  have hfour := card_four_bound_seven F D hDF M hsub hM h46
  have hcount (k : ℕ) := filter_card_le_powerset D M hsub k
  simp only [hM] at hcount
  have hsum := partition_card_le_eight D M hsub (by omega)
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at hsum
  have h₀ := hcount 0
  have h₁ := hzero 1 (by decide) (by decide)
  have h₂ := hzero 2 (by decide) (by decide)
  have h₆ := hcount 6
  have h₇ := hcount 7
  have hc₀ : Nat.choose 7 0 = 1 := by decide
  have hc₆ : Nat.choose 7 6 = 7 := by decide
  have hc₇ : Nat.choose 7 7 = 1 := by decide
  have hfive : 17 ≤ (D.filter (fun A => A.card = 5)).card := by omega
  have hsubfive : D.filter (fun A => A.card = 5) ⊆ M.powersetCard 5 :=
    fun A hA => mem_powersetCard.mpr ⟨hsub A (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩
  have hcard : (M.powersetCard 5).card = 21 := by
    rw [card_powersetCard, hM]
    decide
  have hsubinter : D.filter (fun A => A.card = 5) ⊆ M.powersetCard 5 ∩ F := by
    intro A hA
    exact mem_inter.mpr ⟨hsubfive hA, hDF (mem_filter.mp hA).1⟩
  have hbound := card_le_card hsubinter
  have hpart := card_sdiff_add_card_inter (M.powersetCard 5) F
  omega

/-- Maximal members avoiding each coordinate force joint frequency bounds. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    univ ∈ F →
    (∀ i j : Fin n, i ≠ j → ∃ A ∈ F, ¬ (i ∈ A ↔ j ∈ A)) →
    Function.Injective (fun i : Fin n => (F.filter (i ∉ ·)).biUnion id) →
    (∀ i : Fin n, (F.filter (i ∉ ·)).biUnion id ∈ F) →
    ∀ S : Finset (Fin n),
      (univ.filter (fun j : Fin n => j ∉ S ∧
        ∀ i ∈ S, (F.filter (j ∈ ·)).card ≤ (F.filter (i ∈ ·)).card)).card + 1 ≤
        (F.filter (fun A => S ⊆ A)).card

/-- Count the sizes of the top set, the distinct avoidant envelopes, and the other members. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    0 < n → ∅ ∈ F → univ ∈ F →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    Function.Injective (fun i : Fin n => (F.filter (i ∉ ·)).biUnion id) →
    (∀ i : Fin n, (F.filter (i ∉ ·)).biUnion id ∈ F ∧
      ((F.filter (i ∉ ·)).biUnion id).Nonempty) →
    n + (∑ i : Fin n, ((F.filter (i ∉ ·)).biUnion id).card) +
      3 * (F.card - (n + 2)) ≤ ∑ A ∈ F, A.card

/-- At least seventeen five-subsets of a seven-set force an abundant coordinate. -/
def H3 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (M : Finset (Fin n)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → M.card = 7 →
    (M.powersetCard 5 \ F).card ≤ 4 →
    ∃ k : Fin n, F.card ≤ 2 * (F.filter (k ∈ ·)).card

/-- The remaining case, with a joint frequency bound and an envelope size bound. -/
def H4 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    let f (i : Fin n) := (F.filter (i ∈ ·)).card
    let M (i : Fin n) := (F.filter (i ∉ ·)).biUnion id
    let m (i : Fin n) := (M i).card
    let E (i j : Fin n) := (F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id
    let T := F.filter (fun A => A.card = 3)
    13 ≤ n → 51 ≤ F.card → ∅ ∈ F → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ i j, i ≠ j → ∃ A ∈ F, ¬ (i ∈ A ↔ j ∈ A)) →
    2 * ∑ A ∈ F, A.card < n * F.card →
    2 * F.card + n ≤ 2 ^ n →
    (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    (∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T,
      A ≠ B → A ≠ C → B ≠ C → 6 ≤ (A ∪ B ∪ C).card ∧
        ((A ∪ B ∪ C).card = 6 → Disjoint A B ∨ Disjoint A C ∨ Disjoint B C)) →
    (∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T, ∀ D ∈ T,
      A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D → 8 ≤ (A ∪ B ∪ C ∪ D).card) →
    (∀ U : Finset (Fin n), U.card = 6 → (F.filter (fun A => A.card = 4 ∧ A ⊆ U)).card ≤ 6) →
    (∀ U : Finset (Fin n), U.card = 5 → ∃ i ∈ U, U.erase i ∉ F) →
    (∀ S ∈ T, ∀ U : Finset (Fin n), S ⊆ U → U.card = 5 → ∃ i ∈ S, U.erase i ∉ F) →
    (∀ A ∈ T, ∀ B ∈ T, (A ∩ B).card = 1 → (A \ B) ∪ (B \ A) ∉ F) →
    Function.Injective M →
    (∀ i, M i ∈ F ∧ 7 ≤ m i ∧ (m i = 7 → F.card ≤ 83) ∧
      F.card + 2 * m i +
        2 * Nat.choose (m i) 2 <
        2 ^ (m i + 1)) →
    (∀ i j, i ≠ j →
      (F.filter (fun A => i ∈ A ∧ j ∈ A)).card <
        (F.filter (fun A => i ∉ A ∧ j ∉ A)).card ∧
      E i j ∈ F ∧
      3 ≤ (E i j).card) →
    (∀ G ⊆ F, G.Nonempty → G ≠ {∅} → (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) →
      ∃ k, 38234 * G.card ≤ 100000 * (G.filter (k ∈ ·)).card) →
    (∀ M : Finset (Fin n), M.card = 7 → 5 ≤ (M.powersetCard 5 \ F).card) →
    2 * n + 1 ≤ F.card →
    (∀ S,
      (univ.filter (fun j => j ∉ S ∧
        ∀ i ∈ S, f j ≤ f i)).card + 1 ≤
        (F.filter (fun A => S ⊆ A)).card) →
    2 * (n + (∑ i, m i) +
      3 * (F.card - (n + 2))) < n * F.card →
    ∃ k, F.card ≤ 2 * f k

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H4 := by
  classical
  intro h1 h2 h3 h4 n F hn h51 h0 hU huc hmin hsep havg hdense hinter ht3 ht4 h46 h45 ht5 hsd hinj henv hpair hsmall
  have hjoint := h1 n F hU hsep hinj (fun i => (henv i).1)
  have hvol := h2 n F (by omega) h0 hU hmin hinj
    (fun i => ⟨(henv i).1, card_pos.mp (by have := (henv i).2.1; omega)⟩)
  by_contra! hno
  let f (i : Fin n) := (F.filter (i ∈ ·)).card
  obtain ⟨i, -, hi⟩ := exists_max_image univ f ⟨⟨0, by omega⟩, mem_univ _⟩
  have hjoint' := hjoint {i}
  have hfilter : (univ.filter (fun j : Fin n => j ∉ ({i} : Finset (Fin n)) ∧
      ∀ k ∈ ({i} : Finset (Fin n)), f j ≤ f k)) = univ.erase i := by
    ext j
    simp [f, hi j (mem_univ j)]
  change (univ.filter (fun j : Fin n => j ∉ ({i} : Finset (Fin n)) ∧
    ∀ k ∈ ({i} : Finset (Fin n)), f j ≤ f k)).card + 1 ≤
    (F.filter (fun A => {i} ⊆ A)).card at hjoint'
  rw [hfilter, card_erase_of_mem (mem_univ i)] at hjoint'
  simp only [card_univ, Fintype.card_fin, singleton_subset_iff] at hjoint'
  have hi_lt := hno i
  have hcard : 2 * n + 1 ≤ F.card := by omega
  have henv' : ∀ i : Fin n,
      (F.filter (i ∉ ·)).biUnion id ∈ F ∧
      7 ≤ ((F.filter (i ∉ ·)).biUnion id).card ∧
      (((F.filter (i ∉ ·)).biUnion id).card = 7 → F.card ≤ 83) ∧
      F.card + 2 * ((F.filter (i ∉ ·)).biUnion id).card +
        2 * Nat.choose ((F.filter (i ∉ ·)).biUnion id).card 2 <
        2 ^ (((F.filter (i ∉ ·)).biUnion id).card + 1) := by
    intro i
    obtain ⟨hM, hsize, _, hpow⟩ := henv i
    refine ⟨hM, hsize, ?_, hpow⟩
    intro hseven
    by_contra! h84
    let D := F.filter (i ∉ ·)
    let M := D.biUnion id
    have hD : ∀ A ∈ D, A ⊆ M := fun A hA => subset_biUnion_of_mem id hA
    have hpart := card_filter_add_card_filter_not (s := F) (p := (i ∈ ·))
    change (F.filter (i ∈ ·)).card + D.card = F.card at hpart
    have hlt := hno i
    have hlarge : 43 ≤ D.card := by omega
    have hall := few_missing_fives F D (filter_subset _ _) M hD hseven hmin ht4 h46 hlarge
    obtain ⟨j, hj⟩ := h3 n F M huc hseven hall
    exact (not_le_of_gt (hno j)) hj
  have h57 (M : Finset (Fin n)) (hM : M.card = 7) : 5 ≤ (M.powersetCard 5 \ F).card := by
    by_contra! hfew
    obtain ⟨j, hj⟩ := h3 n F M huc hM (by omega)
    exact (not_le_of_gt (hno j)) hj
  let T := F.filter (fun A => A.card = 3)
  have ht {A : Finset (Fin n)} (hA : A ∈ T) := mem_filter.mp hA
  have ht3' A (hA : A ∈ T) B (hB : B ∈ T) C (hC : C ∈ T) :=
    ht3 A (ht hA).1 B (ht hB).1 C (ht hC).1 (ht hA).2 (ht hB).2 (ht hC).2
  have ht4' A (hA : A ∈ T) B (hB : B ∈ T) C (hC : C ∈ T) D (hD : D ∈ T) :=
    ht4 A (ht hA).1 B (ht hB).1 C (ht hC).1 D (ht hD).1 (ht hA).2 (ht hB).2 (ht hC).2 (ht hD).2
  have ht5' A (hA : A ∈ T) U := ht5 A (ht hA).1 U (ht hA).2
  have hsd' A (hA : A ∈ T) B (hB : B ∈ T) := hsd A (ht hA).1 B (ht hB).1 (ht hA).2 (ht hB).2
  have hvol' : 2 * (n + (∑ i : Fin n, ((F.filter (i ∉ ·)).biUnion id).card) +
      3 * (F.card - (n + 2))) < n * F.card := by omega
  obtain ⟨k, hk⟩ := h4 n F hn h51 h0 hU huc hmin hsep havg hdense hinter ht3' ht4' h46 h45 ht5'
    hsd' hinj henv' hpair hsmall h57 hcard hjoint hvol'
  exact (not_le_of_gt (hno k)) hk

end OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1
