import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Reduction mo-514705.R1.H2.R2.H1.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1 of step mo-514705.R1.H2.R2.H1.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2
-- Credit: @bigdegenenergy

/-!
# Frankl's conjecture: six- and seven-point local configurations, and the rest

The step is a normal form of Frankl's union-closed sets conjecture.

* `H1`: a family on `m ≥ 5` points that contains the full set and has more than `(2 ^ m - m) / 2`
  members has an abundant coordinate (compare Karpas, 2017).
* `H2`: two configurations of triples force an abundant coordinate: three triples inside six points
  that pairwise meet, and four triples spanning exactly seven points. With the parent's bounds the
  second one is the known fact FC(3, 7) = 4 (Vaughan, Morris).
* `H3`: seven four-element members inside six points force an abundant coordinate. This is the known
  fact FC(4, 6) = 7 (Morris).
* `H4`: the rest. Four triples span at least eight points, three triples spanning six points contain
  a disjoint pair, at most six four-element members lie inside any six points, each avoidant
  envelope has at least seven points, `2 * F.card + n ≤ 2 ^ n`, and the family is not closed under
  intersections.

Proved here: the intersection-closed case, and the envelope bound, by counting members by size.

`H4` is still equivalent to Frankl's conjecture, by the ancestor steps, and it is open. This file
records known results as constraints on a counterexample; it is not progress on the
conjecture itself. The same constraints appear in the tree of mo-514705.R1.H2.R1.H1.
-/

namespace OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1

open Finset

/-- More than about half of all subsets. -/
def H1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))), 5 ≤ m →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → univ ∈ F → 2 ^ m < 2 * F.card + m →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

/-- Three pairwise meeting triples inside six points, and four triples spanning seven points. -/
def H2 : Prop :=
  (∀ (m : ℕ) (F : Finset (Finset (Fin m))) (A B C : Finset (Fin m)),
    (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
    A ∈ F → B ∈ F → C ∈ F →
    A.card = 3 → B.card = 3 → C.card = 3 →
    A ≠ B → A ≠ C → B ≠ C →
    (A ∪ B ∪ C).card ≤ 6 →
    (A ∩ B).Nonempty → (A ∩ C).Nonempty → (B ∩ C).Nonempty →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card) ∧
  (∀ (m : ℕ) (F : Finset (Finset (Fin m))) (A B C D : Finset (Fin m)),
    (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
    A ∈ F → B ∈ F → C ∈ F → D ∈ F →
    A.card = 3 → B.card = 3 → C.card = 3 → D.card = 3 →
    A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
    6 ≤ (A ∪ B ∪ C).card → 6 ≤ (A ∪ B ∪ D).card →
    6 ≤ (A ∪ C ∪ D).card → 6 ≤ (B ∪ C ∪ D).card →
    (A ∪ B ∪ C ∪ D).card = 7 →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card)

/-- Seven four-element members inside six points. -/
def H3 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))) (U : Finset (Fin m))
    (T : Finset (Finset (Fin m))),
    (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
    U.card = 6 → T ⊆ F → T.card = 7 → (∀ A ∈ T, A.card = 4 ∧ A ⊆ U) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

/-- The open core. -/
def H4 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    13 ≤ n → 51 ≤ F.card → ∅ ∈ F → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ i j : Fin n, i ≠ j → ∃ A ∈ F, ¬ (i ∈ A ↔ j ∈ A)) →
    2 * ∑ A ∈ F, A.card < n * F.card →
    2 * F.card + n ≤ 2 ^ n →
    (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A.card = 3 → B.card = 3 → C.card = 3 →
      A ≠ B → A ≠ C → B ≠ C → 6 ≤ (A ∪ B ∪ C).card ∧
        ((A ∪ B ∪ C).card = 6 → Disjoint A B ∨ Disjoint A C ∨ Disjoint B C)) →
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F,
      A.card = 3 → B.card = 3 → C.card = 3 → D.card = 3 →
      A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D → 8 ≤ (A ∪ B ∪ C ∪ D).card) →
    (∀ U : Finset (Fin n), U.card = 6 → (F.filter (fun A => A.card = 4 ∧ A ⊆ U)).card ≤ 6) →
    (∀ U : Finset (Fin n), U.card = 5 → ∃ i ∈ U, U.erase i ∉ F) →
    (∀ S ∈ F, ∀ U : Finset (Fin n),
      S.card = 3 → S ⊆ U → U.card = 5 → ∃ i ∈ S, U.erase i ∉ F) →
    (∀ A ∈ F, ∀ B ∈ F,
      A.card = 3 → B.card = 3 → (A ∩ B).card = 1 → (A \ B) ∪ (B \ A) ∉ F) →
    Function.Injective (fun i : Fin n => (F.filter (i ∉ ·)).biUnion id) →
    (∀ i : Fin n,
      (F.filter (i ∉ ·)).biUnion id ∈ F ∧
      7 ≤ ((F.filter (i ∉ ·)).biUnion id).card ∧
      (((F.filter (i ∉ ·)).biUnion id).card = 7 → F.card ≤ 93) ∧
      F.card + 2 * ((F.filter (i ∉ ·)).biUnion id).card +
        2 * Nat.choose ((F.filter (i ∉ ·)).biUnion id).card 2 <
        2 ^ (((F.filter (i ∉ ·)).biUnion id).card + 1)) →
    (∀ i j : Fin n, i ≠ j →
      (F.filter (fun A => i ∈ A ∧ j ∈ A)).card <
        (F.filter (fun A => i ∉ A ∧ j ∉ A)).card ∧
      (F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id ∈ F ∧
      3 ≤ ((F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id).card) →
    (∀ G ⊆ F, G.Nonempty → G ≠ {∅} → (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) →
      ∃ k : Fin n, 38234 * G.card ≤ 100000 * (G.filter (k ∈ ·)).card) →
    ∃ k : Fin n, F.card ≤ 2 * (F.filter (k ∈ ·)).card

/-- A family closed under unions and intersections has an abundant coordinate. -/
lemma inter_closed {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hI : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) : ∃ i, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  obtain ⟨A₀, hA₀, n₀⟩ := hne
  obtain ⟨M, hMG, hmin⟩ := exists_min_image (F.filter Finset.Nonempty) card
    ⟨A₀, mem_filter.mpr ⟨hA₀, n₀⟩⟩
  obtain ⟨hMF, a, haM⟩ := mem_filter.mp hMG
  have disj (A) (hA : A ∈ F) (ha : a ∉ A) : Disjoint A M := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra hn
    have h := hmin (A ∩ M) (mem_filter.mpr ⟨hI A hA M hMF, nonempty_iff_ne_empty.mpr hn⟩)
    have e := eq_of_subset_of_card_le inter_subset_right h
    exact ha (mem_inter.mp (e.symm ▸ haM : a ∈ A ∩ M)).1
  have le : (F.filter (a ∉ ·)).card ≤ (F.filter (a ∈ ·)).card := by
    apply card_le_card_of_injOn (fun A => A ∪ M)
    · intro A hA
      obtain ⟨hAF, _⟩ := mem_filter.mp (mem_coe.mp hA)
      exact mem_coe.mpr (mem_filter.mpr ⟨hU A hAF M hMF, mem_union_right _ haM⟩)
    · intro A hA B hB eq
      obtain ⟨hAF, haA⟩ := mem_filter.mp (mem_coe.mp hA)
      obtain ⟨hBF, haB⟩ := mem_filter.mp (mem_coe.mp hB)
      have h : (A ∪ M) \ M = (B ∪ M) \ M := congrArg (· \ M) eq
      rwa [union_sdiff_cancel_right (disj A hAF haA), union_sdiff_cancel_right (disj B hBF haB)] at h
  have s := card_filter_add_card_filter_not (s := F) (a ∈ ·)
  exact ⟨a, by omega⟩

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  classical
  intro h1 h2 h3_ h4 n F hn h51 h0 hU huc hmin3 hsep avg _ t3 t4 h45 htc hsd hinjM henv hpair hyu
  by_contra hno
  have hcap : 2 * F.card + n ≤ 2 ^ n := by
    by_contra hlt
    exact hno (h1 n F (by omega) huc hU (by omega))
  have hnI : ∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F := by
    by_contra! hI
    exact hno (inter_closed F huc hI ⟨univ, hU, ⟨⟨0, by omega⟩, mem_univ _⟩⟩)
  have t3' : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A.card = 3 → B.card = 3 → C.card = 3 →
      A ≠ B → A ≠ C → B ≠ C → 6 ≤ (A ∪ B ∪ C).card ∧
        ((A ∪ B ∪ C).card = 6 → Disjoint A B ∨ Disjoint A C ∨ Disjoint B C) := by
    intro A hA B hB C hC cA cB cC hAB hAC hBC
    refine ⟨t3 A hA B hB C hC cA cB cC hAB hAC hBC, fun hU6 => ?_⟩
    by_contra hnd
    simp only [not_or, Finset.not_disjoint_iff_nonempty_inter] at hnd
    exact hno (h2.1 n F A B C huc hA hB hC cA cB cC hAB hAC hBC (by omega) hnd.1 hnd.2.1 hnd.2.2)
  have t4' : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F,
      A.card = 3 → B.card = 3 → C.card = 3 → D.card = 3 →
      A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D → 8 ≤ (A ∪ B ∪ C ∪ D).card := by
    intro A hA B hB C hC D hD a b c d hAB hAC hAD hBC hBD hCD
    have h7 := t4 A hA B hB C hC D hD a b c d hAB hAC hAD hBC hBD hCD
    by_contra hlt
    exact hno (h2.2 n F A B C D huc hA hB hC hD a b c d hAB hAC hAD hBC hBD hCD
      (t3 A hA B hB C hC a b c hAB hAC hBC) (t3 A hA B hB D hD a b d hAB hAD hBD)
      (t3 A hA C hC D hD a c d hAC hAD hCD) (t3 B hB C hC D hD b c d hBC hBD hCD) (by omega))
  have hfc46 : ∀ U : Finset (Fin n), U.card = 6 →
      (F.filter (fun A => A.card = 4 ∧ A ⊆ U)).card ≤ 6 := by
    intro U hU6
    by_contra! hgt
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgt
    exact hno (h3_ n F U T huc hU6 (hTsub.trans (Finset.filter_subset _ _)) hTcard
      (fun A hA => (Finset.mem_filter.mp (hTsub hA)).2))
  have henv7 : ∀ i : Fin n,
      (F.filter (i ∉ ·)).biUnion id ∈ F ∧
      7 ≤ ((F.filter (i ∉ ·)).biUnion id).card ∧
      (((F.filter (i ∉ ·)).biUnion id).card = 7 → F.card ≤ 93) ∧
      F.card + 2 * ((F.filter (i ∉ ·)).biUnion id).card +
        2 * Nat.choose ((F.filter (i ∉ ·)).biUnion id).card 2 <
        2 ^ (((F.filter (i ∉ ·)).biUnion id).card + 1) := by
    intro i
    obtain ⟨hMF, hMpow⟩ := henv i
    generalize hMeq : (F.filter (i ∉ ·)).biUnion id = M at hMF hMpow ⊢
    let D := F.filter (i ∉ ·)
    have hDF : D ⊆ F := Finset.filter_subset _ _
    have hsubM : ∀ A ∈ D, A ⊆ M := by
      intro A hA
      rw [← hMeq]
      exact Finset.subset_biUnion_of_mem id hA
    have hfi_lt : 2 * (F.filter (i ∈ ·)).card < F.card :=
      lt_of_not_ge (fun hle => hno ⟨i, hle⟩)
    have hpart := Finset.card_filter_add_card_filter_not (s := F) (p := (i ∈ ·))
    change (F.filter (i ∈ ·)).card + D.card = F.card at hpart
    have hD_26 : 26 ≤ D.card := by omega
    have hD_0 : (D.filter (fun A => A.card = 0)).card ≤ 1 := by
      have hs : D.filter (fun A => A.card = 0) ⊆ {∅} := by
        intro A hA
        simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.mem_singleton] at hA ⊢
        exact hA.2
      simpa using Finset.card_le_card hs
    have hD_1 : (D.filter (fun A => A.card = 1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro A hA hc
      have := hmin3 A (hDF hA) (Finset.card_pos.mp (by omega))
      omega
    have hD_2 : (D.filter (fun A => A.card = 2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro A hA hc
      have := hmin3 A (hDF hA) (Finset.card_pos.mp (by omega))
      omega
    have hD_3_lt8 : M.card ≤ 7 → (D.filter (fun A => A.card = 3)).card ≤ 3 := by
      intro hM7
      by_contra! hgt3
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgt3
      have hT (A) (hA : A ∈ T) : A ∈ F ∧ A.card = 3 ∧ A ⊆ M := by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (hTsub hA)
        exact ⟨hDF h1, h2, hsubM A h1⟩
      obtain ⟨X, Y, Z, V, xy, xz, xv, yz, yv, zv, rfl⟩ := Finset.card_eq_four.mp hTcard
      obtain ⟨xF, x3, xM⟩ := hT X (by simp)
      obtain ⟨yF, y3, yM⟩ := hT Y (by simp)
      obtain ⟨zF, z3, zM⟩ := hT Z (by simp)
      obtain ⟨vF, v3, vM⟩ := hT V (by simp)
      have h8 := t4' X xF Y yF Z zF V vF x3 y3 z3 v3 xy xz xv yz yv zv
      have hUle := (Finset.card_le_card (Finset.union_subset (Finset.union_subset
        (Finset.union_subset xM yM) zM) vM)).trans hM7
      omega
    have hM7 : 7 ≤ M.card := by
      by_contra! hlt7
      have hM6 : M.card ≤ 6 := by omega
      have h6le : 6 ≤ Fintype.card (Fin n) := by simpa using (by omega : 6 ≤ n)
      obtain ⟨U, hMU, hU6⟩ := Finset.exists_superset_card_eq hM6 h6le
      have hD4 : (D.filter (fun A => A.card = 4)).card ≤ 6 := by
        have hs : D.filter (fun A => A.card = 4) ⊆ F.filter (fun A => A.card = 4 ∧ A ⊆ U) := by
          intro A hA
          obtain ⟨hAD, hA4⟩ := Finset.mem_filter.mp hA
          exact Finset.mem_filter.mpr ⟨hDF hAD, hA4, (hsubM A hAD).trans hMU⟩
        exact (Finset.card_le_card hs).trans (hfc46 U hU6)
      have hD5 : (D.filter (fun A => A.card = 5)).card ≤ 6 := by
        have h1 := filter_card_le_powerset D M hsubM 5
        have h2 : M.card.choose 5 ≤ Nat.choose 6 5 := Nat.choose_le_choose 5 hM6
        have h3_c : Nat.choose 6 5 = 6 := by decide
        omega
      have hD6 : (D.filter (fun A => A.card = 6)).card ≤ 1 := by
        have h1 := filter_card_le_powerset D M hsubM 6
        have h2 : M.card.choose 6 ≤ Nat.choose 6 6 := Nat.choose_le_choose 6 hM6
        have h3_c : Nat.choose 6 6 = 1 := by decide
        omega
      have hD7 : (D.filter (fun A => A.card = 7)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro A hA hc
        have := (Finset.card_le_card (hsubM A hA)).trans hM6
        omega
      have hD_sum := partition_card_le_eight D M hsubM (by omega)
      have hD3 := hD_3_lt8 (by omega)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hD_sum
      omega
    have hM7_93 : M.card = 7 → F.card ≤ 93 := by
      intro hMeq7
      have hD4 := card_four_bound_seven F D hDF M hsubM hMeq7 hfc46
      have hD5 : (D.filter (fun A => A.card = 5)).card ≤ 21 := by
        have h1 := filter_card_le_powerset D M hsubM 5
        rw [hMeq7] at h1
        have h2 : Nat.choose 7 5 = 21 := by decide
        omega
      have hD6 : (D.filter (fun A => A.card = 6)).card ≤ 7 := by
        have h1 := filter_card_le_powerset D M hsubM 6
        rw [hMeq7] at h1
        have h2 : Nat.choose 7 6 = 7 := by decide
        omega
      have hD7 : (D.filter (fun A => A.card = 7)).card ≤ 1 := by
        have h1 := filter_card_le_powerset D M hsubM 7
        rw [hMeq7] at h1
        have h2 : Nat.choose 7 7 = 1 := by decide
        omega
      have hD_sum := partition_card_le_eight D M hsubM (by omega)
      have hD3 := hD_3_lt8 (by omega)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hD_sum
      omega
    exact ⟨hMF, hM7, hM7_93, hMpow⟩
  exact hno (h4 n F hn h51 h0 hU huc hmin3 hsep avg hcap hnI t3' t4' hfc46 h45 htc hsd hinjM
    henv7 hpair hyu)

end OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
