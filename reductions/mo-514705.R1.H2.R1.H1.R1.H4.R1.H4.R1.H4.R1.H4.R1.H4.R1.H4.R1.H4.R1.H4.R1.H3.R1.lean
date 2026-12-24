import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Six-point triple-intersection completeness, seven-set four-uniform completeness FC(4, 6) = 7,
and avoidant-envelope lower-rank elimination for the union-closed core
mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.

* H1: any three distinct three-element members inside six points that pairwise intersect force an
  abundant coordinate. Thus any three triples spanning six points contain a disjoint pair.
* H2: seven distinct four-element members inside six points force an abundant coordinate, i.e.,
  FC(4, 6) = 7 (Morris).
* H3: the remaining open core, now with at most six four-element members inside any six-point set,
  disjoint-pair constraint on six-point triple configurations, and avoidant-envelope size lower
  bound 7 <= M_i.card (together with M_i.card = 7 -> F.card <= 93).
-/

namespace OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))) (A B C : Finset (Fin m)),
    (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
    A ∈ F → B ∈ F → C ∈ F →
    A.card = 3 → B.card = 3 → C.card = 3 →
    A ≠ B → A ≠ C → B ≠ C →
    (A ∪ B ∪ C).card ≤ 6 →
    (A ∩ B).Nonempty → (A ∩ C).Nonempty → (B ∩ C).Nonempty →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H2 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))) (U : Finset (Fin m))
    (T : Finset (Finset (Fin m))),
    (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
    U.card = 6 → T ⊆ F → T.card = 7 → (∀ A ∈ T, A.card = 4 ∧ A ⊆ U) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H3 : Prop :=
  ∀ (m r : ℕ) (F : Finset (Finset (Fin m))),
  let c (p : _ → Prop) [DecidablePred p] := (F.filter p).card
  13 ≤ m → 2 * m - 1 ≤ r → 2 * F.card + m ≤ 2 ^ m → ∅ ∈ F → univ ∈ F →
  (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
  (∃ A ∈ F, A.Nonempty ∧ 2 * A.card < m) →
  (m = 13 → 6 ≤ ((F.filter (fun A => A.card + 7 ≤ m)).biUnion id).card) →
  Function.Injective (fun i => F.filter (i ∈ ·)) →
  Function.Injective (fun i => (F.filter (i ∉ ·)).biUnion id) → F.card = 2 * r + 1 →
  (∀ S ∈ F, S.card = 3 →
  3 ≤ c (fun B => Disjoint B S ∧ (∃ a ∈ S, insert a B ∈ F) ∧ (∃ d ∈ S, insert d B ∉ F)) ∧
  c (fun A => (A ∩ S).card = 2) + 3 ≤ c (fun A => (A ∩ S).card = 1)) →
  (∀ S ∈ F, S.card = 4 →
  2 ≤ ((F ×ˢ S).filter (fun p => Disjoint p.1 S ∧ insert p.2 p.1 ∈ F ∧ (∃ d ∈ S, insert d p.1 ∉ F))).card) →
  (∀ S ∈ F, c (Disjoint · S) ≤ c (S ⊆ ·) ∧ (3 ≤ S.card →
  S.card ≤ (S.card - 2) * c (fun X => 1 ≤ (X ∩ S).card ∧ 2 * (X ∩ S).card < S.card ∧ (X \ S) ∪ (S \ X) ∉ F))) →
  (∀ i j, i ≠ j → c (fun A => i ∈ A ∧ j ∈ A) < c (fun A => i ∉ A ∧ j ∉ A) ∧
  ∃ M ∈ F, M = (F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id ∧ 3 ≤ M.card) →
  (∀ i, ∃ M ∈ F, M = (F.filter (i ∉ ·)).biUnion id ∧ 7 ≤ M.card ∧ (M.card = 7 → F.card ≤ 93) ∧
  F.card + 2 * M.card + 2 * M.card.choose 2 < 2 ^ (M.card + 1)) →
  (∀ T ⊆ F, (∀ A ∈ T, A.card = 3) →
  (T.card = 3 → 6 ≤ (T.biUnion id).card ∧ ((T.biUnion id).card = 6 → ∃ A ∈ T, ∃ B ∈ T, A ≠ B ∧ Disjoint A B)) ∧
  (T.card = 4 → 8 ≤ (T.biUnion id).card)) →
  (∀ U, U.card = 6 → c (fun A => A.card = 4 ∧ A ⊆ U) ≤ 6) →
  (∀ U, U.card = 5 → (∃ i ∈ U, U.erase i ∉ F) ∧ (∀ S ∈ F, S.card = 3 → S ⊆ U → ∃ a ∈ S, U.erase a ∉ F) ∧
  (∀ A ∈ F, ∀ B ∈ F, A.card = 3 → B.card = 3 → A ≠ B → A ⊆ U → B ⊆ U → ∀ x ∈ A ∩ B, U.erase x ∉ F)) →
  2 * (∑ A ∈ F, A.card) < m * F.card → (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
  (∀ G ⊆ F, G.Nonempty → G ≠ {∅} → (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) →
  ∃ k, 38234 * G.card ≤ 100000 * (G.filter (k ∈ ·)).card) → ∃ k, F.card ≤ 2 * c (k ∈ ·)

section Helpers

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

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  classical
  intro h1 h2 h3 m r F hm hr hcap hempty huniv huc hmin3 hsubhalf hsup13 hsep hinjM hodd
    htriples hquads hrefl hpair henv ht hfc avg hnI hyu
  by_contra hno
  have hdisj6 : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A.card = 3 → B.card = 3 → C.card = 3 →
      A ≠ B → A ≠ C → B ≠ C → (A ∪ B ∪ C).card = 6 →
      Disjoint A B ∨ Disjoint A C ∨ Disjoint B C := by
    intro A hA B hB C hC cA cB cC hAB hAC hBC hU6
    by_contra hnd
    simp only [not_or, Finset.not_disjoint_iff_nonempty_inter] at hnd
    exact hno (h1 m F A B C huc hA hB hC cA cB cC hAB hAC hBC (by omega) hnd.1 hnd.2.1 hnd.2.2)
  have hfc46 : ∀ U : Finset (Fin m), U.card = 6 →
      (F.filter (fun A => A.card = 4 ∧ A ⊆ U)).card ≤ 6 := by
    intro U hU6
    by_contra! hgt
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgt
    exact hno (h2 m F U T huc hU6 (hTsub.trans (Finset.filter_subset _ _)) hTcard
      (fun A hA => (Finset.mem_filter.mp (hTsub hA)).2))
  have henv7 : ∀ i : Fin m, ∃ M ∈ F, M = (F.filter (i ∉ ·)).biUnion id ∧
      7 ≤ M.card ∧ (M.card = 7 → F.card ≤ 93) ∧
      F.card + 2 * M.card + 2 * M.card.choose 2 < 2 ^ (M.card + 1) := by
    intro i
    obtain ⟨M, hMF, hMeq, hMpow⟩ := henv i
    let D := F.filter (i ∉ ·)
    have hDF : D ⊆ F := Finset.filter_subset _ _
    have hsubM : ∀ A ∈ D, A ⊆ M := by
      intro A hA
      rw [hMeq]
      exact Finset.subset_biUnion_of_mem id hA
    have hfi_lt : 2 * (F.filter (i ∈ ·)).card < F.card :=
      lt_of_not_ge (fun hle => hno ⟨i, hle⟩)
    have hpart := Finset.card_filter_add_card_filter_not (s := F) (p := (i ∈ ·))
    have hD_ge : r + 1 ≤ D.card := by
      change (F.filter (i ∈ ·)).card + D.card = F.card at hpart
      omega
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
      have hTF : T ⊆ F := hTsub.trans ((Finset.filter_subset _ _).trans hDF)
      have hT3 : ∀ A ∈ T, A.card = 3 := fun A hA => (Finset.mem_filter.mp (hTsub hA)).2
      have h8 := (ht T hTF hT3).2 hTcard
      have hUsub : T.biUnion id ⊆ M :=
        Finset.biUnion_subset.mpr (fun A hA => hsubM A (Finset.mem_filter.mp (hTsub hA)).1)
      have hUle := (Finset.card_le_card hUsub).trans hM7
      omega
    have hM7 : 7 ≤ M.card := by
      by_contra! hlt7
      have hM6 : M.card ≤ 6 := by omega
      have h6le : 6 ≤ Fintype.card (Fin m) := by simpa using (by omega : 6 ≤ m)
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
    exact ⟨M, hMF, hMeq, hM7, hM7_93, hMpow⟩
  have ht' : ∀ T ⊆ F, (∀ A ∈ T, A.card = 3) →
      (T.card = 3 → 6 ≤ (T.biUnion id).card ∧
        ((T.biUnion id).card = 6 → ∃ A ∈ T, ∃ B ∈ T, A ≠ B ∧ Disjoint A B)) ∧
      (T.card = 4 → 8 ≤ (T.biUnion id).card) := by
    intro T hTF hT3
    refine ⟨fun hTcard => ⟨(ht T hTF hT3).1 hTcard, fun hU6 => ?_⟩, (ht T hTF hT3).2⟩
    obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := Finset.card_eq_three.mp hTcard
    have hU6' : (A ∪ B ∪ C).card = 6 := by
      simpa [Finset.biUnion_insert, Finset.union_assoc] using hU6
    rcases hdisj6 A (hTF (by simp)) B (hTF (by simp)) C (hTF (by simp))
        (hT3 A (by simp)) (hT3 B (by simp)) (hT3 C (by simp)) hAB hAC hBC hU6' with
      h | h | h
    · exact ⟨A, by simp, B, by simp, hAB, h⟩
    · exact ⟨A, by simp, C, by simp, hAC, h⟩
    · exact ⟨B, by simp, C, by simp, hBC, h⟩
  exact hno (h3 m r F hm hr hcap hempty huniv huc hmin3 hsubhalf hsup13 hsep hinjM hodd
    htriples hquads hrefl hpair henv7 ht' hfc46 hfc avg hnI hyu)

end OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
