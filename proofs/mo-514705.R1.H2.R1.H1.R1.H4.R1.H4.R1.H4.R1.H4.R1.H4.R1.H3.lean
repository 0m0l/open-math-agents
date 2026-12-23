import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Avoidant-envelope injectivity, non-trivial pairwise joint-avoidant envelopes, and triple
intersection-profile dominance for union-closed counterexamples
(mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3).
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

open Finset

private lemma biUnion_mem {α : Type*} [DecidableEq α] {F B : Finset (Finset α)}
    (huc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F) (hsub : B ⊆ F) (hne : B.Nonempty) :
    B.biUnion id ∈ F := by
  classical
  induction B using Finset.induction_on with
  | empty => simp at hne
  | @insert X B _ ih =>
    have hXF : X ∈ F := hsub (mem_insert_self X B)
    by_cases hBne : B.Nonempty
    · rw [biUnion_insert]
      exact huc X hXF (B.biUnion id) (ih (fun Y hY => hsub (mem_insert_of_mem hY)) hBne)
    · rw [not_nonempty_iff_eq_empty.mp hBne]
      simpa using hXF

lemma prove_h3 : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  classical
  intro m F huniv huc hmin3 hsep hstrict
  refine ⟨?_, ?_, ?_⟩
  · let M (i : Fin m) : Finset (Fin m) := (F.filter (i ∉ ·)).biUnion id
    have havoid (i : Fin m) : i ∉ M i := by
      intro hi
      obtain ⟨X, hX, hiX⟩ := mem_biUnion.mp hi
      exact (mem_filter.mp hX).2 hiX
    have hinside (i : Fin m) (X : Finset (Fin m)) (hX : X ∈ F) (hi : i ∉ X) : X ⊆ M i :=
      fun _ hy => mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨hX, hi⟩, hy⟩
    intro i j heq
    change M i = M j at heq
    apply hsep
    ext X
    simp only [mem_filter]
    by_cases hX : X ∈ F
    · simp only [hX, true_and]
      constructor
      · intro hi
        by_contra hj
        exact havoid i (heq.symm ▸ hinside j X hX hj hi)
      · intro hj
        by_contra hi
        exact havoid j (heq ▸ hinside i X hX hi hj)
    · simp [hX]
  · intro i j _
    let Fi := F.filter (i ∈ ·)
    let Fni := F.filter (i ∉ ·)
    let Fj := F.filter (j ∈ ·)
    have hF := card_filter_add_card_filter_not (s := F) (p := (i ∈ ·))
    have hFi := card_filter_add_card_filter_not (s := Fi) (p := (j ∈ ·))
    have hFni := card_filter_add_card_filter_not (s := Fni) (p := (j ∈ ·))
    have hFj := card_filter_add_card_filter_not (s := Fj) (p := (i ∈ ·))
    have e11 : Fi.filter (j ∈ ·) = F.filter (fun A => i ∈ A ∧ j ∈ A) := by
      ext A; simp [Fi]; tauto
    have e10 : Fi.filter (j ∉ ·) = F.filter (fun A => i ∈ A ∧ j ∉ A) := by
      ext A; simp [Fi]; tauto
    have e01 : Fni.filter (j ∈ ·) = F.filter (fun A => i ∉ A ∧ j ∈ A) := by
      ext A; simp [Fni]; tauto
    have e00 : Fni.filter (j ∉ ·) = F.filter (fun A => i ∉ A ∧ j ∉ A) := by
      ext A; simp [Fni]; tauto
    have ej11 : Fj.filter (i ∈ ·) = F.filter (fun A => i ∈ A ∧ j ∈ A) := by
      ext A; simp [Fj]; tauto
    have ej01 : Fj.filter (i ∉ ·) = F.filter (fun A => i ∉ A ∧ j ∈ A) := by
      ext A; simp [Fj]; tauto
    rw [e11, e10] at hFi
    rw [e01, e00] at hFni
    rw [ej11, ej01] at hFj
    change Fi.card + Fni.card = F.card at hF
    have hsi : 2 * Fi.card < F.card := hstrict i
    have hsj : 2 * Fj.card < F.card := hstrict j
    have h11_pos : 1 ≤ (F.filter (fun A => i ∈ A ∧ j ∈ A)).card :=
      card_pos.mpr ⟨univ, mem_filter.mpr ⟨huniv, mem_univ i, mem_univ j⟩⟩
    let G := F.filter (fun A => i ∉ A ∧ j ∉ A)
    have hG2 : 2 ≤ G.card := by
      dsimp [G]
      omega
    have hMF : G.biUnion id ∈ F := biUnion_mem huc (filter_subset _ _) (card_pos.mp (by omega))
    refine ⟨hMF, ?_⟩
    have hsubG : G ⊆ insert ∅ (G.erase ∅) := by
      intro X hX
      by_cases h0 : X = ∅
      · subst h0
        exact mem_insert_self ∅ _
      · exact mem_insert_of_mem (mem_erase.mpr ⟨h0, hX⟩)
    have hleG : G.card ≤ (G.erase ∅).card + 1 :=
      (card_le_card hsubG).trans (card_insert_le ∅ (G.erase ∅))
    obtain ⟨A₀, hA₀⟩ := card_pos.mp (show 0 < (G.erase ∅).card by omega)
    obtain ⟨hA₀ne, hA₀G⟩ := mem_erase.mp hA₀
    have hA₀F : A₀ ∈ F := (mem_filter.mp hA₀G).1
    have h3 : 3 ≤ A₀.card := hmin3 A₀ hA₀F (nonempty_iff_ne_empty.mpr hA₀ne)
    have hsubM : A₀ ⊆ G.biUnion id := fun x hx => mem_biUnion.mpr ⟨A₀, hA₀G, hx⟩
    exact h3.trans (card_le_card hsubM)
  · intro S hSF
    have hinj : (F.filter (Disjoint · S)).card ≤ (F.filter (S ⊆ ·)).card := by
      apply card_le_card_of_injOn (fun A => A ∪ S)
      · intro A hA
        obtain ⟨hAF, _⟩ := mem_filter.mp (mem_coe.mp hA)
        exact mem_coe.mpr (mem_filter.mpr ⟨huc A hAF S hSF, subset_union_right⟩)
      · intro A hA B hB heq
        dsimp only at heq
        have hdA : Disjoint A S := (mem_filter.mp (mem_coe.mp hA)).2
        have hdB : Disjoint B S := (mem_filter.mp (mem_coe.mp hB)).2
        ext x
        by_cases hxS : x ∈ S
        · have hnA : x ∉ A := disjoint_right.mp hdA hxS
          have hnB : x ∉ B := disjoint_right.mp hdB hxS
          simp [hnA, hnB]
        · simpa [hxS] using Finset.ext_iff.mp heq x
    refine ⟨hinj, ?_⟩
    intro hS3
    have hinc : ∑ A ∈ F, (A ∩ S).card = ∑ k ∈ S, (F.filter (k ∈ ·)).card := by
      calc
        _ = ∑ A ∈ F, ∑ k ∈ S, if k ∈ A then 1 else 0 := by
          apply sum_congr rfl
          intro A _
          have heq : S.filter (· ∈ A) = A ∩ S := by ext x; simp [and_comm]
          rw [← sum_filter, heq]
          simp
        _ = ∑ k ∈ S, ∑ A ∈ F, if k ∈ A then 1 else 0 := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro k _
          rw [← sum_filter]
          simp
    have hsum_strict : ∑ k ∈ S, (2 * (F.filter (k ∈ ·)).card + 1) ≤ ∑ _k ∈ S, F.card :=
      sum_le_sum (fun k _ => hstrict k)
    simp only [sum_add_distrib, ← mul_sum, ← hinc, sum_const, nsmul_eq_mul, mul_one, hS3] at hsum_strict
    have h0_iff (A : Finset (Fin m)) : Disjoint A S ↔ (A ∩ S).card = 0 := by
      rw [disjoint_iff_inter_eq_empty, card_eq_zero]
    have h3_iff (A : Finset (Fin m)) : S ⊆ A ↔ (A ∩ S).card = 3 := by
      constructor
      · intro hsub
        rw [inter_eq_right.mpr hsub, hS3]
      · intro hc3
        have heq : A ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact heq ▸ inter_subset_left
    have hpt1 (A : Finset (Fin m)) :
        1 = (if Disjoint A S then 1 else 0) +
            (if (A ∩ S).card = 1 then 1 else 0) +
            (if (A ∩ S).card = 2 then 1 else 0) +
            (if S ⊆ A then 1 else 0) := by
      have hle : (A ∩ S).card ≤ 3 := hS3 ▸ card_le_card inter_subset_right
      simp only [h0_iff A, h3_iff A]
      split_ifs <;> omega
    have hpt2 (A : Finset (Fin m)) :
        (A ∩ S).card =
          (if (A ∩ S).card = 1 then 1 else 0) +
          2 * (if (A ∩ S).card = 2 then 1 else 0) +
          3 * (if S ⊆ A then 1 else 0) := by
      have hle : (A ∩ S).card ≤ 3 := hS3 ▸ card_le_card inter_subset_right
      simp only [h3_iff A]
      split_ifs <;> omega
    have hcard_split : F.card =
        (F.filter (Disjoint · S)).card +
        (F.filter (fun A => (A ∩ S).card = 1)).card +
        (F.filter (fun A => (A ∩ S).card = 2)).card +
        (F.filter (S ⊆ ·)).card := by
      calc
        F.card = ∑ A ∈ F, 1 := by simp
        _ = ∑ A ∈ F, ((if Disjoint A S then 1 else 0) +
              (if (A ∩ S).card = 1 then 1 else 0) +
              (if (A ∩ S).card = 2 then 1 else 0) +
              (if S ⊆ A then 1 else 0)) := sum_congr rfl (fun A _ => hpt1 A)
        _ = _ := by
          simp only [sum_add_distrib, sum_boole, Nat.cast_id]
    have hinc_split : (∑ A ∈ F, (A ∩ S).card) =
        (F.filter (fun A => (A ∩ S).card = 1)).card +
        2 * (F.filter (fun A => (A ∩ S).card = 2)).card +
        3 * (F.filter (S ⊆ ·)).card := by
      calc
        (∑ A ∈ F, (A ∩ S).card) = ∑ A ∈ F, ((if (A ∩ S).card = 1 then 1 else 0) +
            2 * (if (A ∩ S).card = 2 then 1 else 0) +
            3 * (if S ⊆ A then 1 else 0)) := sum_congr rfl (fun A _ => hpt2 A)
        _ = _ := by
          simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id]
    rw [hcard_split, hinc_split] at hsum_strict
    omega

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3.prove_h3
