import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := by
  classical
  intro n F hn h0 hU hmin hinj hMF
  let M (j : Fin n) := (F.filter (j ∉ ·)).biUnion id
  let I := (univ : Finset (Fin n)).image M
  have top_not_image : (univ : Finset (Fin n)) ∉ I := by
    intro h
    obtain ⟨j, -, hj⟩ := mem_image.mp h
    have hM : j ∈ M j := hj ▸ mem_univ j
    obtain ⟨A, hA, hjA⟩ := mem_biUnion.mp hM
    exact (mem_filter.mp hA).2 hjA
  have empty_not_image : (∅ : Finset (Fin n)) ∉ I := by
    intro h
    obtain ⟨j, -, hj⟩ := mem_image.mp h
    exact (hMF j).2.ne_empty hj
  have empty_not_top : (∅ : Finset (Fin n)) ≠ univ := by
    have hi : (⟨0, hn⟩ : Fin n) ∈ univ := mem_univ _
    intro h
    rw [← h] at hi
    exact notMem_empty _ hi
  have empty_not_insert : (∅ : Finset (Fin n)) ∉ insert univ I := by
    simp [empty_not_top, empty_not_image]
  let E : Finset (Finset (Fin n)) := insert ∅ (insert univ I)
  have hEF : E ⊆ F := by
    intro A hA
    rcases mem_insert.mp hA with rfl | hA
    · exact h0
    rcases mem_insert.mp hA with rfl | hA
    · exact hU
    obtain ⟨j, -, rfl⟩ := mem_image.mp hA
    exact (hMF j).1
  have hEc : E.card = n + 2 := by
    dsimp [E, I]
    rw [card_insert_of_notMem empty_not_insert, card_insert_of_notMem top_not_image,
      card_image_of_injective _ hinj]
    simp
  have hEs : ∑ A ∈ E, A.card = n + ∑ j : Fin n, (M j).card := by
    dsimp [E]
    rw [sum_insert empty_not_insert, sum_insert top_not_image]
    simp only [card_empty, zero_add, card_univ, Fintype.card_fin, I]
    rw [sum_image (fun _ _ _ _ h => hinj h)]
  have hrest : ∑ _A ∈ F \ E, 3 ≤ ∑ A ∈ F \ E, A.card := by
    refine sum_le_sum fun A hA => hmin A (mem_sdiff.mp hA).1 ?_
    exact nonempty_iff_ne_empty.mpr (fun e => (mem_sdiff.mp hA).2 (e ▸ mem_insert_self _ _))
  rw [sum_const_nat (fun _ _ => rfl), card_sdiff_of_subset hEF, hEc] at hrest
  have htotal := sum_sdiff (f := fun A : Finset (Fin n) => A.card) hEF
  change n + (∑ j : Fin n, (M j).card) + 3 * (F.card - (n + 2)) ≤ ∑ A ∈ F, A.card
  omega
