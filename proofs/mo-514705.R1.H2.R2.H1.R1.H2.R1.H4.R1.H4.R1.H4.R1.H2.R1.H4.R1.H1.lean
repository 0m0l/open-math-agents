import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := by
  classical
  intro n F hU hsep hinj hMF S
  let M (j : Fin n) := (F.filter (j ∉ ·)).biUnion id
  let f (j : Fin n) := (F.filter (j ∈ ·)).card
  let J := univ.filter fun j : Fin n => j ∉ S ∧ ∀ i ∈ S, f j ≤ f i
  have not_mem (j : Fin n) : j ∉ M j := by
    intro h
    obtain ⟨A, hA, hjA⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hA).2 hjA
  have mem_of_frequency (i j : Fin n) (hne : i ≠ j) (hle : f j ≤ f i) : i ∈ M j := by
    by_contra hi
    have sub : F.filter (i ∈ ·) ⊆ F.filter (j ∈ ·) := by
      intro A hA
      obtain ⟨hAF, hiA⟩ := mem_filter.mp hA
      refine mem_filter.mpr ⟨hAF, ?_⟩
      by_contra hjA
      exact hi (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨hAF, hjA⟩, hiA⟩)
    have eq := eq_of_subset_of_card_le sub hle
    obtain ⟨A, hAF, hA⟩ := hsep i j hne
    apply hA
    have hm : A ∈ F.filter (i ∈ ·) ↔ A ∈ F.filter (j ∈ ·) := by rw [eq]
    simpa [hAF] using hm
  have top_not_image : (univ : Finset (Fin n)) ∉ J.image M := by
    intro h
    obtain ⟨j, -, hj⟩ := mem_image.mp h
    exact not_mem j (hj ▸ mem_univ j)
  have sub : insert univ (J.image M) ⊆ F.filter (fun A => S ⊆ A) := by
    intro A hA
    rcases mem_insert.mp hA with rfl | hA
    · exact mem_filter.mpr ⟨hU, subset_univ S⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hA
      obtain ⟨_, hjS, hjf⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hMF j, fun i hi =>
        mem_of_frequency i j (fun e => hjS (e ▸ hi)) (hjf i hi)⟩
  have bound := card_le_card sub
  rw [card_insert_of_notMem top_not_image, card_image_of_injective J hinj] at bound
  exact bound
