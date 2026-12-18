import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2.H3 := by
  intro N S hN hS
  classical
  have hsub : S ⊆ insert 1 (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + j * 2 ∈ S)).image (fun j => 0 + j * 2) ∪
      ((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + j * 2 ∈ S)).image (fun j => 1 + j * 2)) := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hS hx)
    rcases Nat.even_or_odd x with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      have : 0 + j * 2 = x := by omega
      rw [this]; exact hx
    · by_cases h0 : j = 0
      · subst h0; exact Finset.mem_insert.mpr (Or.inl (by omega))
      · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
        refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have : 1 + j * 2 = x := by omega
        rw [this]; exact hx
  have h0 := Finset.card_le_card hsub
  have h1 := Finset.card_insert_le 1 (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + j * 2 ∈ S)).image (fun j => 0 + j * 2) ∪
      ((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + j * 2 ∈ S)).image (fun j => 1 + j * 2))
  have h2 := Finset.card_union_le (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + j * 2 ∈ S)).image (fun j => 0 + j * 2))
    (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + j * 2 ∈ S)).image (fun j => 1 + j * 2))
  have h3 := Finset.card_image_le (s := (Finset.Icc 1 (N / 2)).filter (fun j => 0 + j * 2 ∈ S)) (f := fun j => 0 + j * 2)
  have h4 := Finset.card_image_le (s := (Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + j * 2 ∈ S)) (f := fun j => 1 + j * 2)
  omega
