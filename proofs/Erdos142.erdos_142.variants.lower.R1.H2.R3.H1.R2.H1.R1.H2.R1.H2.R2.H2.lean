import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2
import Mathlib

theorem cov2half (S U0 U1 E : Finset ℕ) (f0 f1 : ℕ → ℕ)
    (h : ∀ x ∈ S, (∃ j ∈ U0, f0 j = x) ∨ (∃ j ∈ U1, f1 j = x) ∨ x ∈ E) :
    S.card ≤ (U0.filter (fun j => f0 j ∈ S)).card + (U1.filter (fun j => f1 j ∈ S)).card + E.card := by
  classical
  let F0 := U0.filter (fun j => f0 j ∈ S)
  let F1 := U1.filter (fun j => f1 j ∈ S)
  change S.card ≤ F0.card + F1.card + E.card
  have hsub : S ⊆ (F0.image f0 ∪ F1.image f1) ∪ E := by
    intro x hx
    rcases h x hx with ⟨j, hj, e⟩ | ⟨j, hj, e⟩ | hE
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, by rw [e]; exact hx⟩, e⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, by rw [e]; exact hx⟩, e⟩
    · exact Finset.mem_union_right _ hE
  have b1 := Finset.card_le_card hsub
  have b2 := Finset.card_union_le (F0.image f0 ∪ F1.image f1) E
  have b3 := Finset.card_union_le (F0.image f0) (F1.image f1)
  have a0 : (F0.image f0).card ≤ F0.card := Finset.card_image_le
  have a1 : (F1.image f1).card ≤ F1.card := Finset.card_image_le
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2.H2 := by
  intro N S hN hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have hjI := Finset.mem_Icc.mp hj
    constructor <;> simp only [Finset.mem_Icc] <;> omega
  · intro j hj
    have hjI := Finset.mem_Icc.mp hj
    simp only [Finset.mem_Icc]
    omega
  · intro j hj
    have hjI := Finset.mem_Icc.mp hj
    simp only [Finset.mem_Icc]
    omega
  · have hcov := cov2half S (Finset.Icc 1 (N / 2)) (Finset.Icc 1 (N / 2)) {N}
      (fun j => 0 + j * 1) (fun j => N / 2 + j * 1) ?_
    · have hE : ({N} : Finset ℕ).card = 1 := by simp
      rw [hE] at hcov
      simpa using hcov
    · intro x hx
      have hx' := Finset.mem_Icc.mp (hS hx)
      by_cases h1 : x ≤ N / 2
      · left
        refine ⟨x, Finset.mem_Icc.mpr ⟨hx'.1, h1⟩, ?_⟩
        omega
      by_cases h2 : x ≤ 2 * (N / 2)
      · right; left
        refine ⟨x - N / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        omega
      · right; right
        have hxN : x = N := by omega
        simp [hxN]
