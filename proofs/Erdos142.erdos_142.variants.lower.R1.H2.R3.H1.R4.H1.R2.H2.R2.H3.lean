import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2
import Mathlib

theorem cov3test (S U0 U1 U2 E : Finset ℕ) (f0 f1 f2 : ℕ → ℕ)
    (h : ∀ x ∈ S, (∃ j ∈ U0, f0 j = x) ∨ (∃ j ∈ U1, f1 j = x) ∨ (∃ j ∈ U2, f2 j = x) ∨ x ∈ E) :
    S.card ≤ (U0.filter (fun j => f0 j ∈ S)).card + (U1.filter (fun j => f1 j ∈ S)).card
      + (U2.filter (fun j => f2 j ∈ S)).card + E.card := by
  classical
  obtain ⟨F0, hF0⟩ : ∃ F0, F0 = U0.filter (fun j => f0 j ∈ S) := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1, F1 = U1.filter (fun j => f1 j ∈ S) := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2, F2 = U2.filter (fun j => f2 j ∈ S) := ⟨_, rfl⟩
  rw [← hF0, ← hF1, ← hF2]
  have hsub : S ⊆ F0.image f0 ∪ F1.image f1 ∪ F2.image f2 ∪ E := by
    intro x hx
    rcases h x hx with ⟨j, hj, e⟩ | ⟨j, hj, e⟩ | ⟨j, hj, e⟩ | hE
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, ?_, e⟩)))
      rw [hF0]
      exact Finset.mem_filter.mpr ⟨hj, by rw [e]; exact hx⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, ?_, e⟩)))
      rw [hF1]
      exact Finset.mem_filter.mpr ⟨hj, by rw [e]; exact hx⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, ?_, e⟩))
      rw [hF2]
      exact Finset.mem_filter.mpr ⟨hj, by rw [e]; exact hx⟩
    · exact Finset.mem_union_right _ hE
  have a0 : (F0.image f0).card ≤ F0.card := Finset.card_image_le
  have a1 : (F1.image f1).card ≤ F1.card := Finset.card_image_le
  have a2 : (F2.image f2).card ≤ F2.card := Finset.card_image_le
  have b1 := Finset.card_le_card hsub
  have b2 := Finset.card_union_le (F0.image f0 ∪ F1.image f1 ∪ F2.image f2) E
  have b3 := Finset.card_union_le (F0.image f0 ∪ F1.image f1) (F2.image f2)
  have b4 := Finset.card_union_le (F0.image f0) (F1.image f1)
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2.H3 := by
  intro N S hN hS
  constructor
  · intro r hr j hj
    have hjI := Finset.mem_Icc.mp hj
    have hrle : r ≤ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      omega
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have hcov := cov3test S (Finset.Icc 1 ((N - 0) / 3)) (Finset.Icc 1 ((N - 1) / 3))
      (Finset.Icc 1 ((N - 2) / 3)) {1, 2}
      (fun j => 0 + 3 * j) (fun j => 1 + 3 * j) (fun j => 2 + 3 * j) ?_
    · have hE : ({1, 2} : Finset ℕ).card = 2 := by simp
      rw [hE] at hcov
      simpa using hcov
    · intro x hx
      have hx' := Finset.mem_Icc.mp (hS hx)
      by_cases hsmall : x ≤ 2
      · right; right; right
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have h3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases h3 with h3 | h3 | h3
      · left
        refine ⟨x / 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        omega
      · right; left
        refine ⟨(x - 1) / 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        omega
      · right; right; left
        refine ⟨(x - 2) / 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        omega
