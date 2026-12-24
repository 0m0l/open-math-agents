import OMAReductions.R_oeis_a099154_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a099154_R1_H2_R1.H1 := by
  intro k _ hk
  subst hk
  unfold OMA.S_oeis_a099154.twinPrimesInSquareInterval
  have hsub : ({45821, 46049} : Finset ℕ) ⊆ (Finset.Icc (214 ^ 2) ((214 + 1) ^ 2)).filter
      (fun p => p + 2 ≤ (214 + 1) ^ 2 ∧ Nat.Prime p ∧ Nat.Prime (p + 2)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair (by norm_num)] at h2
  exact h2
