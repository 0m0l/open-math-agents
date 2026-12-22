import OMAReductions.R_oeis_a033502_R1_H1_R1
import Mathlib

open scoped Classical

theorem OMA.solution : OMA.R_oeis_a033502_R1_H1_R1.H1 := by
  intro B hB
  refine ⟨3, hB, ?_⟩
  let W : Finset ℕ := {3, 13, 52, 58, 82, 102, 128, 133, 137}
  have hW_card : W.card = 9 := by decide
  have hsub : W ⊆ (Finset.range (3 ^ 5)).filter (fun n =>
      IsPrimePow (6 * (14*n+13) + 1) ∧ IsPrimePow (12 * (14*n+13) + 1) ∧
      IsPrimePow (18 * (14*n+13) + 1)) := by
    intro n hn
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hn
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, (by norm_num : Nat.Prime _).isPrimePow,
        (by norm_num : Nat.Prime _).isPrimePow, (by norm_num : Nat.Prime _).isPrimePow⟩
  have hle := Finset.card_le_card hsub
  omega
