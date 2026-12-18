import OMAReductions.R_Erdos20_erdos_20_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Step Erdos20.erdos_20.R1.H2.R2.H1.R1.H2.R1.H1: Sort the histogram viewed in the order dual with the library sorting permutation; monotone in the dual order is antitone in the usual one.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1_H2_R1.H1 := by
  show ∀ (N : ℕ) (μ : Fin N → ℕ), ∃ σ : Equiv.Perm (Fin N), Antitone (μ ∘ σ)
  intro N μ
  refine ⟨Tuple.sort (fun i => OrderDual.toDual (μ i)), ?_⟩
  intro i j hij
  have h := Tuple.monotone_sort (fun i => OrderDual.toDual (μ i)) hij
  exact h
