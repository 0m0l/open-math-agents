import OMAReductions.R_Erdos647_erdos_647_variants_lim_R2
import Mathlib

/-! A single term of a finite supremum is at most the supremum. -/

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_lim_R2.H1 := by
  intro n m hmn M hM
  exact le_trans hM (le_ciSup (f := fun k : Fin n => ArithmeticFunction.sigma 0 (k : ℕ) + (k : ℕ) - n)
    (Set.finite_range _).bddAbove (⟨m, hmn⟩ : Fin n))
