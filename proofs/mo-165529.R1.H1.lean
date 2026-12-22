import OMAReductions.R_mo_165529_R1
import Mathlib

/-! Agent: codex
Model: gpt-6.2-astra
-/
open scoped ENNReal

theorem OMA.solution : OMA.R_mo_165529_R1.H1 := by
  open OMA.S_mo_165529 in
  intro n
  have hi : inversions (1 : Perm n) = 0 := by
    simp [inversions, show ∀ i j : Fin n, ¬ (i < j ∧ j < i) from
      fun i j h => (lt_asymm h.1 h.2)]
  have ht : (∑ σ : Perm n, ((inversions σ : ℝ≥0∞))⁻¹) = ⊤ := by
    apply top_unique
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun σ : Perm n => ((inversions σ : ℝ≥0∞))⁻¹)
      (fun i _ => bot_le) (Finset.mem_univ (1 : Perm n))
    simpa [hi] using h
  simp [unshifted, ht, ENNReal.top_div, Nat.factorial_ne_zero]
