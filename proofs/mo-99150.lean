import OMAStatements.S_mo_99150
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99150.main := by
  have key : ∀ f : Polynomial ℚ, f ≠ Polynomial.C (f.coeff 0) → Transcendental ℚ f := by
    intro f hf
    apply Polynomial.transcendental
    · intro h; exact hf (Polynomial.eq_C_of_natDegree_eq_zero h)
    · apply mem_nonZeroDivisors_of_ne_zero
      intro h0; apply hf; rw [Polynomial.leadingCoeff_eq_zero] at h0; simp [h0]
  intro f g hf hg
  exact ⟨(Polynomial.algEquivOfTranscendental ℚ f (key f hf)).symm.trans (Polynomial.algEquivOfTranscendental ℚ g (key g hg))⟩
