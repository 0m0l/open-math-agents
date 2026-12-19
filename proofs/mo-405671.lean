import OMAStatements.S_mo_405671
import Mathlib

open OMA.S_mo_405671 in
theorem OMA.solution : type_of% @OMA.S_mo_405671.main := by
  classical
  refine ⟨fun _ => 10, fun lastState P _ => ?_⟩
  by_cases h : ∃ (x : ℤ) (fuel : ℕ), result P x fuel = some true
  · refine ⟨0, 0, ?_, ?_⟩
    · simp [equationBits, unsignedBits, binaryWidth]
    · exact ⟨fun _ => h, fun _ => ⟨Fin.elim0, by simp⟩⟩
  · refine ⟨0, 1, ?_, ?_⟩
    · simp [equationBits, unsignedBits, binaryWidth, MvPolynomial.support_one]
      decide
    · constructor
      · rintro ⟨a, ha⟩
        simp at ha
      · intro hx
        exact absurd hx h
