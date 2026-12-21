import OMAStatements.S_mo_416285
import Mathlib

open OMA.S_mo_416285

private lemma xne (i : Bool) : (MvPowerSeries.X i : S) ≠ 0 := by
  rw [MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero]
  refine ⟨Finsupp.single i 1, ?_⟩
  simp

private lemma nu (i : Bool) : ¬ IsUnit (MvPowerSeries.X i : S) := by
  intro h
  simpa using h.map (MvPowerSeries.constantCoeff (σ := Bool) (R := ℚ))

private lemma sx : Solution X := by
  refine ⟨?_, nu _, Y + X^2, ?_⟩
  · exact xne false
  · simp [D, X, Y]

private lemma sy : Solution Y := by
  refine ⟨?_, nu _, Y*(1+Y), ?_⟩
  · exact xne true
  · simp [D, X, Y] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_416285.main := by
  refine ⟨sx, sy, ?_⟩
  refine ⟨mul_ne_zero sx.1 sy.1, ?_, ?_⟩
  · intro h
    exact sx.2.1 (isUnit_of_mul_isUnit_left h)
  · refine ⟨(Y+X^2)+Y*(1+Y), ?_⟩
    simp [D, X, Y, Derivation.leibniz, smul_eq_mul] <;> ring
