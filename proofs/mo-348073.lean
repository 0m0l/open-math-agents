import OMAStatements.S_mo_348073
import Mathlib

open Matrix

/-- The shear `!![1, 1; 0, 1]` fixes `e₁`, which forces its offset to be `0`; it then
identifies the distinct vectors `e₂` and `e₁ + e₂`, contradicting injectivity. -/
theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by
  intro B _ ⟨f, hf, hA⟩
  obtain ⟨c, hc⟩ := hA !![1, 1; 0, 1] (by simp [Matrix.det_fin_two])
  have h1 := hc ![1, 0] (by intro h; simpa using congrFun h 0)
  have h2 := hc ![0, 1] (by intro h; simpa using congrFun h 1)
  have e1 : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = ![1, 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e2 : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, 1] = ![1, 1] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [e1] at h1
  have hc0 : c = 0 := by
    have := congrArg (fun t => t - f ![1, 0]) h1
    simpa using this.symm
  rw [e2, hc0, add_zero] at h2
  have := congrFun (hf h2) 0
  simp at this
