import OMAStatements.S_mo_360295
import Mathlib
/-- The commutator loop [a,b] and the constant loop have equal abelianized cochain maps but are not conjugate. -/
theorem OMA.solution : type_of% @OMA.S_mo_360295.main := by
  refine ⟨![FreeGroup.of true, FreeGroup.of false, (FreeGroup.of true)⁻¹, (FreeGroup.of false)⁻¹],
    fun _ => 1,
    { toFun := fun w => ![0, w true, w true + w false, w false]
      map_zero' := by ext i; fin_cases i <;> simp
      map_add' := by intro x y; ext i; fin_cases i <;> simp <;> ring }, ?_, ?_, ?_⟩
  · intro c; ext i; fin_cases i <;> simp [OMA.S_mo_360295.pull₀]
  · intro w; ext i
    fin_cases i <;>
      simp [OMA.S_mo_360295.pull₁, OMA.S_mo_360295.delta]
  · simp only [OMA.S_mo_360295.loop, mul_one, isConj_one_left]
    decide +kernel
