import OMAStatements.S_mo_373265
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373265.main) := by
  intro h
  obtain ⟨g, -, hg⟩ := h ℝ PUnit (0 : StrongDual ℝ (StrongDual ℝ ℝ) →L[ℝ] StrongDual ℝ (StrongDual ℝ PUnit))
    (fun y => ⟨0, Subsingleton.elim _ _⟩) (by
      apply continuous_const)
  have h0 := hg 0
  have h1 := hg (ContinuousLinearMap.apply ℝ ℝ (1:ℝ))
  have : g ((0 : StrongDual ℝ (StrongDual ℝ ℝ) →L[ℝ] StrongDual ℝ (StrongDual ℝ PUnit)) 0) = g ((0 : StrongDual ℝ (StrongDual ℝ ℝ) →L[ℝ] StrongDual ℝ (StrongDual ℝ PUnit)) (ContinuousLinearMap.apply ℝ ℝ (1:ℝ))) := by congr 1
  rw [h0, h1] at this
  have := congrArg (fun z : StrongDual ℝ (StrongDual ℝ ℝ) => z (ContinuousLinearMap.id ℝ ℝ)) this
  simp at this
