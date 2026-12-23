import OMAStatements.S_mo_414033
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.Group.PUnit

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414033.main) := by
  intro h
  obtain ⟨e⟩ := h PUnit ℝ PUnit
  have he : e.symm (ContinuousMap.const PUnit (0 : ℝ)) =
      e.symm (ContinuousMap.const PUnit (1 : ℝ)) := by
    exact Subsingleton.elim _ _
  have h01 : (0 : ℝ) = 1 :=
    congrArg (fun f : C(PUnit, ℝ) => f PUnit.unit) (e.symm.injective he)
  exact zero_ne_one h01
