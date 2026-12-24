import OMAStatements.S_mo_414033
import Mathlib.Analysis.Convex.Contractible

open OMA.S_mo_414033

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414033.main) := by
  intro h
  obtain ⟨e⟩ := h PUnit ℝ PUnit
  have he : ContinuousMap.const PUnit (0 : ℝ) = ContinuousMap.const PUnit (1 : ℝ) :=
    e.symm.injective (Subsingleton.elim _ _)
  exact zero_ne_one (congrArg (fun f : C(PUnit, ℝ) => f PUnit.unit) he)
