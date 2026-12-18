import OMAStatements.S_mo_418902
import Mathlib

/-!
In a finite-dimensional normed space every submodule is closed, so the closedness
hypothesis in the second condition is automatic and the two conditions coincide.
-/

theorem OMA.solution : type_of% @OMA.S_mo_418902.main := by
  intro G V _ _ _ _ rho
  constructor
  · intro h W _ hW
    exact h W hW
  · intro h W hW
    exact h W (Submodule.closed_of_finiteDimensional W) hW
