import OMAStatements.S_mo_184288
import Mathlib

namespace OMA.MO184288

open OMA.S_mo_184288

open OMA.S_mo_184288

theorem main' : 
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) [CompleteSpace K], IsCompl K (Submodule.orthogonal K)
    := by
  intro H _ _ K _
  exact Submodule.isCompl_orthogonal (K := K)

end OMA.MO184288

theorem OMA.solution : type_of% @OMA.S_mo_184288.main := by
  exact OMA.MO184288.main'
