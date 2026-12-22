import OMAStatements.S_mo_158241
import Mathlib
open CategoryTheory Limits HomotopicalAlgebra
 theorem OMA.solution : type_of% @OMA.S_mo_158241.main := by
  intro S _ M _ _ _ H D _ _ L _ A _ i e R η _ h
  letI : i.HasPointwiseRightKanExtension R := h
  infer_instance
