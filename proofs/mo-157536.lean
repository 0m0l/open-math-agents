import OMAStatements.S_mo_157536
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_157536.main := by
  intro E I _ _ W x v hx hv
  refine ⟨fun t i => (W i).add_mem (hx i) ((W i).smul_mem t (hv i)), fun t => ?_⟩
  have := ((hasDerivAt_id t).smul_const v).const_add x
  simpa using this
