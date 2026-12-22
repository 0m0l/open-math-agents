import OMAStatements.S_mo_508577

open OMA.S_mo_508577

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_508577.main := by
  constructor
  · refine ⟨fun _ => 1, ?_, ?_, ?_⟩
    · intro h
      have h' := congrFun h 0
      change (1 : ZMod 3) = 0 at h'
      exact one_ne_zero h'
    · unfold inPlane
      decide
    · intro w hw
      unfold dot
      simpa only [inPlane, one_mul] using hw
  · unfold reflect inPlane dot isRoot root
    decide +kernel
