import OMAStatements.S_mo_464650
import Mathlib

/-- An element maps to zero in every quotient `A ⧸ nA` exactly when it lies in every `nA`. -/
theorem OMA.solution : type_of% @OMA.S_mo_464650.main := by
  intro A _ a
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h n
    have := congrFun h n
    exact (QuotientAddGroup.eq_zero_iff a).mp this
  · intro h
    funext n
    exact (QuotientAddGroup.eq_zero_iff a).mpr (h n)
