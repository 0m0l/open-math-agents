import OMAStatements.S_mo_373642

open OMA.S_mo_373642

namespace OMA.P_mo_373642

theorem coeff_pair (u v w : List Nat) :
    coeff u ([w, v] ++ [v]) = coeff u [w] := by
  by_cases hv : v = u <;> by_cases hw : w = u <;> simp [coeff, hv, hw]

end OMA.P_mo_373642

theorem OMA.solution : type_of% @OMA.S_mo_373642.main := by
  constructor
  · intro u
    exact ⟨OMA.P_mo_373642.coeff_pair u a [7],
      OMA.P_mo_373642.coeff_pair u b [13]⟩
  · decide +kernel
