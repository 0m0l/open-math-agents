import OMAStatements.S_mo_378439
import Mathlib

/-!
`u x y = y`: in the first variable it is constant, so its second derivative is zero; in the
second variable it is the identity, whose derivative is the constant `1`, so its second derivative
is zero too. The boundary values are immediate.
-/

theorem OMA.solution : type_of% @OMA.S_mo_378439.main := by
  intro x y
  refine ⟨?_, rfl, rfl⟩
  simp [OMA.S_mo_378439.u]
