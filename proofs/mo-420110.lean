import OMAStatements.S_mo_420110
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_420110.main := by
  intro Ω _ n F hF
  refine ⟨fun i j x => F x i j, hF, fun x => ?_⟩
  ext a b
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq']
