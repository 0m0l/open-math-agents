import OMAStatements.S_mo_150621
import Mathlib
open OMA.S_mo_150621
theorem OMA.solution : type_of% @OMA.S_mo_150621.main := by
  refine ⟨.refl H, { toFun := fun x => (x.1 + |x.2.1|, x.2), invFun := fun x => (x.1 - |x.2.1|, x.2), left_inv := fun x => by simp, right_inv := fun x => by simp, continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }, contDiff_id, fun h => not_differentiableAt_abs_zero ?_⟩
  have := (contDiff_fst.comp (h.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const) : ContDiff ℝ ⊤ fun t : ℝ => ((0 : ℝ), (t, (0 : lp (fun _ : ℕ => ℝ) 2)))))).differentiable (by simp) 0
  simpa [Function.comp_def] using this
