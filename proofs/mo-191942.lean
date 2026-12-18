import OMAStatements.S_mo_191942
import Mathlib

private noncomputable def A (t : ℝ) : ℝ := 1/4 + t^4
private noncomputable def Q (t : ℝ) : ℝ := 1/2 + 19/16*t^2 + 9/16*t^4

private theorem hA (t : ℝ) : A t ≠ 0 := by unfold A; positivity

private noncomputable def H : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.2, p.2 + Q p.2 + A p.2 * (p.1 - p.2))
  invFun p := (p.1 + (p.2 - p.1 - Q p.1) / A p.1, p.1)
  left_inv p := by ext <;> field_simp [hA] <;> ring
  right_inv p := by ext <;> field_simp [hA] <;> ring
  continuous_toFun := by unfold A Q; fun_prop
  continuous_invFun := by unfold A Q; fun_prop (disch := intros; positivity)

theorem OMA.solution : type_of% @OMA.S_mo_191942.main := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans Homeomorph.finTwoArrow
  refine ⟨(e.trans H).trans e.symm, ⟨e.symm (0, 1), Function.minimalPeriod_eq_prime ?_ ?_⟩, fun x h => ?_⟩
  · simp [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ, H, A, Q]
    norm_num
  · simp [Function.IsFixedPt, H, A, Q]
  · have := congrArg e h
    simp [H, Prod.ext_iff] at this
    rw [this.1] at this
    linarith [show 0 < Q (e x).1 by unfold Q; positivity]
