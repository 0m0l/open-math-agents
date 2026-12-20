import OMAStatements.S_mo_416483
import Mathlib

open OMA.S_mo_416483

theorem OMA.solution : type_of% @OMA.S_mo_416483.main := by
  refine ⟨fun _ => -1, ⟨1, fun x _ => by simp⟩, ⟨2, by norm_num, fun x _ => by norm_num⟩, ?_⟩
  rintro ⟨G, hG⟩
  have h1 := hG Real.sin Real.contDiff_sin Real.sin_zero Real.sin_pi
  have h0 := hG (fun _ => 0) contDiff_const rfl rfl
  have e1 : dirichletOperator (fun _ => -1) Real.sin = fun _ => 0 := by
    funext x
    unfold dirichletOperator
    rw [Real.deriv_sin, Real.deriv_cos']
    simp
  have e0 : dirichletOperator (fun _ => -1) (fun _ => (0 : ℝ)) = fun _ => 0 := by
    funext x
    unfold dirichletOperator
    simp
  rw [e1] at h1
  rw [e0] at h0
  rw [h0] at h1
  have hx : Real.pi / 2 ∈ OMA.S_mo_416483.Interval := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have := congrFun h1 ⟨Real.pi / 2, hx⟩
  simp at this
