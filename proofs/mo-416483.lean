import OMAStatements.S_mo_416483
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_416483.main := by
  refine ⟨fun _ => -1, ⟨1, fun x _ => by simp⟩, ⟨1, one_pos, fun x _ => by norm_num⟩, ?_⟩
  rintro ⟨G, hG⟩
  have h1 := hG Real.sin Real.contDiff_sin (by simp) (by simp)
  have h2 := hG (fun _ => 0) contDiff_const rfl rfl
  have : OMA.S_mo_416483.dirichletOperator (fun _ => -1) Real.sin
      = OMA.S_mo_416483.dirichletOperator (fun _ => -1) (fun _ => 0) := by
    funext x
    have e : deriv Real.sin = Real.cos := Real.deriv_sin
    simp [OMA.S_mo_416483.dirichletOperator, e, Real.deriv_cos']
  rw [this, h2] at h1
  have := congrFun h1 ⟨Real.pi/2, by constructor <;> linarith [Real.pi_pos]⟩
  simp at this
