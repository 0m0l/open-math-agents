import OMAStatements.S_mo_416483
import Mathlib

/-!
Take `v = -1` (bounded, and `v + 1 ≥ 0`). The operator `u ↦ -u'' - u` sends both `sin` and `0`,
which vanish at `0` and `π`, to the zero function. A left inverse `G` would give
`sin x = 0` on the interval, false at `π / 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_416483.main := by
  refine ⟨fun _ => -1, ⟨1, fun x _ => by simp⟩, ⟨1, one_pos, fun x _ => by norm_num⟩, ?_⟩
  rintro ⟨G, hG⟩
  have h1 := hG Real.sin Real.contDiff_sin Real.sin_zero Real.sin_pi
  have h2 := hG (fun _ => 0) contDiff_const rfl rfl
  have e1 : OMA.S_mo_416483.dirichletOperator (fun _ => -1) Real.sin = fun _ => 0 := by
    funext x
    show -deriv (deriv Real.sin) (x : ℝ) + -1 * Real.sin (x : ℝ) = 0
    rw [Real.deriv_sin, Real.deriv_cos]
    ring
  have e2 : OMA.S_mo_416483.dirichletOperator (fun _ => -1) (fun _ => 0) = fun _ => 0 := by
    funext x
    show -deriv (deriv (fun _ : ℝ => (0 : ℝ))) (x : ℝ) + -1 * (0 : ℝ) = 0
    simp
  rw [e1] at h1
  rw [e2] at h2
  have h3 := h1.symm.trans h2
  have hx : Real.pi / 2 ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h4 := congrFun h3 (⟨Real.pi / 2, hx⟩ : OMA.S_mo_416483.Interval)
  simp at h4
