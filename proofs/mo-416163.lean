import OMAStatements.S_mo_416163
import Mathlib

/-! Cayley's quartic for the two-by-two-by-two complex tensor. A change of
basis on any of the three indices multiplies the quartic by the square of
the determinant, including for singular changes of basis. -/
open OMA.S_mo_416163

private theorem covariance (g : Mat) (a : Tensor) :
    hyper (act1 g a) = g.det^2 * hyper a ∧
    hyper (act2 g a) = g.det^2 * hyper a ∧
    hyper (act3 g a) = g.det^2 * hyper a := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [hyper, act1, act2, act3, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by
  constructor
  · intro g a hg
    simpa [hg] using covariance g a
  · refine ⟨fun _ _ _ => 0, fun i j k => if i = j ∧ j = k then 1 else 0, ?_⟩
    norm_num [hyper, Fin.isValue]
