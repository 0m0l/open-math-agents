import OMAStatements.S_mo_471239
import Mathlib

open OMA.S_mo_471239 in
theorem OMA.solution : type_of% @OMA.S_mo_471239.main := by
  refine ⟨fun x y => ?_, fun x y hxy => ?_⟩
  · have hD : (0:ℝ) < 1 + x^2 + y^2 := by positivity
    have hQ : HasDerivAt (fun t : ℝ => t / (1 + t^2 + y^2))
        ((1 * (1 + x^2 + y^2) - x * (2 * x)) / (1 + x^2 + y^2)^2) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t^2 + y^2) (2 * x) x := by
        have := ((hasDerivAt_pow 2 x).const_add 1).add_const (y^2)
        exact this.congr_deriv (by ring)
      exact (hasDerivAt_id' x).div h1 hD.ne'
    have hP : HasDerivAt (fun t : ℝ => -t / (1 + x^2 + t^2))
        ((-1 * (1 + x^2 + y^2) - (-y) * (2 * y)) / (1 + x^2 + y^2)^2) y := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + x^2 + t^2) (2 * y) y := by
        have := (hasDerivAt_pow 2 y).const_add (1 + x^2)
        exact this.congr_deriv (by ring)
      exact (hasDerivAt_id' y).neg.div h1 hD.ne'
    simp only [curl, hQ.deriv, hP.deriv]
    field_simp
    ring
  · field_simp
    ring
