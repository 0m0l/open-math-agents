import OMAStatements.S_mo_496313

/-!
Source: https://mathoverflow.net/questions/496313
Credit: @Kay0k1

Curve case conditional on the curvature mass formula and Riemann-Roch lower bound. Positive mass on one patch forces a uniform linear section bound for every tensor power at least twice the genus. No analytic construction of the current.
-/

theorem OMA.solution : type_of% @OMA.S_mo_496313.main := by
  intro d g s patch rest hp hr hd h m hm
  have hd' : 0 < (d : ℝ) := by linarith
  have hd1 : 1 ≤ d := by exact_mod_cast (show 0 < (d : ℝ) from hd')
  have hmd := Nat.mul_le_mul_left m hd1
  specialize h m
  omega
