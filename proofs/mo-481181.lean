import OMAStatements.S_mo_481181

/-!
Source: https://mathoverflow.net/questions/481181
Credit: @Kay0k1

Necessary first-order condition for a flat associative deformation of a commutative coordinate algebra: the antisymmetric first coefficient is a biderivation. Only the Leibniz identity in the second argument is stated; no Hopf reconstruction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_481181.main := by
  intro R _ B h x y z
  have a := h x y z
  have b := h y x z
  have c := h y z x
  rw [mul_comm y x] at b
  rw [mul_comm z x] at c
  linear_combination -a + b - c
