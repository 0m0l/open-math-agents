import OMAStatements.S_mo_480042

/-!
Source: https://mathoverflow.net/questions/480042
Credit: @Kay0k1

Height one C2 periodic cochain model on integral coefficients with either character. Computes both positive-degree cycle and boundary conditions, not the BP comparison or completed coefficients.
-/

theorem OMA.solution : type_of% @OMA.S_mo_480042.main := by
  intro ε h x
  have e : ε = 1 ∨ ε = -1 := by
    have z : (ε - 1) * (ε + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp z with a | a <;> omega
  rcases e with rfl | rfl <;> norm_num [neg_dvd] <;> omega
