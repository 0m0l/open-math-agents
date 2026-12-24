import OMAStatements.S_mo_33281

/-!
Source: https://mathoverflow.net/questions/33281
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)

Effective Siegel example over the integers for the genus-one quartic y² = x⁴ + 1. Consecutive squares give the complete integral locus and height bound one. This elementary argument does not effectivize Parshin or Faltings.
-/

theorem OMA.solution : type_of% @OMA.S_mo_33281.main := by
  intro x y
  constructor
  · intro h
    have a : x^2 < |y| := by
      by_contra! e
      nlinarith [sq_abs y, mul_self_le_mul_self (abs_nonneg y) e]
    have b : x^2 + 1 ≤ |y| := by omega
    have c := mul_self_le_mul_self (by positivity) b
    rw [← pow_two, ← pow_two |y|, sq_abs] at c
    have z : x = 0 := by nlinarith [sq_nonneg x]
    subst x
    have : (y - 1) * (y + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with l | l <;> omega
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num
