import OMAStatements.S_mo_369183

/-!
Source: https://mathoverflow.net/questions/369183
Credit: @Kay0k1

Quadratic distribution step for cyclotomic ratios at opposite roots, including the nonvanishing needed for iteration. No classification of Euler systems.
-/

theorem OMA.solution : type_of% @OMA.S_mo_369183.main := by
  intro K _ x a ha hx hy
  rw [ha.neg_pow, ← pow_mul]
  constructor
  · rw [div_mul_div_comm, mul_comm 2 a, pow_mul]
    congr 1 <;> ring
  · exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hy)) (sub_ne_zero.mpr (Ne.symm hx))
