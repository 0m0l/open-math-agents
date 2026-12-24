import OMAStatements.S_mo_123163

open OMA.S_mo_123163

theorem OMA.solution : type_of% @OMA.S_mo_123163.main := by
  intro a b ha hb
  constructor
  · intro x y h
    change 0 < (b * x * x + a * y * y) / 2
    apply div_pos _ (by norm_num)
    rcases h with hx | hy
    · have hp := mul_pos hb (sq_pos_of_ne_zero hx)
      have hn := mul_nonneg ha.le (sq_nonneg y)
      linarith only [hp, hn, show b * x * x = b * x ^ 2 by ring,
        show a * y * y = a * y ^ 2 by ring]
    · have hn := mul_nonneg hb.le (sq_nonneg x)
      have hp := mul_pos ha (sq_pos_of_ne_zero hy)
      linarith only [hp, hn, show b * x * x = b * x ^ 2 by ring,
        show a * y * y = a * y ^ 2 by ring]
  · intro u v
    change (b * (4 / b) * u + a * (4 / a) * v) / 2 = 2 * (u + v)
    field_simp [ha.ne', hb.ne'] <;> ring
