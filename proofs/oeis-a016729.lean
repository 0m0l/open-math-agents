import OMAStatements.S_oeis_a016729
import Mathlib

/-! Proof. The coefficient of `X^n` in `mk a * (X^7 - X^6 - X + 1)` is
`a(n-7) - a(n-6) - a(n-1) + a(n)` (terms with negative index absent). For `n ≥ 8` it vanishes by the
defining recurrence `a(n) = a(n-1) + a(n-6) - a(n-7)`; for `n ≤ 7` it is
`0, 1, 1, 0, 0, 1, 1, -2`, the coefficients of `X + X^2 + X^5 + X^6 - 2X^7`. -/

namespace OMA.P_a016729
open OMA.S_oeis_a016729 PowerSeries

theorem result : type_of% @OMA.S_oeis_a016729.main := by
  set f : PowerSeries ℤ := PowerSeries.mk a with hf
  have hL : f * (X ^ 7 - X ^ 6 - X + 1) = f * X ^ 7 - f * X ^ 6 - f * X ^ 1 + f := by ring
  have hR : (X * (-2 * X ^ 6 + X ^ 5 + X ^ 4 + X + 1) : PowerSeries ℤ) =
      (-2 : ℤ) • X ^ 7 + X ^ 6 + X ^ 5 + X ^ 2 + X ^ 1 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [hL, hR]
  ext n
  simp only [map_sub, map_add, map_zsmul, smul_eq_mul, coeff_mul_X_pow', coeff_X_pow, hf, coeff_mk]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | m <;> simp [a] <;> ring

end OMA.P_a016729

theorem OMA.solution : type_of% @OMA.S_oeis_a016729.main := OMA.P_a016729.result
