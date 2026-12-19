import OMAStatements.S_mo_195560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_195560.main := by
  intro X E S _ _ _ r p dx de ds H D K z h k t n m hK hH4 hrH hrD hdx hz hp0 hpz hn ht
  have hK4 : K ^ 4 = D * (D ^ 3 - 20 * D ^ 2 * H + 150 * D * H ^ 2 - 500 * H ^ 3) +
      (625 : ℤ) • H ^ 4 := by
    rw [hK, zsmul_eq_mul]; push_cast; ring
  rw [hK4, map_add, map_zsmul, hH4, hdx]
  have hrQ : r (D ^ 3 - 20 * D ^ 2 * H + 150 * D * H ^ 2 - 500 * H ^ 3) =
      p (-(n ^ 2 - m) + 20 * h * n - 150 * h ^ 2) * z + p (-n * m + 20 * h * m - 500 * h ^ 3) := by
    simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, hrH, hrD]
    linear_combination (-z + p n - 20 * p h) * hz
  rw [hrQ, map_add, hpz, hp0, add_zero]
  have hm : m = 10 * h ^ 2 - t + k * n := by linear_combination ht
  have hα : -(n ^ 2 - m) + 20 * h * n - 150 * h ^ 2 =
      (-65 : ℤ) • h ^ 2 + (15 : ℤ) • (h * k) - t := by
    rw [zsmul_eq_mul, zsmul_eq_mul, hm, hn]; push_cast; ring
  rw [hα, map_sub, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
  ring
