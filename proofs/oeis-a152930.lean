import OMAStatements.S_oeis_a152930

open OMA.S_oeis_a152930 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a152930.main := by
  have hs : √621 ^ 2 = 621 := Real.sq_sqrt (by norm_num)
  have h0 : √621 ≠ 0 := by positivity
  have E : ∀ k, a (k + 1) = (7 + 177 / √621) / 2 * ((25 + √621) / 2) ^ k + (7 - 177 / √621) / 2 * ((25 - √621) / 2) ^ k := fun k => by
    norm_num [a, RR, SS, lamb, delt, dd, aa, bb, cc, lucR, fibR, Nat.fib_add_two]
    rw [show 2 * ((25 + √621) * (1 / 2)) - 17 - 8 = √621 by ring]; field_simp; ring
  have R : ∀ k, a (k + 3) = 25 * a (k + 2) - a (k + 1) := fun k => by
    rw [E, E, E]
    linear_combination ((7 + 177 / √621) / 2 * ((25 + √621) / 2) ^ k + (7 - 177 / √621) / 2 * ((25 - √621) / 2) ^ k) / 4 * hs
  have a1 : a 1 = 7 := by rw [show 1 = 0 + 1 from rfl, E]; ring
  have a2 : a 2 = 176 := by rw [show 2 = 1 + 1 from rfl, E]; field_simp; ring
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simpa using R k
  rw [show (1 - 25 * X + X ^ 2 : ℝ⟦X⟧) = 1 - X ^ 1 * 25 + X ^ 2 by ring, show (X * (7 + X) : ℝ⟦X⟧) = X ^ 1 * 7 + X ^ 2 by ring]
  simp only [← map_ofNat (C (R := ℝ))]
  ext (_ | _ | _ | m) <;>
    simp only [mul_sub, mul_add, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  all_goals try (norm_num [a1, a2, show a 0 = 0 from if_pos rfl]; done)
  rw [show m + 1 + 1 + 1 = m + 3 from rfl]; simp; rw [R]; ring
