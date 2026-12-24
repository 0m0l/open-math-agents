import OMAStatements.S_oeis_a251743

open PowerSeries

namespace OMA.S_oeis_a251743

theorem gform (n : ℕ) : (a n : ℚ) = (3 * 2 ^ n + 2 ^ (1 + 2 * n) - 5) / 3 := by
  induction n with
  | zero => norm_num [a]
  | succ n ih =>
    have e : a (n + 1) = a n + (2 ^ (n + 1) + Nat.choose (2 ^ (n + 1)) 2) := by
      unfold a
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [e]
    push_cast [Nat.cast_choose_two, ih]
    ring

theorem coeffG (m : ℕ) : coeff m G = (3 * 2 ^ m + 2 ^ (1 + 2 * m) - 5) / 3 := by
  unfold G
  rw [coeff_mk]
  split_ifs with h
  · subst h; norm_num
  · exact gform m

end OMA.S_oeis_a251743

open OMA.S_oeis_a251743 in
theorem OMA.solution : type_of% @OMA.S_oeis_a251743.main := by
  refine ⟨fun n _ => gform n, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    qify
    simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega, Nat.add_sub_cancel, gform]
    ring
  · rw [show G * ((X - 1) * (2 * X - 1) * (4 * X - 1))
        = C 8 * (G * X ^ 3) - C 14 * (G * X ^ 2) + C 7 * (G * X ^ 1) - G by
        simp only [map_ofNat]; ring,
      show X * (8 * X - 3 : PowerSeries ℚ) = C 8 * X ^ 2 - C 3 * X ^ 1 by simp only [map_ofNat]; ring]
    ext n
    simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeffG]
    rcases n with _ | _ | _ | n
    · norm_num
    · norm_num
    · norm_num
    · simp only [show n + 1 + 1 + 1 - 3 = n from by omega, show n + 1 + 1 + 1 - 2 = n + 1 from by omega,
        show n + 1 + 1 + 1 - 1 = n + 2 from by omega]
      simp
      ring
