import OMAStatements.S_oeis_a176967

open PowerSeries OMA.S_oeis_a176967 in
theorem OMA.solution : type_of% @OMA.S_oeis_a176967.main := by
  intro n hn
  have L : ∀ n, aList n = (List.range (n + 1)).map a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, ← ih]
      rcases n with _ | n
      · rfl
      simp [aList, ih]
      conv_rhs => unfold a; simp [aList, ih]
  have hrec (n : ℕ) : a (n + 2) = ∑ p ∈ Finset.range (n + 2), a p * a (n + 1 - p) - (n + 2) + 1 := by
    show (aList (n + 2)).getD (n + 2) 0 = _
    simp [aList, L]
    exact Finset.sum_congr rfl fun p hp => by simp_all
  set G : ℚ⟦X⟧ := mk fun n => (a n : ℚ) with hG
  have hA : X * G ^ 2 - G + 1 + C 4 * X - X * (X * mk fun n => ((1 + n).choose 1 : ℚ)) = 0 := by
    ext (_ | _ | k)
    · simp [hG, show a 0 = 1 from rfl]
    · simp only [map_add, map_sub, coeff_succ_X_mul, coeff_C_mul]
      simp [hG, pow_two, coeff_mul, show a 0 = 1 from rfl, show a 1 = 5 from rfl]
      norm_num
    · simp only [map_add, map_sub, coeff_succ_X_mul, coeff_C_mul]
      simp [hG, coeff_X, pow_two, coeff_mul, hrec, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      ring
  simp only [map_ofNat] at hA
  have hT : ((1 - X) * (1 - 2 * X * G)) ^ 2 = 1 - 6 * X - 7 * X ^ 2 + 32 * X ^ 3 - 16 * X ^ 4 := by
    linear_combination 4 * X * ((1 - X) ^ 2 * hA + X ^ 2 * mk_add_choose_mul_one_sub_pow_eq_one (S := ℚ) 1)
  have hD : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ =>
    Derivation.map_natCast _ k
  have dT := congrArg (d⁄dX ℚ) hT
  simp only [map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul,
    nsmul_eq_mul, derivative_one, hD] at dT
  have hL : C (-4 : ℚ) * G + C (-4 : ℚ) * (X * d⁄dX ℚ G) +
      X ^ 1 * (C 20 * G + C 28 * (X * d⁄dX ℚ G)) + X ^ 2 * (C (-36) * G + C 4 * (X * d⁄dX ℚ G)) +
      X ^ 3 * (C 36 * G + C (-156) * (X * d⁄dX ℚ G)) + X ^ 4 * (C 192 * (X * d⁄dX ℚ G)) +
      X ^ 5 * (C (-64) * (X * d⁄dX ℚ G)) =
      C (-4) * X ^ 0 + C (-20) * X ^ 1 + C 96 * X ^ 2 + C (-96) * X ^ 3 + C 32 * X ^ 4 := by
    simp only [map_neg, map_ofNat]
    linear_combination (1 - X) * (1 - 2 * X * G) * dT -
      2 * (-(1 - 2 * X * G) - 2 * (1 - X) * (G + X * d⁄dX ℚ G)) * hT
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have key := congrArg (coeff (j + 5)) hL
  have hθ (m : ℕ) : coeff m (X * d⁄dX ℚ G) = m * coeff m G := by
    cases m <;> simp [coeff_succ_X_mul, coeff_derivative, mul_comm]
  simp only [map_add, coeff_C_mul, coeff_X_pow_mul', hθ, coeff_X_pow] at key
  simp [hG] at key
  apply Int.cast_injective (α := ℚ)
  push_cast at key ⊢
  simp at key ⊢
  linear_combination (-1/4) * key
