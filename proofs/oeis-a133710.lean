import OMAStatements.S_oeis_a133710

namespace A133710Proof

open OMA.S_oeis_a133710

theorem T_eq (m l : ℕ) : T m l = if l = 1 then 1
    else (∑ i ∈ Finset.range l, (-1) ^ i * (l.choose i : ℤ) *
        ((2 ^ (l - i) + m - 2).choose m : ℤ)) -
      ∑ i : Fin l, if (i : ℕ) = 0 then 0 else (Nat.stirlingSecond l i : ℤ) * T m i := by
  rw [T]

theorem fin_sum_eq (m l : ℕ) :
    (∑ i : Fin l, if (i : ℕ) = 0 then 0 else (Nat.stirlingSecond l i : ℤ) * T m i) =
      ∑ i ∈ Finset.range l, if i = 0 then 0 else (Nat.stirlingSecond l i : ℤ) * T m i :=
  Fin.sum_univ_eq_sum_range (fun i => if i = 0 then 0 else (Nat.stirlingSecond l i : ℤ) * T m i) l

theorem sum2 (f : ℕ → ℤ) : ∑ i ∈ Finset.range 2, f i = f 0 + f 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]

theorem sum3 (f : ℕ → ℤ) : ∑ i ∈ Finset.range 3, f i = f 0 + f 1 + f 2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

theorem T_one (m : ℕ) : T m 1 = 1 := by
  rw [T_eq, if_pos (rfl : (1 : ℕ) = 1)]

theorem T_two (m : ℕ) : T m 2 = ((m + 2).choose m : ℤ) - 3 := by
  rw [T_eq, if_neg (show ¬ (2 : ℕ) = 1 by norm_num), fin_sum_eq, sum2, sum2,
    if_pos (rfl : (0 : ℕ) = 0), if_neg (show ¬ (1 : ℕ) = 0 by norm_num), T_one]
  have p0 : (2 : ℕ) ^ (2 - 0) = 4 := by norm_num
  have p1 : (2 : ℕ) ^ (2 - 1) = 2 := by norm_num
  have e0 : 2 ^ (2 - 0) + m - 2 = m + 2 := by omega
  have e1 : 2 ^ (2 - 1) + m - 2 = m := by omega
  rw [e0, e1, Nat.choose_self, show Nat.choose 2 0 = 1 by decide,
    show Nat.choose 2 1 = 2 by decide, show Nat.stirlingSecond 2 1 = 1 by decide]
  push_cast
  ring

theorem T_three (m : ℕ) :
    T m 3 = ((m + 6).choose m : ℤ) - 6 * ((m + 2).choose m : ℤ) + 11 := by
  rw [T_eq, if_neg (show ¬ (3 : ℕ) = 1 by norm_num), fin_sum_eq, sum3, sum3,
    if_pos (rfl : (0 : ℕ) = 0), if_neg (show ¬ (1 : ℕ) = 0 by norm_num),
    if_neg (show ¬ (2 : ℕ) = 0 by norm_num), T_one, T_two]
  have p0 : (2 : ℕ) ^ (3 - 0) = 8 := by norm_num
  have p1 : (2 : ℕ) ^ (3 - 1) = 4 := by norm_num
  have p2 : (2 : ℕ) ^ (3 - 2) = 2 := by norm_num
  have e0 : 2 ^ (3 - 0) + m - 2 = m + 6 := by omega
  have e1 : 2 ^ (3 - 1) + m - 2 = m + 2 := by omega
  have e2 : 2 ^ (3 - 2) + m - 2 = m := by omega
  rw [e0, e1, e2, Nat.choose_self, show Nat.choose 3 0 = 1 by decide,
    show Nat.choose 3 1 = 3 by decide, show Nat.choose 3 2 = 3 by decide,
    show Nat.stirlingSecond 3 1 = 1 by decide, show Nat.stirlingSecond 3 2 = 3 by decide]
  push_cast
  ring

open PowerSeries

private noncomputable def B (d : ℕ) : ℚ⟦X⟧ :=
  mk (fun n => ((d + n).choose d : ℚ))

private lemma coeff_B (d n : ℕ) : coeff n (B d) = ((n + d).choose n : ℚ) := by
  rw [B, coeff_mk, Nat.add_comm d n, Nat.choose_symm_add]

private lemma B_mul (d : ℕ) : B d * (1 - X) ^ (d + 1) = 1 :=
  mk_add_choose_mul_one_sub_pow_eq_one ..

end A133710Proof

open A133710Proof OMA.S_oeis_a133710 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a133710.main := by
  let A : ℚ⟦X⟧ := mk (fun n => if n = 0 then 0 else (a n : ℚ))
  have cA (n : ℕ) : coeff n A = if n = 0 then 0 else (a n : ℚ) := coeff_mk _ _
  have series : A = B 6 - C 6 * B 2 + C 11 * B 0 - C 6 := by
    ext n
    by_cases hn : n = 0
    · subst n
      simp only [map_sub, map_add, coeff_C_mul, coeff_C, cA, coeff_B]
      norm_num
    · simp [cA, hn, coeff_B, coeff_C_mul, coeff_C_of_ne_zero hn, a, T_three]
  have gf : A * (1 - X) ^ 7 =
      X ^ 2 * (3 + 14 * X - 51 * X ^ 2 + 60 * X ^ 3 - 31 * X ^ 4 + 6 * X ^ 5) := by
    rw [series]
    simp only [map_ofNat]
    linear_combination B_mul 6 - 6 * (1 - X) ^ 4 * B_mul 2 + 11 * (1 - X) ^ 6 * B_mul 0
  refine ⟨?_, gf⟩
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have den : A * (1 - X) ^ 7 =
      A - A * X ^ 1 * C 7 + A * X ^ 2 * C 21 - A * X ^ 3 * C 35 +
        A * X ^ 4 * C 35 - A * X ^ 5 * C 21 + A * X ^ 6 * C 7 - A * X ^ 7 := by
    simp only [map_ofNat]
    ring
  have num : (X ^ 2 * (3 + 14 * X - 51 * X ^ 2 + 60 * X ^ 3 - 31 * X ^ 4 + 6 * X ^ 5) : ℚ⟦X⟧) =
      X ^ 2 * C 3 + X ^ 3 * C 14 - X ^ 4 * C 51 + X ^ 5 * C 60 -
        X ^ 6 * C 31 + X ^ 7 * C 6 := by
    simp only [map_ofNat]
    ring
  have h := congrArg (coeff (j + 8)) (den.symm.trans (gf.trans num))
  simp (disch := omega) only [map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
    coeff_X_pow, cA, if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub,
    zero_mul, add_zero, sub_zero] at h
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub]
  exact_mod_cast (show (a (j + 8) : ℚ) =
      7 * (a (j + 7) : ℚ) - 21 * (a (j + 6) : ℚ) + 35 * (a (j + 5) : ℚ) -
        35 * (a (j + 4) : ℚ) + 21 * (a (j + 3) : ℚ) - 7 * (a (j + 2) : ℚ) +
        (a (j + 1) : ℚ) by linarith only [h])

