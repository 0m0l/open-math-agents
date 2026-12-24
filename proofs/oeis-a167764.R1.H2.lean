import OMAReductions.R_oeis_a167764_R1

theorem OMA.solution : OMA.R_oeis_a167764_R1.H2 := by
  unfold OMA.R_oeis_a167764_R1.H2
  have h3 : OMA.S_oeis_a167764.primeConcat 3 =
      OMA.S_oeis_a167764.concat (OMA.S_oeis_a167764.primeConcat 2) (Nat.nth Nat.Prime 2) :=
    OMA.R_oeis_a167764_R1.primeConcat_succ 2
  have hd : Nat.digits 10 5 = [5] := Nat.digits_of_lt 10 5 (by norm_num) (by norm_num)
  rw [h3, OMA.R_oeis_a167764_R1.concat_eq, Nat.nth_prime_two_eq_five, hd]
  have h10 : (5 : ℕ) ∣ 10 ^ [5].length := by norm_num
  exact dvd_add (dvd_mul_of_dvd_right h10 _) dvd_rfl
