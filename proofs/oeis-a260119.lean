import OMAStatements.S_oeis_a260119

open OMA.S_oeis_a260119 in
theorem OMA.solution : type_of% @OMA.S_oeis_a260119.main := by
  intro n hn
  let m := 2 ^ n - 1
  have h₂ := Nat.one_lt_two_pow (Nat.ne_of_gt hn)
  have hm : 0 < m := by omega
  obtain ⟨hp, hc⟩ : a n ∈ {j | 0 < j ∧ m.Coprime (j ^ n - 1)} :=
    Nat.sInf_mem ⟨m, hm, (Nat.coprime_pow_left_iff hn _ _).mp
      ((Nat.coprime_self_sub_right (Nat.one_le_pow n m hm)).mpr (Nat.coprime_one_right _))⟩
  rw [← Nat.not_even_iff_odd]
  rintro ⟨j,hj⟩
  have eq : a n ^ n ≡ j ^ n [MOD m] := by
    rw [hj, ← two_mul, mul_pow]
    simpa [m] using (Nat.modEq_sub h₂.le).mul_right (j ^ n)
  have gcd := (eq.sub_right (Nat.one_le_pow n _ hp) (Nat.one_le_pow n _ (by omega))).gcd_eq
  exact Nat.notMem_of_lt_sInf (by omega : j < a n)
    ⟨by omega, by rwa [Nat.Coprime, Nat.gcd_comm, ← gcd, Nat.gcd_comm]⟩
