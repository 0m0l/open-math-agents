import OMAStatements.S_oeis_a260119

open OMA.S_oeis_a260119 in
theorem OMA.solution : type_of% @OMA.S_oeis_a260119.main := by
  intro n hn
  let m := 2 ^ n - 1
  have h₂ := Nat.one_lt_two_pow (by omega : n ≠ 0)
  have hm : 0 < m := Nat.sub_pos_of_lt h₂
  have pow_pos (j : ℕ) (h : 0 < j) := Nat.one_le_pow n j h
  obtain ⟨hp, hc⟩ : a n ∈ {j | 0 < j ∧ m.Coprime (j ^ n - 1)} :=
    Nat.sInf_mem ⟨m, hm, (Nat.coprime_pow_left_iff hn _ _).mp
      ((Nat.coprime_self_sub_right (pow_pos m hm)).mpr (Nat.coprime_one_right _))⟩
  by_contra h
  obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp h
  have eq : (a n) ^ n ≡ j ^ n [MOD m] := by
    rw [hj, ← two_mul, mul_pow]
    simpa [m] using (Nat.modEq_sub h₂.le).mul_right (j ^ n)
  have gcd := (eq.sub_right (pow_pos _ hp) (pow_pos _ (by omega))).gcd_eq
  exact Nat.notMem_of_lt_sInf (show j < a n by omega)
    ⟨by omega, by rwa [Nat.Coprime, Nat.gcd_comm, ← gcd, Nat.gcd_comm]⟩
