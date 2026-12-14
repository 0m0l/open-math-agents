import OMAReductions.R_oeis_a007374_R1_H2_R1_H2_R1

-- Step oeis-a007374.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a007374.R1.H2.R1.H2.R1
-- Credit: @derek1403

/-!
The block switch `36 -> 13`. From `1806 ^ 2 ∣ x` we get `4 ∣ x` and `9 ∣ x`, so `x = 36 * m`.
Since `8 ∤ x` and `27 ∤ x`, the cofactor `m` is coprime to `6`, hence to `36`, and since
`13 ∤ x` it is coprime to `13`. Then `y = 13 * m` has `φ y = 12 * φ m = φ x` and `y ≠ x`.
-/

theorem OMA.solution : OMA.R_oeis_a007374_R1_H2_R1_H2_R1.H1 := by
  intro x hx hd h8 h27 h13 _
  have h4 : 4 ∣ x := (show 4 ∣ 1806 ^ 2 by norm_num).trans hd
  have h9 : 9 ∣ x := (show 9 ∣ 1806 ^ 2 by norm_num).trans hd
  have h36 : 36 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h4 h9
  obtain ⟨m, rfl⟩ := h36
  clear hd h4 h9
  have hm2 : ¬ 2 ∣ m := fun ⟨k, hk⟩ => h8 ⟨9 * k, by rw [hk]; ring⟩
  have hm3 : ¬ 3 ∣ m := fun ⟨k, hk⟩ => h27 ⟨4 * k, by rw [hk]; ring⟩
  have hm13 : ¬ 13 ∣ m := fun h => h13 (Dvd.dvd.mul_left h 36)
  have c2 : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hm2
  have c3 : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hm3
  have hcop' : Nat.Coprime (2 ^ 2 * 3 ^ 2) m := Nat.Coprime.mul_left (c2.pow_left 2) (c3.pow_left 2)
  have hcop : Nat.Coprime 36 m := by simpa using hcop'
  have hcop13 : Nat.Coprime 13 m :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 13)).2 hm13
  have t36 : Nat.totient 36 = 12 := by
    rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num,
      Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) (3 ^ 2)),
      Nat.totient_prime_pow Nat.prime_two (by norm_num),
      Nat.totient_prime_pow Nat.prime_three (by norm_num)]
    norm_num
  have t13 : Nat.totient 13 = 12 := Nat.totient_prime (by norm_num : Nat.Prime 13)
  refine ⟨13 * m, by omega, by omega, ?_⟩
  rw [Nat.totient_mul hcop13, Nat.totient_mul hcop, t36, t13]
