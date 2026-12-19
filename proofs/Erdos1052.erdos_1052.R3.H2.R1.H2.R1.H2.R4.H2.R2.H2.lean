import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R2

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4.H2.R2
-- Credit: @Stewasev
-- H2 := ∀ n p : ℕ, p ∈ n.primeFactors.erase 2 →     padicValNat 2 (1 + p ^ n.factorization p) = 1 ∨     (p % 4 = 3 ∧ Odd (n.factorization p) ∧ 2 ≤ padicValNat 2 (1 + p ^ n.factorization p))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R2.H2 := by
  have key2 : ∀ x : ℕ, x % 4 = 2 → padicValNat 2 x = 1 := by
    intro x hx
    have hx2 : x = 2 * (x / 2) := by omega
    have hm : ¬ 2 ∣ x / 2 := by omega
    have hm0 : x / 2 ≠ 0 := by omega
    rw [hx2, padicValNat.mul (by norm_num) hm0, padicValNat.self (by norm_num),
      padicValNat.eq_zero_of_not_dvd hm]
  have key4 : ∀ x : ℕ, x % 4 = 0 → x ≠ 0 → 2 ≤ padicValNat 2 x := by
    intro x hx hx0
    have h4 : 2 ^ 2 ∣ x := by
      have : (4:ℕ) ∣ x := Nat.dvd_of_mod_eq_zero hx
      simpa using this
    exact (padicValNat_dvd_iff_le hx0).mp h4
  intro n p hp
  have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
  have hsq : p ^ 2 % 4 = 1 := by
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h <;> simp [Nat.pow_mod, h]
  have hev : ∀ k : ℕ, p ^ (2 * k) % 4 = 1 := by
    intro k
    rw [pow_mul, Nat.pow_mod, hsq, one_pow]; rfl
  rcases Nat.even_or_odd (n.factorization p) with he | he
  · left
    obtain ⟨k, hk⟩ := he
    have : p ^ (n.factorization p) % 4 = 1 := by
      rw [hk, ← two_mul]; exact hev k
    exact key2 _ (by omega)
  · obtain ⟨k, hk⟩ := he
    have hpe : p ^ (n.factorization p) % 4 = p % 4 := by
      rw [hk, pow_succ, Nat.mul_mod, hev k, one_mul, Nat.mod_mod]
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h
    · left; exact key2 _ (by omega)
    · right
      refine ⟨h, ⟨k, hk⟩, key4 _ (by omega) (by omega)⟩

