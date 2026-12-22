import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2

namespace AlmostPerfectR1H1R2H1Proof

private theorem target_proof :
    ∀ a m : ℕ, 1 ≤ a → Odd m → 1 < m →
      1 + (2 ^ (a + 1) - 1) * ArithmeticFunction.sigma 1 m = 2 * (2 ^ a * m) → ¬ 3 ∣ m := by
  intro a m ha hm_odd hm1 heq h3dvd
  have h2pow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ, mul_comm]
  by_cases ha1 : a = 1
  · subst ha1
    norm_num at heq
    rcases h3dvd with ⟨k, rfl⟩
    omega
  · have ha2 : 2 ≤ a := by omega
    have hpow8 : 8 ≤ 2 ^ (a + 1) := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rcases h3dvd with ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by omega
    have hmem_k : k ∈ (3 * k).divisors :=
      Nat.mem_divisors.mpr ⟨⟨3, by ring⟩, by omega⟩
    have hmem_m : 3 * k ∈ (3 * k).divisors :=
      Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
    have hne : k ≠ 3 * k := by omega
    have hsub : ({k, 3 * k} : Finset ℕ) ⊆ (3 * k).divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmem_k
      · exact hmem_m
    have hsig_ge : 4 * k ≤ ArithmeticFunction.sigma 1 (3 * k) := by
      rw [ArithmeticFunction.sigma_apply]
      calc 4 * k = k ^ 1 + (3 * k) ^ 1 := by ring
        _ = ∑ d ∈ ({k, 3 * k} : Finset ℕ), d ^ 1 := by
              rw [Finset.sum_pair hne]
        _ ≤ ∑ d ∈ (3 * k).divisors, d ^ 1 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have hmul_le : (2 ^ (a + 1) - 1) * (4 * k) ≤
        (2 ^ (a + 1) - 1) * ArithmeticFunction.sigma 1 (3 * k) :=
      Nat.mul_le_mul_left _ hsig_ge
    have hge_rhs : 2 * (2 ^ a * (3 * k)) < 1 + (2 ^ (a + 1) - 1) * (4 * k) := by
      have h1 : 1 ≤ 2 ^ (a + 1) := by omega
      have h2 : (2 ^ (a + 1) - 1) * (4 * k) + 4 * k = 2 ^ (a + 1) * (4 * k) := by
        zify [h1]; ring
      nlinarith
    omega

end AlmostPerfectR1H1R2H1Proof

theorem OMA.solution :
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2.H1 :=
  AlmostPerfectR1H1R2H1Proof.target_proof
