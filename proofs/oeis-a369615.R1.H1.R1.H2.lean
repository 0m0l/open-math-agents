import OMAReductions.R_oeis_a369615_R1_H1_R1

-- Step oeis-a369615.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a369615.R1.H1.R1
-- Credit: @zepedroc

namespace A369Germain

/-- An odd power of 3 is 3 modulo 4. -/
private theorem three_pow_odd_mod_four {k : ℕ} (hk : Odd k) : 3 ^ k % 4 = 3 := by
  obtain ⟨j, rfl⟩ := hk
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- Difference of squares over the natural numbers. -/
private theorem pred_mul_succ {N : ℕ} (h : 1 ≤ N) : (N - 1) * (N + 1) = N * N - 1 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : (1 + M) * (1 + M) = M * (1 + M + 1) + 1 := by ring
  rw [e, Nat.add_sub_cancel, Nat.add_sub_cancel_left]

end A369Germain

theorem OMA.solution : OMA.R_oeis_a369615_R1_H1_R1.H2 := by
  intro k hodd hk hq
  have hcop : Nat.Coprime 3 (2 * k + 1) :=
    (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
  -- Fermat: 3 ^ (2 * k) = 3 ^ (q - 1) is 1 modulo q = 2 * k + 1
  have hfer : 3 ^ (2 * k) ≡ 1 [MOD 2 * k + 1] := by
    have h := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hq, Nat.add_sub_cancel] at h
  have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hdvd : 2 * k + 1 ∣ (3 ^ k - 1) * (3 ^ k + 1) := by
    rw [A369Germain.pred_mul_succ h1, ← pow_add, ← two_mul]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mp hfer.symm
  have hmod4 := A369Germain.three_pow_odd_mod_four hodd
  have hc2 : Nat.Coprime (2 * k + 1) 2 :=
    (Nat.coprime_primes hq Nat.prime_two).mpr (by omega)
  rcases (Nat.Prime.dvd_mul hq).mp hdvd with hd | hd
  · left
    have h2 : 3 ^ k - 1 = (3 ^ k - 1) / 2 * 2 := by omega
    rw [h2] at hd
    exact Nat.Coprime.dvd_of_dvd_mul_right hc2 hd
  · right
    have h4 : 3 ^ k + 1 = (3 ^ k + 1) / 4 * (2 * 2) := by omega
    rw [h4] at hd
    exact Nat.Coprime.dvd_of_dvd_mul_right (hc2.mul_right hc2) hd
