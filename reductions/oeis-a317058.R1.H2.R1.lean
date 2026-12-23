import OMAReductions.R_oeis_a317058_R1

-- Reduction oeis-a317058.R1.H2.R1 of step oeis-a317058.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a317058_R1_H2_R1

/-- Power sums over a multiple of a prime, reduced modulo that prime. -/
def H1 : Prop :=
  ∀ (m k p : ℕ), 0 < k → p.Prime → p ∣ m →
    (∑ i ∈ Finset.range m, i ^ k) ≡
      (if (p - 1) ∣ k then (m / p) * (p - 1) else 0) [MOD p]

/-- A squarefree composite cannot satisfy both divisibilities at every prime factor. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ¬ m.Prime → Squarefree m →
    ¬ (∀ p : ℕ, p.Prime → p ∣ m → (p - 1) ∣ (m - 1) ∧ p ∣ (m / p - 1))

theorem main : H1 → H2 → OMA.R_oeis_a317058_R1.H2 := by
  intro hPowerSum hDivisibility n hn hComposite hSquarefree hCongruent
  apply hDivisibility (n + 1) (by omega) hComposite hSquarefree
  intro p hp hpm
  have hRange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hSum :
      (∑ i ∈ Finset.Icc 1 n, i ^ n) = ∑ i ∈ Finset.range (n + 1), i ^ n := by
    rw [hRange, Finset.sum_insert (by simp)]
    rw [zero_pow (by omega : n ≠ 0), zero_add]
  have hLocal := hPowerSum (n + 1) n p (by omega) hp hpm
  rw [hSum] at hCongruent
  have hAtPrime := hLocal.symm.trans (Nat.ModEq.of_dvd hpm hCongruent)
  by_cases hExponent : (p - 1) ∣ n
  · rw [if_pos hExponent] at hAtPrime
    refine ⟨by simpa using hExponent, ?_⟩
    have hSplit : ((n + 1) / p) * (p - 1) + (n + 1) / p = n + 1 := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le,
        Nat.div_mul_cancel hpm]
    have hQuotient : 1 ≡ (n + 1) / p [MOD p] :=
      Nat.ModEq.add_left_cancel' (((n + 1) / p) * (p - 1)) (by
        calc
          _ ≡ n + 1 [MOD p] := hAtPrime.add_right 1
          _ = _ := hSplit.symm)
    exact hQuotient.dvd'
  · rw [if_neg hExponent] at hAtPrime
    have hImpossible : 1 ≡ 0 [MOD p] :=
      (hAtPrime.add_right 1).trans hpm.modEq_zero_nat
    simp [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hImpossible

end OMA.R_oeis_a317058_R1_H2_R1
