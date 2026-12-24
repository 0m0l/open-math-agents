import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R4.H2.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R4.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @NathanNT
-- H2 := ∀ n r : ℕ, Erdos1052.IsUnitaryPerfect n → r.Prime → r ≠ 2 →     ∀ T : Finset ℕ, T ⊆ n.primeFactors → 2 ∉ T →     (∀ q ∈ T, r ∣ 1 + q ^ n.factorization q) →     (1 + 2 ^ n.factorization 2).factorization r + T.card ≤ n.factorization r

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n r hn hr hne T hT h2 hdiv
  let v (q : ℕ) := (1 + q ^ n.factorization q).factorization r
  have large : 2 < r := by have := hr.two_le; omega
  have total : (∑ q ∈ n.primeFactors, v q) = n.factorization r := by
    have h := congrArg (fun m : ℕ => m.factorization r)
      (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_lt large, zero_add] at h
    exact h
  have cost : T.card ≤ ∑ q ∈ T, v q := by
    calc
      T.card = ∑ _q ∈ T, (1 : ℕ) := by simp
      _ ≤ ∑ q ∈ T, v q := Finset.sum_le_sum fun q hq =>
        hr.factorization_pos_of_dvd (by positivity) (hdiv q hq)
  change v 2 + T.card ≤ n.factorization r
  rw [← total]
  by_cases mem : 2 ∈ n.primeFactors
  · have sub : insert 2 T ⊆ n.primeFactors := Finset.insert_subset mem hT
    have h := Finset.sum_le_sum_of_subset (f := v) sub
    rw [Finset.sum_insert h2] at h
    exact (Nat.add_le_add_left cost _).trans h
  · have nd : ¬ 2 ∣ n := fun h => mem (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hn.2.ne'⟩)
    have z : v 2 = 0 := by
      unfold v
      rw [Nat.factorization_eq_zero_of_not_dvd nd, pow_zero]
      exact Nat.factorization_eq_zero_of_lt large
    rw [z, zero_add]
    exact cost.trans (Finset.sum_le_sum_of_subset hT)
