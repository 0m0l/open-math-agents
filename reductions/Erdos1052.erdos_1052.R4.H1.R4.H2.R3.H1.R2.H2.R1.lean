import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3_H1_R2

/-! Split repeated odd prime multiplicity into repetitions within and across factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3_H1_R2_H2_R1

/-- Extra copies of odd primes within individual unitary divisor sum factors. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
      ∑ q ∈ n.primeFactors, ((1 + q ^ n.factorization q).factorization p - 1)) ≤ A

/-- Extra factors hit by each odd prime after its first occurrence. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
      ((n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)).card - 1)) ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3_H1_R2.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨C, hC⟩
  refine ⟨2 * (A + C), ?_⟩
  intro n hn
  let g := fun q : ℕ => 1 + q ^ n.factorization q
  let S := n.primeFactors.filter (fun p => p ≠ 2)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let excess := fun p : ℕ => ∑ q ∈ n.primeFactors, ((g q).factorization p - 1)
  let hits := fun p : ℕ => (n.primeFactors.filter (fun q => p ∣ g q)).card
  have nz (q : ℕ) : g q ≠ 0 := by dsimp [g]; omega
  have bal : ∏ q ∈ n.primeFactors, g q = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have bound (p : ℕ) (hp : p ∈ R) :
      n.factorization p ≤ 2 * (excess p + (hits p - 1)) := by
    obtain ⟨hm, hp2, he⟩ := Finset.mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors hm
    have hv := congrArg (fun t : ℕ => t.factorization p) bal
    simp only [Nat.factorization_prod_apply (fun q _ => nz q),
      Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_apply, Ne.symm hp2, ite_false,
      zero_add] at hv
    have decomp : n.factorization p = excess p + hits p := by
      rw [← hv]
      dsimp only [excess, hits]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hd : p ∣ g q
      · have pos := pr.factorization_pos_of_dvd (nz q) hd
        rw [if_pos hd]
        omega
      · simp [hd, Nat.factorization_eq_zero_of_not_dvd hd]
    omega
  have sub : R ⊆ S := fun p hp =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  calc
    _ ≤ ∑ p ∈ R, 2 * (excess p + (hits p - 1)) := Finset.sum_le_sum bound
    _ ≤ ∑ p ∈ S, 2 * (excess p + (hits p - 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; exact Nat.zero_le _)
    _ = 2 * ((∑ p ∈ S, excess p) + ∑ p ∈ S, (hits p - 1)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.add_le_add (hA n hn) (hC n hn))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3_H1_R2_H2_R1
