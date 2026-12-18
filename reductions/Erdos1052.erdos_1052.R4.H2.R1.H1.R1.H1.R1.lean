import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1

-- The order of a nonzero residue modulo five is one, two, or four.
def H1 : Prop :=
  ∀ q e : ℕ, 5 ∣ 1 + q ^ e →
    (q % 5 = 4 ∧ Odd e) ∨ ((q % 5 = 2 ∨ q % 5 = 3) ∧ e % 4 = 2)

-- Bound the number of prime powers that can supply a factor of five.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q =>
      (q % 5 = 4 ∧ Odd (n.factorization q)) ∨
      ((q % 5 = 2 ∨ q % 5 = 3) ∧ n.factorization q % 4 = 2))).card ≤ C

-- Bound the multiplicity supplied by any one prime power.
def H3 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    (1 + q ^ n.factorization q).factorization 5 ≤ D

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1.H1 := by
  rintro hres ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨C * D, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun q =>
    (q % 5 = 4 ∧ Odd (n.factorization q)) ∨
    ((q % 5 = 2 ∨ q % 5 = 3) ∧ n.factorization q % 4 = 2))
  have hsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have heq := congrArg (fun m : ℕ => m.factorization 5)
    (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (5 : ℕ) ∣ 2), zero_add] at heq
  calc
    n.factorization 5 = ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 5 :=
      heq.symm
    _ = ∑ q ∈ S, (1 + q ^ n.factorization q).factorization 5 := by
      symm
      apply Finset.sum_subset hsub
      intro q hq hout
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hout (Finset.mem_filter.mpr ⟨hq, hres q _ hd⟩)
    _ ≤ ∑ _q ∈ S, D := Finset.sum_le_sum fun q hq => hD n hn q (hsub hq)
    _ = S.card * D := by simp
    _ ≤ C * D := Nat.mul_le_mul_right D (hC n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1
