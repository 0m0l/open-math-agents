import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ q e : ℕ, (1 + q ^ e).factorization 3 =
    if q % 3 = 2 ∧ Odd e then (q + 1).factorization 3 + e.factorization 3 else 0

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ q ∈ n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q)),
      (q + 1).factorization 3 ≤ A

def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ q ∈ n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q)),
      (n.factorization q).factorization 3 ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1.H1 := by
  rintro hlocal ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, fun n hn => ?_⟩
  have h := congrArg (fun m : ℕ => m.factorization 3)
    (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 2), zero_add] at h
  rw [← h]
  change (∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 3) ≤ A + B
  unfold H1 at hlocal
  simp_rw [hlocal]
  rw [← Finset.sum_filter, Finset.sum_add_distrib]
  exact Nat.add_le_add (hA n hn) (hB n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1
