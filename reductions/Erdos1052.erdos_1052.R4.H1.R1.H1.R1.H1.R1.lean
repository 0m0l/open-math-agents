import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1

open scoped BigOperators

-- Local lifting of the exponent, including the zero-contribution residue classes.
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → 0 < e →
    (1 + p ^ e).factorization 3 =
      if p % 3 = 2 ∧ Odd e then (1 + p).factorization 3 + e.factorization 3 else 0

-- The base and exponent contributions have separate uniform budgets.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∑ p ∈ n.primeFactors, if p % 3 = 2 ∧ Odd (n.factorization p)
      then (1 + p).factorization 3 else 0) ≤ B

def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∑ p ∈ n.primeFactors, if p % 3 = 2 ∧ Odd (n.factorization p)
      then (n.factorization p).factorization 3 else 0) ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1.H1 := by
  rintro hl ⟨B, hb⟩ ⟨C, hc⟩
  refine ⟨B + C, fun n hn => ?_⟩
  have h := congrArg (fun m : ℕ => m.factorization 3)
    (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 2), zero_add] at h
  rw [← h]
  apply le_trans _ (Nat.add_le_add (hb n hn) (hc n hn))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hpos : 0 < n.factorization p := by
    exact (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hp)
      hn.2.ne').mp (Nat.dvd_of_mem_primeFactors hp)
  rw [hl p _ (Nat.prime_of_mem_primeFactors hp) hpos]
  split <;> simp_all

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1
