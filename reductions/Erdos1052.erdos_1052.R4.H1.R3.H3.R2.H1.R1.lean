import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1

open Finset

-- Bound the number of prime powers supplying a factor of five.
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => 5 ∣ 1 + p ^ n.factorization p)).card ≤ C

-- Bound the depth of the congruence for any single prime power.
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, ¬ 5 ^ (D + 1) ∣ 1 + p ^ n.factorization p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2.H1 := by
  rintro ⟨C, hc⟩ ⟨D, hd⟩
  refine ⟨C * D, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun p => 5 ∣ 1 + p ^ n.factorization p)
  have h := congrArg (fun m : ℕ => m.factorization 5)
    (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (5 : ℕ) ∣ 2), zero_add] at h
  calc
    n.factorization 5 = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 5 := h.symm
    _ = ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 5 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hps
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun hdiv => hps (Finset.mem_filter.mpr ⟨hp, hdiv⟩)
    _ ≤ ∑ _p ∈ S, D := by
      apply Finset.sum_le_sum
      intro p hp
      have hnondvd := hd n hn p (Finset.mem_filter.mp hp).1
      have hprime : Nat.Prime 5 := by decide
      exact Nat.le_of_lt_succ (lt_of_not_ge (fun hle => hnondvd
        ((hprime.pow_dvd_iff_le_factorization (by positivity)).mpr hle)))
    _ = S.card * D := by simp
    _ ≤ C * D := Nat.mul_le_mul_right D (hc n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1
