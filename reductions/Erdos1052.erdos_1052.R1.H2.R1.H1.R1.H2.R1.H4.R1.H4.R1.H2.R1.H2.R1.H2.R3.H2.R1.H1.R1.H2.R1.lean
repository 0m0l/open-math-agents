import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1

/-!
For the residual index 3761 in upstream reduction #171403, put
ν₂(n)/2 = 3761k. The finite binary-divisor obstruction excludes every
prime divisor of k through 4096. The case k=1 gives ν₂(n)=7522.
The remaining upper-bound problem concerns proper cofactors with no
prime divisor at most 4096.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1

/-- Every prime of the residual cofactor exceeds 4096. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 41, 53, 97} : Finset ℕ) →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z) →
    padicValNat 2 n % 4 = 2 →
    ∀ k : ℕ, padicValNat 2 n / 2 = 3761 * k →
    ∀ r : ℕ, r.Prime → r ∣ k → 4096 < r

/-- Uniform boundedness for the remaining proper cofactors. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 41, 53, 97} : Finset ℕ) →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ∀ k : ℕ, padicValNat 2 n / 2 = 3761 * k →
    1 < k → (∀ r : ℕ, r.Prime → r ∣ k → 4096 < r) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1.H2 := by
  intro sieve rough
  obtain ⟨A, bound⟩ := rough
  refine ⟨max A 7522, ?_⟩
  intro n hn z hz hzs hs he h20 h28 hm hd
  obtain ⟨k, hk⟩ := hd
  by_cases hlarge : 1 < k
  · exact (bound n hn z hz hzs hs he h20 h28 hm k hk hlarge
      (sieve n hn z hz hzs hs hm k hk)).trans (le_max_left _ _)
  · have small : padicValNat 2 n ≤ 7522 := by omega
    exact small.trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1
