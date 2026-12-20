import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R3.H2
-- Credit: @tharunekam

/-! The odd divisors come from prime factors of the unitary divisor sum and
their successors in the repeated-53 case. The first hypothesis collects the
six dyadic rows of the W154 odd-cofactor certificates and the additional
level-24 obstructions. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R3_H2_R1

/-- Divisors excluded from the odd part of the exponent of 53 at each listed level. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    ∀ row ∈ ([(18, [5, 7, 11, 13, 17, 23, 47, 71, 83, 93, 97]),
           (24, [3, 11, 13, 17, 23, 29, 31, 35, 43, 47, 59, 67, 71, 73, 79, 89, 103, 107, 125, 127, 131, 133, 139, 149, 167, 179, 199, 229]),
           (25, [3, 11, 13, 37, 61, 73, 95, 101, 107, 109, 115, 119]),
           (26, [17, 21, 25, 33, 37, 41, 43, 47, 53, 69, 71, 81, 107, 113]),
           (27, [3, 5, 13, 23, 121]),
           (28, [7, 9, 11, 15, 19, 29, 37, 39, 41, 59, 65, 71, 73, 103, 109, 125])] : List (ℕ × List ℕ)),
      ∀ d ∈ row.2, n.factorization 53 % (2 * (2 ^ row.1 * d)) ≠ 2 ^ row.1 * d

/-- A uniform bound for the remaining exponents after imposing the odd-divisor exclusions. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    (n.factorization 53 % 524288 = 262144 ∨
      (16777216 ∣ n.factorization 53 ∧
        ∀ k ∈ ([29, 32, 34, 36, 38, 40, 43, 45, 49] : List ℕ),
          n.factorization 53 % (2 * 2^k) ≠ 2^k)) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (∀ row ∈ ([(18, [5, 7, 11, 13, 17, 23, 47, 71, 83, 93, 97]),
           (24, [3, 11, 13, 17, 23, 29, 31, 35, 43, 47, 59, 67, 71, 73, 79, 89, 103, 107, 125, 127, 131, 133, 139, 149, 167, 179, 199, 229]),
           (25, [3, 11, 13, 37, 61, 73, 95, 101, 107, 109, 115, 119]),
           (26, [17, 21, 25, 33, 37, 41, 43, 47, 53, 69, 71, 81, 107, 113]),
           (27, [3, 5, 13, 23, 121]),
           (28, [7, 9, 11, 15, 19, 29, 37, 39, 41, 59, 65, 71, 73, 103, 109, 125])] : List (ℕ × List ℕ)),
      ∀ d ∈ row.2, n.factorization 53 % (2 * (2 ^ row.1 * d)) ≠ 2 ^ row.1 * d) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R3.H2 := by
  intro exclusions residual
  obtain ⟨A, bound⟩ := residual
  refine ⟨A, ?_⟩
  intro n hn unique levels a20 a28 a4
  exact bound n hn unique levels a20 a28 a4 (exclusions n hn unique)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R3_H2_R1
