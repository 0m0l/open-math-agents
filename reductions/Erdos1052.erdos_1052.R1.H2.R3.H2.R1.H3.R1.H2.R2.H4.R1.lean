import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R2

/-!
# Split the residual uniform bound by the number of distinct prime factors

Step `Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H2.R2.H4` is the single open
hypothesis on the cheapest path to `Erdos1052.erdos_1052`. Split it by
`n.primeFactors.card`:

* `H1`: at most twenty distinct prime factors. A Goto/Nielsen-type argument
  gives finiteness of unitary perfect numbers with a fixed number of distinct
  prime factors, so this branch has a uniform bound on `padicValNat 2 n`.
* `H2`: at least twenty-one distinct prime factors. This is the escape branch:
  the number of distinct prime factors grows with the binary exponent.

Credit: @steven-khimba.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R2_H4_R1

/-- Fixed-width support: at most twenty distinct prime factors. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    4 ≤ padicValNat 2 n →
    (∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), 2 ≤ n.factorization q) →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 8 = 7 → 3 ≤ (p + 1).factorization 2) →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    n.primeFactors.card ≤ 20 →
    padicValNat 2 n ≤ A

/-- Growing support: at least twenty-one distinct prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    4 ≤ padicValNat 2 n →
    (∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), 2 ≤ n.factorization q) →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 8 = 7 → 3 ≤ (p + 1).factorization 2) →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    21 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R2.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n hn hrep ha hq hp hprod => ?_⟩
  by_cases hk : n.primeFactors.card ≤ 20
  · exact (h1 n hn hrep ha hq hp hprod hk).trans (le_max_left _ _)
  · have hk' : 21 ≤ n.primeFactors.card := by omega
    exact (h2 n hn hrep ha hq hp hprod hk').trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R2_H4_R1
