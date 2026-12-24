import OMAReductions.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1
import Mathlib

/-!
# Odd-radical bounds by divisibility by three

The prime-count bound can be studied on the two branches distinguished by divisibility
by three. On the 3-free branch the seed has a prime congruent to two modulo three
whose component has even exponent. Both the 2-exponent and the odd prime count are even.
Frey's lower bound is 144 for both quantities.
The layer with 2-exponent eight is empty on both branches.

## References

- M. V. Subbarao and L. J. Warren, Unitary perfect numbers,
  https://doi.org/10.4153/CMB-1966-018-4
- Takeshi Goto, Upper bounds for unitary perfect numbers and unitary harmonic numbers,
  https://doi.org/10.1216/rmjm/1194275935
- S. W. Graham, Unitary Perfect Numbers with Squarefree Odd Part,
  https://www.fq.math.ca/Scanned/27-5/graham.pdf
- H. A. M. Frey, Über unitär perfekte Zahlen, Elemente der Mathematik 33 (1978), 95–96,
  https://www.e-periodica.ch/download/edm-001:1978:33/ocr-fulltext
- M. V. Subbarao, T. J. Cook, R. S. Newberry and J. M. Weber, On unitary perfect numbers,
  https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf
- Tom Maciejewski, Bounded-box reductions in the Subbarao–Warren problem for unitary perfect
  numbers, https://arxiv.org/html/2605.20475v2
- Mathlib, https://github.com/leanprover-community/mathlib4
- Formal Conjectures, https://github.com/google-deepmind/formal-conjectures
- Left to Solve, https://lefttosolve.com/p/Erdos1052.erdos_1052
-/

namespace OMA.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1_H3_R1

/-- The 3-free branch satisfies Frey's bounds and has a repeated seed prime. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    Even (n.factorization 2) ∧ Even (n.primeFactors.erase 2).card ∧
    144 ≤ n.factorization 2 ∧ 144 ≤ (n.primeFactors.erase 2).card ∧
    (∀ p ∈ n.primeFactors.erase 2, p ^ n.factorization p % 3 = 1) ∧
    ∃ p ∈ n.primeFactors.erase 2, p % 3 = 2 ∧ p ∣ (2 ^ n.factorization 2 + 1) ∧
      2 ≤ n.factorization p ∧ Even (n.factorization p)

/-- A fixed odd prime count gives an explicit upper bound for the odd radical. -/
def H2 : Prop :=
  ∀ k n : ℕ, Erdos1052.IsUnitaryPerfect n → (n.primeFactors.erase 2).card ≤ k →
    (∏ p ∈ n.primeFactors.erase 2, p) < 2 ^ (2 ^ (k + 1))

/-- The layer with exact 2-exponent eight is empty. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 ≠ 8

/-- Bound the odd prime count on each of the branches that survive the exclusions. -/
def H4 : Prop :=
  ∃ k₃ kf : ℕ,
    (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 ≠ 8 → 3 ∣ n →
      (n.primeFactors.erase 2).card ≤ k₃) ∧
    (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
      (11 : ℚ) / 10 <
        (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p),
          ((q : ℚ) / ((q : ℚ) - 1))) →
      Even (n.factorization 2) → Even (n.primeFactors.erase 2).card →
      144 ≤ n.factorization 2 → 144 ≤ (n.primeFactors.erase 2).card →
      (∀ p ∈ n.primeFactors.erase 2, p ^ n.factorization p % 3 = 1) →
      (∃ p ∈ n.primeFactors.erase 2, p % 3 = 2 ∧ p ∣ (2 ^ n.factorization 2 + 1) ∧
        2 ≤ n.factorization p ∧ Even (n.factorization p)) →
      (n.primeFactors.erase 2).card ≤ kf)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1.H3 := by
  intro hfree hrad h8 ⟨k₃, kf, hk₃, hkf⟩
  refine ⟨2 ^ (2 ^ (max k₃ kf + 1)), fun n hn hbranch => ?_⟩
  apply le_of_lt (hrad (max k₃ kf) n hn ?_)
  by_cases h3 : 3 ∣ n
  · exact (hk₃ n hn (h8 n hn) h3).trans (le_max_left _ _)
  · obtain ⟨ha, hc, hba, hbc, hmod, hp⟩ := hfree n hn h3
    exact (hkf n hn h3 (hbranch.resolve_left h3) ha hc hba hbc hmod hp).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1_H3_R1
