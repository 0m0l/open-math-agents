import OMAReductions.R_Erdos1052_erdos_1052_R48_H2_R1
import Mathlib

/-!
# Structural forest exclusion and exponential radical bound for Erdos 1052

We split `OMA.R_Erdos1052_erdos_1052_R48_H2_R1.H2` (uniform boundedness of `v_2(n)` for
unitary perfect numbers) into three hypotheses:

1. `H1` (proved): via the unique-supplier directed forest on simple odd prime factors and
   Weierstrass bounds on Mersenne and R-smooth leaves, no unitary perfect number satisfies
   `¬ 3 ∣ n` and repeated-prime Euler product `∏_{q ∈ R(n)} q / (q - 1) ≤ 11 / 10`.
   This allows arbitrarily many repeated odd primes and arbitrarily large exponents.
2. `H2` (proved): via 2-adic Lifting The Exponent (`v_2(1 + p^e) ≤ v_2(1 + p)`) and the
   Mersenne/non-Mersenne dichotomy, every unitary perfect number obeys the exponent-free
   radical bound `2 ^ v_2(n) < rad_odd(n)`.
3. `H3` (open core): the odd radical `rad_odd(n)` is uniformly bounded on the remaining
   regime where either `3 ∣ n` or `11 / 10 < ∏_{q ∈ R(n)} q / (q - 1)`.

References:
- M. V. Subbarao and L. J. Warren, Unitary perfect numbers, Canad. Math. Bull. 9 (1966), 147-153.
- S. W. Graham, Unitary perfect numbers with squarefree odd part, Fibonacci Quart. 27 (1989), 317-322.
- T. Goto, Upper bounds for unitary perfect numbers and unitary harmonic numbers,
  Rocky Mountain J. Math. 37 (2007), 1557-1576.
-/

namespace OMA.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1

/-- Simple-prime forest exclusion: no unitary perfect number is indivisible by 3 while
having repeated-prime Euler product at most 11 / 10. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p),
      ((q : ℚ) / ((q : ℚ) - 1))) ≤ 11 / 10 → False

/-- Exponent-independent radical bound: 2^(v_2(n)) is strictly smaller than the odd radical. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ^ n.factorization 2 < ∏ p ∈ n.primeFactors.erase 2, p

/-- Open core: uniform bound on the odd radical over unitary perfect numbers divisible by 3
or with repeated-prime Euler product strictly exceeding 11 / 10. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (3 ∣ n ∨ (11 : ℚ) / 10 <
      ∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p),
        ((q : ℚ) / ((q : ℚ) - 1))) →
    (∏ p ∈ n.primeFactors.erase 2, p) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R48_H2_R1.H2 := by
  intro hforest hrad ⟨B, hB⟩
  refine ⟨B, fun n hn => ?_⟩
  by_cases hcond : 3 ∣ n ∨ (11 : ℚ) / 10 <
      ∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p),
        ((q : ℚ) / ((q : ℚ) - 1))
  · have hlt : 2 ^ n.factorization 2 < ∏ p ∈ n.primeFactors.erase 2, p := hrad n hn
    have hle : (∏ p ∈ n.primeFactors.erase 2, p) ≤ B := hB n hn hcond
    exact le_of_lt ((Nat.lt_two_pow_self).trans (hlt.trans_le hle))
  · push Not at hcond
    exact (hforest n hn hcond.1 hcond.2).elim

end OMA.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1
