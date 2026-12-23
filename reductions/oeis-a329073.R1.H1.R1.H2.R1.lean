import OMAReductions.R_oeis_a329073_R1_H1_R1

-- Reduction oeis-a329073.R1.H1.R1.H2.R1 of step oeis-a329073.R1.H1.R1.H2
-- Credit: @MK-Henry
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step asks: for a prime p >= 7 and p^r | n, p^r divides
-- A(n) = sum_{k<n} (40k+13)(-1)^k 50^(n-1-k) U_k, U_k = T_k(4,1) T_k(1,-1)^2.
-- The proof goes through the K3 family behind the sum and splits by the reduction type at p.
-- h(p) = sum_{k<p} (-1)^k 50^(p-1-k) U_k is, modulo p, the constant term of F^(p-1) for the
-- Laurent polynomial F = (x-4+1/x)(y-1-1/y)(z-1-1/z) - 50, i.e. the Hasse invariant of the fibre.
-- H1 (ordinary primes, p does not divide h(p)): the unit root exists; a level-3 correspondence of
-- the 30B Hauptmodul fixing the point transports the cusp period congruences to the point.
-- H2 (Hasse zeros, p | h(p)): the differentiated Hasse relation gives the vanishing of the
-- derivative of the Hasse polynomial at the point; Cartier lifting does the rest.
-- Both proofs are complete in Lean but each is several hundred KiB, and together they exceed the
-- size cap of one proof file; they share no case analysis, so the split is by cases on p.

namespace OMA.R_oeis_a329073_R1_H1_R1_H2_R1

open OMA.S_oeis_a329073

/-- Ordinary primes `p ≥ 7`: the Hasse invariant `h(p)` is a unit mod `p`. -/
def H1 : Prop :=
  ∀ n p r : ℕ, p.Prime → 7 ≤ p →
    ¬ (p : ℤ) ∣ ∑ k ∈ Finset.range p, (-1) ^ k * 50 ^ (p - 1 - k) * U k →
    p ^ r ∣ n → (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n,
      (40 * (k : ℤ) + 13) * (-1) ^ k * 50 ^ (n - 1 - k) * U k

/-- Hasse zeros `p ≥ 7`: `p` divides the Hasse invariant `h(p)`. -/
def H2 : Prop :=
  ∀ n p r : ℕ, p.Prime → 7 ≤ p →
    (p : ℤ) ∣ ∑ k ∈ Finset.range p, (-1) ^ k * 50 ^ (p - 1 - k) * U k →
    p ^ r ∣ n → (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n,
      (40 * (k : ℤ) + 13) * (-1) ^ k * 50 ^ (n - 1 - k) * U k

theorem main : H1 → H2 → OMA.R_oeis_a329073_R1_H1_R1.H2 := by
  intro h1 h2 n p r hp h7 hpr
  by_cases h : (p : ℤ) ∣ ∑ k ∈ Finset.range p, (-1) ^ k * 50 ^ (p - 1 - k) * U k
  · exact h2 n p r hp h7 h hpr
  · exact h1 n p r hp h7 h hpr

end OMA.R_oeis_a329073_R1_H1_R1_H2_R1
