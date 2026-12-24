import OMAReductions.R_oeis_a341860_R1

/-!
It suffices to find finite sets of primes separately for the odd
prime powers in n. Small powers up to 1000 and primes belonging to
a set closed under the predecessor divisibilities need no hypothesis.

For the other p^e, require p^e to divide some q-1 in the set and allow
an extra factor p^e in the common multiple of the predecessors. Unions
of these sets work simultaneously. The proof constructs k on this union
by raising each prime r to the power v_r(n)+1, with one extra 2.
-/

namespace OMA.R_oeis_a341860_R1_H2_R1

open ArithmeticFunction

/-- Combining the prime sets, including the small cases. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → 1000 < p ^ n.factorization p →
      (¬ ∃ T : Finset ℕ, p ∈ T ∧ ∀ r ∈ T, r.Prime ∧ r-1 ∣ 2 * ∏ s ∈ T, s) →
      ∃ S : Finset ℕ,
        (∀ r ∈ S, r.Prime ∧ r-1 ∣ 2 * p ^ n.factorization p * ∏ s ∈ S, s) ∧
        ∃ q ∈ S, p ^ n.factorization p ∣ q-1) →
    ∃ k : ℕ, 0 < k ∧ carmichael (k ^ 2) = n * k

/-- Remaining prime powers. No Carmichael functions occur in this condition. -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → 0 < e → 1000 < p^e →
    (¬ ∃ T : Finset ℕ, p ∈ T ∧ ∀ r ∈ T, r.Prime ∧ r-1 ∣ 2 * ∏ s ∈ T, s) →
    ∃ S : Finset ℕ,
      (∀ r ∈ S, r.Prime ∧ r-1 ∣ 2 * p^e * ∏ s ∈ S, s) ∧
      ∃ q ∈ S, p^e ∣ q-1

theorem main : H1 → H2 → OMA.R_oeis_a341860_R1.H2 := by
  intro combine primes n hn
  apply combine n (by omega)
  intro p hmem hp2 hbound hbad
  obtain ⟨hp,hd,hn0⟩ := Nat.mem_primeFactors.mp hmem
  exact primes p _ hp hp2 ((hp.dvd_iff_one_le_factorization hn0).mp hd) hbound hbad

end OMA.R_oeis_a341860_R1_H2_R1
