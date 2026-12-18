import OMAReductions.R_oeis_a340088_R1

/-!
For n odd, write n as the product of the distinct prime powers p^(2^i) coming
from the set bits of each prime exponent. The infinitary totient is the product
of these same components diminished by one. H1 is an infinite family with a
bounded number of components; its local proof uses an exhaustive arithmetic
argument on sorted odd prime powers, with no bound on n. The two remaining
regimes distinguish the classical Lehmer obstruction on squarefree inputs from
the proper-power case.
-/

namespace OMA.R_oeis_a340088_R1_H2_R1
open OMA.S_oeis_a340088

/-- Exclude up to five distinct infinitary prime-power components, counting each bit. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 2 ≤ n.primeFactors.card →
    (∑ p ∈ n.primeFactors, (n.factorization p).bitIndices.length) ≤ 5 → a n ≠ 1

/-- The squarefree residual is the classical Lehmer problem with at least six primes. -/
def H2 : Prop := ∀ n : ℕ, Odd n → Squarefree n → 6 ≤ n.primeFactors.card →
    ¬ Nat.totient n ∣ n-1

/-- A nonsquarefree counterexample must contain at least six infinitary components. -/
def H3 : Prop := ∀ n : ℕ, Odd n → ¬ Squarefree n → 2 ≤ n.primeFactors.card →
    6 ≤ (∑ p ∈ n.primeFactors, (n.factorization p).bitIndices.length) → ¬ iphi n ∣ n-1

/-- On squarefree inputs the infinitary totient is exactly Euler's totient. -/
theorem iphi_eq_totient_of_squarefree {n : ℕ} (hn : Squarefree n) : iphi n = Nat.totient n := by
  rw [iphi, Nat.totient_eq_prod_factorization hn.ne_zero, Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]
  simp [Finset.prod_range_succ, show (1 : ℕ).testBit 1 = false by decide]


theorem main : H1 → H2 → H3 → OMA.R_oeis_a340088_R1.H2 := by
  intro small classicalCase mixed n hn hp ha
  have hdiv := OMA.R_oeis_a340088_R1.iphi_dvd_of_a n ha
  by_cases h : (∑ p ∈ n.primeFactors, (n.factorization p).bitIndices.length) ≤ 5
  · exact small n hn hp h ha
  by_cases hs : Squarefree n
  · have count : (∑ p ∈ n.primeFactors, (n.factorization p).bitIndices.length) =
        n.primeFactors.card := by
      apply Eq.trans (Finset.sum_congr rfl (g := fun _ => 1) ?_) (by simp)
      intro p hp'
      rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp')
        (Nat.dvd_of_mem_primeFactors hp')]
      simp
    rw [iphi_eq_totient_of_squarefree hs] at hdiv
    exact classicalCase n hn hs (by omega) hdiv
  · exact mixed n hn hs hp (by omega) hdiv

end OMA.R_oeis_a340088_R1_H2_R1
