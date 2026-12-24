import OMAReductions.R_oeis_a379240_R1_H2_R1

namespace OMA.R_oeis_a379240_R1_H2_R1_H2_R1

open OMA.S_oeis_a379240

/-- Moderate exponents at all preceding primes keep the carry below
the residue necessary for a collision. -/
def H1 : Prop :=
  ∀ n k : ℕ,
    (∀ l < k, n.factorization (pr l) ≤ if l = 0 then 3 else pr l ^ 2 + 1) →
    (∑ l ∈ Finset.range k, n.factorization (pr l) * P l) / P k ≤ pr k - 2

/-- Each input must already have an exponent above the stated bound
at a prime below the first differing carry. -/
def H2 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i ≠ j → 0 < A376418 i → 0 < A376418 j →
    Squarefree (i / i.gcd j) → Squarefree (j / i.gcd j) →
    i.factorization 2 / 2 = j.factorization 2 / 2 →
    deriv i = deriv j → A085731 i = A085731 j →
    (∃ k : ℕ,
      let a := (∑ l ∈ Finset.range k, i.factorization (pr l) * P l) / P k
      let b := (∑ l ∈ Finset.range k, j.factorization (pr l) * P l) / P k
      a = b ∧ a % pr k = pr k - 1 ∧
        ((i.factorization (pr k) = 0 ∧ j.factorization (pr k) = 1) ∨
         (j.factorization (pr k) = 0 ∧ i.factorization (pr k) = 1)) ∧
        (∃ l < k, (if l = 0 then 3 else pr l ^ 2 + 1) < i.factorization (pr l)) ∧
        (∃ l < k, (if l = 0 then 3 else pr l ^ 2 + 1) < j.factorization (pr l))) →
    A376418 i ≠ A376418 j

theorem main : H1 → H2 → OMA.R_oeis_a379240_R1_H2_R1.H2 := by
  intro bound remaining i j hi hj hne hD hE sqi sqj two hd hg ⟨k, equal, residue, exponents⟩
  let a := (∑ l ∈ Finset.range k, i.factorization (pr l) * P l) / P k
  let b := (∑ l ∈ Finset.range k, j.factorization (pr l) * P l) / P k
  change a = b at equal
  change a % pr k = pr k - 1 at residue
  have hp : 2 ≤ pr k := (Nat.prime_nth_prime k).two_le
  have lower : pr k - 1 ≤ a := by
    have h := Nat.mod_le a (pr k)
    rwa [residue] at h
  have bad (n : ℕ)
      (hc : pr k - 1 ≤ (∑ l ∈ Finset.range k, n.factorization (pr l) * P l) / P k) :
      ∃ l < k, (if l = 0 then 3 else pr l ^ 2 + 1) < n.factorization (pr l) := by
    by_contra! h
    have := bound n k h
    omega
  have lower' : pr k - 1 ≤ b := equal ▸ lower
  exact remaining i j hi hj hne hD hE sqi sqj two hd hg
    ⟨k, equal, residue, exponents, bad i lower, bad j lower'⟩

end OMA.R_oeis_a379240_R1_H2_R1_H2_R1
