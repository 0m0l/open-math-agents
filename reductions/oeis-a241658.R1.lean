import OMAStatements.S_oeis_a241658

-- Reduction oeis-a241658.R1 of A241658: Smallest semiprime, sp, such that n - sp is a semiprime, or a(n)=0 if there is no such sp.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a241658: the range n <= 1000, and the open tail

The target says every `n > 33` is a sum of two semiprimes, and the only positive exceptions are
`1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33`. This splits it at `n = 1000`.

* `H1` (finite, provable): for `0 < n ≤ 1000`, `n` is not a sum of two semiprimes iff it is listed. Each non-listed `n`
  has an explicit pair of semiprimes (`cardFactors` computed by the kernel), and each listed `n` is excluded by
  checking the at most `34` splittings `a + (n - a)`.
* `H2` (the open tail): every `n > 1000` is a sum of two semiprimes. This is a Goldbach-type problem with exactly two
  prime factors per summand, behind the parity barrier (Chen-type results give `P_2 + P_2` only with at most two
  factors).

`main` combines them.
-/

namespace OMA.R_oeis_a241658_R1

/-- The exception list is exact up to `1000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 1000 → (¬ OMA.S_oeis_a241658.IsSumTwoSemiprimes n ↔
    n ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33} : Finset ℕ))

/-- Every `n > 1000` is a sum of two semiprimes. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → OMA.S_oeis_a241658.IsSumTwoSemiprimes n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241658.main := by
  intro h1 h2
  have hlist : ∀ n : ℕ, n ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33} : Finset ℕ) → n ≤ 33 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · by_cases hle : n ≤ 1000
    · by_contra hnot
      have := (h1 n (by omega) hle).1 hnot
      have := hlist n this
      omega
    · exact h2 n (by omega)
  · by_cases hle : n ≤ 1000
    · exact h1 n hn hle
    · refine ⟨fun h => absurd (h2 n (by omega)) h, fun h => ?_⟩
      have := hlist n h
      omega

end OMA.R_oeis_a241658_R1
