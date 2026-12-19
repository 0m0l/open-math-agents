import OMAStatements.S_oeis_a355521

-- Reduction oeis-a355521.R1 of A355521: Primes that cannot be represented as 2*p+q where p, q and (2*p^2+q^2)/3 are prime.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A355521: finite part and open tail

The listed terms are the primes that are not of the form `2 p + q` with `p`, `q` and
`(2 p ^ 2 + q ^ 2) / 3` prime. The largest listed term is `271`.

* `H1` (finite, provable): among the primes `n ≤ 271`, the non-representable ones are exactly
  the ten listed numbers. The other `48` primes up to `271` have explicit witnesses `(p, q, r)`.
  For the ten exceptions, the check runs over all `p ≤ n / 2`.
* `H2` (open, Lemoine-strength): every prime `n > 271` is representable. A sieve check confirms
  this up to `20000`.

`main`: set extensionality, using `H1` below `271` and `H2` above it.
-/

namespace OMA.R_oeis_a355521_R1

open OMA.S_oeis_a355521

/-- Finite part: the exceptional primes up to `271`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 271 → n.Prime →
    (¬ IsRepresentable n ↔ n ∈ ({2, 3, 5, 7, 13, 31, 37, 97, 211, 271} : Finset ℕ))

/-- Open tail: every prime above `271` is representable. -/
def H2 : Prop := ∀ n : ℕ, 271 < n → n.Prime → IsRepresentable n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355521.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hnr⟩
    by_cases hn : n ≤ 271
    · simpa using (h1 n hn hp).mp hnr
    · exact absurd (h2 n (by omega) hp) hnr
  · intro h
    have hn : n ≤ 271 := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hp : n.Prime := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact ⟨hp, (h1 n hn hp).mpr (by simpa using h)⟩

end OMA.R_oeis_a355521_R1
