import OMAStatements.S_oeis_a257716

-- Reduction oeis-a257716.R1 of A257716: a(n) = smallest prime of even index not included earlier such that a(n) + a(n-1) + a(n-2) is a prime, beginning with a(1) = 3 and 
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a257716: the odd primes up to 300, and the open rest

The target says the two greedy sequences `A` (A257716, primes of even index) and `B` (A257717, primes of odd index)
together consist of exactly the odd primes. This splits it.

* `H1` (finite, provable): every odd prime `p ≤ 300` occurs. The first `40` terms of each sequence already cover
  them; they are at most `509`, and each greedy step only involves numbers below `1300`, so the kernel can check
  every step (the chosen prime has the property and no smaller number does) and the coverage.
* `H2` (open): every term is an odd prime, and every odd prime `p > 300` occurs. The first part already needs, at
  each step, a prime `p` of the right index parity with `p + x + y` prime for the two previous terms `x, y`: a
  prime-pattern existence statement. The second part is the surjectivity of a greedy prime sequence.

`main` combines them.
-/

namespace OMA.R_oeis_a257716_R1

/-- Every odd prime up to `300` occurs in one of the two sequences. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 300 →
    (∃ n, 1 ≤ n ∧ OMA.S_oeis_a257716.A n = p) ∨ (∃ n, 1 ≤ n ∧ OMA.S_oeis_a257716.B n = p)

/-- Every term is an odd prime, and every odd prime above `300` occurs. -/
def H2 : Prop :=
  (∀ n, 1 ≤ n → (OMA.S_oeis_a257716.A n).Prime ∧ OMA.S_oeis_a257716.A n ≠ 2 ∧
      (OMA.S_oeis_a257716.B n).Prime ∧ OMA.S_oeis_a257716.B n ≠ 2) ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → 300 < p →
      (∃ n, 1 ≤ n ∧ OMA.S_oeis_a257716.A n = p) ∨ (∃ n, 1 ≤ n ∧ OMA.S_oeis_a257716.B n = p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257716.main := by
  intro h1 h2
  ext p
  rw [Set.mem_union]
  constructor
  · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
    · exact ⟨(h2.1 n hn).1, (h2.1 n hn).2.1⟩
    · exact ⟨(h2.1 n hn).2.2.1, (h2.1 n hn).2.2.2⟩
  · rintro ⟨hp, hp2⟩
    by_cases hle : p ≤ 300
    · exact h1 p hp hp2 hle
    · exact h2.2 p hp hp2 (by omega)

end OMA.R_oeis_a257716_R1
