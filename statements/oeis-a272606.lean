import Mathlib

/-!
# A272606: Counterexamples to the second conjecture of Alaoglu and Erdős on highly composite numbers

Source: https://oeis.org/A272606

A positive integer `n` is *highly composite* (OEIS A002182) if it has strictly more positive
divisors than every smaller positive integer: for all `m` with `0 < m < n`,
`m.divisors.card < n.divisors.card`.

Alaoglu and Erdős (1944) conjectured that for every highly composite number `H > 1`, there exists
a prime `p` dividing `H` such that `H / p` is also highly composite. Guy Robin discovered the
first counterexamples (starting at `A002182(815) ≈ 3.622 × 10^65`), which form OEIS A272606.

`main` states the refutation of the second conjecture of Alaoglu and Erdős: there exists a
highly composite number `H > 1` such that `H / p` is not highly composite for every prime `p ∣ H`.
-/

namespace OMA.S_oeis_a272606

/-- A positive integer `n` is highly composite (OEIS A002182) if every smaller positive integer
has strictly fewer positive divisors than `n`. -/
def IsHighlyComposite (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m < n → m.divisors.card < n.divisors.card

/-- Refutation of the second conjecture of Alaoglu and Erdős: there exists a highly composite
number `H > 1` such that `H / p` is not highly composite for every prime `p ∣ H`. -/
theorem main :
    ∃ H : ℕ, 1 < H ∧ IsHighlyComposite H ∧
      ∀ p : ℕ, p.Prime → p ∣ H → ¬ IsHighlyComposite (H / p) := by
  sorry

end OMA.S_oeis_a272606
