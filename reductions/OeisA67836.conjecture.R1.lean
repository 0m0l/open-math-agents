import FormalConjectures.OEIS.«67836»

/-!
# Euclid-Fortunate prime coverage: initial segment, hitting stage, one-step bridge

OEIS A067836 starts with `2`. Each later term is the gap from the product of
all previous terms to the least prime strictly greater than that product plus
one. The conjecture asks whether every prime occurs in the sequence.

Write `P m` for the product of the first `m` terms, recorded in the recursive
state. By definition the next term is the least prime above `P m + 1` minus
`P m`, so a prime `p` occurs as the next term exactly when `P m + p` is prime
and no prime lies strictly between `P m + 1` and `P m + p`. This separates
the conjecture into three parts.

* `H1` (initial segment): every prime at most `13` occurs. The first six
  terms are `2, 3, 5, 7, 13, 11`, so this is a finite check on the start
  of the sequence.
* `H2` (hitting stage, the open core): for every prime `p > 13` there is a
  stage `m` at which `P m + p` is prime and minimal in the sense above.
  Finding such a stage is the arithmetic content of the conjecture.
* `H3` (one-step bridge): whenever `p` is prime, `P m + p` is prime and
  no prime lies strictly between `P m + 1` and `P m + p`, the next term
  at stage `m` is exactly `p`. This only unfolds the recursive definition
  and the characterisation of the least prime above a bound.

`main` splits a prime at `13` and assembles the three parts.
-/

namespace OMA.R_OeisA67836_conjecture_R1

/-- Initial segment: every prime at most `13` occurs in the sequence. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 13 → ∃ n ≥ 1, OeisA67836.a n = p

/-- Hitting stage: for every prime `p > 13` some stage `m` has `P m + p`
prime, with no prime strictly between `P m + 1` and `P m + p`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 13 < p →
    ∃ m : ℕ, ((OeisA67836.state m).product + p).Prime ∧
      ∀ q : ℕ, (OeisA67836.state m).product + 1 < q →
        q < (OeisA67836.state m).product + p → ¬ q.Prime

/-- One-step bridge: if `P m + p` is the least prime above `P m + 1`, then
the term produced at stage `m` is `p`. -/
def H3 : Prop :=
  ∀ m p : ℕ, p.Prime → ((OeisA67836.state m).product + p).Prime →
    (∀ q : ℕ, (OeisA67836.state m).product + 1 < q →
      q < (OeisA67836.state m).product + p → ¬ q.Prime) →
    OeisA67836.a (m + 1) = p

theorem main : H1 → H2 → H3 → type_of% @OeisA67836.conjecture := by
  intro h1 h2 h3 p hp
  by_cases hle : p ≤ 13
  · exact h1 p hp hle
  · have hgt : 13 < p := by omega
    obtain ⟨m, hprime, hmin⟩ := h2 p hp hgt
    exact ⟨m + 1, by omega, h3 m p hp hprime hmin⟩

end OMA.R_OeisA67836_conjecture_R1
