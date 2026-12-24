import OMAReductions.R_oeis_a000166_R1_H3_R4

/-!
# Large exponent case: split off the checked range of exceptional primes

Reduction of step `H3` of `oeis-a000166.R1.H3.R4` (the case `n < 2 ^ k`, where every prime of
`n - 1` is exceptional: `(-1) ^ (p - 1) * D(p - 1) ≡ 1 (mod p)`).

`H1` is the finite part: the only exceptional primes up to `262144` are `3` and `11`. It is a
kernel computation: `p` is exceptional exactly when `p` divides the left factorial
`0! + 1! + ⋯ + (p - 1)!` minus one, so all primes up to the bound are tested at once by one gcd of
a product of primes with the left factorial (the published search, arXiv:1904.09196, goes to `2^40`).

`H2` is the step with that information added: every prime of `n - 1` is `3`, `11` or above
`262144`.
-/

-- Reduction oeis-a000166.R1.H3.R4.H3.R2 of step oeis-a000166.R1.H3.R4.H3
-- Credit: @AdinSoftic

namespace OMA.R_oeis_a000166_R1_H3_R4_H3_R2

/-- The exceptional primes up to `262144` are `3` and `11`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 262144 →
    ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)] → p = 3 ∨ p = 11

/-- The large exponent case when every prime of `n - 1` is `3`, `11` or above `262144`. -/
def H2 : Prop :=
  ∀ (n a k : ℕ), 10000 < n → Even n → k.Prime → Odd k → n < 2 ^ k → 1 < a →
    (∀ p : ℕ, p.Prime → p ∣ n - 1 →
      ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)]) →
    (∀ p : ℕ, p.Prime → p ∣ n - 1 → p = 3 ∨ p = 11 ∨ 262144 < p) →
    numDerangements n ≠ a ^ k

theorem main : H1 → H2 → OMA.R_oeis_a000166_R1_H3_R4.H3 := by
  intro h1 h2 n a k hn he hk ho hlt ha hex
  refine h2 n a k hn he hk ho hlt ha hex ?_
  intro p hp hd
  by_cases hle : p ≤ 262144
  · rcases h1 p hp hle (hex p hp hd) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by omega))

end OMA.R_oeis_a000166_R1_H3_R4_H3_R2
