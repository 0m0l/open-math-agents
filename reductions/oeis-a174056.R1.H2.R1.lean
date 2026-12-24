import OMAReductions.R_oeis_a174056_R1

-- Reduction oeis-a174056.R1.H2.R1 of step oeis-a174056.R1.H2
-- Credit: @MBimrose

/-!
# oeis-a174056.R1.H2 split at the published search bound

`oeis-a174056.R1.H2` asks: for Mersenne exponents `i, j > 2` with the mod-3 condition,
if `2 ^ i + 2 ^ j + 1` is prime then it is one of the six listed values. That statement
quantifies over ALL Mersenne exponents, including the unknown ones.

The OEIS entry A174056 records (Robert Israel, Mar 02 2016): "No other terms < 10^1000.
Conjecture: these are all the terms." The search behind that line covers every pair with
`2 ^ i + 2 ^ j + 1 < 10 ^ 1000`, and in particular every pair of exponents `i, j <= 3217`
(the largest Mersenne exponent `e` with `2 ^ e + 5 < 10 ^ 1000` is `e = 3321`, and
`2 ^ 3217 < 10 ^ 969`). So this reduction splits `H2` into

* `H1`: the finite range `i, j <= 3217` (a concrete computation over the 153 unordered
  pairs of Mersenne exponents below that bound — see step `oeis-a174056.R1.H2.R1.H1`), and
* `H2`: the tail where at least one exponent exceeds `3217`.

That split is strictly weaker than `H2` in each half: neither half bounds the unknown
Mersenne exponents, and `H1` is a finite check. The same shape as the merged split
`oeis-a174056.R1.H1.R1` for the other half of `R1`.
-/

namespace OMA.R_oeis_a174056_R1_H2_R1

/-- The finite range: both exponents at most `3217`. -/
def H1 : Prop := ∀ i j : ℕ, 2 < i → 2 < j → i ≤ 3217 → j ≤ 3217 →
  (mersenne i).Prime → (mersenne j).Prime → (i=3 ∨ j=3 ∨ i%3=j%3) → (2^i+2^j+1).Prime →
  2^i+2^j+1 ∈ ({17,41,137,257,2147483777,162259895799233006081715459850241} : Set ℕ)

/-- The tail: at least one exponent exceeds `3217`. -/
def H2 : Prop := ∀ i j : ℕ, 2 < i → 2 < j → (3217 < i ∨ 3217 < j) →
  (mersenne i).Prime → (mersenne j).Prime → (i=3 ∨ j=3 ∨ i%3=j%3) → (2^i+2^j+1).Prime →
  2^i+2^j+1 ∈ ({17,41,137,257,2147483777,162259895799233006081715459850241} : Set ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a174056_R1.H2 := by
  intro h1 h2 i j hi hj hMi hMj hmod hp
  rcases Nat.lt_or_ge 3217 i with hi' | hi'
  · exact h2 i j hi hj (Or.inl hi') hMi hMj hmod hp
  · rcases Nat.lt_or_ge 3217 j with hj' | hj'
    · exact h2 i j hi hj (Or.inr hj') hMi hMj hmod hp
    · exact h1 i j hi hj hi' hj' hMi hMj hmod hp

end OMA.R_oeis_a174056_R1_H2_R1
