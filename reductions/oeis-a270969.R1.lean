import OMAStatements.S_oeis_a270969

/-!
# Reduction oeis-a270969.R1: a kernel-checked initial range, and the open rest

The claim: for each `(a, b, c) ∈ {(1,2,11), (1,2,12), (1,2,13), (2,3,5)}`, every `n` is
`w^4 + a x^2 + b y^2 + c z^2` for some naturals `w, x, y, z`.

* `H1`: the claim for `n ≤ 300`. A finite computation, checked in the Lean kernel.
* `H2`: the claim for every `n > 300`. This is the open part.

`main` combines the two ranges.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a270969_R1

/-- The initial range `n ≤ 300`. -/
def H1 : Prop :=
  ∀ a b c : ℕ, (a, b, c) ∈ ({(1, 2, 11), (1, 2, 12), (1, 2, 13), (2, 3, 5)} : Finset (ℕ × ℕ × ℕ)) →
    ∀ n : ℕ, n ≤ 300 → ∃ w x y z : ℕ, w ^ 4 + a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = n

/-- The open part: `n > 300`. -/
def H2 : Prop :=
  ∀ a b c : ℕ, (a, b, c) ∈ ({(1, 2, 11), (1, 2, 12), (1, 2, 13), (2, 3, 5)} : Finset (ℕ × ℕ × ℕ)) →
    ∀ n : ℕ, 300 < n → ∃ w x y z : ℕ, w ^ 4 + a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270969.main := by
  intro h1 h2 a b c habc n
  by_cases h : n ≤ 300
  · exact h1 a b c habc n h
  · exact h2 a b c habc n (by omega)

end OMA.R_oeis_a270969_R1
