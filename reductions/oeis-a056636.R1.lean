import OMAStatements.S_oeis_a056636

/-!
# Reduction of OEIS A056636

For every index `i` within the list `terms`, the target asserts three things:

1. `Even (terms.getD i 0)` — the listed value is **even**.
2. `r (terms.getD i 0) ≤ i` — the "rank" of that value is at most `i`.
3. `∀ m, Even m → terms.getD i 0 < m → i < r m` — for every even `m` above the listed value, `i` is **strictly below**
   `r m`.

These are independent obligations of different kinds: a parity fact, an upper bound on `r`, and a lower bound on `i`
relative to `r` for all larger even numbers. Together (2) and (3) say that `terms i` is *the* value whose rank is exactly
`i` (the listing is order-preserving), but neither half gives that alone, and the evenness claim is separate from both.
Splitting gives three separately attackable claims that share the `∀ i, i < terms.length` guard; `main` regroups them.
-/

namespace OMA.R_oeis_a056636_R1

open OMA.S_oeis_a056636

/-- Every listed value is even. -/
def H1 : Prop := ∀ i : ℕ, i < terms.length → Even (terms.getD i 0)

/-- The rank of a listed value is at most its index. -/
def H2 : Prop := ∀ i : ℕ, i < terms.length → r (terms.getD i 0) ≤ i

/-- Any larger even number has rank beyond `i`. -/
def H3 : Prop :=
  ∀ i : ℕ, i < terms.length → ∀ m : ℕ, Even m → terms.getD i 0 < m → i < r m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a056636.main := by
  intro h1 h2 h3 i hi
  exact ⟨h1 i hi, h2 i hi, h3 i hi⟩

end OMA.R_oeis_a056636_R1
