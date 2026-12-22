import OMAStatements.S_oeis_a394258

-- Reduction oeis-a394258.R1 of A394258: largest prime below a prime-complete number, doubles
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target joins two claims of different nature: no gap carries three prime-complete numbers,
-- the four primes 31, 89, 479, 4603 do carry a double, and no other prime does. The second is a
-- finite verification (the fibre of `q` lives in the gap right after `q`), the other two are the
-- open content, so the three are separated here.

namespace OMA.R_oeis_a394258_R1

open OMA.S_oeis_a394258

/-- No triple: every prime is the previous prime of at most two prime-complete numbers. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → (fiber q).ncard ≤ 2

/-- The four doubles exist: for `q` in the listed set the fibre of `q` has exactly two members.
A finite check, since `fiber q ⊆ (q, nextPrime q]`. -/
def H2 : Prop :=
  ∀ q : ℕ, (q = 31 ∨ q = 89 ∨ q = 479 ∨ q = 4603) → (fiber q).ncard = 2

/-- No other double: a prime with two prime-complete numbers after it is one of the four. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime → (fiber q).ncard = 2 → q = 31 ∨ q = 89 ∨ q = 479 ∨ q = 4603

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a394258.main := by
  intro h1 h2 h3 q hq
  exact ⟨h1 q hq, fun h => h3 q hq h, fun h => h2 q h⟩

end OMA.R_oeis_a394258_R1
