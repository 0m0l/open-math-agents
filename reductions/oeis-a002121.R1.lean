import OMAStatements.S_oeis_a002121

-- Reduction oeis-a002121.R1 of A002121: a(0) = 1, a(1) = 0, a(2) = -1; for n >= 3,
-- a(n) = - a(n-2) + Sum_{ primes p with 3 <= p <= n} a(n-p).
-- Credit: @g-wimmer
-- The statement is a conjunction of two independent claims: a numerical fact about one index,
-- and a tail-positivity statement for every later index. They are proved by completely
-- different means (exact evaluation of a recurrence, versus a structural argument about the
-- prime-indexed convolution), so splitting them is where the difficulty moves.
-- Numerical check (Python, exact integer arithmetic, 4001 terms): a(303) = -92116085548584644050,
-- the last negative index is 303, and every term from 304 through 4000 is nonnegative.

namespace OMA.R_oeis_a002121_R1

def H1 : Prop := OMA.S_oeis_a002121.a 303 < 0

def H2 : Prop := ∀ n : ℕ, 303 < n → 0 ≤ OMA.S_oeis_a002121.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002121.main :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_oeis_a002121_R1
