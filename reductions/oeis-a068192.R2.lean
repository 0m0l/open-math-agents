import OMAStatements.S_oeis_a068192

-- Reduction oeis-a068192.R2 of A068192: Let a(1)=2, f(n) = 4*a(1)*a(2)*...*a(n-1) for n >= 1 and a(n) = f(n)-prevprime(f(n)-1) for n >= 2, where prevprime(x) is the large
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split the universal n-range by parity.

namespace OMA.R_oeis_a068192_R2

open OMA.S_oeis_a068192

/-- H1: every even-indexed term is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → (aSeq n).Prime

/-- H2: every odd-indexed term is prime. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → (aSeq n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a068192.main := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_oeis_a068192_R2
