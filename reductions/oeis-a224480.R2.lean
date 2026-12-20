import OMAStatements.S_oeis_a224480

-- Reduction oeis-a224480.R2 of A224480: Least prime q such that x^n + sum{k=1}^n pk*x^{n-k} is irreducible modulo q, where p_k denotes the k-th prime.
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split the universal n-range by parity.

namespace OMA.R_oeis_a224480_R2

open OMA.S_oeis_a224480

/-- H1: the conjecture for even n >= 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Even n →
    ∃ q : ℕ, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧
      Irreducible ((P n).map (Int.castRingHom (ZMod q)))

/-- H2: the conjecture for odd n >= 1. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd n →
    ∃ q : ℕ, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧
      Irreducible ((P n).map (Int.castRingHom (ZMod q)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224480.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · exact h2 n hn ho

end OMA.R_oeis_a224480_R2
