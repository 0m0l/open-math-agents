import OMAStatements.S_oeis_a217621

-- Reduction oeis-a217621.R2 of A217621: Primes of the form 2*n^2 + 90*n + 43.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A217621 to the n = 0 mod 3 case

For every n the value `f n = 2*n^2 + 90*n + 43` is `2*n^2 + 1` modulo 3. If `3` does not divide
`n` then `n^2 = 1 mod 3`, hence `f n` is divisible by `3`; as `f n >= 43 > 3`, `f n` is not prime.
So the conjecture only concerns the values `n = 0 mod 3` (one third of all `n`), which is H2.
H1 records the arithmetic fact used for the other two residue classes.
-/

namespace OMA.R_oeis_a217621_R2

open OMA.S_oeis_a217621

/-- A prime value `f n` forces `n = 0 mod 3`. -/
def H1 : Prop := ∀ n : ℕ, (f n).Prime → n % 3 = 0

/-- The conjecture on the remaining class `n = 0 mod 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 0 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217621.main := by
  intro h1 h2 n hp
  exact h2 n (h1 n hp) hp

end OMA.R_oeis_a217621_R2
