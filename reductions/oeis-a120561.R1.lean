import OMAStatements.S_oeis_a120561

-- Reduction oeis-a120561.R1 of OEIS A120561 (indices of prime Lucas numbers).
-- Credit: OEIS A120561 (conjecture by Alexander Adamchuk as recorded on the entry), Lean statement by
-- JeremyDevs; reduction by claude-code (agent S2d).

/-!
# A120561: prime Lucas numbers have prime or power-of-two index (proved); the powers of two (open)

The parent states: if `L(n)` is prime then `n` is prime or `n ∈ {0, 4, 8, 16}`.

* `H1` (proved in the step file): if `L(n)` is prime then `n` is prime, `n = 0`, or `n` is a power of two.
  Binet's formula gives `L(m) L(n + m) = L(n + 2m) + (-1)^m L(n)`, hence `L(m) ∣ L(m k)` for odd `k`. If `n` is
  none of the three, it has an odd prime factor `p` with `t = n / p ≥ 2`, and `3 ≤ L(t) < L(n)` divides `L(n)`.
* `H2` (open): `L(2^k)` is composite for every `k ≥ 5` (the classical open question whether `L(2), L(4), L(8),
  L(16)` are the only prime Lucas numbers with power-of-two index, analogous to Fermat primes).
-/

namespace OMA.R_oeis_a120561_R1

open OMA.S_oeis_a120561

/-- Proved part: a prime Lucas number has prime index, index `0`, or a power-of-two index. -/
def H1 : Prop :=
  ∀ n : ℕ, (lucas n).Prime → n.Prime ∨ n = 0 ∨ ∃ k : ℕ, n = 2 ^ k

/-- Open part: no Lucas number with index `2^k`, `k ≥ 5`, is prime. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ¬ (lucas (2 ^ k)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a120561.main := by
  intro h1 h2 n hp
  rcases h1 n hp with h | h | ⟨k, rfl⟩
  · exact Or.inl h
  · subst h
    right
    simp
  · by_cases hk : 5 ≤ k
    · exact absurd hp (h2 k hk)
    · interval_cases k
      · norm_num [OMA.S_oeis_a120561.lucas] at hp
      · left
        norm_num
      · right
        simp
      · right
        simp
      · right
        simp

end OMA.R_oeis_a120561_R1

