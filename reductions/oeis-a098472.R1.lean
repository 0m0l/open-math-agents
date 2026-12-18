import OMAStatements.S_oeis_a098472

/-!
# Reduction of OEIS A098472

For every `k ≥ 1` the target asserts three **compositeness** facts about three different numbers:

1. `¬ Nat.Prime (mersennePrime 12 * 2^k - 1)`
2. `¬ Nat.Prime (mersennePrime 14 * 2^k - 1)`
3. `¬ Nat.Prime (mersennePrime 15 * 2^k - 1)`

Each concerns a different multiplier (`mersennePrime 12`, `14`, `15`), so the three numbers form distinct families. A
compositeness proof for one family gives no information about another — typically each needs its own explicit factorisation
or covering-congruence argument. Splitting gives three separately attackable compositeness claims sharing the `∀ k ≥ 1`
guard, and `main` regroups them.
-/

namespace OMA.R_oeis_a098472_R1

open OMA.S_oeis_a098472

/-- The `mersennePrime 12` family is composite. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → ¬ Nat.Prime (mersennePrime 12 * 2 ^ k - 1)

/-- The `mersennePrime 14` family is composite. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → ¬ Nat.Prime (mersennePrime 14 * 2 ^ k - 1)

/-- The `mersennePrime 15` family is composite. -/
def H3 : Prop := ∀ k : ℕ, 1 ≤ k → ¬ Nat.Prime (mersennePrime 15 * 2 ^ k - 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a098472.main := by
  intro h1 h2 h3 k hk
  exact ⟨h1 k hk, h2 k hk, h3 k hk⟩

end OMA.R_oeis_a098472_R1
