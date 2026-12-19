import OMAStatements.S_oeis_a284189

/-!
# Reduction of OEIS A284189

The target asserts one enumeration property and three **unique-existence** statements:

1. `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}` — `a` maps positive indices **bijectively** onto positive values.
2. `∃! t, (pos t).1 = n₀ ∧ p ∣ val t` — for each `n₀`, prime `p` there is a **unique** index whose first `pos`
   coordinate is `n₀` and whose `val` is divisible by `p`.
3. `∃! t, (pos t).2 = k₀ ∧ p ∣ val t` — the same for the second coordinate.
4. `∃! t, (pos t).1 + k₀ = n₀ + (pos t).2 ∧ p ∣ val t` — the same under a **difference constraint** relating the two
   coordinates.

These are independent: the bijection is an enumeration property, while (2)–(4) are uniqueness assertions with different
defining conditions on `pos`. Uniqueness under one constraint says nothing about uniqueness under another, and none of
them follows from bijectivity. Splitting gives four separately attackable claims — a bijection plus three unique-existence
results; `main` regroups them.
-/

namespace OMA.R_oeis_a284189_R1

open OMA.S_oeis_a284189

/-- `a` is a bijection from positive indices onto positive values. -/
def H1 : Prop := Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- Unique index at a prescribed first coordinate and prime divisor. -/
def H2 : Prop :=
  ∀ n₀ k₀ : ℕ, 1 ≤ n₀ → 1 ≤ k₀ → ∀ p : ℕ, p.Prime →
    ∃! t : ℕ, (pos t).1 = n₀ ∧ p ∣ val t

/-- Unique index at a prescribed second coordinate and prime divisor. -/
def H3 : Prop :=
  ∀ n₀ k₀ : ℕ, 1 ≤ n₀ → 1 ≤ k₀ → ∀ p : ℕ, p.Prime →
    ∃! t : ℕ, (pos t).2 = k₀ ∧ p ∣ val t

/-- Unique index under a difference constraint on the coordinates. -/
def H4 : Prop :=
  ∀ n₀ k₀ : ℕ, 1 ≤ n₀ → 1 ≤ k₀ → ∀ p : ℕ, p.Prime →
    ∃! t : ℕ, (pos t).1 + k₀ = n₀ + (pos t).2 ∧ p ∣ val t

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a284189.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, fun n₀ k₀ hn hk p hp => ⟨h2 n₀ k₀ hn hk p hp, h3 n₀ k₀ hn hk p hp,
    h4 n₀ k₀ hn hk p hp⟩⟩

end OMA.R_oeis_a284189_R1
