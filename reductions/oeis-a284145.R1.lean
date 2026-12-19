import OMAStatements.S_oeis_a284145

/-!
# Reduction of OEIS A284145

The target states three independent structural facts about the enumeration `a` and its companion data `pos`, `val`:

1. `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}` — `a` is a **bijection** from positive indices onto positive values.
2. `∀ k ≥ 1, ∀ p prime, ∃ t, (pos t).2 = k ∧ p ∣ val t` — for every position `k` and every prime `p`, **some entry at
   that position is divisible by `p`**.
3. `∀ d ≥ 1, ∀ p prime, ∃ t, (pos t).1 + 1 = (pos t).2 + d ∧ p ∣ val t` — a refined version relating the two coordinates
   of `pos` through an offset `d`, again with `p ∣ val t`.

These are independent: bijectivity is an enumeration property, while (2) and (3) are divisibility-existence statements with
different constraints on `pos` (one fixes a coordinate exactly, the other fixes a difference). None implies another, so the
conjunction splits into three separately attackable claims and `main` regroups them.
-/

namespace OMA.R_oeis_a284145_R1

open OMA.S_oeis_a284145

/-- `a` maps positive indices bijectively onto positive values. -/
def H1 : Prop := Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- Every prime occurs as a divisor at every position. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ p : ℕ, p.Prime → ∃ t : ℕ, (pos t).2 = k ∧ p ∣ val t

/-- Every prime occurs as a divisor with a prescribed offset between the `pos` coordinates. -/
def H3 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ p : ℕ, p.Prime →
    ∃ t : ℕ, (pos t).1 + 1 = (pos t).2 + d ∧ p ∣ val t

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a284145.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a284145_R1
