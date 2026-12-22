import OMAStatements.S_oeis_a045999

/-!
# Reduction of OEIS A045999

The target describes the **length profile** of the words `word t` in four independent statements:

1. `(word 0).length = 1` — the **base case**.
2. `Monotone (fun t => (word (t+1)).length)` — the lengths are **nondecreasing** from index `1`.
3. `∀ t, ∃ m > 0, (word (t+1)).length = 2*m` — every length is **even** (and nonzero).
4. `∀ m > 0, ∃ start, ∀ t, ((word (t+1)).length = 2*m ↔ start ≤ t ∧ t < start + duration m)` — for each `m`, the indices
   where the length equals `2m` form exactly a **contiguous block** `[start, start + duration m)`.

These are independent: the base value says nothing about the tail; monotonicity gives no parity information; evenness gives
no interval structure; and the interval characterisation is strictly stronger than monotonicity plus evenness (it says
*when* each even length occurs, not merely that lengths grow). So the conjunction splits into four separately attackable
claims and `main` regroups them.
-/

namespace OMA.R_oeis_a045999_R1

open OMA.S_oeis_a045999

/-- The base length is `1`. -/
def H1 : Prop := (word 0).length = 1

/-- Lengths are nondecreasing. -/
def H2 : Prop := Monotone (fun t : ℕ => (word (t + 1)).length)

/-- Every length is even and nonzero. -/
def H3 : Prop := ∀ t : ℕ, ∃ m : ℕ, 0 < m ∧ (word (t + 1)).length = 2 * m

/-- The indices with length `2m` form a contiguous block. -/
def H4 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ start : ℕ, ∀ t : ℕ,
    (word (t + 1)).length = 2 * m ↔ start ≤ t ∧ t < start + duration m

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a045999.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a045999_R1
