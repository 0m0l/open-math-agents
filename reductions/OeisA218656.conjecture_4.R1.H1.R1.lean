import OMAReductions.R_OeisA218656_conjecture_4_R1

/-!
# The searched range of the sixteenth-power conjecture, cut by size

The step `OeisA218656.conjecture_4.R1.H1` asks, for every `1 ≤ n ≤ 499999` outside
`{2, 4}`, for a part `1 ≤ x ≤ n` with `x ^ 16 + (2 n + 1 - x) ^ 16` prime. It is a
finite computation, but every input needs its own primality certificate for a value
of up to 319 bits (roughly 200 to 500 bytes of certificate text per input), so it
does not fit into one file. This reduction cuts the range into four consecutive
intervals:

* `H1`: `1 ≤ n ≤ 1999` (outside `{2, 4}`),
* `H2`: `2000 ≤ n ≤ 7999`,
* `H3`: `8000 ≤ n ≤ 99999`,
* `H4`: `100000 ≤ n ≤ 499999`.

Each is again a finite check; `main` is the case split.
-/

namespace OMA.R_OeisA218656_conjecture_4_R1_H1_R1

/-- The inputs up to 1999. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ ({2, 4} : Set ℕ) → n ≤ 1999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 2000 to 7999. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 ≤ n → n ≤ 7999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 8000 to 99999. -/
def H3 : Prop :=
  ∀ n : ℕ, 8000 ≤ n → n ≤ 99999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 100000 to 499999. -/
def H4 : Prop :=
  ∀ n : ℕ, 100000 ≤ n → n ≤ 499999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA218656_conjecture_4_R1.H1 := by
  intro h1 h2 h3 h4 n hn hexc hle
  by_cases a : n ≤ 1999
  · exact h1 n hn hexc a
  · by_cases b : n ≤ 7999
    · exact h2 n (by omega) b
    · by_cases c : n ≤ 99999
      · exact h3 n (by omega) c
      · exact h4 n (by omega) hle

end OMA.R_OeisA218656_conjecture_4_R1_H1_R1
