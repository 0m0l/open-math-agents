import Mathlib.Data.Nat.Notation

/-!
# Two counters that may never fall on one

Problem: https://lefttosolve.com/cs/p/bb6-sheep-map
Source: https://wiki.bbchallenge.org/wiki/1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE
Credit: @thatoneguy006

The first nontrivial even case (2,2) gives (4,2). The exceptional rows stop at (0,0) or (1,n). In the remaining rows k equals one plus the quotient after removing two.
-/

namespace OMA.S_bb6_sheep_map


def step (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  match x with
  | (0, 0) => none
  | (0, n+1) => some (2, n)
  | (1, _) => none
  | (m+2, n) =>
    if m % 2 = 0 then some (3*(m/2)+n+2, 2)
    else some (m/2, m/2+n+4)

def run : ℕ → Option (ℕ × ℕ)
  | 0 => some ((2, 2))
  | n + 1 => (run n).bind step

/-- No finite number of applications reaches the stop case. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_bb6_sheep_map
