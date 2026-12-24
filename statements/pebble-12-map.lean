import Mathlib.Data.Nat.Notation

/-!
# A two-number map from twelve pebbles: do the numbers ever meet?

Problem: https://lefttosolve.com/cs/p/pebble-12-map
Source: https://wiki.bbchallenge.org/wiki/Pebble_Automaton
Credit: @thatoneguy006

At (3,1) the next pair is (2,5). Both coordinates remain positive under either transition. The complement of the two strict guards consists exactly of u equal to v or v+1.
-/

namespace OMA.S_pebble_12_map


def step (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let (u, v) := x
  if u < v then some (4*u-1, v-u)
  else if v+1 < u then some (u-v, 4*v+1)
  else none

def run : ℕ → Option (ℕ × ℕ)
  | 0 => some ((3, 1))
  | n + 1 => (run n).bind step

/-- No finite number of applications reaches the stop case. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_pebble_12_map
