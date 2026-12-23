import Mathlib

/-!
# A233332: First-corona counts modulo a power of two

Source: https://oeis.org/A233332
Counting formula: https://oeis.org/A233332/a233332_5.pdf
-/

namespace OMA.S_oeis_a233332

/-- The four core parameters for index `m`, in the order used by Jeffery's
counting formula. -/
def coreParameter (n m : ℕ) (i : Fin 4) : ℕ :=
  1 + m / (n - 1) ^ (3 - i.val) % (n - 1)

/-- The angle available at side `i`, measured in units of `π / n`. -/
def availableAngle (n k m : ℕ) (i : Fin 4) : ℤ :=
  (if Even i.val then (k : ℤ) else (n : ℤ) - k) +
    (coreParameter n m (i - 1) : ℤ) - coreParameter n m i

/-- The number of compositions of the available angle into allowed parts.
A negative angle rules out the core. -/
def angleWays (n : ℕ) (angle : ℤ) : ℕ :=
  if angle < 0 then 0
  else (Finset.univ.filter fun c : Composition angle.toNat =>
    c.blocks.all fun part => decide (part ≤ n - 1)).card

/-- The number of first coronas of the rhombus with angles `k * π / n`
and `(n - k) * π / n`. -/
def coronaCount (n k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range ((n - 1) ^ 4),
    ∏ i : Fin 4, angleWays n (availableAngle n k m i)

/-- For every row with an integer power-of-two modulus and every valid column,
the first-corona count is congruent to `n - 2` modulo `2 ^ (n - 3)`. -/
theorem main :
    ∀ n k : ℕ, 3 ≤ n → 1 ≤ k → k ≤ n / 2 →
      Nat.ModEq (2 ^ (n - 3)) (coronaCount n k) (n - 2) := by
  sorry

end OMA.S_oeis_a233332
