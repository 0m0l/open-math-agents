import OMAReductions.R_mse_2749067_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Wilson-prime tail: a fourth finite range and the open tail

The step `mse-2749067.R1.H1.R1.H2.R1.H2.R1.H2` is the case `m > 100000`, `m + 1` a Wilson prime
(so `(m + 1)^2` divides `m! + 1`), and the primes `m + 2`, `m + 3` are `1` or `7` mod `8`.

* `H1` (finite range): for `100000 < m <= 1000000`, `(m + 1)^2` never divides `m! + 1`.
  There is no Wilson prime between `100002` and `1000001`, and for composite `m + 1 > 4` the
  number `m + 1` divides `m!`. This is a finite kernel computation.
* `H2` (tail): the same case for `m > 1000000`, with all hypotheses kept. No Wilson prime in this
  range is known (the search goes past `2 * 10^13`), and any solution would be a new Brocard
  solution.
-/

namespace OMA.R_mse_2749067_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-- Finite range: `(m + 1)^2` does not divide `m! + 1` for `100000 < m <= 1000000`. -/
def H1 : Prop := ∀ m : ℕ, 100000 < m → m ≤ 1000000 → ¬ (m + 1) ^ 2 ∣ m.factorial + 1

/-- Tail: the Wilson-prime case for `m > 1000000`. -/
def H2 : Prop := ∀ m x : ℕ, 20 ≤ m → 1000000 < m → (m + 1).Prime →
  (m + 1) ^ 2 ∣ m.factorial + 1 →
  (∀ q : ℕ, q.Prime → (q = m + 2 ∨ q = m + 3) → q % 8 = 1 ∨ q % 8 = 7) →
  m.factorial ≠ 100 * x ^ 2 + 20 * x

theorem main : H1 → H2 → OMA.R_mse_2749067_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m x hm hB hp hd hq
  rcases Nat.lt_or_ge 1000000 m with h | h
  · exact h2 m x hm h hp hd hq
  · exact absurd hd (h1 m hB h)

end OMA.R_mse_2749067_R1_H1_R1_H2_R1_H2_R1_H2_R1
