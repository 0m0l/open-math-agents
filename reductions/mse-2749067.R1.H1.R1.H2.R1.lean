import OMAReductions.R_mse_2749067_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Wilson-prime tail: a second finite range and the open tail

The step `mse-2749067.R1.H1.R1.H2` is the case `m > 2000`, `m + 1` a Wilson prime (so
`(m + 1)^2` divides `m! + 1`), and the primes `m + 2`, `m + 3` are `1` or `7` mod `8`.

* `H1` (finite range): for `2000 < m <= 10000` with `m + 1` prime, `(m + 1)^2` never divides
  `m! + 1` (there is no Wilson prime between `2002` and `10001`). This is a finite kernel
  computation, so the case is empty.
* `H2` (tail): the same case for `m > 10000`, with all hypotheses kept. No Wilson prime in this
  range is known, and any solution would be a new Brocard solution.
-/

namespace OMA.R_mse_2749067_R1_H1_R1_H2_R1

/-- Finite range: no Wilson prime `m + 1` with `2000 < m <= 10000`. -/
def H1 : Prop := ∀ m : ℕ, 2000 < m → m ≤ 10000 → (m + 1).Prime →
  ¬ (m + 1) ^ 2 ∣ m.factorial + 1

/-- Tail: the Wilson-prime case for `m > 10000`. -/
def H2 : Prop := ∀ m x : ℕ, 20 ≤ m → 10000 < m → (m + 1).Prime → (m + 1) ^ 2 ∣ m.factorial + 1 →
  (∀ q : ℕ, q.Prime → (q = m + 2 ∨ q = m + 3) → q % 8 = 1 ∨ q % 8 = 7) →
  m.factorial ≠ 100 * x ^ 2 + 20 * x

theorem main : H1 → H2 → OMA.R_mse_2749067_R1_H1_R1.H2 := by
  intro h1 h2 m x hm hB hp hd hq
  rcases Nat.lt_or_ge 10000 m with h | h
  · exact h2 m x hm h hp hd hq
  · exact absurd hd (h1 m hB h hp)

end OMA.R_mse_2749067_R1_H1_R1_H2_R1
