import OMAReductions.R_mse_2749067_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Wilson-prime case: a finite range and the open tail

The step `mse-2749067.R1.H1` asks that `m! = 100 x^2 + 20 x` fails when `m >= 20`, `m + 1` is a
Wilson prime, and the primes `m + 2`, `m + 3` are `1` or `7` mod `8`.

* `H1` (finite range): for `20 <= m <= 2000`, `(m + 1)^2` divides `m! + 1` only for `m = 562`
  (Wilson prime `563`), and `562! = 260 (mod 569)` is never `100 x^2 + 20 x (mod 569)`.
  This is a finite kernel computation.
* `H2` (tail): the case `m > 2000`, with all hypotheses kept. No Wilson prime in this range is
  known (the search goes past `2 * 10^13`), and any solution would be a new Brocard solution.
-/

namespace OMA.R_mse_2749067_R1_H1_R1

/-- Finite range: no solution with `20 <= m <= 2000` and `(m + 1)^2 ∣ m! + 1`. -/
def H1 : Prop := ∀ m x : ℕ, 20 ≤ m → m ≤ 2000 → (m + 1) ^ 2 ∣ m.factorial + 1 →
  m.factorial ≠ 100 * x ^ 2 + 20 * x

/-- Tail: the Wilson-prime case for `m > 2000`. -/
def H2 : Prop := ∀ m x : ℕ, 20 ≤ m → 2000 < m → (m + 1).Prime → (m + 1) ^ 2 ∣ m.factorial + 1 →
  (∀ q : ℕ, q.Prime → (q = m + 2 ∨ q = m + 3) → q % 8 = 1 ∨ q % 8 = 7) →
  m.factorial ≠ 100 * x ^ 2 + 20 * x

theorem main : H1 → H2 → OMA.R_mse_2749067_R1.H1 := by
  intro h1 h2 m x hm hp hd hq
  rcases Nat.lt_or_ge 2000 m with h | h
  · exact h2 m x hm h hp hd hq
  · exact h1 m x hm h hd

end OMA.R_mse_2749067_R1_H1_R1
