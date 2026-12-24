import OMAReductions.R_oeis_a254595_R1
import Mathlib

/-!
# Reduction oeis-a254595.R1.H2.R2: quadratic-form transform and mod-13 boundary elimination

Transforms the Sun representation count `ways m` into the diagonal ternary quadratic form
`6a^2 + b^2 + c^2 = 24m + 8` (`a` odd, `b ≡ 1 (mod 6)`, `c ≡ 5 (mod 6)` or `c = 1`),
and isolates the binary boundary (`z = 0`, `c = 1`) via the local mod-13 obstruction
`(-6 / 13) = -1`.

* `H1`: exact partition of `ways m` into the strictly positive ternary bulk (`z ≥ 1`)
  and the binary boundary (`z = 0`).
* `H2`: when `13 ∥ (24m + 7)` (`m % 13 = 10` and `m % 169 ≠ 49`), the binary boundary
  vanishes identically.
* `H3`: surjectivity of the pure ternary quadratic-form count for all `n > 100` along
  the boundary-free congruence class `m % 13 = 10 ∧ m % 169 ≠ 49`.

Naming note: uses `R2` to avoid colliding with open batch PR #294714 which proposed a
trivial `n = 101` case split at `R1`.
-/

namespace OMA.R_oeis_a254595_R1_H2_R2

open OMA.S_oeis_a254595

/-- Exact quadratic-form transform via `24m + 8 = 6(2x+1)^2 + (6y+1)^2 + (6z-1)^2`,
partitioned into `z ≥ 1` (ternary bulk) and `z = 0` (binary boundary). -/
def H1 : Prop :=
  ∀ m : ℕ,
    ways m =
      {t : ℕ × ℕ × ℕ |
        t.1 % 2 = 1 ∧ t.2.1 % 6 = 1 ∧ t.2.2 % 6 = 5 ∧
        6 * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 24 * m + 8}.ncard +
      {p : ℕ × ℕ |
        p.1 % 2 = 1 ∧ p.2 % 6 = 1 ∧
        6 * p.1 ^ 2 + p.2 ^ 2 + 1 = 24 * m + 8}.ncard

/-- Local mod-13 obstruction (`(-6/13) = -1`): when `13 ∥ (24m + 7)`
(i.e. `m % 13 = 10` and `m % 169 ≠ 49`), the binary boundary vanishes. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 13 = 10 → m % 169 ≠ 49 →
    {p : ℕ × ℕ |
      p.1 % 2 = 1 ∧ p.2 % 6 = 1 ∧
      6 * p.1 ^ 2 + p.2 ^ 2 + 1 = 24 * m + 8}.ncard = 0

/-- Surjectivity of the pure ternary quadratic-form count for all `n > 100`
along the boundary-free congruence class `13 ∥ (24m + 7)`. -/
def H3 : Prop :=
  ∀ n : ℕ, 100 < n →
    ∃ m : ℕ, 0 < m ∧ m % 13 = 10 ∧ m % 169 ≠ 49 ∧
      {t : ℕ × ℕ × ℕ |
        t.1 % 2 = 1 ∧ t.2.1 % 6 = 1 ∧ t.2.2 % 6 = 5 ∧
        6 * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 24 * m + 8}.ncard = n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a254595_R1.H2 := by
  intro h1 h2 h3 n hn100 _hn0
  rcases h3 n hn100 with ⟨m, hm_pos, hm13, hm169, hbulk⟩
  refine ⟨m, hm_pos, ?_⟩
  rw [h1 m, h2 m hm13 hm169, add_zero, hbulk]

end OMA.R_oeis_a254595_R1_H2_R2
