import OMAReductions.R_oeis_a400984_R1
import Mathlib

-- Reduction oeis-a400984.R1.H1.R1 of step oeis-a400984.R1.H1
-- Credit: @shakayami

/-!
# No `k ≡ 2 (mod 3)` reaches `k + 1`

Step `H1` of `oeis-a400984.R1` asks that only the twenty-one listed numbers `k > 1` have `k + 1`
on their trajectory under the Collatz map `T` (`n / 2` for even `n`, `(3n + 1) / 2` for odd `n`).

The map `T` never creates a multiple of `3`: for odd `x` we have `2 * T x = 3x + 1`, which is
prime to `3`, and for even `x` a factor `3` of `x / 2` is already a factor of `x`. So a
trajectory that starts outside the multiples of `3` stays outside. If `k ≡ 2 (mod 3)` then `k`
is not a multiple of `3` while `k + 1` is, hence `k + 1` is not on the trajectory of `k`.

* `H1`: the residue class `k ≡ 2 (mod 3)` contains no term (a theorem, by the invariant above).
* `H2` (open): the statement of the step for `k ≡ 0, 1 (mod 3)`.

None of the twenty-one listed numbers is `2` modulo `3`, as it must be.
-/

namespace OMA.R_oeis_a400984_R1_H1_R1

/-- A number that is `2` modulo `3` never reaches its successor. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 3 = 2 → ∀ j : ℕ, _root_.OMA.S_oeis_a400984.T^[j] k ≠ k + 1

/-- The open core: the classes `0` and `1` modulo `3`. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 3 ≠ 2 → (1 < k ∧ ∃ j : ℕ, _root_.OMA.S_oeis_a400984.T^[j] k = k + 1) →
      (k = 3 ∨ k = 7 ∨ k = 9 ∨ k = 19 ∨ k = 25 ∨ k = 91 ∨ k = 121 ∨ k = 166 ∨ k = 243 ∨ k = 250 ∨
      k = 333 ∨ k = 376 ∨ k = 432 ∨ k = 487 ∨ k = 649 ∨ k = 667 ∨ k = 865 ∨ k = 889 ∨ k = 1153 ∨
      k = 2307 ∨ k = 3643)

theorem main : H1 → H2 → OMA.R_oeis_a400984_R1.H1 := by
  intro h1 h2 k hk
  by_cases h : k % 3 = 2
  · obtain ⟨-, j, hj⟩ := hk
    exact absurd hj (h1 k h j)
  · exact h2 k h hk

end OMA.R_oeis_a400984_R1_H1_R1
