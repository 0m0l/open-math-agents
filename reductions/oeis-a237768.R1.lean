import OMAStatements.S_oeis_a237768
import Mathlib

/-!
# Reduction of OEIS A237768 (primes `p < n` with `π(n - p)` a Sophie Germain prime)

`a n` counts the primes `p < n` for which `π(n - p)` is a Sophie Germain prime, i.e.
`π(n - p)` and `2 * π(n - p) + 1` are both prime.

`OMA.S_oeis_a237768.main` asserts

(A) `a n > 0` for every `n > 4`, and
(B) `a n = 1` only for `n ∈ {5, 12, 20, 21, 26, 27, 30, 31, 32, 60, 61, 68, 69, 80, 81}`.

**This file computes the complete determination for `5 ≤ n ≤ 81` in the kernel** (no
`native_decide`): positivity there, and `a n = 1` exactly on the fifteen listed arguments. The
fifteen values were reproduced independently by a Python sieve.

It reduces the target to the two genuinely infinite statements: existence beyond `81` (`H1`) and
exclusion beyond `81` (`H2`).

Sources: OEIS A237768, https://oeis.org/A237768 (Zhi-Wei Sun).
-/

namespace OMA.R_oeis_a237768_R1

open OMA.S_oeis_a237768

/-- Existence beyond the computed range. -/
def H1 : Prop := ∀ n : ℕ, 81 < n → 0 < a n

/-- Exclusion beyond the computed range: a unique representation for `n > 81` is impossible. -/
def H2 : Prop :=
  ∀ n : ℕ, 81 < n → a n = 1 →
    n ∈ ({5, 12, 20, 21, 26, 27, 30, 31, 32, 60, 61, 68, 69, 80, 81} : Finset ℕ)

/-- The complete determination of `a` on `5, …, 81`. -/
theorem cert : ∀ k : Fin 77,
    0 < a ((k : ℕ) + 5) ∧
      (a ((k : ℕ) + 5) = 1 ↔
        ((k : ℕ) + 5) ∈ ({5, 12, 20, 21, 26, 27, 30, 31, 32, 60, 61, 68, 69, 80,
          81} : Finset ℕ)) := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237768.main := by
  intro h1 h2
  constructor
  · intro n hn
    by_cases h : n ≤ 81
    · have hk : n - 5 < 77 := by omega
      have := (cert ⟨n - 5, hk⟩).1
      rwa [Nat.sub_add_cancel (by omega)] at this
    · exact h1 n (by omega)
  · intro n hn hone
    by_cases h : n ≤ 81
    · have hk : n - 5 < 77 := by omega
      have := (cert ⟨n - 5, hk⟩).2
      rw [Nat.sub_add_cancel (by omega)] at this
      exact this.1 hone
    · exact h2 n (by omega) hone

end OMA.R_oeis_a237768_R1
