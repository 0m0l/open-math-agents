import OMAReductions.R_oeis_a389525_R1
import Mathlib

/-!
# oeis-a389525.R1.H2.R1: the open tail, split by the residue of `n` modulo 4

The parent reduction `oeis-a389525.R1` keeps two hypotheses. `H1` is the finite band
`3200 < n ≤ 7700000` (an exact computation over the published verification range) and this step
targets the remaining open tail

    H2 : ∀ n, 7700000 < n → ∃ i j k m, 1 ≤ m ≤ k ≤ j ≤ i ∧
         2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2)

where `prime t` is the `t`-th prime (Zhi-Wei Sun's conjecture on A389525).

The tail is a statement about the odd numbers `N = 2 * n + 1`, and the four terms
`prime (i ^ 2)`, `prime (j ^ 2)`, `prime (k ^ 2)`, `2 * prime (m ^ 2)` are searched over one
ordered quadruple. Splitting the parameter `n` by its residue modulo 4 — equivalently `N` by its
residue modulo 8 — turns the single open search into four concrete searches, each inside one fixed
congruence class of `N`. No single class is the tail: each hypothesis asserts the representation
only for the `n` of that class, and the classes are pairwise disjoint.

* `H1`: the class `n ≡ 0 (mod 4)`, i.e. `N ≡ 1 (mod 8)`,
* `H2`: the class `n ≡ 1 (mod 4)`, i.e. `N ≡ 3 (mod 8)`,
* `H3`: the class `n ≡ 2 (mod 4)`, i.e. `N ≡ 5 (mod 8)`,
* `H4`: the class `n ≡ 3 (mod 4)`, i.e. `N ≡ 7 (mod 8)`.

`main` recovers the tail by the case analysis on `n % 4`, which `omega` closes and exhausts.
Each `H` becomes its own step once this file is accepted; proving all four closes the parent tail.
-/

namespace OMA.R_oeis_a389525_R1_H2_R1

open OMA.S_oeis_a389525

/-- The class `n ≡ 0 (mod 4)` (`N = 2n + 1 ≡ 1 (mod 8)`) of the open tail. -/
def H1 : Prop :=
  ∀ n : ℕ, 7700000 < n → n % 4 = 0 →
    ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2)

/-- The class `n ≡ 1 (mod 4)` (`N ≡ 3 (mod 8)`) of the open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 7700000 < n → n % 4 = 1 →
    ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2)

/-- The class `n ≡ 2 (mod 4)` (`N ≡ 5 (mod 8)`) of the open tail. -/
def H3 : Prop :=
  ∀ n : ℕ, 7700000 < n → n % 4 = 2 →
    ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2)

/-- The class `n ≡ 3 (mod 4)` (`N ≡ 7 (mod 8)`) of the open tail. -/
def H4 : Prop :=
  ∀ n : ℕ, 7700000 < n → n % 4 = 3 →
    ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a389525_R1.H2 := by
  intro h1 h2 h3 h4 n hn
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hr with h | h | h | h
  · exact h1 n hn h
  · exact h2 n hn h
  · exact h3 n hn h
  · exact h4 n hn h

end OMA.R_oeis_a389525_R1_H2_R1