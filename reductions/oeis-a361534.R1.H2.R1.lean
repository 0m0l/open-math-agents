import OMAReductions.R_oeis_a361534_R1
import Mathlib

/-!
# Two claims in the permutation core of A361534

Every sequence that starts `1, 2, 3` and follows the chosen-prime rule is
conjectured to be a permutation of the positive integers, and to list its
prime terms in increasing order. These are the two independent claims of
the OEIS entry. This file separates them.

* `H1`: every such sequence is a bijection from `ℕ` onto the positive integers.
* `H2`: every such sequence lists its prime terms in increasing order.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a361534_R1_H2_R1

open OMA.S_oeis_a361534

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → a 1 = 2 → a 2 = 3 →
    (∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3))) →
    Set.BijOn a Set.univ (Set.Ioi 0)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → a 1 = 2 → a 2 = 3 →
    (∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3))) →
    ∀ i j : ℕ, i < j → (a i).Prime → (a j).Prime → a i < a j

theorem main : H1 → H2 → OMA.R_oeis_a361534_R1.H2 := by
  intro hbij hord a h0 h1 h2 hrec
  exact ⟨hbij a h0 h1 h2 hrec, hord a h0 h1 h2 hrec⟩

end OMA.R_oeis_a361534_R1_H2_R1
