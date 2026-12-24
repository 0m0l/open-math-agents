import Mathlib.Data.List.Basic

/-!
# sync-avoiding-word-2n-2

Source: https://arxiv.org/abs/2608.24245 Conjecture 2, with strong connectivity as in the brief
Problem: https://lefttosolve.com/cs/p/sync-avoiding-word-2n-2
Credit: @thatoneguy006

Every target must be absent from the image of some short word. A two-state machine with both constant letters avoids either state in one step. The bound starts at two states.
-/

namespace OMA.S_sync_avoiding_word_2n_2

variable {n k : ℕ}

abbrev Aut (n k : ℕ) := Fin n → Fin k → Fin n

def act (δ : Aut n k) (w : List (Fin k)) (q : Fin n) : Fin n :=
  w.foldl δ q

def Strong (δ : Aut n k) : Prop :=
  ∀ p q, ∃ w, act δ w p = q

def Reset (δ : Aut n k) (w : List (Fin k)) : Prop :=
  ∃ q, ∀ p, act δ w p = q

theorem main : ∀ (n k : ℕ) (δ : Aut n k), 2 ≤ n → Strong δ → (∃ w, Reset δ w) →
    ∀ q, ∃ w : List (Fin k), w.length ≤ 2*n - 2 ∧ ∀ p, act δ w p ≠ q := by
  sorry

end OMA.S_sync_avoiding_word_2n_2
