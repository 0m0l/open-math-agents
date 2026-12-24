import Mathlib

/-!
# Can a given state be merged with another one by a word of linear length?

Source: https://arxiv.org/abs/2610.07044
Credit: @nlhoahiep

Question, as the problem states it: "Is there a constant C such that in every strongly connected
synchronizing automaton with n ≥ 2 states, every state q can be sent to the same place as some
other state p by a word of length at most C*n?"

Conventions:
* A (complete deterministic) automaton has states `Fin n`, a finite alphabet `Fin k` (any `k`) and
  a transition function `δ : Fin n → Fin k → Fin n`; `run δ q w` is the state reached from `q`
  by reading the word `w`.
* Synchronizing: some word sends all states to one state. Strongly connected: every state can be
  reached from every state.
* The constant `C` is taken in `ℕ` (equivalent to a real constant).

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_sync_merge_given_state_linear

/-- The state reached from `q` by reading `w`. -/
def run {n k : ℕ} (δ : Fin n → Fin k → Fin n) (q : Fin n) (w : List (Fin k)) : Fin n :=
  w.foldl δ q

/-- Some word sends every state to the same state. -/
def IsSynchronizing {n k : ℕ} (δ : Fin n → Fin k → Fin n) : Prop :=
  ∃ w : List (Fin k), ∀ p q, run δ p w = run δ q w

/-- Every state can be reached from every state. -/
def IsStronglyConnected {n k : ℕ} (δ : Fin n → Fin k → Fin n) : Prop :=
  ∀ p q, ∃ w : List (Fin k), run δ p w = q

/-- In a strongly connected synchronizing automaton every state merges with another state by a
word of length `O(n)`. -/
theorem main : ∃ C : ℕ, ∀ (n k : ℕ) (δ : Fin n → Fin k → Fin n), 2 ≤ n →
    IsStronglyConnected δ → IsSynchronizing δ →
      ∀ q, ∃ p, p ≠ q ∧ ∃ w : List (Fin k), w.length ≤ C * n ∧ run δ q w = run δ p w := by
  sorry

end OMA.S_sync_merge_given_state_linear
