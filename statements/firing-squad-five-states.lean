import Mathlib.Logic.Function.Iterate

/-!
# Is there a five-state minimal-time firing squad?

Source: https://arxiv.org/abs/2611.11080
Problem: https://lefttosolve.com/cs/p/firing-squad-five-states
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_firing_squad_five_states

/-- local rule of a 5-state CA on a finite line; `none` is the border.
    States: 0 = quiescent, 1 = general, 2 = fire. -/
abbrev Rule := Option (Fin 5) × Fin 5 × Option (Fin 5) → Fin 5

def step (δ : Rule) (n : ℕ) (c : ℕ → Fin 5) : ℕ → Fin 5 := fun i =>
  δ (if i = 0 then none else some (c (i - 1)), c i, if i + 1 < n then some (c (i + 1)) else none)

def init : ℕ → Fin 5 := fun i => if i = 0 then 1 else 0

def run (δ : Rule) (n t : ℕ) : ℕ → Fin 5 := (step δ n)^[t] init
/-- minimal-time solution: quiescent cells stay quiescent, and every line of n ≥ 2 cells
    has all cells in the fire state at time 2n-2 and no cell in it earlier -/
def MinimalTimeSolution (δ : Rule) : Prop :=
  (∀ l r : Option (Fin 5), (l = none ∨ l = some 0) → (r = none ∨ r = some 0) → δ (l, 0, r) = 0) ∧
  ∀ n ≥ 2, (∀ i < n, run δ n (2 * n - 2) i = 2) ∧ ∀ t < 2 * n - 2, ∀ i < n, run δ n t i ≠ 2
/-- Does a 5-state minimal-time firing squad exist? A proof of this or of its negation counts. -/

theorem main : ∃ δ : Rule, MinimalTimeSolution δ := by
  sorry

end OMA.S_firing_squad_five_states
