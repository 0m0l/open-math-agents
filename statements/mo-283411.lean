import Mathlib

/-!
# If a timed automaton always terminates, does there exist a trace with a maximum length?

Source: https://mathoverflow.net/questions/283411
Credit: @marcusbuffett

Count discrete transitions, with the delay and action treated as
one transition. The standard finite region graph matches such
successors in both directions. The theorem uses the region
interface directly and gives a maximum length for concrete
traces whenever there is no infinite trace from the start state.
-/

namespace OMA.S_mo_283411

inductive HasTrace {C : Type*} (step : C → C → Prop) : C → ℕ → Prop
  | zero (c : C) : HasTrace step c 0
  | next {c d : C} {n : ℕ} : step c d → HasTrace step d n → HasTrace step c (n + 1)

theorem main :
    ∀ (C Q : Type*) [Finite Q] (step : C → C → Prop) (edge : Q → Q → Prop)
      (region : C → Q) (start : C),
    (∀ c d, step c d → edge (region c) (region d)) →
    (∀ c q, edge (region c) q → ∃ d, step c d ∧ region d = q) →
    (¬ ∃ f : ℕ → C, f 0 = start ∧ ∀ n, step (f n) (f (n + 1))) →
    ∃ n, HasTrace step start n ∧ ∀ m, HasTrace step start m → m ≤ n := by
  sorry

end OMA.S_mo_283411
