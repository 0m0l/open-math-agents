import Mathlib.Data.List.Basic
import Mathlib.Logic.Function.Iterate

/-!
# sync-aperiodic-strong-n-1

Source: https://arxiv.org/abs/2508.15655 B2, strongly connected aperiodic automata
Problem: https://lefttosolve.com/cs/p/sync-aperiodic-strong-n-1
Credit: @thatoneguy006

Every word transformation eventually stabilizes. On a finite set this is equivalent to every cycle being a fixed point, by following all orbits for n steps. A singleton resets with the empty word. No reset assumption is made.
-/

namespace OMA.S_sync_aperiodic_strong_n_1

variable {n k : ℕ}

abbrev Aut (n k : ℕ) := Fin n → Fin k → Fin n

def act (δ : Aut n k) (w : List (Fin k)) (q : Fin n) : Fin n :=
  w.foldl δ q

def Strong (δ : Aut n k) : Prop :=
  ∀ p q, ∃ w, act δ w p = q

def Reset (δ : Aut n k) (w : List (Fin k)) : Prop :=
  ∃ q, ∀ p, act δ w p = q

def Aperiodic (δ : Aut n k) : Prop :=
  ∀ w, ∃ m : ℕ, (act δ w)^[m] = (act δ w)^[m+1]

theorem main : ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n → Strong δ → Aperiodic δ →
    ∃ w : List (Fin k), w.length ≤ n-1 ∧ Reset δ w := by
  sorry

end OMA.S_sync_aperiodic_strong_n_1
