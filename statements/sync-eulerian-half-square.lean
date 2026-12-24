import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

/-!
# sync-eulerian-half-square

Source: https://arxiv.org/abs/2608.24245 Section 2.8.2, conjectured tight lower bound
Problem: https://lefttosolve.com/cs/p/sync-eulerian-half-square
Credit: @thatoneguy006

Each letter contributes one outgoing edge per state. Incoming edges count pairs, including parallel edges. Twice the length plus three at most n² implements the floor exactly. At n=3 three constant letters give a balanced example with reset length one and bound three.
-/

namespace OMA.S_sync_eulerian_half_square

variable {n k : ℕ}

abbrev Aut (n k : ℕ) := Fin n → Fin k → Fin n

def act (δ : Aut n k) (w : List (Fin k)) (q : Fin n) : Fin n :=
  w.foldl δ q

def Strong (δ : Aut n k) : Prop :=
  ∀ p q, ∃ w, act δ w p = q

def Reset (δ : Aut n k) (w : List (Fin k)) : Prop :=
  ∃ q, ∀ p, act δ w p = q

def Eulerian (δ : Aut n k) : Prop :=
  Strong δ ∧ ∀ q, (Finset.univ.filter (fun e : Fin n × Fin k => δ e.1 e.2 = q)).card = k

theorem main : ∀ (n k : ℕ) (δ : Aut n k), 3 ≤ n → Eulerian δ → (∃ w, Reset δ w) →
    ∃ w : List (Fin k), 2*w.length + 3 ≤ n^2 ∧ Reset δ w := by
  sorry

end OMA.S_sync_eulerian_half_square
