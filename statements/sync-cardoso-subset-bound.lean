import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

/-!
# sync-cardoso-subset-bound

Source: https://arxiv.org/abs/2608.24245 Conjecture 9 (Cardoso)
Problem: https://lefttosolve.com/cs/p/sync-cardoso-subset-bound
Credit: @thatoneguy006

The subset is nonempty and its image must be a singleton. For positive s, (a+s-1)/s by natural division is the ceiling of a/s. Moving the correction to the left avoids truncated subtraction. A singleton has bound zero and the full set has bound (n-1)².
-/

namespace OMA.S_sync_cardoso_subset_bound

variable {n k : ℕ}

abbrev Aut (n k : ℕ) := Fin n → Fin k → Fin n

def act (δ : Aut n k) (w : List (Fin k)) (q : Fin n) : Fin n :=
  w.foldl δ q

def Reset (δ : Aut n k) (w : List (Fin k)) : Prop :=
  ∃ q, ∀ p, act δ w p = q

def ceilDiv (a s : ℕ) := (a+s-1)/s

theorem main : ∀ (n k : ℕ) (δ : Aut n k), (∃ w, Reset δ w) →
    ∀ S : Finset (Fin n), S.Nonempty →
    let s := S.card
    ∃ w : List (Fin k), w.length + ceilDiv (n-s) s * (2*n - s * ceilDiv n s - 1) ≤ (n-1)^2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q := by
  sorry

end OMA.S_sync_cardoso_subset_bound
