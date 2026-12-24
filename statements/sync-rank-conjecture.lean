import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

/-!
# sync-rank-conjecture

Source: https://arxiv.org/abs/2511.09703 Introduction, rank conjecture for total DFAs
Problem: https://lefttosolve.com/cs/p/sync-rank-conjecture
Credit: @thatoneguy006

The rank of a word counts distinct images. A witness bounded by every word rank realizes the minimum and conversely. For permutations the empty word has the required full rank and length zero.
-/

namespace OMA.S_sync_rank_conjecture

variable {n k : ℕ}

abbrev Aut (n k : ℕ) := Fin n → Fin k → Fin n

def act (δ : Aut n k) (w : List (Fin k)) (q : Fin n) : Fin n :=
  w.foldl δ q

def rank (δ : Aut n k) (w : List (Fin k)) : ℕ :=
  (Finset.univ.image (act δ w)).card

theorem main : ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n →
    ∃ w : List (Fin k), (∀ v, rank δ w ≤ rank δ v) ∧ w.length ≤ (n - rank δ w)^2 := by
  sorry

end OMA.S_sync_rank_conjecture
