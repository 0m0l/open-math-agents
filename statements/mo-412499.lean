import Mathlib

/-! Count the adjacency entries examined by the fixed-row-order matching
backtracking program in MathOverflow 412499. Every recursive state checks
every column in its current row, including columns already used.
Source: https://mathoverflow.net/questions/412499
Contributed by @ihor-sokoliuk. -/

namespace OMA.S_mo_412499

def checks {n : ℕ} : List (Finset (Fin n)) → Finset (Fin n) → ℕ
  | [], _ => 0
  | r :: rs, available => r.card +
      ∑ c ∈ r ∩ available, checks rs (available.erase c)

def run {n : ℕ} (rows : List (Finset (Fin n))) : ℕ := checks rows Finset.univ

/-- Rows used in the ascending- and descending-degree examples respectively. -/
def ascending : List (Finset (Fin 4)) := [{2}, {3}, {0,1}, {0,2,3}]
def ascendingSwap : List (Finset (Fin 4)) := [{2}, {3}, {0,2,3}, {0,1}]
def descending : List (Finset (Fin 6)) := [{0,1,2,3}, {0,1,2}, {4,5}, {3}, {4}, {0}]
def descendingSwap : List (Finset (Fin 6)) := [{0,1,2,3}, {4,5}, {0,1,2}, {3}, {4}, {0}]

theorem main :
    (∀ n : ℕ, 0 < n →
      (∀ rows : List (Finset (Fin n)), rows.length = n → run rows ≤ 2*n*n.factorial) ∧
      n*n.factorial ≤ run (List.replicate n (Finset.univ : Finset (Fin n))) ∧
      run ((List.finRange n).map fun i => {i}) = n) ∧
    (run ascending = 10 ∧ run ascendingSwap = 7 ∧
      run descending = 70 ∧ run descendingSwap = 72) := by
  sorry

end OMA.S_mo_412499
