import Mathlib

/-!
# Correcting an unfinished generalized Sudoku

Source: https://mathoverflow.net/questions/295423

A board has (n+1)^2 rows, columns and symbols, and square boxes of side n+1.
A coordinate has two components, its band (or stack) and its offset. The input
is the explicit table of clues, with no special protection for the original
givens. A certificate is the explicit table of one full grid. Equal symbols
in a common row, column or box must occupy the same cell. Since each unit has
as many cells as there are symbols, this is the usual exactly-once rule.

The deletion-budget decision problem is NP-complete. The lower bound uses the
known NP-completeness of generalized Sudoku completion (Yato and Seta, 2003,
https://globals.ieice.org/en_transactions/fundamentals/10.1587/e86-a_5_1052/_p).
Below the zero-budget reduction, the polynomial certificate and the recovery
of both meanings of “minimal” are proved directly. The cited NP-completeness
theorem for the starting problem is a literature input.

With C cells, there are C certificate entries, C² ordered peer tests and at
most C discrepancies to count and check against the allowed-deletion table.
All comparisons and finite-table operations have polynomial cost. The
restricted-budget decision oracle therefore belongs to NP as well. An optimum
deletion set uses at most C+1 budget tests and one restricted-budget test per
cell. An inclusion-minimal deletion set uses just one ordinary completion query
per cell. Its being empty decides completion of the original puzzle.

If an oracle accepts only visibly inconsistent puzzles, ordinary completion
still polynomial-time Turing-reduces to the one-deletion decision problem.
When a row has two blanks, put the same trial digit in both. The new puzzle is
visibly inconsistent. Try every digit; a one-deletion repair is possible for
some trial digit precisely when the original puzzle has a completion.
Otherwise each row has at most one blank. Its missing symbol is forced and the
candidate full grid can be checked directly. For this calculation, identify
the symbols with pairs of residues modulo the box side and take the difference
between the sum of all symbols and the sum of the given row entries.
-/

namespace OMA.S_mo_295423

abbrev Line (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev Cell (n : ℕ) := Line n × Line n
abbrev Grid (n : ℕ) := Cell n → Line n
abbrev Puzzle (n : ℕ) := Cell n → Option (Line n)

def cells (n : ℕ) : List (Cell n) :=
  let a := List.finRange (n+1)
  let lines := a.product a
  lines.product lines

def peer {n : ℕ} (x y : Cell n) : Bool :=
  decide (x.1 = y.1 ∨ x.2 = y.2 ∨ (x.1.1 = y.1.1 ∧ x.2.1 = y.2.1))

def Valid {n : ℕ} (g : Grid n) : Prop :=
  ∀ x y, peer x y = true → g x = g y → x = y

def Solvable {n : ℕ} (P : Puzzle n) : Prop :=
  ∃ g : Grid n, Valid g ∧ ∀ x a, P x = some a → g x = a

def remove {n : ℕ} (P : Puzzle n) (D : Finset (Cell n)) : Puzzle n :=
  fun x => if x ∈ D then none else P x

def wrong {n : ℕ} (P : Puzzle n) (g : Grid n) : Finset (Cell n) :=
  Finset.univ.filter fun x => (P x).isSome ∧ P x ≠ some (g x)

def certify {n : ℕ} (P : Puzzle n) (k : ℕ) (allowed : Finset (Cell n)) (g : Grid n) : Bool :=
  let pairs := (cells n).product (cells n)
  let bad := wrong P g
  pairs.all (fun xy => decide (peer xy.1 xy.2 = true → g xy.1 = g xy.2 → xy.1 = xy.2))
    && decide (bad ⊆ allowed ∧ bad.card ≤ k)

def prune {α : Type} [DecidableEq α] (ask : Finset α → Bool) :
    List α → Finset α → Finset α
  | [], D => D
  | x :: xs, D => prune ask xs (if ask (D.erase x) then D.erase x else D)

def budgets (ask : ℕ → Bool) (C : ℕ) : Finset ℕ :=
  insert C ((Finset.range (C+1)).filter fun k => ask k)

def leastBudget (ask : ℕ → Bool) (C : ℕ) : ℕ :=
  (budgets ask C).min' (Finset.insert_nonempty _ _)

def minimum {n : ℕ} (ask : ℕ → Finset (Cell n) → Bool) : Finset (Cell n) :=
  let k := leastBudget (fun t => ask t Finset.univ) (cells n).length
  prune (ask k) (cells n) Finset.univ

def duplicate {n : ℕ} (P : Puzzle n) (x y : Cell n) (a : Line n) : Puzzle n :=
  fun z => if z = x ∨ z = y then some a else P z

def forcedRows {n : ℕ} (P : Puzzle n) : Grid n :=
  fun x => (P x).getD ((∑ a : Line n, a) - ∑ j : Line n, (P (x.1,j)).getD 0)

theorem main : ∀ (n : ℕ) (P : Puzzle n),
    let C := (n+1)^4
    (cells n).length = C ∧ ((cells n).product (cells n)).length = C*C ∧
    (∀ k D, (∃ g, certify P k D g = true) ↔
      ∃ E ⊆ D, E.card ≤ k ∧ Solvable (remove P E)) ∧
    (Solvable P ↔ ∃ g, certify P 0 Finset.univ g = true) ∧
    (∀ ask : ℕ → Finset (Cell n) → Bool,
      (∀ k D, ask k D = true ↔ ∃ g, certify P k D g = true) →
      let M := minimum ask
      Solvable (remove P M) ∧ ∀ T, Solvable (remove P T) → M.card ≤ T.card) ∧
    (∀ ask : Finset (Cell n) → Bool,
      (∀ D, ask D = true ↔ Solvable (remove P D)) →
      let M := prune ask (cells n) Finset.univ
      Solvable (remove P M) ∧ (∀ x ∈ M, ¬ Solvable (remove P (M.erase x))) ∧
      (M = ∅ ↔ Solvable P)) ∧
    (∀ x y, x ≠ y → x.1 = y.1 → P x = none → P y = none →
      (∀ a, ¬ Solvable (duplicate P x y a)) ∧
      (Solvable P ↔ ∃ a g, certify (duplicate P x y a) 1 Finset.univ g = true)) ∧
    ((∀ (r i j : Line n), P (r,i) = none → P (r,j) = none → i = j) →
      (Solvable P ↔ Valid (forcedRows P))) := by
  sorry

end OMA.S_mo_295423
