import Mathlib

/-!
# Strictly decreasing subsequences and Schensted row insertion

Source: https://mathoverflow.net/questions/90540

The input is any word over a linearly ordered alphabet, including words with
repeated letters. In each row, replace the first entry strictly larger than the
incoming letter and pass that entry to the next row. If there is no larger
entry, append the letter and stop.

The row count is the maximum length of a strictly decreasing subsequence:
every such subsequence has at most that length, and one attains it.
-/

open scoped List

namespace OMA.S_mo_90540

universe u

structure Row (α : Type u) where
  first : α
  rest : List α

def Row.word {α : Type u} (r : Row α) : List α := r.first :: r.rest

variable {α : Type u} [LinearOrder α]

/-- Insert in one row, returning the updated row and the letter bumped, if any. -/
def bump (x : α) : List α → Row α × Option α
  | [] => (⟨x, []⟩, none)
  | a :: r =>
    if x < a then (⟨x, r⟩, some a)
    else let (r', y) := bump x r
         (⟨a, r'.word⟩, y)

/-- Rows are listed from top to bottom. -/
def insert (x : α) : List (Row α) → List (Row α)
  | [] => [⟨x, []⟩]
  | r :: t =>
    let (r', y) := bump x r.word
    r' :: (match y with
      | none => t
      | some b => insert b t)

/-- The rows of the insertion tableau of a word. -/
def tableau (w : List α) : List (Row α) :=
  w.foldl (fun t x => insert x t) []

theorem main : ∀ w : List α,
    (∀ s : List α, s <+ w → s.Pairwise (fun a b => b < a) →
        s.length ≤ (tableau w).length) ∧
    (∃ s : List α, s <+ w ∧ s.Pairwise (fun a b => b < a) ∧
        s.length = (tableau w).length) := by
  sorry

end OMA.S_mo_90540
