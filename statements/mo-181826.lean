import Mathlib

/-!
# Stricter Notion of Crossing in a Partition

Source: https://mathoverflow.net/questions/181826
Credit: @marcusbuffett

For labels a < b, resolving their crossing by placing the a block
before the b block takes one adjacent cross-label exchange per
b-before-a inversion. The parity of these inversion counts can
realize every simple graph on the labels, even if every label is
required to occur a positive even number of times. An edge contributes
the four-letter word a,b,a,b. Crossings between separate even-count
words contribute even parity.
-/

namespace OMA.S_mo_181826

def parity {α : Type*} [DecidableEq α] (a : α) (w : List α) : ZMod 2 :=
  w.count a

def crossing {α : Type*} [DecidableEq α] (a b : α) : List α → ZMod 2
  | [] => 0
  | x :: w => (if x = b then parity a w else 0) + crossing a b w

theorem main : ∀ (n : ℕ) (edges : Finset (Fin n × Fin n)),
    (∀ e ∈ edges, e.1 < e.2) →
    ∃ w : List (Fin n),
      (∀ a, a ∈ w ∧ parity a w = 0) ∧
      ∀ a b, a < b → crossing a b w = if (a, b) ∈ edges then 1 else 0 := by
  sorry

end OMA.S_mo_181826
