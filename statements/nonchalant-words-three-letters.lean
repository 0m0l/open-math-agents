import Mathlib

/-!
# Nonchalant words on three letters

Source: https://arxiv.org/abs/2608.10591
Credit: @winsid96

The ternary case of Hng and Rathke, Conjecture 1.3. We ask whether the
construction runs forever. Convergence of the words is a separate question.
-/

namespace OMA.S_nonchalant_words_three_letters

/-- A square starts at the beginning of some suffix and consists of two
equal blocks of positive length. Only test lengths that fit twice. -/
def squareFree (w : List (Fin 3)) : Bool :=
  w.tails.all fun s =>
    (List.range (s.length / 2)).all fun i =>
      let k := i + 1
      s.take k != (s.drop k).take k

/-- Try the shortest suffix first, including the empty suffix. At each cut
try the letters in increasing order. Return none if no insertion works. -/
def step (w : List (Fin 3)) : Option (List (Fin 3)) :=
  (List.range (w.length + 1)).findSome? fun suffixLength =>
    let i := w.length - suffixLength
    ((List.finRange 3).map fun a => w.take i ++ (a :: w.drop i)).find? squareFree

/-- The word after n insertions, with failure propagated to all later steps. -/
def word : ℕ → Option (List (Fin 3))
  | 0 => some []
  | n + 1 => (word n).bind step

theorem main : ∀ n : ℕ, (word n).isSome = true := by
  sorry

end OMA.S_nonchalant_words_three_letters
