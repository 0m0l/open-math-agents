import Mathlib

/-!
# The nonchalant word: does this greedy program ever get stuck?

Source: https://arxiv.org/abs/2608.10591
Credit: @isturiz

Problem (as stated on the problem page). Start with the empty word. At each step insert one
letter from `{0, 1, 2}` so that the word stays square-free, as close to the right end as possible,
and among the letters allowed at that place take the smallest. Does this go on for ever?

`main` asserts that it goes on for ever; a proof of its negation (the program gets stuck after
finitely many steps) answers the question as well.

Conventions.
* Words are lists over `Fin 3` (letters `0 < 1 < 2`). A word is square-free if it has no factor
  `x x` with `x` nonempty.
* Inserting the letter `a` at place `i` (`0 ≤ i ≤ length`) gives `take i w ++ a :: drop i w`;
  place `length` is the right end, so "as close to the right end as possible" means the largest
  place at which some letter keeps the word square-free.
* One step of the program turns `w` into `w'` (`GreedyStep w w'`). The step is deterministic, so
  the program goes on for ever exactly when there is an infinite sequence of words starting with
  the empty word in which each word is obtained from the previous one by one step.
-/

namespace OMA.S_nonchalant_words_three_letters

/-- No factor `x x` with `x` nonempty. -/
def SquareFree (w : List (Fin 3)) : Prop :=
  ∀ u x v : List (Fin 3), w = u ++ x ++ x ++ v → x = []

/-- Insert the letter `a` at place `i` of `w` (place `w.length` is the right end). -/
def insertAt (w : List (Fin 3)) (i : ℕ) (a : Fin 3) : List (Fin 3) :=
  w.take i ++ a :: w.drop i

/-- One step of the program: `w'` is obtained from `w` by inserting the letter `a` at the place
`i`, where `i` is the largest place at which some letter keeps the word square-free and `a` is
the smallest letter that does so at place `i`. -/
def GreedyStep (w w' : List (Fin 3)) : Prop :=
  ∃ i : ℕ, ∃ a : Fin 3,
    i ≤ w.length ∧ w' = insertAt w i a ∧ SquareFree (insertAt w i a) ∧
      (∀ j : ℕ, i < j → j ≤ w.length → ∀ b : Fin 3, ¬ SquareFree (insertAt w j b)) ∧
        ∀ b : Fin 3, b < a → ¬ SquareFree (insertAt w i b)

/-- The program, started from the empty word, never gets stuck. -/
theorem main :
    ∃ w : ℕ → List (Fin 3), w 0 = [] ∧ ∀ k : ℕ, GreedyStep (w k) (w (k + 1)) := by
  sorry

end OMA.S_nonchalant_words_three_letters
