import Mathlib

/-!
# Can a square-free word on four letters be impossible to extend anywhere?

Source: J. Grytczuk, H. Kordulewski and A. Niewiadomski, Extremal square-free words, Electron. J.
Combin. 27(1) (2020), P1.48 (extremal words exist over three letters; the four-letter case is
their conjecture).
Problem: https://lefttosolve.com/cs/p/extremal-square-free-four-letters
Credit: @nlhoahiep

A word is square-free if it has no factor `xx` with `x` nonempty. Is it true that in every
square-free word over four letters one can insert a letter somewhere (also at the ends) so that
the word stays square-free?

Conventions:
* Words are `List (Fin 4)`. `SquareFree w`: no factor `w[i..i+ℓ) = w[i+ℓ..i+2ℓ)` with `ℓ ≥ 1`.
* Inserting a letter `a` into `w = u ++ v` gives `u ++ a :: v` (`u` or `v` may be empty).
* `main` states that every square-free word over four letters can be extended (no extremal word
  exists). Its negation answers the question too.
-/

namespace OMA.S_extremal_square_free_four_letters

/-- `w` has no factor `xx` with `x` nonempty. -/
def SquareFree {α : Type} (w : List α) : Prop :=
  ∀ i ∈ Finset.range (w.length + 1), ∀ ℓ ∈ Finset.Icc 1 w.length, i + 2 * ℓ ≤ w.length →
    (w.drop i).take ℓ ≠ (w.drop (i + ℓ)).take ℓ

/-- Every square-free word over four letters stays square-free after inserting some letter at
some position. -/
theorem main : ∀ w : List (Fin 4), SquareFree w →
    ∃ u v : List (Fin 4), ∃ a : Fin 4, w = u ++ v ∧ SquareFree (u ++ a :: v) := by
  sorry

end OMA.S_extremal_square_free_four_letters
