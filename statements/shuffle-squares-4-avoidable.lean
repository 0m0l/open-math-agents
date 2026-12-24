import Mathlib

/-!
# Are shuffle squares avoidable on four letters?

Source: https://hexagonmath.org/2612.01822
Credit: @nlhoahiep

Question, as the problem states it: "A shuffle square is a nonempty word whose positions can be
split into two sets that spell the same word (an interleaving of two copies of one word). Is there
an infinite word over a 4-letter alphabet none of whose factors (contiguous blocks) is a shuffle
square?"

Conventions:
* Finite words are `List`s; an infinite word over four letters is `x : ℕ → Fin 4`, and its factor
  of length `m` at position `i` is `x i, x (i+1), …, x (i+m−1)`.
* `pick w S` lists the letters of `w` at the positions in `S` (positions `≥ w.length` ignored),
  in order; `w` is a shuffle square when, for some set `S` of positions, the letters at `S` and the
  letters at the other positions spell the same word.

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_shuffle_squares_4_avoidable

/-- The letters of `w` at the positions in `S`, in order. -/
def pick {α : Type*} (w : List α) (S : Finset ℕ) : List α :=
  ((List.range w.length).filter (· ∈ S)).filterMap fun i => w[i]?

/-- `w` is a shuffle square: its positions split into two sets spelling the same word. -/
def IsShuffleSquare {α : Type*} [DecidableEq α] (w : List α) : Prop :=
  ∃ S : Finset ℕ, pick w S = pick w ((Finset.range w.length) \ S)

/-- The factor of length `m` of `x` at position `i`. -/
def factor (x : ℕ → Fin 4) (i m : ℕ) : List (Fin 4) := List.ofFn fun k : Fin m => x (i + k)

/-- Some infinite word over four letters has no nonempty factor that is a shuffle square. -/
theorem main : ∃ x : ℕ → Fin 4, ∀ i m : ℕ, 1 ≤ m → ¬ IsShuffleSquare (factor x i m) := by
  sorry

end OMA.S_shuffle_squares_4_avoidable
