import Mathlib

/-!
# Two cuts make a shuffle square

Source: https://arxiv.org/abs/2503.22043
Credit: @nlhoahiep

Question, as the problem states it: "A shuffle square is a word whose letters can be split into two
equal subsequences, for example 010212 (012 and 012). Take a word on two letters in which each
letter occurs an even number of times. Can it always be cut into three pieces (some may be empty)
that can be put together again, in some order, to a shuffle square?"

Conventions:
* Words on two letters are `List (Fin 2)`. `pick w S` lists the letters of `w` at the positions in
  `S`, in order; `w` is a shuffle square when the letters at some set `S` of positions and those at
  the other positions spell the same word (the empty word is one).
* Cutting `w` into three pieces is `w = a ++ b ++ c`; putting them together in some order is the
  concatenation of `![a, b, c] ∘ σ` for a permutation `σ` of the three pieces.

`main` states the positive answer. Its negation (a word with no such cut) is the negative answer.
-/

namespace OMA.S_shuffle_square_two_cuts

/-- The letters of `w` at the positions in `S`, in order. -/
def pick {α : Type*} (w : List α) (S : Finset ℕ) : List α :=
  ((List.range w.length).filter (· ∈ S)).filterMap fun i => w[i]?

/-- `w` is a shuffle square: its positions split into two sets spelling the same word. -/
def IsShuffleSquare {α : Type*} [DecidableEq α] (w : List α) : Prop :=
  ∃ S : Finset ℕ, pick w S = pick w ((Finset.range w.length) \ S)

/-- Every binary word with an even number of each letter can be cut into three pieces that,
rearranged, form a shuffle square. -/
theorem main : ∀ w : List (Fin 2), (∀ c, Even (w.count c)) →
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧ ∃ σ : Equiv.Perm (Fin 3),
      IsShuffleSquare (List.ofFn fun i => ![a, b, c] (σ i)).flatten := by
  sorry

end OMA.S_shuffle_square_two_cuts
