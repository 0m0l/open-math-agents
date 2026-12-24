import Mathlib

/-!
# Formalize ignorance

Source: https://mathoverflow.net/questions/324117
Credit: @bry789123-star

The post describes an algorithm on binary words: start with `i = 1`; reading the word
left to right, on a letter `1` increase `i` by one, otherwise write down `i` and reset
`i = 1`; at the end write down `i`. It states that this algorithm maps the binary words
of length `n` bijectively onto the compositions of `n + 1` (lists of positive integers
summing to `n + 1`). Binary letters are encoded as `Bool`, with `true` for the letter `1`.
The post's wider question (formalizing that an algorithm does not use a description of
its codomain) is not what is stated here.
-/

namespace OMA.S_mo_324117

/-- The algorithm with current counter `i`, run on the rest `w` of the word; it returns
the list of numbers written down. -/
def run : List Bool → ℕ → List ℕ
  | [], i => [i]
  | l :: w, i => if l = true then run w (i + 1) else i :: run w 1

/-- The map of the post: run the algorithm starting with `i = 1`. -/
def f (w : List Bool) : List ℕ := run w 1

theorem main : ∀ n : ℕ, Set.BijOn f {w : List Bool | w.length = n}
    {c : List ℕ | (∀ x ∈ c, 0 < x) ∧ c.sum = n + 1} := by
  sorry

end OMA.S_mo_324117
