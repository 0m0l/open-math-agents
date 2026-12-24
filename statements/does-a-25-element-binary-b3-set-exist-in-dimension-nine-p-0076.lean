import Mathlib

/-!
# Does a 25-element binary B₃ set exist in dimension nine?

Source: https://github.com/mikec-ai/math-research/tree/0e0be6baadc0ee81b1d525f7eae385838140c234/binary-b3 (README.md, the bold question in its section Context and question)

The precise wording below follows the problem page
https://lefttosolve.com/p/does-a-25-element-binary-b3-set-exist-in-dimension-nine-p-0076,
which agrees with the definition in the README.

A binary B₃ set (in dimension nine) is a subset of `{0,1}^9` in which each sum of three words
identifies the unordered multiset of its summands: words may repeat, and coordinates are added in
the integers. Precisely, `S ⊆ {0,1}^9` is a binary B₃ set when for all `a, b, c, d, e, f ∈ S`
(repetition allowed) the equality `a + b + c = d + e + f` in `ℤ^9`, with coordinatewise integer
addition, implies that `(d, e, f)` is a permutation of `(a, b, c)`. This is also the definition
of OEIS A396704, whose terms are the maximum size of a B₃ set in `{0,1}^n`.

The note exhibits a 24-element binary B₃ set in dimension nine, so the maximum size `M₃(9)` is at
least 24, and asks: does a 25-element binary B₃ set in dimension nine exist? A negative answer
would give the exact maximum `M₃(9) = 24`, since every subset of a binary B₃ set is again one; a
positive answer would improve the lower bound.

Conventions:
- The yes/no question is stated as its positive proposition: `main` asserts that a 25-element
  binary B₃ set in dimension nine exists. The source conjectures neither answer; a disproof of
  `main` shows that no such set exists, which with the 24-element example of the source gives
  `M₃(9) = 24`.
- `ℤ^9` is `Fin 9 → ℤ` (coordinates indexed by `Fin 9`), and `{0,1}^9` is the set of its vectors
  all of whose coordinates are `0` or `1`. The sum `a + b + c` is the pointwise addition of
  `Fin 9 → ℤ`, that is coordinatewise addition over the integers (not modulo 2).
- `S` is a `Finset` (every subset of the finite cube `{0,1}^9` is finite), so its elements are
  distinct words, and cardinality 25 is `S.card = 25`, exactly as in the source.
- The six words `a, b, c, d, e, f` range independently over `S`, so repetitions are allowed.
- `(d, e, f)` is a permutation of `(a, b, c)` is `List.Perm [d, e, f] [a, b, c]`, which says the
  same as equality of the multisets `{a, b, c}` and `{d, e, f}` (`Multiset.coe_eq_coe`).
- `IsBinaryB3Set` is defined for every dimension `n`; `main` uses it only for `n = 9`.

Not stated here: the results of the note itself (its explicit 24-element binary B₃ set, and the
check that no single word can be added to it), which are the context of the question.

Credit: @cenyejinxi
-/

namespace OMA.S_does_a_25_element_binary_b3_set_exist_in_dimension_nine_p_0076

/-- `S ⊆ ℤ^n` is a binary B₃ set in dimension `n`: every element of `S` lies in `{0,1}^n` (each
coordinate is `0` or `1`), and for all `a, b, c, d, e, f ∈ S` (repetition allowed) the equality
`a + b + c = d + e + f` in `ℤ^n` (coordinatewise integer addition) implies that `(d, e, f)` is a
permutation of `(a, b, c)`. -/
def IsBinaryB3Set (n : ℕ) (S : Finset (Fin n → ℤ)) : Prop :=
  (∀ x ∈ S, ∀ i, x i = 0 ∨ x i = 1) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S, ∀ f ∈ S,
      a + b + c = d + e + f → List.Perm [d, e, f] [a, b, c]

/-- There exists a binary B₃ set in dimension nine with exactly 25 elements. -/
theorem main : ∃ S : Finset (Fin 9 → ℤ), S.card = 25 ∧ IsBinaryB3Set 9 S := by
  sorry

end OMA.S_does_a_25_element_binary_b3_set_exist_in_dimension_nine_p_0076
