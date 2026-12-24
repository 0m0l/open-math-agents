import Mathlib

/-!
# Bounded continued-fraction digits and all large determinant-one traces

Source: https://lefttosolve.com/p/can-bounded-continued-fraction-digits-realize-every-sufficie-p-0091 (the question in the statement of this community proposal)

It is the determinant-one form, for the initial-interval alphabets {1, …, H}, of McMullen's trace
question recorded by Bourgain and Kontorovich, On Zaremba's conjecture,
https://arxiv.org/abs/1107.3776 (Remark 1.44), with the even-word convention of Bourgain and
Kontorovich, Beyond expansion IV, https://arxiv.org/abs/1310.7190 (Section 1.3).

For each positive integer a, set M(a) = [[0, 1], [1, a]] (the rows of a 2 × 2 matrix). Do there
exist integers H ≥ 2 and T such that for every integer t ≥ T there are an integer r ≥ 1 and
digits a_1, …, a_{2r} ∈ {1, …, H} satisfying tr(M(a_1) ⋯ M(a_{2r})) = t? The length is even, so
the product has determinant one. Only existence of a representation is required.

Conventions:
- The source asks a yes/no question and states no answer; main is the affirmative proposition
  (proving main answers yes, proving its negation answers no). Yes is what the Local-Global
  Conjecture for Traces (Beyond expansion IV, Conjecture 1.11) predicts, for instance with H = 2.
- H, T, t and the digits are integers (ℤ), as in the source; T carries no sign condition.
- r is a natural number with 1 ≤ r. The digits a_1, …, a_{2r} are a function
  a : Fin (2 * r) → ℤ (a_{i+1} is a i, for i = 0, …, 2r - 1), each with 1 ≤ a i ≤ H, that is
  in {1, …, H}; digits may repeat.
- M a is the integer matrix !![0, 1; 1, a] in Matrix (Fin 2) (Fin 2) ℤ, as in the source and in
  On Zaremba's conjecture. It is defined for every integer a, but main only applies it to digits
  in {1, …, H}. (Beyond expansion IV uses !![a, 1; 1, 0], the conjugate of M a by
  !![0, 1; 1, 0]; the traces are the same.)
- The product M(a_1) ⋯ M(a_{2r}) keeps this order: it is the List.prod of
  List.ofFn (fun i => M (a i)) in the noncommutative ring of 2 × 2 integer matrices. The trace
  tr is Matrix.trace.
- Only existence is asked: no bound on the number of representations of t.

Credit: @cenyejinxi
-/

namespace OMA.S_can_bounded_continued_fraction_digits_realize_every_sufficie_p_0091

/-- The continued-fraction matrix `M(a) = !![0, 1; 1, a]`, with integer entries. -/
def M (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; 1, a]

theorem main :
    ∃ H : ℤ, 2 ≤ H ∧ ∃ T : ℤ, ∀ t : ℤ, T ≤ t →
      ∃ r : ℕ, 1 ≤ r ∧ ∃ a : Fin (2 * r) → ℤ, (∀ i, 1 ≤ a i ∧ a i ≤ H) ∧
        Matrix.trace (List.ofFn fun i => M (a i)).prod = t := by
  sorry

end OMA.S_can_bounded_continued_fraction_digits_realize_every_sufficie_p_0091
