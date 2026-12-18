import Mathlib

/-!
# The explicit fibering maximum in the NLS ground-state monotonicity lemma

Source: arXiv:2205.04969 (normalized ground states and threshold scattering for focusing NLS on
`ℝ^d × 𝕋`), proof of the lemma labelled `monotone lemma`, where the fibering function
`g(t) = a t^2 - b t^{αd/2}` is maximised explicitly. Writing `q = αd/2`, the statement is:
for real `a > 0`, `b > 0`, `q > 2`, let `g(t) = a t^2 - b t^q` for `t > 0` and
`t* = (2a/(q b))^{1/(q-2)}`. Then `g' > 0` on `(0, t*)`, `g' < 0` on `(t*, ∞)`, `t*` is the
strict maximiser of `g` on `(0, ∞)`, and
`g(t*) = ((2/q)^{2/(q-2)} - (2/q)^{q/(q-2)}) a^{q/(q-2)} b^{-2/(q-2)}`
(the paper's formula with `q = αd/2`).

This is an elementary step inside the paper's proof, not one of its main theorems.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2205_04969

theorem main :
    ∀ a b q : ℝ, 0 < a → 0 < b → 2 < q →
      (∀ t : ℝ, 0 < t → t < (2 * a / (q * b)) ^ (1 / (q - 2)) →
        0 < deriv (fun s : ℝ => a * s ^ 2 - b * s ^ q) t) ∧
      (∀ t : ℝ, (2 * a / (q * b)) ^ (1 / (q - 2)) < t →
        deriv (fun s : ℝ => a * s ^ 2 - b * s ^ q) t < 0) ∧
      (∀ t : ℝ, 0 < t → t ≠ (2 * a / (q * b)) ^ (1 / (q - 2)) →
        a * t ^ 2 - b * t ^ q <
          a * ((2 * a / (q * b)) ^ (1 / (q - 2))) ^ 2
            - b * ((2 * a / (q * b)) ^ (1 / (q - 2))) ^ q) ∧
      a * ((2 * a / (q * b)) ^ (1 / (q - 2))) ^ 2
          - b * ((2 * a / (q * b)) ^ (1 / (q - 2))) ^ q =
        ((2 / q) ^ (2 / (q - 2)) - (2 / q) ^ (q / (q - 2))) * a ^ (q / (q - 2))
          * b ^ (-2 / (q - 2)) := by
  sorry

end OMA.S_arxiv_2205_04969
