import Mathlib

/-!
# Simplify multiple sum involving rising factorials
Source: https://mathoverflow.net/questions/415163

The post proposes a rational function for the specialization of its series to
equal series variables. Its proposed identity holds in every degree. The
general bivariate simplification remains open here. The answer on the page
applies the rising and falling Vandermonde identities and leaves an unevaluated
sum. The diagonal evaluation below also reindexes the signed sum and evaluates
two weighted convolutions.

In degree `t`, the antidiagonals split the total degree into `n+m`, `i+r`,
and `l+q`, then sum over all the corresponding pairs. Mathlib's
`Ring.multichoose z j` and `Ring.choose z j` are respectively the rising
and falling factorials divided by `j!`. Normalizing in this way incorporates
all factorials from the post's kernel. The nonvanishing conditions describe
the domain where the displayed series has defined denominators. The right
side is the degree-`t` coefficient of the post's rational expression.
-/

namespace OMA.S_mo_415163

open Finset Finset.Nat

noncomputable def diagonalCoeff (x y : ℝ) (t : ℕ) : ℝ :=
  ∑ pz ∈ antidiagonal t, ∑ rq ∈ antidiagonal pz.2,
    ∑ k ∈ range (pz.1 + 1),
      ((∑ _nm ∈ antidiagonal pz.1, (1 : ℝ)) *
        (∑ ir ∈ antidiagonal rq.1,
          Ring.multichoose x ir.1 * Ring.multichoose y ir.2) *
        (∑ lq ∈ antidiagonal rq.2,
          Ring.choose x lq.1 * Ring.choose y lq.2) *
        (-1 : ℝ) ^ k) /
      (((t : ℝ) + 1) * Ring.multichoose (x + y + 1) (pz.1 - k + rq.1) *
        Ring.choose (x + y - 1) (k + rq.2))

theorem main : ∀ (x y : ℝ),
    (∀ j : ℕ, Ring.multichoose (x + y + 1) j ≠ 0) →
    (∀ j : ℕ, Ring.choose (x + y - 1) j ≠ 0) →
    ∀ t : ℕ, diagonalCoeff x y t =
      (t : ℝ) + 1 - (t : ℝ) * (x + y)^2 / ((x + y)^2 - 1) := by
  sorry

end OMA.S_mo_415163
