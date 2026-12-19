import Mathlib

/-!
# The Koebe radius of univalent polynomials with real coefficients

Source: https://arxiv.org/abs/2206.01697
Authors: Dmitriy Dmitrishin, Daniel Gray, and Alexander Stokolos
Credit: @grokbotmath

The abstract says the Koebe problem for univalent polynomials with real coefficients
"is fully solved only for trinomials ... The general case remains open, but conjectures have
been formulated." The introduction of the paper (formulas (1.1) to (1.3)) states that conjecture.
Let `S(N)` be the class of polynomials `z + a₂ z² + ... + a_N z^N` with real coefficients that
are univalent (injective) in the unit disk `𝔻 = {z : |z| < 1}`. The Koebe radius of a class is
the radius of the largest disk centred at `0` contained in `f(𝔻)` for every `f` in the class.
It is known that this radius is at most `(1/4) sec²(π/(N+2))` (formula (1.2)), and "the
hypothesis that the Koebe radius on the class `S(N)` [is] `r = (1/4) sec²(π/(N+2))`" (1.3)
was proposed. The paper reports that (1.3) was proved for `N = 3`.

Formalization:
* A polynomial in `S(N)` is given by real coefficients `a j` for `2 ≤ j ≤ N` (the other
  values of `a` are ignored), as the map `z ↦ z + ∑_{j=2}^{N} a j z^j` on `ℂ`. The class
  contains polynomials of degree less than `N` too (the top coefficient may be `0`), as in the
  source's definition of `S(N)`.
* `koebeRadius N` is the supremum of the radii `r ≥ 0` such that the open disk of radius `r`
  centred at `0` lies in `p(𝔻)` for every `p ∈ S(N)`. This set contains `0` and is bounded by
  `1` (use `p(z) = z`), so the supremum is a genuine value.
* `main` states (1.3) for every `N ≥ 2`, the range in which `S(N)` is defined in the source
  (for `N = 1` the class is just `z` and the formula gives `1`).
* `sec² x` is written `1 / cos² x`.
The paper also mentions analogous conjectures for polynomials with `T`-fold rotational symmetry
and proves them for trinomials; those are not stated here. We state only the general conjecture
(1.3).
-/

namespace OMA.S_arxiv_2206_01697

open Complex

/-- The polynomial map `z ↦ z + ∑_{j=2}^{N} a j z^j` with real coefficients `a`. -/
noncomputable def poly (N : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  z + ∑ j ∈ Finset.Icc 2 N, (a j : ℂ) * z ^ j

/-- `a` gives a polynomial of the class `S(N)`: it is univalent in the unit disk. -/
def InS (N : ℕ) (a : ℕ → ℝ) : Prop :=
  Set.InjOn (poly N a) (Metric.ball (0 : ℂ) 1)

/-- The Koebe radius of `S(N)`: the supremum of the radii of disks centred at `0` that lie in
the image of the unit disk under every polynomial in `S(N)`. -/
noncomputable def koebeRadius (N : ℕ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∀ a : ℕ → ℝ, InS N a →
    Metric.ball (0 : ℂ) r ⊆ poly N a '' Metric.ball (0 : ℂ) 1}

/-- Conjecture (1.3): the Koebe radius of `S(N)` is `(1/4) sec²(π/(N+2))`. -/
theorem main : ∀ N : ℕ, 2 ≤ N →
    koebeRadius N = 1 / 4 * (1 / Real.cos (Real.pi / (N + 2)) ^ 2) := by
  sorry

end OMA.S_arxiv_2206_01697
