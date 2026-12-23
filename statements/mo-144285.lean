import Mathlib

/-!
# Reflection of the quotient of model and generic-fiber zeta functions

Source: https://mathoverflow.net/questions/144285

The second question asks whether the unnormalized quotient `ζ_𝔛(s) / ζ_X(s)` is invariant
under `s ↦ dim(𝔛) - s` for proper regular models `𝔛` of smooth projective varieties `X`.
We state its specialization to the following family of models of arithmetic dimension three.

Let `X = ℙ²_ℚ`. For each rational prime `p`, let `𝔛` be the blow-up of `ℙ²_ℤ` at the
`𝔽_p`-point `[1:0:0]` in its fiber at `p`. The center and ambient scheme are regular, so the
blow-up is regular. It is proper over `ℤ` and has generic fiber `X`. The blow-up is an
isomorphism off the center and has exceptional fiber `ℙ²_𝔽_p` over the center, since the
center has codimension three in `ℙ²_ℤ`. Thus the special fiber at `p` is stratified by
`ℙ²_𝔽_p` minus one rational point and a new copy of `ℙ²_𝔽_p`. Their affine cell dimensions
are `[1, 2]` and `[0, 1, 2]`, respectively. The other fibers are those of `ℙ²_ℤ`.

An affine cell of dimension `j` over `𝔽_p` contributes `(1 - p^j T)⁻¹` at `T = p⁻ˢ`:
it has `p^(jr)` points over `𝔽_(p^r)`. The even étale cohomology of `ℙ²_ℚ` consists of the
Tate pieces of degrees `0`, `2`, and `4`, with Frobenius eigenvalues `1`, `p`, and `p²`.
With the usual reciprocal-determinant convention, the local generic-fiber zeta factor
therefore uses the list `[0, 1, 2]`. All factors away from `p` cancel in the quotient.

The definitions encode these exact local factors using the cell dimensions and the Tate
degrees divided by two. Reflection `s ↦ 3 - s` sends `T` to `1 / (p³ T)`. The statement
tests the quotient at positive rational `T` where both evaluations are defined. These
correspond to real `s` via `T = p⁻ˢ` and suffice to disprove meromorphic invariance.
-/

namespace OMA.S_mo_144285

def eulerDenominator (p : ℕ) (degrees : List ℕ) (t : ℚ) : ℚ :=
  (degrees.map (fun j => 1 - (p : ℚ) ^ j * t)).prod

def goodDenominator (p : ℕ) (t : ℚ) : ℚ :=
  eulerDenominator p [0, 1, 2] t

def modelDenominator (p : ℕ) (t : ℚ) : ℚ :=
  eulerDenominator p ([1, 2] ++ [0, 1, 2]) t

def zetaQuotient (p : ℕ) (t : ℚ) : ℚ :=
  goodDenominator p t / modelDenominator p t

def reflect (p : ℕ) (t : ℚ) : ℚ :=
  1 / ((p : ℚ) ^ 3 * t)

theorem main :
    ∀ (p : ℕ) (t : ℚ), p.Prime → 0 < t →
      modelDenominator p t ≠ 0 → modelDenominator p (reflect p t) ≠ 0 →
      zetaQuotient p t = zetaQuotient p (reflect p t) := by
  sorry

end OMA.S_mo_144285
