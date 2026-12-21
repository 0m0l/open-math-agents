import Mathlib

/-!
# An elementary question in singularities: isolated singularities of `sum f_i(x) y_i + p(y)`
Source: https://mathoverflow.net/questions/60373

Setting of the question: `f_1, ..., f_n` are polynomials in `x_1, ..., x_n` over `C` such that
`C[x]/(f_1, ..., f_n)` is a finite dimensional (Artin) algebra whose only point is the origin.
On `C[x_1..x_n, y_1..y_n]` one forms `f~(x, y) = (sum_i f_i(x) y_i) + p(y)` for a polynomial `p`
in the `y` only.  The asker wants a `p`, with all terms of total degree at least `d`, such that
`f~` has only isolated singularities.  He believes the answer is yes for `d = 1` and wonders
whether there is some `d > 1` that works for every `f`.

What is formalized here is exactly the case `d = 1` that the asker singles out (terms of degree
at least 1, i.e. `p` has no constant term): for every such family `f` there is a `p`
with no constant term such that every critical point of `f~` (a point where all
`n + n` partial derivatives of `f~` vanish) is isolated among the critical points.
It does NOT address the case `d > 1`, which is the asker's real interest.
The variables `x_i` are `Sum.inl i` and the variables `y_i` are `Sum.inr i`.
-/

open MvPolynomial Topology

namespace OMA.S_mo_60373

/-- `f~(x, y) = sum_i f_i(x) * y_i + p(y)` as a polynomial in the variables
`x_i = Sum.inl i` and `y_i = Sum.inr i`. -/
noncomputable def ftilde {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ)
    (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ i, rename Sum.inl (f i) * X (Sum.inr i) + rename Sum.inr p

/-- The critical set of `f~`: points where all partial derivatives vanish. -/
def critSet {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ) :
    Set (Fin n ⊕ Fin n → ℂ) :=
  {z | ∀ k, eval z (pderiv k (ftilde f p)) = 0}

theorem main : ∀ (n : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ),
    Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range f)) →
    (∀ x : Fin n → ℂ, (∀ i, eval x (f i) = 0) → x = 0) →
    ∃ p : MvPolynomial (Fin n) ℂ, constantCoeff p = 0 ∧
      ∀ z ∈ critSet f p, ∃ U ∈ 𝓝 z, ∀ w ∈ U, w ∈ critSet f p → w = z := by
  sorry

end OMA.S_mo_60373
