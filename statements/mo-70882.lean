import Mathlib

/-!
# The annihilator of `y^2` in `k[z,y,x,w]/(zy, y^3, yx, z^2 w + x^2)`

Source: https://mathoverflow.net/questions/70882, the only answer: "For a particular example: the
semidihedral 2-group `G` of order 16. Its cohomology ring is
`k[z,y,x,w]/(zy, y^3, yx, z^2 w + x^2)`, and the associated prime `(z,y,x)` is the annihilator of
`y^2`."
Credit: @yhay81

The annihilator computation in the presented ring is stated here, over any field `k` (the
cohomology case is `k = 𝔽₂`): in `R = k[z, y, x, w]` (`MvPolynomial (Fin 4) k` with
`z, y, x, w = X 0, X 1, X 2, X 3`) and `I = (zy, y^3, yx, z^2 w + x^2)`, a polynomial `f`
satisfies `f y^2 ∈ I` if and only if `f ∈ (z, y, x)`. Equivalently, in `R ⧸ I` the annihilator
of the class of `y^2` is the image of the ideal `(z, y, x)`.

Not stated here: the identification of this ring with `H^*(SD_16; k)`, that `(z, y, x)` is an
associated (minimal) prime, and the question itself (an explicit element whose annihilator is a
given minimal prime of `H^{2*}(G; 𝔽_p)` for odd `p`).
-/

namespace OMA.S_mo_70882

open MvPolynomial

/-- The ideal of relations `(zy, y^3, yx, z^2 w + x^2)` in `k[z, y, x, w]`. -/
noncomputable def rel (k : Type) [Field k] : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span {X 0 * X 1, X 1 ^ 3, X 1 * X 2, X 0 ^ 2 * X 3 + X 2 ^ 2}

/-- `Ann(y^2) = (z, y, x)` modulo the relations. -/
theorem main : ∀ (k : Type) [Field k] (f : MvPolynomial (Fin 4) k),
    f * X 1 ^ 2 ∈ rel k ↔ f ∈ Ideal.span {X 0, X 1, X 2} := by
  sorry

end OMA.S_mo_70882
