import Mathlib

/-!
# Complex manifolds with the same cohomology: the two intersection forms on `H²`

Source: https://mathoverflow.net/questions/256257, comment on the question (score 4).
Credit: @yhay81

The question asks for two non-homeomorphic smooth complex projective varieties with isomorphic
cohomology algebras over `ℂ` (compatible with the Hodge filtration). The comment answers with
`ℙ¹ × ℙ¹` and `ℙ²` blown up at a point: they are not homeomorphic because the cup product
pairing on `H²` is even on the first but not on the second, while the two pairings become
isomorphic after tensoring with `ℂ`.

In the standard bases of `H²(-, ℤ) ≅ ℤ²` the two pairings have the Gram matrices
`H = !![0, 1; 1, 0]` (`ℙ¹ × ℙ¹`, two rulings) and `I = !![1, 0; 0, -1]` (the blow-up: line class
and exceptional curve). This file states the lattice fact behind the comment:

* there is no integer matrix `P` with `Pᵀ H P = I` (`H` is even: every `Pᵀ H P` has even
  diagonal), so the two integral forms are not isomorphic;
* there is a complex matrix `P` with `det P ≠ 0` and `Pᵀ H P = I`, so they become isomorphic
  over `ℂ`.

Not stated here: the topology (cohomology rings, homeomorphism type, Hodge filtrations), the
computation of the two Gram matrices, and the question's second part.
-/

namespace OMA.S_mo_256257

theorem main :
    (¬ ∃ P : Matrix (Fin 2) (Fin 2) ℤ,
        P.transpose * !![0, 1; 1, 0] * P = !![1, 0; 0, -1]) ∧
      ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.det ≠ 0 ∧
        P.transpose * !![0, 1; 1, 0] * P = !![1, 0; 0, -1] := by
  sorry

end OMA.S_mo_256257
