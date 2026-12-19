import Mathlib

/-!
# A cubic surface over a finite field has `1 (mod p)` rational points

Source: https://mathoverflow.net/questions/285854, comments on the question. The question asks
for bounds on the number of `𝔽_q`-points of a singular cubic surface. One comment says that
there is at least one `𝔽_q`-rational point by Chevalley-Warning; another says that the number
of `𝔽_q`-rational points is congruent to `1` modulo `q` by the Chevalley-Warning theorem.

Stated here: the congruence modulo the characteristic `p` of the finite field `K`, which is what
the Chevalley-Warning theorem gives. A cubic surface in `ℙ³` is given by a homogeneous cubic
form `F` in four variables (any singularities allowed, `F = 0` allowed as well); its
`K`-rational points are counted through their normalized representatives, the vectors
`x : Fin 4 → K` whose first nonzero coordinate equals `1`. The statement says that the number of
such zeros of `F` is `1` modulo `p`; in particular it is at least `1`.

Credit: @yhay81

Not stated here: the congruence modulo `q` itself (when `q` is a proper power of `p` this is the
stronger theorem of Ax), and the question's request for bounds finer than Lang-Weil.
-/

namespace OMA.S_mo_285854

/-- The number of `K`-rational points of the cubic surface `F = 0` in `ℙ³` is `1` modulo the
characteristic of `K`. -/
theorem main :
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (F : MvPolynomial (Fin 4) K),
      F.IsHomogeneous 3 →
        (Finset.univ.filter (fun x : Fin 4 → K =>
          MvPolynomial.eval x F = 0 ∧ ∃ i, x i = 1 ∧ ∀ j < i, x j = 0)).card % ringChar K = 1 := by
  sorry

end OMA.S_mo_285854
