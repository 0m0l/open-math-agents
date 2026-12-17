import Mathlib

/-!
# A finite flat counterexample for the lowest tangent rank

Source: https://mathoverflow.net/questions/368831

The same map between smooth affine three-spaces gives the affine example and
the proper example on complex points. Its minimum tangent rank is one, and
the image of the locus attaining that rank is the origin, of dimension zero.

Flatness is expressed through the map of affine coordinate rings. For the
complex manifold question this is also the standard algebraic criterion:
analytification preserves flatness for morphisms of finite-type complex
schemes. Indeed, the algebraic and analytic local maps induce the same maps
on the completed local rings, and flatness of Noetherian local maps is
equivalent to flatness on their completions. Properness and the tangent-rank
claims are stated directly on the complex manifolds.
-/

namespace OMA.S_mo_368831

open MvPolynomial

abbrev Coordinates := MvPolynomial (Fin 3) ℂ
abbrev Space := ℂ × ℂ × ℂ

noncomputable def pullback : Coordinates →ₐ[ℂ] Coordinates :=
  aeval ![X 0, X 1 ^ 2, X 2 ^ 2 + X 0 * X 1]

noncomputable def counterexample (p : Space) : Space :=
  (p.1, p.2.1 ^ 2, p.2.2 ^ 2 + p.1 * p.2.1)

noncomputable def tangentRank (p : Space) : ℕ :=
  Module.finrank ℂ (LinearMap.range (fderiv ℂ counterexample p).toLinearMap)

/-- The polynomial map and its analytification give both counterexamples. -/
theorem main :
    (letI : Module Coordinates Coordinates :=
        @Algebra.toModule Coordinates Coordinates _ _ pullback.toRingHom.toAlgebra
     Module.Free Coordinates Coordinates ∧ Module.Finite Coordinates Coordinates) ∧
    (∀ (p : Space) (g : Coordinates),
      eval ![p.1, p.2.1, p.2.2] (pullback g) =
        eval ![(counterexample p).1, (counterexample p).2.1, (counterexample p).2.2] g) ∧
    AnalyticOnNhd ℂ counterexample Set.univ ∧
    IsProperMap counterexample ∧
    (∀ p, 1 ≤ tangentRank p) ∧
    {p | tangentRank p = 1} = {0} ∧
    counterexample '' {p | tangentRank p = 1} = {0} := by sorry

end OMA.S_mo_368831
