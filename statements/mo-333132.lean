import Mathlib

/-!
# Is there a flat proper morphism that is not finitely presented?

MathOverflow question by user141408.
Source: https://mathoverflow.net/questions/333132
Credit: @evnsnclr

Does there exist a flat proper morphism of schemes that fails to be of finite
presentation and whose fibers are geometrically connected, reduced, and of
Krull dimension one?

In the first sentence of the question, fibers are the scheme-theoretic fibers
over the residue fields of all points of the base. Mathlib's
`GeometricallyConnected` expresses geometric connectedness of every such
fiber. The original wording in the question history attaches the geometric
qualifier to connectedness. Reducedness and Krull dimension one are tested
on the residue-field fibers themselves.

The finite-presentation condition in the first sentence means local finite
presentation together with quasi-compactness and quasi-separatedness.
Properness already supplies the last two conditions.

Not stated here: the follow-up about a connected base and stable fibers of
constant arithmetic genus is a separate question.

The MathOverflow answer cites the example in Stacks Project, Tag 05LC.
https://mathoverflow.net/a/333162
https://stacks.math.columbia.edu/tag/05LC

As a check on the two fiber models in that example, enumeration of normalized
homogeneous coordinates over the prime fields of sizes 2, 3, 5, and 7
agreed with the counts p + 1 for the projective line and 2p + 1 for the
plane curve cut out by X₁X₂. The two coordinate lines met in one point
in each enumeration.
-/

namespace OMA.S_mo_333132

open AlgebraicGeometry CategoryTheory

universe u

theorem main :
    ∃ (X S : Scheme.{u}) (f : X ⟶ S),
      Flat f ∧ IsProper f ∧ GeometricallyConnected f ∧
        (∀ s : S, IsReduced (f.fiber s) ∧ topologicalKrullDim (f.fiber s) = 1) ∧
        ¬ (LocallyOfFinitePresentation f ∧ QuasiCompact f ∧ QuasiSeparated f) := by
  sorry

end OMA.S_mo_333132
