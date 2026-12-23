import Mathlib

open CategoryTheory Limits

/-!
# For which categories $D$ is a $D^{\vartriangleleft\vartriangleright}$-shaped diagram in a stable $\infty$-category a limit iff it is a colimit?

Source: https://mathoverflow.net/questions/395435
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source recalls that pushouts and
  pullbacks agree in stable categories, that
  the same holds for higher-dimensional cubical
  diagrams (indexed by the power poset of a
  finite set), and less obviously for diagrams
  indexed by the slice category `𝒥_/V` of
  finite-dimensional inner product spaces, and
  asks for which other finite categories `D`
  (with initial and terminal objects) a
  `D^{◁▷}`-shaped diagram in a stable category
  is a limit iff it is a colimit, believing
  (unchecked) that the nerve must have the
  stable homotopy type of a sphere. The main
  statement below is the stated cubical case:
  for power-poset-shaped diagrams, being a
  limit cone is equivalent to being a colimit
  cone.
* Encoding (all genuine Mathlib notions):
  the indexing category is the genuine poset
  category on `Finset α`, diagrams are genuine
  functors, cones are genuine `Cone`s, and
  limit/colimit are the genuine `IsLimit`/
  `IsColimit` properties. Identifying `C` with
  a stable `∞`-category is documented here
  rather than carried by a propositional field;
  the slice-category case and the nerve/sphere
  belief are not encoded. Mathlib has limits
  and colimits in `1`-categories but no stable
  `∞`-categories (scratch-verified names below).
-/

namespace OMA.S_mo_395435

/-- Cubical data: a finite set's power poset
shape and a genuine diagram in `C`. -/
structure CubicalLimitColimitData (alpha : Type) [Fintype alpha]
    (C : Type) [Category C] where
  /-- The diagram `F : Finset α ⥤ C`. -/
  F : Finset alpha ⥤ C

/-- Cubical case: a cone is a limit iff it is
a colimit. -/
theorem main :
    ∀ {alpha : Type} [Fintype alpha] {C : Type} [Category C]
      (D : CubicalLimitColimitData alpha C) (c : Cone D.F),
      Nonempty (IsLimit c) ↔
        ∃ d : Cocone D.F, d.pt = c.pt ∧ Nonempty (IsColimit d) := by
  sorry

end OMA.S_mo_395435
