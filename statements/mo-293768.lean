import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.ULift
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# A degree-sixteen map from a genus-two complex curve

Source: https://mathoverflow.net/questions/293768/some-rational-functions-on-genus-two-curves
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

Smooth projective complex curves are represented by compact connected
Riemann surfaces. The target is the projective line, characterized up
to biholomorphism by genus zero. The author's clarification requires
the five index-three points to have the same image.
-/

namespace OMA.S_mo_293768

open AlgebraicTopology Manifold Set
open scoped ContDiff Manifold

universe u

noncomputable section

abbrev CModel := modelWithCornersSelf ℂ ℂ

abbrev rationalFirstHomology (X : Type u) [TopologicalSpace X] : ModuleCat.{u} ℚ :=
  ((singularHomologyFunctor (ModuleCat.{u} ℚ) 1).obj
    (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of X)

def ramificationIndex {X Y : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] (f : X → Y) (x : X) : ℕ∞ :=
  let c := chartAt ℂ x
  let d := chartAt ℂ (f x)
  analyticOrderAt (fun z => d (f (c.symm z)) - d (f x)) (c x)

def HasCardinality {X : Type u} (S : Set X) (n : ℕ) : Prop :=
  S.Finite ∧ S.ncard = n

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ConnectedSpace X] [SecondCountableTopology X]
      [ChartedSpace ℂ X] [IsManifold CModel ω X],
      Module.rank ℚ (rationalFirstHomology X) = 4 →
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
        (_ : ConnectedSpace Y) (_ : SecondCountableTopology Y)
        (_ : ChartedSpace ℂ Y) (_ : IsManifold CModel ω Y) (f : X → Y),
        Module.rank ℚ (rationalFirstHomology Y) = 0 ∧
        ContMDiff CModel CModel ω f ∧
        (∃ y : Y, HasCardinality {x : X | f x = y} 16 ∧
          ∀ x : X, f x = y → ramificationIndex f x = 1) ∧
        HasCardinality {x : X | ramificationIndex f x = 3} 5 ∧
        HasCardinality {x : X | ramificationIndex f x = 5} 6 ∧
        ∃ y : Y, ∀ x : X, ramificationIndex f x = 3 → f x = y := by
  sorry

end

end OMA.S_mo_293768
