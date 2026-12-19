import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Total curvature and the rank of a knot group

MathOverflow question 247767
https://mathoverflow.net/questions/247767
Credit: @deepqntm
-/

namespace OMA.S_mo_247767

open scoped BigOperators ENNReal

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Milnor's total curvature is the supremum of the total turning angles of
inscribed polygons, with vertices in the cyclic order of the knot. -/
private noncomputable def totalCurvature (γ : ℝ → E) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (t : Fin k → ℝ) (_ : 3 ≤ k) (_ : StrictMono t)
      (_ : ∀ i, t i ∈ Set.Ico (0 : ℝ) 1),
    ENNReal.ofReal (∑ i : Fin k,
      InnerProductGeometry.angle
        (γ (t i) - γ (t ((finRotate k).symm i)))
        (γ (t (finRotate k i)) - γ (t i)))

/-- Does `2π` times the minimum size of a generating set for the knot group
bound the total curvature from below? One period parameterizes the embedded
circle, and the knot group is based at a point of its complement. -/
theorem main :
    ∀ (γ : ℝ → E), Continuous γ → Function.Periodic γ 1 →
      Set.InjOn γ (Set.Ico 0 1) →
      let X := (Set.range γ)ᶜ
      ∀ p : X, ∀ S : Finset (FundamentalGroup X p),
        Subgroup.closure (S : Set (FundamentalGroup X p)) = ⊤ →
        (∀ T : Finset (FundamentalGroup X p),
          Subgroup.closure (T : Set (FundamentalGroup X p)) = ⊤ →
            S.card ≤ T.card) →
        ENNReal.ofReal (2 * Real.pi * (S.card : ℝ)) ≤ totalCurvature γ := by
  sorry

end OMA.S_mo_247767
