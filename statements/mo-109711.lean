import Mathlib

/-!
# H-spaces without rational homology

Source: https://mathoverflow.net/questions/109711 (Alexander Lytchak, 2012-10-15; CC BY-SA).
Credit: @Toolbloxindex

Does there exist a simply connected, non-contractible manifold $M$, which is an $H$-space,
and whose rational homology groups vanish in positive degrees?

Conventions: A manifold is a Hausdorff, second-countable topological space in `Type`
with a Mathlib `ChartedSpace` atlas modeled on `EuclideanSpace ℝ (Fin d)` for some
`d : ℕ`, using charts without boundary. Simple connectivity and contractibility
use `SimplyConnectedSpace` and `ContractibleSpace`. An H-space has a continuous
multiplication on the product topology and a point that is a left and right unit
up to ordinary homotopy. Either homotopy may move that point. Rational homology
is unreduced singular homology in `ModuleCat ℚ` with coefficients in the regular
module `ℚ`. Vanishing means `IsZero` in each natural-number degree greater than zero.

Not stated here: The author's motivating loop-space homotopy type and the discussion
of results under finite generation of homology.
-/

namespace OMA.S_mo_109711

open AlgebraicTopology CategoryTheory.Limits

/-- A point is a homotopy unit when multiplication on either side by it is homotopic to
the identity through ordinary homotopies. -/
def HasHomotopyUnit {M : Type} [TopologicalSpace M] (e : M) (mul : C(M × M, M)) : Prop :=
  (mul.comp ((ContinuousMap.const M e).prodMk (ContinuousMap.id M))).Homotopic
      (ContinuousMap.id M) ∧
    (mul.comp ((ContinuousMap.id M).prodMk (ContinuousMap.const M e))).Homotopic
      (ContinuousMap.id M)

theorem main :
    ∃ (M : Type) (_ : TopologicalSpace M),
      (∃ d : ℕ, Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) M)) ∧
        T2Space M ∧ SecondCountableTopology M ∧
        SimplyConnectedSpace M ∧ (¬ ContractibleSpace M) ∧
        (∃ (e : M) (mul : C(M × M, M)), HasHomotopyUnit e mul) ∧
        (∀ n : ℕ, (0 < n → IsZero
          (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
            (ModuleCat.of ℚ ℚ)).obj (TopCat.of M)))) := by
  sorry

end OMA.S_mo_109711
