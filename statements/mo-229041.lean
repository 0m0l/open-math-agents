import Mathlib

/-!
# Equivalence of local and global geodesics in projective spaces

Source: https://mathoverflow.net/questions/229041
Asked by Giada Franz.
Credit: @evnsnclr

If a length metric on Euclidean space induces the Euclidean topology and every straight
line locally minimizes length, must the distance between any two points equal the length
of the straight segment joining them?

The opening sentence calls `d` a distance on `ℝ^n`. We use a real-valued metric, reading
its printed codomain `ℝ^n` as `ℝ`, as required by the equality with length in the question.
We use `EuclideanSpace ℝ (Fin n)` for `ℝ^n` and quantify over all natural dimensions.
The requirement that `d` induce the Euclidean topology is equality of topologies.
In the same sentence, length space means that distance is the infimum of the lengths of
continuous paths joining the endpoints. Paths use `[0,1]` by affine reparametrization of
`[a,b]`. Length is the supremum of partition sums, represented by `eVariationOn` in
`ENNReal` so it can also represent infinite length.

For the sentence defining a geodesic, each parameter has an open interval on which every
closed subinterval realizes its endpoint distance. The length-space hypothesis makes this
local length minimization, with competitors in the ambient space. The straight lines in
the definition of projective space are the affine maps through distinct points, and are
continuous for `d` by the topology hypothesis. The final equality uses the restriction
of the affine map through `x` and `y` to `[0,1]`, including the constant segment when
`x = y`, in accordance with the question's quantification over every pair of points.

Numerical controls compared partition sums with endpoint distances for the Euclidean and
sup metrics in dimensions 0, 1 and 2. Two full-segment partitions and one proper
subinterval partition matched for every tested pair, including a coincident pair in
dimension 2. In dimension 1, any continuous competitor visits the points of a segment
partition in order by the intermediate value theorem. Its length is therefore at least
the segment length. In dimension 0 the segment is constant.
-/

namespace OMA.S_mo_229041

/-- Distance is the infimum of the lengths of continuous paths. -/
def IsLengthSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, edist x y = ⨅ γ : Path x y, eVariationOn (fun t => γ t) Set.univ

/-- Around each parameter, each subinterval realizes the distance between its endpoints. -/
def LocallyMinimizing {X : Type*} [MetricSpace X] (γ : ℝ → X) : Prop :=
  ∀ t : ℝ, ∃ ε > 0, ∀ a b : ℝ, t - ε < a → a ≤ b → b < t + ε →
    eVariationOn γ (Set.Icc a b) = edist (γ a) (γ b)

theorem main : ∀ (n : ℕ) (d : MetricSpace (EuclideanSpace ℝ (Fin n)))
    (hTopology : d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin n))))
    (hLength : @IsLengthSpace (EuclideanSpace ℝ (Fin n)) d)
    (hLines : ∀ x y : EuclideanSpace ℝ (Fin n), x ≠ y →
      @LocallyMinimizing _ d (AffineMap.lineMap x y)),
    ∀ x y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (d.toDist.dist x y) =
        @eVariationOn ℝ _ _ (@PseudoMetricSpace.toPseudoEMetricSpace _ d.toPseudoMetricSpace)
          (AffineMap.lineMap x y) (Set.Icc 0 1) := by
  sorry

end OMA.S_mo_229041
