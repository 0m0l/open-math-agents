import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# What is the functorial connection between metric polyhedron and homotopy class of topological space?

Source: https://mathoverflow.net/questions/508569

This states the universal assertion quoted from Gromov's introduction, with the homotopy
equivalence specified in §5.42. The model of each topological space is an infinite-dimensional
metric simplicial polyhedron. A triangulation is used to present the polyhedron. Its dimension
is unbounded, and its metric is obtained within each component by gluing the simplex metrics
along faces. No particular metric on the standard simplices is prescribed.

The assignment on maps preserves identities and composition, depends on their homotopy classes,
and takes values in distance-nonincreasing maps. The comparison homotopy equivalences identify
the induced maps with the original continuous maps up to homotopy.
-/

namespace OMA.S_mo_508569

open scoped BigOperators ContinuousMap

universe u v

/-- A finite chain in a simplicial complex, with consecutive points in a common simplex. -/
def SimplexChain {ι : Type v} (K : Geometry.SimplicialComplex ℝ (ι → ℝ))
    {n : ℕ} (p : Fin (n + 1) → K.space) (x y : K.space) : Prop :=
  p 0 = x ∧ p (Fin.last n) = y ∧
    ∀ i : Fin n, ∃ s ∈ K.faces,
      (p i.castSucc).val ∈ convexHull ℝ (s : Set (ι → ℝ)) ∧
      (p i.succ).val ∈ convexHull ℝ (s : Set (ι → ℝ))

/-- The carrier of a simplicial complex with simplices of unbounded dimension, metrized by
gluing compatible simplex metrics. On different components the metric can be arbitrary. -/
def IsInfiniteDimensionalMetricPolyhedron (P : Type v) [MetricSpace P] : Prop :=
  ∃ (ι : Type v) (K : Geometry.SimplicialComplex ℝ (ι → ℝ)) (e : K.space ≃ P),
    (∀ n : ℕ, ∃ s ∈ K.faces, n < s.card) ∧
    (∀ (s) (hs : s ∈ K.faces),
      Continuous (fun x : convexHull ℝ (s : Set (ι → ℝ)) ↦
        e ⟨x.val, Geometry.SimplicialComplex.convexHull_subset_space hs x.property⟩)) ∧
    ∀ x y : K.space, (∃ (n : ℕ) (p : Fin (n + 1) → K.space), SimplexChain K p x y) →
      ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (p : Fin (n + 1) → K.space), SimplexChain K p x y ∧
          (∑ i : Fin n, dist (e (p i.castSucc)) (e (p i.succ))) < dist (e x) (e y) + ε

/-- A metric polyhedron of infinite dimension, with its metric topology. -/
structure MetricPolyhedron where
  carrier : Type v
  metric : MetricSpace carrier
  polyhedral : @IsInfiniteDimensionalMetricPolyhedron carrier metric

instance : CoeSort MetricPolyhedron.{v} (Type v) := ⟨MetricPolyhedron.carrier⟩

instance (P : MetricPolyhedron.{v}) : MetricSpace P := P.metric

theorem main :
    ∃ (P : TopCat.{u} → MetricPolyhedron.{v}) (model : ∀ X : TopCat.{u}, X ≃ₕ P X)
      (map : ∀ X Y : TopCat.{u}, C(X, Y) → C(P X, P Y)),
      (∀ X : TopCat.{u}, map X X (ContinuousMap.id X) = ContinuousMap.id (P X)) ∧
      (∀ (X Y Z : TopCat.{u}) (f : C(X, Y)) (g : C(Y, Z)),
        map X Z (g.comp f) = (map Y Z g).comp (map X Y f)) ∧
      (∀ (X Y : TopCat.{u}) (f g : C(X, Y)), f.Homotopic g → map X Y f = map X Y g) ∧
      ∀ (X Y : TopCat.{u}) (f : C(X, Y)),
        LipschitzWith 1 (map X Y f) ∧
          ((map X Y f).comp (model X).toFun).Homotopic ((model Y).toFun.comp f) := by
  sorry

end OMA.S_mo_508569
