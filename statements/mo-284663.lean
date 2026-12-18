import Mathlib

/-!
# Source and range graph intersection numbers of smooth groupoids

Source: https://mathoverflow.net/questions/284663

The question asks for a nontrivial smooth groupoid with compact connected arrow manifold `G`
whose source and range graphs in `G × G` have nonzero intersection number. It also asks
whether the number can be recovered for abstract groupoids. We exhibit the pair groupoid of the
two-sphere, with intersection number 2. The pair groupoid of the circle has intersection number
0. They are isomorphic as abstract groupoids, so no isomorphism invariant of the underlying
abstract groupoid alone can recover the number.

An arrow `(x, y)` goes from `y` to `x`. Its inverse is `(y, x)`, the unit at `x` is
`(x, x)`, and `(x, y)` composed with `(y, z)` is `(x, z)`. The source and range projections
are smooth submersions in the product charts. The two graphs use the diagonal inclusion of units
into arrows, so the graphs have the same dimension as the arrow manifold.

For this pair groupoid we give a certificate for the usual signed intersection number. For a
smooth `f` homotopic to the identity, deform the range map into `(x, y) ↦ (x, f x)` in the arrow
manifold, keeping the source map `(x, y) ↦ (y, y)` fixed. The two graphs then meet precisely at
`x = y = f x`. In product coordinates, the graph intersection sign is the sign of the
determinant of the range differential minus the source differential. Its block rows are
`(Id, -Id)` and `(Df, -Id)`, giving determinant `det (Df - Id)`. The same chart at `x` in
each factor makes this determinant independent of the orientation of that chart. Nonzero
determinants certify transversality. The homotopy preserves the graph homology class, so the
signed count of the intersections computes the original number.

Every bijection on the objects of a pair groupoid induces an isomorphism on arrows by applying
the bijection in both coordinates. Thus a function on abstract pair groupoids pulls back to a
function of the object type invariant under equivalences of types.
-/

namespace OMA.S_mo_284663

open scoped Manifold ContDiff

abbrev SphereTwo := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

def CompactConnectedPair (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Prop :=
  IsManifold (𝓡 n) ∞ M ∧ CompactSpace (M × M) ∧ ConnectedSpace (M × M) ∧
  (∃ x y : M, x ≠ y) ∧
  ContMDiff ((𝓡 n).prod (𝓡 n)) (𝓡 n) ∞ (Prod.snd : M × M → M) ∧
  ContMDiff ((𝓡 n).prod (𝓡 n)) (𝓡 n) ∞ (Prod.fst : M × M → M) ∧
  ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (fun x : M => (x, x)) ∧
  ContMDiff ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞ (Prod.swap : M × M → M × M) ∧
  ContMDiff ((𝓡 n).prod ((𝓡 n).prod (𝓡 n))) ((𝓡 n).prod (𝓡 n)) ∞
    (fun p : M × M × M => (p.1, p.2.2))

noncomputable def localDet {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (f : M → M) (x : M) : ℝ :=
  LinearMap.det ((mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap - LinearMap.id)

open Classical in
def PairGraphIntersection (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (q : ℤ) : Prop :=
  ∃ (f : C(M, M)) (points : Finset M),
    ContMDiff (𝓡 n) (𝓡 n) ∞ f ∧
    (ContinuousMap.id M).Homotopic f ∧
    (∀ x, x ∈ points ↔ f x = x) ∧
    (∀ x ∈ points, localDet (n := n) f x ≠ 0) ∧
    (∑ x ∈ points, if 0 < localDet (n := n) f x then (1 : ℤ) else -1) = q

theorem main :
    CompactConnectedPair 2 SphereTwo ∧ PairGraphIntersection 2 SphereTwo 2 ∧
    CompactConnectedPair 1 Circle ∧ PairGraphIntersection 1 Circle 0 ∧
    ¬ ∃ Q : Type → ℤ,
      (∀ A B : Type, Nonempty (A ≃ B) → Q A = Q B) ∧ Q SphereTwo = 2 ∧ Q Circle = 0 := by
  sorry

end OMA.S_mo_284663
