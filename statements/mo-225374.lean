import Mathlib.Topology.Convenient.ContinuousMapGeneratedBy
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.ContinuousMap.T0Sierpinski
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Separation.Connected

open Topology Set

namespace OMA.S_mo_225374

variable {ι : Type*} (G : ι → Type) [∀ i, TopologicalSpace (G i)]

abbrev Fiber {X Y B : TopCat.{0}} (p : C(X, B)) (q : C(Y, B)) :=
  {z : X × Y // p z.1 = q z.2}

def fiberMap {X Y Z B : TopCat.{0}} {p : C(X, B)} {q : C(Y, B)} {r : C(Z, B)}
    {k : Z → Y} (hk : ∀ x, q (k x) = r x) (x : Fiber p r) : Fiber p q :=
  ⟨(x.1.1, k x.1.2), x.2.trans (hk _).symm⟩

/-- The exponential universal property in the slice, with continuity on pullbacks
expressed by testing against a family of spaces. -/
structure SliceExponentialFor (P : TopCat.{0} → Prop) {B X Y : TopCat.{0}} (p : C(X, B)) (q : C(Y, B)) where
  space : TopCat.{0}
  generated : P space
  projection : C(space, B)
  evaluate : Fiber p projection → Y
  continuous_evaluate : ContinuousGeneratedBy G evaluate
  over_evaluate : ∀ x : Fiber p projection, q (evaluate x) = p x.1.1
  curry : ∀ (Z : TopCat.{0}), P Z → ∀ (r : C(Z, B))
      (h : Fiber p r → Y), ContinuousGeneratedBy G h →
      (∀ x : Fiber p r, q (h x) = p x.1.1) →
      ∃! k : C(Z, space), ∃ hk : ∀ z, projection (k z) = r z,
        ∀ x : Fiber p r, evaluate (fiberMap hk x) = h x

abbrev SliceExponential {B X Y : TopCat.{0}} (p : C(X, B)) (q : C(Y, B)) :=
  SliceExponentialFor G (fun A => IsGeneratedBy G A) p q

def SliceClosed (B : TopCat.{0}) : Prop :=
  ∀ X Y : TopCat.{0}, IsGeneratedBy G X → IsGeneratedBy G Y →
    ∀ (p : C(X, B)) (q : C(Y, B)), Nonempty (SliceExponential G p q)

def LocallyCartesianClosed : Prop :=
  ∀ B : TopCat.{0}, IsGeneratedBy G B → SliceClosed G B

abbrev Point : TopCat.{0} := TopCat.of PUnit

def CountableGenerator (A : {A : TopCat.{0} // Countable A}) : Type := A.1

instance (A : {A : TopCat.{0} // Countable A}) : TopologicalSpace (CountableGenerator A) :=
  A.1.str

def CompactHausdorffGenerator
    (A : {A : TopCat.{0} // CompactSpace A ∧ T2Space A}) : Type := A.1

instance (A : {A : TopCat.{0} // CompactSpace A ∧ T2Space A}) :
    TopologicalSpace (CompactHausdorffGenerator A) := A.1.str

abbrev SequenceGenerator (_ : PUnit) := OnePoint ℕ
abbrev SimplexGenerator (n : ℕ) := ↥(stdSimplex ℝ (Fin (n+1)))

/-- The replete full subcategory determined by a class of spaces. Passing to it
preserves the category up to equivalence. -/
def HomeomorphicClosure (K : TopCat.{0} → Prop) (A : TopCat.{0}) : Prop :=
  ∃ X, K X ∧ Nonempty (X ≃ₜ A)

/-- The limit in a full subcategory of a diagram with ambient limit `A`,
presented by its universal comparison to `A`. -/
structure FullLimit (K : TopCat.{0} → Prop) (A : TopCat.{0}) where
  space : TopCat.{0}
  member : K space
  comparison : C(space, A)
  lift : ∀ T : TopCat.{0}, K T → ∀ f : C(T, A),
    ∃! g : C(T, space), comparison.comp g = f

/-- A slice exponential specified by evaluation on a categorical pullback.
The last equation states commutativity with evaluation after the induced
pullback map, using the comparisons to describe that map. -/
structure FullSliceExponential (K : TopCat.{0} → Prop)
    {B X Y : TopCat.{0}} (p : C(X, B)) (q : C(Y, B)) where
  space : TopCat.{0}
  member : K space
  projection : C(space, B)
  pullback : FullLimit K (TopCat.of (Fiber p projection))
  evaluate : C(pullback.space, Y)
  over_evaluate : ∀ a, q (evaluate a) = p (pullback.comparison a).1.1
  curry : ∀ (Z : TopCat.{0}), K Z → ∀ (r : C(Z, B))
      (R : FullLimit K (TopCat.of (Fiber p r))) (h : C(R.space, Y)),
    (∀ a, q (h a) = p (R.comparison a).1.1) →
    ∃! k : C(Z, space), ∃ hk : ∀ z, projection (k z) = r z,
      ∀ a b, pullback.comparison b = fiberMap hk (R.comparison a) → evaluate b = h a

def MemberGenerator {K : TopCat.{0} → Prop} (A : {A : TopCat.{0} // K A}) : Type := A.1

instance {K : TopCat.{0} → Prop} (A : {A : TopCat.{0} // K A}) :
    TopologicalSpace (MemberGenerator A) := A.1.str

abbrev DiscreteTwo : TopCat.{0} := @TopCat.of Bool ⊥
abbrev IndiscreteTwo : TopCat.{0} := @TopCat.of Bool ⊤

/-- The product, pullback, and slice exponential properties of a full
subcategory of `Top`. Each limit has its own universal property in the
subcategory. -/
def FullLocallyCartesianClosed (K : TopCat.{0} → Prop) : Prop :=
  let P := HomeomorphicClosure K
  (∀ X Y : TopCat.{0}, P X → P Y → Nonempty (FullLimit P (TopCat.of (X × Y)))) ∧
  (∀ B X Y : TopCat.{0}, P B → P X → P Y → ∀ (p : C(X, B)) (q : C(Y, B)),
    Nonempty (FullLimit P (TopCat.of (Fiber p q)))) ∧
  (∀ B X Y : TopCat.{0}, P B → P X → P Y → ∀ (p : C(X, B)) (q : C(Y, B)),
    Nonempty (FullSliceExponential P p q))

/-- For the full category of generated spaces as in
https://mathoverflow.net/questions/225374, local cartesian closedness holds
exactly when the generators are discrete. In particular, the categories
generated by compact Hausdorff spaces, the convergent sequence, and standard
simplices all fail local cartesian closedness. Spaces of countable tightness
fail even cartesian closedness, expressed as failure of a cartesian closed
slice over a point. A full subcategory of `Top` containing both two-point
topologies also fails local cartesian closedness. -/
theorem main :
    (∀ {ι : Type*} (G : ι → Type) [∀ i, TopologicalSpace (G i)],
      LocallyCartesianClosed G ↔ ∀ i, DiscreteTopology (G i)) ∧
    (¬ LocallyCartesianClosed CompactHausdorffGenerator) ∧
    (¬ LocallyCartesianClosed SequenceGenerator) ∧
    (¬ LocallyCartesianClosed SimplexGenerator) ∧
    (¬ SliceClosed CountableGenerator Point) ∧
    (∀ K : TopCat.{0} → Prop, K DiscreteTwo → K IndiscreteTwo →
      ¬ FullLocallyCartesianClosed K) := by
  sorry

end OMA.S_mo_225374
