import Mathlib

/-!
# Equivariant proper modifications of complex affine space

Source: https://mathoverflow.net/questions/310039, asked by joe.bloggs.

Does every proper holomorphic modification of complex n-space to which the
coordinatewise rotation action lifts arise from a finite sequence of point
blowups over the origin, with each center fixed by the induced torus action?

Conventions:
* The opening sentences specify connected complex manifolds and compact,
  nowhere dense analytic exceptional sets on both sides. We use Hausdorff,
  second-countable complex manifolds, complex-analytic maps, and local
  holomorphic zero loci for analytic subsets. The dimension n is arbitrary,
  as in the opening sentence.
* The sentence giving the diagonal action identifies the torus with a product
  of unit circles. A lifted action is continuous and acts by holomorphic
  automorphisms, as in the discussion of its induced holomorphic vector fields.
* The last paragraph describes the initial blowup at the origin and subsequent
  blowups at fixed points in the exceptional locus. Thus the centers are
  single fixed points over the origin and the composite is the given map to
  complex n-space. The zero-step case allows a biholomorphism, as the opening
  definition permits empty exceptional sets.
* The last paragraph identifies the first exceptional divisor as projective
  (n − 1)-space. We use its usual incidence model for a point blowup. In
  coordinates centered at the point, the blowup records a line through the
  origin containing the base point. A nonzero vector represents the line,
  and its coordinate ratios give the affine blowup charts.

Not stated here: The last comment asks a follow-up about lifting vector fields
to a blowup along an invariant line. The theorem states the question in the
title and final paragraph.

Controls: For n = 3, checked the affine formulas for the second blowup at
b = 0, 1, 2. In the line blowup chart, (0,b,0) and (0,b,1) both map to
(0,b,0) on the first blowup. In the point blowup chart, those same tuples
all map to (0,0,0) on the first blowup. Their images in complex 3-space
are all the origin.

Sasha suggests the line center in comment 772545. Over the first blowup
it gives a multiple-point fiber at every point of the line. A finite
sequence of point blowups can have such fibers only over the images of
its finitely many centers. The lift to the first blowup is determined on
the dense complement of the fiber over the origin.
-/

namespace OMA.S_mo_310039

open scoped Manifold ContDiff

universe u v

abbrev Affine (n : ℕ) := Fin n → ℂ

structure ComplexManifold (n : ℕ) where
  carrier : Type u
  topology : TopologicalSpace carrier
  charts : @ChartedSpace (Affine n) _ carrier topology
  analytic : letI := topology; letI := charts; IsManifold 𝓘(ℂ, Affine n) ω carrier
  hausdorff : @T2Space carrier topology
  secondCountable : @SecondCountableTopology carrier topology
  connected : @ConnectedSpace carrier topology

instance {n : ℕ} : CoeSort (ComplexManifold.{u} n) (Type u) :=
  ⟨ComplexManifold.carrier⟩

instance {n : ℕ} (X : ComplexManifold n) : TopologicalSpace X := X.topology

instance {n : ℕ} (X : ComplexManifold n) : ChartedSpace (Affine n) X := X.charts

instance {n : ℕ} (X : ComplexManifold n) : IsManifold 𝓘(ℂ, Affine n) ω X := X.analytic

instance {n : ℕ} (X : ComplexManifold n) : T2Space X := X.hausdorff

instance {n : ℕ} (X : ComplexManifold n) : SecondCountableTopology X := X.secondCountable

instance {n : ℕ} (X : ComplexManifold n) : ConnectedSpace X := X.connected

def BiholomorphicOn {n : ℕ} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Affine n) X] [ChartedSpace (Affine n) Y]
    (f : X → Y) (U : Set X) (V : Set Y) : Prop :=
  ContMDiffOn 𝓘(ℂ, Affine n) 𝓘(ℂ, Affine n) ω f U ∧
    Set.BijOn f U V ∧
    ∃ g : Y → X, ContMDiffOn 𝓘(ℂ, Affine n) 𝓘(ℂ, Affine n) ω g V ∧
      Set.MapsTo g V U ∧ Set.RightInvOn g f V

def IsAnalyticSubset {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Affine n) X] (S : Set X) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ (m : ℕ) (g : Fin m → X → ℂ),
      (∀ i, ContMDiffOn 𝓘(ℂ, Affine n) 𝓘(ℂ, ℂ) ω (g i) U) ∧
      ∀ y ∈ U, y ∈ S ↔ ∀ i, g i y = 0

def IsProperModification {n : ℕ} {X : ComplexManifold n} (f : X → Affine n) : Prop :=
  IsProperMap f ∧ Function.Surjective f ∧
    ContMDiff 𝓘(ℂ, Affine n) 𝓘(ℂ, Affine n) ω f ∧
    ∃ (E : Set X) (S : Set (Affine n)),
      IsCompact E ∧ IsNowhereDense E ∧ IsAnalyticSubset (n := n) E ∧
      IsCompact S ∧ IsNowhereDense S ∧ IsAnalyticSubset (n := n) S ∧
      Set.MapsTo f E S ∧ BiholomorphicOn (n := n) f Eᶜ Sᶜ ∧
      ∀ y ∈ S, ∃ x₁ x₂ : X, f x₁ = y ∧ f x₂ = y ∧ x₁ ≠ x₂

abbrev Torus (n : ℕ) := Fin n → Circle

def IsLift {n : ℕ} {X : ComplexManifold n} (f : X → Affine n)
    (action : MulAction (Torus n) X) : Prop :=
  letI := action
  ContinuousSMul (Torus n) X ∧
    (∀ t : Torus n, ContMDiff 𝓘(ℂ, Affine n) 𝓘(ℂ, Affine n) ω (fun x : X ↦ t • x)) ∧
    ∀ (t : Torus n) (x : X) (i : Fin n), f (t • x) i = (t i : ℂ) * f x i

/-- In the chart for direction coordinate i, z i is the radial coordinate. -/
def blowupChartProjection {n : ℕ} (i : Fin n) (z : Affine n) : Affine n :=
  fun j ↦ if j = i then z i else z i * z j

/-- The local incidence charts together with the isomorphism off the center. -/
def IsPointBlowup {n : ℕ} {X Y : ComplexManifold n} (q : X → Y) (p : Y) : Prop :=
  let c := chartAt (Affine n) p
  ContMDiff 𝓘(ℂ, Affine n) 𝓘(ℂ, Affine n) ω q ∧
    BiholomorphicOn (n := n) q (q ⁻¹' {p}ᶜ) {p}ᶜ ∧
    ∃ direction : X → Affine n,
      (∀ x, q x ∈ c.source →
        direction x ≠ 0 ∧ ∃ a : ℂ, c (q x) - c p = a • direction x) ∧
      ∀ i : Fin n,
        let U : Set X := {x | q x ∈ c.source ∧ direction x i ≠ 0}
        let V : Set (Affine n) := {z | c p + blowupChartProjection i z ∈ c.target}
        IsOpen U ∧
          BiholomorphicOn (n := n)
            (fun x j ↦ if j = i then (c (q x) - c p) i else direction x j / direction x i)
            U V

inductive IsIteratedPointBlowup {n : ℕ} :
    (X : ComplexManifold.{u} n) → (X → Affine n) → Prop
  | base {X : ComplexManifold n} {f : X → Affine n}
      (iso : BiholomorphicOn (n := n) f Set.univ Set.univ) :
      IsIteratedPointBlowup X f
  | step {X Y : ComplexManifold n} {f : Y → Affine n}
      (previous : IsIteratedPointBlowup Y f) (q : X → Y) (p : Y)
      (overOrigin : f p = 0) (action : MulAction (Torus n) Y) (lift : IsLift f action)
      (fixed : ∀ t : Torus n, action.smul t p = p) (blowup : IsPointBlowup q p) :
      IsIteratedPointBlowup X (f ∘ q)

theorem main :
    ∀ {n : ℕ} (X : ComplexManifold.{u} n) (f : X → Affine n),
      IsProperModification f →
      (∃ action : MulAction (Torus n) X, IsLift f action) →
      IsIteratedPointBlowup X f := by
  sorry

end OMA.S_mo_310039
