import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Constructions

/-!
# Smooth sliceness of satellites with closed braid patterns

Michael Freedman, MathOverflow 295919
https://mathoverflow.net/questions/295919

The companion knot is the core of a zero-framed embedded solid torus.
A braid pattern projects regularly to the circle factor and lies in the
interior of the solid torus. A slice disk is smoothly embedded in the
unit four-ball and meets its boundary transversely along the satellite.

Eldridge's Theorem 1.2 gives an obstruction using Hom's epsilon invariant.
https://arxiv.org/abs/2606.10351

Formalized by Codex for Alienchisel.
-/

open scoped ContDiff
open Set Topology

namespace OMA.S_mo_295919

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev circle : Set (E 2) := Metric.sphere 0 1
abbrev disk : Set (E 2) := Metric.closedBall 0 1
abbrev sphere3 : Set (E 4) := Metric.sphere 0 1

def circleTangent (x : E 2) : Set (E 2) := {v | inner ℝ x v = 0}

/-- On a compact model domain, ambient smoothness and injective tangent derivatives,
together with injectivity, give a smooth embedding of the domain. -/
def SmoothEmbeddingOn {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (S : Set A) (tangent : A → Set A) (f : A → B) : Prop :=
  ContDiff ℝ ∞ f ∧ InjOn f S ∧ ∀ x ∈ S, InjOn (fderiv ℝ f x) (tangent x)

abbrev Strip := Set.Icc (0 : ℝ) 1 × Set.Icc (-1 : ℝ) 1

def mobiusGlue (x y : Strip) : Prop :=
  x.1.val = 0 ∧ y.1.val = 1 ∧ x.2.val = -y.2.val

abbrev MobiusBand := Quot mobiusGlue

/-- The longitude bounds a compact orientable surface in the complement of the core. -/
def LongitudeBounds (core longitude : Set (E 4)) : Prop :=
  ∃ (S : Set (E 4)) (atlas : ChartedSpace (EuclideanHalfSpace 2) S),
    IsCompact S ∧ S ⊆ sphere3 ∧ Disjoint S core ∧
      (¬ ∃ e : MobiusBand → S, IsEmbedding e) ∧
      Subtype.val '' {x : S | ((atlas.chartAt x) x).val 0 = 0} = longitude

def IsZeroFramedTube (T : E 2 × E 2 → E 4) : Prop :=
  SmoothEmbeddingOn (circle.prod disk) (fun x ↦ (circleTangent x.1).prod univ) T ∧
    MapsTo T (circle.prod disk) sphere3 ∧
    ∃ p ∈ circle, LongitudeBounds (T '' circle.prod {0}) (T '' circle.prod {p})

def IsBraidPattern (b : E 2 → E 2 × E 2) : Prop :=
  ContDiff ℝ ∞ b ∧ InjOn b circle ∧ MapsTo b circle (circle.prod (Metric.ball 0 1)) ∧
    ∀ x ∈ circle, ∀ v ∈ circleTangent x, v ≠ 0 →
      (fderiv ℝ (fun y ↦ (b y).1) x) v ≠ 0

def SmoothlySlice (K : Set (E 4)) : Prop :=
  K ⊆ sphere3 ∧ ∃ f : E 2 → E 4, SmoothEmbeddingOn disk (fun _ ↦ univ) f ∧
    MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) ∧ f '' circle = K ∧
    ∀ x ∈ circle, ∃ v : E 2, inner ℝ (f x) ((fderiv ℝ f x) v) ≠ 0

theorem main : ∃ T : E 2 × E 2 → E 4, IsZeroFramedTube T ∧
    ∀ b : E 2 → E 2 × E 2, IsBraidPattern b → ¬ SmoothlySlice ((T ∘ b) '' circle) := by
  sorry

end OMA.S_mo_295919
