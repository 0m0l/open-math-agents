import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Efficient paths between lower-curvature metrics on a surface

Source: Roman, https://mathoverflow.net/questions/508409.
Formalization: accorneroluca, with Codex (gpt-6).

The question first asks for a length bound depending only on the marked Lipschitz
distance, for a fixed closed surface and curvature bound. This is that version.
The source also proposes seeking weaker bounds using area or diameter.

On a compact metric space the midpoint property is equivalent to being a length
space. We use the local (1+3)-point comparison characterization of an Alexandrov
lower curvature bound. The radius restriction keeps all model triangles inside
the comparison perimeter for positive curvature. See Alexander, Kapovitch and
Petrunin, *Alexandrov geometry*, chapter on definitions of lower curvature bounds.
-/

namespace OMA.S_mo_508409

open scoped unitInterval ENNReal NNReal

noncomputable section

/-- Angle opposite side c in the constant-curvature model triangle with legs a, b. -/
def modelAngle (k a b c : ℝ) : ℝ :=
  if 0 < k then
    let s := Real.sqrt k
    Real.arccos ((Real.cos (s*c) - Real.cos (s*a) * Real.cos (s*b)) /
      (Real.sin (s*a) * Real.sin (s*b)))
  else if k < 0 then
    let s := Real.sqrt (-k)
    Real.arccos ((Real.cosh (s*a) * Real.cosh (s*b) - Real.cosh (s*c)) /
      (Real.sinh (s*a) * Real.sinh (s*b)))
  else
    Real.arccos ((a^2 + b^2 - c^2) / (2*a*b))

def lowerComparison {S : Type} (m : MetricSpace S) (k : ℝ) : Prop :=
  let d := m.dist
  let angle := fun o x y => modelAngle k (d o x) (d o y) (d x y)
  ∀ p : S, ∃ r : ℝ, 0 < r ∧ (0 < k → 6*r*Real.sqrt k < 2*Real.pi) ∧
    ∀ o x y z : S, d p o < r → d p x < r → d p y < r → d p z < r →
      o ≠ x → o ≠ y → o ≠ z →
      angle o x y + angle o y z + angle o z x ≤ 2*Real.pi

/-- The topology and the points of the marked surface stay fixed. -/
structure SurfaceMetric (S : Type) [top : TopologicalSpace S] (k : ℝ) where
  metric : MetricSpace S
  compatible : metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = top
  midpoint : ∀ x y : S, ∃ z, metric.dist x z = metric.dist x y / 2 ∧
    metric.dist z y = metric.dist x y / 2
  curvature : lowerComparison metric k

def isotopicToId {S : Type} [TopologicalSpace S] (h : S ≃ₜ S) : Prop :=
  ∃ H : I → S ≃ₜ S, H 0 = Homeomorph.refl S ∧ H 1 = h ∧
    Continuous (fun p : I × S => H p.1 p.2) ∧
    Continuous (fun p : I × S => (H p.1).symm p.2)

/-- Infimal log bi-Lipschitz constant of homeomorphisms isotopic to the identity.
This pseudodistance on representatives computes the distance on marked classes. -/
def markedDist {S : Type} [TopologicalSpace S] {k : ℝ} (g h : SurfaceMetric S k) : ℝ≥0∞ :=
  ⨅ b : ℝ≥0, ⨅ (_ : ∃ f : S ≃ₜ S, isotopicToId f ∧ ∀ x y,
    h.metric.dist (f x) (f y) ≤ Real.exp (b : ℝ) * g.metric.dist x y ∧
    g.metric.dist x y ≤ Real.exp (b : ℝ) * h.metric.dist (f x) (f y)), (b : ℝ≥0∞)

/-- Continuity uses the marked distance, allowing any representatives of a path. -/
def continuousPath {S : Type} [TopologicalSpace S] {k : ℝ}
    (g : I → SurfaceMetric S k) : Prop :=
  ∀ s : I, ∀ ε : ℝ≥0, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t : I, dist s t < δ → markedDist (g s) (g t) < (ε : ℝ≥0∞)

/-- Bound the metric length by bounding the sum for every finite ordered partition. -/
def lengthAtMost {S : Type} [TopologicalSpace S] {k : ℝ}
    (g : I → SurfaceMetric S k) (B : ℝ≥0) : Prop :=
  ∀ (n : ℕ) (t : ℕ → I), Monotone t →
    ∑ i ∈ Finset.range n, markedDist (g (t i)) (g (t (i+1))) ≤ (B : ℝ≥0∞)

theorem main : ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (ℝ × ℝ) S] (k : ℝ),
    ∃ B : ℝ≥0 → ℝ≥0, ∀ g h : SurfaceMetric S k, markedDist g h < ⊤ →
      ∃ p : I → SurfaceMetric S k, p 0 = g ∧ p 1 = h ∧
        continuousPath p ∧ lengthAtMost p (B (markedDist g h).toNNReal) := by
  sorry

end

end OMA.S_mo_508409
