import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Connected.Clopen
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Regular metric tangents do not force smoothability

Source: Zerox, https://mathoverflow.net/questions/417682 (CC BY-SA).
Credit: @NotAnonymous33

Use Kervaire's closed triangulated 10-manifold admitting no differentiable
structure (M. A. Kervaire, Comment. Math. Helv. 34 (1960), 257–270).
We explicitly isolate this classical topological input. The implication
below proves the negative answer, including the stronger path condition.

Here is precisely how to take the input. Realize a finite combinatorial
triangulation using the standard basis vectors in a real coordinate space
with its ambient norm metric. Near p, discard all simplices not containing
p. The remaining finitely many simplices agree near p with the translates
of their closed tangent cones. Their union, translated to the origin,
is C p. It is homeomorphic to real 10-space by the PL link condition
(subdivide at p). The open star of p is also such a neighborhood. This is
a compact, second-countable and locally path-connected metric space.

The elementary fan condition below holds because two sufficiently close
points p,q (with p fixed) lie in a common top-dimensional simplex. If
distinct, complete them to a nondegenerate triangle there. For w varying
along the open median from the midpoint of pq to the third vertex, the
two-segment routes p,w,q are disjoint except at p,q. Index by reals.

Everything is local at the positive-time germ in the tangent definitions.
The distance-ratio limit computes the question's limsup whenever it exists.
The rays are genuine constant-speed germs. The maximality test below even
allows *all* competitors tending to p in X with distance-ratio limits to
the rays. Limit zero is exactly the question's equivalence. Thus using
the cone itself as coordinates for these classes introduces no quotient
ambiguity. A finite chain of segments, parametrized by arc length and
extended past both endpoints, gives the required connecting path. At
each interior time both one-sided germs are straight, including at a
corner. The constant path suffices for equal endpoints.
-/

namespace OMA.S_mo_417682

open Set Filter Topology
open scoped ContDiff Manifold
noncomputable section

abbrev Amb (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

def ray (p v : Amb d) (t : ℝ) := p + t • v

def ratio (g h : ℝ → Amb d) (a : ℝ) : Prop :=
  Tendsto (fun t => dist (g t) (h t) / t) (𝓝[>] (0:ℝ)) (𝓝 a)

def regularAt (X : Set (Amb d)) (p : Amb d) (C : Set (Amb d)) : Prop :=
  0 ∈ C ∧
  (∀ v ∈ C, (∀ᶠ t in 𝓝[>] (0:ℝ), ray p v t ∈ X) ∧
    (∀ s t : ℝ, dist (ray p v s) (ray p v t) = |s-t| * ‖v‖) ∧
    ∀ a : ℝ, 0 ≤ a → a • v ∈ C ∧ ∀ t, ray p (a • v) t = ray p v (a*t)) ∧
  (∀ v ∈ C, ∀ w ∈ C, ratio (ray p v) (ray p w) (dist v w)) ∧
  (∀ g : ℝ → Amb d, Tendsto g (𝓝[>] (0:ℝ)) (𝓝[X] p) →
    (∀ v ∈ C, ∃ a, ratio g (ray p v) a) →
    ∃! v, v ∈ C ∧ ratio g (ray p v) 0) ∧
  (∀ v, (∀ᶠ t in 𝓝[>] (0:ℝ), ray p v t ∈ X) → v ∈ C)

def route (p q w : Amb d) := segment ℝ p w ∪ segment ℝ w q

def fan (p q : Amb d) (X : Set (Amb d)) : Prop :=
  p = q ∨ ∃ w : ℝ → Amb d, (∀ i, route p q (w i) ⊆ X) ∧
    ∀ i j z, z ∈ route p q (w i) → z ∈ route p q (w j) → z ≠ p → z ≠ q → i = j

def polygon (X : Set (Amb d)) : Amb d → Amb d → Prop :=
  Relation.ReflTransGen (fun p q => segment ℝ p q ⊆ X)

def euclideanCharts (X : Set (Amb d)) (C : Amb d → Set (Amb d)) : Prop :=
  ∀ p ∈ X, Nonempty (C p ≃ₜ Amb 10) ∧
    ∃ U : Set X, IsOpen U ∧ (∃ h : p ∈ X, (⟨p,h⟩ : X) ∈ U) ∧ Nonempty (C p ≃ₜ U)

def polyhedral (X : Set (Amb d)) (C : Amb d → Set (Amb d)) : Prop :=
  ∀ p ∈ X, IsClosed (C p) ∧ (∀ v ∈ C p, ∀ a : ℝ, 0 ≤ a → a • v ∈ C p) ∧
    (∀ᶠ y in 𝓝 p, y ∈ X ↔ y-p ∈ C p) ∧ (∀ᶠ y in 𝓝[X] p, fan p y X)

def regularQuasi (X : Set (Amb d)) (C : Amb d → Set (Amb d)) : Prop :=
  euclideanCharts X C ∧ (∀ p ∈ X, regularAt X p (C p)) ∧
  (∀ p ∈ X, ∀ q ∈ X, polygon X p q) ∧
  ∀ S : Set (Amb d), S.Countable → ∀ T ⊆ X \ S, IsPreconnected T →
    ∀ p ∈ T, ∀ q ∈ T, polygon (X \ S) p q

def smoothable (X : Set (Amb d)) : Prop :=
  ∃ _ : ChartedSpace (Amb 10) X, IsManifold 𝓘(ℝ, Amb 10) ∞ X

theorem main :
    (∀ {n : ℕ} (X : Set (Amb n)) (C : Amb n → Set (Amb n)),
      IsConnected X → euclideanCharts X C → polyhedral X C → regularQuasi X C) ∧
    ((∃ (n : ℕ) (X : Set (Amb n)) (C : Amb n → Set (Amb n)),
       IsCompact X ∧ IsConnected X ∧ euclideanCharts X C ∧ polyhedral X C ∧ ¬smoothable X) →
     ∃ (n : ℕ) (X : Set (Amb n)) (C : Amb n → Set (Amb n)),
       IsCompact X ∧ IsConnected X ∧ regularQuasi X C ∧ ¬smoothable X) := by
  sorry

end
end OMA.S_mo_417682
