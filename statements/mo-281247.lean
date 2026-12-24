import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Local models for fibrations by families of retractions
Source: https://mathoverflow.net/questions/281247/what-is-the-local-structure-of-a-fibration
Credit: @Cameron-Lyons

Use Hurewicz fibrations. The question explicitly allows a restriction
to manifolds. We give a test on second countable metric bases with
locally continuous choices of paths stationary on the diagonal. This
includes manifolds, by choosing convex coordinate neighborhoods.

Over U the allowed objects are retracts over U of product projections.
Use all homeomorphisms over U as transitions. Concretely, transport
takes (e,b) to an element over b and does nothing if e is already over
b. Equivalently (e,b) ↦ (transport (e,b),b) is a retraction of
p⁻¹(U) × U onto the graph of p there. This description restricts to
open subsets. Values outside the displayed set are immaterial.
The exponential covering gives a fibration outside the global class.

The homotopy lifting property is written with a continuous family of
paths, equivalently a homotopy by exponential adjunction for the compact
interval. In fact the constructed lift never moves over a path that
is constant. No hypotheses on the fibers or parameter spaces are needed.
-/

namespace OMA.S_mo_281247

open Function Filter Set Metric Topology
open scoped Classical unitInterval

noncomputable section

universe u

variable {B E : Type u} [MetricSpace B] [TopologicalSpace E]

def localPaths (B : Type u) [MetricSpace B] : Prop :=
  ∀ b : B, ∃ U : Set B, b ∈ U ∧ IsOpen U ∧
    ∃ c : C((U × U) × I, B),
      (∀ x y : U, c ((x,y),0) = x.val ∧ c ((x,y),1) = y.val) ∧
      ∀ (x : U) (t : I), c ((x,x),t) = x.val

def model (p : E → B) (U : Set B) : Prop :=
  ∃ T : E × B → E, ContinuousOn T ((p ⁻¹' U) ×ˢ U) ∧
    (∀ e b, p e ∈ U → b ∈ U → p (T (e,b)) = b) ∧
    ∀ e, p e ∈ U → T (e,p e) = e

def localModel (p : E → B) : Prop :=
  ∀ b : B, ∃ U : Set B, b ∈ U ∧ IsOpen U ∧ model p U

def hurewicz (p : E → B) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (H : C(X, C(I, B))) (g : C(X, E)),
    (∀ x, p (g x) = H x 0) →
    ∃ F : C(X × I, E), (∀ x, F (x,0) = g x) ∧ ∀ x t, p (F (x,t)) = H x t

def regularLifts (p : E → B) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (H : C(X, C(I, B))) (g : C(X, E)),
    (∀ x, p (g x) = H x 0) →
    ∃ F : C(X × I, E), (∀ x, F (x,0) = g x) ∧ (∀ x t, p (F (x,t)) = H x t) ∧
      ∀ x, (∀ t, H x t = H x 0) → ∀ t, F (x,t) = g x

theorem main :
    (∀ (B E : Type u) [MetricSpace B] [SecondCountableTopology B] [TopologicalSpace E]
      (p : E → B), Continuous p →
      (localModel p → regularLifts p) ∧
      (localPaths B → (hurewicz p ↔ localModel p))) ∧
    (Continuous Circle.exp ∧ hurewicz Circle.exp ∧ ¬ model Circle.exp univ) := by
  sorry

end

end OMA.S_mo_281247
