import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
Source: https://mathoverflow.net/questions/479897
Credit: @Kay0k1

Boundary collapse for cylinders with controlled boundary shortcuts.
Use the approximation-map formulation of GH convergence to an interval:
only distortion, not density of the image, is needed. On each boundary
component mark three points at equal arclength intervals. Assume their
ambient distances lie between L/(3K) and L/3, with K fixed and below 2.
This includes flat product cylinders (K = 1). A quantitative obstruction
to mapping the triple to a line bounds total perimeter by 18 K e/(2-K)
for distortion e. No smoothness or continuity of the maps is needed.
This does not derive shortcut control from the curvature assumptions.
-/

namespace OMA.S_mo_479897

def Thirds {X : Type} [MetricSpace X] (K L : ℝ) : Prop :=
  0 ≤ L ∧ ∃ a b c : X,
    (L ≤ 3*K*dist a b ∧ 3*dist a b ≤ L) ∧
    (L ≤ 3*K*dist b c ∧ 3*dist b c ≤ L) ∧
    (L ≤ 3*K*dist a c ∧ 3*dist a c ≤ L)

open Filter Topology

theorem main :
    ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)] (f : ∀ i, X i → ℝ)
      (K : ℝ) (e L R : ℕ → ℝ), 1 ≤ K → K < 2 →
      (∀ i (x y : X i), abs (dist x y - |f i x - f i y|) ≤ e i) →
      (∀ i, Thirds (X := X i) K (L i)) →
      (∀ i, Thirds (X := X i) K (R i)) →
      Tendsto e atTop (𝓝 0) →
      (∀ i, (2-K)*(L i + R i) ≤ 18*K*e i) ∧
      Tendsto (fun i => L i + R i) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_479897
