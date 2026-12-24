import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Holmgren's theorem on the boundary

Source: https://mathoverflow.net/questions/424326

For each positive spatial dimension, a bounded Lipschitz domain is a nonempty bounded
connected open set whose boundary is locally a Lipschitz graph in linear coordinates.
The observing set is a nonempty relatively open $C^2$ hypersurface patch of that boundary.
On this patch the outward normal need only have positive length, since its normalization
does not affect the vanishing of the normal derivative. The normal derivative is read
from inside the domain along the normal line.

The solution is continuous on the closed cylinder, is $C^{2,1}$ in space and time
in the interior, and satisfies the heat equation there. If both boundary values vanish
on the closed observation interval, the question asks whether the solution vanishes
throughout the spatial domain for the full closed time interval.
-/

namespace OMA.S_mo_424326

open Set

/-- Cartesian coordinates for ℝⁿ⁺¹ with the last coordinate separated. -/
abbrev Space (n : ℕ) := (Fin n → ℝ) × ℝ

/-- A chart in which the domain lies below a boundary graph. -/
def BoundaryGraph {n : ℕ} (Ω : Set (Space n)) (p : Space n)
    (e : Space n ≃L[ℝ] Space n) (U : Set (Space n)) (V : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) : Prop :=
  IsOpen U ∧ p ∈ U ∧ IsOpen V ∧
    (∀ q ∈ U, (e q).1 ∈ V) ∧ (e p).2 = f (e p).1 ∧
    ∀ q ∈ U, q ∈ Ω ↔ (e q).2 < f (e q).1

/-- The local graph definition of a bounded Lipschitz domain. -/
def IsBoundedLipschitzDomain {n : ℕ} (Ω : Set (Space n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ p ∈ frontier Ω, ∃ (e : Space n ≃L[ℝ] Space n) (U : Set (Space n))
      (V : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) (L : NNReal),
      BoundaryGraph Ω p e U V f ∧ LipschitzOnWith L f V

/-- The Euclidean dot product in the Cartesian coordinates of the statement. -/
noncomputable def dot {n : ℕ} (x y : Space n) : ℝ :=
  (∑ i, x.1 i * y.1 i) + x.2 * y.2

/-- The smooth boundary patch and a field of outward normals along it. -/
def IsC2BoundaryPatch {n : ℕ} (Ω γ : Set (Space n)) (ν : Space n → Space n) : Prop :=
  γ.Nonempty ∧ (∃ W, IsOpen W ∧ γ = frontier Ω ∩ W) ∧
    ∀ p ∈ γ, ∃ e U V f,
      BoundaryGraph Ω p e U V f ∧ ContDiffOn ℝ 2 f V ∧
      (∀ v, dot (ν p) (e.symm (v, fderiv ℝ f (e p).1 v)) = 0) ∧
      0 < dot (ν p) (e.symm (0, 1))

/-- The sum of the pure second derivatives in the standard spatial directions. -/
noncomputable def laplacian {n : ℕ} (u : Space n → ℝ → ℝ) (x : Space n) (t : ℝ) : ℝ :=
  (∑ i : Fin n, iteratedDeriv 2 (fun r : ℝ => u (x.1 + r • Pi.single i 1, x.2) t) 0) +
    iteratedDeriv 2 (fun r : ℝ => u (x.1, x.2 + r) t) 0

/-- The derivative of a spatial slice with respect to its spatial variables. -/
noncomputable def spatialDerivative {n : ℕ} (u : Space n → ℝ → ℝ) (x : Space n) (t : ℝ) :
    Space n →L[ℝ] ℝ :=
  fderiv ℝ (fun y => u y t) x

/-- Classical heat equation with continuity up to the closed cylinder. -/
def IsClassicalHeatSolution {n : ℕ} (Ω : Set (Space n)) (T : ℝ) (u : Space n → ℝ → ℝ) :
    Prop :=
  ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Icc 0 T) ∧
    ContDiffOn ℝ 1 (Function.uncurry u) (Ω ×ˢ Ioo 0 T) ∧
    ContinuousOn (fun z : Space n × ℝ =>
      fderiv ℝ (fun y => spatialDerivative u y z.2) z.1) (Ω ×ˢ Ioo 0 T) ∧
    ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ (fun y => spatialDerivative u y t) x ∧
      deriv (u x) t = laplacian u x t

theorem main :
    ∀ (n : ℕ) (Ω γ : Set (Space n)) (ν : Space n → Space n) (T T₀ T₁ : ℝ)
      (u : Space n → ℝ → ℝ),
      IsBoundedLipschitzDomain Ω → IsC2BoundaryPatch Ω γ ν →
      0 ≤ T₀ → T₀ < T₁ → T₁ ≤ T → IsClassicalHeatSolution Ω T u →
      (∀ x ∈ γ, ∀ t ∈ Icc T₀ T₁,
        u x t = 0 ∧ HasDerivWithinAt (fun r : ℝ => u (x - r • ν x) t) 0 (Ici 0) 0) →
      ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, u x t = 0 := by sorry

end OMA.S_mo_424326
