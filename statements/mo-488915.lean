import Mathlib

/-!
# The nonprincipal locus has zero Riemannian volume

Source: https://mathoverflow.net/questions/488915
Asked by Mathguest.
Credit: @evnsnclr

For a proper isometric action of a Lie group on a complete Riemannian manifold,
the complement of the union of the principal orbits has zero Riemannian volume.

The opening sentence uses finite-dimensional smooth real Lie groups and complete
Riemannian manifolds. We use Hausdorff, second-countable manifolds without boundary,
with completeness and isometry taken for the intrinsic Riemannian distance.
Second countability of the manifold is also explicit in Jeffery Mensah's first
comment. Properness refers to the map sending (g, x) to (g • x, x).

The question identifies the principal locus as the open dense union of principal
orbits. We use the local convention of Duistermaat and Kolk, §2.8, cited in the
thread: a point is principal when its stabilizer conjugacy class is constant in
a neighborhood. This convention applies on every component of the manifold.

For the question's zero-volume conclusion we use Lebesgue nullity in every
smooth chart. The Riemannian volume density in each chart is smooth and strictly
positive, so this is exactly the Riemannian null-set condition.

Not stated here: special cases and characterizations conditional on a negative
answer, since the main question asks for universal nullity.

Controls: on integer grids with real coordinates from −2 through 2, compared
stabilizers with the expected nonprincipal loci. Plane reflection gave the five
points on its axis among 25 points. The circle action on ℂ² with weights 1 and 2
gave the 25 points on the weight-2 axis among 625 points, including 24 whose
orbits have the principal orbit dimension but a different stabilizer.
-/

namespace OMA.S_mo_488915

open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

def PrincipalLocus (G M : Type*) [Group G] [TopologicalSpace M] [MulAction G M] : Set M :=
  {x | ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∃ g : G,
    MulAction.stabilizer G y = (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom}

def RiemannianVolumeNull {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (s : Set M) : Prop :=
  ∀ x : M, volume ((chartAt (Model n) x) '' (s ∩ (chartAt (Model n) x).source)) = 0

theorem main : ∀ {d n : ℕ} (G M : Type*)
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (Model d) G] [LieGroup 𝓘(ℝ, Model d) ∞ G]
    [EMetricSpace M] [SecondCountableTopology M] [CompleteSpace M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Model n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Model n) ∞ (Model n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Model n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Model n) M]
    [MulAction G M] [ContMDiffSMul 𝓘(ℝ, Model d) 𝓘(ℝ, Model n) ∞ G M]
    (_ : IsProperMap (fun p : G × M ↦ (p.1 • p.2, p.2)))
    (_ : ∀ g : G, Isometry (fun x : M ↦ g • x)),
    RiemannianVolumeNull (n := n) (PrincipalLocus G M)ᶜ := by
  sorry

end OMA.S_mo_488915
