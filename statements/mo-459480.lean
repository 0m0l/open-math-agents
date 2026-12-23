import Mathlib

/-!
# Extension of isotopies

Source: Tommaso Rossi, https://mathoverflow.net/questions/459480
Credit: @alan008

The question asks whether the neighborhood extension hypothesis of
Edwards and Kirby, Deformations of spaces of imbeddings, Corollary 1.2,
holds for normal crossing divisors. We use their topological notion of
isotopy (Section 2). Their properness condition concerns the boundary
of the ambient manifold and is automatic here.
-/

namespace OMA.S_mo_459480

open TopologicalSpace
open scoped Manifold ContDiff

/-- Only the support of the divisor matters. In holomorphic coordinates
centered at each of its points it is a union of coordinate hyperplanes.
The local branches need not belong to distinct global components. -/
def NormalCrossings (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] (C : Set M) : Prop :=
  IsClosed C ∧ ∀ x ∈ C,
    ∃ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (s : Set (Fin n)),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω M ∧
      x ∈ e.source ∧ e x = 0 ∧ s.Nonempty ∧
      ∀ y ∈ e.source, (y ∈ C ↔ ∃ i ∈ s, e y i = 0)

/-- Joint continuity, with a topological embedding at each time.
The initial embedding is arbitrary, as in the formula involving h₀
in the question. -/
def Isotopy {M : Type*} [TopologicalSpace M] {A : Set M}
    (h : unitInterval → A → M) : Prop :=
  Continuous (fun p : unitInterval × A => h p.1 p.2) ∧
  ∀ t, Topology.IsEmbedding (h t)

/-- A single open neighborhood works for the entire isotopy. The
extension must still consist of embeddings at every time. -/
def ExtendsToNeighborhood {M : Type*} [TopologicalSpace M] {C : Set M}
    (h : unitInterval → C → M) : Prop :=
  ∃ (U : Set M) (i : C ⊆ U) (g : unitInterval → U → M),
    IsOpen U ∧ Isotopy g ∧ ∀ t (x : C), g t ⟨x.val, i x.property⟩ = h t x

theorem main : ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Fin n → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M] (C : Set M), NormalCrossings n C →
    ∀ h : unitInterval → C → M, Isotopy h → ExtendsToNeighborhood h := by
  sorry

end OMA.S_mo_459480
