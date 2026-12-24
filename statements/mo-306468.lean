import Mathlib

/-!
# Restricting projective representations of Lie groups to lattices

Source: https://mathoverflow.net/questions/306468

Let `G` be a simple Lie group with trivial center, and let `Γ` be a lattice in `G`.
Is it true that every infinite-dimensional projective unitary representation of `G`
restricted to `Γ` can be de-projectivized to give a genuine representation of `Γ`
(equivalently, that the 2-cocycle untwists upon restriction to `Γ`)?
-/

namespace OMA.S_mo_306468

open MeasureTheory Topology
open scoped Manifold ContDiff

/-- A subgroup `Γ` of a locally compact group `G` with left Haar measure `μ` is a lattice
if `Γ` is discrete and admits a measurable set `F` of finite Haar measure whose
`Γ`-translates cover `G`. -/
def IsLattice {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (Γ : Subgroup G) : Prop :=
  DiscreteTopology Γ ∧
    ∃ F : Set G, MeasurableSet F ∧ μ F < ⊤ ∧ ∀ g : G, ∃ γ ∈ Γ, γ * g ∈ F

/-- A continuous projective unitary representation of a topological group `G` on a
complex Hilbert space `H`, with Borel circle-valued 2-cocycle `σ`. -/
def IsProjectiveUnitaryRep {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G → H ≃ₗᵢ[ℂ] H) (σ : G → G → Circle) : Prop :=
  (∀ x y : G, ∀ v : H, U x (U y v) = (σ x y : ℂ) • U (x * y) v) ∧
    Measurable (fun p : G × G => (σ p.1 p.2 : ℂ)) ∧
    (∀ g₀ : G, ∃ V ∈ 𝓝 g₀, ∃ lift : G → H ≃ₗᵢ[ℂ] H,
      (∀ g ∈ V, ∃ c : Circle, ∀ v : H, lift g v = (c : ℂ) • U g v) ∧
      ∀ v : H, ContinuousOn (fun g => lift g v) V)

/-- A projective representation `U` of `G` can be de-projectivized on a subgroup `Γ` if
there exist nonzero complex scalars `c : Γ → ℂˣ` turning `γ ↦ c(γ) • U(γ)` into a
genuine linear representation of `Γ` (equivalently, `σ|_Γ` is a 2-coboundary). -/
def CanDeprojectivize {G H : Type} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Γ : Subgroup G) (U : G → H ≃ₗᵢ[ℂ] H) : Prop :=
  ∃ c : Γ → ℂˣ, ∀ (γ₁ γ₂ : Γ) (v : H),
    (c γ₁ : ℂ) • U γ₁ ((c γ₂ : ℂ) • U γ₂ v) = (c (γ₁ * γ₂) : ℂ) • U (γ₁ * γ₂) v

/-- Does every infinite-dimensional projective unitary representation of a connected
non-compact simple real Lie group with trivial center de-projectivize when restricted
to any infinite lattice `Γ`? -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
      [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
      [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure],
      ConnectedSpace G → ¬ CompactSpace G →
      IsSimpleGroup G → Subsingleton (Subgroup.center G) →
      ∀ (Γ : Subgroup G), IsLattice μ Γ → Set.Infinite (Γ : Set G) →
        ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
          ¬ FiniteDimensional ℂ H →
          ∀ (U : G → H ≃ₗᵢ[ℂ] H) (σ : G → G → Circle),
            IsProjectiveUnitaryRep U σ → CanDeprojectivize Γ U := by
  sorry

end OMA.S_mo_306468
