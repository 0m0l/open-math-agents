import Mathlib

/-!
# Almost invariance in compact quotients of locally compact groups

Source: https://mathoverflow.net/questions/226355
Credit: @EHRobinson

Use the left coset space with its Borel sets and normalize its invariant
Radon measure to total mass one. The inequality is homogeneous in that
measure. The residual condition means that every compact set avoids
nonidentity elements of some cocompact lattice.
-/

namespace OMA.S_mo_226355

open MeasureTheory
open scoped ENNReal Pointwise BoundedContinuousFunction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Amenability of a locally compact group via a left-invariant mean on
bounded continuous real functions. -/
def Amenable (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ M : (G →ᵇ ℝ) →ₗ[ℝ] ℝ, M 1 = 1 ∧
    (∀ f : G →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ M f) ∧
    ∀ (a : G) (f h : G →ᵇ ℝ), (∀ x, h x = f (a * x)) → M h = M f

/-- Invariant probability on the compact homogeneous quotient. -/
def InvariantProbability (Λ : Subgroup G) : Prop :=
  letI : MeasurableSpace (G ⧸ Λ) := borel _
  ∃ ν : Measure (G ⧸ Λ), IsProbabilityMeasure ν ∧ ν.Regular ∧
    SMulInvariantMeasure G (G ⧸ Λ) ν

def UniformLattice (Λ : Subgroup G) : Prop :=
  DiscreteTopology Λ ∧ IsClosed (Λ : Set G) ∧ CompactSpace (G ⧸ Λ) ∧
    InvariantProbability Λ

def GoodSection (Λ : Subgroup G) (K F : Set G) (ε : ℝ) : Prop :=
  letI : MeasurableSpace G := borel G
  letI : MeasurableSpace (G ⧸ Λ) := borel _
  let π : G → G ⧸ Λ := fun x => x
  ∃ ξ : (G ⧸ Λ) → G, Measurable ξ ∧ Function.RightInverse ξ π ∧
    Set.InjOn π (K ∪ F * K⁻¹) ∧
    ∃ ν : Measure (G ⧸ Λ), IsProbabilityMeasure ν ∧ ν.Regular ∧
      SMulInvariantMeasure G (G ⧸ Λ) ν ∧
      ν Set.univ - (1 + ENNReal.ofReal ε) * ν (π '' F) ≤
        ν {a | Disjoint ((fun k : G => ξ a • π k) '' K) (π '' F)}

theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G), μ.IsHaarMeasure → Amenable G →
      (∀ L : Set G, IsCompact L → ∃ Λ : Subgroup G, UniformLattice Λ ∧
        ∀ x ∈ L, x ∈ Λ → x = 1) →
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (F : Set G) (Λ : Subgroup G), IsCompact F ∧ 0 < μ F ∧
          UniformLattice Λ ∧ GoodSection Λ K F ε := by
  sorry

end OMA.S_mo_226355
