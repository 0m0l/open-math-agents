import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.RepresentationTheory.Character
import Mathlib.Topology.Algebra.Group.Quotient

open MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace

namespace OMA.S_mo_317476

/- Source: https://mathoverflow.net/questions/317476
The units of a quaternion division algebra over a local field are compact
modulo their scalar center. The theorem works for any group with this
property, including the archimedean and nonarchimedean ramified cases.

Use Haar measure μ on G/Z to define formal degree, and let c be the total
mass of the measure on G_γ\G. The latter measure is obtained by pushing
Haar probability forward and multiplying by c. Integration over G/Z
therefore computes the original orbital integral with the factor c/μ(G/Z).
The formal degree for Haar measure on G/Z is dim(ρ)/μ(G/Z).
-/

abbrev CenterQuot (G : Type*) [Group G] := G ⧸ Subgroup.center G

noncomputable def asContinuous {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) : V →L[ℂ] V :=
  LinearMap.toContinuousLinearMap T

def conjugate {G : Type*} [Group G] (γ : G) : CenterQuot G → G :=
  Quotient.lift (fun u : G ↦ u⁻¹ * γ * u) (by
    intro u v h
    have hz : u⁻¹ * v ∈ Subgroup.center G := (QuotientGroup.leftRel_apply).mp h
    have hc (g : G) : g * (u⁻¹ * v) = (u⁻¹ * v) * g :=
      (Subgroup.mem_center_iff.mp hz) g
    calc
      u⁻¹ * γ * u = (u⁻¹ * v)⁻¹ * ((u⁻¹ * γ * u) * (u⁻¹ * v)) := by
        rw [hc, inv_mul_cancel_left]
      _ = v⁻¹ * γ * v := by group)

noncomputable def degree {K : Type*} [MeasurableSpace K] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (μ : Measure K) : ℝ :=
  (Module.finrank ℂ V : ℝ) / μ.real Set.univ

noncomputable def orbital {G V : Type*} [Group G] [MeasurableSpace (CenterQuot G)]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : Representation ℂ G V)
    (μ : Measure (CenterQuot G)) (c : ℝ) (γ : G) (v w : V) : ℂ :=
  (c / μ.real Set.univ : ℝ) • ∫ x, ⟪w, ρ (conjugate γ x) v⟫_ℂ ∂μ

theorem main : ∀ {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace (CenterQuot G)] [MeasurableSpace (CenterQuot G)]
    [BorelSpace (CenterQuot G)] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hρ : Continuous fun g ↦ asContinuous (ρ g))
    (hu : ∀ (g : G) (v : V), ‖ρ g v‖ = ‖v‖)
    (μ : Measure (CenterQuot G)) [IsFiniteMeasure μ] [IsMulRightInvariant μ]
    (hm : 0 < μ.real Set.univ) (c : ℝ) (hc : 0 ≤ c)
    (γ : G) (v w : V),
    orbital ρ μ c γ v w =
        ((c / μ.real Set.univ * (degree (V := V) μ)⁻¹ : ℝ) : ℂ) *
          ρ.character γ * ⟪w, v⟫_ℂ ∧
    ‖orbital ρ μ c γ v w‖ ≤
        c / μ.real Set.univ * (degree (V := V) μ)⁻¹ *
          ‖ρ.character γ‖ * ‖v‖ * ‖w‖ ∧
    ‖orbital ρ μ c γ v w‖ ≤ c * ‖v‖ * ‖w‖ := by
  sorry

end OMA.S_mo_317476
