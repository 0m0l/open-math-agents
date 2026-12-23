import Mathlib

/-!
# Tauberian theorem from generalized Gelfand transform

Source: https://mathoverflow.net/questions/162951
Credit: @bufoproover

Let G be a compact Hausdorff nonabelian topological group, let μ be its Haar
measure normalized by μ(G) = 1, and let (fᵢ)ᵢ∈I be a family in complex L¹(G, μ),
indexed by an arbitrary type I. The compact-group analogue of Wiener's
criterion asks whether the complex span of all left translates of the fᵢ
is dense in the L¹ norm if and only if their generalized Gelfand transforms
have no common zero.

A left translate by g is represented by x ↦ fᵢ(g⁻¹ * x). The transform at
a continuous irreducible unitary representation ρ acts on v by the integral
of x ↦ fᵢ(x) • ρ(x)v against μ, with ρ(x), not ρ(x⁻¹), in the integrand.
The representations are tested on Euclidean spaces ℂⁿ with coordinates
indexed by Fin n, for all natural n; irreducibility excludes the zero space.
Continuity means continuity of each orbit map, and unitarity is expressed
by norm preservation. No common zero means that at each such ρ, the only
vector annihilated by the transforms of every fᵢ is zero.
-/

namespace OMA.S_mo_162951

open MeasureTheory

noncomputable def leftTranslate {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsMulLeftInvariant] (g : G) (f : Lp ℂ 1 μ) :
    Lp ℂ 1 μ :=
  Lp.compMeasurePreserving (fun x : G => g⁻¹ * x)
    (show MeasurePreserving (fun x : G => g⁻¹ * x) μ μ from
      ⟨((continuous_const : Continuous (fun _ : G => g⁻¹)).mul continuous_id).measurable,
        map_mul_left_eq_self μ (g⁻¹)⟩) f

noncomputable def gelfandApply {G : Type*} [Group G] [MeasurableSpace G]
    {μ : Measure G} {n : ℕ} (ρ : Representation ℂ G (EuclideanSpace ℂ (Fin n)))
    (f : Lp ℂ 1 μ) (v : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  ∫ x, f x • (ρ x) v ∂μ

theorem main :
    ∀ {G I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (_hG : ∃ x y : G, x * y ≠ y * x)
      (f : I → Lp ℂ 1 (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G))),
      (∀ (n : ℕ) (ρ : Representation ℂ G (EuclideanSpace ℂ (Fin n))),
        (∀ v : EuclideanSpace ℂ (Fin n), Continuous (fun x : G => (ρ x) v)) →
        (∀ (x : G) (v : EuclideanSpace ℂ (Fin n)), ‖(ρ x) v‖ = ‖v‖) →
        ρ.IsIrreducible →
        ∀ v : EuclideanSpace ℂ (Fin n), (∀ i : I, gelfandApply ρ (f i) v = 0) → v = 0) ↔
      Dense (↑(Submodule.span ℂ (Set.range (fun p : G × I => leftTranslate p.1 (f p.2)))) :
        Set (Lp ℂ 1 (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)))) := by
  sorry

end OMA.S_mo_162951
