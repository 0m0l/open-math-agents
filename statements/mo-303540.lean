import Mathlib

/-!
# A uniform branching rule for restriction from E₆

Source: https://mathoverflow.net/questions/303540

The question asks for one rule giving the irreducible constituents, with multiplicities, of every
finite-dimensional complex irreducible representation of compact E₆ restricted along the subgroup
map described as SO(10) × U(1) → E₆. The comments point to the GAP SLA manual and the Littelmann
rule for Levi subgroups. The answer cites R. Slansky, *Group theory for unified model building*.

A rule in terms of characters applies to every compact Hausdorff group H with a map i to G.
The restriction of V to H is completely reducible. For each irreducible complex H-module W,
its multiplicity is the integral of χ_V(i(h)) χ_W(h⁻¹) against Haar probability measure on H.
Thus one rule covers all V and W, including zero multiplicities. The dimension of the space
of H-intertwiners from W to V|H is the multiplicity by Schur's lemma.

Here G and i are parameters, so one can use the actual compact Levi subgroup and its inclusion.
This also permits computing the restriction on a compact covering group of the Levi subgroup,
as in the physics notation in the question. Continuity is imposed on the restricted actions.
Finite-dimensional complex representations are written in coordinates ℂⁿ, with arbitrary n.
-/

namespace OMA.S_mo_303540

open MeasureTheory

/-- Haar measure scaled to give the whole compact group mass one. -/
noncomputable def compactHaar (H : Type) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H] : Measure H :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Continuity of a finite-dimensional representation in the operator norm. -/
def ContinuousAction {H V : Type} [Monoid H] [TopologicalSpace H]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) : Prop :=
  Continuous fun h => (ρ h).toContinuousLinearMap

/-- Evaluate the same character integral for every candidate constituent. -/
noncomputable def branchingCoefficient {H V W : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ H V) (σ : Representation ℂ H W) : ℂ := by
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  exact ∫ h, ρ.character h * σ.character h⁻¹ ∂compactHaar H

theorem main :
    ∀ {G H : Type} [Group G] [Group H] [TopologicalSpace H]
      [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
      (i : H →* G) {n : ℕ} (ρ : Representation ℂ G (Fin n → ℂ)),
    ContinuousAction (ρ.comp i) →
    Representation.IsSemisimpleRepresentation (ρ.comp i) ∧
      ∀ {m : ℕ} (σ : Representation ℂ H (Fin m → ℂ)),
        ContinuousAction σ → σ.IsIrreducible →
        branchingCoefficient (ρ.comp i) σ =
          (Module.finrank ℂ (Representation.IntertwiningMap σ (ρ.comp i)) : ℂ) := by
  sorry

end OMA.S_mo_303540
