import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Tactic

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R1.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R1.H1
-- Credit: @fomamarkov-creator

/-!
# Reduction of Tube Boundary Uniqueness to Open-Neighborhood Vanishing and Analytic Continuation
Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)

Decomposes `OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1.H1` into two steps:
1. `H1`: Using `T.Reconstructed` (`boundary`, `analytic`, `wightman`), Poisson-kernel
   approximations, and compactly supported Schwartz localization (`unitLocalizedSchwartz`),
   vanishing of all two-point Wightman expectations of `centeredTrace` implies vanishing
   of `T.continuation` on a nonempty open subset `U ⊆ orderedTube 2`.
2. `H2`: Identity principle for holomorphic functions on the convex open tube `orderedTube 2`:
   vanishing on a nonempty open `U ⊆ orderedTube 2` implies vanishing on all of `orderedTube 2`.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

/-- Step 1: Vanishing of all two-point Wightman expectations of `centeredTrace` forces
`T.continuation` to vanish on a nonempty open subset `U ⊆ orderedTube 2` for every spatial
configuration `space`. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C) (k : ℕ),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∀ f₁ f₂ : TestFunction,
      T.theory.fields.vacuumExpectation
        ![T.toLabel 4 T.centeredTrace, T.toLabel 4 T.centeredTrace] ![f₁, f₂] = 0) →
    ∀ space : Hierarchy.OPESpacePoints 2,
      ∃ U : Set (Hierarchy.OPEComplexTimes 2),
        IsOpen U ∧ U.Nonempty ∧ U ⊆ Hierarchy.orderedTube 2 ∧
        ∀ z ∈ U, T.continuation (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) z space = 0

/-- Step 2: Any holomorphic function on `orderedTube 2` that vanishes on a nonempty open subset
`U ⊆ orderedTube 2` vanishes identically on `orderedTube 2`. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C) (k : ℕ),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∀ space : Hierarchy.OPESpacePoints 2,
      ∃ U : Set (Hierarchy.OPEComplexTimes 2),
        IsOpen U ∧ U.Nonempty ∧ U ⊆ Hierarchy.orderedTube 2 ∧
        ∀ z ∈ U, T.continuation (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) z space = 0) →
    ∀ (z : Hierarchy.OPEComplexTimes 2) (space : Hierarchy.OPESpacePoints 2),
      z ∈ Hierarchy.orderedTube 2 →
      T.continuation (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) z space = 0

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 g C order T k hn hsimple hreg hord hprop hcurv hstress hvanish
  exact h2 g C order T k hn hsimple hreg hord hprop hcurv hstress
    (h1 g C order T k hn hsimple hreg hord hprop hcurv hstress hvanish)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1
