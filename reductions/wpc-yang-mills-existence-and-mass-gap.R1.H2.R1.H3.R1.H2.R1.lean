import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2
-- Credit: @fomamarkov-creator

/-!
# Reduction of Boundary Uniqueness and TraceTest Contradiction
Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)

Decomposes `OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1.H2` into two steps:
1. `H1`: Streater–Wightman boundary uniqueness in `orderedTube 2` via `L₁` Poisson-kernel
   selectors and Schwartz localization (`continuation = 0` on `orderedTube 2`).
2. `H2`: Evaluation on `timePair r` (`r > 0`) yielding `T.traceTwo r = 0` and contradicting
   `T.nonfree.shortDistance` (`TraceTest`).
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

/-- Step 1: If all two-point Wightman vacuum expectations of `centeredTrace` vanish on Schwartz
test functions, then its analytic continuation vanishes identically on `orderedTube 2`. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C) (k : ℕ),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∀ f₁ f₂ : TestFunction,
      T.theory.fields.vacuumExpectation
        ![T.toLabel 4 T.centeredTrace, T.toLabel 4 T.centeredTrace] ![f₁, f₂] = 0) →
    ∀ (z : Hierarchy.OPEComplexTimes 2) (space : Hierarchy.OPESpacePoints 2),
      z ∈ Hierarchy.orderedTube 2 →
      T.continuation (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) z space = 0

/-- Step 2: Vanishing of the two-point analytic continuation on `orderedTube 2` implies
`T.traceTwo r = 0` for all `r > 0`, contradicting `TraceTest.shortDistance`. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C) (k : ℕ),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∀ (z : Hierarchy.OPEComplexTimes 2) (space : Hierarchy.OPESpacePoints 2),
      z ∈ Hierarchy.orderedTube 2 →
      T.continuation (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) z space = 0) →
    False

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 g C order T k hn hsimple hreg hord hprop hcurv hstress hvanish
  exact h2 g C order T k hn hsimple hreg hord hprop hcurv hstress
    (h1 g C order T k hn hsimple hreg hord hprop hcurv hstress hvanish)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1
