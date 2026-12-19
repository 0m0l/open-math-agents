import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2
-- Credit: @fomamarkov-creator

/-!
# Continuum Wightman Existence, Lower Spectral Gap, and Finite Upper Cutoff Decomposition
Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)

Decomposes `OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H2` into three modular steps:
1. `H1`: Construction of the continuum Wilson hierarchy `T : Hierarchy C` satisfying
   `T.Properties order`, `HasCurvatureFieldContent T`, and `HasTranslationStressTensor T`
   (continuum limit and Wightman reconstruction without the mass-gap condition).
2. `H2`: Lower spectral mass gap (`1 / ((k : ℝ) + 1)`) via Euclidean cluster decay bounds
   on the reconstructed energy–momentum spectral measure.
3. `H3`: Existence of a finite spectral cutoff `(m : ℝ) + 1` capturing a nontrivial
   positive-energy excitation whenever a lower spectral gap `1 / (k + 1)` holds.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

/-- Step 1: Existence of the continuum Wilson–Wightman hierarchy with curvature field
content, translation stress tensor, and nontriviality (`TraceTest`), without mass gap. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T

/-- Step 2: Existence of a positive reciprocal lower spectral gap `1 / (k + 1)`
for every reconstructed continuum Yang–Mills hierarchy `T`. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    ∃ k : ℕ,
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0

/-- Step 3: Existence of a finite spectral cutoff `(m : ℝ) + 1` capturing a nontrivial
positive-energy excitation whenever a lower spectral gap `1 / (k + 1)` holds. -/
def H3 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C) (k : ℕ),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0 →
    ∃ m : ℕ,
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H2 := by
  intro h1 h2 h3 g hn hsimple
  obtain ⟨C, hreg, order, hord, T, hprop, hcurv, hstress⟩ := h1 g hn hsimple
  obtain ⟨k, hgap⟩ := h2 g C order T hn hsimple hreg hord hprop hcurv hstress
  obtain ⟨m, hcut⟩ := h3 g C order T k hn hsimple hreg hord hprop hcurv hstress hgap
  exact ⟨C, hreg, order, hord, T, hprop, hcurv, hstress, k, m, hgap, hcut⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1
