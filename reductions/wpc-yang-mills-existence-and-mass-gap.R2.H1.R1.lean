import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2
import Mathlib.Tactic

-- Reduction wpc-yang-mills-existence-and-mass-gap.R2.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R2.H1
-- Credit: @fomamarkov-creator

/-!
# Asymptotic-Freedom One-Loop UV Scaling Reduction for Lattice Hierarchy (R2.H1.R1)
Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)

Decomposes `OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.H1` into two steps:
1. `H1`: Construction of a gauge-invariant local Wilson lattice family `C : WilsonFamily g`
   satisfying the one-loop asymptotic-freedom scaling law
   `C.beta N p = 2 * β₀ * Real.log (C.denominator N).val + R_rem N p` with `β₀ > 0` and
   uniformly bounded non-perturbative remainder `|R_rem N p| ≤ M_rem`, together with the
   continuum hierarchy `T : Hierarchy C`.
2. `H2`: Deduction of `WilsonRegularity C` (specifically `WilsonRegularity.running` with
   `slope = 2 * β₀`) from the one-loop UV scaling law as `C.denominator N → ∞`.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter Set

/-- Step 1: Existence of a Wilson lattice family satisfying one-loop UV scaling, continuity,
gauge invariance, and finite stencil support, together with its continuum hierarchy `T`. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple →
    ∃ C : WilsonFamily g,
      ((∃ (β₀ M_rem : ℝ) (R_rem : ℕ → ℕ → ℝ),
        0 < β₀ ∧ 0 ≤ M_rem ∧
        (∀ N p, C.beta N p = 2 * β₀ * Real.log ((C.denominator N).val : ℝ) + R_rem N p) ∧
        (∀ N p, |R_rem N p| ≤ M_rem)) ∧
      (∀ N p v x, Continuous (C.insertion N p v x)) ∧
      (∀ N p v x (t : Site (C.period p * C.denominator N) → g.image) (U),
        C.insertion N p v x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) =
          C.insertion N p v x U) ∧
      (∀ v : C.Token, ∃ stencil : Finset (Axis → ℤ), ∀ N p (x : Site (C.period p * C.denominator N)),
        let sites := stencil.image fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x
        ∀ U V, (∀ e, e.1 ∈ sites → e.1 + Pi.single e.2 1 ∈ sites → U e = V e) →
          C.insertion N p v x U = C.insertion N p v x V)) ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T

/-- Step 2: Any Wilson family satisfying one-loop UV scaling, continuity, gauge invariance,
and finite stencil support satisfies `WilsonRegularity C`. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g),
    ((∃ (β₀ M_rem : ℝ) (R_rem : ℕ → ℕ → ℝ),
      0 < β₀ ∧ 0 ≤ M_rem ∧
      (∀ N p, C.beta N p = 2 * β₀ * Real.log ((C.denominator N).val : ℝ) + R_rem N p) ∧
      (∀ N p, |R_rem N p| ≤ M_rem)) ∧
    (∀ N p v x, Continuous (C.insertion N p v x)) ∧
    (∀ N p v x (t : Site (C.period p * C.denominator N) → g.image) (U),
      C.insertion N p v x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) =
        C.insertion N p v x U) ∧
    (∀ v : C.Token, ∃ stencil : Finset (Axis → ℤ), ∀ N p (x : Site (C.period p * C.denominator N)),
      let sites := stencil.image fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x
      ∀ U V, (∀ e, e.1 ∈ sites → e.1 + Pi.single e.2 1 ∈ sites → U e = V e) →
        C.insertion N p v x U = C.insertion N p v x V)) →
    WilsonRegularity C

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.H1 := by
  intro h1 h2 g hg
  obtain ⟨C, huv, order, hord, T, hprop, hcurv, hstress⟩ := h1 g hg
  exact ⟨C, h2 g C huv, order, hord, T, hprop, hcurv, hstress⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1
