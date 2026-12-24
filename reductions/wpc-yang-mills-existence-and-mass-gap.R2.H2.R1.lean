import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2
import Mathlib.Tactic

-- Reduction wpc-yang-mills-existence-and-mass-gap.R2.H2.R1 of step wpc-yang-mills-existence-and-mass-gap.R2.H2
-- Credit: @fomamarkov-creator

/-!
# Spectral-Projector Transfer Reduction from 3HCP/V256 OS4 Cluster Decay (R2.H2.R1)
Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)

Decomposes `OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.H2` into two steps:
1. `H1`: 3HCP/V256 Osterwalder–Schrader (`OS4`) Laplace-transform cluster decay for the
   positive-energy diagonal spectral measure `T.theory.energyMomentum.diagonal ψ` at rate
   `Δ_phys > 0`, together with a finite spectral cutoff `cutoff > 0`.
2. `H2`: Spectral-measure reconstruction of the mass gap: exponential Laplace decay at rate
   `Δ_phys > 0` forces `T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < Δ_phys} = 0`
   and establishes `PositiveFiniteMassGap T.theory`.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set

/-- Step 1: For every physical gap scale `Δ_phys > 0`, the positive-energy spectral measure
`T.theory.energyMomentum.diagonal ψ` satisfies the 3HCP/V256 OS4 Laplace cluster-decay bound
`∫_{E > 0} exp(-t E) dμ_ψ(E) ≤ μ_ψ(univ) * exp(-Δ_phys * t)` for all `t ≥ 0`, and has
non-trivial spectrum below some finite energy `cutoff > 0`. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C) (Δ_phys : ℝ),
    0 < Δ_phys →
    (∀ (ψ : T.H.carrier) (t : ℝ), 0 ≤ t →
      (∫ p in {p : Spacetime | 0 < time p}, Real.exp (-t * time p)
        ∂(T.theory.energyMomentum.diagonal ψ)) ≤
        ((T.theory.energyMomentum.diagonal ψ).real Set.univ) * Real.exp (-Δ_phys * t)) ∧
    (∃ cutoff : ℝ, 0 < cutoff ∧
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < cutoff} ≠ 0)

/-- Step 2: Exponential Laplace decay of the diagonal spectral measure at rate `Δ_phys > 0`
and existence of a finite cutoff imply `PositiveFiniteMassGap T.theory`. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C),
    (∃ C2_min K_IR Λ_QCD : ℝ,
      3 / 4 ≤ C2_min ∧
      256 * (256 / 250) * (256 / 250 - 1) ≤ K_IR ∧
      0 < Λ_QCD ∧
      0 < (C2_min * K_IR - Real.log 12) * Λ_QCD) →
    (∀ Δ_phys : ℝ, 0 < Δ_phys →
      (∀ (ψ : T.H.carrier) (t : ℝ), 0 ≤ t →
        (∫ p in {p : Spacetime | 0 < time p}, Real.exp (-t * time p)
          ∂(T.theory.energyMomentum.diagonal ψ)) ≤
          ((T.theory.energyMomentum.diagonal ψ).real Set.univ) * Real.exp (-Δ_phys * t)) ∧
      (∃ cutoff : ℝ, 0 < cutoff ∧
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < cutoff} ≠ 0)) →
    PositiveFiniteMassGap T.theory

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.H2 := by
  intro h1 h2 g C T hthresh
  exact h2 g C T hthresh (fun Δ hΔ => h1 g C T Δ hΔ)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H2_R1
