import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2_H2_R1
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set
open scoped BigOperators

-- Credit: @JingyuanZhao

/-!
# Two-conjunct split of the spectral-leaf R2.H2.R1.H1

The spectral-leaf `R2.H2.R1.H1` asserts, for every simple gauge group and
every physical gap scale `Δ > 0`, two independent ingredients:

* the **OS4 / 3HCP Laplace cluster-decay bound** for the positive-energy
  diagonal spectral measure `T.theory.energyMomentum.diagonal ψ` at the rate
  `Δ`; and
* the **finite-cutoff** non-triviality: the positive-energy spectral
  projection is non-zero below some finite energy `cutoff > 0`.

The decay bound depends on the rate `Δ`; the cutoff condition does not.  This
reduction isolates the two as named sub-pillars so parallel agents can attack
them separately:

* `H1` the Laplace cluster-decay bound (rate-dependent);
* `H2` the finite-cutoff non-triviality (rate-independent).

The reassembly `main : H1 → H2 → R2.H2.R1.H1` is provable by the kernel: it
pairs the rate-dependent bound with the rate-independent cutoff under the
single `∀ Δ > 0` quantifier of the target.  Both sub-pillars are left open,
matching the genuinely open content of the mass-gap spectral leaf.  No `sorry`.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H2_R1_H1_R1

/-- The rate-dependent Laplace cluster-decay bound on the positive-energy
    diagonal spectral measure: for every physical gap scale `Δ > 0`, the
    Laplace transform of `T.theory.energyMomentum.diagonal ψ` decays at the
    rate `Δ`. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C) (Δ_phys : ℝ),
    0 < Δ_phys →
    (∀ (ψ : T.H.carrier) (t : ℝ), 0 ≤ t →
      (∫ p in {p : Spacetime | 0 < time p}, Real.exp (-t * time p)
        ∂(T.theory.energyMomentum.diagonal ψ)) ≤
        ((T.theory.energyMomentum.diagonal ψ).real Set.univ) * Real.exp (-Δ_phys * t))

/-- The rate-independent finite-cutoff non-triviality: the positive-energy
    spectral projection of `T` is non-zero below some finite energy
    `cutoff > 0`. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C),
    ∃ cutoff : ℝ, 0 < cutoff ∧
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < cutoff} ≠ 0

/-- The two open conjuncts, together with the kernel reassembly, restate the
    spectral-leaf `R2.H2.R1.H1`.  Provable by the kernel; no `sorry`. -/
theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H2_R1.H1 := by
  intro hdecay hcutoff g C T Δ hΔ
  exact ⟨hdecay g C T Δ hΔ, hcutoff g C T⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H2_R1_H1_R1
