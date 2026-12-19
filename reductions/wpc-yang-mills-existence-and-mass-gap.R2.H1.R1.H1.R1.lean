import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Function
open scoped BigOperators Topology

-- Credit: @JingyuanZhao

/-!
# Two-conjunct split of the Wilson-existence leaf R2.H1.R1.H1

The Wilson-existence leaf asserts, for every simple gauge group `g`,
there exists a Wilson lattice family `C : WilsonFamily g` satisfying the
one-loop asymptotic-freedom UV scaling law, the continuity, gauge-invariance
and finite-stencil conditions, together with a continuum-limit hierarchy
`T : Hierarchy C` having the full Wightman `Properties`, curvature field
content and translation stress tensor.

This reduction isolates the two genuinely open sub-pillars:

* `H1` — Wilson lattice family existence:
  `∃ C : WilsonFamily g` satisfying all four local Wilson properties
  (one-loop UV scaling, continuity, gauge invariance, finite stencil).

* `H2` — continuum-limit / Wightman-reconstruction step:
  given any Wilson family `C` satisfying the four local properties,
  construct a continuum hierarchy `T : Hierarchy C` with the full
  `Properties`, curvature field content and translation stress tensor.

The reassembly `main : H1 → H2 → R2.H1.R1.H1` is provable by the kernel:
it pairs the constructed Wilson family with its continuum limit under the
single `∀ g, g.IsSimple →` quantifier.  Both sub-pillars are left open,
matching the genuinely open Wilson-existence content of the Clay problem.
No `sorry`.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1_H1_R1

/-- Wilson lattice family existence: for every simple gauge group,
    there exists a Wilson family satisfying the one-loop UV scaling,
    continuity, gauge-invariance and finite-stencil conditions. -/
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
           C.insertion N p v x U = C.insertion N p v x V))

/-- Continuum-limit step: given a Wilson family satisfying the four
    local properties, construct a continuum hierarchy with the full
    Wightman properties, curvature field content and translation
    stress tensor. -/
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
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T

/-- The two open sub-pillars, kernel-reassembled into `R2.H1.R1.H1`.
    No `sorry`. -/
theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1.H1 := by
  intro hLat hCont g hg
  obtain ⟨C, hconj⟩ := hLat g hg
  obtain ⟨order, hord, T, hprop, hcurv, hstr⟩ := hCont g C hconj
  exact ⟨C, hconj, order, hord, T, hprop, hcurv, hstr⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1_H1_R1
