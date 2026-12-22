import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Matrix MeasureTheory Set Function
open scoped MeasureTheory Topology BigOperators Classical Matrix.Norms.L2Operator
open Metric Bornology

-- Credit: @JingyuanZhao

/-!
# Four-pillar split of the hierarchy-core pillar R2.H2

`R2.H2` asks, given a regular Wilson family `C` for a simple gauge group
`g`, to build a hierarchy `T` with the full `T.Properties order` (Wilson
convergence, Wightman reconstruction, operator-product expansion,
non-free short-distance test).  This reduction splits that single open
leaf into four strictly chained pillars, one per `Properties` field:

* `H1` the Wilson pillar: obtain a `T` with the Wilson convergence
  (`T.Properties`' `wilson` field);
* `H2` the reconstruction pillar: on a `T` with the Wilson convergence,
  add the full Wightman reconstruction (`T.Reconstructed`);
* `H3` the OPE pillar: on a `T` with the Wilson convergence and the
  reconstruction, add the operator-product expansion
  (`T.OperatorProductExpansion`);
* `H4` the non-free pillar: on a `T` with the Wilson convergence, the
  reconstruction, and the OPE, add the short-distance test
  (`T.TraceTest`), reassembling the full `T.Properties order` and
  closing the hierarchy-core pillar `R2.H2`.

The reassembly `main : H1 -> H2 -> H3 -> H4 -> OMA.R_..._R1_H2_R2.H2` is
provable by the kernel; the four pillars are left open, matching the
genuinely open content of the Clay problem.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1

/-- The Wilson pillar: from a regular Wilson family, obtain a hierarchy
    `T` with the Wilson convergence (`T.Properties`' `wilson` field). -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v))

/-- The reconstruction pillar: on a `T` with the Wilson convergence, add
    the full Wightman reconstruction (`T.Reconstructed`). -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v))) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed

/-- The OPE pillar: on a `T` with the Wilson convergence and the Wightman
    reconstruction, add the operator-product expansion
    (`T.OperatorProductExpansion`). -/
def H3 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion

/-- The non-free pillar: on a `T` with the Wilson convergence, the
    Wightman reconstruction, and the OPE, add the short-distance test
    (`T.TraceTest`), reassembling the full `T.Properties order` and
    closing the hierarchy-core pillar `R2.H2`. -/
def H4 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order

/-- The four pillars reassemble the hierarchy-core pillar `R2.H2` by pure
    composition; provable by the kernel. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.H2 :=
  fun h1 h2 h3 h4 g hn hg hreg =>
    h4 g hn hg (h3 g hn hg (h2 g hn hg (h1 g hn hg hreg)))

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1
