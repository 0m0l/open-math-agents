import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Function
open scoped BigOperators Topology

-- Credit: @JingyuanZhao

/-!
# Two-hypothesis split of the identity-principle leaf R1.H2.R1.H3.R1.H2.R1.H1.R1.H2

The step `R1.H2.R1.H3.R1.H2.R1.H1.R1.H2` (the analytic-continuation half of the
tube-boundary leaf) says: if, for every spatial configuration `space`,
`T.continuation` vanishes on some nonempty open `U ⊆ orderedTube 2`, then it
vanishes on all of `orderedTube 2`.

This reduction isolates two sub-pillars:

* `H1` — Multi-variable identity theorem: a complex-differentiable
  `f : Hierarchy.OPEComplexTimes 2 → ℂ` on `orderedTube 2` that vanishes on a
  nonempty open subset vanishes on all of `orderedTube 2`.  OPEN: the engine
  lemma.  `orderedTube 2 = {z | im z₀ < im z₁}` is open, convex and
  path-connected, so the classical identity theorem applies: the zero set of a
  non-trivial holomorphic function on a connected domain is nowhere dense.

* `H2` — Differentiability extraction: `T.Properties order` yields, for every
  spatial configuration `space`, the complex differentiability of
  `T.continuation (fun _ => ⟨4, T.centeredTrace⟩) · space` on `orderedTube 2`
  (this is kernel-closable from `T.Properties.reconstruction.analytic`).

The reassembly `main : H1 → H2 → R1.H2.R1.H3.R1.H2.R1.H1.R1.H2` is provable
by the kernel: it pairs the differentiability supplied by `H2` with the open
identity theorem `H1`.  No `sorry`.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-- Multi-variable identity theorem for the OPE tube `orderedTube 2`:
    a complex-differentiable `f : Hierarchy.OPEComplexTimes 2 → ℂ` on
    `orderedTube 2` that vanishes on a nonempty open subset vanishes on all
    of `orderedTube 2`. -/
def H1 : Prop :=
  ∀ (f : Hierarchy.OPEComplexTimes 2 → ℂ),
    DifferentiableOn ℂ f (Hierarchy.orderedTube 2) →
    (∃ U : Set (Hierarchy.OPEComplexTimes 2),
      IsOpen U ∧ U.Nonempty ∧ U ⊆ Hierarchy.orderedTube 2 ∧
      ∀ z ∈ U, f z = 0) →
    ∀ z ∈ Hierarchy.orderedTube 2, f z = 0

/-- Differentiability extraction: `T.Properties order` yields, for every
    spatial configuration `space`, the complex differentiability of
    `T.continuation` on `orderedTube 2`.  Kernel-closable from
    `T.Properties.reconstruction.analytic`. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C) (k : ℕ),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    ∀ space : Hierarchy.OPESpacePoints 2,
      DifferentiableOn ℂ
        (fun z : Hierarchy.OPEComplexTimes 2 =>
          T.continuation (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) z space)
        (Hierarchy.orderedTube 2)

/-- The two sub-pillars reassemble the identity-principle leaf
    `R1.H2.R1.H3.R1.H2.R1.H1.R1.H2`.  Provable by the kernel; no `sorry`. -/
theorem main : H1 → H2 →
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro hId hDiff g C order T k hn hsimple hreg hord hprop hcurv hstress hHyp z space hz
  -- Differentiability on orderedTube 2, from the extracted sub-pillar H2:
  have hD : DifferentiableOn ℂ
      (fun z' : Hierarchy.OPEComplexTimes 2 =>
        T.continuation (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) z' space)
      (Hierarchy.orderedTube 2) :=
    hDiff g C order T k hn hsimple hreg hord hprop hcurv hstress space
  -- H1 (the open identity theorem) applied to f := (z' => T.continuation · z' space):
  exact hId (fun z' : Hierarchy.OPEComplexTimes 2 =>
      T.continuation (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) z' space)
    hD (hHyp space) z hz

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
