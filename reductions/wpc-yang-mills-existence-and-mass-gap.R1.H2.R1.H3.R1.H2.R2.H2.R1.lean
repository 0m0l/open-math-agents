import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2
import Mathlib

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R2.H2.R1
-- of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R2.H2
-- Credit: @AuraFamerCode

/-!
# Uniform local bound versus integrable majorant

The local domination leaf `R1.H2.R1.H3.R1.H2.R2.H2` asks, for the analytically
continued two-point function

  `K z x = T.continuation ![⟨4,T.centeredTrace⟩,⟨4,T.centeredTrace⟩]`
  `          (fun i => time (x i) + z * ![-1,1] i) (spatialPoints x)`

and every `z` in the upper half-plane, for a radius `R > 0` around `z` and an
integrable majorant `B` with `‖K w x‖ ≤ B x` for almost every `x` in the unit
ball and every `w ∈ ball z R`.

This reduction separates the analytic content from the measure-theoretic
packaging:

* `H1` (uniform almost-everywhere bound) — there is one null set, independent
  of `w`, on which `‖K w x‖` is bounded by a constant `M ≥ 0` for all
  `w ∈ ball z R`.  This is the remaining open content: the pointwise bounds
  supplied by the boundary limits do not give a bound uniform in `w`.

* `H2` (packaging) — an almost-everywhere uniform bound on the unit ball
  produces an integrable majorant: take `B = M` on `{x | ‖x‖ < 1}` and `0`
  elsewhere.  This step uses only that the unit ball of `Points 2` has finite
  volume.  It is proved here as `packaging`.

`main` reassembles the leaf from the two hypotheses with no `sorry`: the
majorant of `H2` is applied to the uniform bound supplied by `H1`.
-/

open MeasureTheory Filter Topology Set
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2_H2_R1

/-- Uniform almost-everywhere bound on a small ball in the complex time
parameter: one null set works for every point of the ball. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    let h : Fin 2 → ℝ := ![-1, 1]
    let K := fun (z : ℂ) (x : Points 2) =>
      T.continuation (fun _ : Fin 2 => ⟨4,T.centeredTrace⟩)
        (fun i => (time (x i) : ℂ) + z * h i) (Hierarchy.spatialPoints x)
    ∀ z : ℂ, 0 < z.im → ∃ R : ℝ, 0 < R ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ x, ‖x‖ < 1 → ∀ w ∈ Metric.ball z R, ‖K w x‖ ≤ M

/-- Packaging: an almost-everywhere uniform bound on the unit ball yields an
integrable majorant on a possibly smaller parameter ball. -/
def H2 : Prop :=
  ∀ (K : ℂ → Points 2 → ℂ),
    (∀ z : ℂ, 0 < z.im → ∃ R : ℝ, 0 < R ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ x, ‖x‖ < 1 → ∀ w ∈ Metric.ball z R, ‖K w x‖ ≤ M) →
    ∀ z : ℂ, 0 < z.im → ∃ R : ℝ, 0 < R ∧ ∃ B : Points 2 → ℝ,
      Integrable B ∧
        ∀ᵐ x, ‖x‖ < 1 → ∀ w ∈ Metric.ball z R, ‖K w x‖ ≤ B x

/-- Packaging is proved: an almost-everywhere uniform bound on the unit ball
yields an integrable majorant, by taking the constant majorant `M` on the unit
ball and `0` elsewhere.  Only the finite volume of the unit ball of `Points 2` is
used (`measure_ball_lt_top`). -/
lemma packaging (K : ℂ → Points 2 → ℂ)
    (hK : ∀ z : ℂ, 0 < z.im → ∃ R : ℝ, 0 < R ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ x, ‖x‖ < 1 → ∀ w ∈ Metric.ball z R, ‖K w x‖ ≤ M) :
    ∀ z : ℂ, 0 < z.im → ∃ R : ℝ, 0 < R ∧ ∃ B : Points 2 → ℝ,
      Integrable B ∧
        ∀ᵐ x, ‖x‖ < 1 → ∀ w ∈ Metric.ball z R, ‖K w x‖ ≤ B x := by
  intro z hz
  obtain ⟨R, hR, M, -, hbound⟩ := hK z hz
  have hmeas : MeasurableSet {x : Points 2 | ‖x‖ < 1} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hfin : volume {x : Points 2 | ‖x‖ < 1} < ⊤ := by
    have h := measure_ball_lt_top (μ := (volume : Measure (Points 2))) (x := (0 : Points 2)) (r := 1)
    simpa [Metric.ball, dist_zero_right] using h
  refine ⟨R, hR, {x : Points 2 | ‖x‖ < 1}.indicator (fun _ => M), ?_, ?_⟩
  · rw [integrable_indicator_iff hmeas]
    refine integrableOn_const (C := M) ?_ ?_
    · exact hfin.ne
    · simp
  · filter_upwards [hbound] with x hx
    intro hx1 w hw
    have := hx hx1 w hw
    simpa [hx1] using this

/-- The two hypotheses reassemble the local domination leaf
`R1.H2.R1.H3.R1.H2.R2.H2`.  No `sorry`. -/
theorem main : H1 → H2 →
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2.H2 := by
  intro h1 h2 g C order T hn hs hreg hord hprop hcurv hstress
  exact h2 _ (h1 g C order T hn hs hreg hord hprop hcurv hstress)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2_H2_R1
