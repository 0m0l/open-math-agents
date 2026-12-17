import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @yizhizhangxiu
-- Split the trace boundary step of #222188 into analytic and physical inputs.
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

/-- Joint continuity on a short strip for compactly witnessed words. -/
def H1 : Prop :=
  ∀ {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C),
    T.Reconstructed →
    (∀ (n : ℕ) (a : Fin n → T.Tag),
      (∃ f : Fin n → TestFunction, (∀ i, HasCompactSupport (f i : Spacetime → ℂ)) ∧
        T.theory.fields.vacuumExpectation (fun i => T.toLabel (a i).1 (a i).2) f ≠ 0) →
      ∃ (h : Fin n → ℝ) (b : ℝ), StrictMono h ∧ 0 < b ∧
        ContinuousOn (fun z : ℂ × Hierarchy.OPEPoints n =>
          T.continuation a (fun i => (time (z.2.ofLp i) : ℂ) + (h i : ℂ) * z.1)
            (Hierarchy.spatialPoints z.2))
          ({z : ℂ | 0 < z.im ∧ z.im < b} ×ˢ Set.univ))

/-- Reconstruction, OPE and the witnessed strips fix the physical labels. -/
def H2 : Prop :=
  ∀ {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C),
    T.Reconstructed → T.OperatorProductExpansion →
    (∀ (n : ℕ) (a : Fin n → T.Tag),
      (∃ f : Fin n → TestFunction, (∀ i, HasCompactSupport (f i : Spacetime → ℂ)) ∧
        T.theory.fields.vacuumExpectation (fun i => T.toLabel (a i).1 (a i).2) f ≠ 0) →
      ∃ (h : Fin n → ℝ) (b : ℝ), StrictMono h ∧ 0 < b ∧
        ContinuousOn (fun z : ℂ × Hierarchy.OPEPoints n =>
          T.continuation a (fun i => (time (z.2.ofLp i) : ℂ) + (h i : ℂ) * z.1)
            (Hierarchy.spatialPoints z.2))
          ({z : ℂ | 0 < z.im ∧ z.im < b} ×ˢ Set.univ)) →
    (∀ q l, T.theory.poincare.onLabels (T.theory.poincare.pureTranslation q) l = l)

/-- Exclude the vanishing physical trace label. -/
def H3 : Prop :=
  ∀ {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) {order : ℕ → ℕ},
    T.Properties order → HasTranslationStressTensor T → HasCurvatureFieldContent T →
    (∀ (n : ℕ) (a : Fin n → T.Tag),
      (∃ f : Fin n → TestFunction, (∀ i, HasCompactSupport (f i : Spacetime → ℂ)) ∧
        T.theory.fields.vacuumExpectation (fun i => T.toLabel (a i).1 (a i).2) f ≠ 0) →
      ∃ (h : Fin n → ℝ) (b : ℝ), StrictMono h ∧ 0 < b ∧
        ContinuousOn (fun z : ℂ × Hierarchy.OPEPoints n =>
          T.continuation a (fun i => (time (z.2.ofLp i) : ℂ) + (h i : ℂ) * z.1)
            (Hierarchy.spatialPoints z.2))
          ({z : ℂ | 0 < z.im ∧ z.im < b} ×ˢ Set.univ)) →
    (∀ q l, T.theory.poincare.onLabels (T.theory.poincare.pureTranslation q) l = l) →
    T.toLabel 4 T.centeredTrace ≠ 0

/-- With a nonzero trace label, obtain a same-label two-point witness. -/
def H4 : Prop :=
  ∀ {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) {order : ℕ → ℕ},
    T.Properties order → HasTranslationStressTensor T → HasCurvatureFieldContent T →
    (∀ (n : ℕ) (a : Fin n → T.Tag),
      (∃ f : Fin n → TestFunction, (∀ i, HasCompactSupport (f i : Spacetime → ℂ)) ∧
        T.theory.fields.vacuumExpectation (fun i => T.toLabel (a i).1 (a i).2) f ≠ 0) →
      ∃ (h : Fin n → ℝ) (b : ℝ), StrictMono h ∧ 0 < b ∧
        ContinuousOn (fun z : ℂ × Hierarchy.OPEPoints n =>
          T.continuation a (fun i => (time (z.2.ofLp i) : ℂ) + (h i : ℂ) * z.1)
            (Hierarchy.spatialPoints z.2))
          ({z : ℂ | 0 < z.im ∧ z.im < b} ×ˢ Set.univ)) →
    (∀ q l, T.theory.poincare.onLabels (T.theory.poincare.pureTranslation q) l = l) →
    T.toLabel 4 T.centeredTrace ≠ 0 →
    ∃ f₁ f₂ : TestFunction, T.theory.fields.vacuumExpectation
      ![T.toLabel 4 T.centeredTrace, T.toLabel 4 T.centeredTrace] ![f₁, f₂] ≠ 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro strips fixLabels physical witness g C order T k _ _ _ _ hT hc hw hz
  have hs := strips T hT.reconstruction
  have hf := fixLabels T hT.reconstruction hT.ope hs
  have hn := physical T hT hw hc hs hf
  obtain ⟨f, f', h⟩ := witness T hT hw hc hs hf hn
  exact (h (hz f f')).elim

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
