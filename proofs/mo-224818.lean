import OMAStatements.S_mo_224818
import Mathlib
open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_224818.main := by
  intro n μ hp g hex hg hgi
  constructor
  · rintro ⟨ρ, r, hr, hr1, hf, hs, h⟩
    have hsecond : ρ.map Prod.snd = μ := by
      calc
        ρ.map Prod.snd = (ρ.map Prod.swap).map Prod.fst := by
          rw [Measure.map_map measurable_fst measurable_swap]
          rfl
        _ = μ := by rw [hs, hf]
    have hi : (∫ z, g z.2 ∂ρ) = ∫ x, g x ∂μ := by
      rw [← hsecond, integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
    have hu := h Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ, one_mul, Measure.restrict_univ] at hu
    rw [hi] at hu
    nlinarith
  · intro hz
    let d : Measure ((Fin n → ℝ) × (Fin n → ℝ)) := μ.map (fun x => (x,x))
    have hm : Measurable (fun x : Fin n → ℝ => (x,x)) := measurable_id.prodMk measurable_id
    let p := μ.prod μ
    let c : ℝ≥0∞ := 1 / 2
    refine ⟨c • d + c • p, 1/2, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul]
      have hdm : d.map Prod.fst = μ := by
        change (μ.map (fun x => (x,x))).map Prod.fst = μ
        rw [Measure.map_map measurable_fst hm]
        exact Measure.map_id
      rw [hdm]
      simp only [p, Measure.map_fst_prod, measure_univ, one_smul, c, one_div, ← add_smul]
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul]
    · rw [Measure.map_add _ _ measurable_swap, Measure.map_smul, Measure.map_smul]
      have hdm : d.map Prod.swap = d := by
        change (μ.map (fun x => (x,x))).map Prod.swap = μ.map (fun x => (x,x))
        rw [Measure.map_map measurable_swap hm]
        rfl
      rw [hdm]
      simp [p, Measure.prod_swap]
    · intro s hs
      have hfun : (fun x => s.indicator (fun _ => (1:ℝ)) x * g x) = s.indicator g := by
        funext x
        by_cases hx : x ∈ s <;> simp [hx]
      have hfm : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => s.indicator (fun _ => (1:ℝ)) z.1 * g z.2) :=
        ((measurable_const.indicator hs).comp measurable_fst).mul (hg.comp measurable_snd)
      have hd : Integrable (fun z => s.indicator (fun _ => (1:ℝ)) z.1 * g z.2) d := by
        dsimp only [d]
        rw [integrable_map_measure hfm.aestronglyMeasurable hm.aemeasurable]
        · change Integrable (fun x => s.indicator (fun _ => (1:ℝ)) x * g x) μ
          rw [hfun]
          exact hgi.indicator hs
      have hp' : Integrable (fun z => s.indicator (fun _ => (1:ℝ)) z.1 * g z.2) p := by
        exact ((integrable_const (1:ℝ) : Integrable (fun _ : Fin n → ℝ => (1:ℝ)) μ).indicator hs).mul_prod hgi
      rw [integral_add_measure (hd.smul_measure (by simp [c])) (hp'.smul_measure (by simp [c]))]
      simp only [integral_smul_measure]
      have hdval : (∫ z, s.indicator (fun _ => (1:ℝ)) z.1 * g z.2 ∂d) = ∫ x in s, g x ∂μ := by
        dsimp only [d]
        rw [integral_map hm.aemeasurable hfm.aestronglyMeasurable]
        · change (∫ x, s.indicator (fun _ => (1:ℝ)) x * g x ∂μ) = _
          rw [hfun, integral_indicator hs]
      have hpval : (∫ z, s.indicator (fun _ => (1:ℝ)) z.1 * g z.2 ∂p) = 0 := by
        rw [show p = μ.prod μ from rfl, integral_prod_mul, hz, mul_zero]
      rw [hdval, hpval]
      norm_num [c]
