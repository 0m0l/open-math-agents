import OMAStatements.S_mo_335432
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Tactic

open OMA.S_mo_335432 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_335432.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t a b p
    simp only [affineMonodromy, verticalFlow]
    congr 1
    ring
  · intro t p hy
    simp only [hypAreaDensity, verticalFlow, zpow_neg, Real.exp_neg]
    field_simp [ne_of_gt hy, Real.exp_ne_zero] <;> ring
  · intro X _ μ E t hpos hfin hnull ht
    rintro ⟨φ, himage, hscale⟩
    have hcompl : μ Eᶜ = μ Set.univ :=
      measure_of_measure_compl_eq_zero (by simpa only [compl_compl] using hnull)
    have hfactor : ENNReal.ofReal (Real.exp (-t)) < 1 :=
      ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    rw [himage, hcompl] at hscale
    have hlt : ENNReal.ofReal (Real.exp (-t)) * μ Set.univ < μ Set.univ := by
      rw [mul_comm]
      simpa only [mul_one] using ENNReal.mul_lt_mul_right (ne_of_gt hpos) hfin.ne hfactor
    exact hlt.ne hscale.symm
