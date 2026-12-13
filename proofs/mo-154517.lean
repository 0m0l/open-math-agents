import OMAStatements.S_mo_154517
import Mathlib

open MeasureTheory OMA.S_mo_154517
open scoped ENNReal

lemma OMA.P154517.third (k : ℕ) : (3 : ℝ≥0∞)⁻¹ * k = ENNReal.ofReal (k / 3) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast,
    show ENNReal.ofReal 3 = 3 by norm_num, ENNReal.div_eq_inv_mul]

lemma OMA.P154517.half_le (k : ℕ) :
    ENNReal.ofReal (1 / 2) ≤ (3 : ℝ≥0∞)⁻¹ * k ↔ (3 : ℝ) / 2 ≤ k := by
  rw [OMA.P154517.third, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  constructor <;> intro h <;> linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154517.main) := by
  intro h
  let μ : Measure ℝ := (3 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)
  have hμS : ∀ S : Set ℝ, MeasurableSet S →
      μ S = (3 : ℝ≥0∞)⁻¹ * (S.indicator 1 (0 : ℝ) + S.indicator 1 1 + S.indicator 1 2) := by
    intro S hS
    simp only [μ, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  have hP : IsProbabilityMeasure μ := by
    constructor
    rw [hμS _ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply]
    rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hintg : ∀ f : ℝ → ℝ, Integrable f μ := by
    intro f
    refine Integrable.smul_measure ?_ (by simp)
    refine ((integrable_dirac enorm_lt_top).add_measure
      (integrable_dirac enorm_lt_top)).add_measure (integrable_dirac enorm_lt_top)
  have hint : ∀ f : ℝ → ℝ, ∫ z, f z ∂μ = (f 0 + f 1 + f 2) / 3 := by
    intro f
    simp only [μ]
    rw [integral_smul_measure, integral_add_measure, integral_add_measure]
    · simp [integral_dirac]
      ring
    all_goals first
      | exact integrable_dirac enorm_lt_top
      | exact (integrable_dirac enorm_lt_top).add_measure (integrable_dirac enorm_lt_top)
  have hmedμ : ∀ r, IsMedian μ r ↔ r = 1 := by
    intro r
    unfold IsMedian
    rw [hμS _ measurableSet_Iic, hμS _ measurableSet_Ici]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hr
      rcases lt_or_gt_of_ne hr with hr | hr
      · have : (Set.Iic r).indicator (1 : ℝ → ℝ≥0∞) 1 + (Set.Iic r).indicator 1 2 = 0 := by
          simp [Set.indicator, show ¬ (1 : ℝ) ≤ r by linarith, show ¬ (2 : ℝ) ≤ r by linarith]
        have h0 : (Set.Iic r).indicator (1 : ℝ → ℝ≥0∞) 0 ≤ ((1 : ℕ) : ℝ≥0∞) := by
          simp only [Set.indicator]; split_ifs <;> simp
        have : (3 : ℝ≥0∞)⁻¹ * ((Set.Iic r).indicator 1 (0 : ℝ) + (Set.Iic r).indicator 1 1 +
            (Set.Iic r).indicator 1 2) ≤ (3 : ℝ≥0∞)⁻¹ * ((1 : ℕ) : ℝ≥0∞) := by
          rw [add_assoc, this, add_zero]
          gcongr
        have := (OMA.P154517.half_le 1).1 (h1.trans this)
        norm_num at this
      · have : (Set.Ici r).indicator (1 : ℝ → ℝ≥0∞) 0 + (Set.Ici r).indicator 1 1 = 0 := by
          simp [Set.indicator, show ¬ r ≤ (1 : ℝ) by linarith, show ¬ r ≤ (0 : ℝ) by linarith]
        have h0 : (Set.Ici r).indicator (1 : ℝ → ℝ≥0∞) 2 ≤ ((1 : ℕ) : ℝ≥0∞) := by
          simp only [Set.indicator]; split_ifs <;> simp
        have : (3 : ℝ≥0∞)⁻¹ * ((Set.Ici r).indicator 1 (0 : ℝ) + (Set.Ici r).indicator 1 1 +
            (Set.Ici r).indicator 1 2) ≤ (3 : ℝ≥0∞)⁻¹ * ((1 : ℕ) : ℝ≥0∞) := by
          rw [this, zero_add]
          gcongr
        have := (OMA.P154517.half_le 1).1 (h2.trans this)
        norm_num at this
    · rintro rfl
      have e1 : (Set.Iic (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) 0 + (Set.Iic (1 : ℝ)).indicator 1 1 +
          (Set.Iic (1 : ℝ)).indicator 1 2 = ((2 : ℕ) : ℝ≥0∞) := by
        simp [Set.indicator]
        norm_num
      have e2 : (Set.Ici (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) 0 + (Set.Ici (1 : ℝ)).indicator 1 1 +
          (Set.Ici (1 : ℝ)).indicator 1 2 = ((2 : ℕ) : ℝ≥0∞) := by
        simp [Set.indicator]
        norm_num
      rw [e1, e2, OMA.P154517.half_le]
      norm_num
  have hmedν : ∀ r, IsMedian (Measure.dirac (1 : ℝ)) r ↔ r = 1 := by
    intro r
    unfold IsMedian
    rw [Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Ici]
    simp only [Set.indicator, Set.mem_Iic, Set.mem_Ici, Pi.one_apply]
    constructor
    · rintro ⟨h1, h2⟩
      split_ifs at h1 h2 with ha hb
      · linarith
      all_goals simp at h1 h2
    · rintro rfl
      simp
  have key := h 1 one_pos μ (Measure.dirac 1) hP inferInstance
    (by
      rw [ae_iff, hμS {z : ℝ | ¬ 0 ≤ z} (measurableSet_le measurable_const measurable_id).compl]
      simp [Set.indicator])
    (by
      exact (ae_dirac_iff (p := fun z : ℝ => 0 ≤ z)
        (measurableSet_le measurable_const measurable_id)).2 (by norm_num))
    (hintg _) (integrable_dirac enorm_lt_top)
    (by rw [hint, integral_dirac]; norm_num)
    ⟨1, hmedμ, hmedν⟩ (1 / 2) (by norm_num)
  unfold expectedPopulation at key
  rw [hint, integral_dirac] at key
  norm_num at key
