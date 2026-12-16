import OMAStatements.S_mo_453664
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.P_mo_453664

open MeasureTheory ProbabilityTheory

private lemma gaussianReal_Icc_lower (v : NNReal) (hv : 0 < (v : ℝ)) (a : ℝ) (ha : 0 ≤ a) :
    ENNReal.ofReal (gaussianPDFReal 0 v (a + 1)) ≤ gaussianReal 0 v (Set.Icc a (a + 1)) := by
  have hv0 : v ≠ 0 := by
    intro h
    rw [h] at hv
    simp at hv
  rw [gaussianReal_apply 0 hv0 (Set.Icc a (a + 1))]
  have hmono : ∀ x ∈ Set.Icc a (a + 1), gaussianPDF 0 v (a + 1) ≤ gaussianPDF 0 v x := by
    intro x hx
    simp only [gaussianPDF, gaussianPDFReal]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left
    · apply Real.exp_le_exp.mpr
      have hsq : x ^ 2 ≤ (a + 1) ^ 2 := by nlinarith [hx.1, hx.2, ha]
      have h2v : (0 : ℝ) < 2 * (v : ℝ) := by positivity
      have : -((a + 1) ^ 2) / (2 * (v : ℝ)) ≤ -(x ^ 2) / (2 * (v : ℝ)) := by
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h2v)
      simpa using this
    · positivity
  calc
    ENNReal.ofReal (gaussianPDFReal 0 v (a + 1))
        = gaussianPDF 0 v (a + 1) * volume (Set.Icc a (a + 1)) := by
            rw [Real.volume_Icc]
            have hsub : a + 1 - a = 1 := by ring
            rw [hsub, ENNReal.ofReal_one, mul_one]
            rfl
    _ = ∫⁻ _ in Set.Icc a (a + 1), gaussianPDF 0 v (a + 1) := by
            rw [setLIntegral_const]
    _ ≤ ∫⁻ x in Set.Icc a (a + 1), gaussianPDF 0 v x := by
            exact setLIntegral_mono' measurableSet_Icc hmono

end OMA.P_mo_453664

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453664.main) := by
  open MeasureTheory ProbabilityTheory in
  rintro ⟨R, hRpos, hbound⟩
  set R' : ℝ := max R 1
  have hR'ge1 : 1 ≤ R' := le_max_right R 1
  have hR'geR : R ≤ R' := le_max_left R 1
  have hR'pos : 0 < R' := by linarith
  set t₁ : ℝ := 2 * R'
  set t₂ : ℝ := 2 * R' + 1
  set g₁ : ℝ := 2 * R'
  set g₂ : ℝ := 22 * R'
  have ht₁ : R < t₁ := by linarith
  have ht₁₂ : t₁ < t₂ := by linarith
  have hg₁ : R < g₁ := by linarith
  have hg₁₂ : g₁ < g₂ := by linarith
  have h := hbound t₁ t₂ g₁ g₂ ht₁ ht₁₂ hg₁ hg₁₂
  set v₁ : NNReal := Real.toNNReal t₁
  set v₂ : NNReal := Real.toNNReal (t₂ - t₁)
  have hv₁_val : (v₁ : ℝ) = 2 * R' := by
    simp [v₁, t₁, show (0 : ℝ) ≤ 2 * R' by linarith]
  have hv₂_val : (v₂ : ℝ) = 1 := by
    have hsub : t₂ - t₁ = 1 := by simp [t₁, t₂]
    simp [v₂, hsub]
  have hv₁_pos : 0 < (v₁ : ℝ) := by rw [hv₁_val]; linarith
  have hv₂_pos : 0 < (v₂ : ℝ) := by rw [hv₂_val]; norm_num
  have hA : ENNReal.ofReal (gaussianPDFReal 0 v₁ (g₂ + 1)) ≤
      gaussianReal 0 v₁ (Set.Icc g₂ (g₂ + 1)) :=
    OMA.P_mo_453664.gaussianReal_Icc_lower v₁ hv₁_pos g₂ (by linarith)
  have hB : ENNReal.ofReal (gaussianPDFReal 0 v₂ 1) ≤
      gaussianReal 0 v₂ (Set.Icc 0 1) := by
    simpa using OMA.P_mo_453664.gaussianReal_Icc_lower v₂ hv₂_pos 0 le_rfl
  have hsub : Set.Icc g₂ (g₂ + 1) ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      {p : ℝ × ℝ | g₁ ≤ p.1 ∧ g₂ ≤ p.1 + p.2} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨by linarith [hx.1], by linarith [hx.1, hy.1]⟩
  have hmeas_le :
      ENNReal.ofReal (gaussianPDFReal 0 v₁ (g₂ + 1) * gaussianPDFReal 0 v₂ 1) ≤
      ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂))
        {p : ℝ × ℝ | g₁ ≤ p.1 ∧ g₂ ≤ p.1 + p.2} := by
    rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v₁ (g₂ + 1))]
    calc
      ENNReal.ofReal (gaussianPDFReal 0 v₁ (g₂ + 1)) *
          ENNReal.ofReal (gaussianPDFReal 0 v₂ 1)
          ≤ gaussianReal 0 v₁ (Set.Icc g₂ (g₂ + 1)) *
              gaussianReal 0 v₂ (Set.Icc 0 1) := mul_le_mul' hA hB
      _ = ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂))
            (Set.Icc g₂ (g₂ + 1) ×ˢ Set.Icc 0 1) := by
            rw [Measure.prod_prod]
      _ ≤ ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂))
            {p : ℝ × ℝ | g₁ ≤ p.1 ∧ g₂ ≤ p.1 + p.2} := measure_mono hsub
  have hreal_le :
      gaussianPDFReal 0 v₁ (g₂ + 1) * gaussianPDFReal 0 v₂ 1 ≤
      (((gaussianReal 0 v₁).prod (gaussianReal 0 v₂))
        {p : ℝ × ℝ | g₁ ≤ p.1 ∧ g₂ ≤ p.1 + p.2}).toReal := by
    have hnn : 0 ≤ gaussianPDFReal 0 v₁ (g₂ + 1) * gaussianPDFReal 0 v₂ 1 :=
      mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
    have hfin : ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂))
        {p : ℝ × ℝ | g₁ ≤ p.1 ∧ g₂ ≤ p.1 + p.2} ≠ ⊤ := measure_ne_top _ _
    have := ENNReal.toReal_mono hfin hmeas_le
    rwa [ENNReal.toReal_ofReal hnn] at this
  have hcomb :
      gaussianPDFReal 0 v₁ (g₂ + 1) * gaussianPDFReal 0 v₂ 1 ≤
      (2 * Real.pi) ^ (-(1 : ℝ)) *
        (t₁ * (t₂ - t₁)) ^ (-(1 / 2 : ℝ)) *
        ((t₁ / g₁) * ((t₂ - t₁) / (g₂ - g₁)))⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * (g₁ ^ 2 / t₁ + (g₂ - g₁) ^ 2 / (t₂ - t₁))) :=
    le_trans hreal_le h
  have hpi : 0 < 2 * Real.pi := by positivity
  have h2R' : 0 < 2 * R' := by linarith
  have hlhs_eq :
      gaussianPDFReal 0 v₁ (g₂ + 1) * gaussianPDFReal 0 v₂ 1 =
      (2 * Real.pi)⁻¹ * (Real.sqrt (2 * R'))⁻¹ *
        Real.exp (-((22 * R' + 1) ^ 2) / (4 * R') - 1 / 2) := by
    simp only [gaussianPDFReal, hv₁_val, hv₂_val, g₂, sub_zero, mul_one]
    rw [Real.sqrt_mul (le_of_lt hpi), mul_inv]
    have hmul_eq :
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * R'))⁻¹ *
          Real.exp (-((22 * R' + 1) ^ 2) / (2 * (2 * R'))) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 ^ 2) / 2)) =
        ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.sqrt (2 * R'))⁻¹ *
          (Real.exp (-((22 * R' + 1) ^ 2) / (4 * R')) * Real.exp (-(1 / 2))) := by
      have harg1 : -((22 * R' + 1) ^ 2) / (2 * (2 * R')) = -((22 * R' + 1) ^ 2) / (4 * R') := by
        ring
      have harg2 : -(1 ^ 2 : ℝ) / 2 = -(1 / 2 : ℝ) := by norm_num
      rw [harg1, harg2]
      ring
    rw [hmul_eq, ← mul_inv, Real.mul_self_sqrt (le_of_lt hpi), ← Real.exp_add]
    ring_nf
  have hrhs_eq :
      (2 * Real.pi) ^ (-(1 : ℝ)) *
        (t₁ * (t₂ - t₁)) ^ (-(1 / 2 : ℝ)) *
        ((t₁ / g₁) * ((t₂ - t₁) / (g₂ - g₁)))⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * (g₁ ^ 2 / t₁ + (g₂ - g₁) ^ 2 / (t₂ - t₁))) =
      (2 * Real.pi)⁻¹ * (Real.sqrt (2 * R'))⁻¹ *
        ((20 * R') * Real.exp (-R' - 200 * R' ^ 2)) := by
    have h1 : (2 * Real.pi) ^ (-(1 : ℝ)) = (2 * Real.pi)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hpi), Real.rpow_one]
    have h2 : (t₁ * (t₂ - t₁)) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * R'))⁻¹ := by
      have hprod : t₁ * (t₂ - t₁) = 2 * R' := by simp [t₁, t₂]
      rw [hprod, Real.rpow_neg (le_of_lt h2R'), ← Real.sqrt_eq_rpow]
    have h3 : ((t₁ / g₁) * ((t₂ - t₁) / (g₂ - g₁)))⁻¹ = 20 * R' := by
      have hne : 2 * R' ≠ 0 := by linarith
      have hne2 : 20 * R' ≠ 0 := by linarith
      simp only [t₁, t₂, g₁, g₂]
      field_simp [hne, hne2]
      ring
    have h4 : -(1 / 2 : ℝ) * (g₁ ^ 2 / t₁ + (g₂ - g₁) ^ 2 / (t₂ - t₁)) = -R' - 200 * R' ^ 2 := by
      have hne : 2 * R' ≠ 0 := by linarith
      simp only [t₁, t₂, g₁, g₂]
      field_simp [hne]
      ring
    rw [h1, h2, h3, h4]
    ring
  rw [hlhs_eq, hrhs_eq] at hcomb
  have hfac : 0 < (2 * Real.pi)⁻¹ * (Real.sqrt (2 * R'))⁻¹ := by positivity
  have hexp_le :
      Real.exp (-((22 * R' + 1) ^ 2) / (4 * R') - 1 / 2) ≤
      (20 * R') * Real.exp (-R' - 200 * R' ^ 2) :=
    le_of_mul_le_mul_left hcomb hfac
  have hlin : 20 * R' < Real.exp (20 * R') := by
    have := Real.add_one_le_exp (20 * R')
    linarith
  have hexp_lt :
      Real.exp (-((22 * R' + 1) ^ 2) / (4 * R') - 1 / 2) <
      Real.exp (20 * R' - R' - 200 * R' ^ 2) := by
    calc
      Real.exp (-((22 * R' + 1) ^ 2) / (4 * R') - 1 / 2)
          ≤ (20 * R') * Real.exp (-R' - 200 * R' ^ 2) := hexp_le
      _ < Real.exp (20 * R') * Real.exp (-R' - 200 * R' ^ 2) := by
            exact mul_lt_mul_of_pos_right hlin (Real.exp_pos _)
      _ = Real.exp (20 * R' - R' - 200 * R' ^ 2) := by
            rw [← Real.exp_add]; ring_nf
  have harg : -((22 * R' + 1) ^ 2) / (4 * R') - 1 / 2 < 20 * R' - R' - 200 * R' ^ 2 :=
    Real.exp_lt_exp.mp hexp_lt
  have hmul : -((22 * R' + 1) ^ 2) - 2 * R' < 4 * R' * (20 * R' - R' - 200 * R' ^ 2) := by
    have h4R' : 0 < 4 * R' := by linarith
    have := mul_lt_mul_of_pos_left harg h4R'
    have hdiv : 4 * R' * (-((22 * R' + 1) ^ 2) / (4 * R') - 1 / 2) =
        -((22 * R' + 1) ^ 2) - 2 * R' := by
      field_simp [show (4 * R' : ℝ) ≠ 0 by linarith]
      ring
    linarith
  nlinarith [hR'ge1]
