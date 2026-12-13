import OMAStatements.S_arxiv_2509_17590
import Mathlib

open MeasureTheory Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_17590.main := by
  intro Ω _ P _ X σ hX hσ hmgf a ha
  generalize σ ^ 2 = v at *
  have hr : Real.sqrt (2 / v) ^ 2 = 2 / v := Real.sq_sqrt (by positivity)
  have hr0 : 0 < Real.sqrt (2 / v) := Real.sqrt_pos.mpr (by positivity)
  generalize Real.sqrt (2 / v) = r at *
  obtain ⟨l, hldef⟩ : ∃ l : ℝ, l = a / v + r := ⟨_, rfl⟩
  have hl : 0 < l := by rw [hldef]; positivity
  have hav : 0 < a / v := by positivity
  have hrl : r ≤ l := by rw [hldef]; linarith
  have e3 : v * r ^ 2 = 2 := by rw [hr]; field_simp
  have e1 : l ^ 2 * v / 2 - l * a = v / 2 * (l - a / v) ^ 2 - a ^ 2 / (2 * v) := by
    field_simp
    ring
  have e2 : l - a / v = r := by rw [hldef]; ring
  rw [e2] at e1
  have hexpo : -(2 + l * a) + l ^ 2 * v / 2 = -1 + -(a ^ 2 / (2 * v)) := by
    have : v / 2 * r ^ 2 = 1 := by linarith
    linarith
  have hpt : ∀ x : ℝ, (max (x - a) 0) ^ 2 ≤
      4 / l ^ 2 * Real.exp (-(2 + l * a)) * Real.exp (l * x) := by
    intro x
    have hK : 0 ≤ 4 / l ^ 2 * Real.exp (-(2 + l * a)) * Real.exp (l * x) := by positivity
    rcases le_or_gt x a with hxa | hxa
    · rw [max_eq_right (by linarith)]
      simpa using hK
    · rw [max_eq_left (by linarith)]
      have hw : l * (x - a) / 2 ≤ Real.exp (l * (x - a) / 2 - 1) := by
        have := Real.add_one_le_exp (l * (x - a) / 2 - 1)
        linarith
      have hxa' : 0 < x - a := by linarith
      have hw0 : 0 ≤ l * (x - a) / 2 := by positivity
      have hsq : (l * (x - a) / 2) ^ 2 ≤ Real.exp (l * (x - a) / 2 - 1) ^ 2 :=
        pow_le_pow_left₀ hw0 hw 2
      have hE : Real.exp (l * (x - a) / 2 - 1) ^ 2 =
          Real.exp (-(2 + l * a)) * Real.exp (l * x) := by
        rw [← Real.exp_add, sq, ← Real.exp_add]
        congr 1
        ring
      rw [hE] at hsq
      have hxa2 : (x - a) ^ 2 = 4 / l ^ 2 * (l * (x - a) / 2) ^ 2 := by
        field_simp
        ring
      rw [hxa2]
      calc 4 / l ^ 2 * (l * (x - a) / 2) ^ 2
          ≤ 4 / l ^ 2 * (Real.exp (-(2 + l * a)) * Real.exp (l * x)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 4 / l ^ 2 * Real.exp (-(2 + l * a)) * Real.exp (l * x) := by ring
  have hK0 : 0 ≤ 4 / l ^ 2 * Real.exp (-(2 + l * a)) := by positivity
  have hfinal : 4 / l ^ 2 * Real.exp (-(2 + l * a)) * Real.exp (l ^ 2 * v / 2) ≤
      2 * v * Real.exp (-(a ^ 2 / (2 * v))) := by
    rw [mul_assoc, ← Real.exp_add, hexpo, Real.exp_add, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hrl2 : r ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hr0.le hrl 2
    have h2 : 4 / l ^ 2 ≤ 2 * v := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hrl2 hσ.le]
    have h3 : 0 ≤ 4 / l ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h3]
  calc ∫⁻ ω, ENNReal.ofReal ((max (X ω - a) 0) ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (4 / l ^ 2 * Real.exp (-(2 + l * a))) *
          ENNReal.ofReal (Real.exp (l * X ω)) ∂P := by
        apply lintegral_mono
        intro ω
        show ENNReal.ofReal ((max (X ω - a) 0) ^ 2) ≤
          ENNReal.ofReal (4 / l ^ 2 * Real.exp (-(2 + l * a))) * ENNReal.ofReal (Real.exp (l * X ω))
        rw [← ENNReal.ofReal_mul hK0]
        exact ENNReal.ofReal_le_ofReal (hpt (X ω))
    _ = ENNReal.ofReal (4 / l ^ 2 * Real.exp (-(2 + l * a))) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (l * X ω)) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (4 / l ^ 2 * Real.exp (-(2 + l * a))) *
          ENNReal.ofReal (Real.exp (l ^ 2 * v / 2)) :=
        mul_le_mul_right (hmgf l hl) _
    _ = ENNReal.ofReal (4 / l ^ 2 * Real.exp (-(2 + l * a)) * Real.exp (l ^ 2 * v / 2)) :=
        (ENNReal.ofReal_mul hK0).symm
    _ ≤ ENNReal.ofReal (2 * v * Real.exp (-(a ^ 2 / (2 * v)))) :=
        ENNReal.ofReal_le_ofReal hfinal
