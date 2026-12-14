import OMAStatements.S_mo_65973
import Mathlib
open OMA.S_mo_65973 MeasureTheory Set

private lemma low : (1/1000 : ℝ) < wilsonCCLower 1 1 10 := by
  norm_num [wilsonCCLower]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 101)
  nlinarith [le_max_right (0:ℝ) ((101 - 10 * Real.sqrt 101) / 202), sq_nonneg (Real.sqrt 101 - 10.0798)]

private lemma cov : wilsonCCCoverage 1 10 (1/1000) ≤ 999/1000 := by
  classical
  have h := not_le.mpr low
  norm_num [wilsonCCCoverage, Finset.sum_filter, Finset.sum_range_succ, h]
  split <;> norm_num

private lemma mass : 999/1000 < nominalConfidence 10 := by
  let s := Ioc (-10:ℝ) 10
  let f := fun x : ℝ => Real.exp (-(1/2:ℝ)*x^2)
  have hf : Integrable f := integrable_exp_neg_mul_sq (by norm_num)
  have ha := integral_add_compl (μ := volume) (s := s) measurableSet_Ioc hf
  have hb : (∫ x in sᶜ, f x) ≤ (1/10000:ℝ) * Real.sqrt (4*Real.pi) := by
    have hg := integrable_exp_neg_mul_sq (b := (1/4:ℝ)) (by norm_num)
    calc
      _ ≤ ∫ x in sᶜ, (1/10000:ℝ)*Real.exp (-(1/4:ℝ)*x^2) := by
        apply setIntegral_mono_on hf.integrableOn ((hg.const_mul _).integrableOn) measurableSet_Ioc.compl
        intro x hx
        have hx' : ¬ (-10 < x ∧ x ≤ 10) := hx
        have hs : 100 ≤ x^2 := by
          rcases le_or_gt x (-10) with h|h
          · nlinarith [sq_nonneg (x+10)]
          · have ht : 10 < x := lt_of_not_ge (fun ht => hx' ⟨h, ht⟩)
            nlinarith [sq_nonneg (x-10)]
        have he : Real.exp (-25) ≤ 1/10000 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          norm_num
          have hh := Real.add_one_le_exp (5:ℝ)
          have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) (by linarith : 6 ≤ Real.exp 5) 5
          rw [← Real.exp_nat_mul] at hp
          norm_num at hp ⊢
          have h2 := Real.add_one_le_exp (1:ℝ)
          have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith : 2 ≤ Real.exp 1) 25
          rw [← Real.exp_nat_mul] at h3
          norm_num at h3
          linarith
        calc
          f x ≤ Real.exp (-25 + -(1/4:ℝ)*x^2) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ _ := by rw [Real.exp_add]; gcongr
      _ ≤ ∫ x, (1/10000:ℝ)*Real.exp (-(1/4:ℝ)*x^2) := setIntegral_le_integral (hg.const_mul _) (by filter_upwards with x; positivity)
      _ = _ := by rw [integral_const_mul, integral_gaussian]; congr 2 <;> ring
  have ht : (∫ x, f x) = Real.sqrt (2*Real.pi) := by dsimp [f]; rw [integral_gaussian]; congr 1; ring
  rw [ht] at ha
  have hpos : 0 < Real.sqrt (2*Real.pi) := by positivity
  have hbound : Real.sqrt (4*Real.pi) ≤ 2 * Real.sqrt (2*Real.pi) := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 4*Real.pi), Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi), Real.sqrt_nonneg (4*Real.pi), sq_nonneg (Real.sqrt (4*Real.pi) - 2*Real.sqrt (2*Real.pi))]
  unfold nominalConfidence
  rw [intervalIntegral.integral_of_le (by norm_num), integral_const_mul, ← div_eq_inv_mul, lt_div_iff₀ hpos]
  change 999 / 1000 * _ < ∫ x in s, Real.exp (-x^2/2)
  have heq : (fun x : ℝ => Real.exp (-x^2/2)) = f := by funext x; dsimp [f]; congr 1; ring
  rw [heq]; linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65973.main) := by
  intro h
  exact (not_lt_of_ge ((h 1 (by decide) 10 (by norm_num) (1/1000) (by norm_num) (by norm_num)).trans cov)) mass
