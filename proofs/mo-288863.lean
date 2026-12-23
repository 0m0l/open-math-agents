import OMAStatements.S_mo_288863
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace ZeroDelayErasure
open OMA.S_mo_288863

private lemma hhalf : Real.negMulLog (1 / 2 : ℝ) = Real.log 2 / 2 := by
  rw [Real.negMulLog, one_div, Real.log_inv]; ring

private lemma erasure_information (p : Bit → ℝ) (hp : IsLaw p) :
    information halfErasure p = entropy p / 2 := by
  have hsum := hp.2; rw [Fin.sum_univ_two] at hsum
  have h0 : output halfErasure p none = 1 / 2 := by
    simp only [output, halfErasure, true_or, if_true, ← Finset.sum_mul, hp.2, one_mul]
  have h1 (y : Bit) : output halfErasure p (some y) = p y / 2 := by
    fin_cases y <;> norm_num [output, halfErasure, Fin.sum_univ_two, Option.some_ne_none] <;> ring
  have hrow (x : Bit) : entropy (halfErasure x) = Real.log 2 := by
    fin_cases x <;> norm_num [entropy, halfErasure, Fintype.sum_option, Fin.sum_univ_two,
      Option.some_ne_none, hhalf]
  have heta (x : ℝ) : Real.negMulLog (x / 2) = Real.negMulLog x / 2 + x * Real.log 2 / 2 := by
    by_cases hz : x = 0
    · simp [hz]
    · simp only [Real.negMulLog, Real.log_div hz (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hcond : (∑ x, p x * entropy (halfErasure x)) = Real.log 2 := by
    simp only [hrow, ← Finset.sum_mul, hp.2, one_mul]
  unfold information; rw [hcond]
  simp only [entropy, Fintype.sum_option, h0, h1, hhalf, Fin.sum_univ_two]
  rw [heta (p 0), heta (p 1)]
  linear_combination (Real.log 2 / 2) * hsum

private lemma entropy_upper (p : Bit → ℝ) (hp : IsLaw p) : entropy p ≤ Real.log 2 := by
  have hsum := hp.2; rw [Fin.sum_univ_two] at hsum
  have hm : (1 / 2 : ℝ) * p 0 + (1 / 2 : ℝ) * p 1 = 1 / 2 := by linarith only [hsum]
  have h := Real.concaveOn_negMulLog.2 (hp.1 0) (hp.1 1)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, hm, hhalf] at h
  simp only [entropy, Fin.sum_univ_two]
  linarith only [h]

private lemma erasure_exp (x : Bit) (f : Option Bit → ℝ) :
    (∑ y, halfErasure x y * f y) = (f none + f (some x)) / 2 := by
  fin_cases x <;>
    norm_num [halfErasure, Fintype.sum_option, Fin.sum_univ_two, Option.some_ne_none] <;> ring

end ZeroDelayErasure

open OMA.S_mo_288863 ZeroDelayErasure in
theorem OMA.solution : type_of% @OMA.S_mo_288863.main := by
  have hs : IsLaw source :=
    ⟨fun x => by fin_cases x <;> norm_num [source], by norm_num [source, Fin.sum_univ_two]⟩
  have hu : IsLaw uniform := ⟨fun _ => by norm_num [uniform], by norm_num [uniform, Fin.sum_univ_two]⟩
  refine ⟨hs, hu, fun x => ⟨⟨fun y => by by_cases h : x = y <;> norm_num [noiseless, h],
      by fin_cases x <;> norm_num [noiseless, Fin.sum_univ_two]⟩,
    ⟨fun y => by by_cases h : y = none ∨ y = some x <;> norm_num [halfErasure, h],
      by fin_cases x <;> norm_num [halfErasure, Fintype.sum_option, Fin.sum_univ_two, Option.some_ne_none]⟩⟩,
    ?_, fun x => by simp [squaredError], ?_, ?_, ?_, ?_⟩
  · have ho : output noiseless source = source :=
      funext fun y => by fin_cases y <;> norm_num [output, noiseless, Fin.sum_univ_two]
    have hr (x : Bit) : entropy (noiseless x) = 0 := by
      fin_cases x <;> norm_num [entropy, noiseless, Fin.sum_univ_two, Real.negMulLog]
    simp [information, ho, hr]
  · have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (1 : ℝ) / 2)
      rw [one_div, Real.log_inv] at h; linarith only [h]
    have h15 : -Real.log (15 / 16 : ℝ) ≤ 1 / 15 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (16 : ℝ) / 15)
      rw [show (16 / 15 : ℝ) = (15 / 16 : ℝ)⁻¹ by norm_num, Real.log_inv] at h; linarith only [h]
    have h16 : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, one_div, Real.log_inv, Real.log_pow]; norm_num
    unfold entropy; norm_num [Fin.sum_univ_two, source, Real.negMulLog, h16]; linarith only [h2, h15]
  · rw [erasure_information uniform hu]; simp only [entropy, Fin.sum_univ_two, uniform, hhalf]; ring
  · intro p hp; rw [erasure_information p hp]; linarith only [entropy_upper p hp]
  · intro H _ history hh
    have hc : (∑ h, history h * (15 / 512 : ℝ)) = 15 / 512 := by rw [← Finset.sum_mul, hh.2, one_mul]
    have hd : (∑ x, source x * ∑ y, halfErasure x y *
        squaredError x (match y with | none => 1 / 16 | some x => x.val)) = 15 / 512 := by
      simp only [erasure_exp, Fin.sum_univ_two]; norm_num [source, squaredError]
    refine ⟨fun e d => ?_,
      ⟨fun _ x => x, fun _ y => match y with | none => 1 / 16 | some x => x.val,
        by simpa only [risk, hd] using hc⟩, by norm_num⟩
    rw [← hc]
    refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (hh.1 h)
    simp only [erasure_exp, Fin.sum_univ_two]; norm_num [source, squaredError]
    nlinarith only [sq_nonneg (d h none - 1 / 16), sq_nonneg (d h (some (e h 0))),
      sq_nonneg (1 - d h (some (e h 1)))]
