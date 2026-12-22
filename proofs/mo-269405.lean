import OMAStatements.S_mo_269405
import Mathlib

namespace OMA.P269405

open OMA.S_mo_269405 Real Finset

theorem fanti (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Antitone (fun i : ℕ => x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)) := by
  apply antitone_nat_of_succ_le
  intro i
  have hf : ((2 * (i + 1) + 1).factorial : ℝ) =
      (2 * i + 1).factorial * ((2 * i + 2) * (2 * i + 3)) := by
    have : 2 * (i + 1) + 1 = (2 * i + 1) + 1 + 1 := by ring
    rw [this, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hx2 : x ^ (2 * (i + 1) + 1) = x ^ (2 * i + 1) * x ^ 2 := by ring
  rw [hf, hx2, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : x ^ 2 ≤ 1 := by nlinarith
  have hP : 0 ≤ x ^ (2 * i + 1) * ((2 * i + 1).factorial : ℝ) := by positivity
  have hF : (1 : ℝ) ≤ (2 * i + 2) * (2 * i + 3) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq hP, mul_le_mul_of_nonneg_left hF hP]

theorem tend (x : ℝ) : Filter.Tendsto (fun n => ∑ i ∈ range n,
    (-1) ^ i * (x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ))) Filter.atTop (nhds (sin x)) := by
  have := (Real.hasSum_sin x).tendsto_sum_nat
  simpa [mul_div_assoc] using this

theorem sin_lo (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    ∑ i ∈ range (2 * k), (-1) ^ i * (x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)) ≤ sin x :=
  (fanti x h0 h1).alternating_series_le_tendsto (tend x) k

theorem sin_hi (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    sin x ≤ ∑ i ∈ range (2 * k + 1), (-1) ^ i * (x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)) :=
  (fanti x h0 h1).tendsto_le_alternating_series (tend x) k

noncomputable def SL (x : ℝ) : ℝ := x ^ 1 / 1 - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 + x ^ 17 / 355687428096000 - x ^ 19 / 121645100408832000 + x ^ 21 / 51090942171709440000 - x ^ 23 / 25852016738884976640000

noncomputable def UU (x : ℝ) : ℝ := (1 : ℝ) * x ^ 0 + (1 / 6 : ℝ) * x ^ 2 + (7 / 360 : ℝ) * x ^ 4 + (31 / 15120 : ℝ) * x ^ 6 + (127 / 604800 : ℝ) * x ^ 8 + (73 / 3421440 : ℝ) * x ^ 10 + (1414477 / 653837184000 : ℝ) * x ^ 12 + (8191 / 37362124800 : ℝ) * x ^ 14 + (16931177 / 762187345920000 : ℝ) * x ^ 16 + (5749691557 / 2554547108585472000 : ℝ) * x ^ 18 + (91546277357 / 401428831349145600000 : ℝ) * x ^ 20 + (3 / 100000000000 : ℝ) * x ^ 22

noncomputable def WW (x : ℝ) : ℝ := (77492856278503 / 11241310618137600000000000 : ℝ) * x ^ 0 + (-7697416478796850973 / 2205500178036124569600000000000 : ℝ) * x ^ 2 + (125308744627469767823 / 595485048069753633792000000000000 : ℝ) * x ^ 4 + (-145539636460785277 / 27067502184988801536000000000000 : ℝ) * x ^ 6 + (8101859608267858577 / 104805368460276639547392000000000000 : ℝ) * x ^ 8 + (-194996321009533168897 / 272112847565954620497592320000000000000 : ℝ) * x ^ 10 + (129661310086639043 / 27887341520734479740436480000000000000 : ℝ) * x ^ 12 + (-7788784837749823909 / 348984727003336800788162150400000000000000 : ℝ) * x ^ 14 + (212856286658498401049 / 2579695102008665631426094615756800000000000000 : ℝ) * x ^ 16 + (-2499647066244530513 / 10318780408034662525704378463027200000000000000 : ℝ) * x ^ 18 + (93783490351922347 / 162152263554830411118211661561856000000000000000 : ℝ) * x ^ 20 + (-1 / 861733891296165888000000000000000 : ℝ) * x ^ 22

theorem SL_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : SL x ≤ sin x := by
  have h := sin_lo x h0 h1 6
  have e : (∑ i ∈ range (2 * 6), (-1) ^ i * (x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ))) = SL x := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    unfold SL
    norm_num
    ring
  linarith

theorem ident (x : ℝ) : UU x * SL x - x = x ^ 23 * WW x := by
  unfold UU SL WW
  ring

theorem WW_nonneg (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ WW x := by
  have hp : ∀ n : ℕ, 0 ≤ x ^ n ∧ x ^ n ≤ 1 := fun n => ⟨pow_nonneg h0 n, pow_le_one₀ h0 h1⟩
  unfold WW
  norm_num
  linarith [(hp 2).1, (hp 2).2, (hp 4).1, (hp 4).2, (hp 6).1, (hp 6).2, (hp 8).1, (hp 8).2, (hp 10).1, (hp 10).2, (hp 12).1, (hp 12).2, (hp 14).1, (hp 14).2, (hp 16).1, (hp 16).2, (hp 18).1, (hp 18).2, (hp 20).1, (hp 20).2, (hp 22).1, (hp 22).2]

theorem UU_pos (x : ℝ) : 0 < UU x := by
  unfold UU
  positivity

theorem key (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ UU x * sin x := by
  have h1' := ident x
  have h2 := WW_nonneg x h0 h1
  have h3 : 0 ≤ x ^ 23 * WW x := mul_nonneg (pow_nonneg h0 _) h2
  have h4 := SL_le x h0 h1
  have h5 := UU_pos x
  nlinarith [mul_le_mul_of_nonneg_left h4 h5.le]

noncomputable def f (x : ℝ) : ℝ := x ^ 2 * (π - x) / (π * sin x)

noncomputable def g (x : ℝ) : ℝ := x * (π - x) * UU x / π

theorem f_le_g (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : f x ≤ g x := by
  obtain ⟨h0, h1⟩ := hx
  rcases h0.eq_or_lt with h | h
  · subst h; simp [f, g]
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h (by linarith [pi_gt_three])
  have hpi := pi_pos
  have hk := key x h0 h1
  have hpx : 0 ≤ x * (π - x) := mul_nonneg h0 (by linarith [pi_gt_three])
  unfold f g
  rw [div_le_div_iff₀ (by positivity) hpi]
  have := mul_le_mul_of_nonneg_left hk hpx
  nlinarith [this]

theorem f_nonneg (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ f x := by
  obtain ⟨h0, h1⟩ := hx
  rcases h0.eq_or_lt with h | h
  · subst h; simp [f]
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h (by linarith [pi_gt_three])
  unfold f
  have : 0 ≤ π - x := by linarith [pi_gt_three]
  positivity

theorem g_cont : Continuous g := by
  unfold g UU
  fun_prop

def bq : ℕ → ℚ
  | 0 => (1 : ℚ)
  | 1 => (1 / 6 : ℚ)
  | 2 => (7 / 360 : ℚ)
  | 3 => (31 / 15120 : ℚ)
  | 4 => (127 / 604800 : ℚ)
  | 5 => (73 / 3421440 : ℚ)
  | 6 => (1414477 / 653837184000 : ℚ)
  | 7 => (8191 / 37362124800 : ℚ)
  | 8 => (16931177 / 762187345920000 : ℚ)
  | 9 => (5749691557 / 2554547108585472000 : ℚ)
  | 10 => (91546277357 / 401428831349145600000 : ℚ)
  | 11 => (3 / 100000000000 : ℚ)
  | _ => 0

theorem UU_sum (x : ℝ) : UU x = ∑ k ∈ range 12, (bq k : ℝ) * x ^ (2 * k) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bq]
  unfold UU
  push_cast
  ring

theorem g_sum (x : ℝ) : g x = ∑ k ∈ range 12,
    ((bq k : ℝ) * x ^ (2 * k + 1) - (bq k : ℝ) / π * x ^ (2 * k + 2)) := by
  unfold g
  rw [UU_sum, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  have := pi_pos
  field_simp
  ring

theorem int_g : ∫ x in (0 : ℝ)..1, g x = ∑ k ∈ range 12,
    ((bq k : ℝ) / (2 * k + 2) - (bq k : ℝ) / π / (2 * k + 3)) := by
  simp_rw [g_sum]
  rw [intervalIntegral.integral_finsetSum (fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  push_cast
  norm_num
  ring

theorem disproof_main : ¬ (relativeError ≤ 3 * 10 ^ (-10 : ℤ)) := by
  have hpl := pi_gt_d20
  have hph := pi_lt_d20
  -- integral upper bound
  have hfi : IntervalIntegrable f MeasureTheory.volume 0 1 := by
    apply (g_cont.intervalIntegrable 0 1).mono_fun
    · have hm : Measurable f := by unfold f; fun_prop
      exact hm.aestronglyMeasurable
    · rw [Set.uIoc_of_le zero_le_one]
      refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall ?_)
      intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      show ‖f x‖ ≤ ‖g x‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (f_nonneg x hx'),
        abs_of_nonneg (le_trans (f_nonneg x hx') (f_le_g x hx'))]
      exact f_le_g x hx'
  have hI : integralValue ≤ ∫ x in (0 : ℝ)..1, g x := by
    unfold integralValue
    exact intervalIntegral.integral_mono_on zero_le_one hfi (g_cont.intervalIntegrable 0 1)
      (fun x hx => f_le_g x hx)
  rw [int_g] at hI
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bq] at hI
  push_cast at hI
  have hpl' : (314159265358979323846 / 100000000000000000000 : ℝ) < π := by
    have := hpl; norm_num at this ⊢; linarith
  have hph' : π < (314159265358979323847 / 100000000000000000000 : ℝ) := by
    have := hph; norm_num at this ⊢; linarith
  have hAB : integralValue ≤ (526616557906523720702870477 / 965938125433881600000000000 : ℝ)
      - (195999588513298196950972169347 / 530168312027914560000000000000 : ℝ) / π := by
    refine le_trans hI (le_of_eq ?_)
    ring
  have hBp : (195999588513298196950972169347 / 530168312027914560000000000000 : ℝ) /
      (314159265358979323847 / 100000000000000000000 : ℝ) <
      (195999588513298196950972169347 / 530168312027914560000000000000 : ℝ) / π :=
    div_lt_div_of_pos_left (by norm_num) pi_pos hph'
  have hq1 : (2042035224833365604999 / 2300000000000000000000 : ℝ) ≤ 13 * π / 46 := by
    linarith
  have hq2 : 6 * π / 53 ≤ (942477796076937971541 / 2650000000000000000000 : ℝ) := by
    linarith
  have hs1 : sin (2042035224833365604999 / 2300000000000000000000 : ℝ) ≤ sin (13 * π / 46) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [pi_pos]
    · linarith [pi_pos]
    · exact hq1
  have hs2 : sin (6 * π / 53) ≤ sin (942477796076937971541 / 2650000000000000000000 : ℝ) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [pi_pos]
    · linarith [pi_pos]
    · exact hq2
  have hl1 := sin_lo (2042035224833365604999 / 2300000000000000000000 : ℝ) (by norm_num) (by norm_num) 4
  have hu2 := sin_hi (942477796076937971541 / 2650000000000000000000 : ℝ) (by norm_num) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hl1 hu2
  norm_num at hl1 hu2
  have hc : comparisonValue = sin (13 * π / 46) - sin (6 * π / 53) := rfl
  have h3 : (3 : ℝ) * 10 ^ (-10 : ℤ) = 3 / 10000000000 := by norm_num
  intro hle
  unfold relativeError at hle
  rw [h3] at hle
  have hcpos : 0 < comparisonValue := by rw [hc]; linarith
  have hlt : integralValue < comparisonValue * (1 - 3 / 10000000000) := by
    rw [hc]; linarith
  rw [abs_of_neg (by linarith), abs_of_pos hcpos, div_le_iff₀ hcpos] at hle
  linarith

end OMA.P269405

open scoped Interval in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269405.main) := OMA.P269405.disproof_main
