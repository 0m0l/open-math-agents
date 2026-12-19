import OMAStatements.S_mo_82118
import Mathlib

open OMA.S_mo_82118

theorem mo82118_resp (second : Bool) (r γ : ℝ) (hr : 0 < r) (hγ : 0 < γ) (m : ℕ) :
    |response second r γ m| ≤ 1 := by
  unfold response
  split_ifs with h0 hs
  · simp
  · set z := Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ) with hz
    have hz0 : 0 < z := Real.exp_pos _
    have hz1 : z ≤ 1 := by
      rw [hz, Real.exp_le_one_iff]
      apply div_nonpos_of_nonpos_of_nonneg _ hγ.le
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (((m : ℝ) + 1) / m * r) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      linarith
    have hw0 : 0 ≤ (m : ℝ) / ((m : ℝ) + 1) := by positivity
    have hw1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr h0
    have hzm : z ^ m = z ^ (m - 1) * z := by
      rw [← pow_succ]; congr 1; omega
    have hp0 : 0 ≤ z ^ (m - 1) := pow_nonneg hz0.le _
    have hp1 : z ^ (m - 1) ≤ 1 := pow_le_one₀ hz0.le hz1
    have hd0 : 0 ≤ z ^ (m - 1) - z ^ m := by
      rw [hzm]; nlinarith
    have hd1 : z ^ (m - 1) - z ^ m ≤ 1 := by
      rw [hzm]; nlinarith
    rw [abs_le]; constructor <;> nlinarith
  · set z := Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ) with hz
    have hz0 : 0 < z := Real.exp_pos _
    have hz1 : z ≤ 1 := by
      rw [hz, Real.exp_le_one_iff]
      apply div_nonpos_of_nonpos_of_nonneg _ hγ.le
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (((m : ℝ) + 1) / m * r) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      linarith
    have hw0 : 0 ≤ (m : ℝ) / ((m : ℝ) + 1) := by positivity
    have hw1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    rw [abs_le]; constructor <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_82118.main := by
  intro n p hp r γ hr hγ second A
  have hE : ∫ m, response second r γ m ∂(PMF.binomial p hp n).toMeasure =
      ∑ m, weight n p hp m * response second r γ m := by
    rw [PMF.integral_eq_sum]
    rfl
  refine ⟨hE, ?_⟩
  show |∫ m, response second r γ m ∂(PMF.binomial p hp n).toMeasure -
      ∑ m ∈ A, weight n p hp m * response second r γ m| ≤ ∑ m ∈ Aᶜ, weight n p hp m
  rw [hE, ← Finset.sum_add_sum_compl A, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  have hw : 0 ≤ weight n p hp m := ENNReal.toReal_nonneg
  rw [abs_mul, abs_of_nonneg hw]
  have := mo82118_resp second r γ hr hγ m
  nlinarith
