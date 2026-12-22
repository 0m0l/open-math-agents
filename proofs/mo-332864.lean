import OMAStatements.S_mo_332864
import Mathlib

namespace OMA.P332

open Polynomial Finset

theorem faul_real (n p : ℕ) :
    (∑ k ∈ range n, (k : ℝ) ^ p) =
      ∑ i ∈ range (p + 1), (bernoulli i : ℝ) * ((p + 1).choose i : ℝ) / ((p : ℝ) + 1)
        * (n : ℝ) ^ (p + 1 - i) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (sum_range_pow n p)
  push_cast at h
  rw [h]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem key (p : ℕ) :
    ∑ i ∈ range (p + 1), (bernoulli i : ℝ) * ((p + 1).choose i : ℝ) / ((p : ℝ) + 1)
        * (1 / (((p + 1 - i : ℕ) : ℝ) + 1)) = -(bernoulli (p + 1) : ℝ) / ((p : ℝ) + 1) := by
  have hb := congrArg (fun x : ℚ => (x : ℝ)) (sum_bernoulli (p + 2))
  simp only [show p + 2 ≠ 1 by omega, if_false] at hb
  push_cast at hb
  rw [sum_range_succ] at hb
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hp2 : (0 : ℝ) < (p : ℝ) + 2 := by positivity
  have hterm : ∀ i ∈ range (p + 1),
      (bernoulli i : ℝ) * ((p + 1).choose i : ℝ) / ((p : ℝ) + 1)
        * (1 / (((p + 1 - i : ℕ) : ℝ) + 1)) =
      (1 / (((p : ℝ) + 1) * ((p : ℝ) + 2))) * (((p + 2).choose i : ℝ) * (bernoulli i : ℝ)) := by
    intro i hi
    have hi' : i < p + 1 := mem_range.mp hi
    have hc := Nat.choose_mul_succ_eq (p + 1) i
    have hc' : ((p + 1).choose i : ℝ) * ((p : ℝ) + 2) =
        ((p + 2).choose i : ℝ) * (((p + 1 - i : ℕ) : ℝ) + 1) := by
      have : (p + 1 + 1 - i) = (p + 1 - i) + 1 := by omega
      rw [this] at hc
      exact_mod_cast hc
    have hpos : (0 : ℝ) < ((p + 1 - i : ℕ) : ℝ) + 1 := by positivity
    field_simp
    linear_combination (bernoulli i : ℝ) * hc'
  rw [sum_congr rfl hterm, ← mul_sum]
  have : ∑ i ∈ range (p + 1), ((p + 2).choose i : ℝ) * (bernoulli i : ℝ) =
      -((p : ℝ) + 2) * (bernoulli (p + 1) : ℝ) := by
    have hc : ((p + 2).choose (p + 1) : ℝ) = (p : ℝ) + 2 := by
      rw [show p + 2 = (p + 1) + 1 by omega, Nat.choose_succ_self_right]; push_cast; ring
    rw [hc] at hb
    linarith
  rw [this]
  field_simp

end OMA.P332

open Polynomial Finset in
theorem OMA.solution : type_of% @OMA.S_mo_332864.main := by
  intro p q hq
  set F : ℝ[X] := ∑ i ∈ range (p + 1),
      C ((bernoulli i : ℝ) * ((p + 1).choose i : ℝ) / ((p : ℝ) + 1)) * X ^ (p + 1 - i)
      - C ((0 : ℝ) ^ p) with hF
  have hFeval : ∀ x : ℝ, F.eval x = ∑ i ∈ range (p + 1),
      (bernoulli i : ℝ) * ((p + 1).choose i : ℝ) / ((p : ℝ) + 1) * x ^ (p + 1 - i)
      - (0 : ℝ) ^ p := by
    intro x
    rw [hF, eval_sub, eval_finsetSum]
    simp
  have hqF : q = F := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective
      (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ)) (fun a b h => by simpa using h))
    rintro x ⟨n, rfl⟩
    show _ = _
    rw [hq (n + 1) (by omega), hFeval, ← OMA.P332.faul_real, sum_range_succ',
      sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Nat.cast_zero]
    push_cast
    ring_nf
  rw [hqF]
  simp_rw [hFeval]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, intervalIntegral.integral_const,
      smul_eq_mul]
    have hk := OMA.P332.key p
    rw [hk]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [_root_.bernoulli_one, bernoulli'_one]; norm_num
    · rw [bernoulli_eq_bernoulli'_of_ne_one (by omega), zero_pow (by omega)]; ring
  · intro i _
    exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  · exact (continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (continuous_pow _))).intervalIntegrable _ _
  · exact intervalIntegrable_const
