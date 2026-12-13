import OMAStatements.S_arxiv_2012_05118
import Mathlib

namespace OMA.X2012

theorem log_bound (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1/4) :
    Real.log (1 + y) ≤ y - y^2/2 + y^3/3 - y^4/4 + y^5/(1-y) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -y)
    (by rw [abs_neg, abs_of_pos hy0]; linarith) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, abs_of_pos hy0,
    sub_neg_eq_add] at h
  have h2 := (abs_le.mp h).2
  norm_num at h2
  linarith

theorem step_ineq (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1/4) :
    Real.log (1 + y) ≤ y * (2 + y) / (2 * (1 + y)) := by
  have h1 := log_bound y hy0 hy1
  have e1 : y^5/(1-y) ≤ (4/3) * y^5 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_pos hy0 5]
  have h3 : y / 6 + 13 * y^2 / 6 + 8 * y^3 / 3 ≤ 1/3 := by nlinarith
  have e2 : y - y^2/2 + y^3/3 - y^4/4 + (4/3) * y^5 ≤ y * (2 + y) / (2 * (1 + y)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (le_of_lt (pow_pos hy0 3))]
  linarith

noncomputable def a (m : ℕ) : ℝ := (harmonic m : ℝ) - Real.log m - 1 / (2 * m)

theorem a_step (m : ℕ) (hm : 4 ≤ m) : a m ≤ a (m + 1) := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  unfold a
  rw [harmonic_succ]
  push_cast
  have hlog : Real.log ((m : ℝ) + 1) = Real.log m + Real.log (1 + 1 / m) := by
    rw [← Real.log_mul hm0.ne' (by positivity)]
    congr 1
    field_simp
  have hs := step_ineq (1 / (m : ℝ)) (by positivity)
    (by rw [div_le_div_iff₀ hm0 (by norm_num)]; linarith)
  have e : (1 / (m : ℝ)) * (2 + 1 / m) / (2 * (1 + 1 / m)) = 1 / (2 * m) + 1 / (2 * ((m : ℝ) + 1)) := by
    field_simp
    ring
  rw [e] at hs
  have e2 : ((m : ℝ) + 1)⁻¹ = 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) := by
    field_simp
    ring
  rw [hlog, e2]
  linarith

theorem a_mono (n : ℕ) (hn : 4 ≤ n) : ∀ k, a n ≤ a (n + k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc a n ≤ a (n + k) := ih
      _ ≤ a (n + k + 1) := a_step _ (by omega)
      _ = a (n + (k + 1)) := by rw [Nat.add_assoc]

theorem big (n : ℕ) (hn : 7 ≤ n) :
    ((n : ℝ) + 1) * ((harmonic (2 * n) : ℝ) - (harmonic (n + 1) : ℝ)) > ((n : ℝ) - 1) * Real.log 2 := by
  have hnR : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hA := a_mono (n + 1) (by omega) (n - 1)
  rw [show n + 1 + (n - 1) = 2 * n by omega] at hA
  unfold a at hA
  push_cast at hA
  set y : ℝ := 1 / (n : ℝ) with hy
  have hy0 : 0 < y := by positivity
  have hy7 : y ≤ 1 / 7 := by rw [hy, div_le_div_iff₀ hn0 (by norm_num)]; linarith
  have hlog1 : Real.log ((n : ℝ) + 1) = Real.log n + Real.log (1 + y) := by
    rw [← Real.log_mul hn0.ne' (by positivity)]
    congr 1
    rw [hy]
    field_simp
  have hlog2 : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log n := by
    rw [Real.log_mul (by norm_num) hn0.ne']
  set L := Real.log (1 + y) with hLdef
  have hL : L ≤ y - y^2/2 + y^3/3 := by
    have := log_bound y hy0 (by linarith)
    have e1 : y^5/(1-y) ≤ y^4/4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_pos hy0 4]
    linarith
  rw [hlog1, hlog2] at hA
  -- hA : H(n+1) - (log n + L) - 1/(2(n+1)) ≤ H(2n) - (log 2 + log n) - 1/(2(2n))
  have hD : (harmonic (2 * n) : ℝ) - (harmonic (n + 1) : ℝ) ≥
      Real.log 2 - L + 1 / (2 * (2 * (n : ℝ))) - 1 / (2 * ((n : ℝ) + 1)) := by
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hkey : ((n : ℝ) + 1) * (Real.log 2 - L + 1 / (2 * (2 * (n : ℝ))) - 1 / (2 * ((n : ℝ) + 1)))
      > ((n : ℝ) - 1) * Real.log 2 := by
    have hnL : ((n : ℝ) + 1) * L ≤ ((n : ℝ) + 1) * (y - y^2/2 + y^3/3) :=
      mul_le_mul_of_nonneg_left hL hn1.le
    have iden : ((n : ℝ) + 1) * (y - y^2/2 + y^3/3) - ((n : ℝ) + 1) * (1 / (2 * (2 * (n : ℝ))))
        + ((n : ℝ) + 1) * (1 / (2 * ((n : ℝ) + 1)))
        = 5/4 + y/4 - y^2/6 + y^3/3 := by
      rw [hy]
      field_simp
      ring
    have hy2 : y^3/3 ≤ 1/1029 := by
      have : y^3 ≤ (1/7)^3 := by
        apply pow_le_pow_left₀ hy0.le hy7
      linarith
    have hl2 := Real.log_two_gt_d9
    nlinarith [sq_nonneg y]
  calc ((n : ℝ) + 1) * ((harmonic (2 * n) : ℝ) - (harmonic (n + 1) : ℝ))
      ≥ ((n : ℝ) + 1) * (Real.log 2 - L + 1 / (2 * (2 * (n : ℝ))) - 1 / (2 * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hD hn1.le
    _ > ((n : ℝ) - 1) * Real.log 2 := hkey

end OMA.X2012

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_05118.main := by
  intro n hn
  constructor
  · intro h
    by_contra h2
    have : n = 1 := by omega
    subst this
    norm_num at h
  · intro h2
    rcases Nat.lt_or_ge n 7 with h7 | h7
    · have hl := Real.log_two_lt_d9
      interval_cases n <;>
      · simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
        push_cast
        norm_num
        linarith
    · exact OMA.X2012.big n h7
