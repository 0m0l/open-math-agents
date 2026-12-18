import OMAReductions.R_oeis_a072190_R1
import Mathlib

-- Artin constant is positive: every factor lies in [1/2, 1), the logs are summable because
-- 1/(p(p-1)) <= 2 p^(-2), so the product equals the exponential of a convergent log series.

theorem OMA.solution : OMA.R_oeis_a072190_R1.H2 := by
  unfold OMA.R_oeis_a072190_R1.H2
  have hge : ∀ p : Nat.Primes, (2 : ℝ) ≤ (p : ℝ) := fun p => by
    exact_mod_cast p.2.two_le
  have hpos : ∀ p : Nat.Primes, 0 < 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p
    have h2 := hge p
    have hd : (2 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    have : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hd
    linarith
  have hsum : Summable (fun p : Nat.Primes => -(1 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
    have hb : Summable (fun p : Nat.Primes => 2 * (p : ℝ) ^ (-2 : ℝ)) :=
      (Nat.Primes.summable_rpow.mpr (by norm_num)).mul_left 2
    refine (hb.of_nonneg_of_le (fun p => ?_) (fun p => ?_)).neg
    · have h2 := hge p
      have hd : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      positivity
    · have h2 := hge p
      have hp0 : 0 < (p : ℝ) := by linarith
      rw [Real.rpow_neg hp0.le, Real.rpow_two]
      have hd : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      rw [div_le_iff₀ hd]
      field_simp
      nlinarith
  have hlog : Summable (fun p : Nat.Primes =>
      Real.log (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
    have := Real.summable_log_one_add_of_summable hsum
    simpa [sub_eq_add_neg] using this
  rw [← Real.rexp_tsum_eq_tprod hpos hlog]
  exact Real.exp_pos _
