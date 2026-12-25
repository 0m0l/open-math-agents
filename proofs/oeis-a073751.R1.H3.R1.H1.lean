import OMAReductions.R_oeis_a073751_R1_H3_R1
import Mathlib

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a073751_R1_H3_R1.H1 := by
  intro ε hge p _ a _ hp _ _ hep _
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hrpow : (p : ℝ) ^ (2 : ℝ) ≤ (p : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hrpow2 : (p : ℝ) ^ (2 : ℝ) = (p : ℝ) * (p : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [hrpow2] at hrpow
  have hdiff : (2 : ℝ) ≤ (p : ℝ) ^ (1 + ε) - (p : ℝ) := by nlinarith
  have hsig_nat : 1 ≤ sigma 1 (p ^ a) := by
    rw [ArithmeticFunction.sigma_apply]
    have hmem : 1 ∈ (p ^ a).divisors := Nat.one_mem_divisors.mpr (pow_ne_zero a hp.ne_zero)
    exact le_trans (by norm_num : 1 ≤ 1 ^ 1)
      (Finset.single_le_sum (f := fun d : ℕ => d ^ 1) (fun _ _ => Nat.zero_le _) hmem)
  have hsig : (1 : ℝ) ≤ (sigma 1 (p ^ a) : ℝ) := by exact_mod_cast hsig_nat
  have hprod : (2 : ℝ) ≤ ((p : ℝ) ^ (1 + ε) - p) * (sigma 1 (p ^ a) : ℝ) := by nlinarith
  linarith
