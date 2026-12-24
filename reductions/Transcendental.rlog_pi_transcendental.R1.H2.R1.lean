import OMAReductions.R_Transcendental_rlog_pi_transcendental_R1
import Mathlib

/-!
At cutoff n² the logarithmic tail is on the scale 1/n². This allows
denominators up to n in the approximation problem. If the limit were
rational, every sufficiently late approximation at this precision
would reduce to the same fraction.
-/

namespace OMA.R_Transcendental_rlog_pi_transcendental_R1_H2_R1

private noncomputable def sample (n : ℕ) : ℝ :=
  Real.log (2 * ∏ k ∈ Finset.Icc 1 (n ^ 2),
    (4 * (k : ℝ) ^ 2) / (4 * (k : ℝ) ^ 2 - 1))

def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    (n : ℝ) * n * |Real.log Real.pi - sample n| ≤ 1

def H2 : Prop :=
  ∀ B : ℕ, ∃ n a b : ℕ, B < b ∧ b ≤ n ∧ b.Coprime a ∧
    (n : ℝ) * |(b : ℝ) * sample n - a| ≤ 1

theorem main : H1 → H2 → OMA.R_Transcendental_rlog_pi_transcendental_R1.H2 := by
  intro tail approx q he
  obtain ⟨n, a, b, hb, hbn, hcop, ha⟩ := approx (2 * q.den)
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hq : Real.log Real.pi * (q.den : ℝ) = q.num := by
    rw [← he, Real.log_exp, Rat.cast_def, div_mul_cancel₀ _ hd.ne']
  have ht : (n : ℝ) * |(b : ℝ) * Real.log Real.pi - b * sample n| ≤ 1 := by
    rw [← mul_sub, abs_mul, Nat.abs_cast, ← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hbn) hn'.le) (abs_nonneg _)) (tail n hn)
  have hlin : (n : ℝ) * |(b : ℝ) * Real.log Real.pi - a| ≤ 2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sub_le _ ((b : ℝ) * sample n) _) hn'.le)
    rw [mul_add]
    linarith
  have hsmall : |(b : ℝ) * q.num - q.den * (a : ℝ)| < 1 := by
    rw [← hq, show (b : ℝ) * (Real.log Real.pi * q.den) - q.den * a =
      q.den * (b * Real.log Real.pi - a) by ring, abs_mul, Nat.abs_cast]
    apply lt_of_mul_lt_mul_left _ hn'.le
    rw [mul_one, mul_left_comm]
    have hlarge : (q.den : ℝ) * 2 < n := by
      exact_mod_cast (show q.den * 2 < n by omega)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlin hd.le) hlarge
  have hi : |(b : ℤ) * q.num - q.den * (a : ℤ)| < 1 := by exact_mod_cast hsmall
  have hz : (b : ℤ) * q.num = q.den * (a : ℤ) := by
    rw [abs_lt] at hi
    omega
  have hab := congrArg Int.natAbs hz
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hab
  have hdiv : b ∣ q.den := hcop.dvd_of_dvd_mul_right ⟨_, hab.symm⟩
  have := Nat.le_of_dvd q.den_pos hdiv
  omega

end OMA.R_Transcendental_rlog_pi_transcendental_R1_H2_R1
