import OMAStatements.S_mo_429156
import Mathlib
open OMA.S_mo_429156
private lemma lapn (u : ℤ → ℂ) (n : ℤ) : ‖lap u n‖ = (n : ℝ)^2 * ‖u n‖ := by
  simp [lap, norm_mul, norm_pow, Complex.norm_intCast, sq_abs]
theorem OMA.solution : type_of% @OMA.S_mo_429156.main := by
  intro u hu
  have h1 : Summable (fun n => ‖u n‖^2) := hu.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => by
    unfold energy
    apply pow_le_pow_left₀ (norm_nonneg _)
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (norm_nonneg (u n))])
  have h2 : Summable (fun n => ‖lap u n‖^2) := hu.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => by
    unfold energy
    rw [lapn]
    apply pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (norm_nonneg _))
    nlinarith [norm_nonneg (u n)])
  have eu : (L2 u)^2 = ∑' n, ‖u n‖^2 := Real.sq_sqrt (tsum_nonneg fun n => sq_nonneg _)
  have el : (L2 (lap u))^2 = ∑' n, ‖lap u n‖^2 := Real.sq_sqrt (tsum_nonneg fun n => sq_nonneg _)
  have eh : (H2 u)^2 = ∑' n, energy u n := Real.sq_sqrt (tsum_nonneg fun n => sq_nonneg _)
  have a : 0 ≤ L2 u := Real.sqrt_nonneg _
  have b : 0 ≤ L2 (lap u) := Real.sqrt_nonneg _
  constructor
  · have hh := hu.tsum_le_tsum (g := fun n => 2 * (‖lap u n‖^2 + ‖u n‖^2)) (fun n => by
      rw [lapn]; unfold energy
      nlinarith [sq_nonneg ((n : ℝ)^2 * ‖u n‖ - ‖u n‖)]) ((h2.add h1).mul_left 2)
    rw [tsum_mul_left, (h2.tsum_add h1), ← eu, ← el, ← eh] at hh
    nlinarith [mul_nonneg a b, sq_nonneg (L2 u), sq_nonneg (L2 (lap u))]
  · intro hz
    have hh := hu.tsum_le_tsum (g := fun n => 4 * ‖lap u n‖^2) (fun n => by
      rw [lapn]; unfold energy
      by_cases hn : n = 0
      · simp [hn, hz]
      · have hi : (1 : ℤ) ≤ n^2 := by have := sq_pos_of_ne_zero hn; omega
        have hr : (1 : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hi
        nlinarith [mul_nonneg (sub_nonneg.mpr hr) (norm_nonneg (u n)), sq_nonneg (‖u n‖), mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (‖u n‖)), mul_nonneg (sq_nonneg ((n : ℝ)^2 - 1)) (sq_nonneg (‖u n‖))]) (h2.mul_left 4)
    rw [tsum_mul_left, ← el, ← eh] at hh
    nlinarith
