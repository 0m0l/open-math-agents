import OMAStatements.S_mo_161503
import Mathlib

open OMA.S_mo_161503

private lemma gammaR_mul_succ (s : ℝ) (hs : 0 < s) : gammaR s * gammaR (s + 1) = gammaC s := by
  dsimp only [gammaR, gammaC]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hleg := Real.Gamma_mul_Gamma_add_half (s / 2)
  have harg : s / 2 + 1 / 2 = (s + 1) / 2 := by ring
  have harg2 : 2 * (s / 2) = s := by ring
  rw [harg, harg2] at hleg
  have hpi_pow : Real.pi ^ (-s / 2) * Real.pi ^ (-(s + 1) / 2) =
      Real.pi ^ (-s) * Real.pi ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_add hpi, ← Real.rpow_add hpi]
    congr 1; ring
  have hsqrt : Real.pi ^ (-(1 : ℝ) / 2) * Real.sqrt Real.pi = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpi]
    norm_num
  have h2pow : (2 : ℝ) ^ (1 - s) = 2 * (2 : ℝ) ^ (-s) := by
    rw [show (1 : ℝ) - s = 1 + (-s) by ring, Real.rpow_add h2, Real.rpow_one]
  have h2pi : (2 * Real.pi) ^ (-s) = (2 : ℝ) ^ (-s) * Real.pi ^ (-s) :=
    Real.mul_rpow h2.le hpi.le
  calc Real.pi ^ (-s / 2) * Real.Gamma (s / 2) * (Real.pi ^ (-(s + 1) / 2) * Real.Gamma ((s + 1) / 2))
      = (Real.pi ^ (-s / 2) * Real.pi ^ (-(s + 1) / 2)) *
          (Real.Gamma (s / 2) * Real.Gamma ((s + 1) / 2)) := by ring
    _ = (Real.pi ^ (-s) * Real.pi ^ (-(1 : ℝ) / 2)) *
          (Real.Gamma s * (2 : ℝ) ^ (1 - s) * Real.sqrt Real.pi) := by rw [hpi_pow, hleg]
    _ = (Real.pi ^ (-(1 : ℝ) / 2) * Real.sqrt Real.pi) *
          ((2 : ℝ) ^ (1 - s) * Real.pi ^ (-s) * Real.Gamma s) := by ring
    _ = 1 * ((2 * (2 : ℝ) ^ (-s)) * Real.pi ^ (-s) * Real.Gamma s) := by rw [hsqrt, h2pow]
    _ = 2 * (2 * Real.pi) ^ (-s) * Real.Gamma s := by rw [h2pi]; ring

theorem OMA.solution : type_of% @OMA.S_mo_161503.main := by
  refine ⟨gammaR_mul_succ, ?_, ?_, ?_⟩
  · intro s hs
    have hpi : 0 < Real.pi := Real.pi_pos
    constructor
    · dsimp only [gammaR]
      rw [show (s + 2) / 2 = s / 2 + 1 by ring, Real.Gamma_add_one (by linarith : s / 2 ≠ 0),
        show -(s + 2) / 2 = (-s / 2) + (-1) by ring, Real.rpow_add hpi, Real.rpow_neg_one]
      field_simp [hpi.ne']
    · dsimp only [gammaC]
      rw [Real.Gamma_add_one hs.ne', show -(s + 1) = (-s) + (-1) by ring,
        Real.rpow_add (mul_pos (by norm_num) hpi), Real.rpow_neg_one]
      field_simp [hpi.ne']
  · intro m h s hms
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpm : (p : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
    rw [gammaR_mul_succ (s - p) (by linarith)]
  · intro s hs
    refine ⟨mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith)),
      mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _))
        (Real.Gamma_pos_of_pos hs)⟩
