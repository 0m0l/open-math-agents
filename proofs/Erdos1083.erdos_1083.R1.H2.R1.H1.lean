import OMAReductions.R_Erdos1083_erdos_1083_R1_H2_R1
import Mathlib

namespace E1083H1

lemma key (n D a b : ℕ) (e : ℝ) (hn : 1 ≤ n) (hb : 0 < b) (he : e ≤ (a : ℝ) / b)
    (h : n ^ a ≤ D ^ b) : (n : ℝ) ^ e ≤ D := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  calc (n : ℝ) ^ e ≤ (n : ℝ) ^ ((a : ℝ) / b) := Real.rpow_le_rpow_of_exponent_le hn' he
    _ ≤ D := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) hb.ne']
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (a : ℝ) / b * b = a by field_simp, Real.rpow_natCast]
      exact_mod_cast h

end E1083H1

open E1083H1 in
theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R1_H2_R1.H1 := by
  intro hyp d hd ε hε
  obtain ⟨m, hdm, hcm⟩ : ∃ m : ℕ, d ≤ m ∧ ⌈1 / ε⌉₊ ≤ m :=
    ⟨max d ⌈1 / ε⌉₊, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨N, hN⟩ := hyp d hd m hdm
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hexp : (2 : ℝ) / d - ε ≤ ((2 * m - d : ℕ) : ℝ) / ((m * d : ℕ) : ℝ) := by
    have hcast : ((2 * m - d : ℕ) : ℝ) = 2 * m - d := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast]
    push_cast
    have e1 : (2 * (m : ℝ) - d) / (m * d) = 2 / d - 1 / m := by
      field_simp
    rw [e1]
    have : 1 / (m : ℝ) ≤ ε := by
      rw [div_le_iff₀ hm0]
      have h1 : 1 / ε ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hcm)
      rw [div_le_iff₀ hε] at h1
      linarith
    linarith
  exact key n _ (2 * m - d) (m * d) _ (le_of_max_le_right hn) (Nat.mul_pos (by omega) (by omega))
    hexp (hN n (le_of_max_le_left hn))
