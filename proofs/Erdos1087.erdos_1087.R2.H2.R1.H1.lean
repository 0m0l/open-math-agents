import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R1
import Mathlib

namespace E1087H1

lemma key (T n C m : ℕ) (ε : ℝ) (hm : 1 ≤ m) (hmε : 1 / (m : ℝ) ≤ ε) (hC : 1 ≤ C)
    (hn : 3 ≤ n) (h : T ^ m ≤ C * n ^ (2 * m + 1)) : (T : ℝ) ≤ C * (n : ℝ) ^ (2 + ε) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  calc (T : ℝ) ≤ C * (n : ℝ) ^ (2 + 1 / (m : ℝ)) := by
        rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : m ≠ 0)]
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 + 1 / (m : ℝ))) m,
          ← Real.rpow_mul (by positivity),
          show (2 + 1 / (m : ℝ)) * (m : ℝ) = ((2 * m + 1 : ℕ) : ℝ) by
            rw [add_mul, div_mul_cancel₀ (1 : ℝ) hm0]; push_cast; ring,
          Real.rpow_natCast]
        have h' : ((T ^ m : ℕ) : ℝ) ≤ ((C * n ^ (2 * m + 1) : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at h'
        calc (T : ℝ) ^ m ≤ C * (n : ℝ) ^ (2 * m + 1) := h'
          _ ≤ (C : ℝ) ^ m * (n : ℝ) ^ (2 * m + 1) := by
            gcongr
            exact le_self_pow₀ hC1 (by omega)
    _ ≤ C * (n : ℝ) ^ (2 + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
          (by positivity)

end E1087H1

open E1087H1 in
theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R2_H2_R1.H1 := by
  intro hyp ε hε
  obtain ⟨m, hm1, hmε⟩ : ∃ m : ℕ, 1 ≤ m ∧ 1 / (m : ℝ) ≤ ε := by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact ⟨k + 1, by omega, by push_cast; exact hk.le⟩
  obtain ⟨C, hC1, hC⟩ := hyp m hm1
  refine ⟨C, by exact_mod_cast (by omega : 0 < C), fun P => ?_⟩
  by_cases hP : 3 ≤ P.card
  · exact key _ _ C m ε hm1 hmε hC1 hP (hC P hP)
  · have h0 : P.powersetCard 3 = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
    simp only [h0, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity
