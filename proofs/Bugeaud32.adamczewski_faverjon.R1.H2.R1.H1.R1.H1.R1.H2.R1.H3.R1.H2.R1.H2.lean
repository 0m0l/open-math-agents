import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2

open Filter Polynomial

theorem window_span : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro q s m α F P hq hα0 hα1 hP N hgood
  let r (n : ℕ) : ℚ := α ^ (q ^ n)
  let y (n : ℕ) : ℝ := F (r (n + s) : ℝ)
  let A (n : ℕ) : ℚ := (P (Fin.last m)).eval (r n)
  have hstep (n : ℕ) :
      (∑ j : Fin m, (((P j.castSucc).eval (r n) : ℚ) : ℝ) * y (n + j.val)) +
        (A n : ℝ) * y (n + m) = 0 := by
    have h0 : 0 < (r n : ℝ) := by exact_mod_cast pow_pos hα0 (q ^ n)
    have h1 : (r n : ℝ) < 1 := by
      exact_mod_cast pow_lt_one₀ hα0.le hα1 (pow_ne_zero n (by omega : q ≠ 0))
    have he := hP (r n : ℝ) (by simpa [abs_of_pos h0] using h1)
    have harg (j : Fin (m + 1)) : (r n : ℝ) ^ (q ^ (s + j.val)) = (r (n + j.val + s) : ℝ) := by
      have he : n + (s + j.val) = n + j.val + s := by omega
      simp only [r, Rat.cast_pow, ← pow_mul, ← pow_add, he]
    simp_rw [harg, show ∀ j, aeval (r n : ℝ) (P j) = (((P j).eval (r n) : ℚ) : ℝ) from
      fun j => Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (r n) (P j)] at he
    simpa [Fin.sum_univ_castSucc, y, A, Fin.val_last] using he
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range (fun j : Fin m => y (N + j.val)))
  have hmem (k : ℕ) : y (N + k) ∈ V := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < m
      · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      · let n := N + (k - m)
        have he : n + m = N + k := by dsimp [n]; omega
        have hsum : (∑ j : Fin m, (((P j.castSucc).eval (r n) : ℚ) : ℝ) * y (n + j.val)) ∈ V := by
          apply Submodule.sum_mem
          intro j _
          change ((P j.castSucc).eval (r n)) • y (n + j.val) ∈ V
          apply Submodule.smul_mem
          rw [show n + j.val = N + (k - m + j.val) by simp [n, Nat.add_assoc]]
          exact ih _ (by have := j.isLt; omega)
        have hA : (A n : ℝ) ≠ 0 := by exact_mod_cast hgood (k - m)
        have hrel := hstep n
        have hy : y (n + m) = (-(A n)⁻¹ : ℚ) •
            ∑ j : Fin m, (((P j.castSucc).eval (r n) : ℚ) : ℝ) * y (n + j.val) := by
          calc
            _ = (A n : ℝ)⁻¹ * ((A n : ℝ) * y (n + m)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hA, one_mul]
            _ = _ := by
              rw [show (A n : ℝ) * y (n + m) =
                -∑ j : Fin m, (((P j.castSucc).eval (r n) : ℚ) : ℝ) * y (n + j.val) by
                  linarith only [hrel], Rat.smul_def, Rat.cast_neg, Rat.cast_inv, mul_neg, neg_mul]
        rw [← he, hy]
        exact V.smul_mem _ hsum
  intro k
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hmem k)
  exact ⟨w, by simpa [y, r, Rat.smul_def, Nat.add_right_comm N] using hw.symm⟩

end OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 :=
  OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2.window_span
