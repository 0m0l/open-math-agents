import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1
import Mathlib

-- Step Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1.H3: hypothesis H3 of reduction
-- Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1.
-- On a non-prime m in (x, x + h], the von Mangoldt value is 0 unless m is a proper prime power,
-- and in that case it is at most log m <= log (x + h).

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1.H3 := by
  intro x h
  have key : ∀ m ∈ (Finset.Ioc x (x + h)).filter (fun m : ℕ => ¬ m.Prime),
      ArithmeticFunction.vonMangoldt m ≤
        (if IsPrimePow m ∧ ¬ m.Prime then Real.log ((x + h : ℕ) : ℝ) else 0) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨⟨hm1, hm2⟩, hnp⟩ := hm
    split_ifs with hpp
    · have hpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hlog : Real.log (m : ℝ) ≤ Real.log ((x + h : ℕ) : ℝ) :=
        Real.log_le_log hpos (by exact_mod_cast hm2)
      have hle : ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) := by
        first
          | exact ArithmeticFunction.vonMangoldt_le_log
          | (rw [ArithmeticFunction.vonMangoldt_apply, if_pos hpp.1]
             exact Real.log_le_log (by exact_mod_cast Nat.minFac_pos m)
               (by exact_mod_cast Nat.minFac_le (show 0 < m by omega)))
      exact hle.trans hlog
    · have hnpp : ¬ IsPrimePow m := fun hp => hpp ⟨hp, hnp⟩
      have hz : ArithmeticFunction.vonMangoldt m = 0 := by
        first
          | exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnpp
          | (rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnpp])
      exact hz.le
  refine le_trans (Finset.sum_le_sum key) ?_
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) ?_
  · intro m hm _
    rw [Finset.mem_Ioc] at hm
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ x + h by omega))
    · exact le_rfl
  · first
      | (rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; done)
      | (rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; exact le_rfl)
      | (simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, le_refl])
