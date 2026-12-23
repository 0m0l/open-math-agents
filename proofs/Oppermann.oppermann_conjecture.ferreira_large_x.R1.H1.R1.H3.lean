import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1
import Mathlib

-- Step Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1.H3: hypothesis H3 of reduction Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1
-- Credit: @Stewasev

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1.H3 := by
  intro x h
  have hsub :
      ∑ m ∈ (Finset.Ioc x (x + h)).filter (fun m : ℕ => ¬ m.Prime),
          ArithmeticFunction.vonMangoldt m =
      ∑ m ∈ (Finset.Ioc x (x + h)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime),
          ArithmeticFunction.vonMangoldt m := by
    symm
    apply Finset.sum_subset
    · intro m hm
      simp only [Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.2⟩
    · intro m hm hnot
      simp only [Finset.mem_filter] at hm hnot
      have hnp : ¬ IsPrimePow m := fun hp => hnot ⟨hm.1, hp, hm.2⟩
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp
  rw [hsub]
  calc
    ∑ m ∈ (Finset.Ioc x (x + h)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime),
        ArithmeticFunction.vonMangoldt m
      ≤ ∑ _m ∈ (Finset.Ioc x (x + h)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime),
          Real.log ((x + h : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle : (m : ℝ) ≤ ((x + h : ℕ) : ℝ) := Nat.cast_le.mpr hm.1.2
        exact (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_log hmpos hle)
    _ = (((Finset.Ioc x (x + h)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime)).card : ℝ) *
          Real.log ((x + h : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
