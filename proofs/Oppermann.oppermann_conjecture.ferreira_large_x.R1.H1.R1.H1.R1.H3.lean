import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1
import Mathlib

-- Step: hypothesis H3 of the reduction. Every prime p of T has p ≥ 2^r, so
-- Λ p = log p ≥ r log 2; the von Mangoldt function is nonnegative on the rest of S.

theorem OMA.solution :
    OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1.H3 := by
  intro r T S hTS hT
  have hsub : T.filter Nat.Prime ⊆ S := (Finset.filter_subset _ _).trans hTS
  have h1 : ∑ m ∈ T.filter Nat.Prime, ArithmeticFunction.vonMangoldt m ≤
      ∑ m ∈ S, ArithmeticFunction.vonMangoldt m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun m _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h2 : ∀ m ∈ T.filter Nat.Prime,
      (r : ℝ) * Real.log 2 ≤ ArithmeticFunction.vonMangoldt m := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rw [ArithmeticFunction.vonMangoldt_apply_prime hm.2]
    have hle : ((2 ^ r : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hT m hm.1
    have hpos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
    calc (r : ℝ) * Real.log 2 = Real.log ((2 ^ r : ℕ) : ℝ) := by
          push_cast
          rw [Real.log_pow]
      _ ≤ Real.log (m : ℝ) := Real.log_le_log hpos hle
  have h3 := Finset.card_nsmul_le_sum (T.filter Nat.Prime)
    (fun m => ArithmeticFunction.vonMangoldt m) ((r : ℝ) * Real.log 2) h2
  rw [nsmul_eq_mul] at h3
  calc (((T.filter Nat.Prime).card : ℝ) * (r : ℝ)) * Real.log 2
      = ((T.filter Nat.Prime).card : ℝ) * ((r : ℝ) * Real.log 2) := by ring
    _ ≤ ∑ m ∈ T.filter Nat.Prime, ArithmeticFunction.vonMangoldt m := h3
    _ ≤ ∑ m ∈ S, ArithmeticFunction.vonMangoldt m := h1
