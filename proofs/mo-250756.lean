import OMAStatements.S_mo_250756
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_250756

theorem OMA.solution : type_of% @OMA.S_mo_250756.main := by
  intro n y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    calc
      |∑ i : Fin (n + 1), x i * y i|
          ≤ ∑ i : Fin (n + 1), |x i * y i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin (n + 1), |x i| * |y i| := by simp only [abs_mul]
      _ ≤ ∑ i : Fin (n + 1), |x i| * lInfNorm y := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j : Fin (n + 1) => |y j|) (Finset.mem_univ i)) (abs_nonneg _)
      _ = lOneNorm x * lInfNorm y := by rw [← Finset.sum_mul, lOneNorm]
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin (n + 1) => |y i|)
    let x : Fin (n + 1) → ℝ := fun i => if i = i₀ then 1 else 0
    refine ⟨x, ?_, ?_⟩
    · simp only [lOneNorm, x]
      have hite : ∀ i : Fin (n + 1), |(if i = i₀ then (1 : ℝ) else 0)| = if i = i₀ then 1 else 0 := by
        intro i
        split_ifs <;> simp
      simp_rw [hite]
      simp
    · have hsum : ∑ i : Fin (n + 1), x i * y i = y i₀ := by
        have hite : ∀ i : Fin (n + 1), x i * y i = if i = i₀ then y i₀ else 0 := by
          intro i
          simp only [x]
          split_ifs with h
          · subst h; simp
          · simp
        simp_rw [hite]
        simp
      rw [hsum, lInfNorm, hi₀]
  · intro x hx
    calc
      |∑ i : Fin (n + 1), x i * y i|
          ≤ ∑ i : Fin (n + 1), |x i * y i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin (n + 1), |x i| * |y i| := by simp only [abs_mul]
      _ ≤ ∑ i : Fin (n + 1), 1 * |y i| := by
          refine Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)
      _ = lOneNorm y := by simp only [one_mul, lOneNorm]
  · let x : Fin (n + 1) → ℝ := fun i => if 0 ≤ y i then 1 else -1
    refine ⟨x, ?_, ?_⟩
    · intro i
      simp only [x]
      split_ifs <;> simp
    · have hterm : ∀ i : Fin (n + 1), x i * y i = |y i| := by
        intro i
        simp only [x]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
      simp_rw [hterm]
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (y i)), lOneNorm]
