import OMAStatements.S_mo_179309
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_179309.main := by
  constructor
  · intro n ε hε0 hε1
    let μ : Fin (n + 2) → ℝ := fun i => if i = 0 then 1 - ε else ε / (n + 1)
    refine ⟨μ, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = 0
      · simp [μ, h]
        linarith
      · simp [μ, h]
        exact div_pos hε0 (by positivity)
    · dsimp [μ]
      rw [Fin.sum_univ_succ]
      simp
      field_simp
      ring
    · dsimp [μ]
      rw [Fin.sum_univ_succ]
      simp
      field_simp
      norm_num
  · intro n err ε h
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    calc
      ∑ i : Fin (n + 1), err i ≤ ∑ _i : Fin (n + 1), ε := by
        exact Finset.sum_le_sum (fun i _ => h i)
      _ = ε * ((n : ℝ) + 1) := by
        simp
        ring
