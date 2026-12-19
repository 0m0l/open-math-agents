import OMAStatements.S_mo_382140
import Mathlib

open OMA.S_mo_382140 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382140.main) := by
  intro h
  have hmin : ∀ z : Fin 2 → ℝ, tvObjective ![0, 1] ![1/8, 7/8] (1/4) ≤ tvObjective ![0, 1] z (1/4) := by
    intro z
    simp only [tvObjective, Fin.sum_univ_two]
    norm_num
    rcases abs_cases (z 1 - z 0) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;>
      nlinarith [sq_nonneg (z 0 - 1/8), sq_nonneg (z 1 - 7/8)]
  have hr := ((h 2 ![0, 1] ![1/8, 7/8] (1/4) (by norm_num)).1 hmin).2
  have hs : tube ![0, 1] (1/4) ![0, 1/4, 1] := by
    refine ⟨rfl, ?_, ?_⟩
    · simp [cumulative, Fin.sum_univ_two, Fin.last]
    · intro k
      fin_cases k <;> simp [cumulative, Fin.sum_univ_two]
  have hl := hr _ hs
  simp [length, cumulative, Fin.sum_univ_two] at hl
  norm_num at hl
  have a1 : (8.06 : ℝ) < Real.sqrt 65 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have a2 : (10.63 : ℝ) < Real.sqrt 113 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have a3 : Real.sqrt 17 < (4.124 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith
