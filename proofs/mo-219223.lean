import OMAStatements.S_mo_219223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219223.main := by
  intro ε hε
  simp only [OMA.S_mo_219223.config]
  refine ⟨fun x hx i j hij => lt_trans hε (hx i j hij), fun hsub => ?_⟩
  have hx : (![0, ε] : Fin 2 → ℝ) ∈ {x : Fin 2 → ℝ | ∀ i j, i ≠ j → (0:ℝ) < dist (x i) (x j)} := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Real.dist_eq, abs_of_pos hε]
  have := hsub hx 0 1 (by decide)
  simp [Real.dist_eq, abs_of_pos hε] at this
