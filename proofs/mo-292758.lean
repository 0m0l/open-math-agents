import OMAStatements.S_mo_292758
import Mathlib
open OMA.S_mo_292758 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_292758.main := by
  intro K _ n A e J
  have hjj : j K * j K = -1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [j]
  set D : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) K) :=
    diagonal (fun _ => j K) with hD
  have hDD : D * D = -1 := by simp [hD, diagonal_mul_diagonal, hjj, ← diagonal_one]
  have hJ : J = e D := rfl
  have htr : (e A)ᵀ = e (Aᵀ.map transpose) := rfl
  have hadj : quaternionAdjoint A = -(D * Aᵀ.map transpose * D) := by
    ext i k : 1
    simp [quaternionAdjoint, quaternionConj, hD,
      diagonal_mul, mul_diagonal]
  have key : A * quaternionAdjoint A = -(A * D * Aᵀ.map transpose * D) := by
    rw [hadj, mul_neg]; simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hJ, ← map_mul, hDD, map_neg, map_one]
  · rintro ⟨a, b⟩
    fin_cases b <;> simp [hJ, hD, e, j]
  · ext ⟨a, b⟩ ⟨c, d⟩
    by_cases hac : a = c
    · subst hac
      fin_cases b <;> fin_cases d <;> simp [hJ, hD, e, j]
    · simp [hJ, hD, e, hac, Ne.symm hac]
  · have hE : e A * J * (e A)ᵀ = e (A * D * Aᵀ.map transpose) := by
      rw [htr, hJ, map_mul, map_mul]
    rw [hE, hJ]
    constructor
    · intro h
      have hXD : A * D * Aᵀ.map transpose * D = -1 := by grind
      rw [show A * D * Aᵀ.map transpose = D from by simpa [Matrix.mul_assoc, hDD] using congrArg (· * D) hXD]
    · aesop
