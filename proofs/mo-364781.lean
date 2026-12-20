import OMAStatements.S_mo_364781

open OMA.S_mo_364781 Matrix

def A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -1, 0, 0; 0, 0, 0]
def B : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 1; 0, 0, 0]
def X : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; -1, 0, 0; 0, 0, Complex.I]
def Y : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, Complex.I; -1, 0, -1; 0, 0, -Complex.I]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364781.main) := by
  intro H
  obtain ⟨P, Q, hP, hQ, h1, h2, h3⟩ := H 3 A B (by
    refine ⟨X, Y, fun c h => by simpa [X] using congrFun (congrFun h 0) 1,
      fun c h => by simpa [Y] using congrFun (congrFun h 0) 1, ?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, X, Y, mul_apply, Fin.sum_univ_three]))
  rw [← Matrix.ext_iff] at h1 h2 h3
  simp [A, B, mul_apply, Fin.sum_univ_three, Fin.forall_fin_succ] at h1 h2 h3
  obtain ⟨⟨a10, a11, a12⟩, ⟨-, -, a02⟩, a21, a20⟩ := h1
  obtain ⟨⟨b10, b11, b12⟩, ⟨-, -, b22⟩, b21, b20, -⟩ := h3
  obtain ⟨⟨-, -, c02⟩, ⟨-, -, c12⟩, -⟩ := h2
  rw [neg_eq_iff_eq_neg] at b12
  simp only [a02, a12, b12, a10, a11] at c02 c12
  have hprod : ((P 0 0 - P 2 2) ^ 2 + P 0 1 ^ 2) * (Q 0 1 ^ 2 + Q 0 2 ^ 2) = 0 := by
    linear_combination ((P 0 0 - P 2 2) * Q 0 2 - P 0 1 * Q 0 1) * c02 -
      (P 0 1 * Q 0 2 + (P 0 0 - P 2 2) * Q 0 1) * c12
  clear c02 c12
  rcases mul_eq_zero.mp hprod with hp0 | hq0
  · have hp1 : P 0 1 = 0 := by nlinarith [sq_nonneg (P 0 0 - P 2 2), sq_nonneg (P 0 1)]
    have hp2 : P 0 0 = P 2 2 := by nlinarith [sq_nonneg (P 0 0 - P 2 2), sq_nonneg (P 0 1)]
    refine hP (P 0 0) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  · have hq1 : Q 0 1 = 0 := by nlinarith [sq_nonneg (Q 0 1), sq_nonneg (Q 0 2)]
    have hq2 : Q 0 2 = 0 := by nlinarith [sq_nonneg (Q 0 1), sq_nonneg (Q 0 2)]
    refine hQ (Q 0 0) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
