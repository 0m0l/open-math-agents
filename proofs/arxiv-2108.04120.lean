import OMAStatements.S_arxiv_2108_04120
import Mathlib

open OMA.S_arxiv_2108_04120
open scoped ComplexOrder

/-! Disproof: as written, the lemma fails. Take `d = 2`, `ρ` trivial, `L = diag(0, 1)` (so
`e(L) = I = ρ(T)`), and `h = I + [[1, 1], [1, 1]]`, which is positive definite and lies in `Pos(ρ)`.
At `z = 1/2`, `e(-zL) h e(zL) = diag(1, -1) h diag(1, -1)` has `(0, 1)` entry `-1 ≠ 1`. -/

private theorem e_diag (v : Fin 2 → ℂ) :
    e (Matrix.diagonal v) =
      Matrix.diagonal (fun i => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * v i)) := by
  unfold e
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  simp [Complex.exp_eq_exp_ℂ]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2108_04120.main) := by
  intro h
  let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
  let H : Matrix (Fin 2) (Fin 2) ℂ := 1 + Matrix.vecMulVec ![1, 1] (star ![1, 1])
  have hL1 : e L = 1 := by
    simp only [L, e_diag]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i
    · simp
    · simp [Complex.exp_two_pi_mul_I]
  have hpos : H ∈ Pos (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
    refine ⟨Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_vecMulVec_self_star _), ?_⟩
    simp
  have key := h 2 1 L ?_ ?_ ?_ ?_ ?_ H hpos (1 / 2)
  · have hm : -((1 / 2 : ℂ) • L) = Matrix.diagonal (-((1 / 2 : ℂ) • ![0, 1])) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L]
    have hp : (1 / 2 : ℂ) • L = Matrix.diagonal ((1 / 2 : ℂ) • ![0, 1]) := by
      simp only [L, Matrix.diagonal_smul]
    rw [hm, hp, e_diag, e_diag] at key
    have k01 := congrFun (congrFun key 0) 1
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at k01
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℂ) • ![(0 : ℂ), 1]) 1) = -1 := by
      rw [← Complex.exp_pi_mul_I]; congr 1; simp; ring
    have hH : H 0 1 = 1 := by simp [H, Matrix.vecMulVec, Matrix.one_apply]
    rw [h1, hH] at k01
    norm_num at k01
  · simp [L, Matrix.IsHermitian, Matrix.conjTranspose, Matrix.diagonal_transpose]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [L]
  · exact Matrix.isDiag_diagonal _
  · simp
  · simp [hL1]
