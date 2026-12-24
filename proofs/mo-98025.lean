import OMAStatements.S_mo_98025
import Mathlib

open scoped Matrix

private theorem main : type_of% @OMA.S_mo_98025.main := by
  intro B
  let m : ℝ := max 1 B + 1
  have hm : 0 < m := by grind
  have hm₁ : 1 ≤ m := by grind
  have hmB : B < m := by grind
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, m / 2; 1 / (2 * m), 1 / 2]
  let v : Fin 2 → ℝ := ![m, 1]
  refine ⟨A, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> positivity
  · intro i
    fin_cases i <;> simp [v, hm]
  · funext i
    fin_cases i <;> simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      grind
  · tauto
  · aesop
  · intro z w hw hz
    have hA : A * A = A := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;>
        grind
    let M := A.map (algebraMap ℝ ℂ)
    have hM : M * M = M := by
      rw [← Matrix.map_mul, hA]
    have hzz : z ^ 2 • w = z • w := calc
      z ^ 2 • w = M *ᵥ (M *ᵥ w) := by
        rw [hz, Matrix.mulVec_smul, hz, smul_smul, pow_two]
      _ = z • w := by rw [Matrix.mulVec_mulVec, hM, hz]
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      contrapose! hw
      exact funext hw
    have h : z ^ 2 = z :=
      mul_right_cancel₀ hi (by simpa using congrFun hzz i)
    rcases mul_eq_zero.mp (show z * (z - 1) = 0 by linear_combination h) with h₀ | h₁
    · grind
    · grind

theorem OMA.solution : type_of% @OMA.S_mo_98025.main := main
