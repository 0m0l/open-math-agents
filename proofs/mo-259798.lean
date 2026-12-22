import OMAStatements.S_mo_259798
import Mathlib

open scoped ComplexOrder Matrix

namespace OMA.S_mo_259798

def psi : A →ₗ[ℂ] ℂ where
  toFun X := X 0 0
  map_add' X Y := by simp
  map_smul' c X := by simp

theorem psi_apply (X : A) : psi X = X 0 0 := rfl

theorem psi_cp : CompletelyPositive psi := by
  intro n X
  have hW : (star X * X).map psi =
      (Matrix.of fun (kl : Fin n × Fin 2) (i : Fin n) => X kl.1 i kl.2 0)ᴴ *
        (Matrix.of fun (kl : Fin n × Fin 2) (i : Fin n) => X kl.1 i kl.2 0) := by
    ext i j
    conv_rhs => rw [Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, psi_apply, Matrix.star_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [hW]
  exact Matrix.posSemidef_conjTranspose_mul_self _

def P0 : Projection := ⟨!![1, 0; 0, 0], by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

def P1 : Projection := ⟨!![0, 0; 0, 1], by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

noncomputable def Ph : Projection := ⟨!![1/2, 1/2; 1/2, 1/2], by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩

end OMA.S_mo_259798

open OMA.S_mo_259798 in
theorem OMA.solution : type_of% @OMA.S_mo_259798.main := by
  refine ⟨psi, ?_, psi_cp, ⟨Ph, ?_⟩, ?_⟩
  · simp [psi_apply]
  · norm_num [psi_apply, Ph]
  · rintro ⟨r, h1, h2, h3⟩
    have e : r P0 = r P1 := h1 P0 P1 ⟨!![0, 0; 1, 0], by
      refine ⟨?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [P0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [P1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]⟩
    have e0 : r P0 = 1 := h3 P0 (by simp [psi_apply, P0])
    have e1 : r P1 = 0 := h2 P1 (by simp [psi_apply, P1])
    rw [e0, e1] at e
    exact absurd e (by norm_num)
