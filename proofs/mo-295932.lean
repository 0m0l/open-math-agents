-- Credit: @zhibuzhibu
import OMAStatements.S_mo_295932

namespace OMA.Work

open scoped TensorProduct

abbrev A := Matrix (Fin 2) (Fin 2) ℚ

def e (i j : Fin 2) : A := Matrix.single i j 1

def u (i : Fin 2) : A := e i 0

def v (i : Fin 2) : A := e 0 i

private theorem mul_column (a : A) (i : Fin 2) :
    a * e i 0 = a 0 i • e 0 0 + a 1 i • e 1 0 := by
  ext r s
  fin_cases i <;> fin_cases r <;> fin_cases s <;>
    simp [e, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]

private theorem row_mul (a : A) (i : Fin 2) :
    e 0 i * a = a i 0 • e 0 0 + a i 1 • e 0 1 := by
  ext r s
  fin_cases i <;> fin_cases r <;> fin_cases s <;>
    simp [e, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]

private theorem tensor_identity (a : A) :
    (∑ i : Fin 2, (a * u i) ⊗ₜ[ℚ] v i) =
      ∑ i : Fin 2, u i ⊗ₜ[ℚ] (v i * a) := by
  change
    (∑ i : Fin 2, TensorProduct.mk ℚ A A (a * u i) (v i)) =
      ∑ i : Fin 2, TensorProduct.mk ℚ A A (u i) (v i * a)
  simp only [Fin.sum_univ_two, u, v, mul_column, row_mul,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  abel

private theorem normalized :
    (∑ i : Fin 2, u i * v i) = 1 := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [u, v, e, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two]

private theorem annihilates (i : Fin 2) :
    u i * e 1 1 = 0 := by
  ext r s
  fin_cases i <;> fin_cases r <;> fin_cases s <;>
    simp [u, e, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two]

private theorem vanishes (y : A) :
    OMA.S_mo_295932.t ℚ A 2 u v (e 1 1 * y) = 0 := by
  classical
  have hs : (∑ i : Fin 2, u i * (e 1 1 * y) * v i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [← mul_assoc, annihilates, zero_mul, zero_mul]
  rw [OMA.S_mo_295932.t, hs,
    dif_pos ((Subalgebra.center ℚ A).zero_mem)]
  change Algebra.trace ℚ (Subalgebra.center ℚ A) 0 = 0
  exact map_zero _

private theorem witness_ne_zero : e 1 1 ≠ (0 : A) := by
  intro h
  have hh := congrArg (fun a : A => a 1 1) h
  simpa [e, Matrix.single] using hh

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295932.main) := by
  intro h
  have hn :=
    (h ℚ OMA.Work.A 2 OMA.Work.u OMA.Work.v
      OMA.Work.tensor_identity OMA.Work.normalized).2
  exact OMA.Work.witness_ne_zero
    (hn (OMA.Work.e 1 1) OMA.Work.vanishes)
