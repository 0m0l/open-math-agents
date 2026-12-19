import OMAStatements.S_mo_149348
import Mathlib

open scoped TensorProduct BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_149348.main := by
  intro A n _ _ _ _ _ u hcomul hleft _
  let E : Matrix n n A := fun i j =>
    algebraMap ℂ A (Coalgebra.counit (R := ℂ) (A := A) (u i j))
  have hEu : u * E = u := by
    ext i j
    have h := Coalgebra.lTensor_counit_comul (R := ℂ) (A := A) (u i j)
    rw [hcomul i j] at h
    have h' :
        (∑ k, (Coalgebra.counit (R := ℂ) (A := A) (u k j)) • u i k) = u i j := by
      simpa using congrArg (fun x => (TensorProduct.rid ℂ A) x) h
    rw [Matrix.mul_apply]
    calc
      (∑ k, u i k * E k j)
          = ∑ k, (Coalgebra.counit (R := ℂ) (A := A) (u k j)) • u i k := by
              apply Finset.sum_congr rfl
              intro k _
              dsimp [E]
              rw [Algebra.smul_def]
              rw [Algebra.commutes]
      _ = u i j := h'
  have hE : E = 1 := by
    calc
      E = 1 * E := by rw [one_mul]
      _ = (Matrix.conjTranspose u * u) * E := by rw [hleft]
      _ = Matrix.conjTranspose u * (u * E) := by rw [mul_assoc]
      _ = Matrix.conjTranspose u * u := by rw [hEu]
      _ = 1 := hleft
  have hSu (i j : n) :
      (∑ k, u i k * HopfAlgebra.antipode (R := ℂ) (A := A) (u k j)) =
        algebraMap ℂ A (Coalgebra.counit (R := ℂ) (A := A) (u i j)) := by
    have h := LinearMap.congr_fun
      (HopfAlgebra.mul_antipode_lTensor_comul (R := ℂ) (A := A)) (u i j)
    simp only [LinearMap.comp_apply] at h
    rw [hcomul i j] at h
    simpa using h
  have hSu_mat :
      u * u.map (fun x => HopfAlgebra.antipode (R := ℂ) (A := A) x) = 1 := by
    ext i j
    have h := hSu i j
    have h' :
        (∑ k, u i k * HopfAlgebra.antipode (R := ℂ) (A := A) (u k j)) = E i j := by
      simpa [E] using h
    rw [hE] at h'
    simpa [Matrix.mul_apply, Matrix.map_apply] using h'
  calc
    u.map (fun x => HopfAlgebra.antipode (R := ℂ) (A := A) x) =
        1 * u.map (fun x => HopfAlgebra.antipode (R := ℂ) (A := A) x) := by
          rw [one_mul]
    _ = (Matrix.conjTranspose u * u) *
        u.map (fun x => HopfAlgebra.antipode (R := ℂ) (A := A) x) := by
          rw [hleft]
    _ = Matrix.conjTranspose u *
        (u * u.map (fun x => HopfAlgebra.antipode (R := ℂ) (A := A) x)) := by
          rw [mul_assoc]
    _ = Matrix.conjTranspose u * 1 := by rw [hSu_mat]
    _ = Matrix.conjTranspose u := by rw [mul_one]
