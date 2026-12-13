import OMAStatements.S_mo_500098
import Mathlib

def OMA.Aunit : GL (Fin 2) ℤ :=
  ⟨!![-56, 15; -15, 4], !![4, -15; 15, -56], by decide, by decide⟩


theorem OMA.solution : type_of% @OMA.S_mo_500098.main := by
  refine ⟨OMA.Aunit, ?_, ?_⟩
  · intro X
    have h1 : ((OMA.Aunit : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ZMod 15) = (4 : ZMod 15) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 15)) := by
      decide
    have h2 : (((OMA.Aunit⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ZMod 15) = (4 : ZMod 15) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 15)) := by
      decide
    have key : ∀ M N : Matrix (Fin 2) (Fin 2) ℤ, (M * N).map (Int.cast : ℤ → ZMod 15) = M.map (Int.cast : ℤ → ZMod 15) * N.map (Int.cast : ℤ → ZMod 15) := fun M N => Matrix.map_mul (f := Int.castRingHom (ZMod 15))
    rw [key, key, h1, h2]
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    have : (4 : ZMod 15) * 4 = 1 := by decide
    rw [this, one_smul]
  · intro B hB
    constructor
    · rintro rfl
      have := congrFun (congrFun hB 0) 0
      revert this
      decide
    · rintro rfl
      have := congrFun (congrFun hB 0) 0
      revert this
      decide
