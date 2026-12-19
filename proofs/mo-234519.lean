import OMAStatements.S_mo_234519
import Mathlib

namespace OMA.W292

def x : Equiv.Perm (Fin 6) := ⟨![0,1,2,3,5,4], ![0,1,2,3,5,4], by decide, by decide⟩
def y : Equiv.Perm (Fin 6) := ⟨![1,2,4,5,0,3], ![4,0,1,5,2,3], by decide, by decide⟩
def gen : Bool → Equiv.Perm (Fin 6) := fun b => if b then x else y

def rho : Equiv.Perm (Fin 6) →* Matrix (Fin 6) (Fin 6) ℚ where
  toFun g := (g.permMatrix ℚ).transpose
  map_one' := by simp
  map_mul' a b := by rw [Matrix.permMatrix_mul, Matrix.transpose_mul]

def v : Fin 6 → ℚ := ![1,-2,4,-5,-8,10]

theorem hv : Matrix.vecMul v ((5:ℚ) • rho x + (6:ℚ) • rho y + (7:ℚ) • (1 : Matrix (Fin 6) (Fin 6) ℚ)) = 0 := by
  decide +kernel

end OMA.W292

open OMA.W292 in
theorem OMA.solution : type_of% @OMA.S_mo_234519.main := by
  let F : FreeGroup Bool →* Equiv.Perm (Fin 6) := FreeGroup.lift gen
  refine ⟨F.range, inferInstance, inferInstance, F.rangeRestrict, F.rangeRestrict_surjective, ?_⟩
  rintro ⟨h, hh⟩
  let φ : MonoidAlgebra ℚ F.range →ₐ[ℚ] Matrix (Fin 6) (Fin 6) ℚ :=
    MonoidAlgebra.lift ℚ _ F.range (rho.comp F.range.subtype)
  have h1 := congrArg φ hh
  rw [map_mul, map_add, map_add, map_one] at h1
  simp only [φ, MonoidAlgebra.lift_single] at h1
  have hx : rho.comp F.range.subtype (F.rangeRestrict (FreeGroup.of true)) = rho x := by
    simp [F, gen]
  have hy : rho.comp F.range.subtype (F.rangeRestrict (FreeGroup.of false)) = rho y := by
    simp [F, gen]
  rw [hx, hy, map_one] at h1
  have h0 : v = 0 := by
    calc v = Matrix.vecMul v 1 := (Matrix.vecMul_one v).symm
      _ = 0 := by rw [← h1, ← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul]
  have h2 := congrFun h0 0
  simp [v] at h2
