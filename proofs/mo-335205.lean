import OMAStatements.S_mo_335205
import Mathlib.LinearAlgebra.Matrix.Adjugate

theorem OMA.solution : type_of% @OMA.S_mo_335205.main := by
  intro R _ _ n A hdet
  dsimp only
  refine ⟨?_, ?_, Submodule.mkQ_surjective _⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : (A.adjugate * A).mulVec v = 0 := by
      rw [← Matrix.mulVec_mulVec]
      change A.adjugate.mulVec (Matrix.mulVecLin A v) = 0
      rw [hv, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    ext i
    have hi : A.det * v i = 0 := congrFun h1 i
    exact (mul_eq_zero.mp hi).resolve_left hdet
  · rw [LinearMap.exact_iff, Submodule.ker_mkQ]
