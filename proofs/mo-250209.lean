import OMAStatements.S_mo_250209
import Mathlib

/-!
The evaluated characteristic polynomial is the determinant of `t - (multiplication by bS)`,
which is multiplication by `t - bS`. On a finite free module an endomorphism is a unit iff its
determinant is, and left multiplication by an element is a unit iff the element is.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_250209.main := by
  intro R B S _ _ _ _ _ _ _ _ b t bS
  have : Module.Free S (S ⊗[R] B) := Module.free_of_flat_of_isLocalRing
  rw [LinearMap.eval_charpoly, ← LinearMap.isUnit_iff_isUnit_det,
    ← (Algebra.lmul S (S ⊗[R] B)).commutes t, ← map_sub, Algebra.lmul_isUnit_iff]
