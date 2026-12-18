import OMAStatements.S_mo_499183
import Mathlib
-- Credit: @pankajarm

noncomputable def OMA.blockGL499183 (R : Type) [CommRing R] (r s : ℕ) :
    Matrix.GeneralLinearGroup (Fin r) R × Matrix.GeneralLinearGroup (Fin s) R →*
      Matrix.GeneralLinearGroup (Fin r ⊕ Fin s) R where
  toFun p :=
    { val := Matrix.fromBlocks p.1.val 0 0 p.2.val
      inv := Matrix.fromBlocks p.1.inv 0 0 p.2.inv
      val_inv := by
        rw [Matrix.fromBlocks_multiply]
        simp
      inv_val := by
        rw [Matrix.fromBlocks_multiply]
        simp }
  map_one' := by
    ext : 1
    simp
  map_mul' p q := by
    ext : 1
    simp [Matrix.fromBlocks_multiply]

theorem OMA.solution : type_of% @OMA.S_mo_499183.main := by
  intro R _ r s
  refine ⟨OMA.blockGL499183 R r s, ?_, fun A B => rfl, fun A B => ?_⟩
  · rintro ⟨A, B⟩ ⟨A', B'⟩ h
    have h' := congrArg Units.val h
    change Matrix.fromBlocks A.val 0 0 B.val = Matrix.fromBlocks A'.val 0 0 B'.val at h'
    rw [Matrix.fromBlocks_inj] at h'
    rw [Prod.mk.injEq]
    exact ⟨Units.ext h'.1, Units.ext h'.2.2.2⟩
  · change (Matrix.fromBlocks A.val 0 0 B.val).det = _
    exact Matrix.det_fromBlocks_zero₂₁ _ _ _
