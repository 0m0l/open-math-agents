import OMAStatements.S_mo_231938
import Mathlib

/-!
Scalar matrices commute with everything. Conversely, commuting with the unitary diagonal sign
matrices forces the off-diagonal entries to vanish, and commuting with the permutation matrix of
a transposition (swap a b) forces the diagonal entries at a and b to agree.
-/

theorem OMA.solution : type_of% @OMA.S_mo_231938.main := by
  intro n A
  constructor
  · intro h
    have hD : ∀ a : Fin n,
        Matrix.diagonal (fun j => if j = a then (-1 : ℂ) else 1) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      intro a
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext j
      by_cases hj : j = a <;> simp [hj]
    have hoff : ∀ a b : Fin n, a ≠ b → A a b = 0 := by
      intro a b hab
      have e := congrFun (congrFun (h _ (hD a)) a) b
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at e
      have e2 : A a b * 1 = -1 * A a b := by simpa [Ne.symm hab] using e
      linear_combination e2 / 2
    have hdiag : ∀ a b : Fin n, A a a = A b b := by
      intro a b
      by_cases hab : a = b
      · rw [hab]
      have hP : (Equiv.swap a b).toPEquiv.toMatrix ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        show (Equiv.swap a b).permMatrix ℂ ∈ Matrix.unitaryGroup (Fin n) ℂ
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
          Matrix.permMatrix_one]
      have e := congrFun (congrFun (h _ hP) a) b
      rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul] at e
      simpa [Matrix.submatrix_apply, Equiv.symm_swap, Equiv.swap_apply_left,
        Equiv.swap_apply_right] using e
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by ext i; exact i.elim0⟩
    · refine ⟨A ⟨0, hn⟩ ⟨0, hn⟩, ?_⟩
      ext a b
      rw [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs with hab
      · rw [hab]
        exact hdiag b ⟨0, hn⟩
      · exact hoff a b hab
  · rintro ⟨c, rfl⟩ U _
    exact (Matrix.scalar_commute c (fun r' => Commute.all c r') U).eq
