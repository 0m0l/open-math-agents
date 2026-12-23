import OMAStatements.S_mo_480508
import Mathlib

-- Problem: mo-480508
-- Upstream: https://mathoverflow.net/questions/480508
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_480508.main := by
  intro X K L _ _ ι O h0 h1 deg hdeg n hn g
  constructor
  · intro h
    by_contra hne
    have hcard : 1 < Fintype.card (Fin n × Fin n) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      have : 2 ≤ n := by omega
      exact lt_of_lt_of_le (by decide : 1 < 2 * 2) (Nat.mul_le_mul this this)
    have hdet : ∀ x, (OMA.S_mo_480508.adjoint (g x)).det = 1 := by
      intro x
      unfold OMA.S_mo_480508.adjoint
      rw [Matrix.det_kronecker, Matrix.det_transpose, ← mul_pow, ← Matrix.det_mul,
        Units.inv_mul, Matrix.det_one, one_pow]
    have key := h 1 Nat.one_pos hcard
      (Matrix.of fun p _ => (1 : Matrix (Fin n) (Fin n) K) p.2 p.1) (fun _ => 1) (by
        intro x
        refine ⟨Matrix.of fun p _ => (1 : Matrix (Fin n) (Fin n) (L x)) p.2 p.1,
          Matrix.of fun _ p => if p = (⟨0, hn⟩, ⟨0, hn⟩) then 1 else 0, ?_, ?_, ?_, ?_⟩
        · intro i j
          rw [Matrix.of_apply, Matrix.one_apply]
          split_ifs
          · exact h1 x
          · exact h0 x
        · intro i j
          rw [Matrix.of_apply]
          split_ifs
          · exact h1 x
          · exact h0 x
        · ext i j
          rw [Subsingleton.elim i j, Matrix.mul_apply]
          simp
        · have hv : OMA.S_mo_480508.adjoint (g x) *ᵥ
              Matrix.vec (1 : Matrix (Fin n) (Fin n) (L x)) = Matrix.vec 1 := by
            unfold OMA.S_mo_480508.adjoint
            rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose, Matrix.mul_one,
              Units.mul_inv]
          ext p j
          have hp := congrFun hv p
          rw [Units.val_one, Matrix.mul_one]
          refine Eq.trans hp ?_
          rw [Matrix.map_apply, Matrix.of_apply, Matrix.vec, Matrix.one_apply, Matrix.one_apply]
          split_ifs <;> simp)
    simp only [hdet, Units.val_one, Matrix.det_one, hdeg, zero_mul, lt_irrefl] at key
  · rintro rfl r h0r hr
    simp at hr
    omega
