import OMAStatements.S_mo_209411

open OMA.S_mo_209411

open Finset Matrix

theorem OMA.solution : type_of% @OMA.S_mo_209411.main := by
  intro N P w f hw _ _ _ rev n i
  have sem : SemiconjBy (diagonal w) P P.transpose := by
    ext j k
    simp [SemiconjBy,rev j k, mul_comm, transpose_apply]
  have sn := sem.pow_right n
  have balance (j k : Fin N) : w k * (P ^ n) k j = w j * (P ^ n) j k := by
    simpa [← transpose_pow, transpose_apply, mul_comm] using congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M k j) sn.eq
  have back (j : Fin N) : backwards (P^n) w f j = (P^n).mulVec f j := by
    unfold backwards
    simp_rw [balance j, mul_assoc]
    rw [← Finset.mul_sum]
    simp [mulVec, dotProduct, (hw j).ne']
  simp_rw [back]
  rw [show 2*n=n+n by omega, pow_add, ← mulVec_mulVec]
  rfl
