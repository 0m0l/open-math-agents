import OMAStatements.S_mo_160810

open OMA.S_mo_160810

theorem OMA.solution : type_of% @OMA.S_mo_160810.main := by
  constructor
  · intro R A _ _ _ q T h
    dsimp
    have hc : (↑q⁻¹ : R) * ((q : R) - 1) = 1 - (↑q⁻¹ : R) := by
      rw [mul_sub, q.inv_mul, mul_one]
    have hs : (↑q⁻¹ : R) • (T * T) - (1 - (↑q⁻¹ : R)) • T = 1 := by
      rw [h, smul_add, smul_smul, smul_smul, hc, q.inv_mul, one_smul,
        add_comm, add_sub_cancel_right]
    exact ⟨by simpa only [mul_sub, Algebra.mul_smul_comm, mul_one] using hs,
      by simpa only [sub_mul, Algebra.smul_mul_assoc, one_mul] using hs⟩
  · intro R _ q a z hz
    dsimp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v w
      apply Prod.ext <;> dsimp [heckeMul] <;> ring
    · intro u v
      apply Prod.ext <;> dsimp [heckeMul] <;> ring
    · intro u
      constructor <;> apply Prod.ext <;> dsimp [heckeMul] <;> ring
    · apply Prod.ext <;> dsimp [heckeMul] <;> ring
    · apply Prod.ext
      · simpa [heckeMul] using q.mul_inv
      · dsimp [heckeMul]
        ring
    · dsimp [markov2, heckeMul]
      ring
    · calc
        _ = (↑q⁻¹ : R) * z * (1 + (1 - (q : R)) * z) := by
          dsimp [markov2]
          ring
        _ = _ := by
          rw [hz]
          ring
