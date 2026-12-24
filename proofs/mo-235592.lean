import OMAStatements.S_mo_235592
import Mathlib

-- Problem: mo-235592
-- Upstream: https://mathoverflow.net/questions/235592
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open TensorProduct


theorem OMA.solution : type_of% @OMA.S_mo_235592.main := by
  constructor
  · intro A _ x
    rw [← (TensorProduct.comm ℤ A ℚ).map_eq_zero_iff, TensorProduct.comm_tmul]
    change TensorProduct.mk ℤ ℚ A 1 x = 0 ↔ _
    rw [IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨_, Int.natAbs_pos.2 (nonZeroDivisors.coe_ne_zero n), natAbs_nsmul_eq_zero.2 hn⟩
    · rintro ⟨n, h0, hn⟩
      exact ⟨⟨n, mem_nonZeroDivisors_of_ne_zero (ne_of_gt (Int.natCast_pos.mpr h0))⟩,
        (natCast_zsmul _ _).trans hn⟩
  · intro K G V _ _ _ _ k hk ρ
    constructor
    · intro h g
      apply LinearEquiv.ext
      intro v
      exact congrArg (fun e : (Fin k → V) ≃ₗ[K] (Fin k → V) =>
        e (fun _ => v) ⟨0, hk⟩) (h g)
    · intro h g
      apply LinearEquiv.ext
      intro v
      funext i
      change ρ g (v i) = v i
      rw [h g]
      rfl
