import OMAStatements.S_mo_350392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350392.main := by
  intro 𝕜 E _ _ _ b eig heig α hα0 hα1 u
  have : CompleteSpace E := b.repr.toIsometryEquiv.completeSpace
  have hv := b.orthonormal
  have key : (Summable (fun n : ℕ => ((eig n ^ α : ℝ) : 𝕜) • (inner 𝕜 (b n) u • b n))) ↔
      Summable (fun n : ℕ => eig n ^ (2 * α) * ‖inner 𝕜 (b n) u‖ ^ 2) := by
    have h := hv.orthogonalFamily.summable_iff_norm_sq_summable
      (fun n : ℕ => ((eig n ^ α : ℝ) : 𝕜) * inner 𝕜 (b n) u)
    have e1 : (fun n : ℕ => ((eig n ^ α : ℝ) : 𝕜) • (inner 𝕜 (b n) u • b n)) =
        fun n => (LinearIsometry.toSpanSingleton 𝕜 E (hv.1 n))
          (((eig n ^ α : ℝ) : 𝕜) * inner 𝕜 (b n) u) := by
      funext n
      rw [LinearIsometry.toSpanSingleton_apply, smul_smul]
    have e2 : (fun n : ℕ => ‖((eig n ^ α : ℝ) : 𝕜) * inner 𝕜 (b n) u‖ ^ 2) =
        fun n => eig n ^ (2 * α) * ‖inner 𝕜 (b n) u‖ ^ 2 := by
      funext n
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (heig n) _), mul_pow,
        ← Real.rpow_natCast (eig n ^ α) 2, ← Real.rpow_mul (heig n)]
      congr 2
      push_cast; ring
    rw [e1, h, e2]
  refine ⟨key, fun hdir => ?_⟩
  rw [key]
  have e3 : (fun n : ℕ => eig n ^ (2 * α) * ‖inner 𝕜 (b n) u‖ ^ 2) =
      fun n : ℕ => Real.pi ^ (4 * α) * ((n + 1 : ℝ) ^ (4 * α) * ‖inner 𝕜 (b n) u‖ ^ 2) := by
    funext n
    rw [hdir n, ← Real.rpow_natCast (Real.pi * (n + 1 : ℝ)) 2, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    push_cast
    rw [show (2 : ℝ) * (2 * α) = 4 * α by ring]
    ring
  rw [e3, summable_mul_left_iff (by positivity)]
