import OMAStatements.S_mo_501362
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_501362.main := by
  intro lam hlam
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    ext k
    rw [← mul_assoc, Real.mul_self_sqrt (hlam k)]
  · intro u v
    congr 1
    ext k
    ring
  · intro u
    refine tsum_nonneg (fun k => ?_)
    have : Real.sqrt (lam k) * u k * u k = Real.sqrt (lam k) * (u k) ^ 2 := by ring
    rw [this]
    exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  · intro u
    congr 1
    ext k
    rw [mul_pow, Real.sq_sqrt (hlam k)]
    ring
  · intro μ hμ hsq k
    have h1 := congr_fun (hsq (fun _ => 1)) k
    simp only [mul_one] at h1
    rw [← h1, ← sq, Real.sqrt_sq (hμ k)]
