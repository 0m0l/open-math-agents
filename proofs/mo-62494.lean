import OMAStatements.S_mo_62494
import Mathlib

-- Problem: mo-62494
-- Upstream: https://mathoverflow.net/questions/62494
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_62494

theorem OMA.solution : type_of% @OMA.S_mo_62494.main := by
  intro X N s z w
  have diag (x : X) : bergmanKernel s x x = ↑(∑ i, ‖s i x‖ ^ 2) := by
    unfold bergmanKernel
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have bound : ‖bergmanKernel s z w‖ ^ 2 ≤
      (bergmanKernel s z z).re * (bergmanKernel s w w).re := by
    rw [diag, diag, Complex.ofReal_re, Complex.ofReal_re]
    refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ‖s i z‖) (fun i => ‖s i w‖))
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold bergmanKernel
    simpa only [norm_mul, norm_star] using
      (norm_sum_le Finset.univ (fun i => s i z * star (s i w)))
  refine ⟨?_, ?_, ?_, bound, ?_⟩
  · simp only [bergmanKernel, star_sum, star_mul, star_star]
  · rw [diag, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [diag, Complex.ofReal_im]
  · intro m
    rw [norm_pow, pow_right_comm, ← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) bound m
