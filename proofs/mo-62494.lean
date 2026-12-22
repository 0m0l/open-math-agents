import OMAStatements.S_mo_62494
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open OMA.S_mo_62494

private lemma re_bergman_diag {X : Type} {N : ℕ} (s : Fin N → X → ℂ) (z : X) :
    (bergmanKernel s z z).re = ∑ i : Fin N, ‖s i z‖ ^ 2 := by
  unfold bergmanKernel
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem OMA.solution : type_of% @OMA.S_mo_62494.main := by
  intro X N s z w
  have hsymm : bergmanKernel s w z = star (bergmanKernel s z w) := by
    unfold bergmanKernel
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul, star_star]
  have hdiag_re : 0 ≤ (bergmanKernel s z z).re := by
    rw [re_bergman_diag]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hdiag_im : (bergmanKernel s z z).im = 0 := by
    unfold bergmanKernel
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  have hcs : ‖bergmanKernel s z w‖ ^ 2 ≤
      (bergmanKernel s z z).re * (bergmanKernel s w w).re := by
    rw [re_bergman_diag s z, re_bergman_diag s w]
    have h1 : ‖bergmanKernel s z w‖ ≤ ∑ i : Fin N, ‖s i z‖ * ‖s i w‖ := by
      unfold bergmanKernel
      calc ‖∑ i : Fin N, s i z * star (s i w)‖
          ≤ ∑ i : Fin N, ‖s i z * star (s i w)‖ := norm_sum_le _ _
        _ = ∑ i : Fin N, ‖s i z‖ * ‖s i w‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_mul, norm_star]
    calc ‖bergmanKernel s z w‖ ^ 2
        ≤ (∑ i : Fin N, ‖s i z‖ * ‖s i w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ i : Fin N, ‖s i z‖ ^ 2) * (∑ i : Fin N, ‖s i w‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖s i z‖) (fun i => ‖s i w‖)
  refine ⟨hsymm, hdiag_re, hdiag_im, hcs, fun m => ?_⟩
  rw [norm_pow, ← pow_mul, mul_comm, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) hcs m
