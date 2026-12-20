import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2

-- Credit: @longvvy

/-!
# Every simple zero of `riemannZeta` on the critical line is a distinct zero

For `1 ≤ T`, all nontrivial zeros of `riemannZeta` with imaginary part in `(T, 2 * T]` lie inside
the closed ball of radius `1 + 2 * T` centered at `0`, hence form a finite set by
`Bornology.IsBounded.finite_riemannZeta_zeros`. Monotonicity of `Set.ncard` on the subset of simple
zeros on the critical line yields `Ns riemannZeta T (2 * T) ≤ Nd riemannZeta T (2 * T)`.
-/

open ZetaZeros

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2.H1 := by
  intro T hT
  have hfin : (nontrivialZeros riemannZeta T (2 * T)).Finite := by
    refine ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + 2 * T)).finite_riemannZeta_zeros).subset ?_
    intro s hs
    rcases hs with ⟨hzeta, hre0, hre1, him0, him1⟩
    refine ⟨?_, hzeta⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have hre_abs : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have him_abs : |s.im| ≤ 2 * T := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  exact Set.ncard_le_ncard (fun _ hs => hs.1) hfin
