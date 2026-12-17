import OMAStatements.S_mo_402560
import Mathlib

/-!
Proof of mo-402560. Take `J = (X - 1)`, a proper ideal. The condition for `P = X - 1` says
`f' = f`, so `t ↦ f(t) e^(-t)` has zero derivative and `f(t) = f(0) e^t`; periodicity gives
`f(0) e = f(0)`, hence `f(0) = 0` and `f = 0`.
-/

open OMA.S_mo_402560 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_402560.main := by
  refine ⟨Ideal.span {X - C 1}, ?_, ?_⟩
  · intro h
    rw [Ideal.span_singleton_eq_top] at h
    exact Polynomial.not_isUnit_X_sub_C 1 h
  · intro f hf hper hJ
    have hP := hJ (X - C 1) (Ideal.subset_span rfl)
    have hdiff : Differentiable ℝ f := (hf 1).differentiable (by norm_num)
    have hder : ∀ t, deriv f t = f t := by
      intro t
      have := hP t
      rw [natDegree_X_sub_C, Finset.sum_range_succ, Finset.sum_range_one] at this
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, coeff_X_one, coeff_C_succ,
        iteratedDeriv_zero, iteratedDeriv_one, zero_sub, sub_zero, one_mul, neg_mul] at this
      linear_combination this
    let g : ℝ → ℂ := fun t => f t * Complex.exp (-(t : ℂ))
    have hg : ∀ t, HasDerivAt g 0 t := by
      intro t
      have he : HasDerivAt (fun s : ℝ => Complex.exp (-(s : ℂ))) (-Complex.exp (-(t : ℂ))) t := by
        have h1 : HasDerivAt (fun s : ℝ => -(s : ℂ)) (-1) t := (hasDerivAt_id t).ofReal_comp.neg
        have := h1.cexp
        convert this using 1
        ring
      have := (hdiff t).hasDerivAt.mul he
      exact this.congr_deriv (by rw [hder t]; ring)
    have hgd : Differentiable ℝ g := fun t => (hg t).differentiableAt
    have hconst : ∀ t, g t = g 0 := fun t =>
      is_const_of_deriv_eq_zero hgd (fun s => (hg s).deriv) t 0
    have hf0 : f 0 = 0 := by
      have h1 := hconst 1
      have hp := hper 0
      simp only [zero_add] at hp
      simp only [g, Complex.ofReal_one, Complex.ofReal_zero, neg_zero, Complex.exp_zero,
        mul_one, hp] at h1
      have hne : Complex.exp (-1) ≠ 1 := by
        intro h
        have h2 : (Real.exp (-1) : ℂ) = 1 := by rw [Complex.ofReal_exp]; push_cast; exact h
        have h3 : Real.exp (-1) = 1 := by exact_mod_cast h2
        have h4 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
        linarith
      have : f 0 * (Complex.exp (-1) - 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd (sub_eq_zero.1 h) hne
    funext t
    have h1 := hconst t
    simp only [g, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one, hf0] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h (Complex.exp_ne_zero _)
