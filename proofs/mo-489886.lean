import OMAStatements.S_mo_489886
import Mathlib

-- Problem: mo-489886
-- Upstream: https://mathoverflow.net/questions/489886
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


open OMA.S_mo_489886 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_489886.main := by
  intro K _
  constructor
  · intro R _ _ D ε t he ht htt B rules n m l f g h k a b κ e0 e1
    obtain ⟨prod, d0, d1, skew⟩ := rules
    have vanish (L : R →ₗ[K] K) (hL : ∀ x, L (D x) = 0)
        (mulD : ∀ x y, L (x * D y) = 0) (y : R) :
        L (B (current D f g) y 0) = 0 := by
      rw [skew, map_neg, map_sum, neg_eq_zero]
      apply Finset.sum_eq_zero
      intro j _
      cases j with
      | zero =>
        simp only [pow_zero, one_mul, Function.iterate_zero_apply, current,
          map_sum, Finsupp.finsetSum_apply]
        apply Finset.sum_eq_zero
        intro i _
        rw [prod, d0, map_add, mulD, mulD, add_zero]
      | succ j =>
        rw [Function.iterate_succ_apply', mulD]
    have ev (y : R) : ε (B (current D f g) y 0) = 0 :=
      vanish ε.toLinearMap he (by intro x z; simp [he]) y
    have td (y : R) : t (D (B (current D f g) y 0)) = 0 := by
      apply vanish (t.comp D.toLinearMap) htt _ y
      intro x z
      change t (D (x * D z)) = 0
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, ht, ht]
      simp [he, htt]
    constructor
    · have eq := congrArg ε e1
      rw [AlgHom.commutes] at eq
      change _ = κ at eq
      rw [← eq]
      nth_rw 2 [current]
      simp only [map_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro i _
      simp [prod, d1, he, ev]
    · have eq := congrArg t e0
      have right : t (current D a b) = ∑ i, ε (b i) * t (D (a i)) := by
        simp [current, map_sum, ht, he]
      rw [← right, ← eq]
      nth_rw 2 [current]
      simp only [map_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro i _
      simp [prod, d0, ht, he, ev, td]
  · rintro ⟨f, g, h, k, hf, hg, det⟩
    have zero (p : K[X]) (hp : derivative p = -p) : p = 0 := by
      by_cases deg : p.natDegree = 0
      · rw [derivative_of_natDegree_zero deg] at hp
        exact neg_eq_zero.mp hp.symm
      · have lt := natDegree_derivative_lt deg
        rw [hp, natDegree_neg] at lt
        exact (lt_irrefl _ lt).elim
    simp [zero f hf, zero g hg] at det
