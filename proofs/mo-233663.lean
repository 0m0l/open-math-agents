import OMAStatements.S_mo_233663

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/342379
/-!
A constant-coefficient ODE with distinct characteristic roots, as in MO 233663.
Polynomial evaluation gives the differential equation. Dedekind independence
applies because differentiation at zero separates the characters.
This shortens the proof by @xor2k using the bundled exponential homomorphism.
-/
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_233663.main := by
  intro n r hr p e
  constructor
  · intro i x
    have root : p.eval (r i) = 0 := by
      simp only [p, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [eval_eq_sum_range' (show p.natDegree < n+1 by simp [p])] at root
    simp only [e, iteratedDeriv_cexp_const_mul, ← mul_assoc, ← Finset.sum_mul, root, zero_mul]
  · let χ := fun i => Complex.expMonoidHom.comp (AddMonoidHom.mulLeft (r i)).toMultiplicative
    refine (linearIndependent_monoidHom (Multiplicative ℂ) ℂ).comp χ ?_
    intro i j h
    apply hr
    have eq : e i = e j := congrArg DFunLike.coe h
    simpa [e, iteratedDeriv_cexp_const_mul, -iteratedDeriv_one] using
      congrArg (fun f : ℂ → ℂ => iteratedDeriv 1 f 0) eq
