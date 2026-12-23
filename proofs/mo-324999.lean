import OMAStatements.S_mo_324999
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

private lemma iteratedDeriv_comp_two_sub (f : ℝ → ℝ)
    (hdiff : ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n f)) (n : ℕ) :
    ∀ s : ℝ, iteratedDeriv n (fun t => f (2 - t)) s = (-1 : ℝ) ^ n * iteratedDeriv n f (2 - s) := by
  induction n with
  | zero =>
    intro s
    simp
  | succ n ih =>
    intro s
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun t => f (2 - t)) =
        fun t => (-1 : ℝ) ^ n * iteratedDeriv n f (2 - t) :=
      funext ih
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => 2 - t) (-1) s :=
      (hasDerivAt_id s).const_sub (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => iteratedDeriv n f (2 - t))
        (deriv (iteratedDeriv n f) (2 - s) * -1) s :=
      (hdiff n (2 - s)).hasDerivAt.comp s h1
    have h3 : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ n * iteratedDeriv n f (2 - t))
        ((-1 : ℝ) ^ n * (deriv (iteratedDeriv n f) (2 - s) * -1)) s :=
      h2.const_mul ((-1 : ℝ) ^ n)
    rw [h3.deriv, pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_324999.main := by
  intro f hdiff hsym i hi
  have h1 := iteratedDeriv_comp_two_sub f hdiff i 1
  have hfeq : (fun t => f (2 - t)) = f := funext hsym
  rw [hfeq, show (2 : ℝ) - 1 = 1 by norm_num, hi.neg_one_pow] at h1
  linarith
