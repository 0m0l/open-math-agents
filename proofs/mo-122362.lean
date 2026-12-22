import OMAStatements.S_mo_122362

theorem OMA.solution : type_of% @OMA.S_mo_122362.main := by
  intro n a x f f' hx hf
  have hcomp : ∀ t : ℝ, HasDerivAt (fun s => f (x s)) (f' (x t) (a (x t))) t := fun t =>
    (hf (x t)).comp_hasDerivAt t (hx t)
  constructor
  · intro hconst t
    have hzero : HasDerivAt (fun s => f (x s)) 0 t := by
      have hfun : (fun s => f (x s)) = fun _ => f (x 0) := funext hconst
      rw [hfun]
      exact hasDerivAt_const t (f (x 0))
    exact (hcomp t).unique hzero
  · intro hzero t
    have hdiff : Differentiable ℝ (fun s => f (x s)) := fun s => (hcomp s).differentiableAt
    have hderiv : ∀ s : ℝ, deriv (fun u => f (x u)) s = 0 := fun s => by
      rw [(hcomp s).deriv, hzero s]
    exact is_const_of_deriv_eq_zero hdiff hderiv t 0
