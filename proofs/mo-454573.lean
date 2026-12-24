import OMAStatements.S_mo_454573
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open OMA.S_mo_454573

theorem OMA.solution : type_of% @OMA.S_mo_454573.main := by
  intro V hV hV'
  have hdu : ∀ x : ℝ, HasDerivAt (gibbs V) (-(gibbs V x * deriv V x)) x := by
    intro x
    have h1 : HasDerivAt (fun t => Real.exp (-V t))
        (Real.exp (-V x) * (-deriv V x)) x :=
      ((hV x).hasDerivAt.neg).exp
    have hval : Real.exp (-V x) * (-deriv V x) = -(gibbs V x * deriv V x) := by
      unfold gibbs
      ring
    exact hval ▸ h1
  have hflux : ∀ x : ℝ, gibbs V x * deriv V x + deriv (gibbs V) x = 0 := by
    intro x
    rw [(hdu x).deriv]
    ring
  have hfp : ∀ x : ℝ,
      deriv (fun t => gibbs V t * deriv V t) x + deriv (deriv (gibbs V)) x = 0 := by
    intro x
    have hfun : deriv (gibbs V) = fun t => -(gibbs V t * deriv V t) :=
      funext fun t => (hdu t).deriv
    rw [hfun]
    have hd : DifferentiableAt ℝ (fun t => gibbs V t * deriv V t) x :=
      (hdu x).differentiableAt.mul (hV' x)
    have hneg : HasDerivAt (fun t => -(gibbs V t * deriv V t))
        (-(deriv (fun t => gibbs V t * deriv V t) x)) x :=
      hd.hasDerivAt.neg
    rw [hneg.deriv]
    ring
  exact ⟨hflux, hfp⟩
