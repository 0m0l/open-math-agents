import OMAStatements.S_mo_134600

open OMA.S_mo_134600

namespace OMA.P_mo_134600

lemma key (xi : Bool) (t : ℂ) (ht : t ≠ 0) (hw : weight xi t ≠ 0) :
    completed xi t = weight xi t * riemannZeta t := by
  have hG : Complex.Gammaℝ t ≠ 0 := by
    intro h
    apply hw
    simp only [weight, h, mul_zero]
  rw [riemannZeta_def_of_ne_zero ht]
  unfold completed weight
  calc (if xi then t * (t - 1) / 2 else 1) * completedRiemannZeta t
      = (if xi then t * (t - 1) / 2 else 1) * completedRiemannZeta t
          * (Complex.Gammaℝ t / Complex.Gammaℝ t) := by rw [div_self hG, mul_one]
    _ = _ := by ring

lemma symm (xi : Bool) (t : ℂ) : completed xi (1 - t) = completed xi t := by
  unfold completed
  rw [completedRiemannZeta_one_sub]
  cases xi
  · simp
  · simp only [↓reduceIte]
    ring

lemma hasDeriv (xi : Bool) (a : ℂ) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hd : DifferentiableAt ℂ (weight xi) a) (hw : weight xi a ≠ 0) :
    HasDerivAt (completed xi)
      (deriv (weight xi) a * riemannZeta a + weight xi a * deriv riemannZeta a) a := by
  have hz := (differentiableAt_riemannZeta ha1).hasDerivAt
  have h := hd.hasDerivAt.mul hz
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds ha0, hd.continuousAt.eventually_ne hw] with t h0 h1
  exact key xi t h0 h1

end OMA.P_mo_134600

theorem OMA.solution : type_of% @OMA.S_mo_134600.main := by
  intro xi s hs0 hs1 hd hd' hw hw' D N hD
  have h1 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have h2 : 1 - s ≠ 1 := by
    intro h
    apply hs0
    linear_combination -h
  have hA := OMA.P_mo_134600.hasDeriv xi s hs0 hs1 hd hw
  have hB := OMA.P_mo_134600.hasDeriv xi (1 - s) h1 h2 hd' hw'
  have hR := hB.comp s ((hasDerivAt_id s).const_sub 1)
  have hfun : (completed xi ∘ HSub.hSub 1) = completed xi :=
    funext fun t => OMA.P_mo_134600.symm xi t
  rw [hfun] at hR
  have heq := hA.unique hR
  have kS := OMA.P_mo_134600.key xi s hs0 hw
  have kT := OMA.P_mo_134600.key xi (1 - s) h1 hw'
  have sy := OMA.P_mo_134600.symm xi s
  have e1 : completed xi s * (deriv (weight xi) s / weight xi s)
      = deriv (weight xi) s * riemannZeta s := by
    calc _ = deriv (weight xi) s * riemannZeta s * (weight xi s / weight xi s) := by
          rw [kS]; ring
      _ = _ := by rw [div_self hw, mul_one]
  have e2 : completed xi s * (deriv (weight xi) (1 - s) / weight xi (1 - s))
      = deriv (weight xi) (1 - s) * riemannZeta (1 - s) := by
    calc _ = deriv (weight xi) (1 - s) * riemannZeta (1 - s)
          * (weight xi (1 - s) / weight xi (1 - s)) := by
          rw [← sy, kT]; ring
      _ = _ := by rw [div_self hw', mul_one]
  have hCD : completed xi s * D + N = 0 := by
    simp only [D, N]
    linear_combination e1 + e2 + heq
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff hD]
    linear_combination hCD
  · constructor
    · intro h
      linear_combination hCD - D * h
    · intro h
      have hm : completed xi s * D = 0 := by linear_combination hCD - h
      exact (mul_eq_zero.mp hm).resolve_right hD
