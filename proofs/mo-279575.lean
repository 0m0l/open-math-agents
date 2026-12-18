import OMAStatements.S_mo_279575
import Mathlib

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_279575.main := by
  have hdiff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ Real.Gamma x := fun x hx =>
    Real.differentiableAt_Gamma (fun m h => by
      have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      rw [h] at hx; linarith)
  have hpos : ∀ x : ℝ, 0 < x → 0 < Real.Gamma x := fun x hx => Real.Gamma_pos_of_pos hx
  have hconv : StrictConvexOn ℝ (Ioi 0) (Real.log ∘ Real.Gamma) := by
    have h1 : ConvexOn ℝ (Ioi 0) (fun x => Real.log (Real.Gamma (1 + x))) := by
      have := Real.convexOn_log_Gamma.translate_right 1
      refine this.subset ?_ (convex_Ioi 0)
      intro x hx
      simp only [mem_preimage, mem_Ioi] at hx ⊢
      linarith
    have h2 : StrictConvexOn ℝ (Ioi 0) (fun x => -Real.log x) := strictConcaveOn_log_Ioi.neg
    refine (h1.add_strictConvexOn h2).congr ?_
    intro x hx
    have hx' : (0 : ℝ) < x := hx
    simp only [Pi.add_apply, Function.comp_apply]
    rw [add_comm 1 x, Real.Gamma_add_one (ne_of_gt hx'),
      Real.log_mul (ne_of_gt hx') (hpos x hx').ne']
    ring
  have hderiv : ∀ x : ℝ, 0 < x → deriv (Real.log ∘ Real.Gamma) x = OMA.S_mo_279575.digamma x := by
    intro x hx
    have := ((hdiff x hx).hasDerivAt).log (hpos x hx).ne'
    show deriv (fun y => Real.log (Real.Gamma y)) x = _
    rw [this.deriv]
    unfold OMA.S_mo_279575.digamma
    rw [logDeriv_apply]
  have hmono : StrictMonoOn OMA.S_mo_279575.digamma (Ioi 0) := by
    have := hconv.strictMonoOn_deriv (fun x hx => (hdiff x hx).log (hpos x hx).ne')
    intro a ha b hb hab
    rw [← hderiv a ha, ← hderiv b hb]
    exact this ha hb hab
  obtain ⟨x₀, hx₀, hd⟩ := exists_deriv_eq_zero (show (1 : ℝ) < 2 by norm_num)
    (fun x hx => (hdiff x (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (by rw [Real.Gamma_one, Real.Gamma_two])
  have hpos0 : 0 < x₀ := by linarith [hx₀.1]
  have hz : OMA.S_mo_279575.digamma x₀ = 0 := by
    unfold OMA.S_mo_279575.digamma
    rw [logDeriv_apply, hd, zero_div]
  refine ⟨x₀, hpos0, hz, fun y hy hy0 => hmono.injOn hy hpos0 (hy0.trans hz.symm), ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Ioi x₀)
  · intro x hx
    have hx' : x₀ < x := hx
    exact (hdiff x (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : x₀ < x := hx
    have h3 := hmono hpos0 (show (0 : ℝ) < x by linarith) hx'
    rw [hz] at h3
    unfold OMA.S_mo_279575.digamma at h3
    rw [logDeriv_apply] at h3
    exact (div_pos_iff_of_pos_right (hpos x (by linarith))).1 h3
