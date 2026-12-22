import OMAReductions.R_mo_486656_R1

/- The zero-set test follows by taking a regular coefficient in the factorization
   of the one-form proposed in Robert Bryant's comments on MathOverflow 486656. -/
open OMA.S_mo_486656 Filter
open scoped ContDiff Topology

private theorem partialDifferentiable (f : GermFun) (v : Plane) (hf : smooth f) :
    DifferentiableAt ℝ (fun x => fderiv ℝ f x v) 0 := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := (contDiffAt_infty.mp hf.self_of_nhds 2).fderiv_right (by norm_num)
  exact hd.differentiableAt (by simp) |>.clm_apply (differentiableAt_const v)

private theorem coefficientTest (a b u p q : GermFun) (hu : DifferentiableAt ℝ u 0)
    (hp : DifferentiableAt ℝ p 0) (u0 : u 0 = 0) (p0 : p 0 ≠ 0)
    (du : fderiv ℝ u 0 ≠ 0) (ha : a =ᶠ[𝓝 0] u * p) (hb : b =ᶠ[𝓝 0] u * q) : Tests a b := by
  constructor
  · rw [ha.fderiv_eq, fderiv_mul hu hp,u0,zero_smul,zero_add]
    exact smul_ne_zero p0 du
  · filter_upwards [ha,hb,hp.continuousAt.eventually_ne p0] with z hz ht hn
    intro h
    have prod0 : u z * p z = 0 := hz.symm.trans h
    have uz := (mul_eq_zero.mp prod0).resolve_right hn
    simpa [Pi.mul_apply,uz] using ht

theorem OMA.solution : OMA.R_mo_486656_R1.H1 := by
  intro φ g
  obtain ⟨u,v,hu,hv,uz,_,h⟩ := g
  obtain ⟨hj,ha0,hb0⟩ := h.self_of_nhds
  have ha : A φ =ᶠ[𝓝 0] u * dx v := h.mono (fun _ hx => hx.2.1)
  have hb : B φ =ᶠ[𝓝 0] u * dy v := h.mono (fun _ hx => hx.2.2)
  refine ⟨by simpa [uz] using ha0,by simpa [uz] using hb0,?_⟩
  have du : fderiv ℝ u 0 ≠ 0 := by
    intro hz
    simp [jac,dx,dy,hz] at hj
  have ud : DifferentiableAt ℝ u 0 := hu.self_of_nhds.differentiableAt (by simp)
  by_cases p : dx v 0 ≠ 0
  · exact Or.inl (coefficientTest _ _ _ _ _ ud (partialDifferentiable v (1,0) hv) uz p du ha hb)
  · have q : dy v 0 ≠ 0 := by
      intro hq
      simp [jac,not_ne_iff.mp p,hq] at hj
    exact Or.inr (coefficientTest _ _ _ _ _ ud (partialDifferentiable v (0,1) hv) uz q du hb ha)
