import OMAStatements.S_mo_350885

open OMA.S_mo_350885
open scoped ContDiff

namespace OMA.P_mo_350885

noncomputable abbrev E : OpenPartialHomeomorph Plane Plane :=
  Real.expPartialHomeomorph.prod (OpenPartialHomeomorph.refl ℝ)

lemma E_apply (p : Plane) : E p = (Real.exp p.1, p.2) := rfl

lemma E_coe : (E : Plane → Plane) = fun p => (Real.exp p.1, p.2) := rfl

lemma E_symm_coe : (E.symm : Plane → Plane) = fun q => (Real.log q.1, q.2) := rfl

lemma hasFDeriv_E (p : Plane) :
    HasFDerivAt (fun p : Plane => (Real.exp p.1, p.2))
      ((Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
  ((Real.hasDerivAt_exp p.1).comp_hasFDerivAt p (hasFDerivAt_fst)).prodMk hasFDerivAt_snd

lemma fderiv_E (p : Plane) :
    fderiv ℝ E p =
      (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  rw [E_coe]; exact (hasFDeriv_E p).fderiv

end OMA.P_mo_350885

open OMA.P_mo_350885 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350885.main) := by
  intro h
  have h1 : ContDiffOn ℝ ∞ E E.source := by
    rw [E_coe]
    exact ((Real.contDiff_exp.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
  have h2 : ContDiffOn ℝ ∞ E.symm E.target := by
    rw [E_symm_coe]
    refine ContDiffOn.prodMk ?_ contDiff_snd.contDiffOn
    refine Real.contDiffOn_log.comp contDiff_fst.contDiffOn ?_
    intro q hq
    have : 0 < q.1 := hq.1
    simpa using this.ne'
  have h3 : ContDiffOn ℝ ∞ (fun _ : Plane => (1 : ℝ)) E.source := contDiffOn_const
  have h4 : ContDiffOn ℝ ∞ (fun q : Plane => q.1) E.target := contDiff_fst.contDiffOn
  have h5 : ∀ p ∈ E.source, (fun q : Plane => q.1) (E p) =
      areaFactor (fderiv ℝ E p) * (fun _ : Plane => (1 : ℝ)) p := by
    intro p _
    rw [fderiv_E, E_apply]
    simp [areaFactor]
  have key := h E _ _ h1 h2 h3 h4 h5 (0, 0) (by simp [E])
  have := congrArg (fun L => L ((1 : ℝ), (0 : ℝ))) key
  simp only [fderiv_E, E_apply, ContinuousLinearMap.comp_apply, fderiv_const,
    ContinuousLinearMap.smul_apply] at this
  rw [fderiv_fst] at this
  simp at this
