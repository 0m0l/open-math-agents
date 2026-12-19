import OMAStatements.S_mo_285103
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_285103.main := by
  refine ⟨fun q => Complex.I * (q.1 : ℂ), ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)
  · intro h
    have := congrFun h (1, 0, 0)
    simp at this
  · refine ⟨fun q => Complex.I * (q.1 : ℂ) ^ 2,
      contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).pow 2), fun p => ?_⟩
    unfold OMA.S_mo_285103.wirtingerDeriv
    have hL := (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := p)
    have hφ := (hL.pow 2).const_mul Complex.I
    have hφ' : HasFDerivAt (fun q : ℝ × ℝ × ℝ => Complex.I * (q.1 : ℂ) ^ 2) _ p := hφ
    rw [hφ'.fderiv]
    simp
    ring
  · intro U hU ⟨p, hp⟩ ⟨ψ, hψ, hw⟩
    have hca : ∀ q ∈ U, ContDiffAt ℝ 2 ψ q := fun q hq => hψ.contDiffAt (hU.mem_nhds hq)
    -- first derivatives on U
    have hd : ∀ q ∈ U, fderiv ℝ ψ q (1, 0, 0) = 0 ∧ fderiv ℝ ψ q (0, 1, 0) = -2 * q.1 := by
      intro q hq
      have hdiff : DifferentiableAt ℝ ψ q := (hca q hq).differentiableAt (by norm_num)
      have hF : HasFDerivAt (fun x => (ψ x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ ψ q)) q :=
        Complex.ofRealCLM.hasFDerivAt.comp q hdiff.hasFDerivAt
      have h := hw q hq
      unfold OMA.S_mo_285103.wirtingerDeriv at h
      rw [hF.fderiv] at h
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp at hre him
      constructor
      · linarith
      · linarith
    have hc2 := hca p hp
    have hsymm := hc2.isSymmSndFDerivAt (by simp)
    have hD : DifferentiableAt ℝ (fderiv ℝ ψ) p :=
      (hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hev : ∀ᶠ q in nhds p, q ∈ U := hU.mem_nhds hp
    -- derivative of q ↦ ψ_x
    have h1 := hD.hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0, 0) : ℝ × ℝ × ℝ) p)
    have h1' : HasFDerivAt (fun q => fderiv ℝ ψ q (1, 0, 0)) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) p :=
      (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
        (hev.mono fun q hq => (hd q hq).1)
    have h2 := hD.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 1, 0) : ℝ × ℝ × ℝ) p)
    have h2' : HasFDerivAt (fun q => fderiv ℝ ψ q (0, 1, 0))
        ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
      ((hasFDerivAt_fst).const_smul (-2 : ℝ)).congr_of_eventuallyEq
        (hev.mono fun q hq => by
          show fderiv ℝ ψ q (0, 1, 0) = (-2 : ℝ) • q.1
          rw [(hd q hq).2, smul_eq_mul])
    have e1 := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ => L (0, 1, 0)) (h1.unique h1')
    have e2 := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ => L (1, 0, 0)) (h2.unique h2')
    simp at e1 e2
    have := hsymm (0, 1, 0) (1, 0, 0)
    rw [e1, e2] at this
    norm_num at this
