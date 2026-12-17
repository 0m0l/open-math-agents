import OMAStatements.S_mo_237823
import Mathlib

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_237823.main := by
  intro f z hfz hfs hfz0 hfs0 F
  refine ⟨?_, ?_⟩
  · dsimp only [F]
    rw [star_star]
    field_simp
  constructor
  · intro hF
    have hne1 : ∀ᶠ w in nhds z, f w ≠ 0 :=
      hfz.continuousAt.eventually_ne hfz0
    have hne2 : ∀ᶠ w in nhds z, f (star w) ≠ 0 :=
      (hfs.continuousAt.comp continuous_star.continuousAt).eventually_ne hfs0
    have heq : (fun w => f (star w)) =ᶠ[nhds z] (fun w => f w / F w) := by
      filter_upwards [hne1, hne2] with w hw1 hw2
      dsimp only [F]
      field_simp
    have hg : DifferentiableAt ℂ (fun w => f (star w)) z :=
      (hfz.div hF (div_ne_zero hfz0 hfs0)).congr_of_eventuallyEq heq
    have hgR : HasFDerivAt (fun w => f (star w))
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (deriv (fun w => f (star w)) z)).restrictScalars ℝ) z :=
      hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hfsR : HasFDerivAt f
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (deriv f (star z))).restrictScalars ℝ) (star z) :=
      hfs.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    let conjL : ℂ →L[ℝ] ℂ := (RCLike.conjCLE : ℂ ≃L[ℝ] ℂ)
    have hconjL : ∀ w, conjL w = star w := fun _ => rfl
    have hcomp : HasFDerivAt (fun w => f (star w))
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (deriv f (star z))).restrictScalars ℝ).comp conjL) z :=
      hfsR.comp z conjL.hasFDerivAt
    have huniq := hgR.unique hcomp
    have h1 : deriv (fun w => f (star w)) z = deriv f (star z) := by
      have := DFunLike.congr_fun huniq 1
      change (1 : ℂ) * deriv (fun w => f (star w)) z =
          (star (1 : ℂ)) * deriv f (star z) at this
      simpa using this
    have hI : Complex.I * deriv (fun w => f (star w)) z =
        (-Complex.I) * deriv f (star z) := by
      have := DFunLike.congr_fun huniq Complex.I
      change Complex.I * deriv (fun w => f (star w)) z =
          (star Complex.I) * deriv f (star z) at this
      simpa [Complex.star_def] using this
    have h2 : (2 * Complex.I) * deriv f (star z) = 0 := by
      calc (2 * Complex.I) * deriv f (star z)
          = Complex.I * deriv (fun w => f (star w)) z - (-Complex.I) * deriv f (star z) := by
            rw [h1]; ring
        _ = 0 := by rw [hI]; ring
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · intro hderiv
    have hg0 : HasDerivAt (fun w => f (star w)) 0 z := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have hf0 := hasDerivAt_iff_isLittleO_nhds_zero.mp (hderiv ▸ hfs.hasDerivAt)
      simp only [smul_zero, sub_zero] at hf0 ⊢
      have hstar : (fun h : ℂ => star h) =O[nhds 0] (fun h : ℂ => h) :=
        Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h => by simp)
      simp_rw [star_add]
      exact (hf0.comp_tendsto (continuous_star.tendsto' 0 0 (star_zero ℂ))).trans_isBigO hstar
    exact hfz.div hg0.differentiableAt hfs0
