import OMAStatements.S_mo_142334
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

open OMA.S_mo_142334

private def annulusExample : AnnulusForm where
  normal := fun _ => 1
  mixed := fun _ => 1
  tangent := fun _ => 2
  normal_smooth := contDiff_const
  mixed_smooth := contDiff_const
  tangent_smooth := contDiff_const
  normal_periodic := fun _ _ => rfl
  mixed_periodic := fun _ _ => rfl
  tangent_periodic := fun _ _ => rfl

private theorem positive_example : IsBMetric annulusExample := by
  intro r hr t v hv
  have he : annulusExample.eval (r,t) v = (v.1 + v.2) ^ 2 + v.2 ^ 2 := by
    simp [annulusExample, AnnulusForm.eval]
    ring
  rw [he]
  by_cases h : v.2 = 0
  · have h1 : v.1 ≠ 0 := by
      intro h1
      exact hv (Prod.ext h1 h)
    simp [h, sq_pos_of_ne_zero h1]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

private theorem horizontal_deriv {r : ℝ} {V : ℝ → Coordinates}
    (hV : ContDiff ℝ ⊤ V) (hh : Horizontal annulusExample r V) (t : ℝ) :
    deriv (fun s => (V s).1) t = -deriv (fun s => (V s).2) t := by
  have h : (fun s => (V s).1) = (fun s => -(V s).2) := by
    funext s
    simpa [Horizontal, annulusExample, eq_neg_iff_add_eq_zero] using hh s
  rw [h]
  have hd : DifferentiableAt ℝ (fun s => (V s).2) t :=
    (hV.differentiable (by simp) t).snd
  exact hd.hasDerivAt.neg.deriv

private theorem closed_example : IsClosed annulusExample := by
  intro r hr
  refine ⟨fun _ => rfl, ?_⟩
  intro U V hU hUp hV hVp hUh hVh t
  simp only [annulusExample, boundaryBracket, one_mul]
  rw [horizontal_deriv hU hUh t, horizontal_deriv hV hVh t]
  ring

private theorem not_exact_example : ¬ IsExact annulusExample := by
  rintro ⟨u, hu, hperiod, hpos, h, hEq⟩
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  let logu : Coordinates → ℝ := fun p => Real.log (u p)
  have hangular (t : ℝ) : fderiv ℝ logu (0,t) (0,1) = 1 := by
    have hdiag := hEq 0 hzero t (1,1)
    have htang := hEq 0 hzero t (0,1)
    change annulusExample.eval (0,t) (1,1) =
      ((1 - 2*0) * 1 + fderiv ℝ logu (0,t) (anchor 0 (1,1))) ^ 2 +
        h.eval (0,t) (anchor 0 (1,1)) at hdiag
    change annulusExample.eval (0,t) (0,1) =
      ((1 - 2*0) * 0 + fderiv ℝ logu (0,t) (anchor 0 (0,1))) ^ 2 +
        h.eval (0,t) (anchor 0 (0,1)) at htang
    norm_num [AnnulusForm.eval, annulusExample, anchor] at hdiag htang
    nlinarith only [hdiag, htang]
  have hderiv (t : ℝ) : HasDerivAt (fun s => logu (0,s)) 1 t := by
    have hlog : DifferentiableAt ℝ logu (0,t) :=
      (Real.differentiableAt_log (hpos 0 hzero t).ne').comp (0,t)
        (hu.differentiable (by simp) (0,t))
    have hline : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) (0,1) t :=
      (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)
    have hd : HasDerivAt (fun s => logu (0,s)) (fderiv ℝ logu (0,t) (0,1)) t :=
      hlog.hasFDerivAt.comp_hasDerivAt t hline
    simpa only [hangular t] using hd
  let F : ℝ → ℝ := fun t => logu (0,t) - t
  have hF (t : ℝ) : HasDerivAt F 0 t := by
    change HasDerivAt ((fun s : ℝ => logu (0,s)) - (id : ℝ → ℝ)) 0 t
    simpa only [sub_self] using (hderiv t).sub (hasDerivAt_id t)
  have he : F 1 = F 0 :=
    is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt) (fun t => (hF t).deriv) 1 0
  have hp : u (0,1) = u (0,0) := by simpa using hperiod 0 0
  dsimp [F, logu] at he
  rw [hp] at he
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_142334.main := by
  exact ⟨annulusExample, positive_example, closed_example, not_exact_example⟩
