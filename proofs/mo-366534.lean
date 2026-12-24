-- Credit: @zhibuzhibu
import OMAStatements.S_mo_366534

open scoped ContDiff

namespace OMA.Work
open scoped ContDiff

lemma smooth_hasDerivAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt f (deriv f x) x :=
  (hf.differentiable (by simp)).differentiableAt.hasDerivAt

lemma smooth_param_deriv
    {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P × ℝ → F) (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ContDiff ℝ ∞ (fun x : P => deriv (fun r : ℝ => f (x, r)) c) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have heq : (fun x : P => deriv (fun r : ℝ => f (x, r)) c) =
      (fun x : P => fderiv ℝ f (x, c) (0, 1)) := by
    funext x
    exact ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt c
      ((hasDerivAt_const c x).prodMk (hasDerivAt_id c))).deriv
  rw [heq]
  exact (hd.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_366534.main := by
  intro E _ _ _ a g ha hg t
  let p := g (0, 0, t)
  let X := deriv (fun s : ℝ => g (s, 0, t)) 0
  let Y := fun s : ℝ => deriv (fun r : ℝ => g (s, r, t)) 0
  let V := fun s r : ℝ => deriv (fun u : ℝ => g (s, r, u)) t
  let W := fun s : ℝ => deriv (V s) 0
  change deriv (fun s : ℝ => deriv (fun r : ℝ => a (g (s, r, t)) (V s r)) 0) 0 =
    (fderiv ℝ (fderiv ℝ a) p X (Y 0)) (V 0 0) +
    (fderiv ℝ a p (deriv Y 0)) (V 0 0) +
    (fderiv ℝ a p (Y 0)) (deriv (fun s : ℝ => V s 0) 0) +
    (fderiv ℝ a p X) (W 0) + a p (deriv W 0)
  have hY : ContDiff ℝ ∞ Y := by
    exact OMA.Work.smooth_param_deriv
      (fun q : ℝ × ℝ => g (q.1, q.2, t)) (by fun_prop) 0
  have hV : ContDiff ℝ ∞ (fun q : ℝ × ℝ => V q.1 q.2) := by
    exact OMA.Work.smooth_param_deriv
      (fun q : (ℝ × ℝ) × ℝ => g (q.1.1, q.1.2, q.2)) (by fun_prop) t
  have hW : ContDiff ℝ ∞ W :=
    OMA.Work.smooth_param_deriv (fun q : ℝ × ℝ => V q.1 q.2) hV 0
  have hv : ContDiff ℝ ∞ (fun s : ℝ => V s 0) := by
    exact hV.comp (contDiff_id.prodMk contDiff_const)
  have hcurve : ContDiff ℝ ∞ (fun s : ℝ => g (s, 0, t)) := by fun_prop
  have hda : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
  have hinner (s : ℝ) :
      deriv (fun r : ℝ => a (g (s, r, t)) (V s r)) 0 =
        (fderiv ℝ a (g (s, 0, t)) (Y s)) (V s 0) + a (g (s, 0, t)) (W s) := by
    have hgs : ContDiff ℝ ∞ (fun r : ℝ => g (s, r, t)) := by fun_prop
    have hvs : ContDiff ℝ ∞ (V s) := by
      exact hV.comp (contDiff_const.prodMk contDiff_id)
    exact (((ha.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
      (OMA.Work.smooth_hasDerivAt hgs 0)).clm_apply
        (OMA.Work.smooth_hasDerivAt hvs 0)).deriv
  have hA := (ha.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
    (OMA.Work.smooth_hasDerivAt hcurve 0)
  have hB := (hda.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
    (OMA.Work.smooth_hasDerivAt hcurve 0)
  have hfirst := (hB.clm_apply (OMA.Work.smooth_hasDerivAt hY 0)).clm_apply
    (OMA.Work.smooth_hasDerivAt hv 0)
  have hsecond := hA.clm_apply (OMA.Work.smooth_hasDerivAt hW 0)
  have heq : (fun s : ℝ => deriv (fun r : ℝ => a (g (s, r, t)) (V s r)) 0) =
      (fun s : ℝ =>
        (fderiv ℝ a (g (s, 0, t)) (Y s)) (V s 0) + a (g (s, 0, t)) (W s)) :=
    funext hinner
  rw [heq]
  simpa only [add_apply, Pi.add_def, Pi.add_apply, Function.comp_apply, p, X, add_assoc] using
    (hfirst.add hsecond).deriv
