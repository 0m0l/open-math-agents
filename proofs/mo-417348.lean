import OMAStatements.S_mo_417348
import Mathlib

open MeasureTheory OMA.S_mo_417348

private lemma shift (x : Space) : MeasurePreserving (fun t : Space => x - t) volume volume := by
  simpa [sub_eq_add_neg, Function.comp_def] using (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)

private lemma tr (w f : Space → ℝ) : transform (fun x t => w (x-t)) f = fun _ => ∫ y, w y * f y := by
  funext x
  exact integral_sub_left_eq_self (fun y => w y * f y) volume x

 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417348.main) := by
  intro H
  let g := fun x : Space => Real.exp (x 0)
  let b := fun x : Space => (1 + ‖x‖ ^ 2) ^ (-(4:ℝ) / 2)
  have bi : Integrable b := integrable_rpow_neg_one_add_norm_sq (by norm_num [Space])
  have bp (x) : 0 < b x := by dsimp [b]; positivity
  have bc : Continuous b := by apply Continuous.rpow_const (by fun_prop : Continuous (fun x : Space => 1 + ‖x‖ ^ 2)); intro x; left; positivity
  let w := fun x => b x / (1 + g x)
  have gp (x) : 0 < g x := Real.exp_pos _
  have gc : Continuous g := by dsimp [g]; fun_prop
  have wp (x) : 0 < w x := div_pos (bp _) (by linarith [gp x])
  have wc : Continuous w := bc.div (continuous_const.add gc) (fun x => ne_of_gt (by change 0 < 1 + g x; linarith [gp x]))
  have wi : Integrable w := bi.mono' wc.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs, abs_of_pos (wp x)]; exact div_le_self (bp x).le (by linarith [gp x])))
  have gi : Integrable (fun x => w x * g x) := bi.mono' (wc.mul gc).aestronglyMeasurable (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs, abs_of_pos (mul_pos (wp x) (gp x))]; dsimp only [w]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [gp x])]; nlinarith [bp x]))
  have A := integral_pos_of_integrable_nonneg_nonzero wc wi (fun x => (wp x).le) (wp 0).ne'
  have B := integral_pos_of_integrable_nonneg_nonzero (wc.mul gc) gi (fun x => (mul_pos (wp x) (gp x)).le) (mul_pos (wp 0) (gp 0)).ne'
  let c := (∫ x, w x * g x) / ∫ x, w x
  let v := fun _ : Space => (1 : Space)
  have dg : direction v g = g := by
    funext x
    simpa [direction, v, g] using (((hasDerivAt_id (0:ℝ)).const_add (x 0)).exp.deriv)
  have dc : direction v (fun _ => c) = fun _ => 0 := by ext x; simp [direction]
  obtain ⟨F,h⟩ := H (fun x t => w (x-t)) v (fun x t => wp _)
  have h1 := h g (by dsimp [g]; fun_prop) gp (fun x => (shift x).integrable_comp_of_integrable gi) (by rw [dg]; exact fun x => (shift x).integrable_comp_of_integrable gi)
  have h2 := h (fun _ => c) contDiff_const (fun _ => div_pos B A) (fun x => (shift x).integrable_comp_of_integrable (wi.mul_const c)) (by simp [dc])
  rw [dg, tr] at h1
  simp only [dc, tr, integral_mul_const, mul_zero, integral_zero] at h2
  have eqc : (∫ x, w x) * c = ∫ x, w x * g x := by dsimp [c]; field_simp
  rw [eqc, h1] at h2
  exact B.ne' (congrFun h2 0)
