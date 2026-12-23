import OMAStatements.S_mo_402738

open OMA.S_mo_402738
open MeasureTheory

namespace OMA.P_mo_402738

lemma hd (k x : ℝ) : HasDerivAt (fun t : ℝ => k + t^2) (2*x) x := by
  convert (hasDerivAt_const x k).add ((hasDerivAt_id x).pow 2) using 1 <;> first | rfl | (funext t; rfl) | (simp [id] <;> ring) | ring

lemma second (c k x : ℝ) (hk : 0 < k) :
    deriv (fun s => deriv (fun t : ℝ => c * Real.log (k + t^2)) s) x =
      (2*c*(k+x^2) - 2*c*x*(2*x))/(k+x^2)^2 := by
  have he (s : ℝ) : deriv (fun t : ℝ => c * Real.log (k+t^2)) s =
      (2*c*s)/(k+s^2) := by
    have h : k+s^2 ≠ 0 := by positivity
    convert (((hd k s).log h).const_mul c).deriv using 1 <;> ring
  simp_rw [he]
  have hn : HasDerivAt (fun t : ℝ => 2*c*t) (2*c) x := by
    simpa using (hasDerivAt_id x).const_mul (2*c)
  exact (hn.fun_div (hd k x) (by positivity)).deriv

lemma lap_ident (c : ℝ) (p : ℝ × ℝ) :
    lap (fun q : ℝ × ℝ => c * Real.log (1+q.1^2+q.2^2)) p =
      4*c/(1+p.1^2+p.2^2)^2 := by
  unfold lap
  have he : (fun t : ℝ => c * Real.log (1+t^2+p.2^2)) =
      (fun t : ℝ => c * Real.log ((1+p.2^2)+t^2)) := by
    funext t
    congr 2 <;> ring
  rw [he, second c (1+p.2^2) p.1 (by positivity),
    second c (1+p.1^2) p.2 (by positivity)]
  have h : 1+p.2^2+p.1^2 = 1+p.1^2+p.2^2 := by ring
  rw [h]
  ring

lemma density (c : ℝ) (p : ℝ × ℝ) :
    gaussCurv (fun q : ℝ × ℝ => c * Real.log (1+q.1^2+q.2^2)) p *
      Real.exp (2*(c * Real.log (1+p.1^2+p.2^2))) =
        (-4*c) * (1/(1+p.1^2+p.2^2)^2) := by
  unfold gaussCurv
  dsimp
  rw [lap_ident]
  rw [show -2 * (c * Real.log (1+p.1^2+p.2^2)) =
    -(2 * (c * Real.log (1+p.1^2+p.2^2))) by ring]
  rw [Real.exp_neg]
  have he := (Real.exp_pos (2*(c * Real.log (1+p.1^2+p.2^2)))).ne'
  field_simp
  <;> ring

lemma fint : Integrable (fun p : ℝ × ℝ => 1/(1+p.1^2+p.2^2)^2) := by
  have hg : Integrable (fun p : ℝ × ℝ => (1+p.1^2)⁻¹ * (1+p.2^2)⁻¹) :=
    integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
  have hc : Continuous (fun p : ℝ × ℝ => 1/(1+p.1^2+p.2^2)^2) := by
    apply continuous_const.div (by fun_prop)
    intro p
    positivity
  refine hg.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_inv, ← one_div]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith [sq_nonneg (p.1^2), sq_nonneg (p.2^2), sq_nonneg p.1, sq_nonneg p.2,
    mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2)]

end OMA.P_mo_402738

open OMA.P_mo_402738

theorem OMA.solution : type_of% @OMA.S_mo_402738.main := by
  intro U hU hne lam
  let f : ℝ × ℝ → ℝ := fun p => 1/(1+p.1^2+p.2^2)^2
  have hf : IntegrableOn f U := fint.integrableOn
  have hp (p : ℝ × ℝ) : 0 < f p := by dsimp [f]; positivity
  have hs : Function.support f = Set.univ := by
    ext p
    simp [Function.mem_support, (hp p).ne']
  have hi : 0 < ∫ p in U, f p := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun p => (hp p).le) hf).2
    rw [hs, Set.univ_inter]
    exact hU.measure_pos volume hne
  let c : ℝ := - (lam / (∫ p in U, f p)) / 4
  let u : ℝ × ℝ → ℝ := fun p => c * Real.log (1+p.1^2+p.2^2)
  have ha : AnalyticOnNhd ℝ u U := by
    intro p _
    have hx : AnalyticAt ℝ (fun q : ℝ × ℝ => q.1) p := analyticAt_fst
    have hy : AnalyticAt ℝ (fun q : ℝ × ℝ => q.2) p := analyticAt_snd
    have h : AnalyticAt ℝ (fun q : ℝ × ℝ => 1+q.1^2+q.2^2) p :=
      (analyticAt_const.add (hx.pow 2)).add (hy.pow 2)
    have hl : AnalyticAt ℝ Real.log (1+p.1^2+p.2^2) := analyticAt_log (by positivity)
    have hh : AnalyticAt ℝ (fun q : ℝ × ℝ => Real.log (1+q.1^2+q.2^2)) p :=
      hl.comp (f := fun q : ℝ × ℝ => 1+q.1^2+q.2^2) h
    exact analyticAt_const.mul hh
  have he : (fun p => gaussCurv u p * Real.exp (2*u p)) = fun p => (-4*c)*f p := by
    funext p
    exact density c p
  refine ⟨u, ha, ?_, ?_⟩
  · rw [he]
    exact hf.const_mul _
  · rw [he, integral_const_mul]
    dsimp [c]
    field_simp [hi.ne']
    <;> ring
