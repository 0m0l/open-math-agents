import OMAStatements.S_mo_282661
import Mathlib
open MeasureTheory Set

private noncomputable def d (x t : ℝ) := 1 + x^2 * (Real.exp (2*t)-1)

private noncomputable def f (x t : ℝ) := x * Real.exp t / Real.sqrt (d x t)

private lemma dp (x t : ℝ) (ht : 0 ≤ t) : 0 < d x t := by
  unfold d
  have := Real.one_le_exp (show 0 ≤ 2*t by positivity)
  positivity

private noncomputable def g (x : ℝ) := x - f x 1

private lemma gc : Continuous g := by
  unfold g f
  apply Continuous.sub continuous_id
  apply Continuous.div
  · fun_prop
  · unfold d; fun_prop
  · intro x; exact (Real.sqrt_pos.2 (dp x 1 (by norm_num))).ne'

private lemma signs : 0 < g (-(1/2)) ∧ 0 < g 2 := by
  have he := Real.one_lt_exp_iff.2 (show (0:ℝ)<1 by norm_num)
  have h2 : Real.exp (2*1) = Real.exp 1 ^ 2 := by rw [two_mul,Real.exp_add]; ring
  constructor <;> unfold g f <;> apply sub_pos.2 <;> apply (div_lt_iff₀ (Real.sqrt_pos.2 (dp _ 1 (by norm_num)))).2

  · have hs := Real.sq_sqrt (dp (-(1/2)) 1 (by norm_num)).le
    change (Real.sqrt (d (-(1/2)) 1))^2 = 1 + (-(1/2))^2 * (Real.exp (2*1)-1) at hs; rw [h2] at hs
    nlinarith [sq_nonneg (Real.exp 1 - 1), Real.sqrt_nonneg (d (-(1/2)) 1)]
  · have hs := Real.sq_sqrt (dp 2 1 (by norm_num)).le
    change (Real.sqrt (d 2 1))^2 = 1 + (2:ℝ)^2 * (Real.exp (2*1)-1) at hs; rw [h2] at hs
    nlinarith [sq_nonneg (Real.exp 1 - 1), Real.sqrt_nonneg (d 2 1)]

private lemma fd (x t : ℝ) (ht : 0 ≤ t) : HasDerivAt (f x) (f x t - (f x t)^3) t := by
  have he := Real.hasDerivAt_exp t
  have ha := (Real.hasDerivAt_exp (2*t)).comp t ((hasDerivAt_id t).const_mul 2)
  have hd := (((ha.sub_const 1).const_mul (x^2)).const_add 1)
  have hp := dp x t ht
  have hs := Real.sq_sqrt hp.le
  have hn := Real.sqrt_pos.2 hp
  have h := (he.const_mul x).div (hd.sqrt (by simpa [d,add_comm,Function.comp_def] using hp.ne')) (by simpa [d,add_comm,Function.comp_def] using hn.ne')
  have hd' : HasDerivAt (d x) (x^2 * (Real.exp (2*t) * (2*1))) t := by
    refine HasGradientAt.hasDerivAt' ?_
    assumption
  apply ((he.const_mul x).div (hd'.sqrt hp.ne') hn.ne').congr_deriv
  unfold f
  have h2 : Real.exp (2*t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add]; ring
  field_simp [hn.ne']
  rw [h2]

theorem OMA.solution : type_of% @OMA.S_mo_282661.main := by
  refine ⟨f, by simp [f,d], fd, ?_⟩
  intro ε hε
  let c := min ε (min (g (-(1/2))) (g 2)) / 2
  have hc : 0 < c := by dsimp [c]; positivity [signs.1, signs.2]
  have hc' : c < min ε (min (g (-(1/2))) (g 2)) := by dsimp [c] at *; linarith
  have hh := lt_min_iff.mp hc'
  have h := lt_min_iff.mp hh.2
  have hz : g (-1) = 0 := by
    unfold g f d
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have hd : 1 + (-1)^2 * (Real.exp (2*1)-1) = (Real.exp 1)^2 := by
      rw [show (2:ℝ)*1 = 1+1 by norm_num, Real.exp_add]
      ring
    rw [hd, Real.sqrt_sq_eq_abs, abs_of_pos he]
    field_simp
    refine (fun {x} ↦ EReal.coe_eq_zero.mp) ?_
    norm_num
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc (show (-1:ℝ) ≤ -(1/2) by norm_num) gc.continuousOn (show c ∈ Icc (g (-1)) (g (-(1/2))) from ⟨hz ▸ hc.le,h.1.le⟩)
  obtain ⟨b,hb,eb⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 2 by norm_num) gc.continuousOn (show c ∈ Icc (g 0) (g 2) from ⟨by simpa [g,f] using hc.le,h.2.le⟩)
  have hab : a ≠ b := by have := ha.2; have := hb.1; linarith
  refine ⟨c,hc,hh.1,Measure.dirac a,Measure.dirac b,inferInstance,inferInstance,?_,?_,?_⟩
  · intro he; have := congrArg (fun m : Measure ℝ => m {a}) he; simpa [Measure.dirac_apply,hab.symm] using this
  all_goals rw [Measure.map_dirac]; congr 1 <;> unfold g at * <;> linarith
