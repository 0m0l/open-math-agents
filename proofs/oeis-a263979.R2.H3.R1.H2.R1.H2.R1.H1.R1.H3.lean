import OMAReductions.R_oeis_a263979_R2_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Theta inversion splits the Mellin transform at one. The logarithmic derivative
at two is a ratio of moments on the upper half of the split integral. Truncating
the lattice sum by squared norm gives exponential moments with a uniform tail
bound. Integration by parts and a polynomial enclosure for the reciprocal
reduce the remaining inequalities to exact rational arithmetic.
-/

/- The theta inversion, decay and Mellin split are from
   oeis-a263979.R1.H2.R1.H3.R1.H2.R1.H3. -/
/- Harmonic theta inversion from the Jacobi theta functional equation. -/
section
namespace OMA.A263979Origin
open Complex
open scoped Real
noncomputable section
def thetaLine (t b : ℂ) : ℂ := jacobiTheta₂ (-I*b) (I*t)
def thetaGenerator (t b : ℂ) : ℂ := thetaLine t b * thetaLine t (I*b)
def thetaGeneratorTerm (t b : ℂ) (v : ℤ×ℤ) : ℂ :=
  Complex.exp (-(Real.pi:ℂ)*t*((v.1:ℂ)^2+(v.2:ℂ)^2) +
    2*(Real.pi:ℂ)*b*((v.1:ℂ)+I*(v.2:ℂ)))
private def lineTerm (t b : ℂ) (n : ℤ) : ℂ := jacobiTheta₂_term n (-I*b) (I*t)
private theorem term_factors (t b : ℂ) (v : ℤ×ℤ) :
    thetaGeneratorTerm t b v = lineTerm t b v.1 * lineTerm t (I*b) v.2 := by
  unfold thetaGeneratorTerm lineTerm jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  ring_nf
  simp [Complex.I_sq]
  ring
private theorem im_I_mul (t : ℂ) : (I*t).im = t.re := by simp [Complex.mul_im]
private theorem line_abs (t b : ℂ) (ht : 0 < t.re) :
    Summable fun n => ‖lineTerm t b n‖ :=
  ((summable_jacobiTheta₂_term_iff _ _).mpr (by rwa [im_I_mul])).norm
theorem thetaGenerator_tsum (t b : ℂ) (ht : 0 < t.re) :
    thetaGenerator t b = ∑' v : ℤ×ℤ, thetaGeneratorTerm t b v := by
  simpa only [thetaGenerator,thetaLine,jacobiTheta₂,lineTerm,term_factors] using
    tsum_mul_tsum_of_summable_norm (line_abs t b ht) (line_abs t (I*b) ht)
theorem thetaLine_inversion (t b : ℂ) :
    thetaLine t b = 1/t^(1/2:ℂ)*Complex.exp ((Real.pi:ℂ)*b^2/t) *
      thetaLine t⁻¹ (-I*b/t) := by
  rw [thetaLine,jacobiTheta₂_functional_equation]
  unfold thetaLine
  have hden : -I*(I*t) = t := by rw [←mul_assoc]; simp
  have hquad : -(Real.pi:ℂ)*I*(-I*b)^2/(I*t) = (Real.pi:ℂ)*b^2/t := by
    simp [div_eq_mul_inv,mul_pow,Complex.I_sq,Complex.inv_I]
    ring_nf
    simp
  have hlin : -I*b/(I*t) = -I*(-I*b/t) := by
    simp [div_eq_mul_inv,Complex.inv_I]
    ring
  have htime : -1/(I*t) = I*t⁻¹ := by simp [div_eq_mul_inv,Complex.inv_I,mul_comm]
  rw [hden,hquad,hlin,htime]
theorem thetaGenerator_inversion (t b : ℂ) (ht : 0 < t.re) :
    thetaGenerator t b = t⁻¹ * thetaGenerator t⁻¹ (-I*b/t) := by
  have h₀ : t ≠ 0 := by rintro rfl; simp at ht
  have hs : (t^(1/2:ℂ))^2=t := by rw [← Complex.cpow_mul_nat]; norm_num
  have hnorm : (1/t^(1/2:ℂ))*(1/t^(1/2:ℂ))=t⁻¹ := by
    rw [←sq,div_pow,hs,one_pow,one_div]
  have he : Complex.exp ((Real.pi:ℂ)*b^2/t)*Complex.exp ((Real.pi:ℂ)*(I*b)^2/t)=1 := by
    rw [← Complex.exp_add,mul_pow,Complex.I_sq]
    convert Complex.exp_zero using 2
    ring
  have harg : -I * (I*b) / t = I * (-I*b/t) := by ring
  calc thetaGenerator t b = _ := congrArg₂ (· * ·) (thetaLine_inversion t b) (thetaLine_inversion t (I*b))
       _ = ((1/t^(1/2:ℂ))*(1/t^(1/2:ℂ))) *
            (Complex.exp ((Real.pi:ℂ)*b^2/t)*Complex.exp ((Real.pi:ℂ)*(I*b)^2/t)) *
            thetaGenerator t⁻¹ (-I*b/t) := by rw [harg]; unfold thetaGenerator; ring
       _ = _ := by rw [hnorm,he,mul_one]
theorem differentiable_thetaGenerator (t : ℂ) (ht : 0 < t.re) :
    Differentiable ℂ (thetaGenerator t) := by
  have hd : Differentiable ℂ (fun b => jacobiTheta₂ b (I*t)) :=
    fun b => differentiableAt_jacobiTheta₂_fst _ (by rwa [im_I_mul])
  have hl : Differentiable ℂ (thetaLine t) := hd.comp (differentiable_id.const_mul (-I))
  exact hl.mul (hl.comp (differentiable_id.const_mul I))
theorem thetaGenerator_derivative_inversion (t : ℂ) (ht : 0 < t.re) (k : ℕ) :
    iteratedDeriv k (thetaGenerator t) 0 =
      t⁻¹ * (-I/t)^k * iteratedDeriv k (thetaGenerator t⁻¹) 0 := by
  have h₀ : t ≠ 0 := by rintro rfl; simp at ht
  have hti : 0 < t⁻¹.re := by rw [Complex.inv_re]; exact div_pos ht (Complex.normSq_pos.mpr h₀)
  have e : thetaGenerator t = fun b => t⁻¹ * thetaGenerator t⁻¹ ((-I/t)*b) :=
    funext fun b => by simpa only [div_mul_eq_mul_div] using thetaGenerator_inversion t b ht
  rw [e,iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (differentiable_thetaGenerator _ hti).contDiff]
  simp [mul_assoc]
private theorem theta_uniform_on_ball (t : ℂ) (ht : 0<t.re) :
    HasSumUniformlyOn (fun v b => thetaGeneratorTerm t b v) (thetaGenerator t)
      (Metric.ball 0 1) := by
  let u (n : ℤ) := Real.exp (-Real.pi * (t.re * (n:ℝ)^2 - 2*1*|(n:ℝ)|))
  have hu : Summable u := by
    simpa [u] using summable_pow_mul_jacobiTheta₂_term_bound 1 ht 0
  have hsum := hu.mul_of_nonneg hu (fun n => (Real.exp_pos _).le) (fun n => (Real.exp_pos _).le)
  have hline (b : ℂ) (hb : ‖b‖ ≤ 1) (n : ℤ) : ‖lineTerm t b n‖ ≤ u n := by
    have hh : |(-I*b).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (by simpa using hb)
    simpa only [lineTerm,u,Int.cast_abs] using norm_jacobiTheta₂_term_le ht hh
      (show t.re ≤ (I*t).im by rw [im_I_mul]) n
  apply HasSumUniformlyOn.congr_right (g := fun b => ∑' v, thetaGeneratorTerm t b v)
  · apply HasSumUniformlyOn.of_norm_le_summable hsum
    intro v b hb
    have hb' : ‖b‖ ≤ 1 := by simpa [Metric.mem_ball] using (le_of_lt hb : dist b 0 ≤ 1)
    rw [term_factors,norm_mul]
    exact mul_le_mul (hline b hb' v.1) (hline (I*b) (by simpa using hb') v.2) (norm_nonneg _)
      (Real.exp_pos _).le
  · exact fun b _ => (thetaGenerator_tsum t b ht).symm
private theorem locally_sum_derivatives {ι : Type*} {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (h : HasSumLocallyUniformlyOn f g U)
    (hf : ∀ i, Differentiable ℂ (f i)) (k : ℕ) :
    HasSumLocallyUniformlyOn (fun i => iteratedDeriv k (f i)) (iteratedDeriv k g) U := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hd (i : ι) : Differentiable ℂ (iteratedDeriv k (f i)) :=
      ContDiff.differentiable_iteratedDeriv k ((hf i).contDiff (n := ⊤)) (by simp)
    have hs := (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp ih).deriv
      (Filter.Eventually.of_forall fun S => (Differentiable.fun_sum (fun i _ => hd i)).differentiableOn) hU
    apply hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mpr
    simp only [iteratedDeriv_succ]
    convert! hs using 1
    funext S w
    exact (deriv_fun_sum (fun i _ => hd i w)).symm
private def frequency (v : ℤ×ℤ) : ℂ := 2*(Real.pi:ℂ)*((v.1:ℂ)+I*(v.2:ℂ))
private theorem theta_term_exp (t : ℂ) (v : ℤ×ℤ) :
    (fun b => thetaGeneratorTerm t b v) =
      fun b => thetaGeneratorTerm t 0 v * Complex.exp (frequency v*b) := by
  funext b
  unfold thetaGeneratorTerm frequency
  rw [← Complex.exp_add]
  congr 1
  ring
theorem thetaGenerator_coefficient (t : ℂ) (ht : 0<t.re) (k : ℕ) :
    HasSum (fun v : ℤ×ℤ => ((2*(Real.pi:ℂ))*((v.1:ℂ)+I*(v.2:ℂ)))^k *
      thetaGeneratorTerm t 0 v) (iteratedDeriv k (thetaGenerator t) 0) := by
  have hhol (v : ℤ×ℤ) : Differentiable ℂ (fun b => thetaGeneratorTerm t b v) := by
    rw [theta_term_exp]
    fun_prop
  have h := (locally_sum_derivatives Metric.isOpen_ball
    (theta_uniform_on_ball t ht).hasSumLocallyUniformlyOn hhol k).hasSum
    (x := (0:ℂ)) (Metric.mem_ball_self (by norm_num))
  convert! h using 1
  funext v
  rw [theta_term_exp,iteratedDeriv_const_mul_field,iteratedDeriv_cexp_const_mul]
  simp [frequency,mul_comm]
def harmonicTheta (k : ℕ) (t : ℂ) : ℂ :=
  ∑' v : ℤ×ℤ, ((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v
theorem derivative_eq_harmonicTheta (t : ℂ) (ht : 0<t.re) (k : ℕ) :
    iteratedDeriv k (thetaGenerator t) 0 = (2*(Real.pi:ℂ))^k * harmonicTheta k t := by
  rw [←(thetaGenerator_coefficient t ht k).tsum_eq,harmonicTheta,←tsum_mul_left]
  exact tsum_congr fun v => by rw [mul_pow,mul_assoc]
theorem harmonicTheta_hasSum (t : ℂ) (ht : 0 < t.re) (k : ℕ) :
    HasSum (fun v : ℤ×ℤ => ((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v)
      (harmonicTheta k t) := by
  have hp : ((2*(Real.pi:ℂ))^k) ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h := (thetaGenerator_coefficient t ht k).mul_left ((2*(Real.pi:ℂ))^k)⁻¹
  have hprod (w : ℂ) : (2*(Real.pi:ℂ)*w)^k = (2*(Real.pi:ℂ))^k*w^k := mul_pow _ _ _
  simpa only [derivative_eq_harmonicTheta t ht,hprod,←mul_assoc,inv_mul_cancel₀ hp,one_mul]
    using h
theorem harmonicTheta_abs (t : ℂ) (ht : 0 < t.re) (k : ℕ) :
    Summable fun v : ℤ×ℤ => ‖((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v‖ :=
  (harmonicTheta_hasSum t ht k).summable.norm
theorem harmonicTheta_inversion (j : ℕ) (t : ℂ) (ht : 0<t.re) :
    harmonicTheta (4*j) t = (t⁻¹)^(4*j+1) * harmonicTheta (4*j) t⁻¹ := by
  have hz : t ≠ 0 := by rintro rfl; simp at ht
  have hti : 0<t⁻¹.re := by rw [Complex.inv_re]; exact div_pos ht (Complex.normSq_pos.mpr hz)
  have hp : ((2*(Real.pi:ℂ))^(4*j)) ≠ 0 := by exact pow_ne_zero _ (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  apply mul_left_cancel₀ hp
  have h := thetaGenerator_derivative_inversion t ht (4*j)
  rw [derivative_eq_harmonicTheta t ht,derivative_eq_harmonicTheta t⁻¹ hti] at h
  have hfour : (-I)^4 = 1 := by rw [show 4=2*2 by decide,pow_mul,neg_sq,Complex.I_sq]; norm_num
  have hi : (-I)^(4*j) = 1 := by rw [pow_mul,hfour,one_pow]
  rw [h,div_eq_mul_inv,mul_pow,hi,one_mul,pow_succ]
  ring
end
end OMA.A263979Origin
end

/- Decay of the harmonic theta series. -/
section
namespace OMA.A263979Origin
open Complex MeasureTheory Filter Asymptotics
open scoped Topology
noncomputable section
private def weightedTerm (k : ℕ) (v : ℤ×ℤ) (t : ℝ) : ℂ :=
  ((v.1:ℂ) + I*(v.2:ℂ))^k * thetaGeneratorTerm (t:ℂ) 0 v
private def radiusSq (v : ℤ×ℤ) : ℝ := (v.1:ℝ)^2+(v.2:ℝ)^2
private theorem norm_weightedTerm (k : ℕ) (v : ℤ×ℤ) (t : ℝ) :
    ‖weightedTerm k v t‖ = ‖((v.1:ℂ)+I*(v.2:ℂ))^k‖*Real.exp (-Real.pi*t*radiusSq v) := by
  have e : thetaGeneratorTerm (t:ℂ) 0 v = (Real.exp (-Real.pi*t*radiusSq v):ℂ) := by
    simp [thetaGeneratorTerm, radiusSq, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_neg, Complex.ofReal_pow]
  rw [weightedTerm, norm_mul, e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
private theorem sum_weighted (k : ℕ) (t : ℝ) (ht : 0 < t) :
    Summable fun v => ‖weightedTerm k v t‖ := harmonicTheta_abs (t:ℂ) ht k
def harmonicThetaMass (k : ℕ) : ℝ := ∑' v : ℤ×ℤ, ‖weightedTerm k v 1‖
theorem harmonicTheta_decay (k : ℕ) (hk : 0 < k) (t : ℝ) (ht : 1 ≤ t) :
    ‖harmonicTheta k (t:ℂ)‖ ≤ harmonicThetaMass k*Real.exp (-Real.pi*(t-1)) := by
  have hsum := sum_weighted k t (by linarith)
  have hbase := sum_weighted k 1 (by norm_num)
  have hmajor (v : ℤ×ℤ) :
      ‖weightedTerm k v t‖ ≤ ‖weightedTerm k v 1‖ * Real.exp (-Real.pi*(t-1)) := by
    by_cases hv : v.1 = 0 ∧ v.2 = 0
    · simp [weightedTerm,hv.1,hv.2,zero_pow hk.ne']
    have hp : (0:ℤ) < v.1^2+v.2^2 := by
      by_contra! H
      have h1 := sq_nonneg v.1
      have h2 := sq_nonneg v.2
      exact hv ⟨by nlinarith,by nlinarith⟩
    have hr : 1 ≤ radiusSq v := by
      dsimp [radiusSq]
      exact_mod_cast (show (1:ℤ)≤v.1^2+v.2^2 by omega)
    rw [norm_weightedTerm,norm_weightedTerm,mul_one,mul_assoc (‖_‖:ℝ) (Real.exp _) (Real.exp _),←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)) (sub_nonneg.mpr hr)]
  calc
    ‖harmonicTheta k (t:ℂ)‖ ≤ ∑' v, ‖weightedTerm k v t‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' v, ‖weightedTerm k v 1‖ * Real.exp (-Real.pi*(t-1)) :=
      hsum.tsum_le_tsum hmajor (hbase.mul_right _)
    _ = _ := tsum_mul_right
theorem harmonicTheta_isBigO_rpow (k : ℕ) (hk : 0 < k) (r : ℝ) :
    (fun t : ℝ => harmonicTheta k (t:ℂ)) =O[atTop] (fun t : ℝ => t^r) := by
  apply IsBigO.trans _ (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos r).isBigO
  apply IsBigO.of_bound (harmonicThetaMass k * Real.exp Real.pi)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),mul_assoc,←Real.exp_add]
  convert harmonicTheta_decay k hk t ht using 2
  ring_nf
private theorem harmonicTheta_continuousOn_Ici (k : ℕ) (a : ℝ) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => harmonicTheta k (t:ℂ)) (Set.Ici a) := by
  change ContinuousOn (fun t : ℝ => ∑' v, weightedTerm k v t) _
  apply continuousOn_tsum (u := fun v => ‖weightedTerm k v a‖)
  · intro v
    unfold weightedTerm thetaGeneratorTerm
    fun_prop
  · exact sum_weighted k a ha
  · intro v t ht
    rw [norm_weightedTerm,norm_weightedTerm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hR : 0 ≤ radiusSq v := by unfold radiusSq; positivity
    have hta : 0 ≤ t-a := sub_nonneg.mpr ht
    nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le hta) hR]
theorem harmonicTheta_continuousOn (k : ℕ) :
    ContinuousOn (fun t : ℝ => harmonicTheta k (t:ℂ)) (Set.Ioi 0) := by
  intro t ht
  have hp : 0<t := ht
  have hnear : t/2 < t := by linarith
  exact (((harmonicTheta_continuousOn_Ici k (t/2) (by linarith)) t hnear.le).continuousAt
    (Ici_mem_nhds hnear)).continuousWithinAt
end
end OMA.A263979Origin
end

/- Splitting the Mellin integral at one. -/
section
namespace OMA.A263979Origin
open Complex MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
def thetaUpper (j : ℕ) : ℝ → ℂ :=
  (Ioi (1:ℝ)).indicator (fun t => harmonicTheta (4*j) (t:ℂ))
theorem mellin_thetaUpper_convergent (j : ℕ) (hj : 0<j) (w : ℂ) (B : ℝ) (hB : 0 < B)
    (hw : w.re ≤ B) : MellinConvergent (thetaUpper j) w := by
  let C := harmonicThetaMass (4*j)*Real.exp 1
  have hM : 0 ≤ harmonicThetaMass (4*j) := by unfold harmonicThetaMass; exact tsum_nonneg fun _ => norm_nonneg _
  have hC : 0 ≤ C := mul_nonneg hM (Real.exp_pos _).le
  let F (t : ℝ) := (t:ℂ)^(w-1) • thetaUpper j t
  let G (t : ℝ) := C*(Real.exp (-t)*t^(B-1))
  have hg : IntegrableOn G (Ioi 0) := (Real.GammaIntegral_convergent hB).const_mul C
  have hm : AEStronglyMeasurable F (volume.restrict (Ioi 0)) := by
    change AEStronglyMeasurable ((fun t : ℝ => (t:ℂ)^(w-1)) • thetaUpper j) _
    apply AEStronglyMeasurable.smul
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      apply continuousOn_of_forall_continuousAt
      intro t ht
      exact continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
    · exact ((harmonicTheta_continuousOn (4*j)).aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Ioi
  have hb : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖F t‖ ≤ G t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0<t)
    by_cases h1 : 1<t
    · have ha := harmonicTheta_decay (4*j) (by omega) t h1.le
      have he : Real.exp (-Real.pi*(t-1)) ≤ Real.exp 1 * Real.exp (-t) := by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg (show 0 ≤ Real.pi-1 by linarith [Real.pi_gt_three]) (sub_nonneg.mpr h1.le)]
      have hpow := Real.rpow_le_rpow_of_exponent_le h1.le (show w.re-1 ≤ B-1 by linarith)
      simp only [F,thetaUpper,Set.indicator_of_mem (Set.mem_Ioi.mpr h1),norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,Complex.one_re,G]
      have bound := mul_le_mul hpow (ha.trans (mul_le_mul_of_nonneg_left he hM))
        (norm_nonneg _) (Real.rpow_nonneg ht.le _)
      dsimp only [C]
      linarith only [bound]
    · simp only [F,thetaUpper,Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_of_not_gt h1)),smul_zero,norm_zero,G]
      exact mul_nonneg hC (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
  exact hg.mono' hm hb
theorem mellin_theta_split (j : ℕ) (hj : 0<j) (w : ℂ) :
    mellin (fun t : ℝ => harmonicTheta (4*j) (t:ℂ)) w =
      mellin (thetaUpper j) w + mellin (thetaUpper j) (((4*j+1:ℕ):ℂ)-w) := by
  let K : ℂ := ((4*j+1:ℕ):ℂ)
  let U := thetaUpper j
  let V (t : ℝ) := (t:ℂ)^(-K) • U t⁻¹
  have hc (u : ℂ) : MellinConvergent U u :=
    mellin_thetaUpper_convergent j hj u (|u.re|+1) (by positivity) (by linarith [le_abs_self u.re])
  have hV : MellinConvergent V w := by
    apply MellinConvergent.cpow_smul.mpr
    have H := (MellinConvergent.comp_rpow (f := U) (s := w+ -K) (a := -1) (by norm_num)).mpr
      (hc ((w+ -K)/(-1:ℝ)))
    simpa only [Real.rpow_neg_one] using H
  have hl : mellin V w = mellin U (K-w) := by
    rw [show V = (fun t : ℝ => (t:ℂ)^(-K) • U t⁻¹) from rfl,mellin_cpow_smul,mellin_comp_inv]
    congr 1
    ring
  rw [←hl,←(hasMellin_add (hc w) hV).2]
  unfold mellin
  apply integral_congr_ae
  have he : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi,
    ae_restrict_of_ae he] with t (ht : 0<t) hne
  congr 1
  rcases lt_or_gt_of_ne hne with h1|h1
  · have hti : 1<t⁻¹ := (one_lt_inv₀ ht).mpr h1
    have h := harmonicTheta_inversion j (t:ℂ) ht
    simpa only [V,U,thetaUpper,Set.indicator_of_notMem (notMem_Ioi.mpr h1.le),
      Set.indicator_of_mem (mem_Ioi.mpr hti),zero_add,K,Complex.cpow_neg,Complex.cpow_natCast,
      inv_pow,Complex.ofReal_inv,smul_eq_mul] using h
  · have hti : t⁻¹<1 := (inv_lt_one₀ ht).mpr h1
    simp only [V,U,thetaUpper,Set.indicator_of_mem (mem_Ioi.mpr h1),
      Set.indicator_of_notMem (notMem_Ioi.mpr hti.le),smul_zero,add_zero]
end
end OMA.A263979Origin
end


namespace OMA.A263979Origin

open Complex Real Finset MeasureTheory Filter Topology
open scoped BigOperators Classical
noncomputable section

/- The shell decomposition and lattice tail estimate are from
   oeis-a263979.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1. -/
def gMul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def gPow (a : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => gMul (gPow a n) a

private lemma gPow_eq (a : ℤ × ℤ) :
    ∀ n : ℕ, ((a.1 : ℂ) + I * (a.2 : ℂ)) ^ n =
      ((gPow a n).1 : ℂ) + I * ((gPow a n).2 : ℂ)
  | 0 => by simp [gPow]
  | n + 1 => by
    rw [pow_succ, gPow_eq a n, gPow, gMul]
    push_cast; ring_nf; rw [Complex.I_sq]; ring

def box5List : List (ℤ × ℤ) :=
  (List.range 11).flatMap (fun a : ℕ => (List.range 11).map (fun b : ℕ => ((a : ℤ) - 5, (b : ℤ) - 5)))

def latticeCoeff (j m : ℕ) : ℤ :=
  ((box5List.filter fun z => decide (z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m)).map
    fun z => (gPow z (4 * j)).1).sum

private noncomputable def box5 : Finset (ℤ × ℤ) :=
  Finset.Icc (-5 : ℤ) 5 ×ˢ Finset.Icc (-5 : ℤ) 5

private lemma box5List_nodup : box5List.Nodup := by decide

private lemma mem_box5List_iff (z : ℤ × ℤ) : z ∈ box5List ↔ z ∈ box5 := by
  rcases z with ⟨x, y⟩
  simp only [box5List, box5, Finset.mem_product, Finset.mem_Icc]
  constructor
  · intro hz
    rw [List.mem_flatMap] at hz
    rcases hz with ⟨a, ha, hz⟩
    rw [List.mem_map] at hz
    rcases hz with ⟨b, hb, hEq⟩
    rw [List.mem_range] at ha hb
    have hx : x = (a : ℤ) - 5 := (Prod.mk.inj hEq).1.symm
    have hy : y = (b : ℤ) - 5 := (Prod.mk.inj hEq).2.symm
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rw [List.mem_flatMap]
    refine ⟨(x + 5).toNat, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_map]
    refine ⟨(y + 5).toNat, List.mem_range.mpr (by omega), ?_⟩
    apply Prod.ext <;> dsimp <;> rw [Int.toNat_of_nonneg (by omega)] <;> omega

private lemma latticeCoeff_eq_finset (j m : ℕ) :
    latticeCoeff j m =
      ∑ z ∈ box5.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m), (gPow z (4 * j)).1 := by
  unfold latticeCoeff
  have hnd : (box5List.filter fun z => decide (z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m)).Nodup :=
    box5List_nodup.filter _
  rw [← List.sum_toFinset _ hnd]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
    mem_box5List_iff]

private lemma lattice_sum_eq (j m : ℕ) :
    ∑ z ∈ box5.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m),
      ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j) = (latticeCoeff j m : ℂ) := by
  let S := box5.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m)
  have hconj : starRingEnd ℂ (∑ z ∈ S, ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j)) =
      ∑ z ∈ S, ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j) := by
    rw [map_sum]
    refine Finset.sum_equiv (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)) ?_ ?_
    · rintro ⟨a, b⟩
      simp only [S, box5, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.neg_apply, Prod.map_apply,
        Int.natAbs_neg]
      constructor <;> rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hm⟩ <;> exact ⟨⟨⟨h1, h2⟩, ⟨by omega, by omega⟩⟩, hm⟩
    · rintro ⟨a, b⟩ _
      simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.neg_apply, Prod.map_apply,
        map_pow, map_add, map_mul, map_intCast, Complex.conj_I, Int.cast_neg]
      congr 1; ring
  have him : (∑ z ∈ S, ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j)).im = 0 :=
    Complex.conj_eq_iff_im.mp hconj
  have hre : (∑ z ∈ S, ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j)).re = (latticeCoeff j m : ℝ) := by
    rw [Complex.re_sum, latticeCoeff_eq_finset]
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [gPow_eq z (4 * j)]
    simp
  apply Complex.ext
  · simpa using hre
  · simpa using him

private lemma mem_box5_of_sq_le {z : ℤ × ℤ} {M : ℕ} (hM : M ≤ 25)
    (hz : z.1.natAbs ^ 2 + z.2.natAbs ^ 2 ≤ M) : z ∈ box5 := by
  have h1 : z.1.natAbs ≤ 5 := by nlinarith
  have h2 : z.2.natAbs ≤ 5 := by nlinarith
  simp only [box5, Finset.mem_product, Finset.mem_Icc]
  constructor <;> constructor <;> omega

private lemma tsum_exp_neg_sq_int :
    Summable (fun a : ℤ => Real.exp (-(Real.pi / 16) * (a : ℝ) ^ 2)) ∧
    ∑' a : ℤ, Real.exp (-(Real.pi / 16) * (a : ℝ) ^ 2) ≤ 13 := by
  set r : ℝ := Real.exp (-(Real.pi / 16))
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr_lt : r ≤ 16 / 19 := by
    have h1 : (19 / 16 : ℝ) ≤ Real.exp (Real.pi / 16) := by
      have := Real.add_one_le_exp (Real.pi / 16)
      linarith [Real.pi_gt_d2]
    have h2 : r = (Real.exp (Real.pi / 16))⁻¹ := by dsimp only [r]; rw [Real.exp_neg]
    rw [h2, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hr1 : r < 1 := lt_of_le_of_lt hr_lt (by norm_num)
  have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hdom : ∀ a : ℤ, Real.exp (-(Real.pi / 16) * (a : ℝ) ^ 2) ≤ r ^ a.natAbs := by
    intro a
    rw [show r ^ a.natAbs = Real.exp (-(Real.pi / 16) * (a.natAbs : ℝ)) by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (a.natAbs : ℝ) ≤ (a : ℝ) ^ 2 := by
      have hnat : a.natAbs ≤ a.natAbs ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
      have hcast : ((a.natAbs : ℝ) ^ 2) = (a : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← sq_abs (a : ℝ)]; simp
      rw [← hcast]
      exact_mod_cast hnat
    nlinarith [Real.pi_pos]
  have hsum_nat : Summable (fun n : ℕ => Real.exp (-(Real.pi / 16) * (n : ℝ) ^ 2)) :=
    hgeom.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => by simpa using hdom (n : ℤ))
  have hsum_neg : Summable (fun n : ℕ => Real.exp (-(Real.pi / 16) * ((-(n + 1 : ℕ) : ℤ) : ℝ) ^ 2)) := by
    have hshift : Summable (fun n : ℕ => Real.exp (-(Real.pi / 16) * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff 1).mpr hsum_nat
    refine hshift.congr fun n => ?_
    push_cast; rw [neg_sq]
  have hsum_int : Summable (fun a : ℤ => Real.exp (-(Real.pi / 16) * (a : ℝ) ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hsum_nat, hsum_nat.congr fun n => ?_⟩
    push_cast; rw [neg_sq]
  refine ⟨hsum_int, ?_⟩
  have hsplit : ∑' a : ℤ, Real.exp (-(Real.pi / 16) * (a : ℝ) ^ 2) =
      Real.exp 0 + ∑' n : ℕ, Real.exp (-(Real.pi / 16) * ((n + 1 : ℕ) : ℝ) ^ 2) +
      ∑' n : ℕ, Real.exp (-(Real.pi / 16) * ((-(n + 1 : ℕ) : ℤ) : ℝ) ^ 2) := by
    let F : ℤ → ℝ := fun a => Real.exp (-(Real.pi / 16) * (a : ℝ) ^ 2)
    have hFn : Summable (fun n : ℕ => F (n : ℤ)) :=
      hsum_nat.congr fun n => by simp [F]
    have hFm : Summable (fun n : ℕ => F (-(n + 1 : ℕ))) :=
      hsum_neg.congr fun n => by simp [F]
    have h1 := tsum_of_nat_of_neg_add_one (f := F) hFn hFm
    have h2 := hFn.tsum_eq_zero_add
    have h0 : F ((0 : ℕ) : ℤ) = Real.exp 0 := by simp [F]
    have hsum1 : (∑' n : ℕ, F ((n + 1 : ℕ) : ℤ)) =
        ∑' n : ℕ, Real.exp (-(Real.pi / 16) * ((n + 1 : ℕ) : ℝ) ^ 2) :=
      tsum_congr fun n => by simp [F]
    have hsum2 : (∑' n : ℕ, F (-((n : ℤ) + 1))) =
        ∑' n : ℕ, Real.exp (-(Real.pi / 16) * ((-(n + 1 : ℕ) : ℤ) : ℝ) ^ 2) :=
      tsum_congr fun n => by simp [F]
    change ∑' a : ℤ, F a = _
    rw [h1, h2, h0, hsum1, hsum2]
  have hneg_eq : (∑' n : ℕ, Real.exp (-(Real.pi / 16) * ((-(n + 1 : ℕ) : ℤ) : ℝ) ^ 2)) =
      ∑' n : ℕ, Real.exp (-(Real.pi / 16) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    congr 1; ext n; push_cast; rw [neg_sq]
  have htail_le : ∑' n : ℕ, Real.exp (-(Real.pi / 16) * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ r / (1 - r) := by
    have h1 : Summable (fun n : ℕ => r * r ^ n) := hgeom.mul_left r
    have h2 : ∑' n : ℕ, Real.exp (-(Real.pi / 16) * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        ∑' n : ℕ, r * r ^ n := by
      refine Summable.tsum_le_tsum (fun n => ?_)
        ((summable_nat_add_iff 1).mpr hsum_nat) h1
      have h := hdom ((n + 1 : ℕ) : ℤ)
      rw [Int.natAbs_natCast, Int.cast_natCast, pow_succ' r n] at h
      exact h
    refine h2.trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hr_frac : r / (1 - r) ≤ 16 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [hsplit, hneg_eq, Real.exp_zero]
  linarith

private lemma tsum_exp_neg_sq_prod :
    Summable (fun z : ℤ × ℤ => Real.exp (-(Real.pi / 16) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2))) ∧
    ∑' z : ℤ × ℤ, Real.exp (-(Real.pi / 16) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) ≤ 169 := by
  have h1 := tsum_exp_neg_sq_int
  have hmul := h1.1.mul_of_nonneg h1.1 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have heq : (fun z : ℤ × ℤ => Real.exp (-(Real.pi / 16) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2))) =
      (fun z : ℤ × ℤ => Real.exp (-(Real.pi / 16) * (z.1 : ℝ) ^ 2) *
        Real.exp (-(Real.pi / 16) * (z.2 : ℝ) ^ 2)) := by
    ext z; rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  refine ⟨hmul, ?_⟩
  rw [← tsum_mul_tsum_of_summable_norm (h1.1.norm) (h1.1.norm)]
  have hnn : 0 ≤ ∑' a : ℤ, Real.exp (-(Real.pi / 16) * (a : ℝ) ^ 2) :=
    tsum_nonneg fun _ => Real.exp_nonneg _
  nlinarith [h1.2]

private lemma lattice_term_norm (j : ℕ) (x : ℝ) (z : ℤ × ℤ) :
    ‖((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j) *
      Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2))‖ =
    ((z.1.natAbs ^ 2 + z.2.natAbs ^ 2 : ℕ) : ℝ) ^ (2 * j) *
      Real.exp (-Real.pi * x * ((z.1.natAbs ^ 2 + z.2.natAbs ^ 2 : ℕ) : ℝ)) := by
  have hsq : ((z.1.natAbs ^ 2 + z.2.natAbs ^ 2 : ℕ) : ℝ) = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
    push_cast
    rw [← sq_abs (z.1 : ℝ), ← sq_abs (z.2 : ℝ)]
    simp
  rw [norm_mul, norm_pow, Complex.norm_exp]
  have hre : (-(Real.pi : ℂ) * (x : ℂ) * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2)).re =
      -Real.pi * x * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) := by
    simp [sq]
  rw [hre, ← hsq]
  congr 1
  have hz_norm : ‖(z.1 : ℂ) + I * (z.2 : ℂ)‖ ^ 2 = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [show 4 * j = 2 * (2 * j) by ring, pow_mul, hz_norm, ← hsq]

private lemma lattice_tail_pointwise (j M : ℕ) (hj : 0 < j) (hM : M ≤ 25) {x : ℝ} (hx : 1 ≤ x) :
    let f := fun z : ℤ × ℤ =>
      ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2))
    ‖(∑' z : ℤ × ℤ, f z) - ∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * (m : ℂ))‖ ≤
      169 * (((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j) *
        Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) *
        Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) * (x - 1)) := by
  intro f
  let S_M := box5.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 ≤ M)
  have hprod := tsum_exp_neg_sq_prod
  have hC : ∀ n : ℕ, (n : ℝ) ^ (2 * j) * Real.exp (-(Real.pi / 16) * (n : ℝ)) ≤
      (((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j) := by
    intro n
    have h1 := Real.pow_div_factorial_le_exp ((Real.pi / 16) * (n : ℝ)) (by positivity) (2 * j)
    rw [div_le_iff₀ (by positivity)] at h1
    have hpi : (16 : ℝ) / Real.pi ≤ 6 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]
    have h2 : (n : ℝ) ^ (2 * j) = ((16 : ℝ) / Real.pi) ^ (2 * j) * ((Real.pi / 16) * (n : ℝ)) ^ (2 * j) := by
      rw [← mul_pow]; congr 1; field_simp [Real.pi_pos.ne']
    rw [h2, mul_assoc]
    have h3 : ((Real.pi / 16) * (n : ℝ)) ^ (2 * j) * Real.exp (-(Real.pi / 16) * (n : ℝ)) ≤
        (((2 * j).factorial : ℕ) : ℝ) := by
      have he : Real.exp ((Real.pi / 16) * (n : ℝ)) * Real.exp (-(Real.pi / 16) * (n : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-(Real.pi / 16) * (n : ℝ))]
    have h4 : ((16 : ℝ) / Real.pi) ^ (2 * j) ≤ (6 : ℝ) ^ (2 * j) :=
      pow_le_pow_left₀ (by positivity) hpi _
    calc ((16 : ℝ) / Real.pi) ^ (2 * j) * (((Real.pi / 16) * (n : ℝ)) ^ (2 * j) *
            Real.exp (-(Real.pi / 16) * (n : ℝ)))
        ≤ (6 : ℝ) ^ (2 * j) * (((2 * j).factorial : ℕ) : ℝ) :=
          mul_le_mul h4 h3 (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  have hfnorm_le : ∀ z : ℤ × ℤ, ‖f z‖ ≤
      (((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j) *
        Real.exp (-(Real.pi / 16) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := by
    intro z
    rw [lattice_term_norm]
    have hsq : ((z.1.natAbs ^ 2 + z.2.natAbs ^ 2 : ℕ) : ℝ) = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
      push_cast; rw [← sq_abs (z.1 : ℝ), ← sq_abs (z.2 : ℝ)]; simp
    set n := z.1.natAbs ^ 2 + z.2.natAbs ^ 2
    have hexp : Real.exp (-Real.pi * x * (n : ℝ)) ≤
        Real.exp (-(Real.pi / 16) * (n : ℝ)) * Real.exp (-(Real.pi / 16) * (n : ℝ)) := by
      rw [← Real.exp_add]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hpx : Real.pi ≤ Real.pi * x := by nlinarith [hx, Real.pi_pos]
      exact Real.exp_le_exp.mpr (by nlinarith [hpx, Real.pi_pos, hn0])
    calc (n : ℝ) ^ (2 * j) * Real.exp (-Real.pi * x * (n : ℝ))
        ≤ (n : ℝ) ^ (2 * j) * (Real.exp (-(Real.pi / 16) * (n : ℝ)) *
            Real.exp (-(Real.pi / 16) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = ((n : ℝ) ^ (2 * j) * Real.exp (-(Real.pi / 16) * (n : ℝ))) *
            Real.exp (-(Real.pi / 16) * (n : ℝ)) := by ring
      _ ≤ (((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j) *
            Real.exp (-(Real.pi / 16) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := by
          rw [← hsq]; exact mul_le_mul_of_nonneg_right (hC n) (Real.exp_nonneg _)
  have hsum_norm : Summable (fun z => ‖f z‖) :=
    (hprod.1.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hfnorm_le
  have hsum_f : Summable f := hsum_norm.of_norm
  have hSM_eq : ∑ z ∈ S_M, f z =
      ∑ m ∈ Finset.Icc 1 M, (latticeCoeff j m : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * (m : ℂ)) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := S_M) (t := Finset.Icc 0 M) (g := fun z : ℤ × ℤ => z.1.natAbs ^ 2 + z.2.natAbs ^ 2)
      (f := f) (fun z hz => by
        simp only [Finset.mem_Icc, Nat.zero_le, true_and]
        exact (Finset.mem_filter.mp hz).2)
    rw [← hfib]
    have hsplit0 : Finset.Icc 0 M = insert 0 (Finset.Icc 1 M) := by ext k; simp; omega
    rw [hsplit0, Finset.sum_insert (by simp)]
    have h0 : ∑ z ∈ S_M.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = 0), f z = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hn0 : z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = 0 := (Finset.mem_filter.mp hz).2
      have hz1 : z.1 = 0 := Int.natAbs_eq_zero.mp (by nlinarith)
      have hz2 : z.2 = 0 := Int.natAbs_eq_zero.mp (by nlinarith)
      have hj0 : 4 * j ≠ 0 := by omega
      simp [f, hz1, hz2, zero_pow hj0]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hfilt : S_M.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m) =
        box5.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m) := by
      ext z
      simp only [S_M, Finset.mem_filter]
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      constructor
      · rintro ⟨⟨hb, _⟩, rfl⟩; exact ⟨hb, rfl⟩
      · rintro ⟨hb, rfl⟩; exact ⟨⟨hb, hmM⟩, rfl⟩
    rw [hfilt]
    have hfac : ∑ z ∈ box5.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m), f z =
        (∑ z ∈ box5.filter (fun z => z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m),
          ((z.1 : ℂ) + I * (z.2 : ℂ)) ^ (4 * j)) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * (m : ℂ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hm_eq : z.1.natAbs ^ 2 + z.2.natAbs ^ 2 = m := (Finset.mem_filter.mp hz).2
      have hsq : ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2) = (m : ℂ) := by
        have h1 : (z.1 : ℤ) ^ 2 + (z.2 : ℤ) ^ 2 = (m : ℤ) := by
          have : (z.1.natAbs : ℤ) ^ 2 + (z.2.natAbs : ℤ) ^ 2 = (m : ℤ) := by exact_mod_cast hm_eq
          simpa [sq_abs] using this
        exact_mod_cast h1
      simp [f, hsq]
    rw [hfac, lattice_sum_eq]
  rw [← hSM_eq, ← hsum_f.sum_add_tsum_compl (s := S_M), add_sub_cancel_left]
  have hcompl_norm : Summable (fun z : {z : ℤ × ℤ // z ∉ S_M} => ‖f z.1‖) :=
    hsum_norm.subtype _
  refine (norm_tsum_le_tsum_norm hcompl_norm).trans ?_
  have hle_ind : ∑' z : {z : ℤ × ℤ // z ∉ S_M}, ‖f z.1‖ ≤
      ∑' z : ℤ × ℤ, ((((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j) *
        Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) *
        Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) * (x - 1))) *
        Real.exp (-(Real.pi / 16) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := by
    have h1 : ∑' z : {z : ℤ × ℤ // z ∉ S_M}, ‖f z.1‖ =
        ∑' z : ℤ × ℤ, if z ∈ S_M then (0 : ℝ) else ‖f z‖ := by
      have hsub := tsum_subtype_eq_of_support_subset
        (s := (S_M : Set (ℤ × ℤ))ᶜ)
        (f := fun z : ℤ × ℤ => if z ∈ S_M then (0 : ℝ) else ‖f z‖)
        (fun z hz => by
          simp only [Function.mem_support, ne_eq, Set.mem_compl_iff, Finset.mem_coe] at hz ⊢
          intro hmem; exact hz (by simp [hmem]))
      rw [← hsub]
      congr 1; ext z
      have hz' : z.1 ∉ S_M := z.2
      simp [hz']
    rw [h1]
    refine Summable.tsum_le_tsum (fun z => ?_) ?_ (hprod.1.mul_left _)
    · split_ifs with hz
      · positivity
      · have hn_gt : M + 1 ≤ z.1.natAbs ^ 2 + z.2.natAbs ^ 2 := by
          by_contra hlt
          push Not at hlt
          have hle : z.1.natAbs ^ 2 + z.2.natAbs ^ 2 ≤ M := Nat.lt_succ_iff.mp hlt
          exact hz (Finset.mem_filter.mpr ⟨mem_box5_of_sq_le hM hle, hle⟩)
        set n := z.1.natAbs ^ 2 + z.2.natAbs ^ 2
        have hnr : ((M + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_gt
        have hsq : ((n : ℕ) : ℝ) = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
          dsimp only [n]; push_cast; rw [← sq_abs (z.1 : ℝ), ← sq_abs (z.2 : ℝ)]; simp
        rw [lattice_term_norm]
        have hexp_split : Real.exp (-Real.pi * x * (n : ℝ)) =
            Real.exp (-(Real.pi / 16) * (n : ℝ)) * Real.exp (-(Real.pi / 16) * (n : ℝ)) *
            Real.exp (-(7 * Real.pi / 8) * (n : ℝ)) * Real.exp (-Real.pi * (n : ℝ) * (x - 1)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hexp_split]
        have he1 : Real.exp (-(7 * Real.pi / 8) * (n : ℝ)) ≤
            Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hnr])
        have he2 : Real.exp (-Real.pi * (n : ℝ) * (x - 1)) ≤
            Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) * (x - 1)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : 0 ≤ Real.pi * (x - 1) := mul_nonneg Real.pi_pos.le (by linarith)
          nlinarith [hnr]
        calc (n : ℝ) ^ (2 * j) * (Real.exp (-(Real.pi / 16) * (n : ℝ)) *
                Real.exp (-(Real.pi / 16) * (n : ℝ)) *
                Real.exp (-(7 * Real.pi / 8) * (n : ℝ)) *
                Real.exp (-Real.pi * (n : ℝ) * (x - 1)))
            = ((n : ℝ) ^ (2 * j) * Real.exp (-(Real.pi / 16) * (n : ℝ))) *
                Real.exp (-(7 * Real.pi / 8) * (n : ℝ)) *
                Real.exp (-Real.pi * (n : ℝ) * (x - 1)) *
                Real.exp (-(Real.pi / 16) * (n : ℝ)) := by ring
          _ ≤ ((((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j)) *
                Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) *
                Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) * (x - 1)) *
                Real.exp (-(Real.pi / 16) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := by
              rw [← hsq]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul (hC n) he1 (Real.exp_nonneg _) (by positivity)) he2
                  (Real.exp_nonneg _) (by positivity))
                (Real.exp_nonneg _)
    · refine hsum_norm.of_nonneg_of_le (fun z => by split_ifs <;> positivity)
        (fun z => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
  refine hle_ind.trans ?_
  rw [tsum_mul_left]
  have hnn : 0 ≤ (((2 * j).factorial : ℕ) : ℝ) * (6 : ℝ) ^ (2 * j) *
      Real.exp (-(7 * Real.pi / 8) * ((M + 1 : ℕ) : ℝ)) *
      Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) * (x - 1)) := by positivity
  nlinarith [hprod.2]


end
end OMA.A263979Origin

namespace OMA.A263979Origin

open Complex Real Finset MeasureTheory Filter Set
open scoped Topology BigOperators Classical
noncomputable section

private def damp (a x : ℝ) : ℝ := Real.exp (-a * (x - 1))

private lemma damp_eq (a x : ℝ) : damp a x = Real.exp a * Real.exp (-(a * x)) := by
  rw [damp, ← Real.exp_add]
  congr 1
  ring

private lemma damp_pos (a x : ℝ) : 0 < damp a x := Real.exp_pos _

private lemma hasDerivAt_damp (a x : ℝ) :
    HasDerivAt (damp a) (-a * damp a x) x := by
  have hd := (((hasDerivAt_id x).sub_const 1).const_mul (-a)).exp
  unfold damp
  simpa [mul_comm] using hd

private lemma integrable_monomial {a : ℝ} (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-(a * x))) (Ioi 0) := by
  have hg := Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
  rw [add_sub_cancel_right] at hg
  simp only [Real.rpow_natCast] at hg
  have hm := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => Real.exp (-x) * x ^ k) 0 ha).2 (by simpa using hg)
  have hc := hm.const_mul ((a ^ k)⁻¹)
  refine IntegrableOn.congr_fun hc ?_ measurableSet_Ioi
  intro x _
  dsimp only
  rw [mul_pow, mul_comm (Real.exp _), ← mul_assoc,
    ← mul_assoc ((a ^ k)⁻¹) (a ^ k) (x ^ k), inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]

private lemma integral_monomial {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (∫ x : ℝ in Ioi 0, x ^ k * Real.exp (-(a * x))) = (k.factorial : ℝ) * (1 / a) ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) ha
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  rw [Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one, Real.rpow_natCast, mul_comm] at h
  exact h

private lemma integrable_mass {a : ℝ} (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * damp a x) (Ioi 1) := by
  simp only [damp_eq, mul_left_comm (_ ^ _) (Real.exp a)]
  exact ((integrable_monomial ha k).mono_set (Ioi_subset_Ioi (by norm_num))).const_mul _

private lemma log_bounds {x : ℝ} (hx : 1 ≤ x) : 0 ≤ Real.log x ∧ Real.log x ≤ x :=
  ⟨Real.log_nonneg hx, (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩

private lemma integrable_logged {a : ℝ} (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun x : ℝ => (x ^ k * Real.log x) * damp a x) (Ioi 1) := by
  refine (integrable_mass ha (k+1)).mono' ?_ ?_
  · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
    exact ((continuous_pow _).continuousOn.mul
      (Real.continuousOn_log.mono (by intro x hx; simp; linarith [mem_Ioi.mp hx]))).mul
      (by unfold damp; fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := (mem_Ioi.mp hx).le
    have h := log_bounds hx1
    have hx0 : 0 ≤ x := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hx0 _) h.1)
      (damp_pos _ _).le), pow_succ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 (pow_nonneg hx0 _))
      (damp_pos _ _).le

private lemma integrable_recip {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => (1 / x) * damp a x) (Ioi 1) := by
  refine (integrable_mass ha 0).mono' ?_ ?_
  · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
    exact (continuousOn_const.div continuousOn_id (fun x hx => by dsimp; linarith [mem_Ioi.mp hx])).mul
      (by unfold damp; fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (damp_pos _ _).le),
      pow_zero, one_mul]
    exact mul_le_of_le_one_left (damp_pos _ _).le
      ((div_le_iff₀ hx0).2 (by linarith [mem_Ioi.mp hx]))

private lemma tendsto_mass {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * damp a x) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) a ha
  simp only [Real.rpow_natCast] at h
  simpa only [damp_eq, neg_mul, mul_left_comm (_ ^ _) (Real.exp a), mul_zero] using h.const_mul (Real.exp a)

private lemma tendsto_logged {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun x : ℝ => (x ^ k * Real.log x) * damp a x) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' (tendsto_mass ha (k+1)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    exact mul_nonneg (mul_nonneg (pow_nonneg hx0 _) (log_bounds hx).1) (damp_pos _ _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_bounds hx).2
      (pow_nonneg hx0 _)) (damp_pos _ _).le

private def mass (a : ℝ) (k : ℕ) : ℝ := ∫ x : ℝ in Ioi 1, x ^ k * damp a x
private def logged (a : ℝ) (k : ℕ) : ℝ := ∫ x : ℝ in Ioi 1, (x ^ k * Real.log x) * damp a x
private def recip (a : ℝ) : ℝ := ∫ x : ℝ in Ioi 1, (1 / x) * damp a x

private lemma mass_zero {a : ℝ} (ha : 0 < a) : mass a 0 = 1 / a := by
  have hlim : Tendsto (damp a) atTop (𝓝 0) := by simpa using tendsto_mass ha 0
  have hi : IntegrableOn (fun x => -a * damp a x) (Ioi (1 : ℝ)) := by
    simpa only [IntegrableOn, pow_zero, one_mul] using (integrable_mass ha 0).const_mul (-a)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x (_ : x ∈ Ici (1 : ℝ)) => hasDerivAt_damp a x) hi hlim
  rw [integral_const_mul, damp, sub_self, mul_zero, Real.exp_zero, zero_sub] at h
  simp only [mass, pow_zero, one_mul]
  apply (eq_div_iff ha.ne').2
  linarith

private lemma mass_succ {a : ℝ} (ha : 0 < a) (k : ℕ) :
    mass a (k+1) = (1 + (k+1 : ℝ) * mass a k) / a := by
  have hd (x : ℝ) :
      HasDerivAt (fun x : ℝ => x ^ (k+1) * damp a x)
        ((k+1 : ℝ) * (x ^ k * damp a x) - a * (x ^ (k+1) * damp a x)) x := by
    refine ((hasDerivAt_pow (k+1) x).mul (hasDerivAt_damp a x)).congr_deriv ?_
    push_cast
    ring
  have hi := ((integrable_mass ha k).const_mul (k+1 : ℝ)).sub
    ((integrable_mass ha (k+1)).const_mul a)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x (_ : x ∈ Ici (1:ℝ)) => hd x)
    hi (tendsto_mass ha (k+1))
  rw [integral_sub ((integrable_mass ha k).const_mul _) ((integrable_mass ha (k+1)).const_mul _),
    integral_const_mul, integral_const_mul] at h
  simp only [one_pow, damp, sub_self, mul_zero, Real.exp_zero, one_mul, zero_sub] at h
  simp only [mass, damp]
  apply (eq_div_iff ha.ne').2
  linarith

private lemma logged_zero {a : ℝ} (ha : 0 < a) : logged a 0 = recip a / a := by
  have hd (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) :
      HasDerivAt (fun x : ℝ => Real.log x * damp a x)
        ((1 / x) * damp a x - a * (Real.log x * damp a x)) x := by
    have hx0 : x ≠ 0 := by linarith [mem_Ici.mp hx]
    refine ((Real.hasDerivAt_log hx0).mul (hasDerivAt_damp a x)).congr_deriv ?_
    rw [one_div]
    ring
  have hi := (integrable_recip ha).sub ((integrable_logged ha 0).const_mul a)
  simp only [pow_zero, one_mul] at hi
  have hl := tendsto_logged ha 0
  simp only [pow_zero, one_mul] at hl
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl
  have hh : IntegrableOn (fun x => a * (Real.log x * damp a x)) (Ioi (1:ℝ)) := by
    simpa only [IntegrableOn, pow_zero, one_mul] using (integrable_logged ha 0).const_mul a
  rw [integral_sub (integrable_recip ha) hh, integral_const_mul] at h
  simp only [Real.log_one, zero_mul, sub_zero] at h
  simp only [logged, recip, pow_zero, one_mul]
  apply (eq_div_iff ha.ne').2
  linarith

private lemma logged_succ {a : ℝ} (ha : 0 < a) (k : ℕ) :
    logged a (k+1) = ((k+1 : ℝ) * logged a k + mass a k) / a := by
  have hd (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) :
      HasDerivAt (fun x : ℝ => (x ^ (k+1) * Real.log x) * damp a x)
        ((k+1 : ℝ) * ((x ^ k * Real.log x) * damp a x) + (x ^ k * damp a x) -
          a * ((x ^ (k+1) * Real.log x) * damp a x)) x := by
    have hx0 : x ≠ 0 := by linarith [mem_Ici.mp hx]
    refine (((hasDerivAt_pow (k+1) x).mul (Real.hasDerivAt_log hx0)).mul
      (hasDerivAt_damp a x)).congr_deriv ?_
    push_cast
    simp only [Pi.mul_apply]
    rw [pow_succ x k]
    field_simp [hx0]
    ring
  have h₁ := (integrable_logged ha k).const_mul (k+1 : ℝ)
  have h₂ := integrable_mass ha k
  have h₃ := (integrable_logged ha (k+1)).const_mul a
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((h₁.add h₂).sub h₃)
    (tendsto_logged ha (k+1))
  have hs := integral_sub (h₁.add h₂) h₃
  simp only [Pi.add_apply] at hs
  rw [hs, integral_add h₁ h₂, integral_const_mul, integral_const_mul] at h
  simp only [Real.log_one, mul_zero, zero_mul, sub_zero] at h
  simp only [logged, mass]
  apply (eq_div_iff ha.ne').2
  linarith

end
end OMA.A263979Origin

namespace OMA.A263979Origin

open Real Finset MeasureTheory Set
open scoped BigOperators
noncomputable section

/- A lower polynomial for the reciprocal comes from
   `1 - (1+y) Q(y) = P(y)^2`, with `P(-1) = 1`.
   Keeping this square bounds the error after integration. -/

private def recipPoly : List ℤ := [3132, -3060, 2628, -1620, 567, -81]
private def squarePoly : List ℤ := [4, -72, 432, -1008, 1053, -486, 81]

private def poly (cs : List ℤ) (y : ℝ) : ℝ :=
  (∑ k ∈ range cs.length, (cs[k]?.getD 0 : ℝ) * y ^ k) / 3136

private def laplacePoly {K : Type*} [Field K] (cs : List ℤ) (r : K) : K :=
  (∑ k ∈ range cs.length, ((cs[k]?.getD 0 : ℤ) : K) * (k.factorial : K) * r ^ (k+1)) / 3136

private lemma poly_square (y : ℝ) :
    poly squarePoly y = ((2 - 18*y + 27*y^2 - 9*y^3) / 56)^2 := by
  norm_num [poly, squarePoly, Finset.sum_range_succ]
  ring

private lemma poly_recip (y : ℝ) : 1 - (1+y) * poly recipPoly y = poly squarePoly y := by
  norm_num [poly, recipPoly, squarePoly, Finset.sum_range_succ]
  ring

private lemma integrable_poly {a : ℝ} (ha : 0 < a) (cs : List ℤ) :
    IntegrableOn (fun y => poly cs y * Real.exp (-(a*y))) (Ioi 0) := by
  have h := integrable_finsetSum (range cs.length)
    (fun k _ => (integrable_monomial ha k).const_mul (cs[k]?.getD 0 : ℝ))
  have hs := h.div_const (3136 : ℝ)
  simp only [poly, div_mul_eq_mul_div, Finset.sum_mul, mul_assoc]
  exact hs

private lemma integral_poly {a : ℝ} (ha : 0 < a) (cs : List ℤ) :
    (∫ y in Ioi 0, poly cs y * Real.exp (-(a*y))) = laplacePoly cs (1/a) := by
  simp only [poly, div_mul_eq_mul_div, Finset.sum_mul, mul_assoc, integral_div]
  rw [integral_finsetSum _ (fun k _ => (integrable_monomial ha k).const_mul _)]
  simp only [integral_const_mul, integral_monomial ha, laplacePoly, mul_assoc]

private lemma shift_integral (g : ℝ → ℝ) :
    (∫ y : ℝ in Ioi 0, g (y+1)) = ∫ x : ℝ in Ioi 1, g x := by
  have h := (measurePreserving_add_right volume (1 : ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding g (Ioi 1)
  have he : (fun y : ℝ => y+1) ⁻¹' Set.Ioi 1 = Set.Ioi (0 : ℝ) := by ext y; simp
  rwa [he] at h

private lemma recip_bounds {a : ℝ} (ha : 3 ≤ a) :
    laplacePoly recipPoly (1/a) ≤ recip a ∧ recip a ≤ laplacePoly recipPoly (1/a) + 1/2000 := by
  have ha0 : 0 < a := by linarith
  let f (y : ℝ) := (1 / (1+y)) * Real.exp (-(a*y))
  have heq : ∀ y : ℝ, (1 / (y+1)) * damp a (y+1) = f y := by
    intro y
    simp [f, damp, add_comm, neg_mul]
  have hI : IntegrableOn f (Ioi 0) := by
    have h := ((measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding).2 (integrable_recip ha0)
    have he : (fun y : ℝ => y+1) ⁻¹' Set.Ioi 1 = Set.Ioi (0 : ℝ) := by ext y; simp
    rw [he] at h
    exact h.congr (Filter.Eventually.of_forall heq)
  have hF : (∫ y : ℝ in Ioi 0, f y) = recip a := by
    simp only [← heq, recip, shift_integral (fun x => (1/x) * damp a x)]
  have hQ := integrable_poly ha0 recipPoly
  have hP := integrable_poly (by norm_num : (0:ℝ) < 3) squarePoly
  have hdiff : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ f y - poly recipPoly y * Real.exp (-(a*y)) ∧
        f y - poly recipPoly y * Real.exp (-(a*y)) ≤ poly squarePoly y * Real.exp (-(3*y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    have hx : 0 < 1+y := by linarith
    have hP0 : 0 ≤ poly squarePoly y := by rw [poly_square]; positivity
    have hs : f y - poly recipPoly y * Real.exp (-(a*y)) =
        (poly squarePoly y / (1+y)) * Real.exp (-(a*y)) := by
      dsimp only [f]
      rw [← sub_mul, ← poly_recip]
      congr 1
      field_simp [hx.ne']
    rw [hs]
    constructor
    · positivity
    · apply mul_le_mul
      · exact (div_le_iff₀ hx).2 (by nlinarith only [mul_nonneg hP0 hy0.le])
      · exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) hy0.le])
      · positivity
      · exact hP0
  have hl := integral_nonneg_of_ae (hdiff.mono fun _ h => h.1)
  have hu := integral_mono_ae (hI.sub hQ) hP (hdiff.mono fun _ h => h.2)
  change 0 ≤ ∫ y in Ioi (0:ℝ), f y - poly recipPoly y * Real.exp (-(a*y)) at hl
  change (∫ y in Ioi (0:ℝ), f y - poly recipPoly y * Real.exp (-(a*y))) ≤
    ∫ y in Ioi (0:ℝ), poly squarePoly y * Real.exp (-(3*y)) at hu
  rw [integral_sub hI hQ, hF, integral_poly ha0] at hl hu
  have hsmall : laplacePoly squarePoly (1/3 : ℝ) ≤ 1/2000 := by
    norm_num [laplacePoly, squarePoly, Finset.sum_range_succ, Nat.factorial]
  rw [integral_poly (by norm_num : (0:ℝ) < 3)] at hu
  exact ⟨by linarith, by linarith only [hu, hsmall]⟩

private lemma recip_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : recip b ≤ recip a := by
  apply integral_mono_ae (integrable_recip (ha.trans_le hab)) (integrable_recip ha)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 < x := hx
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hx1.le)])

end
end OMA.A263979Origin

namespace OMA.A263979Origin

open Complex Real MeasureTheory Filter Set Asymptotics
open scoped Topology BigOperators Classical ComplexConjugate
noncomputable section

private def theta (j : ℕ) (x : ℝ) : ℂ := harmonicTheta (4*j) (x:ℂ)

private lemma theta_eq_lattice (j : ℕ) : theta j = (fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) *
      Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))) := by
  funext x
  simp only [theta, harmonicTheta, thetaGeneratorTerm, mul_zero, zero_mul, add_zero]

private lemma theta_real (j : ℕ) (x : ℝ) : ((theta j x).re : ℂ) = theta j x := by
  have hc : conj (theta j x) = theta j x := by
    let e : (ℤ×ℤ) ≃ (ℤ×ℤ) := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
    rw [theta, harmonicTheta, Complex.conj_tsum]
    conv_rhs => rw [← e.tsum_eq]
    apply tsum_congr
    intro v
    simp [thetaGeneratorTerm, e, ← Complex.exp_conj, Complex.conj_I]
  apply Complex.ext <;> simp [Complex.conj_eq_iff_im.mp hc]

private def weight (k : ℕ) (b : Bool) (x : ℝ) : ℝ :=
  x ^ k * (if b then Real.log x else 1)

private def thetaMoment (j k : ℕ) (b : Bool) : ℝ :=
  ∫ x in Ioi (1 : ℝ), weight k b x * (theta j x).re

private lemma weight_nonneg (k : ℕ) (b : Bool) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ weight k b x := by
  have hx0 : 0 ≤ x := by linarith
  have hlog := (log_bounds hx).1
  cases b <;> simp [weight] <;> positivity

private lemma mellin_upper_moment (j k : ℕ) (b : Bool) :
    mellin (fun x => (if b then Real.log x else 1) • thetaUpper j x) ((k+1 : ℕ) : ℂ) =
      (thetaMoment j k b : ℂ) := by
  let g (x : ℝ) : ℂ := (x : ℂ) ^ (((k+1 : ℕ) : ℂ) - 1) •
    ((if b then Real.log x else 1) • theta j x)
  have heq : (fun x : ℝ => (x : ℂ) ^ (((k+1 : ℕ) : ℂ) - 1) •
      ((if b then Real.log x else 1) • thetaUpper j x)) = (Ioi 1).indicator g := by
    funext x
    by_cases hx : x ∈ Ioi (1:ℝ) <;> simp [g, thetaUpper, theta, hx]
  have he : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 := Set.inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num))
  unfold mellin thetaMoment
  rw [heq, setIntegral_indicator measurableSet_Ioi, he, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  have hcast : ((↑(k+1) : ℂ) - 1) = (k : ℂ) := by push_cast; ring
  simp only [g, hcast, Complex.cpow_natCast, Complex.real_smul, smul_eq_mul,
    weight, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [theta_real]
  ring

private lemma hasDerivAt_upper (j : ℕ) (hj : 0 < j) (w : ℂ) :
    HasDerivAt (mellin (thetaUpper j)) (mellin (fun t => Real.log t • thetaUpper j t) w) w := by
  have hloc : LocallyIntegrableOn (thetaUpper j) (Ioi 0) := by
    have hc := mellin_thetaUpper_convergent j hj 1 1 (by norm_num) (by simp)
    unfold MellinConvergent at hc
    simp only [sub_self, Complex.cpow_zero, one_smul] at hc
    exact hc.locallyIntegrableOn
  have htEq : (fun t : ℝ => harmonicTheta (4*j) (t:ℂ)) =ᶠ[atTop] thetaUpper j := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    simp [thetaUpper, show x ∈ Ioi (1:ℝ) from hx]
  have htop : thetaUpper j =O[atTop] (· ^ (-(w.re+1))) :=
    (harmonicTheta_isBigO_rpow (4*j) (by omega) _).congr' htEq Filter.EventuallyEq.rfl
  have heq : thetaUpper j =ᶠ[𝓝[>] (0:ℝ)] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with x hx
    exact Set.indicator_of_notMem (notMem_Ioi.mpr hx.2.le) _
  have hbot : thetaUpper j =O[𝓝[>] (0:ℝ)] (· ^ (-(w.re-1))) := by
    have hz : (fun _ : ℝ => (0 : ℂ)) =O[𝓝[>] (0:ℝ)] (· ^ (-(w.re-1))) :=
      isBigO_zero _ _
    exact hz.congr' heq.symm Filter.EventuallyEq.rfl
  exact (mellin_hasDerivAt_of_isBigO_rpow hloc htop (by linarith) hbot (by linarith)).2

private def originMass (j : ℕ) : ℝ := thetaMoment j (2*j+1) false + thetaMoment j (2*j-2) false
private def originSlope (j : ℕ) : ℝ := thetaMoment j (2*j+1) true - thetaMoment j (2*j-2) true

private lemma origin_formula (j : ℕ) (hj : 0 < j) :
    (logDeriv (fun s : ℂ => (Real.pi:ℂ)^(2*j)/4 * mellin (theta j) (s+(2*j:ℕ))) 2).re =
      originSlope j / originMass j := by
  let c : ℂ := (Real.pi:ℂ)^(2*j)/4
  let shift (s : ℂ) : ℂ := s + (2*j:ℕ)
  let reflect (s : ℂ) : ℂ := ((4*j+1 : ℕ) : ℂ) - shift s
  let H : ℂ → ℂ := mellin (thetaUpper j)
  let H' : ℂ → ℂ := mellin (fun t => Real.log t • thetaUpper j t)
  have he : (fun s : ℂ => c * mellin (theta j) (s+(2*j:ℕ))) =
      fun s => c * (H (shift s) + H (reflect s)) := by
    funext s
    unfold theta
    rw [mellin_theta_split j hj]
  have h₁ : HasDerivAt shift 1 2 := (hasDerivAt_id _).add_const _
  have h₂ : HasDerivAt reflect (-1) 2 := h₁.const_sub _
  have hd₁ := (hasDerivAt_upper j hj (shift 2)).comp 2 h₁
  have hd₂ := (hasDerivAt_upper j hj (reflect 2)).comp 2 h₂
  have hd : HasDerivAt (fun s => c * (H (shift s) + H (reflect s)))
      (c * (H' (shift 2) - H' (reflect 2))) 2 := by
    simpa [H, H', Function.comp_def, sub_eq_add_neg] using (hd₁.add hd₂).const_mul c
  have hp : shift 2 = (((2*j+1)+1 : ℕ) : ℂ) := by
    dsimp [shift]
    push_cast
    ring
  have hm : reflect 2 = (((2*j-2)+1 : ℕ) : ℂ) := by
    dsimp [reflect, shift]
    push_cast [Nat.cast_sub (by omega : 2 ≤ 2*j)]
    ring
  have hv (k : ℕ) : H (((k+1 : ℕ) : ℂ)) = (thetaMoment j k false : ℂ) := by
    simpa [H] using mellin_upper_moment j k false
  have hs (k : ℕ) : H' (((k+1 : ℕ) : ℂ)) = (thetaMoment j k true : ℂ) :=
    mellin_upper_moment j k true
  have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  change (logDeriv (fun s : ℂ => c * mellin (theta j) (s+(2*j:ℕ))) 2).re = _
  rw [he, logDeriv_apply, hd.deriv, hp, hm, hv, hv, hs, hs, mul_div_mul_left _ _ hc]
  simp only [originSlope, originMass, ← Complex.ofReal_sub, ← Complex.ofReal_add,
    ← Complex.ofReal_div, Complex.ofReal_re]

end
end OMA.A263979Origin

namespace OMA.A263979Origin

open Finset MeasureTheory Real
open scoped BigOperators Classical
noncomputable section

private def truncated (j : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 25, (latticeCoeff j n : ℝ) * Real.exp (-(Real.pi * n * x))

private lemma tail_coefficient {j : ℕ} (hj : 0 < j) (hj' : j ≤ 3) :
    169 * ((2*j).factorial : ℝ) * (6 : ℝ)^(2*j) * Real.exp (-(7*Real.pi/8)*26)
      ≤ 1 / 200000000000 := by
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff_of_pos_left one_pos (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp 1]
  have h70 : Real.exp (-(7*Real.pi/8)*26) ≤ (1/2 : ℝ)^70 := by
    calc
      _ ≤ Real.exp (70 * (-1)) := Real.exp_le_exp.mpr (by linarith [Real.pi_gt_d2])
      _ = Real.exp (-1)^70 := by simpa only [Nat.cast_ofNat] using Real.exp_nat_mul (-1) 70
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) he _
  refine (mul_le_mul_of_nonneg_left h70 (by positivity)).trans ?_
  interval_cases j <;> norm_num [Nat.factorial]

private lemma tail_pointwise {j : ℕ} (hj : 0 < j) (hj' : j ≤ 3) {x : ℝ} (hx : 1 ≤ x) :
    |(theta j x).re - truncated j x| ≤ (1/200000000000) * damp 1 x := by
  have he : ∑ n ∈ Finset.Icc 1 25, (latticeCoeff j n : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * (n : ℂ)) = (truncated j x : ℂ) := by
    unfold truncated
    push_cast [Complex.ofReal_exp]
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    ring_nf
  have h := lattice_tail_pointwise j 25 hj (by decide) hx
  have hθ := congrFun (theta_eq_lattice j) x
  dsimp only at hθ h
  rw [← hθ, he] at h
  have h1 := (Complex.abs_re_le_norm (theta j x - (truncated j x : ℂ))).trans h
  simp only [Complex.sub_re, Complex.ofReal_re, Nat.reduceAdd, Nat.cast_ofNat] at h1
  refine h1.trans ?_
  apply mul_le_mul (tail_coefficient hj hj') _ (Real.exp_nonneg _) (by norm_num)
  apply Real.exp_le_exp.mpr
  have hp : (1:ℝ) ≤ Real.pi * 26 := by linarith [Real.pi_gt_three]
  exact (by nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hx)] :
    -Real.pi * 26 * (x - 1) ≤ -1 * (x-1))

private lemma weight_le_pow (k : ℕ) (b : Bool) (hk : k ≤ 7) {x : ℝ} (hx : 1 ≤ x) :
    weight k b x ≤ x^8 := by
  have hx0 : 0 ≤ x := by linarith
  cases b
  · simp only [weight, Bool.false_eq_true, if_false, mul_one]
    exact pow_le_pow_right₀ hx (by omega)
  · simp only [weight, if_true]
    calc
      _ ≤ x^k * x := mul_le_mul_of_nonneg_left (log_bounds hx).2 (pow_nonneg hx0 _)
      _ = x^(k+1) := (pow_succ x k).symm
      _ ≤ _ := pow_le_pow_right₀ hx (by omega)

private def oneShell (a : ℝ) (k : ℕ) (b : Bool) : ℝ :=
  if b then logged a k else mass a k

private lemma integrable_weight {a : ℝ} (ha : 0 < a) (k : ℕ) (b : Bool) :
    IntegrableOn (fun x : ℝ => weight k b x * damp a x) (Set.Ioi 1) := by
  cases b
  · simpa [weight] using integrable_mass ha k
  · simpa [weight] using integrable_logged ha k

private lemma oneShell_eq (a : ℝ) (k : ℕ) (b : Bool) :
    oneShell a k b = ∫ x in Set.Ioi (1:ℝ), weight k b x * damp a x := by
  cases b <;> simp [oneShell, weight, mass, logged]

private def approxMoment (j k : ℕ) (b : Bool) : ℝ :=
  ∑ n ∈ Finset.Icc 1 25, ((latticeCoeff j n : ℝ) * Real.exp (-Real.pi)^n) *
    oneShell (Real.pi*n) k b

private lemma truncated_combine (j k : ℕ) (b : Bool) (x : ℝ) :
    weight k b x * truncated j x =
      ∑ n ∈ Finset.Icc 1 25, ((latticeCoeff j n : ℝ) * Real.exp (-Real.pi)^n) *
        (weight k b x * damp (Real.pi*n) x) := by
  rw [truncated, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hx : Real.exp (-(Real.pi * n * x)) = Real.exp (-Real.pi)^n * damp (Real.pi*n) x := by
    rw [← Real.exp_nat_mul, damp, ← Real.exp_add]
    congr 1
    ring
  rw [hx]
  ring

private lemma integrable_truncated (j k : ℕ) (b : Bool) :
    IntegrableOn (fun x : ℝ => weight k b x * truncated j x) (Set.Ioi 1) := by
  simp_rw [truncated_combine]
  apply integrable_finsetSum
  intro n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  exact (integrable_weight (mul_pos Real.pi_pos hn0) k b).const_mul _

private lemma integral_truncated (j k : ℕ) (b : Bool) :
    (∫ x in Set.Ioi (1:ℝ), weight k b x * truncated j x) = approxMoment j k b := by
  simp_rw [truncated_combine]
  rw [integral_finsetSum]
  · unfold approxMoment
    simp_rw [integral_const_mul, oneShell_eq]
  · intro n hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact (integrable_weight (mul_pos Real.pi_pos hn0) k b).const_mul _

private lemma approxMoment_error {j k : ℕ} (hj : 0 < j) (hj' : j ≤ 3) (hk : k ≤ 7) (b : Bool) :
    |thetaMoment j k b - approxMoment j k b| ≤ 1/1000000 := by
  let majorant (x : ℝ) := (1/200000000000 : ℝ) * (x^8 * damp 1 x)
  let err (x : ℝ) := weight k b x * ((theta j x).re - truncated j x)
  have hI : IntegrableOn majorant (Set.Ioi 1) := (integrable_mass one_pos 8).const_mul _
  have hbound : ∀ᵐ x ∂volume.restrict (Set.Ioi (1 : ℝ)), ‖err x‖ ≤ majorant x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := (Set.mem_Ioi.mp hx).le
    dsimp only [err, majorant]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg _ _ hx1)]
    have h := mul_le_mul (weight_le_pow k b hk hx1) (tail_pointwise hj hj' hx1) (abs_nonneg _)
      (pow_nonneg (by linarith) 8)
    linarith only [h]
  have herr : IntegrableOn err (Set.Ioi 1) := by
    apply hI.mono' _ hbound
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hW : ContinuousOn (weight k b) (Set.Ioi 1) := by
      cases b
      · change ContinuousOn (fun x => weight k false x) _
        simp only [weight, Bool.false_eq_true, if_false, mul_one]
        fun_prop
      · change ContinuousOn (fun x => weight k true x) _
        simp only [weight, if_true]
        exact (continuous_pow _).continuousOn.mul (Real.continuousOn_log.mono
          (by intro x hx; simp; linarith [Set.mem_Ioi.mp hx]))
    have hT : ContinuousOn (truncated j) (Set.Ioi 1) := by
      unfold truncated
      fun_prop
    have hθ : ContinuousOn (theta j) (Set.Ioi 1) :=
      (harmonicTheta_continuousOn (4*j)).mono (Set.Ioi_subset_Ioi (by norm_num))
    exact hW.mul ((Complex.continuous_re.comp_continuousOn hθ).sub hT)
  have hpoly := integrable_truncated j k b
  have hfull : IntegrableOn (fun x => weight k b x * (theta j x).re) (Set.Ioi 1) := by
    refine (herr.add hpoly).congr (Filter.Eventually.of_forall fun x => ?_)
    change err x + weight k b x * truncated j x = _
    unfold err
    ring
  have hdiff : thetaMoment j k b - approxMoment j k b = ∫ x in Set.Ioi (1:ℝ), err x := by
    rw [thetaMoment, ← integral_truncated, ← integral_sub hfull hpoly]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      change weight k b x * (theta j x).re - weight k b x * truncated j x = err x
      unfold err
      ring)
  rw [hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hI hbound).trans ?_
  have hmono : (∫ x in Set.Ioi (1:ℝ), x^8 * Real.exp (-(1*x))) ≤
      ∫ x in Set.Ioi (0:ℝ), x^8 * Real.exp (-(1*x)) := by
    apply setIntegral_mono_set (integrable_monomial one_pos 8)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
      positivity
    · exact Filter.Eventually.of_forall (Set.Ioi_subset_Ioi (by norm_num))
  rw [integral_monomial one_pos] at hmono
  simp only [majorant, damp_eq, mul_left_comm (_ ^ _) (Real.exp 1), integral_const_mul]
  have h := mul_le_mul_of_nonneg_left hmono (Real.exp_nonneg 1)
  have h' := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
    (by positivity : 0 ≤ (Nat.factorial 8 : ℝ) * (1/1 : ℝ)^(8+1))
  norm_num [Nat.factorial] at h h' ⊢
  linarith only [h, h']

end
end OMA.A263979Origin

namespace OMA.A263979Origin

open Finset MeasureTheory Real
open scoped BigOperators Classical

private def piLo : ℚ := 3141592653589793 / 10^15
private def piHi : ℚ := 3141592653589794 / 10^15
private def expLo : ℚ := 432139182 / 10^10
private def expHi : ℚ := 432139184 / 10^10

private lemma piLo_le : (piLo : ℝ) ≤ Real.pi := by
  refine le_trans ?_ Real.pi_gt_d20.le
  norm_num [piLo]

private lemma pi_le_piHi : Real.pi ≤ (piHi : ℝ) := by
  refine le_trans Real.pi_lt_d20.le ?_
  norm_num [piHi]

private lemma exp_quarter_bounds :
    (4559381277/10^10 : ℝ) ≤ Real.exp (-Real.pi/4) ∧
      Real.exp (-Real.pi/4) ≤ (4559381279/10^10 : ℝ) := by
  let l : ℝ := -(piHi : ℝ)/4
  let u : ℝ := -(piLo : ℝ)/4
  have hl := abs_le.mp (Real.exp_bound (x := l) (n := 15) (by norm_num [l, piHi]) (by decide))
  have hu := abs_le.mp (Real.exp_bound (x := u) (n := 15) (by norm_num [u, piLo]) (by decide))
  have hlo : (4559381277/10^10 : ℝ) ≤ Real.exp l := by
    have h := hl.1
    norm_num [l, piHi, Finset.sum_range_succ, Nat.factorial] at h ⊢
    linarith only [h]
  have hhi : Real.exp u ≤ (4559381279/10^10 : ℝ) := by
    have h := hu.2
    norm_num [u, piLo, Finset.sum_range_succ, Nat.factorial] at h ⊢
    linarith only [h]
  exact ⟨hlo.trans (Real.exp_le_exp.mpr (by dsimp only [l]; linarith [pi_le_piHi])),
    (Real.exp_le_exp.mpr (by dsimp only [u]; linarith [piLo_le])).trans hhi⟩

private lemma exp_bounds : (expLo : ℝ) ≤ Real.exp (-Real.pi) ∧
    Real.exp (-Real.pi) ≤ (expHi : ℝ) := by
  have h : Real.exp (-Real.pi/4)^4 = Real.exp (-Real.pi) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [← h]
  exact ⟨(by norm_num [expLo] : (expLo : ℝ) ≤ (4559381277/10^10 : ℝ)^4).trans
      (pow_le_pow_left₀ (by norm_num) exp_quarter_bounds.1 _),
    (pow_le_pow_left₀ (Real.exp_nonneg _) exp_quarter_bounds.2 _).trans (by norm_num [expHi])⟩

/- Integration by parts gives these recurrences with `p = 1/a` and
   `v = ∫₁^∞ exp(-a (x-1)) / x dx`. -/
private def evalMass {K : Type*} [Field K] (p : K) : ℕ → K
  | 0 => p
  | k+1 => p * (1 + (k+1 : K) * evalMass p k)

private def evalLogged {K : Type*} [Field K] (p v : K) : ℕ → K
  | 0 => p * v
  | k+1 => p * ((k+1 : K) * evalLogged p v k + evalMass p k)

private lemma evalMass_eq {a : ℝ} (ha : 0 < a) (k : ℕ) : evalMass (1/a) k = mass a k := by
  induction k with
  | zero => rw [evalMass, mass_zero ha]
  | succ k ih => rw [evalMass, ih, mass_succ ha]; ring

private lemma evalLogged_eq {a : ℝ} (ha : 0 < a) (k : ℕ) :
    evalLogged (1/a) (recip a) k = logged a k := by
  induction k with
  | zero => rw [evalLogged, logged_zero ha]; ring
  | succ k ih => rw [evalLogged, ih, evalMass_eq ha, logged_succ ha]; ring

private lemma evalMass_nonneg {p : ℝ} (hp : 0 ≤ p) (k : ℕ) : 0 ≤ evalMass p k := by
  induction k with
  | zero => exact hp
  | succ k ih => rw [evalMass]; positivity

private lemma mul_le_mul_lower {p q s t : ℝ} (hpq : p ≤ q) (hst : s ≤ t)
    (hp : 0 ≤ p) (ht : 0 ≤ t) : p*s ≤ q*t :=
  (mul_le_mul_of_nonneg_left hst hp).trans (mul_le_mul_of_nonneg_right hpq ht)

private lemma evalMass_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (k : ℕ) :
    evalMass p k ≤ evalMass q k := by
  induction k with
  | zero => exact hpq
  | succ k ih =>
    rw [evalMass, evalMass]
    have hn := evalMass_nonneg (hp.trans hpq) k
    exact mul_le_mul_lower hpq (by gcongr) hp (by positivity)

private lemma evalLogged_nonneg {p v : ℝ} (hp : 0 ≤ p) (hv : 0 ≤ v) (k : ℕ) :
    0 ≤ evalLogged p v k := by
  induction k with
  | zero => exact mul_nonneg hp hv
  | succ k ih =>
    rw [evalLogged]
    have hn := evalMass_nonneg hp k
    positivity

private lemma evalLogged_mono {p q v w : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hvw : v ≤ w) (hw : 0 ≤ w) (k : ℕ) : evalLogged p v k ≤ evalLogged q w k := by
  induction k with
  | zero => exact mul_le_mul_lower hpq hvw hp hw
  | succ k ih =>
    rw [evalLogged, evalLogged]
    have hq := hp.trans hpq
    have hm := evalMass_mono hp hpq k
    have h₁ := evalMass_nonneg hq k
    have h₂ := evalLogged_nonneg hq hw k
    exact mul_le_mul_lower hpq (by gcongr) hp (by positivity)

private lemma cast_laplacePoly (cs : List ℤ) (p : ℚ) :
    ((laplacePoly cs p : ℚ) : ℝ) = laplacePoly cs (p : ℝ) := by
  simp only [laplacePoly, Rat.cast_div, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
    Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]

private lemma cast_evalMass (p : ℚ) (k : ℕ) :
    ((evalMass p k : ℚ) : ℝ) = evalMass (p : ℝ) k := by
  induction k <;> simp [evalMass, *]

private lemma cast_evalLogged (p v : ℚ) (k : ℕ) :
    ((evalLogged p v k : ℚ) : ℝ) = evalLogged (p : ℝ) (v : ℝ) k := by
  induction k <;> simp [evalLogged, cast_evalMass, *]

private def shellEval {K : Type*} [Field K] (p e δ : K) (n k : ℕ) (b : Bool) : K :=
  e^n * (if b then evalLogged p (laplacePoly recipPoly p + δ) k else evalMass p k)

private lemma cast_shellEval (p e δ : ℚ) (n k : ℕ) (b : Bool) :
    ((shellEval p e δ n k b : ℚ) : ℝ) = shellEval (p : ℝ) (e : ℝ) (δ : ℝ) n k b := by
  cases b <;> simp [shellEval, cast_evalMass, cast_evalLogged, cast_laplacePoly]

private def shellLo (n k : ℕ) (b : Bool) : ℚ :=
  shellEval (1/(piHi*n)) expLo 0 n k b
private def shellHi (n k : ℕ) (b : Bool) : ℚ :=
  shellEval (1/(piLo*n)) expHi (1/2000) n k b

private lemma shell_bounds {n : ℕ} (hn : 0 < n) (k : ℕ) (b : Bool) :
    (shellLo n k b : ℝ) ≤ Real.exp (-Real.pi)^n * oneShell (Real.pi*n) k b ∧
      Real.exp (-Real.pi)^n * oneShell (Real.pi*n) k b ≤ (shellHi n k b : ℝ) := by
  let a := Real.pi*(n:ℝ)
  let aL := (piLo : ℝ)*(n:ℝ)
  let aU := (piHi : ℝ)*(n:ℝ)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by positivity
  have hL : 3 ≤ aL := by
    have h : (3:ℝ) ≤ (piLo : ℝ) := by norm_num [piLo]
    exact (by norm_num : (3:ℝ) ≤ 3*1).trans (mul_le_mul h hn1 (by norm_num) (by linarith))
  have hLa : aL ≤ a := mul_le_mul_of_nonneg_right piLo_le hn0.le
  have haU : a ≤ aU := mul_le_mul_of_nonneg_right pi_le_piHi hn0.le
  have haL0 : 0 < aL := by linarith
  have ha0 : 0 < a := haL0.trans_le hLa
  have haU0 : 0 < aU := ha0.trans_le haU
  have hpL : 1/aU ≤ 1/a := one_div_le_one_div_of_le ha0 haU
  have hpU : 1/a ≤ 1/aL := one_div_le_one_div_of_le haL0 hLa
  have hv : 0 ≤ recip a := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    exact mul_nonneg (by positivity) (damp_pos _ _).le
  have hvL : laplacePoly recipPoly (1/aU) ≤ recip a :=
    (recip_bounds ((hL.trans hLa).trans haU)).1.trans (recip_antitone ha0 haU)
  have hvU : recip a ≤ laplacePoly recipPoly (1/aL) + 1/2000 :=
    (recip_antitone haL0 hLa).trans (recip_bounds hL).2
  have heL := pow_le_pow_left₀ (by norm_num [expLo] : 0 ≤ (expLo : ℝ)) exp_bounds.1 n
  have heU := pow_le_pow_left₀ (Real.exp_nonneg _) exp_bounds.2 n
  have hE : 0 ≤ (expLo : ℝ)^n := pow_nonneg (by norm_num [expLo]) _
  have hE' : 0 ≤ (expHi : ℝ)^n := (pow_nonneg (Real.exp_nonneg _) _).trans heU
  rw [shellLo, shellHi, cast_shellEval, cast_shellEval]
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_one,
    Rat.cast_zero, Rat.cast_ofNat, shellEval, add_zero]
  change ((expLo : ℝ)^n * _ ≤ Real.exp (-Real.pi)^n * oneShell a k b) ∧
    (Real.exp (-Real.pi)^n * oneShell a k b ≤ (expHi : ℝ)^n * _)
  cases b
  · simp only [Bool.false_eq_true, if_false, oneShell, ← evalMass_eq ha0]
    have hm := evalMass_nonneg (p := 1/a) (by positivity) k
    exact ⟨mul_le_mul_lower heL (evalMass_mono (by positivity) hpL k) hE hm,
      mul_le_mul heU (evalMass_mono (by positivity) hpU k) hm hE'⟩
  · simp only [if_true, oneShell, ← evalLogged_eq ha0]
    have hm := evalLogged_nonneg (p := 1/a) (by positivity) hv k
    exact ⟨mul_le_mul_lower heL (evalLogged_mono (by positivity) hpL hvL hv k) hE hm,
      mul_le_mul heU (evalLogged_mono (by positivity) hpU hvU (hv.trans hvU) k) hm hE'⟩

private def momentLo (j k : ℕ) (b : Bool) : ℚ :=
  ∑ n ∈ Finset.Icc 1 25,
    let c := latticeCoeff j n
    c * (if 0 ≤ c then shellLo n k b else shellHi n k b)

private def momentHi (j k : ℕ) (b : Bool) : ℚ :=
  ∑ n ∈ Finset.Icc 1 25,
    let c := latticeCoeff j n
    c * (if 0 ≤ c then shellHi n k b else shellLo n k b)

private lemma moment_bounds (j k : ℕ) (b : Bool) :
    (momentLo j k b : ℝ) ≤ approxMoment j k b ∧
      approxMoment j k b ≤ (momentHi j k b : ℝ) := by
  have hi (n : ℕ) (hn : n ∈ Finset.Icc 1 25) := shell_bounds (Finset.mem_Icc.mp hn).1 k b
  simp only [momentLo, momentHi, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
    approxMoment, mul_assoc]
  constructor <;> apply Finset.sum_le_sum <;> intro n hn
  · split_ifs with hc
    · exact mul_le_mul_of_nonneg_left (hi n hn).1 (by exact_mod_cast hc)
    · exact mul_le_mul_of_nonpos_left (hi n hn).2 (by exact_mod_cast (le_of_not_ge hc))
  · split_ifs with hc
    · exact mul_le_mul_of_nonneg_left (hi n hn).2 (by exact_mod_cast hc)
    · exact mul_le_mul_of_nonpos_left (hi n hn).1 (by exact_mod_cast (le_of_not_ge hc))

private def massFloor (m : Fin 3) : ℚ := ![194/1000, 6278/10000, 1828/1000] m
private def slopeCeil (m : Fin 3) : ℚ := ![529/10000, 2648/10000, 1624/1000] m
private noncomputable def target (m : Fin 3) : ℝ :=
  ![273061437/1000000000, 422400946/1000000000, 889031909/1000000000] m

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma rational_checks (m : Fin 3) :
    let j := m.val+1
    massFloor m + 2/1000000 ≤ momentLo j (2*j+1) false + momentLo j (2*j-2) false ∧
      momentHi j (2*j+1) true - momentLo j (2*j-2) true ≤ slopeCeil m - 2/1000000 := by
  fin_cases m <;> decide +kernel

private lemma origin_bounds (m : Fin 3) :
    (massFloor m : ℝ) ≤ originMass (m.val+1) ∧ originSlope (m.val+1) ≤ (slopeCeil m : ℝ) := by
  let j := m.val+1
  have hj : 0 < j := by omega
  have hj' : j ≤ 3 := by omega
  have hp : 2*j+1 ≤ 7 := by omega
  have hm : 2*j-2 ≤ 7 := by omega
  have hr := rational_checks m
  change _ ≤ momentLo j (2*j+1) false + momentLo j (2*j-2) false ∧
    momentHi j (2*j+1) true - momentLo j (2*j-2) true ≤ _ at hr
  have hr₁ := (Rat.cast_le (K := ℝ)).2 hr.1
  have hr₂ := (Rat.cast_le (K := ℝ)).2 hr.2
  push_cast at hr₁ hr₂
  have hd₁ := (moment_bounds j (2*j+1) false).1
  have hd₂ := (moment_bounds j (2*j-2) false).1
  have hn₁ := (moment_bounds j (2*j+1) true).2
  have hn₂ := (moment_bounds j (2*j-2) true).1
  have ha₁ := (abs_le.mp (approxMoment_error hj hj' hp false)).1
  have ha₂ := (abs_le.mp (approxMoment_error hj hj' hm false)).1
  have ha₃ := (abs_le.mp (approxMoment_error hj hj' hp true)).2
  have ha₄ := (abs_le.mp (approxMoment_error hj hj' hm true)).1
  change (massFloor m : ℝ) ≤ originMass j ∧ originSlope j ≤ (slopeCeil m : ℝ)
  unfold originMass originSlope
  exact ⟨by linarith only [hr₁, hd₁, hd₂, ha₁, ha₂],
    by linarith only [hr₂, hn₁, hn₂, ha₃, ha₄]⟩

theorem origin (m : Fin 3) :
    (logDeriv (fun s : ℂ => (Real.pi:ℂ)^(2*(m.val+1))/4 *
      mellin (theta (m.val+1)) (s+(2*(m.val+1):ℕ))) 2).re ≤ target m := by
  rw [origin_formula _ (by omega)]
  have h := origin_bounds m
  have hd : 0 < (massFloor m : ℝ) := by fin_cases m <;> norm_num [massFloor, Matrix.cons_val]
  have ht : 0 ≤ target m := by fin_cases m <;> norm_num [target, Matrix.cons_val]
  have hc : (slopeCeil m : ℝ) ≤ target m * (massFloor m : ℝ) := by
    fin_cases m <;> norm_num [slopeCeil, target, massFloor, Matrix.cons_val]
  exact (div_le_iff₀ (hd.trans_le h.1)).2 (h.2.trans (hc.trans (mul_le_mul_of_nonneg_left h.1 ht)))

end OMA.A263979Origin

theorem OMA.solution : OMA.R_oeis_a263979_R2_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro m
  simpa only [A263979Origin.theta_eq_lattice, A263979Origin.target] using A263979Origin.origin m
