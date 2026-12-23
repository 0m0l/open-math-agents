import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1
import Mathlib

/-! The continuous limit for weighted dyadic windows. -/
-- Credit: @ZJU-LAPUTA
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
def boundary (n : ℕ) : ℕ := 2 ^ (2 ^ n : ℕ)
noncomputable def angularDensity (s : ℝ) : ℝ :=
  log ((3-5*s)/2) / (s*(1-s))
end TwinH2
end
section
open Real MeasureTheory Set Filter
open scoped BigOperators
namespace TwinH2.BoxSum
abbrev Parameters := ℝ × ℝ × ℝ
noncomputable def boxMeasure : Measure Parameters :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))
theorem radial_integral {T : ℝ} (hT : 0 < T) :
    (∫ t in T..(2*T), 1/t) = log 2 := by
  rw [integral_one_div_of_pos hT (by positivity)]
  rw [show 2*T/T = 2 by field_simp [hT.ne']]
theorem angular_slice_integral {a : ℝ} (ha : a ∈ Set.Icc (1/10 : ℝ) (1/5)) :
    (∫ b in (2/5 : ℝ)..((1-a)/2), 1/(a*b*(1-a-b))) =
      log ((3-5*a)/2)/(a*(1-a)) := by
  have ha0 : 0 < a := by linarith [ha.1]
  have ha1 : 0 < 1-a := by linarith [ha.2]
  have hor : (2/5 : ℝ) ≤ (1-a)/2 := by linarith [ha.2]
  have pos (x : ℝ) (hx : x ∈ Set.uIcc (2/5 : ℝ) ((1-a)/2)) :
      0 < x ∧ 0 < 1-a-x := by
    rw [Set.uIcc_of_le hor] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let F := fun x : ℝ => (log x-log (1-a-x))/(a*(1-a))
  have hder (x : ℝ) (hx : x ∈ Set.uIcc (2/5 : ℝ) ((1-a)/2)) :
      HasDerivAt F (1/(a*x*(1-a-x))) x := by
    obtain ⟨hx0,hx1⟩ := pos x hx
    have D := (((hasDerivAt_id x).log hx0.ne').sub
      (((hasDerivAt_const x (1-a)).sub (hasDerivAt_id x)).log hx1.ne')).div_const (a*(1-a))
    have hval : 1/(a*x*(1-a-x)) =
        (1/x-(0-1)/(1-a-x))/(a*(1-a)) := by
      field_simp [hx0.ne',hx1.ne',ha0.ne',ha1.ne']
      <;> ring
    rw [hval]
    exact D
  have hcont : ContinuousOn (fun x : ℝ => 1/(a*x*(1-a-x)))
      (Set.uIcc (2/5 : ℝ) ((1-a)/2)) := by
    intro x hx
    obtain ⟨hx0,hx1⟩ := pos x hx
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  dsimp only [F]
  rw [show 1-a-(1-a)/2 = (1-a)/2 by ring, sub_self, zero_div, zero_sub, ← neg_div,
    neg_sub, ← Real.log_div (by linarith [ha.2] : 1-a-2/5 ≠ 0) (by norm_num)]
  rw [show (1-a-2/5)/(2/5) = (3-5*a)/2 by ring]
theorem polar_main_term {T : ℝ} (hT : 0 < T) (K : ℝ) :
    (∫ t in T..(2*T), ∫ a in (1/10 : ℝ)..(1/5 : ℝ),
      ∫ b in (2/5 : ℝ)..((1-a)/2), ((K/2)/t)*(1/(a*b*(1-a-b)))) =
      ((K/2)*(∫ a in (1/10 : ℝ)..(1/5 : ℝ),
        log ((3-5*a)/2)/(a*(1-a))))*log 2 := by
  let I := ∫ a in (1/10 : ℝ)..(1/5 : ℝ), log ((3-5*a)/2)/(a*(1-a))
  calc
    _ = ∫ t in T..(2*T), ((K/2)*I)*(1/t) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      have hinner : (∫ a in (1/10 : ℝ)..(1/5 : ℝ),
          ∫ b in (2/5 : ℝ)..((1-a)/2), ((K/2)/t)*(1/(a*b*(1-a-b)))) =
          ((K/2)/t)*I := by
        dsimp only [I]
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro a ha
        dsimp only
        rw [Set.uIcc_of_le (by norm_num : (1/10 : ℝ) ≤ 1/5)] at ha
        rw [intervalIntegral.integral_const_mul, angular_slice_integral ha]
      rw [hinner]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul, radial_integral hT]
end TwinH2.BoxSum
end
section
open Real MeasureTheory Set
namespace TwinH2.BoxSum
theorem iterated_exp_chart (F : ℝ → ℝ → ℝ → ℝ) :
    (∫ u in Set.Ioi (1:ℝ), ∫ v in Set.Ioi (1:ℝ), ∫ w in Set.Ioi (1:ℝ), F u v w) =
    ∫ a in Set.Ioi (0:ℝ), ∫ b in Set.Ioi (0:ℝ), ∫ c in Set.Ioi (0:ℝ),
      exp (a+b+c) * F (exp a) (exp b) (exp c) := by
  have h (f : ℝ → ℝ) : (∫ u in Set.Ioi (1:ℝ), f u) =
      ∫ a in Set.Ioi (0:ℝ), exp a * f (exp a) := by
    simpa only [Real.exp_zero, smul_eq_mul] using (integral_comp_exp_Ioi f 0).symm
  simp_rw [h, ← MeasureTheory.integral_const_mul, Real.exp_add, mul_assoc]
end TwinH2.BoxSum
end
section
open Real MeasureTheory
namespace TwinH2.BoxSum
noncomputable def radialShear : Parameters ≃ᵐ Parameters where
  toFun v := (v.2.2+(v.1+v.2.1),v.1,v.2.1)
  invFun v := (v.2.1,v.2.2,v.1-(v.2.1+v.2.2))
  left_inv := by rintro ⟨x,y,z⟩; dsimp; simp
  right_inv := by rintro ⟨s,x,y⟩; dsimp; simp
  measurable_toFun := by
    change Measurable (fun v : Parameters => (v.2.2+(v.1+v.2.1),v.1,v.2.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun v : Parameters => (v.2.1,v.2.2,v.1-(v.2.1+v.2.2)))
    fun_prop
theorem radialShear_measurePreserving : MeasurePreserving radialShear boxMeasure boxMeasure := by
  let μ := (volume : Measure ℝ)
  let pairMeasure := μ.prod μ
  let h₀ := measurePreserving_prodAssoc μ μ μ
  have h₁ : MeasurePreserving
      (fun v : (ℝ × ℝ) × ℝ => (v.1,v.2+(v.1.1+v.1.2))) (pairMeasure.prod μ) (pairMeasure.prod μ) := by
    apply (MeasurePreserving.id pairMeasure).skew_product (g := fun (x : ℝ × ℝ) y => y+(x.1+x.2))
    · change Measurable (fun v : (ℝ × ℝ) × ℝ => v.2+(v.1.1+v.1.2))
      fun_prop
    · exact Filter.Eventually.of_forall (fun x => (measurePreserving_add_right μ (x.1+x.2)).map_eq)
  have h₂ : MeasurePreserving Prod.swap (pairMeasure.prod μ) (μ.prod pairMeasure) := Measure.measurePreserving_swap
  exact h₂.comp (h₁.comp (h₀.symm MeasurableEquiv.prodAssoc))
theorem integral_radial_shear (F : Parameters → ℝ) :
    (∫ v, F v ∂boxMeasure) =
      ∫ w, F (w.2.1,w.2.2,w.1-(w.2.1+w.2.2)) ∂boxMeasure := by
  have h := radialShear_measurePreserving.symm radialShear
  exact (h.integral_comp' F).symm
end TwinH2.BoxSum
end
section
open Real Set Filter MeasureTheory
open scoped Topology
open scoped Classical
namespace TwinH2.BoxSum
theorem boxIntegral_eq_iterated (F : Parameters → ℝ) (hF : Integrable F boxMeasure) :
    (∫ p, F p ∂boxMeasure) = ∫ s, ∫ a, ∫ b, F (s,a,b) := by
  change Integrable F ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) at hF
  change (∫ p, F p ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))) = _
  rw [integral_prod F hF]
  apply integral_congr_ae
  filter_upwards [hF.prod_right_ae] with s hs
  exact integral_prod (fun q : ℝ × ℝ => F (s,q)) hs
theorem localize_octant (c : ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ s a b, ¬ (c < s ∧ c < a ∧ c < b) → F s a b = 0) :
    (∫ s, ∫ a, ∫ b, F s a b) = ∫ s in Ioi c, ∫ a in Ioi c, ∫ b in Ioi c, F s a b := by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : c < s
  · rw [Set.indicator_of_mem (show s ∈ Ioi c from hs),← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with a
    by_cases ha : c < a
    · rw [Set.indicator_of_mem (show a ∈ Ioi c from ha),← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with b
      by_cases hb : c < b
      · rw [Set.indicator_of_mem (show b ∈ Ioi c from hb)]
      · rw [Set.indicator_of_notMem (show b ∉ Ioi c from hb),hF _ _ _ (by simp [hb])]
    · rw [Set.indicator_of_notMem (show a ∉ Ioi c from ha)]
      simp only [hF s a _ (by simp [ha]),integral_zero]
  · rw [Set.indicator_of_notMem (show s ∉ Ioi c from hs)]
    simp only [hF s _ _ (by simp [hs]),integral_zero]
noncomputable def logPullback (F : Parameters → ℝ) (v : Parameters) : ℝ :=
  exp (v.1+v.2.1+v.2.2)*F (exp v.1,exp v.2.1,exp v.2.2)
theorem integral_exp_pullback (F : Parameters → ℝ)
    (hF : Integrable F boxMeasure) (hG : Integrable (logPullback F) boxMeasure)
    (hsup : ∀ u : Parameters, ¬(1 < u.1 ∧ 1 < u.2.1 ∧ 1 < u.2.2) → F u = 0) :
    (∫ u, F u ∂boxMeasure) = ∫ v, logPullback F v ∂boxMeasure := by
  have hlog (s a b : ℝ) (h : ¬(0<s ∧ 0<a ∧ 0<b)) : logPullback F (s,a,b) = 0 := by
    have hs : ¬(1 < exp s ∧ 1 < exp a ∧ 1 < exp b) := by
      simpa only [← Real.exp_zero, Real.exp_lt_exp] using h
    simp only [logPullback, hsup (exp s,exp a,exp b) hs,mul_zero]
  rw [boxIntegral_eq_iterated F hF,boxIntegral_eq_iterated (logPullback F) hG,
    localize_octant 1 (fun s a b => F (s,a,b)) (fun s a b h => hsup (s,a,b) h),
    localize_octant 0 (fun s a b => logPullback F (s,a,b)) hlog]
  exact iterated_exp_chart (fun s a b => F (s,a,b))
theorem real_integral_dilation {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) :
    (∫ x, f x) = ∫ y, |c| * f (c*y) := by
  rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,abs_inv,
    ← mul_assoc,mul_inv_cancel₀ (abs_ne_zero.mpr hc),one_mul]
theorem real_integral_two_dilations {t : ℝ} (ht : t ≠ 0) (F : ℝ → ℝ → ℝ) :
    (∫ x, ∫ y, F x y) = ∫ a, ∫ b, t^2 * F (t*a) (t*b) := by
  rw [real_integral_dilation ht (fun x => ∫ y, F x y)]
  apply integral_congr_ae
  filter_upwards with a
  rw [real_integral_dilation ht (F (t*a)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with b
  rw [← mul_assoc,←sq,sq_abs]
theorem integral_log_polar (T : ℝ) (hT : 0 < T) (H : Parameters → ℝ)
    (hH : Integrable H boxMeasure) :
    (∫ v, H v ∂boxMeasure) =
      ∫ s, ∫ a, ∫ b, T^3*s^2*H (T*s*a,T*s*b,T*s*(1-a-b)) := by
  let J (v : Parameters) := H (v.2.1,v.2.2,v.1-(v.2.1+v.2.2))
  have hJ : Integrable J boxMeasure :=
    ((radialShear_measurePreserving.symm radialShear).integrable_comp_emb
      radialShear.symm.measurableEmbedding).2 hH
  calc
    _ = ∫ w, J w ∂boxMeasure := integral_radial_shear H
    _ = ∫ t, ∫ x, ∫ y, H (x,y,t-(x+y)) := boxIntegral_eq_iterated J hJ
    _ = ∫ t, ∫ a, ∫ b, t^2*H (t*a,t*b,t*(1-a-b)) := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (0:ℝ)] with t ht
      rw [real_integral_two_dilations ht (fun x y => H (x,y,t-(x+y)))]
      apply integral_congr_ae
      filter_upwards with a
      apply integral_congr_ae
      filter_upwards with b
      rw [show t-(t*a+t*b) = t*(1-a-b) by ring]
    _ = _ := by
      rw [real_integral_dilation hT.ne' (fun t => ∫ a, ∫ b, t^2*H (t*a,t*b,t*(1-a-b)))]
      apply integral_congr_ae
      filter_upwards with s
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with a
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with b
      rw [abs_of_pos hT,← mul_assoc]
      congr 1
      ring
end TwinH2.BoxSum
end
section
open Finset Real MeasureTheory Set Filter
open scoped BigOperators
open scoped Classical
namespace TwinH2.BoxSum
noncomputable def halfWeight (p : ℕ) : ℝ := log (p : ℝ)/(p : ℝ) * (1/2)
noncomputable def boxDensity (u : Parameters) : ℝ :=
  (u.1^2)⁻¹ * ((u.2.1^2)⁻¹ * (u.2.2^2)⁻¹)
noncomputable def boxScale (u : Parameters) : ℝ := u.1*u.2.1*u.2.2
def InShellWindow (E X : ℕ) (u : Parameters) : Prop :=
  1 ≤ u.1 ∧ 1 ≤ u.2.1 ∧ 1 ≤ u.2.2 ∧
  (E : ℝ) < 8*boxScale u ∧ boxScale u ≤ (X : ℝ)+2 ∧
  boxScale u/2 < (2*u.1)^10 ∧ (boxScale u/2)^2 < (2*u.2.1)^5 ∧ u.2.1 ≤ 2*u.2.2
noncomputable def weightCap (E : ℕ) (u : Parameters) : ℝ :=
  max 0 ((1+2/(E : ℝ)) * log (8*boxScale u) / 2)
noncomputable def windowMajorant (E X : ℕ) (M : Parameters → ℝ) (u : Parameters) : ℝ :=
  if InShellWindow E X u then (weightCap E u * boxDensity u) * M u else 0
end TwinH2.BoxSum
end
section
open Finset Real MeasureTheory Set Filter
open scoped BigOperators Topology
open scoped Classical
namespace TwinH2.BoxSum
theorem window_log_bounds {E X : ℕ} {u : Parameters} (hw : InShellWindow E X u) :
    let T := log (boxScale u)
    T = log u.1 + log u.2.1 + log u.2.2 ∧
    T/10-(11/10)*log 2 < log u.1 ∧
    2*T/5-(7/5)*log 2 < log u.2.1 ∧
    log u.2.1 ≤ log u.2.2 + log 2 := by
  obtain ⟨hu1,hu2,hu3,_,_,ha,hb,hbc⟩ := hw
  have ha0 : 0 < u.1 := by linarith
  have hb0 : 0 < u.2.1 := by linarith
  have hc0 : 0 < u.2.2 := by linarith
  have hY : 0 < boxScale u := by unfold boxScale; positivity
  have hA := Real.log_lt_log (by positivity : 0 < boxScale u/2) ha
  have hB := Real.log_lt_log (by positivity : 0 < (boxScale u/2)^2) hb
  have hC := Real.log_le_log hb0 hbc
  rw [Real.log_div hY.ne' (by norm_num), Real.log_pow, Real.log_mul (by norm_num) ha0.ne'] at hA
  rw [Real.log_pow, Real.log_pow, Real.log_div hY.ne' (by norm_num),
    Real.log_mul (by norm_num) hb0.ne'] at hB
  rw [Real.log_mul (by norm_num) hc0.ne'] at hC
  norm_num at hA hB
  dsimp only
  refine ⟨?_,by linarith,by linarith,by linarith⟩
  unfold boxScale
  rw [Real.log_mul (mul_pos ha0 hb0).ne' hc0.ne', Real.log_mul ha0.ne' hb0.ne']
theorem window_balanced {E X : ℕ} {u : Parameters} (hw : InShellWindow E X u)
    (hlarge : 40*log 2 ≤ log (boxScale u)) :
    (1/20 : ℝ) ≤ log u.1 / log (boxScale u) ∧
    (1/20 : ℝ) ≤ log u.2.1 / log (boxScale u) ∧
    (1/20 : ℝ) ≤ log u.2.2 / log (boxScale u) ∧
    log u.1 / log (boxScale u) + log u.2.1 / log (boxScale u) +
      log u.2.2 / log (boxScale u) = 1 := by
  have hk : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hT : 0 < log (boxScale u) := by linarith
  obtain ⟨hs,ha,hb,hc⟩ := window_log_bounds hw
  refine ⟨(le_div_iff₀ hT).2 (by linarith),
    (le_div_iff₀ hT).2 (by linarith),(le_div_iff₀ hT).2 (by linarith),?_⟩
  rw [← add_div, ← add_div, ← hs, div_self hT.ne']
noncomputable def sieveMajorant (K R : ℝ) (u : Parameters) : ℝ :=
  let Y := boxScale u
  K*Y/(log Y*log u.1*log u.2.1*log u.2.2) + R*Y/(log Y)^6
private theorem le_boundary (n : ℕ) : n ≤ boundary n := by
  have h (m : ℕ) : m ≤ 2^m := by
    induction m with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      have hpos : 0 < 2^k := by positivity
      omega
  exact (h n).trans (h (2^n))
theorem boundary_succ_square (n : ℕ) : boundary (n+1) = (boundary n)^2 := by
  unfold boundary
  rw [show (2:ℕ)^(n+1) = 2^n*2 by rw [pow_succ], pow_mul]
theorem log_boundary_tendsto : Tendsto (fun n : ℕ => log (boundary n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n => le_boundary n) tendsto_id))
noncomputable def normalizedIntegrand (E T s a b g K R : ℝ) : ℝ :=
  (1+2/E)/2 * (1+3*log 2/(T*s)) * (K/(s*a*b*g)+R/(T^2*s^3))
theorem density_times_jacobian {E T s a b g Y : ℝ} (K R : ℝ)
    (hT : T ≠ 0) (hs : s ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0) (hY : Y ≠ 0) :
    ((1+2/E)*(T*s+3*log 2)/2) * (Y^2)⁻¹ *
      (K*Y/(T*s*(T*s*a)*(T*s*b)*(T*s*g))+R*Y/(T*s)^6) * (T^3*s^2*Y) =
      normalizedIntegrand E T s a b g K R := by
  unfold normalizedIntegrand
  by_cases hE : E = 0
  · subst E
    simp only [div_zero, add_zero]
    field_simp [hT,hs,ha,hb,hg,hY]
  · field_simp [hE,hT,hs,ha,hb,hg,hY]
theorem normalizedIntegrand_bound {E T s a b g K R : ℝ}
    (hE : 2 ≤ E) (hT : 1 ≤ T) (hs : 1/2 ≤ s)
    (ha : 1/20 ≤ a) (hb : 1/20 ≤ b) (hg : 1/20 ≤ g) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    |normalizedIntegrand E T s a b g K R| ≤ (1+6*log 2)*(16000*K+8*R) := by
  have hEp : 0 < E := by linarith
  have hTp : 0 < T := by linarith
  have hsp : 0 < s := by linarith
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have hgp : 0 < g := by linarith
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have hD : (1/16000:ℝ) ≤ s*a*b*g := by
    calc
      (1/16000:ℝ) = (1/2)*(1/20)*(1/20)*(1/20) := by norm_num
      _ ≤ s*a*b*g := by gcongr
  have hP : (1/8:ℝ) ≤ T^2*s^3 := by
    calc
      (1/8:ℝ) = 1^2*(1/2)^3 := by norm_num
      _ ≤ T^2*s^3 := by gcongr
  have hTS : (1/2:ℝ) ≤ T*s := by
    calc
      (1/2:ℝ) = 1*(1/2) := by ring
      _ ≤ T*s := by gcongr
  have hA : (1+2/E)/2 ≤ 1 := by
    have hd := (div_le_one hEp).2 hE
    linarith
  have hB : 1+3*log 2/(T*s) ≤ 1+6*log 2 := by
    have ht := div_le_div_of_nonneg_left (by positivity : 0 ≤ 3*log 2) (by norm_num : (0:ℝ)<1/2) hTS
    linarith
  have hC : K/(s*a*b*g)+R/(T^2*s^3) ≤ 16000*K+8*R := by
    have h1 := div_le_div_of_nonneg_left hK (by norm_num : (0:ℝ)<1/16000) hD
    have h2 := div_le_div_of_nonneg_left hR (by norm_num : (0:ℝ)<1/8) hP
    linarith
  unfold normalizedIntegrand
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ 1*(1+6*log 2)*(16000*K+8*R) := by gcongr
    _ = _ := by ring
def WindowQuadrature : Prop :=
  ∀ K R : ℝ, 0 ≤ K → 0 ≤ R →
    let M := sieveMajorant K R
    (∀ᶠ n : ℕ in atTop, Integrable (windowMajorant (boundary n) (boundary (n+1)) M) boxMeasure) ∧
    Tendsto (fun n : ℕ =>
      ∫ u, windowMajorant (boundary n) (boundary (n+1)) M u ∂boxMeasure)
      atTop (𝓝 ((K/2)*(∫ s in (1/10 : ℝ)..(1/5 : ℝ), angularDensity s)*log 2))
end TwinH2.BoxSum
end
section
open MeasureTheory Real Set Filter
open scoped Topology
namespace TwinH2.BoxSum
noncomputable def logChart (t a b : ℝ) : Parameters :=
  (exp (t*a), exp (t*b), exp (t*(1-a-b)))
theorem boxScale_logChart (t a b : ℝ) : boxScale (logChart t a b) = exp t := by
  unfold boxScale logChart
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring
def LogWindow (E X : ℕ) (t a b : ℝ) : Prop :=
  0 ≤ t*a ∧ 0 ≤ t*b ∧ 0 ≤ t*(1-a-b) ∧
  log (E:ℝ) < 3*log 2+t ∧ t ≤ log ((X:ℝ)+2) ∧
  t-log 2 < 10*(log 2+t*a) ∧
  2*(t-log 2) < 5*(log 2+t*b) ∧ t*b ≤ log 2+t*(1-a-b)
theorem window_logChart_iff {E X : ℕ} (hE : 0 < E) (t a b : ℝ) :
    InShellWindow E X (logChart t a b) ↔ LogWindow E X t a b := by
  have he : 0 < (E:ℝ) := by exact_mod_cast hE
  have hx : 0 < (X:ℝ)+2 := by positivity
  have h8 : log (8:ℝ) = 3*log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  have hr : ((E:ℝ) < 8*exp t) ↔ log (E:ℝ) < 3*log 2+t := by
    rw [← Real.log_lt_log_iff he (by positivity : 0 < 8*exp t),
      Real.log_mul (by norm_num) (Real.exp_pos t).ne', h8, Real.log_exp]
  have hx' : exp t ≤ (X:ℝ)+2 ↔ t ≤ log ((X:ℝ)+2) := by
    rw [← Real.log_le_log_iff (Real.exp_pos t) hx,Real.log_exp]
  have h₁ : exp t/2 < (2*exp (t*a))^10 ↔ t-log 2 < 10*(log 2+t*a) := by
    rw [← Real.log_lt_log_iff (by positivity : 0 < exp t/2)
      (by positivity : 0 < (2*exp (t*a))^10), Real.log_div (Real.exp_pos t).ne' (by norm_num),
      Real.log_pow, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    norm_num
  have h₂ : (exp t/2)^2 < (2*exp (t*b))^5 ↔
      2*(t-log 2) < 5*(log 2+t*b) := by
    rw [← Real.log_lt_log_iff (by positivity : 0 < (exp t/2)^2)
      (by positivity : 0 < (2*exp (t*b))^5), Real.log_pow, Real.log_pow,
      Real.log_div (Real.exp_pos t).ne' (by norm_num),
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    norm_num
  have h₃ : exp (t*b) ≤ 2*exp (t*(1-a-b)) ↔ t*b ≤ log 2+t*(1-a-b) := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity : 0 < 2*exp (t*(1-a-b))),
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  have hon (z : ℝ) : 1 ≤ exp z ↔ 0 ≤ z := by
    simpa only [Real.exp_zero] using (Real.exp_le_exp (x := 0) (y := z))
  unfold InShellWindow LogWindow
  rw [boxScale_logChart]
  change (1 ≤ exp (t*a) ∧ 1 ≤ exp (t*b) ∧ 1 ≤ exp (t*(1-a-b)) ∧
      (E:ℝ) < 8*exp t ∧ exp t ≤ (X:ℝ)+2 ∧ exp t/2 < (2*exp (t*a))^10 ∧
      (exp t/2)^2 < (2*exp (t*b))^5 ∧ exp (t*b) ≤ 2*exp (t*(1-a-b))) ↔ _
  rw [hon,hon,hon,hr,hx',h₁,h₂,h₃]
theorem normalizedIntegrand_tendsto {E T : ℕ → ℝ}
    (hE : Tendsto E atTop atTop) (hT : Tendsto T atTop atTop)
    {s : ℝ} (hs : 0 < s) (a b g K R : ℝ) :
    Tendsto (fun n => normalizedIntegrand (E n) (T n) s a b g K R)
      atTop (𝓝 ((1/2:ℝ)*(K/(s*a*b*g)))) := by
  have h₁ : Tendsto (fun n => (2:ℝ)/E n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hE
  have h₂ : Tendsto (fun n => 3*log (2:ℝ)/(T n*s)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hT.atTop_mul_const hs)
  have h₃ : Tendsto (fun n => R/((T n)^2*s^3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hT).atTop_mul_const
      (pow_pos hs 3))
  simpa [normalizedIntegrand] using
    (((tendsto_const_nhds (x := (1:ℝ))).add h₁).div_const 2 |>.mul
      ((tendsto_const_nhds (x := (1:ℝ))).add h₂) |>.mul
      ((tendsto_const_nhds (x := K/(s*a*b*g))).add h₃))
end TwinH2.BoxSum
end
section
open Real Set Filter MeasureTheory
open scoped Topology
namespace TwinH2.BoxSum
def LimitWindow (s a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ 1-a-b ∧ 1 < s ∧ s < 2 ∧
    1/10 < a ∧ 2/5 < b ∧ b < 1-a-b
theorem eventual_sign {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (c : ℝ)
    {v : ℝ} (hv : v ≠ 0) :
    ∀ᶠ n : ℕ in atTop, (c < T n*v ↔ 0 < v) ∧ (c ≤ T n*v ↔ 0 < v) := by
  rcases lt_or_gt_of_ne hv with h | h
  · filter_upwards [(hT.atTop_mul_const_of_neg h).eventually_lt_atBot c] with n hn
    simp [h.not_gt, hn.not_ge, hn.le.not_gt]
  · filter_upwards [(hT.atTop_mul_const h).eventually_gt_atTop c] with n hn
    simp [h,hn,hn.le]
theorem next_log_bounds {n : ℕ} (he : 2 ≤ (boundary n : ℝ)) :
    2*log (boundary n : ℝ) ≤ log ((boundary (n+1) : ℝ)+2) ∧
    log ((boundary (n+1) : ℝ)+2) ≤ 2*log (boundary n : ℝ)+log 2 := by
  have h : 0 < (boundary n : ℝ) := by linarith
  rw [boundary_succ_square, Nat.cast_pow]
  have hlo := Real.log_le_log (sq_pos_of_pos h)
    (show (boundary n : ℝ)^2 ≤ (boundary n : ℝ)^2+2 by linarith)
  have hhi := Real.log_le_log (by positivity : 0 < (boundary n : ℝ)^2+2)
    (show (boundary n : ℝ)^2+2 ≤ 2*(boundary n : ℝ)^2 by nlinarith)
  rw [Real.log_pow] at hlo
  rw [Real.log_mul (by norm_num) (sq_pos_of_pos h).ne',Real.log_pow] at hhi
  norm_num at hlo hhi
  exact ⟨hlo,by linarith⟩
theorem window_chart_eventually {s a b : ℝ} (hs : 0 < s)
    (hs₁ : s ≠ 1) (hs₂ : s ≠ 2) (ha : a ≠ 1/10) (hb : b ≠ 2/5) (hc : b ≠ 1-a-b) :
    ∀ᶠ n : ℕ in atTop,
      InShellWindow (boundary n) (boundary (n+1)) (logChart (log (boundary n : ℝ)*s) a b)
      ↔ LimitWindow s a b := by
  let T (n : ℕ) := log (boundary n : ℝ)
  let L := log (2:ℝ)
  have hT : Tendsto T atTop atTop := log_boundary_tendsto
  have hL : 0 < L := Real.log_pos (by norm_num)
  have h₁ : s-1 ≠ 0 := sub_ne_zero.mpr hs₁
  have h₂ : s-2 ≠ 0 := sub_ne_zero.mpr hs₂
  have h₃ : s*(10*a-1) ≠ 0 := mul_ne_zero hs.ne' (by intro hz; apply ha; linarith)
  have h₄ : s*(5*b-2) ≠ 0 := mul_ne_zero hs.ne' (by intro hz; apply hb; linarith)
  have h₅ : s*((1-a-b)-b) ≠ 0 := mul_ne_zero hs.ne' (sub_ne_zero.mpr hc.symm)
  filter_upwards [hT.eventually_ge_atTop L, eventual_sign hT (-3*L) h₁,
    eventual_sign hT L h₂,eventual_sign hT (-11*L) h₃,
    eventual_sign hT (-7*L) h₄,eventual_sign hT (-L) h₅] with n ht j₁ j₂ j₃ j₄ j₅
  have ht' : 0 < T n := hL.trans_le ht
  have hE : 0 < boundary n := by unfold boundary; positivity
  have he : 2 ≤ (boundary n : ℝ) :=
    (Real.log_le_log_iff (by norm_num) (by exact_mod_cast hE)).mp ht
  obtain ⟨hlow,hhigh⟩ := next_log_bounds he
  change 2*T n ≤ _ at hlow
  change _ ≤ 2*T n+L at hhigh
  have r₁ : T n < 3*L+T n*s ↔ 1 < s := by
    calc
      _ ↔ -3*L < T n*(s-1) := by constructor <;> intro hh <;> nlinarith
      _ ↔ 0 < s-1 := j₁.1
      _ ↔ _ := sub_pos
  have r₂ : T n*s ≤ log ((boundary (n+1) : ℝ)+2) ↔ s < 2 := by
    by_cases h : s < 2
    · have hh : T n*s ≤ log ((boundary (n+1) : ℝ)+2) := by nlinarith [mul_pos ht' (sub_pos.mpr h)]
      simp [h,hh]
    · have hg : 0 < s-2 := by rcases lt_or_gt_of_ne hs₂ with h'|h' <;> linarith
      have hh := j₂.1.mpr hg
      have hbad : ¬ T n*s ≤ log ((boundary (n+1) : ℝ)+2) := by nlinarith
      simp [h,hbad]
  have r₃ : T n*s-L < 10*(L+T n*s*a) ↔ 1/10 < a := by
    calc
      _ ↔ -11*L < T n*(s*(10*a-1)) := by constructor <;> intro hh <;> nlinarith
      _ ↔ 0 < s*(10*a-1) := j₃.1
      _ ↔ _ := by rw [mul_pos_iff_of_pos_left hs]; constructor <;> intro hh <;> linarith
  have r₄ : 2*(T n*s-L) < 5*(L+T n*s*b) ↔ 2/5 < b := by
    calc
      _ ↔ -7*L < T n*(s*(5*b-2)) := by constructor <;> intro hh <;> nlinarith
      _ ↔ 0 < s*(5*b-2) := j₄.1
      _ ↔ _ := by rw [mul_pos_iff_of_pos_left hs]; constructor <;> intro hh <;> linarith
  have r₅ : T n*s*b ≤ L+T n*s*(1-a-b) ↔ b < 1-a-b := by
    calc
      _ ↔ -L ≤ T n*(s*((1-a-b)-b)) := by constructor <;> intro hh <;> nlinarith
      _ ↔ 0 < s*((1-a-b)-b) := j₅.2
      _ ↔ _ := by rw [mul_pos_iff_of_pos_left hs, sub_pos]
  rw [window_logChart_iff hE]
  change (0 ≤ (T n*s)*a ∧ 0 ≤ (T n*s)*b ∧ 0 ≤ (T n*s)*(1-a-b) ∧
    T n < 3*L+T n*s ∧ T n*s ≤ log ((boundary (n+1) : ℝ)+2) ∧
    T n*s-L < 10*(L+T n*s*a) ∧ 2*(T n*s-L) < 5*(L+T n*s*b) ∧
    T n*s*b ≤ L+T n*s*(1-a-b)) ↔ LimitWindow s a b
  simp only [LimitWindow,mul_nonneg_iff_of_pos_left (mul_pos ht' hs),r₁,r₂,r₃,r₄,r₅]
end TwinH2.BoxSum
end
section
open Real MeasureTheory Set Filter
open scoped Topology
open scoped Classical
namespace TwinH2.BoxSum
theorem measurable_shellWindow (E X : ℕ) : MeasurableSet {u : Parameters | InShellWindow E X u} := by
  have leSet (f g : Parameters → ℝ) (hf : Continuous f) (hg : Continuous g) :
      MeasurableSet {u | f u ≤ g u} := (isClosed_le hf hg).measurableSet
  have ltSet (f g : Parameters → ℝ) (hf : Continuous f) (hg : Continuous g) :
      MeasurableSet {u | f u < g u} := (isOpen_lt hf hg).measurableSet
  have hY : Continuous boxScale := by unfold boxScale; fun_prop
  exact (leSet (fun _ => 1) (fun u => u.1) continuous_const (by fun_prop)).inter
    ((leSet (fun _ => 1) (fun u => u.2.1) continuous_const (by fun_prop)).inter
    ((leSet (fun _ => 1) (fun u => u.2.2) continuous_const (by fun_prop)).inter
    ((ltSet (fun _ => (E:ℝ)) (fun u => 8*boxScale u) continuous_const (by fun_prop)).inter
    ((leSet boxScale (fun _ => (X:ℝ)+2) hY continuous_const).inter
    ((ltSet (fun u => boxScale u/2) (fun u => (2*u.1)^10) (by fun_prop) (by fun_prop)).inter
    ((ltSet (fun u => (boxScale u/2)^2) (fun u => (2*u.2.1)^5) (by fun_prop) (by fun_prop)).inter
      (leSet (fun u => u.2.1) (fun u => 2*u.2.2) (by fun_prop) (by fun_prop))))))))
theorem window_integrable_of_large_scale {E X : ℕ} (K R : ℝ)
    (hlarge : ∀ u : Parameters, InShellWindow E X u → 40*log 2 ≤ log (boxScale u)) :
    Integrable (windowMajorant E X (sieveMajorant K R)) boxMeasure := by
  let J := Set.Icc (2:ℝ) ((X:ℝ)+2)
  let C : Set Parameters := J ×ˢ (J ×ˢ J)
  let f (u : Parameters) := weightCap E u * boxDensity u * sieveMajorant K R u
  have hsub : {u : Parameters | InShellWindow E X u} ⊆ C := by
    intro u hw
    have hwin : InShellWindow E X u := hw
    obtain ⟨ha,hb,hc,_,hY,_,_,_⟩ := hw
    have hlog2 : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
    have hT := hlarge u hwin
    have htpos : 0 < log (boxScale u) := by linarith
    obtain ⟨ha',hb',hc',_⟩ := window_balanced hwin hT
    have lower (v : ℝ) (hv : 1 ≤ v) (h : (1/20:ℝ) ≤ log v/log (boxScale u)) :
        2 ≤ v := by
      apply (Real.log_le_log_iff (by norm_num : (0:ℝ)<2) (by linarith : 0<v)).mp
      linarith [(le_div_iff₀ htpos).1 h]
    have h1 : u.1 ≤ boxScale u := by
      calc u.1 = u.1*1*1 := by ring
           _ ≤ u.1*u.2.1*u.2.2 := by gcongr
    have h2 : u.2.1 ≤ boxScale u := by
      calc u.2.1 = 1*u.2.1*1 := by ring
           _ ≤ u.1*u.2.1*u.2.2 := by gcongr
    have h3 : u.2.2 ≤ boxScale u := by
      calc u.2.2 = 1*1*u.2.2 := by ring
           _ ≤ u.1*u.2.1*u.2.2 := by gcongr
    exact ⟨⟨lower _ ha ha',h1.trans hY⟩,⟨lower _ hb hb',h2.trans hY⟩,lower _ hc hc',h3.trans hY⟩
  have hcont : ContinuousOn f C := by
    intro u hu
    obtain ⟨⟨ha,_⟩,⟨hb,_⟩,⟨hc,_⟩⟩ := hu
    have ha' : (2:ℝ) ≤ u.1 := ha
    have hb' : (2:ℝ) ≤ u.2.1 := hb
    have hc' : (2:ℝ) ≤ u.2.2 := hc
    have ha0 : 0 < u.1 := by linarith
    have hb0 : 0 < u.2.1 := by linarith
    have hc0 : 0 < u.2.2 := by linarith
    have hprod : 8 ≤ u.1*u.2.1*u.2.2 := by
      calc (8:ℝ) = 2*2*2 := by norm_num
           _ ≤ u.1*u.2.1*u.2.2 := by gcongr
    have hla : 0 < log u.1 := Real.log_pos (by linarith)
    have hlb : 0 < log u.2.1 := Real.log_pos (by linarith)
    have hlc : 0 < log u.2.2 := Real.log_pos (by linarith)
    have hlY : 0 < log (u.1*u.2.1*u.2.2) := Real.log_pos (by linarith)
    apply ContinuousAt.continuousWithinAt
    unfold f weightCap boxDensity sieveMajorant boxScale
    fun_prop (disch := positivity)
  have hcomp : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hi : IntegrableOn f C boxMeasure := by
    change IntegrableOn f C ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    exact hcont.integrableOn_compact hcomp
  change Integrable (Set.indicator {u : Parameters | InShellWindow E X u} f) boxMeasure
  exact (integrable_indicator_iff (measurable_shellWindow E X)).2 (hi.mono_set hsub)
theorem eventually_integrable_window (K R : ℝ) :
    ∀ᶠ n : ℕ in atTop, Integrable
      (windowMajorant (boundary n) (boundary (n+1)) (sieveMajorant K R)) boxMeasure := by
  filter_upwards [log_boundary_tendsto.eventually_ge_atTop (43*log 2)] with n hn
  apply window_integrable_of_large_scale
  intro u hw
  have hE : 0 < (boundary n : ℝ) := by unfold boundary; positivity
  obtain ⟨ha,hb,hc,hEY,_⟩ := hw
  have hY : 0 < boxScale u := by
    unfold boxScale
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hlog := Real.log_le_log hE hEY.le
  have h8 : log (8:ℝ) = 3*log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  rw [Real.log_mul (by norm_num) hY.ne',h8] at hlog
  linarith
end TwinH2.BoxSum
end
section
open Real Set Filter MeasureTheory
open scoped Topology
open scoped Classical
namespace TwinH2.BoxSum
def normalizedSupport : Set Parameters :=
  Icc (1/2:ℝ) 3 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
def normalizedWindow (n : ℕ) : Set Parameters :=
  {p | InShellWindow (boundary n) (boundary (n+1))
    (logChart (log (boundary n : ℝ)*p.1) p.2.1 p.2.2)}
theorem measurableSet_normalizedWindow (n : ℕ) : MeasurableSet (normalizedWindow n) := by
  have h : Continuous (fun p : Parameters =>
    logChart (log (boundary n : ℝ)*p.1) p.2.1 p.2.2) := by unfold logChart; fun_prop
  exact h.measurable (measurable_shellWindow (boundary n) (boundary (n+1)))
theorem eventually_normalized_support :
    ∀ᶠ n : ℕ in atTop, ∀ p : Parameters, p ∈ normalizedWindow n →
      p ∈ normalizedSupport ∧ 1/20 ≤ p.2.1 ∧ 1/20 ≤ p.2.2 ∧ 1/20 ≤ 1-p.2.1-p.2.2 := by
  let L := log (2:ℝ)
  have hL : 0 < L := Real.log_pos (by norm_num)
  filter_upwards [log_boundary_tendsto.eventually_ge_atTop (80*L)] with n hn
  intro p hw
  let T := log (boundary n : ℝ)
  let s := p.1
  let a := p.2.1
  let b := p.2.2
  change 80*L ≤ T at hn
  have hT : 0 < T := by linarith
  have hE : 0 < boundary n := by unfold boundary; positivity
  have he : 2 ≤ (boundary n : ℝ) :=
    (Real.log_le_log_iff (by norm_num) (by exact_mod_cast hE)).mp (by change L ≤ T; linarith)
  have hwin : InShellWindow (boundary n) (boundary (n+1)) (logChart (T*s) a b) := hw
  have hlog := (window_logChart_iff hE (T*s) a b).1 hwin
  obtain ⟨_,_,_,hl,hh,_⟩ := hlog
  change T < 3*L+T*s at hl
  have hlarge : 40*L ≤ T*s := by linarith
  have hpos : 0 < T*s := by linarith
  have hls : 1/2 ≤ s := by
    by_contra! h
    nlinarith [mul_pos hT (sub_pos.mpr h)]
  have hup := (next_log_bounds he).2
  change _ ≤ 2*T+L at hup
  have hus : s ≤ 3 := by
    by_contra! h
    nlinarith [mul_pos hT (sub_pos.mpr h)]
  have hbc := window_balanced hwin (by rw [boxScale_logChart,Real.log_exp]; exact hlarge)
  have hd (v : ℝ) : log (exp ((T*s)*v))/log (boxScale (logChart (T*s) a b)) = v := by
    rw [boxScale_logChart,Real.log_exp,Real.log_exp]
    field_simp [hpos.ne']
  change 1/20 ≤ log (exp ((T*s)*a))/log (boxScale (logChart (T*s) a b)) ∧
    1/20 ≤ log (exp ((T*s)*b))/log (boxScale (logChart (T*s) a b)) ∧
    1/20 ≤ log (exp ((T*s)*(1-a-b)))/log (boxScale (logChart (T*s) a b)) ∧ _ at hbc
  obtain ⟨ha,hb,hg,_⟩ := hbc
  rw [hd] at ha hb hg
  change (s ∈ Icc (1/2:ℝ) 3 ∧ a ∈ Icc (0:ℝ) 1 ∧ b ∈ Icc (0:ℝ) 1) ∧
    1/20 ≤ a ∧ 1/20 ≤ b ∧ 1/20 ≤ 1-a-b
  exact ⟨⟨⟨hls,hus⟩,⟨by linarith,by linarith⟩,by constructor <;> linarith⟩,ha,hb,hg⟩
noncomputable def normalizedShell (n : ℕ) (K R : ℝ) (p : Parameters) : ℝ :=
  if p ∈ normalizedWindow n then normalizedIntegrand (boundary n) (log (boundary n : ℝ))
    p.1 p.2.1 p.2.2 (1-p.2.1-p.2.2) K R else 0
noncomputable def limitingShell (K : ℝ) (p : Parameters) : ℝ :=
  if LimitWindow p.1 p.2.1 p.2.2 then (1/2:ℝ)*(K/(p.1*p.2.1*p.2.2*(1-p.2.1-p.2.2))) else 0
theorem measurable_normalizedShell (n : ℕ) (K R : ℝ) : Measurable (normalizedShell n K R) := by
  unfold normalizedShell
  apply Measurable.ite (measurableSet_normalizedWindow n)
  · unfold normalizedIntegrand
    fun_prop
  · exact measurable_const
theorem compact_normalizedSupport : IsCompact normalizedSupport :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
theorem integrable_normalized_bound (B : ℝ) :
    Integrable (normalizedSupport.indicator (fun _ : Parameters => B)) boxMeasure := by
  apply (integrable_indicator_iff compact_normalizedSupport.measurableSet).2
  change IntegrableOn (fun _ : Parameters => B) normalizedSupport
    ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))
  exact continuousOn_const.integrableOn_compact compact_normalizedSupport
theorem eventually_normalized_dominated {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ p : Parameters, ‖normalizedShell n K R p‖ ≤
      normalizedSupport.indicator (fun _ => (1+6*log 2)*(16000*K+8*R)) p := by
  have hL : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  have hB : 0 ≤ (1+6*log 2)*(16000*K+8*R) := by positivity
  filter_upwards [eventually_normalized_support,
    log_boundary_tendsto.eventually_ge_atTop 1,
    log_boundary_tendsto.eventually_ge_atTop (log 2)] with n hsup hT hE
  have he : 2 ≤ (boundary n : ℝ) :=
    (Real.log_le_log_iff (by norm_num) (by unfold boundary; positivity)).mp hE
  intro p
  by_cases hw : p ∈ normalizedWindow n
  · obtain ⟨hm,ha,hb,hg⟩ := hsup p hw
    rw [normalizedShell, if_pos hw, Set.indicator_of_mem hm, Real.norm_eq_abs]
    exact normalizedIntegrand_bound he hT hm.1.1 ha hb hg hK hR
  · rw [normalizedShell, if_neg hw,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => hB) _
end TwinH2.BoxSum
end
section
open Set MeasureTheory Filter
namespace TwinH2.BoxSum
def OffMovingFaces (s a b : ℝ) : Prop :=
  s ≠ 1 ∧ s ≠ 2 ∧ a ≠ 1/10 ∧ b ≠ 2/5 ∧ b ≠ 1-a-b
theorem measurable_offMovingFaces {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] {s a b : D → ℝ} (hs : Continuous s) (ha : Continuous a)
    (hb : Continuous b) : MeasurableSet {x | OffMovingFaces (s x) (a x) (b x)} := by
  have neSet (f g : D → ℝ) (hf : Continuous f) (hg : Continuous g) :
      MeasurableSet {x | f x ≠ g x} := (isClosed_eq hf hg).measurableSet.compl
  exact (neSet s (fun _ => 1) hs continuous_const).inter
    ((neSet s (fun _ => 2) hs continuous_const).inter
    ((neSet a (fun _ => 1/10) ha continuous_const).inter
    ((neSet b (fun _ => 2/5) hb continuous_const).inter
      (neSet b (fun x => 1-a x-b x) hb (by fun_prop)))))
theorem ae_offMovingFaces :
    ∀ᵐ p : Parameters ∂boxMeasure, OffMovingFaces p.1 p.2.1 p.2.2 := by
  change ∀ᵐ p : Parameters ∂(volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume),
    OffMovingFaces p.1 p.2.1 p.2.2
  apply (Measure.ae_prod_iff_ae_ae (measurable_offMovingFaces (s := fun p : Parameters => p.1)
    (a := fun p => p.2.1) (b := fun p => p.2.2) (by fun_prop) (by fun_prop) (by fun_prop))).2
  filter_upwards [volume.ae_ne (1:ℝ),volume.ae_ne (2:ℝ)] with s hs₁ hs₂
  apply (Measure.ae_prod_iff_ae_ae (measurable_offMovingFaces (s := fun _ : ℝ × ℝ => s)
    (a := fun p => p.1) (b := fun p => p.2) continuous_const (by fun_prop) (by fun_prop))).2
  filter_upwards [volume.ae_ne (1/10:ℝ)] with a ha
  filter_upwards [volume.ae_ne (2/5:ℝ),volume.ae_ne ((1-a)/2)] with b hb hc
  exact ⟨hs₁,hs₂,ha,hb,by intro heq; apply hc; linarith⟩
end TwinH2.BoxSum
end
section
open Real Set Filter MeasureTheory
open scoped Topology
open scoped Classical
namespace TwinH2.BoxSum
theorem boundary_real_tendsto : Tendsto (fun n : ℕ => (boundary n : ℝ)) atTop atTop := by
  have h := Real.tendsto_exp_atTop.comp log_boundary_tendsto
  apply h.congr' (Eventually.of_forall (fun n => ?_))
  change exp (log (boundary n : ℝ)) = (boundary n : ℝ)
  apply Real.exp_log
  unfold boundary
  positivity
theorem ae_normalizedShell_tendsto (K R : ℝ) :
    ∀ᵐ p : Parameters ∂boxMeasure,
      Tendsto (fun n => normalizedShell n K R p) atTop (𝓝 (limitingShell K p)) := by
  filter_upwards [ae_offMovingFaces] with p hp
  rcases p with ⟨s,a,b⟩
  obtain ⟨hs₁,hs₂,ha,hb,hc⟩ := hp
  by_cases hs : 0 < s
  · have hstable := window_chart_eventually hs hs₁ hs₂ ha hb hc
    by_cases hi : LimitWindow s a b
    · have heq : (fun n : ℕ => normalizedIntegrand (boundary n) (log (boundary n : ℝ))
          s a b (1-a-b) K R) =ᶠ[atTop] fun n => normalizedShell n K R (s,a,b) := by
        filter_upwards [hstable] with n hn
        have hmem : (s,a,b) ∈ normalizedWindow n := hn.mpr hi
        simp only [normalizedShell,if_pos hmem]
      have h := (normalizedIntegrand_tendsto boundary_real_tendsto log_boundary_tendsto
        hs a b (1-a-b) K R).congr' heq
      simpa only [limitingShell,if_pos hi] using h
    · have heq : (fun _ : ℕ => (0:ℝ)) =ᶠ[atTop] fun n => normalizedShell n K R (s,a,b) := by
        filter_upwards [hstable] with n hn
        have hmem : (s,a,b) ∉ normalizedWindow n := fun hw => hi (hn.mp hw)
        simp only [normalizedShell,if_neg hmem]
      simpa only [limitingShell,if_neg hi] using (tendsto_const_nhds (x := (0:ℝ))).congr' heq
  · have hi : ¬ LimitWindow s a b := by
      intro h
      have hs' := h.2.2.2.1
      linarith
    have heq : (fun _ : ℕ => (0:ℝ)) =ᶠ[atTop] fun n => normalizedShell n K R (s,a,b) := by
      filter_upwards [eventually_normalized_support] with n hn
      have hmem : (s,a,b) ∉ normalizedWindow n := by
        intro h
        have hlow : (1/2:ℝ) ≤ s := (hn (s,a,b) h).1.1.1
        linarith
      simp only [normalizedShell,if_neg hmem]
    simpa only [limitingShell,if_neg hi] using (tendsto_const_nhds (x := (0:ℝ))).congr' heq
theorem normalizedShell_integral_tendsto {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => ∫ p, normalizedShell n K R p ∂boxMeasure)
      atTop (𝓝 (∫ p, limitingShell K p ∂boxMeasure)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (normalizedSupport.indicator (fun _ => (1+6*log 2)*(16000*K+8*R)))
  · exact Eventually.of_forall fun n => (measurable_normalizedShell n K R).aestronglyMeasurable
  · exact (eventually_normalized_dominated hK hR).mono (fun n hn => Eventually.of_forall hn)
  · exact integrable_normalized_bound _
  · exact ae_normalizedShell_tendsto K R
end TwinH2.BoxSum
end
section
open Real Set Filter MeasureTheory
open scoped Topology
open scoped Classical
namespace TwinH2.BoxSum
theorem limitWindow_iff_triangle (s a b : ℝ) : LimitWindow s a b ↔
    s ∈ Ioo (1:ℝ) 2 ∧ a ∈ Ioo (1/10:ℝ) (1/5) ∧ b ∈ Ioo (2/5:ℝ) ((1-a)/2) := by
  unfold LimitWindow
  simp only [mem_Ioo]
  constructor
  · rintro ⟨_,_,_,hs,ht,ha,hb,hg⟩
    exact ⟨⟨hs,ht⟩,⟨ha,by linarith⟩,hb,by linarith⟩
  · rintro ⟨⟨hs,ht⟩,⟨ha,_⟩,⟨hb,hg⟩⟩
    exact ⟨by linarith,by linarith,by linarith,hs,ht,ha,hb,by linarith⟩
theorem integral_three (F : Parameters → ℝ) (hF : Integrable F boxMeasure) :
    (∫ p, F p ∂boxMeasure) = ∫ s, ∫ a, ∫ b, F (s,a,b) := by
  change Integrable F ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) at hF
  change (∫ p, F p ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))) = _
  rw [integral_prod F hF]
  apply integral_congr_ae
  filter_upwards [hF.prod_right_ae] with s hs
  exact integral_prod (fun q : ℝ × ℝ => F (s,q)) hs
theorem integrable_limitingShell (K : ℝ) : Integrable (limitingShell K) boxMeasure := by
  let F (p : Parameters) := (1/2:ℝ)*(K/(p.1*p.2.1*p.2.2*(1-p.2.1-p.2.2)))
  let S : Set Parameters := {p | LimitWindow p.1 p.2.1 p.2.2}
  let D : Set Parameters := {p | 1/20 ≤ p.2.1 ∧ 1/20 ≤ p.2.2 ∧ 1/20 ≤ 1-p.2.1-p.2.2}
  have hh (f : Parameters → ℝ) (hf : Continuous f) : IsClosed {p | 1/20 ≤ f p} :=
    isClosed_le continuous_const hf
  have hD : IsClosed D := (hh (fun p => p.2.1) (by fun_prop)).inter
    ((hh (fun p => p.2.2) (by fun_prop)).inter (hh (fun p => 1-p.2.1-p.2.2) (by fun_prop)))
  have hcompact := compact_normalizedSupport.inter_right hD
  have hcont : ContinuousOn F (normalizedSupport ∩ D) := by
    intro p hp
    have hs := hp.1.1.1
    obtain ⟨ha,hb,hg⟩ := hp.2
    have hs' : 0 < p.1 := by linarith
    have ha' : 0 < p.2.1 := by linarith
    have hb' : 0 < p.2.2 := by linarith
    have hg' : 0 < 1-p.2.1-p.2.2 := by linarith
    apply ContinuousAt.continuousWithinAt
    unfold F
    fun_prop (disch := positivity)
  have hsub : S ⊆ normalizedSupport ∩ D := by
    intro p hp
    obtain ⟨_,_,_,hs,ht,ha,hb,hg⟩ := hp
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by constructor <;> linarith⟩,
      ⟨by linarith,by linarith,by linarith⟩⟩
  have hS : MeasurableSet S := by
    have hlt (f g : Parameters → ℝ) (hf : Continuous f) (hg : Continuous g) :
        MeasurableSet {p | f p < g p} := (isOpen_lt hf hg).measurableSet
    have ht : S = {p : Parameters | p.1 ∈ Ioo (1:ℝ) 2 ∧ p.2.1 ∈ Ioo (1/10:ℝ) (1/5) ∧
        p.2.2 ∈ Ioo (2/5:ℝ) ((1-p.2.1)/2)} := by
      ext p; exact limitWindow_iff_triangle _ _ _
    rw [ht]
    exact ((by fun_prop : Measurable (fun p : Parameters => p.1)) measurableSet_Ioo).inter
      (((by fun_prop : Measurable (fun p : Parameters => p.2.1)) measurableSet_Ioo).inter
        ((hlt (fun _ => 2/5) (fun p => p.2.2) continuous_const (by fun_prop)).inter
          (hlt (fun p => p.2.2) (fun p => (1-p.2.1)/2) (by fun_prop) (by fun_prop))))
  change Integrable (S.indicator F) boxMeasure
  apply (integrable_indicator_iff hS).2
  change IntegrableOn F S ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))
  exact (hcont.integrableOn_compact hcompact).mono_set hsub
theorem integral_limitingShell (K : ℝ) :
    (∫ p, limitingShell K p ∂boxMeasure) =
      (K/2)*(∫ a in (1/10:ℝ)..(1/5:ℝ), angularDensity a)*log 2 := by
  let P (s a b : ℝ) := ((K/2)/s)*(1/(a*b*(1-a-b)))
  have hp (s a b : ℝ) : (1/2:ℝ)*(K/(s*a*b*(1-a-b))) = P s a b := by
    simp [P,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  have hslice (s : ℝ) : (∫ a, ∫ b, limitingShell K (s,a,b)) =
      (Ioo (1:ℝ) 2).indicator (fun s => ∫ a in Ioo (1/10:ℝ) (1/5),
        ∫ b in Ioo (2/5:ℝ) ((1-a)/2), P s a b) s := by
    by_cases hs : s ∈ Ioo (1:ℝ) 2
    · rw [Set.indicator_of_mem hs,← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      filter_upwards with a
      by_cases ha : a ∈ Ioo (1/10:ℝ) (1/5)
      · rw [Set.indicator_of_mem ha,← integral_indicator measurableSet_Ioo]
        apply integral_congr_ae
        filter_upwards with b
        by_cases hb : b ∈ Ioo (2/5:ℝ) ((1-a)/2)
        · have hi : LimitWindow s a b := (limitWindow_iff_triangle _ _ _).2 ⟨hs,ha,hb⟩
          rw [Set.indicator_of_mem hb]
          change (if LimitWindow s a b then _ else _) = _
          rw [if_pos hi]
          exact hp s a b
        · have hi : ¬ LimitWindow s a b := fun h => hb ((limitWindow_iff_triangle _ _ _).1 h).2.2
          rw [Set.indicator_of_notMem hb]
          change (if LimitWindow s a b then _ else _) = _
          rw [if_neg hi]
      · have hi (b : ℝ) : ¬ LimitWindow s a b := fun h => ha ((limitWindow_iff_triangle _ _ _).1 h).2.1
        rw [Set.indicator_of_notMem ha]
        simp only [limitingShell,hi,if_false,integral_zero]
    · have hi (a b : ℝ) : ¬ LimitWindow s a b := fun h => hs ((limitWindow_iff_triangle _ _ _).1 h).1
      rw [Set.indicator_of_notMem hs]
      simp only [limitingShell,hi,if_false,integral_zero]
  rw [integral_three _ (integrable_limitingShell K)]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Ioo]
  calc
    _ = ∫ s in (1:ℝ)..2, ∫ a in (1/10:ℝ)..(1/5:ℝ), ∫ b in (2/5:ℝ)..((1-a)/2),
        P s a b := by
      rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s _
      dsimp only
      rw [intervalIntegral.integral_of_le (by norm_num : (1/10:ℝ) ≤ 1/5),integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      dsimp only
      rw [intervalIntegral.integral_of_le (by linarith [ha.2] : (2/5:ℝ) ≤ (1-a)/2),
        integral_Ioc_eq_integral_Ioo]
    _ = _ := by simpa [P,angularDensity] using (polar_main_term (T := 1) (by norm_num) K)
end TwinH2.BoxSum
end
section
open Real Set Filter MeasureTheory
open scoped Topology
open scoped Classical
namespace TwinH2.BoxSum
theorem window_coordinate_bounds {E X : ℕ} {u : Parameters}
    (hw : InShellWindow E X u) (hlarge : 40*log 2 ≤ log (boxScale u)) :
    2 ≤ u.1 ∧ u.1 ≤ (X:ℝ)+2 ∧
    2 ≤ u.2.1 ∧ u.2.1 ≤ (X:ℝ)+2 ∧
    2 ≤ u.2.2 ∧ u.2.2 ≤ (X:ℝ)+2 := by
  have hwin := hw
  obtain ⟨ha,hb,hc,_,hY,_,_,_⟩ := hw
  have hL : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  have ht : 0 < log (boxScale u) := by linarith
  obtain ⟨ha',hb',hc',_⟩ := window_balanced hwin hlarge
  have lower (v : ℝ) (hv : 1 ≤ v)
      (h : (1/20:ℝ) ≤ log v/log (boxScale u)) : 2 ≤ v := by
    apply (Real.log_le_log_iff (by norm_num : (0:ℝ)<2) (by linarith : 0<v)).mp
    linarith [(le_div_iff₀ ht).1 h]
  have h1 : u.1 ≤ boxScale u := by
    calc u.1 = u.1*1*1 := by ring
         _ ≤ u.1*u.2.1*u.2.2 := by gcongr
  have h2 : u.2.1 ≤ boxScale u := by
    calc u.2.1 = 1*u.2.1*1 := by ring
         _ ≤ u.1*u.2.1*u.2.2 := by gcongr
  have h3 : u.2.2 ≤ boxScale u := by
    calc u.2.2 = 1*1*u.2.2 := by ring
         _ ≤ u.1*u.2.1*u.2.2 := by gcongr
  exact ⟨lower _ ha ha',h1.trans hY,lower _ hb hb',h2.trans hY,
    lower _ hc hc',h3.trans hY⟩
theorem logPullback_window_integrable {E X : ℕ} (K R : ℝ)
    (hlarge : ∀ u : Parameters, InShellWindow E X u → 40*log 2 ≤ log (boxScale u)) :
    Integrable (logPullback (windowMajorant E X (sieveMajorant K R))) boxMeasure := by
  let chart (v : Parameters) : Parameters := (exp v.1,exp v.2.1,exp v.2.2)
  let S : Set Parameters := {v | InShellWindow E X (chart v)}
  let J := Icc (log (2:ℝ)) (log ((X:ℝ)+2))
  let C : Set Parameters := J ×ˢ (J ×ˢ J)
  let f (v : Parameters) := exp (v.1+v.2.1+v.2.2) *
    (weightCap E (chart v) * boxDensity (chart v) * sieveMajorant K R (chart v))
  have hS : MeasurableSet S := by
    have h : Continuous chart := by unfold chart; fun_prop
    exact h.measurable (measurable_shellWindow E X)
  have hsub : S ⊆ C := by
    intro v hv
    have hw : InShellWindow E X (chart v) := hv
    obtain ⟨ha,haU,hb,hbU,hc,hcU⟩ := window_coordinate_bounds hw (hlarge _ hw)
    have lower (z : ℝ) (h : (2:ℝ) ≤ exp z) : log 2 ≤ z := by
      simpa only [Real.log_exp] using Real.log_le_log (by norm_num : (0:ℝ)<2) h
    have upper (z : ℝ) (h : exp z ≤ (X:ℝ)+2) : z ≤ log ((X:ℝ)+2) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos z) h
    exact ⟨⟨lower _ ha,upper _ haU⟩,⟨lower _ hb,upper _ hbU⟩,lower _ hc,upper _ hcU⟩
  have hcont : ContinuousOn f C := by
    intro v hv
    obtain ⟨⟨ha,_⟩,⟨hb,_⟩,⟨hc,_⟩⟩ := hv
    have hL : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
    have ha0 : 0 < v.1 := hL.trans_le ha
    have hb0 : 0 < v.2.1 := hL.trans_le hb
    have hc0 : 0 < v.2.2 := hL.trans_le hc
    have hla : 0 < log (exp v.1) := by simpa only [Real.log_exp] using ha0
    have hlb : 0 < log (exp v.2.1) := by simpa only [Real.log_exp] using hb0
    have hlc : 0 < log (exp v.2.2) := by simpa only [Real.log_exp] using hc0
    have hlY : 0 < log (exp v.1*exp v.2.1*exp v.2.2) := by
      rw [← Real.exp_add,← Real.exp_add,Real.log_exp]
      linarith
    apply ContinuousAt.continuousWithinAt
    unfold f chart weightCap boxDensity sieveMajorant boxScale
    fun_prop (disch := positivity)
  have hcomp : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hi : IntegrableOn f C boxMeasure := by
    change IntegrableOn f C ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))
    exact hcont.integrableOn_compact hcomp
  have heq : logPullback (windowMajorant E X (sieveMajorant K R)) = S.indicator f := by
    funext v
    unfold logPullback windowMajorant
    change exp (v.1+v.2.1+v.2.2) * (if v ∈ S then _ else 0) = S.indicator f v
    by_cases hv : v ∈ S
    · rw [if_pos hv,Set.indicator_of_mem hv]
    · rw [if_neg hv,Set.indicator_of_notMem hv,mul_zero]
  rw [heq]
  exact (integrable_indicator_iff hS).2 (hi.mono_set hsub)
theorem boxDensity_scale (u : Parameters) :
    boxDensity u = ((boxScale u)^2)⁻¹ := by
  simp only [boxDensity,boxScale,mul_pow,mul_inv]
  ring
theorem normalizedShell_pullback {n : ℕ} (K R : ℝ)
    (hlarge : ∀ u : Parameters, InShellWindow (boundary n) (boundary (n+1)) u →
      40*log 2 ≤ log (boxScale u)) :
    ∀ s a b : ℝ,
      (log (boundary n : ℝ))^3*s^2 *
        logPullback (windowMajorant (boundary n) (boundary (n+1)) (sieveMajorant K R))
          (log (boundary n : ℝ)*s*a,log (boundary n : ℝ)*s*b,
            log (boundary n : ℝ)*s*(1-a-b)) =
      normalizedShell n K R (s,a,b) := by
  intro s a b
  let E : ℝ := boundary n
  let T := log (boundary n : ℝ)
  let g := 1-a-b
  let u := logChart (T*s) a b
  let Y := boxScale u
  have hE : 0 < E := by dsimp [E]; unfold boundary; positivity
  have hT : 0 < T := by
    apply Real.log_pos
    have hpow : 1 < (2:ℕ)^(2^n) := Nat.one_lt_pow (by positivity) (by decide)
    exact_mod_cast hpow
  have hsum : T*s*a+T*s*b+T*s*g = T*s := by dsimp [g]; ring
  have hy : Y = exp (T*s) := boxScale_logChart _ _ _
  have hy0 : 0 < Y := hy ▸ Real.exp_pos _
  have hmem : (s,a,b) ∈ normalizedWindow n ↔ InShellWindow (boundary n) (boundary (n+1)) u := Iff.rfl
  change T^3*s^2 * (exp (T*s*a+T*s*b+T*s*g) *
    windowMajorant (boundary n) (boundary (n+1)) (sieveMajorant K R) u) =
    normalizedShell n K R (s,a,b)
  rw [hsum,← hy]
  by_cases hw : InShellWindow (boundary n) (boundary (n+1)) u
  · have hts : 40*log 2 ≤ T*s := by
      have h := hlarge u hw
      rw [show boxScale u = exp (T*s) from hy,Real.log_exp] at h
      exact h
    have hts0 : 0 < T*s := by linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
    have hs : 0 < s := (mul_pos_iff_of_pos_left hT).mp hts0
    have hbnd := window_balanced hw (hlarge u hw)
    have he (v : ℝ) : log (exp (T*s*v))/log Y = v := by
      rw [hy,Real.log_exp,Real.log_exp]
      field_simp [hts0.ne']
    change (1/20:ℝ) ≤ log (exp (T*s*a))/log Y ∧
      (1/20:ℝ) ≤ log (exp (T*s*b))/log Y ∧
      (1/20:ℝ) ≤ log (exp (T*s*g))/log Y ∧ _ at hbnd
    rw [he,he,he] at hbnd
    obtain ⟨ha,hb,hg,_⟩ := hbnd
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hg0 : 0 < g := by linarith
    have h8 : log (8:ℝ) = 3*log 2 := by
      rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
      norm_num
    have hcap : weightCap (boundary n) u = (1+2/E)*(T*s+3*log 2)/2 := by
      unfold weightCap
      rw [Real.log_mul (by norm_num) hy0.ne',h8,hy,Real.log_exp]
      rw [max_eq_right (by positivity)]
      dsimp [E]
      ring
    have hsieve : sieveMajorant K R u =
        K*Y/(T*s*(T*s*a)*(T*s*b)*(T*s*g))+R*Y/(T*s)^6 := by
      unfold sieveMajorant
      change K*Y/(log Y*log (exp (T*s*a))*log (exp (T*s*b))*log (exp (T*s*g))) +
        R*Y/(log Y)^6 = _
      rw [hy,Real.log_exp,Real.log_exp,Real.log_exp,Real.log_exp]
    rw [windowMajorant,if_pos hw,hcap,boxDensity_scale,hsieve]
    change _ = if (s,a,b) ∈ normalizedWindow n then normalizedIntegrand E T s a b g K R else 0
    rw [if_pos (hmem.mpr hw)]
    have hcalc := density_times_jacobian (E := E) (T := T) (s := s) (a := a)
      (b := b) (g := g) (Y := Y) K R hT.ne' hs.ne' ha0.ne' hb0.ne' hg0.ne' hy0.ne'
    convert hcalc using 1 <;> ring
  · rw [windowMajorant,if_neg hw,mul_zero,mul_zero]
    change 0 = if (s,a,b) ∈ normalizedWindow n then _ else 0
    rw [if_neg (fun hh => hw (hmem.mp hh))]
theorem physical_integral_eq_normalized {n : ℕ} (K R : ℝ)
    (hlarge : ∀ u : Parameters, InShellWindow (boundary n) (boundary (n+1)) u →
      40*log 2 ≤ log (boxScale u))
    (hN : Integrable (normalizedShell n K R) boxMeasure) :
    (∫ u, windowMajorant (boundary n) (boundary (n+1)) (sieveMajorant K R) u ∂boxMeasure) =
      ∫ p, normalizedShell n K R p ∂boxMeasure := by
  let F := windowMajorant (boundary n) (boundary (n+1)) (sieveMajorant K R)
  have hF : Integrable F boxMeasure := window_integrable_of_large_scale K R hlarge
  have hG := logPullback_window_integrable K R hlarge
  have hsup : ∀ u : Parameters, ¬(1 < u.1 ∧ 1 < u.2.1 ∧ 1 < u.2.2) → F u = 0 := by
    intro u hu
    have hn : ¬ InShellWindow (boundary n) (boundary (n+1)) u := by
      intro hw
      obtain ⟨ha,_,hb,_,hc,_⟩ := window_coordinate_bounds hw (hlarge u hw)
      exact hu ⟨by linarith,by linarith,by linarith⟩
    simp only [F,windowMajorant,if_neg hn]
  have hT : 0 < log (boundary n : ℝ) := by
    apply Real.log_pos
    have hpow : 1 < (2:ℕ)^(2^n) := Nat.one_lt_pow (by positivity) (by decide)
    exact_mod_cast hpow
  rw [integral_exp_pullback F hF hG hsup,
    integral_log_polar _ hT _ hG,boxIntegral_eq_iterated _ hN]
  apply integral_congr_ae
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with a
  apply integral_congr_ae
  filter_upwards with b
  exact normalizedShell_pullback K R hlarge s a b
theorem windowQuadrature_proved : WindowQuadrature := by
  intro K R hK hR
  refine ⟨eventually_integrable_window K R,?_⟩
  have hlim := normalizedShell_integral_tendsto hK hR
  rw [integral_limitingShell] at hlim
  apply hlim.congr'
  filter_upwards [eventually_normalized_dominated hK hR,
    log_boundary_tendsto.eventually_ge_atTop (43*log 2)] with n hdom hn
  have hN : Integrable (normalizedShell n K R) boxMeasure :=
    (integrable_normalized_bound _).mono' (measurable_normalizedShell n K R).aestronglyMeasurable
      (Eventually.of_forall hdom)
  have hlarge : ∀ u : Parameters, InShellWindow (boundary n) (boundary (n+1)) u →
      40*log 2 ≤ log (boxScale u) := by
    intro u hw
    have hE : 0 < (boundary n : ℝ) := by unfold boundary; positivity
    obtain ⟨ha,hb,hc,hEY,_⟩ := hw
    have hY : 0 < boxScale u := by unfold boxScale; positivity
    have hlog := Real.log_le_log hE hEY.le
    have h8 : log (8:ℝ) = 3*log 2 := by
      rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
      norm_num
    rw [Real.log_mul (by norm_num) hY.ne',h8] at hlog
    linarith
  exact (physical_integral_eq_normalized K R hlarge hN).symm
end TwinH2.BoxSum
end

open Filter Finset Real MeasureTheory
open scoped BigOperators Classical Topology
open TwinH2

private noncomputable def candidateW (e x : ℕ) (m : (ℝ × ℝ × ℝ) → ℝ) :=
  let scale (u : ℝ × ℝ × ℝ) := u.1*u.2.1*u.2.2
  let win (E X : ℕ) (u : ℝ × ℝ × ℝ) :=
    1≤u.1 ∧ 1≤u.2.1 ∧ 1≤u.2.2 ∧ (E:ℝ)<8*scale u ∧ scale u≤(X:ℝ)+2 ∧
    scale u/2<(2*u.1)^10 ∧ (scale u/2)^2<(2*u.2.1)^5 ∧ u.2.1≤2*u.2.2
  let W (E X : ℕ) (M : (ℝ × ℝ × ℝ) → ℝ) (u : ℝ × ℝ × ℝ) :=
    if win E X u then
      (max 0 ((1+2/(E:ℝ))*log (8*scale u)/2)*
        ((u.1^2)⁻¹*((u.2.1^2)⁻¹*(u.2.2^2)⁻¹)))*M u
    else 0
  W e x m

private theorem candidateW_eq (e x : ℕ) (m : (ℝ × ℝ × ℝ) → ℝ) :
    candidateW e x m = BoxSum.windowMajorant e x m := by
  funext u
  dsimp only [candidateW,BoxSum.windowMajorant,BoxSum.InShellWindow,
    BoxSum.weightCap,BoxSum.boxScale,BoxSum.boxDensity]
  have same (P : Prop) (a b : ℝ) (d f : Decidable P) :
      @ite ℝ P d a b = @ite ℝ P f a b := by rw [Subsingleton.elim d f]
  exact same _ _ _ _ _

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1.H3 := by
  intro K R hK hR
  change (∀ᶠ n : ℕ in atTop, Integrable (candidateW (boundary n) (boundary (n+1))
    (BoxSum.sieveMajorant K R)) BoxSum.boxMeasure) ∧
    Tendsto (fun n : ℕ => ∫ u, candidateW (boundary n) (boundary (n+1))
      (BoxSum.sieveMajorant K R) u ∂BoxSum.boxMeasure) atTop _
  simpa only [candidateW_eq,angularDensity] using BoxSum.windowQuadrature_proved K R hK hR

