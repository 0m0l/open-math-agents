import OMAReductions.R_mo_359854_R1
import Mathlib

-- Credit: @damred
/-
The hypotheses isolate a concrete growth question. The first is a one-sided
centered-mean identification theorem. The second asks for one such mean only
after finitely many nonidentity, orientation-preserving affine differences.
The empty list is allowed; the identity affine map is not.

This is not a logical split into cases: the proof first transports the
convolution data through the differences, and then has to undo each of them.
An affine-periodic error has linearly bounded centered absolute mass: its
primitive is affine plus periodic in the translation case, and its normalized
centered mass is log-periodic about the fixed point in the dilation case.
-/
namespace OMA.R_mo_359854_R1_H2_R1
open Set MeasureTheory Filter Topology
open scoped ENNReal

/-- Identification when a single sign has bounded centered averages. -/
def H1 : Prop :=
  ∀ K f g : ℝ → ℝ, Measurable K → (∀ x, 0 < K x) → Integrable K →
    (∫ x, K x) = 1 → Measurable f → LocallyIntegrable f volume →
    (∀ l : ℝ, 0 < l → ∀ x, Integrable (fun t => l * K (l * (x - t)) * f t)) →
    MemLp g 2 volume →
    Tendsto (fun l : ℝ => ∫⁻ x, ENNReal.ofReal
      (((∫ t, l * K (l * (x - t)) * f t) - g x) ^ 2)) atTop (𝓝 0) →
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
      (∫ x in Icc (-R) R, max (σ * f x) 0) ≤ C * R) → f =ᵐ[volume] g

/-- The outstanding growth criterion: one sign has bounded centered means
after some finite chain of nonidentity increasing affine differences. -/
def H2 : Prop :=
  ∀ K f g : ℝ → ℝ, Measurable K → (∀ x, 0 < K x) → Integrable K →
    (∫ x, K x) = 1 → Measurable f → LocallyIntegrable f volume →
    (∀ l : ℝ, 0 < l → ∀ x, Integrable (fun t => l * K (l * (x - t)) * f t)) →
    MemLp g 2 volume →
    Tendsto (fun l : ℝ => ∫⁻ x, ENNReal.ofReal
      (((∫ t, l * K (l * (x - t)) * f t) - g x) ^ 2)) atTop (𝓝 0) →
    ∃ ms : List (ℝ × ℝ), (∀ p ∈ ms, 0 < p.1 ∧ (p.1 ≠ 1 ∨ p.2 ≠ 0)) ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
        (∫ x in Icc (-R) R, max (σ * ms.foldl
          (fun (u : ℝ → ℝ) (p : ℝ × ℝ) (y : ℝ) => u (p.1 * y + p.2) - u y) f x) 0) ≤ C * R

theorem distantWeight(r x t:ℝ)(hr:0≤r)(hx:|x|≤r)(ht:r+1< |t|):
 1≤|x-t| ∧ 1/|x-t|≤(r+2)/(1+|t|):=by
 have h:|t|≤|x-t|+|x|:=by
  calc |t|=|(t-x)+x|:=by rw [sub_add_cancel]
       _≤|t-x|+|x|:=abs_add_le _ _
       _=_:=by rw [abs_sub_comm t x]
 have far:1≤|x-t|:=by linarith only [h,hx,ht]
 refine ⟨far,(div_le_div_iff₀ (by linarith) (by linarith only [abs_nonneg t])).mpr ?_⟩
 nlinarith only [h,hx,far,mul_nonneg (show 0≤r+1 by linarith) (sub_nonneg.mpr far)]

theorem massVanish(K:ℝ→ℝ)(km:Measurable K)(ki:Integrable K):Tendsto ((fun L : ℝ => ∫ v in {y : ℝ | L ≤ |y|}, K v)) atTop (𝓝 0):=by
 let J:=fun L:ℝ=>({v:ℝ|L≤|v|}).indicator K
 have ms(L:ℝ):MeasurableSet {v:ℝ|L≤|v|}:=measurableSet_le measurable_const continuous_abs.measurable
 have eq(L:ℝ):(fun L : ℝ => ∫ v in {y : ℝ | L ≤ |y|}, K v) L=∫u:ℝ,J L u:=(integral_indicator (ms L)).symm
 simp_rw [funext eq]
 have h:=tendsto_integral_filter_of_dominated_convergence (F:=J) (f:=fun _:ℝ=>0) (l:=atTop) (fun u:ℝ=>‖K u‖)
  (Eventually.of_forall (fun L=>(km.indicator (ms L)).aestronglyMeasurable)) (Eventually.of_forall (fun L=>Eventually.of_forall (fun u=>by
   by_cases hu:L≤|u|
   · simp [J,hu]
   · simp [J,hu]))) ki.norm (Eventually.of_forall (fun u=>by
    apply tendsto_const_nhds.congr';filter_upwards [eventually_gt_atTop |u|] with L hl
    simp [J,not_le.mpr hl]))
 simpa only [integral_zero] using h

theorem kernelCutMass(K:ℝ→ℝ)(ki:Integrable K){l:ℝ}(lp:0<l):
 let S:={u:ℝ|1≤|u|};let J:=S.indicator (fun u:ℝ=>l*K (l*u))
 Integrable J ∧ (∫u:ℝ,J u)=(fun L : ℝ => ∫ v in {y : ℝ | L ≤ |y|}, K v) l:=by
 intro S J
 let A:={v:ℝ|l≤|v|};let k:=A.indicator K
 have am:MeasurableSet A:=measurableSet_le measurable_const continuous_abs.measurable
 have kid:Integrable (fun u:ℝ=>k (l*u)):=(integrable_comp_mul_left_iff k lp.ne').2 (ki.indicator am)
 have eq: J=fun u:ℝ=>l*k (l*u):=by
  funext u
  have t:l*u∈A ↔ u∈S:=by
   change l≤|l*u| ↔ 1≤|u|;rw [abs_mul,abs_of_nonneg lp.le];constructor <;> intro h <;> nlinarith
  by_cases hu:u∈S
  · rw [show J u=l*K (l*u) from indicator_of_mem hu _,show k (l*u)=K (l*u) from indicator_of_mem (t.mpr hu) _]
  · rw [show J u=0 from indicator_of_notMem hu _,show k (l*u)=0 from indicator_of_notMem (fun h=>hu (t.mp h)) _,mul_zero]
 rw [eq];refine ⟨kid.const_mul l,?_⟩
 rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_nonneg (inv_nonneg.mpr lp.le),smul_eq_mul,←mul_assoc,mul_inv_cancel₀ lp.ne',one_mul]
 exact integral_indicator am

theorem uniformBoxYoung(Q f:ℝ→ℝ)(qm:Measurable Q)(qi:Integrable Q)(qn:∀u,0≤Q u)
 (fm:Measurable f){C r:ℝ}(cn:0≤C)
 (h:∀u:ℝ, IntegrableOn (fun x:ℝ=>|f (x-u)|) (Icc (-r) r) ∧ (∫x in Icc (-r) r,|f (x-u)|)≤C):
 IntegrableOn (fun x:ℝ=>∫u:ℝ,Q u*|f (x-u)|) (Icc (-r) r) ∧
 (∫x in Icc (-r) r,∫u:ℝ,Q u*|f (x-u)|)≤(∫u:ℝ,Q u)*C:=by
 let X:=Icc (-r) r;let G:=fun u x:ℝ=>Q u*|f (x-u)|
 have pos(u x:ℝ):0≤G u x:=mul_nonneg (qn _) (abs_nonneg _)
 have p:Measurable (Function.uncurry G):=by change Measurable (fun z:ℝ×ℝ=>Q z.1*|f (z.2-z.1)|);fun_prop
 have bound(u:ℝ):(∫x in X,G u x)≤ Q u*C:=by
  dsimp only [G];rw [integral_const_mul];exact mul_le_mul_of_nonneg_left (h u).2 (qn _)
 have id(u:ℝ):(∫x in X,‖G u x‖)=(∫x in X,G u x):=by simp_rw [Real.norm_of_nonneg (pos _ _)]
 have prodI:Integrable (Function.uncurry G) (volume.prod (volume.restrict X)):=by
  apply (integrable_prod_iff p.aestronglyMeasurable).2;constructor
  · exact Eventually.of_forall (fun u=>(h u).1.const_mul (Q u))
  · apply (qi.mul_const C).mono' p.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards with u
    change ‖∫x in X,‖G u x‖‖≤Q u*C
    rw [id,Real.norm_of_nonneg (integral_nonneg (pos u))]
    exact bound u
 refine ⟨prodI.integral_prod_right,?_⟩
 change (∫x in X,∫u:ℝ,G u x)≤_
 rw [←integral_integral_swap (f:=G) prodI]
 exact (integral_mono prodI.integral_prod_left (qi.mul_const C) bound).trans_eq (integral_mul_const _ _)

theorem l2ShiftBox(g:ℝ→ℝ)(gm:Measurable g)(h:MemLp g 2 volume)(u r:ℝ):
 IntegrableOn (fun x:ℝ=>|g (x-u)|) (Icc (-r) r) ∧
 (∫x in Icc (-r) r,|g (x-u)|) ≤ volume.real (Icc (-r) r)+(∫x:ℝ,(g x)^2):=by
 let X:=Icc (-r) r;let q:=fun x:ℝ=>(g (x-u))^2
 have qi:Integrable q:=((memLp_two_iff_integrable_sq gm.aestronglyMeasurable).mp h).comp_sub_right u
 have ci:IntegrableOn (fun _:ℝ=>(1:ℝ)) X:=integrableOn_const measure_Icc_lt_top.ne
 have cap:IntegrableOn (fun x:ℝ=>1+q x) X:=(integrableOn_const (C:=(1:ℝ)) measure_Icc_lt_top.ne).add qi.integrableOn
 have b(x:ℝ):|g (x-u)|≤1+q x:=by dsimp only [q];nlinarith only [sq_nonneg (|g (x-u)|-1),sq_abs (g (x-u)),abs_nonneg (g (x-u))]
 have ai:IntegrableOn (fun x:ℝ=>|g (x-u)|) X:=by
  apply cap.mono' ((gm.comp (measurable_id.sub measurable_const)).abs.aestronglyMeasurable);filter_upwards with x;rw [Real.norm_eq_abs,abs_abs];exact b x
 refine ⟨ai,?_⟩
 calc _≤∫x in X,1+q x:=integral_mono ai cap b
      _=volume.real X+(∫x in X,q x):=by rw [integral_add ci qi.integrableOn,setIntegral_const,smul_eq_mul,mul_one]
      _≤volume.real X+(∫x:ℝ,q x):=add_le_add_right (setIntegral_le_integral qi (Eventually.of_forall (fun _=>sq_nonneg _))) _
      _=_:=by rw [show (∫x:ℝ,q x)=(∫x:ℝ,(g x)^2) from integral_sub_right_eq_self (fun x:ℝ=>(g x)^2) u]

theorem everyScaleDistant(K f:ℝ→ℝ)(km:Measurable K)(ki:Integrable K)(kn:∀v,0≤K v)(fm:Measurable f)
 {C r l:ℝ}(hr:0≤r)(cn:0≤C)(lp:0<l)
 (fi:∀ x,Integrable (fun t=>l*K (l*(x-t))*f t))
 (h:∀u:ℝ, IntegrableOn (fun x:ℝ=>|f (x-u)|) (Icc (-r) r) ∧ (∫x in Icc (-r) r,|f (x-u)|)≤C):
 let X:=Icc (-r) r;let D:={t:ℝ|r+1< |t|};let T:=fun x:ℝ=>∫t in D,l*K (l*(x-t))*f t
 IntegrableOn T X ∧ (∫x in X,|T x|)≤ (fun L : ℝ => ∫ v in {y : ℝ | L ≤ |y|}, K v) l*C:=by
 intro X D T
 let S:={u:ℝ|1≤|u|};let J:=S.indicator (fun u:ℝ=>l*K (l*u))
 have sm:MeasurableSet S:=measurableSet_le measurable_const continuous_abs.measurable
 have xm:MeasurableSet X:=measurableSet_Icc
 have dm:MeasurableSet D:=measurableSet_lt measurable_const continuous_abs.measurable
 have jm:Measurable J:=(measurable_const.mul (km.comp (measurable_const.mul measurable_id))).indicator sm
 have jn(u:ℝ):0≤J u:=by by_cases hu:u∈S <;> simp [J,hu,mul_nonneg lp.le (kn _)]
 have ju(u:ℝ):J u≤l*K (l*u):=by by_cases hu:u∈S <;> simp [J,hu,mul_nonneg lp.le (kn _)]
 have jk:=kernelCutMass K ki lp
 have y:=uniformBoxYoung J f jm jk.1 jn fm cn h
 have tm:Measurable T:=by
  have sm':Measurable (fun z:ℝ×ℝ=>l*K (l*(z.1-z.2))*f z.2):=by fun_prop
  exact (sm'.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict D)).measurable
 have bd(x:ℝ)(hx:x∈X):|T x|≤∫u:ℝ,J u*|f (x-u)|:=by
  let G:=fun t:ℝ=>J (x-t)*|f t|
  have gi:Integrable G:=by
   apply (fi x).abs.mono' (by dsimp only [G];fun_prop)
   filter_upwards with t
   simp only [G,Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (jn _),abs_of_nonneg lp.le,abs_of_nonneg (kn _)]
   exact mul_le_mul_of_nonneg_right (ju _) (abs_nonneg _)
  have cut(t:ℝ)(ht:t∈D):l*K (l*(x-t))*|f t|=G t:=by
   have far:= (distantWeight r x t hr (abs_le.mpr hx) ht).1
   dsimp only [G,J];rw [indicator_of_mem (show x-t∈S from far)]
  calc |T x|≤∫t in D,l*K (l*(x-t))*|f t|:=by
        simpa only [T,Real.norm_eq_abs,abs_mul,abs_of_nonneg lp.le,abs_of_nonneg (kn _)] using norm_integral_le_integral_norm (μ:=volume.restrict D) (fun t=>l*K (l*(x-t))*f t)
       _=∫t in D,G t:=setIntegral_congr_fun dm cut
       _≤∫t:ℝ,G t:=setIntegral_le_integral gi (Eventually.of_forall (fun t=>mul_nonneg (jn _) (abs_nonneg _)))
       _=_:=by rw [←integral_sub_left_eq_self G volume x];simp only [G,sub_sub_cancel]
 have ti:IntegrableOn T X:=by
  apply y.1.mono' tm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) xm] with x hx using bd x hx
 refine ⟨ti,(setIntegral_mono_on ti.abs y.1 xm bd).trans ?_⟩
 have je:(∫u:ℝ,J u)=(fun L : ℝ => ∫ v in {y : ℝ | L ≤ |y|}, K v) l:=jk.2
 exact y.2.trans_eq (congrArg (fun z:ℝ=>z*C) je)

theorem integerTail(K f:ℝ→ℝ)(km:Measurable K)(ki:Integrable K)(kn:∀v,0≤K v)(fm:Measurable f)
 {C r:ℝ}(hr:0≤r)(cn:0≤C)
 (fi:∀l:ℝ,0<l→∀x:ℝ,Integrable (fun t=>l*K (l*(x-t))*f t))
 (h:∀u:ℝ,IntegrableOn (fun x:ℝ=>|f (x-u)|) (Icc (-r) r) ∧ (∫x in Icc (-r) r,|f (x-u)|)≤C):
 TendstoInMeasure (volume.restrict (Icc (-r) r))
  (fun (n:ℕ) (x:ℝ)=>∫t in (Icc (-(r+1)) (r+1))ᶜ,((n:ℝ)+1)*K (((n:ℝ)+1)*(x-t))*f t) atTop (fun _=>0):=by
 let X:=Icc (-r) r;let D:={t:ℝ|r+1< |t|};let N:=fun n:ℕ=>(n:ℝ)+1
 let T:=fun n:ℕ=>fun x:ℝ=>∫t in D,N n*K (N n*(x-t))*f t
 have dm:D=(Icc (-(r+1)) (r+1))ᶜ:=by ext t;simp only [D,mem_compl_iff,mem_Icc,mem_setOf_eq,←abs_le,not_le]
 have np(n:ℕ):0<N n:=by dsimp only [N];positivity
 have up:Tendsto N atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
 have p(n:ℕ):IntegrableOn (T n) X ∧ (∫x in X,|T n x|)≤ (fun L : ℝ => ∫ v in {y : ℝ | L ≤ |y|}, K v) (N n)*C:=everyScaleDistant K f km ki kn fm hr cn (np n) (fi _ (np n)) h
 have v:Tendsto (fun n=>∫x in X,|T n x|) atTop (𝓝 0):=by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun n=>integral_nonneg (fun _=>abs_nonneg _)) (fun n=>(p n).2)
  simpa only [zero_mul,Function.comp_apply] using ((massVanish K km ki).comp up).mul_const C
 rw [←dm]
 change TendstoInMeasure (volume.restrict X) T atTop (0:ℝ→ℝ)
 apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) (by norm_num) (fun n=>(p n).1.aestronglyMeasurable) aestronglyMeasurable_zero
 simp only [sub_zero,eLpNorm_one_eq_lintegral_enorm]
 have e(n:ℕ): ∫⁻x in X,‖T n x‖ₑ=ENNReal.ofReal (∫x in X,|T n x|):=
  (ofReal_integral_norm_eq_lintegral_enorm (p n).1).symm
 simp_rw [e];simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp v

theorem boxLocal(f:ℝ→ℝ)(h:∀n:ℕ,IntegrableOn f (Icc (-(n:ℝ)) (n:ℝ))):LocallyIntegrable f volume:=by
 apply locallyIntegrable_iff.mpr;intro S hS
 obtain ⟨B,hb⟩:=hS.isBounded.exists_norm_le
 obtain ⟨n,hn⟩:=exists_nat_ge B
 apply (h n).mono_set;intro x hx
 exact abs_le.mp ((hb x hx).trans hn)

theorem tailsFromIdentification(K f g:ℝ→ℝ)(km:Measurable K)(ki:Integrable K)(kn:∀v,0≤K v)(fm:Measurable f)
 (hi:∀l:ℝ,0<l→∀x:ℝ,Integrable (fun t=>l*K (l*(x-t))*f t))(g2:MemLp g 2 volume)(eq:f=ᵐ[volume]g)
 (r:ℕ):
 TendstoInMeasure (volume.restrict (Icc (-(r:ℝ)) (r:ℝ)))
  (fun (n:ℕ) (x:ℝ)=>∫t in (Icc (-((r:ℝ)+1)) ((r:ℝ)+1))ᶜ,((n:ℝ)+1)*K (((n:ℝ)+1)*(x-t))*f t) atTop (fun _=>0):=by
 have f2:MemLp f 2 volume:=g2.ae_eq eq.symm
 let C:=volume.real (Icc (-(r:ℝ)) (r:ℝ))+(∫x:ℝ,(f x)^2)
 have cn:0≤C:=add_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun _=>sq_nonneg _))
 exact integerTail K f km ki kn fm (by positivity) cn hi (fun u=>l2ShiftBox f fm f2 u r)

theorem dilationCentered(d:ℝ→ℝ)(loc:LocallyIntegrable d volume){a:ℝ}(ap:0<a)(ao:a≠1)
 (de:(fun x:ℝ=>d (a*x))=ᵐ[volume]d):
 ∃C:ℝ,0≤C ∧ ∀R:ℝ,1≤R→IntegrableOn (fun x:ℝ=>|d x|) (Icc (-R) R) ∧ (∫x in Icc (-R) R,|d x|)≤C*R:=by
 let w:=fun t:ℝ=>|d t|;let M:=fun R:ℝ=>∫t in (-R)..R,w t
 have ii(y z:ℝ):IntervalIntegrable w volume y z:=(intervalIntegrable_iff').2 (loc.integrableOn_isCompact isCompact_uIcc).abs
 have sc(R:ℝ):M (a*R)=a*M R:=by
  change (∫t in (-(a*R))..(a*R),w t)=a*∫t in (-R)..R,w t
  rw [←mul_neg,←intervalIntegral.smul_integral_comp_mul_left,smul_eq_mul]
  congr 1;apply intervalIntegral.integral_congr_ae;filter_upwards [de] with t ht;intro _;exact congrArg abs ht
 let H:=fun y:ℝ=>∫t in (0:ℝ)..y,w t
 have hc:Continuous H:=intervalIntegral.continuous_primitive ii 0
 have me:M=fun R:ℝ=>H R-H (-R):=by
  funext R;apply eq_sub_of_add_eq';exact intervalIntegral.integral_add_adjacent_intervals (ii 0 (-R)) (ii (-R) R)
 have mc:Continuous M:=by rw [me];exact hc.sub (hc.comp continuous_neg)
 let G:=fun s:ℝ=>M (Real.exp s)/Real.exp s
 have gc:Continuous G:=(mc.comp Real.continuous_exp).div Real.continuous_exp (fun _=>Real.exp_ne_zero _)
 have per:Function.Periodic G (Real.log a):=by
  intro s;dsimp only [G];rw [Real.exp_add,Real.exp_log ap,mul_comm (Real.exp s) a,sc];field_simp
 obtain ⟨C,B⟩:=(per.isBounded_of_continuous (Real.log_ne_zero_of_pos_of_ne_one ap ao) gc).exists_norm_le
 refine ⟨|C|,abs_nonneg _,?_⟩
 intro R hR;have rp:0<R:=by linarith
 refine ⟨(loc.integrableOn_isCompact isCompact_Icc).abs,?_⟩
 rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -R≤R)]
 apply (div_le_iff₀ rp).mp
 have b:|G (Real.log R)|≤C:=B _ (mem_range_self _)
 dsimp only [G] at b;rw [Real.exp_log rp] at b
 exact (le_abs_self (M R/R)).trans (b.trans (le_abs_self C))

theorem subLimits(F H:ℝ→ℝ→ℝ)(g k:ℝ→ℝ)(hm:∀l,AEStronglyMeasurable (H l) volume)(km:AEStronglyMeasurable k volume)
 (limF:Tendsto (fun l:ℝ=>∫⁻x:ℝ,ENNReal.ofReal ((F l x-g x)^2)) atTop (𝓝 0))
 (limH:Tendsto (fun l:ℝ=>∫⁻x:ℝ,ENNReal.ofReal ((H l x-k x)^2)) atTop (𝓝 0)):
 Tendsto (fun l:ℝ=>∫⁻x:ℝ,ENNReal.ofReal (((F l x-H l x)-(g x-k x))^2)) atTop (𝓝 0):=by
 let A:=fun l x:ℝ=>ENNReal.ofReal ((F l x-g x)^2);let B:=fun l x:ℝ=>ENNReal.ofReal ((H l x-k x)^2)
 have bm(l:ℝ):AEMeasurable (B l) volume:=ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable (((hm l).sub km).aemeasurable.pow_const 2)
 have norm(l x:ℝ):ENNReal.ofReal (((F l x-H l x)-(g x-k x))^2)≤2*(A l x+B l x):=by
  have sq:((F l x-H l x)-(g x-k x))^2≤2*((F l x-g x)^2+(H l x-k x)^2):=by nlinarith only [sq_nonneg ((F l x-g x)+(H l x-k x))]
  apply (ENNReal.ofReal_le_ofReal sq).trans_eq
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)];norm_num [A,B]
 have lim:Tendsto (fun l=>2*((∫⁻x:ℝ,A l x)+(∫⁻x:ℝ,B l x))) atTop (𝓝 0):=by
  simpa only [add_zero,mul_zero] using ENNReal.Tendsto.const_mul (a:=(2:ℝ≥0∞)) (limF.add limH) (Or.inr (by norm_num))
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _=>show (0:ℝ≥0∞)≤_ from bot_le) _
 intro l;apply (lintegral_mono (norm l)).trans_eq
 rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_right' _ (bm l)]

theorem dilationConv(K f:ℝ→ℝ){a l:ℝ}(ap:0<a)(x:ℝ)
 (hi:Integrable (fun z:ℝ=>(l/a)*K ((l/a)*(a*x-z))*f z)):
 Integrable (fun t:ℝ=>l*K (l*(x-t))*f (a*t)) ∧
 (∫t:ℝ,l*K (l*(x-t))*f (a*t))=∫z:ℝ,(l/a)*K ((l/a)*(a*x-z))*f z:=by
 let B:=fun z:ℝ=>(l/a)*K ((l/a)*(a*x-z))*f z
 have id(t:ℝ):l*K (l*(x-t))*f (a*t)=a*B (a*t):=by
  dsimp only [B];rw [show l/a*(a*x-a*t)=l*(x-t) by field_simp <;> ring];field_simp
 have b:Integrable (fun t:ℝ=>B (a*t)):=(integrable_comp_mul_left_iff B ap.ne').2 hi
 simp_rw [id];refine ⟨b.const_mul a,?_⟩
 rw [integral_const_mul,Measure.integral_comp_mul_left B a,abs_of_nonneg (inv_nonneg.mpr ap.le),smul_eq_mul,←mul_assoc,mul_inv_cancel₀ ap.ne',one_mul]

theorem centeredL2(g:ℝ→ℝ)(g2:MemLp g 2 volume):(fun u : ℝ → ℝ => ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → IntegrableOn (fun t : ℝ => |u t|) (Icc (-R) R) ∧ (∫ t in Icc (-R) R, |u t|) ≤ C * R) g:=by
 let W:=∫x:ℝ,(g x)^2
 have wn:0≤W:=integral_nonneg (fun _=>sq_nonneg _)
 have qi:Integrable (fun x:ℝ=>(g x)^2):=(memLp_two_iff_integrable_sq g2.1).mp g2
 refine ⟨2+W,by linarith,?_⟩;intro R hr
 let X:=Icc (-R) R
 have ci:IntegrableOn (fun _:ℝ=>(1:ℝ)) X:=integrableOn_const (C:=(1:ℝ)) measure_Icc_lt_top.ne
 have ai:IntegrableOn (fun t:ℝ=>|g t|) X:=((g2.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc).abs
 refine ⟨ai,?_⟩
 calc _≤∫t in X,1+(g t)^2:=by
        apply integral_mono ai (ci.add qi.integrableOn);intro t
        change |g t|≤1+(g t)^2
        nlinarith only [sq_nonneg (|g t|-1),sq_abs (g t),abs_nonneg (g t)]
      _=2*R+(∫t in X,(g t)^2):=by
        rw [integral_add ci qi.integrableOn,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Icc_of_le (by linarith : -R≤R)];ring
      _≤2*R+W:=add_le_add_right (setIntegral_le_integral qi (Eventually.of_forall (fun t=>sq_nonneg _))) _
      _≤(2+W)*R:=by nlinarith only [mul_nonneg wn (sub_nonneg.mpr hr)]

theorem periodicCentered(d:ℝ→ℝ)(loc:LocallyIntegrable d volume){h:ℝ}(hn:h≠0)
 (per:(fun x:ℝ=>d (x+h))=ᵐ[volume]d):(fun u : ℝ → ℝ => ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → IntegrableOn (fun t : ℝ => |u t|) (Icc (-R) R) ∧ (∫ t in Icc (-R) R, |u t|) ≤ C * R) d:=by
 let w:=fun t:ℝ=>|d t|
 let P:=fun z:ℝ=>∫t in (0:ℝ)..z,w t
 have ii(y z:ℝ):IntervalIntegrable w volume y z:=(intervalIntegrable_iff').2 (loc.integrableOn_isCompact isCompact_uIcc).abs
 have pc:Continuous P:=intervalIntegral.continuous_primitive ii 0
 have step(z:ℝ):P (z+h)=P z+P h:=by
  have move:(∫t in h..(z+h),w t)=P z:=by
   rw [show (∫t in h..(z+h),w t)=(∫t in (0:ℝ)..z,w (t+h)) by
    rw [intervalIntegral.integral_comp_add_right];simp]
   apply intervalIntegral.integral_congr_ae;filter_upwards [per] with t ht;intro _;exact congrArg abs ht
  change (∫t in (0:ℝ)..(z+h),w t)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals (ii 0 h) (ii h (z+h)),move];ring
 let a:=P h/h
 let Q:=fun z:ℝ=>P z-a*z
 have qc:Continuous Q:=pc.sub (continuous_const.mul continuous_id)
 have qp:Function.Periodic Q h:=by
  intro z;dsimp only [Q];rw [step];dsimp only [a];field_simp;ring
 obtain ⟨B,hB⟩:=(qp.isBounded_of_continuous hn qc).exists_norm_le
 refine ⟨2*(|a|+|B|),by positivity,?_⟩;intro R hR
 refine ⟨(loc.integrableOn_isCompact isCompact_Icc).abs,?_⟩
 rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -R≤R)]
 have eq:(∫t in (-R)..R,w t)=P R-P (-R):=by
  apply eq_sub_of_add_eq';exact intervalIntegral.integral_add_adjacent_intervals (ii 0 (-R)) (ii (-R) R)
 change (∫t in (-R)..R,w t)≤_
 rw [eq]
 have b(x:ℝ):|Q x|≤|B|:=(hB _ (mem_range_self _)).trans (le_abs_self B)
 have u:Q R≤|B|:=(le_abs_self _).trans (b _)
 have v:-|B|≤Q (-R):=le_trans (neg_le_neg (b _)) (neg_abs_le _)
 dsimp only [Q] at u v
 nlinarith only [u,v,mul_nonneg (abs_nonneg B) (sub_nonneg.mpr hR),mul_nonneg (sub_nonneg.mpr (le_abs_self a)) (show 0≤R by linarith)]

theorem shiftLocal(f:ℝ→ℝ)(fl:LocallyIntegrable f volume)(h:ℝ):LocallyIntegrable (fun t=>f (t+h)) volume:=by
 apply boxLocal;intro n
 let a:=-(n:ℝ);let b:=(n:ℝ)
 have ni:IntervalIntegrable f volume (a+h) (b+h):=(intervalIntegrable_iff').2 (fl.integrableOn_isCompact isCompact_uIcc)
 have v:=ni.comp_add_right h
 have bi:IntervalIntegrable (fun t:ℝ=>f (t+h)) volume a b:=by simpa only [add_sub_cancel_right] using v
 exact (intervalIntegrable_iff_integrableOn_Icc_of_le (show a≤b by dsimp only [a,b];linarith [Nat.cast_nonneg (α:=ℝ) n])).mp bi

theorem shiftCentered(d:ℝ→ℝ)(fl:LocallyIntegrable d volume)(cd:(fun u : ℝ → ℝ => ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → IntegrableOn (fun t : ℝ => |u t|) (Icc (-R) R) ∧ (∫ t in Icc (-R) R, |u t|) ≤ C * R) d)(h:ℝ):(fun u : ℝ → ℝ => ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → IntegrableOn (fun t : ℝ => |u t|) (Icc (-R) R) ∧ (∫ t in Icc (-R) R, |u t|) ≤ C * R) (fun t=>d (t+h)):=by
 obtain ⟨C,cn,b⟩:=cd
 let L:=1+|h|
 have lp:1≤L:=by dsimp only [L];linarith [abs_nonneg h]
 refine ⟨C*L,mul_nonneg cn (by linarith),?_⟩
 intro R hR
 have hRL:1≤L*R:=le_trans hR (le_mul_of_one_le_left (by linarith) lp)
 have hrr:0≤R:=by linarith
 have fs:LocallyIntegrable (fun t=>d (t+h)) volume:=shiftLocal d fl h
 refine ⟨(fs.integrableOn_isCompact isCompact_Icc).abs,?_⟩
 have inv:(∫t in Icc (-R) R,|d (t+h)|)=(∫t in Icc (-R+h) (R+h),|d t|):=by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -R≤R),intervalIntegral.integral_comp_add_right (fun x:ℝ=>|d x|) h,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -R+h≤R+h)]
 rw [inv]
 have ab:|h|≤|h| * R:=le_mul_of_one_le_right (abs_nonneg _) hR
 have sub:Icc (-R+h) (R+h)⊆Icc (-(L*R)) (L*R):=by
  apply Icc_subset_Icc <;> dsimp only [L] <;> nlinarith only [ab,neg_abs_le h,le_abs_self h]
 exact (setIntegral_mono_set (b _ hRL).1 (Eventually.of_forall (fun t=>abs_nonneg _)) (Eventually.of_forall (fun _ hx=>sub hx))).trans ((b _ hRL).2.trans_eq (by ring))

theorem affineCentered(d:ℝ→ℝ)(dl:LocallyIntegrable d volume){a h:ℝ}(ap:0<a)(notid:a≠1 ∨ h≠0)
 (per:(fun t=>d (a*t+h))=ᵐ[volume]d):(fun u : ℝ → ℝ => ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → IntegrableOn (fun t : ℝ => |u t|) (Icc (-R) R) ∧ (∫ t in Icc (-R) R, |u t|) ≤ C * R) d:=by
 by_cases ao:a=1
 · subst a;exact periodicCentered d dl (notid.resolve_left (by simp)) (by simpa only [one_mul] using per)
 let c:=h/(1-a)
 let e:=fun x:ℝ=>d (x+c)
 have eq(x:ℝ):a*(x+c)+h=a*x+c:=by dsimp only [c];field_simp [sub_ne_zero.mpr (Ne.symm ao)];ring
 have ep:(fun x:ℝ=>e (a*x))=ᵐ[volume]e:=by
  have gp:=(measurePreserving_add_right volume c).quasiMeasurePreserving.ae_eq_comp per
  filter_upwards [gp] with x hx
  change d (a*(x+c)+h)=d (x+c) at hx
  simpa only [e,eq] using hx
 have el:LocallyIntegrable e volume:=shiftLocal d dl c
 have ce:(fun u : ℝ → ℝ => ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → IntegrableOn (fun t : ℝ => |u t|) (Icc (-R) R) ∧ (∫ t in Icc (-R) R, |u t|) ≤ C * R) e:=dilationCentered e el ap ao ep
 have back:=shiftCentered e el ce (-c)
 simpa only [e,add_assoc,neg_add_cancel,add_zero] using back

theorem dataSub (K f g h k : ℝ → ℝ) (km : Measurable K):
 let D := fun (u v : ℝ → ℝ) =>
    Measurable u ∧ LocallyIntegrable u volume ∧
    (∀ l : ℝ, 0 < l → ∀ x : ℝ, Integrable (fun t => l * K (l * (x - t)) * u t)) ∧
    MemLp v 2 volume ∧ Tendsto (fun l : ℝ =>
      ∫⁻ x : ℝ, ENNReal.ofReal (((∫ t : ℝ, l * K (l * (x - t)) * u t) - v x) ^ 2)) atTop (𝓝 0)
 D f g → D h k → D (f-h) (g-k) := by
 intro D d e
 let F:=fun l x:ℝ=>∫t:ℝ,l*K (l*(x-t))*f t;let H:=fun l x:ℝ=>∫t:ℝ,l*K (l*(x-t))*h t
 have hm(l:ℝ):AEStronglyMeasurable (H l) volume:=by
  have hme:=e.1;have sm:Measurable (fun z:ℝ×ℝ=>l*K (l*(z.1-z.2))*h z.2):=by fun_prop
  exact sm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
 have sp(l x t:ℝ):l*K (l*(x-t))*(f t-h t)=l*K (l*(x-t))*f t-l*K (l*(x-t))*h t:=mul_sub _ _ _
 refine ⟨d.1.sub e.1,d.2.1.sub e.2.1,?_,d.2.2.2.1.sub e.2.2.2.1,?_⟩
 · intro l lp x
   change Integrable (fun t:ℝ=>l*K (l*(x-t))*(f t-h t))
   simp_rw [sp];exact (d.2.2.1 l lp x).sub (e.2.2.1 l lp x)
 · apply (subLimits F H g k hm e.2.2.2.1.1 d.2.2.2.2 e.2.2.2.2).congr'
   filter_upwards [eventually_gt_atTop (0:ℝ)] with l lp
   apply lintegral_congr;intro x
   simp only [Pi.sub_apply,F,H];simp_rw [sp];rw [integral_sub (d.2.2.1 l lp x) (e.2.2.1 l lp x)]

theorem dilationData (K f g : ℝ → ℝ) (km : Measurable K):
 let D := fun (u v : ℝ → ℝ) =>
    Measurable u ∧ LocallyIntegrable u volume ∧
    (∀ l : ℝ, 0 < l → ∀ x : ℝ, Integrable (fun t => l * K (l * (x - t)) * u t)) ∧
    MemLp v 2 volume ∧ Tendsto (fun l : ℝ =>
      ∫⁻ x : ℝ, ENNReal.ofReal (((∫ t : ℝ, l * K (l * (x - t)) * u t) - v x) ^ 2)) atTop (𝓝 0)
 D f g → ∀ {a : ℝ}, 0 < a → D (fun t => f (a*t)) (fun x => g (a*x)) := by
 intro D d a ap
 let e:=MeasurableEquiv.mulLeft₀ a ap.ne'
 have mp:Measure.map e volume=ENNReal.ofReal |a⁻¹| • volume:=Real.map_volume_mul_left ap.ne'
 have gs:MemLp (fun x=>g (a*x)) 2 volume:=by
  apply e.memLp_map_measure_iff.mp;rw [mp];exact d.2.2.2.1.smul_measure ENNReal.ofReal_ne_top
 have lf:LocallyIntegrable (fun t=>f (a*t)) volume:=by
  apply boxLocal;intro n
  let u:=-(n:ℝ);let v:=(n:ℝ)
  have ni:IntervalIntegrable f volume (a*u) (a*v):=(intervalIntegrable_iff').2 (d.2.1.integrableOn_isCompact isCompact_uIcc)
  have z:=ni.comp_mul_left (c:=a)
  have z':IntervalIntegrable (fun t=>f (a*t)) volume u v:=by simpa only [mul_div_cancel_left₀ _ ap.ne'] using z
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (show u≤v by dsimp only [u,v];linarith [Nat.cast_nonneg (α:=ℝ) n])).mp z'
 have q(l:ℝ)(lp:0<l)(x:ℝ):=dilationConv K f ap x (d.2.2.1 (l/a) (div_pos lp ap) (a*x))
 refine ⟨d.1.comp (measurable_const.mul measurable_id),lf,fun l lp x=>(q l lp x).1,gs,?_⟩
 let P:=fun l x:ℝ=>ENNReal.ofReal (((∫t:ℝ,l*K (l*(x-t))*f t)-g x)^2)
 have norm(l:ℝ): (∫⁻x:ℝ,P (l/a) (a*x))=ENNReal.ofReal |a⁻¹| * (∫⁻x:ℝ,P (l/a) x):=by
  change (∫⁻x:ℝ,P (l/a) (e x))=_
  rw [←lintegral_map_equiv,mp,lintegral_smul_measure] <;> rfl
 have up:Tendsto (fun l:ℝ=>l/a) atTop atTop:=(tendsto_div_const_atTop_of_pos ap).2 tendsto_id
 have scaled:=ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal |a⁻¹|) (d.2.2.2.2.comp up) (Or.inr ENNReal.ofReal_ne_top)
 apply (show Tendsto (fun l=>ENNReal.ofReal |a⁻¹| * (∫⁻x:ℝ,P (l/a) x)) atTop (𝓝 0) by simpa only [Function.comp_def,mul_zero,P] using scaled).congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with l lp
 rw [←norm l];apply lintegral_congr;intro x
 dsimp only [P];rw [(q l lp x).2]

theorem translateData (K f g : ℝ → ℝ) (km : Measurable K):
 let D := fun (u v : ℝ → ℝ) =>
    Measurable u ∧ LocallyIntegrable u volume ∧
    (∀ l : ℝ, 0 < l → ∀ x : ℝ, Integrable (fun t => l * K (l * (x - t)) * u t)) ∧
    MemLp v 2 volume ∧ Tendsto (fun l : ℝ =>
      ∫⁻ x : ℝ, ENNReal.ofReal (((∫ t : ℝ, l * K (l * (x - t)) * u t) - v x) ^ 2)) atTop (𝓝 0)
 D f g → ∀ h : ℝ, D (fun t => f (t+h)) (fun x => g (x+h)) := by
 intro D d h
 let A:=fun l x t:ℝ=>l*K (l*(x-t))*f t
 have val(l x t:ℝ):l*K (l*(x-t))*f (t+h)=A l (x+h) (t+h):=by
  dsimp only [A];rw [show x+h-(t+h)=x-t by ring]
 refine ⟨d.1.comp (measurable_id.add measurable_const),shiftLocal f d.2.1 h,?_,d.2.2.2.1.comp_measurePreserving (measurePreserving_add_right volume h),?_⟩
 · intro l lp x
   simp_rw [val];exact (d.2.2.1 l lp (x+h)).comp_add_right h
 · apply d.2.2.2.2.congr
   intro l
   let T:=fun x:ℝ=>ENNReal.ofReal (((∫t:ℝ,A l x t)-g x)^2)
   change (∫⁻x:ℝ,T x)=_
   rw [←lintegral_add_right_eq_self T h]
   apply lintegral_congr;intro x
   dsimp only [T];simp_rw [val,integral_add_right_eq_self]

theorem affineDifferenceData (K f g : ℝ → ℝ) (km : Measurable K):
 let D := fun (u v : ℝ → ℝ) =>
    Measurable u ∧ LocallyIntegrable u volume ∧
    (∀ l : ℝ, 0 < l → ∀ x : ℝ, Integrable (fun t => l * K (l * (x - t)) * u t)) ∧
    MemLp v 2 volume ∧ Tendsto (fun l : ℝ =>
      ∫⁻ x : ℝ, ENNReal.ofReal (((∫ t : ℝ, l * K (l * (x - t)) * u t) - v x) ^ 2)) atTop (𝓝 0)
 D f g → ∀ {a h : ℝ}, 0 < a → D (fun x=>f (a*x+h)-f x) (fun x=>g (a*x+h)-g x) := by
 intro D d a h ap
 exact dataSub K _ _ f g km (dilationData K _ _ km (translateData K f g km d h) ap) d

theorem affineWordDescent (K : ℝ → ℝ) (km : Measurable K):
 let D := fun (u v : ℝ → ℝ) =>
    Measurable u ∧ LocallyIntegrable u volume ∧
    (∀ l : ℝ, 0 < l → ∀ x : ℝ, Integrable (fun t => l * K (l * (x - t)) * u t)) ∧
    MemLp v 2 volume ∧ Tendsto (fun l : ℝ =>
      ∫⁻ x : ℝ, ENNReal.ofReal (((∫ t : ℝ, l * K (l * (x - t)) * u t) - v x) ^ 2)) atTop (𝓝 0)
 ∀ (base:∀u v:ℝ→ℝ,D u v→
  (∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∃C:ℝ,∀R:ℝ,1≤R→(∫x in Icc (-R) R,max (σ*u x) 0)≤C*R)→u=ᵐ[volume]v)
 (ls:List (ℝ×ℝ)){f g:ℝ→ℝ}(data:D f g)
 (val:∀p∈ls,0<p.1 ∧ (p.1≠1 ∨ p.2≠0)),
 let act:=fun (u:ℝ→ℝ)(p:ℝ×ℝ)(x:ℝ)=>u (p.1*x+p.2)-u x
 (∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∃C:ℝ,∀R:ℝ,1≤R→(∫x in Icc (-R) R,max (σ*(ls.foldl act f x)) 0)≤C*R)→f=ᵐ[volume]g := by
 intro D base ls f g data val
 intro act
 induction ls generalizing f g with
 | nil => exact base f g data
 | cons p ls ih =>
   have pv:=val p (by simp)
   intro admiss
   have eq:(act f p)=ᵐ[volume](act g p):=ih (affineDifferenceData K f g km data pv.1) (fun q hq=>val q (List.mem_cons_of_mem _ hq)) admiss
   let d:=fun x:ℝ=>f x-g x
   have per:(fun x=>d (p.1*x+p.2))=ᵐ[volume]d:=by
    filter_upwards [eq] with x hx;change f (p.1*x+p.2)-f x=g (p.1*x+p.2)-g x at hx;dsimp only [d];linarith
   obtain ⟨A,an,ab⟩:=affineCentered d (data.2.1.sub (data.2.2.2.1.locallyIntegrable (by norm_num))) pv.1 pv.2 per
   obtain ⟨B,bn,bb⟩:=centeredL2 g data.2.2.2.1
   apply base f g data
   refine ⟨1,Or.inl rfl,A+B,?_⟩;intro R hr
   simp only [one_mul]
   let X:=Icc (-R) R
   have fi:IntegrableOn f X:=data.2.1.integrableOn_isCompact isCompact_Icc
   have pp:IntegrableOn (fun x:ℝ=>max (f x) 0) X:=fi.pos_part
   calc _≤(∫x in X,|d x|+|g x|):=by
         apply integral_mono pp ((ab R hr).1.add (bb R hr).1);intro x
         change max (f x) 0≤|f x-g x|+|g x|
         apply max_le _ (add_nonneg (abs_nonneg _) (abs_nonneg _));exact (le_abs_self _).trans (by simpa only [sub_add_cancel] using abs_add_le (f x-g x) (g x))
        _=(∫x in X,|d x|)+(∫x in X,|g x|):=integral_add (ab R hr).1 (bb R hr).1
        _≤A*R+B*R:=add_le_add (ab R hr).2 (bb R hr).2
        _=(A+B)*R:=by ring


theorem main : H1 → H2 → OMA.R_mo_359854_R1.H2 := by
  intro oneSide growth K f g km kp ki normalized fm localBox allScales g2 strong r
  have fl := boxLocal f localBox
  obtain ⟨ms,valid,signBound⟩ :=
    growth K f g km kp ki normalized fm fl allScales g2 strong
  have identified : f =ᵐ[volume] g := by
    apply affineWordDescent K km _ ms ⟨fm,fl,allScales,g2,strong⟩ valid signBound
    intro u v d signed
    exact oneSide K u v km kp ki normalized d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 signed
  exact tailsFromIdentification K f g km ki (fun x => (kp x).le) fm allScales g2 identified r

end OMA.R_mo_359854_R1_H2_R1
