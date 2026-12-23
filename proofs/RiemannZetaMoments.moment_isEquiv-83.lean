import FormalConjectures.Paper.RiemannZetaMoments
import Mathlib
section
namespace OMA.aH
open Complex Filter Real Asymptotics MeasureTheory ArithmeticFunction
open scoped BigOperators Topology
private noncomputable def a4 (X:ℝ):ℝ:=
  ∑n∈Finset.Icc 1 ⌊X⌋₊,((ArithmeticFunction.sigma 0 n:ℕ):ℝ)^2/ (n:ℝ)
private noncomputable def dk (t:ℝ):ℂ:=
  ∑n∈Finset.Icc 1 ⌊t/ (2*Real.pi)⌋₊,
    ((ArithmeticFunction.sigma 0 n:ℕ):ℂ)* (n:ℂ)^ (-(1/2:ℂ)-Complex.I* (t:ℂ))
private noncomputable def ab (t:ℝ):ℂ:=
  dk t+
    (Complex.Gammaℝ (1/2-Complex.I* (t:ℂ))/
      Complex.Gammaℝ (1/2+Complex.I* (t:ℂ)))^2*star (dk t)
private lemma fC (X:ℝ):0≤a4 X:=
  Finset.sum_nonneg fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
private lemma gg:Monotone a4:=by
  intro x y b1
  unfold a4
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  intro n hn
  rw [Finset.mem_Icc] at hn⊢
  exact ⟨hn.1,hn.2.trans (Nat.floor_mono b1)⟩
private lemma f8 (a b:ℂ) {ε:ℝ} (hε:0<ε):
    |‖a‖ ^2- ‖b‖ ^2| ≤ε* ‖b‖ ^2+ (1+ε⁻¹)* ‖a-b‖ ^2:=by
  have h1:|‖a‖ - ‖b‖| ≤ ‖a-b‖ :=abs_norm_sub_norm_le a b
  have h2: ‖a‖ + ‖b‖ ≤2* ‖b‖ + ‖a-b‖ :=by
    have : ‖a‖ - ‖b‖ ≤ ‖a-b‖ :=le_trans (le_abs_self _) h1
    linarith
  have c0:|‖a‖ ^2- ‖b‖ ^2| ≤ ‖a-b‖ * (2* ‖b‖ + ‖a-b‖):=by
    have b2: ‖a‖ ^2- ‖b‖ ^2=(‖a‖ - ‖b‖)* (‖a‖ + ‖b‖):=by ring
    rw [b2,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
    exact mul_le_mul h1 h2 (add_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg (a-b))
  have b4:2* ‖a-b‖ * ‖b‖ ≤ε* ‖b‖ ^2+ε⁻¹* ‖a-b‖ ^2:=by
    have es:0≤ (Real.sqrt ε* ‖b‖ - (Real.sqrt ε)⁻¹* ‖a-b‖)^2:=sq_nonneg _
    have b1:Real.sqrt ε^2=ε:=Real.sq_sqrt hε.le
    have b3:Real.sqrt ε≠0:=(Real.sqrt_pos.mpr hε).ne'
    have e3: (Real.sqrt ε* ‖b‖ - (Real.sqrt ε)⁻¹* ‖a-b‖)^2=
        ε* ‖b‖ ^2+ε⁻¹* ‖a-b‖ ^2-2* ‖a-b‖ * ‖b‖ :=by
      calc (Real.sqrt ε* ‖b‖ - (Real.sqrt ε)⁻¹* ‖a-b‖)^2
          =Real.sqrt ε^2* ‖b‖ ^2+ (Real.sqrt ε)⁻¹^2* ‖a-b‖ ^2-
              2* (Real.sqrt ε* (Real.sqrt ε)⁻¹)* ‖a-b‖ * ‖b‖ :=by ring
        _=ε* ‖b‖ ^2+ε⁻¹* ‖a-b‖ ^2-2* ‖a-b‖ * ‖b‖ :=by
              rw [inv_pow,b1,mul_inv_cancel₀ b3];ring
    linarith
  nlinarith
private lemma cv {c:ℝ} (hc:0<c):
    Tendsto (fun T:ℝ=> (Real.log (c*T)/Real.log T)^4) atTop (𝓝 1):=by
  have h0:Tendsto (fun T:ℝ=>Real.log c/Real.log T) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h1:Tendsto (fun T:ℝ=>1+Real.log c/Real.log T) atTop (𝓝 (1+0)):=
    tendsto_const_nhds.add h0
  rw [add_zero] at h1
  have b4: (fun T:ℝ=>Real.log (c*T)/Real.log T)=ᶠ[atTop]
      (fun T:ℝ=>1+Real.log c/Real.log T):=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    have b1:0<T:=by linarith
    have b3:Real.log T≠0:=(Real.log_pos hT).ne'
    rw [Real.log_mul hc.ne' b1.ne',add_div,div_self b3]
    ring
  have b2:Tendsto (fun T:ℝ=>Real.log (c*T)/Real.log T) atTop (𝓝 1):=
    h1.congr' b4.symm
  simpa using b2.pow 4
private lemma ej
    (hQ:a4~[atTop] fun X:ℝ=> (1/ (4*Real.pi^2))*Real.log X^4):
    (fun T:ℝ=>∫t in (0:ℝ)..T,a4 (t/ (2*Real.pi)))~[atTop]
      fun T:ℝ=> (1/ (4*Real.pi^2))* (T*Real.log T^4):=by
  set c0:ℝ:=1/ (4*Real.pi^2)
  have b3:0<c0:=by positivity
  have b2: (0:ℝ)<2*Real.pi:=by positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  swap
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    have :0<Real.log T:=Real.log_pos hT
    positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ:ℝ:=min (1/2) (ε/4)
  have hK:0<δ:=lt_min (by norm_num) (by linarith)
  have ih:δ<1:=lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have jl:δ≤ε/4:=min_le_right _ _
  have h4:Tendsto (fun X:ℝ=>a4 X/ (c0*Real.log X^4)) atTop (𝓝 1):=by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp hQ
    filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
    have :0<Real.log X:=Real.log_pos hX
    positivity
  have hv:Tendsto (fun T:ℝ=>T/ (2*Real.pi)) atTop atTop:=
    Filter.Tendsto.atTop_div_const b2 tendsto_id
  have hz:Tendsto (fun T:ℝ=> (δ/ (2*Real.pi))*T) atTop atTop:=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id
  have hA:Tendsto (fun T:ℝ=>a4 (T/ (2*Real.pi))/ (c0*Real.log T^4))
      atTop (𝓝 1):=by
    have hcomp:=(h4.comp hv).mul (cv (c:=(2*Real.pi)⁻¹) (by positivity))
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (max 2 (4*Real.pi))] with T hT
    have h5:2<T:=lt_of_le_of_lt (le_max_left _ _) hT
    have h6:4*Real.pi<T:=lt_of_le_of_lt (le_max_right _ _) hT
    have e3:Real.log T≠0:=(Real.log_pos (by linarith)).ne'
    have hJ:Real.log (T/ (2*Real.pi))≠0:=
      (Real.log_pos (by rw [one_lt_div b2];linarith)).ne'
    have hmul: (2*Real.pi)⁻¹*T=T/ (2*Real.pi):=by ring
    dsimp [Function.comp_def]
    rw [hmul,div_pow]
    field_simp [b3.ne',e3,hJ]
  have hB:Tendsto (fun T:ℝ=> (1-δ)* (a4 ((δ/ (2*Real.pi))*T)/ (c0*Real.log T^4)))
      atTop (𝓝 (1-δ)):=by
    have hcomp:=(h4.comp hz).mul (cv (c:=δ/ (2*Real.pi)) (by positivity))
    rw [mul_one] at hcomp
    have h3:=hcomp.const_mul (1-δ)
    rw [mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (max 2 (4*Real.pi/δ))] with T hT
    have h5:2<T:=lt_of_le_of_lt (le_max_left _ _) hT
    have h6:4*Real.pi/δ<T:=lt_of_le_of_lt (le_max_right _ _) hT
    have e3:Real.log T≠0:=(Real.log_pos (by linarith)).ne'
    have hN:1< (δ/ (2*Real.pi))*T:=by
      have h1:4*Real.pi<T*δ:=(div_lt_iff₀ hK).mp h6
      have :2*Real.pi<δ*T:=by linarith
      calc (1:ℝ)=(2*Real.pi)/ (2*Real.pi):=(div_self b2.ne').symm
        _< (δ*T)/ (2*Real.pi):=div_lt_div_of_pos_right this b2
        _=(δ/ (2*Real.pi))*T:=by ring
    have hC:Real.log ((δ/ (2*Real.pi))*T)≠0:=(Real.log_pos hN).ne'
    dsimp [Function.comp_def]
    set L₁:=Real.log ((δ/ (2*Real.pi))*T)
    set L₂:=Real.log T
    set D₁:=a4 ((δ/ (2*Real.pi))*T)
    rw [div_pow]
    field_simp [b3.ne',e3,hC]
  have hF:∀ᶠ T:ℝ in atTop,
      a4 (T/ (2*Real.pi))/ (c0*Real.log T^4)<1+ε:=
    hA.eventually (Iio_mem_nhds (by linarith))
  have hH:∀ᶠ T:ℝ in atTop,
      1-ε< (1-δ)* (a4 ((δ/ (2*Real.pi))*T)/ (c0*Real.log T^4)):=
    hB.eventually (Ioi_mem_nhds (by linarith))
  have hh:=(hF.and hH).and (eventually_gt_atTop (2:ℝ))
  rw [Filter.eventually_atTop] at hh
  obtain ⟨T₀,hM⟩:=hh
  refine ⟨T₀,fun T hT=> ?_⟩
  obtain ⟨⟨jm,jn⟩,h5⟩:=hM T hT
  have b4:0<T:=by linarith
  have h0:0<Real.log T:=Real.log_pos (by linarith)
  have gn:0<c0* (T*Real.log T^4):=by positivity
  have b1:Monotone (fun t:ℝ=>a4 (t/ (2*Real.pi))):=fun a b hab=>
    gg (div_le_div_of_nonneg_right hab b2.le)
  have hr:IntervalIntegrable (fun t:ℝ=>a4 (t/ (2*Real.pi))) volume 0 T:=
    b1.intervalIntegrable
  have hu:IntervalIntegrable (fun t:ℝ=>a4 (t/ (2*Real.pi))) volume 0 (δ*T):=
    b1.intervalIntegrable
  have es:IntervalIntegrable (fun t:ℝ=>a4 (t/ (2*Real.pi))) volume (δ*T) T:=
    b1.intervalIntegrable
  have hn:∫t in (0:ℝ)..T,a4 (t/ (2*Real.pi))≤
      T*a4 (T/ (2*Real.pi)):=by
    calc ∫t in (0:ℝ)..T,a4 (t/ (2*Real.pi))
        ≤∫_t in (0:ℝ)..T,a4 (T/ (2*Real.pi)):=
          intervalIntegral.integral_mono_on b4.le hr intervalIntegrable_const
            fun t ht=>b1 ht.2
      _=T*a4 (T/ (2*Real.pi)):=by simp
  have hl: (1-δ)*T*a4 ((δ/ (2*Real.pi))*T)≤
      ∫t in (0:ℝ)..T,a4 (t/ (2*Real.pi)):=by
    have hZ: (∫t in (0:ℝ)..(δ*T),a4 (t/ (2*Real.pi)))+
        (∫t in (δ*T)..T,a4 (t/ (2*Real.pi)))=
        ∫t in (0:ℝ)..T,a4 (t/ (2*Real.pi)):=
      intervalIntegral.integral_add_adjacent_intervals hu es
    have hY:0≤∫t in (0:ℝ)..(δ*T),a4 (t/ (2*Real.pi)):=
      intervalIntegral.integral_nonneg (by positivity) fun t _=>fC _
    have hE:δ*T≤T:=by nlinarith
    have hV: (1-δ)*T*a4 ((δ/ (2*Real.pi))*T)≤
        ∫t in (δ*T)..T,a4 (t/ (2*Real.pi)):=by
      have hconst:∫_t in (δ*T)..T,a4 ((δ/ (2*Real.pi))*T)=
          (1-δ)*T*a4 ((δ/ (2*Real.pi))*T):=by
        rw [intervalIntegral.integral_const,smul_eq_mul]
        ring
      rw [←hconst]
      refine intervalIntegral.integral_mono_on hE intervalIntegrable_const es
        fun t ht=> ?_
      have hR: (δ/ (2*Real.pi))*T=(δ*T)/ (2*Real.pi):=by ring
      rw [hR]
      exact b1 ht.1
    linarith
  have hU: (∫t in (0:ℝ)..T,a4 (t/ (2*Real.pi)))/ (c0* (T*Real.log T^4))<1+ε:=by
    have h1: (∫t in (0:ℝ)..T,a4 (t/ (2*Real.pi)))/ (c0* (T*Real.log T^4))≤
        (T*a4 (T/ (2*Real.pi)))/ (c0* (T*Real.log T^4)):=
      div_le_div_of_nonneg_right hn gn.le
    have h2: (T*a4 (T/ (2*Real.pi)))/ (c0* (T*Real.log T^4))=
        a4 (T/ (2*Real.pi))/ (c0*Real.log T^4):=by
      field_simp [b4.ne',b3.ne',h0.ne']
    linarith
  have hS:1-ε<
      (∫t in (0:ℝ)..T,a4 (t/ (2*Real.pi)))/ (c0* (T*Real.log T^4)):=by
    have h1: ((1-δ)*T*a4 ((δ/ (2*Real.pi))*T))/ (c0* (T*Real.log T^4))≤
        (∫t in (0:ℝ)..T,a4 (t/ (2*Real.pi)))/ (c0* (T*Real.log T^4)):=
      div_le_div_of_nonneg_right hl gn.le
    have h2: ((1-δ)*T*a4 ((δ/ (2*Real.pi))*T))/ (c0* (T*Real.log T^4))=
        (1-δ)* (a4 ((δ/ (2*Real.pi))*T)/ (c0*Real.log T^4)):=by
      field_simp [b4.ne',b3.ne',h0.ne']
    linarith
  rw [Real.dist_eq,abs_lt]
  dsimp only [Pi.div_apply]
  exact ⟨by linarith,by linarith⟩
def H1:Prop:=
  let D:ℝ→ℂ:=fun t=>
    ∑n∈Finset.Icc 1 ⌊t/ (2*Real.pi)⌋₊,
      ((ArithmeticFunction.sigma 0 n:ℕ):ℂ)* (n:ℂ)^ (-(1/2:ℂ)-Complex.I* (t:ℂ))
  let M:ℝ→ℂ:=fun t=>
    D t+ (Complex.Gammaℝ (1/2-Complex.I* (t:ℂ))/
      Complex.Gammaℝ (1/2+Complex.I* (t:ℂ)))^2*star (D t)
  (∀T:ℝ,0≤T→IntervalIntegrable (fun t:ℝ=> ‖M t‖ ^2) volume 0 T)∧
  (∀T:ℝ,0≤T→
    IntervalIntegrable (fun t:ℝ=> ‖riemannZeta (1/2+Complex.I* (t:ℂ))^2-M t‖ ^2)
      volume 0 T)∧
  (fun T:ℝ=>∫t in (0:ℝ)..T, ‖riemannZeta (1/2+Complex.I* (t:ℂ))^2-M t‖ ^2)
    =o[atTop] fun T:ℝ=>T*Real.log T^4
def H2:Prop:=
  let D:ℝ→ℂ:=fun t=>
    ∑n∈Finset.Icc 1 ⌊t/ (2*Real.pi)⌋₊,
      ((ArithmeticFunction.sigma 0 n:ℕ):ℂ)* (n:ℂ)^ (-(1/2:ℂ)-Complex.I* (t:ℂ))
  let M:ℝ→ℂ:=fun t=>
    D t+ (Complex.Gammaℝ (1/2-Complex.I* (t:ℂ))/
      Complex.Gammaℝ (1/2+Complex.I* (t:ℂ)))^2*star (D t)
  (fun T:ℝ=>
    (∫t in (0:ℝ)..T, ‖M t‖ ^2)-
    2*∫t in (0:ℝ)..T,
      ∑n∈Finset.Icc 1 ⌊t/ (2*Real.pi)⌋₊,
        ((ArithmeticFunction.sigma 0 n:ℕ):ℝ)^2/ (n:ℝ))
    =o[atTop] fun T:ℝ=>T*Real.log T^4
def H3:Prop:=
  (fun X:ℝ=>∑n∈Finset.Icc 1 ⌊X⌋₊,((ArithmeticFunction.sigma 0 n:ℕ):ℝ)^2/ (n:ℝ))
    ~[atTop] fun X:ℝ=> (1/ (4*Real.pi^2))*Real.log X^4
theorem main:H1→H2→H3→type_of%@RiemannZetaMoments.moment_isEquiv₂:=by
  intro ⟨hA,hu,hB⟩ h2 h3
  set mainTerm:ℝ→ℝ:=fun T=> (1/ (2*Real.pi^2))* (T*Real.log T^4)
  have hn: (fun T:ℝ=>∫t in (0:ℝ)..T,a4 (t/ (2*Real.pi)))~[atTop]
      fun T:ℝ=> (1/ (4*Real.pi^2))* (T*Real.log T^4):=
    ej h3
  have c0: (fun T:ℝ=>2*∫t in (0:ℝ)..T,a4 (t/ (2*Real.pi)))~[atTop]
      mainTerm:=by
    have h:=(Asymptotics.IsEquivalent.refl (u:=fun _:ℝ=> (2:ℝ))).mul hn
    refine (h.congr_left (Filter.Eventually.of_forall fun _=>rfl)).congr_right
      (Filter.Eventually.of_forall fun T=> ?_)
    dsimp [mainTerm];ring
  have hv: (fun T:ℝ=>
      (∫t in (0:ℝ)..T, ‖ab t‖ ^2)-
      2*∫t in (0:ℝ)..T,a4 (t/ (2*Real.pi)))=o[atTop] mainTerm:=by
    have hconst: (fun T:ℝ=>T*Real.log T^4)=O[atTop] mainTerm:=by
      rw [Asymptotics.isBigO_iff]
      refine ⟨2*Real.pi^2,Filter.Eventually.of_forall fun T=> ?_⟩
      dsimp [mainTerm]
      rw [abs_mul (1/ (2*Real.pi^2)),
        abs_of_pos (show (0:ℝ)<1/ (2*Real.pi^2) by positivity)]
      field_simp [show (Real.pi:ℝ)≠0 by exact Real.pi_ne_zero]
      exact le_rfl
    exact h2.trans_isBigO hconst
  have b4: (fun T:ℝ=>∫t in (0:ℝ)..T, ‖ab t‖ ^2)~[atTop] mainTerm:=by
    rw [Asymptotics.IsEquivalent] at c0⊢
    have hK:=hv.add c0
    refine hK.congr_left fun T=> ?_
    dsimp only [Pi.sub_apply]
    ring
  have hl:Continuous (fun t:ℝ=> ‖riemannZeta (1/2+Complex.I* (t:ℂ))‖ ^4):=by
    have hH:Differentiable ℝ (fun t:ℝ=>riemannZeta (1/2+Complex.I* (t:ℂ))):=by
      intro t
      have hU: (1/2:ℂ)+Complex.I* (t:ℂ)≠1:=by
        intro heq
        have hV:=congrArg Complex.re heq
        simp at hV
      have hz:=(differentiableAt_riemannZeta hU).restrictScalars ℝ
      have hM:DifferentiableAt ℝ (fun u:ℝ=> (1/2:ℂ)+Complex.I* (u:ℂ)) t:=by
        fun_prop
      exact hz.comp t hM
    exact (hH.continuous.norm).pow 4
  have h6: (fun T:ℝ=>
      (∫t in (0:ℝ)..T, ‖riemannZeta (1/2+Complex.I* (t:ℂ))‖ ^4)-
      (∫t in (0:ℝ)..T, ‖ab t‖ ^2))=o[atTop] mainTerm:=by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have h0: (fun T:ℝ=>∫t in (0:ℝ)..T, ‖ab t‖ ^2)=O[atTop] mainTerm:=
      b4.isBigO
    rw [Asymptotics.isBigO_iff] at h0
    obtain ⟨C,hE⟩:=h0
    have hQ:0< max C 1:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let ε:ℝ:=c/ (2*max C 1)
    have hε:0<ε:=by positivity
    have hr: (fun T:ℝ=>∫t in (0:ℝ)..T,
        ‖riemannZeta (1/2+Complex.I* (t:ℂ))^2-ab t‖ ^2)=o[atTop] mainTerm:=by
      have hconst: (fun T:ℝ=>T*Real.log T^4)=O[atTop] mainTerm:=by
        rw [Asymptotics.isBigO_iff]
        refine ⟨2*Real.pi^2,Filter.Eventually.of_forall fun T=> ?_⟩
        dsimp [mainTerm]
        rw [abs_mul (1/ (2*Real.pi^2)),
          abs_of_pos (show (0:ℝ)<1/ (2*Real.pi^2) by positivity)]
        field_simp [show (Real.pi:ℝ)≠0 by exact Real.pi_ne_zero]
        exact le_rfl
      exact hB.trans_isBigO hconst
    have hh:=(Asymptotics.isLittleO_iff.mp hr) (show 0<c/ (2* (1+ε⁻¹)) by positivity)
    filter_upwards [hE,hh,eventually_gt_atTop (1:ℝ)] with T hR gn hS
    have b1:0≤T:=by linarith
    have b3:0< mainTerm T:=by
      dsimp [mainTerm]
      have :0<Real.log T:=Real.log_pos hS
      positivity
    have es:IntervalIntegrable (fun t:ℝ=> ‖riemannZeta (1/2+Complex.I* (t:ℂ))‖ ^4)
        volume 0 T:=hl.intervalIntegrable 0 T
    have b2:IntervalIntegrable (fun t:ℝ=> ‖ab t‖ ^2) volume 0 T:=
      hA T b1
    have e3:IntervalIntegrable
        (fun t:ℝ=> ‖riemannZeta (1/2+Complex.I* (t:ℂ))^2-ab t‖ ^2)
        volume 0 T:=hu T b1
    have ht: ‖(∫t in (0:ℝ)..T, ‖riemannZeta (1/2+Complex.I* (t:ℂ))‖ ^4)-
        (∫t in (0:ℝ)..T, ‖ab t‖ ^2)‖ ≤
        ε* (∫t in (0:ℝ)..T, ‖ab t‖ ^2)+
        (1+ε⁻¹)* (∫t in (0:ℝ)..T, ‖riemannZeta (1/2+Complex.I* (t:ℂ))^2-ab t‖ ^2):=by
      rw [←intervalIntegral.integral_sub es b2]
      have h1:‖∫t in (0:ℝ)..T,
          (‖riemannZeta (1/2+Complex.I* (t:ℂ))‖ ^4- ‖ab t‖ ^2)‖ ≤
          ∫t in (0:ℝ)..T,
            |‖riemannZeta (1/2+Complex.I* (t:ℂ))‖ ^4- ‖ab t‖ ^2| :=by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
          (f:=fun t:ℝ=> ‖riemannZeta (1/2+Complex.I* (t:ℂ))‖ ^4- ‖ab t‖ ^2) b1
      have h2:∫t in (0:ℝ)..T,
            |‖riemannZeta (1/2+Complex.I* (t:ℂ))‖ ^4- ‖ab t‖ ^2| ≤
          ∫t in (0:ℝ)..T,
            (ε* ‖ab t‖ ^2+
              (1+ε⁻¹)* ‖riemannZeta (1/2+Complex.I* (t:ℂ))^2-ab t‖ ^2):=by
        refine intervalIntegral.integral_mono_on b1 (es.sub b2).abs
          ((b2.const_mul ε).add (e3.const_mul (1+ε⁻¹))) fun t _=> ?_
        have hN: ‖riemannZeta (1/2+Complex.I* (t:ℂ))‖ ^4=
            ‖riemannZeta (1/2+Complex.I* (t:ℂ))^2‖ ^2:=by
          rw [norm_pow];ring
        rw [hN]
        exact f8 _ _ hε
      have h3:∫t in (0:ℝ)..T,
            (ε* ‖ab t‖ ^2+
              (1+ε⁻¹)* ‖riemannZeta (1/2+Complex.I* (t:ℂ))^2-ab t‖ ^2)=
          ε* (∫t in (0:ℝ)..T, ‖ab t‖ ^2)+
          (1+ε⁻¹)* (∫t in (0:ℝ)..T,
            ‖riemannZeta (1/2+Complex.I* (t:ℂ))^2-ab t‖ ^2):=by
        rw [intervalIntegral.integral_add (b2.const_mul ε) (e3.const_mul (1+ε⁻¹)),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
      linarith
    have hF:0≤∫t in (0:ℝ)..T, ‖ab t‖ ^2:=
      intervalIntegral.integral_nonneg b1 fun t _=>sq_nonneg _
    have hJ:0≤∫t in (0:ℝ)..T,
        ‖riemannZeta (1/2+Complex.I* (t:ℂ))^2-ab t‖ ^2:=
      intervalIntegral.integral_nonneg b1 fun t _=>sq_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg hF,Real.norm_eq_abs,abs_of_pos b3] at hR
    rw [Real.norm_eq_abs,abs_of_nonneg hJ,Real.norm_eq_abs,abs_of_pos b3] at gn
    simp only [Real.norm_eq_abs,abs_of_pos b3] at ht⊢
    have hX:ε* (∫t in (0:ℝ)..T, ‖ab t‖ ^2)≤ (c/2)*mainTerm T:=by
      have hZ:C≤ max C 1:=le_max_left _ _
      have h1:∫t in (0:ℝ)..T, ‖ab t‖ ^2≤ max C 1*mainTerm T:=by nlinarith
      calc ε* (∫t in (0:ℝ)..T, ‖ab t‖ ^2)
          ≤ε* (max C 1*mainTerm T):=mul_le_mul_of_nonneg_left h1 hε.le
        _=(c/2)*mainTerm T:=by dsimp [ε];field_simp [hQ.ne']
    have hY: (1+ε⁻¹)* (∫t in (0:ℝ)..T,
        ‖riemannZeta (1/2+Complex.I* (t:ℂ))^2-ab t‖ ^2)≤
        (c/2)*mainTerm T:=by
      have h4:0<1+ε⁻¹:=by positivity
      calc (1+ε⁻¹)* (∫t in (0:ℝ)..T,
              ‖riemannZeta (1/2+Complex.I* (t:ℂ))^2-ab t‖ ^2)
          ≤ (1+ε⁻¹)* (c/ (2* (1+ε⁻¹))*mainTerm T):=
            mul_le_mul_of_nonneg_left gn h4.le
        _=(c/2)*mainTerm T:=by field_simp [h4.ne']
    linarith
  have h5: (fun T:ℝ=>∫t in (0:ℝ)..T,
      ‖riemannZeta (1/2+Complex.I* (t:ℂ))‖ ^4)~[atTop] mainTerm:=by
    rw [Asymptotics.IsEquivalent] at b4⊢
    exact (h6.add b4).congr_left fun T=>by dsimp only [Pi.sub_apply];ring
  have hC:=h5.div (Asymptotics.IsEquivalent.refl (u:=fun T:ℝ=>T))
  refine (hC.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T _
    dsimp [RiemannZetaMoments.moment]
    ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    dsimp [mainTerm]
    field_simp [hT.ne']
end OMA.aH
end
section
namespace C1
open Complex Filter Real Asymptotics MeasureTheory ArithmeticFunction Finset Set
open scoped BigOperators Topology ComplexConjugate
private abbrev a0 (n:ℕ):ℝ:=((ArithmeticFunction.sigma 0 n:ℕ):ℝ)
private lemma ak (n:ℕ):0≤a0 n:=Nat.cast_nonneg _
private lemma aJ (n:ℕ):a0 n=(n.divisors.card:ℝ):=by
  simp [a0,ArithmeticFunction.sigma_apply]
private lemma aA (M:ℕ) (hM:1≤M):
    ∑k∈Finset.Icc 1 M,(1:ℝ)/ (k:ℝ)≤Real.log (M:ℝ)+1:=by
  induction M,hM using Nat.le_induction with
  | base=>simp
  | succ m hm ih=>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have b2: (0:ℝ)< (m:ℝ):=Nat.cast_pos.mpr (by omega)
    have b1: (0:ℝ)< ((m+1:ℕ):ℝ):=by positivity
    have c0: (1:ℝ)/ ((m+1:ℕ):ℝ)≤Real.log ((m+1:ℕ):ℝ)-Real.log (m:ℝ):=by
      have b3: (m:ℝ)/ ((m+1:ℕ):ℝ)≤Real.exp (-(1:ℝ)/ ((m+1:ℕ):ℝ)):=by
        have h1:=Real.add_one_le_exp (-(1:ℝ)/ ((m+1:ℕ):ℝ))
        have heq:-(1:ℝ)/ ((m+1:ℕ):ℝ)+1=(m:ℝ)/ ((m+1:ℕ):ℝ):=by
          push_cast;field_simp;ring
        linarith
      have b4:=Real.log_le_log (div_pos b2 b1) b3
      rw [Real.log_div b2.ne' b1.ne',Real.log_exp,neg_div] at b4
      linarith
    linarith
private lemma bb (M:ℕ):
    ∑k∈Finset.Icc 1 M,(1:ℝ)/ (k:ℝ)≤Real.log (max (M:ℝ) 1)+1:=by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have b1:max (M:ℝ) 1=(M:ℝ):=max_eq_left (by exact_mod_cast hM)
    rw [b1]
    exact aA M hM
private lemma bO (N:ℕ):
    ∑k∈Finset.Icc 1 N,(1:ℝ)/ ((k:ℝ)^2)≤2:=by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · suffices h:∑k∈Finset.Icc 1 N,(1:ℝ)/ ((k:ℝ)^2)≤2-1/ (N:ℝ) by
      have : (0:ℝ)≤1/ (N:ℝ):=by positivity
      linarith
    induction N,hN using Nat.le_induction with
    | base=>norm_num
    | succ m hm ih=>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have b2: (0:ℝ)< (m:ℝ):=Nat.cast_pos.mpr (by omega)
      have b1: (0:ℝ)< ((m+1:ℕ):ℝ):=by positivity
      have b3: (1:ℝ)/ ((m+1:ℕ):ℝ)^2≤1/ (m:ℝ)-1/ ((m+1:ℕ):ℝ):=by
        rw [div_sub_div _ _ b2.ne' b1.ne',div_le_div_iff₀ (sq_pos_of_pos b1)
          (mul_pos b2 b1)]
        push_cast
        nlinarith
      linarith
private lemma bV (M:ℕ):
    ∑k∈Finset.Icc 1 M,(1:ℝ)/Real.sqrt (k:ℝ)≤2*Real.sqrt (M:ℝ):=by
  induction M with
  | zero=>simp
  | succ m ih=>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have b2: (0:ℝ)<Real.sqrt ((m+1:ℕ):ℝ):=Real.sqrt_pos.mpr (by positivity)
    have b4: (0:ℝ)<Real.sqrt ((m+1:ℕ):ℝ)+Real.sqrt (m:ℝ):=by positivity
    have e3: (Real.sqrt ((m+1:ℕ):ℝ)-Real.sqrt (m:ℝ))*
        (Real.sqrt ((m+1:ℕ):ℝ)+Real.sqrt (m:ℝ))=1:=by
      have h1:Real.sqrt ((m+1:ℕ):ℝ)^2=((m+1:ℕ):ℝ):=
        Real.sq_sqrt (by positivity)
      have h2:Real.sqrt (m:ℝ)^2=(m:ℝ):=Real.sq_sqrt (by positivity)
      push_cast at h1⊢
      nlinarith
    have b1:Real.sqrt (m:ℝ)≤Real.sqrt ((m+1:ℕ):ℝ):=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have c0: (1:ℝ)/Real.sqrt ((m+1:ℕ):ℝ)≤
        2*Real.sqrt ((m+1:ℕ):ℝ)-2*Real.sqrt (m:ℝ):=by
      rw [div_le_iff₀ b2]
      have h2: (2*Real.sqrt ((m+1:ℕ):ℝ)-2*Real.sqrt (m:ℝ))*
          (Real.sqrt ((m+1:ℕ):ℝ)+Real.sqrt (m:ℝ))=2:=by linarith
      have h3:Real.sqrt ((m+1:ℕ):ℝ)+Real.sqrt (m:ℝ)≤
          2*Real.sqrt ((m+1:ℕ):ℝ):=by linarith
      have b3:0≤Real.sqrt ((m+1:ℕ):ℝ)-Real.sqrt (m:ℝ):=sub_nonneg.mpr b1
      nlinarith
    linarith
private lemma aV {N:ℕ} (f:ℕ→ℝ):
    ∑n∈Finset.Icc 1 N,a0 n*f n=
      ∑a∈Finset.Icc 1 N,∑b∈Finset.Icc 1 (N/a),f (a*b):=by
  have h1:∀n∈Finset.Icc 1 N,
      a0 n*f n=∑a∈n.divisors,f n:=by
    intro n _
    rw [aJ,Finset.sum_const,nsmul_eq_mul]
  rw [Finset.sum_congr rfl h1,Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_nbij (fun p=> ⟨p.2,p.1/p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨n,a⟩ hp
    simp only [Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisors] at hp⊢
    rcases hp with ⟨⟨hh,gn⟩,⟨b1,h6⟩⟩
    have b4:1≤a:=Nat.pos_of_dvd_of_pos b1 (by omega)
    have e3:a≤N:=le_trans (Nat.le_of_dvd (by omega) b1) gn
    have es:1≤n/a:=Nat.div_pos (Nat.le_of_dvd (by omega) b1) b4
    have c0:n/a≤N/a:=Nat.div_le_div_right gn
    exact ⟨⟨b4,e3⟩,⟨es,c0⟩⟩
  · intro ⟨b2,a₁⟩ hp₁ ⟨b3,a₂⟩ hp₂ heq
    simp only [Finset.mem_coe,Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisors] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff,heq_eq_eq] at heq
    rcases heq with ⟨ha,hdiv⟩
    subst ha
    have h0:a₁* (b2/a₁)=b2:=Nat.mul_div_cancel' hp₁.2.1
    have h3:a₁* (b3/a₁)=b3:=Nat.mul_div_cancel' hp₂.2.1
    have hn:b2=b3:=by rw [←h0,←h3,hdiv]
    subst hn
    rfl
  · intro ⟨a,b⟩ hp
    simp only [Finset.mem_coe,Finset.mem_sigma,Finset.mem_Icc] at hp
    rcases hp with ⟨⟨b4,e3⟩,⟨es,c0⟩⟩
    have h4:1≤a*b:=Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    have h5:a*b≤N:=by
      calc a*b≤a* (N/a):=Nat.mul_le_mul_left a c0
        _≤N:=Nat.mul_div_le N a
    refine ⟨⟨a*b,a⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe,Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisors]
      exact ⟨⟨h4,h5⟩,⟨dvd_mul_right a b,by omega⟩⟩
    · simp [Nat.mul_div_cancel_left b (by omega :0<a)]
  · intro ⟨n,a⟩ hp
    simp only [Finset.mem_sigma,Nat.mem_divisors] at hp
    dsimp only
    rw [Nat.mul_div_cancel' hp.2.1]
private lemma bm {N:ℕ} (hN:1≤N):
    ∑n∈Finset.Icc 1 N,a0 n/Real.sqrt (n:ℝ)≤
      2*Real.sqrt (N:ℝ)* (Real.log (N:ℝ)+1):=by
  have b3:∑n∈Finset.Icc 1 N,a0 n/Real.sqrt (n:ℝ)=
      ∑n∈Finset.Icc 1 N,a0 n* ((Real.sqrt (n:ℝ))⁻¹):=by
    refine Finset.sum_congr rfl fun n _=>by ring
  rw [b3,aV]
  calc ∑a∈Finset.Icc 1 N,∑b∈Finset.Icc 1 (N/a),(Real.sqrt ((a*b:ℕ):ℝ))⁻¹
      =∑a∈Finset.Icc 1 N,(1/Real.sqrt (a:ℝ))*
          ∑b∈Finset.Icc 1 (N/a),(1:ℝ)/Real.sqrt (b:ℝ):=by
        refine Finset.sum_congr rfl fun a _=> ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _=> ?_
        rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg a)]
        ring
    _≤∑a∈Finset.Icc 1 N,(1/Real.sqrt (a:ℝ))* (2*Real.sqrt ((N/a:ℕ):ℝ)):=by
        refine Finset.sum_le_sum fun a _=> ?_
        exact mul_le_mul_of_nonneg_left (bV (N/a)) (by positivity)
    _≤∑a∈Finset.Icc 1 N,(1/Real.sqrt (a:ℝ))* (2*Real.sqrt ((N:ℝ)/ (a:ℝ))):=by
        refine Finset.sum_le_sum fun a _=> ?_
        gcongr
        exact Nat.cast_div_le
    _=2*Real.sqrt (N:ℝ)*∑a∈Finset.Icc 1 N,(1:ℝ)/ (a:ℝ):=by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha=> ?_
        have b1: (0:ℝ)< (a:ℝ):=Nat.cast_pos.mpr (by exact (Finset.mem_Icc.mp ha).1)
        rw [Real.sqrt_div (Nat.cast_nonneg N)]
        have b4:Real.sqrt (a:ℝ)^2=(a:ℝ):=Real.sq_sqrt b1.le
        have b2:Real.sqrt (a:ℝ)≠0:=(Real.sqrt_pos.mpr b1).ne'
        field_simp [b2,b1.ne']
        exact b4.symm
    _≤2*Real.sqrt (N:ℝ)* (Real.log (N:ℝ)+1):=by
        exact mul_le_mul_of_nonneg_left (aA N hN) (by positivity)
private lemma c8 {M:ℕ} (hM:1≤M):
    ∑n∈Finset.Icc 1 M,a0 n≤ (M:ℝ)* (Real.log (M:ℝ)+1):=by
  have b1:∑n∈Finset.Icc 1 M,a0 n=∑n∈Finset.Icc 1 M,a0 n*1:=by simp
  rw [b1,aV]
  calc ∑a∈Finset.Icc 1 M,∑_b∈Finset.Icc 1 (M/a),(1:ℝ)
      =∑a∈Finset.Icc 1 M,((M/a:ℕ):ℝ):=by
        refine Finset.sum_congr rfl fun a _=>by simp
    _≤∑a∈Finset.Icc 1 M,(M:ℝ)/ (a:ℝ):=
        Finset.sum_le_sum fun a _=>Nat.cast_div_le
    _=(M:ℝ)*∑a∈Finset.Icc 1 M,(1:ℝ)/ (a:ℝ):=by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _=>by ring
    _≤ (M:ℝ)* (Real.log (M:ℝ)+1):=
        mul_le_mul_of_nonneg_left (aA M hM) (Nat.cast_nonneg M)
private lemma aT {x R:ℕ} (hx:1≤x) (hR:Nat.sqrt x≤R):
    a0 x≤2*∑a∈Finset.Icc 1 R,if a∣x then (1:ℝ) else 0:=by
  rw [aJ]
  set b1:=x.divisors.filter (fun a=>a≤Nat.sqrt x)
  set b3:=x.divisors.filter (fun a=>¬ (a≤Nat.sqrt x))
  have hn:x.divisors.card=b1.card+b3.card:=by
    rw [←Finset.card_filter_add_card_filter_not (p:=fun a=>a≤Nat.sqrt x)]
  have hr:b3.card≤b1.card:=by
    refine Finset.card_le_card_of_injOn (fun a=>x/a) ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe,b3,b1,Finset.mem_filter,Nat.mem_divisors] at ha⊢
      rcases ha with ⟨⟨b4,hl⟩,h5⟩
      have h3:Nat.sqrt x<a:=Nat.lt_of_not_ge h5
      have es:x/a∣x:=Nat.div_dvd_of_dvd b4
      refine ⟨⟨es,hl⟩, ?_⟩
      by_contra hle
      have h4:Nat.sqrt x<x/a:=Nat.lt_of_not_ge hle
      have h0: (Nat.sqrt x+1)* (Nat.sqrt x+1)≤a* (x/a):=
        Nat.mul_le_mul h3 h4
      rw [Nat.mul_div_cancel' b4] at h0
      have h6:=Nat.lt_succ_sqrt x
      rw [Nat.succ_eq_add_one] at h6
      omega
    · intro a₁ b2 a₂ c0 heq
      dsimp only at heq
      simp only [Finset.mem_coe,b3,Finset.mem_filter,Nat.mem_divisors] at b2 c0
      have h1:a₁* (x/a₁)=x:=Nat.mul_div_cancel' b2.1.1
      have h2:a₂* (x/a₂)=x:=Nat.mul_div_cancel' c0.1.1
      have ht:0<x/a₁:=Nat.div_pos (Nat.le_of_dvd (by omega) b2.1.1)
        (Nat.pos_of_dvd_of_pos b2.1.1 (by omega))
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (by omega :0<x/a₂) (h1.trans h2.symm)
  have gn:b1⊆ (Finset.Icc 1 R).filter (fun a=>a∣x):=by
    intro a ha
    simp only [b1,Finset.mem_filter,Nat.mem_divisors,Finset.mem_Icc] at ha⊢
    exact ⟨⟨Nat.pos_of_dvd_of_pos ha.1.1 (by omega),ha.2.trans hR⟩,ha.1.1⟩
  have e3:x.divisors.card≤2* ((Finset.Icc 1 R).filter (fun a=>a∣x)).card:=by
    have hu:=Finset.card_le_card gn
    omega
  have hh: (((Finset.Icc 1 R).filter (fun a=>a∣x)).card:ℝ)=
      ∑a∈Finset.Icc 1 R,if a∣x then (1:ℝ) else 0:=by
    simp [Finset.sum_boole]
  rw [←hh]
  exact_mod_cast e3
private lemma cU {x:ℕ} (hx:1≤x):
    a0 x≤2*Real.sqrt (x:ℝ):=by
  have h1:=aT hx le_rfl
  have h2: (∑a∈Finset.Icc 1 (Nat.sqrt x),if a∣x then (1:ℝ) else 0)≤
      (Nat.sqrt x:ℝ):=by
    calc (∑a∈Finset.Icc 1 (Nat.sqrt x),if a∣x then (1:ℝ) else 0)
        ≤∑_a∈Finset.Icc 1 (Nat.sqrt x),(1:ℝ):=by
          refine Finset.sum_le_sum fun a _=> ?_
          split_ifs <;>norm_num
      _=(Nat.sqrt x:ℝ):=by simp
  have h3: (Nat.sqrt x:ℝ)≤Real.sqrt (x:ℝ):=by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _),sq]
    exact_mod_cast Nat.sqrt_le x
  linarith
private lemma bF {N k a b:ℕ} (ha:1≤a) (hb:1≤b):
    (((Finset.Icc 1 N).filter (fun m=>a∣m∧b∣m+k)).card:ℝ)≤
      if Nat.gcd a b∣k then (N:ℝ)* (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ))+1 else 0:=by
  set S:=(Finset.Icc 1 N).filter (fun m=>a∣m∧b∣m+k)
  by_cases hg:Nat.gcd a b∣k
  · rw [if_pos hg]
    by_cases hS:S.Nonempty
    · set b1:=S.min' hS
      have b2:b1∈S:=Finset.min'_mem S hS
      simp only [S,Finset.mem_filter,Finset.mem_Icc] at b2
      set L:=Nat.lcm a b
      have h6:0<L:=Nat.lcm_pos (by omega) (by omega)
      have hl:S.card≤N/L+1:=by
        have e3: (Finset.range (N/L+1)).card=N/L+1:=Finset.card_range _
        rw [←e3]
        refine Finset.card_le_card_of_injOn (fun m=> (m-b1)/L) ?_ ?_
        · intro m hm
          have hr:=hm
          simp only [Finset.mem_coe,S,Finset.mem_filter,Finset.mem_Icc] at hr
          have hle:b1≤ m:=Finset.min'_le S m (Finset.mem_coe.mp hm)
          simp only [Finset.mem_coe,Finset.mem_range]
          have h5:m-b1≤N:=by omega
          exact Nat.lt_succ_of_le (Nat.div_le_div_right h5)
        · intro m₁ b4 m₂ c0 heq
          have h1:=b4;have h2:=c0
          simp only [Finset.mem_coe,S,Finset.mem_filter,Finset.mem_Icc] at h1 h2
          have hz:b1≤ m₁:=Finset.min'_le S m₁ (Finset.mem_coe.mp b4)
          have hA:b1≤ m₂:=Finset.min'_le S m₂ (Finset.mem_coe.mp c0)
          have gn:L∣m₁-b1:=by
            refine Nat.lcm_dvd (Nat.dvd_sub h1.2.1 b2.2.1) ?_
            have b3:m₁+k- (b1+k)=m₁-b1:=by omega
            rw [←b3]
            exact Nat.dvd_sub h1.2.2 b2.2.2
          have h0:L∣m₂-b1:=by
            refine Nat.lcm_dvd (Nat.dvd_sub h2.2.1 b2.2.1) ?_
            have b3:m₂+k- (b1+k)=m₂-b1:=by omega
            rw [←b3]
            exact Nat.dvd_sub h2.2.2 b2.2.2
          have h3:L* ((m₁-b1)/L)=m₁-b1:=Nat.mul_div_cancel' gn
          have h4:L* ((m₂-b1)/L)=m₂-b1:=Nat.mul_div_cancel' h0
          dsimp only at heq
          have hB:m₁-b1=m₂-b1:=by rw [←h3,←h4,heq]
          omega
      have hn: (Nat.gcd a b:ℝ)* (L:ℝ)=(a:ℝ)* (b:ℝ):=by
        exact_mod_cast Nat.gcd_mul_lcm a b
      have hu: (0:ℝ)< (a:ℝ):=Nat.cast_pos.mpr (by omega)
      have hv: (0:ℝ)< (b:ℝ):=Nat.cast_pos.mpr (by omega)
      have es: (0:ℝ)< (L:ℝ):=Nat.cast_pos.mpr h6
      have ht: ((N/L:ℕ):ℝ)≤ (N:ℝ)* (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ)):=by
        calc ((N/L:ℕ):ℝ)≤ (N:ℝ)/ (L:ℝ):=Nat.cast_div_le
          _=(N:ℝ)* (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ)):=by
              rw [←hn]
              field_simp [es.ne',(Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left b (by omega))).ne']
      have hcast: (S.card:ℝ)≤ ((N/L:ℕ):ℝ)+1:=by exact_mod_cast hl
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp
      positivity
  · rw [if_neg hg]
    have hh:S= ∅ :=by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      simp only [S,Finset.mem_filter,Finset.mem_Icc] at hm
      have h1:Nat.gcd a b∣m:=dvd_trans (Nat.gcd_dvd_left a b) hm.2.1
      have h2:Nat.gcd a b∣m+k:=dvd_trans (Nat.gcd_dvd_right a b) hm.2.2
      exact hg ((Nat.dvd_add_right h1).mp h2)
    rw [hh]
    simp
private lemma aW {α β:Type*} [DecidableEq β]
    {s:Finset α} {t:Finset β} {f:α→ℝ} {g:β→ℝ} (e:α→β)
    (b3:∀a∈s,f a≠0→e a∈t)
    (b4:∀a₁∈s,f a₁≠0→∀a₂∈s,f a₂≠0→e a₁=e a₂→a₁=a₂)
    (c0:∀b∈t,0≤g b)
    (es:∀a∈s,f a≠0→f a≤g (e a)):
    ∑a∈s,f a≤∑b∈t,g b:=by
  classical
  set s':=s.filter (fun a=>f a≠0)
  have h1:∑a∈s,f a=∑a∈s',f a:=
    (Finset.sum_filter_of_ne (fun _ _ h=>h)).symm
  rw [h1]
  have h2:∑a∈s',f a≤∑a∈s',g (e a):=
    Finset.sum_le_sum fun a ha=>es a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  have h3:∑a∈s',g (e a)=∑b∈s'.image e,g b:=by
    rw [Finset.sum_image]
    intro a₁ b1 a₂ b2 heq
    exact b4 a₁ (Finset.mem_filter.mp b1).1 (Finset.mem_filter.mp b1).2
      a₂ (Finset.mem_filter.mp b2).1 (Finset.mem_filter.mp b2).2 heq
  have e3:s'.image e⊆t:=by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a,ha,rfl⟩
    exact b3 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  exact h2.trans (h3.le.trans (Finset.sum_le_sum_of_subset_of_nonneg e3 fun b hb _=>c0 b hb))
private lemma bG {N k:ℕ} (hN:1≤N) (hS:1≤k) (hU:k≤N):
    ∑m∈Finset.Icc 1 N,a0 m*a0 (m+k)≤
      8* (N:ℝ)+4* (N:ℝ)* (Real.log (2* (N:ℝ))+1)^2*
        ∑g∈k.divisors,(1:ℝ)/ (g:ℝ):=by
  set R:=Nat.sqrt (2*N)
  have h1:∑m∈Finset.Icc 1 N,a0 m*a0 (m+k)≤
      ∑m∈Finset.Icc 1 N,
        (2*∑a∈Finset.Icc 1 R,if a∣m then (1:ℝ) else 0)*
        (2*∑b∈Finset.Icc 1 R,if b∣m+k then (1:ℝ) else 0):=by
    refine Finset.sum_le_sum fun m hm=> ?_
    have hJ:1≤ m:=(Finset.mem_Icc.mp hm).1
    have hV:m≤N:=(Finset.mem_Icc.mp hm).2
    refine mul_le_mul ?_ ?_ (ak _) (by positivity)
    · exact aT hJ (Nat.sqrt_le_sqrt (by omega))
    · exact aT (by omega) (Nat.sqrt_le_sqrt (by omega))
  have h2:∑m∈Finset.Icc 1 N,
        (2*∑a∈Finset.Icc 1 R,if a∣m then (1:ℝ) else 0)*
        (2*∑b∈Finset.Icc 1 R,if b∣m+k then (1:ℝ) else 0)=
      4*∑a∈Finset.Icc 1 R,∑b∈Finset.Icc 1 R,
        (((Finset.Icc 1 N).filter (fun m=>a∣m∧b∣m+k)).card:ℝ):=by
    have hK:∀m∈Finset.Icc 1 N,
        (2*∑a∈Finset.Icc 1 R,if a∣m then (1:ℝ) else 0)*
        (2*∑b∈Finset.Icc 1 R,if b∣m+k then (1:ℝ) else 0)=
        4*∑a∈Finset.Icc 1 R,∑b∈Finset.Icc 1 R,
          if a∣m∧b∣m+k then (1:ℝ) else 0:=by
      intro m _
      rw [show (2*∑a∈Finset.Icc 1 R,if a∣m then (1:ℝ) else 0)*
          (2*∑b∈Finset.Icc 1 R,if b∣m+k then (1:ℝ) else 0)=
          4* ((∑a∈Finset.Icc 1 R,if a∣m then (1:ℝ) else 0)*
            (∑b∈Finset.Icc 1 R,if b∣m+k then (1:ℝ) else 0)) by ring]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _=> ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _=> ?_
      by_cases ha:a∣m<;>by_cases hb:b∣m+k<;>simp [ha,hb]
    rw [Finset.sum_congr rfl hK,←Finset.mul_sum,Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _=> ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _=> ?_
    simp [Finset.sum_boole]
  have h3:∑a∈Finset.Icc 1 R,∑b∈Finset.Icc 1 R,
        (((Finset.Icc 1 N).filter (fun m=>a∣m∧b∣m+k)).card:ℝ)≤
      2* (N:ℝ)+ (N:ℝ)*∑a∈Finset.Icc 1 R,∑b∈Finset.Icc 1 R,
        if Nat.gcd a b∣k then (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ)) else 0:=by
    calc ∑a∈Finset.Icc 1 R,∑b∈Finset.Icc 1 R,
            (((Finset.Icc 1 N).filter (fun m=>a∣m∧b∣m+k)).card:ℝ)
        ≤∑a∈Finset.Icc 1 R,∑b∈Finset.Icc 1 R,
            (if Nat.gcd a b∣k then (N:ℝ)* (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ))+1 else 0):=by
          refine Finset.sum_le_sum fun a ha=>Finset.sum_le_sum fun b hb=> ?_
          exact bF (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1
      _≤∑a∈Finset.Icc 1 R,∑b∈Finset.Icc 1 R,
            ((1:ℝ)+ (N:ℝ)* (if Nat.gcd a b∣k then (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ)) else 0)):=by
          refine Finset.sum_le_sum fun a _=>Finset.sum_le_sum fun b _=> ?_
          split_ifs
          · ring_nf;exact le_rfl
          · norm_num
      _=(R:ℝ)^2+ (N:ℝ)*∑a∈Finset.Icc 1 R,∑b∈Finset.Icc 1 R,
            if Nat.gcd a b∣k then (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ)) else 0:=by
          simp_rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Nat.card_Icc]
          simp [sq]
      _≤2* (N:ℝ)+ (N:ℝ)*∑a∈Finset.Icc 1 R,∑b∈Finset.Icc 1 R,
            if Nat.gcd a b∣k then (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ)) else 0:=by
          gcongr
          have ht:R*R≤2*N:=Nat.sqrt_le (2*N)
          have h5: (R:ℝ)^2≤2* (N:ℝ):=by
            rw [sq];exact_mod_cast ht
          exact h5
  have h4:∑a∈Finset.Icc 1 R,∑b∈Finset.Icc 1 R,
        (if Nat.gcd a b∣k then (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ)) else 0)≤
      (Real.log (2* (N:ℝ))+1)^2*∑g∈k.divisors,(1:ℝ)/ (g:ℝ):=by
    set P:=((Finset.Icc 1 R)×ˢ (Finset.Icc 1 R)).filter (fun p=>Nat.gcd p.1 p.2∣k)
    set Q:=k.divisors×ˢ ((Finset.Icc 1 R)×ˢ (Finset.Icc 1 R))
    have hn:∑a∈Finset.Icc 1 R,∑b∈Finset.Icc 1 R,
          (if Nat.gcd a b∣k then (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ)) else 0)=
        ∑p∈P,(Nat.gcd p.1 p.2:ℝ)/ ((p.1:ℝ)* (p.2:ℝ)):=by
      rw [←Finset.sum_product',Finset.sum_filter]
    have hr:∑q∈Q,((1:ℝ)/ (q.1:ℝ))* ((1:ℝ)/ (q.2.1:ℝ))* ((1:ℝ)/ (q.2.2:ℝ))=
        (∑a'∈Finset.Icc 1 R,(1:ℝ)/ (a':ℝ))^2*
          ∑g∈k.divisors,(1:ℝ)/ (g:ℝ):=by
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product,mul_assoc,←Finset.mul_sum,←Finset.sum_mul]
      ring
    have hinj:∑p∈P,(Nat.gcd p.1 p.2:ℝ)/ ((p.1:ℝ)* (p.2:ℝ))≤
        ∑q∈Q,((1:ℝ)/ (q.1:ℝ))* ((1:ℝ)/ (q.2.1:ℝ))* ((1:ℝ)/ (q.2.2:ℝ)):=by
      refine aW (fun p=> (Nat.gcd p.1 p.2,(p.1/Nat.gcd p.1 p.2,p.2/Nat.gcd p.1 p.2))) ?_ ?_ ?_ ?_
      · intro p hp _
        simp only [P,Q,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,
          Nat.mem_divisors] at hp⊢
        rcases hp with ⟨⟨⟨hQ,hC⟩,⟨hR,hF⟩⟩,hH⟩
        have b1:0<Nat.gcd p.1 p.2:=Nat.gcd_pos_of_pos_left p.2 (by omega)
        have b3:1≤p.1/Nat.gcd p.1 p.2:=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2)) b1
        have b4:1≤p.2/Nat.gcd p.1 p.2:=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p.1 p.2)) b1
        exact ⟨⟨hH,by omega⟩,⟨⟨b3,Nat.div_le_self p.1 _ |>.trans hC⟩,
          ⟨b4,Nat.div_le_self p.2 _ |>.trans hF⟩⟩⟩
      · intro p₁ hp₁ _ p₂ hp₂ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hg,hB,hE⟩
        have hu:Nat.gcd p₁.1 p₁.2* (p₁.1/Nat.gcd p₁.1 p₁.2)=p₁.1:=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)
        have hz:Nat.gcd p₂.1 p₂.2* (p₂.1/Nat.gcd p₂.1 p₂.2)=p₂.1:=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
        have hv:Nat.gcd p₁.1 p₁.2* (p₁.2/Nat.gcd p₁.1 p₁.2)=p₁.2:=
          Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)
        have hA:Nat.gcd p₂.1 p₂.2* (p₂.2/Nat.gcd p₂.1 p₂.2)=p₂.2:=
          Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
        ext
        · rw [←hu,←hz,hB,hg]
        · rw [←hv,←hA,hE,hg]
      · intro q _
        positivity
      · intro p hp _
        simp only [P,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at hp
        have b1: (0:ℝ)< (Nat.gcd p.1 p.2:ℝ):=
          Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left p.2 (by omega))
        have h6: (p.1:ℝ)=(Nat.gcd p.1 p.2:ℝ)* ((p.1/Nat.gcd p.1 p.2:ℕ):ℝ):=by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)).symm
        have hh: (p.2:ℝ)=(Nat.gcd p.1 p.2:ℝ)* ((p.2/Nat.gcd p.1 p.2:ℕ):ℝ):=by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)).symm
        have c0: ((p.1/Nat.gcd p.1 p.2:ℕ):ℝ)≠0:=by
          have :0<p.1/Nat.gcd p.1 p.2:=
            Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2))
              (Nat.gcd_pos_of_pos_left p.2 (by omega))
          positivity
        have e3: ((p.2/Nat.gcd p.1 p.2:ℕ):ℝ)≠0:=by
          have :0<p.2/Nat.gcd p.1 p.2:=
            Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p.1 p.2))
              (Nat.gcd_pos_of_pos_left p.2 (by omega))
          positivity
        dsimp only
        rw [h6,hh]
        field_simp [b1.ne',c0,e3]
        exact le_rfl
    rw [hn]
    refine hinj.trans ?_
    rw [hr]
    have es:∑a'∈Finset.Icc 1 R,(1:ℝ)/ (a':ℝ)≤Real.log (2* (N:ℝ))+1:=by
      refine (bb R).trans ?_
      have h0:max (R:ℝ) 1≤2* (N:ℝ):=by
        apply max_le
        · exact_mod_cast Nat.sqrt_le_self (2*N)
        · have : (1:ℝ)≤ (N:ℝ):=by exact_mod_cast hN
          linarith
      have b2: (0:ℝ)< max (R:ℝ) 1:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      linarith [Real.log_le_log b2 h0]
    have gn:0≤∑a'∈Finset.Icc 1 R,(1:ℝ)/ (a':ℝ):=
      Finset.sum_nonneg fun _ _=>by positivity
    have hl:0≤∑g∈k.divisors,(1:ℝ)/ (g:ℝ):=
      Finset.sum_nonneg fun _ _=>by positivity
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ gn es 2) hl
  have hM: (0:ℝ)≤ (N:ℝ):=Nat.cast_nonneg N
  nlinarith
private lemma bE {N:ℕ} (hN:1≤N):
    ∑k∈Finset.Icc 1 N,((1:ℝ)/ (k:ℝ))*∑g∈k.divisors,(1:ℝ)/ (g:ℝ)≤
      2* (Real.log (N:ℝ)+1):=by
  have h1:∑k∈Finset.Icc 1 N,((1:ℝ)/ (k:ℝ))*∑g∈k.divisors,(1:ℝ)/ (g:ℝ)=
      ∑g∈Finset.Icc 1 N,∑r∈Finset.Icc 1 (N/g),
        ((1:ℝ)/ ((g*r:ℕ):ℝ))* ((1:ℝ)/ (g:ℝ)):=by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma',Finset.sum_sigma']
    refine Finset.sum_nbij (fun p=> ⟨p.2,p.1/p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨k,g⟩ hp
      simp only [Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisors] at hp⊢
      rcases hp with ⟨⟨h4,b4⟩,⟨b1,h3⟩⟩
      have b2:1≤g:=Nat.pos_of_dvd_of_pos b1 (by omega)
      have b3:g≤N:=le_trans (Nat.le_of_dvd (by omega) b1) b4
      exact ⟨⟨b2,b3⟩,⟨Nat.div_pos (Nat.le_of_dvd (by omega) b1) b2,Nat.div_le_div_right b4⟩⟩
    · intro ⟨k₁,g₁⟩ hp₁ ⟨k₂,g₂⟩ hp₂ heq
      simp only [Finset.mem_coe,Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisors] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff,heq_eq_eq] at heq
      rcases heq with ⟨hg,hdiv⟩
      subst hg
      have hk:k₁=k₂:=by
        rw [←Nat.mul_div_cancel' hp₁.2.1,←Nat.mul_div_cancel' hp₂.2.1,hdiv]
      subst hk
      rfl
    · intro ⟨g,r⟩ hp
      simp only [Finset.mem_coe,Finset.mem_sigma,Finset.mem_Icc] at hp
      rcases hp with ⟨⟨b2,b3⟩,⟨h5,h0⟩⟩
      have e3:1≤g*r:=Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
      have es:g*r≤N:=(Nat.mul_le_mul_left g h0).trans (Nat.mul_div_le N g)
      refine ⟨⟨g*r,g⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe,Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisors]
        exact ⟨⟨e3,es⟩,⟨dvd_mul_right g r,by omega⟩⟩
      · simp [Nat.mul_div_cancel_left r (by omega :0<g)]
    · intro ⟨k,g⟩ hp
      simp only [Finset.mem_sigma,Nat.mem_divisors] at hp
      dsimp only
      rw [Nat.mul_div_cancel' hp.2.1]
  rw [h1]
  calc ∑g∈Finset.Icc 1 N,∑r∈Finset.Icc 1 (N/g),
          ((1:ℝ)/ ((g*r:ℕ):ℝ))* ((1:ℝ)/ (g:ℝ))
      =∑g∈Finset.Icc 1 N,((1:ℝ)/ (g:ℝ)^2)*
          ∑r∈Finset.Icc 1 (N/g),(1:ℝ)/ (r:ℝ):=by
        refine Finset.sum_congr rfl fun g _=> ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _=> ?_
        rw [Nat.cast_mul];ring
    _≤∑g∈Finset.Icc 1 N,((1:ℝ)/ (g:ℝ)^2)* (Real.log (N:ℝ)+1):=by
        refine Finset.sum_le_sum fun g hg=> ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (bb (N/g)).trans ?_
        have hle:max ((N/g:ℕ):ℝ) 1≤ (N:ℝ):=by
          apply max_le
          · exact_mod_cast Nat.div_le_self N g
          · exact_mod_cast hN
        have gn: (0:ℝ)< max ((N/g:ℕ):ℝ) 1:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        linarith [Real.log_le_log gn hle]
    _=(∑g∈Finset.Icc 1 N,(1:ℝ)/ (g:ℝ)^2)* (Real.log (N:ℝ)+1):=by
        rw [Finset.sum_mul]
    _≤2* (Real.log (N:ℝ)+1):=by
        have c0:0≤Real.log (N:ℝ)+1:=by
          have :=Real.log_nonneg (show (1:ℝ)≤ (N:ℝ) by exact_mod_cast hN)
          linarith
        exact mul_le_mul_of_nonneg_right (bO N) c0
private lemma bo {N:ℕ} (hN:1≤N):
    ∑k∈Finset.Icc 1 N,((1:ℝ)/ (k:ℝ))*∑m∈Finset.Icc 1 N,a0 m*a0 (m+k)≤
      16* (N:ℝ)* (Real.log (2* (N:ℝ))+1)^3:=by
  have b3:1≤Real.log (2* (N:ℝ))+1:=by
    have : (1:ℝ)≤2* (N:ℝ):=by
      have : (1:ℝ)≤ (N:ℝ):=by exact_mod_cast hN
      linarith
    linarith [Real.log_nonneg this]
  have b1:Real.log (N:ℝ)+1≤Real.log (2* (N:ℝ))+1:=by
    have c0: (0:ℝ)< (N:ℝ):=Nat.cast_pos.mpr (by omega)
    linarith [Real.log_le_log c0 (show (N:ℝ)≤2* (N:ℝ) by linarith)]
  calc ∑k∈Finset.Icc 1 N,((1:ℝ)/ (k:ℝ))*∑m∈Finset.Icc 1 N,a0 m*a0 (m+k)
      ≤∑k∈Finset.Icc 1 N,((1:ℝ)/ (k:ℝ))*
          (8* (N:ℝ)+4* (N:ℝ)* (Real.log (2* (N:ℝ))+1)^2*
            ∑g∈k.divisors,(1:ℝ)/ (g:ℝ)):=by
        refine Finset.sum_le_sum fun k hk=> ?_
        have b2:=Finset.mem_Icc.mp hk
        exact mul_le_mul_of_nonneg_left (bG hN b2.1 b2.2) (by positivity)
    _=8* (N:ℝ)* (∑k∈Finset.Icc 1 N,(1:ℝ)/ (k:ℝ))+
        4* (N:ℝ)* (Real.log (2* (N:ℝ))+1)^2*
          (∑k∈Finset.Icc 1 N,((1:ℝ)/ (k:ℝ))*∑g∈k.divisors,(1:ℝ)/ (g:ℝ)):=by
        simp_rw [mul_add,Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _=>by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _=>by ring
    _≤8* (N:ℝ)* (Real.log (N:ℝ)+1)+
        4* (N:ℝ)* (Real.log (2* (N:ℝ))+1)^2* (2* (Real.log (N:ℝ)+1)):=by
        gcongr
        · exact aA N hN
        · exact bE hN
    _≤16* (N:ℝ)* (Real.log (2* (N:ℝ))+1)^3:=by
        have gn: (0:ℝ)≤ (N:ℝ):=Nat.cast_nonneg N
        set L:=Real.log (2* (N:ℝ))+1
        have e3:1≤L:=b3
        have es:1≤L^2:=by nlinarith
        have b4:L≤L^3:=by nlinarith
        have hA:8* (N:ℝ)* (Real.log (N:ℝ)+1)≤8* (N:ℝ)*L^3:=by
          have h1:Real.log (N:ℝ)+1≤L^3:=b1.trans b4
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hB:4* (N:ℝ)*L^2* (2* (Real.log (N:ℝ)+1))≤8* (N:ℝ)*L^3:=by
          have h1:8* (N:ℝ)*L^2* (Real.log (N:ℝ)+1)≤8* (N:ℝ)*L^2*L:=
            mul_le_mul_of_nonneg_left b1 (by positivity)
          linarith [show 4* (N:ℝ)*L^2* (2* (Real.log (N:ℝ)+1))=
            8* (N:ℝ)*L^2* (Real.log (N:ℝ)+1) by ring,
            show 8* (N:ℝ)*L^2*L=8* (N:ℝ)*L^3 by ring]
        linarith
noncomputable def V (y:ℝ):ℝ:=
  (1/ (2*Real.sqrt Real.pi))*∫u in Set.Ioi (0:ℝ),Real.exp (-(Real.log y+u)^2/4)
noncomputable def W (y:ℝ):ℝ:=(if y≤1 then 1 else 0)-V y
noncomputable def a (n:ℕ) (t:ℝ):ℂ:=
  ((ArithmeticFunction.sigma 0 n:ℕ):ℂ)* (n:ℂ)^ (-(1/2:ℂ)-Complex.I*t)
noncomputable def E (t:ℝ):ℂ:=∑' n:ℕ,(W (2*Real.pi*n/t):ℂ)*a n t
private noncomputable def phi (x:ℝ):ℝ:=Real.exp (-x^2/4)/ (2*Real.sqrt Real.pi)
private lemma bw:0<Real.sqrt Real.pi:=Real.sqrt_pos.mpr Real.pi_pos
private lemma ao (x:ℝ):0≤phi x:=by
  have :=bw
  unfold phi;positivity
private lemma bf:Continuous phi:=by unfold phi;fun_prop
private lemma bd:Integrable (fun x:ℝ=>Real.exp (-x^2/4)):=by
  have h:=integrable_exp_neg_mul_sq (b:=(1/4:ℝ)) (by norm_num)
  exact h.congr (Eventually.of_forall fun x=>congrArg Real.exp (by ring))
private lemma d6:∫x:ℝ,Real.exp (-x^2/4)=2*Real.sqrt Real.pi:=by
  have h:=integral_gaussian (1/4:ℝ)
  have h1: (fun x:ℝ=>Real.exp (-x^2/4))=fun x=>Real.exp (-(1/4)*x^2):=by
    funext x;congr 1;ring
  rw [h1,h,show Real.pi/ (1/4)=2^2*Real.pi by ring,Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
private lemma aL:Integrable phi:=by
  unfold phi;exact bd.div_const _
private lemma c7:∫x,phi x=1:=by
  have :=bw
  unfold phi;rw [integral_div,d6];field_simp
private lemma fb (g:ℝ→ℝ) (s:ℝ):
    ∫u in Set.Ioi (0:ℝ),g (s+u)=∫x in Set.Ioi s,g x:=by
  rw [←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Ioi,
    ←integral_add_right_eq_self (μ:=volume) (fun x=> (Set.Ioi s).indicator g x) s]
  congr 1;funext u
  by_cases hu:0<u
  · rw [Set.indicator_of_mem (show u∈Set.Ioi (0:ℝ) from hu),
      Set.indicator_of_mem (show u+s∈Set.Ioi s by simp [hu]),add_comm]
  · rw [Set.indicator_of_notMem (show u∉Set.Ioi (0:ℝ) from hu),
      Set.indicator_of_notMem (show u+s∉Set.Ioi s by simpa using hu)]
private lemma bA (y:ℝ):V y=∫x in Set.Ioi (Real.log y),phi x:=by
  unfold V phi
  have h:=fb (fun x=>Real.exp (-x^2/4)) (Real.log y)
  rw [integral_div,h]
  ring
private lemma dK (y:ℝ):0≤V y:=by
  rw [bA];exact setIntegral_nonneg measurableSet_Ioi (fun x _=>ao x)
private lemma iT (y:ℝ):V y≤1:=by
  rw [bA,←c7]
  exact setIntegral_le_integral aL (Eventually.of_forall ao)
private lemma gY (y:ℝ): |W y| ≤1:=by
  unfold W;have h0:=dK y;have h1:=iT y
  split_ifs <;>rw [abs_le]<;>constructor <;>linarith
private lemma iS {y:ℝ} (hy:1≤y):V y≤Real.exp (-(Real.log y)^2/4):=by
  unfold V
  have b2:0≤Real.log y:=Real.log_nonneg hy
  have b1:∫u in Set.Ioi (0:ℝ),Real.exp (-(Real.log y+u)^2/4)≤
      ∫u in Set.Ioi (0:ℝ),Real.exp (-(Real.log y)^2/4)*Real.exp (-u^2/4):=by
    refine integral_mono_of_nonneg (Eventually.of_forall fun u=> (Real.exp_pos _).le)
      (bd.integrableOn.const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu=> ?_)
    show Real.exp _≤Real.exp _*Real.exp _
    rw [←Real.exp_add]
    apply Real.exp_le_exp.2
    have b3:0<u:=hu
    nlinarith [mul_nonneg b2 b3.le]
  have hI:∫u in Set.Ioi (0:ℝ),Real.exp (-u^2/4)≤2*Real.sqrt Real.pi:=by
    rw [←d6]
    exact setIntegral_le_integral bd
      (Eventually.of_forall fun u=> (Real.exp_pos _).le)
  rw [integral_const_mul] at b1
  have b4:=bw
  calc 1/ (2*Real.sqrt Real.pi)*∫u in Set.Ioi (0:ℝ),Real.exp (-(Real.log y+u)^2/4)
      ≤1/ (2*Real.sqrt Real.pi)*
          (Real.exp (-(Real.log y)^2/4)* (2*Real.sqrt Real.pi)):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact b1.trans (mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le)
    _=Real.exp (-(Real.log y)^2/4):=by field_simp
private lemma gC {y:ℝ} (hy:Real.exp 12≤y):V y≤1/y^3:=by
  have b1:0<y:=lt_of_lt_of_le (Real.exp_pos _) hy
  have b2:1≤y:=(Real.one_le_exp (by norm_num)).trans hy
  refine (iS b2).trans ?_
  have hA:12≤Real.log y:=(Real.le_log_iff_exp_le b1).2 hy
  have h1:Real.exp (-(Real.log y)^2/4)≤Real.exp (-(3*Real.log y)):=
    Real.exp_le_exp.2 (by nlinarith)
  have h2:Real.exp (-(3*Real.log y))=1/y^3:=by
    rw [Real.exp_neg,show (3*Real.log y)=((3:ℕ):ℝ)*Real.log y by norm_num,
      Real.exp_nat_mul,Real.exp_log b1,one_div]
  linarith
private lemma gH:Antitone (fun s:ℝ=>∫x in Set.Ioi s,phi x):=by
  intro s s' b1
  exact setIntegral_mono_set aL.integrableOn
    (Eventually.of_forall fun x=>ao x) (Set.Ioi_subset_Ioi b1).eventuallyLE
private lemma i0:Measurable V:=by
  have :V=(fun s:ℝ=>∫x in Set.Ioi s,phi x)∘Real.log:=by funext y;exact bA y
  rw [this];exact gH.measurable.comp Real.measurable_log
private lemma i1:Measurable W:=by
  unfold W
  exact (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    measurable_const).sub i0
private noncomputable def cc (n:ℕ) (x t:ℝ):ℝ:=
  (if 2*Real.pi*n≤t then 1 else 0)- (if 2*Real.pi*n*Real.exp (-x)≤t then 1 else 0)
private lemma dJ (n:ℕ) (x t:ℝ): |cc n x t| ≤1:=by
  unfold cc;split_ifs <;>norm_num
private lemma cJ (n:ℕ):Measurable (fun p:ℝ×ℝ=>cc n p.2 p.1):=by
  unfold cc
  refine Measurable.sub ?_ ?_
  · exact Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const
      measurable_const
  · exact Measurable.ite (measurableSet_le
      (by fun_prop :Continuous fun p:ℝ×ℝ=>2*Real.pi*n*Real.exp (-p.2)).measurable
      measurable_fst) measurable_const measurable_const
private lemma dg (n:ℕ) (t:ℝ):Measurable (fun x=>cc n x t):=
  (cJ n).comp (measurable_const.prodMk measurable_id)
private lemma fo (n:ℕ) (t:ℝ):Integrable (fun x=>phi x*cc n x t):=by
  refine aL.mono' ?_ (Eventually.of_forall fun x=> ?_)
  · exact (bf.measurable.mul (dg n t)).aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ao x)]
    exact mul_le_of_le_one_right (ao x) (dJ n x t)
private lemma fX {n:ℕ} (hn:1≤n) {t:ℝ} (ht:0<t):
    ∫x,phi x*cc n x t=W (2*Real.pi*n/t):=by
  have b3: (0:ℝ)<n:=Nat.cast_pos.mpr (by omega)
  have hy:0<2*Real.pi*n/t:=by positivity
  obtain ⟨s,hs⟩:∃s,s=Real.log (2*Real.pi*n/t):=⟨_,rfl⟩
  have b1:∀x,(2*Real.pi*n*Real.exp (-x)≤t↔s≤x):=by
    intro x
    rw [hs,Real.log_le_iff_le_exp hy,div_le_iff₀ ht,Real.exp_neg,←div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos x),mul_comm t]
  have b2: (fun x=>phi x*cc n x t)=
      fun x=> (if 2*Real.pi*n≤t then 1 else 0)*phi x- (Set.Ici s).indicator phi x:=by
    funext x
    unfold cc
    by_cases hx:s≤x
    · rw [Set.indicator_of_mem (show x∈Set.Ici s from hx),if_pos ((b1 x).2 hx)];ring
    · rw [Set.indicator_of_notMem (show x∉Set.Ici s from hx),
        if_neg (fun h=>hx ((b1 x).1 h))];ring
  rw [b2,integral_sub (aL.const_mul _) (aL.indicator measurableSet_Ici),
    integral_const_mul,c7,integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi,hs,←bA]
  unfold W
  by_cases h:2*Real.pi*n≤t
  · rw [if_pos h,if_pos ((div_le_one ht).2 h)];ring
  · rw [if_neg h,if_neg (fun h'=>h ((div_le_one ht).1 h'))];ring
private lemma a_zero (t:ℝ):a 0 t=0:=by simp [a]
private lemma b0 {n:ℕ} (hn:1≤n) (t:ℝ):
    a n t=((a0 n/Real.sqrt (n:ℝ):ℝ):ℂ)*
      Complex.exp (-Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ)):=by
  unfold a
  have b1: (0:ℝ)< (n:ℝ):=Nat.cast_pos.mpr (by omega)
  have b4: (n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  have b3:Complex.log (n:ℂ)=((Real.log (n:ℝ):ℝ):ℂ):=by
    rw [←Complex.ofReal_natCast,Complex.ofReal_log b1.le]
  rw [Complex.cpow_def_of_ne_zero b4,b3]
  have b2: ((Real.log (n:ℝ):ℝ):ℂ)* (-(1/2:ℂ)-Complex.I* (t:ℂ))=
      (((-(1/2:ℝ)*Real.log (n:ℝ):ℝ):ℂ)+
        (-Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ))):=by
    push_cast;ring
  rw [b2,Complex.exp_add,←Complex.ofReal_exp]
  have c0:Real.exp (-(1/2:ℝ)*Real.log (n:ℝ))=(Real.sqrt (n:ℝ))⁻¹:=by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos b1,←Real.exp_neg]
    congr 1;ring
  rw [c0]
  push_cast
  ring
private lemma bt (n:ℕ):Continuous (a n):=by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have :a 0=fun _=>0:=funext a_zero
    rw [this];exact continuous_const
  · rw [show a n=_ from funext (b0 hn)];fun_prop
private lemma cj (n:ℕ) (t:ℝ): ‖a n t‖ ≤a0 n:=by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a_zero]
  · rw [b0 hn,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have b1:∀r:ℝ, ‖Complex.exp (-Complex.I* (r:ℂ))‖ =1:=fun r=>by
      rw [Complex.norm_exp];simp
    have h1: ‖Complex.exp (-Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ))‖ =1:=b1 _
    rw [h1,mul_one,abs_of_nonneg (by positivity)]
    have hs:1≤Real.sqrt (n:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast hn)
    exact div_le_self (ak n) hs
private lemma gJ (n:ℕ):a0 n≤n:=by
  rw [aJ];exact_mod_cast Nat.card_divisors_le_self n
private lemma dv {m n:ℕ} (hm:1≤ m) (hn:1≤n) (t:ℝ):
    a m t*star (a n t)=
      ((a0 m*a0 n/Real.sqrt ((m*n:ℕ):ℝ):ℝ):ℂ)*
        Complex.exp (Complex.I* (((Real.log (n:ℝ)-Real.log (m:ℝ))*t:ℝ):ℂ)):=by
  rw [b0 hm,b0 hn,star_mul',Complex.star_def,Complex.conj_ofReal,
    ←Complex.exp_conj]
  simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg]
  have b1:Complex.exp (-Complex.I* ((Real.log (m:ℝ)*t:ℝ):ℂ))*
      Complex.exp (Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ))=
      Complex.exp (Complex.I* (((Real.log (n:ℝ)-Real.log (m:ℝ))*t:ℝ):ℂ)):=by
    rw [←Complex.exp_add]
    congr 1;push_cast;ring
  rw [show ((a0 m/Real.sqrt (m:ℝ):ℝ):ℂ)*
      Complex.exp (-Complex.I* ((Real.log (m:ℝ)*t:ℝ):ℂ))*
      (((a0 n/Real.sqrt (n:ℝ):ℝ):ℂ)*
        Complex.exp (Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ)))=
      (((a0 m/Real.sqrt (m:ℝ))* (a0 n/Real.sqrt (n:ℝ)):ℝ):ℂ)*
        (Complex.exp (-Complex.I* ((Real.log (m:ℝ)*t:ℝ):ℂ))*
          Complex.exp (Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ))) by push_cast;ring]
  rw [b1,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1;push_cast;ring
private lemma a_mul_a {m n:ℕ} (hm:1≤ m) (hn:1≤n) (t:ℝ):
    a m t*a n t=
      ((a0 m*a0 n/Real.sqrt ((m*n:ℕ):ℝ):ℝ):ℂ)*
        Complex.exp (-Complex.I* ((Real.log ((m*n:ℕ):ℝ)*t:ℝ):ℂ)):=by
  rw [b0 hm,b0 hn]
  have b1: (0:ℝ)< (m:ℝ):=Nat.cast_pos.mpr (by omega)
  have b2: (0:ℝ)< (n:ℝ):=Nat.cast_pos.mpr (by omega)
  have b3:Complex.exp (-Complex.I* ((Real.log (m:ℝ)*t:ℝ):ℂ))*
      Complex.exp (-Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ))=
      Complex.exp (-Complex.I* ((Real.log ((m*n:ℕ):ℝ)*t:ℝ):ℂ)):=by
    rw [←Complex.exp_add,Nat.cast_mul,Real.log_mul b1.ne' b2.ne']
    congr 1;push_cast;ring
  rw [show ((a0 m/Real.sqrt (m:ℝ):ℝ):ℂ)*
      Complex.exp (-Complex.I* ((Real.log (m:ℝ)*t:ℝ):ℂ))*
      (((a0 n/Real.sqrt (n:ℝ):ℝ):ℂ)*
        Complex.exp (-Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ)))=
      (((a0 m/Real.sqrt (m:ℝ))* (a0 n/Real.sqrt (n:ℝ)):ℝ):ℂ)*
        (Complex.exp (-Complex.I* ((Real.log (m:ℝ)*t:ℝ):ℂ))*
          Complex.exp (-Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ))) by push_cast;ring]
  rw [b3,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1;push_cast;ring
private lemma iE {n:ℕ} (hn:1≤n) (t:ℝ):
    (a n t*star (a n t)).re=a0 n^2/ (n:ℝ):=by
  rw [dv hn hn t]
  have b1: (0:ℝ)≤ (n:ℝ):=Nat.cast_nonneg n
  simp only [sub_self,zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,
    Complex.ofReal_re]
  rw [Nat.cast_mul,Real.sqrt_mul_self b1,sq]
private lemma aq {ι E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s:Finset ι) (f:ι→ℝ→E) {a b:ℝ}
    (hf:∀i∈s,IntervalIntegrable (f i) volume a b):
    IntervalIntegrable (fun t=>∑i∈s,f i t) volume a b:=by
  classical
  induction s using Finset.induction_on with
  | empty=>
    simp [intervalIntegrable_const]
  | insert i s hi ih=>
    have b1: (fun t=>∑j∈insert i s,f j t)=fun t=>f i t+∑j∈s,f j t:=by
      ext t;exact Finset.sum_insert hi
    rw [b1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj=>hf j (Finset.mem_insert_of_mem hj))
private noncomputable def av (m n:ℕ):ℝ:=
  a0 m*a0 n/Real.sqrt ((m*n:ℕ):ℝ)* (2/ |Real.log (n:ℝ)-Real.log (m:ℝ)|)
private lemma iV (m n:ℕ):av m n=av n m:=by
  unfold av;rw [abs_sub_comm,Nat.mul_comm,mul_comm (a0 m)]
private lemma iU {m n:ℕ} (hr:1≤ m) (gn:m<n):
    av m n≤
      (if 2*m≤n then 4* (a0 m/Real.sqrt (m:ℝ))* (a0 n/Real.sqrt (n:ℝ)) else 0)+
      (if n<2*m then 4*a0 m*a0 n/ ((n-m:ℕ):ℝ) else 0):=by
  have b1: (0:ℝ)< (m:ℝ):=Nat.cast_pos.mpr (by omega)
  have es: (0:ℝ)< (n:ℝ):=Nat.cast_pos.mpr (by omega)
  have b4:0<Real.log (n:ℝ)-Real.log (m:ℝ):=
    sub_pos.mpr (Real.log_lt_log b1 (by exact_mod_cast gn))
  unfold av
  rw [abs_of_pos b4]
  by_cases b3:2*m≤n
  · simp only [if_pos b3,if_neg (by omega :¬n<2*m),add_zero]
    have c0: (1/2:ℝ)≤Real.log (n:ℝ)-Real.log (m:ℝ):=by
      rw [←Real.log_div es.ne' b1.ne']
      have h1: (2:ℝ)≤ (n:ℝ)/ (m:ℝ):=by
        rw [le_div_iff₀ b1];exact_mod_cast b3
      linarith [Real.log_le_log two_pos h1,Real.log_two_gt_d9]
    have b2:2/ (Real.log (n:ℝ)-Real.log (m:ℝ))≤4:=by
      rw [div_le_iff₀ b4];linarith
    rw [Nat.cast_mul,Real.sqrt_mul b1.le]
    calc (a0 m*a0 n/ (Real.sqrt (m:ℝ)*Real.sqrt (n:ℝ)))*
          (2/ (Real.log (n:ℝ)-Real.log (m:ℝ)))
        ≤ (a0 m*a0 n/ (Real.sqrt (m:ℝ)*Real.sqrt (n:ℝ)))*4:=
          mul_le_mul_of_nonneg_left b2 (by positivity)
      _=4* (a0 m/Real.sqrt (m:ℝ))* (a0 n/Real.sqrt (n:ℝ)):=by ring
  · have h3:n<2*m:=by omega
    simp only [if_neg b3,if_pos h3,zero_add]
    set k:ℕ:=n-m
    have e3: (0:ℝ)< (k:ℝ):=Nat.cast_pos.mpr (by omega)
    have hh:k< m:=by omega
    have h4: (n:ℝ)=(m:ℝ)+ (k:ℝ):=by
      have :n=m+k:=by omega
      exact_mod_cast this
    have c0: (k:ℝ)/ (2* (m:ℝ))≤Real.log (n:ℝ)-Real.log (m:ℝ):=by
      rw [←Real.log_div es.ne' b1.ne',h4,add_div,div_self b1.ne']
      set x:ℝ:=(k:ℝ)/ (m:ℝ)
      have hl:x≤1:=by dsimp [x];rw [div_le_one b1];exact_mod_cast hh.le
      have hn:0≤x:=by positivity
      have h5:1/ (1+x)≤Real.exp (-(x/ (1+x))):=by
        have h:=Real.add_one_le_exp (-(x/ (1+x)))
        have heq:-(x/ (1+x))+1=1/ (1+x):=by
          field_simp [show (1+x)≠0 by linarith];ring
        linarith
      have h6:=Real.log_le_log (by positivity :0<1/ (1+x)) h5
      rw [Real.log_div one_ne_zero (by linarith :1+x≠0),Real.log_one,zero_sub,
        Real.log_exp] at h6
      have h2:x/2≤x/ (1+x):=by
        rw [div_le_div_iff₀ two_pos (by linarith :0<1+x)];nlinarith
      dsimp [x] at h2⊢
      linarith [show (k:ℝ)/ (m:ℝ)/2=(k:ℝ)/ (2* (m:ℝ)) by ring]
    have b2:2/ (Real.log (n:ℝ)-Real.log (m:ℝ))≤4* (m:ℝ)/ (k:ℝ):=by
      calc 2/ (Real.log (n:ℝ)-Real.log (m:ℝ))
          ≤2/ ((k:ℝ)/ (2* (m:ℝ))):=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) c0
        _=4* (m:ℝ)/ (k:ℝ):=by field_simp [e3.ne',b1.ne'];ring
    have h0: (m:ℝ)≤Real.sqrt ((m*n:ℕ):ℝ):=by
      rw [Real.le_sqrt b1.le (by positivity)]
      have :m*m≤ m*n:=Nat.mul_le_mul_left m gn.le
      rw [sq];exact_mod_cast this
    calc (a0 m*a0 n/Real.sqrt ((m*n:ℕ):ℝ))*
          (2/ (Real.log (n:ℝ)-Real.log (m:ℝ)))
        ≤ (a0 m*a0 n/ (m:ℝ))* (4* (m:ℝ)/ (k:ℝ)):=by
          refine mul_le_mul ?_ b2 (by positivity) (by positivity)
          exact div_le_div_of_nonneg_left (mul_nonneg (ak m) (ak n))
            b1 h0
      _=4*a0 m*a0 n/ (k:ℝ):=by field_simp [b1.ne',e3.ne']
private lemma i3 {M:ℕ} (hM:1≤M):
    ∑m∈Finset.Icc 1 M,∑n∈Finset.Icc 1 M,(if m≠n then av m n else 0)≤
      160* (M:ℝ)* (Real.log (2* (M:ℝ))+1)^3:=by
  have b4: (0:ℝ)≤ (M:ℝ):=Nat.cast_nonneg M
  have h4:∑m∈Finset.Icc 1 M,∑n∈Finset.Icc 1 M,(if m≠n then av m n else 0)=
      (∑m∈Finset.Icc 1 M,∑n∈Finset.Icc 1 M,if m<n then av m n else 0)+
      (∑m∈Finset.Icc 1 M,∑n∈Finset.Icc 1 M,if n< m then av m n else 0):=by
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _=> ?_
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _=> ?_
    rcases lt_trichotomy m n with b1 | rfl | b2
    · simp [b1,b1.ne,b1.not_gt]
    · simp
    · simp [b2,b2.ne',b2.not_gt]
  have h6: (∑m∈Finset.Icc 1 M,∑n∈Finset.Icc 1 M,if n< m then av m n else 0)=
      ∑m∈Finset.Icc 1 M,∑n∈Finset.Icc 1 M,if m<n then av m n else 0:=by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _=>Finset.sum_congr rfl fun n _=> ?_
    rw [iV]
  have es:∑m∈Finset.Icc 1 M,∑n∈Finset.Icc 1 M,
        (if m<n then
          av m n
        else 0)≤
      (4* (∑n∈Finset.Icc 1 M,a0 n/Real.sqrt (n:ℝ))^2)+
      (4*∑k∈Finset.Icc 1 M,((1:ℝ)/ (k:ℝ))*∑m∈Finset.Icc 1 M,a0 m*a0 (m+k)):=by
    have h5:∑m∈Finset.Icc 1 M,∑n∈Finset.Icc 1 M,
          (if m<n then
            av m n
          else 0)≤
        (∑m∈Finset.Icc 1 M,∑n∈Finset.Icc 1 M,
          4* (a0 m/Real.sqrt (m:ℝ))* (a0 n/Real.sqrt (n:ℝ)))+
        (∑m∈Finset.Icc 1 M,∑n∈Finset.Icc 1 M,
          if m<n∧n<2*m then 4*a0 m*a0 n/ ((n-m:ℕ):ℝ) else 0):=by
      rw [←Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m hm=> ?_
      rw [←Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n hn=> ?_
      by_cases b1:m<n
      · rw [if_pos b1]
        refine (iU (Finset.mem_Icc.mp hm).1 b1).trans ?_
        apply add_le_add
        · split_ifs
          · exact le_rfl
          · positivity
        · by_cases h2:n<2*m
          · simp [b1,h2]
          · simp [b1,h2]
      · rw [if_neg b1]
        have hnot:¬ (m<n∧n<2*m):=fun h=>b1 h.1
        rw [if_neg hnot,add_zero]
        positivity
    refine h5.trans (add_le_add ?_ ?_)
    · have heq:∑m∈Finset.Icc 1 M,∑n∈Finset.Icc 1 M,
          4* (a0 m/Real.sqrt (m:ℝ))* (a0 n/Real.sqrt (n:ℝ))=
          4* (∑n∈Finset.Icc 1 M,a0 n/Real.sqrt (n:ℝ))^2:=by
        simp_rw [mul_assoc,←Finset.mul_sum,←Finset.sum_mul]
        ring
      exact le_of_eq heq
    ·
      rw [←Finset.sum_product']
      have hh:4*∑k∈Finset.Icc 1 M,((1:ℝ)/ (k:ℝ))*
            ∑m∈Finset.Icc 1 M,a0 m*a0 (m+k)=
          ∑p∈ (Finset.Icc 1 M)×ˢ (Finset.Icc 1 M),
            4*a0 p.2*a0 (p.2+p.1)/ (p.1:ℝ):=by
        rw [Finset.sum_product,Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _=> ?_
        rw [Finset.mul_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _=>by ring
      rw [hh]
      refine aW (fun p=> (p.2-p.1,p.1)) ?_ ?_ ?_ ?_
      · intro p hp b3
        simp only [Finset.mem_product,Finset.mem_Icc] at hp⊢
        have hu:p.1<p.2∧p.2<2*p.1:=by
          by_contra hc;simp [hc] at b3
        exact ⟨⟨by omega,by omega⟩,hp.1⟩
      · intro p₁ _ h0 p₂ _ h3 heq
        have hv:p₁.1<p₁.2∧p₁.2<2*p₁.1:=by
          by_contra hc;simp [hc] at h0
        have hz:p₂.1<p₂.2∧p₂.2<2*p₂.1:=by
          by_contra hc;simp [hc] at h3
        simp only [Prod.mk.injEq] at heq
        ext <;>omega
      · intro p _
        positivity
      · intro p _ b3
        have hc:p.1<p.2∧p.2<2*p.1:=by
          by_contra hc;simp [hc] at b3
        rw [if_pos hc]
        dsimp only
        rw [Nat.add_sub_of_le hc.1.le]
  have e3:1≤Real.log (2* (M:ℝ))+1:=by
    have : (1:ℝ)≤2* (M:ℝ):=by
      have : (1:ℝ)≤ (M:ℝ):=by exact_mod_cast hM
      linarith
    linarith [Real.log_nonneg this]
  have c0:Real.log (M:ℝ)+1≤Real.log (2* (M:ℝ))+1:=by
    have gn: (0:ℝ)< (M:ℝ):=Nat.cast_pos.mpr (by omega)
    linarith [Real.log_le_log gn (show (M:ℝ)≤2* (M:ℝ) by linarith)]
  have hl: (∑n∈Finset.Icc 1 M,a0 n/Real.sqrt (n:ℝ))^2≤
      4* (M:ℝ)* (Real.log (2* (M:ℝ))+1)^2:=by
    have h1:=bm hM
    have ht:0≤∑n∈Finset.Icc 1 M,a0 n/Real.sqrt (n:ℝ):=
      Finset.sum_nonneg fun _ _=>by positivity
    have h2:∑n∈Finset.Icc 1 M,a0 n/Real.sqrt (n:ℝ)≤
        2*Real.sqrt (M:ℝ)* (Real.log (2* (M:ℝ))+1):=by
      refine h1.trans (mul_le_mul_of_nonneg_left c0 (by positivity))
    calc (∑n∈Finset.Icc 1 M,a0 n/Real.sqrt (n:ℝ))^2
        ≤ (2*Real.sqrt (M:ℝ)* (Real.log (2* (M:ℝ))+1))^2:=
          pow_le_pow_left₀ ht h2 2
      _=4* (Real.sqrt (M:ℝ)^2)* (Real.log (2* (M:ℝ))+1)^2:=by ring
      _=4* (M:ℝ)* (Real.log (2* (M:ℝ))+1)^2:=by rw [Real.sq_sqrt b4]
  have hr:=bo hM
  have hA: (M:ℝ)* (Real.log (2* (M:ℝ))+1)^2≤
      (M:ℝ)* (Real.log (2* (M:ℝ))+1)^3:=by
    apply mul_le_mul_of_nonneg_left _ b4
    nlinarith [mul_nonneg (sq_nonneg (Real.log (2* (M:ℝ))+1)) (sub_nonneg.2 e3)]
  rw [h4,h6]
  linarith [es,hl,hr]
private lemma h9 (m n:ℕ):a0 (m*n)≤a0 m*a0 n:=by
  rw [aJ,aJ,aJ,Nat.divisors_mul]
  exact_mod_cast Finset.card_mul_le
private lemma fK {M:ℕ} (hM:1≤M):
    ∑n∈Finset.Icc 1 M,a0 n/ (n:ℝ)≤ (Real.log M+1)^2:=by
  have b1:0≤Real.log (M:ℝ)+1:=by
    have :=Real.log_nonneg (show (1:ℝ)≤M by exact_mod_cast hM);linarith
  have h:=aV (N:=M) (fun n=>1/ (n:ℝ))
  have b4:∑n∈Finset.Icc 1 M,a0 n/ (n:ℝ)=
      ∑n∈Finset.Icc 1 M,a0 n* (1/ (n:ℝ)):=by
    refine Finset.sum_congr rfl fun n _=>by ring
  rw [b4,h]
  calc ∑a∈Finset.Icc 1 M,∑b∈Finset.Icc 1 (M/a),1/ ((a*b:ℕ):ℝ)
      =∑a∈Finset.Icc 1 M,(1/ (a:ℝ))*∑b∈Finset.Icc 1 (M/a),1/ (b:ℝ):=by
        refine Finset.sum_congr rfl fun a _=> ?_
        rw [Finset.mul_sum];refine Finset.sum_congr rfl fun b _=> ?_
        push_cast;rw [one_div_mul_one_div]
    _≤∑a∈Finset.Icc 1 M,(1/ (a:ℝ))* (Real.log M+1):=by
        refine Finset.sum_le_sum fun a ha=> ?_
        have b3:=(Finset.mem_Icc.mp ha)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have b2:1≤M/a:=(Nat.one_le_div_iff (by omega)).2 b3.2
        refine (aA _ b2).trans ?_
        have :Real.log ((M/a:ℕ):ℝ)≤Real.log M:=
          Real.log_le_log (by exact_mod_cast (by omega :0<M/a))
            (by exact_mod_cast Nat.div_le_self M a)
        linarith
    _=(∑a∈Finset.Icc 1 M,1/ (a:ℝ))* (Real.log M+1):=by rw [Finset.sum_mul]
    _≤ (Real.log M+1)* (Real.log M+1):=
        mul_le_mul_of_nonneg_right (aA M hM) b1
    _=(Real.log M+1)^2:=by ring
private lemma g3 {M:ℕ} (hM:1≤M):
    ∑n∈Finset.Icc 1 M,a0 n^2≤ (M:ℝ)* (Real.log M+1)^3:=by
  have b4:0≤Real.log (M:ℝ):=Real.log_nonneg (by exact_mod_cast hM)
  have h:=aV (N:=M) (fun n=>a0 n)
  have b3:∑n∈Finset.Icc 1 M,a0 n^2=∑n∈Finset.Icc 1 M,a0 n*a0 n:=by
    refine Finset.sum_congr rfl fun n _=>by ring
  rw [b3,h]
  calc ∑a∈Finset.Icc 1 M,∑b∈Finset.Icc 1 (M/a),a0 (a*b)
      ≤∑a∈Finset.Icc 1 M,∑b∈Finset.Icc 1 (M/a),a0 a*a0 b:=
        Finset.sum_le_sum fun a _=>Finset.sum_le_sum fun b _=>h9 a b
    _=∑a∈Finset.Icc 1 M,a0 a*∑b∈Finset.Icc 1 (M/a),a0 b:=by
        refine Finset.sum_congr rfl fun a _=> (Finset.mul_sum _ _ _).symm
    _≤∑a∈Finset.Icc 1 M,a0 a* ((M:ℝ)/a* (Real.log M+1)):=by
        refine Finset.sum_le_sum fun a ha=> ?_
        have b2:=Finset.mem_Icc.mp ha
        apply mul_le_mul_of_nonneg_left _ (ak a)
        have b1:1≤M/a:=(Nat.one_le_div_iff (by omega)).2 b2.2
        refine (c8 b1).trans ?_
        have h1: ((M/a:ℕ):ℝ)≤ (M:ℝ)/a:=Nat.cast_div_le
        have h2:Real.log ((M/a:ℕ):ℝ)≤Real.log M:=
          Real.log_le_log (by exact_mod_cast (by omega :0<M/a))
            (by exact_mod_cast Nat.div_le_self M a)
        have h3:0≤Real.log ((M/a:ℕ):ℝ)+1:=by
          have :=Real.log_nonneg (show (1:ℝ)≤ ((M/a:ℕ):ℝ) by exact_mod_cast b1);linarith
        calc ((M/a:ℕ):ℝ)* (Real.log ((M/a:ℕ):ℝ)+1)
            ≤ (M:ℝ)/a* (Real.log ((M/a:ℕ):ℝ)+1):=mul_le_mul_of_nonneg_right h1 h3
          _≤ (M:ℝ)/a* (Real.log M+1):=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _=(M:ℝ)* (Real.log M+1)*∑a∈Finset.Icc 1 M,a0 a/a:=by
        rw [Finset.mul_sum];refine Finset.sum_congr rfl fun a _=>by ring
    _≤ (M:ℝ)* (Real.log M+1)* (Real.log M+1)^2:=
        mul_le_mul_of_nonneg_left (fK hM) (by positivity)
    _=(M:ℝ)* (Real.log M+1)^3:=by ring
private lemma cB {g:ℝ→ℝ} {L T p q:ℝ} (b2:L≤T):
    ∫t in L..T,(Set.Ico p q).indicator g t=
      if max L p≤ min T q then ∫t in (max L p)..(min T q),g t else 0:=by
  rw [intervalIntegral.integral_of_le b2,setIntegral_indicator measurableSet_Ico]
  have b1: (Set.Ioc L T∩Set.Ico p q:Set ℝ)=ᵐ[volume]
      (Set.Ioc (max L p) (min T q):Set ℝ):=by
    have h1: (Set.Ioc L T∩Set.Ico p q:Set ℝ)=ᵐ[volume] (Set.Ico L T∩Set.Ico p q:Set ℝ):=
      (Ico_ae_eq_Ioc (a:=L) (b:=T)).symm.inter (EventuallyEq.refl _ _)
    rw [Set.Ico_inter_Ico] at h1
    exact h1.trans Ico_ae_eq_Ioc
  rw [setIntegral_congr_set b1]
  split_ifs with h
  · rw [intervalIntegral.integral_of_le h]
  · rw [Set.Ioc_eq_empty (fun h'=>h h'.le)];simp
private lemma f1 {ω:ℝ} (b1:ω≠0) (u v:ℝ):
    |∫t in u..v,Real.cos (ω*t)| ≤2/ |ω| :=by
  rw [intervalIntegral.integral_comp_mul_left Real.cos b1,integral_cos,smul_eq_mul,abs_mul,
    abs_inv,div_eq_mul_inv,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (abs_nonneg ω))
  rw [abs_le];constructor <;>linarith [Real.neg_one_le_sin (ω*v),Real.sin_le_one (ω*v),
    Real.neg_one_le_sin (ω*u),Real.sin_le_one (ω*u)]
private lemma e8 {ω c:ℝ} (b2:ω≠0) (hc:0≤c) {L T p q:ℝ}
    (b1:L≤T):
    |∫t in L..T,(Set.Ico p q).indicator (fun t=>c*Real.cos (ω*t)) t| ≤c* (2/ |ω|):=by
  rw [cB b1]
  split_ifs
  · rw [intervalIntegral.integral_const_mul,abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (f1 b2 _ _) hc
  · rw [abs_zero];positivity
private lemma ef {c:ℝ} (hc:0≤c) {L T p q:ℝ} (b1:L≤T):
    ∫t in L..T,(Set.Ico p q).indicator (fun _=>c) t≤c*max (q-p) 0:=by
  rw [cB b1]
  split_ifs with h
  · rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ hc
    have :min T q-max L p≤q-p:=by
      have :=min_le_right T q;have :=le_max_right L p;linarith
    exact this.trans (le_max_left _ _)
  · exact mul_nonneg hc (le_max_right _ _)
private lemma eS (S S':Set ℝ) (f g:ℝ→ℂ) (t:ℝ):
    (S.indicator f t*star (S'.indicator g t)).re=
      (S∩S').indicator (fun s=> (f s*star (g s)).re) t:=by
  by_cases h:t∈S<;>by_cases h':t∈S'<;>simp [h,h']
private lemma ba (z:ℂ): ‖z‖ ^2=(z*star z).re:=by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re]
  simp
private noncomputable def F (α β:ℝ) (M:ℕ) (t:ℝ):ℂ:=
  ∑n∈Finset.Icc 1 M,(Set.Ico (2*Real.pi*n*α) (2*Real.pi*n*β)).indicator (a n) t
private lemma gG {m n:ℕ} (hm:1≤ m) (hn:1≤n) (s:ℝ):
    (a m s*star (a n s)).re=a0 m*a0 n/Real.sqrt ((m*n:ℕ):ℝ)*
      Real.cos ((Real.log (n:ℝ)-Real.log (m:ℝ))*s):=by
  have key:∀r θ:ℝ,((r:ℂ)*Complex.exp (Complex.I* (θ:ℂ))).re=r*Real.cos θ:=
    fun r θ=>by rw [Complex.re_ofReal_mul,Complex.exp_re];simp
  rw [dv hm hn s];exact key _ _
private lemma gU {α β:ℝ} (h3:α≤β) {M:ℕ} (hM:1≤M) {L T:ℝ}
    (b1:L≤T):
    ∫t in L..T, ‖F α β M t‖ ^2≤
      2*Real.pi* (β-α)*∑n∈Finset.Icc 1 M,a0 n^2+
        160* (M:ℝ)* (Real.log (2* (M:ℝ))+1)^3:=by
  have h4: (fun t=> ‖F α β M t‖ ^2)=fun t=>∑m∈Finset.Icc 1 M,∑n∈Finset.Icc 1 M,
      (Set.Ico (2*Real.pi*m*α) (2*Real.pi*m*β)∩
        Set.Ico (2*Real.pi*n*α) (2*Real.pi*n*β)).indicator
        (fun s=> (a m s*star (a n s)).re) t:=by
    funext t
    rw [ba,F,star_sum,Finset.sum_mul_sum,Complex.re_sum]
    refine Finset.sum_congr rfl fun m _=> ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _=> ?_
    exact eS _ _ _ _ t
  have b4:∀ (S:Set ℝ),MeasurableSet S→∀ (g:ℝ→ℝ),Continuous g→
      IntervalIntegrable (S.indicator g) volume L T:=by
    intro S hS g hg
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le b1]
    exact (hg.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hS
  have b3:∀m n,Continuous (fun s=> (a m s*star (a n s)).re):=fun m n=>
    Complex.continuous_re.comp ((bt m).mul (continuous_star.comp (bt n)))
  rw [h4,intervalIntegral.integral_finsetSum (fun m _=>aq _ _
    (fun n _=>b4 _ (measurableSet_Ico.inter measurableSet_Ico) _ (b3 m n)))]
  have h0:∀m∈Finset.Icc 1 M,∀n∈Finset.Icc 1 M,
      ∫t in L..T,(Set.Ico (2*Real.pi*m*α) (2*Real.pi*m*β)∩
        Set.Ico (2*Real.pi*n*α) (2*Real.pi*n*β)).indicator
        (fun s=> (a m s*star (a n s)).re) t≤
      (if m=n then 2*Real.pi* (β-α)*a0 n^2 else 0)+
        (if m≠n then av m n else 0):=by
    intro m hm n hn
    have c0:=(Finset.mem_Icc.mp hm).1
    have h6:=(Finset.mem_Icc.mp hn).1
    have e3: (0:ℝ)< (m:ℝ):=Nat.cast_pos.mpr (by omega)
    have es: (0:ℝ)< (n:ℝ):=Nat.cast_pos.mpr (by omega)
    by_cases b2:m=n
    · subst b2
      simp only [ne_eq,not_true_eq_false,↓reduceIte,add_zero,Set.inter_self]
      have hg: (fun s=> (a m s*star (a m s)).re)=fun _=>a0 m^2/ (m:ℝ):=
        funext (iE c0)
      rw [hg]
      refine (ef (by positivity) b1).trans (le_of_eq ?_)
      have hl:0≤2*Real.pi*m* (β-α):=
        mul_nonneg (by positivity) (sub_nonneg.2 h3)
      rw [max_eq_left (by linarith)]
      field_simp
    · simp only [ne_eq,b2,not_false_eq_true,↓reduceIte,zero_add]
      have hh:Real.log (n:ℝ)-Real.log (m:ℝ)≠0:=by
        intro h
        have :Real.log (n:ℝ)=Real.log (m:ℝ):=by linarith
        have :=Real.log_injOn_pos (Set.mem_Ioi.2 es) (Set.mem_Ioi.2 e3) this
        exact b2 (by exact_mod_cast this.symm)
      have hg: (fun s=> (a m s*star (a n s)).re)=fun s=>
          a0 m*a0 n/Real.sqrt ((m*n:ℕ):ℝ)*
            Real.cos ((Real.log (n:ℝ)-Real.log (m:ℝ))*s):=funext (gG c0 h6)
      rw [hg,Set.Ico_inter_Ico]
      exact (le_abs_self _).trans (e8 hh
        (div_nonneg (mul_nonneg (ak m) (ak n)) (Real.sqrt_nonneg _)) b1)
  have h5:∀m∈Finset.Icc 1 M,∫t in L..T,∑n∈Finset.Icc 1 M,
      (Set.Ico (2*Real.pi*m*α) (2*Real.pi*m*β)∩
        Set.Ico (2*Real.pi*n*α) (2*Real.pi*n*β)).indicator
        (fun s=> (a m s*star (a n s)).re) t≤
      ∑n∈Finset.Icc 1 M,((if m=n then 2*Real.pi* (β-α)*a0 n^2 else 0)+
        (if m≠n then av m n else 0)):=by
    intro m hm
    rw [intervalIntegral.integral_finsetSum (fun n _=>
      b4 _ (measurableSet_Ico.inter measurableSet_Ico) _ (b3 m n))]
    exact Finset.sum_le_sum fun n hn=>h0 m hm n hn
  refine (Finset.sum_le_sum h5).trans ?_
  simp only [Finset.sum_add_distrib]
  have gn:∑m∈Finset.Icc 1 M,∑n∈Finset.Icc 1 M,
      (if m=n then 2*Real.pi* (β-α)*a0 n^2 else 0)=
      2*Real.pi* (β-α)*∑n∈Finset.Icc 1 M,a0 n^2:=by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm=> ?_
    rw [Finset.sum_ite_eq]
    simp [hm]
  rw [gn]
  linarith [i3 hM]
private noncomputable def term (n:ℕ) (t:ℝ):ℂ:=(W (2*Real.pi*n/t):ℂ)*a n t
private noncomputable def EN (N:ℕ) (t:ℝ):ℂ:=∑n∈Finset.range (N+1),term n t
private noncomputable def a7 (N:ℕ) (x t:ℝ):ℂ:=
  ∑n∈Finset.range (N+1),((cc n x t:ℝ):ℂ)*a n t
private noncomputable def Bd (N:ℕ):ℝ:=∑n∈Finset.range (N+1),a0 n
private lemma ca (N:ℕ) (x t:ℝ): ‖a7 N x t‖ ≤Bd N:=by
  unfold a7 Bd
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _=> ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc |cc n x t| * ‖a n t‖ ≤1*a0 n:=
        mul_le_mul (dJ n x t) (cj n t) (norm_nonneg _) zero_le_one
    _=a0 n:=one_mul _
private lemma dE (N:ℕ) (t:ℝ): ‖EN N t‖ ≤Bd N:=by
  unfold EN Bd term
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _=> ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc |W (2*Real.pi*n/t)| * ‖a n t‖ ≤1*a0 n:=
        mul_le_mul (gY _) (cj n t) (norm_nonneg _) zero_le_one
    _=a0 n:=one_mul _
private lemma eZ (N:ℕ):Measurable (fun p:ℝ×ℝ=>a7 N p.2 p.1):=by
  unfold a7
  refine Finset.measurable_sum _ fun n _=> ?_
  exact (Complex.measurable_ofReal.comp (cJ n)).mul
    ((bt n).measurable.comp measurable_fst)
private lemma gp (N:ℕ) (t:ℝ):Measurable (fun x=>a7 N x t):=by
  unfold a7
  exact Finset.measurable_sum _ fun n _=>
    (Complex.measurable_ofReal.comp (dg n t)).mul measurable_const
private lemma d7 (n:ℕ):Measurable (term n):=by
  unfold term
  exact (Complex.measurable_ofReal.comp (i1.comp
    (measurable_const.div measurable_id))).mul (bt n).measurable
private lemma gL (N:ℕ):Measurable (EN N):=by
  unfold EN
  exact Finset.measurable_sum _ fun n _=>d7 n
private lemma g7 (N:ℕ) {t:ℝ} (ht:0<t):
    EN N t=∫x,((phi x:ℝ):ℂ)*a7 N x t:=by
  have b1:∀n∈Finset.range (N+1),
      Integrable (fun x=> ((phi x:ℝ):ℂ)* (((cc n x t:ℝ):ℂ)*a n t)):=by
    intro n _
    have :=(Complex.ofRealCLM.integrable_comp (fo n t)).mul_const (a n t)
    refine this.congr (Eventually.of_forall fun x=> ?_)
    simp only [Complex.ofRealCLM_apply];push_cast;ring
  have b2: (fun x=> ((phi x:ℝ):ℂ)*a7 N x t)=fun x=>∑n∈Finset.range (N+1),
      ((phi x:ℝ):ℂ)* (((cc n x t:ℝ):ℂ)*a n t):=by
    funext x;unfold a7;rw [Finset.mul_sum]
  rw [b2,integral_finsetSum _ b1]
  unfold EN
  refine Finset.sum_congr rfl fun n _=> ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [term,a_zero]
  · have h1: (fun x=> ((phi x:ℝ):ℂ)* (((cc n x t:ℝ):ℂ)*a n t))=
        fun x=> ((phi x*cc n x t:ℝ):ℂ)*a n t:=by
      funext x;push_cast;ring
    rw [h1,integral_mul_const,integral_complex_ofReal,fX hn ht]
    rfl
private lemma gN (N:ℕ) {t:ℝ} (ht:0<t):
    ‖EN N t‖ ^2≤∫x,phi x* ‖a7 N x t‖ ^2:=by
  have b1:Measurable (fun x=> ‖a7 N x t‖):=(gp N t).norm
  have b2:Integrable (fun x=>phi x* ‖a7 N x t‖):=by
    refine (aL.mul_const (Bd N)).mono'
      (bf.measurable.mul b1).aestronglyMeasurable (Eventually.of_forall fun x=> ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ao x) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (ca N x t) (ao x)
  have b3:Integrable (fun x=>phi x* ‖a7 N x t‖ ^2):=by
    refine (aL.mul_const (Bd N^2)).mono'
      (bf.measurable.mul (b1.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun x=> ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ao x) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ca N x t) 2)
      (ao x)
  obtain ⟨c,hc⟩:∃c,c=∫x,phi x* ‖a7 N x t‖ :=⟨_,rfl⟩
  have b4: ‖EN N t‖ ≤c:=by
    rw [g7 N ht,hc]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1;funext x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ao x)]
  have es:0≤∫x,phi x* (‖a7 N x t‖ -c)^2:=
    integral_nonneg fun x=>mul_nonneg (ao x) (sq_nonneg _)
  have e3:∫x,phi x* (‖a7 N x t‖ -c)^2=(∫x,phi x* ‖a7 N x t‖ ^2)-c^2:=by
    have h1: (fun x=>phi x* (‖a7 N x t‖ -c)^2)=fun x=>
        (phi x* ‖a7 N x t‖ ^2-2*c* (phi x* ‖a7 N x t‖))+c^2*phi x:=by
      funext x;ring
    have c0:Integrable (fun x=>phi x* ‖a7 N x t‖ ^2-2*c* (phi x* ‖a7 N x t‖)):=
      b3.sub (b2.const_mul _)
    rw [h1,integral_add c0 (aL.const_mul _),
      integral_sub b3 (b2.const_mul _),integral_const_mul,integral_const_mul,c7,←hc]
    ring
  have : ‖EN N t‖ ^2≤c^2:=pow_le_pow_left₀ (norm_nonneg _) b4 2
  linarith
private noncomputable def al (x:ℝ):ℝ:=min 1 (Real.exp (-x))
private noncomputable def be (x:ℝ):ℝ:=max 1 (Real.exp (-x))
private lemma dQ (x:ℝ):0<al x:=lt_min one_pos (Real.exp_pos _)
private lemma iW (x:ℝ):al x≤be x:=min_le_max
private lemma da (p q t:ℝ) (hpq:p≤q):
    ((if p≤t then (1:ℝ) else 0)- (if q≤t then 1 else 0))=
      (Set.Ico p q).indicator (fun _=> (1:ℝ)) t:=by
  rcases le_or_gt p t with h1 | h1<;>rcases le_or_gt q t with h2 | h2
  · rw [if_pos h1,if_pos h2,Set.indicator_of_notMem (fun h=> (not_lt.2 h2) h.2)];norm_num
  · rw [if_pos h1,if_neg (not_le.2 h2),Set.indicator_of_mem (show t∈Set.Ico p q from ⟨h1,h2⟩)];norm_num
  · exfalso;linarith
  · rw [if_neg (not_le.2 h1),if_neg (not_le.2 h2),
      Set.indicator_of_notMem (fun h=> (not_le.2 h1) h.1)];norm_num
private lemma dN (S:Set ℝ) (f:ℝ→ℂ) (t:ℝ):
    ((S.indicator (fun _=> (1:ℝ)) t:ℝ):ℂ)*f t=S.indicator f t:=by
  by_cases h:t∈S<;>simp [h]
private lemma iX (n:ℕ) (x t:ℝ):
    ((cc n x t:ℝ):ℂ)*a n t=(if x≤0 then (1:ℂ) else -1)*
      (Set.Ico (2*Real.pi*n*al x) (2*Real.pi*n*be x)).indicator (a n) t:=by
  have hp:0≤2*Real.pi*n:=by positivity
  unfold cc al be
  by_cases hx:x≤0
  · have he:1≤Real.exp (-x):=Real.one_le_exp (by linarith)
    rw [if_pos hx,min_eq_left he,max_eq_right he,mul_one,one_mul,
      da _ _ t (le_mul_of_one_le_right hp he),dN]
  · have he:Real.exp (-x)≤1:=Real.exp_le_one_iff.2 (by linarith)
    rw [if_neg hx,min_eq_right he,max_eq_left he,mul_one,
      show ((if 2*Real.pi*n≤t then (1:ℝ) else 0)-
          (if 2*Real.pi*n*Real.exp (-x)≤t then 1 else 0))=
        -((if 2*Real.pi*n*Real.exp (-x)≤t then (1:ℝ) else 0)-
          (if 2*Real.pi*n≤t then 1 else 0)) by ring,
      da _ _ t (mul_le_of_le_one_right hp he),Complex.ofReal_neg,neg_mul,dN,
      neg_one_mul]
private lemma gM (N:ℕ) (x:ℝ) {T t:ℝ} (b4:t≤T):
    ‖a7 N x t‖ = ‖F (al x) (be x) (min N ⌊T/ (2*Real.pi*al x)⌋₊) t‖ :=by
  have hsum:a7 N x t=(if x≤0 then (1:ℂ) else -1)*∑n∈Finset.range (N+1),
      (Set.Ico (2*Real.pi*n*al x) (2*Real.pi*n*be x)).indicator (a n) t:=by
    unfold a7;rw [Finset.mul_sum];exact Finset.sum_congr rfl fun n _=>iX n x t
  have hσ: ‖(if x≤0 then (1:ℂ) else -1)‖ =1:=by split_ifs <;>simp
  rw [hsum,norm_mul,hσ,one_mul]
  congr 1
  unfold F
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_range]
    have :=min_le_left N ⌊T/ (2*Real.pi*al x)⌋₊
    omega
  · intro n hn b2
    simp only [Finset.mem_range] at hn
    simp only [Finset.mem_Icc,not_and_or,not_le] at b2
    rcases Nat.eq_zero_or_pos n with rfl | b3
    · simp
    · have hK: ⌊T/ (2*Real.pi*al x)⌋₊<n:=by omega
      have b1:=(Nat.floor_lt' (by omega)).1 hK
      have c0:=dQ x
      rw [div_lt_iff₀ (by positivity)] at b1
      exact Set.indicator_of_notMem (fun h=>by
        have :=h.1
        nlinarith) _
private lemma gR (N:ℕ) (x:ℝ) {T:ℝ} (hT:2*Real.pi≤T):
    ∫t in (2*Real.pi)..T, ‖a7 N x t‖ ^2≤
      27*Real.exp (5* |x|)* (T* (Real.log T+1)^3):=by
  set M:=min N ⌊T/ (2*Real.pi*al x)⌋₊ with hv
  have b3:∫t in (2*Real.pi)..T, ‖a7 N x t‖ ^2=
      ∫t in (2*Real.pi)..T, ‖F (al x) (be x) M t‖ ^2:=by
    refine intervalIntegral.integral_congr fun t ht=> ?_
    rw [Set.uIcc_of_le hT] at ht
    rw [gM N x ht.2]
  rw [b3]
  have h6:1≤T:=by linarith [Real.pi_gt_three]
  have h5:0<T:=by linarith
  have hA:0≤Real.log T:=Real.log_nonneg h6
  have hl:1≤Real.exp |x| :=Real.one_le_exp (abs_nonneg x)
  have b4:0≤27*Real.exp (5* |x|)* (T* (Real.log T+1)^3):=by positivity
  rcases Nat.eq_zero_or_pos M with h4 | b1
  · calc ∫t in (2*Real.pi)..T, ‖F (al x) (be x) M t‖ ^2=0:=by simp [F,h4]
      _≤_:=b4
  · refine (gU (iW x) b1 hT).trans ?_
    have hh:=g3 b1
    have hr:=dQ x
    set u:=Real.exp |x| with hu
    set ℓ:=Real.log T+1 with b2
    set m:ℝ:=(M:ℝ) with hm
    have hK:1≤ m:=by rw [hm];exact_mod_cast b1
    have e3:1≤al x*u:=by
      unfold al
      rcases min_choice 1 (Real.exp (-x)) with h | h<;>rw [h]
      · linarith
      · rw [hu,←Real.exp_add];exact Real.one_le_exp (by linarith [le_abs_self x])
    have hC:be x-al x≤u:=by
      have :be x≤u:=max_le hl (Real.exp_le_exp.2 (neg_le_abs x))
      linarith
    have hM:m≤T*u/ (2*Real.pi):=by
      have h1:m≤ (⌊T/ (2*Real.pi*al x)⌋₊:ℝ):=by
        rw [hm];exact_mod_cast min_le_right _ _
      have h2: (⌊T/ (2*Real.pi*al x)⌋₊:ℝ)≤T/ (2*Real.pi*al x):=
        Nat.floor_le (by positivity)
      have h3:T/ (2*Real.pi*al x)≤T*u/ (2*Real.pi):=by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have :=mul_le_mul_of_nonneg_left e3 (by positivity :0≤T* (2*Real.pi))
        nlinarith
      linarith
    have h0:Real.log (2*m)+1≤ℓ*u:=by
      have es:2*m≤T*u:=by
        have :T*u/ (2*Real.pi)≤T*u/2:=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Real.pi_gt_three])
        linarith
      have hH:Real.log (2*m)≤Real.log T+ |x| :=by
        have :=Real.log_le_log (by positivity) es
        rwa [Real.log_mul h5.ne' (by positivity),hu,Real.log_exp] at this
      have hn: |x| +1≤u:=Real.add_one_le_exp |x|
      have c0:1≤ℓ:=by rw [b2];linarith
      nlinarith [mul_le_mul_of_nonneg_left hn (by linarith : (0:ℝ)≤ℓ),
        mul_le_mul_of_nonneg_right c0 (abs_nonneg x)]
    have hF:1≤Real.log (2*m)+1:=by
      have :=Real.log_nonneg (show (1:ℝ)≤2*m by linarith);linarith
    have hJ:∑n∈Finset.Icc 1 M,a0 n^2≤ m* (Real.log (2*m)+1)^3:=by
      refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      refine pow_le_pow_left₀ ?_ ?_ 3
      · have :=Real.log_nonneg (show (1:ℝ)≤ m by linarith);linarith
      · have :=Real.log_le_log (by linarith) (show m≤2*m by linarith);linarith
    have hz: (Real.log (2*m)+1)^3≤ (ℓ*u)^3:=pow_le_pow_left₀ (by linarith) h0 3
    have hB:0≤∑n∈Finset.Icc 1 M,a0 n^2:=
      Finset.sum_nonneg fun n _=>sq_nonneg _
    have gn:u+80/Real.pi≤27*u:=by
      have :80/Real.pi≤26:=by
        rw [div_le_iff₀ Real.pi_pos];linarith [Real.pi_gt_d2]
      linarith
    have hE:0≤ℓ:=by rw [b2];linarith
    calc 2*Real.pi* (be x-al x)*∑n∈Finset.Icc 1 M,a0 n^2+
          160*m* (Real.log (2*m)+1)^3
        ≤2*Real.pi*u* (m* (Real.log (2*m)+1)^3)+
          160*m* (Real.log (2*m)+1)^3:=by
          gcongr
      _=(2*Real.pi*u+160)*m* (Real.log (2*m)+1)^3:=by ring
      _≤ (2*Real.pi*u+160)* (T*u/ (2*Real.pi))* (ℓ*u)^3:=by
          gcongr
      _=(u+80/Real.pi)* (u^4*T*ℓ^3):=by
          field_simp;ring
      _≤ (27*u)* (u^4*T*ℓ^3):=mul_le_mul_of_nonneg_right gn (by positivity)
      _=27*Real.exp (5* |x|)* (T*ℓ^3):=by
          rw [show 5* |x| =((5:ℕ):ℝ)* |x| by norm_num,Real.exp_nat_mul,←hu];ring
private lemma i9 (N:ℕ) {T:ℝ} (hT:2*Real.pi≤T):
    IntervalIntegrable (fun t=>∫x,phi x* ‖a7 N x t‖ ^2) volume (2*Real.pi) T∧
    ∫t in (2*Real.pi)..T,∫x,phi x* ‖a7 N x t‖ ^2=
      ∫x,phi x*∫t in (2*Real.pi)..T, ‖a7 N x t‖ ^2∧
    Integrable (fun x=>phi x*∫t in (2*Real.pi)..T, ‖a7 N x t‖ ^2):=by
  have hle:2*Real.pi≤T:=hT
  have b4:IsFiniteMeasure (volume.restrict (Set.Ioc (2*Real.pi) T)):=
    ⟨by rw [Measure.restrict_apply_univ];exact measure_Ioc_lt_top⟩
  let f:ℝ→ℝ→ℝ:=fun t x=>phi x* ‖a7 N x t‖ ^2
  have b2:Measurable (Function.uncurry f):=by
    have h1:Measurable (fun p:ℝ×ℝ=>phi p.2):=bf.measurable.comp measurable_snd
    have h2:Measurable (fun p:ℝ×ℝ=> ‖a7 N p.2 p.1‖ ^2):=
      ((eZ N).norm).pow_const 2
    exact h1.mul h2
  have hint:Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc (2*Real.pi) T)).prod volume):=by
    have hb:Integrable (fun p:ℝ×ℝ=> (Bd N^2)*phi p.2)
        ((volume.restrict (Set.Ioc (2*Real.pi) T)).prod volume):=
      (integrable_const (Bd N^2)).mul_prod aL
    refine hb.mono' b2.aestronglyMeasurable (Eventually.of_forall fun p=> ?_)
    show ‖phi p.2* ‖a7 N p.2 p.1‖ ^2‖ ≤Bd N^2*phi p.2
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ao _) (sq_nonneg _)),mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ca N _ _) 2)
      (ao _)
  have b3:=integral_integral_swap hint
  have hL:=hint.integral_prod_left
  have hR:=hint.integral_prod_right
  have b1:∀x,∫t in Set.Ioc (2*Real.pi) T,f t x=
      phi x*∫t in (2*Real.pi)..T, ‖a7 N x t‖ ^2:=by
    intro x
    rw [intervalIntegral.integral_of_le hle]
    exact integral_const_mul _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact hL
  · rw [intervalIntegral.integral_of_le hle]
    refine b3.trans ?_
    exact integral_congr_ae (Eventually.of_forall b1)
  · exact hR.congr (Eventually.of_forall b1)
private lemma g4 {N:ℕ} (hN:1≤N):
    ∑' k:ℕ,1/ ((k:ℝ)+N+1)^2≤1/ (N:ℝ):=by
  have b1: (0:ℝ)<N:=by exact_mod_cast hN
  have key:∀K:ℕ,∑k∈Finset.range K,1/ ((k:ℝ)+N+1)^2≤
      1/ (N:ℝ)-1/ ((K:ℝ)+N):=by
    intro K
    induction K with
    | zero=>simp
    | succ K ih=>
      rw [Finset.sum_range_succ]
      have hp: (0:ℝ)< (K:ℝ)+N:=by positivity
      have h1:1/ ((K:ℝ)+N+1)^2≤1/ ((K:ℝ)+N)-1/ (((K+1:ℕ):ℝ)+N):=by
        have e:1/ ((K:ℝ)+N)-1/ (((K+1:ℕ):ℝ)+N)=
            1/ (((K:ℝ)+N)* ((K:ℝ)+N+1)):=by
          push_cast;field_simp;ring
        rw [e]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      linarith
  refine Real.tsum_le_of_sum_range_le (fun k=>by positivity) fun K=> ?_
  have hK:0≤1/ ((K:ℝ)+N):=by positivity
  linarith [key K]
private lemma iB {T t:ℝ} (b1:0<t) (b2:t≤T) {n:ℕ}
    (hn:Real.exp 12*T≤n): ‖term n t‖ ≤T^3/ (n:ℝ)^2:=by
  have b4:0<T:=lt_of_lt_of_le b1 b2
  have c0: (0:ℝ)<n:=lt_of_lt_of_le (by positivity) hn
  have hy:Real.exp 12≤2*Real.pi*n/t:=by
    rw [le_div_iff₀ b1]
    have h1:Real.exp 12*t≤Real.exp 12*T:=mul_le_mul_of_nonneg_left b2 (Real.exp_pos _).le
    have h2: (n:ℝ)≤2*Real.pi*n:=by nlinarith [Real.pi_gt_three]
    linarith
  have b3:1<2*Real.pi*n/t:=
    lt_of_lt_of_le (by linarith [Real.add_one_le_exp (12:ℝ)]: (1:ℝ)<Real.exp 12) hy
  have hW:W (2*Real.pi*n/t)=-V (2*Real.pi*n/t):=by
    unfold W;rw [if_neg (not_le.2 b3)];ring
  unfold term
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hW,abs_neg,abs_of_nonneg (dK _)]
  have hV:=gC hy
  have ha: ‖a n t‖ ≤n:=(cj n t).trans (gJ n)
  calc V (2*Real.pi*n/t)* ‖a n t‖ ≤1/ (2*Real.pi*n/t)^3*n:=
        mul_le_mul hV ha (norm_nonneg _) (by positivity)
    _=t^3/ ((2*Real.pi)^3* (n:ℝ)^2):=by field_simp
    _≤T^3/ (n:ℝ)^2:=by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1:t^3≤T^3:=pow_le_pow_left₀ b1.le b2 3
        have h2: (1:ℝ)≤ (2*Real.pi)^3:=one_le_pow₀ (by linarith [Real.pi_gt_three])
        calc t^3* (n:ℝ)^2≤T^3* (n:ℝ)^2:=mul_le_mul_of_nonneg_right h1 (by positivity)
          _≤T^3* ((2*Real.pi)^3* (n:ℝ)^2):=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h2) (by positivity)
private lemma bx {T:ℝ} (b3:1≤T) {t:ℝ} (h3:0<t) (h4:t≤T):
    Summable (fun n=>term n t)∧ ‖E t-EN ⌈Real.exp 12*T^3⌉₊ t‖ ≤1:=by
  set N:=⌈Real.exp 12*T^3⌉₊ with hN
  have gn:0<T:=by linarith
  have b2:Real.exp 12*T^3≤N:=Nat.le_ceil _
  have h0:T≤T^3:=by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ b3: (1:ℝ)≤T^2) gn.le]
  have es:1≤N:=by
    have : (1:ℝ)≤N:=le_trans
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (one_le_pow₀ b3)) b2
    exact_mod_cast this
  have c0:T^3≤N:=
    le_trans (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))) b2
  have hbound:∀k:ℕ, ‖term (k+ (N+1)) t‖ ≤T^3* (1/ ((k:ℝ)+N+1)^2):=by
    intro k
    have hk:Real.exp 12*T≤ ((k+ (N+1):ℕ):ℝ):=by
      push_cast
      have :Real.exp 12*T≤Real.exp 12*T^3:=
        mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
      have h6: (0:ℝ)≤k:=Nat.cast_nonneg k
      linarith
    refine (iB h3 h4 hk).trans (le_of_eq ?_)
    push_cast;ring
  have b1:Summable (fun k:ℕ=>T^3* (1/ ((k:ℝ)+N+1)^2)):=by
    refine Summable.mul_left _ ?_
    have :=(summable_nat_add_iff (N+1)).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine this.congr fun k=> ?_
    push_cast;ring
  have h5:Summable (fun k=>term (k+ (N+1)) t):=Summable.of_norm_bounded b1 hbound
  have hs:Summable (fun n=>term n t):=(summable_nat_add_iff (N+1)).1 h5
  refine ⟨hs, ?_⟩
  have hE:E t=∑' n,term n t:=rfl
  have e3:EN N t=∑n∈Finset.range (N+1),term n t:=rfl
  have heq:E t-EN N t=∑' k,term (k+ (N+1)) t:=by
    rw [hE,e3,←hs.sum_add_tsum_nat_add (N+1)];ring
  have b4:Summable (fun k=> ‖term (k+ (N+1)) t‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hbound b1
  rw [heq]
  calc ‖∑' k,term (k+ (N+1)) t‖ ≤∑' k, ‖term (k+ (N+1)) t‖ :=norm_tsum_le_tsum_norm b4
    _≤∑' k:ℕ,T^3* (1/ ((k:ℝ)+N+1)^2):=Summable.tsum_le_tsum hbound b4 b1
    _=T^3*∑' k:ℕ,1/ ((k:ℝ)+N+1)^2:=tsum_mul_left
    _≤T^3* (1/ (N:ℝ)):=mul_le_mul_of_nonneg_left (g4 es) (by positivity)
    _≤1:=by
        rw [mul_one_div,div_le_one (by positivity)];exact c0
private noncomputable def Kc:ℝ:=∫x,phi x* (27*Real.exp (5* |x|))
private lemma fa:Integrable (fun x=>phi x* (27*Real.exp (5* |x|))):=by
  have key:∀x:ℝ,Real.exp (-x^2/4)*Real.exp (5* |x|)≤
      Real.exp 25* (Real.exp (-(x-10)^2/4)+Real.exp (-(x+10)^2/4)):=by
    intro x
    rw [←Real.exp_add,mul_add,←Real.exp_add,←Real.exp_add]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      have :-x^2/4+5*x=25+-(x-10)^2/4:=by ring
      rw [this];linarith [Real.exp_pos (25+-(x+10)^2/4)]
    · rw [abs_of_nonpos hx]
      have :-x^2/4+5*-x=25+-(x+10)^2/4:=by ring
      rw [this];linarith [Real.exp_pos (25+-(x-10)^2/4)]
  have hg:Integrable (fun x=>27/ (2*Real.sqrt Real.pi)* (Real.exp 25*
      (Real.exp (-(x-10)^2/4)+Real.exp (-(x+10)^2/4)))):=
    (((bd.comp_sub_right 10).add (bd.comp_add_right 10)).const_mul
      _).const_mul _
  have b1:Continuous (fun x=>phi x* (27*Real.exp (5* |x|))):=
    bf.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_abs)))
  refine hg.mono' b1.aestronglyMeasurable (Eventually.of_forall fun x=> ?_)
  have b2:=bw
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ao x) (by positivity))]
  unfold phi
  have h:=key x
  calc Real.exp (-x^2/4)/ (2*Real.sqrt Real.pi)* (27*Real.exp (5* |x|))
      =27/ (2*Real.sqrt Real.pi)* (Real.exp (-x^2/4)*Real.exp (5* |x|)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left h (by positivity)
private lemma iC:0≤Kc:=
  integral_nonneg fun x=>mul_nonneg (ao x) (by positivity)
private lemma dB {T:ℝ} (hT:2*Real.pi≤T):
    IntervalIntegrable (fun t=> ‖E t‖ ^2) volume (2*Real.pi) T∧
    ∫t in (2*Real.pi)..T, ‖E t‖ ^2≤2*Kc* (T* (Real.log T+1)^3)+2*T:=by
  have b2:1≤T:=by linarith [Real.pi_gt_three]
  have gn:0<2*Real.pi:=by positivity
  set N:=⌈Real.exp 12*T^3⌉₊ with hN
  have c0:∀t∈Set.Ioc (2*Real.pi) T,0<t∧t≤T:=
    fun t ht=> ⟨by linarith [ht.1],ht.2⟩
  have hh:AEStronglyMeasurable E (volume.restrict (Set.Ioc (2*Real.pi) T)):=by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f:=fun k t=>∑n∈Finset.range k,term n t)
      (fun k=> (Finset.measurable_sum _ fun n _=>d7 n).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht=> ?_)
    obtain ⟨h0,h1⟩:=c0 t ht
    exact (bx b2 h0 h1).1.hasSum.tendsto_sum_nat
  have b3:∀t, ‖E t‖ ≤ ‖EN N t‖ + ‖E t-EN N t‖ :=fun t=>by
    calc ‖E t‖ = ‖EN N t+ (E t-EN N t)‖ :=by congr 1;ring
      _≤_:=norm_add_le _ _
  have h6:∀t∈Set.Ioc (2*Real.pi) T, ‖E t‖ ≤Bd N+1:=by
    intro t ht
    obtain ⟨h0,h1⟩:=c0 t ht
    linarith [(bx b2 h0 h1).2,dE N t,b3 t]
  have b4:IntervalIntegrable (fun t=> ‖E t‖ ^2) volume (2*Real.pi) T:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine IntegrableOn.of_bound measure_Ioc_lt_top (hh.norm.pow 2) ((Bd N+1)^2) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht=> ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h6 t ht) 2
  refine ⟨b4, ?_⟩
  have b1:IntervalIntegrable (fun t=> ‖EN N t‖ ^2) volume (2*Real.pi) T:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((gL N).norm.pow_const 2).aestronglyMeasurable (Bd N^2)
      (Eventually.of_forall fun t=> ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (dE N t) 2
  obtain ⟨es,h3,e3⟩:=i9 N hT
  have hi:∫t in (2*Real.pi)..T, ‖E t‖ ^2≤
      ∫t in (2*Real.pi)..T,(2* ‖EN N t‖ ^2+2):=by
    refine intervalIntegral.integral_mono_on hT b4
      ((b1.const_mul 2).add intervalIntegrable_const) fun t ht=> ?_
    have h0:0<t:=by linarith [ht.1]
    have h2:=(bx b2 h0 ht.2).2
    have h4: ‖E t‖ ^2≤ (‖EN N t‖ + ‖E t-EN N t‖)^2:=
      pow_le_pow_left₀ (norm_nonneg _) (b3 t) 2
    nlinarith [sq_nonneg (‖EN N t‖ - ‖E t-EN N t‖),norm_nonneg (E t-EN N t)]
  have hl:∫t in (2*Real.pi)..T,(2* ‖EN N t‖ ^2+2)=
      2* (∫t in (2*Real.pi)..T, ‖EN N t‖ ^2)+2* (T-2*Real.pi):=by
    rw [intervalIntegral.integral_add (b1.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
    ring
  have h5:∫t in (2*Real.pi)..T, ‖EN N t‖ ^2≤
      ∫t in (2*Real.pi)..T,∫x,phi x* ‖a7 N x t‖ ^2:=
    intervalIntegral.integral_mono_on hT b1 es fun t ht=>
      gN N (by linarith [ht.1])
  have hv:∫x,phi x*∫t in (2*Real.pi)..T, ‖a7 N x t‖ ^2≤
      Kc* (T* (Real.log T+1)^3):=by
    unfold Kc
    rw [←integral_mul_const]
    refine integral_mono e3 (fa.mul_const _) fun x=> ?_
    show phi x*∫t in (2*Real.pi)..T, ‖a7 N x t‖ ^2≤
      phi x* (27*Real.exp (5* |x|))* (T* (Real.log T+1)^3)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (gR N x hT) (ao x)
  rw [h3] at h5
  have hn:0≤2*Real.pi:=gn.le
  linarith
theorem gz:
    (∀T:ℝ,2*Real.pi≤T→
      IntervalIntegrable (fun t=> ‖E t‖ ^2) MeasureTheory.volume (2*Real.pi) T)∧
    (fun T:ℝ=>∫t in (2*Real.pi)..T, ‖E t‖ ^2)=o[Filter.atTop]
      (fun T:ℝ=>T*Real.log T^4):=by
  refine ⟨fun T hT=> (dB hT).1, ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hK:=iC
  filter_upwards [eventually_ge_atTop (max (2*Real.pi) (Real.exp (max 1 ((16*Kc+2)/c))))]
    with T hT
  have b3:2*Real.pi≤T:=le_of_max_le_left hT
  have b4:Real.exp (max 1 ((16*Kc+2)/c))≤T:=le_of_max_le_right hT
  have b1:0<T:=lt_of_lt_of_le (Real.exp_pos _) b4
  have b2:max 1 ((16*Kc+2)/c)≤Real.log T:=(Real.le_log_iff_exp_le b1).2 b4
  have c0:1≤Real.log T:=le_trans (le_max_left _ _) b2
  have e3: (16*Kc+2)/c≤Real.log T:=le_trans (le_max_right _ _) b2
  obtain ⟨_,hb⟩:=dB b3
  have es:0≤∫t in (2*Real.pi)..T, ‖E t‖ ^2:=
    intervalIntegral.integral_nonneg b3 (fun t _=>sq_nonneg _)
  show ‖∫t in (2*Real.pi)..T, ‖E t‖ ^2‖ ≤c* ‖T*Real.log T^4‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg es,
    abs_of_nonneg (mul_nonneg b1.le (by positivity))]
  have h1: (Real.log T+1)^3≤8*Real.log T^3:=by
    have :=pow_le_pow_left₀ (by linarith) (show Real.log T+1≤2*Real.log T by linarith) 3
    linarith [show (2*Real.log T)^3=8*Real.log T^3 by ring]
  have h2:16*Kc+2≤Real.log T*c:=(div_le_iff₀ hc).1 e3
  have h3:1≤Real.log T^3:=one_le_pow₀ c0
  calc ∫t in (2*Real.pi)..T, ‖E t‖ ^2≤2*Kc* (T* (Real.log T+1)^3)+2*T:=hb
    _≤2*Kc* (T* (8*Real.log T^3))+2*T*Real.log T^3:=by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 b1.le) (by positivity)
        · exact le_mul_of_one_le_right (by positivity) h3
    _=T*Real.log T^3* (16*Kc+2):=by ring
    _≤T*Real.log T^3* (Real.log T*c):=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg b1.le (by positivity))
    _=c* (T*Real.log T^4):=by ring
noncomputable def a2 (t:ℝ):ℂ:=
  (Complex.Gammaℝ (1/2-Complex.I* (t:ℂ))/
    Complex.Gammaℝ (1/2+Complex.I* (t:ℂ)))^2
noncomputable def a1 (n:ℕ) (t:ℝ):ℂ:=
  ((ArithmeticFunction.sigma 0 n:ℕ):ℂ)* (n:ℂ)^ (-(1/2:ℂ)-Complex.I* (t:ℂ))
noncomputable def a3 (t:ℝ):ℂ:=
  ∑n∈Finset.Icc 1 ⌊t/ (2*Real.pi)⌋₊,a1 n t
noncomputable def af (t:ℝ):ℂ:=
  a3 t+a2 t*star (a3 t)
lemma bn {r:ℝ} (hr:0<r) (z:ℂ):
    star ((r:ℂ)^z)=(r:ℂ)^ (star z):=by
  have b1: (r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero b1,Complex.cpow_def_of_ne_zero b1,
    Complex.star_def,←Complex.exp_conj,map_mul,←Complex.ofReal_log hr.le,
    Complex.conj_ofReal]
lemma c9 (s:ℂ):
    star (Complex.Gammaℝ s)=Complex.Gammaℝ (star s):=by
  rw [Complex.Gammaℝ_def,Complex.Gammaℝ_def,star_mul',
    bn Real.pi_pos,Complex.star_def,←Complex.Gamma_conj]
  simp only [map_div₀,map_neg,map_ofNat]
lemma b8 (t:ℝ):
    Complex.Gammaℝ (1/2+Complex.I* (t:ℂ))≠0:=by
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  simp
lemma et (t:ℝ):
    Complex.Gammaℝ (1/2-Complex.I* (t:ℂ))≠0:=by
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  simp
lemma aY (t:ℝ):
    Complex.Gammaℝ (1/2-Complex.I* (t:ℂ))=
      star (Complex.Gammaℝ (1/2+Complex.I* (t:ℂ))):=by
  rw [c9]
  congr 1
  simp [sub_eq_add_neg]
lemma bk (t:ℝ): ‖a2 t‖ =1:=by
  unfold a2
  rw [norm_pow,norm_div,aY,norm_star,
    div_self (norm_ne_zero_iff.mpr (b8 t)),one_pow]
lemma bD:
    Continuous (fun t:ℝ=>Complex.Gammaℝ (1/2+Complex.I* (t:ℂ))):=by
  have h1:Continuous (fun t:ℝ=> (1/2:ℂ)+Complex.I* (t:ℂ)):=by fun_prop
  unfold Complex.Gammaℝ
  refine Continuous.mul ?_ ?_
  · refine Continuous.const_cpow ?_ (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    fun_prop
  · rw [continuous_iff_continuousAt]
    intro t
    have b2: (0:ℝ)< (((1/2:ℂ)+Complex.I* (t:ℂ))/2).re:=by
      simp
    have b1:∀m:ℕ,((1/2:ℂ)+Complex.I* (t:ℂ))/2≠-m:=by
      intro m heq
      have :=congrArg Complex.re heq
      simp at this
      linarith
    exact ContinuousAt.comp (g:=Complex.Gamma) (Complex.continuousAt_Gamma _ b1)
      (by fun_prop :ContinuousAt (fun u:ℝ=> ((1/2:ℂ)+Complex.I* (u:ℂ))/2) t)
lemma aO:Continuous a2:=by
  have b1:=bD
  have b2:Continuous (fun t:ℝ=>Complex.Gammaℝ (1/2-Complex.I* (t:ℂ))):=by
    have : (fun t:ℝ=>Complex.Gammaℝ (1/2-Complex.I* (t:ℂ)))=
        fun t:ℝ=>star (Complex.Gammaℝ (1/2+Complex.I* (t:ℂ))):=
      funext aY
    rw [this]
    exact continuous_star.comp b1
  unfold a2
  exact (b2.div b1 b8).pow 2
lemma bY (t:ℝ):
    ‖af t‖ ^2=2* ‖a3 t‖ ^2+2* (star (a2 t)*a3 t^2).re:=by
  unfold af
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_mul,
    show star (a3 t)=(starRingEnd ℂ) (a3 t) from rfl,Complex.normSq_conj,
    Complex.normSq_eq_norm_sq (a2 t),bk,one_pow,one_mul,
    Complex.normSq_eq_norm_sq (a3 t)]
  have b1:a3 t* (starRingEnd ℂ) (a2 t* (starRingEnd ℂ) (a3 t))=
      star (a2 t)*a3 t^2:=by
    simp only [map_mul,Complex.star_def,starRingEnd_self_apply]
    ring
  rw [b1]
  ring
lemma aB {n:ℕ} (hn:1≤n) (t:ℝ):
    a1 n t=((a0 n/Real.sqrt (n:ℝ):ℝ):ℂ)*
      Complex.exp (-Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ)):=by
  unfold a1
  have b1: (0:ℝ)< (n:ℝ):=Nat.cast_pos.mpr (by omega)
  have b4: (n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  have b3:Complex.log (n:ℂ)=((Real.log (n:ℝ):ℝ):ℂ):=by
    rw [←Complex.ofReal_natCast,Complex.ofReal_log b1.le]
  rw [Complex.cpow_def_of_ne_zero b4,b3]
  have b2: ((Real.log (n:ℝ):ℝ):ℂ)* (-(1/2:ℂ)-Complex.I* (t:ℂ))=
      (((-(1/2:ℝ)*Real.log (n:ℝ):ℝ):ℂ)+
        (-Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ))):=by
    push_cast;ring
  rw [b2,Complex.exp_add,←Complex.ofReal_exp]
  have c0:Real.exp (-(1/2:ℝ)*Real.log (n:ℝ))=(Real.sqrt (n:ℝ))⁻¹:=by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos b1,←Real.exp_neg]
    congr 1;ring
  rw [c0]
  push_cast
  ring
lemma aa {n:ℕ} (hn:1≤n):Continuous (a1 n):=by
  have heq:a1 n=fun t:ℝ=> ((a0 n/Real.sqrt (n:ℝ):ℝ):ℂ)*
      Complex.exp (-Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ)):=
    funext (aB hn)
  rw [heq]
  fun_prop
lemma bQ {m n:ℕ} (hm:1≤ m) (hn:1≤n) (t:ℝ):
    a1 m t*star (a1 n t)=
      ((a0 m*a0 n/Real.sqrt ((m*n:ℕ):ℝ):ℝ):ℂ)*
        Complex.exp (Complex.I* (((Real.log (n:ℝ)-Real.log (m:ℝ))*t:ℝ):ℂ)):=by
  rw [aB hm,aB hn,star_mul',Complex.star_def,Complex.conj_ofReal,
    ←Complex.exp_conj]
  simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg]
  have b1:Complex.exp (-Complex.I* ((Real.log (m:ℝ)*t:ℝ):ℂ))*
      Complex.exp (Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ))=
      Complex.exp (Complex.I* (((Real.log (n:ℝ)-Real.log (m:ℝ))*t:ℝ):ℂ)):=by
    rw [←Complex.exp_add]
    congr 1;push_cast;ring
  rw [show ((a0 m/Real.sqrt (m:ℝ):ℝ):ℂ)*
      Complex.exp (-Complex.I* ((Real.log (m:ℝ)*t:ℝ):ℂ))*
      (((a0 n/Real.sqrt (n:ℝ):ℝ):ℂ)*
        Complex.exp (Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ)))=
      (((a0 m/Real.sqrt (m:ℝ))* (a0 n/Real.sqrt (n:ℝ)):ℝ):ℂ)*
        (Complex.exp (-Complex.I* ((Real.log (m:ℝ)*t:ℝ):ℂ))*
          Complex.exp (Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ))) by push_cast;ring]
  rw [b1,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1;push_cast;ring
lemma cH {m n:ℕ} (hm:1≤ m) (hn:1≤n) (t:ℝ):
    a1 m t*a1 n t=
      ((a0 m*a0 n/Real.sqrt ((m*n:ℕ):ℝ):ℝ):ℂ)*
        Complex.exp (-Complex.I* ((Real.log ((m*n:ℕ):ℝ)*t:ℝ):ℂ)):=by
  rw [aB hm,aB hn]
  have b1: (0:ℝ)< (m:ℝ):=Nat.cast_pos.mpr (by omega)
  have b2: (0:ℝ)< (n:ℝ):=Nat.cast_pos.mpr (by omega)
  have b3:Complex.exp (-Complex.I* ((Real.log (m:ℝ)*t:ℝ):ℂ))*
      Complex.exp (-Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ))=
      Complex.exp (-Complex.I* ((Real.log ((m*n:ℕ):ℝ)*t:ℝ):ℂ)):=by
    rw [←Complex.exp_add,Nat.cast_mul,Real.log_mul b1.ne' b2.ne']
    congr 1;push_cast;ring
  rw [show ((a0 m/Real.sqrt (m:ℝ):ℝ):ℂ)*
      Complex.exp (-Complex.I* ((Real.log (m:ℝ)*t:ℝ):ℂ))*
      (((a0 n/Real.sqrt (n:ℝ):ℝ):ℂ)*
        Complex.exp (-Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ)))=
      (((a0 m/Real.sqrt (m:ℝ))* (a0 n/Real.sqrt (n:ℝ)):ℝ):ℂ)*
        (Complex.exp (-Complex.I* ((Real.log (m:ℝ)*t:ℝ):ℂ))*
          Complex.exp (-Complex.I* ((Real.log (n:ℝ)*t:ℝ):ℂ))) by push_cast;ring]
  rw [b3,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1;push_cast;ring
lemma ax {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f:ℝ→E} (hf:Continuous f) (a c T:ℝ) (b1:c≤T):
    IntervalIntegrable (Set.indicator (Set.Ici a) f) volume c T:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le b1]
  exact (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
    measurableSet_Ici
lemma aI {T t:ℝ} (gn:0≤t) (h0:t≤T):
    a3 t=∑n∈Finset.Icc 1 ⌊T/ (2*Real.pi)⌋₊,
      Set.indicator (Set.Ici (2*Real.pi* (n:ℝ))) (a1 n) t:=by
  have b1: (0:ℝ)<2*Real.pi:=by positivity
  have b4:Finset.Icc 1 ⌊t/ (2*Real.pi)⌋₊⊆Finset.Icc 1 ⌊T/ (2*Real.pi)⌋₊:=by
    intro n hn
    rw [Finset.mem_Icc] at hn⊢
    exact ⟨hn.1,hn.2.trans (Nat.floor_mono (div_le_div_of_nonneg_right h0 b1.le))⟩
  unfold a3
  rw [←Finset.sum_subset b4]
  · refine Finset.sum_congr rfl fun n hn=> ?_
    have es:n≤ ⌊t/ (2*Real.pi)⌋₊:=(Finset.mem_Icc.mp hn).2
    have hle: (n:ℝ)≤t/ (2*Real.pi):=(Nat.le_floor_iff (div_nonneg gn b1.le)).mp es
    have b3:t∈Set.Ici (2*Real.pi* (n:ℝ)):=by
      rw [Set.mem_Ici]
      have :=(le_div_iff₀ b1).mp hle
      linarith
    rw [Set.indicator_of_mem b3]
  · intro n _ hnot
    have c0: ⌊t/ (2*Real.pi)⌋₊<n:=by
      simp only [Finset.mem_Icc,not_and_or,not_le] at hnot
      rcases hnot with h1 | h2
      · exfalso;have :=(Finset.mem_Icc.mp ‹_›).1;omega
      · exact h2
    have b2:t∉Set.Ici (2*Real.pi* (n:ℝ)):=by
      rw [Set.mem_Ici,not_le]
      have e3:t/ (2*Real.pi)< (n:ℝ):=
        lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast c0)
      have :=(div_lt_iff₀ b1).mp e3
      linarith
    rw [Set.indicator_of_notMem b2]
lemma aU {a b:ℝ} (f g:ℝ→ℂ) (t:ℝ):
    Set.indicator (Set.Ici a) f t*Set.indicator (Set.Ici b) g t=
      Set.indicator (Set.Ici (max a b)) (fun u=>f u*g u) t:=by
  by_cases ha:a≤t<;>by_cases hb:b≤t
  · have b1:max a b≤t:=max_le ha hb
    simp [Set.indicator,Set.mem_Ici,ha,hb,b1]
  · have b1:¬ (max a b≤t):=fun h=>hb ((le_max_right a b).trans h)
    simp [Set.indicator,Set.mem_Ici,ha,hb,b1]
  · have b1:¬ (max a b≤t):=fun h=>ha ((le_max_left a b).trans h)
    simp [Set.indicator,Set.mem_Ici,ha,hb,b1]
  · have b1:¬ (max a b≤t):=fun h=>ha ((le_max_left a b).trans h)
    simp [Set.indicator,Set.mem_Ici,ha,hb,b1]
lemma cu {c T:ℝ} (b2:0≤c) (b1:c≤T):
    IntervalIntegrable a3 volume c T:=by
  set N:=⌊T/ (2*Real.pi)⌋₊
  have hsum:IntervalIntegrable
      (fun t=>∑n∈Finset.Icc 1 N,Set.indicator (Set.Ici (2*Real.pi* (n:ℝ))) (a1 n) t)
      volume c T:=by
    refine aq (Finset.Icc 1 N) _ fun n hn=> ?_
    exact ax (aa (Finset.mem_Icc.mp hn).1) _ c T b1
  refine hsum.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht=> ?_)
  rw [Set.uIoc_of_le b1] at ht
  exact (aI (b2.trans ht.1.le) ht.2).symm
lemma bB {c T:ℝ} (b4:0≤c) (b1:c≤T):
    IntervalIntegrable (fun t=> ‖a3 t‖ ^2) volume c T:=by
  set N:=⌊T/ (2*Real.pi)⌋₊
  have hsum:IntervalIntegrable
      (fun t=>∑m∈Finset.Icc 1 N,∑n∈Finset.Icc 1 N,
        Set.indicator (Set.Ici (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))
          (fun u=> (a1 m u*star (a1 n u)).re) t) volume c T:=by
    refine aq (Finset.Icc 1 N) _ fun m hm=>
      aq (Finset.Icc 1 N) _ fun n hn=> ?_
    have b2:Continuous (fun u=> (a1 m u*star (a1 n u)).re):=
      Complex.continuous_re.comp ((aa (Finset.mem_Icc.mp hm).1).mul
        (continuous_star.comp (aa (Finset.mem_Icc.mp hn).1)))
    exact ax b2 _ c T b1
  refine hsum.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht=> ?_)
  rw [Set.uIoc_of_le b1] at ht
  dsimp only
  have hD:=aI (b4.trans ht.1.le) ht.2
  rw [ba,hD,star_sum,Finset.sum_mul]
  simp_rw [Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun m _=>Finset.sum_congr rfl fun n _=> ?_
  have b3:star (Set.indicator (Set.Ici (2*Real.pi* (n:ℝ))) (a1 n) t)=
      Set.indicator (Set.Ici (2*Real.pi* (n:ℝ))) (fun u=>star (a1 n u)) t:=by
    by_cases h:t∈Set.Ici (2*Real.pi* (n:ℝ))<;>simp [Set.indicator,h]
  rw [b3,aU]
  by_cases h:t∈Set.Ici (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))<;>
    simp [Set.indicator,h]
lemma b9 {c T:ℝ} (b3:0≤c) (b1:c≤T):
    IntervalIntegrable (fun t=> (star (a2 t)*a3 t^2).re) volume c T:=by
  set N:=⌊T/ (2*Real.pi)⌋₊
  have hsum:IntervalIntegrable
      (fun t=>∑m∈Finset.Icc 1 N,∑n∈Finset.Icc 1 N,
        Set.indicator (Set.Ici (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))
          (fun u=> (star (a2 u)* (a1 m u*a1 n u)).re) t) volume c T:=by
    refine aq (Finset.Icc 1 N) _ fun m hm=>
      aq (Finset.Icc 1 N) _ fun n hn=> ?_
    have b2:Continuous (fun u=> (star (a2 u)* (a1 m u*a1 n u)).re):=
      Complex.continuous_re.comp ((continuous_star.comp aO).mul
        ((aa (Finset.mem_Icc.mp hm).1).mul
          (aa (Finset.mem_Icc.mp hn).1)))
    exact ax b2 _ c T b1
  refine hsum.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht=> ?_)
  rw [Set.uIoc_of_le b1] at ht
  dsimp only
  have hD:=aI (b3.trans ht.1.le) ht.2
  rw [hD,sq,Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun m _=>Finset.sum_congr rfl fun n _=> ?_
  rw [aU]
  by_cases h:t∈Set.Ici (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))<;>
    simp [Set.indicator,h]
theorem ip {t:ℝ} (ht:0<t):
    Summable (fun n:ℕ=> (W (2*Real.pi*n/t):ℂ)*a n t):=
  (bx (T:=max 1 t) (le_max_left _ _) ht (le_max_right _ _)).1
theorem j4 (t:ℝ):a 0 t=0:=a_zero t
end C1
section AFEComponents
section
open Complex Filter Topology Set MeasureTheory intervalIntegral
open scoped Real Nat
namespace dm.dP.ac
noncomputable def B3 (u:ℝ):ℝ:=u^3-3/2*u^2+1/2*u
lemma iF {u:ℝ} (h0:0≤u) (h1:u≤1): |B3 u| ≤1/16:=by
  unfold B3
  have b1:=mul_nonneg h0 (sub_nonneg.2 h1)
  rw [abs_le];constructor <;>
    nlinarith [mul_nonneg b1 (sq_nonneg (u-1/2)),sq_nonneg (u-1/2),mul_nonneg h0 b1,
      mul_nonneg (sub_nonneg.2 h1) b1]
noncomputable def gT (w:ℂ):ℂ:=(w+1/2)* (log (w+1)-log w)-1
noncomputable def hT (w:ℂ):ℂ:=gT w- (1/ (12*w)-1/ (12* (w+1)))
lemma dU {w:ℂ} (hw:w.im≠0) (u:ℝ):w+u∈slitPlane:=by
  rw [mem_slitPlane_iff];right;simpa using hw
lemma aS {w:ℂ} (hw:w.im≠0) (u:ℝ):w+ (u:ℂ)≠0:=slitPlane_ne_zero (dU hw u)
noncomputable def prim (w t:ℂ):ℂ:=
  t+ (-3* (w+1/2))*log (w+t)- (3*w^2+3*w+1/2)* (w+t)⁻¹
    + (w* (w+1)* (w+1/2)/2)* ((w+t)^2)⁻¹
lemma fW {w:ℂ} (hw:w.im≠0) (u:ℝ):
    HasDerivAt (fun u:ℝ=>prim w u) ((B3 u:ℂ)/ (w+u)^3) u:=by
  have h0:=aS hw u
  have hl:HasDerivAt (fun t:ℂ=>w+t) 1 (u:ℂ):=(hasDerivAt_id _).const_add w
  have h2:=(hl.clog (dU hw u)).const_mul (-3* (w+1/2))
  have h3:=(hl.inv h0).const_mul (3*w^2+3*w+1/2)
  have h4:=((hl.pow 2).inv (pow_ne_zero 2 h0)).const_mul (w* (w+1)* (w+1/2)/2)
  have H:=(((hasDerivAt_id (u:ℂ)).add h2).sub h3).add h4
  have H':=H.comp_ofReal
  convert H' using 1
  · funext y;simp only [prim,Pi.add_apply,Pi.sub_apply,Pi.inv_apply,Pi.pow_apply,id]
  · simp only [B3,Pi.pow_apply];push_cast;field_simp;ring
lemma cE {w:ℂ} (hw:w.im≠0):
    Continuous fun u:ℝ=> (B3 u:ℂ)/ (w+u)^3:=by
  refine Continuous.div ?_ (by fun_prop) (fun u=>pow_ne_zero 3 (aS hw u))
  unfold B3;push_cast;fun_prop
lemma gh {w:ℂ} (hw:w.im≠0):
    hT w=-(1/3)*∫u in (0:ℝ)..1,(B3 u:ℂ)/ (w+u)^3:=by
  rw [integral_eq_sub_of_hasDerivAt (fun u _=>fW hw u)
    ((cE hw).intervalIntegrable _ _)]
  have b1:w≠0:=by simpa using aS hw 0
  have b2:w+1≠0:=by simpa using aS hw 1
  simp only [hT,gT,prim,ofReal_one,ofReal_zero,add_zero]
  field_simp
  ring
noncomputable def phi (v s:ℝ):ℝ:=s/ (v^2*√(s^2+v^2))
lemma gk {v:ℝ} (hv:v≠0) (s:ℝ):
    HasDerivAt (phi v) (1/ ((s^2+v^2)*√(s^2+v^2))) s:=by
  have hq:0<s^2+v^2:=by positivity
  have hr:0<√(s^2+v^2):=Real.sqrt_pos.2 hq
  have hs:HasDerivAt (fun s:ℝ=>s^2+v^2) (2*s) s:=by
    simpa using (hasDerivAt_pow 2 s).add_const (v^2)
  have H:=(hasDerivAt_id s).div ((hs.sqrt hq.ne').const_mul (v^2))
    (by positivity)
  have b1:=Real.sq_sqrt hq.le
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y=> ?_)
  · symm
    simp only [id]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    rw [b1];ring
  all_goals simp [phi]
lemma dw {v:ℝ} (hv:v≠0) (s:ℝ): |phi v s| ≤1/v^2:=by
  have hq:0<s^2+v^2:=by positivity
  have hr:0<√(s^2+v^2):=Real.sqrt_pos.2 hq
  have b1:0<v^2:=by positivity
  have b2: |s| ≤√(s^2+v^2):=by
    rw [←Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt (by nlinarith)
  rw [phi,abs_div,abs_of_pos (by positivity :0<v^2*√(s^2+v^2)),div_le_div_iff₀
    (by positivity) b1]
  nlinarith
lemma fq {w:ℂ} (hw:w.im≠0) {u:ℝ} (hu:u∈Icc (0:ℝ) 1):
    ‖(B3 u:ℂ)/ (w+u)^3‖ ≤1/16* (1/ (((w.re+u)^2+w.im^2)
      *√((w.re+u)^2+w.im^2))):=by
  have hq:0< (w.re+u)^2+w.im^2:=by positivity
  have hn: ‖w+ (u:ℂ)‖ =√((w.re+u)^2+w.im^2):=by
    rw [Complex.norm_eq_sqrt_sq_add_sq];simp
  have b1: ‖w+ (u:ℂ)‖ ^3=((w.re+u)^2+w.im^2)*√((w.re+u)^2+w.im^2):=by
    rw [hn,pow_succ,Real.sq_sqrt hq.le]
  rw [norm_div,norm_pow,b1,Complex.norm_real,Real.norm_eq_abs,div_eq_mul_one_div (|B3 u|)]
  gcongr
  exact iF hu.1 hu.2
lemma iw {w:ℂ} (hw:w.im≠0):
    ‖hT w‖ ≤1/48* (phi w.im (w.re+1)-phi w.im w.re):=by
  rw [gh hw,norm_mul]
  have hb:∀u:ℝ,0< (w.re+u)^2+w.im^2:=fun u=>by positivity
  have b1:Continuous fun u:ℝ=>1/ (((w.re+u)^2+w.im^2)*√((w.re+u)^2+w.im^2)):=by
    refine Continuous.div continuous_const (by fun_prop) (fun u=> ?_)
    have :=hb u;positivity
  have hI:∫u in (0:ℝ)..1,1/ (((w.re+u)^2+w.im^2)*√((w.re+u)^2+w.im^2))
      =phi w.im (w.re+1)-phi w.im w.re:=by
    rw [integral_eq_sub_of_hasDerivAt (f:=fun u=>phi w.im (w.re+u))
      (fun u _=> ((gk hw (w.re+u)).comp u ((hasDerivAt_id u).const_add w.re)).congr_deriv
        (by simp)) (b1.intervalIntegrable _ _)]
    simp
  calc ‖-(1/3:ℂ)‖ *‖∫u in (0:ℝ)..1,(B3 u:ℂ)/ (w+u)^3‖
      ≤1/3*∫u in (0:ℝ)..1, ‖(B3 u:ℂ)/ (w+u)^3‖ :=by
        gcongr
        · norm_num
        · exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _≤1/3*∫u in (0:ℝ)..1,1/16* (1/ (((w.re+u)^2+w.im^2)
          *√((w.re+u)^2+w.im^2))):=by
        gcongr
        refine intervalIntegral.integral_mono_on zero_le_one
          ((cE hw).norm.intervalIntegrable _ _)
          ((b1.const_mul _).intervalIntegrable _ _) (fun u hu=>fq hw hu)
    _=1/48* (phi w.im (w.re+1)-phi w.im w.re):=by
        rw [intervalIntegral.integral_const_mul,hI];ring
lemma gr {z:ℂ} (hz:z.im≠0) (k:ℕ):
    ‖hT (z+k)‖ ≤1/48* (phi z.im (z.re+ (k+1:ℕ))-phi z.im (z.re+k)):=by
  have hw: (z+k).im≠0:=by simpa using hz
  have :=iw hw
  simp only [add_re,natCast_re,add_im,natCast_im,add_zero] at this
  push_cast;convert this using 3;ring_nf
lemma bZ {z:ℂ} (hz:z.im≠0) (n:ℕ):
    ∑k∈Finset.range n, ‖hT (z+k)‖ ≤1/ (24*z.im^2):=by
  calc ∑k∈Finset.range n, ‖hT (z+k)‖
      ≤∑k∈Finset.range n,1/48* (phi z.im (z.re+ (k+1:ℕ))-phi z.im (z.re+k)):=
        Finset.sum_le_sum fun k _=>gr hz k
    _=1/48* (phi z.im (z.re+n)-phi z.im (z.re+ (0:ℕ))):=by
        rw [←Finset.mul_sum,Finset.sum_range_sub (fun k:ℕ=>phi z.im (z.re+k))]
    _≤1/48* (1/z.im^2+1/z.im^2):=by
        have h1:=dw hz (z.re+n)
        have h2:=dw hz (z.re+ (0:ℕ))
        rw [abs_le] at h1 h2
        gcongr;linarith
    _=1/ (24*z.im^2):=by
        have :z.im^2≠0:=by positivity
        field_simp;ring
lemma il {z:ℂ} (hz:z.im≠0):Summable fun k:ℕ=>hT (z+k):=
  Summable.of_norm (summable_of_sum_range_le (fun _=>norm_nonneg _) (bZ hz))
lemma g0 {z:ℂ} (hz:z.im≠0):‖∑' k:ℕ,hT (z+k)‖ ≤1/ (24*z.im^2):=
  (norm_tsum_le_tsum_norm (summable_of_sum_range_le (fun _=>norm_nonneg _) (bZ hz))).trans
    (Real.tsum_le_of_sum_range_le (fun _=>norm_nonneg _) (bZ hz))
noncomputable def theta (z:ℂ):ℂ:=1/ (12*z)+∑' k:ℕ,hT (z+k)
theorem gP {z:ℂ} (hz:z.im≠0):
    ‖theta z‖ ≤1/ (12* |z.im|)+1/ (24*z.im^2):=by
  have b1:z≠0:=fun h=>hz (by simp [h])
  refine (norm_add_le _ _).trans (add_le_add ?_ (g0 hz))
  rw [norm_div,norm_one,norm_mul,Complex.norm_ofNat]
  gcongr
  exact Complex.abs_im_le_norm z
theorem gQ {z:ℂ} (hz:1< |z.im|): ‖theta z‖ <1/ (12* (|z.im| -1)):=by
  have b4:z.im≠0:=fun h=>by simp [h] at hz;linarith
  refine (gP b4).trans_lt ?_
  set v:= |z.im| with hv
  have b3:z.im^2=v^2:=(sq_abs _).symm
  rw [b3]
  have b2:0<v-1:=by linarith
  have b1:0<v:=by linarith
  rw [div_add_div _ _ (by positivity) (by positivity),div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos b1 b2,mul_pos (mul_pos b1 b1) b2]
lemma iA (z:ℂ) (n:ℕ):
    ∑j∈Finset.range (n+1),log (z+j)=
      (z+n+1/2)*log (z+n)- (z-1/2)*log z-n-∑k∈Finset.range n,gT (z+k):=by
  induction n with
  | zero=>simp;ring
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ,gT]
    push_cast
    rw [add_assoc z (n:ℂ) 1]
    ring
lemma fM {z:ℂ} (hz:z.im≠0) {n:ℕ} (hn:n≠0):
    GammaSeq z n=cexp (z* (Real.log n:ℂ)+ (Real.log (n ! :ℕ):ℂ)
      -∑j∈Finset.range (n+1),log (z+j)):=by
  have b1: (n:ℂ)≠0:=Nat.cast_ne_zero.2 hn
  have hj:∀j:ℕ,z+j≠0:=fun j=>by simpa using aS hz j
  rw [GammaSeq,exp_sub,exp_add,exp_sum,cpow_def_of_ne_zero b1,natCast_log,natCast_log,
    exp_log (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]
  congr 1
  · rw [mul_comm z]
  · exact Finset.prod_congr rfl fun j _=> (exp_log (hj j)).symm
lemma eV:
    Tendsto (fun n:ℕ=>Real.log (n ! :ℕ)- (n+1/2)*Real.log n+n) atTop
      (𝓝 (Real.log (2*π)/2)):=by
  have h:=((Real.continuousAt_log (by positivity :√π≠0)).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi).add_const (1/2*Real.log 2)
  have b2:Real.log √π+1/2*Real.log 2=Real.log (2*π)/2:=by
    rw [Real.log_sqrt (by positivity),Real.log_mul (by norm_num) (by positivity)];ring
  rw [b2] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have b1: (0:ℝ)<n:=by exact_mod_cast hn
  simp only [Function.comp,Stirling.log_stirlingSeq_formula]
  rw [Real.log_mul (by norm_num) b1.ne',Real.log_div b1.ne' (Real.exp_pos 1).ne',Real.log_exp]
  ring
lemma fw {z:ℂ} (hz:z.im≠0):
    Tendsto (fun n:ℕ=> (z+n+1/2)* (log (z+n)- (Real.log n:ℂ))) atTop (𝓝 z):=by
  have b3:z≠0:=by simpa using aS hz 0
  have hu:Tendsto (fun n:ℕ=>z/n) atTop (𝓝[≠] 0):=by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat z, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero b3 (Nat.cast_ne_zero.2 (by omega))
  have hd:HasDerivAt log 1 1:=by
    simpa using hasDerivAt_log (by simp : (1:ℂ)∈slitPlane)
  have hs:=hd.tendsto_slope_zero.comp hu
  have hc:Tendsto (fun n:ℕ=>z+z* (z+1/2)* (1/ (n:ℂ))) atTop (𝓝 z):=by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1:ℂ)).const_mul (z* (z+1/2)) |>.const_add z
  have :=hc.mul hs
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have b2: (0:ℝ)<n:=by exact_mod_cast hn
  have b4: (n:ℂ)≠0:=Nat.cast_ne_zero.2 (by omega)
  have h1: (1:ℂ)+z/n≠0:=by
    have :=aS hz n
    contrapose! this
    have :z+n=n* (1+z/n):=by field_simp;ring
    simp_all
  have b1:log (z+n)=(Real.log n:ℂ)+log (1+z/n):=by
    rw [←log_ofReal_mul b2 h1];congr 1;push_cast;field_simp;ring
  simp only [Function.comp,log_one,sub_zero,smul_eq_mul,b1,add_sub_cancel_left]
  field_simp
  ring
lemma gx {z:ℂ} (hz:z.im≠0):
    Tendsto (fun n:ℕ=>∑k∈Finset.range n,gT (z+k)) atTop (𝓝 (theta z)):=by
  have hj:∀j:ℕ,z+j≠0:=fun j=>by simpa using aS hz j
  have hf:Tendsto (fun n:ℕ=>1/ (12* (z+n))) atTop (𝓝 0):=by
    have h1:Tendsto (fun n:ℕ=> (z/n+1)⁻¹* (1/ (n:ℂ))/12) atTop (𝓝 ((0+1)⁻¹*0/12)):=
      ((((tendsto_const_div_atTop_nhds_zero_nat z).add_const 1).inv₀ (by norm_num)).mul
        (tendsto_const_div_atTop_nhds_zero_nat (1:ℂ))).div_const 12
    simp only [zero_add,inv_one,mul_zero,zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have b1: (n:ℂ)≠0:=Nat.cast_ne_zero.2 (by omega)
    have h2:z/n+1≠0:=by
      intro h;apply hj n;field_simp at h;linear_combination h
    field_simp
  have hS:=(il hz).hasSum.tendsto_sum_nat
  have :=((hf.const_sub (1/ (12*z))).add hS)
  simp only [sub_zero] at this
  refine this.congr' (Eventually.of_forall fun n=> ?_)
  have hg:∀k:ℕ,gT (z+ (k:ℂ))=(1/ (12* (z+ (k:ℂ)))-1/ (12* (z+ ((k+1:ℕ):ℂ))))
      +hT (z+ (k:ℂ)):=by
    intro k;simp only [hT];push_cast;rw [add_assoc];ring
  have hsum:∑k∈Finset.range n,gT (z+ (k:ℂ))=(1/ (12*z)-1/ (12* (z+ (n:ℂ))))
      +∑k∈Finset.range n,hT (z+ (k:ℂ)):=by
    rw [Finset.sum_congr rfl (fun k _=>hg k),Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun k:ℕ=>1/ (12* (z+ (k:ℂ))))]
    simp
  exact hsum.symm
theorem gS {z:ℂ} (hz:z.im≠0):
    Gamma z=cexp ((z-1/2)*log z-z+ (Real.log (2*π)/2:ℝ)+theta z):=by
  have hE:Tendsto (fun n:ℕ=> (z-1/2)*log z+∑k∈Finset.range n,gT (z+k)
      + ((Real.log (n ! :ℕ)- (n+1/2)*Real.log n+n:ℝ):ℂ)
      - (z+n+1/2)* (log (z+n)- (Real.log n:ℂ))) atTop
      (𝓝 ((z-1/2)*log z+theta z+ ((Real.log (2*π)/2:ℝ):ℂ)-z)):=
    ((((gx hz).const_add _).add
      ((continuous_ofReal.tendsto _).comp eV)).sub (fw hz))
  have hG:Tendsto (GammaSeq z) atTop
      (𝓝 (cexp ((z-1/2)*log z+theta z+ ((Real.log (2*π)/2:ℝ):ℂ)-z))):=by
    refine ((continuous_exp.tendsto _).comp hE).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [fM hz (by omega),Function.comp,iA]
    congr 1
    push_cast
    ring
  rw [tendsto_nhds_unique (GammaSeq_tendsto_Gamma z) hG]
  congr 1
  ring
theorem fx {z:ℂ} (hz:1< |z.im|):
    ∃θ:ℂ, ‖θ‖ <1/ (12* (|z.im| -1))∧
      Gamma z=cexp ((z-1/2)*log z-z+ (Real.log (2*π)/2:ℝ)+θ):=by
  have b1:z.im≠0:=fun h=>by simp [h] at hz;linarith
  exact ⟨theta z,gQ hz,gS b1⟩
end dm.dP.ac
end
section
namespace Complex
end Complex
lemma DifferentiableAt.comp_ofReal {e:ℂ→ℂ} {z:ℝ} (hf:DifferentiableAt ℂ e z):
    DifferentiableAt ℝ (fun x:ℝ↦e x) z:=
  hf.hasDerivAt.comp_ofReal.differentiableAt
lemma deriv.comp_ofReal {e:ℂ→ℂ} {z:ℝ} (hf:DifferentiableAt ℂ e z):
    deriv (fun x:ℝ↦e x) z=deriv e z:=
  hf.hasDerivAt.comp_ofReal.deriv
lemma Differentiable.comp_ofReal {e:ℂ→ℂ} (h:Differentiable ℂ e):
    Differentiable ℝ (fun x:ℝ↦e x):=
  fun _↦h.differentiableAt.comp_ofReal
end
abbrev dc {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f:ℂ→E) (s:Set ℂ):=DifferentiableOn ℂ f s
section
open Finset Interval MeasureTheory
variable {𝕜:Type*} [RCLike 𝕜] {f:ℝ→𝕜} {a b:ℝ}
noncomputable def B1 (x:ℝ):ℝ:=x- ⌊x⌋₊-1/2
lemma gb {x:ℝ} (hx:0≤x): |B1 x| ≤1/2:=by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]
lemma ec (c:𝕜) (hab:a≤b) (b2:IntervalIntegrable (deriv f) volume a b)
    (b1:∀t∈Set.Icc a b,DifferentiableAt ℝ f t):
    ∫t in a..b,(t+c)*deriv f t=(b+c)*f b- (a+c)*f a-∫t in a..b,f t:=by
  rw [←Set.uIcc_of_le hab] at b1
  have :∀t∈ [[a,b]],HasDerivAt (fun (t:ℝ)↦t+c) 1 t:=by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K:=𝕜)) using 1
    simp
  replace b1:=fun t ht↦ (b1 t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this b1 (by simp) b2]
  simp
lemma e6 (ha:0≤a) (hab:a≤b) (b1:ContinuousOn (deriv f) [[a,b]]):
    IntervalIntegrable (fun t↦deriv f t*B1 t) volume a b:=by
  refine IntervalIntegrable.continuousOn_mul ?_ b1
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by unfold B1;fun_prop) (M:=1/2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab,Set.mem_Icc] at hx
  norm_cast
  exact gb (by linarith)
lemma e4 (ha:0≤a) (hab:a≤b)
    (b2:∀t∈Set.Icc a b,DifferentiableAt ℝ f t) (b1:ContinuousOn (deriv f) [[a,b]]):
    ∫t in a..b,deriv f t* (⌊t⌋₊+1)=(b+1/2)*f b- (a+1/2)*f a- (∫t in a..b,f t)-∫t in a..b,deriv f t*B1 t:=by
  calc
  _=∫t in a..b,(deriv f t* (t+1/2)-deriv f t*B1 t):=by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _=(∫t in a..b,deriv f t* (t+1/2))-∫t in a..b,deriv f t*B1 t:=by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (e6 ha hab b1)
  _=_:=by
    conv=>lhs;arg 1;arg 1;ext;rw [mul_comm]
    rw [ec _ hab b1.intervalIntegrable b2]
theorem dX (ha:0≤a) (hab:a≤b)
    (b1:∀t∈Set.Icc a b,DifferentiableAt ℝ f t)
    (b2:ContinuousOn (deriv f) [[a,b]]):
    ∑k∈Ioc ⌊a⌋₊ ⌊b⌋₊,f k=
      f a*B1 a-f b*B1 b+ (∫t in a..b,f t)+∫t in a..b,deriv f t*B1 t:=by
  have :=sum_mul_eq_sub_sub_integral_mul (fun _↦1) ha hab b1 (Set.uIcc_of_le hab▸b2).integrableOn_Icc
  simp only [mul_one,sum_const,Nat.card_Icc,tsub_zero,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] at this
  rw [this,←intervalIntegral.integral_of_le hab]
  rw [e4 ha hab b1 b2]
  unfold B1
  push_cast
  ring
end
section
open Complex Topology Filter Interval Set Asymptotics
lemma cF (a x s:ℂ):a/x^s=a*x^ (-s):=by
  rw [div_eq_mul_inv,cpow_neg]
lemma eX (a x s:ℝ) (hx:0≤x):a/x^s=a*x^ (-s):=by
  rw [div_eq_mul_inv,Real.rpow_neg hx]
noncomputable def aP (N:ℕ) (s:ℂ):ℂ:=
  (∑n∈Finset.range (N+1),1/ (n:ℂ)^s)+
  (-N^ (1-s))/ (1-s)+ (-N^ (-s))/2
      +s*∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)/ (x:ℂ)^ (s+1)
lemma fh (N:ℕ) (s:ℂ):aP N s=
    (∑n∈Finset.range (N+1),1/ (n:ℂ)^s)+
    ((-N^ (1-s))/ (1-s)+ (-N^ (-s))/2
      +s*∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)* (x:ℂ)^ (-(s+1))):=by
  simp_rw [aP,cF];ring
lemma Real.dZ (s:ℂ) {x:ℝ} (b1:0<x):
    DifferentiableAt ℝ (fun (x:ℝ)↦ (x:ℂ)^s) x:=by
  apply DifferentiableAt.comp_ofReal (e:=fun z↦z^s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [b1])
lemma Complex.g1 {s:ℂ} {x:ℝ} (b1:x≠0):
    1/ (x:ℂ)^s=(x:ℂ)^ (-s):=by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [←cpow_add _ _<| mod_cast b1,neg_add_cancel,cpow_zero]
lemma fL {φ:ℝ→ℂ} {a b:ℝ} (b4:0≤a) (b1:a<b)
    (b2:∀x∈ [[a,b]],HasDerivAt φ (deriv φ x) x)
    (b3:ContinuousOn (deriv φ) [[a,b]]):
    ∑n∈Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,φ n=
      (∫x in a..b,φ x)+ (⌊b⌋₊+1/2-b)*φ b- (⌊a⌋₊+1/2-a)*φ a
        -∫x in a..b,(⌊x⌋+1/2-x)*deriv φ x:=by
  rw [uIcc_of_le b1.le] at b2
  convert dX b4 b1.le (fun t ht↦ (b2 t ht).differentiableAt) b3 using 1
  unfold B1
  push_cast
  suffices ∫ (x:ℝ) in a..b,(↑⌊x⌋+1/2-↑x)*deriv φ x=-∫ (t:ℝ) in a..b,deriv φ t* (↑t-↑⌊t⌋₊-1/2) by
    rw [this]
    ring_nf!
  rw [←intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx↦ ?_
  rw [uIcc_of_le b1.le,mem_Icc] at hx
  rw [←Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring
lemma bh {a b:ℕ} (ha:a∈Ioo 0 b) {x:ℝ} (b1:x∈ [[(a:ℝ),b]]):
    0<x:=by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le),mem_Icc] at b1
  linarith [(by exact_mod_cast ha.1: (0:ℝ)<a)]
lemma gF {a b:ℕ} {s:ℂ} (b1:s≠1) (ha:a∈Ioo 0 b):
    (∫ (x:ℝ) in a..b,1/ (x:ℂ)^s)=
    (b^ (1-s)-a^ (1-s))/ (1-s):=by
  convert integral_cpow (a:=a) (b:=b) (r:=-s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx↦g1 ?_
    exact (bh ha hx).ne'
  · norm_cast;ring_nf
  · right;refine ⟨(by grind), ?_⟩
    exact fun hx↦ (lt_self_iff_false 0).mp<| bh ha hx
lemma fl {s:ℂ} {x:ℝ} (b1:0<x):
    HasDerivAt (fun (t:ℝ)↦1/ (t:ℂ)^s) (deriv (fun (t:ℝ)↦1/ (t:ℂ)^s) x) x:=by
  exact hasDerivAt_deriv_iff.mpr<|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.dZ s b1) (by simp [cpow_eq_zero_iff,b1.ne'])
lemma cP {s:ℂ} (b2:s≠0) {x:ℝ} (e3:0<x):
    deriv (fun (t:ℝ)↦1/ (t:ℂ)^s) x=(fun (x:ℝ)↦-s* (x:ℂ)^ (-(s+1))) x:=by
  let r:=-s-1
  have b1:r+1≠0:=fun hr↦by simp [neg_ne_zero.mpr b2,r] at hr
  have c0:r≠-1:=fun hr↦ (hr▸b1)<| by norm_num
  have b3:=hasDerivAt_ofReal_cpow_const' e3.ne' c0
  have :=b3.deriv▸deriv_const_mul (-s) (b3).differentiableAt
  convert! this using 2
  · ext y
    by_cases b4: (y:ℂ)=0
    · simp only [b4,ne_eq,b2,not_false_eq_true,zero_cpow,div_zero,
      b1,zero_div,mul_zero]
    · have : (y:ℂ)^s≠0:=fun hy↦b4 ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div,sub_add_cancel,cpow_neg,neg_mul,r]
      field_simp
  · simp only [r]
    ring_nf
lemma eK {s:ℂ} (b1:s≠0) {a b:ℕ} (ha:a∈Ioo 0 b):
    ContinuousOn (deriv (fun (t:ℝ)↦1/ (t:ℂ)^s)) [[a,b]]:=by
  have :EqOn _ (fun (t:ℝ)↦-s* (t:ℂ)^ (-(s+1))) [[a,b]]:=
    fun x hx↦cP b1<| bh ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c:=-s) |>.congr this
  exact fun x hx↦ofReal_mem_slitPlane.mpr<| bh ha hx
lemma gV {a b:ℕ} {s:ℂ} (e3:s≠1) (b1:s≠0) (ha:a∈Ioo 0 b):
    ∑n∈Finset.Ioc a b,1/ (n:ℂ)^s=
    (b^ (1-s)-a^ (1-s))/ (1-s)+1/2* (1/b^ (s))-1/2* (1/a^s)
      +s*∫x in a..b,(⌊x⌋+1/2-x)* (x:ℂ)^ (-(s+1)):=by
  let φ:=fun (x:ℝ)↦1/ (x:ℂ)^s
  let b4:=fun (x:ℝ)↦-s* (x:ℂ)^ (-(s+1))
  have b3:∀x∈ [[(a:ℝ),b]],0<x:=fun x hx↦bh ha hx
  have es:∀x∈ [[(a:ℝ),b]],HasDerivAt φ (deriv φ x) x:=
    fun x hx↦fl (b3 x hx)
  have b2:∀x∈ [[(a:ℝ),b]],deriv φ x=b4 x:=by
    exact fun x hx↦cP b1 (b3 x hx)
  have c0:ContinuousOn (deriv φ) [[a,b]]:=eK b1 ha
  convert fL (by linarith) (by exact_mod_cast ha.2) es c0 using 1
  · congr <;>simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast,Nat.floor_natCast,←intervalIntegral.integral_const_mul]
    simp_rw [mul_div,←mul_div,φ,gF e3 ha]
    conv=>rhs;rw [sub_eq_add_neg]
    congr;any_goals norm_cast;simp only [one_div,add_sub_cancel_left]
    rw [←intervalIntegral.integral_neg,intervalIntegral.integral_congr]
    simp only [φ,one_div] at b2
    intro x hx;simp_rw [b2 x hx,b4];ring_nf
lemma bU {a b x:ℝ} (b1:0<a) (hx:x∈Icc a b):0<x:=
  lt_of_lt_of_le b1 hx.1
lemma bW {a b x:ℝ} (b2:0<a) (b1:a<b) (hx:x∈ [[a,b]]):0<x:=
  lt_of_lt_of_le b2 (uIcc_of_le b1.le▸hx).1
lemma g8 {a b:ℝ} {c:ℝ} (b2:0<a) (b1:a<b)
    (h:c≠0∧0∉ [[a,b]]):
    ∫ (x:ℝ) in a..b,1/x^ (c+1)=(a^ (-c)-b^ (-c))/c:=by
  rw [(by ring : (a^ (-c)-b^ (-c))/c=(b^ (-c)-a^ (-c))/ (-c))]
  have :=integral_rpow (a:=a) (b:=b) (r:=-c-1) (Or.inr ⟨by simp [h.1],h.2⟩)
  simp only [sub_add_cancel] at this
  rw [←this]
  apply intervalIntegral.integral_congr
  intro x hx
  have :0≤x:=(bW b2 b1 hx).le
  simp [eX _ _ _ this,sub_eq_add_neg,add_comm]
lemma bq (x:ℝ): ‖(⌊x⌋+1/2-x)‖ ≤1/2:=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]),(by linarith [Int.floor_le x])⟩
lemma fO (x:ℝ) (hx:0<x) (s:ℂ):
      ‖(⌊x⌋+1/2- (x:ℝ))/ (x:ℂ)^ (s+1)‖ =
      ‖⌊x⌋+1/2-x‖ /x^ ((s+1).re):=by
  simp_rw [norm_div,Complex.norm_cpow_eq_rpow_re_of_pos hx,←norm_real]
  simp
lemma g9 {a b:ℝ} (b2:0<a) (b1:a<b) {s:ℂ}:
  ∫ (x:ℝ) in a..b, ‖(↑⌊x⌋+ (1:ℝ)/2-↑x)/ (x:ℂ)^ (s+1)‖ =
    ∫ (x:ℝ) in a..b, |⌊x⌋+1/2-x| /x^ (s+1).re:=by
  apply intervalIntegral.integral_congr
  exact fun x hx↦fO x (bW b2 b1 hx) s
lemma fP {a b:ℝ} (b1:0<a) {s:ℂ} (x:ℝ)
  (h:x∈Icc a b):|↑⌊x⌋+1/2-x| /x^ (s.re+1)≤1/x^ (s.re+1):=by
  apply div_le_div_of_nonneg_right _ _
  · exact le_trans (bq x) (by norm_num)
  · apply Real.rpow_nonneg<| le_of_lt (bU b1 h)
lemma d1 {a b:ℝ} (b1:0<a) (b2:a<b) {s:ℂ} (b3:0<s.re):
  IntervalIntegrable (fun u↦1/u^ (s.re+1)) MeasureTheory.volume a b:=by
  refine continuousOn_const.div ?_ ?_ |>.intervalIntegrable_of_Icc (le_of_lt b2)
  · exact continuousOn_id.rpow_const fun x hx↦Or.inl (ne_of_gt<| bU b1 hx)
  · exact fun x hx h↦by rw [Real.rpow_eq_zero] at h<;>linarith [bU b1 hx]
open MeasureTheory
lemma eb:Measurable fun (u:ℝ)↦↑⌊u⌋+1/2-u:=by
  refine Measurable.add ?_ measurable_const |>.sub measurable_id
  exact Measurable.comp (by exact fun _ _↦trivial) Int.measurable_floor
open MeasureTheory
lemma fQ {a b:ℝ} {s:ℂ}:
    let g:ℝ→ℝ:=fun u↦|↑⌊u⌋+1/2-u| /u^ (s.re+1);
    AEStronglyMeasurable g
      (Measure.restrict volume (Ι a b)):=by
  intro
  refine (Measurable.div ?_<| measurable_id.pow_const _).aestronglyMeasurable
  exact _root_.continuous_abs.measurable.comp eb
lemma fR {a b:ℝ} (b3:0<a) (b1:a<b) {s:ℂ} (b2:0<s.re):
  IntervalIntegrable (fun u↦|↑⌊u⌋+1/2-u| /u^ (s.re+1)) MeasureTheory.volume a b:=by
  set g:ℝ→ℝ:=(fun u↦|↑⌊u⌋+1/2-u| /u^ (s.re+1))
  apply d1 b3 b1 b2 |>.mono_fun fQ ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs,one_div,norm_inv,abs_div,_root_.abs_abs]
  conv=>rw [div_eq_mul_inv,←one_div];rhs;rw [←one_mul |x^ (s.re+1)|⁻¹]
  refine mul_le_mul ?_ (le_refl _) (by simp)<| by norm_num
  exact le_trans (bq x)<| by norm_num
lemma ga {a b:ℝ} (b2:0<a) (b1:a<b) {s:ℂ} (b3:0<s.re):
  ∫ (x:ℝ) in a..b, |⌊x⌋+1/2-x| /x^ (s.re+1)≤
    ∫ (x:ℝ) in a..b,1/x^ (s.re+1):=by
  apply intervalIntegral.integral_mono_on (le_of_lt b1) ?_ ?_
  · exact fP b2
  · exact fR b2 b1 b3
  · exact d1 b2 b1 b3
lemma gD {a b:ℝ} (b2:0<a) (b1:a<b) {s:ℂ} (b3:0<s.re):
    ∫x in a..b, ‖(⌊x⌋+1/2-x)/ (x:ℂ)^ (s+1)‖ ≤
      (a^ (-s.re)-b^ (-s.re))/s.re:=by
  calc
    _=∫x in a..b, |(⌊x⌋+1/2-x)| /x^ (s+1).re:=g9 b2 b1
    _≤∫x in a..b,1/x^ (s.re+1):=ga b2 b1 b3
    _=(a^ (-s.re)-b^ (-s.re))/s.re:= ?_
  refine g8 (c:=s.re) b2 b1 ⟨ne_of_gt b3, ?_⟩
  exact fun h↦ (lt_self_iff_false 0).mp<| bW b2 b1 h
lemma Finset.iq (M N:ℕ):Finset.Ioc N M=Finset.Ico (N+1) (M+1):=by
  ext a;simp only [Finset.mem_Ioc,Finset.mem_Ico];constructor <;>intro ⟨h₁,h₂⟩<;>omega
lemma eM {N:ℕ} {f:ℕ→ℂ} (hf:Summable f):
    Tendsto (fun (k:ℕ)↦∑n∈Finset.Ico N k,f n) atTop (𝓝 (∑' (n:ℕ),f (n+N))):=by
  have :=Summable.hasSum_iff_tendsto_nat hf (m:=∑' (n:ℕ),f n) |>.mp hf.hasSum
  have const:=tendsto_const_nhds (α:=ℕ) (x:=∑i∈Finset.range N,f i) (f:=atTop)
  have :=Filter.Tendsto.sub this const
  rw [←hf.sum_add_tsum_nat_add N,add_comm,add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N+1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith
lemma Complex.gZ {s:ℂ} (b2:1<s.re):
    Tendsto (fun (x:ℕ)↦ (x:ℂ)^ (1-s)) atTop (𝓝 0):=by
  have b1: (1-s).re≠0:=by simp only [sub_re,one_re];linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (b1)]
  rw [(by simp only [sub_re,one_re,neg_sub]: (1-s).re=- (s-1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop;simp [b2]
lemma Complex.fA {s:ℂ} (hs:0<s.re):
    Tendsto (fun (x:ℕ)↦ ((x:ℂ)^s)⁻¹) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv,Complex.norm_natCast_cpow_of_re_ne_zero _<| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
lemma de:∃C,∀ (x:ℝ), ‖⌊x⌋+1/2-x‖ ≤C:=by
  use 1/2;exact bq
lemma gX {N:ℕ} {s:ℂ} (b1:1<s.re):
    Tendsto (fun k↦∑n∈Finset.Ioc N k,1/ (n:ℂ)^s) atTop
    (𝓝 (∑' (n:ℕ),1/ (n+N+1:ℂ)^s)):=by
  let f:=fun (n:ℕ)↦1/ (n:ℂ)^s
  have hf:=summable_one_div_nat_cpow.mpr b1
  simp_rw [Finset.iq]
  convert eM (f:=fun n↦f (n+1)) (N:=N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr;ext n;simp only [one_div,Nat.cast_add,Nat.cast_one,f]
  · rwa [summable_nat_add_iff (k:=1)]
lemma bl {N:ℕ} (b2:0<N) {s:ℂ} (b1:0<s.re):
    MeasureTheory.IntegrableOn (fun (x:ℝ)↦ (⌊x⌋+1/2-x)* (x:ℂ)^ (-(s+1))) (Ioi N)
    MeasureTheory.volume:=by
  obtain ⟨c,hc⟩:=de
  apply MeasureTheory.Integrable.bdd_mul (c:=c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc;simp only [←Complex.norm_real];simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [b1])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _↦trivial) Int.measurable_floor
lemma gW {N:ℕ} (b2:0<N) {s:ℂ} (b1:1<s.re):
    ∑' (n:ℕ),1/ (n+N+1:ℂ)^s=
    (-N^ (1-s))/ (1-s)-N^ (-s)/2
      +s*∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)* (x:ℂ)^ (-(s+1)):=by
  have b3:s≠0:=fun hs↦by linarith [zero_re▸hs▸b1]
  have b4:s≠1:=fun hs↦ (lt_self_iff_false _).mp<| one_re▸hs▸b1
  apply tendsto_nhds_unique (X:=ℂ) (Y:=ℕ) (l:=atTop)
    (f:=fun k↦ ((k:ℂ)^ (1-s)- (N:ℂ)^ (1-s))/ (1-s)+
      1/2* (1/↑k^s)-1/2* (1/↑N^s)
      +s*∫ (x:ℝ) in (N:ℝ)..k,(⌊x⌋+1/2-x)* (x:ℂ)^ (-(s+1)))
    (b:=(-N^ (1-s))/ (1-s)-N^ (-s)/2
      +s*∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)* (x:ℂ)^ (-(s+1)))
  · apply Filter.Tendsto.congr'
      (f₁:=fun (k:ℕ)↦∑n∈Finset.Ioc N k,1/ (n:ℂ)^s) (l₁:=atTop)
    · apply Filter.eventually_atTop.mpr
      use N+1
      intro k hk
      exact gV (a:=N) (b:=k) b4 b3 ⟨b2,hk⟩
    · exact gX b1
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring :-↑N^ (1-s)/ (1-s)=(0-↑N^ (1-s))/ (1-s)+0)]
      apply gZ b1 |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div,one_mul,one_div,(by congr;ring :𝓝 (0:ℂ)=𝓝 ((0:ℂ)/2))]
      apply Tendsto.div_const<| fA (by positivity)
    · simp_rw [mul_comm_div,one_mul,one_div,cpow_neg];exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a:=N)
        (b:=(fun (n:ℕ)↦ (n:ℝ)))
        (bl b2<| by positivity) tendsto_natCast_atTop_atTop
open MeasureTheory
lemma gE (N:ℕ) (b2:1≤N) {σ t:ℝ} (b1:0<σ):
    ‖∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)/ (x:ℂ)^ ((σ+t*I)+1)‖
    ≤N^ (-σ)/σ:=by
  apply le_trans (by apply norm_integral_le_integral_norm)
  apply le_of_tendsto (x:=atTop (α:=ℝ)) (f:=fun (t:ℝ)↦∫ (x:ℝ) in N..t,
    ‖(⌊x⌋+1/2-x)/ (x:ℂ)^ (σ+t*I+1)‖) ?_ ?_
  · apply intervalIntegral_tendsto_integral_Ioi (μ:=volume) (l:=atTop) (b:=id)
      (f:=fun (x:ℝ)↦ ‖(⌊x⌋+1/2-x)/ (x:ℂ)^ (σ+t*I+1)‖) N ?_ ?_ |>.congr' ?_
    · filter_upwards [Filter.mem_atTop ((N:ℝ))]
      intro u hu
      simp only [id_eq,intervalIntegral.integral_of_le hu,norm_div]
      apply setIntegral_congr_fun (by simp)
      intro x hx;beta_reduce
      iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
      simp
    · apply IntegrableOn.integrable ?_ |>.norm
      convert! bl (s:=σ+t*I) b2 (by simp [b1]) using 1
      simp_rw [div_eq_mul_inv,cpow_neg]
    · exact fun ⦃_⦄a↦a
  · filter_upwards [mem_atTop (N+1:ℝ)] with t ht
    have : (N^ (-σ)-t^ (-σ))/σ≤N^ (-σ)/σ:=
      div_le_div_iff_of_pos_right b1 |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
    apply le_trans ?_ this
    convert! gD (a:=N) (b:=t) (by positivity) (by linarith) ?_<;>simp [b1]
lemma dA:IsOpen {z:ℂ | z≠1∧0<z.re}:=by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g:=fun (z:ℂ)↦z.re) (by continuity) (by continuity)
open MeasureTheory
lemma cz {r:ℝ} (b4:r<0) {N:ℕ} (b1:0<N):
    IntegrableOn (fun (x:ℝ)↦ ‖x^ (r-1)‖ * ‖Real.log x‖)<| Ioi N:=by
  apply IntegrableOn.mono_set (hst:=Set.Ioi_subset_Ici<| le_refl (N:ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g:=fun x↦x^ (r/2-1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx;left;contrapose! b1 with h;exact_mod_cast h▸mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx;simp only [id_eq];contrapose! b1 with h;exact_mod_cast h▸mem_Ici.mp hx
  · have :=isLittleO_log_rpow_atTop (r:=-r/2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually,Filter.eventually_atTop] at this
    obtain ⟨C,hC⟩:=this
    have hh:=hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have :=Filter.eventually_atTop.mp hh
    obtain ⟨x₀,b2⟩:=this
    filter_upwards [hh,Filter.mem_atTop x₀,Filter.mem_atTop 1]
    intro x hx e3 x_pos
    use C
    intro y hy
    simp only [norm_mul,Real.norm_eq_abs,_root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have b3:0<y:=by linarith
    have :y^ (r/2-1)=y^ (r-1)*y^ (-r/2):=by
      rw [←Real.rpow_add b3];ring_nf
    rw [this,abs_mul]
    have c0:y≥x₀:=by linarith
    have :=b2 y c0
    simp only [Real.norm_eq_abs] at this
    rw [←mul_assoc,mul_comm C,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc:=this) (a:= |y^ (r-1)|) (ha:=by simp)
  · have :=integrableOn_Ioi_rpow_iff (s:=r/2-1) (t:=N) (by simp [b1]) |>.mpr
      (by linarith [b4])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1
open MeasureTheory
lemma e9 {N:ℕ} (b2:0<N) {s:ℂ} (b3:0<s.re):
    IntegrableOn (fun (x:ℝ)↦ (⌊x⌋+1/2-x)* (x:ℂ)^ (-(s+1))* (-Real.log x)) (Ioi N)
    volume:=by
  simp_rw [mul_assoc]
  obtain ⟨c,hc⟩:=de
  apply Integrable.bdd_mul (c:=c) ?_ ?_ ?_
  · simp only [neg_add_rev,mul_neg,add_comm,←sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane];linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx;simp only [id_eq];linarith [mem_Ioi.mp hx]
    · simp only [norm_mul,norm_real]
      have :=cz (r:=-s.re) (by linarith) b2
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff,norm_eq_zero,Real.log_eq_zero]
      left
      have b1:0<x:=by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos b1,Real.abs_rpow_of_nonneg b1.le,
        abs_eq_self.mpr b1.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _↦trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x;simp only [←Complex.norm_real];simp
open MeasureTheory
lemma eE {N:ℕ} (b1:0<N) {s:ℂ} (hs:s∈ {s | 0<s.re}):
  HasDerivAt (fun z↦∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)* (x:ℂ)^ (-z-1))
    (∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)* (x:ℂ)^ (-s-1)* (-Real.log x)) s:=by
  simp only [mem_setOf_eq] at hs
  set f:ℝ→ℂ:=fun x↦ (⌊x⌋:ℂ)+1/2-x
  set F:ℂ→ℝ→ℂ:=fun s x↦ (x:ℂ)^ (-s-1)*f x
  set F':ℂ→ℝ→ℂ:=fun s x↦ (x:ℂ)^ (-s-1)* (-Real.log x)*f x
  set ε:=s.re/2
  have h4:0<ε:=by aesop
  set bound:ℝ→ℝ:=fun x↦ |x^ (-s.re/2-1)| * |Real.log x|
  let μ:Measure ℝ:=volume.restrict (Ioi (N:ℝ))
  have es:∀ᶠ (z:ℂ) in 𝓝 s,AEStronglyMeasurable (F z) μ:=by
    have : {z:ℂ | 0<z.re}∈𝓝 s:=by
      rw [mem_nhds_iff]
      refine ⟨{z | 0<z.re},fun ⦃a⦄a↦a,isOpen_lt continuous_const Complex.continuous_re,hs⟩
    filter_upwards [this] with z hz
    convert! bl b1 hz |>.aestronglyMeasurable using 1
    simp only [F,f];ext x;ring_nf
  have h0:Integrable (F s) μ:=by
    convert! bl b1 hs |>.integrable using 1
    simp only [F,f];ext x;ring_nf
  have e3:AEStronglyMeasurable (F' s) μ:=by
    convert! e9 b1 hs |>.aestronglyMeasurable using 1
    simp only [F',f];ext x;ring_nf
  have b3: (Ioi (N:ℝ))⊆ {x | 1<x}:=
      fun x hx↦lt_of_le_of_lt (by simp only [Nat.one_le_cast];omega)<| mem_Ioi.mp hx
  have b2:MeasurableSet {x:ℝ | 1<x}:=(isOpen_lt' 1).measurableSet
  have b4:
    ∀ᵐ (x:ℝ)∂volume.restrict {x | 1<x},∀z∈Metric.ball s ε, ‖F' z x‖ ≤bound x:=by
    filter_upwards [self_mem_ae_restrict b2] with x hx
    intro z hz
    simp only [F',f,bound]
    calc _= ‖(x:ℂ)^ (-z-1)‖ *‖-(Real.log x)‖ * ‖(⌊x⌋+1/2-x)‖ :=by
            simp only [mul_neg,one_div,neg_mul,norm_neg,norm_mul,norm_real,Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋+2⁻¹-x):ℝ):ℂ)=(⌊x⌋:ℂ)+2⁻¹-↑x),
              Complex.norm_real]
         _= ‖x^ (-z.re-1)‖ *‖-(Real.log x)‖ * ‖(⌊x⌋+1/2-x)‖ := ?_
         _= |x^ (-z.re-1)| * |(Real.log x)| * |(⌊x⌋+1/2-x)| :=by simp
         _≤_:= ?_
    · congr! 2
      simp only [Real.norm_eq_abs,norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re,neg_re,one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm,←mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_<| abs_nonneg _
      simp only [Metric.mem_ball,ε,Complex.dist_eq] at hz
      apply le_trans (b:=1* |x^ (-z.re-1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (bq _) (by norm_num))<| abs_nonneg _
      · simp_rw [one_mul,Real.abs_rpow_of_nonneg (by linarith :0≤x)]
        apply Real.rpow_le_rpow_of_exponent_le<| le_abs.mpr (by left;exact hx.le)
        have :=abs_le.mp<| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re,neg_le_sub_iff_le_add,tsub_le_iff_right] at this
        linarith [this.1]
  have gn:∀ᵐ x∂μ,∀z∈Metric.ball s ε, ‖F' z x‖ ≤bound x:=by
    apply ae_restrict_of_ae_restrict_of_subset b3
    exact b4
  have c0:Integrable bound μ:=by
    simp only [bound]
    convert! cz (r:=-s.re/2) (by linarith) b1 using 0
  have h3:∀ᵐ x∂μ,∀z∈Metric.ball s ε,HasDerivAt (fun w↦F w x) (F' z x) z:=by
    simp only [F,F',f]
    apply ae_restrict_of_ae_restrict_of_subset b3
    filter_upwards [b4,self_mem_ae_restrict b2] with x _ h5
    intro z hz
    convert! HasDerivAt.mul_const (c:=fun (w:ℂ)↦ (x:ℂ)^ (-w-1))
      (c':=(x:ℂ)^ (-z-1)*-Real.log x) (d:=(⌊x⌋:ℝ)+1/2-x) ?_ using 1
    convert! HasDerivAt.comp (h:=fun w↦-w-1) (h':=-1) (h₂:=fun w↦x^w)
      (h₂':=x^ (-z-1)*Real.log x) (x:=z) ?_ ?_ using 0
    · simp only [mul_neg,mul_one];congr! 2
    · convert! HasDerivAt.const_cpow (c:=(x:ℂ)) (f:=fun w↦w) (f':=1) (x:=-z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one,mul_eq_mul_left_iff,cpow_eq_zero_iff,ofReal_eq_zero,ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball,ε,Complex.dist_eq,
          neg_eq_iff_eq_neg.mp<| sub_eq_zero.mp h] at hz
        have :=(abs_le.mp<| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re,neg_re,one_re,neg_le_sub_iff_le_add,le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F') (x₀:=s)
    (s:=Metric.ball s ε) (bound:=bound) (μ:=μ) (Metric.ball_mem_nhds s h4)
    es h0 e3 gn c0 h3).2 using 3
  · ext a;simp only [one_div,F,f];ring_nf
  · simp only [one_div,mul_neg,neg_mul,neg_inj,F',f];ring_nf
noncomputable def dj (N:ℕ) (s:ℂ):ℂ:=
    ∑n∈Finset.range (N+1),-1/ (n:ℂ)^s*Real.log n+
    (-N^ (1-s)/ (1-s)^2+Real.log N*N^ (1-s)/ (1-s))+
    Real.log N*N^ (-s)/2+
    (1* (∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)* (x:ℂ)^ (-s-1))+
    s*∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)* (x:ℂ)^ (-s-1)* (-Real.log x))
lemma eu {N:ℕ} (b1:0<N) (s:ℂ):
    HasDerivAt (fun x:ℂ↦-(N:ℂ)^ (-x)/2) (-((-Real.log N)* (N:ℂ)^ (-s))/2) s:=by
  convert! hasDerivAt_neg' s |>.const_cpow (c:=N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]
lemma eC (N:ℕ) {z:ℂ} (b1:z≠0):
    HasDerivAt (fun z↦-(N:ℂ)^z/z)
      (((N:ℂ)^z/z^2)- (Real.log N*N^z/z)) z:=by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c:=fun z↦- (N:ℂ)^z) (d:=fun z↦z⁻¹)
    (c':=- (N:ℂ)^z*Real.log N)
    (d':=- (z^2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log,neg_mul,mul_neg,neg_neg]
    ring_nf
  · simp only [natCast_log,neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c:=(N:ℂ)) (f:=id) (f':=1) (x:=z) (hasDerivAt_id z)
      (by simp [b1]) using 1
    simp only [id_eq,mul_one]
  · exact hasDerivAt_inv b1
lemma fN {N:ℕ} (b1:0<N) {s:ℂ} (b3:0<s.re) (b2:s≠1):
    HasDerivAt (aP N) (dj N s) s:=by
  unfold aP dj
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c:=n) (by aesop) using 1
    all_goals (ring_nf;simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂:=fun z↦-(N:ℂ)^z/z) (h:=fun z↦1-z) (h':=-1)
      (h₂':=((N:ℂ)^ (1-s)/ (1-s)^2-Real.log (N:ℝ)* (N:ℂ)^ (1-s)/ (1-s)))
      (x:=s) ?_ ?_ using 1
    · ring_nf
    · exact eC N (by rw [sub_ne_zero];exact b2.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1;simp
  · convert! eu b1 s using 1;simp only [natCast_log,neg_mul,neg_neg]
  · simp_rw [cF,neg_add,←sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul<| eE b1 b3 using 1
lemma eh {N:ℕ} (b1:0<N):
    dc (aP N) {s:ℂ | s≠1∧0<s.re}:=
  fun _ ⟨hs₁,hs₂⟩↦ (fN b1 hs₂ hs₁).differentiableAt.differentiableWithinAt
lemma ew:
    dc riemannZeta {s:ℂ | s≠1}:=by
  intro z hz
  simp only [mem_setOf_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt
lemma f2:IsPathConnected {z:ℂ | z≠1∧0<z.re}:=by
  use (2:ℂ)
  constructor
  · simp
  intro w hw;simp only [ne_eq,mem_setOf_eq] at hw
  by_cases b1:w.im=0
  · apply JoinedIn.trans (y:=1+I)
    · let f:ℝ→ℂ:=fun t↦ (1+I)*t+2* (1-t)
      have cont:Continuous f:=by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval,ne_eq,image_subset_iff,preimage_setOf_eq,add_re,mul_re,one_re,
        I_re,add_zero,ofReal_re,one_mul,add_im,one_im,I_im,zero_add,ofReal_im,mul_zero,
        sub_zero,re_ofNat,sub_re,im_ofNat,sub_im,sub_self,f]
      intro x hx;simp only [mem_Icc] at hx
      refine ⟨?_,by linarith⟩
      intro h
      rw [Complex.ext_iff] at h;simp [(by apply And.right;simpa [b1] using h:x=0)] at h
    · let f:ℝ→ℂ:=fun t↦w*t+ (1+I)* (1-t)
      have cont:Continuous f:=by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval,ne_eq,image_subset_iff,preimage_setOf_eq,add_re,mul_re,
        ofReal_re,ofReal_im,mul_zero,sub_zero,one_re,I_re,add_zero,sub_re,one_mul,add_im,
        one_im,I_im,zero_add,sub_im,sub_self,f]
      intro x hx;simp only [mem_Icc] at hx
      simp only [mem_setOf_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have :x=1:=by linarith [(by apply And.right;simpa [b1] using h:1-x=0)]
        rw [Complex.ext_iff,one_re,one_im];exact ⟨by simpa [this,b1] using h,b1⟩
      · by_cases b2:x=0
        · simp only [b2];linarith
        · have :0<x:=lt_of_le_of_ne hx.1 (Ne.symm b2)
          have :0≤1-x:=by linarith
          have :=hw.2
          positivity
  · let f:ℝ→ℂ:=fun t↦w*t+2* (1-t)
    have cont:Continuous f:=by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval,ne_eq,image_subset_iff,preimage_setOf_eq,add_re,mul_re,ofReal_re,
      ofReal_im,mul_zero,sub_zero,re_ofNat,sub_re,one_re,im_ofNat,sub_im,one_im,sub_self,
      f]
    intro x hx;simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right;simpa [b1] using h:x=0)] at h
    · by_cases b2:x=0
      · simp only [b2];linarith
      · have :0<x:=lt_of_le_of_ne hx.1 (Ne.symm b2)
        have :0≤1-x:=by linarith
        have :=hw.2
        positivity
lemma i8 {N:ℕ} (b1:0<N) {s:ℂ} (b4:0<s.re) (b2:s≠1):
    aP N s=riemannZeta s:=by
  let f:=riemannZeta
  let g:=aP N
  let U:={z:ℂ | z≠1∧0<z.re}
  have es:AnalyticOnNhd ℂ f U:=by
    apply (ew.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq,setOf_subset_setOf,and_imp,U]
    exact fun a ha _↦ha
  have gn:AnalyticOnNhd ℂ g U:=(eh b1).analyticOnNhd dA
  have b3:IsPreconnected U:=by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected dA).mpr f2
  have h2: (2:ℂ)∈U:=by simp [U]
  have c0:s∈U:=by simp [U,b4,b2]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq es gn b3 h2 ?_ c0).symm
  have e3: {z:ℂ | 1<z.re}∈𝓝 (2:ℂ):=by
    apply mem_nhds_iff.mpr
    use {z:ℂ | 1<z.re}
    simp only [setOf_subset_setOf,imp_self,forall_const,mem_setOf_eq,re_ofNat,
      Nat.one_lt_ofNat,and_true,true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [e3]
  intro z hz
  simp only [f,g,zeta_eq_tsum_one_div_nat_cpow hz,fh]
  nth_rewrite 2 [neg_div]
  rw [←sub_eq_add_neg,←gW b1 hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N+1)]
  norm_cast
open MeasureTheory
open MeasureTheory
open MeasureTheory
open MeasureTheory
end
section
open Complex Set MeasureTheory Real
noncomputable section
namespace aE
namespace cn
theorem cq {s:ℂ} (hσ:0<s.re) (hs:s≠1):
    ‖riemannZeta s‖ ≤1/2+1/ ‖1-s‖ + ‖s‖ /s.re:=by
  have b1:s≠0:=fun h=>by simp [h] at hσ
  have hint:=gE 1 le_rfl (σ:=s.re) (t:=s.im) hσ
  rw [re_add_im] at hint
  simp only [Nat.cast_one,Real.one_rpow] at hint
  rw [←i8 (N:=1) one_pos hσ hs]
  simp only [aP,Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,
    Complex.zero_cpow b1,Nat.cast_one,Complex.one_cpow,div_one,div_zero,zero_add]
  set J:=∫x in Ioi (1:ℝ),((⌊x⌋:ℂ)+1/2-x)/ (x:ℂ)^ (s+1) with hJ
  calc ‖(1:ℂ)+-1/ (1-s)+-1/2+s*J‖
      = ‖(1/2:ℂ)+-(1/ (1-s))+s*J‖ :=by ring_nf
    _≤ ‖(1/2:ℂ)‖ +‖-(1/ (1-s))‖ + ‖s*J‖ :=norm_add₃_le
    _=1/2+1/ ‖1-s‖ + ‖s‖ * ‖J‖ :=by
        simp [norm_neg]
    _≤1/2+1/ ‖1-s‖ + ‖s‖ * (1/s.re):=by gcongr
    _=1/2+1/ ‖1-s‖ + ‖s‖ /s.re:=by ring
theorem f0 (s:ℂ) (hσ: (0.15:ℝ)≤ s.re) (h1:1≤ ‖s-1‖):
    ‖riemannZeta s‖ ≤20/3* (|s.im| +3)^ (1:ℝ):=by
  rw [Real.rpow_one]
  have b1:0<s.re:=by linarith
  have b3:s≠1:=by
    rintro rfl
    norm_num at h1
  have h:=cq b1 b3
  have b2:1/ ‖1-s‖ ≤1:=by
    rw [norm_sub_rev] at h1
    rw [div_le_one (by linarith)]
    exact h1
  have hσ': (3:ℝ)/20≤ s.re:=by
    have :=hσ;norm_num at this⊢;linarith
  have h2: ‖s‖ /s.re≤1+20/3* |s.im| :=by
    have hn: ‖s‖ ≤ |s.re| + |s.im| :=Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos b1] at hn
    calc ‖s‖ /s.re≤ (s.re+ |s.im|)/s.re:=by gcongr
      _=1+ |s.im| /s.re:=by field_simp
      _≤1+ |s.im| / (3/20):=by gcongr
      _=1+20/3* |s.im| :=by ring
  have ht:0≤ |s.im| :=abs_nonneg _
  linarith [h,b2,h2,ht]
theorem ji:
    ∃A C:ℝ,0<C∧∀s:ℂ,(0.15:ℝ)≤ s.re→1≤ ‖s-1‖ →
      ‖riemannZeta s‖ ≤C* (|s.im| +3)^A:=
  ⟨1,20/3,by norm_num,f0⟩
theorem ct {s:ℂ} (hs:2≤ s.re):
    ‖riemannZeta s-1‖ ≤Real.pi^2/6-1:=by
  have b4:1<s.re:=by linarith
  set f:ℕ→ℂ:=fun n=>1/ ((n:ℂ)+1)^s with hf
  have hsum:Summable f:=by
    have h0:=Complex.summable_one_div_nat_cpow.mpr b4
    have :=(summable_nat_add_iff 1).mpr h0
    simpa [f] using this
  have gn:riemannZeta s=∑' n,f n:=zeta_eq_tsum_one_div_nat_add_one_cpow b4
  have h3:f 0=1:=by simp [f]
  have c0:riemannZeta s-1=∑' n,f (n+1):=by
    rw [gn,hsum.tsum_eq_zero_add,h3];ring
  have hle:∀n:ℕ, ‖f (n+1)‖ ≤1/ ((n:ℝ)+2)^2:=by
    intro n
    have b2:0<n+2:=by omega
    have h4:f (n+1)=1/ ((n+2:ℕ):ℂ)^s:=by
      simp only [f]
      congr 2
      push_cast
      ring
    rw [h4,norm_div,norm_one,Complex.norm_natCast_cpow_of_pos b2]
    have es: (1:ℝ)≤ ((n+2:ℕ):ℝ):=by exact_mod_cast b2
    have hpow: ((n+2:ℕ):ℝ)^ (2:ℝ)≤ ((n+2:ℕ):ℝ)^s.re:=
      Real.rpow_le_rpow_of_exponent_le es hs
    rw [Real.rpow_two] at hpow
    have e3: (0:ℝ)< ((n+2:ℕ):ℝ)^2:=by positivity
    calc 1/ ((n+2:ℕ):ℝ)^s.re≤1/ ((n+2:ℕ):ℝ)^2:=
          one_div_le_one_div_of_le e3 hpow
      _=1/ ((n:ℝ)+2)^2:=by push_cast;ring
  have b3:HasSum (fun n:ℕ=>1/ ((n:ℝ)+2)^2) (Real.pi^2/6-1):=by
    have h:=(hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    norm_num [Finset.sum_range_succ] at h
    exact h.congr_fun fun n=>by ring
  rw [c0]
  have b1:Summable (fun n=>f (n+1)):=(summable_nat_add_iff 1).mpr hsum
  calc ‖∑' n,f (n+1)‖ ≤∑' n, ‖f (n+1)‖ :=norm_tsum_le_tsum_norm b1.norm
    _≤∑' n:ℕ,1/ ((n:ℝ)+2)^2:=b1.norm.tsum_le_tsum hle b3.summable
    _=Real.pi^2/6-1:=b3.tsum_eq
theorem e5 {s:ℂ} (hs:2≤ s.re):
    2-Real.pi^2/6≤ ‖riemannZeta s‖ :=by
  have h:=ct hs
  have h': ‖(1:ℂ)‖ - ‖1-riemannZeta s‖ ≤ ‖riemannZeta s‖ :=by
    simpa using norm_sub_norm_le (1:ℂ) (1-riemannZeta s)
  rw [norm_sub_rev] at h'
  simp only [norm_one] at h'
  linarith
lemma dV: (1/3:ℝ)<2-Real.pi^2/6:=by
  have :=Real.pi_lt_d2
  nlinarith [Real.pi_pos]
theorem jh:∀t:ℝ,(1/3:ℝ)≤ ‖riemannZeta (2+t*I)‖ :=by
  intro t
  have h:=e5 (s:=2+t*I) (by simp)
  linarith [dV]
end cn
end aE
end
end
section
open Complex
open scoped Real
namespace B2
noncomputable def a5 (s:ℂ):ℂ:=
  2* (2*π)^ (s-1)*Gamma (1-s)*cos (π* (1-s)/2)
theorem g5 {s:ℂ} (hs:s.im≠0):riemannZeta s=a5 s*riemannZeta (1-s):=by
  have h1:∀n:ℕ,(1-s)≠-(n:ℂ):=by
    intro n h
    apply hs
    have :=congrArg Complex.im h
    simpa using this
  have h2: (1-s)≠1:=by
    intro h
    apply hs
    have :s=0:=by linear_combination-h
    simp [this]
  have :=riemannZeta_one_sub h1 h2
  rw [sub_sub_cancel] at this
  rw [this,a5,neg_sub]
lemma fe (w:ℂ): ‖Complex.cos w‖ ≤Real.exp |w.im| :=by
  rw [Complex.cos,norm_div,Complex.norm_ofNat]
  have h1: ‖Complex.exp (w*I)‖ ≤Real.exp |w.im| :=by
    rw [Complex.norm_exp];simp [neg_le_abs]
  have h2: ‖Complex.exp (-w*I)‖ ≤Real.exp |w.im| :=by
    rw [Complex.norm_exp];simp [le_abs_self]
  have b1:=norm_add_le (Complex.exp (w*I)) (Complex.exp (-w*I))
  linarith
lemma gK {s:ℂ} (hs:0≤ s.re) (b2:s≠0):
    |s.im| * (π/2)- (π/2)*s.re≤ s.im*arg s:=by
  have h4: |arg s| ≤π/2:=abs_arg_le_pi_div_two_iff.mpr hs
  have c0:s.im*arg s= |s.im| * |arg s| :=by
    rw [←abs_mul];symm;apply abs_of_nonneg
    rcases le_or_gt 0 s.im with h | h
    · exact mul_nonneg h (arg_nonneg_iff.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (arg_neg_iff.mpr h).le
  set φ:=π/2- |arg s| with b3
  have b1:0≤φ:=by linarith
  have gn:φ≤π/2:=by linarith [abs_nonneg (arg s)]
  have es:Real.sin φ=s.re/ ‖s‖ :=by
    rw [b3,Real.sin_pi_div_two_sub,Real.cos_abs,cos_arg b2]
  have h3:=Real.mul_le_sin b1 gn
  have b4:0< ‖s‖ :=norm_pos_iff.mpr b2
  have h5:=Real.pi_pos
  have e3:φ≤π/2* (s.re/ ‖s‖):=by
    rw [←es]
    calc φ=π/2* (2/π*φ):=by field_simp
      _≤π/2*Real.sin φ:=by gcongr
  have h0: |s.im| ≤ ‖s‖ :=Complex.abs_im_le_norm s
  have h2: |s.im| *φ≤π/2*s.re:=by
    calc |s.im| *φ≤ ‖s‖ * (π/2* (s.re/ ‖s‖)):=mul_le_mul h0 e3 b1 b4.le
      _=π/2*s.re:=by field_simp
  rw [c0]
  have : |arg s| =π/2-φ:=by rw [b3];ring
  rw [this,mul_sub]
  linarith
lemma gO {s:ℂ} (b2:0≤ s.re) (gn:s.re≤4) (ht:2≤ |s.im|):
    ‖Gamma s‖ ≤Real.exp (4*π)* ‖s‖ ^ (s.re-1/2)*Real.exp (-(π* |s.im| /2)):=by
  obtain ⟨θ,h3,hG⟩:=dm.dP.ac.fx (z:=s) (by linarith)
  have b1:s≠0:=by intro h;rw [h] at ht;simp at ht;linarith
  have hn:0< ‖s‖ :=norm_pos_iff.mpr b1
  rw [hG,Complex.norm_exp]
  have b3: ((s-1/2)*log s-s+ ((Real.log (2*π)/2:ℝ):ℂ)+θ).re
      =(s.re-1/2)*Real.log ‖s‖ -s.im*arg s-s.re+Real.log (2*π)/2+θ.re:=by
    simp [Complex.mul_re,Complex.log_re,Complex.log_im]
  rw [b3,Real.rpow_def_of_pos hn,←Real.exp_add,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have e3:=gK b2 b1
  have c0:θ.re≤1:=by
    have h1:θ.re≤ ‖θ‖ :=le_trans (le_abs_self _) (Complex.abs_re_le_norm θ)
    have h2:1/ (12* (|s.im| -1))≤1:=by
      rw [div_le_one (by linarith)];linarith
    linarith
  have b4:Real.log (2*π)≤2*π:=by
    have :=Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<2*π);linarith
  have h0:=Real.pi_gt_three
  have es:π/2*s.re≤π/2*4:=by gcongr
  linarith
lemma ij {z:ℂ} (e3:-3≤z.re) (es:z.re≤1) (ht:2≤ |z.im|):
    ‖a5 z‖ ≤2*Real.exp (4*π)* ‖1-z‖ ^ ((1-z).re-1/2):=by
  have b3:0≤ (1-z).re:=by simp;linarith
  have b4: (1-z).re≤4:=by simp;linarith
  have b1: |(1-z).im| = |z.im| :=by simp [abs_neg]
  have hG:=gO b3 b4 (by rw [b1];exact ht)
  rw [b1] at hG
  have c0: ‖cos (π* (1-z)/2)‖ ≤Real.exp (π* |z.im| /2):=by
    refine (fe _).trans (le_of_eq ?_)
    congr 1
    have b2: (↑π* (1-z)/2:ℂ).im=π/2* (-z.im):=by
      have : (↑π* (1-z)/2:ℂ)=((π/2:ℝ):ℂ)* (1-z):=by push_cast;ring
      rw [this,Complex.im_ofReal_mul];simp
    rw [b2,abs_mul,abs_neg,abs_of_pos (by positivity : (0:ℝ)<π/2)];ring
  have hpow: ‖(2* (π:ℂ))^ (z-1)‖ ≤1:=by
    have : (2* (π:ℂ))=((2*π:ℝ):ℂ):=by push_cast;ring
    rw [this,norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · nlinarith [Real.pi_gt_three]
    · simp;linarith
  unfold a5
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
  calc 2* ‖(2* (π:ℂ))^ (z-1)‖ * ‖Gamma (1-z)‖ * ‖cos (π* (1-z)/2)‖
      ≤2*1* (Real.exp (4*π)* ‖1-z‖ ^ ((1-z).re-1/2)*
          Real.exp (-(π* |z.im| /2)))*Real.exp (π* |z.im| /2):=by gcongr
    _=2*Real.exp (4*π)* ‖1-z‖ ^ ((1-z).re-1/2)*
          (Real.exp (-(π* |z.im| /2))*Real.exp (π* |z.im| /2)):=by ring
    _=_:=by rw [←Real.exp_add];simp
lemma dr {z:ℂ} (b2:1/4≤z.re) (b3:z.re≤4) (ht:1≤ |z.im|):
    ‖riemannZeta z‖ ≤22* |z.im| :=by
  have b1:z≠1:=by intro h;rw [h] at ht;simp at ht;linarith
  have h:=aE.cn.cq (by linarith) b1
  have h1: |z.im| ≤ ‖1-z‖ :=by
    have :=Complex.abs_im_le_norm (1-z);simpa [abs_neg] using this
  have h2:1/ ‖1-z‖ ≤1:=by rw [div_le_one (by linarith)];linarith
  have h3: ‖z‖ /z.re≤4* ‖z‖ :=by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (norm_nonneg z) (by linarith : (0:ℝ)≤4*z.re-1)]
  have h4: ‖z‖ ≤z.re+ |z.im| :=by
    have :=Complex.norm_le_abs_re_add_abs_im z;rwa [abs_of_pos (by linarith)] at this
  linarith
lemma iG {s:ℂ} (hs:2≤ s.re): ‖riemannZeta s‖ ≤3:=by
  have h:=aE.cn.ct hs
  have h': ‖riemannZeta s‖ ≤ ‖riemannZeta s-1‖ +1:=by
    have :=norm_sub_norm_le (riemannZeta s) 1;simp at this;linarith
  have b1:Real.pi^2/6-1≤2:=by nlinarith [Real.pi_le_four,Real.pi_pos]
  linarith
lemma iu {z:ℂ} (es:-3≤z.re) (h4:z.re≤1/4) (ht:2≤ |z.im|):
    ‖riemannZeta z‖ ≤1200*Real.exp (4*π)* |z.im| ^4:=by
  have e3:z.im≠0:=by intro h;rw [h] at ht;simp at ht;linarith
  rw [g5 e3,norm_mul]
  have b3:=ij es (by linarith) ht
  set w:=1-z with hw
  have gn:w.re=1-z.re:=by simp [hw]
  have b1: |w.im| = |z.im| :=by simp [hw,abs_neg]
  have h0: |z.im| ≤ ‖w‖ :=b1▸Complex.abs_im_le_norm w
  have b4: ‖w‖ ≤3* |z.im| :=by
    have :=Complex.norm_le_abs_re_add_abs_im w
    rw [b1,abs_of_pos (by linarith)] at this;linarith
  have c0:1≤ ‖w‖ :=by linarith
  have hE:=Real.exp_pos (4*π)
  have h3:0≤ |z.im| :=abs_nonneg _
  rcases le_or_gt 2 w.re with hσ | hσ
  · have b2:=iG hσ
    have hp: ‖w‖ ^ (w.re-1/2)≤ (3* |z.im|)^4:=by
      calc ‖w‖ ^ (w.re-1/2)≤ ‖w‖ ^ ((4:ℕ):ℝ):=
            Real.rpow_le_rpow_of_exponent_le c0 (by push_cast;linarith)
        _= ‖w‖ ^4:=Real.rpow_natCast _ _
        _≤ (3* |z.im|)^4:=pow_le_pow_left₀ (by positivity) b4 4
    calc ‖a5 z‖ * ‖riemannZeta w‖ ≤ (2*Real.exp (4*π)* (3* |z.im|)^4)*3:=
          mul_le_mul (b3.trans (by gcongr)) b2 (norm_nonneg _) (by positivity)
      _=486*Real.exp (4*π)* |z.im| ^4:=by ring
      _≤1200*Real.exp (4*π)* |z.im| ^4:=by gcongr;norm_num
  · have b2:=dr (z:=w) (by linarith) (by linarith) (by rw [b1];linarith)
    rw [b1] at b2
    have hp: ‖w‖ ^ (w.re-1/2)≤ (3* |z.im|)^3:=by
      calc ‖w‖ ^ (w.re-1/2)≤ ‖w‖ ^ ((3:ℕ):ℝ):=
            Real.rpow_le_rpow_of_exponent_le c0 (by push_cast;linarith)
        _= ‖w‖ ^3:=Real.rpow_natCast _ _
        _≤ (3* |z.im|)^3:=pow_le_pow_left₀ (by positivity) b4 3
    calc ‖a5 z‖ * ‖riemannZeta w‖ ≤ (2*Real.exp (4*π)* (3* |z.im|)^3)* (22* |z.im|):=
          mul_le_mul (b3.trans (by gcongr)) b2 (norm_nonneg _) (by positivity)
      _=1188*Real.exp (4*π)* |z.im| ^4:=by ring
      _≤1200*Real.exp (4*π)* |z.im| ^4:=by gcongr;norm_num
lemma gI:∃M:ℝ,∀z:ℂ,-3≤z.re→z.re≤4→1≤ |z.im| → |z.im| ≤2→
    ‖riemannZeta z‖ ≤M:=by
  let K:Set ℂ:=(Set.Icc (-3:ℝ) 4×ℂ Set.Icc 1 2)∪ (Set.Icc (-3:ℝ) 4×ℂ Set.Icc (-2) (-1))
  have hK:IsCompact K:=
    (isCompact_Icc.reProdIm isCompact_Icc).union (isCompact_Icc.reProdIm isCompact_Icc)
  have b1:ContinuousOn riemannZeta K:=by
    intro z hz
    refine (differentiableAt_riemannZeta ?_).continuousAt.continuousWithinAt
    rintro rfl
    rcases hz with hz | hz<;>have :=(Complex.mem_reProdIm.mp hz).2<;>simp at this<;>linarith
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn b1
  refine ⟨M,fun z h0 h1 h2 h3=>hM z ?_⟩
  rcases le_or_gt 0 z.im with h | h
  · left;rw [abs_of_nonneg h] at h2 h3;exact Complex.mem_reProdIm.mpr ⟨⟨h0,h1⟩,⟨h2,h3⟩⟩
  · right;rw [abs_of_neg h] at h2 h3
    exact Complex.mem_reProdIm.mpr ⟨⟨h0,h1⟩,⟨by linarith,by linarith⟩⟩
end B2
theorem d0:∃C:ℝ,0<C∧∀z:ℂ,-3≤z.re→z.re≤4→1≤ |z.im| →
    ‖riemannZeta z‖ ≤C* |z.im| ^4:=by
  obtain ⟨M,hM⟩:=B2.gI
  refine ⟨|M| +22+1200*Real.exp (4*π),by positivity,fun z h0 h1 ht=> ?_⟩
  have b3:1≤ |z.im| ^4:=one_le_pow₀ ht
  have hE:=Real.exp_pos (4*π)
  have b2:=abs_nonneg M
  have h4: |z.im| ≤ |z.im| ^4:=by
    calc |z.im| = |z.im| ^1:=(pow_one _).symm
      _≤ |z.im| ^4:=pow_le_pow_right₀ ht (by norm_num)
  have b1:0≤ |z.im| ^4:=by positivity
  have key: ‖riemannZeta z‖ ≤ |M| * |z.im| ^4∨ ‖riemannZeta z‖ ≤22* |z.im| ^4∨
      ‖riemannZeta z‖ ≤1200*Real.exp (4*π)* |z.im| ^4:=by
    rcases le_or_gt |z.im| 2 with h2 | h2
    · left
      calc ‖riemannZeta z‖ ≤M:=hM z h0 h1 ht h2
        _≤ |M| :=le_abs_self M
        _≤ |M| * |z.im| ^4:=le_mul_of_one_le_right b2 b3
    rcases le_or_gt (1/4) z.re with h3 | h3
    · right;left;exact (B2.dr h3 h1 ht).trans (by gcongr)
    · right;right;exact B2.iu h0 h3.le h2.le
  rcases key with h | h | h<;>nlinarith [mul_nonneg b2 b1,mul_nonneg hE.le b1]
end
open Filter Topology
section
noncomputable section
namespace aE
namespace c1
open Complex Filter Topology
def a6 (n:ℕ) (z:ℂ):ℂ:=(1+z/ (n+1))*Complex.exp (-(z/ (n+1)))-1
set_option maxHeartbeats 1600000 in
lemma c3 (n:ℕ) (z:ℂ):
    1+a6 n z=(1+z/ (n+1))*Complex.exp (-(z/ (n+1))):=by
  unfold a6
  ring
set_option maxHeartbeats 1600000 in
lemma bH (n:ℕ): ‖((n:ℂ)+1)‖ =(n:ℝ)+1:=by
  rw [show ((n:ℂ)+1)=(((n:ℝ)+1:ℝ):ℂ) by push_cast;ring,Complex.norm_real]
  rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
set_option maxHeartbeats 1600000 in
lemma di {z:ℂ} {n:ℕ} (h: ‖z‖ ≤ (n:ℝ)+1):
    ‖a6 n z‖ ≤3* (‖z‖ / ((n:ℝ)+1))^2:=by
  set w:ℂ:=z/ ((n:ℂ)+1) with b3
  have c0: (0:ℝ)< (n:ℝ)+1:=by positivity
  have b1: ‖w‖ = ‖z‖ / ((n:ℝ)+1):=by
    rw [b3,norm_div,bH]
  have e3: ‖w‖ ≤1:=by
    rw [b1,div_le_one c0]
    exact h
  have hr: ‖Complex.exp (-w)-1+w‖ ≤ ‖w‖ ^2:=by
    have hx: ‖(-w:ℂ)‖ ≤1:=by rwa [norm_neg]
    have h2:=norm_exp_sub_one_sub_id_le hx
    rw [norm_neg] at h2
    calc ‖Complex.exp (-w)-1+w‖ = ‖Complex.exp (-w)-1- (-w)‖ :=by ring_nf
      _≤ ‖w‖ ^2:=h2
  have b2:a6 n z=(Complex.exp (-w)-1+w)-w^2
      +w* (Complex.exp (-w)-1+w):=by
    unfold a6
    ring
  have b4: ‖(w:ℂ)^2‖ = ‖w‖ ^2:=norm_pow _ _
  calc ‖a6 n z‖
      ≤ ‖(Complex.exp (-w)-1+w)-w^2‖ + ‖w* (Complex.exp (-w)-1+w)‖ :=by
        rw [b2]
        exact norm_add_le _ _
    _≤ (‖w‖ ^2+ ‖w‖ ^2)+ ‖w‖ * ‖w‖ ^2:=by
        have h1: ‖(Complex.exp (-w)-1+w)-w^2‖ ≤ ‖w‖ ^2+ ‖w‖ ^2:=by
          calc ‖(Complex.exp (-w)-1+w)-w^2‖
              ≤ ‖Complex.exp (-w)-1+w‖ + ‖(w:ℂ)^2‖ :=norm_sub_le _ _
            _≤ ‖w‖ ^2+ ‖w‖ ^2:=by
                rw [b4]
                exact add_le_add hr le_rfl
        have h2: ‖w* (Complex.exp (-w)-1+w)‖ ≤ ‖w‖ * ‖w‖ ^2:=by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
        linarith
    _≤3* ‖w‖ ^2:=by nlinarith [norm_nonneg w,e3,sq_nonneg ‖w‖]
    _=3* (‖z‖ / ((n:ℝ)+1))^2:=by rw [b1]
set_option maxHeartbeats 1600000 in
lemma d8 (R:ℝ):Summable (fun n:ℕ=>3* (R/ ((n:ℝ)+1))^2):=by
  have h1:Summable (fun n:ℕ=> (((n:ℝ)+1)^2)⁻¹):=by
    have h2:Summable (fun n:ℕ=> (((n:ℝ))^2)⁻¹):=by
      have :=Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ)<2)
      have heq: (fun n:ℕ=> ((n:ℝ)^ (2:ℝ))⁻¹)=fun n:ℕ=> (((n:ℝ))^2)⁻¹:=by
        funext n
        rw [show ((2:ℝ))=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      rwa [heq] at this
    have :=(summable_nat_add_iff 1).mpr h2
    simpa [add_comm] using this
  have h3: (fun n:ℕ=>3* (R/ ((n:ℝ)+1))^2)
      =fun n:ℕ=> (3*R^2)* ((((n:ℝ)+1)^2)⁻¹):=by
    funext n
    rw [div_pow]
    ring
  rw [h3]
  exact h1.mul_left _
set_option maxHeartbeats 1600000 in
lemma f5 (z:ℂ):Summable (fun n=> ‖a6 n z‖):=by
  refine (d8 ‖z‖).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  refine di ?_
  calc ‖z‖ ≤ (⌈‖z‖⌉₊:ℝ):=Nat.le_ceil _
    _≤ (n:ℝ):=by exact_mod_cast hn
    _≤ (n:ℝ)+1:=by linarith
set_option maxHeartbeats 1600000 in
lemma el (z:ℂ):Multipliable fun n=>1+a6 n z:=
  Complex.multipliable_one_add_of_summable ((f5 z).of_norm)
set_option maxHeartbeats 1600000 in
lemma cY (N:ℕ):
    ((harmonic N:ℚ):ℝ)=∑m∈Finset.range N,(1:ℝ)/ ((m:ℝ)+1):=by
  rw [harmonic]
  push_cast
  refine Finset.sum_congr rfl fun m _=> ?_
  rw [one_div]
set_option maxHeartbeats 1600000 in
lemma fY {z:ℂ} (_hz:z∈Complex.integerComplement) {N:ℕ} (hN:1≤N):
    (Complex.GammaSeq z N)⁻¹
      =z*Complex.exp ((((∑m∈Finset.range N,(1:ℝ)/ ((m:ℝ)+1))
            -Real.log N:ℝ):ℂ)*z)
          *∏n∈Finset.range N,(1+a6 n z):=by
  have h0: (0:ℝ)< (N:ℝ):=by exact_mod_cast hN
  have es:∏n∈Finset.range N,(1+a6 n z)
      =(∏n∈Finset.range N,(1+z/ ((n:ℂ)+1)))
          *Complex.exp (-(∑m∈Finset.range N,z/ ((m:ℂ)+1))):=by
    calc ∏n∈Finset.range N,(1+a6 n z)
        =∏n∈Finset.range N,(1+z/ ((n:ℂ)+1))
            *Complex.exp (-(z/ ((n:ℂ)+1))):=
          Finset.prod_congr rfl fun n _=>c3 n z
      _=(∏n∈Finset.range N,(1+z/ ((n:ℂ)+1)))
            *∏n∈Finset.range N,Complex.exp (-(z/ ((n:ℂ)+1))):=
          Finset.prod_mul_distrib
      _=(∏n∈Finset.range N,(1+z/ ((n:ℂ)+1)))
            *Complex.exp (∑n∈Finset.range N,-(z/ ((n:ℂ)+1))):=by
          rw [Complex.exp_sum]
      _=_:=by rw [←Finset.sum_neg_distrib]
  have h4: ((N.factorial:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have h3: ((N:ℂ))≠0:=Nat.cast_ne_zero.mpr (by omega)
  have c0: (N:ℂ)^z=Complex.exp (((Real.log N:ℝ):ℂ)*z):=by
    rw [Complex.cpow_def_of_ne_zero h3]
    congr 2
    rw [show ((N:ℂ))=(((N:ℝ):ℝ):ℂ) by push_cast;ring]
    exact (Complex.ofReal_log h0.le).symm
  have b4:∏j∈Finset.range (N+1),(z+ (j:ℂ))
      =z*∏n∈Finset.range N,(z+ ((n:ℂ)+1)):=by
    rw [Finset.prod_range_succ']
    rw [Nat.cast_zero,add_zero,mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun n _=> ?_
    push_cast
    ring
  have b1: ((N.factorial:ℕ):ℂ)=∏n∈Finset.range N,((n:ℂ)+1):=by
    rw [show N.factorial=∏n∈Finset.range N,(n+1) from
      (Finset.prod_range_add_one_eq_factorial N).symm]
    push_cast
    rfl
  have e3:∏n∈Finset.range N,(1+z/ ((n:ℂ)+1))
      =(∏n∈Finset.range N,(z+ ((n:ℂ)+1)))/ ((N.factorial:ℕ):ℂ):=by
    have h1:∀n∈Finset.range N,(1+z/ ((n:ℂ)+1))
        =(z+ ((n:ℂ)+1))/ ((n:ℂ)+1):=by
      intro n _
      have hl: ((n:ℂ)+1)≠0:=Nat.cast_add_one_ne_zero n
      field_simp
      ring
    rw [Finset.prod_congr rfl h1,Finset.prod_div_distrib,b1]
  have b2: (((∑m∈Finset.range N,(1:ℝ)/ ((m:ℝ)+1)):ℝ):ℂ)
      =∑m∈Finset.range N,1/ ((m:ℂ)+1):=by
    push_cast
    rfl
  have gn:∑m∈Finset.range N,z/ ((m:ℂ)+1)
      =z*∑m∈Finset.range N,1/ ((m:ℂ)+1):=by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _=> ?_
    ring
  rw [Complex.GammaSeq,es,e3,b4,c0,gn,←b2]
  rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub]
  set A:ℂ:=∏n∈Finset.range N,(z+ ((n:ℂ)+1)) with hA
  set E1:ℂ:=Complex.exp ((((∑m∈Finset.range N,(1:ℝ)/ ((m:ℝ)+1)):ℝ):ℂ)*z)
    with hE1
  set E2:ℂ:=Complex.exp (((Real.log N:ℝ):ℂ)*z) with hh
  have h5:E1≠0:=Complex.exp_ne_zero _
  have h6:E2≠0:=Complex.exp_ne_zero _
  have b3:Complex.exp (-(z* (((∑m∈Finset.range N,(1:ℝ)/ ((m:ℝ)+1)):ℝ):ℂ)))
      =E1⁻¹:=by
    rw [hE1,←Complex.exp_neg]
    congr 1
    ring
  rw [b3]
  field_simp
set_option maxHeartbeats 1600000 in
theorem bL {z:ℂ} (hz:z∈Complex.integerComplement):
    (Complex.Gamma z)⁻¹
      =z*Complex.exp ((Real.eulerMascheroniConstant:ℂ)*z)
          *∏' n:ℕ,(1+a6 n z):=by
  have hzero:∀m:ℕ,z≠-(m:ℂ):=by
    intro m h
    exact hz ⟨-(m:ℤ),by push_cast;rw [h]⟩
  have hL:Tendsto (fun N=> (Complex.GammaSeq z N)⁻¹) atTop (𝓝 ((Complex.Gamma z)⁻¹)):=
    (Complex.GammaSeq_tendsto_Gamma z).inv₀ (Complex.Gamma_ne_zero hzero)
  have b3:Tendsto (fun N:ℕ=>
      ((∑m∈Finset.range N,(1:ℝ)/ ((m:ℝ)+1))-Real.log N:ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant):=by
    refine Real.tendsto_harmonic_sub_log.congr fun n=> ?_
    rw [cY]
  have b2:Tendsto (fun N:ℕ=>Complex.exp
      ((((∑m∈Finset.range N,(1:ℝ)/ ((m:ℝ)+1))-Real.log N:ℝ):ℂ)*z))
      atTop (𝓝 (Complex.exp ((Real.eulerMascheroniConstant:ℂ)*z))):=by
    have h2:Tendsto (fun N:ℕ=>
        ((((∑m∈Finset.range N,(1:ℝ)/ ((m:ℝ)+1))-Real.log N:ℝ):ℂ)))
        atTop (𝓝 ((Real.eulerMascheroniConstant:ℝ):ℂ)):=
      (Complex.continuous_ofReal.tendsto _).comp b3
    exact (Complex.continuous_exp.tendsto _).comp (h2.mul_const z)
  have hP:Tendsto (fun N=>∏n∈Finset.range N,(1+a6 n z)) atTop
      (𝓝 (∏' n:ℕ,(1+a6 n z))):=
    (el z).hasProd.tendsto_prod_nat
  have b1:Tendsto (fun N:ℕ=>z*Complex.exp
      ((((∑m∈Finset.range N,(1:ℝ)/ ((m:ℝ)+1))-Real.log N:ℝ):ℂ)*z)
      *∏n∈Finset.range N,(1+a6 n z)) atTop
      (𝓝 (z*Complex.exp ((Real.eulerMascheroniConstant:ℂ)*z)
        *∏' n:ℕ,(1+a6 n z))):=
    (tendsto_const_nhds.mul b2).mul hP
  have heq:∀ᶠ N in atTop,(Complex.GammaSeq z N)⁻¹
      =z*Complex.exp
        ((((∑m∈Finset.range N,(1:ℝ)/ ((m:ℝ)+1))-Real.log N:ℝ):ℂ)*z)
      *∏n∈Finset.range N,(1+a6 n z):=by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact fY hz hN
  exact tendsto_nhds_unique (hL.congr' heq) b1
set_option maxHeartbeats 1600000 in
lemma cC {z:ℂ} (hz:z∈Complex.integerComplement) (n:ℕ):
    logDeriv (fun s=>1+a6 n s) z=1/ (z+n+1)-1/ ((n:ℂ)+1):=by
  have gn: ((n:ℂ)+1)≠0:=Nat.cast_add_one_ne_zero n
  have b1:z+ ((n:ℂ)+1)≠0:=by
    have :=Complex.integerComplement_add_ne_zero hz ((n:ℤ)+1)
    push_cast at this⊢
    convert this using 2
  have c0:z+ (n:ℂ)+1≠0:=by
    rw [add_assoc]
    exact b1
  have b3: (fun s=>1+a6 n s)
      =fun s:ℂ=> (1+s/ ((n:ℂ)+1))*Complex.exp (-(s/ ((n:ℂ)+1))):=by
    funext s
    exact c3 n s
  rw [b3]
  have h6: (1+z/ ((n:ℂ)+1))≠0:=by
    intro h
    apply b1
    have h2:=congrArg (fun t=>t* ((n:ℂ)+1)) h
    simp only [add_mul,one_mul,zero_mul] at h2
    rw [div_mul_cancel₀ _ gn] at h2
    rw [←h2]
    ring
  have e3:HasDerivAt (fun s:ℂ=>1+s/ ((n:ℂ)+1)) (1/ ((n:ℂ)+1)) z:=by
    have h3:=((hasDerivAt_id z).div_const ((n:ℂ)+1)).const_add 1
    simpa [one_div] using h3
  have es:HasDerivAt (fun s:ℂ=>Complex.exp (-(s/ ((n:ℂ)+1))))
      (-(1/ ((n:ℂ)+1))*Complex.exp (-(z/ ((n:ℂ)+1)))) z:=by
    have b4:HasDerivAt (fun s:ℂ=>-(s/ ((n:ℂ)+1))) (-(1/ ((n:ℂ)+1))) z:=by
      exact ((hasDerivAt_id z).div_const ((n:ℂ)+1)).neg
    have h5:=b4.cexp
    simpa [mul_comm] using h5
  have b2:HasDerivAt
      (fun s:ℂ=> (1+s/ ((n:ℂ)+1))*Complex.exp (-(s/ ((n:ℂ)+1))))
      (1/ ((n:ℂ)+1)*Complex.exp (-(z/ ((n:ℂ)+1)))
        + (1+z/ ((n:ℂ)+1))* (-(1/ ((n:ℂ)+1))*Complex.exp (-(z/ ((n:ℂ)+1))))) z:=
    e3.mul es
  unfold logDeriv
  rw [Pi.div_apply,b2.deriv]
  have h0:Complex.exp (-(z/ ((n:ℂ)+1)))≠0:=Complex.exp_ne_zero _
  have h3: (1:ℂ)+ (n:ℂ)+z≠0:=by
    intro h
    apply c0
    linear_combination h
  field_simp [h3]
  have h4: ((1:ℂ)+ (n:ℂ)+z)* ((1+ (n:ℂ)+z)⁻¹)=1:=mul_inv_cancel₀ h3
  linear_combination (-z)*h4
set_option maxHeartbeats 1600000 in
theorem cA {z:ℂ} (hz:z∈Complex.integerComplement):
    Summable (fun n:ℕ=>1/ ((n:ℂ)+1)-1/ (z+n+1)):=by
  refine Summable.of_norm ?_
  refine Summable.of_norm_bounded_eventually
    (g:=fun n:ℕ=>2* ‖z‖ * ((((n:ℝ)+1)^2)⁻¹)) ?_ ?_
  · have h1:Summable (fun n:ℕ=> (((n:ℝ)+1)^2)⁻¹):=by
      have h2:Summable (fun n:ℕ=> (((n:ℝ))^2)⁻¹):=by
        have h3:=Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ)<2)
        have heq: (fun n:ℕ=> ((n:ℝ)^ (2:ℝ))⁻¹)=fun n:ℕ=> (((n:ℝ))^2)⁻¹:=by
          funext n
          rw [show ((2:ℝ))=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
        rwa [heq] at h3
      have h4:=(summable_nat_add_iff 1).mpr h2
      simpa [add_comm] using h4
    exact h1.mul_left _
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop ⌈2* ‖z‖⌉₊] with n hn
    have e3: ((n:ℂ)+1)≠0:=Nat.cast_add_one_ne_zero n
    have b2:z+ ((n:ℂ)+1)≠0:=by
      have :=Complex.integerComplement_add_ne_zero hz ((n:ℤ)+1)
      push_cast at this⊢
      convert this using 2
    have b4:z+ (n:ℂ)+1≠0:=by
      rw [add_assoc]
      exact b2
    have b1:1/ ((n:ℂ)+1)-1/ (z+n+1)
        =z/ (((n:ℂ)+1)* (z+n+1)):=by
      field_simp
      ring
    have c0:2* ‖z‖ ≤ (n:ℝ):=by
      calc 2* ‖z‖ ≤ (⌈2* ‖z‖⌉₊:ℝ):=Nat.le_ceil _
        _≤ (n:ℝ):=by exact_mod_cast hn
    have b3: ((n:ℝ)+1)/2≤ ‖z+ (n:ℂ)+1‖ :=by
      have h1: ‖((n:ℂ)+1)‖ - ‖z‖ ≤ ‖z+ (n:ℂ)+1‖ :=by
        have h2:=norm_sub_le (z+ (n:ℂ)+1) z
        have h3: (z+ (n:ℂ)+1)-z=((n:ℂ)+1):=by ring
        rw [h3] at h2
        linarith
      rw [bH] at h1
      linarith [norm_nonneg z]
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),b1,norm_div,norm_mul,
      bH]
    calc ‖z‖ / (((n:ℝ)+1)* ‖z+ (n:ℂ)+1‖)
        ≤ ‖z‖ / (((n:ℝ)+1)* (((n:ℝ)+1)/2)):=by
          gcongr
      _=2* ‖z‖ * ((((n:ℝ)+1)^2)⁻¹):=by
          field_simp
set_option maxHeartbeats 1600000 in
theorem eR {z:ℂ} (hz:z∈Complex.integerComplement):
    HasSum (fun n:ℕ=>1/ ((n:ℂ)+1)-1/ (z+n+1))
      (Complex.digamma z+ (Real.eulerMascheroniConstant:ℂ)+1/z):=by
  set b1:ℂ:=((Real.eulerMascheroniConstant:ℝ):ℂ) with b2
  have hM:z≠0:=Complex.integerComplement.ne_zero hz
  have hzero:∀m:ℕ,z≠-(m:ℂ):=by
    intro m h
    exact hz ⟨-(m:ℤ),by push_cast;rw [h]⟩
  have gn:Complex.Gamma z≠0:=Complex.Gamma_ne_zero hzero
  have e3:IsOpen Complex.integerComplement:=isOpen_compl_range_intCast
  set U:Set ℂ:=Metric.ball (0:ℂ) (‖z‖ +1) with hU
  have b4:IsOpen U:=Metric.isOpen_ball
  have hN:z∈U:=by
    rw [hU,Metric.mem_ball,dist_zero_right]
    linarith [norm_nonneg z]
  have hv:MultipliableLocallyUniformlyOn (fun n (s:ℂ)=>1+a6 n s) U:=by
    refine Summable.multipliableLocallyUniformlyOn_nat_one_add b4
      (d8 (‖z‖ +1)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖ +1⌉₊] with n hn x hx
      have hK: ‖x‖ ≤ ‖z‖ +1:=by
        rw [hU,Metric.mem_ball,dist_zero_right] at hx
        linarith
      have b3: ‖z‖ +1≤ (n:ℝ)+1:=by
        calc ‖z‖ +1≤ (⌈‖z‖ +1⌉₊:ℝ):=Nat.le_ceil _
          _≤ (n:ℝ):=by exact_mod_cast hn
          _≤ (n:ℝ)+1:=by linarith
      calc ‖a6 n x‖ ≤3* (‖x‖ / ((n:ℝ)+1))^2:=
            di (le_trans hK b3)
        _≤3* ((‖z‖ +1)/ ((n:ℝ)+1))^2:=by
            gcongr
    · intro n
      have hc:Continuous (a6 n):=by
        unfold a6
        fun_prop
      exact hc.continuousOn
  have hC:∀n:ℕ,(fun s:ℂ=>1+a6 n s) z≠0:=by
    intro n
    have b3: ((n:ℂ)+1)≠0:=Nat.cast_add_one_ne_zero n
    have hQ:z+ ((n:ℂ)+1)≠0:=by
      have :=Complex.integerComplement_add_ne_zero hz ((n:ℤ)+1)
      push_cast at this⊢
      convert this using 2
    simp only [c3]
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    intro h
    apply hQ
    have h2:=congrArg (fun t=>t* ((n:ℂ)+1)) h
    simp only [add_mul,one_mul,zero_mul] at h2
    rw [div_mul_cancel₀ _ b3] at h2
    rw [←h2]
    ring
  have h4:z*Complex.exp (b1*z)≠0:=mul_ne_zero hM (Complex.exp_ne_zero _)
  have h0: (∏' n:ℕ,(1+a6 n z))≠0:=by
    intro h
    have h2:=bL hz
    rw [←b2,h,mul_zero] at h2
    exact inv_ne_zero gn h2
  have h6:Summable fun n:ℕ=>logDeriv (fun s=>1+a6 n s) z:=by
    have hl: (fun n:ℕ=>logDeriv (fun s=>1+a6 n s) z)
        =fun n:ℕ=>-(1/ ((n:ℂ)+1)-1/ (z+n+1)):=by
      funext n
      rw [cC hz n]
      ring
    rw [hl]
    exact (cA hz).neg
  have hu:logDeriv (fun s=>∏' n:ℕ,(1+a6 n s)) z
      =∑' n:ℕ,logDeriv (fun s=>1+a6 n s) z:=by
    refine logDeriv_tprod_eq_tsum b4 hN hC ?_ h6 hv h0
    intro n
    have hd:Differentiable ℂ fun s:ℂ=>1+a6 n s:=by
      unfold a6
      fun_prop
    exact hd.differentiableOn
  have c0:Differentiable ℂ fun s:ℂ=>s*Complex.exp (b1*s):=by
    fun_prop
  have hh:DifferentiableAt ℂ (fun s=>∏' n:ℕ,(1+a6 n s)) z:=by
    have hJ: (fun s:ℂ=> (Complex.Gamma s)⁻¹/ (s*Complex.exp (b1*s)))
        =ᶠ[nhds z] (fun s=>∏' n:ℕ,(1+a6 n s)):=by
      filter_upwards [e3.mem_nhds hz] with s hs
      have h2:=bL hs
      rw [←b2] at h2
      have hH:s*Complex.exp (b1*s)≠0:=
        mul_ne_zero (Complex.integerComplement.ne_zero hs) (Complex.exp_ne_zero _)
      rw [h2]
      exact mul_div_cancel_left₀ _ hH
    have hd:DifferentiableAt ℂ
        (fun s:ℂ=> (Complex.Gamma s)⁻¹/ (s*Complex.exp (b1*s))) z:=by
      refine DifferentiableAt.div ?_ (c0 z) h4
      exact Complex.differentiable_one_div_Gamma z
    exact hd.congr_of_eventuallyEq hJ.symm
  have hr:logDeriv (fun s=> (Complex.Gamma s)⁻¹) z=-Complex.digamma z:=by
    have h1:logDeriv ((·⁻¹)∘Complex.Gamma) z
        =logDeriv (·⁻¹) (Complex.Gamma z)*deriv Complex.Gamma z:=by
      refine logDeriv_comp ?_ (Complex.differentiableAt_Gamma z hzero)
      exact differentiableAt_inv gn
    rw [show (fun s=> (Complex.Gamma s)⁻¹)=(·⁻¹)∘Complex.Gamma from rfl,h1,logDeriv_inv]
    rw [Complex.digamma_def,logDeriv_apply]
    field_simp
  have h3: (fun s=> (Complex.Gamma s)⁻¹)
      =ᶠ[nhds z] fun s=> (s*Complex.exp (b1*s))*∏' n:ℕ,(1+a6 n s):=by
    filter_upwards [e3.mem_nhds hz] with s hs
    have h2:=bL hs
    rw [←b2] at h2
    rw [h2]
  have ht:logDeriv (fun s=> (Complex.Gamma s)⁻¹) z
      =logDeriv (fun s=> (s*Complex.exp (b1*s))*∏' n:ℕ,(1+a6 n s)) z:=by
    unfold logDeriv
    rw [Pi.div_apply,Pi.div_apply,h3.deriv_eq,h3.eq_of_nhds]
  have hmul:logDeriv (fun s=> (s*Complex.exp (b1*s))*∏' n:ℕ,(1+a6 n s)) z
      =logDeriv (fun s:ℂ=>s*Complex.exp (b1*s)) z
        +logDeriv (fun s=>∏' n:ℕ,(1+a6 n s)) z:=
    logDeriv_mul z h4 h0 (c0 z) hh
  have hE:logDeriv (fun s:ℂ=>s*Complex.exp (b1*s)) z=1/z+b1:=by
    have hB:HasDerivAt (fun s:ℂ=>s*Complex.exp (b1*s))
        (1*Complex.exp (b1*z)+z* (b1*Complex.exp (b1*z))) z:=by
      have h1:HasDerivAt (fun s:ℂ=>Complex.exp (b1*s)) (b1*Complex.exp (b1*z)) z:=by
        have hF:HasDerivAt (fun s:ℂ=>b1*s) b1 z:=by
          simpa using (hasDerivAt_id z).const_mul b1
        have h5:=hF.cexp
        simpa [mul_comm] using h5
      exact (hasDerivAt_id z).mul h1
    unfold logDeriv
    rw [Pi.div_apply,hB.deriv]
    have he:Complex.exp (b1*z)≠0:=Complex.exp_ne_zero _
    field_simp
  have es:-Complex.digamma z
      =(1/z+b1)+∑' n:ℕ,logDeriv (fun s=>1+a6 n s) z:=by
    rw [←hr,ht,hmul,hE,hu]
  have hA:∑' n:ℕ,(1/ ((n:ℂ)+1)-1/ (z+n+1))
      =Complex.digamma z+b1+1/z:=by
    have h1:∑' n:ℕ,logDeriv (fun s=>1+a6 n s) z
        =∑' n:ℕ,-(1/ ((n:ℂ)+1)-1/ (z+n+1)):=by
      congr 1
      funext n
      rw [cC hz n]
      ring
    rw [h1,tsum_neg] at es
    linear_combination es
  have h:=(cA hz).hasSum
  rwa [hA] at h
end c1
end aE
end
end
section
noncomputable section
namespace aE
namespace dn
open Complex Filter Topology MeasureTheory intervalIntegral Set
set_option maxHeartbeats 1600000 in
theorem ed (c:ℂ) (f:ℝ→ℂ) (a b:ℝ):
    ∫x in a..b,f x*c=(∫x in a..b,f x)*c:=
  intervalIntegral.integral_mul_const c f
set_option maxHeartbeats 1600000 in
theorem f7 {w:ℂ} (x:ℝ): |w.im| ≤ ‖(x:ℂ)+w‖ :=by
  have :=Complex.abs_im_le_norm ((x:ℂ)+w)
  simpa using this
set_option maxHeartbeats 1600000 in
theorem dH {w:ℂ} (hw:0<w.re) {x:ℝ} (hx:0≤x):0< ((x:ℂ)+w).re:=by
  simp;linarith
set_option maxHeartbeats 1600000 in
theorem fm {w:ℂ} (hw:0<w.re) {x:ℝ} (hx:0≤x):
    (x:ℂ)+w∈Complex.slitPlane:=
  Complex.mem_slitPlane_iff.mpr (Or.inl (dH hw hx))
set_option maxHeartbeats 1600000 in
theorem add_ne_zero {w:ℂ} (hw:0<w.re) {x:ℝ} (hx:0≤x): (x:ℂ)+w≠0:=
  fun h=>by have :=dH hw hx;rw [h] at this;simp at this
set_option maxHeartbeats 1600000 in
theorem f9 {w:ℂ} (hw:0<w.re) {x:ℝ} (hx:0≤x):
    HasDerivAt (fun y:ℝ=>Complex.log ((y:ℂ)+w)) (((x:ℂ)+w)⁻¹) x:=by
  have h1:HasDerivAt (fun z:ℂ=>Complex.log (z+w)) (((x:ℂ)+w)⁻¹) (x:ℂ):=by
    have :=(Complex.hasDerivAt_log (fm hw hx)).comp (x:ℂ)
      ((hasDerivAt_id (x:ℂ)).add_const w)
    simpa [Function.comp_def] using this
  exact h1.comp_ofReal
set_option maxHeartbeats 1600000 in
theorem cr {w:ℂ} (hw:0<w.re) {m:ℝ} (hm:0≤ m):
    ∫x in m..(m+1),((x:ℂ)+w)⁻¹
      =Complex.log (((m+1:ℝ):ℂ)+w)-Complex.log ((m:ℂ)+w):=by
  have b1:ContinuousOn (fun x:ℝ=> ((x:ℂ)+w)⁻¹) (uIcc m (m+1)):=by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact add_ne_zero hw (by linarith [hx.1])
  rw [integral_eq_sub_of_hasDerivAt (f:=fun y:ℝ=>Complex.log ((y:ℂ)+w))
    (fun x hx=>by
      rw [uIcc_of_le (by linarith)] at hx
      exact f9 hw (by linarith [hx.1]))
    (b1.intervalIntegrable)]
set_option maxHeartbeats 1600000 in
theorem gl {w:ℂ} {x m:ℝ} (b2: (x:ℂ)+w≠0) (b1: (m:ℂ)+w≠0):
    ((x:ℂ)+w)⁻¹
      =((m:ℂ)+w)⁻¹- ((x-m:ℝ):ℂ)/ ((m:ℂ)+w)^2
        + ((x-m:ℝ):ℂ)^2/ (((m:ℂ)+w)^2* ((x:ℂ)+w)):=by
  field_simp
  push_cast
  ring
def eps (w:ℂ) (m:ℝ):ℂ:=
  ∫x in m..(m+1),((x-m:ℝ):ℂ)^2/ (((m:ℂ)+w)^2* ((x:ℂ)+w))
set_option maxHeartbeats 1600000 in
theorem cI {w:ℂ} (hw:0<w.re) {m:ℝ} (hm:0≤ m):
    ∫x in m..(m+1),((x:ℂ)+w)⁻¹
      =((m:ℂ)+w)⁻¹- (1/2:ℂ)/ ((m:ℂ)+w)^2+eps w m:=by
  have b1:=add_ne_zero hw hm
  have b2:∫x in m..(m+1),((x:ℂ)+w)⁻¹=∫x in m..(m+1),
      (((m:ℂ)+w)⁻¹- ((x-m:ℝ):ℂ)/ ((m:ℂ)+w)^2
        + ((x-m:ℝ):ℂ)^2/ (((m:ℂ)+w)^2* ((x:ℂ)+w))):=by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact gl (add_ne_zero hw (by linarith [hx.1])) b1
  rw [b2]
  have hI:∀ {f:ℝ→ℂ},Continuous f→IntervalIntegrable f volume m (m+1):=
    fun hf=>hf.intervalIntegrable _ _
  have hR:IntervalIntegrable (fun x:ℝ=>
      ((x-m:ℝ):ℂ)^2/ (((m:ℂ)+w)^2* ((x:ℂ)+w))) volume m (m+1):=by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact mul_ne_zero (pow_ne_zero _ b1) (add_ne_zero hw (by linarith [hx.1]))
  have b3:∫x in m..(m+1),((x-m:ℝ):ℂ)/ ((m:ℂ)+w)^2
      =((1/2:ℝ):ℂ)* ((((m:ℂ)+w)^2)⁻¹):=by
    have e: (fun x:ℝ=> ((x-m:ℝ):ℂ)/ ((m:ℂ)+w)^2)
        =fun x:ℝ=> ((x-m:ℝ):ℂ)* ((((m:ℂ)+w)^2)⁻¹):=by
      funext x;rw [div_eq_mul_inv]
    rw [e,ed,intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_sub_right (fun u:ℝ=>u) m]
    simp only [sub_self,add_sub_cancel_left,integral_id]
    norm_num
  rw [integral_add ((hI (by fun_prop)).sub (hI (by fun_prop))) hR,
    integral_sub (hI (by fun_prop)) (hI (by fun_prop)),intervalIntegral.integral_const,b3,
    show m+1-m=(1:ℝ) by ring,one_smul]
  unfold eps
  push_cast
  ring
set_option maxHeartbeats 1600000 in
theorem ds {w:ℂ} (hw:0<w.re) (ht:1/2≤ |w.im|) {m:ℝ} (hm:0≤ m):
    ‖eps w m‖ ≤1/ (3* ‖(m:ℂ)+w‖ ^2* |w.im|):=by
  have b1:=add_ne_zero hw hm
  have hM:0< ‖(m:ℂ)+w‖ :=norm_pos_iff.mpr b1
  have b3:0< |w.im| :=by linarith
  unfold eps
  calc ‖∫x in m..(m+1),((x-m:ℝ):ℂ)^2/ (((m:ℂ)+w)^2* ((x:ℂ)+w))‖
      ≤∫x in m..(m+1), ‖((x-m:ℝ):ℂ)^2/ (((m:ℂ)+w)^2* ((x:ℂ)+w))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _≤∫x in m..(m+1),(x-m)^2/ (‖(m:ℂ)+w‖ ^2* |w.im|):=by
        apply intervalIntegral.integral_mono_on (by linarith)
        · refine (ContinuousOn.intervalIntegrable ?_).norm
          apply ContinuousOn.div (by fun_prop) (by fun_prop)
          intro x hx
          rw [uIcc_of_le (by linarith)] at hx
          exact mul_ne_zero (pow_ne_zero _ b1) (add_ne_zero hw (by linarith [hx.1]))
        · exact (by fun_prop :Continuous fun x:ℝ=> (x-m)^2/ (‖(m:ℂ)+w‖ ^2* |w.im|))
            |>.intervalIntegrable _ _
        · intro x hx
          have b4:0≤x:=by linarith [hx.1]
          have b2: |w.im| ≤ ‖(x:ℂ)+w‖ :=f7 x
          rw [norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,
            sq_abs]
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left b2 (by positivity)
    _=1/ (3* ‖(m:ℂ)+w‖ ^2* |w.im|):=by
        rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_sub_right (fun u:ℝ=>u^2) m]
        simp only [sub_self,add_sub_cancel_left,integral_pow]
        norm_num
        field_simp
section Seq
variable {w:ℂ}
set_option maxHeartbeats 1600000 in
theorem i2 (hw:0<w.re) (n:ℕ):0< ((n:ℂ)+1+w).re:=by
  simp;positivity
set_option maxHeartbeats 1600000 in
theorem bs (hw:0<w.re) (n:ℕ): (n:ℂ)+1+w≠0:=fun h=>by
  have :=i2 hw n;rw [h] at this;simp at this
set_option maxHeartbeats 1600000 in
theorem dh (hw:0<w.re) (n:ℕ): (n:ℝ)+1≤ ‖(n:ℂ)+1+w‖ :=by
  have h:=Complex.re_le_norm ((n:ℂ)+1+w)
  simp at h;linarith
set_option maxHeartbeats 1600000 in
theorem hO (hw:0<w.re) (n:ℕ):
    ((n:ℂ)+1+w)⁻¹
      =(Complex.log (((n+1:ℕ):ℂ)+1+w)-Complex.log ((n:ℂ)+1+w))
        + (1/2:ℂ)/ ((n:ℂ)+1+w)^2-eps w ((n:ℝ)+1):=by
  have hm: (0:ℝ)≤ (n:ℝ)+1:=by positivity
  have h1:=cI hw hm
  have h2:=cr hw hm
  rw [h2] at h1
  have e1: ((((n:ℝ)+1:ℝ)):ℂ)+w=(n:ℂ)+1+w:=by push_cast;ring
  have e2: ((((n:ℝ)+1+1:ℝ)):ℂ)+w=((n+1:ℕ):ℂ)+1+w:=by push_cast;ring
  rw [e1,e2] at h1
  linear_combination (-1:ℂ)*h1
def aj (w:ℂ) (n:ℕ):ℂ:=1/ (((n:ℂ)+1+w)^2* ((n:ℂ)+2+w))
set_option maxHeartbeats 1600000 in
theorem fZ (hw:0<w.re) (n:ℕ):
    1/ ((n:ℂ)+1+w)^2
      =(((n:ℂ)+1+w)⁻¹- (((n+1:ℕ):ℂ)+1+w)⁻¹)+aj w n:=by
  have h1:=bs hw n
  have h2:=bs hw (n+1)
  have e: ((n+1:ℕ):ℂ)+1+w=(n:ℂ)+2+w:=by push_cast;ring
  rw [e] at h2⊢
  unfold aj
  field_simp
  ring
set_option maxHeartbeats 1600000 in
theorem cb (hw:0<w.re) (ht:1/2≤ |w.im|) (n:ℕ):
    ‖aj w n‖ ≤1/ (‖(n:ℂ)+1+w‖ ^2* |w.im|):=by
  have h1:=bs hw n
  have b1: |w.im| ≤ ‖(n:ℂ)+2+w‖ :=by
    have :=Complex.abs_im_le_norm ((n:ℂ)+2+w);simpa using this
  have b2:0< |w.im| :=by linarith
  unfold aj
  rw [norm_div,norm_one,norm_mul,norm_pow]
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  exact mul_le_mul_of_nonneg_left b1 (by positivity)
set_option maxHeartbeats 1600000 in
theorem bP (hw:0<w.re) (ht:1/2≤ |w.im|) (n:ℕ):
    ‖eps w ((n:ℝ)+1)‖ ≤1/ (3* ‖(n:ℂ)+1+w‖ ^2* |w.im|):=by
  have :=ds hw ht (m:=(n:ℝ)+1) (by positivity)
  rw [show ((((n:ℝ)+1:ℝ)):ℂ)+w=(n:ℂ)+1+w by push_cast;ring] at this
  exact this
set_option maxHeartbeats 1600000 in
theorem gv (hw:0<w.re) (N:ℕ):
    ∑n∈Finset.range N,(1/ ((n:ℂ)+1)-1/ (w+n+1))
      =(∑n∈Finset.range N,1/ ((n:ℂ)+1))
        - (Complex.log ((N:ℂ)+1+w)-Complex.log ((0:ℕ)+1+w:ℂ))
        - (1/2:ℂ)* (((0:ℕ)+1+w:ℂ)⁻¹- ((N:ℂ)+1+w)⁻¹
            +∑n∈Finset.range N,aj w n)
        +∑n∈Finset.range N,eps w ((n:ℝ)+1):=by
  rw [Finset.sum_sub_distrib]
  have b1:∀n∈Finset.range N,(1:ℂ)/ (w+n+1)
      =(Complex.log (((n+1:ℕ):ℂ)+1+w)-Complex.log ((n:ℂ)+1+w))
        + (1/2:ℂ)* ((((n:ℂ)+1+w)⁻¹- (((n+1:ℕ):ℂ)+1+w)⁻¹)+aj w n)
        -eps w ((n:ℝ)+1):=by
    intro n _
    have A:=hO hw n
    have B:=fZ hw n
    rw [show (1:ℂ)/ (w+n+1)=((n:ℂ)+1+w)⁻¹ by rw [one_div];ring_nf]
    linear_combination A+ (1/2:ℂ)*B
  rw [Finset.sum_congr rfl b1,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_range_sub (fun n=>Complex.log ((n:ℂ)+1+w)) N,←Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_range_sub' (fun n=> ((n:ℂ)+1+w)⁻¹) N]
  push_cast
  ring
set_option maxHeartbeats 1600000 in
theorem fH (hw:0<w.re) (n:ℕ):
    ((n:ℝ)+1)^2+w.im^2≤ ‖(n:ℂ)+1+w‖ ^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply]
  have b2: ((n:ℂ)+1+w).re=(n:ℝ)+1+w.re:=by simp
  have b1: ((n:ℂ)+1+w).im=w.im:=by simp
  rw [b2,b1]
  nlinarith
set_option maxHeartbeats 1600000 in
theorem eG (hw:0<w.re) (ht:1/2≤ |w.im|) (n:ℕ):
    1/ ‖(n:ℂ)+1+w‖ ^2≤2* (1/ ((n:ℝ)+ |w.im|)-1/ ((n:ℝ)+1+ |w.im|)):=by
  have h1:=fH hw n
  have b4:0< |w.im| :=by linarith
  have b2:0< ((n:ℝ)+1)^2+w.im^2:=by positivity
  have b1:1/ ((n:ℝ)+ |w.im|)-1/ ((n:ℝ)+1+ |w.im|)
      =1/ (((n:ℝ)+ |w.im|)* ((n:ℝ)+1+ |w.im|)):=by
    field_simp;ring
  rw [b1]
  have b3:w.im^2= |w.im| ^2:=(sq_abs _).symm
  calc 1/ ‖(n:ℂ)+1+w‖ ^2≤1/ (((n:ℝ)+1)^2+w.im^2):=
        div_le_div_of_nonneg_left zero_le_one b2 h1
    _≤2* (1/ (((n:ℝ)+ |w.im|)* ((n:ℝ)+1+ |w.im|))):=by
        rw [b3,←div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((n:ℝ)+1- |w.im|)]
set_option maxHeartbeats 1600000 in
theorem fi (hw:0<w.re) (ht:1/2≤ |w.im|) (N:ℕ):
    ∑n∈Finset.range N,1/ ‖(n:ℂ)+1+w‖ ^2≤2/ |w.im| :=by
  have b1:0< |w.im| :=by linarith
  calc ∑n∈Finset.range N,1/ ‖(n:ℂ)+1+w‖ ^2
      ≤∑n∈Finset.range N,2* (1/ ((n:ℝ)+ |w.im|)-1/ ((n:ℝ)+1+ |w.im|)):=
        Finset.sum_le_sum fun n _=>eG hw ht n
    _=2* (1/ |w.im| -1/ ((N:ℝ)+ |w.im|)):=by
        rw [←Finset.mul_sum,Finset.sum_congr rfl (fun (i:ℕ) _=>by
          rw [show ((i:ℝ)+1+ |w.im|)=(((i+1:ℕ):ℝ)+ |w.im|) by push_cast;ring]),
          Finset.sum_range_sub' (fun n:ℕ=>1/ ((n:ℝ)+ |w.im|)) N]
        push_cast
        ring
    _≤2/ |w.im| :=by
        have :0≤1/ ((N:ℝ)+ |w.im|):=by positivity
        rw [div_eq_mul_one_div 2]
        linarith
set_option maxHeartbeats 1600000 in
theorem aZ (hw:0<w.re):
    Summable (fun n:ℕ=>1/ ‖(n:ℂ)+1+w‖ ^2):=by
  have hs:Summable (fun n:ℕ=>1/ ((n:ℝ)+1)^2):=by
    have :=(Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact_mod_cast (summable_nat_add_iff 1).mpr this
  refine Summable.of_nonneg_of_le (fun n=>by positivity) (fun n=> ?_) hs
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ (by positivity) (dh hw n) 2)
set_option maxHeartbeats 1600000 in
theorem i6 (hw:0<w.re) (ht:1/2≤ |w.im|):Summable (aj w):=by
  refine Summable.of_norm_bounded ((aZ hw).mul_left (1/ |w.im|)) fun n=> ?_
  refine le_trans (cb hw ht n) (le_of_eq ?_)
  field_simp
set_option maxHeartbeats 1600000 in
theorem i5 (hw:0<w.re) (ht:1/2≤ |w.im|):
    Summable (fun n:ℕ=>eps w ((n:ℝ)+1)):=by
  refine Summable.of_norm_bounded ((aZ hw).mul_left (1/ (3* |w.im|)))
    fun n=> ?_
  refine le_trans (bP hw ht n) (le_of_eq ?_)
  field_simp
set_option maxHeartbeats 1600000 in
theorem cX (hw:0<w.re) (ht:1/2≤ |w.im|):Summable (fun n=> ‖aj w n‖):=by
  refine Summable.of_nonneg_of_le (fun n=>norm_nonneg _) (fun n=> ?_)
    ((aZ hw).mul_left (1/ |w.im|))
  refine le_trans (cb hw ht n) (le_of_eq ?_)
  field_simp
set_option maxHeartbeats 1600000 in
theorem cW (hw:0<w.re) (ht:1/2≤ |w.im|):
    Summable (fun n:ℕ=> ‖eps w ((n:ℝ)+1)‖):=by
  refine Summable.of_nonneg_of_le (fun n=>norm_nonneg _) (fun n=> ?_)
    ((aZ hw).mul_left (1/ (3* |w.im|)))
  refine le_trans (bP hw ht n) (le_of_eq ?_)
  field_simp
set_option maxHeartbeats 1600000 in
theorem cM (hw:0<w.re) (ht:1/2≤ |w.im|):
    ∑' n:ℕ,1/ ‖(n:ℂ)+1+w‖ ^2≤2/ |w.im| :=
  Real.tsum_le_of_sum_range_le (fun n=>by positivity) (fi hw ht)
set_option maxHeartbeats 1600000 in
theorem fJ (hw:0<w.re) (ht:1/2≤ |w.im|):
    ‖∑' n,aj w n‖ ≤2/w.im^2:=by
  have b1:0< |w.im| :=by linarith
  have hS:=cM hw ht
  calc ‖∑' n,aj w n‖ ≤∑' n, ‖aj w n‖ :=norm_tsum_le_tsum_norm (cX hw ht)
    _≤∑' n:ℕ,(1/ |w.im|)* (1/ ‖(n:ℂ)+1+w‖ ^2):=by
        refine Summable.tsum_le_tsum (fun n=> ?_) (cX hw ht)
          ((aZ hw).mul_left _)
        refine le_trans (cb hw ht n) (le_of_eq ?_)
        field_simp
    _=(1/ |w.im|)*∑' n:ℕ,1/ ‖(n:ℂ)+1+w‖ ^2:=tsum_mul_left
    _≤ (1/ |w.im|)* (2/ |w.im|):=by gcongr
    _=2/w.im^2:=by rw [←sq_abs];field_simp
set_option maxHeartbeats 1600000 in
theorem fI (hw:0<w.re) (ht:1/2≤ |w.im|):
    ‖∑' n:ℕ,eps w ((n:ℝ)+1)‖ ≤ (2/3)/w.im^2:=by
  have b1:0< |w.im| :=by linarith
  have hS:=cM hw ht
  calc ‖∑' n:ℕ,eps w ((n:ℝ)+1)‖ ≤∑' n:ℕ, ‖eps w ((n:ℝ)+1)‖ :=
        norm_tsum_le_tsum_norm (cW hw ht)
    _≤∑' n:ℕ,(1/ (3* |w.im|))* (1/ ‖(n:ℂ)+1+w‖ ^2):=by
        refine Summable.tsum_le_tsum (fun n=> ?_) (cW hw ht)
          ((aZ hw).mul_left _)
        refine le_trans (bP hw ht n) (le_of_eq ?_)
        field_simp
    _=(1/ (3* |w.im|))*∑' n:ℕ,1/ ‖(n:ℂ)+1+w‖ ^2:=tsum_mul_left
    _≤ (1/ (3* |w.im|))* (2/ |w.im|):=by gcongr
    _=(2/3)/w.im^2:=by rw [←sq_abs];field_simp
set_option maxHeartbeats 1600000 in
theorem eB (hw:0<w.re):
    Tendsto (fun N:ℕ=> (∑n∈Finset.range N,1/ ((n:ℂ)+1))
      -Complex.log ((N:ℂ)+1+w)) atTop (𝓝 (Real.eulerMascheroniConstant:ℂ)):=by
  have b2:∀N:ℕ,(∑n∈Finset.range N,1/ ((n:ℂ)+1))
      -Complex.log ((N:ℂ)+1+w)
      =(((harmonic N:ℚ):ℝ)-Real.log ((N:ℝ)+1):ℝ)
        -Complex.log (1+w/ ((N:ℂ)+1)):=by
    intro N
    have hN: (0:ℝ)< (N:ℝ)+1:=by positivity
    have c0: (N:ℂ)+1≠0:=Nat.cast_add_one_ne_zero N
    have b1:1+w/ ((N:ℂ)+1)=((N:ℂ)+1+w)/ ((N:ℂ)+1):=by
      field_simp
    have hq:1+w/ ((N:ℂ)+1)≠0:=by
      rw [b1];exact div_ne_zero (bs hw N) c0
    have b4:Complex.log ((N:ℂ)+1+w)
        =Real.log ((N:ℝ)+1)+Complex.log (1+w/ ((N:ℂ)+1)):=by
      rw [←Complex.log_ofReal_mul hN hq,b1]
      congr 1
      push_cast
      field_simp
    rw [b4,aE.c1.cY]
    push_cast
    ring
  simp_rw [b2]
  have h1:Tendsto (fun N:ℕ=> ((((harmonic N:ℚ):ℝ)-Real.log ((N:ℝ)+1):ℝ):ℂ))
      atTop (𝓝 (Real.eulerMascheroniConstant:ℂ)):=
    (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log_add_one
  have h2:Tendsto (fun N:ℕ=>Complex.log (1+w/ ((N:ℂ)+1))) atTop (𝓝 0):=by
    have hq:Tendsto (fun N:ℕ=>w/ ((N:ℂ)+1)) atTop (𝓝 0):=by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun N:ℕ=> ‖w/ ((N:ℂ)+1)‖)=fun N:ℕ=> ‖w‖ * (1/ ((N:ℝ)+1)):=by
        funext N
        rw [norm_div,show ((N:ℂ)+1)=(((N:ℝ)+1:ℝ):ℂ) by push_cast;ring,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
        ring
      rw [this]
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖w‖
    have b3:ContinuousAt Complex.log 1:=continuousAt_clog (by simp)
    have :=b3.tendsto.comp (by simpa using hq.const_add 1)
    simpa [Function.comp_def] using this
  simpa using h1.sub h2
set_option maxHeartbeats 1600000 in
theorem fv (hw:0<w.re):
    Tendsto (fun N:ℕ=> ((N:ℂ)+1+w)⁻¹) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun N=>norm_nonneg _) (fun N=> ?_)
  rw [norm_inv]
  have h:=dh hw N
  have b1: (0:ℝ)< (N:ℝ)+1:=by positivity
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le b1 h
set_option maxHeartbeats 1600000 in
theorem iv (hw:0<w.re) (ht:1/2≤ |w.im|):
    Complex.digamma w=Complex.log (1+w)-1/w- (1/2:ℂ)* (1+w)⁻¹
      - (1/2:ℂ)* (∑' n,aj w n)+∑' n:ℕ,eps w ((n:ℝ)+1):=by
  have b1:w∈Complex.integerComplement:=by
    rintro ⟨k,hk⟩
    have :=congrArg Complex.im hk
    simp at this
    rw [←this] at ht;simp at ht;linarith
  have hL:=(aE.c1.eR b1).tendsto_sum_nat
  have hR:Tendsto (fun N:ℕ=>∑n∈Finset.range N,(1/ ((n:ℂ)+1)-1/ (w+n+1)))
      atTop (𝓝 ((Real.eulerMascheroniConstant:ℂ)+Complex.log (1+w)
        - (1/2:ℂ)* ((1+w)⁻¹-0+∑' n,aj w n)+∑' n:ℕ,eps w ((n:ℝ)+1))):=by
    have e:∀N:ℕ,∑n∈Finset.range N,(1/ ((n:ℂ)+1)-1/ (w+n+1))
        =((∑n∈Finset.range N,1/ ((n:ℂ)+1))-Complex.log ((N:ℂ)+1+w))
          +Complex.log (1+w)
          - (1/2:ℂ)* ((1+w)⁻¹- ((N:ℂ)+1+w)⁻¹+∑n∈Finset.range N,aj w n)
          +∑n∈Finset.range N,eps w ((n:ℝ)+1):=by
      intro N
      rw [gv hw N]
      push_cast
      ring
    simp_rw [e]
    refine (((eB hw).add tendsto_const_nhds).sub
      (((tendsto_const_nhds.sub (fv hw)).add
        (i6 hw ht).hasSum.tendsto_sum_nat).const_mul _)).add
      (i5 hw ht).hasSum.tendsto_sum_nat
  have :=tendsto_nhds_unique hL hR
  rw [sub_zero] at this
  linear_combination this
set_option maxHeartbeats 1600000 in
theorem f3 (hw:0<w.re):
    Complex.log (1+w)-Complex.log w=w⁻¹- (1/2:ℂ)/w^2+eps w 0:=by
  have h1:=cI hw (m:=0) le_rfl
  have h2:=cr hw (m:=0) le_rfl
  rw [h2] at h1
  simpa [add_comm] using h1
set_option maxHeartbeats 1600000 in
theorem fG (hw:0<w.re) (ht:1/2≤ |w.im|): ‖eps w 0‖ ≤ (1/3)/ |w.im| ^3:=by
  have h:=ds hw ht (m:=0) le_rfl
  have b1:0< |w.im| :=by linarith
  have b2: |w.im| ≤ ‖w‖ :=Complex.abs_im_le_norm w
  simp only [Complex.ofReal_zero,zero_add] at h
  calc ‖eps w 0‖ ≤1/ (3* ‖w‖ ^2* |w.im|):=h
    _≤1/ (3* |w.im| ^2* |w.im|):=by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        gcongr
    _=(1/3)/ |w.im| ^3:=by field_simp
set_option maxHeartbeats 1600000 in
theorem fB (hw:0<w.re) (ht:1/2≤ |w.im|):
    ‖Complex.digamma w-Complex.log w+ (1/2:ℂ)/w‖ ≤3/w.im^2:=by
  have h6:w≠0:=fun h=>by rw [h] at hw;simp at hw
  have h4:1+w≠0:=fun h=>by
    have :=congrArg Complex.re h;simp at this;linarith
  have h5:0< |w.im| :=by linarith
  have hh: |w.im| ≤ ‖w‖ :=Complex.abs_im_le_norm w
  have h0: |w.im| ≤ ‖1+w‖ :=by have :=Complex.abs_im_le_norm (1+w);simpa using this
  have gn:=iv hw ht
  have e3:=f3 hw
  have key:Complex.digamma w-Complex.log w+ (1/2:ℂ)/w
      =-(1/2:ℂ)/ (w^2* (1+w))+eps w 0
        - (1/2:ℂ)* (∑' n,aj w n)+∑' n:ℕ,eps w ((n:ℝ)+1):=by
    rw [gn,show Complex.log (1+w)=Complex.log w+ (w⁻¹- (1/2:ℂ)/w^2+eps w 0) by
      rw [←e3];ring]
    field_simp
    ring
  rw [key]
  have c0: |w.im| ^2=w.im^2:=sq_abs _
  have b1:‖-(1/2:ℂ)/ (w^2* (1+w))‖ ≤ (1/2)/w.im^2:=by
    rw [norm_div,norm_neg,norm_mul,norm_pow]
    have : ‖(1/2:ℂ)‖ =1/2:=by norm_num
    rw [this,←c0]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h1:1≤ ‖1+w‖ :=le_trans (by simp;linarith) (Complex.re_le_norm (1+w))
    calc |w.im| ^2= |w.im| ^2*1:=(mul_one _).symm
      _≤ ‖w‖ ^2* ‖1+w‖ :=by gcongr
  have b2: ‖eps w 0‖ ≤ (2/3)/w.im^2:=by
    refine le_trans (fG hw ht) ?_
    rw [←c0,div_le_div_iff₀ (by positivity) (by positivity)]
    have h3: |w.im| ^3= |w.im| ^2* |w.im| :=by ring
    rw [h3]
    have :0< |w.im| ^2:=by positivity
    nlinarith
  have b3: ‖(1/2:ℂ)*∑' n,aj w n‖ ≤1/w.im^2:=by
    rw [norm_mul,show ‖(1/2:ℂ)‖ =1/2 by norm_num]
    have h:=mul_le_mul_of_nonneg_left (fJ hw ht) (by norm_num : (0:ℝ)≤1/2)
    calc 1/2*‖∑' n,aj w n‖ ≤1/2* (2/w.im^2):=h
      _=1/w.im^2:=by ring
  have b4:=fI hw ht
  calc ‖-(1/2:ℂ)/ (w^2* (1+w))+eps w 0- (1/2:ℂ)*∑' n,aj w n
        +∑' n:ℕ,eps w ((n:ℝ)+1)‖
      ≤‖-(1/2:ℂ)/ (w^2* (1+w))‖ + ‖eps w 0‖ + ‖(1/2:ℂ)*∑' n,aj w n‖
        +‖∑' n:ℕ,eps w ((n:ℝ)+1)‖ :=by
        have s1:=norm_add_le (-(1/2:ℂ)/ (w^2* (1+w))+eps w 0- (1/2:ℂ)*∑' n,aj w n)
          (∑' n:ℕ,eps w ((n:ℝ)+1))
        have s2:=norm_sub_le (-(1/2:ℂ)/ (w^2* (1+w))+eps w 0) ((1/2:ℂ)*∑' n,aj w n)
        have s3:=norm_add_le (-(1/2:ℂ)/ (w^2* (1+w))) (eps w 0)
        linarith
    _≤ (1/2)/w.im^2+ (2/3)/w.im^2+1/w.im^2+ (2/3)/w.im^2:=by
        gcongr
    _≤3/w.im^2:=by
        have es:0<w.im^2:=by rw [←c0];positivity
        rw [show (1/2)/w.im^2+ (2/3)/w.im^2+1/w.im^2+ (2/3)/w.im^2
          =(17/6)/w.im^2 by ring]
        apply div_le_div_of_nonneg_right _ es.le
        norm_num
end Seq
end dn
end aE
end
end
noncomputable def a5 (z:ℂ):ℂ:=Complex.Gammaℝ (1-z)/Complex.Gammaℝ z
namespace B5
open Complex Set
noncomputable def aX (z:ℂ):ℂ:=
  Complex.log (Real.pi:ℂ)-digamma ((1-z)/2)/2-digamma (z/2)/2
lemma bS {p:ℂ} (h:p.im≠0):∀m:ℕ,p≠-(m:ℂ):=
  fun m hm=>h (by rw [hm];simp)
lemma gf {p:ℂ} (hp:∀m:ℕ,p≠-(m:ℂ)):
    deriv Gamma p=digamma p*Gamma p:=by
  rw [digamma_def,logDeriv_apply,div_mul_cancel₀ _ (Gamma_ne_zero hp)]
lemma eW {z:ℂ} (hz:z.im≠0):Gammaℝ z≠0:=by
  intro h
  obtain ⟨n,hn⟩:=Gammaℝ_eq_zero_iff.mp h
  apply hz
  rw [hn]
  simp
set_option maxHeartbeats 1600000 in
lemma cR {z:ℂ} (hz:∀m:ℕ,z/2≠-(m:ℂ)):
    HasDerivAt Gammaℝ
      (Gammaℝ z* (-(Complex.log (Real.pi:ℂ))/2+digamma (z/2)/2)) z:=by
  have hπ: (Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have h1:HasDerivAt (fun s:ℂ=> (Real.pi:ℂ)^ (-s/2))
      ((Real.pi:ℂ)^ (-z/2)*Complex.log (Real.pi:ℂ)* (-1/2)) z:=by
    have b1:HasDerivAt (fun s:ℂ=>-s/2) (-1/2) z:=(hasDerivAt_neg' z).div_const 2
    exact b1.const_cpow (c:=(Real.pi:ℂ)) (Or.inl hπ)
  have h2:HasDerivAt (fun s:ℂ=>Gamma (s/2)) (deriv Gamma (z/2)* (1/2)) z:=
    (differentiableAt_Gamma _ hz).hasDerivAt.comp z ((hasDerivAt_id' z).div_const (2:ℂ))
  have h3:HasDerivAt (fun s:ℂ=> (Real.pi:ℂ)^ (-s/2)*Gamma (s/2))
      (Gammaℝ z* (-(Complex.log (Real.pi:ℂ))/2+digamma (z/2)/2)) z:=by
    refine (h1.mul h2).congr_deriv ?_
    rw [gf hz,Gammaℝ_def]
    ring
  exact h3
set_option maxHeartbeats 1600000 in
lemma gj {z:ℂ} (hz:z.im≠0):HasDerivAt a5 (a5 z*aX z) z:=by
  have hA:∀m:ℕ,(1-z)/2≠-(m:ℂ):=bS (by simp [hz])
  have hB:∀m:ℕ,z/2≠-(m:ℂ):=bS (by simp [hz])
  have b1:=(cR hA).comp z ((hasDerivAt_id' z).const_sub 1)
  have b2:=cR hB
  have b3:Gammaℝ z≠0:=eW hz
  have h:=b1.div b2 b3
  refine h.congr_deriv ?_
  simp only [Function.comp_apply,a5,aX]
  field_simp
  ring
set_option maxHeartbeats 1600000 in
lemma c2 (t:ℝ): ‖a5 (1/2+I*t)‖ =1:=by
  have hs:1- (1/2+I* (t:ℂ))=(starRingEnd ℂ) (1/2+I*t):=by
    apply Complex.ext <;>norm_num
  have b1:0< (1/2+I* (t:ℂ)).re:=by norm_num
  have b2:=Gammaℝ_ne_zero_of_re_pos b1
  have key:∀x:ℂ, ‖Gammaℝ ((starRingEnd ℂ) x)‖ = ‖Gammaℝ x‖ :=by
    intro x
    rw [Gammaℝ_def,Gammaℝ_def,norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have e2: (starRingEnd ℂ) x/2=(starRingEnd ℂ) (x/2):=by rw [map_div₀,map_ofNat]
    have e3: (-(starRingEnd ℂ) x/2).re=(-x/2).re:=by simp
    rw [e3,e2,Gamma_conj,Complex.norm_conj]
  unfold a5
  rw [hs,norm_div,key,div_self (norm_ne_zero_iff.mpr b2)]
set_option maxHeartbeats 1600000 in
lemma cK {a b:ℂ} (b3:a.im=b.im) {c:ℝ} (hc:0<c)
    (b1:c≤ |a.im|): ‖Complex.log a-Complex.log b‖ ≤ |a.re-b.re| /c:=by
  have b2:∀r:ℝ,(b+ (r:ℂ)* (a-b)).im=a.im:=by
    intro r;simp [b3]
  have b4:∀r:ℝ,b+ (r:ℂ)* (a-b)∈slitPlane:=by
    intro r
    refine mem_slitPlane_iff.mpr (Or.inr ?_)
    rw [b2]
    intro h
    rw [h] at b1
    simp at b1
    linarith
  have hd:∀r:ℝ,HasDerivAt (fun r:ℝ=>Complex.log (b+ (r:ℂ)* (a-b)))
      ((b+ (r:ℂ)* (a-b))⁻¹* (a-b)) r:=by
    intro r
    have h0:HasDerivAt (fun u:ℝ=> (u:ℂ)) 1 r:=by
      simpa using (hasDerivAt_id r).ofReal_comp
    have hg:HasDerivAt (fun r:ℝ=>b+ (r:ℂ)* (a-b)) (a-b) r:=by
      simpa using (h0.mul_const (a-b)).const_add b
    exact (Complex.hasDerivAt_log (b4 r)).comp r hg
  have hab: ‖a-b‖ = |a.re-b.re| :=by
    have :a-b=((a.re-b.re:ℝ):ℂ):=by apply Complex.ext <;>simp [b3]
    rw [this,Complex.norm_real,Real.norm_eq_abs]
  have hbound:∀r:ℝ, ‖(b+ (r:ℂ)* (a-b))⁻¹* (a-b)‖ ≤ |a.re-b.re| /c:=by
    intro r
    rw [norm_mul,norm_inv,hab,inv_mul_eq_div]
    have h1:c≤ ‖b+ (r:ℂ)* (a-b)‖ :=
      le_trans b1 (by rw [←b2 r];exact abs_im_le_norm _)
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc h1
  have :=norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=fun r:ℝ=>Complex.log (b+ (r:ℂ)* (a-b))) (a:=0) (b:=1)
    (fun x _=> (hd x).hasDerivWithinAt) (fun x _=>hbound x) 1 (by simp)
  have e1:b+ ((1:ℝ):ℂ)* (a-b)=a:=by push_cast;ring
  have e0:b+ ((0:ℝ):ℂ)* (a-b)=b:=by push_cast;ring
  simp only [e1,e0,sub_zero,mul_one] at this
  exact this
set_option maxHeartbeats 1600000 in
lemma dO {p:ℂ} (h0:-3/4≤p.re) (b4:1/2≤ |p.im|):
    ‖digamma p-Complex.log (p+1)‖ ≤8/ |p.im| :=by
  have hY:0< |p.im| :=by linarith
  have hp:∀m:ℕ,p≠-(m:ℂ):=
    bS (by intro h;rw [h] at b4;simp at b4;linarith)
  have hrec:=digamma_apply_add_one p hp
  have hst:=aE.dn.fB (w:=p+1) (by simp;linarith)
    (by simpa using b4)
  have c0: (p+1).im=p.im:=by simp
  rw [c0] at hst
  have es: |p.im| ≤ ‖p‖ :=abs_im_le_norm p
  have e3: |p.im| ≤ ‖p+1‖ :=by have :=abs_im_le_norm (p+1);rwa [c0] at this
  have e:digamma p-Complex.log (p+1)
      =(digamma (p+1)-Complex.log (p+1)+ (1/2:ℂ)/ (p+1))
        - (1/2:ℂ)/ (p+1)-p⁻¹:=by rw [hrec];ring
  rw [e]
  have b1: ‖(1/2:ℂ)/ (p+1)‖ ≤ (1/2)/ |p.im| :=by
    rw [norm_div]
    have : ‖(1/2:ℂ)‖ =1/2:=by norm_num
    rw [this]
    exact div_le_div_of_nonneg_left (by norm_num) hY e3
  have b2: ‖p⁻¹‖ ≤ |p.im|⁻¹:=by rw [norm_inv];exact inv_anti₀ hY es
  have gn:0<p.im^2:=by rw [←sq_abs];exact pow_pos hY 2
  have b3:3/p.im^2≤6/ |p.im| :=by
    rw [div_le_div_iff₀ gn hY]
    nlinarith [sq_abs p.im]
  calc ‖digamma (p+1)-Complex.log (p+1)+ (1/2:ℂ)/ (p+1)
        - (1/2:ℂ)/ (p+1)-p⁻¹‖
      ≤ ‖digamma (p+1)-Complex.log (p+1)+ (1/2:ℂ)/ (p+1)‖
        + ‖(1/2:ℂ)/ (p+1)‖ + ‖p⁻¹‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _≤6/ |p.im| + (1/2)/ |p.im| + |p.im|⁻¹:=add_le_add (add_le_add (hst.trans b3) b1) b2
    _=(15/2)* |p.im|⁻¹:=by ring
    _≤8* |p.im|⁻¹:=mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr hY.le)
    _=8/ |p.im| :=by ring
set_option maxHeartbeats 1600000 in
lemma iO {t:ℝ} (ht:2≤t) {z:ℂ} (hl:-3/2≤z.re) (hn:z.re≤5/2)
    (hy:t/2≤z.im):
    ‖aX z+ (Real.log (t/ (2*Real.pi)):ℂ)- (Real.log (t/z.im):ℂ)‖ ≤44/t:=by
  have b3:0<t:=by linarith
  obtain ⟨Y,b2⟩:∃Y:ℝ,Y=z.im/2:=⟨_,rfl⟩
  have h6:t/4≤Y:=by rw [b2];linarith
  have b1:0<Y:=by linarith
  have e3:1/2≤Y:=by linarith
  have h3:-3/4≤ (z/2).re:=by simp;linarith
  have b4: (z/2).im=Y:=by simp [b2]
  have h4:-3/4≤ ((1-z)/2).re:=by simp;linarith
  have c0: ((1-z)/2).im=-Y:=by simp [b2];ring
  have hp:=dO h3 (by rw [b4,abs_of_pos b1];exact e3)
  have hq:=dO h4 (by rw [c0,abs_neg,abs_of_pos b1];exact e3)
  rw [b4,abs_of_pos b1] at hp
  rw [c0,abs_neg,abs_of_pos b1] at hq
  have lp:=cK (a:=z/2+1) (b:=(Y:ℂ)*I) (by simp [b2]) b1
    (by rw [show (z/2+1).im=Y by simp [b2],abs_of_pos b1])
  have hu: ‖Complex.log (z/2+1)-Complex.log ((Y:ℂ)*I)‖ ≤ (9/4)/Y:=
    lp.trans (div_le_div_of_nonneg_right (by rw [abs_le];constructor <;>simp <;>linarith)
      b1.le)
  have lq:=cK (a:=(1-z)/2+1) (b:=(Y:ℂ)* (-I))
    (by simp [b2];ring) b1
    (by rw [show ((1-z)/2+1).im=-Y by simp [b2];ring,abs_neg,abs_of_pos b1])
  have hv: ‖Complex.log ((1-z)/2+1)-Complex.log ((Y:ℂ)* (-I))‖ ≤ (9/4)/Y:=
    lq.trans (div_le_div_of_nonneg_right (by rw [abs_le];constructor <;>simp <;>linarith)
      b1.le)
  have gn:Complex.log ((Y:ℂ)*I)+Complex.log ((Y:ℂ)* (-I))
      =2* ((Real.log Y:ℝ):ℂ):=by
    apply Complex.ext
    · simp [Complex.log_re,abs_of_pos b1,two_mul]
    · rw [Complex.add_im,Complex.log_im,Complex.log_im,Complex.arg_real_mul _ b1,
        Complex.arg_real_mul _ b1,Complex.arg_I,Complex.arg_neg_I]
      simp
  have h5:z.im=2*Y:=by rw [b2];ring
  have h0:Real.log Real.pi+Real.log (t/ (2*Real.pi))-Real.log Y
      -Real.log (t/z.im)=0:=by
    rw [h5,Real.log_div (x:=t) (y:=2*Real.pi) b3.ne' (by positivity),
      Real.log_div (x:=t) (y:=2*Y) b3.ne' (by positivity),
      Real.log_mul (x:=2) (y:=Real.pi) (by norm_num) Real.pi_ne_zero,
      Real.log_mul (x:=2) (y:=Y) (by norm_num) b1.ne']
    ring
  have es:Complex.log (Real.pi:ℂ)=((Real.log Real.pi:ℝ):ℂ):=
    (Complex.ofReal_log Real.pi_pos.le).symm
  have hr: ((Real.log Real.pi+Real.log (t/ (2*Real.pi))-Real.log Y
      -Real.log (t/z.im):ℝ):ℂ)=0:=by rw [h0];simp
  push_cast at hr
  have key:aX z+ (Real.log (t/ (2*Real.pi)):ℂ)- (Real.log (t/z.im):ℂ)
      =(-(1/2:ℂ))* (digamma ((1-z)/2)-Complex.log ((1-z)/2+1))
        + (-(1/2:ℂ))* (Complex.log ((1-z)/2+1)-Complex.log ((Y:ℂ)* (-I)))
        + (-(1/2:ℂ))* (digamma (z/2)-Complex.log (z/2+1))
        + (-(1/2:ℂ))* (Complex.log (z/2+1)-Complex.log ((Y:ℂ)*I)):=by
    unfold aX
    rw [es]
    linear_combination hr- (1/2:ℂ)*gn
  rw [key]
  have hh:‖-(1/2:ℂ)‖ =1/2:=by norm_num
  calc _≤ ‖(-(1/2:ℂ))* (digamma ((1-z)/2)-Complex.log ((1-z)/2+1))‖
        + ‖(-(1/2:ℂ))* (Complex.log ((1-z)/2+1)-Complex.log ((Y:ℂ)* (-I)))‖
        + ‖(-(1/2:ℂ))* (digamma (z/2)-Complex.log (z/2+1))‖
        + ‖(-(1/2:ℂ))* (Complex.log (z/2+1)-Complex.log ((Y:ℂ)*I))‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _=1/2* ‖digamma ((1-z)/2)-Complex.log ((1-z)/2+1)‖
        +1/2* ‖Complex.log ((1-z)/2+1)-Complex.log ((Y:ℂ)* (-I))‖
        +1/2* ‖digamma (z/2)-Complex.log (z/2+1)‖
        +1/2* ‖Complex.log (z/2+1)-Complex.log ((Y:ℂ)*I)‖ :=by
        rw [norm_mul,norm_mul,norm_mul,norm_mul,hh]
    _≤1/2* (8/Y)+1/2* ((9/4)/Y)+1/2* (8/Y)+1/2* ((9/4)/Y):=by
        gcongr
    _=(41/4)/Y:=by ring
    _≤44/t:=by
        rw [div_le_div_iff₀ b1 b3]
        nlinarith
set_option maxHeartbeats 1600000 in
lemma gd {t y:ℝ} (ht:0<t) (hy:t/2≤y):
    |Real.log (t/y)| ≤2* |t-y| /t:=by
  have b1:0<y:=by linarith
  rw [abs_le]
  constructor
  · have h1:Real.log (y/t)≤y/t-1:=Real.log_le_sub_one_of_pos (div_pos b1 ht)
    have h2:Real.log (t/y)=-Real.log (y/t):=by rw [←Real.log_inv,inv_div]
    rw [h2]
    have h3:y/t-1≤2* |t-y| /t:=by
      rw [div_sub_one ht.ne',div_le_div_iff_of_pos_right ht]
      linarith [neg_le_abs (t-y),abs_nonneg (t-y)]
    linarith
  · have h1:Real.log (t/y)≤t/y-1:=Real.log_le_sub_one_of_pos (div_pos ht b1)
    have h3:t/y-1≤2* |t-y| /t:=by
      rw [div_sub_one b1.ne',div_le_div_iff₀ b1 ht]
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_abs_self (t-y))) ht.le,
        mul_nonneg (abs_nonneg (t-y)) (by linarith : (0:ℝ)≤2*y-t)]
    linarith
noncomputable def au (s w:ℂ) (L:ℝ) (u:ℝ):ℂ:=
  a5 (s- (u:ℂ)*w)*Complex.exp (-((u:ℂ)*w*L))
noncomputable def aF (s w:ℂ) (L:ℝ) (u:ℝ):ℂ:=
  -w* (aX (s- (u:ℂ)*w)+L)
set_option maxHeartbeats 1600000 in
lemma fU (s w:ℂ) (L u:ℝ) (hz: (s- (u:ℂ)*w).im≠0):
    HasDerivAt (au s w L) (au s w L u*aF s w L u) u:=by
  have h0:HasDerivAt (fun u:ℝ=> (u:ℂ)) 1 u:=by
    simpa using (hasDerivAt_id u).ofReal_comp
  have b1:HasDerivAt (fun u:ℝ=>s- (u:ℂ)*w) (-w) u:=by
    simpa using (h0.mul_const w).const_sub s
  have hc:=(gj hz).comp u b1
  have he:HasDerivAt (fun u:ℝ=>Complex.exp (-((u:ℂ)*w*L)))
      (Complex.exp (-((u:ℂ)*w*L))* (-(w*L))) u:=by
    have h1:=(h0.mul_const (-(w* (L:ℂ)))).cexp
    have hf: (fun u:ℝ=>Complex.exp (-((u:ℂ)*w*L)))
        =fun y:ℝ=>Complex.exp ((y:ℂ)*-(w* (L:ℂ))):=by
      funext y;congr 1;ring
    rw [hf]
    refine h1.congr_deriv ?_
    rw [show (u:ℂ)*-(w* (L:ℂ))=-((u:ℂ)*w*L) by ring]
    ring
  have h:=hc.mul he
  unfold au aF
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  ring
set_option maxHeartbeats 1600000 in
lemma ib {f a:ℝ→ℂ} {M:ℝ} (e3:0≤M)
    (hd:∀u∈Icc (0:ℝ) 1,HasDerivAt f (f u*a u) u)
    (hM:∀u∈Icc (0:ℝ) 1,(a u).re≤M):
    ∀u∈Icc (0:ℝ) 1, ‖f u‖ ≤ ‖f 0‖ *Real.exp M:=by
  intro u hu
  let G:ℝ→ℝ:=fun x=> ((f x).re* (f x).re+ (f x).im* (f x).im)*Real.exp (-(2*M*x))
  have hG:∀x∈Icc (0:ℝ) 1,HasDerivAt G ((2* (a x).re-2*M)
      * ((f x).re* (f x).re+ (f x).im* (f x).im)*Real.exp (-(2*M*x))) x:=by
    intro x hx
    have b2:HasDerivAt (fun y=> (f y).re) ((f x*a x).re) x:=by
      have :=Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd x hx)
      exact this
    have b1:HasDerivAt (fun y=> (f y).im) ((f x*a x).im) x:=by
      have :=Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hd x hx)
      exact this
    have b4:HasDerivAt (fun y:ℝ=>Real.exp (-(2*M*y)))
        (Real.exp (-(2*M*x))* (-(2*M*1))) x:=
      ((hasDerivAt_id' x).const_mul (2*M)).neg.exp
    have h:=((b2.mul b2).add (b1.mul b1)).mul b4
    refine h.congr_deriv ?_
    simp only [Complex.mul_re,Complex.mul_im,Pi.add_apply,Pi.mul_apply]
    ring
  have b3:AntitoneOn G (Icc 0 1):=by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun x hx=> (hG x hx).continuousAt.continuousWithinAt)
      (fun x hx=> (hG x (interior_subset hx)).hasDerivWithinAt) (fun x hx=> ?_)
    have h1:=hM x (interior_subset hx)
    have hN:0≤ (f x).re* (f x).re+ (f x).im* (f x).im:=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hN)
      (Real.exp_pos _).le
  have c0:=b3 ⟨le_refl (0:ℝ),zero_le_one⟩ hu hu.1
  have h1: ‖f u‖ ^2*Real.exp (-(2*M*u))≤ ‖f 0‖ ^2:=by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simpa [G] using c0
  have e1:Real.exp (-(2*M*u))*Real.exp (2*M*u)=1:=by
    rw [←Real.exp_add];simp
  have e2:Real.exp (2*M*u)≤Real.exp M^2:=by
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [hu.1,hu.2]
  have h2: ‖f u‖ ^2≤ (‖f 0‖ *Real.exp M)^2:=by
    calc ‖f u‖ ^2= ‖f u‖ ^2*Real.exp (-(2*M*u))*Real.exp (2*M*u):=by
          rw [mul_assoc,e1,mul_one]
      _≤ ‖f 0‖ ^2*Real.exp M^2:=
          mul_le_mul h1 e2 (Real.exp_pos _).le (sq_nonneg _)
      _=(‖f 0‖ *Real.exp M)^2:=by ring
  have hb:0≤ ‖f 0‖ *Real.exp M:=by positivity
  nlinarith [norm_nonneg (f u)]
end B5
open B5 Complex Set in
set_option maxHeartbeats 3200000 in
theorem iH:∃C hF:ℝ,0<C∧∀t:ℝ,hF≤t→∀w:ℂ, |w.re| ≤2→ |w.im| ≤t/2→
    ‖a5 (1/2+Complex.I*t-w)-a5 (1/2+Complex.I*t)* ((t/ (2*Real.pi):ℝ):ℂ)^w‖
      ≤C* (1+ ‖w‖)^2/t* (t/ (2*Real.pi))^w.re:=by
  refine ⟨44*Real.exp 72,2,by positivity, ?_⟩
  intro t ht w hA hQ
  have e3:0<t:=by linarith
  have hT:0<t/ (2*Real.pi):=by positivity
  obtain ⟨s,hs⟩:∃s:ℂ,s=1/2+I*t:=⟨_,rfl⟩
  obtain ⟨L,hL⟩:∃L:ℝ,L=Real.log (t/ (2*Real.pi)):=⟨_,rfl⟩
  rw [←hs]
  have hl:∀u:ℝ,(s- (u:ℂ)*w).re=1/2-u*w.re:=by intro u;simp [hs]
  have hh:∀u:ℝ,(s- (u:ℂ)*w).im=t-u*w.im:=by intro u;simp [hs]
  have es:∀u∈Icc (0:ℝ) 1, |u*w.im| ≤ |w.im| :=by
    intro u hu
    rw [abs_mul,abs_of_nonneg hu.1]
    nlinarith [abs_nonneg w.im,hu.2]
  have gn:∀u∈Icc (0:ℝ) 1, |u*w.re| ≤ |w.re| :=by
    intro u hu
    rw [abs_mul,abs_of_nonneg hu.1]
    nlinarith [abs_nonneg w.re,hu.2]
  have b3:∀u∈Icc (0:ℝ) 1,t/2≤ (s- (u:ℂ)*w).im:=by
    intro u hu
    rw [hh]
    have :=es u hu
    have :=le_abs_self (u*w.im)
    linarith
  have hM:∀u∈Icc (0:ℝ) 1,-3/2≤ (s- (u:ℂ)*w).re:=by
    intro u hu
    rw [hl]
    have :=gn u hu
    have :=le_abs_self (u*w.re)
    linarith
  have hN:∀u∈Icc (0:ℝ) 1,(s- (u:ℂ)*w).re≤5/2:=by
    intro u hu
    rw [hl]
    have :=gn u hu
    have :=neg_abs_le (u*w.re)
    linarith
  have b4:∀u∈Icc (0:ℝ) 1,HasDerivAt (au s w L) (au s w L u*aF s w L u) u:=
    fun u hu=>fU s w L u (by have :=b3 u hu;intro h;rw [h] at this;linarith)
  have hR: ‖w‖ ≤2+t/2:=by
    have :=Complex.norm_le_abs_re_add_abs_im w
    linarith
  have ha:∀u∈Icc (0:ℝ) 1,
      ‖aF s w L u‖ ≤44* (1+ ‖w‖)^2/t∧ (aF s w L u).re≤72:=by
    intro u hu
    have hE:=iO ht (hM u hu) (hN u hu) (b3 u hu)
    rw [←hL] at hE
    have h6:=b3 u hu
    have h5:t- (s- (u:ℂ)*w).im=u*w.im:=by rw [hh];ring
    obtain ⟨y,hy⟩:∃y:ℝ,y=(s- (u:ℂ)*w).im:=⟨_,rfl⟩
    rw [←hy] at hE h6 h5
    obtain ⟨E,c0⟩:∃E:ℂ,
        E=aX (s- (u:ℂ)*w)+ (L:ℂ)- ((Real.log (t/y):ℝ):ℂ):=⟨_,rfl⟩
    rw [←c0] at hE
    have h0:aF s w L u=-w* (((Real.log (t/y):ℝ):ℂ)+E):=by
      rw [c0];unfold aF;ring
    have hS: |t-y| ≤ ‖w‖ :=by
      rw [h5]
      exact (es u hu).trans (abs_im_le_norm w)
    have hC: |Real.log (t/y)| ≤2* ‖w‖ /t:=by
      refine (gd e3 h6).trans ?_
      gcongr
    constructor
    · have h1: ‖((Real.log (t/y):ℝ):ℂ)+E‖ ≤2* ‖w‖ /t+44/t:=by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real,Real.norm_eq_abs]
        linarith
      calc ‖aF s w L u‖ = ‖w‖ * ‖((Real.log (t/y):ℝ):ℂ)+E‖ :=by
            rw [h0,norm_mul,norm_neg]
        _≤ ‖w‖ * (2* ‖w‖ /t+44/t):=mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _=(2* ‖w‖ ^2+44* ‖w‖)* (1/t):=by ring
        _≤ (44* (1+ ‖w‖)^2)* (1/t):=by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith [norm_nonneg w]
        _=44* (1+ ‖w‖)^2/t:=by ring
    · have hK: (aF s w L u).re=-(w.re*Real.log (t/y))- (w*E).re:=by
        rw [h0,show -w* (((Real.log (t/y):ℝ):ℂ)+E)
          =-(w* ((Real.log (t/y):ℝ):ℂ))-w*E by ring,Complex.sub_re,Complex.neg_re,
          Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      have b1:-(w.re*Real.log (t/y))≤2* (2* ‖w‖ /t):=by
        have h:=neg_abs_le (w.re*Real.log (t/y))
        rw [abs_mul] at h
        have :=mul_le_mul hA hC (abs_nonneg _) (by norm_num)
        linarith
      have b2:-(w*E).re≤ ‖w‖ * (44/t):=by
        have h:=neg_abs_le (w*E).re
        have h2:=Complex.abs_re_le_norm (w*E)
        rw [norm_mul] at h2
        have :=mul_le_mul_of_nonneg_left hE (norm_nonneg w)
        linarith
      have h3:2* (2* ‖w‖ /t)+ ‖w‖ * (44/t)=48* ‖w‖ /t:=by ring
      have h4:48* ‖w‖ /t≤72:=by
        rw [div_le_iff₀ e3]
        nlinarith
      rw [hK]
      linarith
  have hH: ‖au s w L 0‖ =1:=by
    have :au s w L 0=a5 s:=by simp [au]
    rw [this,hs]
    exact c2 t
  have hB:∀u∈Icc (0:ℝ) 1, ‖au s w L u‖ ≤Real.exp 72:=by
    intro u hu
    have :=ib (by norm_num) b4 (fun u hu=> (ha u hu).2) u hu
    rwa [hH,one_mul] at this
  have hr:=norm_image_sub_le_of_norm_deriv_le_segment' (f:=au s w L) (a:=0) (b:=1)
    (C:=Real.exp 72* (44* (1+ ‖w‖)^2/t))
    (fun x hx=> (b4 x hx).hasDerivWithinAt)
    (fun x hx=>by
      rw [norm_mul]
      exact mul_le_mul (hB x (Ico_subset_Icc_self hx)) (ha x (Ico_subset_Icc_self hx)).1
        (norm_nonneg _) (Real.exp_pos _).le) 1 (by simp)
  have hJ: (((t/ (2*Real.pi):ℝ):ℂ))^w=Complex.exp (w*L):=by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne'),
      ←Complex.ofReal_log hT.le,←hL,mul_comm]
  have hz:a5 (s-w)-a5 s* (((t/ (2*Real.pi):ℝ):ℂ))^w
      =(au s w L 1-au s w L 0)*Complex.exp (w*L):=by
    have hv:Complex.exp (-(w*L))*Complex.exp (w*L)=1:=by
      rw [←Complex.exp_add];simp
    rw [hJ]
    unfold au
    simp only [Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,sub_zero,neg_zero,
      Complex.exp_zero,mul_one]
    linear_combination (-(a5 (s-w)))*hv
  have hn: ‖Complex.exp (w*L)‖ =(t/ (2*Real.pi))^w.re:=by
    rw [Complex.norm_exp,Real.rpow_def_of_pos hT,←hL,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,mul_comm]
  calc ‖a5 (s-w)-a5 s* (((t/ (2*Real.pi):ℝ):ℂ))^w‖
      = ‖au s w L 1-au s w L 0‖ * (t/ (2*Real.pi))^w.re:=by
        rw [hz,norm_mul,hn]
    _≤ (Real.exp 72* (44* (1+ ‖w‖)^2/t)* (1-0))* (t/ (2*Real.pi))^w.re:=
        mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hT.le _)
    _=44*Real.exp 72* (1+ ‖w‖)^2/t* (t/ (2*Real.pi))^w.re:=by ring
open Real MeasureTheory Complex
namespace aG
theorem dx (c L:ℝ):
    ∫v:ℝ,Complex.exp (((c:ℂ)+v*I)^2- ((c:ℂ)+v*I)*L)=
      (Real.sqrt π:ℂ)*Complex.exp (-(L:ℂ)^2/4):=by
  have key:∀v:ℝ,((c:ℂ)+v*I)^2- ((c:ℂ)+v*I)*L=
      (-1:ℂ)* (v:ℂ)^2+ (I* (2*c-L))*v+ (c^2-c*L):=by
    intro v
    ring_nf
    rw [I_sq]
    ring
  simp_rw [key]
  rw [integral_cexp_quadratic (by norm_num : ((-1:ℂ)).re<0)]
  have h1: ((π:ℂ)/ -(-1:ℂ))^ (1/2:ℂ)=(Real.sqrt π:ℂ):=by
    rw [neg_neg,div_one,Real.sqrt_eq_rpow,Complex.ofReal_cpow (le_of_lt Real.pi_pos)]
    norm_num
  rw [h1]
  congr 1
  congr 1
  ring_nf
  rw [I_sq]
  ring
theorem gm {w:ℂ} (hw:0<w.re):
    ∫u:ℝ in Set.Ioi 0,Complex.exp (-w*u)=1/w:=by
  have h:=integral_exp_mul_complex_Ioi (a:=-w) (by simp;linarith) 0
  have b1:w≠0:=by intro h0;rw [h0] at hw;simp at hw
  rw [h]
  simp
theorem gs (c v L u:ℝ):
    ‖Complex.exp (((c:ℂ)+v*I)^2- ((c:ℂ)+v*I)* ((L+u:ℝ):ℂ))‖ =
      Real.exp (c^2-c*L)*Real.exp (-v^2)*Real.exp (-c*u):=by
  rw [Complex.norm_exp,←Real.exp_add,←Real.exp_add]
  congr 1
  simp [sq,Complex.mul_re,Complex.add_re,Complex.sub_re]
  ring
theorem eA {c:ℝ} (hc:0<c) (L:ℝ):
    Integrable (fun p:ℝ×ℝ=>Complex.exp (((c:ℂ)+p.1*I)^2-
      ((c:ℂ)+p.1*I)* ((L+p.2:ℝ):ℂ))) (volume.prod (volume.restrict (Set.Ioi 0))):=by
  have hf:Integrable (fun v:ℝ=> (Real.exp (c^2-c*L)*Real.exp (-v^2):ℝ)) volume:=by
    have :=(integrable_exp_neg_mul_sq (b:=1) one_pos).const_mul (Real.exp (c^2-c*L))
    simpa using this
  have hg:Integrable (fun u:ℝ=>Real.exp (-c*u)) (volume.restrict (Set.Ioi 0)):=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have b1:=hf.mul_prod hg
  refine b1.mono' ?_ ?_
  · refine (Continuous.aestronglyMeasurable ?_)
    fun_prop
  · refine Filter.Eventually.of_forall (fun p=> ?_)
    rw [gs]
theorem dD {c:ℝ} (hc:0<c) (L:ℝ):
    ∫v:ℝ,Complex.exp (((c:ℂ)+v*I)^2- ((c:ℂ)+v*I)*L)/ ((c:ℂ)+v*I)=
      (Real.sqrt π:ℂ)*∫u:ℝ in Set.Ioi 0,Complex.exp (-((L+u:ℝ):ℂ)^2/4):=by
  have step1:∀v:ℝ,Complex.exp (((c:ℂ)+v*I)^2- ((c:ℂ)+v*I)*L)/
      ((c:ℂ)+v*I)=∫u:ℝ in Set.Ioi 0,
        Complex.exp (((c:ℂ)+v*I)^2- ((c:ℂ)+v*I)* ((L+u:ℝ):ℂ)):=by
    intro v
    have b1:0< ((c:ℂ)+v*I).re:=by simp;exact hc
    rw [div_eq_mul_one_div,←gm b1,←integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u=> ?_))
    simp only
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [step1]
  rw [integral_integral_swap (eA hc L)]
  rw [←integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun u=> ?_))
  simp only
  rw [dx c (L+u)]
theorem fc {w:ℂ} (hw:w.re<0):
    ∫u:ℝ in Set.Ioi 0,Complex.exp (w*u)=-(1/w):=by
  have h:=integral_exp_mul_complex_Ioi (a:=w) hw 0
  rw [h]
  simp [neg_div]
theorem ff (c v L u:ℝ):
    ‖Complex.exp (((c:ℂ)+v*I)^2- ((c:ℂ)+v*I)* ((L-u:ℝ):ℂ))‖ =
      Real.exp (c^2-c*L)*Real.exp (-v^2)*Real.exp (c*u):=by
  rw [Complex.norm_exp,←Real.exp_add,←Real.exp_add]
  congr 1
  simp [sq,Complex.mul_re,Complex.add_re,Complex.sub_re]
  ring
theorem ea {c:ℝ} (hc:c<0) (L:ℝ):
    Integrable (fun p:ℝ×ℝ=>Complex.exp (((c:ℂ)+p.1*I)^2-
      ((c:ℂ)+p.1*I)* ((L-p.2:ℝ):ℂ))) (volume.prod (volume.restrict (Set.Ioi 0))):=by
  have hf:Integrable (fun v:ℝ=> (Real.exp (c^2-c*L)*Real.exp (-v^2):ℝ)) volume:=by
    have :=(integrable_exp_neg_mul_sq (b:=1) one_pos).const_mul (Real.exp (c^2-c*L))
    simpa using this
  have hg:Integrable (fun u:ℝ=>Real.exp (c*u)) (volume.restrict (Set.Ioi 0)):=
    integrableOn_exp_mul_Ioi hc 0
  have b1:=hf.mul_prod hg
  refine b1.mono' ?_ ?_
  · refine (Continuous.aestronglyMeasurable ?_)
    fun_prop
  · refine Filter.Eventually.of_forall (fun p=> ?_)
    rw [ff]
theorem dC {c:ℝ} (hc:c<0) (L:ℝ):
    ∫v:ℝ,Complex.exp (((c:ℂ)+v*I)^2- ((c:ℂ)+v*I)*L)/ ((c:ℂ)+v*I)=
      -((Real.sqrt π:ℂ)*∫u:ℝ in Set.Ioi 0,Complex.exp (-((L-u:ℝ):ℂ)^2/4)):=by
  have step1:∀v:ℝ,Complex.exp (((c:ℂ)+v*I)^2- ((c:ℂ)+v*I)*L)/
      ((c:ℂ)+v*I)=-∫u:ℝ in Set.Ioi 0,
        Complex.exp (((c:ℂ)+v*I)^2- ((c:ℂ)+v*I)* ((L-u:ℝ):ℂ)):=by
    intro v
    have b1: ((c:ℂ)+v*I).re<0:=by simp;exact hc
    rw [div_eq_mul_one_div,show (1/ ((c:ℂ)+v*I))=
      -∫u:ℝ in Set.Ioi 0,Complex.exp (((c:ℂ)+v*I)*u) by
        rw [fc b1,neg_neg]]
    rw [mul_neg,←integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u=> ?_))
    simp only
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [step1]
  rw [integral_neg,integral_integral_swap (ea hc L)]
  rw [←integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall (fun u=> ?_))
  simp only
  rw [dx c (L-u)]
theorem eN (L:ℝ):
    Integrable (fun x:ℝ=>Complex.exp (-((L+x:ℝ):ℂ)^2/4)):=by
  have hf:Integrable (fun x:ℝ=>Complex.exp (-(1/4:ℂ)* (x:ℂ)^2)):=
    integrable_cexp_neg_mul_sq (by norm_num)
  have :=hf.comp_add_left L
  refine this.congr (Filter.Eventually.of_forall (fun x=> ?_))
  push_cast
  ring_nf
theorem ia (L:ℝ):
    (∫u:ℝ in Set.Ioi 0,Complex.exp (-((L+u:ℝ):ℂ)^2/4))+
      (∫u:ℝ in Set.Ioi 0,Complex.exp (-((L-u:ℝ):ℂ)^2/4))=
      2* (Real.sqrt π:ℂ):=by
  set h:ℝ→ℂ:=fun x=>Complex.exp (-((L+x:ℝ):ℂ)^2/4) with hh
  have h2: (∫u:ℝ in Set.Ioi 0,Complex.exp (-((L-u:ℝ):ℂ)^2/4))=
      ∫u:ℝ in Set.Iic 0,h u:=by
    have key:=integral_comp_neg_Ioi (E:=ℂ) 0 h
    rw [neg_zero] at key
    rw [←key]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u=> ?_))
    simp [hh,sub_eq_add_neg]
  have hi:=eN L
  rw [h2,add_comm,intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
  have b1:∫x:ℝ,h x=∫x:ℝ,Complex.exp (-(1/4:ℂ)* (x:ℂ)^2):=by
    rw [show (fun x:ℝ=>h x)=fun x:ℝ=> (fun y:ℝ=>Complex.exp (-(1/4:ℂ)* (y:ℂ)^2)) (L+x) by
      funext x;simp only [hh];congr 1;push_cast;ring]
    exact integral_add_left_eq_self (fun y:ℝ=>Complex.exp (-(1/4:ℂ)* (y:ℂ)^2)) L
  rw [b1,integral_gaussian_complex (by norm_num)]
  rw [show (π:ℂ)/ (1/4)=((4*π:ℝ):ℂ) by push_cast;ring]
  rw [show ((1/2:ℂ))=((1/2:ℝ):ℂ) by push_cast;ring]
  rw [←Complex.ofReal_cpow (by positivity),←Real.sqrt_eq_rpow,Real.sqrt_mul (by norm_num),
    show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num];exact Real.sqrt_sq (by norm_num)]
  push_cast
  ring
theorem ig {c c':ℝ} (hc:0<c) (hc':c'<0) (L:ℝ):
    (∫v:ℝ,Complex.exp (((c:ℂ)+v*I)^2- ((c:ℂ)+v*I)*L)/ ((c:ℂ)+v*I))-
      (∫v:ℝ,Complex.exp (((c':ℂ)+v*I)^2- ((c':ℂ)+v*I)*L)/
        ((c':ℂ)+v*I))=2*π:=by
  rw [dD hc,dC hc',sub_neg_eq_add,←mul_add,ia]
  rw [←mul_assoc,mul_comm (Real.sqrt π:ℂ) 2,mul_assoc,←Complex.ofReal_mul,
    Real.mul_self_sqrt (le_of_lt Real.pi_pos)]
end aG
open Complex Real MeasureTheory Set Filter Topology
namespace B4
lemma gu {x:ℝ} (hx:0≤x) (n:ℕ): (1+x)^n≤2^n* (1+x^n):=by
  rcases le_total x 1 with h | h
  · calc (1+x)^n≤2^n:=pow_le_pow_left₀ (by linarith) (by linarith) n
      _≤2^n* (1+x^n):=by
        have :0≤x^n:=pow_nonneg hx n
        nlinarith [pow_pos (by norm_num : (0:ℝ)<2) n]
  · calc (1+x)^n≤ (2*x)^n:=pow_le_pow_left₀ (by linarith) (by linarith) n
      _=2^n*x^n:=mul_pow _ _ _
      _≤2^n* (1+x^n):=by gcongr;linarith
lemma cD (n:ℕ):
    Integrable (fun v:ℝ=> (1+ |v|)^n*Real.exp (-v^2)):=by
  have h1:Integrable (fun v:ℝ=>v^ ((n:ℕ):ℝ)*Real.exp (-1*v^2)):=
    integrable_rpow_mul_exp_neg_mul_sq one_pos (by have :=n.cast_nonneg (α:=ℝ);linarith)
  simp_rw [Real.rpow_natCast,neg_one_mul] at h1
  have h0:Integrable (fun v:ℝ=>Real.exp (-1*v^2)):=integrable_exp_neg_mul_sq one_pos
  simp_rw [neg_one_mul] at h0
  have h:=(h0.add h1.norm).const_mul (2^n)
  refine h.mono' (by fun_prop) (Eventually.of_forall (fun v=> ?_))
  have he:0<Real.exp (-v^2):=Real.exp_pos _
  show ‖(1+ |v|)^n*Real.exp (-v^2)‖ ≤2^n* (Real.exp (-v^2)+ ‖v^n*Real.exp (-v^2)‖)
  rw [Real.norm_of_nonneg (by positivity),norm_mul,norm_pow,Real.norm_eq_abs,
    Real.norm_of_nonneg he.le]
  have :=gu (abs_nonneg v) n
  calc (1+ |v|)^n*Real.exp (-v^2)≤ (2^n* (1+ |v| ^n))*Real.exp (-v^2):=by gcongr
    _=_:=by ring
lemma d9:∃A:ℝ,0<A∧∀z:ℂ,-2≤z.re→z.re≤-1/4→
    ‖riemannZeta z‖ ≤A* (1+ |z.im|)^4:=by
  obtain ⟨C,hC,b2⟩:=d0
  let K:Set ℂ:=Set.Icc (-2:ℝ) (-1/4)×ℂ Set.Icc (-1) 1
  have hK:IsCompact K:=isCompact_Icc.reProdIm isCompact_Icc
  have b1:ContinuousOn riemannZeta K:=by
    intro z hz
    refine (differentiableAt_riemannZeta ?_).continuousAt.continuousWithinAt
    rintro rfl
    have :=(Complex.mem_reProdIm.mp hz).1
    simp only [Complex.one_re,Set.mem_Icc] at this
    linarith [this.2]
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn b1
  refine ⟨C+ |M| +1,by positivity,fun z h0 h1=> ?_⟩
  have hp:1≤ (1+ |z.im|)^4:=one_le_pow₀ (by linarith [abs_nonneg z.im])
  have b3:=abs_nonneg M
  rcases le_or_gt 1 |z.im| with h | h
  · have h3:=b2 z (by linarith) (by linarith) h
    have h2: |z.im| ^4≤ (1+ |z.im|)^4:=pow_le_pow_left₀ (abs_nonneg _) (by linarith) 4
    have h4:C* |z.im| ^4≤C* (1+ |z.im|)^4:=mul_le_mul_of_nonneg_left h2 hC.le
    have h5:0≤ (|M| +1)* (1+ |z.im|)^4:=by positivity
    nlinarith
  · have h3:=hM z (Complex.mem_reProdIm.mpr ⟨⟨h0,h1⟩,abs_le.mp h.le⟩)
    have h4:0≤C* (1+ |z.im|)^4:=by positivity
    have h5: |M| +1≤ (|M| +1)* (1+ |z.im|)^4:=le_mul_of_one_le_right (by positivity) hp
    nlinarith [le_abs_self M]
noncomputable def Zc:ℝ:=∑' n:ℕ,1/ ((n:ℝ)+1)^ (5/4:ℝ)
lemma ik:Summable (fun n:ℕ=>1/ ((n:ℝ)+1)^ (5/4:ℝ)):=by
  have :=(Real.summable_one_div_nat_add_rpow 1 (5/4)).mpr (by norm_num)
  refine this.congr (fun n=> ?_)
  rw [abs_of_pos (by positivity)]
lemma iD:0≤Zc:=tsum_nonneg (fun n=>by positivity)
lemma cZ {z:ℂ} (hz:z.re=5/4): ‖riemannZeta z‖ ≤Zc:=by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by rw [hz];norm_num)]
  have hn:∀n:ℕ, ‖1/ ((n:ℂ)+1)^z‖ =1/ ((n:ℝ)+1)^ (5/4:ℝ):=by
    intro n
    rw [norm_div,norm_one,show ((n:ℂ)+1)=(((n:ℝ)+1:ℝ):ℂ) by push_cast;ring,
      norm_cpow_eq_rpow_re_of_pos (by positivity),hz]
  have hs:Summable (fun n:ℕ=> ‖1/ ((n:ℂ)+1)^z‖):=by
    simp_rw [hn];exact ik
  calc _≤∑' n:ℕ, ‖1/ ((n:ℂ)+1)^z‖ :=norm_tsum_le_tsum_norm hs
    _=Zc:=by simp_rw [hn];rfl
lemma j6 {z:ℂ} (b1:z≠0) (b2:z.re<1):
    riemannZeta z=a5 z*riemannZeta (1-z):=by
  have h1: (1-z)≠0:=by
    intro h;have :=congrArg Complex.re h;simp at this;linarith
  have hG:Gammaℝ (1-z)≠0:=Gammaℝ_ne_zero_of_re_pos (by simp;linarith)
  rw [riemannZeta_def_of_ne_zero b1,riemannZeta_def_of_ne_zero h1,
    completedRiemannZeta_one_sub,a5,div_mul_div_comm,mul_comm (Gammaℝ (1-z)),
    mul_div_mul_right _ _ hG]
lemma db {z:ℂ} (hz:1<z.re):
    HasSum (fun n:ℕ=>LSeries.term (fun n=> ((ArithmeticFunction.sigma 0 n:ℕ):ℂ)) z n)
      (riemannZeta z^2):=by
  have b1:LSeriesHasSum (fun n=> ((ArithmeticFunction.zeta:ArithmeticFunction ℕ):
      ArithmeticFunction ℂ) n) z (riemannZeta z):=by
    have :=ArithmeticFunction.LSeriesHasSum_zeta hz
    convert this using 2 with n
    simp [ArithmeticFunction.natCoe_apply]
  have h:=ArithmeticFunction.LSeriesHasSum_mul b1 b1
  have hs: (ArithmeticFunction.zeta*ArithmeticFunction.zeta:ArithmeticFunction ℕ)=
      ArithmeticFunction.sigma 0:=by
    rw [←ArithmeticFunction.zeta_mul_pow_eq_sigma,ArithmeticFunction.pow_zero_eq_zeta]
  rw [←ArithmeticFunction.natCoe_mul,hs] at h
  simp only [ArithmeticFunction.natCoe_apply] at h
  rw [sq]
  exact h
lemma iz {f:ℂ→ℂ} {a b:ℝ} (hab:a≤b)
    (hd:∀z:ℂ,a≤z.re→z.re≤b→DifferentiableAt ℂ f z)
    (ha:Integrable (fun y:ℝ=>f (a+y*I))) (hb:Integrable (fun y:ℝ=>f (b+y*I)))
    (g:ℝ→ℝ) (hg:Tendsto g atTop (𝓝 0))
    (b2:∀x y:ℝ,a≤x→x≤b→ ‖f (x+y*I)‖ ≤g |y|):
    ∫y:ℝ,f (a+y*I)=∫y:ℝ,f (b+y*I):=by
  have key:∀T:ℝ,(∫x:ℝ in a..b,f (x+ ((-T:ℝ):ℂ)*I))-
      (∫x:ℝ in a..b,f (x+ (T:ℂ)*I))+
      I• (∫y:ℝ in (-T)..T,f (b+y*I))-I• (∫y:ℝ in (-T)..T,f (a+y*I))=0:=by
    intro T
    have :=Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,-T⟩ ⟨b,T⟩ ?_
    · simpa using this
    · intro z hz
      rw [Complex.mem_reProdIm] at hz
      have h1:=hz.1
      rw [Set.uIcc_of_le hab] at h1
      exact (hd z h1.1 h1.2).differentiableWithinAt
  have hH:∀y:ℝ→ℝ,(∀T, |y T| = |T|)→
      Tendsto (fun T=>∫x:ℝ in a..b,f (x+ (y T:ℂ)*I)) atTop (𝓝 0):=by
    intro y hy
    have b1:Tendsto (fun T:ℝ=>g |T| * |b-a|) atTop (𝓝 0):=by
      have :=(hg.comp (tendsto_abs_atTop_atTop)).mul_const |b-a|
      simpa using this
    refine squeeze_zero_norm (fun T=> ?_) b1
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx=> ?_)
    rw [Set.uIoc_of_le hab] at hx
    rw [←hy T]
    exact b2 x (y T) hx.1.le hx.2
  have hA:=intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hB:=intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have b1:=(((hH (fun T=>-T) (fun T=>abs_neg T)).sub (hH id (fun T=>rfl))).add
    (hB.const_smul I)).sub (hA.const_smul I)
  have h0:Tendsto (fun _:ℝ=> (0:ℂ)) atTop
      (𝓝 ((0:ℂ)-0+I• (∫y:ℝ,f (b+y*I))-I• (∫y:ℝ,f (a+y*I)))):=by
    refine b1.congr (fun T=> ?_)
    exact key T
  have :=tendsto_nhds_unique h0 tendsto_const_nhds
  simp only [sub_self,zero_add,smul_eq_mul] at this
  have h2:I* ((∫y:ℝ,f (b+y*I))-∫y:ℝ,f (a+y*I))=0:=by
    rw [mul_sub];exact this
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h I_ne_zero
  · exact (sub_eq_zero.mp h).symm
noncomputable def sP (t:ℝ):ℂ:=1/2+I*t
noncomputable def XP (t:ℝ):ℝ:=t/ (2*π)
noncomputable def wl (v:ℝ):ℂ:=((-3/4:ℝ):ℂ)+v*I
noncomputable def Fz (t:ℝ) (w:ℂ):ℂ:=
  riemannZeta ((1/2+I*t)+w)^2* (((t/ (2*π):ℝ)):ℂ)^w*Complex.exp (w^2)/w
noncomputable def Vf (y:ℝ):ℝ:=
  (1/ (2*Real.sqrt π))*∫u in Set.Ioi (0:ℝ),Real.exp (-(Real.log y+u)^2/4)
lemma dR (t:ℝ) (w:ℂ):
    Fz t w=riemannZeta (sP t+w)^2* ((XP t:ℝ):ℂ)^w*Complex.exp (w^2)/w:=rfl
@[simp] lemma jk (t:ℝ): (sP t).re=1/2:=by simp [sP]
@[simp] lemma jj (t:ℝ): (sP t).im=t:=by simp [sP]
@[simp] lemma b5 (v:ℝ): (wl v).re=-3/4:=by simp [wl]
@[simp] lemma bz (v:ℝ): (wl v).im=v:=by simp [wl]
lemma aM {t:ℝ} (ht:0<t):0<XP t:=by unfold XP;positivity
lemma dI {t:ℝ} (ht:2*π≤t):1≤XP t:=by
  unfold XP;rw [le_div_iff₀ (by positivity)];linarith
lemma jf {t:ℝ} (ht:0≤t):XP t≤t:=by
  unfold XP;rw [div_le_iff₀ (by positivity)];nlinarith [Real.pi_gt_three]
lemma jg (v:ℝ):wl v≠0:=by
  intro h;have :=congrArg Complex.re h;norm_num [wl] at this
lemma cf (v:ℝ):3/4≤ ‖wl v‖ :=by
  have :=Complex.abs_re_le_norm (wl v)
  rw [b5] at this;norm_num at this;linarith
lemma ix (v:ℝ): ‖wl v‖ ≤3/4+ |v| :=by
  have :=Complex.norm_le_abs_re_add_abs_im (wl v)
  rw [b5,bz] at this;norm_num at this;linarith
lemma dt (w:ℂ): ‖Complex.exp (w^2)‖ =Real.exp (w.re^2-w.im^2):=by
  rw [Complex.norm_exp];congr 1;simp [sq]
lemma bX (v:ℝ):
    ‖Complex.exp (wl v^2)‖ =Real.exp (9/16)*Real.exp (-v^2):=by
  rw [dt,←Real.exp_add,b5,bz];congr 1;ring
lemma bj {t:ℝ} (ht:0<t) (w:ℂ):
    ‖((XP t:ℝ):ℂ)^w‖ =(XP t)^w.re:=
  norm_cpow_eq_rpow_re_of_pos (aM ht) w
lemma ch {f:ℂ→ℂ} {c:ℝ} (h:∀v:ℝ,DifferentiableAt ℂ f (c+v*I)):
    Continuous (fun v:ℝ=>f (c+v*I)):=
  continuous_iff_continuousAt.2 fun v=>
    ContinuousAt.comp (g:=f) (h v).continuousAt (by fun_prop)
lemma bR:Integrable (fun v:ℝ=>Real.exp (-v^2)):=by
  have h0:Integrable (fun v:ℝ=>Real.exp (-1*v^2)):=integrable_exp_neg_mul_sq one_pos
  simpa only [neg_one_mul] using h0
lemma fj (n:ℕ):
    Tendsto (fun y:ℝ=> (1+y)^n*Real.exp (-y^2)) atTop (𝓝 0):=by
  have h:=(tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (2^n)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    calc (1+y)^n*Real.exp (-y^2)≤ (2*y)^n*Real.exp (-y):=by
          gcongr
          · linarith
          · nlinarith
      _=2^n* (y^n*Real.exp (-y)):=by ring
lemma dL {t:ℝ} (ht:0<t) {w:ℂ} (hw:w.re≤-3/4):DifferentiableAt ℂ (Fz t) w:=by
  have hX: (((t/ (2*π):ℝ)):ℂ)≠0:=by
    have :t/ (2*π)≠0:=by positivity
    exact_mod_cast this
  have b1:w≠0:=by rintro rfl;norm_num at hw
  have h1: (1/2+I*t)+w≠1:=by
    intro h;have :=congrArg Complex.re h;simp at this;linarith
  have hz:DifferentiableAt ℂ (fun w=>riemannZeta ((1/2+I*t)+w)) w:=
    (differentiableAt_riemannZeta h1).comp w ((differentiableAt_const _).add differentiableAt_id)
  exact (((hz.pow 2).mul (differentiableAt_id.const_cpow (Or.inl hX))).mul
    ((differentiableAt_id.pow 2).cexp)).div differentiableAt_id b1
lemma cm {A:ℝ} (b3:∀z:ℂ,-2≤z.re→z.re≤-1/4→
      ‖riemannZeta z‖ ≤A* (1+ |z.im|)^4)
    {t:ℝ} (ht:2*π≤t) {w:ℂ} (h0:-2≤w.re) (h1:w.re≤-3/4):
    ‖Fz t w‖ ≤A^2*Real.exp 4* (4/3)* (1+t)^8*
      ((1+ |w.im|)^8*Real.exp (-w.im^2)):=by
  have b1:0<t:=by linarith [Real.pi_pos]
  have b4:=dI ht
  rw [dR]
  have hz:=b3 (sP t+w) (by simp;linarith) (by simp;linarith)
  have c0: (sP t+w).im=t+w.im:=by simp
  rw [c0] at hz
  rw [norm_div,norm_mul,norm_mul,norm_pow,dt,bj b1]
  have h3: (XP t)^w.re≤1:=Real.rpow_le_one_of_one_le_of_nonpos b4 (by linarith)
  have es:Real.exp (w.re^2-w.im^2)≤Real.exp 4*Real.exp (-w.im^2):=by
    rw [←Real.exp_add];apply Real.exp_le_exp.mpr;nlinarith
  have hw:3/4≤ ‖w‖ :=by
    have :=Complex.abs_re_le_norm w;rw [abs_of_neg (by linarith)] at this;linarith
  have e3: (1+ |t+w.im|)^4≤ (1+t)^4* (1+ |w.im|)^4:=by
    rw [←mul_pow];apply pow_le_pow_left₀ (by positivity)
    have :=abs_add_le t w.im;rw [abs_of_pos b1] at this;nlinarith [abs_nonneg w.im]
  have h4: ‖riemannZeta (sP t+w)‖ ^2≤A^2* ((1+t)^8* (1+ |w.im|)^8):=by
    have gn:0≤A* (1+ |t+w.im|)^4:=(norm_nonneg _).trans hz
    have hA:0≤A:=by
      by_contra b2;push_neg at b2
      have :0< (1+ |t+w.im|)^4:=by positivity
      nlinarith
    calc ‖riemannZeta (sP t+w)‖ ^2≤ (A* (1+ |t+w.im|)^4)^2:=
          pow_le_pow_left₀ (norm_nonneg _) hz 2
      _≤ (A* ((1+t)^4* (1+ |w.im|)^4))^2:=by gcongr
      _=A^2* ((1+t)^8* (1+ |w.im|)^8):=by ring
  rw [div_le_iff₀ (by linarith)]
  calc ‖riemannZeta (sP t+w)‖ ^2*XP t^w.re*Real.exp (w.re^2-w.im^2)
      ≤ (A^2* ((1+t)^8* (1+ |w.im|)^8))*1*
          (Real.exp 4*Real.exp (-w.im^2)):=by gcongr
    _=(A^2*Real.exp 4* (4/3)* (1+t)^8*
          ((1+ |w.im|)^8*Real.exp (-w.im^2)))* (3/4):=by ring
    _≤_:=by gcongr
lemma br {A:ℝ} (b1:∀z:ℂ,-2≤z.re→z.re≤-1/4→
      ‖riemannZeta z‖ ≤A* (1+ |z.im|)^4)
    {t:ℝ} (ht:2*π≤t) {c:ℝ} (h0:-2≤c) (h1:c≤-3/4):
    Integrable (fun v:ℝ=>Fz t (c+v*I)):=by
  have b2:0<t:=by linarith [Real.pi_pos]
  refine ((cD 8).const_mul (A^2*Real.exp 4* (4/3)* (1+t)^8)).mono'
    (ch (fun v=>dL b2 (by simp;linarith))).aestronglyMeasurable
    (Eventually.of_forall (fun v=> ?_))
  have :=cm b1 ht (w:=c+v*I) (by simp;linarith) (by simp;linarith)
  have e1: ((c:ℂ)+v*I).im=v:=by simp
  rw [e1] at this
  exact this.trans (le_of_eq (by ring))
lemma j0 {A:ℝ} (b1:∀z:ℂ,-2≤z.re→z.re≤-1/4→
      ‖riemannZeta z‖ ≤A* (1+ |z.im|)^4)
    {t:ℝ} (ht:2*π≤t):
    ∫v:ℝ,Fz t (((-2:ℝ):ℂ)+v*I)=∫v:ℝ,Fz t (wl v):=by
  have b2:0<t:=by linarith [Real.pi_pos]
  refine iz (by norm_num) (fun z _ h1=>dL b2 h1)
    (br b1 ht le_rfl (by norm_num)) (br b1 ht (by norm_num) le_rfl)
    (fun y=>A^2*Real.exp 4* (4/3)* (1+t)^8* ((1+y)^8*Real.exp (-y^2)))
    ?_ ?_
  · have :=(fj 8).const_mul (A^2*Real.exp 4* (4/3)* (1+t)^8)
    rw [mul_zero] at this
    exact this
  · intro x y h0 h1
    have :=cm b1 ht (w:=x+y*I) (by simpa using h0) (by simpa using h1)
    have e1: ((x:ℂ)+y*I).im=y:=by simp
    rw [e1] at this
    simpa only [sq_abs] using this
noncomputable def Mw (t:ℝ) (w:ℂ):ℂ:=
  a5 (sP t)^2*riemannZeta (1- (sP t+w))^2* ((XP t:ℝ):ℂ)^ (-w)*
    Complex.exp (w^2)/w
noncomputable def Tw (t:ℝ) (n:ℕ) (w:ℂ):ℂ:=
  ((ArithmeticFunction.sigma 0 n:ℕ):ℂ)* (n:ℂ)^ (sP t-1)*
    ((n:ℂ)^w* ((XP t:ℝ):ℂ)^ (-w)*Complex.exp (w^2)/w)
lemma ir (t:ℝ) (v:ℝ):
    Mw t (wl v)=a5 (sP t)^2*∑' n:ℕ,Tw t n (wl v):=by
  have b2:1< (1- (sP t+wl v)).re:=by simp;norm_num
  have hS:=(db b2).tsum_eq
  have e:Mw t (wl v)=a5 (sP t)^2* (riemannZeta (1- (sP t+wl v))^2*
      (((XP t:ℝ):ℂ)^ (-wl v)*Complex.exp (wl v^2)/wl v)):=by
    unfold Mw;ring
  rw [e,←hS,←tsum_mul_right]
  congr 1
  refine tsum_congr (fun n=> ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Tw,LSeries.term_zero]
  · have b1: (n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn,show 1- (sP t+wl v)=-((sP t-1)+wl v) by ring,
      cpow_neg,cpow_add _ _ b1,div_inv_eq_mul]
    unfold Tw
    ring
lemma j3 (t:ℝ) (ht:0<t) (n:ℕ) {w:ℂ} (b1:w≠0):
    DifferentiableAt ℂ (Tw t n) w:=by
  have hX: ((XP t:ℝ):ℂ)≠0:=by exact_mod_cast (aM ht).ne'
  exact (differentiableAt_const _).mul
    ((((differentiableAt_id.const_cpow (Or.inr b1)).mul
      ((differentiableAt_id.neg).const_cpow (Or.inl hX))).mul
      ((differentiableAt_id.pow 2).cexp)).div differentiableAt_id b1)
lemma j2 (t:ℝ) (ht:0<t) {w:ℂ} (hw:w.re=-3/4):
    DifferentiableAt ℂ (Mw t) w:=by
  have hX: ((XP t:ℝ):ℂ)≠0:=by exact_mod_cast (aM ht).ne'
  have b1:w≠0:=by rintro rfl;norm_num at hw
  have h1:1- (sP t+w)≠1:=by
    intro h;have :=congrArg Complex.re h;simp [hw] at this;norm_num at this
  have hz:DifferentiableAt ℂ (fun w=>riemannZeta (1- (sP t+w))) w:=
    (differentiableAt_riemannZeta h1).comp w
      ((differentiableAt_const _).sub ((differentiableAt_const _).add differentiableAt_id))
  exact ((((differentiableAt_const _).mul (hz.pow 2)).mul
    ((differentiableAt_id.neg).const_cpow (Or.inl hX))).mul
    ((differentiableAt_id.pow 2).cexp)).div differentiableAt_id b1
lemma bg (v:ℝ): (-wl v).re=3/4:=by simp;norm_num
lemma dG {t:ℝ} (ht:0<t) (n:ℕ) (v:ℝ):
    ‖Tw t n (wl v)‖ ≤ ‖LSeries.term (fun n=> ((ArithmeticFunction.sigma 0 n:ℕ):ℂ)) (5/4) n‖ *
      (XP t^ (3/4:ℝ)*Real.exp (9/16)* (4/3))*Real.exp (-v^2):=by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Tw]
  have b2:0<n:=Nat.pos_of_ne_zero hn
  have b3: (0:ℝ)<n:=Nat.cast_pos.mpr b2
  rw [LSeries.norm_term_eq,if_neg hn]
  unfold Tw
  rw [norm_mul,norm_mul,norm_div,norm_mul,norm_mul,norm_natCast_cpow_of_pos b2,
    norm_natCast_cpow_of_pos b2,bj ht,bX,bg,b5,
    Complex.norm_natCast]
  have es:=aM ht
  have b4: (sP t-1).re=-1/2:=by simp;norm_num
  have c0: ((5/4:ℂ)).re=5/4:=by norm_num
  rw [b4,c0]
  have e3: (n:ℝ)^ (-1/2:ℝ)* (n:ℝ)^ (-3/4:ℝ)=1/ (n:ℝ)^ (5/4:ℝ):=by
    rw [←Real.rpow_add b3,show (-1/2:ℝ)+-3/4=-(5/4) by norm_num,Real.rpow_neg b3.le,
      one_div]
  have hw:=cf v
  set b1:ℝ:=((ArithmeticFunction.sigma 0 n:ℕ):ℝ)
  calc b1* (n:ℝ)^ (-1/2:ℝ)* ((n:ℝ)^ (-3/4:ℝ)*XP t^ (3/4:ℝ)*
        (Real.exp (9/16)*Real.exp (-v^2))/ ‖wl v‖)
      =b1* ((n:ℝ)^ (-1/2:ℝ)* (n:ℝ)^ (-3/4:ℝ))*XP t^ (3/4:ℝ)*
        Real.exp (9/16)*Real.exp (-v^2)/ ‖wl v‖ :=by ring
    _=b1* (1/ (n:ℝ)^ (5/4:ℝ))*XP t^ (3/4:ℝ)*
        Real.exp (9/16)*Real.exp (-v^2)/ ‖wl v‖ :=by rw [e3]
    _≤b1* (1/ (n:ℝ)^ (5/4:ℝ))*XP t^ (3/4:ℝ)*
        Real.exp (9/16)*Real.exp (-v^2)/ (3/4):=by gcongr
    _=_:=by ring
lemma dd {t:ℝ} (ht:0<t) (n:ℕ):Integrable (fun v:ℝ=>Tw t n (wl v)):=by
  refine (bR.const_mul
    (‖LSeries.term (fun n=> ((ArithmeticFunction.sigma 0 n:ℕ):ℂ)) (5/4) n‖ *
      (XP t^ (3/4:ℝ)*Real.exp (9/16)* (4/3)))).mono'
    (ch (c:=-3/4) (fun v=>j3 t ht n (jg v))).aestronglyMeasurable
    (Eventually.of_forall (fun v=> ?_))
  exact dG ht n v
lemma f6:
    Summable (fun n:ℕ=>
      ‖LSeries.term (fun n=> ((ArithmeticFunction.sigma 0 n:ℕ):ℂ)) (5/4) n‖):=
  summable_norm_iff.mpr (db (by norm_num)).summable
lemma ic {t:ℝ} (ht:0<t):
    ∫v:ℝ,Mw t (wl v)=a5 (sP t)^2*∑' n:ℕ,∫v:ℝ,Tw t n (wl v):=by
  have hsum:Summable (fun n:ℕ=>∫v:ℝ, ‖Tw t n (wl v)‖):=by
    set K:ℝ:=XP t^ (3/4:ℝ)*Real.exp (9/16)* (4/3)
    refine Summable.of_nonneg_of_le (fun n=>integral_nonneg (fun v=>norm_nonneg _))
      (fun n=> ?_) ((f6.mul_right K).mul_right (∫v:ℝ,Real.exp (-v^2)))
    calc ∫v:ℝ, ‖Tw t n (wl v)‖ ≤∫v:ℝ,
          (‖LSeries.term (fun n=> ((ArithmeticFunction.sigma 0 n:ℕ):ℂ)) (5/4) n‖ *K)*
            Real.exp (-v^2):=
          integral_mono (dd ht n).norm (bR.const_mul _)
            (fun v=>dG ht n v)
      _=_:=integral_const_mul _ _
  simp_rw [ir]
  rw [integral_const_mul,
    ←integral_tsum_of_summable_integral_norm (fun n=>dd ht n) hsum]
lemma ie {t:ℝ} (ht:0<t) {n:ℕ} (hn:n≠0):
    ∫v:ℝ,Tw t n (wl v)=((ArithmeticFunction.sigma 0 n:ℕ):ℂ)* (n:ℂ)^ (sP t-1)*
      (-((Real.sqrt π:ℂ)*∫u:ℝ in Set.Ioi 0,
        Complex.exp (-((Real.log (XP t)-Real.log n-u:ℝ):ℂ)^2/4))):=by
  have b1: (n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
  have hX: ((XP t:ℝ):ℂ)≠0:=by exact_mod_cast (aM ht).ne'
  unfold Tw
  rw [integral_const_mul,←aG.dC (c:=-3/4) (by norm_num)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall (fun v=> ?_))
  simp only [wl]
  congr 1
  rw [cpow_def_of_ne_zero b1,cpow_def_of_ne_zero hX,←Complex.exp_add,←Complex.exp_add]
  congr 1
  rw [←Complex.ofReal_natCast n,←Complex.ofReal_log (Nat.cast_nonneg n),
    ←Complex.ofReal_log (aM ht).le]
  push_cast
  ring
lemma iR {t:ℝ} (ht:0<t) (n:ℕ):
    -(1/ (2* (π:ℂ)))*∫v:ℝ,Tw t n (wl v)=
      ((ArithmeticFunction.sigma 0 n:ℕ):ℂ)* (n:ℂ)^ (sP t-1)*
        (Vf (n/XP t):ℂ):=by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Tw]
  rw [ie ht hn]
  have b1: (n:ℝ)≠0:=Nat.cast_ne_zero.mpr hn
  have hJ: (∫u:ℝ in Set.Ioi 0,
        Complex.exp (-((Real.log (XP t)-Real.log n-u:ℝ):ℂ)^2/4))=
      ((∫u:ℝ in Set.Ioi 0,Real.exp (-(Real.log (n/XP t)+u)^2/4):ℝ):ℂ):=by
    refine Eq.trans ?_ integral_ofReal
    refine integral_congr_ae (Eventually.of_forall (fun u=> ?_))
    rw [Real.log_div b1 (aM ht).ne']
    show _=((Real.exp _:ℝ):ℂ)
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hJ,Vf]
  have b2: (π:ℂ)=(Real.sqrt π:ℂ)^2:=by
    rw [←Complex.ofReal_pow,Real.sq_sqrt Real.pi_pos.le]
  have b3: (Real.sqrt π:ℂ)≠0:=by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [b2]
  push_cast
  field_simp
lemma dF {t:ℝ} (ht:0<t) (v:ℝ):
    ‖Mw t (wl v)‖ ≤Zc^2*XP t^ (3/4:ℝ)*Real.exp (9/16)* (4/3)*Real.exp (-v^2):=by
  have b1: ‖a5 (sP t)‖ =1:=B5.c2 t
  have b3: ‖riemannZeta (1- (sP t+wl v))‖ ≤Zc:=cZ (by simp;norm_num)
  unfold Mw
  rw [norm_div,norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,b1,bj ht,
    bX,bg]
  have hw:=cf v
  have b2:=aM ht
  calc 1^2* ‖riemannZeta (1- (sP t+wl v))‖ ^2*XP t^ (3/4:ℝ)*
        (Real.exp (9/16)*Real.exp (-v^2))/ ‖wl v‖
      ≤1^2*Zc^2*XP t^ (3/4:ℝ)* (Real.exp (9/16)*Real.exp (-v^2))/ (3/4):=by
        gcongr
    _=_:=by ring
lemma gB {t:ℝ} (ht:0<t):Integrable (fun v:ℝ=>Mw t (wl v)):=by
  refine (bR.const_mul _).mono'
    (ch (c:=-3/4) (fun v=>j2 t ht (b5 v))).aestronglyMeasurable
    (Eventually.of_forall (fun v=>dF ht v))
lemma iK:∃K gn:ℝ,0≤K∧2*π≤gn∧∀t:ℝ,gn≤t→∀v:ℝ,
    ‖Fz t (wl v)-Mw t (wl v)‖ ≤K* ((1+ |v|)^16*Real.exp (-v^2)):=by
  obtain ⟨A,hA,hK⟩:=d9
  obtain ⟨b1,hh,jq,hχ⟩:=iH
  have hZ:=iD
  set E9:=Real.exp (9/16) with jx
  have js:0<E9:=Real.exp_pos _
  set K1:=4*b1* (4*b1+2)*Zc^2*E9* (4/3) with hQ
  set K2:=A^2*Real.exp 4* (4/3)*2^8+2*Zc^2*E9* (4/3) with hR
  have hr:0≤K1:=by positivity
  have hu:0≤K2:=by positivity
  refine ⟨K1+K2,max hh (2*π),by positivity,le_max_right _ _,fun t ht v=> ?_⟩
  have h6:2*π≤t:=le_trans (le_max_right _ _) ht
  have hC:hh≤t:=le_trans (le_max_left _ _) ht
  have b2:0<t:=by linarith [Real.pi_pos]
  have jG:1≤t:=by linarith [Real.pi_gt_three]
  have hS:=dI h6
  have b4:=aM b2
  have jC:=jf b2.le
  set P:=1+ |v| with b3
  have hP:1≤P:=by simp [b3]
  set ev:=Real.exp (-v^2) with jF
  have jt:0<ev:=Real.exp_pos _
  have e3:0≤P^16*ev:=by positivity
  have hY:XP t^ (3/4:ℝ)≤XP t:=by
    calc XP t^ (3/4:ℝ)≤XP t^ (1:ℝ):=
          Real.rpow_le_rpow_of_exponent_le hS (by norm_num)
      _=XP t:=Real.rpow_one _
  have jD:0<XP t^ (3/4:ℝ):=Real.rpow_pos_of_pos b4 _
  have jA:=cf v
  have jB:=ix v
  have hE:=bX v
  rcases le_or_gt |v| (t/2) with hv | hv
  ·
    have jm:sP t+wl v≠0:=by
      intro h;have :=congrArg Complex.re h;simp at this;norm_num at this
    have hH: (sP t+wl v).re<1:=by simp;norm_num
    have hN:=j6 jm hH
    have jI: ‖riemannZeta (1- (sP t+wl v))‖ ≤Zc:=cZ (by simp;norm_num)
    have hV: ((XP t:ℝ):ℂ)≠0:=by exact_mod_cast b4.ne'
    have hU: ((XP t:ℝ):ℂ)^ (-wl v)* ((XP t:ℝ):ℂ)^ (wl v)=1:=by
      rw [←cpow_add _ _ hV];simp
    have hl: ‖a5 (sP t)‖ =1:=B5.c2 t
    have es:=hχ t hC (-wl v) (by rw [bg];norm_num)
      (by rw [neg_im,bz,abs_neg];exact hv)
    rw [sub_neg_eq_add,norm_neg,bg] at es
    have jl: ‖a5 (sP t+wl v)-a5 (sP t)* ((XP t:ℝ):ℂ)^ (-wl v)‖ ≤
        b1* (1+ ‖wl v‖)^2/t*XP t^ (3/4:ℝ):=es
    set a:=a5 (sP t+wl v) with ha
    set b:=a5 (sP t)* ((XP t:ℝ):ℂ)^ (-wl v) with hb
    set c0:=riemannZeta (1- (sP t+wl v)) with hJ
    have ih: ‖b‖ =XP t^ (3/4:ℝ):=by
      rw [hb,norm_mul,hl,bj b2,bg,one_mul]
    have hn:Fz t (wl v)-Mw t (wl v)=
        (a-b)* (a+b)* ((XP t:ℝ):ℂ)^ (wl v)*c0^2*Complex.exp (wl v^2)/wl v:=by
      rw [dR,hN]
      unfold Mw
      rw [←hJ,hb]
      linear_combination (a5 (sP t)^2* ((XP t:ℝ):ℂ)^ (-wl v)*c0^2*
        Complex.exp (wl v^2)/wl v)*hU
    have hB: ‖a+b‖ ≤ ‖a-b‖ +2* ‖b‖ :=by
      have :a+b=(a-b)+2*b:=by ring
      rw [this]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul,Complex.norm_ofNat]
    set D:=b1* (1+ ‖wl v‖)^2/t with hD
    have jw:0≤D:=by positivity
    have jH: (1+ ‖wl v‖)^2≤4*P^2:=by
      have h0:0≤1+ ‖wl v‖ :=by positivity
      have h1:1+ ‖wl v‖ ≤2*P:=by rw [b3];linarith [abs_nonneg v]
      calc (1+ ‖wl v‖)^2≤ (2*P)^2:=pow_le_pow_left₀ h0 h1 2
        _=4*P^2:=by ring
    have jr:D≤4*b1*P^2:=by
      rw [hD,div_le_iff₀ b2]
      calc b1* (1+ ‖wl v‖)^2≤b1* (4*P^2):=by gcongr
        _=4*b1*P^2*1:=by ring
        _≤4*b1*P^2*t:=by gcongr
    have jv:D*XP t^ (3/4:ℝ)≤4*b1*P^2:=by
      have :D*XP t^ (3/4:ℝ)=b1* (1+ ‖wl v‖)^2* (XP t^ (3/4:ℝ)/t):=by
        rw [hD];ring
      rw [this]
      have h3:XP t^ (3/4:ℝ)/t≤1:=by
        rw [div_le_one b2];linarith
      calc b1* (1+ ‖wl v‖)^2* (XP t^ (3/4:ℝ)/t)≤b1* (4*P^2)*1:=by
            gcongr
        _=4*b1*P^2:=by ring
    have hX:XP t^ (3/4:ℝ)*XP t^ (wl v).re=1:=by
      rw [b5,←Real.rpow_add b4];norm_num
    have jo: (4*b1*P^2)* (4*b1*P^2+2)≤4*b1* (4*b1+2)*P^16:=by
      have h1:P^2≤P^4:=pow_le_pow_right₀ hP (by norm_num)
      have h2:P^4≤P^16:=pow_le_pow_right₀ hP (by norm_num)
      have h3:1≤P^2:=one_le_pow₀ hP
      have e: (4*b1*P^2)* (4*b1*P^2+2)=4*b1* (4*b1*P^4+2*P^2):=by
        ring
      rw [e]
      have h4:4*b1*P^4≤4*b1*P^16:=mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5:2*P^2≤2*P^16:=by linarith
      have :4*b1*P^4+2*P^2≤ (4*b1+2)*P^16:=by
        rw [add_mul];linarith
      calc 4*b1* (4*b1*P^4+2*P^2)≤4*b1* ((4*b1+2)*P^16):=by gcongr
        _=_:=by ring
    rw [hn,norm_div,norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,bj b2,hE]
    have hz: ‖a-b‖ ≤D*XP t^ (3/4:ℝ):=jl
    have jn: ‖a+b‖ ≤D*XP t^ (3/4:ℝ)+2*XP t^ (3/4:ℝ):=by
      linarith [hB,hz,ih]
    calc ‖a-b‖ * ‖a+b‖ *XP t^ (wl v).re* ‖c0‖ ^2* (E9*ev)/ ‖wl v‖
        ≤ (D*XP t^ (3/4:ℝ))* (D*XP t^ (3/4:ℝ)+2*XP t^ (3/4:ℝ))*
            XP t^ (wl v).re*Zc^2* (E9*ev)/ (3/4):=by
          gcongr
      _=(D*XP t^ (3/4:ℝ))* (D+2)* (XP t^ (3/4:ℝ)*XP t^ (wl v).re)*Zc^2*
            E9*ev* (4/3):=by ring
      _≤ (4*b1*P^2)* (4*b1*P^2+2)*1*Zc^2*E9*ev* (4/3):=by
          rw [hX];gcongr
      _≤ (4*b1* (4*b1+2)*P^16)*1*Zc^2*E9*ev* (4/3):=by gcongr
      _=K1* (P^16*ev):=by rw [hQ];ring
      _≤ (K1+K2)* (P^16*ev):=by linarith [mul_nonneg hu e3,add_mul K1 K2 (P^16*ev)]
  ·
    have hF:=cm hK h6 (w:=wl v) (by simp;norm_num) (by simp)
    rw [bz] at hF
    have hM:=dF b2 v
    have ju: (1+t)^8≤2^8*P^8:=by
      have h0:0≤1+t:=by linarith
      have h1:1+t≤2*P:=by rw [b3];linarith
      calc (1+t)^8≤ (2*P)^8:=pow_le_pow_left₀ h0 h1 8
        _=2^8*P^8:=by ring
    have jy: ‖Fz t (wl v)‖ ≤A^2*Real.exp 4* (4/3)*2^8* (P^16*ev):=by
      calc ‖Fz t (wl v)‖ ≤A^2*Real.exp 4* (4/3)* (1+t)^8* (P^8*ev):=hF
        _≤A^2*Real.exp 4* (4/3)* (2^8*P^8)* (P^8*ev):=by gcongr
        _=_:=by ring
    have jE:XP t^ (3/4:ℝ)≤2*P^16:=by
      have h1:P≤P^16:=by
        calc P=P^1:=(pow_one P).symm
          _≤P^16:=pow_le_pow_right₀ hP (by norm_num)
      rw [b3] at h1⊢
      linarith [abs_nonneg v]
    have jz: ‖Mw t (wl v)‖ ≤2*Zc^2*E9* (4/3)* (P^16*ev):=by
      calc ‖Mw t (wl v)‖ ≤Zc^2*XP t^ (3/4:ℝ)*E9* (4/3)*ev:=hM
        _≤Zc^2* (2*P^16)*E9* (4/3)*ev:=by gcongr
        _=_:=by ring
    calc ‖Fz t (wl v)-Mw t (wl v)‖ ≤ ‖Fz t (wl v)‖ + ‖Mw t (wl v)‖ :=norm_sub_le _ _
      _≤K2* (P^16*ev):=by rw [hR,add_mul];linarith
      _≤ (K1+K2)* (P^16*ev):=by linarith [mul_nonneg hr e3,add_mul K1 K2 (P^16*ev)]
theorem ho:∃C gn:ℝ,∀t:ℝ,gn≤t→
    Integrable (fun v:ℝ=>Fz t (-2+v*I))∧
    ‖-(1/ (2* (π:ℂ)))* (∫v:ℝ,Fz t (-2+v*I))-
      a5 (1/2+I*t)^2*∑' n:ℕ,((ArithmeticFunction.sigma 0 n:ℕ):ℂ)*
        (n:ℂ)^ ((1/2+I*t)-1)* (Vf (n/ (t/ (2*π))):ℂ)‖ ≤C:=by
  obtain ⟨K,h0,hK,e3,es⟩:=iK
  obtain ⟨A,hA,b1⟩:=d9
  set G:=∫v:ℝ,(1+ |v|)^16*Real.exp (-v^2) with hG
  refine ⟨1/ (2*π)* (K*G),h0,fun t ht=> ?_⟩
  have b2:2*π≤t:=le_trans e3 ht
  have b3:0<t:=by linarith [Real.pi_pos]
  have e2: ((-2:ℝ):ℂ)=-2:=by push_cast;ring
  rw [←e2]
  refine ⟨br b1 b2 le_rfl (by norm_num), ?_⟩
  rw [j0 b1 b2]
  have h3:Integrable (fun v:ℝ=>Fz t (wl v)):=
    br b1 b2 (c:=-3/4) (by norm_num) le_rfl
  have h4:=gB b3
  have b4:∫v:ℝ,Fz t (wl v)=
      (∫v:ℝ,(Fz t (wl v)-Mw t (wl v)))+∫v:ℝ,Mw t (wl v):=by
    rw [integral_sub h3 h4];ring
  have c0:-(1/ (2* (π:ℂ)))*∫v:ℝ,Mw t (wl v)=
      a5 (1/2+I*t)^2*∑' n:ℕ,((ArithmeticFunction.sigma 0 n:ℕ):ℂ)*
        (n:ℂ)^ ((1/2+I*t)-1)* (Vf (n/ (t/ (2*π))):ℂ):=by
    rw [ic b3,mul_left_comm,←tsum_mul_left]
    congr 1
    refine tsum_congr (fun n=> ?_)
    exact iR b3 n
  rw [b4,mul_add,c0,add_sub_cancel_right,norm_mul]
  have hc:‖-(1/ (2* (π:ℂ)))‖ =1/ (2*π):=by
    rw [norm_neg,norm_div,norm_one,norm_mul,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [hc]
  have h5:Integrable (fun v:ℝ=>K* ((1+ |v|)^16*Real.exp (-v^2))):=
    (cD 16).const_mul K
  have h6:‖∫v:ℝ,(Fz t (wl v)-Mw t (wl v))‖ ≤K*G:=by
    rw [hG,←integral_const_mul]
    exact norm_integral_le_of_norm_le h5 (Eventually.of_forall (fun v=>es t ht v))
  gcongr
end B4
open B4 in
theorem iJ:∃C b1:ℝ,∀t:ℝ,b1≤t→
    Integrable (fun v:ℝ=>riemannZeta ((1/2+I*t)+ (-2+v*I))^2*
      (((t/ (2*π):ℝ)):ℂ)^ (-2+v*I)*Complex.exp ((-2+v*I)^2)/ (-2+v*I))∧
    ‖-(1/ (2* (π:ℂ)))* (∫v:ℝ,riemannZeta ((1/2+I*t)+ (-2+v*I))^2*
      (((t/ (2*π):ℝ)):ℂ)^ (-2+v*I)*Complex.exp ((-2+v*I)^2)/ (-2+v*I))-
      a5 (1/2+I*t)^2*∑' n:ℕ,((ArithmeticFunction.sigma 0 n:ℕ):ℂ)*
        (n:ℂ)^ ((1/2+I*t)-1)*
        (((1/ (2*Real.sqrt π))*∫u in Set.Ioi (0:ℝ),
          Real.exp (-(Real.log (n/ (t/ (2*π)))+u)^2/4):ℝ):ℂ)‖ ≤C:=
  ho
namespace aG
open Filter Topology Set
lemma cd {x:ℝ} (hx:0≤x):x^6≤720*Real.exp x:=by
  have h:=Real.pow_div_factorial_le_exp _ hx 6
  rw [show Nat.factorial 6=720 from rfl] at h
  have b1: ((720:ℕ):ℝ)=720:=by norm_num
  rw [b1,div_le_iff₀ (by norm_num)] at h
  linarith
lemma iN {t:ℝ} (ht:10≤t):
    t^12*Real.exp (-(t-1)^2)≤2949120*Real.exp (-t^2/4):=by
  have h:=cd (x:=t^2/4) (by positivity)
  have h': (t^2/4)^6=t^12/4096:=by ring
  rw [h'] at h
  have h1:t^12≤2949120*Real.exp (t^2/4):=by linarith
  have h2:Real.exp (t^2/4)*Real.exp (-(t-1)^2)≤Real.exp (-t^2/4):=by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (by linarith : (0:ℝ)≤t-4) (by linarith : (0:ℝ)≤t)]
  calc t^12*Real.exp (-(t-1)^2)
      ≤2949120*Real.exp (t^2/4)*Real.exp (-(t-1)^2):=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _=2949120* (Real.exp (t^2/4)*Real.exp (-(t-1)^2)):=by ring
    _≤2949120*Real.exp (-t^2/4):=mul_le_mul_of_nonneg_left h2 (by norm_num)
lemma du {X u:ℝ} (hX:0<X) (b1:-2≤u) (b2:u≤2):
    X^u≤X^ (-2:ℝ)+X^ (2:ℝ):=by
  rcases le_total 1 X with h | h
  · have :=Real.rpow_le_rpow_of_exponent_le h b2
    linarith [Real.rpow_pos_of_pos hX (-2:ℝ)]
  · have :=Real.rpow_le_rpow_of_exponent_ge hX h b1
    linarith [Real.rpow_pos_of_pos hX (2:ℝ)]
lemma bu (w:ℂ): ‖Complex.exp (w^2)‖ =Real.exp (w.re^2-w.im^2):=by
  rw [Complex.norm_exp]
  congr 1
  simp [sq]
lemma iy (M C t v:ℝ) (hM:0≤M) (hC:0≤C):
    (M+C* |t+v| ^6)^2*Real.exp (-v^2)≤
      (M+720*C*Real.exp |t|)^2*Real.exp 2*Real.exp (-(1/2)*v^2):=by
  have h1: |t+v| ^6≤720*Real.exp |t| *Real.exp |v| :=by
    have :=cd (add_nonneg (abs_nonneg t) (abs_nonneg v))
    rw [Real.exp_add] at this
    calc |t+v| ^6≤ (|t| + |v|)^6:=pow_le_pow_left₀ (abs_nonneg _) (abs_add_le t v) 6
      _≤_:=by linarith
  have b1:1≤Real.exp |v| :=Real.one_le_exp (abs_nonneg v)
  have h2:M+C* |t+v| ^6≤ (M+720*C*Real.exp |t|)*Real.exp |v| :=by
    have :C* |t+v| ^6≤C* (720*Real.exp |t| *Real.exp |v|):=
      mul_le_mul_of_nonneg_left h1 hC
    nlinarith [mul_le_mul_of_nonneg_left b1 hM]
  have h3: (M+C* |t+v| ^6)^2≤
      (M+720*C*Real.exp |t|)^2*Real.exp (2* |v|):=by
    have h0:0≤M+C* |t+v| ^6:=by positivity
    have he:Real.exp (2* |v|)=Real.exp |v| ^2:=by rw [sq,←Real.exp_add];ring_nf
    calc _≤ ((M+720*C*Real.exp |t|)*Real.exp |v|)^2:=pow_le_pow_left₀ h0 h2 2
      _=_:=by rw [he];ring
  have h4:Real.exp (2* |v|)*Real.exp (-v^2)≤Real.exp 2*Real.exp (-(1/2)*v^2):=by
    rw [←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_abs v,sq_nonneg (|v| -2)]
  calc _≤ (M+720*C*Real.exp |t|)^2*Real.exp (2* |v|)*Real.exp (-v^2):=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _=(M+720*C*Real.exp |t|)^2* (Real.exp (2* |v|)*Real.exp (-v^2)):=by ring
    _≤ (M+720*C*Real.exp |t|)^2* (Real.exp 2*Real.exp (-(1/2)*v^2)):=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _=_:=by ring
noncomputable def aC (s:ℂ) (X:ℝ) (w:ℂ):ℂ:=riemannZeta (s+w)^2* (X:ℂ)^w
noncomputable def ai (s:ℂ) (X:ℝ) (w:ℂ):ℂ:=
  riemannZeta (s+w)^2* (X:ℂ)^w*Complex.exp (w^2)/w
noncomputable def a8 (s:ℂ) (X:ℝ) (w:ℂ):ℂ:=dslope (aC s X) 0 w*Complex.exp (w^2)
lemma dT (s:ℂ) (X:ℝ) {w:ℂ} (hw:w≠0):
    ai s X w=a8 s X w+riemannZeta s^2* (Complex.exp (w^2)/w):=by
  unfold ai a8
  rw [dslope_of_ne _ hw,slope_def_field]
  simp only [aC,add_zero,Complex.cpow_zero,mul_one,sub_zero]
  ring
lemma iY (s:ℂ) {X:ℝ} (hX:0<X) {w:ℂ} (hw:s+w≠1):
    DifferentiableAt ℂ (aC s X) w:=by
  have b1: (X:ℂ)≠0:=by exact_mod_cast hX.ne'
  have h1:DifferentiableAt ℂ (fun w=>riemannZeta (s+w)) w:=
    (differentiableAt_riemannZeta hw).comp w ((differentiableAt_const s).add differentiableAt_id)
  show DifferentiableAt ℂ (fun w=>riemannZeta (s+w)^2* (X:ℂ)^w) w
  exact (h1.pow 2).mul (differentiableAt_id.const_cpow (Or.inl b1))
lemma iQ (s:ℂ) {X:ℝ} (hX:0<X) (hs:s≠1) {w:ℂ} (hw:s+w≠1):
    DifferentiableAt ℂ (a8 s X) w:=by
  have hU:IsOpen {w:ℂ | s+w≠1}:=isOpen_ne_fun (by fun_prop) (by fun_prop)
  have h0: (0:ℂ)∈ {w:ℂ | s+w≠1}:=by simpa using hs
  have hg:DifferentiableOn ℂ (aC s X) {w:ℂ | s+w≠1}:=
    fun w hw=> (iY s hX hw).differentiableWithinAt
  have hd:=(differentiableOn_dslope (hU.mem_nhds h0)).2 hg
  have h1:=(hd w hw).differentiableAt (hU.mem_nhds hw)
  have h2:DifferentiableAt ℂ (fun w:ℂ=>Complex.exp (w^2)) w:=by fun_prop
  exact h1.mul h2
lemma dM (s:ℂ) {X:ℝ} (hX:0<X) {w:ℂ} (hw:1≤ |w.im|):
    ‖a8 s X w‖ ≤ (‖riemannZeta (s+w)‖ ^2*X^w.re+ ‖riemannZeta s‖ ^2)*
      Real.exp (w.re^2-w.im^2):=by
  have b3:w≠0:=by
    intro h;rw [h,Complex.zero_im,abs_zero] at hw;linarith
  have b2:1≤ ‖w‖ :=hw.trans (Complex.abs_im_le_norm w)
  unfold a8
  rw [dslope_of_ne _ b3,slope_def_field,sub_zero,norm_mul,norm_div,bu]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have b1: ‖aC s X w-aC s X 0‖ ≤
      ‖riemannZeta (s+w)‖ ^2*X^w.re+ ‖riemannZeta s‖ ^2:=by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    simp [aC,Complex.norm_cpow_eq_rpow_re_of_pos hX]
  calc ‖aC s X w-aC s X 0‖ / ‖w‖ ≤ ‖aC s X w-aC s X 0‖ /1:=
        div_le_div_of_nonneg_left (norm_nonneg _) one_pos b2
    _≤_:=by rw [div_one];exact b1
lemma ck {s:ℂ} {t X Mb C:ℝ} (ht:2≤t) (hX:0<X) {w:ℂ}
    (b2:-2≤w.re) (b3:w.re≤2) (b4:t-1≤ |w.im|)
    (hz: ‖riemannZeta (s+w)‖ ≤Mb) (c0: ‖riemannZeta s‖ ≤C*t^6):
    ‖a8 s X w‖ ≤ (Mb^2* (X^ (-2:ℝ)+X^ (2:ℝ))+C^2*t^12)*
      (Real.exp 4*Real.exp (-(t-1)^2)):=by
  have b1:1≤ |w.im| :=by linarith
  have h:=dM s hX b1
  have h1: ‖riemannZeta (s+w)‖ ^2*X^w.re≤Mb^2* (X^ (-2:ℝ)+X^ (2:ℝ)):=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 2) (du hX b2 b3)
      (Real.rpow_nonneg hX.le _) (sq_nonneg _)
  have h2: ‖riemannZeta s‖ ^2≤C^2*t^12:=by
    have :=pow_le_pow_left₀ (norm_nonneg _) c0 2
    calc _≤ (C*t^6)^2:=this
      _=_:=by ring
  have h3:Real.exp (w.re^2-w.im^2)≤Real.exp 4*Real.exp (-(t-1)^2):=by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : (t-1)^2≤w.im^2:=by
      have :=pow_le_pow_left₀ (by linarith : (0:ℝ)≤t-1) b4 2
      rwa [sq_abs] at this
    nlinarith
  calc ‖a8 s X w‖ ≤_:=h
    _≤ (Mb^2* (X^ (-2:ℝ)+X^ (2:ℝ))+C^2*t^12)*
        (Real.exp 4*Real.exp (-(t-1)^2)):=
      mul_le_mul (by linarith) h3 (Real.exp_pos _).le (by positivity)
lemma bT (sig:ℝ) (b1:sig≠1):
    ∃M:ℝ,0≤M∧∀y:ℝ, |y| ≤1→ ‖riemannZeta (sig+y*I)‖ ≤M:=by
  have hc:ContinuousOn (fun y:ℝ=>riemannZeta (sig+y*I)) (Set.Icc (-1) 1):=by
    intro y _
    apply ContinuousAt.continuousWithinAt
    have b2: (sig:ℂ)+y*I≠1:=by
      intro h;have :=congrArg Complex.re h;simp at this;exact b1 this
    exact (differentiableAt_riemannZeta b2).continuousAt.comp
      (f:=fun y:ℝ=> (sig:ℂ)+y*I) (by fun_prop)
  obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max M 0,le_max_right _ _,fun y hy=> (hM y ?_).trans (le_max_left _ _)⟩
  exact ⟨by linarith [neg_abs_le y],by linarith [le_abs_self y]⟩
lemma g6 {C:ℝ} (hC:0<C)
    (hg:∀z:ℂ,-3≤z.re→z.re≤4→1≤ |z.im| → ‖riemannZeta z‖ ≤C* |z.im| ^6)
    (sig:ℝ) (b3:sig≠1) (h1:-3≤ sig) (h2:sig≤4):
    ∃M:ℝ,0≤M∧∀y:ℝ, ‖riemannZeta (sig+y*I)‖ ≤M+C* |y| ^6:=by
  obtain ⟨M,b4,hM⟩:=bT sig b3
  refine ⟨M,b4,fun y=> ?_⟩
  have c0:0≤C* |y| ^6:=by positivity
  rcases le_or_gt |y| 1 with hy | hy
  · linarith [hM y hy]
  · have b2: ((sig:ℂ)+y*I).re=sig:=by simp
    have b1: ((sig:ℂ)+y*I).im=y:=by simp
    have :=hg (sig+y*I) (by rw [b2];exact h1) (by rw [b2];exact h2)
      (by rw [b1];exact hy.le)
    rw [b1] at this
    linarith
lemma j9 (s:ℂ) {X:ℝ} (hX:0<X) (w:ℂ):
    ‖ai s X w‖ = ‖riemannZeta (s+w)‖ ^2*X^w.re*Real.exp (w.re^2-w.im^2)/ ‖w‖ :=by
  unfold ai
  rw [norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_cpow_eq_rpow_re_of_pos hX,bu]
lemma fk {t X c:ℝ} (hX:0<X) (b2:c≠0) (b3:c≠1/2):
    Continuous (fun v:ℝ=>ai ((1/2:ℂ)+t*I) X (c+v*I)):=by
  have b1: (X:ℂ)≠0:=by exact_mod_cast hX.ne'
  rw [continuous_iff_continuousAt]
  intro v
  have hw: ((c:ℂ)+v*I)≠0:=by
    intro h;have :=congrArg Complex.re h;simp at this;exact b2 this
  have b4: (1/2:ℂ)+t*I+ (c+v*I)≠1:=by
    intro h;have :=congrArg Complex.re h;simp at this;apply b3;linarith
  unfold ai
  have hl:Continuous (fun v:ℝ=> (c:ℂ)+v*I):=by fun_prop
  apply ContinuousAt.div _ hl.continuousAt hw
  apply ContinuousAt.mul
  apply ContinuousAt.mul
  · apply ContinuousAt.pow
    exact (differentiableAt_riemannZeta b4).continuousAt.comp
      (f:=fun v:ℝ=> (1/2:ℂ)+t*I+ (c+v*I)) (by fun_prop)
  · exact ContinuousAt.const_cpow hl.continuousAt (Or.inl b1)
  · exact (Complex.continuous_exp.comp (hl.pow 2)).continuousAt
lemma bK {C:ℝ} (hC:0<C)
    (hg:∀z:ℂ,-3≤z.re→z.re≤4→1≤ |z.im| → ‖riemannZeta z‖ ≤C* |z.im| ^6)
    (t:ℝ) {X:ℝ} (hX:0<X) {c:ℝ} (hc:c=2∨c=-2):
    Integrable (fun v:ℝ=>ai ((1/2:ℂ)+t*I) X (c+v*I)):=by
  have es:c≠0:=by rcases hc with h | h<;>rw [h]<;>norm_num
  have b1:c≠1/2:=by rcases hc with h | h<;>rw [h]<;>norm_num
  have b3: |c| =2:=by rcases hc with h | h<;>rw [h]<;>norm_num
  obtain ⟨M,c0,hM⟩:=g6 hC hg (1/2+c) (by intro h;apply b1;linarith)
    (by rcases hc with h | h<;>rw [h]<;>norm_num) (by rcases hc with h | h<;>rw [h]<;>norm_num)
  have hint:Integrable (fun v:ℝ=> (X^c*Real.exp (c^2)/2)*
      ((M+720*C*Real.exp |t|)^2*Real.exp 2*Real.exp (-(1/2)*v^2))):=
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).const_mul
      ((M+720*C*Real.exp |t|)^2*Real.exp 2)).const_mul _
  refine hint.mono' (fk hX es b1).aestronglyMeasurable
    (Eventually.of_forall fun v=> ?_)
  have b2: ((c:ℂ)+v*I).re=c:=by simp
  have gn: ((c:ℂ)+v*I).im=v:=by simp
  have hz: ‖riemannZeta ((1/2:ℂ)+t*I+ (c+v*I))‖ ≤M+C* |t+v| ^6:=by
    have :=hM (t+v)
    have he: ((1/2+c:ℝ):ℂ)+ ((t+v:ℝ):ℂ)*I=(1/2:ℂ)+t*I+ (c+v*I):=by
      push_cast;ring
    rw [he] at this;exact this
  have h3:2≤ ‖(c:ℂ)+v*I‖ :=by
    have :=Complex.abs_re_le_norm ((c:ℂ)+v*I);rw [b2,b3] at this;exact this
  have h0:=iy M C t v c0 hC.le
  rw [j9 _ hX,b2,gn]
  have e3:0<X^c:=Real.rpow_pos_of_pos hX c
  have h4: ‖riemannZeta ((1/2:ℂ)+t*I+ (c+v*I))‖ ^2≤ (M+C* |t+v| ^6)^2:=
    pow_le_pow_left₀ (norm_nonneg _) hz 2
  have b4:Real.exp (c^2-v^2)=Real.exp (c^2)*Real.exp (-v^2):=by
    rw [←Real.exp_add];ring_nf
  rw [b4]
  calc ‖riemannZeta ((1/2:ℂ)+t*I+ (c+v*I))‖ ^2*X^c*
        (Real.exp (c^2)*Real.exp (-v^2))/ ‖(c:ℂ)+v*I‖
      ≤ (M+C* |t+v| ^6)^2*X^c* (Real.exp (c^2)*Real.exp (-v^2))/2:=by
        apply div_le_div₀ (by positivity) _ (by norm_num) h3
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 e3.le) (by positivity)
    _=(X^c*Real.exp (c^2)/2)* ((M+C* |t+v| ^6)^2*Real.exp (-v^2)):=by ring
    _≤ (X^c*Real.exp (c^2)/2)*
        ((M+720*C*Real.exp |t|)^2*Real.exp 2*Real.exp (-(1/2)*v^2)):=
        mul_le_mul_of_nonneg_left h0 (by positivity)
lemma bJ {c:ℝ} (hc:c≠0):
    Integrable (fun v:ℝ=>Complex.exp (((c:ℂ)+v*I)^2)/ ((c:ℂ)+v*I)):=by
  have hw:∀v:ℝ,(c:ℂ)+v*I≠0:=by
    intro v h;have :=congrArg Complex.re h;simp at this;exact hc this
  have hint:Integrable (fun v:ℝ=> (Real.exp (c^2)/ |c|)*Real.exp (-1*v^2)):=
    (integrable_exp_neg_mul_sq one_pos).const_mul _
  refine hint.mono' ?_ (Eventually.of_forall fun v=> ?_)
  · exact (Continuous.div (by fun_prop) (by fun_prop) hw).aestronglyMeasurable
  · have b1: ((c:ℂ)+v*I).re=c:=by simp
    have b3: ((c:ℂ)+v*I).im=v:=by simp
    rw [norm_div,bu,b1,b3]
    have hn: |c| ≤ ‖(c:ℂ)+v*I‖ :=by
      have :=Complex.abs_re_le_norm ((c:ℂ)+v*I);rwa [b1] at this
    have b2:0< |c| :=abs_pos.mpr hc
    calc Real.exp (c^2-v^2)/ ‖(c:ℂ)+v*I‖ ≤Real.exp (c^2-v^2)/ |c| :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le b2 hn
      _=_:=by rw [show c^2-v^2=c^2+ (-1*v^2) by ring,Real.exp_add];ring
lemma cT {C:ℝ} (hC:0<C)
    (hg:∀z:ℂ,-3≤z.re→z.re≤4→1≤ |z.im| → ‖riemannZeta z‖ ≤C* |z.im| ^6)
    (t:ℝ) {X:ℝ} (hX:0<X) {c:ℝ} (hc:c=2∨c=-2):
    Integrable (fun v:ℝ=>a8 ((1/2:ℂ)+t*I) X (c+v*I)):=by
  have b1:c≠0:=by rcases hc with h | h<;>rw [h]<;>norm_num
  refine ((bK hC hg t hX hc).sub ((bJ b1).const_mul
    (riemannZeta ((1/2:ℂ)+t*I)^2))).congr (Eventually.of_forall fun v=> ?_)
  have hw: (c:ℂ)+v*I≠0:=by
    intro h;have :=congrArg Complex.re h;simp at this;exact b1 this
  simp only [Pi.sub_apply]
  rw [dT _ X hw]
  ring
lemma gA {C:ℝ} (hC:0<C)
    (hg:∀z:ℂ,-3≤z.re→z.re≤4→1≤ |z.im| → ‖riemannZeta z‖ ≤C* |z.im| ^6)
    (t:ℝ) {X:ℝ} (hX:0<X):
    Tendsto (fun T:ℝ=>∫x in (-2:ℝ)..2,a8 ((1/2:ℂ)+t*I) X (x+T*I))
      (cocompact ℝ) (𝓝 0):=by
  have h5:0≤ ‖riemannZeta ((1/2:ℂ)+t*I)‖ ^2:=sq_nonneg _
  have hB:0≤X^ (-2:ℝ)+X^ (2:ℝ):=by positivity
  obtain ⟨Q,hE,hQ⟩:∃Q:ℝ,0≤Q∧Q=720*C*Real.exp |t| :=⟨_,by positivity,rfl⟩
  obtain ⟨K,hA,hK⟩:∃K:ℝ,0≤K∧K=(Q^2* (X^ (-2:ℝ)+X^ (2:ℝ))+
      ‖riemannZeta ((1/2:ℂ)+t*I)‖ ^2)*Real.exp 4*Real.exp 2:=⟨_,by positivity,rfl⟩
  have hl:∀T:ℝ, |t| +1≤ |T| →∀x:ℝ,-2≤x→x≤2→
      ‖a8 ((1/2:ℂ)+t*I) X (x+T*I)‖ ≤K*Real.exp (-(1/2)*T^2):=by
    intro T hT x ht b4
    have hn: ((x:ℂ)+T*I).re=x:=by simp
    have b3: ((x:ℂ)+T*I).im=T:=by simp
    have h0:1≤ |((x:ℂ)+T*I).im| :=by rw [b3];linarith [abs_nonneg t]
    have hb:=dM ((1/2:ℂ)+t*I) hX h0
    rw [hn,b3] at hb
    have hr:1≤ |t+T| :=by
      have h:=abs_add_le (t+T) (-t)
      rw [abs_neg,show t+T+-t=T by ring] at h
      linarith
    have b2: ((1/2:ℂ)+t*I+ ((x:ℂ)+T*I)).re=1/2+x:=by norm_num
    have b1: ((1/2:ℂ)+t*I+ ((x:ℂ)+T*I)).im=t+T:=by norm_num
    have hz:=hg _ (by rw [b2];linarith) (by rw [b2];linarith) (by rw [b1];exact hr)
    rw [b1] at hz
    have h6: |t+T| ^6≤720*Real.exp |t| *Real.exp |T| :=by
      have :=cd (abs_nonneg (t+T))
      have h2:Real.exp |t+T| ≤Real.exp |t| *Real.exp |T| :=by
        rw [←Real.exp_add];exact Real.exp_le_exp.mpr (abs_add_le t T)
      linarith
    have hv: ‖riemannZeta ((1/2:ℂ)+t*I+ ((x:ℂ)+T*I))‖ ≤Q*Real.exp |T| :=by
      have :=mul_le_mul_of_nonneg_left h6 hC.le
      rw [hQ];linarith
    have hu: ‖riemannZeta ((1/2:ℂ)+t*I+ ((x:ℂ)+T*I))‖ ^2≤
        Q^2*Real.exp (2* |T|):=by
      have :=pow_le_pow_left₀ (norm_nonneg _) hv 2
      have he:Real.exp (2* |T|)=Real.exp |T| ^2:=by rw [sq,←Real.exp_add];ring_nf
      rw [he]
      calc _≤ (Q*Real.exp |T|)^2:=this
        _=_:=by ring
    have h3:=du hX ht b4
    have gn:1≤Real.exp (2* |T|):=Real.one_le_exp (by positivity)
    have es: ‖riemannZeta ((1/2:ℂ)+t*I+ ((x:ℂ)+T*I))‖ ^2*X^x+
        ‖riemannZeta ((1/2:ℂ)+t*I)‖ ^2≤
        (Q^2* (X^ (-2:ℝ)+X^ (2:ℝ))+ ‖riemannZeta ((1/2:ℂ)+t*I)‖ ^2)*
          Real.exp (2* |T|):=by
      have h1: ‖riemannZeta ((1/2:ℂ)+t*I+ ((x:ℂ)+T*I))‖ ^2*X^x≤
          Q^2*Real.exp (2* |T|)* (X^ (-2:ℝ)+X^ (2:ℝ)):=
        mul_le_mul hu h3 (Real.rpow_nonneg hX.le _) (by positivity)
      linarith [mul_le_mul_of_nonneg_left gn h5]
    have hex:Real.exp (x^2-T^2)≤Real.exp 4*Real.exp (-T^2):=by
      have hF:x^2≤2^2:=sq_le_sq' (by linarith) b4
      rw [←Real.exp_add];apply Real.exp_le_exp.mpr;linarith
    have c0:Real.exp (2* |T|)*Real.exp (-T^2)≤Real.exp 2*Real.exp (-(1/2)*T^2):=by
      rw [←Real.exp_add,←Real.exp_add];apply Real.exp_le_exp.mpr
      linarith [sq_abs T,sq_nonneg (|T| -2)]
    calc _≤_:=hb
      _≤ ((Q^2* (X^ (-2:ℝ)+X^ (2:ℝ))+ ‖riemannZeta ((1/2:ℂ)+t*I)‖ ^2)*
            Real.exp (2* |T|))* (Real.exp 4*Real.exp (-T^2)):=
          mul_le_mul es hex (Real.exp_pos _).le (by positivity)
      _=(Q^2* (X^ (-2:ℝ)+X^ (2:ℝ))+ ‖riemannZeta ((1/2:ℂ)+t*I)‖ ^2)*
            Real.exp 4* (Real.exp (2* |T|)*Real.exp (-T^2)):=mul_mul_mul_comm _ _ _ _
      _≤ (Q^2* (X^ (-2:ℝ)+X^ (2:ℝ))+ ‖riemannZeta ((1/2:ℂ)+t*I)‖ ^2)*
            Real.exp 4* (Real.exp 2*Real.exp (-(1/2)*T^2)):=
          mul_le_mul_of_nonneg_left c0 (by positivity)
      _=K*Real.exp (-(1/2)*T^2):=by rw [hK,←mul_assoc]
  have hh:∀ᶠ T:ℝ in cocompact ℝ, |t| +1≤ ‖T‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop _)
  have e3:Tendsto (fun T:ℝ=>4*K*Real.exp (-(1/2)*T^2)) (cocompact ℝ) (𝓝 0):=by
    have h1:Tendsto (fun T:ℝ=>-(1/2)*T^2) (cocompact ℝ) atBot:=by
      have h2:Tendsto (fun T:ℝ=> ‖T‖ ^2* (1/2)) (cocompact ℝ) atTop:=
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).atTop_mul_const
          (by norm_num)
      refine (tendsto_neg_atTop_atBot.comp h2).congr (fun T=> ?_)
      simp only [Function.comp_apply,Real.norm_eq_abs,sq_abs]
      ring
    have :=(Real.tendsto_exp_atBot.comp h1).const_mul (4*K)
    rw [mul_zero] at this
    exact this
  refine squeeze_zero_norm' ?_ e3
  filter_upwards [hh] with T hT
  rw [Real.norm_eq_abs] at hT
  have h4: |(2:ℝ)- (-2)| =4:=by norm_num
  have :=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(-2:ℝ)) (b:=2)
    (f:=fun x:ℝ=>a8 ((1/2:ℂ)+t*I) X (x+T*I))
    (C:=K*Real.exp (-(1/2)*T^2)) (fun x hx=>by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      exact hl T hT x hx.1.le hx.2)
  rw [h4] at this
  linarith
theorem gw (f:ℂ→ℂ) (p a b:ℝ) (hb:b<p) (ha:p<a)
    (b4:∀w:ℂ,w.im≠p→DifferentiableAt ℂ f w)
    (hR:Integrable (fun v:ℝ=>f ((2:ℝ)+v*I)))
    (hL:Integrable (fun v:ℝ=>f ((-2:ℝ)+v*I)))
    (h0:Tendsto (fun T:ℝ=>∫x in (-2:ℝ)..2,f (x+T*I)) atTop (𝓝 0))
    (e3:Tendsto (fun T:ℝ=>∫x in (-2:ℝ)..2,f (x+T*I)) atBot (𝓝 0)):
    I* ((∫v:ℝ,f ((2:ℝ)+v*I))-∫v:ℝ,f ((-2:ℝ)+v*I))=
      (∫x in (-2:ℝ)..2,f (x+b*I))- (∫x in (-2:ℝ)..2,f (x+a*I))+
        I*∫y in b..a,(f ((2:ℝ)+y*I)-f ((-2:ℝ)+y*I)):=by
  obtain ⟨D,hD⟩:∃D:ℝ→ℂ,D=fun y:ℝ=>f ((2:ℝ)+y*I)-f ((-2:ℝ)+y*I):=⟨_,rfl⟩
  have b1:Integrable D:=by rw [hD];exact hR.sub hL
  have b2:∀y0 y1:ℝ,y0≤y1→ (y1<p∨p<y0)→
      I*∫y in y0..y1,D y=
        (∫x in (-2:ℝ)..2,f (x+y1*I))-∫x in (-2:ℝ)..2,f (x+y0*I):=by
    intro y0 y1 hy hp
    have hC:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨-2,y0⟩ ⟨2,y1⟩
      (by
        intro w hw
        have h2:w.im∈Set.uIcc y0 y1:=hw.2
        rw [Set.uIcc_of_le hy] at h2
        apply (b4 w _).differentiableWithinAt
        rcases hp with hp | hp
        · exact ne_of_lt (by linarith [h2.2])
        · exact ne_of_gt (by linarith [h2.1]))
    dsimp only at hC
    have h4:IntervalIntegrable (fun y:ℝ=>f ((2:ℝ)+y*I)) volume y0 y1:=
      hR.intervalIntegrable
    have h3:IntervalIntegrable (fun y:ℝ=>f ((-2:ℝ)+y*I)) volume y0 y1:=
      hL.intervalIntegrable
    rw [hD,intervalIntegral.integral_sub h4 h3]
    rw [smul_eq_mul,smul_eq_mul] at hC
    linear_combination hC
  have h5:I*∫y in Set.Ioi a,D y=-(∫x in (-2:ℝ)..2,f (x+a*I)):=by
    have h1:Tendsto (fun T:ℝ=>I*∫y in a..T,D y) atTop
        (𝓝 (I*∫y in Set.Ioi a,D y)):=
      (intervalIntegral_tendsto_integral_Ioi a b1.integrableOn tendsto_id).const_mul I
    have h2:Tendsto (fun T:ℝ=>I*∫y in a..T,D y) atTop
        (𝓝 (0-∫x in (-2:ℝ)..2,f (x+a*I))):=by
      refine (h0.sub_const _).congr' ?_
      filter_upwards [eventually_ge_atTop a] with T hT
      exact (b2 a T hT (Or.inr ha)).symm
    rw [tendsto_nhds_unique h1 h2,zero_sub]
  have c0:I*∫y in Set.Iic b,D y=∫x in (-2:ℝ)..2,f (x+b*I):=by
    have h1:Tendsto (fun T:ℝ=>I*∫y in T..b,D y) atBot
        (𝓝 (I*∫y in Set.Iic b,D y)):=
      (intervalIntegral_tendsto_integral_Iic b b1.integrableOn tendsto_id).const_mul I
    have h2:Tendsto (fun T:ℝ=>I*∫y in T..b,D y) atBot
        (𝓝 ((∫x in (-2:ℝ)..2,f (x+b*I))-0)):=by
      refine (e3.const_sub _).congr' ?_
      filter_upwards [eventually_le_atBot b] with T hT
      exact (b2 T b hT (Or.inl hb)).symm
    rw [tendsto_nhds_unique h1 h2,sub_zero]
  have b3:∫v:ℝ,D v=
      (∫y in Set.Iic b,D y)+ (∫y in b..a,D y)+∫y in Set.Ioi a,D y:=by
    rw [←intervalIntegral.integral_Iic_add_Ioi b1.integrableOn b1.integrableOn (b:=a),
      ←intervalIntegral.integral_Iic_sub_Iic b1.integrableOn b1.integrableOn (a:=b) (b:=a)]
    ring
  have gn: (∫v:ℝ,f ((2:ℝ)+v*I))-∫v:ℝ,f ((-2:ℝ)+v*I)=∫v:ℝ,D v:=by
    rw [hD];exact (integral_sub hR hL).symm
  have es: (∫y in b..a,(f ((2:ℝ)+y*I)-f ((-2:ℝ)+y*I)))=∫y in b..a,D y:=by
    rw [hD]
  rw [gn,b3,es,mul_add,mul_add,h5,c0]
  ring
end aG
namespace aG
open Filter Topology Set
lemma iL {Mb C t P:ℝ} (ht:10≤t) (b1:0≤P):
    2* ((Mb^2*P+C^2*t^12)* (Real.exp 4*Real.exp (-(t-1)^2)))≤
      2* (Mb^2+C^2)*Real.exp 4*2949120* (P+1)*Real.exp (-t^2/4):=by
  have b3:1≤t^12:=one_le_pow₀ (by linarith)
  have hA:Mb^2*P+C^2*t^12≤ (Mb^2+C^2)* (P+1)*t^12:=by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg Mb) b1) (sub_nonneg.2 b3),
      mul_nonneg (sq_nonneg Mb) (by linarith : (0:ℝ)≤t^12),
      mul_nonneg (mul_nonneg (sq_nonneg C) b1) (by linarith : (0:ℝ)≤t^12)]
  have b2:=iN ht
  have hE:0≤Real.exp 4*Real.exp (-(t-1)^2):=by positivity
  have hK:0≤2* (Mb^2+C^2)*Real.exp 4* (P+1):=by positivity
  calc 2* ((Mb^2*P+C^2*t^12)* (Real.exp 4*Real.exp (-(t-1)^2)))
      ≤2* (((Mb^2+C^2)* (P+1)*t^12)* (Real.exp 4*Real.exp (-(t-1)^2))):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hE) (by norm_num)
    _=2* (Mb^2+C^2)*Real.exp 4* (P+1)* (t^12*Real.exp (-(t-1)^2)):=by
        ring
    _≤2* (Mb^2+C^2)*Real.exp 4* (P+1)* (2949120*Real.exp (-t^2/4)):=
        mul_le_mul_of_nonneg_left b2 hK
    _=_:=by ring
theorem j7
    (hA:∃C:ℝ,0<C∧∀z:ℂ,-3≤z.re→z.re≤4→1≤ |z.im| →
      ‖riemannZeta z‖ ≤C* |z.im| ^6):
    ∃K:ℝ,0<K∧∀t:ℝ,10≤t→∀X:ℝ,0<X→
      Integrable (fun v:ℝ=>ai ((1/2:ℂ)+t*I) X ((2:ℝ)+v*I))∧
      Integrable (fun v:ℝ=>ai ((1/2:ℂ)+t*I) X ((-2:ℝ)+v*I))∧
      ‖(1/ (2*π:ℂ))* ((∫v:ℝ,ai ((1/2:ℂ)+t*I) X ((2:ℝ)+v*I))-
          ∫v:ℝ,ai ((1/2:ℂ)+t*I) X ((-2:ℝ)+v*I))-
          riemannZeta ((1/2:ℂ)+t*I)^2‖ ≤
        K* (X⁻¹^2+X^2+1)*Real.exp (-t^2/4):=by
  obtain ⟨C,hC,hg⟩:=hA
  obtain ⟨MR,js,jo⟩:=bT (1/2+2) (by norm_num)
  obtain ⟨ML,jr,jn⟩:=bT (1/2+-2) (by norm_num)
  have jt:0≤C+MR+ML:=by positivity
  refine ⟨2* ((C+MR+ML)^2+C^2)*Real.exp 4*2949120,by positivity,
    fun t ht X hX=> ?_⟩
  have jm:=bK hC hg t hX (c:=2) (Or.inl rfl)
  have jl:=bK hC hg t hX (c:=-2) (Or.inr rfl)
  refine ⟨jm,jl, ?_⟩
  have hr:=cT hC hg t hX (c:=2) (Or.inl rfl)
  have hl:=cT hC hg t hX (c:=-2) (Or.inr rfl)
  have ih:=bJ (c:=2) (by norm_num)
  have hZ:=bJ (c:=-2) (by norm_num)
  have gn:=gA hC hg t hX
  set s:ℂ:=(1/2:ℂ)+t*I with hs
  have b4:s.re=1/2:=by rw [hs];norm_num
  have b1:s.im=t:=by rw [hs];simp
  have jq:s≠1:=by
    intro h;have :=congrArg Complex.im h;rw [b1] at this;simp at this;linarith
  have h0:∀c:ℝ,c≠0→Integrable (fun v:ℝ=>a8 s X (c+v*I))→
      Integrable (fun v:ℝ=>Complex.exp (((c:ℂ)+v*I)^2)/ ((c:ℂ)+v*I))→
      ∫v:ℝ,ai s X (c+v*I)=(∫v:ℝ,a8 s X (c+v*I))+
        riemannZeta s^2*∫v:ℝ,Complex.exp (((c:ℂ)+v*I)^2)/ ((c:ℂ)+v*I):=by
    intro c hc hH hE
    rw [←integral_const_mul,←integral_add hH (hE.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun v=> ?_)
    have hw: (c:ℂ)+v*I≠0:=by
      intro h;have :=congrArg Complex.re h;simp at this;exact hc this
    exact dT s X hw
  have hU:=h0 2 (by norm_num) hr ih
  have hS:=h0 (-2) (by norm_num) hl hZ
  have hj:=ig (c:=2) (c':=-2) (by norm_num) (by norm_num) 0
  simp only [Complex.ofReal_zero,mul_zero,sub_zero] at hj
  have hM:∀w:ℂ,w.im≠-t→DifferentiableAt ℂ (a8 s X) w:=by
    intro w hw
    apply iQ s hX jq
    intro h;have :=congrArg Complex.im h;rw [Complex.add_im,b1] at this;simp at this
    apply hw;linarith
  have hK:=gw (a8 s X) (-t) (-t+1) (-t-1) (by linarith) (by linarith)
    hM hr hl (gn.mono_left atTop_le_cocompact) (gn.mono_left atBot_le_cocompact)
  have es: ‖riemannZeta s‖ ≤C*t^6:=by
    have :=hg s (by rw [b4];norm_num) (by rw [b4];norm_num)
      (by rw [b1,abs_of_pos (by linarith)];linarith)
    rwa [b1,abs_of_pos (by linarith : (0:ℝ)<t)] at this
  obtain ⟨B,hB⟩:∃B:ℝ,B=((C+MR+ML)^2* (X^ (-2:ℝ)+X^ (2:ℝ))+C^2*t^12)*
      (Real.exp 4*Real.exp (-(t-1)^2)):=⟨_,rfl⟩
  have jw:0≤B:=by rw [hB];positivity
  have h3:∀y:ℝ,(y=-t+1∨y=-t-1)→
      ‖∫x in (-2:ℝ)..2,a8 s X (x+y*I)‖ ≤B*4:=by
    intro y hy
    have h4: |(2:ℝ)- (-2)| =4:=by norm_num
    rw [←h4]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have c0: ((x:ℂ)+y*I).re=x:=by simp
    have h5: ((x:ℂ)+y*I).im=y:=by simp
    have hh: (s+ ((x:ℂ)+y*I)).re=1/2+x:=by rw [Complex.add_re,b4,c0]
    have h6: (s+ ((x:ℂ)+y*I)).im=t+y:=by rw [Complex.add_im,b1,h5]
    have hu: |t+y| =1:=by
      rcases hy with h | h
      · rw [h,show t+ (-t+1)=(1:ℝ) by ring];norm_num
      · rw [h,show t+ (-t-1)=(-1:ℝ) by ring];norm_num
    have hz: ‖riemannZeta (s+ ((x:ℂ)+y*I))‖ ≤C+MR+ML:=by
      have :=hg _ (by rw [hh];linarith [hx.1]) (by rw [hh];linarith [hx.2])
        (by rw [h6,hu])
      rw [h6,hu,one_pow,mul_one] at this
      linarith
    have b3:t-1≤ |y| :=by
      rcases hy with h | h
      · rw [h,abs_of_neg (by linarith)];linarith
      · rw [h,abs_of_neg (by linarith)];linarith
    rw [hB]
    exact ck (by linarith) hX (by rw [c0];linarith [hx.1]) (by rw [c0];linarith [hx.2])
      (by rw [h5];exact b3) hz es
  have hN:∀y∈Set.uIoc (-t-1) (-t+1),
      ‖a8 s X ((2:ℝ)+y*I)-a8 s X ((-2:ℝ)+y*I)‖ ≤2*B:=by
    intro y hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hv: |t+y| ≤1:=abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have b3:t-1≤ |y| :=by rw [abs_of_neg (by linarith [hy.2])];linarith [hy.2]
    have hR: ‖a8 s X ((2:ℝ)+y*I)‖ ≤B:=by
      have he:s+ (((2:ℝ):ℂ)+y*I)=((1/2+2:ℝ):ℂ)+ ((t+y:ℝ):ℂ)*I:=by
        rw [hs];push_cast;ring
      have hz: ‖riemannZeta (s+ (((2:ℝ):ℂ)+y*I))‖ ≤C+MR+ML:=by
        rw [he];linarith [jo (t+y) hv]
      have b2: (((2:ℝ):ℂ)+y*I).re=2:=by simp
      have e3: (((2:ℝ):ℂ)+y*I).im=y:=by simp
      rw [hB]
      exact ck (by linarith) hX (by rw [b2];norm_num) (by rw [b2])
        (by rw [e3];exact b3) hz es
    have hL: ‖a8 s X ((-2:ℝ)+y*I)‖ ≤B:=by
      have he:s+ (((-2:ℝ):ℂ)+y*I)=((1/2+-2:ℝ):ℂ)+ ((t+y:ℝ):ℂ)*I:=by
        rw [hs];push_cast;ring
      have hz: ‖riemannZeta (s+ (((-2:ℝ):ℂ)+y*I))‖ ≤C+MR+ML:=by
        rw [he];linarith [jn (t+y) hv]
      have b2: (((-2:ℝ):ℂ)+y*I).re=-2:=by simp
      have e3: (((-2:ℝ):ℂ)+y*I).im=y:=by simp
      rw [hB]
      exact ck (by linarith) hX (by rw [b2]) (by rw [b2];norm_num)
        (by rw [e3];exact b3) hz es
    calc _≤ ‖a8 s X ((2:ℝ)+y*I)‖ + ‖a8 s X ((-2:ℝ)+y*I)‖ :=norm_sub_le _ _
      _≤B+B:=add_le_add hR hL
      _=2*B:=by ring
  have ju:‖∫y in (-t-1)..(-t+1),
      (a8 s X ((2:ℝ)+y*I)-a8 s X ((-2:ℝ)+y*I))‖ ≤2*B*2:=by
    have :=intervalIntegral.norm_integral_le_of_norm_le_const hN
    rwa [show |(-t+1)- (-t-1)| =2 by
      rw [show (-t+1)- (-t-1)=(2:ℝ) by ring];norm_num] at this
  have hF: ‖(∫v:ℝ,a8 s X ((2:ℝ)+v*I))-∫v:ℝ,a8 s X ((-2:ℝ)+v*I)‖ ≤
      12*B:=by
    have h1: ‖(∫v:ℝ,a8 s X ((2:ℝ)+v*I))-∫v:ℝ,a8 s X ((-2:ℝ)+v*I)‖ =
        ‖I* ((∫v:ℝ,a8 s X ((2:ℝ)+v*I))-∫v:ℝ,a8 s X ((-2:ℝ)+v*I))‖ :=by
      rw [norm_mul,Complex.norm_I,one_mul]
    rw [h1,hK]
    have hb:=h3 (-t-1) (Or.inr rfl)
    have ha:=h3 (-t+1) (Or.inl rfl)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul]
    have jv:=norm_sub_le (∫x in (-2:ℝ)..2,a8 s X (x+ ((-t-1:ℝ):ℂ)*I))
      (∫x in (-2:ℝ)..2,a8 s X (x+ ((-t+1:ℝ):ℂ)*I))
    linarith
  have hπ: (π:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hV: (1/ (2*π:ℂ))* ((∫v:ℝ,ai s X ((2:ℝ)+v*I))-
        ∫v:ℝ,ai s X ((-2:ℝ)+v*I))-riemannZeta s^2=
      (1/ (2*π:ℂ))* ((∫v:ℝ,a8 s X ((2:ℝ)+v*I))-
        ∫v:ℝ,a8 s X ((-2:ℝ)+v*I)):=by
    rw [hU,hS]
    have hY:=eq_add_of_sub_eq hj
    rw [hY]
    have hQ: (1/ (2*π:ℂ))* (2*π)=1:=by field_simp
    linear_combination riemannZeta s^2*hQ
  rw [hV]
  have hn: ‖(1/ (2*π:ℂ))‖ =1/ (2*π):=by
    rw [show (1/ (2*π:ℂ))=((1/ (2*π):ℝ):ℂ) by push_cast;ring,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [norm_mul,hn]
  have hJ:1/ (2*π)* ‖(∫v:ℝ,a8 s X ((2:ℝ)+v*I))-
      ∫v:ℝ,a8 s X ((-2:ℝ)+v*I)‖ ≤2*B:=by
    have h1:=mul_le_mul_of_nonneg_left hF (by positivity : (0:ℝ)≤1/ (2*π))
    have h2:1/ (2*π)* (12*B)≤2*B:=by
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    linarith
  refine hJ.trans ?_
  have hP:X^ (-2:ℝ)+X^ (2:ℝ)=X⁻¹^2+X^2:=by
    rw [Real.rpow_neg hX.le,Real.rpow_two,inv_pow]
  rw [hB,hP]
  exact iL ht (by positivity)
theorem fy
    (b1:∃C:ℝ,0<C∧∀z:ℂ,-3≤z.re→z.re≤4→1≤ |z.im| →
      ‖riemannZeta z‖ ≤C* |z.im| ^6):
    ∃K:ℝ,0<K∧∀t:ℝ,10≤t→∀X:ℝ,0<X→
      Integrable (fun v:ℝ=>riemannZeta ((1/2:ℂ)+t*I+ (2+v*I))^2*
        (X:ℂ)^ (2+v*I)*Complex.exp ((2+v*I)^2)/ (2+v*I))∧
      Integrable (fun v:ℝ=>riemannZeta ((1/2:ℂ)+t*I+ (-2+v*I))^2*
        (X:ℂ)^ (-2+v*I)*Complex.exp ((-2+v*I)^2)/ (-2+v*I))∧
      ‖(1/ (2*π:ℂ))*
          ((∫v:ℝ,riemannZeta ((1/2:ℂ)+t*I+ (2+v*I))^2*
              (X:ℂ)^ (2+v*I)*Complex.exp ((2+v*I)^2)/ (2+v*I))-
            ∫v:ℝ,riemannZeta ((1/2:ℂ)+t*I+ (-2+v*I))^2*
              (X:ℂ)^ (-2+v*I)*Complex.exp ((-2+v*I)^2)/ (-2+v*I))-
          riemannZeta ((1/2:ℂ)+t*I)^2‖ ≤
        K* (X⁻¹^2+X^2+1)*Real.exp (-t^2/4):=by
  obtain ⟨K,hK,h⟩:=j7 b1
  refine ⟨K,hK,fun t ht X hX=> ?_⟩
  have :=h t ht X hX
  simpa only [ai,Complex.ofReal_ofNat,Complex.ofReal_neg] using this
lemma i7 {z:ℂ} (hz:1<z.re):
    riemannZeta z^2=∑' n:ℕ,(ArithmeticFunction.sigma 0 n:ℂ)* (n:ℂ)^ (-z):=by
  have hs:LSeriesSummable (fun n=> ((ArithmeticFunction.zeta n:ℕ):ℂ)) z:=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz
  have b1:LSeries.convolution (fun n=> ((ArithmeticFunction.zeta n:ℕ):ℂ))
      (fun n=> ((ArithmeticFunction.zeta n:ℕ):ℂ))=
      fun n=> ((ArithmeticFunction.sigma 0 n:ℕ):ℂ):=by
    have h1: (fun n=> ((ArithmeticFunction.zeta n:ℕ):ℂ))=
        ⇑((ArithmeticFunction.zeta:ArithmeticFunction ℕ):ArithmeticFunction ℂ):=by
      funext n;exact ArithmeticFunction.natCoe_apply.symm
    have h2: (ArithmeticFunction.sigma 0:ArithmeticFunction ℕ)=
        ArithmeticFunction.zeta*ArithmeticFunction.zeta:=by
      rw [←ArithmeticFunction.zeta_mul_pow_eq_sigma,ArithmeticFunction.pow_zero_eq_zeta]
    rw [h1,ArithmeticFunction.coe_mul,←ArithmeticFunction.natCoe_mul,←h2]
    funext n
    exact ArithmeticFunction.natCoe_apply
  rw [←ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz,sq,←LSeries_convolution' hs hs,b1]
  unfold LSeries
  refine tsum_congr fun n=> ?_
  rw [LSeries.term_def₀ (by simp)]
noncomputable def b6 (y:ℝ):ℝ:=
  (1/ (2*Real.sqrt π))*∫u in Set.Ioi 0,Real.exp (-(Real.log y+u)^2/4)
theorem j8 (t:ℝ) {X:ℝ} (hX:0<X):
    (1/ (2*π:ℂ))*∫v:ℝ,ai ((1/2:ℂ)+t*I) X ((2:ℝ)+v*I)=
      ∑' n:ℕ,(ArithmeticFunction.sigma 0 n:ℂ)* (n:ℂ)^ (-((1/2:ℂ)+t*I))*
        (b6 (n/X):ℂ):=by
  set s:ℂ:=(1/2:ℂ)+t*I with hs
  have e3: (X:ℂ)≠0:=by exact_mod_cast hX.ne'
  have hJ:∀v:ℝ,(((2:ℝ):ℂ)+v*I)≠0:=by
    intro v h;have :=congrArg Complex.re h;simp at this
  have b3:∀v:ℝ,(s+ (((2:ℝ):ℂ)+v*I)).re=5/2:=by intro v;rw [hs];norm_num
  obtain ⟨φ,b2⟩:∃φ:ℝ→ℂ,φ=fun v:ℝ=> (X:ℂ)^ (((2:ℝ):ℂ)+v*I)*
      Complex.exp ((((2:ℝ):ℂ)+v*I)^2)/ (((2:ℝ):ℂ)+v*I):=⟨_,rfl⟩
  have c0:Continuous φ:=by
    have hl:Continuous (fun v:ℝ=> ((2:ℝ):ℂ)+v*I):=by fun_prop
    rw [b2]
    exact ((hl.const_cpow (Or.inl e3)).mul (Complex.continuous_exp.comp (hl.pow 2))).div hl hJ
  have hh:∀v:ℝ, ‖φ v‖ ≤ (X^ (2:ℝ)*Real.exp 4/2)*Real.exp (-1*v^2):=by
    intro v
    rw [b2]
    simp only
    rw [norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hX,bu]
    have hr: (((2:ℝ):ℂ)+v*I).re=2:=by simp
    have hi: (((2:ℝ):ℂ)+v*I).im=v:=by simp
    rw [hr,hi]
    have hn:2≤ ‖((2:ℝ):ℂ)+v*I‖ :=by
      have :=Complex.abs_re_le_norm (((2:ℝ):ℂ)+v*I);rw [hr,abs_two] at this;exact this
    have hM:0<X^ (2:ℝ):=Real.rpow_pos_of_pos hX _
    calc X^ (2:ℝ)*Real.exp (2^2-v^2)/ ‖((2:ℝ):ℂ)+v*I‖
        ≤X^ (2:ℝ)*Real.exp (2^2-v^2)/2:=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hn
      _=_:=by rw [show (2:ℝ)^2-v^2=4+ (-1*v^2) by ring,Real.exp_add];ring
  have h6:Integrable φ:=
    ((integrable_exp_neg_mul_sq one_pos).const_mul (X^ (2:ℝ)*Real.exp 4/2)).mono'
      c0.aestronglyMeasurable (Eventually.of_forall hh)
  obtain ⟨fn,b1⟩:∃fn:ℕ→ℝ→ℂ,fn=fun (n:ℕ) (v:ℝ)=> (ArithmeticFunction.sigma 0 n:ℂ)*
      (n:ℂ)^ (-(s+ (((2:ℝ):ℂ)+v*I)))*φ v:=⟨_,rfl⟩
  have hB:∀v:ℝ,ai s X (((2:ℝ):ℂ)+v*I)=∑' n,fn n v:=by
    intro v
    have h1:1< (s+ (((2:ℝ):ℂ)+v*I)).re:=by rw [b3];norm_num
    have :ai s X (((2:ℝ):ℂ)+v*I)=riemannZeta (s+ (((2:ℝ):ℂ)+v*I))^2*φ v:=by
      simp only [ai,b2];ring
    rw [this,i7 h1,←tsum_mul_right,b1]
  have b4:∀n:ℕ,∀v:ℝ, ‖fn n v‖ =
      ((ArithmeticFunction.sigma 0 n:ℝ)* (n:ℝ)^ (-(5/2):ℝ))* ‖φ v‖ :=by
    intro n v
    simp only [b1]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [norm_mul,norm_mul,Complex.norm_natCast_cpow_of_pos hn,Complex.neg_re,b3 v,
        Complex.norm_natCast]
  have hu:∀n:ℕ,Continuous (fn n):=by
    intro n
    rw [b1]
    simp only
    have hl:Continuous (fun v:ℝ=>-(s+ (((2:ℝ):ℂ)+v*I))):=by fun_prop
    refine (continuous_const.mul (hl.const_cpow (Or.inr fun v=> ?_))).mul c0
    intro h;have :=congrArg Complex.re h;rw [Complex.neg_re,b3 v] at this;norm_num at this
  have hv:∀n,Integrable (fn n):=fun n=>
    (h6.norm.const_mul ((ArithmeticFunction.sigma 0 n:ℝ)* (n:ℝ)^ (-(5/2):ℝ))).mono'
      (hu n).aestronglyMeasurable (Eventually.of_forall fun v=>le_of_eq (b4 n v))
  have h0:Summable (fun n:ℕ=> (ArithmeticFunction.sigma 0 n:ℝ)*
      (n:ℝ)^ (-(5/2):ℝ)):=by
    refine Summable.of_nonneg_of_le (fun n=>by positivity) (fun n=> ?_)
      (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2):ℝ)< -1))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ArithmeticFunction.map_zero,Nat.cast_zero,zero_mul]
      positivity
    · have h1: (ArithmeticFunction.sigma 0 n:ℝ)≤n:=by
        have :=Nat.card_divisors_le_self n
        rw [←ArithmeticFunction.sigma_zero_apply] at this
        exact_mod_cast this
      have hz: (0:ℝ)<n:=by exact_mod_cast hn
      rw [show (-(3/2):ℝ)=1+ (-(5/2)) by norm_num,Real.rpow_add hz,Real.rpow_one]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have gn:Summable (fun n=>∫v, ‖fn n v‖):=by
    have : (fun n=>∫v, ‖fn n v‖)=fun n=> ((ArithmeticFunction.sigma 0 n:ℝ)*
        (n:ℝ)^ (-(5/2):ℝ))*∫v, ‖φ v‖ :=by
      funext n;simp_rw [b4 n];exact integral_const_mul _ _
    rw [this];exact h0.mul_right _
  have h3:∫v,∑' n,fn n v=∑' n,∫v,fn n v:=
    (integral_tsum_of_summable_integral_norm hv gn).symm
  have hF: (1/ (2*π:ℂ))* (Real.sqrt π:ℂ)=((1/ (2*Real.sqrt π):ℝ):ℂ):=by
    have hE:Real.sqrt π≠0:=(Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hK: (Real.sqrt π:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hE
    have hH: (π:ℂ)=(Real.sqrt π:ℂ)* (Real.sqrt π:ℂ):=by
      rw [←Complex.ofReal_mul,Real.mul_self_sqrt Real.pi_pos.le]
    rw [hH];push_cast;field_simp
  have h4:∀n:ℕ,(1/ (2*π:ℂ))*∫v,fn n v=
      (ArithmeticFunction.sigma 0 n:ℂ)* (n:ℂ)^ (-s)* (b6 (n/X):ℂ):=by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [b1]
    · have es: (n:ℂ)≠0:=by exact_mod_cast hn.ne'
      have hA: (n:ℝ)≠0:=by exact_mod_cast hn.ne'
      obtain ⟨Lg,hL⟩:∃Lg:ℝ,Lg=Real.log ((n:ℝ)/X):=⟨_,rfl⟩
      have ht: (Lg:ℂ)=(Real.log n:ℂ)- (Real.log X:ℂ):=by
        rw [hL,Real.log_div hA hX.ne'];push_cast;ring
      have h5:∀v:ℝ,fn n v=((ArithmeticFunction.sigma 0 n:ℂ)* (n:ℂ)^ (-s))*
          (Complex.exp ((((2:ℝ):ℂ)+v*I)^2- (((2:ℝ):ℂ)+v*I)*Lg)/
            (((2:ℝ):ℂ)+v*I)):=by
        intro v
        simp only [b1,b2]
        rw [ht,neg_add,Complex.cpow_add _ _ es,
          Complex.cpow_def_of_ne_zero es (-(((2:ℝ):ℂ)+v*I)),
          Complex.cpow_def_of_ne_zero e3,←Complex.natCast_log,←Complex.ofReal_log hX.le]
        rw [show (((2:ℝ):ℂ)+v*I)^2- (((2:ℝ):ℂ)+v*I)*
            ((Real.log n:ℂ)- (Real.log X:ℂ))=
            (Real.log n:ℂ)* (-(((2:ℝ):ℂ)+v*I))+
              ((Real.log X:ℂ)* (((2:ℝ):ℂ)+v*I)+ (((2:ℝ):ℂ)+v*I)^2) by ring]
        rw [Complex.exp_add,Complex.exp_add]
        ring
      have hC:∫u in Set.Ioi (0:ℝ),Complex.exp (-((Lg+u:ℝ):ℂ)^2/4)=
          ((∫u in Set.Ioi (0:ℝ),Real.exp (-(Lg+u)^2/4):ℝ):ℂ):=by
        rw [←integral_complex_ofReal]
        refine integral_congr_ae (Eventually.of_forall fun u=> ?_)
        simp only
        push_cast
        try ring_nf
      calc (1/ (2*π:ℂ))*∫v,fn n v
          =(1/ (2*π:ℂ))* (((ArithmeticFunction.sigma 0 n:ℂ)* (n:ℂ)^ (-s))*
              ∫v:ℝ,Complex.exp ((((2:ℝ):ℂ)+v*I)^2- (((2:ℝ):ℂ)+v*I)*Lg)/
                (((2:ℝ):ℂ)+v*I)):=by
            simp_rw [h5];rw [integral_const_mul]
        _=(1/ (2*π:ℂ))* (((ArithmeticFunction.sigma 0 n:ℂ)* (n:ℂ)^ (-s))*
              ((Real.sqrt π:ℂ)*∫u:ℝ in Set.Ioi 0,
                Complex.exp (-((Lg+u:ℝ):ℂ)^2/4))):=by
            rw [dD (by norm_num : (0:ℝ)<2) Lg]
        _=((ArithmeticFunction.sigma 0 n:ℂ)* (n:ℂ)^ (-s))*
              (((1/ (2*π:ℂ))* (Real.sqrt π:ℂ))*
                ∫u:ℝ in Set.Ioi 0,Complex.exp (-((Lg+u:ℝ):ℂ)^2/4)):=by ring
        _=_:=by
            rw [hF,hC,b6,←hL]
            push_cast
            ring
  calc (1/ (2*π:ℂ))*∫v:ℝ,ai s X (((2:ℝ):ℂ)+v*I)
      =(1/ (2*π:ℂ))*∫v:ℝ,∑' n,fn n v:=by simp_rw [hB]
    _=(1/ (2*π:ℂ))*∑' n,∫v:ℝ,fn n v:=by rw [h3]
    _=∑' n,(1/ (2*π:ℂ))*∫v:ℝ,fn n v:=by rw [tsum_mul_left]
    _=_:=tsum_congr h4
theorem gy (t:ℝ) {X:ℝ} (hX:0<X):
    (1/ (2*π:ℂ))*∫v:ℝ,riemannZeta ((1/2:ℂ)+t*I+ (2+v*I))^2*
        (X:ℂ)^ (2+v*I)*Complex.exp ((2+v*I)^2)/ (2+v*I)=
      ∑' n:ℕ,(ArithmeticFunction.sigma 0 n:ℂ)* (n:ℂ)^ (-((1/2:ℂ)+t*I))*
        (b6 (n/X):ℂ):=by
  have h:=j8 t hX
  simpa only [ai,Complex.ofReal_ofNat] using h
end aG
end AFEComponents
namespace dS
open Complex Filter Real Asymptotics MeasureTheory Set Topology
noncomputable def DV (t:ℝ):ℂ:=∑' n:ℕ,(C1.V (2*π*n/t):ℂ)*C1.a n t
lemma fu (n:ℕ) (z:ℂ):star ((n:ℂ)^z)=(n:ℂ)^ (star z):=by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hz:z=0
    · simp [hz]
    · have b1:star z≠0:=by rwa [ne_eq,star_eq_zero]
      rw [Nat.cast_zero,Complex.zero_cpow hz,star_zero,Complex.zero_cpow b1]
  · have :=C1.bn (r:=(n:ℝ)) (by exact_mod_cast hn) z
    simpa using this
lemma ja {t:ℝ} (ht:10≤t):
    ((t/ (2*π))⁻¹^2+ (t/ (2*π))^2+1)*Real.exp (-t^2/4)≤6:=by
  have h3:=Real.pi_gt_three
  have gn:=Real.pi_le_four
  have b2:0<2*π:=by positivity
  set X:=t/ (2*π) with hX
  have b3:1≤X:=by rw [hX,le_div_iff₀ b2];linarith
  have c0:X≤t:=by rw [hX];exact div_le_self (by linarith) (by linarith)
  have hinv:X⁻¹^2≤1:=pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ b3)
  set e:=Real.exp (-t^2/4) with he
  have b1:0<e:=Real.exp_pos _
  have h0:e≤1:=Real.exp_le_one_iff.mpr (by nlinarith)
  have es:Real.exp (t^2/4)*e=1:=by
    rw [he,←Real.exp_add,show t^2/4+-t^2/4=0 by ring,Real.exp_zero]
  have e3:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t^2/4)) b1.le
  have h4:t^2*e≤4:=by nlinarith
  have b4:X^2≤t^2:=pow_le_pow_left₀ (by linarith) c0 2
  have h1:=mul_le_mul_of_nonneg_right hinv b1.le
  have h2:=mul_le_mul_of_nonneg_right b4 b1.le
  have : (X⁻¹^2+X^2+1)*e=X⁻¹^2*e+X^2*e+e:=by ring
  linarith
lemma combine {z A2 Am R S c:ℂ} {r1 r2:ℝ} (h1: ‖c* (A2-Am)-z‖ ≤r1)
    (h3:c*A2=R) (h4: ‖(-c)*Am-S‖ ≤r2): ‖z-R-S‖ ≤r1+r2:=by
  have :z-R-S=-(c* (A2-Am)-z)+ ((-c)*Am-S):=by rw [←h3];ring
  rw [this]
  calc _≤‖-(c* (A2-Am)-z)‖ + ‖(-c)*Am-S‖ :=norm_add_le _ _
    _≤r1+r2:=by rw [norm_neg];linarith
theorem B6:∃C b2:ℝ,10≤b2∧∀t:ℝ,b2≤t→
    ‖riemannZeta (1/2+I*t)^2-DV t-a5 (1/2+I*t)^2*star (DV t)‖ ≤C:=by
  have b3:∃C:ℝ,0<C∧∀z:ℂ,-3≤z.re→z.re≤4→1≤ |z.im| →
      ‖riemannZeta z‖ ≤C* |z.im| ^6:=by
    obtain ⟨C,hC,h⟩:=d0
    exact ⟨C,hC,fun z h1 h2 h3=> (h z h1 h2 h3).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 (by norm_num)) hC.le)⟩
  obtain ⟨K,hK,e3⟩:=aG.fy b3
  obtain ⟨C4,t4,gn⟩:=iJ
  refine ⟨K*6+C4,max t4 10,le_max_right _ _,fun t ht=> ?_⟩
  have b1:10≤t:=le_trans (le_max_right _ _) ht
  have h0:t4≤t:=le_trans (le_max_left _ _) ht
  have h5:0<t:=by linarith
  have hX:0<t/ (2*π):=by positivity
  obtain ⟨-,-,h1⟩:=e3 t b1 (t/ (2*π)) hX
  have h3:=aG.gy t hX
  obtain ⟨-,h4⟩:=gn t h0
  have es: (1/2+I* (t:ℂ))=(1/2:ℂ)+t*I:=by ring
  have hv:∀n:ℕ,(n:ℝ)/ (t/ (2*π))=2*π*n/t:=by
    intro n;field_simp
  have hR:∀n:ℕ,(ArithmeticFunction.sigma 0 n:ℂ)* (n:ℂ)^ (-((1/2:ℂ)+t*I))*
      (aG.b6 (n/ (t/ (2*π))):ℂ)=(C1.V (2*π*n/t):ℂ)*C1.a n t:=by
    intro n
    rw [hv n,show -((1/2:ℂ)+t*I)=-(1/2:ℂ)-I*t by ring]
    show _=_* (((ArithmeticFunction.sigma 0 n:ℕ):ℂ)* (n:ℂ)^ (-(1/2:ℂ)-I*t))
    rw [show aG.b6 (2*π*n/t)=C1.V (2*π*n/t) from rfl]
    push_cast;ring
  simp only [hR] at h3
  rw [es] at h4
  have hz:star (-(1/2:ℂ)-I*t)=(1/2:ℂ)+t*I-1:=by
    apply Complex.ext <;>simp <;>norm_num
  have hS:∀n:ℕ,((ArithmeticFunction.sigma 0 n:ℕ):ℂ)*
      (n:ℂ)^ ((1/2:ℂ)+t*I-1)*
      (((1/ (2*Real.sqrt π))*∫u in Set.Ioi (0:ℝ),
          Real.exp (-(Real.log (n/ (t/ (2*π)))+u)^2/4):ℝ):ℂ)=
      star ((C1.V (2*π*n/t):ℂ)*C1.a n t):=by
    intro n
    rw [hv n,show ((1/ (2*Real.sqrt π))*∫u in Set.Ioi (0:ℝ),
          Real.exp (-(Real.log (2*π*n/t)+u)^2/4))=C1.V (2*π*n/t) from rfl]
    simp only [C1.a,star_mul',fu,hz,Complex.star_def,Complex.conj_ofReal,
      Complex.conj_natCast]
    ring
  simp only [hS] at h4
  rw [←tsum_star] at h4
  have b4: (1/ (2*π:ℂ))*_=DV t:=h3
  have c0:‖-(1/ (2* (π:ℂ)))*_-a5 ((1/2:ℂ)+t*I)^2*star (DV t)‖ ≤C4:=h4
  rw [es]
  refine (combine h1 b4 c0).trans ?_
  have :=ja b1
  have :K* ((t/ (2*π))⁻¹^2+ (t/ (2*π))^2+1)*Real.exp (-t^2/4)≤K*6:=by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left this hK.le
  linarith
lemma iI (t:ℝ):a5 (1/2+I*t)^2=C1.a2 t:=by
  rw [a5,C1.a2,show (1:ℂ)- (1/2+I*t)=1/2-I*t by ring]
lemma dy {t:ℝ} (ht:0<t) (n:ℕ) (hn:n∉Finset.Icc 1 ⌊t/ (2*π)⌋₊):
    ((if 2*π*n/t≤1 then 1 else 0:ℝ):ℂ)*C1.a n t=0:=by
  rcases Nat.eq_zero_or_pos n with rfl | b4
  · simp [C1.j4]
  have b1:0<2*π:=by positivity
  have b2: ⌊t/ (2*π)⌋₊<n:=by
    simp only [Finset.mem_Icc,not_and_or,not_le] at hn
    rcases hn with h | h
    · omega
    · exact h
  have b3:t/ (2*π)< (n:ℝ):=
    lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast b2)
  have :¬ (2*π*n/t≤1):=by
    rw [not_le,lt_div_iff₀ ht,one_mul]
    rw [div_lt_iff₀ b1] at b3;linarith
  rw [if_neg this];simp
lemma iZ {t:ℝ} (ht:0<t):
    C1.a3 t=∑' n:ℕ,((if 2*π*n/t≤1 then 1 else 0:ℝ):ℂ)*C1.a n t:=by
  have b1:0<2*π:=by positivity
  rw [tsum_eq_sum (s:=Finset.Icc 1 ⌊t/ (2*π)⌋₊) (fun n hn=>dy ht n hn)]
  unfold C1.a3
  refine Finset.sum_congr rfl fun n hn=> ?_
  have b2:n≤ ⌊t/ (2*π)⌋₊:=(Finset.mem_Icc.mp hn).2
  have hle: (n:ℝ)≤t/ (2*π):=(Nat.le_floor_iff (div_nonneg ht.le b1.le)).mp b2
  have :2*π*n/t≤1:=by
    rw [div_le_iff₀ ht,one_mul];rw [le_div_iff₀ b1] at hle;linarith
  rw [if_pos this]
  simp only [Complex.ofReal_one,one_mul]
  rfl
lemma je {t:ℝ} (ht:0<t):DV t=C1.a3 t-C1.E t:=by
  have b1:Summable (fun n:ℕ=> ((if 2*π*n/t≤1 then 1 else 0:ℝ):ℂ)*C1.a n t):=
    summable_of_ne_finset_zero (s:=Finset.Icc 1 ⌊t/ (2*π)⌋₊) (fun n hn=>dy ht n hn)
  have hE:=C1.ip ht
  rw [iZ ht,C1.E,←b1.tsum_sub hE,DV]
  refine tsum_congr fun n=> ?_
  rw [C1.W,Complex.ofReal_sub];ring
theorem pointwise:∃C b2:ℝ,2*π≤b2∧∀t:ℝ,b2≤t→
    ‖riemannZeta (1/2+I*t)^2-C1.af t‖ ^2≤2*C^2+8* ‖C1.E t‖ ^2:=by
  obtain ⟨C,b1,c0,hB⟩:=B6
  have e3:=Real.pi_le_four
  refine ⟨C,max b1 (2*π),le_max_right _ _,fun t ht=> ?_⟩
  have b4:b1≤t:=le_trans (le_max_left _ _) ht
  have b3:0<t:=by linarith
  have hb:=hB t b4
  have hC:0≤C:=le_trans (norm_nonneg _) hb
  rw [iI,je b3] at hb
  have hM:riemannZeta (1/2+I*t)^2-C1.af t=
      (riemannZeta (1/2+I*t)^2- (C1.a3 t-C1.E t)-
        C1.a2 t*star (C1.a3 t-C1.E t))-C1.E t-C1.a2 t*star (C1.E t):=by
    unfold C1.af;rw [star_sub];ring
  have hn: ‖riemannZeta (1/2+I*t)^2-C1.af t‖ ≤C+2* ‖C1.E t‖ :=by
    rw [hM]
    calc _≤ ‖riemannZeta (1/2+I*t)^2- (C1.a3 t-C1.E t)-
          C1.a2 t*star (C1.a3 t-C1.E t)-C1.E t‖ + ‖C1.a2 t*star (C1.E t)‖ :=
          norm_sub_le _ _
      _≤ (‖riemannZeta (1/2+I*t)^2- (C1.a3 t-C1.E t)-
          C1.a2 t*star (C1.a3 t-C1.E t)‖ + ‖C1.E t‖)+ ‖C1.a2 t*star (C1.E t)‖ :=by
          gcongr;exact norm_sub_le _ _
      _≤C+2* ‖C1.E t‖ :=by
          rw [norm_mul,C1.bk,norm_star];linarith
  have h0:=norm_nonneg (riemannZeta (1/2+I*t)^2-C1.af t)
  have es:=norm_nonneg (C1.E t)
  nlinarith [sq_nonneg (C-2* ‖C1.E t‖)]
lemma cQ:Continuous (fun t:ℝ=>riemannZeta (1/2+I*t)^2):=by
  refine Continuous.pow ?_ 2
  rw [continuous_iff_continuousAt]
  intro t
  have b1: (1/2+I*t:ℂ)≠1:=by
    intro h;have :=congrArg Complex.re h;simp at this
  exact ContinuousAt.comp (g:=riemannZeta) (differentiableAt_riemannZeta b1).continuousAt
    (by fun_prop)
lemma df {T:ℝ} (hT:0≤T):
    IntervalIntegrable (fun t:ℝ=> ‖C1.af t‖ ^2) volume 0 T:=by
  have h1:=(C1.bB le_rfl hT).const_mul 2
  have h2:=(C1.b9 le_rfl hT).const_mul 2
  have :=h1.add h2
  refine this.congr_ae (Eventually.of_forall fun t=> ?_)
  simp only [Pi.add_apply]
  rw [C1.bY]
lemma dz {T:ℝ} (hT:0≤T):
    IntervalIntegrable (fun t:ℝ=> ‖riemannZeta (1/2+I*t)^2-C1.af t‖ ^2)
      volume 0 T:=by
  have hZ:IntervalIntegrable (fun t:ℝ=>2* ‖riemannZeta (1/2+I*t)^2‖ ^2+
      2* ‖C1.af t‖ ^2) volume 0 T:=
    (((cQ.norm.pow 2).const_mul 2).intervalIntegrable 0 T).add
      ((df hT).const_mul 2)
  rw [intervalIntegrable_iff] at hZ⊢
  have hD:=(C1.cu le_rfl hT)
  rw [intervalIntegrable_iff] at hD
  have b1:=hD.aestronglyMeasurable
  have b2:AEStronglyMeasurable C1.af (volume.restrict (Set.uIoc 0 T)):=by
    unfold C1.af
    exact b1.add (C1.aO.aestronglyMeasurable.mul
      (continuous_star.comp_aestronglyMeasurable b1))
  refine hZ.mono' ((cQ.aestronglyMeasurable.sub b2).norm.pow 2)
    (Eventually.of_forall fun t=> ?_)
  simp only [Real.norm_eq_abs,abs_pow,abs_norm]
  have :=norm_sub_le (riemannZeta (1/2+I*t)^2) (C1.af t)
  nlinarith [norm_nonneg (riemannZeta (1/2+I*t)^2-C1.af t),
    sq_nonneg (‖riemannZeta (1/2+I*t)^2‖ - ‖C1.af t‖),
    norm_nonneg (riemannZeta (1/2+I*t)^2),norm_nonneg (C1.af t)]
theorem j1:
    (∀T:ℝ,0≤T→IntervalIntegrable (fun t:ℝ=> ‖C1.af t‖ ^2) volume 0 T)∧
    (∀T:ℝ,0≤T→
      IntervalIntegrable (fun t:ℝ=> ‖riemannZeta (1/2+I*t)^2-C1.af t‖ ^2)
        volume 0 T)∧
    (fun T:ℝ=>∫t in (0:ℝ)..T, ‖riemannZeta (1/2+I*t)^2-C1.af t‖ ^2)
      =o[atTop] fun T:ℝ=>T*Real.log T^4:=by
  refine ⟨fun T hT=>df hT,fun T hT=>dz hT, ?_⟩
  obtain ⟨C,t₁,b2,hE⟩:=pointwise
  obtain ⟨h5,hn⟩:=C1.gz
  have hH:0<2*π:=by positivity
  have b3:0≤t₁:=by linarith
  set g:ℝ→ℝ:=fun t=> ‖riemannZeta (1/2+I*t)^2-C1.af t‖ ^2 with hg
  set G:ℝ→ℝ:=fun T=>∫t in (2*π)..T, ‖C1.E t‖ ^2 with hG
  set A:ℝ:=∫t in (0:ℝ)..t₁,g t with hA
  have key:∀T:ℝ,t₁≤T→∫t in (0:ℝ)..T,g t≤A+2*C^2*T+8*G T:=by
    intro T hT
    have b1:0≤T:=le_trans b3 hT
    have h0:IntervalIntegrable g volume 0 T:=dz b1
    have hz:IntervalIntegrable g volume 0 t₁:=
      h0.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (Set.mem_uIcc.2 (Or.inl ⟨b3,hT⟩)))
    have gn:IntervalIntegrable g volume t₁ T:=
      h0.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨b3,hT⟩)) Set.right_mem_uIcc)
    have es:IntervalIntegrable (fun t=> ‖C1.E t‖ ^2) volume (2*π) T:=
      h5 T (le_trans b2 hT)
    have hl:IntervalIntegrable (fun t=> ‖C1.E t‖ ^2) volume (2*π) t₁:=
      es.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.2 (Or.inl ⟨b2,hT⟩)))
    have b4:IntervalIntegrable (fun t=> ‖C1.E t‖ ^2) volume t₁ T:=
      es.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨b2,hT⟩)) Set.right_mem_uIcc)
    have h4:=intervalIntegral.integral_add_adjacent_intervals hz gn
    have h3:=intervalIntegral.integral_add_adjacent_intervals hl b4
    have hJ:0≤∫t in (2*π)..t₁, ‖C1.E t‖ ^2:=
      intervalIntegral.integral_nonneg b2 (fun t _=>sq_nonneg _)
    have hF:∫t in t₁..T,g t≤∫t in t₁..T,(2*C^2+8* ‖C1.E t‖ ^2):=
      intervalIntegral.integral_mono_on hT gn (intervalIntegrable_const.add (b4.const_mul 8))
        (fun t ht=>hE t ht.1)
    have hM:∫t in t₁..T,(2*C^2+8* ‖C1.E t‖ ^2)=
        (T-t₁)* (2*C^2)+8*∫t in t₁..T, ‖C1.E t‖ ^2:=by
      rw [intervalIntegral.integral_add intervalIntegrable_const (b4.const_mul 8),
        intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul]
    have c0:G T=(∫t in (2*π)..t₁, ‖C1.E t‖ ^2)+∫t in t₁..T, ‖C1.E t‖ ^2:=
      h3.symm
    rw [←h4]
    nlinarith [sq_nonneg C]
  have h6:Tendsto (fun T:ℝ=>Real.log T^4) atTop atTop:=
    (tendsto_pow_atTop (by norm_num : (4:ℕ)≠0)).comp Real.tendsto_log_atTop
  rw [isLittleO_iff]
  intro c hc
  have hr:=(isLittleO_iff.1 hn) (c:=c/16) (by positivity)
  set B:ℝ:= |A| +2*C^2 with hB
  have hQ:0≤B:=by positivity
  have hL:=h6.eventually_ge_atTop (2*B/c)
  filter_upwards [hr,hL,eventually_ge_atTop (max t₁ 1)] with T c0 hu hT
  have hv:t₁≤T:=le_trans (le_max_left _ _) hT
  have hh:1≤T:=le_trans (le_max_right _ _) hT
  have b1:0≤T:=by linarith
  have hk:=key T hv
  have hC:0≤∫t in (0:ℝ)..T,g t:=intervalIntegral.integral_nonneg b1 (fun t _=>sq_nonneg _)
  have e3:0≤Real.log T^4:=by positivity
  show ‖∫t in (0:ℝ)..T,g t‖ ≤c* ‖T*Real.log T^4‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hC,abs_of_nonneg (mul_nonneg b1 e3)]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg b1 e3)] at c0
  have hK:G T≤c/16* (T*Real.log T^4):=le_trans (le_abs_self _) c0
  have hN:A+2*C^2*T≤B*T:=by
    have :A≤ |A| *T:=le_trans (le_abs_self A) (le_mul_of_one_le_right (abs_nonneg A) hh)
    rw [hB];nlinarith
  have hS:2*B≤c*Real.log T^4:=by
    rw [div_le_iff₀ hc] at hu;linarith
  have hR:B*T≤c/2* (T*Real.log T^4):=by nlinarith
  nlinarith
end dS
theorem jb:OMA.aH.H1:=dS.j1
end
section
open ArithmeticFunction renaming sigma→𝔑,sigma_apply→𝕒
open Complex renaming Gamma→𝒢,GammaSeq→𝒬,digamma→𝒳,exp→𝒵,continuous_re→𝒷,cpow_def_of_ne_zero→𝓉,norm_real→𝓌,Gamma_ne_zero_of_re_pos→𝓍,star_def→𝓏,natCast_re→𝓒,ofReal_re→𝓗,ofReal_im→𝓘,mul_re→𝓙,normSq_eq_norm_sq→𝓛,zero_re→𝓥,add_re→𝓨,GammaIntegral_convergent→𝓩,conj_ofReal→𝓵,I_re→𝓷,I_im→𝓸,re→𝓻,re_sum→𝓼,ofReal_log→𝓽,exp_add→𝔃,norm_I→𝔇,normSq_apply→𝔈,div_ofNat_re→𝔉,digamma_def→𝔎,reCLM→𝔐,differentiableAt_Gamma→𝔖,GammaSeq_tendsto_Gamma→𝔗,one_re→𝔜,neg_re→𝔞,ofReal_natCast→𝔦,abs_re_le_norm→𝔧,continuous_im→𝔪,norm_exp→𝔸,exp_conj→𝔹,sub_re→𝕆,mul_im→𝕊,add_im→𝕌,I_sq→𝕖,log→𝕘,reCLM_apply→𝕬,ofReal_zero→𝕭,ofReal_mul→𝕮,ofReal_exp→𝕯,ofReal_cpow→𝕰,norm_cpow_eq_rpow_re_of_pos→𝕱,normSq_mul→𝕲,normSq_conj→𝕳,normSq_add→𝕴,normSq→𝕵,inv_re→𝕶,inv_im→𝕷,im_sum→𝕸,exp_zero→𝕹,exp_ne_zero→𝕺,exp_nat_mul→𝕻,div_ofNat_im→𝕼,cpow_sub→𝕽,continuous_ofReal→𝕾,continuousAt_Gamma→𝕿,conj_I→𝖀,add_conj→𝖁,Gamma_eq_integral→𝖂,Gamma_conj→𝖃,GammaSeq_eq_approx_Gamma_integral→𝖄,GammaIntegral→𝖅
open Filter.Eventually renaming of_forall→𝔍,frequently→𝕗
open Finset renaming Icc→𝒜,mem_Icc→𝒩,sum_congr→𝒪,range→𝒰,sum_le_sum→𝒲,mul_sum→𝒴,mem_filter→𝒸,sum_add_distrib→𝒿,mem_coe→𝓀,mem_sigma→𝓂,Ico→𝓇,sum_mul→𝓊,abs_sum_le_sum_abs→𝓠,sum_product→𝓦,mem_product→𝓧,sum_nonneg→𝓫,sum_neg_distrib→𝓬,mem_range→𝓰,sum_product'→𝓹,sum_sigma'→𝔀,sum_Icc_succ_top→𝔂,sum_comm→𝔅,mem_Ico→𝔊,sum_le_sum_of_subset_of_nonneg→𝔏,sum_const→𝔚,card_le_card_of_injOn→𝔛,min'_le→𝔢,prod_ne_zero_iff→𝔥,sum_sub_distrib→𝔨,prod_range_succ→𝔩,sum_range_sub→𝔲,add_sum_erase→𝔳,sum_Ico_sub→𝔴,sum_subset→𝔶,card_range→𝔷,sum_boole→𝕁,sum_nbij→𝕄,sum_range_succ→𝖆,sum_range_add_sum_Ico→𝖇,sum_nonpos→𝖈,sum_insert→𝖉,sum_image→𝖊,sum_filter_of_ne→𝖋,sum_filter→𝖌,not_nonempty_iff_eq_empty→𝖍,min'_mem→𝖎,mem_insert_self→𝖏,mem_insert_of_mem→𝖐,mem_image→𝖑,mem_erase→𝖒,induction_on→𝖓,eq_empty_iff_forall_notMem→𝖔,card_le_card→𝖕,card_filter_add_card_filter_not→𝖖
open Function renaming comp_def→𝓿
open MeasureTheory renaming ae_restrict_of_forall_mem→𝓃,setIntegral_congr_fun→𝔄,setIntegral_mono_on→𝕡,setIntegral_indicator→𝕢,setIntegral_congr_set→𝕣,norm_integral_le_integral_norm→𝕤,integral_sub→𝕥,integral_indicator→𝕦,integral_add→𝕧,ae_iff→𝕨
open Nat renaming cast_nonneg→𝒱,mul_div_cancel'→𝒶,cast_pos→𝒹,mem_divisors→𝓁,one_le_iff_ne_zero→𝓅,le_of_dvd→𝓎,sqrt→𝓐,le_floor_iff→𝓑,gcd_pos_of_pos_left→𝓓,cast_mul→𝓖,gcd_dvd_right→𝓚,gcd_dvd_left→𝓣,pos_of_dvd_of_pos→𝓱,cast_ne_zero→𝓳,factorial→𝓴,div_pos→𝓶,mul_le_mul_left→𝓾,floor_eq_zero→𝔁,lt_floor_add_one→𝔒,div_le_div_right→𝔓,dvd_sub→𝔟,div_le_self→𝔣,cast_div_le→𝔤,mul_div_cancel_left→𝔱,eq_zero_or_pos→𝕃,add_sub_of_le→𝕐,sqrt_le_sqrt→𝕓,lt_of_not_ge→𝕔,le_induction→𝕕,mul_div_le→𝕛,floor_mono→𝕜,floor_le→𝕠,sqrt_le→𝕪,lcm_dvd→𝕫
open Real renaming log→𝒞,sqrt→𝒥,log_le_log→𝒻,norm_eq_abs→𝓆,log_nonneg→𝓈,log_div→𝓢,exp→𝓭,sq_sqrt→𝓮,sqrt_mul→𝓲,pi_lt_four→𝓺,add_one_le_exp→𝔔,log_exp→𝔘,sqrt_le_sqrt→𝔙,log_one→𝔫,log_mul→𝔬,le_sqrt→𝔭,exp_pos→𝔮,tendsto_log_atTop→𝔰,mul_self_sqrt→𝔾,log_two_gt_d9→𝕀,rpow_nonneg→𝕎,pi_gt_three→𝕏,sqrt_pos→𝕚,log_pow→𝕝,pi_pos→𝕟,sqrt_mul_self→𝖘,sqrt_eq_rpow→𝖙,sqrt_div→𝖚,rpow_le_rpow_of_exponent_le→𝖛,rpow_le_rpow_of_exponent_ge→𝖜,rpow_def_of_pos→𝖝,one_sub_div_pow_le_exp_neg→𝖞,log_pos→𝖟,log_lt_log→Ā,log_le_sub_one_of_pos→ā,exp_zero→Ă,exp_one_lt_d9→ă,exp_neg→Ą,exp_add→ą,continuousAt_log→Ć
open Set renaming indicator→𝒯,indicator_of_mem→𝒽,indicator_of_notMem→𝒾,uIcc→𝓋,mem_Ici→𝓜,mem_Ioc→𝓪,uIoc_of_le→𝓯,Ioc_subset_Ioi_self→𝔯,right_mem_uIcc→𝕂,left_mem_uIcc→𝕍,uIcc_of_le→𝕙,mem_Ioi→𝕩
namespace cN
open Complex Filter Real Asymptotics MeasureTheory ArithmeticFunction Finset Set
open scoped BigOperators Topology ComplexConjugate
private abbrev a0 (n:ℕ):ℝ:=((𝔑 0 n:ℕ):ℝ)
private lemma ak (n:ℕ):0≤a0 n:=𝒱 _
private lemma aJ (n:ℕ):a0 n=(n.divisors.card:ℝ):=by
  simp [a0,𝕒]
private lemma aA (M:ℕ) (hM:1≤M):
    ∑k∈𝒜 1 M,(1:ℝ)/ (k:ℝ)≤𝒞 (M:ℝ)+1:=by
  induction M,hM using 𝕕 with
  | base=>simp
  | succ m hm ih=>
    rw [𝔂 (by omega)]
    have b2: (0:ℝ)< (m:ℝ):=𝒹.mpr (by omega)
    have b1: (0:ℝ)< ((m+1:ℕ):ℝ):=by positivity
    have c0: (1:ℝ)/ ((m+1:ℕ):ℝ)≤𝒞 ((m+1:ℕ):ℝ)-𝒞 (m:ℝ):=by
      have b3: (m:ℝ)/ ((m+1:ℕ):ℝ)≤𝓭 (-(1:ℝ)/ ((m+1:ℕ):ℝ)):=by
        have h1:=𝔔 (-(1:ℝ)/ ((m+1:ℕ):ℝ))
        have heq:-(1:ℝ)/ ((m+1:ℕ):ℝ)+1=(m:ℝ)/ ((m+1:ℕ):ℝ):=by
          push_cast;field_simp;ring
        linarith
      have b4:=𝒻 (div_pos b2 b1) b3
      rw [𝓢 b2.ne' b1.ne',𝔘,neg_div] at b4
      linarith
    linarith
private lemma bb (M:ℕ):
    ∑k∈𝒜 1 M,(1:ℝ)/ (k:ℝ)≤𝒞 (max (M:ℝ) 1)+1:=by
  rcases 𝕃 M with rfl | hM
  · simp
  · have b1:max (M:ℝ) 1=(M:ℝ):=max_eq_left (by exact_mod_cast hM)
    rw [b1]
    exact aA M hM
private lemma bO (N:ℕ):
    ∑k∈𝒜 1 N,(1:ℝ)/ ((k:ℝ)^2)≤2:=by
  rcases 𝕃 N with rfl | hN
  · simp
  · suffices h:∑k∈𝒜 1 N,(1:ℝ)/ ((k:ℝ)^2)≤2-1/ (N:ℝ) by
      have : (0:ℝ)≤1/ (N:ℝ):=by positivity
      linarith
    induction N,hN using 𝕕 with
    | base=>norm_num
    | succ m hm ih=>
      rw [𝔂 (by omega)]
      have b2: (0:ℝ)< (m:ℝ):=𝒹.mpr (by omega)
      have b1: (0:ℝ)< ((m+1:ℕ):ℝ):=by positivity
      have b3: (1:ℝ)/ ((m+1:ℕ):ℝ)^2≤1/ (m:ℝ)-1/ ((m+1:ℕ):ℝ):=by
        rw [div_sub_div _ _ b2.ne' b1.ne',div_le_div_iff₀ (sq_pos_of_pos b1)
          (mul_pos b2 b1)]
        push_cast
        nlinarith
      linarith
private lemma bV (M:ℕ):
    ∑k∈𝒜 1 M,(1:ℝ)/𝒥 (k:ℝ)≤2*𝒥 (M:ℝ):=by
  induction M with
  | zero=>simp
  | succ m ih=>
    rw [𝔂 (by omega)]
    have b2: (0:ℝ)<𝒥 ((m+1:ℕ):ℝ):=𝕚.mpr (by positivity)
    have b4: (0:ℝ)<𝒥 ((m+1:ℕ):ℝ)+𝒥 (m:ℝ):=by positivity
    have e3: (𝒥 ((m+1:ℕ):ℝ)-𝒥 (m:ℝ))*
        (𝒥 ((m+1:ℕ):ℝ)+𝒥 (m:ℝ))=1:=by
      have h1:𝒥 ((m+1:ℕ):ℝ)^2=((m+1:ℕ):ℝ):=
        𝓮 (by positivity)
      have h2:𝒥 (m:ℝ)^2=(m:ℝ):=𝓮 (by positivity)
      push_cast at h1⊢
      nlinarith
    have b1:𝒥 (m:ℝ)≤𝒥 ((m+1:ℕ):ℝ):=
      𝔙 (by exact_mod_cast Nat.le_succ m)
    have c0: (1:ℝ)/𝒥 ((m+1:ℕ):ℝ)≤
        2*𝒥 ((m+1:ℕ):ℝ)-2*𝒥 (m:ℝ):=by
      rw [div_le_iff₀ b2]
      have h2: (2*𝒥 ((m+1:ℕ):ℝ)-2*𝒥 (m:ℝ))*
          (𝒥 ((m+1:ℕ):ℝ)+𝒥 (m:ℝ))=2:=by linarith
      have h3:𝒥 ((m+1:ℕ):ℝ)+𝒥 (m:ℝ)≤
          2*𝒥 ((m+1:ℕ):ℝ):=by linarith
      have b3:0≤𝒥 ((m+1:ℕ):ℝ)-𝒥 (m:ℝ):=sub_nonneg.mpr b1
      nlinarith
    linarith
private lemma aV {N:ℕ} (f:ℕ→ℝ):
    ∑n∈𝒜 1 N,a0 n*f n=
      ∑a∈𝒜 1 N,∑b∈𝒜 1 (N/a),f (a*b):=by
  have h1:∀n∈𝒜 1 N,
      a0 n*f n=∑a∈n.divisors,f n:=by
    intro n _
    rw [aJ,𝔚,nsmul_eq_mul]
  rw [𝒪 rfl h1,𝔀,𝔀]
  refine 𝕄 (fun p=> ⟨p.2,p.1/p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨n,a⟩ hp
    simp only [𝓂,𝒩,𝓁] at hp⊢
    rcases hp with ⟨⟨hh,gn⟩,⟨b1,h6⟩⟩
    have b4:1≤a:=𝓱 b1 (by omega)
    have e3:a≤N:=le_trans (𝓎 (by omega) b1) gn
    have es:1≤n/a:=𝓶 (𝓎 (by omega) b1) b4
    have c0:n/a≤N/a:=𝔓 gn
    exact ⟨⟨b4,e3⟩,⟨es,c0⟩⟩
  · intro ⟨b2,a₁⟩ hp₁ ⟨b3,a₂⟩ hp₂ heq
    simp only [𝓀,𝓂,𝒩,𝓁] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff,heq_eq_eq] at heq
    rcases heq with ⟨ha,hdiv⟩
    subst ha
    have h0:a₁* (b2/a₁)=b2:=𝒶 hp₁.2.1
    have h3:a₁* (b3/a₁)=b3:=𝒶 hp₂.2.1
    have hn:b2=b3:=by rw [←h0,←h3,hdiv]
    subst hn
    rfl
  · intro ⟨a,b⟩ hp
    simp only [𝓀,𝓂,𝒩] at hp
    rcases hp with ⟨⟨b4,e3⟩,⟨es,c0⟩⟩
    have h4:1≤a*b:=𝓅.mpr (mul_ne_zero (by omega) (by omega))
    have h5:a*b≤N:=by
      calc a*b≤a* (N/a):=𝓾 a c0
        _≤N:=𝕛 N a
    refine ⟨⟨a*b,a⟩, ?_, ?_⟩
    · simp only [𝓀,𝓂,𝒩,𝓁]
      exact ⟨⟨h4,h5⟩,⟨dvd_mul_right a b,by omega⟩⟩
    · simp [𝔱 b (by omega :0<a)]
  · intro ⟨n,a⟩ hp
    simp only [𝓂,𝓁] at hp
    dsimp only
    rw [𝒶 hp.2.1]
private lemma bm {N:ℕ} (hN:1≤N):
    ∑n∈𝒜 1 N,a0 n/𝒥 (n:ℝ)≤
      2*𝒥 (N:ℝ)* (𝒞 (N:ℝ)+1):=by
  have b3:∑n∈𝒜 1 N,a0 n/𝒥 (n:ℝ)=
      ∑n∈𝒜 1 N,a0 n* ((𝒥 (n:ℝ))⁻¹):=by
    refine 𝒪 rfl fun n _=>by ring
  rw [b3,aV]
  calc ∑a∈𝒜 1 N,∑b∈𝒜 1 (N/a),(𝒥 ((a*b:ℕ):ℝ))⁻¹
      =∑a∈𝒜 1 N,(1/𝒥 (a:ℝ))*
          ∑b∈𝒜 1 (N/a),(1:ℝ)/𝒥 (b:ℝ):=by
        refine 𝒪 rfl fun a _=> ?_
        rw [𝒴]
        refine 𝒪 rfl fun b _=> ?_
        rw [𝓖,𝓲 (𝒱 a)]
        ring
    _≤∑a∈𝒜 1 N,(1/𝒥 (a:ℝ))* (2*𝒥 ((N/a:ℕ):ℝ)):=by
        refine 𝒲 fun a _=> ?_
        exact mul_le_mul_of_nonneg_left (bV (N/a)) (by positivity)
    _≤∑a∈𝒜 1 N,(1/𝒥 (a:ℝ))* (2*𝒥 ((N:ℝ)/ (a:ℝ))):=by
        refine 𝒲 fun a _=> ?_
        gcongr
        exact 𝔤
    _=2*𝒥 (N:ℝ)*∑a∈𝒜 1 N,(1:ℝ)/ (a:ℝ):=by
        rw [𝒴]
        refine 𝒪 rfl fun a ha=> ?_
        have b1: (0:ℝ)< (a:ℝ):=𝒹.mpr (by exact (𝒩.mp ha).1)
        rw [𝖚 (𝒱 N)]
        have b4:𝒥 (a:ℝ)^2=(a:ℝ):=𝓮 b1.le
        have b2:𝒥 (a:ℝ)≠0:=(𝕚.mpr b1).ne'
        field_simp [b2,b1.ne']
        exact b4.symm
    _≤2*𝒥 (N:ℝ)* (𝒞 (N:ℝ)+1):=by
        exact mul_le_mul_of_nonneg_left (aA N hN) (by positivity)
private lemma c8 {M:ℕ} (hM:1≤M):
    ∑n∈𝒜 1 M,a0 n≤ (M:ℝ)* (𝒞 (M:ℝ)+1):=by
  have b1:∑n∈𝒜 1 M,a0 n=∑n∈𝒜 1 M,a0 n*1:=by simp
  rw [b1,aV]
  calc ∑a∈𝒜 1 M,∑_b∈𝒜 1 (M/a),(1:ℝ)
      =∑a∈𝒜 1 M,((M/a:ℕ):ℝ):=by
        refine 𝒪 rfl fun a _=>by simp
    _≤∑a∈𝒜 1 M,(M:ℝ)/ (a:ℝ):=
        𝒲 fun a _=>𝔤
    _=(M:ℝ)*∑a∈𝒜 1 M,(1:ℝ)/ (a:ℝ):=by
        rw [𝒴]
        refine 𝒪 rfl fun a _=>by ring
    _≤ (M:ℝ)* (𝒞 (M:ℝ)+1):=
        mul_le_mul_of_nonneg_left (aA M hM) (𝒱 M)
private lemma aT {x R:ℕ} (hx:1≤x) (hR:𝓐 x≤R):
    a0 x≤2*∑a∈𝒜 1 R,if a∣x then (1:ℝ) else 0:=by
  rw [aJ]
  set b1:=x.divisors.filter (fun a=>a≤𝓐 x)
  set b3:=x.divisors.filter (fun a=>¬ (a≤𝓐 x))
  have hn:x.divisors.card=b1.card+b3.card:=by
    rw [←𝖖 (p:=fun a=>a≤𝓐 x)]
  have hr:b3.card≤b1.card:=by
    refine 𝔛 (fun a=>x/a) ?_ ?_
    · intro a ha
      simp only [𝓀,b3,b1,𝒸,𝓁] at ha⊢
      rcases ha with ⟨⟨b4,hl⟩,h5⟩
      have h3:𝓐 x<a:=𝕔 h5
      have es:x/a∣x:=Nat.div_dvd_of_dvd b4
      refine ⟨⟨es,hl⟩, ?_⟩
      by_contra hle
      have h4:𝓐 x<x/a:=𝕔 hle
      have h0: (𝓐 x+1)* (𝓐 x+1)≤a* (x/a):=
        Nat.mul_le_mul h3 h4
      rw [𝒶 b4] at h0
      have h6:=Nat.lt_succ_sqrt x
      rw [Nat.succ_eq_add_one] at h6
      omega
    · intro a₁ b2 a₂ c0 heq
      dsimp only at heq
      simp only [𝓀,b3,𝒸,𝓁] at b2 c0
      have h1:a₁* (x/a₁)=x:=𝒶 b2.1.1
      have h2:a₂* (x/a₂)=x:=𝒶 c0.1.1
      have ht:0<x/a₁:=𝓶 (𝓎 (by omega) b2.1.1)
        (𝓱 b2.1.1 (by omega))
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (by omega :0<x/a₂) (h1.trans h2.symm)
  have gn:b1⊆ (𝒜 1 R).filter (fun a=>a∣x):=by
    intro a ha
    simp only [b1,𝒸,𝓁,𝒩] at ha⊢
    exact ⟨⟨𝓱 ha.1.1 (by omega),ha.2.trans hR⟩,ha.1.1⟩
  have e3:x.divisors.card≤2* ((𝒜 1 R).filter (fun a=>a∣x)).card:=by
    have hu:=𝖕 gn
    omega
  have hh: (((𝒜 1 R).filter (fun a=>a∣x)).card:ℝ)=
      ∑a∈𝒜 1 R,if a∣x then (1:ℝ) else 0:=by
    simp [𝕁]
  rw [←hh]
  exact_mod_cast e3
private lemma cU {x:ℕ} (hx:1≤x):
    a0 x≤2*𝒥 (x:ℝ):=by
  have h1:=aT hx le_rfl
  have h2: (∑a∈𝒜 1 (𝓐 x),if a∣x then (1:ℝ) else 0)≤
      (𝓐 x:ℝ):=by
    calc (∑a∈𝒜 1 (𝓐 x),if a∣x then (1:ℝ) else 0)
        ≤∑_a∈𝒜 1 (𝓐 x),(1:ℝ):=by
          refine 𝒲 fun a _=> ?_
          split_ifs <;>norm_num
      _=(𝓐 x:ℝ):=by simp
  have h3: (𝓐 x:ℝ)≤𝒥 (x:ℝ):=by
    rw [𝔭 (𝒱 _) (𝒱 _),sq]
    exact_mod_cast 𝕪 x
  linarith
private lemma bF {N k a b:ℕ} (ha:1≤a) (hb:1≤b):
    (((𝒜 1 N).filter (fun m=>a∣m∧b∣m+k)).card:ℝ)≤
      if Nat.gcd a b∣k then (N:ℝ)* (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ))+1 else 0:=by
  set S:=(𝒜 1 N).filter (fun m=>a∣m∧b∣m+k)
  by_cases hg:Nat.gcd a b∣k
  · rw [if_pos hg]
    by_cases hS:S.Nonempty
    · set b1:=S.min' hS
      have b2:b1∈S:=𝖎 S hS
      simp only [S,𝒸,𝒩] at b2
      set L:=Nat.lcm a b
      have h6:0<L:=Nat.lcm_pos (by omega) (by omega)
      have hl:S.card≤N/L+1:=by
        have e3: (𝒰 (N/L+1)).card=N/L+1:=𝔷 _
        rw [←e3]
        refine 𝔛 (fun m=> (m-b1)/L) ?_ ?_
        · intro m hm
          have hr:=hm
          simp only [𝓀,S,𝒸,𝒩] at hr
          have hle:b1≤ m:=𝔢 S m (𝓀.mp hm)
          simp only [𝓀,𝓰]
          have h5:m-b1≤N:=by omega
          exact Nat.lt_succ_of_le (𝔓 h5)
        · intro m₁ b4 m₂ c0 heq
          have h1:=b4;have h2:=c0
          simp only [𝓀,S,𝒸,𝒩] at h1 h2
          have hz:b1≤ m₁:=𝔢 S m₁ (𝓀.mp b4)
          have hA:b1≤ m₂:=𝔢 S m₂ (𝓀.mp c0)
          have gn:L∣m₁-b1:=by
            refine 𝕫 (𝔟 h1.2.1 b2.2.1) ?_
            have b3:m₁+k- (b1+k)=m₁-b1:=by omega
            rw [←b3]
            exact 𝔟 h1.2.2 b2.2.2
          have h0:L∣m₂-b1:=by
            refine 𝕫 (𝔟 h2.2.1 b2.2.1) ?_
            have b3:m₂+k- (b1+k)=m₂-b1:=by omega
            rw [←b3]
            exact 𝔟 h2.2.2 b2.2.2
          have h3:L* ((m₁-b1)/L)=m₁-b1:=𝒶 gn
          have h4:L* ((m₂-b1)/L)=m₂-b1:=𝒶 h0
          dsimp only at heq
          have hB:m₁-b1=m₂-b1:=by rw [←h3,←h4,heq]
          omega
      have hn: (Nat.gcd a b:ℝ)* (L:ℝ)=(a:ℝ)* (b:ℝ):=by
        exact_mod_cast Nat.gcd_mul_lcm a b
      have hu: (0:ℝ)< (a:ℝ):=𝒹.mpr (by omega)
      have hv: (0:ℝ)< (b:ℝ):=𝒹.mpr (by omega)
      have es: (0:ℝ)< (L:ℝ):=𝒹.mpr h6
      have ht: ((N/L:ℕ):ℝ)≤ (N:ℝ)* (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ)):=by
        calc ((N/L:ℕ):ℝ)≤ (N:ℝ)/ (L:ℝ):=𝔤
          _=(N:ℝ)* (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ)):=by
              rw [←hn]
              field_simp [es.ne',(𝒹.mpr (𝓓 b (by omega))).ne']
      have hcast: (S.card:ℝ)≤ ((N/L:ℕ):ℝ)+1:=by exact_mod_cast hl
      linarith
    · rw [𝖍.mp hS]
      simp
      positivity
  · rw [if_neg hg]
    have hh:S= ∅ :=by
      rw [𝖔]
      intro m hm
      simp only [S,𝒸,𝒩] at hm
      have h1:Nat.gcd a b∣m:=dvd_trans (𝓣 a b) hm.2.1
      have h2:Nat.gcd a b∣m+k:=dvd_trans (𝓚 a b) hm.2.2
      exact hg ((Nat.dvd_add_right h1).mp h2)
    rw [hh]
    simp
private lemma aW {α β:Type*} [DecidableEq β]
    {s:Finset α} {t:Finset β} {f:α→ℝ} {g:β→ℝ} (e:α→β)
    (b3:∀a∈s,f a≠0→e a∈t)
    (b4:∀a₁∈s,f a₁≠0→∀a₂∈s,f a₂≠0→e a₁=e a₂→a₁=a₂)
    (c0:∀b∈t,0≤g b)
    (es:∀a∈s,f a≠0→f a≤g (e a)):
    ∑a∈s,f a≤∑b∈t,g b:=by
  classical
  set s':=s.filter (fun a=>f a≠0)
  have h1:∑a∈s,f a=∑a∈s',f a:=
    (𝖋 (fun _ _ h=>h)).symm
  rw [h1]
  have h2:∑a∈s',f a≤∑a∈s',g (e a):=
    𝒲 fun a ha=>es a (𝒸.mp ha).1 (𝒸.mp ha).2
  have h3:∑a∈s',g (e a)=∑b∈s'.image e,g b:=by
    rw [𝖊]
    intro a₁ b1 a₂ b2 heq
    exact b4 a₁ (𝒸.mp b1).1 (𝒸.mp b1).2
      a₂ (𝒸.mp b2).1 (𝒸.mp b2).2 heq
  have e3:s'.image e⊆t:=by
    intro b hb
    rcases 𝖑.mp hb with ⟨a,ha,rfl⟩
    exact b3 a (𝒸.mp ha).1 (𝒸.mp ha).2
  exact h2.trans (h3.le.trans (𝔏 e3 fun b hb _=>c0 b hb))
private lemma bG {N k:ℕ} (hN:1≤N) (hS:1≤k) (hU:k≤N):
    ∑m∈𝒜 1 N,a0 m*a0 (m+k)≤
      8* (N:ℝ)+4* (N:ℝ)* (𝒞 (2* (N:ℝ))+1)^2*
        ∑g∈k.divisors,(1:ℝ)/ (g:ℝ):=by
  set R:=𝓐 (2*N)
  have h1:∑m∈𝒜 1 N,a0 m*a0 (m+k)≤
      ∑m∈𝒜 1 N,
        (2*∑a∈𝒜 1 R,if a∣m then (1:ℝ) else 0)*
        (2*∑b∈𝒜 1 R,if b∣m+k then (1:ℝ) else 0):=by
    refine 𝒲 fun m hm=> ?_
    have hJ:1≤ m:=(𝒩.mp hm).1
    have hV:m≤N:=(𝒩.mp hm).2
    refine mul_le_mul ?_ ?_ (ak _) (by positivity)
    · exact aT hJ (𝕓 (by omega))
    · exact aT (by omega) (𝕓 (by omega))
  have h2:∑m∈𝒜 1 N,
        (2*∑a∈𝒜 1 R,if a∣m then (1:ℝ) else 0)*
        (2*∑b∈𝒜 1 R,if b∣m+k then (1:ℝ) else 0)=
      4*∑a∈𝒜 1 R,∑b∈𝒜 1 R,
        (((𝒜 1 N).filter (fun m=>a∣m∧b∣m+k)).card:ℝ):=by
    have hK:∀m∈𝒜 1 N,
        (2*∑a∈𝒜 1 R,if a∣m then (1:ℝ) else 0)*
        (2*∑b∈𝒜 1 R,if b∣m+k then (1:ℝ) else 0)=
        4*∑a∈𝒜 1 R,∑b∈𝒜 1 R,
          if a∣m∧b∣m+k then (1:ℝ) else 0:=by
      intro m _
      rw [show (2*∑a∈𝒜 1 R,if a∣m then (1:ℝ) else 0)*
          (2*∑b∈𝒜 1 R,if b∣m+k then (1:ℝ) else 0)=
          4* ((∑a∈𝒜 1 R,if a∣m then (1:ℝ) else 0)*
            (∑b∈𝒜 1 R,if b∣m+k then (1:ℝ) else 0)) by ring]
      congr 1
      rw [𝓊]
      refine 𝒪 rfl fun a _=> ?_
      rw [𝒴]
      refine 𝒪 rfl fun b _=> ?_
      by_cases ha:a∣m<;>by_cases hb:b∣m+k<;>simp [ha,hb]
    rw [𝒪 rfl hK,←𝒴,𝔅]
    congr 1
    refine 𝒪 rfl fun a _=> ?_
    rw [𝔅]
    refine 𝒪 rfl fun b _=> ?_
    simp [𝕁]
  have h3:∑a∈𝒜 1 R,∑b∈𝒜 1 R,
        (((𝒜 1 N).filter (fun m=>a∣m∧b∣m+k)).card:ℝ)≤
      2* (N:ℝ)+ (N:ℝ)*∑a∈𝒜 1 R,∑b∈𝒜 1 R,
        if Nat.gcd a b∣k then (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ)) else 0:=by
    calc ∑a∈𝒜 1 R,∑b∈𝒜 1 R,
            (((𝒜 1 N).filter (fun m=>a∣m∧b∣m+k)).card:ℝ)
        ≤∑a∈𝒜 1 R,∑b∈𝒜 1 R,
            (if Nat.gcd a b∣k then (N:ℝ)* (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ))+1 else 0):=by
          refine 𝒲 fun a ha=>𝒲 fun b hb=> ?_
          exact bF (𝒩.mp ha).1 (𝒩.mp hb).1
      _≤∑a∈𝒜 1 R,∑b∈𝒜 1 R,
            ((1:ℝ)+ (N:ℝ)* (if Nat.gcd a b∣k then (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ)) else 0)):=by
          refine 𝒲 fun a _=>𝒲 fun b _=> ?_
          split_ifs
          · ring_nf;exact le_rfl
          · norm_num
      _=(R:ℝ)^2+ (N:ℝ)*∑a∈𝒜 1 R,∑b∈𝒜 1 R,
            if Nat.gcd a b∣k then (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ)) else 0:=by
          simp_rw [𝒿,←𝒴,𝔚,Nat.card_Icc]
          simp [sq]
      _≤2* (N:ℝ)+ (N:ℝ)*∑a∈𝒜 1 R,∑b∈𝒜 1 R,
            if Nat.gcd a b∣k then (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ)) else 0:=by
          gcongr
          have ht:R*R≤2*N:=𝕪 (2*N)
          have h5: (R:ℝ)^2≤2* (N:ℝ):=by
            rw [sq];exact_mod_cast ht
          exact h5
  have h4:∑a∈𝒜 1 R,∑b∈𝒜 1 R,
        (if Nat.gcd a b∣k then (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ)) else 0)≤
      (𝒞 (2* (N:ℝ))+1)^2*∑g∈k.divisors,(1:ℝ)/ (g:ℝ):=by
    set P:=((𝒜 1 R)×ˢ (𝒜 1 R)).filter (fun p=>Nat.gcd p.1 p.2∣k)
    set Q:=k.divisors×ˢ ((𝒜 1 R)×ˢ (𝒜 1 R))
    have hn:∑a∈𝒜 1 R,∑b∈𝒜 1 R,
          (if Nat.gcd a b∣k then (Nat.gcd a b:ℝ)/ ((a:ℝ)* (b:ℝ)) else 0)=
        ∑p∈P,(Nat.gcd p.1 p.2:ℝ)/ ((p.1:ℝ)* (p.2:ℝ)):=by
      rw [←𝓹,𝖌]
    have hr:∑q∈Q,((1:ℝ)/ (q.1:ℝ))* ((1:ℝ)/ (q.2.1:ℝ))* ((1:ℝ)/ (q.2.2:ℝ))=
        (∑a'∈𝒜 1 R,(1:ℝ)/ (a':ℝ))^2*
          ∑g∈k.divisors,(1:ℝ)/ (g:ℝ):=by
      rw [𝓦]
      simp_rw [𝓦,mul_assoc,←𝒴,←𝓊]
      ring
    have hinj:∑p∈P,(Nat.gcd p.1 p.2:ℝ)/ ((p.1:ℝ)* (p.2:ℝ))≤
        ∑q∈Q,((1:ℝ)/ (q.1:ℝ))* ((1:ℝ)/ (q.2.1:ℝ))* ((1:ℝ)/ (q.2.2:ℝ)):=by
      refine aW (fun p=> (Nat.gcd p.1 p.2,(p.1/Nat.gcd p.1 p.2,p.2/Nat.gcd p.1 p.2))) ?_ ?_ ?_ ?_
      · intro p hp _
        simp only [P,Q,𝒸,𝓧,𝒩,
          𝓁] at hp⊢
        rcases hp with ⟨⟨⟨hQ,hC⟩,⟨hR,hF⟩⟩,hH⟩
        have b1:0<Nat.gcd p.1 p.2:=𝓓 p.2 (by omega)
        have b3:1≤p.1/Nat.gcd p.1 p.2:=
          𝓶 (𝓎 (by omega) (𝓣 p.1 p.2)) b1
        have b4:1≤p.2/Nat.gcd p.1 p.2:=
          𝓶 (𝓎 (by omega) (𝓚 p.1 p.2)) b1
        exact ⟨⟨hH,by omega⟩,⟨⟨b3,𝔣 p.1 _ |>.trans hC⟩,
          ⟨b4,𝔣 p.2 _ |>.trans hF⟩⟩⟩
      · intro p₁ hp₁ _ p₂ hp₂ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hg,hB,hE⟩
        have hu:Nat.gcd p₁.1 p₁.2* (p₁.1/Nat.gcd p₁.1 p₁.2)=p₁.1:=
          𝒶 (𝓣 p₁.1 p₁.2)
        have hz:Nat.gcd p₂.1 p₂.2* (p₂.1/Nat.gcd p₂.1 p₂.2)=p₂.1:=
          𝒶 (𝓣 p₂.1 p₂.2)
        have hv:Nat.gcd p₁.1 p₁.2* (p₁.2/Nat.gcd p₁.1 p₁.2)=p₁.2:=
          𝒶 (𝓚 p₁.1 p₁.2)
        have hA:Nat.gcd p₂.1 p₂.2* (p₂.2/Nat.gcd p₂.1 p₂.2)=p₂.2:=
          𝒶 (𝓚 p₂.1 p₂.2)
        ext
        · rw [←hu,←hz,hB,hg]
        · rw [←hv,←hA,hE,hg]
      · intro q _
        positivity
      · intro p hp _
        simp only [P,𝒸,𝓧,𝒩] at hp
        have b1: (0:ℝ)< (Nat.gcd p.1 p.2:ℝ):=
          𝒹.mpr (𝓓 p.2 (by omega))
        have h6: (p.1:ℝ)=(Nat.gcd p.1 p.2:ℝ)* ((p.1/Nat.gcd p.1 p.2:ℕ):ℝ):=by
          exact_mod_cast (𝒶 (𝓣 p.1 p.2)).symm
        have hh: (p.2:ℝ)=(Nat.gcd p.1 p.2:ℝ)* ((p.2/Nat.gcd p.1 p.2:ℕ):ℝ):=by
          exact_mod_cast (𝒶 (𝓚 p.1 p.2)).symm
        have c0: ((p.1/Nat.gcd p.1 p.2:ℕ):ℝ)≠0:=by
          have :0<p.1/Nat.gcd p.1 p.2:=
            𝓶 (𝓎 (by omega) (𝓣 p.1 p.2))
              (𝓓 p.2 (by omega))
          positivity
        have e3: ((p.2/Nat.gcd p.1 p.2:ℕ):ℝ)≠0:=by
          have :0<p.2/Nat.gcd p.1 p.2:=
            𝓶 (𝓎 (by omega) (𝓚 p.1 p.2))
              (𝓓 p.2 (by omega))
          positivity
        dsimp only
        rw [h6,hh]
        field_simp [b1.ne',c0,e3]
        exact le_rfl
    rw [hn]
    refine hinj.trans ?_
    rw [hr]
    have es:∑a'∈𝒜 1 R,(1:ℝ)/ (a':ℝ)≤𝒞 (2* (N:ℝ))+1:=by
      refine (bb R).trans ?_
      have h0:max (R:ℝ) 1≤2* (N:ℝ):=by
        apply max_le
        · exact_mod_cast Nat.sqrt_le_self (2*N)
        · have : (1:ℝ)≤ (N:ℝ):=by exact_mod_cast hN
          linarith
      have b2: (0:ℝ)< max (R:ℝ) 1:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      linarith [𝒻 b2 h0]
    have gn:0≤∑a'∈𝒜 1 R,(1:ℝ)/ (a':ℝ):=
      𝓫 fun _ _=>by positivity
    have hl:0≤∑g∈k.divisors,(1:ℝ)/ (g:ℝ):=
      𝓫 fun _ _=>by positivity
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ gn es 2) hl
  have hM: (0:ℝ)≤ (N:ℝ):=𝒱 N
  nlinarith
private lemma bE {N:ℕ} (hN:1≤N):
    ∑k∈𝒜 1 N,((1:ℝ)/ (k:ℝ))*∑g∈k.divisors,(1:ℝ)/ (g:ℝ)≤
      2* (𝒞 (N:ℝ)+1):=by
  have h1:∑k∈𝒜 1 N,((1:ℝ)/ (k:ℝ))*∑g∈k.divisors,(1:ℝ)/ (g:ℝ)=
      ∑g∈𝒜 1 N,∑r∈𝒜 1 (N/g),
        ((1:ℝ)/ ((g*r:ℕ):ℝ))* ((1:ℝ)/ (g:ℝ)):=by
    simp_rw [𝒴]
    rw [𝔀,𝔀]
    refine 𝕄 (fun p=> ⟨p.2,p.1/p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨k,g⟩ hp
      simp only [𝓂,𝒩,𝓁] at hp⊢
      rcases hp with ⟨⟨h4,b4⟩,⟨b1,h3⟩⟩
      have b2:1≤g:=𝓱 b1 (by omega)
      have b3:g≤N:=le_trans (𝓎 (by omega) b1) b4
      exact ⟨⟨b2,b3⟩,⟨𝓶 (𝓎 (by omega) b1) b2,𝔓 b4⟩⟩
    · intro ⟨k₁,g₁⟩ hp₁ ⟨k₂,g₂⟩ hp₂ heq
      simp only [𝓀,𝓂,𝒩,𝓁] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff,heq_eq_eq] at heq
      rcases heq with ⟨hg,hdiv⟩
      subst hg
      have hk:k₁=k₂:=by
        rw [←𝒶 hp₁.2.1,←𝒶 hp₂.2.1,hdiv]
      subst hk
      rfl
    · intro ⟨g,r⟩ hp
      simp only [𝓀,𝓂,𝒩] at hp
      rcases hp with ⟨⟨b2,b3⟩,⟨h5,h0⟩⟩
      have e3:1≤g*r:=𝓅.mpr (mul_ne_zero (by omega) (by omega))
      have es:g*r≤N:=(𝓾 g h0).trans (𝕛 N g)
      refine ⟨⟨g*r,g⟩, ?_, ?_⟩
      · simp only [𝓀,𝓂,𝒩,𝓁]
        exact ⟨⟨e3,es⟩,⟨dvd_mul_right g r,by omega⟩⟩
      · simp [𝔱 r (by omega :0<g)]
    · intro ⟨k,g⟩ hp
      simp only [𝓂,𝓁] at hp
      dsimp only
      rw [𝒶 hp.2.1]
  rw [h1]
  calc ∑g∈𝒜 1 N,∑r∈𝒜 1 (N/g),
          ((1:ℝ)/ ((g*r:ℕ):ℝ))* ((1:ℝ)/ (g:ℝ))
      =∑g∈𝒜 1 N,((1:ℝ)/ (g:ℝ)^2)*
          ∑r∈𝒜 1 (N/g),(1:ℝ)/ (r:ℝ):=by
        refine 𝒪 rfl fun g _=> ?_
        rw [𝒴]
        refine 𝒪 rfl fun r _=> ?_
        rw [𝓖];ring
    _≤∑g∈𝒜 1 N,((1:ℝ)/ (g:ℝ)^2)* (𝒞 (N:ℝ)+1):=by
        refine 𝒲 fun g hg=> ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (bb (N/g)).trans ?_
        have hle:max ((N/g:ℕ):ℝ) 1≤ (N:ℝ):=by
          apply max_le
          · exact_mod_cast 𝔣 N g
          · exact_mod_cast hN
        have gn: (0:ℝ)< max ((N/g:ℕ):ℝ) 1:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        linarith [𝒻 gn hle]
    _=(∑g∈𝒜 1 N,(1:ℝ)/ (g:ℝ)^2)* (𝒞 (N:ℝ)+1):=by
        rw [𝓊]
    _≤2* (𝒞 (N:ℝ)+1):=by
        have c0:0≤𝒞 (N:ℝ)+1:=by
          have :=𝓈 (show (1:ℝ)≤ (N:ℝ) by exact_mod_cast hN)
          linarith
        exact mul_le_mul_of_nonneg_right (bO N) c0
private lemma bo {N:ℕ} (hN:1≤N):
    ∑k∈𝒜 1 N,((1:ℝ)/ (k:ℝ))*∑m∈𝒜 1 N,a0 m*a0 (m+k)≤
      16* (N:ℝ)* (𝒞 (2* (N:ℝ))+1)^3:=by
  have b3:1≤𝒞 (2* (N:ℝ))+1:=by
    have : (1:ℝ)≤2* (N:ℝ):=by
      have : (1:ℝ)≤ (N:ℝ):=by exact_mod_cast hN
      linarith
    linarith [𝓈 this]
  have b1:𝒞 (N:ℝ)+1≤𝒞 (2* (N:ℝ))+1:=by
    have c0: (0:ℝ)< (N:ℝ):=𝒹.mpr (by omega)
    linarith [𝒻 c0 (show (N:ℝ)≤2* (N:ℝ) by linarith)]
  calc ∑k∈𝒜 1 N,((1:ℝ)/ (k:ℝ))*∑m∈𝒜 1 N,a0 m*a0 (m+k)
      ≤∑k∈𝒜 1 N,((1:ℝ)/ (k:ℝ))*
          (8* (N:ℝ)+4* (N:ℝ)* (𝒞 (2* (N:ℝ))+1)^2*
            ∑g∈k.divisors,(1:ℝ)/ (g:ℝ)):=by
        refine 𝒲 fun k hk=> ?_
        have b2:=𝒩.mp hk
        exact mul_le_mul_of_nonneg_left (bG hN b2.1 b2.2) (by positivity)
    _=8* (N:ℝ)* (∑k∈𝒜 1 N,(1:ℝ)/ (k:ℝ))+
        4* (N:ℝ)* (𝒞 (2* (N:ℝ))+1)^2*
          (∑k∈𝒜 1 N,((1:ℝ)/ (k:ℝ))*∑g∈k.divisors,(1:ℝ)/ (g:ℝ)):=by
        simp_rw [mul_add,𝒿]
        congr 1
        · rw [𝒴]
          refine 𝒪 rfl fun k _=>by ring
        · rw [𝒴]
          refine 𝒪 rfl fun k _=>by ring
    _≤8* (N:ℝ)* (𝒞 (N:ℝ)+1)+
        4* (N:ℝ)* (𝒞 (2* (N:ℝ))+1)^2* (2* (𝒞 (N:ℝ)+1)):=by
        gcongr
        · exact aA N hN
        · exact bE hN
    _≤16* (N:ℝ)* (𝒞 (2* (N:ℝ))+1)^3:=by
        have gn: (0:ℝ)≤ (N:ℝ):=𝒱 N
        set L:=𝒞 (2* (N:ℝ))+1
        have e3:1≤L:=b3
        have es:1≤L^2:=by nlinarith
        have b4:L≤L^3:=by nlinarith
        have hA:8* (N:ℝ)* (𝒞 (N:ℝ)+1)≤8* (N:ℝ)*L^3:=by
          have h1:𝒞 (N:ℝ)+1≤L^3:=b1.trans b4
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hB:4* (N:ℝ)*L^2* (2* (𝒞 (N:ℝ)+1))≤8* (N:ℝ)*L^3:=by
          have h1:8* (N:ℝ)*L^2* (𝒞 (N:ℝ)+1)≤8* (N:ℝ)*L^2*L:=
            mul_le_mul_of_nonneg_left b1 (by positivity)
          linarith [show 4* (N:ℝ)*L^2* (2* (𝒞 (N:ℝ)+1))=
            8* (N:ℝ)*L^2* (𝒞 (N:ℝ)+1) by ring,
            show 8* (N:ℝ)*L^2*L=8* (N:ℝ)*L^3 by ring]
        linarith
private noncomputable def a2 (t:ℝ):ℂ:=
  (Complex.Gammaℝ (1/2-Complex.I* (t:ℂ))/
    Complex.Gammaℝ (1/2+Complex.I* (t:ℂ)))^2
private noncomputable def a1 (n:ℕ) (t:ℝ):ℂ:=
  ((𝔑 0 n:ℕ):ℂ)* (n:ℂ)^ (-(1/2:ℂ)-Complex.I* (t:ℂ))
private noncomputable def a3 (t:ℝ):ℂ:=
  ∑n∈𝒜 1 ⌊t/ (2*Real.pi)⌋₊,a1 n t
private noncomputable def af (t:ℝ):ℂ:=
  a3 t+a2 t*star (a3 t)
private noncomputable def aR (t:ℝ):ℝ:=
  ∑n∈𝒜 1 ⌊t/ (2*Real.pi)⌋₊,a0 n^2/ (n:ℝ)
private lemma bn {r:ℝ} (hr:0<r) (z:ℂ):
    star ((r:ℂ)^z)=(r:ℂ)^ (star z):=by
  have b1: (r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hr.ne'
  rw [𝓉 b1,𝓉 b1,
    𝓏,←𝔹,map_mul,←𝓽 hr.le,
    𝓵]
private lemma c9 (s:ℂ):
    star (Complex.Gammaℝ s)=Complex.Gammaℝ (star s):=by
  rw [Complex.Gammaℝ_def,Complex.Gammaℝ_def,star_mul',
    bn 𝕟,𝓏,←𝖃]
  simp only [map_div₀,map_neg,map_ofNat]
private lemma b8 (t:ℝ):
    Complex.Gammaℝ (1/2+Complex.I* (t:ℂ))≠0:=by
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  simp
private lemma et (t:ℝ):
    Complex.Gammaℝ (1/2-Complex.I* (t:ℂ))≠0:=by
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  simp
private lemma aY (t:ℝ):
    Complex.Gammaℝ (1/2-Complex.I* (t:ℂ))=
      star (Complex.Gammaℝ (1/2+Complex.I* (t:ℂ))):=by
  rw [c9]
  congr 1
  simp [sub_eq_add_neg]
private lemma bk (t:ℝ): ‖a2 t‖ =1:=by
  unfold a2
  rw [norm_pow,norm_div,aY,norm_star,
    div_self (norm_ne_zero_iff.mpr (b8 t)),one_pow]
private lemma iM (t:ℝ):
    star (a2 t)=
      (Complex.Gammaℝ (1/2+Complex.I* (t:ℂ))/
        Complex.Gammaℝ (1/2-Complex.I* (t:ℂ)))^2:=by
  unfold a2
  rw [star_pow,star_div₀,aY,star_star]
private lemma bD:
    Continuous (fun t:ℝ=>Complex.Gammaℝ (1/2+Complex.I* (t:ℂ))):=by
  have h1:Continuous (fun t:ℝ=> (1/2:ℂ)+Complex.I* (t:ℂ)):=by fun_prop
  unfold Complex.Gammaℝ
  refine Continuous.mul ?_ ?_
  · refine Continuous.const_cpow ?_ (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    fun_prop
  · rw [continuous_iff_continuousAt]
    intro t
    have b2: (0:ℝ)< (((1/2:ℂ)+Complex.I* (t:ℂ))/2).re:=by
      simp
    have b1:∀m:ℕ,((1/2:ℂ)+Complex.I* (t:ℂ))/2≠-m:=by
      intro m heq
      have :=congrArg 𝓻 heq
      simp at this
      linarith
    exact ContinuousAt.comp (g:=𝒢) (𝕿 _ b1)
      (by fun_prop :ContinuousAt (fun u:ℝ=> ((1/2:ℂ)+Complex.I* (u:ℂ))/2) t)
private lemma aO:Continuous a2:=by
  have b1:=bD
  have b2:Continuous (fun t:ℝ=>Complex.Gammaℝ (1/2-Complex.I* (t:ℂ))):=by
    have : (fun t:ℝ=>Complex.Gammaℝ (1/2-Complex.I* (t:ℂ)))=
        fun t:ℝ=>star (Complex.Gammaℝ (1/2+Complex.I* (t:ℂ))):=
      funext aY
    rw [this]
    exact continuous_star.comp b1
  unfold a2
  exact (b2.div b1 b8).pow 2
private lemma bY (t:ℝ):
    ‖af t‖ ^2=2* ‖a3 t‖ ^2+2* (star (a2 t)*a3 t^2).re:=by
  unfold af
  rw [←𝓛,𝕴,𝕲,
    show star (a3 t)=(starRingEnd ℂ) (a3 t) from rfl,𝕳,
    𝓛 (a2 t),bk,one_pow,one_mul,
    𝓛 (a3 t)]
  have b1:a3 t* (starRingEnd ℂ) (a2 t* (starRingEnd ℂ) (a3 t))=
      star (a2 t)*a3 t^2:=by
    simp only [map_mul,𝓏,starRingEnd_self_apply]
    ring
  rw [b1]
  ring
private lemma aB {n:ℕ} (hn:1≤n) (t:ℝ):
    a1 n t=((a0 n/𝒥 (n:ℝ):ℝ):ℂ)*
      𝒵 (-Complex.I* ((𝒞 (n:ℝ)*t:ℝ):ℂ)):=by
  unfold a1
  have b1: (0:ℝ)< (n:ℝ):=𝒹.mpr (by omega)
  have b4: (n:ℂ)≠0:=𝓳.mpr (by omega)
  have b3:𝕘 (n:ℂ)=((𝒞 (n:ℝ):ℝ):ℂ):=by
    rw [←𝔦,𝓽 b1.le]
  rw [𝓉 b4,b3]
  have b2: ((𝒞 (n:ℝ):ℝ):ℂ)* (-(1/2:ℂ)-Complex.I* (t:ℂ))=
      (((-(1/2:ℝ)*𝒞 (n:ℝ):ℝ):ℂ)+
        (-Complex.I* ((𝒞 (n:ℝ)*t:ℝ):ℂ))):=by
    push_cast;ring
  rw [b2,𝔃,←𝕯]
  have c0:𝓭 (-(1/2:ℝ)*𝒞 (n:ℝ))=(𝒥 (n:ℝ))⁻¹:=by
    rw [𝖙,𝖝 b1,←Ą]
    congr 1;ring
  rw [c0]
  push_cast
  ring
private lemma aa {n:ℕ} (hn:1≤n):Continuous (a1 n):=by
  have heq:a1 n=fun t:ℝ=> ((a0 n/𝒥 (n:ℝ):ℝ):ℂ)*
      𝒵 (-Complex.I* ((𝒞 (n:ℝ)*t:ℝ):ℂ)):=
    funext (aB hn)
  rw [heq]
  fun_prop
private lemma bQ {m n:ℕ} (hm:1≤ m) (hn:1≤n) (t:ℝ):
    a1 m t*star (a1 n t)=
      ((a0 m*a0 n/𝒥 ((m*n:ℕ):ℝ):ℝ):ℂ)*
        𝒵 (Complex.I* (((𝒞 (n:ℝ)-𝒞 (m:ℝ))*t:ℝ):ℂ)):=by
  rw [aB hm,aB hn,star_mul',𝓏,𝓵,
    ←𝔹]
  simp only [map_mul,map_neg,𝖀,𝓵,neg_neg]
  have b1:𝒵 (-Complex.I* ((𝒞 (m:ℝ)*t:ℝ):ℂ))*
      𝒵 (Complex.I* ((𝒞 (n:ℝ)*t:ℝ):ℂ))=
      𝒵 (Complex.I* (((𝒞 (n:ℝ)-𝒞 (m:ℝ))*t:ℝ):ℂ)):=by
    rw [←𝔃]
    congr 1;push_cast;ring
  rw [show ((a0 m/𝒥 (m:ℝ):ℝ):ℂ)*
      𝒵 (-Complex.I* ((𝒞 (m:ℝ)*t:ℝ):ℂ))*
      (((a0 n/𝒥 (n:ℝ):ℝ):ℂ)*
        𝒵 (Complex.I* ((𝒞 (n:ℝ)*t:ℝ):ℂ)))=
      (((a0 m/𝒥 (m:ℝ))* (a0 n/𝒥 (n:ℝ)):ℝ):ℂ)*
        (𝒵 (-Complex.I* ((𝒞 (m:ℝ)*t:ℝ):ℂ))*
          𝒵 (Complex.I* ((𝒞 (n:ℝ)*t:ℝ):ℂ))) by push_cast;ring]
  rw [b1,𝓖,𝓲 (𝒱 m)]
  congr 1;push_cast;ring
private lemma cH {m n:ℕ} (hm:1≤ m) (hn:1≤n) (t:ℝ):
    a1 m t*a1 n t=
      ((a0 m*a0 n/𝒥 ((m*n:ℕ):ℝ):ℝ):ℂ)*
        𝒵 (-Complex.I* ((𝒞 ((m*n:ℕ):ℝ)*t:ℝ):ℂ)):=by
  rw [aB hm,aB hn]
  have b1: (0:ℝ)< (m:ℝ):=𝒹.mpr (by omega)
  have b2: (0:ℝ)< (n:ℝ):=𝒹.mpr (by omega)
  have b3:𝒵 (-Complex.I* ((𝒞 (m:ℝ)*t:ℝ):ℂ))*
      𝒵 (-Complex.I* ((𝒞 (n:ℝ)*t:ℝ):ℂ))=
      𝒵 (-Complex.I* ((𝒞 ((m*n:ℕ):ℝ)*t:ℝ):ℂ)):=by
    rw [←𝔃,𝓖,𝔬 b1.ne' b2.ne']
    congr 1;push_cast;ring
  rw [show ((a0 m/𝒥 (m:ℝ):ℝ):ℂ)*
      𝒵 (-Complex.I* ((𝒞 (m:ℝ)*t:ℝ):ℂ))*
      (((a0 n/𝒥 (n:ℝ):ℝ):ℂ)*
        𝒵 (-Complex.I* ((𝒞 (n:ℝ)*t:ℝ):ℂ)))=
      (((a0 m/𝒥 (m:ℝ))* (a0 n/𝒥 (n:ℝ)):ℝ):ℂ)*
        (𝒵 (-Complex.I* ((𝒞 (m:ℝ)*t:ℝ):ℂ))*
          𝒵 (-Complex.I* ((𝒞 (n:ℝ)*t:ℝ):ℂ))) by push_cast;ring]
  rw [b3,𝓖,𝓲 (𝒱 m)]
  congr 1;push_cast;ring
private lemma fT {n:ℕ} (hn:1≤n) (t:ℝ):
    (a1 n t*star (a1 n t)).re=a0 n^2/ (n:ℝ):=by
  rw [bQ hn hn t]
  have b1: (0:ℝ)≤ (n:ℝ):=𝒱 n
  simp only [sub_self,zero_mul,𝕭,mul_zero,𝕹,mul_one,
    𝓗]
  rw [𝓖,𝖘 b1,sq]
private lemma ax {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f:ℝ→E} (hf:Continuous f) (a c T:ℝ) (b1:c≤T):
    IntervalIntegrable (𝒯 (Set.Ici a) f) volume c T:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le b1]
  exact (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
    measurableSet_Ici
private lemma aq {ι E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s:Finset ι) (f:ι→ℝ→E) {a b:ℝ}
    (hf:∀i∈s,IntervalIntegrable (f i) volume a b):
    IntervalIntegrable (fun t=>∑i∈s,f i t) volume a b:=by
  classical
  induction s using 𝖓 with
  | empty=>
    simp [intervalIntegrable_const]
  | insert i s hi ih=>
    have b1: (fun t=>∑j∈insert i s,f j t)=fun t=>f i t+∑j∈s,f j t:=by
      ext t;exact 𝖉 hi
    rw [b1]
    exact (hf i (𝖏 i s)).add
      (ih fun j hj=>hf j (𝖐 hj))
private lemma cp {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f:ℝ→E} (_hf:Continuous f) {a c T:ℝ} (b4:c≤T) (e3:a≤T):
    ∫t in c..T,𝒯 (Set.Ici a) f t=∫t in (max c a)..T,f t:=by
  have c0:max c a≤T:=max_le b4 e3
  rw [intervalIntegral.integral_of_le b4,intervalIntegral.integral_of_le c0,
    𝕢 measurableSet_Ici]
  refine 𝕣 ?_
  have es:∀ᵐ t:ℝ∂volume,t≠a:=by
    rw [𝕨]
    simp
  filter_upwards [es] with t ht
  rw [eq_iff_iff]
  change t∈Set.Ioc c T∩Set.Ici a↔t∈Set.Ioc (max c a) T
  simp only [Set.mem_inter_iff,𝓪,𝓜,max_lt_iff]
  constructor
  · rintro ⟨⟨b2,b3⟩,b1⟩
    exact ⟨⟨b2,lt_of_le_of_ne b1 ht.symm⟩,b3⟩
  · rintro ⟨⟨b2,b1⟩,b3⟩
    exact ⟨⟨b2,b3⟩,b1.le⟩
private lemma aI {T t:ℝ} (gn:0≤t) (h0:t≤T):
    a3 t=∑n∈𝒜 1 ⌊T/ (2*Real.pi)⌋₊,
      𝒯 (Set.Ici (2*Real.pi* (n:ℝ))) (a1 n) t:=by
  have b1: (0:ℝ)<2*Real.pi:=by positivity
  have b4:𝒜 1 ⌊t/ (2*Real.pi)⌋₊⊆𝒜 1 ⌊T/ (2*Real.pi)⌋₊:=by
    intro n hn
    rw [𝒩] at hn⊢
    exact ⟨hn.1,hn.2.trans (𝕜 (div_le_div_of_nonneg_right h0 b1.le))⟩
  unfold a3
  rw [←𝔶 b4]
  · refine 𝒪 rfl fun n hn=> ?_
    have es:n≤ ⌊t/ (2*Real.pi)⌋₊:=(𝒩.mp hn).2
    have hle: (n:ℝ)≤t/ (2*Real.pi):=(𝓑 (div_nonneg gn b1.le)).mp es
    have b3:t∈Set.Ici (2*Real.pi* (n:ℝ)):=by
      rw [𝓜]
      have :=(le_div_iff₀ b1).mp hle
      linarith
    rw [𝒽 b3]
  · intro n _ hnot
    have c0: ⌊t/ (2*Real.pi)⌋₊<n:=by
      simp only [𝒩,not_and_or,not_le] at hnot
      rcases hnot with h1 | h2
      · exfalso;have :=(𝒩.mp ‹_›).1;omega
      · exact h2
    have b2:t∉Set.Ici (2*Real.pi* (n:ℝ)):=by
      rw [𝓜,not_le]
      have e3:t/ (2*Real.pi)< (n:ℝ):=
        lt_of_lt_of_le (𝔒 _) (by exact_mod_cast c0)
      have :=(div_lt_iff₀ b1).mp e3
      linarith
    rw [𝒾 b2]
private lemma cw {T t:ℝ} (gn:0≤t) (h0:t≤T):
    aR t=∑n∈𝒜 1 ⌊T/ (2*Real.pi)⌋₊,
      𝒯 (Set.Ici (2*Real.pi* (n:ℝ))) (fun _=>a0 n^2/ (n:ℝ)) t:=by
  have b1: (0:ℝ)<2*Real.pi:=by positivity
  have b4:𝒜 1 ⌊t/ (2*Real.pi)⌋₊⊆𝒜 1 ⌊T/ (2*Real.pi)⌋₊:=by
    intro n hn
    rw [𝒩] at hn⊢
    exact ⟨hn.1,hn.2.trans (𝕜 (div_le_div_of_nonneg_right h0 b1.le))⟩
  unfold aR
  rw [←𝔶 b4]
  · refine 𝒪 rfl fun n hn=> ?_
    have es:n≤ ⌊t/ (2*Real.pi)⌋₊:=(𝒩.mp hn).2
    have hle: (n:ℝ)≤t/ (2*Real.pi):=(𝓑 (div_nonneg gn b1.le)).mp es
    have b3:t∈Set.Ici (2*Real.pi* (n:ℝ)):=by
      rw [𝓜]
      have :=(le_div_iff₀ b1).mp hle
      linarith
    rw [𝒽 b3]
  · intro n _ hnot
    have c0: ⌊t/ (2*Real.pi)⌋₊<n:=by
      simp only [𝒩,not_and_or,not_le] at hnot
      rcases hnot with h1 | h2
      · exfalso;have :=(𝒩.mp ‹_›).1;omega
      · exact h2
    have b2:t∉Set.Ici (2*Real.pi* (n:ℝ)):=by
      rw [𝓜,not_le]
      have e3:t/ (2*Real.pi)< (n:ℝ):=
        lt_of_lt_of_le (𝔒 _) (by exact_mod_cast c0)
      have :=(div_lt_iff₀ b1).mp e3
      linarith
    rw [𝒾 b2]
private lemma aU {a b:ℝ} (f g:ℝ→ℂ) (t:ℝ):
    𝒯 (Set.Ici a) f t*𝒯 (Set.Ici b) g t=
      𝒯 (Set.Ici (max a b)) (fun u=>f u*g u) t:=by
  by_cases ha:a≤t<;>by_cases hb:b≤t
  · have b1:max a b≤t:=max_le ha hb
    simp [𝒯,𝓜,ha,hb,b1]
  · have b1:¬ (max a b≤t):=fun h=>hb ((le_max_right a b).trans h)
    simp [𝒯,𝓜,ha,hb,b1]
  · have b1:¬ (max a b≤t):=fun h=>ha ((le_max_left a b).trans h)
    simp [𝒯,𝓜,ha,hb,b1]
  · have b1:¬ (max a b≤t):=fun h=>ha ((le_max_left a b).trans h)
    simp [𝒯,𝓜,ha,hb,b1]
private lemma cu {c T:ℝ} (b2:0≤c) (b1:c≤T):
    IntervalIntegrable a3 volume c T:=by
  set N:=⌊T/ (2*Real.pi)⌋₊
  have hsum:IntervalIntegrable
      (fun t=>∑n∈𝒜 1 N,𝒯 (Set.Ici (2*Real.pi* (n:ℝ))) (a1 n) t)
      volume c T:=by
    refine aq (𝒜 1 N) _ fun n hn=> ?_
    exact ax (aa (𝒩.mp hn).1) _ c T b1
  refine hsum.congr_ae (𝓃 measurableSet_uIoc fun t ht=> ?_)
  rw [𝓯 b1] at ht
  exact (aI (b2.trans ht.1.le) ht.2).symm
private lemma ba (z:ℂ): ‖z‖ ^2=(z*star z).re:=by
  rw [←𝓛,𝔈,𝓙]
  simp
private lemma bB {c T:ℝ} (b4:0≤c) (b1:c≤T):
    IntervalIntegrable (fun t=> ‖a3 t‖ ^2) volume c T:=by
  set N:=⌊T/ (2*Real.pi)⌋₊
  have hsum:IntervalIntegrable
      (fun t=>∑m∈𝒜 1 N,∑n∈𝒜 1 N,
        𝒯 (Set.Ici (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))
          (fun u=> (a1 m u*star (a1 n u)).re) t) volume c T:=by
    refine aq (𝒜 1 N) _ fun m hm=>
      aq (𝒜 1 N) _ fun n hn=> ?_
    have b2:Continuous (fun u=> (a1 m u*star (a1 n u)).re):=
      𝒷.comp ((aa (𝒩.mp hm).1).mul
        (continuous_star.comp (aa (𝒩.mp hn).1)))
    exact ax b2 _ c T b1
  refine hsum.congr_ae (𝓃 measurableSet_uIoc fun t ht=> ?_)
  rw [𝓯 b1] at ht
  dsimp only
  have hD:=aI (b4.trans ht.1.le) ht.2
  rw [ba,hD,star_sum,𝓊]
  simp_rw [𝒴,𝓼]
  refine 𝒪 rfl fun m _=>𝒪 rfl fun n _=> ?_
  have b3:star (𝒯 (Set.Ici (2*Real.pi* (n:ℝ))) (a1 n) t)=
      𝒯 (Set.Ici (2*Real.pi* (n:ℝ))) (fun u=>star (a1 n u)) t:=by
    by_cases h:t∈Set.Ici (2*Real.pi* (n:ℝ))<;>simp [𝒯,h]
  rw [b3,aU]
  by_cases h:t∈Set.Ici (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))<;>
    simp [𝒯,h]
private lemma b9 {c T:ℝ} (b3:0≤c) (b1:c≤T):
    IntervalIntegrable (fun t=> (star (a2 t)*a3 t^2).re) volume c T:=by
  set N:=⌊T/ (2*Real.pi)⌋₊
  have hsum:IntervalIntegrable
      (fun t=>∑m∈𝒜 1 N,∑n∈𝒜 1 N,
        𝒯 (Set.Ici (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))
          (fun u=> (star (a2 u)* (a1 m u*a1 n u)).re) t) volume c T:=by
    refine aq (𝒜 1 N) _ fun m hm=>
      aq (𝒜 1 N) _ fun n hn=> ?_
    have b2:Continuous (fun u=> (star (a2 u)* (a1 m u*a1 n u)).re):=
      𝒷.comp ((continuous_star.comp aO).mul
        ((aa (𝒩.mp hm).1).mul
          (aa (𝒩.mp hn).1)))
    exact ax b2 _ c T b1
  refine hsum.congr_ae (𝓃 measurableSet_uIoc fun t ht=> ?_)
  rw [𝓯 b1] at ht
  dsimp only
  have hD:=aI (b3.trans ht.1.le) ht.2
  rw [hD,sq,𝓊,𝒴]
  simp_rw [𝒴,𝓼]
  refine 𝒪 rfl fun m _=>𝒪 rfl fun n _=> ?_
  rw [aU]
  by_cases h:t∈Set.Ici (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))<;>
    simp [𝒯,h]
private lemma ek {c T:ℝ} (b2:0≤c) (b1:c≤T):
    IntervalIntegrable aR volume c T:=by
  set N:=⌊T/ (2*Real.pi)⌋₊
  have hsum:IntervalIntegrable
      (fun t=>∑n∈𝒜 1 N,
        𝒯 (Set.Ici (2*Real.pi* (n:ℝ))) (fun _=>a0 n^2/ (n:ℝ)) t)
      volume c T:=by
    refine aq (𝒜 1 N) _ fun n _=> ?_
    exact ax continuous_const _ c T b1
  refine hsum.congr_ae (𝓃 measurableSet_uIoc fun t ht=> ?_)
  rw [𝓯 b1] at ht
  exact (cw (b2.trans ht.1.le) ht.2).symm
private lemma eY {T₀ T:ℝ} (c0:0≤T₀) (hT:T₀≤T):
    (∫t in (0:ℝ)..T, ‖af t‖ ^2)-2* (∫t in (0:ℝ)..T,aR t)=
      2* (∑m∈𝒜 1 ⌊T/ (2*Real.pi)⌋₊,∑n∈𝒜 1 ⌊T/ (2*Real.pi)⌋₊,
        if m≠n then
          ∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
            (a1 m t*star (a1 n t)).re
        else 0)+
      2* (∫t in (0:ℝ)..T₀,(star (a2 t)*a3 t^2).re)+
      2* (∑m∈𝒜 1 ⌊T/ (2*Real.pi)⌋₊,∑n∈𝒜 1 ⌊T/ (2*Real.pi)⌋₊,
        ∫t in (max T₀ (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
          (star (a2 t)* (a1 m t*a1 n t)).re):=by
  have b1:0≤T:=c0.trans hT
  set N:=⌊T/ (2*Real.pi)⌋₊
  have b3: (0:ℝ)<2*Real.pi:=by positivity
  have hu: (fun t=> ‖af t‖ ^2)=fun t=>
      2* ‖a3 t‖ ^2+2* (star (a2 t)*a3 t^2).re:=
    funext bY
  have h3:=bB le_rfl b1
  have hr:=b9 le_rfl b1
  have h5:=ek le_rfl b1
  rw [hu,intervalIntegral.integral_add (h3.const_mul 2) (hr.const_mul 2),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have h6: (∫t in (0:ℝ)..T,(star (a2 t)*a3 t^2).re)=
      (∫t in (0:ℝ)..T₀,(star (a2 t)*a3 t^2).re)+
      (∫t in T₀..T,(star (a2 t)*a3 t^2).re):=
    (intervalIntegral.integral_add_adjacent_intervals
      (b9 le_rfl c0) (b9 c0 hT)).symm
  have hB: (∫t in (0:ℝ)..T, ‖a3 t‖ ^2)- (∫t in (0:ℝ)..T,aR t)=
      ∑m∈𝒜 1 N,∑n∈𝒜 1 N,
        if m≠n then
          ∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
            (a1 m t*star (a1 n t)).re
        else 0:=by
    rw [←intervalIntegral.integral_sub h3 h5]
    have e3:∫t in (0:ℝ)..T,(‖a3 t‖ ^2-aR t)=
        ∫t in (0:ℝ)..T,∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          if m≠n then
            𝒯 (Set.Ici (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))
              (fun u=> (a1 m u*star (a1 n u)).re) t
          else 0:=by
      refine intervalIntegral.integral_congr_ae (𝔍 fun t ht=> ?_)
      rw [𝓯 b1] at ht
      have hD:=aI ht.1.le ht.2
      have hv:=cw ht.1.le ht.2
      rw [ba,hD,star_sum,𝓊]
      simp_rw [𝒴,𝓼]
      rw [hv,←𝔨]
      refine 𝒪 rfl fun m hm=> ?_
      have hh: (∑n∈𝒜 1 N,
            (𝒯 (Set.Ici (2*Real.pi* (m:ℝ))) (a1 m) t*
              star (𝒯 (Set.Ici (2*Real.pi* (n:ℝ))) (a1 n) t)).re)-
          𝒯 (Set.Ici (2*Real.pi* (m:ℝ))) (fun _=>a0 m^2/ (m:ℝ)) t=
          ∑n∈𝒜 1 N,if m≠n then
            𝒯 (Set.Ici (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))
              (fun u=> (a1 m u*star (a1 n u)).re) t
          else 0:=by
        rw [←𝔳 _ _ hm]
        have h4:
            (𝒯 (Set.Ici (2*Real.pi* (m:ℝ))) (a1 m) t*
              star (𝒯 (Set.Ici (2*Real.pi* (m:ℝ))) (a1 m) t)).re=
            𝒯 (Set.Ici (2*Real.pi* (m:ℝ))) (fun _=>a0 m^2/ (m:ℝ)) t:=by
          by_cases es:t∈Set.Ici (2*Real.pi* (m:ℝ))
          · rw [𝒽 es,𝒽 es]
            exact fT (𝒩.mp hm).1 t
          · simp [𝒯,es]
        rw [h4,add_sub_cancel_left]
        rw [←𝔳 _ _ hm]
        simp only [ne_eq,not_true_eq_false,↓reduceIte,zero_add]
        refine 𝒪 rfl fun n hn=> ?_
        have hC:m≠n:=(𝖒.mp hn).1.symm
        rw [if_pos hC]
        have hA:star (𝒯 (Set.Ici (2*Real.pi* (n:ℝ))) (a1 n) t)=
            𝒯 (Set.Ici (2*Real.pi* (n:ℝ))) (fun u=>star (a1 n u)) t:=by
          by_cases h:t∈Set.Ici (2*Real.pi* (n:ℝ))<;>simp [𝒯,h]
        rw [hA,aU]
        by_cases h:t∈Set.Ici (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))<;>
          simp [𝒯,h]
      exact hh
    rw [e3]
    rw [intervalIntegral.integral_finsetSum]
    · refine 𝒪 rfl fun m hm=> ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine 𝒪 rfl fun n hn=> ?_
        by_cases b4:m≠n
        · simp only [if_pos b4]
          have b2:Continuous (fun u=> (a1 m u*star (a1 n u)).re):=
            𝒷.comp ((aa (𝒩.mp hm).1).mul
              (continuous_star.comp (aa (𝒩.mp hn).1)))
          have gn:2*Real.pi* (m:ℝ)≤T:=by
            have h1: (m:ℝ)≤T/ (2*Real.pi):=
              (𝓑 (div_nonneg b1 b3.le)).mp (𝒩.mp hm).2
            linarith [(le_div_iff₀ b3).mp h1]
          have h0:2*Real.pi* (n:ℝ)≤T:=by
            have h1: (n:ℝ)≤T/ (2*Real.pi):=
              (𝓑 (div_nonneg b1 b3.le)).mp (𝒩.mp hn).2
            linarith [(le_div_iff₀ b3).mp h1]
          rw [cp b2 b1 (max_le gn h0)]
          have hz:max (0:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))=
              max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)):=
            max_eq_right (le_trans (by positivity) (le_max_left _ _))
          rw [hz]
        · simp [b4]
      · intro n hn
        by_cases b4:m≠n
        · simp only [if_pos b4]
          have b2:Continuous (fun u=> (a1 m u*star (a1 n u)).re):=
            𝒷.comp ((aa (𝒩.mp hm).1).mul
              (continuous_star.comp (aa (𝒩.mp hn).1)))
          exact ax b2 _ 0 T b1
        · simp [b4]
    · intro m hm
      refine aq (𝒜 1 N) _ fun n hn=> ?_
      by_cases b4:m≠n
      · simp only [if_pos b4]
        have b2:Continuous (fun u=> (a1 m u*star (a1 n u)).re):=
          𝒷.comp ((aa (𝒩.mp hm).1).mul
            (continuous_star.comp (aa (𝒩.mp hn).1)))
        exact ax b2 _ 0 T b1
      · simp [b4]
  have hl: (∫t in T₀..T,(star (a2 t)*a3 t^2).re)=
      ∑m∈𝒜 1 N,∑n∈𝒜 1 N,
        ∫t in (max T₀ (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
          (star (a2 t)* (a1 m t*a1 n t)).re:=by
    have e3:∫t in T₀..T,(star (a2 t)*a3 t^2).re=
        ∫t in T₀..T,∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          𝒯 (Set.Ici (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))
            (fun u=> (star (a2 u)* (a1 m u*a1 n u)).re) t:=by
      refine intervalIntegral.integral_congr_ae (𝔍 fun t ht=> ?_)
      rw [𝓯 hT] at ht
      have hD:=aI (c0.trans ht.1.le) ht.2
      rw [hD,sq,𝓊,𝒴]
      simp_rw [𝒴,𝓼]
      refine 𝒪 rfl fun m _=>𝒪 rfl fun n _=> ?_
      rw [aU]
      by_cases h:t∈Set.Ici (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))<;>
        simp [𝒯,h]
    rw [e3]
    rw [intervalIntegral.integral_finsetSum]
    · refine 𝒪 rfl fun m hm=> ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine 𝒪 rfl fun n hn=> ?_
        have b2:Continuous (fun u=> (star (a2 u)* (a1 m u*a1 n u)).re):=
          𝒷.comp ((continuous_star.comp aO).mul
            ((aa (𝒩.mp hm).1).mul
              (aa (𝒩.mp hn).1)))
        have gn:2*Real.pi* (m:ℝ)≤T:=by
          have h1: (m:ℝ)≤T/ (2*Real.pi):=
            (𝓑 (div_nonneg b1 b3.le)).mp (𝒩.mp hm).2
          linarith [(le_div_iff₀ b3).mp h1]
        have h0:2*Real.pi* (n:ℝ)≤T:=by
          have h1: (n:ℝ)≤T/ (2*Real.pi):=
            (𝓑 (div_nonneg b1 b3.le)).mp (𝒩.mp hn).2
          linarith [(le_div_iff₀ b3).mp h1]
        exact cp b2 hT (max_le gn h0)
      · intro n hn
        have b2:Continuous (fun u=> (star (a2 u)* (a1 m u*a1 n u)).re):=
          𝒷.comp ((continuous_star.comp aO).mul
            ((aa (𝒩.mp hm).1).mul
              (aa (𝒩.mp hn).1)))
        exact ax b2 _ T₀ T hT
    · intro m hm
      refine aq (𝒜 1 N) _ fun n hn=> ?_
      have b2:Continuous (fun u=> (star (a2 u)* (a1 m u*a1 n u)).re):=
        𝒷.comp ((continuous_star.comp aO).mul
          ((aa (𝒩.mp hm).1).mul
            (aa (𝒩.mp hn).1)))
      exact ax b2 _ T₀ T hT
  rw [h6,hl]
  linarith [hB]
private def ah:Set ℂ:={s:ℂ | 0<s.re}
private lemma aK:IsOpen ah:=
  𝒷.isOpen_preimage _ isOpen_Ioi
private lemma e7 {s:ℂ} (hs:0<s.re) {n:ℕ} (hn:n≠0):
    𝒬 s n=
      ∫x in Set.Ioi (0:ℝ),
        𝒯 (Set.Ioc 0 (n:ℝ))
          (fun x:ℝ=> (((1-x/ (n:ℝ))^n:ℝ):ℂ)* (x:ℂ)^ (s-1)) x:=by
  rw [𝖄 hs hn,
    𝕦 measurableSet_Ioc,
    intervalIntegral.integral_of_le (𝒱 n),
    Measure.restrict_restrict_of_subset 𝔯]
private lemma bC {s:ℂ} (hs:0<s.re) (n:ℕ):
    IntegrableOn
      (𝒯 (Set.Ioc 0 (n:ℝ))
        (fun x:ℝ=> (((1-x/ (n:ℝ))^n:ℝ):ℂ)* (x:ℂ)^ (s-1)))
      (Set.Ioi (0:ℝ)) volume:=by
  rw [IntegrableOn,integrable_indicator_iff measurableSet_Ioc,IntegrableOn,
    Measure.restrict_restrict_of_subset 𝔯,←IntegrableOn,
    ←intervalIntegrable_iff_integrableOn_Ioc_of_le (𝒱 n)]
  apply IntervalIntegrable.continuousOn_mul
  · refine intervalIntegral.intervalIntegrable_cpow' ?_
    simp [hs]
  · fun_prop
private lemma eg {a b:ℝ} (ha:0<a) (hab:a≤b)
    {s:ℂ} (hB:a≤ s.re) (hE:s.re≤b) {n:ℕ} (hn:n≠0):
    ‖𝒢 s-𝒬 s n‖ ≤
      (𝒢 (a:ℂ)-𝒬 (a:ℂ) n).re+
      (𝒢 (b:ℂ)-𝒬 (b:ℂ) n).re:=by
  have hs:0<s.re:=lt_of_lt_of_le ha hB
  have hb:0<b:=lt_of_lt_of_le ha hab
  let gn:ℝ→ℝ:=fun x=>
    𝓭 (-x)-𝒯 (Set.Ioc 0 (n:ℝ)) (fun u=> (1-u/ (n:ℝ))^n) x
  have es:∀x:ℝ,0<x→0≤gn x:=by
    intro x hx
    dsimp [gn]
    by_cases b1:x≤ (n:ℝ)
    · rw [𝒽 (𝓪.mpr ⟨hx,b1⟩)]
      linarith [𝖞 b1]
    · rw [𝒾 (fun h=>b1 h.2),sub_zero]
      exact (𝔮 _).le
  have e3:∀ {z:ℂ} (hz:0<z.re),
      𝒢 z-𝒬 z n=
        ∫x in Set.Ioi (0:ℝ),(gn x:ℂ)* (x:ℂ)^ (z-1):=by
    intro z hz
    rw [𝖂 hz,𝖅,e7 hz hn,
      ←𝕥 (𝓩 hz)
        (bC hz n)]
    refine 𝔄 measurableSet_Ioi fun x hx=> ?_
    dsimp [gn]
    by_cases b1:x≤ (n:ℝ)
    · rw [𝒽 (𝓪.mpr ⟨hx,b1⟩),
        𝒽 (𝓪.mpr ⟨hx,b1⟩)]
      push_cast;ring
    · rw [𝒾 (fun h=>b1 h.2),
        𝒾 (fun h=>b1 h.2)]
      simp
  have c0:∀ {r:ℝ} (hr:0<r),
      IntegrableOn (fun x:ℝ=>gn x*x^ (r-1)) (Set.Ioi (0:ℝ)) volume∧
      (𝒢 (r:ℂ)-𝒬 (r:ℂ) n).re=
        ∫x in Set.Ioi (0:ℝ),gn x*x^ (r-1):=by
    intro r hr
    have b3:0< (r:ℂ).re:=by simpa using hr
    have hA:=e3 b3
    have hl:IntegrableOn (fun x:ℝ=> (gn x:ℂ)* (x:ℂ)^ ((r:ℂ)-1))
        (Set.Ioi (0:ℝ)) volume:=by
      refine ((𝓩 b3).sub
        (bC b3 n)).congr_fun ?_ measurableSet_Ioi
      intro x hx
      dsimp [gn]
      by_cases b1:x≤ (n:ℝ)
      · rw [𝒽 (𝓪.mpr ⟨hx,b1⟩),
          𝒽 (𝓪.mpr ⟨hx,b1⟩)]
        push_cast;ring
      · rw [𝒾 (fun h=>b1 h.2),
          𝒾 (fun h=>b1 h.2)]
        simp
    have h5:Set.EqOn (fun x:ℝ=> (gn x:ℂ)* (x:ℂ)^ ((r:ℂ)-1))
        (fun x:ℝ=> ((gn x*x^ (r-1):ℝ):ℂ)) (Set.Ioi (0:ℝ)):=by
      intro x hx
      dsimp only
      rw [show (r:ℂ)-1=((r-1:ℝ):ℂ) by push_cast;rfl,
        ←𝕰 (𝕩.mp hx).le,𝕮]
    have h0:IntegrableOn (fun x:ℝ=> ((gn x*x^ (r-1):ℝ):ℂ))
        (Set.Ioi (0:ℝ)) volume:=
      hl.congr_fun h5 measurableSet_Ioi
    have ht:IntegrableOn (fun x:ℝ=>gn x*x^ (r-1)) (Set.Ioi (0:ℝ)) volume:=by
      change Integrable (fun x:ℝ=>gn x*x^ (r-1)) (volume.restrict (Set.Ioi (0:ℝ)))
      simpa only [RCLike.re_to_complex,𝓗] using h0.re
    refine ⟨ht, ?_⟩
    rw [hA,𝔄 measurableSet_Ioi h5]
    have hh:=𝔐.integral_comp_comm h0
    simpa only [𝕬,𝓗] using hh.symm
  obtain ⟨h3,hu⟩:=c0 ha
  obtain ⟨h4,hv⟩:=c0 hb
  rw [e3 hs,hu,hv,←𝕧 h3 h4]
  refine (𝕤 _).trans ?_
  have h6:IntegrableOn (fun x:ℝ=> ‖(gn x:ℂ)* (x:ℂ)^ (s-1)‖)
      (Set.Ioi (0:ℝ)) volume:=by
    have hC:IntegrableOn (fun x:ℝ=> (gn x:ℂ)* (x:ℂ)^ (s-1))
        (Set.Ioi (0:ℝ)) volume:=by
      refine ((𝓩 hs).sub
        (bC hs n)).congr_fun ?_ measurableSet_Ioi
      intro x hx
      dsimp [gn]
      by_cases b1:x≤ (n:ℝ)
      · rw [𝒽 (𝓪.mpr ⟨hx,b1⟩),
          𝒽 (𝓪.mpr ⟨hx,b1⟩)]
        push_cast;ring
      · rw [𝒾 (fun h=>b1 h.2),
          𝒾 (fun h=>b1 h.2)]
        simp
    exact hC.norm
  refine 𝕡 h6 (h3.add h4) measurableSet_Ioi fun x hx=> ?_
  have b2:0<x:=𝕩.mp hx
  rw [norm_mul,𝓌,𝓆,abs_of_nonneg (es x b2),
    𝕱 b2,𝕆,𝔜,←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (es x b2)
  rcases le_or_gt x 1 with b4 | b4
  · have hle:x^ (s.re-1)≤x^ (a-1):=
      𝖜 b2 b4 (by linarith)
    linarith [𝕎 b2.le (b-1)]
  · have hle:x^ (s.re-1)≤x^ (b-1):=
      𝖛 b4.le (by linarith)
    linarith [𝕎 b2.le (a-1)]
private lemma dY:
    TendstoLocallyUniformlyOn (fun n s=>𝒬 s n) 𝒢 atTop ah:=by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact aK]
  intro K h6 hK
  rcases K.eq_empty_or_nonempty with rfl | b2
  · simp [TendstoUniformlyOn]
  obtain ⟨h5,e3,b1⟩:=hK.exists_isMinOn b2 𝒷.continuousOn
  obtain ⟨h4,c0,h3⟩:=hK.exists_isMaxOn b2 𝒷.continuousOn
  set a:=h5.re
  set b:=h4.re
  have ha:0<a:=h6 e3
  have hab:a≤b:=b1 c0
  have es:Tendsto (fun n=> (𝒢 (a:ℂ)-𝒬 (a:ℂ) n).re)
      atTop (𝓝 0):=by
    have h1:=(𝔗 (a:ℂ)).const_sub (𝒢 (a:ℂ))
    rw [sub_self] at h1
    simpa only [𝓿,𝓥] using (𝒷.tendsto 0).comp h1
  have gn:Tendsto (fun n=> (𝒢 (b:ℂ)-𝒬 (b:ℂ) n).re)
      atTop (𝓝 0):=by
    have h1:=(𝔗 (b:ℂ)).const_sub (𝒢 (b:ℂ))
    rw [sub_self] at h1
    simpa only [𝓿,𝓥] using (𝒷.tendsto 0).comp h1
  have b4:Tendsto
      (fun n=> (𝒢 (a:ℂ)-𝒬 (a:ℂ) n).re+
        (𝒢 (b:ℂ)-𝒬 (b:ℂ) n).re) atTop (𝓝 0):=by
    simpa using es.add gn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hh:=b4.eventually (Iio_mem_nhds hε)
  filter_upwards [hh,eventually_ne_atTop 0] with n h0 hl s b3
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (eg ha hab (b1 b3) (h3 b3) hl) h0
private noncomputable def ay (n:ℕ) (s:ℂ):ℂ:=
  ((𝒞 (n:ℝ):ℝ):ℂ)-∑j∈𝒰 (n+1),(s+ (j:ℂ))⁻¹
private lemma ez {n:ℕ} (hn:n≠0):
    DifferentiableOn ℂ (fun s=>𝒬 s n) ah:=by
  intro s hs
  unfold 𝒬
  have b1: (∏j∈𝒰 (n+1),(s+ (j:ℂ)))≠0:=by
    rw [𝔥]
    intro j _ h0
    have :=congrArg 𝓻 h0
    simp only [𝓨,𝓒,𝓥] at this
    have : (0:ℝ)<s.re:=hs
    have : (0:ℝ)≤ (j:ℝ):=𝒱 j
    linarith
  have b3:DifferentiableAt ℂ (fun z:ℂ=> (n:ℂ)^z* (𝓴 n:ℂ)) s:=by
    refine (DifferentiableAt.const_cpow differentiableAt_id
      (Or.inl (𝓳.mpr hn))).mul (differentiableAt_const _)
  have b2:DifferentiableAt ℂ (fun z:ℂ=>∏j∈𝒰 (n+1),(z+ (j:ℂ))) s:=by
    induction (n+1) with
    | zero=>simp [differentiableAt_const]
    | succ k ih=>
      simp_rw [𝔩]
      exact ih.mul (differentiableAt_id.add (differentiableAt_const _))
  exact (b3.div b2 b1).differentiableWithinAt
private lemma fp {n:ℕ} (hn:n≠0) {s:ℂ} (hs:s∈ah):
    logDeriv (fun z=>𝒬 z n) s=ay n s:=by
  have b1: (n:ℂ)≠0:=𝓳.mpr hn
  have b4: (𝓴 n:ℂ)≠0:=𝓳.mpr (Nat.factorial_ne_zero n)
  have b3: (n:ℂ)^s≠0:=by
    rw [𝓉 b1]
    exact 𝕺 _
  have b2:∀j∈𝒰 (n+1),s+ (j:ℂ)≠0:=by
    intro j _ h0
    have :=congrArg 𝓻 h0
    simp only [𝓨,𝓒,𝓥] at this
    have : (0:ℝ)<s.re:=hs
    have : (0:ℝ)≤ (j:ℝ):=𝒱 j
    linarith
  have gn: (∏j∈𝒰 (n+1),(s+ (j:ℂ)))≠0:=
    𝔥.mpr b2
  have es:DifferentiableAt ℂ (fun z:ℂ=> (n:ℂ)^z) s:=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl b1)
  have c0:DifferentiableAt ℂ (fun z:ℂ=>∏j∈𝒰 (n+1),(z+ (j:ℂ))) s:=by
    induction (n+1) with
    | zero=>simp [differentiableAt_const]
    | succ k ih=>
      simp_rw [𝔩]
      exact ih.mul (differentiableAt_id.add (differentiableAt_const _))
  have e3:DifferentiableAt ℂ (fun z:ℂ=> (n:ℂ)^z* (𝓴 n:ℂ)) s:=
    es.mul (differentiableAt_const _)
  have hdiv:=logDeriv_div
    (f:=fun z:ℂ=> (n:ℂ)^z* (𝓴 n:ℂ))
    (g:=fun z:ℂ=>∏j∈𝒰 (n+1),(z+ (j:ℂ)))
    s (mul_ne_zero b3 b4) gn e3 c0
  change logDeriv (fun z=> (n:ℂ)^z* (𝓴 n:ℂ)/
    ∏j∈𝒰 (n+1),(z+ (j:ℂ))) s=ay n s
  rw [hdiv,logDeriv_mul_const (f:=fun z:ℂ=> (n:ℂ)^z) s (𝓴 n:ℂ) b4,
    logDeriv_prod b2 (fun j _=>differentiableAt_id.add (differentiableAt_const _))]
  have h3:logDeriv (fun z:ℂ=> (n:ℂ)^z) s=((𝒞 (n:ℝ):ℝ):ℂ):=by
    rw [logDeriv_apply]
    have hd:HasDerivAt (fun z:ℂ=> (n:ℂ)^z) ((n:ℂ)^s*𝕘 (n:ℂ)) s:=by
      simpa using (hasDerivAt_id s).const_cpow (Or.inl b1)
    rw [hd.deriv,mul_div_cancel_left₀ _ b3,←𝔦,
      ←𝓽 (𝒱 n)]
  have h4:∀j∈𝒰 (n+1),
      logDeriv (fun z:ℂ=>z+ (j:ℂ)) s=(s+ (j:ℂ))⁻¹:=by
    intro j _
    rw [logDeriv_apply]
    have hd:HasDerivAt (fun z:ℂ=>z+ (j:ℂ)) 1 s:=by
      simpa using (hasDerivAt_id s).add_const (j:ℂ)
    rw [hd.deriv,one_div]
  rw [h3,𝒪 rfl h4]
  rfl
private lemma b7:
    TendstoLocallyUniformlyOn ay 𝒳 atTop ah:=by
  have hF:=dY
  have b3:∀ᶠ n in atTop,DifferentiableOn ℂ (fun s=>𝒬 s n) ah:=by
    filter_upwards [eventually_ne_atTop 0] with n hn using ez hn
  have c0:TendstoLocallyUniformlyOn (fun n s=>deriv (fun z=>𝒬 z n) s)
      (deriv 𝒢) atTop ah:=
    hF.deriv b3 aK
  have ht:DifferentiableOn ℂ 𝒢 ah:=
    hF.differentiableOn b3 aK
  have hl:ContinuousOn (deriv 𝒢) ah:=
    c0.continuousOn (𝕗 (by
      filter_upwards [b3] with n hn
      exact (hn.deriv aK).continuousOn))
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact aK] at hF c0⊢
  intro K b1 hK
  rcases K.eq_empty_or_nonempty with rfl | h0
  · simp [TendstoUniformlyOn]
  have hr:ContinuousOn 𝒢 K:=ht.continuousOn.mono b1
  have h6:ContinuousOn (deriv 𝒢) K:=hl.mono b1
  obtain ⟨s0,hN,hC⟩:=hK.exists_isMinOn h0 (continuous_norm.comp_continuousOn hr)
  obtain ⟨s1,ih,hE⟩:=hK.exists_isMaxOn h0 (continuous_norm.comp_continuousOn h6)
  set δ:= ‖𝒢 s0‖
  have h4:0<δ:=norm_pos_iff.mpr (𝓍 (b1 hN))
  set M:=max ‖deriv 𝒢 s1‖ 1
  have hM:0<M:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h3:=hF K b1 hK
  have gn:=c0 K b1 hK
  rw [Metric.tendstoUniformlyOn_iff] at h3 gn⊢
  intro ε hε
  have h1:=h3 (min (δ/2) (ε*δ^2/ (4*M))) (lt_min (by positivity) (by positivity))
  have h2:=gn (ε*δ/4) (by positivity)
  filter_upwards [h1,h2,eventually_ne_atTop 0] with n hR hS hQ s b2
  rw [dist_eq_norm,←fp hQ (b1 b2),𝔎,
    logDeriv_apply,logDeriv_apply]
  have b4:δ≤ ‖𝒢 s‖ :=hC b2
  have hu: ‖deriv 𝒢 s‖ ≤M:=le_trans (hE b2) (le_max_left _ _)
  have es: ‖𝒢 s-𝒬 s n‖ < min (δ/2) (ε*δ^2/ (4*M)):=by
    simpa [dist_eq_norm] using hR s b2
  have hU: ‖deriv 𝒢 s-deriv (fun z=>𝒬 z n) s‖ <ε*δ/4:=by
    simpa [dist_eq_norm] using hS s b2
  have hH:δ/2≤ ‖𝒬 s n‖ :=by
    have jl:=norm_sub_norm_le (𝒢 s) (𝒬 s n)
    have hZ: ‖𝒢 s-𝒬 s n‖ <δ/2:=
      lt_of_lt_of_le es (min_le_left _ _)
    linarith
  have hB:𝒢 s≠0:=𝓍 (b1 b2)
  have hA:𝒬 s n≠0:=norm_pos_iff.mp (by linarith)
  have hh:deriv 𝒢 s/𝒢 s-
      deriv (fun z=>𝒬 z n) s/𝒬 s n=
      ((deriv 𝒢 s-deriv (fun z=>𝒬 z n) s)*𝒢 s+
        deriv 𝒢 s* (𝒬 s n-𝒢 s))/
      (𝒢 s*𝒬 s n):=by
    field_simp [hB,hA]
    ring
  rw [hh,norm_div,norm_mul]
  have hz: ‖(deriv 𝒢 s-deriv (fun z=>𝒬 z n) s)*𝒢 s+
      deriv 𝒢 s* (𝒬 s n-𝒢 s)‖ ≤
      ‖deriv 𝒢 s-deriv (fun z=>𝒬 z n) s‖ * ‖𝒢 s‖ +
      ‖deriv 𝒢 s‖ * ‖𝒢 s-𝒬 s n‖ :=by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_sub_rev (𝒬 s n) (𝒢 s)]
  have e3:0< ‖𝒢 s‖ * ‖𝒬 s n‖ :=by
    exact mul_pos (lt_of_lt_of_le h4 b4) (by linarith)
  have hX: ‖deriv 𝒢 s-deriv (fun z=>𝒬 z n) s‖ * ‖𝒢 s‖ /
      (‖𝒢 s‖ * ‖𝒬 s n‖)<ε/2:=by
    have hv:0< ‖𝒢 s‖ :=lt_of_lt_of_le h4 b4
    rw [mul_comm _ ‖𝒢 s‖,mul_div_mul_left _ _ hv.ne',
      div_lt_iff₀ (by linarith :0< ‖𝒬 s n‖)]
    nlinarith
  have hY: ‖deriv 𝒢 s‖ * ‖𝒢 s-𝒬 s n‖ /
      (‖𝒢 s‖ * ‖𝒬 s n‖)<ε/2:=by
    rw [div_lt_iff₀ e3]
    have hJ: ‖𝒢 s-𝒬 s n‖ <ε*δ^2/ (4*M):=
      lt_of_lt_of_le es (min_le_right _ _)
    have hV:δ* (δ/2)≤ ‖𝒢 s‖ * ‖𝒬 s n‖ :=
      mul_le_mul b4 hH (by positivity) (by linarith)
    have jm:M* ‖𝒢 s-𝒬 s n‖ <M* (ε*δ^2/ (4*M)):=
      mul_lt_mul_of_pos_left hJ hM
    have jn:M* (ε*δ^2/ (4*M))=(ε/2)* (δ* (δ/2)):=by
      field_simp [hM.ne'];ring
    have jo: ‖deriv 𝒢 s‖ * ‖𝒢 s-𝒬 s n‖ ≤
        M* ‖𝒢 s-𝒬 s n‖ :=
      mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    nlinarith
  have h5: (‖deriv 𝒢 s-deriv (fun z=>𝒬 z n) s‖ * ‖𝒢 s‖ +
      ‖deriv 𝒢 s‖ * ‖𝒢 s-𝒬 s n‖)/
      (‖𝒢 s‖ * ‖𝒬 s n‖)<ε:=by
    rw [add_div]
    linarith
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hz e3.le) h5
private lemma cy (n:ℕ):DifferentiableOn ℂ (ay n) ah:=by
  intro s hs
  unfold ay
  refine (differentiableAt_const _).sub ?_ |>.differentiableWithinAt
  refine DifferentiableAt.fun_sum fun j _=> ?_
  have b1:s+ (j:ℂ)≠0:=by
    intro h0
    have :=congrArg 𝓻 h0
    simp only [𝓨,𝓒,𝓥] at this
    have : (0:ℝ)<s.re:=hs
    have : (0:ℝ)≤ (j:ℝ):=𝒱 j
    linarith
  exact (differentiableAt_id.add (differentiableAt_const _)).inv b1
private lemma h7 (n:ℕ) {s:ℂ} (hs:s∈ah):
    deriv (ay n) s=∑j∈𝒰 (n+1),((s+ (j:ℂ))^2)⁻¹:=by
  have hd:HasDerivAt (ay n) (∑j∈𝒰 (n+1),((s+ (j:ℂ))^2)⁻¹) s:=by
    have hsum:HasDerivAt (fun z:ℂ=>∑j∈𝒰 (n+1),(z+ (j:ℂ))⁻¹)
        (∑j∈𝒰 (n+1),-((s+ (j:ℂ))^2)⁻¹) s:=by
      refine HasDerivAt.fun_sum fun j _=> ?_
      have b1:s+ (j:ℂ)≠0:=by
        intro h0
        have :=congrArg 𝓻 h0
        simp only [𝓨,𝓒,𝓥] at this
        have : (0:ℝ)<s.re:=hs
        have : (0:ℝ)≤ (j:ℝ):=𝒱 j
        linarith
      have h1:HasDerivAt (fun z:ℂ=> (z+ (j:ℂ))⁻¹) (-1/ (s+ (j:ℂ))^2) s:=
        ((hasDerivAt_id s).add_const (j:ℂ)).inv b1
      exact h1.congr_deriv (by rw [neg_div,one_div])
    have h2:HasDerivAt (ay n) (0-∑j∈𝒰 (n+1),-((s+ (j:ℂ))^2)⁻¹) s:=
      (hasDerivAt_const s (((𝒞 (n:ℝ):ℝ):ℂ))).sub hsum
    exact h2.congr_deriv (by simp [𝓬])
  exact hd.deriv
private lemma cx:DifferentiableOn ℂ 𝒳 ah:=
  b7.differentiableOn
    (Eventually.of_forall cy) aK
private lemma ei:ContinuousOn (deriv 𝒳) ah:=
  (cx.deriv aK).continuousOn
private lemma eU {s:ℂ} (hs:s∈ah):
    Tendsto (fun n:ℕ=>∑j∈𝒰 (n+1),((s+ (j:ℂ))^2)⁻¹)
      atTop (𝓝 (deriv 𝒳 s)):=by
  have h:=(b7.deriv
    (Eventually.of_forall cy) aK).tendsto_at hs
  refine h.congr fun n=> ?_
  exact h7 n hs
private lemma h8 {s:ℂ} (hs:s∈ah):
    𝒳 (star s)=star (𝒳 s):=by
  have b1:star s∈ah:=by simpa [ah,𝓏] using hs
  have h1:=b7.tendsto_at b1
  have h2:=(continuous_star.tendsto (𝒳 s)).comp
    (b7.tendsto_at hs)
  have heq: (fun n=>ay n (star s))=(fun n=>star (ay n s)):=by
    ext n
    simp only [ay,𝓏,map_sub,map_sum,map_inv₀,map_add,
      𝓵,map_natCast]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2
private noncomputable def ar (t:ℝ):ℝ:=
  (𝒳 (1/4+Complex.I* ((t/2:ℝ):ℂ))).re
private noncomputable def aw (t:ℝ):ℝ:=
  -(1/2:ℝ)* (deriv 𝒳 (1/4+Complex.I* ((t/2:ℝ):ℂ))).im
private lemma bc (t:ℝ):
    ((1/4:ℂ)+Complex.I* ((t/2:ℝ):ℂ))∈ah:=by
  simp [ah]
private lemma fF (t:ℝ):HasDerivAt ar (aw t) t:=by
  have b2:=bc t
  have b3:HasDerivAt 𝒳 (deriv 𝒳 (1/4+Complex.I* ((t/2:ℝ):ℂ)))
      (1/4+Complex.I* ((t/2:ℝ):ℂ)):=
    (cx.differentiableAt (aK.mem_nhds b2)).hasDerivAt
  have b1:HasDerivAt (fun u:ℝ=> (1/4:ℂ)+Complex.I* ((u/2:ℝ):ℂ))
      (Complex.I/2) t:=by
    have h1:HasDerivAt (fun u:ℝ=> ((u/2:ℝ):ℂ)) ((1/2:ℝ):ℂ) t:=by
      simpa using ((hasDerivAt_id t).div_const (2:ℝ)).ofReal_comp
    exact ((h1.const_mul Complex.I).const_add (1/4:ℂ)).congr_deriv (by push_cast;ring)
  have hcomp:HasDerivAt (fun u:ℝ=>𝒳 (1/4+Complex.I* ((u/2:ℝ):ℂ)))
      (deriv 𝒳 (1/4+Complex.I* ((t/2:ℝ):ℂ))* (Complex.I/2)) t:=by
    have h:=(b3.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t b1
    exact h.congr_deriv (by
      change (Complex.I/2)•deriv 𝒳 (1/4+Complex.I* ((t/2:ℝ):ℂ))=_
      rw [smul_eq_mul,mul_comm])
  have b4:HasDerivAt ar
      ((deriv 𝒳 (1/4+Complex.I* ((t/2:ℝ):ℂ))* (Complex.I/2)).re) t:=
    𝔐.hasFDerivAt.comp_hasDerivAt t hcomp
  exact b4.congr_deriv (by
    unfold aw
    simp [𝓙,𝔉,𝕼]
    ring)
private lemma eQ:Continuous aw:=by
  have b1:Continuous (fun t:ℝ=> (1/4:ℂ)+Complex.I* ((t/2:ℝ):ℂ)):=by fun_prop
  have hcomp:Continuous (fun t:ℝ=>deriv 𝒳 (1/4+Complex.I* ((t/2:ℝ):ℂ))):=
    ei.comp_continuous b1 bc
  unfold aw
  exact continuous_const.mul (𝔪.comp hcomp)
private lemma eo {t:ℝ}:
    Tendsto (fun n:ℕ=>∑j∈𝒰 (n+1),
      ((j:ℝ)+1/4)* (t/2)/ (((j:ℝ)+1/4)^2+ (t/2)^2)^2)
      atTop (𝓝 (aw t)):=by
  have b1:=eU (bc t)
  have b3:Tendsto
      (fun n:ℕ=>-(1/2:ℝ)*
        (∑j∈𝒰 (n+1),((1/4+Complex.I* ((t/2:ℝ):ℂ)+ (j:ℂ))^2)⁻¹).im)
      atTop (𝓝 (aw t)):=
    ((𝔪.tendsto _).comp b1).const_mul (-(1/2:ℝ))
  refine b3.congr fun n=> ?_
  rw [𝕸,𝒴]
  refine 𝒪 rfl fun j _=> ?_
  set a:ℝ:=(j:ℝ)+1/4
  set b:ℝ:=t/2
  have hz: (1/4:ℂ)+Complex.I* ((t/2:ℝ):ℂ)+ (j:ℂ)=(a:ℂ)+Complex.I* (b:ℂ):=by
    dsimp [a,b];push_cast;ring
  rw [hz]
  have b4: ((a:ℂ)+Complex.I* (b:ℂ))^2=
      ((a^2-b^2:ℝ):ℂ)+Complex.I* ((2*a*b:ℝ):ℂ):=by
    push_cast;ring_nf;rw [𝕖];ring
  rw [b4,𝕷]
  have b2:𝕵 (((a^2-b^2:ℝ):ℂ)+Complex.I* ((2*a*b:ℝ):ℂ))=
      (a^2+b^2)^2:=by
    rw [𝔈]
    simp only [𝓨,𝓗,𝓙,𝓷,zero_mul,
      𝓸,𝓘,mul_zero,sub_self,add_zero,𝕌,
      𝕊,one_mul,zero_add]
    ring
  rw [b2]
  simp only [𝕌,𝓘,𝕊,𝓷,zero_mul,
    𝓸,𝓗,one_mul,zero_add]
  ring
private lemma eH {t:ℝ} (ht:4≤t):
    1/ (5*t)≤aw t:=by
  set b:ℝ:=t/2
  have hb:2≤b:=by dsimp [b];linarith
  have gn:0<b:=by linarith
  let f:ℝ→ℝ:=fun x=>x*b/ (x^2+b^2)^2
  have h5:∀x:ℝ,0≤x→0≤f x:=fun x hx=>by dsimp [f];positivity
  have es:∀ {x y:ℝ},b≤x→x≤y→f y≤f x:=by
    intro x y hQ hS
    dsimp [f]
    have h3:0< (x^2+b^2)^2:=by positivity
    have h4:0< (y^2+b^2)^2:=by positivity
    rw [div_le_div_iff₀ h4 h3]
    have hN:0≤ (y-x)* (x*y* (x^2+x*y+y^2)+2*x*y*b^2-b^4):=by
      refine mul_nonneg (by linarith) ?_
      have hK:b^2≤x*y:=by nlinarith
      have hB:3*b^2≤x^2+x*y+y^2:=by nlinarith
      nlinarith
    nlinarith
  have hf_int:∀ {u v:ℝ},u≤v→
      ∫x in u..v,f x=b/ (2* (u^2+b^2))-b/ (2* (v^2+b^2)):=by
    intro u v _
    let F:ℝ→ℝ:=fun x=>-b/ (2* (x^2+b^2))
    have hF:∀x∈𝓋 u v,HasDerivAt F (f x) x:=by
      intro x _
      have b2: (2* (x^2+b^2))≠0:=by positivity
      have h1:HasDerivAt (fun z:ℝ=>2* (z^2+b^2)) (2* (2*x)) x:=by
        simpa using (((hasDerivAt_pow 2 x).add_const (b^2)).const_mul 2)
      have h2:=(hasDerivAt_const x (-b)).div h1 b2
      refine h2.congr_deriv ?_
      dsimp [f];field_simp [b2];ring
    have b1:ContinuousOn f (𝓋 u v):=by
      refine Continuous.continuousOn ?_
      refine (continuous_id.mul continuous_const).div ?_ (fun x=>by positivity)
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (b1.intervalIntegrable)]
    dsimp [F];ring
  set m:ℕ:=⌈b⌉₊
  have hE:b≤ (m:ℝ):=Nat.le_ceil b
  have hH: (m:ℝ)<b+1:=Nat.ceil_lt_add_one gn.le
  have c0:∀n:ℕ,m≤n→
      b/ (2* (((m:ℝ)+1/4)^2+b^2))-
        b/ (2* (((n+1:ℕ):ℝ)+1/4)^2+2*b^2)≤
      ∑j∈𝒰 (n+1),f ((j:ℝ)+1/4):=by
    intro n hR
    have hu:𝓇 m (n+1)⊆𝒰 (n+1):=by
      intro j hj
      exact 𝓰.mpr (𝔊.mp hj).2
    have h1:∑j∈𝓇 m (n+1),f ((j:ℝ)+1/4)≤
        ∑j∈𝒰 (n+1),f ((j:ℝ)+1/4):=
      𝔏 hu fun j _ _=>h5 _ (by positivity)
    have h2:∑j∈𝓇 m (n+1),∫x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),f x≤
        ∑j∈𝓇 m (n+1),f ((j:ℝ)+1/4):=by
      refine 𝒲 fun j hj=> ?_
      have hz:b≤ (j:ℝ)+1/4:=by
        have : (m:ℝ)≤ (j:ℝ):=by exact_mod_cast (𝔊.mp hj).1
        linarith
      have b1:Continuous f:=
        (continuous_id.mul continuous_const).div (by fun_prop) (fun x=>by positivity)
      calc ∫x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),f x
          ≤∫_x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),f ((j:ℝ)+1/4):=by
            refine intervalIntegral.integral_mono_on (by linarith)
              (b1.intervalIntegrable _ _) intervalIntegrable_const fun x hx=> ?_
            exact es hz hx.1
        _=f ((j:ℝ)+1/4):=by simp;ring
    have h6:∑j∈𝓇 m (n+1),∫x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),f x=
        b/ (2* (((m:ℝ)+1/4)^2+b^2))-
        b/ (2* ((((n+1:ℕ):ℝ)+1/4)^2+b^2)):=by
      have hh:∀j∈𝓇 m (n+1),
          ∫x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),f x=
          b/ (2* (((j:ℝ)+1/4)^2+b^2))-
          b/ (2* ((((j+1:ℕ):ℝ)+1/4)^2+b^2)):=by
        intro j _
        rw [hf_int (by linarith)]
        congr 3;push_cast;ring
      rw [𝒪 rfl hh]
      have hv:=𝔴 (f:=fun j:ℕ=>b/ (2* (((j:ℝ)+1/4)^2+b^2)))
        (by omega :m≤n+1)
      have hr:∀j:ℕ,b/ (2* (((j:ℝ)+1/4)^2+b^2))-
            b/ (2* ((((j+1:ℕ):ℝ)+1/4)^2+b^2))=
          -(b/ (2* ((((j+1:ℕ):ℝ)+1/4)^2+b^2))-
            b/ (2* (((j:ℝ)+1/4)^2+b^2))):=fun _=>by ring
      simp_rw [hr,𝓬,hv]
      ring
    have hl:2* ((((n+1:ℕ):ℝ)+1/4)^2+b^2)=
        2* (((n+1:ℕ):ℝ)+1/4)^2+2*b^2:=by ring
    rw [hl] at h6
    linarith
  have b3:Tendsto (fun n:ℕ=>
      b/ (2* (((m:ℝ)+1/4)^2+b^2))-
        b/ (2* (((n+1:ℕ):ℝ)+1/4)^2+2*b^2))
      atTop (𝓝 (b/ (2* (((m:ℝ)+1/4)^2+b^2)))):=by
    have b4:Tendsto (fun n:ℕ=>2* (((n+1:ℕ):ℝ)+1/4)^2+2*b^2)
        atTop atTop:=by
      refine Filter.tendsto_atTop_mono (fun n=> ?_) tendsto_natCast_atTop_atTop
      have hJ: (0:ℝ)≤ (n:ℝ):=𝒱 n
      push_cast;nlinarith
    have h0:=tendsto_const_nhds.div_atTop b4 (a:=b)
    simpa using tendsto_const_nhds.sub h0
  have hM:b/ (2* (((m:ℝ)+1/4)^2+b^2))≤aw t:=by
    refine le_of_tendsto_of_tendsto b3 eo ?_
    filter_upwards [eventually_ge_atTop m] with n hn using c0 n hn
  have hA: (m:ℝ)+1/4≤2*b:=by linarith
  have e3:2* (((m:ℝ)+1/4)^2+b^2)≤10*b^2:=by
    have : ((m:ℝ)+1/4)^2≤ (2*b)^2:=by nlinarith
    nlinarith
  have hC:1/ (5*t)≤b/ (2* (((m:ℝ)+1/4)^2+b^2)):=by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp [b] at e3⊢
    nlinarith
  linarith
private lemma i4 {t:ℝ} (ht:4≤t):
    |ar t-𝒞 (t/2)| ≤4/t:=by
  set b:ℝ:=t/2
  have hb:2≤b:=by dsimp [b];linarith
  have h3:0<b:=by linarith
  let g:ℝ→ℝ:=fun x=>x/ (x^2+b^2)
  have b2:Continuous g:=
    continuous_id.div (by fun_prop) (fun x=>by positivity)
  have b1:∀x:ℝ,0≤x→0≤g x∧g x≤1/ (2*b):=by
    intro x hx
    dsimp [g]
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (x-b)]
  have h0:∀ {x y:ℝ},0≤x→x≤y→y≤b→ g x≤g y:=by
    intro x y hx hR jy
    dsimp [g]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hF:x*y≤b^2:=by nlinarith
    nlinarith
  have gn:∀ {x y:ℝ},b≤x→x≤y→ g y≤g x:=by
    intro x y jv hR
    dsimp [g]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hF:b^2≤x*y:=by nlinarith
    nlinarith
  have hg_int:∀ {u v:ℝ},
      ∫x in u..v,g x=(1/2)*𝒞 (v^2+b^2)- (1/2)*𝒞 (u^2+b^2):=by
    intro u v
    let G:ℝ→ℝ:=fun x=> (1/2)*𝒞 (x^2+b^2)
    have hG:∀x∈𝓋 u v,HasDerivAt G (g x) x:=by
      intro x _
      have hJ:x^2+b^2≠0:=by positivity
      have h1:HasDerivAt (fun z:ℝ=>z^2+b^2) (2*x) x:=by
        simpa using (hasDerivAt_pow 2 x).add_const (b^2)
      have h2:=(h1.log hJ).const_mul (1/2:ℝ)
      refine h2.congr_deriv ?_
      dsimp [g];ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (b2.intervalIntegrable u v)]
  set m:ℕ:=⌊b-1/4⌋₊
  have js: (m:ℝ)+1/4≤b:=by
    have :=𝕠 (show 0≤b-1/4 by linarith)
    linarith
  have jt:b< (m:ℝ)+5/4:=by
    have :=𝔒 (b-1/4)
    linarith
  let E:ℕ→ℝ:=fun j=>g ((j:ℝ)+1/4)-∫x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),g x
  have hA:∀n:ℕ,
      ∑j∈𝒰 (n+1),E j=
        (∑j∈𝒰 (n+1),g ((j:ℝ)+1/4))-
        ((1/2)*𝒞 ((((n+1:ℕ):ℝ)+1/4)^2+b^2)-
          (1/2)*𝒞 ((1/4:ℝ)^2+b^2)):=by
    intro n
    dsimp [E]
    rw [𝔨]
    congr 1
    have hE:∀j∈𝒰 (n+1),
        ∫x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),g x=
        (1/2)*𝒞 ((((j+1:ℕ):ℝ)+1/4)^2+b^2)-
        (1/2)*𝒞 (((j:ℝ)+1/4)^2+b^2):=by
      intro j _
      rw [hg_int]
      congr 3;push_cast;ring
    rw [𝒪 rfl hE,𝔲 (fun j:ℕ=>
      (1/2)*𝒞 (((j:ℝ)+1/4)^2+b^2))]
    simp
  have hr:∀n:ℕ,m+1≤n→|∑j∈𝒰 (n+1),E j| ≤3/ (2*b):=by
    intro n jx
    have hz:∑j∈𝒰 (n+1),E j=
        (∑j∈𝒰 m,E j)+E m+∑j∈𝓇 (m+1) (n+1),E j:=by
      have h1:=𝖇 E (show m+1≤n+1 by omega)
      rw [𝖆] at h1
      linarith
    have hX:g (1/4)-g ((m:ℝ)+1/4)≤∑j∈𝒰 m,E j:=by
      calc g (1/4)-g ((m:ℝ)+1/4)
          =∑j∈𝒰 m,(g ((j:ℝ)+1/4)-g ((((j+1:ℕ):ℝ)+1/4))):=by
            have c0:=𝔲 (fun j:ℕ=>g ((j:ℝ)+1/4)) m
            have b4:∀j:ℕ,g ((j:ℝ)+1/4)-g ((((j+1:ℕ):ℝ)+1/4))=
                -(g ((((j+1:ℕ):ℝ)+1/4))-g ((j:ℝ)+1/4)):=fun _=>by ring
            simp_rw [b4,𝓬,c0]
            simp only [Nat.cast_zero,zero_add]
            ring
        _≤∑j∈𝒰 m,E j:=by
            refine 𝒲 fun j hj=> ?_
            have es:j+1≤ m:=𝓰.mp hj
            have b3: (j:ℝ)+5/4≤b:=by
              have : ((j+1:ℕ):ℝ)≤ (m:ℝ):=by exact_mod_cast es
              push_cast at this;linarith
            have hv:∫x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),g x≤
                g (((j+1:ℕ):ℝ)+1/4):=by
              have heq: ((j+1:ℕ):ℝ)+1/4=(j:ℝ)+5/4:=by push_cast;ring
              rw [heq]
              calc ∫x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),g x
                  ≤∫_x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),g ((j:ℝ)+5/4):=
                    intervalIntegral.integral_mono_on (by linarith) (b2.intervalIntegrable _ _)
                      intervalIntegrable_const fun x hx=>
                        h0 (by linarith [hx.1,𝒱 (α:=ℝ) j]) hx.2 b3
                _=g ((j:ℝ)+5/4):=by simp;ring
            dsimp [E];linarith
    have hV:∑j∈𝒰 m,E j≤0:=by
      refine 𝖈 fun j hj=> ?_
      have es:j+1≤ m:=𝓰.mp hj
      have b3: (j:ℝ)+5/4≤b:=by
        have : ((j+1:ℕ):ℝ)≤ (m:ℝ):=by exact_mod_cast es
        push_cast at this;linarith
      have hu:g ((j:ℝ)+1/4)≤∫x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),g x:=by
        calc g ((j:ℝ)+1/4)
            =∫_x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),g ((j:ℝ)+1/4):=by simp;ring
          _≤∫x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),g x:=
            intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (b2.intervalIntegrable _ _) fun x hx=>
                h0 (by positivity) hx.1 (hx.2.trans b3)
      dsimp [E];linarith
    have jo:|∑j∈𝒰 m,E j| ≤1/ (2*b):=by
      rw [abs_le]
      have h1:=b1 (1/4) (by norm_num)
      have h2:=b1 ((m:ℝ)+1/4) (by positivity)
      exact ⟨by linarith,by linarith⟩
    have jq: |E m| ≤1/ (2*b):=by
      have jw:=b1 ((m:ℝ)+1/4) (by positivity)
      have jl:0≤∫x in ((m:ℝ)+1/4)..((m:ℝ)+5/4),g x:=
        intervalIntegral.integral_nonneg (by linarith) fun x hx=>
          (b1 x (by linarith [hx.1,𝒱 (α:=ℝ) m])).1
      have ih:∫x in ((m:ℝ)+1/4)..((m:ℝ)+5/4),g x≤1/ (2*b):=by
        calc ∫x in ((m:ℝ)+1/4)..((m:ℝ)+5/4),g x
            ≤∫_x in ((m:ℝ)+1/4)..((m:ℝ)+5/4),(1/ (2*b)):=
              intervalIntegral.integral_mono_on (by linarith) (b2.intervalIntegrable _ _)
                intervalIntegrable_const fun x hx=>
                  (b1 x (by linarith [hx.1,𝒱 (α:=ℝ) m])).2
          _=1/ (2*b):=by rw [intervalIntegral.integral_const,smul_eq_mul];ring
      dsimp [E];rw [abs_le];exact ⟨by linarith,by linarith⟩
    have hZ:0≤∑j∈𝓇 (m+1) (n+1),E j:=by
      refine 𝓫 fun j hj=> ?_
      have e3:b≤ (j:ℝ)+1/4:=by
        have : ((m+1:ℕ):ℝ)≤ (j:ℝ):=by exact_mod_cast (𝔊.mp hj).1
        push_cast at this;linarith
      have hv:∫x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),g x≤g ((j:ℝ)+1/4):=by
        calc ∫x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),g x
            ≤∫_x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),g ((j:ℝ)+1/4):=
              intervalIntegral.integral_mono_on (by linarith) (b2.intervalIntegrable _ _)
                intervalIntegrable_const fun x hx=>gn e3 hx.1
          _=g ((j:ℝ)+1/4):=by simp;ring
      dsimp [E];linarith
    have hY:∑j∈𝓇 (m+1) (n+1),E j≤
        g (((m+1:ℕ):ℝ)+1/4)-g (((n+1:ℕ):ℝ)+1/4):=by
      calc ∑j∈𝓇 (m+1) (n+1),E j
          ≤∑j∈𝓇 (m+1) (n+1),(g ((j:ℝ)+1/4)-g ((((j+1:ℕ):ℝ)+1/4))):=by
            refine 𝒲 fun j hj=> ?_
            have e3:b≤ (j:ℝ)+1/4:=by
              have : ((m+1:ℕ):ℝ)≤ (j:ℝ):=by exact_mod_cast (𝔊.mp hj).1
              push_cast at this;linarith
            have hu:g (((j+1:ℕ):ℝ)+1/4)≤
                ∫x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),g x:=by
              have heq: ((j+1:ℕ):ℝ)+1/4=(j:ℝ)+5/4:=by push_cast;ring
              rw [heq]
              calc g ((j:ℝ)+5/4)
                  =∫_x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),g ((j:ℝ)+5/4):=by simp;ring
                _≤∫x in ((j:ℝ)+1/4)..((j:ℝ)+5/4),g x:=
                  intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
                    (b2.intervalIntegrable _ _) fun x hx=>gn (e3.trans hx.1) hx.2
            dsimp [E];linarith
        _=g (((m+1:ℕ):ℝ)+1/4)-g (((n+1:ℕ):ℝ)+1/4):=by
            have c0:=𝔴 (f:=fun j:ℕ=>g ((j:ℝ)+1/4))
              (show m+1≤n+1 by omega)
            have b4:∀j:ℕ,g ((j:ℝ)+1/4)-g ((((j+1:ℕ):ℝ)+1/4))=
                -(g ((((j+1:ℕ):ℝ)+1/4))-g ((j:ℝ)+1/4)):=fun _=>by ring
            simp_rw [b4,𝓬,c0];ring
    have jr:|∑j∈𝓇 (m+1) (n+1),E j| ≤1/ (2*b):=by
      rw [abs_le]
      have h1:=b1 (((m+1:ℕ):ℝ)+1/4) (by positivity)
      have h2:=b1 (((n+1:ℕ):ℝ)+1/4) (by positivity)
      exact ⟨by linarith,by linarith⟩
    rw [hz]
    have hK: |(∑j∈𝒰 m,E j)+E m+∑j∈𝓇 (m+1) (n+1),E j| ≤
        |∑j∈𝒰 m,E j| + |E m| +|∑j∈𝓇 (m+1) (n+1),E j| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith [show 1/ (2*b)+1/ (2*b)+1/ (2*b)=3/ (2*b) by ring]
  have hl:Tendsto (fun n:ℕ=>𝒞 (n:ℝ)-∑j∈𝒰 (n+1),g ((j:ℝ)+1/4))
      atTop (𝓝 (ar t)):=by
    have h:=(𝒷.tendsto _).comp
      (b7.tendsto_at (bc t))
    refine h.congr fun n=> ?_
    dsimp [𝓿,ay,g]
    rw [𝓼]
    congr 1
    refine 𝒪 rfl fun j _=> ?_
    rw [𝕶]
    have hQ: ((1/4:ℂ)+Complex.I* ((t/2:ℝ):ℂ)+ (j:ℂ)).re=(j:ℝ)+1/4:=by
      simp;ring
    have hM: ((1/4:ℂ)+Complex.I* ((t/2:ℝ):ℂ)+ (j:ℂ)).im=b:=by
      simp [b]
    rw [𝔈,hQ,hM,sq,sq]
  have hh:Tendsto (fun n:ℕ=>
      𝒞 (n:ℝ)- ((1/2)*𝒞 ((((n+1:ℕ):ℝ)+1/4)^2+b^2)-
        (1/2)*𝒞 ((1/4:ℝ)^2+b^2)))
      atTop (𝓝 ((1/2)*𝒞 ((1/4:ℝ)^2+b^2))):=by
    have h4:Tendsto (fun n:ℕ=>
        (((n+1:ℕ):ℝ)+1/4)^2/ (n:ℝ)^2+b^2/ (n:ℝ)^2)
        atTop (𝓝 (1+0)):=by
      have h1:Tendsto (fun n:ℕ=> (((n+1:ℕ):ℝ)+1/4)/ (n:ℝ)) atTop (𝓝 1):=by
        have h6:Tendsto (fun n:ℕ=> (1:ℝ)+ (5/4:ℝ)/ (n:ℝ)) atTop (𝓝 (1+0)):=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at h6
        refine h6.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hN: (n:ℝ)≠0:=𝓳.mpr (by omega)
        push_cast;field_simp [hN];ring
      have h5:Tendsto (fun n:ℕ=> ((((n+1:ℕ):ℝ)+1/4)/ (n:ℝ))^2) atTop (𝓝 (1^2)):=
        h1.pow 2
      simp only [one_pow,div_pow] at h5
      have h2:Tendsto (fun n:ℕ=>b^2/ (n:ℝ)^2) atTop (𝓝 0):=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num :2≠0)).comp tendsto_natCast_atTop_atTop)
      exact h5.add h2
    rw [add_zero] at h4
    have hC:Tendsto (fun n:ℕ=>
        -(1/2:ℝ)*𝒞 (((((n+1:ℕ):ℝ)+1/4)^2+b^2)/ (n:ℝ)^2)+
          (1/2)*𝒞 ((1/4:ℝ)^2+b^2))
        atTop (𝓝 ((1/2)*𝒞 ((1/4:ℝ)^2+b^2))):=by
      have h:=((Ć one_ne_zero).tendsto.comp h4).const_mul (-(1/2:ℝ))
      have h':=h.add (tendsto_const_nhds (x:=(1/2)*𝒞 ((1/4:ℝ)^2+b^2)))
      rw [𝔫,mul_zero,zero_add] at h'
      refine h'.congr fun n=> ?_
      dsimp [𝓿]
      rw [←add_div]
    refine hC.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have jn: (0:ℝ)< (n:ℝ):=𝒹.mpr hn
    rw [𝓢 (by positivity) (by positivity),𝕝]
    ring
  have hU: |ar t- (1/2)*𝒞 ((1/4:ℝ)^2+b^2)| ≤3/ (2*b):=by
    have hB:=(hl.sub hh).abs
    refine le_of_tendsto hB ?_
    filter_upwards [eventually_ge_atTop (m+1)] with n hn
    have heq: (𝒞 (n:ℝ)-∑j∈𝒰 (n+1),g ((j:ℝ)+1/4))-
        (𝒞 (n:ℝ)- ((1/2)*𝒞 ((((n+1:ℕ):ℝ)+1/4)^2+b^2)-
          (1/2)*𝒞 ((1/4:ℝ)^2+b^2)))=
        -(∑j∈𝒰 (n+1),E j):=by
      rw [hA n];ring
    rw [heq,abs_neg]
    exact hr n hn
  have hS: |(1/2)*𝒞 ((1/4:ℝ)^2+b^2)-𝒞 b| ≤1/ (2*b):=by
    have heq: (1/2)*𝒞 ((1/4:ℝ)^2+b^2)-𝒞 b=
        (1/2)*𝒞 (1+1/ (16*b^2)):=by
      have hH: (1/4:ℝ)^2+b^2=b^2* (1+1/ (16*b^2)):=by
        field_simp [h3.ne'];ring
      rw [hH,𝔬 (by positivity) (by positivity),𝕝]
      ring
    rw [heq,abs_of_nonneg (mul_nonneg (by norm_num) (𝓈 (by linarith [show (0:ℝ)≤1/ (16*b^2) by positivity])))]
    have jm:𝒞 (1+1/ (16*b^2))≤1/ (16*b^2):=by
      have :=ā (show (0:ℝ)<1+1/ (16*b^2) by positivity)
      linarith
    have h1: (1/2)* (1/ (16*b^2))≤1/ (2*b):=by
      rw [show (1/2:ℝ)* (1/ (16*b^2))=1/ (32*b^2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hK: |ar t-𝒞 b| ≤
      |ar t- (1/2)*𝒞 ((1/4:ℝ)^2+b^2)| +
      |(1/2)*𝒞 ((1/4:ℝ)^2+b^2)-𝒞 b| :=by
    have heq: (ar t- (1/2)*𝒞 ((1/4:ℝ)^2+b^2))+
        ((1/2)*𝒞 ((1/4:ℝ)^2+b^2)-𝒞 b)=ar t-𝒞 b:=by ring
    rw [←heq]
    exact abs_add_le _ _
  have ju:3/ (2*b)+1/ (2*b)=4/t:=by
    dsimp [b];field_simp [h3.ne'];ring
  linarith
private lemma ee {a b ω:ℝ} (b4:ω≠0):
    ‖∫t in a..b,𝒵 (Complex.I* ((ω*t:ℝ):ℂ))‖ ≤2/ |ω| :=by
  let F:ℝ→ℂ:=fun t=>𝒵 (Complex.I* ((ω*t:ℝ):ℂ))/ (Complex.I* (ω:ℂ))
  have b3:Complex.I* (ω:ℂ)≠0:=mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr b4)
  have hF:∀t∈𝓋 a b,HasDerivAt F (𝒵 (Complex.I* ((ω*t:ℝ):ℂ))) t:=by
    intro t _
    have h1:HasDerivAt (fun u:ℝ=>Complex.I* ((ω*u:ℝ):ℂ)) (Complex.I* (ω:ℂ)) t:=by
      have hmul:HasDerivAt (fun u:ℝ=> ((ω*u:ℝ):ℂ)) (ω:ℂ) t:=by
        simpa using ((hasDerivAt_id t).const_mul ω).ofReal_comp
      exact hmul.const_mul Complex.I
    have h2:=h1.cexp.div_const (Complex.I* (ω:ℂ))
    refine h2.congr_deriv ?_
    rw [mul_div_cancel_right₀ _ b3]
  have b2:Continuous (fun t:ℝ=>𝒵 (Complex.I* ((ω*t:ℝ):ℂ))):=by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (b2.intervalIntegrable a b)]
  dsimp [F]
  rw [←sub_div,norm_div,norm_mul,𝔇,one_mul,𝓌,𝓆]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg ω)
  have b1:∀r:ℝ, ‖𝒵 (Complex.I* (r:ℂ))‖ =1:=by
    intro r
    rw [𝔸,𝓙,𝓷,𝓸,𝓗,
      𝓘]
    simp
  calc ‖𝒵 (Complex.I* ((ω*b:ℝ):ℂ))-𝒵 (Complex.I* ((ω*a:ℝ):ℂ))‖
      ≤ ‖𝒵 (Complex.I* ((ω*b:ℝ):ℂ))‖ +
        ‖𝒵 (Complex.I* ((ω*a:ℝ):ℂ))‖ :=norm_sub_le _ _
    _=2:=by rw [b1,b1];norm_num
private lemma er {a b lam:ℝ} (hab:a≤b) (hr:0<lam)
    {u:ℝ→ℂ} {φ b1:ℝ→ℝ}
    (e3:∀t∈𝓋 a b, ‖u t‖ =1)
    (gn:∀t∈𝓋 a b,HasDerivAt u (Complex.I* (φ t:ℂ)*u t) t)
    (b2:∀t∈𝓋 a b,HasDerivAt φ (b1 t) t)
    (es:ContinuousOn b1 (𝓋 a b))
    (h5:∀t∈𝓋 a b,0≤b1 t)
    (hh:lam≤φ a):
    ‖∫t in a..b,u t‖ ≤2/lam:=by
  have b4:𝓋 a b=Set.Icc a b:=𝕙 hab
  have hz:MonotoneOn φ (Set.Icc a b):=by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact fun t ht=> (b2 t (b4▸ht)).continuousAt.continuousWithinAt
    · exact fun t ht=> (b2 t (b4▸interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(b2 t (b4▸interior_subset ht)).deriv]
      exact h5 t (b4▸interior_subset ht)
  have hC:∀t∈𝓋 a b,lam≤φ t:=fun t ht=>
    hh.trans (hz (Set.left_mem_Icc.mpr hab) (b4▸ht) (b4▸ht).1)
  have b3:∀t∈𝓋 a b,0<φ t:=fun t ht=>lt_of_lt_of_le hr (hC t ht)
  have c0:ContinuousOn u (𝓋 a b):=
    fun t ht=> (gn t ht).continuousAt.continuousWithinAt
  have h0:ContinuousOn φ (𝓋 a b):=
    fun t ht=> (b2 t ht).continuousAt.continuousWithinAt
  let F:ℝ→ℂ:=fun t=>u t/ (Complex.I* (φ t:ℂ))
  let R:ℝ→ℂ:=fun t=>Complex.I* ((b1 t/φ t^2:ℝ):ℂ)*u t
  have hu:∀t∈𝓋 a b,HasDerivAt F (u t+R t) t:=by
    intro t ht
    have hl: (φ t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (b3 t ht).ne'
    have h6:Complex.I* (φ t:ℂ)≠0:=mul_ne_zero Complex.I_ne_zero hl
    have hF:HasDerivAt (fun x:ℝ=>Complex.I* (φ x:ℂ)) (Complex.I* (b1 t:ℂ)) t:=
      (b2 t ht).ofReal_comp.const_mul Complex.I
    have hq:=(gn t ht).div hF h6
    refine hq.congr_deriv ?_
    dsimp [R]
    push_cast
    field_simp [h6,hl]
    ring_nf
    rw [𝕖]
    ring
  have h4:ContinuousOn R (𝓋 a b):=by
    refine ContinuousOn.mul ?_ c0
    refine continuousOn_const.mul (𝕾.comp_continuousOn ?_)
    exact es.div (h0.pow 2) fun t ht=> (sq_pos_of_pos (b3 t ht)).ne'
  have hA:IntervalIntegrable (fun t=>u t+R t) volume a b:=
    (c0.add h4).intervalIntegrable
  have hn:=intervalIntegral.integral_eq_sub_of_hasDerivAt hu hA
  rw [intervalIntegral.integral_add c0.intervalIntegrable h4.intervalIntegrable] at hn
  have hE: (∫t in a..b,u t)=(F b-F a)-∫t in a..b,R t:=by
    exact eq_sub_of_add_eq hn
  rw [hE]
  have hJ: ‖F b‖ =1/φ b:=by
    dsimp [F]
    rw [norm_div,e3 b (𝕂),norm_mul,𝔇,one_mul,
      𝓌,𝓆,abs_of_pos (b3 b 𝕂)]
  have hH: ‖F a‖ =1/φ a:=by
    dsimp [F]
    rw [norm_div,e3 a (𝕍),norm_mul,𝔇,one_mul,
      𝓌,𝓆,abs_of_pos (b3 a 𝕍)]
  have hv:‖∫t in a..b,R t‖ ≤1/φ a-1/φ b:=by
    have hB:∀t∈𝓋 a b, ‖R t‖ =b1 t/φ t^2:=by
      intro t ht
      dsimp [R]
      rw [norm_mul,norm_mul,𝔇,one_mul,𝓌,𝓆,
        e3 t ht,mul_one,abs_of_nonneg (div_nonneg (h5 t ht) (sq_nonneg _))]
    have h1:‖∫t in a..b,R t‖ ≤∫t in a..b, ‖R t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have h2:∫t in a..b, ‖R t‖ =∫t in a..b,b1 t/φ t^2:=
      intervalIntegral.integral_congr hB
    have h3:∫t in a..b,b1 t/φ t^2=(-(φ b)⁻¹)- (-(φ a)⁻¹):=by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>-(φ t)⁻¹) ?_ ?_
      · intro t ht
        have hinv:=(b2 t ht).inv (b3 t ht).ne'
        exact hinv.neg.congr_deriv (by ring)
      · exact (es.div (h0.pow 2) fun t ht=> (sq_pos_of_pos (b3 t ht)).ne').intervalIntegrable
    rw [h2,h3] at h1
    linarith [show (-(φ b)⁻¹)- (-(φ a)⁻¹)=1/φ a-1/φ b by simp [one_div];ring]
  calc ‖(F b-F a)-∫t in a..b,R t‖
      ≤ ‖F b-F a‖ +‖∫t in a..b,R t‖ :=norm_sub_le _ _
    _≤ (‖F b‖ + ‖F a‖)+ (1/φ a-1/φ b):=add_le_add (norm_sub_le _ _) hv
    _=2/φ a:=by rw [hJ,hH];ring
    _≤2/lam:=div_le_div_of_nonneg_left (by norm_num) hr hh
private noncomputable def an (k:ℕ) (t:ℝ):ℝ:=
  2*ar t-2*𝒞 Real.pi-𝒞 (k:ℝ)
private noncomputable def ag (k:ℕ) (t:ℝ):ℂ:=
  star (a2 t)*𝒵 (-Complex.I* ((𝒞 (k:ℝ)*t:ℝ):ℂ))
private lemma dq (k:ℕ) (t:ℝ): ‖ag k t‖ =1:=by
  unfold ag
  rw [norm_mul,norm_star,bk,one_mul,𝔸]
  simp only [neg_mul,𝔞,𝓙,𝓷,zero_mul,𝓸,
    𝓘,mul_zero,sub_self,neg_zero,Ă]
private lemma cS {k:ℕ} (hk:1≤k) (t:ℝ):
    HasDerivAt (ag k) (Complex.I* (an k t:ℂ)*ag k t) t:=by
  have hF: (0:ℝ)< (k:ℝ):=𝒹.mpr (by omega)
  have c0: (Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let b2:ℝ→ℂ:=fun u=> (1/4:ℂ)+Complex.I* ((u/2:ℝ):ℂ)
  let b1:ℝ→ℂ:=fun u=> (1/4:ℂ)-Complex.I* ((u/2:ℝ):ℂ)
  have ht:ag k=fun u:ℝ=>
      𝒵 (-Complex.I* (((2*𝒞 Real.pi+𝒞 (k:ℝ))*u:ℝ):ℂ))*
        (𝒢 (b2 u)/𝒢 (b1 u))^2:=by
    ext u
    unfold ag
    rw [iM,Complex.Gammaℝ_def,Complex.Gammaℝ_def]
    have hz:-((1/2:ℂ)+Complex.I* (u:ℂ))/2=-(1/4:ℂ)-Complex.I* ((u/2:ℝ):ℂ):=by
      push_cast;ring
    have hA:-((1/2:ℂ)-Complex.I* (u:ℂ))/2=-(1/4:ℂ)+Complex.I* ((u/2:ℝ):ℂ):=by
      push_cast;ring
    have hB: ((1/2:ℂ)+Complex.I* (u:ℂ))/2=b2 u:=by
      dsimp [b2];push_cast;ring
    have hC: ((1/2:ℂ)-Complex.I* (u:ℂ))/2=b1 u:=by
      dsimp [b1];push_cast;ring
    rw [hz,hA,hB,hC,mul_div_mul_comm,mul_pow,←𝕽 _ _ c0]
    have hr: ((Real.pi:ℂ)^ (-(1/4:ℂ)-Complex.I* ((u/2:ℝ):ℂ)-
        (-(1/4:ℂ)+Complex.I* ((u/2:ℝ):ℂ))))^2=
        𝒵 (-Complex.I* ((2*𝒞 Real.pi*u:ℝ):ℂ)):=by
      rw [𝓉 c0,←𝓽 𝕟.le,
        ←𝕻]
      congr 1;push_cast;ring
    rw [hr,mul_right_comm,←𝔃]
    congr 2;push_cast;ring
  rw [ht]
  have b4:b2 t∈ah:=bc t
  have hu:b1 t∈ah:=by simp [b1,ah]
  have hv:𝒢 (b2 t)≠0:=𝓍 b4
  have b3:𝒢 (b1 t)≠0:=𝓍 hu
  have h6:HasDerivAt 𝒢 (deriv 𝒢 (b2 t)) (b2 t):=
    (𝔖 _ fun m h=>by
      have :=congrArg 𝓻 h
      simp only [b2,𝓨,𝔉,𝔜,𝓙,
        𝓷,zero_mul,𝓸,𝓘,mul_zero,sub_self,add_zero,
        𝔞,𝓒] at this
      linarith [𝒱 (α:=ℝ) m]).hasDerivAt
  have h4:HasDerivAt 𝒢 (deriv 𝒢 (b1 t)) (b1 t):=
    (𝔖 _ fun m h=>by
      have :=congrArg 𝓻 h
      simp only [b1,𝕆,𝔉,𝔜,𝓙,
        𝓷,zero_mul,𝓸,𝓘,mul_zero,sub_self,sub_zero,
        𝔞,𝓒] at this
      linarith [𝒱 (α:=ℝ) m]).hasDerivAt
  have h0:HasDerivAt b2 (Complex.I/2) t:=by
    have h1:HasDerivAt (fun u:ℝ=> ((u/2:ℝ):ℂ)) ((1/2:ℝ):ℂ) t:=by
      simpa using ((hasDerivAt_id t).div_const (2:ℝ)).ofReal_comp
    exact ((h1.const_mul Complex.I).const_add (1/4:ℂ)).congr_deriv (by push_cast;ring)
  have gn:HasDerivAt b1 (-(Complex.I/2)) t:=by
    have h1:HasDerivAt (fun u:ℝ=> ((u/2:ℝ):ℂ)) ((1/2:ℝ):ℂ) t:=by
      simpa using ((hasDerivAt_id t).div_const (2:ℝ)).ofReal_comp
    exact ((hasDerivAt_const t (1/4:ℂ)).sub (h1.const_mul Complex.I)).congr_deriv (by push_cast;ring)
  have h5:HasDerivAt (fun u=>𝒢 (b2 u))
      (𝒳 (b2 t)*𝒢 (b2 t)* (Complex.I/2)) t:=by
    have h:=(h6.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h0
    refine h.congr_deriv ?_
    change (Complex.I/2)•deriv 𝒢 (b2 t)=_
    rw [smul_eq_mul,𝔎,logDeriv_apply,div_mul_cancel₀ _ hv,mul_comm]
  have h3:HasDerivAt (fun u=>𝒢 (b1 u))
      (𝒳 (b1 t)*𝒢 (b1 t)* (-(Complex.I/2))) t:=by
    have h:=(h4.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t gn
    refine h.congr_deriv ?_
    change (-(Complex.I/2))•deriv 𝒢 (b1 t)=_
    rw [smul_eq_mul,𝔎,logDeriv_apply,div_mul_cancel₀ _ b3,mul_comm]
  have hh:HasDerivAt (fun u=> (𝒢 (b2 u)/𝒢 (b1 u))^2)
      (2* (𝒢 (b2 t)/𝒢 (b1 t))^1*
        ((𝒳 (b2 t)*𝒢 (b2 t)* (Complex.I/2)*𝒢 (b1 t)-
          𝒢 (b2 t)* (𝒳 (b1 t)*𝒢 (b1 t)* (-(Complex.I/2))))/
          𝒢 (b1 t)^2)) t:=
    (h5.div h3 b3).pow 2
  have es:HasDerivAt
      (fun u:ℝ=>𝒵 (-Complex.I* (((2*𝒞 Real.pi+𝒞 (k:ℝ))*u:ℝ):ℂ)))
      (𝒵 (-Complex.I* (((2*𝒞 Real.pi+𝒞 (k:ℝ))*t:ℝ):ℂ))*
        (-Complex.I* ((2*𝒞 Real.pi+𝒞 (k:ℝ):ℝ):ℂ))) t:=by
    have h1:HasDerivAt (fun u:ℝ=> (((2*𝒞 Real.pi+𝒞 (k:ℝ))*u:ℝ):ℂ))
        ((2*𝒞 Real.pi+𝒞 (k:ℝ):ℝ):ℂ) t:=by
      simpa using ((hasDerivAt_id t).const_mul (2*𝒞 Real.pi+𝒞 (k:ℝ))).ofReal_comp
    exact (h1.const_mul (-Complex.I)).cexp
  have hmul:=es.mul hh
  refine hmul.congr_deriv ?_
  have hn:b1 t=star (b2 t):=by
    simp [b1,b2,sub_eq_add_neg]
  have hl:𝒳 (b2 t)+𝒳 (b1 t)=
      ((2*ar t:ℝ):ℂ):=by
    rw [hn,h8 b4,𝓏,𝖁]
    simp [ar,b2]
  unfold an
  have hE: ((2*ar t:ℝ):ℂ)=𝒳 (b2 t)+𝒳 (b1 t):=
    hl.symm
  have e3: ((2*ar t-2*𝒞 Real.pi-𝒞 (k:ℝ):ℝ):ℂ)=
      (𝒳 (b2 t)+𝒳 (b1 t))-
        ((2*𝒞 Real.pi+𝒞 (k:ℝ):ℝ):ℂ):=by
    rw [←hE]
    push_cast
    ring
  rw [e3]
  field_simp [b3]
  ring
private lemma g2 {k:ℕ} (_hk:1≤k) {t:ℝ} (ht:4≤t):
    |an k t- (2*𝒞 (t/ (2*Real.pi))-𝒞 (k:ℝ))| ≤8/t:=by
  have b3:0<t:=by linarith
  have b2:2*𝒞 (t/2)-2*𝒞 Real.pi=2*𝒞 (t/ (2*Real.pi)):=by
    rw [show t/ (2*Real.pi)=(t/2)/Real.pi by ring,
      𝓢 (by positivity) Real.pi_ne_zero]
    ring
  have b1:an k t- (2*𝒞 (t/ (2*Real.pi))-𝒞 (k:ℝ))=
      2* (ar t-𝒞 (t/2)):=by
    unfold an
    linarith [b2]
  rw [b1,abs_mul,abs_of_pos two_pos]
  have b4:=i4 ht
  linarith [show 2* (4/t)=8/t by ring]
private lemma eO {m n:ℕ} (hm:1≤ m) (hn:m≤n)
    {T:ℝ} (hT:10000≤T) (hV:2*Real.pi* (n:ℝ)≤T):
    let a:=max (10000:ℝ) (2*Real.pi* (n:ℝ))
    (2*m≤n→‖∫t in a..T,ag (m*n) t‖ ≤8)∧
    (m+4≤n→n<2*m→‖∫t in a..T,ag (m*n) t‖ ≤12* (m:ℝ)/ ((n-m:ℕ):ℝ))∧
    (n< m+4→‖∫t in a..T,ag (m*n) t‖ ≤4200*𝒥 (m:ℝ)):=by
  intro a
  have hC:10000≤a:=le_max_left _ _
  have jt:2*Real.pi* (n:ℝ)≤a:=le_max_right _ _
  have gn:a≤T:=max_le hT hV
  have b1: (0:ℝ)< (m:ℝ):=𝒹.mpr (by omega)
  have c0: (0:ℝ)< (n:ℝ):=𝒹.mpr (by omega)
  have e3:1≤ m*n:=𝓅.mpr (mul_ne_zero (by omega) (by omega))
  have h4:∀t:ℝ,HasDerivAt (an (m*n)) (2*aw t) t:=by
    intro t
    unfold an
    exact (((fF t).const_mul 2).sub_const (2*𝒞 Real.pi)).sub_const
      (𝒞 ((m*n:ℕ):ℝ))
  have b4:Continuous (fun t=>2*aw t):=continuous_const.mul eQ
  have h6:∀t:ℝ,4≤t→2/ (5*t)≤2*aw t:=fun t ht=>by
    have h:=eH ht
    linarith [show 2* (1/ (5*t))=2/ (5*t) by ring]
  have jn:𝒞 ((n:ℝ)/ (m:ℝ))-8/a≤an (m*n) a:=by
    have h1:=g2 e3 (show 4≤a by linarith)
    rw [abs_le] at h1
    have jo:𝒞 ((n:ℝ)/ (m:ℝ))≤2*𝒞 (a/ (2*Real.pi))-𝒞 ((m*n:ℕ):ℝ):=by
      have hX: (n:ℝ)≤a/ (2*Real.pi):=by
        rw [le_div_iff₀ (by positivity : (0:ℝ)<2*Real.pi)]
        linarith
      have jN:=𝒻 c0 hX
      rw [𝓖,𝔬 b1.ne' c0.ne',𝓢 c0.ne' b1.ne']
      linarith
    linarith
  have es:∀ {c d lam:ℝ},4≤c→c≤d→0<lam→lam≤an (m*n) c→
      ‖∫t in c..d,ag (m*n) t‖ ≤2/lam:=by
    intro c d lam hQ b3 hK b2
    refine er b3 hK
      (fun t _=>dq (m*n) t)
      (fun t _=>cS e3 t)
      (fun t _=>h4 t)
      b4.continuousOn
      (fun t ht=> ?_)
      b2
    rw [𝕙 b3] at ht
    have h0:4≤t:=hQ.trans ht.1
    have :=h6 t h0
    have jx:0<t:=by linarith
    have :0≤2/ (5*t):=by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  ·
    intro hN
    have hz: (2:ℝ)≤ (n:ℝ)/ (m:ℝ):=by
      rw [le_div_iff₀ b1]
      exact_mod_cast hN
    have jB: (1/2:ℝ)≤𝒞 ((n:ℝ)/ (m:ℝ)):=by
      have h1:=𝒻 two_pos hz
      have h2:=𝕀
      linarith
    have hl:8/a≤1/4:=by
      rw [div_le_iff₀ (by linarith :0<a)];linarith
    have b2: (1/4:ℝ)≤an (m*n) a:=by linarith
    have hb:=es (by linarith) gn (by norm_num) b2
    linarith [show (2:ℝ)/ (1/4:ℝ)=8 by norm_num]
  ·
    intro jG jC
    set k:ℕ:=n-m
    have hR:4≤k:=by omega
    have hS:k< m:=by omega
    have hv: (0:ℝ)< (k:ℝ):=𝒹.mpr (by omega)
    have hF: (n:ℝ)=(m:ℝ)+ (k:ℝ):=by
      have :n=m+k:=by omega
      exact_mod_cast this
    have jq: (k:ℝ)/ (2* (m:ℝ))≤𝒞 ((n:ℝ)/ (m:ℝ)):=by
      have h1: (n:ℝ)/ (m:ℝ)=1+ (k:ℝ)/ (m:ℝ):=by
        rw [hF,add_div,div_self b1.ne']
      rw [h1]
      set x:ℝ:=(k:ℝ)/ (m:ℝ)
      have jF:0≤x:=by positivity
      have jy:x≤1:=by
        dsimp [x];rw [div_le_one b1];exact_mod_cast hS.le
      have hH:1/ (1+x)≤𝓭 (-(x/ (1+x))):=by
        have h:=𝔔 (-(x/ (1+x)))
        have heq:-(x/ (1+x))+1=1/ (1+x):=by
          field_simp [show (1+x)≠0 by linarith];ring
        linarith
      have hM:=𝒻 (by positivity :0<1/ (1+x)) hH
      rw [𝓢 one_ne_zero (by linarith :1+x≠0),𝔫,zero_sub,
        𝔘] at hM
      have h2:x/2≤x/ (1+x):=by
        rw [div_le_div_iff₀ two_pos (by linarith :0<1+x)]
        nlinarith
      dsimp [x] at h2⊢
      linarith [show (k:ℝ)/ (m:ℝ)/2=(k:ℝ)/ (2* (m:ℝ)) by ring]
    have jz:6* (m:ℝ)≤a:=by
      have jO:3<Real.pi:=𝕏
      have jL: (m:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
      nlinarith
    have hl:8/a≤4/ (3* (m:ℝ)):=by
      rw [div_le_div_iff₀ (by linarith :0<a) (by positivity)]
      nlinarith
    have b2: (k:ℝ)/ (6* (m:ℝ))≤an (m*n) a:=by
      have jI: (4:ℝ)≤ (k:ℝ):=by exact_mod_cast hR
      have jA: (k:ℝ)/ (6* (m:ℝ))≤ (k:ℝ)/ (2* (m:ℝ))-4/ (3* (m:ℝ)):=by
        rw [show (k:ℝ)/ (2* (m:ℝ))-4/ (3* (m:ℝ))=(3* (k:ℝ)-8)/ (6* (m:ℝ)) by
          field_simp [b1.ne'];ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hb:=es (by linarith) gn (by positivity) b2
    calc ‖∫t in a..T,ag (m*n) t‖
        ≤2/ ((k:ℝ)/ (6* (m:ℝ))):=hb
      _=12* (m:ℝ)/ (k:ℝ):=by field_simp [hv.ne',b1.ne'];ring
  ·
    intro jJ
    set δ:ℝ:=40*𝒥 a
    have hY:100≤𝒥 a:=by
      rw [show (100:ℝ)=𝒥 10000 by norm_num]
      exact 𝔙 hC
    have h3:0<𝒥 a:=by linarith
    have js:0<δ:=by positivity
    have jm:δ≤a:=by
      have hr:𝒥 a*𝒥 a=a:=𝔾 (by linarith)
      dsimp [δ];nlinarith
    have h5:Continuous (ag (m*n)):=
      continuous_iff_continuousAt.mpr fun u=> (cS e3 u).continuousAt
    have hh:∀ {c d:ℝ},c≤d→‖∫t in c..d,ag (m*n) t‖ ≤d-c:=by
      intro c d b3
      calc ‖∫t in c..d,ag (m*n) t‖
          ≤∫t in c..d, ‖ag (m*n) t‖ :=intervalIntegral.norm_integral_le_integral_norm b3
        _=∫_t in c..d,(1:ℝ):=intervalIntegral.integral_congr fun t _=>dq (m*n) t
        _=d-c:=by simp
    have ih:‖∫t in a..T,ag (m*n) t‖ ≤42*𝒥 a:=by
      rcases le_or_gt T (a+δ) with hA | hE
      · have :=hh gn
        dsimp [δ] at hA
        linarith
      · have hB: (∫t in a..T,ag (m*n) t)=
            (∫t in a..(a+δ),ag (m*n) t)+ (∫t in (a+δ)..T,ag (m*n) t):=
          (intervalIntegral.integral_add_adjacent_intervals
            (h5.intervalIntegrable _ _) (h5.intervalIntegrable _ _)).symm
        have ju:‖∫t in a..(a+δ),ag (m*n) t‖ ≤40*𝒥 a:=by
          have :=hh (show a≤a+δ by linarith)
          dsimp [δ] at this⊢;linarith
        have jH:8/𝒥 a≤an (m*n) (a+δ)-an (m*n) a:=by
          have hJ:an (m*n) (a+δ)-an (m*n) a=
              ∫t in a..(a+δ),2*aw t:=
            (intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun t _=>h4 t) (b4.intervalIntegrable a (a+δ))).symm
          rw [hJ]
          have hU:∀t∈Set.Icc a (a+δ),1/ (5*a)≤2*aw t:=by
            intro t ht
            have h0:4≤t:=by linarith [ht.1]
            have jE:t≤2*a:=by linarith [ht.2]
            have h1:=h6 t h0
            have h2:1/ (5*a)≤2/ (5*t):=by
              rw [div_le_div_iff₀ (by linarith) (by linarith)];linarith
            linarith
          calc 8/𝒥 a
              =(a+δ-a)* (1/ (5*a)):=by
                have hr:𝒥 a^2=a:=𝓮 (by linarith)
                dsimp [δ]
                rw [add_sub_cancel_left]
                field_simp [h3.ne',(show a≠0 by linarith)]
                nlinarith
            _=∫_t in a..(a+δ),(1/ (5*a)):=by simp;ring
            _≤∫t in a..(a+δ),2*aw t:=
                intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
                  (b4.intervalIntegrable a (a+δ)) hU
        have hZ:-(1/𝒥 a)≤an (m*n) a:=by
          have jr:0≤𝒞 ((n:ℝ)/ (m:ℝ)):=
            𝓈 ((one_le_div b1).mpr (by exact_mod_cast hn))
          have hl:8/a≤1/𝒥 a:=by
            rw [div_le_div_iff₀ (by linarith) h3]
            have hr:𝒥 a*𝒥 a=a:=𝔾 (by linarith)
            nlinarith
          linarith
        have b2:1/𝒥 a≤an (m*n) (a+δ):=by
          have jM: (0:ℝ)<1/𝒥 a:=by positivity
          have heq:8/𝒥 a-1/𝒥 a=7* (1/𝒥 a):=by ring
          linarith
        have jv:‖∫t in (a+δ)..T,ag (m*n) t‖ ≤2*𝒥 a:=by
          have hb:=es (by linarith) hE.le (by positivity) b2
          simpa [div_div_eq_mul_div] using hb
        rw [hB]
        exact (norm_add_le _ _).trans (by linarith)
    have jl:𝒥 a≤100*𝒥 (m:ℝ):=by
      have jK: (1:ℝ)≤ (m:ℝ):=by exact_mod_cast hm
      have hu:a≤10000* (m:ℝ):=by
        dsimp [a]
        apply max_le
        · nlinarith
        · have jD: (n:ℝ)≤5* (m:ℝ):=by
            have :n≤5*m:=by omega
            exact_mod_cast this
          have jw:Real.pi<4:=𝓺
          nlinarith
      calc 𝒥 a≤𝒥 (10000* (m:ℝ)):=𝔙 hu
        _=𝒥 10000*𝒥 (m:ℝ):=𝓲 (by norm_num) (m:ℝ)
        _=100*𝒥 (m:ℝ):=by norm_num
    linarith
private lemma ft {T:ℝ} (hT:2*Real.pi≤T):
    let N:=⌊T/ (2*Real.pi)⌋₊
    |∑m∈𝒜 1 N,∑n∈𝒜 1 N,
      if m≠n then
        ∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
          (a1 m t*star (a1 n t)).re
      else 0| ≤
      200* (N:ℝ)* (𝒞 (2* (N:ℝ))+1)^3:=by
  intro N
  have hM: (0:ℝ)<2*Real.pi:=by positivity
  have e3:1≤N:=𝓅.mpr (by
    intro h0
    have :=𝔁.mp h0
    have : (1:ℝ)≤T/ (2*Real.pi):=(one_le_div hM).mpr hT
    linarith)
  have hB: (0:ℝ)≤ (N:ℝ):=𝒱 N
  have hS:∀m n:ℕ,1≤ m→1≤n→
      |∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
        (a1 m t*star (a1 n t)).re| =
      |∫t in (max (2*Real.pi* (n:ℝ)) (2*Real.pi* (m:ℝ)))..T,
        (a1 n t*star (a1 m t)).re| :=by
    intro m n _ _
    rw [max_comm]
    congr 1
    refine intervalIntegral.integral_congr fun t _=> ?_
    have hE: (a1 m t*star (a1 n t)).re=
        (star (a1 m t*star (a1 n t))).re:=by
      simp
    rw [hE,star_mul',star_star,mul_comm]
  have jr:|∑m∈𝒜 1 N,∑n∈𝒜 1 N,
      if m≠n then
        ∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
          (a1 m t*star (a1 n t)).re
      else 0| ≤
      2*∑m∈𝒜 1 N,∑n∈𝒜 1 N,
        if m<n then
          |∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
            (a1 m t*star (a1 n t)).re|
        else 0:=by
    have h1:|∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          if m≠n then
            ∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
              (a1 m t*star (a1 n t)).re
          else 0| ≤
        ∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          |if m≠n then
            ∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
              (a1 m t*star (a1 n t)).re
          else 0| :=
      (𝓠 _ _).trans
        (𝒲 fun m _=>𝓠 _ _)
    have hZ:∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          |if m≠n then
            ∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
              (a1 m t*star (a1 n t)).re
          else 0| =
        (∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          if m<n then
            |∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
              (a1 m t*star (a1 n t)).re|
          else 0)+
        (∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          if n< m then
            |∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
              (a1 m t*star (a1 n t)).re|
          else 0):=by
      rw [←𝒿]
      refine 𝒪 rfl fun m _=> ?_
      rw [←𝒿]
      refine 𝒪 rfl fun n _=> ?_
      rcases lt_trichotomy m n with b1 | rfl | es
      · simp [b1,b1.ne,b1.not_gt]
      · simp
      · simp [es,es.ne',es.not_gt]
    have jo:∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          (if n< m then
            |∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
              (a1 m t*star (a1 n t)).re|
          else 0)=
        ∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          (if m<n then
            |∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
              (a1 m t*star (a1 n t)).re|
          else 0):=by
      rw [𝔅]
      refine 𝒪 rfl fun m hm=>𝒪 rfl fun n hn=> ?_
      by_cases h:m<n
      · simp only [if_pos h]
        exact hS n m (𝒩.mp hn).1 (𝒩.mp hm).1
      · simp [h]
    linarith
  have hK:∀m∈𝒜 1 N,∀n∈𝒜 1 N,m<n→
      |∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
        (a1 m t*star (a1 n t)).re| ≤
      (if 2*m≤n then 4* (a0 m/𝒥 (m:ℝ))* (a0 n/𝒥 (n:ℝ)) else 0)+
      (if n<2*m then 4*a0 m*a0 n/ ((n-m:ℕ):ℝ) else 0):=by
    intro m hm n hn b1
    have h6:1≤ m:=(𝒩.mp hm).1
    have hh:1≤n:=(𝒩.mp hn).1
    have b2: (0:ℝ)< (m:ℝ):=𝒹.mpr (by omega)
    have h5: (0:ℝ)< (n:ℝ):=𝒹.mpr (by omega)
    have b3:0<𝒞 (n:ℝ)-𝒞 (m:ℝ):=
      sub_pos.mpr (Ā b2 (by exact_mod_cast b1))
    have hz:|∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
        (a1 m t*star (a1 n t)).re| ≤
        (a0 m*a0 n/𝒥 ((m*n:ℕ):ℝ))*
          (2/ (𝒞 (n:ℝ)-𝒞 (m:ℝ))):=by
      set a:=max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))
      have hC:∫t in a..T,(a1 m t*star (a1 n t)).re=
          (∫t in a..T,a1 m t*star (a1 n t)).re:=by
        have hF:Continuous (fun t=>a1 m t*star (a1 n t)):=
          (aa h6).mul (continuous_star.comp (aa hh))
        exact 𝔐.intervalIntegral_comp_comm (hF.intervalIntegrable a T)
      rw [hC]
      refine (𝔧 _).trans ?_
      have heq: (fun t=>a1 m t*star (a1 n t))=
          fun t=> ((a0 m*a0 n/𝒥 ((m*n:ℕ):ℝ):ℝ):ℂ)*
            𝒵 (Complex.I* (((𝒞 (n:ℝ)-𝒞 (m:ℝ))*t:ℝ):ℂ)):=
        funext (bQ h6 hh)
      rw [heq,intervalIntegral.integral_const_mul,norm_mul,𝓌,𝓆,
        abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hb:=ee (a:=a) (b:=T) b3.ne'
      rwa [abs_of_pos b3] at hb
    refine hz.trans ?_
    by_cases c0:2*m≤n
    · simp only [if_pos c0,if_neg (by omega :¬n<2*m),add_zero]
      have h3: (1/2:ℝ)≤𝒞 (n:ℝ)-𝒞 (m:ℝ):=by
        rw [←𝓢 h5.ne' b2.ne']
        have h1: (2:ℝ)≤ (n:ℝ)/ (m:ℝ):=by
          rw [le_div_iff₀ b2];exact_mod_cast c0
        linarith [𝒻 two_pos h1,𝕀]
      have b4:2/ (𝒞 (n:ℝ)-𝒞 (m:ℝ))≤4:=by
        rw [div_le_iff₀ b3];linarith
      rw [𝓖,𝓲 b2.le]
      calc (a0 m*a0 n/ (𝒥 (m:ℝ)*𝒥 (n:ℝ)))*
            (2/ (𝒞 (n:ℝ)-𝒞 (m:ℝ)))
          ≤ (a0 m*a0 n/ (𝒥 (m:ℝ)*𝒥 (n:ℝ)))*4:=
            mul_le_mul_of_nonneg_left b4 (by positivity)
        _=4* (a0 m/𝒥 (m:ℝ))* (a0 n/𝒥 (n:ℝ)):=by ring
    · have hH:n<2*m:=by omega
      simp only [if_neg c0,if_pos hH,zero_add]
      set k:ℕ:=n-m
      have h4: (0:ℝ)< (k:ℝ):=𝒹.mpr (by omega)
      have hU:k< m:=by omega
      have hJ: (n:ℝ)=(m:ℝ)+ (k:ℝ):=by
        have :n=m+k:=by omega
        exact_mod_cast this
      have h3: (k:ℝ)/ (2* (m:ℝ))≤𝒞 (n:ℝ)-𝒞 (m:ℝ):=by
        rw [←𝓢 h5.ne' b2.ne',hJ,add_div,div_self b2.ne']
        set x:ℝ:=(k:ℝ)/ (m:ℝ)
        have ih:x≤1:=by dsimp [x];rw [div_le_one b2];exact_mod_cast hU.le
        have jq:0≤x:=by positivity
        have hQ:1/ (1+x)≤𝓭 (-(x/ (1+x))):=by
          have h:=𝔔 (-(x/ (1+x)))
          have heq:-(x/ (1+x))+1=1/ (1+x):=by
            field_simp [show (1+x)≠0 by linarith];ring
          linarith
        have hR:=𝒻 (by positivity :0<1/ (1+x)) hQ
        rw [𝓢 one_ne_zero (by linarith :1+x≠0),𝔫,zero_sub,
          𝔘] at hR
        have h2:x/2≤x/ (1+x):=by
          rw [div_le_div_iff₀ two_pos (by linarith :0<1+x)];nlinarith
        dsimp [x] at h2⊢
        linarith [show (k:ℝ)/ (m:ℝ)/2=(k:ℝ)/ (2* (m:ℝ)) by ring]
      have b4:2/ (𝒞 (n:ℝ)-𝒞 (m:ℝ))≤4* (m:ℝ)/ (k:ℝ):=by
        calc 2/ (𝒞 (n:ℝ)-𝒞 (m:ℝ))
            ≤2/ ((k:ℝ)/ (2* (m:ℝ))):=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) h3
          _=4* (m:ℝ)/ (k:ℝ):=by field_simp [h4.ne',b2.ne'];ring
      have hr: (m:ℝ)≤𝒥 ((m*n:ℕ):ℝ):=by
        rw [𝔭 b2.le (by positivity)]
        have :m*m≤ m*n:=𝓾 m b1.le
        rw [sq];exact_mod_cast this
      calc (a0 m*a0 n/𝒥 ((m*n:ℕ):ℝ))*
            (2/ (𝒞 (n:ℝ)-𝒞 (m:ℝ)))
          ≤ (a0 m*a0 n/ (m:ℝ))* (4* (m:ℝ)/ (k:ℝ)):=by
            refine mul_le_mul ?_ b4 (by positivity) (by positivity)
            exact div_le_div_of_nonneg_left (mul_nonneg (ak m) (ak n))
              b2 hr
        _=4*a0 m*a0 n/ (k:ℝ):=by field_simp [b2.ne',h4.ne']
  have hY:∑m∈𝒜 1 N,∑n∈𝒜 1 N,
        (if m<n then
          |∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
            (a1 m t*star (a1 n t)).re|
        else 0)≤
      (4* (∑n∈𝒜 1 N,a0 n/𝒥 (n:ℝ))^2)+
      (4*∑k∈𝒜 1 N,((1:ℝ)/ (k:ℝ))*∑m∈𝒜 1 N,a0 m*a0 (m+k)):=by
    have hA:∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          (if m<n then
            |∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
              (a1 m t*star (a1 n t)).re|
          else 0)≤
        (∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          4* (a0 m/𝒥 (m:ℝ))* (a0 n/𝒥 (n:ℝ)))+
        (∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          if m<n∧n<2*m then 4*a0 m*a0 n/ ((n-m:ℕ):ℝ) else 0):=by
      rw [←𝒿]
      refine 𝒲 fun m hm=> ?_
      rw [←𝒿]
      refine 𝒲 fun n hn=> ?_
      by_cases b1:m<n
      · rw [if_pos b1]
        refine (hK m hm n hn b1).trans ?_
        apply add_le_add
        · split_ifs
          · exact le_rfl
          · positivity
        · by_cases h2:n<2*m
          · simp [b1,h2]
          · simp [b1,h2]
      · rw [if_neg b1]
        have hnot:¬ (m<n∧n<2*m):=fun h=>b1 h.1
        rw [if_neg hnot,add_zero]
        positivity
    refine hA.trans (add_le_add ?_ ?_)
    · have heq:∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          4* (a0 m/𝒥 (m:ℝ))* (a0 n/𝒥 (n:ℝ))=
          4* (∑n∈𝒜 1 N,a0 n/𝒥 (n:ℝ))^2:=by
        simp_rw [mul_assoc,←𝒴,←𝓊]
        ring
      exact le_of_eq heq
    ·
      rw [←𝓹]
      have hN:4*∑k∈𝒜 1 N,((1:ℝ)/ (k:ℝ))*
            ∑m∈𝒜 1 N,a0 m*a0 (m+k)=
          ∑p∈ (𝒜 1 N)×ˢ (𝒜 1 N),
            4*a0 p.2*a0 (p.2+p.1)/ (p.1:ℝ):=by
        rw [𝓦,𝒴]
        refine 𝒪 rfl fun k _=> ?_
        rw [𝒴,𝒴]
        refine 𝒪 rfl fun m _=>by ring
      rw [hN]
      refine aW (fun p=> (p.2-p.1,p.1)) ?_ ?_ ?_ ?_
      · intro p hp gn
        simp only [𝓧,𝒩] at hp⊢
        have jl:p.1<p.2∧p.2<2*p.1:=by
          by_contra hc;simp [hc] at gn
        exact ⟨⟨by omega,by omega⟩,hp.1⟩
      · intro p₁ _ hu p₂ _ hv heq
        have jm:p₁.1<p₁.2∧p₁.2<2*p₁.1:=by
          by_contra hc;simp [hc] at hu
        have jn:p₂.1<p₂.2∧p₂.2<2*p₂.1:=by
          by_contra hc;simp [hc] at hv
        simp only [Prod.mk.injEq] at heq
        ext <;>omega
      · intro p _
        positivity
      · intro p _ gn
        have hc:p.1<p.2∧p.2<2*p.1:=by
          by_contra hc;simp [hc] at gn
        rw [if_pos hc]
        dsimp only
        rw [𝕐 hc.1.le]
  have hX:1≤𝒞 (2* (N:ℝ))+1:=by
    have : (1:ℝ)≤2* (N:ℝ):=by
      have : (1:ℝ)≤ (N:ℝ):=by exact_mod_cast e3
      linarith
    linarith [𝓈 this]
  have hl:𝒞 (N:ℝ)+1≤𝒞 (2* (N:ℝ))+1:=by
    have ht: (0:ℝ)< (N:ℝ):=𝒹.mpr (by omega)
    linarith [𝒻 ht (show (N:ℝ)≤2* (N:ℝ) by linarith)]
  have js: (∑n∈𝒜 1 N,a0 n/𝒥 (n:ℝ))^2≤
      4* (N:ℝ)* (𝒞 (2* (N:ℝ))+1)^2:=by
    have h1:=bm e3
    have hV:0≤∑n∈𝒜 1 N,a0 n/𝒥 (n:ℝ):=
      𝓫 fun _ _=>by positivity
    have h2:∑n∈𝒜 1 N,a0 n/𝒥 (n:ℝ)≤
        2*𝒥 (N:ℝ)* (𝒞 (2* (N:ℝ))+1):=by
      refine h1.trans (mul_le_mul_of_nonneg_left hl (by positivity))
    calc (∑n∈𝒜 1 N,a0 n/𝒥 (n:ℝ))^2
        ≤ (2*𝒥 (N:ℝ)* (𝒞 (2* (N:ℝ))+1))^2:=
          pow_le_pow_left₀ hV h2 2
      _=4* (𝒥 (N:ℝ)^2)* (𝒞 (2* (N:ℝ))+1)^2:=by ring
      _=4* (N:ℝ)* (𝒞 (2* (N:ℝ))+1)^2:=by rw [𝓮 hB]
  have jt:=bo e3
  nlinarith
private lemma fS {T:ℝ} (hT:10000≤T):
    let N:=⌊T/ (2*Real.pi)⌋₊
    |∑m∈𝒜 1 N,∑n∈𝒜 1 N,
      ∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
        (star (a2 t)* (a1 m t*a1 n t)).re| ≤
      200000* ((N:ℝ)+4)* (𝒞 (2* ((N:ℝ)+4))+1)^3:=by
  intro N
  have b4: (0:ℝ)<2*Real.pi:=by positivity
  have h4:1≤N:=𝓅.mpr (by
    intro h0
    have :=𝔁.mp h0
    have jG:Real.pi<4:=𝓺
    have : (1:ℝ)≤T/ (2*Real.pi):=(one_le_div b4).mpr (by linarith)
    linarith)
  have hK: (0:ℝ)≤ (N:ℝ):=𝒱 N
  have jm:∀m n:ℕ,
      |∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
        (star (a2 t)* (a1 m t*a1 n t)).re| =
      |∫t in (max (10000:ℝ) (max (2*Real.pi* (n:ℝ)) (2*Real.pi* (m:ℝ))))..T,
        (star (a2 t)* (a1 n t*a1 m t)).re| :=by
    intro m n
    rw [max_comm (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))]
    congr 1
    refine intervalIntegral.integral_congr fun t _=> ?_
    rw [mul_comm (a1 m t) (a1 n t)]
  have jC:|∑m∈𝒜 1 N,∑n∈𝒜 1 N,
      ∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
        (star (a2 t)* (a1 m t*a1 n t)).re| ≤
      2*∑m∈𝒜 1 N,∑n∈𝒜 1 N,
        if m≤n then
          |∫t in (max (10000:ℝ) (2*Real.pi* (n:ℝ)))..T,
            (star (a2 t)* (a1 m t*a1 n t)).re|
        else 0:=by
    have h1:|∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          ∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
            (star (a2 t)* (a1 m t*a1 n t)).re| ≤
        ∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          |∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
            (star (a2 t)* (a1 m t*a1 n t)).re| :=
      (𝓠 _ _).trans
        (𝒲 fun m _=>𝓠 _ _)
    have jy:∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          |∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
            (star (a2 t)* (a1 m t*a1 n t)).re| ≤
        (∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          if m≤n then
            |∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
              (star (a2 t)* (a1 m t*a1 n t)).re|
          else 0)+
        (∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          if n≤ m then
            |∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
              (star (a2 t)* (a1 m t*a1 n t)).re|
          else 0):=by
      rw [←𝒿]
      refine 𝒲 fun m _=> ?_
      rw [←𝒿]
      refine 𝒲 fun n _=> ?_
      rcases le_total m n with hle | jq
      · rw [if_pos hle]
        split_ifs <;>linarith [abs_nonneg (∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
          (star (a2 t)* (a1 m t*a1 n t)).re)]
      · rw [if_pos jq]
        split_ifs <;>linarith [abs_nonneg (∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
          (star (a2 t)* (a1 m t*a1 n t)).re)]
    have jB:∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          (if n≤ m then
            |∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
              (star (a2 t)* (a1 m t*a1 n t)).re|
          else 0)=
        ∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          (if m≤n then
            |∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
              (star (a2 t)* (a1 m t*a1 n t)).re|
          else 0):=by
      rw [𝔅]
      refine 𝒪 rfl fun m _=>𝒪 rfl fun n _=> ?_
      by_cases h:m≤n
      · simp only [if_pos h];exact jm n m
      · simp [h]
    have ju:∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          (if m≤n then
            |∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
              (star (a2 t)* (a1 m t*a1 n t)).re|
          else 0)=
        ∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          (if m≤n then
            |∫t in (max (10000:ℝ) (2*Real.pi* (n:ℝ)))..T,
              (star (a2 t)* (a1 m t*a1 n t)).re|
          else 0):=by
      refine 𝒪 rfl fun m _=>𝒪 rfl fun n _=> ?_
      by_cases h:m≤n
      · simp only [if_pos h]
        have hX:max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))=2*Real.pi* (n:ℝ):=
          max_eq_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) b4.le)
        rw [hX]
      · simp [h]
    linarith
  have hU:∀m∈𝒜 1 N,∀n∈𝒜 1 N,m≤n→
      |∫t in (max (10000:ℝ) (2*Real.pi* (n:ℝ)))..T,
        (star (a2 t)* (a1 m t*a1 n t)).re| ≤
      8* (a0 m/𝒥 (m:ℝ))* (a0 n/𝒥 (n:ℝ))+
      (if m+4≤n∧n<2*m then 12*a0 m*a0 n/ ((n-m:ℕ):ℝ) else 0)+
      (if n< m+4 then 8400*a0 n else 0):=by
    intro m hm n hn b1
    have c0:1≤ m:=(𝒩.mp hm).1
    have ht:1≤n:=(𝒩.mp hn).1
    have b2: (0:ℝ)< (m:ℝ):=𝒹.mpr (by omega)
    have jx: (0:ℝ)< (n:ℝ):=𝒹.mpr (by omega)
    have jr:2*Real.pi* (n:ℝ)≤T:=by
      have h1: (n:ℝ)≤T/ (2*Real.pi):=
        (𝓑 (div_nonneg (by linarith) b4.le)).mp (𝒩.mp hn).2
      linarith [(le_div_iff₀ b4).mp h1]
    set a:=max (10000:ℝ) (2*Real.pi* (n:ℝ))
    have gn:|∫t in a..T,(star (a2 t)* (a1 m t*a1 n t)).re| ≤
        (a0 m*a0 n/𝒥 ((m*n:ℕ):ℝ))*‖∫t in a..T,ag (m*n) t‖ :=by
      have hM:Continuous (fun t=>star (a2 t)* (a1 m t*a1 n t)):=
        (continuous_star.comp aO).mul
          ((aa c0).mul (aa ht))
      have hC:∫t in a..T,(star (a2 t)* (a1 m t*a1 n t)).re=
          (∫t in a..T,star (a2 t)* (a1 m t*a1 n t)).re:=
        𝔐.intervalIntegral_comp_comm (hM.intervalIntegrable a T)
      rw [hC]
      refine (𝔧 _).trans ?_
      have heq: (fun t=>star (a2 t)* (a1 m t*a1 n t))=
          fun t=> ((a0 m*a0 n/𝒥 ((m*n:ℕ):ℝ):ℝ):ℂ)*ag (m*n) t:=by
        ext t
        rw [cH c0 ht t]
        unfold ag
        ring
      rw [heq,intervalIntegral.integral_const_mul,norm_mul,𝓌,𝓆,
        abs_of_nonneg (by positivity)]
    obtain ⟨hA,hB,hC⟩:=eO c0 b1 hT jr
    have h6: (m:ℝ)≤𝒥 ((m*n:ℕ):ℝ):=by
      rw [𝔭 b2.le (by positivity)]
      have :m*m≤ m*n:=𝓾 m b1
      rw [sq];exact_mod_cast this
    by_cases jn:2*m≤n
    · have h1:=gn.trans (mul_le_mul_of_nonneg_left (hA jn) (by positivity))
      have h2: (a0 m*a0 n/𝒥 ((m*n:ℕ):ℝ))*8=
          8* (a0 m/𝒥 (m:ℝ))* (a0 n/𝒥 (n:ℝ)):=by
        rw [𝓖,𝓲 b2.le];ring
      have hZ:0≤ (if m+4≤n∧n<2*m then 12*a0 m*a0 n/ ((n-m:ℕ):ℝ) else 0):=by
        split_ifs <;>positivity
      have ih:0≤ (if n< m+4 then 8400*a0 n else 0):=by
        split_ifs <;>positivity
      linarith
    · by_cases hl:m+4≤n
      · have hh:n<2*m:=by omega
        have h1:=gn.trans (mul_le_mul_of_nonneg_left (hB hl hh) (by positivity))
        have h2: (a0 m*a0 n/𝒥 ((m*n:ℕ):ℝ))* (12* (m:ℝ)/ ((n-m:ℕ):ℝ))≤
            12*a0 m*a0 n/ ((n-m:ℕ):ℝ):=by
          have hH: (0:ℝ)< ((n-m:ℕ):ℝ):=𝒹.mpr (by omega)
          calc (a0 m*a0 n/𝒥 ((m*n:ℕ):ℝ))* (12* (m:ℝ)/ ((n-m:ℕ):ℝ))
              ≤ (a0 m*a0 n/ (m:ℝ))* (12* (m:ℝ)/ ((n-m:ℕ):ℝ)):=by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact div_le_div_of_nonneg_left (mul_nonneg (ak m) (ak n))
                  b2 h6
            _=12*a0 m*a0 n/ ((n-m:ℕ):ℝ):=by field_simp [b2.ne',hH.ne']
        rw [if_pos ⟨hl,hh⟩]
        have hY:0≤8* (a0 m/𝒥 (m:ℝ))* (a0 n/𝒥 (n:ℝ)):=by positivity
        have ih:0≤ (if n< m+4 then 8400*a0 n else 0):=by split_ifs <;>positivity
        linarith
      · have hr:n< m+4:=by omega
        have h1:=gn.trans (mul_le_mul_of_nonneg_left (hC hr) (by positivity))
        have jo:a0 m≤2*𝒥 (m:ℝ):=cU c0
        have h2: (a0 m*a0 n/𝒥 ((m*n:ℕ):ℝ))* (4200*𝒥 (m:ℝ))≤
            8400*a0 n:=by
          have js:𝒥 (m:ℝ)^2=(m:ℝ):=𝓮 b2.le
          calc (a0 m*a0 n/𝒥 ((m*n:ℕ):ℝ))* (4200*𝒥 (m:ℝ))
              ≤ (a0 m*a0 n/ (m:ℝ))* (4200*𝒥 (m:ℝ)):=by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact div_le_div_of_nonneg_left (mul_nonneg (ak m) (ak n))
                  b2 h6
            _≤ ((2*𝒥 (m:ℝ))*a0 n/ (m:ℝ))* (4200*𝒥 (m:ℝ)):=by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right jo (ak n)) b2.le
            _=8400*a0 n:=by
                field_simp [b2.ne']
                rw [js]
                ring
        rw [if_pos hr]
        have hY:0≤8* (a0 m/𝒥 (m:ℝ))* (a0 n/𝒥 (n:ℝ)):=by positivity
        have hZ:0≤ (if m+4≤n∧n<2*m then 12*a0 m*a0 n/ ((n-m:ℕ):ℝ) else 0):=by
          split_ifs <;>positivity
        linarith
  have jt:∑m∈𝒜 1 N,∑n∈𝒜 1 N,
        (if m≤n then
          |∫t in (max (10000:ℝ) (2*Real.pi* (n:ℝ)))..T,
            (star (a2 t)* (a1 m t*a1 n t)).re|
        else 0)≤
      (8* (∑n∈𝒜 1 N,a0 n/𝒥 (n:ℝ))^2)+
      (12*∑k∈𝒜 1 N,((1:ℝ)/ (k:ℝ))*∑m∈𝒜 1 N,a0 m*a0 (m+k))+
      (33600*∑x∈𝒜 1 (N+4),a0 x):=by
    have hJ:∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          (if m≤n then
            |∫t in (max (10000:ℝ) (2*Real.pi* (n:ℝ)))..T,
              (star (a2 t)* (a1 m t*a1 n t)).re|
          else 0)≤
        (∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          8* (a0 m/𝒥 (m:ℝ))* (a0 n/𝒥 (n:ℝ)))+
        (∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          if m+4≤n∧n<2*m then 12*a0 m*a0 n/ ((n-m:ℕ):ℝ) else 0)+
        (∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          if m≤n∧n< m+4 then 8400*a0 n else 0):=by
      simp_rw [←𝒿]
      refine 𝒲 fun m hm=>𝒲 fun n hn=> ?_
      by_cases b1:m≤n
      · rw [if_pos b1]
        refine (hU m hm n hn b1).trans ?_
        have hV: (m≤n∧n< m+4)↔n< m+4:=and_iff_right b1
        simp only [hV,le_rfl]
      · rw [if_neg b1]
        have hR:¬ (m+4≤n∧n<2*m):=fun h=>b1 (by omega)
        have hS:¬ (m≤n∧n< m+4):=fun h=>b1 h.1
        rw [if_neg hR,if_neg hS,add_zero,add_zero]
        positivity
    refine hJ.trans (add_le_add (add_le_add ?_ ?_) ?_)
    · have heq:∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          8* (a0 m/𝒥 (m:ℝ))* (a0 n/𝒥 (n:ℝ))=
          8* (∑n∈𝒜 1 N,a0 n/𝒥 (n:ℝ))^2:=by
        simp_rw [mul_assoc,←𝒴,←𝓊]
        ring
      exact le_of_eq heq
    · rw [←𝓹]
      have h3:12*∑k∈𝒜 1 N,((1:ℝ)/ (k:ℝ))*
            ∑m∈𝒜 1 N,a0 m*a0 (m+k)=
          ∑p∈ (𝒜 1 N)×ˢ (𝒜 1 N),
            12*a0 p.2*a0 (p.2+p.1)/ (p.1:ℝ):=by
        rw [𝓦,𝒴]
        refine 𝒪 rfl fun k _=> ?_
        rw [𝒴,𝒴]
        refine 𝒪 rfl fun m _=>by ring
      rw [h3]
      refine aW (fun p=> (p.2-p.1,p.1)) ?_ ?_ ?_ ?_
      · intro p hp b3
        simp only [𝓧,𝒩] at hp⊢
        have hc:p.1+4≤p.2∧p.2<2*p.1:=by
          by_contra hc;simp [hc] at b3
        exact ⟨⟨by omega,by omega⟩,hp.1⟩
      · intro p₁ _ e3 p₂ _ es heq
        have hN:p₁.1+4≤p₁.2∧p₁.2<2*p₁.1:=by by_contra hc;simp [hc] at e3
        have hQ:p₂.1+4≤p₂.2∧p₂.2<2*p₂.1:=by by_contra hc;simp [hc] at es
        simp only [Prod.mk.injEq] at heq
        ext <;>omega
      · intro p _
        positivity
      · intro p _ b3
        have hc:p.1+4≤p.2∧p.2<2*p.1:=by by_contra hc;simp [hc] at b3
        rw [if_pos hc]
        dsimp only
        rw [𝕐 (by omega :p.1≤p.2)]
    ·
      rw [←𝓹]
      have h3:33600*∑x∈𝒜 1 (N+4),a0 x=
          ∑q∈ (𝒰 4)×ˢ (𝒜 1 (N+4)),8400*a0 q.2:=by
        rw [𝓦]
        dsimp only
        rw [𝔚,𝔷,nsmul_eq_mul,←𝒴]
        ring
      rw [h3]
      refine aW (fun p=> (p.2-p.1,p.2)) ?_ ?_ ?_ ?_
      · intro p hp b3
        simp only [𝓧,𝒩,𝓰] at hp⊢
        have hc:p.1≤p.2∧p.2<p.1+4:=by by_contra hc;simp [hc] at b3
        exact ⟨by omega,⟨by omega,by omega⟩⟩
      · intro p₁ _ e3 p₂ _ es heq
        have hN:p₁.1≤p₁.2∧p₁.2<p₁.1+4:=by by_contra hc;simp [hc] at e3
        have hQ:p₂.1≤p₂.2∧p₂.2<p₂.1+4:=by by_contra hc;simp [hc] at es
        simp only [Prod.mk.injEq] at heq
        ext <;>omega
      · intro q _
        have :=ak q.2;positivity
      · intro p _ b3
        have hc:p.1≤p.2∧p.2<p.1+4:=by by_contra hc;simp [hc] at b3
        rw [if_pos hc]
  set L:=𝒞 (2* ((N:ℝ)+4))+1
  have jw:1≤L:=by
    dsimp [L]
    linarith [𝓈 (show (1:ℝ)≤2* ((N:ℝ)+4) by linarith)]
  have hz:𝒞 (N:ℝ)+1≤L:=by
    dsimp [L]
    have hF: (0:ℝ)< (N:ℝ):=𝒹.mpr (by omega)
    linarith [𝒻 hF (show (N:ℝ)≤2* ((N:ℝ)+4) by linarith)]
  have hu:𝒞 (2* (N:ℝ))+1≤L:=by
    dsimp [L]
    have hE: (0:ℝ)<2* (N:ℝ):=by positivity
    linarith [𝒻 hE (show 2* (N:ℝ)≤2* ((N:ℝ)+4) by linarith)]
  have hv:𝒞 ((N:ℝ)+4)+1≤L:=by
    dsimp [L]
    have jl: (0:ℝ)< (N:ℝ)+4:=by positivity
    linarith [𝒻 jl (show (N:ℝ)+4≤2* ((N:ℝ)+4) by linarith)]
  have jD: (∑n∈𝒜 1 N,a0 n/𝒥 (n:ℝ))^2≤4* (N:ℝ)*L^2:=by
    have h1:=(bm h4).trans (mul_le_mul_of_nonneg_left hz (by positivity))
    have h5:0≤∑n∈𝒜 1 N,a0 n/𝒥 (n:ℝ):=
      𝓫 fun _ _=>by positivity
    calc (∑n∈𝒜 1 N,a0 n/𝒥 (n:ℝ))^2
        ≤ (2*𝒥 (N:ℝ)*L)^2:=pow_le_pow_left₀ h5 h1 2
      _=4*𝒥 (N:ℝ)^2*L^2:=by ring
      _=4* (N:ℝ)*L^2:=by rw [𝓮 hK]
  have jE:∑k∈𝒜 1 N,((1:ℝ)/ (k:ℝ))*∑m∈𝒜 1 N,a0 m*a0 (m+k)≤
      16* (N:ℝ)*L^3:=by
    have h5:0≤𝒞 (2* (N:ℝ))+1:=by
      have : (1:ℝ)≤2* (N:ℝ):=by
        have : (1:ℝ)≤ (N:ℝ):=by exact_mod_cast h4
        linarith
      linarith [𝓈 this]
    refine (bo h4).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5 hu 3) (by positivity)
  have jF:∑x∈𝒜 1 (N+4),a0 x≤ ((N:ℝ)+4)*L:=by
    have h:=c8 (show 1≤N+4 by omega)
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have jz:L≤L^3:=by nlinarith
  have jv:L^2≤L^3:=by nlinarith
  have jA: (N:ℝ)≤ (N:ℝ)+4:=by linarith
  nlinarith
private lemma iP:OMA.aH.H2:=by
  unfold OMA.aH.H2
  change (fun T:ℝ=>
      (∫t in (0:ℝ)..T, ‖af t‖ ^2)-2*∫t in (0:ℝ)..T,aR t)
    =o[atTop] fun T:ℝ=>T*𝒞 T^4
  set b1:ℝ:=2*|∫t in (0:ℝ)..(10000:ℝ),(star (a2 t)*a3 t^2).re|
  have hJ:0≤b1:=by positivity
  have hbound:∀ᶠ T:ℝ in atTop,
      ‖(∫t in (0:ℝ)..T, ‖af t‖ ^2)-2*∫t in (0:ℝ)..T,aR t‖ ≤
        b1+40000000*T*𝒞 T^3:=by
    filter_upwards [eventually_ge_atTop (10000:ℝ)] with T hT
    have b3: (0:ℝ)<2*Real.pi:=by positivity
    have h5:6≤2*Real.pi:=by linarith [𝕏]
    have h6:=eY (T₀:=10000) (by norm_num) hT
    rw [𝓆,h6]
    set N:=⌊T/ (2*Real.pi)⌋₊
    have hR: (N:ℝ)≤T/6:=by
      have h1: (N:ℝ)≤T/ (2*Real.pi):=𝕠 (by positivity)
      have h2:T/ (2*Real.pi)≤T/6:=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) h5
      linarith
    have hU: (N:ℝ)+4≤T:=by linarith
    have hQ:2≤𝒞 T:=by
      have ht:𝓭 2≤10000:=by
        have h1:𝓭 1<3:=ă.trans (by norm_num)
        have h2:𝓭 2=𝓭 1*𝓭 1:=by
          rw [←ą];norm_num
        nlinarith [𝔮 1]
      have hle:𝓭 2≤T:=ht.trans hT
      have h:=𝒻 (𝔮 2) hle
      rwa [𝔘] at h
    have e3:𝒞 (2* ((N:ℝ)+4))+1≤2*𝒞 T:=by
      have h1:2* ((N:ℝ)+4)≤T:=by linarith
      have h2:𝒞 (2* ((N:ℝ)+4))≤𝒞 T:=
        𝒻 (by positivity) h1
      linarith
    have c0:𝒞 (2* (N:ℝ))+1≤2*𝒞 T:=by
      have b4:1≤N:=𝓅.mpr (by
        intro h0
        have :=𝔁.mp h0
        have hF:Real.pi<4:=𝓺
        have : (1:ℝ)≤T/ (2*Real.pi):=(one_le_div b3).mpr (by linarith)
        linarith)
      have h1:2* (N:ℝ)≤2* ((N:ℝ)+4):=by linarith
      have h2:𝒞 (2* (N:ℝ))≤𝒞 (2* ((N:ℝ)+4)):=
        𝒻 (by positivity) h1
      linarith
    have hA:=ft (show 2*Real.pi≤T by linarith [𝓺])
    have hl:=fS hT
    have hV: (0:ℝ)≤ (N:ℝ):=𝒱 N
    have es:0≤𝒞 (2* (N:ℝ))+1:=by
      have b4:1≤N:=𝓅.mpr (by
        intro h0
        have :=𝔁.mp h0
        have hF:Real.pi<4:=𝓺
        have : (1:ℝ)≤T/ (2*Real.pi):=(one_le_div b3).mpr (by linarith)
        linarith)
      have : (1:ℝ)≤2* (N:ℝ):=by
        have : (1:ℝ)≤ (N:ℝ):=by exact_mod_cast b4
        linarith
      linarith [𝓈 this]
    have gn:0≤𝒞 (2* ((N:ℝ)+4))+1:=by
      linarith [𝓈 (show (1:ℝ)≤2* ((N:ℝ)+4) by linarith)]
    have hn: (𝒞 (2* (N:ℝ))+1)^3≤8*𝒞 T^3:=by
      have :=pow_le_pow_left₀ es c0 3
      linarith [show (2*𝒞 T)^3=8*𝒞 T^3 by ring]
    have hr: (𝒞 (2* ((N:ℝ)+4))+1)^3≤8*𝒞 T^3:=by
      have :=pow_le_pow_left₀ gn e3 3
      linarith [show (2*𝒞 T)^3=8*𝒞 T^3 by ring]
    have ih: |2* (∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          if m≠n then
            ∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
              (a1 m t*star (a1 n t)).re
          else 0)+
        2* (∫t in (0:ℝ)..(10000:ℝ),(star (a2 t)*a3 t^2).re)+
        2* (∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          ∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
            (star (a2 t)* (a1 m t*a1 n t)).re)| ≤
        2*|∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          if m≠n then
            ∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
              (a1 m t*star (a1 n t)).re
          else 0| +b1+
        2*|∑m∈𝒜 1 N,∑n∈𝒜 1 N,
          ∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
            (star (a2 t)* (a1 m t*a1 n t)).re| :=by
      set A:ℝ:=∑m∈𝒜 1 N,∑n∈𝒜 1 N,
        if m≠n then
          ∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
            (a1 m t*star (a1 n t)).re
        else 0
      set B:ℝ:=∫t in (0:ℝ)..(10000:ℝ),(star (a2 t)*a3 t^2).re
      set C:ℝ:=∑m∈𝒜 1 N,∑n∈𝒜 1 N,
        ∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
          (star (a2 t)* (a1 m t*a1 n t)).re
      have h1: |(2*A+2*B)+2*C| ≤ |2*A+2*B| + |2*C| :=abs_add_le _ _
      have h2: |2*A+2*B| ≤ |2*A| + |2*B| :=abs_add_le _ _
      simp only [abs_mul,abs_of_pos (two_pos: (0:ℝ)<2)] at h1 h2
      have hH:b1=2* |B| :=rfl
      linarith
    have hK: (N:ℝ)≤T:=by linarith
    have hN:0≤𝒞 T^3:=by positivity
    have hh:200* (N:ℝ)* (𝒞 (2* (N:ℝ))+1)^3≤1600*T*𝒞 T^3:=by
      have h1:200* (N:ℝ)* (𝒞 (2* (N:ℝ))+1)^3≤200*T* (8*𝒞 T^3):=
        mul_le_mul (by linarith) hn (by positivity) (by positivity)
      linarith
    have h3:200000* ((N:ℝ)+4)* (𝒞 (2* ((N:ℝ)+4))+1)^3≤
        1600000*T*𝒞 T^3:=by
      have h1:200000* ((N:ℝ)+4)* (𝒞 (2* ((N:ℝ)+4))+1)^3≤
          200000*T* (8*𝒞 T^3):=
        mul_le_mul (by linarith) hr (by positivity) (by positivity)
      linarith
    have hZ:|∑m∈𝒜 1 N,∑n∈𝒜 1 N,
        if m≠n then
          ∫t in (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ)))..T,
            (a1 m t*star (a1 n t)).re
        else 0| ≤1600*T*𝒞 T^3:=hA.trans hh
    have hS:|∑m∈𝒜 1 N,∑n∈𝒜 1 N,
        ∫t in (max (10000:ℝ) (max (2*Real.pi* (m:ℝ)) (2*Real.pi* (n:ℝ))))..T,
          (star (a2 t)* (a1 m t*a1 n t)).re| ≤1600000*T*𝒞 T^3:=
      hl.trans h3
    have hM:0≤T*𝒞 T^3:=by positivity
    linarith
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h1:Tendsto (fun T:ℝ=>b1/ (T*𝒞 T^4)) atTop (𝓝 0):=by
    refine tendsto_const_nhds.div_atTop ?_
    have hu:Tendsto (fun T:ℝ=>𝒞 T^4) atTop atTop:=
      (tendsto_pow_atTop (by norm_num :4≠0)).comp 𝔰
    exact Filter.Tendsto.atTop_mul_atTop₀ tendsto_id hu
  have h2:Tendsto (fun T:ℝ=> (40000000:ℝ)/𝒞 T) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop 𝔰
  have hv:∀ᶠ T:ℝ in atTop,b1/ (T*𝒞 T^4)<c/2:=
    h1.eventually (Iio_mem_nhds (by positivity))
  have hz:∀ᶠ T:ℝ in atTop,(40000000:ℝ)/𝒞 T<c/2:=
    h2.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hbound,hv,hz,eventually_gt_atTop (2:ℝ)] with T hT hB hC hX
  have hY:0<T:=by linarith
  have h4:0<𝒞 T:=𝖟 (by linarith)
  have b2:0<T*𝒞 T^4:=by positivity
  rw [𝓆 (T*𝒞 T^4),abs_of_pos b2]
  have jl:b1< (c/2)* (T*𝒞 T^4):=(div_lt_iff₀ b2).mp hB
  have jm:40000000*T*𝒞 T^3< (c/2)* (T*𝒞 T^4):=by
    have hE:=(div_lt_iff₀ h4).mp hC
    have hmul:=mul_lt_mul_of_pos_right hE (show 0<T*𝒞 T^3 by positivity)
    linarith [show (c/2)*𝒞 T* (T*𝒞 T^3)=(c/2)* (T*𝒞 T^4) by ring,
      show (40000000:ℝ)* (T*𝒞 T^3)=40000000*T*𝒞 T^3 by ring]
  linarith
end cN
theorem jc:OMA.aH.H2:=by
  exact cN.iP
end
section
namespace cO
open Filter Finset Real ArithmeticFunction MeasureTheory
open scoped BigOperators Topology Moebius zeta
private def d2:ArithmeticFunction ℕ:=sigma 0
private def d3:ArithmeticFunction ℕ:=zeta*d2
private def d4:ArithmeticFunction ℕ:=zeta*d3
private lemma cG:d2=zeta*zeta:=by
  ext n
  by_cases hn:n=0
  · simp [d2,hn]
  · rw [d2,sigma_apply,zeta_mul_apply]
    refine sum_congr rfl fun d hd=> ?_
    have b1:d≠0:=(Nat.pos_of_mem_divisors hd).ne'
    simp [zeta_apply,b1]
private lemma d5:d4=d2*d2:=by
  rw [d4,d3,←mul_assoc,←cG]
private lemma c4 {p:ℕ} (hp:p.Prime) (a:ℕ):d2 (p^a)=a+1:=by
  simp [d2,sigma_apply,Nat.divisors_prime_pow hp]
private lemma c5 {p:ℕ} (hp:p.Prime) (a:ℕ):
    6*d4 (p^a)=(a+1)* (a+2)* (a+3):=by
  rw [d5,mul_apply,
    Nat.sum_divisorsAntidiagonal (n:=p^a) (f:=fun x y=>d2 x*d2 y)]
  rw [Nat.sum_divisors_prime_pow hp]
  have b1:∀j∈range (a+1),
      d2 (p^j)*d2 (p^a/p^j)=(j+1)* (a-j+1):=by
    intro j hj
    have c0:j≤a:=Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [Nat.pow_div c0 hp.pos,c4 hp j,c4 hp (a-j)]
  rw [sum_congr rfl b1]
  clear hp b1 p
  induction a with
  | zero=>simp
  | succ a ih=>
    rw [sum_range_succ]
    have b3:∑x∈range (a+1),(x+1)* (a+1-x+1)=
        (∑x∈range (a+1),(x+1)* (a-x+1))+
          ∑x∈range (a+1),(x+1):=by
      rw [←sum_add_distrib]
      refine sum_congr rfl fun x hx=> ?_
      have es:x≤a:=Nat.lt_succ_iff.mp (mem_range.mp hx)
      have b4:a+1-x=a-x+1:=by omega
      rw [b4];ring
    have b2:∀m:ℕ,2*∑x∈range (m+1),(x+1)=(m+1)* (m+2):=by
      intro m
      induction m with
      | zero=>simp
      | succ k ihk=>
        rw [sum_range_succ,mul_add,ihk];ring
    have e3:=b2 a
    rw [b3]
    have hlast:a+1- (a+1)+1=1:=by omega
    rw [hlast]
    nlinarith
private def aQ:ArithmeticFunction ℤ where
  toFun n:=((d2 n:ℕ):ℤ)^2
  map_zero':=by simp [d2]
private def aN:ArithmeticFunction ℤ where
  toFun n:=(d4 n:ℤ)
  map_zero':=by simp [d4]
private def aD:ArithmeticFunction ℤ where
  toFun n:=if (Nat.sqrt n)^2=n then (μ (Nat.sqrt n):ℤ) else 0
  map_zero':=by simp
private lemma eD:aQ.IsMultiplicative:=by
  constructor
  · simp [aQ,d2]
  · intro m n b1
    simp only [aQ,coe_mk]
    have hm:=isMultiplicative_sigma (k:=0) |>.map_mul_of_coprime b1
    change (((d2 (m*n):ℕ):ℤ))^2=_
    rw [show d2 (m*n)=d2 m*d2 n from hm]
    push_cast;ring
private lemma eL:aN.IsMultiplicative:=by
  have b1:d4.IsMultiplicative:=by
    rw [d5]
    exact (isMultiplicative_sigma (k:=0)).mul
      (isMultiplicative_sigma (k:=0))
  constructor
  · simp [aN,b1.map_one]
  · intro m n b2
    simp only [aN,coe_mk]
    rw [b1.map_mul_of_coprime b2,Nat.cast_mul]
private lemma bI {a b:ℕ} (hab:Nat.Coprime a b):
    (Nat.sqrt (a*b))^2=a*b↔ (Nat.sqrt a)^2=a∧ (Nat.sqrt b)^2=b:=by
  constructor
  · intro b1
    set k:=Nat.sqrt (a*b)
    set g₁:=Nat.gcd a k
    set g₂:=Nat.gcd b k
    have b4:g₁∣a:=Nat.gcd_dvd_left a k
    have c0:g₂∣b:=Nat.gcd_dvd_left b k
    have hn:Nat.Coprime g₁ g₂:=hab.coprime_dvd_left b4 |>.coprime_dvd_right c0
    have b2:g₁*g₂=k:=by
      have h1:k.gcd (a*b)=k.gcd a*k.gcd b:=hab.gcd_mul k
      rw [Nat.gcd_comm k (a*b),Nat.gcd_comm k a,Nat.gcd_comm k b] at h1
      have h2:Nat.gcd (k*k) k=k:=by simp
      rw [←b1,sq] at h1
      rw [h2] at h1
      exact h1.symm
    have es:g₁^2∣a:=by
      have b3:g₁^2∣a*b:=by
        rw [←b1,←b2,mul_pow];exact dvd_mul_right _ _
      exact (hab.coprime_dvd_left b4 |>.pow_left 2).dvd_of_dvd_mul_right b3
    have gn:g₂^2∣b:=by
      have b3:g₂^2∣a*b:=by
        rw [←b1,←b2,mul_pow];exact dvd_mul_left _ _
      exact (hab.symm.coprime_dvd_left c0 |>.pow_left 2).dvd_of_dvd_mul_left b3
    obtain ⟨u,hu⟩:=es
    obtain ⟨v,hv⟩:=gn
    have hh:g₁^2*g₂^2* (u*v)=g₁^2*g₂^2*1:=by
      calc g₁^2*g₂^2* (u*v)=(g₁^2*u)* (g₂^2*v):=by ring
        _=a*b:=by rw [←hu,←hv]
        _=k^2:=b1.symm
        _=(g₁*g₂)^2:=by rw [b2]
        _=g₁^2*g₂^2*1:=by ring
    by_cases h0:a*b=0
    · rcases mul_eq_zero.mp h0 with rfl | rfl
      · have h4:b=1:=by simpa [Nat.Coprime] using hab
        subst h4;simp
      · have h3:a=1:=by simpa [Nat.Coprime] using hab
        subst h3;simp
    · have h5:g₁^2*g₂^2≠0:=by
        intro hz
        apply h0
        rw [←b1,←b2,mul_pow,hz]
      have e3:u*v=1:=Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h5) hh
      have h6:u=1:=(mul_eq_one.mp e3).1
      have hl:v=1:=(mul_eq_one.mp e3).2
      rw [h6,mul_one] at hu
      rw [hl,mul_one] at hv
      rw [hu,hv,Nat.sqrt_eq',Nat.sqrt_eq']
      exact ⟨rfl,rfl⟩
  · rintro ⟨ha,hb⟩
    have hmul: (Nat.sqrt a*Nat.sqrt b)^2=a*b:=by
      rw [mul_pow,ha,hb]
    rw [←hmul,Nat.sqrt_eq']
private lemma eT:aD.IsMultiplicative:=by
  constructor
  · simp [aD]
  · intro m n b2
    simp only [aD,coe_mk]
    by_cases hm: (Nat.sqrt m)^2=m
    · by_cases hn: (Nat.sqrt n)^2=n
      · have b1: (Nat.sqrt (m*n))^2=m*n:=(bI b2).mpr ⟨hm,hn⟩
        have b4:Nat.sqrt (m*n)=Nat.sqrt m*Nat.sqrt n:=by
          have : (Nat.sqrt m*Nat.sqrt n)^2=m*n:=by rw [mul_pow,hm,hn]
          rw [←this,Nat.sqrt_eq']
        have b3:Nat.Coprime (Nat.sqrt m) (Nat.sqrt n):=by
          have c0:Nat.sqrt m∣m:=⟨Nat.sqrt m,by rw [←sq];exact hm.symm⟩
          have e3:Nat.sqrt n∣n:=⟨Nat.sqrt n,by rw [←sq];exact hn.symm⟩
          exact (b2.coprime_dvd_left c0).coprime_dvd_right e3
        rw [if_pos b1,if_pos hm,if_pos hn,b4,
          isMultiplicative_moebius.map_mul_of_coprime b3]
      · have b1:¬ (Nat.sqrt (m*n))^2=m*n:=fun h=>
          hn ((bI b2).mp h).2
        simp [b1,hm,hn]
    · have b1:¬ (Nat.sqrt (m*n))^2=m*n:=fun h=>
        hm ((bI b2).mp h).1
      simp [b1,hm]
private lemma gq {p:ℕ} (hp:p.Prime) (j:ℕ):
    aD (p^j)=if j=0 then 1 else if j=2 then -1 else 0:=by
  simp only [aD,coe_mk]
  by_cases b3:j=0
  · subst b3;simp
  · by_cases b4:j=2
    · subst b4
      rw [Nat.sqrt_eq']
      simp [moebius_apply_prime hp]
    · simp only [b3,b4,↓reduceIte]
      split_ifs with b1
      · have e3:p∣Nat.sqrt (p^j):=by
          have h1:p∣ (Nat.sqrt (p^j))^2:=by
            rw [b1];exact dvd_pow_self p b3
          exact hp.dvd_of_dvd_pow h1
        by_cases h6:j=1
        · subst h6
          have b2: (Nat.sqrt p)^2=p:=by simpa using b1
          have gn:p∣Nat.sqrt p:=by simpa using e3
          have h5:p≤Nat.sqrt p:=Nat.le_of_dvd (Nat.pos_of_ne_zero (by
            intro h0;rw [h0] at b2;simp at b2;exact hp.ne_zero b2.symm)) gn
          have hle:p^2≤p:=by
            calc p^2≤ (Nat.sqrt p)^2:=Nat.pow_le_pow_left h5 2
              _=p:=b2
          have :=hp.two_le
          nlinarith
        · have hh:3≤j:=by omega
          have h3:Even j:=by
            have h4: (Nat.sqrt (p^j))^2=p^j:=b1
            have hv:=congrArg (padicValNat p) h4
            have :Fact p.Prime:=⟨hp⟩
            have c0:Nat.sqrt (p^j)≠0:=by
              intro h0;rw [h0,zero_pow (by norm_num)] at b1
              exact pow_ne_zero j hp.ne_zero b1.symm
            rw [sq,padicValNat.mul c0 c0,padicValNat.prime_pow] at hv
            exact ⟨padicValNat p (Nat.sqrt (p^j)),by omega⟩
          obtain ⟨m,rfl⟩:=h3
          have hl:2≤ m:=by omega
          have es:Nat.sqrt (p^ (m+m))=p^m:=by
            have : (p^m)^2=p^ (m+m):=by rw [←pow_mul,mul_two]
            rw [←this,Nat.sqrt_eq']
          rw [es,moebius_apply_prime_pow hp (by omega)]
          simp [show m≠1 by omega]
      · rfl
private lemma ey:aQ=aD*aN:=by
  ext n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero=>simp
  | one=>
    rw [mul_apply]
    simp [aQ,aD,aN,d2,d4,d3]
  | prime_pow p a hp ha=>
    rw [mul_apply,
      Nat.sum_divisorsAntidiagonal (n:=p^a) (f:=fun x y=>aD x*aN y),
      Nat.sum_divisors_prime_pow hp]
    have b4:∀j∈range (a+1),
        aD (p^j)*aN (p^a/p^j)=
          (if j=0 then (1:ℤ) else if j=2 then -1 else 0)* (d4 (p^ (a-j)):ℤ):=by
      intro j hj
      have h5:j≤a:=Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [gq hp j,Nat.pow_div h5 hp.pos]
      rfl
    rw [sum_congr rfl b4]
    have e3:aQ (p^a)=((a+1:ℕ):ℤ)^2:=by
      simp [aQ,c4 hp a]
    rw [e3]
    by_cases gn:a=1
    · subst gn
      rw [sum_range_succ,sum_range_succ,sum_range_zero]
      have h3:d4 p=4:=by
        have :=c5 hp 1
        simp only [pow_one] at this
        omega
      simp only [zero_add,Nat.sub_zero,pow_one,↓reduceIte,one_mul,Nat.one_ne_zero,
        OfNat.one_ne_ofNat,zero_mul,add_zero]
      rw [h3]
      norm_num
    · have h0:2≤a:=by omega
      have hsum:∑j∈range (a+1),
          (if j=0 then (1:ℤ) else if j=2 then -1 else 0)* (d4 (p^ (a-j)):ℤ)=
          (d4 (p^a):ℤ)- (d4 (p^ (a-2)):ℤ):=by
        have es: ({0,2}:Finset ℕ)⊆range (a+1):=by
          intro x hx
          simp only [mem_insert,mem_singleton] at hx
          rw [mem_range]
          omega
        rw [←sum_subset es]
        · rw [sum_pair (by decide : (0:ℕ)≠2)]
          simp [sub_eq_add_neg]
        · intro x _ b1
          simp only [mem_insert,mem_singleton,not_or] at b1
          simp [b1.1,b1.2]
      rw [hsum]
      have h4:=c5 hp a
      have c0:=c5 hp (a-2)
      have b3: (6:ℤ)* (d4 (p^a):ℤ)=((a:ℤ)+1)* ((a:ℤ)+2)* ((a:ℤ)+3):=by
        exact_mod_cast h4
      have b2: (6:ℤ)* (d4 (p^ (a-2)):ℤ)=((a:ℤ)-1)* (a:ℤ)* ((a:ℤ)+1):=by
        have hcast: ((a-2:ℕ):ℤ)=(a:ℤ)-2:=Nat.cast_sub h0
        have hz: (6:ℤ)* (d4 (p^ (a-2)):ℤ)=
            (((a-2:ℕ):ℤ)+1)* (((a-2:ℕ):ℤ)+2)* (((a-2:ℕ):ℤ)+3):=by
          exact_mod_cast c0
        rw [hcast] at hz
        linarith
      have h6: (6:ℤ)* ((d4 (p^a):ℤ)- (d4 (p^ (a-2)):ℤ))=
          (6:ℤ)* ((a+1:ℕ):ℤ)^2:=by
        rw [mul_sub,b3,b2]
        push_cast
        ring
      linarith
  | coprime a b _ha _hb hab iha ihb=>
    rw [eD.map_mul_of_coprime hab,
      (eT.mul eL).map_mul_of_coprime hab,iha,ihb]
private lemma eI (n:ℕ):
    ((sigma 0 n:ℕ):ℝ)^2=
      ∑d∈n.divisors,(if (Nat.sqrt d)^2=d then (μ (Nat.sqrt d):ℝ) else 0)*
        (d4 (n/d):ℝ):=by
  have hz:=congrArg (fun f:ArithmeticFunction ℤ=> (f n:ℝ)) ey
  rw [mul_apply,
    Nat.sum_divisorsAntidiagonal (n:=n) (f:=fun x y=>aD x*aN y)] at hz
  simp only [aQ,aD,aN,coe_mk,d2,Int.cast_pow,Int.cast_natCast,
    Int.cast_sum,Int.cast_mul] at hz
  rw [hz]
  refine sum_congr rfl fun d _=> ?_
  split_ifs <;>simp
private noncomputable def a9 (f:ℕ→ℝ) (Y:ℝ):ℝ:=
  ∑n∈Finset.Icc 1 ⌊Y⌋₊,f n/ (n:ℝ)
private lemma eJ (Y:ℝ):
    a9 (fun _=> (1:ℝ)) Y=(harmonic ⌊Y⌋₊:ℝ):=by
  unfold a9
  generalize ⌊Y⌋₊=N
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [sum_Icc_succ_top (by omega :1≤N+1),ih,harmonic_succ]
    push_cast
    rw [one_div]
private lemma cV {Y:ℝ} (hY:1≤Y):
    |a9 (fun _=> (1:ℝ)) Y-log Y| ≤1:=by
  rw [eJ]
  have b2:log Y≤ (harmonic ⌊Y⌋₊:ℝ):=log_le_harmonic_floor Y (by linarith)
  have b1: (0:ℝ)< (⌊Y⌋₊:ℝ):=by
    have :1≤ ⌊Y⌋₊:=(Nat.le_floor_iff (by linarith)).mpr (by simpa using hY)
    exact_mod_cast (by omega :0< ⌊Y⌋₊)
  have b3: (harmonic ⌊Y⌋₊:ℝ)≤1+log Y:=by
    calc (harmonic ⌊Y⌋₊:ℝ)≤1+log (⌊Y⌋₊:ℝ):=harmonic_le_one_add_log ⌊Y⌋₊
      _≤1+log Y:=by
          gcongr
          exact Nat.floor_le (by linarith)
  rw [abs_le]
  constructor <;>linarith
private lemma fE (f:ArithmeticFunction ℕ) {Y:ℝ} (hY:0≤Y):
    a9 (fun n=> ((zeta*f) n:ℝ)) Y=
      ∑a∈Finset.Icc 1 ⌊Y⌋₊,(1/ (a:ℝ))*a9 (fun b=> (f b:ℝ)) (Y/a):=by
  unfold a9
  have h5:∀n∈Finset.Icc 1 ⌊Y⌋₊,
      ((zeta*f) n:ℝ)/ (n:ℝ)=
        ∑d∈n.divisors,(f d:ℝ)/ (n:ℝ):=by
    intro n _
    rw [zeta_mul_apply,Nat.cast_sum,sum_div]
  rw [sum_congr rfl h5]
  simp_rw [mul_sum]
  let S:=(Finset.Icc 1 ⌊Y⌋₊).sigma (fun n=>n.divisors)
  let T:=(Finset.Icc 1 ⌊Y⌋₊).sigma (fun a=>Finset.Icc 1 ⌊Y/a⌋₊)
  have hL: (∑n∈Finset.Icc 1 ⌊Y⌋₊,∑d∈n.divisors,(f d:ℝ)/ (n:ℝ))=
      ∑p∈S,(f p.2:ℝ)/ (p.1:ℝ):=
    (sum_sigma (Finset.Icc 1 ⌊Y⌋₊) (fun n=>n.divisors) (fun p=> (f p.2:ℝ)/ (p.1:ℝ))).symm
  have hR: (∑a∈Finset.Icc 1 ⌊Y⌋₊,∑b∈Finset.Icc 1 ⌊Y/a⌋₊,(1/ (a:ℝ))* ((f b:ℝ)/ (b:ℝ)))=
      ∑p∈T,(1/ (p.1:ℝ))* ((f p.2:ℝ)/ (p.2:ℝ)):=
    (sum_sigma (Finset.Icc 1 ⌊Y⌋₊) (fun a=>Finset.Icc 1 ⌊Y/a⌋₊)
      (fun p=> (1/ (p.1:ℝ))* ((f p.2:ℝ)/ (p.2:ℝ)))).symm
  rw [hL,hR]
  refine sum_bij (fun p _=> ⟨p.1/p.2,p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n,b⟩ hp
    simp only [S,mem_sigma,mem_Icc,Nat.mem_divisors] at hp
    obtain ⟨⟨ht,h3⟩,b3,hr⟩:=hp
    have c0:0<b:=Nat.pos_of_dvd_of_pos b3 (by omega)
    have b4:0<n/b:=Nat.div_pos (Nat.le_of_dvd (by omega) b3) c0
    have h4: (n/b)*b=n:=Nat.div_mul_cancel b3
    have h0:n/b≤ ⌊Y⌋₊:=le_trans (Nat.div_le_self n b) h3
    have b1: (0:ℝ)< ((n/b:ℕ):ℝ):=by exact_mod_cast b4
    have b2:b≤ ⌊Y/ ((n/b:ℕ):ℝ)⌋₊:=by
      rw [Nat.le_floor_iff (div_nonneg hY b1.le),le_div_iff₀ b1]
      have hmul: (b:ℝ)* ((n/b:ℕ):ℝ)=(n:ℝ):=by
        exact_mod_cast (mul_comm b (n/b)).trans h4
      rw [hmul]
      exact (Nat.le_floor_iff hY).mp h3
    simp only [T,mem_sigma,mem_Icc]
    exact ⟨⟨b4,h0⟩,⟨c0,b2⟩⟩
  · rintro ⟨es,e3⟩ hp₁ ⟨gn,b₂⟩ hp₂ h
    simp only [S,mem_sigma,mem_Icc,Nat.mem_divisors] at hp₁ hp₂
    have hq:es/e3=gn/b₂:=congrArg Sigma.fst h
    have hb:e3=b₂:=by
      have :=congrArg Sigma.snd h
      simpa using this
    subst hb
    have hn:es=gn:=by
      rw [←Nat.div_mul_cancel hp₁.2.1,←Nat.div_mul_cancel hp₂.2.1,hq]
    subst hn;rfl
  · rintro ⟨a,b⟩ hp
    simp only [T,mem_sigma,mem_Icc] at hp
    obtain ⟨⟨hh,h0⟩,⟨hl,b2⟩⟩:=hp
    have b1: (0:ℝ)< (a:ℝ):=by exact_mod_cast (by omega :0<a)
    have h6:a*b≤ ⌊Y⌋₊:=by
      rw [Nat.le_floor_iff hY]
      have h1: (b:ℝ)≤Y/ (a:ℝ):=(Nat.le_floor_iff (div_nonneg hY b1.le)).mp b2
      have h2:=(le_div_iff₀ b1).mp h1
      push_cast;linarith
    refine ⟨⟨a*b,b⟩, ?_, ?_⟩
    · simp only [S,mem_sigma,mem_Icc,Nat.mem_divisors]
      refine ⟨⟨by nlinarith,h6⟩,dvd_mul_left b a,by nlinarith⟩
    · have hdiv:a*b/b=a:=Nat.mul_div_cancel a (by omega)
      simp [hdiv]
  · rintro ⟨n,b⟩ hp
    simp only [S,mem_sigma,mem_Icc,Nat.mem_divisors] at hp
    have hab: ((n/b:ℕ):ℝ)* (b:ℝ)=(n:ℝ):=by
      exact_mod_cast Nat.div_mul_cancel hp.2.1
    rw [←hab]
    ring
private lemma eF (r:ℕ) {Y:ℝ} (hY:1≤Y):
    ∫t in (1:ℝ)..Y,(log Y-log t)^r/t=
      (log Y)^ (r+1)/ ((r+1:ℕ):ℝ):=by
  have b2:∀t∈Set.uIcc (1:ℝ) Y,
      HasDerivAt (fun x:ℝ=>-(log Y-log x)^ (r+1)/ ((r+1:ℕ):ℝ))
        ((log Y-log t)^r/t) t:=by
    intro t ht
    rw [Set.uIcc_of_le hY] at ht
    have b1:t≠0:=by linarith [ht.1]
    have h1:HasDerivAt (fun x:ℝ=>log Y-log x) (-t⁻¹) t:=
      (hasDerivAt_log b1).const_sub (log Y)
    have h2:HasDerivAt (fun x:ℝ=> (log Y-log x)^ (r+1))
        (((r+1:ℕ):ℝ)* (log Y-log t)^r* (-t⁻¹)) t:=by
      have hp:=h1.fun_pow (r+1)
      simpa [Nat.add_sub_cancel] using hp
    have h3:=(h2.neg).div_const ((r+1:ℕ):ℝ)
    have b4:-(((r+1:ℕ):ℝ)* (log Y-log t)^r* (-t⁻¹))/ ((r+1:ℕ):ℝ)=
        (log Y-log t)^r/t:=by
      have hr: ((r+1:ℕ):ℝ)≠0:=by positivity
      field_simp [hr,b1]
    exact b4▸h3
  have b3:ContinuousOn (fun t:ℝ=> (log Y-log t)^r/t) (Set.uIcc 1 Y):=by
    rw [Set.uIcc_of_le hY]
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht=>by linarith [ht.1])
    exact (continuousOn_const.sub (continuousOn_log.mono (fun t ht=>by
      simp only [Set.mem_compl_iff,Set.mem_singleton_iff];linarith [ht.1]))).pow r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt b2 (b3.intervalIntegrable)]
  simp;ring
private lemma en (r:ℕ) {Y:ℝ} (hY:1≤Y):
    |(∑a∈Finset.Icc 1 ⌊Y⌋₊,(log (Y/a))^r/ (a:ℝ))-
      (log Y)^ (r+1)/ ((r+1:ℕ):ℝ)| ≤ (log Y)^r:=by
  let f:ℝ→ℝ:=fun t=> (log Y-log t)^r/t
  have hK:∑a∈Finset.Icc 1 ⌊Y⌋₊,(log (Y/a))^r/ (a:ℝ)=
      ∑a∈Finset.Icc 1 ⌊Y⌋₊,f (a:ℝ):=by
    refine sum_congr rfl fun a ha=> ?_
    have hM: (a:ℝ)≠0:=by
      have :=(mem_Icc.mp ha).1
      exact_mod_cast (by omega :a≠0)
    simp only [f,log_div (by linarith :Y≠0) hM]
  rw [hK,←eF r hY]
  have h5:∀t∈Set.Icc (1:ℝ) Y,0≤f t:=by
    intro t ht
    have hJ:log t≤log Y:=log_le_log (by linarith [ht.1]) ht.2
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr hJ) r) (by linarith [ht.1])
  have e3:AntitoneOn f (Set.Icc 1 Y):=by
    intro x hx y hy hz
    have hl:0<x:=by linarith [hx.1]
    have hH:0<y:=by linarith [hy.1]
    have h1:0≤log Y-log y:=sub_nonneg.mpr (log_le_log hH hy.2)
    have h2:log Y-log y≤log Y-log x:=by
      linarith [log_le_log hl hz]
    have hpow: (log Y-log y)^r≤ (log Y-log x)^r:=
      pow_le_pow_left₀ h1 h2 r
    exact div_le_div₀ (pow_nonneg (le_trans h1 h2) r) hpow hl hz
  have hC:ContinuousOn f (Set.Icc 1 Y):=by
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht=>by linarith [ht.1])
    exact (continuousOn_const.sub (continuousOn_log.mono (fun t ht=>by
      simp only [Set.mem_compl_iff,Set.mem_singleton_iff];linarith [ht.1]))).pow r
  have hf_int:∀u v:ℝ,1≤u→u≤v→v≤Y→IntervalIntegrable f volume u v:=by
    intro u v hu hV hv
    refine (hC.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hV]
    exact fun t ht=> ⟨le_trans hu ht.1,le_trans ht.2 hv⟩
  set N:=⌊Y⌋₊ with jl
  have b1:1≤N:=(Nat.le_floor_iff (by linarith)).mpr (by simpa using hY)
  have b2: (N:ℝ)≤Y:=Nat.floor_le (by linarith)
  have jn:Y< (N:ℝ)+1:=Nat.lt_floor_add_one Y
  have h3:∀k:ℕ,1≤k→k≤N→
      ∫t in (1:ℝ)..(k:ℝ),f t=∑a∈Finset.Icc 1 (k-1),∫t in (a:ℝ)..((a:ℝ)+1),f t:=by
    intro k jq hS
    induction k with
    | zero=>omega
    | succ m ih=>
      by_cases h0:m=0
      · subst h0;simp
      · have b3:1≤ m:=by omega
        have hr:m≤N:=by omega
        have hE:=intervalIntegral.integral_add_adjacent_intervals
          (hf_int 1 m (by exact_mod_cast b3 |>fun _=>le_rfl) (by exact_mod_cast b3)
            (le_trans (by exact_mod_cast hr) b2))
          (hf_int m (m+1) (by exact_mod_cast b3) (by linarith)
            (le_trans (by exact_mod_cast hS) b2))
        have hcast: ((m+1:ℕ):ℝ)=(m:ℝ)+1:=by push_cast;ring
        rw [hcast,←hE,ih b3 hr]
        have gn:m+1-1=(m-1)+1:=by omega
        rw [gn,sum_Icc_succ_top (by omega :1≤ (m-1)+1)]
        have es:m-1+1=m:=by omega
        rw [es]
  have h4:∫t in (1:ℝ)..Y,f t=
      (∫t in (1:ℝ)..(N:ℝ),f t)+∫t in (N:ℝ)..Y,f t:=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_int 1 N le_rfl (by exact_mod_cast b1) b2)
      (hf_int N Y (by exact_mod_cast b1) b2 le_rfl)).symm
  have h6:∀a∈Finset.Icc 1 (N-1),
      f ((a:ℝ)+1)≤∫t in (a:ℝ)..((a:ℝ)+1),f t∧
      ∫t in (a:ℝ)..((a:ℝ)+1),f t≤f (a:ℝ):=by
    intro a ha
    have hN:1≤a:=(mem_Icc.mp ha).1
    have hQ:a+1≤N:=by have :=(mem_Icc.mp ha).2;omega
    have c0: (1:ℝ)≤ (a:ℝ):=by exact_mod_cast hN
    have b4: (a:ℝ)+1≤Y:=le_trans (by exact_mod_cast hQ) b2
    have hh:=hf_int a (a+1) c0 (by linarith) b4
    constructor
    · have hconst:∫_ in (a:ℝ)..((a:ℝ)+1),f ((a:ℝ)+1)=f ((a:ℝ)+1):=by
        simp
      rw [←hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hh ?_
      intro t ht
      exact e3 ⟨le_trans c0 ht.1,le_trans ht.2 b4⟩ ⟨by linarith,b4⟩ ht.2
    · have hconst:∫_ in (a:ℝ)..((a:ℝ)+1),f (a:ℝ)=f (a:ℝ):=by
        simp
      rw [←hconst]
      refine intervalIntegral.integral_mono_on (by linarith) hh intervalIntegrable_const ?_
      intro t ht
      exact e3 ⟨c0,by linarith⟩ ⟨le_trans c0 ht.1,le_trans ht.2 b4⟩ ht.1
  have hX:0≤∫t in (N:ℝ)..Y,f t:=by
    refine intervalIntegral.integral_nonneg b2 fun t ht=> ?_
    exact h5 t ⟨le_trans (by exact_mod_cast b1) ht.1,ht.2⟩
  have hB:∫t in (N:ℝ)..Y,f t≤f (N:ℝ):=by
    have hconst:∫_ in (N:ℝ)..Y,f (N:ℝ)=(Y- (N:ℝ))*f (N:ℝ):=by
      simp [smul_eq_mul]
    have h1:∫t in (N:ℝ)..Y,f t≤∫_ in (N:ℝ)..Y,f (N:ℝ):=by
      refine intervalIntegral.integral_mono_on b2 (hf_int N Y (by exact_mod_cast b1) b2 le_rfl)
        intervalIntegrable_const fun t ht=> ?_
      exact e3 ⟨by exact_mod_cast b1,b2⟩ ⟨le_trans (by exact_mod_cast b1) ht.1,ht.2⟩ ht.1
    rw [hconst] at h1
    have jm:0≤f (N:ℝ):=h5 N ⟨by exact_mod_cast b1,b2⟩
    nlinarith
  have jo:∫t in (1:ℝ)..Y,f t≤∑a∈Finset.Icc 1 N,f (a:ℝ):=by
    rw [h4,h3 N b1 le_rfl]
    have hF:∑a∈Finset.Icc 1 N,f (a:ℝ)=
        (∑a∈Finset.Icc 1 (N-1),f (a:ℝ))+f (N:ℝ):=by
      have hn:N=(N-1)+1:=by omega
      conv_lhs=>rw [hn,sum_Icc_succ_top (by omega :1≤ (N-1)+1)]
      rw [←hn]
    rw [hF]
    exact add_le_add (sum_le_sum fun a ha=> (h6 a ha).2) hB
  have hU:∑a∈Finset.Icc 1 N,f (a:ℝ)≤f 1+∫t in (1:ℝ)..Y,f t:=by
    have hA:∀M:ℕ,1≤M→∑a∈Finset.Icc 1 M,f (a:ℝ)=
        f 1+∑a∈Finset.Icc 1 (M-1),f ((a:ℝ)+1):=by
      intro M
      induction M with
      | zero=>intro h;omega
      | succ m ih=>
        intro _
        by_cases h0:m=0
        · subst h0;simp
        · have b3:1≤ m:=by omega
          rw [sum_Icc_succ_top (by omega :1≤ m+1),ih b3]
          have gn:m+1-1=(m-1)+1:=by omega
          rw [gn,sum_Icc_succ_top (by omega :1≤ (m-1)+1)]
          have es:m-1+1=m:=by omega
          rw [es]
          push_cast;ring
    rw [hA N b1,h4,h3 N b1 le_rfl]
    have hZ:∑a∈Finset.Icc 1 (N-1),f ((a:ℝ)+1)≤
        ∑a∈Finset.Icc 1 (N-1),∫t in (a:ℝ)..((a:ℝ)+1),f t:=
      sum_le_sum fun a ha=> (h6 a ha).1
    linarith
  have hR:f 1=(log Y)^r:=by simp [f]
  rw [hR] at hU
  rw [abs_le]
  constructor <;>linarith
private lemma c6 {f:ArithmeticFunction ℕ} {r:ℕ} {C:ℝ}
    (hr:1≤r) (hC:0≤C)
    (hf:∀Y:ℝ,1≤Y→
      |a9 (fun n=> (f n:ℝ)) Y- (log Y)^r/ (Nat.factorial r:ℝ)| ≤
        C* (log Y+1)^ (r-1)):
    ∀Y:ℝ,1≤Y→
      |a9 (fun n=> ((zeta*f) n:ℝ)) Y-
        (log Y)^ (r+1)/ (Nat.factorial (r+1):ℝ)| ≤
        (C+1)* (log Y+1)^r:=by
  intro Y hY
  rw [fE f (by linarith)]
  have b4:0≤log Y:=log_nonneg hY
  have h0: ((Nat.factorial (r+1):ℕ):ℝ)=((r+1:ℕ):ℝ)* (Nat.factorial r:ℝ):=by
    rw [Nat.factorial_succ];push_cast;ring
  have b2:
      (∑a∈Finset.Icc 1 ⌊Y⌋₊,(1/ (a:ℝ))*a9 (fun b=> (f b:ℝ)) (Y/a))-
        (log Y)^ (r+1)/ (Nat.factorial (r+1):ℝ)=
      (∑a∈Finset.Icc 1 ⌊Y⌋₊,(1/ (a:ℝ))*
          (a9 (fun b=> (f b:ℝ)) (Y/a)- (log (Y/a))^r/ (Nat.factorial r:ℝ)))+
      (1/ (Nat.factorial r:ℝ))*
        ((∑a∈Finset.Icc 1 ⌊Y⌋₊,(log (Y/a))^r/ (a:ℝ))-
          (log Y)^ (r+1)/ ((r+1:ℕ):ℝ)):=by
    rw [h0,mul_sub,mul_sum]
    simp_rw [mul_sub,sum_sub_distrib]
    have c0:∑a∈Finset.Icc 1 ⌊Y⌋₊,(1/ (a:ℝ))* ((log (Y/a))^r/ (Nat.factorial r:ℝ))=
        ∑a∈Finset.Icc 1 ⌊Y⌋₊,(1/ (Nat.factorial r:ℝ))* ((log (Y/a))^r/ (a:ℝ)):=by
      refine sum_congr rfl fun a _=>by ring
    rw [c0]
    have hconst: (1/ (Nat.factorial r:ℝ))* ((log Y)^ (r+1)/ ((r+1:ℕ):ℝ))=
        (log Y)^ (r+1)/ (((r+1:ℕ):ℝ)* (Nat.factorial r:ℝ)):=by ring
    rw [hconst]
    ring
  rw [b2]
  have es:|∑a∈Finset.Icc 1 ⌊Y⌋₊,(1/ (a:ℝ))*
      (a9 (fun b=> (f b:ℝ)) (Y/a)- (log (Y/a))^r/ (Nat.factorial r:ℝ))| ≤
      C* (log Y+1)^r:=by
    calc |∑a∈Finset.Icc 1 ⌊Y⌋₊,(1/ (a:ℝ))*
            (a9 (fun b=> (f b:ℝ)) (Y/a)- (log (Y/a))^r/ (Nat.factorial r:ℝ))|
        ≤∑a∈Finset.Icc 1 ⌊Y⌋₊, |(1/ (a:ℝ))*
            (a9 (fun b=> (f b:ℝ)) (Y/a)- (log (Y/a))^r/ (Nat.factorial r:ℝ))| :=
          abs_sum_le_sum_abs _ _
      _≤∑a∈Finset.Icc 1 ⌊Y⌋₊,(1/ (a:ℝ))* (C* (log Y+1)^ (r-1)):=by
          refine sum_le_sum fun a ha=> ?_
          have h3:1≤a:=(mem_Icc.mp ha).1
          have h4:a≤ ⌊Y⌋₊:=(mem_Icc.mp ha).2
          have e3: (0:ℝ)< (a:ℝ):=by exact_mod_cast (by omega :0<a)
          have b1:1≤Y/ (a:ℝ):=by
            rw [one_le_div e3]
            exact le_trans (by exact_mod_cast h4) (Nat.floor_le (by linarith))
          have h5:log (Y/a)≤log Y:=by
            apply log_le_log (by linarith)
            exact div_le_self (by linarith) (by exact_mod_cast h3)
          rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤1/ (a:ℝ))]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc |a9 (fun b=> (f b:ℝ)) (Y/a)- (log (Y/a))^r/ (Nat.factorial r:ℝ)|
              ≤C* (log (Y/a)+1)^ (r-1):=hf (Y/a) b1
            _≤C* (log Y+1)^ (r-1):=by
                refine mul_le_mul_of_nonneg_left ?_ hC
                exact pow_le_pow_left₀ (by linarith [log_nonneg b1]) (by linarith) _
      _=(C* (log Y+1)^ (r-1))*a9 (fun _=> (1:ℝ)) Y:=by
          rw [←sum_mul,mul_comm];rfl
      _≤ (C* (log Y+1)^ (r-1))* (log Y+1):=by
          have h1:=(abs_le.mp (cV hY)).2
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _=C* (log Y+1)^r:=by
          cases r with
          | zero=>omega
          | succ k=>simp [pow_succ];ring
  have gn: |(1/ (Nat.factorial r:ℝ))*
      ((∑a∈Finset.Icc 1 ⌊Y⌋₊,(log (Y/a))^r/ (a:ℝ))-
        (log Y)^ (r+1)/ ((r+1:ℕ):ℝ))| ≤ (log Y+1)^r:=by
    have b3: (1:ℝ)≤ (Nat.factorial r:ℝ):=by
      exact_mod_cast Nat.factorial_pos r
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤1/ (Nat.factorial r:ℝ))]
    calc (1/ (Nat.factorial r:ℝ))*
            |(∑a∈Finset.Icc 1 ⌊Y⌋₊,(log (Y/a))^r/ (a:ℝ))-
              (log Y)^ (r+1)/ ((r+1:ℕ):ℝ)|
        ≤1* (log Y)^r:=by
          refine mul_le_mul ?_ (en r hY) (abs_nonneg _) zero_le_one
          exact div_le_one_of_le₀ b3 (by positivity)
      _=(log Y)^r:=one_mul _
      _≤ (log Y+1)^r:=pow_le_pow_left₀ b4 (by linarith) r
  calc _≤|∑a∈Finset.Icc 1 ⌊Y⌋₊,(1/ (a:ℝ))*
              (a9 (fun b=> (f b:ℝ)) (Y/a)- (log (Y/a))^r/ (Nat.factorial r:ℝ))| +
            |(1/ (Nat.factorial r:ℝ))*
              ((∑a∈Finset.Icc 1 ⌊Y⌋₊,(log (Y/a))^r/ (a:ℝ))-
                (log Y)^ (r+1)/ ((r+1:ℕ):ℝ))| :=abs_add_le _ _
    _≤C* (log Y+1)^r+ (log Y+1)^r:=add_le_add es gn
    _=(C+1)* (log Y+1)^r:=by ring
private lemma fD {Y:ℝ} (hY:1≤Y):
    |a9 (fun n=> (d4 n:ℝ)) Y- (log Y)^4/24| ≤4* (log Y+1)^3:=by
  have h1:∀y:ℝ,1≤y→
      |a9 (fun n=> ((zeta:ArithmeticFunction ℕ) n:ℝ)) y-
        (log y)^1/ (Nat.factorial 1:ℝ)| ≤1* (log y+1)^ (1-1):=by
    intro y hy
    have heq:a9 (fun n=> ((zeta:ArithmeticFunction ℕ) n:ℝ)) y=
        a9 (fun _=> (1:ℝ)) y:=by
      refine sum_congr rfl fun n hn=> ?_
      have b2:n≠0:=by have :=(mem_Icc.mp hn).1;omega
      simp [zeta_apply,b2]
    rw [heq]
    simpa using cV hy
  have h2:∀y:ℝ,1≤y→
      |a9 (fun n=> (d2 n:ℝ)) y- (log y)^2/ (Nat.factorial 2:ℝ)| ≤
        (1+1)* (log y+1)^ (2-1):=by
    rw [cG]
    exact c6 (r:=1) (by omega) (by norm_num) h1
  have h3:∀y:ℝ,1≤y→
      |a9 (fun n=> (d3 n:ℝ)) y- (log y)^3/ (Nat.factorial 3:ℝ)| ≤
        ((1+1)+1)* (log y+1)^ (3-1):=
    c6 (r:=2) (by omega) (by norm_num) h2
  have h4:=c6 (r:=3) (by omega) (by norm_num) h3 Y hY
  have b1: (Nat.factorial 4:ℝ)=24:=by norm_num [Nat.factorial]
  rw [b1] at h4
  have hC: ((1+1:ℝ)+1)+1=4:=by norm_num
  rw [hC] at h4
  exact h4
private lemma cL:Summable (fun n:ℕ=> (1:ℝ)/ (n:ℝ)^2):=
  hasSum_zeta_two.summable
private lemma eP:
    Tendsto (fun K:ℕ=>∑m∈Finset.Icc 1 K,(1:ℝ)/ (m:ℝ)^2) atTop (𝓝 (Real.pi^2/6)):=by
  have h:=hasSum_zeta_two.tendsto_sum_nat
  have heq:∀K:ℕ,∑m∈Finset.Icc 1 K,(1:ℝ)/ (m:ℝ)^2=
      ∑m∈range (K+1),(1:ℝ)/ (m:ℝ)^2:=by
    intro K
    rw [sum_range_eq_add_Ico _ (by omega :0<K+1)]
    have b1:Finset.Icc 1 K=Ico 1 (K+1):=by
      ext x;simp only [mem_Icc,mem_Ico];omega
    rw [b1]
    simp
  simp_rw [heq]
  exact h.comp (tendsto_add_atTop_nat 1)
private lemma ep:
    Tendsto (fun K:ℕ=>∑k∈Finset.Icc 1 K,(μ k:ℝ)/ (k:ℝ)^2) atTop (𝓝 (6/Real.pi^2)):=by
  let M:ℕ→ℝ:=fun K=>∑k∈Finset.Icc 1 K,(μ k:ℝ)/ (k:ℝ)^2
  let Z:ℕ→ℝ:=fun K=>∑m∈Finset.Icc 1 K,(1:ℝ)/ (m:ℝ)^2
  have b4:Tendsto Z atTop (𝓝 (Real.pi^2/6)):=eP
  have hR:Real.pi^2/6≠0:=by positivity
  have h5:Tendsto (fun K:ℕ=>M K*Z K) atTop (𝓝 1):=by
    have h3:∀K:ℕ,1≤K→
        |M K*Z K-1| ≤
          2* (Real.pi^2/6)*
            ∑k∈Finset.Icc (Nat.sqrt K+1) K,(1:ℝ)/ (k:ℝ)^2:=by
      intro K hK
      have ht:M K*Z K=
          ∑p∈Finset.Icc 1 K×ˢ Finset.Icc 1 K,(μ p.1:ℝ)/ ((p.1:ℝ)^2* (p.2:ℝ)^2):=by
        dsimp only [M,Z]
        rw [sum_mul]
        simp_rw [mul_sum]
        rw [←sum_product']
        refine sum_congr rfl fun p _=>by ring
      rw [ht]
      let P:=Finset.Icc 1 K×ˢ Finset.Icc 1 K
      let b2:=P.filter (fun p=>p.1*p.2≤K)
      let b1:=P.filter (fun p=>¬p.1*p.2≤K)
      rw [←sum_filter_add_sum_filter_not P (fun p=>p.1*p.2≤K)]
      have hv:∑p∈b2,(μ p.1:ℝ)/ ((p.1:ℝ)^2* (p.2:ℝ)^2)=1:=by
        have hJ:∑p∈b2,(μ p.1:ℝ)/ ((p.1:ℝ)^2* (p.2:ℝ)^2)=
            ∑n∈Finset.Icc 1 K,(1/ (n:ℝ)^2)*∑d∈n.divisors,(μ d:ℝ):=by
          simp_rw [mul_sum]
          have hS: (∑n∈Finset.Icc 1 K,∑d∈n.divisors,(1/ (n:ℝ)^2)* (μ d:ℝ))=
              ∑p∈ (Finset.Icc 1 K).sigma (fun n=>n.divisors),(1/ (p.1:ℝ)^2)* (μ p.2:ℝ):=
            (sum_sigma (Finset.Icc 1 K) (fun n=>n.divisors)
              (fun p=> (1/ (p.1:ℝ)^2)* (μ p.2:ℝ))).symm
          rw [hS]
          refine sum_bij (fun p _=> ⟨p.1*p.2,p.1⟩) ?_ ?_ ?_ ?_
          · rintro ⟨a,b⟩ hp
            simp only [b2,P,mem_filter,mem_product,mem_Icc] at hp
            simp only [mem_sigma,mem_Icc,Nat.mem_divisors]
            refine ⟨⟨by nlinarith,hp.2⟩,dvd_mul_right a b,by nlinarith⟩
          · rintro ⟨a₁,es⟩ hp₁ ⟨a₂,b₂⟩ hp₂ h
            simp only [b2,P,mem_filter,mem_product,mem_Icc] at hp₁ hp₂
            have hmul:a₁*es=a₂*b₂:=congrArg Sigma.fst h
            have ha:a₁=a₂:=by simpa using congrArg Sigma.snd h
            subst ha
            have hb:es=b₂:=Nat.eq_of_mul_eq_mul_left (by omega :0<a₁) hmul
            subst hb;rfl
          · rintro ⟨n,d⟩ hp
            simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at hp
            obtain ⟨⟨gn,c0⟩,b3,jl⟩:=hp
            have e3:0<d:=Nat.pos_of_dvd_of_pos b3 (by omega)
            have hB:0<n/d:=Nat.div_pos (Nat.le_of_dvd (by omega) b3) e3
            refine ⟨(d,n/d), ?_, ?_⟩
            · simp only [b2,P,mem_filter,mem_product,mem_Icc]
              exact ⟨⟨⟨e3,le_trans (Nat.le_of_dvd (by omega) b3) c0⟩,
                ⟨hB,le_trans (Nat.div_le_self n d) c0⟩⟩,by rw [Nat.mul_div_cancel' b3];exact c0⟩
            · simp [Nat.mul_div_cancel' b3]
          · rintro ⟨a,b⟩ _
            push_cast;ring
        rw [hJ,sum_eq_single 1]
        · simp
        · intro n hn gn
          have hQ: (∑d∈n.divisors,(μ d:ℝ))=0:=by
            have hz:=congrArg (fun f:ArithmeticFunction ℤ=> (f n:ℝ))
              moebius_mul_coe_zeta
            rw [coe_mul_zeta_apply,one_apply,if_neg gn] at hz
            simpa using hz
          rw [hQ,mul_zero]
        · intro h;exact absurd (mem_Icc.mpr ⟨le_rfl,hK⟩) h
      rw [hv,add_sub_cancel_left]
      have hA:∀k:ℕ, |(μ k:ℝ)| ≤1:=by
        intro k
        have h1: |μ k| ≤1:=by
          by_cases h0:Squarefree k
          · rw [moebius_apply_of_squarefree h0];simp
          · rw [moebius_eq_zero_of_not_squarefree h0];simp
        exact_mod_cast h1
      have hl:b1⊆ (Finset.Icc (Nat.sqrt K+1) K×ˢ Finset.Icc 1 K)∪
          (Finset.Icc 1 K×ˢ Finset.Icc (Nat.sqrt K+1) K):=by
        intro p hp
        simp only [b1,P,mem_filter,mem_product,mem_Icc,not_le] at hp
        simp only [mem_union,mem_product,mem_Icc]
        by_cases h1:Nat.sqrt K+1≤p.1
        · exact Or.inl ⟨⟨h1,hp.1.1.2⟩,hp.1.2⟩
        · refine Or.inr ⟨hp.1.1,⟨?_,hp.1.2.2⟩⟩
          by_contra h2
          have hM:p.1≤Nat.sqrt K:=by omega
          have hN:p.2≤Nat.sqrt K:=by omega
          have hmul:p.1*p.2≤Nat.sqrt K*Nat.sqrt K:=Nat.mul_le_mul hM hN
          have jn:Nat.sqrt K*Nat.sqrt K≤K:=Nat.sqrt_le K
          omega
      have ih:Z K≤Real.pi^2/6:=by
        rw [←hasSum_zeta_two.tsum_eq]
        exact Summable.sum_le_tsum (Finset.Icc 1 K) (fun _ _=>by positivity) cL
      calc |∑p∈b1,(μ p.1:ℝ)/ ((p.1:ℝ)^2* (p.2:ℝ)^2)|
          ≤∑p∈b1, |(μ p.1:ℝ)/ ((p.1:ℝ)^2* (p.2:ℝ)^2)| :=
            abs_sum_le_sum_abs _ _
        _≤∑p∈b1,(1:ℝ)/ ((p.1:ℝ)^2* (p.2:ℝ)^2):=by
            refine sum_le_sum fun p _=> ?_
            rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤ (p.1:ℝ)^2* (p.2:ℝ)^2)]
            exact div_le_div_of_nonneg_right (hA p.1) (by positivity)
        _≤∑p∈ (Finset.Icc (Nat.sqrt K+1) K×ˢ Finset.Icc 1 K)∪
              (Finset.Icc 1 K×ˢ Finset.Icc (Nat.sqrt K+1) K),
              (1:ℝ)/ ((p.1:ℝ)^2* (p.2:ℝ)^2):=
            sum_le_sum_of_subset_of_nonneg hl (fun _ _ _=>by positivity)
        _≤ (∑p∈Finset.Icc (Nat.sqrt K+1) K×ˢ Finset.Icc 1 K,
              (1:ℝ)/ ((p.1:ℝ)^2* (p.2:ℝ)^2))+
            (∑p∈Finset.Icc 1 K×ˢ Finset.Icc (Nat.sqrt K+1) K,
              (1:ℝ)/ ((p.1:ℝ)^2* (p.2:ℝ)^2)):=by
            have hu:=sum_union_inter
              (s₁:=Finset.Icc (Nat.sqrt K+1) K×ˢ Finset.Icc 1 K)
              (s₂:=Finset.Icc 1 K×ˢ Finset.Icc (Nat.sqrt K+1) K)
              (f:=fun p:ℕ×ℕ=> (1:ℝ)/ ((p.1:ℝ)^2* (p.2:ℝ)^2))
            have hY:0≤∑p∈ (Finset.Icc (Nat.sqrt K+1) K×ˢ Finset.Icc 1 K)∩
                (Finset.Icc 1 K×ˢ Finset.Icc (Nat.sqrt K+1) K),
                (1:ℝ)/ ((p.1:ℝ)^2* (p.2:ℝ)^2):=
              sum_nonneg fun _ _=>by positivity
            linarith
        _=2*Z K*∑k∈Finset.Icc (Nat.sqrt K+1) K,(1:ℝ)/ (k:ℝ)^2:=by
            have h1:∑p∈Finset.Icc (Nat.sqrt K+1) K×ˢ Finset.Icc 1 K,
                (1:ℝ)/ ((p.1:ℝ)^2* (p.2:ℝ)^2)=
                (∑k∈Finset.Icc (Nat.sqrt K+1) K,(1:ℝ)/ (k:ℝ)^2)*Z K:=by
              rw [sum_product,sum_mul]
              refine sum_congr rfl fun k _=> ?_
              rw [mul_sum]
              refine sum_congr rfl fun m _=>by ring
            have h2:∑p∈Finset.Icc 1 K×ˢ Finset.Icc (Nat.sqrt K+1) K,
                (1:ℝ)/ ((p.1:ℝ)^2* (p.2:ℝ)^2)=
                Z K* (∑k∈Finset.Icc (Nat.sqrt K+1) K,(1:ℝ)/ (k:ℝ)^2):=by
              rw [sum_product,sum_mul]
              refine sum_congr rfl fun m _=> ?_
              rw [mul_sum]
              refine sum_congr rfl fun k _=>by ring
            rw [h1,h2];ring
        _≤2* (Real.pi^2/6)*∑k∈Finset.Icc (Nat.sqrt K+1) K,(1:ℝ)/ (k:ℝ)^2:=by
            have jm:0≤∑k∈Finset.Icc (Nat.sqrt K+1) K,(1:ℝ)/ (k:ℝ)^2:=
              sum_nonneg fun _ _=>by positivity
            nlinarith
    have hh:Tendsto (fun K:ℕ=>
        ∑k∈Finset.Icc (Nat.sqrt K+1) K,(1:ℝ)/ (k:ℝ)^2) atTop (𝓝 0):=by
      have hH:∀K:ℕ,
          ∑k∈Finset.Icc (Nat.sqrt K+1) K,(1:ℝ)/ (k:ℝ)^2=Z K-Z (Nat.sqrt K):=by
        intro K
        have hle:Nat.sqrt K≤K:=Nat.sqrt_le_self K
        have hZ:Z K=Z (Nat.sqrt K)+∑k∈Finset.Icc (Nat.sqrt K+1) K,(1:ℝ)/ (k:ℝ)^2:=by
          dsimp only [Z]
          rw [←sum_union]
          · congr 1
            ext k
            simp only [mem_Icc,mem_union]
            omega
          · rw [disjoint_left]
            intro k hV hX
            simp only [mem_Icc] at hV hX
            omega
        linarith
      simp_rw [hH]
      have h6:Tendsto Nat.sqrt atTop atTop:=by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨b^2,fun n hn=> ?_⟩
        rw [Nat.le_sqrt,←sq]
        exact hn
      have hU:=b4.sub (b4.comp h6)
      simpa using hU
    have h4:Tendsto (fun K:ℕ=>
        2* (Real.pi^2/6)*∑k∈Finset.Icc (Nat.sqrt K+1) K,(1:ℝ)/ (k:ℝ)^2)
        atTop (𝓝 0):=by
      simpa using hh.const_mul (2* (Real.pi^2/6))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁,hE⟩:=Metric.tendsto_atTop.mp h4 ε hε
    refine ⟨max N₁ 1,fun K hK=> ?_⟩
    rw [dist_eq]
    have h1:=h3 K (le_trans (le_max_right _ _) hK)
    have h2:=hE K (le_trans (le_max_left _ _) hK)
    rw [dist_eq,sub_zero,abs_of_nonneg (by
      refine mul_nonneg (by positivity) (sum_nonneg fun _ _=>by positivity))] at h2
    exact lt_of_le_of_lt h1 h2
  have hdiv:=h5.div b4 hR
  have hr: (1:ℝ)/ (Real.pi^2/6)=6/Real.pi^2:=by field_simp [pi_ne_zero]
  rw [hr] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hF:0<Z K:=by
    have hC: (1:ℕ)∈Finset.Icc 1 K:=mem_Icc.mpr ⟨le_rfl,hK⟩
    have hle: (1:ℝ)/ ((1:ℕ):ℝ)^2≤Z K:=
      single_le_sum (f:=fun m:ℕ=> (1:ℝ)/ (m:ℝ)^2)
        (fun _ _=>by positivity) hC
    norm_num at hle
    linarith
  exact mul_div_cancel_right₀ (M K) hF.ne'
private lemma dW {X:ℝ} (hX:0≤X):
    (∑n∈Finset.Icc 1 ⌊X⌋₊,((sigma 0 n:ℕ):ℝ)^2/ (n:ℝ))=
      ∑k∈Finset.Icc 1 (Nat.sqrt ⌊X⌋₊),
        ((μ k:ℝ)/ (k:ℝ)^2)*a9 (fun m=> (d4 m:ℝ)) (X/ (k:ℝ)^2):=by
  have ht:∀n∈Finset.Icc 1 ⌊X⌋₊,
      ((sigma 0 n:ℕ):ℝ)^2/ (n:ℝ)=
        ∑d∈n.divisors,
          (if (Nat.sqrt d)^2=d then (μ (Nat.sqrt d):ℝ) else 0)* (d4 (n/d):ℝ)/ (n:ℝ):=by
    intro n _
    rw [eI n,sum_div]
  rw [sum_congr rfl ht]
  unfold a9
  simp_rw [mul_sum]
  let S:=((Finset.Icc 1 ⌊X⌋₊).sigma (fun n=>n.divisors)).filter (fun p=> (Nat.sqrt p.2)^2=p.2)
  let T:=(Finset.Icc 1 (Nat.sqrt ⌊X⌋₊)).sigma (fun k=>Finset.Icc 1 ⌊X/ (k:ℝ)^2⌋₊)
  have hL: (∑n∈Finset.Icc 1 ⌊X⌋₊,∑d∈n.divisors,
        (if (Nat.sqrt d)^2=d then (μ (Nat.sqrt d):ℝ) else 0)* (d4 (n/d):ℝ)/ (n:ℝ))=
      ∑p∈ (Finset.Icc 1 ⌊X⌋₊).sigma (fun n=>n.divisors),
        (if (Nat.sqrt p.2)^2=p.2 then (μ (Nat.sqrt p.2):ℝ) else 0)* (d4 (p.1/p.2):ℝ)/ (p.1:ℝ):=
    (sum_sigma (Finset.Icc 1 ⌊X⌋₊) (fun n=>n.divisors)
      (fun p=> (if (Nat.sqrt p.2)^2=p.2 then (μ (Nat.sqrt p.2):ℝ) else 0)* (d4 (p.1/p.2):ℝ)/ (p.1:ℝ))).symm
  have hR: (∑k∈Finset.Icc 1 (Nat.sqrt ⌊X⌋₊),∑m∈Finset.Icc 1 ⌊X/ (k:ℝ)^2⌋₊,
        ((μ k:ℝ)/ (k:ℝ)^2)* ((d4 m:ℝ)/ (m:ℝ)))=
      ∑p∈T,((μ p.1:ℝ)/ (p.1:ℝ)^2)* ((d4 p.2:ℝ)/ (p.2:ℝ)):=
    (sum_sigma (Finset.Icc 1 (Nat.sqrt ⌊X⌋₊)) (fun k=>Finset.Icc 1 ⌊X/ (k:ℝ)^2⌋₊)
      (fun p=> ((μ p.1:ℝ)/ (p.1:ℝ)^2)* ((d4 p.2:ℝ)/ (p.2:ℝ)))).symm
  rw [hL,hR]
  have gn:∑p∈ (Finset.Icc 1 ⌊X⌋₊).sigma (fun n=>n.divisors),
      (if (Nat.sqrt p.2)^2=p.2 then (μ (Nat.sqrt p.2):ℝ) else 0)* (d4 (p.1/p.2):ℝ)/ (p.1:ℝ)=
      ∑p∈S,(μ (Nat.sqrt p.2):ℝ)* (d4 (p.1/p.2):ℝ)/ (p.1:ℝ):=by
    rw [sum_filter]
    refine sum_congr rfl fun p _=> ?_
    split_ifs <;>simp
  rw [gn]
  refine sum_bij (fun p _=> ⟨Nat.sqrt p.2,p.1/p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n,d⟩ hp
    simp only [S,mem_filter,mem_sigma,mem_Icc,Nat.mem_divisors] at hp
    obtain ⟨⟨⟨hE,es⟩,b2,hC⟩,b4⟩:=hp
    set k:=Nat.sqrt d
    have h3:0<d:=Nat.pos_of_dvd_of_pos b2 (by omega)
    have h4:0<k:=by
      by_contra h0;push Not at h0
      have hu:k=0:=by omega
      rw [hu,zero_pow (by norm_num)] at b4;omega
    have hh:k≤Nat.sqrt ⌊X⌋₊:=by
      rw [Nat.le_sqrt,←sq,b4]
      exact le_trans (Nat.le_of_dvd (by omega) b2) es
    have h5:0<n/d:=Nat.div_pos (Nat.le_of_dvd (by omega) b2) h3
    have b1: (0:ℝ)< (k:ℝ)^2:=by exact_mod_cast (by positivity :0<k^2)
    have hl:n/d≤ ⌊X/ (k:ℝ)^2⌋₊:=by
      rw [Nat.le_floor_iff (div_nonneg hX b1.le),le_div_iff₀ b1]
      have hmul: ((n/d:ℕ):ℝ)* (k:ℝ)^2=(n:ℝ):=by
        have b3: (n/d)*k^2=n:=by rw [b4];exact Nat.div_mul_cancel b2
        exact_mod_cast b3
      rw [hmul]
      exact (Nat.le_floor_iff hX).mp es
    simp only [T,mem_sigma,mem_Icc]
    exact ⟨⟨h4,hh⟩,⟨h5,hl⟩⟩
  · rintro ⟨c0,d₁⟩ hp₁ ⟨e3,d₂⟩ hp₂ h
    simp only [S,mem_filter,mem_sigma,mem_Icc,Nat.mem_divisors] at hp₁ hp₂
    have hk:Nat.sqrt d₁=Nat.sqrt d₂:=congrArg Sigma.fst h
    have hd:d₁=d₂:=by rw [←hp₁.2,←hp₂.2,hk]
    subst hd
    have hm:c0/d₁=e3/d₁:=by simpa using congrArg Sigma.snd h
    have hn:c0=e3:=by
      rw [←Nat.div_mul_cancel hp₁.1.2.1,←Nat.div_mul_cancel hp₂.1.2.1,hm]
    subst hn;rfl
  · rintro ⟨k,m⟩ hp
    simp only [T,mem_sigma,mem_Icc] at hp
    obtain ⟨⟨hz,hA⟩,⟨hB,hv⟩⟩:=hp
    have b1: (0:ℝ)< (k:ℝ)^2:=by exact_mod_cast (by positivity :0<k^2)
    have h6:k^2*m≤ ⌊X⌋₊:=by
      rw [Nat.le_floor_iff hX]
      have h1: (m:ℝ)≤X/ (k:ℝ)^2:=(Nat.le_floor_iff (div_nonneg hX b1.le)).mp hv
      have h2:=(le_div_iff₀ b1).mp h1
      push_cast;linarith
    refine ⟨⟨k^2*m,k^2⟩, ?_, ?_⟩
    · simp only [S,mem_filter,mem_sigma,mem_Icc,Nat.mem_divisors]
      refine ⟨⟨⟨by nlinarith,h6⟩,dvd_mul_right (k^2) m,by nlinarith⟩,by rw [Nat.sqrt_eq']⟩
    · have hdiv:k^2*m/k^2=m:=Nat.mul_div_cancel_left m (by positivity)
      simp [Nat.sqrt_eq',hdiv]
  · rintro ⟨n,d⟩ hp
    simp only [S,mem_filter,mem_sigma,mem_Icc,Nat.mem_divisors] at hp
    have b3: (Nat.sqrt d)^2* (n/d)=n:=by
      rw [hp.2];exact Nat.mul_div_cancel' hp.1.2.1
    have hr: ((Nat.sqrt d:ℕ):ℝ)^2* ((n/d:ℕ):ℝ)=(n:ℝ):=by
      exact_mod_cast b3
    rw [←hr]
    ring
private lemma f4:Summable (fun k:ℕ=>log (k:ℝ)/ (k:ℝ)^2):=by
  have b3:Summable (fun k:ℕ=> (2:ℝ)* (1/ (k:ℝ)^ ((3:ℝ)/2))):=
    (summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2)).mul_left 2
  refine Summable.of_nonneg_of_le (fun k=> ?_) (fun k=> ?_) b3
  · cases k with
    | zero=>simp
    | succ m=>exact div_nonneg (log_nonneg (by exact_mod_cast (by omega :1≤ m+1))) (by positivity)
  · cases k with
    | zero=>simp
    | succ m=>
      have b1: (0:ℝ)< ((m+1:ℕ):ℝ):=by positivity
      have c0:log ((m+1:ℕ):ℝ)≤2* ((m+1:ℕ):ℝ)^ ((1:ℝ)/2):=by
        have b2: (0:ℝ)< ((m+1:ℕ):ℝ)^ ((1:ℝ)/2):=rpow_pos_of_pos b1 _
        have h1:=log_le_sub_one_of_pos b2
        rw [log_rpow b1] at h1
        linarith
      have b4: ((m+1:ℕ):ℝ)^ ((1:ℝ)/2)* ((m+1:ℕ):ℝ)^ ((3:ℝ)/2)=
          ((m+1:ℕ):ℝ)^2:=by
        rw [←rpow_add b1]
        norm_num
      calc log ((m+1:ℕ):ℝ)/ ((m+1:ℕ):ℝ)^2
          ≤ (2* ((m+1:ℕ):ℝ)^ ((1:ℝ)/2))/ ((m+1:ℕ):ℝ)^2:=
            div_le_div_of_nonneg_right c0 (by positivity)
        _=2* (1/ ((m+1:ℕ):ℝ)^ ((3:ℝ)/2)):=by
            rw [←b4]
            have h1: ((m+1:ℕ):ℝ)^ ((1:ℝ)/2)≠0:=(rpow_pos_of_pos b1 _).ne'
            have h2: ((m+1:ℕ):ℝ)^ ((3:ℝ)/2)≠0:=(rpow_pos_of_pos b1 _).ne'
            field_simp [h1,h2]
private theorem j5:OMA.aH.H3:=by
  rw [OMA.aH.H3,Asymptotics.isEquivalent_iff_tendsto_one]
  · let b1:ℝ:=∑' k:ℕ,log (k:ℝ)/ (k:ℝ)^2
    let b2:ℝ:=Real.pi^2/6
    let M:ℕ→ℝ:=fun K=>∑k∈Finset.Icc 1 K,(μ k:ℝ)/ (k:ℝ)^2
    have hC:Tendsto (fun X:ℝ=>M (Nat.sqrt ⌊X⌋₊)) atTop (𝓝 (6/Real.pi^2)):=by
      have hE:Tendsto (fun X:ℝ=> ⌊X⌋₊) atTop atTop:=by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        exact ⟨(b:ℝ),fun X hX=> (Nat.le_floor_iff (le_trans (Nat.cast_nonneg b) hX)).mpr hX⟩
      have hM:Tendsto Nat.sqrt atTop atTop:=by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨b^2,fun n hn=>by rw [Nat.le_sqrt,←sq];exact hn⟩
      exact ep.comp (hM.comp hE)
    have hz:Tendsto (fun X:ℝ=>
        (4*b2+b1)* (log X+1)^3/ (log X)^4) atTop (𝓝 0):=by
      have hinv:Tendsto (fun X:ℝ=>1/log X) atTop (𝓝 0):=
        tendsto_const_nhds.div_atTop tendsto_log_atTop
      have h1:Tendsto (fun X:ℝ=> (1+1/log X)^3) atTop (𝓝 1):=by
        have :=((tendsto_const_nhds (x:=(1:ℝ))).add hinv).pow 3
        simpa using this
      have h2:Tendsto (fun X:ℝ=> (4*b2+b1)* (1+1/log X)^3* (1/log X))
          atTop (𝓝 0):=by
        have :=((h1.const_mul (4*b2+b1)).mul hinv)
        simpa using this
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (exp 1)] with X hX
      have b3:0<log X:=by
        have :=log_lt_log (exp_pos 1) hX
        rw [log_exp] at this;linarith
      field_simp [b3.ne']
    have ht:Tendsto (fun X:ℝ=> (M (Nat.sqrt ⌊X⌋₊)/24)/ (1/ (4*Real.pi^2)))
        atTop (𝓝 1):=by
      have h1:=(hC.div_const 24).div_const (1/ (4*Real.pi^2))
      have hR: (6/Real.pi^2/24)/ (1/ (4*Real.pi^2))=1:=by
        field_simp [pi_ne_zero];norm_num
      rwa [hR] at h1
    have hl:Tendsto (fun X:ℝ=>
        ((4*b2+b1)* (log X+1)^3/ (log X)^4)/ (1/ (4*Real.pi^2)))
        atTop (𝓝 0):=by
      have h0: (0:ℝ)/ (1/ (4*Real.pi^2))=0:=zero_div _
      rw [←h0]
      exact hz.div_const (1/ (4*Real.pi^2))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨X₁,hH⟩:=Metric.tendsto_atTop.mp ht (ε/2) (by linarith)
    obtain ⟨X₂,hJ⟩:=Metric.tendsto_atTop.mp hl (ε/2) (by linarith)
    refine ⟨max (max X₁ X₂) (exp 1),fun X hX=> ?_⟩
    have h5:exp 1≤X:=le_trans (le_max_right _ _) hX
    have jq:1≤X:=le_trans (by linarith [add_one_le_exp (1:ℝ)]) h5
    have jn:1≤log X:=by
      have :=log_le_log (exp_pos 1) h5
      rwa [log_exp] at this
    have b3:0<log X:=by linarith
    have c0:0< (1/ (4*Real.pi^2))*log X^4:=by positivity
    set K:=Nat.sqrt ⌊X⌋₊
    have hK: |(∑n∈Finset.Icc 1 ⌊X⌋₊,((sigma 0 n:ℕ):ℝ)^2/ (n:ℝ))-
        (M K/24)*log X^4| ≤ (4*b2+b1)* (log X+1)^3:=by
      rw [dW (by linarith)]
      have gn: (M K/24)*log X^4=
          ∑k∈Finset.Icc 1 K,((μ k:ℝ)/ (k:ℝ)^2)* (log X^4/24):=by
        dsimp only [M]
        rw [sum_div,sum_mul]
        refine sum_congr rfl fun k _=>by ring
      rw [gn,←sum_sub_distrib]
      have hF:∀k:ℕ, |(μ k:ℝ)| ≤1:=by
        intro k
        have h1: |μ k| ≤1:=by
          by_cases hh:Squarefree k
          · rw [moebius_apply_of_squarefree hh];simp
          · rw [moebius_eq_zero_of_not_squarefree hh];simp
        exact_mod_cast h1
      calc |∑k∈Finset.Icc 1 K,
              (((μ k:ℝ)/ (k:ℝ)^2)*a9 (fun m=> (d4 m:ℝ)) (X/ (k:ℝ)^2)-
                ((μ k:ℝ)/ (k:ℝ)^2)* (log X^4/24))|
          ≤∑k∈Finset.Icc 1 K,
              |((μ k:ℝ)/ (k:ℝ)^2)*
                (a9 (fun m=> (d4 m:ℝ)) (X/ (k:ℝ)^2)-log X^4/24)| :=by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _=> ?_)
            rw [←mul_sub]
        _≤∑k∈Finset.Icc 1 K,(1/ (k:ℝ)^2)*
              (4* (log X+1)^3+log (k:ℝ)* (log X+1)^3):=by
            refine sum_le_sum fun k hk=> ?_
            have hU:1≤k:=(mem_Icc.mp hk).1
            have h6:k≤K:=(mem_Icc.mp hk).2
            have jm: (0:ℝ)< (k:ℝ):=by exact_mod_cast (by omega :0<k)
            have hA: (k:ℝ)^2≤X:=by
              have hQ:k^2≤ ⌊X⌋₊:=by
                have :=Nat.mul_le_mul h6 h6
                rw [←sq] at this
                exact le_trans this (Nat.sqrt_le ⌊X⌋₊)
              exact le_trans (by exact_mod_cast hQ) (Nat.floor_le (by linarith))
            have h4:1≤X/ (k:ℝ)^2:=(one_le_div (by positivity)).mpr hA
            rw [abs_mul,abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤ (k:ℝ)^2)]
            refine mul_le_mul (div_le_div_of_nonneg_right (hF k) (by positivity)) ?_
              (abs_nonneg _) (by positivity)
            have hS:=fD h4
            have e3:log (X/ (k:ℝ)^2)=log X-2*log (k:ℝ):=by
              rw [log_div (by linarith) (by positivity),log_pow];ring
            have hZ:0≤log (k:ℝ):=log_nonneg (by exact_mod_cast hU)
            have b4:0≤log X-2*log (k:ℝ):=by
              rw [←e3];exact log_nonneg h4
            have hu: |(log (X/ (k:ℝ)^2))^4/24-log X^4/24| ≤
                log (k:ℝ)* (log X+1)^3:=by
              rw [e3]
              set a:=log X
              set b:=2*log (k:ℝ)
              have es:a-b≤a:=by linarith
              have hv:a^4- (a-b)^4=
                  b* (a^3+a^2* (a-b)+a* (a-b)^2+ (a-b)^3):=by ring
              have hV:0≤a^4- (a-b)^4:=by
                have :=pow_le_pow_left₀ b4 es 4;linarith
              have js:a^4- (a-b)^4≤4*b*a^3:=by
                rw [hv]
                have h1:a^2* (a-b)≤a^3:=by nlinarith
                have h2:a* (a-b)^2≤a^3:=by
                  have : (a-b)^2≤a^2:=pow_le_pow_left₀ b4 es 2
                  nlinarith
                have h3: (a-b)^3≤a^3:=pow_le_pow_left₀ b4 es 3
                nlinarith
              rw [←sub_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤24),
                abs_sub_comm,abs_of_nonneg hV]
              have jr:a^3≤ (a+1)^3:=pow_le_pow_left₀ b3.le (by linarith) 3
              nlinarith
            have hr:log (X/ (k:ℝ)^2)+1≤log X+1:=by
              rw [e3];linarith
            have hN: |a9 (fun m=> (d4 m:ℝ)) (X/ (k:ℝ)^2)-
                (log (X/ (k:ℝ)^2))^4/24| ≤4* (log X+1)^3:=by
              refine hS.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
              exact pow_le_pow_left₀ (by linarith [log_nonneg h4]) hr 3
            calc |a9 (fun m=> (d4 m:ℝ)) (X/ (k:ℝ)^2)-log X^4/24|
                = |(a9 (fun m=> (d4 m:ℝ)) (X/ (k:ℝ)^2)-
                      (log (X/ (k:ℝ)^2))^4/24)+
                    ((log (X/ (k:ℝ)^2))^4/24-log X^4/24)| :=by ring_nf
              _≤ |a9 (fun m=> (d4 m:ℝ)) (X/ (k:ℝ)^2)-
                      (log (X/ (k:ℝ)^2))^4/24| +
                    |(log (X/ (k:ℝ)^2))^4/24-log X^4/24| :=abs_add_le _ _
              _≤4* (log X+1)^3+log (k:ℝ)* (log X+1)^3:=
                  add_le_add hN hu
        _=(4* (∑k∈Finset.Icc 1 K,(1:ℝ)/ (k:ℝ)^2)+
              ∑k∈Finset.Icc 1 K,log (k:ℝ)/ (k:ℝ)^2)* (log X+1)^3:=by
            simp_rw [mul_add,sum_add_distrib]
            rw [add_mul]
            congr 1
            · rw [←sum_mul];ring
            · rw [sum_mul]
              refine sum_congr rfl fun k _=>by ring
        _≤ (4*b2+b1)* (log X+1)^3:=by
            refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
            · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              dsimp only [b2]
              rw [←hasSum_zeta_two.tsum_eq]
              exact Summable.sum_le_tsum (Finset.Icc 1 K) (fun _ _=>by positivity) cL
            · dsimp only [b1]
              refine Summable.sum_le_tsum (Finset.Icc 1 K) (fun k _=> ?_) f4
              cases k with
              | zero=>simp
              | succ m=>exact div_nonneg (log_nonneg (by exact_mod_cast (by omega :1≤ m+1))) (by positivity)
    rw [dist_eq]
    dsimp only [Pi.div_apply]
    have hB:
        (∑n∈Finset.Icc 1 ⌊X⌋₊,((sigma 0 n:ℕ):ℝ)^2/ (n:ℝ))/
            ((1/ (4*Real.pi^2))*log X^4)-1=
        ((∑n∈Finset.Icc 1 ⌊X⌋₊,((sigma 0 n:ℕ):ℝ)^2/ (n:ℝ))-
            (M K/24)*log X^4)/ ((1/ (4*Real.pi^2))*log X^4)+
        ((M K/24)/ (1/ (4*Real.pi^2))-1):=by
      field_simp [c0.ne',b3.ne',pi_ne_zero]
      ring
    rw [hB]
    have ih: |((∑n∈Finset.Icc 1 ⌊X⌋₊,((sigma 0 n:ℕ):ℝ)^2/ (n:ℝ))-
        (M K/24)*log X^4)/ ((1/ (4*Real.pi^2))*log X^4)| <ε/2:=by
      rw [abs_div,abs_of_pos c0]
      have hle: |(∑n∈Finset.Icc 1 ⌊X⌋₊,((sigma 0 n:ℕ):ℝ)^2/ (n:ℝ))-
          (M K/24)*log X^4| / ((1/ (4*Real.pi^2))*log X^4)≤
          ((4*b2+b1)* (log X+1)^3/ (log X)^4)/ (1/ (4*Real.pi^2)):=by
        have gn: ((4*b2+b1)* (log X+1)^3/ (log X)^4)/ (1/ (4*Real.pi^2))=
            ((4*b2+b1)* (log X+1)^3)/ ((1/ (4*Real.pi^2))*log X^4):=by
          field_simp [b3.ne',pi_ne_zero]
        rw [gn]
        exact div_le_div_of_nonneg_right hK c0.le
      have h2:=hJ X (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX)
      rw [dist_eq,sub_zero,abs_of_nonneg (by
        have hY:0≤b1:=tsum_nonneg fun k=>by
          cases k with
          | zero=>simp
          | succ m=>exact div_nonneg (log_nonneg (by exact_mod_cast (by omega :1≤ m+1))) (by positivity)
        positivity)] at h2
      exact lt_of_le_of_lt hle h2
    have jl: |(M K/24)/ (1/ (4*Real.pi^2))-1| <ε/2:=by
      have h1:=hH X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX)
      rwa [dist_eq] at h1
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
    have jo:0<log X:=log_pos hX
    exact fun h=>absurd h (by positivity)
end cO
theorem jd:OMA.aH.H3:=
  cO.j5
end
theorem OMA.solution:type_of%@RiemannZetaMoments.moment_isEquiv₂:=
  OMA.aH.main jb jc jd

-- head refresh
