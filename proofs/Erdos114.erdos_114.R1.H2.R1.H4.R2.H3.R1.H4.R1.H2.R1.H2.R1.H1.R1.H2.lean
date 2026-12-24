import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Golf: new short proof. The pair bound comes from the Joukowski map and Parseval for the square root of 1+2sz+z^2; several points are split into pairs.

open Real renaming pi→za,sin→zb,cos→zc,pi_pos→zg,cos_nonneg_of_neg_pi_div_two_le_of_le→zj,norm_of_nonneg→zo,sin_sq_add_cos_sq→zs,cos_nonpos_of_pi_div_two_le_of_le→zt,norm_eq_abs→zw,sin_nonneg_of_nonneg_of_le_pi→zx,sin_le_one→zy,sin_pi_div_two_sub→zz,sin_gt_sub_cube→zA,two_pi_pos→zB,pi_ne_zero→zC,sqrt_one→zK
open ENNReal renaming ofReal→zd,ofReal_le_ofReal→zi,ofReal_mul→zl,ofReal_sum_of_nonneg→zN,toReal_nonneg→z3,ofReal_toReal_le→z4,ofReal_ne_top→yf,mul_le_iff_le_inv→yg
open Complex renaming norm_real→ze,sq_norm→zm,normSq_apply→zn,exp_int_mul→zD,abs_re_le_norm→zG,add_re→zH,one_re→zI,norm_eq_sqrt_sq_add_sq→zJ,ext→zL,ofReal_add→zM,ofReal_zero→zR,circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable→zS,norm_ofNat→zT,ofReal_one→zU,exp_int_mul_two_pi_mul_I→zV,continuousAt_cpow_const_of_re_pos→zW,cpow_ofNat_inv_pow→zX,cos→zY,exp_neg→zZ,normSq_eq_norm_sq→z5,lintegral_comp_polarCoord_symm→z6,polarCoord→z7,polarCoord_symm_apply→z8,exp_mul_I→z9,ofReal_cos→ya,ofReal_sin→yb,exp_ofReal_mul_I_re→yc,ofReal_sum→yd,ofReal→ye
open Finset renaming univ→zf,mul_sum→zh,sum_congr→zp,sum_add_distrib→zq,sum_ite_eq'→zE,sum_ite_eq→zF,sum_sub_distrib→zO,sum_comm→zP,sum_const_zero→zQ
open Metric renaming ball→zk,closedBall→zu,isOpen_ball→zv
open MeasureTheory Set Filter
namespace A
noncomputable section
lemma t1 {a:ℝ} (h:0≤a) (k:a≤za/2):zc a+a*zb a≤1+(za/2-1)*zb a^2+18/100*zb a^2*zc a^2:=by
  have s:=zx h (by linarith)
  have c:=zj (by linarith) k
  have e:=zs a
  have p:=Real.pi_gt_d2
  have q:=Real.pi_lt_d2
  have u:=Real.cos_le_one a
  have v:=zy a
  rcases le_total (zc a) (18/25) with i|i
  · have j:a≤za/2-zc a:=by linarith [Real.sin_le (by linarith:0≤za/2-a),zz a]
    have w:69/100≤zb a:=by nlinarith
    generalize zb a=S at *
    generalize zc a=C at *
    have z:0≤1-C-(za/2-1)*S+18/100*S^2*(1+S):=by
      have:0≤1-C-575/1000*S+18/100*S^2*(1+S):=by
        have:C≤(1+(18/25)^2-S^2)/(2*(18/25)):=by rw [le_div_iff₀ (by norm_num)];nlinarith
        nlinarith [mul_nonneg s (sq_nonneg (S-7/10))]
      nlinarith
    have:=mul_nonneg (sq_nonneg C) z
    have:(1+S)*(C+(za/2-C)*S)≤(1+S)*(1+(za/2-1)*S^2+18/100*S^2*C^2):=by linear_combination this+(1+S-C-za/2*S)*e
    nlinarith [le_of_mul_le_mul_left this (by linarith)]
  · have j:=Real.mul_le_sin h k
    have j:a≤11/10:=by
      have:zb a≤694/1000:=by nlinarith
      rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)] at j
      nlinarith
    have w:a≤1253/1000*zb a:=by
      rcases h.eq_or_lt with rfl|h
      · simp
      nlinarith [zA h,mul_nonneg h.le (by nlinarith:0≤121/100-a^2)]
    have w:a≤zb a+328/1000*zb a^3:=by
      rcases h.eq_or_lt with rfl|h
      · simp
      nlinarith [zA h,pow_le_pow_left₀ h.le w 3,pow_nonneg s 3]
    generalize zb a=S at *
    generalize zc a=C at *
    have z:0≤1-(1+C)*(1+328/1000*(1-C^2)-(za/2-1)-18/100*C^2):=by
      nlinarith [mul_nonneg (sub_nonneg.2 i) (sub_nonneg.2 u),mul_nonneg (mul_nonneg (sub_nonneg.2 i) (sub_nonneg.2 u)) c]
    have:=mul_nonneg (sub_nonneg.2 u) z
    have w:=mul_le_mul_of_nonneg_right w s
    have f:S^2=1-C^2:=by linarith
    have g:S^3*S=(1-C^2)^2:=by rw [←f];ring
    rw [f]
    linear_combination this+w+f+328/1000*g
lemma t2 {a:ℝ} (h:0≤a) (k:a≤za/2):∫t in 0..2*za,|zc t+zb a|=4*(zc a+a*zb a):=by
  have I:∀x y,IntervalIntegrable (fun t=>|zc t+zb a|) volume x y:=fun x y=>(by fun_prop:Continuous _).intervalIntegrable _ _
  have p:=zg
  have J:∀x y,∫t in x..y,(zc t+zb a)=zb y-zb x+(y-x)*zb a:=fun x y=>by
    rw [intervalIntegral.integral_add (by simp) (by simp)];simp
  have e:∀t,zc t+zb a=2*zc ((t+(za/2-a))/2)*zc ((t-(za/2-a))/2):=fun t=>by rw [←Real.cos_pi_div_two_sub a,Real.cos_add_cos]
  rw [←intervalIntegral.integral_add_adjacent_intervals (I 0 (za/2+a)) (I _ _),←intervalIntegral.integral_add_adjacent_intervals (I (za/2+a) (3*za/2-a)) (I _ _),
    intervalIntegral.integral_congr (g:=fun t=>zc t+zb a) (a:=0),intervalIntegral.integral_congr (g:=fun t=>-(zc t+zb a)) (a:=za/2+a),intervalIntegral.integral_congr (g:=fun t=>zc t+zb a) (a:=3*za/2-a),intervalIntegral.integral_neg,J,J,J]
  · have:zb (3*za/2-a)=-zc a:=by rw [show 3*za/2-a=za/2-a+za by ring,Real.sin_add_pi,zz]
    rw [this,add_comm (za/2) a,Real.sin_add_pi_div_two];simp;ring
  all_goals
    intro t i
    rw [uIcc_of_le (by linarith)] at i
    dsimp only
    rw [e]
    obtain ⟨i,j⟩:=i
    first
    | (refine abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (zj ?_ ?_)) (zj ?_ ?_)) <;> linarith;done)
    | (refine abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two (zt ?_ ?_)) (zj ?_ ?_)) <;> linarith;done)
    | (refine abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos zero_le_two (zt ?_ ?_)) (zt ?_ ?_)) <;> linarith;done)
section
variable {f:ℂ→ℂ} (c:ContinuousOn f (zu 0 1)) (d:DifferentiableOn ℂ f (zk 0 1))
def co (f:ℂ→ℂ) (n:ℤ) (r:ℝ):ℂ:=(2*za:ℂ)⁻¹*∫t in 0..2*za,(circleMap 0 r t)^(-n)*f (circleMap 0 r t)
include c d in
lemma h1 (n:ℤ) {r:ℝ} (r0:0<r) (r1:r≤1):co f n r=co f n 1:=by
  have:=zS (c:=0) (f:=fun z=>z^(-n)*f z) r0 r1 countable_empty ?_ ?_
  · simp only [circleIntegral,sub_zero,deriv_circleMap,smul_eq_mul] at this
    have e:∀r:ℝ,0<r→∫t in 0..2*za,(circleMap 0 r t*Complex.I)*((circleMap 0 r t)⁻¹*((circleMap 0 r t)^(-n)*f (circleMap 0 r t)))=Complex.I*∫t in 0..2*za,(circleMap 0 r t)^(-n)*f (circleMap 0 r t):=fun r h=>by
      rw [←intervalIntegral.integral_const_mul]
      congr! 2 with t
      field_simp [circleMap_ne_center h.ne']
    rw [e _ one_pos,e _ r0] at this
    rw [co,co,mul_left_cancel₀ Complex.I_ne_zero this]
  · refine .mul (fun z h=>?_) (c.mono sdiff_subset)
    refine (continuousAt_zpow₀ _ _ (.inl ?_)).continuousWithinAt
    rintro rfl;simp [r0] at h
  · intro z h
    simp only [Set.mem_sdiff,Metric.mem_ball,Metric.mem_closedBall,dist_zero_right,not_le,mem_empty_iff_false,not_false_iff,and_true] at h
    refine .mul (differentiableAt_zpow.2 (.inl ?_)) (d.differentiableAt (zv.mem_nhds (by simpa using h.1)))
    rintro rfl;simp at h;linarith
include c in
lemma h2 {r:ℝ} (r0:0<r) (r1:r≤1):HasSum (fun n:ℤ=>‖co f n r‖^2*r^(2*n)) ((2*za)⁻¹*∫t in 0..2*za,‖f (circleMap 0 r t)‖^2):=by
  have p:=zB
  have k:Continuous fun t=>f (circleMap 0 r t):=c.comp_continuous (by fun_prop) fun t=>by simp [abs_of_pos r0,r1]
  have:=hasSum_sq_fourierCoeffOn p (f:=fun t=>f (circleMap 0 r t)) ((memLp_two_iff_integrable_sq_norm k.aestronglyMeasurable).2 (k.norm.pow 2).integrableOn_Ioc)
  rw [sub_zero,smul_eq_mul] at this
  refine this.congr_fun fun n=>?_
  rw [fourierCoeffOn_eq_integral,co]
  have e:∀t:ℝ,(circleMap 0 r t)^(-n)*f (circleMap 0 r t)=(r:ℂ)^(-n)*(fourier (-n) (t:AddCircle (2*za-0))•f (circleMap 0 r t)):=fun t=>by
    have:=zC
    rw [fourier_coe_apply,smul_eq_mul,←mul_assoc]
    congr 1
    rw [circleMap_zero,mul_zpow,←zD]
    congr 2
    push_cast
    rw [sub_zero]
    field_simp
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul]
  simp only [norm_mul,norm_smul,norm_inv,norm_zpow,ze,zw,abs_of_pos r0,sub_zero,one_div]
  rw [zpow_mul',zpow_ofNat,←mul_pow]
  congr 1
  simp only [zpow_neg,zT,abs_two]
  field_simp
def P (p:Fin 4→ℝ) (z:ℂ):ℂ:=∑i,(p i:ℂ)*z^(i:ℕ)
lemma h3 (p:Fin 4→ℝ) (i:ℤ):co (P p) i 1=∑k:Fin 4,if (k:ℤ)=i then (p k:ℂ) else 0:=by
  have q:=zC
  have e:∀k:Fin 4,∫t in 0..2*za,(p k:ℂ)*(circleMap 0 1 t)^((k:ℤ)-i)=(2*za:ℂ)*if (k:ℤ)=i then (p k:ℂ) else 0:=fun k=>by
    rw [intervalIntegral.integral_const_mul]
    split_ifs with h
    · simp [h,mul_comm]
    have h:=sub_ne_zero.2 h
    generalize (k:ℤ)-i=m at *
    simp_rw [circleMap_zero,zU,one_mul,←zD,mul_left_comm (m:ℂ),mul_comm _ ((m:ℂ)*Complex.I)]
    rw [integral_exp_mul_complex (by simp [h])]
    have:=zV m
    push_cast
    rw [show (m:ℂ)*Complex.I*(2*za)=m*(2*za*Complex.I) by ring,this]
    simp
  rw [co,intervalIntegral.integral_congr (g:=fun t=>∑k:Fin 4,(p k:ℂ)*(circleMap 0 1 t)^((k:ℤ)-i)),intervalIntegral.integral_finsetSum]
  · simp only [e,←zh]
    field_simp
  · exact fun k _=>(Continuous.mul (by fun_prop) (.zpow₀ (by fun_prop) _ fun t=>.inl (circleMap_ne_center one_ne_zero))).intervalIntegrable _ _
  · intro t _
    simp only [P,zh]
    congr! 1 with k
    rw [zpow_sub₀ (circleMap_ne_center one_ne_zero),zpow_neg]
    simp only [zpow_natCast]
    ring
include c d in
lemma h4 {p:Fin 4→ℝ} {K:ℝ} (h:∀ᶠz in nhds 0,‖f z-P p z‖≤K*‖z‖^4) {n:ℤ} (n4:n<4):co f n 1=co (P p) n 1:=by
  obtain ⟨m,rfl⟩:∃m:ℕ,n=3-m:=⟨(3-n).toNat,by omega⟩
  have pc:Continuous (P p):=by unfold P;fun_prop
  have pd:Differentiable ℂ (P p):=by unfold P;fun_prop
  rw [←sub_eq_zero,←norm_le_zero_iff]
  have l:Tendsto (fun r:ℝ=>K*r^(m+1)) (nhdsWithin 0 (Ioi 0)) (nhds 0):=((by fun_prop:Continuous fun r:ℝ=>K*r^(m+1)).tendsto' 0 0 (by simp)).mono_left inf_le_left
  refine ge_of_tendsto l ?_
  obtain ⟨e,e0,h⟩:=Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos e0)] with r ⟨r0,r1⟩
  have r1:=lt_min_iff.1 r1
  have I:∀{g:ℂ→ℂ},ContinuousOn g (zu 0 1)→IntervalIntegrable (fun t=>(circleMap 0 r t)^(-(3-m:ℤ))*g (circleMap 0 r t)) volume 0 (2*za):=fun {g} c=>
    (Continuous.mul (.zpow₀ (by fun_prop) _ fun t=>.inl (circleMap_ne_center r0.ne')) (c.comp_continuous (by fun_prop) fun t=>by simp [abs_of_pos r0,r1.1.le])).intervalIntegrable _ _
  rw [←h1 c d _ r0 r1.1.le,←h1 pc.continuousOn pd.differentiableOn _ r0 r1.1.le,co,co,←mul_sub,←intervalIntegral.integral_sub (I c) (I pc.continuousOn),norm_mul]
  have:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*za) (C:=K*r^(m+1)) (f:=fun t=>(circleMap 0 r t)^(-(3-m:ℤ))*f (circleMap 0 r t)-(circleMap 0 r t)^(-(3-m:ℤ))*P p (circleMap 0 r t)) fun t _=>by
    have n:‖circleMap 0 r t‖=r:=by simp [abs_of_pos r0]
    rw [←mul_sub,norm_mul,norm_zpow,n]
    have:=h (y:=circleMap 0 r t) (by simp [abs_of_pos r0,r1])
    rw [n] at this
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    rw [mul_left_comm,←zpow_natCast r 4,←zpow_add₀ r0.ne',←zpow_natCast r (m+1)]
    congr 2;push_cast;ring
  have p:=zB
  rw [sub_zero,abs_of_pos p] at this
  rw [show ‖(2*za:ℂ)⁻¹‖=(2*za)⁻¹ by simp [abs_of_pos zg],inv_mul_le_iff₀ p]
  linarith
include c d in
lemma h5 {p:Fin 4→ℝ} {K:ℝ} (h:∀ᶠz in nhds 0,‖f z-P p z‖≤K*‖z‖^4) {r:ℝ} (r0:0<r) (r1:r≤1):(2*za)⁻¹*∫t in 0..2*za,‖f (circleMap 0 r t)‖^2≤∑i,p i^2*(r^(2*i:ℕ)-r^8)+r^8*((2*za)⁻¹*∫t in 0..2*za,‖f (circleMap 0 1 t)‖^2):=by
  have a:=h2 c r0 r1
  have b:=((h2 c one_pos le_rfl).mul_left (r^8))
  have s:=hasSum_sum (s:=zf) fun (i:Fin 4) _=>hasSum_ite_eq (i:ℤ) (p i^2*(r^(2*i:ℕ)-r^8))
  refine (hasSum_le (fun n=>?_) a (s.add b))
  rw [h1 c d n r0 r1,one_zpow,mul_one]
  rcases lt_or_ge n 4 with i|i
  · rw [h4 c d h i,h3]
    by_cases o:∃i:Fin 4,(i:ℤ)=n
    · obtain ⟨i,rfl⟩:=o
      simp only [Nat.cast_inj,Fin.val_inj,zE,zF,Finset.mem_univ,if_true,ze,zw,sq_abs]
      apply le_of_eq
      norm_cast
      ring
    · push Not at o
      simp [o,fun i=>(o i).symm]
  · rw [Finset.sum_eq_zero fun i _=>if_neg (by omega),zero_add,mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast zpow_le_zpow_right_of_le_one₀ r0 r1 (by omega:(8:ℤ)≤2*n)) (by positivity)
end
lemma h6 {a:ℝ} (h:0≤a) (k:a≤za/2) {r:ℝ} (r0:0<r) (r1:r≤1):(2*za)⁻¹*∫t in 0..2*za,‖1+2*zb a*circleMap 0 r t+circleMap 0 r t^2‖≤1+zb a^2*r^2+zc a^4/4*r^4+zb a^2*zc a^4/4*r^6+r^8*(4/za*(zc a+a*zb a)-1-zb a^2-zc a^4/4-zb a^2*zc a^4/4):=by
  have e:=zs a
  have t2:=t2 h k
  generalize zb a=s at *
  generalize zc a=c at *
  let g:ℂ→ℂ→ℂ:=fun u z=>(1+z*u)^(2⁻¹:ℂ)
  have g0:∀u z:ℂ,‖u‖=1→‖z‖≤1→0≤(1+z*u).re:=fun u z i j=>by
    have:=neg_le_of_abs_le ((zG (z*u)).trans (by rwa [norm_mul,i,mul_one]:‖z*u‖≤1))
    rw [zH,zI];linarith
  have gc:∀u:ℂ,‖u‖=1→ ContinuousOn (g u) (zu 0 1):=fun u i z j=>
    ((zW (.inl (g0 u z i (by simpa using j))) (by norm_num)).comp (f:=fun z=>1+z*u) (by fun_prop)).continuousWithinAt
  have gd:∀u:ℂ,‖u‖=1→ DifferentiableOn ℂ (g u) (zk 0 1):=fun u i z j=>by
    refine (DifferentiableAt.cpow_const (by fun_prop) (.inl ?_)).differentiableWithinAt
    have:=neg_lt_of_abs_lt ((zG (z*u)).trans_lt (by rw [norm_mul,i,mul_one];simpa using j:‖z*u‖<1))
    rw [zH,zI];linarith
  let u:ℂ:=⟨s,c⟩
  let v:ℂ:=⟨s,-c⟩
  have un:‖u‖=1:=by rw [zJ,e,zK]
  have vn:‖v‖=1:=by rw [zJ,neg_sq,e,zK]
  have uv:u+v=2*s:=by apply zL <;> simp [u,v,two_mul]
  have uw:u*v=1:=by apply zL <;> simp [u,v] <;> linarith
  let f:ℂ→ℂ:=fun z=>g u z*g v z
  have f2:∀z,f z^2=1+2*s*z+z^2:=fun z=>by
    simp only [f,g,mul_pow,zX]
    linear_combination z*uv+z^2*uw
  have E:∀ᶠz in nhds 0,‖f z-P ![1,s,c^2/2,-(s*c^2/2)] z‖≤(‖(c^2*(c^2/4-s^2):ℂ)‖+1)*‖z‖^4:=by
    let p:=P ![1,s,c^2/2,-(s*c^2/2)]
    let q:ℂ→ℂ:=fun z=>c^2*(c^2/4-s^2)-s*c^4/2*z+s^2*c^4/4*z^2
    have f0:ContinuousAt f 0:=(((gc u un).mul (gc v vn)).continuousAt (Metric.closedBall_mem_nhds _ one_pos))
    have p0:Continuous p:=by unfold p P;fun_prop
    have q0:Continuous q:=by fun_prop
    have a1:=(f0.add p0.continuousAt).norm.eventually_const_lt (u:=1) (by
      have:p 0=1:=by simp [p,P,Fin.sum_univ_four]
      change 1<‖f 0+p 0‖
      rw [this];norm_num [f,g])
    have a2:=q0.norm.continuousAt.eventually_lt_const (u:=‖(c^2*(c^2/4-s^2):ℂ)‖+1) (by change ‖q 0‖<_;simp [q])
    filter_upwards [a1,a2] with z i j
    have e':(s:ℂ)^2+c^2=1:=by exact_mod_cast e
    have:(f z-p z)*(f z+p z)=-(z^4*q z):=by
      have:p z=1+s*z+c^2/2*z^2-s*c^2/2*z^3:=by simp [p,P,Fin.sum_univ_four];ring
      rw [this]
      linear_combination f2 z-z^2*e'
    have:=congrArg norm this
    rw [norm_mul,norm_neg,norm_mul,norm_pow] at this
    calc _≤‖f z-p z‖*‖f z+p z‖:=le_mul_of_one_le_right (norm_nonneg _) i.le
      _≤_:=by rw [this,mul_comm];gcongr
  have:=h5 ((gc u un).mul (gc v vn)) ((gd u un).mul (gd v vn)) E r0 r1
  have f3:∀z,‖g u z*g v z‖^2=‖1+2*s*z+z^2‖:=fun z=>by rw [←f2,norm_pow]
  have m:∀t:ℝ,‖1+2*s*circleMap 0 1 t+circleMap 0 1 t^2‖=2*|zc t+s|:=fun t=>by
    have:1+2*s*circleMap 0 1 t+circleMap 0 1 t^2=circleMap 0 1 t*(2*(zc t+s):ℝ):=by
      push_cast
      rw [zY,circleMap_zero,neg_mul,zZ]
      field_simp
      simp;ring
    rw [this,norm_mul,ze,zw,abs_mul]
    simp
  simp only [Pi.mul_apply,f3,m,Fin.sum_univ_four,intervalIntegral.integral_const_mul,t2] at this
  refine this.trans_eq ?_
  simp
  field_simp
  ring
lemma oi {X} [MeasurableSpace X] {μ:Measure X} (f:X→ℝ):zd (∫x,f x∂μ)≤∫⁻x,zd (f x)∂μ:=by
  by_cases h:Integrable f μ
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h]
    exact (zi (sub_le_self _ z3)).trans z4
  · simp [integral_undef h]
lemma jc {J J':ℂ→ℂ} {D:Set ℂ} (o:MeasurableSet D) (h:∀z∈D,HasDerivAt J (J' z) z) (i:InjOn J D) (G:ℂ→ENNReal):∫⁻z in D,zd (‖J' z‖^2)*G (J z)≤∫⁻z,G z:=by
  have:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume o (fun z k=>((h z k).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) i G
  refine (le_of_eq ?_).trans (setLIntegral_le_lintegral (J '' D) G)
  rw [this]
  refine setLIntegral_congr_fun o fun z k=>?_
  have:((ContinuousLinearMap.toSpanSingleton ℂ (J' z)).restrictScalars ℝ).det=‖J' z‖^2:=by
    simp [ContinuousLinearMap.det,LinearMap.det_restrictScalars,Algebra.norm_complex_eq,z5]
  rw [this,abs_of_nonneg (by positivity)]
lemma pl (G:ℂ→ENNReal) (m:Measurable G):∫⁻r in Ioo (0:ℝ) 1,∫⁻t in Ioo (-za) za,zd r*G (circleMap 0 r t)≤∫⁻z in zk 0 1\{0},G z:=by
  rw [←lintegral_indicator (zv.measurableSet.diff (measurableSet_singleton _)),←z6]
  have:=lintegral_prod (μ:=volume.restrict (Ioo (0:ℝ) 1)) (ν:=volume.restrict (Ioo (-za) za)) (fun p:ℝ×ℝ=>zd p.1*G (circleMap 0 p.1 p.2)) (by unfold circleMap;fun_prop)
  rw [←this,Measure.prod_restrict,←Measure.volume_eq_prod]
  refine (le_of_eq (setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p h=>?_)).trans (lintegral_mono_set (prod_mono_left Ioo_subset_Ioi_self))
  obtain ⟨⟨a,b⟩,-⟩:=h
  have e:z7.symm p=circleMap 0 p.1 p.2:=by rw [z8,circleMap_zero,z9,ya,yb]
  rw [e,indicator_of_mem,smul_eq_mul]
  simp [abs_of_pos a,b,a.ne']
lemma pa {α β:ℝ} (a0:0≤α) (ab:α≤β) (p q:ℂ):zd (za*(913/500)*(α*β/(α+β))*‖p-q‖)≤∫⁻z:ℂ,zd (α*‖(z-p)⁻¹‖+β*‖(z-q)⁻¹‖-‖(α:ℂ)*(z-p)⁻¹+(β:ℂ)*(z-q)⁻¹‖):=by
  rcases eq_or_ne p q with rfl|n
  · simp
  rcases (add_nonneg a0 (a0.trans ab)).eq_or_lt with h|h
  · simp [←h]
  have w0:=norm_pos_iff.2 (sub_ne_zero.2 n.symm)
  set w:=(q-p)/4 with W
  have wn:w≠0:=by simpa [W,sub_eq_zero] using n.symm
  let J:ℂ→ℂ:=fun z=>(p+q)/2+w*(z+z⁻¹)
  obtain ⟨a,x0,x1,e⟩:∃a,0≤a∧a≤za/2∧zb a=(β-α)/(α+β):=by
    have x:0≤(β-α)/(α+β):=div_nonneg (by linarith) h.le
    exact ⟨_,Real.arcsin_nonneg.2 x,Real.arcsin_le_pi_div_two _,Real.sin_arcsin (by linarith) (by rw [div_le_one h];linarith)⟩
  have D:MeasurableSet (zk (0:ℂ) 1\{0}):=zv.measurableSet.diff (measurableSet_singleton _)
  refine le_trans ?_ (jc (J:=J) (J':=fun z=>w*(1-(z^2)⁻¹)) D (fun z h=>?_) ?_ _)
  rotate_left
  · exact (((hasDerivAt_id z).add (hasDerivAt_inv h.2)).const_mul w).const_add _
  · intro x h y k e
    have e:=mul_left_cancel₀ wn (add_left_cancel e)
    have e:(x-y)*(x*y-1)=0:=by
      linear_combination x*y*e-y*mul_inv_cancel₀ h.2+x*mul_inv_cancel₀ k.2
    refine sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right fun e=>?_)
    have:=congrArg norm (sub_eq_zero.1 e)
    rw [norm_mul,norm_one] at this
    have i:=mem_ball_zero_iff.1 h.1
    have j:=mem_ball_zero_iff.1 k.1
    nlinarith [norm_nonneg x,norm_nonneg y]
  refine le_trans ?_ (pl _ (by fun_prop))
  have p0:=zg
  let c:=(α+β)*‖q-p‖/4
  let y:ℝ→ℝ:=fun r=>2*za*c*(1-zb a^2-zc a^4/4*r^2-zb a^2*zc a^4/4*r^4-r^6*(4/za*(zc a+a*zb a)-1-zb a^2-zc a^4/4-zb a^2*zc a^4/4))
  have c0:0<c:=by positivity
  calc _≤zd (∫r in Ioo (0:ℝ) 1,y r):=zi ?_
    _≤_:=oi _
    _≤_:=setLIntegral_mono' measurableSet_Ioo fun r ⟨r0,r1⟩=>?_
  · rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
    have I:∀A B C D:ℝ,∫r in (0:ℝ)..1,(A-B*r^2-C*r^4-r^6*D)=A-B/3-C/5-D/7:=fun A B C D=>by
      rw [intervalIntegral.integral_sub,intervalIntegral.integral_sub,intervalIntegral.integral_sub]
      · simp;norm_num;ring
      all_goals exact (by fun_prop:Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,I]
    have u:=t1 x0 x1
    have s1:=zy a
    have s0:=zx x0 (by linarith)
    have k:zc a^2=1-zb a^2:=by linarith [zs a]
    have k4:zc a^4=(1-zb a^2)^2:=by rw [←k];ring
    have E:za*(913/500)*(α*β/(α+β))*‖p-q‖=2*za*c*(913/1000*(1-zb a^2)):=by
      rw [e,norm_sub_rev]
      simp only [c]
      field_simp
      ring
    rw [E,k4]
    rw [k] at u
    generalize zc a+a*zb a=X at *
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have x2:zb a^2≤1:=by nlinarith
    have x3:=sq_nonneg (zb a)
    generalize zb a^2=x at *
    have g:4/za≤12733/10000:=by rw [div_le_iff₀ p0];linarith [Real.pi_gt_d4]
    have G:4/za*X≤4/za*(1-x)+2*x+18/100*(4/za)*(x*(1-x)):=by
      refine (mul_le_mul_of_nonneg_left u (by positivity)).trans_eq ?_
      field_simp;ring
    have:=mul_nonneg (sub_nonneg.2 x2) (sub_nonneg.2 g)
    have:=mul_nonneg x3 this
    have:=mul_nonneg x3 (sub_nonneg.2 x2)
    have:=mul_nonneg x3 this
    nlinarith
  calc _≤zd (∫t in Ioo (-za) za,c/r^2*(1+r^2+2*zb a*r*zc t-‖1+2*zb a*circleMap 0 r t+circleMap 0 r t^2‖)):=zi ?_
    _≤_:=oi _
    _=_:=lintegral_congr fun t=>?_
  · rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith)]
    have:=h6 x0 x1 r0 r1.le
    have P:Function.Periodic (fun t=>‖1+2*zb a*circleMap 0 r t+circleMap 0 r t^2‖) (2*za):=fun t=>by simp [periodic_circleMap 0 r t]
    have P:=P.intervalIntegral_add_eq (-za) 0
    rw [show -za+2*za=za by ring,zero_add] at P
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub,P,intervalIntegral.integral_add]
    · rw [inv_mul_le_iff₀ (by positivity)] at this
      simp only [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_cos,Real.sin_neg,Real.sin_pi,smul_eq_mul]
      have R:0<r^2:=by positivity
      rw [div_mul_eq_mul_div,le_div_iff₀ R]
      have:=mul_le_mul_of_nonneg_left this c0.le
      simp only [y]
      linarith
    all_goals exact (by fun_prop:Continuous _).intervalIntegrable _ _
  · have zr:‖circleMap 0 r t‖=r:=by simp [abs_of_pos r0]
    have re:(circleMap 0 r t).re=r*zc t:=by simp [circleMap_zero,yc]
    generalize circleMap 0 r t=z at *
    have z0:z≠0:=by rintro rfl;simp at zr;linarith
    have z1:1+z≠0:=fun h=>by
      have:=congrArg norm (eq_neg_of_add_eq_zero_right h)
      simp [zr] at this;linarith
    have z2:z-1≠0:=fun h=>by
      have:=congrArg norm (sub_eq_zero.1 h)
      simp [zr] at this;linarith
    have E1:J z-p=w*(1+z)^2/z:=by simp only [J,W];field_simp;ring
    have E2:J z-q=w*(z-1)^2/z:=by simp only [J,W];field_simp;ring
    have er:(α+β)*zb a=β-α:=by rw [e];field_simp
    have ec:((α:ℂ)+β)*zb a=β-α:=by exact_mod_cast er
    have E3:(α:ℂ)*(J z-p)⁻¹+(β:ℂ)*(J z-q)⁻¹=z/w*((α+β:ℝ)*(1+2*zb a*z+z^2))/((1+z)^2*(z-1)^2):=by
      rw [E1,E2,zM]
      field_simp
      linear_combination -2*z*ec
    have E4:w*(1-(z^2)⁻¹)=w*((1+z)*(z-1))/z^2:=by field_simp;ring
    rw [E3,E1,E2,E4,←zl (by positivity),←zl r0.le]
    congr 1
    have A:‖1+z‖^2=1+r^2+2*(r*zc t):=by rw [←re,←zr,zm,zm,zn,zn];simp;ring
    have B:‖z-1‖^2=1+r^2-2*(r*zc t):=by rw [←re,←zr,zm,zm,zn,zn];simp;ring
    have c1:c=(α+β)*‖w‖:=by simp [c,W];ring
    have z1:=norm_pos_iff.2 z1
    have z2:=norm_pos_iff.2 z2
    have w1:=norm_pos_iff.2 wn
    simp only [norm_mul,norm_div,norm_inv,norm_pow,zr,c1,ze,zo h.le]
    generalize ‖1+2*zb a*z+z^2‖=F
    trans ‖w‖/r^2*(α*‖z-1‖^2+β*‖1+z‖^2-(α+β)*F)
    · rw [A,B]
      linear_combination ‖w‖/r^2*2*r*zc t*er
    · field_simp
lemma pb {α β:ℝ} (a:0≤α) (b:0≤β) (p q:ℂ):zd (za*(913/500)*(α*β/(α+β))*‖p-q‖)≤∫⁻z:ℂ,zd (α*‖(z-p)⁻¹‖+β*‖(z-q)⁻¹‖-‖(α:ℂ)*(z-p)⁻¹+(β:ℂ)*(z-q)⁻¹‖):=by
  rcases le_total α β with h|h
  · exact pa a h p q
  · simpa only [norm_sub_rev p,mul_comm α β,add_comm α,add_comm (α*_),add_comm ((α:ℂ)*_)] using pa b h q p
section
variable {ι κ:Type*} (s:Finset ι) (ξ:ι→ℂ)
def W (w:ι→ℝ):ENNReal:=∫⁻z:ℂ,zd (∑j∈s,w j*‖(z-ξ j)⁻¹‖-‖∑j∈s,(w j:ℂ)*(z-ξ j)⁻¹‖)
lemma wn {w:ι→ℝ} (h:∀i,0≤w i) (z:ℂ):0≤∑j∈s,w j*‖(z-ξ j)⁻¹‖-‖∑j∈s,(w j:ℂ)*(z-ξ j)⁻¹‖:=
  sub_nonneg.2 ((norm_sum_le _ _).trans_eq (zp rfl fun j _=>by rw [norm_mul,ze,zo (h j)]))
lemma sm (t:Finset κ) (v:κ→ι→ℝ) (h:∀k i,0≤v k i):∑k∈t,W s ξ (v k)≤W s ξ fun i=>∑k∈t,v k i:=by
  unfold W
  rw [←lintegral_finsetSum _ fun k _=>by fun_prop]
  refine lintegral_mono fun z=>?_
  rw [←zN fun k _=>wn s ξ (h k) z]
  refine zi ?_
  simp only [zO,Finset.sum_mul,yd]
  rw [zP,zP (s:=s) (t:=t) (f:=fun i k=>(v k i:ℂ)*(z-ξ i)⁻¹)]
  exact sub_le_sub_left (norm_sum_le _ _) _
lemma wc {a b:ι→ℝ} (h:∀i∈s,a i=b i):W s ξ a=W s ξ b:=lintegral_congr fun z=>by
  rw [zp rfl fun i k=>(by rw [h i k]:a i*‖(z-ξ i)⁻¹‖=b i*‖(z-ξ i)⁻¹‖),zp rfl fun i k=>(by rw [h i k]:(a i:ℂ)*(z-ξ i)⁻¹=b i*(z-ξ i)⁻¹)]
lemma sa {a b w:ι→ℝ} (h:∀i,0≤a i) (k:∀i,0≤b i) (e:∀i,w i=a i+b i):W s ξ a+W s ξ b≤W s ξ w:=by
  have:=sm s ξ zf ![a,b] (by simp [Fin.forall_fin_two,h,k])
  simpa [Fin.sum_univ_two,←e] using this
variable [DecidableEq ι]
lemma lp (A:ι→ι→ℝ) (h:∀i j,0≤A i j):zd (za*(913/1000)*∑i∈s,∑j∈s,A i j*A j i/(A i j+A j i)*‖ξ i-ξ j‖)≤W s ξ fun i=>∑j∈s,A i j:=by
  have:=sm s ξ (s×ˢs) (fun p i=>(if i=p.1 then A p.1 p.2/2 else 0)+if i=p.2 then A p.2 p.1/2 else 0) fun k i=>by
    have:=h k.1 k.2;have:=h k.2 k.1
    split_ifs <;> positivity
  rw [wc s ξ (b:=fun i=>∑p∈s×ˢs,((if i=p.1 then A p.1 p.2/2 else 0)+if i=p.2 then A p.2 p.1/2 else 0)) fun i k=>by
    rw [zq,Finset.sum_product,Finset.sum_product_right]
    simp only [Finset.sum_ite_irrel,zQ,zF,k,if_true,←zq,add_halves]]
  rw [←Finset.sum_product',zh,zN fun k _=>by have:=h k.1 k.2;have:=h k.2 k.1;positivity]
  refine le_trans (Finset.sum_le_sum fun ⟨i,j⟩ k=>?_) this
  rw [Finset.mem_product] at k
  refine (le_of_eq ?_).trans ((pb (div_nonneg (h i j) zero_le_two) (div_nonneg (h j i) zero_le_two) (ξ i) (ξ j)).trans_eq ?_)
  · congr 1
    rw [show A i j/2*(A j i/2)/(A i j/2+A j i/2)=A i j*A j i/(A i j+A j i)/2 by rw [←add_div,div_div_eq_mul_div];ring]
    ring
  · simp only [W,add_mul,zq,zM,apply_ite ye,ite_mul,zero_mul,zR,zE,k.1,k.2,if_true]
end
def U {m:ℕ} (ξ:Fin m→ℂ):ENNReal:=∫⁻z:ℂ,zd ((∑j,‖(z-ξ j)⁻¹‖)-‖∑j,(z-ξ j)⁻¹‖)
lemma ps {n:ℕ} (m0:0<n) (ξ:Fin (n+1)→ℂ) (i:Fin (n+1)) {b:ℝ} (b0:0≤b) (b1:b≤1):zd (za*(913/500)*(b/(1+n*b)*∑j,‖ξ i-ξ (i.succAbove j)‖))+zd (1-b)*U (fun j=>ξ (i.succAbove j))≤U ξ:=by
  have M:(0:ℝ)<n:=by exact_mod_cast m0
  let A:Fin (n+1)→Fin (n+1)→ℝ:=fun k j=>if k=i then if j=i then 0 else 1/n else if j=i then b else 0
  have A0:∀k j,0≤A k j:=fun k j=>by simp only [A];split_ifs <;> positivity
  have a1:=lp zf ξ A A0
  have a2:=sa zf ξ (w:=fun _=>1) (fun k=>Finset.sum_nonneg fun j _=>A0 k j) (b:=fun k=>if k=i then 0 else 1-b) (fun k=>by split_ifs <;> linarith) fun k=>by
    rw [Fin.sum_univ_succAbove _ i]
    by_cases h:k=i
    · simp [A,h,Fin.succAbove_ne,M.ne']
    · simp [A,h,Fin.succAbove_ne]
  have a3:W zf ξ (fun _=>1)=U ξ:=by simp [W,U]
  have a4:W zf ξ (fun k=>if k=i then 0 else 1-b)=zd (1-b)*U (fun j=>ξ (i.succAbove j)):=by
    rw [W,U,←lintegral_const_mul' _ _ yf]
    refine lintegral_congr fun z=>?_
    rw [←zl (sub_nonneg.2 b1),Fin.sum_univ_succAbove _ i,Fin.sum_univ_succAbove _ i]
    simp only [if_true,Fin.succAbove_ne,if_false,←zh,zR,zero_mul,zero_add,norm_mul,ze,zo (sub_nonneg.2 b1),mul_sub]
  rw [a3,a4] at a2
  refine le_trans (add_le_add (le_trans (le_of_eq ?_) a1) le_rfl) a2
  congr 1
  simp only [Fin.sum_univ_succAbove _ i,A,if_true,Fin.succAbove_ne,if_false,mul_zero,zero_mul,zero_div,zero_add,add_zero,zQ,zh,←zq,fun j=>norm_sub_rev (ξ (i.succAbove j)) (ξ i)]
  refine zp rfl fun j _=>?_
  field_simp
  ring
lemma cs {n:ℕ} {ξ:Fin (n+1)→ℂ} (h:∑j,ξ j=0) (i:Fin (n+1)):(n+1)*‖ξ i‖≤∑j,‖ξ i-ξ (i.succAbove j)‖:=by
  refine le_trans (le_of_eq ?_) (norm_sum_le _ _)
  rw [Fin.sum_univ_succAbove _ i] at h
  rw [zO,eq_neg_of_add_eq_zero_right h]
  have:‖((n+1:ℝ):ℂ)*ξ i‖=(n+1)*‖ξ i‖:=by rw [norm_mul,ze,zo (by positivity)]
  rw [←this];congr 1;push_cast;simp;ring
lemma ra {n:ℕ} (m2:2≤n) {ξ:Fin n→ℂ} (h:∑j,ξ j=0) (i:Fin n):zd (za*(913/500)*‖ξ i‖)≤U ξ:=by
  obtain ⟨n,rfl⟩:∃k,n=k+1:=⟨n-1,by omega⟩
  refine le_trans (zi ?_) (le_self_add.trans (ps (by omega) ξ i zero_le_one le_rfl))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have:=cs h i
  rw [mul_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith
end
end A
open A
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2:=by
  intro n ξ m h i
  have:=ra m h i
  rw [mul_assoc,zl zg.le,yg (by simp [zg]) (by simp)] at this
  simpa only [one_div,U] using this
