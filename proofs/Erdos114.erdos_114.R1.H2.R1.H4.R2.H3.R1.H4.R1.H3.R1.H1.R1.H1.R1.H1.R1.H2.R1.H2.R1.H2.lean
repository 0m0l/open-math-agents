import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Golf: new short proof. Fourier series of the sampled sine, contour shift for the exterior modes, and an area bound inside the cutoff disc.

open Real renaming pi→za,circleAverage→zf,pi_pos→zg,norm_of_nonneg→zh,sin→zi,cos→zl,le_sqrt_of_sq_le→zu,sqrt_le_iff→zC,cos_neg→zJ,circleAverage_eq_circleIntegral→zP,two_pi_pos→zY
open Complex renaming exp→zb,norm_real→zj,exp_add→zk,exp_nat_mul→zm,norm_natCast→zo,conj_ofReal→zp,sq_norm→zq,normSq_apply→zr,star_def→zt,re_ofReal_mul→zw,exp_ofReal_mul_I_re→zx,ofReal_cos→zG,exp_neg→zH,ofReal_sin→zI,abs_re_le_norm→zK,re_sum→zL,re_le_norm→zN,norm_cpow_real→zO,exp_conj→zS,slitPlane→zT,slitPlane_ne_zero→zU,cpow_def_of_ne_zero→zV,polarCoord→zW,norm_exp_ofReal_mul_I→zX,ofReal_div→z4,cos→z5,ofReal_mul→z6,exp_int_mul_two_pi_mul_I→z7,sin→z8,ofReal_zero→z9,exp_zero→ya,ofReal→yb,continuous_ofReal→yc,real_smul→yd,hasSum_re→ye,ofReal_re→yf,add_re→yg,normSq→yh,normSq_pos→yi,inv_re→yj,div_natCast_re→yk,inv_def→yl,normSq_eq_norm_sq→ym,circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable→yn,norm_mul_exp_arg_mul_I→yo,log_conj→yp,mem_slitPlane_iff_arg→yq,log→yr,conj_I→ys,ofReal_exp→yt,inv_eq_conj→yu,exp_sub→yv,polarCoord_symm_apply→yw,exp_mul_I→yx,integral_comp_polarCoord_symm→yz,lintegral_comp_polarCoord_symm→yA,norm_polarCoord_symm→yB,ofReal_inj→yC,ofReal_add→yI,reCLM→yJ,reCLM_apply→yK
open Metric renaming closedBall→zc,isClosed_closedBall→zA,ball→zQ,ball_subset_closedBall→zR
open ENNReal renaming ofReal→zd,ofReal_mul→zB,ofReal_add→zZ,add_ne_top→z2,ofReal_toReal→z3,mul_eq_top→yy,ofReal_sum_of_nonneg→yD,ofReal_natCast→yE,ofReal_le_ofReal_iff→yF,ofReal_le_ofReal→yG,toReal_le_of_le_ofReal→yH,toReal_mul→yL,toReal_inv→yM,toReal_ofReal→yN
open Finset renaming sum_mul→zv,prod_mul_distrib→zy,range→zD,sum_range_succ→zE,sum_congr→zF,sum_div→zM
open Function renaming comp_apply→zz
open MeasureTheory Set Filter
namespace A
open Polynomial
noncomputable section
def S (k:ℕ) (v:ℝ):ℝ:=(∑j∈zD k,|zi ((v+j*za)/k)|)/k
lemma sp {k:ℕ} (k0:0< k):Function.Periodic (S k) za:=fun x=>by
  have K:(k:ℝ)≠0:=by positivity
  have:=(zE (fun i:ℕ=>|zi ((x+i*za)/k)|) k).symm.trans (Finset.sum_range_succ' _ _)
  rw [show (x+k*za)/k=(x+(0:ℕ)*za)/k+za by field_simp;simp,Real.sin_add_pi,abs_neg] at this
  rw [S,S]
  congr 1
  refine Eq.trans (zF rfl fun i _=>?_) (add_right_cancel this).symm
  push_cast
  ring_nf
lemma s0 {k:ℕ} (k0:0< k):0< zi (za/(2*k)):=by
  have:(1:ℝ)≤ k:=by exact_mod_cast k0
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self zg (by linarith))
lemma sf {k:ℕ} (k0:0< k) {v:ℝ} (h:v∈Icc 0 za):S k v=zl ((v-za/2)/k)/(k*zi (za/(2*k))):=by
  have K:(0:ℝ)< k:=by exact_mod_cast k0
  have s:=s0 k0
  have t:∀n≤ k,∑j∈zD n,|zi ((v+j*za)/k)| *(2*zi (za/(2*k)))=zl ((v-za/2)/k)-zl ((v-za/2)/k+n*(za/k)):=fun n hn=>by
    induction n with
    | zero=>simp
    | succ n i=>
      have N:(n:ℝ)+1≤ k:=by exact_mod_cast hn
      rw [zE,i (by omega),abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by have:=h.1;positivity) ((div_le_iff₀ K).2 (by nlinarith [h.2,zg]))),show (v-za/2)/k+n*(za/k)=(v+n*za)/k-za/(2*k) by field_simp;ring,show (v-za/2)/k+(n+1:ℕ)*(za/k)=(v+n*za)/k+za/(2*k) by push_cast;field_simp;ring,Real.cos_sub,Real.cos_add]
      ring
  have:=t k le_rfl
  rw [←zv,mul_div_cancel₀ _ K.ne',Real.cos_add_pi] at this
  rw [S,div_eq_div_iff K.ne' (by positivity)]
  linear_combination (k:ℝ)*this/2
lemma sc (k:ℕ):Continuous (S k):=by unfold S;fun_prop
lemma su {k:ℕ} (k0:0< k) (v:ℝ):S k v≤1/(k*zi (za/(2*k))):=by
  obtain ⟨u,h,e⟩:=(sp k0).exists_mem_Ico₀ zg v
  have:=s0 k0
  rw [e,sf k0 ⟨h.1,h.2.le⟩]
  gcongr
  exact Real.cos_le_one _
lemma od (k:ℕ) (n e:ℤ) (he:e=1∨e=-1):(e-2*n*k:ℂ)≠0:=fun h=>by
  have:e-2*n*k=0:=by exact_mod_cast h
  obtain ⟨j,o⟩:∃j,j=n*k:=⟨_,rfl⟩
  rw [mul_assoc,←o] at this
  omega
lemma si {k:ℕ} (k0:0< k) (n:ℤ):∫v in (0:ℝ)..Real.pi,zb (-(2*n*v*Complex.I))*S k v=2/(1-4*k^2*n^2):=by
  have K:(k:ℂ)≠0:=by exact_mod_cast k0.ne'
  have s:=(s0 k0).ne'
  set x:=za/(2*k)
  have xe:(za:ℂ)=x*(2*k):=by simp only [x];push_cast;field_simp
  have w1:=od k n 1 (by simp)
  have w2:=od k n (-1) (by simp)
  push_cast at w1 w2
  have a1:((1/k-2*n)*Complex.I:ℂ)≠0:=mul_ne_zero (by field_simp;simpa [mul_comm,mul_assoc,mul_left_comm,k0.ne'] using w1) Complex.I_ne_zero
  have a2:((-1/k-2*n)*Complex.I:ℂ)≠0:=mul_ne_zero (by field_simp;simpa [mul_comm,mul_assoc,mul_left_comm,k0.ne'] using w2) Complex.I_ne_zero
  have:∀v∈uIcc 0 za,zb (-(2*n*v*Complex.I))*S k v=(zb ((1/k-2*n)*Complex.I*v)*zb (-x*Complex.I)+zb ((-1/k-2*n)*Complex.I*v)*zb (x*Complex.I))/(2*(k*zi x)):=fun v h=>by
    rw [uIcc_of_le zg.le] at h
    rw [sf k0 h,z4,zG,z5,←zk,←zk,mul_div_assoc',mul_div_assoc',mul_add,←zk,←zk,div_div,z6]
    refine congrArg₂ (·/·) (congrArg₂ (·+·) (congrArg _ ?_) (congrArg _ ?_)) rfl <;> push_cast <;> rw [xe] <;> field_simp <;> ring
  rw [intervalIntegral.integral_congr this,intervalIntegral.integral_div,intervalIntegral.integral_add ((by fun_prop:Continuous _).intervalIntegrable _ _) ((by fun_prop:Continuous _).intervalIntegrable _ _),intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,integral_exp_mul_complex a1,integral_exp_mul_complex a2]
  have q:zb (-(n*(2*za*Complex.I)))=1:=by rw [zH,z7,inv_one]
  have q1:zb ((1/k-2*n)*Complex.I*za)=zb (-(n*(2*za*Complex.I)))*zb (x*Complex.I)^2:=by
    rw [←zm,←zk]
    congr 1
    rw [xe];push_cast;field_simp;ring
  have q2:zb ((-1/k-2*n)*Complex.I*za)=zb (-(n*(2*za*Complex.I)))*zb (-x*Complex.I)^2:=by
    rw [←zm,←zk]
    congr 1
    rw [xe];push_cast;field_simp;ring
  have r:zb (-x*Complex.I)*zb (x*Complex.I)=1:=by rw [←zk];simp
  have S:(zi x:ℂ)≠0:=by exact_mod_cast s
  rw [q1,q2,q,one_mul,one_mul]
  have s2:zb (x*Complex.I)-zb (-x*Complex.I)=2*zi x*Complex.I:=by
    rw [zI,z8]
    linear_combination (zb (x*Complex.I)-zb (-x*Complex.I))*Complex.I_sq
  generalize zb (x*Complex.I)=E at *
  generalize zb (-x*Complex.I)=E' at *
  simp only [z9,mul_zero,ya]
  have:(E^2-1)/((1/k-2*n)*Complex.I)*E'+(E'^2-1)/((-1/k-2*n)*Complex.I)*E=(E-E')*(1/((1/k-2*n)*Complex.I)-1/((-1/k-2*n)*Complex.I)):=by
    linear_combination (E/((1/k-2*n)*Complex.I)+E'/((-1/k-2*n)*Complex.I))*r
  rw [this,s2]
  obtain ⟨A,hA⟩:∃A:ℂ,A=1-2*n*k:=⟨_,rfl⟩
  rw [←hA] at w1
  rw [show (-1-2*n*k:ℂ)=A-2 by rw [hA];ring] at w2
  rw [show (1/k-2*n:ℂ)=A/k by rw [hA];field_simp,show (-1/k-2*n:ℂ)=(A-2)/k by rw [hA];field_simp;ring,show (1-4*k^2*n^2:ℂ)=-(A*(A-2)) by rw [hA];ring]
  field_simp
  ring
lemma sF {k:ℕ} (k0:0< k) (v:ℝ):HasSum (fun n:ℕ=>4/(za*(4*k^2*(n+1)^2-1))*zl (2*(n+1)*v)) (2/za-S k v):=by
  have:Fact (0< za):=⟨zg⟩
  let f:C(AddCircle za,ℂ):=⟨((sp k0).comp yb).lift,continuous_coinduced_dom.2 (yc.comp (sc k))⟩
  have c n:fourierCoeff f n=((2/(za*(1-4*k^2*n^2)):ℝ):ℂ):=by
    rw [fourierCoeff_eq_intervalIntegral f n 0,zero_add,intervalIntegral.integral_congr (g:=fun v:ℝ=>zb (-(2*n*v*Complex.I))*S k v) fun x _=>?_,si k0]
    · push_cast
      rw [yd]
      push_cast
      field_simp
    · dsimp only
      rw [fourier_coe_apply,smul_eq_mul]
      congr 2
      push_cast
      field_simp
  have z:Summable (fourierCoeff f):=by
    refine .of_norm_bounded (g:=fun n:ℤ=>(n^2:ℝ)⁻¹+if n=0 then 1 else 0) ((show Summable fun n:ℤ=>(n^2:ℝ)⁻¹ by simpa using Real.summable_one_div_int_pow.2 one_lt_two).add (hasSum_ite_eq 0 1).summable) fun n=>?_
    rw [c,zj,Real.norm_eq_abs,abs_div,abs_two,abs_mul,abs_of_pos zg]
    have p:=Real.two_le_pi
    split_ifs with h
    · subst h
      simp
      exact (div_le_one₀ zg).2 p
    · have n1:(1:ℝ)≤ n^2:=by exact_mod_cast Int.one_le_abs (pow_ne_zero 2 h)|>.trans_eq (abs_of_nonneg (sq_nonneg n))
      have k1:(1:ℝ)≤ k^2:=by exact_mod_cast Nat.one_le_pow _ _ k0
      have:(n^2:ℝ)≤|1-4*k^2*(n:ℝ)^2|:=by
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        nlinarith
      have a:(0:ℝ)< n^2:=by linarith
      rw [add_zero,inv_eq_one_div,div_le_div_iff₀ (mul_pos zg (a.trans_le this)) a]
      nlinarith
  have:=(has_pointwise_sum_fourier_series_of_summable z (v:AddCircle za)).nat_add_neg
  have:=(hasSum_nat_add_iff' 1).2 (ye this)
  have a:∀X,∀Y:ℕ→ℝ,X=2/za-S k v→(∀n,Y n=4/(za*(4*k^2*(n+1)^2-1))*zl (2*(n+1)*v))→ HasSum Y X→ HasSum (fun n:ℕ=>4/(za*(4*k^2*(n+1)^2-1))*zl (2*(n+1)*v)) (2/za-S k v):=fun X Y h i j=>by rwa [h,funext i] at j
  refine a _ _ ?_ (fun n=>?_) this.neg
  · simp [c]
    exact yf _
  · have p:=Real.pi_ne_zero
    simp only [c,fourier_coe_apply,smul_eq_mul]
    rw [show 2*(za:ℂ)*Complex.I*((n+1:ℕ):ℤ)*v/za=(2*(n+1)*v:ℝ)*Complex.I by push_cast;field_simp,show 2*(za:ℂ)*Complex.I*(-((n+1:ℕ):ℤ):ℤ)*v/za=(-(2*(n+1)*v):ℝ)*Complex.I by push_cast;field_simp,yg,zw,zw,zx,zx,zJ]
    push_cast
    rw [neg_sq,show (1:ℝ)-4*k^2*(n+1)^2=-(4*k^2*(n+1)^2-1) by ring,mul_neg,div_neg]
    ring
lemma s1 {k:ℕ} (k0:0< k):S k 0=zl (za/(2*k))/(k*zi (za/(2*k))):=by
  rw [sf k0 ⟨le_rfl,zg.le⟩,←zJ]
  ring_nf
lemma pr {z:ℂ} (h:‖z‖≤1) {d:ℝ} (d0:0≤ d) (d1:d<1):‖1-z‖^2≤2*Real.exp (-((1-d)^2/(1+d^2)^2)*z.re)*‖1-d*z‖^2:=by
  have a:‖1-z‖^2=1-2*z.re+‖z‖^2:=by
    simp only [zq,zr];simp;ring
  have b:‖1-d*z‖^2=1-2*d*z.re+d^2*‖z‖^2:=by
    simp only [zq,zr];simp;ring
  have e:=Real.add_one_le_exp (-((1-d)^2/(1+d^2)^2)*z.re)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e zero_le_two) (sq_nonneg _))
  have w:0≤‖1-d*z‖^2:=sq_nonneg _
  rw [b] at w
  rw [a,b]
  have c:=abs_le.1 ((zK z).trans h)
  have s:‖z‖^2≤1:=by nlinarith [norm_nonneg z]
  generalize ‖z‖^2=t at *
  generalize z.re=x at *
  have D:0<1+d^2-2*d*x:=by nlinarith [mul_nonneg d0 (sub_nonneg.2 c.2)]
  have k1:(1-2*x+t)*(1+d^2-2*d*x)≤(2-2*x)*(1-2*d*x+d^2*t):=by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 d1.le) (by nlinarith [mul_nonneg d0 (sub_nonneg.2 c.2)]:0≤1+d-2*d*x)) (sub_nonneg.2 s)]
  have k2:1-x≤(-((1-d)^2/(1+d^2)^2)*x+1)*(1+d^2-2*d*x):=by
    have:(-((1-d)^2/(1+d^2)^2)*x+1)*(1+d^2-2*d*x)-(1-x)=d^2*((1+d^2-2*d*x)/(1+d^2))+2*d*(1-d)^2*x^2/(1+d^2)^2:=by
      field_simp
      ring
    have:0≤ d^2*((1+d^2-2*d*x)/(1+d^2))+2*d*(1-d)^2*x^2/(1+d^2)^2:=by positivity
    linarith
  refine le_of_mul_le_mul_right (k1.trans ?_) D
  nlinarith [mul_le_mul_of_nonneg_right k2 w]
def A {m:ℕ} (ξ:Fin m→ℂ) (t:ℂ):ℂ:=(∑j,(1-ξ j*t)⁻¹)/m
def P {m:ℕ} (ξ:Fin m→ℂ) (t:ℂ):ℂ:=∏j,(1-ξ j*t)
section
variable {m:ℕ} {ξ:Fin m→ℂ}
lemma pp (o:∑j,ξ j=0) (h:∀j,‖ξ j‖≤1) {u:ℂ} (hu:‖u‖≤1) {d:ℝ} (d0:0≤ d) (d1:d<1):‖P ξ u‖^2≤2^m*‖P ξ (d*u)‖^2:=by
  simp only [P,norm_prod,←Finset.prod_pow]
  have:=Finset.prod_le_prod (s:=Finset.univ) (fun j _=>sq_nonneg ‖1-ξ j*u‖) fun j _=>pr (z:=ξ j*u) (by rw [norm_mul];exact mul_le_one₀ (h j) (norm_nonneg _) hu) d0 d1
  refine this.trans_eq ?_
  rw [zy,zy,←Real.exp_sum,←Finset.mul_sum,←zL,←zv,o]
  simp only [mul_left_comm (d:ℂ)]
  simp
lemma ah (m0:0< m) (h:∀j,‖ξ j‖≤1) {t:ℂ} (ht:‖t‖<1):1/2≤(A ξ t).re:=by
  have k j:1/2≤((1-ξ j*t)⁻¹).re:=by
    have:‖ξ j*t‖<1:=by rw [norm_mul];nlinarith [h j,norm_nonneg t,norm_nonneg (ξ j)]
    generalize ξ j*t=z at *
    have a:0< yh (1-z):=yi.2 (sub_ne_zero.2 fun e=>by simp [←e] at this)
    have b:‖z‖^2<1:=by nlinarith [norm_nonneg z]
    rw [yj,div_le_div_iff₀ two_pos a]
    rw [zq] at b
    simp only [zr] at *
    simp at *
    nlinarith
  have M:(0:ℝ)< m:=by exact_mod_cast m0
  rw [A,yk,zL,le_div_iff₀ M]
  refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ _ fun j _=>k j)
  simp
  linarith
lemma ac (o:∑j,ξ j=0) {b:ℝ} (b0:0≤ b) (b1:b<1) {t:ℂ} (h:∀j,‖ξ j*t‖≤ b):‖A ξ t‖≤1/(1-b^2):=by
  have c:0<1-b^2:=by nlinarith
  have k j:‖(1-ξ j*t)⁻¹-ξ j*t/(1-b^2:ℝ)‖≤1/(1-b^2):=by
    have:=h j
    generalize ξ j*t=z at *
    have n0:1-z≠0:=sub_ne_zero.2 fun e=>by simp [←e] at this;linarith
    rw [show (1-z)⁻¹-z/(1-b^2:ℝ)=((1-b^2:ℝ)-z*(1-z))/((1-z)*(1-b^2:ℝ)) by
      have:((1-b^2:ℝ):ℂ)≠0:=by exact_mod_cast c.ne'
      field_simp,norm_div,norm_mul,zj,zh c.le,div_le_div_iff₀ (mul_pos (norm_pos_iff.2 n0) c) c,one_mul]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 ?_) c.le
    have:‖z‖^2≤1-(1-b^2):=by rw [sub_sub_cancel];gcongr
    generalize 1-b^2=B at *
    simp only [zq,zr] at this ⊢
    simp at this ⊢
    nlinarith [mul_nonneg (sq_nonneg z.im) c.le,mul_nonneg (sub_nonneg.2 this) (by nlinarith [sq_nonneg (1-z.re),sq_nonneg z.im]:0≤1-2*z.re+B+(z.re*z.re+z.im*z.im))]
  rcases m.eq_zero_or_pos with e|m0
  · subst e
    simp [A,c.le]
  have M:(0:ℝ)< m:=by exact_mod_cast m0
  have e:A ξ t=(∑j,((1-ξ j*t)⁻¹-ξ j*t/(1-b^2:ℝ)))/m:=by
    rw [Finset.sum_sub_distrib,←zM,←zv,o]
    simp [A]
  rw [e,norm_div,zo,div_le_iff₀ M]
  refine (norm_sum_le_of_le _ fun j _=>k j).trans_eq ?_
  simp
  ring
end
section
variable {m:ℕ} {ξ:Fin m→ℂ}
lemma an (h:∀j,‖ξ j‖≤1) {t:ℂ} (ht:‖t‖<1) (j):1-ξ j*t≠0:=sub_ne_zero.2 fun e=>by
  have:=congrArg norm e
  rw [norm_one,norm_mul] at this
  nlinarith [h j,norm_nonneg t,norm_nonneg (ξ j)]
lemma ad (h:∀j,‖ξ j‖≤1) {t:ℂ} (ht:‖t‖<1):DifferentiableAt ℂ (A ξ) t:=.div_const (.fun_sum fun j _=>(by fun_prop:DifferentiableAt ℂ (fun t=>1-ξ j*t) t).fun_inv (an h ht j)) _
lemma pd:Differentiable ℂ (P ξ):=fun t=>.fun_finsetProd fun j _=>by fun_prop
lemma p0 (h:∀j,‖ξ j‖≤1) {t:ℂ} (ht:‖t‖<1):P ξ t≠0:=Finset.prod_ne_zero_iff.2 fun j _=>an h ht j
lemma aj (t:ℂ):star (A ξ t)=A (star ξ) (star t):=by simp [A]
lemma pj (t:ℂ):star (P ξ t)=P (star ξ) (star t):=by simp [P]
def K (ξ:Fin m→ℂ) (k n:ℕ) (r:ℝ) (w:ℂ):ℂ:=(w^(2*(m+k)*n))⁻¹*(A ξ (r*w)⁻¹^((n*k+1/2:ℝ):ℂ)*A (star ξ) (w/r)^((1/2-n*k:ℝ):ℂ)*(P (star ξ) (w/r)/P ξ (r*w)⁻¹)^n)
lemma kb (m0:0< m) (o:∑j,ξ j=0) (h:∀j,‖ξ j‖≤1) {k n:ℕ} (n0:0< n) (k0:0< k) {c r B:ℝ} (c0:0< c) (c1:c<1) (hr:1< c*r) (hB:1/(1-(1/(c*r^2))^2)≤ B) (B2:B≤2) {w:ℂ} (hw:‖w‖=c*r):‖K ξ k n r w‖≤((2*B)^k*√2^m/(c*r)^(2*(m+k)))^n:=by
  have r1:1< r:=by nlinarith
  have r0:=one_pos.trans r1
  have q1:‖w/r‖=c:=by rw [norm_div,hw,zj,zh r0.le];field_simp
  have q2:‖((r:ℂ)*w)⁻¹‖=1/(c*r^2):=by rw [norm_inv,norm_mul,hw,zj,zh r0.le];field_simp
  have d1:1/(c*r^2)<1:=by rw [div_lt_one (by positivity)];nlinarith
  have hs:∀j,‖star ξ j‖≤1:=fun j=>by simpa using h j
  have a1:=ac o (by positivity) d1 (t:=((r:ℂ)*w)⁻¹) fun j=>by
    rw [norm_mul,q2]
    exact mul_le_of_le_one_left (by positivity) (h j)
  have a2:=(ah m0 hs (q1.trans_lt c1)).trans (zN _)
  have a3:=(ah m0 h (q2.trans_lt d1)).trans (zN _)
  have p2:=norm_pos_iff.2 (p0 h (q2.trans_lt d1))
  have p1:‖P (star ξ) (w/r)‖≤√2^m*‖P ξ (r*w)⁻¹‖:=by
    have e:((r:ℂ)*w)⁻¹=(1/(c*r)^2:ℝ)*star (w/r):=by
      rw [yl,ym,norm_mul,hw,zj,zh r0.le]
      simp
      field_simp
    have:=pp o h (u:=star (w/r)) (by rw [norm_star,q1];exact c1.le) (d:=1/(c*r)^2) (by positivity) (by rw [div_lt_one (by positivity)];nlinarith)
    rw [←e,←norm_star,pj,star_star] at this
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (this.trans_eq ?_)
    rw [mul_pow,←pow_mul,mul_comm m,pow_mul,Real.sq_sqrt zero_le_two]
  have nk:(1:ℝ)≤ n*k:=by exact_mod_cast Nat.mul_pos n0 k0
  have B0:0< B:=by linarith [a3.trans a1]
  have u:‖A ξ (r*w)⁻¹‖^(n*k+1/2:ℝ)*‖A (star ξ) (w/r)‖^(1/2-n*k:ℝ)≤((2*B)^k)^n:=calc
    _≤ B^(n*k+1/2:ℝ)*(1/2)^(1/2-n*k:ℝ):=mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (a1.trans hB) (by positivity)) (Real.rpow_le_rpow_of_nonpos (by norm_num) a2 (by linarith)) (by positivity) (by positivity)
    _=B^(n*k:ℝ)*B^(1/2:ℝ)*(2^(n*k:ℝ)/2^(1/2:ℝ)):=by
      rw [Real.rpow_add B0,←Real.rpow_sub two_pos,one_div,Real.inv_rpow zero_le_two,←Real.rpow_neg zero_le_two,neg_sub]
    _≤ B^(n*k:ℝ)*2^(1/2:ℝ)*(2^(n*k:ℝ)/2^(1/2:ℝ)):=by gcongr
    _=_:=by
      field_simp
      rw [←Real.mul_rpow B0.le zero_le_two]
      norm_cast
      rw [pow_mul',mul_comm B]
  rw [K,norm_mul,norm_mul,norm_mul,zO,zO,norm_inv,norm_pow,norm_pow,norm_div,hw]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul u (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ p2).2 p1) n) (by positivity) (by positivity)) (by positivity)).trans_eq ?_
  rw [div_pow,mul_pow _ (√2^m),pow_mul _ _ n]
  ring
lemma ka (m0:0< m) (o:∑j,ξ j=0) (h:∀j,‖ξ j‖≤1) {k n:ℕ} (n0:0< n) (k0:0< k) {c r B:ℝ} (c0:0< c) (c1:c<1) (hr:1< c*r) (hB:1/(1-(1/(c*r^2))^2)≤ B) (B2:B≤2):‖zf (K ξ k n r) 0 1‖≤((2*B)^k*√2^m/(c*r)^(2*(m+k)))^n:=by
  have r1:1< r:=by nlinarith
  have r0:=one_pos.trans r1
  have hs:∀j,‖star ξ j‖≤1:=fun j=>by simpa using h j
  have e:zf (K ξ k n r) 0 1=zf (K ξ k n r) 0 (c*r):=by
    rw [zP one_ne_zero,zP (by positivity)]
    congr 1
    have D:∀w∈zc (0:ℂ) (c*r)\zQ 0 1,DifferentiableAt ℂ (K ξ k n r) w:=fun w hw=>by
      have h1:‖w‖≤ c*r:=by simpa using hw.1
      have h2:1≤‖w‖:=by simpa using hw.2
      have w0:w≠0:=norm_pos_iff.1 (one_pos.trans_le h2)
      have rc:(r:ℂ)≠0:=by exact_mod_cast r0.ne'
      have q1:‖w/r‖<1:=by
        rw [norm_div,zj,zh r0.le,div_lt_one r0]
        nlinarith
      have q2:‖((r:ℂ)*w)⁻¹‖<1:=by
        rw [norm_inv,norm_mul,zj,zh r0.le]
        exact inv_lt_one_of_one_lt₀ (by nlinarith)
      have i1:DifferentiableAt ℂ (fun w:ℂ=>((r:ℂ)*w)⁻¹) w:=.fun_inv (by fun_prop) (mul_ne_zero rc w0)
      have i2:DifferentiableAt ℂ (fun w:ℂ=>w/r) w:=by fun_prop
      have j1:DifferentiableAt ℂ (fun w:ℂ=>A ξ (r*w)⁻¹) w:=DifferentiableAt.comp (g:=A ξ) (f:=fun w:ℂ=>(r*w)⁻¹) w (ad h q2) i1
      have j2:DifferentiableAt ℂ (fun w:ℂ=>A (star ξ) (w/r)) w:=DifferentiableAt.comp (g:=A (star ξ)) (f:=fun w:ℂ=>w/r) w (ad hs q1) i2
      have j3:DifferentiableAt ℂ (fun w:ℂ=>P ξ (r*w)⁻¹) w:=pd.differentiableAt.comp w i1
      have j4:DifferentiableAt ℂ (fun w:ℂ=>P (star ξ) (w/r)) w:=pd.differentiableAt.comp w i2
      refine .mul (.fun_inv (by fun_prop) (pow_ne_zero _ w0)) (.mul (.mul (.cpow_const j1 (.inl ?_)) (.cpow_const j2 (.inl ?_))) (.fun_pow (.fun_div j4 j3 (p0 h q2)) _))
      · exact one_half_pos.trans_le (ah m0 h q2)
      · exact one_half_pos.trans_le (ah m0 hs q1)
    exact (yn one_pos hr.le countable_empty (fun w hw=>(D w hw).continuousAt.continuousWithinAt) fun w hw=>D w ⟨zR hw.1.1,fun a=>hw.1.2 (zR a)⟩).symm
  rw [e,zf,norm_smul]
  have:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*za) (f:=fun θ=>K ξ k n r (circleMap 0 (c*r) θ)) fun θ _=>kb m0 o h n0 k0 c0 c1 hr hB B2 (w:=circleMap 0 (c*r) θ) (by simp [abs_of_pos c0,abs_of_pos r0])
  have p:=zg
  rw [sub_zero,abs_of_pos (by positivity)] at this
  rw [norm_inv,zh (by positivity),inv_mul_le_iff₀ (by positivity)]
  linarith
lemma ea {x:ℂ} (h:x≠0):zb ((2*x.arg:ℝ)*Complex.I)=x/star x:=by
  have t:=yo x
  have s:star x=‖x‖*zb (-(x.arg*Complex.I)):=calc
    _=star (‖x‖*zb (x.arg*Complex.I)):=by rw [t]
    _=_:=by
      rw [star_mul',zt,zp,←zS]
      simp
  rw [eq_div_iff (star_ne_zero.2 h),s,mul_left_comm,←zk,show ((2*x.arg:ℝ):ℂ)*Complex.I+-(x.arg*Complex.I)=x.arg*Complex.I by push_cast;ring]
  exact t
lemma ee {a:ℂ} (h:a∈zT) (N:ℕ):a^((N+1/2:ℝ):ℂ)*(star a)^((1/2-N:ℝ):ℂ)=‖a‖*(a/star a)^N:=by
  have h0:=zU h
  rw [←ea h0,zV h0,zV (star_ne_zero.2 h0),←zk,←zm,zt,yp _ (yq.1 h).1]
  have:yr a=(Real.log ‖a‖:ℝ)+a.arg*Complex.I:=rfl
  rw [this,map_add,map_mul,ys,zp,zp]
  nth_rw 3 [←Real.exp_log (norm_pos_iff.2 h0)]
  rw [yt,←zk]
  congr 1
  push_cast
  ring
lemma km (m0:0< m) (h:∀j,‖ξ j‖≤1) {k n:ℕ} {r:ℝ} (r1:1< r) {w:ℂ} (hw:‖w‖=1) {z Q q:ℂ} (hz:z=r*w) (hQ:Q=m/z*A ξ z⁻¹) (hq:q=z^m*P ξ z⁻¹):‖Q‖*zb ((2*n*(k*Q.arg-q.arg):ℝ)*Complex.I)=m/r*K ξ k n r w:=by
  have r0:=one_pos.trans r1
  have rc:(r:ℂ)≠0:=by exact_mod_cast r0.ne'
  have mc:(m:ℂ)≠0:=by exact_mod_cast m0.ne'
  have w0:w≠0:=norm_pos_iff.1 (by simp [hw])
  have ws:star w=w⁻¹:=(yu hw).symm
  have zn:‖z⁻¹‖<1:=by
    rw [hz,norm_inv,norm_mul,hw,zj,zh r0.le,mul_one]
    exact inv_lt_one_of_one_lt₀ r1
  have zs:star z⁻¹=w/r:=by
    rw [hz,star_inv₀,star_mul',ws,zt,zp]
    field_simp
  have aS:A ξ z⁻¹∈zT:=.inl (one_half_pos.trans_le (ah m0 h zn))
  have a0:=zU aS
  have p0:=p0 h zn
  have z0:z≠0:=by rw [hz];exact mul_ne_zero rc w0
  have Q0:Q≠0:=by rw [hQ];exact mul_ne_zero (div_ne_zero mc z0) a0
  have q0:q≠0:=by rw [hq];exact mul_ne_zero (pow_ne_zero _ z0) p0
  have e1:zb ((2*n*(k*Q.arg-q.arg):ℝ)*Complex.I)=((Q/star Q)^k/(q/star q))^n:=by
    rw [←ea Q0,←ea q0,←zm,←yv,←zm]
    congr 1
    push_cast
    ring
  have e2:=ee aS (n*k)
  rw [aj,zs] at e2
  push_cast at e2
  rw [e1,K,←hz]
  push_cast
  rw [e2,←zs,←aj,←pj]
  have:‖Q‖=m/r*‖A ξ z⁻¹‖:=by
    rw [hQ,norm_mul,norm_div,hz,norm_mul,hw,zj,zh r0.le,mul_one,zo]
  have X:(Q/star Q)^k/(q/star q)=(w^(2*(m+k)))⁻¹*((A ξ z⁻¹/star (A ξ z⁻¹))^k*(star (P ξ z⁻¹)/P ξ z⁻¹)):=by
    rw [hQ,hq]
    simp only [star_mul',star_div₀,star_pow,star_natCast]
    have:=star_ne_zero.2 a0
    have:=star_ne_zero.2 p0
    have t:star z=r*w⁻¹:=by rw [hz,star_mul',ws,zt,zp]
    generalize A ξ z⁻¹=a at *
    generalize P ξ z⁻¹=b at *
    generalize star a=a' at *
    generalize star b=b' at *
    rw [t,hz]
    simp only [div_pow,mul_pow,inv_pow]
    field_simp
    ring
  rw [this,X,mul_pow,mul_pow,inv_pow,←pow_mul,←pow_mul,mul_comm k n]
  push_cast
  ring
end
lemma ca (f:ℂ→ℂ) (r:ℝ):∫θ in Ioo (-za) za,f (circleMap 0 r θ)=(2*za)•zf f 0 r:=by
  have p:=zg
  have:=((periodic_circleMap 0 r).comp f).intervalIntegral_add_eq 0 (-za)
  rw [show -za+2*za=za by ring,zero_add] at this
  rw [zf,smul_inv_smul₀ (by positivity)]
  refine .trans ?_ this.symm
  rw [intervalIntegral.integral_of_le (by linarith),integral_Ioc_eq_integral_Ioo]
  rfl
lemma po {f:ℂ→ℂ} (m:Measurable f) {a T C:ℝ} (a0:0< a) (aT:a≤ T) (b:∀z,a<‖z‖→‖f z‖≤ C):IntegrableOn f {z|a<‖z‖∧‖z‖≤ T}∧IntervalIntegrable (fun r:ℝ=>(2*za*r)•zf f 0 r) volume a T∧∫z in {z|a<‖z‖∧‖z‖≤ T},f z=∫r in a..T,(2*za*r)•zf f 0 r:=by
  have p:=zg
  have o:MeasurableSet {z:ℂ|a<‖z‖∧‖z‖≤ T}:=(measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have C0:0≤ C:=(norm_nonneg _).trans (b (2*a:ℝ) (by rw [zj,zh (by positivity)];linarith))
  have e (x:ℝ×ℝ):zW.symm x=circleMap 0 x.1 x.2:=by rw [yw,circleMap_zero,yx,zG,zI]
  have M:Measurable fun x:ℝ×ℝ=>circleMap 0 x.1 x.2:=by unfold circleMap;fun_prop
  have I:IntegrableOn (fun x:ℝ×ℝ=>x.1•f (circleMap 0 x.1 x.2)) (Ioc a T ×ˢ Ioo (-za) za) (volume.prod volume):=by
    refine Measure.integrableOn_of_bounded (M:=T*C) (by rw [Measure.prod_prod];simp [yy]) (measurable_fst.smul (m.comp M)).aestronglyMeasurable ((ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioo)).2 (.of_forall fun x h=>?_))
    have r0:=a0.trans h.1.1
    rw [norm_smul,zh r0.le]
    exact mul_le_mul h.1.2 (b _ (by simpa [abs_of_pos r0] using h.1.1)) (norm_nonneg _) (r0.le.trans h.1.2)
  have q (r:ℝ):∫θ in Ioo (-za) za,r•f (circleMap 0 r θ)=(2*za*r)•zf f 0 r:=by
    rw [integral_smul,ca,smul_smul,mul_comm r]
  refine ⟨?_,?_,?_⟩
  · refine Measure.integrableOn_of_bounded (M:=C) ((measure_mono (t:=zc 0 T) fun z h=>by simpa using h.2).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne m.aestronglyMeasurable ((ae_restrict_iff' o).2 (.of_forall fun z h=>b z h.1))
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le aT]
    rw [IntegrableOn,←Measure.prod_restrict] at I
    have:=I.integral_prod_left
    simp only [q] at this
    exact this
  · rw [←integral_indicator o,←yz,intervalIntegral.integral_of_le aT]
    simp only [←q]
    rw [←setIntegral_prod _ I,←integral_indicator polarCoord.open_target.measurableSet,←integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    congr 1 with x
    simp only [indicator,e,polarCoord_target,mem_prod,mem_Ioi,mem_ofPred_eq,norm_circleMap_zero,mem_Ioc]
    by_cases h:0< x.1
    · rw [abs_of_pos h]
      by_cases h1:x.2∈Ioo (-za) za <;> by_cases h2:a< x.1∧x.1≤ T <;> simp [h,h1,h2]
    · have:¬a< x.1:=by linarith
      simp [h,this]
section
variable {m:ℕ} {ξ:Fin m→ℂ} {q:ℂ[X]}
lemma qf (mo:q.Monic) (h:(List.ofFn ξ:Multiset ℂ)=q.roots) {z:ℂ} (z0:z≠0):q.eval z=z^m*P ξ z⁻¹:=by
  rw [(IsAlgClosed.splits q).eval_eq_prod_roots_of_monic mo,←h]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,zz,P]
  rw [show z^m=∏_j:Fin m,z by simp,←zy]
  refine Finset.prod_congr rfl fun j _=>?_
  field_simp
lemma lq (h:(List.ofFn ξ:Multiset ℂ)=q.roots) (m0:0< m) {z:ℂ} (z0:z≠0) (hz:q.eval z≠0):q.derivative.eval z/q.eval z=m/z*A ξ z⁻¹:=by
  rw [(IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero hz,←h]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.sum_coe,List.sum_ofFn,zz]
  have:(m:ℂ)≠0:=by exact_mod_cast m0.ne'
  rw [A,div_mul_div_comm,mul_comm z,mul_div_mul_left _ _ this,zM]
  refine zF rfl fun j _=>?_
  rw [one_div,div_eq_mul_inv,←mul_inv]
  congr 1
  field_simp
end
lemma i0 {T:ℝ} (T0:0< T):∫⁻z in zc (0:ℂ) T,zd ‖z‖⁻¹=zd (2*za*T):=by
  rw [←lintegral_indicator zA.measurableSet,←yA]
  have e:∀p∈polarCoord.target,zd p.1•(zc (0:ℂ) T).indicator (fun z=>zd ‖z‖⁻¹) (zW.symm p)=(Iic T ×ˢ univ).indicator 1 p:=fun p h=>by
    have p1:0< p.1:=h.1
    by_cases a:p.1≤ T
    · rw [indicator_of_mem (by simpa [abs_of_pos p1] using a),indicator_of_mem (show p∈Iic T ×ˢ univ from ⟨a,trivial⟩),yB,abs_of_pos p1,smul_eq_mul,←zB p1.le,mul_inv_cancel₀ p1.ne']
      simp
    · rw [indicator_of_notMem (by simpa [abs_of_pos p1] using a),indicator_of_notMem fun k=>a k.1,smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet e,lintegral_indicator_one (measurableSet_Iic.prod .univ),Measure.restrict_apply (measurableSet_Iic.prod .univ),polarCoord_target,prod_inter_prod,univ_inter,Iic_inter_Ioi,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioo,←zB (by linarith)]
  ring_nf
lemma iv (ξ:ℂ) {T:ℝ} (T0:0< T):∫⁻z in zc 0 T,zd ‖z-ξ‖⁻¹≤ zd (2*za*T):=by
  set A:=zc (0:ℂ) T
  set B:=zc ξ T
  have a:MeasurableSet A:=zA.measurableSet
  have b:MeasurableSet B:=zA.measurableSet
  have v:volume (A\B)=volume (B\A):=measure_sdiff_symm a.nullMeasurableSet b.nullMeasurableSet (by simp [A,B]) (measure_inter_lt_top_of_left_ne_top (isCompact_closedBall _ _).measure_lt_top.ne).ne
  calc _=(∫⁻z in A∩B,zd ‖z-ξ‖⁻¹)+∫⁻z in A\B,zd ‖z-ξ‖⁻¹:=(lintegral_inter_add_sdiff _ A b).symm
    _≤(∫⁻z in B∩A,zd ‖z-ξ‖⁻¹)+∫⁻z in B\A,zd ‖z-ξ‖⁻¹:=by
      rw [inter_comm]
      gcongr 1
      refine (setLIntegral_mono' (g:=fun _=>zd T⁻¹) (a.diff b) fun z h=>?_).trans ?_
      · have:T<‖z-ξ‖:=by simpa [B,dist_eq_norm] using h.2
        gcongr
      · rw [setLIntegral_const,v,←setLIntegral_const]
        refine lintegral_mono_ae ((ae_restrict_iff' (b.diff a)).2 (((countable_singleton ξ).ae_notMem _).mono fun z k h=>?_))
        have:‖z-ξ‖≤ T:=by simpa [B,dist_eq_norm] using h.1
        have:=norm_pos_iff.2 (sub_ne_zero.2 k)
        gcongr
    _=∫⁻z in B,zd ‖z-ξ‖⁻¹:=lintegral_inter_add_sdiff _ B a
    _=_:=by
      rw [←i0 T0,←lintegral_indicator b,←lintegral_indicator a,←lintegral_add_right_eq_self _ ξ]
      congr 1 with z
      simp [indicator,A,B]
lemma ld {q:ℂ[X]} {m:ℕ} {ξ:Fin m→ℂ} (h:(List.ofFn ξ:Multiset ℂ)=q.roots) {z:ℂ} (hz:q.eval z≠0):q.derivative.eval z/q.eval z=∑j,1/(z-ξ j):=by
  rw [(IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero hz,←h]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.sum_coe,List.sum_ofFn,zz]
def L (q:ℂ[X]) (z:ℂ):ℂ:=q.derivative.eval z/q.eval z
def M (q:ℂ[X]) (k n:ℕ) (z:ℂ):ℂ:=‖L q z‖*zb ((2*n*(k*(L q z).arg-(q.eval z).arg):ℝ)*Complex.I)
section
variable {m:ℕ} {ξ:Fin m→ℂ} {q:ℂ[X]}
lemma cm (r:ℝ) (θ:ℝ):circleMap 0 r θ=r*circleMap 0 1 θ:=by simp [circleMap]
lemma ze (m0:0< m) (h:∀j,‖ξ j‖≤1) {z:ℂ} (hz:1<‖z‖):P ξ z⁻¹≠0∧z≠0:=⟨p0 h (by rw [norm_inv];exact inv_lt_one_of_one_lt₀ hz),norm_pos_iff.1 (one_pos.trans hz)⟩
lemma Lq (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) (h:∀j,‖ξ j‖≤1) {z:ℂ} (hz:1<‖z‖):L q z=m/z*A ξ z⁻¹:=lq R m0 (ze m0 h hz).2 (by rw [qf mo R (ze m0 h hz).2];exact mul_ne_zero (pow_ne_zero _ (ze m0 h hz).2) (ze m0 h hz).1)
lemma Mm (k n):Measurable (M q k n):=by
  have:=q.continuous.measurable
  have:=q.derivative.continuous.measurable
  unfold M L
  fun_prop
lemma Mb (k n z):‖M q k n z‖=‖L q z‖:=by rw [M,norm_mul,zX,mul_one,zj,norm_norm]
lemma Lb (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) (o:∑j,ξ j=0) (h:∀j,‖ξ j‖≤1) {a:ℝ} (a1:1< a) {z:ℂ} (hz:a<‖z‖):‖L q z‖≤ m*(1/(1-(1/a)^2)):=by
  have a0:=one_pos.trans a1
  have z1:=a1.trans hz
  rw [Lq m0 mo R h z1,norm_mul,norm_div,zo]
  refine mul_le_mul (div_le_self (by positivity) z1.le) (ac o (by positivity) (by rwa [div_lt_one a0]) fun j=>?_) (norm_nonneg _) (by positivity)
  rw [norm_mul,norm_inv,←one_div]
  exact (mul_le_of_le_one_left (by positivity) (h j)).trans (one_div_le_one_div_of_le a0 hz.le)
lemma lo (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) (o:∑j,ξ j=0) (h:∀j,‖ξ j‖≤1) {a T:ℝ} (a1:1< a) (aT:a≤ T):2*za*m*(T-a)≤∫z in {z|a<‖z‖∧‖z‖≤ T},‖L q z‖:=by
  have p:=zg
  have a0:=one_pos.trans a1
  have L0:Measurable (L q):=by
    have:=q.continuous.measurable
    have:=q.derivative.continuous.measurable
    unfold L
    fun_prop
  obtain ⟨-,i,e⟩:=po (f:=fun z=>(‖L q z‖:ℂ)) (by fun_prop) a0 aT fun z hz=>by
    rw [zj,norm_norm]
    exact Lb m0 mo R o h a1 hz
  have s:(fun r:ℝ=>(2*za*r)•zf (fun z=>(‖L q z‖:ℂ)) 0 r)=fun r=>((2*za*r*zf (fun z=>‖L q z‖) 0 r:ℝ):ℂ):=by
    ext r
    rw [zf,zf,intervalIntegral.integral_ofReal]
    simp
  rw [s] at i e
  rw [integral_complex_ofReal,intervalIntegral.integral_ofReal,yC] at e
  rw [e,mul_comm _ (T-a),←smul_eq_mul (T-a),←intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on_of_le_Ioo aT (by simp) ⟨i.1.re,i.2.re⟩ fun r hr=>?_
  have r0:=a0.trans hr.1
  have hs:∀j,‖star ξ j‖≤1:=fun j=>by simpa using h j
  have d:DiffContOnCl ℂ (fun w:ℂ=>A (star ξ) (w/r)) (zQ 0 |1|):=DifferentiableOn.diffContOnCl fun w hw=>by
    have:=Metric.closure_ball_subset_closedBall hw
    have:‖w/r‖<1:=by
      rw [norm_div,zj,zh r0.le,div_lt_one r0]
      have:‖w‖≤1:=by simpa using this
      linarith [hr.1]
    exact (DifferentiableAt.comp (g:=A (star ξ)) (f:=fun w:ℂ=>w/r) w (ad hs this) (by fun_prop)).differentiableWithinAt
  have v:=d.circleAverage
  have u:zf (fun z=>‖L q z‖) 0 r=m/r*((2*za)⁻¹*∫θ in 0..2*za,‖A (star ξ) (circleMap 0 1 θ/r)‖):=by
    rw [zf,smul_eq_mul,mul_left_comm,←intervalIntegral.integral_const_mul (m/r:ℝ)]
    congr 1
    refine intervalIntegral.integral_congr fun θ _=>?_
    have z1:1<‖circleMap 0 r θ‖:=by simpa [abs_of_pos r0] using a1.trans hr.1
    rw [Lq m0 mo R h z1,norm_mul,norm_div,norm_circleMap_zero,abs_of_pos r0,zo,←norm_star (A _ _),aj]
    congr 3
    simp [circleMap,←zS,←zH]
    field_simp
  have t:1≤(2*za)⁻¹*∫θ in 0..2*za,‖A (star ξ) (circleMap 0 1 θ/r)‖:=by
    have:=congrArg norm v
    rw [zf,norm_smul,zh (by positivity),show A (star ξ) ((0:ℂ)/r)=1 by
      have:(m:ℂ)≠0:=by exact_mod_cast m0.ne'
      simp [A,this],norm_one] at this
    exact this.symm.trans_le (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm zY.le) (inv_nonneg.2 zY.le))
  rw [u]
  calc _=2*za*m*1:=(mul_one _).symm
    _≤2*za*m*_:=mul_le_mul_of_nonneg_left t (by positivity)
    _=_:=by field_simp
lemma up (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) (o:∑j,ξ j=0) (h:∀j,‖ξ j‖≤1) {k n:ℕ} (n0:0< n) (k0:0< k) {c a T B ρ:ℝ} (c0:0< c) (c1:c<1) (hr:1< c*a) (aT:a≤ T) (hB:1/(1-(1/(c*a^2))^2)≤ B) (B2:B≤2) (hρ:(2*B)^k*√2^m/(c*a)^(2*(m+k))≤ρ) (ρ1:ρ≤1):‖∫z in {z|a<‖z‖∧‖z‖≤ T},M q k n z‖≤2*za*m*(ρ*(a/(2*(m+k)-1))):=by
  have a1:1< a:=by nlinarith
  have a0:=one_pos.trans a1
  rw [(po (Mm k n) a0 aT fun z hz=>(Mb k n z).trans_le (Lb m0 mo R o h a1 hz)).2.2]
  have c2:0<1-(1/(c*a^2))^2:=by
    have x1:1/(c*a^2)<1:=by rw [div_lt_one (by positivity)];nlinarith
    have x0:0≤1/(c*a^2):=by positivity
    nlinarith
  have ρ0:0≤ρ:=le_trans (by have:=(one_div_pos.2 c2).trans_le hB;positivity) hρ
  have b (r:ℝ) (r1:r∈Ioc a T):‖(2*za*r)•zf (M q k n) 0 r‖≤2*za*m*ρ*a^(2*(m+k))*r^(-(2*(m+k):ℕ):ℤ):=by
    have r0:=a0.trans r1.1
    have e:zf (M q k n) 0 r=(m/r:ℂ)*zf (K ξ k n r) 0 1:=by
      rw [zf,zf,mul_smul_comm,←intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun θ _=>?_
      have w1:‖circleMap 0 1 θ‖=1:=by simp
      have z1:1<‖circleMap 0 r θ‖:=by simpa [abs_of_pos r0] using a1.trans r1.1
      exact km m0 h (a1.trans r1.1) w1 (cm r θ) (Lq m0 mo R h z1) (qf mo R (ze m0 h z1).2)
    have B0:0< B:=(one_div_pos.2 c2).trans_le hB
    have x:=ka m0 o h n0 k0 c0 c1 (hr.trans (mul_lt_mul_of_pos_left r1.1 c0)) ((one_div_le_one_div_of_le c2 (sub_le_sub_left (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0.le r1.1.le 2) c0.le)) 2) _)).trans hB) B2 (r:=r)
    have y:(2*B)^k*√2^m/(c*r)^(2*(m+k))≤ρ*(a^(2*(m+k))*r^(-(2*(m+k):ℕ):ℤ)):=by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hρ (by positivity))
      rw [zpow_neg,zpow_natCast,mul_pow c r,mul_pow c a]
      field_simp
    have y1:a^(2*(m+k))*r^(-(2*(m+k):ℕ):ℤ)≤1:=by
      rw [zpow_neg,zpow_natCast,←div_eq_mul_inv]
      exact div_le_one_of_le₀ (pow_le_pow_left₀ a0.le r1.1.le _) (by positivity)
    have y2:=x.trans ((pow_le_of_le_one (by positivity) (y.trans (mul_le_one₀ ρ1 (by positivity) y1)) n0.ne').trans y)
    rw [e,norm_smul,zh (by positivity),norm_mul,norm_div,zo,zj,zh r0.le]
    calc _=2*za*m*‖zf (K ξ k n r) 0 1‖:=by field_simp
      _≤_:=(mul_le_mul_of_nonneg_left y2 (by positivity)).trans_eq (by ring)
  have z:(0:ℝ)∉uIcc a T:=fun h=>by rw [uIcc_of_le aT] at h;linarith [h.1]
  refine (intervalIntegral.norm_integral_le_of_norm_le aT (.of_forall fun r h=>b r h) ((intervalIntegral.intervalIntegrable_zpow (.inr z)).const_mul _)).trans ?_
  have N:(4:ℝ)≤2*(m+k):=by
    have:(1:ℝ)≤ m:=by exact_mod_cast m0
    have:(1:ℝ)≤ k:=by exact_mod_cast k0
    linarith
  rw [intervalIntegral.integral_const_mul,integral_zpow (.inr ⟨by omega,z⟩),mul_assoc (2*za*m),mul_assoc (2*za*m),mul_assoc ρ]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ρ0) (by positivity)
  have w:=zpow_nonneg (a0.le.trans aT) (-(2*(m+k):ℕ)+1:ℤ)
  rw [zpow_add₀ a0.ne',zpow_neg a,zpow_natCast,zpow_one]
  generalize T^(-(2*(m+k):ℕ)+1:ℤ)=X at *
  push_cast
  rw [show (-(2*(m+k:ℝ))+1)=-(2*(m+k)-1) by ring,div_neg,←neg_div,mul_div_assoc',div_le_div_iff_of_pos_right (by linarith)]
  have:0< a^(2*(m+k)):=by positivity
  have:a^(2*(m+k))*((a^(2*(m+k)))⁻¹*a)=a:=by field_simp
  nlinarith
end
def V (q:ℂ[X]) (k:ℕ) (ψ:ℝ) (z:ℂ):ℝ:=ψ-(q.eval z).arg+k*(L q z).arg
def G {m:ℕ} (ξ:Fin m→ℂ) (z:ℂ):ℝ:=(∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖
section
variable {m:ℕ} {ξ:Fin m→ℂ} {q:ℂ[X]}
lemma mL:Measurable (L q)∧∀k ψ,Measurable (V q k ψ):=by
  have:=q.continuous.measurable
  have:=q.derivative.continuous.measurable
  constructor
  · unfold L
    fun_prop
  · unfold V L
    fun_prop
lemma eg (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) {T:ℝ} (T0:0< T):(∫⁻z in zc 0 T,zd (G ξ z))+(∫⁻z in zc 0 T,zd ‖L q z‖)≤ zd (2*za*m*T):=by
  rw [←lintegral_add_left (by unfold G;fun_prop)]
  calc _=∫⁻z in zc 0 T,∑j,zd ‖z-ξ j‖⁻¹:=by
        refine lintegral_congr_ae (ae_restrict_of_ae ((q.rootSet_finite ℂ).countable.ae_notMem _ |>.mono fun z k=>?_))
        have:q.eval z≠0:=fun o=>k (mem_rootSet.2 ⟨mo.ne_zero,by simpa using o⟩)
        dsimp only
        rw [L,ld R this,G,←zZ (sub_nonneg.2 (norm_sum_le _ _)) (norm_nonneg _),sub_add_cancel,yD fun _ _=>norm_nonneg _]
        simp
    _≤∑j:Fin m,zd (2*za*T):=by
        rw [lintegral_finsetSum _ fun j _=>by fun_prop]
        exact Finset.sum_le_sum fun j _=>iv _ T0
    _=_:=by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←yE,←zB (by simp)]
        ring_nf
lemma iL (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) {T:ℝ} (T0:0< T):IntegrableOn (fun z=>‖L q z‖) (zc 0 T):=(lintegral_ofReal_ne_top_iff_integrable mL.1.norm.aestronglyMeasurable (.of_forall fun _=>norm_nonneg _)).1 (z2.1 (ne_top_of_le_ne_top (by finiteness) (eg m0 mo R T0))).2
lemma sb (k v):0≤ S k v∧S k v≤1:=by
  refine ⟨by unfold S;positivity,div_le_one_of_le₀ ?_ (by simp)⟩
  exact (Finset.sum_le_card_nsmul _ _ 1 fun _ _=>Real.abs_sin_le_one _).trans (by simp)
lemma sp' {f:ℂ→ℝ} {a T:ℝ} (aT:a≤ T) (i:IntegrableOn f (zc 0 T)):∫z in zc 0 T,f z=(∫z in zc 0 a,f z)+∫z in {z|a<‖z‖∧‖z‖≤ T},f z:=by
  have e:zc (0:ℂ) T=zc 0 a∪{z|a<‖z‖∧‖z‖≤ T}:=by
    ext z
    simp only [mem_union,mem_closedBall_zero_iff,mem_ofPred_eq]
    constructor
    · exact fun h=>(le_or_gt _ _).imp_right (⟨·,h⟩)
    · rintro (h|h)
      · exact h.trans aT
      · exact h.2
  have o:MeasurableSet {z:ℂ|a<‖z‖∧‖z‖≤ T}:=(measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  rw [e] at i ⊢
  exact setIntegral_union (disjoint_left.2 fun z h k=>k.1.not_ge (by simpa using h)) o i.left_of_union i.right_of_union
lemma ie (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) (o:∑j,ξ j=0) (h:∀j,‖ξ j‖≤1) {a:ℝ} (a1:1< a):(∫⁻z,zd (G ξ z)).toReal+(∫z in zc 0 a,‖L q z‖)≤2*za*m*a:=by
  have a0:=one_pos.trans a1
  have k {T:ℝ} (aT:a≤ T):(∫⁻z in zc 0 T,zd (G ξ z))≤ zd (2*za*m*a-∫z in zc 0 a,‖L q z‖)∧0≤2*za*m*a-∫z in zc 0 a,‖L q z‖:=by
    have T0:=a0.trans_le aT
    have p:=zg
    have e:=eg m0 mo R T0
    have u:=(z2.1 (ne_top_of_le_ne_top (by finiteness) e)).1
    rw [←ofReal_integral_eq_lintegral_ofReal (iL m0 mo R T0) (.of_forall fun _=>norm_nonneg _),←z3 u,←zZ (by positivity) (integral_nonneg fun _=>norm_nonneg _),yF (by positivity),sp' aT (iL m0 mo R T0)] at e
    have l:=lo m0 mo R o h a1 aT
    have:=(∫⁻z in zc 0 T,zd (G ξ z)).toReal_nonneg
    rw [←z3 u]
    exact ⟨yG (by linarith),by linarith⟩
  have t:=le_of_tendsto ((aecover_closedBall (x:=0) tendsto_id).lintegral_tendsto_of_countably_generated (μ:=volume) (f:=fun z=>zd (G ξ z)) (by unfold G;fun_prop)) ((eventually_ge_atTop a).mono fun T h=>(k h).1)
  have:=yH (k le_rfl).2 t
  linarith
lemma ex (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) (o:∑j,ξ j=0) (h:∀j,‖ξ j‖≤1) {k:ℕ} (k0:0< k) {a T U:ℝ} (a1:1< a) (aT:a≤ T) (u:∀n>0,‖∫z in {z|a<‖z‖∧‖z‖≤ T},M q k n z‖≤ U) (ψ):∫z in {z|a<‖z‖∧‖z‖≤ T},‖L q z‖*(S k (V q k ψ z)-2/za)≤(2/za-S k 0)*U:=by
  have a0:=one_pos.trans a1
  let c:ℕ→ℝ:=fun n=>4/(za*(4*k^2*(n+1)^2-1))
  have c0 n:0≤ c n:=by
    have:(1:ℝ)≤ k:=by exact_mod_cast k0
    have:(1:ℝ)≤ k^2:=one_le_pow₀ this
    have:(1:ℝ)≤(n+1)^2:=one_le_pow₀ (by simp)
    have:0≤4*k^2*(n+1:ℝ)^2-1:=by nlinarith
    have:=zg
    positivity
  have cs:HasSum c (2/za-S k 0):=by simpa using sF k0 0
  let g:ℕ→ℂ→ℝ:=fun n z=>c n*(zb ((2*(n+1)*ψ:ℝ)*Complex.I)*M q k (n+1) z).re
  have I n:=(po (Mm (q:=q) k n) a0 aT fun z hz=>(Mb k n z).trans_le (Lb m0 mo R o h a1 hz)).1
  have J n:=((I (n+1)).const_mul (zb ((2*(n+1)*ψ:ℝ)*Complex.I)))
  have gi n:IntegrableOn (g n) {z|a<‖z‖∧‖z‖≤ T}:=(J n).re.const_mul _
  have ge n z:g n z=‖L q z‖*(c n*zl (2*(n+1)*V q k ψ z)):=by
    simp only [g,M]
    rw [mul_left_comm,←zk,←add_mul,←yI,zw,zx,V]
    push_cast
    ring_nf
  have gs z:HasSum (g · z) (‖L q z‖*(2/za-S k (V q k ψ z))):=by
    simp only [ge]
    exact (sF k0 _).mul_left _
  have l:IntegrableOn (fun z=>‖L q z‖) {z|a<‖z‖∧‖z‖≤ T}:=(iL m0 mo R (a0.trans_le aT)).mono_set fun z h=>by simpa using h.2
  have X:=hasSum_integral_of_summable_integral_norm gi (.of_nonneg_of_le (fun n=>integral_nonneg fun z=>norm_nonneg _) (fun n=>?_) (cs.summable.mul_right (∫z in {z|a<‖z‖∧‖z‖≤ T},‖L q z‖)))
  · simp only [(gs _).tsum_eq] at X
    have:=hasSum_le (fun n=>?_) (cs.mul_right U).neg X
    · rw [show (∫z in {z|a<‖z‖∧‖z‖≤ T},‖L q z‖*(S k (V q k ψ z)-2/za))=-∫z in {z|a<‖z‖∧‖z‖≤ T},‖L q z‖*(2/za-S k (V q k ψ z)) by
        rw [←integral_neg]
        congr 1 with z
        ring]
      linarith
    · simp only [g]
      rw [integral_const_mul]
      have r:=yJ.integral_comp_comm (J n)
      simp only [yK] at r
      rw [r,integral_const_mul,←mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ (c0 n)
      have:=(zK (zb ((2*(n+1)*ψ:ℝ)*Complex.I)*∫z in {z|a<‖z‖∧‖z‖≤ T},M q k (n+1) z))
      rw [norm_mul,zX,one_mul] at this
      exact (abs_le.1 (this.trans (u _ n.succ_pos))).1
  · rw [←integral_const_mul]
    refine integral_mono (gi n).norm (l.const_mul _) fun z=>?_
    dsimp only
    rw [ge,norm_mul,norm_norm,norm_mul,mul_comm (c n),zh (c0 n)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (c0 n) (Real.abs_cos_le_one _)) (norm_nonneg _)
end
section
variable {m:ℕ} {ξ:Fin m→ℂ} {q:ℂ[X]}
lemma fi (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) (o:q.coeff (m-1)=0) (h:∀j,‖ξ j‖≤1) {k:ℕ} (k0:0< k) (ψ:ℝ) {T:ℝ} (a:ℝ) {x y t u g B ρ:ℝ} (aT:a≤ T) (a1:1<0.9999*a) (hB:1/(1-(1/(0.9999*a^2))^2)≤ B) (B2:B≤2) (hρ:(2*B)^k*1.41422^m/(0.9999*a)^(2*(m+k))≤ρ) (ρ1:ρ≤1) (x0:0< x) (hx:x≤ zi (za/(2*k))) (hy:zi (za/(2*k))≤ y) (t0:0≤ t) (ht:t≤ zl (za/(2*k))) (hg:g≤3.141592/(2*k*y)) (hu:(3.141593/(2*k*x)-1)*(2*m*a)+(2-3.141592*t/(k*y))*(m*(ρ*(a/(2*(m+k)-1))))≤ u):1/2*(∫z in zc (0:ℂ) T,‖q.derivative.eval z/q.eval z‖*(S k (ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg)-2/za))≤ u-(g-1)*((zd za)⁻¹*∫⁻z:ℂ,zd ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖)).toReal:=by
  have p:=zg
  have p1:=Real.pi_gt_d6
  have p2:=Real.pi_lt_d6
  have K:(1:ℝ)≤ k:=by exact_mod_cast k0
  have M:(1:ℝ)≤ m:=by exact_mod_cast m0
  have a2:1< a:=by linarith
  have a0:=one_pos.trans a2
  have o:∑j,ξ j=0:=by
    have n:q.natDegree=m:=by rw [(IsAlgClosed.splits q).natDegree_eq_card_roots,←R];simp
    have:=(IsAlgClosed.splits q).nextCoeff_eq_neg_sum_roots_of_monic mo
    rw [nextCoeff_of_natDegree_pos (by omega),n,o,←R] at this
    simpa [List.sum_ofFn] using this
  have i:IntegrableOn (fun z=>‖L q z‖*(S k (V q k ψ z)-2/za)) (zc 0 T):=(iL m0 mo R (a0.trans_le aT)).mono' (mL.1.norm.mul (((sc k).measurable.comp (mL.2 k ψ)).sub_const _)).aestronglyMeasurable (.of_forall fun z=>by
    rw [norm_mul,norm_norm]
    refine mul_le_of_le_one_right (norm_nonneg _) (abs_le.2 ?_)
    have:2/za<1:=by rw [div_lt_one p];linarith
    have:0<2/za:=by positivity
    constructor <;> linarith [(sb k (V q k ψ z)).1,(sb k (V q k ψ z)).2])
  have q1:=ie m0 mo R o h a2
  have B0:0< B:=(one_div_pos.2 (by
    have:1/(0.9999*a^2)<1:=by rw [div_lt_one (by positivity)];nlinarith
    have:0≤1/(0.9999*a^2):=by positivity
    nlinarith)).trans_le hB
  have ρ0:0≤ρ:=le_trans (by positivity) hρ
  have q2:=ex m0 mo R o h k0 a2 aT (fun n n0=>up m0 mo R o h n0 k0 (c:=0.9999) (by norm_num) (by norm_num) a1 aT hB B2 (le_trans (by
    gcongr
    exact zC.2 (by norm_num)) hρ) ρ1) ψ
  have q3:∫z in zc 0 a,‖L q z‖*(S k (V q k ψ z)-2/za)≤(∫z in zc 0 a,‖L q z‖)*(1/(k*zi (za/(2*k)))-2/za):=by
    rw [←integral_mul_const]
    exact setIntegral_mono (i.mono_set (Metric.closedBall_subset_closedBall aT)) ((iL m0 mo R a0).mul_const _) fun z=>mul_le_mul_of_nonneg_left (sub_le_sub_right (su k0 _) _) (norm_nonneg _)
  have v:=Real.sin_le (x:=za/(2*k)) (by positivity)
  have W:=(∫⁻z,zd (G ξ z)).toReal_nonneg
  change 1/2*(∫z in zc (0:ℂ) T,‖L q z‖*(S k (V q k ψ z)-2/za))≤ u-(g-1)*((zd za)⁻¹*∫⁻z,zd (G ξ z)).toReal
  rw [s1 k0] at q2
  rw [sp' aT i,yL,yM,yN p.le]
  generalize (∫⁻z,zd (G ξ z)).toReal=w at *
  generalize (∫z in zc 0 a,‖L q z‖)=J at *
  generalize (∫z in zc 0 a,‖L q z‖*(S k (V q k ψ z)-2/za))=X at *
  generalize (∫z in {z|a<‖z‖∧‖z‖≤ T},‖L q z‖*(S k (V q k ψ z)-2/za))=Y at *
  generalize zi (za/(2*k))=s at *
  generalize zl (za/(2*k))=e at *
  have s0:=x0.trans_le hx
  have:=t0.trans ht
  have u1:2/za≤1/(k*s):=by
    rw [div_le_div_iff₀ p (by positivity)]
    rw [le_div_iff₀ (by positivity)] at v
    linarith
  have u2:za/(2*k*s)≤3.141593/(2*k*x):=by gcongr
  have u3:3.141592/(2*k*y)≤ za/(2*k*s):=by gcongr
  have u4:3.141592*t/(k*y)≤ za*e/(k*s):=by gcongr
  have C:0≤ m*(ρ*(a/(2*(m+k)-1))):=mul_nonneg (by positivity) (mul_nonneg ρ0 (div_nonneg a0.le (by linarith)))
  have v1:X/2≤(za/(2*k*s)-1)*(2*m*a-za⁻¹*w):=by
    have:=q3.trans (mul_le_mul_of_nonneg_right (le_sub_iff_add_le'.2 q1) (sub_nonneg.2 u1))
    calc _≤_:=div_le_div_of_nonneg_right this zero_le_two
      _=_:=by field_simp
  have v2:Y/2≤(2-za*e/(k*s))*(m*(ρ*(a/(2*(m+k)-1)))):=by
    calc _≤_:=div_le_div_of_nonneg_right q2 zero_le_two
      _=_:=by field_simp
  have E:0≤ za⁻¹*w:=by positivity
  nlinarith [mul_nonneg E (sub_nonneg.2 (hg.trans u3)),mul_nonneg (sub_nonneg.2 u2) (by positivity:0≤2*m*a),mul_nonneg C (sub_nonneg.2 u4)]
end
end
end A
open A Polynomial
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2:=by
  intro k _ _ i j q M _ c ξ R h ψ T t
  have:1.4142135≤√2:=zu (by norm_num)
  have:√2≤1.414214:=zC.2 (by norm_num)
  have:1.732≤√3:=zu (by norm_num)
  have:0.76536≤√(2-√2):=zu (by linarith)
  have:√(2-√2)≤0.765367:=zC.2 ⟨by norm_num,by linarith⟩
  have:1.8476≤√(2+√2):=zu (by linarith)
  interval_cases k
  · refine fi (x:=0.707106) (y:=0.707107) (t:=0.7071) ?_ M R c h ?_ ψ 1.39 ?_ ?_ le_rfl ?_ le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [i,j] <;> linarith
  · refine fi (x:=0.5) (y:=0.5) (t:=0.866) ?_ M R c h ?_ ψ 1.45 ?_ ?_ le_rfl ?_ le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [i,j] <;> linarith
  · refine fi (x:=0.38268) (y:=0.3826835) (t:=0.9238) ?_ M R c h ?_ ψ 1.5 ?_ ?_ le_rfl ?_ le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [i,j] <;> linarith
