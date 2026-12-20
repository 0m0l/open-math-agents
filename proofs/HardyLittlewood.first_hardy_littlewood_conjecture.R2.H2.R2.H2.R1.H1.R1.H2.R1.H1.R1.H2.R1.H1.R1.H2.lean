import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
open ArithmeticFunction renaming vonMangoldt_nonneg → 𝒬,LSeriesSummable_vonMangoldt → 𝒵,mul_apply → 𝓘,vonMangoldt → 𝔎,one_apply_ne → 𝔏,neg_apply → 𝔐,map_zero → 𝔑,log_apply → 𝔒,log → 𝔓,add_apply → 𝔔,abs_moebius_le_one → 𝔕,LSeries_vonMangoldt_eq_deriv_riemannZeta_div → 𝔖
open Complex renaming exp → 𝒞,norm_cpow_eq_rpow_re_of_pos → 𝒠,abs_im_le_norm → 𝒣,re → 𝒪,norm_real → 𝒯,ofReal_natCast → 𝒲,abs_re_le_norm → 𝒳,ofRealCLM → 𝒶,cpow_def_of_ne_zero → 𝒸,exp_add → 𝒽,ofReal_exp → 𝒾,normSq_apply → 𝓅,ofReal_sub → 𝓊,norm_def → 𝓌,ofReal_ne_zero → 𝓎,continuous_re → 𝓓,im → 𝓡,ofReal_one → 𝓢,ofReal_log → 𝓣,cpow_one → 𝓩,cpow_neg → 𝓪,cpow_add → 𝓫,norm_exp_ofReal_mul_I → 𝓬,ext → 𝓷,ofReal_mul → 𝔂,real_smul → 𝔄,log → 𝔘,zero_cpow → 𝔪,summable_one_div_nat_cpow → 𝔫,re_tsum → 𝔬,re_le_norm → 𝔭,one_cpow → 𝔮,ofReal_zero → 𝔯,ofReal_sum → 𝔰,ofReal_re → 𝔱,ofReal_div → 𝔲,ofReal_cpow → 𝔳,ofReal_add → 𝔴,norm_ofNat → 𝔵,norm_le_abs_re_add_abs_im → 𝔶,norm_deriv_le_of_forall_mem_sphere_norm_le → 𝔷,norm_I → 𝔸,integral_boundary_rect_eq_zero_of_differentiableOn → 𝔹,exp_zero → 𝔺,exp_ne_zero → 𝔾,continuous_ofReal → 𝔿,I_mul_I → 𝕀
open ENNReal renaming ofReal → 𝓙,ofReal_ne_top → 𝓶,ofReal_mul → 𝔁,ofReal_tsum_of_nonneg → 𝔩
open Filter renaming eventually_ge_atTop → 𝓳
open Finset renaming Icc → 𝒢,mem_Icc → 𝒨,range → 𝒭,sum_le_sum → 𝓀,sum_congr → 𝓍,sum_range_succ → 𝓗,mul_sum → 𝓛,sum_insert → 𝓦,mem_insert → 𝓧,Icc_subset_Icc_right → 𝓰,sum_subset → 𝔉,sum_sub_distrib → 𝕁,sum_range_succ' → 𝕂,sum_nonneg → 𝕃,sum_div → 𝕄,sum_add_distrib → 𝕅,mem_range → 𝕆,mem_Ioc → 𝕇,Ioc → 𝕈
open Nat renaming floor → 𝒰,mem_divisorsAntidiagonal → 𝒴,succ_le_iff → 𝒷,right_ne_zero_of_mem_divisorsAntidiagonal → 𝓐,le_floor_iff → 𝓑,cast_ne_zero → 𝓒,left_ne_zero_of_mem_divisorsAntidiagonal → 𝓔,cast_nonneg → 𝓚,pos_of_ne_zero → 𝓨,cast_one → 𝓭,floor_natCast → 𝓯,le_succ → 𝓱,coprime_mul_iff_left → 𝓸,floor_lt → 𝓻,cast_pos → 𝓼,cast_mul → 𝓽,cast_add → 𝓾,add_comm → 𝓿,le_div_iff_mul_le → 𝔃,mul_pos → 𝔅,Coprime → 𝔆,sqrt_le_sqrt → 𝔗,totient_le → 𝔝,floor_mono → 𝔞,sqrt_le' → 𝔢,mul_comm → 𝔣,le_floor → 𝔤,floor_le → 𝔥
open Real renaming log → 𝒜,exp → 𝒝,sqrt → 𝒡,exp_add → 𝒤,log_nonneg → 𝒥,norm_eq_abs → 𝒧,rpow_def_of_pos → 𝒩,log_le_log → 𝒱,rpow_neg → 𝒹,sqrt_le_sqrt → 𝒺,exp_neg → 𝒼,exp_one_lt_d9 → 𝒿,log_div → 𝓁,rpow_natCast → 𝓂,le_log_iff_exp_le → 𝓃,rpow_le_rpow_of_exponent_le → 𝓄,rpow_nonneg → 𝓆,rpow_add → 𝓇,exp_le_exp → 𝓉,mul_self_sqrt → 𝓋,sqrt_nonneg → 𝓏,log_pos → 𝓖,fourier_real_eq_integral_exp_smul → 𝓜,rpow_mul → 𝓥,continuousAt_rpow_const → 𝓲,rpow_le_rpow_of_nonpos → 𝓴,rpow_two → 𝓵,exp_pos → 𝓹,exp_log → 𝓺,continuousAt_log → 𝔀,hasDerivAt_log → 𝔇,fourierInv_eq' → 𝔈,sqrt_eq_rpow → 𝔊,rpow_le_rpow → 𝔋,exp_nat_mul → 𝔌,sqrt_pos → 𝔚,rpow_sub → 𝔛,rpow_one → 𝔜,log_pow → 𝔟,log_exp → 𝔡,two_le_pi → 𝕌,tendsto_sqrt_atTop → 𝕍,summable_nat_rpow_inv → 𝕎,sq_sqrt → 𝕏,rpow_zero → 𝕐,rpow_pos_of_pos → 𝕑,pow_div_factorial_le_exp → 𝕒,pi_pos → 𝕓,one_sub_inv_le_log_of_pos → 𝕔,one_rpow → 𝕕,lt_log_iff_exp_lt → 𝕖,log_sqrt → 𝕗,log_neg → 𝕘,log_mul → 𝕙,log_le_sub_one_of_pos → 𝕚,log_le_iff_le_exp → 𝕛,le_sqrt → 𝕜,hasDerivAt_rpow_const → 𝕝,dist_eq → 𝕞,add_one_le_exp → 𝕟
open Set renaming uIcc_of_le → 𝒦,uIcc → 𝒻,union_compl_self → 𝓈,mem_Ioi → 𝓠,disjoint_left → 𝓮,uIoc_of_le → 𝔙,uIoc → 𝔦,EqOn → 𝔧


/-!
# The Type Ib signed mean in a fixed arithmetic progression

The quantitative theta proof is reused from the merged Erdős 1100 normal-order H1
proof by @parker-spec, PR #76885, under Apache 2.0.
The retained source prefix through zR is byte-verified against blob
067fbf4e3d7dd1b15728b636f1969edd3e56ef7d. The surrounding argument uses the
registered reduction's Type Ib interchange and its arithmetic progression count.

The finite difference bound for the harmonic von Mangoldt sum closes the
signed product after Möbius convolution and requires only a finite Abel integral.
-/

section

/- Quantitative theta proof reused from the merged Erdos1100 normal-order H1.
Source blob 067fbf4e3d7dd1b15728b636f1969edd3e56ef7d. The theorem zR,
applied to zm, is the analytic starting point. This excerpt retains the
complete prefix through zR. Upstream source and proof contributors retain credit.
-/

namespace Erdos1100H1Proof
private abbrev mL:=@mul_le_mul_of_nonneg_left
private abbrev mR:=@mul_le_mul_of_nonneg_right
private abbrev dL:=@div_le_div_of_nonneg_left
private abbrev dR:=@div_le_div_of_nonneg_right
private abbrev pL:=@pow_le_pow_left₀
private noncomputable abbrev vM:=𝔎
private abbrev nP:=@𝓨
private abbrev eP:=𝓹
private abbrev lL:=@𝒱
private abbrev aE:=𝕟
section P1
open Real Finset Filter
open scoped BigOperators
end P1
section P2
open Complex Real MeasureTheory Filter Topology Set
open scoped FourierTransform
noncomputable def q4 (s:ℂ):ℂ:=
 - deriv riemannZeta₁ s/riemannZeta₁ s
lemma qz {s:ℂ} (hs1:s≠1) (hζ : riemannZeta₁ s≠0) :
  q4 s=- deriv riemannZeta s/riemannZeta s-(s-1)⁻¹:=by
 have ho:s-1≠0:=sub_ne_zero.mpr hs1;have hG:(s-1)⁻¹≠0:=inv_ne_zero ho;rw[q4,riemannZeta_eq_inv_sub_mul hs1,deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1];field_simp[hG,hζ];ring
lemma qb {s:ℂ} (hs:1< s.re) :
  q4 s =LSeries (fun n=>(vM n:ℂ)) s-(s-1)⁻¹:=by
 have hs1:s≠1:=(by intro h;rw[h,one_re] at hs;exact lt_irrefl 1 hs);have hζne:riemannZeta s≠0:=riemannZeta_ne_zero_of_one_le_re hs.le;have hζ1ne:riemannZeta₁ s≠0:=(by intro h;rw[riemannZeta_eq_inv_sub_mul hs1,h,mul_zero] at hζne;exact hζne rfl);rw[qz hs1 hζ1ne,𝔖 hs]
lemma qi {s:ℂ} (hζ : riemannZeta₁ s≠0) :
  DifferentiableAt ℂ q4 s:=by
 unfold q4;have hd1:Differentiable ℂ riemannZeta₁:=differentiable_riemannZeta₁;have hd2:Differentiable ℂ (deriv riemannZeta₁):=hd1.deriv;exact (hd2.differentiableAt.neg).div hd1.differentiableAt hζ
noncomputable def qh (n:ℕ) (s:ℂ):ℂ:=
 (s-1)⁻¹ * ((n:ℂ)^(1-s)-((n+1:ℕ):ℂ)^(1-s)) -
 (n:ℂ)/s*((n:ℂ)^(-s)-((n+1:ℕ):ℂ)^(-s))
lemma qo {x:ℝ} (hx:0< x) (c:ℂ) :
  HasDerivAt (fun t:ℝ=>(t:ℂ)^c) (c*(x:ℂ)^(c-1)) x:=by
 have ho:(x:ℂ)∈slitPlane:=Or.inl (by simp[hx]);have h1:HasDerivAt (fun z:ℂ=>z^c) (c*(x:ℂ)^(c-1)) (x:ℂ):=(by simpa using HasDerivAt.cpow_const (hasDerivAt_id (x:ℂ)) ho (c:=c));simpa using h1.comp_ofReal
lemma v6 (n:ℕ) (hn:1≤ n) (s:ℂ) (hs0:s≠0) (hs1:s≠1) :
  qh n s = ∫ x:ℝ in (n:ℝ)..((n+1:ℕ):ℝ),((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1)):=by
 have hH:1-s≠0:=sub_ne_zero.mpr hs1.symm;have hK : -s≠0:=neg_ne_zero.mpr hs0;let F:ℝ→ ℂ:=fun x =>(x:ℂ)^(1-s)/(1-s)-(n:ℂ)*((x:ℂ)^(-s)/(-s));have hG:∀ x∈𝒻 (n:ℝ) ((n+1:ℕ):ℝ),HasDerivAt F (((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))) x:=by
  intro x hx;have hle:(n:ℝ)≤((n+1:ℕ):ℝ):=by push_cast;linarith
  rw[𝒦 hle] at hx;have ho:0< x:=lt_of_lt_of_le (by positivity) hx.1;have hX:(x:ℂ)≠0:=𝓎.mpr ho.ne';have hA:HasDerivAt (fun t:ℝ=>(t:ℂ)^(1-s)/(1-s))
    (((1-s)*(x:ℂ)^((1-s)-1))/(1-s)) x:=
   (qo ho (1-s)).div_const (1-s)
  have hB:HasDerivAt (fun t:ℝ=>(n:ℂ)*((t:ℂ)^(-s)/(-s)))
    ((n:ℂ)*((-s*(x:ℂ)^(-s-1))/(-s))) x:=
   ((qo ho (-s)).div_const (-s)).const_mul (n:ℂ)
  have hAB:=hA.sub hB;have hY:((1-s)*(x:ℂ)^((1-s)-1))/(1-s) -
    (n:ℂ)*((-s*(x:ℂ)^(-s-1))/(-s)) =((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1)):=by
   rw[mul_div_cancel_left₀ _ hH,mul_div_cancel_left₀ _ hK];have hO:(1-s)-1=-s:=by ring
   have hV : -s-1=-(s+1):=by ring
   rw[hO,hV];have hW:(x:ℂ)*(x:ℂ)^(-(s+1))=(x:ℂ)^(-s):=by
    calc (x:ℂ)*(x:ℂ)^(-(s+1))
        = (x:ℂ)^(1:ℂ)*(x:ℂ)^(-(s+1)):=by rw[𝓩]
      _=(x:ℂ)^((1:ℂ)+(-(s+1))):=(𝓫 _ _ hX).symm
      _=(x:ℂ)^(-s):=by congr 1;ring
   rw[sub_mul,hW]
  rwa[hY] at hAB
 have hZ:IntervalIntegrable
   (fun x:ℝ=>((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))) volume (n:ℝ) ((n+1:ℕ):ℝ):=by
  apply ContinuousOn.intervalIntegrable;have hle:(n:ℝ)≤((n+1:ℕ):ℝ):=by push_cast;linarith
  rw[𝒦 hle];intro x hx;have ho:0< x:=lt_of_lt_of_le (by positivity) hx.1;refine ((𝔿.continuousAt.sub continuousAt_const).mul ?_).continuousWithinAt;exact (qo ho (-(s+1))).continuousAt
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hG hZ];simp only[F,qh];have hc1:(((n:ℝ):ℂ))=(n:ℂ):=by norm_cast
 have hc2:((((n+1:ℕ):ℝ):ℂ))=((n+1:ℕ):ℂ):=by norm_cast
 rw[hc1,hc2];have h1s:1-s=-(s-1):=by ring
 rw[h1s];field_simp[hs0,sub_ne_zero.mpr hs1];ring
lemma qL (n:ℕ) (hn:1≤ n) (s:ℂ) (hs:0< s.re) (hs1:s≠1) :
  ‖qh n s‖≤(n:ℝ)^(-s.re-1):=by
 have hs0:s≠0:=(by intro h;rw[h,zero_re] at hs;exact lt_irrefl 0 hs);rw[v6 n hn s hs0 hs1];have hle:(n:ℝ)≤((n+1:ℕ):ℝ):=by push_cast;linarith
 have hG:∀ x∈𝔦 (n:ℝ) ((n+1:ℕ):ℝ),‖((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))‖≤(n:ℝ)^(-s.re-1):=by
  intro x hx;rw[𝔙 hle] at hx;have ho:0< x:=lt_of_lt_of_le (by positivity) hx.1.le;rw[norm_mul,show (n:ℂ)=((n:ℝ):ℂ) by norm_cast,← 𝓊,𝒯,𝒧,𝒠 ho];have hO:|x-(n:ℝ)|≤1:=by
   rw[abs_of_nonneg (sub_nonneg.mpr hx.1.le)];have hx2:x≤(n:ℝ)+1:=by exact_mod_cast hx.2
   linarith
  have hre:(-(s+1)).re=-s.re-1:=by simp;ring
  rw[hre];have hH:x^(-s.re-1)≤(n:ℝ)^(-s.re-1):=by
   have hV : -s.re-1≤0:=by linarith
   exact 𝓴 (by positivity) hx.1.le hV
  calc |x-(n:ℝ)| * x^(-s.re-1)
      ≤ 1*(n:ℝ)^(-s.re-1):=
        mul_le_mul hO hH (𝓆 ho.le _) zero_le_one
    _=(n:ℝ)^(-s.re-1):=one_mul _
 have hK:|((n+1:ℕ):ℝ)-(n:ℝ)| = 1:=(by push_cast;simp)
 calc ‖∫ x:ℝ in (n:ℝ)..((n+1:ℕ):ℝ),((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))‖
     ≤ (n:ℝ)^(-s.re-1)*|((n+1:ℕ):ℝ)-(n:ℝ)|:=
       intervalIntegral.norm_integral_le_of_norm_le_const hG
   _=(n:ℝ)^(-s.re-1):=by rw[hK,mul_one]
lemma jw (n:ℕ) (hn:1≤ n) :
  DifferentiableOn ℂ (qh n) {s:ℂ | 0< s.re∧s≠1}:=by
 intro s hs;have hs0:s≠0:=by intro h;have h1:=hs.1;rw[h,zero_re] at h1;exact lt_irrefl 0 h1
 have hH:s-1≠0:=sub_ne_zero.mpr hs.2;have hG:(n:ℂ)∈slitPlane:=Or.inl (by simp;positivity);have ho:((n+1:ℕ):ℂ)∈slitPlane:=Or.inl (by simp;positivity);have hd1:DifferentiableAt ℂ (fun z:ℂ=>(n:ℂ)^(1-z)) s:=
  (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) hG
 have hd2:DifferentiableAt ℂ (fun z:ℂ=>((n+1:ℕ):ℂ)^(1-z)) s:=
  (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) ho
 have hd3:DifferentiableAt ℂ (fun z:ℂ=>(n:ℂ)^(-z)) s:=
  (differentiableAt_const _).cpow differentiableAt_id.neg hG
 have hd4:DifferentiableAt ℂ (fun z:ℂ=>((n+1:ℕ):ℂ)^(-z)) s:=
  (differentiableAt_const _).cpow differentiableAt_id.neg ho
 have hK:DifferentiableAt ℂ (fun z:ℂ=>(z-1)⁻¹) s:=
  (differentiableAt_id.sub (differentiableAt_const (1:ℂ))).inv hH
 have hA:DifferentiableAt ℂ
   (fun z:ℂ=>(z-1)⁻¹ * ((n:ℂ)^(1-z)-((n+1:ℕ):ℂ)^(1-z))) s:=
  hK.mul (hd1.sub hd2)
 have hB:DifferentiableAt ℂ
   (fun z:ℂ=>(n:ℂ)/z*((n:ℂ)^(-z)-((n+1:ℕ):ℂ)^(-z))) s:=
  ((differentiableAt_const _).div differentiableAt_id hs0).mul (hd3.sub hd4)
 exact (hA.sub hB).differentiableWithinAt
lemma zV (N:ℕ) {α : ℝ} (hα : 1< α) :
  Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-α)):=by
 have h1:Summable (fun m:ℕ=>((m:ℝ) ^ α)⁻¹):=𝕎.mpr hα;have h2:Summable (fun k:ℕ=>(((k+N:ℕ):ℝ) ^ α)⁻¹):=
  (summable_nat_add_iff N).mpr h1
 refine h2.congr fun k=>?_
 rw[𝓿 k N,𝒹 (𝓚 _)]
lemma qw (N:ℕ) {σ : ℝ} (hσ : 0< σ) :
  Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-σ - 1)):=by
 refine (zV N (α:=σ + 1) (by linarith)).congr fun k=>?_
 congr 1;ring
lemma zL (N:ℕ) (hN:1≤ N) {σ₀:ℝ} (hσ₀:0< σ₀) :
  DifferentiableOn ℂ (fun s:ℂ=>∑' k:ℕ,qh (N+k) s)
   {s:ℂ | σ₀< s.re∧s≠1}:=by
 have ho:IsOpen {s:ℂ | σ₀< s.re∧s≠1}:=
  (isOpen_lt continuous_const 𝓓).inter isOpen_compl_singleton
 have hu:Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-(σ₀+1))):=
  zV N (by linarith)
 refine differentiableOn_tsum_of_summable_norm hu (fun k=>?_) ho (fun k w hw=>?_)
 · exact (jw (N+k) (by omega)).mono (fun z hz=>⟨hσ₀.trans hz.1,hz.2⟩)
 ·
  calc ‖qh (N+k) w‖
      ≤ ((N+k:ℕ):ℝ)^(-w.re-1):=
        qL (N+k) (by omega) w (hσ₀.trans hw.1) hw.2
    _≤((N+k:ℕ):ℝ)^(-(σ₀+1)):=by
        apply 𝓄
        · exact_mod_cast (by omega:1≤ N+k)
        · linarith[hw.1]
lemma vy (N M:ℕ) (s:ℂ) :
  ∑ k∈𝒭 M,qh (N+k) s =(s-1)⁻¹ * ((N:ℂ)^(1-s)-((N+M:ℕ):ℂ)^(1-s)) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑ k∈𝒭 M,((N+k:ℕ):ℂ)^(-s)) -
    (((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s)):=by
 induction M with
 | zero =>
  simp
 | succ M ih =>
  rw[𝓗,ih,𝓗];simp only[qh];have hG:N+(M+1)=N+M+1:=by omega
  rw[hG];have ho:(((N+M+1:ℕ):ℂ)-1)=((N+M:ℕ):ℂ):=by push_cast;ring
  rw[ho];ring
lemma zv {N:ℕ} {w:ℂ} (hw:w.re<0) :
  Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^w) atTop (𝓝 0):=by
 rw[tendsto_zero_iff_norm_tendsto_zero];have h1:Tendsto (fun M:ℕ=>((N+M:ℕ):ℝ)^w.re) atTop (𝓝 0):=by
  have ht:Tendsto (fun M:ℕ=>((N+M:ℕ):ℝ)) atTop atTop:=by
   have:(fun M:ℕ=>((N+M:ℕ):ℝ))=(fun M:ℕ=>(N:ℝ)+(M:ℝ)):=by ext M;push_cast;rfl
   rw[this];exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop (neg_pos.mpr hw)).comp ht |>.congr fun M=>by
   simp[neg_neg]
 refine h1.congr' ?_
 filter_upwards [𝓳 1] with M hM
 have ho:(0:ℝ)<((N+M:ℕ):ℝ):=by positivity
 rw[← 𝒲,𝒠 ho]
lemma zj (N:ℕ) (hN:1≤ N) {s:ℂ} (hs:1< s.re) :
  riemannZeta s =(∑ n∈𝒢 1 N,(n:ℂ)^(-s)) +(N:ℂ)^(1-s)/(s-1) -
   s * ∑' k:ℕ,qh (N+k) s:=by
 have hs0:s≠0:=by intro h;rw[h,zero_re] at hs;linarith
 have hs1:s≠1:=by intro h;rw[h,one_re] at hs;linarith
 have h05:s-1≠0:=sub_ne_zero.mpr hs1;have h00:Summable (fun k:ℕ=>qh (N+k) s):=by
  refine Summable.of_norm_bounded (qw N (by linarith)) ?_
  intro k;exact qL (N+k) (by omega) s (by linarith) hs1
 have ho:Summable (fun n:ℕ=>(n:ℂ)^(-s)):=by
  have h1:Summable (fun n:ℕ=>1/(n:ℂ)^s):=
   (𝔫).mpr hs
  refine h1.congr fun n=>?_
  rw[one_div,𝓪]
 have hW:Summable (fun k:ℕ=>((N+k:ℕ):ℂ)^(-s)):=by
  have:=(summable_nat_add_iff N).mpr ho
  refine this.congr fun k=>by rw[𝓿]
 have hG:Tendsto (fun M:ℕ=>∑ k∈𝒭 M,qh (N+k) s)
   atTop (𝓝 (∑' k:ℕ,qh (N+k) s)):=h00.hasSum.tendsto_sum_nat
 have hV:Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^(1-s)) atTop (𝓝 0):=
  zv (by simp;linarith)
 have h02:Tendsto (fun M:ℕ=>(((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s))
   atTop (𝓝 0):=by
  have hB:Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^(-s)) atTop (𝓝 0):=
   zv (by simp;linarith)
  have hY:Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^(1-s)-((N+M:ℕ):ℂ)^(-s))
    atTop (𝓝 (0-0)):=hV.sub hB
  rw[sub_zero] at hY;refine hY.congr' ?_
  filter_upwards [𝓳 1] with M hM
  have hne:((N+M:ℕ):ℂ)≠0:=𝓒.mpr (by omega);rw[sub_mul,one_mul];congr 1
  calc ((N+M:ℕ):ℂ)^(1-s)
      = ((N+M:ℕ):ℂ)^((1:ℂ)+(-s)):=by rw[sub_eq_add_neg]
    _=((N+M:ℕ):ℂ)^(1:ℂ)*((N+M:ℕ):ℂ)^(-s):=𝓫 _ _ hne
    _=((N+M:ℕ):ℂ)*((N+M:ℕ):ℂ)^(-s):=by rw[𝓩]
 have hX:Tendsto (fun M:ℕ =>(s-1)⁻¹ * ((N:ℂ)^(1-s)-((N+M:ℕ):ℂ)^(1-s)) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑ k∈𝒭 M,((N+k:ℕ):ℂ)^(-s)) -
    (((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s)))
   atTop (𝓝 ((s-1)⁻¹ * ((N:ℂ)^(1-s)-0) -
    s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑' k:ℕ,((N+k:ℕ):ℂ)^(-s))-0))):=by
  refine (tendsto_const_nhds.mul (tendsto_const_nhds.sub hV)).sub ?_
  exact tendsto_const_nhds.mul
   ((tendsto_const_nhds.add hW.hasSum.tendsto_sum_nat).sub h02)
 have hZ:∑' k:ℕ,qh (N+k) s =(s-1)⁻¹ * (N:ℂ)^(1-s) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) + ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s)):=by
  have h03:(fun M:ℕ=>∑ k∈𝒭 M,qh (N+k) s) =fun M:ℕ =>(s-1)⁻¹ * ((N:ℂ)^(1-s)-((N+M:ℕ):ℂ)^(1-s)) -
     s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑ k∈𝒭 M,((N+k:ℕ):ℂ)^(-s)) -
      (((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s)):=by
   ext M;exact vy N M s
  rw[h03] at hG;have h06:=tendsto_nhds_unique hG hX;simpa only [sub_zero] using h06
 have hH:riemannZeta s =(∑ n∈𝒢 1 (N-1),(n:ℂ)^(-s)) + ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s):=by
  rw[zeta_eq_tsum_one_div_nat_cpow hs];have hEq:(∑' n:ℕ,1/(n:ℂ)^s) = ∑' n:ℕ,(n:ℂ)^(-s):=by congr 1;ext n;rw[one_div,𝓪]
  rw[hEq,← ho.sum_add_tsum_nat_add N];have h0:((0:ℕ):ℂ)^(-s)=0:=by rw[Nat.cast_zero,𝔪 (neg_ne_zero.mpr hs0)]
  have h04:∑ n∈𝒭 N,(n:ℂ)^(-s) =∑ n∈𝒢 1 (N-1),(n:ℂ)^(-s):=by
   have hK:𝒭 N=insert 0 (𝒢 1 (N-1)):=(by ext m;simp only[𝕆,𝓧,𝒨];omega);rw[hK,𝓦 (by simp),h0,zero_add]
  rw[h04];congr 1;congr 1;ext k;rw[𝓿]
 have hO:∑ n∈𝒢 1 N,(n:ℂ)^(-s) =(∑ n∈𝒢 1 (N-1),(n:ℂ)^(-s))+(N:ℂ)^(-s):=by
  have hK:𝒢 1 N=insert N (𝒢 1 (N-1)):=(by ext m;simp only[𝒨,𝓧];omega);rw[hK,𝓦 (by simp;omega),add_comm]
 have h08:(N:ℂ)≠0:=𝓒.mpr (by omega);have h07:(N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):=by
  calc (N:ℂ)*(N:ℂ)^(-s)
      = (N:ℂ)^(1:ℂ)*(N:ℂ)^(-s):=by rw[𝓩]
    _=(N:ℂ)^((1:ℂ)+(-s)):=(𝓫 _ _ h08).symm
    _=(N:ℂ)^(1-s):=by rw[sub_eq_add_neg]
 rw[hH,hO,hZ];have h1:s*((s-1)⁻¹ * (N:ℂ)^(1-s) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) + ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s))) =s*(s-1)⁻¹ * (N:ℂ)^(1-s)-((N:ℂ)-1)*(N:ℂ)^(-s) -
    ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s):=by
  field_simp[hs0,h05];ring
 rw[h1];have h2:(N:ℂ)^(1-s)/(s-1)-s*(s-1)⁻¹ * (N:ℂ)^(1-s) =-(N:ℂ)^(1-s):=by field_simp[h05];ring
 have h3:((N:ℂ)-1)*(N:ℂ)^(-s)=(N:ℂ)^(1-s)-(N:ℂ)^(-s):=(by rw[sub_mul,one_mul,h07]);rw[h3]
 linear_combination -h2
lemma ze {σ₀:ℝ} (hσ₀ : σ₀<1) :
  IsPreconnected {s:ℂ | σ₀< s.re∧s≠1}:=by
 let U:Set ℂ:={s:ℂ | σ₀< s.re∧s≠1}
 have hpc:IsPathConnected U:=by
  refine ⟨(2:ℂ),⟨by simp;linarith,by norm_num⟩,?_⟩;intro z hz;have ho:∀ a b:ℂ,a∈U→ b∈U → (∀ t:ℝ,0≤ t→ t≤1→(1-t) • a+t • b∈U)→ JoinedIn U a b:=by intro a b ha hb hseg;refine ⟨⟨⟨fun t=>(1-(t:ℝ)) • a+(t:ℝ) • b,by fun_prop⟩,by simp,by simp⟩,fun t=>hseg t t.2.1 t.2.2⟩
  by_cases hzim:z.im=0
  ·
   let w:ℂ:=z+I
   have hw:w∈U:=⟨by simp[w,hz.1],by
    intro h;have:=congr_arg 𝓡 h;simp[w,hzim] at this⟩
   have h1:JoinedIn U z w:=by
    refine ho z w hz hw fun t ht0 ht1=>?_
    refine ⟨?_,?_⟩
    ·
     have:((1-t) • z+t • w).re=z.re:=by simp[w];ring
     rw[this];exact hz.1
    ·
     intro h
     have hre:z.re=1:=by
      have:=congr_arg 𝒪 h
      simp[w] at this;linarith
     have him:t=0:=by
      have:=congr_arg 𝓡 h
      simp[w,hzim] at this;exact this
     exact hz.2 (𝓷 hre hzim)
   have h2:JoinedIn U w (2:ℂ):=by
    refine ho w (2:ℂ) hw ⟨by simp;linarith,by norm_num⟩ fun t ht0 ht1=>?_
    refine ⟨?_,?_⟩
    ·
     have hre:((1-t) • w+t • (2:ℂ)).re=(1-t)*z.re+t*2:=by
      simp[w]
     rw[hre];have hz1 : σ₀< z.re:=hz.1;rcases eq_or_lt_of_le ht0 with rfl | htpos
     · linarith
     · nlinarith
    ·
     intro h
     have him:1-t=0:=by
      have:=congr_arg 𝓡 h
      simp[w,hzim] at this;linarith
     have hG:t=1:=by linarith
     have hre:=congr_arg 𝒪 h;simp[w,hG] at hre
   exact h2.symm.trans h1.symm
  ·
   refine ho (2:ℂ) z ⟨by simp;linarith,by norm_num⟩ hz fun t ht0 ht1=>?_
   refine ⟨?_,?_⟩
   ·
    have hre:((1-t) • (2:ℂ)+t • z).re=(1-t)*2+t*z.re:=by simp
    rw[hre];have hz1 : σ₀< z.re:=hz.1;rcases eq_or_lt_of_le ht1 with rfl | htlt
    · linarith
    · nlinarith
   ·
    intro h
    have him:=congr_arg 𝓡 h;simp only[add_im,real_smul,mul_im,ofReal_re,ofReal_im,zero_mul,im_ofNat,mul_zero,add_zero,zero_add,one_im,mul_eq_zero] at him;have hH:t=0:=him.resolve_right hzim;have hre:=congr_arg 𝒪 h;simp[hH] at hre
 exact hpc.isConnected.isPreconnected
lemma zG (N:ℕ) (hN:1≤ N) {s:ℂ} (hs:0< s.re) (hs1:s≠1) :
  riemannZeta s =(∑ n∈𝒢 1 N,(n:ℂ)^(-s)) +(N:ℂ)^(1-s)/(s-1) -
   s * ∑' k:ℕ,qh (N+k) s:=by
 let σ₀:ℝ:=min (s.re/2) (1/2);have hσ₀_pos:0< σ₀:=lt_min (half_pos hs) (by norm_num);have hσ₀_lt1 : σ₀<1:=lt_of_le_of_lt (min_le_right _ _) (by norm_num);have hK:s∈{z:ℂ | σ₀< z.re∧z≠1}:=
  ⟨lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs),hs1⟩
 let U:Set ℂ:={z:ℂ | σ₀< z.re∧z≠1}
 have ho:IsOpen U:=
  (isOpen_lt continuous_const 𝓓).inter isOpen_compl_singleton
 let rhs:ℂ→ ℂ:=fun z =>(∑ n∈𝒢 1 N,(n:ℂ)^(-z)) +(N:ℂ)^(1-z)/(z-1) -
  z * ∑' k:ℕ,qh (N+k) z
 have hO:AnalyticOnNhd ℂ riemannZeta U:=
  (differentiableOn_riemannZeta.mono (fun z hz=>hz.2)).analyticOnNhd ho
 have hV:AnalyticOnNhd ℂ rhs U:=by
  refine DifferentiableOn.analyticOnNhd ?_ ho;have h1:DifferentiableOn ℂ (fun z:ℂ=>∑ n∈𝒢 1 N,(n:ℂ)^(-z)) U:=by
   refine DifferentiableOn.fun_sum fun n hn=>?_
   intro z _;have hn1:1≤ n:=(𝒨.mp hn).1;have hG:(n:ℂ)∈slitPlane:=Or.inl (by simp;positivity);exact ((differentiableAt_const _).cpow differentiableAt_id.neg hG).differentiableWithinAt
  have h2:DifferentiableOn ℂ (fun z:ℂ=>(N:ℂ)^(1-z)/(z-1)) U:=by
   intro z hz;have hH:(N:ℂ)∈slitPlane:=Or.inl (by simp;positivity);have hdN:DifferentiableAt ℂ (fun w:ℂ=>(N:ℂ)^(1-w)) z:=
    (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) hH
   exact (hdN.div (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hz.2)).differentiableWithinAt
  have h3:DifferentiableOn ℂ (fun z:ℂ=>z * ∑' k:ℕ,qh (N+k) z) U:=
   differentiableOn_id.mul (zL N hN hσ₀_pos)
  exact (h1.add h2).sub h3
 have heq:EqOn riemannZeta rhs U:=by
  refine hO.eqOn_of_preconnected_of_eventuallyEq hV
   (ze hσ₀_lt1)
   (show (2:ℂ)∈U from ⟨by simp;linarith,by norm_num⟩) ?_
  refine eventuallyEq_of_mem
   ((isOpen_lt continuous_const 𝓓).mem_nhds (by simp:(1:ℝ)<(2:ℂ).re))
   fun z hz=>zj N hN hz
 exact heq hK
lemma jg (N:ℕ) (hN:1≤ N) {σ : ℝ} (hσ : 0< σ) :
  ∑' k:ℕ,((N+k:ℕ):ℝ)^(-σ - 1)≤(1+1 / σ)*(N:ℝ)^(-σ):=by
 have hW:Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-σ - 1)):=
  qw N hσ
 have hO:∀ k:ℕ,((N+(k+1):ℕ):ℝ)^(-σ - 1) ≤ (1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)):=by
  intro k;have hG:(0:ℝ)<((N+k:ℕ):ℝ):=by positivity
  have hle:((N+k:ℕ):ℝ)≤((N+(k+1):ℕ):ℝ):=by push_cast;linarith
  have hX:∫ x:ℝ in ((N+k:ℕ):ℝ)..((N+(k+1):ℕ):ℝ),x^(-σ - 1) =(1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)):=by
   let F:ℝ→ ℝ:=fun x=>-(1 / σ)*x^(-σ);have hd:∀ x∈𝒻 ((N+k:ℕ):ℝ) ((N+(k+1):ℕ):ℝ),HasDerivAt F (x^(-σ - 1)) x:=by
    intro x hx;rw[𝒦 hle] at hx;have ho:0< x:=lt_of_lt_of_le hG hx.1;have h1:=(𝕝 (Or.inl ho.ne') (p:=-σ)).const_mul (-(1 / σ));have hY : -(1 / σ)*(-σ * x^(-σ - 1))=x^(-σ - 1):=by field_simp[hσ.ne']
    rwa[hY] at h1
   have hi:IntervalIntegrable (fun x:ℝ=>x^(-σ - 1)) volume
     ((N+k:ℕ):ℝ) ((N+(k+1):ℕ):ℝ):=by
    apply ContinuousOn.intervalIntegrable;rw[𝒦 hle];intro x hx;have ho:0< x:=lt_of_lt_of_le hG hx.1;exact (𝓲 _ _ (Or.inl ho.ne')).continuousWithinAt
   rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi];simp only[F];ring
  rw[← hX];have hH:((N+(k+1):ℕ):ℝ)^(-σ - 1) =∫ _:ℝ in ((N+k:ℕ):ℝ)..((N+(k+1):ℕ):ℝ),((N+(k+1):ℕ):ℝ)^(-σ - 1):=by
   rw[intervalIntegral.integral_const];have hZ:((N+(k+1):ℕ):ℝ)-((N+k:ℕ):ℝ)=1:=by push_cast;ring
   rw[hZ,one_smul]
  rw[hH];refine intervalIntegral.integral_mono_on hle intervalIntegrable_const ?_ ?_
  ·
   apply ContinuousOn.intervalIntegrable
   rw[𝒦 hle];intro x hx;have ho:0< x:=lt_of_lt_of_le hG hx.1;exact (𝓲 _ _ (Or.inl ho.ne')).continuousWithinAt
  ·
   intro x hx
   have ho:0< x:=lt_of_lt_of_le hG hx.1;exact 𝓴 ho hx.2 (by linarith)
 have hV:∀ M:ℕ,∑ k∈𝒭 (M+1),((N+k:ℕ):ℝ)^(-σ - 1) ≤ (1+1 / σ)*(N:ℝ)^(-σ):=by
  intro M;have h00:∑ k∈𝒭 M,(1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)) =(1 / σ)*((N:ℝ)^(-σ)-((N+M:ℕ):ℝ)^(-σ)):=by
   induction M with
   | zero=>simp
   | succ m ih =>
    rw[𝓗,ih];ring
  have hK:∑ k∈𝒭 (M+1),((N+k:ℕ):ℝ)^(-σ - 1) =(N:ℝ)^(-σ - 1) + ∑ k∈𝒭 M,((N+(k+1):ℕ):ℝ)^(-σ - 1):=(by rw[𝕂];simp[add_comm]);rw[hK];have h2:∑ k∈𝒭 M,((N+(k+1):ℕ):ℝ)^(-σ - 1) ≤ (1 / σ)*(N:ℝ)^(-σ):=by
   calc ∑ k∈𝒭 M,((N+(k+1):ℕ):ℝ)^(-σ - 1)
       ≤ ∑ k∈𝒭 M,(1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)):= 𝓀 fun k _=>hO k
     _=(1 / σ)*((N:ℝ)^(-σ)-((N+M:ℕ):ℝ)^(-σ)):=h00
     _≤(1 / σ)*(N:ℝ)^(-σ):=by
         have hnn:0≤((N+M:ℕ):ℝ)^(-σ):=𝓆 (𝓚 _) _;have h1σ : 0≤1 / σ:=by positivity
         nlinarith
  have h02:(N:ℝ)^(-σ - 1)≤(N:ℝ)^(-σ):= 𝓄 (by exact_mod_cast hN) (by linarith)
  linarith
 exact le_of_tendsto (hW.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  (Eventually.of_forall hV)
lemma jR {x:ℝ} (hx0:0< x) (hx1:x≤1) :
  ‖riemannZeta (1+(x:ℂ))‖≤6/x:=by
 have hre:(1+(x:ℂ)).re=1+x:=by simp
 have hG:0<(1+(x:ℂ)).re:=by rw[hre];linarith
 have hs1:(1+(x:ℂ))≠1:=(by intro h;have:=congr_arg 𝒪 h;simp at this;linarith);rw[zG 1 le_rfl hG hs1];have hW:Summable (fun k:ℕ=>((1+k:ℕ):ℝ)^(-(1+x)-1)):=
  qw 1 (by linarith)
 have hH : ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖ ≤ ∑' k:ℕ,((1+k:ℕ):ℝ)^(-(1+x)-1):=by
  have ho:Summable (fun k:ℕ=>‖qh (1+k) (1+(x:ℂ))‖):=by
   refine hW.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>?_)
   have:=qL (1+k) (by omega) (1+(x:ℂ)) hG hs1
   rwa[hre] at this
  calc ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖
      ≤ ∑' k:ℕ,‖qh (1+k) (1+(x:ℂ))‖:=norm_tsum_le_tsum_norm ho
    _≤∑' k:ℕ,((1+k:ℕ):ℝ)^(-(1+x)-1):=by
        refine Summable.tsum_le_tsum (fun k=>?_) ho hW
        have:=qL (1+k) (by omega) (1+(x:ℂ)) hG hs1
        rwa[hre] at this
 have hX:∑' k:ℕ,((1+k:ℕ):ℝ)^(-(1+x)-1)≤2:=by
  have h1:=jg 1 le_rfl (show 0<1+x by linarith);simp only[𝓭,𝕕,mul_one] at h1;have h2:1/(1+x)≤1:=(by rw[div_le_one (by linarith)];linarith);linarith
 have hK : ‖(1:ℂ)+(x:ℂ)‖≤2:=(by rw[← 𝓢,← 𝔴,𝒯,𝒧,abs_of_pos (by linarith)];linarith);have hO:(∑ n∈𝒢 (1:ℕ) 1,(n:ℂ)^(-(1+(x:ℂ))))=1:=by simp
 have hV : ‖((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖ = 1/x:=(by simp only[𝓭,𝔮,add_sub_cancel_left,norm_div,norm_one,𝒯,𝒧,abs_of_pos hx0]);rw[hO];have hY : ‖(1:ℂ)+((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1) -
   (1+(x:ℂ)) * ∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖ ≤ ‖(1:ℂ)‖ + ‖((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖ +‖1+(x:ℂ)‖ * ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖:=by
  calc _≤ ‖(1:ℂ)+((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖ +‖(1+(x:ℂ)) * ∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖:=norm_sub_le _ _
    _≤(‖(1:ℂ)‖ + ‖((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖) +‖1+(x:ℂ)‖ * ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖:=by gcongr;exact norm_add_le _ _;exact le_of_eq (norm_mul _ _)
 rw[norm_one,hV] at hY;have hZ : ‖(1:ℂ)+(x:ℂ)‖ * ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖≤4:=by
  calc _≤2*2:=mul_le_mul hK (hH.trans hX) (norm_nonneg _) (by norm_num)
    _=4:=by norm_num
 have h5:(5:ℝ)≤5/x:=(by rw[le_div_iff₀ hx0];linarith);linarith[show 1/x+5/x=6/x by ring]
lemma zZ (N:ℕ) (hN:1≤ N) :
  ∑ n∈𝒢 1 N,(1:ℝ)/(n:ℝ)≤ 𝒜 (N:ℝ)+1:=by
 induction N with
 | zero=>omega
 | succ m ih =>
  cases m with
  | zero=>simp
  | succ k =>
   have hkm:1≤ k+1:=by omega
   have ho:𝒢 1 (k+2)=insert (k+2) (𝒢 1 (k+1)):=(by ext x;simp only[𝒨,𝓧];omega);rw[ho,𝓦 (by simp)];have hG:(1:ℝ)/((k+2:ℕ):ℝ) ≤ 𝒜 ((k+2:ℕ):ℝ)-𝒜 ((k+1:ℕ):ℝ):=by
    have hp1:(0:ℝ)<((k+1:ℕ):ℝ):=by positivity
    have hp2:(0:ℝ)<((k+2:ℕ):ℝ):=by positivity
    rw[← 𝓁 hp2.ne' hp1.ne'];have h1:1-(((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ)) ≤ 𝒜 (((k+2:ℕ):ℝ)/((k+1:ℕ):ℝ)):=by
     have:=𝕔 (div_pos hp2 hp1)
     rwa[inv_div] at this
    have h2:1-(((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ))=1/((k+2:ℕ):ℝ):=(by push_cast;field_simp;ring);linarith
   linarith[ih hkm]
lemma qK:(3:ℝ)/2≤ 𝒜 6:=by
 rw[𝓃 (by norm_num)];have he:𝒝 1≤(272:ℝ)/100:=by linarith[𝒿]
 have hsq:𝒝 ((3:ℝ)/2)^2=𝒝 1^3:=(by rw[← 𝔌,← 𝔌];congr 1;norm_num);have hle:𝒝 ((3:ℝ)/2)^2≤6^2:=by
  rw[hsq];have he0:0≤ 𝒝 1:=(eP 1).le
  calc 𝒝 1^3≤((272:ℝ)/100)^3:=by gcongr
    _≤6^2:=by norm_num
 nlinarith[eP ((3:ℝ)/2)]
lemma zB:(2:ℝ)< 𝒜 8:=by
 rw[𝕖 (by norm_num)];have he:𝒝 1<(272:ℝ)/100:=by linarith[𝒿]
 have hsq:𝒝 (2:ℝ)=𝒝 1*𝒝 1:=(by rw[← 𝒤];congr 1;norm_num);rw[hsq];nlinarith[eP 1]
lemma jm {s:ℂ} (ht:3≤|s.im|)
  (hre_lo:1-1/𝒜 (|s.im| + 3)≤ s.re) (hre_hi:s.re≤2) :
  ‖riemannZeta s‖≤60*𝒜 (|s.im| + 3):=by
 have h08:(3:ℝ)/2≤ 𝒜 (|s.im| + 3):=
  qK.trans (lL (by norm_num) (by linarith))
 have hV:0< 𝒜 (|s.im| + 3):=by linarith
 have h09:(1:ℝ)/3≤ s.re:=by
  have:1/𝒜 (|s.im| + 3)≤2/3:=by rw[div_le_div_iff₀ hV (by norm_num)];linarith
  linarith
 have hG:0< s.re:=by linarith
 have hs1:s≠1:=(by intro h;rw[h,one_im,abs_zero] at ht;linarith);let N:ℕ:=𝒰 |s.im|;have h03:3≤ N:=𝔤 (by exact_mod_cast ht);have hK:1≤ N:=by omega
 have h0c:(N:ℝ)≤|s.im|:=𝔥 (abs_nonneg _);have h0d:|s.im| < (N:ℝ)+1:=Nat.lt_floor_add_one |s.im|
 have ho:(0:ℝ)<(N:ℝ):=by positivity
 have hW:∀ n:ℕ,1≤ n→ n≤ N→(n:ℝ)^(1-s.re)≤3:=by
  intro n hn1 hnN;have hH:(0:ℝ)<(n:ℝ):=by positivity
  rw[𝒩 hH];have h04:𝒜 (n:ℝ)≤ 𝒜 (|s.im| + 3):=
   lL hH (by
    have:(n:ℝ)≤(N:ℝ):=by exact_mod_cast hnN
    linarith)
  have hY:0≤ 𝒜 (n:ℝ):=𝒥 (by exact_mod_cast hn1);have hZ:𝒜 (n:ℝ)*(1-s.re)≤1:=by
   have h1:1-s.re≤1/𝒜 (|s.im| + 3):=by linarith
   calc 𝒜 (n:ℝ)*(1-s.re)
       ≤ 𝒜 (n:ℝ)*(1/𝒜 (|s.im| + 3)):=
         mL h1 hY
     _≤ 𝒜 (|s.im| + 3)*(1/𝒜 (|s.im| + 3)):=
         mR h04 (by positivity)
     _=1:=mul_one_div_cancel hV.ne'
  calc 𝒝 (𝒜 (n:ℝ)*(1-s.re))
      ≤ 𝒝 1:=𝓉.mpr hZ
    _≤3:=by linarith[𝒿]
 rw[zG N hK hG hs1];have h0e : ‖(∑ n∈𝒢 1 N,(n:ℂ)^(-s))+(N:ℂ)^(1-s)/(s-1) -
   s * ∑' k:ℕ,qh (N+k) s‖ ≤ ‖∑ n∈𝒢 1 N,(n:ℂ)^(-s)‖ +‖(N:ℂ)^(1-s)/(s-1)‖ +‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖:=by
  calc _≤ ‖(∑ n∈𝒢 1 N,(n:ℂ)^(-s))+(N:ℂ)^(1-s)/(s-1)‖ +‖s * ∑' k:ℕ,qh (N+k) s‖:=norm_sub_le _ _
    _≤(‖∑ n∈𝒢 1 N,(n:ℂ)^(-s)‖ + ‖(N:ℂ)^(1-s)/(s-1)‖) +‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖:=by gcongr;exact norm_add_le _ _;exact le_of_eq (norm_mul _ _)
 have hT1 : ‖∑ n∈𝒢 1 N,(n:ℂ)^(-s)‖≤5*𝒜 (|s.im| + 3):=by
  have h05:𝒜 (N:ℝ)≤ 𝒜 (|s.im| + 3):=
   lL ho (by linarith)
  calc ‖∑ n∈𝒢 1 N,(n:ℂ)^(-s)‖
      ≤ ∑ n∈𝒢 1 N,‖(n:ℂ)^(-s)‖:=norm_sum_le _ _
    _≤∑ n∈𝒢 1 N,3*((1:ℝ)/(n:ℝ)):=by
        refine 𝓀 fun n hn=>?_
        have hn1:1≤ n:=(𝒨.mp hn).1;have hnN:n≤ N:=(𝒨.mp hn).2;have hH:(0:ℝ)<(n:ℝ):=by positivity
        rw[← 𝒲,𝒠 hH,neg_re];have heq:(n:ℝ)^(-s.re)=(n:ℝ)^(1-s.re)*((1:ℝ)/(n:ℝ)):=by rw[𝔛 hH,𝔜,𝒹 hH.le];field_simp[hH.ne']
        rw[heq];exact mR (hW n hn1 hnN) (by positivity)
    _=3 * ∑ n∈𝒢 1 N,(1:ℝ)/(n:ℝ):=by rw[← 𝓛]
    _≤3*(𝒜 (N:ℝ)+1):=by gcongr;exact zZ N hK
    _≤3*(𝒜 (|s.im| + 3)+1):=by linarith
    _≤5*𝒜 (|s.im| + 3):=by linarith
 have hT2 : ‖(N:ℂ)^(1-s)/(s-1)‖≤ 𝒜 (|s.im| + 3):=by
  rw[norm_div,← 𝒲,𝒠 ho];have h0a:(1-s).re=1-s.re:=by simp
  rw[h0a];have h0b:|s.im|≤ ‖s-1‖:=by
   have:=𝒣 (s-1)
   simpa using this
  calc (N:ℝ)^(1-s.re) / ‖s-1‖
      ≤ 3/|s.im|:=div_le_div₀ (by positivity) (hW N hK le_rfl) (by linarith) h0b
    _≤1:=by rw[div_le_one (by linarith)];linarith
    _≤ 𝒜 (|s.im| + 3):=by linarith
 have hT3 : ‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖≤24*𝒜 (|s.im| + 3):=by
  have h06:Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-s.re-1)):=
   qw N hG
  have hO:Summable (fun k:ℕ=>‖qh (N+k) s‖):=
   h06.of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun k=>qL (N+k) (by omega) s hG hs1)
  have hX : ‖∑' k:ℕ,qh (N+k) s‖ ≤ ∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1):=by
   calc ‖∑' k:ℕ,qh (N+k) s‖
       ≤ ∑' k:ℕ,‖qh (N+k) s‖:=norm_tsum_le_tsum_norm hO
     _≤∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1):=
         Summable.tsum_le_tsum (fun k=>qL (N+k) (by omega) s hG hs1)
           hO h06
  have h07:∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1)≤12/(N:ℝ):=by
   have h1:=jg N hK hG;have h00:1+1/s.re≤4:=by
    have:1/s.re≤3:=by rw[div_le_iff₀ hG];linarith
    linarith
   have hNp:(N:ℝ)^(-s.re)≤3/(N:ℝ):=by
    have heq:(N:ℝ)^(-s.re)=(N:ℝ)^(1-s.re)/(N:ℝ):=(by rw[𝔛 ho,𝔜,𝒹 ho.le];field_simp[ho.ne']);rw[heq];exact dR (hW N hK le_rfl) ho.le
   calc ∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1)
       ≤ (1+1/s.re)*(N:ℝ)^(-s.re):=h1
     _≤4*(3/(N:ℝ)):=
         mul_le_mul h00 hNp (𝓆 ho.le _) (by norm_num)
     _=12/(N:ℝ):=by ring
  have h02 : ‖s‖≤3*(N:ℝ):=by
   have h1 : ‖s‖≤|s.re| + |s.im|:=𝔶 s
   have h2:|s.re|≤2:=by rw[abs_of_pos hG];exact hre_hi
   have h3:(3:ℝ)≤(N:ℝ):=by exact_mod_cast h03
   linarith
  calc ‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖
      ≤ (3*(N:ℝ))*(12/(N:ℝ)):=
        mul_le_mul h02 (hX.trans h07) (norm_nonneg _) (by positivity)
    _=36:=by field_simp[ho.ne'];ring
    _≤24*𝒜 (|s.im| + 3):=by linarith
 linarith
lemma z7 {s:ℂ} (ht:4≤|s.im|)
  (hre_lo:1-1/(2*𝒜 (|s.im| + 4))≤ s.re) (hre_hi:s.re≤3/2) :
  ‖deriv riemannZeta s‖≤120*(𝒜 (|s.im| + 4))^2:=by
 have h04:2< 𝒜 (|s.im| + 4):=
  zB.trans_le (lL (by norm_num) (by linarith))
 have hK:0< 𝒜 (|s.im| + 4):=by linarith
 let R:ℝ:=1/(2*𝒜 (|s.im| + 4))
 have hO:0< R:=by positivity
 have h0a:R≤1/4:=(by rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith);have ho:∀ z∈Metric.closedBall s R,3≤|z.im|∧1-1/𝒜 (|z.im| + 3)≤ z.re∧z.re≤2∧z≠1:=by
  intro z hz;rw[Metric.mem_closedBall,dist_eq_norm] at hz;have hG:|z.re-s.re|≤ R:=by
   have:=𝒳 (z-s)
   simpa using this.trans hz
  have h05:|z.im-s.im|≤ R:=by
   have:=𝒣 (z-s)
   simpa using this.trans hz
  have hZ:|s.im| - R≤|z.im|:=by
   have:=abs_sub_abs_le_abs_sub s.im z.im
   rw[abs_sub_comm] at this;linarith
  have h00:|z.im|≤|s.im| + R:=by
   have:=abs_sub_abs_le_abs_sub z.im s.im
   linarith
  have hV:3≤|z.im|:=by linarith
  have h02:𝒜 (|z.im| + 3)≤ 𝒜 (|s.im| + 4):=
   lL (by linarith) (by linarith)
  have hH:0< 𝒜 (|z.im| + 3):=
   lt_of_lt_of_le (by norm_num:(0:ℝ)<3/2)
    (qK.trans (lL (by norm_num) (by linarith)))
  have hW:1-1/𝒜 (|z.im| + 3)≤ z.re:=by
   have h1:s.re-R≤ z.re:=by linarith[(abs_le.mp hG).1]
   have h2:1/𝒜 (|s.im| + 4)≤1/𝒜 (|z.im| + 3):=
    one_div_le_one_div_of_le hH h02
   have h3:1/(2*𝒜 (|s.im| + 4))+R=1/𝒜 (|s.im| + 4):=(by simp only[R];ring)
   linarith
  have hX:z.re≤2:=by
   have h1:z.re≤ s.re+R:=by linarith[(abs_le.mp hG).2]
   linarith
  have h03:z≠1:=(by intro h;rw[h,one_im,abs_zero] at hV;linarith);exact ⟨hV,hW,hX,h03⟩
 have h06:DiffContOnCl ℂ riemannZeta (Metric.ball s R):=by
  have hcl:DifferentiableOn ℂ riemannZeta (Metric.closedBall s R):=(by intro z hz;exact (differentiableAt_riemannZeta (ho z hz).2.2.2).differentiableWithinAt);refine ⟨hcl.mono Metric.ball_subset_closedBall,?_⟩;rw[closure_ball s hO.ne'];exact hcl.continuousOn
 have hC:∀ z∈Metric.sphere s R,‖riemannZeta z‖≤60*𝒜 (|s.im| + 4):=by
  intro z hz;have h08:z∈Metric.closedBall s R:=Metric.sphere_subset_closedBall hz;obtain ⟨him3,hre1,hre2,_⟩:=ho z h08;have h09:|z.im|≤|s.im| + R:=by rw[Metric.mem_sphere,dist_eq_norm] at hz;have h1:=(𝒣 (z-s)).trans hz.le;simp only[sub_im] at h1;linarith[abs_sub_abs_le_abs_sub z.im s.im]
  have h07:𝒜 (|z.im| + 3)≤ 𝒜 (|s.im| + 4):=
   lL (by linarith) (by linarith)
  calc ‖riemannZeta z‖
      ≤ 60*𝒜 (|z.im| + 3):=jm him3 hre1 hre2
    _≤60*𝒜 (|s.im| + 4):=by linarith
 have hY:=𝔷 hO h06 hC
 calc ‖deriv riemannZeta s‖
     ≤ 60*𝒜 (|s.im| + 4)/R:=hY
   _=120*(𝒜 (|s.im| + 4))^2:=by simp only[R];field_simp[hK.ne'];ring
lemma jh {x:ℝ} (hx:0< x) (t:ℝ) :
  1≤ ‖riemannZeta (1+(x:ℂ))‖ ^ 3 *‖riemannZeta (1+(x:ℂ)+I*(t:ℂ))‖ ^ 4 *‖riemannZeta (1+(x:ℂ)+2*I*(t:ℂ))‖:=by
 have h:=DirichletCharacter.norm_LFunction_product_ge_one (N:=1)
  (χ:=(1:DirichletCharacter ℂ 1)) hx t
 have ho:∀ w:ℂ,DirichletCharacter.LFunction (1:DirichletCharacter ℂ 1) w=riemannZeta w:=
  fun w=>congr_fun (DirichletCharacter.LFunction_modOne_eq (χ:=1)) w
 have hG:∀ w:ℂ,DirichletCharacter.LFunctionTrivChar 1 w=riemannZeta w:=(by intro w;rw[DirichletCharacter.LFunctionTrivChar,ho]);have hH:((1:DirichletCharacter ℂ 1)^2)=1:=one_pow 2;rw[hG,ho,hH,ho] at h;simpa only [norm_mul,norm_pow,ge_iff_le] using h
lemma jd {s:ℂ} (ht:4≤|s.im|)
  (hre_lo:1-1/((10:ℝ)^20*(𝒜 (|s.im| + 4))^9)≤ s.re)
  (hre_hi:s.re≤1+1/((10:ℝ)^20*(𝒜 (|s.im| + 4))^9)) :
  riemannZeta s≠0 ∧‖- deriv riemannZeta s/riemannZeta s‖ ≤ 4*(10:ℝ)^18*(𝒜 (|s.im| + 4))^9:=by
 let L:ℝ:=𝒜 (|s.im| + 4)
 have h0i:2< L:=
  zB.trans_le (lL (by norm_num) (by linarith))
 have hH:0< L:=by linarith
 let K:ℝ:=(10:ℝ)^5;have h02:K^4=(10:ℝ)^20:=by simp only[K];norm_num
 let x:ℝ:=1/(K^4*L^9);have hV:0< x:=by positivity
 have h06:x≤1:=by
  rw[div_le_one (by positivity)];have hL9:(1:ℝ)≤ L^9:=one_le_pow₀ (by linarith);have hK4:(1:ℝ)≤ K^4:=by simp only[K];norm_num
  nlinarith
 have ho:x≤1/(2*L):=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)];have hL8:(1:ℝ)≤ L^8:=one_le_pow₀ (by linarith);have hK4:(2:ℝ)≤ K^4:=by simp only[K];norm_num
  have h1:2*L≤ K^4*L*L^8:=by nlinarith
  linarith[show K^4*L*L^8=K^4*L^9 by ring]
 have hO:x=1/((10:ℝ)^20*(𝒜 (|s.im| + 4))^9):=(by simp only[x,L,h02])
 let s1:ℂ:=1+(x:ℂ)+I*(s.im:ℂ);let s2:ℂ:=1+(x:ℂ)+2*I*(s.im:ℂ);have h0a:=jh hV s.im;have hζ0 : ‖riemannZeta (1+(x:ℂ))‖≤6/x:=jR hV h06;have hζ2 : ‖riemannZeta s2‖≤120*L:=by
  have hK:|s2.im| = 2*|s.im|:=by simp[s2,abs_mul]
  have hW:s2.re=1+x:=by simp[s2]
  have h0m:𝒜 (2*|s.im| + 3)≤2*L:=by
   have hsq:2*|s.im| + 3≤(|s.im| + 4)^2:=by nlinarith
   calc 𝒜 (2*|s.im| + 3)
       ≤ 𝒜 ((|s.im| + 4)^2):=lL (by linarith) hsq
     _=2*𝒜 (|s.im| + 4):=by rw[𝔟];ring
  have hb:=jm (s:=s2)
   (by rw[hK];linarith)
   (by
    rw[hW];have h0o:0< 𝒜 (|s2.im| + 3):=by
     rw[hK];exact lt_of_lt_of_le (by norm_num:(0:ℝ)<3/2)
      (qK.trans (lL (by norm_num) (by linarith)))
    have:0≤1/𝒜 (|s2.im| + 3):=by positivity
    linarith)
   (by rw[hW];linarith)
  rw[hK] at hb;linarith
 let m:ℝ:=1/(30*K^3*L^7);have h07:0< m:=by positivity
 have hζ1_ge:2*m≤ ‖riemannZeta s1‖:=by
  have h0b:(2*m)^4≤ ‖riemannZeta s1‖ ^ 4:=by
   have hX : ‖riemannZeta (1+(x:ℂ))‖ ^ 3 * ‖riemannZeta s2‖ ≤ (6/x)^3*(120*L):=by gcongr
   have h09:0<(6/x)^3*(120*L):=by positivity
   have h0j:1≤(6/x)^3*(120*L) * ‖riemannZeta s1‖ ^ 4:=by
    have h1 : ‖riemannZeta (1+(x:ℂ))‖ ^ 3 * ‖riemannZeta s1‖ ^ 4 * ‖riemannZeta s2‖ =(‖riemannZeta (1+(x:ℂ))‖ ^ 3 * ‖riemannZeta s2‖) * ‖riemannZeta s1‖ ^ 4:=by ring
    rw[h1] at h0a;exact h0a.trans (mR hX (by positivity))
   have h0c:(2*m)^4*((6/x)^3*(120*L))≤1:=by
    simp only[m,x];have hK0:K≠0:=by simp only[K];norm_num
    field_simp[hK0,hH.ne'];norm_num
   have h2:(2*m)^4*((6/x)^3*(120*L)) ≤ ((6/x)^3*(120*L)) * ‖riemannZeta s1‖ ^ 4:=h0c.trans h0j;nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num:4≠0) (norm_nonneg _) h0b
 have h0p : ‖riemannZeta s1-riemannZeta s‖≤ m:=by
  let g:ℝ→ ℂ:=fun u=>riemannZeta ((u:ℂ)+I*(s.im:ℂ));have h0d:s=(s.re:ℂ)+I*(s.im:ℂ):=(by apply 𝓷 <;> simp);have h08:s1=((1+x:ℝ):ℂ)+I*(s.im:ℂ):=(by simp[s1]);have hG:s.re≤1+x:=by rw[hO];exact hre_hi
  have h03:1-x≤ s.re:=by rw[hO];exact hre_lo
  have h04:∀ u∈Set.Icc s.re (1+x),HasDerivAt g (deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ))) u:=by
   intro u _;have h0k:(u:ℂ)+I*(s.im:ℂ)≠1:=by
    intro h;have h0l:s.im=0:=by have:=congr_arg 𝓡 h;simpa using this
    rw[h0l,abs_zero] at ht;linarith
   have h1:HasDerivAt riemannZeta (deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ)))
     ((u:ℂ)+I*(s.im:ℂ)):=
    (differentiableAt_riemannZeta h0k).hasDerivAt
   have h0e:HasDerivAt (fun w:ℂ=>riemannZeta (w+I*(s.im:ℂ)))
     (deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ))) (u:ℂ):=
    h1.comp_add_const (u:ℂ) (I*(s.im:ℂ))
   exact h0e.comp_ofReal
  have hY:∀ u∈Set.Icc s.re (1+x),‖deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ))‖≤120*L^2:=by
   intro u hu;have hZ:((u:ℂ)+I*(s.im:ℂ)).im=s.im:=by simp
   have h05:((u:ℂ)+I*(s.im:ℂ)).re=u:=by simp
   have hb:=z7 (s:=(u:ℂ)+I*(s.im:ℂ))
    (by rw[hZ];exact ht)
    (by rw[hZ,h05];linarith[hu.1,ho])
    (by
     rw[h05]
     have:x≤1/2:=ho.trans (by
      rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith)
     linarith[hu.2])
   rwa[hZ] at hb
  have h0f : ‖g (1+x)-g s.re‖≤(120*L^2) * ‖(1+x)-s.re‖:=by
   refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu=>(h04 u hu).hasDerivWithinAt)
    hY (convex_Icc s.re (1+x))
    ⟨le_rfl,hG⟩ ⟨hG,le_rfl⟩
  have h0g:g (1+x)-g s.re=riemannZeta s1-riemannZeta s:=(by simp only[g,← h08,← h0d]);rw[h0g] at h0f;have h0n : ‖(1+x)-s.re‖≤2*x:=by rw[𝒧,abs_of_nonneg (by linarith)];linarith
  have h0h:(120*L^2)*(2*x)≤ m:=(by simp only[x,m,K];field_simp[hH.ne'];norm_num)
  calc ‖riemannZeta s1-riemannZeta s‖
      ≤ (120*L^2) * ‖(1+x)-s.re‖:=h0f
    _≤(120*L^2)*(2*x):=by gcongr
    _≤ m:=h0h
 have hζs_ge:m≤ ‖riemannZeta s‖:=(by have h1:=norm_sub_norm_le (riemannZeta s1) (riemannZeta s);linarith);have hζs_ne:riemannZeta s≠0:=(by intro h;rw[h,norm_zero] at hζs_ge;linarith);refine ⟨hζs_ne,?_⟩;have h00 : ‖deriv riemannZeta s‖≤120*L^2:=by
  have h03:1-x≤ s.re:=by rw[hO];exact hre_lo
  have hG:s.re≤1+x:=by rw[hO];exact hre_hi
  refine z7 ht ?_ ?_
  · change 1-1/(2*L)≤ s.re;linarith
  ·
   have:x≤1/2:=ho.trans (by
    rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith)
   linarith
 rw[norm_div,norm_neg]
 calc ‖deriv riemannZeta s‖ / ‖riemannZeta s‖
     ≤ (120*L^2)/m:=div_le_div₀ (by positivity) h00 h07 hζs_ge
   _=3600*K^3*L^9:=by simp only[m];field_simp[hH.ne'];ring
   _≤4*(10:ℝ)^18*L^9:=by
       simp only[K];have hL9:0≤ L^9:=by positivity
       nlinarith
lemma qA {s:ℂ} (hs:1≤ s.re):riemannZeta₁ s≠0:=by
 by_cases hs1:s=1
 · rw[hs1,riemannZeta₁_one];exact one_ne_zero
 ·
  have hne:riemannZeta s≠0:=riemannZeta_ne_zero_of_one_le_re hs
  intro h;rw[riemannZeta_eq_inv_sub_mul hs1,h,mul_zero] at hne;exact hne rfl
lemma zn :
  ∃ (δ₀ C_loc:ℝ),0< δ₀∧δ₀≤1/2∧0< C_loc ∧∀ s:ℂ,1 - δ₀≤ s.re→ s.re≤2→|s.im|≤4 → riemannZeta₁ s≠0∧‖q4 s‖≤ C_loc:=by
 let K:Set ℂ:=Set.Icc (1:ℝ) 2 ×ℂ Set.Icc (-4:ℝ) 4;have ho:IsCompact K:=isCompact_Icc.reProdIm isCompact_Icc;let U:Set ℂ:={s:ℂ | riemannZeta₁ s≠0}
 have hH:IsOpen U:=
  isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const
 have hKU:K⊆U:=fun s hs=>qA hs.1.1;obtain ⟨r,hr_pos,hr_sub⟩:=ho.exists_thickening_subset_open hH hKU;let δ₀:ℝ:=min (r/2) (1/2);have hδ₀_pos:0< δ₀:=lt_min (half_pos hr_pos) (by norm_num);have hδ₀_le : δ₀≤1/2:=min_le_right _ _;let R:Set ℂ:=Set.Icc (1 - δ₀) 2 ×ℂ Set.Icc (-4:ℝ) 4;have hG:IsCompact R:=isCompact_Icc.reProdIm isCompact_Icc;have hRU:R⊆U:=by
  intro s hs;apply hr_sub;rw[Metric.mem_thickening_iff];let w:ℂ:=((max 1 s.re:ℝ):ℂ)+I*(s.im:ℂ);have hK:w.re=max 1 s.re:=by simp[w]
  have hO:w.im=s.im:=by simp[w]
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · change w.re∈Set.Icc 1 2;rw[hK];exact ⟨le_max_left _ _,max_le (by norm_num) hs.1.2⟩
  · change w.im∈Set.Icc (-4) 4;rw[hO];exact hs.2
  ·
   rw[dist_eq_norm]
   have hsw:s-w=((s.re-max 1 s.re:ℝ):ℂ):=(by apply 𝓷 <;> simp[w]);rw[hsw,𝒯,𝒧];have h1:|s.re-max 1 s.re|≤ δ₀:=by
    rcases le_total 1 s.re with h | h
    · rw[max_eq_right h,sub_self,abs_zero];exact hδ₀_pos.le
    · rw[max_eq_left h,abs_of_nonpos (by linarith)];linarith[hs.1.1]
   exact lt_of_le_of_lt h1 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
 have hV:ContinuousOn (fun s:ℂ=>‖q4 s‖) R:=by
  refine ContinuousOn.norm ?_
  intro s hs;exact (qi (hRU hs)).continuousAt.continuousWithinAt
 have hW:BddAbove ((fun s:ℂ=>‖q4 s‖) '' R):=
  (hG.image_of_continuousOn hV).bddAbove
 obtain ⟨M,hM⟩:=hW;refine ⟨δ₀,max M 1,hδ₀_pos,hδ₀_le,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩;intro s hre1 hre2 him;have hsR:s∈R:=⟨⟨hre1,hre2⟩,abs_le.mp him⟩;refine ⟨hRU hsR,?_⟩;exact (hM ⟨s,hsR,rfl⟩).trans (le_max_left _ _)
lemma qp {s:ℂ} (hs:1< s.re) :
  ‖LSeries (fun n=>(vM n:ℂ)) s‖ ≤ ‖LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)‖:=by
 have ho:∀ n:ℕ,‖LSeries.term (fun k=>(vM k:ℂ)) s n‖ =(LSeries.term (fun k=>(vM k:ℂ)) (s.re:ℂ) n).re:=by
  intro n
  by_cases hn:n=0
  · simp[LSeries.term,hn]
  ·
   simp only[LSeries.term,hn,↓reduceIte,norm_div,𝒯,𝒧]
   have hK:(0:ℝ)<(n:ℝ):=𝓼.mpr (nP hn);have hΛ : 0≤ vM n:=𝒬;rw[abs_of_nonneg hΛ,← 𝒲,𝒠 hK];rw[← 𝔳 hK.le,← 𝔲,𝔱]
 have hH:Summable (fun n:ℕ =>‖LSeries.term (fun k=>(vM k:ℂ)) s n‖):=
  (𝒵 hs).norm
 have hG:Summable (fun n:ℕ =>LSeries.term (fun k=>(vM k:ℂ)) (s.re:ℂ) n):= 𝒵 (by simpa using hs)
 calc ‖LSeries (fun n=>(vM n:ℂ)) s‖
     ≤ ∑' n:ℕ,‖LSeries.term (fun k=>(vM k:ℂ)) s n‖:=
       norm_tsum_le_tsum_norm hH
   _ = ∑' n:ℕ,(LSeries.term (fun k=>(vM k:ℂ)) (s.re:ℂ) n).re:=by congr 1;ext n;exact ho n
   _=(LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)).re:=by rw[LSeries,𝔬 hG]
   _≤ ‖LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)‖:= 𝔭 _
theorem zm :
  ∃ (c_zf C_ld:ℝ),0< c_zf∧c_zf≤1/4∧0< C_ld ∧∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(𝒜 T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0 ∧‖q4 s‖≤ C_ld*(𝒜 T)^9:=by
 obtain ⟨δ₀,C_loc,hδ₀_pos,hδ₀_le,hCloc_pos,hloc⟩:=zn;have hH:0< 𝒜 4:=𝓖 (by norm_num);have hK:1≤ 𝒜 4:=by rw[𝓃 (by norm_num)];linarith[𝒿]
 let c_zf:ℝ:=min (1/(512*(10:ℝ)^20)) (min (1/4) (δ₀*(𝒜 4)^9));have hZ:0< c_zf:=lt_min (by positivity) (lt_min (by norm_num) (by positivity));have h06:c_zf≤1/4:=(min_le_right _ _).trans (min_le_left _ _);let C_ld:ℝ:=max C_loc (512*(4*(10:ℝ)^18+(10:ℝ)^20)+C_loc+2);have hV:0< C_ld:=lt_of_lt_of_le hCloc_pos (le_max_left _ _);refine ⟨c_zf,C_ld,hZ,h06,hV,?_⟩;intro T hT s hre_lo hre_hi him_le;have hO:1≤ 𝒜 T:=hK.trans (lL (by norm_num) hT);have h04:0< 𝒜 T:=by linarith
 have ho:1≤(𝒜 T)^9:=one_le_pow₀ hO
 by_cases him4:|s.im|≤4
 ·
  have hW:1 - δ₀≤ s.re:=by
   have h1:c_zf/(𝒜 T)^9≤ δ₀:=by
    have hcz:c_zf≤ δ₀*(𝒜 4)^9:=(min_le_right _ _).trans (min_le_right _ _);have h07:(𝒜 4)^9≤(𝒜 T)^9:=
     pL hH.le (lL (by norm_num) hT) 9
    rw[div_le_iff₀ (by positivity)]
    calc c_zf≤ δ₀*(𝒜 4)^9:=hcz
      _≤ δ₀*(𝒜 T)^9:=by gcongr
   linarith
  obtain ⟨hne,hb⟩:=hloc s hW hre_hi him4;refine ⟨hne,?_⟩
  calc ‖q4 s‖
      ≤ C_loc:=hb
    _≤ C_ld:=le_max_left _ _
    _≤ C_ld*(𝒜 T)^9:=le_mul_of_one_le_right hV.le ho
 ·
  push Not at him4
  have h08:𝒜 (|s.im| + 4)≤2*𝒜 T:=by
   have hsq:|s.im| + 4≤ T^2:=by nlinarith
   calc 𝒜 (|s.im| + 4)
       ≤ 𝒜 (T^2):=lL (by linarith) hsq
     _=2*𝒜 T:=by rw[𝔟];ring
  have h00:0< 𝒜 (|s.im| + 4):=by
   exact lt_of_lt_of_le (by norm_num:(0:ℝ)<2)
    (zB.le.trans (lL (by norm_num) (by linarith)))
  have h02:(𝒜 (|s.im| + 4))^9≤512*(𝒜 T)^9:=by
   calc (𝒜 (|s.im| + 4))^9
       ≤ (2*𝒜 T)^9:=pL h00.le h08 9
     _=512*(𝒜 T)^9:=by ring
  let x:ℝ:=1/((10:ℝ)^20*(𝒜 (|s.im| + 4))^9)
  have h03:0< x:=by positivity
  have hG:s≠1:=(by intro h;rw[h,one_im,abs_zero] at him4;linarith);have h05 : ‖(s-1)⁻¹‖≤1:=by
   rw[norm_inv];have h1:4≤ ‖s-1‖:=by
    have:=𝒣 (s-1)
    simp only[sub_im,one_im,sub_zero] at this;linarith
   exact inv_le_one_of_one_le₀ (by linarith)
  by_cases hsre_le:s.re≤1+x
  ·
   have hX:1-x≤ s.re:=by
    have h1:c_zf/(𝒜 T)^9≤ x:=by
     have hcz:c_zf≤1/(512*(10:ℝ)^20):=min_le_left _ _
     calc c_zf/(𝒜 T)^9
         ≤ (1/(512*(10:ℝ)^20))/(𝒜 T)^9:=by gcongr
       _=1/((10:ℝ)^20*(512*(𝒜 T)^9)):=by ring
       _≤1/((10:ℝ)^20*(𝒜 (|s.im| + 4))^9):=by gcongr
    linarith
   obtain ⟨hζne,hld⟩:=jd him4.le hX hsre_le;have hζ1ne:riemannZeta₁ s≠0:=by intro h;rw[riemannZeta_eq_inv_sub_mul hG,h,mul_zero] at hζne;exact hζne rfl
   refine ⟨hζ1ne,?_⟩;rw[qz hG hζ1ne]
   calc ‖-deriv riemannZeta s/riemannZeta s-(s-1)⁻¹‖
       ≤ ‖-deriv riemannZeta s/riemannZeta s‖ + ‖(s-1)⁻¹‖:=norm_sub_le _ _
     _≤4*(10:ℝ)^18*(𝒜 (|s.im| + 4))^9+1:=by gcongr
     _≤4*(10:ℝ)^18*(512*(𝒜 T)^9)+1:=by gcongr
     _≤(512*(4*(10:ℝ)^18+(10:ℝ)^20)+C_loc+2)*(𝒜 T)^9:=by nlinarith[hCloc_pos,ho]
     _≤ C_ld*(𝒜 T)^9:=by gcongr;exact le_max_right _ _
  ·
   push Not at hsre_le
   have hY:1< s.re:=by linarith
   have hζ1ne:riemannZeta₁ s≠0:=qA hY.le;refine ⟨hζ1ne,?_⟩;rw[qb hY];have h0c:=qp hY;have h09:LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ) =q4 (s.re:ℂ)+((s.re:ℂ)-1)⁻¹:=by
    have h:=qb (s:=(s.re:ℂ)) (by simpa using hY)
    linear_combination -h
   have h0a : ‖q4 (s.re:ℂ)‖≤ C_loc:=
    (hloc (s.re:ℂ) (by simp;linarith) (by simp[hre_hi]) (by simp)).2
   have h0b : ‖((s.re:ℂ)-1)⁻¹‖≤1/x:=(by rw[← 𝓢,← 𝓊,norm_inv,𝒯,𝒧,abs_of_pos (by linarith),one_div];exact inv_anti₀ h03 (by linarith));have h0d:1/x≤512*(10:ℝ)^20*(𝒜 T)^9:=(by simp only[x,one_div,inv_inv];nlinarith[h02])
   calc ‖LSeries (fun n=>(vM n:ℂ)) s-(s-1)⁻¹‖
       ≤ ‖LSeries (fun n=>(vM n:ℂ)) s‖ + ‖(s-1)⁻¹‖:=
         norm_sub_le _ _
     _≤ ‖LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)‖ + 1:=by gcongr
     _ = ‖q4 (s.re:ℂ)+((s.re:ℂ)-1)⁻¹‖ + 1:=by rw[h09]
     _≤(‖q4 (s.re:ℂ)‖ + ‖((s.re:ℂ)-1)⁻¹‖)+1:=by gcongr;exact norm_add_le _ _
     _≤ C_loc+512*(10:ℝ)^20*(𝒜 T)^9+1:=by linarith
     _≤(512*(4*(10:ℝ)^18+(10:ℝ)^20)+C_loc+2)*(𝒜 T)^9:=by nlinarith[hCloc_pos,ho]
     _≤ C_ld*(𝒜 T)^9:=by gcongr;exact le_max_right _ _
lemma qc {a:ℝ} (ha:0< a) (w:ℝ) :
  ∫ u:ℝ in Set.Ioi (0:ℝ),𝒞 ((↑(-2 * π*u*w))*I)*(𝒝 (-a*u):ℂ) =((a:ℂ)+(2 * π*w:ℝ)*I)⁻¹:=by
 let z:ℂ:=-((a:ℂ)+(2 * π*w:ℝ)*I);have ho:z.re<0:=by simp[z,ha]
 have heq:∀ u:ℝ,𝒞 ((↑(-2 * π*u*w))*I)*(𝒝 (-a*u):ℂ) =𝒞 (z*(u:ℂ)):=(by intro u;rw[𝒾,← 𝒽];congr 1;simp only[z];push_cast;ring);simp_rw[heq];rw[integral_exp_mul_complex_Ioi ho 0];simp only[𝔯,mul_zero,𝔺,z,neg_div_neg_eq,one_div]
lemma qC {c:ℝ} (hc:0< c) :
  Integrable (fun t:ℝ =>(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
 have ho:∀ t:ℝ,‖(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹‖ ≤ (c*(c^2+t^2))⁻¹:=by
  intro t;rw[norm_inv,norm_mul,norm_mul];have h0:c≤ ‖(c:ℂ)+(t:ℂ)*I‖:=by
   have:=𝒳 ((c:ℂ)+(t:ℂ)*I)
   simpa[abs_of_pos hc] using this
  have h1:𝒡 (c^2+t^2)≤ ‖(c:ℂ)+1+(t:ℂ)*I‖:=(by rw[𝓌,𝓅];apply 𝒺;simp only[add_re,ofReal_re,one_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,add_im,one_im,mul_im,mul_one,zero_add];nlinarith);have h2:𝒡 (c^2+t^2)≤ ‖(c:ℂ)+2+(t:ℂ)*I‖:=(by rw[𝓌,𝓅];apply 𝒺;simp only[add_re,ofReal_re,re_ofNat,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,add_im,im_ofNat,mul_im,mul_one,zero_add];nlinarith);have hsq:c*(c^2+t^2) ≤ ‖(c:ℂ)+(t:ℂ)*I‖ * ‖(c:ℂ)+1+(t:ℂ)*I‖ *‖(c:ℂ)+2+(t:ℂ)*I‖:=by
   have hH:c^2+t^2 ≤ ‖(c:ℂ)+1+(t:ℂ)*I‖ * ‖(c:ℂ)+2+(t:ℂ)*I‖:=by
    calc c^2+t^2
        = 𝒡 (c^2+t^2)*𝒡 (c^2+t^2):=
          (𝓋 (by positivity)).symm
      _≤ ‖(c:ℂ)+1+(t:ℂ)*I‖ * ‖(c:ℂ)+2+(t:ℂ)*I‖:=
          mul_le_mul h1 h2 (𝓏 _) (norm_nonneg _)
   calc c*(c^2+t^2)
       ≤ ‖(c:ℂ)+(t:ℂ)*I‖ *(‖(c:ℂ)+1+(t:ℂ)*I‖ * ‖(c:ℂ)+2+(t:ℂ)*I‖):=
         mul_le_mul h0 hH (by positivity) (norm_nonneg _)
     _=_:=by ring
  exact inv_anti₀ (by positivity) hsq
 have hK:Integrable (fun t:ℝ=>(c*(c^2+t^2))⁻¹):=by
  have h1:Integrable (fun t:ℝ=>(1+(t/c)^2)⁻¹):=by
   simpa[div_eq_mul_inv,mul_comm] using
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')
  have h2:Integrable (fun t:ℝ=>(c^3)⁻¹ * (1+(t/c)^2)⁻¹):=h1.const_mul _;refine h2.congr (Eventually.of_forall fun t=>?_);field_simp[hc.ne']
 refine hK.mono' ?_ (Eventually.of_forall ho);have hG:Continuous (fun t:ℝ =>(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
  refine Continuous.inv₀ (by fun_prop) fun t=>?_
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
  · intro h;have:=congr_arg 𝒪 h;simp at this;linarith
 exact hG.aestronglyMeasurable
lemma jO {c:ℝ} (hc:1< c) :
  Integrable (fun t:ℝ =>(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
 have hc0:0< c:=by linarith
 have h3:=(qC hc0).norm.const_mul (c-1)⁻¹;refine h3.mono' ?_ (Eventually.of_forall fun t=>?_)
 ·
  have ho:Continuous (fun t:ℝ =>(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
   refine Continuous.inv₀ (by fun_prop) fun t=>?_
   refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
   · intro h;have:=congr_arg 𝒪 h;simp at this;linarith
  exact ho.aestronglyMeasurable
 ·
  have hG:((c:ℂ)-1+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I)*((c:ℂ)+2+(t:ℂ)*I) =((c:ℂ)-1+(t:ℂ)*I) *(((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by ring
  rw[hG,mul_inv,norm_mul,norm_inv];have hH:c-1≤ ‖(c:ℂ)-1+(t:ℂ)*I‖:=by
   have:=𝒳 ((c:ℂ)-1+(t:ℂ)*I)
   simpa[abs_of_pos (show 0< c-1 by linarith)] using this
  gcongr
noncomputable def qk (c u:ℝ):ℂ:=
 if 0≤ u then (((1/2:ℝ)*𝒝 (-c*u)*(1-𝒝 (-u))^2:ℝ):ℂ) else 0
lemma zU (c:ℝ):Continuous (qk c):=by
 unfold qk;refine continuous_if_le continuous_const continuous_id
  (by fun_prop:Continuous fun u:ℝ =>(((1/2:ℝ)*𝒝 (-c*u)*(1-𝒝 (-u))^2:ℝ):ℂ)).continuousOn
  continuousOn_const ?_
 intro u hu;rw[← hu];simp
lemma zY {c:ℝ} (hc:0< c):Integrable (qk c):=by
 have hG:IntegrableOn (qk c) (Set.Ioi 0):=by
  have h1:IntegrableOn (fun u:ℝ=>(𝒝 (-c*u):ℂ)) (Set.Ioi 0):=
   𝒶.integrable_comp (integrableOn_exp_mul_Ioi (a:=-c) (by linarith) 0)
  have h2:IntegrableOn (fun u:ℝ=>(𝒝 (-(c+1)*u):ℂ)) (Set.Ioi 0):=
   𝒶.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+1)) (by linarith) 0)
  have h3:IntegrableOn (fun u:ℝ=>(𝒝 (-(c+2)*u):ℂ)) (Set.Ioi 0):=
   𝒶.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+2)) (by linarith) 0)
  have hH:IntegrableOn
    (fun u:ℝ=>((1/2:ℝ):ℂ)*((𝒝 (-c*u):ℂ) -
     2*(𝒝 (-(c+1)*u):ℂ)+(𝒝 (-(c+2)*u):ℂ)))
    (Set.Ioi 0):=((h1.sub (h2.const_mul (2:ℂ))).add h3).const_mul ((1/2:ℝ):ℂ)
  refine hH.congr_fun (fun u hu=>?_) measurableSet_Ioi;have hu0:0≤ u:=le_of_lt (𝓠.mp hu);simp only[qk,hu0,↓reduceIte];have he1:𝒝 (-c*u)*𝒝 (-u)=𝒝 (-(c+1)*u):=by rw[← 𝒤];congr 1;ring
  have he2:𝒝 (-c*u)*𝒝 (-u)^2=𝒝 (-(c+2)*u):=(by rw[sq,← 𝒤,← 𝒤];congr 1;ring);have hK:(1/2:ℝ)*𝒝 (-c*u)*(1-𝒝 (-u))^2 =(1/2:ℝ)*(𝒝 (-c*u)-2*𝒝 (-(c+1)*u)+𝒝 (-(c+2)*u)):=(by rw[← he1,← he2];ring);exact_mod_cast hK.symm
 have hO:IntegrableOn (qk c) (Set.Ioi 0)ᶜ:=by
  have h0:IntegrableOn (fun _:ℝ=>(0:ℂ)) (Set.Ioi 0)ᶜ:=integrableOn_zero;refine h0.congr_fun (fun u hu=>?_) measurableSet_Ioi.compl;have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
  · simp[qk]
  · simp[qk,not_le.mpr hlt]
 have ho:IntegrableOn (qk c) (Set.Ioi 0∪(Set.Ioi 0)ᶜ):=
  integrableOn_union.mpr ⟨hG,hO⟩
 rwa[𝓈,integrableOn_univ] at ho
lemma ju {c:ℝ} (hc:0< c) (w:ℝ) :
  𝓕 (qk c) w =(((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹:=by
 rw[𝓜];have ho:∫ u:ℝ,𝒞 (↑(-2 * π*u*w)*I) • qk c u =∫ u:ℝ in Set.Ioi (0:ℝ),𝒞 (↑(-2 * π*u*w)*I)*qk c u:=by
  have hG:Integrable (fun u:ℝ =>𝒞 (↑(-2 * π*u*w)*I)*qk c u):=by
   refine (zY hc).norm.mono' ?_ (Eventually.of_forall fun u=>?_)
   · exact ((by fun_prop:Continuous fun u:ℝ =>𝒞 (↑(-2 * π*u*w)*I)).mul (zU c)).aestronglyMeasurable
   · rw[norm_mul,𝓬,one_mul]
  simp_rw[smul_eq_mul]
  conv_lhs =>
   rw[← Measure.restrict_univ (μ:=volume),← 𝓈 (Set.Ioi (0:ℝ))]
  rw[setIntegral_union disjoint_compl_right measurableSet_Ioi.compl
    hG.integrableOn hG.integrableOn]
  have h0:∫ u:ℝ in (Set.Ioi (0:ℝ))ᶜ,𝒞 (↑(-2 * π*u*w)*I)*qk c u=0:=by
   refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=>?_
   have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
   · simp[qk]
   · simp[qk,not_le.mpr hlt]
  rw[h0,add_zero]
 rw[ho];have hO:𝔧
   (fun u:ℝ=>𝒞 (↑(-2 * π*u*w)*I)*qk c u)
   (fun u:ℝ=>((1/2:ℝ):ℂ)*((𝒞 (↑(-2 * π*u*w)*I)*(𝒝 (-c*u):ℂ) -
     2*(𝒞 (↑(-2 * π*u*w)*I)*(𝒝 (-(c+1)*u):ℂ))) +𝒞 (↑(-2 * π*u*w)*I)*(𝒝 (-(c+2)*u):ℂ)))
   (Set.Ioi 0):=by
  intro u hu;have hu0:0≤ u:=le_of_lt (𝓠.mp hu);simp only[qk,hu0,↓reduceIte];have hH:(1/2:ℝ)*𝒝 (-c*u)*(1-𝒝 (-u))^2 =(1/2:ℝ)*(𝒝 (-c*u)-2*𝒝 (-(c+1)*u)+𝒝 (-(c+2)*u)):=by
   have he1:𝒝 (-c*u)*𝒝 (-u)=𝒝 (-(c+1)*u):=(by rw[← 𝒤];congr 1;ring);have he2:𝒝 (-c*u)*𝒝 (-u)^2=𝒝 (-(c+2)*u):=(by rw[sq,← 𝒤,← 𝒤];congr 1;ring);rw[← he1,← he2];ring
  rw[hH];push_cast;ring
 rw[setIntegral_congr_fun measurableSet_Ioi hO,integral_const_mul];have hi:∀ a:ℝ,0< a → IntegrableOn (fun u:ℝ=>𝒞 (↑(-2 * π*u*w)*I) *(𝒝 (-a*u):ℂ)) (Set.Ioi 0):=by
  intro a ha;have h1:=integrableOn_exp_mul_complex_Ioi
   (a:=-((a:ℂ)+(2 * π*w:ℝ)*I)) (by simp[ha]) 0
  refine h1.congr_fun (fun u _=>?_) measurableSet_Ioi;dsimp only;rw[𝒾,← 𝒽];congr 1;push_cast;ring
 have hi1:=hi c hc;have hi2:=hi (c+1) (by linarith);have hi3:=hi (c+2) (by linarith);have hK:IntegrableOn (fun u:ℝ=>2*(𝒞 (↑(-2 * π*u*w)*I) *(𝒝 (-(c+1)*u):ℂ))) (Set.Ioi 0):=hi2.const_mul 2;have hV:IntegrableOn (fun u:ℝ =>𝒞 (↑(-2 * π*u*w)*I)*(𝒝 (-c*u):ℂ) -
   2*(𝒞 (↑(-2 * π*u*w)*I)*(𝒝 (-(c+1)*u):ℂ)))
   (Set.Ioi 0):=hi1.sub hK
 rw[integral_add hV hi3,integral_sub hi1 hK,integral_const_mul,qc hc w,qc (by linarith:0< c+1) w,qc (by linarith:0< c+2) w];set s:ℂ:=(c:ℂ)+(2 * π*w:ℝ)*I;have hs0:s≠0:=by intro h;have:=congr_arg 𝒪 h;simp[s] at this;linarith
 have hs1:s+1≠0:=by intro h;have:=congr_arg 𝒪 h;simp[s] at this;linarith
 have hs2:s+2≠0:=by intro h;have:=congr_arg 𝒪 h;simp[s] at this;linarith
 have h1:((c+1:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+1:=(by simp only[s];push_cast;ring);have h2:((c+2:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+2:=(by simp only[s];push_cast;ring);have h3:(c:ℂ)+1+(2 * π*w:ℝ)*I=s+1:=by simp only[s];ring
 have h4:(c:ℂ)+2+(2 * π*w:ℝ)*I=s+2:=by simp only[s];ring
 rw[h1,h2,h3,h4];push_cast;field_simp[hs0,hs1,hs2];ring
lemma jU {c:ℝ} (hc:0< c) {x:ℝ} (hx:0< x) {n:ℕ} (hn:1≤ n) :
  (2 * π : ℂ)⁻¹ * ∫ t:ℝ,(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I)*(n:ℂ)^(-((c:ℂ)+(t:ℂ)*I)) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)) =if (n:ℝ)≤ x then (((1/2:ℝ)*(x-(n:ℝ))^2:ℝ):ℂ) else 0:=by
 have hG:Integrable (𝓕 (qk c)):=by
  have h05 : 𝓕 (qk c)=fun w:ℝ =>(((c:ℂ)+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+1+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+2+((2 * π*w:ℝ):ℂ)*I))⁻¹:=(by ext w;exact ju hc w);rw[h05];exact (qC hc).comp_mul_left' (by positivity:(2 * π : ℝ)≠0)
 have h06:=(zU c).fourierInv_fourier_eq (zY hc) hG;have ho:(0:ℝ)<(n:ℝ):=by positivity
 let u:ℝ:=𝒜 (x/(n:ℝ));have hK:=congr_fun h06 u;rw[𝔈] at hK;simp only[RCLike.inner_apply,conj_trivial,smul_eq_mul] at hK;simp_rw[ju hc] at hK;have h07:∫ w:ℝ,𝒞 (↑(2 * π*(u*w))*I) *(((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹ =(2 * π : ℝ)⁻¹ • ∫ t:ℝ,𝒞 (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹:=by
  have hV:=Measure.integral_comp_mul_left
   (fun t:ℝ=>𝒞 (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹)
   (2 * π)
  rw[abs_of_pos (by positivity:(0:ℝ)<(2 * π)⁻¹)] at hV
  convert hV using 1
  congr 1;ext w;congr 1;congr 1;push_cast;ring
 have hX:(2 * π : ℂ)⁻¹ * ∫ t:ℝ,𝒞 (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹ = qk c u:=(by rw[← hK,h07,𝔄];push_cast;rfl);let A:ℂ:=((x:ℝ)^(c+2)*(n:ℝ)^(-c):ℝ);have hH:=congr_arg (fun z:ℂ=>A*z) hX;rw[← mul_assoc,mul_comm A _,mul_assoc,← integral_const_mul] at hH;have hO:∀ t:ℝ,A*(𝒞 (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹) =(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I)*(n:ℂ)^(-((c:ℂ)+(t:ℂ)*I)) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by
  intro t;rw[div_eq_mul_inv,← mul_assoc];congr 1;have hY:(x:ℂ)≠0:=𝓎.mpr hx.ne';have hZ:(n:ℂ)≠0:=𝓒.mpr (by omega);rw[𝒸 hY,𝒸 hZ,← 𝒽];have h00:𝔘 (x:ℂ)=(𝒜 x:ℂ):=(𝓣 hx.le).symm;have h02:𝔘 (n:ℂ)=(𝒜 (n:ℝ):ℂ):=by rw[← 𝒲,𝓣 ho.le]
  rw[h00,h02];have hA:A=𝒞 ((𝒜 x:ℂ)*((c:ℂ)+2)+(𝒜 (n:ℝ):ℂ)*(-(c:ℂ))):=by simp only[A,𝒩 hx,𝒩 ho,← 𝒤];rw[𝒾];congr 1;push_cast;ring
  rw[hA,← 𝒽];congr 1;have h03:u=𝒜 x-𝒜 (n:ℝ):=𝓁 hx.ne' ho.ne';rw[h03];push_cast;ring
 simp_rw[hO] at hH;rw[hH]
 by_cases hnx:(n:ℝ)≤ x
 ·
  have h04:0≤ u:=𝒥 ((one_le_div ho).mpr hnx)
  simp only[qk,h04,hnx,↓reduceIte,A];rw[← 𝔂];congr 1;have h1:𝒝 (-c*u)=x^(-c)*(n:ℝ)^c:=by rw[show u=𝒜 x-𝒜 (n:ℝ) from 𝓁 hx.ne' ho.ne',𝒩 hx,𝒩 ho,← 𝒤];congr 1;ring
  have h2:𝒝 (-u)=(n:ℝ)/x:=(by rw[show u=𝒜 (x/(n:ℝ)) from rfl,𝒼,𝓺 (div_pos hx ho),inv_div]);rw[h1,h2];have h3:x^(c+2)*(n:ℝ)^(-c)*(x^(-c)*(n:ℝ)^c)=x^2:=by
   have hx1:x^(c+2)*x^(-c)=x^(2:ℝ):=(by rw[← 𝓇 hx];congr 1;ring);have hn1:(n:ℝ)^(-c)*(n:ℝ)^c=1:=(by rw[← 𝓇 ho,neg_add_cancel,𝕐])
   calc x^(c+2)*(n:ℝ)^(-c)*(x^(-c)*(n:ℝ)^c)
       = (x^(c+2)*x^(-c))*((n:ℝ)^(-c)*(n:ℝ)^c):=by ring
     _=x^(2:ℝ)*1:=by rw[hx1,hn1]
     _=x^2:=by rw[mul_one,𝓵]
  have h4:x^2*(1-(n:ℝ)/x)^2=(x-(n:ℝ))^2:=(by field_simp[hx.ne'])
  calc x^(c+2)*(n:ℝ)^(-c)*((1/2:ℝ)*(x^(-c)*(n:ℝ)^c)*(1-(n:ℝ)/x)^2)
      = (1/2:ℝ)*(x^(c+2)*(n:ℝ)^(-c)*(x^(-c)*(n:ℝ)^c))*(1-(n:ℝ)/x)^2:=by ring
    _=(1/2:ℝ)*(x^2*(1-(n:ℝ)/x)^2):=by rw[h3];ring
    _=(1/2:ℝ)*(x-(n:ℝ))^2:=by rw[h4]
 ·
  have hW : ¬ 0≤ u:=by
   push Not at hnx ⊢;exact 𝕘 (div_pos hx ho) ((div_lt_one ho).mpr hnx)
  simp[qk,hW,hnx]
noncomputable def ql (c u:ℝ):ℂ:=
 if 0≤ u then (((1/6:ℝ)*𝒝 (-(c-1)*u)*(1-𝒝 (-u))^3:ℝ):ℂ) else 0
lemma zT (c:ℝ):Continuous (ql c):=by
 unfold ql;refine continuous_if_le continuous_const continuous_id
  (by fun_prop:Continuous fun u:ℝ =>(((1/6:ℝ)*𝒝 (-(c-1)*u)*(1-𝒝 (-u))^3:ℝ):ℂ)).continuousOn
  continuousOn_const ?_
 intro u hu;rw[← hu];simp
lemma zW {c:ℝ} (hc:1< c):Integrable (ql c):=by
 have hG:IntegrableOn (ql c) (Set.Ioi 0):=by
  have h0:IntegrableOn (fun u:ℝ=>(𝒝 (-(c-1)*u):ℂ)) (Set.Ioi 0):=
   𝒶.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c-1)) (by linarith) 0)
  have h1:IntegrableOn (fun u:ℝ=>(𝒝 (-c*u):ℂ)) (Set.Ioi 0):=
   𝒶.integrable_comp (integrableOn_exp_mul_Ioi (a:=-c) (by linarith) 0)
  have h2:IntegrableOn (fun u:ℝ=>(𝒝 (-(c+1)*u):ℂ)) (Set.Ioi 0):=
   𝒶.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+1)) (by linarith) 0)
  have h3:IntegrableOn (fun u:ℝ=>(𝒝 (-(c+2)*u):ℂ)) (Set.Ioi 0):=
   𝒶.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+2)) (by linarith) 0)
  have hH:IntegrableOn
    (fun u:ℝ=>((1/6:ℝ):ℂ)*(((𝒝 (-(c-1)*u):ℂ) -
     3*(𝒝 (-c*u):ℂ)+3*(𝒝 (-(c+1)*u):ℂ)) -
     (𝒝 (-(c+2)*u):ℂ)))
    (Set.Ioi 0):=
   (((h0.sub (h1.const_mul (3:ℂ))).add (h2.const_mul (3:ℂ))).sub h3).const_mul ((1/6:ℝ):ℂ)
  refine hH.congr_fun (fun u hu=>?_) measurableSet_Ioi;have hu0:0≤ u:=le_of_lt (𝓠.mp hu);simp only[ql,hu0,↓reduceIte];have hK:(1/6:ℝ)*𝒝 (-(c-1)*u)*(1-𝒝 (-u))^3 =(1/6:ℝ)*(𝒝 (-(c-1)*u)-3*𝒝 (-c*u) +3*𝒝 (-(c+1)*u)-𝒝 (-(c+2)*u)):=by
   have e1:𝒝 (-(c-1)*u)*𝒝 (-u)=𝒝 (-c*u):=(by rw[← 𝒤];congr 1;ring);have e2:𝒝 (-(c-1)*u)*𝒝 (-u)^2=𝒝 (-(c+1)*u):=(by rw[sq,← 𝒤,← 𝒤];congr 1;ring);have e3:𝒝 (-(c-1)*u)*𝒝 (-u)^3=𝒝 (-(c+2)*u):=(by rw[pow_three,← 𝒤,← 𝒤,← 𝒤];congr 1;ring);rw[← e1,← e2,← e3];ring
  exact_mod_cast hK.symm
 have hO:IntegrableOn (ql c) (Set.Ioi 0)ᶜ:=by
  have h0:IntegrableOn (fun _:ℝ=>(0:ℂ)) (Set.Ioi 0)ᶜ:=integrableOn_zero;refine h0.congr_fun (fun u hu=>?_) measurableSet_Ioi.compl;have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
  · simp[ql]
  · simp[ql,not_le.mpr hlt]
 have ho:IntegrableOn (ql c) (Set.Ioi 0∪(Set.Ioi 0)ᶜ):=
  integrableOn_union.mpr ⟨hG,hO⟩
 rwa[𝓈,integrableOn_univ] at ho
lemma jt {c:ℝ} (hc:1< c) (w:ℝ) :
  𝓕 (ql c) w =(((c:ℂ)-1+(2 * π*w:ℝ)*I) *((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹:=by
 rw[𝓜];have ho:∫ u:ℝ,𝒞 (↑(-2 * π*u*w)*I) • ql c u =∫ u:ℝ in Set.Ioi (0:ℝ),𝒞 (↑(-2 * π*u*w)*I)*ql c u:=by
  have hG:Integrable (fun u:ℝ =>𝒞 (↑(-2 * π*u*w)*I)*ql c u):=by
   refine (zW hc).norm.mono' ?_ (Eventually.of_forall fun u=>?_)
   · exact ((by fun_prop:Continuous fun u:ℝ =>𝒞 (↑(-2 * π*u*w)*I)).mul (zT c)).aestronglyMeasurable
   · rw[norm_mul,𝓬,one_mul]
  simp_rw[smul_eq_mul]
  conv_lhs =>
   rw[← Measure.restrict_univ (μ:=volume),← 𝓈 (Set.Ioi (0:ℝ))]
  rw[setIntegral_union disjoint_compl_right measurableSet_Ioi.compl
    hG.integrableOn hG.integrableOn]
  have h0:∫ u:ℝ in (Set.Ioi (0:ℝ))ᶜ,𝒞 (↑(-2 * π*u*w)*I)*ql c u=0:=by
   refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=>?_
   have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
   · simp[ql]
   · simp[ql,not_le.mpr hlt]
  rw[h0,add_zero]
 rw[ho];have hX:𝔧
   (fun u:ℝ=>𝒞 (↑(-2 * π*u*w)*I)*ql c u)
   (fun u:ℝ=>((1/6:ℝ):ℂ)*(((𝒞 (↑(-2 * π*u*w)*I)*(𝒝 (-(c-1)*u):ℂ) -
     3*(𝒞 (↑(-2 * π*u*w)*I)*(𝒝 (-c*u):ℂ))) +3*(𝒞 (↑(-2 * π*u*w)*I)*(𝒝 (-(c+1)*u):ℂ))) - 𝒞 (↑(-2 * π*u*w)*I)*(𝒝 (-(c+2)*u):ℂ)))
   (Set.Ioi 0):=by
  intro u hu;have hu0:0≤ u:=le_of_lt (𝓠.mp hu);simp only[ql,hu0,↓reduceIte];have hH:(1/6:ℝ)*𝒝 (-(c-1)*u)*(1-𝒝 (-u))^3 =(1/6:ℝ)*(𝒝 (-(c-1)*u)-3*𝒝 (-c*u) +3*𝒝 (-(c+1)*u)-𝒝 (-(c+2)*u)):=by
   have e1:𝒝 (-(c-1)*u)*𝒝 (-u)=𝒝 (-c*u):=(by rw[← 𝒤];congr 1;ring);have e2:𝒝 (-(c-1)*u)*𝒝 (-u)^2=𝒝 (-(c+1)*u):=(by rw[sq,← 𝒤,← 𝒤];congr 1;ring);have e3:𝒝 (-(c-1)*u)*𝒝 (-u)^3=𝒝 (-(c+2)*u):=(by rw[pow_three,← 𝒤,← 𝒤,← 𝒤];congr 1;ring);rw[← e1,← e2,← e3];ring
  rw[hH];push_cast;ring
 rw[setIntegral_congr_fun measurableSet_Ioi hX,integral_const_mul];have hi:∀ a:ℝ,0< a → IntegrableOn (fun u:ℝ=>𝒞 (↑(-2 * π*u*w)*I) *(𝒝 (-a*u):ℂ)) (Set.Ioi 0):=by
  intro a ha;have h1:=integrableOn_exp_mul_complex_Ioi
   (a:=-((a:ℂ)+(2 * π*w:ℝ)*I)) (by simp[ha]) 0
  refine h1.congr_fun (fun u _=>?_) measurableSet_Ioi;dsimp only;rw[𝒾,← 𝒽];congr 1;push_cast;ring
 have hi0:=hi (c-1) (by linarith);have hi1:=hi c (by linarith);have hi2:=hi (c+1) (by linarith);have hi3:=hi (c+2) (by linarith);have hK:IntegrableOn (fun u:ℝ=>3*(𝒞 (↑(-2 * π*u*w)*I) *(𝒝 (-c*u):ℂ))) (Set.Ioi 0):=hi1.const_mul 3;have hO:IntegrableOn (fun u:ℝ=>3*(𝒞 (↑(-2 * π*u*w)*I) *(𝒝 (-(c+1)*u):ℂ))) (Set.Ioi 0):=hi2.const_mul 3;have hV:IntegrableOn (fun u:ℝ =>𝒞 (↑(-2 * π*u*w)*I)*(𝒝 (-(c-1)*u):ℂ) -
   3*(𝒞 (↑(-2 * π*u*w)*I)*(𝒝 (-c*u):ℂ)))
   (Set.Ioi 0):=hi0.sub hK
 have hW:IntegrableOn (fun u:ℝ =>(𝒞 (↑(-2 * π*u*w)*I)*(𝒝 (-(c-1)*u):ℂ) -
    3*(𝒞 (↑(-2 * π*u*w)*I)*(𝒝 (-c*u):ℂ))) +3*(𝒞 (↑(-2 * π*u*w)*I)*(𝒝 (-(c+1)*u):ℂ)))
   (Set.Ioi 0):=hV.add hO
 rw[integral_sub hW hi3,integral_add hV hO,integral_sub hi0 hK,integral_const_mul,integral_const_mul,qc (by linarith:0< c-1) w,qc (by linarith:0< c) w,qc (by linarith:0< c+1) w,qc (by linarith:0< c+2) w];set s:ℂ:=(c:ℂ)+(2 * π*w:ℝ)*I;have hY:s-1≠0:=by intro h;have:=congr_arg 𝒪 h;simp[s] at this;linarith
 have hs0:s≠0:=by intro h;have:=congr_arg 𝒪 h;simp[s] at this;linarith
 have hs1:s+1≠0:=by intro h;have:=congr_arg 𝒪 h;simp[s] at this;linarith
 have hs2:s+2≠0:=by intro h;have:=congr_arg 𝒪 h;simp[s] at this;linarith
 have e0:((c-1:ℝ):ℂ)+(2 * π*w:ℝ)*I=s-1:=(by simp only[s];push_cast;ring);have e1:((c+1:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+1:=(by simp only[s];push_cast;ring);have e2:((c+2:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+2:=(by simp only[s];push_cast;ring);have f0:(c:ℂ)-1+(2 * π*w:ℝ)*I=s-1:=by simp only[s];ring
 have f1:(c:ℂ)+1+(2 * π*w:ℝ)*I=s+1:=by simp only[s];ring
 have f2:(c:ℂ)+2+(2 * π*w:ℝ)*I=s+2:=by simp only[s];ring
 rw[e0,e1,e2,f0,f1,f2];push_cast;field_simp[hY,hs0,hs1,hs2];ring
lemma jX {c:ℝ} (hc:1< c) {x:ℝ} (hx:1≤ x) :
  (2 * π : ℂ)⁻¹ * ∫ t:ℝ,((c:ℂ)+(t:ℂ)*I-1)⁻¹ *(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)) =(((1/6:ℝ)*(x-1)^3:ℝ):ℂ):=by
 have hG:Integrable (𝓕 (ql c)):=by
  have hZ : 𝓕 (ql c)=fun w:ℝ =>(((c:ℂ)-1+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+1+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+2+((2 * π*w:ℝ):ℂ)*I))⁻¹:=(by ext w;exact jt hc w);rw[hZ];exact (jO hc).comp_mul_left' (by positivity:(2 * π : ℝ)≠0)
 have h00:=(zT c).fourierInv_fourier_eq (zW hc) hG;have ho:0< x:=by linarith
 let u:ℝ:=𝒜 x;have hW:0≤ u:=𝒥 hx;have hK:=congr_fun h00 u;rw[𝔈] at hK;simp only[RCLike.inner_apply,conj_trivial,smul_eq_mul] at hK;simp_rw[jt hc] at hK;have h02:∫ w:ℝ,𝒞 (↑(2 * π*(u*w))*I) *(((c:ℂ)-1+(2 * π*w:ℝ)*I) *((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹ =(2 * π : ℝ)⁻¹ • ∫ t:ℝ,𝒞 (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹:=by
  have hV:=Measure.integral_comp_mul_left
   (fun t:ℝ=>𝒞 (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹)
   (2 * π)
  rw[abs_of_pos (by positivity:(0:ℝ)<(2 * π)⁻¹)] at hV
  convert hV using 1
  congr 1;ext w;congr 1;congr 1;push_cast;ring
 have hX:(2 * π : ℂ)⁻¹ * ∫ t:ℝ,𝒞 (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹ = ql c u:=(by rw[← hK,h02,𝔄];push_cast;rfl);let A:ℂ:=((x:ℝ)^(c+2):ℝ);have hH:=congr_arg (fun z:ℂ=>A*z) hX;rw[← mul_assoc,mul_comm A _,mul_assoc,← integral_const_mul] at hH;have hO:∀ t:ℝ,A*(𝒞 (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹) =((c:ℂ)+(t:ℂ)*I-1)⁻¹ *(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by
  intro t;have hY:(x:ℂ)≠0:=𝓎.mpr ho.ne';have h03:A*𝒞 (↑(u*t)*I) =(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I):=by rw[𝒸 hY,← 𝓣 ho.le];simp only[A,𝒩 ho,𝒾,← 𝒽];congr 1;simp only[u];push_cast;ring
  have h04:((c:ℂ)-1+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I)*((c:ℂ)+2+(t:ℂ)*I) =((c:ℂ)+(t:ℂ)*I-1) *(((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by ring
  rw[h04,mul_inv,← mul_assoc,h03,div_eq_mul_inv];ring
 simp_rw[hO] at hH;rw[hH];simp only[ql,hW,↓reduceIte,A];rw[← 𝔂];congr 1;have h1:𝒝 (-(c-1)*u)=x^(1-c):=by rw[𝒩 ho];congr 1;simp only[u];ring
 have h2:𝒝 (-u)=x⁻¹:=(by rw[𝒼,𝓺 ho]);rw[h1,h2];have h3:x^(c+2)*x^(1-c)=x^3:=by
  rw[← 𝓇 ho,show (c+2)+(1-c)=(3:ℝ) by ring]
  norm_cast
 have h4:x^3*(1-x⁻¹)^3=(x-1)^3:=(by field_simp[ho.ne'])
 calc x^(c+2)*((1/6:ℝ)*x^(1-c)*(1-x⁻¹)^3)
     = (1/6:ℝ)*(x^(c+2)*x^(1-c))*(1-x⁻¹)^3:=by ring
   _=(1/6:ℝ)*(x^3*(1-x⁻¹)^3):=by rw[h3];ring
   _=(1/6:ℝ)*(x-1)^3:=by rw[h4]
noncomputable def z2 (x:ℝ):ℝ:=
 ∑ n∈𝒢 1 (𝒰 x),(1/2:ℝ)*vM n*(x-(n:ℝ))^2
noncomputable def q6 (x:ℝ) (s:ℂ):ℂ:=
 q4 s*(x:ℂ)^(s+2)/(s*(s+1)*(s+2))
lemma j5 {c x:ℝ} (hc:1< c) (hx:1≤ x) :
  (((z2 x-(1/6:ℝ)*(x-1)^3:ℝ):ℂ)) =(2 * π : ℂ)⁻¹ * ∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I):=by
 have hG:0< x:=by linarith
 have hc0:0< c:=by linarith
 let K:ℂ→ ℂ:=fun s=>(x:ℂ)^(s+2)/(s*(s+1)*(s+2));let F:ℕ→ ℝ→ ℂ:=fun n t =>LSeries.term (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) n *K ((c:ℂ)+(t:ℂ)*I);have hX:∀ n:ℕ,AEStronglyMeasurable (F n) volume:=by
  intro n
  by_cases hn:n=0
  ·
   have h0:F n=fun _=>0:=by ext t;simp[F,LSeries.term,hn]
   rw[h0];exact aestronglyMeasurable_const
  ·
   have h00:Continuous (F n):=by
    simp only[F,LSeries.term,hn,↓reduceIte,K];have h1:Continuous (fun t:ℝ=>(n:ℂ)^((c:ℂ)+(t:ℂ)*I)):=by have h04:(n:ℂ)∈slitPlane:=Or.inl (by simp;exact nP hn);refine Continuous.cpow continuous_const (by fun_prop) (fun _=>h04)
    have h2:Continuous (fun t:ℝ=>(x:ℂ)^((c:ℂ)+(t:ℂ)*I+2)):=(by have hH:(x:ℂ)∈slitPlane:=Or.inl (by simp[hG]);refine Continuous.cpow continuous_const (by fun_prop) (fun _=>hH));have h0d:∀ t:ℝ,(n:ℂ)^((c:ℂ)+(t:ℂ)*I)≠0:=(by intro t;rw[𝒸 (𝓒.mpr hn)];exact 𝔾 _);have h0e:∀ t:ℝ,((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I+1)*((c:ℂ)+(t:ℂ)*I+2)≠0:=by
     intro t;refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
     · intro h;have:=congr_arg 𝒪 h;simp at this;linarith
    exact (continuous_const.div h1 h0d).mul (h2.div (by fun_prop) h0e)
   exact h00.aestronglyMeasurable
 have hO:Integrable (fun t:ℝ=>‖K ((c:ℂ)+(t:ℂ)*I)‖):=by
  have h06:∀ t:ℝ,‖K ((c:ℂ)+(t:ℂ)*I)‖ =x^(c+2) * ‖(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹‖:=by
   intro t;simp only[K,norm_div,norm_inv];rw[𝒠 hG,div_eq_mul_inv];have hre:((c:ℂ)+(t:ℂ)*I+2).re=c+2:=by simp
   have h0f:((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I+1) *((c:ℂ)+(t:ℂ)*I+2) =((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I):=by ring
   rw[hre,h0f]
  simp_rw[h06];exact (qC hc0).norm.const_mul _
 have ho:(∑' n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ)≠⊤:=by
  let M:ℝ:=∫ t:ℝ,‖K ((c:ℂ)+(t:ℂ)*I)‖;have h0a:0≤ M:=integral_nonneg fun _=>norm_nonneg _;have h02:∀ n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ =𝓙 (‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ * M):=by
   intro n;have h07:∀ t:ℝ,‖F n t‖ =‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ *‖K ((c:ℂ)+(t:ℂ)*I)‖:=by
    intro t;simp only[F,norm_mul];congr 1
    by_cases hn:n=0
    · simp[LSeries.term,hn]
    ·
     simp only[LSeries.term,hn,↓reduceIte,norm_div]
     have h05:(0:ℝ)<(n:ℝ):=𝓼.mpr (nP hn);rw[← 𝒲,𝒠 h05,𝒠 h05];simp
   simp_rw[← ofReal_norm,h07];rw[𝔁 (norm_nonneg _)];have h1:∀ t:ℝ,𝓙
     (‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ *‖K ((c:ℂ)+(t:ℂ)*I)‖) =𝓙 ‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ *𝓙 ‖K ((c:ℂ)+(t:ℂ)*I)‖:=fun t =>𝔁 (norm_nonneg _)
   simp_rw[h1,lintegral_const_mul' _ _ 𝓶];congr 1;rw[← ofReal_integral_eq_lintegral_ofReal hO (Eventually.of_forall fun _=>norm_nonneg _)]
  simp_rw[h02];have h0b:Summable (fun n:ℕ =>‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ * M):=
   (𝒵 (s:=(c:ℂ)) (by simpa using hc)).norm.mul_right M
  rw[← 𝔩 (fun n=>mul_nonneg (norm_nonneg _) h0a) h0b];exact 𝓶
 have hY:=integral_tsum hX ho;have hV:∀ n:ℕ,(2 * π : ℂ)⁻¹ * ∫ t:ℝ,F n t =if 1≤ n∧(n:ℝ)≤ x then
    (((1/2:ℝ)*vM n*(x-(n:ℝ))^2:ℝ):ℂ)
   else 0:=by
  intro n
  by_cases hn:n=0
  · simp[F,LSeries.term,hn]
  ·
   have hn1:1≤ n:=nP hn
   have h08:∀ t:ℝ,F n t =(vM n:ℂ) *((x:ℂ)^((c:ℂ)+2+(t:ℂ)*I) *(n:ℂ)^(-((c:ℂ)+(t:ℂ)*I)) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))):=by
    intro t;simp only[F,LSeries.term,hn,↓reduceIte,K,𝓪];have h1:(c:ℂ)+(t:ℂ)*I+2=(c:ℂ)+2+(t:ℂ)*I:=by ring
    have h2:(c:ℂ)+(t:ℂ)*I+1=(c:ℂ)+1+(t:ℂ)*I:=by ring
    rw[h1,h2];ring
   simp_rw[h08];rw[integral_const_mul,← mul_assoc,mul_comm (2 * π : ℂ)⁻¹ _,mul_assoc,jU hc0 hG hn1]
   by_cases hnx:(n:ℝ)≤ x
   ·
    simp only[hn1,hnx,and_self,↓reduceIte]
    push_cast;ring
   · simp[hnx]
 have h03:((z2 x:ℝ):ℂ) =(2 * π : ℂ)⁻¹ * ∫ t:ℝ,LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I):=by
  have hK:(fun t:ℝ=>∑' n:ℕ,F n t) =fun t:ℝ =>LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I):=(by ext t;simp only[F,LSeries,tsum_mul_right]);rw[← hK,hY,← tsum_mul_left];simp_rw[hV];rw[tsum_eq_sum (s:=𝒢 1 (𝒰 x))]
  ·
   simp only[z2,𝔰]
   refine 𝓍 rfl fun n hn=>?_
   have hn1:1≤ n:=(𝒨.mp hn).1;have hnx:(n:ℝ)≤ x:=(𝓑 hG.le).mp (𝒨.mp hn).2;simp[hn1,hnx]
  ·
   intro n hn
   simp only[𝒨,not_and_or,not_le] at hn
   by_cases hn1:1≤ n
   ·
    have hgt:𝒰 x< n:=hn.resolve_left (not_lt.mpr hn1)
    have h0c:x<(n:ℝ):=(𝓻 hG.le).mp hgt;simp[not_le.mpr h0c]
   · simp[hn1]
 have h4:=jX hc hx;have h09:Integrable (fun t:ℝ =>LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I)):=by
  have hW:∀ t:ℝ,‖LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I)‖ ≤ ‖LSeries (fun k=>(vM k:ℂ)) (c:ℂ)‖ *‖K ((c:ℂ)+(t:ℂ)*I)‖:=by
   intro t;rw[norm_mul];have hre:((c:ℂ)+(t:ℂ)*I).re=c:=by simp
   have hle:=qp (s:=(c:ℂ)+(t:ℂ)*I) (by rw[hre];exact hc);rw[hre] at hle;gcongr
  refine (hO.const_mul _).mono' ?_ (Eventually.of_forall hW);have hK:(fun t:ℝ=>∑' n:ℕ,F n t) =fun t:ℝ =>LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I):=by ext t;simp only[F,LSeries,tsum_mul_right]
  rw[← hK];exact AEStronglyMeasurable.tsum hX
 have hZ:Integrable (fun t:ℝ =>((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I)):=by
  have hW:∀ t:ℝ,‖((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I)‖ ≤ (c-1)⁻¹ * ‖K ((c:ℂ)+(t:ℂ)*I)‖:=by
   intro t;rw[norm_mul,norm_inv];have h1:c-1≤ ‖(c:ℂ)+(t:ℂ)*I-1‖:=by
    have:=𝒳 ((c:ℂ)+(t:ℂ)*I-1)
    simpa[abs_of_pos (show 0< c-1 by linarith)] using this
   gcongr
  refine (hO.const_mul _).mono' ?_ (Eventually.of_forall hW);have h00:Continuous (fun t:ℝ =>((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I)):=by
   have h1:Continuous (fun t:ℝ=>((c:ℂ)+(t:ℂ)*I-1)⁻¹):=by
    refine Continuous.inv₀ (by fun_prop) fun t=>?_
    intro h;have:=congr_arg 𝒪 h;simp at this;linarith
   have h2:Continuous (fun t:ℝ=>K ((c:ℂ)+(t:ℂ)*I)):=by
    simp only[K];have hH:(x:ℂ)∈slitPlane:=Or.inl (by simp[hG]);refine (Continuous.cpow continuous_const (by fun_prop) (fun _=>hH)).div (by fun_prop) fun t=>?_
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
    · intro h;have:=congr_arg 𝒪 h;simp at this;linarith
   exact h1.mul h2
  exact h00.aestronglyMeasurable
 have h4':(((1/6:ℝ)*(x-1)^3:ℝ):ℂ) =(2 * π : ℂ)⁻¹ * ∫ t:ℝ,((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I):=by
  rw[← h4];congr 1;congr 1;ext t;simp only[K];have h1:(c:ℂ)+(t:ℂ)*I+2=(c:ℂ)+2+(t:ℂ)*I:=by ring
  have h2:(c:ℂ)+(t:ℂ)*I+1=(c:ℂ)+1+(t:ℂ)*I:=by ring
  rw[h1,h2];ring
 rw[𝓊,h03,h4',← mul_sub,← integral_sub h09 hZ];congr 1;congr 1;ext t;have hre:1<((c:ℂ)+(t:ℂ)*I).re:=by simp[hc]
 rw[q6,qb hre];simp only[K];ring
lemma qU {u:ℝ} (hu:0< u) (m:ℕ) :
  𝒝 (-u)≤(m.factorial:ℝ)/u^m:=by
 have h1:u^m/(m.factorial:ℝ)≤ 𝒝 u:= 𝕒 u hu.le m
 rw[𝒼,le_div_iff₀ (pow_pos hu m)];have h2:u^m≤(m.factorial:ℝ)*𝒝 u:=by
  have hf:(0:ℝ)<(m.factorial:ℝ):=by positivity
  rwa[div_le_iff₀ hf,mul_comm] at h1
 have h3:=mL h2 (inv_nonneg.mpr (eP u).le);rw[mul_left_comm,inv_mul_cancel₀ (eP u).ne',mul_one] at h3;simpa[mul_comm] using h3
private lemma qq (m:ℕ) :
  ∃ K:ℝ,0< K∧∀ {u:ℝ},0< u→ 𝒝 (-u)≤ K/u^m:=
 ⟨(m.factorial:ℝ),𝓼.mpr (Nat.factorial_pos m),fun hu=>qU hu m⟩
private lemma j1
  {c_zf C_ld:ℝ} (hc_pos:0< c_zf) (hc_le:c_zf≤1/4) (hC_pos:0< C_ld)
  (hzf:∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(𝒜 T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0∧‖q4 s‖≤ C_ld*(𝒜 T)^9)
  {x:ℝ} (hxX0:𝒝 ((2:ℝ)^11)≤ x) :
  let u:ℝ:=(𝒜 x)^((1:ℝ)/11)
  let T:ℝ:=𝒝 u
  let c:ℝ:=1+1/𝒜 x
  ‖∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I)‖ ≤ (C_ld*(𝒜 4)^9+2*𝒜 x)*𝒝 1*x^3/T^2 +2*(C_ld*u^9*𝒝 1*x^3/T^3) +C_ld*u^9*(x^3*𝒝 (-c_zf*u^2))*(4 * π/3):=by
  let X0:ℝ:=𝒝 ((2:ℝ)^11);have h0i:2≤ X0:=by
   have h1:(2:ℝ)≤(2:ℝ)^11:=by norm_num
   have h2:(2:ℝ)≤ 𝒝 (2:ℝ):=by linarith[aE (2:ℝ)]
   exact h2.trans (𝓉.mpr h1)
  have hx2:2≤ x:=h0i.trans hxX0;have hx1:1≤ x:=by linarith
  have hK:0< x:=by linarith
  have h09:(2:ℝ)^11≤ 𝒜 x:=by
   have:=lL (eP _) hxX0
   simpa[X0] using this
  have hH:0< 𝒜 x:=by linarith
  intro u T c;have h0j:2≤ u:=by
   have h1:(2:ℝ)=((2:ℝ)^11)^((1:ℝ)/11):=(by rw[← 𝓂,← 𝓥 (by norm_num)];norm_num);rw[h1];exact 𝔋 (by positivity) h09 (by positivity)
  have h0k:0< u:=by linarith
  have h0x:u^(11:ℕ)=𝒜 x:=(by rw[← 𝓂,← 𝓥 hH.le];norm_num);have h0l:4≤ T:=by
   have h2:(4:ℝ)≤ 𝒝 2:=by
    have h1:(2:ℝ)≤ 𝒝 1:=by linarith[aE (1:ℝ)]
    have hsq:𝒝 (2:ℝ)=𝒝 1*𝒝 1:=by rw[← 𝒤];congr 1;norm_num
    rw[hsq];nlinarith
   exact h2.trans (𝓉.mpr h0j)
  have ho:0< T:=by linarith
  have h0h:𝒜 T=u:=𝔡 u;have h0a:1< c:=by simp only[c];linarith[div_pos one_pos hH]
  have h0b:c≤2:=by
   simp only[c]
   have:1/𝒜 x≤1:=by rw[div_le_one hH];linarith
   linarith
  let σ₁:ℝ:=1-c_zf/u^9;have hσ1_ge:3/4≤ σ₁:=by
   simp only[σ₁];have hu9:1≤ u^9:=one_le_pow₀ (by linarith);have h1g:c_zf/u^9≤1/4:=by
    calc c_zf/u^9≤ c_zf/1:=dL hc_pos.le one_pos hu9
      _=c_zf:=div_one _
      _≤1/4:=hc_le
   linarith
  have hσ1_lt_c : σ₁< c:=by
   have:0< c_zf/u^9:=by positivity
   linarith
  have hW:∀ s∈𝒻 σ₁ c ×ℂ 𝒻 (-T) T,riemannZeta₁ s≠0∧‖q4 s‖≤ C_ld*u^9:=(by intro s hs;rw[𝒦 hσ1_lt_c.le,𝒦 (by linarith : -T≤ T)] at hs;have h:=hzf T h0l s (by rw[h0h];exact hs.1.1) (hs.1.2.trans h0b) (abs_le.mpr hs.2);rwa[h0h] at h);have hX:DifferentiableOn ℂ (q6 x) (𝒻 σ₁ c ×ℂ 𝒻 (-T) T):=by
   intro s hs;have h0e:0< s.re:=by rw[𝒦 hσ1_lt_c.le] at hs;linarith[hs.1.1]
   have h0y:s≠0:=by intro h;rw[h,zero_re] at h0e;linarith
   have h0z:s+1≠0:=by intro h;have:=congr_arg 𝒪 h;simp at this;linarith
   have h14:s+2≠0:=by intro h;have:=congr_arg 𝒪 h;simp at this;linarith
   have hd1:DifferentiableAt ℂ q4 s:=
    qi (hW s hs).1
   have hd2:DifferentiableAt ℂ (fun z:ℂ=>(x:ℂ)^(z+2)) s:=
    (differentiableAt_const _).cpow (differentiableAt_id.add (differentiableAt_const _))
     (Or.inl (by simp[hK]))
   have hd3:DifferentiableAt ℂ (fun z:ℂ=>z*(z+1)*(z+2)) s:=by fun_prop
   exact ((hd1.mul hd2).div hd3 (mul_ne_zero (mul_ne_zero h0y h0z) h14)).differentiableWithinAt
  let z0:ℂ:=(σ₁:ℂ)+(-T:ℝ)*I;let w0:ℂ:=(c:ℂ)+(T:ℝ)*I;have h03:=𝔹 (q6 x) z0 w0
   (by simpa[z0,w0] using hX)
  simp only[z0,w0,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,add_im,mul_im,mul_one,zero_add,smul_eq_mul] at h03;have h0s:∫ y:ℝ in (-T)..T,q6 x ((c:ℂ)+(y:ℂ)*I) =(∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I)) +I*((∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+((-T:ℝ):ℂ)*I)) -
     (∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(T:ℂ)*I))):=by
   have h1:=congr_arg (fun a:ℂ=>-I*a) h03;simp only[mul_zero,mul_sub,mul_add,neg_mul,← mul_assoc,𝕀] at h1
   linear_combination h1
  have h17 : ‖q4 (c:ℂ)‖≤ C_ld*(𝒜 4)^9:=by
   have h4:=hzf 4 le_rfl (c:ℂ) (by
    simp only[ofReal_re]
    have:0≤ c_zf/(𝒜 4)^9:=by positivity
    linarith) (by simpa using h0b) (by simp)
   exact h4.2
  have h0m : ‖LSeries (fun n=>(vM n:ℂ)) (c:ℂ)‖ ≤ C_ld*(𝒜 4)^9+𝒜 x:=by
   have h18:LSeries (fun n=>(vM n:ℂ)) (c:ℂ) =q4 (c:ℂ)+((c:ℂ)-1)⁻¹:=by
    have h:=qb (s:=(c:ℂ)) (by simpa using h0a)
    linear_combination -h
   have h1a : ‖((c:ℂ)-1)⁻¹‖ = 𝒜 x:=(by rw[← 𝓢,← 𝓊,norm_inv,𝒯,𝒧,show c-1=1/𝒜 x by simp only[c];ring,abs_of_pos (by positivity),one_div,inv_inv]);rw[h18]
   calc ‖q4 (c:ℂ)+((c:ℂ)-1)⁻¹‖
       ≤ ‖q4 (c:ℂ)‖ + ‖((c:ℂ)-1)⁻¹‖:=norm_add_le _ _
     _≤ C_ld*(𝒜 4)^9+𝒜 x:=by linarith
  have hO:∀ t:ℝ,‖q4 ((c:ℂ)+(t:ℂ)*I)‖ ≤ C_ld*(𝒜 4)^9+2*𝒜 x:=by
   intro t;have hre:1<((c:ℂ)+(t:ℂ)*I).re:=by simp[h0a]
   rw[qb hre];have hL:=qp hre;have h0n:((c:ℂ)+(t:ℂ)*I).re=c:=by simp
   rw[h0n] at hL;have h1b : ‖((c:ℂ)+(t:ℂ)*I-1)⁻¹‖≤ 𝒜 x:=by
    rw[norm_inv];have h1:c-1≤ ‖(c:ℂ)+(t:ℂ)*I-1‖:=by
     have:=𝒳 ((c:ℂ)+(t:ℂ)*I-1)
     simpa[abs_of_pos (show 0< c-1 by linarith)] using this
    have h2:(‖(c:ℂ)+(t:ℂ)*I-1‖)⁻¹≤(c-1)⁻¹:=
     inv_anti₀ (by linarith) h1
    rwa[show c-1=1/𝒜 x by simp only[c];ring,one_div,inv_inv] at h2
   calc ‖LSeries (fun n=>(vM n:ℂ)) ((c:ℂ)+(t:ℂ)*I) -
         ((c:ℂ)+(t:ℂ)*I-1)⁻¹‖
       ≤ ‖LSeries (fun n=>(vM n:ℂ)) ((c:ℂ)+(t:ℂ)*I)‖ +‖((c:ℂ)+(t:ℂ)*I-1)⁻¹‖:=norm_sub_le _ _
     _≤ ‖LSeries (fun n=>(vM n:ℂ)) (c:ℂ)‖ + 𝒜 x:=by gcongr
     _≤ C_ld*(𝒜 4)^9+2*𝒜 x:=by linarith
  have hG:Integrable (fun t:ℝ=>q6 x ((c:ℂ)+(t:ℂ)*I)):=by
   let Mline:ℝ:=(C_ld*(𝒜 4)^9+2*𝒜 x)*x^(c+2);refine ((qC (by linarith:0< c)).norm.const_mul Mline).mono' ?_
    (Eventually.of_forall fun t=>?_)
   ·
    have h0t:Continuous (fun t:ℝ=>q6 x ((c:ℂ)+(t:ℂ)*I)):=by
     unfold q6;have h1:Continuous (fun t:ℝ=>q4 ((c:ℂ)+(t:ℂ)*I)):=by
      rw[continuous_iff_continuousAt];intro t;have h1c:1≤((c:ℂ)+(t:ℂ)*I).re:=by simp;linarith
      have hne:riemannZeta₁ ((c:ℂ)+(t:ℂ)*I)≠0:=by
       have hs1:(c:ℂ)+(t:ℂ)*I≠1:=(by intro h;have:=congr_arg 𝒪 h;simp at this;linarith);have hζ:=riemannZeta_ne_zero_of_one_le_re h1c;intro h0;rw[riemannZeta_eq_inv_sub_mul hs1,h0,mul_zero] at hζ;exact hζ rfl
      have h0o:Continuous (fun t:ℝ=>(c:ℂ)+(t:ℂ)*I):=by fun_prop
      exact (qi hne).continuousAt.comp
       (f:=fun t:ℝ=>(c:ℂ)+(t:ℂ)*I) h0o.continuousAt
     have h2:Continuous (fun t:ℝ=>(x:ℂ)^((c:ℂ)+(t:ℂ)*I+2)):=
      Continuous.cpow continuous_const (by fun_prop) (fun _=>Or.inl (by simp[hK]))
     refine (h1.mul h2).div (by fun_prop) fun t=>?_
     refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
     · intro h;have:=congr_arg 𝒪 h;simp at this;linarith
    exact h0t.aestronglyMeasurable
   ·
    simp only[q6,norm_div,norm_inv]
    rw[norm_mul,𝒠 hK,div_eq_mul_inv];have h1d:((c:ℂ)+(t:ℂ)*I+2).re=c+2:=by simp
    have h02:((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I+1) *((c:ℂ)+(t:ℂ)*I+2) =((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I):=by ring
    rw[h1d,h02];have hbn:=hO t;have hxp:0≤ x^(c+2):=𝓆 hK.le _;have h0f:0≤ ‖((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I)*((c:ℂ)+2+(t:ℂ)*I)‖⁻¹:=
     inv_nonneg.mpr (norm_nonneg _)
    exact mR (mR hbn hxp) h0f
  have h00:∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I) =(∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I)) +(∫ t:ℝ in (-T)..T,q6 x ((c:ℂ)+(t:ℂ)*I)) +(∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I)):=by
   have hu1:Set.Iic (-T)∪Set.Ioc (-T) T=Set.Iic T:=Set.Iic_union_Ioc_eq_Iic (by linarith);have hu2:Set.Iic T∪Set.Ioi T=Set.univ:=Set.Iic_union_Ioi;have hd1:Disjoint (Set.Iic (-T)) (Set.Ioc (-T) T):=
    𝓮.mpr fun t ht1 ht2=>not_lt_of_ge ht1 ht2.1
   have hd2:Disjoint (Set.Iic T) (Set.Ioi T):=
    𝓮.mpr fun t ht1 ht2=>not_lt_of_ge (Set.mem_Iic.mp ht1) (𝓠.mp ht2)
   conv_lhs=>rw[← Measure.restrict_univ (μ:=volume),← hu2]
   rw[setIntegral_union hd2 measurableSet_Ioi hG.integrableOn hG.integrableOn,← hu1,setIntegral_union hd1 measurableSet_Ioc hG.integrableOn hG.integrableOn,intervalIntegral.integral_of_le (by linarith)]
  have h0p:x^(c+2)=𝒝 1*x^3:=by
   have h1:x^(c+2)=x^(1/𝒜 x)*x^(3:ℝ):=(by rw[← 𝓇 hK];congr 1;simp only[c];ring);have h2:x^(1/𝒜 x)=𝒝 1:=(by rw[𝒩 hK,mul_one_div_cancel hH.ne']);rw[h1,h2]
   norm_cast
  have h0g:∀ s:ℂ,T≤|s.im|→ T^3≤ ‖s*(s+1)*(s+2)‖:=by
   intro s hs;have h1:T≤ ‖s‖:=hs.trans (𝒣 s);have h2:T≤ ‖s+1‖:=by
    have:=𝒣 (s+1);simp only[add_im,one_im,add_zero] at this
    exact hs.trans this
   have h3:T≤ ‖s+2‖:=by
    have:=𝒣 (s+2);simp only[add_im,im_ofNat,add_zero] at this
    exact hs.trans this
   rw[norm_mul,norm_mul]
   calc T^3=T*T*T:=by ring
     _≤ ‖s‖ * ‖s+1‖ * ‖s+2‖:=by gcongr
  have h04 : ‖∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I)‖ ≤ (C_ld*(𝒜 4)^9+2*𝒜 x)*𝒝 1*x^3/(2*T^2):=by
   have hZ:IntegrableOn (fun t:ℝ=>t^(-3:ℝ)) (Set.Ioi T):=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ho
   have hY:∫ t:ℝ in Set.Ioi T,t^(-3:ℝ)=1/(2*T^2):=by
    rw[integral_Ioi_rpow_of_lt (by norm_num) ho];have h1:T^((-3:ℝ)+1)=(T^2)⁻¹:=by rw[show (-3:ℝ)+1=-(2:ℝ) by norm_num,𝒹 ho.le,𝓵]
    rw[h1];field_simp[ho.ne'];ring
   let Mtail:ℝ:=(C_ld*(𝒜 4)^9+2*𝒜 x)*𝒝 1*x^3
   calc ‖∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I)‖
       ≤ ∫ t:ℝ in Set.Ioi T,‖q6 x ((c:ℂ)+(t:ℂ)*I)‖:=
         norm_integral_le_integral_norm _
     _≤∫ t:ℝ in Set.Ioi T,Mtail*t^(-3:ℝ):=by
         refine setIntegral_mono_on hG.norm.integrableOn (hZ.const_mul Mtail)
           measurableSet_Ioi fun t ht=>?_
         have hV:0< t:=ho.trans ht;simp only[q6,norm_div];rw[norm_mul,𝒠 hK,
           show ((c:ℂ)+(t:ℂ)*I+2).re=c+2 by simp,h0p]
         have h02:t^3≤ ‖((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I+1)*((c:ℂ)+(t:ℂ)*I+2)‖:=by
           have h1:t≤ ‖(c:ℂ)+(t:ℂ)*I‖:=by
             have:=𝒣 ((c:ℂ)+(t:ℂ)*I)
             simpa[abs_of_pos hV] using this
           have h2:t≤ ‖(c:ℂ)+(t:ℂ)*I+1‖:=by
             have:=𝒣 ((c:ℂ)+(t:ℂ)*I+1)
             simpa[abs_of_pos hV] using this
           have h3:t≤ ‖(c:ℂ)+(t:ℂ)*I+2‖:=by
             have:=𝒣 ((c:ℂ)+(t:ℂ)*I+2)
             simpa[abs_of_pos hV] using this
           rw[norm_mul,norm_mul]
           calc t^3=t*t*t:=by ring
             _≤ _:=by gcongr
         have h0c:(t^3)⁻¹ = t^(-3:ℝ):=(by rw[𝒹 hV.le];norm_cast)
         calc ‖q4 ((c:ℂ)+(t:ℂ)*I)‖ * (𝒝 1*x^3) /‖((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I+1) *((c:ℂ)+(t:ℂ)*I+2)‖
             ≤ Mtail/t^3:=by
               refine div_le_div₀ (by positivity) ?_ (by positivity) h02;have hb:=hO t;simp only[Mtail];have hnn:0≤ 𝒝 1*x^3:=by positivity
               nlinarith
           _=Mtail*t^(-3:ℝ):=by rw[div_eq_mul_inv,h0c]
     _=Mtail*(1/(2*T^2)):=by rw[integral_const_mul,hY]
     _=(C_ld*(𝒜 4)^9+2*𝒜 x)*𝒝 1*x^3/(2*T^2):=by simp only[Mtail];ring
  have h05 : ‖∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I)‖ ≤ (C_ld*(𝒜 4)^9+2*𝒜 x)*𝒝 1*x^3/(2*T^2):=by
   have h1e:∫ t:ℝ in Set.Iic (-T),‖q6 x ((c:ℂ)+(t:ℂ)*I)‖ =∫ t:ℝ in Set.Ioi T,‖q6 x ((c:ℂ)+((-t:ℝ):ℂ)*I)‖:=(by rw[← integral_comp_neg_Ioi]);have hZ:IntegrableOn (fun t:ℝ=>t^(-3:ℝ)) (Set.Ioi T):=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ho
   have hY:∫ t:ℝ in Set.Ioi T,t^(-3:ℝ)=1/(2*T^2):=by
    rw[integral_Ioi_rpow_of_lt (by norm_num) ho];have h1:T^((-3:ℝ)+1)=(T^2)⁻¹:=by rw[show (-3:ℝ)+1=-(2:ℝ) by norm_num,𝒹 ho.le,𝓵]
    rw[h1];field_simp[ho.ne'];ring
   let Mtail:ℝ:=(C_ld*(𝒜 4)^9+2*𝒜 x)*𝒝 1*x^3
   calc ‖∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I)‖
       ≤ ∫ t:ℝ in Set.Iic (-T),‖q6 x ((c:ℂ)+(t:ℂ)*I)‖:=
         norm_integral_le_integral_norm _
     _ = ∫ t:ℝ in Set.Ioi T,‖q6 x ((c:ℂ)+((-t:ℝ):ℂ)*I)‖:=h1e
     _≤∫ t:ℝ in Set.Ioi T,Mtail*t^(-3:ℝ):=by
         refine setIntegral_mono_on ?_ (hZ.const_mul Mtail) measurableSet_Ioi fun t ht=>?_
         ·
           have h1:Integrable (fun t:ℝ =>‖q6 x ((c:ℂ)+((-t:ℝ):ℂ)*I)‖):=by
             simpa using hG.norm.comp_neg
           exact h1.integrableOn
         ·
           have hV:0< t:=ho.trans ht
           simp only[q6,norm_div];rw[norm_mul,𝒠 hK,
             show ((c:ℂ)+((-t:ℝ):ℂ)*I+2).re=c+2 by simp,h0p]
           have h02:t^3≤ ‖((c:ℂ)+((-t:ℝ):ℂ)*I) *((c:ℂ)+((-t:ℝ):ℂ)*I+1) *((c:ℂ)+((-t:ℝ):ℂ)*I+2)‖:=by
             have h1:t≤ ‖(c:ℂ)+((-t:ℝ):ℂ)*I‖:=by
               have:=𝒣 ((c:ℂ)+((-t:ℝ):ℂ)*I)
               simpa[abs_neg,abs_of_pos hV] using this
             have h2:t≤ ‖(c:ℂ)+((-t:ℝ):ℂ)*I+1‖:=by
               have:=𝒣 ((c:ℂ)+((-t:ℝ):ℂ)*I+1)
               simpa[abs_neg,abs_of_pos hV] using this
             have h3:t≤ ‖(c:ℂ)+((-t:ℝ):ℂ)*I+2‖:=by
               have:=𝒣 ((c:ℂ)+((-t:ℝ):ℂ)*I+2)
               simpa[abs_neg,abs_of_pos hV] using this
             rw[norm_mul,norm_mul]
             calc t^3=t*t*t:=by ring
               _≤ _:=by gcongr
           have h0c:(t^3)⁻¹ = t^(-3:ℝ):=(by rw[𝒹 hV.le];norm_cast)
           calc ‖q4 ((c:ℂ)+((-t:ℝ):ℂ)*I)‖ * (𝒝 1*x^3) /‖((c:ℂ)+((-t:ℝ):ℂ)*I)*((c:ℂ)+((-t:ℝ):ℂ)*I+1) *((c:ℂ)+((-t:ℝ):ℂ)*I+2)‖
               ≤ Mtail/t^3:=by
                 refine div_le_div₀ (by positivity) ?_ (by positivity) h02;have hb:=hO (-t);simp only[Mtail];have hnn:0≤ 𝒝 1*x^3:=by positivity
                 nlinarith
             _=Mtail*t^(-3:ℝ):=by rw[div_eq_mul_inv,h0c]
     _=Mtail*(1/(2*T^2)):=by rw[integral_const_mul,hY]
     _=(C_ld*(𝒜 4)^9+2*𝒜 x)*𝒝 1*x^3/(2*T^2):=by simp only[Mtail];ring
  have h0d:∀ ε : ℝ,|ε| = T → ‖∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(ε : ℂ)*I)‖ ≤ C_ld*u^9*𝒝 1*x^3/T^3:=by
   intro ε hε;have h1h:|c - σ₁|≤1:=by
    rw[abs_of_pos (by linarith)]
    have:1/𝒜 x≤1/4:=by rw[div_le_div_iff₀ hH (by norm_num)];linarith
    linarith
   have h0q:∀ σ∈𝔦 σ₁ c,‖q6 x ((σ : ℂ)+(ε : ℂ)*I)‖ ≤ C_ld*u^9*𝒝 1*x^3/T^3:=by
    intro σ hσ;rw[𝔙 hσ1_lt_c.le] at hσ;have h0r:(σ : ℂ)+(ε : ℂ)*I∈𝒻 σ₁ c ×ℂ 𝒻 (-T) T:=by rw[𝒦 hσ1_lt_c.le,𝒦 (by linarith : -T≤ T)];exact ⟨by simp;exact ⟨hσ.1.le,hσ.2⟩,by simp;exact abs_le.mp hε.le⟩
    have hld:=(hW _ h0r).2;have h02:=h0g ((σ : ℂ)+(ε : ℂ)*I) (by simp[hε]);have h1f : ‖(x:ℂ)^((σ : ℂ)+(ε : ℂ)*I+2)‖≤ 𝒝 1*x^3:=by
     rw[𝒠 hK,
      show ((σ : ℂ)+(ε : ℂ)*I+2).re = σ + 2 by simp,← h0p]
     exact 𝓄 hx1 (by linarith[hσ.2])
    simp only[q6,norm_div];rw[norm_mul,show C_ld*u^9*𝒝 1*x^3 =(C_ld*u^9)*(𝒝 1*x^3) by ring];exact div_le_div₀ (by positivity)
     (mul_le_mul hld h1f (norm_nonneg _) (by positivity))
     (by positivity) h02
   calc ‖∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(ε : ℂ)*I)‖
       ≤ (C_ld*u^9*𝒝 1*x^3/T^3)*|c - σ₁|:=
         intervalIntegral.norm_integral_le_of_norm_le_const h0q
     _≤(C_ld*u^9*𝒝 1*x^3/T^3)*1:=by gcongr
     _=C_ld*u^9*𝒝 1*x^3/T^3:=mul_one _
  have h0u : ‖∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖ ≤ C_ld*u^9*(x^3*𝒝 (-c_zf*u^2))*(4 * π/3):=by
   have hxσ1:x^(σ₁+2)=x^3*𝒝 (-c_zf*u^2):=by
    have h1:x^(σ₁+2)=x^(3:ℝ)*x^(-c_zf/u^9):=(by rw[← 𝓇 hK];congr 1;simp only[σ₁];ring);have h2:x^(-c_zf/u^9)=𝒝 (-c_zf*u^2):=(by rw[𝒩 hK];congr 1;rw[← h0x];field_simp[h0k.ne']);rw[h1,h2];norm_cast
   have h06:∀ y:ℝ,(3/4:ℝ)*(1+y^2) ≤ ‖((σ₁:ℂ)+(y:ℂ)*I)*((σ₁:ℂ)+(y:ℂ)*I+1) *((σ₁:ℂ)+(y:ℂ)*I+2)‖:=by
    intro y;have h0:3/4≤ ‖(σ₁:ℂ)+(y:ℂ)*I‖:=by
     have:=𝒳 ((σ₁:ℂ)+(y:ℂ)*I)
     exact hσ1_ge.trans (by simpa[abs_of_pos (show 0< σ₁ by linarith)] using this)
    have h1:𝒡 (1+y^2)≤ ‖(σ₁:ℂ)+(y:ℂ)*I+1‖:=(by rw[𝓌,𝓅];apply 𝒺;simp only[add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,one_re,add_im,mul_im,mul_one,zero_add,one_im];nlinarith only [hσ1_ge]);have h2:𝒡 (1+y^2)≤ ‖(σ₁:ℂ)+(y:ℂ)*I+2‖:=(by rw[𝓌,𝓅];apply 𝒺;simp only[add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,re_ofNat,add_im,mul_im,mul_one,zero_add,im_ofNat];nlinarith only [hσ1_ge]);rw[norm_mul,norm_mul];have hsq:1+y^2≤ ‖(σ₁:ℂ)+(y:ℂ)*I+1‖ *‖(σ₁:ℂ)+(y:ℂ)*I+2‖:=by
     calc 1+y^2=𝒡 (1+y^2)*𝒡 (1+y^2):=
           (𝓋 (by positivity)).symm
       _≤ _:=mul_le_mul h1 h2 (𝓏 _) (norm_nonneg _)
    calc (3/4:ℝ)*(1+y^2)
        ≤ ‖(σ₁:ℂ)+(y:ℂ)*I‖ *(‖(σ₁:ℂ)+(y:ℂ)*I+1‖ * ‖(σ₁:ℂ)+(y:ℂ)*I+2‖):=
          mul_le_mul h0 hsq (by positivity) (norm_nonneg _)
      _=_:=by ring
   let Mleft:ℝ:=C_ld*u^9*(x^3*𝒝 (-c_zf*u^2));have h07:IntervalIntegrable
     (fun y:ℝ=>‖q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖) volume (-T) T:=by
    apply ContinuousOn.intervalIntegrable;refine ContinuousOn.norm ?_
    have h0v:ContinuousOn (fun y:ℝ=>(σ₁:ℂ)+(y:ℂ)*I) (𝒻 (-T) T):=(by fun_prop);refine hX.continuousOn.comp h0v fun y hy=>?_
    rw[𝒦 hσ1_lt_c.le];exact ⟨by simp[hσ1_lt_c.le],by simpa using hy⟩
   have h08:IntervalIntegrable (fun y:ℝ=>Mleft*((4/3:ℝ)*(1+y^2)⁻¹)) volume (-T) T:=
    ((integrable_inv_one_add_sq.const_mul (4/3:ℝ)).const_mul Mleft).intervalIntegrable
   have h0w:∫ y:ℝ in (-T)..T,(1+y^2)⁻¹≤π:=by
    rw[intervalIntegral.integral_of_le (by linarith)]
    calc ∫ y:ℝ in Set.Ioc (-T) T,(1+y^2)⁻¹
        ≤ ∫ y:ℝ,(1+y^2)⁻¹:=
          setIntegral_le_integral integrable_inv_one_add_sq (Eventually.of_forall fun _=>by positivity)
      _ = π:=integral_univ_inv_one_add_sq
   calc ‖∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖
       ≤ ∫ y:ℝ in (-T)..T,‖q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖:=
         intervalIntegral.norm_integral_le_integral_norm (by linarith)
     _≤∫ y:ℝ in (-T)..T,Mleft*((4/3:ℝ)*(1+y^2)⁻¹):=by
         refine intervalIntegral.integral_mono_on (by linarith) h07 h08 fun y hy=>?_
         have h0r:(σ₁:ℂ)+(y:ℂ)*I∈𝒻 σ₁ c ×ℂ 𝒻 (-T) T:=(by rw[𝒦 hσ1_lt_c.le,𝒦 (by linarith : -T≤ T)];exact ⟨by simp[hσ1_lt_c.le],by simp;exact hy⟩);have hld:=(hW _ h0r).2;simp only[q6,norm_div];rw[norm_mul,𝒠 hK,
           show ((σ₁:ℂ)+(y:ℂ)*I+2).re = σ₁+2 by simp,hxσ1]
         calc ‖q4 ((σ₁:ℂ)+(y:ℂ)*I)‖ *(x^3*𝒝 (-c_zf*u^2)) /‖((σ₁:ℂ)+(y:ℂ)*I)*((σ₁:ℂ)+(y:ℂ)*I+1) *((σ₁:ℂ)+(y:ℂ)*I+2)‖
             ≤ Mleft/((3/4:ℝ)*(1+y^2)):=
               div_le_div₀ (by positivity)
                 (mR hld (by positivity))
                 (by positivity) (h06 y)
           _=Mleft*((4/3:ℝ)*(1+y^2)⁻¹):=by
               have h1y:1+y^2≠0:=by positivity
               field_simp[h1y]
     _=Mleft*(4/3:ℝ) * ∫ y:ℝ in (-T)..T,(1+y^2)⁻¹:=by rw[intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul];ring
     _≤ Mleft*(4/3:ℝ) * π:=by gcongr
     _=C_ld*u^9*(x^3*𝒝 (-c_zf*u^2))*(4 * π/3):=by simp only[Mleft];ring
  rw[h00,h0s];have hA:=h0d (-T) (by simp[abs_of_pos ho]);have hB:=h0d T (by simp[abs_of_pos ho]);let v1:=∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I);let v2:=∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I);let v3:=∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+((-T:ℝ):ℂ)*I);let v4:=∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(T:ℂ)*I);let v5:=∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I);have h1 : ‖v1+(v2+I*(v3-v4))+v5‖≤ ‖v1‖ + ‖v5‖ + ‖v2‖ + ‖v3‖ + ‖v4‖:=by
   have hI : ‖I*(v3-v4)‖≤ ‖v3‖ + ‖v4‖:=(by rw[norm_mul,𝔸,one_mul];exact norm_sub_le _ _);have ha : ‖v1+(v2+I*(v3-v4))+v5‖ ≤ ‖v1+(v2+I*(v3-v4))‖ + ‖v5‖:=norm_add_le _ _;have hb : ‖v1+(v2+I*(v3-v4))‖≤ ‖v1‖ + ‖v2+I*(v3-v4)‖:=
    norm_add_le _ _
   have hc : ‖v2+I*(v3-v4)‖≤ ‖v2‖ + ‖I*(v3-v4)‖:=norm_add_le _ _;linarith only [hI,ha,hb,hc]
  have h2t:(C_ld*(𝒜 4)^9+2*𝒜 x)*𝒝 1*x^3/(2*T^2) +(C_ld*(𝒜 4)^9+2*𝒜 x)*𝒝 1*x^3/(2*T^2) =(C_ld*(𝒜 4)^9+2*𝒜 x)*𝒝 1*x^3/T^2:=by ring
  change ‖v1+(v2+I*(v3-v4))+v5‖≤ _;linarith only [h1,h04,h05,hA,hB,h0u,h2t]
lemma zK
  (hZF:∃ (c_zf C_ld:ℝ),0< c_zf∧c_zf≤1/4∧0< C_ld ∧∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(𝒜 T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0 ∧‖q4 s‖≤ C_ld*(𝒜 T)^9) :
  ∃ B:ℝ,0< B∧∀ x:ℝ,2≤ x →
   |z2 x-(1/6:ℝ)*x^3|≤ B*x^3/(𝒜 x)^33:=by
 obtain ⟨c_zf,C_ld,hc_pos,hc_le,hC_pos,hzf⟩:=hZF;obtain ⟨K363,hK363_pos,hK363⟩:=qq 363;obtain ⟨K186,hK186_pos,hK186⟩:=qq 186;obtain ⟨K33,hK33_pos,hK33⟩:=qq 33;obtain ⟨K11,hK11_pos,hK11⟩:=qq 11;obtain ⟨K9,hK9_pos,hK9⟩:=qq 9;let X0:ℝ:=𝒝 ((2:ℝ)^11);have h0a:2≤ X0:=by
  have h1:(2:ℝ)≤(2:ℝ)^11:=by norm_num
  have h2:(2:ℝ)≤ 𝒝 (2:ℝ):=by linarith[aE (2:ℝ)]
  exact h2.trans (𝓉.mpr h1)
 have hV:∃ B_big:ℝ,0< B_big∧∀ x:ℝ,X0≤ x →
   |z2 x-(1/6:ℝ)*x^3|≤ B_big*x^3/(𝒜 x)^33:=by
  let B1:ℝ:=(C_ld*(𝒜 4)^9+2*K11)*𝒝 1*K363;let B2:ℝ:=2*C_ld*K9*𝒝 1*K363;let B3:ℝ:=C_ld*(4 * π/3)*(K186/c_zf^186);let B4:ℝ:=K33;let B_big:ℝ:=B1+B2+B3+B4;refine ⟨B_big,by positivity,?_⟩;intro x hxX0;have hx2:2≤ x:=h0a.trans hxX0;have hx1:1≤ x:=by linarith
  have hG:0< x:=by linarith
  have hW:(2:ℝ)^11≤ 𝒜 x:=by
   have:=lL (eP _) hxX0
   simpa[X0] using this
  have ho:0< 𝒜 x:=by linarith
  let u:ℝ:=(𝒜 x)^((1:ℝ)/11);have h0b:2≤ u:=by
   have h1:(2:ℝ)=((2:ℝ)^11)^((1:ℝ)/11):=(by rw[← 𝓂,← 𝓥 (by norm_num)];norm_num);rw[h1];exact 𝔋 (by positivity) hW (by positivity)
  have hH:0< u:=by linarith
  have h0k:u^(11:ℕ)=𝒜 x:=(by rw[← 𝓂,← 𝓥 ho.le];norm_num);have h0l:u^(363:ℕ)=(𝒜 x)^33:=by
   have h1:(363:ℕ)=11*33:=by norm_num
   rw[h1,pow_mul,h0k]
  let T:ℝ:=𝒝 u;have h0s:4≤ T:=by
   have h2:(4:ℝ)≤ 𝒝 2:=by
    have h1:(2:ℝ)≤ 𝒝 1:=by linarith[aE (1:ℝ)]
    have hsq:𝒝 (2:ℝ)=𝒝 1*𝒝 1:=by rw[← 𝒤];congr 1;norm_num
    rw[hsq];nlinarith
   exact h2.trans (𝓉.mpr h0b)
  have h0c:0< T:=by linarith
  let c:ℝ:=1+1/𝒜 x;have h0d:1< c:=by simp only[c];linarith[div_pos one_pos ho]
  have hK:=j1 hc_pos hc_le hC_pos hzf hxX0;dsimp only at hK;have hX:𝒝 (-u)≤ K363/(𝒜 x)^33:=(by rw[← h0l];exact hK363 hH);have h0e:𝒜 x/T≤ K11:=by
   rw[div_eq_mul_inv,show T⁻¹ = 𝒝 (-u) by simp only[T,𝒼]];have h11:=hK11 hH;rw[h0k] at h11
   calc 𝒜 x*𝒝 (-u)≤ 𝒜 x*(K11/𝒜 x):=by gcongr
     _=K11:=mul_div_cancel₀ _ ho.ne'
  have h0j:u^9/T≤ K9:=by
   rw[div_eq_mul_inv,show T⁻¹ = 𝒝 (-u) by simp only[T,𝒼]];have h9:=hK9 hH
   calc u^9*𝒝 (-u)≤ u^9*(K9/u^9):=by gcongr
     _=K9:=mul_div_cancel₀ _ (pow_pos hH 9).ne'
  have hO:|z2 x-(1/6:ℝ)*(x-1)^3| =‖(2 * π : ℂ)⁻¹ * ∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I)‖:=(by rw[← j5 h0d hx1,𝒯,𝒧])
  have hY : ‖(2 * π : ℂ)⁻¹‖≤1:=(by rw[norm_inv,norm_mul,𝔵,𝒯,𝒧,abs_of_pos 𝕓];exact inv_le_one_of_one_le₀ (by linarith[𝕌]));have h06:(C_ld*(𝒜 4)^9+2*𝒜 x)*𝒝 1*x^3/T^2 ≤ (C_ld*(𝒜 4)^9+2*K11)*𝒝 1*K363 *x^3/(𝒜 x)^33:=by
   have hZ:1/T≤ K363/(𝒜 x)^33:=(by simpa[T,𝒼,one_div] using hX);have h1:(C_ld*(𝒜 4)^9+2*𝒜 x)/T ≤ C_ld*(𝒜 4)^9+2*K11:=by
    rw[add_div];have ha:C_ld*(𝒜 4)^9/T≤ C_ld*(𝒜 4)^9:=
     div_le_self (by positivity) (by linarith)
    have hb:2*𝒜 x/T≤2*K11:=(by rw[mul_div_assoc];linarith);linarith
   calc (C_ld*(𝒜 4)^9+2*𝒜 x)*𝒝 1*x^3/T^2
       = ((C_ld*(𝒜 4)^9+2*𝒜 x)/T)*(1/T)*(𝒝 1*x^3):=by ring
     _≤(C_ld*(𝒜 4)^9+2*K11)*(K363/(𝒜 x)^33) *(𝒝 1*x^3):=by gcongr
     _=_:=by ring
  have h07:2*(C_ld*u^9*𝒝 1*x^3/T^3) ≤ 2*C_ld*K9*𝒝 1*K363*x^3/(𝒜 x)^33:=by
   have hZ:1/T≤ K363/(𝒜 x)^33:=(by simpa[T,𝒼,one_div] using hX);have h0o:1/T^2≤ K363/(𝒜 x)^33:=by
    calc 1/T^2=(1/T)*(1/T):=by ring
      _≤(1/T)*1:=by gcongr;rw[div_le_one h0c];linarith
      _=1/T:=mul_one _
      _≤ K363/(𝒜 x)^33:=hZ
   calc 2*(C_ld*u^9*𝒝 1*x^3/T^3)
       = 2*C_ld*(u^9/T)*(1/T^2)*(𝒝 1*x^3):=by ring
     _≤2*C_ld*K9*(K363/(𝒜 x)^33) *(𝒝 1*x^3):=by gcongr
     _=_:=by ring
  have h08:C_ld*u^9*(x^3*𝒝 (-c_zf*u^2))*(4 * π/3) ≤ C_ld*(4 * π/3)*(K186/c_zf^186) *x^3/(𝒜 x)^33:=by
   have h0t:=hK186 (show 0< c_zf*u^2 by positivity);rw[show -(c_zf*u^2)=-c_zf*u^2 by ring] at h0t;have h0f:u^9*(K186/(c_zf*u^2)^186) =(K186/c_zf^186)/(𝒜 x)^33:=by
    rw[← h0l,mul_pow,← pow_mul];have h0u:2*186=363+9:=by norm_num
    rw[h0u,pow_add];have h0g:u^9≠0:=(pow_pos hH 9).ne';have h00:u^363≠0:=(pow_pos hH 363).ne';have h02:c_zf^186≠0:=(pow_pos hc_pos 186).ne';field_simp[h0g,h00,h02]
   calc C_ld*u^9*(x^3*𝒝 (-c_zf*u^2))*(4 * π/3)
       ≤ C_ld*u^9*(x^3*(K186/(c_zf*u^2)^186)) *(4 * π/3):=by gcongr
     _=C_ld*(4 * π/3)*(u^9*(K186/(c_zf*u^2)^186)) *x^3:=by ring
     _=C_ld*(4 * π/3)*((K186/c_zf^186)/(𝒜 x)^33) *x^3:=by rw[h0f]
     _=_:=by ring
  have h0h:|(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3| ≤ K33*x^3/(𝒜 x)^33:=by
   have h1:|(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3|≤ x^2:=(by rw[abs_le];constructor <;> nlinarith only [hx2]);have h2:1/x≤ K33/(𝒜 x)^33:=(by have h33:=hK33 ho;rwa[𝒼,𝓺 hG,← one_div] at h33)
   calc |(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3|
       ≤ x^2:=h1
     _=x^3*(1/x):=by field_simp[hG.ne']
     _≤ x^3*(K33/(𝒜 x)^33):=by gcongr
     _=K33*x^3/(𝒜 x)^33:=by ring
  have h0v:|z2 x-(1/6:ℝ)*x^3| ≤
    |z2 x-(1/6:ℝ)*(x-1)^3| + |(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3|:=by
   have:=abs_add_le (z2 x-(1/6:ℝ)*(x-1)^3) ((1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3)
   simpa using this
  have h0i:|z2 x-(1/6:ℝ)*(x-1)^3| ≤ ‖∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I)‖:=(by rw[hO,norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) hY)
  have h03:(B1*x^3/(𝒜 x)^33)+(B2*x^3/(𝒜 x)^33) +(B3*x^3/(𝒜 x)^33)+(B4*x^3/(𝒜 x)^33) =B_big*x^3/(𝒜 x)^33:=(by simp only[B_big];ring);have h1:B1*x^3/(𝒜 x)^33 =(C_ld*(𝒜 4)^9+2*K11)*𝒝 1*K363 *x^3/(𝒜 x)^33:=rfl;have h2:B2*x^3/(𝒜 x)^33 =2*C_ld*K9*𝒝 1*K363*x^3/(𝒜 x)^33:=rfl;have h3:B3*x^3/(𝒜 x)^33 =C_ld*(4 * π/3)*(K186/c_zf^186) *x^3/(𝒜 x)^33:=rfl;have h4:B4*x^3/(𝒜 x)^33 =K33*x^3/(𝒜 x)^33:=rfl;linarith only [h0v,h0i,hK,h06,h07,h08,h0h,h03,h1,h2,h3,h4]
 obtain ⟨B_big,hB_big_pos,hbig⟩:=hV;let B_small:ℝ:=(3*(𝒜 4)+1)*((2:ℝ)^11)^33;refine ⟨max B_big B_small,lt_of_lt_of_le hB_big_pos (le_max_left _ _),?_⟩;intro x hx2;have hG:0< x:=by linarith
 have ho:0< 𝒜 x:=𝓖 (by linarith)
 by_cases hxX0:X0≤ x
 ·
  calc |z2 x-(1/6:ℝ)*x^3|
      ≤ B_big*x^3/(𝒜 x)^33:=hbig x hxX0
    _≤ max B_big B_small*x^3/(𝒜 x)^33:=
        dR
          (mR (le_max_left B_big B_small) (by positivity))
          (by positivity)
 ·
  push Not at hxX0
  have h04:𝒜 x≤(2:ℝ)^11:=by
   have:=lL hG hxX0.le
   simpa[X0] using this
  have h05:0≤ z2 x:=by
   refine 𝕃 fun n _=>?_
   have hΛ : 0≤ vM n:=𝒬;positivity
  have h0m:z2 x≤(1/2:ℝ)*x^2*Chebyshev.psi x:=by
   calc z2 x
       ≤ ∑ n∈𝒢 1 (𝒰 x),(1/2:ℝ)*vM n*x^2:=by
         refine 𝓀 fun n hn=>?_
         have hΛ : 0≤ vM n:=𝒬;have hnx:(n:ℝ)≤ x:=(𝓑 hG.le).mp (𝒨.mp hn).2;have hsq:(x-(n:ℝ))^2≤ x^2:=by nlinarith
         have h0:0≤(1/2:ℝ)*vM n:=by positivity
         exact mL hsq h0
     _=(1/2:ℝ)*x^2 * ∑ n∈𝒢 1 (𝒰 x),vM n:=by
         rw[𝓛];refine 𝓍 rfl fun n _=>by ring
     _=(1/2:ℝ)*x^2*Chebyshev.psi x:=by congr 1
  have h0p:Chebyshev.psi x≤6*𝒜 4*x:=by
   have h1:=Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith:1≤ x);have h2:=Chebyshev.theta_le_log4_mul_x hG.le;have h3:Chebyshev.psi x≤ Chebyshev.theta x+2*𝒡 x*𝒜 x:=(by linarith[(abs_le.mp h1).2]);have hsq:𝒡 x*𝒜 x≤2*x:=by
    have hl:𝒜 x≤2*𝒡 x:=by
     have h:=𝕚 (𝔚.mpr hG);have h0q:𝒜 x=2*𝒜 (𝒡 x):=(by rw[𝕗 hG.le];ring);linarith
    nlinarith[𝓋 hG.le,𝓏 x]
   have h0n:1≤ 𝒜 4:=(by rw[𝓃 (by norm_num)];linarith[𝒿]);nlinarith
  have h09:|z2 x-(1/6:ℝ)*x^3|≤(3*𝒜 4+1)*x^3:=by
   rw[abs_le];constructor
   · nlinarith[h05,𝓖 (by norm_num:(1:ℝ)<4)]
   · nlinarith
  have h0r:(𝒜 x)^33≤((2:ℝ)^11)^33:=
   pL ho.le h04 33
  calc |z2 x-(1/6:ℝ)*x^3|
      ≤ (3*𝒜 4+1)*x^3:=h09
    _=(3*𝒜 4+1)*(𝒜 x)^33*x^3/(𝒜 x)^33:=by field_simp[ho.ne']
    _≤ B_small*x^3/(𝒜 x)^33:=by simp only[B_small];gcongr
    _≤ max B_big B_small*x^3/(𝒜 x)^33:=
        dR
          (mR (le_max_right B_big B_small) (by positivity))
          (by positivity)
lemma zg {x h:ℝ} (hx:0≤ x) (hh:0< h) :
  h^2*Chebyshev.psi x≤ z2 (x+2*h)-2*z2 (x+h)+z2 x ∧z2 (x+2*h)-2*z2 (x+h)+z2 x≤ h^2*Chebyshev.psi (x+2*h):=by
 let N:ℕ:=𝒰 (x+2*h);have hV:𝒰 x≤ N:=𝔞 (by linarith);have hW:𝒰 (x+h)≤ N:=𝔞 (by linarith);have ho:∀ y:ℝ,0≤ y→ 𝒰 y≤ N → z2 y = ∑ n∈𝒢 1 N,vM n *(if (n:ℝ)≤ y then (1/2:ℝ)*(y-(n:ℝ))^2 else 0):=by
  intro y hy hfl;unfold z2;have hO:𝒢 1 (𝒰 y)⊆𝒢 1 N:=𝓰 hfl;rw[← 𝔉 hO]
  ·
   refine 𝓍 rfl fun n hn=>?_
   have hny:(n:ℝ)≤ y:=(𝓑 hy).mp (𝒨.mp hn).2;simp only[hny,↓reduceIte];ring
  ·
   intro n hn hnot
   have hn1:1≤ n:=(𝒨.mp hn).1;have hgt:𝒰 y< n:=(by simp only[𝒨,not_and_or,not_le] at hnot;exact hnot.resolve_left (not_lt.mpr hn1));have hH:y<(n:ℝ):=(𝓻 hy).mp hgt;simp[not_le.mpr hH]
 rw[ho (x+2*h) (by linarith) le_rfl,ho (x+h) (by linarith) hW,ho x hx hV,𝓛,← 𝕁,← 𝕅];have hG:∀ y:ℝ,0≤ y→ 𝒰 y≤ N → h^2*Chebyshev.psi y = ∑ n∈𝒢 1 N,vM n*(if (n:ℝ)≤ y then h^2 else 0):=by
  intro y hy hfl;unfold Chebyshev.psi;have hX:𝕈 0 (𝒰 y)=𝒢 1 (𝒰 y):=by ext n;simp only[𝕇,𝒨];omega
  rw[hX,𝓛];have hO:𝒢 1 (𝒰 y)⊆𝒢 1 N:=𝓰 hfl;rw[← 𝔉 hO]
  ·
   refine 𝓍 rfl fun n hn=>?_
   have hny:(n:ℝ)≤ y:=(𝓑 hy).mp (𝒨.mp hn).2;simp only[hny,↓reduceIte];ring
  ·
   intro n hn hnot
   have hn1:1≤ n:=(𝒨.mp hn).1;have hgt:𝒰 y< n:=(by simp only[𝒨,not_and_or,not_le] at hnot;exact hnot.resolve_left (not_lt.mpr hn1));have hH:y<(n:ℝ):=(𝓻 hy).mp hgt;simp[not_le.mpr hH]
 rw[hG x hx hV,hG (x+2*h) (by linarith) le_rfl];constructor
 ·
  refine 𝓀 fun n _=>?_
  have hΛ : 0≤ vM n:=𝒬;have hK:vM n *(if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
   2*(vM n *(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0)) +vM n *(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0) =vM n *((if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
     2*(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0) +(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0)):=by ring
  rw[hK];refine mL ?_ hΛ
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> nlinarith
 ·
  refine 𝓀 fun n _=>?_
  have hΛ : 0≤ vM n:=𝒬;have hK:vM n *(if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
   2*(vM n *(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0)) +vM n *(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0) =vM n *((if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
     2*(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0) +(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0)):=by ring
  rw[hK];refine mL ?_ hΛ
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> nlinarith
lemma zR
  (hZF:∃ (c_zf C_ld:ℝ),0< c_zf∧c_zf≤1/4∧0< C_ld ∧∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(𝒜 T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0 ∧‖q4 s‖≤ C_ld*(𝒜 T)^9) :
  ∃ C_pnt:ℝ,0< C_pnt∧∀ x:ℝ,2≤ x →
   |Chebyshev.theta x-x|≤ C_pnt*x/(𝒜 x)^10:=by
 obtain ⟨B,hB_pos,hpsi2⟩:=zK hZF;have hV:∃ C_psi:ℝ,0< C_psi∧∀ x:ℝ,𝒝 2≤ x →
   |Chebyshev.psi x-x|≤ C_psi*x/(𝒜 x)^11:=by
  let C_psi:ℝ:=1+1000*B;refine ⟨C_psi,by positivity,?_⟩;intro x hx;have hG:0< x:=lt_of_lt_of_le (eP 2) hx;have hO:2≤ 𝒜 x:=(by have:=lL (eP 2) hx;simpa using this);have ho:0< 𝒜 x:=by linarith
  have hx2:2≤ x:=by
   have h1:(2:ℝ)≤ 𝒝 2:=by linarith[aE (2:ℝ)]
   exact h1.trans hx
  let h:ℝ:=x/(𝒜 x)^11;have h03:0< h:=by positivity
  have h0h:(2:ℝ)^11≤(𝒜 x)^11:=
   pL (by norm_num) hO 11
  have h0y:h≤ x/2048:=(by simp only[h];exact dL hG.le (by norm_num) (by linarith[show (2:ℝ)^11=2048 by norm_num]));have hH:∀ a b:ℝ,(1/6:ℝ)*(a+2*b)^3-2*((1/6:ℝ)*(a+b)^3)+(1/6:ℝ)*a^3 =b^2*(a+b):=(by intro a b;ring);have hup:Chebyshev.psi x≤ x+C_psi*x/(𝒜 x)^11:=by
   have hd:=(zg hG.le h03).1;have he0:=hpsi2 x hx2;have he1:=hpsi2 (x+h) (by linarith);have he2:=hpsi2 (x+2*h) (by linarith);have h0c:(𝒜 x)^33≤(𝒜 (x+h))^33:=
    pL ho.le (lL hG (by linarith)) 33
   have h0d:(𝒜 x)^33≤(𝒜 (x+2*h))^33:=
    pL ho.le (lL hG (by linarith)) 33
   have h0s:x+h≤2*x:=by linarith
   have h0p:x+2*h≤2*x:=by linarith
   have hb0:z2 x-(1/6:ℝ)*x^3≤ B*(2*x)^3/(𝒜 x)^33:=by
    calc z2 x-(1/6:ℝ)*x^3≤|z2 x-(1/6:ℝ)*x^3|:=le_abs_self _
      _≤ B*x^3/(𝒜 x)^33:=he0
      _≤ B*(2*x)^3/(𝒜 x)^33:=by gcongr;linarith
   have hb1 : -((z2 (x+h)-(1/6:ℝ)*(x+h)^3))≤ B*(2*x)^3/(𝒜 x)^33:=by
    calc -(z2 (x+h)-(1/6:ℝ)*(x+h)^3)
        ≤ |z2 (x+h)-(1/6:ℝ)*(x+h)^3|:=neg_le_abs _
      _≤ B*(x+h)^3/(𝒜 (x+h))^33:=he1
      _≤ B*(2*x)^3/(𝒜 x)^33:=by gcongr
   have hb2:z2 (x+2*h)-(1/6:ℝ)*(x+2*h)^3≤ B*(2*x)^3/(𝒜 x)^33:=by
    calc z2 (x+2*h)-(1/6:ℝ)*(x+2*h)^3
        ≤ |z2 (x+2*h)-(1/6:ℝ)*(x+2*h)^3|:=le_abs_self _
      _≤ B*(x+2*h)^3/(𝒜 (x+2*h))^33:=he2
      _≤ B*(2*x)^3/(𝒜 x)^33:=by gcongr
   have h04:h^2*Chebyshev.psi x≤ h^2*(x+h)+4*(B*(2*x)^3/(𝒜 x)^33):=(by have hcd:=hH x h;linarith);have h0e:4*(B*(2*x)^3/(𝒜 x)^33)=h^2*(32*B*x/(𝒜 x)^11):=(by simp only[h];field_simp[hG.ne',ho.ne'];ring);rw[h0e] at h04;have hK:Chebyshev.psi x≤(x+h)+32*B*x/(𝒜 x)^11:=by
    have hhh:0< h^2:=by positivity
    nlinarith
   simp only[h,C_psi] at hK ⊢;have hnn:0≤ B*x/(𝒜 x)^11:=by positivity
   linarith[show (1+1000*B)*x/(𝒜 x)^11 =x/(𝒜 x)^11+1000*(B*x/(𝒜 x)^11) by ring,
    show 32*B*x/(𝒜 x)^11=32*(B*x/(𝒜 x)^11) by ring]
  have hlo:x-C_psi*x/(𝒜 x)^11≤ Chebyshev.psi x:=by
   let y:ℝ:=x-2*h;have hW:x/2≤ y:=by simp only[y];linarith
   have h0f:2≤ y:=by
    have h4:(4:ℝ)≤ 𝒝 2:=by
     have h1:(2:ℝ)≤ 𝒝 1:=by linarith[aE (1:ℝ)]
     have hsq:𝒝 (2:ℝ)=𝒝 1*𝒝 1:=by rw[← 𝒤];congr 1;norm_num
     rw[hsq];nlinarith
    linarith
   have hX:0< y:=by linarith
   have h0k:(1/2:ℝ)*𝒜 x≤ 𝒜 y:=by
    have h0z:𝒜 2≤(1/2:ℝ)*𝒜 x:=by
     have h1a:𝒜 2≤1:=(by rw[𝕛 (by norm_num)];linarith[aE (1:ℝ)]);linarith
    calc (1/2:ℝ)*𝒜 x≤ 𝒜 x-𝒜 2:=by linarith
      _=𝒜 (x/2):=(𝓁 hG.ne' (by norm_num)).symm
      _≤ 𝒜 y:=lL (by positivity) hW
   have hZ:0< 𝒜 y:=by linarith
   have h08:x/𝒝 (1/5)≤ y:=by
    have h05:(1:ℝ)/𝒝 (1/5)≤1-1/100:=by
     rw[div_le_iff₀ (eP _)];have h1:(1:ℝ)+1/5≤ 𝒝 (1/5):=by linarith[aE ((1:ℝ)/5)]
     linarith
    have h14:x/𝒝 (1/5)≤(1-1/100)*x:=(by rw[div_eq_mul_inv,mul_comm];exact mR (by simpa[one_div] using h05) hG.le);simp only[y];linarith
   have h00:(9/10:ℝ)*𝒜 x≤ 𝒜 y:=by
    have h1:𝒜 (x/𝒝 (1/5))=𝒜 x-1/5:=(by rw[𝓁 hG.ne' (eP _).ne',𝔡])
    calc (9/10:ℝ)*𝒜 x≤ 𝒜 x-1/5:=by linarith
      _=𝒜 (x/𝒝 (1/5)):=h1.symm
      _≤ 𝒜 y:=lL (by positivity) h08
   have h0t:((9/10:ℝ)^33)*(𝒜 x)^33≤(𝒜 y)^33:=(by rw[← mul_pow];exact pL (by positivity) h00 33);have h0q:(1/40:ℝ)≤(9/10:ℝ)^33:=by norm_num
   have hY:∀ z:ℝ,y≤ z→ z≤ x → B*z^3/(𝒜 z)^33≤40*B*x^3/(𝒜 x)^33:=by
    intro z hzy hzx;have h17:(𝒜 y)^33≤(𝒜 z)^33:=
     pL hZ.le (lL hX hzy) 33
    have h0u:(1/40:ℝ)*(𝒜 x)^33≤(𝒜 z)^33:=by
     have:(1/40:ℝ)*(𝒜 x)^33≤((9/10:ℝ)^33)*(𝒜 x)^33:=by gcongr
     linarith
    have hz0:0≤ z:=hX.le.trans hzy
    calc B*z^3/(𝒜 z)^33
        ≤ B*x^3/((1/40:ℝ)*(𝒜 x)^33):=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) h0u
      _=40*B*x^3/(𝒜 x)^33:=by ring
   have hd:=(zg hX.le h03).2;have h0l:y+2*h=x:=by simp only[y];ring
   rw[h0l] at hd;have he0:=(hpsi2 y h0f).trans (hY y le_rfl (by simp only[y];linarith));have he1:=(hpsi2 (y+h) (by linarith)).trans (hY (y+h) (by linarith) (by simp only[y];linarith));have he2:=(hpsi2 x hx2).trans (hY x (by simp only[y];linarith) le_rfl);have hb0 : -(z2 y-(1/6:ℝ)*y^3)≤40*B*x^3/(𝒜 x)^33:=
    (neg_le_abs _).trans he0
   have hb1:z2 (y+h)-(1/6:ℝ)*(y+h)^3≤40*B*x^3/(𝒜 x)^33:=
    (le_abs_self _).trans he1
   have hb2 : -(z2 x-(1/6:ℝ)*x^3)≤40*B*x^3/(𝒜 x)^33:=
    (neg_le_abs _).trans he2
   have hcd:=hH y h;rw[h0l] at hcd;have h06:h^2*(y+h)-4*(40*B*x^3/(𝒜 x)^33) ≤ h^2*Chebyshev.psi x:=by linarith
   have h0e:4*(40*B*x^3/(𝒜 x)^33)=h^2*(160*B*x/(𝒜 x)^11):=(by simp only[h];field_simp[hG.ne',ho.ne'];ring);rw[h0e] at h06;have hK:(y+h)-160*B*x/(𝒜 x)^11≤ Chebyshev.psi x:=by
    have hhh:0< h^2:=by positivity
    nlinarith
   have hyh:y+h=x-h:=by simp only[y];ring
   rw[hyh] at hK;simp only[h,C_psi] at hK ⊢;have hnn:0≤ B*x/(𝒜 x)^11:=by positivity
   linarith[show (1+1000*B)*x/(𝒜 x)^11 =x/(𝒜 x)^11+1000*(B*x/(𝒜 x)^11) by ring,
    show 160*B*x/(𝒜 x)^11=160*(B*x/(𝒜 x)^11) by ring]
  rw[abs_le];exact ⟨by linarith,by linarith⟩
 obtain ⟨C_psi,hC_psi_pos,hpsi_big⟩:=hV;let K22:ℝ:=((22:ℕ).factorial:ℝ);let C_theta_big:ℝ:=C_psi+2*(2^22*K22);let C_theta_small:ℝ:=(𝒜 4+1)*2^10;refine ⟨max C_theta_big C_theta_small,lt_of_lt_of_le (by positivity:0< C_theta_big) (le_max_left _ _),?_⟩;intro x hx2;have hG:0< x:=by linarith
 have ho:0< 𝒜 x:=𝓖 (by linarith)
 by_cases hxe2:𝒝 2≤ x
 ·
  have hO:2≤ 𝒜 x:=by
   have:=lL (eP 2) hxe2;simpa using this
  have hp:=hpsi_big x hxe2;have h18:=Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith:1≤ x);have h0b:2*𝒡 x*𝒜 x ≤ 2*(2^22*K22)*x/(𝒜 x)^10:=by
   have h22:=qU (show 0<(1/2:ℝ)*𝒜 x by positivity) 22;have h09:𝒝 (-((1/2:ℝ)*𝒜 x))=𝒡 x/x:=by
    have h0m:(0:ℝ)< x^((1/2:ℝ)):=𝕑 hG _;have h07:x^((1/2:ℝ))*x^((1/2:ℝ))=x:=(by rw[← 𝓇 hG];norm_num);have h0a:x^((1/2:ℝ))/x=(x^((1/2:ℝ)))⁻¹:=(by field_simp[hG.ne',h0m.ne'];rw[sq];exact h07);rw[𝔊,show -((1/2:ℝ)*𝒜 x)=𝒜 x*(-(1/2:ℝ)) by ring,← 𝒩 hG,𝒹 hG.le,h0a]
   rw[h09] at h22;have h0g:((1/2:ℝ)*𝒜 x)^22=(𝒜 x)^22/2^22:=by ring
   rw[h0g] at h22;have h0v:𝒡 x/x≤2^22*K22/(𝒜 x)^22:=by
    calc 𝒡 x/x≤ K22/((𝒜 x)^22/2^22):=h22
      _=2^22*K22/(𝒜 x)^22:=by ring
   have h1b:=mR h0v (show 0≤2*x*𝒜 x by positivity);have h1c:𝒡 x/x*(2*x*𝒜 x)=2*𝒡 x*𝒜 x:=(by field_simp[hG.ne']);have h1d:2^22*K22/(𝒜 x)^22*(2*x*𝒜 x) ≤ 2*(2^22*K22)*x/(𝒜 x)^10:=by
    have h1:2^22*K22/(𝒜 x)^22*(2*x*𝒜 x) =2*(2^22*K22)*x/(𝒜 x)^21:=by
     have h0w:(𝒜 x)^22=(𝒜 x)^21*𝒜 x:=by ring
     rw[h0w];field_simp[ho.ne']
    rw[h1];have h0n:(𝒜 x)^10≤(𝒜 x)^21:=pow_le_pow_right₀ (by linarith) (by norm_num);exact dL (by positivity) (by positivity) h0n
   linarith
  have h0r:C_psi*x/(𝒜 x)^11≤ C_psi*x/(𝒜 x)^10:=(by have h0o:(𝒜 x)^10≤(𝒜 x)^11:=pow_le_pow_right₀ (by linarith) (by norm_num);exact dL (by positivity) (by positivity) h0o);have h1e:|Chebyshev.theta x-x|≤|Chebyshev.psi x-x| + |Chebyshev.psi x-Chebyshev.theta x|:=by
   have h1:Chebyshev.theta x-x=(Chebyshev.psi x-x)-(Chebyshev.psi x-Chebyshev.theta x):=by ring
   rw[h1];exact abs_sub _ _
  calc |Chebyshev.theta x-x|
      ≤ C_psi*x/(𝒜 x)^10+2*(2^22*K22)*x/(𝒜 x)^10:=by linarith
    _=C_theta_big*x/(𝒜 x)^10:=by simp only[C_theta_big];ring
    _≤ max C_theta_big C_theta_small*x/(𝒜 x)^10:=by gcongr;exact le_max_left _ _
 ·
  push Not at hxe2
  have h02:𝒜 x≤2:=(by have:=lL hG hxe2.le;simpa using this);have h0i:0≤ Chebyshev.theta x:=Chebyshev.theta_nonneg x;have h0j:Chebyshev.theta x≤ 𝒜 4*x:=Chebyshev.theta_le_log4_mul_x hG.le;have h0x:|Chebyshev.theta x-x|≤(𝒜 4+1)*x:=by
   rw[abs_le];constructor
   · nlinarith[𝓖 (by norm_num:(1:ℝ)<4)]
   · linarith
  have h1f:(𝒜 x)^10≤2^10:=pL ho.le h02 10
  calc |Chebyshev.theta x-x|
      ≤ (𝒜 4+1)*x:=h0x
    _=(𝒜 4+1)*(𝒜 x)^10*x/(𝒜 x)^10:=by field_simp[ho.ne']
    _≤ C_theta_small*x/(𝒜 x)^10:=by simp only[C_theta_small];gcongr
    _≤ max C_theta_big C_theta_small*x/(𝒜 x)^10:=by gcongr;exact le_max_right _ _
end P2
end Erdos1100H1Proof

end

section

/- Interval counts for the signed Type Ib term of the registered reduction. -/

open Finset

namespace TypeIbMean

def residueSlice (W L N : ℕ) (r : ZMod W) : Finset ℕ :=
  (Ioc L N).filter (fun n : ℕ => (n : ZMod W) = r)

def divisorSlice (W U c N m : ℕ) (r : ZMod W) : Finset ℕ :=
  (residueSlice W 0 N r).filter (fun n => U < n + c ∧ m ∣ n + c)

theorem abs_residue_card_error {W : ℕ} (hW : 0 < W) (N : ℕ) (r : ZMod W) :
    |((residueSlice W 0 N r).card : ℝ) - (N : ℝ) / W| ≤ 1 := by
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  obtain ⟨hlo, hhi⟩ :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.card_residue_class_Ioc
      W hW r N
  change N / W ≤ (residueSlice W 0 N r).card at hlo
  change (residueSlice W 0 N r).card ≤ N / W + 1 at hhi
  have hlo' : ((N / W : ℕ) : ℝ) ≤ ((residueSlice W 0 N r).card : ℝ) := by exact_mod_cast hlo
  have hhi' : ((residueSlice W 0 N r).card : ℝ) ≤ ((N / W : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
  have hdiv_lo : ((N / W : ℕ) : ℝ) ≤ (N : ℝ) / W := by
    apply (le_div_iff₀ hWr).mpr
    exact_mod_cast (Nat.div_mul_le_self N W)
  have hdiv_hi : (N : ℝ) / W ≤ ((N / W : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hWr).mpr
    exact_mod_cast (show N ≤ (N / W + 1) * W by
      simpa [Nat.add_mul] using (Nat.lt_div_mul_add (a := N) hW).le)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_interval_card_error {W L N : ℕ} (hW : 0 < W) (hLN : L ≤ N) (r : ZMod W) :
    |((residueSlice W L N r).card : ℝ) - ((N : ℝ) - L) / W| ≤ 2 := by
  have hsub : residueSlice W 0 L r ⊆ residueSlice W 0 N r := by
    intro n hn
    simp only [residueSlice, mem_filter, mem_Ioc] at hn ⊢
    exact ⟨⟨hn.1.1, hn.1.2.trans hLN⟩, hn.2⟩
  have heq : residueSlice W L N r = residueSlice W 0 N r \ residueSlice W 0 L r := by
    ext n
    simp only [residueSlice, mem_filter, mem_Ioc, mem_sdiff]
    constructor
    · rintro ⟨⟨hnL, hnN⟩, hn⟩
      refine ⟨⟨⟨by omega, hnN⟩, hn⟩, ?_⟩
      rintro ⟨⟨_, h⟩, _⟩
      omega
    · rintro ⟨⟨⟨hnpos, hnN⟩, hn⟩, hnot⟩
      refine ⟨⟨?_, hnN⟩, hn⟩
      by_contra! h
      exact hnot ⟨⟨hnpos, h⟩, hn⟩
  have hcard : ((residueSlice W L N r).card : ℝ) =
      ((residueSlice W 0 N r).card : ℝ) - ((residueSlice W 0 L r).card : ℝ) := by
    rw [heq, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  rw [hcard, sub_div]
  have hN := abs_le.mp (abs_residue_card_error hW N r)
  have hL := abs_le.mp (abs_residue_card_error hW L r)
  exact abs_le.mpr ⟨by linarith [hN.1, hL.2], by linarith [hN.2, hL.1]⟩

theorem abs_divisor_card_error {W m : ℕ} (hW : 0 < W) (hm : 0 < m)
    (hcop : W.Coprime m) (c U N : ℕ) (r : ZMod W) :
    |((divisorSlice W U c N m r).card : ℝ) -
        ((N : ℝ) - (min N (U - c) : ℕ)) / ((W : ℝ) * m)| ≤ 2 := by
  let e := ZMod.chineseRemainder hcop
  let a : ZMod (W * m) := e.symm (r, -(c : ZMod m))
  have hcrt (n : ℕ) : (n : ZMod (W * m)) = a ↔ (n : ZMod W) = r ∧ m ∣ n + c := by
    rw [← e.injective.eq_iff, map_natCast, show e a = (r, -(c : ZMod m)) from e.apply_symm_apply _]
    change ((n : ZMod W), (n : ZMod m)) = (r, -(c : ZMod m)) ↔ _
    rw [Prod.mk.injEq, eq_neg_iff_add_eq_zero, ← 𝓾, ZMod.natCast_eq_zero_iff]
  have heq : divisorSlice W U c N m r = residueSlice (W * m) (min N (U - c)) N a := by
    ext n
    simp only [divisorSlice, residueSlice, mem_filter, mem_Ioc, hcrt]
    constructor
    · rintro ⟨⟨⟨hn, hnN⟩, hr⟩, hU, hdvd⟩
      exact ⟨⟨by omega, hnN⟩, hr, hdvd⟩
    · rintro ⟨⟨hn, hnN⟩, hr, hdvd⟩
      exact ⟨⟨⟨by omega, hnN⟩, hr⟩, by omega, hdvd⟩
  rw [heq]
  simpa only [𝓽] using
    abs_interval_card_error (𝔅 hW hm) (min_le_left N (U - c)) a

end TypeIbMean

end

section

/- The signed Type Ib mean factors into weighted coprime Möbius and von Mangoldt sums. -/

open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

namespace TypeIbMean

def coprimeRange (W U : ℕ) : Finset ℕ := (Icc 1 U).filter (𝔆 · W)

noncomputable def mangoldtHarmonic (W U : ℕ) : ℝ :=
  ∑ b ∈ coprimeRange W U, Λ b / (b : ℝ)

noncomputable def moebiusHarmonic (W U : ℕ) : ℝ :=
  ∑ d ∈ coprimeRange W U, (μ d : ℝ) / (d : ℝ)

noncomputable def signedNumerator (W U c N : ℕ) (r : ZMod W) : ℝ :=
  ∑ n ∈ residueSlice W 0 N r,
    if U < n + c then
      -((W.totient : ℝ) / W) *
        ∑ a ∈ (n + c).divisors.filter (fun a => (n + c) / a ≤ U),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + c) / a)
    else 0

noncomputable def signedMainTerm (W U c N : ℕ) : ℝ :=
  -((W.totient : ℝ) / W) * (((N : ℝ) - (min N (U - c) : ℕ)) / W) *
    (mangoldtHarmonic W U * moebiusHarmonic W U)

theorem signedNumerator_eq (W U c N : ℕ) (r : ZMod W)
    (hr : IsUnit (r + (c : ZMod W))) :
    signedNumerator W U c N r =
      -((W.totient : ℝ) / W) *
        ∑ b ∈ coprimeRange W U, ∑ d ∈ coprimeRange W U,
          (μ d : ℝ) * Λ b * ((divisorSlice W U c N (b * d) r).card : ℝ) := by
  have hs (n : ℕ) (hn : n ∈ residueSlice W 0 N r) : (n : ZMod W) = r :=
    (mem_filter.mp hn).2
  have hsum :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.sum_typeIb_interchange
      W U c r hr (residueSlice W 0 N r) hs (fun _ => (1 : ℝ))
  simpa only [signedNumerator, coprimeRange, divisorSlice, mul_one, sum_const, nsmul_eq_mul] using hsum

private theorem idealCount_sum {W : ℕ} (hW : 0 < W) (U : ℕ) (x : ℝ) :
    (∑ b ∈ coprimeRange W U, ∑ d ∈ coprimeRange W U,
      (μ d : ℝ) * Λ b * (x / ((W : ℝ) * ↑(b * d)))) =
      (x / W) * (mangoldtHarmonic W U * moebiusHarmonic W U) := by
  rw [mangoldtHarmonic, moebiusHarmonic, sum_mul, mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro d hd
  have hb0 : 0 < b := 𝒷.mp (mem_Icc.mp (mem_filter.mp hb).1).1
  have hd0 : 0 < d := 𝒷.mp (mem_Icc.mp (mem_filter.mp hd).1).1
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hW' : (W : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem abs_factorization_error {W : ℕ} (hW : 0 < W) (U c N : ℕ) (r : ZMod W)
    (hr : IsUnit (r + (c : ZMod W))) :
    |signedNumerator W U c N r - signedMainTerm W U c N|
      ≤ 2 * (𝒜 4 + 4) * (U : ℝ) ^ 2 := by
  let D := coprimeRange W U
  let x : ℝ := (N : ℝ) - (min N (U - c) : ℕ)
  let coeff : ℝ := (W.totient : ℝ) / W
  let discrepancy (b d : ℕ) : ℝ :=
    ((divisorSlice W U c N (b * d) r).card : ℝ) - x / ((W : ℝ) * ↑(b * d))
  have coeff_nonneg : 0 ≤ coeff := by dsimp [coeff]; positivity
  have coeff_le : coeff ≤ 1 :=
    (div_le_one (by exact_mod_cast hW : 0 < (W : ℝ))).2 (by exact_mod_cast 𝔝 W)
  have hdiff : signedNumerator W U c N r - signedMainTerm W U c N =
      -coeff * ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b * discrepancy b d := by
    rw [signedNumerator_eq W U c N r hr, signedMainTerm]
    change -coeff * (∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
      ((divisorSlice W U c N (b * d) r).card : ℝ)) -
      -coeff * (x / W) * (mangoldtHarmonic W U * moebiusHarmonic W U) = _
    rw [mul_assoc (-coeff), ← idealCount_sum hW U x, ← mul_sub]
    simp only [D, discrepancy, mul_sub, sum_sub_distrib]
  have hd (b : ℕ) (hb : b ∈ D) (d : ℕ) (hd : d ∈ D) : |discrepancy b d| ≤ 2 := by
    obtain ⟨hb', hbW⟩ := mem_filter.mp hb
    obtain ⟨hd', hdW⟩ := mem_filter.mp hd
    have hbd0 : 0 < b * d := 𝔅
      (𝒷.mp (mem_Icc.mp hb').1) (𝒷.mp (mem_Icc.mp hd').1)
    exact abs_divisor_card_error hW hbd0 (hbW.mul_left hdW).symm c U N r
  have hterm (b : ℕ) (hb : b ∈ D) (d : ℕ) (hd' : d ∈ D) :
      |(μ d : ℝ) * Λ b * discrepancy b d| ≤ 2 * Λ b := by
    have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
    rw [abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg]
    calc
      |(μ d : ℝ)| * Λ b * |discrepancy b d| ≤ (1 : ℝ) * Λ b * 2 := by
        gcongr
        exact hd b hb d hd'
      _ = 2 * Λ b := by ring
  have hcard : D.card ≤ U := by
    calc D.card ≤ (Icc 1 U : Finset ℕ).card := card_le_card (filter_subset _ _)
      _ = U := by simp
  have hpsi : (∑ b ∈ D, Λ b) ≤ (𝒜 4 + 4) * U := by
    have hsub : D ⊆ Ioc 0 U := by
      intro b hb
      obtain ⟨hb0, hbu⟩ := mem_Icc.mp (mem_filter.mp hb).1
      exact mem_Ioc.mpr ⟨by omega, hbu⟩
    calc
      (∑ b ∈ D, Λ b) ≤ ∑ b ∈ Ioc 0 U, Λ b :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
      _ = Chebyshev.psi (U : ℝ) := by rw [Chebyshev.psi, 𝓯]
      _ ≤ (𝒜 4 + 4) * U := Chebyshev.psi_le_const_mul_self (by positivity)
  rw [hdiff, abs_mul, abs_neg, abs_of_nonneg coeff_nonneg]
  calc
    coeff * |∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b * discrepancy b d|
        ≤ coeff * ∑ b ∈ D, ∑ d ∈ D, |(μ d : ℝ) * Λ b * discrepancy b d| := by
      gcongr
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => abs_sum_le_sum_abs _ _)
    _ ≤ coeff * ∑ b ∈ D, ∑ d ∈ D, 2 * Λ b := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun b hb => sum_le_sum fun d hd' => hterm b hb d hd') coeff_nonneg
    _ = coeff * (D.card * (2 * ∑ b ∈ D, Λ b)) := by
      simp only [sum_const, nsmul_eq_mul, ← mul_sum]
    _ ≤ 1 * ((U : ℝ) * (2 * ((𝒜 4 + 4) * U))) := by
      have hcard' : (D.card : ℝ) ≤ U := by exact_mod_cast hcard
      have hΛ : 0 ≤ ∑ b ∈ D, Λ b := sum_nonneg fun _ _ => vonMangoldt_nonneg
      gcongr
    _ = 2 * (𝒜 4 + 4) * (U : ℝ) ^ 2 := by ring


end TypeIbMean

end

section

/- Native cutoff and normalization of the signed Type Ib zero-frequency mean. -/

open Filter Finset
open scoped Topology

namespace TypeIbMean

open OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

def cutoff (N : ℕ) : ℕ := N.sqrt.sqrt + 1

noncomputable def nativeMean (W c N : ℕ) (r : ZMod W) : ℝ :=
  signedNumerator W (cutoff N) c N r / ((N + 1 : ℕ) : ℝ)

noncomputable def nativeMainTerm (W c N : ℕ) : ℝ :=
  signedMainTerm W (cutoff N) c N / ((N + 1 : ℕ) : ℝ)

theorem exact_H2 : H2 ↔
    ∀ (W c : ℕ), 0 < W → ∀ r : ZMod W, IsUnit (r + (c : ZMod W)) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, |nativeMean W c N r| ≤ C := Iff.rfl

private lemma cutoff_sq (N : ℕ) :
    (cutoff N : ℝ) ^ 2 ≤ 4 * 𝒡 ((N + 1 : ℕ) : ℝ) := by
  have houter : (N.sqrt.sqrt : ℝ) ^ 2 ≤ (N.sqrt : ℝ) := by
    exact_mod_cast 𝔢 N.sqrt
  have hinner : (N.sqrt : ℝ) ≤ 𝒡 (N : ℝ) := by
    rw [𝕜 (by positivity) (by positivity)]
    exact_mod_cast 𝔢 N
  have hnext : 𝒡 (N : ℝ) ≤ 𝒡 ((N + 1 : ℕ) : ℝ) := 𝒺 (by exact_mod_cast 𝓱 N)
  have hone : (1 : ℝ) ≤ 𝒡 ((N + 1 : ℕ) : ℝ) := by
    simp
  rw [cutoff, 𝓾, 𝓭]
  nlinarith [sq_nonneg ((N.sqrt.sqrt : ℝ) - 1)]

theorem abs_native_error {W : ℕ} (hW : 0 < W) (c N : ℕ) (r : ZMod W)
    (hr : IsUnit (r + (c : ZMod W))) :
    |nativeMean W c N r - nativeMainTerm W c N| ≤
      8 * (𝒜 4 + 4) / 𝒡 ((N + 1 : ℕ) : ℝ) := by
  let X : ℝ := ((N + 1 : ℕ) : ℝ)
  have hX : 0 < X := by dsimp [X]; positivity
  have hs : 0 < 𝒡 X := 𝔚.mpr hX
  have hK : 0 ≤ 2 * (𝒜 4 + 4) := by positivity
  have h := (abs_factorization_error hW (cutoff N) c N r hr).trans
    (mul_le_mul_of_nonneg_left (cutoff_sq N) hK)
  change |signedNumerator W (cutoff N) c N r / X -
      signedMainTerm W (cutoff N) c N / X| ≤ _
  rw [← sub_div, abs_div, abs_of_pos hX]
  calc
    _ ≤ 2 * (𝒜 4 + 4) * (4 * 𝒡 X) / X :=
      div_le_div_of_nonneg_right h hX.le
    _ = 2 * (𝒜 4 + 4) * (4 * 𝒡 X) / (𝒡 X) ^ 2 := by
      rw [𝕏 hX.le]
    _ = 8 * (𝒜 4 + 4) / 𝒡 X := by
      field_simp [hs.ne']
      ring

theorem native_error_tends_to_zero {W : ℕ} (hW : 0 < W) (c : ℕ) (r : ZMod W)
    (hr : IsUnit (r + (c : ZMod W))) :
    Tendsto (fun N => nativeMean W c N r - nativeMainTerm W c N) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have htop := (𝕍.comp ht).const_div_atTop (8 * (𝒜 4 + 4))
  refine squeeze_zero_norm (fun N => ?_) htop
  simpa only [𝒧, Function.comp_apply] using abs_native_error hW c N r hr

private lemma sqrt_sq_nat (u : ℕ) : (u ^ 2).sqrt = u := by
  apply le_antisymm
  · have h : (u ^ 2).sqrt < u + 1 :=
      Nat.sqrt_lt'.mpr (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))
    omega
  · exact Nat.le_sqrt'.mpr le_rfl

theorem cutoff_pow_four (u : ℕ) : cutoff (u ^ 4) = u + 1 := by
  unfold cutoff
  rw [show u ^ 4 = (u ^ 2) ^ 2 by rw [← pow_mul], sqrt_sq_nat, sqrt_sq_nat]

theorem cutoff_tendsto_atTop : Tendsto cutoff atTop atTop := by
  refine tendsto_atTop.2 fun u => (eventually_ge_atTop (u ^ 4)).mono ?_
  intro N hN
  have h : cutoff (u ^ 4) ≤ cutoff N :=
    Nat.add_le_add_right (𝔗 (𝔗 hN)) 1
  rw [cutoff_pow_four] at h
  omega

theorem h2_of_eventual_harmonic_product_bound
    (hbound : ∀ W : ℕ, 0 < W → ∃ B : ℝ, 0 < B ∧
      ∀ᶠ U : ℕ in atTop, |mangoldtHarmonic W U * moebiusHarmonic W U| ≤ B) :
    H2 := by
  apply exact_H2.mpr
  intro W c hW r hr
  obtain ⟨B, hB, hbound⟩ := hbound W hW
  refine ⟨B + 1, by positivity, ?_⟩
  have herr := (Metric.tendsto_nhds.mp (native_error_tends_to_zero hW c r hr)) 1 one_pos
  filter_upwards [cutoff_tendsto_atTop.eventually hbound, herr] with N hN hE
  rw [𝕞, sub_zero] at hE
  have hTerm : |nativeMainTerm W c N| ≤ B := by
    let x : ℝ := (N : ℝ) - (min N (cutoff N - c) : ℕ)
    have hx : 0 ≤ x := by
      dsimp [x]
      exact sub_nonneg.mpr (by exact_mod_cast min_le_left N (cutoff N - c))
    have hxN : x ≤ (N : ℝ) := by
      dsimp [x]
      exact sub_le_self _ (𝓚 _)
    have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
    have hden : 0 < (((N + 1 : ℕ) : ℝ)) := by positivity
    have hw : (W.totient : ℝ) / W ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < W)).mpr (by exact_mod_cast 𝔝 W)
    have hxdiv : x / W ≤ ((N + 1 : ℕ) : ℝ) :=
      (div_le_self hx hW').trans (hxN.trans (by exact_mod_cast 𝓱 N))
    unfold nativeMainTerm signedMainTerm
    change |(-(↑W.totient / (W : ℝ)) * (x / W) *
      (mangoldtHarmonic W (cutoff N) * moebiusHarmonic W (cutoff N))) / _| ≤ B
    rw [abs_div, abs_of_pos hden, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (W.totient : ℝ) / W),
      abs_of_nonneg (div_nonneg hx (by positivity))]
    apply (div_le_iff₀ hden).mpr
    calc
      _ ≤ 1 * ((N + 1 : ℕ) : ℝ) * B := by gcongr
      _ = _ := by ring
  have htri := abs_add_le (nativeMean W c N r - nativeMainTerm W c N) (nativeMainTerm W c N)
  rw [sub_add_cancel] at htri
  linarith


end TypeIbMean

end

section

/- Logarithmic Möbius cancellation over the actual coprime cutoffs. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace TypeIbMean

private noncomputable def logTimes (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n * 𝒜 n, by simp⟩

private lemma logTimes_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    logTimes f n = f n * 𝒜 n := rfl

private theorem logTimes_mul (f g : ArithmeticFunction ℝ) :
    logTimes (f * g) = logTimes f * g + f * logTimes g := by
  ext n
  simp only [logTimes_apply, 𝔔, 𝓘]
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have hn := (𝒴.mp hp).1
  have ha : (p.1 : ℝ) ≠ 0 := by exact_mod_cast 𝓔 hp
  have hb : (p.2 : ℝ) ≠ 0 := by exact_mod_cast 𝓐 hp
  rw [← hn, 𝓽, 𝕙 ha hb]
  ring

private theorem logTimes_moebius :
    logTimes (μ : ArithmeticFunction ℝ) = -((μ : ArithmeticFunction ℝ) * Λ) := by
  have hζ : logTimes (ζ : ArithmeticFunction ℝ) = 𝔓 := by
    ext n
    by_cases hn : n = 0
    · simp [hn]
    · simp [logTimes_apply, hn, 𝔒]
  have h1 : logTimes (1 : ArithmeticFunction ℝ) = 0 := by
    ext n
    by_cases hn : n = 1
    · simp [hn, logTimes]
    · simp [logTimes, 𝔏 hn]
  have h := logTimes_mul (μ : ArithmeticFunction ℝ) (ζ : ArithmeticFunction ℝ)
  rw [coe_moebius_mul_coe_zeta, h1, hζ, moebius_mul_log_eq_vonMangoldt] at h
  have h' : logTimes (μ : ArithmeticFunction ℝ) * ζ = -Λ :=
    eq_neg_of_add_eq_zero_left h.symm
  calc
    _ = logTimes (μ : ArithmeticFunction ℝ) * ((ζ : ArithmeticFunction ℝ) * μ) := by
      rw [coe_zeta_mul_coe_moebius, mul_one]
    _ = (-Λ) * (μ : ArithmeticFunction ℝ) := by rw [← mul_assoc, h']
    _ = -(Λ * (μ : ArithmeticFunction ℝ)) :=
      neg_mul (Λ : ArithmeticFunction ℝ) (μ : ArithmeticFunction ℝ)
    _ = _ := congrArg Neg.neg (mul_comm (Λ : ArithmeticFunction ℝ) (μ : ArithmeticFunction ℝ))

theorem sum_coprime_antidiagonal (W U : ℕ) (f g : ℕ → ℝ) :
    (∑ n ∈ coprimeRange W U, ∑ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2) =
      ∑ a ∈ coprimeRange W U, ∑ b ∈ coprimeRange W (U / a), f a * g b := by
  rw [sum_sigma' (coprimeRange W U) Nat.divisorsAntidiagonal (fun _ p => f p.1 * g p.2),
    sum_sigma' (coprimeRange W U) (fun a => coprimeRange W (U / a)) (fun a b => f a * g b)]
  refine sum_nbij' (fun p => ⟨p.2.1, p.2.2⟩) (fun p => ⟨p.1 * p.2, p.1, p.2⟩)
    ?_ ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨n, a, b⟩ hp
    obtain ⟨hn, hab⟩ := mem_sigma.mp hp
    obtain ⟨⟨hn1, hnU⟩, hc⟩ := (mem_filter.mp hn).imp mem_Icc.mp id
    obtain ⟨heq, hn0⟩ := 𝒴.mp hab
    change a * b = n at heq
    have ha : 0 < a := 𝓨 (𝓔 hab)
    have hb : 0 < b := 𝓨 (𝓐 hab)
    obtain ⟨haW, hbW⟩ := 𝓸.mp (heq ▸ hc)
    have habU : a * b ≤ U := heq ▸ hnU
    have haU := (Nat.le_mul_of_pos_right a hb).trans habU
    have hbU : b ≤ U / a := (𝔃 ha).mpr (by simpa [𝔣] using habU)
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, haU⟩, haW⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hb, hbU⟩, hbW⟩⟩
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := mem_sigma.mp hp
    obtain ⟨⟨ha0, _⟩, haW⟩ := (mem_filter.mp ha).imp mem_Icc.mp id
    obtain ⟨⟨hb0, hbU⟩, hbW⟩ := (mem_filter.mp hb).imp mem_Icc.mp id
    have hab : 0 < a * b := 𝔅 ha0 hb0
    have habU : a * b ≤ U := by
      simpa [𝔣] using (𝔃 ha0).mp hbU
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hab, habU⟩,
      𝓸.mpr ⟨haW, hbW⟩⟩, 𝒴.mpr ⟨rfl, hab.ne'⟩⟩
  · rintro ⟨n, a, b⟩ hp
    have h := (𝒴.mp (mem_sigma.mp hp).2).1
    change a * b = n at h
    subst n
    rfl

noncomputable def realMangoldtHarmonic (W : ℕ) (x : ℝ) : ℝ :=
  mangoldtHarmonic W ⌊x⌋₊

theorem log_moebiusHarmonic_eq (W : ℕ) {U : ℕ} (hU : 0 < U) :
    𝒜 U * moebiusHarmonic W U =
      ∑ d ∈ coprimeRange W U, ((μ d : ℝ) / d) *
        (𝒜 ((U : ℝ) / d) - realMangoldtHarmonic W ((U : ℝ) / d)) := by
  let D := coprimeRange W U
  have hconv :
      (∑ n ∈ D, ((μ n : ℝ) / n) * 𝒜 n) =
        -(∑ d ∈ D, ((μ d : ℝ) / d) * mangoldtHarmonic W (U / d)) := by
    simp_rw [mangoldtHarmonic, mul_sum]
    rw [← sum_coprime_antidiagonal W U (fun d => (μ d : ℝ) / d) (fun b => Λ b / (b : ℝ)),
      ← sum_neg_distrib]
    apply sum_congr rfl
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast (𝒷.mp (mem_Icc.mp (mem_filter.mp hn).1).1).ne'
    have h := congrArg (fun f : ArithmeticFunction ℝ => f n) logTimes_moebius
    simp only [logTimes_apply, 𝔐, 𝓘, intCoe_apply] at h
    rw [div_mul_eq_mul_div, h, neg_div, 𝕄]
    congr 1
    apply sum_congr rfl
    intro p hp
    have heq := (𝒴.mp hp).1
    rw [← heq, 𝓽, div_mul_div_comm]
  have hsum : (∑ d ∈ D, ((μ d : ℝ) / d) *
      (𝒜 ((U : ℝ) / d) - realMangoldtHarmonic W ((U : ℝ) / d))) =
      ∑ d ∈ D, ((μ d : ℝ) / d) *
        ((𝒜 U - 𝒜 d) - mangoldtHarmonic W (U / d)) := by
    apply sum_congr rfl
    intro d hd
    have hd0 : (d : ℝ) ≠ 0 := by
      exact_mod_cast (𝒷.mp (mem_Icc.mp (mem_filter.mp hd).1).1).ne'
    have hU0 : (U : ℝ) ≠ 0 := by positivity
    rw [𝓁 hU0 hd0, realMangoldtHarmonic, Nat.floor_div_natCast, 𝓯]
  change 𝒜 U * moebiusHarmonic W U = _
  rw [hsum]
  simp only [mul_sub, sum_sub_distrib, hconv, moebiusHarmonic, ← sum_mul, D]
  ring

end TypeIbMean

end

section

/- A uniformly summable real logarithmic kernel for the coprime Möbius bound. -/

open Filter Finset MeasureTheory
open scoped Topology Interval ArithmeticFunction.Moebius

namespace TypeIbMean

noncomputable def logKernel (U t : ℝ) : ℝ :=
  1 / (t * (1 + 𝒜 U - 𝒜 t) ^ 2)

private theorem logKernel_integrable {U a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ U) :
    IntervalIntegrable (logKernel U) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [𝒦 hab]
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (ha.trans ht.1)
  have hl : 0 < 1 + 𝒜 U - 𝒜 t := by
    linarith [𝒱 ht0 (ht.2.trans hb)]
  exact (continuousAt_const.div
    (continuousAt_id.mul ((continuousAt_const.sub (𝔀 ht0.ne')).pow 2))
    (mul_ne_zero ht0.ne' (pow_ne_zero _ hl.ne'))).continuousWithinAt

private theorem logKernel_integral_le_one {b U : ℝ} (hb : 1 ≤ b) (hU : b ≤ U) :
    ∫ t in (1 : ℝ)..b, logKernel U t ≤ 1 := by
  let F : ℝ → ℝ := fun t => (1 + 𝒜 U - 𝒜 t)⁻¹
  have hf (t : ℝ) (ht : t ∈ 𝒻 (1 : ℝ) b) : HasDerivAt F (logKernel U t) t := by
    rw [𝒦 hb] at ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht.1
    have hl : 0 < 1 + 𝒜 U - 𝒜 t := by
      linarith [𝒱 ht0 (ht.2.trans hU)]
    have h := ((hasDerivAt_const t (1 + 𝒜 U)).sub (𝔇 ht0.ne')).inv hl.ne'
    change HasDerivAt F (-(0 - t⁻¹) / (1 + 𝒜 U - 𝒜 t) ^ 2) t at h
    simpa [logKernel, div_eq_mul_inv, mul_inv_rev, mul_comm] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf (logKernel_integrable le_rfl hb hU)]
  have hlogU : 0 ≤ 𝒜 U := 𝒥 (hb.trans hU)
  have hlogb : 𝒜 b ≤ 𝒜 U := 𝒱 (zero_lt_one.trans_le hb) hU
  have hF1 : 0 ≤ F 1 := by simp [F, inv_nonneg.mpr (by linarith : 0 ≤ 1 + 𝒜 U)]
  have hFb : F b ≤ 1 := by
    dsimp [F]
    rw [inv_le_one₀ (by linarith : 0 < 1 + 𝒜 U - 𝒜 b)]
    linarith
  linarith

private theorem logKernel_step {U d : ℕ} (hd : 1 ≤ d) (hdU : d < U) :
    logKernel U d ≤ 2 * ∫ t in (d : ℝ)..↑(d + 1), logKernel U t := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdu : ((d + 1 : ℕ) : ℝ) ≤ U := by exact_mod_cast hdU
  have hdd : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast 𝓱 d
  have h0 : (0 : ℝ) < d := zero_lt_one.trans_le hd1
  have hInt := logKernel_integrable hd1 hdd hdu
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (d : ℝ) ↑(d + 1)) :
      logKernel U d ≤ 2 * logKernel U t := by
    have ht0 := h0.trans_le ht.1
    have htm : t ≤ 2 * (d : ℝ) := by push_cast at ht; linarith [ht.2]
    have hld := 𝒱 h0 ht.1
    have hlu := 𝒱 ht0 (ht.2.trans hdu)
    have hlpow : (1 + 𝒜 U - 𝒜 t) ^ 2 ≤
        (1 + 𝒜 U - 𝒜 (d : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hpos : 0 < (d : ℝ) * (1 + 𝒜 U - 𝒜 (d : ℝ)) ^ 2 :=
      mul_pos h0 (pow_pos (by linarith) 2)
    have hpos' : 0 < t * (1 + 𝒜 U - 𝒜 t) ^ 2 :=
      mul_pos ht0 (pow_pos (by linarith) 2)
    rw [logKernel, logKernel, mul_one_div, div_le_div_iff₀ hpos hpos', one_mul]
    calc
      _ ≤ (2 * (d : ℝ)) * (1 + 𝒜 U - 𝒜 (d : ℝ)) ^ 2 :=
        mul_le_mul htm hlpow (by positivity) (by positivity)
      _ = _ := by ring
  calc
    logKernel U d = ∫ _t in (d : ℝ)..↑(d + 1), logKernel U d := by
      rw [intervalIntegral.integral_const, 𝓾, 𝓭]
      simp
    _ ≤ ∫ t in (d : ℝ)..↑(d + 1), 2 * logKernel U t :=
      intervalIntegral.integral_mono_on hdd intervalIntegrable_const (hInt.const_mul 2) hpt
    _ = _ := intervalIntegral.integral_const_mul _ _

theorem sum_logKernel_le_three {U : ℕ} (hU : 1 ≤ U) :
    (∑ d ∈ Icc 1 U, logKernel U d) ≤ 3 := by
  have hsum := sum_le_sum (s := Ico 1 U)
    (f := fun d : ℕ => logKernel U d)
    (g := fun d : ℕ => 2 * ∫ t in (d : ℝ)..↑(d + 1), logKernel U t)
    (fun d hd => logKernel_step (mem_Ico.mp hd).1 (mem_Ico.mp hd).2)
  rw [← mul_sum, intervalIntegral.sum_integral_adjacent_intervals_Ico hU] at hsum
  · have hintegral : ∫ t in (1 : ℝ)..(U : ℝ), logKernel U t ≤ 1 :=
      logKernel_integral_le_one (by exact_mod_cast hU) le_rfl
    have hlast : logKernel U U ≤ 1 := by
      simp [logKernel, inv_le_one₀ (by positivity : 0 < (U : ℝ)), show (1 : ℝ) ≤ U by exact_mod_cast hU]
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top hU]
    push_cast at hsum
    linarith
  · intro d hd
    exact logKernel_integrable (by exact_mod_cast hd.1)
      (by exact_mod_cast 𝓱 d) (by exact_mod_cast hd.2)


end TypeIbMean

end

section

/- Quantitative Chebyshev estimate after removing the primes dividing the fixed modulus. -/

open Filter Finset ArithmeticFunction
open scoped Topology

namespace TypeIbMean

noncomputable def coprimePsi (W : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ coprimeRange W ⌊x⌋₊, Λ n

private lemma coprimePsi_nonneg (W : ℕ) (x : ℝ) : 0 ≤ coprimePsi W x :=
  sum_nonneg fun _ _ => vonMangoldt_nonneg

private lemma coprimePsi_le_psi (W : ℕ) (x : ℝ) : coprimePsi W x ≤ Chebyshev.psi x := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro n hn
  have h := mem_Icc.mp (mem_filter.mp hn).1
  exact mem_Ioc.mpr ⟨h.1, h.2⟩

private lemma theta_le_coprimePsi_add {W : ℕ} (hW : 0 < W) {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.theta x ≤ coprimePsi W x + (W : ℝ) * 𝒜 x := by
  let P := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
  let good := P.filter (𝔆 · W)
  let bad := P.filter (fun p => ¬ p.Coprime W)
  have hgood : (∑ p ∈ good, 𝒜 p) ≤ coprimePsi W x := by
    calc
      _ = ∑ p ∈ good, Λ p := by
        apply sum_congr rfl
        intro p hp
        exact (vonMangoldt_apply_prime (mem_filter.mp (mem_filter.mp hp).1).2).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => vonMangoldt_nonneg)
        intro p hp
        have ⟨hp', hcop⟩ := mem_filter.mp hp
        have hinterval := mem_Ioc.mp (mem_filter.mp hp').1
        exact mem_filter.mpr ⟨mem_Icc.mpr hinterval, hcop⟩
  have hbad_card : bad.card ≤ W := by
    calc
      _ ≤ (Icc 1 W).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hp', hcop⟩ := mem_filter.mp hp
        have hprime := (mem_filter.mp hp').2
        have hdiv : p ∣ W := not_not.mp (fun hn => hcop (hprime.coprime_iff_not_dvd.mpr hn))
        exact mem_Icc.mpr ⟨hprime.pos, Nat.le_of_dvd hW hdiv⟩
      _ = _ := by simp
  have hbad : (∑ p ∈ bad, 𝒜 p) ≤ (W : ℝ) * 𝒜 x := by
    calc
      _ ≤ ∑ _p ∈ bad, 𝒜 x := by
        apply sum_le_sum
        intro p hp
        have hinterval := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hinterval.1
        have hpx : (p : ℝ) ≤ x := (by exact_mod_cast hinterval.2 : (p : ℝ) ≤ ⌊x⌋₊).trans
          (𝔥 (by linarith))
        exact 𝒱 hp0 hpx
      _ = (bad.card : ℝ) * 𝒜 x := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card) (𝒥 hx)
  rw [show Chebyshev.theta x = ∑ p ∈ P, 𝒜 p from rfl, ← sum_filter_add_sum_filter_not P
    (𝔆 · W) (fun p => 𝒜 p)]
  exact add_le_add hgood hbad

private lemma coprimePsi_error_from_theta {W : ℕ} (hW : 0 < W) {x : ℝ} (hx : 1 ≤ x) :
    |coprimePsi W x - x| ≤ |Chebyshev.theta x - x| +
      (2 * 𝒡 x + (W : ℝ)) * 𝒜 x := by
  have h1 := coprimePsi_le_psi W x
  have h2 := theta_le_coprimePsi_add hW hx
  have h3 := Chebyshev.psi_sub_theta_le hx
  have hxlog := 𝒥 hx
  have hp : 0 ≤ (W : ℝ) * 𝒜 x := by positivity
  have hs : 0 ≤ 2 * 𝒡 x * 𝒜 x := by positivity
  apply abs_le.mpr
  constructor
  · nlinarith [neg_abs_le (Chebyshev.theta x - x)]
  · nlinarith [le_abs_self (Chebyshev.theta x - x)]

theorem quantitative_coprimePsi (W : ℕ) (hW : 0 < W) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |coprimePsi W x - x| ≤ C * x / (1 + 𝒜 x) ^ 3 := by
  obtain ⟨B, hB, htheta⟩ := Erdos1100H1Proof.zR Erdos1100H1Proof.zm
  have hsmall : ∀ᶠ x : ℝ in atTop, (𝒜 x) ^ 4 ≤ 𝒡 x := by
    have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).def
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [eventually_ge_atTop (1 : ℝ), h] with x hx hh
    have hL : ‖𝒜 x ^ (4 : ℝ)‖ = 𝒜 x ^ (4 : ℕ) := by
      rw [𝒧, abs_of_nonneg (𝓆 (𝒥 hx) 4),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, 𝓂]
    have hR : ‖x ^ (1 / 2 : ℝ)‖ = 𝒡 x := by
      rw [← 𝔊, 𝒧, abs_of_nonneg (𝓏 x)]
    rwa [hL, hR, one_mul] at hh
  obtain ⟨T, hT⟩ := eventually_atTop.mp hsmall
  let X := max T (𝒝 1 + 2)
  let K := 𝒜 4 + 5
  have hK : 0 < K := by dsimp [K]; positivity
  have hX : 1 ≤ X := by
    dsimp [X]
    linarith [𝓹 (1 : ℝ), le_max_right T (𝒝 1 + 2)]
  let C := 8 * B + 8 * (W + 2 : ℝ) + K * (1 + 𝒜 X) ^ 3
  have hlogX : 0 ≤ 𝒜 X := 𝒥 hX
  have hposC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hposC, fun x hx => ?_⟩
  have hpos : 0 < x := by linarith
  have hl0 := 𝒥 hx
  have hl1 : 0 < 1 + 𝒜 x := by positivity
  by_cases hxX : X ≤ x
  · have hL : 1 ≤ 𝒜 x := by
      rw [𝓃 hpos]
      exact (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)).trans
        ((le_max_right T _).trans hxX)
    have hx2 : 2 ≤ x := by
      have := (le_max_right T (𝒝 1 + 2)).trans hxX
      linarith [𝓹 (1 : ℝ)]
    have hpow : (1 + 𝒜 x) ^ 3 ≤ 8 * (𝒜 x) ^ 3 := by
      calc
        _ ≤ (2 * 𝒜 x) ^ 3 := pow_le_pow_left₀ hl1.le (by linarith) _
        _ = _ := by ring
    have htheta' : |Chebyshev.theta x - x| * (1 + 𝒜 x) ^ 3 ≤ 8 * B * x := by
      calc
        _ ≤ (B * x / (𝒜 x) ^ 10) * (8 * (𝒜 x) ^ 10) := by
          apply mul_le_mul (htheta x hx2)
          · exact hpow.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide)) (by positivity))
          · positivity
          · positivity
        _ = _ := by field_simp
    have hsqrt : 1 ≤ 𝒡 x := by simpa using 𝒺 hx
    have hlog := hT x ((le_max_left T _).trans hxX)
    have hrem : ((2 * 𝒡 x + (W : ℝ)) * 𝒜 x) * (1 + 𝒜 x) ^ 3
        ≤ 8 * (W + 2 : ℝ) * x := by
      have hcoef : (2 * 𝒡 x + (W : ℝ)) ≤ (W + 2 : ℝ) * 𝒡 x := by
        nlinarith [mul_nonneg (𝓚 (α := ℝ) W) (sub_nonneg.mpr hsqrt)]
      calc
        _ ≤ (((W + 2 : ℝ) * 𝒡 x) * 𝒜 x) * (8 * (𝒜 x) ^ 3) := by
          gcongr
        _ = 8 * (W + 2 : ℝ) * 𝒡 x * (𝒜 x) ^ 4 := by ring
        _ ≤ 8 * (W + 2 : ℝ) * 𝒡 x * 𝒡 x := by gcongr
        _ = _ := by rw [mul_assoc, 𝓋 hpos.le]
    apply (le_div_iff₀ (pow_pos hl1 3)).mpr
    have h := mul_le_mul_of_nonneg_right (coprimePsi_error_from_theta hW hx) (pow_nonneg hl1.le 3)
    rw [add_mul] at h
    have hC0 : 0 ≤ K * (1 + 𝒜 X) ^ 3 :=
      mul_nonneg hK.le (pow_nonneg (by linarith [𝒥 hX]) _)
    dsimp [C]
    nlinarith only [h, htheta', hrem, mul_nonneg hC0 hpos.le]
  · have hxX' : x ≤ X := le_of_not_ge hxX
    have hL : (1 + 𝒜 x) ^ 3 ≤ (1 + 𝒜 X) ^ 3 :=
      pow_le_pow_left₀ hl1.le (by linarith [𝒱 hpos hxX']) _
    have hpsi := (coprimePsi_le_psi W x).trans (Chebyshev.psi_le_const_mul_self hpos.le)
    have hweak : |coprimePsi W x - x| ≤ K * x := by
      apply abs_le.mpr
      have h0 := coprimePsi_nonneg W x
      dsimp [K]
      constructor <;> nlinarith [mul_nonneg (𝒥 (by norm_num : (1 : ℝ) ≤ 4)) hpos.le]
    apply (le_div_iff₀ (pow_pos hl1 3)).mpr
    calc
      _ ≤ (K * x) * (1 + 𝒜 X) ^ 3 :=
        mul_le_mul hweak hL (by positivity) (by positivity)
      _ = (K * (1 + 𝒜 X) ^ 3) * x := by ring
      _ ≤ C * x := by
        apply mul_le_mul_of_nonneg_right _ hpos.le
        dsimp [C]
        linarith [show 0 ≤ 8 * B + 8 * (W + 2 : ℝ) by positivity]


end TypeIbMean

end

section

/- Finite Abel summation controls the change of the coprime harmonic remainder. -/

open Filter Finset MeasureTheory ArithmeticFunction
open scoped Topology Interval

namespace TypeIbMean

private noncomputable def coprimeMangoldt (W n : ℕ) : ℝ :=
  if n.Coprime W then Λ n else 0

private lemma sum_coprimeMangoldt (W : ℕ) (t : ℝ) :
    (∑ n ∈ Icc 0 ⌊t⌋₊, coprimeMangoldt W n) = coprimePsi W t := by
  rw [show Icc 0 ⌊t⌋₊ = insert 0 (Icc 1 ⌊t⌋₊) by ext n; simp; omega, sum_insert (by simp)]
  simp only [coprimeMangoldt, 𝔑, ite_self, zero_add, ← sum_filter, coprimePsi, coprimeRange]

private theorem abel_coprimeMangoldt (W : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    realMangoldtHarmonic W x = coprimePsi W x / x + ∫ t in Set.Ioc (1 : ℝ) x, coprimePsi W t / t ^ 2 := by
  let f : ℝ → ℝ := fun t => t⁻¹
  have hder (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) x) : HasDerivAt f (-(t ^ 2)⁻¹) t :=
    hasDerivAt_inv (zero_lt_one.trans_le ht.1).ne'
  have hcont : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc (1 : ℝ) x) := by
    intro t ht
    exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (zero_lt_one.trans_le ht.1).ne')).neg).continuousWithinAt
  have hInt : IntegrableOn (deriv f) (Set.Icc (1 : ℝ) x) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hder t ht).deriv.symm) measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul (f := f) (coprimeMangoldt W)
    (by norm_num : (0 : ℝ) ≤ 1) hx (fun t ht => (hder t ht).differentiableAt) hInt
  simp only [Nat.floor_one, sum_coprimeMangoldt] at h
  have hPsi1 : (∑ k ∈ Icc 0 1, coprimeMangoldt W k) = 0 := by
    rw [show Icc 0 1 = ({0, 1} : Finset ℕ) by decide]
    simp [coprimeMangoldt]
  have hsum : (∑ n ∈ Ioc 1 ⌊x⌋₊, f n * coprimeMangoldt W n) = realMangoldtHarmonic W x := by
    have hx' : 1 ≤ ⌊x⌋₊ := 𝔤 (show ((1 : ℕ) : ℝ) ≤ x by simpa using hx)
    unfold realMangoldtHarmonic mangoldtHarmonic coprimeRange
    rw [sum_filter, show Icc 1 ⌊x⌋₊ = insert 1 (Ioc 1 ⌊x⌋₊) by ext n; simp; omega,
      sum_insert (by simp)]
    simp only [vonMangoldt_apply_one, zero_div, ite_self, zero_add]
    apply sum_congr rfl
    intro n _
    simp only [f, coprimeMangoldt, mul_ite, mul_zero, div_eq_mul_inv, mul_comm]
  have hIntegral : (∫ t in Set.Ioc (1 : ℝ) x, deriv f t * coprimePsi W t) =
      -(∫ t in Set.Ioc (1 : ℝ) x, coprimePsi W t / t ^ 2) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change deriv f t * coprimePsi W t = -(coprimePsi W t / t ^ 2)
    rw [(hder t ⟨ht.1.le, ht.2⟩).deriv, div_eq_mul_inv, neg_mul, mul_comm (coprimePsi W t)]
  rw [hsum, hPsi1, mul_zero, sub_zero, hIntegral] at h
  simpa only [f, sub_neg_eq_add, div_eq_mul_inv, mul_comm x⁻¹] using h

private noncomputable def chebyshevError (W : ℕ) (t : ℝ) : ℝ := (coprimePsi W t - t) / t ^ 2

private noncomputable def tailKernel (t : ℝ) : ℝ := 1 / (t * (1 + 𝒜 t) ^ 3)

private theorem tailKernel_integrable {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable tailKernel volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [𝒦 hab]
  intro t ht
  have ht0 : 0 < t := zero_lt_one.trans_le (ha.trans ht.1)
  have hl : 0 < 1 + 𝒜 t := by linarith [𝒥 (ha.trans ht.1)]
  exact (continuousAt_const.div
    (continuousAt_id.mul ((continuousAt_const.add (𝔀 ht0.ne')).pow 3))
    (mul_ne_zero ht0.ne' (pow_ne_zero _ hl.ne'))).continuousWithinAt

private theorem tailKernel_integral_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ t in Set.Ioc a b, tailKernel t) ≤ 1 / (2 * (1 + 𝒜 a) ^ 2) := by
  let F : ℝ → ℝ := fun t => (-1 / 2 : ℝ) * ((1 + 𝒜 t)⁻¹) ^ 2
  have hd (t : ℝ) (ht : t ∈ 𝒻 a b) : HasDerivAt F (tailKernel t) t := by
    rw [𝒦 hab] at ht
    have ht1 := ha.trans ht.1
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have hl : 0 < 1 + 𝒜 t := by linarith [𝒥 ht1]
    have h := ((((hasDerivAt_const t (1 : ℝ)).add (𝔇 ht0.ne')).inv
      hl.ne').pow 2).const_mul (-1 / 2 : ℝ)
    change HasDerivAt F ((-1 / 2 : ℝ) *
      (2 * ((1 + 𝒜 t)⁻¹) ^ 1 * (-(0 + t⁻¹) / (1 + 𝒜 t) ^ 2))) t at h
    have hval : ((-1 / 2 : ℝ) *
      (2 * ((1 + 𝒜 t)⁻¹) ^ 1 * (-(0 + t⁻¹) / (1 + 𝒜 t) ^ 2))) =
        tailKernel t := by
      unfold tailKernel
      field_simp [hl.ne', ht0.ne']
      ring
    rwa [hval] at h
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (tailKernel_integrable ha hab)]
  have hFb : F b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have hFa : -F a = 1 / (2 * (1 + 𝒜 a) ^ 2) := by
    simp only [F, div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  linarith

noncomputable def mangoldtRemainder (W : ℕ) (x : ℝ) : ℝ :=
  realMangoldtHarmonic W x - 𝒜 x

theorem mangoldtRemainder_variation (W : ℕ) (hW : 0 < W) :
    ∃ D : ℝ, 0 < D ∧ ∀ y x : ℝ, 1 ≤ y → y ≤ x →
      |mangoldtRemainder W x - mangoldtRemainder W y| ≤ D / (1 + 𝒜 y) ^ 2 := by
  obtain ⟨C, hC, hpsi⟩ := quantitative_coprimePsi W hW
  have hmeas : Measurable (coprimePsi W) :=
    (measurable_of_countable (fun n : ℕ => ∑ d ∈ coprimeRange W n, Λ d)).comp measurable_id.nat_floor
  have hSq : Measurable (fun t : ℝ => t ^ 2) := by fun_prop
  have hEmeas : Measurable (chebyshevError W) := (hmeas.sub measurable_id).div hSq
  have hbound (t : ℝ) (ht : 1 ≤ t) : |chebyshevError W t| ≤ C * tailKernel t := by
    have ht0 : 0 < t := by linarith
    have hl : 0 < 1 + 𝒜 t := by linarith [𝒥 ht]
    rw [chebyshevError, abs_div, abs_of_pos (pow_pos ht0 2)]
    calc
      _ ≤ (C * t / (1 + 𝒜 t) ^ 3) / t ^ 2 :=
        div_le_div_of_nonneg_right (hpsi t ht) (by positivity)
      _ = _ := by unfold tailKernel; field_simp
  have hInt {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
      IntegrableOn (chebyshevError W) (Set.Ioc a b) := by
    refine ((tailKernel_integrable ha hab).1.const_mul C).mono' hEmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    simpa only [𝒧] using hbound t (ha.trans ht.1.le)
  have hAbel {b : ℝ} (hb : 1 ≤ b) :
      mangoldtRemainder W b = coprimePsi W b / b + ∫ t in Set.Ioc (1 : ℝ) b, chebyshevError W t := by
    have hb0 : 0 < b := zero_lt_one.trans_le hb
    have hInv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 b := by
      apply ContinuousOn.intervalIntegrable
      rw [𝒦 hb]
      intro t ht
      exact (continuousAt_id.inv₀ (zero_lt_one.trans_le ht.1).ne').continuousWithinAt
    have hLog : (∫ t : ℝ in Set.Ioc 1 b, t⁻¹) = 𝒜 b := by
      rw [← intervalIntegral.integral_of_le hb, integral_inv_of_pos zero_lt_one hb0, div_one]
    have hSum : (∫ t in Set.Ioc (1 : ℝ) b, coprimePsi W t / t ^ 2) =
        (∫ t in Set.Ioc (1 : ℝ) b, chebyshevError W t) + 𝒜 b := by
      calc
        _ = ∫ t in Set.Ioc (1 : ℝ) b, chebyshevError W t + t⁻¹ := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro t ht
          have ht0 : 0 < t := zero_lt_one.trans ht.1
          unfold chebyshevError
          field_simp [ht0.ne']
          ring
        _ = _ := by rw [integral_add (hInt le_rfl hb) hInv.1, hLog]
    rw [mangoldtRemainder, abel_coprimeMangoldt W hb, hSum]
    ring
  have hPoint {t : ℝ} (ht : 1 ≤ t) :
      |(coprimePsi W t - t) / t| ≤ C / (1 + 𝒜 t) ^ 2 := by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hl : 0 < 1 + 𝒜 t := by linarith [𝒥 ht]
    rw [abs_div, abs_of_pos ht0]
    calc
      _ ≤ (C * t / (1 + 𝒜 t) ^ 3) / t :=
        div_le_div_of_nonneg_right (hpsi t ht) ht0.le
      _ = C / (1 + 𝒜 t) ^ 3 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hC.le (pow_pos hl 2)
        (pow_le_pow_right₀ (by linarith [𝒥 ht]) (by decide))
  refine ⟨3 * C, by positivity, fun y x hy hyx => ?_⟩
  have hx := hy.trans hyx
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hly : 0 < 1 + 𝒜 y := by linarith [𝒥 hy]
  have hlyx : 𝒜 y ≤ 𝒜 x := 𝒱 hy0 hyx
  have hSplit := setIntegral_union
    (show Disjoint (Set.Ioc (1 : ℝ) y) (Set.Ioc y x) from
      𝓮.mpr (fun _ ht hs => (not_le_of_gt hs.1) ht.2))
    measurableSet_Ioc (hInt le_rfl hy) (hInt hy hyx)
  rw [Set.Ioc_union_Ioc_eq_Ioc hy hyx] at hSplit
  have hEq : mangoldtRemainder W x - mangoldtRemainder W y =
      ((coprimePsi W x - x) / x - (coprimePsi W y - y) / y) +
          ∫ t in Set.Ioc y x, chebyshevError W t := by
    rw [hAbel hx, hAbel hy, hSplit, sub_div, sub_div, div_self hx0.ne', div_self hy0.ne']
    ring
  have hPointX : |(coprimePsi W x - x) / x| ≤ C / (1 + 𝒜 y) ^ 2 :=
    (hPoint hx).trans (div_le_div_of_nonneg_left hC.le (pow_pos hly 2)
      (pow_le_pow_left₀ hly.le (by linarith) _))
  have hIntegral : |∫ t in Set.Ioc y x, chebyshevError W t| ≤ C / (1 + 𝒜 y) ^ 2 := by
    calc
      _ ≤ ∫ t in Set.Ioc y x, |chebyshevError W t| := by
        simpa only [𝒧] using norm_integral_le_integral_norm
          (μ := volume.restrict (Set.Ioc y x)) (chebyshevError W)
      _ ≤ ∫ t in Set.Ioc y x, C * tailKernel t :=
        setIntegral_mono_on (hInt hy hyx).abs ((tailKernel_integrable hy hyx).1.const_mul C)
          measurableSet_Ioc (fun t ht => hbound t (hy.trans ht.1.le))
      _ ≤ C * (1 / (2 * (1 + 𝒜 y) ^ 2)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (tailKernel_integral_le hy hyx) hC.le
      _ = C / (2 * (1 + 𝒜 y) ^ 2) := by rw [mul_one_div]
      _ ≤ _ := div_le_div_of_nonneg_left hC.le (pow_pos hly 2)
        (by nlinarith [sq_nonneg (1 + 𝒜 y)])
  rw [hEq]
  calc
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hPointX (hPoint hy))) hIntegral)
    _ = _ := by ring


end TypeIbMean

end

section

/- The exact Type Ib signed (O(N)) obligation from the finite harmonic remainder. -/

open Filter Finset
open scoped ArithmeticFunction.Moebius

namespace TypeIbMean

theorem harmonic_product_eq_remainder_sum (W : ℕ) {U : ℕ} (hU : 0 < U) :
    mangoldtHarmonic W U * moebiusHarmonic W U =
      ∑ d ∈ coprimeRange W U, ((μ d : ℝ) / d) *
        (mangoldtRemainder W U - mangoldtRemainder W ((U : ℝ) / d)) := by
  calc
    _ = mangoldtRemainder W U * moebiusHarmonic W U + 𝒜 U * moebiusHarmonic W U := by
      rw [← add_mul, mangoldtRemainder, sub_add_cancel, realMangoldtHarmonic, 𝓯]
    _ = (∑ d ∈ coprimeRange W U, mangoldtRemainder W U * ((μ d : ℝ) / d)) +
        ∑ d ∈ coprimeRange W U, ((μ d : ℝ) / d) *
          (𝒜 ((U : ℝ) / d) - realMangoldtHarmonic W ((U : ℝ) / d)) := by
      rw [log_moebiusHarmonic_eq W hU, moebiusHarmonic, mul_sum]
    _ = _ := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      unfold mangoldtRemainder
      ring

theorem harmonic_product_bound (W : ℕ) (hW : 0 < W) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ U : ℕ in atTop, |mangoldtHarmonic W U * moebiusHarmonic W U| ≤ B := by
  obtain ⟨D, hD, hVar⟩ := mangoldtRemainder_variation W hW
  refine ⟨D * 3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with U hU
  rw [harmonic_product_eq_remainder_sum W (𝒷.mp hU)]
  calc
    _ ≤ ∑ d ∈ coprimeRange W U, |((μ d : ℝ) / d) *
        (mangoldtRemainder W U - mangoldtRemainder W ((U : ℝ) / d))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ coprimeRange W U, D * logKernel U d := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd0, hdU⟩ := mem_Icc.mp (mem_filter.mp hd).1
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
      have hd0' : (0 : ℝ) < d := zero_lt_one.trans_le hd1
      have hU0 : (0 : ℝ) < U := by exact_mod_cast (𝒷.mp hU)
      have hratio : (1 : ℝ) ≤ (U : ℝ) / d := (one_le_div₀ hd0').mpr (by exact_mod_cast hdU)
      have hratioU : (U : ℝ) / d ≤ (U : ℝ) := div_le_self hU0.le hd1
      have hμ : |(μ d : ℝ)| ≤ 1 :=
        by exact_mod_cast 𝔕 (n := d)
      rw [abs_mul, abs_div, abs_of_pos hd0']
      calc
        _ ≤ (1 / (d : ℝ)) * (D / (1 + 𝒜 ((U : ℝ) / d)) ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right hμ hd0'.le) (hVar _ _ hratio hratioU)
            (abs_nonneg _) (by positivity)
        _ = D * logKernel U d := by
          rw [logKernel, 𝓁 hU0.ne' hd0'.ne']
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    _ ≤ D * 3 := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hD.le
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ => ?_).trans
        (sum_logKernel_le_three hU)
      unfold logKernel
      positivity

end TypeIbMean

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 :=
  TypeIbMean.h2_of_eventual_harmonic_product_bound TypeIbMean.harmonic_product_bound

end
