import OMAReductions.R_Erdos1140_erdos_1140_variants_at_most_one_exception_R1_H1_R1_H2_R1_H1_R1
import Mathlib
open Nat (add_mod add_mod_left add_mod_right add_sub_cancel add_sub_cancel_left cast_add cast_le cast_lt cast_mul cast_ne_zero cast_nonneg cast_ofNat cast_one cast_pos cast_pow cast_sub cast_sum cast_zero div_add_mod mod_add_div mod_eq_of_lt mod_lt mod_mod mul_mod mul_mod_left mul_mod_right sub_add_cancel)
open ZMod (intCast_eq_intCast_iff natCast_eq_natCast_iff natCast_eq_zero_iff natCast_mod natCast_self val_eq_zero val_lt val_natCast val_natCast_of_lt val_one val_zero)
open Real (exp_le_exp exp_lt_exp exp_nonneg exp_pos exp_zero log_div log_exp log_mul log_neg log_nonneg log_one log_pos log_pow log_rpow norm_eq_abs rpow_add rpow_add_one rpow_le_rpow rpow_le_rpow_of_exponent_ge rpow_mul rpow_natCast rpow_neg rpow_nonneg rpow_one rpow_pos_of_pos rpow_sub rpow_zero sq_sqrt sqrt_nonneg sqrt_pos)
open Complex (abs_re_le_norm add_re continuous_im continuous_ofReal continuous_re cpow_add cpow_def_of_ne_zero cpow_natCast cpow_neg cpow_one cpow_zero exp_ne_zero measurable_ofReal mul_re natCast_re neg_re norm_cpow_eq_rpow_re_of_pos norm_exp norm_real ofReal_add ofReal_div ofReal_im ofReal_intCast ofReal_inv ofReal_mul ofReal_natCast ofReal_ne_zero ofReal_neg ofReal_one ofReal_pow ofReal_re ofReal_sub ofReal_zero one_re sub_re zero_re)
open Finset (card_range disjoint_left filter_congr mul_sum range_zero sum_Ico_add sum_Ico_consecutive sum_Ico_succ_top sum_add_distrib sum_bij sum_boole sum_comm sum_congr sum_const sum_const_zero sum_empty sum_eq_sum_Ico_succ_bot sum_eq_zero sum_filter sum_ite sum_ite_eq sum_ite_eq' sum_mul sum_neg_distrib sum_range_add sum_range_id sum_range_id_mul_two sum_range_succ sum_range_succ' sum_sub_distrib sum_union)
open Bool (false_eq_true)
open Polynomial (aeval_X aeval_def cyclotomic eval₂_eq_eval_map map_cyclotomic)

open NumberField
private lemma d0 {n:ℕ} (hn:n.Prime) (hn2:n≠2) :
  ¬ IsSquare ((2*n:ℕ):ℚ):=by
 rintro ⟨q,hq⟩
 have h1:((2*n:ℕ):ℚ)*(q.den:ℚ)^2=(q.num:ℚ)^2:=by
  have hqn:q*(q.den:ℚ)=(q.num:ℚ):=Rat.mul_den_eq_num q
  calc
   ((2*n:ℕ):ℚ)*(q.den:ℚ)^2
    = (q*q)*(q.den:ℚ)^2:=by rw [hq]
   _=(q*(q.den:ℚ))^2:=by ring
   _=(q.num:ℚ)^2:=by rw [hqn]
 have h2:(2*(n:ℤ))*(q.den:ℤ)^2=q.num^2:=by exact_mod_cast h1
 have h2nat:2*n*q.den^2=q.num.natAbs^2:=by
  have:=congr_arg Int.natAbs h2
  simpa [Int.natAbs_mul,Int.natAbs_pow] using this
 have h2dvd:2 ∣ q.num.natAbs :=
  Nat.Prime.dvd_of_dvd_pow Nat.prime_two (n:=2) ⟨n*q.den^2,by linarith⟩
 obtain ⟨k,hk⟩:=h2dvd
 have h4:n*q.den^2=2*k^2:=by nlinarith
 have h2den:2 ∣ q.den:=by
  have h2nd:2 ∣ n*q.den^2:=⟨k^2,by linarith⟩
  have hnd:¬ (2 ∣ n):=by
   intro h;rcases (Nat.dvd_prime hn).mp h with h1 | h2
   · omega
   · exact hn2 h2.symm
  exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two ((Nat.Prime.dvd_mul Nat.prime_two).mp h2nd |>.resolve_left hnd)
 have hcop:Nat.Coprime q.num.natAbs q.den:=q.reduced
 have:2 ∣ Nat.gcd q.num.natAbs q.den:=Nat.dvd_gcd ⟨k,hk⟩ h2den
 rw [hcop.gcd_eq_one] at this;omega
lemma exists_ringOfIntegers_equiv_H2 {n t:ℕ} (hn:n.Prime) (ht:Odd t)
  (hshape:2*n=t^2+1)
  (K:Type) [Field K] [NumberField K] (s:K)
  (hs:s^2=((t^2+1:ℕ):K))
  (hadj:Algebra.adjoin ℚ ({s} : Set K)=⊤) :
  Nonempty (QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0 ≃ₐ[ℤ] 𝓞 K):=by
 have hn2:n≠2:=by
  obtain ⟨m,rfl⟩:=ht
  have:2*n=4*m^2+4*m+2:=by linarith
  omega
 set d:ℤ:=(t:ℤ)^2+1
 have hd2n:d=2*(n:ℤ):=by
  have:((2*n:ℕ):ℤ)=((t^2+1:ℕ):ℤ):=congr_arg Nat.cast hshape
  push_cast at this;linarith
 have hd_nsq:¬ IsSquare (d:ℚ):=by
  rw [show (d:ℚ)=((2*n:ℕ):ℚ) by exact_mod_cast hd2n]
  exact d0 hn hn2
 have hsK:s^2=algebraMap ℚ K (d:ℚ):=by rw [hs];push_cast [d];simp
 let f:QuadraticAlgebra ℚ (d:ℚ) 0 →ₐ[ℚ] K :=
  QuadraticAlgebra.lift ⟨s,by rw [← sq,hsK,Algebra.smul_def,mul_one,zero_smul,add_zero]⟩
 have hf_inj:Function.Injective f:=by
  intro x y hxy
  have h0:f (x-y)=0:=by rw [map_sub,hxy,sub_self]
  suffices h:x-y=0 from sub_eq_zero.mp h
  set z:=x-y
  have hz:algebraMap ℚ K z.re+algebraMap ℚ K z.im*s=0:=by
   have:f z=algebraMap ℚ K z.re+algebraMap ℚ K z.im*s:=by simp [f,Algebra.smul_def]
   rw [h0] at this;exact this.symm
  by_cases him:z.im=0
  ·
   have hre0:z.re=0:=by simpa [him] using hz
   ext <;> assumption
  ·
   exfalso
   have hsrat:s=algebraMap ℚ K (-z.re/z.im):=by
    have h1:algebraMap ℚ K z.im≠0:=by
     intro h;exact him ((algebraMap ℚ K).injective (by simpa using h))
    rw [map_div₀,map_neg]
    field_simp [h1]
    linear_combination hz
   have hsq:(d:ℚ)=(-z.re/z.im)^2:=by
    apply (algebraMap ℚ K).injective
    rw [map_pow,← hsrat,hsK]
   exact hd_nsq ⟨-z.re/z.im,by simpa [sq] using hsq⟩
 have hf_surj:Function.Surjective f:=by
  have htop:f.range=⊤:=by
   rw [eq_top_iff,← hadj,Algebra.adjoin_le_iff]
   intro x hx
   rw [Set.mem_singleton_iff] at hx;subst hx
   exact ⟨⟨0,1⟩,by simp [f]⟩
  intro y
  have hy:y∈f.range:=by rw [htop];trivial
  exact hy
 let eQ:QuadraticAlgebra ℚ (d:ℚ) 0 ≃ₐ[ℚ] K:=AlgEquiv.ofBijective f ⟨hf_inj,hf_surj⟩
 let incl:QuadraticAlgebra ℤ d 0 →ₐ[ℤ] QuadraticAlgebra ℚ (d:ℚ) 0 :=
  QuadraticAlgebra.lift ⟨⟨0,1⟩,by ext <;> simp⟩
 have hincl_apply:∀ z:QuadraticAlgebra ℤ d 0,incl z=⟨(z.re:ℚ),(z.im:ℚ)⟩:=by
  intro z;ext <;> simp [incl]
 have hint_z:∀ z:QuadraticAlgebra ℤ d 0,IsIntegral ℤ (eQ (incl z)):=fun z =>
  (IsIntegral.of_finite ℤ z).map ((eQ.toAlgHom.restrictScalars ℤ).comp incl)
 let g:QuadraticAlgebra ℤ d 0 →ₐ[ℤ] 𝓞 K :=
  AlgHom.codRestrict ((eQ.toAlgHom.restrictScalars ℤ).comp incl) (integralClosure ℤ K) hint_z
 have hg_inj:Function.Injective g:=by
  intro x y hxy
  have h1:incl x=incl y:=eQ.injective (congr_arg Subtype.val hxy)
  rw [hincl_apply,hincl_apply] at h1
  ext
  · exact_mod_cast (by simpa using congr_arg QuadraticAlgebra.re h1:(x.re:ℚ)=(y.re:ℚ))
  · exact_mod_cast (by simpa using congr_arg QuadraticAlgebra.im h1:(x.im:ℚ)=(y.im:ℚ))
 have hg_surj:Function.Surjective g:=by
  intro ⟨y,hy⟩
  set x:QuadraticAlgebra ℚ (d:ℚ) 0:=eQ.symm y
  have hx_int:IsIntegral ℤ x:=by
   have:x=(eQ.symm.toAlgHom.restrictScalars ℤ) y:=rfl
   rw [this];exact hy.map _
  let conj:QuadraticAlgebra ℚ (d:ℚ) 0 →ₐ[ℤ] QuadraticAlgebra ℚ (d:ℚ) 0 :=
   (QuadraticAlgebra.lift (R:=ℚ) (a:=(d:ℚ)) (b:=0)
    ⟨⟨0,-1⟩,by ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]⟩).restrictScalars ℤ
  have hconj:conj x=⟨x.re,-x.im⟩:=by
   ext <;> simp [conj,Algebra.smul_def]
  have hx'_int:IsIntegral ℤ (conj x):=hx_int.map conj
  have htr_int:IsIntegral ℤ (algebraMap ℚ (QuadraticAlgebra ℚ (d:ℚ) 0) (2*x.re)):=by
   have hsum:algebraMap ℚ (QuadraticAlgebra ℚ (d:ℚ) 0) (2*x.re)=x+conj x:=by rw [hconj];ext <;> simp [Algebra.algebraMap_eq_smul_one,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;> ring
   rw [hsum];exact hx_int.add hx'_int
  have hnm_int:IsIntegral ℤ (algebraMap ℚ (QuadraticAlgebra ℚ (d:ℚ) 0) (x.re^2-(d:ℚ)*x.im^2)):=by
   have hmul:algebraMap ℚ (QuadraticAlgebra ℚ (d:ℚ) 0) (x.re^2-(d:ℚ)*x.im^2)=x*conj x:=by rw [hconj];ext <;> simp [Algebra.algebraMap_eq_smul_one,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;> ring
   rw [hmul];exact hx_int.mul hx'_int
  have hinjQ:Function.Injective (algebraMap ℚ (QuadraticAlgebra ℚ (d:ℚ) 0)):=by
   intro a b hab
   simpa [Algebra.algebraMap_eq_smul_one,QuadraticAlgebra.re_one] using congr_arg QuadraticAlgebra.re hab
  have htrQ:IsIntegral ℤ (2*x.re):=(isIntegral_algebraMap_iff hinjQ).mp htr_int
  have hnmQ:IsIntegral ℤ (x.re^2-(d:ℚ)*x.im^2):=(isIntegral_algebraMap_iff hinjQ).mp hnm_int
  obtain ⟨u,hu⟩:=IsIntegrallyClosed.isIntegral_iff.mp htrQ
  obtain ⟨v,hv⟩:=IsIntegrallyClosed.isIntegral_iff.mp hnmQ
  have h2b_sq:((2*n:ℕ):ℚ)*(2*x.im)^2=((u^2-4*v:ℤ):ℚ):=by
   have hu':(u:ℚ)=2*x.re:=by simpa using hu
   have hv':(v:ℚ)=x.re^2-(d:ℚ)*x.im^2:=by simpa using hv
   have hdq:((2*n:ℕ):ℚ)=(d:ℚ):=by exact_mod_cast hd2n.symm
   rw [hdq];push_cast;rw [hu',hv'];ring
  set q:ℚ:=2*x.im
  have hq_int:q.den=1:=by
   have h1:((2*n:ℕ):ℚ)*(q.num:ℚ)^2=((u^2-4*v:ℤ):ℚ)*(q.den:ℚ)^2:=by
    have hqn:q*(q.den:ℚ)=(q.num:ℚ):=Rat.mul_den_eq_num q
    calc
     ((2*n:ℕ):ℚ)*(q.num:ℚ)^2
      = ((2*n:ℕ):ℚ)*(q*(q.den:ℚ))^2:=by rw [hqn]
     _=(((2*n:ℕ):ℚ)*q^2)*(q.den:ℚ)^2:=by ring
     _=((u^2-4*v:ℤ):ℚ)*(q.den:ℚ)^2:=by rw [h2b_sq]
   have h2:(2*(n:ℤ))*q.num^2=(u^2-4*v)*(q.den:ℤ)^2:=by exact_mod_cast h1
   have h2nat:2*n*q.num.natAbs^2=(u^2-4*v).natAbs*q.den^2:=by
    have:=congr_arg Int.natAbs h2
    simpa [Int.natAbs_mul,Int.natAbs_pow] using this
   have hdvd:q.den^2 ∣ 2*n*q.num.natAbs^2:=⟨(u^2-4*v).natAbs,by linarith⟩
   have hcop:Nat.Coprime (q.den^2) (q.num.natAbs^2):=(q.reduced.symm).pow 2 2
   have hdvd2n:q.den^2 ∣ 2*n:=hcop.dvd_of_dvd_mul_right hdvd
   by_contra hne1
   obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd hne1
   have hp2:p^2 ∣ 2*n:=(pow_dvd_pow_of_dvd hpd 2).trans hdvd2n
   have hpd2n:p ∣ 2*n:=(dvd_pow_self p (by decide:2≠0)).trans hp2
   rcases (hp.dvd_mul).mp hpd2n with hp_2 | hp_n
   ·
    have hp2eq:p=2:=(Nat.dvd_prime Nat.prime_two).mp hp_2 |>.resolve_left hp.ne_one
    subst hp2eq
    obtain ⟨k,hk⟩:=hp2
    have h2n_div:2 ∣ n:=⟨k,by linarith⟩
    rcases (Nat.dvd_prime hn).mp h2n_div with h1 | h2
    · omega
    · exact hn2 h2.symm
   ·
    have hpneq:p=n:=(Nat.dvd_prime hn).mp hp_n |>.resolve_left hp.ne_one
    rw [hpneq] at hp2
    obtain ⟨k,hk⟩:=hp2
    have hn2_div:n ∣ 2:=⟨k,by nlinarith [hn.pos]⟩
    have:=Nat.le_of_dvd (by decide) hn2_div
    have:=hn.two_le;omega
  set w:ℤ:=q.num
  have hw:(w:ℚ)=2*x.im:=by
   have hqn:=Rat.mul_den_eq_num q
   rw [hq_int] at hqn;simpa [w,q] using hqn.symm
  have hmod4:u^2-2*(n:ℤ)*w^2=4*v:=by
   have hq':((u^2-2*(n:ℤ)*w^2:ℤ):ℚ)=((4*v:ℤ):ℚ):=by
    push_cast at h2b_sq ⊢;rw [hw];linarith [h2b_sq]
   exact_mod_cast hq'
  have h2_ndvd_n:¬ (2 ∣ n):=by
   intro h;rcases (Nat.dvd_prime hn).mp h with h1 | h2
   · omega
   · exact hn2 h2.symm
  have hu_even:(2:ℤ) ∣ u:=by
   have h1:(2:ℤ) ∣ u^2:=⟨(n:ℤ)*w^2+2*v,by linarith⟩
   have h2:2 ∣ u.natAbs^2:=by
    have:=Int.natAbs_dvd_natAbs.mpr h1
    simpa [Int.natAbs_pow] using this
   exact Int.natCast_dvd.mpr (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2)
  obtain ⟨a,rfl⟩:=hu_even
  have hw_even:(2:ℤ) ∣ w:=by
   have h1:(2:ℤ) ∣ (n:ℤ)*w^2:=⟨a^2-v,by linarith⟩
   have h2:2 ∣ n*w.natAbs^2:=by
    have:=Int.natAbs_dvd_natAbs.mpr h1
    simpa [Int.natAbs_mul,Int.natAbs_pow] using this
   have h3:2 ∣ w.natAbs^2:=(Nat.Prime.dvd_mul Nat.prime_two).mp h2 |>.resolve_left h2_ndvd_n
   exact Int.natCast_dvd.mpr (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h3)
  obtain ⟨b,hb⟩:=hw_even
  refine ⟨⟨a,b⟩,Subtype.ext ?_⟩
  have hx_eq:incl ⟨a,b⟩=x:=by
   rw [hincl_apply];ext
   ·
    have hu':(2*a:ℚ)=2*x.re:=by simpa using hu
    linarith
   ·
    have hw':(2*b:ℚ)=2*x.im:=by rw [hb] at hw;simpa using hw
    linarith
  show eQ (incl ⟨a,b⟩)=y
  rw [hx_eq,AlgEquiv.apply_symm_apply]
 exact ⟨AlgEquiv.ofBijective g ⟨hg_inj,hg_surj⟩⟩

open scoped BigOperators Topology
open Complex MeasureTheory Set Filter
noncomputable section
namespace ShintaniCone
def B1 (x:ℝ):ℝ:=x-1/2
def B2 (x:ℝ):ℝ:=x^2-x+1/6
def phi (x w:ℝ):ℝ :=
 if w=0 then 1 else w*Real.exp (-x*w)/(1-Real.exp (-w))
def d65 (x w:ℝ):ℝ :=
 phi x w-(1-B1 x*w+B2 x/2*w^2)
private def d66 (x w:ℝ):ℝ :=
 w*Real.exp (-x*w)-(1-Real.exp (-w))*(1-B1 x*w+B2 x/2*w^2)
private lemma d30 {w:ℝ} (hw:0 ≤ w):w/(1+w) ≤ 1-Real.exp (-w):=by
 have h1:1+w ≤ Real.exp w:=by linarith [Real.add_one_le_exp w]
 have hpos:0 < 1+w:=by linarith
 have hinv:Real.exp (-w) ≤ (1+w)⁻¹:=by rw [Real.exp_neg];exact inv_anti₀ hpos h1
 have heq:1-(1+w)⁻¹=w/(1+w):=by field_simp;ring
 linarith
private lemma d28 {w:ℝ} (hw:0 < w):0 < 1-Real.exp (-w):=by
 have h:=d30 hw.le
 have hpos:0 < w/(1+w):=div_pos hw (by linarith)
 linarith
private lemma d11 {g g':ℝ->ℝ}
  (hg0:g 0=0) (hd:∀ s:ℝ,HasDerivAt g (g' s) s) (hpos:∀ s ≥ 0,0 ≤ g' s) :
  ∀ a ≥ 0,0 ≤ g a:=by
 intro a ha
 have hmono:MonotoneOn g (Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0)
   (fun s _=>(hd s).continuousAt.continuousWithinAt)
   (fun s _=>(hd s).differentiableAt.differentiableWithinAt)
   (fun s hs=>by rw [(hd s).deriv];exact hpos s (le_of_lt (by simpa using hs)))
 have h0:(0:ℝ)∈Ici (0:ℝ):=Set.mem_Ici.mpr le_rfl
 have:=hmono h0 ha ha
 linarith
private lemma d41 {a:ℝ} : 1-a ≤ Real.exp (-a):=by linarith [Real.add_one_le_exp (-a)]
private lemma d31 (s:ℝ) :
  HasDerivAt (fun t:ℝ=>Real.exp (-t)) (-Real.exp (-s)) s:=by
 simpa using (hasDerivAt_neg s).exp
private lemma d51 {a:ℝ} (ha:0 ≤ a):Real.exp (-a) ≤ 1-a+a^2/2:=by
 have h:=d11 (g:=fun s=>(1-s+s^2/2)-Real.exp (-s))
  (g':=fun s=>Real.exp (-s)-(1-s)) (by simp)
  (fun s=>by
   have h1:HasDerivAt (fun t:ℝ=>1-t) (-1) s:=by simpa using (hasDerivAt_const s (1:ℝ)).fun_sub (hasDerivAt_id s)
   have h2:HasDerivAt (fun t:ℝ=>t^2/2) s s :=
    ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
   exact ((h1.fun_add h2).fun_sub (d31 s)).congr_deriv (by ring))
  (fun s _=>by linarith [d41 (a:=s)]) a ha
 linarith
private lemma d52 {a:ℝ} (ha:0 ≤ a) :
  1-a+a^2/2-a^3/6 ≤ Real.exp (-a):=by
 have h:=d11
  (g:=fun s=>Real.exp (-s)-(1-s+s^2/2-s^3/6))
  (g':=fun s=>(1-s+s^2/2)-Real.exp (-s)) (by simp)
  (fun s=>by
   have h1:HasDerivAt (fun t:ℝ=>1-t) (-1) s:=by simpa using (hasDerivAt_const s (1:ℝ)).fun_sub (hasDerivAt_id s)
   have h2:HasDerivAt (fun t:ℝ=>t^2/2) s s :=
    ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
   have h3:HasDerivAt (fun t:ℝ=>t^3/6) (s^2/2) s :=
    ((hasDerivAt_pow 3 s).div_const 6).congr_deriv (by ring)
   exact ((d31 s).fun_sub ((h1.fun_add h2).fun_sub h3)).congr_deriv (by ring))
  (fun s hs=>by linarith [d51 hs]) a ha
 linarith
private lemma d53 {a:ℝ} (ha:0 ≤ a) :
  Real.exp (-a) ≤ 1-a+a^2/2-a^3/6+a^4/24:=by
 have h:=d11
  (g:=fun s=>(1-s+s^2/2-s^3/6+s^4/24)-Real.exp (-s))
  (g':=fun s=>Real.exp (-s)-(1-s+s^2/2-s^3/6)) (by simp)
  (fun s=>by
   have h1:HasDerivAt (fun t:ℝ=>1-t) (-1) s:=by simpa using (hasDerivAt_const s (1:ℝ)).fun_sub (hasDerivAt_id s)
   have h2:HasDerivAt (fun t:ℝ=>t^2/2) s s :=
    ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
   have h3:HasDerivAt (fun t:ℝ=>t^3/6) (s^2/2) s :=
    ((hasDerivAt_pow 3 s).div_const 6).congr_deriv (by ring)
   have h4:HasDerivAt (fun t:ℝ=>t^4/24) (s^3/6) s :=
    ((hasDerivAt_pow 4 s).div_const 24).congr_deriv (by ring)
   exact ((((h1.fun_add h2).fun_sub h3).fun_add h4).fun_sub (d31 s)).congr_deriv (by ring))
  (fun s hs=>by linarith [d52 hs]) a ha
 linarith
private lemma d22 {a:ℝ} (ha:0 ≤ a) :
  |Real.exp (-a)-(1-a+a^2/2-a^3/6)| ≤ a^4/24:=by
 rw [abs_le];constructor <;> linarith [d52 ha,d53 ha]
private lemma d23 {a:ℝ} (ha:0 ≤ a) :
  |Real.exp (-a)-(1-a+a^2/2)| ≤ a^3/6:=by
 rw [abs_le];constructor <;> linarith [d51 ha,d52 ha]
private lemma d58 {x:ℝ} (hx0:0 ≤ x) (hx1:x ≤ 1) : |B1 x| ≤ 1/2:=by rw [B1,abs_le];constructor <;> linarith
private lemma d59 {x:ℝ} (hx0:0 ≤ x) (hx1:x ≤ 1) : |B2 x| ≤ 1/6:=by rw [B2,abs_le];constructor <;> nlinarith
private lemma d54 {x w M:ℝ} (hx0:0 ≤ x) (hx1:x ≤ 1) (hw0:0 < w) (hwM:w ≤ M) :
  |d66 x w| ≤ (1+M+M^2)*w^4:=by
 set r1:=Real.exp (-x*w)-(1-x*w+(x*w)^2/2)
 set r2:=Real.exp (-w)-(1-w+w^2/2-w^3/6)
 have hr1 : |r1| ≤ (x*w)^3/6:=by simpa [r1,neg_mul] using d23 (mul_nonneg hx0 hw0.le)
 have hr2 : |r2| ≤ w^4/24:=d22 hw0.le
 have hex1:Real.exp (-x*w)=1-x*w+(x*w)^2/2+r1:=by dsimp [r1];ring
 have hex2:Real.exp (-w)=1-w+w^2/2-w^3/6+r2:=by dsimp [r2];ring
 have hnum_eq:d66 x w =
   w*r1+r2*(1-B1 x*w+B2 x/2*w^2) +
   w^4*(B1 x/6+B2 x/4)-w^5*(B2 x/12):=by
  simp only [d66,B1,B2];rw [hex1,hex2];ring
 have hB1:=d58 hx0 hx1
 have hB2:=d59 hx0 hx1
 have hM0:0 ≤ M:=le_trans hw0.le hwM
 have hxw:(x*w)^3 ≤ w^3 :=
  pow_le_pow_left₀ (mul_nonneg hx0 hw0.le) (by nlinarith) 3
 have hQ : |1-B1 x*w+B2 x/2*w^2| ≤ 1+M/2+M^2/12:=by
  have h1:=abs_add_le (1-B1 x*w) (B2 x/2*w^2)
  have h2 : |1-B1 x*w| ≤ 1+|B1 x| * w:=by
   have:=abs_sub (1:ℝ) (B1 x*w)
   rw [abs_one,abs_mul,abs_of_pos hw0] at this;exact this
  have h3 : |B2 x/2*w^2|=|B2 x|/2*w^2:=by rw [abs_mul,abs_div,abs_of_pos (by positivity:(0:ℝ) < 2),abs_of_nonneg (sq_nonneg w)]
  have h4 : |B1 x| * w ≤ (1/2)*M:=by gcongr
  have h5 : |B2 x|/2*w^2 ≤ (1/6)/2*M^2:=by gcongr
  linarith
 have ht1 : |w*r1| ≤ w^4/6:=by
  rw [abs_mul,abs_of_pos hw0]
  calc
   w*|r1| ≤ w*((x*w)^3/6):=by gcongr
   _ ≤ w*(w^3/6):=by gcongr
   _=w^4/6:=by ring
 have ht2 : |r2*(1-B1 x*w+B2 x/2*w^2)| ≤
   (1+M/2+M^2/12)/24*w^4:=by
  rw [abs_mul]
  calc
   |r2| * |1-B1 x*w+B2 x/2*w^2|
    ≤ (w^4/24)*(1+M/2+M^2/12):=by gcongr
   _=(1+M/2+M^2/12)/24*w^4:=by ring
 have ht3 : |w^4*(B1 x/6+B2 x/4)| ≤ (1/8)*w^4:=by
  rw [abs_mul,abs_of_nonneg (by positivity:(0:ℝ) ≤ w^4)]
  have hbc : |B1 x/6+B2 x/4| ≤ 1/8:=by
   have:=abs_add_le (B1 x/6) (B2 x/4)
   rw [abs_div,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 6),
     abs_of_pos (by norm_num:(0:ℝ) < 4)] at this
   linarith
  calc
   w^4*|B1 x/6+B2 x/4| ≤ w^4*(1/8):=by gcongr
   _=(1/8)*w^4:=by ring
 have ht4 : |w^5*(B2 x/12)| ≤ (M/72)*w^4:=by
  rw [abs_mul,abs_of_nonneg (by positivity:(0:ℝ) ≤ w^5),abs_div,
    abs_of_pos (by norm_num:(0:ℝ) < 12)]
  calc
   w^5*(|B2 x|/12)=w*(|B2 x|/12)*w^4:=by ring
   _ ≤ M*((1/6)/12)*w^4:=by gcongr
   _=(M/72)*w^4:=by ring
 rw [hnum_eq]
 have htri : |w*r1+r2*(1-B1 x*w+B2 x/2*w^2) +
   w^4*(B1 x/6+B2 x/4)-w^5*(B2 x/12)| ≤
   |w*r1|+|r2*(1-B1 x*w+B2 x/2*w^2)| +
   |w^4*(B1 x/6+B2 x/4)|+|w^5*(B2 x/12)|:=by
  have h1:=abs_sub (w*r1+r2*(1-B1 x*w+B2 x/2*w^2) +
   w^4*(B1 x/6+B2 x/4)) (w^5*(B2 x/12))
  have h2:=abs_add_le (w*r1+r2*(1-B1 x*w+B2 x/2*w^2))
   (w^4*(B1 x/6+B2 x/4))
  have h3:=abs_add_le (w*r1) (r2*(1-B1 x*w+B2 x/2*w^2))
  linarith
 have hw4:0 ≤ w^4:=by positivity
 have hcoef:(1:ℝ)/6+(1+M/2+M^2/12)/24+1/8+M/72 ≤ 1+M+M^2:=by nlinarith
 calc
  |w*r1+r2*(1-B1 x*w+B2 x/2*w^2) +
    w^4*(B1 x/6+B2 x/4)-w^5*(B2 x/12)|
   ≤ (1/6+(1+M/2+M^2/12)/24+1/8+M/72)*w^4:=by linarith
  _ ≤ (1+M+M^2)*w^4:=by gcongr
lemma d55 {x w M:ℝ} (hx0:0 ≤ x) (hx1:x ≤ 1) (hw0:0 < w) (hwM:w ≤ M) :
  |d65 x w| ≤ (1+M)*(1+M+M^2)*w^3:=by
 have h1:=d28 hw0
 have hden:=d30 hw0.le
 have hphiRem:d65 x w=d66 x w/(1-Real.exp (-w)):=by
  simp only [d65,phi,hw0.ne',↓reduceIte,d66]
  field_simp [h1.ne']
 rw [hphiRem,abs_div,abs_of_pos h1]
 have hnum:=d54 hx0 hx1 hw0 hwM
 have hwpos:0 < w/(1+w):=div_pos hw0 (by linarith)
 have hM0:0 ≤ M:=le_trans hw0.le hwM
 calc
  |d66 x w|/(1-Real.exp (-w))
   ≤ ((1+M+M^2)*w^4)/(w/(1+w)) :=
    div_le_div₀ (by positivity) hnum hwpos hden
  _=(1+w)*(1+M+M^2)*w^3:=by field_simp [hw0.ne']
  _ ≤ (1+M)*(1+M+M^2)*w^3:=by gcongr
private def d66' (x w:ℝ):ℝ :=
 (1-x*w)*Real.exp (-x*w)
  - Real.exp (-w)*(1-B1 x*w+B2 x/2*w^2)
  - (1-Real.exp (-w))*(-B1 x+B2 x*w)
private lemma d35 (x w:ℝ):HasDerivAt (d66 x) (d66' x w) w:=by
 have h1:HasDerivAt (fun t:ℝ=>t*Real.exp (-x*t))
   ((1-x*w)*Real.exp (-x*w)) w:=by
  have hm:HasDerivAt (fun t:ℝ=>-x*t) (-x) w :=
   ((hasDerivAt_id w).const_mul (-x)).congr_deriv (by ring)
  have he:HasDerivAt (fun t:ℝ=>Real.exp (-x*t)) (-x*Real.exp (-x*w)) w :=
   hm.exp.congr_deriv (by ring)
  exact ((hasDerivAt_id w).fun_mul he).congr_deriv (by simp [id];ring)
 have h2:HasDerivAt (fun t:ℝ=>1-Real.exp (-t)) (Real.exp (-w)) w :=
  ((hasDerivAt_const w (1:ℝ)).fun_sub (d31 w)).congr_deriv (by ring)
 have h3:HasDerivAt (fun t:ℝ=>1-B1 x*t+B2 x/2*t^2)
   (-B1 x+B2 x*w) w:=by
  have ha:HasDerivAt (fun t:ℝ=>1-B1 x*t) (-B1 x) w:=by
   have hm:HasDerivAt (fun t:ℝ=>B1 x*t) (B1 x) w :=
    ((hasDerivAt_id w).const_mul (B1 x)).congr_deriv (by ring)
   exact ((hasDerivAt_const w (1:ℝ)).fun_sub hm).congr_deriv (by ring)
  have hb:HasDerivAt (fun t:ℝ=>B2 x/2*t^2) (B2 x*w) w :=
   ((hasDerivAt_pow 2 w).const_mul (B2 x/2)).congr_deriv (by ring)
  exact ha.fun_add hb
 exact (h1.fun_sub (h2.fun_mul h3)).congr_deriv (by simp only [d66'];ring)
private lemma d46 {x w M:ℝ} (hx0:0 ≤ x) (hx1:x ≤ 1) (hw0:0 < w) (hwM:w ≤ M) :
  |d66' x w| ≤ 4*(1+M)^3*w^3:=by
 set r1:=Real.exp (-x*w)-(1-x*w+(x*w)^2/2)
 set r2:=Real.exp (-w)-(1-w+w^2/2-w^3/6)
 have hr1 : |r1| ≤ (x*w)^3/6:=by simpa [r1,neg_mul] using d23 (mul_nonneg hx0 hw0.le)
 have hr2 : |r2| ≤ w^4/24:=d22 hw0.le
 have hex1:Real.exp (-x*w)=1-x*w+(x*w)^2/2+r1:=by dsimp [r1];ring
 have hex2:Real.exp (-w)=1-w+w^2/2-w^3/6+r2:=by dsimp [r2];ring
 have hM0:0 ≤ M:=le_trans hw0.le hwM
 have hxw:(x*w)^3 ≤ w^3 :=
  pow_le_pow_left₀ (mul_nonneg hx0 hw0.le) (by nlinarith) 3
 have heq:d66' x w =
   (1-x*w)*r1
   - r2*((1/2+x)+(1/3-x^2)*w+(1/12-x/2+x^2/2)*w^2)
   + w^3*(-x^3/2+x^2-x/3)
   + w^4*(1/72+x/4-5*x^2/12)
   + w^5*((1/6-x+x^2)/12):=by
  simp only [d66',B1,B2];rw [hex1,hex2];ring
 have hx2:0 ≤ x^2 ∧ x^2 ≤ 1:=⟨sq_nonneg x,by nlinarith⟩
 have hx3:0 ≤ x^3 ∧ x^3 ≤ 1:=⟨by positivity,by nlinarith [hx2.2]⟩
 have ha1 : |(1-x*w)*r1| ≤ ((1+M)/6)*w^3:=by
  rw [abs_mul]
  have h1x : |1-x*w| ≤ 1+M:=by
   have:=abs_sub (1:ℝ) (x*w)
   rw [abs_one,abs_of_nonneg (mul_nonneg hx0 hw0.le)] at this;nlinarith
  calc
   |1-x*w| * |r1| ≤ (1+M)*((x*w)^3/6):=by gcongr
   _ ≤ (1+M)*(w^3/6):=by gcongr
   _=((1+M)/6)*w^3:=by ring
 have ha2 : |r2*((1/2+x)+(1/3-x^2)*w +
   (1/12-x/2+x^2/2)*w^2)| ≤ (M*(2+M+M^2)/24)*w^3:=by
  rw [abs_mul]
  have hq0 : |1/2+x| ≤ 2:=by rw [abs_le];constructor <;> linarith
  have hq1 : |1/3-x^2| ≤ 1:=by rw [abs_le];constructor <;> linarith
  have hq2 : |1/12-x/2+x^2/2| ≤ 1:=by rw [abs_le];constructor <;> linarith
  have hq : |(1/2+x)+(1/3-x^2)*w +
    (1/12-x/2+x^2/2)*w^2| ≤ 2+M+M^2:=by
   have h1:=abs_add_le ((1/2+x)+(1/3-x^2)*w)
    ((1/12-x/2+x^2/2)*w^2)
   have h2:=abs_add_le (1/2+x) ((1/3-x^2)*w)
   have h3 : |(1/3-x^2)*w| ≤ M:=by rw [abs_mul,abs_of_pos hw0];nlinarith
   have h4 : |(1/12-x/2+x^2/2)*w^2| ≤ M^2:=by
    rw [abs_mul,abs_of_nonneg (sq_nonneg w)]
    calc
     |1/12-x/2+x^2/2| * w^2 ≤ 1*M^2:=by gcongr
     _=M^2:=one_mul _
   linarith
  calc
   |r2| * |(1/2+x)+(1/3-x^2)*w +
     (1/12-x/2+x^2/2)*w^2|
    ≤ (w^4/24)*(2+M+M^2):=by gcongr
   _=w*((2+M+M^2)/24)*w^3:=by ring
   _ ≤ M*((2+M+M^2)/24)*w^3:=by gcongr
   _=(M*(2+M+M^2)/24)*w^3:=by ring
 have ha3 : |w^3*(-x^3/2+x^2-x/3)| ≤ 2*w^3:=by
  rw [abs_mul,abs_of_nonneg (by positivity:(0:ℝ) ≤ w^3)]
  have hc : |-x^3/2+x^2-x/3| ≤ 2:=by rw [abs_le];constructor <;> linarith
  calc
   w^3*|-x^3/2+x^2-x/3| ≤ w^3*2:=by gcongr
   _=2*w^3:=by ring
 have ha4 : |w^4*(1/72+x/4-5*x^2/12)| ≤ M*w^3:=by
  rw [abs_mul,abs_of_nonneg (by positivity:(0:ℝ) ≤ w^4)]
  have hc : |1/72+x/4-5*x^2/12| ≤ 1:=by rw [abs_le];constructor <;> linarith
  calc
   w^4*|1/72+x/4-5*x^2/12|=w*|1/72+x/4-5*x^2/12| * w^3:=by ring
   _ ≤ M*1*w^3:=by gcongr
   _=M*w^3:=by ring
 have ha5 : |w^5*((1/6-x+x^2)/12)| ≤ M^2*w^3:=by
  rw [abs_mul,abs_of_nonneg (by positivity:(0:ℝ) ≤ w^5)]
  have hc : |(1/6-x+x^2)/12| ≤ 1:=by rw [abs_le];constructor <;> linarith
  calc
   w^5*|(1/6-x+x^2)/12|=w^2*|(1/6-x+x^2)/12| * w^3:=by ring
   _ ≤ M^2*1*w^3:=by gcongr
   _=M^2*w^3:=by ring
 rw [heq]
 set t1:=(1-x*w)*r1
 set t2:=r2*((1/2+x)+(1/3-x^2)*w +
  (1/12-x/2+x^2/2)*w^2)
 set t3:=w^3*(-x^3/2+x^2-x/3)
 set t4:=w^4*(1/72+x/4-5*x^2/12)
 set t5:=w^5*((1/6-x+x^2)/12)
 have htri : |t1-t2+t3+t4+t5| ≤ |t1|+|t2|+|t3|+|t4|+|t5|:=by
  have h1:=abs_add_le (t1-t2+t3+t4) t5
  have h2:=abs_add_le (t1-t2+t3) t4
  have h3:=abs_add_le (t1-t2) t3
  have h4:=abs_sub t1 t2
  linarith
 have hw3:0 ≤ w^3:=by positivity
 have hM2:0 ≤ M^2:=sq_nonneg M
 have hM3:0 ≤ M^3:=by positivity
 have hcoef:(1+M)/6+M*(2+M+M^2)/24+2+M+M^2 ≤ 4*(1+M)^3:=by
  have hexp:4*(1+M)^3=4+12*M+12*M^2+4*M^3:=by ring
  have hprod:M*(2+M+M^2)=2*M+M^2+M^3:=by ring
  linarith
 calc
  |t1-t2+t3+t4+t5|
   ≤ ((1+M)/6+M*(2+M+M^2)/24+2+M+M^2)*w^3:=by linarith
  _ ≤ 4*(1+M)^3*w^3:=by gcongr
lemma d12 {x w M:ℝ}
  (hx0:0 ≤ x) (hx1:x ≤ 1) (hw0:0 < w) (hwM:w ≤ M) :
  ∃ d:ℝ,HasDerivAt (d65 x) d w ∧ |d| ≤ 5*(1+M)^5*w^2:=by
 have h1:=d28 hw0
 have hden:=d30 hw0.le
 have h2:HasDerivAt (fun t:ℝ=>1-Real.exp (-t)) (Real.exp (-w)) w :=
  ((hasDerivAt_const w (1:ℝ)).fun_sub (d31 w)).congr_deriv (by ring)
 have hdiv:HasDerivAt (fun t:ℝ=>d66 x t/(1-Real.exp (-t)))
   ((d66' x w*(1-Real.exp (-w))-d66 x w*Real.exp (-w)) /
    (1-Real.exp (-w))^2) w :=
  (d35 x w).fun_div h2 h1.ne'
 have hEq:(fun t:ℝ=>d66 x t/(1-Real.exp (-t))) =ᶠ[𝓝 w] d65 x:=by
  filter_upwards [eventually_gt_nhds hw0] with t ht
  simp only [d65,phi,ht.ne',↓reduceIte,d66]
  field_simp [(d28 ht).ne']
 refine ⟨_,hdiv.congr_of_eventuallyEq hEq.symm,?_⟩
 have hnum:=d54 hx0 hx1 hw0 hwM
 have hnum':=d46 hx0 hx1 hw0 hwM
 have hM0:0 ≤ M:=le_trans hw0.le hwM
 have hexp_le:Real.exp (-w) ≤ 1:=Real.exp_le_one_iff.mpr (by linarith)
 have h1sub_le:1-Real.exp (-w) ≤ w:=by linarith [d41 (a:=w)]
 have htop : |d66' x w*(1-Real.exp (-w))-d66 x w*Real.exp (-w)| ≤
   (4*(1+M)^3+(1+M+M^2))*w^4:=by
  have ht:=abs_sub (d66' x w*(1-Real.exp (-w))) (d66 x w*Real.exp (-w))
  have ha : |d66' x w*(1-Real.exp (-w))| ≤ 4*(1+M)^3*w^4:=by
   rw [abs_mul,abs_of_pos h1]
   calc
    |d66' x w| * (1-Real.exp (-w))
     ≤ (4*(1+M)^3*w^3)*w:=by gcongr
    _=4*(1+M)^3*w^4:=by ring
  have hb : |d66 x w*Real.exp (-w)| ≤ (1+M+M^2)*w^4:=by
   rw [abs_mul,abs_of_pos (exp_pos _)]
   calc
    |d66 x w| * Real.exp (-w) ≤ ((1+M+M^2)*w^4)*1:=by gcongr
    _=(1+M+M^2)*w^4:=mul_one _
  linarith
 have hwpos:0 < w/(1+w):=div_pos hw0 (by linarith)
 have hden2:(w/(1+w))^2 ≤ (1-Real.exp (-w))^2 :=
  pow_le_pow_left₀ hwpos.le hden 2
 rw [abs_div,abs_of_pos (sq_pos_of_pos h1)]
 calc
  |d66' x w*(1-Real.exp (-w))-d66 x w*Real.exp (-w)|/(1-Real.exp (-w))^2
   ≤ ((4*(1+M)^3+(1+M+M^2))*w^4)/(w/(1+w))^2 :=
    div_le_div₀ (by positivity) htop (sq_pos_of_pos hwpos) hden2
  _=(1+w)^2*(4*(1+M)^3+(1+M+M^2))*w^2:=by field_simp [hw0.ne']
  _ ≤ (1+M)^2*(5*(1+M)^3)*w^2:=by
    have hM2:0 ≤ M^2:=sq_nonneg M
    have hM3:0 ≤ M^3:=by positivity
    have h45:4*(1+M)^3+(1+M+M^2) ≤ 5*(1+M)^3:=by
     have:(1+M)^3=1+3*M+3*M^2+M^3:=by ring
     linarith
    have h1w:(1+w)^2 ≤ (1+M)^2:=by gcongr
    gcongr
  _=5*(1+M)^5*w^2:=by ring
end ShintaniCone
namespace ShintaniCone
private lemma d29 {u ε:ℝ} (hu0:0 < u) (hu1:u ≤ 1) (hε:0 < ε) :
  |Real.log u| ≤ u^(-ε)/ε:=by
 have hlog_neg:Real.log u ≤ 0:=Real.log_nonpos hu0.le hu1
 rw [abs_of_nonpos hlog_neg]
 have h1:Real.log (u^(-ε)) ≤ u^(-ε):=by linarith [Real.log_le_sub_one_of_pos (rpow_pos_of_pos hu0 (-ε))]
 rw [log_rpow hu0] at h1
 have h2:ε*(-Real.log u) ≤ u^(-ε):=by linarith
 exact (le_div_iff₀' hε).mpr h2
private lemma d0 {b α:ℝ} (hb0:0 < b) (hb1:b ≤ 1)
  (hα : -1 < α) :
  IntegrableOn (fun u:ℝ=>u^α*(1+|Real.log u|)) (Ioc 0 b) volume:=by
 set ε:=(α+1)/2
 have hε:0 < ε:=by dsimp [ε];linarith
 have hα' : -1 < α-ε:=by dsimp [ε];linarith
 have hint:IntegrableOn (fun u:ℝ=>(1+1/ε)*u^(α-ε)) (Ioc 0 b) volume:=by
  have hpow:IntervalIntegrable (fun u:ℝ=>u^(α-ε)) volume 0 b :=
   intervalIntegral.intervalIntegrable_rpow' hα'
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb0.le).mp hpow).const_mul (1+1/ε)
 refine hint.mono' ?_ ?_
 ·
  refine Measurable.aestronglyMeasurable ?_
  fun_prop
 ·
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu0:0 < u:=hu.1
  have hu1:u ≤ 1:=hu.2.trans hb1
  have hlog:=d29 hu0 hu1 hε
  have hu_rpow_ge:1 ≤ u^(-ε):=by
   have:u^ε ≤ 1:=Real.rpow_le_one hu0.le hu1 hε.le
   rw [rpow_neg hu0.le]
   exact one_le_inv₀ (rpow_pos_of_pos hu0 ε) |>.mpr this
  rw [norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg hu0.le _) (by positivity))]
  calc
   u^α*(1+|Real.log u|)
    ≤ u^α*(u^(-ε)+u^(-ε)/ε):=by gcongr
   _=(1+1/ε)*(u^α*u^(-ε)):=by ring
   _=(1+1/ε)*u^(α-ε):=by rw [← rpow_add hu0,sub_eq_add_neg]
private lemma d2 {M c:ℝ} (hc:0 < c) :
  IntegrableOn (fun u:ℝ=>u^M*(1+|Real.log u|)*Real.exp (-c*u)) (Ioi 1) volume:=by
 set N:ℕ:=Nat.ceil (max M 0)+2
 have hMle:M+1 ≤ (N:ℝ):=by
  have h1:max M 0 ≤ Nat.ceil (max M 0):=Nat.le_ceil _
  have h2:M ≤ max M 0:=le_max_left _ _
  simp only [N,cast_add,cast_ofNat];linarith
 have hc2:0 < c/2:=half_pos hc
 have hexp_int:IntegrableOn (fun u:ℝ=>(2*(N.factorial:ℝ)/(c/2)^N)*Real.exp (-(c/2)*u))
   (Ioi 1) volume:=by
  have h1:IntegrableOn (fun u:ℝ=>Real.exp (-(c/2)*u)) (Ioi 1) volume :=
   integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc2) 1
  exact h1.const_mul _
 refine hexp_int.mono' ?_ ?_
 ·
  refine Measurable.aestronglyMeasurable ?_
  fun_prop
 ·
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu1:(1:ℝ) < u:=hu
  have hu0:0 < u:=lt_trans zero_lt_one hu1
  have hlog_nn:0 ≤ Real.log u:=log_nonneg hu1.le
  have hlog_le:Real.log u ≤ u:=by linarith [Real.log_le_sub_one_of_pos hu0]
  have hpow_le:u^M*(1+|Real.log u|) ≤ 2*u^(N:ℝ):=by
   rw [abs_of_nonneg hlog_nn]
   have h1u:1+Real.log u ≤ 2*u:=by linarith
   have hr:u^M*(2*u)=2*u^(M+1):=by rw [rpow_add hu0,rpow_one];ring
   have hmono:u^(M+1) ≤ u^(N:ℝ):=Real.rpow_le_rpow_of_exponent_le hu1.le hMle
   calc
    u^M*(1+Real.log u) ≤ u^M*(2*u):=by gcongr
    _=2*u^(M+1):=hr
    _ ≤ 2*u^(N:ℝ):=by gcongr
  have hfac:((c/2)*u)^N/(N.factorial:ℝ) ≤ Real.exp ((c/2)*u) :=
   Real.pow_div_factorial_le_exp ((c/2)*u) (by positivity) N
  have huN:u^(N:ℝ)*Real.exp (-(c/2)*u) ≤ (N.factorial:ℝ)/(c/2)^N:=by
   rw [rpow_natCast]
   have h1:(c/2)^N*u^N ≤ (N.factorial:ℝ)*Real.exp ((c/2)*u):=by
    rw [← mul_pow]
    have h':=(div_le_iff₀ (by positivity:(0:ℝ) < N.factorial)).mp hfac
    linarith
   have h2:u^N ≤ ((N.factorial:ℝ)/(c/2)^N)*Real.exp ((c/2)*u):=by
    rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity:(0:ℝ) < (c/2)^N)]
    linarith
   have h3:Real.exp (-(c/2)*u)=(Real.exp ((c/2)*u))⁻¹:=by rw [← Real.exp_neg];congr 1;ring
   rw [h3]
   calc
    u^N*(Real.exp ((c/2)*u))⁻¹
     ≤ (((N.factorial:ℝ)/(c/2)^N)*Real.exp ((c/2)*u))*(Real.exp ((c/2)*u))⁻¹:=by
      gcongr
    _=(N.factorial:ℝ)/(c/2)^N:=by rw [mul_assoc,mul_inv_cancel₀ (exp_pos _).ne',mul_one]
  have hexp_split:Real.exp (-c*u)=Real.exp (-(c/2)*u)*Real.exp (-(c/2)*u):=by rw [← Real.exp_add];congr 1;ring
  rw [norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
   u^M*(1+|Real.log u|)*Real.exp (-c*u)
    ≤ (2*u^(N:ℝ))*Real.exp (-c*u):=by gcongr
   _=2*(u^(N:ℝ)*Real.exp (-(c/2)*u))*Real.exp (-(c/2)*u):=by rw [hexp_split];ring
   _ ≤ 2*((N.factorial:ℝ)/(c/2)^N)*Real.exp (-(c/2)*u):=by gcongr
   _=(2*(N.factorial:ℝ)/(c/2)^N)*Real.exp (-(c/2)*u):=by ring
private lemma d10 {v:ℝ} (hv0:0 ≤ v) (hv1:v ≤ 1/2)
  {s:ℂ} {B:ℝ} (hs : ‖s-1‖ ≤ B) :
  ‖((1-v:ℝ):ℂ)^(s-1)-1‖ ≤ 2*B*Real.exp B*v:=by
 have h1v_pos:0 < 1-v:=by linarith
 have h1v_ge:(1/2:ℝ) ≤ 1-v:=by linarith
 have hlog_neg:Real.log (1-v) ≤ 0:=Real.log_nonpos h1v_pos.le (by linarith)
 have hlog_abs : |Real.log (1-v)| ≤ 2*v:=by
  rw [abs_of_nonpos hlog_neg]
  have h:=Real.log_le_sub_one_of_pos (inv_pos.mpr h1v_pos)
  rw [Real.log_inv] at h
  have hinv:(1-v)⁻¹-1=v/(1-v):=by field_simp [h1v_pos.ne'];ring
  have hdiv:v/(1-v) ≤ 2*v:=by rw [div_le_iff₀ h1v_pos];nlinarith
  linarith
 have hcpow:((1-v:ℝ):ℂ)^(s-1)=Complex.exp ((s-1)*(Real.log (1-v):ℂ)):=by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr h1v_pos.ne'),
    ← Complex.ofReal_log h1v_pos.le,mul_comm]
 rw [hcpow]
 set z:ℂ:=(s-1)*(Real.log (1-v):ℂ)
 have hz_le : ‖z‖ ≤ B*(2*v):=by
  rw [norm_mul,norm_real,norm_eq_abs]
  have hB0:0 ≤ B:=le_trans (norm_nonneg _) hs
  exact mul_le_mul hs hlog_abs (abs_nonneg _) hB0
 have hz_le_B : ‖z‖ ≤ B:=by
  have hB0:0 ≤ B:=le_trans (norm_nonneg _) hs
  nlinarith
 have hexp_lip : ‖Complex.exp z-1‖ ≤ ‖z‖*Real.exp ‖z‖:=by
  have h:=Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
  simpa using h
 have hB0:0 ≤ B:=le_trans (norm_nonneg _) hs
 calc
  ‖Complex.exp z-1‖ ≤ ‖z‖*Real.exp ‖z‖:=hexp_lip
  _ ≤ (B*(2*v))*Real.exp B:=by
    gcongr
  _=2*B*Real.exp B*v:=by ring
end ShintaniCone
namespace ShintaniCone
def d42 (g:ℝ->ℝ) (s:ℂ):ℂ :=
 ∫ v in Ioc (0:ℝ) (1/2),
  (v:ℂ)^(s-1)*(((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)-(g 0:ℂ))
def d56 (g:ℝ->ℝ) (s:ℂ):ℂ :=
 ((1/2:ℝ):ℂ)^s*((g 0:ℂ)+(g 1:ℂ)) +
 s*d42 g s +
 s*d42 (fun v=>g (1-v)) s
lemma d36 (g:ℝ->ℝ) :
  d56 g 0=(g 0:ℂ)+(g 1:ℂ):=by
 simp [d56]
private lemma d27 {x:ℝ} (hx:0 < x) (w:ℂ) :
  ‖(x:ℂ)^w‖=x^w.re :=
 norm_cpow_eq_rpow_re_of_pos hx w
private lemma d13 {x:ℝ} (hx:0 < x) (s:ℂ) :
  HasDerivAt (fun z:ℂ=>(x:ℂ)^(z-1))
   ((x:ℂ)^(s-1)*(Real.log x:ℂ)) s:=by
 have h1:HasDerivAt (fun z:ℂ=>z-1) 1 s:=by simpa using (hasDerivAt_id s).sub_const (1:ℂ)
 have h2:=h1.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
 simpa [Complex.ofReal_log hx.le] using h2
private lemma d3 {g:ℝ->ℝ} {M L:ℝ}
  (hg_meas:Measurable g) (hM:0 ≤ M) (hL:0 ≤ L)
  (hbound:∀ v∈Icc (0:ℝ) (1/2),|g v| ≤ M)
  (hlip:∀ v∈Icc (0:ℝ) (1/2),|g v-g 0| ≤ L*v) :
  DifferentiableOn ℂ (d42 g) {s:ℂ | -1/4 < s.re}:=by
 intro s₀ hs₀
 set α:ℝ:=(s₀.re+(-1/4:ℝ))/2
 have hα_gt : -1/4 < α:=by dsimp [α];linarith [show -1/4 < s₀.re from hs₀]
 have hα_lt:α < s₀.re:=by dsimp [α];linarith [show -1/4 < s₀.re from hs₀]
 set δ:ℝ:=(s₀.re-α)/2
 have hδ:0 < δ:=by dsimp [δ];linarith
 set B:ℝ:=‖s₀-1‖+δ+1
 have hB:0 ≤ B:=by positivity
 set K:ℝ:=(2*B*Real.exp B*M+L)+2*Real.exp B*M
 have hdom:IntegrableOn (fun v:ℝ=>K*(v^α*(1+|Real.log v|))) (Ioc 0 (1/2)) volume :=
  (d0 (by norm_num) (by norm_num) (by linarith)).const_mul K
 let F:ℂ->ℝ->ℂ:=fun s v =>
  (v:ℂ)^(s-1)*(((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)-(g 0:ℂ))
 let F':ℂ->ℝ->ℂ:=fun s v =>
  (v:ℂ)^(s-1)*(Real.log v:ℂ)*(((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)-(g 0:ℂ)) +
  (v:ℂ)^(s-1)*(((1-v:ℝ):ℂ)^(s-1)*(Real.log (1-v):ℂ)*(g v:ℂ))
 have hdiff_bound:∀ s∈Metric.ball s₀ δ,∀ v∈Ioc (0:ℝ) (1/2),
   ‖((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)-(g 0:ℂ)‖ ≤ (2*B*Real.exp B*M+L)*v:=by
  intro s hs v hv
  have hsB : ‖s-1‖ ≤ B:=by
   have h1 : ‖s-s₀‖ < δ:=mem_ball_iff_norm.mp hs
   calc
    ‖s-1‖=‖(s-s₀)+(s₀-1)‖:=by congr 1;ring
    _ ≤ ‖s-s₀‖+‖s₀-1‖:=norm_add_le _ _
    _ ≤ B:=by dsimp [B];linarith
  have hv_icc:v∈Icc (0:ℝ) (1/2):=⟨hv.1.le,hv.2⟩
  have hsplit:((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)-(g 0:ℂ) =
    (((1-v:ℝ):ℂ)^(s-1)-1)*(g v:ℂ)+((g v-g 0:ℝ):ℂ):=by
   push_cast;ring
  rw [hsplit]
  have h1:=d10 hv.1.le hv.2 hsB
  have h2 : ‖(g v:ℂ)‖ ≤ M:=by simpa [norm_real] using hbound v hv_icc
  have h3 : ‖((g v-g 0:ℝ):ℂ)‖ ≤ L*v:=by rw [norm_real,norm_eq_abs];exact hlip v hv_icc
  have hnn_v:0 ≤ 2*B*Real.exp B*v:=by have:=hv.1.le;positivity
  calc
   ‖(((1-v:ℝ):ℂ)^(s-1)-1)*(g v:ℂ)+((g v-g 0:ℝ):ℂ)‖
    ≤ ‖(((1-v:ℝ):ℂ)^(s-1)-1)*(g v:ℂ)‖+‖((g v-g 0:ℝ):ℂ)‖:=norm_add_le _ _
   _ ≤ (2*B*Real.exp B*v)*M+L*v:=by rw [norm_mul];gcongr
   _=(2*B*Real.exp B*M+L)*v:=by ring
 have hre_ge:∀ s∈Metric.ball s₀ δ,α ≤ s.re:=by
  intro s hs
  have h1 : |s.re-s₀.re| ≤ ‖s-s₀‖:=by simpa [sub_re] using abs_re_le_norm (s-s₀)
  have h2 : ‖s-s₀‖ < δ:=mem_ball_iff_norm.mp hs
  rw [abs_le] at h1;dsimp [δ] at h2;linarith
 have h1v_cpow_le:∀ s∈Metric.ball s₀ δ,∀ v∈Ioc (0:ℝ) (1/2),
   ‖((1-v:ℝ):ℂ)^(s-1)‖ ≤ Real.exp B:=by
  intro s hs v hv
  have hsB : ‖s-1‖ ≤ B:=by
   have h1 : ‖s-s₀‖ < δ:=mem_ball_iff_norm.mp hs
   calc
    ‖s-1‖=‖(s-s₀)+(s₀-1)‖:=by congr 1;ring
    _ ≤ ‖s-s₀‖+‖s₀-1‖:=norm_add_le _ _
    _ ≤ B:=by dsimp [B];linarith
  have h1v_pos:0 < 1-v:=by linarith [hv.2]
  rw [d27 h1v_pos]
  have hlog_neg:Real.log (1-v) ≤ 0:=Real.log_nonpos h1v_pos.le (by linarith [hv.1])
  have hlog_ge : -1 ≤ Real.log (1-v):=by
   have h:=Real.log_le_sub_one_of_pos (inv_pos.mpr h1v_pos)
   rw [Real.log_inv] at h
   have:(1-v)⁻¹ ≤ 2:=by rw [inv_le_comm₀ h1v_pos (by norm_num:(0:ℝ) < 2)];linarith [hv.2]
   linarith
  have hre : |(s-1).re| ≤ B:=le_trans (abs_re_le_norm _) hsB
  rw [Real.rpow_def_of_pos h1v_pos]
  apply exp_le_exp.mpr
  have:Real.log (1-v)*(s-1).re ≤ |Real.log (1-v)| * |(s-1).re|:=by rw [← abs_mul];exact le_abs_self _
  have habs_log : |Real.log (1-v)| ≤ 1:=by rw [abs_le];constructor <;> linarith
  calc
   Real.log (1-v)*(s-1).re ≤ |Real.log (1-v)| * |(s-1).re|:=this
   _ ≤ 1*B:=by gcongr
   _=B:=one_mul _
 have hderiv:HasDerivAt (d42 g) (∫ v in Ioc (0:ℝ) (1/2),F' s₀ v) s₀:=by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (bound:=fun v=>K*(v^α*(1+|Real.log v|))) (Metric.ball_mem_nhds s₀ hδ)
   ?_ ?_ ?_ ?_ ?_ ?_).2
  ·
   exact Eventually.of_forall fun s=>Measurable.aestronglyMeasurable (by
    refine Measurable.mul ?_ (Measurable.sub (Measurable.mul ?_ ?_) measurable_const)
    · exact (measurable_ofReal).pow_const _
    · exact (measurable_ofReal.comp (measurable_const.sub measurable_id)).pow_const _
    · exact measurable_ofReal.comp hg_meas)
  ·
   have hint_v:IntegrableOn (fun v:ℝ=>(2*B*Real.exp B*M+L)*v^α)
     (Ioc 0 (1/2)) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
     (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α))).const_mul _
   refine hint_v.mono' ?_ ?_
   ·
    exact Measurable.aestronglyMeasurable (by
     refine Measurable.mul ?_ (Measurable.sub (Measurable.mul ?_ ?_) measurable_const)
     · exact (measurable_ofReal).pow_const _
     · exact (measurable_ofReal.comp (measurable_const.sub measurable_id)).pow_const _
     · exact measurable_ofReal.comp hg_meas)
   ·
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv0:0 < v:=hv.1
    have hv1:v ≤ 1:=by linarith [hv.2]
    have hs0_mem:s₀∈Metric.ball s₀ δ:=Metric.mem_ball_self hδ
    rw [norm_mul,d27 hv0]
    have hre:α ≤ s₀.re:=hre_ge s₀ hs0_mem
    have hv_pow:v^(s₀-1).re*v ≤ v^α:=by
     have:v^(s₀-1).re*v=v^s₀.re:=by rw [sub_re,one_re,← rpow_add_one hv0.ne'];ring_nf
     rw [this]
     exact rpow_le_rpow_of_exponent_ge hv0 hv1 hre
    calc
     v^(s₀-1).re*‖((1-v:ℝ):ℂ)^(s₀-1)*(g v:ℂ)-(g 0:ℂ)‖
      ≤ v^(s₀-1).re*((2*B*Real.exp B*M+L)*v):=by
       gcongr;exact hdiff_bound s₀ hs0_mem v hv
     _=(2*B*Real.exp B*M+L)*(v^(s₀-1).re*v):=by ring
     _ ≤ (2*B*Real.exp B*M+L)*v^α:=by gcongr
  ·
   exact Measurable.aestronglyMeasurable (by
    refine Measurable.add ?_ ?_
    ·
     refine Measurable.mul (Measurable.mul ?_ ?_) (Measurable.sub (Measurable.mul ?_ ?_) measurable_const)
     · exact measurable_ofReal.pow_const _
     · exact measurable_ofReal.comp Real.measurable_log
     · exact (measurable_ofReal.comp (measurable_const.sub measurable_id)).pow_const _
     · exact measurable_ofReal.comp hg_meas
    ·
     refine Measurable.mul ?_ (Measurable.mul (Measurable.mul ?_ ?_) ?_)
     · exact measurable_ofReal.pow_const _
     · exact (measurable_ofReal.comp (measurable_const.sub measurable_id)).pow_const _
     · exact measurable_ofReal.comp (Real.measurable_log.comp (measurable_const.sub measurable_id))
     · exact measurable_ofReal.comp hg_meas)
  ·
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv s hs
   have hv0:0 < v:=hv.1
   have hv1:v ≤ 1:=by linarith [hv.2]
   have h1v_pos:0 < 1-v:=by linarith [hv.2]
   have hlog1v : |Real.log (1-v)| ≤ 2*v:=by
    have hneg:Real.log (1-v) ≤ 0:=Real.log_nonpos h1v_pos.le (by linarith [hv.1])
    rw [abs_of_nonpos hneg]
    have h:=Real.log_le_sub_one_of_pos (inv_pos.mpr h1v_pos)
    rw [Real.log_inv] at h
    have hinv:(1-v)⁻¹-1=v/(1-v):=by field_simp [h1v_pos.ne'];ring
    have hdiv:v/(1-v) ≤ 2*v:=by rw [div_le_iff₀ h1v_pos];nlinarith [hv.2]
    linarith
   have hv_pow:v^(s-1).re*v ≤ v^α:=by
    have:v^(s-1).re*v=v^s.re:=by rw [sub_re,one_re,← rpow_add_one hv0.ne'];ring_nf
    rw [this]
    exact rpow_le_rpow_of_exponent_ge hv0 hv1 (hre_ge s hs)
   have hterm1 : ‖(v:ℂ)^(s-1)*(Real.log v:ℂ) *
     (((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)-(g 0:ℂ))‖ ≤
     (2*B*Real.exp B*M+L)*(v^α*|Real.log v|):=by
    rw [norm_mul,norm_mul,d27 hv0,norm_real,norm_eq_abs]
    calc
     v^(s-1).re*|Real.log v| * ‖((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)-(g 0:ℂ)‖
      ≤ v^(s-1).re*|Real.log v| * ((2*B*Real.exp B*M+L)*v):=by
       gcongr;exact hdiff_bound s hs v hv
     _=(2*B*Real.exp B*M+L)*((v^(s-1).re*v)*|Real.log v|):=by ring
     _ ≤ (2*B*Real.exp B*M+L)*(v^α*|Real.log v|):=by gcongr
   have hterm2 : ‖(v:ℂ)^(s-1) *
     (((1-v:ℝ):ℂ)^(s-1)*(Real.log (1-v):ℂ)*(g v:ℂ))‖ ≤
     (2*Real.exp B*M)*v^α:=by
    rw [norm_mul,norm_mul,norm_mul,d27 hv0,norm_real,
      norm_real,norm_eq_abs,norm_eq_abs]
    have hgv : |g v| ≤ M:=hbound v ⟨hv.1.le,hv.2⟩
    have h1vc:=h1v_cpow_le s hs v hv
    calc
     v^(s-1).re*(‖((1-v:ℝ):ℂ)^(s-1)‖*|Real.log (1-v)| * |g v|)
      ≤ v^(s-1).re*(Real.exp B*(2*v)*M):=by gcongr
     _=(2*Real.exp B*M)*(v^(s-1).re*v):=by ring
     _ ≤ (2*Real.exp B*M)*v^α:=by gcongr
   have hnn1:0 ≤ (2*B*Real.exp B*M+L):=by positivity
   have hnn2:0 ≤ 2*Real.exp B*M:=by positivity
   have hvα:0 ≤ v^α:=rpow_nonneg hv0.le α
   calc
    ‖F' s v‖
     ≤ ‖(v:ℂ)^(s-1)*(Real.log v:ℂ) *
       (((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)-(g 0:ℂ))‖ +
      ‖(v:ℂ)^(s-1) *
       (((1-v:ℝ):ℂ)^(s-1)*(Real.log (1-v):ℂ)*(g v:ℂ))‖ :=
      norm_add_le _ _
    _ ≤ (2*B*Real.exp B*M+L)*(v^α*|Real.log v|)+(2*Real.exp B*M)*v^α :=
      add_le_add hterm1 hterm2
    _ ≤ K*(v^α*(1+|Real.log v|)):=by
      dsimp [K]
      have:0 ≤ v^α*|Real.log v|:=mul_nonneg hvα (abs_nonneg _)
      nlinarith
  · exact hdom
  ·
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv s _
   have hv0:0 < v:=hv.1
   have h1v_pos:0 < 1-v:=by linarith [hv.2]
   have hd1:=d13 hv0 s
   have hd2:=((d13 h1v_pos s).mul_const (g v:ℂ)).sub_const (g 0:ℂ)
   exact (hd1.fun_mul hd2).congr_deriv (by ring)
 exact hderiv.differentiableAt.differentiableWithinAt
end ShintaniCone
namespace ShintaniCone
private lemma d18 {b:ℝ} (hb:0 < b) {s:ℂ} (hs:0 < s.re) :
  ∫ v in Ioc (0:ℝ) b,(v:ℂ)^(s-1)=(b:ℂ)^s/s:=by
 rw [← intervalIntegral.integral_of_le hb.le]
 have hs0:s≠0:=fun h=>by rw [h,zero_re] at hs;exact lt_irrefl _ hs
 have hre : -1 < (s-1).re:=by rw [sub_re,one_re];linarith
 have hint:=integral_cpow (a:=(0:ℝ)) (b:=b) (r:=s-1)
  (Or.inl hre)
 simpa [sub_add_cancel,Complex.zero_cpow hs0] using hint
lemma d7 {g:ℝ->ℝ} {M L:ℝ}
  (hg_meas:Measurable g) (hM:0 ≤ M) (hL:0 ≤ L)
  (hbound:∀ v∈Icc (0:ℝ) 1,|g v| ≤ M)
  (hlip0:∀ v∈Icc (0:ℝ) (1/2),|g v-g 0| ≤ L*v)
  (hlip1:∀ v∈Icc (0:ℝ) (1/2),|g (1-v)-g 1| ≤ L*v) :
  DifferentiableOn ℂ (d56 g) {s:ℂ | -1/4 < s.re}:=by
 have h1:DifferentiableOn ℂ (d42 g) {s:ℂ | -1/4 < s.re} :=
  d3 hg_meas hM hL
   (fun v hv=>hbound v ⟨hv.1,by linarith [hv.2]⟩) hlip0
 have h2:DifferentiableOn ℂ (d42 (fun v=>g (1-v))) {s:ℂ | -1/4 < s.re} :=
  d3 (hg_meas.comp (measurable_const.sub measurable_id)) hM hL
   (fun v hv=>hbound (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩)
   (fun v hv=>by simpa using hlip1 v hv)
 have h0:DifferentiableOn ℂ (fun s:ℂ=>((1/2:ℝ):ℂ)^s*((g 0:ℂ)+(g 1:ℂ)))
   {s:ℂ | -1/4 < s.re}:=by
  intro s _
  exact (((hasDerivAt_id s).const_cpow (Or.inl (by norm_num))).mul_const _).differentiableAt.differentiableWithinAt
 exact (h0.add (differentiableOn_id.mul h1)).add (differentiableOn_id.mul h2)
lemma d19 {g:ℝ->ℝ} {M:ℝ}
  (hg_meas:Measurable g) (hM:0 ≤ M)
  (hbound:∀ v∈Icc (0:ℝ) 1,|g v| ≤ M)
  {s:ℂ} (hs:0 < s.re) :
  d56 g s =
   s*∫ v in Ioc (0:ℝ) 1,(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ):=by
 have hs0:s≠0:=fun h=>by rw [h,zero_re] at hs;exact lt_irrefl _ hs
 have hint_half:∀ (f:ℝ->ℝ),Measurable f->(∀ v∈Icc (0:ℝ) (1/2),|f v| ≤ M) →
   IntegrableOn (fun v:ℝ=>(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(f v:ℂ))
    (Ioc 0 (1/2)) volume:=by
  intro f hf hfb
  have hpow:IntegrableOn (fun v:ℝ=>((2:ℝ)^(|s.re-1|)*M)*v^(s.re-1))
    (Ioc 0 (1/2)) volume :=
   ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-1))).const_mul _
  refine hpow.mono' ?_ ?_
  ·
   exact Measurable.aestronglyMeasurable (by
    refine (Measurable.mul (Measurable.mul ?_ ?_) ?_)
    · exact measurable_ofReal.pow_const _
    · exact (measurable_ofReal.comp (measurable_const.sub measurable_id)).pow_const _
    · exact measurable_ofReal.comp hf)
  ·
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
   have hv0:0 < v:=hv.1
   have h1v0:0 < 1-v:=by linarith [hv.2]
   rw [norm_mul,norm_mul,d27 hv0,d27 h1v0,
     norm_real,norm_eq_abs,sub_re,one_re]
   have h1v_le:(1-v)^(s.re-1) ≤ (2:ℝ)^|s.re-1|:=by
    by_cases hsign:0 ≤ s.re-1
    ·
     rw [abs_of_nonneg hsign]
     calc
      (1-v)^(s.re-1) ≤ 1^(s.re-1) :=
        rpow_le_rpow h1v0.le (by linarith [hv.1]) hsign
      _=1:=Real.one_rpow _
      _ ≤ 2^(s.re-1):=Real.one_le_rpow (by norm_num) hsign
    ·
     push Not at hsign
     rw [abs_of_neg hsign]
     have h1:(1-v)^(s.re-1)=((1-v)⁻¹)^(-(s.re-1)):=by rw [Real.inv_rpow h1v0.le,← rpow_neg h1v0.le,neg_neg]
     rw [h1]
     have hinv:(1-v)⁻¹ ≤ 2:=by rw [inv_le_comm₀ h1v0 (by norm_num:(0:ℝ) < 2)];linarith [hv.2]
     exact rpow_le_rpow (inv_nonneg.mpr h1v0.le) hinv (by linarith)
   have hfv : |f v| ≤ M:=hfb v ⟨hv.1.le,hv.2⟩
   calc
    v^(s.re-1)*(1-v)^(s.re-1)*|f v|
     ≤ v^(s.re-1)*(2:ℝ)^|s.re-1| * M:=by gcongr
    _=((2:ℝ)^|s.re-1| * M)*v^(s.re-1):=by ring
 have hint_c:∀ c:ℂ,IntegrableOn (fun v:ℝ=>(v:ℂ)^(s-1)*c)
   (Ioc 0 (1/2)) volume:=by
  intro c
  have hpow:IntegrableOn (fun v:ℝ=>‖c‖*v^(s.re-1)) (Ioc 0 (1/2)) volume :=
   ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-1))).const_mul _
  refine hpow.mono' (Measurable.aestronglyMeasurable
   ((measurable_ofReal.pow_const _).mul measurable_const)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  rw [norm_mul,d27 hv.1,sub_re,one_re,mul_comm]
 have hhalf_eq:∀ (f:ℝ->ℝ),Measurable f->(∀ v∈Icc (0:ℝ) (1/2),|f v| ≤ M) →
   ((1/2:ℝ):ℂ)^s*(f 0:ℂ)+s*d42 f s =
   s*∫ v in Ioc (0:ℝ) (1/2),
    (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(f v:ℂ):=by
  intro f hf hfb
  have hsplit:d42 f s =
    (∫ v in Ioc (0:ℝ) (1/2),(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(f v:ℂ)) -
    (∫ v in Ioc (0:ℝ) (1/2),(v:ℂ)^(s-1)*(f 0:ℂ)):=by
   unfold d42
   rw [← integral_sub (hint_half f hf hfb) (hint_c (f 0:ℂ))]
   refine setIntegral_congr_fun measurableSet_Ioc fun v _=>by ring
  rw [hsplit,integral_mul_const,d18 (by norm_num) hs]
  field_simp [hs0]
  ring
 have h1:=hhalf_eq g hg_meas (fun v hv=>hbound v ⟨hv.1,by linarith [hv.2]⟩)
 have h2:=hhalf_eq (fun v=>g (1-v)) (hg_meas.comp (measurable_const.sub measurable_id))
  (fun v hv=>hbound (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩)
 have hswap : ∫ v in Ioc (0:ℝ) (1/2),
    (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g (1-v):ℂ) =
   ∫ v in Ioc (1/2:ℝ) 1,
    (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ):=by
  rw [← intervalIntegral.integral_of_le (by norm_num:(0:ℝ) ≤ 1/2),
    ← intervalIntegral.integral_of_le (by norm_num:(1/2:ℝ) ≤ 1)]
  have hsub:=intervalIntegral.integral_comp_sub_left
   (fun v:ℝ=>(v:ℂ)^(s-1)*(1-(v:ℂ))^(s-1)*(g v:ℂ)) (1:ℝ)
   (a:=(0:ℝ)) (b:=1/2)
  norm_num at hsub
  simp only [ofReal_sub,ofReal_one] at hsub ⊢
  rw [← hsub]
  refine intervalIntegral.integral_congr fun v _=>by ring
 have hint_full:IntegrableOn
   (fun v:ℝ=>(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ))
   (Ioc 0 1) volume:=by
  have hsplit_set:Ioc (0:ℝ) 1=Ioc 0 (1/2) ∪ Ioc (1/2) 1 :=
   (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  rw [hsplit_set,integrableOn_union]
  refine ⟨hint_half g hg_meas (fun v hv=>hbound v ⟨hv.1,by linarith [hv.2]⟩),?_⟩
  have h2int:=hint_half (fun v=>g (1-v))
   (hg_meas.comp (measurable_const.sub measurable_id))
   (fun v hv=>hbound (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩)
  have hmap:IntegrableOn
    ((fun v:ℝ=>(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)) ∘ (fun v=>1-v))
    (Ico 0 (1/2)) volume:=by
   have hae:(Ico (0:ℝ) (1/2):Set ℝ) =ᵐ[volume] Ioc 0 (1/2) :=
    Ico_ae_eq_Ioc
   rw [integrableOn_congr_set_ae hae]
   refine h2int.congr_fun (fun v _=>?_) measurableSet_Ioc
   simp only [Function.comp_apply]
   have:(1-(1-v):ℝ)=v:=by ring
   rw [this];ring
  have hmp:=(Measure.measurePreserving_sub_left volume (1:ℝ)).integrableOn_comp_preimage
   (MeasurableEquiv.subLeft (1:ℝ)).measurableEmbedding
   (s:=Ioc (1/2:ℝ) 1)
   (f:=fun v:ℝ=>(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ))
  have hpre:(fun v:ℝ=>1-v) ⁻¹' Ioc (1/2:ℝ) 1=Ico 0 (1/2):=by
   ext v;simp only [mem_preimage,mem_Ioc,mem_Ico];constructor <;> intro h <;> constructor <;> linarith
  rw [hpre] at hmp
  exact hmp.mp hmap
 have hunion:(∫ v in Ioc (0:ℝ) (1/2),
    (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)) +
   (∫ v in Ioc (1/2:ℝ) 1,
    (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)) =
   ∫ v in Ioc (0:ℝ) 1,
    (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ):=by
  rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
   (hint_full.mono_set (Ioc_subset_Ioc_right (by norm_num)))
   (hint_full.mono_set (Ioc_subset_Ioc_left (by norm_num))),
   Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
 simp only [sub_zero] at h2
 simp only [d56]
 calc
  ((1/2:ℝ):ℂ)^s*((g 0:ℂ)+(g 1:ℂ)) +
    s*d42 g s+s*d42 (fun v=>g (1-v)) s
   = (((1/2:ℝ):ℂ)^s*(g 0:ℂ)+s*d42 g s) +
    (((1/2:ℝ):ℂ)^s*(g 1:ℂ)+s*d42 (fun v=>g (1-v)) s):=by ring
  _=s*(∫ v in Ioc (0:ℝ) (1/2),
     (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)) +
    s*(∫ v in Ioc (0:ℝ) (1/2),
     (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g (1-v):ℂ)):=by
    rw [h1,h2]
  _=s*((∫ v in Ioc (0:ℝ) (1/2),
     (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)) +
    (∫ v in Ioc (1/2:ℝ) 1,
     (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ))):=by
    rw [hswap,← mul_add]
  _=s*∫ v in Ioc (0:ℝ) 1,
     (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ):=by rw [hunion]
end ShintaniCone
namespace ShintaniCone
def d47 (S:Set ℝ) (H:ℝ->ℝ->ℝ) (s:ℂ):ℂ :=
 ∫ p in S ×ˢ Ioc (0:ℝ) (1/2),
  (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1) *
   (((1-p.2:ℝ):ℂ)^(s-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ))
def d60 (S:Set ℝ) (h:ℝ->ℝ) (s:ℂ):ℂ :=
 ∫ u in S,(u:ℂ)^(2*s-3)*(h u:ℂ)
def d61 (S:Set ℝ) (H:ℝ->ℝ->ℝ) (s:ℂ):ℂ :=
 ((1/2:ℝ):ℂ)^s*(d60 S (fun u=>H u 0) s+d60 S (fun u=>H u 1) s) +
 s*d47 S H s +
 s*d47 S (fun u v=>H u (1-v)) s
private lemma d8 {u:ℝ} (hu:0 < u) (s:ℂ) :
  HasDerivAt (fun z:ℂ=>(u:ℂ)^(2*z-3))
   ((u:ℂ)^(2*s-3)*(2*(Real.log u:ℂ))) s:=by
 have h1:HasDerivAt (fun z:ℂ=>2*z-3) 2 s:=by
  have ha:HasDerivAt (fun z:ℂ=>2*z) 2 s:=by simpa using (hasDerivAt_id s).const_mul (2:ℂ)
  exact ha.sub_const (3:ℂ)
 have h2:=h1.const_cpow (Or.inl (ofReal_ne_zero.mpr hu.ne'))
 convert h2 using 1
 rw [Complex.ofReal_log hu.le];ring
private lemma d14 {S:Set ℝ} {h:ℝ->ℝ}
  (hS_meas:MeasurableSet S) (hS_pos:∀ u∈S,0 < u) (hh_meas:Measurable h)
  (hdom_ex:∀ s₀:ℂ,-1/4 < s₀.re->∃ δ > 0,∃ domU:ℝ->ℝ,
   IntegrableOn domU S volume ∧
   ∀ s∈Metric.ball s₀ δ,∀ u∈S,
    u^(2*s.re-3)*(1+|Real.log u|)*|h u| ≤ domU u) :
  DifferentiableOn ℂ (d60 S h) {s:ℂ | -1/4 < s.re}:=by
 intro s₀ hs₀
 obtain ⟨δ,hδ,domU,hdomU,hbound⟩:=hdom_ex s₀ hs₀
 let F:ℂ->ℝ->ℂ:=fun s u=>(u:ℂ)^(2*s-3)*(h u:ℂ)
 let F':ℂ->ℝ->ℂ:=fun s u=>(u:ℂ)^(2*s-3)*(2*(Real.log u:ℂ))*(h u:ℂ)
 have hderiv:HasDerivAt (d60 S h) (∫ u in S,F' s₀ u) s₀:=by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (bound:=fun u=>2*domU u) (Metric.ball_mem_nhds s₀ hδ) ?_ ?_ ?_ ?_ ?_ ?_).2
  ·
   exact Eventually.of_forall fun s=>Measurable.aestronglyMeasurable
    ((measurable_ofReal.pow_const _).mul (measurable_ofReal.comp hh_meas))
  ·
   refine hdomU.mono' (Measurable.aestronglyMeasurable
    ((measurable_ofReal.pow_const _).mul (measurable_ofReal.comp hh_meas))) ?_
   filter_upwards [ae_restrict_mem hS_meas] with u hu
   have hu0:=hS_pos u hu
   rw [norm_mul,d27 hu0,norm_real,norm_eq_abs]
   have hre:(2*s₀-3).re=2*s₀.re-3:=by simp
   rw [hre]
   have h1:1 ≤ 1+|Real.log u|:=by linarith [abs_nonneg (Real.log u)]
   have hb:=hbound s₀ (Metric.mem_ball_self hδ) u hu
   have hnn:0 ≤ u^(2*s₀.re-3):=rpow_nonneg hu0.le _
   have habs:0 ≤ |h u|:=abs_nonneg _
   calc
    u^(2*s₀.re-3)*|h u|=u^(2*s₀.re-3)*1*|h u|:=by ring
    _ ≤ u^(2*s₀.re-3)*(1+|Real.log u|)*|h u|:=by gcongr
    _ ≤ domU u:=hb
  ·
   exact Measurable.aestronglyMeasurable (by
    refine (Measurable.mul (Measurable.mul ?_ ?_) ?_)
    · exact measurable_ofReal.pow_const _
    · exact measurable_const.mul (measurable_ofReal.comp Real.measurable_log)
    · exact measurable_ofReal.comp hh_meas)
  ·
   filter_upwards [ae_restrict_mem hS_meas] with u hu s hs
   have hu0:=hS_pos u hu
   rw [norm_mul,norm_mul,norm_mul,d27 hu0,norm_real,
     norm_real,norm_eq_abs,norm_eq_abs]
   have h2norm : ‖(2:ℂ)‖=2:=by norm_num
   have hre:(2*s-3).re=2*s.re-3:=by simp
   rw [h2norm,hre]
   have hb:=hbound s hs u hu
   have hnn:0 ≤ u^(2*s.re-3):=rpow_nonneg hu0.le _
   have habs:0 ≤ |h u|:=abs_nonneg _
   nlinarith [abs_nonneg (Real.log u)]
  · exact hdomU.const_mul 2
  ·
   filter_upwards [ae_restrict_mem hS_meas] with u hu s _
   exact (d8 (hS_pos u hu) s).mul_const (h u:ℂ)
 exact hderiv.differentiableAt.differentiableWithinAt
private lemma d5 {S:Set ℝ} {H:ℝ->ℝ->ℝ}
  (hS_meas:MeasurableSet S) (hS_pos:∀ u∈S,0 < u)
  (hH_meas:Measurable (Function.uncurry H)) (hH0_meas:Measurable (fun u=>H u 0))
  (hdom_ex:∀ s₀:ℂ,-1/4 < s₀.re->∃ δ > 0,∃ domU:ℝ->ℝ,
   IntegrableOn domU S volume ∧
   (∀ u∈S,0 ≤ domU u) ∧
   (∀ s∈Metric.ball s₀ δ,∀ u∈S,∀ v∈Icc (0:ℝ) (1/2),
    u^(2*s.re-3)*(1+|Real.log u|)*|H u v| ≤ domU u) ∧
   (∀ s∈Metric.ball s₀ δ,∀ u∈S,∀ v∈Icc (0:ℝ) (1/2),
    u^(2*s.re-3)*(1+|Real.log u|)*|H u v-H u 0| ≤ domU u*v)) :
  DifferentiableOn ℂ (d47 S H) {s:ℂ | -1/4 < s.re}:=by
 intro s₀ hs₀
 obtain ⟨δ₁,hδ₁,domU,hdomU,hdomU_nn,hboundM,hboundL⟩:=hdom_ex s₀ hs₀
 set α:ℝ:=(s₀.re+(-1/4:ℝ))/2
 have hα_gt : -1/4 < α:=by dsimp [α];linarith [show -1/4 < s₀.re from hs₀]
 have hα_lt:α < s₀.re:=by dsimp [α];linarith [show -1/4 < s₀.re from hs₀]
 set δ:ℝ:=min δ₁ ((s₀.re-α)/2)
 have hδ:0 < δ:=lt_min hδ₁ (by linarith)
 have hδ_le1:δ ≤ δ₁:=min_le_left _ _
 have hδ_le2:δ ≤ (s₀.re-α)/2:=min_le_right _ _
 set B:ℝ:=‖s₀-1‖+δ+1
 have hB:0 ≤ B:=by positivity
 set K:ℝ:=3*(2*B*Real.exp B+1)+2*Real.exp B
 have hK:0 ≤ K:=by positivity
 have hdomV:IntegrableOn (fun v:ℝ=>v^α*(1+|Real.log v|)) (Ioc 0 (1/2)) volume :=
  d0 (by norm_num) (by norm_num) (by linarith)
 have hdomProd:IntegrableOn
   (fun p:ℝ × ℝ=>K*(domU p.1*(p.2^α*(1+|Real.log p.2|))))
   (S ×ˢ Ioc 0 (1/2)) (volume.prod volume):=by
  rw [IntegrableOn,← Measure.prod_restrict]
  exact (hdomU.mul_prod hdomV).const_mul K
 let F:ℂ->ℝ × ℝ->ℂ:=fun s p =>
  (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1) *
   (((1-p.2:ℝ):ℂ)^(s-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ))
 let F':ℂ->ℝ × ℝ->ℂ:=fun s p =>
  ((p.1:ℂ)^(2*s-3)*(2*(Real.log p.1:ℂ))*(p.2:ℂ)^(s-1) +
  (p.1:ℂ)^(2*s-3)*((p.2:ℂ)^(s-1)*(Real.log p.2:ℂ))) *
   (((1-p.2:ℝ):ℂ)^(s-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)) +
  (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1) *
   (((1-p.2:ℝ):ℂ)^(s-1)*(Real.log (1-p.2):ℂ)*(H p.1 p.2:ℂ))
 have hsB_fn:∀ s∈Metric.ball s₀ δ,‖s-1‖ ≤ B:=fun s hs=>by
  have h1 : ‖s-s₀‖ < δ:=mem_ball_iff_norm.mp hs
  calc
   ‖s-1‖=‖(s-s₀)+(s₀-1)‖:=by congr 1;ring
   _ ≤ ‖s-s₀‖+‖s₀-1‖:=norm_add_le _ _
   _ ≤ B:=by dsimp [B];linarith
 have hre_ge:∀ s∈Metric.ball s₀ δ,α ≤ s.re:=fun s hs=>by
  have h1 : |s.re-s₀.re| ≤ ‖s-s₀‖:=by simpa [sub_re] using abs_re_le_norm (s-s₀)
  have h2 : ‖s-s₀‖ < δ:=mem_ball_iff_norm.mp hs
  rw [abs_le] at h1;linarith
 have h1v_cpow_le:∀ s∈Metric.ball s₀ δ,∀ v∈Ioc (0:ℝ) (1/2),
   ‖((1-v:ℝ):ℂ)^(s-1)‖ ≤ Real.exp B:=fun s hs v hv=>by
  have hsB:=hsB_fn s hs
  have h1v_pos:0 < 1-v:=by linarith [hv.2]
  rw [d27 h1v_pos]
  have hlog_neg:Real.log (1-v) ≤ 0:=Real.log_nonpos h1v_pos.le (by linarith [hv.1])
  have hlog_ge : -1 ≤ Real.log (1-v):=by
   have h:=Real.log_le_sub_one_of_pos (inv_pos.mpr h1v_pos)
   rw [Real.log_inv] at h
   have:(1-v)⁻¹ ≤ 2:=by rw [inv_le_comm₀ h1v_pos (by norm_num:(0:ℝ) < 2)];linarith [hv.2]
   linarith
  have hre : |(s-1).re| ≤ B:=le_trans (abs_re_le_norm _) hsB
  rw [Real.rpow_def_of_pos h1v_pos]
  apply exp_le_exp.mpr
  have habs_log : |Real.log (1-v)| ≤ 1:=by rw [abs_le];constructor <;> linarith
  calc
   Real.log (1-v)*(s-1).re ≤ |Real.log (1-v)*(s-1).re|:=le_abs_self _
   _=|Real.log (1-v)| * |(s-1).re|:=abs_mul _ _
   _ ≤ 1*B:=by gcongr
   _=B:=one_mul _
 have hdiff_bound:∀ s∈Metric.ball s₀ δ,∀ u∈S,∀ v∈Ioc (0:ℝ) (1/2),
   u^(2*s.re-3)*(1+|Real.log u|) *
    ‖((1-v:ℝ):ℂ)^(s-1)*(H u v:ℂ)-(H u 0:ℂ)‖ ≤
   (2*B*Real.exp B+1)*domU u*v:=by
  intro s hs u hu v hv
  have hs1:s∈Metric.ball s₀ δ₁:=Metric.ball_subset_ball hδ_le1 hs
  have hsB:=hsB_fn s hs
  have hv_icc:v∈Icc (0:ℝ) (1/2):=⟨hv.1.le,hv.2⟩
  have hsplit:((1-v:ℝ):ℂ)^(s-1)*(H u v:ℂ)-(H u 0:ℂ) =
    (((1-v:ℝ):ℂ)^(s-1)-1)*(H u v:ℂ)+((H u v-H u 0:ℝ):ℂ):=by
   push_cast;ring
  rw [hsplit]
  have h1:=d10 hv.1.le hv.2 hsB
  have hM:=hboundM s hs1 u hu v hv_icc
  have hL:=hboundL s hs1 u hu v hv_icc
  have hnn_u:0 ≤ u^(2*s.re-3)*(1+|Real.log u|) :=
   mul_nonneg (rpow_nonneg (hS_pos u hu).le _) (by positivity)
  have htri : ‖(((1-v:ℝ):ℂ)^(s-1)-1)*(H u v:ℂ)+((H u v-H u 0:ℝ):ℂ)‖ ≤
    (2*B*Real.exp B*v)*|H u v|+|H u v-H u 0|:=by
   calc
    _ ≤ ‖(((1-v:ℝ):ℂ)^(s-1)-1)*(H u v:ℂ)‖+‖((H u v-H u 0:ℝ):ℂ)‖ :=
      norm_add_le _ _
    _=‖((1-v:ℝ):ℂ)^(s-1)-1‖*|H u v|+|H u v-H u 0|:=by rw [norm_mul,norm_real,norm_real,norm_eq_abs,norm_eq_abs]
    _ ≤ (2*B*Real.exp B*v)*|H u v|+|H u v-H u 0|:=by gcongr
  have hnn_v:0 ≤ 2*B*Real.exp B*v:=by have:=hv.1.le;positivity
  calc
   u^(2*s.re-3)*(1+|Real.log u|) *
     ‖(((1-v:ℝ):ℂ)^(s-1)-1)*(H u v:ℂ)+((H u v-H u 0:ℝ):ℂ)‖
    ≤ u^(2*s.re-3)*(1+|Real.log u|)*((2*B*Real.exp B*v)*|H u v|+|H u v-H u 0|):=by
     gcongr
   _=(2*B*Real.exp B*v)*(u^(2*s.re-3)*(1+|Real.log u|)*|H u v|) +
     u^(2*s.re-3)*(1+|Real.log u|)*|H u v-H u 0|:=by ring
   _ ≤ (2*B*Real.exp B*v)*domU u+domU u*v:=by gcongr
   _=(2*B*Real.exp B+1)*domU u*v:=by ring
 have hmeasF:∀ s:ℂ,AEStronglyMeasurable (F s) ((volume.prod volume).restrict (S ×ˢ Ioc 0 (1/2))):=by
  intro s
  refine Measurable.aestronglyMeasurable ?_
  refine Measurable.mul (Measurable.mul ?_ ?_) (Measurable.sub (Measurable.mul ?_ ?_) ?_)
  · exact (measurable_ofReal.comp measurable_fst).pow_const _
  · exact (measurable_ofReal.comp measurable_snd).pow_const _
  · exact (measurable_ofReal.comp (measurable_const.sub measurable_snd)).pow_const _
  · exact measurable_ofReal.comp hH_meas
  · exact measurable_ofReal.comp (hH0_meas.comp measurable_fst)
 have hderiv:HasDerivAt (d47 S H)
   (∫ p in S ×ˢ Ioc (0:ℝ) (1/2),F' s₀ p) s₀:=by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (bound:=fun p:ℝ × ℝ=>K*(domU p.1*(p.2^α*(1+|Real.log p.2|))))
   (Metric.ball_mem_nhds s₀ hδ) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall hmeasF
  ·
   refine hdomProd.mono' (hmeasF s₀) ?_
   filter_upwards [ae_restrict_mem (hS_meas.prod measurableSet_Ioc)] with p hp
   have hu0:=hS_pos p.1 hp.1
   have hv0:0 < p.2:=hp.2.1
   have hv1:p.2 ≤ 1:=by linarith [hp.2.2]
   have hs0_mem:s₀∈Metric.ball s₀ δ:=Metric.mem_ball_self hδ
   rw [norm_mul,norm_mul,d27 hu0,d27 hv0]
   have hre:(2*s₀-3).re=2*s₀.re-3:=by simp
   rw [hre]
   have h1u:1 ≤ 1+|Real.log p.1|:=by linarith [abs_nonneg (Real.log p.1)]
   have h1v:1 ≤ 1+|Real.log p.2|:=by linarith [abs_nonneg (Real.log p.2)]
   have hdb:=hdiff_bound s₀ hs0_mem p.1 hp.1 p.2 hp.2
   have hnn1:0 ≤ p.1^(2*s₀.re-3):=rpow_nonneg hu0.le _
   have hv_pow:p.2^(s₀-1).re*p.2 ≤ p.2^α:=by
    have:p.2^(s₀-1).re*p.2=p.2^s₀.re:=by rw [sub_re,one_re,← rpow_add_one hv0.ne'];ring_nf
    rw [this];exact rpow_le_rpow_of_exponent_ge hv0 hv1 (hre_ge s₀ hs0_mem)
   have hstep1:p.1^(2*s₀.re-3)*‖((1-p.2:ℝ):ℂ)^(s₀-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)‖ ≤
     (2*B*Real.exp B+1)*domU p.1*p.2:=by
    have hnn2:0 ≤ ‖((1-p.2:ℝ):ℂ)^(s₀-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)‖:=norm_nonneg _
    calc
     p.1^(2*s₀.re-3)*‖((1-p.2:ℝ):ℂ)^(s₀-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)‖
      = p.1^(2*s₀.re-3)*1*‖((1-p.2:ℝ):ℂ)^(s₀-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)‖:=by ring
     _ ≤ p.1^(2*s₀.re-3)*(1+|Real.log p.1|)*‖((1-p.2:ℝ):ℂ)^(s₀-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)‖:=by gcongr
     _ ≤ (2*B*Real.exp B+1)*domU p.1*p.2:=hdb
   have hK_ge:2*B*Real.exp B+1 ≤ K:=by
    dsimp [K];have:=(exp_pos B).le;nlinarith
   have hdu_nn:=hdomU_nn p.1 hp.1
   have hvα_nn:0 ≤ p.2^α:=rpow_nonneg hv0.le _
   calc
    p.1^(2*s₀.re-3)*p.2^(s₀-1).re *
      ‖((1-p.2:ℝ):ℂ)^(s₀-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)‖
     = p.2^(s₀-1).re*(p.1^(2*s₀.re-3) *
      ‖((1-p.2:ℝ):ℂ)^(s₀-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)‖):=by ring
    _ ≤ p.2^(s₀-1).re*((2*B*Real.exp B+1)*domU p.1*p.2):=by gcongr
    _=(2*B*Real.exp B+1)*(domU p.1*(p.2^(s₀-1).re*p.2)):=by ring
    _ ≤ K*(domU p.1*(p.2^α*(1+|Real.log p.2|))):=by
      have hle1:p.2^(s₀-1).re*p.2 ≤ p.2^α*(1+|Real.log p.2|):=by nlinarith
      have hle2:domU p.1*(p.2^(s₀-1).re*p.2) ≤ domU p.1*(p.2^α*(1+|Real.log p.2|)):=by gcongr
      have hnn3:0 ≤ domU p.1*(p.2^α*(1+|Real.log p.2|)):=by positivity
      have hnn4:0 ≤ domU p.1*(p.2^(s₀-1).re*p.2):=by positivity
      nlinarith
  ·
   refine Measurable.aestronglyMeasurable ?_
   refine Measurable.add ?_ ?_
   ·
    refine Measurable.mul (Measurable.add ?_ ?_) (Measurable.sub (Measurable.mul ?_ ?_) ?_)
    ·
     exact (Measurable.mul ((measurable_ofReal.comp measurable_fst).pow_const _)
      (measurable_const.mul (measurable_ofReal.comp (Real.measurable_log.comp measurable_fst)))).mul
      ((measurable_ofReal.comp measurable_snd).pow_const _)
    ·
     exact ((measurable_ofReal.comp measurable_fst).pow_const _).mul
      (((measurable_ofReal.comp measurable_snd).pow_const _).mul
       (measurable_ofReal.comp (Real.measurable_log.comp measurable_snd)))
    · exact (measurable_ofReal.comp (measurable_const.sub measurable_snd)).pow_const _
    · exact measurable_ofReal.comp hH_meas
    · exact measurable_ofReal.comp (hH0_meas.comp measurable_fst)
   ·
    exact (((measurable_ofReal.comp measurable_fst).pow_const _).mul
     ((measurable_ofReal.comp measurable_snd).pow_const _)).mul
     ((((measurable_ofReal.comp (measurable_const.sub measurable_snd)).pow_const _).mul
      (measurable_ofReal.comp (Real.measurable_log.comp (measurable_const.sub measurable_snd)))).mul
      (measurable_ofReal.comp hH_meas))
  ·
   filter_upwards [ae_restrict_mem (hS_meas.prod measurableSet_Ioc)] with p hp s hs
   have hu0:=hS_pos p.1 hp.1
   have hv0:0 < p.2:=hp.2.1
   have hv1:p.2 ≤ 1:=by linarith [hp.2.2]
   have h1v_pos:0 < 1-p.2:=by linarith [hp.2.2]
   have hre:(2*s-3).re=2*s.re-3:=by simp
   have hdu_nn:=hdomU_nn p.1 hp.1
   have hvα_nn:0 ≤ p.2^α:=rpow_nonneg hv0.le _
   have hv_pow:p.2^(s-1).re*p.2 ≤ p.2^α:=by
    have:p.2^(s-1).re*p.2=p.2^s.re:=by rw [sub_re,one_re,← rpow_add_one hv0.ne'];ring_nf
    rw [this];exact rpow_le_rpow_of_exponent_ge hv0 hv1 (hre_ge s hs)
   have hlog1v : |Real.log (1-p.2)| ≤ 2*p.2:=by
    have hneg:Real.log (1-p.2) ≤ 0:=Real.log_nonpos h1v_pos.le (by linarith [hp.2.1])
    rw [abs_of_nonpos hneg]
    have h:=Real.log_le_sub_one_of_pos (inv_pos.mpr h1v_pos)
    rw [Real.log_inv] at h
    have hinv:(1-p.2)⁻¹-1=p.2/(1-p.2):=by field_simp [h1v_pos.ne'];ring
    have hdiv:p.2/(1-p.2) ≤ 2*p.2:=by rw [div_le_iff₀ h1v_pos];nlinarith [hp.2.2]
    linarith
   have hdb:=hdiff_bound s hs p.1 hp.1 p.2 hp.2
   set D:=((1-p.2:ℝ):ℂ)^(s-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)
   have ht1 : ‖(p.1:ℂ)^(2*s-3)*(2*(Real.log p.1:ℂ))*(p.2:ℂ)^(s-1)*D‖ ≤
     2*(2*B*Real.exp B+1)*domU p.1*p.2^α:=by
    rw [norm_mul,norm_mul,norm_mul,norm_mul,d27 hu0,d27 hv0,
      norm_real,norm_eq_abs,hre]
    have h2n : ‖(2:ℂ)‖=2:=by norm_num
    rw [h2n]
    have hstep:p.1^(2*s.re-3)*|Real.log p.1| * ‖D‖ ≤
      (2*B*Real.exp B+1)*domU p.1*p.2:=by
     have hnn:0 ≤ p.1^(2*s.re-3)*‖D‖:=mul_nonneg (rpow_nonneg hu0.le _) (norm_nonneg _)
     nlinarith [abs_nonneg (Real.log p.1)]
    calc
     p.1^(2*s.re-3)*(2*|Real.log p.1|)*p.2^(s-1).re*‖D‖
      = 2*p.2^(s-1).re*(p.1^(2*s.re-3)*|Real.log p.1| * ‖D‖):=by ring
     _ ≤ 2*p.2^(s-1).re*((2*B*Real.exp B+1)*domU p.1*p.2):=by gcongr
     _=2*(2*B*Real.exp B+1)*domU p.1*(p.2^(s-1).re*p.2):=by ring
     _ ≤ 2*(2*B*Real.exp B+1)*domU p.1*p.2^α:=by gcongr
   have ht2 : ‖(p.1:ℂ)^(2*s-3)*((p.2:ℂ)^(s-1)*(Real.log p.2:ℂ))*D‖ ≤
     (2*B*Real.exp B+1)*domU p.1*(p.2^α*|Real.log p.2|):=by
    rw [norm_mul,norm_mul,norm_mul,d27 hu0,d27 hv0,
      norm_real,norm_eq_abs,hre]
    have hstep:p.1^(2*s.re-3)*‖D‖ ≤ (2*B*Real.exp B+1)*domU p.1*p.2:=by
     have hnn:0 ≤ p.1^(2*s.re-3)*‖D‖:=mul_nonneg (rpow_nonneg hu0.le _) (norm_nonneg _)
     nlinarith [abs_nonneg (Real.log p.1)]
    calc
     p.1^(2*s.re-3)*(p.2^(s-1).re*|Real.log p.2|)*‖D‖
      = p.2^(s-1).re*|Real.log p.2| * (p.1^(2*s.re-3)*‖D‖):=by ring
     _ ≤ p.2^(s-1).re*|Real.log p.2| * ((2*B*Real.exp B+1)*domU p.1*p.2):=by gcongr
     _=(2*B*Real.exp B+1)*domU p.1*((p.2^(s-1).re*p.2)*|Real.log p.2|):=by ring
     _ ≤ (2*B*Real.exp B+1)*domU p.1*(p.2^α*|Real.log p.2|):=by gcongr
   have ht3 : ‖(p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1) *
     (((1-p.2:ℝ):ℂ)^(s-1)*(Real.log (1-p.2):ℂ)*(H p.1 p.2:ℂ))‖ ≤
     2*Real.exp B*domU p.1*p.2^α:=by
    rw [norm_mul,norm_mul,norm_mul,norm_mul,d27 hu0,d27 hv0,
      norm_real,norm_real,norm_eq_abs,norm_eq_abs,hre]
    have h1vc:=h1v_cpow_le s hs p.2 hp.2
    have hM:=hboundM s (Metric.ball_subset_ball hδ_le1 hs) p.1 hp.1 p.2 ⟨hp.2.1.le,hp.2.2⟩
    have hstep:p.1^(2*s.re-3)*|H p.1 p.2| ≤ domU p.1:=by
     have hnn:0 ≤ p.1^(2*s.re-3)*|H p.1 p.2|:=mul_nonneg (rpow_nonneg hu0.le _) (abs_nonneg _)
     nlinarith [abs_nonneg (Real.log p.1)]
    calc
     p.1^(2*s.re-3)*p.2^(s-1).re *
       (‖((1-p.2:ℝ):ℂ)^(s-1)‖*|Real.log (1-p.2)| * |H p.1 p.2|)
      = ‖((1-p.2:ℝ):ℂ)^(s-1)‖*|Real.log (1-p.2)| * p.2^(s-1).re *
       (p.1^(2*s.re-3)*|H p.1 p.2|):=by ring
     _ ≤ Real.exp B*(2*p.2)*p.2^(s-1).re*domU p.1:=by gcongr
     _=2*Real.exp B*domU p.1*(p.2^(s-1).re*p.2):=by ring
     _ ≤ 2*Real.exp B*domU p.1*p.2^α:=by gcongr
   have hsplitF':F' s p =
     ((p.1:ℂ)^(2*s-3)*(2*(Real.log p.1:ℂ))*(p.2:ℂ)^(s-1)*D +
     (p.1:ℂ)^(2*s-3)*((p.2:ℂ)^(s-1)*(Real.log p.2:ℂ))*D) +
     (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1) *
      (((1-p.2:ℝ):ℂ)^(s-1)*(Real.log (1-p.2):ℂ)*(H p.1 p.2:ℂ)):=by
    dsimp [F',D];ring
   rw [hsplitF']
   have htri : ‖((p.1:ℂ)^(2*s-3)*(2*(Real.log p.1:ℂ))*(p.2:ℂ)^(s-1)*D +
     (p.1:ℂ)^(2*s-3)*((p.2:ℂ)^(s-1)*(Real.log p.2:ℂ))*D) +
     (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1) *
      (((1-p.2:ℝ):ℂ)^(s-1)*(Real.log (1-p.2):ℂ)*(H p.1 p.2:ℂ))‖ ≤
     2*(2*B*Real.exp B+1)*domU p.1*p.2^α +
     (2*B*Real.exp B+1)*domU p.1*(p.2^α*|Real.log p.2|) +
     2*Real.exp B*domU p.1*p.2^α:=by
    have h1:=norm_add_le
     ((p.1:ℂ)^(2*s-3)*(2*(Real.log p.1:ℂ))*(p.2:ℂ)^(s-1)*D +
     (p.1:ℂ)^(2*s-3)*((p.2:ℂ)^(s-1)*(Real.log p.2:ℂ))*D)
     ((p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1) *
      (((1-p.2:ℝ):ℂ)^(s-1)*(Real.log (1-p.2):ℂ)*(H p.1 p.2:ℂ)))
    have h2:=norm_add_le
     ((p.1:ℂ)^(2*s-3)*(2*(Real.log p.1:ℂ))*(p.2:ℂ)^(s-1)*D)
     ((p.1:ℂ)^(2*s-3)*((p.2:ℂ)^(s-1)*(Real.log p.2:ℂ))*D)
    linarith
   have hnnA:0 ≤ domU p.1*p.2^α:=mul_nonneg hdu_nn hvα_nn
   have hnnB:0 ≤ domU p.1*(p.2^α*|Real.log p.2|):=mul_nonneg hdu_nn (mul_nonneg hvα_nn (abs_nonneg _))
   have hnnE:0 ≤ Real.exp B:=(exp_pos B).le
   have hnnC:0 ≤ 2*B*Real.exp B+1:=by positivity
   calc
    _ ≤ 2*(2*B*Real.exp B+1)*domU p.1*p.2^α +
       (2*B*Real.exp B+1)*domU p.1*(p.2^α*|Real.log p.2|) +
       2*Real.exp B*domU p.1*p.2^α:=htri
    _ ≤ K*(domU p.1*(p.2^α*(1+|Real.log p.2|))):=by
      dsimp [K]
      nlinarith
  · exact hdomProd
  ·
   filter_upwards [ae_restrict_mem (hS_meas.prod measurableSet_Ioc)] with p hp s _
   have hu0:=hS_pos p.1 hp.1
   have hv0:0 < p.2:=hp.2.1
   have h1v_pos:0 < 1-p.2:=by linarith [hp.2.2]
   have hd1:=d8 hu0 s
   have hd2:=d13 hv0 s
   have hd3:=((d13 h1v_pos s).mul_const (H p.1 p.2:ℂ)).sub_const (H p.1 0:ℂ)
   exact (hd1.fun_mul hd2).fun_mul hd3
 exact hderiv.differentiableAt.differentiableWithinAt
lemma d15 {S:Set ℝ} {H:ℝ->ℝ->ℝ}
  (hS_meas:MeasurableSet S) (hS_pos:∀ u∈S,0 < u)
  (hH_meas:Measurable (Function.uncurry H))
  (hH0_meas:Measurable (fun u=>H u 0))
  (hH1_meas:Measurable (fun u=>H u 1))
  (hdom_ex:∀ s₀:ℂ,-1/4 < s₀.re->∃ δ > 0,∃ domU:ℝ->ℝ,
   IntegrableOn domU S volume ∧
   (∀ u∈S,0 ≤ domU u) ∧
   (∀ s∈Metric.ball s₀ δ,∀ u∈S,∀ v∈Icc (0:ℝ) 1,
    u^(2*s.re-3)*(1+|Real.log u|)*|H u v| ≤ domU u) ∧
   (∀ s∈Metric.ball s₀ δ,∀ u∈S,∀ v∈Icc (0:ℝ) (1/2),
    u^(2*s.re-3)*(1+|Real.log u|)*|H u v-H u 0| ≤ domU u*v) ∧
   (∀ s∈Metric.ball s₀ δ,∀ u∈S,∀ v∈Icc (0:ℝ) (1/2),
    u^(2*s.re-3)*(1+|Real.log u|)*|H u (1-v)-H u 1| ≤ domU u*v)) :
  DifferentiableOn ℂ (d61 S H) {s:ℂ | -1/4 < s.re}:=by
 have he0:DifferentiableOn ℂ (d60 S (fun u=>H u 0)) {s:ℂ | -1/4 < s.re} :=
  d14 hS_meas hS_pos hH0_meas fun s₀ hs₀=>by
   obtain ⟨δ,hδ,domU,hdomU,_,hM,_,_⟩:=hdom_ex s₀ hs₀
   exact ⟨δ,hδ,domU,hdomU,fun s hs u hu=>hM s hs u hu 0 ⟨le_rfl,zero_le_one⟩⟩
 have he1:DifferentiableOn ℂ (d60 S (fun u=>H u 1)) {s:ℂ | -1/4 < s.re} :=
  d14 hS_meas hS_pos hH1_meas fun s₀ hs₀=>by
   obtain ⟨δ,hδ,domU,hdomU,_,hM,_,_⟩:=hdom_ex s₀ hs₀
   exact ⟨δ,hδ,domU,hdomU,fun s hs u hu=>hM s hs u hu 1 ⟨zero_le_one,le_rfl⟩⟩
 have hh0:DifferentiableOn ℂ (d47 S H) {s:ℂ | -1/4 < s.re} :=
  d5 hS_meas hS_pos hH_meas hH0_meas fun s₀ hs₀=>by
   obtain ⟨δ,hδ,domU,hdomU,hnn,hM,hL0,_⟩:=hdom_ex s₀ hs₀
   exact ⟨δ,hδ,domU,hdomU,hnn,
    fun s hs u hu v hv=>hM s hs u hu v ⟨hv.1,by linarith [hv.2]⟩,hL0⟩
 have hh1:DifferentiableOn ℂ (d47 S (fun u v=>H u (1-v))) {s:ℂ | -1/4 < s.re} :=
  d5 hS_meas hS_pos
   (hH_meas.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd)))
   (by simpa using hH1_meas) fun s₀ hs₀=>by
   obtain ⟨δ,hδ,domU,hdomU,hnn,hM,_,hL1⟩:=hdom_ex s₀ hs₀
   exact ⟨δ,hδ,domU,hdomU,hnn,
    fun s hs u hu v hv=>hM s hs u hu (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩,
    fun s hs u hu v hv=>by simpa using hL1 s hs u hu v hv⟩
 have hpow:DifferentiableOn ℂ (fun s:ℂ=>((1/2:ℝ):ℂ)^s) {s:ℂ | -1/4 < s.re} :=
  fun s _=>((hasDerivAt_id s).const_cpow (Or.inl (by norm_num))).differentiableAt.differentiableWithinAt
 exact ((hpow.mul (he0.add he1)).add (differentiableOn_id.mul hh0)).add (differentiableOn_id.mul hh1)
end ShintaniCone
namespace ShintaniCone
lemma d24 {S:Set ℝ} {H:ℝ->ℝ->ℝ} {domU:ℝ->ℝ} {s:ℂ}
  (hS_meas:MeasurableSet S) (hS_pos:∀ u∈S,0 < u)
  (hH_meas:Measurable (Function.uncurry H))
  (hdomU:IntegrableOn domU S volume)
  (hs:0 < s.re)
  (hbound:∀ u∈S,∀ v∈Icc (0:ℝ) 1,u^(2*s.re-3)*|H u v| ≤ domU u) :
  d61 S H s =
   s*∫ p in S ×ˢ Ioc (0:ℝ) 1,
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(H p.1 p.2:ℂ):=by
 have hs0:s≠0:=fun h=>by rw [h,zero_re] at hs;exact lt_irrefl _ hs
 have hint_half:∀ (F:ℝ->ℝ->ℝ),Measurable (Function.uncurry F) →
   (∀ u∈S,∀ v∈Icc (0:ℝ) (1/2),u^(2*s.re-3)*|F u v| ≤ domU u) →
   IntegrableOn (fun p:ℝ × ℝ =>
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(F p.1 p.2:ℂ))
    (S ×ˢ Ioc 0 (1/2)) (volume.prod volume):=by
  intro F hFm hFb
  have hpowV:IntegrableOn (fun v:ℝ=>(2:ℝ)^|s.re-1| * v^(s.re-1))
    (Ioc 0 (1/2)) volume :=
   ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-1))).const_mul _
  have hprod:IntegrableOn (fun p:ℝ × ℝ=>domU p.1*((2:ℝ)^|s.re-1| * p.2^(s.re-1)))
    (S ×ˢ Ioc 0 (1/2)) (volume.prod volume):=by
   rw [IntegrableOn,← Measure.prod_restrict]
   exact hdomU.mul_prod hpowV
  refine hprod.mono' ?_ ?_
  ·
   refine Measurable.aestronglyMeasurable ?_
   exact ((((measurable_ofReal.comp measurable_fst).pow_const _).mul
    ((measurable_ofReal.comp measurable_snd).pow_const _)).mul
    ((measurable_ofReal.comp (measurable_const.sub measurable_snd)).pow_const _)).mul
    (measurable_ofReal.comp hFm)
  ·
   filter_upwards [ae_restrict_mem (hS_meas.prod measurableSet_Ioc)] with p hp
   have hu0:=hS_pos p.1 hp.1
   have hv0:0 < p.2:=hp.2.1
   have h1v0:0 < 1-p.2:=by linarith [hp.2.2]
   have hre2:(2*s-3).re=2*s.re-3:=by simp
   have hre1:(s-1).re=s.re-1:=by simp
   rw [norm_mul,norm_mul,norm_mul,d27 hu0,d27 hv0,
     d27 h1v0,norm_real,norm_eq_abs,hre2,hre1]
   have h1v_le:(1-p.2)^(s.re-1) ≤ (2:ℝ)^|s.re-1|:=by
    by_cases hsign:0 ≤ s.re-1
    ·
     rw [abs_of_nonneg hsign]
     calc
      (1-p.2)^(s.re-1) ≤ 1^(s.re-1) :=
        rpow_le_rpow h1v0.le (by linarith [hp.2.1]) hsign
      _=1:=Real.one_rpow _
      _ ≤ 2^(s.re-1):=Real.one_le_rpow (by norm_num) hsign
    ·
     push Not at hsign
     rw [abs_of_neg hsign]
     have h1:(1-p.2)^(s.re-1)=((1-p.2)⁻¹)^(-(s.re-1)):=by rw [Real.inv_rpow h1v0.le,← rpow_neg h1v0.le,neg_neg]
     rw [h1]
     have hinv:(1-p.2)⁻¹ ≤ 2:=by rw [inv_le_comm₀ h1v0 (by norm_num:(0:ℝ) < 2)];linarith [hp.2.2]
     exact rpow_le_rpow (inv_nonneg.mpr h1v0.le) hinv (by linarith)
   have hFu:=hFb p.1 hp.1 p.2 ⟨hp.2.1.le,hp.2.2⟩
   calc
    p.1^(2*s.re-3)*p.2^(s.re-1)*(1-p.2)^(s.re-1)*|F p.1 p.2|
     = (p.1^(2*s.re-3)*|F p.1 p.2|)*((1-p.2)^(s.re-1)*p.2^(s.re-1)):=by ring
    _ ≤ domU p.1*((2:ℝ)^|s.re-1| * p.2^(s.re-1)):=by
      have hnn:0 ≤ p.1^(2*s.re-3)*|F p.1 p.2| :=
       mul_nonneg (rpow_nonneg hu0.le _) (abs_nonneg _)
      have hdu:0 ≤ domU p.1:=le_trans hnn hFu
      have hnn2:0 ≤ (1-p.2)^(s.re-1)*p.2^(s.re-1) :=
       mul_nonneg (rpow_nonneg h1v0.le _) (rpow_nonneg hv0.le _)
      gcongr
 have hint_edge:∀ (h:ℝ->ℝ),Measurable h->(∀ u∈S,u^(2*s.re-3)*|h u| ≤ domU u) →
   IntegrableOn (fun p:ℝ × ℝ=>(p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*(h p.1:ℂ))
    (S ×ˢ Ioc 0 (1/2)) (volume.prod volume):=by
  intro h hm hb
  have hpowV:IntegrableOn (fun v:ℝ=>v^(s.re-1)) (Ioc 0 (1/2)) volume :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-1))
  have hprod:IntegrableOn (fun p:ℝ × ℝ=>domU p.1*p.2^(s.re-1))
    (S ×ˢ Ioc 0 (1/2)) (volume.prod volume):=by
   rw [IntegrableOn,← Measure.prod_restrict]
   exact hdomU.mul_prod hpowV
  refine hprod.mono' ?_ ?_
  ·
   exact Measurable.aestronglyMeasurable
    ((((measurable_ofReal.comp measurable_fst).pow_const _).mul
     ((measurable_ofReal.comp measurable_snd).pow_const _)).mul
     (measurable_ofReal.comp (hm.comp measurable_fst)))
  ·
   filter_upwards [ae_restrict_mem (hS_meas.prod measurableSet_Ioc)] with p hp
   have hu0:=hS_pos p.1 hp.1
   have hv0:0 < p.2:=hp.2.1
   have hre2:(2*s-3).re=2*s.re-3:=by simp
   have hre1:(s-1).re=s.re-1:=by simp
   rw [norm_mul,norm_mul,d27 hu0,d27 hv0,
     norm_real,norm_eq_abs,hre2,hre1]
   calc
    p.1^(2*s.re-3)*p.2^(s.re-1)*|h p.1|
     = (p.1^(2*s.re-3)*|h p.1|)*p.2^(s.re-1):=by ring
    _ ≤ domU p.1*p.2^(s.re-1):=by gcongr;exact hb p.1 hp.1
 have hhalf_eq:∀ (F:ℝ->ℝ->ℝ),Measurable (Function.uncurry F) →
   (∀ u∈S,∀ v∈Icc (0:ℝ) (1/2),u^(2*s.re-3)*|F u v| ≤ domU u) →
   ((1/2:ℝ):ℂ)^s*d60 S (fun u=>F u 0) s+s*d47 S F s =
   s*∫ p in S ×ˢ Ioc (0:ℝ) (1/2),
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(F p.1 p.2:ℂ):=by
  intro F hFm hFb
  have hF0m:Measurable (fun u=>F u 0):=hFm.comp (measurable_id.prodMk measurable_const)
  have h1:=hint_half F hFm hFb
  have h2:=hint_edge (fun u=>F u 0) hF0m (fun u hu=>hFb u hu 0 ⟨le_rfl,by norm_num⟩)
  have hsplit:d47 S F s =
    (∫ p in S ×ˢ Ioc (0:ℝ) (1/2),
     (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(F p.1 p.2:ℂ)) -
    (∫ p in S ×ˢ Ioc (0:ℝ) (1/2),
     (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*(F p.1 0:ℂ)):=by
   unfold d47
   rw [Measure.volume_eq_prod] at *
   rw [← integral_sub h1 h2]
   refine setIntegral_congr_fun (hS_meas.prod measurableSet_Ioc) fun p _=>by ring
  have hprod_eval:(∫ p in S ×ˢ Ioc (0:ℝ) (1/2),
     (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*(F p.1 0:ℂ)) =
    d60 S (fun u=>F u 0) s*(((1/2:ℝ):ℂ)^s/s):=by
   rw [Measure.volume_eq_prod,← Measure.prod_restrict]
   have hrew:(fun p:ℝ × ℝ=>(p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*(F p.1 0:ℂ)) =
     fun p:ℝ × ℝ=>((p.1:ℂ)^(2*s-3)*(F p.1 0:ℂ))*(p.2:ℂ)^(s-1):=by
    funext p;ring
   rw [hrew,integral_prod_mul (f:=fun u:ℝ=>(u:ℂ)^(2*s-3)*(F u 0:ℂ))
     (g:=fun v:ℝ=>(v:ℂ)^(s-1)),d18 (by norm_num) hs]
   rfl
  rw [hsplit,hprod_eval]
  field_simp [hs0]
  ring
 have heq1:=hhalf_eq H hH_meas (fun u hu v hv=>hbound u hu v ⟨hv.1,by linarith [hv.2]⟩)
 have hH_swap_meas:Measurable (Function.uncurry fun u v=>H u (1-v)) :=
  hH_meas.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
 have heq2:=hhalf_eq (fun u v=>H u (1-v)) hH_swap_meas
  (fun u hu v hv=>hbound u hu (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩)
 simp only [sub_zero] at heq2
 let gInt:ℝ × ℝ->ℂ:=fun p =>
  (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(H p.1 p.2:ℂ)
 have hmp_prod:MeasurePreserving (fun p:ℝ × ℝ=>(p.1,1-p.2))
   (volume.prod volume) (volume.prod volume) :=
  (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume (1:ℝ))
 have hemb_prod:MeasurableEmbedding (fun p:ℝ × ℝ=>(p.1,1-p.2)) :=
  (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.subLeft (1:ℝ)) |>.measurableEmbedding
 have hpre_prod:(fun p:ℝ × ℝ=>(p.1,1-p.2)) ⁻¹' (S ×ˢ Ioc (1/2:ℝ) 1)=S ×ˢ Ico (0:ℝ) (1/2):=by
  ext ⟨u,v⟩;simp only [mem_preimage,mem_prod,mem_Ioc,mem_Ico]
  constructor <;> rintro ⟨hu,hv1,hv2⟩ <;> exact ⟨hu,by linarith,by linarith⟩
 have hres_eq:(volume.prod volume).restrict (S ×ˢ Ico (0:ℝ) (1/2)) =
   (volume.prod volume).restrict (S ×ˢ Ioc (0:ℝ) (1/2)):=by
  rw [← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_congr_set Ico_ae_eq_Ioc]
 have hswap2D:(∫ p in S ×ˢ Ioc (0:ℝ) (1/2),
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(H p.1 (1-p.2):ℂ)) =
   ∫ p in S ×ˢ Ioc (1/2:ℝ) 1,gInt p:=by
  have hcomp:=hmp_prod.setIntegral_preimage_emb hemb_prod gInt (S ×ˢ Ioc (1/2:ℝ) 1)
  rw [hpre_prod,hres_eq] at hcomp
  rw [Measure.volume_eq_prod,← hcomp]
  refine setIntegral_congr_fun (hS_meas.prod measurableSet_Ioc) fun ⟨u,v⟩ _=>?_
  simp only [Function.comp_apply,gInt]
  have:(1-(1-v):ℝ)=v:=by ring
  rw [this];ring
 have hint_right:IntegrableOn gInt (S ×ˢ Ioc (1/2:ℝ) 1) (volume.prod volume):=by
  have hcomp_int:=(hmp_prod.integrableOn_comp_preimage hemb_prod (f:=gInt)
   (s:=S ×ˢ Ioc (1/2:ℝ) 1))
  rw [hpre_prod,IntegrableOn,hres_eq] at hcomp_int
  refine hcomp_int.mp ?_
  have h2int:=hint_half (fun u v=>H u (1-v)) hH_swap_meas
   (fun u hu v hv=>hbound u hu (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩)
  refine h2int.congr_fun (fun ⟨u,v⟩ _=>?_) (hS_meas.prod measurableSet_Ioc)
  simp only [Function.comp_apply,gInt]
  have:(1-(1-v):ℝ)=v:=by ring
  rw [this];ring
 have hint_left:IntegrableOn gInt (S ×ˢ Ioc (0:ℝ) (1/2)) (volume.prod volume) :=
  hint_half H hH_meas (fun u hu v hv=>hbound u hu v ⟨hv.1,by linarith [hv.2]⟩)
 have hunion2D:(∫ p in S ×ˢ Ioc (0:ℝ) (1/2),gInt p)+(∫ p in S ×ˢ Ioc (1/2:ℝ) 1,gInt p) =
   ∫ p in S ×ˢ Ioc (0:ℝ) 1,gInt p:=by
  have hdisj:Disjoint (S ×ˢ Ioc (0:ℝ) (1/2)) (S ×ˢ Ioc (1/2:ℝ) 1):=by
   rw [Set.disjoint_iff]
   rintro ⟨u,v⟩ ⟨⟨_,_,h1⟩,⟨_,h2,_⟩⟩;linarith
  have hun:(S ×ˢ Ioc (0:ℝ) (1/2)) ∪ (S ×ˢ Ioc (1/2:ℝ) 1)=S ×ˢ Ioc (0:ℝ) 1:=by rw [← Set.prod_union,Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
  rw [Measure.volume_eq_prod,← setIntegral_union hdisj (hS_meas.prod measurableSet_Ioc) hint_left hint_right,hun]
 simp only [d61]
 calc
  ((1/2:ℝ):ℂ)^s*(d60 S (fun u=>H u 0) s+d60 S (fun u=>H u 1) s) +
    s*d47 S H s+s*d47 S (fun u v=>H u (1-v)) s
   = (((1/2:ℝ):ℂ)^s*d60 S (fun u=>H u 0) s+s*d47 S H s) +
    (((1/2:ℝ):ℂ)^s*d60 S (fun u=>H u 1) s +
     s*d47 S (fun u v=>H u (1-v)) s):=by ring
  _=s*(∫ p in S ×ˢ Ioc (0:ℝ) (1/2),gInt p) +
    s*(∫ p in S ×ˢ Ioc (0:ℝ) (1/2),
     (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(H p.1 (1-p.2):ℂ)):=by
    rw [heq1,heq2]
  _=s*((∫ p in S ×ˢ Ioc (0:ℝ) (1/2),gInt p)+(∫ p in S ×ˢ Ioc (1/2:ℝ) 1,gInt p)):=by rw [hswap2D,← mul_add]
  _=s*∫ p in S ×ˢ Ioc (0:ℝ) 1,gInt p:=by rw [hunion2D]
end ShintaniCone
namespace ShintaniCone
def lam (η v:ℝ):ℝ:=η*v+η⁻¹*(1-v)
def d67 (η v:ℝ):ℝ:=(lam η v)⁻¹
def d68 (η x₁ x₂ v:ℝ):ℝ:=-B1 x₁*(lam η v)⁻¹-B1 x₂
def d69 (η x₁ x₂ v:ℝ):ℝ:=B2 x₁/2*(lam η v)⁻¹+B1 x₁*B1 x₂+B2 x₂/2*lam η v
def d70 (η x₁ x₂ u v:ℝ):ℝ :=
 (lam η v)⁻¹*phi x₁ u*phi x₂ (lam η v*u)
def d71 (η x₁ x₂ u v:ℝ):ℝ :=
 d67 η v+d68 η x₁ x₂ v*u+d69 η x₁ x₂ v*u^2
def d72 (η x₁ x₂ u v:ℝ):ℝ :=
 d70 η x₁ x₂ u v-d71 η x₁ x₂ u v
private lemma d57 {η v:ℝ} (hη:1 < η) (hv:v∈Icc (0:ℝ) 1) :
  η⁻¹ ≤ lam η v ∧ lam η v ≤ η:=by
 have hη0:0 < η:=by linarith
 have hinv_le:η⁻¹ ≤ η:=by
  have:η⁻¹ ≤ 1:=inv_le_one_of_one_le₀ hη.le
  linarith
 have hv0:=hv.1;have hv1:=hv.2
 simp only [lam]
 constructor <;> nlinarith
private lemma d64 {η v:ℝ} (hη:1 < η) (hv:v∈Icc (0:ℝ) 1):0 < lam η v :=
 lt_of_lt_of_le (inv_pos.mpr (by linarith)) (d57 hη hv).1
private lemma d32 {a b c:ℝ} (hc:0 < c) (ha:c ≤ a) (hb:c ≤ b) :
  |a⁻¹-b⁻¹| ≤ |a-b|/c^2:=by
 have ha0:0 < a:=lt_of_lt_of_le hc ha
 have hb0:0 < b:=lt_of_lt_of_le hc hb
 have heq:a⁻¹-b⁻¹=(b-a)/(a*b):=by field_simp [ha0.ne',hb0.ne']
 rw [heq,abs_div,abs_sub_comm,abs_of_pos (mul_pos ha0 hb0)]
 have hprod:c^2 ≤ a*b:=by rw [sq];exact mul_le_mul ha hb hc.le ha0.le
 exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hc) hprod
private lemma d43 {x w M:ℝ} (hx0:0 ≤ x) (hx1:x ≤ 1)
  (hw0:0 < w) (hwM:w ≤ M) :
  |phi x w| ≤ 1+M:=by
 have h1:=d28 hw0
 have hden:=d30 hw0.le
 have hexp:Real.exp (-x*w) ≤ 1:=Real.exp_le_one_iff.mpr (by nlinarith)
 simp only [phi,hw0.ne',↓reduceIte]
 rw [abs_of_nonneg (div_nonneg (mul_nonneg hw0.le (exp_pos _).le) h1.le)]
 have hnum:w*Real.exp (-x*w) ≤ w:=by nlinarith
 calc
  w*Real.exp (-x*w)/(1-Real.exp (-w))
   ≤ w/(w/(1+w)):=div_le_div₀ hw0.le hnum (div_pos hw0 (by linarith)) hden
  _=1+w:=by field_simp [hw0.ne']
  _ ≤ 1+M:=by linarith
set_option maxHeartbeats 600000 in
private lemma d48 {η x₁ x₂:ℝ} (hη:1 < η)
  (hx₁0:0 < x₁) (hx₁1:x₁ ≤ 1) (hx₂0:0 < x₂) (hx₂1:x₂ ≤ 1) :
  ∃ C:ℝ,0 ≤ C ∧
   (∀ u∈Ioc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,|d72 η x₁ x₂ u v| ≤ C*u^3) ∧
   (∀ u∈Ioc (0:ℝ) 1,∀ v₁∈Icc (0:ℝ) 1,∀ v₂∈Icc (0:ℝ) 1,
    |d72 η x₁ x₂ u v₁-d72 η x₁ x₂ u v₂| ≤ C*u^3*|v₁-v₂|):=by
 have hη0:0 < η:=by linarith
 let Q:ℝ->ℝ->ℝ:=fun x w=>1-B1 x*w+B2 x/2*w^2
 let g:ℝ->ℝ->ℝ:=fun u l =>
  d65 x₁ u*(l⁻¹-B1 x₂*u+B2 x₂/2*l*u^2+d65 x₂ (l*u)/l) +
  Q x₁ u*(d65 x₂ (l*u)/l) -
  (B1 x₁*B2 x₂/2*l+B2 x₁*B1 x₂/2)*u^3 +
  B2 x₁*B2 x₂/4*l*u^4
 have hH_eq:∀ u v,lam η v≠0->d72 η x₁ x₂ u v=g u (lam η v):=by
  intro u v hl
  have hphi1:phi x₁ u=Q x₁ u+d65 x₁ u:=by simp [Q,d65]
  have hphi2:phi x₂ (lam η v*u)=Q x₂ (lam η v*u)+d65 x₂ (lam η v*u):=by simp [Q,d65]
  simp only [d72,d70,d71,d67,d68,d69,g]
  rw [hphi1,hphi2];dsimp [Q];field_simp [hl];ring
 have hB1_1:=d58 hx₁0.le hx₁1
 have hB2_1:=d59 hx₁0.le hx₁1
 have hB1_2:=d58 hx₂0.le hx₂1
 have hB2_2:=d59 hx₂0.le hx₂1
 set M_R:ℝ:=η*(1+η)*(1+η+η^2)*η^3
 set M_dR:ℝ:=5*(1+η)^5*η^5+(1+η)*(1+η+η^2)*η^5
 have hMR_nn:0 ≤ M_R:=by positivity
 have hMdR_nn:0 ≤ M_dR:=by positivity
 have hR2_val:∀ u∈Ioc (0:ℝ) 1,∀ l∈Icc η⁻¹ η,|d65 x₂ (l*u)/l| ≤ M_R*u^3:=by
  intro u hu l hl
  have hu0:0 < u:=hu.1
  have hl0:0 < l:=lt_of_lt_of_le (inv_pos.mpr hη0) hl.1
  have hlu0:0 < l*u:=mul_pos hl0 hu0
  have hluM:l*u ≤ η:=by nlinarith [hl.2,hu.2]
  have hrb:=d55 hx₂0.le hx₂1 hlu0 hluM
  rw [abs_div,abs_of_pos hl0]
  have hinv:l⁻¹ ≤ η:=by rw [inv_le_comm₀ hl0 hη0];exact hl.1
  have hl3:l^3 ≤ η^3:=pow_le_pow_left₀ hl0.le hl.2 3
  have hu3:0 ≤ u^3:=by positivity
  calc
   |d65 x₂ (l*u)|/l
    ≤ ((1+η)*(1+η+η^2)*(l*u)^3)*l⁻¹:=by rw [div_eq_mul_inv];gcongr
   _=((1+η)*(1+η+η^2)*(l^3*u^3))*l⁻¹:=by rw [mul_pow]
   _ ≤ ((1+η)*(1+η+η^2)*(η^3*u^3))*η:=by
     have:0 ≤ (1+η)*(1+η+η^2)*(η^3*u^3):=by positivity
     gcongr
   _=M_R*u^3:=by dsimp [M_R];ring
 have hR2_deriv:∀ u∈Ioc (0:ℝ) 1,∀ l∈Icc η⁻¹ η,
   ∃ d:ℝ,HasDerivAt (fun t=>d65 x₂ (t*u)/t) d l ∧ |d| ≤ M_dR*u^3:=by
  intro u hu l hl
  have hu0:0 < u:=hu.1
  have hu3:0 ≤ u^3:=by positivity
  have hl0:0 < l:=lt_of_lt_of_le (inv_pos.mpr hη0) hl.1
  have hlu0:0 < l*u:=mul_pos hl0 hu0
  have hluM:l*u ≤ η:=by nlinarith [hl.2,hu.2]
  obtain ⟨dr,hdr,hdr_le⟩:=d12 hx₂0.le hx₂1 hlu0 hluM
  have hlin:HasDerivAt (fun t:ℝ=>t*u) u l:=by simpa using (hasDerivAt_id l).mul_const u
  have hcomp:HasDerivAt (fun t:ℝ=>d65 x₂ (t*u)) (dr*u) l:=by simpa [Function.comp_def] using HasDerivAt.comp l hdr hlin
  have hdiv:HasDerivAt (fun t:ℝ=>d65 x₂ (t*u)/t)
    ((dr*u*l-d65 x₂ (l*u)*1)/l^2) l:=by
   simpa using hcomp.fun_div (hasDerivAt_id l) hl0.ne'
  refine ⟨_,hdiv,?_⟩
  have hrb:=d55 hx₂0.le hx₂1 hlu0 hluM
  have hinv:l⁻¹ ≤ η:=by rw [inv_le_comm₀ hl0 hη0];exact hl.1
  have hinv2:(l^2)⁻¹ ≤ η^2:=by rw [← inv_pow];exact pow_le_pow_left₀ (inv_nonneg.mpr hl0.le) hinv 2
  have hl3:l^3 ≤ η^3:=pow_le_pow_left₀ hl0.le hl.2 3
  have htop : |dr*u*l-d65 x₂ (l*u)*1| ≤
    (5*(1+η)^5*η^3+(1+η)*(1+η+η^2)*η^3)*u^3:=by
   have ht:=abs_sub (dr*u*l) (d65 x₂ (l*u)*1)
   have ha : |dr*u*l| ≤ 5*(1+η)^5*η^3*u^3:=by
    rw [abs_mul,abs_mul,abs_of_pos hu0,abs_of_pos hl0]
    calc
     |dr| * u*l ≤ (5*(1+η)^5*(l*u)^2)*u*l:=by gcongr
     _=5*(1+η)^5*l^3*u^3:=by ring
     _ ≤ 5*(1+η)^5*η^3*u^3:=by gcongr
   have hb : |d65 x₂ (l*u)*1| ≤ (1+η)*(1+η+η^2)*η^3*u^3:=by
    rw [mul_one]
    calc
     |d65 x₂ (l*u)| ≤ (1+η)*(1+η+η^2)*(l*u)^3:=hrb
     _=(1+η)*(1+η+η^2)*l^3*u^3:=by ring
     _ ≤ (1+η)*(1+η+η^2)*η^3*u^3:=by gcongr
   linarith
  rw [abs_div,abs_of_pos (sq_pos_of_pos hl0),div_eq_mul_inv]
  have hnn_top:0 ≤ (5*(1+η)^5*η^3+(1+η)*(1+η+η^2)*η^3)*u^3:=by positivity
  calc
   |dr*u*l-d65 x₂ (l*u)*1| * (l^2)⁻¹
    ≤ ((5*(1+η)^5*η^3+(1+η)*(1+η+η^2)*η^3)*u^3)*η^2:=by
     gcongr
   _=M_dR*u^3:=by dsimp [M_dR];ring
 have hQ1_le:∀ u∈Ioc (0:ℝ) 1,|Q x₁ u| ≤ 2:=by
  intro u hu
  dsimp [Q]
  have h1:=abs_add_le (1-B1 x₁*u) (B2 x₁/2*u^2)
  have h2:=abs_sub (1:ℝ) (B1 x₁*u)
  rw [abs_one,abs_mul,abs_of_pos hu.1] at h2
  have h3 : |B2 x₁/2*u^2| ≤ 1/12:=by
   rw [abs_mul,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2),abs_of_nonneg (sq_nonneg u)]
   have hu2:u^2 ≤ 1:=by nlinarith [hu.1,hu.2]
   calc
    |B2 x₁|/2*u^2 ≤ (1/6)/2*1:=by gcongr
    _=1/12:=by norm_num
  have h2' : |B1 x₁| * u ≤ 1/2:=by
   calc
    |B1 x₁| * u ≤ (1/2)*1:=mul_le_mul hB1_1 hu.2 hu.1.le (by norm_num)
    _=1/2:=by norm_num
  linarith
 have hR1_le:∀ u∈Ioc (0:ℝ) 1,|d65 x₁ u| ≤ 6*u^3:=by
  intro u hu
  have h:=d55 hx₁0.le hx₁1 hu.1 hu.2
  have hu3:0 ≤ u^3:=pow_nonneg hu.1.le 3
  linarith
 set C_val:ℝ:=6*(η+1+η+M_R)+2*M_R+(η+1)+η
 set C_der:ℝ:=6*(η^2+1+M_dR)+2*M_dR+2
 set C:ℝ:=max C_val (C_der*η)
 have hC_nn:0 ≤ C:=le_trans (by positivity:0 ≤ C_val) (le_max_left _ _)
 refine ⟨C,hC_nn,?_,?_⟩
 ·
  intro u hu v hv
  have hl:=d57 hη hv
  have hl0:=d64 hη hv
  rw [hH_eq u v hl0.ne']
  have hu0:=hu.1;have hu1:=hu.2
  have hu3:0 ≤ u^3:=by positivity
  have hinv:(lam η v)⁻¹ ≤ η:=by rw [inv_le_comm₀ hl0 hη0];exact hl.1
  have hfac : |(lam η v)⁻¹-B1 x₂*u+B2 x₂/2*lam η v*u^2+d65 x₂ (lam η v*u)/lam η v| ≤
    η+1+η+M_R:=by
   have ha : |(lam η v)⁻¹| ≤ η:=by rw [abs_of_pos (inv_pos.mpr hl0)];exact hinv
   have hb : |B1 x₂*u| ≤ 1:=by rw [abs_mul,abs_of_pos hu0];nlinarith
   have hc : |B2 x₂/2*lam η v*u^2| ≤ η:=by
    rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2),
      abs_of_pos hl0,abs_of_nonneg (sq_nonneg u)]
    have hu2:u^2 ≤ 1:=by nlinarith
    have h1 : |B2 x₂|/2*lam η v ≤ η:=by nlinarith [hl.2]
    nlinarith [sq_nonneg u]
   have hd : |d65 x₂ (lam η v*u)/lam η v| ≤ M_R:=by
    have h1:=hR2_val u hu (lam η v) hl
    have hu3_le:u^3 ≤ 1:=by nlinarith [sq_nonneg u]
    nlinarith
   have t1:=abs_add_le ((lam η v)⁻¹-B1 x₂*u+B2 x₂/2*lam η v*u^2)
    (d65 x₂ (lam η v*u)/lam η v)
   have t2:=abs_add_le ((lam η v)⁻¹-B1 x₂*u) (B2 x₂/2*lam η v*u^2)
   have t3:=abs_sub (lam η v)⁻¹ (B1 x₂*u)
   linarith
  have hp1 : |d65 x₁ u*((lam η v)⁻¹-B1 x₂*u+B2 x₂/2*lam η v*u^2 +
    d65 x₂ (lam η v*u)/lam η v)| ≤ 6*(η+1+η+M_R)*u^3:=by
   rw [abs_mul]
   calc
    |d65 x₁ u| * _ ≤ (6*u^3)*(η+1+η+M_R):=by
      have:=hR1_le u hu;gcongr
    _=6*(η+1+η+M_R)*u^3:=by ring
  have hp2 : |Q x₁ u*(d65 x₂ (lam η v*u)/lam η v)| ≤ 2*M_R*u^3:=by
   rw [abs_mul]
   calc
    |Q x₁ u| * |d65 x₂ (lam η v*u)/lam η v| ≤ 2*(M_R*u^3):=by
      have:=hQ1_le u hu;have:=hR2_val u hu (lam η v) hl;gcongr
    _=2*M_R*u^3:=by ring
  have hp3 : |(B1 x₁*B2 x₂/2*lam η v+B2 x₁*B1 x₂/2)*u^3| ≤ (η+1)*u^3:=by
   rw [abs_mul,abs_of_nonneg hu3]
   have h1 : |B1 x₁*B2 x₂/2*lam η v+B2 x₁*B1 x₂/2| ≤ η+1:=by
    have ht:=abs_add_le (B1 x₁*B2 x₂/2*lam η v) (B2 x₁*B1 x₂/2)
    have ha : |B1 x₁*B2 x₂/2*lam η v| ≤ η:=by
     rw [abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2),abs_of_pos hl0]
     calc
      |B1 x₁| * |B2 x₂|/2*lam η v ≤ (1/2)*(1/6)/2*η:=by gcongr;exact hl.2
      _ ≤ η:=by linarith
    have hb : |B2 x₁*B1 x₂/2| ≤ 1:=by
     rw [abs_div,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)]
     calc
      |B2 x₁| * |B1 x₂|/2 ≤ (1/6)*(1/2)/2:=by gcongr
      _ ≤ 1:=by norm_num
    linarith
   gcongr
  have hp4 : |B2 x₁*B2 x₂/4*lam η v*u^4| ≤ η*u^3:=by
   have:B2 x₁*B2 x₂/4*lam η v*u^4=(B2 x₁*B2 x₂/4*lam η v*u)*u^3:=by ring
   rw [this,abs_mul,abs_of_nonneg hu3]
   have h1 : |B2 x₁*B2 x₂/4*lam η v*u| ≤ η:=by
    rw [abs_mul,abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 4),
      abs_of_pos hl0,abs_of_pos hu0]
    calc
     |B2 x₁| * |B2 x₂|/4*lam η v*u ≤ (1/6)*(1/6)/4*η*1:=by gcongr;exact hl.2
     _ ≤ η:=by linarith
   gcongr
  have htri : |g u (lam η v)| ≤ C_val*u^3:=by
   dsimp only [g]
   set s1:=d65 x₁ u*((lam η v)⁻¹-B1 x₂*u+B2 x₂/2*lam η v*u^2 +
    d65 x₂ (lam η v*u)/lam η v)
   set s2:=Q x₁ u*(d65 x₂ (lam η v*u)/lam η v)
   set s3:=(B1 x₁*B2 x₂/2*lam η v+B2 x₁*B1 x₂/2)*u^3
   set s4:=B2 x₁*B2 x₂/4*lam η v*u^4
   have t1:=abs_add_le (s1+s2-s3) s4
   have t2:=abs_sub (s1+s2) s3
   have t3:=abs_add_le s1 s2
   dsimp [C_val];linarith
  have hCle:C_val ≤ C:=le_max_left _ _
  calc
   |g u (lam η v)| ≤ C_val*u^3:=htri
   _ ≤ C*u^3:=by gcongr
 ·
  intro u hu v₁ hv₁ v₂ hv₂
  have hl1:=d57 hη hv₁
  have hl2:=d57 hη hv₂
  have hl10:=d64 hη hv₁
  have hl20:=d64 hη hv₂
  rw [hH_eq u v₁ hl10.ne',hH_eq u v₂ hl20.ne']
  have hu0:=hu.1;have hu1:=hu.2
  have hu3:0 ≤ u^3:=by positivity
  have hderiv_g:∀ l∈Icc η⁻¹ η,∃ d:ℝ,HasDerivAt (g u) d l ∧ |d| ≤ C_der*u^3:=by
   intro l hl
   have hl0:0 < l:=lt_of_lt_of_le (inv_pos.mpr hη0) hl.1
   obtain ⟨dr,hdr,hdr_le⟩:=hR2_deriv u hu l hl
   have hd_inv:HasDerivAt (fun t:ℝ=>t⁻¹) (-(l^2)⁻¹) l:=hasDerivAt_inv hl0.ne'
   have hd_lin:HasDerivAt (fun t:ℝ=>B2 x₂/2*t*u^2) (B2 x₂/2*u^2) l:=by
    have:=((hasDerivAt_id l).const_mul (B2 x₂/2)).mul_const (u^2)
    exact this.congr_deriv (by ring)
   have hd_inner:HasDerivAt (fun t:ℝ=>t⁻¹-B1 x₂*u+B2 x₂/2*t*u^2 +
     d65 x₂ (t*u)/t) (-(l^2)⁻¹+B2 x₂/2*u^2+dr) l:=by
    exact (((hd_inv.sub_const (B1 x₂*u)).fun_add hd_lin).fun_add hdr).congr_deriv (by ring)
   have hd_p1:=hd_inner.const_mul (d65 x₁ u)
   have hd_p2:=hdr.const_mul (Q x₁ u)
   have hd_p3:HasDerivAt (fun t:ℝ=>(B1 x₁*B2 x₂/2*t+B2 x₁*B1 x₂/2)*u^3)
     (B1 x₁*B2 x₂/2*u^3) l:=by
    have:=(((hasDerivAt_id l).const_mul (B1 x₁*B2 x₂/2)).add_const (B2 x₁*B1 x₂/2)).mul_const (u^3)
    exact this.congr_deriv (by ring)
   have hd_p4:HasDerivAt (fun t:ℝ=>B2 x₁*B2 x₂/4*t*u^4)
     (B2 x₁*B2 x₂/4*u^4) l:=by
    have:=((hasDerivAt_id l).const_mul (B2 x₁*B2 x₂/4)).mul_const (u^4)
    exact this.congr_deriv (by ring)
   refine ⟨_,((hd_p1.fun_add hd_p2).fun_sub hd_p3).fun_add hd_p4,?_⟩
   have hinv2:(l^2)⁻¹ ≤ η^2:=by
    have hinv:l⁻¹ ≤ η:=by rw [inv_le_comm₀ hl0 hη0];exact hl.1
    rw [← inv_pow];exact pow_le_pow_left₀ (inv_nonneg.mpr hl0.le) hinv 2
   have hu2_le:u^2 ≤ 1:=by nlinarith
   have hu3_le:u^3 ≤ 1:=by nlinarith [sq_nonneg u]
   have h_in : |-(l^2)⁻¹+B2 x₂/2*u^2+dr| ≤ η^2+1+M_dR:=by
    have t1:=abs_add_le (-(l^2)⁻¹+B2 x₂/2*u^2) dr
    have t2:=abs_add_le (-(l^2)⁻¹) (B2 x₂/2*u^2)
    rw [abs_neg,abs_of_pos (inv_pos.mpr (sq_pos_of_pos hl0))] at t2
    have h2 : |B2 x₂/2*u^2| ≤ 1:=by
     rw [abs_mul,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2),abs_of_nonneg (sq_nonneg u)]
     calc
      |B2 x₂|/2*u^2 ≤ (1/6)/2*1 :=
        mul_le_mul (by linarith) hu2_le (sq_nonneg u) (by norm_num)
      _ ≤ 1:=by norm_num
    have h3 : |dr| ≤ M_dR:=by
     calc
      |dr| ≤ M_dR*u^3:=hdr_le
      _ ≤ M_dR*1:=mul_le_mul_of_nonneg_left hu3_le hMdR_nn
      _=M_dR:=mul_one _
    linarith
   have ha1 : |d65 x₁ u*(-(l^2)⁻¹+B2 x₂/2*u^2+dr)| ≤ 6*(η^2+1+M_dR)*u^3:=by
    rw [abs_mul]
    calc
     |d65 x₁ u| * _ ≤ (6*u^3)*(η^2+1+M_dR):=by
       have:=hR1_le u hu;gcongr
     _=6*(η^2+1+M_dR)*u^3:=by ring
   have ha2 : |Q x₁ u*dr| ≤ 2*M_dR*u^3:=by
    rw [abs_mul]
    calc
     |Q x₁ u| * |dr| ≤ 2*(M_dR*u^3):=by
       have:=hQ1_le u hu;gcongr
     _=2*M_dR*u^3:=by ring
   have ha3 : |B1 x₁*B2 x₂/2*u^3| ≤ 1*u^3:=by
    rw [abs_mul,abs_of_nonneg hu3]
    have : |B1 x₁*B2 x₂/2| ≤ 1:=by
     rw [abs_div,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)]
     calc
      |B1 x₁| * |B2 x₂|/2 ≤ (1/2)*(1/6)/2:=by gcongr
      _ ≤ 1:=by norm_num
    gcongr
   have ha4 : |B2 x₁*B2 x₂/4*u^4| ≤ 1*u^3:=by
    have:B2 x₁*B2 x₂/4*u^4=(B2 x₁*B2 x₂/4*u)*u^3:=by ring
    rw [this,abs_mul,abs_of_nonneg hu3]
    have : |B2 x₁*B2 x₂/4*u| ≤ 1:=by
     rw [abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 4),abs_of_pos hu0]
     calc
      |B2 x₁| * |B2 x₂|/4*u ≤ (1/6)*(1/6)/4*1:=by gcongr
      _ ≤ 1:=by norm_num
    gcongr
   have t1:=abs_add_le ((d65 x₁ u*(-(l^2)⁻¹+B2 x₂/2*u^2+dr)+Q x₁ u*dr) -
    B1 x₁*B2 x₂/2*u^3) (B2 x₁*B2 x₂/4*u^4)
   have t2:=abs_sub (d65 x₁ u*(-(l^2)⁻¹+B2 x₂/2*u^2+dr)+Q x₁ u*dr)
    (B1 x₁*B2 x₂/2*u^3)
   have t3:=abs_add_le (d65 x₁ u*(-(l^2)⁻¹+B2 x₂/2*u^2+dr)) (Q x₁ u*dr)
   dsimp [C_der];linarith
  have hmvt:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=g u)
   (f':=fun l=>deriv (g u) l) (s:=Icc η⁻¹ η) (C:=C_der*u^3)
   (fun l hl=>by
    obtain ⟨d,hd,_⟩:=hderiv_g l hl
    rw [hd.deriv];exact hd.hasDerivWithinAt)
   (fun l hl=>by
    obtain ⟨d,hd,hdb⟩:=hderiv_g l hl
    rw [hd.deriv,norm_eq_abs];exact hdb)
   (convex_Icc _ _) hl2 hl1
  rw [norm_eq_abs,norm_eq_abs] at hmvt
  have hlam_diff : |lam η v₁-lam η v₂| ≤ η*|v₁-v₂|:=by
   have heq:lam η v₁-lam η v₂=(η-η⁻¹)*(v₁-v₂):=by simp [lam];ring
   have hη_ge:η⁻¹ ≤ η:=le_trans (inv_le_one_of_one_le₀ hη.le) hη.le
   rw [heq,abs_mul,abs_of_nonneg (sub_nonneg.mpr hη_ge)]
   have:η-η⁻¹ ≤ η:=by linarith [inv_pos.mpr hη0]
   gcongr
  have hC_ge:C_der*η ≤ C:=le_max_right _ _
  have hstep1:C_der*u^3*|lam η v₁-lam η v₂| ≤ (C_der*η)*u^3*|v₁-v₂|:=by
   have:(C_der*η)*u^3*|v₁-v₂|=C_der*u^3*(η*|v₁-v₂|):=by ring
   rw [this]
   exact mul_le_mul_of_nonneg_left hlam_diff (by positivity)
  exact (hmvt.trans hstep1).trans (mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_right hC_ge hu3) (abs_nonneg _))
private lemma d37 {η x₁ x₂:ℝ} (hη:1 < η)
  (hx₁0:0 < x₁) (_hx₁1:x₁ ≤ 1) (hx₂0:0 < x₂) (hx₂1:x₂ ≤ 1) :
  ∃ C:ℝ,0 ≤ C ∧
   (∀ u∈Ioi (1:ℝ),∀ v∈Icc (0:ℝ) 1,
    |d70 η x₁ x₂ u v| ≤ C*u^3*Real.exp (-x₁*u)) ∧
   (∀ u∈Ioi (1:ℝ),∀ v₁∈Icc (0:ℝ) 1,∀ v₂∈Icc (0:ℝ) 1,
    |d70 η x₁ x₂ u v₁-d70 η x₁ x₂ u v₂| ≤
     C*u^3*Real.exp (-x₁*u)*|v₁-v₂|):=by
 have hη0:0 < η:=by linarith
 have hden1:0 < 1-Real.exp (-1):=d28 zero_lt_one
 have hden_eta:0 < 1-Real.exp (-η⁻¹):=d28 (inv_pos.mpr hη0)
 let h:ℝ->ℝ->ℝ:=fun u l=>Real.exp (-x₂*l*u)/(1-Real.exp (-l*u))
 have hF_eq:∀ u∈Ioi (1:ℝ),∀ v∈Icc (0:ℝ) 1,
   d70 η x₁ x₂ u v=(u^2*Real.exp (-x₁*u)/(1-Real.exp (-u)))*h u (lam η v):=by
  intro u hu v hv
  have hu0:0 < u:=lt_trans zero_lt_one hu
  have hl0:=d64 hη hv
  simp only [d70,phi,hu0.ne',(mul_pos hl0 hu0).ne',↓reduceIte,h]
  field_simp [hl0.ne']
 set A1:ℝ:=(1-Real.exp (-1))⁻¹
 set A2:ℝ:=(1-Real.exp (-η⁻¹))⁻¹
 set C:ℝ:=max (A1*A2) (A1*(2*A2^2)*η)
 have hC_nn:0 ≤ C:=le_trans (by positivity:0 ≤ A1*A2) (le_max_left _ _)
 have hpref:∀ u∈Ioi (1:ℝ),
   |u^2*Real.exp (-x₁*u)/(1-Real.exp (-u))| ≤ A1*u^2*Real.exp (-x₁*u):=by
  intro u hu
  have hu0:0 < u:=lt_trans zero_lt_one hu
  have h1u:1-Real.exp (-1) ≤ 1-Real.exp (-u):=by
   have:Real.exp (-u) ≤ Real.exp (-1):=exp_le_exp.mpr (by linarith [hu.out])
   linarith
  have hpos_u:0 < 1-Real.exp (-u):=lt_of_lt_of_le hden1 h1u
  rw [abs_of_nonneg (by positivity),div_eq_mul_inv]
  have hinv:(1-Real.exp (-u))⁻¹ ≤ A1:=inv_anti₀ hden1 h1u
  calc
   u^2*Real.exp (-x₁*u)*(1-Real.exp (-u))⁻¹
    ≤ u^2*Real.exp (-x₁*u)*A1:=by gcongr
   _=A1*u^2*Real.exp (-x₁*u):=by ring
 refine ⟨C,hC_nn,?_,?_⟩
 ·
  intro u hu v hv
  rw [hF_eq u hu v hv,abs_mul]
  have hu0:0 < u:=lt_trans zero_lt_one hu
  have hl:=d57 hη hv
  have hlu_ge:η⁻¹ ≤ lam η v*u:=by
   calc
    η⁻¹=η⁻¹*1:=(mul_one _).symm
    _ ≤ lam η v*u:=mul_le_mul hl.1 (le_of_lt hu.out) zero_le_one (d64 hη hv).le
  have hden_lu:1-Real.exp (-η⁻¹) ≤ 1-Real.exp (-(lam η v*u)):=by
   have:Real.exp (-(lam η v*u)) ≤ Real.exp (-η⁻¹):=exp_le_exp.mpr (by linarith)
   linarith
  have hh_le : |h u (lam η v)| ≤ A2:=by
   have hpos_lu:0 < 1-Real.exp (-(lam η v*u)):=lt_of_lt_of_le hden_eta hden_lu
   have hneg : -lam η v*u=-(lam η v*u):=by ring
   simp only [h,hneg]
   rw [abs_of_nonneg (by positivity)]
   have hexp1:Real.exp (-x₂*lam η v*u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
     have hpos:0 < x₂*lam η v*u:=mul_pos (mul_pos hx₂0 (d64 hη hv)) hu0
     linarith [show -x₂*lam η v*u=-(x₂*lam η v*u) by ring])
   rw [div_eq_mul_inv]
   calc
    Real.exp (-x₂*lam η v*u)*(1-Real.exp (-(lam η v*u)))⁻¹
     ≤ 1*A2:=by gcongr;exact inv_anti₀ hden_eta hden_lu
    _=A2:=one_mul _
  have hu23:u^2 ≤ u^3:=by nlinarith [hu.out]
  have hCle:A1*A2 ≤ C:=le_max_left _ _
  calc
   |u^2*Real.exp (-x₁*u)/(1-Real.exp (-u))| * |h u (lam η v)|
    ≤ (A1*u^2*Real.exp (-x₁*u))*A2:=by gcongr;exact hpref u hu
   _=(A1*A2)*u^2*Real.exp (-x₁*u):=by ring
   _ ≤ C*u^3*Real.exp (-x₁*u):=by
     have:0 ≤ Real.exp (-x₁*u):=(exp_pos _).le
     have:0 ≤ u^2:=sq_nonneg u
     have:0 ≤ u^3:=by positivity
     gcongr
 ·
  intro u hu v₁ hv₁ v₂ hv₂
  rw [hF_eq u hu v₁ hv₁,hF_eq u hu v₂ hv₂,← mul_sub,abs_mul]
  have hu0:0 < u:=lt_trans zero_lt_one hu
  have hl1:=d57 hη hv₁
  have hl2:=d57 hη hv₂
  have hderiv_h:∀ l∈Icc η⁻¹ η,∃ d:ℝ,HasDerivAt (h u) d l ∧ |d| ≤ 2*A2^2*u:=by
   intro l hl
   have hl0:0 < l:=lt_of_lt_of_le (inv_pos.mpr hη0) hl.1
   have hlu_ge:η⁻¹ ≤ l*u:=by nlinarith [hl.1,hu.out]
   have hden_lu:1-Real.exp (-η⁻¹) ≤ 1-Real.exp (-(l*u)):=by
    have:Real.exp (-(l*u)) ≤ Real.exp (-η⁻¹):=exp_le_exp.mpr (by linarith)
    linarith
   have hpos_lu:0 < 1-Real.exp (-l*u):=by
    have : -l*u=-(l*u):=by ring
    rw [this];exact lt_of_lt_of_le hden_eta hden_lu
   have hd1:HasDerivAt (fun t:ℝ=>Real.exp (-x₂*t*u))
     ((-x₂*u)*Real.exp (-x₂*l*u)) l:=by
    have hm:HasDerivAt (fun t:ℝ=>-x₂*t*u) (-x₂*u) l:=by
     have:=((hasDerivAt_id l).const_mul (-x₂)).mul_const u
     exact this.congr_deriv (by ring)
    exact hm.exp.congr_deriv (by ring)
   have hd2:HasDerivAt (fun t:ℝ=>1-Real.exp (-t*u)) (u*Real.exp (-l*u)) l:=by
    have hm:HasDerivAt (fun t:ℝ=>-t*u) (-u) l:=by
     have:=(hasDerivAt_neg l).mul_const u
     exact this.congr_deriv (by ring)
    have he:=hm.exp
    exact ((hasDerivAt_const l (1:ℝ)).fun_sub he).congr_deriv (by ring)
   refine ⟨_,hd1.fun_div hd2 hpos_lu.ne',?_⟩
   rw [abs_div,abs_of_pos (sq_pos_of_pos hpos_lu),div_eq_mul_inv]
   have hinv2:((1-Real.exp (-l*u))^2)⁻¹ ≤ A2^2:=by
    rw [← inv_pow]
    have:(1-Real.exp (-l*u))⁻¹ ≤ A2:=by
     have hneg : -l*u=-(l*u):=by ring
     rw [hneg];exact inv_anti₀ hden_eta hden_lu
    exact pow_le_pow_left₀ (inv_nonneg.mpr hpos_lu.le) this 2
   have hexp1:Real.exp (-x₂*l*u) ≤ 1:=Real.exp_le_one_iff.mpr (by
    have hpos:0 < x₂*l*u:=mul_pos (mul_pos hx₂0 hl0) hu0
    linarith [show -x₂*l*u=-(x₂*l*u) by ring])
   have hexp2:Real.exp (-l*u) ≤ 1:=Real.exp_le_one_iff.mpr (by
    have hpos:0 < l*u:=mul_pos hl0 hu0
    linarith [show -l*u=-(l*u) by ring])
   have h1sub:1-Real.exp (-l*u) ≤ 1:=by linarith [exp_pos (-l*u)]
   have htop : |(-x₂*u)*Real.exp (-x₂*l*u)*(1-Real.exp (-l*u)) -
     Real.exp (-x₂*l*u)*(u*Real.exp (-l*u))| ≤ 2*u:=by
    have ht:=abs_sub ((-x₂*u)*Real.exp (-x₂*l*u)*(1-Real.exp (-l*u)))
     (Real.exp (-x₂*l*u)*(u*Real.exp (-l*u)))
    have ha : |(-x₂*u)*Real.exp (-x₂*l*u)*(1-Real.exp (-l*u))| ≤ u:=by
     rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos hx₂0,abs_of_pos hu0,
       abs_of_pos (exp_pos _),abs_of_pos hpos_lu]
     have:x₂*u ≤ u:=by nlinarith
     have:x₂*u*Real.exp (-x₂*l*u) ≤ u:=by nlinarith [exp_pos (-x₂*l*u)]
     nlinarith
    have hb : |Real.exp (-x₂*l*u)*(u*Real.exp (-l*u))| ≤ u:=by
     rw [abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos hu0,abs_of_pos (exp_pos _)]
     have:u*Real.exp (-l*u) ≤ u:=by nlinarith [exp_pos (-l*u)]
     nlinarith [exp_pos (-x₂*l*u)]
    linarith
   calc
    |(-x₂*u)*Real.exp (-x₂*l*u)*(1-Real.exp (-l*u)) -
      Real.exp (-x₂*l*u)*(u*Real.exp (-l*u))| * ((1-Real.exp (-l*u))^2)⁻¹
     ≤ (2*u)*A2^2:=by gcongr
    _=2*A2^2*u:=by ring
  have hmvt:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=h u)
   (f':=fun l=>deriv (h u) l) (s:=Icc η⁻¹ η) (C:=2*A2^2*u)
   (fun l hl=>by obtain ⟨d,hd,_⟩:=hderiv_h l hl;rw [hd.deriv];exact hd.hasDerivWithinAt)
   (fun l hl=>by obtain ⟨d,hd,hdb⟩:=hderiv_h l hl;rw [hd.deriv,norm_eq_abs];exact hdb)
   (convex_Icc _ _) hl2 hl1
  rw [norm_eq_abs,norm_eq_abs] at hmvt
  have hlam_diff : |lam η v₁-lam η v₂| ≤ η*|v₁-v₂|:=by
   have heq:lam η v₁-lam η v₂=(η-η⁻¹)*(v₁-v₂):=by simp [lam];ring
   have hη_ge:η⁻¹ ≤ η:=le_trans (inv_le_one_of_one_le₀ hη.le) hη.le
   rw [heq,abs_mul,abs_of_nonneg (sub_nonneg.mpr hη_ge)]
   have:η-η⁻¹ ≤ η:=by linarith [inv_pos.mpr hη0]
   gcongr
  have hCle:A1*(2*A2^2)*η ≤ C:=le_max_right _ _
  calc
   |u^2*Real.exp (-x₁*u)/(1-Real.exp (-u))| * |h u (lam η v₁)-h u (lam η v₂)|
    ≤ (A1*u^2*Real.exp (-x₁*u))*(2*A2^2*u*(η*|v₁-v₂|)):=by
     have hstep : |h u (lam η v₁)-h u (lam η v₂)| ≤ 2*A2^2*u*(η*|v₁-v₂|) :=
      hmvt.trans (by gcongr)
     have:=hpref u hu
     gcongr
   _=(A1*(2*A2^2)*η)*u^3*Real.exp (-x₁*u)*|v₁-v₂|:=by ring
   _ ≤ C*u^3*Real.exp (-x₁*u)*|v₁-v₂|:=by gcongr
end ShintaniCone
namespace ShintaniCone
private lemma d33 {A:ℝ} (hA:0 < A) {s:ℂ} (hs:0 < s.re) :
  Complex.Gamma s*(A:ℂ)^(-s) =
   ∫ t in Ioi (0:ℝ),Complex.exp (-(A*t:ℝ))*(t:ℂ)^(s-1):=by
 rw [Complex.Gamma_eq_integral hs,Complex.GammaIntegral]
 have hsub:=MeasureTheory.integral_comp_mul_left_Ioi
  (fun y:ℝ=>Complex.exp (-y)*(y:ℂ)^(s-1)) (0:ℝ) hA
 rw [mul_zero] at hsub
 have hrew:∀ t∈Ioi (0:ℝ),
   Complex.exp (-(A*t:ℝ))*((A*t:ℝ):ℂ)^(s-1) =
    (A:ℂ)^(s-1)*(Complex.exp (-(A*t:ℝ))*(t:ℂ)^(s-1)):=by
  intro t ht
  rw [ofReal_mul,Complex.mul_cpow_ofReal_nonneg hA.le ht.out.le]
  ring
 have h1:(A:ℂ)^(s-1)*∫ t in Ioi (0:ℝ),Complex.exp (-(A*t:ℝ))*(t:ℂ)^(s-1) =
   (A⁻¹:ℝ) • ∫ y in Ioi (0:ℝ),Complex.exp (-y)*(y:ℂ)^(s-1):=by
  rw [← integral_const_mul,← hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht=>(hrew t ht).symm
 rw [Complex.real_smul,ofReal_inv] at h1
 have hA0:(A:ℂ)≠0:=ofReal_ne_zero.mpr hA.ne'
 have hpow0:(A:ℂ)^(s-1)≠0:=by rw [cpow_def_of_ne_zero hA0];exact exp_ne_zero _
 have hpow_eq:(A:ℂ)^(-s)=((A:ℂ)^(s-1))⁻¹*(A:ℂ)⁻¹:=by
  rw [← cpow_neg,← Complex.cpow_neg_one,← cpow_add _ _ hA0]
  congr 1;ring
 have hgam_eq:(∫ x in Ioi (0:ℝ),(Real.exp (-x):ℂ)*(x:ℂ)^(s-1)) =
   ∫ y in Ioi (0:ℝ),Complex.exp (-y)*(y:ℂ)^(s-1):=by
  refine setIntegral_congr_fun measurableSet_Ioi fun x _=>by rw [Complex.ofReal_exp,ofReal_neg]
 rw [hgam_eq]
 calc
  (∫ y in Ioi (0:ℝ),Complex.exp (-y)*(y:ℂ)^(s-1))*(A:ℂ)^(-s)
   = ((A:ℂ)^(s-1))⁻¹*((A:ℂ)⁻¹*∫ y in Ioi (0:ℝ),Complex.exp (-y)*(y:ℂ)^(s-1)):=by rw [hpow_eq];ring
  _=((A:ℂ)^(s-1))⁻¹*((A:ℂ)^(s-1)*∫ t in Ioi (0:ℝ),Complex.exp (-(A*t:ℝ))*(t:ℂ)^(s-1)):=by rw [h1]
  _=∫ t in Ioi (0:ℝ),Complex.exp (-(A*t:ℝ))*(t:ℂ)^(s-1):=by rw [← mul_assoc,inv_mul_cancel₀ hpow0,one_mul]
private lemma d9 {A:ℝ} (hA:0 < A) {s:ℂ} (hs:0 < s.re) :
  IntegrableOn (fun t:ℝ=>Complex.exp (-(A*t:ℝ))*(t:ℂ)^(s-1)) (Ioi 0) volume:=by
 have hun:Ioi (0:ℝ)=Ioc 0 1 ∪ Ioi 1:=(Ioc_union_Ioi_eq_Ioi zero_le_one).symm
 rw [hun,integrableOn_union]
 have hmeas:Measurable (fun t:ℝ=>Complex.exp (-(A*t:ℝ))*(t:ℂ)^(s-1)) :=
  (Complex.continuous_exp.measurable.comp
   ((measurable_ofReal.comp (measurable_const.mul measurable_id)).neg)).mul
   (measurable_ofReal.pow_const _)
 constructor
 ·
  have hpow:IntegrableOn (fun t:ℝ=>t^(s.re-1)) (Ioc 0 1) volume :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-1))
  refine hpow.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hre1:(s-1).re=s.re-1:=by simp
  rw [norm_mul,norm_exp,d27 ht.1,hre1]
  have hre_e:(-(A*t:ℝ):ℂ).re=-(A*t):=by simp
  rw [hre_e]
  have hexp1:Real.exp (-(A*t)) ≤ 1:=Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  calc
   Real.exp (-(A*t))*t^(s.re-1) ≤ 1*t^(s.re-1):=by
     gcongr;exact rpow_nonneg ht.1.le _
   _=t^(s.re-1):=one_mul _
 ·
  have hdom:=d2 (M:=s.re-1) (c:=A) hA
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0:0 < t:=lt_trans zero_lt_one ht
  have hre1:(s-1).re=s.re-1:=by simp
  rw [norm_mul,norm_exp,d27 ht0,hre1]
  have hre_e:(-(A*t:ℝ):ℂ).re=-A*t:=by simp
  rw [hre_e]
  have h1:1 ≤ 1+|Real.log t|:=by linarith [abs_nonneg (Real.log t)]
  have hnn1:0 ≤ t^(s.re-1):=rpow_nonneg ht0.le _
  have hnn2:0 ≤ Real.exp (-A*t):=(exp_pos _).le
  calc
   Real.exp (-A*t)*t^(s.re-1)
    = t^(s.re-1)*1*Real.exp (-A*t):=by ring
   _ ≤ t^(s.re-1)*(1+|Real.log t|)*Real.exp (-A*t):=by gcongr
private lemma d16 {A B:ℝ} (hA:0 < A) (hB:0 < B)
  {s:ℂ} (hs:0 < s.re) :
  Complex.Gamma s^2*((A*B:ℝ):ℂ)^(-s) =
   ∫ q in Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1,
    (q.1:ℂ)^(2*s-1)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1) *
     Complex.exp (-((A*q.2+B*(1-q.2))*q.1:ℝ)):=by
 have hconv:=MeasureTheory.integral_posConvolution
  (d9 hA hs) (d9 hB hs)
  (ContinuousLinearMap.mul ℝ ℂ)
 simp_rw [ContinuousLinearMap.mul_apply'] at hconv
 have hAB:Complex.Gamma s^2*((A*B:ℝ):ℂ)^(-s) =
   (Complex.Gamma s*(A:ℂ)^(-s))*(Complex.Gamma s*(B:ℂ)^(-s)):=by
  rw [ofReal_mul,Complex.mul_cpow_ofReal_nonneg hA.le hB.le];ring
 rw [hAB,d33 hA hs,d33 hB hs,← hconv]
 have hinner:∀ u∈Ioi (0:ℝ),
   (∫ y in (0:ℝ)..u,
    Complex.exp (-(A*y:ℝ))*(y:ℂ)^(s-1) *
    (Complex.exp (-(B*(u-y):ℝ))*((u-y:ℝ):ℂ)^(s-1))) =
   ∫ v in Ioc (0:ℝ) 1,
    (u:ℂ)^(2*s-1)*(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1) *
     Complex.exp (-((A*v+B*(1-v))*u:ℝ)):=by
  intro u hu
  have hu0:0 < u:=hu
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hsub:=intervalIntegral.integral_comp_mul_left
   (fun y:ℝ=>Complex.exp (-(A*y:ℝ))*(y:ℂ)^(s-1) *
    (Complex.exp (-(B*(u-y):ℝ))*((u-y:ℝ):ℂ)^(s-1)))
   (a:=(0:ℝ)) (b:=1) hu0.ne'
  rw [mul_zero,mul_one,Complex.real_smul,ofReal_inv] at hsub
  have hu_ne:(u:ℂ)≠0:=ofReal_ne_zero.mpr hu0.ne'
  have hmul:=congrArg ((u:ℂ)*·) hsub
  rw [← mul_assoc,mul_inv_cancel₀ hu_ne,one_mul,← intervalIntegral.integral_const_mul] at hmul
  rw [← hmul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with v hv
  rw [uIoc_of_le zero_le_one] at hv
  have hv0:0 < v:=hv.1
  have h1v0:0 ≤ 1-v:=by linarith [hv.2]
  have hsub_eq:u-u*v=u*(1-v):=by ring
  rw [hsub_eq,ofReal_mul u v,ofReal_mul u (1-v),
    Complex.mul_cpow_ofReal_nonneg hu0.le hv0.le,
    Complex.mul_cpow_ofReal_nonneg hu0.le h1v0]
  have hexp_eq:Complex.exp (-(A*(u*v):ℝ))*Complex.exp (-(B*(u*(1-v)):ℝ)) =
    Complex.exp (-((A*v+B*(1-v))*u:ℝ)):=by
   rw [← Complex.exp_add];congr 1;push_cast;ring
  have hpow_eq:(u:ℂ)*((u:ℂ)^(s-1)*(u:ℂ)^(s-1))=(u:ℂ)^(2*s-1):=by
   calc
    (u:ℂ)*((u:ℂ)^(s-1)*(u:ℂ)^(s-1))
     = (u:ℂ)^(1:ℂ)*(u:ℂ)^(s-1+(s-1)):=by rw [cpow_one,← cpow_add _ _ hu_ne]
    _=(u:ℂ)^(1+(s-1+(s-1))):=(cpow_add _ _ hu_ne).symm
    _=(u:ℂ)^(2*s-1):=by congr 1;ring
  calc
   (u:ℂ)*(Complex.exp (-(A*(u*v):ℝ))*((u:ℂ)^(s-1)*(v:ℂ)^(s-1)) *
     (Complex.exp (-(B*(u*(1-v)):ℝ))*((u:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1))))
    = ((u:ℂ)*((u:ℂ)^(s-1)*(u:ℂ)^(s-1))) *
     (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1) *
     (Complex.exp (-(A*(u*v):ℝ))*Complex.exp (-(B*(u*(1-v)):ℝ))):=by ring
   _=(u:ℂ)^(2*s-1)*(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1) *
     Complex.exp (-((A*v+B*(1-v))*u:ℝ)):=by rw [hpow_eq,hexp_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi hinner]
 have h2d_int:Integrable (fun q:ℝ × ℝ =>
   (q.1:ℂ)^(2*s-1)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1) *
    Complex.exp (-((A*q.2+B*(1-q.2))*q.1:ℝ)))
   ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioc (0:ℝ) 1))):=by
  set c:=min A B
  have hc:0 < c:=lt_min hA hB
  have hintU:IntegrableOn (fun u:ℝ=>u^(2*s.re-1)*Real.exp (-c*u)) (Ioi 0) volume:=by
   have h1:IntegrableOn (fun u:ℝ=>‖Complex.exp (-(c*u:ℝ))*(u:ℂ)^(2*s-1)‖)
     (Ioi 0) volume:=(d9 hc (s:=2*s) (by simp;linarith)).norm
   refine h1.congr_fun (fun u hu=>?_) measurableSet_Ioi
   have hu0:0 < u:=hu
   dsimp only
   rw [norm_mul,norm_exp,d27 hu0]
   have hre1:(-(c*u:ℝ):ℂ).re=-c*u:=by simp
   have hre2:(2*s-1).re=2*s.re-1:=by simp
   rw [hre1,hre2,mul_comm]
  have hintV:IntegrableOn (fun v:ℝ=>v^(s.re-1)*(1-v)^(s.re-1)) (Ioc 0 1) volume:=by
   have hsplit:Ioc (0:ℝ) 1=Ioc 0 (1/2) ∪ Ioc (1/2) 1 :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
   rw [hsplit,integrableOn_union]
   have hhalf:IntegrableOn (fun v:ℝ=>v^(s.re-1)*(1-v)^(s.re-1))
     (Ioc 0 (1/2)) volume:=by
    have hpow:IntegrableOn (fun v:ℝ=>(2:ℝ)^|s.re-1| * v^(s.re-1))
      (Ioc 0 (1/2)) volume :=
     ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-1))).const_mul _
    refine hpow.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv0:0 < v:=hv.1
    have h1v0:0 < 1-v:=by linarith [hv.2]
    rw [norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg hv0.le _) (rpow_nonneg h1v0.le _))]
    have h1v_le:(1-v)^(s.re-1) ≤ (2:ℝ)^|s.re-1|:=by
     by_cases hsign:0 ≤ s.re-1
     ·
      rw [abs_of_nonneg hsign]
      calc
       (1-v)^(s.re-1) ≤ 1^(s.re-1) :=
         rpow_le_rpow h1v0.le (by linarith [hv.1]) hsign
       _=1:=Real.one_rpow _
       _ ≤ 2^(s.re-1):=Real.one_le_rpow (by norm_num) hsign
     ·
      push Not at hsign
      rw [abs_of_neg hsign]
      have:(1-v)^(s.re-1)=((1-v)⁻¹)^(-(s.re-1)):=by rw [Real.inv_rpow h1v0.le,← rpow_neg h1v0.le,neg_neg]
      rw [this]
      have hinv:(1-v)⁻¹ ≤ 2:=by rw [inv_le_comm₀ h1v0 (by norm_num:(0:ℝ) < 2)];linarith [hv.2]
      exact rpow_le_rpow (inv_nonneg.mpr h1v0.le) hinv (by linarith)
    calc
     v^(s.re-1)*(1-v)^(s.re-1) ≤ v^(s.re-1)*2^|s.re-1|:=by gcongr
     _=2^|s.re-1| * v^(s.re-1):=by ring
   refine ⟨hhalf,?_⟩
   have hmp:=(Measure.measurePreserving_sub_left volume (1:ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.subLeft (1:ℝ)).measurableEmbedding
    (s:=Ioc (1/2:ℝ) 1)
    (f:=fun v:ℝ=>v^(s.re-1)*(1-v)^(s.re-1))
   have hpre:(fun v:ℝ=>1-v) ⁻¹' Ioc (1/2:ℝ) 1=Ico 0 (1/2):=by
    ext v;simp only [mem_preimage,mem_Ioc,mem_Ico];constructor <;> intro h <;> constructor <;> linarith
   rw [hpre,integrableOn_congr_set_ae Ico_ae_eq_Ioc] at hmp
   refine hmp.mp (hhalf.congr_fun (fun v _=>?_) measurableSet_Ioc)
   simp only [Function.comp_apply];rw [show (1-(1-v):ℝ)=v by ring,mul_comm]
  have hprod:Integrable (fun q:ℝ × ℝ =>
    (q.1^(2*s.re-1)*Real.exp (-c*q.1))*(q.2^(s.re-1)*(1-q.2)^(s.re-1)))
    ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioc (0:ℝ) 1))) :=
   hintU.mul_prod hintV
  have hres_oo:(volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioc (0:ℝ) 1)) =
    (volume.prod volume).restrict (Ioi (0:ℝ) ×ˢ Ioo (0:ℝ) 1):=by
   rw [← Measure.prod_restrict,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hres_oo] at hprod ⊢
  refine hprod.mono' (Measurable.aestronglyMeasurable (by
   refine (((measurable_ofReal.comp measurable_fst).pow_const _).mul
    ((measurable_ofReal.comp measurable_snd).pow_const _)).mul
    ((measurable_ofReal.comp (measurable_const.sub measurable_snd)).pow_const _) |>.mul ?_
   exact Complex.continuous_exp.measurable.comp
    ((measurable_ofReal.comp (by fun_prop)).neg))) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
  have hu0:0 < q.1:=hq.1
  have hv0:0 < q.2:=hq.2.1
  have h1v_pos:0 < 1-q.2:=by linarith [hq.2.2]
  have hre2:(2*s-1).re=2*s.re-1:=by simp
  have hre1:(s-1).re=s.re-1:=by simp
  rw [norm_mul,norm_mul,norm_mul,d27 hu0,d27 hv0,
    d27 h1v_pos,norm_exp,hre2,hre1]
  have hre_exp:(-((A*q.2+B*(1-q.2))*q.1:ℝ):ℂ).re=-((A*q.2+B*(1-q.2))*q.1):=by
   simp
  rw [hre_exp]
  have hAB_ge:c ≤ A*q.2+B*(1-q.2):=by
   have h1:c ≤ A:=min_le_left _ _
   have h2:c ≤ B:=min_le_right _ _
   nlinarith [hv0,h1v_pos]
  have hexp_le:Real.exp (-((A*q.2+B*(1-q.2))*q.1)) ≤ Real.exp (-c*q.1) :=
   exp_le_exp.mpr (by nlinarith)
  calc
   q.1^(2*s.re-1)*q.2^(s.re-1)*(1-q.2)^(s.re-1) *
     Real.exp (-((A*q.2+B*(1-q.2))*q.1))
    = (q.1^(2*s.re-1)*Real.exp (-((A*q.2+B*(1-q.2))*q.1))) *
     (q.2^(s.re-1)*(1-q.2)^(s.re-1)):=by ring
   _ ≤ (q.1^(2*s.re-1)*Real.exp (-c*q.1)) *
     (q.2^(s.re-1)*(1-q.2)^(s.re-1)):=by gcongr
 rw [Measure.volume_eq_prod,← Measure.prod_restrict,MeasureTheory.integral_prod _ h2d_int]
end ShintaniCone
namespace ShintaniCone
def d62 (η x₁ x₂:ℝ) (s:ℂ):ℂ :=
 (1/2:ℂ)*d56 (d69 η x₁ x₂) s +
 s*(d56 (d67 η) s/(2*s-2) +
   d56 (d68 η x₁ x₂) s/(2*s-1) +
   d61 (Ioc 0 1) (d72 η x₁ x₂) s +
   d61 (Ioi 1) (d70 η x₁ x₂) s)
lemma d44 (η x₁ x₂:ℝ) (hη:1 < η) :
  d62 η x₁ x₂ 0 =
   ((B1 x₁*B1 x₂+(η+η⁻¹)/4*(B2 x₁+B2 x₂):ℝ):ℂ):=by
 simp only [d62,zero_mul,add_zero,d36,d69,lam]
 have hη0:η≠0:=by linarith
 push_cast
 simp only [mul_zero,zero_add,sub_zero,mul_one,sub_self,add_zero,inv_inv]
 ring
private lemma d45 (x:ℝ):Measurable (phi x):=by
 unfold phi
 exact Measurable.ite (measurableSet_singleton 0) measurable_const
  ((measurable_id.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).div
   (measurable_const.sub (Real.continuous_exp.measurable.comp measurable_neg)))
private lemma d38 (η x₁ x₂:ℝ) :
  Measurable (Function.uncurry (d70 η x₁ x₂)):=by
 unfold Function.uncurry d70 lam
 refine (((measurable_const.mul measurable_snd).add
  (measurable_const.mul (measurable_const.sub measurable_snd))).inv.mul
  ((d45 x₁).comp measurable_fst)).mul ?_
 exact (d45 x₂).comp
  ((((measurable_const.mul measurable_snd).add
   (measurable_const.mul (measurable_const.sub measurable_snd)))).mul measurable_fst)
private lemma d39 (η x₁ x₂:ℝ) :
  Measurable (Function.uncurry (d72 η x₁ x₂)):=by
 refine (d38 η x₁ x₂).sub ?_
 unfold d71 d67 d68 d69 lam
 fun_prop
lemma d17 {η x₁ x₂:ℝ} (hη:1 < η)
  (hx₁0:0 < x₁) (hx₁1:x₁ ≤ 1) (hx₂0:0 < x₂) (hx₂1:x₂ ≤ 1) :
  DifferentiableOn ℂ (d62 η x₁ x₂) ({s:ℂ | -1/4 < s.re} \ {1/2,1}):=by
 have hη0:0 < η:=by linarith
 have hlam_diff:∀ v₁ v₂:ℝ,|lam η v₁-lam η v₂| ≤ η*|v₁-v₂|:=fun v₁ v₂=>by
  have heq:lam η v₁-lam η v₂=(η-η⁻¹)*(v₁-v₂):=by simp [lam];ring
  have hη_ge:η⁻¹ ≤ η:=le_trans (inv_le_one_of_one_le₀ hη.le) hη.le
  rw [heq,abs_mul,abs_of_nonneg (sub_nonneg.mpr hη_ge)]
  have:η-η⁻¹ ≤ η:=by linarith [inv_pos.mpr hη0]
  gcongr
 have hinv_lip:∀ v₁∈Icc (0:ℝ) 1,∀ v₂∈Icc (0:ℝ) 1,
   |(lam η v₁)⁻¹-(lam η v₂)⁻¹| ≤ η^3*|v₁-v₂|:=fun v₁ hv₁ v₂ hv₂=>by
  have h1:=d32 (inv_pos.mpr hη0) (d57 hη hv₁).1 (d57 hη hv₂).1
  have h2 : |lam η v₁-lam η v₂|/(η⁻¹)^2=η^2*|lam η v₁-lam η v₂|:=by rw [inv_pow,div_inv_eq_mul,mul_comm]
  rw [h2] at h1
  calc
   |(lam η v₁)⁻¹-(lam η v₂)⁻¹| ≤ η^2*|lam η v₁-lam η v₂|:=h1
   _ ≤ η^2*(η*|v₁-v₂|):=by gcongr;exact hlam_diff v₁ v₂
   _=η^3*|v₁-v₂|:=by ring
 have hinv_le:∀ v∈Icc (0:ℝ) 1,|(lam η v)⁻¹| ≤ η:=fun v hv=>by
  have hl0:=d64 hη hv
  rw [abs_of_pos (inv_pos.mpr hl0),inv_le_comm₀ hl0 hη0];exact (d57 hη hv).1
 have hc0_diff:DifferentiableOn ℂ (d56 (d67 η)) {s:ℂ | -1/4 < s.re} :=
  d7 (M:=η) (L:=η^3) (by unfold d67 lam;fun_prop) hη0.le (by positivity)
   hinv_le
   (fun v hv=>by simpa [d67,sub_zero,abs_of_nonneg hv.1] using hinv_lip v ⟨hv.1,by linarith [hv.2]⟩ 0 ⟨le_rfl,zero_le_one⟩)
   (fun v hv=>by
    have h:=hinv_lip (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩ 1 ⟨zero_le_one,le_rfl⟩
    have hv_eq : |1-v-1|=v:=by rw [show (1-v-1:ℝ)=-v by ring,abs_neg,abs_of_nonneg hv.1]
    rw [hv_eq] at h
    exact h)
 have hc1_diff:DifferentiableOn ℂ (d56 (d68 η x₁ x₂)) {s:ℂ | -1/4 < s.re}:=by
  have hB1_1:=d58 hx₁0.le hx₁1
  have hB1_2:=d58 hx₂0.le hx₂1
  refine d7 (by unfold d68 lam;fun_prop)
   (by positivity:0 ≤ η+1) (by positivity:0 ≤ η^3) ?_ ?_ ?_
  ·
   intro v hv
   simp only [d68]
   have ht:=abs_sub (-B1 x₁*(lam η v)⁻¹) (B1 x₂)
   rw [abs_mul,abs_neg] at ht
   have h1 : |B1 x₁| * |(lam η v)⁻¹| ≤ η:=by
    calc
     |B1 x₁| * |(lam η v)⁻¹| ≤ (1/2)*η:=by gcongr;exact hinv_le v hv
     _ ≤ η:=by linarith
   linarith
  ·
   intro v hv
   have heq:d68 η x₁ x₂ v-d68 η x₁ x₂ 0=-B1 x₁*((lam η v)⁻¹-(lam η 0)⁻¹):=by simp [d68];ring
   rw [heq,abs_mul,abs_neg]
   have h1:=hinv_lip v ⟨hv.1,by linarith [hv.2]⟩ 0 ⟨le_rfl,zero_le_one⟩
   simp only [sub_zero,abs_of_nonneg hv.1] at h1
   calc
    |B1 x₁| * |(lam η v)⁻¹-(lam η 0)⁻¹| ≤ 1*(η^3*v):=by
      have : |B1 x₁| ≤ 1:=by linarith
      gcongr
    _=η^3*v:=one_mul _
  ·
   intro v hv
   have heq:d68 η x₁ x₂ (1-v)-d68 η x₁ x₂ 1=-B1 x₁*((lam η (1-v))⁻¹-(lam η 1)⁻¹):=by simp [d68];ring
   rw [heq,abs_mul,abs_neg]
   have h1:=hinv_lip (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩ 1 ⟨zero_le_one,le_rfl⟩
   have hv_eq : |1-v-1|=v:=by rw [show (1-v-1:ℝ)=-v by ring,abs_neg,abs_of_nonneg hv.1]
   rw [hv_eq] at h1
   calc
    |B1 x₁| * |(lam η (1-v))⁻¹-(lam η 1)⁻¹| ≤ 1*(η^3*v):=by
      have : |B1 x₁| ≤ 1:=by linarith
      gcongr
    _=η^3*v:=one_mul _
 have hc2_diff:DifferentiableOn ℂ (d56 (d69 η x₁ x₂)) {s:ℂ | -1/4 < s.re}:=by
  have hB1_1:=d58 hx₁0.le hx₁1
  have hB2_1:=d59 hx₁0.le hx₁1
  have hB1_2:=d58 hx₂0.le hx₂1
  have hB2_2:=d59 hx₂0.le hx₂1
  refine d7 (by unfold d69 lam;fun_prop)
   (by positivity:0 ≤ 2*η+1) (by positivity:0 ≤ η^3+η) ?_ ?_ ?_
  ·
   intro v hv
   simp only [d69]
   have t1:=abs_add_le (B2 x₁/2*(lam η v)⁻¹+B1 x₁*B1 x₂) (B2 x₂/2*lam η v)
   have t2:=abs_add_le (B2 x₁/2*(lam η v)⁻¹) (B1 x₁*B1 x₂)
   have h1 : |B2 x₁/2*(lam η v)⁻¹| ≤ η:=by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2)]
    calc
     |B2 x₁|/2*|(lam η v)⁻¹| ≤ (1/6)/2*η:=by gcongr;exact hinv_le v hv
     _ ≤ η:=by linarith
   have h2 : |B1 x₁*B1 x₂| ≤ 1:=by
    rw [abs_mul]
    calc
     |B1 x₁| * |B1 x₂| ≤ (1/2)*(1/2):=by gcongr
     _ ≤ 1:=by norm_num
   have h3 : |B2 x₂/2*lam η v| ≤ η:=by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2),abs_of_pos (d64 hη hv)]
    calc
     |B2 x₂|/2*lam η v ≤ (1/6)/2*η :=
       mul_le_mul (by linarith) (d57 hη hv).2 (d64 hη hv).le (by norm_num)
     _ ≤ η:=by linarith
   linarith
  ·
   intro v hv
   have heq:d69 η x₁ x₂ v-d69 η x₁ x₂ 0 =
     B2 x₁/2*((lam η v)⁻¹-(lam η 0)⁻¹)+B2 x₂/2*(lam η v-lam η 0):=by
    simp [d69];ring
   rw [heq]
   have ht:=abs_add_le (B2 x₁/2*((lam η v)⁻¹-(lam η 0)⁻¹)) (B2 x₂/2*(lam η v-lam η 0))
   have h1:=hinv_lip v ⟨hv.1,by linarith [hv.2]⟩ 0 ⟨le_rfl,zero_le_one⟩
   have h2:=hlam_diff v 0
   simp only [sub_zero,abs_of_nonneg hv.1] at h1 h2
   have ha : |B2 x₁/2*((lam η v)⁻¹-(lam η 0)⁻¹)| ≤ η^3*v:=by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2)]
    calc
     |B2 x₁|/2*|(lam η v)⁻¹-(lam η 0)⁻¹| ≤ 1*(η^3*v):=by
       have : |B2 x₁|/2 ≤ 1:=by linarith
       gcongr
     _=η^3*v:=one_mul _
   have hb : |B2 x₂/2*(lam η v-lam η 0)| ≤ η*v:=by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2)]
    calc
     |B2 x₂|/2*|lam η v-lam η 0| ≤ 1*(η*v):=by
       have : |B2 x₂|/2 ≤ 1:=by linarith
       gcongr
     _=η*v:=one_mul _
   linarith
  ·
   intro v hv
   have heq:d69 η x₁ x₂ (1-v)-d69 η x₁ x₂ 1 =
     B2 x₁/2*((lam η (1-v))⁻¹-(lam η 1)⁻¹)+B2 x₂/2*(lam η (1-v)-lam η 1):=by
    simp [d69];ring
   rw [heq]
   have ht:=abs_add_le (B2 x₁/2*((lam η (1-v))⁻¹-(lam η 1)⁻¹)) (B2 x₂/2*(lam η (1-v)-lam η 1))
   have h1:=hinv_lip (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩ 1 ⟨zero_le_one,le_rfl⟩
   have h2:=hlam_diff (1-v) 1
   have hv_eq : |1-v-1|=v:=by rw [show (1-v-1:ℝ)=-v by ring,abs_neg,abs_of_nonneg hv.1]
   rw [hv_eq] at h1 h2
   have ha : |B2 x₁/2*((lam η (1-v))⁻¹-(lam η 1)⁻¹)| ≤ η^3*v:=by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2)]
    calc
     |B2 x₁|/2*|(lam η (1-v))⁻¹-(lam η 1)⁻¹| ≤ 1*(η^3*v):=by
       have : |B2 x₁|/2 ≤ 1:=by linarith
       gcongr
     _=η^3*v:=one_mul _
   have hb : |B2 x₂/2*(lam η (1-v)-lam η 1)| ≤ η*v:=by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2)]
    calc
     |B2 x₂|/2*|lam η (1-v)-lam η 1| ≤ 1*(η*v):=by
       have : |B2 x₂|/2 ≤ 1:=by linarith
       gcongr
     _=η*v:=one_mul _
   linarith
 have hH_diff:DifferentiableOn ℂ (d61 (Ioc 0 1) (d72 η x₁ x₂)) {s:ℂ | -1/4 < s.re}:=by
  obtain ⟨C,hC_nn,hC_val,hC_lip⟩:=d48 hη hx₁0 hx₁1 hx₂0 hx₂1
  refine d15 measurableSet_Ioc (fun u hu=>hu.1) (d39 η x₁ x₂)
   ((d39 η x₁ x₂).comp (measurable_id.prodMk measurable_const))
   ((d39 η x₁ x₂).comp (measurable_id.prodMk measurable_const)) ?_
  intro s₀ hs₀
  set δ:ℝ:=(s₀.re+1/4)/2
  have hδ:0 < δ:=by dsimp [δ];linarith [show -1/4 < s₀.re from hs₀]
  set α:ℝ:=2*(s₀.re-δ)
  have hα : -1 < α:=by dsimp [α,δ];linarith [show -1/4 < s₀.re from hs₀]
  refine ⟨δ,hδ,fun u=>C*(u^α*(1+|Real.log u|)),
   (d0 zero_lt_one le_rfl hα).const_mul C,
   fun u hu=>mul_nonneg hC_nn (mul_nonneg (rpow_nonneg hu.1.le _) (by positivity)),
   ?_,?_,?_⟩
  ·
   intro s hs u hu v hv
   have hs_re:s₀.re-δ ≤ s.re:=by
    have h1 : |s.re-s₀.re| ≤ ‖s-s₀‖:=by simpa [sub_re] using abs_re_le_norm (s-s₀)
    have h2 : ‖s-s₀‖ < δ:=mem_ball_iff_norm.mp hs
    rw [abs_le] at h1;linarith
   have hu_pow:u^(2*s.re-3)*u^3 ≤ u^α:=by
    have h1:u^(2*s.re-3)*u^3=u^(2*s.re):=by rw [← rpow_natCast u 3,← rpow_add hu.1];norm_num
    rw [h1]
    exact rpow_le_rpow_of_exponent_ge hu.1 hu.2 (by dsimp [α];linarith)
   have hnn_u:0 ≤ u^(2*s.re-3)*(1+|Real.log u|) :=
    mul_nonneg (rpow_nonneg hu.1.le _) (by positivity)
   calc
    u^(2*s.re-3)*(1+|Real.log u|)*|d72 η x₁ x₂ u v|
     ≤ u^(2*s.re-3)*(1+|Real.log u|)*(C*u^3) :=
      mul_le_mul_of_nonneg_left (hC_val u hu v hv) hnn_u
    _=C*((u^(2*s.re-3)*u^3)*(1+|Real.log u|)):=by ring
    _ ≤ C*(u^α*(1+|Real.log u|)):=by gcongr
  ·
   intro s hs u hu v hv
   have hs_re:s₀.re-δ ≤ s.re:=by
    have h1 : |s.re-s₀.re| ≤ ‖s-s₀‖:=by simpa [sub_re] using abs_re_le_norm (s-s₀)
    have h2 : ‖s-s₀‖ < δ:=mem_ball_iff_norm.mp hs
    rw [abs_le] at h1;linarith
   have hu_pow:u^(2*s.re-3)*u^3 ≤ u^α:=by
    have h1:u^(2*s.re-3)*u^3=u^(2*s.re):=by rw [← rpow_natCast u 3,← rpow_add hu.1];norm_num
    rw [h1]
    exact rpow_le_rpow_of_exponent_ge hu.1 hu.2 (by dsimp [α];linarith)
   have hlip:=hC_lip u hu v ⟨hv.1,by linarith [hv.2]⟩ 0 ⟨le_rfl,zero_le_one⟩
   simp only [sub_zero,abs_of_nonneg hv.1] at hlip
   have hnn_u:0 ≤ u^(2*s.re-3)*(1+|Real.log u|) :=
    mul_nonneg (rpow_nonneg hu.1.le _) (by positivity)
   calc
    u^(2*s.re-3)*(1+|Real.log u|)*|d72 η x₁ x₂ u v-d72 η x₁ x₂ u 0|
     ≤ u^(2*s.re-3)*(1+|Real.log u|)*(C*u^3*v) :=
      mul_le_mul_of_nonneg_left hlip hnn_u
    _=C*((u^(2*s.re-3)*u^3)*(1+|Real.log u|))*v:=by ring
    _ ≤ C*(u^α*(1+|Real.log u|))*v:=by have:=hv.1;gcongr
  ·
   intro s hs u hu v hv
   have hs_re:s₀.re-δ ≤ s.re:=by
    have h1 : |s.re-s₀.re| ≤ ‖s-s₀‖:=by simpa [sub_re] using abs_re_le_norm (s-s₀)
    have h2 : ‖s-s₀‖ < δ:=mem_ball_iff_norm.mp hs
    rw [abs_le] at h1;linarith
   have hu_pow:u^(2*s.re-3)*u^3 ≤ u^α:=by
    have h1:u^(2*s.re-3)*u^3=u^(2*s.re):=by rw [← rpow_natCast u 3,← rpow_add hu.1];norm_num
    rw [h1]
    exact rpow_le_rpow_of_exponent_ge hu.1 hu.2 (by dsimp [α];linarith)
   have hlip:=hC_lip u hu (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩ 1 ⟨zero_le_one,le_rfl⟩
   have hv_eq : |1-v-1|=v:=by rw [show (1-v-1:ℝ)=-v by ring,abs_neg,abs_of_nonneg hv.1]
   rw [hv_eq] at hlip
   have hnn_u:0 ≤ u^(2*s.re-3)*(1+|Real.log u|) :=
    mul_nonneg (rpow_nonneg hu.1.le _) (by positivity)
   calc
    u^(2*s.re-3)*(1+|Real.log u|)*|d72 η x₁ x₂ u (1-v)-d72 η x₁ x₂ u 1|
     ≤ u^(2*s.re-3)*(1+|Real.log u|)*(C*u^3*v) :=
      mul_le_mul_of_nonneg_left hlip hnn_u
    _=C*((u^(2*s.re-3)*u^3)*(1+|Real.log u|))*v:=by ring
    _ ≤ C*(u^α*(1+|Real.log u|))*v:=by have:=hv.1;gcongr
 have hF_diff:DifferentiableOn ℂ (d61 (Ioi 1) (d70 η x₁ x₂)) {s:ℂ | -1/4 < s.re}:=by
  obtain ⟨C,hC_nn,hC_val,hC_lip⟩:=d37 hη hx₁0 hx₁1 hx₂0 hx₂1
  refine d15 measurableSet_Ioi (fun u hu=>lt_trans zero_lt_one hu)
   (d38 η x₁ x₂)
   ((d38 η x₁ x₂).comp (measurable_id.prodMk measurable_const))
   ((d38 η x₁ x₂).comp (measurable_id.prodMk measurable_const)) ?_
  intro s₀ _
  set M:ℝ:=2*(s₀.re+1)
  refine ⟨1,zero_lt_one,fun u=>C*(u^M*(1+|Real.log u|)*Real.exp (-x₁*u)),
   (d2 hx₁0).const_mul C,
   fun u hu=>mul_nonneg hC_nn (mul_nonneg (mul_nonneg (rpow_nonneg (lt_trans zero_lt_one hu).le _) (by positivity)) (exp_pos _).le),
   ?_,?_,?_⟩
  ·
   intro s hs u hu v hv
   have hu0:0 < u:=lt_trans zero_lt_one hu
   have hs_re:2*s.re ≤ M:=by
    have h1 : |s.re-s₀.re| ≤ ‖s-s₀‖:=by simpa [sub_re] using abs_re_le_norm (s-s₀)
    have h2 : ‖s-s₀‖ < 1:=mem_ball_iff_norm.mp hs
    rw [abs_le] at h1;dsimp [M];linarith
   have hu_pow:u^(2*s.re-3)*u^3 ≤ u^M:=by
    have h1:u^(2*s.re-3)*u^3=u^(2*s.re):=by rw [← rpow_natCast u 3,← rpow_add hu0];norm_num
    rw [h1];exact Real.rpow_le_rpow_of_exponent_le hu.out.le hs_re
   calc
    u^(2*s.re-3)*(1+|Real.log u|)*|d70 η x₁ x₂ u v|
     ≤ u^(2*s.re-3)*(1+|Real.log u|)*(C*u^3*Real.exp (-x₁*u)):=by
      have:=hC_val u hu v hv;gcongr
    _=C*((u^(2*s.re-3)*u^3)*(1+|Real.log u|)*Real.exp (-x₁*u)):=by ring
    _ ≤ C*(u^M*(1+|Real.log u|)*Real.exp (-x₁*u)):=by gcongr
  ·
   intro s hs u hu v hv
   have hu0:0 < u:=lt_trans zero_lt_one hu
   have hs_re:2*s.re ≤ M:=by
    have h1 : |s.re-s₀.re| ≤ ‖s-s₀‖:=by simpa [sub_re] using abs_re_le_norm (s-s₀)
    have h2 : ‖s-s₀‖ < 1:=mem_ball_iff_norm.mp hs
    rw [abs_le] at h1;dsimp [M];linarith
   have hu_pow:u^(2*s.re-3)*u^3 ≤ u^M:=by
    have h1:u^(2*s.re-3)*u^3=u^(2*s.re):=by rw [← rpow_natCast u 3,← rpow_add hu0];norm_num
    rw [h1];exact Real.rpow_le_rpow_of_exponent_le hu.out.le hs_re
   have hlip:=hC_lip u hu v ⟨hv.1,by linarith [hv.2]⟩ 0 ⟨le_rfl,zero_le_one⟩
   simp only [sub_zero,abs_of_nonneg hv.1] at hlip
   calc
    u^(2*s.re-3)*(1+|Real.log u|)*|d70 η x₁ x₂ u v-d70 η x₁ x₂ u 0|
     ≤ u^(2*s.re-3)*(1+|Real.log u|)*(C*u^3*Real.exp (-x₁*u)*v):=by gcongr
    _=C*((u^(2*s.re-3)*u^3)*(1+|Real.log u|)*Real.exp (-x₁*u))*v:=by ring
    _ ≤ C*(u^M*(1+|Real.log u|)*Real.exp (-x₁*u))*v:=by have:=hv.1;gcongr
  ·
   intro s hs u hu v hv
   have hu0:0 < u:=lt_trans zero_lt_one hu
   have hs_re:2*s.re ≤ M:=by
    have h1 : |s.re-s₀.re| ≤ ‖s-s₀‖:=by simpa [sub_re] using abs_re_le_norm (s-s₀)
    have h2 : ‖s-s₀‖ < 1:=mem_ball_iff_norm.mp hs
    rw [abs_le] at h1;dsimp [M];linarith
   have hu_pow:u^(2*s.re-3)*u^3 ≤ u^M:=by
    have h1:u^(2*s.re-3)*u^3=u^(2*s.re):=by rw [← rpow_natCast u 3,← rpow_add hu0];norm_num
    rw [h1];exact Real.rpow_le_rpow_of_exponent_le hu.out.le hs_re
   have hlip:=hC_lip u hu (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩ 1 ⟨zero_le_one,le_rfl⟩
   have hv_eq : |1-v-1|=v:=by rw [show (1-v-1:ℝ)=-v by ring,abs_neg,abs_of_nonneg hv.1]
   rw [hv_eq] at hlip
   calc
    u^(2*s.re-3)*(1+|Real.log u|)*|d70 η x₁ x₂ u (1-v)-d70 η x₁ x₂ u 1|
     ≤ u^(2*s.re-3)*(1+|Real.log u|)*(C*u^3*Real.exp (-x₁*u)*v):=by gcongr
    _=C*((u^(2*s.re-3)*u^3)*(1+|Real.log u|)*Real.exp (-x₁*u))*v:=by ring
    _ ≤ C*(u^M*(1+|Real.log u|)*Real.exp (-x₁*u))*v:=by have:=hv.1;gcongr
 set Ω:Set ℂ:={s:ℂ | -1/4 < s.re} \ {1/2,1}
 have hsub:Ω ⊆ {s:ℂ | -1/4 < s.re}:=Set.sdiff_subset
 have hd0:DifferentiableOn ℂ (fun s:ℂ=>d56 (d67 η) s/(2*s-2)) Ω:=by
  refine (hc0_diff.mono hsub).div ((differentiableOn_const 2 |>.mul differentiableOn_id).sub (differentiableOn_const 2)) ?_
  intro s hs
  have hne1:s≠1:=fun h=>hs.2 (by simp [h])
  intro h0;apply hne1;linear_combination h0/2
 have hd1:DifferentiableOn ℂ (fun s:ℂ=>d56 (d68 η x₁ x₂) s/(2*s-1)) Ω:=by
  refine (hc1_diff.mono hsub).div ((differentiableOn_const 2 |>.mul differentiableOn_id).sub (differentiableOn_const 1)) ?_
  intro s hs
  have hne:s≠1/2:=fun h=>hs.2 (by simp [h])
  intro h0;apply hne;linear_combination h0/2
 exact ((differentiableOn_const (1/2:ℂ)).mul (hc2_diff.mono hsub)).add
  (differentiableOn_id.mul (((hd0.add hd1).add (hH_diff.mono hsub)).add (hF_diff.mono hsub)))
end ShintaniCone
namespace ShintaniCone
private lemma d25 {w:ℂ} (hw : -1 < w.re) :
  ∫ u in Ioc (0:ℝ) 1,(u:ℂ)^w=(w+1)⁻¹:=by
 have hne:w+1≠0:=by
  intro h;have:=congrArg Complex.re h;simp at this;linarith
 rw [← intervalIntegral.integral_of_le zero_le_one]
 have h:=integral_cpow (a:=(0:ℝ)) (b:=1) (r:=w) (Or.inl hw)
 simpa [Complex.zero_cpow hne,one_div] using h
private lemma d49 {a b:ℝ} (hb:0 < b) :
  ∑' m:ℕ,Real.exp (-(a+(m:ℝ)*b))=Real.exp (-a)/(1-Real.exp (-b)):=by
 have hrew:(fun m:ℕ=>Real.exp (-(a+(m:ℝ)*b))) =
   fun m:ℕ=>Real.exp (-a)*(Real.exp (-b))^m:=by
  funext m;rw [← Real.exp_nat_mul,← Real.exp_add];congr 1;ring
 rw [hrew,tsum_mul_left,tsum_geometric_of_lt_one (exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)),
   div_eq_mul_inv]
set_option maxHeartbeats 800000 in
lemma d40 {η x₁ x₂:ℝ} (hη:1 < η)
  (hx₁0:0 < x₁) (hx₁1:x₁ ≤ 1) (hx₂0:0 < x₂) (hx₂1:x₂ ≤ 1)
  {s:ℂ} (hs:1 < s.re) :
  d62 η x₁ x₂ s=(Complex.Gamma (s+1))^2 *
   ∑' p:ℕ × ℕ,(((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η) *
    (((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η⁻¹)):ℂ)^(-s):=by
 have hs0:0 < s.re:=lt_trans zero_lt_one hs
 have hs_ne:s≠0:=fun h=>by rw [h,zero_re] at hs0;exact lt_irrefl _ hs0
 have hη0:0 < η:=by linarith
 have hηinv0:0 < η⁻¹:=inv_pos.mpr hη0
 let term:ℕ × ℕ->ℝ × ℝ->ℂ:=fun p q =>
  (q.1:ℂ)^(2*s-1)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1) *
   Complex.exp (-(((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η q.2))*q.1:ℝ))
 have hterm_eq:∀ p:ℕ × ℕ,
   Complex.Gamma s^2*(((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η) *
    (((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η⁻¹)):ℂ)^(-s) =
   ∫ q in Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1,term p q:=by
  intro ⟨m,n⟩
  have hA:0 < ((m:ℝ)+x₁)+((n:ℝ)+x₂)*η:=by positivity
  have hB:0 < ((m:ℝ)+x₁)+((n:ℝ)+x₂)*η⁻¹:=by positivity
  have h:=d16 hA hB hs0
  rw [ofReal_mul] at h
  convert h using 2
  · push_cast;rfl
  · ext ⟨u,v⟩;simp only [term,lam];congr 3;ring
 have hsum_pt:∀ q∈Ioi (0:ℝ) ×ˢ Ioo (0:ℝ) 1,
   (∑' p:ℕ × ℕ,term p q) =
   (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1) *
    (d70 η x₁ x₂ q.1 q.2:ℂ):=by
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  have hu0:0 < u:=hu
  have hl0:0 < lam η v:=d64 hη ⟨hv.1.le,hv.2.le⟩
  have hlu0:0 < lam η v*u:=mul_pos hl0 hu0
  have htsum_real:(∑' p:ℕ × ℕ,
    Real.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η v)*u))) =
    (Real.exp (-x₁*u)/(1-Real.exp (-u))) *
    (Real.exp (-x₂*(lam η v*u))/(1-Real.exp (-(lam η v*u)))):=by
   have hfac:∀ p:ℕ × ℕ,
     Real.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η v)*u)) =
     Real.exp (-(x₁*u+(p.1:ℝ)*u)) *
     Real.exp (-(x₂*(lam η v*u)+(p.2:ℝ)*(lam η v*u))):=by
    rintro ⟨m,n⟩;rw [← Real.exp_add];congr 1;ring
   simp_rw [hfac]
   have h1:Summable (fun m:ℕ=>Real.exp (-(x₁*u+(m:ℝ)*u))):=by
    have:(fun m:ℕ=>Real.exp (-(x₁*u+(m:ℝ)*u))) =
      fun m:ℕ=>Real.exp (-(x₁*u))*(Real.exp (-u))^m:=by
     funext m;rw [← Real.exp_nat_mul,← Real.exp_add];congr 1;ring
    rw [this]
    exact (summable_geometric_of_lt_one (exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu0))).mul_left _
   have h2:Summable (fun n:ℕ=>Real.exp (-(x₂*(lam η v*u)+(n:ℝ)*(lam η v*u)))):=by
    have:(fun n:ℕ=>Real.exp (-(x₂*(lam η v*u)+(n:ℝ)*(lam η v*u)))) =
      fun n:ℕ=>Real.exp (-(x₂*(lam η v*u)))*(Real.exp (-(lam η v*u)))^n:=by
     funext n;rw [← Real.exp_nat_mul,← Real.exp_add];congr 1;ring
    rw [this]
    exact (summable_geometric_of_lt_one (exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlu0))).mul_left _
   rw [← tsum_mul_tsum_of_summable_norm h1.norm h2.norm]
   rw [d49 hu0,d49 hlu0]
   congr 2 <;> ring
  have htsum_C:(∑' p:ℕ × ℕ,
    Complex.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η v)*u:ℝ))) =
    (((Real.exp (-x₁*u)/(1-Real.exp (-u))) *
     (Real.exp (-x₂*(lam η v*u))/(1-Real.exp (-(lam η v*u)))):ℝ):ℂ):=by
   have hof:(fun p:ℕ × ℕ =>
     Complex.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η v)*u:ℝ))) =
     fun p:ℕ × ℕ=>((Real.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η v)*u)):ℝ):ℂ):=by
    funext p;rw [Complex.ofReal_exp,ofReal_neg]
   rw [hof,← Complex.ofReal_tsum,htsum_real]
  simp only [term]
  rw [tsum_mul_left,htsum_C]
  have hF_val:(d70 η x₁ x₂ u v:ℝ) =
    u^2*((Real.exp (-x₁*u)/(1-Real.exp (-u))) *
     (Real.exp (-x₂*(lam η v*u))/(1-Real.exp (-(lam η v*u))))):=by
   simp only [d70,phi,hu0.ne',hlu0.ne',↓reduceIte]
   field_simp [hl0.ne',(d28 hu0).ne',(d28 hlu0).ne']
  have hu_ne:(u:ℂ)≠0:=ofReal_ne_zero.mpr hu0.ne'
  have hpow:(u:ℂ)^(2*s-3)*((u^2:ℝ):ℂ)=(u:ℂ)^(2*s-1):=by
   rw [ofReal_pow,← cpow_natCast (u:ℂ) 2,← cpow_add _ _ hu_ne]
   congr 1;norm_num;ring
  rw [hF_val,ofReal_mul (u^2)]
  calc
   (u:ℂ)^(2*s-1)*(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1) *
     (((Real.exp (-x₁*u)/(1-Real.exp (-u))) *
      (Real.exp (-x₂*(lam η v*u))/(1-Real.exp (-(lam η v*u)))):ℝ):ℂ)
    = ((u:ℂ)^(2*s-3)*((u^2:ℝ):ℂ))*(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1) *
     (((Real.exp (-x₁*u)/(1-Real.exp (-u))) *
      (Real.exp (-x₂*(lam η v*u))/(1-Real.exp (-(lam η v*u)))):ℝ):ℂ):=by
     rw [hpow]
   _=(u:ℂ)^(2*s-3)*(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1) *
     (((u^2:ℝ):ℂ)*(((Real.exp (-x₁*u)/(1-Real.exp (-u))) *
      (Real.exp (-x₂*(lam η v*u))/(1-Real.exp (-(lam η v*u)))):ℝ):ℂ)):=by ring
 have hF_dom_Ioc:∃ M₁:ℝ,0 ≤ M₁ ∧ ∀ u∈Ioc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,
   |d70 η x₁ x₂ u v| ≤ M₁:=by
  refine ⟨η*2*(1+η),by positivity,fun u hu v hv=>?_⟩
  have hl0:=d64 hη hv
  have hinv:(lam η v)⁻¹ ≤ η:=by rw [inv_le_comm₀ hl0 hη0];exact (d57 hη hv).1
  have h1:=d43 hx₁0.le hx₁1 hu.1 hu.2
  have hlu0:0 < lam η v*u:=mul_pos hl0 hu.1
  have hlu_le:lam η v*u ≤ η:=by nlinarith [(d57 hη hv).2,hu.2]
  have h2:=d43 hx₂0.le hx₂1 hlu0 hlu_le
  simp only [d70,abs_mul,abs_of_pos (inv_pos.mpr hl0)]
  calc
   (lam η v)⁻¹*|phi x₁ u| * |phi x₂ (lam η v*u)|
    ≤ η*(1+1)*(1+η):=by gcongr
   _=η*2*(1+η):=by norm_num
 obtain ⟨M₁,hM₁_nn,hM₁⟩:=hF_dom_Ioc
 obtain ⟨C₂,hC₂_nn,hC₂,_⟩:=d37 hη hx₁0 hx₁1 hx₂0 hx₂1
 have hint_V:IntegrableOn (fun v:ℝ=>v^(s.re-1)*(1-v)^(s.re-1)) (Ioc 0 1) volume:=by
  have h1:IntegrableOn (fun _:ℝ=>(1:ℝ)) (Ioc 0 1) volume:=integrableOn_const (by simp)
  refine h1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have hv0:0 < v:=hv.1
  have h1v0:0 ≤ 1-v:=by linarith [hv.2]
  rw [norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg hv0.le _) (rpow_nonneg h1v0 _))]
  have ha:v^(s.re-1) ≤ 1:=Real.rpow_le_one hv0.le hv.2 (by linarith)
  have hb:(1-v)^(s.re-1) ≤ 1:=Real.rpow_le_one h1v0 (by linarith [hv.1]) (by linarith)
  nlinarith [rpow_nonneg hv0.le (s.re-1)]
 have hint_U_Ioc:IntegrableOn (fun u:ℝ=>M₁*u^(2*s.re-3)) (Ioc 0 1) volume :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
   (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2*s.re-3))).const_mul M₁
 have hint_U_Ioi:IntegrableOn (fun u:ℝ=>C₂*(u^(2*s.re)*(1+|Real.log u|)*Real.exp (-x₁*u)))
   (Ioi 1) volume :=
  (d2 (M:=2*s.re) hx₁0).const_mul C₂
 have hF_int_Ioc:IntegrableOn (fun q:ℝ × ℝ =>
   (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ))
   (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
  have hprod:IntegrableOn (fun q:ℝ × ℝ =>
    (M₁*q.1^(2*s.re-3))*(q.2^(s.re-1)*(1-q.2)^(s.re-1)))
    (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
   rw [IntegrableOn,← Measure.prod_restrict];exact hint_U_Ioc.mul_prod hint_V
  have hres_oo:(volume.prod volume).restrict (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1) =
    (volume.prod volume).restrict (Ioc (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1):=by
   rw [← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [IntegrableOn,hres_oo] at hprod ⊢
  refine hprod.mono' (Measurable.aestronglyMeasurable (by
   exact ((((measurable_ofReal.comp measurable_fst).pow_const _).mul
    ((measurable_ofReal.comp measurable_snd).pow_const _)).mul
    ((measurable_ofReal.comp (measurable_const.sub measurable_snd)).pow_const _)).mul
    (measurable_ofReal.comp (d38 η x₁ x₂)))) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with q hq
  have hre2:(2*s-3).re=2*s.re-3:=by simp
  have hre1:(s-1).re=s.re-1:=by simp
  rw [norm_mul,norm_mul,norm_mul,d27 hq.1.1,d27 hq.2.1,
    d27 (by linarith [hq.2.2]),norm_real,norm_eq_abs,hre2,hre1]
  have hF:=hM₁ q.1 hq.1 q.2 ⟨hq.2.1.le,hq.2.2.le⟩
  calc
   q.1^(2*s.re-3)*q.2^(s.re-1)*(1-q.2)^(s.re-1)*|d70 η x₁ x₂ q.1 q.2|
    = (|d70 η x₁ x₂ q.1 q.2| * q.1^(2*s.re-3))*(q.2^(s.re-1)*(1-q.2)^(s.re-1)):=by ring
   _ ≤ (M₁*q.1^(2*s.re-3))*(q.2^(s.re-1)*(1-q.2)^(s.re-1)):=by
     have hnn1:0 ≤ q.1^(2*s.re-3):=rpow_nonneg hq.1.1.le _
     have hnn2:0 ≤ q.2^(s.re-1)*(1-q.2)^(s.re-1) :=
      mul_nonneg (rpow_nonneg hq.2.1.le _) (rpow_nonneg (by linarith [hq.2.2]) _)
     gcongr
 have hF_int_Ioi:IntegrableOn (fun q:ℝ × ℝ =>
   (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ))
   (Ioi 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
  have hprod:IntegrableOn (fun q:ℝ × ℝ =>
    (C₂*(q.1^(2*s.re)*(1+|Real.log q.1|)*Real.exp (-x₁*q.1))) *
    (q.2^(s.re-1)*(1-q.2)^(s.re-1)))
    (Ioi 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
   rw [IntegrableOn,← Measure.prod_restrict];exact hint_U_Ioi.mul_prod hint_V
  have hres_oo:(volume.prod volume).restrict (Ioi (1:ℝ) ×ˢ Ioc (0:ℝ) 1) =
    (volume.prod volume).restrict (Ioi (1:ℝ) ×ˢ Ioo (0:ℝ) 1):=by
   rw [← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [IntegrableOn,hres_oo] at hprod ⊢
  refine hprod.mono' (Measurable.aestronglyMeasurable (by
   exact ((((measurable_ofReal.comp measurable_fst).pow_const _).mul
    ((measurable_ofReal.comp measurable_snd).pow_const _)).mul
    ((measurable_ofReal.comp (measurable_const.sub measurable_snd)).pow_const _)).mul
    (measurable_ofReal.comp (d38 η x₁ x₂)))) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
  have hu0:0 < q.1:=lt_trans zero_lt_one hq.1
  have hre2:(2*s-3).re=2*s.re-3:=by simp
  have hre1:(s-1).re=s.re-1:=by simp
  rw [norm_mul,norm_mul,norm_mul,d27 hu0,d27 hq.2.1,
    d27 (by linarith [hq.2.2]),norm_real,norm_eq_abs,hre2,hre1]
  have hF:=hC₂ q.1 hq.1 q.2 ⟨hq.2.1.le,hq.2.2.le⟩
  have hpow:q.1^(2*s.re-3)*q.1^3=q.1^(2*s.re):=by rw [← rpow_natCast q.1 3,← rpow_add hu0];norm_num
  have h1log:1 ≤ 1+|Real.log q.1|:=by linarith [abs_nonneg (Real.log q.1)]
  have hnnU:0 ≤ q.1^(2*s.re-3):=rpow_nonneg hu0.le _
  have hnnV:0 ≤ q.2^(s.re-1)*(1-q.2)^(s.re-1) :=
   mul_nonneg (rpow_nonneg hq.2.1.le _) (rpow_nonneg (by linarith [hq.2.2]) _)
  have hstep:q.1^(2*s.re-3)*|d70 η x₁ x₂ q.1 q.2| ≤
    C₂*(q.1^(2*s.re)*(1+|Real.log q.1|)*Real.exp (-x₁*q.1)):=by
   calc
    q.1^(2*s.re-3)*|d70 η x₁ x₂ q.1 q.2|
     ≤ q.1^(2*s.re-3)*(C₂*q.1^3*Real.exp (-x₁*q.1)):=by gcongr
    _=C₂*((q.1^(2*s.re-3)*q.1^3)*1*Real.exp (-x₁*q.1)):=by ring
    _ ≤ C₂*(q.1^(2*s.re)*(1+|Real.log q.1|)*Real.exp (-x₁*q.1)):=by
      rw [hpow];have:0 ≤ q.1^(2*s.re):=rpow_nonneg hu0.le _
      have:0 ≤ Real.exp (-x₁*q.1):=(exp_pos _).le
      gcongr
  calc
   q.1^(2*s.re-3)*q.2^(s.re-1)*(1-q.2)^(s.re-1)*|d70 η x₁ x₂ q.1 q.2|
    = (q.1^(2*s.re-3)*|d70 η x₁ x₂ q.1 q.2|)*(q.2^(s.re-1)*(1-q.2)^(s.re-1)):=by ring
   _ ≤ (C₂*(q.1^(2*s.re)*(1+|Real.log q.1|)*Real.exp (-x₁*q.1))) *
     (q.2^(s.re-1)*(1-q.2)^(s.re-1)):=by gcongr
 have hF_int_all:IntegrableOn (fun q:ℝ × ℝ =>
   (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ))
   (Ioi 0 ×ˢ Ioc 0 1) (volume.prod volume):=by
  have hun:Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1=(Ioc 0 1 ×ˢ Ioc 0 1) ∪ (Ioi 1 ×ˢ Ioc 0 1):=by rw [← Set.union_prod,Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [hun,integrableOn_union];exact ⟨hF_int_Ioc,hF_int_Ioi⟩
 have hswap_tsum:(∑' p:ℕ × ℕ,∫ q in Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1,term p q) =
   ∫ q in Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1,
    (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ):=by
  have hres_oo:(volume:Measure (ℝ × ℝ)).restrict (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1) =
    (volume:Measure (ℝ × ℝ)).restrict (Ioi (0:ℝ) ×ˢ Ioo (0:ℝ) 1):=by
   rw [Measure.volume_eq_prod,← Measure.prod_restrict,← Measure.prod_restrict,
     Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have htsum_eq:=MeasureTheory.integral_tsum (μ:=(volume:Measure (ℝ × ℝ)).restrict (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1))
   (f:=term) (fun p=>Measurable.aestronglyMeasurable (by
    refine (((measurable_ofReal.comp measurable_fst).pow_const _).mul
     ((measurable_ofReal.comp measurable_snd).pow_const _)).mul
     ((measurable_ofReal.comp (measurable_const.sub measurable_snd)).pow_const _) |>.mul ?_
    exact Complex.continuous_exp.measurable.comp
     ((measurable_ofReal.comp (by unfold lam;fun_prop)).neg))) ?_
  ·
   rw [← htsum_eq,hres_oo]
   refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq=>hsum_pt q hq
  ·
   rw [← lintegral_tsum (fun p=>(Measurable.enorm (by
    refine (((measurable_ofReal.comp measurable_fst).pow_const _).mul
     ((measurable_ofReal.comp measurable_snd).pow_const _)).mul
     ((measurable_ofReal.comp (measurable_const.sub measurable_snd)).pow_const _) |>.mul ?_
    exact Complex.continuous_exp.measurable.comp
     ((measurable_ofReal.comp (by unfold lam;fun_prop)).neg))).aemeasurable)]
   have hfin:(∫⁻ q in Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1,
     ‖(q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1) *
      (d70 η x₁ x₂ q.1 q.2:ℂ)‖ₑ) < ⊤:=by
    rw [Measure.volume_eq_prod]
    exact hF_int_all.2
   refine ne_of_lt (lt_of_le_of_lt ?_ hfin)
   rw [hres_oo]
   refine lintegral_mono_ae ?_
   filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
   have hphase:∀ p:ℕ × ℕ,‖term p q‖ₑ =
     ‖(q.1:ℂ)^(2*s-1)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)‖ₑ *
     ENNReal.ofReal (Real.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η q.2)*q.1))):=by
    intro p
    simp only [term,enorm_mul]
    congr 1
    rw [← ofReal_norm,norm_exp]
    have:(-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η q.2)*q.1:ℝ):ℂ).re =
      -((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η q.2)*q.1):=by simp
    rw [this]
   simp_rw [hphase]
   rw [ENNReal.tsum_mul_left]
   have hsum_nn:(∑' p:ℕ × ℕ,
     ENNReal.ofReal (Real.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η q.2)*q.1)))) =
     ENNReal.ofReal (q.1^(-2:ℝ)*d70 η x₁ x₂ q.1 q.2):=by
    have hu0:0 < q.1:=hq.1
    have hl0:0 < lam η q.2:=d64 hη ⟨hq.2.1.le,hq.2.2.le⟩
    have hlu0:0 < lam η q.2*q.1:=mul_pos hl0 hu0
    have h1:Summable (fun m:ℕ=>Real.exp (-(x₁*q.1+(m:ℝ)*q.1))):=by
     have:(fun m:ℕ=>Real.exp (-(x₁*q.1+(m:ℝ)*q.1))) =
       fun m:ℕ=>Real.exp (-(x₁*q.1))*(Real.exp (-q.1))^m:=by
      funext m;rw [← Real.exp_nat_mul,← Real.exp_add];congr 1;ring
     rw [this]
     exact (summable_geometric_of_lt_one (exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu0))).mul_left _
    have h2:Summable (fun n:ℕ=>Real.exp (-(x₂*(lam η q.2*q.1)+(n:ℝ)*(lam η q.2*q.1)))):=by
     have:(fun n:ℕ=>Real.exp (-(x₂*(lam η q.2*q.1)+(n:ℝ)*(lam η q.2*q.1)))) =
       fun n:ℕ=>Real.exp (-(x₂*(lam η q.2*q.1)))*(Real.exp (-(lam η q.2*q.1)))^n:=by
      funext n;rw [← Real.exp_nat_mul,← Real.exp_add];congr 1;ring
     rw [this]
     exact (summable_geometric_of_lt_one (exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlu0))).mul_left _
    have hsumm:Summable (fun p:ℕ × ℕ =>
      Real.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η q.2)*q.1))):=by
     have hfac:(fun p:ℕ × ℕ=>Real.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η q.2)*q.1))) =
       fun p:ℕ × ℕ=>Real.exp (-(x₁*q.1+(p.1:ℝ)*q.1)) *
        Real.exp (-(x₂*(lam η q.2*q.1)+(p.2:ℝ)*(lam η q.2*q.1))):=by
      funext ⟨m,n⟩;rw [← Real.exp_add];congr 1;ring
     rw [hfac]
     exact Summable.mul_of_nonneg h1 h2 (fun _=>(exp_pos _).le) (fun _=>(exp_pos _).le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _=>(exp_pos _).le) hsumm]
    congr 1
    have hfac:∀ p:ℕ × ℕ,
      Real.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η q.2)*q.1)) =
      Real.exp (-(x₁*q.1+(p.1:ℝ)*q.1)) *
      Real.exp (-(x₂*(lam η q.2*q.1)+(p.2:ℝ)*(lam η q.2*q.1))):=by
     rintro ⟨m,n⟩;rw [← Real.exp_add];congr 1;ring
    simp_rw [hfac]
    rw [← tsum_mul_tsum_of_summable_norm h1.norm h2.norm,
      d49 hu0,d49 hlu0]
    simp only [d70,phi,hu0.ne',hlu0.ne',↓reduceIte]
    rw [show (-2:ℝ)=-((2:ℕ):ℝ) by norm_num,rpow_neg hu0.le,rpow_natCast]
    have h1e : -(x₁*q.1)=-x₁*q.1:=by ring
    have h2e : -(x₂*(lam η q.2*q.1))=-x₂*(lam η q.2*q.1):=by ring
    rw [h1e,h2e]
    field_simp [hu0.ne',hl0.ne',(d28 hu0).ne',(d28 hlu0).ne']
   rw [hsum_nn]
   have hu0:0 < q.1:=hq.1
   have hl0:0 < lam η q.2:=d64 hη ⟨hq.2.1.le,hq.2.2.le⟩
   have hlu0:0 < lam η q.2*q.1:=mul_pos hl0 hu0
   have hF_nn:0 ≤ d70 η x₁ x₂ q.1 q.2:=by
    simp only [d70,phi,hu0.ne',hlu0.ne',↓reduceIte]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hl0.le)
     (div_nonneg (mul_nonneg hu0.le (exp_pos _).le) (d28 hu0).le))
     (div_nonneg (mul_nonneg hlu0.le (exp_pos _).le) (d28 hlu0).le)
   rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
   apply le_of_eq;congr 1
   have hre1:(2*s-1).re=2*s.re-1:=by simp
   have hre3:(2*s-3).re=2*s.re-3:=by simp
   rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,
     d27 hu0,d27 hu0,hre1,hre3,
     norm_real,norm_eq_abs,abs_of_nonneg hF_nn]
   have hpow:q.1^(2*s.re-1)*q.1^(-2:ℝ)=q.1^(2*s.re-3):=by rw [← rpow_add hu0];congr 1;ring
   calc
    q.1^(2*s.re-1)*‖(q.2:ℂ)^(s-1)‖*‖((1-q.2:ℝ):ℂ)^(s-1)‖ *
      (q.1^(-2:ℝ)*d70 η x₁ x₂ q.1 q.2)
     = (q.1^(2*s.re-1)*q.1^(-2:ℝ))*‖(q.2:ℂ)^(s-1)‖ *
      ‖((1-q.2:ℝ):ℂ)^(s-1)‖*d70 η x₁ x₂ q.1 q.2:=by ring
    _=q.1^(2*s.re-3)*‖(q.2:ℂ)^(s-1)‖*‖((1-q.2:ℝ):ℂ)^(s-1)‖ *
      d70 η x₁ x₂ q.1 q.2:=by rw [hpow]
 have hc0_eq:d56 (d67 η) s =
   s*∫ v in Ioc (0:ℝ) 1,(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(d67 η v:ℂ) :=
  d19 (M:=η) (by unfold d67 lam;fun_prop) hη0.le
   (fun v hv=>by
    simp only [d67];rw [abs_of_pos (inv_pos.mpr (d64 hη hv)),inv_le_comm₀ (d64 hη hv) hη0]
    exact (d57 hη hv).1) hs0
 have hc1_eq:d56 (d68 η x₁ x₂) s =
   s*∫ v in Ioc (0:ℝ) 1,(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(d68 η x₁ x₂ v:ℂ):=by
  have hB1_1:=d58 hx₁0.le hx₁1
  have hB1_2:=d58 hx₂0.le hx₂1
  refine d19 (M:=η+1) (by unfold d68 lam;fun_prop) (by positivity) (fun v hv=>?_) hs0
  simp only [d68]
  have ht:=abs_sub (-B1 x₁*(lam η v)⁻¹) (B1 x₂)
  rw [abs_mul,abs_neg,abs_of_pos (inv_pos.mpr (d64 hη hv))] at ht
  have hinv:(lam η v)⁻¹ ≤ η:=by rw [inv_le_comm₀ (d64 hη hv) hη0];exact (d57 hη hv).1
  have hinv_nn:0 ≤ (lam η v)⁻¹:=inv_nonneg.mpr (d64 hη hv).le
  have h1 : |B1 x₁| * (lam η v)⁻¹ ≤ η:=by
   calc
    |B1 x₁| * (lam η v)⁻¹ ≤ (1/2)*η:=by gcongr
    _ ≤ η:=by linarith
  linarith
 have hc2_eq:d56 (d69 η x₁ x₂) s =
   s*∫ v in Ioc (0:ℝ) 1,(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(d69 η x₁ x₂ v:ℂ):=by
  have hB1_1:=d58 hx₁0.le hx₁1;have hB2_1:=d59 hx₁0.le hx₁1
  have hB1_2:=d58 hx₂0.le hx₂1;have hB2_2:=d59 hx₂0.le hx₂1
  refine d19 (M:=2*η+1) (by unfold d69 lam;fun_prop) (by positivity) (fun v hv=>?_) hs0
  simp only [d69]
  have t1:=abs_add_le (B2 x₁/2*(lam η v)⁻¹+B1 x₁*B1 x₂) (B2 x₂/2*lam η v)
  have t2:=abs_add_le (B2 x₁/2*(lam η v)⁻¹) (B1 x₁*B1 x₂)
  have hinv:(lam η v)⁻¹ ≤ η:=by rw [inv_le_comm₀ (d64 hη hv) hη0];exact (d57 hη hv).1
  have hinv_nn:0 ≤ (lam η v)⁻¹:=inv_nonneg.mpr (d64 hη hv).le
  have h1 : |B2 x₁/2*(lam η v)⁻¹| ≤ η:=by
   rw [abs_mul,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2),abs_of_pos (inv_pos.mpr (d64 hη hv))]
   calc
    |B2 x₁|/2*(lam η v)⁻¹ ≤ (1/6)/2*η:=by gcongr
    _ ≤ η:=by linarith
  have h2 : |B1 x₁*B1 x₂| ≤ 1:=by
   rw [abs_mul];calc |B1 x₁| * |B1 x₂| ≤ (1/2)*(1/2):=by gcongr
    _ ≤ 1:=by norm_num
  have h3 : |B2 x₂/2*lam η v| ≤ η:=by
   rw [abs_mul,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2),abs_of_pos (d64 hη hv)]
   calc
    |B2 x₂|/2*lam η v ≤ (1/6)/2*η :=
      mul_le_mul (by linarith) (d57 hη hv).2 (d64 hη hv).le (by norm_num)
    _ ≤ η:=by linarith
  linarith
 have hH_eq:d61 (Ioc 0 1) (d72 η x₁ x₂) s =
   s*∫ p in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(d72 η x₁ x₂ p.1 p.2:ℂ):=by
  obtain ⟨C,hC_nn,hC_val,_⟩:=d48 hη hx₁0 hx₁1 hx₂0 hx₂1
  refine d24 (domU:=fun u=>C*u^(2*s.re)) measurableSet_Ioc (fun u hu=>hu.1)
   (d39 η x₁ x₂)
   (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2*s.re))).const_mul C) hs0 ?_
  intro u hu v hv
  have hpow:u^(2*s.re-3)*u^3=u^(2*s.re):=by rw [← rpow_natCast u 3,← rpow_add hu.1];norm_num
  calc
   u^(2*s.re-3)*|d72 η x₁ x₂ u v|
    ≤ u^(2*s.re-3)*(C*u^3):=mul_le_mul_of_nonneg_left (hC_val u hu v hv) (rpow_nonneg hu.1.le _)
   _=C*(u^(2*s.re-3)*u^3):=by ring
   _=C*u^(2*s.re):=by rw [hpow]
 have hF_eq:d61 (Ioi 1) (d70 η x₁ x₂) s =
   s*∫ p in Ioi (1:ℝ) ×ˢ Ioc (0:ℝ) 1,
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ p.1 p.2:ℂ):=by
  refine d24
   (domU:=fun u=>C₂*(u^(2*s.re)*(1+|Real.log u|)*Real.exp (-x₁*u)))
   measurableSet_Ioi (fun u hu=>lt_trans zero_lt_one hu) (d38 η x₁ x₂)
   hint_U_Ioi hs0 ?_
  intro u hu v hv
  have hu0:0 < u:=lt_trans zero_lt_one hu
  have hpow:u^(2*s.re-3)*u^3=u^(2*s.re):=by rw [← rpow_natCast u 3,← rpow_add hu0];norm_num
  have h1log:1 ≤ 1+|Real.log u|:=by linarith [abs_nonneg (Real.log u)]
  calc
   u^(2*s.re-3)*|d70 η x₁ x₂ u v|
    ≤ u^(2*s.re-3)*(C₂*u^3*Real.exp (-x₁*u)) :=
     mul_le_mul_of_nonneg_left (hC₂ u hu v hv) (rpow_nonneg hu0.le _)
   _=C₂*((u^(2*s.re-3)*u^3)*1*Real.exp (-x₁*u)):=by ring
   _ ≤ C₂*(u^(2*s.re)*(1+|Real.log u|)*Real.exp (-x₁*u)):=by
     rw [hpow];have:0 ≤ u^(2*s.re):=rpow_nonneg hu0.le _
     have:0 ≤ Real.exp (-x₁*u):=(exp_pos _).le
     gcongr
 have hP_term:∀ (k:ℕ) (ck:ℝ->ℝ),
   (∫ p in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1) *
     ((ck p.2*p.1^k:ℝ):ℂ)) =
   (2*s-2+k)⁻¹ *
    (∫ v in Ioc (0:ℝ) 1,(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(ck v:ℂ)):=by
  intro k ck
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  have hcongr:(∫ p:ℝ × ℝ,
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1) *
     ((ck p.2*p.1^k:ℝ):ℂ) ∂(volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) =
    ∫ p:ℝ × ℝ,
     (p.1:ℂ)^(2*s-3+(k:ℂ)) *
     ((p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(ck p.2:ℂ))
     ∂(volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1)):=by
   rw [Measure.prod_restrict]
   refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun ⟨u,v⟩ ⟨hu,_⟩=>?_
   have hu_ne:(u:ℂ)≠0:=ofReal_ne_zero.mpr hu.1.ne'
   rw [ofReal_mul,ofReal_pow,← cpow_natCast (u:ℂ) k]
   have hpow:(u:ℂ)^(2*s-3)*(u:ℂ)^(k:ℂ)=(u:ℂ)^(2*s-3+(k:ℂ)) :=
    (cpow_add _ _ hu_ne).symm
   calc
    (u:ℂ)^(2*s-3)*(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*((ck v:ℂ)*(u:ℂ)^(k:ℂ))
     = ((u:ℂ)^(2*s-3)*(u:ℂ)^(k:ℂ))*((v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(ck v:ℂ)):=by ring
    _=(u:ℂ)^(2*s-3+(k:ℂ))*((v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(ck v:ℂ)):=by rw [hpow]
  rw [hcongr,integral_prod_mul (f:=fun u:ℝ=>(u:ℂ)^(2*s-3+(k:ℂ)))
    (g:=fun v:ℝ=>(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(ck v:ℂ))]
  have hre : -1 < (2*s-3+(k:ℂ)).re:=by simp;linarith
  rw [d25 hre]
  congr 2;ring
 have hP_int_each:∀ (k:ℕ) (ck:ℝ->ℝ) (Mk:ℝ),
   Measurable ck->0 ≤ Mk->(∀ v∈Icc (0:ℝ) 1,|ck v| ≤ Mk) →
   IntegrableOn (fun p:ℝ × ℝ =>
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1) *
     ((ck p.2*p.1^k:ℝ):ℂ)) (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
  intro k ck Mk hck hMk hckb
  have hintU:IntegrableOn (fun u:ℝ=>Mk*u^(2*s.re-3)) (Ioc 0 1) volume :=
   ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2*s.re-3))).const_mul Mk
  have hprod:IntegrableOn (fun q:ℝ × ℝ =>
    (Mk*q.1^(2*s.re-3))*(q.2^(s.re-1)*(1-q.2)^(s.re-1)))
    (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
   rw [IntegrableOn,← Measure.prod_restrict];exact hintU.mul_prod hint_V
  have hres_oo:(volume.prod volume).restrict (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1) =
    (volume.prod volume).restrict (Ioc (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1):=by
   rw [← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [IntegrableOn,hres_oo] at hprod ⊢
  refine hprod.mono' (Measurable.aestronglyMeasurable (by
   exact ((((measurable_ofReal.comp measurable_fst).pow_const _).mul
    ((measurable_ofReal.comp measurable_snd).pow_const _)).mul
    ((measurable_ofReal.comp (measurable_const.sub measurable_snd)).pow_const _)).mul
    (measurable_ofReal.comp ((hck.comp measurable_snd).mul (measurable_fst.pow_const k))))) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with q hq
  have hre2:(2*s-3).re=2*s.re-3:=by simp
  have hre1:(s-1).re=s.re-1:=by simp
  rw [norm_mul,norm_mul,norm_mul,d27 hq.1.1,d27 hq.2.1,
    d27 (by linarith [hq.2.2]),norm_real,norm_eq_abs,hre2,hre1,
    abs_mul,abs_of_nonneg (pow_nonneg hq.1.1.le k)]
  have huk:q.1^k ≤ 1:=pow_le_one₀ hq.1.1.le hq.1.2
  have hckv : |ck q.2| ≤ Mk:=hckb q.2 ⟨hq.2.1.le,hq.2.2.le⟩
  have hnn1:0 ≤ q.1^(2*s.re-3):=rpow_nonneg hq.1.1.le _
  have hnn2:0 ≤ q.2^(s.re-1)*(1-q.2)^(s.re-1) :=
   mul_nonneg (rpow_nonneg hq.2.1.le _) (rpow_nonneg (by linarith [hq.2.2]) _)
  have hprod_le : |ck q.2| * q.1^k ≤ Mk:=by
   calc
    |ck q.2| * q.1^k ≤ Mk*1:=mul_le_mul hckv huk (pow_nonneg hq.1.1.le k) hMk
    _=Mk:=mul_one _
  calc
   q.1^(2*s.re-3)*q.2^(s.re-1)*(1-q.2)^(s.re-1)*(|ck q.2| * q.1^k)
    = (|ck q.2| * q.1^k*q.1^(2*s.re-3))*(q.2^(s.re-1)*(1-q.2)^(s.re-1)):=by ring
   _ ≤ (Mk*q.1^(2*s.re-3))*(q.2^(s.re-1)*(1-q.2)^(s.re-1)):=by gcongr
 have hP0_int:IntegrableOn (fun p:ℝ × ℝ =>
   (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1) *
    ((d67 η p.2*p.1^0:ℝ):ℂ)) (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume) :=
  hP_int_each 0 (d67 η) η (by unfold d67 lam;fun_prop) hη0.le
   (fun v hv=>by
    simp only [d67];rw [abs_of_pos (inv_pos.mpr (d64 hη hv)),inv_le_comm₀ (d64 hη hv) hη0]
    exact (d57 hη hv).1)
 have hP1_int:IntegrableOn (fun p:ℝ × ℝ =>
   (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1) *
    ((d68 η x₁ x₂ p.2*p.1^1:ℝ):ℂ)) (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
  have hB1_1:=d58 hx₁0.le hx₁1;have hB1_2:=d58 hx₂0.le hx₂1
  refine hP_int_each 1 (d68 η x₁ x₂) (η+1) (by unfold d68 lam;fun_prop) (by positivity) (fun v hv=>?_)
  simp only [d68]
  have ht:=abs_sub (-B1 x₁*(lam η v)⁻¹) (B1 x₂)
  rw [abs_mul,abs_neg,abs_of_pos (inv_pos.mpr (d64 hη hv))] at ht
  have hinv:(lam η v)⁻¹ ≤ η:=by rw [inv_le_comm₀ (d64 hη hv) hη0];exact (d57 hη hv).1
  have hinv_nn:0 ≤ (lam η v)⁻¹:=inv_nonneg.mpr (d64 hη hv).le
  have : |B1 x₁| * (lam η v)⁻¹ ≤ η:=by calc |B1 x₁| * (lam η v)⁻¹ ≤ (1/2)*η:=by gcongr
   _ ≤ η:=by linarith
  linarith
 have hP2_int:IntegrableOn (fun p:ℝ × ℝ =>
   (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1) *
    ((d69 η x₁ x₂ p.2*p.1^2:ℝ):ℂ)) (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
  have hB1_1:=d58 hx₁0.le hx₁1;have hB2_1:=d59 hx₁0.le hx₁1
  have hB1_2:=d58 hx₂0.le hx₂1;have hB2_2:=d59 hx₂0.le hx₂1
  refine hP_int_each 2 (d69 η x₁ x₂) (2*η+1) (by unfold d69 lam;fun_prop) (by positivity) (fun v hv=>?_)
  simp only [d69]
  have t1:=abs_add_le (B2 x₁/2*(lam η v)⁻¹+B1 x₁*B1 x₂) (B2 x₂/2*lam η v)
  have t2:=abs_add_le (B2 x₁/2*(lam η v)⁻¹) (B1 x₁*B1 x₂)
  have hinv:(lam η v)⁻¹ ≤ η:=by rw [inv_le_comm₀ (d64 hη hv) hη0];exact (d57 hη hv).1
  have hinv_nn:0 ≤ (lam η v)⁻¹:=inv_nonneg.mpr (d64 hη hv).le
  have h1 : |B2 x₁/2*(lam η v)⁻¹| ≤ η:=by
   rw [abs_mul,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2),abs_of_pos (inv_pos.mpr (d64 hη hv))]
   calc
    |B2 x₁|/2*(lam η v)⁻¹ ≤ (1/6)/2*η:=by gcongr
    _ ≤ η:=by linarith
  have h2 : |B1 x₁*B1 x₂| ≤ 1:=by
   rw [abs_mul];calc |B1 x₁| * |B1 x₂| ≤ (1/2)*(1/2):=by gcongr
    _ ≤ 1:=by norm_num
  have h3 : |B2 x₂/2*lam η v| ≤ η:=by
   rw [abs_mul,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2),abs_of_pos (d64 hη hv)]
   calc
    |B2 x₂|/2*lam η v ≤ (1/6)/2*η :=
      mul_le_mul (by linarith) (d57 hη hv).2 (d64 hη hv).le (by norm_num)
    _ ≤ η:=by linarith
  linarith
 have hP_int:IntegrableOn (fun p:ℝ × ℝ =>
   (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(d71 η x₁ x₂ p.1 p.2:ℂ))
   (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
  refine ((hP0_int.add hP1_int).add hP2_int).congr_fun (fun p _=>?_) (measurableSet_Ioc.prod measurableSet_Ioc)
  simp only [Pi.add_apply,d71,pow_zero,mul_one,pow_one]
  push_cast;ring
 have hH_int:IntegrableOn (fun p:ℝ × ℝ =>
   (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(d72 η x₁ x₂ p.1 p.2:ℂ))
   (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
  refine (hF_int_Ioc.sub hP_int).congr_fun (fun p _=>?_) (measurableSet_Ioc.prod measurableSet_Ioc)
  simp only [Pi.sub_apply,d72];push_cast;ring
 have hsplit_all:(∫ q in Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1,
    (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ)) =
   (∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
    (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d71 η x₁ x₂ q.1 q.2:ℂ)) +
   (∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
    (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d72 η x₁ x₂ q.1 q.2:ℂ)) +
   (∫ q in Ioi (1:ℝ) ×ˢ Ioc (0:ℝ) 1,
    (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ)):=by
  have hdisj:Disjoint (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1) (Ioi (1:ℝ) ×ˢ Ioc (0:ℝ) 1):=by rw [Set.disjoint_iff];rintro ⟨u,_⟩ ⟨⟨⟨_,h1⟩,_⟩,⟨h2,_⟩⟩;linarith [h2.out]
  have hun:(Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1) ∪ (Ioi (1:ℝ) ×ˢ Ioc (0:ℝ) 1)=Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1:=by rw [← Set.union_prod,Ioc_union_Ioi_eq_Ioi zero_le_one]
  have h1:(∫ q in Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ)) =
    (∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ)) +
    (∫ q in Ioi (1:ℝ) ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ)):=by
   rw [Measure.volume_eq_prod,← setIntegral_union hdisj (measurableSet_Ioi.prod measurableSet_Ioc) hF_int_Ioc hF_int_Ioi,hun]
  have h2:(∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ)) =
    (∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d71 η x₁ x₂ q.1 q.2:ℂ)) +
    (∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d72 η x₁ x₂ q.1 q.2:ℂ)):=by
   rw [Measure.volume_eq_prod,← integral_add hP_int hH_int]
   refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun p _=>?_
   simp only [d72];push_cast;ring
  rw [h1,h2]
 have hP_eval:(∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
    (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d71 η x₁ x₂ q.1 q.2:ℂ)) =
   (2*s-2)⁻¹*(∫ v in Ioc (0:ℝ) 1,(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(d67 η v:ℂ)) +
   (2*s-1)⁻¹*(∫ v in Ioc (0:ℝ) 1,(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(d68 η x₁ x₂ v:ℂ)) +
   (2*s)⁻¹*(∫ v in Ioc (0:ℝ) 1,(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(d69 η x₁ x₂ v:ℂ)):=by
  have hadd:(∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d71 η x₁ x₂ q.1 q.2:ℂ)) =
    (∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*((d67 η q.2*q.1^0:ℝ):ℂ)) +
    (∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*((d68 η x₁ x₂ q.2*q.1^1:ℝ):ℂ)) +
    (∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*((d69 η x₁ x₂ q.2*q.1^2:ℝ):ℂ)):=by
   have hP01_int:IntegrableOn (fun p:ℝ × ℝ =>
     (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*((d67 η p.2*p.1^0:ℝ):ℂ) +
     (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*((d68 η x₁ x₂ p.2*p.1^1:ℝ):ℂ))
     (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=hP0_int.add hP1_int
   rw [Measure.volume_eq_prod,← integral_add hP0_int hP1_int,← integral_add hP01_int hP2_int]
   refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun p _=>?_
   simp only [d71,pow_zero,mul_one,pow_one];push_cast;ring
  rw [hadd,hP_term 0 (d67 η),hP_term 1 (d68 η x₁ x₂),hP_term 2 (d69 η x₁ x₂)]
  simp only [cast_zero,cast_one,cast_ofNat,add_zero]
  have h1:(2*s-2+(1:ℂ))=2*s-1:=by ring
  have h2:(2*s-2+(2:ℂ))=2*s:=by ring
  rw [h1,h2]
 have hGamma_add:Complex.Gamma (s+1)=s*Complex.Gamma s:=Complex.Gamma_add_one s hs_ne
 rw [hGamma_add,mul_pow,mul_assoc,← tsum_mul_left]
 simp_rw [hterm_eq]
 rw [hswap_tsum,hsplit_all,hP_eval]
 simp only [d62,hc0_eq,hc1_eq,hc2_eq,hH_eq,hF_eq]
 have hne1:2*s-2≠0:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
 have hne2:2*s-1≠0:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
 field_simp [hs_ne,hne1,hne2]
 ring
theorem d4 (η x₁ x₂:ℝ)
  (hη:1 < η) (hx₁:0 < x₁) (hx₁':x₁ ≤ 1) (hx₂:0 < x₂) (hx₂':x₂ ≤ 1) :
  ∃ F:ℂ->ℂ,
   DifferentiableOn ℂ F ({s:ℂ | -1/4 < s.re} \ {1/2,1}) ∧
   (∀ s:ℂ,1 < s.re->F s=(Complex.Gamma (s+1))^2 *
    ∑' p:ℕ × ℕ,(((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η) *
     (((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η⁻¹)):ℂ)^(-s)) ∧
   F 0=((B1 x₁*B1 x₂+(η+η⁻¹)/4*(B2 x₁+B2 x₂):ℝ):ℂ) :=
 ⟨d62 η x₁ x₂,
 d17 hη hx₁ hx₁' hx₂ hx₂',
 fun _ hs=>d40 hη hx₁ hx₁' hx₂ hx₂' hs,
 d44 η x₁ x₂ hη⟩
theorem analytic_eq_at_zero_of_eq_on_halfplane {f g:ℂ->ℂ}
  (hf:DifferentiableOn ℂ f ({s:ℂ | -1/4 < s.re} \ {1/2,1}))
  (hg:DifferentiableOn ℂ g ({s:ℂ | -1/4 < s.re} \ {1/2,1}))
  (heq:∀ s:ℂ,1 < s.re->f s=g s):f 0=g 0:=by
 let U₁:Set ℂ:={s:ℂ | -1/4 < s.re ∧ s.re < 1/2}
 let U₂:Set ℂ:={s:ℂ | -1/4 < s.re ∧ 0 < s.im}
 let U₃:Set ℂ:={s:ℂ | 1 < s.re}
 let U:Set ℂ:=(U₁ ∪ U₂) ∪ U₃
 have hU₁_open:IsOpen U₁ :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
 have hU₂_open:IsOpen U₂ :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)
 have hU₃_open:IsOpen U₃:=isOpen_lt continuous_const continuous_re
 have hU_open:IsOpen U:=(hU₁_open.union hU₂_open).union hU₃_open
 have hU₁_conv:Convex ℝ U₁:=by
  intro x hx y hy a b ha hb hab
  simp only [U₁,Set.mem_ofPred_eq,add_re,Complex.real_smul,mul_re,
   ofReal_re,ofReal_im,zero_mul,sub_zero] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha' <;> constructor <;> nlinarith
 have hU₂_conv:Convex ℝ U₂:=by
  intro x hx y hy a b ha hb hab
  simp only [U₂,Set.mem_ofPred_eq,add_re,Complex.add_im,Complex.real_smul,
   mul_re,Complex.mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha' <;> constructor <;> nlinarith
 have hU₃_conv:Convex ℝ U₃:=by
  intro x hx y hy a b ha hb hab
  simp only [U₃,Set.mem_ofPred_eq,add_re,Complex.real_smul,mul_re,
   ofReal_re,ofReal_im,zero_mul,sub_zero] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
 have hU_conn:IsPreconnected U:=by
  have h12:IsPreconnected (U₁ ∪ U₂) :=
   hU₁_conv.isPreconnected.union' ⟨Complex.I,by simp [U₁];norm_num,by simp [U₂];norm_num⟩
    hU₂_conv.isPreconnected
  exact h12.union' ⟨(2:ℂ)+Complex.I,Or.inr (by simp [U₂];norm_num),by simp [U₃]⟩
   hU₃_conv.isPreconnected
 have hU_sub:U ⊆ {s:ℂ | -1/4 < s.re} \ {1/2,1}:=by
  intro s hs
  rcases hs with (h1 | h2) | h3
  ·
   refine ⟨h1.1,?_⟩
   simp only [Set.mem_insert_iff,Set.mem_singleton_iff];push Not
   refine ⟨fun h=>?_,fun h=>?_⟩
   · have:=congrArg Complex.re h;simp at this;linarith [h1.2]
   · have:=congrArg Complex.re h;simp at this;linarith [h1.2]
  ·
   refine ⟨h2.1,?_⟩
   simp only [Set.mem_insert_iff,Set.mem_singleton_iff];push Not
   refine ⟨fun h=>?_,fun h=>?_⟩
   · have:=congrArg Complex.im h;simp at this;linarith [h2.2]
   · have:=congrArg Complex.im h;simp at this;linarith [h2.2]
  ·
   have h3':1 < s.re:=h3
   refine ⟨show -1/4 < s.re by linarith,?_⟩
   simp only [Set.mem_insert_iff,Set.mem_singleton_iff];push Not
   refine ⟨fun h=>?_,fun h=>?_⟩
   · have:=congrArg Complex.re h;simp at this;linarith
   · have:=congrArg Complex.re h;simp at this;linarith
 have hfA:AnalyticOnNhd ℂ f U:=(hf.mono hU_sub).analyticOnNhd hU_open
 have hgA:AnalyticOnNhd ℂ g U:=(hg.mono hU_sub).analyticOnNhd hU_open
 have h2:(2:ℂ)∈U:=Or.inr (by simp [U₃])
 have h0:(0:ℂ)∈U:=Or.inl (Or.inl (by simp [U₁];norm_num))
 have hev:f =ᶠ[𝓝 (2:ℂ)] g :=
  Filter.eventuallyEq_iff_exists_mem.mpr ⟨U₃,hU₃_open.mem_nhds (by simp [U₃]),fun s hs=>heq s hs⟩
 exact hfA.eqOn_of_preconnected_of_eventuallyEq hgA hU_conn h2 hev h0
private noncomputable def d50 (x:ℝ) (s:ℂ):ℂ :=
 s/(s-1)-(B1 x:ℂ)+(B2 x/2:ℂ)*(s/(s+1)) +
 s*(∫ u in Ioc (0:ℝ) 1,(u:ℂ)^(s-2)*(d65 x u:ℂ)) +
 s*(∫ u in Ioi (1:ℝ),(u:ℂ)^(s-2)*(phi x u:ℂ))
private lemma d34 (x:ℝ):d50 x 0=((1/2-x:ℝ):ℂ):=by
 simp only [d50,zero_div,zero_mul,zero_sub,add_zero,B1]
 push_cast;ring
private lemma d26 (x:ℝ):Measurable (phi x):=by
 unfold phi
 exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const (by fun_prop)
private lemma d20 (x:ℝ):Measurable (d65 x):=by
 unfold d65
 exact (d26 x).sub (by fun_prop)
private lemma d6 {x:ℝ} (hx0:0 < x) (hx1:x ≤ 1) :
  DifferentiableOn ℂ (d50 x) ({s:ℂ | -1/4 < s.re} \ {1/2,1}):=by
 intro s₀ hs₀
 have hs₀_re : -1/4 < s₀.re:=hs₀.1
 have hs₀_ne1:s₀≠1:=fun h=>hs₀.2 (Or.inr h)
 have hs₀_ne_neg1:s₀+1≠0:=by
  intro h;have:=congrArg Complex.re h;simp at this;linarith
 have h1:DifferentiableAt ℂ (fun s:ℂ=>s/(s-1)) s₀ :=
  differentiableAt_id.div (differentiableAt_id.sub (differentiableAt_const (1:ℂ))) (sub_ne_zero.mpr hs₀_ne1)
 have h2:DifferentiableAt ℂ (fun s:ℂ=>(B2 x/2:ℂ)*(s/(s+1))) s₀ :=
  (differentiableAt_id.div (differentiableAt_id.add (differentiableAt_const (1:ℂ))) hs₀_ne_neg1).const_mul _
 have hI1:DifferentiableAt ℂ (fun s:ℂ=>∫ u in Ioc (0:ℝ) 1,(u:ℂ)^(s-2)*(d65 x u:ℂ)) s₀:=by
  set δ:ℝ:=(s₀.re+1/4)/2
  have hδ:0 < δ:=by dsimp [δ];linarith
  set α:ℝ:=s₀.re-δ
  have hα : -1/4 < α:=by dsimp [α,δ];linarith
  set C:ℝ:=6
  have hphiRem_le:∀ u∈Ioc (0:ℝ) 1,|d65 x u| ≤ C*u^3:=by
   intro u hu
   have h:=d55 hx0.le hx1 hu.1 hu.2
   norm_num at h;exact h
  have hF_meas:∀ s:ℂ,AEStronglyMeasurable (fun u:ℝ=>(u:ℂ)^(s-2)*(d65 x u:ℂ))
    (volume.restrict (Ioc 0 1)):=fun s =>
   Measurable.aestronglyMeasurable ((measurable_ofReal.pow_const _).mul
    (measurable_ofReal.comp (d20 x)))
  have hF'_meas:AEStronglyMeasurable
    (fun u:ℝ=>(u:ℂ)^(s₀-2)*Complex.log (u:ℂ)*(d65 x u:ℂ))
    (volume.restrict (Ioc 0 1)) :=
   Measurable.aestronglyMeasurable (((measurable_ofReal.pow_const _).mul
    (Complex.measurable_log.comp measurable_ofReal)).mul
    (measurable_ofReal.comp (d20 x)))
  have hbound_int:Integrable (fun u:ℝ=>C*(u^(α+1)*(1+|Real.log u|)))
    (volume.restrict (Ioc 0 1)) :=
   (d0 zero_lt_one le_rfl (by linarith : -1 < α+1)).const_mul C
  have hF_int:Integrable (fun u:ℝ=>(u:ℂ)^(s₀-2)*(d65 x u:ℂ))
    (volume.restrict (Ioc 0 1)):=by
   refine hbound_int.mono' (hF_meas s₀) ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
   rw [norm_mul,d27 hu.1,norm_real,norm_eq_abs]
   have hre:(s₀-2).re=s₀.re-2:=by simp
   rw [hre]
   have h1u:u^(s₀.re-2) ≤ u^(α-2):=rpow_le_rpow_of_exponent_ge hu.1 hu.2 (by linarith)
   have hpow:u^(α-2)*u^3=u^(α+1):=by rw [← rpow_natCast u 3,← rpow_add hu.1];congr 1;ring
   have h1log:1 ≤ 1+|Real.log u|:=by linarith [abs_nonneg (Real.log u)]
   have hrem:=hphiRem_le u hu
   calc
    u^(s₀.re-2)*|d65 x u|
     ≤ u^(α-2)*(C*u^3) :=
      mul_le_mul h1u hrem (abs_nonneg _) (rpow_nonneg hu.1.le _)
    _=C*((u^(α-2)*u^3)*1):=by ring
    _ ≤ C*(u^(α+1)*(1+|Real.log u|)):=by rw [hpow];have:0 ≤ u^(α+1):=rpow_nonneg hu.1.le _;gcongr
  have hmain:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (F':=fun s u=>(u:ℂ)^(s-2)*Complex.log (u:ℂ)*(d65 x u:ℂ))
   (Metric.ball_mem_nhds s₀ hδ)
   (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas ?_ hbound_int ?_
  · exact hmain.2.differentiableAt
  ·
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu s hs
   have hsre:α ≤ s.re:=by
    have hdist : |s.re-s₀.re| < δ:=by
     calc
      |s.re-s₀.re|=|(s-s₀).re|:=by simp
      _ ≤ ‖s-s₀‖:=abs_re_le_norm _
      _ < δ:=by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
    linarith [(abs_lt.mp hdist).1]
   rw [norm_mul,norm_mul,d27 hu.1,norm_real,norm_eq_abs,
     ← Complex.ofReal_log hu.1.le,norm_real,norm_eq_abs]
   have hre:(s-2).re=s.re-2:=by simp
   rw [hre]
   have h1u:u^(s.re-2) ≤ u^(α-2):=rpow_le_rpow_of_exponent_ge hu.1 hu.2 (by linarith)
   have hpow:u^(α-2)*u^3=u^(α+1):=by rw [← rpow_natCast u 3,← rpow_add hu.1];congr 1;ring
   have hrem:=hphiRem_le u hu
   have hlog : |Real.log u| ≤ 1+|Real.log u|:=by linarith
   calc
    u^(s.re-2)*|Real.log u| * |d65 x u|
     ≤ u^(α-2)*(1+|Real.log u|)*(C*u^3):=by
      have:0 ≤ u^(α-2):=rpow_nonneg hu.1.le _
      have:0 ≤ |Real.log u|:=abs_nonneg _
      have:0 ≤ |d65 x u|:=abs_nonneg _
      gcongr
    _=C*((u^(α-2)*u^3)*(1+|Real.log u|)):=by ring
    _=C*(u^(α+1)*(1+|Real.log u|)):=by rw [hpow]
  ·
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu s _
   have hu_ne:(u:ℂ)≠0:=ofReal_ne_zero.mpr hu.1.ne'
   have hd1:HasDerivAt (fun z:ℂ=>(u:ℂ)^(z-2)) ((u:ℂ)^(s-2)*Complex.log (u:ℂ)) s:=by simpa using ((hasDerivAt_id s).sub (hasDerivAt_const s (2:ℂ))).const_cpow (Or.inl hu_ne)
   exact hd1.mul_const (d65 x u:ℂ)
 have hI2:DifferentiableAt ℂ (fun s:ℂ=>∫ u in Ioi (1:ℝ),(u:ℂ)^(s-2)*(phi x u:ℂ)) s₀:=by
  set δ:ℝ:=1
  have hδ:0 < δ:=zero_lt_one
  set M:ℝ:=s₀.re+1
  have hphi_Ioi:∀ u∈Ioi (1:ℝ),|phi x u| ≤ 2*u*Real.exp (-x*u):=by
   intro u hu
   have hu0:0 < u:=lt_trans zero_lt_one hu
   have h1e:(1:ℝ)/2 ≤ 1-Real.exp (-u):=by
    have h:=d30 hu0.le
    have hge:(1:ℝ)/2 ≤ u/(1+u):=by rw [div_le_div_iff₀ (by norm_num) (by linarith)];linarith [hu.out]
    linarith
   simp only [phi,hu0.ne',↓reduceIte]
   rw [abs_of_pos (div_pos (mul_pos hu0 (exp_pos _)) (d28 hu0))]
   rw [div_le_iff₀ (d28 hu0)]
   nlinarith [mul_pos hu0 (exp_pos (-x*u))]
  have hF_meas:∀ s:ℂ,AEStronglyMeasurable (fun u:ℝ=>(u:ℂ)^(s-2)*(phi x u:ℂ))
    (volume.restrict (Ioi 1)):=fun s =>
   Measurable.aestronglyMeasurable ((measurable_ofReal.pow_const _).mul
    (measurable_ofReal.comp (d26 x)))
  have hF'_meas:AEStronglyMeasurable
    (fun u:ℝ=>(u:ℂ)^(s₀-2)*Complex.log (u:ℂ)*(phi x u:ℂ))
    (volume.restrict (Ioi 1)) :=
   Measurable.aestronglyMeasurable (((measurable_ofReal.pow_const _).mul
    (Complex.measurable_log.comp measurable_ofReal)).mul
    (measurable_ofReal.comp (d26 x)))
  have hbound_int:Integrable (fun u:ℝ=>2*(u^(M-1)*(1+|Real.log u|)*Real.exp (-x*u)))
    (volume.restrict (Ioi 1)) :=
   (d2 (M:=M-1) hx0).const_mul 2
  have hF_int:Integrable (fun u:ℝ=>(u:ℂ)^(s₀-2)*(phi x u:ℂ))
    (volume.restrict (Ioi 1)):=by
   refine hbound_int.mono' (hF_meas s₀) ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
   have hu0:0 < u:=lt_trans zero_lt_one hu
   rw [norm_mul,d27 hu0,norm_real,norm_eq_abs]
   have hre:(s₀-2).re=s₀.re-2:=by simp
   rw [hre]
   have h1u:u^(s₀.re-2) ≤ u^(M-2):=Real.rpow_le_rpow_of_exponent_le hu.out.le (by dsimp [M];linarith)
   have hpow:u^(M-2)*u=u^(M-1):=by
    conv_lhs=>rhs;rw [← rpow_one u]
    rw [← rpow_add hu0];congr 1;ring
   have h1log:1 ≤ 1+|Real.log u|:=by linarith [abs_nonneg (Real.log u)]
   have hph:=hphi_Ioi u hu
   calc
    u^(s₀.re-2)*|phi x u|
     ≤ u^(M-2)*(2*u*Real.exp (-x*u)) :=
      mul_le_mul h1u hph (abs_nonneg _) (rpow_nonneg hu0.le _)
    _=2*((u^(M-2)*u)*1*Real.exp (-x*u)):=by ring
    _ ≤ 2*(u^(M-1)*(1+|Real.log u|)*Real.exp (-x*u)):=by
      rw [hpow];have:0 ≤ u^(M-1):=rpow_nonneg hu0.le _
      have:0 ≤ Real.exp (-x*u):=(exp_pos _).le;gcongr
  have hmain:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (F':=fun s u=>(u:ℂ)^(s-2)*Complex.log (u:ℂ)*(phi x u:ℂ))
   (Metric.ball_mem_nhds s₀ hδ)
   (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas ?_ hbound_int ?_
  · exact hmain.2.differentiableAt
  ·
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
   have hu0:0 < u:=lt_trans zero_lt_one hu
   have hsre:s.re ≤ M:=by
    have hdist : |s.re-s₀.re| < δ:=by
     calc
      |s.re-s₀.re|=|(s-s₀).re|:=by simp
      _ ≤ ‖s-s₀‖:=abs_re_le_norm _
      _ < δ:=by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
    linarith [(abs_lt.mp hdist).2]
   rw [norm_mul,norm_mul,d27 hu0,norm_real,norm_eq_abs,
     ← Complex.ofReal_log hu0.le,norm_real,norm_eq_abs]
   have hre:(s-2).re=s.re-2:=by simp
   rw [hre]
   have h1u:u^(s.re-2) ≤ u^(M-2):=Real.rpow_le_rpow_of_exponent_le hu.out.le (by linarith)
   have hpow:u^(M-2)*u=u^(M-1):=by
    conv_lhs=>rhs;rw [← rpow_one u]
    rw [← rpow_add hu0];congr 1;ring
   have hph:=hphi_Ioi u hu
   have hlog : |Real.log u| ≤ 1+|Real.log u|:=by linarith
   calc
    u^(s.re-2)*|Real.log u| * |phi x u|
     ≤ u^(M-2)*(1+|Real.log u|)*(2*u*Real.exp (-x*u)):=by
      have:0 ≤ u^(M-2):=rpow_nonneg hu0.le _
      have:0 ≤ |Real.log u|:=abs_nonneg _
      have:0 ≤ |phi x u|:=abs_nonneg _
      gcongr
    _=2*((u^(M-2)*u)*(1+|Real.log u|)*Real.exp (-x*u)):=by ring
    _=2*(u^(M-1)*(1+|Real.log u|)*Real.exp (-x*u)):=by rw [hpow]
  ·
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s _
   have hu0:0 < u:=lt_trans zero_lt_one hu
   have hu_ne:(u:ℂ)≠0:=ofReal_ne_zero.mpr hu0.ne'
   have hd1:HasDerivAt (fun z:ℂ=>(u:ℂ)^(z-2)) ((u:ℂ)^(s-2)*Complex.log (u:ℂ)) s:=by simpa using ((hasDerivAt_id s).sub (hasDerivAt_const s (2:ℂ))).const_cpow (Or.inl hu_ne)
   exact hd1.mul_const (phi x u:ℂ)
 exact ((((h1.sub (differentiableAt_const _)).add h2).add (differentiableAt_id.mul hI1)).add
  (differentiableAt_id.mul hI2)).differentiableWithinAt
private lemma d1 {x:ℝ} (hx0:0 < x) (hx1:x ≤ 1)
  {s:ℂ} (hs:1 < s.re) :
  d50 x s=Complex.Gamma (s+1)*HurwitzZeta.hurwitzZeta (x:UnitAddCircle) s:=by
 have hs0:0 < s.re:=by linarith
 have hs_ne:s≠0:=fun h=>by subst h;simp at hs;linarith
 have hhas:=HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨hx0.le,hx1⟩ hs
 rw [← hhas.tsum_eq]
 have hterm:∀ m:ℕ,
   Complex.Gamma s*(1/((m:ℂ)+(x:ℂ))^s) =
    ∫ u in Ioi (0:ℝ),Complex.exp (-(((m:ℝ)+x)*u:ℝ))*(u:ℂ)^(s-1):=by
  intro m
  have hm:0 < (m:ℝ)+x:=by positivity
  rw [← d33 hm hs0]
  congr 1
  rw [one_div,← cpow_neg,ofReal_add,ofReal_natCast]
 have hGamma:Complex.Gamma (s+1)=s*Complex.Gamma s:=Complex.Gamma_add_one s hs_ne
 rw [hGamma,mul_assoc,← tsum_mul_left]
 simp_rw [hterm]
 have hphi_int_Ioc:IntegrableOn (fun u:ℝ=>(u:ℂ)^(s-2)*(phi x u:ℂ)) (Ioc 0 1) volume:=by
  have hdom:IntegrableOn (fun u:ℝ=>2*u^(s.re-2)) (Ioc 0 1) volume :=
   ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-2))).const_mul 2
  refine hdom.mono' (Measurable.aestronglyMeasurable ((measurable_ofReal.pow_const _).mul
   (measurable_ofReal.comp (d26 x)))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [norm_mul,d27 hu.1,norm_real,norm_eq_abs]
  have hre:(s-2).re=s.re-2:=by simp
  rw [hre]
  have hb:=d43 hx0.le hx1 hu.1 hu.2
  have hnn:0 ≤ u^(s.re-2):=rpow_nonneg hu.1.le _
  calc
   u^(s.re-2)*|phi x u| ≤ u^(s.re-2)*(1+1):=mul_le_mul_of_nonneg_left hb hnn
   _=2*u^(s.re-2):=by ring
 have hphi_int_Ioi:IntegrableOn (fun u:ℝ=>(u:ℂ)^(s-2)*(phi x u:ℂ)) (Ioi 1) volume:=by
  have hdom:IntegrableOn (fun u:ℝ=>2*(u^(s.re-1)*(1+|Real.log u|)*Real.exp (-x*u)))
    (Ioi 1) volume:=(d2 (M:=s.re-1) hx0).const_mul 2
  refine hdom.mono' (Measurable.aestronglyMeasurable ((measurable_ofReal.pow_const _).mul
   (measurable_ofReal.comp (d26 x)))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0:0 < u:=lt_trans zero_lt_one hu
  rw [norm_mul,d27 hu0,norm_real,norm_eq_abs]
  have hre:(s-2).re=s.re-2:=by simp
  rw [hre]
  have h1e:(1:ℝ)/2 ≤ 1-Real.exp (-u):=by
   have h:=d30 hu0.le
   have hge:(1:ℝ)/2 ≤ u/(1+u):=by rw [div_le_div_iff₀ (by norm_num) (by linarith)];linarith [hu.out]
   linarith
  have hph : |phi x u| ≤ 2*u*Real.exp (-x*u):=by
   simp only [phi,hu0.ne',↓reduceIte]
   rw [abs_of_pos (div_pos (mul_pos hu0 (exp_pos _)) (d28 hu0))]
   rw [div_le_iff₀ (d28 hu0)]
   nlinarith [mul_pos hu0 (exp_pos (-x*u))]
  have hpow:u^(s.re-2)*u=u^(s.re-1):=by
   conv_lhs=>rhs;rw [← rpow_one u]
   rw [← rpow_add hu0];congr 1;ring
  have h1log:1 ≤ 1+|Real.log u|:=by linarith [abs_nonneg (Real.log u)]
  calc
   u^(s.re-2)*|phi x u|
    ≤ u^(s.re-2)*(2*u*Real.exp (-x*u)) :=
     mul_le_mul_of_nonneg_left hph (rpow_nonneg hu0.le _)
   _=2*((u^(s.re-2)*u)*1*Real.exp (-x*u)):=by ring
   _ ≤ 2*(u^(s.re-1)*(1+|Real.log u|)*Real.exp (-x*u)):=by
     rw [hpow];have:0 ≤ u^(s.re-1):=rpow_nonneg hu0.le _
     have:0 ≤ Real.exp (-x*u):=(exp_pos _).le;gcongr
 have hphi_int_all:IntegrableOn (fun u:ℝ=>(u:ℂ)^(s-2)*(phi x u:ℂ)) (Ioi 0) volume:=by rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,integrableOn_union];exact ⟨hphi_int_Ioc,hphi_int_Ioi⟩
 have hswap:(∑' m:ℕ,∫ u in Ioi (0:ℝ),Complex.exp (-(((m:ℝ)+x)*u:ℝ))*(u:ℂ)^(s-1)) =
   ∫ u in Ioi (0:ℝ),(u:ℂ)^(s-2)*(phi x u:ℂ):=by
  have hsum_pt:∀ u∈Ioi (0:ℝ),
    (∑' m:ℕ,Complex.exp (-(((m:ℝ)+x)*u:ℝ))*(u:ℂ)^(s-1)) =
     (u:ℂ)^(s-2)*(phi x u:ℂ):=by
   intro u hu
   have hu0:0 < u:=hu
   have hgeom:(∑' m:ℕ,Complex.exp (-(((m:ℝ)+x)*u:ℝ))) =
     ((Real.exp (-x*u)/(1-Real.exp (-u)):ℝ):ℂ):=by
    have hof:(fun m:ℕ=>Complex.exp (-(((m:ℝ)+x)*u:ℝ))) =
      fun m:ℕ=>((Real.exp (-(x*u+(m:ℝ)*u)):ℝ):ℂ):=by
     funext m;rw [Complex.ofReal_exp,ofReal_neg];congr 2;push_cast;ring
    rw [hof,← Complex.ofReal_tsum,d49 hu0]
    congr 2;ring
   rw [tsum_mul_right,hgeom]
   simp only [phi,hu0.ne',↓reduceIte]
   have hu_ne:(u:ℂ)≠0:=ofReal_ne_zero.mpr hu0.ne'
   have hpow:(u:ℂ)^(s-2)*(u:ℂ)=(u:ℂ)^(s-1):=by
    conv_lhs=>rhs;rw [← cpow_one (u:ℂ)]
    rw [← cpow_add _ _ hu_ne];congr 1;ring
   rw [ofReal_div,ofReal_div,ofReal_mul]
   calc
    ((Real.exp (-x*u):ℝ):ℂ)/((1-Real.exp (-u):ℝ):ℂ)*(u:ℂ)^(s-1)
     = ((Real.exp (-x*u):ℝ):ℂ)/((1-Real.exp (-u):ℝ):ℂ)*((u:ℂ)^(s-2)*(u:ℂ)):=by rw [hpow]
    _=(u:ℂ)^(s-2)*((u:ℂ)*((Real.exp (-x*u):ℝ):ℂ)/((1-Real.exp (-u):ℝ):ℂ)):=by ring
  have ht:=MeasureTheory.integral_tsum (μ:=volume.restrict (Ioi (0:ℝ)))
   (f:=fun (m:ℕ) (u:ℝ)=>Complex.exp (-(((m:ℝ)+x)*u:ℝ))*(u:ℂ)^(s-1))
   (fun m=>Measurable.aestronglyMeasurable
    ((Complex.continuous_exp.measurable.comp
     ((measurable_ofReal.comp (measurable_const.mul measurable_id)).neg)).mul
     (measurable_ofReal.pow_const _))) ?_
  · rw [← ht];exact setIntegral_congr_fun measurableSet_Ioi hsum_pt
  ·
   rw [← lintegral_tsum (f:=fun (m:ℕ) (u:ℝ) =>
     ‖Complex.exp (-(((m:ℝ)+x)*u:ℝ))*(u:ℂ)^(s-1)‖ₑ)
    (fun m=>(Measurable.enorm
     ((Complex.continuous_exp.measurable.comp
      ((measurable_ofReal.comp (measurable_const.mul measurable_id)).neg)).mul
      (measurable_ofReal.pow_const _))).aemeasurable)]
   refine ne_of_lt (lt_of_le_of_lt ?_ hphi_int_all.2)
   refine lintegral_mono_ae ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
   have hu0:0 < u:=hu
   have hphase:∀ m:ℕ,‖Complex.exp (-(((m:ℝ)+x)*u:ℝ))*(u:ℂ)^(s-1)‖ₑ =
     ‖(u:ℂ)^(s-1)‖ₑ*ENNReal.ofReal (Real.exp (-(x*u+(m:ℝ)*u))):=by
    intro m
    rw [enorm_mul,mul_comm];congr 1
    rw [← ofReal_norm,norm_exp]
    congr 2;simp;ring
   simp_rw [hphase]
   rw [ENNReal.tsum_mul_left]
   have h1:Summable (fun m:ℕ=>Real.exp (-(x*u+(m:ℝ)*u))):=by
    have:(fun m:ℕ=>Real.exp (-(x*u+(m:ℝ)*u))) =
      fun m:ℕ=>Real.exp (-(x*u))*(Real.exp (-u))^m:=by
     funext m;rw [← Real.exp_nat_mul,← Real.exp_add];congr 1;ring
    rw [this]
    exact (summable_geometric_of_lt_one (exp_pos _).le
     (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu0))).mul_left _
   rw [← ENNReal.ofReal_tsum_of_nonneg (fun _=>(exp_pos _).le) h1,d49 hu0]
   rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
   apply le_of_eq;congr 1
   have hphi_nn:0 ≤ phi x u:=by
    simp only [phi,hu0.ne',↓reduceIte]
    exact div_nonneg (mul_nonneg hu0.le (exp_pos _).le) (d28 hu0).le
   rw [norm_mul,d27 hu0,d27 hu0,
     norm_real,norm_eq_abs,abs_of_nonneg hphi_nn]
   simp only [phi,hu0.ne',↓reduceIte]
   have hre1:(s-1).re=s.re-1:=by simp
   have hre2:(s-2).re=s.re-2:=by simp
   rw [hre1,hre2]
   have hpow:u^(s.re-2)*u=u^(s.re-1):=by
    conv_lhs=>rhs;rw [← rpow_one u]
    rw [← rpow_add hu0];congr 1;ring
   have he : -(x*u)=-x*u:=by ring
   rw [he,← hpow];ring
 rw [hswap]
 have hdisj:Disjoint (Ioc (0:ℝ) 1) (Ioi (1:ℝ)):=by rw [Set.disjoint_iff];intro u ⟨h1,h2⟩;linarith [h1.2,h2.out]
 have hsplit:(∫ u in Ioi (0:ℝ),(u:ℂ)^(s-2)*(phi x u:ℂ)) =
   (∫ u in Ioc (0:ℝ) 1,(u:ℂ)^(s-2)*(phi x u:ℂ)) +
   (∫ u in Ioi (1:ℝ),(u:ℂ)^(s-2)*(phi x u:ℂ)):=by
  rw [← setIntegral_union hdisj measurableSet_Ioi hphi_int_Ioc hphi_int_Ioi,Ioc_union_Ioi_eq_Ioi zero_le_one]
 rw [hsplit]
 have hp0:IntegrableOn (fun u:ℝ=>(u:ℂ)^(s-2)) (Ioc 0 1) volume:=by
  have hdom:IntegrableOn (fun u:ℝ=>u^(s.re-2)) (Ioc 0 1) volume :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-2))
  refine hdom.mono' (Measurable.aestronglyMeasurable (measurable_ofReal.pow_const _)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [d27 hu.1];simp
 have hp1:IntegrableOn (fun u:ℝ=>-(B1 x:ℂ)*(u:ℂ)^(s-1)) (Ioc 0 1) volume:=by
  have hdom:IntegrableOn (fun u:ℝ=>u^(s.re-1)) (Ioc 0 1) volume :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-1))
  refine (hdom.mono' (Measurable.aestronglyMeasurable (measurable_ofReal.pow_const _)) ?_).const_mul _
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [d27 hu.1];simp
 have hp2:IntegrableOn (fun u:ℝ=>(B2 x/2:ℂ)*(u:ℂ)^s) (Ioc 0 1) volume:=by
  have hdom:IntegrableOn (fun u:ℝ=>u^s.re) (Ioc 0 1) volume :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re))
  refine (hdom.mono' (Measurable.aestronglyMeasurable (measurable_ofReal.pow_const _)) ?_).const_mul _
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [d27 hu.1]
 have hrem_int:IntegrableOn (fun u:ℝ=>(u:ℂ)^(s-2)*(d65 x u:ℂ)) (Ioc 0 1) volume:=by
  have hdom:IntegrableOn (fun u:ℝ=>6*u^(s.re+1)) (Ioc 0 1) volume :=
   ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re+1))).const_mul 6
  refine hdom.mono' (Measurable.aestronglyMeasurable ((measurable_ofReal.pow_const _).mul
   (measurable_ofReal.comp (d20 x)))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [norm_mul,d27 hu.1,norm_real,norm_eq_abs]
  have hre:(s-2).re=s.re-2:=by simp
  rw [hre]
  have hrem:=d55 hx0.le hx1 hu.1 hu.2
  norm_num at hrem
  have hpow:u^(s.re-2)*u^3=u^(s.re+1):=by rw [← rpow_natCast u 3,← rpow_add hu.1];congr 1;ring
  calc
   u^(s.re-2)*|d65 x u| ≤ u^(s.re-2)*(6*u^3) :=
     mul_le_mul_of_nonneg_left hrem (rpow_nonneg hu.1.le _)
   _=6*(u^(s.re-2)*u^3):=by ring
   _=6*u^(s.re+1):=by rw [hpow]
 have hIoc_eq:(∫ u in Ioc (0:ℝ) 1,(u:ℂ)^(s-2)*(phi x u:ℂ)) =
   (s-1)⁻¹-(B1 x:ℂ)*s⁻¹+(B2 x/2:ℂ)*(s+1)⁻¹ +
   ∫ u in Ioc (0:ℝ) 1,(u:ℂ)^(s-2)*(d65 x u:ℂ):=by
  have h01:IntegrableOn (fun u:ℝ=>(u:ℂ)^(s-2)+-(B1 x:ℂ)*(u:ℂ)^(s-1)) (Ioc 0 1) volume :=
   hp0.add hp1
  have h012:IntegrableOn (fun u:ℝ=>((u:ℂ)^(s-2)+-(B1 x:ℂ)*(u:ℂ)^(s-1)) +
    (B2 x/2:ℂ)*(u:ℂ)^s) (Ioc 0 1) volume:=h01.add hp2
  have hcongr:(∫ u in Ioc (0:ℝ) 1,(u:ℂ)^(s-2)*(phi x u:ℂ)) =
    ∫ u in Ioc (0:ℝ) 1,(((u:ℂ)^(s-2)+-(B1 x:ℂ)*(u:ℂ)^(s-1)) +
     (B2 x/2:ℂ)*(u:ℂ)^s)+(u:ℂ)^(s-2)*(d65 x u:ℂ):=by
   refine setIntegral_congr_fun measurableSet_Ioc fun u hu=>?_
   have hu_ne:(u:ℂ)≠0:=ofReal_ne_zero.mpr hu.1.ne'
   have hp1u:(u:ℂ)^(s-2)*(u:ℂ)=(u:ℂ)^(s-1):=by
    conv_lhs=>rhs;rw [← cpow_one (u:ℂ)]
    rw [← cpow_add _ _ hu_ne];congr 1;ring
   have hp2u:(u:ℂ)^(s-2)*((u:ℂ)^2)=(u:ℂ)^s:=by rw [← cpow_natCast (u:ℂ) 2,← cpow_add _ _ hu_ne];congr 1;norm_num
   have hphi_eq:phi x u=(1-B1 x*u+B2 x/2*u^2)+d65 x u:=by simp only [d65];ring
   rw [hphi_eq];push_cast
   calc
    (u:ℂ)^(s-2)*(1-(B1 x:ℂ)*(u:ℂ)+(B2 x:ℂ)/2*(u:ℂ)^2+(d65 x u:ℂ))
     = (u:ℂ)^(s-2)+-(B1 x:ℂ)*((u:ℂ)^(s-2)*(u:ℂ)) +
      (B2 x:ℂ)/2*((u:ℂ)^(s-2)*(u:ℂ)^2)+(u:ℂ)^(s-2)*(d65 x u:ℂ):=by ring
    _=(((u:ℂ)^(s-2)+-(B1 x:ℂ)*(u:ℂ)^(s-1)) +
      (B2 x/2:ℂ)*(u:ℂ)^s)+(u:ℂ)^(s-2)*(d65 x u:ℂ):=by rw [hp1u,hp2u]
  rw [hcongr,integral_add h012 hrem_int,integral_add h01 hp2,integral_add hp0 hp1,
    integral_const_mul,integral_const_mul,
    d25 (by simp;linarith : -1 < (s-2).re),
    d25 (by simp;linarith : -1 < (s-1).re),
    d25 (by linarith : -1 < s.re)]
  have ha:s-2+1=s-1:=by ring
  have hb:s-1+1=s:=by ring
  rw [ha,hb];ring
 rw [hIoc_eq]
 simp only [d50]
 have hs1:s-1≠0:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
 have hsp1:s+1≠0:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
 field_simp [hs_ne,hs1,hsp1]
theorem d21 {x:ℝ} (hx0:0 < x) (hx1:x ≤ 1) :
  HurwitzZeta.hurwitzZeta (x:UnitAddCircle) 0=((1/2-x:ℝ):ℂ):=by
 have heq:=analytic_eq_at_zero_of_eq_on_halfplane
  (f:=d50 x)
  (g:=fun s=>Complex.Gamma (s+1)*HurwitzZeta.hurwitzZeta (x:UnitAddCircle) s)
  (d6 hx0 hx1)
  (fun s hs=>by
   have hsre : -1/4 < s.re:=hs.1
   have hG:DifferentiableAt ℂ (fun z=>Complex.Gamma (z+1)) s :=
    (Complex.differentiableAt_Gamma (s+1) (fun m=>by
     intro h;have:=congrArg Complex.re h;simp at this
     linarith [hsre,cast_nonneg (α:=ℝ) m])).comp s
     (differentiableAt_id.add (differentiableAt_const (1:ℂ)))
   have hH:DifferentiableAt ℂ (HurwitzZeta.hurwitzZeta (x:UnitAddCircle)) s :=
    HurwitzZeta.differentiableAt_hurwitzZeta _ (fun h=>hs.2 (Or.inr h))
   exact (hG.mul hH).differentiableWithinAt)
  (fun s hs=>d1 hx0 hx1 hs)
 rw [d34,zero_add,Complex.Gamma_one,one_mul] at heq
 exact heq.symm
theorem LFunction_apply_zero_of_ne_one {N:ℕ} [NeZero N] (χ:DirichletCharacter ℂ N) (hχ:χ≠1) :
  DirichletCharacter.LFunction χ 0=-(1/(N:ℂ))*∑ a∈Finset.range N,(a:ℂ)*χ a:=by
 have hNpos:0 < N:=NeZero.pos N
 have hNne:(N:ℂ)≠0:=cast_ne_zero.mpr (NeZero.ne N)
 have hN1:N≠1:=by
  intro h;subst h;exact hχ (Subsingleton.elim _ _)
 have h0:χ 0=0:=χ.map_zero' hN1
 change ZMod.LFunction (fun j=>χ j) 0=_
 rw [ZMod.LFunction,neg_zero,cpow_zero,one_mul]
 have hterm:∀ j:ZMod N,
   χ j*HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) 0 =
    χ j*((1/2:ℂ)-(j.val:ℂ)/(N:ℂ)):=by
  intro j
  by_cases hj:j=0
  · simp [hj,h0]
  ·
   have hjpos:0 < j.val:=Nat.pos_of_ne_zero (fun h=>hj ((val_eq_zero j).mp h))
   have hjlt:j.val < N:=val_lt j
   have hx0:0 < (j.val:ℝ)/(N:ℝ):=div_pos (cast_pos.mpr hjpos) (cast_pos.mpr hNpos)
   have hx1:(j.val:ℝ)/(N:ℝ) ≤ 1:=(div_le_one (cast_pos.mpr hNpos)).mpr (cast_le.mpr hjlt.le)
   rw [ZMod.toAddCircle_apply,d21 hx0 hx1]
   push_cast;ring
 simp_rw [hterm]
 have hsum_zero : ∑ j:ZMod N,χ j=0:=by
  have h:=MulChar.sum_eq_zero_of_ne_one hχ
  simpa using h
 calc
  ∑ j:ZMod N,χ j*(1/2-(j.val:ℂ)/(N:ℂ))
   = (1/2:ℂ)*(∑ j:ZMod N,χ j)-(1/(N:ℂ))*(∑ j:ZMod N,(j.val:ℂ)*χ j):=by
    simp only [mul_sub,sum_sub_distrib,mul_sum]
    congr 1 <;> refine sum_congr rfl fun j _=>by ring
  _=-(1/(N:ℂ))*(∑ j:ZMod N,(j.val:ℂ)*χ j):=by rw [hsum_zero,mul_zero,zero_sub,neg_mul]
  _=-(1/(N:ℂ))*∑ a∈Finset.range N,(a:ℂ)*χ a:=by
    congr 1
    refine Finset.sum_nbij' (fun j:ZMod N=>j.val) (fun a:ℕ=>(a:ZMod N))
     (fun j _=>Finset.mem_range.mpr (val_lt j))
     (fun _ _=>Finset.mem_univ _)
     (fun j _=>ZMod.natCast_zmod_val j)
     (fun a ha=>val_natCast_of_lt (Finset.mem_range.mp ha))
     (fun j _=>by rw [ZMod.natCast_zmod_val])
theorem shintani_cone_continuation_unified (η x₁ x₂:ℝ)
  (hη:1 < η) (hx₁:0 < x₁) (hx₁':x₁ ≤ 1) (hx₂:0 ≤ x₂) (hx₂':x₂ ≤ 1) :
  ∃ F:ℂ->ℂ,
   DifferentiableOn ℂ F ({s:ℂ | -1/4 < s.re} \ {1/2,1}) ∧
   (∀ s:ℂ,1 < s.re->F s=(Complex.Gamma (s+1))^2 *
    ∑' p:ℕ × ℕ,(((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η) *
     (((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η⁻¹)):ℂ)^(-s)) ∧
   F 0=((B1 x₁*B1 x₂+(η+η⁻¹)/4*(B2 x₁+B2 x₂):ℝ):ℂ):=by
 rcases eq_or_lt_of_le hx₂ with rfl | hx₂pos
 ·
  obtain ⟨F₁,hF₁_diff,hF₁_tsum,hF₁_zero⟩ :=
   d4 η x₁ 1 hη hx₁ hx₁' zero_lt_one le_rfl
  refine ⟨fun s=>(Complex.Gamma (s+1))^2*HurwitzZeta.hurwitzZeta (x₁:UnitAddCircle) (2*s)+F₁ s,
   ?_,?_,?_⟩
  ·
   intro s hs
   have hsre : -1/4 < s.re:=hs.1
   have hG:DifferentiableAt ℂ (fun z=>(Complex.Gamma (z+1))^2) s :=
    ((Complex.differentiableAt_Gamma (s+1) (fun m=>by
     intro h;have:=congrArg Complex.re h;simp at this
     linarith [hsre,cast_nonneg (α:=ℝ) m])).comp s
     (differentiableAt_id.add (differentiableAt_const (1:ℂ)))).pow 2
   have h2s_ne1:2*s≠1:=by
    intro h;apply hs.2;left
    calc
     s=(2*s)/2:=by ring
     _=1/2:=by rw [h]
   have hH:DifferentiableAt ℂ (fun z=>HurwitzZeta.hurwitzZeta (x₁:UnitAddCircle) (2*z)) s :=
    (HurwitzZeta.differentiableAt_hurwitzZeta _ h2s_ne1).comp s
     ((differentiableAt_const (2:ℂ)).mul differentiableAt_id)
   exact ((hG.mul hH).differentiableWithinAt).add (hF₁_diff s hs)
  ·
   intro s hs
   dsimp only
   have h2s:1 < (2*s).re:=by simp;linarith
   have hhas0:=HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨hx₁.le,hx₁'⟩ h2s
   have hterm0:∀ m:ℕ,
     1/((m:ℂ)+(x₁:ℂ))^(2*s) =
      (((((m:ℝ)+x₁)+((0:ℕ)+(0:ℝ))*η) *
       (((m:ℝ)+x₁)+((0:ℕ)+(0:ℝ))*η⁻¹)):ℂ)^(-s):=by
    intro m
    have hm0:0 < (m:ℝ)+x₁:=by positivity
    have hm_ne:(((m:ℝ)+x₁:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr hm0.ne'
    have hsimp:(((((m:ℝ)+x₁)+((0:ℕ)+(0:ℝ))*η) *
      (((m:ℝ)+x₁)+((0:ℕ)+(0:ℝ))*η⁻¹)):ℂ) =
      ((((m:ℝ)+x₁)*((m:ℝ)+x₁):ℝ):ℂ):=by
     push_cast;ring
    rw [hsimp,ofReal_mul,Complex.mul_cpow_ofReal_nonneg hm0.le hm0.le,
      ← cpow_add _ _ hm_ne,one_div,← cpow_neg,
      ofReal_add,ofReal_natCast]
    congr 1;ring
   have htsum0:HurwitzZeta.hurwitzZeta (x₁:UnitAddCircle) (2*s) =
     ∑' m:ℕ,(((((m:ℝ)+x₁)+((0:ℕ)+(0:ℝ))*η) *
      (((m:ℝ)+x₁)+((0:ℕ)+(0:ℝ))*η⁻¹)):ℂ)^(-s):=by
    rw [← hhas0.tsum_eq];simp_rw [hterm0]
   rw [hF₁_tsum s hs,htsum0,← mul_add]
   congr 1
   let g:ℕ × ℕ->ℂ:=fun p =>
    (((((p.1:ℝ)+x₁)+((p.2:ℝ)+0)*η)*(((p.1:ℝ)+x₁)+((p.2:ℝ)+0)*η⁻¹)):ℂ)^(-s)
   have hsumm1:Summable (fun p:ℕ × ℕ=>g (p.1,p.2+1)):=by
    have hdom:Summable (fun p:ℕ × ℕ=>(((p.1:ℝ)+x₁)^(-s.re))*(((p.2:ℝ)+1)*η⁻¹)^(-s.re)):=by
     have hs1:Summable (fun m:ℕ=>((m:ℝ)+x₁)^(-s.re)):=by
      have h:=(HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨hx₁.le,hx₁'⟩ hs).summable.norm
      refine h.congr fun m=>?_
      have hm0:0 < (m:ℝ)+x₁:=by positivity
      rw [norm_div,norm_one,one_div,← ofReal_natCast,← ofReal_add,
        d27 hm0,← rpow_neg hm0.le]
     have hs2:Summable (fun n:ℕ=>(((n:ℝ)+1)*η⁻¹)^(-s.re)):=by
      have h:=(HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a:=1) ⟨zero_le_one,le_rfl⟩ hs).summable.norm
      have h':Summable (fun n:ℕ=>((n:ℝ)+1)^(-s.re)):=h.congr fun n=>by
       have hn0:0 < (n:ℝ)+1:=by positivity
       rw [norm_div,norm_one,one_div]
       have hcast:((n:ℂ)+((1:ℝ):ℂ))=(((n:ℝ)+1:ℝ):ℂ):=by push_cast;rfl
       rw [hcast,d27 hn0,← rpow_neg hn0.le]
      have hmul:=h'.mul_right ((η⁻¹)^(-s.re))
      refine hmul.congr fun n=>?_
      rw [Real.mul_rpow (by positivity) (by positivity)]
     exact Summable.mul_of_nonneg hs1 hs2 (fun _=>rpow_nonneg (by positivity) _)
      (fun _=>rpow_nonneg (by positivity) _)
    refine Summable.of_norm_bounded hdom fun ⟨m,n⟩=>?_
    have hA:0 < (m:ℝ)+x₁+((n+1:ℕ)+(0:ℝ))*η:=by positivity
    have hB:0 < (m:ℝ)+x₁+((n+1:ℕ)+(0:ℝ))*η⁻¹:=by positivity
    have hprod:0 < ((m:ℝ)+x₁+((n+1:ℕ)+(0:ℝ))*η) *
      ((m:ℝ)+x₁+((n+1:ℕ)+(0:ℝ))*η⁻¹):=mul_pos hA hB
    have hcast:g (m,n+1) =
      ((((m:ℝ)+x₁+((n+1:ℕ)+(0:ℝ))*η) *
       ((m:ℝ)+x₁+((n+1:ℕ)+(0:ℝ))*η⁻¹):ℝ):ℂ)^(-s):=by
     simp only [g];push_cast;rfl
    rw [hcast,d27 hprod,neg_re]
    rw [rpow_neg hprod.le,rpow_neg (by positivity),rpow_neg (by positivity),
      ← mul_inv,inv_le_inv₀ (rpow_pos_of_pos hprod _)
       (mul_pos (rpow_pos_of_pos (by positivity) _) (rpow_pos_of_pos (by positivity) _))]
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine rpow_le_rpow (by positivity) ?_ (by linarith)
    have h1:(m:ℝ)+x₁ ≤ (m:ℝ)+x₁+((n+1:ℕ)+(0:ℝ))*η:=by
     have:0 ≤ (((n+1:ℕ):ℝ)+0)*η:=by positivity
     linarith
    have h2:((n:ℝ)+1)*η⁻¹ ≤ (m:ℝ)+x₁+((n+1:ℕ)+(0:ℝ))*η⁻¹:=by
     push_cast;linarith
    exact mul_le_mul h1 h2 (by positivity) hA.le
   have hsumm0:Summable (fun m:ℕ=>g (m,0)):=by
    refine hhas0.summable.congr fun m=>?_
    have h:=hterm0 m
    simpa only [g,cast_zero,ofReal_zero] using h
   let g0:ℕ × ℕ->ℂ:=fun p=>if p.2=0 then g p else 0
   let g1:ℕ × ℕ->ℂ:=fun p=>if p.2=0 then 0 else g p
   have hg0:HasSum g0 (∑' m:ℕ,g (m,0)):=by
    refine (Function.Injective.hasSum_iff (g:=fun m:ℕ=>(m,0)) (f:=g0)
     (fun a b h=>(Prod.mk.inj h).1) ?_).mp ?_
    ·
     rintro ⟨m,_ | n⟩ hne
     · exact (hne ⟨m,rfl⟩).elim
     · simp [g0]
    · simpa [Function.comp_def,g0] using hsumm0.hasSum
   have hg1:HasSum g1 (∑' p:ℕ × ℕ,g (p.1,p.2+1)):=by
    refine (Function.Injective.hasSum_iff (g:=fun p:ℕ × ℕ=>(p.1,p.2+1)) (f:=g1)
     (fun a b h=>Prod.ext (Prod.mk.inj h).1 (Nat.succ.inj (Prod.mk.inj h).2)) ?_).mp ?_
    ·
     rintro ⟨m,_ | n⟩ hne
     · simp [g1]
     · exact (hne ⟨(m,n),rfl⟩).elim
    · simpa [Function.comp_def,g1] using hsumm1.hasSum
   have htsum_eq:(∑' p:ℕ × ℕ,g p)=(∑' m:ℕ,g (m,0))+(∑' p:ℕ × ℕ,g (p.1,p.2+1)):=by
    have hadd:HasSum g ((∑' m:ℕ,g (m,0))+(∑' p:ℕ × ℕ,g (p.1,p.2+1))):=by
     refine (hg0.add hg1).congr_fun fun p=>?_
     by_cases hp:p.2=0 <;> simp [g0,g1,hp]
    exact hadd.tsum_eq
   have htarget:(∑' p:ℕ × ℕ,(((((p.1:ℝ)+x₁)+((p.2:ℝ)+(0:ℝ))*η) *
      (((p.1:ℝ)+x₁)+((p.2:ℝ)+(0:ℝ))*η⁻¹)):ℂ)^(-s))=∑' p:ℕ × ℕ,g p:=by
    refine tsum_congr fun p=>by simp only [g,ofReal_zero]
   rw [htarget,htsum_eq]
   congr 1
   refine tsum_congr fun ⟨m,n⟩=>by simp only [g];congr 1;push_cast;ring
  ·
   dsimp only
   rw [zero_add,Complex.Gamma_one,one_pow,one_mul,mul_zero,
     d21 hx₁ hx₁',hF₁_zero]
   simp only [B1,B2];push_cast;ring
 · exact d4 η x₁ x₂ hη hx₁ hx₁' hx₂pos hx₂'
end ShintaniCone

open scoped BigOperators Topology nonZeroDivisors
open Complex NumberField Ideal
noncomputable section
namespace H2AlgebraBridge
lemma d24 {t m:ℕ} (ht:2 ≤ t) (hm:m < 2*t) (x y:ℤ)
  (h:(x^2-((t:ℤ)^2+1)*y^2).natAbs=m):(Nat.sqrt m)^2=m:=by
 have go:∀ b a:ℕ,((a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2).natAbs=m->(Nat.sqrt m)^2=m:=by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
   intro a eq
   by_cases bz:b=0
   ·
    subst b
    have base:a^2=m:=by simpa [Int.natAbs_pow] using eq
    simp [← base]
   have bpos:(1:ℤ) ≤ b:=by omega
   have tpos:(2:ℤ) ≤ t:=by omega
   have mlt:(m:ℤ) < 2*t:=by exact_mod_cast hm
   have b2:(1:ℤ) ≤ (b:ℤ)^2:=by nlinarith
   have gap:=mul_le_mul_of_nonneg_left b2 (by positivity:(0:ℤ) ≤ t)
   have e:(a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2=m ∨
     (a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2=-(m:ℤ):=by omega
   have lo:((t:ℤ)-1)*b < a:=by
    by_contra! hh
    have:=(sq_le_sq₀ (by positivity:(0:ℤ) ≤ a)
     (mul_nonneg (by omega) (by positivity):0 ≤ ((t:ℤ)-1)*b)).mpr hh
    rcases e with e | e <;> nlinarith
   have hi:(a:ℤ) < ((t:ℤ)+1)*b:=by
    by_contra! hh
    have:=(sq_le_sq₀ (by positivity:(0:ℤ) ≤ ((t:ℤ)+1)*b)
     (by positivity:(0:ℤ) ≤ a)).mpr hh
    rcases e with e | e <;> nlinarith
   let A:ℤ:=((t:ℤ)^2+1)*b-t*a
   let B:ℤ:=t*b-a
   have bsmall:B.natAbs < b:=by dsimp [B];ring_nf at lo hi;omega
   apply ih B.natAbs bsmall A.natAbs
   have E:A^2-((t:ℤ)^2+1)*B^2=-((a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2):=by
    dsimp [A,B];ring
   simpa only [Int.natCast_natAbs,sq_abs] using
    (show (A^2-((t:ℤ)^2+1)*B^2).natAbs=m by rw [E,Int.natAbs_neg,eq])
 exact go y.natAbs x.natAbs (by simpa only [Int.natCast_natAbs,sq_abs] using h)
lemma d41 {K:Type} [Field K] [NumberField K] {d:ℤ}
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) (z:QuadraticAlgebra ℤ d 0) :
  Algebra.norm ℤ (j z)=z.re^2-d*z.im^2:=by
 have hmat:Algebra.leftMulMatrix (QuadraticAlgebra.basis d 0) z=!![z.re,d*z.im;z.im,z.re]:=by
  ext i k
  fin_cases i <;> fin_cases k <;>
   (rw [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply];simp [QuadraticAlgebra.basis])
 rw [Algebra.norm_eq_of_algEquiv j,Algebra.norm_eq_matrix_det (QuadraticAlgebra.basis d 0),
   hmat,Matrix.det_fin_two]
 simp;ring
def d27 {K:Type} [Field K] [NumberField K] {d:ℤ}
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) {p:ℕ} (hp:0 < p)
  (r:ZMod p) (hr:r^2=(d:ZMod p)):Ideal (𝓞 K) :=
 letI:NeZero p:=⟨hp.ne'⟩
 let h:QuadraticAlgebra ℤ d 0 →ₐ[ℤ] ZMod p :=
  QuadraticAlgebra.lift ⟨r,by simpa [← pow_two,zsmul_eq_mul] using hr⟩
 RingHom.ker (h.toRingHom.comp j.symm.toRingHom)
lemma d5 {K:Type} [Field K] [NumberField K] {d:ℤ}
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) {p:ℕ} (hp:0 < p)
  (r:ZMod p) (hr:r^2=(d:ZMod p)) :
  (d27 j hp r hr).absNorm=p:=by
 haveI:NeZero p:=⟨hp.ne'⟩
 let h:QuadraticAlgebra ℤ d 0 →ₐ[ℤ] ZMod p :=
  QuadraticAlgebra.lift ⟨r,by simpa [← pow_two,zsmul_eq_mul] using hr⟩
 let f:=h.toRingHom.comp j.symm.toRingHom
 have sur:Function.Surjective f:=fun z=>⟨(z.val:ℕ),by simp [f]⟩
 exact (Nat.card_congr (f.quotientKerEquivOfSurjective sur).toEquiv).trans
  (by simp [Nat.card_eq_fintype_card])
lemma d6 {K:Type} [Field K] [NumberField K] {d:ℤ}
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) {p:ℕ} (hp:0 < p)
  (r:ZMod p) (hr:r^2=(d:ZMod p)) (z:QuadraticAlgebra ℤ d 0) :
  j z∈d27 j hp r hr ↔ (z.re:ZMod p)+(z.im:ZMod p)*r=0:=by
 haveI:NeZero p:=⟨hp.ne'⟩
 simp [d27,RingHom.mem_ker,QuadraticAlgebra.lift]
lemma d11 {K:Type} [Field K] [NumberField K] {t:ℕ}
  (ht:2 ≤ t) {d:ℤ} (form:d=(t:ℤ)^2+1) (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K)
  {I:Ideal (𝓞 K)} {m:ℕ} (norm:I.absNorm=m) (hm:m < 2*t)
  (princ:I.IsPrincipal):(Nat.sqrt m)^2=m:=by
 obtain ⟨x,hx⟩:=princ
 obtain ⟨⟨a,b⟩,rfl⟩:=j.surjective x
 rw [submodule_span_eq] at hx
 apply d24 ht hm a b
 simpa only [hx,Ideal.absNorm_span_singleton,d41 j ⟨a,b⟩,form] using norm
lemma d35 {p:ℕ} (hp:p.Prime):(Nat.sqrt p)^2≠p:=by
 intro h
 have hdvd:Nat.sqrt p ∣ p:=⟨Nat.sqrt p,by rw [← sq,h]⟩
 rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h2
 · rw [h1] at h;norm_num at h;exact hp.ne_one h.symm
 · rw [h2] at h;nlinarith [hp.two_le]
lemma d7 {p:ℕ} (hp:p.Prime) (hp2:p≠2) :
  (Nat.sqrt (2*p))^2≠2*p:=by
 intro h
 set k:=Nat.sqrt (2*p)
 have h2dvd:2 ∣ k:=Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨p,by rw [h]⟩
 obtain ⟨m,hm⟩:=h2dvd
 have h4:4*m^2=2*p:=by rw [hm] at h;linarith
 have h2p:2 ∣ p:=⟨m^2,by omega⟩
 exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
theorem inert_of_odd_prime_lt {K:Type} [Field K] [NumberField K] {n t:ℕ}
  (ht2:2 ≤ t) {d:ℤ} (hd2n:d=2*(n:ℤ)) (form:d=(t:ℤ)^2+1)
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) (cl:NumberField.classNumber K=2)
  {p:ℕ} (hp:p.Prime) (hp2:p≠2) (hpt:p < t) :
  ∀ r:ZMod p,r^2≠((t^2+1:ℕ):ZMod p):=by
 classical
 intro r hr
 have hrd:r^2=(d:ZMod p):=by rw [form];simpa using hr
 let P0:=d27 j hp.pos r hrd
 have nP:P0.absNorm=p:=d5 j hp.pos r hrd
 let P:(Ideal (𝓞 K))⁰:=⟨P0,Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by rw [nP];exact hp.ne_zero)⟩
 have hd2:(0:ZMod 2)^2=(d:ZMod 2):=by rw [hd2n];simp [show (2:ZMod 2)=0 from rfl]
 let Q0:=d27 j (by decide:0 < 2) (0:ZMod 2) hd2
 have nQ:Q0.absNorm=2:=d5 j (by decide:0 < 2) (0:ZMod 2) hd2
 let Q:(Ideal (𝓞 K))⁰:=⟨Q0,Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by rw [nQ];decide)⟩
 have hcard:Nat.card (ClassGroup (𝓞 K))=2:=by rwa [Nat.card_eq_fintype_card]
 obtain ⟨u,_,uniq⟩:=(Nat.card_eq_two_iff' 1).mp hcard
 have hP:ClassGroup.mk0 P≠1:=fun h =>
  d35 hp (d11 ht2 form j nP (by omega) ((ClassGroup.mk0_eq_one_iff P.prop).mp h))
 have hQ:ClassGroup.mk0 Q≠1:=fun h=>by
  have:=d11 ht2 form j nQ (by omega) ((ClassGroup.mk0_eq_one_iff Q.prop).mp h)
  norm_num at this
 have same:ClassGroup.mk0 Q=(ClassGroup.mk0 P)⁻¹ :=
  (uniq _ hQ).trans (uniq _ (by simpa using hP)).symm
 obtain ⟨x,_,hx⟩:=ClassGroup.mk0_eq_mk0_inv_iff.mp same
 exact d7 hp hp2
  (d11 ht2 form j (I:=Q.val*P.val) (by rw [map_mul,nQ,nP]) (by omega) ⟨x,hx⟩)
def normZ (d:ℤ) (z:QuadraticAlgebra ℤ d 0):ℤ:=z.re^2-d*z.im^2
lemma d42 (d:ℤ) (x y:QuadraticAlgebra ℤ d 0) :
  normZ d (x*y)=normZ d x*normZ d y:=by
 simp only [normZ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,add_zero]
 ring
lemma d43 (d:ℤ):normZ d 1=1:=by simp [normZ,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
lemma d44 (d:ℤ) (z:QuadraticAlgebra ℤ d 0):normZ d (-z)=normZ d z:=by simp [normZ]
lemma d14 {t:ℕ} (hot:Odd t) {z:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0}
  (hz:z≠0):normZ ((t:ℤ)^2+1) z≠0:=by
 obtain ⟨u,hu⟩:=hot
 have hd_eq:(t:ℤ)^2+1=4*((u:ℤ)^2+(u:ℤ))+2:=by
  have:(t:ℤ)=2*(u:ℤ)+1:=by exact_mod_cast hu
  rw [this];ring
 have hd_mod:((t:ℤ)^2+1)%4=2:=by rw [hd_eq];omega
 have go:∀ b a:ℕ,(a:ℤ)^2=((t:ℤ)^2+1)*(b:ℤ)^2->a=0 ∧ b=0:=by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
   intro a h
   by_cases hb:b=0
   · subst hb;simp at h;exact ⟨h,rfl⟩
   ·
    have h2dvd_a2:(2:ℤ) ∣ (a:ℤ)^2:=by rw [h,hd_eq];exact ⟨(2*((u:ℤ)^2+(u:ℤ))+1)*(b:ℤ)^2,by ring⟩
    have ha2:2 ∣ a:=by
     have:2 ∣ a^2:=by exact_mod_cast h2dvd_a2
     exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
    obtain ⟨a',rfl⟩:=ha2
    have hb2:2 ∣ b:=by
     have h4:4*(a':ℤ)^2=((t:ℤ)^2+1)*(b:ℤ)^2:=by push_cast at h;linarith
     rcases Nat.even_or_odd b with ⟨b',rfl⟩ | ⟨b',rfl⟩
     · exact ⟨b',by omega⟩
     ·
      exfalso
      have hsq:((2*b'+1:ℕ):ℤ)^2=4*((b':ℤ)^2+(b':ℤ))+1:=by push_cast;ring
      rw [hsq,hd_eq] at h4
      have h4':4*(a':ℤ)^2 =
        4*((4*((u:ℤ)^2+(u:ℤ))+2)*((b':ℤ)^2+(b':ℤ))+((u:ℤ)^2+(u:ℤ)))+2:=by
       linarith
      omega
    obtain ⟨b',rfl⟩:=hb2
    have hlt:b' < 2*b':=by omega
    have h':(a':ℤ)^2=((t:ℤ)^2+1)*(b':ℤ)^2:=by push_cast at h;linarith
    obtain ⟨ha',hb'⟩:=ih b' hlt a' h'
    omega
 intro h
 have hsq:(z.re.natAbs:ℤ)^2=((t:ℤ)^2+1)*(z.im.natAbs:ℤ)^2:=by
  simp only [normZ] at h
  rw [Int.natCast_natAbs,Int.natCast_natAbs,sq_abs,sq_abs];linarith
 obtain ⟨h1,h2⟩:=go z.im.natAbs z.re.natAbs hsq
 exact hz (QuadraticAlgebra.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
def d47 (t:ℕ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0:=⟨(t:ℤ),1⟩
def d40 (t:ℕ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0:=⟨-(t:ℤ),1⟩
def d48 (t:ℕ):(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ where
 val:=d47 t
 inv:=d40 t
 val_inv:=by ext <;> simp [d47,d40,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;> ring
 inv_val:=by ext <;> simp [d47,d40,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;> ring
lemma d45 (t:ℕ):normZ ((t:ℤ)^2+1) (d47 t)=-1:=by simp only [normZ,d47];ring
lemma d36 (t:ℕ):normZ ((t:ℤ)^2+1) (d40 t)=-1:=by simp only [normZ,d40];ring
lemma d15 {t:ℕ} (ht:2 ≤ t) (u:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ) :
  ∃ (sgn:ℤ) (k:ℤ),(sgn=1 ∨ sgn=-1) ∧
   (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) =
    (sgn:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
     ((d48 t^k:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0):=by
 have hnorm1:normZ ((t:ℤ)^2+1) (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=1 ∨
   normZ ((t:ℤ)^2+1) (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=-1:=by
  have hmul:normZ ((t:ℤ)^2+1) (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
    normZ ((t:ℤ)^2+1) ((u⁻¹:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=1:=by
   rw [← d42,Units.mul_inv,d43]
  exact Int.eq_one_or_neg_one_of_mul_eq_one hmul
 suffices hgo:∀ (b:ℕ) (z:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0),
   z.im.natAbs=b->(normZ ((t:ℤ)^2+1) z=1 ∨ normZ ((t:ℤ)^2+1) z=-1) →
   ∃ (sgn:ℤ) (k:ℤ),(sgn=1 ∨ sgn=-1) ∧
    z=(sgn:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
     ((d48 t^k:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) by
  exact hgo (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0).im.natAbs u rfl hnorm1
 intro b
 induction b using Nat.strong_induction_on with
 | h b ih =>
  intro z hbz hnz
  by_cases hb0:b=0
  ·
   subst hb0
   have him:z.im=0:=Int.natAbs_eq_zero.mp hbz
   simp only [normZ,him,sq,mul_zero,sub_zero] at hnz
   have hre:z.re=1 ∨ z.re=-1:=by
    rcases hnz with h1 | h1
    · exact mul_self_eq_one_iff.mp h1
    · nlinarith
   refine ⟨z.re,0,hre,?_⟩
   ext <;> simp [him,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  ·
   have him_ne:z.im≠0:=fun h=>hb0 (by rw [← hbz,h];rfl)
   have hb1:(1:ℤ) ≤ |z.im|:=Int.one_le_abs him_ne
   have hb2:(1:ℤ) ≤ z.im^2:=by nlinarith [sq_abs z.im]
   have ht2:(2:ℤ) ≤ (t:ℤ):=by exact_mod_cast ht
   have hgap:(t:ℤ) ≤ (t:ℤ)*z.im^2:=by nlinarith
   have hlo:((t:ℤ)-1)*|z.im| < |z.re|:=by
    by_contra! hh
    have hsq:=(sq_le_sq₀ (abs_nonneg z.re) (by nlinarith)).mpr hh
    simp only [normZ] at hnz
    rw [sq_abs,mul_pow,sq_abs] at hsq
    rcases hnz with h1 | h1 <;> nlinarith
   have hhi : |z.re| < ((t:ℤ)+1)*|z.im|:=by
    by_contra! hh
    have hsq:=(sq_le_sq₀ (by nlinarith) (abs_nonneg z.re)).mpr hh
    simp only [normZ] at hnz
    rw [mul_pow,sq_abs,sq_abs] at hsq
    rcases hnz with h1 | h1 <;> nlinarith
   by_cases hsame:0 ≤ z.re*z.im
   ·
    let z':=d40 t*z
    have hlt:z'.im.natAbs < b:=by
     have him':z'.im=z.re-(t:ℤ)*z.im:=by simp [z',d40,QuadraticAlgebra.im_mul];ring
     have habs : |z.re-(t:ℤ)*z.im| < |z.im|:=by
      rcases le_or_gt 0 z.im with hi | hi
      ·
       have hr:0 ≤ z.re:=by nlinarith [lt_of_le_of_ne hi (Ne.symm him_ne)]
       rw [abs_of_nonneg hi] at hlo hhi ⊢;rw [abs_of_nonneg hr] at hlo hhi
       rw [abs_lt];ring_nf at hlo hhi;constructor <;> linarith
      ·
       have hr:z.re ≤ 0:=by nlinarith
       rw [abs_of_neg hi] at hlo hhi ⊢;rw [abs_of_nonpos hr] at hlo hhi
       rw [abs_lt];ring_nf at hlo hhi;constructor <;> linarith
     rw [him',← hbz]
     exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using habs)
    have hnz':normZ ((t:ℤ)^2+1) z'=1 ∨ normZ ((t:ℤ)^2+1) z'=-1:=by
     rw [d42,d36]
     rcases hnz with h | h <;> [right;left] <;> linarith
    obtain ⟨sgn,k,hsgn,hz'⟩:=ih z'.im.natAbs hlt z' rfl hnz'
    refine ⟨sgn,k+1,hsgn,?_⟩
    calc
     z=(d48 t:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z':=by
       change z=d47 t*(d40 t*z)
       rw [← mul_assoc]
       have:d47 t*d40 t=1:=(d48 t).val_inv
       rw [this,one_mul]
     _=(sgn:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
        ((d48 t:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
         ((d48 t^k:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)):=by
       rw [hz'];ring
     _=(sgn:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
        ((d48 t^(k+1):(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0):=by
       congr 1;rw [zpow_add_one,Units.val_mul,mul_comm]
   ·
    push Not at hsame
    let z':=d47 t*z
    have hlt:z'.im.natAbs < b:=by
     have him':z'.im=z.re+(t:ℤ)*z.im:=by simp [z',d47,QuadraticAlgebra.im_mul];ring
     have habs : |z.re+(t:ℤ)*z.im| < |z.im|:=by
      rcases lt_or_gt_of_ne him_ne with hi | hi
      ·
       have hr:0 ≤ z.re:=by nlinarith
       rw [abs_of_neg hi] at hlo hhi ⊢;rw [abs_of_nonneg hr] at hlo hhi
       rw [abs_lt];ring_nf at hlo hhi;constructor <;> linarith
      ·
       have hr:z.re ≤ 0:=by nlinarith
       rw [abs_of_pos hi] at hlo hhi ⊢;rw [abs_of_nonpos hr] at hlo hhi
       rw [abs_lt];ring_nf at hlo hhi;constructor <;> linarith
     rw [him',← hbz]
     exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using habs)
    have hnz':normZ ((t:ℤ)^2+1) z'=1 ∨ normZ ((t:ℤ)^2+1) z'=-1:=by
     rw [d42,d45]
     rcases hnz with h | h <;> [right;left] <;> linarith
    obtain ⟨sgn,k,hsgn,hz'⟩:=ih z'.im.natAbs hlt z' rfl hnz'
    refine ⟨sgn,k-1,hsgn,?_⟩
    calc
     z=(((d48 t)⁻¹:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z':=by
       change z=d40 t*(d47 t*z)
       rw [← mul_assoc]
       have:d40 t*d47 t=1:=(d48 t).inv_val
       rw [this,one_mul]
     _=(sgn:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
        ((((d48 t)⁻¹:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
         ((d48 t^k:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)):=by
       rw [hz'];ring
     _=(sgn:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
        ((d48 t^(k-1):(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0):=by
       congr 1;rw [zpow_sub_one,Units.val_mul,mul_comm]
lemma d9 {R:Type*} [CommRing R] (f:R →+* ℝ) (u:Rˣ) (q:ℤ) :
  f ((u^q:Rˣ):R)=(f (u:R))^q:=by
 have h:=congrArg Units.val (map_zpow (Units.map f.toMonoidHom) u q)
 simpa [Units.map] using h
def emb₁ (t:ℕ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0 →+* ℝ :=
 (QuadraticAlgebra.lift ⟨Real.sqrt (((t:ℝ)^2+1)),by
  simp [← pow_two,zsmul_eq_mul,sq_sqrt (by positivity:(0:ℝ) ≤ (t:ℝ)^2+1)]⟩).toRingHom
def emb₂ (t:ℕ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0 →+* ℝ :=
 (QuadraticAlgebra.lift ⟨-Real.sqrt (((t:ℝ)^2+1)),by
  simp [← pow_two,zsmul_eq_mul,sq_sqrt (by positivity:(0:ℝ) ≤ (t:ℝ)^2+1)]⟩).toRingHom
lemma emb₁_apply (t:ℕ) (z:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) :
  emb₁ t z=(z.re:ℝ)+(z.im:ℝ)*Real.sqrt ((t:ℝ)^2+1):=by
 simp [emb₁,QuadraticAlgebra.lift]
lemma emb₂_apply (t:ℕ) (z:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) :
  emb₂ t z=(z.re:ℝ)-(z.im:ℝ)*Real.sqrt ((t:ℝ)^2+1):=by
 simp [emb₂,QuadraticAlgebra.lift];ring
lemma emb₁_mul_emb₂ (t:ℕ) (z:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) :
  emb₁ t z*emb₂ t z=(normZ ((t:ℤ)^2+1) z:ℝ):=by
 rw [emb₁_apply,emb₂_apply,normZ]
 have hsq:Real.sqrt ((t:ℝ)^2+1)^2=(t:ℝ)^2+1:=sq_sqrt (by positivity)
 push_cast
 calc
  ((z.re:ℝ)+(z.im:ℝ)*Real.sqrt ((t:ℝ)^2+1)) *
    ((z.re:ℝ)-(z.im:ℝ)*Real.sqrt ((t:ℝ)^2+1))
   = (z.re:ℝ)^2-(z.im:ℝ)^2*(Real.sqrt ((t:ℝ)^2+1)^2):=by ring
  _=(z.re:ℝ)^2-((t:ℝ)^2+1)*(z.im:ℝ)^2:=by rw [hsq];ring
def d49 (t:ℕ):ℝ:=((t:ℝ)+Real.sqrt ((t:ℝ)^2+1))^2
lemma d32 {t:ℕ} (ht:1 ≤ t):1 < d49 t:=by
 have h1:(1:ℝ) ≤ (t:ℝ):=by exact_mod_cast ht
 have h2:0 < Real.sqrt ((t:ℝ)^2+1):=sqrt_pos.mpr (by positivity)
 unfold d49;nlinarith
lemma d38 (t:ℕ):(d49 t)⁻¹=(Real.sqrt ((t:ℝ)^2+1)-(t:ℝ))^2:=by
 have hprod:((t:ℝ)+Real.sqrt ((t:ℝ)^2+1))*(Real.sqrt ((t:ℝ)^2+1)-(t:ℝ))=1:=by
  have hsq:Real.sqrt ((t:ℝ)^2+1)^2=(t:ℝ)^2+1:=sq_sqrt (by positivity)
  nlinarith
 have hsq:d49 t*(Real.sqrt ((t:ℝ)^2+1)-(t:ℝ))^2=1:=by
  unfold d49;rw [← mul_pow,hprod,one_pow]
 exact inv_eq_of_mul_eq_one_right hsq
lemma d33 (t:ℕ):d49 t=(2*(t:ℝ)^2+1)+2*(t:ℝ)*Real.sqrt ((t:ℝ)^2+1):=by
 unfold d49
 have hsq:Real.sqrt ((t:ℝ)^2+1)^2=(t:ℝ)^2+1:=sq_sqrt (by positivity)
 nlinarith
lemma d21 (t:ℕ):(d49 t)⁻¹=(2*(t:ℝ)^2+1)-2*(t:ℝ)*Real.sqrt ((t:ℝ)^2+1):=by
 rw [d38]
 have hsq:Real.sqrt ((t:ℝ)^2+1)^2=(t:ℝ)^2+1:=sq_sqrt (by positivity)
 nlinarith
lemma d30 (t:ℕ):d49 t+(d49 t)⁻¹=4*(t:ℝ)^2+2:=by rw [d21,d33];ring
lemma emb₁_eps (t:ℕ):emb₁ t (d47 t)=(t:ℝ)+Real.sqrt ((t:ℝ)^2+1):=by simp [emb₁_apply,d47]
lemma emb₂_eps (t:ℕ):emb₂ t (d47 t)=(t:ℝ)-Real.sqrt ((t:ℝ)^2+1):=by simp [emb₂_apply,d47]
lemma emb₁_eps_sq (t:ℕ):emb₁ t (d47 t^2)=d49 t:=by rw [map_pow,emb₁_eps];rfl
lemma emb₂_eps_sq (t:ℕ):emb₂ t (d47 t^2)=(d49 t)⁻¹:=by rw [map_pow,emb₂_eps,d38];ring
def d46 (t:ℕ) (m n:ℕ) (k:Fin (2*t)):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0 :=
 ⟨((m:ℤ)+(n:ℤ)+1)+(t:ℤ)*(2*(t:ℤ)*(n:ℤ)+(k.val:ℤ)),
  2*(t:ℤ)*(n:ℤ)+(k.val:ℤ)⟩
lemma emb₁_coneElem {t:ℕ} (ht:0 < t) (m n:ℕ) (k:Fin (2*t)) :
  emb₁ t (d46 t m n k) =
   ((m:ℝ)+(1-(k.val:ℝ)/(2*(t:ℝ)))) +
   ((n:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))*d49 t:=by
 have htR:(t:ℝ)≠0:=cast_ne_zero.mpr ht.ne'
 rw [emb₁_apply,d46,d33];push_cast;field_simp [htR];ring
lemma emb₂_coneElem {t:ℕ} (ht:0 < t) (m n:ℕ) (k:Fin (2*t)) :
  emb₂ t (d46 t m n k) =
   ((m:ℝ)+(1-(k.val:ℝ)/(2*(t:ℝ)))) +
   ((n:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))*(d49 t)⁻¹:=by
 have htR:(t:ℝ)≠0:=cast_ne_zero.mpr ht.ne'
 rw [emb₂_apply,d46,d21];push_cast;field_simp [htR];ring
lemma emb₁_coneElem_pos {t:ℕ} (ht:1 ≤ t) (m n:ℕ) (k:Fin (2*t)) :
  0 < emb₁ t (d46 t m n k):=by
 rw [emb₁_coneElem (by omega)]
 have hk:(k.val:ℝ)/(2*(t:ℝ)) < 1 :=
  (div_lt_one (by positivity)).mpr (by exact_mod_cast k.isLt)
 have h1:0 < (m:ℝ)+(1-(k.val:ℝ)/(2*(t:ℝ))):=by positivity
 have h2:0 ≤ ((n:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))*d49 t:=by
  have:=d32 ht;positivity
 linarith
lemma emb₂_coneElem_pos {t:ℕ} (ht:1 ≤ t) (m n:ℕ) (k:Fin (2*t)) :
  0 < emb₂ t (d46 t m n k):=by
 rw [emb₂_coneElem (by omega)]
 have hk:(k.val:ℝ)/(2*(t:ℝ)) < 1 :=
  (div_lt_one (by positivity)).mpr (by exact_mod_cast k.isLt)
 have h1:0 < (m:ℝ)+(1-(k.val:ℝ)/(2*(t:ℝ))):=by positivity
 have h2:0 ≤ ((n:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))*(d49 t)⁻¹:=by
  have:=d32 ht;positivity
 linarith
lemma d22 {t:ℕ} (ht:1 ≤ t) (m n:ℕ) (k:Fin (2*t)) :
  0 < normZ ((t:ℤ)^2+1) (d46 t m n k):=by
 have h:(0:ℝ) < (normZ ((t:ℤ)^2+1) (d46 t m n k):ℝ):=by rw [← emb₁_mul_emb₂];exact mul_pos (emb₁_coneElem_pos ht m n k) (emb₂_coneElem_pos ht m n k)
 exact_mod_cast h
lemma d10 (t m n:ℕ) (k:Fin (2*t)) :
  normZ ((t:ℤ)^2+1) (d46 t m n k) =
   ((m:ℤ)+(n:ℤ)+1)^2 +
   2*(t:ℤ)*((m:ℤ)+(n:ℤ)+1)*(2*(t:ℤ)*(n:ℤ)+(k.val:ℤ)) -
   (2*(t:ℤ)*(n:ℤ)+(k.val:ℤ))^2:=by
 simp only [normZ,d46];ring
lemma d12 {t:ℕ} (ht:1 ≤ t) (m n:ℕ) (k:Fin (2*t)) :
  1 ≤ emb₁ t (d46 t m n k)/emb₂ t (d46 t m n k) ∧
  emb₁ t (d46 t m n k)/emb₂ t (d46 t m n k) < (d49 t)^2:=by
 have he2:0 < emb₂ t (d46 t m n k):=emb₂_coneElem_pos ht m n k
 have heta:1 < d49 t:=d32 ht
 have heta_pos:0 < d49 t:=by linarith
 constructor
 ·
  rw [one_le_div he2,emb₁_coneElem (by omega),emb₂_coneElem (by omega)]
  have hinv:(d49 t)⁻¹ ≤ d49 t:=by
   have:(d49 t)⁻¹ ≤ 1:=inv_le_one_of_one_le₀ heta.le
   linarith
  have hnn:0 ≤ (n:ℝ)+(k.val:ℝ)/(2*(t:ℝ)):=by positivity
  nlinarith
 ·
  rw [div_lt_iff₀ he2,emb₁_coneElem (by omega),emb₂_coneElem (by omega)]
  have hinv:(d49 t)⁻¹*(d49 t)^2=d49 t:=by field_simp [heta_pos.ne']
  have hk:(k.val:ℝ)/(2*(t:ℝ)) < 1 :=
   (div_lt_one (by positivity)).mpr (by exact_mod_cast k.isLt)
  have h1:0 < (m:ℝ)+(1-(k.val:ℝ)/(2*(t:ℝ))):=by positivity
  have hsq:1 < (d49 t)^2:=by nlinarith
  calc
   ((m:ℝ)+(1-(k.val:ℝ)/(2*(t:ℝ)))) +
     ((n:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))*d49 t
    < ((m:ℝ)+(1-(k.val:ℝ)/(2*(t:ℝ))))*(d49 t)^2 +
     ((n:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))*((d49 t)⁻¹*(d49 t)^2):=by rw [hinv];nlinarith
   _=(d49 t)^2*(((m:ℝ)+(1-(k.val:ℝ)/(2*(t:ℝ)))) +
     ((n:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))*(d49 t)⁻¹):=by ring
lemma d2 {t:ℕ} (ht:2 ≤ t) (hot:Odd t)
  (z:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) (hz:z≠0) :
  ∃! p:ℕ × ℕ × Fin (2*t),
   ∃ u:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ,
    (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z=d46 t p.1 p.2.1 p.2.2:=by
 have heta:1 < d49 t:=d32 (by omega)
 have heta_pos:0 < d49 t:=by linarith
 have hsd:0 < Real.sqrt ((t:ℝ)^2+1):=sqrt_pos.mpr (by positivity)
 have hex:∃ p:ℕ × ℕ × Fin (2*t),
   ∃ u:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ,
    (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z=d46 t p.1 p.2.1 p.2.2:=by
  have hnz:normZ ((t:ℤ)^2+1) z≠0:=d14 hot hz
  obtain ⟨u₁,hu₁⟩:∃ u₁:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ,
    0 < normZ ((t:ℤ)^2+1) ((u₁:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z):=by
   rcases lt_or_gt_of_ne hnz with hneg | hpos
   ·
    refine ⟨d48 t,?_⟩
    rw [d42];change normZ _ (d47 t)*normZ _ z > 0
    rw [d45];linarith
   · exact ⟨1,by simpa using hpos⟩
  let z₁:=(u₁:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z
  have hprod1:0 < emb₁ t z₁*emb₂ t z₁:=by rw [emb₁_mul_emb₂];exact_mod_cast hu₁
  obtain ⟨u₂,he1,he2⟩:∃ u₂:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ,
    0 < emb₁ t ((u₂:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z₁) ∧
    0 < emb₂ t ((u₂:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z₁):=by
   rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod1.ne') with hneg | hpos
   ·
    refine ⟨-1,?_,?_⟩
    · simp [map_neg];linarith
    · simp [map_neg];nlinarith
   · exact ⟨1,by simpa using hpos,by simpa using pos_of_mul_pos_right hprod1 hpos.le⟩
  let z₂:=(u₂:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z₁
  let r:ℝ:=emb₁ t z₂/emb₂ t z₂
  have hr:0 < r:=div_pos he1 he2
  have hlog:0 < 2*Real.log (d49 t):=mul_pos two_pos (log_pos heta)
  let q:ℤ:=-⌊Real.log r/(2*Real.log (d49 t))⌋
  let u₃:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ:=d48 t^(2*q)
  let z₃:=(u₃:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z₂
  have he1_u3:emb₁ t (u₃:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=(d49 t)^q:=by
   have hsq:u₃=(d48 t^(2:ℤ))^q:=by dsimp [u₃];rw [← zpow_mul]
   rw [hsq,d9]
   have h2:emb₁ t ((d48 t^(2:ℤ):(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=d49 t:=by
    change emb₁ t (d47 t^2)=d49 t;exact emb₁_eps_sq t
   rw [h2]
  have he2_u3:emb₂ t (u₃:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=((d49 t)⁻¹)^q:=by
   have hsq:u₃=(d48 t^(2:ℤ))^q:=by dsimp [u₃];rw [← zpow_mul]
   rw [hsq,d9]
   have h2:emb₂ t ((d48 t^(2:ℤ):(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=(d49 t)⁻¹:=by
    change emb₂ t (d47 t^2)=(d49 t)⁻¹;exact emb₂_eps_sq t
   rw [h2]
  have he1_z3:0 < emb₁ t z₃:=by rw [map_mul,he1_u3];exact mul_pos (zpow_pos heta_pos q) he1
  have he2_z3:0 < emb₂ t z₃:=by rw [map_mul,he2_u3];exact mul_pos (zpow_pos (inv_pos.mpr heta_pos) q) he2
  have hratio:emb₁ t z₃/emb₂ t z₃=(d49 t)^(2*q)*r:=by
   have hnum:emb₁ t z₃=(d49 t)^q*emb₁ t z₂:=by rw [map_mul,he1_u3]
   have hden:emb₂ t z₃=((d49 t)⁻¹)^q*emb₂ t z₂:=by rw [map_mul,he2_u3]
   rw [hnum,hden,mul_div_mul_comm]
   have h1:(d49 t)^q/((d49 t)⁻¹)^q=(d49 t)^(2*q):=by rw [inv_zpow,div_inv_eq_mul,← zpow_add₀ heta_pos.ne'];congr 1;ring
   rw [h1]
  have hlo3:1 ≤ emb₁ t z₃/emb₂ t z₃:=by
   rw [hratio]
   have hfl:=Int.floor_le (Real.log r/(2*Real.log (d49 t)))
   have hlog_ge:0 ≤ Real.log ((d49 t)^(2*q)*r):=by
    rw [log_mul (zpow_pos heta_pos _).ne' hr.ne',Real.log_zpow]
    have:((2*q:ℤ):ℝ)=-2*(⌊Real.log r/(2*Real.log (d49 t))⌋ : ℝ):=by
     dsimp [q];push_cast;ring
    rw [this]
    have:=(le_div_iff₀ hlog).mp hfl
    linarith
   exact (Real.log_nonneg_iff (mul_pos (zpow_pos heta_pos _) hr)).mp hlog_ge
  have hhi3:emb₁ t z₃/emb₂ t z₃ < (d49 t)^2:=by
   rw [hratio]
   have hfl:=Int.lt_floor_add_one (Real.log r/(2*Real.log (d49 t)))
   have hlog_lt:Real.log ((d49 t)^(2*q)*r) < Real.log ((d49 t)^2):=by
    rw [log_mul (zpow_pos heta_pos _).ne' hr.ne',Real.log_zpow,log_pow]
    have:((2*q:ℤ):ℝ)=-2*(⌊Real.log r/(2*Real.log (d49 t))⌋ : ℝ):=by
     dsimp [q];push_cast;ring
    rw [this]
    have:=(div_lt_iff₀ hlog).mp hfl
    push_cast at this ⊢;linarith
   exact (Real.log_lt_log_iff (mul_pos (zpow_pos heta_pos _) hr) (pow_pos heta_pos 2)).mp hlog_lt
  have him_nn:0 ≤ z₃.im:=by
   have h1:emb₂ t z₃ ≤ emb₁ t z₃:=(one_le_div he2_z3).mp hlo3
   rw [emb₁_apply,emb₂_apply] at h1
   have:(0:ℝ) ≤ (z₃.im:ℝ):=by nlinarith
   exact_mod_cast this
  have hu_gt:z₃.im < 2*(t:ℤ)*(z₃.re-(t:ℤ)*z₃.im):=by
   have h1:emb₁ t z₃ < (d49 t)^2*emb₂ t z₃:=by
    have:=(div_lt_iff₀ he2_z3).mp hhi3;linarith
   have h2:(d49 t)⁻¹*emb₁ t z₃ < d49 t*emb₂ t z₃:=by
    have:=mul_lt_mul_of_pos_left h1 (inv_pos.mpr heta_pos)
    have hinv:(d49 t)⁻¹*((d49 t)^2*emb₂ t z₃)=d49 t*emb₂ t z₃:=by field_simp [heta_pos.ne']
    linarith
   have hlin:d49 t*emb₂ t z₃-(d49 t)⁻¹*emb₁ t z₃ =
     2*Real.sqrt ((t:ℝ)^2+1)*(2*(t:ℝ)*((z₃.re:ℝ)-(t:ℝ)*(z₃.im:ℝ))-(z₃.im:ℝ)):=by
    rw [emb₁_apply,emb₂_apply,d21,d33];ring
   have hR:(z₃.im:ℝ) < 2*(t:ℝ)*((z₃.re:ℝ)-(t:ℝ)*(z₃.im:ℝ)):=by nlinarith
   exact_mod_cast hR
  let v:ℕ:=z₃.im.toNat
  have hv:(v:ℤ)=z₃.im:=Int.toNat_of_nonneg him_nn
  let n:ℕ:=v/(2*t)
  let k:Fin (2*t):=⟨v%(2*t),mod_lt v (by omega)⟩
  have hvnk:(2*(t:ℤ)*(n:ℤ)+(k.val:ℤ))=z₃.im:=by rw [← hv];exact_mod_cast div_add_mod v (2*t)
  have hu_ge:(n:ℤ)+1 ≤ z₃.re-(t:ℤ)*z₃.im:=by
   have:2*(t:ℤ)*(n:ℤ) ≤ z₃.im:=by rw [← hvnk];omega
   nlinarith
  let m:ℕ:=(z₃.re-(t:ℤ)*z₃.im-(n:ℤ)-1).toNat
  have hm:(m:ℤ)=z₃.re-(t:ℤ)*z₃.im-(n:ℤ)-1:=Int.toNat_of_nonneg (by omega)
  refine ⟨(m,n,k),u₃*u₂*u₁,?_⟩
  have hmul_eq:((u₃*u₂*u₁:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z=z₃:=by simp [z₃,z₂,z₁,mul_assoc]
  rw [hmul_eq]
  ext
  · simp only [d46,hvnk,hm];ring
  · simp only [d46,hvnk]
 obtain ⟨p₀,u₀,hu₀⟩:=hex
 refine ⟨p₀,⟨u₀,hu₀⟩,?_⟩
 rintro ⟨m₁,n₁,k₁⟩ ⟨u₁,hu₁⟩
 let w:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ:=u₁*u₀⁻¹
 have hw:(w:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*d46 t p₀.1 p₀.2.1 p₀.2.2=d46 t m₁ n₁ k₁:=by
  calc
   (w:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*d46 t p₀.1 p₀.2.1 p₀.2.2
    = (u₁:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
      (((u₀⁻¹:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
       ((u₀:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z)):=by rw [← hu₀];simp [w,mul_assoc]
   _=(u₁:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z:=by
      rw [← mul_assoc ((u₀⁻¹:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0),
        Units.inv_mul,one_mul]
   _=d46 t m₁ n₁ k₁:=hu₁
 obtain ⟨sgn,r,hsgn,hwr⟩:=d15 ht w
 have hw_norm_pos:0 < normZ ((t:ℤ)^2+1) (w:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0):=by
  have h1:=d22 (by omega) p₀.1 p₀.2.1 p₀.2.2
  have h2:=d22 (by omega) m₁ n₁ k₁
  have h3:normZ ((t:ℤ)^2+1) (w:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
    normZ ((t:ℤ)^2+1) (d46 t p₀.1 p₀.2.1 p₀.2.2) =
    normZ ((t:ℤ)^2+1) (d46 t m₁ n₁ k₁):=by rw [← d42,hw]
  nlinarith
 have hnorm_pow:∀ k:ℤ,normZ ((t:ℤ)^2+1) ((d48 t^k:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) =
   (((-1:ℤˣ)^k:ℤˣ):ℤ):=by
  let hhom:MonoidHom (QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ ℤˣ :=
   {
    toFun:=fun x =>
     {
      val:=normZ ((t:ℤ)^2+1) (x:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)
      inv:=normZ ((t:ℤ)^2+1) ((x⁻¹:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)
      val_inv:=by rw [← d42,Units.mul_inv,d43]
      inv_val:=by rw [← d42,Units.inv_mul,d43] }
    map_one':=by ext;simp [d43]
    map_mul':=fun a b=>by ext;simp [d42] }
  intro k
  have h:=congrArg Units.val (map_zpow hhom (d48 t) k)
  have h1:hhom (d48 t)=(-1:ℤˣ):=Units.ext (d45 t)
  rw [h1] at h
  exact h
 have hr_even:Even r:=by
  rw [hwr,d42,hnorm_pow] at hw_norm_pos
  have hsgn_sq:normZ ((t:ℤ)^2+1) (sgn:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=1:=by
   rcases hsgn with rfl | rfl <;> simp [normZ,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  rw [hsgn_sq,one_mul] at hw_norm_pos
  rcases Int.even_or_odd r with hev | ⟨k,rfl⟩
  · exact hev
  ·
   exfalso
   have:(((-1:ℤˣ)^(2*k+1):ℤˣ):ℤ)=-1:=by
    rw [zpow_add_one,zpow_mul]
    have hsq:(-1:ℤˣ)^(2:ℤ)=1:=by decide
    rw [hsq,one_zpow,one_mul];rfl
   linarith
 obtain ⟨q,rfl⟩:=hr_even
 have he1_w:emb₁ t (w:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=(sgn:ℝ)*(d49 t)^q:=by
  rw [hwr,map_mul,map_intCast]
  congr 1
  have h2:d48 t^(q+q)=(d48 t^(2:ℤ))^q:=by rw [← zpow_mul,two_mul]
  rw [h2,d9]
  have hsq:emb₁ t ((d48 t^(2:ℤ):(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=d49 t:=by
   change emb₁ t (d47 t^2)=d49 t;exact emb₁_eps_sq t
  rw [hsq]
 have he2_w:emb₂ t (w:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=(sgn:ℝ)*((d49 t)⁻¹)^q:=by
  rw [hwr,map_mul,map_intCast]
  congr 1
  have h2:d48 t^(q+q)=(d48 t^(2:ℤ))^q:=by rw [← zpow_mul,two_mul]
  rw [h2,d9]
  have hsq:emb₂ t ((d48 t^(2:ℤ):(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=(d49 t)⁻¹:=by
   change emb₂ t (d47 t^2)=(d49 t)⁻¹;exact emb₂_eps_sq t
  rw [hsq]
 have hsgn1:sgn=1:=by
  have h1:=emb₁_coneElem_pos (by omega) p₀.1 p₀.2.1 p₀.2.2
  have h2:=emb₁_coneElem_pos (by omega) m₁ n₁ k₁
  have h3:=congrArg (emb₁ t) hw
  rw [map_mul,he1_w] at h3
  rcases hsgn with rfl | rfl
  · rfl
  · exfalso;push_cast at h3;have:0 < (d49 t)^q:=zpow_pos heta_pos q;nlinarith
 have hq0:q=0:=by
  have hb0:=d12 (by omega) p₀.1 p₀.2.1 p₀.2.2
  have hb1:=d12 (by omega) m₁ n₁ k₁
  have hr1:emb₁ t (d46 t m₁ n₁ k₁)/emb₂ t (d46 t m₁ n₁ k₁) =
    (d49 t)^(2*q)*(emb₁ t (d46 t p₀.1 p₀.2.1 p₀.2.2)/emb₂ t (d46 t p₀.1 p₀.2.1 p₀.2.2)):=by
   rw [← hw,map_mul,map_mul,he1_w,he2_w,hsgn1]
   simp only [Int.cast_one,one_mul,mul_div_mul_comm]
   congr 1;rw [inv_zpow,div_inv_eq_mul,← zpow_add₀ heta_pos.ne'];congr 1;ring
  rw [hr1] at hb1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  ·
   have hle:2*q ≤ -2:=by omega
   have hpow:(d49 t)^(2*q) ≤ (d49 t)^(-2:ℤ):=zpow_le_zpow_right₀ heta.le hle
   have h1:(d49 t)^(2*q)*(emb₁ t (d46 t p₀.1 p₀.2.1 p₀.2.2)/emb₂ t (d46 t p₀.1 p₀.2.1 p₀.2.2)) <
     (d49 t)^(-2:ℤ)*(d49 t)^2:=by
    have hpos1:0 < (d49 t)^(2*q):=zpow_pos heta_pos _
    calc
     _ < (d49 t)^(2*q)*(d49 t)^2:=mul_lt_mul_of_pos_left hb0.2 hpos1
     _ ≤ (d49 t)^(-2:ℤ)*(d49 t)^2:=mul_le_mul_of_nonneg_right hpow (pow_nonneg heta_pos.le 2)
   have hone:(d49 t)^(-2:ℤ)*(d49 t)^2=1:=by rw [zpow_neg,zpow_ofNat,inv_mul_cancel₀ (pow_pos heta_pos 2).ne']
   linarith [hb1.1]
  ·
   have hge:2 ≤ 2*q:=by omega
   have hpow:(d49 t)^(2:ℤ) ≤ (d49 t)^(2*q):=zpow_le_zpow_right₀ heta.le hge
   have h1:(d49 t)^2 ≤ (d49 t)^(2*q)*(emb₁ t (d46 t p₀.1 p₀.2.1 p₀.2.2)/emb₂ t (d46 t p₀.1 p₀.2.1 p₀.2.2)):=by
    calc
     (d49 t)^2=(d49 t)^(2:ℤ)*1:=by simp
     _ ≤ (d49 t)^(2*q)*(emb₁ t (d46 t p₀.1 p₀.2.1 p₀.2.2)/emb₂ t (d46 t p₀.1 p₀.2.1 p₀.2.2)) :=
       mul_le_mul hpow hb0.1 zero_le_one (zpow_nonneg heta_pos.le _)
   linarith [hb1.2]
 have hw1:(w:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=1:=by rw [hwr,hsgn1,hq0];simp
 rw [hw1,one_mul] at hw
 have him:=congrArg QuadraticAlgebra.im hw
 have hre:=congrArg QuadraticAlgebra.re hw
 simp only [d46] at him hre
 have hv_eq:2*t*p₀.2.1+p₀.2.2.val=2*t*n₁+k₁.val:=by exact_mod_cast him
 have hn_eq:n₁=p₀.2.1:=by
  have h1:=congrArg (·/(2*t)) hv_eq
  rw [Nat.mul_add_div (by omega),Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt p₀.2.2.isLt,Nat.div_eq_of_lt k₁.isLt,add_zero,add_zero] at h1
  exact h1.symm
 have hk_eq:k₁=p₀.2.2:=Fin.ext (by
  have h1:=congrArg (·%(2*t)) hv_eq
  rw [Nat.mul_add_mod,Nat.mul_add_mod,mod_eq_of_lt p₀.2.2.isLt,mod_eq_of_lt k₁.isLt] at h1
  exact h1.symm)
 have hm_eq:m₁=p₀.1:=by rw [← him,hn_eq] at hre;omega
 exact Prod.ext hm_eq (Prod.ext hn_eq hk_eq)
def chiK_int (n:ℕ) [Fact n.Prime]:DirichletCharacter ℤ (8*n) :=
 DirichletCharacter.changeLevel (dvd_mul_right 8 n) ZMod.χ₈ *
 DirichletCharacter.changeLevel (dvd_mul_left n 8) (quadraticChar (ZMod n))
def chiK (n:ℕ) [Fact n.Prime]:DirichletCharacter ℂ (8*n) :=
 (chiK_int n).ringHomComp (Int.castRingHom ℂ)
lemma d16 {n:ℕ} [Fact n.Prime] (hn4:n%4=1) {p:ℕ} (hp:p.Prime) :
  chiK_int n p =
   if p=2 ∨ p=n then 0
   else @legendreSym p ⟨hp⟩ (2*(n:ℤ)):=by
 haveI:Fact p.Prime:=⟨hp⟩
 have hn2:n≠2:=by omega
 by_cases h2:p=2
 ·
  subst h2
  simp only [true_or,↓reduceIte,chiK_int,MulChar.mul_apply]
  have hcop:¬ IsCoprime (2:ℤ) (8*n:ℕ):=by
   intro h
   have h2dvd:(2:ℤ) ∣ (8*n:ℕ):=⟨4*n,by push_cast;ring⟩
   have hu:=Int.isUnit_iff.mp (h.isUnit_of_dvd' (dvd_refl 2) h2dvd)
   omega
  have h0:(DirichletCharacter.changeLevel (dvd_mul_right 8 n) ZMod.χ₈) (2:ZMod (8*n))=0:=by
   have h:=(DirichletCharacter.apply_eq_zero_iff (DirichletCharacter.changeLevel (dvd_mul_right 8 n) ZMod.χ₈) (2:ℤ)).mpr hcop
   simpa using h
  rw [cast_ofNat,h0,zero_mul]
 ·
  by_cases hpn:p=n
  ·
   subst hpn
   simp only [or_true,↓reduceIte,chiK_int,MulChar.mul_apply]
   have hcop:¬ IsCoprime (p:ℤ) (8*p:ℕ):=by
    intro h
    have hdvd:(p:ℤ) ∣ (8*p:ℕ):=⟨8,by push_cast;ring⟩
    have hu:=Int.isUnit_iff.mp (h.isUnit_of_dvd' (dvd_refl (p:ℤ)) hdvd)
    have:=hp.two_le;omega
   have h0:(DirichletCharacter.changeLevel (dvd_mul_left p 8) (quadraticChar (ZMod p))) (p:ZMod (8*p))=0:=by
    have h:=(DirichletCharacter.apply_eq_zero_iff (DirichletCharacter.changeLevel (dvd_mul_left p 8) (quadraticChar (ZMod p))) (p:ℤ)).mpr hcop
    simpa using h
   rw [h0,mul_zero]
  ·
   simp only [h2,hpn,or_self,↓reduceIte,chiK_int,MulChar.mul_apply]
   have hcop8:Nat.Coprime p 8:=by
    have h2p:¬ 2 ∣ p:=fun h=>h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr h2p).symm.pow_right 3
   have hcopn:Nat.Coprime p n:=(Nat.coprime_primes hp Fact.out).mpr hpn
   have hcop8n:IsCoprime (p:ℤ) (8*n:ℕ):=by exact_mod_cast (hcop8.mul_right hcopn).isCoprime
   have h1:=DirichletCharacter.changeLevel_eq_cast_of_dvd' ZMod.χ₈ (dvd_mul_right 8 n) hcop8n
   have h2':=DirichletCharacter.changeLevel_eq_cast_of_dvd' (quadraticChar (ZMod n)) (dvd_mul_left n 8) hcop8n
   simp only [Int.cast_natCast] at h1 h2'
   rw [h1,h2']
   have hleg2:ZMod.χ₈ (p:ZMod 8)=legendreSym p 2:=by
    have:=legendreSym.at_two (p:=p) h2
    simpa using this.symm
   have hlegn:quadraticChar (ZMod n) (p:ZMod n)=legendreSym p n:=by
    have:quadraticChar (ZMod n) (p:ZMod n)=legendreSym n (p:ℤ):=by simp [legendreSym]
    rw [this]
    exact (legendreSym.quadratic_reciprocity_one_mod_four (p:=n) (q:=p) hn4 h2).symm
   rw [hleg2,hlegn,← legendreSym.mul]
lemma d28 {n:ℕ} [Fact n.Prime] (hn4:n%4=1) :
  chiK_int n (-1:ZMod (8*n))=1:=by
 have hcop:IsCoprime (-1:ℤ) (8*n:ℕ):=isCoprime_one_left.neg_left
 simp only [chiK_int,MulChar.mul_apply]
 have h1:=DirichletCharacter.changeLevel_eq_cast_of_dvd' ZMod.χ₈ (dvd_mul_right 8 n) hcop
 have h2:=DirichletCharacter.changeLevel_eq_cast_of_dvd' (quadraticChar (ZMod n)) (dvd_mul_left n 8) hcop
 simp only [Int.cast_neg,Int.cast_one] at h1 h2
 rw [h1,h2]
 have hv1:ZMod.χ₈ (-1:ZMod 8)=1:=by decide
 have hv2:quadraticChar (ZMod n) (-1:ZMod n)=1:=by
  have:quadraticChar (ZMod n) (-1:ZMod n)=legendreSym n (-1:ℤ):=by simp [legendreSym]
  rw [this,legendreSym.at_neg_one (by omega:n≠2)]
  exact ZMod.χ₄_nat_one_mod_four hn4
 rw [hv1,hv2,mul_one]
lemma d3 {K:Type} [Field K] [NumberField K]
  {I J:Ideal (𝓞 K)} (hle:J ≤ I) (hnorm:J.absNorm=I.absNorm) (hI:I≠⊥):J=I:=by
 obtain ⟨Q,hQ⟩:=Ideal.dvd_iff_le.mpr hle
 have hIne:I.absNorm≠0:=Ideal.absNorm_eq_zero_iff.not.mpr hI
 have hmul:I.absNorm*Q.absNorm=I.absNorm:=by rw [← map_mul,← hQ,hnorm]
 have hQ1:Q.absNorm=1:=mul_left_cancel₀ hIne (by rw [hmul,mul_one])
 rw [hQ,Ideal.absNorm_eq_one_iff.mp hQ1,Ideal.mul_top]
lemma d0 {K:Type} [Field K] [NumberField K] {d:ℤ}
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K):Module.finrank ℤ (𝓞 K)=2:=by
 have h:=LinearEquiv.finrank_eq j.toLinearEquiv
 rw [← h,Module.finrank_eq_card_basis (QuadraticAlgebra.basis d 0)]
 simp
lemma d17 {K:Type} [Field K] [NumberField K] {d:ℤ}
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) (m:ℕ) :
  (Ideal.span {(m:𝓞 K)}).absNorm=m^2:=by
 rw [Ideal.absNorm_span_natCast,d0 j]
lemma d8 {K:Type} [Field K] [NumberField K] {d:ℤ}
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) {a b:ℕ} (ha:0 < a) (hb:0 < b) (hcop:Nat.Coprime a b) :
  Nat.card {I:Ideal (𝓞 K) // I.absNorm=a*b} =
   Nat.card {I:Ideal (𝓞 K) // I.absNorm=a}*Nat.card {I:Ideal (𝓞 K) // I.absNorm=b}:=by
 have hbez:∃ u v:ℤ,u*(a:ℤ)+v*(b:ℤ)=1 :=
  ⟨Nat.gcdA a b,Nat.gcdB a b,by
   have h:=Nat.gcd_eq_gcd_ab a b
   rw [hcop.gcd_eq_one] at h
   have h1:(1:ℤ)=(a:ℤ)*Nat.gcdA a b+(b:ℤ)*Nat.gcdB a b:=by exact_mod_cast h
   linarith⟩
 obtain ⟨u,v,huv⟩:=hbez
 have h1K:(u:𝓞 K)*(a:𝓞 K)+(v:𝓞 K)*(b:𝓞 K)=1:=by exact_mod_cast huv
 have hmul:∀ L:Ideal (𝓞 K),L.absNorm=a*b →
   (L ⊔ Ideal.span {(a:𝓞 K)})*(L ⊔ Ideal.span {(b:𝓞 K)})=L:=by
  intro L hL
  apply le_antisymm
  ·
   rw [Submodule.mul_le]
   intro x hx y hy
   obtain ⟨x₁,hx₁,x₂,hx₂,rfl⟩:=Submodule.mem_sup.mp hx
   obtain ⟨y₁,hy₁,y₂,hy₂,rfl⟩:=Submodule.mem_sup.mp hy
   rw [Ideal.mem_span_singleton] at hx₂ hy₂
   obtain ⟨r₁,rfl⟩:=hx₂
   obtain ⟨r₂,rfl⟩:=hy₂
   have habL:((a*b:ℕ):𝓞 K)∈L:=by rw [← hL];exact Ideal.absNorm_mem L
   have hlast:(a:𝓞 K)*r₁*((b:𝓞 K)*r₂)∈L:=by
    have:(a:𝓞 K)*r₁*((b:𝓞 K)*r₂)=((a*b:ℕ):𝓞 K)*(r₁*r₂):=by push_cast;ring
    rw [this];exact L.mul_mem_right _ habL
   have h1:x₁*(y₁+(b:𝓞 K)*r₂)∈L:=L.mul_mem_right _ hx₁
   have h2:(a:𝓞 K)*r₁*y₁∈L:=L.mul_mem_left _ hy₁
   have heq:(x₁+(a:𝓞 K)*r₁)*(y₁+(b:𝓞 K)*r₂) =
     x₁*(y₁+(b:𝓞 K)*r₂)+((a:𝓞 K)*r₁*y₁+(a:𝓞 K)*r₁*((b:𝓞 K)*r₂)):=by ring
   rw [heq];exact L.add_mem h1 (L.add_mem h2 hlast)
  ·
   intro x hx
   have hx':x=((a:𝓞 K)*(u:𝓞 K))*x+x*((b:𝓞 K)*(v:𝓞 K)):=by
    calc
     x=1*x:=(one_mul x).symm
     _=((u:𝓞 K)*(a:𝓞 K)+(v:𝓞 K)*(b:𝓞 K))*x:=by rw [h1K]
     _=_:=by ring
   rw [hx']
   exact Ideal.add_mem _
    (Ideal.mul_mem_mul (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨(u:𝓞 K),rfl⟩))
     (Ideal.mem_sup_left hx))
    (Ideal.mul_mem_mul (Ideal.mem_sup_left hx)
     (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨(v:𝓞 K),rfl⟩)))
 have hnorms:∀ L:Ideal (𝓞 K),L.absNorm=a*b →
   (L ⊔ Ideal.span {(a:𝓞 K)}).absNorm=a ∧ (L ⊔ Ideal.span {(b:𝓞 K)}).absNorm=b:=by
  intro L hL
  have hprod:(L ⊔ Ideal.span {(a:𝓞 K)}).absNorm*(L ⊔ Ideal.span {(b:𝓞 K)}).absNorm=a*b:=by rw [← map_mul,hmul L hL,hL]
  have hd1:(L ⊔ Ideal.span {(a:𝓞 K)}).absNorm ∣ a^2:=by rw [← d17 j a];exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have hd2:(L ⊔ Ideal.span {(b:𝓞 K)}).absNorm ∣ b^2:=by rw [← d17 j b];exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have hc1:Nat.Coprime (L ⊔ Ideal.span {(a:𝓞 K)}).absNorm b :=
   Nat.Coprime.coprime_dvd_left hd1 (hcop.pow_left 2)
  have hc2:Nat.Coprime (L ⊔ Ideal.span {(b:𝓞 K)}).absNorm a :=
   Nat.Coprime.coprime_dvd_left hd2 (hcop.symm.pow_left 2)
  have hda:(L ⊔ Ideal.span {(a:𝓞 K)}).absNorm ∣ a:=hc1.dvd_of_dvd_mul_right ⟨_,hprod.symm⟩
  have had:a ∣ (L ⊔ Ideal.span {(a:𝓞 K)}).absNorm :=
   hc2.symm.dvd_of_dvd_mul_right ⟨b,by rw [mul_comm,← hprod,mul_comm]⟩
  have ha_eq:(L ⊔ Ideal.span {(a:𝓞 K)}).absNorm=a:=Nat.dvd_antisymm hda had
  have hb_eq:(L ⊔ Ideal.span {(b:𝓞 K)}).absNorm=b :=
   Nat.eq_of_mul_eq_mul_left ha (by rw [← ha_eq,hprod,ha_eq])
  exact ⟨ha_eq,hb_eq⟩
 rw [← Nat.card_prod]
 refine Nat.card_congr
  {
   toFun:=fun L =>
    (⟨L.val ⊔ Ideal.span {(a:𝓞 K)},(hnorms L.val L.prop).1⟩,
    ⟨L.val ⊔ Ideal.span {(b:𝓞 K)},(hnorms L.val L.prop).2⟩)
   invFun:=fun ⟨I,J⟩=>⟨I.val*J.val,by rw [map_mul,I.prop,J.prop]⟩
   left_inv:=fun L=>Subtype.ext (hmul L.val L.prop)
   right_inv:=?_ }
 rintro ⟨⟨I,hI⟩,⟨J,hJ⟩⟩
 have haI:(a:𝓞 K)∈I:=by rw [← hI];exact Ideal.absNorm_mem I
 have hbJ:(b:𝓞 K)∈J:=by rw [← hJ];exact Ideal.absNorm_mem J
 refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> dsimp only
 ·
  apply le_antisymm
  · exact sup_le Ideal.mul_le_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI))
  ·
   intro x hx
   have hx':x=x*((b:𝓞 K)*(v:𝓞 K))+(a:𝓞 K)*((u:𝓞 K)*x):=by
    calc
     x=x*1:=(mul_one x).symm
     _=x*((u:𝓞 K)*(a:𝓞 K)+(v:𝓞 K)*(b:𝓞 K)):=by rw [h1K]
     _=_:=by ring
   rw [hx']
   exact Ideal.add_mem _
    (Ideal.mem_sup_left (Ideal.mul_mem_mul hx (J.mul_mem_right _ hbJ)))
    (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨(u:𝓞 K)*x,rfl⟩))
 ·
  apply le_antisymm
  · exact sup_le Ideal.mul_le_right (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbJ))
  ·
   intro x hx
   have hx':x=((a:𝓞 K)*(u:𝓞 K))*x+(b:𝓞 K)*((v:𝓞 K)*x):=by
    calc
     x=1*x:=(one_mul x).symm
     _=((u:𝓞 K)*(a:𝓞 K)+(v:𝓞 K)*(b:𝓞 K))*x:=by rw [h1K]
     _=_:=by ring
   rw [hx']
   exact Ideal.add_mem _
    (Ideal.mem_sup_left (Ideal.mul_mem_mul (I.mul_mem_right _ haI) hx))
    (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨(v:𝓞 K)*x,rfl⟩))
lemma d1 {K:Type} [Field K] [NumberField K] {n:ℕ}
  [Fact n.Prime] (hn4:n%4=1) {d:ℤ} (hd2n:d=2*(n:ℤ))
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) {p:ℕ} (hp:p.Prime) (k:ℕ) :
  (Nat.card {I:Ideal (𝓞 K) // I.absNorm=p^k} : ℤ) =
   ∑ i∈Finset.range (k+1),(chiK_int n p)^i:=by
 haveI:Fact p.Prime:=⟨hp⟩
 have hn_prime:n.Prime:=Fact.out
 have hχp:=d16 hn4 hp
 have hram:∀ (P:Ideal (𝓞 K)),P.absNorm=p->P^2=Ideal.span {(p:𝓞 K)} →
   ∀ m:ℕ,Nat.card {I:Ideal (𝓞 K) // I.absNorm=p^m}=1:=by
  intro P hPn hP2 m
  have hPprime:P.IsPrime:=Ideal.isPrime_of_irreducible_absNorm (by rw [hPn];exact hp)
  have hPmax:P.IsMaximal:=hPprime.isMaximal (Ideal.absNorm_eq_zero_iff.not.mp (by rw [hPn];exact hp.ne_zero))
  have huniq:∀ m:ℕ,∀ I:Ideal (𝓞 K),I.absNorm=p^m->I=P^m:=by
   intro m
   induction m with
   | zero =>
    intro I hI;simp only [pow_zero] at hI ⊢
    rw [Ideal.one_eq_top];exact Ideal.absNorm_eq_one_iff.mp hI
   | succ m ih =>
    intro I hI
    have hIne1:I≠⊤:=fun h=>by
     rw [h,Ideal.absNorm_top] at hI
     have:1 < p^(m+1):=one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)
     omega
    obtain ⟨M,hMmax,hIM⟩:=Ideal.exists_le_maximal I hIne1
    have hpm:((p^(m+1):ℕ):𝓞 K)∈M:=hIM (by rw [← hI];exact Ideal.absNorm_mem I)
    have hpM:(p:𝓞 K)∈M:=by rw [cast_pow] at hpm;exact hMmax.isPrime.mem_of_pow_mem (m+1) hpm
    have hP2M:P^2 ≤ M:=by rw [hP2];exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpM)
    have hPM:P ≤ M:=hMmax.isPrime.le_of_pow_le hP2M
    have hPeqM:P=M:=hPmax.eq_of_le hMmax.ne_top hPM
    rw [← hPeqM] at hIM
    obtain ⟨I',hII'⟩:=Ideal.dvd_iff_le.mpr hIM
    have hI'norm:I'.absNorm=p^m:=by
     have h1:P.absNorm*I'.absNorm=p*p^m:=by rw [← map_mul,← hII',hI,pow_succ']
     rw [hPn] at h1;exact Nat.eq_of_mul_eq_mul_left hp.pos h1
    rw [hII',ih I' hI'norm,pow_succ']
  have hcard:Nat.card {I:Ideal (𝓞 K) // I.absNorm=p^m}=Nat.card Unit:=by
   refine Nat.card_congr
    {
     toFun:=fun _=>()
     invFun:=fun _=>⟨P^m,by rw [map_pow,hPn]⟩
     left_inv:=fun I=>Subtype.ext (huniq m I.val I.prop).symm
     right_inv:=fun ()=>rfl }
  simpa using hcard
 by_cases h2n:p=2 ∨ p=n
 ·
  have hP:∃ P:Ideal (𝓞 K),P.absNorm=p ∧ P^2=Ideal.span {(p:𝓞 K)}:=by
   have hd0:(0:ZMod p)^2=(d:ZMod p):=by
    rw [hd2n]
    rcases h2n with rfl | rfl
    · simp [show (2:ZMod 2)=0 from rfl]
    · simp
   let P:=d27 j hp.pos 0 hd0
   have hPn:P.absNorm=p:=d5 j hp.pos 0 hd0
   refine ⟨P,hPn,?_⟩
   apply d3
   ·
    rw [sq,Submodule.mul_le]
    intro x hx y hy
    obtain ⟨⟨a₁,b₁⟩,rfl⟩:=j.surjective x
    obtain ⟨⟨a₂,b₂⟩,rfl⟩:=j.surjective y
    rw [d6] at hx hy
    simp only [mul_zero,add_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy
    obtain ⟨c₁,hc₁⟩:=hx
    obtain ⟨c₂,hc₂⟩:=hy
    have hpd:(p:ℤ) ∣ d:=by rw [hd2n];rcases h2n with rfl | rfl <;> [exact ⟨n,by ring⟩;exact ⟨2,by ring⟩]
    obtain ⟨q,hq⟩:=hpd
    rw [Ideal.mem_span_singleton]
    refine ⟨j ⟨(p:ℤ)*c₁*c₂+q*b₁*b₂,c₁*b₂+c₂*b₁⟩,?_⟩
    rw [← map_mul,← map_natCast j,← map_mul]
    congr 1;ext <;> simp [hc₁,hc₂,hq] <;> ring
   · rw [map_pow,hPn,d17 j p]
   · exact Ideal.absNorm_eq_zero_iff.not.mp (by rw [d17 j p];exact pow_ne_zero 2 hp.ne_zero)
  obtain ⟨P,hPn,hP2⟩:=hP
  rw [hram P hPn hP2 k,hχp,if_pos h2n]
  simp [sum_range_succ']
 ·
  push Not at h2n
  rw [hχp,if_neg (by tauto)]
  have hpd:¬ (p:ℤ) ∣ d:=by
   rw [hd2n]
   intro hdvd
   have hnat:p ∣ 2*n:=by exact_mod_cast hdvd
   rcases hp.dvd_mul.mp hnat with h1 | h2
   · exact h2n.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h1)
   · exact h2n.2 ((Nat.prime_dvd_prime_iff_eq hp hn_prime).mp h2)
  have hd_ne:(d:ZMod p)≠0:=by
   intro h;exact hpd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h)
  by_cases hsq:IsSquare (d:ZMod p)
  ·
   have hleg:legendreSym p (2*(n:ℤ))=1:=by rw [← hd2n];exact (legendreSym.eq_one_iff p hd_ne).mpr hsq
   rw [hleg]
   obtain ⟨r,hr⟩:=hsq
   have hr2:r^2=(d:ZMod p):=by rw [sq,← hr]
   have hr2':(-r)^2=(d:ZMod p):=by rw [neg_sq,hr2]
   have hr_ne:r≠0:=fun h=>hd_ne (by rw [← hr2,h];simp)
   have hr_ne_neg:r≠-r:=by
    intro h
    have h2r:(2:ZMod p)*r=0:=by
     calc
      (2:ZMod p)*r=r+r:=two_mul r
      _=r+(-r):=by nth_rw 2 [h]
      _=0:=add_neg_cancel r
    have h2ne:(2:ZMod p)≠0:=by
     intro h20
     have:p ∣ 2:=(natCast_eq_zero_iff 2 p).mp h20
     exact h2n.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    exact hr_ne ((mul_eq_zero.mp h2r).resolve_left h2ne)
   let P₁:=d27 j hp.pos r hr2
   let P₂:=d27 j hp.pos (-r) hr2'
   have hP1n:P₁.absNorm=p:=d5 j hp.pos r hr2
   have hP2n:P₂.absNorm=p:=d5 j hp.pos (-r) hr2'
   have hP1prime:P₁.IsPrime:=Ideal.isPrime_of_irreducible_absNorm (by rw [hP1n];exact hp)
   have hP2prime:P₂.IsPrime:=Ideal.isPrime_of_irreducible_absNorm (by rw [hP2n];exact hp)
   have hP1max:P₁.IsMaximal:=hP1prime.isMaximal (Ideal.absNorm_eq_zero_iff.not.mp (by rw [hP1n];exact hp.ne_zero))
   have hP2max:P₂.IsMaximal:=hP2prime.isMaximal (Ideal.absNorm_eq_zero_iff.not.mp (by rw [hP2n];exact hp.ne_zero))
   have hP1neP2:P₁≠P₂:=by
    intro heq
    have hmem1:j ⟨-(r.val:ℤ),1⟩∈P₁:=by rw [d6];simp
    rw [heq,d6] at hmem1
    simp only [Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_one,one_mul] at hmem1
    have:r=-r:=eq_neg_of_add_eq_zero_left (by
     calc
      r+r=-(-r+-r):=by ring
      _=0:=by rw [hmem1,neg_zero])
    exact hr_ne_neg this
   have hP1P2:P₁*P₂=Ideal.span {(p:𝓞 K)}:=by
    apply d3
    ·
     rw [Submodule.mul_le]
     intro x hx y hy
     obtain ⟨⟨a₁,b₁⟩,rfl⟩:=j.surjective x
     obtain ⟨⟨a₂,b₂⟩,rfl⟩:=j.surjective y
     rw [d6] at hx hy
     have ha1:(a₁:ZMod p)=-((b₁:ZMod p)*r):=eq_neg_of_add_eq_zero_left hx
     have ha2:(a₂:ZMod p)=(b₂:ZMod p)*r:=by
      have:(a₂:ZMod p)-(b₂:ZMod p)*r=0:=by simpa [sub_eq_add_neg,mul_neg] using hy
      exact sub_eq_zero.mp this
     have hre0:((a₁*a₂+d*b₁*b₂:ℤ):ZMod p)=0:=by
      push_cast;rw [ha1,ha2,← hr2];ring
     have him0:((a₁*b₂+b₁*a₂:ℤ):ZMod p)=0:=by
      push_cast;rw [ha1,ha2];ring
     obtain ⟨c₁,hc₁⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hre0
     obtain ⟨c₂,hc₂⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp him0
     rw [Ideal.mem_span_singleton]
     refine ⟨j ⟨c₁,c₂⟩,?_⟩
     rw [← map_mul,← map_natCast j,← map_mul]
     congr 1;ext
     ·
      simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast]
      linarith
     ·
      simp only [QuadraticAlgebra.im_mul,QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast]
      linarith
    · rw [map_mul,hP1n,hP2n,d17 j p,sq]
    · exact Ideal.absNorm_eq_zero_iff.not.mp (by rw [d17 j p];exact pow_ne_zero 2 hp.ne_zero)
   have hsurj:∀ m:ℕ,∀ I:Ideal (𝓞 K),I.absNorm=p^m →
     ∃ i:Fin (m+1),I=P₁^i.val*P₂^(m-i.val):=by
    intro m
    induction m with
    | zero =>
     intro I hI;refine ⟨⟨0,by omega⟩,?_⟩
     simpa using Ideal.absNorm_eq_one_iff.mp hI
    | succ m ih =>
     intro I hI
     have hIne1:I≠⊤:=fun h=>by
      rw [h,Ideal.absNorm_top] at hI
      have:1 < p^(m+1):=one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)
      omega
     obtain ⟨M,hMmax,hIM⟩:=Ideal.exists_le_maximal I hIne1
     have hpm:((p^(m+1):ℕ):𝓞 K)∈M:=hIM (by rw [← hI];exact Ideal.absNorm_mem I)
     have hpM:(p:𝓞 K)∈M:=by rw [cast_pow] at hpm;exact hMmax.isPrime.mem_of_pow_mem (m+1) hpm
     have hP12M:P₁*P₂ ≤ M:=by rw [hP1P2];exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpM)
     rcases hMmax.isPrime.mul_le.mp hP12M with h1 | h2
     ·
      have hPeq:P₁=M:=hP1max.eq_of_le hMmax.ne_top h1
      rw [← hPeq] at hIM
      obtain ⟨I',hII'⟩:=Ideal.dvd_iff_le.mpr hIM
      have hI'n:I'.absNorm=p^m:=by
       have h1:P₁.absNorm*I'.absNorm=p*p^m:=by rw [← map_mul,← hII',hI,pow_succ']
       rw [hP1n] at h1;exact Nat.eq_of_mul_eq_mul_left hp.pos h1
      obtain ⟨i,hi⟩:=ih I' hI'n
      refine ⟨⟨i.val+1,by omega⟩,?_⟩
      rw [hII',hi];dsimp only
      have:m+1-(i.val+1)=m-i.val:=by omega
      rw [this,pow_succ',mul_assoc]
     ·
      have hPeq:P₂=M:=hP2max.eq_of_le hMmax.ne_top h2
      rw [← hPeq] at hIM
      obtain ⟨I',hII'⟩:=Ideal.dvd_iff_le.mpr hIM
      have hI'n:I'.absNorm=p^m:=by
       have h1:P₂.absNorm*I'.absNorm=p*p^m:=by rw [← map_mul,← hII',hI,pow_succ']
       rw [hP2n] at h1;exact Nat.eq_of_mul_eq_mul_left hp.pos h1
      obtain ⟨i,hi⟩:=ih I' hI'n
      refine ⟨⟨i.val,by omega⟩,?_⟩
      rw [hII',hi];dsimp only
      have:m+1-i.val=(m-i.val)+1:=by omega
      rw [this,pow_succ'];ring
   have hinj:Function.Injective (fun i:Fin (k+1) =>
     (⟨P₁^i.val*P₂^(k-i.val),by
      rw [map_mul,map_pow,map_pow,hP1n,hP2n,← pow_add,Nat.add_sub_of_le (by omega)]⟩ :
      {I:Ideal (𝓞 K) // I.absNorm=p^k})):=by
    intro i₁ i₂ heq
    have hval:P₁^i₁.val*P₂^(k-i₁.val)=P₁^i₂.val*P₂^(k-i₂.val):=congrArg Subtype.val heq
    by_contra hne
    have hlt:i₁.val < i₂.val ∨ i₂.val < i₁.val:=lt_or_gt_of_ne (fun h=>hne (Fin.ext h))
    have hcontra:∀ a b:ℕ,a < b->b ≤ k->P₁^a*P₂^(k-a)=P₁^b*P₂^(k-b)->False:=by
     intro a b hab hbk h
     have h1:P₁^a*P₂^(k-b)*P₂^(b-a)=P₁^a*P₂^(k-b)*P₁^(b-a):=by
      have e1:k-b+(b-a)=k-a:=by omega
      have e2:a+(b-a)=b:=by omega
      calc
       P₁^a*P₂^(k-b)*P₂^(b-a)
        = P₁^a*P₂^(k-b+(b-a)):=by rw [mul_assoc,pow_add]
       _=P₁^a*P₂^(k-a):=by rw [e1]
       _=P₁^b*P₂^(k-b):=h
       _=P₁^(a+(b-a))*P₂^(k-b):=by rw [e2]
       _=P₁^a*P₂^(k-b)*P₁^(b-a):=by rw [pow_add];ring
     have hne0:P₁^a*P₂^(k-b)≠0:=by
      rw [Ideal.zero_eq_bot]
      exact Ideal.absNorm_eq_zero_iff.not.mp (by
       rw [map_mul,map_pow,map_pow,hP1n,hP2n]
       exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hp.ne_zero))
     have h2:P₂^(b-a)=P₁^(b-a):=mul_left_cancel₀ hne0 h1
     have hle:P₂^(b-a) ≤ P₁:=by rw [h2];exact Ideal.pow_le_self (by omega)
     exact hP1neP2 (hP2max.eq_of_le hP1max.ne_top (hP1prime.le_of_pow_le hle)).symm
    rcases hlt with h | h
    · exact hcontra i₁.val i₂.val h (by omega) hval
    · exact hcontra i₂.val i₁.val h (by omega) hval.symm
   have hbij:Function.Bijective (fun i:Fin (k+1) =>
     (⟨P₁^i.val*P₂^(k-i.val),by
      rw [map_mul,map_pow,map_pow,hP1n,hP2n,← pow_add,Nat.add_sub_of_le (by omega)]⟩ :
      {I:Ideal (𝓞 K) // I.absNorm=p^k})) :=
    ⟨hinj,fun I=>by obtain ⟨i,hi⟩:=hsurj k I.val I.prop;exact ⟨i,Subtype.ext hi.symm⟩⟩
   have hcard:Nat.card {I:Ideal (𝓞 K) // I.absNorm=p^k}=k+1:=by rw [← Nat.card_congr (Equiv.ofBijective _ hbij)];simp
   rw [hcard];simp
  ·
   have hleg:legendreSym p (2*(n:ℤ))=-1:=by rw [← hd2n];exact (legendreSym.eq_neg_one_iff p).mpr hsq
   rw [hleg]
   have hno_p:∀ I:Ideal (𝓞 K),I.absNorm≠p:=by
    intro I hIp
    haveI hPprime:I.IsPrime:=Ideal.isPrime_of_irreducible_absNorm (by rw [hIp];exact hp)
    haveI:IsDomain (𝓞 K ⧸ I):=Ideal.Quotient.isDomain I
    have hcardQ:Nat.card (𝓞 K ⧸ I)=p:=hIp
    haveI:Finite (𝓞 K ⧸ I):=Nat.finite_of_card_ne_zero (by rw [hcardQ];exact hp.ne_zero)
    letI:Fintype (𝓞 K ⧸ I):=Fintype.ofFinite _
    have hfcard:Fintype.card (𝓞 K ⧸ I)=p:=by rw [← Nat.card_eq_fintype_card,hcardQ]
    have hp_zero:(p:𝓞 K ⧸ I)=0:=by
     rw [← map_natCast (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem]
     rw [← hIp];exact Ideal.absNorm_mem I
    have hrc:ringChar (𝓞 K ⧸ I)=p:=CharP.ringChar_of_prime_eq_zero hp hp_zero
    have:CharP (𝓞 K ⧸ I) p:=hrc ▸ ringChar.charP (𝓞 K ⧸ I)
    let f:ZMod p →+* (𝓞 K ⧸ I):=ZMod.castHom (dvd_refl p) (𝓞 K ⧸ I)
    have hfinj:Function.Injective f:=RingHom.injective f
    have hfsurj:Function.Surjective f :=
     ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj,by rw [ZMod.card,hfcard]⟩).2
    let e:ZMod p ≃+* (𝓞 K ⧸ I):=RingEquiv.ofBijective f ⟨hfinj,hfsurj⟩
    let r:ZMod p:=e.symm (Ideal.Quotient.mk I (j ⟨0,1⟩))
    have hr2:r^2=(d:ZMod p):=by
     apply e.injective
     rw [map_pow,RingEquiv.apply_symm_apply,← map_pow,map_intCast]
     have hsqw:(j ⟨0,1⟩)^2=(d:𝓞 K):=by rw [sq,← map_mul,← map_intCast j];congr 1;ext <;> simp
     rw [hsqw,map_intCast]
    exact hsq ⟨r,by rw [← sq,hr2]⟩
   have hp_max:(Ideal.span {(p:𝓞 K)}).IsMaximal:=by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h=>?_,fun J x hle hxn hxJ=>?_⟩
    ·
     have htop:Ideal.span {(p:𝓞 K)}=⊤:=Ideal.eq_top_of_isUnit_mem _ h isUnit_one
     have:=congrArg Ideal.absNorm htop
     rw [d17 j p,Ideal.absNorm_top] at this
     have:=hp.two_le;nlinarith
    ·
     have hdvd:J.absNorm ∣ p^2:=by rw [← d17 j p];exact Ideal.absNorm_dvd_absNorm_of_le hle
     rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨a,ha,hJa⟩
     have ha2:a=0 ∨ a=1 ∨ a=2:=by omega
     rcases ha2 with rfl | rfl | rfl
     ·
      simp only [pow_zero] at hJa
      rw [Ideal.absNorm_eq_one_iff.mp hJa];trivial
     · simp only [pow_one] at hJa;exact (hno_p J hJa).elim
     ·
      exfalso
      have heq:=d3 hle (by rw [hJa,d17 j p])
       (Ideal.absNorm_eq_zero_iff.not.mp (by rw [hJa];exact pow_ne_zero 2 hp.ne_zero))
      exact hxn (heq ▸ hxJ)
   have hclass:∀ m:ℕ,(Even m->∀ I:Ideal (𝓞 K),I.absNorm=p^m->I=(Ideal.span {(p:𝓞 K)})^(m/2)) ∧
     (Odd m->∀ I:Ideal (𝓞 K),I.absNorm≠p^m):=by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
     rcases m with _ | _ | m
     · refine ⟨fun _ I hI=>by simpa using Ideal.absNorm_eq_one_iff.mp hI,fun h=>by cases h;omega⟩
     · refine ⟨fun h=>by obtain ⟨a,ha⟩:=h;omega,fun _ I=>by simpa using hno_p I⟩
     ·
      have hstep:∀ I:Ideal (𝓞 K),I.absNorm=p^(m+2) →
        ∃ I':Ideal (𝓞 K),I=Ideal.span {(p:𝓞 K)}*I' ∧ I'.absNorm=p^m:=by
       intro I hI
       have hIne1:I≠⊤:=fun h=>by
        rw [h,Ideal.absNorm_top] at hI
        have:1 < p^(m+2):=one_lt_pow₀ hp.one_lt (by omega)
        omega
       obtain ⟨M,hMmax,hIM⟩:=Ideal.exists_le_maximal I hIne1
       have hpm:((p^(m+2):ℕ):𝓞 K)∈M:=hIM (by rw [← hI];exact Ideal.absNorm_mem I)
       have hpM:(p:𝓞 K)∈M:=by rw [cast_pow] at hpm;exact hMmax.isPrime.mem_of_pow_mem (m+2) hpm
       have hpeq:Ideal.span {(p:𝓞 K)}=M :=
        hp_max.eq_of_le hMmax.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpM))
       rw [← hpeq] at hIM
       obtain ⟨I',hII'⟩:=Ideal.dvd_iff_le.mpr hIM
       have hI'n:I'.absNorm=p^m:=Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
        (by
         have h1:(Ideal.span {(p:𝓞 K)}).absNorm*I'.absNorm=p^(m+2):=by rw [← map_mul,← hII',hI]
         rw [d17 j p] at h1
         rw [h1,pow_add,mul_comm])
       exact ⟨I',hII',hI'n⟩
      constructor
      ·
       intro hm I hI
       obtain ⟨I',hII',hI'n⟩:=hstep I hI
       have hme:Even m:=by obtain ⟨r,hr⟩:=hm;exact ⟨r-1,by omega⟩
       have hI'eq:=(ih m (by omega)).1 hme I' hI'n
       rw [hII',hI'eq,show (m+2)/2=m/2+1 by omega,pow_succ']
      ·
       intro hm I hI
       obtain ⟨I',_,hI'n⟩:=hstep I hI
       have hmo:Odd m:=by obtain ⟨r,hr⟩:=hm;exact ⟨r-1,by omega⟩
       exact (ih m (by omega)).2 hmo I' hI'n
   have hsum_alt:∀ m:ℕ,∑ i∈Finset.range (m+1),(-1:ℤ)^i=if Even m then 1 else 0:=by
    intro m
    induction m with
    | zero=>simp
    | succ m ih =>
     rw [sum_range_succ,ih]
     rcases Nat.even_or_odd m with hm | hm
     ·
      have h1:¬ Even (m+1):=by obtain ⟨r,rfl⟩:=hm;rintro ⟨s,hs⟩;omega
      have h2:(-1:ℤ)^(m+1)=-1:=by obtain ⟨r,rfl⟩:=hm;rw [pow_succ,← two_mul,pow_mul];norm_num
      simp [hm,h1,h2]
     ·
      have h1:Even (m+1):=by obtain ⟨r,rfl⟩:=hm;exact ⟨r+1,by ring⟩
      have h2:¬ Even m:=by obtain ⟨r,rfl⟩:=hm;rintro ⟨s,hs⟩;omega
      have h3:(-1:ℤ)^(m+1)=1:=by obtain ⟨r,rfl⟩:=hm;rw [show 2*r+1+1=2*(r+1) by ring,pow_mul];norm_num
      simp [h1,h2,h3]
   rw [hsum_alt k]
   rcases Nat.even_or_odd k with hk | hk
   ·
    rw [if_pos hk]
    have hcard:Nat.card {I:Ideal (𝓞 K) // I.absNorm=p^k}=Nat.card Unit:=by
     refine Nat.card_congr
      {
       toFun:=fun _=>()
       invFun:=fun _=>⟨(Ideal.span {(p:𝓞 K)})^(k/2),by
        rw [map_pow,d17 j p,← pow_mul]
        obtain ⟨r,rfl⟩:=hk;congr 1;omega⟩
       left_inv:=fun I=>Subtype.ext ((hclass k).1 hk I.val I.prop).symm
       right_inv:=fun ()=>rfl }
    simpa using hcard
   ·
    have hne:¬ Even k:=by obtain ⟨r,rfl⟩:=hk;rintro ⟨s,hs⟩;omega
    rw [if_neg hne]
    have:IsEmpty {I:Ideal (𝓞 K) // I.absNorm=p^k}:=⟨fun I=>(hclass k).2 hk I.val I.prop⟩
    simp
theorem d29 {K:Type} [Field K] [NumberField K] {n:ℕ}
  [Fact n.Prime] (hn4:n%4=1) {d:ℤ} (hd2n:d=2*(n:ℤ))
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) (m:ℕ) (hm:1 ≤ m) :
  (Nat.card {I:Ideal (𝓞 K) // I.absNorm=m} : ℤ) =
   ∑ e∈m.divisors,chiK_int n e:=by
 induction m using Nat.strong_induction_on with
 | h m ih =>
  by_cases hm1:m=1
  ·
   subst hm1
   have hcard:Nat.card {I:Ideal (𝓞 K) // I.absNorm=1}=1:=by
    have h:Nat.card {I:Ideal (𝓞 K) // I.absNorm=1}=Nat.card Unit :=
     Nat.card_congr
      {
       toFun:=fun _=>()
       invFun:=fun _=>⟨⊤,Ideal.absNorm_top⟩
       left_inv:=fun I=>Subtype.ext (Ideal.absNorm_eq_one_iff.mp I.prop).symm
       right_inv:=fun ()=>rfl }
    simpa using h
   simp [hcard]
  ·
   have hm2:2 ≤ m:=by omega
   let p:=m.minFac
   have hp:p.Prime:=Nat.minFac_prime (by omega)
   let k:=m.factorization p
   have hk1:1 ≤ k:=Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd m)
   have hpk_dvd:p^k ∣ m:=Nat.ordProj_dvd m p
   let m':=m/p^k
   have hm_eq:m=p^k*m':=(Nat.mul_div_cancel' hpk_dvd).symm
   have hm'_pos:1 ≤ m':=Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
   have hcop:Nat.Coprime (p^k) m':=by
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr ?_ |>.pow_left k
    intro hdvd
    have h1:p^(k+1) ∣ m:=by
     obtain ⟨q,hq⟩:=hdvd
     exact ⟨q,by rw [hm_eq,hq,pow_succ];ring⟩
    have h2:=(hp.pow_dvd_iff_le_factorization (by omega)).mp h1
    omega
   by_cases hm'1:m'=1
   ·
    have hmpk:m=p^k:=by rw [hm_eq,hm'1,mul_one]
    rw [hmpk,d1 hn4 hd2n j hp k,Nat.divisors_prime_pow hp,Finset.sum_map]
    refine sum_congr rfl fun i _=>by simp
   ·
    have hm'_lt:m' < m:=by
     have:1 < p^k:=one_lt_pow₀ hp.one_lt (by omega)
     nlinarith
    rw [hm_eq,d8 j (pow_pos hp.pos k) hm'_pos hcop,cast_mul,
      d1 hn4 hd2n j hp k,ih m' hm'_lt hm'_pos]
    have hdiv:(p^k*m').divisors=((p^k).divisors ×ˢ m'.divisors).image (fun x=>x.1*x.2):=by
     ext x;simp only [Nat.mem_divisors,Finset.mem_image,Finset.mem_product,Prod.exists]
     constructor
     ·
      rintro ⟨hx,hne⟩
      refine ⟨Nat.gcd x (p^k),Nat.gcd x m',⟨⟨Nat.gcd_dvd_right _ _,(pow_pos hp.pos k).ne'⟩,
       ⟨Nat.gcd_dvd_right _ _,by omega⟩⟩,?_⟩
      have h1:Nat.Coprime (Nat.gcd x (p^k)) (Nat.gcd x m') :=
       hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _) |>.coprime_dvd_right (Nat.gcd_dvd_right _ _)
      have hd1:Nat.gcd x (p^k)*Nat.gcd x m' ∣ x :=
       h1.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hd2:x ∣ Nat.gcd x (p^k)*Nat.gcd x m':=by
       have hgcd:=hcop.gcd_mul x
       rw [Nat.gcd_eq_left hx] at hgcd
       exact dvd_of_eq hgcd
      exact Nat.dvd_antisymm hd1 hd2
     ·
      rintro ⟨a,b,⟨⟨ha,_⟩,⟨hb,_⟩⟩,rfl⟩
      exact ⟨mul_dvd_mul ha hb,mul_ne_zero (pow_pos hp.pos k).ne' (by omega)⟩
    rw [hdiv,Finset.sum_image]
    ·
     rw [Finset.sum_product]
     have hpk_sum : ∑ i∈Finset.range (k+1),chiK_int n p^i=∑ a∈(p^k).divisors,chiK_int n a:=by
      rw [Nat.divisors_prime_pow hp,Finset.sum_map]
      refine sum_congr rfl fun i _=>by simp
     rw [hpk_sum,sum_mul]
     refine sum_congr rfl fun a _=>?_
     rw [mul_sum]
     refine sum_congr rfl fun b _=>?_
     rw [cast_mul,map_mul]
    ·
     intro x hx y hy hxy
     dsimp only at hxy
     simp only [Finset.mem_coe,Finset.mem_product,Nat.mem_divisors] at hx hy
     have hc1:Nat.Coprime x.1 y.2:=hcop.coprime_dvd_left hx.1.1 |>.coprime_dvd_right hy.2.1
     have hc2:Nat.Coprime y.1 x.2:=hcop.coprime_dvd_left hy.1.1 |>.coprime_dvd_right hx.2.1
     have h1:x.1=y.1:=Nat.dvd_antisymm
      (hc1.dvd_of_dvd_mul_right ⟨x.2,hxy.symm⟩)
      (hc2.dvd_of_dvd_mul_right ⟨y.2,hxy⟩)
     have hx1pos:0 < x.1:=Nat.pos_of_ne_zero (fun h0=>hx.1.2 (zero_dvd_iff.mp (h0 ▸ hx.1.1)))
     have h2:x.2=y.2:=Nat.eq_of_mul_eq_mul_left hx1pos (by rw [← h1] at hxy;exact hxy)
     exact Prod.ext h1 h2
def coneNorm (t a b:ℕ) (k:Fin (2*t)):ℤ :=
 ((a:ℤ)+(b:ℤ)+1)^2 +
 2*(t:ℤ)*((a:ℤ)+(b:ℤ)+1)*(2*(t:ℤ)*(b:ℤ)+(k.val:ℤ)) -
 (2*(t:ℤ)*(b:ℤ)+(k.val:ℤ))^2
lemma d25 (t a b:ℕ) (k:Fin (2*t)) :
  coneNorm t a b k=normZ ((t:ℤ)^2+1) (d46 t a b k) :=
 (d10 t a b k).symm
lemma d37 {t:ℕ} (ht:1 ≤ t) (a b:ℕ) (k:Fin (2*t)) :
  0 < coneNorm t a b k:=by
 rw [d25];exact d22 ht a b k
lemma d31 {t:ℕ} (M a b m n:ℕ) (k:Fin (2*t)) :
  ((coneNorm t (M*m+a) (M*n+b) k:ℤ):ZMod M)=((coneNorm t a b k:ℤ):ZMod M):=by
 simp only [coneNorm]
 push_cast
 simp only [natCast_self,zero_mul,zero_add]
lemma d26 {t:ℕ} (a b:ℕ) (k:Fin (2*t)) :
  2 ∣ coneNorm t a b k ↔ (a+b+1+k.val)%2=0:=by
 have h1:coneNorm t a b k=((a:ℤ)+(b:ℤ)+1)^2-(k.val:ℤ)^2 +
   2*((t:ℤ)*((a:ℤ)+(b:ℤ)+1)*(2*(t:ℤ)*(b:ℤ)+(k.val:ℤ)) -
    2*(t:ℤ)^2*(b:ℤ)^2-2*(t:ℤ)*(b:ℤ)*(k.val:ℤ)):=by
  simp only [coneNorm];ring
 rw [h1,Int.dvd_add_left (dvd_mul_right 2 _)]
 have hdiff:((a:ℤ)+(b:ℤ)+1)^2-(k.val:ℤ)^2 =
   ((a+b+1+k.val:ℕ):ℤ)*((a:ℤ)+(b:ℤ)+1-(k.val:ℤ)):=by push_cast;ring
 rw [hdiff]
 constructor
 ·
  intro hd
  rcases Int.prime_two.dvd_mul.mp hd with h | h
  ·
   have:2 ∣ (a+b+1+k.val):=by exact_mod_cast h
   omega
  ·
   obtain ⟨c,hc⟩:=h
   have:((a+b+1+k.val:ℕ):ℤ)=2*(c+(k.val:ℤ)):=by push_cast;linarith
   omega
 ·
  intro hm
  have:(2:ℤ) ∣ ((a+b+1+k.val:ℕ):ℤ):=by exact_mod_cast (Nat.dvd_of_mod_eq_zero hm)
  exact dvd_mul_of_dvd_left this _
lemma d18 {t:ℕ} (hot:Odd t) (a b:ℕ) (k:Fin (2*t)) :
  ((d46 t a b k).re:ZMod 2)=0 ↔ (a+b+1+k.val)%2=0:=by
 rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
 obtain ⟨u,hu⟩:=hot
 have htZ:(t:ℤ)=2*(u:ℤ)+1:=by exact_mod_cast hu
 have hre:(d46 t a b k).re=((a+b+1+k.val:ℕ):ℤ) +
   2*((u:ℤ)*(2*(t:ℤ)*(b:ℤ)+(k.val:ℤ))+(t:ℤ)*(b:ℤ)):=by
  simp only [d46];rw [htZ];push_cast;ring
 rw [hre,cast_ofNat,Int.dvd_add_left (dvd_mul_right 2 _)]
 constructor
 ·
  intro h
  have hd:2 ∣ (a+b+1+k.val):=by exact_mod_cast h
  exact Nat.mod_eq_zero_of_dvd hd
 · intro h;exact_mod_cast Nat.dvd_of_mod_eq_zero h
private lemma d19 {K:Type} [Field K] [NumberField K] {t:ℕ}
  (ht2:2 ≤ t) (hot:Odd t)
  (j:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0 ≃ₐ[ℤ] 𝓞 K)
  {p₁ p₂:ℕ × ℕ × Fin (2*t)}
  (hspan:Ideal.span {j (d46 t p₁.1 p₁.2.1 p₁.2.2)}=Ideal.span {j (d46 t p₂.1 p₂.2.1 p₂.2.2)}) :
  p₁=p₂:=by
 obtain ⟨uK,huK⟩:=Ideal.span_singleton_eq_span_singleton.mp hspan
 let u:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ:=Units.map j.symm.toRingHom.toMonoidHom uK
 have hu:(u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*d46 t p₁.1 p₁.2.1 p₁.2.2 =
   d46 t p₂.1 p₂.2.1 p₂.2.2:=by
  apply j.injective
  rw [map_mul]
  have huj:j (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=(uK:𝓞 K):=by simp [u]
  rw [huj,mul_comm,huK]
 have hne:d46 t p₁.1 p₁.2.1 p₁.2.2≠0:=fun h0=>by
  have:=d22 (by omega) p₁.1 p₁.2.1 p₁.2.2
  rw [h0] at this;simp [normZ] at this
 obtain ⟨p₀,_,huniq⟩:=d2 ht2 hot (d46 t p₁.1 p₁.2.1 p₁.2.2) hne
 exact (huniq p₁ ⟨1,by simp⟩).trans (huniq p₂ ⟨u,hu⟩).symm
lemma d13 {K:Type} [Field K] [NumberField K] {n t:ℕ}
  (ht2:2 ≤ t) (hot:Odd t) (hshape:2*n=t^2+1)
  (j:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0 ≃ₐ[ℤ] 𝓞 K)
  (hcl:NumberField.classNumber K=2) (m:ℕ) (hm:1 ≤ m) :
  Nat.card {I:Ideal (𝓞 K) // I.absNorm=m} =
   Nat.card {p:ℕ × ℕ × Fin (2*t) // (coneNorm t p.1 p.2.1 p.2.2).natAbs=m} +
   Nat.card {p:ℕ × ℕ × Fin (2*t) //
    (p.1+p.2.1+1+p.2.2.val)%2=0 ∧ (coneNorm t p.1 p.2.1 p.2.2).natAbs=2*m}:=by
 classical
 have hd2n:((t:ℤ)^2+1)=2*(n:ℤ):=by exact_mod_cast hshape.symm
 have hd2:(0:ZMod 2)^2=(((t:ℤ)^2+1:ℤ):ZMod 2):=by rw [hd2n];simp [show (2:ZMod 2)=0 from rfl]
 let Q0:=d27 j (by decide:0 < 2) (0:ZMod 2) hd2
 have nQ:Q0.absNorm=2:=d5 j (by decide:0 < 2) (0:ZMod 2) hd2
 have hQ0ne0:Q0≠⊥:=Ideal.absNorm_eq_zero_iff.not.mp (by rw [nQ];decide)
 let Q:(Ideal (𝓞 K))⁰:=⟨Q0,Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by rw [nQ];decide)⟩
 have hcardCl:Nat.card (ClassGroup (𝓞 K))=2:=by rwa [Nat.card_eq_fintype_card]
 obtain ⟨uCl,_,uniqCl⟩:=(Nat.card_eq_two_iff' 1).mp hcardCl
 have hQnot1:ClassGroup.mk0 Q≠1:=fun h=>by
  have:=d11 ht2 rfl j nQ (by omega) ((ClassGroup.mk0_eq_one_iff Q.prop).mp h)
  norm_num at this
 have hfinAll:Finite {I:Ideal (𝓞 K) // I.absNorm=m} :=
  Set.finite_coe_iff.mpr (Ideal.finite_setOfPred_absNorm_eq m)
 have hfin1:Finite {I:Ideal (𝓞 K) // I.absNorm=m ∧ I.IsPrincipal} :=
  Finite.of_injective (fun I:{I:Ideal (𝓞 K) // I.absNorm=m ∧ I.IsPrincipal}=>(⟨I.val,I.prop.1⟩:{I:Ideal (𝓞 K) // I.absNorm=m}))
   (fun a b h=>Subtype.ext (by simpa using congrArg Subtype.val h))
 have hfin2:Finite {I:Ideal (𝓞 K) // I.absNorm=m ∧ ¬ I.IsPrincipal} :=
  Finite.of_injective (fun I:{I:Ideal (𝓞 K) // I.absNorm=m ∧ ¬ I.IsPrincipal}=>(⟨I.val,I.prop.1⟩:{I:Ideal (𝓞 K) // I.absNorm=m}))
   (fun a b h=>Subtype.ext (by simpa using congrArg Subtype.val h))
 have hsplit:Nat.card {I:Ideal (𝓞 K) // I.absNorm=m} =
   Nat.card {I:Ideal (𝓞 K) // I.absNorm=m ∧ I.IsPrincipal} +
   Nat.card {I:Ideal (𝓞 K) // I.absNorm=m ∧ ¬ I.IsPrincipal}:=by
  rw [← Nat.card_sum]
  refine Nat.card_congr
   {
    toFun:=fun I=>if h:I.val.IsPrincipal then Sum.inl ⟨I.val,I.prop,h⟩ else Sum.inr ⟨I.val,I.prop,h⟩
    invFun:=Sum.elim (fun I=>⟨I.val,I.prop.1⟩) (fun I=>⟨I.val,I.prop.1⟩)
    left_inv:=fun I=>by by_cases h:I.val.IsPrincipal <;> simp [h]
    right_inv:=fun x=>by rcases x with ⟨I,h1,h2⟩ | ⟨I,h1,h2⟩ <;> simp [h2] }
 rw [hsplit]
 have hbij1:Nat.card {I:Ideal (𝓞 K) // I.absNorm=m ∧ I.IsPrincipal} =
   Nat.card {p:ℕ × ℕ × Fin (2*t) // (coneNorm t p.1 p.2.1 p.2.2).natAbs=m}:=by
  refine (Nat.card_congr (Equiv.ofBijective
   (fun p:{p:ℕ × ℕ × Fin (2*t) // (coneNorm t p.1 p.2.1 p.2.2).natAbs=m} =>
    (⟨Ideal.span {j (d46 t p.val.1 p.val.2.1 p.val.2.2)},
     by rw [Ideal.absNorm_span_singleton,d41,← normZ,← d25];exact p.prop,
     ⟨j (d46 t p.val.1 p.val.2.1 p.val.2.2),submodule_span_eq.symm⟩⟩ :
     {I:Ideal (𝓞 K) // I.absNorm=m ∧ I.IsPrincipal})) ?_)).symm
  constructor
  ·
   intro p₁ p₂ heq
   exact Subtype.ext (d19 ht2 hot j (congrArg Subtype.val heq))
  ·
   rintro ⟨I,hIm,⟨x,hx⟩⟩
   rw [submodule_span_eq] at hx
   obtain ⟨z,rfl⟩:=j.surjective x
   have hz:z≠0:=fun h0=>by
    rw [h0,map_zero,Ideal.span_singleton_zero] at hx
    rw [hx,Ideal.absNorm_bot] at hIm;omega
   obtain ⟨p,⟨u,hu⟩,_⟩:=d2 ht2 hot z hz
   have hspan:Ideal.span {j (d46 t p.1 p.2.1 p.2.2)}=I:=by
    have hunit:IsUnit (j (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)) :=
     j.toRingHom.isUnit_map u.isUnit
    rw [← hu,map_mul,mul_comm,Ideal.span_singleton_mul_right_unit hunit,← hx]
   have hnorm:(coneNorm t p.1 p.2.1 p.2.2).natAbs=m:=by rw [d25,normZ,← d41 j,← Ideal.absNorm_span_singleton,hspan,hIm]
   exact ⟨⟨p,hnorm⟩,Subtype.ext hspan⟩
 have hbij2:Nat.card {I:Ideal (𝓞 K) // I.absNorm=m ∧ ¬ I.IsPrincipal} =
   Nat.card {p:ℕ × ℕ × Fin (2*t) //
    (p.1+p.2.1+1+p.2.2.val)%2=0 ∧ (coneNorm t p.1 p.2.1 p.2.2).natAbs=2*m}:=by
  have hmemQ:∀ p:ℕ × ℕ × Fin (2*t),
    (p.1+p.2.1+1+p.2.2.val)%2=0 ↔ j (d46 t p.1 p.2.1 p.2.2)∈Q0:=fun p=>by
   rw [d6,mul_zero,add_zero,d18 hot]
  have hfwd_ex:∀ p:{p:ℕ × ℕ × Fin (2*t) //
    (p.1+p.2.1+1+p.2.2.val)%2=0 ∧ (coneNorm t p.1 p.2.1 p.2.2).natAbs=2*m},
    ∃ I:Ideal (𝓞 K),Ideal.span {j (d46 t p.val.1 p.val.2.1 p.val.2.2)}=Q0*I ∧
     I.absNorm=m ∧ ¬ I.IsPrincipal:=by
   intro p
   have hle:Ideal.span {j (d46 t p.val.1 p.val.2.1 p.val.2.2)} ≤ Q0 :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((hmemQ p.val).mp p.prop.1))
   obtain ⟨I,hI⟩:=Ideal.dvd_iff_le.mpr hle
   have hIn:I.absNorm=m:=by
    have h1:Q0.absNorm*I.absNorm=2*m:=by
     rw [← map_mul,← hI,Ideal.absNorm_span_singleton,d41,← normZ,← d25]
     exact p.prop.2
    rw [nQ] at h1;omega
   have hInotP:¬ I.IsPrincipal:=by
    intro hIp
    have hIne0:I∈(Ideal (𝓞 K))⁰:=Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by rw [hIn];omega)
    let I0:(Ideal (𝓞 K))⁰:=⟨I,hIne0⟩
    have hI1:ClassGroup.mk0 I0=1:=(ClassGroup.mk0_eq_one_iff I0.prop).mpr hIp
    have hQI1:ClassGroup.mk0 (Q*I0)=1 :=
     (ClassGroup.mk0_eq_one_iff (Q*I0).prop).mpr
      ⟨j (d46 t p.val.1 p.val.2.1 p.val.2.2),by rw [submodule_span_eq];exact hI.symm⟩
    rw [map_mul,hI1,mul_one] at hQI1
    exact hQnot1 hQI1
   exact ⟨I,hI,hIn,hInotP⟩
  let fwd:{p:ℕ × ℕ × Fin (2*t) //
    (p.1+p.2.1+1+p.2.2.val)%2=0 ∧ (coneNorm t p.1 p.2.1 p.2.2).natAbs=2*m} →
    {I:Ideal (𝓞 K) // I.absNorm=m ∧ ¬ I.IsPrincipal} :=
   fun p=>⟨(hfwd_ex p).choose,(hfwd_ex p).choose_spec.2⟩
  refine (Nat.card_congr (Equiv.ofBijective fwd ?_)).symm
  constructor
  ·
   intro p₁ p₂ heq
   have hIeq:(hfwd_ex p₁).choose=(hfwd_ex p₂).choose:=congrArg Subtype.val heq
   have hspan:Ideal.span {j (d46 t p₁.val.1 p₁.val.2.1 p₁.val.2.2)} =
     Ideal.span {j (d46 t p₂.val.1 p₂.val.2.1 p₂.val.2.2)}:=by
    rw [(hfwd_ex p₁).choose_spec.1,(hfwd_ex p₂).choose_spec.1,hIeq]
   exact Subtype.ext (d19 ht2 hot j hspan)
  ·
   rintro ⟨I,hIm,hInotP⟩
   let I0:(Ideal (𝓞 K))⁰:=⟨I,Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by rw [hIm];omega)⟩
   have hIcl:ClassGroup.mk0 I0≠1:=fun h=>hInotP ((ClassGroup.mk0_eq_one_iff I0.prop).mp h)
   have hsame:ClassGroup.mk0 Q=(ClassGroup.mk0 I0)⁻¹ :=
    (uniqCl _ hQnot1).trans (uniqCl _ (by simpa using hIcl)).symm
   obtain ⟨x,_,hx⟩:=ClassGroup.mk0_eq_mk0_inv_iff.mp hsame
   obtain ⟨z,rfl⟩:=j.surjective x
   have hz:z≠0:=fun h0=>by
    have h1:(Q0*I).absNorm=2*m:=by rw [map_mul,nQ,hIm]
    change Q0*I=Ideal.span {j z} at hx
    rw [hx,h0,map_zero,Ideal.span_singleton_zero,Ideal.absNorm_bot] at h1
    omega
   obtain ⟨p,⟨u,hu⟩,_⟩:=d2 ht2 hot z hz
   have hspan:Ideal.span {j (d46 t p.1 p.2.1 p.2.2)}=Q0*I:=by
    have hunit:IsUnit (j (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)) :=
     j.toRingHom.isUnit_map u.isUnit
    change Q0*I=Ideal.span {j z} at hx
    rw [← hu,map_mul,mul_comm,Ideal.span_singleton_mul_right_unit hunit,← hx]
   have hleQ:j (d46 t p.1 p.2.1 p.2.2)∈Q0:=by
    have:Ideal.span {j (d46 t p.1 p.2.1 p.2.2)} ≤ Q0:=by rw [hspan];exact Ideal.mul_le_left
    exact this (Ideal.mem_span_singleton_self _)
   have hpar:(p.1+p.2.1+1+p.2.2.val)%2=0:=(hmemQ p).mpr hleQ
   have hnorm:(coneNorm t p.1 p.2.1 p.2.2).natAbs=2*m:=by rw [d25,normZ,← d41 j,← Ideal.absNorm_span_singleton,hspan,map_mul,nQ,hIm]
   refine ⟨⟨p,hpar,hnorm⟩,Subtype.ext ?_⟩
   dsimp only [fwd]
   have hmulEq:Q0*(hfwd_ex ⟨p,hpar,hnorm⟩).choose=Q0*I:=by rw [← (hfwd_ex ⟨p,hpar,hnorm⟩).choose_spec.1,hspan]
   exact mul_left_cancel₀ (by rwa [Ideal.zero_eq_bot]) hmulEq
 rw [hbij1,hbij2]
def shintaniTerm (t M a b:ℕ) (k:Fin (2*t)):ℝ :=
 let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ)
 let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ)
 (x₁-1/2)*(x₂-1/2) +
  ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6))
private lemma d23 {η x₁ x₂:ℝ} (hη:1 < η)
  (hx₁:0 < x₁) (hx₁':x₁ ≤ 1) (hx₂:0 ≤ x₂) {s:ℂ} (hs:1 < s.re) :
  Summable (fun p:ℕ × ℕ =>
   ‖(((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η) *
    (((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η⁻¹):ℝ):ℂ)^(-s)‖):=by
 have hηpos:0 < η:=by linarith
 have hηinv:0 < η⁻¹:=inv_pos.mpr hηpos
 have hs1:Summable (fun m:ℕ=>((m:ℝ)+x₁)^(-s.re)):=by
  have h:=(HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨hx₁.le,hx₁'⟩ hs).summable.norm
  refine h.congr fun m=>?_
  have hm0:0 < (m:ℝ)+x₁:=by positivity
  rw [norm_div,norm_one,one_div]
  have hcast:((m:ℂ)+(x₁:ℂ))=(((m:ℝ)+x₁:ℝ):ℂ):=by push_cast;rfl
  rw [hcast,norm_cpow_eq_rpow_re_of_pos hm0,← rpow_neg hm0.le]
 have hs0:Summable (fun m:ℕ=>(((m:ℝ)+x₁)^(-s.re))^2):=by
  have h2s:1 < (2*s).re:=by simp;linarith
  have h:=(HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨hx₁.le,hx₁'⟩ h2s).summable.norm
  refine h.congr fun m=>?_
  have hm0:0 < (m:ℝ)+x₁:=by positivity
  rw [norm_div,norm_one,one_div]
  have hcast:((m:ℂ)+(x₁:ℂ))=(((m:ℝ)+x₁:ℝ):ℂ):=by push_cast;rfl
  rw [hcast,norm_cpow_eq_rpow_re_of_pos hm0,← rpow_neg hm0.le,← rpow_natCast,
    ← rpow_mul hm0.le]
  congr 1;simp;ring
 have hs2:Summable (fun n:ℕ=>(((n:ℝ)+1)*η⁻¹)^(-s.re)):=by
  have h:=(HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a:=1) ⟨zero_le_one,le_rfl⟩ hs).summable.norm
  have h':Summable (fun n:ℕ=>((n:ℝ)+1)^(-s.re)):=h.congr fun n=>by
   have hn0:0 < (n:ℝ)+1:=by positivity
   rw [norm_div,norm_one,one_div]
   have hcast:((n:ℂ)+((1:ℝ):ℂ))=(((n:ℝ)+1:ℝ):ℂ):=by push_cast;rfl
   rw [hcast,norm_cpow_eq_rpow_re_of_pos hn0,← rpow_neg hn0.le]
  exact (h'.mul_right ((η⁻¹)^(-s.re))).congr fun n=>by rw [Real.mul_rpow (by positivity) (by positivity)]
 have hdom1:Summable (fun p:ℕ × ℕ=>(((p.1:ℝ)+x₁)^(-s.re))*(((p.2:ℝ)+1)*η⁻¹)^(-s.re)) :=
  Summable.mul_of_nonneg hs1 hs2 (fun _=>rpow_nonneg (by positivity) _) (fun _=>rpow_nonneg (by positivity) _)
 let f:ℕ × ℕ->ℝ:=fun p =>
  ‖(((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η) *
   (((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η⁻¹):ℝ):ℂ)^(-s)‖
 have hf_le0:∀ m:ℕ,f (m,0) ≤ (((m:ℝ)+x₁)^(-s.re))^2:=by
  intro m
  have hm0:0 < (m:ℝ)+x₁:=by positivity
  have hA:0 < (m:ℝ)+x₁+((0:ℕ)+x₂)*η:=by positivity
  have hB:0 < (m:ℝ)+x₁+((0:ℕ)+x₂)*η⁻¹:=by positivity
  have hprod:0 < ((m:ℝ)+x₁+((0:ℕ)+x₂)*η)*((m:ℝ)+x₁+((0:ℕ)+x₂)*η⁻¹):=mul_pos hA hB
  simp only [f]
  rw [norm_cpow_eq_rpow_re_of_pos hprod,neg_re,rpow_neg hprod.le,
    rpow_neg hm0.le,inv_pow,inv_le_inv₀ (rpow_pos_of_pos hprod _) (pow_pos (rpow_pos_of_pos hm0 _) 2)]
  rw [← rpow_natCast,← rpow_mul hm0.le,mul_comm s.re,rpow_mul hm0.le,rpow_natCast]
  refine rpow_le_rpow (by positivity) ?_ (by linarith)
  have h1:(m:ℝ)+x₁ ≤ (m:ℝ)+x₁+((0:ℕ)+x₂)*η:=by
   have:0 ≤ ((0:ℕ)+x₂)*η:=by positivity
   linarith
  have h2:(m:ℝ)+x₁ ≤ (m:ℝ)+x₁+((0:ℕ)+x₂)*η⁻¹:=by
   have:0 ≤ ((0:ℕ)+x₂)*η⁻¹:=by positivity
   linarith
  rw [sq];exact mul_le_mul h1 h2 hm0.le hA.le
 have hf_le1:∀ p:ℕ × ℕ,f (p.1,p.2+1) ≤ (((p.1:ℝ)+x₁)^(-s.re))*(((p.2:ℝ)+1)*η⁻¹)^(-s.re):=by
  rintro ⟨m,n⟩
  have hm0:0 < (m:ℝ)+x₁:=by positivity
  have hA:0 < (m:ℝ)+x₁+((n+1:ℕ)+x₂)*η:=by positivity
  have hB:0 < (m:ℝ)+x₁+((n+1:ℕ)+x₂)*η⁻¹:=by positivity
  have hprod:0 < ((m:ℝ)+x₁+((n+1:ℕ)+x₂)*η)*((m:ℝ)+x₁+((n+1:ℕ)+x₂)*η⁻¹):=mul_pos hA hB
  simp only [f]
  rw [norm_cpow_eq_rpow_re_of_pos hprod,neg_re,rpow_neg hprod.le,
    rpow_neg hm0.le,rpow_neg (by positivity),← mul_inv,
    inv_le_inv₀ (rpow_pos_of_pos hprod _)
     (mul_pos (rpow_pos_of_pos hm0 _) (rpow_pos_of_pos (by positivity) _)),
    ← Real.mul_rpow hm0.le (by positivity)]
  refine rpow_le_rpow (by positivity) ?_ (by linarith)
  have h1:(m:ℝ)+x₁ ≤ (m:ℝ)+x₁+((n+1:ℕ)+x₂)*η:=by
   have:0 ≤ (((n+1:ℕ):ℝ)+x₂)*η:=by positivity
   linarith
  have h2:((n:ℝ)+1)*η⁻¹ ≤ (m:ℝ)+x₁+((n+1:ℕ)+x₂)*η⁻¹:=by
   push_cast;nlinarith
  exact mul_le_mul h1 h2 (by positivity) hA.le
 have hf0:Summable (fun m:ℕ=>f (m,0)) :=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hf_le0 hs0
 have hf1:Summable (fun p:ℕ × ℕ=>f (p.1,p.2+1)) :=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hf_le1 hdom1
 let f0:ℕ × ℕ->ℝ:=fun p=>if p.2=0 then f p else 0
 let f1:ℕ × ℕ->ℝ:=fun p=>if p.2=0 then 0 else f p
 have hsf0:Summable f0:=by
  refine ⟨∑' m:ℕ,f (m,0),(Function.Injective.hasSum_iff (g:=fun m:ℕ=>(m,0)) (f:=f0)
   (fun a b h=>(Prod.mk.inj h).1) ?_).mp ?_⟩
  ·
   rintro ⟨m,_ | n⟩ hne
   · exact (hne ⟨m,rfl⟩).elim
   · simp [f0]
  · simpa [Function.comp_def,f0] using hf0.hasSum
 have hsf1:Summable f1:=by
  refine ⟨∑' p:ℕ × ℕ,f (p.1,p.2+1),(Function.Injective.hasSum_iff (g:=fun p:ℕ × ℕ=>(p.1,p.2+1)) (f:=f1)
   (fun a b h=>Prod.ext (Prod.mk.inj h).1 (Nat.succ.inj (Prod.mk.inj h).2)) ?_).mp ?_⟩
  ·
   rintro ⟨m,_ | n⟩ hne
   · simp [f1]
   · exact (hne ⟨(m,n),rfl⟩).elim
  · simpa [Function.comp_def,f1] using hf1.hasSum
 exact (hsf0.add hsf1).congr fun p=>by simp only [f0,f1];split_ifs <;> simp only [add_zero,zero_add] <;> rfl
private def d34 (t M:ℕ) (hM:0 < M) :
  ((Fin (2*t) × Fin M × Fin M) × (ℕ × ℕ)) ≃ (ℕ × ℕ × Fin (2*t)) where
 toFun:=fun ⟨⟨k,a,b⟩,⟨u,v⟩⟩=>(M*u+a.val,M*v+b.val,k)
 invFun:=fun ⟨m,n,k⟩=>((k,⟨m%M,mod_lt m hM⟩,⟨n%M,mod_lt n hM⟩),(m/M,n/M))
 left_inv:=fun ⟨⟨k,a,b⟩,⟨u,v⟩⟩=>by
  ext
  · rfl
  · simp [mod_eq_of_lt a.isLt]
  · simp [mod_eq_of_lt b.isLt]
  · simp [Nat.mul_add_div hM,Nat.div_eq_of_lt a.isLt]
  · simp [Nat.mul_add_div hM,Nat.div_eq_of_lt b.isLt]
 right_inv:=fun ⟨m,n,k⟩=>by
  ext
  · exact div_add_mod m M
  · exact div_add_mod n M
  · rfl
private lemma d20 {t:ℕ} (ht:1 ≤ t) {M:ℕ} (hM:0 < M) (a b:ℕ) (k:Fin (2*t)) (u v:ℕ) :
  ((coneNorm t (M*u+a) (M*v+b) k).natAbs:ℝ) =
   ((M^2:ℕ):ℝ) *
    ((((u:ℝ)+((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ)) +
     ((v:ℝ)+((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ))*d49 t) *
    (((u:ℝ)+((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ)) +
     ((v:ℝ)+((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ))*(d49 t)⁻¹)):=by
 have hpos:=d37 ht (M*u+a) (M*v+b) k
 have h1:((coneNorm t (M*u+a) (M*v+b) k).natAbs:ℤ)=coneNorm t (M*u+a) (M*v+b) k :=
  Int.natAbs_of_nonneg hpos.le
 have hcast:((coneNorm t (M*u+a) (M*v+b) k).natAbs:ℝ) =
   (coneNorm t (M*u+a) (M*v+b) k:ℝ):=by
  rw [← Int.cast_natCast (R:=ℝ),h1]
 rw [hcast,d25,← emb₁_mul_emb₂,emb₁_coneElem (by omega),emb₂_coneElem (by omega)]
 have hMne:(M:ℝ)≠0:=cast_ne_zero.mpr hM.ne'
 push_cast;field_simp [hMne];ring
private lemma tsum_cone_g₁ {t q:ℕ} [NeZero q] (ht2:2 ≤ t) (hqpos:0 < q)
  (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1 < s.re) :
  let g₁:ℕ × ℕ × Fin (2*t)->ℂ:=fun p =>
   χ ((coneNorm t p.1 p.2.1 p.2.2).natAbs:ZMod q)*((coneNorm t p.1 p.2.1 p.2.2).natAbs:ℂ)^(-s)
  Summable g₁ ∧
  ∑' p,g₁ p =
   ∑ k:Fin (2*t),∑ a:Fin q,∑ b:Fin q,
    χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((q^2:ℕ):ℝ):ℂ)^(-s) *
     ∑' p:ℕ × ℕ,
      ((((((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)) +
       ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ))*d49 t) *
       (((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)) +
       ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ))*(d49 t)⁻¹)):ℝ):ℂ)^(-s):=by
 intro g₁
 have heta:1 < d49 t:=d32 (by omega)
 have hg₁_term:∀ (k:Fin (2*t)) (a b:Fin q) (p:ℕ × ℕ),
   g₁ (d34 t q hqpos ((k,a,b),p)) =
    χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((q^2:ℕ):ℝ):ℂ)^(-s) *
    ((((((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)) +
     ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ))*d49 t) *
     (((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)) +
     ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ))*(d49 t)⁻¹)):ℝ):ℂ)^(-s):=by
  intro k a b ⟨u,v⟩
  dsimp only [g₁,d34,Equiv.coe_fn_mk]
  have hpos:=d37 (by omega:1 ≤ t) (q*u+a.val) (q*v+b.val) k
  have hnat:((coneNorm t (q*u+a.val) (q*v+b.val) k).natAbs:ZMod q) =
    ((coneNorm t a.val b.val k:ℤ):ZMod q):=by
   rw [← Int.cast_natCast,Int.natAbs_of_nonneg hpos.le,d31]
  rw [hnat,← ofReal_natCast,d20 (by omega) hqpos a.val b.val k u v,ofReal_mul]
  have hklt:(k.val:ℝ)/(2*(t:ℝ)) < 1:=(div_lt_one (by positivity)).mpr (by exact_mod_cast k.isLt)
  have h1:0 < (u:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ):=by
   have:0 < ((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ) :=
    div_pos (by linarith [cast_nonneg (α:=ℝ) a.val]) (cast_pos.mpr hqpos)
   linarith [cast_nonneg (α:=ℝ) u]
  have h2:0 ≤ (v:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ):=by positivity
  have h3:0 < d49 t:=by linarith
  have h4:0 < (d49 t)⁻¹:=inv_pos.mpr h3
  rw [Complex.mul_cpow_ofReal_nonneg (by positivity) (mul_nonneg (by positivity) (by positivity)),mul_assoc]
 have hg₁_summ_fiber:∀ r:Fin (2*t) × Fin q × Fin q,
   Summable (fun p:ℕ × ℕ=>g₁ (d34 t q hqpos (r,p))):=by
  rintro ⟨k,a,b⟩
  simp_rw [hg₁_term k a b]
  have hMpos:(0:ℝ) < (q:ℝ):=cast_pos.mpr hqpos
  have hklt:(k.val:ℝ)/(2*(t:ℝ)) < 1:=(div_lt_one (by positivity)).mpr (by exact_mod_cast k.isLt)
  have hknn:0 ≤ (k.val:ℝ)/(2*(t:ℝ)):=by positivity
  have hx₁:0 < ((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ) :=
   div_pos (by linarith [cast_nonneg (α:=ℝ) a.val]) hMpos
  have hx₁':((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ) ≤ 1:=by
   rw [div_le_one hMpos];have ha1:(a.val:ℝ)+1 ≤ (q:ℝ):=by exact_mod_cast a.isLt
   linarith
  have hx₂:0 ≤ ((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ):=div_nonneg (by positivity) hMpos.le
  exact (Summable.of_norm (d23 heta hx₁ hx₁' hx₂ hs)).mul_left _
 have hg₁_summ:Summable g₁:=by
  rw [← (d34 t q hqpos).summable_iff]
  exact ((summable_prod_of_nonneg (f:=fun x=>‖g₁ (d34 t q hqpos x)‖) (fun _=>norm_nonneg _)).mpr
   ⟨fun r=>(hg₁_summ_fiber r).norm,summable_of_hasFiniteSupport (Set.toFinite _)⟩).of_norm
 refine ⟨hg₁_summ,?_⟩
 rw [← (d34 t q hqpos).tsum_eq g₁]
 have hsw:Summable (fun x:(Fin (2*t) × Fin q × Fin q) × (ℕ × ℕ)=>g₁ (d34 t q hqpos x)) :=
  (d34 t q hqpos).summable_iff.mpr hg₁_summ
 rw [hsw.tsum_prod' hg₁_summ_fiber,tsum_fintype,Fintype.sum_prod_type]
 simp_rw [Fintype.sum_prod_type]
 refine sum_congr rfl fun k _=>sum_congr rfl fun a _=>sum_congr rfl fun b _=>?_
 simp_rw [hg₁_term k a b,tsum_mul_left]
private def d50 (t q:ℕ) (χ:DirichletCharacter ℂ q) (s:ℂ) (p:ℕ × ℕ × Fin (2*t)):ℂ :=
 if (p.1+p.2.1+1+p.2.2.val)%2=0 then
  χ ((coneNorm t p.1 p.2.1 p.2.2).natAbs:ZMod q)*(((coneNorm t p.1 p.2.1 p.2.2).natAbs/2:ℕ):ℂ)^(-s)
 else 0
private lemma hg₂_term_eq {t q:ℕ} [NeZero q] (ht2:2 ≤ t) (hqpos:0 < q) (h2qpos:0 < 2*q)
  (χ:DirichletCharacter ℂ q) (s:ℂ) (k:Fin (2*t)) (a b:Fin (2*q)) (p:ℕ × ℕ) :
  d50 t q χ s (d34 t (2*q) h2qpos ((k,a,b),p)) =
   if (a.val+b.val+1+k.val)%2=0 then
    χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((2*q^2:ℕ):ℝ):ℂ)^(-s) *
    ((((((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)) +
     ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ))*d49 t) *
     (((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)) +
     ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ))*(d49 t)⁻¹)):ℝ):ℂ)^(-s)
   else 0:=by
 rcases p with ⟨u,v⟩
 have heta:1 < d49 t:=d32 (by omega)
 dsimp only [d50,d34,Equiv.coe_fn_mk]
 have hpar_eq:((2*q*u+a.val+(2*q*v+b.val)+1+k.val)%2=0) ↔
   ((a.val+b.val+1+k.val)%2=0):=by
  have h1:2*q*u+a.val+(2*q*v+b.val)+1+k.val =
    (a.val+b.val+1+k.val)+2*(q*(u+v)):=by ring
  rw [h1,Nat.add_mul_mod_self_left]
 by_cases hpar:(a.val+b.val+1+k.val)%2=0
 ·
  rw [if_pos (hpar_eq.mpr hpar),if_pos hpar]
  have hpos:=d37 (by omega:1 ≤ t) (2*q*u+a.val) (2*q*v+b.val) k
  have heven:2 ∣ (coneNorm t (2*q*u+a.val) (2*q*v+b.val) k).natAbs:=by
   have hd:=(d26 (2*q*u+a.val) (2*q*v+b.val) k).mpr (hpar_eq.mpr hpar)
   rw [← Int.natAbs_of_nonneg hpos.le] at hd;exact_mod_cast hd
  have hnat:((coneNorm t (2*q*u+a.val) (2*q*v+b.val) k).natAbs:ZMod q) =
    ((coneNorm t a.val b.val k:ℤ):ZMod q):=by
   rw [← Int.cast_natCast,Int.natAbs_of_nonneg hpos.le]
   have h1:2*q*u+a.val=q*(2*u)+a.val:=by ring
   have h2:2*q*v+b.val=q*(2*v)+b.val:=by ring
   rw [h1,h2,d31]
  rw [hnat]
  have hdiv2:(((coneNorm t (2*q*u+a.val) (2*q*v+b.val) k).natAbs/2:ℕ):ℝ) =
    ((coneNorm t (2*q*u+a.val) (2*q*v+b.val) k).natAbs:ℝ)/2:=by
   obtain ⟨c,hc⟩:=heven;rw [hc,Nat.mul_div_cancel_left c two_pos];push_cast;ring
  rw [← ofReal_natCast,hdiv2,d20 (by omega) h2qpos a.val b.val k u v]
  have h2q2:(((2*q)^2:ℕ):ℝ)/2=((2*q^2:ℕ):ℝ):=by push_cast;ring
  rw [mul_div_right_comm,h2q2,ofReal_mul]
  have hklt:(k.val:ℝ)/(2*(t:ℝ)) < 1:=(div_lt_one (by positivity)).mpr (by exact_mod_cast k.isLt)
  have h1:0 < (u:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ):=by
   have:0 < ((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ) :=
    div_pos (by linarith [cast_nonneg (α:=ℝ) a.val]) (cast_pos.mpr h2qpos)
   linarith [cast_nonneg (α:=ℝ) u]
  have h2:0 ≤ (v:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ):=by positivity
  have h3:0 < d49 t:=by linarith
  have h4:0 < (d49 t)⁻¹:=inv_pos.mpr h3
  rw [Complex.mul_cpow_ofReal_nonneg (cast_nonneg _)
   (mul_nonneg (add_nonneg h1.le (mul_nonneg h2 h3.le)) (add_nonneg h1.le (mul_nonneg h2 h4.le))),mul_assoc]
 · rw [if_neg (hpar_eq.not.mpr hpar),if_neg hpar]
private lemma tsum_cone_g₂ {t q:ℕ} [NeZero q] (ht2:2 ≤ t) (hqpos:0 < q)
  (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1 < s.re) :
  Summable (d50 t q χ s) ∧
  ∑' p,d50 t q χ s p =
   ∑ k:Fin (2*t),∑ a:Fin (2*q),∑ b:Fin (2*q),
    if (a.val+b.val+1+k.val)%2=0 then
     χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((2*q^2:ℕ):ℝ):ℂ)^(-s) *
      ∑' p:ℕ × ℕ,
       ((((((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)) +
        ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ))*d49 t) *
        (((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)) +
        ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ))*(d49 t)⁻¹)):ℝ):ℂ)^(-s)
    else 0:=by
 have h2qpos:0 < 2*q:=by omega
 have heta:1 < d49 t:=d32 (by omega)
 have hg₂_summ_fiber:∀ r:Fin (2*t) × Fin (2*q) × Fin (2*q),
   Summable (fun p:ℕ × ℕ=>d50 t q χ s (d34 t (2*q) h2qpos (r,p))):=by
  rintro ⟨k,a,b⟩
  have hfun:(fun p:ℕ × ℕ=>d50 t q χ s (d34 t (2*q) h2qpos ((k,a,b),p)))=fun p =>
    if (a.val+b.val+1+k.val)%2=0 then
     χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((2*q^2:ℕ):ℝ):ℂ)^(-s) *
     ((((((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)) +
      ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ))*d49 t) *
      (((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)) +
      ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ))*(d49 t)⁻¹)):ℝ):ℂ)^(-s)
    else 0:=funext fun p=>hg₂_term_eq ht2 hqpos h2qpos χ s k a b p
  rw [hfun]
  by_cases hpar:(a.val+b.val+1+k.val)%2=0
  ·
   simp only [hpar,↓reduceIte]
   have hMpos:(0:ℝ) < ((2*q:ℕ):ℝ):=cast_pos.mpr h2qpos
   have hklt:(k.val:ℝ)/(2*(t:ℝ)) < 1:=(div_lt_one (by positivity)).mpr (by exact_mod_cast k.isLt)
   have hknn:0 ≤ (k.val:ℝ)/(2*(t:ℝ)):=by positivity
   have hx₁:0 < ((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ) :=
    div_pos (by linarith [cast_nonneg (α:=ℝ) a.val]) hMpos
   have hx₁':((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ) ≤ 1:=by
    rw [div_le_one hMpos];have ha1:(a.val:ℝ)+1 ≤ ((2*q:ℕ):ℝ):=by exact_mod_cast a.isLt
    linarith
   have hx₂:0 ≤ ((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ):=div_nonneg (by positivity) hMpos.le
   exact (Summable.of_norm (d23 heta hx₁ hx₁' hx₂ hs)).mul_left _
  · simp only [hpar,↓reduceIte];exact summable_zero
 have hg₂_summ:Summable (d50 t q χ s):=by
  rw [← (d34 t (2*q) h2qpos).summable_iff]
  exact ((summable_prod_of_nonneg (f:=fun x=>‖d50 t q χ s (d34 t (2*q) h2qpos x)‖) (fun _=>norm_nonneg _)).mpr
   ⟨fun r=>(hg₂_summ_fiber r).norm,summable_of_hasFiniteSupport (Set.toFinite _)⟩).of_norm
 refine ⟨hg₂_summ,?_⟩
 rw [← (d34 t (2*q) h2qpos).tsum_eq (d50 t q χ s)]
 have hsw:Summable (fun x:(Fin (2*t) × Fin (2*q) × Fin (2*q)) × (ℕ × ℕ)=>d50 t q χ s (d34 t (2*q) h2qpos x)) :=
  ((d34 t (2*q) h2qpos).summable_iff (f:=d50 t q χ s)).mpr hg₂_summ
 rw [hsw.tsum_prod' hg₂_summ_fiber,tsum_fintype,Fintype.sum_prod_type]
 simp_rw [Fintype.sum_prod_type]
 refine sum_congr rfl fun k _=>sum_congr rfl fun a _=>sum_congr rfl fun b _=>?_
 rw [tsum_congr (fun p=>hg₂_term_eq ht2 hqpos h2qpos χ s k a b p)]
 by_cases hpar:(a.val+b.val+1+k.val)%2=0
 · simp only [hpar,↓reduceIte,tsum_mul_left]
 · simp only [hpar,↓reduceIte,tsum_zero]
private lemma d4 {K:Type} [Field K] [NumberField K] {n t q:ℕ}
  [Fact n.Prime] [NeZero q]
  (ht2:2 ≤ t) (hot:Odd t) (hshape:2*n=t^2+1) (hn4:n%4=1)
  (j:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0 ≃ₐ[ℤ] 𝓞 K)
  (hcl:NumberField.classNumber K=2) (hqpos:0 < q)
  (χ:DirichletCharacter ℂ q)
  (χ':DirichletCharacter ℂ (q*(8*n))) (hχ'_apply:∀ m:ℕ,χ' m=χ m*chiK n m)
  {s:ℂ} (hs:1 < s.re) :
  χ 2*(DirichletCharacter.LFunction χ s*DirichletCharacter.LFunction χ' s) =
   χ 2*(∑ k:Fin (2*t),∑ a:Fin q,∑ b:Fin q,
    χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((q^2:ℕ):ℝ):ℂ)^(-s) *
     ∑' p:ℕ × ℕ,
      ((((((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)) +
       ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ))*d49 t) *
       (((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)) +
       ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ))*(d49 t)⁻¹)):ℝ):ℂ)^(-s)) +
   (∑ k:Fin (2*t),∑ a:Fin (2*q),∑ b:Fin (2*q),
    if (a.val+b.val+1+k.val)%2=0 then
     χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((2*q^2:ℕ):ℝ):ℂ)^(-s) *
      ∑' p:ℕ × ℕ,
       ((((((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)) +
        ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ))*d49 t) *
        (((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)) +
        ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ))*(d49 t)⁻¹)):ℝ):ℂ)^(-s)
    else 0):=by
 have hn_prime:n.Prime:=Fact.out
 haveI:NeZero (q*(8*n)):=⟨mul_ne_zero hqpos.ne' (mul_ne_zero (by decide) hn_prime.ne_zero)⟩
 have hd2n:((t:ℤ)^2+1)=2*(n:ℤ):=by exact_mod_cast hshape.symm
 have hconv:DirichletCharacter.LFunction χ s*DirichletCharacter.LFunction χ' s =
   LSeries (fun m:ℕ=>χ m*(Nat.card {I:Ideal (𝓞 K) // I.absNorm=m} : ℂ)) s:=by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,DirichletCharacter.LFunction_eq_LSeries χ' hs,
    ← LSeries_convolution' (ZMod.LSeriesSummable_of_one_lt_re χ hs) (ZMod.LSeriesSummable_of_one_lt_re χ' hs)]
  refine LSeries_congr (s:=s) fun {m} hm=>?_
  rw [LSeries.convolution_def]
  change ∑ x∈m.divisorsAntidiagonal,χ x.1*χ' x.2=χ m*(Nat.card {I:Ideal (𝓞 K) // I.absNorm=m} : ℂ)
  rw [Nat.sum_divisorsAntidiagonal' (f:=fun a b=>χ a*χ' b)]
  have hterm:∀ d∈m.divisors,χ (m/d)*χ' d=χ m*chiK n d:=fun d hd=>by rw [hχ'_apply,← mul_assoc,← map_mul,← cast_mul,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  rw [sum_congr rfl hterm,← mul_sum]
  congr 1
  have hcast:((Nat.card {I:Ideal (𝓞 K) // I.absNorm=m} : ℤ):ℂ) =
    (∑ e∈m.divisors,chiK_int n e:ℤ) :=
   congrArg (Int.cast:ℤ->ℂ) (d29 hn4 hd2n j m (Nat.pos_of_ne_zero hm))
  simpa [chiK] using hcast.symm
 let g₁:ℕ × ℕ × Fin (2*t)->ℂ:=fun p =>
  χ ((coneNorm t p.1 p.2.1 p.2.2).natAbs:ZMod q)*((coneNorm t p.1 p.2.1 p.2.2).natAbs:ℂ)^(-s)
 let g₂:ℕ × ℕ × Fin (2*t)->ℂ:=d50 t q χ s
 obtain ⟨hg₁_summ,hsum1⟩:=tsum_cone_g₁ ht2 hqpos χ hs
 obtain ⟨hg₂_summ,hsum2⟩:=tsum_cone_g₂ ht2 hqpos χ hs
 have hfib1:HasSum (fun m:ℕ =>
   LSeries.term (fun m=>χ m*(Nat.card {p:ℕ × ℕ × Fin (2*t) // (coneNorm t p.1 p.2.1 p.2.2).natAbs=m} : ℂ)) s m)
   (∑' p,g₁ p):=by
  have hf:=hg₁_summ.hasSum.tsum_fiberwise (fun p:ℕ × ℕ × Fin (2*t)=>(coneNorm t p.1 p.2.1 p.2.2).natAbs)
  refine hf.congr_fun fun m=>?_
  by_cases hm0:m=0
  ·
   subst hm0;simp only [LSeries.term_zero]
   haveI:IsEmpty ↑((fun p:ℕ × ℕ × Fin (2*t)=>(coneNorm t p.1 p.2.1 p.2.2).natAbs) ⁻¹' {0}) :=
    ⟨fun p=>(d37 (by omega:1 ≤ t) p.val.1 p.val.2.1 p.val.2.2).ne'
     (Int.natAbs_eq_zero.mp (Set.mem_singleton_iff.mp p.prop))⟩
   exact (tsum_empty).symm
  ·
   simp only [LSeries.term_of_ne_zero hm0]
   have hfinI:Finite {I:Ideal (𝓞 K) // I.absNorm=m} :=
    Set.finite_coe_iff.mpr (Ideal.finite_setOfPred_absNorm_eq m)
   have hfin:Finite ↑((fun p:ℕ × ℕ × Fin (2*t)=>(coneNorm t p.1 p.2.1 p.2.2).natAbs) ⁻¹' {m}) :=
    Finite.of_injective (fun p:↑((fun p:ℕ × ℕ × Fin (2*t)=>(coneNorm t p.1 p.2.1 p.2.2).natAbs) ⁻¹' {m}) =>
     (⟨Ideal.span {j (d46 t p.val.1 p.val.2.1 p.val.2.2)},by
      rw [Ideal.absNorm_span_singleton,d41,← normZ,← d25]
      exact Set.mem_singleton_iff.mp p.prop⟩ :
      {I:Ideal (𝓞 K) // I.absNorm=m}))
     (fun p₁ p₂ h=>Subtype.ext (d19 ht2 hot j (by simpa using congrArg Subtype.val h)))
   letI:Fintype ↑((fun p:ℕ × ℕ × Fin (2*t)=>(coneNorm t p.1 p.2.1 p.2.2).natAbs) ⁻¹' {m}) :=
    Fintype.ofFinite _
   rw [tsum_fintype]
   have hconst:∀ p:↑((fun p:ℕ × ℕ × Fin (2*t)=>(coneNorm t p.1 p.2.1 p.2.2).natAbs) ⁻¹' {m}),
     g₁ p.val=χ m*(m:ℂ)^(-s):=fun p=>by
    have hp:(coneNorm t p.val.1 p.val.2.1 p.val.2.2).natAbs=m:=Set.mem_singleton_iff.mp p.prop
    simp only [g₁,hp]
   have hcardEq:Nat.card ↑((fun p:ℕ × ℕ × Fin (2*t)=>(coneNorm t p.1 p.2.1 p.2.2).natAbs) ⁻¹' {m}) =
     Nat.card {p:ℕ × ℕ × Fin (2*t) // (coneNorm t p.1 p.2.1 p.2.2).natAbs=m}:=rfl
   rw [sum_congr rfl (fun p _=>hconst p),sum_const,Finset.card_univ,nsmul_eq_mul,
     ← Nat.card_eq_fintype_card,cpow_neg,← div_eq_mul_inv]
   rw [hcardEq]
   ring
 have hfib2:HasSum (fun m:ℕ =>
   χ 2*LSeries.term (fun m=>χ m *
    (Nat.card {p:ℕ × ℕ × Fin (2*t) //
     (p.1+p.2.1+1+p.2.2.val)%2=0 ∧ (coneNorm t p.1 p.2.1 p.2.2).natAbs=2*m} : ℂ)) s m)
   (∑' p,g₂ p):=by
  have hf:=hg₂_summ.hasSum.tsum_fiberwise (fun p:ℕ × ℕ × Fin (2*t)=>(coneNorm t p.1 p.2.1 p.2.2).natAbs/2)
  refine hf.congr_fun fun m=>?_
  by_cases hm0:m=0
  ·
   subst hm0;simp only [LSeries.term_zero,mul_zero]
   have hzero:∀ p:↑((fun p:ℕ × ℕ × Fin (2*t)=>(coneNorm t p.1 p.2.1 p.2.2).natAbs/2) ⁻¹' {0}),
     g₂ p.val=0:=fun p=>by
    by_cases hpar:(p.val.1+p.val.2.1+1+p.val.2.2.val)%2=0
    ·
     exfalso
     have hpos:=d37 (by omega:1 ≤ t) p.val.1 p.val.2.1 p.val.2.2
     have hev:2 ∣ (coneNorm t p.val.1 p.val.2.1 p.val.2.2).natAbs:=by
      have:=(d26 p.val.1 p.val.2.1 p.val.2.2).mpr hpar
      rw [← Int.natAbs_of_nonneg hpos.le] at this;exact_mod_cast this
     have hge2:2 ≤ (coneNorm t p.val.1 p.val.2.1 p.val.2.2).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hpos.ne') hev
     have hp0:(coneNorm t p.val.1 p.val.2.1 p.val.2.2).natAbs/2=0:=Set.mem_singleton_iff.mp p.prop
     omega
    · simp [g₂,d50,hpar]
   rw [tsum_congr hzero,tsum_zero]
  ·
   simp only [LSeries.term_of_ne_zero hm0]
   have hfinI:Finite {I:Ideal (𝓞 K) // I.absNorm=2*m} :=
    Set.finite_coe_iff.mpr (Ideal.finite_setOfPred_absNorm_eq (2*m))
   let S:={p:ℕ × ℕ × Fin (2*t) //
    (p.1+p.2.1+1+p.2.2.val)%2=0 ∧ (coneNorm t p.1 p.2.1 p.2.2).natAbs=2*m}
   have hfin:Finite S:=Finite.of_injective
    (fun p:S=>(⟨Ideal.span {j (d46 t p.val.1 p.val.2.1 p.val.2.2)},by
     rw [Ideal.absNorm_span_singleton,d41,← normZ,← d25];exact p.prop.2⟩ :
     {I:Ideal (𝓞 K) // I.absNorm=2*m}))
    (fun p₁ p₂ h=>Subtype.ext (d19 ht2 hot j (by simpa using congrArg Subtype.val h)))
   let T:=↑((fun p:ℕ × ℕ × Fin (2*t)=>(coneNorm t p.1 p.2.1 p.2.2).natAbs/2) ⁻¹' {m})
   let emb:S->T:=fun p=>⟨p.val,Set.mem_singleton_iff.mpr (by dsimp only;rw [p.prop.2];omega)⟩
   have hemb_inj:Function.Injective emb:=fun a b h=>Subtype.ext (by simpa [emb] using congrArg Subtype.val h)
   have htsum_emb:(∑' p:T,g₂ p.val)=∑' p:S,g₂ (emb p).val:=by
    symm
    exact Function.Injective.tsum_eq (f:=fun x:T=>g₂ x.val) hemb_inj fun x hx=>by
     by_cases hpar:(x.val.1+x.val.2.1+1+x.val.2.2.val)%2=0
     ·
      have hpos:=d37 (by omega:1 ≤ t) x.val.1 x.val.2.1 x.val.2.2
      have hev:2 ∣ (coneNorm t x.val.1 x.val.2.1 x.val.2.2).natAbs:=by
       have:=(d26 x.val.1 x.val.2.1 x.val.2.2).mpr hpar
       rw [← Int.natAbs_of_nonneg hpos.le] at this;exact_mod_cast this
      have h2m:(coneNorm t x.val.1 x.val.2.1 x.val.2.2).natAbs=2*m:=by
       obtain ⟨c,hc⟩:=hev
       have hx':(coneNorm t x.val.1 x.val.2.1 x.val.2.2).natAbs/2=m:=Set.mem_singleton_iff.mp x.prop
       rw [hc] at hx';omega
      exact ⟨⟨x.val,hpar,h2m⟩,Subtype.ext rfl⟩
     · exact (hx (by simp [g₂,d50,hpar])).elim
   rw [show (∑' b:T,g₂ b.val)=∑' p:S,g₂ (emb p).val from htsum_emb]
   letI:Fintype S:=Fintype.ofFinite S
   rw [tsum_fintype]
   have hconst:∀ p:S,g₂ (emb p).val=χ 2*(χ m*(m:ℂ)^(-s)):=fun p=>by
    simp only [g₂,d50,emb,p.prop.1,↓reduceIte,p.prop.2,Nat.mul_div_cancel_left m two_pos,
     cast_mul,cast_ofNat,map_mul,mul_assoc]
   simp_rw [hconst,sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
     cpow_neg,← div_eq_mul_inv]
   ring
 have hL_eq:χ 2*(DirichletCharacter.LFunction χ s*DirichletCharacter.LFunction χ' s) =
   χ 2*(∑' p,g₁ p)+∑' p,g₂ p:=by
  rw [hconv]
  have hadd:=((hfib1.mul_left (χ 2)).add hfib2).tsum_eq
  rw [← hadd,LSeries,← tsum_mul_left]
  refine tsum_congr fun m=>?_
  by_cases hm0:m=0
  · simp [hm0]
  ·
   simp only [LSeries.term_of_ne_zero hm0,d13 ht2 hot hshape j hcl m (Nat.pos_of_ne_zero hm0),
    cast_add]
   ring
 rw [hL_eq,hsum1,hsum2]
theorem shintani_L_zero_identity {K:Type} [Field K] [NumberField K] {n t q:ℕ}
  [Fact n.Prime] [NeZero q]
  (ht2:2 ≤ t) (hot:Odd t) (hshape:2*n=t^2+1)
  (j:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0 ≃ₐ[ℤ] 𝓞 K)
  (hcl:NumberField.classNumber K=2)
  (hq2:2 ≤ q) (hqodd:Odd q) (hqcop:Nat.Coprime q (2*n))
  (χ:DirichletCharacter ℂ q) (hχodd:χ (-1)=-1)
  (h_shintani:∀ (η x₁ x₂:ℝ),1 < η->0 < x₁->x₁ ≤ 1->0 ≤ x₂->x₂ ≤ 1 →
   ∃ F:ℂ->ℂ,
    DifferentiableOn ℂ F ({s:ℂ | -1/4 < s.re} \ {1/2,1}) ∧
    (∀ s:ℂ,1 < s.re->F s=(Complex.Gamma (s+1))^2 *
     ∑' p:ℕ × ℕ,(((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η) *
      (((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η⁻¹)):ℂ)^(-s)) ∧
    F 0=(((x₁-1/2)*(x₂-1/2)+(η+η⁻¹)/4*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))
  (h_id0:∀ {f g:ℂ->ℂ},
   DifferentiableOn ℂ f ({s:ℂ | -1/4 < s.re} \ {1/2,1}) →
   DifferentiableOn ℂ g ({s:ℂ | -1/4 < s.re} \ {1/2,1}) →
   (∀ s:ℂ,1 < s.re->f s=g s)->f 0=g 0)
  (h_L0:∀ {N:ℕ} [NeZero N] (ψ:DirichletCharacter ℂ N),ψ≠1 →
   DirichletCharacter.LFunction ψ 0=-(1/(N:ℂ))*∑ a∈Finset.range N,(a:ℂ)*ψ a) :
  χ 2*((-(1/(q:ℂ))*∑ a∈Finset.range q,(a:ℂ)*χ a) *
  (-(1/((q*(8*n):ℕ):ℂ)) *
    ∑ b∈Finset.range (q*(8*n)),(b:ℂ)*(χ b*chiK n b))) =
  χ 2*(∑ k:Fin (2*t),∑ a∈Finset.range q,∑ b∈Finset.range q,
   χ ((coneNorm t a b k:ℤ):ZMod q)*(shintaniTerm t q a b k:ℂ)) +
  (∑ k:Fin (2*t),∑ a∈Finset.range (2*q),∑ b∈Finset.range (2*q),
   if (a+b+1+k.val)%2=0 then
    χ ((coneNorm t a b k:ℤ):ZMod q)*(shintaniTerm t (2*q) a b k:ℂ)
   else 0):=by
 have hn_prime:n.Prime:=Fact.out
 have hn4:n%4=1:=by
  obtain ⟨u,hu⟩:=hot
  have he:n=2*(u*(u+1))+1:=by rw [hu] at hshape;nlinarith
  rcases Nat.even_or_odd u with ⟨r,rfl⟩ | ⟨r,rfl⟩
  ·
   have:n=4*(r*(2*r+1))+1:=by linarith
   omega
  ·
   have:n=4*((2*r+1)*(r+1))+1:=by linarith
   omega
 have hqpos:0 < q:=by omega
 have h2qpos:0 < 2*q:=by omega
 haveI:NeZero (q*(8*n)):=⟨mul_ne_zero (by omega) (mul_ne_zero (by decide) hn_prime.ne_zero)⟩
 let χ':DirichletCharacter ℂ (q*(8*n)) :=
  DirichletCharacter.changeLevel (dvd_mul_right q (8*n)) χ *
  DirichletCharacter.changeLevel (dvd_mul_left (8*n) q) (chiK n)
 have hχ'_apply:∀ m:ℕ,χ' m=χ m*chiK n m:=by
  intro m
  simp only [χ',MulChar.mul_apply]
  by_cases hmq:Nat.Coprime m q
  ·
   by_cases hm8n:Nat.Coprime m (8*n)
   ·
    have hcop:IsCoprime (m:ℤ) (q*(8*n):ℕ):=by exact_mod_cast (hmq.mul_right hm8n).isCoprime
    have h1:=DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (dvd_mul_right q (8*n)) hcop
    have h2:=DirichletCharacter.changeLevel_eq_cast_of_dvd' (chiK n) (dvd_mul_left (8*n) q) hcop
    simp only [Int.cast_natCast] at h1 h2;rw [h1,h2]
   ·
    have hnc1:¬ IsCoprime (m:ℤ) (8*n:ℕ):=fun h=>hm8n (Nat.isCoprime_iff_coprime.mp h)
    have hnc2:¬ IsCoprime (m:ℤ) (q*(8*n):ℕ):=fun h=>hnc1 (by rw [cast_mul] at h;exact h.of_mul_right_right)
    have hz1:chiK n ((m:ℤ):ZMod (8*n))=0:=(DirichletCharacter.apply_eq_zero_iff (chiK n) m).mpr hnc1
    have hz2:(DirichletCharacter.changeLevel (dvd_mul_left (8*n) q) (chiK n)) ((m:ℤ):ZMod (q*(8*n)))=0 :=
     (DirichletCharacter.apply_eq_zero_iff _ m).mpr hnc2
    simp only [Int.cast_natCast] at hz1 hz2;rw [hz1,hz2,mul_zero,mul_zero]
  ·
   have hnc1:¬ IsCoprime (m:ℤ) (q:ℕ):=fun h=>hmq (Nat.isCoprime_iff_coprime.mp h)
   have hnc2:¬ IsCoprime (m:ℤ) (q*(8*n):ℕ):=fun h=>hnc1 (by rw [cast_mul] at h;exact h.of_mul_right_left)
   have hz1:χ ((m:ℤ):ZMod q)=0:=(DirichletCharacter.apply_eq_zero_iff χ m).mpr hnc1
   have hz2:(DirichletCharacter.changeLevel (dvd_mul_right q (8*n)) χ) ((m:ℤ):ZMod (q*(8*n)))=0 :=
    (DirichletCharacter.apply_eq_zero_iff _ m).mpr hnc2
   simp only [Int.cast_natCast] at hz1 hz2;rw [hz1,hz2,zero_mul,zero_mul]
 have hχ_ne1:χ≠1:=fun h1=>by
  have:=congrArg (fun ψ:DirichletCharacter ℂ q=>ψ (-1)) h1
  rw [hχodd,MulChar.one_apply isUnit_one.neg] at this;norm_num at this
 have hχ'_ne1:χ'≠1:=fun h1=>by
  have hcop1:IsCoprime (-1:ℤ) (q*(8*n):ℕ):=isCoprime_one_left.neg_left
  have hneg:χ' (-1)=-1:=by
   simp only [χ',MulChar.mul_apply]
   have h1':=DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (dvd_mul_right q (8*n)) hcop1
   have h2':=DirichletCharacter.changeLevel_eq_cast_of_dvd' (chiK n) (dvd_mul_left (8*n) q) hcop1
   simp only [Int.cast_neg,Int.cast_one] at h1' h2'
   rw [h1',h2',hχodd,show chiK n (-1:ZMod (8*n))=1 by simp [chiK,d28 hn4],mul_one]
  have:=congrArg (fun ψ:DirichletCharacter ℂ (q*(8*n))=>ψ (-1)) h1
  rw [hneg,MulChar.one_apply isUnit_one.neg] at this;norm_num at this
 have heta:1 < d49 t:=d32 (by omega)
 have hF_choice:∀ (M:ℕ) (hM:0 < M) (a b:ℕ) (ha:a < M) (hb:b < M) (k:Fin (2*t)),
   ∃ F:ℂ->ℂ,
    DifferentiableOn ℂ F ({s:ℂ | -1/4 < s.re} \ {1/2,1}) ∧
    (∀ s:ℂ,1 < s.re->F s=(Complex.Gamma (s+1))^2 *
     ∑' p:ℕ × ℕ,
      ((((((p.1:ℝ)+((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ)) +
       ((p.2:ℝ)+((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ))*d49 t) *
       (((p.1:ℝ)+((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ)) +
       ((p.2:ℝ)+((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ))*(d49 t)⁻¹)):ℝ):ℂ)^(-s)) ∧
    F 0=(shintaniTerm t M a b k:ℂ):=by
  intro M hM a b ha hb k
  have hMpos:(0:ℝ) < (M:ℝ):=cast_pos.mpr hM
  have hklt:(k.val:ℝ)/(2*(t:ℝ)) < 1:=(div_lt_one (by positivity)).mpr (by exact_mod_cast k.isLt)
  have hknn:0 ≤ (k.val:ℝ)/(2*(t:ℝ)):=by positivity
  have hx₁:0 < ((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ):=div_pos (by linarith [cast_nonneg (α:=ℝ) a]) hMpos
  have hx₁':((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ) ≤ 1:=by
   rw [div_le_one hMpos];have ha1:(a:ℝ)+1 ≤ (M:ℝ):=by exact_mod_cast Nat.succ_le_of_lt ha
   linarith
  have hx₂:0 ≤ ((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ):=div_nonneg (by positivity) hMpos.le
  have hx₂':((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ) ≤ 1:=by
   rw [div_le_one hMpos];have hb1:(b:ℝ)+1 ≤ (M:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hb
   linarith
  obtain ⟨F,hdiff,htsum,hzero⟩:=h_shintani (d49 t) _ _ heta hx₁ hx₁' hx₂ hx₂'
  refine ⟨F,hdiff,fun s hs=>?_,?_⟩
  · rw [htsum s hs];congr 1;refine tsum_congr fun p=>by push_cast;rfl
  · rw [hzero];simp only [shintaniTerm];congr 1;rw [d30 t];ring
 let F₁ (k:Fin (2*t)) (a b:Fin q):ℂ->ℂ:=(hF_choice q hqpos a.val b.val a.isLt b.isLt k).choose
 let F₂ (k:Fin (2*t)) (a b:Fin (2*q)):ℂ->ℂ:=(hF_choice (2*q) h2qpos a.val b.val a.isLt b.isLt k).choose
 have hF₁_spec:=fun (k:Fin (2*t)) (a b:Fin q)=>(hF_choice q hqpos a.val b.val a.isLt b.isLt k).choose_spec
 have hF₂_spec:=fun (k:Fin (2*t)) (a b:Fin (2*q))=>(hF_choice (2*q) h2qpos a.val b.val a.isLt b.isLt k).choose_spec
 let LHS (s:ℂ):ℂ:=χ 2*((Complex.Gamma (s+1))^2 *
  (DirichletCharacter.LFunction χ s*DirichletCharacter.LFunction χ' s))
 let RHS (s:ℂ):ℂ :=
  χ 2*(∑ k:Fin (2*t),∑ a:Fin q,∑ b:Fin q,
   χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((q^2:ℕ):ℝ):ℂ)^(-s)*F₁ k a b s) +
  (∑ k:Fin (2*t),∑ a:Fin (2*q),∑ b:Fin (2*q),
   if (a.val+b.val+1+k.val)%2=0 then
    χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((2*q^2:ℕ):ℝ):ℂ)^(-s)*F₂ k a b s
   else 0)
 have hLHS_diff:DifferentiableOn ℂ LHS ({s:ℂ | -1/4 < s.re} \ {1/2,1}):=fun s hs=>by
  have hsre : -1/4 < s.re:=hs.1
  have hG:DifferentiableAt ℂ (fun z=>(Complex.Gamma (z+1))^2) s :=
   ((Complex.differentiableAt_Gamma (s+1) (fun m=>by
    intro h;have:=congrArg Complex.re h;simp at this
    linarith [hsre,cast_nonneg (α:=ℝ) m])).comp s
    (differentiableAt_id.add (differentiableAt_const (1:ℂ)))).pow 2
  exact ((hG.mul ((DirichletCharacter.differentiable_LFunction hχ_ne1 s).mul
   (DirichletCharacter.differentiable_LFunction hχ'_ne1 s))).const_mul _).differentiableWithinAt
 have hRHS_diff:DifferentiableOn ℂ RHS ({s:ℂ | -1/4 < s.re} \ {1/2,1}):=by
  have hc_diff:∀ (c:ℝ),0 < c->DifferentiableOn ℂ (fun s:ℂ=>(c:ℂ)^(-s)) ({s:ℂ | -1/4 < s.re} \ {1/2,1}) :=
   fun c hc s _=>((differentiableAt_id.neg).const_cpow (Or.inl (ofReal_ne_zero.mpr hc.ne'))).differentiableWithinAt
  have h1:DifferentiableOn ℂ (fun s=>χ 2*∑ k:Fin (2*t),∑ a:Fin q,∑ b:Fin q,
    χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((q^2:ℕ):ℝ):ℂ)^(-s)*F₁ k a b s)
    ({s:ℂ | -1/4 < s.re} \ {1/2,1}) :=
   (DifferentiableOn.fun_sum fun k _=>DifferentiableOn.fun_sum fun a _=>DifferentiableOn.fun_sum fun b _ =>
    ((hc_diff (q^2:ℕ) (by positivity)).const_mul _).mul (hF₁_spec k a b).1).const_mul _
  have h2:DifferentiableOn ℂ (fun s=>∑ k:Fin (2*t),∑ a:Fin (2*q),∑ b:Fin (2*q),
    if (a.val+b.val+1+k.val)%2=0 then
     χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((2*q^2:ℕ):ℝ):ℂ)^(-s)*F₂ k a b s
    else 0) ({s:ℂ | -1/4 < s.re} \ {1/2,1}) :=
   DifferentiableOn.fun_sum fun k _=>DifferentiableOn.fun_sum fun a _=>DifferentiableOn.fun_sum fun b _=>by
    by_cases hpar:(a.val+b.val+1+k.val)%2=0
    ·
     simp only [hpar,↓reduceIte]
     exact (((hc_diff (2*q^2:ℕ) (by positivity)).const_mul _).mul (hF₂_spec k a b).1)
    · simp only [hpar,↓reduceIte];exact differentiableOn_const 0
  exact h1.add h2
 have hEq_gt1:∀ s:ℂ,1 < s.re->LHS s=RHS s:=fun s hs=>by
  have hbase:=d4 ht2 hot hshape hn4 j hcl hqpos χ χ' hχ'_apply hs
  dsimp only [LHS,RHS]
  rw [show χ 2*((Complex.Gamma (s+1))^2*(DirichletCharacter.LFunction χ s*DirichletCharacter.LFunction χ' s)) =
    (Complex.Gamma (s+1))^2*(χ 2*(DirichletCharacter.LFunction χ s*DirichletCharacter.LFunction χ' s)) by ring,
   hbase,mul_add]
  congr 1
  ·
   rw [← mul_assoc,mul_comm ((Complex.Gamma (s+1))^2) (χ 2),mul_assoc]
   congr 1
   simp only [mul_sum]
   refine sum_congr rfl fun k _=>sum_congr rfl fun a _=>sum_congr rfl fun b _=>?_
   dsimp only [F₁];rw [(hF₁_spec k a b).2.1 s hs];ring
  ·
   simp only [mul_sum]
   refine sum_congr rfl fun k _=>sum_congr rfl fun a _=>sum_congr rfl fun b _=>?_
   by_cases hpar:(a.val+b.val+1+k.val)%2=0
   · simp only [hpar,↓reduceIte];dsimp only [F₂];rw [(hF₂_spec k a b).2.1 s hs];ring
   · simp only [hpar,↓reduceIte,mul_zero]
 have h0:=h_id0 hLHS_diff hRHS_diff hEq_gt1
 dsimp only [LHS,RHS] at h0
 rw [zero_add,Complex.Gamma_one,one_pow,one_mul,h_L0 χ hχ_ne1,h_L0 χ' hχ'_ne1] at h0
 have hF1_0:∀ k a b,F₁ k a b 0=(shintaniTerm t q a.val b.val k:ℂ):=fun k a b=>(hF₁_spec k a b).2.2
 have hF2_0:∀ k a b,F₂ k a b 0=(shintaniTerm t (2*q) a.val b.val k:ℂ):=fun k a b=>(hF₂_spec k a b).2.2
 simp only [hχ'_apply,neg_zero,cpow_zero,mul_one,hF1_0,hF2_0] at h0
 have hfin_sum:∀ {M:ℕ} (f:ℕ->ℕ->ℂ),
   (∑ a:Fin M,∑ b:Fin M,f a.val b.val)=∑ a∈Finset.range M,∑ b∈Finset.range M,f a b:=by
  intro M f
  rw [Fin.sum_univ_eq_sum_range (fun a=>∑ b:Fin M,f a b) M]
  exact sum_congr rfl fun a _=>Fin.sum_univ_eq_sum_range (f a) M
 rw [h0]
 congr 1
 ·
  congr 1
  exact sum_congr rfl fun k _=>hfin_sum (fun a b=>χ ((coneNorm t a b k:ℤ):ZMod q)*(shintaniTerm t q a b k:ℂ))
 ·
  exact sum_congr rfl fun k _=>hfin_sum (fun a b =>
   if (a+b+1+k.val)%2=0 then χ ((coneNorm t a b k:ℤ):ZMod q)*(shintaniTerm t (2*q) a b k:ℂ) else 0)
end H2AlgebraBridge

namespace H2CyclotomicTable
open scoped BigOperators
theorem d1 {d P:ℕ} [Fact P.Prime] (hd:2 ≤ d)
  (z:ZMod P) (hz:Polynomial.aeval z (cyclotomic d ℤ)=0)
  (f:Polynomial ℤ)
  (hf:Polynomial.aeval (Complex.exp (2*Real.pi*Complex.I/(d:ℂ))) f=0) :
  Polynomial.aeval z f=0:=by
 have hd0:d≠0:=by omega
 have:NeZero (d:ℚ):=⟨cast_ne_zero.mpr hd0⟩
 have hprim:IsPrimitiveRoot (Complex.exp (2*Real.pi*Complex.I/(d:ℂ))) d :=
  Complex.isPrimitiveRoot_exp d hd0
 have hmin:minpoly ℚ (Complex.exp (2*Real.pi*Complex.I/(d:ℂ)))=cyclotomic d ℚ :=
  (hprim.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (by omega))).symm
 have hdivQ:cyclotomic d ℚ ∣ f.map (Int.castRingHom ℚ):=by
  rw [← hmin]
  refine minpoly.dvd ℚ _ ?_
  rw [show Int.castRingHom ℚ=algebraMap ℤ ℚ from rfl,Polynomial.aeval_map_algebraMap]
  exact hf
 have hmon:(cyclotomic d ℤ).Monic:=cyclotomic.monic d ℤ
 have hdivmod:f=cyclotomic d ℤ*(f /ₘ cyclotomic d ℤ) +
   (f %ₘ cyclotomic d ℤ):=by
  rw [add_comm];exact (Polynomial.modByMonic_add_div f (cyclotomic d ℤ)).symm
 have hrem_zero:f %ₘ cyclotomic d ℤ=0:=by
  set r:=f %ₘ cyclotomic d ℤ
  have hmap_cyc:(cyclotomic d ℤ).map (Int.castRingHom ℚ)=cyclotomic d ℚ :=
   map_cyclotomic d (Int.castRingHom ℚ)
  have hdiv_rQ:cyclotomic d ℚ ∣ r.map (Int.castRingHom ℚ):=by
   have h1:f.map (Int.castRingHom ℚ) =
     cyclotomic d ℚ*(f /ₘ cyclotomic d ℤ).map (Int.castRingHom ℚ) +
     r.map (Int.castRingHom ℚ):=by
    conv_lhs=>rw [hdivmod]
    simp [Polynomial.map_add,Polynomial.map_mul,hmap_cyc]
   have h2:r.map (Int.castRingHom ℚ) =
     f.map (Int.castRingHom ℚ) -
     cyclotomic d ℚ*(f /ₘ cyclotomic d ℤ).map (Int.castRingHom ℚ):=by
    rw [h1];ring
   rw [h2]
   exact dvd_sub hdivQ (dvd_mul_right _ _)
  have hdeg_r:r.degree < (cyclotomic d ℤ).degree :=
   Polynomial.degree_modByMonic_lt f hmon
  have hdeg_rQ:(r.map (Int.castRingHom ℚ)).degree < (cyclotomic d ℚ).degree:=by
   rw [← hmap_cyc,Polynomial.degree_map_eq_of_injective Int.cast_injective,
     Polynomial.degree_map_eq_of_injective Int.cast_injective]
   exact hdeg_r
  have hrQ0:r.map (Int.castRingHom ℚ)=0 :=
   Polynomial.eq_zero_of_dvd_of_degree_lt hdiv_rQ hdeg_rQ
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simp [hrQ0])
 rw [hdivmod,hrem_zero,add_zero,map_mul,hz,zero_mul]
noncomputable def d78 (q d:ℕ) [Fact q.Prime] (hd:2 ≤ d)
  (expTable:ℕ->ℕ)
  (h1:expTable 1%d=0)
  (hmul:∀ a b:ZMod q,a≠0->b≠0->expTable (a*b).val%d=(expTable a.val+expTable b.val)%d) :
  DirichletCharacter ℂ q:=by
 let ζ:ℂ:=Complex.exp (2*Real.pi*Complex.I/(d:ℂ))
 have hprim:IsPrimitiveRoot ζ d:=Complex.isPrimitiveRoot_exp d (by omega)
 have hpow_mod:∀ n:ℕ,ζ^n=ζ^(n%d):=fun n=>by
  conv_lhs=>rw [← div_add_mod n d]
  rw [pow_add,pow_mul,hprim.pow_eq_one,one_pow,one_mul]
 refine
  {
   toFun:=fun a=>if a=0 then 0 else ζ^(expTable a.val)
   map_one':=by
    have hq1:(1:ZMod q)≠0:=one_ne_zero
    rw [if_neg hq1,val_one,hpow_mod,h1,pow_zero]
   map_mul':=fun a b=>by
    by_cases ha:a=0
    · subst ha;simp
    ·
     by_cases hb:b=0
     · subst hb;simp
     ·
      have hab:a*b≠0:=mul_ne_zero ha hb
      rw [if_neg hab,if_neg ha,if_neg hb,hpow_mod,hmul a b ha hb,← hpow_mod,pow_add]
   map_nonunit':=fun a ha=>by
    have ha0:a=0:=by
     by_contra hne
     exact ha (IsUnit.mk0 a hne)
    simp [ha0] }
lemma d25 {q d:ℕ} [Fact q.Prime] (hd:2 ≤ d)
  (expTable:ℕ->ℕ)
  (h1:expTable 1%d=0)
  (hmul:∀ a b:ZMod q,a≠0->b≠0->expTable (a*b).val%d=(expTable a.val+expTable b.val)%d)
  (a:ZMod q) :
  d78 q d hd expTable h1 hmul a =
   if a=0 then 0 else (Complex.exp (2*Real.pi*Complex.I/(d:ℂ)))^(expTable a.val):=rfl
lemma d17 {q d:ℕ} [Fact q.Prime] (hd:2 ≤ d) (hdeven:d%2=0)
  (expTable:ℕ->ℕ)
  (h1:expTable 1%d=0)
  (hmul:∀ a b:ZMod q,a≠0->b≠0->expTable (a*b).val%d=(expTable a.val+expTable b.val)%d)
  (hodd:expTable (q-1)%d=d/2) :
  d78 q d hd expTable h1 hmul (-1)=-1:=by
 have hq:q.Prime:=Fact.out
 have hm1_ne:(-1:ZMod q)≠0:=neg_ne_zero.mpr one_ne_zero
 have hm1_val:(-1:ZMod q).val=q-1:=by
  cases q with
  | zero=>exact absurd hq (by decide)
  | succ k=>simp [ZMod.val_neg_one]
 rw [d25,if_neg hm1_ne,hm1_val]
 let ζ:ℂ:=Complex.exp (2*Real.pi*Complex.I/(d:ℂ))
 have hprim:IsPrimitiveRoot ζ d:=Complex.isPrimitiveRoot_exp d (by omega)
 have hpow_mod:ζ^(expTable (q-1))=ζ^(expTable (q-1)%d):=by
  conv_lhs=>rw [← div_add_mod (expTable (q-1)) d]
  rw [pow_add,pow_mul,hprim.pow_eq_one,one_pow,one_mul]
 rw [hpow_mod,hodd]
 have hsq:(ζ^(d/2))^2=1:=by rw [← pow_mul,show d/2*2=d by omega];exact hprim.pow_eq_one
 have hne1:ζ^(d/2)≠1:=hprim.pow_ne_one_of_pos_of_lt (by omega) (by omega)
 exact (sq_eq_one_iff.mp hsq).resolve_left hne1
noncomputable def d114 (q:ℕ) (expTable:ℕ->ℕ) (a:ZMod q):Polynomial ℤ :=
 if a=0 then 0 else Polynomial.X^(expTable a.val)
lemma d14 {q d:ℕ} [Fact q.Prime] (hd:2 ≤ d)
  (expTable:ℕ->ℕ)
  (h1:expTable 1%d=0)
  (hmul:∀ a b:ZMod q,a≠0->b≠0->expTable (a*b).val%d=(expTable a.val+expTable b.val)%d)
  (a:ZMod q) :
  Polynomial.aeval (Complex.exp (2*Real.pi*Complex.I/(d:ℂ))) (d114 q expTable a) =
   d78 q d hd expTable h1 hmul a:=by
 rw [d114,d25]
 split_ifs <;> simp
lemma d21 {q P:ℕ} (expTable:ℕ->ℕ) (z:ZMod P) (a:ZMod q) :
  Polynomial.aeval z (d114 q expTable a)=if a=0 then 0 else z^(expTable a.val):=by
 rw [d114]
 split_ifs <;> simp
def d79 (t M a b k:ℤ):ℤ :=
 3*(2*(a+1)-M)*(2*b-M) +
 (2*t^2+1)*(6*((a+1)^2+b^2)-6*M*(a+1+b)+2*M^2) -
 12*t*(a+1-b)*k+6*k^2
lemma d0 (t M a b:ℕ) (k:Fin (2*t)) (ht:0 < t) (hM:0 < M) :
  (d79 t M a b k.val:ℝ) =
   12*(M:ℝ)^2 *
    (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ)
    let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ)
    (x₁-1/2)*(x₂-1/2) +
     ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6))):=by
 have ht0:(t:ℝ)≠0:=cast_ne_zero.mpr ht.ne'
 have hM0:(M:ℝ)≠0:=cast_ne_zero.mpr hM.ne'
 dsimp only [d79]
 push_cast
 field_simp [ht0,hM0]
 ring
def coneNormZ (r a b c:ℤ):ℤ :=
 (a+b+1)^2+2*r*(a+b+1)*(2*r*b+c)-(2*r*b+c)^2
lemma d26 {q t r a b c:ℕ} (h:t%q=r) :
  ((coneNormZ t a b c:ℤ):ZMod q)=((coneNormZ r a b c:ℤ):ZMod q):=by
 simp only [coneNormZ];push_cast;rw [← h,natCast_mod]
lemma d42 {P:ℕ} [Fact P.Prime] (hP2:2 < P):(2:ZMod P)≠0:=by
 intro h
 have hd:P ∣ 2:=(natCast_eq_zero_iff 2 P).mp (by simpa using h)
 have:=Nat.le_of_dvd (by decide) hd
 omega
lemma d43 {P:ℕ} [Fact P.Prime] (hP3:3 < P):(6:ZMod P)≠0:=by
 intro h
 have hP:P.Prime:=Fact.out
 have hd:P ∣ 6:=(natCast_eq_zero_iff 6 P).mp (by simpa using h)
 have hle:=Nat.le_of_dvd (by decide) hd
 have hne4:P≠4:=fun h4=>by subst h4;exact absurd hP (by decide)
 have hne5:P≠5:=fun h5=>by subst h5;exact absurd hd (by decide)
 have hne6:P≠6:=fun h6=>by subst h6;exact absurd hP (by decide)
 omega
lemma d27 {P:ℕ} [Fact P.Prime] (hP2:2 < P) (Q:ℕ) :
  ∑ j∈Finset.range Q,(j:ZMod P)=(Q:ZMod P)*((Q:ZMod P)-1)*(2:ZMod P)⁻¹:=by
 have h2ne:=d42 hP2
 induction Q with
 | zero=>simp
 | succ n ih =>
  rw [sum_range_succ,ih,Nat.cast_succ]
  apply mul_right_cancel₀ h2ne
  have h2inv:(2:ZMod P)⁻¹*2=1:=inv_mul_cancel₀ h2ne
  calc
   ((n:ZMod P)*((n:ZMod P)-1)*(2:ZMod P)⁻¹+(n:ZMod P))*2
     = (n:ZMod P)*((n:ZMod P)-1)*((2:ZMod P)⁻¹*2)+2*(n:ZMod P):=by ring
   _=(n:ZMod P)*((n:ZMod P)-1)*1+2*(n:ZMod P):=by rw [h2inv]
   _=((n:ZMod P)+1)*((n:ZMod P)+1-1)*1:=by ring
   _=((n:ZMod P)+1)*((n:ZMod P)+1-1)*((2:ZMod P)⁻¹*2):=by rw [h2inv]
   _=((n:ZMod P)+1)*((n:ZMod P)+1-1)*(2:ZMod P)⁻¹*2:=by ring
lemma d28 {P:ℕ} [Fact P.Prime] (hP3:3 < P) (Q:ℕ) :
  ∑ j∈Finset.range Q,(j:ZMod P)^2 =
   (Q:ZMod P)*((Q:ZMod P)-1)*(2*(Q:ZMod P)-1)*(6:ZMod P)⁻¹:=by
 have h6ne:=d43 hP3
 induction Q with
 | zero=>simp
 | succ n ih =>
  rw [sum_range_succ,ih,Nat.cast_succ]
  apply mul_right_cancel₀ h6ne
  have h6inv:(6:ZMod P)⁻¹*6=1:=inv_mul_cancel₀ h6ne
  calc
   ((n:ZMod P)*((n:ZMod P)-1)*(2*(n:ZMod P)-1)*(6:ZMod P)⁻¹+(n:ZMod P)^2)*6
     = (n:ZMod P)*((n:ZMod P)-1)*(2*(n:ZMod P)-1)*((6:ZMod P)⁻¹*6)+6*(n:ZMod P)^2:=by ring
   _=(n:ZMod P)*((n:ZMod P)-1)*(2*(n:ZMod P)-1)*1+6*(n:ZMod P)^2:=by rw [h6inv]
   _=((n:ZMod P)+1)*((n:ZMod P)+1-1)*(2*((n:ZMod P)+1)-1)*1:=by ring
   _=((n:ZMod P)+1)*((n:ZMod P)+1-1)*(2*((n:ZMod P)+1)-1)*((6:ZMod P)⁻¹*6):=by rw [h6inv]
   _=((n:ZMod P)+1)*((n:ZMod P)+1-1)*(2*((n:ZMod P)+1)-1)*(6:ZMod P)⁻¹*6:=by ring
lemma d49 {P:ℕ} [Fact P.Prime] (hP3:3 < P) (q L w:ℕ)
  (hq:(q:ZMod P)≠0) (hL:(L:ZMod P)≠0) :
  ∑ j∈Finset.range L,
   ((((q*j+w:ℕ):ZMod P)/((L*q:ℕ):ZMod P))^2 -
   (((q*j+w:ℕ):ZMod P)/((L*q:ℕ):ZMod P))+(6:ZMod P)⁻¹) =
  (L:ZMod P)⁻¹ *
   ((((w:ZMod P)/(q:ZMod P))^2-((w:ZMod P)/(q:ZMod P))+(6:ZMod P)⁻¹)):=by
 have hP2:2 < P:=by omega
 have h2ne:=d42 hP2
 have h6ne:=d43 hP3
 have hexp:∀ j:ℕ,
   (((q*j+w:ℕ):ZMod P)/((L*q:ℕ):ZMod P))^2 -
   (((q*j+w:ℕ):ZMod P)/((L*q:ℕ):ZMod P))+(6:ZMod P)⁻¹ =
   (L:ZMod P)⁻¹^2*(j:ZMod P)^2 +
   (2*(w:ZMod P)*(q:ZMod P)⁻¹*(L:ZMod P)⁻¹^2-(L:ZMod P)⁻¹)*(j:ZMod P) +
   (((w:ZMod P)/(q:ZMod P))^2*(L:ZMod P)⁻¹^2 -
   ((w:ZMod P)/(q:ZMod P))*(L:ZMod P)⁻¹+(6:ZMod P)⁻¹):=fun j=>by
  push_cast
  field_simp [hq,hL,h6ne]
  ring
 simp_rw [hexp,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
  d28 hP3,d27 hP2]
 field_simp [hq,hL,h2ne,h6ne]
 ring
lemma d29 {α:Type*} [AddCommMonoid α] (M Q R:ℕ) (f:ℕ->α) :
  ∑ k∈Finset.range (M*Q+R),f k =
   (∑ j∈Finset.range Q,∑ c∈Finset.range M,f (M*j+c)) +
   ∑ c∈Finset.range R,f (M*Q+c):=by
 rw [sum_range_add]
 congr 1
 induction Q with
 | zero=>simp
 | succ n ih =>
  rw [Nat.mul_succ,sum_range_add,sum_range_succ,ih]
structure d115 (q P:ℕ) where
 toFun:ZMod q->ZMod P
 map_zero:toFun 0=0
 map_mul:∀ a b:ZMod q,toFun (a*b)=toFun a*toFun b
 map_neg_one:toFun (-1)=-1
lemma d115.map_neg {q P:ℕ} (χ:d115 q P) (a:ZMod q):χ.toFun (-a)=-χ.toFun a:=by rw [← neg_one_mul,χ.map_mul,χ.map_neg_one,neg_one_mul]
def quadF {q P:ℕ} [NeZero q] (χ:d115 q P) (r:ZMod q) (w:ZMod q):ZMod P :=
 ∑ u:ZMod q,χ.toFun (u^2+2*r*w*u-w^2)
lemma d73 {q P:ℕ} [Fact q.Prime] (χ:d115 q P) (r w:ZMod q) (hw:w≠0) :
  quadF χ r w=χ.toFun (w^2)*quadF χ r 1:=by
 unfold quadF
 rw [mul_sum]
 have hbij:Function.Bijective (fun z:ZMod q=>w*z) :=
  (mul_right_injective₀ hw).bijective_of_finite
 rw [← Equiv.sum_comp (Equiv.ofBijective _ hbij)]
 refine sum_congr rfl fun z _=>?_
 have h1:(w*z)^2+2*r*w*(w*z)-w^2=w^2*(z^2+2*r*1*z-1^2):=by ring
 rw [Equiv.ofBijective_apply,h1,χ.map_mul]
lemma d30 {q P:ℕ} [NeZero q] [Fact P.Prime] (hP2:2 < P) (χ:d115 q P) (r:ZMod q) :
  ∑ w:ZMod q,quadF χ r w=0:=by
 have h2ne:=d42 hP2
 unfold quadF
 have hneg:∀ (u w:ZMod q),
   χ.toFun (w^2+2*r*(-u)*w-(-u)^2)=-χ.toFun (u^2+2*r*w*u-w^2):=fun u w=>by
  have:w^2+2*r*(-u)*w-(-u)^2=-(u^2+2*r*w*u-w^2):=by ring
  rw [this,χ.map_neg]
 have hsum_neg:(∑ w:ZMod q,∑ u:ZMod q,χ.toFun (u^2+2*r*w*u-w^2)) =
   -(∑ w:ZMod q,∑ u:ZMod q,χ.toFun (u^2+2*r*w*u-w^2)):=by
  rw [← sum_neg_distrib]
  simp_rw [← sum_neg_distrib,← hneg]
  rw [sum_comm]
  refine sum_congr rfl fun u _=>?_
  have hbij:Function.Bijective (fun x:ZMod q=>-x):=neg_injective.bijective_of_finite
  conv_rhs=>rw [← Equiv.sum_comp (Equiv.ofBijective _ hbij)]
  exact sum_congr rfl fun w _=>by
   simp only [Equiv.ofBijective_apply]
   congr 1;ring
 have h2S:(2:ZMod P)*(∑ w:ZMod q,∑ u:ZMod q,χ.toFun (u^2+2*r*w*u-w^2))=0:=by
  calc
   (2:ZMod P)*_=_+_:=by ring
   _=_+-_:=by conv_lhs=>rhs;rw [hsum_neg]
   _=0:=add_neg_cancel _
 exact (mul_eq_zero.mp h2S).resolve_left h2ne
lemma d31 {q P:ℕ} [NeZero q] (f:ZMod q->ZMod P) :
  ∑ a∈Finset.range q,f (a:ZMod q)=∑ x:ZMod q,f x:=by
 rw [← Fin.sum_univ_eq_sum_range (fun a=>f (a:ZMod q)) q]
 refine sum_bij (fun (a:Fin q) _=>(a.val:ZMod q)) (fun _ _=>Finset.mem_univ _) ?_ ?_ (fun _ _=>rfl)
 ·
  intro a₁ _ a₂ _ h
  have h1:a₁.val=((a₁.val:ZMod q)).val:=(val_natCast_of_lt a₁.isLt).symm
  have h2:a₂.val=((a₂.val:ZMod q)).val:=(val_natCast_of_lt a₂.isLt).symm
  exact Fin.ext (by rw [h1,h2,h])
 ·
  intro x _
  exact ⟨⟨x.val,val_lt x⟩,Finset.mem_univ _,ZMod.natCast_zmod_val x⟩
lemma sum_range_two_mul_par' {q P:ℕ} [Fact q.Prime] (hqodd:Odd q) (p:ℕ) (hp:p < 2) (f:ZMod q->ZMod P) :
  ∑ u∈Finset.range (2*q),(if u%2=p then f (u:ZMod q) else 0)=∑ x:ZMod q,f x:=by
 have hq:q.Prime:=Fact.out
 have hq2:2 < q:=by rcases hqodd with ⟨m,hm⟩;have:=hq.two_le;omega
 have h2ne:=d42 (P:=q) hq2
 have hsplit : ∑ u∈Finset.range (2*q),(if u%2=p then f (u:ZMod q) else 0) =
   ∑ k∈Finset.range q,f ((2*k+p:ℕ):ZMod q):=by
  have hs:∀ n:ℕ,∑ u∈Finset.range (2*n),(if u%2=p then f (u:ZMod q) else 0) =
    ∑ k∈Finset.range n,f ((2*k+p:ℕ):ZMod q):=fun n=>by
   induction n with
   | zero=>simp
   | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    simp only [sum_range_succ,Finset.sum_range_zero,zero_add,add_zero]
    interval_cases p <;> simp [mul_mod_right,add_mod]
  exact hs q
 rw [hsplit]
 have hcast:(∑ k∈Finset.range q,f ((2*k+p:ℕ):ZMod q)) =
   ∑ k∈Finset.range q,(fun x:ZMod q=>f (2*x+(p:ZMod q))) (k:ZMod q):=by
  refine sum_congr rfl fun k _=>?_;push_cast;rfl
 rw [hcast,d31 (fun x:ZMod q=>f (2*x+(p:ZMod q)))]
 have hbij:Function.Bijective (fun x:ZMod q=>2*x+(p:ZMod q)) :=
  ((add_left_injective (p:ZMod q)).comp (mul_right_injective₀ h2ne)).bijective_of_finite
 exact Equiv.sum_comp (Equiv.ofBijective _ hbij) f
lemma d18 {q P:ℕ} [Fact q.Prime] (hqodd:Odd q) (isTwo:Bool) (s p:ℕ) (hp:p < 2)
  (f:ZMod q->ZMod P) :
  ∑ b∈Finset.range (if isTwo then 2*q else q),
   (if (!isTwo||(s+b)%2==p) then f ((s+b:ℕ):ZMod q) else 0) =
  ∑ x:ZMod q,f x:=by
 cases isTwo with
 | false =>
  simp only [false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or]
  have hcast:(∑ b∈Finset.range q,f ((s+b:ℕ):ZMod q)) =
    ∑ b∈Finset.range q,(fun x:ZMod q=>f ((s:ZMod q)+x)) (b:ZMod q):=by
   refine sum_congr rfl fun b _=>?_;push_cast;rfl
  rw [hcast,d31 (fun x:ZMod q=>f ((s:ZMod q)+x))]
  exact Equiv.sum_comp (Equiv.addLeft (s:ZMod q)) f
 | true =>
  simp only [↓reduceIte,Bool.not_true,Bool.false_or,beq_iff_eq]
  have hpar_iff:∀ b:ℕ,((s+b)%2=p) ↔ (b%2=(p+s%2)%2):=fun b=>by omega
  simp_rw [hpar_iff]
  have hcast:(∑ b∈Finset.range (2*q),if b%2=(p+s%2)%2 then f ((s+b:ℕ):ZMod q) else 0) =
    ∑ b∈Finset.range (2*q),if b%2=(p+s%2)%2 then
     (fun x:ZMod q=>f ((s:ZMod q)+x)) (b:ZMod q) else 0:=by
   refine sum_congr rfl fun b _=>?_;split_ifs <;> [push_cast;skip] <;> rfl
  rw [hcast,sum_range_two_mul_par' hqodd ((p+s%2)%2) (mod_lt _ (by decide))
   (fun x:ZMod q=>f ((s:ZMod q)+x))]
  exact Equiv.sum_comp (Equiv.addLeft (s:ZMod q)) f
lemma d22 {q P:ℕ} [Fact q.Prime] (hqodd:Odd q) (χ:d115 q P) (isTwo:Bool)
  (r a c:ℕ) :
  ∑ b∈Finset.range (if isTwo then 2*q else q),
   (if (!isTwo||(a+b+1+c)%2==0) then χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) else 0) =
  quadF χ (r:ZMod q) (2*(r:ZMod q)*((a:ZMod q)+1)-(c:ZMod q)):=by
 set w:ZMod q:=2*(r:ZMod q)*((a:ZMod q)+1)-(c:ZMod q)
 have hrew:∀ b:ℕ,
   ((coneNormZ r a b c:ℤ):ZMod q) =
   (((a+1)+b:ℕ):ZMod q)^2+2*(r:ZMod q)*w*(((a+1)+b:ℕ):ZMod q)-w^2:=fun b=>by
  simp only [coneNormZ,w];push_cast;ring
 have hpar:∀ b:ℕ,(!isTwo||(a+b+1+c)%2==0)=(!isTwo||((a+1)+b)%2==c%2):=fun b=>by
  cases isTwo <;> simp;omega
 simp_rw [hpar,hrew]
 exact d18 hqodd isTwo (a+1) (c%2) (mod_lt c (by decide))
  (fun u:ZMod q=>χ.toFun (u^2+2*(r:ZMod q)*w*u-w^2))
lemma d23 {q P:ℕ} [Fact q.Prime] (hqodd:Odd q) (χ:d115 q P) (isTwo:Bool)
  (r a b:ℕ) :
  ∑ c∈Finset.range (if isTwo then 2*q else q),
   (if (!isTwo||(a+b+1+c)%2==0) then χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) else 0) =
  -quadF χ (r:ZMod q) ((a+b+1:ℕ):ZMod q):=by
 set u:ZMod q:=((a+b+1:ℕ):ZMod q)
 have hrew:∀ c:ℕ,
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) =
   -χ.toFun ((-(2*(r:ZMod q)*(b:ZMod q)+(c:ZMod q)))^2 +
    2*(r:ZMod q)*u*(-(2*(r:ZMod q)*(b:ZMod q)+(c:ZMod q)))-u^2):=fun c=>by
  rw [← χ.map_neg]
  congr 1
  simp only [coneNormZ,u];push_cast;ring
 have hpar:∀ c:ℕ,(!isTwo||(a+b+1+c)%2==0)=(!isTwo||(0+c)%2==(a+b+1)%2):=fun c=>by
  cases isTwo <;> simp;omega
 simp_rw [hpar,hrew]
 have hneg_out:∀ (g:ℕ->ZMod P),
   (∑ c∈Finset.range (if isTwo then 2*q else q),if (!isTwo||(0+c)%2==(a+b+1)%2) then -g c else 0) =
   -(∑ c∈Finset.range (if isTwo then 2*q else q),if (!isTwo||(0+c)%2==(a+b+1)%2) then g c else 0):=fun g=>by
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun c _=>by split_ifs <;> simp
 rw [hneg_out]
 congr 1
 have hsum:=d18 hqodd isTwo 0 ((a+b+1)%2) (mod_lt _ (by decide))
  (fun x:ZMod q=>χ.toFun ((-(2*(r:ZMod q)*(b:ZMod q)+x))^2 +
   2*(r:ZMod q)*u*(-(2*(r:ZMod q)*(b:ZMod q)+x))-u^2))
 simp only [zero_add] at hsum ⊢
 rw [hsum]
 have hbij:Function.Bijective (fun x:ZMod q=>-(2*(r:ZMod q)*(b:ZMod q)+x)) :=
  (neg_injective.comp (add_right_injective _)).bijective_of_finite
 exact Equiv.sum_comp (Equiv.ofBijective _ hbij) (fun v:ZMod q=>χ.toFun (v^2+2*(r:ZMod q)*u*v-u^2))
lemma d2 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hqodd:Odd q) (hP2:2 < P) (χ:d115 q P) (isTwo:Bool)
  (r c:ℕ) (hr0:0 < r) (hrq:r < q) :
  ∑ a∈Finset.range (if isTwo then 2*q else q),∑ b∈Finset.range (if isTwo then 2*q else q),
   (if (!isTwo||(a+b+1+c)%2==0) then χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) else 0)=0:=by
 simp_rw [d22 hqodd χ isTwo r _ c]
 have hq:q.Prime:=Fact.out
 have hq2:2 < q:=by rcases hqodd with ⟨m,hm⟩;have:=hq.two_le;omega
 have h2r_ne:(2*(r:ZMod q))≠0:=by
  have h2ne:=d42 (P:=q) hq2
  have hrne:(r:ZMod q)≠0:=by
   intro h;have hd:=(natCast_eq_zero_iff r q).mp h
   have:=Nat.le_of_dvd hr0 hd;omega
  exact mul_ne_zero h2ne hrne
 have hbij:Function.Bijective (fun x:ZMod q=>2*(r:ZMod q)*(x+1)-(c:ZMod q)) :=
  ((sub_left_injective (b:=(c:ZMod q))).comp ((mul_right_injective₀ h2r_ne).comp (add_left_injective 1))).bijective_of_finite
 have hfull:(∑ a∈Finset.range q,quadF χ (r:ZMod q) (2*(r:ZMod q)*((a:ZMod q)+1)-(c:ZMod q)))=0:=by
  rw [d31 (fun x:ZMod q=>quadF χ (r:ZMod q) (2*(r:ZMod q)*(x+1)-(c:ZMod q)))]
  exact (Equiv.sum_comp (Equiv.ofBijective _ hbij) (quadF χ (r:ZMod q))).trans (d30 hP2 χ (r:ZMod q))
 cases isTwo with
 | false=>exact hfull
 | true =>
  simp only [↓reduceIte]
  rw [show 2*q=q+q by ring,sum_range_add]
  simp only [cast_add,natCast_self,zero_add]
  rw [hfull,add_zero]
def d74 {q P:ℕ} (χ:d115 q P) (isTwo:Bool) (t:ℕ):ZMod P :=
 let M:=if isTwo then 2*q else q
 ∑ k∈Finset.range (2*t),∑ a∈Finset.range M,∑ b∈Finset.range M,
  if (!isTwo||(a+b+1+k)%2==0) then
   χ.toFun ((coneNormZ t a b k:ℤ):ZMod q)*(d79 t M a b k:ZMod P)
  else 0
def sumDf {q P:ℕ} (χ:d115 q P) (isTwo:Bool) (r:ℕ):ZMod P :=
 let M:=if isTwo then 2*q else q
 ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,
  if (!isTwo||(a+b+1+c)%2==0) then
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
    ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)))
  else 0
def sumDt {q P:ℕ} (χ:d115 q P) (isTwo:Bool) (r:ℕ):ZMod P :=
 let M:=if isTwo then 2*q else q
 let R:=if isTwo then 2*r else (2*r)%q
 ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range R,
  if (!isTwo||(a+b+1+c)%2==0) then
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
    ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)))
  else 0
def d118 {q P:ℕ} (χ:d115 q P) (isTwo:Bool) (r:ℕ):ZMod P :=
 let M:=if isTwo then 2*q else q
 ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,
  if (!isTwo||(a+b+1+c)%2==0) then
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P))
  else 0
def d119 {q P:ℕ} (χ:d115 q P) (isTwo:Bool) (r:ℕ):ZMod P :=
 let M:=if isTwo then 2*q else q
 let R:=if isTwo then 2*r else (2*r)%q
 ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range R,
  if (!isTwo||(a+b+1+c)%2==0) then
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
  else 0
def d120 {q P:ℕ} [NeZero q] [Fact P.Prime] (χ:d115 q P) (isTwo:Bool) (r:ℕ):ZMod P :=
 (if isTwo then (2:ZMod P)⁻¹ else 1) *
  (quadF χ (r:ZMod q) 0*(6:ZMod P)⁻¹ +
  quadF χ (r:ZMod q) 1 *
   ∑ w∈Finset.Ico 1 q,
    χ.toFun ((w:ZMod q)^2) *
     (((w:ZMod P)/(q:ZMod P))^2-(w:ZMod P)/(q:ZMod P)+(6:ZMod P)⁻¹))
def d121 {q P:ℕ} [NeZero q] [Fact P.Prime] (χ:d115 q P) (isTwo:Bool) (r:ℕ):ZMod P :=
 let M:=if isTwo then 2*q else q
 6*(M:ZMod P)⁻¹*sumDf χ isTwo r+12*(M:ZMod P)^2*d120 χ isTwo r
def d122 {q P:ℕ} [Fact P.Prime] (χ:d115 q P) (isTwo:Bool) (r:ℕ):ZMod P :=
 let M:=if isTwo then 2*q else q
 let R:=if isTwo then 2*r else (2*r)%q
 (-(3:ZMod P))*(R:ZMod P)*(M:ZMod P)⁻¹*sumDf χ isTwo r +
 3*sumDt χ isTwo r +
 12*(M:ZMod P)⁻¹*d118 χ isTwo r +
 12*d119 χ isTwo r
lemma d45 {q:ℕ} (hq:0 < q) (s u0:ℕ) (hu0:u0 < q) :
  (s+(u0+q-s%q)%q)%q=u0:=by
 have hs:s%q < q:=mod_lt s hq
 have hdiv:=div_add_mod s q
 rw [add_mod,mod_mod,← add_mod,
   show s+(u0+q-s%q)=q*(s/q+1)+u0 by rw [mul_add,mul_one];omega,
   Nat.mul_add_mod,mod_eq_of_lt hu0]
lemma d6 {q:ℕ} {α:Type*} [AddCommMonoid α] [NeZero q]
  (s u0:ℕ) (hu0:u0 < q) (g:ℕ->α) :
  (∑ x∈Finset.range q,if (s+x)%q=u0 then g x else 0)=g ((u0+q-s%q)%q):=by
 have hq:0 < q:=NeZero.pos q
 set x0:=(u0+q-s%q)%q
 have hx0_lt:x0 < q:=mod_lt _ hq
 have hx0_mod:(s+x0)%q=u0:=d45 hq s u0 hu0
 rw [Finset.sum_eq_single x0]
 · rw [if_pos hx0_mod]
 ·
  intro x hx hne;rw [if_neg];intro hmod
  have hx_lt:x < q:=Finset.mem_range.mp hx
  have hz:((x:ZMod q))=((x0:ZMod q)):=by
   have h12:((s+x:ℕ):ZMod q)=((s+x0:ℕ):ZMod q):=by rw [← natCast_mod,← natCast_mod (s+x0),hmod,hx0_mod]
   push_cast at h12;linear_combination h12
  have:=congrArg ZMod.val hz
  rw [val_natCast_of_lt hx_lt,val_natCast_of_lt hx0_lt] at this
  exact hne this
 · intro hmem;exact (hmem (Finset.mem_range.mpr hx0_lt)).elim
lemma d75 {q P:ℕ} [NeZero q] (M:ℕ) (f:ZMod q->ZMod P) (g:ℕ->ℕ->ZMod P) :
  ∑ a∈Finset.range M,∑ b∈Finset.range M,f ((a+b+1:ℕ):ZMod q)*g a b =
   ∑ u0∈Finset.range q,f (u0:ZMod q) *
    ∑ a∈Finset.range M,∑ b∈Finset.range M,if (a+b+1)%q=u0 then g a b else 0:=by
 have hq:0 < q:=NeZero.pos q
 have hinner:∀ a b:ℕ,
   f ((a+b+1:ℕ):ZMod q)*g a b =
    ∑ u0∈Finset.range q,f (u0:ZMod q)*(if (a+b+1)%q=u0 then g a b else 0):=fun a b=>by
  rw [Finset.sum_eq_single ((a+b+1)%q)]
  · simp only [↓reduceIte,natCast_mod]
  · intro u0 _ hne;simp [hne.symm]
  · intro hmem;exact (hmem (Finset.mem_range.mpr (mod_lt _ hq))).elim
 simp_rw [hinner]
 have h1:∀ a:ℕ,(∑ b∈Finset.range M,∑ u0∈Finset.range q,
   f (u0:ZMod q)*if (a+b+1)%q=u0 then g a b else 0) =
   ∑ u0∈Finset.range q,∑ b∈Finset.range M,
    f (u0:ZMod q)*if (a+b+1)%q=u0 then g a b else 0:=fun a=>sum_comm
 simp_rw [h1]
 rw [sum_comm]
 refine sum_congr rfl fun u0 _=>?_
 simp_rw [← mul_sum]
lemma d15 {q P:ℕ} [NeZero q] (isTwo:Bool) (u0:ℕ) (hu0:u0 < q) :
  let M:=if isTwo then 2*q else q
  (∑ a∈Finset.range M,∑ b∈Finset.range M,
   if (a+b+1)%q=u0 then ((a:ZMod P)+1-(b:ZMod P)) else 0) =
  if isTwo then (4*q:ZMod P) else (q:ZMod P):=by
 intro M
 have hq:0 < q:=NeZero.pos q
 have hq_fiber:∀ a:ℕ,
   (∑ b∈Finset.range q,if (a+b+1)%q=u0 then ((a:ZMod P)+1-(b:ZMod P)) else 0) =
   (a:ZMod P)+1-(((u0+q-(a+1)%q)%q:ℕ):ZMod P):=fun a=>by
  have hrew:∀ b:ℕ,(a+b+1)%q=((a+1)+b)%q:=fun b=>by rw [show a+b+1=a+1+b by omega]
  simp_rw [hrew]
  exact d6 (a+1) u0 hu0 (fun b=>(a:ZMod P)+1-(b:ZMod P))
 have hbij_b0 : ∑ a∈Finset.range q,(((u0+q-(a+1)%q)%q:ℕ):ZMod P) =
   ∑ b∈Finset.range q,(b:ZMod P):=by
  refine sum_bij (fun a _=>(u0+q-(a+1)%q)%q)
   (fun a _=>Finset.mem_range.mpr (mod_lt _ hq)) ?_ ?_ (fun _ _=>rfl)
  ·
   intro a₁ ha₁ a₂ ha₂ heq
   have h1:a₁ < q:=Finset.mem_range.mp ha₁
   have h2:a₂ < q:=Finset.mem_range.mp ha₂
   have hm1:((a₁+1)+(u0+q-(a₁+1)%q)%q)%q=u0:=d45 hq (a₁+1) u0 hu0
   have hm2:((a₂+1)+(u0+q-(a₂+1)%q)%q)%q=u0:=d45 hq (a₂+1) u0 hu0
   have hz:((a₁:ZMod q))=((a₂:ZMod q)):=by
    have h12:(((a₁+1)+(u0+q-(a₁+1)%q)%q:ℕ):ZMod q) =
      (((a₂+1)+(u0+q-(a₂+1)%q)%q:ℕ):ZMod q):=by
     rw [← natCast_mod,← natCast_mod ((a₂+1)+_),hm1,hm2]
    rw [heq] at h12;push_cast at h12;linear_combination h12
   have:=congrArg ZMod.val hz
   rwa [val_natCast_of_lt h1,val_natCast_of_lt h2] at this
  ·
   intro b hb
   have hblt:b < q:=Finset.mem_range.mp hb
   refine ⟨(u0+2*q-b-1)%q,Finset.mem_range.mpr (mod_lt _ hq),?_⟩
   set a:=(u0+2*q-b-1)%q
   have hmod1:(a+1)%q=(u0+q-b)%q:=by
    have hz:((a+1:ℕ):ZMod q)=((u0+q-b:ℕ):ZMod q):=by
     dsimp only [a];rw [cast_add,natCast_mod,← cast_add]
     have h1:u0+2*q-b-1+1=u0+q-b+q:=by omega
     rw [h1,cast_add,natCast_self,add_zero]
    have:=congrArg ZMod.val hz
    rw [← val_natCast_of_lt (mod_lt (a+1) hq),natCast_mod,
      ← val_natCast_of_lt (mod_lt (u0+q-b) hq),natCast_mod] at *
    exact this
   have hb_eq:((u0+q-(a+1)%q)%q:ZMod q)=(b:ZMod q):=by
    rw [natCast_mod,hmod1]
    have hle:(u0+q-b)%q ≤ u0+q:=le_trans (mod_lt _ hq).le (by omega)
    rw [cast_sub hle,natCast_mod,cast_sub (by omega:b ≤ u0+q)]
    push_cast;ring
   have:=congrArg ZMod.val hb_eq
   rwa [val_natCast_of_lt (mod_lt _ hq),val_natCast_of_lt hblt] at this
 cases isTwo with
 | false =>
  simp only [M,false_eq_true,↓reduceIte]
  simp_rw [hq_fiber,sum_sub_distrib,sum_add_distrib,hbij_b0]
  simp
 | true =>
  simp only [M,↓reduceIte]
  have h2q_fiber:∀ a:ℕ,
    (∑ b∈Finset.range (2*q),if (a+b+1)%q=u0 then ((a:ZMod P)+1-(b:ZMod P)) else 0) =
    2*((a:ZMod P)+1-(((u0+q-(a+1)%q)%q:ℕ):ZMod P))-(q:ZMod P):=fun a=>by
   rw [show 2*q=q+q by ring,sum_range_add]
   have hshift:∀ b:ℕ,(a+(q+b)+1)%q=(a+b+1)%q:=fun b=>by rw [show a+(q+b)+1=(a+b+1)+q by omega,add_mod_right]
   simp_rw [hshift]
   have h2nd:(∑ b∈Finset.range q,if (a+b+1)%q=u0 then ((a:ZMod P)+1-((q+b:ℕ):ZMod P)) else 0) =
     (∑ b∈Finset.range q,if (a+b+1)%q=u0 then ((a:ZMod P)+1-(b:ZMod P)) else 0) -
     (∑ b∈Finset.range q,if (a+b+1)%q=u0 then (q:ZMod P) else 0):=by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun b _=>?_
    split_ifs <;> [push_cast;skip] <;> ring
   have hcnt:(∑ b∈Finset.range q,if (a+b+1)%q=u0 then (q:ZMod P) else 0)=(q:ZMod P):=by
    have hrew:∀ b:ℕ,(a+b+1)%q=((a+1)+b)%q:=fun b=>by rw [show a+b+1=a+1+b by omega]
    simp_rw [hrew]
    exact d6 (a+1) u0 hu0 (fun _=>(q:ZMod P))
   rw [h2nd,hcnt,hq_fiber];ring
  simp_rw [h2q_fiber]
  rw [show 2*q=q+q by ring,sum_range_add]
  have hmodq:∀ a:ℕ,(q+a+1)%q=(a+1)%q:=fun a=>by rw [show q+a+1=(a+1)+q by omega,add_mod_right]
  simp_rw [hmodq,cast_add]
  simp_rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_add_distrib,
   hbij_b0,sum_const,card_range,nsmul_eq_mul]
  ring
lemma d19 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hqodd:Odd q) (hP2:2 < P) (χ:d115 q P) (isTwo:Bool) (r:ℕ) :
  let M:=if isTwo then 2*q else q
  ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,
   (if (!isTwo||(a+b+1+c)%2==0) then
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
   else 0)=0:=by
 intro M
 have hinner:∀ a b:ℕ,
   (∑ c∈Finset.range M,if (!isTwo||(a+b+1+c)%2==0) then
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
   (-quadF χ (r:ZMod q) ((a+b+1:ℕ):ZMod q))*((a:ZMod P)+1-(b:ZMod P)):=fun a b=>by
  rw [← d23 hqodd χ isTwo r a b,sum_mul]
  exact sum_congr rfl fun c _=>by split_ifs <;> ring
 simp_rw [hinner]
 rw [d75 (q:=q) M (fun u=>-quadF χ (r:ZMod q) u) (fun a b=>(a:ZMod P)+1-(b:ZMod P))]
 have hconst:∀ u0∈Finset.range q,
   (-quadF χ (r:ZMod q) (u0:ZMod q)) *
    (∑ a∈Finset.range M,∑ b∈Finset.range M,if (a+b+1)%q=u0 then ((a:ZMod P)+1-(b:ZMod P)) else 0) =
   (-quadF χ (r:ZMod q) (u0:ZMod q))*(if isTwo then (4*q:ZMod P) else (q:ZMod P)):=fun u0 hu0=>by
  rw [d15 isTwo u0 (Finset.mem_range.mp hu0)]
 rw [sum_congr rfl hconst,← sum_mul,sum_neg_distrib,
   d31 (quadF χ (r:ZMod q)),d30 hP2,neg_zero,zero_mul]
lemma d20 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hqodd:Odd q) (hP2:2 < P) (χ:d115 q P) (isTwo:Bool) (r:ℕ) :
  let M:=if isTwo then 2*q else q
  ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,
   (if (!isTwo||(a+b+1+c)%2==0) then
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P)) +
      2*(M:ZMod P)^2)
   else 0)=0:=by
 intro M
 have hq:0 < q:=NeZero.pos q
 have hinner:∀ a b:ℕ,
   (∑ c∈Finset.range M,if (!isTwo||(a+b+1+c)%2==0) then
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P)) +
      2*(M:ZMod P)^2) else 0) =
   (-quadF χ (r:ZMod q) ((a+b+1:ℕ):ZMod q)) *
    (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P)) +
     2*(M:ZMod P)^2):=fun a b=>by
  rw [← d23 hqodd χ isTwo r a b,sum_mul]
  exact sum_congr rfl fun c _=>by split_ifs <;> ring
 simp_rw [hinner]
 let g1:ℕ->ZMod P:=fun a=>6*((a:ZMod P)+1)^2-6*(M:ZMod P)*((a:ZMod P)+1)+(M:ZMod P)^2
 let g2:ℕ->ZMod P:=fun b=>6*(b:ZMod P)^2-6*(M:ZMod P)*(b:ZMod P)+(M:ZMod P)^2
 have hsplit_g:∀ a b:ℕ,
   6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P)) +
    2*(M:ZMod P)^2=g1 a+g2 b:=fun a b=>by dsimp only [g1,g2];ring
 simp_rw [hsplit_g]
 rw [d75 (q:=q) M (fun u=>-quadF χ (r:ZMod q) u) (fun a b=>g1 a+g2 b)]
 have hcnt_q:∀ s u0:ℕ,u0 < q →
   (∑ x∈Finset.range q,if (s+x)%q=u0 then (1:ZMod P) else 0)=1:=fun s u0 hu0 =>
  d6 s u0 hu0 (fun _=>(1:ZMod P))
 have hcnt_M:∀ s u0:ℕ,u0 < q →
   (∑ x∈Finset.range M,if (s+x)%q=u0 then (1:ZMod P) else 0)=if isTwo then 2 else 1:=fun s u0 hu0=>by
  cases isTwo with
  | false=>exact hcnt_q s u0 hu0
  | true =>
   simp only [M,↓reduceIte]
   rw [show 2*q=q+q by ring,sum_range_add]
   have hsh:∀ x:ℕ,(s+(q+x))%q=(s+x)%q:=fun x=>by rw [show s+(q+x)=(s+x)+q by omega,add_mod_right]
   simp_rw [hsh,hcnt_q s u0 hu0];ring
 let C:ZMod P:=(if isTwo then 2 else 1)*((∑ a∈Finset.range M,g1 a)+(∑ b∈Finset.range M,g2 b))
 have hconst:∀ u0∈Finset.range q,
   (∑ a∈Finset.range M,∑ b∈Finset.range M,if (a+b+1)%q=u0 then g1 a+g2 b else 0)=C:=fun u0 hu0=>by
  have hu0':u0 < q:=Finset.mem_range.mp hu0
  have hsp:(∑ a∈Finset.range M,∑ b∈Finset.range M,if (a+b+1)%q=u0 then g1 a+g2 b else 0) =
    (∑ a∈Finset.range M,g1 a*∑ b∈Finset.range M,if (a+1+b)%q=u0 then (1:ZMod P) else 0) +
    (∑ b∈Finset.range M,g2 b*∑ a∈Finset.range M,if (b+1+a)%q=u0 then (1:ZMod P) else 0):=by
   have h1:∀ a b:ℕ,(if (a+b+1)%q=u0 then g1 a+g2 b else 0) =
     (if (a+1+b)%q=u0 then g1 a*1 else 0)+(if (b+1+a)%q=u0 then g2 b*1 else 0):=fun a b=>by
    rw [show a+1+b=a+b+1 by omega,show b+1+a=a+b+1 by omega]
    split_ifs <;> ring
   simp_rw [h1,sum_add_distrib]
   congr 1
   ·
    refine sum_congr rfl fun a _=>?_
    rw [mul_sum];exact sum_congr rfl fun b _=>by split_ifs <;> ring
   ·
    rw [sum_comm]
    refine sum_congr rfl fun b _=>?_
    rw [mul_sum];exact sum_congr rfl fun a _=>by split_ifs <;> ring
  rw [hsp]
  simp_rw [hcnt_M _ u0 hu0']
  dsimp only [C];rw [← sum_mul,← sum_mul];ring
 have hcongr:∀ u0∈Finset.range q,
   (-quadF χ (r:ZMod q) (u0:ZMod q)) *
    (∑ a∈Finset.range M,∑ b∈Finset.range M,if (a+b+1)%q=u0 then g1 a+g2 b else 0) =
   (-quadF χ (r:ZMod q) (u0:ZMod q))*C:=fun u0 hu0=>by rw [hconst u0 hu0]
 rw [sum_congr rfl hcongr,← sum_mul,sum_neg_distrib,
   d31 (quadF χ (r:ZMod q)),d30 hP2,neg_zero,zero_mul]
lemma d24 {q P:ℕ} [Fact q.Prime] [Fact P.Prime] (hP3:3 < P)
  (χ:d115 q P) (r L:ℕ) (hqP:(q:ZMod P)≠0) (hLP:(L:ZMod P)≠0) :
  ∑ m∈Finset.range (L*q),
   quadF χ (r:ZMod q) (m:ZMod q) *
    ((((m:ZMod P)/((L*q:ℕ):ZMod P))^2 -
     ((m:ZMod P)/((L*q:ℕ):ZMod P))+(6:ZMod P)⁻¹)) =
  (L:ZMod P)⁻¹ *
   (quadF χ (r:ZMod q) 0*(6:ZMod P)⁻¹ +
   quadF χ (r:ZMod q) 1 *
    ∑ w∈Finset.Ico 1 q,
     χ.toFun ((w:ZMod q)^2) *
      (((w:ZMod P)/(q:ZMod P))^2-(w:ZMod P)/(q:ZMod P)+(6:ZMod P)⁻¹)):=by
 have hq:q.Prime:=Fact.out
 have hlen:L*q=q*L+0:=by ring
 rw [sum_congr (congrArg Finset.range hlen) (fun _ _=>rfl),d29,
   range_zero,sum_empty,add_zero,sum_comm]
 have hterm:∀ w∈Finset.range q,
   (∑ j∈Finset.range L,
    quadF χ (r:ZMod q) ((q*j+w:ℕ):ZMod q) *
     ((((q*j+w:ℕ):ZMod P)/((L*q:ℕ):ZMod P))^2 -
     (((q*j+w:ℕ):ZMod P)/((L*q:ℕ):ZMod P))+(6:ZMod P)⁻¹)) =
   (L:ZMod P)⁻¹ *
    (quadF χ (r:ZMod q) (w:ZMod q) *
     (((w:ZMod P)/(q:ZMod P))^2-(w:ZMod P)/(q:ZMod P)+(6:ZMod P)⁻¹)):=fun w _=>by
  have hqmod:∀ j:ℕ,((q*j+w:ℕ):ZMod q)=(w:ZMod q):=fun j=>by
   push_cast;simp
  simp_rw [hqmod,← mul_sum,d49 hP3 q L w hqP hLP]
  ring
 rw [sum_congr rfl hterm,← mul_sum]
 congr 1
 rw [Finset.range_eq_Ico,sum_eq_sum_Ico_succ_bot hq.pos]
 simp only [cast_zero,zero_div,zero_pow (by decide:2≠0),sub_zero,zero_add]
 congr 1
 rw [mul_sum]
 refine sum_congr rfl fun w hw=>?_
 have hw0:(w:ZMod q)≠0:=by
  intro h
  have hd:q ∣ w:=(natCast_eq_zero_iff w q).mp h
  have hwpos:0 < w:=(Finset.mem_Ico.mp hw).1
  have hwlt:w < q:=(Finset.mem_Ico.mp hw).2
  have:=Nat.le_of_dvd hwpos hd;omega
 rw [d73 χ (r:ZMod q) (w:ZMod q) hw0];ring
lemma d59 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hqodd:Odd q) (hP3:3 < P) (χ:d115 q P) (isTwo:Bool)
  (r t:ℕ) (ht0:0 < t) (htr:t%q=r)
  (hqP:(q:ZMod P)≠0) (htP:(t:ZMod P)≠0) :
  let M:=if isTwo then 2*q else q
  (∑ k∈Finset.range (2*t),∑ a∈Finset.range M,∑ b∈Finset.range M,
   if (!isTwo||(a+b+1+k)%2==0) then
    χ.toFun ((coneNormZ t a b k:ℤ):ZMod q) *
     (((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹) +
     ((((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹))
   else 0) =
  (t:ZMod P)⁻¹*d120 χ isTwo r:=by
 intro M
 have h2ne:=d42 (P:=P) (by omega)
 have htr_zmod:(t:ZMod q)=(r:ZMod q):=by rw [← htr,natCast_mod]
 let L:ℕ:=if isTwo then 4*t else 2*t
 have hLq:L*q=2*t*M:=by cases isTwo <;> (simp only [L,M,false_eq_true,↓reduceIte];try ring)
 have hLP:(L:ZMod P)≠0:=by
  cases isTwo
  ·
   simp only [L,false_eq_true,↓reduceIte,cast_mul,cast_ofNat]
   exact mul_ne_zero h2ne htP
  ·
   simp only [L,↓reduceIte,cast_mul,cast_ofNat]
   have h4ne:(4:ZMod P)≠0:=by rw [show (4:ZMod P)=2*2 by ring];exact mul_ne_zero h2ne h2ne
   exact mul_ne_zero h4ne htP
 have hsplit:(∑ k∈Finset.range (2*t),∑ a∈Finset.range M,∑ b∈Finset.range M,
   if (!isTwo||(a+b+1+k)%2==0) then
    χ.toFun ((coneNormZ t a b k:ℤ):ZMod q) *
     (((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹) +
     ((((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹))
   else 0) =
   (∑ k∈Finset.range (2*t),∑ a∈Finset.range M,
    quadF χ (r:ZMod q) ((2*t*(a+1)-k:ℤ):ZMod q) *
     ((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
     (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)) +
   (∑ k∈Finset.range (2*t),∑ b∈Finset.range M,
    quadF χ (r:ZMod q) ((2*t*b+k:ℕ):ZMod q) *
     ((((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
     (((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)):=by
  have hadd:∀ k a b:ℕ,
    (if (!isTwo||(a+b+1+k)%2==0) then
     χ.toFun ((coneNormZ t a b k:ℤ):ZMod q) *
      (((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
       (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹) +
      ((((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
       (((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹))
    else 0) =
    (if (!isTwo||(a+b+1+k)%2==0) then
     χ.toFun ((coneNormZ t a b k:ℤ):ZMod q) *
      ((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)
    else 0) +
    (if (!isTwo||(a+b+1+k)%2==0) then
     χ.toFun ((coneNormZ t a b k:ℤ):ZMod q) *
      ((((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)
    else 0):=fun k a b=>by split_ifs <;> ring
  simp_rw [hadd,sum_add_distrib]
  congr 1
  ·
   refine sum_congr rfl fun k _=>sum_congr rfl fun a _=>?_
   have hfactor:(∑ b∈Finset.range M,if (!isTwo||(a+b+1+k)%2==0) then
     χ.toFun ((coneNormZ t a b k:ℤ):ZMod q) *
      ((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹) else 0) =
     (∑ b∈Finset.range M,if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ r a b k:ℤ):ZMod q) else 0) *
     ((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
     (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹):=by
    rw [sum_mul]
    refine sum_congr rfl fun b _=>?_
    split_ifs
    · rw [d26 htr]
    · ring
   rw [hfactor,d22 hqodd χ isTwo r a k]
   congr 2;push_cast;rw [htr_zmod]
  ·
   refine sum_congr rfl fun k _=>?_
   rw [sum_comm]
   refine sum_congr rfl fun b _=>?_
   have hfactor:(∑ a∈Finset.range M,if (!isTwo||(a+b+1+k)%2==0) then
     χ.toFun ((coneNormZ t a b k:ℤ):ZMod q) *
      ((((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹) else 0) =
     (∑ a∈Finset.range M,if (!isTwo||((b+1)+a)%2==k%2) then
      χ.toFun ((((b+1)+a:ℕ):ZMod q)^2 +
       2*(r:ZMod q)*((2*t*b+k:ℕ):ZMod q)*(((b+1)+a:ℕ):ZMod q) -
       ((2*t*b+k:ℕ):ZMod q)^2) else 0) *
     ((((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
     (((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹):=by
    rw [sum_mul]
    refine sum_congr rfl fun a _=>?_
    have hpar:(!isTwo||(a+b+1+k)%2==0)=(!isTwo||((b+1)+a)%2==k%2):=by
     cases isTwo <;> simp;omega
    rw [hpar]
    split_ifs
    · congr 2;simp only [coneNormZ];push_cast;rw [htr_zmod];ring
    · ring
   rw [hfactor]
   congr 1
   exact d18 hqodd isTwo (b+1) (k%2) (mod_lt k (by decide))
    (fun u:ZMod q=>χ.toFun (u^2+2*(r:ZMod q)*((2*t*b+k:ℕ):ZMod q)*u -
     ((2*t*b+k:ℕ):ZMod q)^2))
 rw [hsplit]
 have hS2:(∑ k∈Finset.range (2*t),∑ b∈Finset.range M,
   quadF χ (r:ZMod q) ((2*t*b+k:ℕ):ZMod q) *
    ((((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
    (((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)) =
   ∑ m∈Finset.range (L*q),
    quadF χ (r:ZMod q) (m:ZMod q) *
     ((((m:ZMod P)/((L*q:ℕ):ZMod P))^2 -
      ((m:ZMod P)/((L*q:ℕ):ZMod P))+(6:ZMod P)⁻¹)):=by
  rw [sum_comm,hLq]
  have h:=d29 (2*t) M 0 (fun m=>quadF χ (r:ZMod q) (m:ZMod q) *
   ((((m:ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
    ((m:ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)))
  simpa using h.symm
 have hS1:(∑ k∈Finset.range (2*t),∑ a∈Finset.range M,
   quadF χ (r:ZMod q) ((2*t*(a+1)-k:ℤ):ZMod q) *
    ((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
    (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)) =
   ∑ m∈Finset.range (L*q),
    quadF χ (r:ZMod q) (m:ZMod q) *
     ((((m:ZMod P)/((L*q:ℕ):ZMod P))^2 -
      ((m:ZMod P)/((L*q:ℕ):ZMod P))+(6:ZMod P)⁻¹)):=by
  rw [sum_comm,hLq]
  have hk_rev:∀ a∈Finset.range M,
    (∑ k∈Finset.range (2*t),
     quadF χ (r:ZMod q) ((2*t*(a+1)-k:ℤ):ZMod q) *
      ((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)) =
    ∑ k'∈Finset.range (2*t),
     quadF χ (r:ZMod q) (((2*t*a+k'+1:ℕ):ZMod q)) *
      (((((2*t*a+k'+1:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
       (((2*t*a+k'+1:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)):=fun a _=>by
   refine sum_bij (fun k _=>2*t-1-k)
    (fun k hk=>Finset.mem_range.mpr (by have:=Finset.mem_range.mp hk;omega))
    (fun k₁ hk₁ k₂ hk₂ h=>by have:=Finset.mem_range.mp hk₁;have:=Finset.mem_range.mp hk₂;omega)
    (fun k' hk'=>⟨2*t-1-k',Finset.mem_range.mpr (by have:=Finset.mem_range.mp hk';omega),
     by have:=Finset.mem_range.mp hk';omega⟩)
    (fun k hk=>by
     have hklt:=Finset.mem_range.mp hk
     have heq:(2*(t:ℤ)*((a:ℤ)+1)-(k:ℤ))=((2*t*a+(2*t-1-k)+1:ℕ):ℤ):=by
      have hk1:1+k ≤ 2*t:=by omega
      have hnat:2*t*a+(2*t-1-k)+1+k=2*t*(a+1):=by
       have hsub:(2*t-1-k)+1+k=2*t:=by omega
       linarith [show 2*t*(a+1)=2*t*a+2*t by ring]
      have hz:=congrArg (Nat.cast:ℕ->ℤ) hnat
      push_cast at hz ⊢;linarith
     rw [heq];push_cast;rfl)
  rw [sum_congr rfl hk_rev]
  have hmul:=(d29 (2*t) M 0 (fun m=>quadF χ (r:ZMod q) ((m+1:ℕ):ZMod q) *
   (((((m+1:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
    (((m+1:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)))).symm
  simp only [add_zero,range_zero,sum_empty] at hmul
  rw [hmul]
  set N:=2*t*M
  have hNpos:0 < N:=by
   have hMpos:0 < M:=by cases isTwo <;> [exact NeZero.pos q;exact mul_pos two_pos (NeZero.pos q)]
   exact mul_pos (mul_pos two_pos ht0) hMpos
  have hN_ne:(N:ZMod P)≠0:=by rw [← hLq,cast_mul];exact mul_ne_zero hLP hqP
  have hN_q:(N:ZMod q)=0:=by rw [← hLq,cast_mul,natCast_self,mul_zero]
  have hfN:quadF χ (r:ZMod q) (N:ZMod q) *
    ((((N:ZMod P)/(N:ZMod P))^2-((N:ZMod P)/(N:ZMod P))+(6:ZMod P)⁻¹)) =
    quadF χ (r:ZMod q) (0:ZMod q) *
     ((((0:ZMod P)/(N:ZMod P))^2-((0:ZMod P)/(N:ZMod P))+(6:ZMod P)⁻¹)):=by
   rw [hN_q,div_self hN_ne];ring
  have hshift:∀ f:ℕ->ZMod P,f N=f 0->(∑ m∈Finset.range N,f (m+1))=∑ m∈Finset.range N,f m:=fun f h0=>by
   cases hN:N with
   | zero=>omega
   | succ n =>
    rw [hN] at h0
    rw [sum_range_succ,sum_range_succ',h0]
  exact hshift (fun m=>quadF χ (r:ZMod q) (m:ZMod q) *
   ((((m:ZMod P)/(N:ZMod P))^2-((m:ZMod P)/(N:ZMod P))+(6:ZMod P)⁻¹))) (by simpa using hfN)
 rw [hS1,hS2,d24 hP3 χ r L hqP hLP]
 unfold d120
 cases isTwo with
 | false =>
  simp only [L,false_eq_true,↓reduceIte,cast_mul,cast_ofNat,one_mul]
  field_simp [h2ne,htP];ring
 | true =>
  simp only [L,↓reduceIte,cast_mul,cast_ofNat]
  have h4ne:(4:ZMod P)≠0:=by rw [show (4:ZMod P)=2*2 by ring];exact mul_ne_zero h2ne h2ne
  field_simp [h2ne,h4ne,htP];ring
set_option maxHeartbeats 600000 in
theorem d9 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hqodd:Odd q) (hP5:5 ≤ P) (hqneP:q≠P)
  (χ:d115 q P) (isTwo:Bool)
  (r:ℕ) (hr0:0 < r) (hrq:r < q)
  (t:ℕ) (_ht0:0 < t) (htr:t%q=r) :
  d74 χ isTwo t=d122 χ isTwo r+d121 χ isTwo r*(t:ZMod P):=by
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have hP2:2 < P:=by omega
 have hP3:3 < P:=by omega
 have h2ne:=d42 hP2
 have hqP:(q:ZMod P)≠0:=by
  intro h
  have hd:P ∣ q:=(natCast_eq_zero_iff q P).mp h
  rcases hq.eq_one_or_self_of_dvd P hd with h1 | heq
  · have:=hP.two_le;omega
  · exact hqneP heq.symm
 set M:=if isTwo then 2*q else q
 set R:=if isTwo then 2*r else (2*r)%q
 have hMP:(M:ZMod P)≠0:=by
  cases isTwo
  · exact hqP
  · simp only [M,↓reduceIte,cast_mul,cast_ofNat];exact mul_ne_zero h2ne hqP
 have hMpos:0 < M:=by cases isTwo <;> [exact hq.pos;exact mul_pos two_pos hq.pos]
 have h2t_divmod:∀ t':ℕ,t'%q=r->2*t'=M*((2*t')/M)+R:=fun t' ht'=>by
  have hrem:(2*t')%M=R:=by
   cases isTwo with
   | false =>
    simp only [M,R,false_eq_true,↓reduceIte]
    conv_lhs=>rw [mul_mod,ht',← mod_eq_of_lt hrq,← mul_mod]
   | true =>
    simp only [M,R,↓reduceIte]
    have h1:t'=q*(t'/q)+r:=by rw [← ht'];exact (div_add_mod t' q).symm
    have h2:2*t'=(2*q)*(t'/q)+2*r:=by linarith
    rw [h2,Nat.mul_add_mod,mod_eq_of_lt (by omega)]
  rw [← hrem];exact (div_add_mod (2*t') M).symm
 have hQ_eq:∀ t':ℕ,t'%q=r->(((2*t')/M:ℕ):ZMod P)=(2*(t':ZMod P)-(R:ZMod P))*(M:ZMod P)⁻¹:=fun t' ht'=>by
  have h:=congrArg (Nat.cast:ℕ->ZMod P) (h2t_divmod t' ht')
  push_cast at h
  apply mul_right_cancel₀ hMP
  rw [mul_assoc,inv_mul_cancel₀ hMP,mul_one]
  linear_combination h.symm
 let sumW0f:ZMod P:=∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,
  if (!isTwo||(a+b+1+c)%2==0) then
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
    (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
    (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
  else 0
 let sumW0t:ZMod P:=∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range R,
  if (!isTwo||(a+b+1+c)%2==0) then
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
    (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
    (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
  else 0
 let sumW2t:ZMod P:=∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range R,
  if (!isTwo||(a+b+1+c)%2==0) then
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
    (2*(6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
  else 0
 let sumU1t:ZMod P:=∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range R,
  if (!isTwo||(a+b+1+c)%2==0) then
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P))
  else 0
 let A0:ZMod P:=-(R:ZMod P)*(M:ZMod P)⁻¹*sumW0f+sumW0t
 let A1:ZMod P:=2*(M:ZMod P)⁻¹*sumW0f+12*(R:ZMod P)*(M:ZMod P)⁻¹*d118 χ isTwo r -
   12*sumU1t+12*(R:ZMod P)*d119 χ isTwo r
 let A2:ZMod P:=-(24:ZMod P)*(M:ZMod P)⁻¹*d118 χ isTwo r+sumW2t-24*d119 χ isTwo r
 have hpoly:∀ t':ℕ,t'%q=r →
   d74 χ isTwo t'=A0+A1*(t':ZMod P)+A2*(t':ZMod P)^2:=fun t' ht'=>by
  have hsm:d74 χ isTwo t' =
    ∑ k∈Finset.range (2*t'),∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*(d79 t' M a b k:ZMod P) else 0:=rfl
  rw [hsm]
  set Q:=(2*t')/M
  have hdiv:2*t'=M*Q+R:=h2t_divmod t' ht'
  rw [hdiv,d29]
  have hpar_shift:∀ j a b c:ℕ,(!isTwo||(a+b+1+(M*j+c))%2==0)=(!isTwo||(a+b+1+c)%2==0):=fun j a b c=>by
   cases isTwo
   · simp
   ·
    simp only [M,↓reduceIte,Bool.not_true,Bool.false_or]
    have:a+b+1+(2*q*j+c)=(a+b+1+c)+2*(q*j):=by ring
    rw [this,Nat.add_mul_mod_self_left]
  have hk2_zero:∀ k:ℕ,
    (∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*(6*(k:ZMod P)^2) else 0)=0:=fun k=>by
   have h1:(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*(6*(k:ZMod P)^2) else 0) =
     (∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+k)%2==0) then
       χ.toFun ((coneNormZ r a b k:ℤ):ZMod q) else 0)*(6*(k:ZMod P)^2):=by
    simp_rw [sum_mul]
    refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>?_
    split_ifs
    · rw [d26 ht']
    · ring
   rw [h1,d2 hqodd hP2 χ isTwo r k hr0 hrq,zero_mul]
  have hterm_k:∀ k:ℕ,
    (∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*(d79 t' M a b k:ZMod P) else 0) =
    (∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ r a b k:ℤ):ZMod q) *
       (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
     else 0) +
    (t':ZMod P)^2*(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ r a b k:ℤ):ZMod q) *
       (2*(6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
     else 0) -
    12*(t':ZMod P)*(k:ZMod P)*(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ r a b k:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
     else 0):=fun k=>by
   have h0:=hk2_zero k
   have hsp:(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*(d79 t' M a b k:ZMod P) else 0) =
     (∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+k)%2==0) then
       χ.toFun ((coneNormZ r a b k:ℤ):ZMod q) *
        (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
        (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
      else 0) +
     (t':ZMod P)^2*(∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+k)%2==0) then
       χ.toFun ((coneNormZ r a b k:ℤ):ZMod q) *
        (2*(6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
      else 0) -
     12*(t':ZMod P)*(k:ZMod P)*(∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+k)%2==0) then
       χ.toFun ((coneNormZ r a b k:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
      else 0) +
     (∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+k)%2==0) then
       χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*(6*(k:ZMod P)^2) else 0):=by
    simp_rw [mul_sum]
    rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun a _=>?_
    rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun b _=>?_
    split_ifs
    · rw [d26 ht'];simp only [d79];push_cast;ring
    · ring
   rw [hsp,h0,add_zero]
  have hswap3:∀ (K:ℕ) (f:ℕ->ℕ->ℕ->ZMod P),
    (∑ c∈Finset.range K,∑ a∈Finset.range M,∑ b∈Finset.range M,f a b c) =
    ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range K,f a b c:=fun K f=>by
   rw [sum_comm]
   exact sum_congr rfl fun a _=>sum_comm
  have hfull_j:∀ j:ℕ,
    (∑ c∈Finset.range M,∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+(M*j+c))%2==0) then
      χ.toFun ((coneNormZ t' a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)*(d79 t' M a b ((M*j+c:ℕ):ℤ):ZMod P)
     else 0) =
    sumW0f-12*(t':ZMod P)*d118 χ isTwo r:=fun j=>by
   simp_rw [hterm_k,sum_sub_distrib,sum_add_distrib,← mul_sum]
   have hcn_j:∀ c a b:ℕ,((coneNormZ r a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)=((coneNormZ r a b c:ℤ):ZMod q):=fun c a b=>by
    simp only [coneNormZ];push_cast
    have hMq:(M:ZMod q)=0:=by dsimp only [M];cases isTwo <;> simp
    rw [hMq,zero_mul,zero_add]
   have hp1:(∑ c∈Finset.range M,∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+(M*j+c))%2==0) then
      χ.toFun ((coneNormZ r a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q) *
       (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
     else 0)=sumW0f:=by
    rw [hswap3];refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>?_
    rw [hpar_shift,hcn_j]
   have hp2:(∑ c∈Finset.range M,∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+(M*j+c))%2==0) then
      χ.toFun ((coneNormZ r a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q) *
       (2*(6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
     else 0)=0:=by
    rw [hswap3]
    have h2out:(∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,
      if (!isTwo||(a+b+1+(M*j+c))%2==0) then
       χ.toFun ((coneNormZ r a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q) *
        (2*(6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
      else 0) =
      2*∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
         (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2)
       else 0:=by
     simp_rw [mul_sum]
     refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>?_
     rw [hpar_shift,hcn_j];split_ifs <;> ring
    rw [h2out,d20 hqodd hP2 χ isTwo r,mul_zero]
   have hp3:(∑ c∈Finset.range M,12*(t':ZMod P)*((M*j+c:ℕ):ZMod P) *
     ∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+(M*j+c))%2==0) then
       χ.toFun ((coneNormZ r a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
      else 0)=12*(t':ZMod P)*d118 χ isTwo r:=by
    have hsp:∀ c:ℕ,
      12*(t':ZMod P)*((M*j+c:ℕ):ZMod P) *
       (∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+(M*j+c))%2==0) then
         χ.toFun ((coneNormZ r a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
      12*(t':ZMod P)*((M*j:ℕ):ZMod P) *
       (∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) +
      12*(t':ZMod P) *
       (∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0):=fun c=>by
     have h1:(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+(M*j+c))%2==0) then
        χ.toFun ((coneNormZ r a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
       ∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0 :=
      sum_congr rfl fun a _=>sum_congr rfl fun b _=>by rw [hpar_shift,hcn_j]
     rw [h1]
     have h2:(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0) =
       (c:ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0:=by
      simp_rw [mul_sum];refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>by split_ifs <;> ring
     rw [h2];push_cast;ring
    simp_rw [hsp,sum_add_distrib,← mul_sum]
    rw [hswap3,d19 hqodd hP2 χ isTwo r,mul_zero,zero_add,hswap3]
    rfl
   rw [hp1,hp2,mul_zero,add_zero,hp3]
  have htail:(∑ c∈Finset.range R,∑ a∈Finset.range M,∑ b∈Finset.range M,
    if (!isTwo||(a+b+1+(M*Q+c))%2==0) then
     χ.toFun ((coneNormZ t' a b ((M*Q+c:ℕ):ℤ):ℤ):ZMod q)*(d79 t' M a b ((M*Q+c:ℕ):ℤ):ZMod P)
    else 0) =
    sumW0t+(t':ZMod P)^2*sumW2t-12*(t':ZMod P)*((2*(t':ZMod P)-(R:ZMod P))*d119 χ isTwo r+sumU1t):=by
   simp_rw [hterm_k,sum_sub_distrib,sum_add_distrib,← mul_sum]
   have hcn_Q:∀ c a b:ℕ,((coneNormZ r a b ((M*Q+c:ℕ):ℤ):ℤ):ZMod q)=((coneNormZ r a b c:ℤ):ZMod q):=fun c a b=>by
    simp only [coneNormZ];push_cast
    have hMq:(M:ZMod q)=0:=by dsimp only [M];cases isTwo <;> simp
    rw [hMq,zero_mul,zero_add]
   have hMQ:((M*Q:ℕ):ZMod P)=2*(t':ZMod P)-(R:ZMod P):=by
    have h:=congrArg (Nat.cast:ℕ->ZMod P) hdiv;push_cast at h ⊢;linear_combination h.symm
   congr 1
   ·
    congr 1
    · rw [hswap3];refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>by rw [hpar_shift,hcn_Q]
    · congr 1;rw [hswap3];refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>by rw [hpar_shift,hcn_Q]
   ·
    have hsp:∀ c:ℕ,
      12*(t':ZMod P)*((M*Q+c:ℕ):ZMod P) *
       (∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+(M*Q+c))%2==0) then
         χ.toFun ((coneNormZ r a b ((M*Q+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
      12*(t':ZMod P)*(2*(t':ZMod P)-(R:ZMod P)) *
       (∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) +
      12*(t':ZMod P) *
       (∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0):=fun c=>by
     have h1:(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+(M*Q+c))%2==0) then
        χ.toFun ((coneNormZ r a b ((M*Q+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
       ∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0 :=
      sum_congr rfl fun a _=>sum_congr rfl fun b _=>by rw [hpar_shift,hcn_Q]
     rw [h1]
     have h2:(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0) =
       (c:ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0:=by
      simp_rw [mul_sum];refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>by split_ifs <;> ring
     rw [h2,cast_add,hMQ];ring
    simp_rw [hsp,sum_add_distrib,← mul_sum,hswap3]
    dsimp only [d119,sumU1t];ring
  simp_rw [hfull_j]
  rw [sum_const,card_range,nsmul_eq_mul,hQ_eq t' ht',htail]
  dsimp only [A0,A1,A2];ring
 let E:ZMod P:=-(6:ZMod P)*(R:ZMod P)*(M:ZMod P)⁻¹*d118 χ isTwo r +
   6*sumU1t-6*(R:ZMod P)*d119 χ isTwo r+6*(M:ZMod P)^2*d120 χ isTwo r
 have hlaurent:∀ t':ℕ,0 < t'->t'%q=r->(t':ZMod P)≠0 →
   d74 χ isTwo t'=d122 χ isTwo r+d121 χ isTwo r*(t':ZMod P)+E*(t':ZMod P)⁻¹:=fun t' ht'0 ht' ht'P=>by
  have h6ne:=d43 hP3
  have h2tM:((2*t'*M:ℕ):ZMod P)≠0:=by push_cast;exact mul_ne_zero (mul_ne_zero h2ne ht'P) hMP
  have hid:∀ a b k:ℕ,
    (d79 t' M a b k:ZMod P) =
    3*((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))) +
    6*(t':ZMod P)⁻¹*(((a:ZMod P)+1-(b:ZMod P))*(k:ZMod P)) -
    3*(t':ZMod P)⁻¹^2*(k:ZMod P)^2 +
    6*(M:ZMod P)^2*(2*(t':ZMod P)^2+1) *
     (((((2*t'*(a+1)-k:ℤ):ZMod P)/((2*t'*M:ℕ):ZMod P))^2 -
      (((2*t'*(a+1)-k:ℤ):ZMod P)/((2*t'*M:ℕ):ZMod P))+(6:ZMod P)⁻¹) +
     ((((2*t'*b+k:ℕ):ZMod P)/((2*t'*M:ℕ):ZMod P))^2 -
      (((2*t'*b+k:ℕ):ZMod P)/((2*t'*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)):=fun a b k=>by
   simp only [d79];push_cast
   field_simp [h2ne,h6ne,ht'P,hMP]
   ring
  have hsm:d74 χ isTwo t' =
    ∑ k∈Finset.range (2*t'),∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*(d79 t' M a b k:ZMod P) else 0:=rfl
  rw [hsm]
  simp_rw [hid]
  have hsp4:(∑ k∈Finset.range (2*t'),∑ a∈Finset.range M,∑ b∈Finset.range M,
    if (!isTwo||(a+b+1+k)%2==0) then
     χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q) *
      (3*((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))) +
      6*(t':ZMod P)⁻¹*(((a:ZMod P)+1-(b:ZMod P))*(k:ZMod P)) -
      3*(t':ZMod P)⁻¹^2*(k:ZMod P)^2 +
      6*(M:ZMod P)^2*(2*(t':ZMod P)^2+1) *
       (((((2*t'*(a+1)-k:ℤ):ZMod P)/((2*t'*M:ℕ):ZMod P))^2 -
        (((2*t'*(a+1)-k:ℤ):ZMod P)/((2*t'*M:ℕ):ZMod P))+(6:ZMod P)⁻¹) +
        ((((2*t'*b+k:ℕ):ZMod P)/((2*t'*M:ℕ):ZMod P))^2 -
        (((2*t'*b+k:ℕ):ZMod P)/((2*t'*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)))
    else 0) =
    3*(∑ k∈Finset.range (2*t'),∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q) *
       ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))) else 0) +
    6*(t':ZMod P)⁻¹*(∑ k∈Finset.range (2*t'),(k:ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) -
    3*(t':ZMod P)⁻¹^2*(∑ k∈Finset.range (2*t'),(k:ZMod P)^2*∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q) else 0) +
    6*(M:ZMod P)^2*(2*(t':ZMod P)^2+1) *
     (∑ k∈Finset.range (2*t'),∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+k)%2==0) then
       χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q) *
        (((((2*t'*(a+1)-k:ℤ):ZMod P)/((2*t'*M:ℕ):ZMod P))^2 -
         (((2*t'*(a+1)-k:ℤ):ZMod P)/((2*t'*M:ℕ):ZMod P))+(6:ZMod P)⁻¹) +
        ((((2*t'*b+k:ℕ):ZMod P)/((2*t'*M:ℕ):ZMod P))^2 -
         (((2*t'*b+k:ℕ):ZMod P)/((2*t'*M:ℕ):ZMod P))+(6:ZMod P)⁻¹))
      else 0):=by
   simp_rw [mul_sum]
   rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
   refine sum_congr rfl fun k _=>?_
   rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
   refine sum_congr rfl fun a _=>?_
   rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
   refine sum_congr rfl fun b _=>?_
   split_ifs <;> ring
  rw [hsp4,d59 hqodd hP3 χ isTwo r t' ht'0 ht' hqP ht'P]
  have hp3:(∑ k∈Finset.range (2*t'),(k:ZMod P)^2*∑ a∈Finset.range M,∑ b∈Finset.range M,
    if (!isTwo||(a+b+1+k)%2==0) then χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q) else 0)=0:=by
   refine sum_eq_zero fun k _=>?_
   have h0:(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q) else 0)=0:=by
    have h1:∀ a b:ℕ,((coneNormZ t' a b k:ℤ):ZMod q)=((coneNormZ r a b k:ℤ):ZMod q):=fun a b =>
     d26 ht'
    simp_rw [h1]
    exact d2 hqodd hP2 χ isTwo r k hr0 hrq
   rw [h0,mul_zero]
  set Q:=(2*t')/M
  have hdiv:2*t'=M*Q+R:=h2t_divmod t' ht'
  have hswap3:∀ (K:ℕ) (f:ℕ->ℕ->ℕ->ZMod P),
    (∑ c∈Finset.range K,∑ a∈Finset.range M,∑ b∈Finset.range M,f a b c) =
    ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range K,f a b c:=fun K f=>by
   rw [sum_comm];exact sum_congr rfl fun a _=>sum_comm
  have hcn_sh:∀ j a b c:ℕ,((coneNormZ t' a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)=((coneNormZ r a b c:ℤ):ZMod q):=fun j a b c=>by
   have htq:(t':ZMod q)=(r:ZMod q):=by rw [← ht',natCast_mod]
   have hMq:(M:ZMod q)=0:=by dsimp only [M];cases isTwo <;> simp
   simp only [coneNormZ];push_cast;rw [htq,hMq,zero_mul,zero_add]
  have hpar_sh:∀ j a b c:ℕ,(!isTwo||(a+b+1+(M*j+c))%2==0)=(!isTwo||(a+b+1+c)%2==0):=fun j a b c=>by
   cases isTwo
   · simp
   ·
    simp only [M,↓reduceIte,Bool.not_true,Bool.false_or]
    have:a+b+1+(2*q*j+c)=(a+b+1+c)+2*(q*j):=by ring
    rw [this,Nat.add_mul_mod_self_left]
  have hp1:(∑ k∈Finset.range (2*t'),∑ a∈Finset.range M,∑ b∈Finset.range M,
    if (!isTwo||(a+b+1+k)%2==0) then
     χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q) *
      ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))) else 0) =
    (Q:ZMod P)*sumDf χ isTwo r+sumDt χ isTwo r:=by
   rw [hdiv,d29]
   have hj:∀ j:ℕ,(∑ c∈Finset.range M,∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+(M*j+c))%2==0) then
      χ.toFun ((coneNormZ t' a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q) *
       ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))) else 0) =
     sumDf χ isTwo r:=fun j=>by
    rw [hswap3];refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>by rw [hpar_sh,hcn_sh]
   have htl:(∑ c∈Finset.range R,∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+(M*Q+c))%2==0) then
      χ.toFun ((coneNormZ t' a b ((M*Q+c:ℕ):ℤ):ℤ):ZMod q) *
       ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))) else 0) =
     sumDt χ isTwo r:=by
    rw [hswap3];refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>by rw [hpar_sh,hcn_sh]
   simp_rw [hj,sum_const,card_range,nsmul_eq_mul,htl]
  have hp2:(∑ k∈Finset.range (2*t'),(k:ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
    if (!isTwo||(a+b+1+k)%2==0) then
     χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
    (Q:ZMod P)*d118 χ isTwo r+(2*(t':ZMod P)-(R:ZMod P))*d119 χ isTwo r+sumU1t:=by
   rw [hdiv,d29]
   have hMQ:((M*Q:ℕ):ZMod P)=2*(t':ZMod P)-(R:ZMod P):=by
    have h:=congrArg (Nat.cast:ℕ->ZMod P) hdiv;push_cast at h ⊢;linear_combination h.symm
   have hj:∀ j:ℕ,(∑ c∈Finset.range M,((M*j+c:ℕ):ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+(M*j+c))%2==0) then
      χ.toFun ((coneNormZ t' a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
     d118 χ isTwo r:=fun j=>by
    have hsp:∀ c:ℕ,((M*j+c:ℕ):ZMod P)*(∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+(M*j+c))%2==0) then
       χ.toFun ((coneNormZ t' a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
      ((M*j:ℕ):ZMod P)*(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) +
      (∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0):=fun c=>by
     have h1:(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+(M*j+c))%2==0) then
        χ.toFun ((coneNormZ t' a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
       ∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0 :=
      sum_congr rfl fun a _=>sum_congr rfl fun b _=>by rw [hpar_sh,hcn_sh]
     rw [h1]
     have h2:(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0) =
       (c:ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0:=by
      simp_rw [mul_sum];refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>by split_ifs <;> ring
     rw [h2];push_cast;ring
    simp_rw [hsp,sum_add_distrib,← mul_sum]
    rw [hswap3,d19 hqodd hP2 χ isTwo r,mul_zero,zero_add,hswap3];rfl
   have htl:(∑ c∈Finset.range R,((M*Q+c:ℕ):ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+(M*Q+c))%2==0) then
      χ.toFun ((coneNormZ t' a b ((M*Q+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
     (2*(t':ZMod P)-(R:ZMod P))*d119 χ isTwo r+sumU1t:=by
    have hsp:∀ c:ℕ,((M*Q+c:ℕ):ZMod P)*(∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+(M*Q+c))%2==0) then
       χ.toFun ((coneNormZ t' a b ((M*Q+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
      (2*(t':ZMod P)-(R:ZMod P))*(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) +
      (∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0):=fun c=>by
     have h1:(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+(M*Q+c))%2==0) then
        χ.toFun ((coneNormZ t' a b ((M*Q+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
       ∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0 :=
      sum_congr rfl fun a _=>sum_congr rfl fun b _=>by rw [hpar_sh,hcn_sh]
     rw [h1]
     have h2:(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0) =
       (c:ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0:=by
      simp_rw [mul_sum];refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>by split_ifs <;> ring
     rw [h2,cast_add,hMQ];ring
    simp_rw [hsp,sum_add_distrib,← mul_sum]
    rw [hswap3,hswap3];rfl
   simp_rw [hj,sum_const,card_range,nsmul_eq_mul,htl];ring
  rw [hp1,hp2,hp3,mul_zero,sub_zero,hQ_eq t' ht']
  have hMdef:(if isTwo then 2*q else q)=M:=rfl
  have hRdef:(if isTwo then 2*r else (2*r)%q)=R:=rfl
  simp only [d122,d121,E,hMdef,hRdef]
  field_simp [ht'P,hMP]
  ring
 let poly:Polynomial (ZMod P) :=
  Polynomial.C (-E)+Polynomial.C (A0-d122 χ isTwo r)*Polynomial.X +
  Polynomial.C (A1-d121 χ isTwo r)*Polynomial.X^2+Polynomial.C A2*Polynomial.X^3
 have hpoly_zero:poly=0:=by
  by_contra hne
  have hdeg:poly.natDegree ≤ 3:=by
   refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
   ·
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    ·
     refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
     · simp [Polynomial.natDegree_C]
     · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
   · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hcop:Nat.Coprime q P:=(Nat.coprime_primes hq hP).mpr hqneP
  have hroots:∀ T:ZMod P,T≠0->T∈poly.roots.toFinset:=fun T hT=>by
   rw [Multiset.mem_toFinset,Polynomial.mem_roots hne,Polynomial.IsRoot.def]
   let e:=ZMod.chineseRemainder hcop
   let x:=e.symm ((r:ZMod q),T)
   let t':=x.val
   have ht'_modq:t'%q=r:=by
    have h1:(t':ZMod q)=(r:ZMod q):=by
     have:=congrArg Prod.fst (e.apply_symm_apply ((r:ZMod q),T))
     simpa [e,x,t',ZMod.chineseRemainder] using this
    have:=congrArg ZMod.val h1
    rw [val_natCast,val_natCast_of_lt hrq] at this
    exact this
   have ht'_pos:0 < t':=by
    by_contra h0
    have:t'=0:=by omega
    rw [this,Nat.zero_mod] at ht'_modq;omega
   have ht'_modP:(t':ZMod P)=T:=by
    have:=congrArg Prod.snd (e.apply_symm_apply ((r:ZMod q),T))
    simpa [e,x,t',ZMod.chineseRemainder] using this
   have h1:=hpoly t' ht'_modq
   have h2:=hlaurent t' ht'_pos ht'_modq (by rw [ht'_modP];exact hT)
   have heq:=h1.symm.trans h2
   rw [ht'_modP] at heq
   have hmul:=congrArg (fun u=>T*u) heq
   have hTinv2:T*T⁻¹=1:=mul_inv_cancel₀ hT
   have hpoly_eval:poly.eval T =
     -E+(A0-d122 χ isTwo r)*T+(A1-d121 χ isTwo r)*T^2+A2*T^3:=by
    simp [poly]
   rw [hpoly_eval]
   linear_combination hmul+E*hTinv2
  have hsub:(Finset.univ.erase (0:ZMod P)) ⊆ poly.roots.toFinset:=fun T hT =>
   hroots T (Finset.mem_erase.mp hT).1
  have hcard_le:(Finset.univ.erase (0:ZMod P)).card ≤ poly.roots.toFinset.card :=
   Finset.card_le_card hsub
  have hcard_lhs:(Finset.univ.erase (0:ZMod P)).card=P-1:=by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card]
  have hcard_rhs:poly.roots.toFinset.card ≤ 3 :=
   le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' poly) hdeg)
  omega
 have hA2:A2=0:=by
  have:=congrArg (fun p=>p.coeff 3) hpoly_zero
  simp only [poly,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,
   Polynomial.coeff_C,Polynomial.coeff_zero] at this
  simpa using this
 have hA1:A1=d121 χ isTwo r:=by
  have:=congrArg (fun p=>p.coeff 2) hpoly_zero
  simp only [poly,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,
   Polynomial.coeff_C,Polynomial.coeff_zero] at this
  exact sub_eq_zero.mp (by simpa using this)
 have hA0:A0=d122 χ isTwo r:=by
  have:=congrArg (fun p=>p.coeff 1) hpoly_zero
  simp only [poly,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,
   Polynomial.coeff_C,Polynomial.coeff_zero] at this
  exact sub_eq_zero.mp (by simpa using this)
 rw [hpoly t htr,hA0,hA1,hA2,zero_mul,add_zero]
private lemma d50 {R:Type*} [Ring R] {a b:ℕ} (h:b ≤ a) :
  ((a-b:ℕ):R)=(a:R)-(b:R):=by
 have hc:=congrArg (Nat.cast:ℕ->R) (sub_add_cancel h)
 push_cast at hc
 exact eq_sub_of_add_eq hc
theorem d16 {q d P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hd:2 ≤ d) (hP5:5 ≤ P) (hqneP:q≠P)
  (expTable:ℕ->ℕ)
  (h1:expTable 1%d=0)
  (hmul:∀ a b:ZMod q,a≠0->b≠0->expTable (a*b).val%d=(expTable a.val+expTable b.val)%d)
  (z:ZMod P) (hcycl:Polynomial.aeval z (cyclotomic d ℤ)=0)
  (χ:d115 q P) (hχ_eq:∀ a:ZMod q,χ.toFun a=if a=0 then 0 else z^(expTable a.val))
  (hsum_a : ∑ a∈Finset.range q,(a:ZMod P)*χ.toFun (a:ZMod q)=0)
  (t n:ℕ) (ht0:0 < t) (hnP:(n:ZMod P)≠0)
  (chiK_val:ℕ->ℤ)
  (hident :
   let χC:=d78 q d hd expTable h1 hmul
   χC 2*((-(1/(q:ℂ))*∑ a∈Finset.range q,(a:ℂ)*χC a) *
   (-(1/((q*(8*n):ℕ):ℂ)) *
     ∑ b∈Finset.range (q*(8*n)),(b:ℂ)*(χC b*(chiK_val b:ℂ)))) =
   χC 2*(∑ k:Fin (2*t),∑ a∈Finset.range q,∑ b∈Finset.range q,
    χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
     (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
     let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
     (((x₁-1/2)*(x₂-1/2) +
      ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))) +
   (∑ k:Fin (2*t),∑ a∈Finset.range (2*q),∑ b∈Finset.range (2*q),
    if (a+b+1+k.val)%2=0 then
     χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
      (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
      let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
      (((x₁-1/2)*(x₂-1/2) +
       ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))
    else 0)) :
  4*χ.toFun 2*d74 χ false t+d74 χ true t=0:=by
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have hqpos:0 < q:=hq.pos
 have h2qpos:0 < 2*q:=by omega
 have hqP:(q:ZMod P)≠0:=by
  intro h
  have hdvd:P ∣ q:=(natCast_eq_zero_iff q P).mp h
  rcases hq.eq_one_or_self_of_dvd P hdvd with h1' | heq
  · have:=hP.two_le;omega
  · exact hqneP heq.symm
 have h2P:(2:ZMod P)≠0:=d42 (by omega)
 have h8P:(8:ZMod P)≠0:=by rw [show (8:ZMod P)=2*2*2 by ring];exact mul_ne_zero (mul_ne_zero h2P h2P) h2P
 set χC:=d78 q d hd expTable h1 hmul
 set ζ:ℂ:=Complex.exp (2*Real.pi*Complex.I/(d:ℂ))
 have hqC:(q:ℂ)≠0:=cast_ne_zero.mpr hqpos.ne'
 have hqnC:((q*(8*n):ℕ):ℂ)≠0:=by
  have hn0:n≠0:=fun h0=>by subst h0;simp at hnP
  exact cast_ne_zero.mpr (mul_ne_zero hqpos.ne' (mul_ne_zero (by decide) hn0))
 let polyL:Polynomial ℤ :=
  Polynomial.C (48*(q:ℤ)^2)*d114 q expTable (2:ZMod q) *
   (∑ a∈Finset.range q,Polynomial.C (a:ℤ)*d114 q expTable (a:ZMod q)) *
   (∑ b∈Finset.range (q*(8*n)),Polynomial.C ((b:ℤ)*chiK_val b)*d114 q expTable (b:ZMod q))
 let polyR1:Polynomial ℤ :=
  ∑ k∈Finset.range (2*t),∑ a∈Finset.range q,∑ b∈Finset.range q,
   d114 q expTable ((coneNormZ t a b k:ℤ):ZMod q)*Polynomial.C (d79 t q a b k)
 let polyR2:Polynomial ℤ :=
  ∑ k∈Finset.range (2*t),∑ a∈Finset.range (2*q),∑ b∈Finset.range (2*q),
   if (a+b+1+k)%2=0 then
    d114 q expTable ((coneNormZ t a b k:ℤ):ZMod q)*Polynomial.C (d79 t ((2*q:ℕ):ℤ) a b k)
   else 0
 let polyR:Polynomial ℤ :=
  Polynomial.C ((q:ℤ)*((q*(8*n):ℕ):ℤ)) *
   (Polynomial.C 4*d114 q expTable (2:ZMod q)*polyR1+polyR2)
 have heval_C:Polynomial.aeval ζ (polyL-polyR)=0:=by
  rw [map_sub,sub_eq_zero]
  have hmul_ident:=congrArg (fun x:ℂ=>((48*(q:ℤ)^2:ℤ):ℂ)*((q:ℂ)*((q*(8*n):ℕ):ℂ))*x) hident
  have hL_eval:Polynomial.aeval ζ polyL =
    ((48*(q:ℤ)^2:ℤ):ℂ)*((q:ℂ)*((q*(8*n):ℕ):ℂ)) *
     (χC 2*((-(1/(q:ℂ))*∑ a∈Finset.range q,(a:ℂ)*χC a) *
     (-(1/((q*(8*n):ℕ):ℂ)) *
       ∑ b∈Finset.range (q*(8*n)),(b:ℂ)*(χC b*(chiK_val b:ℂ))))):=by
   simp only [polyL,ζ,map_mul,map_sum,Polynomial.aeval_C,map_intCast,map_natCast,map_pow,map_ofNat,
    d14 hd expTable h1 hmul,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,eq_intCast]
   have hsum_b:(∑ b∈Finset.range (q*(8*n)),(b:ℂ)*(chiK_val b:ℂ)*χC b) =
     ∑ b∈Finset.range (q*(8*n)),(b:ℂ)*(χC b*(chiK_val b:ℂ)) :=
    sum_congr rfl fun b _=>by ring
   rw [hsum_b]
   field_simp [hqC,hqnC]
   ring
  have hR1_eval:Polynomial.aeval ζ polyR1 =
    (12*(q:ℂ)^2)*∑ k:Fin (2*t),∑ a∈Finset.range q,∑ b∈Finset.range q,
     χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
      (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
      let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
      (((x₁-1/2)*(x₂-1/2) +
       ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ)):=by
   simp only [polyR1,ζ,map_sum,map_mul,map_intCast,
    d14 hd expTable h1 hmul,eq_intCast]
   rw [← Fin.sum_univ_eq_sum_range _ (2*t),mul_sum]
   refine sum_congr rfl fun k _=>?_
   rw [mul_sum];refine sum_congr rfl fun a _=>?_
   rw [mul_sum];refine sum_congr rfl fun b _=>?_
   have hterm:=congrArg (Complex.ofReal) (d0 t q a b k ht0 hqpos)
   simp only [ofReal_intCast,ofReal_mul,ofReal_pow,ofReal_natCast,
    Complex.ofReal_ofNat] at hterm
   rw [hterm];ring
  have hR2_eval:Polynomial.aeval ζ polyR2 =
    (48*(q:ℂ)^2)*∑ k:Fin (2*t),∑ a∈Finset.range (2*q),∑ b∈Finset.range (2*q),
     if (a+b+1+k.val)%2=0 then
      χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
       (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
       let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
       (((x₁-1/2)*(x₂-1/2) +
        ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))
     else 0:=by
   simp only [polyR2,map_sum]
   rw [← Fin.sum_univ_eq_sum_range _ (2*t),mul_sum]
   refine sum_congr rfl fun k _=>?_
   rw [mul_sum];refine sum_congr rfl fun a _=>?_
   rw [mul_sum];refine sum_congr rfl fun b _=>?_
   split_ifs
   ·
    simp only [ζ,map_mul,map_intCast,d14 hd expTable h1 hmul,eq_intCast]
    have hterm:=congrArg (Complex.ofReal) (d0 t (2*q) a b k ht0 h2qpos)
    simp only [ofReal_intCast,ofReal_mul,ofReal_pow,ofReal_natCast,
     Complex.ofReal_ofNat] at hterm
    rw [hterm];push_cast;ring
   · simp
  have hR_eval:Polynomial.aeval ζ polyR =
    ((48*(q:ℤ)^2:ℤ):ℂ)*((q:ℂ)*((q*(8*n):ℕ):ℂ)) *
     (χC 2*(∑ k:Fin (2*t),∑ a∈Finset.range q,∑ b∈Finset.range q,
      χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
       (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
       let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
       (((x₁-1/2)*(x₂-1/2) +
        ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))) +
     (∑ k:Fin (2*t),∑ a∈Finset.range (2*q),∑ b∈Finset.range (2*q),
      if (a+b+1+k.val)%2=0 then
       χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
        (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
        let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
        (((x₁-1/2)*(x₂-1/2) +
         ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))
      else 0)):=by
   simp only [polyR,map_mul,map_add,Polynomial.aeval_C,map_intCast,map_natCast,map_ofNat,
    hR1_eval,hR2_eval,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,eq_intCast]
   rw [show Polynomial.aeval ζ (d114 q expTable 2)=χC 2 from d14 hd expTable h1 hmul 2]
   push_cast;ring
  rw [hL_eval,hR_eval]
  exact hmul_ident
 have hmodP:=d1 hd z hcycl (polyL-polyR) heval_C
 rw [map_sub,sub_eq_zero] at hmodP
 have hL_modP:Polynomial.aeval z polyL=0:=by
  simp only [polyL,map_mul,map_sum,Polynomial.aeval_C,map_intCast,map_natCast,map_pow,map_ofNat,
   d21 expTable z,Int.cast_natCast,eq_intCast]
  have hsum_eq:(∑ a∈Finset.range q,(a:ZMod P)*(if (a:ZMod q)=0 then 0 else z^expTable (a:ZMod q).val)) =
    ∑ a∈Finset.range q,(a:ZMod P)*χ.toFun (a:ZMod q) :=
   sum_congr rfl fun a _=>by rw [hχ_eq]
  rw [hsum_eq,hsum_a,mul_zero,zero_mul]
 have hR1_modP:Polynomial.aeval z polyR1=d74 χ false t:=by
  simp only [polyR1,d74,false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,
   map_sum,map_mul,Polynomial.aeval_C,map_intCast,d21 expTable z,eq_intCast]
  refine sum_congr rfl fun k _=>sum_congr rfl fun a _=>sum_congr rfl fun b _=>?_
  rw [hχ_eq]
 have hR2_modP:Polynomial.aeval z polyR2=d74 χ true t:=by
  simp only [polyR2,d74,↓reduceIte,Bool.not_true,Bool.false_or,map_sum]
  refine sum_congr rfl fun k _=>sum_congr rfl fun a _=>sum_congr rfl fun b _=>?_
  by_cases hpar:(a+b+1+k)%2=0
  ·
   simp only [hpar,↓reduceIte,beq_self_eq_true,map_mul,Polynomial.aeval_C,map_intCast,
    d21 expTable z,eq_intCast]
   rw [hχ_eq]
  ·
   have hbeq:((a+b+1+k)%2==0)=false:=beq_false_of_ne hpar
   simp [hpar,hbeq]
 have hR_modP:Polynomial.aeval z polyR =
   ((q:ZMod P)*((q*(8*n):ℕ):ZMod P)) *
    (4*χ.toFun 2*d74 χ false t+d74 χ true t):=by
  simp only [polyR,map_mul,map_add,map_intCast,map_natCast,map_ofNat,
   d21 expTable z,hR1_modP,hR2_modP]
  rw [← hχ_eq 2]
 rw [hL_modP,hR_modP] at hmodP
 have hfac_ne:(q:ZMod P)*((q*(8*n):ℕ):ZMod P)≠0:=by
  push_cast;exact mul_ne_zero hqP (mul_ne_zero hqP (mul_ne_zero h8P hnP))
 exact (mul_eq_zero.mp hmodP.symm).resolve_left hfac_ne
lemma d51 {q P:ℕ} [Fact q.Prime] (hqodd:Odd q) (χ:d115 q P) (isTwo:Bool) (r:ℕ) :
  sumDf χ isTwo r =
   let M:=if isTwo then 2*q else q
   ∑ a∈Finset.range M,∑ b∈Finset.range M,
    (-quadF χ (r:ZMod q) ((a+b+1:ℕ):ZMod q)) *
     ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))):=by
 dsimp only [sumDf]
 set M:=if isTwo then 2*q else q
 refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>?_
 have hpull:(∑ c∈Finset.range M,
   if (!isTwo||(a+b+1+c)%2==0) then
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)))
   else 0) =
   (∑ c∈Finset.range M,
    if (!isTwo||(a+b+1+c)%2==0) then χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) else 0) *
    ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))):=by
  rw [sum_mul];refine sum_congr rfl fun c _=>by split_ifs <;> ring
 rw [hpull,d23 hqodd χ isTwo r a b]
lemma d10 {q P:ℕ} [Fact q.Prime] (hqodd:Odd q) (χ:d115 q P) (r:ℕ) :
  sumDf χ true r=4*sumDf χ false r:=by
 rw [d51 hqodd χ true r,d51 hqodd χ false r]
 simp only [↓reduceIte,false_eq_true,cast_mul,cast_ofNat]
 have h2q:2*q=q+q:=by ring
 rw [h2q,sum_range_add]
 have hinner:∀ a:ℕ,
   (∑ b∈Finset.range (q+q),
    (-quadF χ (r:ZMod q) ((a+b+1:ℕ):ZMod q)) *
     ((2*((a:ZMod P)+1)-2*(q:ZMod P))*(2*(b:ZMod P)-2*(q:ZMod P)))) =
   2*∑ b∈Finset.range q,
    (-quadF χ (r:ZMod q) ((a+b+1:ℕ):ZMod q)) *
     ((2*((a:ZMod P)+1)-2*(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P))):=fun a=>by
  rw [sum_range_add,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun b _=>?_
  have hqmod:((a+(q+b)+1:ℕ):ZMod q)=((a+b+1:ℕ):ZMod q):=by
   push_cast;simp
  rw [hqmod];push_cast;ring
 simp_rw [hinner]
 rw [← sum_add_distrib,mul_sum]
 refine sum_congr rfl fun a _=>?_
 rw [← mul_add,mul_sum,← sum_add_distrib,mul_sum]
 refine sum_congr rfl fun b _=>?_
 have hqmod:(((q+a)+b+1:ℕ):ZMod q)=((a+b+1:ℕ):ZMod q):=by
  push_cast;simp
 rw [hqmod];push_cast;ring
lemma d11 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hqodd:Odd q) (hP2:2 < P) (χ:d115 q P) (r:ℕ) :
  d121 χ true r=2*d121 χ false r:=by
 have h2ne:=d42 hP2
 unfold d121 d120
 simp only [↓reduceIte,false_eq_true,one_mul,cast_mul,cast_ofNat]
 rw [d10 hqodd χ r]
 field_simp [h2ne]
 ring
lemma d7 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hqodd:Odd q) (hP3:3 < P) (χ:d115 q P) (r:ℕ) :
  sumDf χ false r =
   ∑ u0∈Finset.range q,
    (-quadF χ (r:ZMod q) (u0:ZMod q)) *
     ((q:ZMod P)*(2*(u0:ZMod P)-(q:ZMod P)) +
     ((q:ZMod P)^2*((q:ZMod P)+1) -
      4*((q:ZMod P)*((q:ZMod P)+1)*(2*(q:ZMod P)+1)*(6:ZMod P)⁻¹)) +
     2*(q:ZMod P)*((q-u0:ℕ):ZMod P)*((u0:ZMod P)+1)):=by
 have hq:q.Prime:=Fact.out
 have hP2:2 < P:=by omega
 have h2ne:=d42 hP2
 have h6ne:=d43 hP3
 rw [d51 hqodd χ false r]
 simp only [false_eq_true,↓reduceIte]
 have hrew:∀ a∈Finset.range q,
   (∑ b∈Finset.range q,
    (-quadF χ (r:ZMod q) ((a+b+1:ℕ):ZMod q)) *
     ((2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)))) =
   ∑ u0∈Finset.range q,
    (-quadF χ (r:ZMod q) (u0:ZMod q)) *
     ((2*((a:ZMod P)+1)-(q:ZMod P)) *
      (2*(((u0+q-(a+1)%q)%q:ℕ):ZMod P)-(q:ZMod P))):=fun a _=>by
  refine sum_bij (fun b _=>(a+b+1)%q)
   (fun b _=>Finset.mem_range.mpr (mod_lt _ hq.pos))
   (fun b₁ hb₁ b₂ hb₂ heq=>by
    have h1:b₁ < q:=Finset.mem_range.mp hb₁
    have h2:b₂ < q:=Finset.mem_range.mp hb₂
    have hq1:((a+b₁+1:ℕ):ZMod q)=((a+b₂+1:ℕ):ZMod q):=by rw [← natCast_mod,← natCast_mod (a+b₂+1),heq]
    have hb:(b₁:ZMod q)=(b₂:ZMod q):=by
     push_cast at hq1;linear_combination hq1
    have:=congrArg ZMod.val hb
    rwa [val_natCast_of_lt h1,val_natCast_of_lt h2] at this)
   (fun u0 hu0=>by
    have hu0lt:=Finset.mem_range.mp hu0
    refine ⟨(u0+q-(a+1)%q)%q,Finset.mem_range.mpr (mod_lt _ hq.pos),?_⟩
    rw [show a+(u0+q-(a+1)%q)%q+1=(a+1)+(u0+q-(a+1)%q)%q by ring]
    exact d45 hq.pos (a+1) u0 hu0lt)
   (fun b hb=>by
    have hblt:=Finset.mem_range.mp hb
    have hq1:((a+b+1:ℕ):ZMod q)=(((a+b+1)%q:ℕ):ZMod q):=by rw [natCast_mod]
    have hb_eq:((a+b+1)%q+q-(a+1)%q)%q=b:=by
     have h1:=d45 hq.pos (a+1) ((a+b+1)%q) (mod_lt _ hq.pos)
     have h2:((a+1+((a+b+1)%q+q-(a+1)%q)%q:ℕ):ZMod q)=((a+b+1:ℕ):ZMod q):=by rw [← natCast_mod,h1,natCast_mod]
     have h3:((((a+b+1)%q+q-(a+1)%q)%q:ℕ):ZMod q)=(b:ZMod q):=by
      push_cast at h2;linear_combination h2
     have:=congrArg ZMod.val h3
     rwa [val_natCast_of_lt (mod_lt _ hq.pos),val_natCast_of_lt hblt] at this
    rw [hq1,hb_eq])
 rw [sum_congr rfl hrew,sum_comm]
 refine sum_congr rfl fun u0 hu0=>?_
 have hu0lt:=Finset.mem_range.mp hu0
 rw [← mul_sum]
 congr 1
 have hbval:∀ a∈Finset.range q,
   (((u0+q-(a+1)%q)%q:ℕ):ZMod P) =
   (u0:ZMod P)-((a:ZMod P)+1)+(if a < u0 then 0 else (q:ZMod P)):=fun a ha=>by
  have halt:=Finset.mem_range.mp ha
  by_cases hlt:a < u0
  ·
   rw [if_pos hlt,add_zero]
   have ha1:a+1 < q:=by omega
   have hmod:(u0+q-(a+1)%q)%q=u0-(a+1):=by
    rw [mod_eq_of_lt ha1,show u0+q-(a+1)=(u0-(a+1))+q by omega,
     add_mod_right,mod_eq_of_lt (by omega)]
   rw [hmod,d50 (by omega:a+1 ≤ u0)];push_cast;ring
  ·
   rw [if_neg hlt]
   by_cases ha1:a+1=q
   ·
    have hmod:(u0+q-(a+1)%q)%q=u0:=by rw [ha1,Nat.mod_self,Nat.sub_zero,add_mod_right,mod_eq_of_lt hu0lt]
    rw [hmod]
    have hqeq:((a:ZMod P)+1)=(q:ZMod P):=by
     have:=congrArg (Nat.cast:ℕ->ZMod P) ha1;push_cast at this;exact this
    rw [hqeq];ring
   ·
    have ha1lt:a+1 < q:=by omega
    have hmod:(u0+q-(a+1)%q)%q=u0+q-(a+1):=by rw [mod_eq_of_lt ha1lt,mod_eq_of_lt (by omega)]
    rw [hmod,d50 (by omega:a+1 ≤ u0+q)];push_cast;ring
 have hsplit:(∑ a∈Finset.range q,
   (2*((a:ZMod P)+1)-(q:ZMod P)) *
    (2*(((u0+q-(a+1)%q)%q:ℕ):ZMod P)-(q:ZMod P))) =
   (∑ a∈Finset.range q,
    ((2*(u0:ZMod P)-(q:ZMod P))*(2*((a:ZMod P)+1)-(q:ZMod P)) +
    2*(q:ZMod P)*((a:ZMod P)+1)-4*((a:ZMod P)+1)^2)) +
   (∑ a∈Finset.range q,
    if a < u0 then 0 else 2*(q:ZMod P)*(2*((a:ZMod P)+1)-(q:ZMod P))):=by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a ha=>?_
  rw [hbval a ha];split_ifs <;> ring
 rw [hsplit]
 have hsum1:(∑ a∈Finset.range q,((a:ZMod P)+1))=(q:ZMod P)*((q:ZMod P)+1)*(2:ZMod P)⁻¹:=by
  rw [sum_add_distrib,d27 hP2,sum_const,card_range,nsmul_eq_mul,mul_one]
  field_simp [h2ne];ring
 have hsum2:(∑ a∈Finset.range q,((a:ZMod P)+1)^2) =
   (q:ZMod P)*((q:ZMod P)+1)*(2*(q:ZMod P)+1)*(6:ZMod P)⁻¹:=by
  have hsq:∀ a:ℕ,((a:ZMod P)+1)^2=(a:ZMod P)^2+2*(a:ZMod P)+1:=fun a=>by ring
  simp_rw [hsq,sum_add_distrib,← mul_sum,d28 hP3,d27 hP2,
   sum_const,card_range,nsmul_eq_mul,mul_one]
  field_simp [h2ne,h6ne];ring
 have hpart1:(∑ a∈Finset.range q,
   ((2*(u0:ZMod P)-(q:ZMod P))*(2*((a:ZMod P)+1)-(q:ZMod P)) +
   2*(q:ZMod P)*((a:ZMod P)+1)-4*((a:ZMod P)+1)^2)) =
   (q:ZMod P)*(2*(u0:ZMod P)-(q:ZMod P)) +
   ((q:ZMod P)^2*((q:ZMod P)+1) -
   4*((q:ZMod P)*((q:ZMod P)+1)*(2*(q:ZMod P)+1)*(6:ZMod P)⁻¹)):=by
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  rw [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,hsum1,hsum2]
  field_simp [h2ne,h6ne];ring
 have hpart2:(∑ a∈Finset.range q,
   if a < u0 then 0 else 2*(q:ZMod P)*(2*((a:ZMod P)+1)-(q:ZMod P))) =
   2*(q:ZMod P)*((q-u0:ℕ):ZMod P)*((u0:ZMod P)+1):=by
  have hsub:(∑ a∈Finset.range q,
    if a < u0 then 0 else 2*(q:ZMod P)*(2*((a:ZMod P)+1)-(q:ZMod P))) =
    (∑ a∈Finset.range q,2*(q:ZMod P)*(2*((a:ZMod P)+1)-(q:ZMod P))) -
    (∑ a∈Finset.range u0,2*(q:ZMod P)*(2*((a:ZMod P)+1)-(q:ZMod P))):=by
   have hqsplit:q=u0+(q-u0):=by omega
   have hL:(∑ a∈Finset.range q,
     if a < u0 then (0:ZMod P) else 2*(q:ZMod P)*(2*((a:ZMod P)+1)-(q:ZMod P))) =
     ∑ a∈Finset.range (q-u0),2*(q:ZMod P)*(2*(((u0+a:ℕ):ZMod P)+1)-(q:ZMod P)):=by
    conv_lhs=>arg 1;rw [hqsplit]
    rw [sum_range_add]
    rw [sum_eq_zero (fun a ha=>if_pos (Finset.mem_range.mp ha)),zero_add]
    exact sum_congr rfl fun a _=>if_neg (by omega)
   have hR:(∑ a∈Finset.range q,2*(q:ZMod P)*(2*((a:ZMod P)+1)-(q:ZMod P))) =
     (∑ a∈Finset.range u0,2*(q:ZMod P)*(2*((a:ZMod P)+1)-(q:ZMod P))) +
     (∑ a∈Finset.range (q-u0),2*(q:ZMod P)*(2*(((u0+a:ℕ):ZMod P)+1)-(q:ZMod P))):=by
    conv_lhs=>arg 1;rw [hqsplit]
    rw [sum_range_add]
   rw [hL,hR];ring
  rw [hsub]
  have hsum1_u0:(∑ a∈Finset.range u0,((a:ZMod P)+1))=(u0:ZMod P)*((u0:ZMod P)+1)*(2:ZMod P)⁻¹:=by
   rw [sum_add_distrib,d27 hP2,sum_const,card_range,nsmul_eq_mul,mul_one]
   field_simp [h2ne];ring
  simp_rw [← mul_sum,sum_sub_distrib,← mul_sum,
   sum_const,card_range,nsmul_eq_mul,hsum1,hsum1_u0]
  rw [d50 hu0lt.le];field_simp [h2ne];ring
 rw [hpart1,hpart2]
lemma d80 {q P:ℕ} [Fact q.Prime] (χ:d115 q P) (r u:ZMod q) :
  quadF χ (-r) u=quadF χ r u:=by
 unfold quadF
 refine (Equiv.sum_comp (Equiv.neg (ZMod q)) (fun v=>χ.toFun (v^2+2*(-r)*u*v-u^2))).symm.trans ?_
 refine sum_congr rfl fun v _=>?_
 congr 1;simp only [Equiv.neg_apply];ring
lemma d46 {q P:ℕ} [Fact q.Prime] [Fact P.Prime] (hqodd:Odd q) (χ:d115 q P) (isTwo:Bool)
  (r:ℕ) (hrq:r < q) :
  d121 χ isTwo (q-r)=d121 χ isTwo r:=by
 have hneg:((q-r:ℕ):ZMod q)=-(r:ZMod q):=by rw [d50 hrq.le,natCast_self,zero_sub]
 have hDf:sumDf χ isTwo (q-r)=sumDf χ isTwo r:=by
  rw [d51 hqodd χ isTwo (q-r),d51 hqodd χ isTwo r]
  simp_rw [hneg,d80]
 have hCB2:d120 χ isTwo (q-r)=d120 χ isTwo r:=by
  unfold d120;simp_rw [hneg,d80]
 unfold d121;rw [hDf,hCB2]
private lemma d3 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hP2:2 < P) (χ:d115 q P) (isTwo:Bool) :
  let M:=if isTwo then 2*q else q
  (∑ y∈Finset.Ico 1 M,
   if (!isTwo||y%2==0) then χ.toFun ((y:ZMod q)^2)*(2*(y:ZMod P)-(M:ZMod P)) else 0)=0:=by
 intro M
 have h2ne:=d42 hP2
 have hneg:(∑ y∈Finset.Ico 1 M,
   if (!isTwo||y%2==0) then χ.toFun ((y:ZMod q)^2)*(2*(y:ZMod P)-(M:ZMod P)) else 0) =
   -(∑ y∈Finset.Ico 1 M,
    if (!isTwo||y%2==0) then χ.toFun ((y:ZMod q)^2)*(2*(y:ZMod P)-(M:ZMod P)) else 0):=by
  rw [← sum_neg_distrib]
  refine sum_bij (fun y _=>M-y)
   (fun y hy=>Finset.mem_Ico.mpr (by have:=Finset.mem_Ico.mp hy;omega))
   (fun y₁ hy₁ y₂ hy₂ h=>by have:=Finset.mem_Ico.mp hy₁;have:=Finset.mem_Ico.mp hy₂;omega)
   (fun y hy=>⟨M-y,Finset.mem_Ico.mpr (by have:=Finset.mem_Ico.mp hy;omega),
    by have:=Finset.mem_Ico.mp hy;omega⟩)
   (fun y hy=>by
    have hyle:y ≤ M:=(Finset.mem_Ico.mp hy).2.le
    have hpar:(!isTwo||y%2==0)=(!isTwo||(M-y)%2==0):=by
     cases isTwo
     · simp
     ·
      simp only [M,↓reduceIte,Bool.not_true,Bool.false_or] at hyle ⊢
      by_cases h:y%2=0 <;> simp [h] <;> omega
    have hsq:((M-y:ℕ):ZMod q)^2=(y:ZMod q)^2:=by
     have hMq:(M:ZMod q)=0:=by dsimp only [M];cases isTwo <;> simp
     rw [d50 hyle,hMq];ring
    have hlin:2*((M-y:ℕ):ZMod P)-(M:ZMod P)=-(2*(y:ZMod P)-(M:ZMod P)):=by rw [d50 hyle];ring
    rw [hpar];split_ifs
    · rw [hsq,hlin];ring
    · simp)
 apply mul_left_cancel₀ h2ne
 linear_combination hneg
set_option maxHeartbeats 600000 in
theorem d47 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hqodd:Odd q) (hP2:2 < P) (hqneP:q≠P) (χ:d115 q P) (isTwo:Bool)
  (r:ℕ) (hr0:0 < r) (hrq:r < q) :
  d122 χ isTwo (q-r)=-d122 χ isTwo r:=by
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have h2ne:=d42 hP2
 have hqP:(q:ZMod P)≠0:=by
  intro h
  have hd:P ∣ q:=(natCast_eq_zero_iff q P).mp h
  rcases hq.eq_one_or_self_of_dvd P hd with h1 | heq
  · have:=hP.two_le;omega
  · exact hqneP heq.symm
 set M:=if isTwo then 2*q else q
 set R:=if isTwo then 2*r else (2*r)%q
 set R':=if isTwo then 2*(q-r) else (2*(q-r))%q
 have hMpos:0 < M:=by cases isTwo <;> [exact hq.pos;exact mul_pos two_pos hq.pos]
 have hMP:(M:ZMod P)≠0:=by
  cases isTwo
  · exact hqP
  · simp only [M,↓reduceIte,cast_mul,cast_ofNat];exact mul_ne_zero h2ne hqP
 have hR_pos:0 < R:=by
  cases isTwo with
  | true=>simp only [R,↓reduceIte];omega
  | false =>
   simp only [R,false_eq_true,↓reduceIte]
   by_contra h0
   have hdvd:q ∣ 2*r:=Nat.dvd_of_mod_eq_zero (by omega)
   rcases hq.dvd_mul.mp hdvd with h2 | hr
   · rcases hqodd with ⟨m,hm⟩;have:=Nat.le_of_dvd (by decide) h2;omega
   · have:=Nat.le_of_dvd hr0 hr;omega
 have hR_lt:R < M:=by
  cases isTwo with
  | true=>simp only [M,R,↓reduceIte];omega
  | false=>simp only [M,R,false_eq_true,↓reduceIte];exact mod_lt _ hq.pos
 have hR'_eq:R'=M-R:=by
  cases isTwo with
  | true=>simp only [M,R,R',↓reduceIte];omega
  | false =>
   simp only [M,R,R',false_eq_true,↓reduceIte]
   have h1:2*(q-r)+2*r=2*q:=by omega
   have h2:(2*(q-r)+2*r)%q=0:=by rw [h1,mul_mod_left]
   rw [add_mod] at h2
   have hlt1:2*(q-r)%q < q:=mod_lt _ hq.pos
   have hlt2:2*r%q < q:=mod_lt _ hq.pos
   have hpos2:0 < 2*r%q:=by simpa [R] using hR_pos
   have hsum:2*(q-r)%q+2*r%q=q:=by
    rcases Nat.dvd_of_mod_eq_zero h2 with ⟨k,hk⟩
    have hk0:k≠0:=by intro hk0;subst hk0;omega
    have hklt:k < 2:=by nlinarith
    have hk1:k=1:=by omega
    subst hk1;omega
   omega
 have hRq:(R:ZMod q)=2*(r:ZMod q):=by
  cases isTwo with
  | true=>simp only [R,↓reduceIte];push_cast;ring
  | false=>simp only [R,false_eq_true,↓reduceIte];rw [natCast_mod];push_cast;ring
 have hMq:(M:ZMod q)=0:=by dsimp only [M];cases isTwo <;> simp
 have hneg_r:((q-r:ℕ):ZMod q)=-(r:ZMod q):=by rw [d50 hrq.le,natCast_self,zero_sub]
 let D (c:ℕ):ZMod P :=
  ∑ a∈Finset.range M,∑ b∈Finset.range M,
   if (!isTwo||(a+b+1+c)%2==0) then
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)))
   else 0
 let U0 (c:ℕ):ZMod P :=
  ∑ a∈Finset.range M,∑ b∈Finset.range M,
   if (!isTwo||(a+b+1+c)%2==0) then
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
   else 0
 have hinv_cn:∀ a b c':ℕ,a < M->b < M->c' < M →
   ((coneNormZ ((q-r:ℕ):ℤ) a b c':ℤ):ZMod q) =
   ((coneNormZ r ((M-1-b:ℕ):ℤ) ((M-1-a:ℕ):ℤ) (((M-c')%M:ℕ):ℤ):ℤ):ZMod q):=fun a b c' halt hblt hc'lt=>by
  set c:=(M-c')%M
  have hc_q:(c:ZMod q)=-(c':ZMod q):=by
   by_cases hc0:c'=0
   · subst hc0;simp [c]
   · rw [show c=M-c' from mod_eq_of_lt (by omega),d50 hc'lt.le,hMq,zero_sub]
  have ha'_q:((M-1-b:ℕ):ZMod q)=-1-(b:ZMod q):=by rw [d50 (by omega:b ≤ M-1),d50 hMpos,hMq];ring
  have hb'_q:((M-1-a:ℕ):ZMod q)=-1-(a:ZMod q):=by rw [d50 (by omega:a ≤ M-1),d50 hMpos,hMq];ring
  simp only [coneNormZ];push_cast;rw [hneg_r,ha'_q,hb'_q,hc_q];ring
 have hinv_par:∀ a b c':ℕ,a < M->b < M->c' < M →
   (!isTwo||(a+b+1+c')%2==0) =
   (!isTwo||(M-1-b+(M-1-a)+1+(M-c')%M)%2==0):=fun a b c' halt hblt hc'lt=>by
  cases isTwo
  · simp
  ·
   simp only [M,↓reduceIte,Bool.not_true,Bool.false_or] at halt hblt hc'lt ⊢
   have hcpar:(2*q-c')%(2*q)%2=c'%2:=by
    by_cases hc0:c'=0
    · subst hc0;simp
    · rw [mod_eq_of_lt (by omega:2*q-c' < 2*q)];omega
   have hmod2:(2*q-1-b+(2*q-1-a)+1+(2*q-c')%(2*q))%2=(a+b+1+c')%2:=by rw [add_mod,hcpar];omega
   rw [hmod2]
 have hinv_D:∀ c'∈Finset.range M,
   (∑ a∈Finset.range M,∑ b∈Finset.range M,
    if (!isTwo||(a+b+1+c')%2==0) then
     χ.toFun ((coneNormZ ((q-r:ℕ):ℤ) a b c':ℤ):ZMod q) *
      ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)))
    else 0)=D ((M-c')%M):=fun c' hc'=>by
  have hc'lt:=Finset.mem_range.mp hc'
  rw [sum_comm]
  refine sum_bij (fun b _=>M-1-b)
   (fun b hb=>Finset.mem_range.mpr (by have:=Finset.mem_range.mp hb;omega))
   (fun b₁ hb₁ b₂ hb₂ h=>by have:=Finset.mem_range.mp hb₁;have:=Finset.mem_range.mp hb₂;omega)
   (fun a ha=>⟨M-1-a,Finset.mem_range.mpr (by have:=Finset.mem_range.mp ha;omega),
    by have:=Finset.mem_range.mp ha;omega⟩)
   (fun b hb=>by
    have hblt:=Finset.mem_range.mp hb
    refine sum_bij (fun a _=>M-1-a)
     (fun a ha=>Finset.mem_range.mpr (by have:=Finset.mem_range.mp ha;omega))
     (fun a₁ ha₁ a₂ ha₂ h=>by have:=Finset.mem_range.mp ha₁;have:=Finset.mem_range.mp ha₂;omega)
     (fun b' hb'=>⟨M-1-b',Finset.mem_range.mpr (by have:=Finset.mem_range.mp hb';omega),
      by have:=Finset.mem_range.mp hb';omega⟩)
     (fun a ha=>by
      have halt:=Finset.mem_range.mp ha
      rw [hinv_par a b c' halt hblt hc'lt];split_ifs
      ·
       rw [hinv_cn a b c' halt hblt hc'lt]
       rw [d50 (R:=ZMod P) (by omega:b ≤ M-1),
        d50 (R:=ZMod P) (by omega:a ≤ M-1),d50 (R:=ZMod P) hMpos]
       push_cast;ring
      · rfl))
 have hinv_U0:∀ c'∈Finset.range M,
   (∑ a∈Finset.range M,∑ b∈Finset.range M,
    if (!isTwo||(a+b+1+c')%2==0) then
     χ.toFun ((coneNormZ ((q-r:ℕ):ℤ) a b c':ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
    else 0)=U0 ((M-c')%M):=fun c' hc'=>by
  have hc'lt:=Finset.mem_range.mp hc'
  rw [sum_comm]
  refine sum_bij (fun b _=>M-1-b)
   (fun b hb=>Finset.mem_range.mpr (by have:=Finset.mem_range.mp hb;omega))
   (fun b₁ hb₁ b₂ hb₂ h=>by have:=Finset.mem_range.mp hb₁;have:=Finset.mem_range.mp hb₂;omega)
   (fun a ha=>⟨M-1-a,Finset.mem_range.mpr (by have:=Finset.mem_range.mp ha;omega),
    by have:=Finset.mem_range.mp ha;omega⟩)
   (fun b hb=>by
    have hblt:=Finset.mem_range.mp hb
    refine sum_bij (fun a _=>M-1-a)
     (fun a ha=>Finset.mem_range.mpr (by have:=Finset.mem_range.mp ha;omega))
     (fun a₁ ha₁ a₂ ha₂ h=>by have:=Finset.mem_range.mp ha₁;have:=Finset.mem_range.mp ha₂;omega)
     (fun b' hb'=>⟨M-1-b',Finset.mem_range.mpr (by have:=Finset.mem_range.mp hb';omega),
      by have:=Finset.mem_range.mp hb';omega⟩)
     (fun a ha=>by
      have halt:=Finset.mem_range.mp ha
      rw [hinv_par a b c' halt hblt hc'lt];split_ifs
      ·
       rw [hinv_cn a b c' halt hblt hc'lt]
       rw [d50 (R:=ZMod P) (by omega:b ≤ M-1),
        d50 (R:=ZMod P) (by omega:a ≤ M-1),d50 (R:=ZMod P) hMpos]
       push_cast;ring
      · rfl))
 have hswap3:∀ (K:ℕ) (f:ℕ->ℕ->ℕ->ZMod P),
   (∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range K,f a b c) =
   ∑ c∈Finset.range K,∑ a∈Finset.range M,∑ b∈Finset.range M,f a b c:=fun K f=>by
  calc
   (∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range K,f a b c)
    = ∑ a∈Finset.range M,∑ c∈Finset.range K,∑ b∈Finset.range M,f a b c :=
      sum_congr rfl fun a _=>sum_comm
   _=∑ c∈Finset.range K,∑ a∈Finset.range M,∑ b∈Finset.range M,f a b c:=sum_comm
 have htail_add:∀ g:ℕ->ZMod P,
   (∑ c∈Finset.range R,g c)+(∑ c'∈Finset.range R',g ((M-c')%M)) =
   (∑ c∈Finset.range M,g c)+g 0-g R:=fun g=>by
  have hR'pos:0 < R':=by omega
  conv_lhs=>arg 2;rw [Finset.range_eq_Ico,sum_eq_sum_Ico_succ_bot hR'pos]
  simp only [Nat.sub_zero,Nat.mod_self]
  have hIco:(∑ c'∈Finset.Ico 1 R',g ((M-c')%M))=∑ c∈Finset.Ico (R+1) M,g c:=by
   refine sum_bij (fun c' _=>M-c')
    (fun c' hc'=>Finset.mem_Ico.mpr (by have:=Finset.mem_Ico.mp hc';omega))
    (fun c₁ hc₁ c₂ hc₂ h=>by have:=Finset.mem_Ico.mp hc₁;have:=Finset.mem_Ico.mp hc₂;omega)
    (fun c hc=>⟨M-c,Finset.mem_Ico.mpr (by have:=Finset.mem_Ico.mp hc;omega),
     by have:=Finset.mem_Ico.mp hc;omega⟩)
    (fun c' hc'=>by have:=Finset.mem_Ico.mp hc';rw [mod_eq_of_lt (by omega)])
  rw [hIco]
  have hMsplit:(∑ c∈Finset.range M,g c)=(∑ c∈Finset.range R,g c)+g R+∑ c∈Finset.Ico (R+1) M,g c:=by
   rw [Finset.range_eq_Ico,← sum_Ico_consecutive g (Nat.zero_le R) hR_lt.le,
    sum_eq_sum_Ico_succ_bot hR_lt,← Finset.range_eq_Ico];ring
  rw [hMsplit];ring
 have hDf_symm:sumDf χ isTwo (q-r)=sumDf χ isTwo r:=by
  rw [d51 hqodd χ isTwo (q-r),d51 hqodd χ isTwo r]
  simp_rw [hneg_r,d80]
 have hDf_eq_sumD:sumDf χ isTwo r=∑ c∈Finset.range M,D c:=hswap3 M _
 have hU0f_zero:(∑ c∈Finset.range M,U0 c)=0:=by rw [← hswap3 M _];exact d19 hqodd hP2 χ isTwo r
 have hDt_sum:sumDt χ isTwo r+sumDt χ isTwo (q-r)=sumDf χ isTwo r+D 0-D R:=by
  have h1:sumDt χ isTwo r=∑ c∈Finset.range R,D c:=hswap3 R _
  have h2:sumDt χ isTwo (q-r)=∑ c'∈Finset.range R',D ((M-c')%M):=by
   rw [show sumDt χ isTwo (q-r)=∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range R',_ from rfl,
    hswap3 R' _]
   exact sum_congr rfl fun c' hc'=>hinv_D c' (Finset.mem_range.mpr (by have:=Finset.mem_range.mp hc';omega))
  rw [h1,h2,htail_add D,← hDf_eq_sumD]
 have hU0t_sum:d119 χ isTwo r+d119 χ isTwo (q-r)=U0 0-U0 R:=by
  have h1:d119 χ isTwo r=∑ c∈Finset.range R,U0 c:=hswap3 R _
  have h2:d119 χ isTwo (q-r)=∑ c'∈Finset.range R',U0 ((M-c')%M):=by
   rw [show d119 χ isTwo (q-r)=∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range R',_ from rfl,
    hswap3 R' _]
   exact sum_congr rfl fun c' hc'=>hinv_U0 c' (Finset.mem_range.mpr (by have:=Finset.mem_range.mp hc';omega))
  rw [h1,h2,htail_add U0,hU0f_zero,zero_add]
 have hU1f_sum:d118 χ isTwo r+d118 χ isTwo (q-r)=-(M:ZMod P)*U0 0:=by
  have hpull_c:∀ r0:ℕ,d118 χ isTwo r0 =
    ∑ c∈Finset.range M,(c:ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+c)%2==0) then
      χ.toFun ((coneNormZ ((r0:ℕ):ℤ) a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0:=fun r0=>by
   rw [show d118 χ isTwo r0=∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,_ from rfl,hswap3 M _]
   refine sum_congr rfl fun c _=>?_
   simp_rw [mul_sum];refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>by split_ifs <;> ring
  have h1:d118 χ isTwo r=∑ c∈Finset.range M,(c:ZMod P)*U0 c:=hpull_c r
  have h2:d118 χ isTwo (q-r)=∑ c'∈Finset.range M,(c':ZMod P)*U0 ((M-c')%M):=by
   rw [hpull_c (q-r)]
   exact sum_congr rfl fun c' hc'=>by rw [hinv_U0 c' hc']
  rw [h1,h2,Finset.range_eq_Ico,sum_eq_sum_Ico_succ_bot hMpos,sum_eq_sum_Ico_succ_bot hMpos]
  simp only [cast_zero,zero_mul,zero_add]
  have hrev:(∑ c'∈Finset.Ico 1 M,(c':ZMod P)*U0 ((M-c')%M)) =
    ∑ c∈Finset.Ico 1 M,((M:ZMod P)-(c:ZMod P))*U0 c:=by
   refine sum_bij (fun c' _=>M-c')
    (fun c' hc'=>Finset.mem_Ico.mpr (by have:=Finset.mem_Ico.mp hc';omega))
    (fun c₁ hc₁ c₂ hc₂ h=>by have:=Finset.mem_Ico.mp hc₁;have:=Finset.mem_Ico.mp hc₂;omega)
    (fun c hc=>⟨M-c,Finset.mem_Ico.mpr (by have:=Finset.mem_Ico.mp hc;omega),
     by have:=Finset.mem_Ico.mp hc;omega⟩)
    (fun c' hc'=>by
     have hc'lt:=(Finset.mem_Ico.mp hc').2
     have hc'pos:=(Finset.mem_Ico.mp hc').1
     rw [mod_eq_of_lt (by omega),d50 hc'lt.le];ring)
  rw [hrev,← sum_add_distrib]
  have hcomb:(∑ c∈Finset.Ico 1 M,((c:ZMod P)*U0 c+((M:ZMod P)-(c:ZMod P))*U0 c)) =
    (M:ZMod P)*∑ c∈Finset.Ico 1 M,U0 c:=by
   rw [mul_sum];refine sum_congr rfl fun c _=>by ring
  rw [hcomb]
  have hIco_U0:(∑ c∈Finset.Ico 1 M,U0 c)=-U0 0:=by
   have h:=hU0f_zero
   rw [Finset.range_eq_Ico,sum_eq_sum_Ico_succ_bot hMpos] at h
   linear_combination h
  rw [hIco_U0];ring
 have hshift_zero:3*D 0-3*D R-12*U0 R=0:=by
  have hD0_eq:D 0 =
    ∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+R)%2==0) then
      χ.toFun ((coneNormZ r a b R:ℤ):ZMod q) *
       ((2*(((a+M-1)%M:ℕ):ZMod P)+2-(M:ZMod P)) *
       (2*(((b+1)%M:ℕ):ZMod P)-(M:ZMod P)))
     else 0:=by
   dsimp only [D]
   refine (sum_bij (fun a _=>(a+M-1)%M)
    (fun a _=>Finset.mem_range.mpr (mod_lt _ hMpos))
    (fun a₁ ha₁ a₂ ha₂ h=>by
     have h1:=Finset.mem_range.mp ha₁;have h2:=Finset.mem_range.mp ha₂
     by_cases hz1:a₁=0 <;> by_cases hz2:a₂=0
     · omega
     ·
      conv_lhs at h=>rw [hz1,zero_add,mod_eq_of_lt (by omega:M-1 < M)]
      conv_rhs at h=>rw [show a₂+M-1=(a₂-1)+M by omega,add_mod_right,mod_eq_of_lt (by omega:a₂-1 < M)]
      omega
     ·
      conv_rhs at h=>rw [hz2,zero_add,mod_eq_of_lt (by omega:M-1 < M)]
      conv_lhs at h=>rw [show a₁+M-1=(a₁-1)+M by omega,add_mod_right,mod_eq_of_lt (by omega:a₁-1 < M)]
      omega
     ·
      rw [show a₁+M-1=(a₁-1)+M by omega,show a₂+M-1=(a₂-1)+M by omega,
       add_mod_right,add_mod_right,mod_eq_of_lt (by omega:a₁-1 < M),mod_eq_of_lt (by omega:a₂-1 < M)] at h;omega)
    (fun a' ha'=>by
     have ha'lt:=Finset.mem_range.mp ha'
     refine ⟨(a'+1)%M,Finset.mem_range.mpr (mod_lt _ hMpos),?_⟩
     by_cases hlast:a'+1=M
     · rw [hlast,Nat.mod_self,zero_add,mod_eq_of_lt (by omega)];omega
     ·
      have hlt:a'+1 < M:=by omega
      rw [mod_eq_of_lt hlt,show a'+1+M-1=a'+M by omega,
       add_mod_right,mod_eq_of_lt ha'lt])
    (fun a ha=>by
     have halt:=Finset.mem_range.mp ha
     refine sum_bij (fun b _=>(b+1)%M)
      (fun b _=>Finset.mem_range.mpr (mod_lt _ hMpos))
      (fun b₁ hb₁ b₂ hb₂ h=>by
       have h1:=Finset.mem_range.mp hb₁;have h2:=Finset.mem_range.mp hb₂
       by_cases hl1:b₁+1=M <;> by_cases hl2:b₂+1=M
       · omega
       ·
        conv_lhs at h=>rw [hl1,Nat.mod_self]
        conv_rhs at h=>rw [mod_eq_of_lt (by omega:b₂+1 < M)]
        omega
       ·
        conv_rhs at h=>rw [hl2,Nat.mod_self]
        conv_lhs at h=>rw [mod_eq_of_lt (by omega:b₁+1 < M)]
        omega
       · rw [mod_eq_of_lt (by omega:b₁+1 < M),mod_eq_of_lt (by omega:b₂+1 < M)] at h;omega)
      (fun b' hb'=>by
       have hb'lt:=Finset.mem_range.mp hb'
       refine ⟨(b'+M-1)%M,Finset.mem_range.mpr (mod_lt _ hMpos),?_⟩
       by_cases hz:b'=0
       · rw [hz,zero_add,mod_eq_of_lt (by omega:M-1 < M),show M-1+1=M by omega,Nat.mod_self]
       ·
        have hlt:b'-1 < M:=by omega
        have hsub:b'+M-1=(b'-1)+M:=by omega
        rw [hsub,add_mod_right,mod_eq_of_lt hlt,
         show b'-1+1=b' by omega,mod_eq_of_lt hb'lt])
      (fun b hb=>by
       have hblt:=Finset.mem_range.mp hb
       have ha'_q:(((a+M-1)%M:ℕ):ZMod q)=(a:ZMod q)-1:=by
        by_cases hz:a=0
        · rw [hz,zero_add,mod_eq_of_lt (by omega:M-1 < M),d50 hMpos,hMq];push_cast;ring
        ·
         rw [show a+M-1=(a-1)+M by omega,add_mod_right,
          mod_eq_of_lt (by omega:a-1 < M),d50 (by omega:1 ≤ a)];push_cast;ring
       have hb'_q:(((b+1)%M:ℕ):ZMod q)=(b:ZMod q)+1:=by
        by_cases hl:b+1=M
        ·
         rw [hl,Nat.mod_self]
         have hcast:=congrArg (Nat.cast:ℕ->ZMod q) hl
         push_cast at hcast;rw [hMq] at hcast;linear_combination hcast.symm
        · rw [mod_eq_of_lt (by omega:b+1 < M)];push_cast;ring
       have hcn:((coneNormZ r a b R:ℤ):ZMod q) =
         ((coneNormZ r (((a+M-1)%M:ℕ):ℤ) (((b+1)%M:ℕ):ℤ) 0:ℤ):ZMod q):=by
        simp only [coneNormZ,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,
         Int.cast_ofNat,Int.cast_one,Int.cast_zero,Int.cast_natCast]
        rw [hRq,ha'_q,hb'_q];ring
       have hpar:(!isTwo||(a+b+1+R)%2==0) =
         (!isTwo||((a+M-1)%M+(b+1)%M+1+0)%2==0):=by
        cases isTwo
        · simp
        ·
         simp only [M,R,↓reduceIte,Bool.not_true,Bool.false_or] at halt hblt ⊢
         have hqp:=hq.pos
         have hap:(a+2*q-1)%(2*q)%2=(a+1)%2:=by
          by_cases hz:a=0
          · rw [hz,zero_add,mod_eq_of_lt (by omega:2*q-1 < 2*q)];omega
          ·
           rw [show a+2*q-1=(a-1)+2*q by omega,add_mod_right,
            mod_eq_of_lt (by omega:a-1 < 2*q)];omega
         have hbp:(b+1)%(2*q)%2=(b+1)%2:=by
          by_cases hl:b+1=2*q
          · rw [hl,Nat.mod_self];omega
          · rw [mod_eq_of_lt (by omega:b+1 < 2*q)]
         have hmod2:((a+2*q-1)%(2*q)+(b+1)%(2*q)+1+0)%2=(a+b+1+2*r)%2:=by rw [add_zero,add_mod,add_mod ((a+2*q-1)%(2*q)),hap,hbp];omega
         rw [hmod2]
       rw [hpar];split_ifs
       · rw [hcn];ring
       · rfl))).symm
  rw [hD0_eq]
  dsimp only [D,U0]
  have hcomb :
    3*(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+R)%2==0) then
      χ.toFun ((coneNormZ r a b R:ℤ):ZMod q) *
       ((2*(((a+M-1)%M:ℕ):ZMod P)+2-(M:ZMod P)) *
       (2*(((b+1)%M:ℕ):ZMod P)-(M:ZMod P)))
     else 0) -
    3*(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+R)%2==0) then
      χ.toFun ((coneNormZ r a b R:ℤ):ZMod q) *
       ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)))
     else 0) -
    12*(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+R)%2==0) then
      χ.toFun ((coneNormZ r a b R:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
     else 0) =
    (-12)*(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+R)%2==0) then χ.toFun ((coneNormZ r a b R:ℤ):ZMod q) else 0) +
    6*(M:ZMod P)*(∑ b∈Finset.range M,
     if (!isTwo||(0+b+1+R)%2==0) then
      χ.toFun ((coneNormZ r 0 b R:ℤ):ZMod q)*(2*((b:ZMod P)+1)-(M:ZMod P))
     else 0) -
    6*(M:ZMod P)*(∑ a∈Finset.range M,
     if (!isTwo||(a+(M-1)+1+R)%2==0) then
      χ.toFun ((coneNormZ r a ((M-1:ℕ):ℤ) R:ℤ):ZMod q)*(2*(a:ZMod P)-(M:ZMod P))
     else 0):=by
   have hbnd1:(∑ b∈Finset.range M,
     if (!isTwo||(0+b+1+R)%2==0) then
      χ.toFun ((coneNormZ r 0 b R:ℤ):ZMod q)*(2*((b:ZMod P)+1)-(M:ZMod P))
     else 0) =
     ∑ a∈Finset.range M,∑ b∈Finset.range M,
      if a=0 then
       (if (!isTwo||(a+b+1+R)%2==0) then
        χ.toFun ((coneNormZ r a b R:ℤ):ZMod q)*(2*((b:ZMod P)+1)-(M:ZMod P)) else 0)
      else 0:=by
    symm
    rw [Finset.sum_eq_single 0]
    · simp
    · intro a _ hne;simp [hne]
    · intro h0;exact absurd (Finset.mem_range.mpr hMpos) h0
   have hbnd2:(∑ a∈Finset.range M,
     if (!isTwo||(a+(M-1)+1+R)%2==0) then
      χ.toFun ((coneNormZ r a ((M-1:ℕ):ℤ) R:ℤ):ZMod q)*(2*(a:ZMod P)-(M:ZMod P))
     else 0) =
     ∑ a∈Finset.range M,∑ b∈Finset.range M,
      if b=M-1 then
       (if (!isTwo||(a+b+1+R)%2==0) then
        χ.toFun ((coneNormZ r a b R:ℤ):ZMod q)*(2*(a:ZMod P)-(M:ZMod P)) else 0)
      else 0:=by
    refine sum_congr rfl fun a _=>?_
    symm
    rw [Finset.sum_eq_single (M-1)]
    · simp
    · intro b _ hne;simp [hne]
    · intro hM1;exact absurd (Finset.mem_range.mpr (by omega)) hM1
   rw [hbnd1,hbnd2]
   simp_rw [mul_sum]
   rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
   refine sum_congr rfl fun a ha=>?_
   rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
   refine sum_congr rfl fun b hb=>?_
   have halt:=Finset.mem_range.mp ha
   have hblt:=Finset.mem_range.mp hb
   have ha_sh:(2*(((a+M-1)%M:ℕ):ZMod P)+2-(M:ZMod P)) =
     (2*(a:ZMod P)-(M:ZMod P))+(if a=0 then 2*(M:ZMod P) else 0):=by
    by_cases hz:a=0
    · rw [hz,if_pos rfl,zero_add,mod_eq_of_lt (by omega),d50 hMpos];push_cast;ring
    ·
     rw [if_neg hz,add_zero,show a+M-1=(a-1)+M by omega,add_mod_right,
      mod_eq_of_lt (by omega),d50 (by omega:1 ≤ a)];push_cast;ring
   have hb_sh:(2*(((b+1)%M:ℕ):ZMod P)-(M:ZMod P)) =
     (2*((b:ZMod P)+1)-(M:ZMod P))-(if b=M-1 then 2*(M:ZMod P) else 0):=by
    by_cases hl:b=M-1
    · rw [hl,if_pos rfl,show M-1+1=M by omega,Nat.mod_self,d50 hMpos];push_cast;ring
    · rw [if_neg hl,sub_zero,mod_eq_of_lt (by omega)];push_cast;ring
   rw [ha_sh,hb_sh]
   by_cases h0:a=0 <;> by_cases h1:b=M-1
   ·
    subst h0;subst h1
    have hcn0:((coneNormZ r ((0:ℕ):ℤ) ((M-1:ℕ):ℤ) R:ℤ):ZMod q)=0:=by simp only [coneNormZ];push_cast;rw [d50 hMpos,hMq,hRq];ring
    rw [hcn0,χ.map_zero]
    split_ifs <;> ring
   · simp only [h0,h1,↓reduceIte];split_ifs <;> ring
   · simp only [h0,h1,↓reduceIte];split_ifs <;> ring
   · simp only [h0,h1,↓reduceIte];split_ifs <;> ring
  rw [hcomb,d2 hqodd hP2 χ isTwo r R hr0 hrq,mul_zero,zero_add]
  have hzero1:(∑ b∈Finset.range M,
    if (!isTwo||(0+b+1+R)%2==0) then
     χ.toFun ((coneNormZ r 0 b R:ℤ):ZMod q)*(2*((b:ZMod P)+1)-(M:ZMod P))
    else 0)=0:=by
   have hrew:(∑ b∈Finset.range M,
     if (!isTwo||(0+b+1+R)%2==0) then
      χ.toFun ((coneNormZ r 0 b R:ℤ):ZMod q)*(2*((b:ZMod P)+1)-(M:ZMod P))
     else 0) =
     ∑ y∈Finset.Ico 1 M,
      if (!isTwo||y%2==0) then
       χ.toFun ((y:ZMod q)^2)*(2*(y:ZMod P)-(M:ZMod P))
      else 0:=by
    conv_lhs=>arg 1;rw [show M=(M-1)+1 by omega]
    rw [sum_range_succ]
    have hlast:(if (!isTwo||(0+(M-1)+1+R)%2==0) then
      χ.toFun ((coneNormZ r 0 ((M-1:ℕ):ℤ) R:ℤ):ZMod q)*(2*(((M-1:ℕ):ZMod P)+1)-(M:ZMod P))
     else 0)=0:=by
     have hcn0:((coneNormZ r 0 ((M-1:ℕ):ℤ) R:ℤ):ZMod q)=0:=by simp only [coneNormZ];push_cast;rw [d50 hMpos,hMq,hRq];ring
     rw [hcn0,χ.map_zero];split_ifs <;> ring
    rw [hlast,add_zero]
    refine sum_bij (fun b _=>b+1)
     (fun b hb=>Finset.mem_Ico.mpr (by have:=Finset.mem_range.mp hb;omega))
     (fun b₁ _ b₂ _ h=>by omega)
     (fun y hy=>⟨y-1,Finset.mem_range.mpr (by have:=Finset.mem_Ico.mp hy;omega),
      by have:=Finset.mem_Ico.mp hy;omega⟩)
     (fun b _=>by
      have hcn:((coneNormZ r 0 b R:ℤ):ZMod q)=((b+1:ℕ):ZMod q)^2:=by simp only [coneNormZ];push_cast;rw [hRq];ring
      have hpar:(!isTwo||(0+b+1+R)%2==0)=(!isTwo||(b+1)%2==0):=by
       cases isTwo
       · simp
       ·
        simp only [R,↓reduceIte,Bool.not_true,Bool.false_or]
        by_cases h:(b+1)%2=0 <;> simp [h] <;> omega
      rw [hpar,hcn];push_cast;rfl)
   rw [hrew];exact d3 hP2 χ isTwo
  have hzero2:(∑ a∈Finset.range M,
    if (!isTwo||(a+(M-1)+1+R)%2==0) then
     χ.toFun ((coneNormZ r a ((M-1:ℕ):ℤ) R:ℤ):ZMod q)*(2*(a:ZMod P)-(M:ZMod P))
    else 0)=0:=by
   have hrew:(∑ a∈Finset.range M,
     if (!isTwo||(a+(M-1)+1+R)%2==0) then
      χ.toFun ((coneNormZ r a ((M-1:ℕ):ℤ) R:ℤ):ZMod q)*(2*(a:ZMod P)-(M:ZMod P))
     else 0) =
     ∑ a∈Finset.Ico 1 M,
      if (!isTwo||a%2==0) then
       χ.toFun ((a:ZMod q)^2)*(2*(a:ZMod P)-(M:ZMod P))
      else 0:=by
    rw [Finset.range_eq_Ico,sum_eq_sum_Ico_succ_bot hMpos]
    have hfirst:(if (!isTwo||(0+(M-1)+1+R)%2==0) then
      χ.toFun ((coneNormZ r ((0:ℕ):ℤ) ((M-1:ℕ):ℤ) R:ℤ):ZMod q)*(2*((0:ℕ):ZMod P)-(M:ZMod P))
     else 0)=0:=by
     have hcn0:((coneNormZ r ((0:ℕ):ℤ) ((M-1:ℕ):ℤ) R:ℤ):ZMod q)=0:=by simp only [coneNormZ];push_cast;rw [d50 hMpos,hMq,hRq];ring
     rw [hcn0,χ.map_zero];split_ifs <;> ring
    rw [hfirst,zero_add]
    refine sum_congr rfl fun a _=>?_
    have hcn:((coneNormZ r a ((M-1:ℕ):ℤ) R:ℤ):ZMod q)=(a:ZMod q)^2:=by simp only [coneNormZ];push_cast;rw [d50 hMpos,hMq,hRq];ring
    have hpar:(!isTwo||(a+(M-1)+1+R)%2==0)=(!isTwo||a%2==0):=by
     cases isTwo
     · simp
     ·
      simp only [M,R,↓reduceIte,Bool.not_true,Bool.false_or]
      have hqp:=hq.pos
      by_cases h:a%2=0 <;> simp [h] <;> omega
    rw [hpar,hcn]
   rw [hrew];exact d3 hP2 χ isTwo
  rw [hzero1,hzero2,mul_zero,sub_self]
 have hsum_zero:d122 χ isTwo (q-r)+d122 χ isTwo r=0:=by
  have hMdef:(if isTwo then 2*q else q)=M:=rfl
  have hRdef:(if isTwo then 2*r else (2*r)%q)=R:=rfl
  have hR'def:(if isTwo then 2*(q-r) else (2*(q-r))%q)=R':=rfl
  have hR'P:(R':ZMod P)=(M:ZMod P)-(R:ZMod P):=by rw [hR'_eq,d50 hR_lt.le]
  unfold d122
  simp only [hMdef,hRdef,hR'def,hR'P,hDf_symm]
  have hMinv:(M:ZMod P)*(M:ZMod P)⁻¹=1:=mul_inv_cancel₀ hMP
  linear_combination
   3*hDt_sum+12*(M:ZMod P)⁻¹*hU1f_sum+12*hU0t_sum+hshift_zero-3*sumDf χ isTwo r*hMinv-12*U0 0*hMinv
 linear_combination hsum_zero
def d81 (f:ℕ->ℕ):ℕ->ℕ->ℕ->ℕ
 | 0,_,_=>0
 | _,_,0=>0
 | _,lo,1=>f lo
 | fuel+1,lo,len =>
  let half:=len/2
  d81 f fuel lo half+d81 f fuel (lo+half) (len-half)
def d82 (f g:ℕ->ℕ):ℕ->ℕ->ℕ->ℕ
 | 0,_,_=>0
 | _,_,0=>0
 | _,_,1=>0
 | fuel+1,lo,len =>
  let half:=len/2
  d82 f g fuel lo half+d82 f g fuel (lo+half) (len-half) +
   d81 f fuel lo half*d81 g fuel (lo+half) (len-half)
def d108 (P len:ℕ) (f:ℕ->ℕ):ℕ:=d81 f 9 0 len%P
def d109 (P len:ℕ) (f g:ℕ->ℕ):ℕ:=d82 f g 9 0 len%P
def d110:ℕ->ℕ->ℕ->ℕ->ℕ->ℕ
 | 0,_,_,acc,_=>acc
 | fuel+1,base,exp,acc,P =>
  if exp==0 then acc
  else d110 fuel ((base*base)%P) (exp/2) (if exp%2==1 then (acc*base)%P else acc) P
def d123 (a e P:ℕ):ℕ:=d110 16 (a%P) e 1 P
def d92 (q r P:ℕ) (chi:ℕ->ℕ):ℕ :=
 let F0:=d108 P q fun u=>chi ((u*u)%q)
 let Kr:=d108 P q fun z=>chi (((z*z+2*r*z)%q+q-1)%q)
 let qp:=q%P
 let base:=(qp*qp%P*(qp+1)+6*P-(4*q*(q+1)*(2*q+1)/6)%P)%P
 d108 P q fun u0 =>
  let Fu:=if u0==0 then F0 else (chi ((u0*u0)%q)*Kr)%P
  let negFu:=(P-Fu)%P
  let u0p:=u0%P
  let sab:=(qp*((2*u0p+P-qp)%P)+base+2*qp*((q-u0)%P)%P*(u0p+1))%P
  (negFu*sab)%P
def d83 (q r P:ℕ) (chi:ℕ->ℕ):ℕ :=
 let inv6:=d123 6 (P-2) P
 let invq:=d123 q (P-2) P
 let F0:=d108 P q fun u=>chi ((u*u)%q)
 let Kr:=d108 P q fun z=>chi (((z*z+2*r*z)%q+q-1)%q)
 let B2sum:=d108 P q fun w =>
  if w==0 then 0 else
  let x:=(w*invq)%P
  let b2:=(x*x+P-x+inv6)%P
  (chi ((w*w)%q)*b2)%P
 (F0*inv6+Kr*B2sum)%P
def d124 (q r P:ℕ) (chi:ℕ->ℕ):ℕ :=
 let Df1:=d92 q r P chi
 let CB21:=d83 q r P chi
 let invq:=d123 q (P-2) P
 let qp:=q%P
 let c1_1:=(6*invq%P*Df1+12*qp*qp%P*CB21)%P
 let c1_2:=(2*c1_1)%P
 ((4*chi 2)%P*c1_1+c1_2)%P
def d111 (q r P:ℕ) (chi:ℕ->ℕ) (F0 Kr invM12 Mp r2 m6 m12 R w:ℕ):ℕ :=
 let ww:=(w*w)%q
 let rw2:=(2*r*w)%q
 let qmww:=q-ww
 let fw (u:ℕ):ℕ:=chi ((u*u+rw2*u+qmww)%q)
 let T0:=if w==0 then F0 else (chi ww*Kr)%P
 let T1:=d81 (fun u=>u*fw u) 9 0 q%P
 let H0:=d81 (fun s =>
  let a1:=if s==0 then q else s
  let c:=(r2*a1+q-w)%q
  let base:=invM12*c*(a1+s)
  if c < R then
   base+3*(2*a1+P-Mp)*(3*P-2*(s%P)-Mp)+12*(a1+s)
  else base) 9 0 q%P
 let H1:=d81 (fun s =>
  let a1:=if s==0 then q else s
  let c:=(r2*a1+q-w)%q
  let base:=P-(invM12*c)%P
  if c < R then base+6*(2*a1+P-Mp)+P-12%P else base) 9 0 q%P
 let g (s:ℕ):ℕ :=
  let a1:=if s==0 then q else s
  let c:=(r2*a1+q-w)%q
  let base:=12*P-12*(c%P)
  if c < R then base+m6*(2*a1+P-Mp)+P-m12 else base
 (T0*H0+T1*H1+d82 fw g 9 0 q)%P
def d112 (q r P:ℕ) (chi:ℕ->ℕ) (F0 Kr invM12 Mp r2 m6 m12 R par w:ℕ):ℕ :=
 let M:=2*q
 let ww:=(w*w)%q
 let rw2:=(2*r*w)%q
 let qmww:=q-ww
 let fwK (k:ℕ):ℕ :=
  let u:=2*k+par
  chi ((u*u+rw2*u+qmww)%q)
 let cOf (s:ℕ):ℕ :=
  let a1:=if s==0 then M else s
  let c0:=(r2*a1+q-w)%q
  if c0%2==par then c0 else c0+q
 let gOf (s:ℕ):ℕ :=
  let a1:=if s==0 then M else s
  let c:=cOf s
  let base:=12*P-12*(c%P)
  if c < R then base+m6*(2*(a1%P)+P-Mp)+P-m12 else base
 let h0Of (s:ℕ):ℕ :=
  let a1:=if s==0 then M else s
  let c:=cOf s
  let base:=invM12*c*(a1+s)
  if c < R then
   base+3*(2*(a1%P)+P-Mp)*(3*P-2*(s%P)-Mp)+12*(a1+s)
  else base
 let h1Of (s:ℕ):ℕ :=
  let a1:=if s==0 then M else s
  let c:=cOf s
  let base:=P-(invM12*c)%P
  if c < R then base+6*(2*(a1%P)+P-Mp)+P-12%P else base
 let T0:=if w==0 then F0 else (chi ww*Kr)%P
 let T1:=d81 (fun k=>(2*k+par)*fwK k) 9 0 q%P
 let H0:=d81 (fun j=>h0Of (2*j)+h0Of (2*j+1)) 9 0 q%P
 let H1:=d81 (fun j=>h1Of (2*j)+h1Of (2*j+1)) 9 0 q%P
 let gPair (j:ℕ):ℕ:=gOf (2*j)+gOf (2*j+1)
 let cr:=d82 fwK gPair 9 0 q
 let diag:=if par==0 then d81 (fun k=>fwK k*gOf (2*k+1)) 9 0 q else 0
 (T0*H0+T1*H1+cr+diag)%P
def d113 (q r P:ℕ) (chi:ℕ->ℕ) (lo len:ℕ):ℕ :=
 let F0:=d108 P q fun u=>chi ((u*u)%q)
 let Kr:=d108 P q fun z=>chi (((z*z+2*r*z)%q+q-1)%q)
 let invq:=d123 q (P-2) P
 let inv2q:=d123 (2*q) (P-2) P
 let invM12_1:=(12*invq)%P
 let invM12_2:=(12*inv2q)%P
 let Mp1:=q%P;let Mp2:=(2*q)%P
 let r2:=(2*r)%q
 let m6_1:=(6*Mp1)%P;let m12_1:=(12*Mp1)%P
 let m6_2:=(6*Mp2)%P;let m12_2:=(12*Mp2)%P
 let R1:=(2*r)%q;let R2:=2*r
 let scale:=(4*chi 2)%P
 d81 (fun w =>
  let p1:=d111 q r P chi F0 Kr invM12_1 Mp1 r2 m6_1 m12_1 R1 w
  let p2e:=d112 q r P chi F0 Kr invM12_2 Mp2 r2 m6_2 m12_2 R2 0 w
  let p2o:=d112 q r P chi F0 Kr invM12_2 Mp2 r2 m6_2 m12_2 R2 1 w
  (scale*p1+p2e+p2o)%P) 9 lo len%P
def d125 (q r P:ℕ) (chi:ℕ->ℕ):ℕ :=
 let Df1:=d92 q r P chi
 let invq:=d123 q (P-2) P
 let R1:=(2*r)%q;let R2:=2*r
 let dfPart1:=(P-(3*(R1%P)%P*invq%P*Df1)%P)%P
 let dfPart2:=(P-(6*(R2%P)%P*invq%P*Df1)%P)%P
 let dfTot:=((4*chi 2)%P*dfPart1+dfPart2)%P
 (dfTot+d113 q r P chi 0 q)%P
lemma d4 (f:ℕ->ℕ) :
  ∀ (fuel lo len:ℕ),2*len ≤ 2^fuel →
   d81 f fuel lo len=∑ i∈Finset.range len,f (lo+i):=by
 intro fuel
 induction fuel with
 | zero =>
  intro lo len hlen
  have h0:len=0:=by omega
  subst h0;simp [d81]
 | succ k ih =>
  intro lo len hlen
  cases len with
  | zero=>simp [d81]
  | succ m =>
   cases m with
   | zero=>simp [d81]
   | succ m' =>
    simp only [d81]
    set L:=m'+2
    have hk1:1 ≤ k:=by
     by_contra hk0
     have hk0':k=0:=by omega
     subst hk0';norm_num at hlen;omega
    have heven:2 ∣ 2^k:=⟨2^(k-1),by
     conv_lhs=>rw [show k=(k-1)+1 by omega,pow_succ,mul_comm]⟩
    obtain ⟨c,hc⟩:=heven
    have h1:2*(L/2) ≤ 2^k:=by
     have:2^(k+1)=2*2^k:=by ring
     omega
    have h2:2*(L-L/2) ≤ 2^k:=by
     have:2^(k+1)=2*2^k:=by ring
     omega
    rw [ih lo (L/2) h1,ih (lo+L/2) (L-L/2) h2]
    have hL:L=L/2+(L-L/2):=by omega
    conv_rhs=>rw [hL,sum_range_add]
    congr 1
    exact sum_congr rfl fun i _=>by rw [Nat.add_assoc]
lemma d5 (f g:ℕ->ℕ) :
  ∀ (fuel lo len:ℕ),2*len ≤ 2^fuel →
   d82 f g fuel lo len =
    ∑ u∈Finset.range len,∑ s∈Finset.range len,if u < s then f (lo+u)*g (lo+s) else 0:=by
 intro fuel
 induction fuel with
 | zero =>
  intro lo len hlen
  have h0:len=0:=by omega
  subst h0;simp [d82]
 | succ k ih =>
  intro lo len hlen
  cases len with
  | zero=>simp [d82]
  | succ m =>
   cases m with
   | zero=>simp [d82]
   | succ m' =>
    simp only [d82]
    set L:=m'+2
    set half:=L/2
    have hk1:1 ≤ k:=by
     by_contra hk0
     have hk0':k=0:=by omega
     subst hk0';norm_num at hlen;omega
    have heven:2 ∣ 2^k:=⟨2^(k-1),by
     conv_lhs=>rw [show k=(k-1)+1 by omega,pow_succ,mul_comm]⟩
    obtain ⟨c,hc⟩:=heven
    have h1:2*half ≤ 2^k:=by
     have:2^(k+1)=2*2^k:=by ring
     dsimp only [half];omega
    have h2:2*(L-half) ≤ 2^k:=by
     have:2^(k+1)=2*2^k:=by ring
     dsimp only [half];omega
    rw [ih lo half h1,ih (lo+half) (L-half) h2,
     d4 f k lo half h1,d4 g k (lo+half) (L-half) h2]
    have hL:L=half+(L-half):=by omega
    conv_rhs=>rw [hL,sum_range_add]
    have hpart1:(∑ u∈Finset.range half,∑ s∈Finset.range (half+(L-half)),
      if u < s then f (lo+u)*g (lo+s) else 0) =
      (∑ u∈Finset.range half,∑ s∈Finset.range half,if u < s then f (lo+u)*g (lo+s) else 0) +
      (∑ u∈Finset.range half,f (lo+u))*(∑ s∈Finset.range (L-half),g (lo+half+s)):=by
     simp_rw [sum_range_add,sum_add_distrib]
     congr 1
     rw [sum_mul]
     refine sum_congr rfl fun u hu=>?_
     have hult:=Finset.mem_range.mp hu
     rw [mul_sum]
     refine sum_congr rfl fun s _=>?_
     rw [if_pos (by omega),Nat.add_assoc]
    have hpart2:(∑ u∈Finset.range (L-half),∑ s∈Finset.range (half+(L-half)),
      if half+u < s then f (lo+(half+u))*g (lo+s) else 0) =
      ∑ u∈Finset.range (L-half),∑ s∈Finset.range (L-half),
       if u < s then f (lo+half+u)*g (lo+half+s) else 0:=by
     refine sum_congr rfl fun u _=>?_
     rw [sum_range_add]
     have hz:(∑ s∈Finset.range half,if half+u < s then f (lo+(half+u))*g (lo+s) else 0)=0 :=
      sum_eq_zero fun s hs=>if_neg (by have:=Finset.mem_range.mp hs;omega)
     rw [hz,zero_add]
     refine sum_congr rfl fun s _=>?_
     have hiff:(half+u < half+s) ↔ (u < s):=by omega
     by_cases h:u < s
     · rw [if_pos (hiff.mpr h),if_pos h,Nat.add_assoc,Nat.add_assoc]
     · rw [if_neg (mt hiff.mp h),if_neg h]
    rw [hpart1,hpart2];ring
lemma d60 {P:ℕ} :
  ∀ (fuel base exp acc:ℕ),exp < 2^fuel →
   ((d110 fuel base exp acc P:ℕ):ZMod P)=(acc:ZMod P)*(base:ZMod P)^exp:=by
 intro fuel
 induction fuel with
 | zero =>
  intro base exp acc hexp
  have:exp=0:=by omega
  subst this;simp [d110]
 | succ k ih =>
  intro base exp acc hexp
  simp only [d110]
  by_cases h0:exp=0
  · subst h0;simp
  ·
   have hbeq:(exp==0)=false:=beq_false_of_ne h0
   simp only [hbeq,false_eq_true,↓reduceIte]
   have hhalf:exp/2 < 2^k:=by
    have:2^(k+1)=2*2^k:=by ring
    omega
   rw [ih _ _ _ hhalf]
   by_cases hodd:exp%2=1
   ·
    simp only [hodd,beq_self_eq_true,↓reduceIte,natCast_mod,cast_mul]
    have hexp_eq:exp=2*(exp/2)+1:=by omega
    conv_rhs=>rw [hexp_eq,pow_add,pow_one,pow_mul,sq]
    ring
   ·
    have hbeq1:(exp%2==1)=false:=beq_false_of_ne hodd
    simp only [hbeq1,false_eq_true,↓reduceIte,natCast_mod,cast_mul]
    have hexp_eq:exp=2*(exp/2):=by omega
    conv_rhs=>rw [hexp_eq,pow_mul,sq]
lemma d93 {P:ℕ} [Fact P.Prime] (hPlt:P < 65536) (a:ℕ) (ha:(a:ZMod P)≠0) :
  ((d123 a (P-2) P:ℕ):ZMod P)=(a:ZMod P)⁻¹:=by
 have hP:P.Prime:=Fact.out
 have hP2:2 ≤ P:=hP.two_le
 unfold d123
 rw [d60 16 (a%P) (P-2) 1 (by omega),cast_one,one_mul,natCast_mod]
 apply mul_left_cancel₀ ha
 rw [mul_inv_cancel₀ ha,← pow_succ',show P-2+1=P-1 by omega]
 exact ZMod.pow_card_sub_one_eq_one ha
lemma d52 (q:ℕ):6 ∣ q*(q+1)*(2*q+1):=by
 induction q with
 | zero=>simp
 | succ n ih =>
  obtain ⟨k,hk⟩:=ih
  refine ⟨k+(n+1)^2,?_⟩
  linarith [show (n+1)*(n+1+1)*(2*(n+1)+1) =
   n*(n+1)*(2*n+1)+6*(n+1)^2 by ring]
lemma d53 (q r P:ℕ) (chi:ℕ->ℕ) (lo a b:ℕ) (hab:a+b ≤ 256) :
  d113 q r P chi lo (a+b)=(d113 q r P chi lo a+d113 q r P chi (lo+a) b)%P:=by
 unfold d113
 dsimp only
 rw [d4 _ 9 lo (a+b) (by omega),
  d4 _ 9 lo a (by omega),
  d4 _ 9 (lo+a) b (by omega),
  sum_range_add]
 conv_rhs=>rw [add_mod,mod_mod,mod_mod,← add_mod]
 congr 1;congr 1
 exact sum_congr rfl fun i _=>by rw [show lo+(a+i)=lo+a+i by omega]
private lemma d94 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hq512:q ≤ 256) (χ:d115 q P) (chiNat:ℕ->ℕ)
  (hchi:∀ x < q,(chiNat x:ZMod P)=χ.toFun (x:ZMod q)) (r:ℕ) :
  ((d108 P q fun u=>chiNat ((u*u)%q):ℕ):ZMod P)=quadF χ (r:ZMod q) 0 ∧
  ((d108 P q fun z=>chiNat (((z*z+2*r*z)%q+q-1)%q):ℕ):ZMod P) =
   quadF χ (r:ZMod q) 1:=by
 have hq:q.Prime:=Fact.out
 constructor
 ·
  unfold d108
  rw [natCast_mod,d4 _ 9 0 q (by omega),cast_sum]
  simp only [zero_add]
  unfold quadF
  rw [← d31]
  refine sum_congr rfl fun u _=>?_
  rw [hchi _ (mod_lt _ hq.pos),natCast_mod]
  congr 1;push_cast;ring
 ·
  unfold d108
  rw [natCast_mod,d4 _ 9 0 q (by omega),cast_sum]
  simp only [zero_add]
  unfold quadF
  rw [← d31]
  refine sum_congr rfl fun z _=>?_
  rw [hchi _ (mod_lt _ hq.pos),natCast_mod]
  have hge1:1 ≤ (z*z+2*r*z)%q+q:=by have:=hq.pos;omega
  rw [d50 hge1,cast_add,natCast_mod,natCast_self]
  congr 1;push_cast;ring
lemma d48 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hqodd:Odd q) (hq512:q ≤ 256) (hP3:3 < P)
  (χ:d115 q P) (chiNat:ℕ->ℕ)
  (hchi:∀ x < q,(chiNat x:ZMod P)=χ.toFun (x:ZMod q)) (r:ℕ) :
  ((d92 q r P chiNat:ℕ):ZMod P)=sumDf χ false r:=by
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have h6ne:=d43 hP3
 have hFK:=d94 hq512 χ chiNat hchi r
 rw [d7 hqodd hP3 χ r]
 unfold d92 d108
 dsimp only
 rw [natCast_mod,d4 _ 9 0 q (by omega),cast_sum]
 refine sum_congr rfl fun u0 hu0=>?_
 have hu0lt:=Finset.mem_range.mp hu0
 simp only [zero_add]
 have hF0_lt:d81 (fun u=>chiNat (u*u%q)) 9 0 q%P < P:=mod_lt _ hP.pos
 have hF0_eq:((d81 (fun u=>chiNat (u*u%q)) 9 0 q%P:ℕ):ZMod P)=quadF χ (r:ZMod q) 0:=hFK.1
 have hKr_eq:((d81 (fun z=>chiNat (((z*z+2*r*z)%q+q-1)%q)) 9 0 q%P:ℕ):ZMod P) =
   quadF χ (r:ZMod q) 1:=hFK.2
 have hFu_lt:(if (u0==0)=true then d81 (fun u=>chiNat (u*u%q)) 9 0 q%P
   else chiNat (u0*u0%q)*(d81 (fun z=>chiNat (((z*z+2*r*z)%q+q-1)%q)) 9 0 q%P)%P) < P:=by
  split_ifs
  · exact hF0_lt
  · exact mod_lt _ hP.pos
 have hFu_eq:(((if (u0==0)=true then d81 (fun u=>chiNat (u*u%q)) 9 0 q%P
   else chiNat (u0*u0%q)*(d81 (fun z=>chiNat (((z*z+2*r*z)%q+q-1)%q)) 9 0 q%P)%P):ℕ):ZMod P) =
   quadF χ (r:ZMod q) (u0:ZMod q):=by
  by_cases h0:u0=0
  · subst h0;simp [hF0_eq]
  ·
   have hbeq:(u0==0)=false:=beq_false_of_ne h0
   simp only [hbeq,false_eq_true,↓reduceIte,natCast_mod,cast_mul,hKr_eq]
   rw [hchi _ (mod_lt _ hq.pos),natCast_mod]
   have hu0_ne:(u0:ZMod q)≠0:=by
    intro h;have hd:=(natCast_eq_zero_iff u0 q).mp h
    have:=Nat.le_of_dvd (by omega) hd;omega
   rw [d73 χ (r:ZMod q) (u0:ZMod q) hu0_ne];push_cast;ring
 have hdiv6:((4*q*(q+1)*(2*q+1)/6:ℕ):ZMod P) =
   4*((q:ZMod P)*((q:ZMod P)+1)*(2*(q:ZMod P)+1)*(6:ZMod P)⁻¹):=by
  obtain ⟨k,hk⟩:=d52 q
  have h4eq:4*q*(q+1)*(2*q+1)=6*(4*k):=by linarith
  have hdiv:4*q*(q+1)*(2*q+1)/6=4*k:=by rw [h4eq,Nat.mul_div_right _ (by decide)]
  have hkP:(6:ZMod P)*(k:ZMod P)=(q:ZMod P)*((q:ZMod P)+1)*(2*(q:ZMod P)+1):=by
   have hc:=congrArg (Nat.cast:ℕ->ZMod P) hk;push_cast at hc;exact hc.symm
  rw [hdiv];push_cast
  apply mul_right_cancel₀ h6ne
  have h6inv:(6:ZMod P)⁻¹*6=1:=inv_mul_cancel₀ h6ne
  calc
   (4*(k:ZMod P))*6=4*(6*(k:ZMod P)):=by ring
   _=4*((q:ZMod P)*((q:ZMod P)+1)*(2*(q:ZMod P)+1)):=by rw [hkP]
   _=4*((q:ZMod P)*((q:ZMod P)+1)*(2*(q:ZMod P)+1)*((6:ZMod P)⁻¹*6)):=by rw [h6inv,mul_one]
   _=4*((q:ZMod P)*((q:ZMod P)+1)*(2*(q:ZMod P)+1)*(6:ZMod P)⁻¹)*6:=by ring
 have hbase_le:(4*q*(q+1)*(2*q+1)/6)%P ≤ q%P*(q%P)%P*(q%P+1)+6*P:=by
  have:=mod_lt (4*q*(q+1)*(2*q+1)/6) hP.pos;omega
 have hqp_le:q%P ≤ 2*(u0%P)+P:=by have:=mod_lt q hP.pos;omega
 simp only [natCast_mod,cast_mul,cast_add]
 rw [d50 hFu_lt.le,hFu_eq,d50 hqp_le,d50 hbase_le]
 simp only [natCast_mod,natCast_self,cast_add,cast_mul,cast_ofNat,hdiv6]
 ring
lemma d44 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hq512:q ≤ 256) (hP3:3 < P) (hPlt:P < 65536) (hqneP:q≠P)
  (χ:d115 q P) (chiNat:ℕ->ℕ)
  (hchi:∀ x < q,(chiNat x:ZMod P)=χ.toFun (x:ZMod q)) (r:ℕ) :
  ((d83 q r P chiNat:ℕ):ZMod P)=d120 χ false r:=by
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have h6ne:=d43 hP3
 have hqP:(q:ZMod P)≠0:=by
  intro h;have hd:=(natCast_eq_zero_iff q P).mp h
  rcases hq.eq_one_or_self_of_dvd P hd with h1 | heq
  · have:=hP.two_le;omega
  · exact hqneP heq.symm
 have hFK:=d94 hq512 χ chiNat hchi r
 have hinv6:=d93 hPlt 6 h6ne
 have hinvq:=d93 hPlt q hqP
 unfold d83 d120
 simp only [false_eq_true,↓reduceIte,one_mul,natCast_mod,cast_add,cast_mul,
  hinv6,hFK.1,hFK.2]
 congr 1;congr 1
 unfold d108
 rw [natCast_mod,d4 _ 9 0 q (by omega),cast_sum]
 rw [Finset.range_eq_Ico,sum_eq_sum_Ico_succ_bot hq.pos]
 simp only [zero_add,beq_self_eq_true,↓reduceIte,cast_zero]
 refine sum_congr rfl fun w hw=>?_
 have hwpos:0 < w:=(Finset.mem_Ico.mp hw).1
 have hwlt:w < q:=(Finset.mem_Ico.mp hw).2
 have hbeq:(w==0)=false:=beq_false_of_ne (by omega)
 simp only [hbeq,false_eq_true,↓reduceIte,natCast_mod,cast_mul]
 rw [hchi _ (mod_lt _ hq.pos),natCast_mod]
 have hxle:w*d123 q (P-2) P%P ≤ w*d123 q (P-2) P%P*(w*d123 q (P-2) P%P)+P:=by
  have:=mod_lt (w*d123 q (P-2) P) hP.pos;omega
 rw [cast_add,d50 hxle]
 simp only [natCast_mod,natCast_self,cast_add,cast_mul,hinv6,hinvq,cast_ofNat]
 rw [div_eq_mul_inv];push_cast;ring
theorem d84 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hqodd:Odd q) (hq512:q ≤ 256) (hP3:3 < P) (hPlt:P < 65536) (hqneP:q≠P)
  (χ:d115 q P) (chiNat:ℕ->ℕ)
  (hchi:∀ x < q,(chiNat x:ZMod P)=χ.toFun (x:ZMod q)) (r:ℕ) :
  ((d124 q r P chiNat:ℕ):ZMod P)=4*χ.toFun 2*d121 χ false r+d121 χ true r:=by
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have hq2:2 < q:=by rcases hqodd with ⟨m,hm⟩;have:=hq.two_le;omega
 have hqP:(q:ZMod P)≠0:=by
  intro h;have hd:=(natCast_eq_zero_iff q P).mp h
  rcases hq.eq_one_or_self_of_dvd P hd with h1 | heq
  · have:=hP.two_le;omega
  · exact hqneP heq.symm
 rw [d11 hqodd (by omega) χ r]
 unfold d124
 dsimp only
 simp only [natCast_mod,cast_add,cast_mul,cast_ofNat,
  d48 hqodd hq512 hP3 χ chiNat hchi r,
  d44 hq512 hP3 hPlt hqneP χ chiNat hchi r,
  d93 hPlt q hqP,hchi 2 hq2]
 unfold d121
 simp only [false_eq_true,↓reduceIte]
 ring
private lemma d32 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hq512:q ≤ 256) (hP5:5 ≤ P) (hPlt:P < 65536) (hqneP:q≠P)
  (χ:d115 q P) (chiNat:ℕ->ℕ)
  (hchi:∀ x < q,(chiNat x:ZMod P)=χ.toFun (x:ZMod q)) (r:ℕ) :
  let F0:=d108 P q fun u=>chiNat ((u*u)%q)
  let Kr:=d108 P q fun z=>chiNat (((z*z+2*r*z)%q+q-1)%q)
  let invM12:=(12*d123 q (P-2) P)%P
  let Mp:=q%P
  let r2:=(2*r)%q
  let m6:=(6*Mp)%P
  let m12:=(12*Mp)%P
  let R:=(2*r)%q
  ((∑ w∈Finset.range q,d111 q r P chiNat F0 Kr invM12 Mp r2 m6 m12 R w:ℕ):ZMod P) =
   3*sumDt χ false r+12*(q:ZMod P)⁻¹*d118 χ false r+12*d119 χ false r:=by
 intro F0 Kr invM12 Mp r2 m6 m12 R
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have hqP:(q:ZMod P)≠0:=by
  intro h;have hd:=(natCast_eq_zero_iff q P).mp h
  rcases hq.eq_one_or_self_of_dvd P hd with h1 | heq
  · have:=hP.two_le;omega
  · exact hqneP heq.symm
 have hFK:=d94 hq512 χ chiNat hchi r
 have hinvq:=d93 hPlt q hqP
 have hinvM12:(invM12:ZMod P)=12*(q:ZMod P)⁻¹:=by simp only [invM12,natCast_mod,cast_mul,cast_ofNat,hinvq]
 have hMp:(Mp:ZMod P)=(q:ZMod P):=by simp [Mp]
 have hm6:(m6:ZMod P)=6*(q:ZMod P):=by simp [m6,hMp]
 have hm12:(m12:ZMod P)=12*(q:ZMod P):=by simp [m12,hMp]
 have hW:∀ w∈Finset.range q,
   ((d111 q r P chiNat F0 Kr invM12 Mp r2 m6 m12 R w:ℕ):ZMod P) =
   ∑ s∈Finset.range q,∑ u∈Finset.range q,
    let a1:=if s=0 then q else s
    let c:=(r2*a1+q-w)%q
    let b:=(u+q-s)%q
    χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
     (12*(q:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
     if c < R then
      3*(2*(a1:ZMod P)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
      12*((a1:ZMod P)-(b:ZMod P))
     else 0):=fun w hw=>by
  have hwlt:=Finset.mem_range.mp hw
  unfold d111
  dsimp only
  rw [natCast_mod,cast_add,cast_add,cast_mul,cast_mul,
   natCast_mod,natCast_mod,natCast_mod,
   d4 _ 9 0 q (by omega),
   d4 _ 9 0 q (by omega),
   d4 _ 9 0 q (by omega),
   d5 _ _ 9 0 q (by omega)]
  simp only [zero_add,cast_sum,cast_mul]
  have hfw:∀ u:ℕ,
    (chiNat ((u*u+2*r*w%q*u+(q-w*w%q))%q):ZMod P) =
    χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2):=fun u=>by
   rw [hchi _ (mod_lt _ hq.pos),natCast_mod]
   congr 1
   have hwwle:w*w%q ≤ q:=(mod_lt _ hq.pos).le
   simp only [cast_add,cast_mul,d50 hwwle,natCast_mod,natCast_self]
   push_cast;ring
  have hT0:((if (w==0)=true then F0 else chiNat (w*w%q)*Kr%P:ℕ):ZMod P) =
    ∑ u∈Finset.range q,
     χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2):=by
   have hsum_q:(∑ u∈Finset.range q,
     χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2)) =
     quadF χ (r:ZMod q) (w:ZMod q):=by
    unfold quadF;rw [← d31]
   rw [hsum_q]
   by_cases h0:w=0
   · subst h0;simp [F0,hFK.1]
   ·
    have hbeq:(w==0)=false:=beq_false_of_ne h0
    simp only [hbeq,false_eq_true,↓reduceIte,natCast_mod,cast_mul]
    dsimp only [Kr];rw [hFK.2,hchi _ (mod_lt _ hq.pos),natCast_mod]
    have hw_ne:(w:ZMod q)≠0:=by
     intro h;have hd:=(natCast_eq_zero_iff w q).mp h
     have:=Nat.le_of_dvd (by omega) hd;omega
    rw [d73 χ (r:ZMod q) (w:ZMod q) hw_ne];push_cast;ring
  rw [hT0]
  simp_rw [hfw]
  rw [sum_mul,sum_mul]
  simp_rw [mul_sum,← sum_add_distrib]
  conv_lhs=>rw [sum_comm]
  refine sum_congr rfl fun s hs=>?_
  have hslt:=Finset.mem_range.mp hs
  refine sum_congr rfl fun u hu=>?_
  have hult:=Finset.mem_range.mp hu
  have hMp_lt:Mp < P:=mod_lt _ hP.pos
  have hsp_lt:s%P < P:=mod_lt _ hP.pos
  simp only [beq_iff_eq]
  set a1:=if s=0 then q else s
  set c:=(r2*a1+q-w)%q
  set b:=(u+q-s)%q
  have hb_P:(b:ZMod P)=(u:ZMod P)-(s:ZMod P)+(if u < s then (q:ZMod P) else 0):=by
   by_cases hlt:u < s
   ·
    rw [if_pos hlt]
    have hbmod:b=u+q-s:=mod_eq_of_lt (by omega)
    rw [hbmod,d50 (by omega:s ≤ u+q)];push_cast;ring
   ·
    rw [if_neg hlt,add_zero]
    have hbmod:b=u-s:=by
     dsimp only [b]
     rw [show u+q-s=(u-s)+q by omega,add_mod_right,mod_eq_of_lt (by omega)]
    rw [hbmod,d50 (by omega:s ≤ u)]
  have hcP_lt:c%P < P:=mod_lt _ hP.pos
  have h12P_lt:12%P < P:=mod_lt _ hP.pos
  have hm12_lt:m12 < P:=mod_lt _ hP.pos
  have hinvMc_lt:invM12*c%P < P:=mod_lt _ hP.pos
  have hsub1:Mp ≤ 2*a1+P:=by omega
  have hsub2:Mp ≤ 3*P-2*(s%P):=by omega
  have hsub3:2*(s%P) ≤ 3*P:=by omega
  have hsub4:12*(c%P) ≤ 12*P:=by omega
  have hsub5:12%P ≤ (P-invM12*c%P)+6*(2*a1+P-Mp)+P:=by omega
  have hsub6:m12 ≤ (12*P-12*(c%P))+m6*(2*a1+P-Mp)+P:=by omega
  by_cases hcR:c < R <;> by_cases hus:u < s
  ·
   simp only [hcR,hus,↓reduceIte,hb_P,cast_add,cast_mul,cast_ofNat,hfw,
    d50 hsub5,d50 hsub6,d50 hsub1,d50 hsub2,
    d50 hsub3,d50 hsub4,d50 hinvMc_lt.le,
    natCast_mod,natCast_self,hinvM12,hMp,hm6,hm12]
   field_simp [hqP];ring
  ·
   simp only [hcR,hus,↓reduceIte,hb_P,cast_zero,add_zero,cast_add,cast_mul,cast_ofNat,
    d50 hsub5,d50 hsub1,d50 hsub2,
    d50 hsub3,d50 hinvMc_lt.le,
    natCast_mod,natCast_self,hinvM12,hMp]
   ring
  ·
   simp only [hcR,hus,↓reduceIte,hb_P,add_zero,cast_add,cast_mul,cast_ofNat,hfw,
    d50 hsub4,d50 hinvMc_lt.le,
    natCast_mod,natCast_self,hinvM12]
   field_simp [hqP];ring
  ·
   simp only [hcR,hus,↓reduceIte,hb_P,cast_zero,add_zero,cast_add,cast_mul,cast_ofNat,
    d50 hinvMc_lt.le,natCast_mod,natCast_self,hinvM12]
   ring
 rw [cast_sum,sum_congr rfl hW]
 rw [sum_comm]
 have hswap:(∑ s∈Finset.range q,∑ w∈Finset.range q,∑ u∈Finset.range q,
   let a1:=if s=0 then q else s
   let c:=(r2*a1+q-w)%q
   let b:=(u+q-s)%q
   χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
    (12*(q:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
    if c < R then
     3*(2*(a1:ZMod P)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
     12*((a1:ZMod P)-(b:ZMod P))
    else 0)) =
   ∑ a∈Finset.range q,∑ b∈Finset.range q,∑ c∈Finset.range q,
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     (12*(q:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)) +
     if c < R then
      3*(2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
      12*((a:ZMod P)+1-(b:ZMod P))
     else 0):=by
  refine sum_bij (fun s _=>(if s=0 then q else s)-1)
   (fun s hs=>Finset.mem_range.mpr (by have:=Finset.mem_range.mp hs;split_ifs <;> omega))
   (fun s₁ hs₁ s₂ hs₂ h=>by
    have:=Finset.mem_range.mp hs₁;have:=Finset.mem_range.mp hs₂
    by_cases h1:s₁=0 <;> by_cases h2:s₂=0 <;> simp [h1,h2] at h <;> omega)
   (fun a ha=>by
    have halt:=Finset.mem_range.mp ha
    refine ⟨(a+1)%q,Finset.mem_range.mpr (mod_lt _ hq.pos),?_⟩
    by_cases hl:a+1=q
    · rw [hl,Nat.mod_self];simp;omega
    · rw [mod_eq_of_lt (by omega:a+1 < q),if_neg (by omega)];omega)
   (fun s hs=>by
    have hslt:=Finset.mem_range.mp hs
    rw [sum_comm]
    set a:=(if s=0 then q else s)-1
    have ha1:a+1=if s=0 then q else s:=by dsimp only [a];split_ifs <;> omega
    have hs_mod:(a+1)%q=s:=by
     rw [ha1];by_cases h0:s=0
     · subst h0;simp
     · rw [if_neg h0,mod_eq_of_lt hslt]
    refine sum_bij (fun u _=>(u+q-s)%q)
     (fun u _=>Finset.mem_range.mpr (mod_lt _ hq.pos))
     (fun u₁ hu₁ u₂ hu₂ h=>by
      have h1:=Finset.mem_range.mp hu₁;have h2:=Finset.mem_range.mp hu₂
      have hz:((u₁+q-s:ℕ):ZMod q)=((u₂+q-s:ℕ):ZMod q):=by rw [← natCast_mod,← natCast_mod (u₂+q-s),h]
      rw [d50 (by omega:s ≤ u₁+q),d50 (by omega:s ≤ u₂+q)] at hz
      have hu_eq:(u₁:ZMod q)=(u₂:ZMod q):=by push_cast at hz;linear_combination hz
      have:=congrArg ZMod.val hu_eq
      rwa [val_natCast_of_lt h1,val_natCast_of_lt h2] at this)
     (fun b hb=>by
      have hblt:=Finset.mem_range.mp hb
      refine ⟨(s+b)%q,Finset.mem_range.mpr (mod_lt _ hq.pos),?_⟩
      have hz:(((s+b)%q+q-s:ℕ):ZMod q)=(b:ZMod q):=by
       rw [d50 (by omega:s ≤ (s+b)%q+q),cast_add,natCast_mod,natCast_self]
       push_cast;ring
      have:=congrArg ZMod.val hz
      rwa [val_natCast,val_natCast_of_lt hblt] at this)
     (fun u hu=>by
      have hult:=Finset.mem_range.mp hu
      set b:=(u+q-s)%q
      have hu_q:(u:ZMod q)=((a+b+1:ℕ):ZMod q):=by
       have hb_q:(b:ZMod q)=(u:ZMod q)-(s:ZMod q):=by
        dsimp only [b];rw [natCast_mod,d50 (by omega:s ≤ u+q),cast_add,natCast_self];ring
       have ha_q:((a+1:ℕ):ZMod q)=(s:ZMod q):=by rw [← hs_mod,natCast_mod]
       push_cast at ha_q ⊢;rw [hb_q];linear_combination -ha_q
      refine sum_bij (fun w _=>(r2*(a+1)+q-w)%q)
       (fun w _=>Finset.mem_range.mpr (mod_lt _ hq.pos))
       (fun w₁ hw₁ w₂ hw₂ h=>by
        have h1:=Finset.mem_range.mp hw₁;have h2:=Finset.mem_range.mp hw₂
        have hz:((r2*(a+1)+q-w₁:ℕ):ZMod q)=((r2*(a+1)+q-w₂:ℕ):ZMod q):=by rw [← natCast_mod,← natCast_mod (r2*(a+1)+q-w₂),h]
        rw [d50 (by omega:w₁ ≤ r2*(a+1)+q),d50 (by omega:w₂ ≤ r2*(a+1)+q)] at hz
        have hw_eq:(w₁:ZMod q)=(w₂:ZMod q):=by push_cast at hz;linear_combination -hz
        have:=congrArg ZMod.val hw_eq
        rwa [val_natCast_of_lt h1,val_natCast_of_lt h2] at this)
       (fun c hc=>by
        have hclt:=Finset.mem_range.mp hc
        refine ⟨(r2*(a+1)+q-c)%q,Finset.mem_range.mpr (mod_lt _ hq.pos),?_⟩
        have hz:((r2*(a+1)+q-(r2*(a+1)+q-c)%q:ℕ):ZMod q)=(c:ZMod q):=by
         have hlt1:(r2*(a+1)+q-c)%q < q:=mod_lt _ hq.pos
         rw [d50 (by omega:(r2*(a+1)+q-c)%q ≤ r2*(a+1)+q),
          natCast_mod,d50 (by omega:c ≤ r2*(a+1)+q)]
         push_cast;ring
        have:=congrArg ZMod.val hz
        rwa [val_natCast,val_natCast_of_lt hclt] at this)
       (fun w hw=>by
        have hwlt:=Finset.mem_range.mp hw
        rw [← ha1]
        have hc_q:(((r2*(a+1)+q-w)%q:ℕ):ZMod q)=2*(r:ZMod q)*((a:ZMod q)+1)-(w:ZMod q):=by
         rw [natCast_mod,d50 (by omega:w ≤ r2*(a+1)+q),
          cast_add,cast_mul,natCast_self]
         simp only [r2,natCast_mod];push_cast;ring
        have hcn:(u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2 =
          ((coneNormZ r a b (((r2*(a+1)+q-w)%q:ℕ):ℤ):ℤ):ZMod q):=by
         simp only [coneNormZ,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,
          Int.cast_ofNat,Int.cast_one,Int.cast_natCast]
         rw [hu_q,hc_q];push_cast;ring
        rw [hcn];push_cast;rfl)))
 rw [hswap]
 unfold sumDt d118 d119
 simp only [false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or]
 have hR_le:R ≤ q:=(mod_lt _ hq.pos).le
 have hsplit_c:∀ a b:ℕ,
   (∑ c∈Finset.range q,
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     (12*(q:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)) +
     if c < R then
      3*(2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
      12*((a:ZMod P)+1-(b:ZMod P))
     else 0)) =
   3*(∑ c∈Finset.range R,χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      ((2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)))) +
   12*(q:ZMod P)⁻¹*(∑ c∈Finset.range q,χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P))) +
   12*(∑ c∈Finset.range R,χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))):=fun a b=>by
  have h1:(∑ c∈Finset.range q,
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     (12*(q:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)) +
     if c < R then
      3*(2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
      12*((a:ZMod P)+1-(b:ZMod P))
     else 0)) =
    (∑ c∈Finset.range q,
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (12*(q:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)))) +
    (∑ c∈Finset.range q,
     if c < R then
      χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
       (3*(2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
       12*((a:ZMod P)+1-(b:ZMod P)))
     else 0):=by
   rw [← sum_add_distrib]
   exact sum_congr rfl fun c _=>by split_ifs <;> ring
  have h2:(∑ c∈Finset.range q,
    if c < R then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (3*(2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
      12*((a:ZMod P)+1-(b:ZMod P)))
    else 0) =
    ∑ c∈Finset.range R,
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (3*(2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
      12*((a:ZMod P)+1-(b:ZMod P))):=by
   conv_lhs=>arg 1;rw [show q=R+(q-R) by omega]
   rw [sum_range_add]
   conv_lhs=>arg 2;rw [sum_eq_zero (fun c _=>if_neg (by omega))]
   rw [add_zero]
   exact sum_congr rfl fun c hc=>if_pos (Finset.mem_range.mp hc)
  rw [h1,h2]
  simp_rw [mul_sum]
  have hRsplit:(∑ c∈Finset.range R,
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     (3*(2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
     12*((a:ZMod P)+1-(b:ZMod P)))) =
    (∑ c∈Finset.range R,3*(χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     ((2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P))))) +
    (∑ c∈Finset.range R,12*(χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)))):=by
   rw [← sum_add_distrib];exact sum_congr rfl fun c _=>by ring
  have hqeq:(∑ c∈Finset.range q,
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     (12*(q:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)))) =
    ∑ c∈Finset.range q,12*(q:ZMod P)⁻¹ *
     (χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P))) :=
   sum_congr rfl fun c _=>by ring
  rw [hRsplit,hqeq];ring
 simp_rw [hsplit_c,sum_add_distrib,← mul_sum]
 rfl
set_option maxHeartbeats 600000 in
private lemma d33 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hqodd:Odd q) (hq512:q ≤ 256) (hP5:5 ≤ P) (hPlt:P < 65536) (hqneP:q≠P)
  (χ:d115 q P) (chiNat:ℕ->ℕ)
  (hchi:∀ x < q,(chiNat x:ZMod P)=χ.toFun (x:ZMod q))
  (r:ℕ) (hrq:r < q) :
  let F0:=d108 P q fun u=>chiNat ((u*u)%q)
  let Kr:=d108 P q fun z=>chiNat (((z*z+2*r*z)%q+q-1)%q)
  let invM12:=(12*d123 (2*q) (P-2) P)%P
  let Mp:=(2*q)%P
  let r2:=(2*r)%q
  let m6:=(6*Mp)%P
  let m12:=(12*Mp)%P
  let R:=2*r
  ((∑ w∈Finset.range q,
    (d112 q r P chiNat F0 Kr invM12 Mp r2 m6 m12 R 0 w +
    d112 q r P chiNat F0 Kr invM12 Mp r2 m6 m12 R 1 w):ℕ):ZMod P) =
   3*sumDt χ true r+12*((2*q:ℕ):ZMod P)⁻¹*d118 χ true r+12*d119 χ true r:=by
 intro F0 Kr invM12 Mp r2 m6 m12 R
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have h2ne:=d42 (P:=P) (by omega)
 have hqP:(q:ZMod P)≠0:=by
  intro h;have hd:=(natCast_eq_zero_iff q P).mp h
  rcases hq.eq_one_or_self_of_dvd P hd with h1 | heq
  · have:=hP.two_le;omega
  · exact hqneP heq.symm
 have h2qP:((2*q:ℕ):ZMod P)≠0:=by push_cast;exact mul_ne_zero h2ne hqP
 have hFK:=d94 hq512 χ chiNat hchi r
 have hinv2q:=d93 hPlt (2*q) h2qP
 have hinvM12:(invM12:ZMod P)=12*((2*q:ℕ):ZMod P)⁻¹:=by simp only [invM12,natCast_mod,cast_mul,cast_ofNat,hinv2q]
 set M:=2*q
 have hMp:(Mp:ZMod P)=(M:ZMod P):=by simp [Mp,M]
 have hm6:(m6:ZMod P)=6*(M:ZMod P):=by simp [m6,hMp]
 have hm12:(m12:ZMod P)=12*(M:ZMod P):=by simp [m12,hMp]
 have hq2ne:(2:ZMod q)≠0:=by
  intro h;have hd:=(natCast_eq_zero_iff 2 q).mp (by simpa using h)
  rcases hqodd with ⟨m,hm⟩;have:=Nat.le_of_dvd (by decide) hd;have:=hq.two_le;omega
 have hWpar:∀ (par:ℕ),par < 2->∀ w∈Finset.range q,
   ((d112 q r P chiNat F0 Kr invM12 Mp r2 m6 m12 R par w:ℕ):ZMod P) =
   ∑ s∈Finset.range M,∑ k∈Finset.range q,
    let u:=2*k+par
    let a1:=if s=0 then M else s
    let c0:=(r2*a1+q-w)%q
    let c:=if c0%2=par then c0 else c0+q
    let b:=(u+M-s)%M
    χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
     (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
     if c < R then
      3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
      12*((a1:ZMod P)-(b:ZMod P))
     else 0):=fun par hpar w hw=>by
  have hwlt:=Finset.mem_range.mp hw
  unfold d112
  dsimp only
  rw [natCast_mod,cast_add,cast_add,cast_add,cast_mul,cast_mul,
   natCast_mod,natCast_mod,natCast_mod,
   d4 _ 9 0 q (by omega),
   d4 _ 9 0 q (by omega),
   d4 _ 9 0 q (by omega),
   d5 _ _ 9 0 q (by omega)]
  have hdiag_eq:((if (par==0)=true then
    d81 (fun k=>chiNat (((2*k+par)*(2*k+par)+2*r*w%q*(2*k+par)+(q-w*w%q))%q) *
     (let a1:=if (2*k+1==0)=true then 2*q else 2*k+1
     let c0:=(r2*a1+q-w)%q
     let c:=if (c0%2==par)=true then c0 else c0+q
     let base:=12*P-12*(c%P)
     if c < R then base+m6*(2*(a1%P)+P-Mp)+P-m12 else base)) 9 0 q
    else 0:ℕ):ZMod P) =
    ∑ k∈Finset.range q,
     (chiNat (((2*k+par)*(2*k+par)+2*r*w%q*(2*k+par)+(q-w*w%q))%q):ZMod P) *
     (if par=0 then
      ((let a1:=if (2*k+1==0)=true then 2*q else 2*k+1
       let c0:=(r2*a1+q-w)%q
       let c:=if (c0%2==par)=true then c0 else c0+q
       let base:=12*P-12*(c%P)
       if c < R then base+m6*(2*(a1%P)+P-Mp)+P-m12 else base:ℕ):ZMod P)
     else 0):=by
   by_cases hp0:par=0
   · subst hp0;simp [d4 _ 9 0 q (by omega)]
   ·
    have hbeq:(par==0)=false:=beq_false_of_ne hp0
    simp [hp0,hbeq]
  rw [hdiag_eq]
  simp only [zero_add,cast_sum,cast_mul,cast_add]
  have hfwK:∀ k:ℕ,
    (chiNat (((2*k+par)*(2*k+par)+2*r*w%q*(2*k+par)+(q-w*w%q))%q):ZMod P) =
    χ.toFun (((2*k+par:ℕ):ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*((2*k+par:ℕ):ZMod q)-(w:ZMod q)^2):=fun k=>by
   rw [hchi _ (mod_lt _ hq.pos),natCast_mod]
   congr 1
   have hwwle:w*w%q ≤ q:=(mod_lt _ hq.pos).le
   simp only [cast_add,cast_mul,d50 hwwle,natCast_mod,natCast_self]
   push_cast;ring
  have hT0:((if (w==0)=true then F0 else chiNat (w*w%q)*Kr%P:ℕ):ZMod P) =
    ∑ k∈Finset.range q,
     χ.toFun (((2*k+par:ℕ):ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*((2*k+par:ℕ):ZMod q)-(w:ZMod q)^2):=by
   have hsum_q:(∑ k∈Finset.range q,
     χ.toFun (((2*k+par:ℕ):ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*((2*k+par:ℕ):ZMod q)-(w:ZMod q)^2)) =
     quadF χ (r:ZMod q) (w:ZMod q):=by
    have hbij:Function.Bijective (fun x:ZMod q=>2*x+(par:ZMod q)) :=
     ((add_left_injective (par:ZMod q)).comp (mul_right_injective₀ hq2ne)).bijective_of_finite
    unfold quadF
    rw [← (Equiv.sum_comp (Equiv.ofBijective _ hbij) (fun u=>χ.toFun (u^2+2*(r:ZMod q)*(w:ZMod q)*u-(w:ZMod q)^2))),
     ← d31]
    exact sum_congr rfl fun k _=>by simp only [Equiv.ofBijective_apply];congr 1;push_cast;ring
   rw [hsum_q]
   by_cases h0:w=0
   · subst h0;simp [F0,hFK.1]
   ·
    have hbeq:(w==0)=false:=beq_false_of_ne h0
    simp only [hbeq,false_eq_true,↓reduceIte,natCast_mod,cast_mul]
    dsimp only [Kr];rw [hFK.2,hchi _ (mod_lt _ hq.pos),natCast_mod]
    have hw_ne:(w:ZMod q)≠0:=by
     intro h;have hd:=(natCast_eq_zero_iff w q).mp h
     have:=Nat.le_of_dvd (by omega) hd;omega
    rw [d73 χ (r:ZMod q) (w:ZMod q) hw_ne];push_cast;ring
  have hpair_sum:∀ (n:ℕ) (F:ℕ->ZMod P),(∑ s∈Finset.range (2*n),F s)=∑ j∈Finset.range n,(F (2*j)+F (2*j+1)):=by
   intro n F
   induction n with
   | zero=>simp
   | succ m ih =>
    rw [show 2*(m+1)=(2*m+1)+1 by ring,sum_range_succ,sum_range_succ,
     sum_range_succ,ih];ring
  rw [hT0]
  simp_rw [hfwK]
  conv_rhs=>rw [sum_comm]
  have hrhs_pair:∀ k∈Finset.range q,
    (∑ s∈Finset.range M,
     let u:=2*k+par
     let a1:=if s=0 then M else s
     let c0:=(r2*a1+q-w)%q
     let c:=if c0%2=par then c0 else c0+q
     let b:=(u+M-s)%M
     χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
      (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
      if c < R then
       3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a1:ZMod P)-(b:ZMod P))
      else 0)) =
    ∑ j∈Finset.range q,
     ((let u:=2*k+par
      let a1:=if 2*j=0 then M else 2*j
      let c0:=(r2*a1+q-w)%q
      let c:=if c0%2=par then c0 else c0+q
      let b:=(u+M-2*j)%M
      χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
       (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
       if c < R then
        3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
        12*((a1:ZMod P)-(b:ZMod P))
       else 0)) +
     (let u:=2*k+par
      let a1:=if 2*j+1=0 then M else 2*j+1
      let c0:=(r2*a1+q-w)%q
      let c:=if c0%2=par then c0 else c0+q
      let b:=(u+M-(2*j+1))%M
      χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
       (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
       if c < R then
        3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
        12*((a1:ZMod P)-(b:ZMod P))
       else 0))):=fun k _=>hpair_sum q _
  simp only [cast_add,cast_mul] at hrhs_pair
  conv_rhs=>rw [sum_congr rfl hrhs_pair]
  have hdiag2:(∑ k∈Finset.range q,
    χ.toFun (((2*k+par:ℕ):ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*((2*k+par:ℕ):ZMod q)-(w:ZMod q)^2) *
    (if par=0 then
     ((let a1:=if (2*k+1==0)=true then 2*q else 2*k+1
      let c0:=(r2*a1+q-w)%q
      let c:=if (c0%2==par)=true then c0 else c0+q
      let base:=12*P-12*(c%P)
      if c < R then base+m6*(2*(a1%P)+P-Mp)+P-m12 else base:ℕ):ZMod P)
    else 0)) =
    ∑ k∈Finset.range q,∑ j∈Finset.range q,
     if j=k ∧ par=0 then
      χ.toFun (((2*k+par:ℕ):ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*((2*k+par:ℕ):ZMod q)-(w:ZMod q)^2) *
      ((let a1:=if (2*j+1==0)=true then 2*q else 2*j+1
       let c0:=(r2*a1+q-w)%q
       let c:=if (c0%2==par)=true then c0 else c0+q
       let base:=12*P-12*(c%P)
       if c < R then base+m6*(2*(a1%P)+P-Mp)+P-m12 else base:ℕ):ZMod P)
     else 0:=by
   refine sum_congr rfl fun k hk=>?_
   rw [Finset.sum_eq_single k]
   · by_cases hp0:par=0 <;> simp [hp0]
   · intro j _ hne;simp [hne]
   · intro hk';exact absurd hk hk'
  rw [hdiag2,sum_mul,sum_mul]
  simp_rw [mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k hk=>?_
  have hklt:=Finset.mem_range.mp hk
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j hj=>?_
  have hjlt:=Finset.mem_range.mp hj
  have hpt:∀ (s:ℕ),s < M →
    let u:=2*k+par
    let a1:=if s=0 then M else s
    let c0:=(r2*a1+q-w)%q
    let c:=if c0%2=par then c0 else c0+q
    let b:=(u+M-s)%M
    let h0Nat:ℕ :=
     let base:=invM12*c*(a1+s)
     if c < R then base+3*(2*(a1%P)+P-Mp)*(3*P-2*(s%P)-Mp)+12*(a1+s) else base
    let h1Nat:ℕ :=
     let base:=P-invM12*c%P
     if c < R then base+6*(2*(a1%P)+P-Mp)+P-12%P else base
    let gNat:ℕ :=
     let base:=12*P-12*(c%P)
     if c < R then base+m6*(2*(a1%P)+P-Mp)+P-m12 else base
    (h0Nat:ZMod P)+(u:ZMod P)*(h1Nat:ZMod P)+(if u < s then (gNat:ZMod P) else 0) =
    12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
     if c < R then
      3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
      12*((a1:ZMod P)-(b:ZMod P))
     else 0:=fun s hslt=>by
   dsimp only
   set u:=2*k+par
   have hult:u < M:=by omega
   set a1:=if s=0 then M else s
   set c0:=(r2*a1+q-w)%q
   set c:=if c0%2=par then c0 else c0+q
   set b:=(u+M-s)%M
   have hb_P:(b:ZMod P)=(u:ZMod P)-(s:ZMod P)+(if u < s then (M:ZMod P) else 0):=by
    by_cases hlt:u < s
    ·
     rw [if_pos hlt]
     have hbmod:b=u+M-s:=mod_eq_of_lt (by omega)
     rw [hbmod,d50 (by omega:s ≤ u+M)];push_cast;ring
    ·
     rw [if_neg hlt,add_zero]
     have hbmod:b=u-s:=by
      dsimp only [b]
      rw [show u+M-s=(u-s)+M by omega,add_mod_right,mod_eq_of_lt (by omega)]
     rw [hbmod,d50 (by omega:s ≤ u)]
   have hMp_lt:Mp < P:=mod_lt _ hP.pos
   have hsp_lt:s%P < P:=mod_lt _ hP.pos
   have hcP_lt:c%P < P:=mod_lt _ hP.pos
   have h12P_lt:12%P < P:=mod_lt _ hP.pos
   have hm12_lt:m12 < P:=mod_lt _ hP.pos
   have hinvMc_lt:invM12*c%P < P:=mod_lt _ hP.pos
   have hsub1:Mp ≤ 2*(a1%P)+P:=by omega
   have hsub2:Mp ≤ 3*P-2*(s%P):=by omega
   have hsub3:2*(s%P) ≤ 3*P:=by omega
   have hsub4:12*(c%P) ≤ 12*P:=by omega
   have hsub5:12%P ≤ (P-invM12*c%P)+6*(2*(a1%P)+P-Mp)+P:=by omega
   have hsub6:m12 ≤ (12*P-12*(c%P))+m6*(2*(a1%P)+P-Mp)+P:=by omega
   by_cases hcR:c < R <;> by_cases hus:u < s
   ·
    simp only [hcR,hus,↓reduceIte,hb_P,cast_add,cast_mul,cast_ofNat,
     d50 hsub5,d50 hsub6,d50 hsub1,d50 hsub2,
     d50 hsub3,d50 hsub4,d50 hinvMc_lt.le,
     natCast_mod,natCast_self,hinvM12,hMp,hm6,hm12]
    field_simp [h2qP];ring
   ·
    simp only [hcR,hus,↓reduceIte,hb_P,add_zero,cast_add,cast_mul,cast_ofNat,
     d50 hsub5,d50 hsub1,d50 hsub2,
     d50 hsub3,d50 hinvMc_lt.le,
     natCast_mod,natCast_self,hinvM12,hMp]
    ring
   ·
    simp only [hcR,hus,↓reduceIte,hb_P,add_zero,cast_add,cast_mul,cast_ofNat,
     d50 hsub4,d50 hinvMc_lt.le,
     natCast_mod,natCast_self,hinvM12]
    field_simp [h2qP];ring
   ·
    simp only [hcR,hus,↓reduceIte,hb_P,add_zero,cast_add,cast_mul,
     d50 hinvMc_lt.le,natCast_mod,natCast_self,hinvM12]
    ring
  have hpt0:=hpt (2*j) (by omega)
  have hpt1:=hpt (2*j+1) (by omega)
  have hlt0:(2*k+par < 2*j) ↔ (k < j):=by omega
  have hlt1:(2*k+par < 2*j+1) ↔ (k < j ∨ (j=k ∧ par=0)):=by omega
  have hbeq_eq:∀ n:ℕ,((n==0)=true) ↔ n=0:=fun n=>beq_iff_eq
  have hpar_beq:∀ n:ℕ,((n%2==par)=true) ↔ n%2=par:=fun n=>beq_iff_eq
  simp only [hbeq_eq,hpar_beq] at hpt0 hpt1 ⊢
  rw [← hpt0,← hpt1]
  by_cases hkj:k < j
  ·
   have hjk:¬(j=k ∧ par=0):=by omega
   simp only [hkj,hjk,hlt0.mpr hkj,hlt1.mpr (Or.inl hkj),↓reduceIte,
    cast_add,cast_mul,hfwK,add_zero]
   ring
  ·
   have hn0:¬(2*k+par < 2*j):=mt hlt0.mp hkj
   by_cases hdiag_cond:j=k ∧ par=0
   ·
    have hlt1':2*k+par < 2*j+1:=hlt1.mpr (Or.inr hdiag_cond)
    rw [if_neg hkj,if_pos hdiag_cond,if_neg hn0,if_pos hlt1']
    simp only [cast_add,cast_mul,cast_zero,add_zero]
    ring
   ·
    have hn1:¬(2*k+par < 2*j+1):=by rw [hlt1];tauto
    simp only [hkj,hn0,hdiag_cond,hn1,↓reduceIte,
     cast_add,cast_mul,cast_zero,add_zero]
    ring
 rw [cast_sum]
 have hsum_w:(∑ w∈Finset.range q,
   ((d112 q r P chiNat F0 Kr invM12 Mp r2 m6 m12 R 0 w +
    d112 q r P chiNat F0 Kr invM12 Mp r2 m6 m12 R 1 w:ℕ):ZMod P)) =
   ∑ par∈Finset.range 2,∑ w∈Finset.range q,∑ s∈Finset.range M,∑ k∈Finset.range q,
    let u:=2*k+par
    let a1:=if s=0 then M else s
    let c0:=(r2*a1+q-w)%q
    let c:=if c0%2=par then c0 else c0+q
    let b:=(u+M-s)%M
    χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
     (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
     if c < R then
      3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
      12*((a1:ZMod P)-(b:ZMod P))
     else 0):=by
  rw [sum_range_succ,Finset.sum_range_one,← sum_add_distrib]
  refine sum_congr rfl fun w hw=>?_
  rw [cast_add,hWpar 0 (by decide) w hw,hWpar 1 (by decide) w hw]
 rw [hsum_w]
 have hreord:(∑ par∈Finset.range 2,∑ w∈Finset.range q,∑ s∈Finset.range M,∑ k∈Finset.range q,
   let u:=2*k+par
   let a1:=if s=0 then M else s
   let c0:=(r2*a1+q-w)%q
   let c:=if c0%2=par then c0 else c0+q
   let b:=(u+M-s)%M
   χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
    (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
    if c < R then
     3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
     12*((a1:ZMod P)-(b:ZMod P))
    else 0)) =
   ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,
    if (a+b+1+c)%2=0 then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)) +
      if c < R then
       3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a:ZMod P)+1-(b:ZMod P))
      else 0)
    else 0:=by
  have hsw1:∀ par:ℕ,
    (∑ w∈Finset.range q,∑ s∈Finset.range M,∑ k∈Finset.range q,
     let u:=2*k+par
     let a1:=if s=0 then M else s
     let c0:=(r2*a1+q-w)%q
     let c:=if c0%2=par then c0 else c0+q
     let b:=(u+M-s)%M
     χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
      (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
      if c < R then
       3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a1:ZMod P)-(b:ZMod P))
      else 0)) =
    ∑ s∈Finset.range M,∑ k∈Finset.range q,∑ w∈Finset.range q,
     let u:=2*k+par
     let a1:=if s=0 then M else s
     let c0:=(r2*a1+q-w)%q
     let c:=if c0%2=par then c0 else c0+q
     let b:=(u+M-s)%M
     χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
      (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
      if c < R then
       3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a1:ZMod P)-(b:ZMod P))
      else 0):=fun par=>by
   rw [sum_comm]
   exact sum_congr rfl fun s _=>sum_comm
  simp_rw [hsw1]
  rw [sum_comm]
  have hMpos:0 < M:=mul_pos two_pos hq.pos
  refine sum_bij (fun s _=>(if s=0 then M else s)-1)
   (fun s hs=>Finset.mem_range.mpr (by have:=Finset.mem_range.mp hs;split_ifs <;> omega))
   (fun s₁ hs₁ s₂ hs₂ h=>by
    have:=Finset.mem_range.mp hs₁;have:=Finset.mem_range.mp hs₂
    by_cases h1:s₁=0 <;> by_cases h2:s₂=0 <;> simp [h1,h2] at h <;> omega)
   (fun a ha=>by
    have halt:=Finset.mem_range.mp ha
    refine ⟨(a+1)%M,Finset.mem_range.mpr (mod_lt _ hMpos),?_⟩
    by_cases hl:a+1=M
    · rw [hl,Nat.mod_self];simp;omega
    · rw [mod_eq_of_lt (by omega:a+1 < M),if_neg (by omega)];omega)
   (fun s hs=>by
    have hslt:=Finset.mem_range.mp hs
    set a:=(if s=0 then M else s)-1
    have ha1:a+1=if s=0 then M else s:=by dsimp only [a];split_ifs <;> omega
    have hs_mod:(a+1)%M=s:=by
     rw [ha1];by_cases h0:s=0
     · subst h0;simp
     · rw [if_neg h0,mod_eq_of_lt hslt]
    have hu_merge:∀ (n:ℕ) (F:ℕ->ZMod P),(∑ par∈Finset.range 2,∑ k∈Finset.range n,F (2*k+par)) =
      ∑ u∈Finset.range (2*n),F u:=by
     intro n F
     rw [sum_range_succ,Finset.sum_range_one,← sum_add_distrib]
     symm
     induction n with
     | zero=>simp
     | succ m ih =>
      rw [show 2*(m+1)=(2*m+1)+1 by ring,sum_range_succ,sum_range_succ,
       sum_range_succ,ih];ring
    let Fu (u:ℕ):ZMod P:=∑ w∈Finset.range q,
     let a1:=if s=0 then M else s
     let c0:=(r2*a1+q-w)%q
     let c:=if c0%2=u%2 then c0 else c0+q
     let b:=(u+M-s)%M
     χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
      (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
      if c < R then
       3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a1:ZMod P)-(b:ZMod P))
      else 0)
    have hpar_eq:∀ par∈Finset.range 2,∀ k∈Finset.range q,
      (∑ w∈Finset.range q,
       let u:=2*k+par
       let a1:=if s=0 then M else s
       let c0:=(r2*a1+q-w)%q
       let c:=if c0%2=par then c0 else c0+q
       let b:=(u+M-s)%M
       χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
        (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
        if c < R then
         3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
         12*((a1:ZMod P)-(b:ZMod P))
        else 0))=Fu (2*k+par):=fun par hpar k _=>by
     have hp2:=Finset.mem_range.mp hpar
     have hmod:(2*k+par)%2=par:=by omega
     simp only [Fu,hmod]
    rw [sum_congr rfl fun par hpar=>sum_congr rfl fun k hk=>hpar_eq par hpar k hk,
     hu_merge q Fu]
    dsimp only [Fu]
    refine sum_bij (fun u _=>(u+M-s)%M)
     (fun u _=>Finset.mem_range.mpr (mod_lt _ hMpos))
     (fun u₁ hu₁ u₂ hu₂ h=>by
      have h1:=Finset.mem_range.mp hu₁;have h2:=Finset.mem_range.mp hu₂
      have hz:((u₁+M-s:ℕ):ZMod M)=((u₂+M-s:ℕ):ZMod M):=by rw [← natCast_mod,← natCast_mod (u₂+M-s),h]
      rw [d50 (by omega:s ≤ u₁+M),d50 (by omega:s ≤ u₂+M)] at hz
      have hu_eq:(u₁:ZMod M)=(u₂:ZMod M):=by push_cast at hz;linear_combination hz
      have:=congrArg ZMod.val hu_eq
      rwa [val_natCast_of_lt h1,val_natCast_of_lt h2] at this)
     (fun b hb=>by
      have hblt:=Finset.mem_range.mp hb
      refine ⟨(s+b)%M,Finset.mem_range.mpr (mod_lt _ hMpos),?_⟩
      have hz:(((s+b)%M+M-s:ℕ):ZMod M)=(b:ZMod M):=by
       rw [d50 (by omega:s ≤ (s+b)%M+M),cast_add,natCast_mod,natCast_self]
       push_cast;ring
      have:=congrArg ZMod.val hz
      rwa [val_natCast,val_natCast_of_lt hblt] at this)
     (fun u hu=>by
      have hult:=Finset.mem_range.mp hu
      set b:=(u+M-s)%M
      have hMq:(M:ZMod q)=0:=by simp [M]
      have hu_q:(u:ZMod q)=((a+b+1:ℕ):ZMod q):=by
       have hb_M:(b:ZMod M)=(u:ZMod M)-(s:ZMod M):=by
        dsimp only [b];rw [natCast_mod,d50 (by omega:s ≤ u+M),cast_add,natCast_self];ring
       have hb_q:(b:ZMod q)=(u:ZMod q)-(s:ZMod q):=by
        have hc:=congrArg (ZMod.castHom (dvd_mul_left q 2) (ZMod q)) hb_M
        simpa [M] using hc
       have ha_q:((a+1:ℕ):ZMod q)=(s:ZMod q):=by
        have ha_M:((a+1:ℕ):ZMod M)=(s:ZMod M):=by rw [← hs_mod,natCast_mod]
        have hc:=congrArg (ZMod.castHom (dvd_mul_left q 2) (ZMod q)) ha_M
        simpa [M] using hc
       push_cast at ha_q ⊢;rw [hb_q];linear_combination -ha_q
      have hu_par:u%2=(a+b+1)%2:=by
       have hb_par:b%2=(u+s)%2:=by
        by_cases hlt:u < s
        ·
         have:b=u+2*q-s:=mod_eq_of_lt (by omega)
         rw [this];omega
        ·
         have:b=u-s:=by
          dsimp only [b]
          rw [show u+M-s=(u-s)+M by omega,add_mod_right,mod_eq_of_lt (by omega)]
         rw [this];omega
       have hs_par:(a+1)%2=s%2:=by
        rw [ha1];by_cases h0:s=0
        · subst h0;simp [M]
        · rw [if_neg h0]
       omega
      have hq_odd:q%2=1:=by rcases hqodd with ⟨m,hm⟩;omega
      have hc_filter:(∑ c∈Finset.range M,
        if (a+b+1+c)%2=0 then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
          (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)) +
          if c < R then
           3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
           12*((a:ZMod P)+1-(b:ZMod P))
          else 0)
        else 0) =
        ∑ c∈(Finset.range M).filter (fun c=>c%2=u%2),
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
          (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)) +
          if c < R then
           3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
           12*((a:ZMod P)+1-(b:ZMod P))
          else 0):=by
       rw [sum_filter]
       refine sum_congr rfl fun c _=>?_
       have hiff:((a+b+1+c)%2=0) ↔ (c%2=u%2):=by omega
       by_cases h:c%2=u%2
       · rw [if_pos (hiff.mpr h),if_pos h]
       · rw [if_neg (mt hiff.mp h),if_neg h]
      rw [hc_filter]
      refine sum_bij
       (fun w _ =>
        let c0:=(r2*(a+1)+q-w)%q
        if c0%2=u%2 then c0 else c0+q)
       (fun w _=>by
        dsimp only
        have hc0lt:(r2*(a+1)+q-w)%q < q:=mod_lt _ hq.pos
        rw [Finset.mem_filter,Finset.mem_range]
        split_ifs with h <;> constructor <;> omega)
       (fun w₁ hw₁ w₂ hw₂ h=>by
        dsimp only at h
        have h1:=Finset.mem_range.mp hw₁;have h2:=Finset.mem_range.mp hw₂
        have hmodq:(r2*(a+1)+q-w₁)%q=(r2*(a+1)+q-w₂)%q:=by
         have hc1:=mod_lt (r2*(a+1)+q-w₁) hq.pos
         have hc2:=mod_lt (r2*(a+1)+q-w₂) hq.pos
         have:=congrArg (·%q) h
         split_ifs at this <;> simp [add_mod_right,mod_eq_of_lt hc1,mod_eq_of_lt hc2] at this <;> exact this
        have hz:((r2*(a+1)+q-w₁:ℕ):ZMod q)=((r2*(a+1)+q-w₂:ℕ):ZMod q):=by rw [← natCast_mod,← natCast_mod (r2*(a+1)+q-w₂),hmodq]
        rw [d50 (by omega:w₁ ≤ r2*(a+1)+q),d50 (by omega:w₂ ≤ r2*(a+1)+q)] at hz
        have hw_eq:(w₁:ZMod q)=(w₂:ZMod q):=by push_cast at hz;linear_combination -hz
        have:=congrArg ZMod.val hw_eq
        rwa [val_natCast_of_lt h1,val_natCast_of_lt h2] at this)
       (fun c hc=>by
        rw [Finset.mem_filter,Finset.mem_range] at hc
        have hclt:c < M:=hc.1
        have hcpar:c%2=u%2:=hc.2
        refine ⟨(r2*(a+1)+q-c%q)%q,Finset.mem_range.mpr (mod_lt _ hq.pos),?_⟩
        dsimp only
        have hc0:(r2*(a+1)+q-(r2*(a+1)+q-c%q)%q)%q=c%q:=by
         have hlt1:(r2*(a+1)+q-c%q)%q < q:=mod_lt _ hq.pos
         have hlt2:c%q < q:=mod_lt _ hq.pos
         have hz:((r2*(a+1)+q-(r2*(a+1)+q-c%q)%q:ℕ):ZMod q)=((c%q:ℕ):ZMod q):=by
          rw [d50 (by omega:(r2*(a+1)+q-c%q)%q ≤ r2*(a+1)+q),
           natCast_mod,d50 (by omega:c%q ≤ r2*(a+1)+q)]
          push_cast;ring
         have:=congrArg ZMod.val hz
         rwa [val_natCast,val_natCast_of_lt hlt2] at this
        rw [hc0]
        by_cases hcq:c < q
        · rw [mod_eq_of_lt hcq,if_pos hcpar]
        ·
         have hmod:c%q=c-q:=by
          have hcq_eq:c=(c-q)+q:=by omega
          conv_lhs=>rw [hcq_eq]
          rw [add_mod_right,mod_eq_of_lt (by omega:c-q < q)]
         rw [hmod,if_neg (by omega)];omega)
       (fun w hw=>by
        have hwlt:=Finset.mem_range.mp hw
        rw [← ha1]
        set c0:=(r2*(a+1)+q-w)%q
        set c:=if c0%2=u%2 then c0 else c0+q
        have hc_q:(c:ZMod q)=2*(r:ZMod q)*((a:ZMod q)+1)-(w:ZMod q):=by
         have hc0_q:(c0:ZMod q)=2*(r:ZMod q)*((a:ZMod q)+1)-(w:ZMod q):=by
          dsimp only [c0]
          rw [natCast_mod,d50 (by omega:w ≤ r2*(a+1)+q),
           cast_add,cast_mul,natCast_self]
          simp only [r2,natCast_mod];push_cast;ring
         dsimp only [c];split_ifs
         · exact hc0_q
         · rw [cast_add,natCast_self,add_zero];exact hc0_q
        have hcn:(u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2 =
          ((coneNormZ r a b c:ℤ):ZMod q):=by
         simp only [coneNormZ,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,
          Int.cast_ofNat,Int.cast_one,Int.cast_natCast]
         rw [hu_q,hc_q];push_cast;ring
        rw [hcn];push_cast;rfl)))
 rw [hreord]
 unfold sumDt d118 d119
 simp only [↓reduceIte,Bool.not_true,Bool.false_or]
 have hR_le:R ≤ M:=by omega
 have hsplit_c:∀ a b:ℕ,
   (∑ c∈Finset.range M,
    if (a+b+1+c)%2=0 then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)) +
      if c < R then
       3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a:ZMod P)+1-(b:ZMod P))
      else 0)
    else 0) =
   3*(∑ c∈Finset.range R,
    if ((a+b+1+c)%2==0)=true then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)))
    else 0) +
   12*(M:ZMod P)⁻¹*(∑ c∈Finset.range M,
    if ((a+b+1+c)%2==0)=true then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P))
    else 0) +
   12*(∑ c∈Finset.range R,
    if ((a+b+1+c)%2==0)=true then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
    else 0):=fun a b=>by
  have h1:(∑ c∈Finset.range M,
    if (a+b+1+c)%2=0 then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)) +
      if c < R then
       3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a:ZMod P)+1-(b:ZMod P))
      else 0)
    else 0) =
    (∑ c∈Finset.range M,
     if (a+b+1+c)%2=0 then
      χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
       (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)))
     else 0) +
    (∑ c∈Finset.range M,
     if c < R then
      (if (a+b+1+c)%2=0 then
       χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
        (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
        12*((a:ZMod P)+1-(b:ZMod P)))
      else 0)
     else 0):=by
   rw [← sum_add_distrib]
   exact sum_congr rfl fun c _=>by split_ifs <;> ring
  have h2:(∑ c∈Finset.range M,
    if c < R then
     (if (a+b+1+c)%2=0 then
      χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
       (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a:ZMod P)+1-(b:ZMod P)))
     else 0)
    else 0) =
    ∑ c∈Finset.range R,
     if (a+b+1+c)%2=0 then
      χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
       (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a:ZMod P)+1-(b:ZMod P)))
     else 0:=by
   conv_lhs=>arg 1;rw [show M=R+(M-R) by omega]
   rw [sum_range_add]
   conv_lhs=>arg 2;rw [sum_eq_zero (fun c _=>if_neg (by omega))]
   rw [add_zero]
   exact sum_congr rfl fun c hc=>if_pos (Finset.mem_range.mp hc)
  rw [h1,h2]
  simp_rw [mul_sum,beq_iff_eq]
  have hRsplit:(∑ c∈Finset.range R,
    if (a+b+1+c)%2=0 then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
      12*((a:ZMod P)+1-(b:ZMod P)))
    else 0) =
    (∑ c∈Finset.range R,3*(if (a+b+1+c)%2=0 then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))) else 0)) +
    (∑ c∈Finset.range R,12*(if (a+b+1+c)%2=0 then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0)):=by
   rw [← sum_add_distrib];exact sum_congr rfl fun c _=>by split_ifs <;> ring
  have hMeq:(∑ c∈Finset.range M,
    if (a+b+1+c)%2=0 then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)))
    else 0) =
    ∑ c∈Finset.range M,12*(M:ZMod P)⁻¹*(if (a+b+1+c)%2=0 then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0) :=
   sum_congr rfl fun c _=>by split_ifs <;> ring
  rw [hRsplit,hMeq];ring
 simp_rw [hsplit_c,sum_add_distrib,← mul_sum]
 rfl
theorem d85 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hqodd:Odd q) (hq512:q ≤ 256) (hP5:5 ≤ P) (hPlt:P < 65536) (hqneP:q≠P)
  (χ:d115 q P) (chiNat:ℕ->ℕ)
  (hchi:∀ x < q,(chiNat x:ZMod P)=χ.toFun (x:ZMod q))
  (r:ℕ) (hrq:r < q) :
  ((d125 q r P chiNat:ℕ):ZMod P)=4*χ.toFun 2*d122 χ false r+d122 χ true r:=by
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have hq2:2 < q:=by rcases hqodd with ⟨m,hm⟩;have:=hq.two_le;omega
 have h2ne:=d42 (P:=P) (by omega)
 have hqP:(q:ZMod P)≠0:=by
  intro h;have hd:=(natCast_eq_zero_iff q P).mp h
  rcases hq.eq_one_or_self_of_dvd P hd with h1 | heq
  · have:=hP.two_le;omega
  · exact hqneP heq.symm
 have hinvq:=d93 hPlt q hqP
 have hDf1:=d48 hqodd hq512 (by omega) χ chiNat hchi r
 have hDf2:=d10 hqodd χ r
 have hP1:=d32 hq512 hP5 hPlt hqneP χ chiNat hchi r
 have hP2:=d33 hqodd hq512 hP5 hPlt hqneP χ chiNat hchi r hrq
 have htot:((d113 q r P chiNat 0 q:ℕ):ZMod P) =
   4*χ.toFun 2*(3*sumDt χ false r+12*(q:ZMod P)⁻¹*d118 χ false r+12*d119 χ false r) +
   (3*sumDt χ true r+12*((2*q:ℕ):ZMod P)⁻¹*d118 χ true r+12*d119 χ true r):=by
  unfold d113
  dsimp only
  rw [natCast_mod,d4 _ 9 0 q (by omega),cast_sum]
  simp only [zero_add,natCast_mod,cast_add,cast_mul,cast_ofNat,hchi 2 hq2]
  set F0:=d108 P q fun u=>chiNat ((u*u)%q)
  set Kr:=d108 P q fun z=>chiNat (((z*z+2*r*z)%q+q-1)%q)
  set invM12_1:=(12*d123 q (P-2) P)%P
  set invM12_2:=(12*d123 (2*q) (P-2) P)%P
  set Mp1:=q%P
  set Mp2:=(2*q)%P
  set r2:=(2*r)%q
  set m6_1:=(6*Mp1)%P
  set m12_1:=(12*Mp1)%P
  set m6_2:=(6*Mp2)%P
  set m12_2:=(12*Mp2)%P
  set R1:=(2*r)%q
  set R2:=2*r
  have hsp:(∑ w∈Finset.range q,
    (4*χ.toFun 2*((d111 q r P chiNat F0 Kr invM12_1 Mp1 r2 m6_1 m12_1 R1 w:ℕ):ZMod P) +
    ((d112 q r P chiNat F0 Kr invM12_2 Mp2 r2 m6_2 m12_2 R2 0 w:ℕ):ZMod P) +
    ((d112 q r P chiNat F0 Kr invM12_2 Mp2 r2 m6_2 m12_2 R2 1 w:ℕ):ZMod P))) =
    4*χ.toFun 2*((∑ w∈Finset.range q,d111 q r P chiNat F0 Kr invM12_1 Mp1 r2 m6_1 m12_1 R1 w:ℕ):ZMod P) +
    ((∑ w∈Finset.range q,
     (d112 q r P chiNat F0 Kr invM12_2 Mp2 r2 m6_2 m12_2 R2 0 w +
     d112 q r P chiNat F0 Kr invM12_2 Mp2 r2 m6_2 m12_2 R2 1 w):ℕ):ZMod P):=by
   simp only [cast_sum,cast_add,mul_sum,← sum_add_distrib]
   exact sum_congr rfl fun w _=>by ring
  rw [hsp,hP1,hP2];push_cast;rfl
 unfold d125
 dsimp only
 have hle1:3*(2*r%q%P)%P*d123 q (P-2) P%P*d92 q r P chiNat%P ≤ P :=
  (mod_lt _ hP.pos).le
 have hle2:6*(2*r%P)%P*d123 q (P-2) P%P*d92 q r P chiNat%P ≤ P :=
  (mod_lt _ hP.pos).le
 simp only [natCast_mod,cast_add,cast_mul,cast_ofNat,htot]
 rw [d50 hle1,d50 hle2]
 simp only [natCast_mod,natCast_self,cast_mul,cast_ofNat,hinvq,hDf1,hchi 2 hq2]
 unfold d122
 simp only [false_eq_true,↓reduceIte,hDf2,cast_mul,cast_ofNat]
 field_simp [h2ne,hqP]
 ring
lemma d54 {q d:ℕ} [Fact q.Prime] (g:ZMod q)
  (hg0:g≠0) (hgn:∀ k:Fin (q-2),g^(k.val+1)≠1)
  (expTable:ℕ->ℕ) (h1:expTable 1%d=0)
  (hstep:∀ a:ZMod q,a≠0->expTable (g*a).val%d=(expTable a.val+1)%d) :
  ∀ a b:ZMod q,a≠0->b≠0 →
   expTable (a*b).val%d=(expTable a.val+expTable b.val)%d:=by
 have hq:q.Prime:=Fact.out
 have hq2:2 ≤ q:=hq.two_le
 let ug:(ZMod q)ˣ:=Units.mk0 g hg0
 let φ:Fin (q-1)->(ZMod q)ˣ:=fun k=>ug^k.val
 have hinj:Function.Injective φ:=by
  intro i j hij
  by_contra hne
  have hlt:i.val < j.val ∨ j.val < i.val:=Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
  have hpow1:∀ a b:Fin (q-1),a.val < b.val->ug^a.val=ug^b.val->False:=by
   intro a b hab heq
   have h1u:ug^(b.val-a.val)=1:=by
    have hmul:ug^a.val*ug^(b.val-a.val)=ug^a.val*1:=by rw [← pow_add,Nat.add_sub_of_le hab.le,heq,mul_one]
    exact mul_left_cancel hmul
   have h1z:g^(b.val-a.val)=1:=by
    have:=congr_arg Units.val h1u
    simpa [ug] using this
   have hk:b.val-a.val-1 < q-2:=by omega
   have hne1:=hgn ⟨b.val-a.val-1,hk⟩
   rw [show b.val-a.val-1+1=b.val-a.val by omega] at hne1
   exact hne1 h1z
  rcases hlt with hlt | hlt
  · exact hpow1 i j hlt hij
  · exact hpow1 j i hlt hij.symm
 have hcard:Fintype.card (Fin (q-1))=Fintype.card (ZMod q)ˣ:=by rw [Fintype.card_fin,ZMod.card_units_eq_totient,Nat.totient_prime hq]
 have hsurj:Function.Surjective φ :=
  (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj,hcard⟩ |>.2
 have hexp_pow:∀ k:ℕ,expTable (g^k).val%d=k%d:=by
  intro k
  induction k with
  | zero=>simpa [pow_zero,val_one] using h1
  | succ m ih =>
   rw [pow_succ',hstep (g^m) (pow_ne_zero m hg0),add_mod,ih,← add_mod]
 intro a b ha hb
 obtain ⟨ia,hia⟩:=hsurj (Units.mk0 a ha)
 obtain ⟨ib,hib⟩:=hsurj (Units.mk0 b hb)
 have ha':g^ia.val=a:=by simpa [φ,ug] using congr_arg Units.val hia
 have hb':g^ib.val=b:=by simpa [φ,ug] using congr_arg Units.val hib
 rw [← ha',← hb',← pow_add,hexp_pow]
 conv_rhs=>rw [add_mod,hexp_pow,hexp_pow,← add_mod]
lemma d12 {P d:ℕ} [Fact P.Prime] (hd:2 ≤ d) (z:ZMod P)
  (hzd:z^d=1) (hzprim:∀ k:Fin (d-1),z^(k.val+1)≠1) :
  IsPrimitiveRoot z d:=by
 refine IsPrimitiveRoot.iff_def z d |>.mpr ⟨hzd,fun l hl=>?_⟩
 by_contra hndvd
 have hrm0:l%d≠0:=fun h=>hndvd (Nat.dvd_of_mod_eq_zero h)
 have hrmlt:l%d < d:=mod_lt l (by omega)
 have hzr:z^(l%d)=1:=by
  have hdiv:z^l=z^(d*(l/d)+l%d):=by rw [div_add_mod]
  rw [hdiv,pow_add,pow_mul,hzd,one_pow,one_mul] at hl
  exact hl
 have hk:=hzprim ⟨l%d-1,by omega⟩
 rw [show l%d-1+1=l%d by omega] at hk
 exact hk hzr
theorem d13 {q d P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hqodd:Odd q) (hq512:q ≤ 256) (hd:2 ≤ d) (heven:Even d)
  (hP5:5 ≤ P) (hPlt:P < 65536) (hqneP:q≠P)
  (g:ZMod q) (hg0:g≠0) (hgn:∀ k:Fin (q-2),g^(k.val+1)≠1)
  (expTable:ℕ->ℕ) (h1:expTable 1%d=0)
  (hstep:∀ a:ZMod q,a≠0->expTable (g*a).val%d=(expTable a.val+1)%d)
  (hneg:expTable (q-1)%d=d/2)
  (z:ZMod P) (hzd:z^d=1) (hzprim:∀ k:Fin (d-1),z^(k.val+1)≠1)
  (chiNat:ℕ->ℕ)
  (hchi:∀ x < q,(chiNat x:ZMod P)=if (x:ZMod q)=0 then 0 else z^(expTable x))
  (hsum_a : ∑ a∈Finset.range q,(a:ZMod P)*(chiNat a:ZMod P)=0)
  (t n:ℕ) (ht0:0 < t) (hnP:(n:ZMod P)≠0) (chiK_val:ℕ->ℤ)
  (hident:∀ (χC:DirichletCharacter ℂ q),χC (-1)=-1 →
   χC 2*((-(1/(q:ℂ))*∑ a∈Finset.range q,(a:ℂ)*χC a) *
   (-(1/((q*(8*n):ℕ):ℂ)) *
     ∑ b∈Finset.range (q*(8*n)),(b:ℂ)*(χC b*(chiK_val b:ℂ)))) =
   χC 2*(∑ k:Fin (2*t),∑ a∈Finset.range q,∑ b∈Finset.range q,
    χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
     (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
     let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
     (((x₁-1/2)*(x₂-1/2) +
      ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))) +
   (∑ k:Fin (2*t),∑ a∈Finset.range (2*q),∑ b∈Finset.range (2*q),
    if (a+b+1+k.val)%2=0 then
     χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
      (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
      let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
      (((x₁-1/2)*(x₂-1/2) +
       ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))
    else 0))
  (r:ℕ) (hr0:0 < r) (hrq:r < q) (htr:t%q=r ∨ t%q=q-r) :
  ((d125 q r P chiNat:ℕ):ZMod P)+((d124 q r P chiNat:ℕ):ZMod P)*(t:ZMod P)=0 ∨
  -((d125 q r P chiNat:ℕ):ZMod P)+((d124 q r P chiNat:ℕ):ZMod P)*(t:ZMod P)=0:=by
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have hmul:=d54 g hg0 hgn expTable h1 hstep
 have hprim:=d12 hd z hzd hzprim
 have hpow_mod:∀ m:ℕ,z^m=z^(m%d):=fun m=>by
  conv_lhs=>rw [← div_add_mod m d]
  rw [pow_add,pow_mul,hzd,one_pow,one_mul]
 have hcycl:Polynomial.aeval z (cyclotomic d ℤ)=0:=by
  rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic]
  exact hprim.isRoot_cyclotomic (by omega)
 have hzn1:z^(d/2)=-1:=by
  obtain ⟨m,hm⟩:=heven
  have hdm:d/2=m:=by omega
  have hsq:(z^(d/2))^2=1:=by rw [← pow_mul,show d/2*2=d by omega,hzd]
  rcases sq_eq_one_iff.mp hsq with hpos | hneg'
  ·
   exfalso
   have hk:=hzprim ⟨d/2-1,by omega⟩
   rw [show d/2-1+1=d/2 by omega] at hk
   exact hk hpos
  · exact hneg'
 let χ:d115 q P :=
  {
   toFun:=fun a=>if a=0 then 0 else z^(expTable a.val)
   map_zero:=if_pos rfl
   map_mul:=fun a b=>by
    by_cases ha:a=0
    · subst ha;simp
    ·
     by_cases hb:b=0
     · subst hb;simp
     ·
      have hab:a*b≠0:=mul_ne_zero ha hb
      rw [if_neg hab,if_neg ha,if_neg hb,← pow_add,hpow_mod (expTable (a*b).val),
       hpow_mod (expTable a.val+expTable b.val),hmul a b ha hb]
   map_neg_one:=by
    have hne:(-1:ZMod q)≠0:=neg_ne_zero.mpr one_ne_zero
    have hval:(-1:ZMod q).val=q-1:=by
     have h1q:(-1:ZMod q)=((q-1:ℕ):ZMod q):=by rw [d50 hq.one_le,natCast_self,cast_one,zero_sub]
     rw [h1q,val_natCast_of_lt (by have:=hq.two_le;omega)]
    rw [if_neg hne,hval,hpow_mod,hneg,hzn1] }
 have hchi':∀ x < q,(chiNat x:ZMod P)=χ.toFun (x:ZMod q):=fun x hx=>by
  rw [hchi x hx]
  simp only [χ,val_natCast_of_lt hx]
 have hsum_a' : ∑ a∈Finset.range q,(a:ZMod P)*χ.toFun (a:ZMod q)=0:=by
  rw [← hsum_a]
  exact sum_congr rfl fun a ha=>by rw [hchi' a (Finset.mem_range.mp ha)]
 have hχC_odd:d78 q d hd expTable h1 hmul (-1)=-1 :=
  d17 hd (Nat.even_iff.mp heven) expTable h1 hmul hneg
 have hzero:=d16 hd hP5 hqneP expTable h1 hmul z hcycl χ (fun _=>rfl)
  hsum_a' t n ht0 hnP chiK_val (hident _ hχC_odd)
 have hfc0:=d85 hqodd hq512 hP5 hPlt hqneP χ chiNat hchi' r hrq
 have hfc1:=d84 hqodd hq512 (by omega) hPlt hqneP χ chiNat hchi' r
 rcases htr with htr | htr
 ·
  left
  rw [d9 hqodd hP5 hqneP χ false r hr0 hrq t ht0 htr,
   d9 hqodd hP5 hqneP χ true r hr0 hrq t ht0 htr] at hzero
  rw [hfc0,hfc1]
  linear_combination hzero
 ·
  right
  have hqr0:0 < q-r:=by omega
  have hqrq:q-r < q:=by omega
  rw [d9 hqodd hP5 hqneP χ false (q-r) hqr0 hqrq t ht0 htr,
   d9 hqodd hP5 hqneP χ true (q-r) hqr0 hqrq t ht0 htr,
   d47 hqodd (by omega) hqneP χ false r hr0 hrq,
   d47 hqodd (by omega) hqneP χ true r hr0 hrq,
   d46 hqodd χ false r hrq,
   d46 hqodd χ true r hrq] at hzero
  rw [hfc0,hfc1]
  linear_combination hzero
lemma d61 (q r P:ℕ) (chi:ℕ->ℕ) (a1 a2 a3 a4:ℕ)
  (hsum:a1+a2+a3+a4=q) (hq:q ≤ 256)
  (vdf v1 v2 v3 v4:ℕ)
  (hdf:(let Df1:=d92 q r P chi
   let invq:=d123 q (P-2) P
   let R1:=(2*r)%q;let R2:=2*r
   let dfPart1:=(P-(3*(R1%P)%P*invq%P*Df1)%P)%P
   let dfPart2:=(P-(6*(R2%P)%P*invq%P*Df1)%P)%P
   ((4*chi 2)%P*dfPart1+dfPart2)%P)=vdf)
  (h1:d113 q r P chi 0 a1=v1)
  (h2:d113 q r P chi a1 a2=v2)
  (h3:d113 q r P chi (a1+a2) a3=v3)
  (h4:d113 q r P chi (a1+a2+a3) a4=v4) :
  d125 q r P chi=(vdf+((((v1+v2)%P+v3)%P+v4)%P))%P:=by
 unfold d125
 dsimp only
 rw [hdf]
 have hsplit:d113 q r P chi 0 q=(((v1+v2)%P+v3)%P+v4)%P:=by
  rw [show d113 q r P chi 0 q=d113 q r P chi 0 (a1+a2+a3+a4) by rw [hsum]]
  rw [d53 q r P chi 0 (a1+a2+a3) a4 (by omega)]
  rw [d53 q r P chi 0 (a1+a2) a3 (by omega)]
  rw [d53 q r P chi 0 a1 a2 (by omega)]
  simp only [zero_add,h1,h2,h3,h4]
 rw [hsplit]
lemma d76 {P:ℕ} [Fact P.Prime] {c0 c1 t0 t:ℕ}
  (hlin:((c0:ZMod P)+(c1:ZMod P)*(t:ZMod P)=0) ∨
   (-(c0:ZMod P)+(c1:ZMod P)*(t:ZMod P)=0))
  (hc1:(c1:ZMod P)≠0)
  (heq:(c0:ZMod P)+(c1:ZMod P)*(t0:ZMod P)=0) :
  (t:ZMod P)=(t0:ZMod P) ∨ (t:ZMod P)=-(t0:ZMod P):=by
 rcases hlin with h | h
 ·
  left
  have hmul:(c1:ZMod P)*((t:ZMod P)-(t0:ZMod P))=0:=by linear_combination h-heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc1)
 ·
  right
  have hmul:(c1:ZMod P)*((t:ZMod P)+(t0:ZMod P))=0:=by linear_combination h+heq
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left hc1)
lemma d77 {P:ℕ} {t0 t:ℕ} (x:ZMod P)
  (hpm:(t:ZMod P)=(t0:ZMod P) ∨ (t:ZMod P)=-(t0:ZMod P))
  (hsq:x^2=(t0:ZMod P)^2+1)
  (hinert:∀ y:ZMod P,y^2≠((t^2+1:ℕ):ZMod P)):False:=by
 apply hinert x
 push_cast
 rcases hpm with h | h
 · rw [h,hsq]
 · rw [h,neg_sq,hsq]
lemma d105 {P:ℕ} [Fact P.Prime] {t0 t:ℕ} (ht0:0 < t0) (ht0P:t0 < P)
  (hpm:(t:ZMod P)=(t0:ZMod P) ∨ (t:ZMod P)=-(t0:ZMod P)) :
  t%P=t0 ∨ t%P=P-t0:=by
 rcases hpm with h | h
 ·
  left
  have:=congr_arg ZMod.val h
  simpa [val_natCast,mod_eq_of_lt ht0P] using this
 ·
  right
  have hneg : -(t0:ZMod P)=((P-t0:ℕ):ZMod P):=by rw [d50 ht0P.le,natCast_self,zero_sub]
  rw [hneg] at h
  have:=congr_arg ZMod.val h
  simpa [val_natCast,mod_eq_of_lt (show P-t0 < P by omega)] using this
def d116 (x:ℕ):ℕ:=if x<23 then if x<11 then if x<5 then if x<2 then if x<1 then 0 else 0 else if x<3 then 0 else if x<4 then 0 else 0 else if x<8 then if x<6 then 1 else if x<7 then 0 else 0 else if x<9 then 0 else if x<10 then 0 else 1 else if x<17 then if x<14 then if x<12 then 1 else if x<13 then 0 else 1 else if x<15 then 0 else if x<16 then 1 else 0 else if x<20 then if x<18 then 0 else if x<19 then 0 else 1 else if x<21 then 1 else if x<22 then 0 else 1 else if x<35 then if x<29 then if x<26 then if x<24 then 1 else if x<25 then 0 else 0 else if x<27 then 1 else if x<28 then 0 else 0 else if x<32 then if x<30 then 1 else if x<31 then 1 else 1 else if x<33 then 0 else if x<34 then 1 else 0 else if x<41 then if x<38 then if x<36 then 1 else if x<37 then 0 else 0 else if x<39 then 1 else if x<40 then 1 else 1 else if x<44 then if x<42 then 1 else if x<43 then 0 else 1 else if x<45 then 1 else if x<46 then 1 else 1
def d117 (x:ℕ):ℕ:=if x<23 then if x<11 then if x<5 then if x<2 then if x<1 then 0 else 1 else if x<3 then 1 else if x<4 then 1 else 1 else if x<8 then if x<6 then 4 else if x<7 then 1 else 1 else if x<9 then 1 else if x<10 then 1 else 4 else if x<17 then if x<14 then if x<12 then 4 else if x<13 then 1 else 4 else if x<15 then 1 else if x<16 then 4 else 1 else if x<20 then if x<18 then 1 else if x<19 then 1 else 4 else if x<21 then 4 else if x<22 then 1 else 4 else if x<35 then if x<29 then if x<26 then if x<24 then 4 else if x<25 then 1 else 1 else if x<27 then 4 else if x<28 then 1 else 1 else if x<32 then if x<30 then 4 else if x<31 then 4 else 4 else if x<33 then 1 else if x<34 then 4 else 1 else if x<41 then if x<38 then if x<36 then 4 else if x<37 then 1 else 1 else if x<39 then 4 else if x<40 then 4 else 4 else if x<44 then if x<42 then 4 else if x<43 then 1 else 4 else if x<45 then 4 else if x<46 then 4 else 4
def d106 (x:ℕ):ℕ:=if x<23 then if x<11 then if x<5 then if x<2 then if x<1 then 0 else 0 else if x<3 then 18 else if x<4 then 20 else 36 else if x<8 then if x<6 then 1 else if x<7 then 38 else 32 else if x<9 then 8 else if x<10 then 40 else 19 else if x<17 then if x<14 then if x<12 then 7 else if x<13 then 10 else 11 else if x<15 then 4 else if x<16 then 21 else 26 else if x<20 then if x<18 then 16 else if x<19 then 12 else 45 else if x<21 then 37 else if x<22 then 6 else 25 else if x<35 then if x<29 then if x<26 then if x<24 then 5 else if x<25 then 28 else 2 else if x<27 then 29 else if x<28 then 14 else 22 else if x<32 then if x<30 then 35 else if x<31 then 39 else 3 else if x<33 then 44 else if x<34 then 27 else 34 else if x<41 then if x<38 then if x<36 then 33 else if x<37 then 30 else 42 else if x<39 then 17 else if x<40 then 31 else 9 else if x<44 then if x<42 then 15 else if x<43 then 24 else 13 else if x<45 then 43 else if x<46 then 41 else 23
def d107 (x:ℕ):ℕ:=if x<23 then if x<11 then if x<5 then if x<2 then if x<1 then 0 else 1 else if x<3 then 91 else if x<4 then 116 else 80 else if x<8 then if x<6 then 60 else if x<7 then 131 else 77 else if x<9 then 52 else if x<10 then 112 else 39 else if x<17 then if x<14 then if x<12 then 75 else if x<13 then 106 else 105 else if x<15 then 57 else if x<16 then 10 else 6 else if x<20 then if x<18 then 63 else if x<19 then 45 else 95 else if x<21 then 74 else if x<22 then 36 else 14 else if x<35 then if x<29 then if x<26 then if x<24 then 84 else if x<25 then 55 else 125 else if x<27 then 103 else if x<28 then 65 else 44 else if x<32 then if x<30 then 94 else if x<31 then 76 else 133 else if x<33 then 129 else if x<34 then 82 else 34 else if x<41 then if x<38 then if x<36 then 33 else if x<37 then 64 else 100 else if x<39 then 27 else if x<40 then 87 else 62 else if x<44 then if x<42 then 8 else if x<43 then 79 else 59 else if x<45 then 23 else if x<46 then 48 else 138
def d95 (x:ℕ):ℕ:=if x<69 then if x<34 then if x<17 then if x<8 then if x<4 then if x<2 then if x<1 then 0 else 0 else if x<3 then 1 else 41 else if x<6 then if x<5 then 2 else 40 else if x<7 then 42 else 4 else if x<12 then if x<10 then if x<9 then 3 else 36 else if x<11 then 41 else 30 else if x<14 then if x<13 then 43 else 18 else if x<15 then 5 else if x<16 then 35 else 4 else if x<25 then if x<21 then if x<19 then if x<18 then 15 else 37 else if x<20 then 15 else 42 else if x<23 then if x<22 then 45 else 31 else if x<24 then 27 else 44 else if x<29 then if x<27 then if x<26 then 34 else 19 else if x<28 then 31 else 6 else if x<31 then if x<30 then 2 else 36 else if x<32 then 10 else if x<33 then 5 else 25 else if x<51 then if x<42 then if x<38 then if x<36 then if x<35 then 16 else 44 else if x<37 then 38 else 34 else if x<40 then if x<39 then 16 else 13 else if x<41 then 43 else 32 else if x<46 then if x<44 then if x<43 then 0 else 23 else if x<45 then 32 else 30 else if x<48 then if x<47 then 28 else 6 else if x<49 then 45 else if x<50 then 8 else 35 else if x<60 then if x<55 then if x<53 then if x<52 then 10 else 20 else if x<54 then 1 else 32 else if x<57 then if x<56 then 24 else 7 else if x<58 then 10 else if x<59 then 3 else 21 else if x<64 then if x<62 then if x<61 then 37 else 37 else if x<63 then 11 else 40 else if x<66 then if x<65 then 6 else 12 else if x<67 then 26 else if x<68 then 16 else 17 else if x<104 then if x<86 then if x<77 then if x<73 then if x<71 then if x<70 then 22 else 45 else if x<72 then 40 else 39 else if x<75 then if x<74 then 3 else 35 else if x<76 then 29 else 17 else if x<81 then if x<79 then if x<78 then 34 else 14 else if x<80 then 14 else 44 else if x<83 then if x<82 then 26 else 33 else if x<84 then 30 else if x<85 then 1 else 9 else if x<95 then if x<90 then if x<88 then if x<87 then 24 else 43 else if x<89 then 33 else 12 else if x<92 then if x<91 then 31 else 22 else if x<93 then 29 else if x<94 then 5 else 7 else if x<99 then if x<97 then if x<96 then 9 else 0 else if x<98 then 23 else 9 else if x<101 then if x<100 then 20 else 36 else if x<102 then 39 else if x<103 then 11 else 15 else if x<121 then if x<112 then if x<108 then if x<106 then if x<105 then 21 else 39 else if x<107 then 2 else 28 else if x<110 then if x<109 then 33 else 13 else if x<111 then 25 else 29 else if x<116 then if x<114 then if x<113 then 8 else 42 else if x<115 then 11 else 21 else if x<118 then if x<117 then 4 else 8 else if x<119 then 22 else if x<120 then 19 else 38 else if x<130 then if x<125 then if x<123 then if x<122 then 14 else 38 else if x<124 then 27 else 12 else if x<127 then if x<126 then 28 else 41 else if x<128 then 20 else if x<129 then 7 else 18 else if x<134 then if x<132 then if x<131 then 13 else 26 else if x<133 then 27 else 19 else if x<136 then if x<135 then 17 else 25 else if x<137 then 18 else if x<138 then 24 else 23
def d96 (x:ℕ):ℕ:=if x<69 then if x<34 then if x<17 then if x<8 then if x<4 then if x<2 then if x<1 then 0 else 1 else if x<3 then 108 else 41 else if x<6 then if x<5 then 30 else 203 else if x<7 then 273 else 69 else if x<12 then if x<10 then if x<9 then 193 else 19 else if x<11 then 41 else 256 else if x<14 then if x<13 then 122 else 236 else if x<15 then 250 else if x<16 then 13 else 69 else if x<25 then if x<21 then if x<19 then if x<18 then 261 else 113 else if x<20 then 261 else 273 else if x<23 then if x<22 then 59 else 225 else if x<24 then 208 else 157 else if x<29 then if x<27 then if x<26 then 213 else 4 else if x<28 then 225 else 131 else if x<31 then if x<30 then 30 else 19 else if x<32 then 175 else if x<33 then 250 else 247 else if x<51 then if x<42 then if x<38 then if x<36 then if x<35 then 211 else 157 else if x<37 then 16 else 213 else if x<40 then if x<39 then 211 else 258 else if x<41 then 122 else 201 else if x<46 then if x<44 then if x<43 then 1 else 276 else if x<45 then 201 else 256 else if x<48 then if x<47 then 27 else 131 else if x<49 then 59 else if x<50 then 52 else 13 else if x<60 then if x<55 then if x<53 then if x<52 then 175 else 155 else if x<54 then 108 else 201 else if x<57 then if x<56 then 169 else 21 else if x<58 then 175 else if x<59 then 193 else 120 else if x<64 then if x<62 then if x<61 then 113 else 113 else if x<63 then 64 else 203 else if x<66 then if x<65 then 131 else 264 else if x<67 then 84 else if x<68 then 211 else 74 else if x<104 then if x<86 then if x<77 then if x<73 then if x<71 then if x<70 then 218 else 59 else if x<72 then 203 else 66 else if x<75 then if x<74 then 193 else 13 else if x<76 then 146 else 74 else if x<81 then if x<79 then if x<78 then 213 else 164 else if x<80 then 164 else 157 else if x<83 then if x<82 then 84 else 102 else if x<84 then 256 else if x<85 then 108 else 76 else if x<95 then if x<90 then if x<88 then if x<87 then 169 else 122 else if x<89 then 102 else 264 else if x<92 then if x<91 then 225 else 218 else if x<93 then 146 else if x<94 then 250 else 21 else if x<99 then if x<97 then if x<96 then 76 else 1 else if x<98 then 276 else 76 else if x<101 then if x<100 then 155 else 19 else if x<102 then 66 else if x<103 then 64 else 261 else if x<121 then if x<112 then if x<108 then if x<106 then if x<105 then 120 else 66 else if x<107 then 30 else 27 else if x<110 then if x<109 then 102 else 258 else if x<111 then 247 else 146 else if x<116 then if x<114 then if x<113 then 52 else 273 else if x<115 then 64 else 120 else if x<118 then if x<117 then 69 else 52 else if x<119 then 218 else if x<120 then 4 else 16 else if x<130 then if x<125 then if x<123 then if x<122 then 164 else 16 else if x<124 then 208 else 264 else if x<127 then if x<126 then 27 else 41 else if x<128 then 155 else if x<129 then 21 else 236 else if x<134 then if x<132 then if x<131 then 258 else 84 else if x<133 then 208 else 4 else if x<136 then if x<135 then 74 else 247 else if x<137 then 236 else if x<138 then 169 else 276
lemma d97:d124 47 2 5 d117=4:=rfl
lemma d98:d124 47 3 5 d117=4:=rfl
lemma d99:d124 47 5 5 d117=4:=rfl
lemma d100:d124 47 9 5 d117=4:=rfl
lemma d86:d124 47 13 5 d117=4:=rfl
lemma d87:d124 47 21 5 d117=4:=rfl
lemma d88:d124 47 22 5 d117=4:=rfl
lemma d62:d124 47 15 139 d107=14:=rfl
lemma d63:d124 47 16 139 d107=33:=rfl
lemma d64:d124 47 18 139 d107=10:=rfl
lemma d65:d124 47 19 139 d107=94:=rfl
lemma d66:d124 47 23 139 d107=39:=rfl
lemma d55:d124 139 19 277 d96=23:=rfl
lemma d56:d124 139 42 277 d96=28:=rfl
set_option maxHeartbeats 1600000 in
lemma d101:d125 47 2 5 d117=2:=rfl
set_option maxHeartbeats 1600000 in
lemma d102:d125 47 3 5 d117=3:=rfl
set_option maxHeartbeats 1600000 in
lemma d103:d125 47 5 5 d117=0:=rfl
set_option maxHeartbeats 1600000 in
lemma d104:d125 47 9 5 d117=3:=rfl
set_option maxHeartbeats 1600000 in
lemma d89:d125 47 13 5 d117=3:=rfl
set_option maxHeartbeats 1600000 in
lemma d90:d125 47 21 5 d117=3:=rfl
set_option maxHeartbeats 1600000 in
lemma d91:d125 47 22 5 d117=2:=rfl
set_option maxHeartbeats 1600000 in
lemma d67:d125 47 15 139 d107=12:=rfl
set_option maxHeartbeats 1600000 in
lemma d68:d125 47 16 139 d107=75:=rfl
set_option maxHeartbeats 1600000 in
lemma d69:d125 47 18 139 d107=136:=rfl
set_option maxHeartbeats 1600000 in
lemma d70:d125 47 19 139 d107=21:=rfl
set_option maxHeartbeats 1600000 in
lemma d71:d125 47 23 139 d107=62:=rfl
set_option maxHeartbeats 2500000 in
lemma d34:d113 139 19 277 d96 0 35=21:=rfl
set_option maxHeartbeats 2500000 in
lemma d35:d113 139 19 277 d96 35 35=157:=rfl
set_option maxHeartbeats 2500000 in
lemma d36:d113 139 19 277 d96 70 35=192:=rfl
set_option maxHeartbeats 2500000 in
lemma d37:d113 139 19 277 d96 105 34=104:=rfl
lemma d57:d125 139 19 277 d96=117 :=
 d61 139 19 277 d96 35 35 35 34 rfl (by decide) 197 21 157 192 104
  rfl d34 d35 d36 d37
set_option maxHeartbeats 2500000 in
lemma d38:d113 139 42 277 d96 0 35=105:=rfl
set_option maxHeartbeats 2500000 in
lemma d39:d113 139 42 277 d96 35 35=141:=rfl
set_option maxHeartbeats 2500000 in
lemma d40:d113 139 42 277 d96 70 35=109:=rfl
set_option maxHeartbeats 2500000 in
lemma d41:d113 139 42 277 d96 105 34=251:=rfl
lemma d58:d125 139 42 277 d96=18 :=
 d61 139 42 277 d96 35 35 35 34 rfl (by decide) 243 105 141 109 251
  rfl d38 d39 d40 d41
lemma d72 (r:Fin 47)
  (h:∀ x:ZMod 47,x^2≠((r.val^2+1:ℕ):ZMod 47)) :
  (r.val=2 ∨ r.val=45) ∨ (r.val=3 ∨ r.val=44) ∨ (r.val=5 ∨ r.val=42) ∨
  (r.val=9 ∨ r.val=38) ∨ (r.val=13 ∨ r.val=34) ∨ (r.val=21 ∨ r.val=26) ∨
  (r.val=22 ∨ r.val=25) ∨ (r.val=15 ∨ r.val=32) ∨ (r.val=16 ∨ r.val=31) ∨
  (r.val=18 ∨ r.val=29) ∨ (r.val=19 ∨ r.val=28) ∨ (r.val=23 ∨ r.val=24):=by
 revert r;decide
local instance:Fact (Nat.Prime 5):=⟨by decide⟩
local instance:Fact (Nat.Prime 47):=⟨by decide⟩
local instance:Fact (Nat.Prime 139):=⟨by decide⟩
local instance:Fact (Nat.Prime 277):=⟨by norm_num⟩
set_option maxRecDepth 4096 in
theorem H2_contradiction {n t:ℕ} (ht:3045 < t) (hshape:2*n=t^2+1)
  (chiK_val:ℕ->ℤ)
  (hinert:∀ p:ℕ,p.Prime->p≠2->p < t->∀ x:ZMod p,x^2≠((t^2+1:ℕ):ZMod p))
  (hident:∀ (q:ℕ) [Fact q.Prime],Odd q->Nat.Coprime q (2*n) →
   ∀ (χC:DirichletCharacter ℂ q),χC (-1)=-1 →
   χC 2*((-(1/(q:ℂ))*∑ a∈Finset.range q,(a:ℂ)*χC a) *
   (-(1/((q*(8*n):ℕ):ℂ)) *
     ∑ b∈Finset.range (q*(8*n)),(b:ℂ)*(χC b*(chiK_val b:ℂ)))) =
   χC 2*(∑ k:Fin (2*t),∑ a∈Finset.range q,∑ b∈Finset.range q,
    χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
     (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
     let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
     (((x₁-1/2)*(x₂-1/2) +
      ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))) +
   (∑ k:Fin (2*t),∑ a∈Finset.range (2*q),∑ b∈Finset.range (2*q),
    if (a+b+1+k.val)%2=0 then
     χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
      (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
      let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
      (((x₁-1/2)*(x₂-1/2) +
       ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))
    else 0)):False:=by
 have hi5:=hinert 5 (by decide) (by decide) (by omega)
 have hi47:=hinert 47 (by decide) (by decide) (by omega)
 have hi139:=hinert 139 (by decide) (by decide) (by omega)
 have hi277:=hinert 277 (by norm_num) (by decide) (by omega)
 have hn_ne:∀ p:ℕ,p.Prime->(∀ x:ZMod p,x^2≠((t^2+1:ℕ):ZMod p)) →
   (n:ZMod p)≠0:=by
  intro p _ hip hn0
  apply hip 0
  rw [← hshape];push_cast;rw [hn0];ring
 have hcop:∀ p:ℕ,p.Prime->(∀ x:ZMod p,x^2≠((t^2+1:ℕ):ZMod p)) →
   Nat.Coprime p (2*n):=by
  intro p hp hip
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hdvd
  apply hip 0
  rw [← hshape,(natCast_eq_zero_iff (2*n) p).mpr hdvd]
  ring
 have hlin47_5:∀ r:ℕ,0 < r->r < 47->(t%47=r ∨ t%47=47-r) →
   ((d125 47 r 5 d117:ℕ):ZMod 5)+((d124 47 r 5 d117:ℕ):ZMod 5)*(t:ZMod 5)=0 ∨
   -((d125 47 r 5 d117:ℕ):ZMod 5)+((d124 47 r 5 d117:ℕ):ZMod 5)*(t:ZMod 5)=0 :=
  fun r hr0 hrq htr=>d13 (q:=47) (d:=2) (P:=5)
   ⟨23,rfl⟩ (by decide) (by decide) ⟨1,rfl⟩ (by decide) (by decide) (by decide)
   5 (by decide) (by decide) d116 (by decide) (by decide) (by decide)
   4 (by decide) (by decide) d117 (by decide) (by decide)
   t n (by omega) (hn_ne 5 (by decide) hi5) chiK_val
   (hident 47 ⟨23,rfl⟩ (hcop 47 (by decide) hi47)) r hr0 hrq htr
 have hlin47_139:∀ r:ℕ,0 < r->r < 47->(t%47=r ∨ t%47=47-r) →
   ((d125 47 r 139 d107:ℕ):ZMod 139)+((d124 47 r 139 d107:ℕ):ZMod 139)*(t:ZMod 139)=0 ∨
   -((d125 47 r 139 d107:ℕ):ZMod 139)+((d124 47 r 139 d107:ℕ):ZMod 139)*(t:ZMod 139)=0 :=
  fun r hr0 hrq htr=>d13 (q:=47) (d:=46) (P:=139)
   ⟨23,rfl⟩ (by decide) (by decide) ⟨23,rfl⟩ (by decide) (by decide) (by decide)
   5 (by decide) (by decide) d106 (by decide) (by decide) (by decide)
   60 (by decide) (by decide) d107 (by decide) (by decide)
   t n (by omega) (hn_ne 139 (by decide) hi139) chiK_val
   (hident 47 ⟨23,rfl⟩ (hcop 47 (by decide) hi47)) r hr0 hrq htr
 have hlin139_277:∀ r:ℕ,0 < r->r < 139->(t%139=r ∨ t%139=139-r) →
   ((d125 139 r 277 d96:ℕ):ZMod 277)+((d124 139 r 277 d96:ℕ):ZMod 277)*(t:ZMod 277)=0 ∨
   -((d125 139 r 277 d96:ℕ):ZMod 277)+((d124 139 r 277 d96:ℕ):ZMod 277)*(t:ZMod 277)=0 :=
  fun r hr0 hrq htr=>d13 (q:=139) (d:=46) (P:=277)
   ⟨69,rfl⟩ (by decide) (by decide) ⟨23,rfl⟩ (by decide) (by decide) (by decide)
   2 (by decide) (by decide) d95 (by decide) (by decide) (by decide)
   108 (by decide) (by decide) d96 (by decide) (by decide)
   t n (by omega) (hn_ne 277 (by norm_num) hi277) chiK_val
   (hident 139 ⟨69,rfl⟩ (hcop 139 (by decide) hi139)) r hr0 hrq htr
 have h47r:∀ x:ZMod 47,x^2≠((((t%47)^2+1:ℕ):ZMod 47)):=by
  intro x hx
  apply hi47 x
  rw [hx];push_cast;simp [natCast_mod]
 have hcases:=d72 ⟨t%47,mod_lt t (by decide)⟩ h47r
 have h139_surv:(t%139=19 ∨ t%139=139-19) ∨ (t%139=42 ∨ t%139=139-42):=by
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h
  ·
   have hl:=hlin47_5 2 (by decide) (by decide) h;rw [d101,d97] at hl
   exact (d77 (P:=5) (t0:=2) 0 (d76 hl (by decide) (by decide)) (by decide) hi5).elim
  ·
   have hl:=hlin47_5 3 (by decide) (by decide) h;rw [d102,d98] at hl
   exact (d77 (P:=5) (t0:=3) 0 (d76 hl (by decide) (by decide)) (by decide) hi5).elim
  ·
   have hl:=hlin47_5 5 (by decide) (by decide) h;rw [d103,d99] at hl
   exact (d77 (P:=5) (t0:=0) 1 (d76 hl (by decide) (by decide)) (by decide) hi5).elim
  ·
   have hl:=hlin47_5 9 (by decide) (by decide) h;rw [d104,d100] at hl
   exact (d77 (P:=5) (t0:=3) 0 (d76 hl (by decide) (by decide)) (by decide) hi5).elim
  ·
   have hl:=hlin47_5 13 (by decide) (by decide) h;rw [d89,d86] at hl
   exact (d77 (P:=5) (t0:=3) 0 (d76 hl (by decide) (by decide)) (by decide) hi5).elim
  ·
   have hl:=hlin47_5 21 (by decide) (by decide) h;rw [d90,d87] at hl
   exact (d77 (P:=5) (t0:=3) 0 (d76 hl (by decide) (by decide)) (by decide) hi5).elim
  ·
   have hl:=hlin47_5 22 (by decide) (by decide) h;rw [d91,d88] at hl
   exact (d77 (P:=5) (t0:=2) 0 (d76 hl (by decide) (by decide)) (by decide) hi5).elim
  ·
   have hl:=hlin47_139 15 (by decide) (by decide) h;rw [d67,d62] at hl
   exact Or.inl (d105 (by decide) (by decide) (d76 hl (by decide) (by decide)))
  ·
   have hl:=hlin47_139 16 (by decide) (by decide) h;rw [d68,d63] at hl
   exact (d77 (P:=139) (t0:=23) 104 (d76 hl (by decide) (by decide)) (by decide) hi139).elim
  ·
   have hl:=hlin47_139 18 (by decide) (by decide) h;rw [d69,d64] at hl
   exact Or.inr (d105 (by decide) (by decide) (d76 hl (by decide) (by decide)))
  ·
   have hl:=hlin47_139 19 (by decide) (by decide) h;rw [d70,d65] at hl
   exact Or.inl (d105 (by decide) (by decide) (d76 hl (by decide) (by decide)))
  ·
   have hl:=hlin47_139 23 (by decide) (by decide) h;rw [d71,d66] at hl
   exact (d77 (P:=139) (t0:=59) 110 (d76 hl (by decide) (by decide)) (by decide) hi139).elim
 rcases h139_surv with h | h
 ·
  have hl:=hlin139_277 19 (by decide) (by decide) h;rw [d57,d55] at hl
  exact d77 (P:=277) (t0:=19) 202 (d76 hl (by decide) (by decide)) (by decide) hi277
 ·
  have hl:=hlin139_277 42 (by decide) (by decide) h;rw [d58,d56] at hl
  exact d77 (P:=277) (t0:=217) 0 (d76 hl (by decide) (by decide)) (by decide) hi277
end H2CyclotomicTable

namespace H2Final
theorem h2_proof:OMA.R_Erdos1140_erdos_1140_variants_at_most_one_exception_R1_H1_R1_H2_R1_H1_R1.H2:=by
 intro n t hn _htp hot hshape ht K _ _ s hs hadj hcl
 exfalso
 haveI:Fact n.Prime:=⟨hn⟩
 obtain ⟨j⟩:=exists_ringOfIntegers_equiv_H2 hn hot hshape K s hs hadj
 have hinert:∀ p:ℕ,p.Prime->p≠2->p<t->∀ x:ZMod p,x^2≠((t^2+1:ℕ):ZMod p):=by
  intro p hp hp2 hpt
  exact H2AlgebraBridge.inert_of_odd_prime_lt (by omega)
   (show ((t:ℤ)^2+1)=2*(n:ℤ) by exact_mod_cast hshape.symm) rfl j hcl hp hp2 hpt
 refine H2CyclotomicTable.H2_contradiction ht hshape (fun b => H2AlgebraBridge.chiK_int n b) hinert ?_
 intro q hqF hqodd hqcop χC hχCodd
 have hq:q.Prime:=hqF.out
 have hident:=H2AlgebraBridge.shintani_L_zero_identity (q:=q) (by omega) hot hshape j hcl hq.two_le hqodd hqcop χC hχCodd
  (fun η x₁ x₂ hη hx₁ hx₁' hx₂ hx₂' => ShintaniCone.shintani_cone_continuation_unified η x₁ x₂ hη hx₁ hx₁' hx₂ hx₂')
  (fun hf hg heq => ShintaniCone.analytic_eq_at_zero_of_eq_on_halfplane hf hg heq)
  (fun ψ hψ => ShintaniCone.LFunction_apply_zero_of_ne_one ψ hψ)
 simpa only [H2AlgebraBridge.chiK,MulChar.ringHomComp_apply,Int.coe_castRingHom,
  H2AlgebraBridge.coneNorm,H2CyclotomicTable.coneNormZ,H2AlgebraBridge.shintaniTerm] using hident
end H2Final

theorem OMA.solution:OMA.R_Erdos1140_erdos_1140_variants_at_most_one_exception_R1_H1_R1_H2_R1_H1_R1.H2:=H2Final.h2_proof
