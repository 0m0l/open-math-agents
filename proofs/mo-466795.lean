import OMAStatements.S_mo_466795
open Algebra renaming smul_def → 𝒸,trace → 𝓆,IsIntegral → 𝔜,IsAlgebraic → 𝔰,adjoin → 𝕗,mem_top → 𝕵,trace_surjective → 𝖆
open Algebra.IsAlgebraic renaming isAlgebraic → 𝕎
open Algebra.IsIntegral renaming isIntegral → 𝕔
open Bool renaming false_eq_true → ę
open Complex renaming continuous_ofReal → 𝔷,norm_real → 𝔾,isPrimitiveRoot_exp → 𝕻,mul_re → 𝕽,ofReal_natCast → 𝖐,ext → 𝖕,exp → 𝖖,re → Ć,log → Ī,im → İ
open Filter renaming eventually_ge_atTop → 𝖃
open Finite renaming injective_iff_bijective → 𝕯,of_equiv → 𝕸
open Finset renaming range → 𝒜,sum_congr → 𝒥,mul_sum → 𝒪,mem_filter → 𝒰,mem_range → 𝒱,Icc → 𝒳,mem_univ → 𝒴,mem_Icc → 𝒽,univ → 𝓀,sum_add_distrib → 𝓁,prod_insert → 𝓉,mem_erase → 𝓍,add_sum_erase → 𝓏,prod_congr → 𝓒,sum_sub_distrib → 𝓗,sum_range_succ' → 𝓘,induction_on → 𝓛,sum_insert → 𝓡,sum_range_succ → 𝓣,dvd_sum → 𝓥,prod_ne_zero_iff → 𝓦,mem_insert → 𝓧,mem_insert_of_mem → 𝓮,sum_neg_distrib → 𝓴,mem_insert_self → 𝓵,Ico → 𝓷,sum_comm → 𝓼,dvd_prod_of_mem → 𝔅,sum_bij → 𝔒,sum_eq_zero → 𝔟,sum_mul → 𝔥,mem_image → 𝔪,eq_of_subset_of_card_le → 𝔫,prod_dvd_of_coprime → 𝔵,sum_const → 𝕊,card_univ → 𝕌,sum_Ico_succ_top → 𝕍,mem_union_left → 𝕕,single_le_sum → 𝕚,notMem_empty → 𝕟,subset_univ → 𝕢,prod_empty → 𝕤,mem_union → 𝕬,mem_sigma → 𝕭,sum_range_add_sum_Ico → 𝕺,mul_prod_erase → 𝖚,sum_range_add → Ā,sum_erase_add → ā,mem_singleton → Ă,prod_attach → ċ,sum_subset → đ,sum_sigma' → Ē,sum_le_sum → ē,prod_image → Ĕ,card_range → ĕ,sum_empty → ė,card_pair → Ę,sum_bij' → Ě
open Fintype renaming sum_equiv → 𝓅,card → 𝓭,card_units → 𝔛,card_pos → 𝕃,ofFinite → 𝕨
open Function renaming Injective → 𝒹,Surjective → 𝒾,iterate_succ_apply' → 𝓇,iterate_succ_apply → 𝓱,update_of_ne → 𝖎,injective_id → 𝖏,update_self → 𝖒,iterate_one → 𝖓,update → ş
open Int renaming prime_three → 𝓳,natAbs_of_nonneg → 𝕡,castRingHom → 𝖄,quotientSpanNatEquivZMod → 𝖅,add_mul_emod_self_left → 𝖍,natAbs_eq → 𝖔,natCast_dvd_natCast → 𝖟,cast_one → Ą,cast_neg → ą,toNat_of_nonneg → Ė,cast_natCast → Ĥ,emod_nonneg → ĩ,ofNat_dvd → ĳ,cast → œ
open Multiset renaming mem_toFinset → 𝓊,count_cons_of_ne → 𝕿,count_cons_self → 𝖂,count_eq_zero → 𝖉,mem_map → Ċ,toFinset_cons → Ŕ,toFinset_card_le → ŕ,prod_zero → Ŗ,prod_cons → ŗ,mem_singleton → Ř,mem_bind → ř,map_map → Ś,map → ś,induction_on → Ŝ,eq_zero_of_forall_notMem → ŝ,count → Ş
open Nat renaming prime_three → 𝒵,mod_add_div → 𝒶,card_eq_fintype_card → 𝒻,pos_of_ne_zero → 𝒿,mul_div_cancel' → 𝓃,card_congr → 𝓋,le_of_dvd → 𝓌,one_le_pow → 𝓐,cast_ne_zero → 𝓑,cast_mul → 𝓓,card → 𝓠,Prime → 𝓩,eq_of_mul_eq_mul_left → 𝓬,dvd_gcd → 𝓰,mod_lt → 𝓲,card_zmod → 𝓸,mod_eq_of_lt → 𝓺,cast_ofNat → 𝓻,gcd_comm → 𝔀,cast_one → 𝔁,not_dvd_of_pos_of_lt → 𝔂,prime_iff_prime_int → 𝔄,gcd_rec → 𝔈,cast_sub → 𝔉,mod_mod_of_dvd → 𝔊,dvd_of_mod_eq_zero → 𝔍,lt_pow_self → 𝔎,cast_nonneg → 𝔏,pow_lt_pow_right → 𝔗,coprime_one_left → 𝔘,sub_add_cancel → 𝔣,le_succ → 𝔤,cast_pow → 𝔨,eq_zero_of_le_zero → 𝔩,cast_zero → 𝔯,choose_one_right → 𝔲,mul_le_mul_left → 𝔴,cast_add → 𝔶,add_sub_cancel → 𝕁,mul_pos → 𝕄,mul_mod → 𝕆,prime_two → 𝕏,mul_dvd_mul_iff_left → 𝕐,mod_mul_mod → 𝕙,pos_of_dvd_of_pos → 𝕝,pow_le_pow_right → 𝕠,cast → 𝕰,succ_pos → 𝕱,succ_mul → 𝕲,sub_self → 𝕳,dvd_prime_pow → 𝕴,le_induction → 𝕼,totient → 𝖀,Coprime → 𝖁,mul_lt_mul_of_pos_right → 𝖈,prime_dvd_prime_iff_eq → 𝖌,eq_zero_of_dvd_of_lt → 𝖘,choose_eq_zero_of_lt → 𝖙,strong_induction_on → 𝖜,pow_right_injective → 𝖝,dvd_iff_mod_eq_zero → 𝖞,sub_zero → ă,totient_prime_pow → Ĉ,choose_zero_right → ĉ,zero_le → Č,mod_mod → č,div_lt_of_lt_mul → ď,chineseRemainder → Đ,gcd_eq_gcd_ab → Ĝ,gcd_dvd_right → ĝ,succ_ne_zero → Ġ,min_eq_right → ġ,lt_succ_self → Ģ,gcd_dvd_left → ģ,min_eq_left → ĥ,lt_succ_iff → Ħ,le_add_left → ħ,div_add_mod → Ĩ,choose_pos → Į,choose_mul → į,mod_modEq → Ĳ,zero_mul → Ĵ,zero_mod → ĵ,zero_div → Ķ,cast_pos → ķ,pow_mod → ĸ,dvd_sub → Ĺ,cast_le → ĺ
open Order renaming add_one_le_of_lt → 𝓚
open Polynomial renaming C → 𝒞,cyclotomic → 𝒩,X → 𝒬,derivative → 𝒲,eval_pow → 𝓖,cyclotomic_eq_minpoly_rat → 𝓙,aeval_def → 𝓫,eval_map → 𝓯,map_cyclotomic → 𝓹,eval_sub → 𝓽,eval_X → 𝔇,eval_finsetSum → 𝔑,monic_X_sub_C → 𝔔,eval → 𝔖,IsRoot → 𝔞,coeff_C_mul → 𝔡,natDegree_X_pow_sub_C → 𝔢,eval_one → 𝔬,derivative_C_mul → 𝔭,X_sub_C_ne_zero → 𝔱,aeval → 𝔸,C_pow → 𝔹,C_eq_natCast → 𝕀,coeff_X_pow → 𝕂,mem_roots → 𝕓,eq_C_of_natDegree_eq_zero → 𝕖,pairwise_coprime_X_sub_C → 𝕘,natDegree_prod_of_monic → 𝕛,coeff_zero_eq_eval_zero → 𝕜,monic_prod_of_monic → 𝕣,natDegree_X_sub_C → 𝕥,monic_X_pow_sub_C → 𝕦,leadingCoeff_mul → 𝕩,coeff_X_pow_mul' → 𝕪,finsetSum_coeff → 𝕮,leadingCoeff_C → 𝕶,dvd_iff_isRoot → 𝕷,natDegree_mul → 𝕹,leadingCoeff → 𝕾,eval_prod → 𝖇,eval_mul → 𝖊,eval_add → 𝖋,map_pow → 𝖑,eval_C → 𝖗,C_mul → 𝖛,sum_def → ļ,roots_multiset_prod → Ľ,roots_X_sub_C → ľ,map_sub → Ŀ,map_ne_zero → ŀ,map_multiset_prod → Ł,map_map → ł,map_X → Ń,map_C → ń,eval_eq_sum_range → Ņ,eval_eq_sum → ņ,derivative_pow → Ň,derivative_one → ň,derivative_mul → ŉ,derivative_X → Ŋ,coeff_sub → ŋ,coeff_mul → Ō,coeff_derivative → ō,coeff_add → Ŏ,card_roots' → ŏ,aeval_algHom_apply → Ő,X_pow_sub_C_ne_zero → ő
open Polynomial.cyclotomic renaming irreducible_rat → 𝒢
open Rat renaming mul_den_eq_num → 𝕧
open Real renaming rpow_neg → 𝔮,norm_of_nonneg → 𝔳,log → 𝕞,rpow_nonneg → ě,rpow_one → ĭ
open Set renaming singleton_subset_iff → 𝓂,image_singleton → 𝓢,mem_singleton_iff → 𝔐,mem_iUnion → Ĭ
open ZMod renaming unitOfCoprime → 𝒦,natCast_zmod_val → 𝒯,val_natCast → 𝒷,natCast_eq_zero_iff → 𝓈,natCast_mod → 𝓎,intCast_zmod_eq_zero_iff_dvd → 𝓔,val_coe_unit_coprime → 𝓜,val_natCast_of_lt → 𝓨,val_lt → 𝓪,natCast_eq_natCast_iff → 𝓶,val_one → 𝓾,castHom → 𝓿,coe_mul_inv_eq_one → 𝔃,val → 𝔓,val_neg_one → 𝔙,ringEquivCongr → 𝔚,val_mul → 𝔦,coe_unitOfCoprime → 𝔧,isUnit_iff_coprime → 𝕒,natCast_self → 𝕫,unitsMap → ī,val_add → ı

open scoped BigOperators NumberField IntermediateField nonZeroDivisors Pointwise
namespace MO466795
open scoped BigOperators
def invMod (a M:ℕ):ℕ:=((a:ZMod M)⁻¹).val
def stickSum (D:ℕ) (cz:ZMod D → ℤ) (c n:ℕ):ℤ:=∑ a∈(𝒜            (D*3^n)).filter (fun a=>a.Coprime (D*3^n)),(((c*a)/(D*3^n):ℕ):ℤ)*cz a*(invMod a (3^n):ℤ)
private lemma p0:∀ k:ℕ,1 ≤ k → padicValNat 3 k < k:=by
 intro k hk
 have:Fact (𝓩         3):=⟨𝒵              ⟩
 have hle:3^padicValNat 3 k ≤ k:=𝓌             (by omega) pow_padicValNat_dvd
 have hlt:padicValNat 3 k < 3^padicValNat 3 k:=𝔎               (by norm_num)
 exact lt_of_lt_of_le hlt hle
private lemma p1 {k:ℕ} (hk:1 ≤ k):padicValNat 3 k+1 ≤ k:=p0 k hk
private lemma p2 {r k:ℕ} (hr:2 ≤ r) (hk:1 ≤ k):k+1+padicValNat 3 r ≤ r*k:=by
 have:Fact (𝓩         3):=⟨𝒵              ⟩
 have hle:3^padicValNat 3 r ≤ r:=𝓌             (by omega) pow_padicValNat_dvd
 rcases eq_or_ne (padicValNat 3 r) 0 with hv | hv
 ·rw [hv];nlinarith
 ·have hv1:1 ≤ padicValNat 3 r:=𝒿                  hv
  have h3v:∀ u:ℕ,1 ≤ u → u+2 ≤ 3^u:=by
   intro u hu
   induction u,hu using 𝕼                with
   | base=>norm_num
   | succ m _ ih =>
    calc m+1+2 ≤ 3*(m+2):=by omega
      _ ≤ 3*3^m:=𝔴                   3 ih
      _ = 3^(m+1):=by ring
  have hr':padicValNat 3 r+2 ≤ r:=le_trans (h3v _ hv1) hle
  have hmul:(r-2)*1 ≤ (r-2)*k:=𝔴                   _ hk
  have hsplit:r*k=2*k+(r-2)*k:=by
   have:r=2+(r-2):=by omega
   conv_lhs=>rw [this]
   ring
  omega
private lemma p3 (m k:ℕ) (hk:1 ≤ k):3^(m+1)∣(2*3^m).choose k*3^k:=by
 have:Fact (𝓩         3):=⟨𝒵              ⟩
 rcases le_or_gt k (2*3^m) with hkle | hkgt
 ·have hmul:(2*3^m).choose k*k=(2*3^m)*(2*3^m-1).choose (k-1):=by
   have h:=į              (n:=2*3^m) (k:=k) (s:=1) hk
   simp only [𝔲                   ] at h
   linarith
  have hne:(2*3^m).choose k≠0:=(Į              hkle).ne'
  have hkne:k≠0:=by omega
  set v:=padicValNat 3 k
  have hkv:v+1 ≤ k:=p1 hk
  have hdvd1:3^m∣k*(2*3^m).choose k:=by
   rw [mul_comm,hmul];exact ⟨2*(2*3^m-1).choose (k-1),by ring⟩
  have hhA:m ≤ v+padicValNat 3 ((2*3^m).choose k):=by
   rw [← padicValNat.mul hkne hne]
   exact (padicValNat_dvd_iff_le (mul_ne_zero hkne hne)).mp hdvd1
  have hgn:m+1 ≤ padicValNat 3 ((2*3^m).choose k*3^k):=by
   rw [padicValNat.mul hne (by positivity),padicValNat.prime_pow]
   omega
  exact (padicValNat_dvd_iff_le (mul_ne_zero hne (by positivity))).mpr hgn
 ·simp [𝖙                        hkgt]
private lemma p4 (m n t:ℕ) (hn:2 ≤ n) (ht:2 ≤ t):3^(m+2*n)∣3*(2*3^m).choose t*(3^n)^t:=by
 have:Fact (𝓩         3):=⟨𝒵              ⟩
 rcases le_or_gt t (2*3^m) with htle | htgt
 ·have hmul:(2*3^m).choose t*t=(2*3^m)*(2*3^m-1).choose (t-1):=by
   have h:=į              (n:=2*3^m) (k:=t) (s:=1) (by omega)
   simp only [𝔲                   ] at h
   linarith
  have hne:(2*3^m).choose t≠0:=(Į              htle).ne'
  have htne:t≠0:=by omega
  set v:=padicValNat 3 t
  have hdvd1:3^m∣t*(2*3^m).choose t:=by
   rw [mul_comm,hmul];exact ⟨2*(2*3^m-1).choose (t-1),by ring⟩
  have hhA:m ≤ v+padicValNat 3 ((2*3^m).choose t):=by
   rw [← padicValNat.mul htne hne]
   exact (padicValNat_dvd_iff_le (mul_ne_zero htne hne)).mp hdvd1
  have htn:v+2*n ≤ 1+n*t:=by
   rw [mul_comm n t]
   rcases eq_or_ne t 2 with rfl | ht2
   ·have:padicValNat 3 2=0:=padicValNat.eq_zero_of_not_dvd (by norm_num)
    simp [v,this]
   ·have hvt:v+1 ≤ t:=p1 (by omega)
    have:(t-2)*2 ≤ (t-2)*n:=𝔴                   _ hn
    have:t*n=2*n+(t-2)*n:=by
     have h1:t=2+(t-2):=by omega
     conv_lhs=>rw [h1]
     ring
    omega
  have htot:m+2*n ≤ padicValNat 3 (3*(2*3^m).choose t*(3^n)^t):=by
   rw [← pow_mul,padicValNat.mul (mul_ne_zero (by norm_num) hne) (by positivity),padicValNat.mul (by norm_num) hne,padicValNat.prime_pow,padicValNat_self]
   omega
  exact (padicValNat_dvd_iff_le (by positivity)).mpr htot
 ·simp [𝖙                        htgt]
private lemma p5 (a:ℤ) (ha:¬ ((3:ℤ)∣a)):∀ m:ℕ,((3:ℤ)^(m+1))∣(a^(2*3^m)-1)
 | 0=>by
  simp only [pow_zero,mul_one,zero_add,pow_one,sq]
  have:a % 3=1∨a % 3=2:=by omega
  rcases this with h | h <;> exact Int.dvd_of_emod_eq_zero (by
   rw [Int.sub_emod,Int.mul_emod,h];norm_num)
 | m+1=>by
  obtain ⟨q,hq⟩:=p5 a ha m
  have hexp:a^(2*3^(m+1))=(1+(3:ℤ)^(m+1)*q)^3:=by
   have h1:a^(2*3^m)=1+(3:ℤ)^(m+1)*q:=by linarith
   rw [show 2*3^(m+1)=(2*3^m)*3 by ring,pow_mul,h1]
  rw [hexp]
  refine ⟨q+3^(m+1)*q^2+3^(2*m+1)*q^3,?_⟩
  ring
private def p6 (m:ℕ) (a:ℤ):ℤ:=(a^(2*3^m)-1)/((3:ℤ)^m)
private lemma p7 {m:ℕ}{a:ℤ} (ha:¬ ((3:ℤ)∣a)):a^(2*3^m)-1=(3:ℤ)^m*p6 m a:=by
 have hd:((3:ℤ)^m)∣(a^(2*3^m)-1):=dvd_trans (pow_dvd_pow 3 (𝔤           m)) (p5 a ha m)
 exact (Int.mul_ediv_cancel' hd).symm
private lemma p8 {m:ℕ}{a:ℤ} (ha:¬ ((3:ℤ)∣a)):(3:ℤ)∣p6 m a:=by
 obtain ⟨q,hq⟩:=p5 a ha m
 have h1:=p7 (m:=m) ha
 have h2:(3:ℤ)^m*p6 m a=(3:ℤ)^m*(3*q):=by
  rw [← h1,hq];ring
 exact ⟨q,mul_left_cancel₀ (by positivity) h2⟩
private lemma p9 {m:ℕ}{a b:ℤ}
  (ha:¬ ((3:ℤ)∣a)) (hb:¬ ((3:ℤ)∣b)) :
  ((3:ℤ)^(m+1))∣(p6 m (a*b)-p6 m a-p6 m b):=by
 have hab:¬ ((3:ℤ)∣a*b):=fun h=>(𝓳.dvd_or_dvd               h).elim ha hb
 have h1:=p7 (m:=m) ha
 have h2:=p7 (m:=m) hb
 have h3:=p7 (m:=m) hab
 obtain ⟨qa,hqa⟩:=p8 (m:=m) ha
 obtain ⟨qb,hqb⟩:=p8 (m:=m) hb
 have hid:(3:ℤ)^m*(p6 m (a*b)-p6 m a-p6 m b)=(3:ℤ)^m*((3:ℤ)^(m+1)*(3*qa*qb)):=by
  have:(a*b)^(2*3^m)-1 - (a^(2*3^m)-1) - (b^(2*3^m)-1)=(a^(2*3^m)-1)*(b^(2*3^m)-1):=by ring
  calc (3:ℤ)^m*(p6 m (a*b)-p6 m a-p6 m b)
      = (a*b)^(2*3^m)-1 - (a^(2*3^m)-1) - (b^(2*3^m)-1):=by
          rw [mul_sub,mul_sub,← h3,← h1,← h2]
    _ = (a^(2*3^m)-1)*(b^(2*3^m)-1):=this
    _ = ((3:ℤ)^m*(3*qa))*((3:ℤ)^m*(3*qb)):=by rw [h1,h2,hqa,hqb]
    _ = (3:ℤ)^m*((3:ℤ)^(m+1)*(3*qa*qb)):=by ring
 exact ⟨3*qa*qb,mul_left_cancel₀ (by positivity) hid⟩
private lemma p10 {n m:ℕ} (hn:2 ≤ n) (hm:2*n ≤ m)
  {u:ℤ} (hu:¬ ((3:ℤ)∣u)) (t:ℤ) :
  ((3:ℤ)^(2*n-1))∣(u*(p6 m (u - (3:ℤ)^n*t)-p6 m u)+2*(3:ℤ)^n*t):=by
 have hu':¬ ((3:ℤ)∣(u - (3:ℤ)^n*t)):=by
  intro hd
  apply hu
  have h3n:(3:ℤ)∣(3:ℤ)^n*t:=dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) t
  have:=dvd_add hd h3n
  rwa [sub_add_cancel] at this
 set s:=2*3^m
 have hexp:(u - (3:ℤ)^n*t)^s-u^s+(s:ℤ)*u^(s-1)*((3:ℤ)^n*t)=∑ k∈𝒳          2 s,(-(3:ℤ)^n*t)^k*u^(s-k)*(s.choose k:ℤ):=by
  have hbin:=add_pow (-(3:ℤ)^n*t) u s
  rw [show -(3:ℤ)^n*t+u=u - (3:ℤ)^n*t by ring] at hbin
  have hs2:2 ≤ s:=by
   have:1 ≤ 3^m:=𝓐              m 3 (by norm_num)
   omega
  have hsplit:𝒜            (s+1)=insert 0 (insert 1 (𝒳          2 s)):=by
   ext k;simp only [𝒱               ,𝓧                ,𝒽             ];omega
  rw [hsplit,𝓡                 (by simp),𝓡                 (by simp)] at hbin
  simp only [pow_zero,one_mul,ă           ,ĉ                    ,𝔁           ,mul_one,pow_one,𝔲                   ] at hbin
  linarith
 have heC:((3:ℤ)^(m+2*n-1))∣∑ k∈𝒳          2 s,(-(3:ℤ)^n*t)^k*u^(s-k)*(s.choose k:ℤ):=by
  refine 𝓥              fun k hk => ?_
  have hk2:2 ≤ k:=(𝒽.mp              hk).1
  have hnat:3^(m+2*n-1)∣s.choose k*(3^n)^k:=by
   have h3:=p4 m n k hn hk2
   have hpos:1 ≤ m+2*n:=by omega
   have hpow:3^(m+2*n)=3*3^(m+2*n-1):=by
    conv_lhs=>rw [show m+2*n=(m+2*n-1)+1 by omega,pow_succ']
   rw [hpow,mul_assoc] at h3
   exact (𝕐                        (by norm_num:0 < 3)).mp h3
  have hint:((3:ℤ)^(m+2*n-1))∣((s.choose k:ℤ)*((3:ℤ)^n)^k):=by
   exact_mod_cast hnat
  have hfac:(-(3:ℤ)^n*t)^k*u^(s-k)*(s.choose k:ℤ)=((s.choose k:ℤ)*((3:ℤ)^n)^k)*((-t)^k*u^(s-k)):=by
   rw [show -(3:ℤ)^n*t=(3:ℤ)^n*(-t) by ring,mul_pow];ring
  rw [hfac]
  exact dvd_mul_of_dvd_left hint _
 have h1:=p7 (m:=m) hu'
 have h2:=p7 (m:=m) hu
 have hus:u*u^(s-1)=u^s:=by
  have hs1:1 ≤ s:=𝕄           (by norm_num) (by positivity)
  rw [← pow_succ',𝔣                  hs1]
 have hlhs:u*((3:ℤ)^m*(p6 m (u - (3:ℤ)^n*t)-p6 m u))+(3:ℤ)^m*(2*(3:ℤ)^n*t)=u*((u - (3:ℤ)^n*t)^s-u^s+(s:ℤ)*u^(s-1)*((3:ℤ)^n*t))-2*(3:ℤ)^m*(u^s-1)*((3:ℤ)^n*t):=by
  have hsc:(s:ℤ)=2*(3:ℤ)^m:=by simp [s]
  rw [mul_sub,← h1,← h2,hsc]
  calc u*((u-3^n*t)^s-1 - (u^s-1))+3^m*(2*3^n*t)
      = u*((u-3^n*t)^s-u^s)+2*3^m*(u*u^(s-1))*(3^n*t) -
          2*3^m*(u^s-1)*(3^n*t):=by rw [hus];ring
    _ = u*((u-3^n*t)^s-u^s+2*3^m*u^(s-1)*(3^n*t)) -
          2*3^m*(u^s-1)*(3^n*t):=by ring
 have hterm2:((3:ℤ)^(m+2*n-1))∣(2*(3:ℤ)^m*(u^s-1)*((3:ℤ)^n*t)):=by
  obtain ⟨q,hq⟩:=p5 u hu m
  rw [show u^s=u^(2*3^m) from rfl,hq]
  have hle:m+2*n-1 ≤ 2*m+n+1:=by omega
  refine dvd_trans (pow_dvd_pow 3 hle) ⟨2*q*t,?_⟩
  ring
 have hsum:((3:ℤ)^(m+2*n-1))∣((3:ℤ)^m*(u*(p6 m (u - (3:ℤ)^n*t)-p6 m u)+2*(3:ℤ)^n*t)):=by
  have:(3:ℤ)^m*(u*(p6 m (u - (3:ℤ)^n*t)-p6 m u)+2*(3:ℤ)^n*t)=u*((3:ℤ)^m*(p6 m (u - (3:ℤ)^n*t)-p6 m u))+(3:ℤ)^m*(2*(3:ℤ)^n*t):=by ring
  rw [this,hlhs,hexp]
  exact dvd_sub (dvd_mul_of_dvd_right heC u) hterm2
 rw [show m+2*n-1=m+(2*n-1) by omega,pow_add] at hsum
 exact (mul_dvd_mul_iff_left (by positivity:(3:ℤ)^m≠0)).mp hsum
private lemma p11 (D:ℕ) (hD:2 ≤ D)
  (cz:ZMod D → ℤ) (hχmul:∀ x y:ZMod D,cz (x*y)=cz x*cz y)
  (c n:ℕ) (hn:2 ≤ n) (hc:c.Coprime (3*D)) (hχc:cz c = -1) :
  ((3:ℤ)^(2*n-1))∣((D:ℤ)*(3:ℤ)^n*stickSum D cz c n - (c:ℤ)*∑ a∈(𝒜            (D*3^n)).filter (fun a=>a.Coprime (D*3^n)),cz a*p6 (2*n) a):=by
 set M:=D*3^n
 set m:=2*n
 set S:=(𝒜            M).filter (fun a=>a.Coprime M)
 have hMpos:0 < M:=mul_pos (by omega) (by positivity)
 have hc3:c.Coprime 3:=hc.coprime_dvd_right (dvd_mul_right 3 D)
 have hcD:c.Coprime D:=hc.coprime_dvd_right (dvd_mul_left D 3)
 have hcM:c.Coprime M:=hcD.mul_right (hc3.pow_right n)
 have hc3z:¬ ((3:ℤ)∣(c:ℤ)):=by
  intro h;have:3∣c:=by exact_mod_cast h
  exact absurd (𝓰           this (dvd_refl 3)) (by rw [hc3.gcd_eq_one];norm_num)
 have:NeZero M:=⟨hMpos.ne'⟩
 have hb7:∀ b∈S,((c:ZMod M)⁻¹ * (b:ZMod M)).val∈S:=by
  intro b hb
  obtain ⟨_,hbM⟩:=𝒰.mp                 hb
  refine 𝒰.mpr                 ⟨𝒱.mpr                (𝓪           _),?_⟩
  have hci:IsUnit ((c:ZMod M)⁻¹):=IsUnit.of_mul_eq_one (c:ZMod M) (by rw [mul_comm];exact 𝔃                       c hcM)
  have hu:IsUnit ((c:ZMod M)⁻¹ * (b:ZMod M)):=hci.mul (𝒦                  b hbM).isUnit
  rw [← 𝒯                     ((c:ZMod M)⁻¹ * (b:ZMod M))] at hu
  exact (𝕒                       _ M).mp hu
 have hbT:∀ a∈S,(c*a) % M∈S:=by
  intro a ha
  obtain ⟨_,haM⟩:=𝒰.mp                 ha
  refine 𝒰.mpr                 ⟨𝒱.mpr                (𝓲          _ hMpos),?_⟩
  have hca:(c*a).Coprime M:=hcM.mul_left haM
  change Nat.gcd ((c*a) % M) M=1
  rw [← 𝔈           M (c*a),𝔀           ]
  exact hca.gcd_eq_one
 have haP:∀ b∈S,(c*((c:ZMod M)⁻¹ * (b:ZMod M)).val) % M=b:=by
  intro b hb
  have hblt:b < M:=𝒱.mp                (𝒰.mp                 hb).1
  have h1:(((c*((c:ZMod M)⁻¹ * (b:ZMod M)).val):ℕ):ZMod M)=(b:ZMod M):=by
   rw [𝓓           ,𝒯                    ,← mul_assoc,𝔃                       c hcM,one_mul]
  have h2:=congrArg 𝔓        h1
  rwa [𝒷               ,𝓨                      hblt] at h2
 have hbA:∀ a∈S,((c:ZMod M)⁻¹ * (((c*a) % M:ℕ):ZMod M)).val=a:=by
  intro a ha
  have halt:a < M:=𝒱.mp                (𝒰.mp                 ha).1
  have h1:(c:ZMod M)⁻¹ * (((c*a) % M:ℕ):ZMod M)=(a:ZMod M):=by
   rw [𝓎               ,𝓓           ,← mul_assoc,mul_comm (c:ZMod M)⁻¹,𝔃                       c hcM,one_mul]
  rw [h1,𝓨                      halt]
 have hbij:∑ b∈S,cz b*p6 m b=∑ a∈S,cz ((c*a) % M:ℕ)*p6 m ((c*a) % M:ℕ):=Ě               (fun b _ => ((c:ZMod M)⁻¹ * (b:ZMod M)).val)
   (fun a _ => (c*a) % M) hb7 hbT haP hbA
   (fun b hb=>by rw [haP b hb])
 have hχ_sum_zero:∑ a∈S,cz a=0:=by
  have hmul_c:∑ b∈S,cz b=∑ a∈S,cz ((c*a) % M:ℕ):=Ě               (fun b _ => ((c:ZMod M)⁻¹ * (b:ZMod M)).val)
    (fun a _ => (c*a) % M) hb7 hbT haP hbA
    (fun b hb=>by rw [haP b hb])
  have hneg:∑ a∈S,cz ((c*a) % M:ℕ) = -(∑ a∈S,cz a):=by
   rw [← 𝓴                     ]
   refine 𝒥                rfl fun a _ => ?_
   have hdvd:D∣M:=dvd_mul_right D (3^n)
   have hcast:(((c*a) % M:ℕ):ZMod D)=((c*a:ℕ):ZMod D):=by
    have hdiv:=𝒶               (c*a) M
    have hM0:(M:ZMod D)=0:=(𝓈                        M D).mpr hdvd
    symm
    conv_lhs=>rw [← hdiv]
    push_cast;simp [hM0]
   rw [hcast,𝓓           ,hχmul,hχc];ring
  linarith
 set P:=(3:ℤ)^(2*n-1)
 have hterm:∀ a∈S,P∣((c:ℤ)*(p6 m ((c*a) % M:ℕ)-p6 m c-p6 m a)+2*(D:ℤ)*(3:ℤ)^n*(((c*a)/M:ℕ):ℤ)*(invMod a (3^n):ℤ)):=by
  intro a ha
  obtain ⟨_,haM⟩:=𝒰.mp                 ha
  have ha3:a.Coprime 3:=haM.coprime_dvd_right (dvd_trans (dvd_pow_self 3 (by omega)) (dvd_mul_left _ D))
  have ha3z:¬ ((3:ℤ)∣(a:ℤ)):=by
   intro h;have:3∣a:=by exact_mod_cast h
   exact absurd (𝓰           this (dvd_refl 3)) (by rw [ha3.gcd_eq_one];norm_num)
  have hca3z:¬ ((3:ℤ)∣((c:ℤ)*(a:ℤ))):=fun h=>(𝓳.dvd_or_dvd               h).elim hc3z ha3z
  set q:ℕ:=(c*a)/M
  have hrem:(((c*a) % M:ℕ):ℤ)=(c:ℤ)*(a:ℤ) - (3:ℤ)^n*((D:ℤ)*(q:ℤ)):=by
   have hdiv:(c*a) % M+M*q=c*a:=𝒶               (c*a) M
   have hz:(((c*a) % M:ℕ):ℤ)+(M:ℤ)*(q:ℤ)=(c:ℤ)*(a:ℤ):=by
    exact_mod_cast hdiv
   have hMz:(M:ℤ)=(D:ℤ)*(3:ℤ)^n:=by simp [M]
   rw [hMz] at hz
   linarith
  have hsh:=p10 (n:=n) (m:=m) hn le_rfl hca3z ((D:ℤ)*(q:ℤ))
  rw [← hrem] at hsh
  have hinv:((3:ℤ)^n)∣((a:ℤ)*(invMod a (3^n):ℤ)-1):=by
   have ha3n:a.Coprime (3^n):=ha3.pow_right n
   have h1:(a:ZMod (3^n))*(invMod a (3^n):ZMod (3^n))=1:=by
    rw [invMod,𝒯                    ,𝔃                       a ha3n]
   rw [show ((3:ℤ)^n)=((3^n:ℕ):ℤ) by push_cast;rfl,← 𝓔                                ]
   push_cast;rw [h1,sub_self]
  have hsh2:P∣((c:ℤ)*(p6 m ((c*a) % M:ℕ)-p6 m ((c:ℤ)*a))+2*(3:ℤ)^n*((D:ℤ)*(q:ℤ))*(invMod a (3^n):ℤ)):=by
   have heS:=dvd_mul_of_dvd_left hsh (invMod a (3^n):ℤ)
   obtain ⟨r,hr⟩:=hinv
   have hdiff:((c:ℤ)*(a:ℤ)*(p6 m ((c*a) % M:ℕ)-p6 m ((c:ℤ)*a))+2*(3:ℤ)^n*((D:ℤ)*(q:ℤ)))*(invMod a (3^n):ℤ) - ((c:ℤ)*(p6 m ((c*a) % M:ℕ)-p6 m ((c:ℤ)*a))+2*(3:ℤ)^n*((D:ℤ)*(q:ℤ))*(invMod a (3^n):ℤ))=(c:ℤ)*(3:ℤ)^n*r*(p6 m ((c*a) % M:ℕ)-p6 m ((c:ℤ)*a)):=by
    have:(a:ℤ)*(invMod a (3^n):ℤ)=1+(3:ℤ)^n*r:=by linarith
    linear_combination (c:ℤ)*(p6 m ((c*a) % M:ℕ)-p6 m ((c:ℤ)*a))*this
   have hfdvd:((3:ℤ)^(n-1))∣(p6 m ((c*a) % M:ℕ)-p6 m ((c:ℤ)*a)):=by
    have h9:((3:ℤ)^(n-1))∣((c:ℤ)*(a:ℤ)*(p6 m ((c*a) % M:ℕ)-p6 m ((c:ℤ)*a))):=by
     have hsub:((3:ℤ)^(n-1))∣P:=pow_dvd_pow 3 (by omega)
     have hsub2:((3:ℤ)^(n-1))∣(2*(3:ℤ)^n*((D:ℤ)*(q:ℤ))):=dvd_trans (pow_dvd_pow 3 (by omega:n-1 ≤ n)) ⟨2*D*q,by ring⟩
     have:=dvd_sub (dvd_trans hsub hsh) hsub2
     rwa [add_sub_cancel_right] at this
    have hcop:IsCoprime ((3:ℤ)^(n-1)) ((c:ℤ)*(a:ℤ)):=((𝓳.coprime_iff_not_dvd.mpr               hc3z).mul_right
      (𝓳.coprime_iff_not_dvd.mpr               ha3z)).pow_left
    exact hcop.dvd_of_dvd_mul_left h9
   have hrhs:P∣((c:ℤ)*(3:ℤ)^n*r*(p6 m ((c*a) % M:ℕ)-p6 m ((c:ℤ)*a))):=by
    obtain ⟨w,hw⟩:=hfdvd
    rw [hw]
    have hPeq:P=(3:ℤ)^n*(3:ℤ)^(n-1):=by
     simp only [P,← pow_add];congr 1;omega
    rw [hPeq]
    exact ⟨c*r*w,by ring⟩
   have:=dvd_sub heS hrhs
   rwa [← hdiff,sub_sub_cancel] at this
  have he5:P∣((c:ℤ)*(p6 m ((c:ℤ)*(a:ℤ))-p6 m c-p6 m a)):=dvd_mul_of_dvd_right
    (dvd_trans (pow_dvd_pow 3 (by omega:2*n-1 ≤ m+1)) (p9 hc3z ha3z)) _
  have hcomb:=dvd_add hsh2 he5
  have hce:(c:ℤ)*(p6 m ((c*a) % M:ℕ)-p6 m c-p6 m a)+2*(D:ℤ)*(3:ℤ)^n*(q:ℤ)*(invMod a (3^n):ℤ)=((c:ℤ)*(p6 m ((c*a) % M:ℕ)-p6 m ((c:ℤ)*a))+2*(3:ℤ)^n*((D:ℤ)*(q:ℤ))*(invMod a (3^n):ℤ))+(c:ℤ)*(p6 m ((c:ℤ)*(a:ℤ))-p6 m c-p6 m a):=by
   ring
  rwa [← hce] at hcomb
 have ha9:P∣∑ a∈S,(-cz a)*((c:ℤ)*(p6 m ((c*a) % M:ℕ)-p6 m c-p6 m a)+2*(D:ℤ)*(3:ℤ)^n*(((c*a)/M:ℕ):ℤ)*(invMod a (3^n):ℤ)):=𝓥              fun a ha=>dvd_mul_of_dvd_right (hterm a ha) _
 have hrew:∑ a∈S,(-cz a)*((c:ℤ)*(p6 m ((c*a) % M:ℕ)-p6 m c-p6 m a)+2*(D:ℤ)*(3:ℤ)^n*(((c*a)/M:ℕ):ℤ)*(invMod a (3^n):ℤ)) = -2*((D:ℤ)*(3:ℤ)^n*stickSum D cz c n - (c:ℤ)*∑ a∈S,cz a*p6 m a):=by
  have hχca:∀ a∈S,cz ((c*a) % M:ℕ) = -cz a:=by
   intro a _
   have hdiv:=𝒶               (c*a) M
   have hM0:(M:ZMod D)=0:=(𝓈                        M D).mpr (dvd_mul_right D _)
   have hc1:(((c*a) % M:ℕ):ZMod D)=((c*a:ℕ):ZMod D):=by
    symm;conv_lhs=>rw [← hdiv]
    push_cast;simp [hM0]
   rw [hc1,𝓓           ,hχmul,hχc];ring
  have h1:∑ a∈S,(-cz a)*((c:ℤ)*p6 m ((c*a) % M:ℕ))=(c:ℤ)*∑ b∈S,cz b*p6 m b:=by
   rw [hbij,𝒪             ]
   refine 𝒥                rfl fun a ha=>by rw [hχca a ha];ring
  have h2:∑ a∈S,(-cz a)*((c:ℤ)*p6 m c)=0:=by
   have:∑ a∈S,(-cz a)*((c:ℤ)*p6 m c) = -((c:ℤ)*p6 m c)*∑ a∈S,cz a:=by
    rw [𝒪             ];refine 𝒥                rfl fun a _ => by ring
   rw [this,hχ_sum_zero,mul_zero]
  have h3:∑ a∈S,(-cz a)*((c:ℤ)*p6 m a) = -(c:ℤ)*∑ a∈S,cz a*p6 m a:=by
   rw [𝒪             ];refine 𝒥                rfl fun a _ => by ring
  have h4:∑ a∈S,(-cz a)*(2*(D:ℤ)*(3:ℤ)^n*(((c*a)/M:ℕ):ℤ)*(invMod a (3^n):ℤ)) = -2*(D:ℤ)*(3:ℤ)^n*stickSum D cz c n:=by
   simp only [stickSum,← show M=D*3^n from rfl,𝒪             ]
   refine 𝒥                rfl fun a _ => by ring
  have hsp:∑ a∈S,(-cz a)*((c:ℤ)*(p6 m ((c*a) % M:ℕ)-p6 m c-p6 m a)+2*(D:ℤ)*(3:ℤ)^n*(((c*a)/M:ℕ):ℤ)*(invMod a (3^n):ℤ))=(∑ a∈S,(-cz a)*((c:ℤ)*p6 m ((c*a) % M:ℕ))) - (∑ a∈S,(-cz a)*((c:ℤ)*p6 m c)) - (∑ a∈S,(-cz a)*((c:ℤ)*p6 m a))+(∑ a∈S,(-cz a)*(2*(D:ℤ)*(3:ℤ)^n*(((c*a)/M:ℕ):ℤ)*(invMod a (3^n):ℤ))):=by
   simp only [← 𝓗                     ,← 𝓁                     ]
   refine 𝒥                rfl fun a _ => by ring
  rw [hsp,h1,h2,h3,h4];ring
 rw [hrew] at ha9
 have hcop:IsCoprime P (-2:ℤ):=(𝓳.coprime_iff_not_dvd.mpr               (by decide)).pow_left
 exact hcop.dvd_of_dvd_mul_left ha9
section TDeriv
variable {R:Type*} [CommRing R]
private noncomputable def dop (f:PowerSeries R):PowerSeries R:=(1+PowerSeries.X)*PowerSeries.derivative R f
private lemma p12 (f g:PowerSeries R):dop (f+g)=dop f+dop g:=by
 simp [dop,map_add,mul_add]
private lemma p13 (f g:PowerSeries R):dop (f-g)=dop f-dop g:=by
 simp [dop,map_sub,mul_sub]
private lemma dop_C (r:R):dop (PowerSeries.C r)=0:=by
 simp [dop]
private lemma p14 (r:R) (f:PowerSeries R):dop (r•f)=r•dop f:=by
 simp [dop]
private lemma p15 (f g:PowerSeries R):dop (f*g)=dop f*g+f*dop g:=by
 simp only [dop,Derivation.leibniz,smul_eq_mul]
 ring
private lemma p16 (f:PowerSeries R):∀ r:ℕ,dop (f^r)=(r:R)•(f^(r-1)*dop f)
 | 0=>by simpa using dop_C (1:R)
 | r+1=>by
  rw [pow_succ,p15,p16 f r]
  rcases r with _ | r
  ·simp
  ·simp only [𝕁                 ,Nat.cast_succ,𝒸               ,map_add,map_one]
   have:f^(r+1)=f^r*f:=pow_succ f r
   rw [this];ring
private lemma p17:dop (1+PowerSeries.X:PowerSeries R)=1+PowerSeries.X:=by
 simp [dop,map_add]
private lemma p18 (d:ℕ):dop ((1+PowerSeries.X:PowerSeries R)^d)=(d:R)•((1+PowerSeries.X:PowerSeries R)^d):=by
 rcases d with _ | d
 ·simpa using dop_C (1:R)
 ·rw [p16,p17,𝕁                 ,← pow_succ]
private lemma p19 (s:ℕ) (f g:PowerSeries R):dop^[s] (f+g)=dop^[s] f+dop^[s] g:=by
 induction s generalizing f g with
 | zero=>rfl
 | succ s ih=>simp only [𝓱                          ,p12,ih]
private lemma p20 (s:ℕ) (f g:PowerSeries R):dop^[s] (f-g)=dop^[s] f-dop^[s] g:=by
 induction s generalizing f g with
 | zero=>rfl
 | succ s ih=>simp only [𝓱                          ,p13,ih]
private lemma p21 (s:ℕ) (r:R) (f:PowerSeries R):dop^[s] (r•f)=r•dop^[s] f:=by
 induction s generalizing f with
 | zero=>rfl
 | succ s ih=>simp only [𝓱                          ,p14,ih]
private lemma p22 {ι:Type*} (s:ℕ) (I:Finset ι) (f:ι → PowerSeries R):dop^[s] (∑ i∈I,f i)=∑ i∈I,dop^[s] (f i):=by
 classical
 induction I using 𝓛                   with
 | empty =>
  cases s with
  | zero=>simp
  | succ s =>
   have h0:∀ t,dop^[t] (0:PowerSeries R)=0:=fun t=>by
    induction t with
    | zero=>rfl
    | succ t iht =>
     simp [𝓇                           ,iht,show dop 0=0 by simpa using dop_C (0:R)]
   simp [h0]
 | insert a I ha ih=>rw [𝓡                 ha,p19,ih,𝓡                 ha]
private lemma p23 (s:ℕ) (r:R):dop^[s+1] (PowerSeries.C r)=0:=by
 rw [𝓱                          ,dop_C]
 induction s with
 | zero=>rfl
 | succ s ih =>
  rw [𝓇                           ,ih]
  simpa using dop_C (0:R)
private lemma p24 (s d:ℕ):dop^[s] ((1+PowerSeries.X:PowerSeries R)^d)=((d:R)^s)•((1+PowerSeries.X:PowerSeries R)^d):=by
 induction s with
 | zero=>simp
 | succ s ih =>
  rw [𝓇                           ,ih,p14,p18,smul_smul,pow_succ]
private lemma p25:∀ (s:ℕ) (f g:PowerSeries R),dop^[s] (f*g)=∑ k∈𝒜            (s+1),(s.choose k:R)•(dop^[s-k] f*dop^[k] g)
 | 0,f,g=>by simp
 | s+1,f,g=>by
  rw [𝓇                           ,p25 s f g]
  have hsum:dop (∑ k∈𝒜            (s+1),(s.choose k:R)•(dop^[s-k] f*dop^[k] g))=∑ k∈𝒜            (s+1),(s.choose k:R)•(dop^[s+1-k] f*dop^[k] g)+∑ k∈𝒜            (s+1),(s.choose k:R)•(dop^[s-k] f*dop^[k+1] g):=by
   rw [← 𝓁                     ]
   have hd1:=p22 1 (𝒜            (s+1))
    (fun k=>(s.choose k:R)•(dop^[s-k] f*dop^[k] g))
   simp only [𝖓                   ] at hd1
   rw [hd1]
   refine 𝒥                rfl fun k hk => ?_
   have hkle:k ≤ s:=Ħ.mp               (𝒱.mp                hk)
   rw [p14,p15,smul_add]
   have hsk:dop (dop^[s-k] f)=dop^[s+1-k] f:=by
    rw [← 𝓇                            dop (s-k),show (s-k).succ=s+1-k by omega]
   have hk1:dop (dop^[k] g)=dop^[k+1] g:=(𝓇                            dop k g).symm
   rw [hsk,hk1]
  rw [hsum]
  have hL:∑ k∈𝒜            (s+1),(s.choose k:R)•(dop^[s+1-k] f*dop^[k] g)=dop^[s+1] f*g+∑ k∈𝒜            s,(s.choose (k+1):R)•(dop^[s-k] f*dop^[k+1] g):=by
   rw [𝓘                     ]
   simp [add_comm]
  have hR:∑ k∈𝒜            (s+1),(s.choose k:R)•(dop^[s-k] f*dop^[k+1] g)=(∑ k∈𝒜            s,(s.choose k:R)•(dop^[s-k] f*dop^[k+1] g))+f*dop^[s+1] g:=by
   rw [𝓣                    ];simp
  have hT:∑ k∈𝒜            (s+2),((s+1).choose k:R)•(dop^[s+1-k] f*dop^[k] g)=dop^[s+1] f*g+(∑ k∈𝒜            s,((s+1).choose (k+1):R)•(dop^[s-k] f*dop^[k+1] g))+f*dop^[s+1] g:=by
   rw [𝓘                      _ (s+1),𝓣                     _ s]
   simp only [ă           ,ĉ                    ,𝔁           ,one_smul,Function.iterate_zero,id_eq,Nat.succ_sub_succ_eq_sub,𝕳           ,Nat.choose_self]
   abel
  rw [hL,hR,hT]
  have hmid:∑ k∈𝒜            s,(s.choose (k+1):R)•(dop^[s-k] f*dop^[k+1] g)+∑ k∈𝒜            s,(s.choose k:R)•(dop^[s-k] f*dop^[k+1] g)=∑ k∈𝒜            s,((s+1).choose (k+1):R)•(dop^[s-k] f*dop^[k+1] g):=by
   rw [← 𝓁                     ]
   refine 𝒥                rfl fun k _ => ?_
   rw [← add_smul,← 𝔶           ,add_comm (s.choose (k+1)),Nat.choose_succ_succ]
  rw [← hmid];abel
private noncomputable def p26:Polynomial R →+* PowerSeries R:=(𝔸                (1+PowerSeries.X:PowerSeries R)).toRingHom
private lemma p27 (s:ℕ) (P:Polynomial R):PowerSeries.constantCoeff (dop^[s] (p26 P))=∑ d∈P.support,P.coeff d*(d:R)^s:=by
 have hP:p26 P=∑ d∈P.support,P.coeff d•(1+PowerSeries.X:PowerSeries R)^d:=by
  simp only [p26,AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
  conv_lhs=>rw [P.as_sum_support_C_mul_X_pow]
  simp [map_sum,𝒸               ]
 rw [hP,p22,map_sum]
 refine 𝒥                rfl fun d _ => ?_
 rw [p21,p24,smul_smul,𝒸               ,map_mul]
 simp
private noncomputable def p28 (f:PowerSeries R):PowerSeries R:=PowerSeries.subst ((1+PowerSeries.X:PowerSeries R)^3-1) f
private lemma p29:PowerSeries.HasSubst ((1+PowerSeries.X:PowerSeries R)^3-1):=PowerSeries.HasSubst.of_constantCoeff_zero' (by
  change (PowerSeries.constantCoeff:PowerSeries R →+* R) ((1+PowerSeries.X)^3-1)=0
  simp)
private lemma p30 (f:PowerSeries R):p28 f=(PowerSeries.substAlgHom (p29 (R:=R))) f:=by
 rw [PowerSeries.coe_substAlgHom];rfl
private lemma p31 (f g:PowerSeries R):p28 (f*g)=p28 f*p28 g:=by
 simp [p30]
private lemma p32:p28 (1:PowerSeries R)=1:=by
 simp [p30]
private lemma p33 (f:PowerSeries R) (r:ℕ):p28 (f^r)=(p28 f)^r:=by
 simp [p30]
private lemma p34 (f:PowerSeries R):PowerSeries.constantCoeff (p28 f)=PowerSeries.constantCoeff f:=by
 have hc0:PowerSeries.constantCoeff ((1+PowerSeries.X:PowerSeries R)^3-1)=0:=by
  simp [map_sub]
 have hcs:=PowerSeries.constantCoeff_subst (p29 (R:=R)) f
 change PowerSeries.constantCoeff (p28 f)=∑ᶠ d:ℕ,(PowerSeries.coeff d f)•PowerSeries.constantCoeff (((1+PowerSeries.X:PowerSeries R)^3-1)^d) at hcs
 rw [hcs,finsum_eq_single _ 0]
 ·simp
 ·intro d hd
  have hpow:PowerSeries.constantCoeff
    (((1+PowerSeries.X:PowerSeries R)^3-1)^d)=0:=by
   rw [map_pow,hc0,zero_pow hd]
  change (PowerSeries.coeff d f)•PowerSeries.constantCoeff (((1+PowerSeries.X:PowerSeries R)^3-1)^d)=0
  rw [hpow,smul_zero]
private lemma p35 (f:PowerSeries R):dop (p28 f)=(3:R)•p28 (dop f):=by
 have hd:PowerSeries.derivative R (p28 f)=p28 (PowerSeries.derivative R f)*PowerSeries.derivative R ((1+PowerSeries.X:PowerSeries R)^3-1):=PowerSeries.derivative_subst (p29 (R:=R))
 have h1:p28 (dop f)=(1+PowerSeries.X)^3*p28 (PowerSeries.derivative R f):=by
  simp only [dop,p30,map_mul,map_add,map_one,PowerSeries.substAlgHom_X (p29 (R:=R)),add_sub_cancel]
 have h2:PowerSeries.derivative R ((1+PowerSeries.X:PowerSeries R)^3-1)=(3:R)•(1+PowerSeries.X)^2:=by
  rw [map_sub,show PowerSeries.derivative R (1:PowerSeries R)=0 from PowerSeries.derivative_one,sub_zero,PowerSeries.derivative_pow,map_add,PowerSeries.derivative_one,PowerSeries.derivative_X,zero_add,mul_one]
  rw [𝒸               ,map_ofNat];ring
 change (1+PowerSeries.X)*PowerSeries.derivative R (p28 f)=(3:R)•p28 (dop f)
 rw [hd,h1,h2,𝒸               ,𝒸               ]
 ring
private lemma p36 (k:ℕ) (f:PowerSeries R):dop^[k] (p28 f)=((3:R)^k)•p28 (dop^[k] f):=by
 induction k with
 | zero=>simp
 | succ k ih =>
  rw [𝓇                           ,ih,p14,p35,smul_smul,𝓇                           ,pow_succ]
private lemma p37 (c:R){f:PowerSeries R}
  (hf:PowerSeries.C c∣f):PowerSeries.C c∣dop f:=by
 rcases hf with ⟨g,rfl⟩
 refine ⟨dop g,?_⟩
 have h1:PowerSeries.C c*g=c•g:=(𝒸                c g).symm
 have h2:PowerSeries.C c*dop g=c•dop g:=(𝒸                c (dop g)).symm
 rw [h1,p14,h2]
end TDeriv
lemma gaussSum_shift_and_sq (D:ℕ) [NeZero D]
  {χ:DirichletCharacter ℂ D} (hprim:χ.IsPrimitive) (heven:χ (-1)=1)
  {cz:ZMod D → ℤ} (hcz:∀ x:ZMod D,χ x=(cz x:ℂ))
  {ζ:ℂ} (hζ:IsPrimitiveRoot ζ D) :
  let τ:ℂ:=∑ b:(ZMod D)ˣ,(cz b:ℂ)*ζ^(b:ZMod D).val
  (∀ a:ℕ,∑ b:(ZMod D)ˣ,(cz b:ℂ)*(ζ^(b:ZMod D).val)^a=(cz a:ℂ)*τ) ∧
  τ^2=(D:ℂ):=by
 let e:AddChar (ZMod D) ℂ:=AddChar.zmodChar D hζ.pow_eq_one
 have hgz:AddChar.IsPrimitive e:=AddChar.zmodChar_primitive_of_primitive_root D hζ
 have hquad:MulChar.IsQuadratic χ:=fun x=>by
  by_cases hu:IsUnit x
  ·obtain ⟨u,rfl⟩:=hu
   have h1:(cz u:ℂ)^𝓭            (ZMod D)ˣ=1:=by
    rw [← hcz,← map_pow,← Units.val_pow_eq_pow_val,pow_card_eq_one,Units.val_one,map_one]
   have h2:(cz u)^𝓭            (ZMod D)ˣ=1:=by exact_mod_cast h1
   have h3:(cz u).natAbs=1:=by
    have hp:=congrArg Int.natAbs h2;rw [Int.natAbs_pow,Int.natAbs_one] at hp
    by_contra hne;rcases (by omega:(cz u).natAbs=0∨2 ≤ (cz u).natAbs) with h0 | h2'
    ·rw [h0,zero_pow 𝕃.ne'               ] at hp;omega
    ·have:=Nat.one_lt_pow (𝕃                (α:=(ZMod D)ˣ)).ne' (show 1 < (cz u).natAbs by omega);omega
   rcases 𝖔             (cz u) with h | h <;> rw [hcz]
   ·right;left;exact_mod_cast h.trans (by simp [h3])
   ·right;right;exact_mod_cast h.trans (by simp [h3])
  ·left;exact χ.map_nonunit hu
 have hfL:∀ ψ:AddChar (ZMod D) ℂ,gaussSum χ ψ=∑ b:(ZMod D)ˣ,(cz b:ℂ)*ψ (b:ZMod D):=fun ψ=>by
  classical
  unfold gaussSum
  rw [← đ                 (𝕢                  (𝓀.image           fun u:(ZMod D)ˣ=>(u:ZMod D)))
   (fun x _ hx=>by
    rw [χ.map_nonunit (fun hu=>hx (𝔪.mpr                ⟨hu.unit,𝒴               _,rfl⟩)),zero_mul]),
   Finset.sum_image fun _ _ _ _ h=>Units.ext h]
  exact 𝒥                rfl fun b _ => by rw [hcz]
 have hτ_eq:gaussSum χ e=∑ b:(ZMod D)ˣ,(cz b:ℂ)*ζ^(b:ZMod D).val:=by
  rw [hfL];exact 𝒥                rfl fun b _ => by simp [e,AddChar.zmodChar_apply]
 refine ⟨fun a => ?_,?_⟩
 ·have hs:=gaussSum_mulShift_of_isPrimitive e hprim (a:ZMod D)
  rw [hquad.inv,hcz,hτ_eq,hfL] at hs
  rw [← hs];refine 𝒥                rfl fun b _ => ?_
  congr 1;change (ζ^(b:ZMod D).val)^a=ζ^((a:ZMod D)*(b:ZMod D)).val
  rw [← pow_mul,mul_comm,𝔦           ,𝒷               ,𝕙              ]
  conv_lhs=>rw [← 𝒶               (a*(b:ZMod D).val) D,pow_add,pow_mul,hζ.pow_eq_one,one_pow,mul_one]
 ·have h1:(gaussSum χ e)^2=∑ x:ZMod D,gaussSum χ (e.mulShift x)*e x:=by
   conv_lhs=>rw [sq,← mul_comm (gaussSum χ e)]
   conv_lhs=>arg 1;unfold gaussSum
   rw [𝔥             ];refine 𝒥                rfl fun x _ => ?_
   rw [gaussSum_mulShift_of_isPrimitive e hprim x,hquad.inv];ring
  rw [← hτ_eq,h1];unfold gaussSum;simp_rw [𝔥             ,AddChar.mulShift_apply]
  rw [𝓼              ,Fintype.sum_eq_single (-1:ZMod D) fun y hy=>by
   have h2:∑ x:ZMod D,χ y*e (x*y)*e x=χ y*∑ x:ZMod D,(e.mulShift (y+1)) x:=by
    rw [𝒪             ];refine 𝒥                rfl fun x _ => ?_
    rw [mul_assoc,AddChar.mulShift_apply,← AddChar.map_add_eq_mul];congr 2;ring
   obtain ⟨x₀,hx₀⟩:∃ x₀:ZMod D,(e.mulShift (y+1)) x₀≠1:=by
    by_contra hall;push Not at hall
    exact hgz (fun h=>hy (eq_neg_of_add_eq_zero_left h)) (by ext x;exact hall x)
   have hsh:(e.mulShift (y+1)) x₀*∑ x:ZMod D,(e.mulShift (y+1)) x=∑ x:ZMod D,(e.mulShift (y+1)) x:=by
    rw [𝒪             ];refine 𝓅                 (Equiv.addLeft x₀) _ _ fun x => ?_
    exact (AddChar.map_add_eq_mul _ x₀ x).symm
   have h0:∑ x:ZMod D,(e.mulShift (y+1)) x=0:=(mul_eq_zero.mp (show ((e.mulShift (y+1)) x₀-1) * _ = 0 by linear_combination hsh)).resolve_left
     (sub_ne_zero.mpr hx₀)
   rw [h2,h0,mul_zero]]
  have hneg:∀ x:ZMod D,e (x * -1)*e x=1:=fun x=>by
   rw [← AddChar.map_add_eq_mul,show x * -1+x=0 by ring,AddChar.map_zero_eq_one]
  simp only [hneg,mul_one,𝕊               ,𝕌               ,ZMod.card,heven,nsmul_eq_mul,one_mul]
private lemma p38 (f:ℕ → ℂ){B:ℝ} (hB:0 ≤ B)
  (hf:∀ k:ℕ,‖∑ j∈𝒜            k,f j‖ ≤ B)
  (w:ℕ → ℝ) (hw0:∀ n,0 ≤ w n) (hcn:∀ n,w (n+1) ≤ w n)
  {M N:ℕ} (hMN:M ≤ N) :
  ‖∑ n∈𝓷          M N,f n*(w n:ℂ)‖ ≤ 2*B*w M:=by
 let A:ℕ → ℂ:=fun k=>∑ j∈𝒜            k,f j
 have hA:∀ k,‖A k‖ ≤ B:=hf
 have hfA:∀ n,f n=A (n+1)-A n:=fun n=>by
  simp [A,𝓣                    ]
 rcases eq_or_lt_of_le hMN with rfl | hlt
 ·simp;exact mul_nonneg (mul_nonneg (by norm_num) hB) (hw0 M)
 ·obtain ⟨K,rfl⟩:∃ K,N=M+K+1:=⟨N-M-1,by omega⟩
  have habp:∀ K':ℕ,∑ n∈𝓷          M (M+K'+1),f n*(w n:ℂ)=A (M+K'+1)*(w (M+K'):ℂ)-A M*(w M:ℂ)+∑ n∈𝓷          M (M+K'),A (n+1)*((w n-w (n+1):ℝ):ℂ):=by
   intro K'
   induction K' with
   | zero =>
    simp only [add_zero,Finset.Ico_self,ė               ,Nat.Ico_succ_singleton,Finset.sum_singleton,hfA M]
    ring
   | succ K' ih =>
    have h1:M ≤ M+K'+1:=by omega
    have h2:M ≤ M+K':=by omega
    rw [show M+(K'+1)+1=(M+K'+1)+1 by omega,𝕍                       h1,ih,show M+(K'+1)=(M+K')+1 by omega,𝕍                       h2,hfA (M+K'+1)]
    push_cast;ring
  rw [habp K]
  have htel:∀ K':ℕ,∑ n∈𝓷          M (M+K'),(w n-w (n+1))=w M-w (M+K'):=by
   intro K'
   induction K' with
   | zero=>simp
   | succ K' ih =>
    have h2:M ≤ M+K':=by omega
    rw [show M+(K'+1)=(M+K')+1 by omega,𝕍                       h2,ih];ring
  have h1 : ‖A (M+K+1)*(w (M+K):ℂ)‖ ≤ B*w (M+K):=by
   rw [norm_mul,𝔾                ,𝔳                   (hw0 _)]
   exact mul_le_mul_of_nonneg_right (hA _) (hw0 _)
  have h2 : ‖A M*(w M:ℂ)‖ ≤ B*w M:=by
   rw [norm_mul,𝔾                ,𝔳                   (hw0 _)]
   exact mul_le_mul_of_nonneg_right (hA _) (hw0 _)
  have h3 : ‖∑ n∈𝓷          M (M+K),A (n+1)*((w n-w (n+1):ℝ):ℂ)‖ ≤ B*(w M-w (M+K)):=by
   calc ‖∑ n∈𝓷          M (M+K),A (n+1)*((w n-w (n+1):ℝ):ℂ)‖
       ≤ ∑ n∈𝓷          M (M+K),‖A (n+1)*((w n-w (n+1):ℝ):ℂ)‖ :=
         norm_sum_le _ _
     _ ≤ ∑ n∈𝓷          M (M+K),B*(w n-w (n+1)):=by
         refine ē                 fun n _ => ?_
         have hd:0 ≤ w n-w (n+1):=sub_nonneg.mpr (hcn n)
         rw [norm_mul,𝔾                ,𝔳                   hd]
         exact mul_le_mul_of_nonneg_right (hA _) hd
     _ = B*(w M-w (M+K)):=by rw [← 𝒪             ,htel K]
  calc ‖A (M+K+1)*(w (M+K):ℂ)-A M*(w M:ℂ) +
          ∑ n∈𝓷          M (M+K),A (n+1)*((w n-w (n+1):ℝ):ℂ)‖
      ≤ ‖A (M+K+1)*(w (M+K):ℂ)-A M*(w M:ℂ)‖ +
          ‖∑ n∈𝓷          M (M+K),A (n+1)*((w n-w (n+1):ℝ):ℂ)‖ :=
        norm_add_le _ _
    _ ≤ (‖A (M+K+1)*(w (M+K):ℂ)‖ + ‖A M*(w M:ℂ)‖) +
          B*(w M-w (M+K)):=add_le_add (norm_sub_le _ _) h3
    _ ≤ (B*w (M+K)+B*w M)+B*(w M-w (M+K)):=by linarith
    _ = 2*B*w M:=by ring
private lemma p39 (f:ℕ → ℂ){B:ℝ} (hB:0 ≤ B)
  (hf:∀ k,‖∑ j∈𝒜            k,f j‖ ≤ B)
  {L g0:ℂ} (hL:∀ M,‖L - ∑ n∈𝒜            M,f n*((((n+1:ℕ):ℝ)⁻¹ : ℝ):ℂ)‖ ≤ 2*B*((M+1:ℕ):ℝ)⁻¹)
  (w:ℝ → ℕ → ℝ) (hw0:∀ t∈Set.Ioo (0:ℝ) 1,∀ n,0 ≤ w t n)
  (hcn:∀ t∈Set.Ioo (0:ℝ) 1,∀ n,w t (n+1) ≤ w t n)
  (hw_le:∀ t∈Set.Ioo (0:ℝ) 1,∀ M,w t M ≤ ((M+1:ℕ):ℝ)⁻¹)
  (hg4:∀ n,ContinuousAt (fun t=>w t n) 0) (hgB:∀ n,w 0 n=((n+1:ℕ):ℝ)⁻¹)
  (G:ℝ → ℂ) (hgN:ContinuousAt G 0) (hG0:G 0=g0)
  (hh6:∀ t∈Set.Ioo (0:ℝ) 1,HasSum (fun n=>f n*(w t n:ℂ)) (G t)) :
  L=g0:=by
 refine eq_of_forall_dist_le fun ε hε => ?_
 obtain ⟨M,hM⟩:=exists_nat_gt (6*B/ε)
 have htailM:2*B*((M+1:ℕ):ℝ)⁻¹ < ε/3:=by
  rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  have:=(div_lt_iff₀ hε).mp hM;push_cast;linarith
 let SM:ℝ → ℂ:=fun t=>∑ n∈𝒜            M,f n*(w t n:ℂ)
 have hcontSM:ContinuousAt SM 0:=tendsto_finsetSum _ fun n _ => continuousAt_const.mul (𝔷.continuousAt.comp                         (hg4 n))
 obtain ⟨δ₁,hδ₁,hGδ⟩:=Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hgN (ε/6) (by positivity))
 obtain ⟨δ₂,hδ₂,hSδ⟩:=Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hcontSM (ε/6) (by positivity))
 set d:=min (1:ℝ) (min δ₁ δ₂)
 have hd_pos:0 < d:=lt_min zero_lt_one (lt_min hδ₁ hδ₂)
 set t:ℝ:=d/2
 have ht:t∈Set.Ioo (0:ℝ) 1:=⟨by positivity,by have:=min_le_left (1:ℝ) (min δ₁ δ₂);dsimp [t];linarith⟩
 have hdt:dist t 0=d/2:=by rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]
 have h1 : ‖G t-g0‖ < ε/6:=by
  simpa [dist_eq_norm,hG0] using hGδ (hdt.trans_lt (by linarith [(min_le_right (1:ℝ) (min δ₁ δ₂)).trans (min_le_left δ₁ δ₂)]))
 have h2 : ‖SM t-SM 0‖ < ε/6:=by
  simpa [dist_eq_norm] using hSδ (hdt.trans_lt (by linarith [(min_le_right (1:ℝ) (min δ₁ δ₂)).trans (min_le_right δ₁ δ₂)]))
 have h3 : ‖G t-SM t‖ ≤ 2*B*((M+1:ℕ):ℝ)⁻¹ := (le_of_tendsto (continuous_norm.continuousAt.tendsto.comp ((hh6 t ht).tendsto_sum_nat.sub tendsto_const_nhds))
   (by
    filter_upwards [𝖃                          M] with N hMN
    change ‖(∑ n∈𝒜            N,f n*(w t n:ℂ))-SM t‖ ≤ _
    rw [show (∑ n∈𝒜            N,f n*(w t n:ℂ))-SM t=∑ n∈𝓷          M N,f n*(w t n:ℂ) by
     linear_combination -(𝕺                            (fun n=>f n*(w t n:ℂ)) hMN)]
    exact p38 f hB hf _ (hw0 t ht) (hcn t ht) hMN)).trans
   (mul_le_mul_of_nonneg_left (hw_le t ht M) (by positivity))
 have hSM0:SM 0=∑ n∈𝒜            M,f n*((((n+1:ℕ):ℝ)⁻¹ : ℝ):ℂ):=by simp [SM,hgB]
 rw [dist_eq_norm,show L-g0=(L-SM 0) - (SM t-SM 0) - (G t-SM t)+(G t-g0) by ring]
 linarith [hSM0▸hL M,norm_add_le ((L-SM 0) - (SM t-SM 0) - (G t-SM t)) (G t-g0),norm_sub_le ((L-SM 0) - (SM t-SM 0)) (G t-SM t),norm_sub_le (L-SM 0) (SM t-SM 0)]
lemma cyclotomic_unit_ne_one (D:ℕ) [NeZero D] (hD:5 ≤ D) (hD3:¬ (3∣D))
  {χ:DirichletCharacter ℂ D} (hprim:χ.IsPrimitive) (hne:χ≠1) (heven:χ (-1)=1)
  {cz:ZMod D → ℤ} (hcz:∀ x:ZMod D,χ x=(cz x:ℂ)) :
  let ζ:ℂ:=𝖖           (2*Real.pi*Complex.I/(D:ℂ))
  (∏ b:(ZMod D)ˣ,((1-ζ^(b:ZMod D).val)^3/(1-ζ^(3*(b:ZMod D).val)))^(cz b))≠1:=by
 have:Fact (1 < D):=⟨by omega⟩
 intro ζ hu1
 have hζ:IsPrimitiveRoot ζ D:=𝕻                           D (by omega)
 have hbo:∀ b:(ZMod D)ˣ,1-ζ^(b:ZMod D).val≠0:=fun b h0=>b.ne_zero (by
  rw [← 𝒯                     (b:ZMod D),𝖘                       
   (hζ.dvd_of_pow_eq_one _ (sub_eq_zero.mp h0).symm) (𝓪           _),𝔯            ])
 let u3:(ZMod D)ˣ:=𝒦                  3 (𝒵.coprime_iff_not_dvd.mpr               hD3)
 have hpow3:∀ b:(ZMod D)ˣ,ζ^(3*(b:ZMod D).val)=ζ^((u3*b:(ZMod D)ˣ):ZMod D).val:=fun b=>by
  rw [Units.val_mul,show (u3:ZMod D)=3 from rfl,𝔦           ,show (3:ZMod D).val=3 % D from 𝒷                (n:=D) 3,𝕙              ]
  conv_lhs=>rw [← 𝒶               (3*(b:ZMod D).val) D,pow_add,pow_mul,hζ.pow_eq_one,one_pow,mul_one]
 have hχ_norm:∀ x:ZMod D,‖χ x‖ ≤ 1:=fun x=>by
  by_cases hu:IsUnit x
  ·obtain ⟨u,rfl⟩:=hu
   exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) zero_le_one (𝕃                (α:=(ZMod D)ˣ)).ne').mp
    (by rw [one_pow,← norm_pow,← map_pow,← Units.val_pow_eq_pow_val,pow_card_eq_one,Units.val_one,map_one,norm_one]))
  ·simp [MulChar.map_nonunit χ hu]
 have hpartial:∀ k:ℕ,‖∑ j∈𝒜            k,χ ((j+1:ℕ):ZMod D)‖ ≤ (D:ℝ):=fun k=>by
  have hper:∀ m:ℕ,∑ j∈𝒜            (m*D),χ ((j+1:ℕ):ZMod D)=0:=fun m=>by
   induction m with
   | zero=>simp
   | succ m ih =>
    rw [𝕲           ,Ā                   ,ih,zero_add,← Fin.sum_univ_eq_sum_range,← MulChar.sum_eq_zero_of_ne_one hne]
    refine 𝓅                 ⟨fun i:Fin D=>((i.1+1:ℕ):ZMod D),fun x=>⟨(x-1).val,𝓪           _⟩,fun i=>Fin.ext (by change (((i.1+1:ℕ):ZMod D)-1).val=i.1;simp [𝓨                      i.2]),fun x=>by simp⟩ _ _ fun i=>congrArg χ (by push_cast;simp)
  rw [← Nat.div_add_mod' k D,Ā                   ,hper,zero_add]
  exact (norm_sum_le _ _).trans ((ē                 fun _ _ => hχ_norm _).trans
   (by simpa using (ĺ           (α:=ℝ).mpr (𝓲          k (by omega)).le)))
 let f:ℕ → ℂ:=fun n=>χ ((n+1:ℕ):ZMod D)
 let w0:ℕ → ℝ:=fun n=>((n+1:ℕ):ℝ)⁻¹
 have hfo:∀ n,w0 (n+1) ≤ w0 n:=fun n=>inv_anti₀ (by positivity) (by exact_mod_cast 𝔤           (n+1))
 let S:ℕ → ℂ:=fun N=>∑ n∈𝒜            N,f n*(w0 n:ℂ)
 have hdu:∀ {u v:ℕ},u ≤ v → ‖S v-S u‖ ≤ 2*(D:ℝ)*w0 u:=fun {u v} huv=>by
  rw [show S v-S u=∑ n∈𝓷          u v,f n*(w0 n:ℂ) by
   linear_combination -(𝕺                            (fun n=>f n*(w0 n:ℂ)) huv)]
  exact p38 f (𝔏               D) hpartial w0 (fun _ => by positivity) hfo huv
 obtain ⟨L,hL⟩:=cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε=>by
  obtain ⟨M,hM⟩:=exists_nat_gt (2*(D:ℝ)/ε)
  have hMε:∀ {u v},M ≤ u → u ≤ v → dist (S v) (S u) < ε:=fun {u v} hMu huv =>
   have hw:w0 u ≤ w0 M:=inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hMu 1)
   (dist_eq_norm (S v) (S u)▸hdu huv).trans_lt ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_lt
    (by rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity)];have:=(div_lt_iff₀ hε).mp hM;push_cast;linarith))
  exact ⟨M,fun a ha b hb=>(le_total a b).elim (fun h=>dist_comm (S a) (S b)▸hMε ha h) (hMε hb)⟩)
 have hen:∀ M,‖L-S M‖ ≤ 2*(D:ℝ)*w0 M:=fun M=>le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hL.sub tendsto_const_nhds))
   (by filter_upwards [𝖃                          M] with N hMN;exact hdu hMN)
 have hL_eq:L=DirichletCharacter.LFunction χ 1:=p39 f (𝔏               D) hpartial hen
   (fun t n=>((n+1:ℕ):ℝ)^(-(1+t)))
   (fun _ _ _ => ě                (by positivity) _)
   (fun t ht n=>by
    rw [𝔮             (by positivity),𝔮             (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
     (Real.rpow_le_rpow (by positivity) (by exact_mod_cast 𝔤           (n+1)) (by linarith [ht.1])))
   (fun t ht M=>by
    rw [𝔮             (by positivity)]
    exact inv_anti₀ (by positivity) ((ĭ             ((M+1:ℕ):ℝ)).symm.trans_le
     (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ħ               1 M) (by linarith [ht.1]))))
   (fun n=>(Real.continuousAt_const_rpow (by positivity)).comp (continuous_neg.comp (continuous_const.add continuous_id)).continuousAt)
   (fun n=>by rw [add_zero,𝔮             (by positivity),ĭ            ])
   (fun t=>DirichletCharacter.LFunction χ ((1+t:ℝ):ℂ))
   (by
    have hc1:ContinuousAt (DirichletCharacter.LFunction χ) (((1+(0:ℝ):ℝ):ℂ)):=by
     simpa using (DirichletCharacter.differentiableAt_LFunction χ 1 (.inr hne)).continuousAt
    have hc2:ContinuousAt (fun t:ℝ=>((1+t:ℝ):ℂ)) 0:=(𝔷.comp                         (continuous_const.add continuous_id)).continuousAt
    exact ContinuousAt.comp (g:=DirichletCharacter.LFunction χ) hc1 hc2)
   (by simp)
   (fun t ht=>by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by simp [ht.1])]
    have hs:Summable (LSeries.term (χ ·) ((1+t:ℝ):ℂ)):=Summable.of_norm_bounded (g:=fun n:ℕ=>(n:ℝ)^(-(1+t)))
      (Real.summable_nat_rpow.mpr (by linarith [ht.1])) fun n=>by
       rcases eq_or_ne n 0 with rfl | hn
       ·rw [LSeries.term_zero,norm_zero,𝔯            ,Real.zero_rpow (by linarith [ht.1])]
       ·rw [LSeries.term_of_ne_zero hn,norm_div,Complex.norm_natCast_cpow_of_pos (𝒿                  hn),Complex.ofReal_re,𝔮             (𝔏               n),div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (ě                (𝔏               n) _)) (hχ_norm _)
    rw [LSeries,← hs.sum_add_tsum_nat_add 1,Finset.sum_range_one,LSeries.term_zero,zero_add]
    exact (((summable_nat_add_iff 1).mpr hs).hasSum).congr_fun fun n=>by
     simp only [LSeries.term_of_ne_zero (Ġ                n),f,div_eq_mul_inv,𝔮             (by positivity:(0:ℝ) ≤ (n+1:ℕ)),Complex.ofReal_inv,Complex.ofReal_cpow (by positivity:(0:ℝ) ≤ (n+1:ℕ)),𝖐                     ])
 have hhK:L.im=0:=tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hL)
  (by convert tendsto_const_nhds (x:=(0:ℝ)) with N;simp [S,f,w0,hcz,← Complex.ofReal_intCast])
 have heK:L.re≠0:=fun hr=>DirichletCharacter.LFunction_apply_one_ne_zero hne (hL_eq▸𝖕           hr hhK)
 obtain ⟨hshift,hτ_sq⟩:=gaussSum_shift_and_sq D hprim heven hcz hζ
 set τ:ℂ:=∑ b:(ZMod D)ˣ,(cz b:ℂ)*ζ^(b:ZMod D).val
 have hτ_ne:τ≠0:=fun h0=>(𝓑.mpr                (by omega):(D:ℂ)≠0) (by rw [← hτ_sq,h0];simp)
 have hτ_im:τ.im=0:=by
  have hi:=congrArg İ          hτ_sq;have hr:=congrArg Ć          hτ_sq
  simp only [sq,Complex.mul_im,𝕽             ,Complex.natCast_im,Complex.natCast_re] at hi hr
  exact (mul_eq_zero.mp (show τ.re*τ.im=0 by linarith)).resolve_left
   fun h0=>by have hd:(0:ℝ) < D:=ķ.mpr            (by omega);nlinarith
 have hτ_re_ne:τ.re≠0:=fun hr=>hτ_ne (𝖕           hr hτ_im)
 let g:ℝ → ℂ:=fun r => -∑ b:(ZMod D)ˣ,(cz b:ℂ)*Ī           (1 - (r:ℂ)*ζ^(b:ZMod D).val)
 have hslit:∀ b:(ZMod D)ˣ,1-ζ^(b:ZMod D).val∈Complex.slitPlane:=fun b=>by
  have hexp:ζ^(b:ZMod D).val=𝖖           (((2*Real.pi*((b:ZMod D).val:ℝ)/(D:ℝ):ℝ):ℂ)*Complex.I):=by
   dsimp only [ζ];rw [← Complex.exp_nat_mul];congr 1;push_cast;ring
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [Complex.sub_re,Complex.one_re,hexp,Complex.exp_ofReal_mul_I_re,sub_pos]
  refine lt_of_le_of_ne (Real.cos_le_one _) fun hc=>hbo b ?_
  have hs:Real.sin (2*Real.pi*((b:ZMod D).val:ℝ)/(D:ℝ))=0:=by
   nlinarith [Real.sin_sq_add_cos_sq (2*Real.pi*((b:ZMod D).val:ℝ)/(D:ℝ))]
  rw [hexp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,hc,hs];simp
 have habel:τ*L=g 1:=by
  suffices L=τ⁻¹ * g 1 by rw [this,mul_inv_cancel_left₀ hτ_ne]
  exact p39 f (𝔏               D) hpartial hen
   (fun t n=>(1-t)^(n+1)/((n+1:ℕ):ℝ))
   (fun t ht n=>div_nonneg (pow_nonneg (by linarith [ht.2]) _) (by positivity))
   (fun t ht n=>by
    have hstep:(1-t)^(n+2) ≤ (1-t)^(n+1):=by
     rw [pow_succ];exact mul_le_of_le_one_right (pow_nonneg (by linarith [ht.2]) _) (by linarith [ht.1])
    exact (div_le_div_of_nonneg_right hstep (by positivity)).trans
     (div_le_div_of_nonneg_left (pow_nonneg (by linarith [ht.2]) _) (by positivity) (by exact_mod_cast 𝔤           (n+1))))
   (fun t ht M=>by
    simpa [div_eq_mul_inv] using mul_le_of_le_one_left (by positivity)
     (pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])))
   (fun n=>(((continuous_const.sub continuous_id).pow (n+1)).continuousAt).div_const _)
   (fun n=>by simp)
   (fun t=>τ⁻¹ * g (1-t))
   (continuousAt_const.mul (ContinuousAt.neg (tendsto_finsetSum _ fun b _ => continuousAt_const.mul
    ((continuousAt_clog (by simpa using hslit b)).comp
     (continuous_const.sub ((𝔷.comp                         (continuous_const.sub continuous_id)).mul continuous_const)).continuousAt))))
   (by simp)
   (fun t ht=>by
    have hζn:∀ k,‖ζ^k‖ = 1:=fun k=>by simp [norm_pow,hζ.norm'_eq_one (by omega)]
    have hs:HasSum (fun n:ℕ=>τ*(f n*((((1-t)^(n+1)/((n+1:ℕ):ℝ):ℝ):ℂ)))) (g (1-t)):=by
     have h1:=hasSum_sum (s:=(𝓀          :Finset (ZMod D)ˣ)) fun b _ => (show HasSum (fun n:ℕ=>(((1-t:ℝ):ℂ)*ζ^(b:ZMod D).val)^(n+1)/((n+1:ℕ):ℂ))
       (-Ī           (1 - ((1-t:ℝ):ℂ)*ζ^(b:ZMod D).val)) by
       simpa [Nat.cast_add_one] using Complex.hasSum_taylorSeries_neg_log'
        (by rw [norm_mul,show (1 - (t:ℂ))=((1-t:ℝ):ℂ) by push_cast;rfl,𝔾                ,𝔳                   (by linarith [ht.2]),hζn];linarith [ht.1])).mul_left (cz b:ℂ)
     simp only [mul_neg,𝓴                     ] at h1
     refine h1.congr_fun fun n => ?_
     have hp:(∑ b:(ZMod D)ˣ,(cz b:ℂ)*((((1-t:ℝ):ℂ)*ζ^(b:ZMod D).val)^(n+1)/((n+1:ℕ):ℂ)))=(((1-t:ℝ):ℂ)^(n+1)/((n+1:ℕ):ℂ))*∑ b:(ZMod D)ˣ,(cz b:ℂ)*(ζ^(b:ZMod D).val)^(n+1):=by
      rw [𝒪             ];exact 𝒥                rfl fun b _ => by rw [mul_pow];ring
     rw [hp,hshift (n+1)];simp only [f,hcz,Complex.ofReal_div,Complex.ofReal_pow,𝖐                     ];ring
    simpa [← mul_assoc,inv_mul_cancel₀ hτ_ne] using hs.mul_left τ⁻¹)
 have hgZ:∑ b:(ZMod D)ˣ,(cz b:ℝ)*𝕞        ‖1-ζ^(b:ZMod D).val‖ ≠ 0:=fun h0=>by
  have hre:=congrArg Ć          habel
  simp only [g,𝕽             ,hτ_im,hhK,mul_zero,sub_zero,Complex.neg_re,Complex.re_sum,Complex.intCast_re,Complex.intCast_im,zero_mul,Complex.ofReal_one,one_mul,Complex.log_re] at hre
  exact mul_ne_zero hτ_re_ne heK (by linarith)
 have hdG:∀ x y:ZMod D,(cz (x*y):ℝ)=(cz x:ℝ)*(cz y:ℝ):=fun x y=>by
  exact_mod_cast (show cz (x*y)=cz x*cz y by exact_mod_cast (by push_cast;rw [← hcz,← hcz,← hcz,map_mul]:(cz (x*y):ℂ) = ↑(cz x*cz y)))
 have hht : |(cz (u3:ZMod D):ℝ)| ≤ 1:=by simpa [hcz] using hχ_norm u3
 have hio:(cz (u3:ZMod D):ℝ)*(cz (u3:ZMod D):ℝ)=1:=by
  have h1:cz u3*cz (↑u3⁻¹)=1:=by exact_mod_cast (by rw [← hdG,← Units.val_mul,mul_inv_cancel,Units.val_one];exact_mod_cast (hcz 1).symm.trans (map_one χ):(cz u3:ℝ)*cz (↑u3⁻¹)=1)
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h1) with h | h <;> rw [h] <;> norm_num
 have hhl:(0:ℝ)=(3 - (cz (u3:ZMod D):ℝ))*∑ b:(ZMod D)ˣ,(cz b:ℝ)*𝕞        ‖1-ζ^(b:ZMod D).val‖ := by
  calc (0:ℝ)=𝕞        ‖∏ b:(ZMod D)ˣ,((1-ζ^(b:ZMod D).val)^3/(1-ζ^(3*(b:ZMod D).val)))^(cz b)‖ := by simp [hu1]
    _ = ∑ b:(ZMod D)ˣ,(3*((cz b:ℝ)*𝕞        ‖1-ζ^(b:ZMod D).val‖) -
          (cz b:ℝ)*𝕞        ‖1-ζ^((u3*b:(ZMod D)ˣ):ZMod D).val‖):=by
        rw [norm_prod,Real.log_prod fun b _ => norm_ne_zero_iff.mpr (zpow_ne_zero _ (div_ne_zero (pow_ne_zero 3 (hbo b)) (hpow3 b▸hbo _)))]
        refine 𝒥                rfl fun b _ => ?_
        rw [hpow3 b,norm_zpow,Real.log_zpow,norm_div,
          Real.log_div (norm_ne_zero_iff.mpr (pow_ne_zero 3 (hbo b))) (norm_ne_zero_iff.mpr (hbo (u3*b))),
          norm_pow,Real.log_pow];push_cast;ring
    _ = _ := by
        rw [𝓗                     ,← 𝒪             ,sub_mul,
          show (∑ b:(ZMod D)ˣ,(cz b:ℝ)*𝕞        ‖1-ζ^((u3*b:(ZMod D)ˣ):ZMod D).val‖) =
            (cz (u3:ZMod D):ℝ)*∑ c:(ZMod D)ˣ,(cz c:ℝ)*𝕞        ‖1-ζ^(c:ZMod D).val‖ by
            rw [𝒪             ];refine 𝓅                 (Equiv.mulLeft u3) _ _ fun b => ?_
            simp only [Equiv.coe_mulLeft,Units.val_mul,hdG,← mul_assoc,hio,one_mul]]
 exact mul_ne_zero (by linarith [(abs_le.mp hht).2]) hgZ hhl.symm
lemma not_three_dvd_div_padicValNat {r:ℕ} (hr:1 ≤ r):¬ (3∣r/3^padicValNat 3 r):=by
 have:Fact (𝓩         3):=⟨𝒵              ⟩
 intro hd
 have hmul:3^(padicValNat 3 r+1)∣r:=by
  have h1:r=3^padicValNat 3 r*(r/3^padicValNat 3 r):=(𝓃                   pow_padicValNat_dvd).symm
  obtain ⟨k,hk⟩:=hd
  exact ⟨k,by rw [pow_succ];linear_combination h1+3^padicValNat 3 r*hk⟩
 have hle:=(padicValNat_dvd_iff_le (by omega)).mp hmul
 omega
private noncomputable def p40 {R:Type*} [CommRing R]
  (h3u:∀ k:ℕ,¬ (3∣k) → IsUnit (k:R)) (r:ℕ):R :=
 if hr:1 ≤ r then
  -(3:R)^(r-padicValNat 3 r)*(((h3u (r/3^padicValNat 3 r) (not_three_dvd_div_padicValNat hr)).unit⁻¹ : Rˣ):R)
 else 0
private lemma p41 {R:Type*} [CommRing R]
  (h3u:∀ k:ℕ,¬ (3∣k) → IsUnit (k:R)) :
  p40 h3u 1 = -(3:R):=by
 have:Fact (𝓩         3):=⟨𝒵              ⟩
 have hv:padicValNat 3 1=0:=padicValNat_one_right 3
 simp only [p40,dif_pos (le_rfl:1 ≤ 1),hv,ă           ,pow_one,pow_zero,Nat.div_one]
 set u:=(h3u 1 (by norm_num)).unit
 have hu1:((u⁻¹ : Rˣ):R)=1:=by
  have h:(u:R)*((u⁻¹ : Rˣ):R)=1:=Units.mul_inv u
  have huc:(u:R)=((1:ℕ):R):=IsUnit.unit_spec _
  rw [huc,𝔁           ,one_mul] at h;exact h
 rw [hu1,mul_one]
private lemma p42 {R:Type*} [CommRing R]
  (h3u:∀ k:ℕ,¬ (3∣k) → IsUnit (k:R)){r:ℕ} (hr:1 ≤ r) :
  (r:R)*p40 h3u r = -(3:R)^r:=by
 have:Fact (𝓩         3):=⟨𝒵              ⟩
 simp only [p40,dif_pos hr]
 set v:=padicValNat 3 r
 set r':=r/3^v
 have hvr:v ≤ r:=by
  have h1:3^v ≤ r:=𝓌             (by omega) pow_padicValNat_dvd
  exact le_trans (𝔎               (by norm_num)).le h1
 have hr_eq:(r:R)=(3:R)^v*(r':R):=by
  have:r=3^v*r':=(𝓃                   pow_padicValNat_dvd).symm
  conv_lhs=>rw [this]
  push_cast;rfl
 set u:=(h3u r' (not_three_dvd_div_padicValNat hr)).unit
 have hu:(r':R)*((u⁻¹ : Rˣ):R)=1:=by
  have:(r':R)=(u:R):=(IsUnit.unit_spec _).symm
  rw [this];exact Units.mul_inv u
 calc (r:R)*(-(3:R)^(r-v)*((u⁻¹ : Rˣ):R))
     = -((3:R)^v*(3:R)^(r-v))*((r':R)*((u⁻¹ : Rˣ):R)):=by
         rw [hr_eq];ring
   _ = -(3:R)^r:=by rw [← pow_add,Nat.add_sub_cancel' hvr,hu,mul_one]
private lemma p43 {R:Type*} [CommRing R]
  (h3u:∀ k:ℕ,¬ (3∣k) → IsUnit (k:R)){r:ℕ} (hr:1 ≤ r) :
  (3:R)^(r-padicValNat 3 r)∣p40 h3u r:=by
 simp only [p40,dif_pos hr]
 exact ⟨-(((h3u _ (not_three_dvd_div_padicValNat hr)).unit⁻¹ : Rˣ):R),by ring⟩
private lemma p44 {R S:Type*} [CommRing R] [CommRing S] (φ:R →+* S)
  (h3uR:∀ k:ℕ,¬ (3∣k) → IsUnit (k:R))
  (h3uS:∀ k:ℕ,¬ (3∣k) → IsUnit (k:S)) (r:ℕ) :
  φ (p40 h3uR r)=p40 h3uS r:=by
 by_cases hr:1 ≤ r
 ·simp only [p40,dif_pos hr,map_mul,map_neg,map_pow,map_ofNat]
  congr 1
  set r':=r/3^padicValNat 3 r
  set uR:=(h3uR r' (not_three_dvd_div_padicValNat hr)).unit
  set uS:=(h3uS r' (not_three_dvd_div_padicValNat hr)).unit
  have hmul:(uS:S)*φ ((uR⁻¹ : Rˣ):R)=1:=by
   have h1:(uS:S)=φ (uR:R):=by
    rw [IsUnit.unit_spec,IsUnit.unit_spec,map_natCast]
   rw [h1,← map_mul,Units.mul_inv,map_one]
  calc φ ((uR⁻¹ : Rˣ):R)
      = ((uS⁻¹ : Sˣ):S)*((uS:S)*φ ((uR⁻¹ : Rˣ):R)):=by
          rw [← mul_assoc,Units.inv_mul,one_mul]
    _ = ((uS⁻¹ : Sˣ):S):=by rw [hmul,mul_one]
 ·simp [p40,dif_neg hr]
private noncomputable def p45 {R:Type*} [CommRing R]
  (h3u:∀ k:ℕ,¬ (3∣k) → IsUnit (k:R)) (K:ℕ) (q:R):R :=
 ∑ r∈𝒳          1 K,p40 h3u r*q^r
private lemma p46 {R:Type*} [CommRing R]
  (h3u:∀ k:ℕ,¬ (3∣k) → IsUnit (k:R)) (K:ℕ) :
  p45 h3u K (0:R)=0:=by
 refine 𝔟                  fun r hr => ?_
 have hr1:1 ≤ r:=(𝒽.mp              hr).1
 rw [zero_pow (by omega),mul_zero]
private lemma p47 {R S:Type*} [CommRing R] [CommRing S] (φ:R →+* S)
  (h3uR:∀ k:ℕ,¬ (3∣k) → IsUnit (k:R))
  (h3uS:∀ k:ℕ,¬ (3∣k) → IsUnit (k:S)) (K:ℕ) (q:R) :
  φ (p45 h3uR K q)=p45 h3uS K (φ q):=by
 simp only [p45,map_sum,map_mul,map_pow,p44 φ h3uR h3uS]
private lemma p48 {R:Type*} [CommRing R]
  (h3u:∀ k:ℕ,¬ (3∣k) → IsUnit (k:R))
  (htf:∀ m:ℕ,1 ≤ m → ∀ x:R,(m:R)*x=0 → x=0)
  {n:ℕ} (hn:2 ≤ n) (q₁ q₂:R) :
  (3:R)^(n+1)∣(p45 h3u (2*n) q₁+p45 h3u (2*n) q₂-p45 h3u (2*n) (q₁+q₂-3*q₁*q₂)):=by
 set K:=2*n
 have hK1:1 ≤ K:=by omega
 let gP:Polynomial R:=𝒬           *(𝒞            (q₁+q₂)-𝒞            (3*q₁*q₂)*𝒬           )
 let P:Polynomial R:=∑ r∈𝒳          1 K,𝒞            (p40 h3u r)*((𝒞            q₁*𝒬           )^r+(𝒞            q₂*𝒬           )^r-gP^r)
 have heval:P.eval 1=p45 h3u K q₁+p45 h3u K q₂-p45 h3u K (q₁+q₂-3*q₁*q₂):=by
  simp only [P,gP,𝔑                        ,𝖊                  ,𝖗                ,𝓽                  ,𝖋                  ,𝓖                  ,𝔇                ,mul_one,one_mul,p45]
  simp only [mul_sub,mul_add,𝓗                     ,𝓁                     ]
 have hc0:P.coeff 0=0:=by
  rw [𝕜                                 ]
  simp only [P,gP,𝔑                        ,𝖊                  ,𝖗                ,𝓽                  ,𝖋                  ,𝓖                  ,𝔇                ,mul_zero,zero_mul]
  refine 𝔟                  fun r hr => ?_
  have hr1:1 ≤ r:=(𝒽.mp              hr).1
  simp [zero_pow (show r≠0 by omega)]
 have hhF:∀ m:ℕ,1 ≤ m → m ≤ K → P.coeff m=0:=fun m hm1 hmK=>htf m hm1 _ (by
  rw [show (m:R)*P.coeff m=(𝒲                     P).coeff (m-1) by
   rw [ō                          ,show m-1+1=m by omega,𝔉            hm1];simp [mul_comm]]
  let u1:Polynomial R:=1-𝒞            (3*q₁)*𝒬           
  let u2:Polynomial R:=1-𝒞            (3*q₂)*𝒬           
  have hu12:1-𝒞            (3:R)*gP=u1*u2:=by
   simp only [u1,u2,gP,map_add,map_mul];ring
  have hgeom:∀ z:Polynomial R,(∑ r∈𝒳          1 K,𝒞            (-(3:R)^r)*z^(r-1))*(1-𝒞            3*z)=𝒞            (-3)*(1 - (𝒞            3*z)^K):=fun z=>by
   have hr:(∑ r∈𝒳          1 K,𝒞            (-(3:R)^r)*z^(r-1))=𝒞            (-3)*∑ j∈𝒜            K,(𝒞            3*z)^j:=by
    rw [𝒪             ,show 𝒳          1 K=𝓷          1 (K+1) by ext x;simp,Finset.sum_Ico_eq_sum_range,show K+1-1=K by omega]
    refine 𝒥                rfl fun j _ => ?_
    simp only [add_comm 1 j,𝕁                 ,pow_succ',mul_pow,map_neg,map_mul,map_pow];ring
   rw [hr,mul_assoc,geom_sum_mul_neg]
  have hder:∀ f:Polynomial R,𝒲                     (∑ r∈𝒳          1 K,𝒞            (p40 h3u r)*f^r)=𝒲                     f*∑ r∈𝒳          1 K,𝒞            (-(3:R)^r)*f^(r-1):=fun f=>by
   rw [map_sum,𝒪             ];refine 𝒥                rfl fun r hr => ?_
   rw [𝔭                          ,Ň                        ]
   have hlc:𝒞            (p40 h3u r)*(r:Polynomial R)=𝒞            (-(3:R)^r):=by
    rw [← 𝕀                      ,← 𝖛               ,mul_comm,p42 h3u (𝒽.mp              hr).1]
   rw [← hlc];simp only [𝕀                      ];ring
  have hXK:𝒬           ^K∣𝒲                     P*(u1*u2):=by
   let SOf:Polynomial R → Polynomial R:=fun z=>∑ r∈𝒳          1 K,𝒞            (-(3:R)^r)*z^(r-1)
   have hdP:𝒲                     P=𝒞            q₁*SOf (𝒞            q₁*𝒬           )+𝒞            q₂*SOf (𝒞            q₂*𝒬           )-𝒲                     gP*SOf gP:=by
    simp only [P,SOf,mul_sub,mul_add,𝓗                     ,𝓁                     ,map_sub,map_add,hder,𝔭                          ,Ŋ                      ,mul_one]
   have h1:SOf (𝒞            q₁*𝒬           )*u1=𝒞            (-3)*(1 - (𝒞            3*(𝒞            q₁*𝒬           ))^K):=by
    simpa only [u1,SOf,map_mul,mul_assoc] using hgeom (𝒞            q₁*𝒬           )
   have h2:SOf (𝒞            q₂*𝒬           )*u2=𝒞            (-3)*(1 - (𝒞            3*(𝒞            q₂*𝒬           ))^K):=by
    simpa only [u2,SOf,map_mul,mul_assoc] using hgeom (𝒞            q₂*𝒬           )
   have h3:SOf gP*(u1*u2)=𝒞            (-3)*(1 - (𝒞            3*gP)^K):=hu12▸hgeom gP
   have hdg:𝒞            (-3)*𝒲                     gP=𝒞            (-(3*q₁))*u2+u1*𝒞            (-(3*q₂)):=by
    rw [map_neg,neg_mul,show -(𝒞            (3:R)*𝒲                     gP)=𝒲                     (u1*u2) by rw [← hu12,map_sub,ň                        ,zero_sub,𝔭                          ],ŉ                        ,show 𝒲                     u1=𝒞            (-(3*q₁)) by simp [u1,map_neg],show 𝒲                     u2=𝒞            (-(3*q₂)) by simp [u2,map_neg]]
   have hpr:𝒲                     P*(u1*u2)=𝒞            (3*q₁)*u2*(𝒞            3*(𝒞            q₁*𝒬           ))^K+𝒞            (3*q₂)*u1*(𝒞            3*(𝒞            q₂*𝒬           ))^K-𝒞            3*𝒲                     gP*(𝒞            3*gP)^K:=by
    set A1:=𝒞            q₁*𝒬           ;set A2:=𝒞            q₂*𝒬           
    rw [hdP,show (𝒞            q₁*SOf A1+𝒞            q₂*SOf A2-𝒲                     gP*SOf gP)*(u1*u2)=𝒞            q₁*(SOf A1*u1)*u2+𝒞            q₂*(SOf A2*u2)*u1-𝒲                     gP*(SOf gP*(u1*u2)) by ring,h1,h2,h3]
    have halg:𝒞            q₁*(𝒞            (-3)*(1 - (𝒞            3*A1)^K))*u2+𝒞            q₂*(𝒞            (-3)*(1 - (𝒞            3*A2)^K))*u1-𝒲                     gP*(𝒞            (-3)*(1 - (𝒞            3*gP)^K))=(𝒞            (-(3*q₁))*u2+u1*𝒞            (-(3*q₂))-𝒞            (-3)*𝒲                     gP)+(𝒞            (3*q₁)*u2*(𝒞            3*A1)^K+𝒞            (3*q₂)*u1*(𝒞            3*A2)^K-𝒞            3*𝒲                     gP*(𝒞            3*gP)^K):=by
     simp only [map_neg,map_mul];ring
    rw [halg,hdg,sub_self,zero_add]
   rw [hpr]
   exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ⟨𝒞            3*𝒞            q₁,by ring⟩ K) _)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ⟨𝒞            3*𝒞            q₂,by ring⟩ K) _))
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ⟨𝒞            3*(𝒞            (q₁+q₂)-𝒞            (3*q₁*q₂)*𝒬           ),by dsimp [gP];ring⟩ K) _)
  have hz:∀ j < K,(𝒲                     P).coeff j=0:=fun j=>𝖜                       j fun j ih hj=>by
    obtain ⟨W,hW⟩:=hXK
    have hc:(𝒲                     P*(u1*u2)).coeff j=0:=by
     rw [hW,𝕪                          ,if_neg (by omega)]
    rw [Ō                   ,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,𝓣                    ,𝔟                  fun i hi=>by have:=𝒱.mp                hi;rw [ih i this (by omega),zero_mul],zero_add,𝕳           ,show (u1*u2).coeff 0=1 by rw [𝕜                                 ];simp [u1,u2],mul_one] at hc
    exact hc
  exact hz (m-1) (by omega))
 have hgq:∀ m:ℕ,K+1 ≤ m → (3:R)^(n+1)∣P.coeff m:=by
  have:Fact (𝓩         3):=⟨𝒵              ⟩
  intro m hm
  simp only [P,𝕮                         ,𝔡                     ,ŋ                   ,Ŏ                   ]
  refine 𝓥              fun r hr => ?_
  obtain ⟨hr1,hrK⟩:=𝒽.mp              hr
  have h1:((𝒞            q₁*𝒬           )^r).coeff m=0:=by
   rw [mul_pow,← 𝔹               ,𝔡                     ,𝕂                     ,if_neg (by omega),mul_zero]
  have h2:((𝒞            q₂*𝒬           )^r).coeff m=0:=by
   rw [mul_pow,← 𝔹               ,𝔡                     ,𝕂                     ,if_neg (by omega),mul_zero]
  rw [h1,h2,add_zero,zero_sub,mul_neg]
  refine dvd_neg.mpr ?_
  have hgr:(3:R)^(m-r)∣(gP^r).coeff m:=by
   have hhh:gP^r=𝒬           ^r*(𝒞            (q₁+q₂)+𝒞            (-(3*q₁*q₂))*𝒬           )^r:=by
    dsimp only [gP];rw [mul_pow];congr 1
    simp [map_neg,sub_eq_add_neg]
   rw [hhh,𝕪                          ,if_pos (by omega:r ≤ m)]
   rw [add_comm,add_pow,𝕮                         ]
   refine 𝓥              fun i _ => ?_
   have heH:(𝒞            (-(3*q₁*q₂))*𝒬           )^i*𝒞            (q₁+q₂)^(r-i)*(r.choose i:Polynomial R)=𝒞            ((-(3*q₁*q₂))^i*(q₁+q₂)^(r-i)*(r.choose i:R))*𝒬           ^i:=by
    rw [mul_pow,← 𝔹               ,← 𝔹               ,← 𝕀                      ]
    simp only [𝖛               ];ring
   rw [heH,𝔡                     ,𝕂                     ]
   split_ifs with him
   ·subst him;rw [mul_one]
    refine ⟨(-(q₁*q₂))^(m-r)*(q₁+q₂)^(r - (m-r))*(r.choose (m-r):R),?_⟩
    rw [show -(3*q₁*q₂)=(3:R)*(-(q₁*q₂)) by ring,mul_pow];ring
   ·simp
  have hlc:=p43 h3u hr1
  have hmul:=mul_dvd_mul hlc hgr
  rw [← pow_add] at hmul
  have hv_lt:padicValNat 3 r < n:=by
   have h3v:3^padicValNat 3 r ≤ r:=𝓌             (by omega) pow_padicValNat_dvd
   have hh8:2*n < 3^n:=by
    clear * - hn
    induction n,hn using 𝕼                with
    | base=>norm_num
    | succ k hk ih =>
     rw [pow_succ'];omega
   have:3^padicValNat 3 r < 3^n:=lt_of_le_of_lt (h3v.trans hrK) hh8
   exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
  have hv_le_r:padicValNat 3 r ≤ r:=le_trans (𝔎               (by norm_num)).le (𝓌             (by omega) pow_padicValNat_dvd)
  exact dvd_trans (pow_dvd_pow 3 (by omega)) hmul
 rw [← heval,Ņ                           ]
 refine 𝓥              fun m _ => ?_
 rw [one_pow,mul_one]
 rcases eq_or_ne m 0 with rfl | hm0
 ·simp [hc0]
 ·rcases le_or_gt m K with hmK | hmgt
  ·simp [hhF m (by omega) hmK]
  ·exact hgq m (by omega)
private lemma p49 {R:Type*} [CommRing R]
  (h3u:∀ k:ℕ,¬ (3∣k) → IsUnit (k:R))
  (htf:∀ m:ℕ,1 ≤ m → ∀ x:R,(m:R)*x=0 → x=0)
  {n:ℕ} (hn:2 ≤ n){ι:Type*} (I:Finset ι)
  (q qinv:ι → R) (hinv:∀ i∈I,(1-3*q i)*(1-3*qinv i)=1)
  (e:ι → ℤ) :
  ∃ qProd:R,1-3*qProd=∏ i∈I,(if 0 ≤ e i then (1-3*q i)^(e i).natAbs
     else (1-3*qinv i)^(e i).natAbs) ∧
   (3:R)^(n+1)∣((∑ i∈I,(e i:R)*p45 h3u (2*n) (q i))-p45 h3u (2*n) qProd):=by
 classical
 have hc5:∀ (x:R) (k:ℕ),∃ qk:R,1-3*qk=(1-3*x)^k∧(3:R)^(n+1)∣((k:R)*p45 h3u (2*n) x-p45 h3u (2*n) qk):=by
  intro x k
  induction k with
  | zero=>exact ⟨0,by simp,by simp [p46]⟩
  | succ k ih =>
   obtain ⟨qk,hqk,hdvd⟩:=ih
   refine ⟨x+qk-3*x*qk,by rw [pow_succ',← hqk];ring,?_⟩
   have hadd:=p48 h3u htf hn x qk
   have hsum:=dvd_add hdvd hadd
   convert hsum using 1;push_cast;ring
 have heY:∀ {x y:R},(1-3*x)*(1-3*y)=1 → (3:R)^(n+1)∣(p45 h3u (2*n) x+p45 h3u (2*n) y):=by
  intro x y hxy
  have h0:(3:R)*(x+y-3*x*y)=0:=by linear_combination -hxy
  have hxy0:x+y-3*x*y=0:=htf 3 (by norm_num) _ (by simpa using h0)
  have hadd:=p48 h3u htf hn x y
  simpa [hxy0,p46] using hadd
 induction I using 𝓛                   with
 | empty=>exact ⟨0,by simp,by simp [p46]⟩
 | insert a I ha ih =>
  obtain ⟨qI,hqI,hdI⟩:=ih (fun i hi=>hinv i (𝓮                        hi))
  have hh2:=hinv a (𝓵                      a I)
  have hsingle:∃ qa:R,1-3*qa=(if 0 ≤ e a then (1-3*q a)^(e a).natAbs
     else (1-3*qinv a)^(e a).natAbs) ∧
    (3:R)^(n+1)∣((e a:R)*p45 h3u (2*n) (q a)-p45 h3u (2*n) qa):=by
   split_ifs with hge
   ·obtain ⟨qa,hqa,hda⟩:=hc5 (q a) (e a).natAbs
    have he:((e a).natAbs:R)=(e a:R):=by
     rw [← Ĥ               ,𝕡                    hge]
    exact ⟨qa,hqa,he▸hda⟩
   ·obtain ⟨qa,hqa,hda⟩:=hc5 (qinv a) (e a).natAbs
    have he:(e a:R) = -((e a).natAbs:R):=by
     have h1:e a = -((e a).natAbs:ℤ):=by omega
     conv_lhs=>rw [h1,ą           ,Ĥ               ]
    have hn1:=dvd_mul_of_dvd_right (heY hh2) ((e a).natAbs:R)
    refine ⟨qa,hqa,?_⟩
    have hcomb:=dvd_sub hda hn1
    convert hcomb using 1;rw [he];ring
  obtain ⟨qa,hqa,hda⟩:=hsingle
  refine ⟨qa+qI-3*qa*qI,?_,?_⟩
  ·rw [𝓉                  ha,← hqa,← hqI];ring
  ·rw [𝓡                 ha]
   have hadd:=p48 h3u htf hn qa qI
   have hcomb:=dvd_add (dvd_add hda hdI) hadd
   convert hcomb using 1;ring
private structure AO (R:Type*) where
 re:R
 im:R
namespace AO
private lemma ext {S:Type*}{a b:AO S} (h1:a.re=b.re) (h2:a.im=b.im):a=b:=by
 cases a;cases b;simp_all
variable {R:Type*} [CommRing R]
private instance:CommRing (AO R) where
 zero:=⟨0,0⟩
 one:=⟨1,0⟩
 add a b:=⟨a.re+b.re,a.im+b.im⟩
 neg a:=⟨-a.re,-a.im⟩
 sub a b:=⟨a.re-b.re,a.im-b.im⟩
 nsmul n a:=⟨n•a.re,n•a.im⟩
 zsmul n a:=⟨n•a.re,n•a.im⟩
 mul a b:=⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re-a.im*b.im⟩
 add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
 zero_add _ := ext (zero_add _) (zero_add _)
 add_zero _ := ext (add_zero _) (add_zero _)
 add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
 neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
 sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
 nsmul_zero _ := ext (zero_nsmul _) (zero_nsmul _)
 nsmul_succ n a:=ext (succ_nsmul a.re n) (succ_nsmul a.im n)
 zsmul_zero' _ := ext (zero_zsmul _) (zero_zsmul _)
 zsmul_succ' n a:=ext (SubNegMonoid.zsmul_succ' n a.re) (SubNegMonoid.zsmul_succ' n a.im)
 zsmul_neg' n a:=ext (SubNegMonoid.zsmul_neg' n a.re) (SubNegMonoid.zsmul_neg' n a.im)
 mul_assoc a b c:=ext
  (show (a.re*b.re-a.im*b.im)*c.re - (a.re*b.im+a.im*b.re-a.im*b.im)*c.im=a.re*(b.re*c.re-b.im*c.im)-a.im*(b.re*c.im+b.im*c.re-b.im*c.im) by ring)
  (show (a.re*b.re-a.im*b.im)*c.im+(a.re*b.im+a.im*b.re-a.im*b.im)*c.re - (a.re*b.im+a.im*b.re-a.im*b.im)*c.im=a.re*(b.re*c.im+b.im*c.re-b.im*c.im)+a.im*(b.re*c.re-b.im*c.im)-a.im*(b.re*c.im+b.im*c.re-b.im*c.im) by ring)
 one_mul a:=ext (show 1*a.re-0*a.im=a.re by ring)
  (show 1*a.im+0*a.re-0*a.im=a.im by ring)
 mul_one a:=ext (show a.re*1-a.im*0=a.re by ring)
  (show a.re*0+a.im*1-a.im*0=a.im by ring)
 mul_comm a b:=ext (show a.re*b.re-a.im*b.im=b.re*a.re-b.im*a.im by ring)
  (show a.re*b.im+a.im*b.re-a.im*b.im=b.re*a.im+b.im*a.re-b.im*a.im by ring)
 left_distrib a b c:=ext
  (show a.re*(b.re+c.re)-a.im*(b.im+c.im)=(a.re*b.re-a.im*b.im)+(a.re*c.re-a.im*c.im) by ring)
  (show a.re*(b.im+c.im)+a.im*(b.re+c.re)-a.im*(b.im+c.im)=(a.re*b.im+a.im*b.re-a.im*b.im)+(a.re*c.im+a.im*c.re-a.im*c.im) by ring)
 right_distrib a b c:=ext
  (show (a.re+b.re)*c.re - (a.im+b.im)*c.im=(a.re*c.re-a.im*c.im)+(b.re*c.re-b.im*c.im) by ring)
  (show (a.re+b.re)*c.im+(a.im+b.im)*c.re - (a.im+b.im)*c.im=(a.re*c.im+a.im*c.re-a.im*c.im)+(b.re*c.im+b.im*c.re-b.im*c.im) by ring)
 zero_mul a:=ext (show 0*a.re-0*a.im=0 by ring)
  (show 0*a.im+0*a.re-0*a.im=0 by ring)
 mul_zero a:=ext (show a.re*0-a.im*0=0 by ring)
  (show a.re*0+a.im*0-a.im*0=0 by ring)
private def inl:R →+* AO R where
 toFun r:=⟨r,0⟩
 map_one':=rfl
 map_mul' x y:=ext (show x*y=x*y-0*0 by ring)
  (show (0:R)=x*0+0*y-0*0 by ring)
 map_zero':=rfl
 map_add' x y:=ext rfl (show (0:R)=0+0 by ring)
private def om:AO R:=⟨0,1⟩
private lemma om_sq:(om:AO R)^2=⟨-1,-1⟩:=by
 rw [sq]
 exact ext (show (0:R)*0-1*1 = -1 by ring)
  (show (0:R)*1+1*0-1*1 = -1 by ring)
private lemma om_cube:(om:AO R)^3=1:=by
 rw [pow_succ,om_sq]
 exact ext (show (-1:R)*0 - (-1)*1=1 by ring)
  (show (-1:R)*1+(-1)*0 - (-1)*1=0 by ring)
private lemma p50:(1:AO R)+om+om^2=0:=by
 rw [om_sq]
 exact ext (show (1:R)+0+(-1)=0 by ring)
  (show (0:R)+1+(-1)=0 by ring)
private lemma two_sub_om_pow (d:ℕ):(2:AO R) - (om:AO R)^d - ((om:AO R)^2)^d=if 3∣d then 0 else 3:=by
 have hd:d=3*(d/3)+d % 3:=(Ĩ               d 3).symm
 have h1:(om:AO R)^d=om^(d % 3):=by
  conv_lhs=>rw [hd,pow_add,pow_mul,om_cube,one_pow,one_mul]
 have h2:((om:AO R)^2)^d=(om^2)^(d % 3):=by
  rw [← pow_mul,mul_comm 2 d,pow_mul,h1,← pow_mul,mul_comm _ 2,pow_mul]
 rw [h1,h2]
 have hrem:d % 3=0∨d % 3=1∨d % 3=2:=by omega
 rcases hrem with hr | hr | hr
 ·rw [if_pos (𝔍                      hr),hr,pow_zero,pow_zero]
  ring
 ·rw [if_neg (by omega),hr,pow_one,pow_one]
  have:=p50 (R:=R)
  calc (2:AO R)-om-om^2=3 - (1+om+om^2):=by ring
    _ = 3:=by rw [this,sub_zero]
 ·rw [if_neg (by omega),hr,show (om^2:AO R)^2=om by
   rw [← pow_mul,show 2*2=3+1 by norm_num,pow_add,om_cube,one_mul,pow_one]]
  have:=p50 (R:=R)
  calc (2:AO R)-om^2-om=3 - (1+om+om^2):=by ring
    _ = 3:=by rw [this,sub_zero]
private lemma norm_one_sub_om (x:R):(1-inl x)*(1-inl x*om)*(1-inl x*om^2)=inl (1-x^3):=by
 have hprod:(1-inl x)*(1-inl x*om)*(1-inl x*om^2)=1-inl x*(1+om+om^2)+(inl x)^2*(om+om^2+om^3) - (inl x)^3*om^3:=by ring
 rw [hprod,om_cube,show (om:AO R)+om^2+1=1+om+om^2 by ring,p50,mul_zero,mul_zero,mul_one,sub_zero,add_zero,← map_pow,← map_one (inl (R:=R)),← map_sub]
private lemma dvd_of_inl_dvd {c x:R} (h:inl c∣inl x):c∣x:=by
 obtain ⟨w,hw⟩:=h
 refine ⟨w.re,?_⟩
 have hre:x=c*w.re-0*w.im:=congrArg AO.re hw
 simpa using hre
private lemma isUnit_natCast (h3u:∀ k:ℕ,¬ (3∣k) → IsUnit (k:R)):∀ k:ℕ,¬ (3∣k) → IsUnit (k:AO R):=fun k hk=>by
 rw [← map_natCast (inl (R:=R))]
 exact (h3u k hk).map inl
private lemma torsionFree (htf:∀ m:ℕ,1 ≤ m → ∀ x:R,(m:R)*x=0 → x=0):∀ m:ℕ,1 ≤ m → ∀ z:AO R,(m:AO R)*z=0 → z=0:=by
 intro m hm z hz
 rw [← map_natCast (inl (R:=R))] at hz
 have hre:(m:R)*z.re-0*z.im=0:=congrArg AO.re hz
 have him:(m:R)*z.im+0*z.re-0*z.im=0:=congrArg AO.im hz
 simp only [zero_mul,sub_zero,add_zero] at hre him
 exact ext (htf m hm _ hre) (htf m hm _ him)
end AO
private lemma p51 {R:Type*} [CommRing R] (c:R):∀ (k:ℕ){f:PowerSeries R},PowerSeries.C c∣f → PowerSeries.C c∣dop^[k] f
 | 0,_,hf=>hf
 | k+1,_,hf=>by
  rw [𝓇                           ]
  exact p37 c (p51 c k hf)
private lemma p52 {R:Type*} [CommRing R] (m:ℕ) (P:Polynomial R):(3:AO R)^(m+1)∣(AO.inl (3*PowerSeries.constantCoeff (dop^[2*3^m] (p26 P))) - (2*AO.inl (P.eval 1) - (P.map AO.inl).eval AO.om - (P.map AO.inl).eval (AO.om^2))):=by
 set s:=2*3^m
 have he4:∀ d:ℕ,(3:AO R)^(m+1)∣(AO.inl (3*(d:R)^s) - (2 - (AO.om:AO R)^d - ((AO.om:AO R)^2)^d)):=by
  intro d
  rw [AO.two_sub_om_pow d]
  by_cases h3d:3∣d
  ·rw [if_pos h3d,sub_zero]
   obtain ⟨k,rfl⟩:=h3d
   have hms:m ≤ s:=by
    have h1:m < 3^m:=𝔎               (by norm_num)
    dsimp only [s];omega
   have hdvd:(3:R)^(m+1)∣3*((3*k:ℕ):R)^s:=by
    push_cast;rw [mul_pow,← mul_assoc,← pow_succ']
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
   obtain ⟨w,hw⟩:=hdvd
   exact ⟨AO.inl w,by rw [hw,map_mul,map_pow,map_ofNat]⟩
  ·rw [if_neg h3d]
   have h3dz:¬ ((3:ℤ)∣(d:ℤ)):=fun h=>h3d (by exact_mod_cast h)
   obtain ⟨q,hq⟩:=p5 (d:ℤ) h3dz m
   have hid:AO.inl (3*(d:R)^s)-3=(3:AO R)^(m+1)*(3*(q:AO R)):=by
    have hqz:(3:ℤ)*(d:ℤ)^s-3=(3:ℤ)^(m+1)*(3*q):=by
     change 3*(d:ℤ)^(2*3^m)-3=3^(m+1)*(3*q)
     linear_combination 3*hq
    have hcast:(((3:ℤ)*(d:ℤ)^s-3:ℤ):AO R)=(((3:ℤ)^(m+1)*(3*q):ℤ):AO R):=congrArg œ        hqz
    have hl:AO.inl (3*(d:R)^s)-3=(((3:ℤ)*(d:ℤ)^s-3:ℤ):AO R):=by
     push_cast;simp [map_mul,map_pow,map_ofNat,map_natCast]
    rw [hl,hcast];push_cast;rfl
   exact ⟨3*(q:AO R),hid⟩
 rw [p27,ņ                     ,𝓯                  ,𝓯                  ,Polynomial.eval₂_eq_sum,Polynomial.eval₂_eq_sum]
 simp only [ļ                 ,𝒪             ,map_sum,map_mul,one_pow,mul_one]
 have hcomb:(∑ d∈P.support,AO.inl (3:R)*(AO.inl (P.coeff d)*AO.inl ((d:R)^s))) - ((∑ d∈P.support,2*AO.inl (P.coeff d)) - (∑ d∈P.support,AO.inl (P.coeff d)*(AO.om:AO R)^d) - (∑ d∈P.support,AO.inl (P.coeff d)*((AO.om:AO R)^2)^d))=∑ d∈P.support,AO.inl (P.coeff d)*(AO.inl (3*(d:R)^s) - (2 - (AO.om:AO R)^d - ((AO.om:AO R)^2)^d)):=by
  simp only [← 𝓗                     ,map_mul,map_ofNat]
  refine 𝒥                rfl fun d _ => by ring
 rw [hcomb]
 exact 𝓥              fun d _ => dvd_mul_of_dvd_right (he4 d) _
private lemma p53 {R:Type*} [CommRing R]
  (h3u:∀ k:ℕ,¬ (3∣k) → IsUnit (k:R))
  (htf:∀ k:ℕ,1 ≤ k → ∀ x:R,(k:R)*x=0 → x=0)
  {D n:ℕ} (hn:2 ≤ n){ξ:R}
  (hξ1:IsUnit (1-ξ)) (hξ3:IsUnit (1-ξ^3)) (hξM:ξ^(D*3^n)=1) :
  let m:=2*n
  let s:=2*3^m
  let u3inv:R:=((hξ3.unit⁻¹ : Rˣ):R)
  let q1:R:=ξ*(1-ξ)*u3inv
  (3:R)^(m+2*n)∣(3*(∑ a∈(𝒜            (D*3^n)).filter (fun a=>¬ (3∣a)),ξ^a*(a:R)^s)-2*(3:R)^(m+n)*(D:R)*p45 h3u (2*n) q1):=by
 intro m s u3inv q1
 set M:=D*3^n
 set K:=2*n
 have hs1:1 ≤ s:=𝕄           (by norm_num) (by positivity)
 have hu3:(1-ξ^3)*u3inv=1:=by
  have:1-ξ^3=(hξ3.unit:R):=(IsUnit.unit_spec hξ3).symm
  rw [this];exact Units.mul_inv hξ3.unit
 let uPS1:PowerSeries R:=1-PowerSeries.C ξ*(1+PowerSeries.X)
 let uPS3:PowerSeries R:=1-PowerSeries.C (ξ^3)*(1+PowerSeries.X)
 have huPS1:IsUnit uPS1:=by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simpa [uPS1,map_sub,map_mul,map_add] using hξ1
 have huPS3:IsUnit uPS3:=by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simpa [uPS3,map_sub,map_mul,map_add] using hξ3
 let uInv1:PowerSeries R:=((huPS1.unit⁻¹ : (PowerSeries R)ˣ):PowerSeries R)
 let uInv3:PowerSeries R:=((huPS3.unit⁻¹ : (PowerSeries R)ˣ):PowerSeries R)
 have hmul1:uPS1*uInv1=1:=by
  have:uPS1=(huPS1.unit:PowerSeries R):=(IsUnit.unit_spec huPS1).symm
  rw [this];exact Units.mul_inv _
 have hmul3:uPS3*uInv3=1:=by
  have:uPS3=(huPS3.unit:PowerSeries R):=(IsUnit.unit_spec huPS3).symm
  rw [this];exact Units.mul_inv _
 have hdQ:PowerSeries.constantCoeff uInv3=u3inv:=by
  have h:=congrArg (PowerSeries.constantCoeff (R:=R)) hmul3
  have hc3:PowerSeries.constantCoeff uPS3=1-ξ^3:=by
   simp [uPS3,map_sub,map_mul,map_add]
  rw [map_mul,map_one,hc3] at h
  calc PowerSeries.constantCoeff uInv3
      = u3inv*((1-ξ^3)*PowerSeries.constantCoeff uInv3):=by
          rw [← mul_assoc,mul_comm u3inv,hu3,one_mul]
    _ = u3inv:=by rw [h,mul_one]
 have hstepA:(3:R)^(m+2*n)∣(3*(∑ a∈(𝒜            M).filter (fun a=>¬ (3∣a)),ξ^a*(a:R)^s)+3*(s:R)*(M:R)*PowerSeries.constantCoeff (dop^[s-1] uInv1)):=by
  have hgeom:(∑ a∈𝒜            M,PowerSeries.C (ξ^a)*(1+PowerSeries.X:PowerSeries R)^a)=(1 - (1+PowerSeries.X:PowerSeries R)^M)*uInv1:=by
   have h1:(∑ a∈𝒜            M,(PowerSeries.C ξ*(1+PowerSeries.X))^a)*uPS1=1 - (PowerSeries.C ξ*(1+PowerSeries.X))^M:=by
    simpa [uPS1] using geom_sum_mul_neg (PowerSeries.C ξ*(1+PowerSeries.X)) M
   have h2:(PowerSeries.C ξ*(1+PowerSeries.X:PowerSeries R))^M=(1+PowerSeries.X)^M:=by
    rw [mul_pow,← map_pow,hξM,map_one,one_mul]
   have h3:(∑ a∈𝒜            M,PowerSeries.C (ξ^a)*(1+PowerSeries.X:PowerSeries R)^a)=∑ a∈𝒜            M,(PowerSeries.C ξ*(1+PowerSeries.X))^a:=𝒥                rfl fun a _ => by rw [mul_pow,map_pow]
   rw [h2] at h1;rw [h3]
   calc (∑ a∈𝒜            M,(PowerSeries.C ξ*(1+PowerSeries.X))^a)
       = (∑ a∈𝒜            M,(PowerSeries.C ξ*(1+PowerSeries.X))^a) *
           (uPS1*uInv1):=by rw [hmul1,mul_one]
     _ = (1 - (1+PowerSeries.X)^M)*uInv1:=by rw [← mul_assoc,h1]
  have hlhs:PowerSeries.constantCoeff (dop^[s] (∑ a∈𝒜            M,PowerSeries.C (ξ^a)*(1+PowerSeries.X:PowerSeries R)^a))=∑ a∈𝒜            M,ξ^a*(a:R)^s:=by
   rw [p22,map_sum]
   refine 𝒥                rfl fun a _ => ?_
   rw [show PowerSeries.C (ξ^a)*(1+PowerSeries.X:PowerSeries R)^a=(ξ^a)•(1+PowerSeries.X:PowerSeries R)^a from (𝒸                _ _).symm,p21,p24,smul_smul,𝒸               ,map_mul]
   simp
  have hrhs:PowerSeries.constantCoeff
    (dop^[s] ((1 - (1+PowerSeries.X:PowerSeries R)^M)*uInv1)) =
    -∑ t∈𝒳          1 s,(s.choose t:R)*(M:R)^t*PowerSeries.constantCoeff (dop^[s-t] uInv1):=by
   rw [p25,map_sum]
   have hbij:(∑ k∈𝒜            (s+1),PowerSeries.constantCoeff
     ((s.choose k:R)•(dop^[s-k] (1 - (1+PowerSeries.X:PowerSeries R)^M)*dop^[k] uInv1))) =
     ∑ t∈𝒜            (s+1),PowerSeries.constantCoeff
      ((s.choose t:R)•(dop^[t] (1 - (1+PowerSeries.X:PowerSeries R)^M)*dop^[s-t] uInv1)):=by
    refine 𝔒              (fun k _ => s-k)
     (fun k hk=>𝒱.mpr                (by have:=𝒱.mp                hk;omega))
     (fun k₁ hk₁ k₂ hk₂ h=>by
      have:=𝒱.mp                hk₁;have:=𝒱.mp                hk₂;omega)
     (fun t ht=>⟨s-t,𝒱.mpr                (by have:=𝒱.mp                ht;omega),by have:=𝒱.mp                ht;omega⟩)
     (fun k hk => ?_)
    have hkle:k ≤ s:=Ħ.mp               (𝒱.mp                hk)
    rw [Nat.choose_symm hkle,show s - (s-k)=k by omega]
   rw [hbij]
   have hsp:𝒜            (s+1)=insert 0 (𝒳          1 s):=by
    ext t;simp only [𝒱               ,𝓧                ,𝒽             ];omega
   rw [hsp,𝓡                 (by simp)]
   have ht0:PowerSeries.constantCoeff ((s.choose 0:R)•(dop^[0] (1 - (1+PowerSeries.X:PowerSeries R)^M)*dop^[s-0] uInv1))=0:=by
    simp [map_sub]
   rw [ht0,zero_add,← 𝓴                     ]
   refine 𝒥                rfl fun t ht => ?_
   have ht1:1 ≤ t:=(𝒽.mp              ht).1
   have hd1:dop^[t] (1 - (1+PowerSeries.X:PowerSeries R)^M) = -((M:R)^t)•(1+PowerSeries.X:PowerSeries R)^M:=by
    have hc0:dop^[t] (1:PowerSeries R)=0:=by
     rw [show (1:PowerSeries R)=PowerSeries.C 1 from rfl,show t=(t-1)+1 by omega,p23]
    rw [p20,hc0,p24,zero_sub,neg_smul]
   rw [hd1,𝒸               ,map_mul,map_mul,𝒸               ,map_mul]
   simp;ring
  have hfull:∑ a∈𝒜            M,ξ^a*(a:R)^s = -∑ t∈𝒳          1 s,(s.choose t:R)*(M:R)^t*PowerSeries.constantCoeff (dop^[s-t] uInv1):=by
   rw [← hlhs,hgeom,hrhs]
  have hs2:2 ≤ s:=by
   have:1 ≤ 3^m:=𝓐              m 3 (by norm_num)
   dsimp only [s];omega
  have hIcc:𝒳          1 s=insert 1 (𝒳          2 s):=by
   ext t;simp only [𝒽             ,𝓧                ];omega
  have hbY:(3:R)^(m+2*n)∣(3*(∑ a∈𝒜            M,ξ^a*(a:R)^s)+3*(s:R)*(M:R)*PowerSeries.constantCoeff (dop^[s-1] uInv1)):=by
   rw [hfull,hIcc,𝓡                 (by simp)]
   simp only [𝔲                   ,pow_one]
   have hsimp:3 * -((s:R)*(M:R)*PowerSeries.constantCoeff (dop^[s-1] uInv1)+∑ t∈𝒳          2 s,(s.choose t:R)*(M:R)^t*PowerSeries.constantCoeff (dop^[s-t] uInv1))+3*(s:R)*(M:R)*PowerSeries.constantCoeff (dop^[s-1] uInv1) = -∑ t∈𝒳          2 s,(3*(s.choose t:R)*((3:R)^n)^t)*((D:R)^t*PowerSeries.constantCoeff (dop^[s-t] uInv1)):=by
    have:3 * -((s:R)*(M:R)*PowerSeries.constantCoeff (dop^[s-1] uInv1)+∑ t∈𝒳          2 s,(s.choose t:R)*(M:R)^t*PowerSeries.constantCoeff (dop^[s-t] uInv1))+3*(s:R)*(M:R)*PowerSeries.constantCoeff (dop^[s-1] uInv1) = -(3*∑ t∈𝒳          2 s,(s.choose t:R)*(M:R)^t*PowerSeries.constantCoeff (dop^[s-t] uInv1)):=by ring
    rw [this,𝒪             ];congr 1
    refine 𝒥                rfl fun t _ => ?_
    have hMc:(M:R)^t=(D:R)^t*((3:R)^n)^t:=by
     simp [M,mul_pow]
    rw [hMc];ring
   rw [hsimp]
   refine dvd_neg.mpr (𝓥              fun t ht=>dvd_mul_of_dvd_left ?_ _)
   obtain ⟨w,hw⟩:=p4 m n t hn (𝒽.mp              ht).1
   refine ⟨(w:R),?_⟩
   have hwR:(3:R)*((s.choose t:R)*((3:R)^n)^t)=(3:R)^(m+2*n)*(w:R):=by
    have hwN:=congrArg (𝕰        (R:=R)) hw
    simp only [𝓓           ,𝔨           ,𝓻             ] at hwN
    dsimp only [s];linear_combination hwN
   linear_combination hwR
  have hez:(∑ a∈𝒜            M,ξ^a*(a:R)^s)=(∑ a∈(𝒜            M).filter (fun a=>¬ (3∣a)),ξ^a*(a:R)^s)+(∑ a∈(𝒜            M).filter (fun a=>3∣a),ξ^a*(a:R)^s):=by
   rw [add_comm,Finset.sum_filter_add_sum_filter_not]
  have hmult3:(3:R)^(m+2*n)∣3*∑ a∈(𝒜            M).filter (fun a=>3∣a),ξ^a*(a:R)^s:=by
   rw [𝒪             ]
   refine 𝓥              fun a ha => ?_
   obtain ⟨k,rfl⟩:=(𝒰.mp                 ha).2
   have hle:m+2*n ≤ s+1:=by
    have h1:m < 3^m:=𝔎               (by norm_num)
    dsimp only [s,m] at h1 ⊢;omega
   push_cast;rw [mul_pow]
   have:3*(ξ^(3*k)*(3^s*(k:R)^s))=(3:R)^(s+1)*(ξ^(3*k)*(k:R)^s):=by rw [pow_succ];ring
   rw [this]
   exact dvd_mul_of_dvd_left (pow_dvd_pow 3 hle) _
  rw [hez,mul_add] at hbY
  have:=dvd_sub hbY hmult3
  convert this using 1;ring
 let Pξ:Polynomial R:=𝒞            ξ*𝒬           *(1-𝒞            ξ*𝒬           )
 let qPS:PowerSeries R:=p26 Pξ*p28 uInv3
 let HPS:PowerSeries R:=1-PowerSeries.C (3:R)*qPS
 let Hinv:PowerSeries R:=uInv1^3*p28 uPS3
 have hfN:HPS=uPS1^3*p28 uInv3:=by
  have hcu3:p28 uPS3=1-PowerSeries.C (ξ^3)*(1+PowerSeries.X)^3:=by
   simp only [uPS3,p30,map_sub,map_one,map_mul,PowerSeries.substAlgHom_X,map_add,add_sub_cancel]
   congr 2
   change (PowerSeries.substAlgHom p29) (algebraMap R (PowerSeries R) (ξ^3)) = _
   rw [AlgHom.commutes];rfl
  have hpP:p26 Pξ=PowerSeries.C ξ*(1+PowerSeries.X)*(1-PowerSeries.C ξ*(1+PowerSeries.X)):=by
   simp [Pξ,p26]
  have hfl:p28 uPS3-PowerSeries.C (3:R)*p26 Pξ=uPS1^3:=by
   rw [hcu3,hpP];dsimp only [uPS1]
   rw [map_pow,show PowerSeries.C (3:R)=3 from map_ofNat _ 3];ring
  have hiA:p28 uInv3*p28 uPS3=1:=by
   rw [← p31,mul_comm,hmul3,p32]
  calc HPS=1*(p28 uPS3*p28 uInv3)-PowerSeries.C (3:R)*qPS:=by
          rw [mul_comm (p28 uPS3),hiA,mul_one]
    _ = (p28 uPS3-PowerSeries.C (3:R)*p26 Pξ)*p28 uInv3:=by
          dsimp only [qPS];ring
    _ = uPS1^3*p28 uInv3:=by rw [hfl]
 have hhm:HPS*Hinv=1:=by
  rw [hfN];dsimp only [Hinv]
  calc uPS1^3*p28 uInv3*(uInv1^3*p28 uPS3)
      = (uPS1*uInv1)^3*(p28 uInv3*p28 uPS3):=by ring
    _ = 1:=by rw [hmul1,one_pow,← p31,mul_comm uInv3,hmul3,p32,mul_one]
 have hlogder:dop HPS*Hinv=PowerSeries.C (-(3:R))*uInv1+PowerSeries.C (3:R)*p28 uInv3:=by
  have hdu1:dop uPS1=uPS1-1:=by
   have:dop (PowerSeries.C ξ*(1+PowerSeries.X))=PowerSeries.C ξ*(1+PowerSeries.X):=by
    rw [p15,dop_C,zero_mul,zero_add,p17]
   change dop (PowerSeries.C 1-PowerSeries.C ξ*(1+PowerSeries.X))=uPS1-1
   rw [p13,dop_C,this];dsimp only [uPS1];ring
  have hdu3:dop uPS3=uPS3-1:=by
   have:dop (PowerSeries.C (ξ^3)*(1+PowerSeries.X))=PowerSeries.C (ξ^3)*(1+PowerSeries.X):=by
    rw [p15,dop_C,zero_mul,zero_add,p17]
   change dop (PowerSeries.C 1-PowerSeries.C (ξ^3)*(1+PowerSeries.X))=uPS3-1
   rw [p13,dop_C,this];dsimp only [uPS3];ring
  have hel:dop (p28 uInv3)*p28 uPS3 = -PowerSeries.C (3:R)*p28 (1-uInv3):=by
   have h0:dop (p28 uInv3*p28 uPS3)=0:=by
    rw [← p31,mul_comm,hmul3,p32]
    exact dop_C 1
   rw [p15] at h0
   have h1:dop (p28 uInv3)*p28 uPS3 = -(p28 uInv3*dop (p28 uPS3)):=by
    linear_combination h0
   have h1':dop (p28 uInv3)*p28 uPS3 = -PowerSeries.C (3:R)*(p28 uInv3*p28 (dop uPS3)):=by
    rw [h1,p35,𝒸               ];simp only [map_ofNat];ring
   rw [h1',← p31,hdu3,mul_sub,mul_comm uInv3,hmul3,mul_one]
  have hdH0:dop HPS*Hinv=PowerSeries.C (3:R)*((uPS1*uInv1)^2*(dop uPS1*uInv1)*(p28 uInv3*p28 uPS3))+(uPS1*uInv1)^3*(dop (p28 uInv3)*p28 uPS3):=by
   rw [hfN,p15,p16 uPS1 3,show 3-1=2 by rfl,𝒸               ]
   simp only [Hinv,map_ofNat,𝓻             ];ring
  rw [hdH0]
  rw [ hmul1,one_pow,one_pow,one_mul,one_mul,show p28 uInv3*p28 uPS3=1 by rw [← p31,mul_comm,hmul3,p32],mul_one,hel,hdu1,sub_mul,hmul1,one_mul]
  have hhG:p28 (1-uInv3)=1-p28 uInv3:=by
   simp [p30,map_sub]
  rw [hhG,map_neg];ring
 let LK:PowerSeries R:=∑ r∈𝒳          1 K,PowerSeries.C (p40 h3u r)*qPS^r
 have hstepB:(3:R)^n∣(PowerSeries.constantCoeff (dop^[s] LK)+3*PowerSeries.constantCoeff (dop^[s-1] uInv1)):=by
  have hdLK:dop LK=dop HPS*Hinv-PowerSeries.C ((3:R)^K)*(dop HPS*Hinv*qPS^K):=by
   have hd1:dop LK=dop qPS*∑ r∈𝒳          1 K,PowerSeries.C (-(3:R)^r)*qPS^(r-1):=by
    dsimp only [LK]
    have hs':=p22 1 (𝒳          1 K)
     (fun r=>PowerSeries.C (p40 h3u r)*qPS^r)
    simp only [𝖓                   ] at hs'
    rw [hs',𝒪             ]
    refine 𝒥                rfl fun r hr => ?_
    have hr1:1 ≤ r:=(𝒽.mp              hr).1
    rw [show PowerSeries.C (p40 h3u r)*qPS^r=(p40 h3u r)•qPS^r from (𝒸                _ _).symm,p14,p16,smul_smul,mul_comm (p40 h3u r),p42 h3u hr1,𝒸               ]
    change PowerSeries.C (-(3:R)^r)*(qPS^(r-1)*dop qPS) = _
    ring
   have hgeomK:(∑ r∈𝒳          1 K,PowerSeries.C (-(3:R)^r)*qPS^(r-1))*HPS=PowerSeries.C (-(3:R))*(1-PowerSeries.C ((3:R)^K)*qPS^K):=by
    have hreind:(∑ r∈𝒳          1 K,PowerSeries.C (-(3:R)^r)*qPS^(r-1))=PowerSeries.C (-(3:R))*∑ j∈𝒜            K,(PowerSeries.C (3:R)*qPS)^j:=by
     rw [𝒪             ]
     refine 𝔒              (fun r _ => r-1)
      (fun r hr=>𝒱.mpr                (by have:=𝒽.mp              hr;omega))
      (fun r₁ hr₁ r₂ hr₂ h=>by
       have:=𝒽.mp              hr₁;have:=𝒽.mp              hr₂;omega)
      (fun j hj=>⟨j+1,𝒽.mpr             
       ⟨by omega,by have:=𝒱.mp                hj;omega⟩,by omega⟩)
      (fun r hr => ?_)
     have hr1:1 ≤ r:=(𝒽.mp              hr).1
     have hcr:PowerSeries.C (-(3:R))*(PowerSeries.C (3:R)*qPS)^(r-1)=PowerSeries.C (-(3:R)*(3:R)^(r-1))*qPS^(r-1):=by
      rw [mul_pow,← mul_assoc,map_mul,map_pow]
     rw [hcr];congr 2
     conv_lhs=>rw [show r=1+(r-1) by omega,pow_add,pow_one]
     ring
    rw [hreind,mul_assoc];congr 1
    have hg:=geom_sum_mul_neg (PowerSeries.C (3:R)*qPS) K
    simpa [HPS,mul_pow,map_pow] using hg
   have hdH:dop HPS=PowerSeries.C (-(3:R))*dop qPS:=by
    dsimp only [HPS]
    rw [p13,show (1:PowerSeries R)=PowerSeries.C 1 from rfl,dop_C,zero_sub,p15,dop_C,zero_mul,zero_add,map_neg,neg_mul]
   calc dop LK
       = dop qPS*((∑ r∈𝒳          1 K,PowerSeries.C (-(3:R)^r)*qPS^(r-1)) *
           HPS)*Hinv:=by rw [hd1,mul_assoc,mul_assoc,hhm,mul_one]
     _ = (PowerSeries.C (-(3:R))*dop qPS) *
           (1-PowerSeries.C ((3:R)^K)*qPS^K)*Hinv:=by rw [hgeomK];ring
     _ = dop HPS*Hinv-PowerSeries.C ((3:R)^K)*(dop HPS*Hinv*qPS^K):=by
           rw [hdH];ring
  have hdvd0:PowerSeries.C ((3:R)^n)∣(dop LK-dop HPS*Hinv):=by
   refine dvd_trans (show PowerSeries.C ((3:R)^n)∣PowerSeries.C ((3:R)^K) from map_dvd PowerSeries.C (pow_dvd_pow 3 (by omega:n ≤ K))) ?_
   exact ⟨-(dop HPS*Hinv*qPS^K),by rw [hdLK];ring⟩
  have hdvd1:=p51 ((3:R)^n) (s-1) hdvd0
  have hitLK:dop^[s-1] (dop LK)=dop^[s] LK:=by
   rw [← 𝓱                           dop (s-1) LK,show (s-1).succ=s by omega]
  rw [p20,hitLK,hlogder,p19,show PowerSeries.C (-(3:R))*uInv1=(-(3:R))•uInv1 from (𝒸                _ _).symm,show PowerSeries.C (3:R)*p28 uInv3=(3:R)•p28 uInv3 from (𝒸                _ _).symm,p21,p21,p36,smul_smul,← pow_succ',𝔣                  hs1] at hdvd1
  obtain ⟨W,hW⟩:=hdvd1
  have hcc:=congrArg (PowerSeries.constantCoeff (R:=R)) hW
  simp only [map_sub,map_add,𝒸               ,map_mul,map_neg,map_pow,map_ofNat] at hcc
  have h1:(3:R)^n∣(PowerSeries.constantCoeff (dop^[s] LK)+3*PowerSeries.constantCoeff (dop^[s-1] uInv1) - (3:R)^s*PowerSeries.constantCoeff (p28 (dop^[s-1] uInv3))):=⟨PowerSeries.constantCoeff W,by linear_combination hcc⟩
  have h2:(3:R)^n∣(3:R)^s*PowerSeries.constantCoeff (p28 (dop^[s-1] uInv3)):=by
   refine dvd_mul_of_dvd_left (pow_dvd_pow 3 ?_) _
   have:m < 3^m:=𝔎               (by norm_num)
   dsimp only [s,m] at this ⊢;omega
  simpa using dvd_add h1 h2
 have hstepC:(3:R)^n∣(PowerSeries.constantCoeff (dop^[s] LK)-p45 h3u K q1):=by
  let qom:AO R:=AO.inl ξ*AO.om*(1-AO.inl ξ*AO.om)*AO.inl u3inv
  let qom2:AO R:=AO.inl ξ*AO.om^2*(1-AO.inl ξ*AO.om^2)*AO.inl u3inv
  have hfk:∀ r:ℕ,(3:AO R)^(m+1)∣(AO.inl (3*PowerSeries.constantCoeff (dop^[s] (qPS^r))) - (2*AO.inl (q1^r)-qom^r-qom2^r)):=by
   intro r
   have hqr:qPS^r=p26 (Pξ^r)*p28 (uInv3^r):=by
    dsimp only [qPS];rw [mul_pow,map_pow,p33]
   have hleib:(3:R)^(m+1)∣(PowerSeries.constantCoeff (dop^[s] (qPS^r))-PowerSeries.constantCoeff (dop^[s] (p26 (Pξ^r)))*u3inv^r):=by
    rw [hqr,p25,map_sum,𝓘                     ]
    have hk0:PowerSeries.constantCoeff ((s.choose 0:R)•(dop^[s-0] (p26 (Pξ^r))*dop^[0] (p28 (uInv3^r))))=PowerSeries.constantCoeff (dop^[s] (p26 (Pξ^r)))*u3inv^r:=by
     simp [p34,map_pow,hdQ]
    rw [hk0,add_sub_cancel_right]
    refine 𝓥              fun j _ => ?_
    obtain ⟨wch,hwch⟩:=p3 m (j+1) (𝕱            j)
    have hch:(s.choose (j+1):R)*(3:R)^(j+1)=(3:R)^(m+1)*(wch:R):=by
     have h:=congrArg (𝕰        (R:=R)) hwch
     simp only [𝓓           ,𝔨           ,𝓻             ] at h
     dsimp only [s];exact h
    rw [p36,𝒸               ,𝒸               ]
    simp only [map_mul,map_pow,map_natCast,map_ofNat]
    refine ⟨(wch:R)*(PowerSeries.constantCoeff (dop^[s - (j+1)] (p26 Pξ^r))*PowerSeries.constantCoeff (p28 (dop^[j+1] (uInv3^r)))),?_⟩
    linear_combination (PowerSeries.constantCoeff (dop^[s - (j+1)] (p26 Pξ^r))*PowerSeries.constantCoeff (p28 (dop^[j+1] (uInv3^r))))*hch
   have hfu:(3:AO R)^(m+1)∣(AO.inl (3*PowerSeries.constantCoeff (dop^[s] (qPS^r)))-AO.inl (3*PowerSeries.constantCoeff (dop^[s] (p26 (Pξ^r))))*AO.inl (u3inv^r)):=by
    obtain ⟨w,hw⟩:=hleib
    refine ⟨3*AO.inl w,?_⟩
    have h1:3*PowerSeries.constantCoeff (dop^[s] (qPS^r))-3*PowerSeries.constantCoeff (dop^[s] (p26 (Pξ^r)))*u3inv^r=(3:R)^(m+1)*(3*w):=by linear_combination 3*hw
    rw [← map_mul,← map_sub,h1,map_mul,map_pow,map_ofNat,map_mul,map_ofNat]
   have hpoly:=dvd_mul_of_dvd_left (p52 m (Pξ^r)) (AO.inl (u3inv^r))
   have hev1:AO.inl ((Pξ^r).eval 1)*AO.inl (u3inv^r)=AO.inl (q1^r):=by
    rw [← map_mul,𝓖                  ,← mul_pow];congr 2
    simp [Pξ,q1]
   have hevom:((Pξ^r).map AO.inl).eval AO.om*AO.inl (u3inv^r)=qom^r:=by
    rw [𝖑                 ,𝓖                  ,map_pow,← mul_pow];congr 1
    simp [Pξ,qom]
   have hevom2:((Pξ^r).map AO.inl).eval (AO.om^2)*AO.inl (u3inv^r)=qom2^r:=by
    rw [𝖑                 ,𝓖                  ,map_pow,← mul_pow];congr 1
    simp [Pξ,qom2]
   have hcomb:=dvd_add hfu hpoly
   convert hcomb using 1
   rw [← hev1,← hevom,← hevom2];ring
  have hgI:(3:AO R)^(m+1)∣(AO.inl (3*PowerSeries.constantCoeff (dop^[s] LK)) - (3*AO.inl (p45 h3u K q1) - (AO.inl (p45 h3u K q1)+p45 (AO.isUnit_natCast h3u) K qom+p45 (AO.isUnit_natCast h3u) K qom2))):=by
   have hir:PowerSeries.constantCoeff (dop^[s] LK)=∑ r∈𝒳          1 K,p40 h3u r*PowerSeries.constantCoeff (dop^[s] (qPS^r)):=by
    dsimp only [LK];rw [p22,map_sum]
    refine 𝒥                rfl fun r _ => ?_
    rw [show PowerSeries.C (p40 h3u r)*qPS^r=(p40 h3u r)•qPS^r from (𝒸                _ _).symm,p21,𝒸               ,map_mul];simp
   have hd:=𝓥              (s:=𝒳          1 K) fun r _ => dvd_mul_of_dvd_right (hfk r) (AO.inl (p40 h3u r))
   convert hd using 1
   rw [hir,𝒪             ,map_sum]
   simp only [p45,map_sum,𝒪             ,← p44 AO.inl h3u (AO.isUnit_natCast h3u)]
   simp only [← 𝓁                     ,← 𝓗                     ,map_mul,map_ofNat]
   refine 𝒥                rfl fun r _ => by ring
  have h3uB:=AO.isUnit_natCast h3u
  have htfB:=AO.torsionFree htf
  have hnorm3:(1-3*AO.inl q1)*(1-3*qom)*(1-3*qom2)=1:=by
   have f1:1-3*AO.inl q1=(1-AO.inl ξ)^3*AO.inl u3inv:=by
    have h1:1-3*q1=(1-ξ)^3*u3inv:=by
     calc 1-3*q1=(1-ξ^3)*u3inv-3*(ξ*(1-ξ)*u3inv):=by rw [hu3]
       _ = (1-ξ)^3*u3inv:=by ring
    simpa [map_sub,map_mul,map_pow,map_ofNat] using congrArg (AO.inl (R:=R)) h1
   have hu3B:(1-AO.inl (ξ^3))*AO.inl u3inv=1:=by
    simpa [map_sub,map_mul] using congrArg (AO.inl (R:=R)) hu3
   have f2:1-3*qom=(1-AO.inl ξ*AO.om)^3*AO.inl u3inv:=by
    calc 1-3*qom
        = (1-AO.inl (ξ^3))*AO.inl u3inv -
            3*(AO.inl ξ*AO.om *
              (1-AO.inl ξ*AO.om)*AO.inl u3inv):=by rw [hu3B]
      _ = (1 - (AO.inl ξ)^3*AO.om^3 -
            3*AO.inl ξ*AO.om*(1-AO.inl ξ*AO.om)) *
            AO.inl u3inv:=by rw [AO.om_cube,mul_one,map_pow];ring
      _ = (1-AO.inl ξ*AO.om)^3*AO.inl u3inv:=by ring
   have f3:1-3*qom2=(1-AO.inl ξ*AO.om^2)^3*AO.inl u3inv:=by
    have hom6:(AO.om:AO R)^6=1:=by
     rw [show 6=3*2 by norm_num,pow_mul,AO.om_cube,one_pow]
    calc 1-3*qom2
        = (1-AO.inl (ξ^3))*AO.inl u3inv -
            3*(AO.inl ξ*AO.om^2 *
              (1-AO.inl ξ*AO.om^2)*AO.inl u3inv):=by rw [hu3B]
      _ = (1 - (AO.inl ξ)^3*AO.om^6 -
            3*AO.inl ξ*AO.om^2*(1-AO.inl ξ*AO.om^2)) *
            AO.inl u3inv:=by rw [hom6,mul_one,map_pow];ring
      _ = (1-AO.inl ξ*AO.om^2)^3*AO.inl u3inv:=by ring
   rw [f1,f2,f3]
   calc (1-AO.inl ξ)^3*AO.inl u3inv *
           ((1-AO.inl ξ*AO.om)^3*AO.inl u3inv) *
           ((1-AO.inl ξ*AO.om^2)^3*AO.inl u3inv)
       = ((1-AO.inl ξ)*(1-AO.inl ξ*AO.om) *
           (1-AO.inl ξ*AO.om^2))^3*(AO.inl u3inv)^3:=by ring
     _ = ((1-AO.inl (ξ^3))*AO.inl u3inv)^3:=by
           rw [AO.norm_one_sub_om,map_sub,map_one,← mul_pow]
     _ = 1:=by rw [hu3B,one_pow]
  have hcx:(3:AO R)^(n+1)∣(AO.inl (p45 h3u K q1)+p45 h3uB K qom+p45 h3uB K qom2):=by
   rw [p47 AO.inl h3u h3uB]
   set q12:=AO.inl q1+qom-3*AO.inl q1*qom
   have ha1:=p48 h3uB htfB hn (AO.inl q1) qom
   have ha2:=p48 h3uB htfB hn q12 qom2
   have hq123:q12+qom2-3*q12*qom2=0:=by
    have h3z:(3:AO R)*(q12+qom2-3*q12*qom2)=0:=by
     have:1-3*(q12+qom2-3*q12*qom2)=(1-3*AO.inl q1)*(1-3*qom)*(1-3*qom2):=by
      dsimp only [q12];ring
     linear_combination this-hnorm3
    exact htfB 3 (by norm_num) _ (by simpa using h3z)
   rw [hq123,p46,sub_zero] at ha2
   have hcomb:=dvd_add ha1 ha2
   convert hcomb using 1;ring
  have hsum1:(3:AO R)^(n+1)∣AO.inl (3*(PowerSeries.constantCoeff (dop^[s] LK)-p45 h3u K q1)):=by
   have hle:n+1 ≤ m+1:=by dsimp [m];omega
   have hsub:=dvd_sub (dvd_trans (pow_dvd_pow 3 hle) hgI) hcx
   convert hsub using 1
   simp only [map_mul,map_sub,map_ofNat];ring
  have hR:(3:R)^(n+1)∣3*(PowerSeries.constantCoeff (dop^[s] LK)-p45 h3u K q1):=by
   refine AO.dvd_of_inl_dvd ?_
   simpa [map_pow,map_ofNat] using hsum1
  obtain ⟨w,hw⟩:=hR
  refine ⟨w,?_⟩
  have h0:((3:ℕ):R)*(PowerSeries.constantCoeff (dop^[s] LK)-p45 h3u K q1 - (3:R)^n*w)=0:=by
   rw [pow_succ'] at hw;rw [𝓻             ];linear_combination hw
  exact sub_eq_zero.mp (htf 3 (by norm_num) _ h0)
 have hBC:(3:R)^n∣(3*PowerSeries.constantCoeff (dop^[s-1] uInv1)+p45 h3u K q1):=by
  have:=dvd_sub hstepB hstepC
  convert this using 1;ring
 have hf9:(3:R)^(m+2*n)∣(3*(s:R)*(M:R)*PowerSeries.constantCoeff (dop^[s-1] uInv1)+2*(3:R)^(m+n)*(D:R)*p45 h3u K q1):=by
  obtain ⟨w,hw⟩:=hBC
  refine ⟨2*(D:R)*w,?_⟩
  have hsM:(s:R)*(M:R)=2*(3:R)^(m+n)*(D:R):=by
   simp only [s,M,𝓓           ,𝔨           ,𝓻             ,pow_add];ring
  calc 3*(s:R)*(M:R)*PowerSeries.constantCoeff (dop^[s-1] uInv1) +
          2*(3:R)^(m+n)*(D:R)*p45 h3u K q1
      = 2*(3:R)^(m+n)*(D:R) *
          (3*PowerSeries.constantCoeff (dop^[s-1] uInv1)+p45 h3u K q1):=by
          rw [mul_assoc 3 (s:R) (M:R),hsM];ring
    _ = (3:R)^(m+2*n)*(2*(D:R)*w):=by
          rw [hw,show m+2*n=(m+n)+n by omega,pow_add];ring
 have hfin:=dvd_sub hstepA hf9
 convert hfin using 1;ring
private lemma p54 {R:Type*} [CommRing R]
  (h3u:∀ k:ℕ,¬ (3∣k) → IsUnit (k:R))
  (htf:∀ k:ℕ,1 ≤ k → ∀ x:R,(k:R)*x=0 → x=0)
  {k₀ K:ℕ} (hk₀:1 ≤ k₀) (hK:1 ≤ K){q:R}
  (hdvd:(3:R)^k₀ ∣ -(3*q)) (hndvd:¬ ((3:R)^(k₀+1) ∣ -(3*q))) :
  ¬ ((3:R)^(k₀+1)∣p45 h3u K q):=by
 have:Fact (𝓩         3):=⟨𝒵              ⟩
 obtain ⟨w,hw⟩:=hdvd
 have hq:q = -(3:R)^(k₀-1)*w:=by
  have h0:((3:ℕ):R)*(q+(3:R)^(k₀-1)*w)=0:=by
   rw [𝓻             ]
   have hk:(3:R)^k₀=3*(3:R)^(k₀-1):=by
    conv_lhs=>rw [show k₀=(k₀-1)+1 by omega,pow_succ']
   rw [hk] at hw;linear_combination -hw
  linear_combination htf 3 (by norm_num) _ h0
 have hIcc:𝒳          1 K=insert 1 (𝒳          2 K):=by
  ext r;simp only [𝒽             ,𝓧                ];omega
 have hsplit:p45 h3u K q = -(3*q)+∑ r∈𝒳          2 K,p40 h3u r*q^r:=by
  unfold p45
  rw [hIcc,𝓡                 (by simp),p41,pow_one,neg_mul]
 have htail:(3:R)^(k₀+1)∣∑ r∈𝒳          2 K,p40 h3u r*q^r:=by
  refine 𝓥              fun r hr => ?_
  have hr2:2 ≤ r:=(𝒽.mp              hr).1
  have hlc:=p43 h3u (by omega:1 ≤ r)
  have hqr:(3:R)^(r*(k₀-1))∣q^r:=by
   rw [hq,show -(3:R)^(k₀-1)*w=(3:R)^(k₀-1)*(-w) by ring,mul_pow,← pow_mul,mul_comm (k₀-1) r]
   exact dvd_mul_of_dvd_left (dvd_refl _) _
  have hmul:=mul_dvd_mul hlc hqr
  rw [← pow_add] at hmul
  have hrk:=p2 hr2 hk₀
  have hv_le:padicValNat 3 r ≤ r:=le_trans (𝔎               (by norm_num)).le (𝓌             (by omega) pow_padicValNat_dvd)
  have hexp:k₀+1 ≤ r-padicValNat 3 r+r*(k₀-1):=by
   have:r+r*(k₀-1)=r*k₀:=by
    conv_rhs=>rw [show k₀=1+(k₀-1) by omega,mul_add,mul_one]
   omega
  exact dvd_trans (pow_dvd_pow 3 hexp) hmul
 intro hlog
 apply hndvd
 have:=dvd_sub hlog htail
 rwa [hsplit,add_sub_cancel_right] at this
theorem exists_not_dvd_stickSum (D:ℕ) (hD:5 ≤ D) (hD3:¬ (3∣D))
  (cz:ZMod D → ℤ)
  (hbL:∃ χ:DirichletCharacter ℂ D,χ.IsPrimitive∧χ≠1∧χ (-1)=1∧∀ x:ZMod D,χ x=(cz x:ℂ))
  (c:ℕ) (hc:c.Coprime (3*D)) (hχc:cz c = -1) :
  ∃ n:ℕ,2 ≤ n∧¬ ((3:ℤ)^(n-1)∣stickSum D cz c n):=by
 classical
 have:NeZero D:=⟨by omega⟩
 obtain ⟨χ,hprim,hne,heven,hcz⟩:=hbL
 have hχmul:∀ x y:ZMod D,cz (x*y)=cz x*cz y:=by
  intro x y
  have h:((cz (x*y):ℤ):ℂ)=((cz x*cz y:ℤ):ℂ):=by
   push_cast;rw [← hcz,← hcz,← hcz,map_mul]
  exact_mod_cast h
 have hχ_nonunit:∀ x:ZMod D,¬ IsUnit x → cz x=0:=by
  intro x hnu
  have h:((cz x:ℤ):ℂ)=0:=by rw [← hcz,MulChar.map_nonunit χ hnu]
  exact_mod_cast h
 have _ : NeZero D:=⟨by omega⟩
 have _ : NeZero (D:ℚ):=⟨𝓑.mpr                (by omega)⟩
 have _ : Fact (1 < D):=⟨by omega⟩
 let K:=CyclotomicField D ℚ
 have _ : IsCyclotomicExtension {D} ℚ K:=CyclotomicField.isCyclotomicExtension D ℚ
 let zK:K:=IsCyclotomicExtension.zeta D ℚ K
 have hzK:IsPrimitiveRoot zK D:=IsCyclotomicExtension.zeta_spec D ℚ K
 have hcF:¬ IsUnit (3:NumberField.RingOfIntegers K):=by
  intro hu
  obtain ⟨v,hv⟩:=hu.exists_right_inv
  have hvK:(v:K)=algebraMap ℚ K (1/3:ℚ):=by
   have h1:(3:K)*(v:K)=1:=by
    have h:=congrArg (algebraMap (NumberField.RingOfIntegers K) K) hv
    rw [map_mul,map_one,map_ofNat] at h;exact h
   have h2:(3:K)*algebraMap ℚ K (1/3:ℚ)=1:=by
    rw [← map_ofNat (algebraMap ℚ K) 3,← map_mul];norm_num
   exact mul_left_cancel₀ (by norm_num:(3:K)≠0) (h1.trans h2.symm)
  have hii:IsIntegral ℤ (algebraMap ℚ K (1/3:ℚ)):=hvK▸v.2
  have hhk:IsIntegral ℤ (1/3:ℚ):=(isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hii
  obtain ⟨z,hz⟩:=IsIntegrallyClosed.isIntegral_iff.mp hhk
  have h3z:(3:ℚ)*(z:ℚ)=1:=by rw [show (z:ℚ)=1/3 from hz];norm_num
  have:3*z=1:=by exact_mod_cast h3z
  omega
 have hdx:Ideal.span {(3:NumberField.RingOfIntegers K)} ≠ ⊤ := fun ht=>hcF (Ideal.span_singleton_eq_top.mp ht)
 obtain ⟨PJ₀,hPJ₀m,h3le⟩:=Ideal.exists_le_maximal _ hdx
 have h3mem:(3:NumberField.RingOfIntegers K)∈PJ₀:=h3le (Ideal.mem_span_singleton_self _)
 let R:=Localization.AtPrime PJ₀
 let toR:NumberField.RingOfIntegers K →+* R:=algebraMap _ R
 have h3u:∀ k:ℕ,¬ (3∣k) → IsUnit (k:R):=by
  intro k hk
  have hhX:(k:NumberField.RingOfIntegers K)∉PJ₀:=by
   intro hkm
   have hcop:IsCoprime (3:ℤ) (k:ℤ):=𝓳.coprime_iff_not_dvd.mpr               fun h=>hk (by exact_mod_cast h)
   obtain ⟨a,b,hab⟩:=hcop
   have h1:(1:NumberField.RingOfIntegers K)=(a : _)*3+(b : _)*(k : _):=by
    exact_mod_cast hab.symm
   exact hPJ₀m.ne_top (Ideal.eq_top_of_isUnit_mem PJ₀
    (h1▸PJ₀.add_mem (PJ₀.mul_mem_left _ h3mem) (PJ₀.mul_mem_left _ hkm)) isUnit_one)
  rw [← map_natCast toR]
  exact IsLocalization.map_units R (⟨(k:NumberField.RingOfIntegers K),hhX⟩:PJ₀.primeCompl)
 let toK:R →+* K:=IsLocalization.lift (M:=PJ₀.primeCompl)
  (g:=algebraMap (NumberField.RingOfIntegers K) K) fun y=>IsUnit.mk0 _ fun h0=>y.2 (by
    have:y.1=0:=Subtype.ext h0
    rw [this];exact PJ₀.zero_mem)
 have hbI:𝒹                  toK:=by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a,s⟩,rfl⟩:=IsLocalization.mk'_surjective PJ₀.primeCompl x
  rw [IsLocalization.lift_mk'_spec] at hx
  change (algebraMap (NumberField.RingOfIntegers K) K) a = _ * 0 at hx
  rw [mul_zero] at hx
  have ha0:a=0:=Subtype.ext hx
  simp [ha0]
 have htf:∀ k:ℕ,1 ≤ k → ∀ x:R,(k:R)*x=0 → x=0:=by
  intro k hk x hx
  apply hbI
  have h:=congrArg toK hx
  rw [map_mul,map_natCast,map_zero] at h
  rw [map_zero]
  exact (mul_eq_zero.mp h).resolve_left (𝓑.mpr                (by omega))
 let ζC:ℂ:=𝖖           (2*Real.pi*Complex.I/(D:ℂ))
 have hζC:IsPrimitiveRoot ζC D:=𝕻                           D (by omega)
 let pb:=hzK.powerBasis ℚ
 have hmin:𝔸                ζC (minpoly ℚ pb.gen)=0:=by
  rw [hzK.powerBasis_gen ℚ,← 𝓙                                    hzK (by omega)]
  have hr:=(hζC.isRoot_cyclotomic (by omega:0 < D)).eq_zero
  rw [𝓫                   ,← 𝓯                  ,𝓹                        ];exact hr
 let embKC:K →ₐ[ℚ] ℂ:=pb.lift ζC hmin
 have hemb_ζ:embKC zK=ζC:=by
  simpa [embKC,pb,hzK.powerBasis_gen ℚ] using pb.lift_gen ζC hmin
 let ι:R →+* ℂ:=embKC.toRingHom.comp toK
 have hι_inj:𝒹                  ι:=embKC.injective.comp hbI
 let ζO:NumberField.RingOfIntegers K:=⟨zK,hzK.isIntegral (by omega)⟩
 let ζR:R:=toR ζO
 have hι_ζ:ι ζR=ζC:=by
  simp only [ι,ζR,toR,RingHom.comp_apply]
  rw [IsLocalization.lift_eq];exact hemb_ζ
 have hζR_pow:ζR^D=1:=hι_inj (by rw [map_pow,map_one,hι_ζ,hζC.pow_eq_one])
 have haQ:∀ k:ℕ,¬ (D∣k) → IsUnit (1-ζR^k):=fun k hk=>by
  have hC:∏ j∈𝒳          1 (D-1),(1-ζC^j)=(D:ℂ):=by
   have hdvd:(∏ j∈𝒜            D,(𝒬           -𝒞            (ζC^j)))∣(𝒬           ^D-1:Polynomial ℂ):=by
    rw [← Ĕ                 (f:=fun z=>𝒬           -𝒞            z) hζC.injOn_pow]
    refine 𝔵                          (fun _ _ _ _ h=>𝕘                                   𝖏                     h) fun z hz => ?_
    obtain ⟨j,_,rfl⟩:=𝔪.mp                hz
    rw [𝕷                        ,𝔞.def                ,𝓽                  ,𝓖                  ,𝔇                ,← pow_mul,mul_comm,pow_mul,hζC.pow_eq_one,one_pow,𝔬                  ,sub_self]
   have hmL:=𝕣                              (𝒜            D) _ fun j _ => 𝔔                        (ζC^j)
   have hmR:(𝒬           ^D-1:Polynomial ℂ).Monic:=𝕦                            1 (by omega)
   have hp:(∏ j∈𝒜            D,(𝒬           -𝒞            (ζC^j)))=𝒬           ^D-1:=by
    obtain ⟨q,hq⟩:=hdvd
    have hq0:q≠0:=fun h=>hmR.ne_zero (by simp [hq,h])
    have hd0:q.natDegree=0:=by
     have h:=𝕹                        hmL.ne_zero hq0
     rw [← hq,show (𝒬           ^D-1:Polynomial ℂ)=𝒬           ^D-𝒞            1 by simp,𝔢                               ,𝕛                                  _ _ fun _ _ => 𝔔                        _] at h
     simp only [𝕥                           ,𝕊               ,ĕ                ,smul_eq_mul,mul_one] at h;omega
    rw [𝕖                                    hd0] at hq
    have hlc:=congrArg 𝕾                       hq
    rw [hmR.leadingCoeff,𝕩                          ,hmL.leadingCoeff,one_mul,𝕶                        ] at hlc
    rw [hq,← hlc,map_one,mul_one]
   rw [show 𝒜            D=insert 0 (𝒳          1 (D-1)) by ext j;simp only [𝒱               ,𝓧                ,𝒽             ];omega,𝓉                  (by simp),pow_zero,map_one] at hp
   have hg:(𝒬           -1:Polynomial ℂ)*∑ j∈𝒜            D,𝒬           ^j=𝒬           ^D-1:=by
    rw [mul_comm];exact geom_sum_mul 𝒬            D
   simpa [𝖇                   ,𝔑                        ] using
    congrArg (𝔖               (1:ℂ)) (mul_left_cancel₀ (𝔱                          1) (hp.trans hg.symm))
  have hgS:∏ j∈𝒳          1 (D-1),(1-ζO^j)=(D:NumberField.RingOfIntegers K):=by
   apply Subtype.ext;apply embKC.injective
   have hlhs:∀ S:Finset ℕ,((∏ j∈S,(1-ζO^j):NumberField.RingOfIntegers K):K)=∏ j∈S,(1-zK^j):=fun S=>by
    classical induction S using 𝓛                   with
    | empty=>rfl
    | @insert j S hj ih =>
     rw [𝓉                  hj,𝓉                  hj]
     change ((1-ζO^j:NumberField.RingOfIntegers K):K)*((∏ x∈S,(1-ζO^x):NumberField.RingOfIntegers K):K) = _
     rw [ih];rfl
   have hrhs:((D:NumberField.RingOfIntegers K):K)=(D:K):=by norm_cast
   change embKC ((∏ j∈𝒳          1 (D-1),(1-ζO^j):NumberField.RingOfIntegers K):K)=embKC ((D:NumberField.RingOfIntegers K):K)
   rw [hlhs,hrhs,map_prod,map_natCast,← hC]
   exact 𝓒                 rfl fun j _ => by rw [map_sub,map_one,map_pow,hemb_ζ]
  set r:=k % D
  have hr:r∈𝒳          1 (D-1):=𝒽.mpr             
   ⟨𝒿                  fun h=>hk (𝔍                      h),by have:r < D:=𝓲          k (by omega);omega⟩
  rw [show ζR^k=ζR^r by conv_lhs=>rw [← 𝒶               k D,pow_add,pow_mul,hζR_pow,one_pow,mul_one],show 1-ζR^r=toR (1-ζO^r) by simp [ζR]]
  refine IsLocalization.map_units R (⟨1-ζO^r,fun hmem=>hPJ₀m.ne_top (Ideal.eq_top_of_isUnit_mem PJ₀ ?_ isUnit_one)⟩:PJ₀.primeCompl)
  obtain ⟨a,b,hab⟩:=𝓳.coprime_iff_not_dvd.mpr               fun h:(3:ℤ)∣(D:ℤ)=>hD3 (ĳ.mp             h)
  obtain ⟨u,hu⟩:=𝔅                      (fun j=>1-ζO^j) hr
  rw [show (1:NumberField.RingOfIntegers K)=a*3+b*D by exact_mod_cast hab.symm]
  exact PJ₀.add_mem (PJ₀.mul_mem_left _ h3mem) (PJ₀.mul_mem_left _ (hgS▸hu▸PJ₀.mul_mem_right _ hmem))
 have hdp:∀ b:(ZMod D)ˣ,¬ (D∣(b:ZMod D).val):=by
  intro b hd
  have h0:(b:ZMod D).val=0:=𝖘                        hd (𝓪           _)
  exact b.ne_zero (by rw [← 𝒯                     (b:ZMod D),h0,𝔯            ])
 have hfg:∀ b:(ZMod D)ˣ,¬ (D∣3*(b:ZMod D).val):=by
  intro b hd
  have hcop:D.Coprime 3:=(𝒵.coprime_iff_not_dvd.mpr               hD3).symm
  exact hdp b (hcop.dvd_of_dvd_mul_left hd)
 let h1u:∀ b:(ZMod D)ˣ,IsUnit (1-ζR^(b:ZMod D).val):=fun b=>haQ _ (hdp b)
 let h3bu:∀ b:(ZMod D)ˣ,IsUnit (1-ζR^(3*(b:ZMod D).val)):=fun b=>haQ _ (hfg b)
 let qb:(ZMod D)ˣ → R:=fun b=>ζR^(b:ZMod D).val*(1-ζR^(b:ZMod D).val)*(((h3bu b).unit⁻¹ : Rˣ):R)
 let qinvb:(ZMod D)ˣ → R:=fun b => -(ζR^(b:ZMod D).val)*(((h1u b).unit⁻¹ : Rˣ):R)^2
 have heh:∀ b:(ZMod D)ˣ,1-3*qb b=(1-ζR^(b:ZMod D).val)^3*(((h3bu b).unit⁻¹ : Rˣ):R):=by
  intro b
  have hu:(1-ζR^(3*(b:ZMod D).val))*(((h3bu b).unit⁻¹ : Rˣ):R)=1:=IsUnit.mul_val_inv (h3bu b)
  have hpw:ζR^(3*(b:ZMod D).val)=(ζR^(b:ZMod D).val)^3:=by
   rw [mul_comm 3,pow_mul]
  set v3:R:=(((h3bu b).unit⁻¹ : Rˣ):R)
  dsimp only [qb];change 1-3*(ζR^(b:ZMod D).val*(1-ζR^(b:ZMod D).val)*v3)=(1-ζR^(b:ZMod D).val)^3*v3
  rw [hpw] at hu;linear_combination -hu
 have hcA:∀ b:(ZMod D)ˣ,(1-3*qb b)*(1-3*qinvb b)=1:=by
  intro b
  have hu1:(1-ζR^(b:ZMod D).val)*(((h1u b).unit⁻¹ : Rˣ):R)=1:=IsUnit.mul_val_inv (h1u b)
  have hu3:(1-ζR^(3*(b:ZMod D).val))*(((h3bu b).unit⁻¹ : Rˣ):R)=1:=IsUnit.mul_val_inv (h3bu b)
  have hprod1:(1-ζR^(b:ZMod D).val)^3*(1-3*qinvb b)=1-ζR^(3*(b:ZMod D).val):=by
   dsimp only [qinvb]
   calc (1-ζR^(b:ZMod D).val)^3 *
           (1-3*(-ζR^(b:ZMod D).val*(((h1u b).unit⁻¹ : Rˣ):R)^2))
       = (1-ζR^(b:ZMod D).val)^3 +
           3*ζR^(b:ZMod D).val*(1-ζR^(b:ZMod D).val) *
             ((1-ζR^(b:ZMod D).val)*(((h1u b).unit⁻¹ : Rˣ):R))^2:=by ring
     _ = 1-ζR^(3*(b:ZMod D).val):=by
           rw [hu1,one_pow,mul_one,mul_comm 3,pow_mul];ring
  rw [heh b]
  calc (1-ζR^(b:ZMod D).val)^3*(((h3bu b).unit⁻¹ : Rˣ):R)*(1-3*qinvb b)
      = ((1-ζR^(b:ZMod D).val)^3*(1-3*qinvb b)) *
          (((h3bu b).unit⁻¹ : Rˣ):R):=by ring
    _ = 1:=by rw [hprod1,hu3]
 let u0:R:=∏ b:(ZMod D)ˣ,(if 0 ≤ cz b then (1-3*qb b)^(cz b).natAbs else (1-3*qinvb b)^(cz b).natAbs)
 have hhL:u0-1≠0:=by
  intro h0
  apply cyclotomic_unit_ne_one D hD hD3 hprim hne heven hcz
  have hι1:ι u0=1:=by rw [sub_eq_zero.mp h0,map_one]
  refine Eq.trans ?_ hι1
  symm;dsimp only [u0];rw [map_prod]
  refine 𝓒                 rfl fun b _ => ?_
  have hι_qb:ι (1-3*qb b)=(1-ζC^(b:ZMod D).val)^3/(1-ζC^(3*(b:ZMod D).val)):=by
   have hu3:(1-ζR^(3*(b:ZMod D).val))*(((h3bu b).unit⁻¹ : Rˣ):R)=1:=IsUnit.mul_val_inv (h3bu b)
   set v3:R:=(((h3bu b).unit⁻¹ : Rˣ):R)
   have hι3:(1-ζC^(3*(b:ZMod D).val))*ι v3=1:=by
    have h:=congrArg ι hu3
    change ι ((1-ζR^(3*(b:ZMod D).val))*v3)=ι 1 at h
    rwa [map_mul,map_sub,map_one,map_pow,hι_ζ] at h
   have hne3:1-ζC^(3*(b:ZMod D).val)≠0:=left_ne_zero_of_mul_eq_one hι3
   rw [heh b,map_mul,map_pow,map_sub,map_one,map_pow,hι_ζ,eq_div_iff hne3]
   calc (1-ζC^(b:ZMod D).val)^3*ι (((h3bu b).unit⁻¹ : Rˣ):R) *
           (1-ζC^(3*(b:ZMod D).val))
       = (1-ζC^(b:ZMod D).val)^3 *
           ((1-ζC^(3*(b:ZMod D).val))*ι (((h3bu b).unit⁻¹ : Rˣ):R)):=by ring
     _ = (1-ζC^(b:ZMod D).val)^3:=by rw [hι3,mul_one]
  have hι_qinv:ι (1-3*qinvb b)=(ι (1-3*qb b))⁻¹ := by
   have h:=congrArg ι (hcA b)
   rw [map_mul,map_one] at h
   exact eq_inv_of_mul_eq_one_right h
  split_ifs with hge
  ·rw [map_pow,hι_qb,← zpow_natCast,𝕡                    hge]
  ·rw [map_pow,hι_qinv,inv_pow,← zpow_natCast,← zpow_neg,hι_qb,show -((cz b).natAbs:ℤ)=cz b by omega]
 have hdY:(3:R)^1∣(u0-1):=by
  rw [pow_one]
  obtain ⟨qP,hqP,_⟩:=p49 h3u htf (show 2 ≤ 2 from le_rfl)
   𝓀           qb qinvb (fun b _ => hcA b) (fun b=>cz b)
  exact ⟨-qP,by change u0-1=3*(-qP);dsimp only [u0];rw [← hqP];ring⟩
 have haJ:∃ N:ℕ,¬ ((3:R)^(N+1)∣(u0-1)):=by
  by_contra hall;push Not at hall
  apply hhL
  have:IsNoetherianRing R:=IsLocalization.isNoetherianRing PJ₀.primeCompl R inferInstance
  have:IsDomain R:=(𝒹.isDomain                  toK hbI)
  have hh4:(3:R)∈IsLocalRing.maximalIdeal R:=by
   rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   have h3R:toR 3=(3:R):=map_ofNat toR 3
   obtain ⟨v,hv⟩:=hu.exists_right_inv
   obtain ⟨⟨a,s⟩,rfl⟩:=IsLocalization.mk'_surjective PJ₀.primeCompl v
   have hv':toR (3*a)=toR (s:NumberField.RingOfIntegers K):=by
    rw [map_mul,h3R]
    have hm:=IsLocalization.mk'_spec' R a s
    calc (3:R)*toR a=(3:R)*(toR s*IsLocalization.mk' R a s):=by rw [hm]
      _ = toR s*((3:R)*IsLocalization.mk' R a s):=by ring
      _ = toR s:=by rw [hv,mul_one]
   obtain ⟨t,ht⟩:=(IsLocalization.eq_iff_exists PJ₀.primeCompl R).mp hv'
   have hgi:(t:NumberField.RingOfIntegers K)*s∈PJ₀:=by
    rw [← ht,show (t:NumberField.RingOfIntegers K)*(3*a)=3*(t*a) by ring]
    exact PJ₀.mul_mem_right _ h3mem
   exact (PJ₀.primeCompl.mul_mem t.2 s.2) hgi
  have he9:u0-1 ∈ ⨅ k:ℕ,(IsLocalRing.maximalIdeal R)^k:=by
   rw [Ideal.mem_iInf]
   intro k
   rcases k with _ | k
   ·rw [pow_zero,Ideal.one_eq_top];exact Submodule.mem_top
   ·obtain ⟨w,hw⟩:=hall k
    rw [hw]
    exact (IsLocalRing.maximalIdeal R^(k+1)).mul_mem_right w
     (Ideal.pow_mem_pow hh4 (k+1))
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top,Ideal.mem_bot] at he9
 let k₀:ℕ:=Nat.find haJ
 have hk₀_not:¬ ((3:R)^(k₀+1)∣(u0-1)):=Nat.find_spec haJ
 have hk₀_pos:1 ≤ k₀:=𝒿                  fun h0=>hk₀_not (by simpa [h0] using hdY)
 have hk₀_dvd:(3:R)^k₀∣(u0-1):=by
  have hlt:k₀-1 < k₀:=by omega
  have h:=Nat.find_min haJ hlt
  push Not at h
  rwa [show k₀-1+1=k₀ by omega] at h
 set n:ℕ:=max 2 (k₀+1)
 have hn2:2 ≤ n:=le_max_left _ _
 have hnk:k₀+1 ≤ n:=le_max_right _ _
 refine ⟨n,hn2,fun hstick_dvd => ?_⟩
 set M:=D*3^n
 set m:=2*n
 set s:=2*3^m
 obtain ⟨qProd,hqProd_eq,hqProd_log⟩:=p49 h3u htf hn2
  𝓀           qb qinvb (fun b _ => hcA b) (fun b=>cz b)
 have hb6 : -(3*qProd)=u0-1:=by
  have:1-3*qProd=u0:=hqProd_eq
  linear_combination this
 obtain ⟨hgs_shiftC,_⟩:=gaussSum_shift_and_sq D hprim heven hcz hζC
 set τR:R:=∑ b:(ZMod D)ˣ,(cz b:R)*ζR^(b:ZMod D).val
 have hdc:∀ a:ℕ,∑ b:(ZMod D)ˣ,(cz b:R)*(ζR^(b:ZMod D).val)^a=(cz a:R)*τR:=by
  intro a;apply hι_inj
  have hl:ι (∑ b:(ZMod D)ˣ,(cz b:R)*(ζR^(b:ZMod D).val)^a)=∑ b:(ZMod D)ˣ,(cz b:ℂ)*(ζC^(b:ZMod D).val)^a:=by
   rw [map_sum];exact 𝒥                rfl fun b _ => by
    rw [map_mul,map_intCast,map_pow,map_pow,hι_ζ]
  have hr:ι ((cz a:R)*τR)=(cz a:ℂ)*∑ b:(ZMod D)ˣ,(cz b:ℂ)*ζC^(b:ZMod D).val:=by
   dsimp only [τR];rw [map_mul,map_intCast,map_sum];congr 1
   exact 𝒥                rfl fun b _ => by rw [map_mul,map_intCast,map_pow,hι_ζ]
  rw [hl,hr];exact hgs_shiftC a
 have hfz:(3:R)^(m+2*n)∣(3*τR*(∑ a∈(𝒜            M).filter (fun a=>¬ (3∣a)),(cz a:R)*(a:R)^s)-2*(3:R)^(m+n)*(D:R)*∑ b:(ZMod D)ˣ,(cz b:R)*p45 h3u (2*n) (qb b)):=by
  have hd:=𝓥              (s:=(𝓀          :Finset (ZMod D)ˣ)) fun b _ => dvd_mul_of_dvd_right
    (p53 h3u htf hn2 (h1u b)
     (by rw [← pow_mul,mul_comm _ 3];exact h3bu b)
     (by rw [← pow_mul,mul_comm (b:ZMod D).val M,show M=D*3^n from rfl,mul_assoc,pow_mul,hζR_pow,one_pow]))
    (cz b:R)
  have hh1:∀ b:(ZMod D)ˣ,ζR^(b:ZMod D).val*(1-ζR^(b:ZMod D).val)*(((by rw [← pow_mul,mul_comm _ 3];exact h3bu b:IsUnit (1 - (ζR^(b:ZMod D).val)^3)).unit⁻¹ : Rˣ):R)=qb b:=by
   intro b;dsimp only [qb];congr 1
   set uA:=(by rw [← pow_mul,mul_comm _ 3];exact h3bu b:IsUnit (1 - (ζR^(b:ZMod D).val)^3)).unit
   set uB:=(h3bu b).unit
   have heq:(uA:R)=(uB:R):=by
    rw [IsUnit.unit_spec,IsUnit.unit_spec,← pow_mul,mul_comm _ 3]
   have hm:(uB:R)*((uA⁻¹ : Rˣ):R)=1:=by rw [← heq];exact Units.mul_inv uA
   calc ((uA⁻¹ : Rˣ):R)
       = ((uB⁻¹ : Rˣ):R)*((uB:R)*((uA⁻¹ : Rˣ):R)):=by
           rw [← mul_assoc,Units.inv_mul,one_mul]
     _ = ((uB⁻¹ : Rˣ):R):=by rw [hm,mul_one]
  simp_rw [hh1] at hd
  have hswap:(∑ b:(ZMod D)ˣ,(cz b:R)*(3*∑ a∈(𝒜            M).filter (fun a=>¬ (3∣a)),(ζR^(b:ZMod D).val)^a*(a:R)^s))=3*τR*∑ a∈(𝒜            M).filter (fun a=>¬ (3∣a)),(cz a:R)*(a:R)^s:=by
   have h1:(∑ b:(ZMod D)ˣ,(cz b:R)*(3*∑ a∈(𝒜            M).filter (fun a=>¬ (3∣a)),(ζR^(b:ZMod D).val)^a*(a:R)^s))=∑ b:(ZMod D)ˣ,∑ a∈(𝒜            M).filter (fun a=>¬ (3∣a)),(cz b:R)*(3*((ζR^(b:ZMod D).val)^a*(a:R)^s)):=𝒥                rfl fun b _ => by rw [𝒪             ,𝒪             ]
   rw [h1,𝓼              ,𝒪             ]
   refine 𝒥                rfl fun a _ => ?_
   have:(∑ b:(ZMod D)ˣ,(cz b:R)*(3*((ζR^(b:ZMod D).val)^a*(a:R)^s)))=3*(a:R)^s*∑ b:(ZMod D)ˣ,(cz b:R)*(ζR^(b:ZMod D).val)^a:=by
    rw [𝒪             ];refine 𝒥                rfl fun b _ => by ring
   rw [this,hdc a];ring
  convert hd using 1
  rw [← hswap,𝒪             ,← 𝓗                     ]
  refine 𝒥                rfl fun b _ => by ring
 have heD:(∑ a∈(𝒜            M).filter (fun a=>¬ (3∣a)),(cz a:R)*(a:R)^s)=(3:R)^m*∑ a∈(𝒜            M).filter (fun a=>a.Coprime M),(cz a:R)*(p6 m a:R):=by
  let SM:=(𝒜            M).filter (fun a=>a.Coprime M)
  have h3M:3∣M:=dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) D
  rw [← đ                 (s₁:=SM)
   (fun a ha=>by
    simp only [SM,𝒰                ] at ha ⊢
    exact ⟨ha.1,fun h3=>absurd (𝓰           h3 h3M) (by rw [ha.2.gcd_eq_one];norm_num)⟩)
   (fun a ha hna=>by
    simp only [𝒰                ] at ha
    rw [hχ_nonunit _ fun hu=>hna (𝒰.mpr                 ⟨ha.1,((𝕒                       a D).mp hu).mul_right
     ((𝒵.coprime_iff_not_dvd.mpr               ha.2).symm.pow_right n)⟩),Int.cast_zero,zero_mul])]
  have hχ0:∑ a∈SM,(cz a:R)=0:=by
   have:NeZero M:=⟨by dsimp [M];positivity⟩
   have hcM:c.Coprime M:=(hc.coprime_dvd_right (dvd_mul_left D 3)).mul_right
    ((hc.coprime_dvd_right (dvd_mul_right 3 D)).pow_right n)
   have heq:∑ a∈SM,(cz a:R)=∑ u:(ZMod M)ˣ,(cz (u:ZMod M).val:R):=𝔒              (fun a ha=>𝒦                  a (𝒰.mp                 ha).2)
     (fun _ _ => 𝒴               _)
     (fun a₁ h₁ a₂ h₂ h=>by
      have:=congrArg (fun u:(ZMod M)ˣ=>(u:ZMod M).val) h
      simpa [𝓨                      (𝒱.mp                (𝒰.mp                 h₁).1),𝓨                      (𝒱.mp                (𝒰.mp                 h₂).1)] using this)
     (fun u _ => ⟨(u:ZMod M).val,𝒰.mpr                 ⟨𝒱.mpr                (𝓪           _),𝓜                         u⟩,Units.ext (𝒯                     _)⟩)
     (fun a ha=>by simp [𝓨                      (𝒱.mp                (𝒰.mp                 ha).1)])
   have hmodD:∀ k:ℕ,((k % M:ℕ):ZMod D)=(k:ZMod D):=fun k=>by
    conv_rhs=>rw [← 𝒶               k M]
    push_cast;rw [(𝓈                        M D).mpr (dvd_mul_right D _),zero_mul,add_zero]
   have hsh:∑ u:(ZMod M)ˣ,(cz (u:ZMod M).val:R) = -∑ u:(ZMod M)ˣ,(cz (u:ZMod M).val:R):=by
    rw [← 𝓴                     ]
    refine (𝓅                 (Equiv.mulLeft (𝒦                  c hcM)) _ _ fun u => ?_).symm
    have hc1:(((𝒦                  c hcM*u:(ZMod M)ˣ):ZMod M).val:ZMod D)=c*(u:ZMod M).val:=by
     rw [Units.val_mul,𝔧                     ,𝔦           ,hmodD,𝓓           ,𝒷                (n:=M),hmodD]
    rw [Equiv.coe_mulLeft,hc1,hχmul,hχc,neg_one_mul,ą           ]
   exact heq.trans (htf 2 (by norm_num) _ (by rw [𝓻             ];linear_combination hsh))
  have hrew:∀ a∈SM,(cz a:R)*(a:R)^s=(cz a:R)+(3:R)^m*((cz a:R)*(p6 m a:R)):=fun a ha=>by
    have ha3:¬ ((3:ℤ)∣(a:ℤ)):=fun h=>absurd (𝓰           (ĳ.mp             h) h3M) (by rw [(𝒰.mp                 ha).2.gcd_eq_one];norm_num)
    have hz:((a:ℤ)^s:ℤ)=1+3^m*p6 m a:=by
     dsimp only [s];linear_combination p7 (m:=m) ha3
    have hsp:(a:R)^s=1+(3:R)^m*(p6 m a:R):=by
     have h:=congrArg (𝖄               R) hz
     simp only [map_pow,map_add,map_one,map_mul,map_natCast,map_ofNat] at h
     exact h
    rw [hsp];ring
  rw [𝒥                rfl hrew,𝓁                     ,hχ0,zero_add,← 𝒪             ]
 rw [heD] at hfz
 have hdA:(3:R)^(2*n)∣(3*τR*(∑ a∈(𝒜            M).filter (fun a=>a.Coprime M),(cz a:R)*(p6 m a:R))-2*(3:R)^n*(D:R)*∑ b:(ZMod D)ˣ,(cz b:R)*p45 h3u (2*n) (qb b)):=by
  obtain ⟨w,hw⟩:=hfz
  refine ⟨w,?_⟩
  have h0:(3:R)^m*(3*τR*(∑ a∈(𝒜            M).filter (fun a=>a.Coprime M),(cz a:R)*(p6 m a:R))-2*(3:R)^n*(D:R)*(∑ b:(ZMod D)ˣ,(cz b:R)*p45 h3u (2*n) (qb b)) - (3:R)^(2*n)*w)=0:=by
   rw [pow_add] at hw;linear_combination hw
  have hiE:((3^m:ℕ):R)=(3:R)^m:=by rw [𝔨           ,𝓻             ]
  have h0':((3^m:ℕ):R)*(3*τR*(∑ a∈(𝒜            M).filter
     (fun a=>a.Coprime M),(cz a:R)*(p6 m a:R)) -
    2*(3:R)^n*(D:R)*(∑ b:(ZMod D)ˣ,(cz b:R)*p45 h3u (2*n) (qb b)) -
    (3:R)^(2*n)*w)=0:=by rw [hiE];exact h0
  exact sub_eq_zero.mp (htf (3^m) (𝓐              _ _ (by norm_num)) _ h0')
 have hbU:(3:R)^(2*n)∣(3*τR*(D:R)*(3:R)^n*(stickSum D cz c n:R) - (c:R)*(3*τR*∑ a∈(𝒜            M).filter (fun a=>a.Coprime M),(cz a:R)*(p6 m a:R))):=by
  obtain ⟨z,hz⟩:=p11 D (by omega) cz hχmul c n hn2 hc hχc
  refine ⟨τR*(z:R),?_⟩
  have hzR:(D:R)*(3:R)^n*(stickSum D cz c n:R) - (c:R)*(∑ a∈(𝒜            M).filter (fun a=>a.Coprime M),(cz a:R)*(p6 m a:R))=(3:R)^(2*n-1)*(z:R):=by
   have hR:=congrArg (𝖄               R) hz
   simp only [map_sub,map_mul,map_pow,map_sum,map_natCast,map_ofNat,eq_intCast] at hR
   dsimp only [M,m];linear_combination hR
  have hpow:(3:R)^(2*n)=3*(3:R)^(2*n-1):=by
   conv_lhs=>rw [show 2*n=(2*n-1)+1 by omega,pow_succ']
  rw [hpow];linear_combination 3*τR*hzR
 have hcomb1:(3:R)^(2*n)∣(3*τR*(D:R)*(3:R)^n*(stickSum D cz c n:R)-2*(c:R)*(3:R)^n*(D:R)*∑ b:(ZMod D)ˣ,(cz b:R)*p45 h3u (2*n) (qb b)):=by
  have:=dvd_add hbU (dvd_mul_of_dvd_right hdA (c:R))
  convert this using 1;ring
 have hcomb2:(3:R)^n∣(3*τR*(D:R)*(stickSum D cz c n:R)-2*(c:R)*(D:R)*∑ b:(ZMod D)ˣ,(cz b:R)*p45 h3u (2*n) (qb b)):=by
  obtain ⟨w,hw⟩:=hcomb1
  refine ⟨w,?_⟩
  have h0:((3^n:ℕ):R)*(3*τR*(D:R)*(stickSum D cz c n:R)-2*(c:R)*(D:R)*(∑ b:(ZMod D)ˣ,(cz b:R)*p45 h3u (2*n) (qb b)) - (3:R)^n*w)=0:=by
   have hw':(3:R)^(2*n)=(3:R)^n*(3:R)^n:=by
    rw [← pow_add,show n+n=2*n by omega]
   rw [hw'] at hw
   rw [𝔨           ,𝓻             ];linear_combination hw
  exact sub_eq_zero.mp (htf (3^n) (𝓐              _ _ (by norm_num)) _ h0)
 have hcl:(3:R)^n∣3*τR*(D:R)*(stickSum D cz c n:R):=by
  obtain ⟨z,hz⟩:=hstick_dvd
  refine ⟨τR*(D:R)*(z:R),?_⟩
  have hzR:(stickSum D cz c n:R)=(3:R)^(n-1)*(z:R):=by
   have hR:=congrArg (𝖄               R) hz
   simpa only [map_mul,map_pow,map_ofNat,eq_intCast] using hR
  calc 3*τR*(D:R)*(stickSum D cz c n:R)
      = (3*(3:R)^(n-1))*(τR*(D:R)*(z:R)):=by rw [hzR];ring
    _ = (3:R)^n*(τR*(D:R)*(z:R)):=by
        rw [← pow_succ',show n-1+1=n by omega]
 have ha9:(3:R)^n∣2*(c:R)*(D:R)*∑ b:(ZMod D)ˣ,(cz b:R)*p45 h3u (2*n) (qb b):=by
  have:=dvd_sub hcl hcomb2
  convert this using 1;ring
 have haq:IsUnit (2*(c:R)*(D:R)):=by
  have hc3:¬ (3∣c):=fun h=>by
   have hc':=hc.coprime_dvd_right (dvd_mul_right 3 D)
   exact absurd (𝓰           h (dvd_refl 3)) (by rw [hc'.gcd_eq_one];norm_num)
  exact (((h3u 2 (by norm_num)).mul (h3u c hc3)).mul (h3u D hD3))
 have heg:(3:R)^n∣∑ b:(ZMod D)ˣ,(cz b:R)*p45 h3u (2*n) (qb b):=by
  obtain ⟨w,hw⟩:=ha9
  refine ⟨(((haq.unit⁻¹ : Rˣ):R))*w,?_⟩
  have hu:((haq.unit⁻¹ : Rˣ):R)*(2*(c:R)*(D:R))=1:=by
   exact IsUnit.val_inv_mul haq
  calc (∑ b:(ZMod D)ˣ,(cz b:R)*p45 h3u (2*n) (qb b))
      = ((haq.unit⁻¹ : Rˣ):R) *
          (2*(c:R)*(D:R)*∑ b:(ZMod D)ˣ,(cz b:R)*p45 h3u (2*n) (qb b)):=by
          rw [← mul_assoc,hu,one_mul]
    _ = (3:R)^n*(((haq.unit⁻¹ : Rˣ):R)*w):=by rw [hw];ring
 have hfn:(3:R)^n∣p45 h3u (2*n) qProd:=by
  have h1:=dvd_trans (pow_dvd_pow 3 (𝔤           n)) hqProd_log
  have:=dvd_sub heg h1
  convert this using 1;ring
 have hgD:(3:R)^(k₀+1)∣p45 h3u (2*n) qProd:=dvd_trans (pow_dvd_pow 3 hnk) hfn
 exact p54 h3u htf hk₀_pos (by omega)
  (hb6.symm▸hk₀_dvd) (hb6.symm▸hk₀_not) hgD
section
open scoped BigOperators nonZeroDivisors Pointwise
open Ideal NumberField
private lemma p55 {p m f a:ℕ}
  (hp:2 ≤ p) (hm:2 ≤ m) (hf:1 ≤ f)
  (ham:a < m) (hacop:a.Coprime m) (hdvd:m∣p^f-1) :
  ∃ d:Fin f → ℕ,(∀ j,d j < p)∧(∑ j:Fin f,d j*p^(j:ℕ)=a*((p^f-1)/m))∧(m*∑ j:Fin f,d j=(p-1)*∑ i∈𝒜            f,(p^i*a) % m):=by
 have hpcop:p.Coprime m:=by
  refine Nat.coprime_of_dvd' fun q hq hqp hqm => ?_
  have hqpf:q∣p^f:=dvd_pow hqp (by omega)
  have hqsub:q∣p^f-1:=dvd_trans hqm hdvd
  have hpf1:1 ≤ p^f:=𝓐              f p (by omega)
  have hq1:q∣1:=by
   have:=Ĺ           hqpf hqsub
   rwa [show p^f - (p^f-1)=1 by omega] at this
  exact absurd (𝓌             one_pos hq1) (by have:=hq.two_le;omega)
 let r:ℕ → ℕ:=fun i=>(p^i*a) % m
 let draw:ℕ → ℕ:=fun i=>(p*r i)/m
 have hr_lt:∀ i,r i < m:=fun i=>𝓲          _ (by omega)
 have hhS:∀ i,1 ≤ r i:=by
  intro i
  refine 𝒿                  fun h0 => ?_
  have hdm:m∣p^i*a:=𝔍                      h0
  have hcp:(p^i*a).Coprime m:=(hpcop.pow_left i).mul_left hacop
  have hm1:m∣1:=by rw [← hcp.gcd_eq_one];exact 𝓰           hdm (dvd_refl m)
  exact absurd (𝓌             one_pos hm1) (by omega)
 have hstep:∀ i,p*r i=m*draw i+r (i+1):=by
  intro i
  have hgU:r (i+1)=(p*r i) % m:=by
   dsimp only [r]
   rw [pow_succ',mul_assoc,𝕆           p (p^i*a) m,𝕆           p ((p^i*a) % m) m,č          ]
  rw [hgU]
  exact (Ĩ               (p*r i) m).symm
 have heU:∀ i,draw i < p:=by
  intro i
  by_contra hge;push Not at hge
  have h1:m*p ≤ m*draw i:=𝔴                   m hge
  have h2:p*r i < p*m:=Nat.mul_lt_mul_of_pos_left (hr_lt i) (by omega)
  have h3:=hstep i
  have h4:=hhS (i+1)
  linarith
 have hr0:r 0=a:=by simp [r,𝓺                ham]
 have hrf:r f=a:=by
  obtain ⟨k,hk⟩:=hdvd
  have hpf:p^f=m*k+1:=by
   have:1 ≤ p^f:=𝓐              f p (by omega)
   omega
  dsimp only [r]
  rw [hpf,add_mul,one_mul,mul_assoc,Nat.mul_add_mod,𝓺                ham]
 refine ⟨fun j=>draw (f-1-j.1),fun j=>heU _,?_,?_⟩
 ·
  have htel:∀ t:ℕ,m*(∑ k∈𝒜            t,draw (t-1-k)*p^k)+r t=p^t*r 0:=by
   intro t
   induction t with
   | zero=>simp
   | succ t ih =>
    rw [𝓘                     ]
    have heJ:∑ k∈𝒜            t,draw (t - (k+1))*p^(k+1)=p*∑ k∈𝒜            t,draw (t-1-k)*p^k:=by
     rw [𝒪             ]
     refine 𝒥                rfl fun k _ => ?_
     rw [show t - (k+1)=t-1-k by omega,pow_succ];ring
    simp only [𝕁                 ,pow_zero,mul_one]
    rw [heJ]
    calc m*(p*∑ k∈𝒜            t,draw (t-1-k)*p^k+draw t)+r (t+1)
        = p*(m*∑ k∈𝒜            t,draw (t-1-k)*p^k) +
            (m*draw t+r (t+1)):=by ring
      _ = p*(m*∑ k∈𝒜            t,draw (t-1-k)*p^k+r t):=by
            rw [← hstep t];ring
      _ = p^(t+1)*r 0:=by rw [ih,pow_succ'];ring
  have hf_eq:=htel f
  have hhg:(∑ j:Fin f,draw (f-1-j.1)*p^j.1)=∑ k∈𝒜            f,draw (f-1-k)*p^k:=by
   rw [← Fin.sum_univ_eq_sum_range (fun k=>draw (f-1-k)*p^k) f]
  rw [hr0,hrf,← hhg] at hf_eq
  have hsub:m*∑ j:Fin f,draw (f-1-j.1)*p^j.1=a*(p^f-1):=by
   have h1:1 ≤ p^f:=𝓐              f p (by omega)
   have h2:p^f*a=a*(p^f-1)+a:=by zify [h1];ring
   omega
  have hdiv:a*(p^f-1)=m*(a*((p^f-1)/m)):=by
   obtain ⟨k,hk⟩:=hdvd
   rw [hk,Nat.mul_div_cancel_left _ (by omega)];ring
  exact 𝓬                         (by omega) (hsub.trans hdiv)
 ·
  have hrev:(∑ j:Fin f,draw (f-1-j.1))=∑ i∈𝒜            f,draw i:=by
   rw [Fin.sum_univ_eq_sum_range (fun k=>draw (f-1-k)) f]
   simpa using Finset.sum_range_reflect draw f
  rw [hrev]
  have hsum:∑ i∈𝒜            f,p*r i=∑ i∈𝒜            f,(m*draw i+r (i+1)):=𝒥                rfl fun i _ => hstep i
  rw [← 𝒪             ,𝓁                     ,← 𝒪             ] at hsum
  have hshift:∑ i∈𝒜            f,r (i+1)=∑ i∈𝒜            f,r i:=by
   have h1:∑ x∈𝒜            (f+1),r x=∑ x∈𝒜            f,r x+r f:=𝓣                     r f
   have h2:∑ x∈𝒜            (f+1),r x=∑ k∈𝒜            f,r (k+1)+r 0:=𝓘                      r f
   have hrf':r f=r 0:=by rw [hrf,hr0]
   omega
  rw [hshift] at hsum
  have hp1:p*∑ i∈𝒜            f,r i=(p-1)*(∑ i∈𝒜            f,r i)+∑ i∈𝒜            f,r i:=by
   have:p=(p-1)+1:=by omega
   conv_lhs=>rw [this]
   rw [add_mul,one_mul]
  rw [hp1] at hsum
  exact (Nat.add_right_cancel hsum).symm
private lemma p56 {kF R:Type*} [Field kF] [Fintype kF] [DecidableEq kF]
  [CommRing R] [IsDedekindDomain R]
  {p f:ℕ} (hp:p.Prime) (hp2:p≠2) (hf:1 ≤ f)
  [CharP kF p] [Algebra (ZMod p) kF] (hcard:𝓭            kF=p^f)
  (PJ:Ideal R) [hPJm:PJ.IsMaximal] (hPJ0:PJ ≠ ⊥)
  (hha:(p:R)≠0) (hv_p:PJ^(p-1)∣Ideal.span {(p:R)})
  {ζ:R} (hzp:ζ^p=1) (hζ1:ζ≠1) (hπ_mem:ζ-1∈PJ) (hπ_not:ζ-1∉PJ^2)
  (ω:kFˣ →* Rˣ)
  (ι:kF →+* (R ⧸ PJ))
  (hω_mod:∀ x:kFˣ,Ideal.Quotient.mk PJ (ω x:R)=ι (x:kF))
  {N:ℕ} (hN1:1 ≤ N) (hNlt:N < p^f-1)
  {d:Fin f → ℕ} (heO:∀ j,d j < p) (hb4:∑ j:Fin f,d j*p^j.1=N) :
  let g:ℕ → R:=fun M => -∑ x:kFˣ,(((ω x)^(-(M:ℤ)):Rˣ):R)*ζ^(𝓆             (ZMod p) kF (x:kF)).val
  g N≠0∧(PJ^(∑ j:Fin f,d j)∣Ideal.span {g N})∧¬ (PJ^(∑ j:Fin f,d j+1)∣Ideal.span {g N}):=by
 classical
 have:Fact p.Prime:=⟨hp⟩
 set q:=p^f
 have hq_ge:3 ≤ q :=
  calc 3 ≤ p^1:=by simpa using (show 3 ≤ p by have:=hp.two_le;omega)
    _ ≤ p^f:=𝕠                    hp.pos hf
 let tr:kF → ZMod p:=fun x=>𝓆             (ZMod p) kF x
 let ε:kF → R:=fun x=>ζ^(tr x).val
 have hε_zero:ε 0=1:=by simp [ε,tr]
 have hε_add:∀ x y:kF,ε (x+y)=ε x*ε y:=by
  intro x y
  simp only [ε,tr,map_add,← pow_add]
  have hmod:(𝓆             (ZMod p) kF x+𝓆             (ZMod p) kF y).val=((𝓆             (ZMod p) kF x).val+(𝓆             (ZMod p) kF y).val) % p:=ı            _ _
  rw [hmod]
  conv_rhs=>rw [← 𝒶              
   ((𝓆             (ZMod p) kF x).val+(𝓆             (ZMod p) kF y).val) p]
  rw [pow_add,pow_mul,hzp,one_pow,mul_one]
 have hε_sum:∑ x:kF,ε x=0:=by
  obtain ⟨x₀,hx₀⟩:∃ x₀:kF,tr x₀≠0:=by
   have hsurj:=𝖆                        (ZMod p) kF
   obtain ⟨x₀,hx⟩:=hsurj 1
   exact ⟨x₀,by dsimp only [tr];rw [hx];exact one_ne_zero⟩
  have hne1:ε x₀≠1:=by
   intro h1
   have hlt:(tr x₀).val < p:=𝓪           _
   have hpos:0 < (tr x₀).val:=𝒿                  fun h0=>hx₀ (by rw [← 𝒯                     (tr x₀),h0,𝔯            ])
   have hcop:((tr x₀).val).Coprime p:=(hp.coprime_iff_not_dvd.mpr (𝔂                        hpos hlt)).symm
   obtain ⟨u,v,huv⟩:∃ u:ℕ,((tr x₀).val*u) % p=1∧True:=by
    refine ⟨((tr x₀)⁻¹).val,?_,trivial⟩
    have hm:(tr x₀)*(tr x₀)⁻¹ = 1:=ZMod.mul_inv_of_unit _ (IsUnit.mk0 _ hx₀)
    have hv:=congrArg 𝔓        hm
    rwa [𝔦           ,𝓾           ] at hv
   apply hζ1
   have hpow:(ε x₀)^u=1:=by rw [h1,one_pow]
   simp only [ε,← pow_mul] at hpow
   rw [← 𝒶               ((tr x₀).val*u) p,pow_add,pow_mul,hzp,one_pow,mul_one,v] at hpow
   simpa using hpow
  have hshift:ε x₀*∑ x:kF,ε x=∑ x:kF,ε x:=by
   rw [𝒪             ]
   refine 𝓅                 (Equiv.addLeft x₀) _ _ fun x => ?_
   exact (hε_add x₀ x).symm
  have h0:(ε x₀-1)*∑ x:kF,ε x=0:=by linear_combination hshift
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1)
 have hε_units:∑ x:kFˣ,ε (x:kF) = -1:=by
  have hsp:(∑ x:kF,ε x)=ε 0+∑ x∈𝓀.erase           (0:kF),ε x:=(𝓏                    _ _ (𝒴               0)).symm
  have heq:∑ x:kFˣ,ε (x:kF)=∑ x∈𝓀.erase           (0:kF),ε x:=𝔒              (fun x _ => (x:kF))
    (fun x _ => 𝓍.mpr                ⟨x.ne_zero,𝒴               _⟩)
    (fun _ _ _ _ h=>Units.ext h)
    (fun y hy=>⟨Units.mk0 y (𝓍.mp                hy).1,𝒴               _,rfl⟩)
    (fun _ _ => rfl)
  rw [heq];rw [hε_sum,hε_zero] at hsp;linear_combination -hsp
 let χ:ℕ → kFˣ →* Rˣ:=fun M=>{
   toFun:=fun x=>(ω x)^(-(M:ℤ))
   map_one':=by simp
   map_mul':=fun x y=>by rw [map_mul,mul_zpow] }
 have hU:𝓭            kFˣ=q-1:=by
  rw [𝔛                 ,hcard]
 have hχ_nontriv:∀ {M:ℕ},1 ≤ M → M < q-1 → ∃ u:kFˣ,(χ M u:R)≠1:=by
  intro M hM1 hMlt
  obtain ⟨u,hu⟩:=IsCyclic.exists_generator (α:=kFˣ)
  have hord:orderOf u=q-1:=by
   rw [orderOf_eq_card_of_forall_mem_zpowers hu,𝒻                       ,hU]
  refine ⟨u,fun h1 => ?_⟩
  have hm:=congrArg (Ideal.Quotient.mk PJ) h1
  have hpow:Ideal.Quotient.mk PJ ((ω u^(-(M:ℤ)):Rˣ):R)=ι (((u^(-(M:ℤ)):kFˣ):kF)):=by
   have hinv:((ω (u^(-(M:ℤ))):Rˣ):R)=((ω u^(-(M:ℤ)):Rˣ):R):=by
    rw [map_zpow]
   rw [← hinv,hω_mod]
  rw [show (χ M u:R)=((ω u^(-(M:ℤ)):Rˣ):R) from rfl,hpow,map_one] at hm
  have hu1:u^(-(M:ℤ))=1:=Units.ext (ι.injective (by simpa using hm))
  have hu2:u^M=1:=by
   have:=inv_eq_one.mpr hu1;rwa [← zpow_neg,neg_neg,zpow_natCast] at this
  have hdvd:=orderOf_dvd_of_pow_eq_one hu2
  rw [hord] at hdvd
  exact absurd (𝓌             (by omega) hdvd) (by omega)
 have hχ_sum:∀ {M:ℕ},1 ≤ M → M < q-1 → ∑ x:kFˣ,(χ M x:R)=0:=by
  intro M hM1 hMlt
  obtain ⟨u,hu⟩:=hχ_nontriv hM1 hMlt
  have hsh:(χ M u:R)*∑ x:kFˣ,(χ M x:R)=∑ x:kFˣ,(χ M x:R):=by
   rw [𝒪             ]
   refine 𝓅                 (Equiv.mulLeft u) _ _ fun x => ?_
   change (χ M u:R)*(χ M x:R)=(χ M (u*x):R)
   rw [map_mul,Units.val_mul]
  exact (mul_eq_zero.mp (show ((χ M u:R)-1)*∑ x:kFˣ,(χ M x:R)=0 by
   linear_combination hsh)).resolve_left (sub_ne_zero.mpr hu)
 have hω_period:∀ x:kFˣ,ω x^(q-1)=1:=by
  intro x
  rw [← map_pow,← hU,pow_card_eq_one,map_one]
 let g:ℕ → R:=fun M => -∑ x:kFˣ,(χ M x:R)*ε (x:kF)
 have hnorm:∀ {M:ℕ},1 ≤ M → M < q-1 → g M*g (q-1-M)=(χ M (-1):R)*(q:R):=by
  intro M hM1 hMlt
  have hinv:∀ y:kFˣ,χ (q-1-M) y=(χ M y)⁻¹ := by
   intro y
   change ω y^(-((q-1-M:ℕ):ℤ))=(ω y^(-(M:ℤ)))⁻¹
   rw [← zpow_neg,neg_neg,show ((q-1-M:ℕ):ℤ)=((q-1:ℕ):ℤ) - (M:ℤ) by omega,show -(((q-1:ℕ):ℤ) - (M:ℤ)) = -((q-1:ℕ):ℤ)+(M:ℤ) by ring,zpow_add,zpow_neg,zpow_natCast,hω_period y,inv_one,one_mul]
  have hexp:g M*g (q-1-M)=∑ z:kFˣ,(χ M z:R)*∑ y:kFˣ,ε (((z:kF)+1)*(y:kF)):=by
   have h1:g M*g (q-1-M)=∑ y:kFˣ,∑ x:kFˣ,((χ M x:R)*ε (x:kF))*((χ (q-1-M) y:R)*ε (y:kF)):=by
    simp only [g,neg_mul_neg,𝒪             ,𝔥             ]
   have h2:(∑ z:kFˣ,(χ M z:R)*∑ y:kFˣ,ε (((z:kF)+1)*(y:kF)))=∑ y:kFˣ,∑ z:kFˣ,(χ M z:R)*ε (((z:kF)+1)*(y:kF)):=by
    simp_rw [𝒪             ];exact 𝓼              
   rw [h1,h2];refine 𝒥                rfl fun y _ => ?_
   symm;refine 𝓅                 (Equiv.mulRight y) _ _ fun z => ?_
   dsimp only [Equiv.coe_mulRight]
   have hc:(χ M (z*y):R)*(((χ M y)⁻¹ : Rˣ):R)=(χ M z:R):=by
    rw [map_mul,Units.val_mul,mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
   have he:ε ((z*y:kFˣ):kF)*ε (y:kF)=ε (((z:kF)+1)*(y:kF)):=by
    rw [← hε_add];congr 1;simp [add_mul]
   rw [hinv y];symm
   calc (χ M (z*y):R)*ε ((z*y:kFˣ):kF)*((((χ M y)⁻¹ : Rˣ):R)*ε (y:kF))
       = ((χ M (z*y):R)*(((χ M y)⁻¹ : Rˣ):R)) *
           (ε ((z*y:kFˣ):kF)*ε (y:kF)):=mul_mul_mul_comm _ _ _ _
     _ = (χ M z:R)*ε (((z:kF)+1)*(y:kF)):=by rw [hc,he]
  rw [hexp]
  have hinner:∀ z:kFˣ,(∑ y:kFˣ,ε (((z:kF)+1)*(y:kF)))=if z = -1 then ((q-1:ℕ):R) else -1:=by
   intro z
   split_ifs with hz
   ·subst hz;simp [hε_zero,hU]
   ·have hne0:(z:kF)+1≠0:=fun h=>hz (Units.ext (show (z:kF) = -1 by linear_combination h))
    let uz:kFˣ:=Units.mk0 ((z:kF)+1) hne0
    have:(∑ y:kFˣ,ε (((z:kF)+1)*(y:kF)))=∑ w:kFˣ,ε (w:kF):=𝓅                 (Equiv.mulLeft uz) _ _ fun y=>rfl
    rw [this,hε_units]
  simp_rw [hinner]
  have h1:∑ z:kFˣ,(χ M z:R)*(if z = -1 then ((q-1:ℕ):R) else -1)=(χ M (-1):R)*(q:R) - ∑ z:kFˣ,(χ M z:R):=by
   have:(q:R)=((q-1:ℕ):R)+1:=by
    have hq1:q=(q-1)+1:=by omega
    conv_lhs=>rw [hq1]
    push_cast;rfl
   rw [this,← ā                    _ _ (𝒴               (-1:kFˣ)),← ā                    _ (fun z=>(χ M z:R)) (𝒴               (-1:kFˣ))]
   have her:∑ z∈𝓀.erase           (-1:kFˣ),(χ M z:R)*(if z = -1 then ((q-1:ℕ):R) else -1) = -(∑ z∈𝓀.erase           (-1:kFˣ),(χ M z:R)):=by
    rw [← 𝓴                     ]
    refine 𝒥                rfl fun z hz=>by rw [if_neg (𝓍.mp                hz).1];ring
   rw [her,if_pos rfl];ring
  rw [h1,hχ_sum hM1 hMlt,sub_zero]
 have hg_ne:∀ {M:ℕ},1 ≤ M → M < q-1 → g M≠0:=by
  intro M hM1 hMlt h0
  have hn:=hnorm hM1 hMlt
  rw [h0,zero_mul] at hn
  have hq0:(q:R)=0:=(mul_eq_zero.mp hn.symm).resolve_left (χ M (-1)).ne_zero
  have hp0:(p:R)=0:=by
   have:(p:R)^f=0:=by simpa [q] using hq0
   exact IsReduced.eq_zero _ ⟨f,this⟩
  exact hha hp0
 have hjacobi:∀ {A B:ℕ},1 ≤ A → 1 ≤ B → A+B < q-1 → g (A+B)∣g A*g B:=by
  intro A B hA hB hAB
  have hχAB:∀ x:kFˣ,(χ A x:R)*(χ B x:R)=(χ (A+B) x:R):=by
   intro x
   change ((ω x^(-(A:ℤ)):Rˣ):R)*((ω x^(-(B:ℤ)):Rˣ):R)=((ω x^(-((A+B:ℕ):ℤ)):Rˣ):R)
   rw [← Units.val_mul,← zpow_add];congr 2;push_cast;ring
  let J:R := -∑ t:{t:kFˣ // t≠1},(χ A t.1:R)*(χ B (Units.mk0 (1 - (t.1:kF))
    (sub_ne_zero.mpr fun h=>t.2 (Units.ext h.symm))):R)
  have hmk_ne:∀ t:kFˣ,t≠1 → (1:kF) - (t:kF)≠0:=fun t ht=>sub_ne_zero.mpr fun h=>ht (Units.ext h.symm)
  refine ⟨J,?_⟩
  have hprod:g A*g B=∑ x:kFˣ,∑ y:kFˣ,(χ A x:R)*(χ B y:R)*ε (x+y):=by
   simp only [g,neg_mul_neg,𝒪             ]
   rw [𝓼              ]
   refine 𝒥                rfl fun x _ => ?_
   rw [𝔥             ]
   exact 𝒥                rfl fun y _ => by rw [hε_add];ring
  rw [hprod]
  have hsplit:∀ x:kFˣ,(∑ y:kFˣ,(χ A x:R)*(χ B y:R)*ε ((x:kF)+y))=(χ A x:R)*(χ B (-x):R)+∑ y∈𝓀.erase           (-x),(χ A x:R)*(χ B y:R)*ε ((x:kF)+y):=by
   intro x
   rw [← 𝓏                    _ _ (𝒴               (-x))]
   simp [hε_zero]
  simp_rw [hsplit,𝓁                     ]
  have hdiag:∑ x:kFˣ,(χ A x:R)*(χ B (-x):R)=0:=by
   have:(∑ x:kFˣ,(χ A x:R)*(χ B (-x):R))=(χ B (-1):R)*∑ x:kFˣ,(χ (A+B) x:R):=by
    rw [𝒪             ];refine 𝒥                rfl fun x _ => ?_
    have hm:χ B (-x)=χ B (-1)*χ B x:=by rw [← map_mul,neg_one_mul]
    rw [hm,Units.val_mul,← hχAB x];ring
   rw [this,hχ_sum (by omega) hAB,mul_zero]
  rw [hdiag,zero_add]
  have hoff:(∑ x:kFˣ,∑ y∈𝓀.erase           (-x),(χ A x:R)*(χ B y:R)*ε ((x:kF)+y))=∑ s:kFˣ,∑ t:{t:kFˣ // t≠1},((χ A t.1:R)*(χ B (Units.mk0 (1 - (t.1:kF))
      (sub_ne_zero.mpr fun h=>t.2 (Units.ext h.symm))):R)) *
      ((χ (A+B) s:R)*ε (s:kF)):=by
   rw [Ē                ,Ē                ]
   refine 𝔒             
    (fun p hp =>
     have hne:(p.1:kF)+p.2≠0:=fun h=>(𝓍.mp                (𝕭.mp                hp).2).1
       (Units.ext (show (p.2:kF) = -(p.1:kF) by linear_combination h))
     let s:kFˣ:=Units.mk0 ((p.1:kF)+p.2) hne
     ⟨s,⟨p.1*s⁻¹,fun h1=>by
      have hx:p.1=s:=eq_of_mul_inv_eq_one h1
      have:(p.2:kF)=0:=by
       have:(p.1:kF)=(p.1:kF)+p.2:=congrArg Units.val hx
       linear_combination this.symm
      exact p.2.ne_zero this⟩⟩)
    (fun _ _ => 𝒴               _)
    (fun p₁ hp₁ p₂ hp₂ heq=>by
     have hs:(p₁.1:kF)+p₁.2=(p₂.1:kF)+p₂.2 :=
      congrArg (fun q=>(q.1:kF)) heq
     have ht:=congrArg (fun q=>((q.2.1*q.1:kFˣ):kF)) heq
     simp only [inv_mul_cancel_right] at ht
     have hx:p₁.1=p₂.1:=Units.ext ht
     have hy:p₁.2=p₂.2:=Units.ext (by rw [ht] at hs;linear_combination hs)
     cases p₁;cases p₂;simp_all)
    (fun q _ => by
     let x:kFˣ:=q.2.1*q.1
     let y:kFˣ:=Units.mk0 (1 - (q.2.1:kF))
      (sub_ne_zero.mpr fun h=>q.2.2 (Units.ext h.symm))*q.1
     have hxy:(x:kF)+y=q.1:=by simp [x,y];ring
     have hyne:y ≠ -x:=fun h=>q.1.ne_zero (by
      rw [← hxy,h];simp)
     refine ⟨⟨x,y⟩,𝕭.mpr                ⟨𝒴               _,𝓍.mpr                ⟨hyne,𝒴               _⟩⟩,?_⟩
     have hseq:Units.mk0 ((x:kF)+y) (hxy.symm▸q.1.ne_zero)=q.1:=Units.ext hxy
     refine Sigma.ext hseq ?_
     apply heq_of_eq
     apply Subtype.ext
     change (x*(Units.mk0 ((x:kF)+y) _ )⁻¹ : kFˣ)=q.2.1
     rw [hseq];simp [x])
    (fun p hp=>by
     dsimp only
     set s:kFˣ:=Units.mk0 ((p.1:kF)+p.2)
      (fun h=>(𝓍.mp                (𝕭.mp                hp).2).1
       (Units.ext (show (p.2:kF) = -(p.1:kF) by linear_combination h)))
     have h1:p.1=(p.1*s⁻¹)*s:=by simp
     have h2:p.2=Units.mk0 (1 - ((p.1*s⁻¹ : kFˣ):kF))
       (sub_ne_zero.mpr fun h=>by
        have hx:p.1=s:=eq_of_mul_inv_eq_one (Units.ext h.symm)
        have:(p.1:kF)=(p.1:kF)+p.2:=congrArg Units.val hx
        exact p.2.ne_zero (by linear_combination this.symm))*s:=by
      ext
      simp only [Units.val_mul,Units.val_mk0,sub_mul,one_mul,mul_assoc,← Units.val_mul s⁻¹ s,inv_mul_cancel,Units.val_one,mul_one]
      change (p.2:kF)=((p.1:kF)+p.2)-p.1;ring
     have hA1:(χ A p.1:R)=(χ A (p.1*s⁻¹):R)*(χ A s:R):=by
      conv_lhs=>rw [h1,map_mul,Units.val_mul]
     set u2:kFˣ:=Units.mk0 (1 - ((p.1*s⁻¹ : kFˣ):kF)) (sub_ne_zero.mpr fun h=>by
      have hx:p.1=s:=eq_of_mul_inv_eq_one (Units.ext h.symm)
      have:(p.1:kF)=(p.1:kF)+p.2:=congrArg Units.val hx
      exact p.2.ne_zero (by linear_combination this.symm))
     have hB1:(χ B p.2:R)=(χ B u2:R)*(χ B s:R):=by
      conv_lhs=>rw [h2,map_mul,Units.val_mul]
     have hes:ε ((p.1:kF)+p.2)=ε (s:kF):=rfl
     calc (χ A p.1:R)*(χ B p.2:R)*ε ((p.1:kF)+p.2)
         = (χ A (p.1*s⁻¹):R)*(χ B u2:R) *
             ((χ A s:R)*(χ B s:R))*ε (s:kF):=by
             rw [hA1,hB1,hes];ring
       _ = (χ A (p.1*s⁻¹):R)*(χ B u2:R)*((χ (A+B) s:R)*ε (s:kF)):=by
             rw [hχAB s];ring
       _ = _ := rfl)
  rw [hoff]
  simp only [J,g,neg_mul_neg,𝒪             ,𝔥             ]
  rw [𝓼              ]
  exact 𝒥                rfl fun _ _ => 𝒥                rfl fun _ _ => by ring
 have hfrob:∀ j:ℕ,g (p^j)=g 1:=by
  intro j
  induction j with
  | zero=>simp [pow_zero]
  | succ j ih =>
   rw [← ih]
   simp only [g,neg_inj]
   let fr:kF ≃+* kF:=RingEquiv.ofBijective (frobenius kF p)
     (𝕯.mp                              (frobenius_inj kF p))
   refine 𝓅                 (Units.mapEquiv fr.toMulEquiv)
    (fun x=>(χ (p^(j+1)) x:R)*ε (x:kF))
    (fun y=>(χ (p^j) y:R)*ε (y:kF)) fun x => ?_
   have hχp:χ (p^j) (Units.mapEquiv fr.toMulEquiv x)=χ (p^(j+1)) x:=by
    have hxp:Units.mapEquiv fr.toMulEquiv x=x^p:=Units.ext rfl
    change ω (Units.mapEquiv fr.toMulEquiv x)^(-((p^j:ℕ):ℤ))=ω x^(-((p^(j+1):ℕ):ℤ))
    rw [hxp,map_pow,← zpow_natCast,← zpow_mul];congr 1;push_cast;ring
   have htrp:tr (fr (x:kF))=tr (x:kF):=by
    apply (algebraMap (ZMod p) kF).injective
    have hfr:Module.finrank (ZMod p) kF=f:=by
     have hc:=Module.natCard_eq_pow_finrank (K:=ZMod p) (V:=kF)
     rw [𝒻                       ,hcard,𝓸            ] at hc
     exact 𝖝                       hp.two_le hc.symm
    dsimp only [tr]
    rw [FiniteField.algebraMap_trace_eq_sum_pow,FiniteField.algebraMap_trace_eq_sum_pow,hfr,𝓸            ]
    change ∑ i∈𝒜            f,((x:kF)^p)^(p^i)=∑ i∈𝒜            f,(x:kF)^(p^i)
    have h1:(∑ i∈𝒜            f,((x:kF)^p)^(p^i))=∑ i∈𝒜            f,(x:kF)^(p^(i+1)):=𝒥                rfl fun i _ => by rw [← pow_mul,← pow_succ']
    rw [h1]
    have hs1:=𝓣                     (fun i=>(x:kF)^(p^i)) f
    have hs2:=𝓘                      (fun i=>(x:kF)^(p^i)) f
    have hxf:(x:kF)^(p^f)=(x:kF)^(p^0):=by
     rw [pow_zero,pow_one,show p^f=𝓭            kF from hcard.symm,FiniteField.pow_card]
    linear_combination hs1-hs2+hxf
   have hχp':(χ (p^j) (Units.mapEquiv fr.toMulEquiv x):R)=(χ (p^(j+1)) x:R) :=
    congrArg Units.val hχp
   have hεp:ε ((Units.mapEquiv fr.toMulEquiv x:kFˣ):kF)=ε (x:kF):=by
    change ε (fr (x:kF))=ε (x:kF);simp only [ε,htrp]
   exact (congrArg₂ (· * ·) hχp' hεp).symm
 have hg9:g 1∉PJ^2:=by
  set π:=ζ-1
  have hζ_eq:ζ=1+π:=by simp [π]
  have hbin:∀ t:ℕ,∃ u:R,(1+π)^t=1+(t:R)*π+π^2*u:=by
   intro t
   induction t with
   | zero=>exact ⟨0,by simp⟩
   | succ t ih =>
    obtain ⟨u,hu⟩:=ih
    exact ⟨(t:R)+u+π*u,by rw [pow_succ,hu];push_cast;ring⟩
  let uOf:kFˣ → R:=fun x=>(hbin (tr (x:kF)).val).choose
  have huOf:∀ x:kFˣ,ε (x:kF)=1+((tr (x:kF)).val:R)*π+π^2*uOf x:=by
   intro x;dsimp only [ε];rw [hζ_eq];exact (hbin (tr (x:kF)).val).choose_spec
  set c1:R := -∑ x:kFˣ,(χ 1 x:R)*((tr (x:kF)).val:R)
  have hgG:g 1-π*c1∈PJ^2:=by
   have hid:g 1-π*c1 = -(∑ x:kFˣ,(χ 1 x:R))-π^2*∑ x:kFˣ,(χ 1 x:R)*uOf x:=by
    have h1:g 1 = -∑ x:kFˣ,(χ 1 x:R)*(1+((tr (x:kF)).val:R)*π+π^2*uOf x):=by
     simp only [g,huOf]
    have h2:π*c1 = -∑ x:kFˣ,π*((χ 1 x:R)*((tr (x:kF)).val:R)):=by
     simp only [c1,mul_neg,𝒪             ]
    have h3:(∑ x:kFˣ,(χ 1 x:R)*(1+((tr (x:kF)).val:R)*π+π^2*uOf x)) - (∑ x:kFˣ,π*((χ 1 x:R)*((tr (x:kF)).val:R)))=(∑ x:kFˣ,(χ 1 x:R))+π^2*∑ x:kFˣ,(χ 1 x:R)*uOf x:=by
     rw [𝒪             ,← 𝓁                     ,← 𝓗                     ]
     exact 𝒥                rfl fun x _ => by ring
    rw [h1,h2];linear_combination -h3
   rw [hid,hχ_sum le_rfl (by omega),neg_zero,zero_sub]
   refine (PJ^2).neg_mem ((PJ^2).mul_mem_right _ ?_)
   exact Ideal.pow_mem_pow hπ_mem 2
  have hg2:c1∉PJ:=by
   intro hc1_mem
   have hmk0:Ideal.Quotient.mk PJ c1=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hc1_mem
   have hbZ:Ideal.Quotient.mk PJ c1=ι (-∑ x:kFˣ,((x⁻¹ : kFˣ):kF)*((tr (x:kF)).val:kF)):=by
    simp only [c1,map_neg,map_sum,map_mul,map_natCast]
    congr 1;refine 𝒥                rfl fun x _ => ?_
    congr 1
    have:(χ 1 x:R)=(ω x⁻¹ : R):=by
     change ((ω x^(-(1:ℤ)):Rˣ):R)=(ω x⁻¹ : R)
     rw [zpow_neg_one,map_inv]
    rw [this,hω_mod]
   have hcv:∀ y:kF,((tr y).val:kF)=∑ j∈𝒜            f,y^(p^j):=by
    intro y
    have h1:((tr y).val:kF)=algebraMap (ZMod p) kF (tr y):=by
     rw [← map_natCast (algebraMap (ZMod p) kF),𝒯                    ]
    have hfr:Module.finrank (ZMod p) kF=f:=by
     have hc:=Module.natCard_eq_pow_finrank (K:=ZMod p) (V:=kF)
     rw [𝒻                       ,hcard,𝓸            ] at hc
     exact 𝖝                       hp.two_le hc.symm
    rw [h1,FiniteField.algebraMap_trace_eq_sum_pow,hfr,𝓸            ]
   have heval:(-∑ x:kFˣ,((x⁻¹ : kFˣ):kF)*((tr (x:kF)).val:kF))=1:=by
    simp_rw [hcv,𝒪             ]
    rw [𝓼              ,show f=(f-1)+1 by omega,𝓘                     ]
    simp only [pow_zero,pow_one,Units.inv_mul,𝕊               ,𝕌               ,hU,nsmul_eq_mul,mul_one]
    have hrest:∑ k∈𝒜            (f-1),∑ x:kFˣ,((x⁻¹ : kFˣ):kF)*(x:kF)^(p^(k+1))=0:=by
     refine 𝔟                  fun k hk => ?_
     have hlt:k+1 < f:=by
      have hk':k < f-1:=𝒱.mp                hk
      omega
     set e:=p^(k+1)-1
     have he1:1 ≤ e:=by
      have:p ≤ p^(k+1):=Nat.le_self_pow (by omega) p
      have:=hp.two_le;omega
     have helt:e < q-1:=by
      have:p^(k+1) < p^f:=𝔗                    hp.one_lt hlt
      omega
     have hrew:(∑ x:kFˣ,((x⁻¹ : kFˣ):kF)*(x:kF)^(p^(k+1)))=∑ x:kFˣ,(x:kF)^e:=by
      refine 𝒥                rfl fun x _ => ?_
      have hp1:p^(k+1)=e+1:=by
       have:1 ≤ p^(k+1):=𝓐              _ _ hp.pos;omega
      rw [hp1,pow_succ,mul_comm ((x:kF)^e),← mul_assoc,Units.inv_mul,one_mul]
     rw [hrew]
     obtain ⟨u,hu⟩:=IsCyclic.exists_generator (α:=kFˣ)
     have hord:orderOf u=q-1:=by
      rw [orderOf_eq_card_of_forall_mem_zpowers hu,𝒻                       ,hU]
     have hune:(u:kF)^e≠1:=fun h1=>by
      have hd:=orderOf_dvd_of_pow_eq_one (show u^e=1 from Units.ext (by simpa using h1))
      rw [hord] at hd
      exact absurd (𝓌             (by omega) hd) (by omega)
     have hsh:(u:kF)^e*∑ x:kFˣ,(x:kF)^e=∑ x:kFˣ,(x:kF)^e:=by
      rw [𝒪             ]
      refine 𝓅                 (Equiv.mulLeft u) _ _ fun x=>by
       simp [mul_pow]
     exact (mul_eq_zero.mp (show ((u:kF)^e-1)*∑ x:kFˣ,(x:kF)^e=0 by
      linear_combination hsh)).resolve_left (sub_ne_zero.mpr hune)
    rw [hrest,zero_add]
    have hq0:(q:kF)=0:=by
     change ((p^f:ℕ):kF)=0
     rw [𝔨           ,CharP.cast_eq_zero kF p,zero_pow (by omega)]
    have hq1:((q-1:ℕ):kF)+1=(q:kF):=by
     have:q=(q-1)+1:=by omega
     conv_rhs=>rw [this]
     push_cast;rfl
    rw [hq0] at hq1;linear_combination -hq1
   rw [heval,map_one] at hbZ
   rw [hmk0] at hbZ
   exact zero_ne_one hbZ
  intro hg1_in
  have hπc:π*c1∈PJ^2:=by
   have:=(PJ^2).sub_mem hg1_in hgG;rwa [sub_sub_cancel] at this
  have hcop:IsCoprime (Ideal.span {c1}) (PJ^2):=by
   refine (Ideal.isCoprime_iff_sup_eq.mpr ?_).pow_right
   by_contra hne
   have heq:=hPJm.eq_of_le hne le_sup_right
   exact hg2 (heq.symm▸Ideal.mem_sup_left (Ideal.mem_span_singleton_self c1))
  obtain ⟨a,ha,b,hb,hab⟩:=Ideal.isCoprime_iff_exists.mp hcop
  rw [Ideal.mem_span_singleton] at ha;rcases ha with ⟨a',rfl⟩
  apply hπ_not
  rw [show π=a'*(π*c1)+b*π by
   calc π=(c1*a'+b)*π:=by rw [hab,one_mul]
     _ = _ := by ring]
  exact (PJ^2).add_mem ((PJ^2).mul_mem_left _ hπc) ((PJ^2).mul_mem_right _ hb)
 have hdl:∀ (s:ℕ) (e:Fin f → ℕ),s=∑ j:Fin f,e j → 1 ≤ ∑ j:Fin f,e j*p^j.1 → ∑ j:Fin f,e j*p^j.1 < q-1 → ¬ (PJ^(s+1)∣Ideal.span {g (∑ j:Fin f,e j*p^j.1)}):=by
  intro s
  induction s with
  | zero =>
   intro e hs h1 _
   have hall:∀ j:Fin f,e j=0:=fun j=>𝔩                      ((𝕚                    (fun _ _ => Č           _)
     (𝒴               j)).trans hs.symm.le)
   simp [hall] at h1
  | succ s ih =>
   intro e hs h1 hlt
   obtain ⟨j₀,hj₀⟩:∃ j₀:Fin f,0 < e j₀:=by
    by_contra hall;push Not at hall
    have:∀ j,e j=0:=fun j=>𝔩                      (hall j)
    simp [this] at hs
   rcases eq_or_ne s 0 with rfl | hs0
   ·
    have he1:e j₀=1∧∀ j≠j₀,e j=0:=by
     have hsum:e j₀+∑ j∈𝓀.erase           j₀,e j=1:=by
      rw [𝓏                    _ _ (𝒴               j₀)];exact hs.symm
     refine ⟨by omega,fun j hj=>𝔩                      ?_⟩
     exact (𝕚                    (fun _ _ => Č           _)
      (𝓍.mpr                ⟨hj,𝒴               j⟩)).trans (by omega)
    have hM:∑ j:Fin f,e j*p^j.1=p^j₀.1:=by
     rw [← 𝓏                    _ _ (𝒴               j₀),he1.1,one_mul,𝔟                  fun j hj=>by rw [he1.2 j (𝓍.mp                hj).1,zero_mul],add_zero]
    rw [hM,hfrob j₀.1,zero_add,Ideal.dvd_iff_le,Ideal.span_le,𝓂                       ]
    exact hg9
   ·let e':Fin f → ℕ:=ş               e j₀ (e j₀-1)
    have hs':s=∑ j:Fin f,e' j:=by
     have h1':=(𝓏                    𝓀           e (𝒴               j₀)).symm
     have h2':=(𝓏                    𝓀           e' (𝒴               j₀)).symm
     have her:∑ j∈𝓀.erase           j₀,e' j=∑ j∈𝓀.erase           j₀,e j:=𝒥                rfl fun j hj=>𝖎                     (𝓍.mp                hj).1 _ _
     have hup:e' j₀=e j₀-1:=𝖒                    j₀ (e j₀-1) e
     rw [hup,her] at h2'
     omega
    set M':=∑ j:Fin f,e' j*p^j.1
    have hsplit:∑ j:Fin f,e j*p^j.1=p^j₀.1+M':=by
     dsimp only [M']
     rw [← 𝓏                    _ _ (𝒴               j₀),← 𝓏                    _ (fun j=>e' j*p^j.1) (𝒴               j₀)]
     have her:∑ j∈𝓀.erase           j₀,e' j*p^j.1=∑ j∈𝓀.erase           j₀,e j*p^j.1:=𝒥                rfl fun j hj=>by
       simp [e',𝖎                     (𝓍.mp                hj).1]
     rw [her];simp only [e',𝖒                   ]
     have:e j₀*p^j₀.1=p^j₀.1+(e j₀-1)*p^j₀.1:=by
      cases he:e j₀ with
      | zero=>omega
      | succ k=>simp [𝕲           ,add_comm]
     linarith
    have hM'1:1 ≤ M':=by
     obtain ⟨j₁,hj₁⟩:∃ j₁:Fin f,0 < e' j₁:=by
      by_contra hall;push Not at hall
      have:∀ j,e' j=0:=fun j=>𝔩                      (hall j)
      simp [this] at hs';exact hs0 hs'
     exact le_trans (𝕄           hj₁ (Nat.pow_pos hp.pos))
      (𝕚                    (f:=fun j:Fin f=>e' j*p^j.1)
       (fun _ _ => Č           _) (𝒴               j₁))
    have hjac:=hjacobi (𝓐              _ _ hp.pos) hM'1 (hsplit▸hlt)
    intro hdvdN
    have hbR:PJ^(s+2)∣Ideal.span {g (p^j₀.1)}*Ideal.span {g M'}:=by
     rw [Ideal.span_singleton_mul_span_singleton]
     refine dvd_trans hdvdN ?_
     exact Ideal.dvd_iff_le.mpr
      (Ideal.span_singleton_le_span_singleton.mpr (hsplit.symm▸hjac))
    rw [hfrob j₀.1] at hbR
    have hInot:¬ (PJ^2∣Ideal.span {g 1}):=by
     rwa [Ideal.dvd_iff_le,Ideal.span_le,𝓂                       ]
    have hJnot:=ih e' hs' hM'1 (by omega)
    have hprPJ:Prime PJ:=Ideal.prime_of_isPrime hPJ0 hPJm.isPrime
    have hIr:emultiplicity PJ (Ideal.span {g 1}) ≤ 1:=by
     by_contra hgt;push Not at hgt
     exact hInot (pow_dvd_of_le_emultiplicity (𝓚                      hgt))
    have hJr:emultiplicity PJ (Ideal.span {g M'}) ≤ (s:ℕ∞):=by
     by_contra hgt;push Not at hgt
     exact hJnot (pow_dvd_of_le_emultiplicity (𝓚                      hgt))
    have hPr:=le_emultiplicity_of_pow_dvd hbR
    rw [emultiplicity_mul hprPJ] at hPr
    have hbad:((s+2:ℕ):ℕ∞) ≤ 1+(s:ℕ∞):=hPr.trans (add_le_add hIr hJr)
    norm_cast at hbad;omega
 let d':Fin f → ℕ:=fun j=>p-1-d j
 have hgeom:∑ j:Fin f,(p-1)*p^j.1=q-1:=by
  rw [Fin.sum_univ_eq_sum_range (fun i=>(p-1)*p^i) f]
  dsimp only [q]
  clear * - hp
  induction f with
  | zero=>simp
  | succ k ih =>
   rw [𝓣                    ,ih]
   have h1:1 ≤ p^k:=𝓐              _ _ hp.pos
   have h2:1 ≤ p^(k+1):=𝓐              _ _ hp.pos
   have h3:1 ≤ p:=hp.pos
   zify [h1,h2,h3];rw [pow_succ];ring
 have hf8:∑ j:Fin f,d' j*p^j.1=q-1-N:=by
  have hadd:(∑ j:Fin f,d j*p^j.1)+(∑ j:Fin f,d' j*p^j.1)=q-1:=by
   rw [← hgeom,← 𝓁                     ]
   refine 𝒥                rfl fun j _ => ?_
   rw [← add_mul];congr 1;have:=heO j;dsimp only [d'];omega
  omega
 have hhr:(∑ j:Fin f,d j)+(∑ j:Fin f,d' j)=f*(p-1):=by
  rw [← 𝓁                     ]
  have:∀ j:Fin f,d j+d' j=p-1:=fun j=>by have:=heO j;dsimp only [d'];omega
  simp [this]
 have hnotN:¬ (PJ^(∑ j:Fin f,d j+1)∣Ideal.span {g N}):=by
  simpa [hb4] using hdl _ d rfl (hb4.symm▸hN1) (hb4.symm▸hNlt)
 have hnotN':¬ (PJ^(∑ j:Fin f,d' j+1)∣Ideal.span {g (q-1-N)}):=by
  simpa [hf8] using hdl _ d' rfl (by omega) (by omega)
 have hdX:PJ^(f*(p-1))∣Ideal.span {g N}*Ideal.span {g (q-1-N)}:=by
  rw [Ideal.span_singleton_mul_span_singleton,hnorm hN1 hNlt]
  have hunit:Ideal.span {(χ N (-1):R)*(q:R)}=Ideal.span {(p:R)}^f:=by
   have hqR:(q:R)=(p:R)^f:=by dsimp [q];push_cast;rfl
   rw [Ideal.span_singleton_pow,hqR]
   refine le_antisymm
    (Ideal.span_singleton_le_span_singleton.mpr ⟨(χ N (-1):R),mul_comm _ _⟩)
    (Ideal.span_singleton_le_span_singleton.mpr ⟨(((χ N (-1))⁻¹ : Rˣ):R),?_⟩)
   calc (p:R)^f=((χ N (-1):R)*(((χ N (-1))⁻¹ : Rˣ):R))*(p:R)^f:=by
         rw [← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
     _ = (χ N (-1):R)*(p:R)^f*(((χ N (-1))⁻¹ : Rˣ):R):=by ring
  rw [hunit,mul_comm f (p-1),pow_mul]
  exact pow_dvd_pow_of_dvd hv_p f
 refine ⟨hg_ne hN1 hNlt,?_,hnotN⟩
 have hc2:emultiplicity PJ (Ideal.span {g (q-1-N)}) ≤ (∑ j:Fin f,d' j:ℕ):=by
  by_contra hgt;push Not at hgt
  exact hnotN' (pow_dvd_of_le_emultiplicity (𝓚                      hgt))
 have hc12:((f*(p-1):ℕ):ℕ∞) ≤ emultiplicity PJ (Ideal.span {g N}*Ideal.span {g (q-1-N)}):=le_emultiplicity_of_pow_dvd hdX
 rw [emultiplicity_mul (Ideal.prime_of_isPrime hPJ0 hPJm.isPrime)] at hc12
 refine pow_dvd_of_le_emultiplicity ?_
 by_contra hlt;push Not at hlt
 have h1':emultiplicity PJ (Ideal.span {g N})+1 ≤ (∑ j:Fin f,d j:ℕ):=𝓚                      hlt
 have hbH:emultiplicity PJ (Ideal.span {g N})+emultiplicity PJ (Ideal.span {g (q-1-N)})+1 ≤ ((f*(p-1):ℕ):ℕ∞):=by
  rw [← hhr,𝔶           ]
  calc emultiplicity PJ (Ideal.span {g N})+emultiplicity PJ (Ideal.span {g (q-1-N)})+1
      = (emultiplicity PJ (Ideal.span {g N})+1) +
          emultiplicity PJ (Ideal.span {g (q-1-N)}):=by ac_rfl
    _ ≤ (∑ j:Fin f,d j:ℕ)+(∑ j:Fin f,d' j:ℕ):=add_le_add h1' hc2
 have hsum_bad':1+(emultiplicity PJ (Ideal.span {g N})+emultiplicity PJ (Ideal.span {g (q-1-N)})) ≤ ((f*(p-1):ℕ):ℕ∞):=by
  rwa [add_comm] at hbH
 have hbad:1+((f*(p-1):ℕ):ℕ∞) ≤ ((f*(p-1):ℕ):ℕ∞):=le_trans (add_le_add le_rfl hc12) hsum_bad'
 rw [show (1:ℕ∞)+((f*(p-1):ℕ):ℕ∞)=((1+f*(p-1):ℕ):ℕ∞) by
  push_cast;rfl] at hbad
 have hnat:1+f*(p-1) ≤ f*(p-1):=ĺ.mp           hbad
 omega
noncomputable def classGroupMap {R S:Type*} [CommRing R] [IsDedekindDomain R]
  [CommRing S] [IsDedekindDomain S] (e:R ≃+* S):ClassGroup R →* ClassGroup S :=
 (ClassGroup.mulEquiv e).toMonoidHom
private lemma p57 {R:Type*} [CommRing R] [IsDedekindDomain R]
  (C:ClassGroup R) (bad:Finset (Ideal R))
  (hbad:∀ Q∈bad,Q.IsMaximal∧Q ≠ ⊥) :
  ∃ (J:Ideal R) (hJ:J≠0),(∀ Q∈bad,¬ (J ≤ Q))∧ClassGroup.mk0 ⟨J,mem_nonZeroDivisors_of_ne_zero hJ⟩=C:=by
 classical
 obtain ⟨⟨A,hA_nzd⟩,hA_eq⟩:=ClassGroup.mk0_surjective C⁻¹
 have hA0:A≠0:=nonZeroDivisors.ne_zero hA_nzd
 let nf:=UniqueFactorizationMonoid.normalizedFactors A
 have hcN:nf.prod=A:=associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hA0)
 let S:Finset (Ideal R):=bad ∪ nf.toFinset
 have hS:∀ Q∈S,Q.IsMaximal∧Q ≠ ⊥ := fun Q hQ=>(𝕬.mp                hQ).elim (hbad Q) fun hf =>
  let hp:=UniqueFactorizationMonoid.prime_of_normalized_factor Q (𝓊.mp                     hf)
  ⟨(Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero,hp.ne_zero⟩
 by_cases hSemp:S = ∅
 ·have hA1:(⟨A,hA_nzd⟩:(Ideal R)⁰)=1:=Subtype.ext (by
   have h0:nf=0:=ŝ                                 fun Q hQ=>𝕟                   Q (hSemp▸Finset.mem_union_right _ (𝓊.mpr                     hQ))
   exact hcN.symm.trans (by rw [h0,Ŗ                 ];rfl))
  exact ⟨A,hA0,fun Q hQ=>(𝕟                   Q (hSemp▸𝕕                     _ hQ)).elim,by rw [hA1,map_one] at hA_eq ⊢;exact (inv_eq_one.mp hA_eq.symm).symm⟩
 ·let eOf:Ideal R → ℕ:=fun Q=>Ş              Q nf
  have hπ:∀ Q:S,∃ y:R,y∈Q.1^eOf Q.1∧y∉Q.1^(eOf Q.1+1):=fun ⟨Q,hQ⟩=>Ideal.exists_mem_pow_notMem_pow_succ Q (hS Q hQ).2 (hS Q hQ).1.ne_top (eOf Q)
  have hcop:Pairwise (fun Q₁ Q₂:S=>IsCoprime (Q₁.1^(eOf Q₁.1+1)) (Q₂.1^(eOf Q₂.1+1))):=fun Q₁ Q₂ hne=>(Ideal.isCoprime_iff_sup_eq.mpr
    ((hS Q₁.1 Q₁.2).1.coprime_of_ne (hS Q₂.1 Q₂.2).1 (Subtype.coe_ne_coe.mpr hne))).pow
  obtain ⟨xbar,hx⟩:=Ideal.quotientInfToPiQuotient_surj hcop
   fun Q=>Ideal.Quotient.mk _ (hπ Q).choose
  obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective xbar
  have hxm:∀ Q:S,x - (hπ Q).choose∈Q.1^(eOf Q.1+1):=fun Q=>Ideal.Quotient.eq.mp (congrFun hx Q)
  have hx_in:∀ Q:S,x∈Q.1^eOf Q.1:=fun Q=>by
   simpa using (Q.1^eOf Q.1).add_mem (Ideal.pow_le_pow_right (𝔤           _) (hxm Q)) (hπ Q).choose_spec.1
  have hfS:∀ Q:S,x∉Q.1^(eOf Q.1+1):=fun Q hm=>(hπ Q).choose_spec.2 (by simpa using (Q.1^(eOf Q.1+1)).sub_mem hm (hxm Q))
  obtain ⟨Q₀,hQ₀⟩:=Finset.nonempty_iff_ne_empty.mpr hSemp
  have hx0:x≠0:=fun h0=>hfS ⟨Q₀,hQ₀⟩ (h0▸zero_mem _)
  have hAeq:A=∏ Q∈S,Q^eOf Q:=hcN.symm.trans ((Finset.prod_multiset_count nf).trans
   (Finset.prod_subset Finset.subset_union_right fun Q _ hn=>by
    rw [𝖉.mpr                      (mt 𝓊.mpr                     hn),pow_zero]))
  obtain ⟨J,hJ_eq⟩:A∣Ideal.span {x}:=hAeq▸𝔵                         
   (fun Q₁ h₁ Q₂ h₂ hne=>(Ideal.isCoprime_iff_sup_eq.mpr ((hS Q₁ h₁).1.coprime_of_ne (hS Q₂ h₂).1 hne)).pow)
   fun Q hQ=>Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (𝓂.mpr                        (hx_in ⟨Q,hQ⟩)))
  have hJ0:J≠0:=fun h0=>Ideal.span_singleton_eq_bot.not.mpr hx0 (by simp [hJ_eq,h0])
  refine ⟨J,hJ0,fun Q hQb hJQ=>hfS ⟨Q,𝕕                     _ hQb⟩ ?_,(inv_mul_eq_one.mp ?_).symm⟩
  ·refine (Ideal.dvd_iff_le.mp ?_) (Ideal.mem_span_singleton_self x)
   rw [hJ_eq,pow_succ];exact mul_dvd_mul (hAeq▸𝔅                      _ (𝕕                     _ hQb))
    (Ideal.dvd_iff_le.mpr hJQ)
  ·rw [← hA_eq,← map_mul,show (⟨A,hA_nzd⟩:(Ideal R)⁰)*⟨J,mem_nonZeroDivisors_of_ne_zero hJ0⟩=⟨Ideal.span {x},mem_nonZeroDivisors_of_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hx0)⟩ from Subtype.ext hJ_eq.symm]
   exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨x,rfl⟩
lemma ideal_emult_ne_top {S:Type*} [CommRing S] [IsDedekindDomain S]
  {P I:Ideal S} (_hP0:P ≠ ⊥) (hPtop:P ≠ ⊤) (hI0:I ≠ ⊥) :
  emultiplicity P I ≠ ⊤ := by
 intro htop
 refine hI0 (le_bot_iff.mp fun x hx => ?_)
 rw [← Ideal.iInf_pow_eq_bot_of_isDomain P hPtop,Ideal.mem_iInf]
 intro n
 exact (Ideal.dvd_iff_le.mp (pow_dvd_of_le_emultiplicity (htop▸le_top))) hx
lemma ideal_map_ne_bot_of_inj {R S:Type*} [CommRing R] [CommRing S]
  {f:R →+* S} (hf:𝒹                  f){I:Ideal R} (hI0:I ≠ ⊥) :
  Ideal.map f I ≠ ⊥ := by
 obtain ⟨x,hx,hx0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hI0
 exact fun h=>hx0 (hf (by rw [map_zero];exact Ideal.mem_bot.mp (h▸Ideal.mem_map_of_mem f hx)))
lemma ideal_le_ramificationIdx {R S:Type*} [CommRing R] [CommRing S]
  [IsDedekindDomain S] [Algebra R S]{p:Ideal R}{P:Ideal S} [hPm:P.IsMaximal]
  (hP0:P ≠ ⊥){k:ℕ} (hd:P^k∣Ideal.map (algebraMap R S) p)
  (hmap0:Ideal.map (algebraMap R S) p ≠ ⊥) :
  k ≤ Ideal.ramificationIdx' p P:=by
 have hfin:=ideal_emult_ne_top hP0 hPm.ne_top hmap0
 refine le_csSup ⟨(emultiplicity P (Ideal.map (algebraMap R S) p)).toNat,fun n hn => ?_⟩
  (Ideal.dvd_iff_le.mp hd)
 have hle:=le_emultiplicity_of_pow_dvd (Ideal.dvd_iff_le.mpr hn)
 rw [← ENat.natCast_toNat hfin] at hle
 exact ENat.natCast_le_natCast.mp hle
private lemma p58 {E:Type*} [Field E]{ζ:E}{n:ℕ} (hn:2 ≤ n)
  (hζ:IsPrimitiveRoot ζ n) :
  ∏ j∈𝒳          1 (n-1),(1-ζ^j)=(n:E):=by
 classical
 have hpoly:(∏ j∈𝒜            n,(𝒬           -𝒞            (ζ^j)))=𝒬           ^n-1:=by
  have hdvd:(∏ j∈𝒜            n,(𝒬           -𝒞            (ζ^j)))∣(𝒬           ^n-1:Polynomial E):=by
   rw [← Ĕ                 (f:=fun z=>𝒬           -𝒞            z) hζ.injOn_pow]
   refine 𝔵                          (fun x _ y _ hxy=>𝕘                                   𝖏                     hxy) fun z hz => ?_
   obtain ⟨j,_,rfl⟩:=𝔪.mp                hz
   rw [𝕷                        ,𝔞.def                ,𝓽                  ,𝓖                  ,𝔇                ,← pow_mul,mul_comm,pow_mul,hζ.pow_eq_one,one_pow,𝔬                  ,sub_self]
  have hmL:=𝕣                              (𝒜            n) _
   (fun j _ => 𝔔                        (ζ^j))
  have hmR:(𝒬           ^n-1:Polynomial E).Monic:=𝕦                            1 (by omega)
  obtain ⟨r0,hr0⟩:=hdvd
  have hiC:r0≠0:=fun h=>hmR.ne_zero (by simp [hr0,h])
  have hdeg:r0.natDegree=0:=by
   have hm:=𝕹                        hmL.ne_zero hiC
   have hdL:(∏ j∈𝒜            n,(𝒬           -𝒞            (ζ^j))).natDegree=n:=by
    rw [𝕛                                  _ _ (fun j _ => 𝔔                        _)]
    simp only [𝕥                           ,𝕊               ,ĕ                ,smul_eq_mul,mul_one]
   have hdR:(𝒬           ^n-1:Polynomial E).natDegree=n:=𝔢                                (n:=n) (r:=(1:E))
   rw [← hr0,hdL,hdR] at hm;omega
  rw [𝕖                                    hdeg] at hr0
  have hlc:=congrArg 𝕾                       hr0
  rw [hmR.leadingCoeff,𝕩                          ,hmL.leadingCoeff,one_mul,𝕶                        ] at hlc
  rw [hr0,← hlc,map_one,mul_one]
 have hsp:𝒜            n=insert 0 (𝒳          1 (n-1)):=by
  ext j;simp only [𝒱               ,𝓧                ,𝒽             ];omega
 rw [hsp,𝓉                  (by simp),pow_zero,map_one] at hpoly
 have hgeom:(𝒬           -1)*(∑ j∈𝒜            n,(𝒬           :Polynomial E)^j)=𝒬           ^n-1:=by rw [mul_comm];exact geom_sum_mul 𝒬            n
 have heq:=mul_left_cancel₀ (𝔱                          (1:E)) (hpoly.trans hgeom.symm)
 have hev:=congrArg (𝔖               (1:E)) heq
 simpa [𝖇                   ,𝔑                        ] using hev
lemma autEquivPow_symm_zeta (E:Type*) [Field E] [NumberField E]{n:ℕ} [NeZero n]
  [IsCyclotomicExtension {n} ℚ E] (hirr:Irreducible (𝒩                     n ℚ))
  (u:(ZMod n)ˣ) :
  (IsCyclotomicExtension.autEquivPow E hirr).symm u (IsCyclotomicExtension.zeta n ℚ E)=(IsCyclotomicExtension.zeta n ℚ E)^(u:ZMod n).val:=by
 let σ:=(IsCyclotomicExtension.autEquivPow E hirr).symm u
 have hζ:=IsCyclotomicExtension.zeta_spec n ℚ E
 have h1:hζ.autToPow ℚ σ=u:=(IsCyclotomicExtension.autEquivPow E hirr).apply_symm_apply u
 have h2:=hζ.autToPow_spec ℚ σ
 rw [h1] at h2;exact h2.symm
lemma ideal_emult_self {R:Type*} [CommRing R] [IsDedekindDomain R]
  {P:Ideal R} (hP0:P ≠ ⊥) (hP1:P ≠ ⊤):emultiplicity P P=1:=by
 refine le_antisymm ?_ (le_emultiplicity_of_pow_dvd (by rw [pow_one]))
 by_contra hlt
 have hge:((2:ℕ):ℕ∞) ≤ emultiplicity P P:=𝓚                      (lt_of_not_ge hlt)
 obtain ⟨w,hw⟩:=pow_dvd_of_le_emultiplicity hge
 have hmul:P=P*(P*w):=by rwa [pow_two,mul_assoc] at hw
 by_cases hpw:P*w = ⊤
 ·have h1w:(1:R)∈P*w:=by rw [hpw];trivial
  have h1P:(1:R)∈P:=(@Ideal.mul_le_left R _ P w) h1w
  exact hP1 ((Ideal.eq_top_iff_one P).mpr h1P)
 ·obtain ⟨Q,hQm,hle⟩:=Ideal.exists_le_maximal (P*w) hpw
  have hpw0:P*w ≠ ⊥ := fun h=>hP0 (by rw [hmul,h,Submodule.mul_bot])
  have hQ0:Q ≠ ⊥ := fun h=>hpw0 (le_bot_iff.mp (h▸hle))
  have hf1:=ideal_emult_ne_top hQ0 hQm.ne_top hP0
  have hf2:=ideal_emult_ne_top hQ0 hQm.ne_top hpw0
  have he:(emultiplicity Q P).toNat=(emultiplicity Q P).toNat+(emultiplicity Q (P*w)).toNat:=by
   conv_lhs=>rw [hmul]
   rw [emultiplicity_mul (Ideal.prime_of_isPrime hQ0 hQm.isPrime),ENat.toNat_add hf1 hf2]
  have hpos:1 ≤ (emultiplicity Q (P*w)).toNat:=ENat.natCast_le_natCast.mp (by
   rw [ENat.natCast_toNat hf2]
   exact le_emultiplicity_of_pow_dvd (by rw [pow_one];exact Ideal.dvd_iff_le.mpr hle))
  omega
lemma ideal_eq_of_emult_toNat {R:Type*} [CommRing R] [IsDedekindDomain R]
  {A B:Ideal R} (hA:A≠0) (hB:B≠0)
  (heq:∀ Q:Ideal R,Q.IsMaximal → (emultiplicity Q A).toNat=(emultiplicity Q B).toNat):A=B:=by
 classical
 have hms:∀ M:Multiset (Ideal R),M.prod=∏ Q∈M.toFinset,Q^M.count Q:=fun M=>by
  refine Ŝ                     M (by simp) fun a s ih => ?_
  rw [ŗ                 ,ih,Ŕ                     ]
  by_cases ha:a∈s.toFinset
  ·rw [Finset.insert_eq_of_mem ha,← 𝖚                     s.toFinset _ ha,← 𝖚                     s.toFinset (fun Q=>Q^(a ::ₘ s).count Q) ha,𝖂                       ,pow_succ',← mul_assoc]
   congr 1;refine 𝓒                 rfl fun b hb => ?_
   rw [𝕿                         (𝓍.mp                hb).1]
  ·rw [𝓉                  ha,𝖂                       ,𝖉.mpr                      (fun h=>ha (𝓊.mpr                     h)),pow_one]
   congr 1;refine 𝓒                 rfl fun b hb => ?_
   rw [𝕿                         (fun h:b=a=>ha (h▸hb))]
 have hdvd:∀ {X Y:Ideal R},X≠0 → Y≠0 → (∀ Q:Ideal R,Q.IsMaximal → (emultiplicity Q X).toNat ≤ (emultiplicity Q Y).toNat) → X∣Y:=by
  intro X Y hX hY hle
  set M:=UniqueFactorizationMonoid.normalizedFactors X
  have hfac:X=∏ Q∈M.toFinset,Q^M.count Q:=(associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hX)).symm.trans (hms M)
  have hmd:∀ Q∈M.toFinset,Q.IsMaximal∧Q^M.count Q∣Y:=fun Q hQ=>by
   have pQ:=UniqueFactorizationMonoid.prime_of_normalized_factor Q (𝓊.mp                     hQ)
   have hQm:Q.IsMaximal:=(Ideal.isPrime_of_prime pQ).isMaximal pQ.ne_zero
   have hfinX:=ideal_emult_ne_top pQ.ne_zero hQm.ne_top hX
   have hfinY:=ideal_emult_ne_top pQ.ne_zero hQm.ne_top hY
   have hkX:Q^M.count Q∣X:=hfac.symm▸𝔅                      _ hQ
   have h1:M.count Q ≤ (emultiplicity Q X).toNat:=ENat.natCast_le_natCast.mp
    (by rw [ENat.natCast_toNat hfinX];exact le_emultiplicity_of_pow_dvd hkX)
   have h2:((M.count Q:ℕ):ℕ∞) ≤ ((emultiplicity Q Y).toNat:ℕ∞):=ENat.natCast_le_natCast.mpr (h1.trans (hle Q hQm))
   exact ⟨hQm,pow_dvd_of_le_emultiplicity (by rwa [ENat.natCast_toNat hfinY] at h2)⟩
  have hind:∀ T:Finset (Ideal R),(∀ Q∈T,Q.IsMaximal∧Q^M.count Q∣Y) → (∏ Q∈T,Q^M.count Q)∣Y:=by
   intro T;refine 𝓛                   T (fun _ => one_dvd Y) fun Q T hQT ih hT => ?_
   rw [𝓉                  hQT]
   have hcop:IsCoprime (Q^M.count Q) (∏ P∈T,P^M.count P):=IsCoprime.prod_right fun P hP=>(Ideal.isCoprime_iff_sup_eq.mpr ((hT Q (𝓵                      Q T)).1.coprime_of_ne
      (hT P (𝓮                        hP)).1 (fun h=>hQT (h▸hP)))).pow
   exact hcop.mul_dvd (hT Q (𝓵                      Q T)).2
    (ih fun P hP=>hT P (𝓮                        hP))
  rw [hfac];exact hind M.toFinset hmd
 exact le_antisymm (Ideal.dvd_iff_le.mp (hdvd hB hA fun Q hQ=>(heq Q hQ).ge))
  (Ideal.dvd_iff_le.mp (hdvd hA hB fun Q hQ=>(heq Q hQ).le))
private lemma p59 {p f:ℕ} (hp:𝓩         p)
  (kF:Type*) [Field kF] [Fintype kF] [DecidableEq kF] [CharP kF p] [Algebra (ZMod p) kF]
  (hai:𝓭            kF=p^f)
  (F:Type*) [Field F] [NumberField F]
  (zFp_O:𝓞 F) (hzFp:IsPrimitiveRoot (zFp_O:F) p)
  (μUnit:(𝓞 F)ˣ) (hμ_pow:μUnit^(p^f-1)=1)
  (hμ_ne:∀ {j:ℕ},1 ≤ j → j < p^f-1 → ((μUnit^j:(𝓞 F)ˣ):𝓞 F)≠1)
  (ω:kFˣ →* (𝓞 F)ˣ)
  (hω_gen:∃ x:kFˣ,ω x=μUnit)
  (QJF:Ideal (𝓞 F)) [hQJFm:QJF.IsMaximal] (haV:(p:𝓞 F)∉QJF)
  {M:ℕ} (hM1:1 ≤ M) (hMlt:M < p^f-1) :
  (- ∑ x:kFˣ,((ω x^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)*zFp_O^(𝓆             (ZMod p) kF (x:kF)).val)∉QJF:=by
 classical
 have hpfact:Fact (𝓩         p):=⟨hp⟩
 set q:ℕ:=p^f
 let ε:kF → 𝓞 F:=fun a=>zFp_O^(𝓆             (ZMod p) kF a).val
 have hfm:zFp_O^p=1:=Subtype.ext hzFp.pow_eq_one
 have hε0:ε 0=1:=by simp [ε]
 have hε_add:∀ a b:kF,ε (a+b)=ε a*ε b:=fun a b=>by
  dsimp only [ε];rw [map_add,ı           ]
  set s:=(𝓆             (ZMod p) kF a).val+(𝓆             (ZMod p) kF b).val
  have h1:zFp_O^s=zFp_O^(s % p):=by
   conv_lhs=>rw [← 𝒶               s p,pow_add,pow_mul,hfm,one_pow,mul_one]
  rw [← h1,pow_add]
 obtain ⟨a₀,ha₀⟩:=𝖆                        (ZMod p) kF 1
 have hεa₀_ne:ε a₀≠1:=fun h1=>hzFp.ne_one hp.one_lt (by
   have h2:((zFp_O^(𝓆             (ZMod p) kF a₀).val:𝓞 F):F)=1 :=
    congrArg (Subtype.val:𝓞 F → F) h1
   rw [ha₀,𝓾           ] at h2;simpa using h2)
 have hε_all:∑ a:kF,ε a=0:=by
  have hsh:∑ a:kF,ε a=ε a₀*∑ a:kF,ε a:=by
   rw [𝒪             ]
   exact (𝓅                 (Equiv.addLeft a₀) _ _ fun a=>(hε_add a₀ a).symm).symm
  have h0:(ε a₀-1)*∑ a:kF,ε a=0:=by rw [sub_mul,one_mul,← hsh,sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hεa₀_ne)
 have hε_units:∑ x:kFˣ,ε (x:kF) = -1:=by
  have hsp:(∑ a:kF,ε a)=ε 0+∑ a∈𝓀.erase           (0:kF),ε a:=(𝓏                    _ _ (𝒴               0)).symm
  have hbij:∑ x:kFˣ,ε (x:kF)=∑ a∈𝓀.erase           (0:kF),ε a:=𝔒              (fun x _ => (x:kF))
    (fun x _ => 𝓍.mpr                ⟨x.ne_zero,𝒴               _⟩)
    (fun _ _ _ _ h=>Units.ext h)
    (fun a ha=>⟨Units.mk0 a (𝓍.mp                ha).1,𝒴               _,rfl⟩)
    (fun _ _ => rfl)
  rw [hbij];rw [hε_all,hε0] at hsp;linear_combination -hsp
 have hχ_orth:∑ x:kFˣ,((ω x^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)=0:=by
  obtain ⟨x₀,hx₀⟩:=hω_gen
  have hne1:((ω x₀^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)≠1:=by
   rw [hx₀]
   have hpow:μUnit^(-(M:ℤ))=μUnit^(q-1-M):=by
    apply mul_left_cancel (a:=μUnit^M)
    rw [← zpow_natCast μUnit M,← zpow_add,add_neg_cancel,zpow_zero,zpow_natCast,← pow_add,show M+(q-1-M)=q-1 by omega,hμ_pow]
   rw [hpow];exact hμ_ne (by omega) (by omega)
  have hsh:(∑ x:kFˣ,((ω x^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F))=((ω x₀^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)*∑ x:kFˣ,((ω x^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F):=by
   rw [𝒪             ]
   refine (𝓅                 (Equiv.mulLeft x₀) _ _ fun x => ?_).symm
   symm;change ((ω (x₀*x)^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F) = _
   rw [map_mul,mul_zpow,Units.val_mul]
  exact (mul_eq_zero.mp (show (((ω x₀^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)-1) * _ = 0 by
   rw [sub_mul,one_mul,← hsh,sub_self])).resolve_left (sub_ne_zero.mpr hne1)
 let gF:ℕ → 𝓞 F:=fun N => - ∑ x:kFˣ,((ω x^(-(N:ℤ)):(𝓞 F)ˣ):𝓞 F)*ε (x:kF)
 have hprod:gF M*gF (q-1-M)=((ω (-1)^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)*(q:𝓞 F):=by
  have hinv:∀ y:kFˣ,ω y^(-((q-1-M:ℕ):ℤ))=(ω y^(-(M:ℤ)))⁻¹ := fun y=>by
   have hy1:ω y^(q-1)=1:=by
    have hcy:𝓭            kFˣ=q-1:=by rw [𝔛                 ,hai]
    rw [← map_pow,← hcy,pow_card_eq_one,map_one]
   apply mul_left_cancel (a:=ω y^(-(M:ℤ)))
   rw [mul_inv_cancel,← zpow_add,show -(M:ℤ) + -((q-1-M:ℕ):ℤ) = -((q-1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,hy1,inv_one]
  have hexp:gF M*gF (q-1-M)=∑ y:kFˣ,∑ x:kFˣ,(((ω x^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)*ε x)*(((ω y^(-((q-1-M:ℕ):ℤ)):(𝓞 F)ˣ):𝓞 F)*ε y):=by
   dsimp only [gF];rw [neg_mul_neg,𝔥             ]
   simp_rw [𝒪             ];exact 𝓼              
  have hstep1:(∑ y:kFˣ,∑ x:kFˣ,(((ω x^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)*ε x)*(((ω y^(-((q-1-M:ℕ):ℤ)):(𝓞 F)ˣ):𝓞 F)*ε y))=∑ z:kFˣ,((ω z^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)*∑ y:kFˣ,ε (((z:kF)+1)*y):=by
   refine (𝒥                rfl fun y _ => (𝓅                 (Equiv.mulRight y)
     (fun z:kFˣ=>((ω z^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)*ε (((z:kF)+1)*y))
     _ fun z => ?_).symm).trans ?_
   ·dsimp only [Equiv.coe_mulRight];rw [hinv y]
    have hc1:((ω (z*y)^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)*((((ω y^(-(M:ℤ)))⁻¹ : (𝓞 F)ˣ):𝓞 F))=((ω z^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F):=by
     rw [map_mul,mul_zpow,← Units.val_mul,mul_inv_cancel_right]
    have he1:ε ↑(z*y)*ε y=ε (((z:kF)+1)*y):=by
     rw [← hε_add];congr 1;simp [add_mul]
    symm
    calc ((ω (z*y)^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)*ε ↑(z*y) *
            ((((ω y^(-(M:ℤ)))⁻¹ : (𝓞 F)ˣ):𝓞 F)*ε y)
        = (((ω (z*y)^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F) *
            (((ω y^(-(M:ℤ)))⁻¹ : (𝓞 F)ˣ):𝓞 F))*(ε ↑(z*y)*ε y) :=
          mul_mul_mul_comm _ _ _ _
      _ = ((ω z^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)*ε (((z:kF)+1)*y):=by rw [hc1,he1]
   ·rw [𝓼              ]
    exact 𝒥                rfl fun z _ => (𝒪              _ _ _).symm
  rw [hexp,hstep1]
  have hstep2:∀ z:kFˣ,(∑ y:kFˣ,ε (((z:kF)+1)*y))=if z = -1 then ((q-1:ℕ):𝓞 F) else -1:=fun z=>by
   split_ifs with hz
   ·subst hz;simp [hε0,𝔛                 ,hai]
   ·let uz:kFˣ:=Units.mk0 ((z:kF)+1) fun h=>hz (Units.ext (show (z:kF) = -1 by linear_combination h))
    rw [show (∑ y:kFˣ,ε (((z:kF)+1)*y))=∑ w:kFˣ,ε w from 𝓅                 (Equiv.mulLeft uz) _ _ fun _ => rfl,hε_units]
  simp_rw [hstep2]
  have hq_sp:(q:𝓞 F)=((q-1:ℕ):𝓞 F)+1:=by
   have hq1:q-1+1=q:=by omega
   calc (q:𝓞 F)=((q-1+1:ℕ):𝓞 F):=by rw [hq1]
     _ = ((q-1:ℕ):𝓞 F)+1:=by push_cast;rfl
  have h1:=(𝓏                    𝓀          
   (fun z:kFˣ=>((ω z^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)*if z = -1 then ((q-1:ℕ):𝓞 F) else -1) (𝒴               (-1:kFˣ))).symm
  have h2:=(𝓏                    𝓀          
   (fun z:kFˣ=>((ω z^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)) (𝒴               (-1:kFˣ))).symm
  have h3:∑ z∈𝓀.erase           (-1:kFˣ),((ω z^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)*(if z = -1 then ((q-1:ℕ):𝓞 F) else -1) = -(∑ z∈𝓀.erase           (-1:kFˣ),((ω z^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)):=by
   rw [← 𝓴                     ]
   exact 𝒥                rfl fun z hz=>by rw [if_neg (𝓍.mp                hz).1];ring
  rw [hχ_orth] at h2
  have h2' : -(∑ z∈𝓀.erase           (-1:kFˣ),((ω z^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F))=((ω (-1)^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F):=by linear_combination h2
  rw [h1,if_pos rfl,h3,h2',hq_sp];ring
 intro hmem
 have hdB:((ω (-1)^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)*(q:𝓞 F)∈QJF:=hprod▸QJF.mul_mem_right _ hmem
 have hhH:(p:𝓞 F)^f∈QJF:=by
  have:=QJF.mul_mem_left (((ω (-1)^(-(M:ℤ)))⁻¹ : (𝓞 F)ˣ):𝓞 F) hdB
  rw [← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul] at this
  simpa [q] using this
 exact haV (hQJFm.isPrime.mem_of_pow_mem f hhH)
private lemma p60 {m:ℕ} [NeZero m] (hm:2 ≤ m)
  (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
  (ho:Irreducible (𝒩                     m ℚ))
  (pJ:Ideal (𝓞 K)) [hpJm:pJ.IsMaximal]
  {p:ℕ} (hp:𝓩         p) (hpm:¬ (p∣m)) (hpcop:p.Coprime m)
  [hlo_p:pJ.LiesOver (Ideal.span {(p:ℤ)})]
  (h6:(p:𝓞 K)∈pJ)
  (haH:(Ideal.span {(p:ℤ)}) ≠ ⊥)
  [(Ideal.span {(p:ℤ)}).IsMaximal]
  (haw:Ideal.inertiaDeg' (Ideal.span {(p:ℤ)}) pJ=orderOf (𝒦                  p hpcop))
  (c:ℕ)
  (qJ:Ideal (𝓞 K)) [hqJm:qJ.IsMaximal] (hqJ0:qJ ≠ ⊥)
  (ua:(ZMod m)ˣ)
  (haS:qJ=Ideal.map (RingOfIntegers.mapRingEquiv
   ((if ha:(ua:ZMod m).val.Coprime m then
     (IsCyclotomicExtension.autEquivPow K ho).symm (𝒦                  _ ha)
    else 1)⁻¹).toRingEquiv).toRingHom pJ) :
  (emultiplicity qJ
   (∏ b∈(𝒜            m).filter (fun b=>b.Coprime m),(Ideal.map (RingOfIntegers.mapRingEquiv
     ((if hb:b.Coprime m then
       (IsCyclotomicExtension.autEquivPow K ho).symm (𝒦                  b hb)
      else 1)⁻¹).toRingEquiv).toRingHom pJ)^((c*b)/m))).toNat =
   ∑ i∈𝒜            (orderOf (𝒦                  p hpcop)),(c*((p^i*(ua:ZMod m).val) % m))/m:=by
 classical
 have hpfact:Fact (𝓩         p):=⟨hp⟩
 have:IsGalois ℚ K:=IsCyclotomicExtension.isGalois {m} ℚ K
 let autK:(ZMod m)ˣ →* Gal(K/ℚ):=(IsCyclotomicExtension.autEquivPow K ho).symm.toMonoidHom
 let actK:Gal(K/ℚ) → (𝓞 K ≃+* 𝓞 K):=fun σ=>RingOfIntegers.mapRingEquiv σ.toRingEquiv
 let sOf:ℕ → Gal(K/ℚ):=fun b=>if hb:b.Coprime m then autK (𝒦                  b hb) else 1
 set zK:K:=IsCyclotomicExtension.zeta m ℚ K
 have hzK:IsPrimitiveRoot zK m:=IsCyclotomicExtension.zeta_spec m ℚ K
 have hsOf_ζ:∀ {b:ℕ},b.Coprime m → sOf b zK=zK^b:=fun {b} hb=>by
  simp only [sOf,dif_pos hb,autK,MulEquiv.toMonoidHom_eq_coe,MonoidHom.coe_coe]
  rw [autEquivPow_symm_zeta K ho,𝔧                     ,𝒷               ]
  conv_rhs=>rw [← 𝒶               b m,pow_add,pow_mul,hzK.pow_eq_one,one_pow,mul_one]
 let kF:=𝓞 K ⧸ pJ
 let _ : Field kF:=Ideal.Quotient.field pJ
 have heN:CharP kF p:=by
  refine (CharP.charP_iff_prime_eq_zero hp).mpr ?_
  change Ideal.Quotient.mk pJ (p:𝓞 K)=0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h6
 let up:(ZMod m)ˣ:=𝒦                  p hpcop
 set f:ℕ:=orderOf up
 have hc6:1 ≤ f:=Nat.succ_le_of_lt (orderOf_pos up)
 set a:ℕ:=(ua:ZMod m).val
 change qJ=Ideal.map (actK (sOf a)⁻¹).toRingHom pJ at haS
 have hal:a.Coprime m:=𝓜                         ua
 let Sm:Finset ℕ:=(𝒜            m).filter (fun b=>b.Coprime m)
 have hprqJ:Prime qJ:=Ideal.prime_of_isPrime hqJ0 hqJm.isPrime
 have haB:∀ (Q:Ideal (𝓞 K)) [hQm:Q.IsMaximal] (hQ0:Q ≠ ⊥)
   {A B:Ideal (𝓞 K)} (hA:A≠0) (hB:B≠0),
   (emultiplicity Q (A*B)).toNat=(emultiplicity Q A).toNat+(emultiplicity Q B).toNat:=by
  intro Q hQm hQ0 A B hA hB
  rw [emultiplicity_mul (Ideal.prime_of_isPrime hQ0 hQm.isPrime),ENat.toNat_add (ideal_emult_ne_top hQ0 hQm.ne_top hA) (ideal_emult_ne_top hQ0 hQm.ne_top hB)]
 change (emultiplicity qJ (∏ b∈Sm,(Ideal.map (actK (sOf b)⁻¹).toRingHom pJ)^((c*b)/m))).toNat=∑ i∈𝒜            f,(c*((p^i*a) % m))/m
 have hcY:∀ u:(ZMod m)ˣ,Ideal.map (actK (autK u)).toRingHom pJ=pJ ↔ u∈Subgroup.zpowers up:=by
  let stab:Subgroup (ZMod m)ˣ:={
    carrier:={u | Ideal.map (actK (autK u)).toRingHom pJ=pJ}
    one_mem':=by
     change Ideal.map (actK (autK 1)).toRingHom pJ=pJ
     have hc':(actK (autK 1)).toRingHom=RingHom.id (𝓞 K):=RingHom.ext fun x=>Subtype.ext (by rw [map_one];rfl)
     rw [hc',Ideal.map_id]
    mul_mem':=fun {u₁ u₂} h₁ h₂=>by
     change Ideal.map (actK (autK (u₁*u₂))).toRingHom pJ=pJ
     have hc':(actK (autK (u₁*u₂))).toRingHom=(actK (autK u₁)).toRingHom.comp (actK (autK u₂)).toRingHom:=RingHom.ext fun x=>Subtype.ext (by rw [map_mul];rfl)
     rw [hc',← Ideal.map_map,h₂,h₁]
    inv_mem':=fun {u} hu=>by
     have:=congrArg (Ideal.map (actK (autK u⁻¹)).toRingHom) hu.symm
     rw [Ideal.map_map] at this
     have hc':(actK (autK u⁻¹)).toRingHom.comp (actK (autK u)).toRingHom=RingHom.id (𝓞 K):=RingHom.ext fun x=>Subtype.ext (by
       change (autK u⁻¹) ((autK u) x.1)=x.1
       rw [← AlgEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one];rfl)
     rwa [hc',Ideal.map_id] at this }
  have hgw:up∈stab:=by
   have hhc:∀ x:𝓞 K,actK (autK up) x-x^p∈pJ:=by
    have hadj:𝕗              ℤ ({hzK.toInteger}:Set (𝓞 K)) = ⊤ := IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hzK
    intro x
    have hhV:x∈𝕗              ℤ ({hzK.toInteger}:Set (𝓞 K)):=hadj.symm▸𝕵              
    refine Algebra.adjoin_induction
     (fun y hy=>by
      rw [𝔐.mp                     hy]
      have:actK (autK up) hzK.toInteger=hzK.toInteger^p:=Subtype.ext (by
        have h1:autK up=sOf p:=by simp [sOf,hpcop,up]
        have h2:(hzK.toInteger^p:𝓞 K).1=zK^p:=rfl
        change (autK up) zK=(hzK.toInteger^p:𝓞 K).1
        rw [h1,h2];exact hsOf_ζ hpcop)
      rw [this,sub_self];exact pJ.zero_mem)
     (fun z=>by
      have hfix:actK (autK up) (algebraMap ℤ (𝓞 K) z)=algebraMap ℤ (𝓞 K) z:=by
       simp [actK]
      rw [hfix]
      have hd:(p:ℤ)∣(z-z^p):=by
       rw [← 𝓔                                ,Int.cast_sub,Int.cast_pow,ZMod.pow_card,sub_self]
      obtain ⟨k,hk⟩:=hd
      have hzk:(z:𝓞 K) - (z:𝓞 K)^p=(p:𝓞 K)*(k:𝓞 K):=by
       exact_mod_cast hk
      change (z:𝓞 K) - (z:𝓞 K)^p∈pJ
      rw [hzk];exact pJ.mul_mem_right (k:𝓞 K) h6)
     (fun x₁ x₂ _ _ ih₁ ih₂=>by
      have hmk:Ideal.Quotient.mk pJ ((x₁+x₂)^p)=Ideal.Quotient.mk pJ (x₁^p+x₂^p):=by
       simp only [map_pow,map_add,add_pow_char]
      have hiu:x₁^p+x₂^p - (x₁+x₂)^p∈pJ:=Ideal.Quotient.eq.mp hmk.symm
      rw [map_add,show actK (autK up) x₁+actK (autK up) x₂ - (x₁+x₂)^p=(actK (autK up) x₁-x₁^p)+(actK (autK up) x₂-x₂^p)+(x₁^p+x₂^p - (x₁+x₂)^p) by ring]
      exact pJ.add_mem (pJ.add_mem ih₁ ih₂) hiu)
     (fun x₁ x₂ _ _ ih₁ ih₂=>by
      rw [map_mul,mul_pow,show actK (autK up) x₁*actK (autK up) x₂-x₁^p*x₂^p=(actK (autK up) x₁-x₁^p)*actK (autK up) x₂+x₁^p*(actK (autK up) x₂-x₂^p) by ring]
      exact pJ.add_mem (pJ.mul_mem_right _ ih₁) (pJ.mul_mem_left _ ih₂))
     hhV
   have hle:Ideal.map (actK (autK up)).toRingHom pJ ≤ pJ:=by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have h1:=hhc x
    have h2:x^p∈pJ:=Ideal.pow_mem_pow hx p |>
     Ideal.pow_le_self hp.ne_zero
    have:=pJ.add_mem h1 h2;rwa [sub_add_cancel] at this
   exact (Ideal.map_isMaximal_of_equiv (actK (autK up))).eq_of_le hpJm.ne_top hle
  have hhe:Subgroup.zpowers up ≤ stab:=Subgroup.zpowers_le.mpr hgw
  have hde:𝓠        (Subgroup.zpowers up)=f:=Nat.card_zpowers up
  have hdf:𝓠        stab=f:=by
   let _ : Algebra (ℤ ⧸ Ideal.span {(p:ℤ)}) kF:=Ideal.Quotient.algebraQuotientOfLEComap hlo_p.over.le
   have heqv:stab ≃ MulAction.stabilizer Gal(K/ℚ) pJ:={
     toFun:=fun u=>⟨autK u.1,u.2⟩
     invFun:=fun σ=>⟨IsCyclotomicExtension.autEquivPow K ho σ.1,by
      have h1:autK (IsCyclotomicExtension.autEquivPow K ho σ.1)=σ.1:=(IsCyclotomicExtension.autEquivPow K ho).symm_apply_apply σ.1
      change Ideal.map (actK (autK _)).toRingHom pJ=pJ
      rw [h1];exact σ.2⟩
     left_inv:=fun u=>Subtype.ext
      ((IsCyclotomicExtension.autEquivPow K ho).apply_symm_apply u.1)
     right_inv:=fun σ=>Subtype.ext
      ((IsCyclotomicExtension.autEquivPow K ho).symm_apply_apply σ.1) }
   let _ : Algebra (ℤ ⧸ Ideal.span {(p:ℤ)}) kF:=Ideal.Quotient.algebraQuotientOfLEComap hlo_p.over.le
   let sh:=Ideal.Quotient.stabilizerHom pJ (Ideal.span {(p:ℤ)}) Gal(K/ℚ)
   have heV:𝒾                   sh:=Ideal.Quotient.stabilizerHom_surjective Gal(K/ℚ) (Ideal.span {(p:ℤ)}) pJ
   have hgb:𝒹                  sh:=by
    rw [← MonoidHom.ker_eq_bot_iff,Subgroup.eq_bot_iff_forall]
    intro g hg
    apply Subtype.ext
    let ug:=IsCyclotomicExtension.autEquivPow K ho g.1
    suffices ug=1 by
     have h1:=congrArg (IsCyclotomicExtension.autEquivPow K ho).symm this
     rw [(IsCyclotomicExtension.autEquivPow K ho).symm_apply_apply,map_one] at h1
     exact h1
    by_contra hug
    set k:=(ug:ZMod m).val
    have:Nontrivial (ZMod m):=ZMod.nontrivial_iff.mpr (by omega)
    have hk1:1 ≤ k:=𝒿                  fun h0=>ug.ne_zero
     ((𝒯                     (ug:ZMod m)).symm.trans
      ((congrArg (𝕰       :ℕ → ZMod m) h0).trans 𝔯            ))
    have hklt:k < m:=𝓪           _
    have hgζ:actK g.1 hzK.toInteger-hzK.toInteger∈pJ:=Ideal.Quotient.eq.mp (AlgEquiv.congr_fun hg (Ideal.Quotient.mk pJ hzK.toInteger))
    have hgζ_pow:actK g.1 hzK.toInteger=hzK.toInteger^k:=by
     apply Subtype.ext
     have h1:=autEquivPow_symm_zeta K ho ug
     rw [(IsCyclotomicExtension.autEquivPow K ho).symm_apply_apply] at h1
     exact h1
    rw [hgζ_pow] at hgζ
    have h1sub:1-hzK.toInteger^(k-1)∈pJ:=by
     have hfac:hzK.toInteger^k-hzK.toInteger = -(hzK.toInteger*(1-hzK.toInteger^(k-1))):=by
      rw [mul_sub,mul_one,← pow_succ',show k-1+1=k by omega];ring
     rw [hfac] at hgζ
     have hneg:=pJ.neg_mem hgζ;rw [neg_neg] at hneg
     rcases hpJm.isPrime.mem_or_mem hneg with hzm | h1m
     ·have hpow1:hzK.toInteger^m=1:=Subtype.ext hzK.pow_eq_one
      exact absurd (hpow1▸Ideal.pow_mem_pow hzm m |> Ideal.pow_le_self (by omega))
       (fun h1=>hpJm.ne_top (Ideal.eq_top_of_isUnit_mem pJ h1 isUnit_one))
     ·exact h1m
    rcases eq_or_ne (k-1) 0 with hk0 | hk0
    ·have:k=1:=by omega
     exact hug (Units.ext (by
      exact (𝒯                     (ug:ZMod m)).symm.trans
       ((congrArg (𝕰       :ℕ → ZMod m) this).trans 𝔁           )))
    ·have hgy:∏ j∈𝒳          1 (m-1),(1-hzK.toInteger^j)=(m:𝓞 K):=Subtype.ext (by
       have h1:=p58 hm hzK
       change (algebraMap (𝓞 K) K) (∏ j∈𝒳          1 (m-1),(1-hzK.toInteger^j))=(m:K)
       rw [map_prod];refine (𝓒                 rfl fun j _ => ?_).trans h1
       rw [map_sub,map_one,map_pow];rfl)
     have hix:(m:𝓞 K)∈pJ:=by
      rw [← hgy]
      obtain ⟨w,hw⟩:=𝔅                      (fun j=>1-hzK.toInteger^j)
       (𝒽.mpr              ⟨𝒿                  hk0,Nat.sub_le_sub_right hklt.le 1⟩)
      rw [hw];exact pJ.mul_mem_right _ h1sub
     have hmZ:(m:ℤ)∈Ideal.span {(p:ℤ)}:=by
      rw [hlo_p.over,Ideal.mem_comap];simpa using hix
     rw [Ideal.mem_span_singleton] at hmZ
     exact hpm (by exact_mod_cast hmZ)
   let _ : Field (ℤ ⧸ Ideal.span {(p:ℤ)}):=Ideal.Quotient.field _
   have _ := haH
   have:Finite (ℤ ⧸ Ideal.span {(p:ℤ)}):=𝕸               (ZMod p) (𝖅                            p).symm.toEquiv
   have:Normal (ℤ ⧸ Ideal.span {(p:ℤ)}) kF:=Ideal.Quotient.normal Gal(K/ℚ) (Ideal.span {(p:ℤ)}) pJ
   have:IsGalois (ℤ ⧸ Ideal.span {(p:ℤ)}) kF:={}
   rw [𝓋              heqv,𝓋              (Equiv.ofBijective sh ⟨hgb,heV⟩),IsGalois.card_aut_eq_finrank]
   exact (Ideal.inertiaDeg'_algebraMap (Ideal.span {(p:ℤ)}) pJ).symm.trans haw
  have hiq:Subgroup.zpowers up=stab:=Subgroup.eq_of_le_of_card_ge hhe (by rw [hde,hdf])
  intro u;rw [hiq];rfl
 have hfq:∀ T:Finset ℕ,(emultiplicity qJ (∏ b∈T,(Ideal.map (actK (sOf b)⁻¹).toRingHom pJ)^((c*b)/m))).toNat=∑ b∈T,if Ideal.map (actK (sOf b)⁻¹).toRingHom pJ=qJ then (c*b)/m else 0:=by
  intro T
  induction T using 𝓛                   with
  | empty =>
   simp only [𝕤                ,ė               ]
   have h01:emultiplicity qJ (1:Ideal (𝓞 K))=0:=emultiplicity_eq_zero.mpr fun hd=>hqJm.ne_top (Ideal.eq_top_of_isUnit_mem qJ
     ((Ideal.dvd_iff_le.mp hd) (by simp)) isUnit_one)
   rw [h01];rfl
  | insert b T hb ih =>
   set Qb:=Ideal.map (actK (sOf b)⁻¹).toRingHom pJ
   have hQbm:Qb.IsMaximal:=Ideal.map_isMaximal_of_equiv (actK (sOf b)⁻¹)
   have hQb0:Qb ≠ ⊥ := (Qb.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'
   have hT0:(∏ x∈T,(Ideal.map (actK (sOf x)⁻¹).toRingHom pJ)^((c*x)/m))≠0:=𝓦.mpr                       fun x _ => by
     let Qx:=Ideal.map (actK (sOf x)⁻¹).toRingHom pJ
     have:Qx.IsMaximal:=Ideal.map_isMaximal_of_equiv (actK (sOf x)⁻¹)
     exact pow_ne_zero _ (Qx.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'
   rw [𝓉                  hb,𝓡                 hb,haB qJ hqJ0 (pow_ne_zero _ hQb0) hT0,ih]
   congr 1
   rw [emultiplicity_pow hprqJ]
   split_ifs with heq
   ·change (↑(c*b/m)*emultiplicity qJ Qb).toNat = _
    have hself:emultiplicity qJ qJ=1:=ideal_emult_self hqJ0 hqJm.ne_top
    rw [show Qb=qJ from heq,hself,mul_one,ENat.toNat_natCast]
   ·have h0:emultiplicity qJ Qb=0:=emultiplicity_eq_zero.mpr fun hd=>heq (hQbm.eq_of_le hqJm.ne_top (Ideal.dvd_iff_le.mp hd))
    change (↑(c*b/m)*emultiplicity qJ Qb).toNat=0;rw [h0,mul_zero];rfl
 rw [hfq Sm,← Finset.sum_filter]
 symm
 refine 𝔒              (fun i _ => (p^i*a) % m)
  (fun i _ => by
   have hcp:((p^i*a) % m).Coprime m:=by
    change Nat.gcd ((p^i*a) % m) m=1
    rw [← 𝔈           m (p^i*a),𝔀           ]
    exact ((hpcop.pow_left i).mul_left hal).gcd_eq_one
   refine 𝒰.mpr                 ⟨𝒰.mpr                
    ⟨𝒱.mpr                (𝓲          _ (by omega)),hcp⟩,?_⟩
   have hub:𝒦                  ((p^i*a) % m) hcp=up^i*ua:=by
    apply Units.ext;simp [up,a]
   have hsb:(sOf ((p^i*a) % m))⁻¹ = (autK ua)⁻¹ * autK ((up^i)⁻¹):=by
    simp only [sOf,dif_pos hcp,hub,map_mul,mul_inv_rev,map_inv]
   rw [haS,show (sOf a)⁻¹ = (autK ua)⁻¹ by
    simp only [sOf,dif_pos hal]
    congr 2;exact Units.ext (𝒯                     (ua:ZMod m)),hsb]
   have hf6:Ideal.map (actK (autK ((up^i)⁻¹))).toRingHom pJ=pJ:=(hcY _).mpr (inv_mem (pow_mem (Subgroup.mem_zpowers up) i))
   rw [show Ideal.map (actK ((autK ua)⁻¹ * autK (up^i)⁻¹)).toRingHom pJ=Ideal.map ((actK (autK ua)⁻¹).toRingHom.comp (actK (autK (up^i)⁻¹)).toRingHom) pJ
     from congrArg (Ideal.map · pJ) (RingHom.ext fun _ => rfl),
    ← Ideal.map_map,hf6])
  (fun i₁ hi₁ i₂ hi₂ heq=>by
   have h1:up^i₁*ua=up^i₂*ua:=by
    apply Units.ext
    have:(((p^i₁*a) % m:ℕ):ZMod m)=(((p^i₂*a) % m:ℕ):ZMod m) :=
     congrArg 𝕰        heq
    simpa [up,a] using this
   exact pow_injOn_Iio_orderOf (𝒱.mp                hi₁) (𝒱.mp                hi₂)
    (mul_right_cancel h1))
  (fun b hb=>by
   obtain ⟨hbSm,hbmap⟩:=𝒰.mp                 hb
   obtain ⟨hbr,hbc⟩:=𝒰.mp                 hbSm
   set ub:=𝒦                  b hbc
   have hdiff:Ideal.map (actK (autK (ua*ub⁻¹))).toRingHom pJ=pJ:=by
    rw [haS] at hbmap
    have:=congrArg (Ideal.map (actK (sOf a)).toRingHom) hbmap
    simp only [Ideal.map_map] at this
    have hr:(actK (sOf a)).toRingHom.comp (actK (sOf a)⁻¹).toRingHom=RingHom.id (𝓞 K):=RingHom.ext fun x=>Subtype.ext (by change (sOf a) ((sOf a)⁻¹ x.1)=x.1;simp)
    have hl:(actK (sOf a)).toRingHom.comp (actK (sOf b)⁻¹).toRingHom=(actK (autK (ua*ub⁻¹))).toRingHom:=by
     have hua':𝒦                  a hal=ua:=Units.ext (𝒯                     (ua:ZMod m))
     refine RingHom.ext fun x=>Subtype.ext ?_
     simp only [sOf,dif_pos hal,dif_pos hbc,hua',← map_inv]
     change (autK ua) ((autK ub⁻¹) x.1)=(autK (ua*ub⁻¹)) x.1
     rw [map_mul];rfl
    rwa [hr,Ideal.map_id,hl] at this
   have hmem:ub*ua⁻¹ ∈ Subgroup.zpowers up:=by
    have:=inv_mem ((hcY _).mp hdiff)
    simpa [mul_inv_rev] using this
   obtain ⟨z,hz⟩:=Subgroup.mem_zpowers_iff.mp hmem
   set i:ℕ:=(z % (f:ℤ)).toNat
   have hi_lt:i < f:=by
    have h1:0 ≤ z % (f:ℤ):=ĩ               z (by omega)
    have h2:z % (f:ℤ) < (f:ℤ):=Int.emod_lt_of_pos z (by omega)
    omega
   have hup_i:up^i=up^z:=by
    have hz_eq:z=(f:ℤ)*(z/(f:ℤ))+(i:ℤ):=by
     have h1:0 ≤ z % (f:ℤ):=ĩ               z (by omega)
     have hi_eq:(i:ℤ)=z % (f:ℤ):=Ė                   h1
     rw [hi_eq];exact (Int.mul_ediv_add_emod z (f:ℤ)).symm
    conv_rhs=>rw [hz_eq,zpow_add,zpow_mul,zpow_natCast,pow_orderOf_eq_one,one_zpow,one_mul,zpow_natCast]
   refine ⟨i,𝒱.mpr                hi_lt,?_⟩
   have hh7:up^i*ua=ub:=by rw [hup_i,hz,inv_mul_cancel_right]
   have hv:=congrArg (fun u:(ZMod m)ˣ=>(u:ZMod m).val) hh7
   have hhu:(((up^i*ua:(ZMod m)ˣ):ZMod m)).val=(p^i*a) % m:=by
    have hc:((up^i*ua:(ZMod m)ˣ):ZMod m)=((p^i*a:ℕ):ZMod m):=by
     push_cast [up,a];simp
    rw [hc,𝒷               ]
   have hhJ:((ub:ZMod m)).val=b:=𝓨                      (𝒱.mp                hbr)
   rwa [hhu,hhJ] at hv)
  (fun _ _ => rfl)
private lemma p61 {R ι:Type*} [CommRing R] [IsDedekindDomain R]
  (q:Ideal R) (hq:q.IsPrime) (S:Finset ι) (J:ι → Ideal R) (e:ι → ℕ)
  {x:R} (hxq:x∉q) (hxJ:∀ b∈S,x∈J b) :
  (emultiplicity q (∏ b∈S,J b^e b)).toNat=0:=by
 classical
 refine ENat.toNat_eq_zero.mpr (Or.inl (emultiplicity_eq_zero.mpr fun hd => ?_))
 have hmem:∀ T:Finset ι,(∀ b∈T,x∈J b) → ∏ b∈T,J b^e b ≤ q → False:=by
  intro T;refine 𝓛                   T (fun _ hle=>hq.ne_top ((Ideal.eq_top_iff_one q).mpr
   (hle (by rw [𝕤                ,Ideal.one_eq_top];trivial)))) fun a T ha ih hT hle => ?_
  rw [𝓉                  ha] at hle
  have hx1:x^e a∈J a^e a:=Ideal.pow_mem_pow (hT a (𝓵                      a T)) _
  exact ih (fun b hb=>hT b (𝓮                        hb)) fun y hy=>(hq.mem_or_mem (hle (Ideal.mul_mem_mul hx1 hy))).resolve_left fun h=>hxq (hq.mem_of_pow_mem _ h)
 exact hmem S hxJ (Ideal.dvd_iff_le.mp hd)
private lemma p62 {RK RL:Type*} [CommRing RK] [IsDedekindDomain RK]
  [CommRing RL] [IsDedekindDomain RL] [Algebra RK RL]
  (q:Ideal RK) (hq0:q ≠ ⊥)
  (Q:Ideal RL) (hQ0:Q ≠ ⊥) (hQm:Q.IsMaximal) [Q.LiesOver q]
  {numK denK:RK} (hnum0:numK≠0) (hden0:denK≠0)
  (hinj:𝒹                  (algebraMap RK RL))
  (hlift:∀ {x:RK},x≠0 → (emultiplicity Q (Ideal.span {algebraMap RK RL x})).toNat=Ideal.ramificationIdx' q Q*(emultiplicity q (Ideal.span {x})).toNat)
  {u g:RL} (hu:u∉Q) (hg:g∉Q) (c:ℕ)
  (hcross:algebraMap RK RL numK*u=algebraMap RK RL denK*g^c) :
  (emultiplicity q (Ideal.span {numK})).toNat=(emultiplicity q (Ideal.span {denK})).toNat:=by
 have:Module.IsTorsionFree RK RL:=Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
 have hinj0:∀ {x:RK},x≠0 → algebraMap RK RL x≠0:=fun hx h=>hx (hinj (h.trans (map_zero _).symm))
 have hu0:u≠0:=fun h=>hu (h▸Q.zero_mem)
 have hg0:g≠0:=fun h=>hg (h▸Q.zero_mem)
 have hpr:Prime Q:=Ideal.prime_of_isPrime hQ0 hQm.isPrime
 have hmul:∀ {A B:Ideal RL},A≠0 → B≠0 → (emultiplicity Q (A*B)).toNat=(emultiplicity Q A).toNat+(emultiplicity Q B).toNat:=fun hA hB=>by
   rw [emultiplicity_mul hpr,ENat.toNat_add (ideal_emult_ne_top hQ0 hQm.ne_top hA)
    (ideal_emult_ne_top hQ0 hQm.ne_top hB)]
 have hv:=congrArg (fun I=>(emultiplicity Q I).toNat)
  (show Ideal.span {algebraMap RK RL numK}*Ideal.span {u}=Ideal.span {algebraMap RK RL denK}*Ideal.span {g^c} by
   simp only [Ideal.span_singleton_mul_span_singleton,hcross])
 have hz1:(emultiplicity Q (Ideal.span {u})).toNat=0:=by
  rw [emultiplicity_eq_zero.mpr fun hd=>hu ((Ideal.dvd_iff_le.mp hd) (Ideal.mem_span_singleton_self u))];rfl
 have hz2:(emultiplicity Q (Ideal.span {g^c})).toNat=0:=by
  rw [emultiplicity_eq_zero.mpr fun hd=>hg (hQm.isPrime.mem_of_pow_mem c
   ((Ideal.dvd_iff_le.mp hd) (Ideal.mem_span_singleton_self (g^c))))];rfl
 rw [hmul (Ideal.span_singleton_eq_bot.not.mpr (hinj0 hnum0)) (Ideal.span_singleton_eq_bot.not.mpr hu0),hmul (Ideal.span_singleton_eq_bot.not.mpr (hinj0 hden0)) (Ideal.span_singleton_eq_bot.not.mpr (pow_ne_zero c hg0)),hz1,hz2,add_zero,add_zero,hlift hnum0,hlift hden0] at hv
 exact 𝓬                         (𝒿                 
  (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero (Ideal.map_ne_bot_of_ne_bot hq0) hQm.isPrime
   (Ideal.map_le_iff_le_comap.mpr (Ideal.LiesOver.over (P:=Q) (p:=q)).le))) hv
private lemma p63 {m p f c a vn vd vca va:ℕ}
  (hm:2 ≤ m) (hp:2 ≤ p) (ha:a < m)
  (han:(p-1)*vn+vca=(p-1)*vd+c*va)
  (hvca:m*vca=(p-1)*∑ i∈𝒜            f,(p^i*((c*a) % m)) % m)
  (hva:m*va=(p-1)*∑ i∈𝒜            f,(p^i*(a % m)) % m) :
  vn=vd+∑ i∈𝒜            f,(c*((p^i*a) % m))/m:=by
 rw [𝓺                ha] at hva
 have hhM:c*∑ i∈𝒜            f,(p^i*a) % m=(∑ i∈𝒜            f,(p^i*((c*a) % m)) % m)+m*∑ i∈𝒜            f,(c*((p^i*a) % m))/m:=by
  rw [𝒪             ,𝒪             ,← 𝓁                     ]
  refine 𝒥                rfl fun i _ => ?_
  have h1:(p^i*((c*a) % m)) % m=(c*((p^i*a) % m)) % m:=by
   rw [𝕆           (p^i),č          ,← 𝕆          ,← mul_assoc,mul_comm (p^i) c,mul_assoc,𝕆           c (p^i*a) m,𝕆           c ((p^i*a) % m) m,č          ]
  rw [h1,𝒶              ]
 have hdv:=congrArg (m * ·) han
 rw [mul_add,mul_add,hvca,show m*(c*va)=c*(m*va) by ring,hva,show c*((p-1)*∑ i∈𝒜            f,(p^i*a) % m)=(p-1)*(c*∑ i∈𝒜            f,(p^i*a) % m) by ring,hhM,mul_add] at hdv
 have hlin:m*(p-1)*vn=m*(p-1)*(vd+∑ i∈𝒜            f,(c*((p^i*a) % m))/m):=by linarith
 exact 𝓬                         (mul_pos (by omega) (by omega)) hlin
private lemma p64 {R:Type*} [CommRing R] [IsDedekindDomain R]
  {numK denK:R} (hnum:numK≠0) (hden:denK≠0){I:Ideal R} (hI:I≠0)
  (hem:∀ q:Ideal R,q.IsMaximal → (emultiplicity q (Ideal.span {numK})).toNat=(emultiplicity q (Ideal.span {denK}*I)).toNat) :
  ∃ γ:R,γ≠0∧Ideal.span {γ}=I:=by
 have heq:Ideal.span {numK}=Ideal.span {denK}*I:=ideal_eq_of_emult_toNat (Ideal.span_singleton_eq_bot.not.mpr hnum)
   (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hden) hI) hem
 obtain ⟨γ,hγ⟩:=Ideal.mem_span_singleton.mp
  ((Ideal.dvd_iff_le.mp (heq▸dvd_mul_right _ _)) (Ideal.mem_span_singleton_self numK))
 refine ⟨γ,fun h0=>hnum (by rw [hγ,h0,mul_zero]),mul_left_cancel₀ (Ideal.span_singleton_eq_bot.not.mpr hden) ?_⟩
 rw [Ideal.span_singleton_mul_span_singleton,← hγ,heq]
private lemma p65 {R:Type*} [CommRing R] [IsDedekindDomain R]
  (Q:Ideal R) [hQm:Q.IsMaximal] (hQ0:Q ≠ ⊥){A B:Ideal R} (hA:A≠0) (hB:B≠0) :
  (emultiplicity Q (A*B)).toNat=(emultiplicity Q A).toNat+(emultiplicity Q B).toNat:=by
 rw [emultiplicity_mul (Ideal.prime_of_isPrime hQ0 hQm.isPrime),ENat.toNat_add (ideal_emult_ne_top hQ0 hQm.ne_top hA) (ideal_emult_ne_top hQ0 hQm.ne_top hB)]
private lemma p66 {K L:Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra (𝓞 K) (𝓞 L)] (hinj:𝒹                  (algebraMap (𝓞 K) (𝓞 L)))
  (qJ:Ideal (𝓞 K)) [hqJm:qJ.IsMaximal] (QJ:Ideal (𝓞 L)) [hQJm:QJ.IsMaximal] [hloQ:QJ.LiesOver qJ]
  {z:𝓞 K} (hz:z≠0) :
  (emultiplicity QJ (Ideal.span {algebraMap (𝓞 K) (𝓞 L) z})).toNat=Ideal.ramificationIdx' qJ QJ*(emultiplicity qJ (Ideal.span {z})).toNat:=by
 have hqJ0:qJ ≠ ⊥ := (qJ.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'
 have hQJ0:QJ ≠ ⊥ := (QJ.bot_lt_of_maximal (RingOfIntegers.not_isField L)).ne'
 have hprQJ:Prime QJ:=Ideal.prime_of_isPrime hQJ0 hQJm.isPrime
 set v:=(emultiplicity qJ (Ideal.span {z})).toNat
 have hv:emultiplicity qJ (Ideal.span {z})=(v:ℕ∞):=(ENat.natCast_toNat (ideal_emult_ne_top hqJ0 hqJm.ne_top (Ideal.span_singleton_eq_bot.not.mpr hz))).symm
 obtain ⟨M,hM⟩:=pow_dvd_of_le_emultiplicity hv.ge
 have hdy:¬ (qJ∣M):=fun hd=>by
  have hle:((v+1:ℕ):ℕ∞) ≤ emultiplicity qJ (Ideal.span {z}):=le_emultiplicity_of_pow_dvd (by rw [hM,pow_succ];exact mul_dvd_mul_left _ hd)
  rw [hv] at hle;exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)
 have hmapz:Ideal.span {algebraMap (𝓞 K) (𝓞 L) z}=(Ideal.map (algebraMap (𝓞 K) (𝓞 L)) qJ)^v*Ideal.map (algebraMap (𝓞 K) (𝓞 L)) M:=by
  have:=congrArg (Ideal.map (algebraMap (𝓞 K) (𝓞 L))) hM
  rwa [Ideal.map_span,𝓢                  ,Ideal.map_mul,Ideal.map_pow] at this
 have hMQ:emultiplicity QJ (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) M)=0:=emultiplicity_eq_zero.mpr fun hd=>hdy (Ideal.dvd_iff_le.mpr fun y hy=>hloQ.over▸Ideal.dvd_iff_le.mp hd (Ideal.mem_map_of_mem _ hy))
 have hqJQ:emultiplicity QJ (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) qJ)=(Ideal.ramificationIdx' qJ QJ:ℕ∞):=le_antisymm (by
   by_contra hgt;push Not at hgt
   have hgt':((Ideal.ramificationIdx' qJ QJ+1:ℕ):ℕ∞) ≤ emultiplicity QJ (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) qJ):=𝓚                      hgt
   have:=ideal_le_ramificationIdx hQJ0 (pow_dvd_of_le_emultiplicity hgt')
    (ideal_map_ne_bot_of_inj hinj hqJ0)
   omega) (le_emultiplicity_of_pow_dvd (Ideal.dvd_iff_le.mpr Ideal.le_pow_ramificationIdx'))
 rw [hmapz,emultiplicity_mul hprQJ,emultiplicity_pow hprQJ,hMQ,add_zero,hqJQ,← 𝓓           ,mul_comm v,ENat.toNat_natCast]
private lemma p67 {m:ℕ} [NeZero m] (hm:2 ≤ m)
  (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
  (pJ:Ideal (𝓞 K)) [hpJm:pJ.IsMaximal]
  {p:ℕ} (hp:p.Prime) (hp2:p≠2) (hpm:¬ (p∣m))
  [hlo_p:pJ.LiesOver (Ideal.span {(p:ℤ)})]
  {c:ℕ} (hc:c.Coprime m) :
  let hirr:=𝒢                                     (n:=m) (by omega)
  let aut:(ZMod m)ˣ →* Gal(K/ℚ):=(IsCyclotomicExtension.autEquivPow K hirr).symm.toMonoidHom
  let actO:Gal(K/ℚ) → (𝓞 K ≃+* 𝓞 K):=fun σ=>RingOfIntegers.mapRingEquiv σ.toRingEquiv
  ∃ γ:𝓞 K,γ≠0∧Ideal.span {γ}=∏ a∈((𝒜            m).filter (fun a=>a.Coprime m)).attach,(Ideal.map (actO (aut (𝒦                  a.1
      (𝒰.mp                 a.2).2))⁻¹).toRingHom pJ)^((c*a.1)/m):=by
 classical
 dsimp only
 have hpfact:Fact p.Prime:=⟨hp⟩
 have:IsGalois ℚ K:=IsCyclotomicExtension.isGalois {m} ℚ K
 have hpcop:p.Coprime m:=hp.coprime_iff_not_dvd.mpr hpm
 let ho:=𝒢                                     (n:=m) (by omega)
 let autK:(ZMod m)ˣ →* Gal(K/ℚ):=(IsCyclotomicExtension.autEquivPow K ho).symm.toMonoidHom
 let actK:Gal(K/ℚ) → (𝓞 K ≃+* 𝓞 K):=fun σ=>RingOfIntegers.mapRingEquiv σ.toRingEquiv
 let sOf:ℕ → Gal(K/ℚ):=fun a=>if ha:a.Coprime m then autK (𝒦                  a ha) else 1
 have hzK:IsPrimitiveRoot (IsCyclotomicExtension.zeta m ℚ K) m:=IsCyclotomicExtension.zeta_spec m ℚ K
 set zK:=IsCyclotomicExtension.zeta m ℚ K
 have hsOf_ζ:∀ {a:ℕ} (ha:a.Coprime m),sOf a zK=zK^a:=by
  intro a ha
  simp only [sOf,dif_pos ha]
  have happ:(autK (𝒦                  a ha)) zK=zK^((𝒦                  a ha:(ZMod m)ˣ):ZMod m).val:=by
   have hsp:=hzK.autToPow_spec ℚ (autK (𝒦                  a ha))
   have heq:hzK.autToPow ℚ (autK (𝒦                  a ha))=𝒦                  a ha:=(IsCyclotomicExtension.autEquivPow K (𝒢                                    
     (by omega))).apply_symm_apply _
   rw [heq] at hsp;exact hsp.symm
  rw [happ,show ((𝒦                  a ha:(ZMod m)ˣ):ZMod m).val=a % m from 𝒷                (n:=m) a]
  conv_rhs=>rw [← 𝒶               a m,pow_add,pow_mul,hzK.pow_eq_one,one_pow,mul_one]
 have hpJ0:pJ ≠ ⊥ := (pJ.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'
 let kF:=𝓞 K ⧸ pJ
 let _ : Field kF:=Ideal.Quotient.field pJ
 have:Finite kF:=pJ.finiteQuotientOfFreeOfNeBot hpJ0
 let _ : Fintype kF:=𝕨                kF
 have h6:(p:𝓞 K)∈pJ:=by
  have hov:Ideal.span {(p:ℤ)}=Ideal.comap (algebraMap ℤ (𝓞 K)) pJ:=hlo_p.over
  have:(p:ℤ)∈Ideal.comap (algebraMap ℤ (𝓞 K)) pJ:=hov▸Ideal.mem_span_singleton_self (p:ℤ)
  simpa using this
 have heN:CharP kF p:=by
  refine ⟨fun n=>⟨fun hn => ?_,fun ⟨k,hk⟩ => ?_⟩⟩
  ·by_contra hnd
   obtain ⟨a,b,hab⟩:=(hp.coprime_iff_not_dvd.mpr hnd).isCoprime
   have h0:(n:kF)=0:=hn
   have hp0:(p:kF)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa using h6)
   have h1:(1:kF)=(a:kF)*(p:kF)+(b:kF)*(n:kF):=by
    simpa using congrArg (œ        (R:=kF)) hab.symm
   rw [hp0,h0,mul_zero,mul_zero,add_zero] at h1
   exact one_ne_zero h1
  ·have hp0:(p:kF)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa using h6)
   rw [hk,𝓓           ,hp0,zero_mul]
 let _ : Algebra (ZMod p) kF:=ZMod.algebra kF p
 let up:(ZMod m)ˣ:=𝒦                  p hpcop
 set f:ℕ:=orderOf up
 have hc6:1 ≤ f:=orderOf_pos up
 have haw:Ideal.inertiaDeg' (Ideal.span {(p:ℤ)}) pJ=f:=by
  have _ : (Ideal.span {(p:ℤ)}).IsMaximal:=PrincipalIdealRing.isMaximal_of_irreducible (𝔄.mp                       hp).irreducible
  rw [Ideal.inertiaDeg'_eq_inertiaDeg,IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m:=m) (p:=p) (K:=K) (P:=pJ) hpm]
  exact orderOf_injective (Units.coeHom (ZMod m)) Units.val_injective up
 set q:ℕ:=p^f
 have hai:𝓭            kF=q:=by
  let kZ:=ℤ ⧸ Ideal.span {(p:ℤ)}
  have hpZm:(Ideal.span {(p:ℤ)}).IsMaximal:=PrincipalIdealRing.isMaximal_of_irreducible (𝔄.mp                       hp).irreducible
  let _ : Field kZ:=Ideal.Quotient.field _
  let _ : Algebra kZ kF:=Ideal.Quotient.algebraQuotientOfLEComap hlo_p.over.le
  have hfr:Module.finrank kZ kF=f:=(Ideal.inertiaDeg'_algebraMap (Ideal.span {(p:ℤ)}) pJ).symm.trans haw
  have hcZ:𝓠        kZ=p:=by
   rw [𝓋              (𝖅                            p).toEquiv,𝓸            ]
  rw [← 𝒻                       ,Module.natCard_eq_pow_finrank (K:=kZ) (V:=kF),hcZ,hfr]
 have hbu:m∣q-1:=by
  have h1:up^f=1:=pow_orderOf_eq_one up
  have h2:((p^f:ℕ):ZMod m)=1:=by
   have:=congrArg (Units.val:(ZMod m)ˣ → ZMod m) h1
   simpa [up] using this
  have hq1:1 ≤ q:=𝓐              f p hp.pos
  rw [← 𝓈                       ]
  have:((q-1:ℕ):ZMod m)+1=((q:ℕ):ZMod m):=by
   have hqq:q=(q-1)+1:=by omega
   conv_rhs=>rw [hqq]
   push_cast;rfl
  rw [show ((q:ℕ):ZMod m)=1 from h2] at this
  linear_combination this
 have hq_ge:3 ≤ q :=
  calc 3 ≤ p^1:=by simpa using (show 3 ≤ p by have:=hp.two_le;omega)
    _ ≤ p^f:=𝕠                    hp.pos hc6
 have hbD:¬ (p∣q-1):=by
  intro hd
  have hqp:p∣q:=dvd_pow_self p (by omega)
  have h1:p∣1:=by
   have:=Ĺ           hqp hd
   rwa [show q - (q-1)=1 by omega] at this
  exact absurd (𝓌             one_pos h1) (by have:=hp.two_le;omega)
 have _ : NeZero (p*m):=⟨mul_ne_zero hp.ne_zero (by omega)⟩
 have:NeZero (p*m):=⟨mul_ne_zero hp.ne_zero (by omega)⟩
 have:NeZero (p*(q-1)):=⟨mul_ne_zero hp.ne_zero (by omega)⟩
 obtain ⟨L,_,_,_,-⟩:∃ (L:Type),∃ (_ : Field L)
   (_ : NumberField L) (_ : IsCyclotomicExtension {p*m} ℚ L),True:=by
  have:IsCyclotomicExtension {p*m} ℚ (CyclotomicField (p*m) ℚ):=CyclotomicField.isCyclotomicExtension (p*m) ℚ
  exact ⟨CyclotomicField (p*m) ℚ,inferInstance,IsCyclotomicExtension.numberField {p*m} ℚ _,inferInstance,trivial⟩
 obtain ⟨F,_,_,_,-⟩:∃ (F:Type),∃ (_ : Field F)
   (_ : NumberField F) (_ : IsCyclotomicExtension {p*(q-1)} ℚ F),True:=by
  have:IsCyclotomicExtension {p*(q-1)} ℚ (CyclotomicField (p*(q-1)) ℚ):=CyclotomicField.isCyclotomicExtension (p*(q-1)) ℚ
  exact ⟨CyclotomicField (p*(q-1)) ℚ,inferInstance,IsCyclotomicExtension.numberField {p*(q-1)} ℚ _,inferInstance,trivial⟩
 set zL:L:=IsCyclotomicExtension.zeta (p*m) ℚ L
 have hzL:IsPrimitiveRoot zL (p*m):=IsCyclotomicExtension.zeta_spec (p*m) ℚ L
 set zF:F:=IsCyclotomicExtension.zeta (p*(q-1)) ℚ F
 have hzF:IsPrimitiveRoot zF (p*(q-1)):=IsCyclotomicExtension.zeta_spec (p*(q-1)) ℚ F
 have hzLm:IsPrimitiveRoot (zL^p) m:=hzL.pow (mul_pos hp.pos (by omega)) (by rw [mul_comm])
 have hzLp:IsPrimitiveRoot (zL^m) p:=hzL.pow (mul_pos hp.pos (by omega)) (by rw [mul_comm])
 set N0:ℕ:=(q-1)/m
 have hmN0:m*N0=q-1:=𝓃                   hbu
 have hbh:1 ≤ N0:=𝒿                  fun h0=>by rw [h0,mul_zero] at hmN0;omega
 have hzFL:IsPrimitiveRoot (zF^N0) (p*m):=hzF.pow (mul_pos hp.pos (by omega)) (by rw [← hmN0];ring)
 have hzFq1:IsPrimitiveRoot (zF^p) (q-1):=hzF.pow (mul_pos hp.pos (by omega)) (by ring)
 have hzFp:IsPrimitiveRoot (zF^(q-1)) p:=hzF.pow (mul_pos hp.pos (by omega)) (by ring)
 let embKL:K →ₐ[ℚ] L:=(hzK.powerBasis ℚ).lift (zL^p) (by
  rw [hzK.powerBasis_gen ℚ,← 𝓙                                    hzK (by omega)]
  rw [𝓫                   ,← 𝓯                  ,𝓹                        ]
  exact (hzLm.isRoot_cyclotomic (by omega)).eq_zero)
 have hembKL_ζ:embKL zK=zL^p:=by
  simpa [embKL,hzK.powerBasis_gen ℚ] using (hzK.powerBasis ℚ).lift_gen (zL^p) _
 let hbi:=𝒢                                     (n:=p*m) (mul_pos hp.pos (by omega))
 let embLF:L →ₐ[ℚ] F:=(hzL.powerBasis ℚ).lift (zF^N0) (by
  have hdw:0 < p*m:=mul_pos hp.pos (by omega)
  rw [hzL.powerBasis_gen ℚ,← 𝓙                                    hzL hdw,𝓫                   ,← 𝓯                  ,𝓹                        ]
  exact (hzFL.isRoot_cyclotomic hdw).eq_zero)
 have hembLF_ζ:embLF zL=zF^N0:=by
  simpa [embLF,hzL.powerBasis_gen ℚ] using (hzL.powerBasis ℚ).lift_gen (zF^N0) _
 let iKL:𝓞 K →+* 𝓞 L:=RingOfIntegers.mapRingHom embKL.toRingHom
 let iLF:𝓞 L →+* 𝓞 F:=RingOfIntegers.mapRingHom embLF.toRingHom
 let _ : Algebra K L:=embKL.toRingHom.toAlgebra
 let _ : Algebra (𝓞 K) (𝓞 L):=iKL.toAlgebra
 have:IsScalarTower (𝓞 K) K L:=IsScalarTower.of_algebraMap_eq fun x=>rfl
 let _ : Algebra L F:=embLF.toRingHom.toAlgebra
 let _ : Algebra (𝓞 L) (𝓞 F):=iLF.toAlgebra
 have:IsScalarTower (𝓞 L) L F:=IsScalarTower.of_algebraMap_eq fun x=>rfl
 have _ : IsScalarTower ℤ (𝓞 K) (𝓞 L):=IsScalarTower.of_algebraMap_eq fun n=>by
  simp only [eq_intCast];exact (map_intCast iKL n).symm
 have _ : IsScalarTower ℤ (𝓞 L) (𝓞 F):=IsScalarTower.of_algebraMap_eq fun n=>by
  simp only [eq_intCast];exact (map_intCast iLF n).symm
 have _ : 𝔜                  (𝓞 K) (𝓞 L):=⟨fun y=>IsIntegral.tower_top (R:=ℤ) (RingOfIntegers.isIntegral y)⟩
 have _ : 𝔜                  (𝓞 L) (𝓞 F):=⟨fun y=>IsIntegral.tower_top (R:=ℤ) (RingOfIntegers.isIntegral y)⟩
 have haL:𝒹                  (algebraMap (𝓞 K) (𝓞 L)):=fun x y h=>Subtype.ext (embKL.injective (congrArg Subtype.val h))
 have hbF:𝒹                  (algebraMap (𝓞 L) (𝓞 F)):=fun x y h=>Subtype.ext (embLF.injective (congrArg Subtype.val h))
 obtain ⟨PJL,hPJLm,hcomap_KL⟩:=Ideal.exists_ideal_over_maximal_of_isIntegral pJ
  (Ideal.comap_bot_le_of_injective _ haL)
 have hhy:PJL.LiesOver pJ:=⟨hcomap_KL.symm⟩
 obtain ⟨PJF,hPJFm,hcomap_LF⟩:=Ideal.exists_ideal_over_maximal_of_isIntegral PJL
  (Ideal.comap_bot_le_of_injective _ hbF)
 have hcG:PJF.LiesOver PJL:=⟨hcomap_LF.symm⟩
 have hPJL0:PJL ≠ ⊥ := (PJL.bot_lt_of_maximal (RingOfIntegers.not_isField L)).ne'
 have hPJF0:PJF ≠ ⊥ := (PJF.bot_lt_of_maximal (RingOfIntegers.not_isField F)).ne'
 have hlo_Lp:PJL.LiesOver (Ideal.span {(p:ℤ)}):=Ideal.LiesOver.trans PJL pJ (Ideal.span {(p:ℤ)})
 have hfE:PJF.LiesOver (Ideal.span {(p:ℤ)}):=Ideal.LiesOver.trans PJF PJL (Ideal.span {(p:ℤ)})
 have _ : (Ideal.span {(p:ℤ)}).IsMaximal:=PrincipalIdealRing.isMaximal_of_irreducible (𝔄.mp                       hp).irreducible
 have haH:(Ideal.span {(p:ℤ)}) ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (𝓑.mpr                hp.ne_zero)
 have he_Kp:Ideal.ramificationIdx' (Ideal.span {(p:ℤ)}) pJ=1:=by
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ haH]
  exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd
   (m:=m) (p:=p) (K:=K) (P:=pJ) hpm
 have he_Lp:Ideal.ramificationIdx' (Ideal.span {(p:ℤ)}) PJL=p-1:=by
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ haH]
  simpa using IsCyclotomicExtension.Rat.ramificationIdx_eq (n:=p*m) (m:=m)
   (p:=p) (k:=0) (K:=L) (P:=PJL) (by simp) hpm
 have hgH:Ideal.ramificationIdx' (Ideal.span {(p:ℤ)}) PJF=p-1:=by
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ haH]
  simpa using IsCyclotomicExtension.Rat.ramificationIdx_eq (n:=p*(q-1)) (m:=q-1)
   (p:=p) (k:=0) (K:=F) (P:=PJF) (by simp) hbD
 have hv_pF:PJF^(p-1)∣Ideal.span {(p:𝓞 F)}:=by
  rw [← hgH]
  have hmap:Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.span {(p:ℤ)})=Ideal.span {(p:𝓞 F)}:=by
   rw [Ideal.map_span,𝓢                  ,map_natCast]
  rw [← hmap]
  exact Ideal.dvd_iff_le.mpr Ideal.le_pow_ramificationIdx'
 let zFp_O:𝓞 F:=⟨zF^(q-1),hzFp.isIntegral hp.pos⟩
 have hπF_pow:Ideal.span {zFp_O-1}^(p-1)=Ideal.span {(p:𝓞 F)}:=by
  have hgY:Ideal.span {(p:𝓞 F)}=∏ j∈𝒳          1 (p-1),Ideal.span {1-zFp_O^j}:=by
   rw [Ideal.prod_span_singleton]
   congr 2
   apply Subtype.ext
   change (algebraMap (𝓞 F) F) (p:𝓞 F)=(algebraMap (𝓞 F) F) (∏ j∈𝒳          1 (p-1),(1-zFp_O^j))
   rw [map_natCast,map_prod,← p58 hp.two_le hzFp]
   exact (𝓒                 rfl fun j _ => by
    rw [map_sub,map_one,map_pow];exact congrArg (fun z=>1-z^j) rfl).symm
  rw [hgY]
  have heach:∀ j∈𝒳          1 (p-1),Ideal.span {1-zFp_O^j}=Ideal.span {zFp_O-1}:=by
   intro j hj
   obtain ⟨hj1,hjp⟩:=𝒽.mp              hj
   refine le_antisymm ?_ ?_
   ·refine Ideal.span_singleton_le_span_singleton.mpr ?_
    exact ⟨-(∑ i∈𝒜            j,zFp_O^i),by
     rw [mul_neg,mul_comm,geom_sum_mul];ring⟩
   ·refine Ideal.span_singleton_le_span_singleton.mpr ?_
    have hcop:j.Coprime p:=(hp.coprime_iff_not_dvd.mpr
     (𝔂                        hj1 (by omega))).symm
    let uj:(ZMod p)ˣ:=𝒦                  j hcop
    set k:=((uj⁻¹ : (ZMod p)ˣ):ZMod p).val
    have hjk:(j*k) % p=1:=by
     have hm:(uj:ZMod p)*((uj⁻¹ : (ZMod p)ˣ):ZMod p)=1:=Units.mul_inv uj
     have hv:=congrArg 𝔓        hm
     have _ : Fact (1 < p):=⟨hp.one_lt⟩
     rw [𝔦           ,𝓾           ] at hv
     have hvu:(uj:ZMod p).val=j % p:=𝒷                (n:=p) j
     rwa [hvu,𝕙              ] at hv
    have hpow1:(zFp_O^j)^k=zFp_O:=by
     apply Subtype.ext
     change ((zF^(q-1))^j)^k=zF^(q-1)
     rw [← pow_mul,← 𝒶               (j*k) p,pow_add,pow_mul,hzFp.pow_eq_one,one_pow,mul_one,hjk,pow_one]
    refine ⟨-∑ i∈𝒜            k,(zFp_O^j)^i,?_⟩
    have hgs:=geom_sum_mul_neg (zFp_O^j) k
    rw [hpow1] at hgs;linear_combination hgs
  rw [𝓒                 rfl heach,Finset.prod_const,Nat.card_Icc,show p-1+1-1=p-1 by have:=hp.two_le;omega]
 have hπF_mem:zFp_O-1∈PJF:=by
  have hd:Ideal.span {zFp_O-1}^(p-1) ≤ PJF:=by
   rw [hπF_pow,Ideal.span_le,𝓂                       ]
   have:(p:ℤ)∈Ideal.comap (algebraMap ℤ (𝓞 F)) PJF:=by
    change (p:ℤ)∈PJF.under ℤ;rw [← hfE.over]
    exact Ideal.mem_span_singleton_self (p:ℤ)
   simpa using this
  exact hPJFm.isPrime.mem_of_pow_mem (p-1)
   (hd (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) (p-1)))
 have hπF_not:zFp_O-1∉PJF^2:=by
  intro h2
  have hd1:PJF^2∣Ideal.span {zFp_O-1}:=by
   rwa [Ideal.dvd_iff_le,Ideal.span_le,𝓂                       ]
  have hd2:PJF^(2*(p-1))∣Ideal.span {(p:𝓞 F)}:=by
   rw [← hπF_pow,pow_mul];exact pow_dvd_pow_of_dvd hd1 (p-1)
  have hmap:Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.span {(p:ℤ)})=Ideal.span {(p:𝓞 F)}:=by
   rw [Ideal.map_span,𝓢                  ,map_natCast]
  rw [← hmap] at hd2
  have hle:2*(p-1) ≤ Ideal.ramificationIdx' (Ideal.span {(p:ℤ)}) PJF:=ideal_le_ramificationIdx hPJF0 hd2 (by
    rw [hmap];exact Ideal.span_singleton_eq_bot.not.mpr (𝓑.mpr                hp.ne_zero))
  rw [hgH] at hle;have:=hp.two_le;omega
 let zFq1_O:𝓞 F:=⟨zF^p,hzFq1.isIntegral (by omega)⟩
 let ι_kF:kF →+* (𝓞 F ⧸ PJF):=Ideal.Quotient.lift pJ ((Ideal.Quotient.mk PJF).comp (iLF.comp iKL)) fun x hx=>by
   rw [RingHom.comp_apply,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem]
   have h1:iKL x∈PJL:=by change x∈PJL.under (𝓞 K);rwa [← hhy.over]
   change iKL x∈PJF.under (𝓞 L);rwa [← hcG.over]
 let _ : Field (𝓞 F ⧸ PJF):=Ideal.Quotient.field PJF
 let μUnit:(𝓞 F)ˣ:={
   val:=zFq1_O
   inv:=zFq1_O^(q-2)
   val_inv:=by
    apply Subtype.ext
    rw [← pow_succ',show q-2+1=q-1 by omega];exact hzFq1.pow_eq_one
   inv_val:=by
    apply Subtype.ext
    rw [← pow_succ,show q-2+1=q-1 by omega];exact hzFq1.pow_eq_one }
 have hμ_inj:∀ {i j:ℕ},i < q-1 → j < q-1 → Ideal.Quotient.mk PJF (zFq1_O^i)=Ideal.Quotient.mk PJF (zFq1_O^j) → i=j:=by
  have hin:∀ {k:ℕ},1 ≤ k → k < q-1 → 1-zFq1_O^k∉PJF:=by
   have hfe:∏ k∈𝒳          1 (q-2),(1-zFq1_O^k)=((q-1:ℕ):𝓞 F):=by
    apply Subtype.ext
    change (algebraMap (𝓞 F) F) (∏ j∈𝒳          1 (q-2),(1-zFq1_O^j))=(algebraMap (𝓞 F) F) ((q-1:ℕ):𝓞 F)
    have hq2:q-2=q-1-1:=by omega
    rw [map_natCast,map_prod,hq2,← p58 (by omega) hzFq1]
    exact 𝓒                 rfl fun j _ => by rw [map_sub,map_one,map_pow];rfl
   intro k hk1 hklt hmem
   have hgk:((q-1:ℕ):𝓞 F)∈PJF:=by
    rw [← hfe]
    have hkle:k ≤ q-2:=by have:k < q-1:=hklt;omega
    obtain ⟨u,hu⟩:=𝔅                      (fun t=>1-zFq1_O^t)
     (𝒽.mpr              ⟨hk1,hkle⟩)
    rw [hu];exact PJF.mul_mem_right _ hmem
   have hiG:((q-1:ℕ):ℤ)∈Ideal.span {(p:ℤ)}:=by
    rw [hfE.over,Ideal.mem_comap];simpa using hgk
   rw [Ideal.mem_span_singleton] at hiG
   exact hbD (by exact_mod_cast hiG)
  have hstep:∀ {i j:ℕ},i < j → j < q-1 → Ideal.Quotient.mk PJF (zFq1_O^i)≠Ideal.Quotient.mk PJF (zFq1_O^j):=by
   intro i j hij hj heq
   have hsub:zFq1_O^i*(1-zFq1_O^(j-i))∈PJF:=by
    rw [mul_sub,mul_one,← pow_add,show i+(j-i)=j by omega]
    exact Ideal.Quotient.eq.mp heq
   rcases hPJFm.isPrime.mem_or_mem hsub with hpow | h1
   ·have hu:IsUnit (zFq1_O^i):=(μUnit.isUnit).pow i
    exact hPJFm.ne_top (Ideal.eq_top_of_isUnit_mem PJF hpow hu)
   ·exact hin (by omega) (by omega) h1
  intro i j hi hj heq
  rcases lt_trichotomy i j with h | h | h
  ·exact absurd heq (hstep h hj)
  ·exact h
  ·exact absurd heq.symm (hstep h hi)
 have hμ_surj:∀ x:kFˣ,∃ j:Fin (q-1),Ideal.Quotient.mk PJF (zFq1_O^j.1)=ι_kF (x:kF):=by
  let img:Finset (𝓞 F ⧸ PJF):=𝓀.image           (fun j:Fin (q-1)=>Ideal.Quotient.mk PJF (zFq1_O^j.1))
  have hh0:img.card=q-1:=by
   rw [Finset.card_image_of_injective _ fun j₁ j₂ h=>Fin.ext (hμ_inj j₁.2 j₂.2 h),Finset.card_fin]
  let Pq:Polynomial (𝓞 F ⧸ PJF):=𝒬           ^(q-1)-1
  have hfB:Pq≠0:=ő                              (by omega) 1
  have hfp:img ⊆ Pq.roots.toFinset:=by
   intro z hz
   obtain ⟨j,-,rfl⟩:=𝔪.mp                hz
   rw [𝓊                    ,𝕓                    hfB,𝔞.def                ]
   have h1:zFq1_O^(q-1)=1:=Subtype.ext (by change ((algebraMap (𝓞 F) F) (zFq1_O^(q-1)))=1;rw [map_pow];exact hzFq1.pow_eq_one)
   have hzj:(Ideal.Quotient.mk PJF (zFq1_O^j.1))^(q-1)=1:=by
    rw [← map_pow,← pow_mul,mul_comm j.1,pow_mul,h1,one_pow,map_one]
   simp only [Pq,𝓽                  ,𝓖                  ,𝔇                ,𝔬                  ,hzj,sub_self]
  have hif:Pq.roots.toFinset.card ≤ q-1:=(ŕ                         _).trans
    (ŏ                      Pq |>.trans (by
     rw [show Pq.natDegree=q-1 from 𝔢                               ]))
  have hg3:img=Pq.roots.toFinset:=𝔫                              hfp (by omega)
  intro x
  have hdC:ι_kF (x:kF)∈Pq.roots.toFinset:=by
   rw [𝓊                    ,𝕓                    hfB,𝔞.def                ]
   simp only [Pq,𝓽                  ,𝓖                  ,𝔇                ,𝔬                  ,← map_pow]
   have hxp:(x:kF)^(q-1)=1:=by
    rw [← Units.val_pow_eq_pow_val,show q-1=𝓭            kFˣ by
     rw [𝔛                 ,hai],pow_card_eq_one,Units.val_one]
   rw [hxp,map_one,sub_self]
  rw [← hg3] at hdC
  obtain ⟨j,-,hj⟩:=𝔪.mp                hdC
  exact ⟨j,hj⟩
 let jOf:kFˣ → Fin (q-1):=fun x=>(hμ_surj x).choose
 have hjOf:∀ x:kFˣ,Ideal.Quotient.mk PJF (zFq1_O^(jOf x).1)=ι_kF (x:kF):=fun x=>(hμ_surj x).choose_spec
 have hμ_pow:μUnit^(q-1)=1:=Units.ext (Subtype.ext (by change ((algebraMap (𝓞 F) F) (zFq1_O^(q-1)))=1;rw [map_pow];exact hzFq1.pow_eq_one))
 let ω:kFˣ →* (𝓞 F)ˣ:={
   toFun:=fun x=>μUnit^(jOf x).1
   map_one':=by
    have h0:(jOf 1).1=0:=hμ_inj (jOf 1).2 (by omega) (by rw [hjOf 1];simp)
    simp [h0]
   map_mul':=fun x y=>by
    have hmod:(jOf (x*y)).1=((jOf x).1+(jOf y).1) % (q-1):=by
     refine hμ_inj (jOf (x*y)).2 (𝓲          _ (by omega)) ?_
     rw [hjOf (x*y),Units.val_mul,map_mul,← hjOf x,← hjOf y,← map_mul,← pow_add]
     congr 1
     conv_lhs=>rw [← 𝒶               ((jOf x).1+(jOf y).1) (q-1),pow_add,pow_mul,show zFq1_O^(q-1)=1 from Subtype.ext (by change ((algebraMap (𝓞 F) F) (zFq1_O^(q-1)))=1;rw [map_pow];exact hzFq1.pow_eq_one),one_pow,mul_one]
    rw [hmod,← pow_add]
    conv_rhs=>rw [← 𝒶               ((jOf x).1+(jOf y).1) (q-1),pow_add,pow_mul,hμ_pow,one_pow,mul_one] }
 have hω_mod:∀ x:kFˣ,Ideal.Quotient.mk PJF (ω x:𝓞 F)=ι_kF (x:kF):=fun x=>by
  simpa [ω,μUnit] using hjOf x
 let zLm_O:𝓞 L:=⟨zL^p,hzLm.isIntegral (by omega)⟩
 let zLp_O:𝓞 L:=⟨zL^m,hzLp.isIntegral hp.pos⟩
 have heG:iLF zLm_O=zFq1_O^N0:=by
  apply Subtype.ext
  change embLF (zL^p)=(zF^p)^N0
  rw [map_pow,hembLF_ζ,← pow_mul,mul_comm N0 p,pow_mul]
 have hfv:iLF zLp_O=zFp_O:=by
  apply Subtype.ext
  change embLF (zL^m)=zF^(q-1)
  rw [map_pow,hembLF_ζ,← pow_mul,mul_comm N0 m,hmN0]
 let gL:𝓞 L := -∑ x:kFˣ,(zLm_O^((m - (jOf x).1 % m) % m))*(zLp_O^(𝓆             (ZMod p) kF (x:kF)).val)
 let autL:(ZMod (p*m))ˣ →* Gal(L/ℚ):=(IsCyclotomicExtension.autEquivPow L hbi).symm.toMonoidHom
 have hτ_ex:∀ {a:ℕ},a.Coprime m → ∃ τ:Gal(L/ℚ),τ (zL^p)=(zL^p)^a∧τ (zL^m)=zL^m∧∀ x:K,τ (embKL x)=embKL (sOf a x):=by
  intro a ha
  let cr:=Đ                    hpcop 1 a
  have hig:cr.1 % p=1 % p:=cr.2.1
  have hib:cr.1 % m=a % m:=cr.2.2
  have hgl:cr.1.Coprime (p*m):=by
   refine 𝖁.mul_right           ?_ ?_
   ·change Nat.gcd cr.1 p=1;rw [𝔀           ,𝔈          ,hig];simp
   ·change Nat.gcd cr.1 m=1;rw [𝔀           ,𝔈          ,hib,← 𝔈          ,𝔀           ]
    exact ha.gcd_eq_one
  let uL:(ZMod (p*m))ˣ:=𝒦                  cr.1 hgl
  have huL_p:𝓿            (dvd_mul_right p m) (ZMod p) (uL:ZMod (p*m))=1:=by
   change 𝓿            _ (ZMod p) (cr.1:ZMod (p*m))=1
   rw [map_natCast,← 𝓎               ,hig,𝓎               ,𝔁           ]
  have hhq:𝓿            (dvd_mul_left m p) (ZMod m) (uL:ZMod (p*m))=(a:ZMod m):=by
   change 𝓿            _ (ZMod m) (cr.1:ZMod (p*m))=(a:ZMod m)
   rw [map_natCast,← 𝓎               ,hib,𝓎               ]
  refine ⟨autL uL,?_,?_,?_⟩
  ·have h1:(autL uL) zL=zL^(uL:ZMod (p*m)).val:=autEquivPow_symm_zeta L hbi uL
   rw [map_pow,h1,← pow_mul,mul_comm _ p,pow_mul]
   have hmod:(uL:ZMod (p*m)).val % m=a % m:=by
    have:(((uL:ZMod (p*m)).val:ℕ):ZMod m)=(a:ZMod m):=by
     simpa using hhq
    have hv:=congrArg 𝔓        this
    rwa [𝒷               ,𝒷               ] at hv
   conv_lhs=>rw [← 𝒶               (uL:ZMod (p*m)).val m,pow_add,pow_mul,hzLm.pow_eq_one,one_pow,mul_one,hmod]
   conv_rhs=>rw [← 𝒶               a m,pow_add,pow_mul,hzLm.pow_eq_one,one_pow,mul_one]
  ·have h1:(autL uL) zL=zL^(uL:ZMod (p*m)).val:=autEquivPow_symm_zeta L hbi uL
   rw [map_pow,h1,← pow_mul,mul_comm _ m,pow_mul]
   have hmod:(uL:ZMod (p*m)).val % p=1:=by
    have:(((uL:ZMod (p*m)).val:ℕ):ZMod p)=1:=by simpa using huL_p
    have hv:=congrArg 𝔓        this
    rwa [𝒷               ,𝓾           ] at hv
   conv_lhs=>rw [← 𝒶               (uL:ZMod (p*m)).val p,pow_add,pow_mul,hzLp.pow_eq_one,one_pow,mul_one,hmod,pow_one]
  ·intro x
   have halg:((autL uL).toAlgHom.comp embKL)=embKL.comp (sOf a).toAlgHom:=by
    apply (hzK.powerBasis ℚ).algHom_ext
    simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,hzK.powerBasis_gen ℚ,hembKL_ζ,hsOf_ζ ha,map_pow]
    have h1:(autL uL) zL=zL^(uL:ZMod (p*m)).val:=autEquivPow_symm_zeta L hbi uL
    rw [h1,← pow_mul,mul_comm _ p,pow_mul]
    have hmod:(uL:ZMod (p*m)).val % m=a % m:=by
     have:(((uL:ZMod (p*m)).val:ℕ):ZMod m)=(a:ZMod m):=by simpa using hhq
     have hv:=congrArg 𝔓        this
     rwa [𝒷               ,𝒷               ] at hv
    conv_lhs=>rw [← 𝒶               (uL:ZMod (p*m)).val m,pow_add,pow_mul,hzLm.pow_eq_one,one_pow,mul_one,hmod]
    conv_rhs=>rw [← 𝒶               a m,pow_add,pow_mul,hzLm.pow_eq_one,one_pow,mul_one]
   exact AlgHom.congr_fun halg x
 let actL:Gal(L/ℚ) → (𝓞 L ≃+* 𝓞 L):=fun τ=>RingOfIntegers.mapRingEquiv τ.toRingEquiv
 let gF:ℕ → 𝓞 F:=fun M => -∑ x:kFˣ,(((ω x)^(-(M:ℤ)):(𝓞 F)ˣ):𝓞 F)*zFp_O^(𝓆             (ZMod p) kF (x:kF)).val
 have hiLF_τgL:∀ {a:ℕ} (ha:a.Coprime m) (τ:Gal(L/ℚ)),τ (zL^p)=(zL^p)^a → τ (zL^m)=zL^m → iLF (actL τ gL)=gF ((a % m)*N0):=by
  intro a ha τ hτm hτp
  have hτmO:actL τ zLm_O=zLm_O^a:=Subtype.ext (by change τ (zL^p)=(zL^p)^a;exact hτm)
  have hτpO:actL τ zLp_O=zLp_O:=Subtype.ext (by change τ (zL^m)=zL^m;exact hτp)
  simp only [gL,gF,map_neg,map_sum,map_mul,map_pow,hτmO,hτpO,heG,hfv]
  congr 1;refine 𝒥                rfl fun x _ => ?_
  congr 1
  have hlhs:((zFq1_O^N0)^a)^((m - (jOf x).1 % m) % m)=(((μUnit^(jOf x).1)^(-(((a % m)*N0:ℕ):ℤ)):(𝓞 F)ˣ):𝓞 F):=by
   have h1:((μUnit^(N0*(a*((m - (jOf x).1 % m) % m))):(𝓞 F)ˣ):𝓞 F)=((zFq1_O^N0)^a)^((m - (jOf x).1 % m) % m):=by
    simp [μUnit,pow_mul]
   rw [← h1];congr 1
   rw [← zpow_natCast μUnit (jOf x).1,← zpow_mul,← zpow_natCast]
   have heM:((q-1:ℕ):ℤ)∣(((N0*(a*((m - (jOf x).1 % m) % m)):ℕ):ℤ) - ((jOf x).1:ℤ)*(-(((a % m)*N0:ℕ):ℤ))):=by
    have hq1Z:((q-1:ℕ):ℤ)=(m:ℤ)*(N0:ℤ):=by exact_mod_cast hmN0.symm
    rw [hq1Z];push_cast
    have hcong:(m:ℤ)∣((a:ℤ)*(((m - (jOf x).1 % m) % m:ℕ):ℤ)+((jOf x).1:ℤ)*((a % m:ℕ):ℤ)):=by
     rw [← 𝓔                                ]
     have hlt:(jOf x).1 % m < m:=𝓲          _ (by omega)
     push_cast
     rw [𝔉            hlt.le,𝕫                ,zero_sub,𝓎               ]
     ring
    obtain ⟨k,hk⟩:=hcong
    refine ⟨k,?_⟩
    calc (N0:ℤ)*((a:ℤ)*(((m - (jOf x).1 % m) % m:ℕ):ℤ)) -
            ((jOf x).1:ℤ) * -(((a % m:ℕ):ℤ)*(N0:ℤ))
        = (N0:ℤ)*((a:ℤ)*(((m - (jOf x).1 % m) % m:ℕ):ℤ) +
            ((jOf x).1:ℤ)*((a % m:ℕ):ℤ)):=by ring
      _ = (m:ℤ)*(N0:ℤ)*k:=by rw [hk];ring
   obtain ⟨k,hk⟩:=heM
   have hexp:(((N0*(a*((m - (jOf x).1 % m) % m)):ℕ):ℤ))=((jOf x).1:ℤ)*(-(((a % m)*N0:ℕ):ℤ))+((q-1:ℕ):ℤ)*k:=by linarith
   have hμz:μUnit^((q-1:ℕ):ℤ)=1:=by rw [zpow_natCast];exact hμ_pow
   rw [hexp,zpow_add,zpow_mul μUnit ((q-1:ℕ):ℤ) k,hμz,one_zpow,mul_one]
  exact hlhs
 have hval_τgL:∀ {a:ℕ} (ha:a.Coprime m) (τ:Gal(L/ℚ)),τ (zL^p)=(zL^p)^a → τ (zL^m)=zL^m → actL τ gL≠0∧m*(emultiplicity PJL (Ideal.span {actL τ gL})).toNat=(p-1)*∑ i∈𝒜            f,(p^i*(a % m)) % m:=by
  intro a ha τ hτm hτp
  set a0:=a % m
  have hfO:a0 < m:=𝓲          a (by omega)
  have hg5:a0.Coprime m:=by
   change Nat.gcd (a % m) m=1
   rw [← 𝔈           m a,𝔀           ];exact ha.gcd_eq_one
  have hgM:1 ≤ a0:=𝒿                  fun h0=>by
   have:m∣a:=𝔍                      h0
   have hm1:m∣1:=by rw [← ha.gcd_eq_one];exact 𝓰           this (dvd_refl m)
   exact absurd (𝓌             one_pos hm1) (by omega)
  obtain ⟨d,heO,hb4,hd_wt⟩:=p55 hp.two_le hm hc6 hfO hg5 hbu
  have hN1:1 ≤ a0*N0:=𝕄           hgM hbh
  have hNlt:a0*N0 < p^f-1:=by
   rw [show p^f-1=q-1 from rfl,← hmN0]
   exact 𝖈                           hfO hbh
  obtain ⟨hgF_ne,hgF_dvd,hgF_ndvd⟩:=p56 hp hp2 hc6 hai PJF hPJF0
    (𝓑.mpr                hp.ne_zero) hv_pF
    (Subtype.ext (by change (zF^(q-1))^p=1;exact hzFp.pow_eq_one))
    (fun h1=>hzFp.ne_one hp.one_lt (congrArg Subtype.val h1))
    hπF_mem hπF_not ω ι_kF hω_mod hN1 hNlt heO (by dsimp only [a0];exact hb4)
  have hbN:iLF (actL τ gL)=gF (a0*N0):=hiLF_τgL ha τ hτm hτp
  have hhY:actL τ gL≠0:=fun h0=>hgF_ne (by rw [h0,map_zero] at hbN;exact hbN.symm)
  refine ⟨hhY,?_⟩
  have he_LF:Ideal.ramificationIdx' PJL PJF=1:=by
   set e:=Ideal.ramificationIdx' PJL PJF
   have hge1:1 ≤ e:=ideal_le_ramificationIdx hPJF0
    (by rw [pow_one,Ideal.dvd_iff_le,Ideal.map_le_iff_le_comap];exact hcG.over.le)
    (ideal_map_ne_bot_of_inj hbF hPJL0)
   have hd1:PJL^(p-1)∣Ideal.map (algebraMap ℤ (𝓞 L)) (Ideal.span {(p:ℤ)}):=by
    rw [← he_Lp];exact Ideal.dvd_iff_le.mpr Ideal.le_pow_ramificationIdx'
   have hd2:PJF^e∣Ideal.map (algebraMap (𝓞 L) (𝓞 F)) PJL:=Ideal.dvd_iff_le.mpr Ideal.le_pow_ramificationIdx'
   have hd3:PJF^((p-1)*e)∣Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.span {(p:ℤ)}):=by
    rw [mul_comm,pow_mul]
    refine dvd_trans (pow_dvd_pow_of_dvd hd2 (p-1)) ?_
    rw [← Ideal.map_pow,IsScalarTower.algebraMap_eq ℤ (𝓞 L) (𝓞 F),← Ideal.map_map,Ideal.dvd_iff_le]
    exact Ideal.map_mono (Ideal.dvd_iff_le.mp hd1)
   have hle:=ideal_le_ramificationIdx hPJF0 hd3
    (ideal_map_ne_bot_of_inj (algebraMap ℤ (𝓞 F)).injective_int haH)
   rw [hgH] at hle
   have hgm:0 < p-1:=by have:=hp.two_le;omega
   have hmul:p-1=(p-1)*e:=le_antisymm (Nat.le_mul_of_pos_right _ hge1) hle
   exact mul_left_cancel₀ hgm.ne' (hmul.symm.trans (mul_one (p-1)).symm)
  set vL:ℕ:=(emultiplicity PJL (Ideal.span {actL τ gL})).toNat
  have hek:emultiplicity PJL (Ideal.span {actL τ gL})=(vL:ℕ∞):=(ENat.natCast_toNat ((ideal_emult_ne_top hPJL0 hPJLm.ne_top
     (Ideal.span_singleton_eq_bot.not.mpr hhY)))).symm
  have hdL:PJL^vL∣Ideal.span {actL τ gL}:=pow_dvd_of_le_emultiplicity hek.ge
  have hndL:¬ (PJL^(vL+1)∣Ideal.span {actL τ gL}):=fun hd=>absurd (le_emultiplicity_of_pow_dvd hd) (by rw [hek];norm_cast;omega)
  have hhs:vL=∑ j:Fin f,d j:=by
   have hh9:PJF^vL∣Ideal.span {gF (a0*N0)}:=by
    have h1:Ideal.map iLF (PJL^vL)∣Ideal.map iLF (Ideal.span {actL τ gL}) :=
     let ⟨w,hw⟩:=hdL;⟨Ideal.map iLF w,by rw [← Ideal.map_mul,hw]⟩
    rw [Ideal.map_pow,Ideal.map_span,𝓢                  ,hbN] at h1
    have h2:PJF∣Ideal.map iLF PJL:=by
     rw [Ideal.dvd_iff_le]
     intro y hy
     exact Ideal.map_le_iff_le_comap.mpr hcG.over.le hy
    exact dvd_trans (pow_dvd_pow_of_dvd h2 vL) h1
   have hle1:vL ≤ ∑ j:Fin f,d j:=by
    by_contra hgt;push Not at hgt
    exact hgF_ndvd (dvd_trans (pow_dvd_pow PJF hgt) hh9)
   have hle2:∑ j:Fin f,d j ≤ vL:=by
    by_contra hgt;push Not at hgt
    apply hndL
    obtain ⟨M,hM⟩:=hdL
    have hdy:¬ (PJL∣M):=fun hMd=>hndL (by rw [hM,pow_succ];exact mul_dvd_mul_left _ hMd)
    have hgT:¬ (PJF∣Ideal.map iLF M):=by
     intro hMF
     apply hdy
     rw [Ideal.dvd_iff_le] at hMF ⊢
     intro z hz
     have:iLF z∈PJF:=hMF (Ideal.mem_map_of_mem iLF hz)
     exact hcG.over▸this
    have hmapM:Ideal.span {gF (a0*N0)}=(Ideal.map iLF PJL)^vL*Ideal.map iLF M:=by
     have:=congrArg (Ideal.map iLF) hM
     rwa [Ideal.map_span,𝓢                  ,hbN,Ideal.map_mul,Ideal.map_pow] at this
    have hprF:Prime PJF:=Ideal.prime_of_isPrime hPJF0 hPJFm.isPrime
    have hem1:emultiplicity PJF (Ideal.map iLF PJL) ≤ 1:=by
     by_contra h2;push Not at h2
     have hd2:PJF^2∣Ideal.map (algebraMap (𝓞 L) (𝓞 F)) PJL:=pow_dvd_of_le_emultiplicity (𝓚                      h2)
     have:=ideal_le_ramificationIdx hPJF0 hd2 (Ideal.map_ne_bot_of_ne_bot hPJL0)
     rw [he_LF] at this;omega
    have hem2:emultiplicity PJF (Ideal.map iLF M)=0:=emultiplicity_eq_zero.mpr hgT
    have hdO:=le_emultiplicity_of_pow_dvd
     (dvd_trans (pow_dvd_pow PJF hgt) hgF_dvd)
    rw [hmapM,emultiplicity_mul hprF,emultiplicity_pow hprF,hem2,add_zero] at hdO
    have hbad:((vL+1:ℕ):ℕ∞) ≤ (vL:ℕ)*1:=hdO.trans (mul_le_mul_right hem1 _)
    rw [mul_one] at hbad
    exact absurd (ENat.natCast_le_natCast.mp hbad) (by omega)
   omega
  rw [hhs,hd_wt]
 obtain ⟨τc,hτcm,hτcp,_⟩:=hτ_ex hc
 have hfD:gL≠0:=by
  obtain ⟨τ1,h1m,h1p,_⟩:=hτ_ex (𝔘                    m)
  obtain ⟨hne,_⟩:=hval_τgL (𝔘                    m) τ1 h1m h1p
  exact fun h0=>hne (by rw [h0,map_zero])
 have hτcgL_ne:actL τc gL≠0:=(hval_τgL hc τc hτcm hτcp).1
 let γL:L:=((gL:L)^c)/((actL τc gL:𝓞 L):L)
 have hγL_ne:γL≠0:=div_ne_zero
  (pow_ne_zero c (by exact_mod_cast hfD)) (by exact_mod_cast hτcgL_ne)
 have _ : IsGalois ℚ L:=IsCyclotomicExtension.isGalois {p*m} ℚ L
 have _ : IsGalois K L:=IsGalois.tower_top_of_isGalois ℚ K L
 have hγL_fix:∀ ρ:Gal(L/K),ρ γL=γL:=by
  intro ρ
  let ρQ:Gal(L/ℚ):=ρ.restrictScalars ℚ
  have hρm:ρQ (zL^p)=zL^p:=by
   rw [← hembKL_ζ];exact ρ.commutes zK
  have hρp_prim:IsPrimitiveRoot (ρQ (zL^m)) p:=hzLp.map_of_injective ρQ.injective
  obtain ⟨t,htp,hρp⟩:=hzLp.eq_pow_of_pow_eq_one hρp_prim.pow_eq_one
  have hfM:1 ≤ t:=𝒿                  fun h0=>by
   rw [h0,pow_zero] at hρp;exact hρp_prim.ne_one hp.one_lt hρp.symm
  have hhn:(t:kF)≠0:=fun h0=>𝔂                        hfM htp ((CharP.cast_eq_zero_iff kF p t).mp h0)
  let ut:kFˣ:=Units.mk0 (t:kF) hhn
  let ζ0:𝓞 L:=zLm_O^((jOf ut).1 % m)
  have hρ_gL:actL ρQ gL=ζ0*gL:=by
   have hρmO:actL ρQ zLm_O=zLm_O:=Subtype.ext (by change ρQ (zL^p)=zL^p;exact hρm)
   have hρpO:actL ρQ zLp_O=zLp_O^t:=Subtype.ext (by change ρQ (zL^m)=(zL^m)^t;exact hρp.symm)
   simp only [gL,map_neg,map_sum,map_mul,map_pow,hρmO,hρpO,mul_neg,𝒪             ]
   congr 1
   refine (𝓅                 (Equiv.mulLeft ut) _ _ fun x => ?_)
   simp only [Equiv.coe_mulLeft,← mul_assoc]
   congr 1
   ·
    dsimp only [ζ0];rw [← pow_add]
    have hic:(jOf (ut*x)).1 % m=((jOf ut).1+(jOf x).1) % m:=by
     have heq:μUnit^(jOf (ut*x)).1=μUnit^((jOf ut).1+(jOf x).1):=by
      rw [pow_add];exact ω.map_mul ut x
     have hgR:(jOf (ut*x)).1=((jOf ut).1+(jOf x).1) % (q-1):=by
      refine hμ_inj (jOf (ut*x)).2 (𝓲          _ (by omega)) ?_
      have h1:=congrArg (fun u:(𝓞 F)ˣ=>Ideal.Quotient.mk PJF (u:𝓞 F)) heq
      have hμ_red:μUnit^((jOf ut).1+(jOf x).1)=μUnit^(((jOf ut).1+(jOf x).1) % (q-1)):=by
       conv_lhs=>rw [← 𝒶               ((jOf ut).1+(jOf x).1) (q-1),pow_add,pow_mul,hμ_pow,one_pow,mul_one]
      rw [hμ_red] at h1;exact h1
     rw [hgR,𝔊                  _ hbu]
    have hdN:zLm_O^m=1:=Subtype.ext (by change (zL^p)^m=1;exact hzLm.pow_eq_one)
    have hcong:((m - (jOf x).1 % m) % m) % m=((jOf ut).1 % m+(m - (jOf (ut*x)).1 % m) % m) % m:=by
     change Nat.ModEq m _ _;rw [← 𝓶                          ]
     have h1:(jOf x).1 % m ≤ m:=(𝓲          _ (by omega)).le
     have h2:(jOf (ut*x)).1 % m ≤ m:=(𝓲          _ (by omega)).le
     have hjm:((jOf (ut*x)).1:ZMod m)=((jOf ut).1:ZMod m)+((jOf x).1:ZMod m):=by
      have:(((jOf (ut*x)).1 % m:ℕ):ZMod m)=((((jOf ut).1+(jOf x).1) % m:ℕ):ZMod m):=by
       rw [hic]
      simpa [𝓎               ] using this
     push_cast;simp only [𝓎               ]
     rw [𝔉            h1,𝔉            h2]
     simp only [𝕫                ,𝓎               ,hjm];ring
    conv_lhs=>rw [← 𝒶               ((m - (jOf x).1 % m) % m) m,pow_add,pow_mul,hdN,one_pow,mul_one,hcong]
    conv_rhs=>rw [← 𝒶               ((jOf ut).1 % m+(m - (jOf (ut*x)).1 % m) % m) m,pow_add,pow_mul,hdN,one_pow,mul_one]
   ·
    rw [← pow_mul]
    have htr:𝓆             (ZMod p) kF ((ut*x:kFˣ):kF)=(t:ZMod p)*𝓆             (ZMod p) kF (x:kF):=by
     have:((ut*x:kFˣ):kF)=(t:ZMod p)•(x:kF):=by
      simp [ut,𝒸               ]
     rw [this,LinearMap.map_smul,smul_eq_mul]
    have hv:(𝓆             (ZMod p) kF ((ut*x:kFˣ):kF)).val=(t*(𝓆             (ZMod p) kF (x:kF)).val) % p:=by
     rw [htr,𝔦           ,𝒷               ,𝕙              ]
    rw [hv]
    have hgQ:zLp_O^p=1:=Subtype.ext hzLp.pow_eq_one
    conv_lhs=>rw [← 𝒶               (t*(𝓆             (ZMod p) kF (x:kF)).val) p,pow_add,pow_mul,hgQ,one_pow,mul_one]
  have hcomm:ρQ*τc=τc*ρQ :=
   let eL:=IsCyclotomicExtension.autEquivPow L hbi
   eL.injective ((map_mul eL ρQ τc).trans ((mul_comm (eL ρQ) (eL τc)).trans (map_mul eL τc ρQ).symm))
  have hτc_ζ0:actL τc ζ0=ζ0^c:=by
   have:actL τc zLm_O=zLm_O^c:=Subtype.ext (by change τc (zL^p)=(zL^p)^c;exact hτcm)
   simp only [ζ0,map_pow,this,← pow_mul,mul_comm c]
  have hρ_τcgL:actL ρQ (actL τc gL)=ζ0^c*actL τc gL:=by
   have h1:actL ρQ (actL τc gL)=actL τc (actL ρQ gL):=Subtype.ext (AlgEquiv.congr_fun hcomm (gL:L))
   rw [h1,hρ_gL,map_mul,hτc_ζ0]
  have hζ0_ne:((ζ0:𝓞 L):L)≠0:=by
   change (zL^p)^((jOf ut).1 % m)≠0
   exact pow_ne_zero _ (hzLm.ne_zero (by omega))
  change ρQ (((gL:L)^c)/((actL τc gL:𝓞 L):L))=γL
  rw [map_div₀,map_pow]
  have h1:ρQ (gL:L)=(ζ0:L)*(gL:L):=(show ρQ (gL:L)=((actL ρQ gL:𝓞 L):L) from rfl).trans
    (congrArg (Subtype.val:𝓞 L → L) hρ_gL)
  have h2:ρQ ((actL τc gL:𝓞 L):L)=(ζ0:L)^c*((actL τc gL:𝓞 L):L):=(show ρQ ((actL τc gL:𝓞 L):L)=((actL ρQ (actL τc gL):𝓞 L):L) from rfl).trans
    (congrArg (Subtype.val:𝓞 L → L) hρ_τcgL)
  rw [h1,h2,mul_pow,mul_div_mul_left _ _ (pow_ne_zero c hζ0_ne)]
 have hγL_bot:γL∈(⊥ : IntermediateField K L):=by
  rw [← IsGalois.fixedField_top (F:=K) (E:=L)];exact fun ρ=>hγL_fix ρ.1
 rw [IntermediateField.mem_bot] at hγL_bot
 obtain ⟨γK,hγK⟩:=hγL_bot
 have hγK_eq:embKL γK=γL:=hγK
 have hγK_ne:γK≠0:=fun h0=>hγL_ne (by rw [← hγK_eq,h0,map_zero])
 obtain ⟨numK,denK,hdenK_mem,hγK_div⟩:=IsFractionRing.div_surjective (A:=𝓞 K) γK
 have hah:denK≠0:=nonZeroDivisors.ne_zero hdenK_mem
 have ha8:numK≠0:=fun h0=>hγK_ne (by simp [← hγK_div,h0])
 have hcT:iKL numK*actL τc gL=iKL denK*gL^c:=by
  apply Subtype.ext
  have h1:embKL (algebraMap (𝓞 K) K numK/algebraMap (𝓞 K) K denK)=(gL:L)^c/((actL τc gL:𝓞 L):L):=by rw [hγK_div];exact hγK_eq
  have hd1:embKL (algebraMap (𝓞 K) K denK)≠0:=(map_ne_zero embKL).mpr (fun h0=>hah (Subtype.ext h0))
  have hd2:((actL τc gL:𝓞 L):L)≠0:=by exact_mod_cast hτcgL_ne
  rw [map_div₀,div_eq_div_iff hd1 hd2] at h1
  change embKL (algebraMap (𝓞 K) K numK)*((actL τc gL:𝓞 L):L)=embKL (algebraMap (𝓞 K) K denK)*((gL:L)^c)
  exact h1.trans (mul_comm _ _)
 let Sm:Finset ℕ:=(𝒜            m).filter (fun a=>a.Coprime m)
 let IStick:Ideal (𝓞 K):=∏ a∈Sm,(Ideal.map (actK (sOf a)⁻¹).toRingHom pJ)^((c*a)/m)
 have haT:IStick≠0:=by
  refine 𝓦.mpr                       fun a _ => pow_ne_zero _ ?_
  intro h0;apply hpJ0
  have:=congrArg (Ideal.map (actK (sOf a)).toRingHom) h0
  simp only [Ideal.map_map] at this
  have hcomp:(actK (sOf a)).toRingHom.comp (actK (sOf a)⁻¹).toRingHom=RingHom.id (𝓞 K):=RingHom.ext fun x=>Subtype.ext (show (sOf a) ((sOf a)⁻¹ x.1)=x.1 by simp)
  rw [hcomp,Ideal.map_id] at this;exact this.trans Ideal.map_bot
 have hhI:∀ (qJ:Ideal (𝓞 K)),qJ.IsMaximal → (emultiplicity qJ (Ideal.span {numK})).toNat=(emultiplicity qJ (Ideal.span {denK}*IStick)).toNat:=by
  intro qJ hqJm
  have hqJ0:qJ ≠ ⊥ := (qJ.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'
  have hprqJ:Prime qJ:=Ideal.prime_of_isPrime hqJ0 hqJm.isPrime
  have hbk:∀ (QJ:Ideal (𝓞 L)) [hQJm:QJ.IsMaximal] [hloQ:QJ.LiesOver qJ]
    {z:𝓞 K} (hz:z≠0),
    (emultiplicity QJ (Ideal.span {iKL z})).toNat=Ideal.ramificationIdx' qJ QJ*(emultiplicity qJ (Ideal.span {z})).toNat :=
   fun QJ _ _ _ hz=>p66 haL qJ QJ hz
  have haB:∀ (Q:Ideal (𝓞 K)) [hQm:Q.IsMaximal] (hQ0:Q ≠ ⊥)
    {A B:Ideal (𝓞 K)} (hA:A≠0) (hB:B≠0),
    (emultiplicity Q (A*B)).toNat=(emultiplicity Q A).toNat+(emultiplicity Q B).toNat :=
   fun Q _ hQ0 _ _ hA hB=>p65 Q hQ0 hA hB
  have hgf:∀ (Q:Ideal (𝓞 L)) [hQm:Q.IsMaximal] (hQ0:Q ≠ ⊥)
    {A B:Ideal (𝓞 L)} (hA:A≠0) (hB:B≠0),
    (emultiplicity Q (A*B)).toNat=(emultiplicity Q A).toNat+(emultiplicity Q B).toNat :=
   fun Q _ hQ0 _ _ hA hB=>p65 Q hQ0 hA hB
  have hdK:∀ {z:𝓞 K},z≠0 → iKL z≠0:=fun hz h0=>hz (haL (by rw [map_zero];exact h0))
  by_cases hp_in_qJ:(p:𝓞 K)∈qJ
  ·
   have hlo_qJp:qJ.LiesOver (Ideal.span {(p:ℤ)}):=by
    have hle:Ideal.span {(p:ℤ)} ≤ Ideal.comap (algebraMap ℤ (𝓞 K)) qJ:=by
     rw [Ideal.span_le,𝓂                       ];change algebraMap ℤ (𝓞 K) (p:ℤ)∈qJ
     simpa using hp_in_qJ
    have hpmZ:(Ideal.span {(p:ℤ)}).IsMaximal:=PrincipalIdealRing.isMaximal_of_irreducible (𝔄.mp                       hp).irreducible
    exact ⟨hpmZ.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle⟩
   obtain ⟨σ,hσ_eq⟩:=Ideal.exists_smul_eq_of_isGaloisGroup
    (Ideal.span {(p:ℤ)}) pJ qJ Gal(K/ℚ)
   let ua:(ZMod m)ˣ:=IsCyclotomicExtension.autEquivPow K ho σ⁻¹
   set a:ℕ:=(ua:ZMod m).val
   have hal:a.Coprime m:=𝓜                         ua
   have ha_Sm:a∈Sm:=𝒰.mpr                 ⟨𝒱.mpr                (𝓪           _),hal⟩
   have hho:(sOf a)⁻¹ = σ:=by
    have h1:sOf a=σ⁻¹ := by
     simp only [sOf,dif_pos hal,autK,MulEquiv.toMonoidHom_eq_coe,MonoidHom.coe_coe]
     have hu:𝒦                  a hal=ua:=Units.ext (𝒯                     (ua:ZMod m))
     rw [hu];exact (IsCyclotomicExtension.autEquivPow K ho).symm_apply_apply σ⁻¹
    rw [h1,inv_inv]
   have haS:qJ=Ideal.map (actK (sOf a)⁻¹).toRingHom pJ:=by
    rw [hho,← hσ_eq];rfl
   obtain ⟨τa,hτam,hτap,hτa_ext⟩:=hτ_ex hal
   let QJ:Ideal (𝓞 L):=Ideal.map (actL τa⁻¹).toRingHom PJL
   have hQJm:QJ.IsMaximal:=Ideal.map_isMaximal_of_equiv (actL τa⁻¹)
   have hQJ0:QJ ≠ ⊥ := (QJ.bot_lt_of_maximal (RingOfIntegers.not_isField L)).ne'
   have hcL:QJ.LiesOver qJ:=by
    refine ⟨?_⟩
    ext x
    change x∈qJ ↔ iKL x∈Ideal.map (actL τa⁻¹).toRingHom PJL
    have h1:x∈qJ ↔ actK (sOf a) x∈pJ:=by
     rw [haS]
     constructor
     ·intro hx
      have:=Ideal.mem_map_of_mem (actK (sOf a)).toRingHom hx
      rw [Ideal.map_map] at this
      have hc':(actK (sOf a)).toRingHom.comp (actK (sOf a)⁻¹).toRingHom=RingHom.id (𝓞 K):=by
       apply RingHom.ext;intro y;apply Subtype.ext;change (sOf a) ((sOf a)⁻¹ y.1)=y.1;simp
      rwa [hc',Ideal.map_id] at this
     ·intro hx
      have:=Ideal.mem_map_of_mem (actK (sOf a)⁻¹).toRingHom hx
      have hcan:actK (sOf a)⁻¹ (actK (sOf a) x)=x:=Subtype.ext (by change (sOf a)⁻¹ ((sOf a) x.1)=x.1;simp)
      exact hcan▸this
    have h2:iKL x∈Ideal.map (actL τa⁻¹).toRingHom PJL ↔ actL τa (iKL x)∈PJL:=by
     constructor
     ·intro hx
      have:=Ideal.mem_map_of_mem (actL τa).toRingHom hx
      rw [Ideal.map_map] at this
      have hc':(actL τa).toRingHom.comp (actL τa⁻¹).toRingHom=RingHom.id (𝓞 L):=by
       apply RingHom.ext;intro y;apply Subtype.ext;change τa (τa⁻¹ y.1)=y.1;simp
      rwa [hc',Ideal.map_id] at this
     ·intro hx
      have:=Ideal.mem_map_of_mem (actL τa⁻¹).toRingHom hx
      have hcan:actL τa⁻¹ (actL τa (iKL x))=iKL x:=Subtype.ext (by change τa⁻¹ (τa (iKL x).1)=(iKL x).1;simp)
      exact hcan▸this
    have hext:actL τa (iKL x)=iKL (actK (sOf a) x):=Subtype.ext (hτa_ext x.1)
    have h3:iKL (actK (sOf a) x)∈PJL ↔ actK (sOf a) x∈pJ:=by
     rw [← hcomap_KL];rfl
    rw [h1,h2,hext,h3]
   have hlo_QJp:QJ.LiesOver (Ideal.span {(p:ℤ)}):=Ideal.LiesOver.trans QJ qJ (Ideal.span {(p:ℤ)})
   have hgP:Ideal.ramificationIdx' qJ QJ=p-1:=by
    have:Module.IsTorsionFree (𝓞 K) (𝓞 L):=Module.isTorsionFree_iff_algebraMap_injective.mpr haL
    have h1:qJ.ramificationIdx ℤ=1:=IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd
      (m:=m) (p:=p) (K:=K) (P:=qJ) hpm
    have h2:QJ.ramificationIdx ℤ=p-1:=by
     simpa using IsCyclotomicExtension.Rat.ramificationIdx_eq (n:=p*m) (m:=m)
      (p:=p) (k:=0) (K:=L) (P:=QJ) (by simp) hpm
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ hqJ0]
    have hmul:=Ideal.ramificationIdx_tower (R:=ℤ) (S:=𝓞 K) (T:=𝓞 L) (q:=qJ) (r:=QJ)
    rw [h2,h1,one_mul] at hmul;exact hmul.symm
   have hc7:∀ y:𝓞 L,emultiplicity QJ (Ideal.span {y})=emultiplicity PJL (Ideal.span {actL τa y}):=by
    intro y
    let eI:Ideal (𝓞 L) ≃* Ideal (𝓞 L):={
      toFun:=Ideal.map (actL τa).toRingHom
      invFun:=Ideal.map (actL τa⁻¹).toRingHom
      left_inv:=fun J=>by
       rw [Ideal.map_map,show (actL τa⁻¹).toRingHom.comp (actL τa).toRingHom=RingHom.id _ from RingHom.ext fun z=>Subtype.ext (show τa⁻¹ (τa z.1)=z.1 by simp),Ideal.map_id]
      right_inv:=fun J=>by
       rw [Ideal.map_map,show (actL τa).toRingHom.comp (actL τa⁻¹).toRingHom=RingHom.id _ from RingHom.ext fun z=>Subtype.ext (show τa (τa⁻¹ z.1)=z.1 by simp),Ideal.map_id]
      map_mul':=fun J₁ J₂=>Ideal.map_mul _ J₁ J₂ }
    have h1:eI QJ=PJL:=eI.right_inv PJL
    have h2:eI (Ideal.span {y})=Ideal.span {actL τa y}:=by
     change Ideal.map (actL τa).toRingHom (Ideal.span {y}) = _
     rw [Ideal.map_span,𝓢                  ];rfl
    rw [← h1,← h2];exact (emultiplicity_map_eq eI).symm
   have hdn:Ideal.span {iKL numK}*Ideal.span {actL τc gL}=Ideal.span {iKL denK}*(Ideal.span {gL})^c:=by
    rw [Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,hcT]
   have hbd:=congrArg (fun I=>(emultiplicity QJ I).toNat) hdn
   have hQJ0:QJ ≠ ⊥ := (QJ.bot_lt_of_maximal (RingOfIntegers.not_isField L)).ne'
   have htmL:∀ {A B:Ideal (𝓞 L)},A≠0 → B≠0 → (emultiplicity QJ (A*B)).toNat=(emultiplicity QJ A).toNat+(emultiplicity QJ B).toNat:=fun hA hB=>by
     rw [emultiplicity_mul (Ideal.prime_of_isPrime hQJ0 hQJm.isPrime),ENat.toNat_add (ideal_emult_ne_top hQJ0 hQJm.ne_top hA) (ideal_emult_ne_top hQJ0 hQJm.ne_top hB)]
   rw [htmL (Ideal.span_singleton_eq_bot.not.mpr (hdK ha8))
      (Ideal.span_singleton_eq_bot.not.mpr hτcgL_ne),
     htmL (Ideal.span_singleton_eq_bot.not.mpr (hdK hah))
      (pow_ne_zero c (Ideal.span_singleton_eq_bot.not.mpr hfD)),
     hbk QJ ha8,hbk QJ hah,hgP,
     Ideal.span_singleton_pow,hc7 (actL τc gL),hc7 (gL^c),
     map_pow,← Ideal.span_singleton_pow,
     emultiplicity_pow (Ideal.prime_of_isPrime hPJL0 hPJLm.isPrime)] at hbd
   have hew:((c:ℕ∞)*emultiplicity PJL (Ideal.span {actL τa gL})).toNat=c*(emultiplicity PJL (Ideal.span {actL τa gL})).toNat:=by
    have hgp:=(ideal_emult_ne_top hPJL0 hPJLm.ne_top
      (Ideal.span_singleton_eq_bot.not.mpr (hval_τgL hal τa hτam hτap).1))
    set k:=(emultiplicity PJL (Ideal.span {actL τa gL})).toNat
    have hk:emultiplicity PJL (Ideal.span {actL τa gL})=(k:ℕ∞):=(ENat.natCast_toNat hgp).symm
    rw [hk,← 𝓓           ,ENat.toNat_natCast]
   rw [hew] at hbd
   have hva:=(hval_τgL hal τa hτam hτap).2
   have hvca:m*(emultiplicity PJL (Ideal.span {actL (τa*τc) gL})).toNat=(p-1)*∑ i∈𝒜            f,(p^i*((c*a) % m)) % m:=(hval_τgL (hc.mul_left hal) (τa*τc)
     (by change τa (τc (zL^p)) = _;rw [hτcm,map_pow,hτam,← pow_mul,mul_comm a c])
     (by change τa (τc (zL^m)) = _;rw [hτcp,hτap])).2
   have hfc:actL τa (actL τc gL)=actL (τa*τc) gL:=rfl
   rw [hfc] at hbd
   have hee:(emultiplicity qJ (Ideal.span {numK})).toNat=(emultiplicity qJ (Ideal.span {denK})).toNat+∑ i∈𝒜            f,(c*((p^i*a) % m))/m:=p63 hm hp.two_le (𝓪           (ua:ZMod m)) hbd hvca hva
   have hec:(emultiplicity qJ IStick).toNat=∑ i∈𝒜            f,(c*((p^i*a) % m))/m:=p60 hm K ho pJ hp hpm hpcop h6 haH
     haw c qJ hqJ0 ua haS
   rw [haB qJ hqJ0 (Ideal.span_singleton_eq_bot.not.mpr hah) haT,hec,hee]
  ·
   obtain ⟨QJ,hQJm,hcom_QJqJ⟩:=Ideal.exists_ideal_over_maximal_of_isIntegral qJ (Ideal.comap_bot_le_of_injective _ haL)
   have hcL:QJ.LiesOver qJ:=⟨hcom_QJqJ.symm⟩
   obtain ⟨QJF,hQJFm,hcom_QJF⟩:=Ideal.exists_ideal_over_maximal_of_isIntegral QJ (Ideal.comap_bot_le_of_injective _ hbF)
   have hgK:QJF.LiesOver QJ:=⟨hcom_QJF.symm⟩
   have hQJ0:QJ ≠ ⊥ := (QJ.bot_lt_of_maximal (RingOfIntegers.not_isField L)).ne'
   have haV:(p:𝓞 F)∉QJF:=fun hmem=>hp_in_qJ (by
    have h1:(p:𝓞 L)∈QJ:=by
     have:iLF (p:𝓞 L)∈QJF:=by simpa using hmem
     exact hgK.over▸this
    have:iKL (p:𝓞 K)∈QJ:=by simpa using h1
    exact hcL.over▸this)
   have hed:∀ {M:ℕ},1 ≤ M → M < q-1 → gF M∉QJF:=fun {M} hM1 hMlt=>p59 hp kF hai F zFp_O hzFp μUnit hμ_pow
     (fun {j} hj1 hjlt h1=>absurd ((hzFq1.pow_eq_one_iff_dvd j).mp
      (by have h2:(algebraMap (𝓞 F) F) (zFq1_O^j)=1:=congrArg Subtype.val h1;rw [map_pow] at h2;exact h2))
      (𝔂                        hj1 hjlt)) ω
     (by
      have hinj:𝒹                  jOf:=fun x₁ x₂ h=>Units.ext (ι_kF.injective ((hjOf x₁).symm.trans (h▸hjOf x₂)))
      have hsurj:𝒾                   jOf:=((Fintype.bijective_iff_injective_and_card jOf).mpr
        ⟨hinj,by rw [𝔛                 ,hai,Fintype.card_fin]⟩).2
      obtain ⟨x₀,hx₀⟩:=hsurj ⟨1,by omega⟩
      exact ⟨x₀,by change μUnit^(jOf x₀).1=μUnit;rw [hx₀,pow_one]⟩)
     QJF haV hM1 hMlt
   have hc8:gL∉QJ:=fun hmem=>by
    have h1:iLF gL=gF N0:=by
     have h1':=hiLF_τgL (𝔘                    m) 1 (by simp) (by simp)
     have ha1:actL 1 gL=gL:=Subtype.ext rfl
     rwa [ha1,𝓺                (by omega:1 < m),one_mul] at h1'
    apply hed hbh (by
     rw [← hmN0];exact lt_mul_of_one_lt_left (by omega) hm)
    rw [← h1]
    have:gL∈Ideal.comap (algebraMap (𝓞 L) (𝓞 F)) QJF:=hcom_QJF.symm▸hmem
    exact this
   have hτcgL_not_QJ:actL τc gL∉QJ:=fun hmem=>by
    have h1:=hiLF_τgL hc τc hτcm hτcp
    have hhd:1 ≤ c % m:=𝒿                  fun h0=>by
     have hm1:m∣1:=by
      rw [← hc.gcd_eq_one];exact 𝓰           (𝔍                      h0) (dvd_refl m)
     exact absurd (𝓌             one_pos hm1) (by omega)
    apply hed (𝕄           hhd hbh) (by
     rw [← hmN0];exact 𝖈                           (𝓲          c (by omega)) hbh)
    rw [← h1]
    have:actL τc gL∈Ideal.comap (algebraMap (𝓞 L) (𝓞 F)) QJF:=hcom_QJF.symm▸hmem
    exact this
   have hfi:(emultiplicity qJ (Ideal.span {numK})).toNat=(emultiplicity qJ (Ideal.span {denK})).toNat:=p62 qJ hqJ0 QJ hQJ0 hQJm ha8 hah
     (fun _ _ h=>Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h)))
     (fun hx=>hbk QJ hx) hτcgL_not_QJ hc8 c hcT
   have hdV:(emultiplicity qJ IStick).toNat=0:=p61 qJ hqJm.isPrime Sm
     (fun b=>Ideal.map (actK (sOf b)⁻¹).toRingHom pJ) (fun b=>(c*b)/m)
     hp_in_qJ fun b _ => by
      have h1:(actK (sOf b)⁻¹).toRingHom (p:𝓞 K)=(p:𝓞 K):=map_natCast _ p;rw [← h1];exact Ideal.mem_map_of_mem _ h6
   rw [haB qJ hqJ0 (Ideal.span_singleton_eq_bot.not.mpr hah) haT,hdV,add_zero,hfi]
 obtain ⟨γ,hγ0,hI_eq⟩:=p64 ha8 hah haT hhI
 refine ⟨γ,hγ0,?_⟩
 rw [hI_eq];dsimp only [IStick,Sm]
 rw [← ċ                 ]
 refine 𝓒                 rfl fun a _ => ?_
 simp only [sOf,dif_pos (𝒰.mp                 a.2).2,autK,actK]
theorem stickelberger_annihilates {m:ℕ} [NeZero m] (hm:2 ≤ m)
  (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
  {c:ℕ} (hc:c.Coprime m) (C:ClassGroup (𝓞 K)) :
  let hirr:=𝒢                                     (n:=m) (by omega)
  let aut:(ZMod m)ˣ →* Gal(K/ℚ):=(IsCyclotomicExtension.autEquivPow K hirr).symm.toMonoidHom
  let actO:Gal(K/ℚ) → (𝓞 K ≃+* 𝓞 K):=fun σ=>RingOfIntegers.mapRingEquiv σ.toRingEquiv
  ∏ a∈((𝒜            m).filter (fun a=>a.Coprime m)).attach,(classGroupMap (actO (aut (𝒦                  a.1 (𝒰.mp                 a.2).2))⁻¹) C) ^
    ((c*a.1)/m)=1:=by
 classical
 dsimp only
 let hirr:=𝒢                                     (n:=m) (by omega)
 let aut:(ZMod m)ˣ →* Gal(K/ℚ):=(IsCyclotomicExtension.autEquivPow K hirr).symm.toMonoidHom
 let actO:Gal(K/ℚ) → (𝓞 K ≃+* 𝓞 K):=fun σ=>RingOfIntegers.mapRingEquiv σ.toRingEquiv
 let Sm:=(𝒜            m).filter (fun a=>a.Coprime m)
 let θ:ClassGroup (𝓞 K) →* ClassGroup (𝓞 K):={
   toFun:=fun X=>∏ a∈Sm.attach,
    (classGroupMap (actO (aut (𝒦                  a.1 (𝒰.mp                 a.2).2))⁻¹) X) ^
     ((c*a.1)/m)
   map_one':=by simp
   map_mul':=fun X Y=>by
    rw [← Finset.prod_mul_distrib]
    exact 𝓒                 rfl fun a _ => by rw [map_mul,mul_pow] }
 change θ C=1
 have h2m0:Ideal.span {((2*m:ℕ):𝓞 K)}≠0:=Ideal.span_singleton_eq_bot.not.mpr (𝓑.mpr                (by omega))
 let bad:Finset (Ideal (𝓞 K)):=(UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((2*m:ℕ):𝓞 K)})).toFinset
 have hbad:∀ Q∈bad,Q.IsMaximal∧Q ≠ ⊥ := fun Q hQ=>by
  have hpr:=UniqueFactorizationMonoid.prime_of_normalized_factor Q (𝓊.mp                     hQ)
  exact ⟨(Ideal.isPrime_of_prime hpr).isMaximal hpr.ne_zero,hpr.ne_zero⟩
 obtain ⟨J,hJ0,hJ_disj,hJ_mk⟩:=p57 C bad hbad
 rw [← hJ_mk]
 have hind:∀ (I:Ideal (𝓞 K)),∀ (hI0:I≠0),(∀ Q∈bad,¬ (I ≤ Q)) → θ (ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_of_ne_zero hI0⟩)=1:=by
  intro I
  refine UniqueFactorizationMonoid.induction_on_prime I
   (fun hI0 _ => absurd rfl hI0)
   (fun {U} hu hU0 _ => by
    have hU1:U=1:=(Ideal.isUnit_iff.mp hu).trans Ideal.one_eq_top.symm
    have:(⟨U,mem_nonZeroDivisors_of_ne_zero hU0⟩:(Ideal (𝓞 K))⁰)=1:=Subtype.ext hU1
    rw [this,map_one,map_one])
   (fun A P hA0 hP ih hI0 hAP_disj => ?_)
  have hP0:P ≠ ⊥ := hP.ne_zero
  have hPm:P.IsMaximal:=(Ideal.isPrime_of_prime hP).isMaximal hP0
  have hga:∀ Q∈bad,¬ (A ≤ Q):=fun Q hQ hle=>hAP_disj Q hQ ((Ideal.mul_le.mpr fun p' _ a' ha'=>A.mul_mem_left p' ha').trans hle)
  have hgj:ClassGroup.mk0 ⟨P*A,mem_nonZeroDivisors_of_ne_zero hI0⟩=ClassGroup.mk0 ⟨P,mem_nonZeroDivisors_of_ne_zero hP0⟩*ClassGroup.mk0 ⟨A,mem_nonZeroDivisors_of_ne_zero hA0⟩:=by
   rw [← map_mul];rfl
  rw [hgj,map_mul,ih hA0 hga,mul_one]
  have hd7:((2*m:ℕ):𝓞 K)∉P:=fun hmem=>by
   have hd:P∣Ideal.span {((2*m:ℕ):𝓞 K)}:=by
    rwa [Ideal.dvd_iff_le,Ideal.span_le,𝓂                       ]
   have hPbad:P∈bad:=by
    obtain ⟨Q,hQmem,hQass⟩:=UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd h2m0 hP.irreducible hd
    rw [← associated_iff_eq.mp hQass] at hQmem
    exact 𝓊.mpr                     hQmem
   exact hAP_disj P hPbad (Ideal.mul_le.mpr fun p' hp' a' _ => P.mul_mem_right a' hp')
  let pZ:Ideal ℤ:=Ideal.comap (algebraMap ℤ (𝓞 K)) P
  have heo:pZ.IsPrime:=inferInstance
  have hik:pZ ≠ ⊥ := by
   intro hbot
   exact hP0 (Ideal.eq_bot_of_comap_eq_bot (R:=ℤ) hbot)
  obtain ⟨z,hz⟩:=Submodule.IsPrincipal.principal pZ
  set p:ℕ:=z.natAbs
  have hbs:pZ=Ideal.span {(p:ℤ)}:=by
   rw [hz]
   rcases 𝖔             z with h | h
   ·rw [h]
   ·rw [h];exact Ideal.span_singleton_neg _
  have hbJ:p.Prime:=by
   have hz0:z≠0:=fun h0=>hik (by simp [hz,h0])
   have hprZ:Prime (p:ℤ):=by
    have:(Ideal.span {(p:ℤ)}).IsPrime:=hbs▸heo
    rwa [Ideal.span_singleton_prime (𝓑.mpr                (Int.natAbs_ne_zero.mpr hz0))] at this
   exact 𝔄.mpr                       hprZ
  have hp2:p≠2:=fun h2=>hd7 (by
   rw [h2] at hbs
   have h2in:(2:𝓞 K)∈P:=by
    have:(2:ℤ)∈pZ:=hbs▸Ideal.mem_span_singleton_self 2
    simpa [pZ] using this
   rw [𝓓           ];exact P.mul_mem_right _ h2in)
  have hpm:¬ (p∣m):=fun hdm=>hd7 (by
   obtain ⟨k,rfl⟩:=hdm
   have hpin:(p:𝓞 K)∈P:=by
    have:(p:ℤ)∈pZ:=hbs▸Ideal.mem_span_singleton_self (p:ℤ)
    simpa [pZ] using this
   push_cast
   rw [show (2:𝓞 K)*((p:𝓞 K)*(k:𝓞 K))=(p:𝓞 K)*(2*(k:𝓞 K)) by ring]
   exact P.mul_mem_right _ hpin)
  have hloP:P.LiesOver (Ideal.span {(p:ℤ)}):=⟨hbs.symm⟩
  obtain ⟨γ,hγ0,hγ_span⟩:=p67 hm K P hbJ hp2 hpm hc
  have hgO:∀ (e:𝓞 K ≃+* 𝓞 K),Ideal.map e.toRingHom P ≠ ⊥ := fun e=>by
   have _ : (Ideal.map e.toRingHom P).IsMaximal:=Ideal.map_isMaximal_of_equiv e
   exact ((Ideal.map e.toRingHom P).bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'
  have heQ:∀ (e:𝓞 K ≃+* 𝓞 K),classGroupMap e (ClassGroup.mk0 ⟨P,mem_nonZeroDivisors_of_ne_zero hP0⟩)=ClassGroup.mk0 ⟨Ideal.map e.toRingHom P,mem_nonZeroDivisors_of_ne_zero (hgO e)⟩:=by
   intro e
   simp only [classGroupMap,MulEquiv.toMonoidHom_eq_coe,MonoidHom.coe_coe,ClassGroup.mulEquiv,MulEquiv.trans_apply,ClassGroup.equiv_mk0]
   apply (ClassGroup.equiv (FractionRing (𝓞 K))).injective
   rw [MulEquiv.apply_symm_apply,ClassGroup.equiv_mk0]
   change QuotientGroup.mk _ = QuotientGroup.mk _
   congr 1;apply Units.ext;apply FractionalIdeal.coeToSubmodule_injective
   ext x
   change x∈(FractionalIdeal.ringEquivOfRingEquiv (FractionRing (𝓞 K))
     (FractionRing (𝓞 K)) e (P:FractionalIdeal (𝓞 K)⁰ (FractionRing (𝓞 K)))).val ↔
    x∈((Ideal.map e.toRingHom P:FractionalIdeal (𝓞 K)⁰ (FractionRing (𝓞 K)))).val
   rw [FractionalIdeal.ringEquivOfRingEquiv_apply_val,Submodule.mem_map]
   constructor
   ·rintro ⟨_,hxP,rfl⟩
    obtain ⟨a,ha,rfl⟩:=(FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hxP
    exact (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨e a,Ideal.mem_map_of_mem e.toRingHom ha,(IsFractionRing.semilinearEquivOfRingEquiv_algebraMap _ _ e a).symm⟩
   ·intro hx
    obtain ⟨b,hb,rfl⟩:=(FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hx
    obtain ⟨a,ha,rfl⟩:=(Ideal.mem_map_iff_of_surjective _ e.surjective).mp hb
    exact ⟨algebraMap (𝓞 K) _ a,(FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨a,ha,rfl⟩,IsFractionRing.semilinearEquivOfRingEquiv_algebraMap _ _ e a⟩
  dsimp only [θ,MonoidHom.coe_mk,OneHom.coe_mk]
  let fP:{a // a∈Sm} → (Ideal (𝓞 K))⁰ := fun x=>⟨Ideal.map (actO (aut (𝒦                  x.1 (𝒰.mp                 x.2).2))⁻¹).toRingHom P,mem_nonZeroDivisors_of_ne_zero (by
     intro hb;apply hP0
     let e:=actO (aut (𝒦                  x.1 (𝒰.mp                 x.2).2))⁻¹
     have hc':e.symm.toRingHom.comp e.toRingHom=RingHom.id _ := RingHom.ext fun y=>e.symm_apply_apply y
     have:=congrArg (Ideal.map e.symm.toRingHom) hb
     rw [Ideal.map_map,hc',Ideal.map_id] at this;exact this.trans Ideal.map_bot)⟩
  have hθP:(∏ a∈Sm.attach,(classGroupMap (actO (aut (𝒦                  a.1 (𝒰.mp                 a.2).2))⁻¹))
     (ClassGroup.mk0 ⟨P,mem_nonZeroDivisors_of_ne_zero hP0⟩)^(c*a.1/m)) =
    ClassGroup.mk0 (∏ a∈Sm.attach,fP a^(c*a.1/m)):=by
   rw [map_prod];refine 𝓒                 rfl fun a _ => ?_
   rw [map_pow,heQ]
  rw [hθP]
  refine (ClassGroup.mk0_eq_one_iff _).mpr ⟨γ,?_⟩
  have hcoe:((∏ a∈Sm.attach,fP a^(c*a.1/m):(Ideal (𝓞 K))⁰):Ideal (𝓞 K))=∏ a∈Sm.attach,(fP a:Ideal (𝓞 K))^(c*a.1/m):=by
   classical
   refine 𝓛                   Sm.attach rfl fun a s has ih => ?_
   rw [𝓉                  has,𝓉                  has,Submonoid.coe_mul,ih,SubmonoidClass.coe_pow]
  exact hcoe.trans hγ_span.symm
 exact hind J hJ0 hJ_disj
end
section
open Ideal NumberField
private lemma inertia_pow_step' {S:Type*} [CommRing S] [IsDedekindDomain S]
  (P:Ideal S) [hPm:P.IsMaximal]
  (σ:S ≃+* S) (hI:∀ y:S,σ y-y∈P)
  {s π:S} (hs:s∉P) (hπ:π∈P) (hsP:∀ z∈P,π∣s*z)
  (hπ2:σ π-π∈P^2) :
  ∀ m:ℕ,1 ≤ m → ∀ d∈P^m,σ d-d∈P^(m+1):=by
 have hcop:IsCoprime (Ideal.span {s}) P:=by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  have heq:=hPm.eq_of_le hne le_sup_right
  exact hs (heq.symm▸Ideal.mem_sup_left (Ideal.mem_span_singleton_self s))
 have het:∀ {k:ℕ}{w:S},s*w∈P^k → w∈P^k:=by
  intro k w hsw
  obtain ⟨a,ha,b,hb,hab⟩:=Ideal.isCoprime_iff_exists.mp (hcop.pow_right (n:=k))
  rw [Ideal.mem_span_singleton] at ha
  rcases ha with ⟨a',rfl⟩
  have:w=a'*(s*w)+b*w:=by
   calc w=(s*a'+b)*w:=by rw [hab,one_mul]
     _ = a'*(s*w)+b*w:=by ring
  rw [this]
  exact (P^k).add_mem ((P^k).mul_mem_left _ hsw) ((P^k).mul_mem_right _ hb)
 have hbase:∀ d∈P,σ d-d∈P^2:=by
  intro d hd
  obtain ⟨b,hb⟩:=hsP d hd
  have hσd:σ d∈P:=by have:=P.add_mem (hI d) hd;rwa [sub_add_cancel] at this
  have hσhb:σ s*σ d=σ π*σ b:=by simpa [map_mul] using congrArg σ hb
  have hid:s*(σ d-d)=σ b*(σ π-π)+(σ b-b)*π - (σ s-s)*σ d:=by
   linear_combination hσhb-hb
  refine het ?_
  rw [hid,sq]
  refine (P*P).sub_mem ((P*P).add_mem ((P*P).mul_mem_left _ (by rwa [← sq]))
   (Ideal.mul_mem_mul (hI b) hπ)) (Ideal.mul_mem_mul (hI s) hσd)
 intro m hm
 induction m,hm using 𝕼                with
 | base=>simpa using hbase
 | succ m _ ih =>
  intro d hd
  rw [pow_succ'] at hd
  refine Submodule.smul_induction_on hd ?_ ?_
  ·intro u hu v hv
   have hσv:σ v∈P^m:=by
    have:=(P^m).add_mem (Ideal.pow_le_pow_right (𝔤           m) (ih v hv)) hv
    rwa [sub_add_cancel] at this
   simp only [smul_eq_mul]
   rw [show σ (u*v)-u*v=(σ u-u)*σ v+u*(σ v-v) by rw [map_mul];ring]
   refine (P^(m+1+1)).add_mem ?_ ?_
   ·rw [show m+1+1=2+m by omega,pow_add]
    exact Ideal.mul_mem_mul (hbase u hu) hσv
   ·rw [pow_succ'];exact Ideal.mul_mem_mul hu (ih v hv)
  ·intro x y hx hy
   rw [show σ (x+y) - (x+y)=(σ x-x)+(σ y-y) by rw [map_add];ring]
   exact (P^(m+1+1)).add_mem hx hy
theorem tame_inertia_pow_eq_one {E F:Type*} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [IsGalois E F]
  (hab:∀ σ τ:Gal(F/E),σ*τ=τ*σ)
  {N:ℕ} (hcard:𝓠        Gal(F/E)=3^N)
  (qJ:Ideal (𝓞 E)) [hqJm:qJ.IsMaximal] (h3:(3:𝓞 E)∉qJ)
  (PJ:Ideal (𝓞 F)) [hPJm:PJ.IsMaximal] [hlo:PJ.LiesOver qJ]
  (σ:Gal(F/E)) (hσ:σ∈Ideal.inertia Gal(F/E) PJ) :
  σ^(𝓠        (𝓞 E ⧸ qJ)-1)=1:=by
 have hqJ0:qJ ≠ ⊥ := (qJ.bot_lt_of_maximal (RingOfIntegers.not_isField E)).ne'
 have hPJ0:PJ ≠ ⊥ := (PJ.bot_lt_of_maximal (RingOfIntegers.not_isField F)).ne'
 have hae:∀ {u w:𝓞 F}{k:ℕ},u∉PJ → u*w∈PJ^k → w∈PJ^k:=fun {u w k} hu hmem=>by
  have hcop:IsCoprime (Ideal.span {u}) (PJ^k):=(Ideal.isCoprime_iff_sup_eq.mpr
   (by_contra fun hne=>hu ((hPJm.eq_of_le hne le_sup_right).symm▸Ideal.mem_sup_left (Ideal.mem_span_singleton_self u)))).pow_right
  obtain ⟨a,ha,b,hb,hab⟩:=Ideal.isCoprime_iff_exists.mp hcop
  obtain ⟨a',rfl⟩:=Ideal.mem_span_singleton.mp ha
  rw [show w=a'*(u*w)+b*w by linear_combination w*hab.symm]
  exact (PJ^k).add_mem ((PJ^k).mul_mem_left _ hmem) ((PJ^k).mul_mem_right _ hb)
 obtain ⟨π,hπ,hπ2⟩:=SetLike.exists_of_lt (lt_of_le_of_ne (Ideal.pow_le_self (by norm_num):PJ^2 ≤ PJ)
  fun heq=>hPJm.ne_top (mul_left_cancel₀ hPJ0 (by rw [← sq,heq,Ideal.mul_top])))
 have hπ0:π≠0:=fun h=>hπ2 (h▸(PJ^2).zero_mem)
 obtain ⟨J,hJ⟩:=Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (𝓂.mpr                        hπ))
 obtain ⟨s,hsJ,hs⟩:=Set.not_subset.mp (fun hle:J ≤ PJ=>hπ2 (sq PJ▸(hJ▸Ideal.mul_mono_right hle) (Ideal.mem_span_singleton_self π)))
 have hsP:∀ z∈PJ,π∣s*z:=fun z hz=>Ideal.mem_span_singleton.mp (by rw [hJ,mul_comm s z];exact Ideal.mul_mem_mul hz hsJ)
 let kF:=𝓞 F ⧸ PJ
 let _ : Field kF:=Ideal.Quotient.field PJ
 let mk:𝓞 F →+* kF:=Ideal.Quotient.mk PJ
 have hmks:mk s≠0:=fun h=>hs (Ideal.Quotient.eq_zero_iff_mem.mp h)
 let act:Gal(F/E) →* (𝓞 F ≃+* 𝓞 F):=⟨⟨fun g=>RingOfIntegers.mapRingEquiv g.toRingEquiv,by ext;rfl⟩,fun _ _ => by ext;rfl⟩
 have hag:∀ {g:Gal(F/E)},g∈Ideal.inertia Gal(F/E) PJ → ∀ y,act g y-y∈PJ:=fun hg y=>hg y
 have hσP:∀ {g:Gal(F/E)},g∈Ideal.inertia Gal(F/E) PJ → act g π∈PJ:=fun hg=>by
  simpa using PJ.add_mem (hag hg π) hπ
 let aOf:Ideal.inertia Gal(F/E) PJ → 𝓞 F:=fun g=>(hsP (act g.1 π) (hσP g.2)).choose
 have haOf:∀ g,s*act g.1 π=π*aOf g:=fun g=>(hsP (act g.1 π) (hσP g.2)).choose_spec
 let θ:Ideal.inertia Gal(F/E) PJ →* kF:={
   toFun:=fun g=>(mk s)⁻¹ * mk (aOf g)
   map_one':=by
    have h1:aOf 1=s:=mul_left_cancel₀ hπ0 (by
     have h0:=(haOf 1).symm;change π*aOf 1=s*act 1 π at h0
     rw [h0,map_one];exact mul_comm s π)
    simp [h1,hmks]
   map_mul':=fun g₁ g₂=>by
    have h1:act g₁.1 s*act (g₁.1*g₂.1) π=act g₁.1 π*act g₁.1 (aOf g₂):=by
     simpa [map_mul] using congrArg (act g₁.1) (haOf g₂)
    have h2:π*(act g₁.1 s*aOf (g₁*g₂))=π*(aOf g₁*act g₁.1 (aOf g₂)):=by
     linear_combination act g₁.1 s*(-(haOf (g₁*g₂)))+s*h1+act g₁.1 (aOf g₂)*haOf g₁
    have h3:=congrArg mk (mul_left_cancel₀ hπ0 h2)
    have hms:mk (act g₁.1 s)=mk s:=Ideal.Quotient.eq.mpr (hag g₁.2 s)
    have hma:mk (act g₁.1 (aOf g₂))=mk (aOf g₂):=Ideal.Quotient.eq.mpr (hag g₁.2 (aOf g₂))
    simp only [map_mul,hms,hma] at h3
    field_simp [hmks];linear_combination h3 }
 have h3PJ:(3:𝓞 F)∉PJ:=fun h=>h3 (by rw [hlo.over,Ideal.mem_comap,map_ofNat];exact h)
 have hθ_triv:∀ g:Ideal.inertia Gal(F/E) PJ,θ g=1 → g.1=1:=fun g hg1=>by
  by_contra hgne
  obtain ⟨e,-,he⟩:=(𝕴                 𝒵              ).mp
   (hcard▸dvd_trans (orderOf_dvd_natCard (x:=g)) (Subgroup.card_subgroup_dvd_card _))
  rcases e with _ | e
  ·exact hgne (congrArg Subtype.val (orderOf_eq_one_iff.mp (by simpa using he)))
  let τ:Ideal.inertia Gal(F/E) PJ:=g^(3^e)
  have hτ1:τ.1≠1:=fun h=>absurd (𝓌             (by positivity)
   (he▸orderOf_dvd_of_pow_eq_one (Subtype.ext h:τ=1)))
   (not_le_of_gt (𝔗                    (by norm_num) (Ģ                e)))
  have hτ3:τ^3=1:=by rw [← pow_mul,← pow_succ,← he,pow_orderOf_eq_one]
  have hhN:aOf τ-s∈PJ:=Ideal.Quotient.eq.mp (by
   have h:(mk s)⁻¹ * mk (aOf τ)=1:=(map_pow θ g (3^e)).trans (by rw [hg1,one_pow])
   rw [← mul_one (mk s),← h,← mul_assoc,mul_inv_cancel₀ hmks,one_mul])
  have hπ2_mem:act τ.1 π-π∈PJ^2:=hae hs (by
   rw [show s*(act τ.1 π-π)=π*(aOf τ-s) by linear_combination haOf τ,sq]
   exact Ideal.mul_mem_mul hπ hhN)
  have hstep:=inertia_pow_step' PJ (act τ.1) (hag τ.2) hs hπ hsP hπ2_mem
  have hall:∀ m y,act τ.1 y-y∈PJ^(m+1):=fun m=>by
   induction m with
   | zero=>simpa using hag τ.2
   | succ m ih =>
    intro y;set d:=act τ.1 y-y
    have hd1:=hstep (m+1) (𝕱            m) d (ih y)
    have hσd:act τ.1 d∈PJ^(m+1):=by
     have:=(PJ^(m+1)).add_mem (Ideal.pow_le_pow_right (𝔤           _) hd1) (ih y)
     rwa [sub_add_cancel] at this
    have hd2:=hstep (m+1) (𝕱            m) _ hσd
    have hτ3y:act τ.1 (act τ.1 (act τ.1 y))=y:=by
     have:act ((τ^3).1) y=y:=by rw [congrArg Subtype.val hτ3];rfl
     simpa [pow_succ,mul_assoc,map_mul] using this
    refine hae h3PJ ?_
    rw [show (3:𝓞 F)*d=(act τ.1 (act τ.1 (act τ.1 y))-y) - (act τ.1 (act τ.1 d)-act τ.1 d)-2*(act τ.1 d-d) by simp only [d,map_sub];ring,hτ3y,sub_self,zero_sub]
    exact (PJ^(m+2)).sub_mem ((PJ^(m+2)).neg_mem hd2) ((PJ^(m+2)).mul_mem_left 2 hd1)
  have hfix:∀ y:𝓞 F,τ.1 (algebraMap (𝓞 F) F y)=algebraMap (𝓞 F) F y:=fun y=>by
   have hmem:act τ.1 y-y ∈ ⨅ k:ℕ,PJ^k:=by
    rw [Ideal.mem_iInf];rintro (_ | k);· simp
    exact hall k y
   rw [Ideal.iInf_pow_eq_bot_of_isDomain PJ hPJm.ne_top,Ideal.mem_bot] at hmem
   exact congrArg Subtype.val (sub_eq_zero.mp hmem)
  exact hτ1 (AlgEquiv.ext fun x=>by
   obtain ⟨y,n,_,rfl⟩:=IsFractionRing.div_surjective (A:=𝓞 F) x
   simp [map_div₀,hfix])
 set qE:=𝓠        (𝓞 E ⧸ qJ)
 let kE:=𝓞 E ⧸ qJ
 let _ : Field kE:=Ideal.Quotient.field qJ
 have:Finite kE:=qJ.finiteQuotientOfFreeOfNeBot hqJ0
 let _ : Fintype kE:=𝕨                kE
 let _ : Algebra kE kF:=Ideal.Quotient.algebraQuotientOfLEComap hlo.over.le
 have:Finite kF:=PJ.finiteQuotientOfFreeOfNeBot hPJ0
 obtain ⟨p,hcE,a_pnat,hbJ,ha_pnat⟩:=FiniteField.card' kE
 have:Fact p.Prime:=⟨hbJ⟩
 have _ : CharP kF p:=(RingHom.charP_iff_charP (algebraMap kE kF) p).mp hcE
 have hfQ:qE=p^a_pnat.1:=𝒻.trans                        ha_pnat
 let frobHom:kF →ₐ[kE] kF:={
   toRingHom:=iterateFrobenius kF p a_pnat.1
   commutes':=fun x=>by
    change (algebraMap kE kF x)^(p^a_pnat.1) = _
    rw [← map_pow,← hfQ,show qE=𝓭            kE from 𝒻                       ,FiniteField.pow_card] }
 obtain ⟨φ,hφ_eq⟩:=Ideal.Quotient.stabilizerHom_surjective Gal(F/E) qJ PJ
  (AlgEquiv.ofBijective frobHom ((𝕯                             ).mp frobHom.toRingHom.injective))
 have hφ_pow:∀ y,mk (act φ.1 y)=(mk y)^qE:=fun y=>hfQ▸AlgEquiv.congr_fun hφ_eq (mk y)
 obtain ⟨b,hb⟩:=hsP (act φ.1 π) (by
  have h:=Ideal.mem_map_of_mem (MulSemiringAction.toRingHom Gal(F/E) (𝓞 F) φ.1) hπ
  rwa [show Ideal.map (MulSemiringAction.toRingHom Gal(F/E) (𝓞 F) φ.1) PJ=PJ from φ.2] at h)
 have hmkb:mk b≠0:=fun hb0=>hπ2 (by
  have hφ2:=hae hs (hb▸sq PJ▸Ideal.mul_mem_mul hπ (Ideal.Quotient.eq_zero_iff_mem.mp hb0))
  have hcan:MulSemiringAction.toRingHom Gal(F/E) (𝓞 F) φ.1⁻¹ (act φ.1 π)=π:=by
   change act φ.1⁻¹ (act φ.1 π)=π
   rw [← show act (φ.1⁻¹ * φ.1) π=act φ.1⁻¹ (act φ.1 π) by rw [map_mul];rfl,inv_mul_cancel,map_one];rfl
  have hm:=Ideal.mem_map_of_mem (MulSemiringAction.toRingHom Gal(F/E) (𝓞 F) φ.1⁻¹) hφ2
  rwa [hcan,Ideal.map_pow,show Ideal.map (MulSemiringAction.toRingHom Gal(F/E) (𝓞 F) φ.1⁻¹) PJ=PJ from (φ⁻¹).2] at hm)
 let gσ:Ideal.inertia Gal(F/E) PJ:=⟨σ,hσ⟩
 have h1:act φ.1 s*act (φ.1*σ) π=act φ.1 π*act φ.1 (aOf gσ):=by
  simpa [map_mul] using congrArg (act φ.1) (haOf gσ)
 have h2:act σ s*act (σ*φ.1) π=act σ π*act σ b:=by
  simpa [map_mul] using congrArg (act σ) hb
 have hcomb:π*(act σ s*(act φ.1 (aOf gσ)*b))=π*(act φ.1 s*(act σ b*aOf gσ)):=by
  rw [hab φ.1 σ] at h1
  linear_combination -act σ s*act φ.1 (aOf gσ)*hb-act σ s*s*h1+act φ.1 s*s*h2+act φ.1 s*act σ b*haOf gσ
 have hmod:=congrArg mk (mul_left_cancel₀ hπ0 hcomb)
 have hmsσ:mk (act σ s)=mk s:=Ideal.Quotient.eq.mpr (hag hσ s)
 have hmbσ:mk (act σ b)=mk b:=Ideal.Quotient.eq.mpr (hag hσ b)
 simp only [map_mul,hφ_pow,hmsσ,hmbσ] at hmod
 have hθ_ne:θ gσ≠0:=fun h0=>zero_ne_one (by rw [← mul_zero (θ gσ⁻¹),← h0,mul_comm,← map_mul,mul_inv_cancel,map_one])
 refine hθ_triv (gσ^(qE-1)) ((map_pow θ gσ _).trans (mul_right_cancel₀ hθ_ne ?_))
 rw [one_mul,← pow_succ,𝔣                  Nat.card_pos]
 change ((mk s)⁻¹ * mk (aOf gσ))^qE=(mk s)⁻¹ * mk (aOf gσ)
 rw [mul_pow,inv_pow,inv_mul_eq_iff_eq_mul₀ (pow_ne_zero qE hmks)]
 refine mul_right_cancel₀ hmks (mul_right_cancel₀ hmkb ?_)
 rw [show mk s^qE*((mk s)⁻¹ * mk (aOf gσ))*mk s=mk s^qE*mk (aOf gσ) by
  rw [mul_assoc,mul_comm ((mk s)⁻¹ * mk (aOf gσ)) (mk s),← mul_assoc (mk s),mul_inv_cancel₀ hmks,one_mul]]
 linear_combination hmod
end
section
open scoped NumberField IntermediateField nonZeroDivisors Pointwise
open NumberField
private lemma p69 {R:Type*} [CommRing R] [IsDedekindDomain R]
  (e:R ≃+* R) (I:Ideal R) (hI0:I≠0) (hJ0:Ideal.map e.toRingHom I≠0) :
  classGroupMap e (ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_of_ne_zero hI0⟩)=ClassGroup.mk0 ⟨Ideal.map e.toRingHom I,mem_nonZeroDivisors_of_ne_zero hJ0⟩:=by
 simp only [classGroupMap,MulEquiv.toMonoidHom_eq_coe,MonoidHom.coe_coe,ClassGroup.mulEquiv,MulEquiv.trans_apply,ClassGroup.equiv_mk0]
 apply (ClassGroup.equiv (FractionRing R)).injective
 rw [MulEquiv.apply_symm_apply,ClassGroup.equiv_mk0]
 change QuotientGroup.mk _ = QuotientGroup.mk _
 congr 1;apply Units.ext;apply FractionalIdeal.coeToSubmodule_injective
 ext x
 change x∈(FractionalIdeal.ringEquivOfRingEquiv (FractionRing R) (FractionRing R) e
   (I:FractionalIdeal R⁰ (FractionRing R))).val ↔
  x∈((Ideal.map e.toRingHom I:FractionalIdeal R⁰ (FractionRing R))).val
 rw [FractionalIdeal.ringEquivOfRingEquiv_apply_val,Submodule.mem_map]
 constructor
 ·rintro ⟨_,hxI,rfl⟩
  obtain ⟨a,ha,rfl⟩:=(FractionalIdeal.mem_coeIdeal R⁰).mp hxI
  exact (FractionalIdeal.mem_coeIdeal R⁰).mpr ⟨e a,Ideal.mem_map_of_mem e.toRingHom ha,(IsFractionRing.semilinearEquivOfRingEquiv_algebraMap _ _ e a).symm⟩
 ·intro hx
  obtain ⟨b,hb,rfl⟩:=(FractionalIdeal.mem_coeIdeal R⁰).mp hx
  obtain ⟨a,ha,rfl⟩:=(Ideal.mem_map_iff_of_surjective _ e.surjective).mp hb
  exact ⟨algebraMap R _ a,(FractionalIdeal.mem_coeIdeal R⁰).mpr ⟨a,ha,rfl⟩,IsFractionRing.semilinearEquivOfRingEquiv_algebraMap _ _ e a⟩
private lemma p70 {a b:ℕ} (h:a=b) (x:ZMod a):(𝔚                   h x).val=x.val:=by subst h;rcases a with _ | a <;> rfl
private lemma p71 {a b:ℕ} [NeZero a] [NeZero b] (h:a.Coprime b)
  (ua:(ZMod a)ˣ) (ub:(ZMod b)ˣ) :
  ∃ u:(ZMod (a*b))ˣ,(((u:ZMod (a*b)).val:ℕ):ZMod a)=(ua:ZMod a)∧(((u:ZMod (a*b)).val:ℕ):ZMod b)=(ub:ZMod b):=by
 have _ : NeZero (a*b):=⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
 let cr:=Đ                    h (ua:ZMod a).val (ub:ZMod b).val
 have hca:cr.val.Coprime a:=by
  change cr.val.gcd a=1
  rw [𝔀           ,𝔈          ,show cr.val % a=(ua:ZMod a).val % a from cr.2.1,← 𝔈          ,𝔀           ]
  exact (𝓜                         ua).gcd_eq_one
 have hcb:cr.val.Coprime b:=by
  change cr.val.gcd b=1
  rw [𝔀           ,𝔈          ,show cr.val % b=(ub:ZMod b).val % b from cr.2.2,← 𝔈          ,𝔀           ]
  exact (𝓜                         ub).gcd_eq_one
 let u:(ZMod (a*b))ˣ:=𝒦                  cr.val (hca.mul_right hcb)
 have huval:(u:ZMod (a*b)).val=cr.val % (a*b):=𝒷                (n:=a*b) cr.val
 refine ⟨u,?_,?_⟩
 ·rw [huval,(𝓶                           _ _ a).mpr (Nat.ModEq.of_dvd (dvd_mul_right a b) (Ĳ             cr.val (a*b))),(𝓶                           _ _ a).mpr cr.2.1,𝒯                    ]
 ·rw [huval,(𝓶                           _ _ b).mpr (Nat.ModEq.of_dvd (dvd_mul_left b a) (Ĳ             cr.val (a*b))),(𝓶                           _ _ b).mpr cr.2.2,𝒯                    ]
private lemma p72
  (E:IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E]
  (M:ℕ → IntermediateField ℚ (AlgebraicClosure ℚ))
  (ha7:∀ k,FiniteDimensional ℚ (M k))
  (hEM:∀ k,E ≤ M k)
  (haj:∀ k,M k ≤ M (k+1))
  (hfT:∀ k,@IsGalois E _ (M k) _ (IntermediateField.inclusion (hEM k)).toAlgebra)
  (haf:∀ k,Nonempty
   ((@AlgEquiv E (M k) (M k) _ _ _ (IntermediateField.inclusion (hEM k)).toAlgebra
     (IntermediateField.inclusion (hEM k)).toAlgebra) ≃*
    Multiplicative (ZMod (3^k))))
  (n:ℕ) (qJ:Ideal (𝓞 E)) [hqJm:qJ.IsMaximal] (h3:(3:𝓞 E)∉qJ) :
  let _ : Algebra E (M n):=(IntermediateField.inclusion (hEM n)).toAlgebra
  let _ : Algebra (𝓞 E) (𝓞 (M n)):=(RingOfIntegers.mapRingHom (IntermediateField.inclusion (hEM n)).toRingHom).toAlgebra
  ∀ (PJn:Ideal (𝓞 (M n))) [PJn.IsMaximal] [PJn.LiesOver qJ],Ideal.inertia Gal(M n/E) PJn = ⊥ := by
 have:Fact (𝓩         3):=⟨𝒵              ⟩
 have hM_le:∀ {a b:ℕ},a ≤ b → M a ≤ M b:=by
  intro a b hab
  induction hab with
  | refl=>exact le_rfl
  | step _ ih=>exact ih.trans (haj _)
 have:NumberField E:={}
 have hqJ0:qJ ≠ ⊥ := (qJ.bot_lt_of_maximal (RingOfIntegers.not_isField E)).ne'
 have:Finite (𝓞 E ⧸ qJ):=qJ.finiteQuotientOfFreeOfNeBot hqJ0
 let _ : Field (𝓞 E ⧸ qJ):=Ideal.Quotient.field qJ
 set qE:ℕ:=𝓠        (𝓞 E ⧸ qJ)
 have hqE_gt1:1 < qE:=Finite.one_lt_card
 set r:ℕ:=padicValNat 3 (qE-1)
 set N:ℕ:=n+r
 have _ : FiniteDimensional ℚ (M n):=ha7 n
 have _ : FiniteDimensional ℚ (M N):=ha7 N
 have _ : NumberField (M n):={}
 have _ : NumberField (M N):={}
 let _ : Algebra E (M n):=(IntermediateField.inclusion (hEM n)).toAlgebra
 let _ : Algebra E (M N):=(IntermediateField.inclusion (hEM N)).toAlgebra
 let _ : Algebra (M n) (M N):=(IntermediateField.inclusion (hM_le (Nat.le_add_right n r))).toAlgebra
 have:IsScalarTower E (M n) (M N):=IsScalarTower.of_algebraMap_eq fun _ => rfl
 have _ : IsGalois E (M n):=hfT n
 have _ : IsGalois E (M N):=hfT N
 have _ : IsGalois (M n) (M N):=IsGalois.tower_top_of_isGalois E (M n) (M N)
 let _ : Algebra (𝓞 E) (𝓞 (M n)):=(RingOfIntegers.mapRingHom (algebraMap E (M n))).toAlgebra
 let _ : Algebra (𝓞 E) (𝓞 (M N)):=(RingOfIntegers.mapRingHom (algebraMap E (M N))).toAlgebra
 let _ : Algebra (𝓞 (M n)) (𝓞 (M N)):=(RingOfIntegers.mapRingHom (algebraMap (M n) (M N))).toAlgebra
 have:IsScalarTower (𝓞 E) (𝓞 (M n)) (𝓞 (M N)):=IsScalarTower.of_algebraMap_eq fun _ => rfl
 have:IsScalarTower (𝓞 E) E (M N):=IsScalarTower.of_algebraMap_eq fun _ => rfl
 have:IsScalarTower (𝓞 (M n)) (M n) (M N):=IsScalarTower.of_algebraMap_eq fun _ => rfl
 dsimp only;intro PJn hPJnm hlo_n
 have hgo:𝒹                  (algebraMap (𝓞 (M n)) (𝓞 (M N))):=fun a b hab=>Subtype.ext ((algebraMap (M n) (M N)).injective (congrArg Subtype.val hab))
 obtain ⟨PJN,hPJNm,hcom_Nn⟩:=Ideal.exists_ideal_over_maximal_of_isIntegral PJn (Ideal.comap_bot_le_of_injective _ hgo)
 have his:PJN.LiesOver PJn:=⟨hcom_Nn.symm⟩
 have hlo_N:PJN.LiesOver qJ:=Ideal.LiesOver.trans PJN PJn qJ
 obtain ⟨eN⟩:=haf N
 obtain ⟨en⟩:=haf n
 have habN:∀ σ τ:Gal(M N/E),σ*τ=τ*σ:=fun σ τ=>eN.injective (by rw [map_mul,map_mul,mul_comm])
 have hcardN:𝓠        Gal(M N/E)=3^N:=by
  rw [𝓋              eN.toEquiv,𝓋              Multiplicative.toAdd,𝓸            ]
 have hcardn:𝓠        Gal(M n/E)=3^n:=by
  rw [𝓋              en.toEquiv,𝓋              Multiplicative.toAdd,𝓸            ]
 let res:Gal(M N/E) →* Gal(M n/E):=AlgEquiv.restrictNormalHom (M n)
 have haR:𝒾                   res:=AlgEquiv.restrictNormalHom_surjective (M N)
 let torSub:Subgroup Gal(M N/E):={
   carrier:={g | g^(3^r)=1}
   one_mem':=one_pow _
   mul_mem':=fun {a b} ha hb=>by
    change (a*b)^(3^r)=1
    rw [Commute.mul_pow (habN a b),ha,hb,one_mul]
   inv_mem':=fun {a} ha=>by
    change a⁻¹ ^ (3^r)=1;rw [inv_pow,ha,inv_one] }
 have hb5:𝓠        res.ker=3^r:=by
  have hq:=𝓋              (QuotientGroup.quotientKerEquivOfSurjective res haR).toEquiv
  have hm:=Subgroup.card_mul_index res.ker
  have hNpow:3^N=3^r*3^n:=by rw [← pow_add];congr 1;omega
  rw [Subgroup.index,hq,hcardn,hcardN,hNpow] at hm
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hm
 have hb9:res.ker ≤ torSub:=by
  intro g hg
  change (⟨g,hg⟩:res.ker).1^(3^r)=1
  have:(⟨g,hg⟩:res.ker)^(3^r)=1:=by
   let _ := 𝕨                res.ker
   rw [← hb5,𝒻                       ];exact pow_card_eq_one
  exact congrArg Subtype.val this
 have hfK:𝓠        torSub ≤ 3^r:=by
  let fInj:torSub → ZMod (3^r):=fun g=>(((Multiplicative.toAdd (eN g.1)).val/3^n:ℕ):ZMod (3^r))
  have hinj:𝒹                  fInj:=by
   intro g₁ g₂ h
   set x₁:=(Multiplicative.toAdd (eN g₁.1)).val
   set x₂:=(Multiplicative.toAdd (eN g₂.1)).val
   have hdvd:∀ g:torSub,3^n∣(Multiplicative.toAdd (eN g.1)).val:=fun g=>by
    have h1:eN (g.1^(3^r))=1:=by rw [g.2,map_one]
    rw [map_pow] at h1
    have h2:(3^r:ℕ)•Multiplicative.toAdd (eN g.1)=0:=h1
    rw [nsmul_eq_mul,← 𝒯                     (Multiplicative.toAdd (eN g.1)),← 𝓓           ,𝓈                       ] at h2
    have h2':3^r*3^n∣3^r*(Multiplicative.toAdd (eN g.1)).val:=by
     have he:3^r*3^n=3^N:=by rw [← pow_add];congr 1;omega
     exact he.symm▸h2
    replace h2:=h2'
    exact (𝕐                        (by positivity)).mp h2
   have h1lt:x₁/3^n < 3^r:=ď                    (by
     rw [← pow_add,show n+r=N by rfl];exact 𝓪           _)
   have h2lt:x₂/3^n < 3^r:=ď                    (by
     rw [← pow_add,show n+r=N by rfl];exact 𝓪           _)
   have hv:=congrArg 𝔓        h
   simp only [fInj,𝒷               ] at hv
   rw [𝓺                h1lt,𝓺                h2lt] at hv
   have hxeq:(Multiplicative.toAdd (eN g₁.1)).val=(Multiplicative.toAdd (eN g₂.1)).val:=by
    rw [← 𝓃                   (hdvd g₁),← 𝓃                   (hdvd g₂),hv]
   have heqZ:Multiplicative.toAdd (eN g₁.1)=Multiplicative.toAdd (eN g₂.1):=by
    rw [← 𝒯                     (Multiplicative.toAdd (eN g₁.1)),← 𝒯                     (Multiplicative.toAdd (eN g₂.1)),hxeq]
   exact Subtype.ext (eN.injective (Multiplicative.toAdd.injective heqZ))
  have:𝓠        torSub ≤ 𝓠        (ZMod (3^r)):=Nat.card_le_card_of_injective fInj hinj
  rwa [𝓸            ] at this
 have hcq:res.ker=torSub:=Subgroup.eq_of_le_of_card_ge hb9 (by rwa [hb5])
 rw [Subgroup.eq_bot_iff_forall]
 intro σn hσn
 obtain ⟨σ₀,hσ₀⟩:=haR σn
 let subHom:Gal(M N/M n) →* Gal(M N/E):={
   toFun:=fun δ=>δ.restrictScalars E
   map_one':=by ext;rfl
   map_mul':=fun _ _ => by ext;rfl }
 have hcS:∀ δ:Gal(M N/M n),res (subHom δ)=1:=fun δ=>by
  ext x
  have h1:algebraMap (M n) (M N) (res (subHom δ) x)=(subHom δ) (algebraMap (M n) (M N) x):=AlgEquiv.restrictNormal_commutes (subHom δ) (M n) x
  have h2:(subHom δ) (algebraMap (M n) (M N) x)=algebraMap (M n) (M N) x:=δ.commutes x
  exact congrArg Subtype.val ((algebraMap (M n) (M N)).injective (h1.trans h2))
 let Q₁:Ideal (𝓞 (M N)):=Ideal.map (MulSemiringAction.toRingHom Gal(M N/E) (𝓞 (M N)) σ₀) PJN
 have hQ₁m:Q₁.IsMaximal:=Ideal.map_isMaximal_of_equiv (RingOfIntegers.mapRingEquiv σ₀.toRingEquiv)
 have hσn_stab:Ideal.map (RingOfIntegers.mapRingEquiv σn.toRingEquiv).toRingHom PJn=PJn:=by
  have hle:Ideal.map (RingOfIntegers.mapRingEquiv σn.toRingEquiv).toRingHom PJn ≤ PJn:=by
   rw [Ideal.map_le_iff_le_comap]
   intro y hy
   have hsub:RingOfIntegers.mapRingEquiv σn.toRingEquiv y-y∈PJn:=by
    exact hσn y
   have:=PJn.add_mem hsub hy;rwa [sub_add_cancel] at this
  exact (Ideal.map_isMaximal_of_equiv (RingOfIntegers.mapRingEquiv σn.toRingEquiv)).eq_of_le
   hPJnm.ne_top hle
 have hQ₁_lo:Q₁.LiesOver PJn:=by
  refine ⟨?_⟩
  ext y
  change y∈PJn ↔ algebraMap (𝓞 (M n)) (𝓞 (M N)) y∈Q₁
  have hcomm:∀ z:𝓞 (M n),RingOfIntegers.mapRingEquiv σ₀⁻¹.toRingEquiv (algebraMap (𝓞 (M n)) (𝓞 (M N)) z)=algebraMap (𝓞 (M n)) (𝓞 (M N)) (RingOfIntegers.mapRingEquiv σn⁻¹.toRingEquiv z):=by
   intro z;apply Subtype.ext
   have h1:res σ₀⁻¹ = σn⁻¹ := by rw [map_inv,hσ₀]
   have h2:=AlgEquiv.restrictNormal_commutes σ₀⁻¹ (M n) z.1
   change (algebraMap (M n) (M N)) (res σ₀⁻¹ z.1) = _ at h2
   rw [h1] at h2;exact h2.symm
  have hiff1:algebraMap (𝓞 (M n)) (𝓞 (M N)) y∈Q₁ ↔ RingOfIntegers.mapRingEquiv σ₀⁻¹.toRingEquiv (algebraMap (𝓞 (M n)) (𝓞 (M N)) y)∈PJN:=by
   constructor
   ·intro h
    have hm:=Ideal.mem_map_of_mem
     (MulSemiringAction.toRingHom Gal(M N/E) (𝓞 (M N)) σ₀⁻¹) h
    dsimp only [Q₁] at hm;rw [Ideal.map_map] at hm
    have hcid:(MulSemiringAction.toRingHom Gal(M N/E) (𝓞 (M N)) σ₀⁻¹).comp
      (MulSemiringAction.toRingHom Gal(M N/E) (𝓞 (M N)) σ₀)=RingHom.id _ :=
     RingHom.ext fun w=>show σ₀⁻¹ • (σ₀•w)=w by simp
    rwa [hcid,Ideal.map_id] at hm
   ·intro h
    have hm:=Ideal.mem_map_of_mem
     (MulSemiringAction.toRingHom Gal(M N/E) (𝓞 (M N)) σ₀) h
    have hc:σ₀•(σ₀⁻¹ • algebraMap (𝓞 (M n)) (𝓞 (M N)) y)=algebraMap (𝓞 (M n)) (𝓞 (M N)) y:=by simp
    change σ₀•(σ₀⁻¹ • algebraMap (𝓞 (M n)) (𝓞 (M N)) y)∈Q₁ at hm
    rwa [hc] at hm
  rw [hiff1,hcomm]
  have hiff2:algebraMap (𝓞 (M n)) (𝓞 (M N))
    (RingOfIntegers.mapRingEquiv σn⁻¹.toRingEquiv y)∈PJN ↔
    RingOfIntegers.mapRingEquiv σn⁻¹.toRingEquiv y∈PJn :=
   by rw [← hcom_Nn];rfl
  rw [hiff2]
  constructor
  ·intro hy;rw [← hσn_stab] at hy
   have hm:=Ideal.mem_map_of_mem (RingOfIntegers.mapRingEquiv σn⁻¹.toRingEquiv).toRingHom hy
   rw [Ideal.map_map] at hm
   have hc:(RingOfIntegers.mapRingEquiv σn⁻¹.toRingEquiv).toRingHom.comp
     (RingOfIntegers.mapRingEquiv σn.toRingEquiv).toRingHom=RingHom.id _ :=
    RingHom.ext fun z=>Subtype.ext (show σn⁻¹ (σn z.1)=z.1 by simp)
   rwa [hc,Ideal.map_id] at hm
  ·intro hy;rw [← hσn_stab]
   have hm:=Ideal.mem_map_of_mem (RingOfIntegers.mapRingEquiv σn.toRingEquiv).toRingHom hy
   have hc:RingOfIntegers.mapRingEquiv σn.toRingEquiv
     (RingOfIntegers.mapRingEquiv σn⁻¹.toRingEquiv y)=y :=
    Subtype.ext (by change σn (σn⁻¹ y.1)=y.1;simp)
   exact hc▸hm
 obtain ⟨δ,hδ⟩:=Ideal.exists_smul_eq_of_isGaloisGroup PJn PJN Q₁ Gal(M N/M n)
 let s1:Gal(M N/E):=(subHom δ)⁻¹ * σ₀
 have hdq:res s1=σn:=by rw [map_mul,map_inv,hcS,inv_one,one_mul,hσ₀]
 have he7:Ideal.map (MulSemiringAction.toRingHom Gal(M N/E) (𝓞 (M N)) s1) PJN=PJN:=by
  change Ideal.map (MulSemiringAction.toRingHom Gal(M N/E) (𝓞 (M N)) ((subHom δ)⁻¹ * σ₀)) PJN=PJN
  rw [← map_inv subHom]
  change Ideal.map ((MulSemiringAction.toRingHom Gal(M N/E) (𝓞 (M N)) (subHom δ⁻¹)).comp
   (MulSemiringAction.toRingHom Gal(M N/E) (𝓞 (M N)) σ₀)) PJN=PJN
  rw [← Ideal.map_map]
  change Ideal.map (MulSemiringAction.toRingHom Gal(M N/M n) (𝓞 (M N)) δ⁻¹) Q₁=PJN
  rw [← hδ]
  change Ideal.map _ (Ideal.map (MulSemiringAction.toRingHom Gal(M N/M n) (𝓞 (M N)) δ) PJN)=PJN
  rw [Ideal.map_map]
  have hc:(MulSemiringAction.toRingHom Gal(M N/M n) (𝓞 (M N)) δ⁻¹).comp
    (MulSemiringAction.toRingHom Gal(M N/M n) (𝓞 (M N)) δ)=RingHom.id _ :=
   RingHom.ext fun z=>by change δ⁻¹ • (δ•z)=z;simp
  rw [hc,Ideal.map_id]
 let _ : Algebra (𝓞 (M n) ⧸ PJn) (𝓞 (M N) ⧸ PJN):=Ideal.Quotient.algebraQuotientOfLEComap his.over.le
 let _ : Algebra (𝓞 E ⧸ qJ) (𝓞 (M N) ⧸ PJN):=Ideal.Quotient.algebraQuotientOfLEComap hlo_N.over.le
 let bar₁E:=Ideal.Quotient.stabilizerHom PJN qJ Gal(M N/E) ⟨s1,he7⟩
 let bar₁:(𝓞 (M N) ⧸ PJN) ≃ₐ[𝓞 (M n) ⧸ PJn] (𝓞 (M N) ⧸ PJN):={
   bar₁E.toRingEquiv with
   commutes':=fun z=>by
    obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk PJN (s1•algebraMap (𝓞 (M n)) (𝓞 (M N)) y)=Ideal.Quotient.mk PJN (algebraMap (𝓞 (M n)) (𝓞 (M N)) y)
    have hcomm:s1•algebraMap (𝓞 (M n)) (𝓞 (M N)) y=algebraMap (𝓞 (M n)) (𝓞 (M N)) (σn•y):=by
     apply Subtype.ext
     have:=AlgEquiv.restrictNormal_commutes s1 (M n) y.1
     change (algebraMap (M n) (M N)) (res s1 y.1) = _ at this
     rw [hdq] at this;exact this.symm
    rw [hcomm,Ideal.Quotient.eq,← map_sub]
    change σn•y-y∈Ideal.comap (algebraMap (𝓞 (M n)) (𝓞 (M N))) PJN
    rw [hcom_Nn];exact hσn y }
 obtain ⟨η,hη⟩:=Ideal.Quotient.stabilizerHom_surjective Gal(M N/M n) PJn PJN bar₁
 let σ₂:Gal(M N/E):=(subHom η.1)⁻¹ * s1
 have hσ₂_res:res σ₂=σn:=by rw [map_mul,map_inv,hcS,inv_one,one_mul,hdq]
 have hσ₂_inert:σ₂∈Ideal.inertia Gal(M N/E) PJN:=by
  intro w
  have hηw:Ideal.Quotient.mk PJN (η.1•w)=Ideal.Quotient.mk PJN (s1•w):=AlgEquiv.congr_fun hη (Ideal.Quotient.mk PJN w)
  have hsub:η.1•w-s1•w∈PJN:=Ideal.Quotient.eq.mp hηw
  have hfy:η.1⁻¹ • (s1•w)-w∈PJN:=by
   have h1:Ideal.map (MulSemiringAction.toRingHom Gal(M N/M n) (𝓞 (M N)) η.1⁻¹) PJN=PJN:=(η⁻¹).2
   have hm:=Ideal.mem_map_of_mem
    (MulSemiringAction.toRingHom Gal(M N/M n) (𝓞 (M N)) η.1⁻¹) (PJN.neg_mem hsub)
   rw [h1] at hm
   convert hm using 1
   have hsm:∀ (γ:Gal(M N/M n)) (z:𝓞 (M N)),γ•z=(subHom γ)•z:=fun _ _ => rfl
   rw [map_neg,hsm,hsm]
   change (subHom η.1⁻¹)•(s1•w)-w = -((subHom η.1⁻¹)•((subHom η.1)•w-s1•w))
   rw [smul_sub,← mul_smul (subHom η.1⁻¹) (subHom η.1),← map_mul,inv_mul_cancel,map_one,one_smul,mul_smul];ring
  exact hfy
 have hih:σ₂^(qE-1)=1:=tame_inertia_pow_eq_one habN hcardN qJ h3 PJN σ₂ hσ₂_inert
 have hia:σ₂^(3^N)=1:=by rw [← hcardN,𝒻                       ,pow_card_eq_one]
 have hgcd:Nat.gcd (qE-1) (3^N)=3^r:=by
  have h1:3^r∣qE-1:=pow_padicValNat_dvd
  have h2:3^r∣3^N:=pow_dvd_pow 3 (ħ               r n)
  refine Nat.dvd_antisymm ?_ (𝓰           h1 h2)
  obtain ⟨k,-,hk⟩:=(𝕴                 𝒵              ).mp (ĝ                 (qE-1) (3^N))
  rw [hk]
  have hkq:3^k∣qE-1:=hk▸ģ                (qE-1) (3^N)
  exact pow_dvd_pow 3 ((padicValNat_dvd_iff_le (by omega)).mp hkq)
 have hhW:σ₂^(3^r)=1:=by
  have hbez:=Ĝ                 (qE-1) (3^N)
  rw [hgcd] at hbez
  have hz:σ₂^((3^r:ℕ):ℤ)=1:=by
   rw [hbez,zpow_add,mul_comm ((qE-1:ℕ):ℤ),mul_comm ((3^N:ℕ):ℤ),zpow_mul',zpow_mul',zpow_natCast,zpow_natCast,hih,hia,one_zpow,one_zpow,mul_one]
  exact zpow_natCast σ₂ (3^r)▸hz
 have heL:σ₂∈res.ker:=by rw [hcq];exact hhW
 rw [← hσ₂_res];exact heL
private lemma p73 {K:Type*} [Field K] [NumberField K]
  (μ:𝓞 K) (hnorm:∀ φ:K →+* ℂ,‖φ (μ:K)‖ = 1) :
  ∃ d:ℕ,1 ≤ d∧μ^d=1:=by
 obtain ⟨d,hd,h1⟩:=NumberField.Embeddings.pow_eq_one_of_norm_eq_one K ℂ μ.isIntegral_coe hnorm
 exact ⟨d,hd,Subtype.ext (by change (algebraMap (𝓞 K) K) (μ^d)=1;rwa [map_pow])⟩
private lemma p74
  {D n:ℕ} (_hD:1 ≤ D) (hD3:¬ (3∣D)) (hn:1 ≤ n)
  (Zn:Type*) [Field Zn] [NumberField Zn] [IsCyclotomicExtension {D*3^n} ℚ Zn]
  {z3n:Zn} (hz3n:IsPrimitiveRoot z3n (3^n))
  {μ:Zn}{d:ℕ} (hd:1 ≤ d) (hμd:μ^d=1) :
  ∃ (d₀ r:ℕ),¬ (3∣d₀)∧μ^d₀=z3n^r:=by
 have:Fact (𝓩         3):=⟨𝒵              ⟩
 set s:=padicValNat 3 d
 set d₀:=d/3^s
 have hd_eq:3^s*d₀=d:=𝓃                   pow_padicValNat_dvd
 have hd₀_n3:¬ (3∣d₀):=not_three_dvd_div_padicValNat hd
 have hpow3s:(μ^d₀)^(3^s)=1:=by rw [← pow_mul,mul_comm,hd_eq,hμd]
 have hpow3n:(μ^d₀)^(3^n)=1:=by
  by_contra hne1
  have hgt:n < s:=by
   by_contra hle;push Not at hle
   apply hne1
   rw [show n=s+(n-s) by omega,pow_add,pow_mul,hpow3s,one_pow]
  have hff:orderOf (μ^d₀)∣3^s:=orderOf_dvd_of_pow_eq_one hpow3s
  obtain ⟨t,-,ht⟩:=(𝕴                 𝒵              ).mp hff
  have htn:n+1 ≤ t:=by
   by_contra hlt;push Not at hlt
   apply hne1
   rw [show n=t+(n-t) by omega,pow_add,pow_mul,← ht,pow_orderOf_eq_one,one_pow]
  set ν:Zn:=(μ^d₀)^(3^(t - (n+1)))
  have hν:IsPrimitiveRoot ν (3^(n+1)):=by
   have hord_ν:orderOf ν=3^(n+1):=by
    dsimp only [ν]
    rw [orderOf_pow' _ (by positivity),ht,Nat.gcd_eq_right (pow_dvd_pow 3 (by omega)),Nat.pow_div (by omega) (by norm_num),show t - (t - (n+1))=n+1 by omega]
   exact hord_ν▸IsPrimitiveRoot.orderOf ν
  have _ : NeZero (3^(n+1)):=⟨by positivity⟩
  have _ : NeZero ((3^(n+1):ℕ):ℚ):=⟨by positivity⟩
  let F:=CyclotomicField (3^(n+1)) ℚ
  have _ : IsCyclotomicExtension {3^(n+1)} ℚ F:=CyclotomicField.isCyclotomicExtension (3^(n+1)) ℚ
  have _ : NumberField F:=CyclotomicField.instNumberField (n:=3^(n+1)) (K:=ℚ)
  have hzF:IsPrimitiveRoot (IsCyclotomicExtension.zeta (3^(n+1)) ℚ F) (3^(n+1)):=IsCyclotomicExtension.zeta_spec (3^(n+1)) ℚ F
  let emb:F →ₐ[ℚ] Zn:=(hzF.powerBasis ℚ).lift ν (by
   rw [hzF.powerBasis_gen ℚ,← 𝓙                                    hzF (by positivity),𝓫                   ,← 𝓯                  ,𝓹                        ]
   exact (hν.isRoot_cyclotomic (by positivity)).eq_zero)
  let _ : Algebra F Zn:=emb.toRingHom.toAlgebra
  let _ : Algebra (𝓞 F) (𝓞 Zn):=(RingOfIntegers.mapRingHom emb.toRingHom).toAlgebra
  have _ : IsScalarTower ℤ (𝓞 F) (𝓞 Zn):=IsScalarTower.of_algebraMap_eq fun z=>by
   simp only [eq_intCast];exact (map_intCast _ z).symm
  have _ : 𝔜                  (𝓞 F) (𝓞 Zn):=⟨fun y=>IsIntegral.tower_top (R:=ℤ) (RingOfIntegers.isIntegral y)⟩
  have hp3m:(Ideal.span {(3:ℤ)}).IsMaximal:=PrincipalIdealRing.isMaximal_of_irreducible 𝓳.irreducible              
  obtain ⟨pJF,hpJFm,hcomF⟩:=Ideal.exists_ideal_over_maximal_of_isIntegral
   (Ideal.span {(3:ℤ)})
   (Ideal.comap_bot_le_of_injective _ ((algebraMap ℤ (𝓞 F)).injective_int))
  have hloF:pJF.LiesOver (Ideal.span {(3:ℤ)}):=⟨hcomF.symm⟩
  have hfj:𝒹                  (algebraMap (𝓞 F) (𝓞 Zn)):=fun a b h=>Subtype.ext (emb.injective (congrArg Subtype.val h))
  obtain ⟨PJ,hPJm,hcomZ⟩:=Ideal.exists_ideal_over_maximal_of_isIntegral
   pJF (Ideal.comap_bot_le_of_injective _ hfj)
  have hloZ:PJ.LiesOver pJF:=⟨hcomZ.symm⟩
  have hloZ3:PJ.LiesOver (Ideal.span {(3:ℤ)}):=Ideal.LiesOver.trans PJ pJF (Ideal.span {(3:ℤ)})
  have hpJF0:pJF ≠ ⊥ := (pJF.bot_lt_of_maximal (RingOfIntegers.not_isField F)).ne'
  have _ : Fact (𝓩         3):=⟨𝒵              ⟩
  have hat:(Ideal.span {(3:ℤ)}) ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (by norm_num)
  have heF:Ideal.ramificationIdx' (Ideal.span {(3:ℤ)}) pJF=3^n*2:=by
   rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ hat]
   simpa using IsCyclotomicExtension.Rat.ramificationIdx_eq (n:=3^(n+1)) (m:=1)
    (p:=3) (k:=n) (K:=F) (P:=pJF) (by ring) (by norm_num)
  have heZ:Ideal.ramificationIdx' (Ideal.span {(3:ℤ)}) PJ=3^(n-1)*2:=by
   rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ hat]
   simpa using IsCyclotomicExtension.Rat.ramificationIdx_eq (n:=D*3^n) (m:=D)
    (p:=3) (k:=n-1) (K:=Zn) (P:=PJ)
    (by rw [show n-1+1=n by omega,mul_comm]) hD3
  have hPJ0:PJ ≠ ⊥ := (PJ.bot_lt_of_maximal (RingOfIntegers.not_isField Zn)).ne'
  have hdF:pJF^(3^n*2)∣Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.span {(3:ℤ)}):=by
   rw [← heF];exact Ideal.dvd_iff_le.mpr Ideal.le_pow_ramificationIdx'
  have hdZ:PJ^(3^n*2)∣Ideal.map (algebraMap ℤ (𝓞 Zn)) (Ideal.span {(3:ℤ)}):=by
   refine dvd_trans (pow_dvd_pow_of_dvd
    (Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr hloZ.over.le)) _) ?_
   rw [← Ideal.map_pow,IsScalarTower.algebraMap_eq ℤ (𝓞 F) (𝓞 Zn),← Ideal.map_map,Ideal.dvd_iff_le]
   exact Ideal.map_mono (Ideal.dvd_iff_le.mp hdF)
  have hle:3^n*2 ≤ 3^(n-1)*2:=by
   have h:=ideal_le_ramificationIdx hPJ0 hdZ
    (ideal_map_ne_bot_of_inj (algebraMap ℤ (𝓞 Zn)).injective_int hat)
   rwa [heZ] at h
  have hlt:3^(n-1) < 3^n:=𝔗                    (by norm_num) (by omega)
  omega
 obtain ⟨r,-,hr⟩:=hz3n.eq_pow_of_pow_eq_one hpow3n
 exact ⟨d₀,r,hd₀_n3,hr.symm⟩
private lemma p75 {RZ RF:Type*} [CommRing RZ] [IsDedekindDomain RZ]
  [CommRing RF] [IsDedekindDomain RF] [Algebra RZ RF]
  (hinj:𝒹                  (algebraMap RZ RF))
  (P:Ideal RZ) (hP0:P ≠ ⊥) (hPm:P.IsMaximal)
  (PF:Ideal RF) (hPF0:PF ≠ ⊥) (hPFm:PF.IsMaximal) [hlo:PF.LiesOver P]
  (he:Ideal.ramificationIdx' P PF=1) (N:ℕ)
  {aZ bZ:RZ} (haZ0:aZ≠0) (hbZ0:bZ≠0)
  {aF bF:RF} (haF0:aF≠0) (hbF0:bF≠0)
  (hcross:algebraMap RZ RF aZ*bF^N=algebraMap RZ RF bZ*aF^N) :
  (N:ℤ)∣((emultiplicity P (Ideal.span {aZ})).toNat:ℤ) - ((emultiplicity P (Ideal.span {bZ})).toNat:ℤ):=by
 have hprF:Prime PF:=Ideal.prime_of_isPrime hPF0 hPFm.isPrime
 have hlift:∀ {z:RZ},z≠0 → (emultiplicity PF (Ideal.span {algebraMap RZ RF z})).toNat=(emultiplicity P (Ideal.span {z})).toNat:=fun {z} hz=>by
  set v:=(emultiplicity P (Ideal.span {z})).toNat
  have hv:emultiplicity P (Ideal.span {z})=(v:ℕ∞):=(ENat.natCast_toNat (ideal_emult_ne_top hP0 hPm.ne_top
    (Ideal.span_singleton_eq_bot.not.mpr hz))).symm
  obtain ⟨I,hI⟩:=pow_dvd_of_le_emultiplicity hv.ge
  have hhU:¬ (P∣I):=fun hd=>absurd (ENat.natCast_le_natCast.mp (hv▸le_emultiplicity_of_pow_dvd (by rw [hI,pow_succ];exact mul_dvd_mul_left _ hd):((v+1:ℕ):ℕ∞) ≤ (v:ℕ∞))) (by omega)
  have hmapI:Ideal.span {algebraMap RZ RF z}=(Ideal.map (algebraMap RZ RF) P)^v*Ideal.map (algebraMap RZ RF) I:=by
   simpa [Ideal.map_span,Ideal.map_mul,Ideal.map_pow] using
    congrArg (Ideal.map (algebraMap RZ RF)) hI
  have hemI:emultiplicity PF (Ideal.map (algebraMap RZ RF) I)=0:=emultiplicity_eq_zero.mpr fun hd=>hhU (Ideal.dvd_iff_le.mpr fun w hw=>hlo.over▸(Ideal.dvd_iff_le.mp hd) (Ideal.mem_map_of_mem _ hw))
  have hemP:emultiplicity PF (Ideal.map (algebraMap RZ RF) P)=1:=by
   refine le_antisymm ?_ (le_emultiplicity_of_pow_dvd
    (by simpa [he] using Ideal.dvd_iff_le.mpr (Ideal.le_pow_ramificationIdx' (p:=P) (P:=PF))))
   by_contra hgt;push Not at hgt
   have h2le:2 ≤ Ideal.ramificationIdx' P PF:=ideal_le_ramificationIdx hPF0
    (pow_dvd_of_le_emultiplicity (𝓚                      hgt)) (ideal_map_ne_bot_of_inj hinj hP0)
   omega
  rw [hmapI,emultiplicity_mul hprF,emultiplicity_pow hprF,hemP,mul_one,hemI,add_zero,ENat.toNat_natCast]
 have hpowF:∀ {w:RF},w≠0 → (emultiplicity PF (Ideal.span {w^N})).toNat=N*(emultiplicity PF (Ideal.span {w})).toNat:=fun {w} hw=>by
  rw [← Ideal.span_singleton_pow,emultiplicity_pow hprF]
  set k:=(emultiplicity PF (Ideal.span {w})).toNat
  have hk:emultiplicity PF (Ideal.span {w})=(k:ℕ∞):=(ENat.natCast_toNat (ideal_emult_ne_top hPF0 hPFm.ne_top
    (Ideal.span_singleton_eq_bot.not.mpr hw))).symm
  rw [hk,← 𝓓           ,ENat.toNat_natCast]
 have hvc:=congrArg (fun w=>(emultiplicity PF (Ideal.span {w})).toNat) hcross
 simp only [← Ideal.span_singleton_mul_span_singleton,emultiplicity_mul hprF] at hvc
 rw [ENat.toNat_add (ideal_emult_ne_top hPF0 hPFm.ne_top (Ideal.span_singleton_eq_bot.not.mpr
    (fun h=>haZ0 (hinj (h.trans (map_zero _).symm)))))
   (ideal_emult_ne_top hPF0 hPFm.ne_top (Ideal.span_singleton_eq_bot.not.mpr (pow_ne_zero _ hbF0))),
  ENat.toNat_add (ideal_emult_ne_top hPF0 hPFm.ne_top (Ideal.span_singleton_eq_bot.not.mpr
    (fun h=>hbZ0 (hinj (h.trans (map_zero _).symm)))))
   (ideal_emult_ne_top hPF0 hPFm.ne_top (Ideal.span_singleton_eq_bot.not.mpr (pow_ne_zero _ haF0))),
  hlift haZ0,hlift hbZ0,hpowF hbF0,hpowF haF0] at hvc
 refine ⟨((emultiplicity PF (Ideal.span {aF})).toNat:ℤ) - ((emultiplicity PF (Ideal.span {bF})).toNat:ℤ),?_⟩
 have hvcZ:((emultiplicity P (Ideal.span {aZ})).toNat:ℤ)+(N:ℤ)*((emultiplicity PF (Ideal.span {bF})).toNat:ℤ)=((emultiplicity P (Ideal.span {bZ})).toNat:ℤ)+(N:ℤ)*((emultiplicity PF (Ideal.span {aF})).toNat:ℤ):=by exact_mod_cast hvc
 linear_combination hvcZ
private lemma p76 (Zn Fn:Type*) [Field Zn] [Field Fn]
  [NumberField Zn] [NumberField Fn] [Algebra Zn Fn] [IsGalois Zn Fn]
  (P:Ideal (𝓞 Zn)) (hP0:P ≠ ⊥) (hPm:P.IsMaximal)
  (PF:Ideal (𝓞 Fn)) (hPF0:PF ≠ ⊥) (hPFm:PF.IsMaximal) [PF.LiesOver P]
  (hinert:Ideal.inertia Gal(Fn/Zn) PF = ⊥) (N:ℕ)
  {αZ:Zn} (hαZ_ne:αZ≠0){β:Fn} (hβ_ne:β≠0)
  (hαZ:algebraMap Zn Fn αZ=β^N) :
  ∃ aZ bZ:𝓞 Zn,aZ≠0∧bZ≠0∧algebraMap (𝓞 Zn) Zn aZ/algebraMap (𝓞 Zn) Zn bZ=αZ∧(N:ℤ)∣((emultiplicity P (Ideal.span {aZ})).toNat:ℤ) - ((emultiplicity P (Ideal.span {bZ})).toNat:ℤ):=by
 have hinj:𝒹                  (algebraMap (𝓞 Zn) (𝓞 Fn)):=fun _ _ h=>Subtype.ext ((algebraMap Zn Fn).injective (congrArg Subtype.val h))
 have:Module.IsTorsionFree (𝓞 Zn) (𝓞 Fn):=Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
 have he:Ideal.ramificationIdx' P PF=1:=by
  have _ := hPm;have _ := hPFm
  rw [Ideal.ramificationIdx'_eq_ramificationIdx P PF hP0,← Ideal.ramificationIdxIn_eq_ramificationIdx P PF Gal(Fn/Zn),← Ideal.card_inertia_eq_ramificationIdxIn P PF (G:=Gal(Fn/Zn)),hinert,Subgroup.card_bot]
 obtain ⟨aZ,bZv,hbZm,habZ⟩:=IsFractionRing.div_surjective (A:=𝓞 Zn) αZ
 obtain ⟨aF,bFv,hbFm,habF⟩:=IsFractionRing.div_surjective (A:=𝓞 Fn) β
 have hbZ0:bZv≠0:=nonZeroDivisors.ne_zero hbZm
 have haZ0:aZ≠0:=fun h=>hαZ_ne (by simp [← habZ,h])
 have hbF0:bFv≠0:=nonZeroDivisors.ne_zero hbFm
 have haF0:aF≠0:=fun h=>hβ_ne (by simp [← habF,h])
 refine ⟨aZ,bZv,haZ0,hbZ0,habZ,p75 hinj P hP0 hPm PF hPF0 hPFm he N haZ0 hbZ0 haF0 hbF0 (Subtype.ext ?_)⟩
 have h1:algebraMap Zn Fn (algebraMap (𝓞 Zn) Zn aZ/algebraMap (𝓞 Zn) Zn bZv)=(algebraMap (𝓞 Fn) Fn aF/algebraMap (𝓞 Fn) Fn bFv)^N:=by rw [habZ,habF];exact hαZ
 have hbZF:algebraMap Zn Fn (algebraMap (𝓞 Zn) Zn bZv)≠0:=fun h=>hbZ0 (Subtype.ext ((algebraMap Zn Fn).injective (h.trans (map_zero _).symm)))
 have hbFN:(algebraMap (𝓞 Fn) Fn bFv)^N≠0:=pow_ne_zero N fun h=>hbF0 (Subtype.ext h)
 rw [map_div₀,div_pow,div_eq_div_iff hbZF hbFN,mul_comm ((algebraMap (𝓞 Fn) Fn aF)^N)] at h1
 exact h1
private lemma p77 (Mn Zn:IntermediateField ℚ (AlgebraicClosure ℚ))
  (g : ↥(Mn⊔Zn) ≃ₐ[ℚ] ↥(Mn⊔Zn))
  (hM:∀ x:Mn,g ⟨x.1,(le_sup_left:Mn ≤ Mn⊔Zn) x.2⟩=⟨x.1,(le_sup_left:Mn ≤ Mn⊔Zn) x.2⟩)
  (hZ:∀ x:Zn,g ⟨x.1,(le_sup_right:Zn ≤ Mn⊔Zn) x.2⟩=⟨x.1,(le_sup_right:Zn ≤ Mn⊔Zn) x.2⟩)
  (y : ↥(Mn⊔Zn)):g y=y:=by
 let Fix:IntermediateField ℚ (AlgebraicClosure ℚ):=({
   carrier:={w : ↥(Mn⊔Zn) | g w=w}
   add_mem':=fun {a b} (ha:g a=a) (hb:g b=b)=>by
    show g (a+b)=a+b;rw [map_add,ha,hb]
   mul_mem':=fun {a b} (ha:g a=a) (hb:g b=b)=>by
    show g (a*b)=a*b;rw [map_mul,ha,hb]
   zero_mem':=map_zero g
   one_mem':=map_one g
   inv_mem':=fun {a} (ha:g a=a)=>by show g a⁻¹ = a⁻¹;rw [map_inv₀,ha]
   algebraMap_mem':=g.commutes }:IntermediateField ℚ ↥(Mn⊔Zn)).map (Mn⊔Zn).val
 obtain ⟨w,hw,hwy⟩:=(sup_le (fun x hx=>⟨_,hM ⟨x,hx⟩,rfl⟩)
  (fun x hx=>⟨_,hZ ⟨x,hx⟩,rfl⟩):Mn⊔Zn ≤ Fix) y.2
 exact (show y=w from Subtype.ext hwy.symm)▸hw
private lemma p78
  {E Mn Zn Fn:Type*} [Field E] [Field Mn] [NumberField Mn]
  [Field Zn] [Field Fn] [NumberField Fn]
  [Algebra E Mn] [Algebra Zn Fn] [Algebra (𝓞 Mn) (𝓞 Fn)]
  (resM:Gal(Fn/Zn) →* Gal(Mn/E)) (hinj:𝒹                  resM)
  (hcomm:∀ (g:Gal(Fn/Zn)) (y:𝓞 Mn),g•algebraMap (𝓞 Mn) (𝓞 Fn) y=algebraMap (𝓞 Mn) (𝓞 Fn) ((resM g)•y))
  (PF:Ideal (𝓞 Fn))
  (hinertM:Ideal.inertia Gal(Mn/E) (Ideal.comap (algebraMap (𝓞 Mn) (𝓞 Fn)) PF) = ⊥) :
  Ideal.inertia Gal(Fn/Zn) PF = ⊥ :=
 Subgroup.eq_bot_iff_forall _ |>.mpr fun g hg=>hinj (by
  have hm:resM g∈Ideal.inertia Gal(Mn/E) (Ideal.comap (algebraMap (𝓞 Mn) (𝓞 Fn)) PF):=fun y=>by
   have hs:g•algebraMap (𝓞 Mn) (𝓞 Fn) y-algebraMap (𝓞 Mn) (𝓞 Fn) y∈PF:=hg _
   rwa [hcomm g y,← map_sub] at hs
  rw [hinertM,Subgroup.mem_bot] at hm;exact hm.trans (map_one resM).symm)
private lemma p79
  (E:IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E]
  {D:ℕ} [NeZero D] (hD:5 ≤ D) (h3D:𝖁           3 D)
  (cz:ZMod D → ℤ) (hχ_one:cz 1=1)
  (M:ℕ → IntermediateField ℚ (AlgebraicClosure ℚ))
  (ha7:∀ k,FiniteDimensional ℚ (M k)) (h7:∀ k,IsGalois ℚ (M k))
  (hEM:∀ k,E ≤ M k) (haj:∀ k,M k ≤ M (k+1))
  (hbp:∀ k,let _ : Algebra E (M k):=(IntermediateField.inclusion (hEM k)).toAlgebra;
   IsGalois E (M k))
  (haf:∀ k,Nonempty
   ((@AlgEquiv ↥E ↥(M k) ↥(M k) _ _ _ (IntermediateField.inclusion (hEM k)).toAlgebra
     (IntermediateField.inclusion (hEM k)).toAlgebra) ≃*
    Multiplicative (ZMod (3^k))))
  {n:ℕ} (hn2:2 ≤ n)
  (Zn:IntermediateField ℚ (AlgebraicClosure ℚ))
  [FiniteDimensional ℚ Zn] [hZn_cyc:IsCyclotomicExtension {D*3^n} ℚ Zn]
  (hEZ:E ≤ Zn)
  (αZ:Zn) (hαZ_ne:αZ≠0)
  (β : ↥(M n⊔Zn)) (hβ_ne:β≠0)
  (hαZ:(IntermediateField.inclusion (le_sup_right:Zn ≤ M n⊔Zn)).toRingHom αZ=β^(3^n))
  (hαZ_gal :
   let m:=D*3^n
   let _ : NeZero m:=⟨mul_ne_zero (by omega) (by positivity)⟩
   let ho:Irreducible (𝒩                     m ℚ):=𝒢                                     (mul_pos (by omega) (by positivity))
   let autZ:Gal(Zn/ℚ) ≃* (ZMod m)ˣ:=IsCyclotomicExtension.autEquivPow Zn ho
   ∀ u:(ZMod m)ˣ,
    let eu:ℤ:=cz ((u:ZMod m).val:ZMod D)*((u:ZMod m).val:ℤ)
    ∃ wu:Zn,wu≠0∧(autZ.symm u) αZ=αZ^eu*wu^(3^n))
  (PJ₀:Ideal (𝓞 Zn)) (hPJ₀m:PJ₀.IsMaximal){a₀ b₀:𝓞 Zn} (ha₀:a₀≠0) (hb₀:b₀≠0)
  (hab₀:algebraMap (𝓞 Zn) Zn a₀/algebraMap (𝓞 Zn) Zn b₀=αZ^3) :
  ((3^n:ℕ):ℤ)∣(((emultiplicity PJ₀ (Ideal.span {a₀})).toNat:ℤ) - ((emultiplicity PJ₀ (Ideal.span {b₀})).toNat:ℤ)):=by
 classical
 set m:=D*3^n
 have hE:0 < m:=mul_pos (by omega) (by positivity)
 have:NeZero m:=⟨hE.ne'⟩
 have hD3n:D.Coprime (3^n):=h3D.symm.pow_right n
 let _ : NumberField E:={}
 let _ : NumberField Zn:={}
 let _ : IsGalois ℚ Zn:=IsCyclotomicExtension.isGalois {m} ℚ Zn
 let Mn:IntermediateField ℚ (AlgebraicClosure ℚ):=M n
 let _ : FiniteDimensional ℚ Mn:=ha7 n
 let _ : NumberField Mn:={}
 let _ : IsGalois ℚ Mn:=h7 n
 let Fn:IntermediateField ℚ (AlgebraicClosure ℚ):=Mn⊔Zn
 let _ : FiniteDimensional ℚ Fn:=IntermediateField.finiteDimensional_sup Mn Zn
 let _ : NumberField Fn:={}
 have hNMn:Normal ℚ Mn:=IsGalois.to_normal
 have hNZn:Normal ℚ Zn:=IsGalois.to_normal
 have:Normal ℚ Fn := @IntermediateField.normal_sup ℚ (AlgebraicClosure ℚ) _ _ _ Mn Zn hNMn hNZn
 have:IsGalois ℚ Fn:={}
 let _ : Algebra E Mn:=(IntermediateField.inclusion (hEM n)).toAlgebra
 let _ : IsGalois E Mn:=hbp n
 let _ : Algebra Zn Fn:=(IntermediateField.inclusion (le_sup_right:Zn ≤ Fn)).toAlgebra
 have:IsScalarTower ℚ Zn Fn:=IsScalarTower.of_algebraMap_eq fun _ => rfl
 let _ : IsGalois Zn Fn:=IsGalois.tower_top_of_isGalois ℚ Zn Fn
 let _ : Algebra Mn Fn:=(IntermediateField.inclusion (le_sup_left:Mn ≤ Fn)).toAlgebra
 let _ : Algebra E Fn:=(IntermediateField.inclusion ((hEM n).trans le_sup_left)).toAlgebra
 have:IsScalarTower E Mn Fn:=IsScalarTower.of_algebraMap_eq fun _ => rfl
 let ho:Irreducible (𝒩                     m ℚ):=𝒢                                     hE
 let autZ:Gal(Zn/ℚ) ≃* (ZMod m)ˣ:=IsCyclotomicExtension.autEquivPow Zn ho
 let actZ:Gal(Zn/ℚ) → (𝓞 Zn ≃+* 𝓞 Zn):=fun g=>RingOfIntegers.mapRingEquiv g.toRingEquiv
 set zm:Zn:=IsCyclotomicExtension.zeta m ℚ Zn
 have hzm:IsPrimitiveRoot zm m:=IsCyclotomicExtension.zeta_spec m ℚ Zn
 let resMQ:Gal(Fn/ℚ) →* Gal(Mn/ℚ):=AlgEquiv.restrictNormalHom Mn
 let resM:Gal(Fn/Zn) →* Gal(Mn/E):={
   toFun:=fun g =>
    {
     (resMQ (g.restrictScalars ℚ)).toRingEquiv with
     commutes':=fun x=>Subtype.ext (by
      have hc:=AlgEquiv.restrictNormal_commutes (g.restrictScalars ℚ) Mn ⟨x.1,hEM n x.2⟩
      have hf:=congrArg Subtype.val (g.commutes ⟨x.1,hEZ x.2⟩)
      exact (congrArg Subtype.val hc).trans hf) }
   map_one':=AlgEquiv.ext fun x=>by
    change (resMQ 1) x=x;rw [map_one];rfl
   map_mul':=fun g₁ g₂=>AlgEquiv.ext fun x=>by
    change (resMQ ((g₁*g₂).restrictScalars ℚ)) x = _
    have hm:(g₁*g₂).restrictScalars ℚ=g₁.restrictScalars ℚ*g₂.restrictScalars ℚ:=rfl
    rw [hm,map_mul];rfl }
 have hav:𝒹                  resM:=(MonoidHom.ker_eq_bot_iff resM).mp (Subgroup.eq_bot_iff_forall _ |>.mpr fun g hg=>AlgEquiv.ext (p77 Mn Zn (g.restrictScalars ℚ)
    (fun x=>Subtype.ext (by
     have c1:(g ⟨x.1,(le_sup_left:Mn ≤ Fn) x.2⟩).1=(resM g x).1:=(congrArg Subtype.val (AlgEquiv.restrictNormal_commutes (g.restrictScalars ℚ) Mn x)).symm
     exact c1.trans (congrArg Subtype.val (AlgEquiv.congr_fun hg x))))
    (fun x=>g.commutes x)))
 let ordP:Ideal (𝓞 Zn) → 𝓞 Zn → ℕ:=fun PJ z=>(emultiplicity PJ (Ideal.span {z})).toNat
 have hfracZ:∀ x:Zn,∃ p:𝓞 Zn × 𝓞 Zn,p.2≠0∧algebraMap (𝓞 Zn) Zn p.1/algebraMap (𝓞 Zn) Zn p.2=x:=fun x=>by
  obtain ⟨a,b,hb,h⟩:=IsFractionRing.div_surjective (A:=𝓞 Zn) x
  exact ⟨(a,b),nonZeroDivisors.ne_zero hb,h⟩
 let fval:Ideal (𝓞 Zn) → Zn → ℤ:=fun PJ x=>(ordP PJ (hfracZ x).choose.1:ℤ) - (ordP PJ (hfracZ x).choose.2:ℤ)
 have haK:∀ (PJ:Ideal (𝓞 Zn)),PJ.IsMaximal → ∀ {a b:𝓞 Zn},a≠0 → b≠0 → ordP PJ (a*b)=ordP PJ a+ordP PJ b:=by
  intro PJ hPJm a b ha hb
  have hPJ0:PJ ≠ ⊥ := (PJ.bot_lt_of_maximal (RingOfIntegers.not_isField Zn)).ne'
  dsimp only [ordP]
  rw [← Ideal.span_singleton_mul_span_singleton,emultiplicity_mul (Ideal.prime_of_isPrime hPJ0 hPJm.isPrime),ENat.toNat_add
    ((ideal_emult_ne_top hPJ0
     hPJm.ne_top (Ideal.span_singleton_eq_bot.not.mpr ha)))
    ((ideal_emult_ne_top hPJ0
     hPJm.ne_top (Ideal.span_singleton_eq_bot.not.mpr hb)))]
 have hF:∀ (PJ:Ideal (𝓞 Zn)),PJ.IsMaximal → ∀ {a b:𝓞 Zn},a≠0 → b≠0 → fval PJ (algebraMap (𝓞 Zn) Zn a/algebraMap (𝓞 Zn) Zn b)=(ordP PJ a:ℤ) - (ordP PJ b:ℤ):=by
  intro PJ hPJm a b ha hb
  set x:=algebraMap (𝓞 Zn) Zn a/algebraMap (𝓞 Zn) Zn b
  set a':𝓞 Zn:=(hfracZ x).choose.1
  set b':𝓞 Zn:=(hfracZ x).choose.2
  have hb':b'≠0:=(hfracZ x).choose_spec.1
  have heq:algebraMap (𝓞 Zn) Zn a'/algebraMap (𝓞 Zn) Zn b'=algebraMap (𝓞 Zn) Zn a/algebraMap (𝓞 Zn) Zn b:=(hfracZ x).choose_spec.2
  have ha':a'≠0:=fun h0=>by
   rw [h0,map_zero,zero_div] at heq
   exact div_ne_zero (fun h=>ha (Subtype.ext h)) (fun h=>hb (Subtype.ext h)) heq.symm
  have hcross:a'*b=a*b':=Subtype.ext (by
   have hb1:algebraMap (𝓞 Zn) Zn b'≠0:=fun h=>hb' (Subtype.ext h)
   have hb2:algebraMap (𝓞 Zn) Zn b≠0:=fun h=>hb (Subtype.ext h)
   rw [div_eq_div_iff hb1 hb2,← map_mul,← map_mul] at heq;exact heq)
  have hv:=congrArg (ordP PJ) hcross
  rw [haK PJ hPJm ha' hb,haK PJ hPJm ha hb'] at hv
  change (ordP PJ a':ℤ) - (ordP PJ b':ℤ)=(ordP PJ a:ℤ) - (ordP PJ b:ℤ)
  omega
 have hbt:∀ (PJ:Ideal (𝓞 Zn)),PJ.IsMaximal → ∀ {x y:Zn},x≠0 → y≠0 → fval PJ (x*y)=fval PJ x+fval PJ y:=by
  intro PJ hPJm x y hx hy
  obtain ⟨ax,bx,hbxm,rfl⟩:=IsFractionRing.div_surjective (A:=𝓞 Zn) x
  obtain ⟨ay,by_,hbym,rfl⟩:=IsFractionRing.div_surjective (A:=𝓞 Zn) y
  have hbx:bx≠0:=nonZeroDivisors.ne_zero hbxm
  have hby:by_ ≠ 0:=nonZeroDivisors.ne_zero hbym
  have hax:ax≠0:=fun h=>hx (by simp [h])
  have hay:ay≠0:=fun h=>hy (by simp [h])
  rw [div_mul_div_comm,← map_mul,← map_mul,hF PJ hPJm (mul_ne_zero hax hay) (mul_ne_zero hbx hby),hF PJ hPJm hax hbx,hF PJ hPJm hay hby,haK PJ hPJm hax hay,haK PJ hPJm hbx hby]
  push_cast;ring
 have haC:∀ (PJ:Ideal (𝓞 Zn)),PJ.IsMaximal → ∀ {x:Zn},x≠0 → ∀ e:ℤ,fval PJ (x^e)=e*fval PJ x:=by
  intro PJ hPJm x hx e
  have hnat:∀ k:ℕ,fval PJ (x^k)=(k:ℤ)*fval PJ x:=fun k=>by
   induction k with
   | zero =>
    have h1:fval PJ 1=0:=by
     simpa using hF PJ hPJm (one_ne_zero (α:=𝓞 Zn)) one_ne_zero
    simp [h1]
   | succ k ih =>
    rw [pow_succ,hbt PJ hPJm (pow_ne_zero k hx) hx,ih];push_cast;ring
  rcases e with k | k
  ·simpa using hnat k
  ·rw [Int.negSucc_eq,zpow_neg,show ((k:ℤ)+1)=((k+1:ℕ):ℤ) by push_cast;rfl,zpow_natCast]
   have h0:fval PJ (x^(k+1)*(x^(k+1))⁻¹)=0:=by
    rw [mul_inv_cancel₀ (pow_ne_zero _ hx)]
    simpa using hF PJ hPJm (one_ne_zero (α:=𝓞 Zn)) one_ne_zero
   rw [hbt PJ hPJm (pow_ne_zero _ hx) (inv_ne_zero (pow_ne_zero _ hx)),hnat] at h0
   push_cast at h0 ⊢;linarith
 have heB:∀ (PJ:Ideal (𝓞 Zn)),PJ.IsMaximal → ((3^n:ℕ):ℤ)∣fval PJ (αZ^3):=by
  intro PJ hPJm
  have hPJ0:PJ ≠ ⊥ := (PJ.bot_lt_of_maximal (RingOfIntegers.not_isField Zn)).ne'
  by_cases h3P:(3:𝓞 Zn)∈PJ
  ·
   have _ : NeZero D:=⟨by omega⟩
   have _ : NeZero (3^n):=⟨by positivity⟩
   have h4cop:(4:ℕ).Coprime (3^n):=(by norm_num:(4:ℕ).Coprime 3).pow_right n
   obtain ⟨u4,hu4_D_raw,hu4_3n_raw⟩:=p71 hD3n 1 (𝒦                  4 h4cop)
   have hhD:((u4:ZMod m).val:ZMod D)=1:=by simpa using hu4_D_raw
   have hhR:((3^n:ℕ):ℤ)∣(((u4:ZMod m).val:ℤ)-4):=by
    rw [← 𝓔                                ]
    have h2:(((u4:ZMod m).val:ℕ):ZMod (3^n))=4:=by simpa using hu4_3n_raw
    push_cast;rw [h2];ring
   have hfR:Ideal.map (actZ (autZ.symm u4)).toRingHom PJ=PJ:=by
    have _ : Fact (𝓩         3):=⟨𝒵              ⟩
    have _ : NeZero (D:ℚ):=⟨𝓑.mpr                (by omega)⟩
    obtain ⟨KD,_,_,_,-⟩:∃ (KD:Type),∃ (_ : Field KD) (_ : NumberField KD)
      (_ : IsCyclotomicExtension {D} ℚ KD),True:=by
     have:IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ):=CyclotomicField.isCyclotomicExtension D ℚ
     exact ⟨CyclotomicField D ℚ,inferInstance,IsCyclotomicExtension.numberField {D} ℚ _,inferInstance,trivial⟩
    have hzKD:IsPrimitiveRoot (IsCyclotomicExtension.zeta D ℚ KD) D:=IsCyclotomicExtension.zeta_spec D ℚ KD
    have hzmD:IsPrimitiveRoot (zm^(3^n)) D:=hzm.pow hE (mul_comm D _)
    let embD:KD →ₐ[ℚ] Zn:=(hzKD.powerBasis ℚ).lift (zm^(3^n)) (by
     rw [hzKD.powerBasis_gen ℚ,← 𝓙                                    hzKD (by omega)]
     rw [𝓫                   ,Polynomial.eval₂_eq_eval_map,𝓹                        ]
     exact (hzmD.isRoot_cyclotomic (by omega)).eq_zero)
    have hσ4_fixD:∀ y:KD,(autZ.symm u4) (embD y)=embD y:=by
     have halg:(autZ.symm u4).toAlgHom.comp embD=embD:=by
      apply (hzKD.powerBasis ℚ).algHom_ext
      simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom]
      have hg:embD (hzKD.powerBasis ℚ).gen=zm^(3^n):=(hzKD.powerBasis ℚ).lift_gen _ _
      rw [hg,map_pow,autEquivPow_symm_zeta Zn ho u4,← pow_mul,mul_comm _ (3^n),pow_mul]
      have hmod:(u4:ZMod m).val % D=1:=by
       have _ : Fact (1 < D):=⟨by omega⟩
       have hv:=congrArg 𝔓        hhD
       rwa [𝒷               ,𝓾            D] at hv
      conv_lhs=>rw [← 𝒶               (u4:ZMod m).val D,pow_add,pow_mul,hzmD.pow_eq_one,one_pow,mul_one,hmod,pow_one]
     exact AlgHom.congr_fun halg
    let _ : Algebra KD Zn:=embD.toRingHom.toAlgebra
    let _ : Algebra (𝓞 KD) (𝓞 Zn):=(RingOfIntegers.mapRingHom embD.toRingHom).toAlgebra
    have:IsScalarTower ℚ KD Zn:=IsScalarTower.of_algebraMap_eq fun q=>(embD.commutes q).symm
    have:IsScalarTower (𝓞 KD) KD Zn:=IsScalarTower.of_algebraMap_eq fun _ => rfl
    have _ : IsGalois KD Zn:=IsGalois.tower_top_of_isGalois ℚ KD Zn
    let σD:Gal(Zn/KD):={ (autZ.symm u4).toRingEquiv with commutes':=hσ4_fixD }
    let pJD:Ideal (𝓞 KD):=Ideal.comap (algebraMap (𝓞 KD) (𝓞 Zn)) PJ
    have hlo_D:PJ.LiesOver pJD:=⟨rfl⟩
    have hdj:pJD.IsPrime:=inferInstance
    have hpJD0:pJD ≠ ⊥ := fun hb=>hPJ0 (Ideal.eq_bot_of_comap_eq_bot hb)
    have hpJDm:pJD.IsMaximal:=hdj.isMaximal hpJD0
    have hhp:PJ.LiesOver (Ideal.span {(3:ℤ)}):=⟨((PrincipalIdealRing.isMaximal_of_irreducible 𝓳.irreducible              ).eq_of_le
      (Ideal.IsPrime.ne_top inferInstance)
      (by rw [Ideal.span_le,𝓂                       ];change algebraMap ℤ (𝓞 Zn) 3∈PJ;simpa using h3P))⟩
    have hlo_D3:pJD.LiesOver (Ideal.span {(3:ℤ)}):=⟨by
       rw [hhp.over];ext z;change z∈Ideal.comap (algebraMap ℤ (𝓞 Zn)) PJ ↔ z∈Ideal.comap (algebraMap ℤ (𝓞 KD)) (Ideal.comap (algebraMap (𝓞 KD) (𝓞 Zn)) PJ)
       simp only [Ideal.mem_comap]
       have hz:algebraMap ℤ (𝓞 Zn) z=algebraMap (𝓞 KD) (𝓞 Zn) (algebraMap ℤ (𝓞 KD) z):=Subtype.ext (by simp)
       rw [hz]⟩
    have hbl:𝒹                  (algebraMap (𝓞 KD) (𝓞 Zn)):=fun a b hab=>Subtype.ext (embD.injective (congrArg Subtype.val hab))
    have hiD:Ideal.map (algebraMap (𝓞 KD) (𝓞 Zn)) pJD ≠ ⊥ := ideal_map_ne_bot_of_inj hbl hpJD0
    have he_D:Ideal.ramificationIdx' pJD PJ=3^(n-1)*2:=by
     have hat:(Ideal.span {(3:ℤ)}) ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (by norm_num)
     have _ : IsScalarTower ℤ (𝓞 KD) (𝓞 Zn):=IsScalarTower.of_algebraMap_eq fun z=>Subtype.ext (by simp)
     have hD3':¬ (3∣D):=fun h=>absurd (𝓰           (dvd_refl 3) h) (by rw [h3D.gcd_eq_one];decide)
     have h1:Ideal.ramificationIdx' (Ideal.span {(3:ℤ)}) pJD=1:=by
      rw [Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(3:ℤ)}) pJD hat]
      exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd
       (m:=D) (p:=3) (K:=KD) (P:=pJD) hD3'
     have h2:Ideal.ramificationIdx' (Ideal.span {(3:ℤ)}) PJ=3^(n-1)*2:=by
      rw [Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(3:ℤ)}) PJ hat]
      simpa using IsCyclotomicExtension.Rat.ramificationIdx_eq (n:=m) (m:=D)
       (p:=3) (k:=n-1) (K:=Zn) (P:=PJ)
       (by dsimp [m];rw [show n-1+1=n by omega,mul_comm]) hD3'
     have:Module.IsTorsionFree (𝓞 KD) (𝓞 Zn):=Module.isTorsionFree_iff_algebraMap_injective.mpr hbl
     rw [Ideal.ramificationIdx'_eq_ramificationIdx pJD PJ hpJD0]
     rw [Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(3:ℤ)}) pJD hat] at h1
     rw [Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(3:ℤ)}) PJ hat] at h2
     have hmul:=Ideal.ramificationIdx_tower (R:=ℤ) (S:=𝓞 KD) (T:=𝓞 Zn) (q:=pJD) (r:=PJ)
     rw [h2,h1,one_mul] at hmul;exact hmul.symm
    have hil:Module.finrank KD Zn=3^(n-1)*2:=by
     have hfr:=Module.finrank_mul_finrank ℚ KD Zn
     have hKD:Module.finrank ℚ KD=𝖀           D:=IsCyclotomicExtension.finrank KD (𝒢                                     (by omega))
     have hZn:Module.finrank ℚ Zn=𝖀           m:=IsCyclotomicExtension.finrank Zn ho
     have htot:𝖀           m=𝖀           D*(3^(n-1)*2):=by
      dsimp only [m]
      rw [Nat.totient_mul hD3n,Ĉ                     𝒵               (by omega)]
     rw [hKD,hZn,htot] at hfr
     exact 𝓬                         (Nat.totient_pos.mpr (by omega)) hfr
    set Q4:Ideal (𝓞 Zn):=Ideal.map (actZ (autZ.symm u4)).toRingHom PJ
    have:Module.IsTorsionFree (𝓞 KD) (𝓞 Zn):=Module.isTorsionFree_iff_algebraMap_injective.mpr hbl
    have hfs:𝓠        (Ideal.inertia Gal(Zn/KD) PJ)=𝓠        Gal(Zn/KD):=by
     rw [Ideal.card_inertia_eq_ramificationIdxIn pJD,Ideal.ramificationIdxIn_eq_ramificationIdx pJD PJ Gal(Zn/KD),← Ideal.ramificationIdx'_eq_ramificationIdx pJD PJ hpJD0,he_D,IsGalois.card_aut_eq_finrank,hil]
    have hσD_in:σD∈Ideal.inertia Gal(Zn/KD) PJ:=(Subgroup.eq_top_of_card_eq _ hfs)▸Subgroup.mem_top σD
    have hle:Ideal.map (actZ (autZ.symm u4)).toRingHom PJ ≤ PJ:=by
     rw [Ideal.map_le_iff_le_comap];intro x hx
     have hsub:actZ (autZ.symm u4) x-x∈PJ:=hσD_in x
     have hadd:=PJ.add_mem hsub hx;rwa [sub_add_cancel] at hadd
    exact (Ideal.map_isMaximal_of_equiv (actZ (autZ.symm u4))).eq_of_le hPJm.ne_top hle
   obtain ⟨wu4,hwu4_ne,hu4_eq⟩:=hαZ_gal u4
   have heu:fval PJ ((autZ.symm u4) αZ)=fval PJ αZ:=by
    obtain ⟨a,b_val,hb_mem,hab⟩:=IsFractionRing.div_surjective (A:=𝓞 Zn) αZ
    let b:(𝓞 Zn)⁰ := ⟨b_val,hb_mem⟩
    have hb0:b.1≠0:=nonZeroDivisors.ne_zero b.2
    have ha0:a≠0:=fun h0=>hαZ_ne (by simp [← hab,h0])
    have hgL:(autZ.symm u4) αZ=algebraMap (𝓞 Zn) Zn (actZ (autZ.symm u4) a)/algebraMap (𝓞 Zn) Zn (actZ (autZ.symm u4) b.1):=by
     rw [← hab,map_div₀];rfl
    have hdr:∀ z:𝓞 Zn,ordP PJ (actZ (autZ.symm u4) z)=ordP PJ z:=fun z=>by
     dsimp only [ordP]
     set e4:=actZ (autZ.symm u4)
     have hcX:∀ k:ℕ,PJ^k∣Ideal.span {e4 z} ↔ PJ^k∣Ideal.span {z}:=fun k=>by
      constructor <;> rintro ⟨I,hI⟩
      ·refine ⟨Ideal.map e4.symm.toRingHom I,?_⟩
       have hm:=congrArg (Ideal.map e4.symm.toRingHom) hI
       have hP':Ideal.map e4.symm.toRingHom PJ=PJ:=by
        have:=congrArg (Ideal.map e4.symm.toRingHom) hfR.symm
        rw [Ideal.map_map,show e4.symm.toRingHom.comp e4.toRingHom=RingHom.id _
         from RingHom.ext fun w=>e4.symm_apply_apply w,Ideal.map_id] at this
        exact this
       rw [Ideal.map_span,𝓢                  ,Ideal.map_mul,Ideal.map_pow,hP'] at hm
       exact (show e4.symm.toRingHom (e4 z)=z from e4.symm_apply_apply z)▸hm
      ·refine ⟨Ideal.map e4.toRingHom I,?_⟩
       have hm:=congrArg (Ideal.map e4.toRingHom) hI
       have hP2:Ideal.map e4.toRingHom PJ=PJ:=hfR
       rw [Ideal.map_span,𝓢                  ,Ideal.map_mul,Ideal.map_pow,hP2] at hm
       exact hm
     by_cases hz:z=0
     ·simp [hz]
     ·have hz':e4 z≠0:=fun h=>hz (e4.injective (h.trans (map_zero _).symm))
      have hf1:=ideal_emult_ne_top hPJ0 hPJm.ne_top (Ideal.span_singleton_eq_bot.not.mpr hz')
      have hf2:=ideal_emult_ne_top hPJ0 hPJm.ne_top (Ideal.span_singleton_eq_bot.not.mpr hz)
      refine le_antisymm ?_ ?_
      ·exact ENat.natCast_le_natCast.mp (by
        rw [ENat.natCast_toNat hf2]
        exact le_emultiplicity_of_pow_dvd ((hcX _).mp
         (pow_dvd_of_le_emultiplicity (ENat.natCast_toNat hf1).le)))
      ·exact ENat.natCast_le_natCast.mp (by
        rw [ENat.natCast_toNat hf1]
        exact le_emultiplicity_of_pow_dvd ((hcX _).mpr
         (pow_dvd_of_le_emultiplicity (ENat.natCast_toNat hf2).le)))
    have ha0':actZ (autZ.symm u4) a≠0:=fun h=>ha0 ((actZ (autZ.symm u4)).injective (h.trans (map_zero _).symm))
    have hb0':actZ (autZ.symm u4) b.1≠0:=fun h=>hb0 ((actZ (autZ.symm u4)).injective (h.trans (map_zero _).symm))
    rw [hgL,← hab,hF PJ hPJm ha0' hb0',hF PJ hPJm ha0 hb0,hdr,hdr]
   have heu4:cz ((u4:ZMod m).val:ZMod D)*((u4:ZMod m).val:ℤ)=((u4:ZMod m).val:ℤ):=by rw [hhD,hχ_one,one_mul]
   have hv:=congrArg (fval PJ) hu4_eq
   rw [heu,hbt PJ hPJm (zpow_ne_zero _ hαZ_ne) (pow_ne_zero _ hwu4_ne),haC PJ hPJm hαZ_ne,heu4,← zpow_natCast wu4,haC PJ hPJm hwu4_ne] at hv
   have hd1:((3^n:ℕ):ℤ)∣((((u4:ZMod m).val:ℤ)-1)*fval PJ αZ):=⟨-fval PJ wu4,by linear_combination -hv⟩
   have hd2:((3^n:ℕ):ℤ)∣((((u4:ZMod m).val:ℤ)-4)*fval PJ αZ):=dvd_mul_of_dvd_left hhR _
   have hd3:((3^n:ℕ):ℤ)∣(3*fval PJ αZ):=by
    have hsub:=dvd_sub hd1 hd2
    rwa [show (((u4:ZMod m).val:ℤ)-1)*fval PJ αZ - (((u4:ZMod m).val:ℤ)-4)*fval PJ αZ=3*fval PJ αZ by ring] at hsub
   rw [← zpow_natCast αZ 3,haC PJ hPJm hαZ_ne];simpa using hd3
  ·
   let _ : Algebra (𝓞 Zn) (𝓞 Fn):=(RingOfIntegers.mapRingHom (algebraMap Zn Fn)).toAlgebra
   have:IsScalarTower (𝓞 Zn) Zn Fn:=IsScalarTower.of_algebraMap_eq fun _ => rfl
   let _ : Algebra (𝓞 E) (𝓞 Mn):=(RingOfIntegers.mapRingHom (algebraMap E Mn)).toAlgebra
   let _ : Algebra (𝓞 Mn) (𝓞 Fn):=(RingOfIntegers.mapRingHom (algebraMap Mn Fn)).toAlgebra
   have hf3:𝒹                  (algebraMap (𝓞 Zn) (𝓞 Fn)):=fun x y h=>Subtype.ext ((algebraMap Zn Fn).injective (congrArg Subtype.val h))
   obtain ⟨PJF,hPJFm,hcom_FZ⟩:=Ideal.exists_ideal_over_maximal_of_isIntegral PJ
    (Ideal.comap_bot_le_of_injective _ hf3)
   have hlo_FZ:PJF.LiesOver PJ:=⟨hcom_FZ.symm⟩
   have hPJF0:PJF ≠ ⊥ := (PJF.bot_lt_of_maximal (RingOfIntegers.not_isField Fn)).ne'
   let PJM:Ideal (𝓞 Mn):=Ideal.comap (algebraMap (𝓞 Mn) (𝓞 Fn)) PJF
   have hPJM0:PJM ≠ ⊥ := fun hb=>hPJF0 (Ideal.eq_bot_of_comap_eq_bot hb)
   have hPJMm:PJM.IsMaximal:=(inferInstance:PJM.IsPrime).isMaximal hPJM0
   let qJ:Ideal (𝓞 E):=Ideal.comap (algebraMap (𝓞 E) (𝓞 Mn)) PJM
   have hqJ0:qJ ≠ ⊥ := fun hb=>hPJM0 (Ideal.eq_bot_of_comap_eq_bot hb)
   have hqJm:qJ.IsMaximal:=(inferInstance:qJ.IsPrime).isMaximal hqJ0
   have hlo_ME:PJM.LiesOver qJ:=⟨rfl⟩
   have h3qJ:(3:𝓞 E)∉qJ:=fun h3in=>h3P (by
    have h3M:(3:𝓞 Mn)∈PJM:=by
     change algebraMap (𝓞 Mn) (𝓞 Fn) 3∈PJF
     have:algebraMap (𝓞 E) (𝓞 Mn) 3∈PJM:=h3in
     rwa [map_ofNat] at this
    have h3F:algebraMap (𝓞 Zn) (𝓞 Fn) 3∈PJF:=by
     rw [map_ofNat];rw [← map_ofNat (algebraMap (𝓞 Mn) (𝓞 Fn)) 3];exact h3M
    exact hcom_FZ▸h3F)
   have hinertM:Ideal.inertia Gal(Mn/E) PJM = ⊥ := p72 E M ha7 hEM haj hbp haf n qJ h3qJ PJM
   have hinertF:Ideal.inertia Gal(Fn/Zn) PJF = ⊥ := p78 resM hav
     (fun g y=>Subtype.ext (AlgEquiv.restrictNormal_commutes (g.restrictScalars ℚ) Mn y.1).symm)
     PJF hinertM
   obtain ⟨aZ,bZ,haZ0,hbZ0,habZ,hd⟩:=p76 Zn Fn PJ hPJ0 hPJm PJF hPJF0 hPJFm hinertF (3^n) hαZ_ne hβ_ne hαZ
   rw [← zpow_natCast αZ 3,haC PJ hPJm hαZ_ne,← habZ,hF PJ hPJm haZ0 hbZ0]
   exact dvd_mul_of_dvd_right hd 3
 have hd:=heB PJ₀ hPJ₀m;rwa [← hab₀,hF PJ₀ hPJ₀m ha₀ hb₀] at hd
private lemma p80
  {D:ℕ} [NeZero D] (hD:5 ≤ D) (h3D:𝖁           3 D)
  (cz:ZMod D → ℤ) (hχ_neg1:cz (-1)=1)
  {c:ℕ} (hc:c.Coprime (3*D)) (hχc:cz (c:ZMod D) = -1)
  {n:ℕ} (hn2:2 ≤ n)
  (Zn:IntermediateField ℚ (AlgebraicClosure ℚ))
  [FiniteDimensional ℚ Zn] [IsCyclotomicExtension {D*3^n} ℚ Zn]
  (αZ:Zn) (hαZ_ne:αZ≠0)
  (hαZ_order:∀ (t:ℤ) (y:Zn),y≠0 → αZ^t=y^(3^n) → ((3^n:ℕ):ℤ)∣t)
  (hαZ_gal :
   let m:=D*3^n
   let _ : NeZero m:=⟨mul_ne_zero (by omega) (by positivity)⟩
   let ho:Irreducible (𝒩                     m ℚ):=𝒢                                     (mul_pos (by omega) (by positivity))
   let autZ:Gal(Zn/ℚ) ≃* (ZMod m)ˣ:=IsCyclotomicExtension.autEquivPow Zn ho
   ∀ u:(ZMod m)ˣ,
    let eu:ℤ:=cz ((u:ZMod m).val:ZMod D)*((u:ZMod m).val:ℤ)
    ∃ wu:Zn,wu≠0∧(autZ.symm u) αZ=αZ^eu*wu^(3^n))
  (k:ℕ) (u:(𝓞 Zn)ˣ) (x y:𝓞 Zn) (hx0:x≠0) (hy0:y≠0)
  (hα₁_u:(αZ^3)^k=(u:Zn)*(algebraMap (𝓞 Zn) Zn x/algebraMap (𝓞 Zn) Zn y)^(3^n)) :
  3^(n-1)∣k:=by
 classical
 set m:=D*3^n
 have hE:0 < m:=mul_pos (by omega) (by positivity)
 have:NeZero m:=⟨hE.ne'⟩
 have hD3n:D.Coprime (3^n):=h3D.symm.pow_right n
 let _ : NumberField Zn:={}
 let ho:Irreducible (𝒩                     m ℚ):=𝒢                                     hE
 let autZ:Gal(Zn/ℚ) ≃* (ZMod m)ˣ:=IsCyclotomicExtension.autEquivPow Zn ho
 let actZ:Gal(Zn/ℚ) → (𝓞 Zn ≃+* 𝓞 Zn):=fun g=>RingOfIntegers.mapRingEquiv g.toRingEquiv
 set zm:Zn:=IsCyclotomicExtension.zeta m ℚ Zn
 have hzm:IsPrimitiveRoot zm m:=IsCyclotomicExtension.zeta_spec m ℚ Zn
 set z3n:Zn:=zm^D
 have hz3n:IsPrimitiveRoot z3n (3^n):=hzm.pow hE rfl
 set α₁:Zn:=αZ^3
 have hα₁_ne:α₁≠0:=pow_ne_zero 3 hαZ_ne
 let jAut:Gal(Zn/ℚ):=autZ.symm (-1)
 have hj_zm:jAut zm=zm⁻¹ := by
  have h1:jAut zm=zm^((-1:(ZMod m)ˣ):ZMod m).val:=autEquivPow_symm_zeta Zn ho (-1)
  have hval:((-1:(ZMod m)ˣ):ZMod m).val=m-1:=by
   change (-1:ZMod m).val=m-1
   obtain ⟨m',hm'⟩:∃ m',m=m'+1:=⟨m-1,by omega⟩
   rw [hm'];exact 𝔙                m'
  rw [h1,hval]
  exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ,show m-1+1=m by omega,hzm.pow_eq_one])
 let μO:𝓞 Zn:=(u:𝓞 Zn)*actZ jAut ((u⁻¹ : (𝓞 Zn)ˣ):𝓞 Zn)
 have hμO_norm:∀ φ:Zn →+* ℂ,‖φ (μO:Zn)‖ = 1:=by
  intro φ
  have hφj:∀ z:Zn,φ (jAut z)=star (φ z):=by
   let φA:Zn →ₐ[ℚ] ℂ:={
     toRingHom:=φ
     commutes':=fun q=>map_ratCast φ q }
   let ψA:Zn →ₐ[ℚ] ℂ:={
     toRingHom:=(starRingEnd ℂ).comp φ
     commutes':=fun q=>by simp [map_ratCast] }
   have heq:φA.comp jAut.toAlgHom=ψA:=by
    apply (hzm.powerBasis ℚ).algHom_ext
    simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,hzm.powerBasis_gen ℚ]
    change φ (jAut zm)=star (φ zm)
    rw [hj_zm,map_inv₀]
    have hn1 : ‖φ zm‖ = 1:=by
     have hp : ‖φ zm‖ ^ m=1:=by rw [← norm_pow,← map_pow,hzm.pow_eq_one,map_one,norm_one]
     exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hE.ne').mp (by simp [hp])
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    change (starRingEnd ℂ) (φ zm)*φ zm=1
    rw [mul_comm,Complex.mul_conj]
    rw [show (Complex.normSq (φ zm):ℂ)=((‖φ zm‖ ^ 2:ℝ):ℂ) by
     rw [Complex.normSq_eq_norm_sq],hn1];simp
   exact AlgHom.congr_fun heq
  have hu_ne:φ (u:Zn)≠0:=fun h0=>by
   have:φ ((u:Zn)*((u⁻¹ : (𝓞 Zn)ˣ):Zn))=1:=by
    rw [← map_mul];simp
   rw [map_mul,h0,zero_mul] at this;exact zero_ne_one this
  have hiF:φ (((u⁻¹ : (𝓞 Zn)ˣ):𝓞 Zn):Zn)=(φ (u:Zn))⁻¹ := eq_inv_of_mul_eq_one_left (by
    have h1:(((u⁻¹ : (𝓞 Zn)ˣ):𝓞 Zn):Zn)*(u:Zn)=1 :=
     congrArg (algebraMap (𝓞 Zn) Zn) (congrArg Units.val (inv_mul_cancel u))
    rw [← map_mul,h1,map_one])
  change ‖φ ((u:Zn)*jAut (((u⁻¹ : (𝓞 Zn)ˣ):𝓞 Zn):Zn))‖ = 1
  rw [map_mul,norm_mul,hφj,norm_star,hiF,norm_inv,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
 obtain ⟨d,hd1,hμd⟩:=p73 μO hμO_norm
 have hD3':¬ (3∣D):=fun h=>absurd (𝓰           (dvd_refl 3) h) (by rw [h3D.gcd_eq_one];decide)
 obtain ⟨d₀,r,hd₀_n3,hμ_ζ⟩:=p74 (by omega) hD3' (by omega)
  Zn hz3n hd1 (by exact_mod_cast hμd:(μO:Zn)^d=1)
 obtain ⟨wj,hwj_ne,hj_α⟩:=hαZ_gal (-1)
 have hj_α₁:∃ zj:Zn,zj≠0∧jAut α₁=α₁⁻¹ * zj^(3^n):=by
  have hval:((-1:(ZMod m)ˣ):ZMod m).val=m-1:=by
   change (-1:ZMod m).val=m-1
   obtain ⟨m',hm'⟩:∃ m',m=m'+1:=⟨m-1,by omega⟩
   rw [hm'];exact 𝔙                m'
  have hχm1:cz ((m-1:ℕ):ZMod D)=1:=by
   have:((m-1:ℕ):ZMod D) = -1:=by
    have hadd:((m-1:ℕ):ZMod D)+1=0:=by
     have h1:((m-1+1:ℕ):ZMod D)=0:=by
      rw [show m-1+1=m by omega]
      exact (𝓈                        m D).mpr (dvd_mul_right D _)
     rwa [𝔶           ,𝔁           ] at h1
    linear_combination hadd
   rw [this,hχ_neg1]
  have hej:cz (((-1:(ZMod m)ˣ):ZMod m).val:ZMod D)*(((-1:(ZMod m)ˣ):ZMod m).val:ℤ) = -1+((3^n:ℕ):ℤ)*(D:ℤ):=by
   rw [hval,hχm1,one_mul,𝔉            hE];dsimp [m];ring
  refine ⟨α₁^D*wj^3,mul_ne_zero (pow_ne_zero D hα₁_ne) (pow_ne_zero 3 hwj_ne),?_⟩
  dsimp only [α₁]
  rw [map_pow,hj_α,hej,mul_pow,← zpow_natCast (αZ ^ _),← zpow_mul,show (-1+((3^n:ℕ):ℤ)*(D:ℤ))*((3:ℕ):ℤ) = -((3:ℕ):ℤ)+(3:ℤ)*(D:ℤ)*((3^n:ℕ):ℤ) by push_cast;ring,zpow_add₀ hαZ_ne,zpow_neg,zpow_natCast,show (3:ℤ)*(D:ℤ)*((3^n:ℕ):ℤ)=((3*D*3^n:ℕ):ℤ) by push_cast;ring,zpow_natCast]
  simp only [mul_pow,← pow_mul]
  rw [show 3^n*3=3*3^n by ring,mul_assoc]
 obtain ⟨zj,hzj_ne,hj_α₁_eq⟩:=hj_α₁
 set qxy:Zn:=algebraMap (𝓞 Zn) Zn x/algebraMap (𝓞 Zn) Zn y
 have hcu:qxy≠0:=div_ne_zero (fun h=>hx0 (Subtype.ext h)) (fun h=>hy0 ((IsFractionRing.injective (𝓞 Zn) Zn) (h.trans (map_zero _).symm)))
 have hu_neZ:(u:Zn)≠0:=by
  intro h0
  have h2:(u:Zn)*(((u⁻¹ : (𝓞 Zn)ˣ):𝓞 Zn):Zn)=1 :=
   congrArg (algebraMap (𝓞 Zn) Zn) (congrArg Units.val (mul_inv_cancel u))
  rw [h0,zero_mul] at h2;exact zero_ne_one h2
 have hμ_rel:∃ z1:Zn,z1≠0∧(μO:Zn)=α₁^(2*k)*z1^(3^n):=by
  have hhO:(u:Zn)=α₁^k*(qxy⁻¹)^(3^n):=by
   rw [hα₁_u,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hcu),mul_one]
  have hiv:jAut (((u⁻¹ : (𝓞 Zn)ˣ):𝓞 Zn):Zn)=(jAut (u:Zn))⁻¹ := eq_inv_of_mul_eq_one_left (by
    have h1:(((u⁻¹ : (𝓞 Zn)ˣ):𝓞 Zn):Zn)*(u:Zn)=1 :=
     congrArg (algebraMap (𝓞 Zn) Zn) (congrArg Units.val (inv_mul_cancel u))
    rw [← map_mul,h1,map_one])
  have hju:(jAut (u:Zn))⁻¹ = α₁^k*((zj⁻¹)^k*jAut qxy)^(3^n):=by
   rw [hhO,map_mul,map_pow jAut α₁ k,map_pow jAut (qxy⁻¹),map_inv₀,hj_α₁_eq,mul_pow,inv_pow,mul_inv_rev,mul_inv_rev,inv_inv,← inv_pow (jAut qxy)⁻¹,inv_inv,← inv_pow (zj^(3^n)),← inv_pow zj,← pow_mul zj⁻¹,mul_comm (3^n) k,pow_mul,mul_pow];ring
  refine ⟨qxy⁻¹ * (zj⁻¹ ^ k*jAut qxy),mul_ne_zero (inv_ne_zero hcu)
    (mul_ne_zero (pow_ne_zero k (inv_ne_zero hzj_ne)) ((map_ne_zero jAut).mpr hcu)),?_⟩
  change (u:Zn)*jAut (((u⁻¹ : (𝓞 Zn)ˣ):𝓞 Zn):Zn) = _
  rw [hiv,hju];conv_lhs=>arg 1;rw [hhO]
  rw [mul_pow (qxy⁻¹),two_mul,pow_add α₁ k k];ring
 obtain ⟨z1,hz1_ne,hμ_eq⟩:=hμ_rel
 have hey:z3n^r=α₁^(2*k*d₀)*(z1^d₀)^(3^n):=by
  rw [← hμ_ζ,hμ_eq,mul_pow,← pow_mul α₁ (2*k) d₀,← pow_mul z1 (3^n) d₀,mul_comm (3^n) d₀,pow_mul z1 d₀ (3^n)]
 have _ : NeZero D:=⟨by omega⟩
 have _ : NeZero (3^n):=⟨by positivity⟩
 obtain ⟨ub,hub_D_raw,hub_3n_raw⟩:=p71 hD3n
  (𝒦                  c (hc.coprime_dvd_right (dvd_mul_left D 3))) 1
 have hub_D:cz ((ub:ZMod m).val:ZMod D) = -1:=by
  have h2:((ub:ZMod m).val:ZMod D)=(c:ZMod D):=by simpa using hub_D_raw
  rw [h2,hχc]
 have hfX:((3^n:ℕ):ℤ)∣(((ub:ZMod m).val:ℤ)-1):=by
  rw [← 𝓔                                ]
  have h2:(((ub:ZMod m).val:ℕ):ZMod (3^n))=1:=by simpa using hub_3n_raw
  push_cast;rw [h2,sub_self]
 set sb:=autZ.symm ub
 have hf5:sb z3n=z3n:=by
  dsimp only [z3n];rw [map_pow,autEquivPow_symm_zeta Zn ho ub,← pow_mul,mul_comm _ D,pow_mul]
  obtain ⟨q,hq⟩:=hfX
  have hz:z3n^((ub:ZMod m).val:ℤ)=z3n:=by
   rw [show ((ub:ZMod m).val:ℤ)=1+((3^n:ℕ):ℤ)*q by linarith,zpow_add₀ (hz3n.ne_zero (by positivity)),zpow_one,zpow_mul,zpow_natCast,hz3n.pow_eq_one,one_zpow,mul_one]
  rwa [zpow_natCast] at hz
 obtain ⟨wb,hwb_ne,hb_α⟩:=hαZ_gal ub
 obtain ⟨qb,hqb⟩:=hfX
 have he6:sb (z3n^r)=z3n^r:=by rw [map_pow,hf5]
 have hdE:=congrArg sb hey
 rw [he6,map_mul,map_pow sb α₁,map_pow sb (z1^d₀)] at hdE
 have hsb_α₁:sb α₁=α₁⁻¹ * (α₁^(-qb)*(wb^3))^(3^n):=by
  have heb:cz ((ub:ZMod m).val:ZMod D)*((ub:ZMod m).val:ℤ) = -1+((3^n:ℕ):ℤ)*(-qb):=by rw [hub_D];linear_combination -hqb
  dsimp only [α₁];rw [map_pow,hb_α,heb,mul_pow,mul_pow,← zpow_natCast (αZ ^ _),← zpow_mul,show (-1+((3^n:ℕ):ℤ)*(-qb))*((3:ℕ):ℤ) = -((3:ℕ):ℤ)+((3:ℕ):ℤ)*(-qb)*((3^n:ℕ):ℤ) by push_cast;ring,zpow_add₀ hαZ_ne,zpow_neg,zpow_natCast,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,← pow_mul wb,mul_comm (3^n) 3,pow_mul,mul_assoc]
 set zb:Zn:=α₁^(-qb)*wb^3
 have hhB:zb≠0:=mul_ne_zero (zpow_ne_zero _ hα₁_ne) (pow_ne_zero 3 hwb_ne)
 rw [hsb_α₁] at hdE
 set zFin:Zn:=zb^(2*k*d₀)*sb (z1^d₀)*(z1^d₀)⁻¹
 have heA:zFin≠0:=mul_ne_zero
  (mul_ne_zero (pow_ne_zero _ hhB) ((map_ne_zero sb).mpr (pow_ne_zero _ hz1_ne)))
  (inv_ne_zero (pow_ne_zero _ hz1_ne))
 have hαZ_pow:αZ^((12*k*d₀:ℕ):ℤ)=zFin^(3^n):=by
  rw [zpow_natCast,show 12*k*d₀=3*(4*k*d₀) by ring,pow_mul]
  change α₁^(4*k*d₀)=zFin^(3^n)
  have hquot:α₁^(2*k*d₀)*(z1^d₀)^(3^n)=(α₁⁻¹)^(2*k*d₀)*(zb^(2*k*d₀)*sb (z1^d₀))^(3^n):=by
   rw [← hey];conv_lhs=>rw [hdE]
   have h1:(α₁⁻¹ * zb^(3^n))^(2*k*d₀)=(α₁⁻¹)^(2*k*d₀)*(zb^(2*k*d₀))^(3^n):=by
    rw [mul_pow,← pow_mul zb,mul_comm (3^n),pow_mul zb]
   rw [h1,mul_pow (zb^(2*k*d₀)),mul_assoc]
  have h1:=congrArg (fun w=>w*α₁^(2*k*d₀)*((z1^d₀)⁻¹)^(3^n)) hquot
  dsimp only [zFin];rw [mul_pow,mul_pow]
  have hl:α₁^(2*k*d₀)*(z1^d₀)^(3^n)*α₁^(2*k*d₀)*((z1^d₀)⁻¹)^(3^n)=α₁^(4*k*d₀):=by
   rw [show α₁^(2*k*d₀)*(z1^d₀)^(3^n)*α₁^(2*k*d₀)*((z1^d₀)⁻¹)^(3^n)=(α₁^(2*k*d₀)*α₁^(2*k*d₀))*((z1^d₀*(z1^d₀)⁻¹)^(3^n)) by
      rw [mul_pow];ring,
    mul_inv_cancel₀ (pow_ne_zero _ hz1_ne),one_pow,mul_one,← pow_add,
    show 2*k*d₀+2*k*d₀=4*k*d₀ by ring]
  have hr:(α₁⁻¹)^(2*k*d₀)*(zb^(2*k*d₀)*sb (z1^d₀))^(3^n)*α₁^(2*k*d₀)*((z1^d₀)⁻¹)^(3^n)=(zb^(2*k*d₀))^(3^n)*(sb (z1^d₀))^(3^n)*((z1^d₀)⁻¹)^(3^n):=by
   rw [inv_pow,mul_pow]
   have:((α₁^(2*k*d₀))⁻¹ * α₁^(2*k*d₀))=1:=inv_mul_cancel₀ (pow_ne_zero _ hα₁_ne)
   calc _ = ((α₁^(2*k*d₀))⁻¹ * α₁^(2*k*d₀)) *
           ((zb^(2*k*d₀))^(3^n)*(sb (z1^d₀))^(3^n) *
             ((z1^d₀)⁻¹)^(3^n)):=by ring
     _ = _ := by rw [this,one_mul]
  rw [hl,hr] at h1;exact h1
 have hiz:=hαZ_order ((12*k*d₀:ℕ):ℤ) zFin heA hαZ_pow
 have hcP:3^n∣3*(k*(4*d₀)):=by
  have:3^n∣12*k*d₀:=by exact_mod_cast hiz
  convert this using 1;ring
 have hdvd1:3^(n-1)∣k*(4*d₀):=by
  conv_lhs at hcP=>rw [show n=(n-1)+1 by omega,pow_succ']
  exact (𝕐                        (by norm_num:0 < 3)).mp hcP
 have hcop4:(3^(n-1)).Coprime (4*d₀):=((by decide:(3:ℕ).Coprime 4).mul_right
   (𝒵.coprime_iff_not_dvd.mpr               hd₀_n3)).pow_left (n-1)
 exact hcop4.dvd_of_dvd_mul_right hdvd1
private lemma p81 {R:Type*} [CommRing R] [IsDedekindDomain R]
  (hnb:∀ P:Ideal R,P.IsMaximal → P ≠ ⊥)
  {a b:R} (ha:a≠0) (hb:b≠0){N:ℕ} (hN:1 ≤ N)
  (hdiv:∀ P:Ideal R,P.IsMaximal → (N:ℤ)∣((emultiplicity P (Ideal.span {a})).toNat:ℤ) - ((emultiplicity P (Ideal.span {b})).toNat:ℤ)) :
  ∃ Inum Iden:Ideal R,Inum≠0∧Iden≠0∧Ideal.span {a}*Iden^N=Ideal.span {b}*Inum^N:=by
 classical
 let ord:Ideal R → R → ℕ:=fun P z=>(emultiplicity P (Ideal.span {z})).toNat
 have hmul:∀ P:Ideal R,P.IsMaximal → ∀ {X Y:Ideal R},X≠0 → Y≠0 → (emultiplicity P (X*Y)).toNat=(emultiplicity P X).toNat+(emultiplicity P Y).toNat:=by
  intro P hPm X Y hX hY
  rw [emultiplicity_mul (Ideal.prime_of_isPrime (hnb P hPm) hPm.isPrime),ENat.toNat_add
   (ideal_emult_ne_top (hnb P hPm) hPm.ne_top hX) (ideal_emult_ne_top (hnb P hPm) hPm.ne_top hY)]
 have hpow:∀ P:Ideal R,P.IsMaximal → ∀ {X:Ideal R},X≠0 → ∀ k:ℕ,(emultiplicity P (X^k)).toNat=k*(emultiplicity P X).toNat:=by
  intro P hPm X hX k;induction k with
  | zero =>
   rw [pow_zero,Ĵ           ];refine ENat.toNat_eq_zero.mpr (Or.inl ?_)
   exact emultiplicity_eq_zero.mpr fun hd=>hPm.ne_top ((Ideal.eq_top_iff_one P).mpr (Ideal.dvd_iff_le.mp hd (show (1:R)∈(1:Ideal R) by rw [Ideal.one_eq_top];trivial)))
  | succ k ih=>rw [pow_succ',hmul P hPm hX (pow_ne_zero k hX),ih,𝕲           ,add_comm]
 let S:Finset (Ideal R):=(UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})).toFinset ∪
  (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b})).toFinset
 have hSm:∀ Q∈S,Q.IsMaximal∧Q ≠ ⊥ := fun Q hQ=>by
  rcases 𝕬.mp                hQ with h | h <;>
  ·have pQ:=UniqueFactorizationMonoid.prime_of_normalized_factor Q (𝓊.mp                     h)
   exact ⟨(Ideal.isPrime_of_prime pQ).isMaximal pQ.ne_zero,pQ.ne_zero⟩
 let e1:Ideal R → ℕ:=fun Q=>(ord Q a-min (ord Q a) (ord Q b))/N
 let e2:Ideal R → ℕ:=fun Q=>(ord Q b-min (ord Q a) (ord Q b))/N
 refine ⟨∏ Q∈S,Q^e1 Q,∏ Q∈S,Q^e2 Q,𝓦.mpr                       fun Q hQ=>pow_ne_zero _ (hSm Q hQ).2,𝓦.mpr                       fun Q hQ=>pow_ne_zero _ (hSm Q hQ).2,?_⟩
 have hprd:∀ (e:Ideal R → ℕ) (P:Ideal R),P.IsMaximal → (emultiplicity P (∏ Q∈S,Q^e Q)).toNat=if P∈S then e P else 0:=by
  intro e P hPm
  have hP0:=hnb P hPm
  have:∀ T:Finset (Ideal R),(∀ Q∈T,Q.IsMaximal∧Q ≠ ⊥) → (emultiplicity P (∏ Q∈T,Q^e Q)).toNat=if P∈T then e P else 0:=by
   intro T;refine 𝓛                   T ?_ fun Q T hQT ih hT => ?_
   ·intro _;simp only [𝕤                ,𝕟                  ,if_false]
    exact ENat.toNat_eq_zero.mpr (Or.inl (emultiplicity_eq_zero.mpr fun hd=>hPm.ne_top ((Ideal.eq_top_iff_one P).mpr (Ideal.dvd_iff_le.mp hd (show (1:R)∈(1:Ideal R) by rw [Ideal.one_eq_top];trivial)))))
   ·have hQ:=hT Q (𝓵                      Q T)
    have hT':∀ Q'∈T,Q'.IsMaximal∧Q' ≠ ⊥ := fun Q' hQ'=>hT Q' (𝓮                        hQ')
    rw [𝓉                  hQT,hmul P hPm (pow_ne_zero _ hQ.2)
     (𝓦.mpr                       fun Q' hQ'=>pow_ne_zero _ (hT' Q' hQ').2),
     ih hT',hpow P hPm hQ.2]
    by_cases hPQ:P=Q
    ·subst hPQ;rw [if_pos (𝓵                      P T),if_neg hQT,add_zero,ideal_emult_self hP0 hPm.ne_top,ENat.toNat_one,mul_one]
    ·have h0:(emultiplicity P Q).toNat=0:=ENat.toNat_eq_zero.mpr (Or.inl
      (emultiplicity_eq_zero.mpr fun hd=>hPQ (hQ.1.eq_of_le hPm.ne_top (Ideal.dvd_iff_le.mp hd)).symm))
     rw [h0,mul_zero,zero_add];by_cases hPT:P∈T
     ·rw [if_pos hPT,if_pos (𝓮                        hPT)]
     ·rw [if_neg hPT,if_neg (fun h=>(𝓧.mp                 h).elim hPQ hPT)]
  exact this S hSm
 have hIn0:(∏ Q∈S,Q^e1 Q)≠0:=𝓦.mpr                       fun Q hQ=>pow_ne_zero _ (hSm Q hQ).2
 have hId0:(∏ Q∈S,Q^e2 Q)≠0:=𝓦.mpr                       fun Q hQ=>pow_ne_zero _ (hSm Q hQ).2
 refine ideal_eq_of_emult_toNat
  (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr ha) (pow_ne_zero N hId0))
  (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hb) (pow_ne_zero N hIn0)) fun P hPm => ?_
 rw [hmul P hPm (Ideal.span_singleton_eq_bot.not.mpr ha) (pow_ne_zero N hId0),hmul P hPm (Ideal.span_singleton_eq_bot.not.mpr hb) (pow_ne_zero N hIn0),hpow P hPm hId0,hpow P hPm hIn0,hprd e2 P hPm,hprd e1 P hPm]
 have _ := hN
 by_cases hPS:P∈S
 ·rw [if_pos hPS,if_pos hPS]
  have hd:=hdiv P hPm
  change ord P a+N*e2 P=ord P b+N*e1 P
  by_cases hab:ord P a ≤ ord P b
  ·have h1:N∣ord P b-ord P a:=by
    rw [← 𝖟                      ,𝔉            hab]
    exact dvd_neg.mp (by simpa [neg_sub] using hd)
   have he1:e1 P=0:=by dsimp only [e1];rw [ĥ               hab,𝕳           ,Ķ           ]
   have he2:N*e2 P=ord P b-ord P a:=by
    dsimp only [e2];rw [ĥ               hab];exact 𝓃                   h1
   rw [he1,he2];omega
  ·replace hab:=lt_of_not_ge hab
   have h1:N∣ord P a-ord P b:=by
    rw [← 𝖟                      ,𝔉            hab.le];exact hd
   have he2:e2 P=0:=by dsimp only [e2];rw [ġ                hab.le,𝕳           ,Ķ           ]
   have he1:N*e1 P=ord P a-ord P b:=by
    dsimp only [e1];rw [ġ                hab.le];exact 𝓃                   h1
   rw [he1,he2];omega
 ·rw [if_neg hPS,if_neg hPS,Nat.mul_zero,add_zero,add_zero]
  have hzero:∀ {z:R} (hz:z≠0),P∉(UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})).toFinset → ord P z=0:=by
   intro z hz hnot;by_contra hne
   have hd:P∣Ideal.span {z}:=by
    have h1:(1:ℕ∞) ≤ emultiplicity P (Ideal.span {z}):=by
     rw [← ENat.natCast_toNat (ideal_emult_ne_top (hnb P hPm)
      hPm.ne_top (Ideal.span_singleton_eq_bot.not.mpr hz))]
     exact_mod_cast 𝒿                  hne
    simpa using pow_dvd_of_le_emultiplicity h1
   obtain ⟨Q,hQ,hPQ⟩:=UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
    (Ideal.span_singleton_eq_bot.not.mpr hz) (Ideal.prime_of_isPrime (hnb P hPm) hPm.isPrime).irreducible hd
   exact hnot (associated_iff_eq.mp hPQ▸𝓊.mpr                     hQ)
  rw [𝕬               ,not_or] at hPS
  exact (hzero ha hPS.1).trans (hzero hb hPS.2).symm
private lemma p82 {R:Type*} [CommRing R] [IsDedekindDomain R]
  {A B:Ideal R} (hA:A≠0) (hB:B≠0) :
  ClassGroup.mk0 ⟨A*B,mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hA hB)⟩=ClassGroup.mk0 ⟨A,mem_nonZeroDivisors_of_ne_zero hA⟩*ClassGroup.mk0 ⟨B,mem_nonZeroDivisors_of_ne_zero hB⟩ :=
 ClassGroup.mk0.map_mul ⟨A,mem_nonZeroDivisors_of_ne_zero hA⟩
  ⟨B,mem_nonZeroDivisors_of_ne_zero hB⟩
private lemma p83 {R:Type*} [CommRing R] [IsDedekindDomain R]
  {J I:Ideal R} (hJ:J≠0) (hI:I≠0) (k:ℕ){w:R} (hw:w≠0) :
  ClassGroup.mk0 ⟨J*I^k*Ideal.span {w},mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (mul_ne_zero hJ (pow_ne_zero k hI))
    (Ideal.span_singleton_eq_bot.not.mpr hw))⟩ =
   ClassGroup.mk0 ⟨J,mem_nonZeroDivisors_of_ne_zero hJ⟩*(ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_of_ne_zero hI⟩)^k:=by
 have h1:(⟨J*I^k*Ideal.span {w},mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (mul_ne_zero hJ (pow_ne_zero k hI))
    (Ideal.span_singleton_eq_bot.not.mpr hw))⟩:(Ideal R)⁰) =
   ⟨J,mem_nonZeroDivisors_of_ne_zero hJ⟩*⟨I,mem_nonZeroDivisors_of_ne_zero hI⟩^k*⟨Ideal.span {w},mem_nonZeroDivisors_of_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hw)⟩ :=
  Subtype.ext rfl
 have hp:ClassGroup.mk0 ⟨Ideal.span {w},mem_nonZeroDivisors_of_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hw)⟩=1:=(ClassGroup.mk0_eq_one_iff _).mpr ⟨w,rfl⟩
 rw [h1,map_mul,map_mul,map_pow,hp,mul_one]
private lemma p84 {R:Type*} [CommRing R] [IsDedekindDomain R]
  (σ:R ≃+* R){N:ℕ} (hN:0 < N)
  {aO bO pw qw:R} (haO:aO≠0) (hbO:bO≠0) (hpw:pw≠0) (hqw:qw≠0)
  {Inum Iden:Ideal R} (hInum0:Inum≠0) (hIden0:Iden≠0)
  (haZ:Ideal.span {aO}*Iden^N=Ideal.span {bO}*Inum^N)
  (hba:∀ {A B:Ideal R},A≠0 → B≠0 → A^N=B^N → A=B)
  (k:ℕ){s:Bool}
  (hcross:if s then σ aO*bO^k*qw^N=σ bO*aO^k*pw^N
       else σ aO*aO^k*qw^N=σ bO*bO^k*pw^N) :
  let Cn:=ClassGroup.mk0 ⟨Inum,mem_nonZeroDivisors_of_ne_zero hInum0⟩*(ClassGroup.mk0 ⟨Iden,mem_nonZeroDivisors_of_ne_zero hIden0⟩)⁻¹
  classGroupMap σ Cn=Cn^(if s then (k:ℤ) else -(k:ℤ)):=by
 have _ := hN
 have hmap0:∀ {I:Ideal R},I≠0 → Ideal.map σ.toRingHom I≠0:=fun {I} hI h=>hI (by
  have h1:=congrArg (Ideal.map σ.symm.toRingHom) h
  rw [Ideal.map_map,show σ.symm.toRingHom.comp σ.toRingHom=RingHom.id R by ext;simp,Ideal.map_id] at h1
  exact h1.trans Ideal.map_bot)
 set Jn:=Ideal.map σ.toRingHom Inum
 set Jd:=Ideal.map σ.toRingHom Iden
 have hJn0:Jn≠0:=hmap0 hInum0
 have hJd0:Jd≠0:=hmap0 hIden0
 have hcJ:Ideal.span {σ aO}*Jd^N=Ideal.span {σ bO}*Jn^N:=by
  simpa [Jn,Jd,Ideal.map_mul,Ideal.map_pow,Ideal.map_span] using
   congrArg (Ideal.map σ.toRingHom) haZ
 have hsb0:Ideal.span {σ bO}≠0:=Ideal.span_singleton_eq_bot.not.mpr fun h=>hbO (σ.injective (h.trans (map_zero _).symm))
 dsimp only
 rw [map_mul,map_inv,p69 σ Inum hInum0 hJn0,p69 σ Iden hIden0 hJd0]
 set x1:=ClassGroup.mk0 ⟨Jn,mem_nonZeroDivisors_of_ne_zero hJn0⟩
 set x2:=ClassGroup.mk0 ⟨Jd,mem_nonZeroDivisors_of_ne_zero hJd0⟩
 set y1:=ClassGroup.mk0 ⟨Inum,mem_nonZeroDivisors_of_ne_zero hInum0⟩
 set y2:=ClassGroup.mk0 ⟨Iden,mem_nonZeroDivisors_of_ne_zero hIden0⟩
 have hstep:∀ {Y1 Y2:Ideal R} (hY1:Y1≠0) (hY2:Y2≠0),(Jn*Y2^k*Ideal.span {qw})^N=(Jd*Y1^k*Ideal.span {pw})^N → x1*x2⁻¹ = ClassGroup.mk0 ⟨Y1,mem_nonZeroDivisors_of_ne_zero hY1⟩^k*(ClassGroup.mk0 ⟨Y2,mem_nonZeroDivisors_of_ne_zero hY2⟩^k)⁻¹ := by
  intro Y1 Y2 hY1 hY2 hidN
  have hL0:=mul_ne_zero (mul_ne_zero hJn0 (pow_ne_zero k hY2)) (Ideal.span_singleton_eq_bot.not.mpr hqw)
  have hR0:=mul_ne_zero (mul_ne_zero hJd0 (pow_ne_zero k hY1)) (Ideal.span_singleton_eq_bot.not.mpr hpw)
  have hmk:ClassGroup.mk0 ⟨Jn*Y2^k*Ideal.span {qw},mem_nonZeroDivisors_of_ne_zero hL0⟩=ClassGroup.mk0 ⟨Jd*Y1^k*Ideal.span {pw},mem_nonZeroDivisors_of_ne_zero hR0⟩ :=
   congrArg ClassGroup.mk0 (Subtype.ext (hba hL0 hR0 hidN))
  rw [p83 hJn0 hY2 k hqw,p83 hJd0 hY1 k hpw] at hmk
  set z1:=ClassGroup.mk0 ⟨Y1,mem_nonZeroDivisors_of_ne_zero hY1⟩
  set z2:=ClassGroup.mk0 ⟨Y2,mem_nonZeroDivisors_of_ne_zero hY2⟩
  rw [← mul_inv_cancel_right (x1*x2⁻¹) (z2^k),mul_right_comm x1,hmk,mul_comm x2,mul_inv_cancel_right]
 cases s
 ·simp only [ę                 ,↓reduceIte] at hcross ⊢
  rw [zpow_neg,zpow_natCast,mul_pow,inv_pow,mul_inv_rev,inv_inv]
  refine hstep hIden0 hInum0 (mul_left_cancel₀
   (mul_ne_zero hsb0 (pow_ne_zero k (Ideal.span_singleton_eq_bot.not.mpr hbO))) ?_)
  have hc1:Ideal.span {σ aO}*Ideal.span {aO}^k*Ideal.span {qw}^N=Ideal.span {σ bO}*Ideal.span {bO}^k*Ideal.span {pw}^N:=by
   simp only [Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,hcross]
  calc _ = (Ideal.span {σ bO}*Jn^N)*(Ideal.span {bO}*Inum^N)^k*Ideal.span {qw}^N:=by ring
    _ = (Ideal.span {σ aO}*Ideal.span {aO}^k*Ideal.span {qw}^N)*Jd^N*(Iden^N)^k:=by
          rw [← hcJ,← haZ];ring
    _ = _ := by rw [hc1];ring
 ·simp only [↓reduceIte] at hcross ⊢
  rw [zpow_natCast,mul_pow,inv_pow]
  refine hstep hInum0 hIden0 (mul_left_cancel₀ (mul_ne_zero
   (mul_ne_zero hsb0 (pow_ne_zero k (Ideal.span_singleton_eq_bot.not.mpr hbO)))
   (pow_ne_zero k (Ideal.span_singleton_eq_bot.not.mpr haO))) ?_)
  have hc1:Ideal.span {σ aO}*Ideal.span {bO}^k*Ideal.span {qw}^N=Ideal.span {σ bO}*Ideal.span {aO}^k*Ideal.span {pw}^N:=by
   simp only [Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,hcross]
  calc _ = (Ideal.span {σ bO}*Jn^N)*Ideal.span {bO}^k *
          Ideal.span {qw}^N*(Ideal.span {aO}*Iden^N)^k:=by ring
    _ = (Ideal.span {σ aO}*Ideal.span {bO}^k*Ideal.span {qw}^N) *
          Jd^N*(Ideal.span {bO}*Inum^N)^k:=by rw [← hcJ,haZ];ring
    _ = _ := by rw [hc1];ring
private lemma p85
  {D:ℕ} [NeZero D] (hD:5 ≤ D) (h3D:𝖁           3 D)
  (cz:ZMod D → ℤ)
  (hχ_mul:∀ x y:ZMod D,cz (x*y)=cz x*cz y)
  (hχ_one:cz 1=1) (hχ_neg1:cz (-1)=1)
  (hχ_unit:∀ x:ZMod D,IsUnit x → cz x=1∨cz x = -1)
  {c:ℕ} (hc:c.Coprime (3*D)) (hχc:cz (c:ZMod D) = -1)
  {n:ℕ} (hn2:2 ≤ n) (hbg:¬ ((3^(n-1):ℤ)∣stickSum D cz c n))
  (Zn:IntermediateField ℚ (AlgebraicClosure ℚ))
  [FiniteDimensional ℚ Zn] [IsCyclotomicExtension {D*3^n} ℚ Zn]
  (αZ:Zn) (hαZ_ne:αZ≠0)
  (hαZ_order:∀ (t:ℤ) (y:Zn),y≠0 → αZ^t=y^(3^n) → ((3^n:ℕ):ℤ)∣t)
  (hαZ_gal :
   let m:=D*3^n
   let _ : NeZero m:=⟨mul_ne_zero (by omega) (by positivity)⟩
   let ho:Irreducible (𝒩                     m ℚ):=𝒢                                     (mul_pos (by omega) (by positivity))
   let autZ:Gal(Zn/ℚ) ≃* (ZMod m)ˣ:=IsCyclotomicExtension.autEquivPow Zn ho
   ∀ u:(ZMod m)ˣ,
    let eu:ℤ:=cz ((u:ZMod m).val:ZMod D)*((u:ZMod m).val:ℤ)
    ∃ wu:Zn,wu≠0∧(autZ.symm u) αZ=αZ^eu*wu^(3^n))
  (heT:∀ (PJ:Ideal (𝓞 Zn)),PJ.IsMaximal → ∀ {a b:𝓞 Zn},a≠0 → b≠0 → algebraMap (𝓞 Zn) Zn a/algebraMap (𝓞 Zn) Zn b=αZ^3 → ((3^n:ℕ):ℤ)∣(((emultiplicity PJ (Ideal.span {a})).toNat:ℤ) - ((emultiplicity PJ (Ideal.span {b})).toNat:ℤ))) :
  False:=by
 classical
 set m:=D*3^n
 have hE:0 < m:=mul_pos (by omega) (by positivity)
 have hfF:2 ≤ m:=by
  have:9 ≤ 3^n:=le_trans (by norm_num:9 ≤ 3^2)
   (𝕠                    (by norm_num) hn2)
  dsimp only [m];nlinarith
 have:NeZero m:=⟨hE.ne'⟩
 have hD3n:D.Coprime (3^n):=h3D.symm.pow_right n
 let _ : NumberField Zn:={}
 let _ : IsGalois ℚ Zn:=IsCyclotomicExtension.isGalois {m} ℚ Zn
 let ho:Irreducible (𝒩                     m ℚ):=𝒢                                     hE
 let autZ:Gal(Zn/ℚ) ≃* (ZMod m)ˣ:=IsCyclotomicExtension.autEquivPow Zn ho
 let actZ:Gal(Zn/ℚ) → (𝓞 Zn ≃+* 𝓞 Zn):=fun g=>RingOfIntegers.mapRingEquiv g.toRingEquiv
 set zm:Zn:=IsCyclotomicExtension.zeta m ℚ Zn
 have hzm:IsPrimitiveRoot zm m:=IsCyclotomicExtension.zeta_spec m ℚ Zn
 set z3n:Zn:=zm^D
 have hz3n:IsPrimitiveRoot z3n (3^n):=hzm.pow hE rfl
 set α₁:Zn:=αZ^3
 have hα₁_ne:α₁≠0:=pow_ne_zero 3 hαZ_ne
 obtain ⟨aO,bO,hbO_mem,hα₁_div⟩:=IsFractionRing.div_surjective (A:=𝓞 Zn) α₁
 have haE:bO≠0:=nonZeroDivisors.ne_zero hbO_mem
 have ha5:aO≠0:=fun h=>hα₁_ne (by simp [← hα₁_div,h])
 have hnbZ:∀ P:Ideal (𝓞 Zn),P.IsMaximal → P ≠ ⊥ := fun P _ => (P.bot_lt_of_maximal (RingOfIntegers.not_isField Zn)).ne'
 have hcw:∀ (PJ:Ideal (𝓞 Zn)),PJ.IsMaximal → ∀ {A B:Ideal (𝓞 Zn)},A≠0 → B≠0 → (emultiplicity PJ (A*B)).toNat=(emultiplicity PJ A).toNat+(emultiplicity PJ B).toNat:=by
  intro PJ hPJm A B hA hB
  rw [emultiplicity_mul (Ideal.prime_of_isPrime (hnbZ PJ hPJm) hPJm.isPrime),ENat.toNat_add
   (ideal_emult_ne_top (hnbZ PJ hPJm) hPJm.ne_top hA)
   (ideal_emult_ne_top (hnbZ PJ hPJm) hPJm.ne_top hB)]
 have hbn:∀ (PJ:Ideal (𝓞 Zn)),PJ.IsMaximal → ∀ {A:Ideal (𝓞 Zn)},A≠0 → ∀ k:ℕ,(emultiplicity PJ (A^k)).toNat=k*(emultiplicity PJ A).toNat:=by
  intro PJ hPJm A hA k;induction k with
  | zero =>
   rw [pow_zero,Ĵ           ];refine ENat.toNat_eq_zero.mpr (Or.inl ?_)
   exact emultiplicity_eq_zero.mpr fun hd=>hPJm.ne_top ((Ideal.eq_top_iff_one PJ).mpr (Ideal.dvd_iff_le.mp hd (show (1:𝓞 Zn)∈(1:Ideal (𝓞 Zn)) by rw [Ideal.one_eq_top];trivial)))
  | succ k ih=>rw [pow_succ',hcw PJ hPJm hA (pow_ne_zero k hA),ih,𝕲           ,add_comm]
 obtain ⟨Inum,Iden,hInum0,hIden0,haZ⟩:=p81 hnbZ ha5 haE (𝓐              n 3 (by norm_num)) fun PJ hPJm=>heT PJ hPJm ha5 haE hα₁_div
 let Cn:ClassGroup (𝓞 Zn):=ClassGroup.mk0 ⟨Inum,mem_nonZeroDivisors_of_ne_zero hInum0⟩*(ClassGroup.mk0 ⟨Iden,mem_nonZeroDivisors_of_ne_zero hIden0⟩)⁻¹
 have hf7:∀ {A B:Ideal (𝓞 Zn)} (hA:A≠0) (hB:B≠0),A=B → ClassGroup.mk0 ⟨A,mem_nonZeroDivisors_of_ne_zero hA⟩=ClassGroup.mk0 ⟨B,mem_nonZeroDivisors_of_ne_zero hB⟩:=fun hA hB h =>
  congrArg (fun X:(Ideal (𝓞 Zn))⁰ => ClassGroup.mk0 X) (Subtype.ext h)
 have hbV:∀ {z:𝓞 Zn} (hz:z≠0),ClassGroup.mk0 ⟨Ideal.span {z},mem_nonZeroDivisors_of_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hz)⟩=1:=fun {z} hz=>(ClassGroup.mk0_eq_one_iff _).mpr ⟨z,rfl⟩
 have hdJ:Cn^(3^n)=1:=by
  dsimp only [Cn];rw [mul_pow,inv_pow,← map_pow,← map_pow]
  have hmul:=hf7
   (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr ha5) (pow_ne_zero _ hIden0))
   (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr haE) (pow_ne_zero _ hInum0)) haZ
  rw [p82 (Ideal.span_singleton_eq_bot.not.mpr ha5) (pow_ne_zero _ hIden0),p82 (Ideal.span_singleton_eq_bot.not.mpr haE) (pow_ne_zero _ hInum0),hbV ha5,hbV haE,one_mul,one_mul] at hmul
  change ClassGroup.mk0 ⟨Inum^(3^n),_⟩*(ClassGroup.mk0 ⟨Iden^(3^n),_⟩)⁻¹ = 1
  rw [← hmul,mul_inv_cancel]
 have hg7:∀ v:(ZMod m)ˣ,classGroupMap (actZ (autZ.symm v)) Cn=Cn^(cz ((v:ZMod m).val:ZMod D)*((v:ZMod m).val:ℤ)):=by
  intro v
  set ev:ℤ:=cz ((v:ZMod m).val:ZMod D)*((v:ZMod m).val:ℤ)
  obtain ⟨wv,hwv_ne,hv_α⟩:=hαZ_gal v
  have hv_α₁:(autZ.symm v) α₁=α₁^ev*(wv^3)^(3^n):=by
   dsimp only [α₁];rw [map_pow,hv_α,mul_pow,← zpow_natCast (αZ^ev) 3,← zpow_mul,mul_comm ev ((3:ℕ):ℤ),zpow_mul,zpow_natCast,← pow_mul,mul_comm (3^n) 3,pow_mul]
  obtain ⟨pw,qw,hqw_mem,hqw_div⟩:=IsFractionRing.div_surjective (A:=𝓞 Zn) (wv^3)
  have hcW:qw≠0:=nonZeroDivisors.ne_zero hqw_mem
  have hfU:pw≠0:=fun h=>pow_ne_zero 3 hwv_ne (by simp [← hqw_div,h])
  have hba:∀ {A B:Ideal (𝓞 Zn)},A≠0 → B≠0 → A^(3^n)=B^(3^n) → A=B:=fun {A B} hA hB heq=>ideal_eq_of_emult_toNat hA hB fun PJ hPJm=>𝓬                        
    (by positivity:0 < 3^n) (by
     have h:=congrArg (fun I=>(emultiplicity PJ I).toNat) heq
     rw [hbn PJ hPJm hA (3^n),hbn PJ hPJm hB (3^n)] at h
     exact h)
  set σv:=actZ (autZ.symm v)
  have hσc:∀ z:𝓞 Zn,(autZ.symm v) (algebraMap (𝓞 Zn) Zn z)=algebraMap (𝓞 Zn) Zn (σv z):=fun _ => rfl
  have hnz:∀ {z:𝓞 Zn},z≠0 → algebraMap (𝓞 Zn) Zn z≠0:=fun hz h=>hz (IsFractionRing.injective (𝓞 Zn) Zn (h.trans (map_zero _).symm))
  have hsb:σv bO≠0:=fun h=>haE (σv.injective (h.trans (map_zero _).symm))
  set k:ℕ:=ev.natAbs
  rcases le_or_gt 0 ev with hge | hlt
  ·have hev:ev=(k:ℤ):=(𝕡                    hge).symm
   rw [hev]
   exact p84 σv (by positivity) ha5 haE hfU hcW
    hInum0 hIden0 haZ hba k (s:=true) (by
     simp only [↓reduceIte]
     rw [hev,zpow_natCast,← hα₁_div,← hqw_div,map_div₀,hσc aO,hσc bO,div_pow,div_pow,div_mul_div_comm,div_eq_div_iff (hnz hsb)
       (mul_ne_zero (pow_ne_zero _ (hnz haE)) (pow_ne_zero _ (hnz hcW)))] at hv_α₁
     have h2:σv aO*(bO^k*qw^(3^n))=aO^k*pw^(3^n)*σv bO:=IsFractionRing.injective (𝓞 Zn) Zn (by simp only [map_mul,map_pow];exact hv_α₁)
     linear_combination h2)
  ·have hev:ev = -(k:ℤ):=by omega
   rw [hev]
   exact p84 σv (by positivity) ha5 haE hfU hcW
    hInum0 hIden0 haZ hba k (s:=false) (by
     simp only [ę                 ,↓reduceIte]
     rw [hev,zpow_neg,zpow_natCast,← hα₁_div,← hqw_div,map_div₀,hσc aO,hσc bO,div_pow,inv_div,div_pow,div_mul_div_comm,div_eq_div_iff (hnz hsb)
       (mul_ne_zero (pow_ne_zero _ (hnz ha5)) (pow_ne_zero _ (hnz hcW)))] at hv_α₁
     have h2:σv aO*(aO^k*qw^(3^n))=bO^k*pw^(3^n)*σv bO:=IsFractionRing.injective (𝓞 Zn) Zn (by simp only [map_mul,map_pow];exact hv_α₁)
     linear_combination h2)
 have hcm:c.Coprime m:=(hc.coprime_dvd_right (dvd_mul_left D 3)).mul_right
   ((hc.coprime_dvd_right (dvd_mul_right 3 D)).pow_right n)
 have hstick:=stickelberger_annihilates hfF Zn hcm Cn
 have hbW:Cn^(stickSum D cz c n)=1:=by
  rw [← hstick]
  let Sm:=(𝒜            m).filter (fun a=>a.Coprime m)
  have heach:∀ a:{x // x∈Sm},(classGroupMap (actZ (autZ.symm (𝒦                  a.1 (𝒰.mp                 a.2).2))⁻¹) Cn) ^
     ((c*a.1)/m) =
    Cn^((((c*a.1)/m:ℕ):ℤ)*cz a.1*(invMod a.1 (3^n):ℤ)):=by
   intro a
   have hac:a.1.Coprime m:=(𝒰.mp                 a.2).2
   set ua:(ZMod m)ˣ:=𝒦                  a.1 hac
   rw [← map_inv autZ.symm,hg7 ua⁻¹,← zpow_natCast,← zpow_mul]
   have hχ_inv:cz (((ua⁻¹ : (ZMod m)ˣ):ZMod m).val:ZMod D)=cz (a.1:ZMod D):=by
    have hmul1:(((ua⁻¹ : (ZMod m)ˣ):ZMod m).val:ZMod D)*(a.1:ZMod D)=1:=by
     have h1:((ua⁻¹ : (ZMod m)ˣ):ZMod m)*(ua:ZMod m)=1:=Units.inv_mul ua
     have h2:=congrArg (𝓿            (dvd_mul_right D (3^n)) (ZMod D)) h1
     simp only [ua,map_mul,map_one,𝔧                     ,map_natCast] at h2
     rwa [← 𝒯                     ((ua⁻¹ : (ZMod m)ˣ):ZMod m),map_natCast] at h2
    have hpr:cz (((ua⁻¹ : (ZMod m)ˣ):ZMod m).val:ZMod D)*cz (a.1:ZMod D)=1:=by
     rw [← hχ_mul,hmul1,hχ_one]
    have ha_u:IsUnit (a.1:ZMod D):=(𝒦                  a.1 (hac.coprime_dvd_right (dvd_mul_right D _))).isUnit
    rcases hχ_unit _ ha_u with h | h <;> (rw [h] at hpr ⊢;linarith)
   have hmod3n:((3^n:ℕ):ℤ)∣((((ua⁻¹ : (ZMod m)ˣ):ZMod m).val:ℤ) - (invMod a.1 (3^n):ℤ)):=by
    have:NeZero (3^n):=⟨by positivity⟩
    rw [← 𝓔                                ]
    have ha3n:a.1.Coprime (3^n):=hac.coprime_dvd_right (dvd_mul_left _ D)
    have h1:(a.1:ZMod (3^n))*((((ua⁻¹ : (ZMod m)ˣ):ZMod m).val:ℕ):ZMod (3^n))=1:=by
     have hm1:(ua:ZMod m)*((ua⁻¹ : (ZMod m)ˣ):ZMod m)=1:=Units.mul_inv ua
     have h2:=congrArg (𝓿            (dvd_mul_left (3^n) D) (ZMod (3^n))) hm1
     simp only [ua,map_mul,map_one,𝔧                     ,map_natCast] at h2
     rwa [← 𝒯                     ((ua⁻¹ : (ZMod m)ˣ):ZMod m),map_natCast] at h2
    have h2:(a.1:ZMod (3^n))*(invMod a.1 (3^n):ZMod (3^n))=1:=by
     rw [invMod,𝒯                    ,𝔃                       a.1 ha3n]
    have heq:((((ua⁻¹ : (ZMod m)ˣ):ZMod m).val:ℕ):ZMod (3^n))=(invMod a.1 (3^n):ZMod (3^n)):=(𝒦                  a.1 ha3n).isUnit.mul_left_cancel (h1.trans h2.symm)
    push_cast;rw [heq,sub_self]
   rw [hχ_inv]
   obtain ⟨q,hq⟩:=hmod3n
   have hexp:(cz (a.1:ZMod D)*(((ua⁻¹ : (ZMod m)ˣ):ZMod m).val:ℤ))*(((c*a.1)/m:ℕ):ℤ)=(((c*a.1)/m:ℕ):ℤ)*cz (a.1:ZMod D)*(invMod a.1 (3^n):ℤ)+((3^n:ℕ):ℤ)*(q*cz (a.1:ZMod D)*(((c*a.1)/m:ℕ):ℤ)):=by
    linear_combination cz (a.1:ZMod D)*(((c*a.1)/m:ℕ):ℤ)*hq
   rw [hexp,zpow_add,zpow_mul Cn ((3^n:ℕ):ℤ),zpow_natCast,hdJ,one_zpow,mul_one]
  symm
  refine (𝓒                 rfl fun a _ => heach a).trans ?_
  have hdb:∀ (T:Finset ℕ) (f:ℕ → ℤ),∏ a∈T,Cn^f a=Cn^(∑ a∈T,f a):=fun T f=>by
   induction T using 𝓛                   with
   | empty=>simp
   | insert x T hx ih=>rw [𝓉                  hx,𝓡                 hx,zpow_add,ih]
  rw [ċ                  Sm (fun x=>Cn^((((c*x)/m:ℕ):ℤ)*cz x*(invMod x (3^n):ℤ))),hdb];rfl
 set k:ℕ:=(stickSum D cz c n).natAbs
 have hgA:Cn^k=1:=by
  rcases 𝖔             (stickSum D cz c n) with h | h
  ·rw [← zpow_natCast,← h];exact hbW
  ·have:Cn^(-(k:ℤ))=1:=h▸hbW
   rw [zpow_neg,zpow_natCast,inv_eq_one] at this;exact this
 suffices hkdvd:3^(n-1)∣k by
  have:((3:ℤ)^(n-1))∣(k:ℤ):=by exact_mod_cast hkdvd
  exact hbg (Int.dvd_natAbs.mp this)
 have hbZ:ClassGroup.mk0 ⟨Inum^k,mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hInum0)⟩=ClassGroup.mk0 ⟨Iden^k,mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hIden0)⟩:=by
  dsimp only [Cn] at hgA
  rw [mul_pow,inv_pow,← map_pow,← map_pow] at hgA
  exact eq_of_mul_inv_eq_one hgA
 obtain ⟨y,x,hy0,hx0,hxy_id⟩:=ClassGroup.mk0_eq_mk0_iff.mp hbZ
 have hg6:Ideal.span {aO^k*y^(3^n)}=Ideal.span {bO^k*x^(3^n)}:=by
  have hkey:(Inum^k*Iden^k)^(3^n)*Ideal.span {aO^k*y^(3^n)}=(Inum^k*Iden^k)^(3^n)*Ideal.span {bO^k*x^(3^n)}:=by
   simp only [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_pow]
   calc _ = (Ideal.span {aO}*Iden^(3^n))^k *
           (Ideal.span {y}*Inum^k)^(3^n):=by ring
     _ = (Ideal.span {bO}*Inum^(3^n))^k *
           (Ideal.span {x}*Iden^k)^(3^n):=by
       have h1':(Ideal.span {aO}*Iden^(3^n))^k =
           (Ideal.span {bO}*Inum^(3^n))^k:=congrArg (· ^ k) haZ
       have h2':(Ideal.span {y}*Inum^k)^(3^n) =
           (Ideal.span {x}*Iden^k)^(3^n):=by
         exact congrArg (· ^ (3^n)) hxy_id
       rw [h1',h2']
     _ = _ := by ring
  exact mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero k hInum0) (pow_ne_zero k hIden0))) hkey
 obtain ⟨u,hu⟩:=Ideal.span_singleton_eq_span_singleton.mp hg6.symm
 have hα₁_u:α₁^k=(u:Zn)*(algebraMap (𝓞 Zn) Zn x/algebraMap (𝓞 Zn) Zn y)^(3^n):=by
  rw [← hα₁_div,div_pow,div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ (fun h=>hy0 ((IsFractionRing.injective (𝓞 Zn) Zn) (h.trans (map_zero _).symm)))),div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ (fun h=>haE ((IsFractionRing.injective (𝓞 Zn) Zn) (h.trans (map_zero _).symm))))]
  have huZ:algebraMap (𝓞 Zn) Zn (bO^k*x^(3^n))*(u:Zn)=algebraMap (𝓞 Zn) Zn (aO^k*y^(3^n)):=by exact_mod_cast hu
  push_cast at huZ ⊢;linear_combination huZ.symm
 exact p80 hD h3D cz hχ_neg1 hc hχc hn2 Zn αZ hαZ_ne hαZ_order hαZ_gal
  k u x y hx0 hy0 hα₁_u
private def p86 {Z F:Type*} [Field Z] [Field F] [Algebra ℚ Z] [Algebra ℚ F]
  [Algebra Z F] [IsScalarTower ℚ Z F] [Normal ℚ Z]
  (g:Gal(F/ℚ)) (σ:Gal(F/Z)):Gal(F/Z) :=
 {
  (g*σ.restrictScalars ℚ*g⁻¹).toRingEquiv with
  commutes':=fun z=>by
   change g (σ (g⁻¹ (algebraMap Z F z)))=algebraMap Z F z
   let su:Gal(Z/ℚ):=AlgEquiv.restrictNormalHom Z g
   have h1:g⁻¹ (algebraMap Z F z)=algebraMap Z F (su⁻¹ z):=by
    have h:=AlgEquiv.restrictNormal_commutes g⁻¹ Z z
    change algebraMap Z F (AlgEquiv.restrictNormalHom Z g⁻¹ z) = _ at h
    rw [map_inv] at h;exact h.symm
   have h2:g (algebraMap Z F (su⁻¹ z))=algebraMap Z F (su (su⁻¹ z)):=(AlgEquiv.restrictNormal_commutes g Z (su⁻¹ z)).symm
   rw [h1,σ.commutes,h2,show su (su⁻¹ z)=z by simp] }
private lemma p87 {Z F:Type*} [Field Z] [Field F] [Algebra ℚ Z] [Algebra ℚ F]
  [Algebra Z F] [IsScalarTower ℚ Z F] [Normal ℚ Z]
  (gu:Gal(F/ℚ)) (σ:Gal(F/Z)){β zF:F} (hbS:zF≠0)
  (hσβ:σ β=zF*β) (a:ℕ) (hcR:gu zF=zF^a) (hfix:σ (zF^a)=zF^a)
  {s:ℤ} (hconj:(s=1∧p86 gu σ=σ)∨(s = -1∧p86 gu σ=σ⁻¹)) :
  σ (gu β)=zF^(s*(a:ℤ))*gu β:=by
 have hcan:gu⁻¹ (gu β)=β:=by change (gu⁻¹ * gu) β=β;simp
 rcases hconj with ⟨rfl,hc⟩ | ⟨rfl,hc⟩
 ·have happ:gu (σ (gu⁻¹ (gu β)))=σ (gu β):=AlgEquiv.congr_fun hc (gu β)
  rw [hcan,hσβ,map_mul,hcR] at happ
  rw [← happ,one_mul,zpow_natCast]
 ·have happ:gu (σ (gu⁻¹ (gu β)))=σ⁻¹ (gu β):=AlgEquiv.congr_fun hc (gu β)
  rw [hcan,hσβ,map_mul,hcR] at happ
  have happ2:=congrArg σ happ
  rw [show σ (σ⁻¹ (gu β))=gu β by change (σ*σ⁻¹) (gu β)=gu β;simp,map_mul,hfix] at happ2
  rw [neg_one_mul,zpow_neg,zpow_natCast]
  symm;conv_lhs=>rw [← happ2]
  rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero a hbS),one_mul]
private lemma p88 {Zn Fn:Type*} [Field Zn] [Field Fn] [Algebra Zn Fn]
  (σ:Gal(Fn/Zn)){N:ℕ} [NeZero N] (hord:orderOf σ=N)
  {ζ:Fn} (hζ0:ζ≠0) (hζN:ζ^N=1) (hσζ:σ ζ=ζ) :
  ∃ β:Fn,β≠0∧σ β=ζ*β:=by
 have hli:LinearIndependent Fn (fun i:Fin N=>(fun x:Fn=>(σ^i.1) x)):=LinearIndependent.comp (linearIndependent_monoidHom Fn Fn)
   (fun i:Fin N=>(σ^i.1:Gal(Fn/Zn)).toMonoidHom)
   (fun i j hij=>Fin.ext (pow_injOn_Iio_orderOf (hord▸i.2) (hord▸j.2)
    (AlgEquiv.ext fun x=>DFunLike.congr_fun hij x)))
 have hex:∃ x:Fn,∑ i:Fin N,(ζ⁻¹ ^ i.1)*(σ^i.1) x≠0:=by
  by_contra hall;push Not at hall
  have h0:=(Fintype.linearIndependent_iff.mp hli) (fun i=>ζ⁻¹ ^ i.1)
   (funext fun x=>(Finset.sum_apply _ _ _).trans (hall x)) ⟨0,NeZero.pos N⟩
  simp at h0
 obtain ⟨x,hx⟩:=hex
 refine ⟨∑ j∈𝒜            N,ζ⁻¹ ^ j*(σ^j) x,by rwa [← Fin.sum_univ_eq_sum_range],?_⟩
 rw [map_sum,𝒪             ,show (∑ j∈𝒜            N,σ (ζ⁻¹ ^ j*(σ^j) x))=∑ j∈𝒜            N,ζ*(ζ⁻¹ ^ (j+1)*(σ^(j+1)) x) from 𝒥                rfl fun j _ => by
    rw [map_mul,map_pow,map_inv₀,hσζ,pow_succ',pow_succ',← mul_assoc,← mul_assoc,mul_inv_cancel₀ hζ0,one_mul];rfl]
 have h12:=(𝓘                      (fun j=>ζ*(ζ⁻¹ ^ j*(σ^j) x)) N).symm.trans
  (𝓣                     (fun j=>ζ*(ζ⁻¹ ^ j*(σ^j) x)) N)
 rw [show ζ*(ζ⁻¹ ^ N*(σ^N) x)=ζ*(ζ⁻¹ ^ 0*(σ^0) x) by
  rw [inv_pow,hζN,inv_one,← hord,pow_orderOf_eq_one];simp] at h12
 exact add_right_cancel h12
theorem no_dihedral_three_tower
  (E:IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E] [IsGalois ℚ E]
  {D:ℕ} (hD:5 ≤ D) (hD3:¬ (3∣D))
  (cz:ZMod D → ℤ)
  (hbL:∃ χ:DirichletCharacter ℂ D,χ.IsPrimitive∧χ≠1∧χ (-1)=1∧∀ x:ZMod D,χ x=(cz x:ℂ))
  (tE:Gal(E/ℚ))
  (hbQ:∀ n:ℕ,2 ≤ n → ∃ (Zn:IntermediateField ℚ (AlgebraicClosure ℚ)),∃ (_ : FiniteDimensional ℚ Zn) (_ : IsCyclotomicExtension {D*3^n} ℚ Zn)
    (hEZ:E ≤ Zn),
   let _ : NeZero (D*3^n):=⟨mul_ne_zero (by omega) (by positivity)⟩
   ∀ (u:(ZMod (D*3^n))ˣ),
    let σu:Gal(Zn/ℚ):=(IsCyclotomicExtension.autEquivPow Zn
     (𝒢                                     (by positivity))).symm u
    (cz ((u:ZMod (D*3^n)).val:ZMod D)=1 → ∀ x:E,(σu ⟨x.1,hEZ x.2⟩).1=x.1) ∧
    (cz ((u:ZMod (D*3^n)).val:ZMod D) = -1 → ∀ x:E,(σu ⟨x.1,hEZ x.2⟩).1=(tE x).1))
  (M:ℕ → IntermediateField ℚ (AlgebraicClosure ℚ))
  (ha7:∀ k,FiniteDimensional ℚ (M k))
  (h7:∀ k,IsGalois ℚ (M k))
  (hEM:∀ k,E ≤ M k)
  (haj:∀ k,M k ≤ M (k+1))
  (haf:∀ k,Nonempty
   ((@AlgEquiv E (M k) (M k) _ _ _ (IntermediateField.inclusion (hEM k)).toAlgebra
     (IntermediateField.inclusion (hEM k)).toAlgebra) ≃*
    Multiplicative (ZMod (3^k))))
  (hbC:∀ (k:ℕ) (g h:Gal(M k/ℚ)),(∀ x:E,(g ⟨x.1,hEM k x.2⟩).1=(tE x).1) → (∀ x:E,(h ⟨x.1,hEM k x.2⟩).1=x.1) → g*h*g⁻¹ = h⁻¹) :
  False:=by
 classical
 have:NeZero D:=⟨by omega⟩
 have h3D:(3:ℕ).Coprime D:=𝒵.coprime_iff_not_dvd.mpr               hD3
 obtain ⟨χ,hprim,hne,heven,hcz⟩:=hbL
 have hχ_mul:∀ x y:ZMod D,cz (x*y)=cz x*cz y:=fun x y=>by
  have:((cz (x*y):ℤ):ℂ)=((cz x*cz y:ℤ):ℂ):=by
   push_cast;rw [← hcz,← hcz,← hcz,map_mul]
  exact_mod_cast this
 have hχ_one:cz 1=1:=by
  have:((cz 1:ℤ):ℂ)=1:=by rw [← hcz,map_one]
  exact_mod_cast this
 have hχ_neg1:cz (-1)=1:=by
  have:((cz (-1):ℤ):ℂ)=1:=by rw [← hcz,heven]
  exact_mod_cast this
 have hχ_unit:∀ x:ZMod D,IsUnit x → cz x=1∨cz x = -1:=by
  rintro _ ⟨u,rfl⟩
  have h1 : ‖χ u‖ ^ 𝓭            (ZMod D)ˣ=1:=by
   rw [← norm_pow,← map_pow,← Units.val_pow_eq_pow_val,pow_card_eq_one,Units.val_one,map_one,norm_one]
  have h2 : ‖(cz u:ℂ)‖ = 1:=by
   rw [← hcz]
   exact (pow_left_inj₀ (norm_nonneg _) zero_le_one 𝕃.ne'               ).mp (by rw [one_pow];exact h1)
  rw [Complex.norm_intCast] at h2
  have ha : |cz u| = 1:=by exact_mod_cast h2
  rcases abs_cases (cz u) with ⟨h,_⟩ | ⟨h,_⟩
  ·left;rw [h] at ha;exact ha
  ·right;rw [h] at ha;linarith
 obtain ⟨c,hc,hχc⟩:∃ c:ℕ,c.Coprime (3*D)∧cz c = -1:=by
  obtain ⟨u,hu⟩:∃ u:(ZMod D)ˣ,cz u = -1:=by
   by_contra hall;push Not at hall
   apply hne;refine MulChar.ext' fun x => ?_
   by_cases hx:IsUnit x
   ·rcases hx with ⟨u,rfl⟩
    have h1:cz (u:ZMod D)=1:=(hχ_unit (u:ZMod D) u.isUnit).resolve_right (hall u)
    rw [hcz,h1,Ą           ];exact (MulChar.one_apply u.isUnit).symm
   ·rw [MulChar.map_nonunit χ hx,MulChar.map_nonunit (1:DirichletCharacter ℂ D) hx]
  have _ : NeZero D:=⟨by omega⟩
  obtain ⟨v,-,hcast⟩:=p71 h3D 1 u
  have _ : NeZero (3*D):=⟨by omega⟩
  exact ⟨(v:ZMod (3*D)).val,𝓜                         v,by rw [hcast,hu]⟩
 obtain ⟨n,hn2,hbg⟩:=exists_not_dvd_stickSum D hD hD3 cz ⟨χ,hprim,hne,heven,hcz⟩ c hc hχc
 apply hbg
 have hbp:∀ k,@IsGalois E _ (M k) _ (IntermediateField.inclusion (hEM k)).toAlgebra:=by
  intro k
  have _ := h7 k
  let _ : Algebra E (M k):=(IntermediateField.inclusion (hEM k)).toAlgebra
  have:IsScalarTower ℚ E (M k):=IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact IsGalois.tower_top_of_isGalois ℚ E (M k)
 obtain ⟨Zn,hZn_fin,hZn_cyc,hEZ,hcd⟩:=hbQ n hn2
 set m:ℕ:=D*3^n
 have hE:0 < m:=mul_pos (by omega) (by positivity)
 have hfF:2 ≤ m:=by
  have:1 ≤ 3^n:=𝓐              n 3 (by norm_num)
  dsimp [m];nlinarith
 have:NeZero m:=⟨hE.ne'⟩
 have hD3n:D.Coprime (3^n):=h3D.symm.pow_right n
 have _ : NumberField E:={}
 have _ : NumberField Zn:={}
 have _ : IsGalois ℚ Zn:=IsCyclotomicExtension.isGalois {m} ℚ Zn
 set Mn:=M n
 have _ : FiniteDimensional ℚ Mn:=ha7 n
 have _ : NumberField Mn:={}
 have _ : IsGalois ℚ Mn:=h7 n
 let Fn:IntermediateField ℚ (AlgebraicClosure ℚ):=(Mn⊔Zn:IntermediateField ℚ _)
 have _ : FiniteDimensional ℚ Fn:=IntermediateField.finiteDimensional_sup Mn Zn
 have _ : NumberField Fn:={}
 have _ : IsGalois ℚ Fn:=by
  let fam:Bool → IntermediateField ℚ (AlgebraicClosure ℚ):=fun b=>if b then Mn else Zn
  have hfam:∀ b,Normal ℚ (fam b):=fun b=>by cases b <;> dsimp [fam] <;> infer_instance
  have hsup:Fn = ⨆ b,fam b:=le_antisymm
   (sup_le (le_iSup fam true) (le_iSup fam false))
   (iSup_le fun b=>by cases b <;> dsimp [fam] <;> [exact le_sup_right;exact le_sup_left])
  have:Normal ℚ Fn:=hsup▸IntermediateField.normal_iSup (h:=hfam) ℚ _ fam
  exact {}
 let _ : Algebra E Mn:=(IntermediateField.inclusion (hEM n)).toAlgebra
 have:IsScalarTower ℚ E Mn:=IsScalarTower.of_algebraMap_eq fun _ => rfl
 have _ : IsGalois E Mn:=hbp n
 let _ : Algebra Zn Fn:=(IntermediateField.inclusion (le_sup_right:Zn ≤ Fn)).toAlgebra
 have:IsScalarTower ℚ Zn Fn:=IsScalarTower.of_algebraMap_eq fun _ => rfl
 have _ : IsGalois Zn Fn:=IsGalois.tower_top_of_isGalois ℚ Zn Fn
 let _ : Algebra Mn Fn:=(IntermediateField.inclusion (le_sup_left:Mn ≤ Fn)).toAlgebra
 have:IsScalarTower ℚ Mn Fn:=IsScalarTower.of_algebraMap_eq fun _ => rfl
 let _ : Algebra E Fn:=(IntermediateField.inclusion ((hEM n).trans le_sup_left)).toAlgebra
 have:IsScalarTower E Mn Fn:=IsScalarTower.of_algebraMap_eq fun _ => rfl
 let ho:=𝒢                                     (n:=m) hE
 let autZ:=IsCyclotomicExtension.autEquivPow Zn ho
 let actZ:Gal(Zn/ℚ) → (𝓞 Zn ≃+* 𝓞 Zn):=fun g=>RingOfIntegers.mapRingEquiv g.toRingEquiv
 set zm:Zn:=IsCyclotomicExtension.zeta m ℚ Zn
 have hzm:IsPrimitiveRoot zm m:=IsCyclotomicExtension.zeta_spec m ℚ Zn
 set z3n:Zn:=zm^D
 have hz3n:IsPrimitiveRoot z3n (3^n):=hzm.pow hE rfl
 let resMQ:Gal(Fn/ℚ) →* Gal(Mn/ℚ):=AlgEquiv.restrictNormalHom Mn
 let resZQ:Gal(Fn/ℚ) →* Gal(Zn/ℚ):=AlgEquiv.restrictNormalHom Zn
 have hbj:𝒾                   resZQ:=AlgEquiv.restrictNormalHom_surjective Fn
 let resM:Gal(Fn/Zn) →* Gal(Mn/E):={
   toFun:=fun g =>
    {
     (resMQ (g.restrictScalars ℚ)).toRingEquiv with
     commutes':=fun x=>by
      apply Subtype.ext
      have h1:((resMQ (g.restrictScalars ℚ) ⟨x.1,hEM n x.2⟩):AlgebraicClosure ℚ)=(g ⟨x.1,(le_sup_right:Zn ≤ Fn) (hEZ x.2)⟩:AlgebraicClosure ℚ):=by
       have:=AlgEquiv.restrictNormal_commutes (g.restrictScalars ℚ) Mn ⟨x.1,hEM n x.2⟩
       exact congrArg Subtype.val this
      have h2:=g.commutes ⟨x.1,hEZ x.2⟩
      exact h1.trans (congrArg Subtype.val h2) }
   map_one':=by
    ext y;change (resMQ 1 y).1=y.1;rw [map_one];rfl
   map_mul':=fun g₁ g₂=>by
    ext y
    have:resMQ ((g₁*g₂).restrictScalars ℚ)=resMQ (g₁.restrictScalars ℚ)*resMQ (g₂.restrictScalars ℚ):=by
     rw [← map_mul];rfl
    exact congrArg Subtype.val (AlgEquiv.congr_fun this y) }
 have hav:𝒹                  resM:=by
  rw [← MonoidHom.ker_eq_bot_iff,Subgroup.eq_bot_iff_forall]
  intro g hg
  let fixF:IntermediateField ℚ Fn:={
    carrier:={w | g w=w}
    add_mem':=fun ha hb=>by change g (_ + _) = _;rw [map_add,ha,hb]
    mul_mem':=fun ha hb=>by change g (_ * _) = _;rw [map_mul,ha,hb]
    zero_mem':=map_zero g
    one_mem':=map_one g
    inv_mem':=fun {a} ha=>by change g a⁻¹ = a⁻¹;rw [map_inv₀];exact congrArg Inv.inv ha
    algebraMap_mem':=fun q=>(g.restrictScalars ℚ).commutes q }
  let fixQ:IntermediateField ℚ (AlgebraicClosure ℚ):=fixF.map Fn.val
  have hhC:Mn ≤ fixQ:=fun x hx=>by
   refine ⟨⟨x,(le_sup_left:Mn ≤ Fn) hx⟩,?_,rfl⟩
   change (g ⟨x,(le_sup_left:Mn ≤ Fn) hx⟩)=⟨x,(le_sup_left:Mn ≤ Fn) hx⟩
   apply Subtype.ext
   have h1:(g ⟨x,(le_sup_left:Mn ≤ Fn) hx⟩).1=(resM g ⟨x,hx⟩).1 :=
    congrArg Subtype.val (AlgEquiv.restrictNormal_commutes (g.restrictScalars ℚ) Mn ⟨x,hx⟩).symm
   have h2:(resM g ⟨x,hx⟩).1=x:=congrArg Subtype.val (show resM g ⟨x,hx⟩=⟨x,hx⟩ by rw [hg];rfl)
   exact h1.trans h2
  have hie:Zn ≤ fixQ:=fun x hx=>⟨⟨x,(le_sup_right:Zn ≤ Fn) hx⟩,g.commutes ⟨x,hx⟩,rfl⟩
  have hhP:Fn ≤ fixQ:=sup_le hhC hie
  ext w
  obtain ⟨w',hw',hval⟩:=hhP w.2
  have:w'=w:=Subtype.ext hval
  exact congrArg Subtype.val (this▸hw':g w=w)
 have hdi:𝒾                   resM:=by
  have hcm:c.Coprime m:=(hc.coprime_dvd_right (dvd_mul_left D 3)).mul_right
    ((hc.coprime_dvd_right (dvd_mul_right 3 D)).pow_right n)
  let uc:(ZMod m)ˣ:=𝒦                  c hcm
  obtain ⟨gc,hgc⟩:=hbj (autZ.symm uc)
  have hgc_E:∀ x:E,(resMQ gc ⟨x.1,hEM n x.2⟩).1=(tE x).1:=by
   intro x
   have h1:=congrArg Subtype.val
    (AlgEquiv.restrictNormal_commutes gc Mn ⟨x.1,hEM n x.2⟩)
   have h2:=congrArg Subtype.val
    (AlgEquiv.restrictNormal_commutes gc Zn ⟨x.1,hEZ x.2⟩)
   have hχuc:cz ((uc:ZMod m).val:ZMod D) = -1:=by
    have hd:((uc:ZMod m).val:ZMod D)=(c:ZMod D):=by
     rw [show (uc:ZMod m).val=c % m from 𝒷                (n:=m) c]
     symm;conv_lhs=>rw [← 𝒶               c m]
     push_cast
     rw [(𝓈                        m D).mpr (dvd_mul_right D _),zero_mul,add_zero]
    rw [hd,hχc]
   change ((algebraMap Zn Fn) (resZQ gc _)).1 = _ at h2;rw [hgc] at h2
   exact h1.trans (h2.symm.trans ((hcd uc).2 hχuc x))
  obtain ⟨en⟩:=haf n
  have heP:𝓠        Gal(Mn/E)=3^n:=by
   rw [𝓋              en.toEquiv,𝓋              Multiplicative.toAdd,𝓸            ]
  intro k
  set half:ℕ:=(3^n+1)/2
  have hhalf:2*half=3^n+1:=𝓃                   (by
    have:Odd (3^n):=Odd.pow (by decide)
    obtain ⟨t,ht⟩:=this;exact ⟨t+1,by omega⟩)
  let h:Gal(Mn/E):=(k^half)⁻¹
  have hsq:h⁻¹ ^ 2=k:=by
   dsimp only [h];rw [inv_inv,← pow_mul,mul_comm half 2,hhalf,pow_succ,← heP,𝒻                       ,pow_card_eq_one,one_mul]
  let hQ:Gal(Mn/ℚ):=h.restrictScalars ℚ
  obtain ⟨hf,hhf⟩:=(AlgEquiv.restrictNormalHom_surjective Fn:𝒾                   resMQ) hQ
  let gfQ:Gal(Fn/ℚ):=gc*hf*gc⁻¹ * hf⁻¹
  have hgf_Z:resZQ gfQ=1:=by
   simp only [gfQ,map_mul,map_inv]
   apply autZ.injective
   simp only [map_mul,map_inv,map_one]
   have:autZ (resZQ gc)*autZ (resZQ hf)=autZ (resZQ hf)*autZ (resZQ gc):=mul_comm _ _
   rw [this];group
  let gf:Gal(Fn/Zn):={
    gfQ.toRingEquiv with
    commutes':=fun z=>by
     have h1:=AlgEquiv.restrictNormal_commutes gfQ Zn z
     change (algebraMap Zn Fn) (resZQ gfQ z) = _ at h1;rw [hgf_Z] at h1;exact h1.symm }
  refine ⟨gf,?_⟩
  have hdih:=hbC n (resMQ gc) hQ hgc_E (fun x=>congrArg Subtype.val (h.commutes x))
  have hdS:resMQ gfQ=(h⁻¹ ^ 2).restrictScalars ℚ:=by
   change resMQ (gc*hf*gc⁻¹ * hf⁻¹) = _
   rw [map_mul,map_mul,map_mul,map_inv,map_inv,hhf,hdih,sq];rfl
  rw [hsq] at hdS
  ext y;exact congrArg Subtype.val (AlgEquiv.congr_fun hdS y)
 let eFZ:Gal(Fn/Zn) ≃* Multiplicative (ZMod (3^n)):=(MulEquiv.ofBijective resM ⟨hav,hdi⟩).trans (haf n).some
 let σ:Gal(Fn/Zn):=eFZ.symm (Multiplicative.ofAdd (1:ZMod (3^n)))
 have hσ_pow_eq:∀ g:Gal(Fn/Zn),∃ k < 3^n,σ^k=g:=by
  intro g
  have:NeZero (3^n):=⟨by positivity⟩
  set k:=(Multiplicative.toAdd (eFZ g)).val
  refine ⟨k,𝓪           _,eFZ.injective ?_⟩
  rw [map_pow,show eFZ σ=Multiplicative.ofAdd 1 from eFZ.apply_symm_apply _]
  apply Multiplicative.toAdd.injective
  change k•(1:ZMod (3^n))=Multiplicative.toAdd (eFZ g)
  simp [k]
 have hσ_ord:orderOf σ=3^n:=by
  have:NeZero (3^n):=⟨by positivity⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by positivity)
   (eFZ.injective (by
    rw [map_pow,eFZ.apply_symm_apply,map_one eFZ,← ofAdd_nsmul,nsmul_eq_mul,mul_one,𝕫                ];rfl))
   (fun q hq hqd=>by
    have hq3:q=3:=(𝖌                          hq 𝒵              ).mp
     (hq.dvd_of_dvd_pow hqd)
    subst hq3
    have hdiv:3^n/3=3^(n-1):=by
     conv_lhs=>rw [show n=(n-1)+1 by omega,pow_succ,Nat.mul_div_cancel _ (by norm_num)]
    rw [hdiv];intro h1
    have h2:=congrArg (fun g=>Multiplicative.toAdd (eFZ g)) h1
    rw [map_pow,eFZ.apply_symm_apply] at h2
    have h3:((3^(n-1):ℕ):ZMod (3^n))=0:=by simpa using h2
    have hd:=(𝓈                        _ _).mp h3
    exact absurd (𝓌             (by positivity) hd)
     (not_le_of_gt (𝔗                    (by norm_num) (by omega))))
 set zF:Fn:=algebraMap Zn Fn z3n
 have hbS:zF≠0:=(map_ne_zero (algebraMap Zn Fn)).mpr (hz3n.ne_zero (by positivity))
 have hep:zF^(3^n)=1:=by rw [← map_pow,hz3n.pow_eq_one,map_one]
 obtain ⟨β,hβ_ne,hσβ⟩:∃ β:Fn,β≠0∧σ β=zF*β :=
  have:NeZero (3^n):=⟨by positivity⟩
  p88 σ hσ_ord hbS hep (σ.commutes z3n)
 have hσβ_zpow:∀ e:ℤ,σ (β^e)=zF^e*β^e:=fun e=>by
  rw [map_zpow₀,hσβ,mul_zpow]
 have hdesc:∀ w:Fn,σ w=w → ∃ z:Zn,algebraMap Zn Fn z=w:=by
  intro w hw
  have hfix:w∈IntermediateField.fixedField (⊤ : Subgroup Gal(Fn/Zn)):=fun ⟨g,_⟩=>by
   obtain ⟨k,-,rfl⟩:=hσ_pow_eq g
   have hpk:∀ m:ℕ,(σ^m) w=w:=fun m=>by
    induction m with
    | zero=>rfl
    | succ m ih=>rw [pow_succ',AlgEquiv.mul_apply,ih,hw]
   exact hpk k
  rw [IsGalois.fixedField_top,IntermediateField.mem_bot] at hfix
  exact hfix
 obtain ⟨αZ,hαZ⟩:=hdesc (β^(3^n)) (by
  rw [map_pow,hσβ,mul_pow,hep,one_mul])
 have hαZ_ne:αZ≠0:=fun h0=>pow_ne_zero (3^n) hβ_ne (by rw [← hαZ,h0,map_zero])
 have hαZ_order:∀ (t:ℤ) (y:Zn),y≠0 → αZ^t=y^(3^n) → ((3^n:ℕ):ℤ)∣t:=by
  intro t y hy heq
  have hyF:algebraMap Zn Fn y≠0:=(map_ne_zero _).mpr hy
  set μ:Fn:=β^t/algebraMap Zn Fn y
  have hμ_pow:μ^(3^n)=1:=by
   dsimp only [μ]
   rw [div_pow,← zpow_natCast (β^t),← zpow_mul,mul_comm t,zpow_mul,zpow_natCast,← hαZ,← map_zpow₀,heq,map_pow,div_self (pow_ne_zero _ hyF)]
  have hcO:IsPrimitiveRoot zF (3^n):=hz3n.map_of_injective (algebraMap Zn Fn).injective
  obtain ⟨r,-,hr⟩:=hcO.eq_pow_of_pow_eq_one hμ_pow
  have hσμ_fix:σ μ=μ:=by
   rw [← hr];dsimp only [zF];rw [← map_pow];exact σ.commutes (z3n^r)
  have hσμ_act:σ μ=zF^t*μ:=by
   dsimp only [μ];rw [map_div₀,hσβ_zpow,σ.commutes,mul_div_assoc]
  have hμ_ne:μ≠0:=div_ne_zero (zpow_ne_zero t hβ_ne) hyF
  have hζt:zF^t=1:=mul_right_cancel₀ hμ_ne (by rw [← hσμ_act,hσμ_fix,one_mul])
  exact hcO.zpow_eq_one_iff_dvd t |>.mp hζt
 have hαZ_gal:∀ u:(ZMod m)ˣ,
   let eu:ℤ:=cz ((u:ZMod m).val:ZMod D)*((u:ZMod m).val:ℤ)
   ∃ wu:Zn,wu≠0∧(autZ.symm u) αZ=αZ^eu*wu^(3^n):=by
  intro u eu
  set σu:=autZ.symm u
  set a:=(u:ZMod m).val
  have haD:IsUnit (a:ZMod D):=by
   have hcop:=(𝓜                         u).coprime_dvd_right (dvd_mul_right D (3^n))
   exact (𝒦                  a hcop).isUnit
  have hσu_z3n:σu z3n=z3n^a:=by
   dsimp only [z3n];rw [map_pow]
   have h1:σu zm=zm^a:=autEquivPow_symm_zeta Zn ho u
   rw [h1,← pow_mul,mul_comm a D,pow_mul]
  obtain ⟨gu,hgu⟩:=hbj σu
  have hcR:gu zF=zF^a:=by
   have h1:=AlgEquiv.restrictNormal_commutes gu Zn z3n
   change (algebraMap Zn Fn) (resZQ gu z3n) = _ at h1
   rw [hgu,hσu_z3n,map_pow] at h1;exact h1.symm
  let conjσ:Gal(Fn/Zn):=p86 gu σ
  obtain ⟨en⟩:=haf n
  have habMn:∀ x y:Gal(Mn/E),x*y=y*x:=fun x y=>en.injective (by rw [map_mul,map_mul,mul_comm])
  have hσ_guβ:σ (gu β)=zF^eu*gu β:=p87 gu σ hbS hσβ a hcR (σ.commutes (z3n^a)) (by
    rcases hχ_unit (a:ZMod D) haD with h1 | hm1
    ·refine Or.inl ⟨h1,hav ?_⟩
     have hgd:∀ x:E,(resMQ gu ⟨x.1,hEM n x.2⟩).1=x.1:=fun x=>by
      have c1:=congrArg Subtype.val (AlgEquiv.restrictNormal_commutes gu Mn ⟨x.1,hEM n x.2⟩)
      have c2:=congrArg Subtype.val (AlgEquiv.restrictNormal_commutes gu Zn ⟨x.1,hEZ x.2⟩)
      change ((algebraMap Zn Fn) (resZQ gu _)).1 = _ at c2;rw [hgu] at c2
      exact c1.trans (c2.symm.trans ((hcd u).1 h1 x))
     let guM:Gal(Mn/E):={ (resMQ gu).toRingEquiv with commutes':=fun x=>Subtype.ext (hgd x) }
     have hmul:resM conjσ=guM*resM σ*guM⁻¹ := by
      ext w;exact congrArg Subtype.val (AlgEquiv.congr_fun
       (show resMQ (gu*σ.restrictScalars ℚ*gu⁻¹)=resMQ gu*resMQ (σ.restrictScalars ℚ)*(resMQ gu)⁻¹ by simp [map_mul,map_inv]) w)
     rw [hmul,habMn guM (resM σ),mul_inv_cancel_right]
    ·refine Or.inr ⟨hm1,hav ?_⟩
     have hgd:∀ x:E,(resMQ gu ⟨x.1,hEM n x.2⟩).1=(tE x).1:=fun x=>by
      have c1:=congrArg Subtype.val (AlgEquiv.restrictNormal_commutes gu Mn ⟨x.1,hEM n x.2⟩)
      have c2:=congrArg Subtype.val (AlgEquiv.restrictNormal_commutes gu Zn ⟨x.1,hEZ x.2⟩)
      change ((algebraMap Zn Fn) (resZQ gu _)).1 = _ at c2;rw [hgu] at c2
      exact c1.trans (c2.symm.trans ((hcd u).2 hm1 x))
     have hdih:=hbC n (resMQ gu) (resMQ (σ.restrictScalars ℚ)) hgd
      (fun x=>congrArg Subtype.val ((resM σ).commutes x))
     ext w
     have hL:(resM conjσ w).1=(resMQ (gu*σ.restrictScalars ℚ*gu⁻¹) w).1:=rfl
     have hR:(resM σ⁻¹ w).1=((resMQ (σ.restrictScalars ℚ))⁻¹ w).1 :=
      congrArg (fun f:Gal(Mn/ℚ)=>(f w).1) (map_inv resMQ (σ.restrictScalars ℚ))
     rw [hL,hR,map_mul,map_mul,map_inv,hdih])
  obtain ⟨wu,hwu⟩:=hdesc (gu β/β^eu) (by
   rw [map_div₀,hσ_guβ,hσβ_zpow,mul_div_mul_left _ _ (zpow_ne_zero eu hbS)])
  have hhZ:wu≠0:=fun h0=>div_ne_zero ((map_ne_zero gu).mpr hβ_ne) (zpow_ne_zero eu hβ_ne)
    (by rw [← hwu,h0,map_zero])
  refine ⟨wu,hhZ,(algebraMap Zn Fn).injective ?_⟩
  have hgu_α:algebraMap Zn Fn (σu αZ)=(gu β)^(3^n):=by
   have h1:=(AlgEquiv.restrictNormal_commutes gu Zn αZ).symm
   change gu _ = (algebraMap Zn Fn) (resZQ gu αZ) at h1
   rw [hgu] at h1;rw [← h1,hαZ,map_pow]
  have hgX:(β^(3^n))^eu=(β^eu)^(3^n):=by
   rw [← zpow_natCast β (3^n),← zpow_mul,mul_comm _ eu,zpow_mul,zpow_natCast]
  rw [hgu_α,map_mul,map_zpow₀,map_pow,hwu,div_pow,hαZ,hgX,mul_div_cancel₀ _ (pow_ne_zero _ (zpow_ne_zero eu hβ_ne))]
 exact False.elim (p85 hD h3D cz hχ_mul hχ_one hχ_neg1 hχ_unit hc hχc hn2
  hbg Zn αZ hαZ_ne hαZ_order hαZ_gal fun PJ hPJm {a b} ha hb hab=>p79 E hD h3D cz hχ_one M ha7 h7 hEM haj
    hbp haf hn2 Zn hEZ αZ hαZ_ne β hβ_ne hαZ hαZ_gal PJ hPJm ha hb hab)
lemma exists_fundamental_even_quad_char {d:ℕ} (hd:2 ≤ d) (hsq:Squarefree d)
  (hd3:¬ (3∣d)) :
  ∃ (D:ℕ) (cz:ZMod D → ℤ),5 ≤ D∧¬ (3∣D)∧(D=d∨D=4*d)∧∃ χ:DirichletCharacter ℂ D,χ.IsPrimitive∧χ≠1∧χ (-1)=1∧∀ x:ZMod D,χ x=(cz x:ℂ):=by
 classical
 have hdh:∀ {q:ℕ},q.Prime → q≠2 → ∃ u:(ZMod q)ˣ,jacobiSym ((u:ZMod q).val:ℤ) q = -1:=by
  intro q hq hq2
  have:Fact q.Prime:=⟨hq⟩
  obtain ⟨a,ha⟩:=FiniteField.exists_nonsquare (F:=ZMod q) (by rw [ZMod.ringChar_zmod_n];exact hq2)
  have ha0:a≠0:=fun h0=>ha (h0▸IsSquare.zero)
  refine ⟨Units.mk0 a ha0,?_⟩
  change jacobiSym (a.val:ℤ) q = -1
  rw [jacobiSym.mod_left,Int.emod_eq_of_lt (𝔏               _) (by exact_mod_cast 𝓪           a),← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_neg_one_iff]
  simpa [𝒯                    ] using ha
 have hbX:∀ {k q:ℕ},Squarefree k → q.Prime → q∣k → q.Coprime (k/q):=by
  intro k q hks hq hqk
  refine hq.coprime_iff_not_dvd.mpr fun hd => ?_
  have hq2:q*q∣k:=by
   obtain ⟨t,ht⟩:=hd
   have:=(𝓃                   hqk).symm
   exact ⟨t,by rw [this,ht];ring⟩
  exact hq.not_isUnit (hks q hq2)
 have hcQ:∀ (D:ℕ) [NeZero D] (cz:ZMod D → ℤ),cz 1=1 → (∀ x y,cz (x*y)=cz x*cz y) → (∀ x,¬ IsUnit x → cz x=0) → ∃ χ:DirichletCharacter ℂ D,∀ x:ZMod D,χ x=(cz x:ℂ):=by
  intro D _ cz h1 hmul hnu
  refine ⟨{
       toFun:=fun x=>(cz x:ℂ)
       map_one':=by simp [h1]
       map_mul':=fun x y=>by simp [hmul]
       map_nonunit':=fun x hx=>by simp [hnu x hx] },fun _ => rfl⟩
 have hbz:∀ (k:ℕ) [NeZero k],Odd k →
   let jk:ZMod k → ℤ:=fun x=>jacobiSym (x.val:ℤ) k
   jk 1=1∧(∀ x y,jk (x*y)=jk x*jk y)∧(∀ x,¬ IsUnit x → jk x=0)∧jk (-1)=if k % 4=1 then 1 else -1:=by
  intro k _ hk jk
  refine ⟨?_,?_,?_,?_⟩
  ·dsimp only [jk]
   rcases eq_or_ne k 1 with rfl | hk1
   ·simp
   ·have _ : Fact (1 < k):=⟨by have:=NeZero.pos k;omega⟩
    rw [𝓾            k];exact jacobiSym.one_left k
  ·intro x y;dsimp only [jk]
   rw [𝔦           ,Int.natCast_emod,← jacobiSym.mod_left,𝓓           ,jacobiSym.mul_left]
  ·intro x hnu;dsimp only [jk]
   have hnc:¬ x.val.Coprime k:=fun hc=>hnu (by rw [← 𝒯                     x];exact (𝒦                  x.val hc).isUnit)
   exact jacobiSym.eq_zero_iff.mpr ⟨NeZero.ne k,fun hc=>hnc (by exact_mod_cast hc)⟩
  ·dsimp only [jk]
   have hhv:1 ≤ k:=NeZero.pos k
   have hneg1:(-1:ZMod k).val=k-1:=by
    rcases k with _ | _ | k'
    ·exact absurd rfl (NeZero.ne 0)
    ·rfl
    ·exact 𝔙                (k'+1)
   rw [hneg1,𝔉            hhv]
   have hmod:(((k:ℤ) - ((1:ℕ):ℤ)) % (k:ℤ))=(-1:ℤ) % (k:ℤ):=by
    push_cast;rw [show (k:ℤ)-1=(-1:ℤ)+(k:ℤ)*1 by ring,𝖍                         ]
   rw [jacobiSym.mod_left,hmod,← jacobiSym.mod_left,jacobiSym.at_neg_one hk]
   change ZMod.χ₄ (k:ZMod 4)=if k % 4=1 then 1 else -1
   have h4or:k % 4=1∨k % 4=3:=by obtain ⟨t,rfl⟩:=hk;omega
   rcases h4or with h4 | h4
   ·rw [if_pos h4,← 𝓎                k 4,h4];rfl
   ·rw [if_neg (by omega),← 𝓎                k 4,h4];rfl
 have hao:∀ {D:ℕ} [NeZero D]{χ:DirichletCharacter ℂ D}{cz:ZMod D → ℤ},(∀ x,χ x=(cz x:ℂ)) → (∀ (d':ℕ) (hd':d'∣D),d' < D → ∃ u:(ZMod D)ˣ,ī             hd' u=1∧cz u = -1) → χ.IsPrimitive:=by
  intro D _ χ cz hcz hw
  rw [DirichletCharacter.isPrimitive_def]
  have hmem:χ.FactorsThrough χ.conductor:=χ.factorsThrough_conductor
  have hdvd:χ.conductor∣D:=χ.conductor_dvd_level
  have hle:χ.conductor ≤ D:=𝓌             (NeZero.pos D) hdvd
  refine le_antisymm hle ?_
  by_contra hlt;push Not at hlt
  obtain ⟨u,hu1,hu_neg⟩:=hw χ.conductor hdvd hlt
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd] at hmem
  have h1:χ u=1:=by
   have hmem':u∈MonoidHom.ker (MulChar.toUnitHom χ):=hmem hu1
   exact congrArg Units.val (MonoidHom.mem_ker.mp hmem')
  rw [hcz,hu_neg] at h1;norm_num at h1
 have ha4:∀ {t k d' q:ℕ} [NeZero (t*k)],t.Coprime k → Squarefree k → Odd k → q.Prime → q∣k → d'∣t*k → ¬ (k∣d') → q∣k → (q.Coprime (t*(k/q))) → ∃ u:(ZMod (t*k))ˣ,((u:ZMod (t*k)).val:ZMod t)=1∧jacobiSym ((u:ZMod (t*k)).val:ℤ) k = -1∧((u:ZMod (t*k)).val:ZMod (t*(k/q)))=1:=by
  intro t k _ q _ htk hks hko hq hqk _ _ _ hd8
  have hq2:q≠2:=fun h2=>by
   subst h2;obtain ⟨r,hr⟩:=hko;obtain ⟨s,hs⟩:=hqk;omega
  obtain ⟨uq,huq⟩:=hdh hq hq2
  set M':=t*(k/q)
  have hcU:q*M'=t*k:=by
   dsimp only [M'];rw [← mul_assoc,mul_comm q t,mul_assoc,𝓃                   hqk]
  have _ : NeZero q:=⟨hq.ne_zero⟩
  have hfZ:t*k≠0:=NeZero.ne (t*k)
  have:NeZero M':=⟨fun h0=>hfZ (by rw [← hcU,h0,mul_zero])⟩
  have:NeZero (k/q):=⟨fun h0=>hfZ (by rw [← hcU];dsimp [M'];rw [h0,mul_zero,mul_zero])⟩
  obtain ⟨u0,hu0_q,hu0_M'⟩:=p71 hd8 uq 1
  let u:(ZMod (t*k))ˣ:=Units.mapEquiv (𝔚                   hcU).toMulEquiv u0
  have hfW:(u:ZMod (t*k)).val=(u0:ZMod (q*M')).val:=p70 hcU (u0:ZMod (q*M'))
  have hu_q:(((u:ZMod (t*k)).val:ℕ):ZMod q)=uq:=by rw [hfW];exact hu0_q
  have hu_M':(((u:ZMod (t*k)).val:ℕ):ZMod M')=1:=by
   rw [hfW];simpa using hu0_M'
  have hu_t:(((u:ZMod (t*k)).val:ℕ):ZMod t)=1:=by
   have h:=congrArg (𝓿            (dvd_mul_right t (k/q)) (ZMod t)) hu_M'
   rwa [map_natCast,map_one] at h
  have hu_kq:(((u:ZMod (t*k)).val:ℕ):ZMod (k/q))=1:=by
   have h:=congrArg (𝓿            (dvd_mul_left (k/q) t) (ZMod (k/q))) hu_M'
   rwa [map_natCast,map_one] at h
  refine ⟨u,hu_t,?_,hu_M'⟩
  have hkeq:k=q*(k/q):=(𝓃                   hqk).symm
  rw [show jacobiSym ((u:ZMod (t*k)).val:ℤ) k=jacobiSym ((u:ZMod (t*k)).val:ℤ) (q*(k/q)) from congrArg _ hkeq,jacobiSym.mul_right]
  have hj1:jacobiSym ((u:ZMod (t*k)).val:ℤ) q = -1:=by
   have hmod:((u:ZMod (t*k)).val:ℤ) % (q:ℤ)=((uq:ZMod q).val:ℤ) % (q:ℤ):=by
    have hv:=congrArg 𝔓        hu_q
    rw [𝒷               ] at hv
    exact_mod_cast hv.trans (𝓺                (𝓪           _)).symm
   rw [jacobiSym.mod_left,hmod,← jacobiSym.mod_left,huq]
  have hj2:jacobiSym ((u:ZMod (t*k)).val:ℤ) (k/q)=1:=by
   rcases eq_or_ne (k/q) 1 with h1 | hne1
   ·rw [h1,jacobiSym.one_right]
   ·have hgh:1 < k/q:=by
     have:0 < k/q:=𝒿                  fun h0=>by
      have:=𝓃                   hqk;rw [h0,mul_zero] at this
      obtain ⟨r,hr⟩:=hko;omega
     omega
    have:Fact (1 < k/q):=⟨hgh⟩
    have hv:=congrArg 𝔓        hu_kq
    rw [𝒷               ,𝓾           ] at hv
    have hmod:((u:ZMod (t*k)).val:ℤ) % ((k/q:ℕ):ℤ)=1:=by exact_mod_cast hv
    rw [jacobiSym.mod_left,hmod,jacobiSym.one_left]
  rw [hj1,hj2,mul_one]
 have haF:∀ {t k d':ℕ},t.Coprime k → Squarefree k → d'∣t*k → ¬ (k∣d') → ∃ q:ℕ,q.Prime∧q∣k∧d'∣t*(k/q):=by
  intro t k d' htk hks hdd hnk
  have hnot:¬ (k∣Nat.gcd d' k):=fun h=>hnk (dvd_trans h (ģ                d' k))
  have heR:Nat.gcd d' k∣k:=ĝ                 d' k
  obtain ⟨c,hc⟩:=heR
  have hh3:c≠1:=fun h1=>hnot ⟨1,by rw [mul_one];rw [h1,mul_one] at hc;exact hc.symm⟩
  obtain ⟨q,hq,hqc⟩:=Nat.exists_prime_and_dvd hh3
  have hqk:q∣k:=hc▸dvd_mul_of_dvd_right hqc _
  refine ⟨q,hq,hqk,?_⟩
  have hd8:q.Coprime (Nat.gcd d' k):=by
   refine hq.coprime_iff_not_dvd.mpr fun hqg => ?_
   obtain ⟨a,ha⟩:=hqg;obtain ⟨b,hb⟩:=hqc
   exact hq.not_isUnit (hks q ⟨a*b,by rw [hc,ha,hb];ring⟩)
  have hqd':¬ (q∣d'):=fun h1=>hq.not_isUnit (isUnit_iff_eq_one.mpr (Nat.dvd_one.mp (by
    have hd:q∣Nat.gcd q (Nat.gcd d' k):=𝓰           (dvd_refl q) (𝓰           h1 hqk)
    rwa [hd8.gcd_eq_one] at hd)))
  have hcop_qd':d'.Coprime q:=(hq.coprime_iff_not_dvd.mpr hqd').symm
  have hdiv:t*k=q*(t*(k/q)):=by
   rw [← mul_assoc,mul_comm q t,mul_assoc,𝓃                   hqk]
  rw [hdiv,mul_comm q] at hdd
  exact hcop_qd'.dvd_of_dvd_mul_right hdd
 have had:∀ {D M' d':ℕ} [NeZero D] (hdD:d'∣D) (hdM:d'∣M') (u:(ZMod D)ˣ),(((u:ZMod D).val:ℕ):ZMod M')=1 → ī             hdD u=1:=by
  intro D M' d' _ hdD hdM u huM
  apply Units.ext
  have h1:=congrArg (𝓿            hdM (ZMod d')) huM
  simp only [map_natCast,map_one] at h1
  change 𝓿            hdD (ZMod d') (u:ZMod D)=1
  rw [← 𝒯                     (u:ZMod D),map_natCast];exact h1
 have hmod4:d % 4=1∨d % 4=3∨d % 4=2:=by
  have:d % 4≠0:=fun h0=>(by norm_num:¬ IsUnit 2) (hsq 2 ⟨d/4,by omega⟩)
  omega
 have h2pow:∀ (t k w:ℕ) (ψ:ℕ → ℤ),(t=4∨t=8) → 1 ≤ k → Odd k → Squarefree k → ¬ (3∣k) → t*k=4*d → ψ 1=1 → w.Coprime t → w % (t/2)=1 → ψ w = -1 → (∀ a b,ψ (a*b)=ψ a*ψ b) → (∀ a,ψ a=ψ (a % t)) → (∀ a,a % 2=0 → ψ a=0) → ψ (t-1)*(-1:ℤ)^(k/2)=1 → ∃ (D:ℕ) (cz:ZMod D → ℤ),5 ≤ D∧¬ (3∣D)∧(D=d∨D=4*d)∧∃ χ:DirichletCharacter ℂ D,χ.IsPrimitive∧χ≠1∧χ (-1)=1∧∀ x:ZMod D,χ x=(cz x:ℂ):=by
  intro t k w ψ ht hk1 hko hks hk3 htk hψ1 hwt hwm hψw hψmul hψmod hψev hpsneg
  set D:=t*k
  have hfM:4 ≤ t:=by rcases ht with rfl | rfl <;> omega
  have:NeZero D:=⟨by dsimp [D];nlinarith⟩
  have:NeZero k:=⟨by omega⟩
  have:NeZero t:=⟨by omega⟩
  have hcop:t.Coprime k:=by
   rcases ht with rfl | rfl
   ·exact (𝕏.coprime_iff_not_dvd.mpr             (fun h2=>by obtain ⟨_,hm⟩:=hko;omega)).pow_left 2
   ·exact (𝕏.coprime_iff_not_dvd.mpr             (fun h2=>by obtain ⟨_,hm⟩:=hko;omega)).pow_left 3
  obtain ⟨_,_,hjnu,_⟩:=hbz k hko
  have hjmod:∀ a:ℕ,jacobiSym (a:ℤ) k=jacobiSym ((a % k:ℕ):ℤ) k:=fun a=>by
   rw [jacobiSym.mod_left (a:ℤ) k,← Int.natCast_mod]
  let cz:ZMod D → ℤ:=fun x=>ψ x.val*jacobiSym (x.val:ℤ) k
  have hχnat:∀ a:ℕ,cz (a:ZMod D)=ψ a*jacobiSym (a:ℤ) k:=fun a=>by
   dsimp only [cz];rw [𝒷               ,hψmod (a % D),𝔊                  a (dvd_mul_right t k),← hψmod a,hjmod (a % D),𝔊                  a (dvd_mul_left k t),← hjmod a]
  have hnu:∀ x:ZMod D,¬ IsUnit x → cz x=0:=fun x hnu=>by
   have hnc:¬ x.val.Coprime D:=fun hc=>hnu (𝒯                     x▸(𝒦                  x.val hc).isUnit)
   by_cases h2:x.val % 2=0
   ·dsimp only [cz];rw [hψev _ h2,zero_mul]
   ·have hct:x.val.Coprime t:=by
     rcases ht with rfl | rfl
     ·exact ((𝕏.coprime_iff_not_dvd.mpr             (by omega)).pow_left 2).symm
     ·exact ((𝕏.coprime_iff_not_dvd.mpr             (by omega)).pow_left 3).symm
    have hnuk:¬ IsUnit (x.val:ZMod k):=fun hu=>hnc (hct.mul_right ((𝕒                       x.val k).mp hu))
    have h0:jacobiSym (((x.val:ZMod k).val:ℕ):ℤ) k=0:=hjnu _ hnuk
    rw [𝒷               ,← hjmod] at h0;dsimp only [cz];rw [h0,mul_zero]
  obtain ⟨χ,hcz⟩:=hcQ D cz (by simpa [hψ1] using hχnat 1)
   (fun x y=>by
    have hxy:=hχnat (x.val*y.val)
    have hjm:jacobiSym ((x.val*y.val:ℕ):ℤ) k=jacobiSym (x.val:ℤ) k*jacobiSym (y.val:ℤ) k:=by
     push_cast;exact jacobiSym.mul_left _ _ _
    rw [𝓓           ,𝒯                    ,𝒯                    ,hψmul,hjm] at hxy
    exact hxy.trans (by dsimp only [cz];ring)) hnu
  have hprim:χ.IsPrimitive:=hao hcz fun d' hd' hlt=>by
   by_cases hkd:k∣d'
   ·have ht2:t/2∣t:=by rcases ht with rfl | rfl <;> decide
    have hd2:d'∣(t/2)*k:=by
     obtain ⟨r,rfl⟩:=hkd
     have hrt:r∣t:=Nat.dvd_of_mul_dvd_mul_left hk1 (by simpa [D,mul_comm] using hd')
     have hlt':r < t:=by dsimp [D] at hlt;nlinarith
     have hr2:r∣t/2:=by
      have:=𝕝                     hrt (by omega)
      rcases ht with rfl | rfl
      ·rcases (by omega:r=1∨r=2∨r=3) with rfl|rfl|rfl <;> omega
      ·rcases (by omega:r=1∨r=2∨r=3∨r=4∨r=5∨r=6∨r=7)
        with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
     simpa [mul_comm] using Nat.mul_dvd_mul_left k hr2
    obtain ⟨u,hut,huk⟩:=p71 hcop (𝒦                  w hwt) 1
    have hvt:(u:ZMod D).val % t=w % t:=by
     have:=congrArg 𝔓        (show ((u:ZMod D).val:ZMod t)=w by simpa using hut)
     rwa [𝒷               ,𝒷               ] at this
    have hvk:((u:ZMod D).val:ZMod k)=1:=by simpa using huk
    have hv1:1 ≤ (u:ZMod D).val:=𝒿                  fun h0=>by
     rw [h0,ĵ           ] at hvt
     have:w % (t/2)=0:=by rw [← 𝔊                  w ht2,← hvt,ĵ           ]
     omega
    have huM:((u:ZMod D).val:ZMod ((t/2)*k))=1:=by
     have hd_t:t/2∣(u:ZMod D).val-1:=by
      have hm1:(u:ZMod D).val % (t/2)=1:=by
       rw [← 𝔊                  _ ht2,hvt,𝔊                  _ ht2,hwm]
      refine ⟨(u:ZMod D).val/(t/2),?_⟩
      have hmd:=𝒶               (u:ZMod D).val (t/2);omega
     have hd_k:k∣(u:ZMod D).val-1:=by
      rw [← 𝓈                       ]
      have h1:(((u:ZMod D).val-1+1:ℕ):ZMod k)=1:=by
       rw [𝔣                  hv1];exact hvk
      rw [𝔶           ,𝔁           ] at h1;linear_combination h1
     have hd1:(t/2)*k∣(u:ZMod D).val-1:=(hcop.coprime_dvd_left ht2).mul_dvd_of_dvd_of_dvd hd_t hd_k
     have h1:(((u:ZMod D).val-1+1:ℕ):ZMod ((t/2)*k)) = _ :=
      congrArg 𝕰        (𝔣                  hv1)
     rw [𝔶           ,𝔁           ,(𝓈                        _ _).mpr hd1,zero_add] at h1
     exact h1.symm
    refine ⟨u,had hd' hd2 u huM,?_⟩
    dsimp only [cz];rw [hψmod,hvt,← hψmod,hψw]
    have hj1:jacobiSym ((u:ZMod D).val:ℤ) k=1:=by
     rcases eq_or_ne k 1 with rfl | hk_ne
     ·simp
     ·have:Fact (1 < k):=⟨by omega⟩
      have hv:=congrArg 𝔓        hvk;rw [𝒷               ,𝓾           ] at hv
      rw [jacobiSym.mod_left,show ((u:ZMod D).val:ℤ) % k=1 by exact_mod_cast hv,jacobiSym.one_left]
    rw [hj1];norm_num
   ·obtain ⟨q,hq,hqk,hdM⟩:=haF hcop hks hd' hkd
    have hq2:q≠2:=fun h=>absurd (h▸hqk) (fun h2=>by obtain ⟨_,hm⟩:=hko;omega)
    have hqc:q.Coprime (t*(k/q)):=(hq.coprime_iff_not_dvd.mpr fun h=>hq2 ((𝖌                          hq 𝕏            ).mp
      (hq.dvd_of_dvd_pow (show q∣2^3 from dvd_trans h (by rcases ht with rfl | rfl <;> decide))))).mul_right
      (hbX hks hq hqk)
    obtain ⟨u,hut,huj,huM⟩:=ha4 hcop hks hko hq hqk hd' hkd hqk hqc
    have hvt:(u:ZMod D).val % t=1:=by
     have:Fact (1 < t):=⟨by omega⟩
     have:=congrArg 𝔓        hut;rwa [𝒷               ,𝓾           ] at this
    refine ⟨u,had hd' hdM u huM,?_⟩
    dsimp only [cz];rw [hψmod,hvt,hψ1,one_mul,huj]
  have hD5:5 ≤ D:=by
   have:D=4*d:=htk;omega
  have hne:χ≠1:=fun h=>by
   have hc:=congrArg DirichletCharacter.conductor h
   rw [hprim,DirichletCharacter.conductor_one (n:=D)] at hc;omega
  have hev:χ (-1)=1:=by
   rw [hcz];dsimp only [cz]
   obtain ⟨D',hD'⟩:∃ D',D=D'+1:=⟨D-1,by omega⟩
   have hv:(-1:ZMod D).val=D-1:=by rw [hD'];exact 𝔙                D'
   have hmt:(D-1) % t=t-1:=by
    have ht1:1 ≤ t:=by omega
    have htk1:1 ≤ t*k:=𝕄           (by omega) (by omega)
    have:D-1=(t-1)+t*(k-1):=by change t*k-1 = _;zify [ht1,hk1,htk1];ring
    rw [this,Nat.add_mul_mod_self_left,𝓺                (by omega)]
   have hjk:jacobiSym ((D-1:ℕ):ℤ) k=(-1:ℤ)^(k/2):=by
    rw [𝔉            (by omega:1 ≤ D),jacobiSym.mod_left,show ((D:ℤ) - (1:ℕ)) % k=(-1:ℤ) % k by
      rw [𝔁           ,show (D:ℤ)-1 = -1+(k:ℤ)*t by dsimp [D];ring,𝖍                         ],
     ← jacobiSym.mod_left,jacobiSym.at_neg_one hko,ZMod.χ₄_eq_neg_one_pow (by obtain ⟨_,hm⟩:=hko;omega)]
   rw [hv,hψmod,hmt,hjk];exact_mod_cast hpsneg
  exact ⟨D,cz,hD5,fun h=>hd3 ((by decide:(3:ℕ).Coprime 4).dvd_of_dvd_mul_left (htk▸h)),Or.inr htk,χ,hprim,hne,hev,hcz⟩
 rcases hmod4 with h1 | h3 | h2
 ·
  have hd5:5 ≤ d:=by omega
  have:NeZero d:=⟨by omega⟩
  have hdo:Odd d:=⟨d/2,by omega⟩
  obtain ⟨hj1,hjmul,hjnu,hjneg⟩:=hbz d hdo
  let cz:ZMod d → ℤ:=fun x=>jacobiSym (x.val:ℤ) d
  obtain ⟨χ,hcz⟩:=hcQ d cz hj1 hjmul hjnu
  have hprim:χ.IsPrimitive:=hao hcz fun d' hd' hlt=>by
   have:NeZero (1*d):=⟨by omega⟩
   have hnd:¬ (d∣d'):=𝔂                        (𝕝                     hd' (by omega)) hlt
   obtain ⟨q,hq,hqd,hdM⟩:=haF (𝔘                    d) hsq (by simpa using hd') hnd
   obtain ⟨u,-,huj,huM⟩:=ha4 (𝔘                    d) hsq hdo hq hqd
    (by simpa using hd') hnd hqd (by simpa using hbX hsq hq hqd)
   let u':(ZMod d)ˣ:=Units.mapEquiv (𝔚                   (one_mul d)).toMulEquiv u
   have hv:(u':ZMod d).val=(u:ZMod (1*d)).val:=p70 (one_mul d) (u:ZMod (1*d))
   have huM':(((u':ZMod d).val:ℕ):ZMod (d/q))=1:=by
    have h:=congrArg (𝔚                   (one_mul (d/q))) huM
    rw [map_natCast,map_one] at h;rwa [hv]
   have hdM':d'∣d/q:=by rwa [one_mul] at hdM
   exact ⟨u',had hd' hdM' u' huM',by dsimp [cz];rw [hv];exact huj⟩
  have hne:χ≠1:=fun h=>by
   have hc:=congrArg DirichletCharacter.conductor h
   rw [hprim,DirichletCharacter.conductor_one (n:=d)] at hc;omega
  exact ⟨d,cz,hd5,hd3,Or.inl rfl,χ,hprim,hne,by rw [hcz];exact_mod_cast (hjneg.trans (if_pos h1)),hcz⟩
 ·exact h2pow 4 d 3 (fun a=>ZMod.χ₄ a) (Or.inl rfl) (by omega) ⟨d/2,by omega⟩ hsq hd3 rfl
   rfl (by decide) rfl rfl (fun a b=>by push_cast;exact map_mul ZMod.χ₄ _ _)
   (fun a=>by rw [← 𝓎                a 4])
   (fun a ha=>by rw [ZMod.χ₄_nat_mod_four];rcases (by omega:a % 4=0∨a % 4=2) with h | h <;> rw [h] <;> rfl)
   (by rw [Odd.neg_one_pow ⟨d/4,by omega⟩];decide)
 ·set k:=d/2
  have hdk:d=2*k:=by omega
  let ψ:ℕ → ℤ:=fun a=>if k % 4=1 then ZMod.χ₈ a else ZMod.χ₈' a
  exact h2pow 8 k 5 ψ (Or.inr rfl) (by omega) ⟨k/2,by omega⟩
   (hsq.squarefree_of_dvd ⟨2,by rw [hdk,mul_comm]⟩)
   (fun h=>hd3 (hdk▸dvd_mul_of_dvd_right h 2)) (by omega)
   (by dsimp only [ψ];split_ifs <;> decide) (by decide) rfl (by dsimp only [ψ];split_ifs <;> decide)
   (fun a b=>by dsimp only [ψ];split_ifs <;> (push_cast;exact map_mul _ _ _))
   (fun a=>by
    have hm8:((a:ℕ):ZMod 8)=((a % 8:ℕ):ZMod 8):=(𝓎                a 8).symm
    dsimp only [ψ];split_ifs <;> exact congrArg _ hm8)
   (fun a ha=>by
    have hm8:((a:ℕ):ZMod 8)=((a % 8:ℕ):ZMod 8):=(𝓎                a 8).symm
    have h8:a % 8=0∨a % 8=2∨a % 8=4∨a % 8=6:=by omega
    dsimp only [ψ];split_ifs <;> (rw [hm8];rcases h8 with h|h|h|h <;> rw [h] <;> decide))
   (by
    rcases (by omega:k % 4=1∨k % 4=3) with h | h
    ·dsimp only [ψ];rw [if_pos h,Even.neg_one_pow ⟨k/4,by omega⟩];decide
    ·dsimp only [ψ];rw [if_neg (by omega),Odd.neg_one_pow ⟨k/4,by omega⟩];decide)
end
section
open scoped NumberField IntermediateField nonZeroDivisors Pointwise
open NumberField
lemma exists_primRoot_qbar (m:ℕ) (hm:1 ≤ m):∃ ζ:AlgebraicClosure ℚ,IsPrimitiveRoot ζ m:=by
 have _ : NeZero m:=⟨by omega⟩
 have _ : NeZero (m:ℚ):=⟨𝓑.mpr                (by omega)⟩
 have _ : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ):=CyclotomicField.isCyclotomicExtension m ℚ
 have _ : FiniteDimensional ℚ (CyclotomicField m ℚ):=IsCyclotomicExtension.finiteDimensional {m} ℚ (CyclotomicField m ℚ)
 let emb:CyclotomicField m ℚ →ₐ[ℚ] AlgebraicClosure ℚ:=IsAlgClosed.lift
 exact ⟨emb (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)),(IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)).map_of_injective emb.injective⟩
lemma isCyclotomic_adjoin_primRoot {m:ℕ} (hm:1 ≤ m){ζ:AlgebraicClosure ℚ}
  (hζ:IsPrimitiveRoot ζ m) :
  FiniteDimensional ℚ ℚ⟮ζ⟯ ∧ IsCyclotomicExtension {m} ℚ ℚ⟮ζ⟯ := by
 have hint:IsIntegral ℚ ζ:=(hζ.isIntegral (by omega)).tower_top
 have hfd:FiniteDimensional ℚ ℚ⟮ζ⟯ := IntermediateField.adjoin.finiteDimensional hint
 let ζ0:ℚ⟮ζ⟯ := ⟨ζ,IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
 have hζ0:IsPrimitiveRoot ζ0 m:=⟨Subtype.ext hζ.pow_eq_one,fun l hl=>hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
 have hcyc:IsCyclotomicExtension {m} ℚ ℚ⟮ζ⟯ := {
   exists_isPrimitiveRoot:=fun {a} ha _ => by
    rw [𝔐.mp                     ha];exact ⟨ζ0,hζ0⟩
   adjoin_roots:=fun x=>by
    let hpb:=IntermediateField.adjoin.powerBasis hint
    have hgen:hpb.gen=ζ0:=rfl
    have htop:𝕗              ℚ ({ζ0}:Set ℚ⟮ζ⟯) = ⊤ := hgen▸hpb.adjoin_gen_eq_top
    have hx:x∈𝕗              ℚ ({ζ0}:Set ℚ⟮ζ⟯):=htop.symm▸𝕵              
    exact Algebra.adjoin_mono (fun y hy=>by
     rw [𝔐.mp                     hy]
     exact ⟨m,Set.mem_singleton m,by omega,hζ0.pow_eq_one⟩) hx }
 exact ⟨hfd,hcyc⟩
private lemma p89:∃ ξ:ℕ → AlgebraicClosure ℚ,(∀ n,IsPrimitiveRoot (ξ n) (3^(n+1)))∧(∀ n,ξ (n+1)^3=ξ n):=by
 have hstep:∀ (n:ℕ) (z:AlgebraicClosure ℚ),IsPrimitiveRoot z (3^(n+1)) → ∃ w:AlgebraicClosure ℚ,IsPrimitiveRoot w (3^(n+2))∧w^3=z:=by
  intro n z hz
  obtain ⟨w,hw⟩:=IsAlgClosed.exists_pow_nat_eq z (by norm_num:0 < 3)
  refine ⟨w,?_,hw⟩
  refine IsPrimitiveRoot.iff_def w (3^(n+2)) |>.mpr ⟨?_,fun l hl => ?_⟩
  ·rw [show 3^(n+2)=3*3^(n+1) by ring,pow_mul,hw,hz.pow_eq_one]
  ·have h3l:z^l=1:=by rw [← hw,← pow_mul,mul_comm 3 l,pow_mul,hl,one_pow]
   have hd:3^(n+1)∣l:=hz.dvd_of_pow_eq_one l h3l
   obtain ⟨k,rfl⟩:=hd
   by_cases h3k:3∣k
   ·obtain ⟨t,rfl⟩:=h3k;exact ⟨t,by ring⟩
   ·exfalso
    have hcop:k.Coprime 3:=(𝒵.coprime_iff_not_dvd.mpr               h3k).symm
    have hw3n1:w^(3^(n+1))=1:=by
     have h1:(w^(3^(n+1)))^k=1:=by rwa [← pow_mul]
     have h2:(w^(3^(n+1)))^3=1:=by
      rw [← pow_mul,mul_comm _ 3,pow_mul,hw,hz.pow_eq_one]
     have hbez:=Ĝ                 k 3
     rw [hcop.gcd_eq_one] at hbez
     have hw0:w≠0:=fun h0=>hz.ne_zero (by positivity) (by rw [← hw,h0,zero_pow (by norm_num)])
     have hne:w^(3^(n+1))≠0:=pow_ne_zero _ hw0
     have hbez':(1:ℤ)=(k:ℤ)*k.gcdA 3+(3:ℤ)*k.gcdB 3:=by simpa using hbez
     simpa using (show (w^(3^(n+1)))^(1:ℤ)=1 by
      rw [hbez',zpow_add₀ hne,zpow_mul,zpow_mul,zpow_natCast,zpow_ofNat,h1,h2,one_zpow,one_zpow,mul_one])
    have hzn:z^(3^n)=1:=by
     rw [← hw,← pow_mul,show 3*3^n=3^(n+1) by ring,hw3n1]
    have:=𝓌             (by positivity) (hz.dvd_of_pow_eq_one _ hzn)
    exact absurd this (not_le_of_gt (𝔗                    (by norm_num) (Ģ                n)))
 obtain ⟨ξ0,hξ0⟩:=exists_primRoot_qbar 3 (by norm_num)
 let seq:∀ n:ℕ,{z:AlgebraicClosure ℚ // IsPrimitiveRoot z (3^(n+1))}:=Nat.rec ⟨ξ0,by simpa using hξ0⟩ fun n prev=>⟨(hstep n prev.1 prev.2).choose,(hstep n prev.1 prev.2).choose_spec.1⟩
 refine ⟨fun n=>(seq n).1,fun n=>(seq n).2,fun n=>(hstep n (seq n).1 (seq n).2).choose_spec.2⟩
private lemma p90
  (L:IntermediateField ℚ (AlgebraicClosure ℚ))
  (Ln:ℕ → IntermediateField ℚ (AlgebraicClosure ℚ))
  (hmono:∀ n,Ln n ≤ Ln (n+1))
  (hmem:∀ x:AlgebraicClosure ℚ,x∈L ↔ ∃ n,x∈Ln n)
  (LnL:ℕ → IntermediateField ℚ L)
  (hLnL:∀ (n:ℕ) (x:L),x∈LnL n ↔ x.1∈Ln n)
  (E:IntermediateField ℚ L) [FiniteDimensional ℚ E] :
  ∃ n,E ≤ LnL n:=by
 have hle:∀ {a b},a ≤ b → Ln a ≤ Ln b:=fun {a}{b} hab=>by
  induction hab with
  | refl=>exact le_rfl
  | step _ ih=>exact ih.trans (hmono _)
 let b:=Module.finBasis ℚ E
 choose nOf hnOf using fun i=>(hmem ((b i:E):L).1).mp ((b i:E):L).2
 set N:=(𝓀          :Finset (Fin (Module.finrank ℚ E))).sup nOf
 refine ⟨N,fun x hx=>(hLnL N x).mpr ?_⟩
 have hrep:=congrArg (fun w:E=>(w:L).1) (b.sum_repr ⟨x,hx⟩).symm
 have hval:x.1=∑ i,algebraMap ℚ (AlgebraicClosure ℚ) (b.repr ⟨x,hx⟩ i)*((b i:E):L).1:=by
  rw [hrep]
  let f:E →+* AlgebraicClosure ℚ:=L.val.toRingHom.comp E.val.toRingHom
  change f (∑ i,b.repr ⟨x,hx⟩ i•b i) = _
  rw [map_sum];refine 𝒥                rfl fun i _ => ?_
  rw [𝒸               ,map_mul];rfl
 rw [hval]
 exact (Ln N).sum_mem fun i _ => (Ln N).mul_mem ((Ln N).algebraMap_mem _)
  (hle (Finset.le_sup (𝒴               i)) (hnOf i))
private lemma p91
  (L:IntermediateField ℚ (AlgebraicClosure ℚ)) [IsGalois ℚ L]
  (Ln:ℕ → IntermediateField ℚ (AlgebraicClosure ℚ))
  (hH:∀ n,Ln n ≤ L)
  (hcK:∀ x:AlgebraicClosure ℚ,x∈L ↔ ∃ n,x∈Ln n)
  (haX:∀ n,FiniteDimensional ℚ (Ln n))
  (hak:∀ n,IsGalois ℚ (Ln n))
  (har:∀ n,Nonempty (Gal(Ln n/ℚ) ≃* Multiplicative (ZMod (3^n))))
  (hO:∀ n,Ln n ≤ Ln (n+1)) :
  SecondCountableTopology Gal(L/ℚ)∧OMA.S_mo_466795.IsProP 3 L∧(∀ σ τ:Gal(L/ℚ),σ*τ=τ*σ):=by
 let LnL:ℕ → IntermediateField ℚ L:=fun n=>{
   toSubalgebra :=
    {
     carrier:={x:L | x.1∈Ln n}
     mul_mem':=fun ha hb=>(Ln n).mul_mem ha hb
     one_mem':=(Ln n).one_mem
     add_mem':=fun ha hb=>(Ln n).add_mem ha hb
     zero_mem':=(Ln n).zero_mem
     algebraMap_mem':=fun q=>(Ln n).algebraMap_mem q }
   inv_mem':=fun _ ha=>(Ln n).inv_mem ha }
 let eqv:∀ n,Ln n ≃ₐ[ℚ] LnL n:=fun n=>{
   toFun:=fun x=>⟨⟨x.1,hH n x.2⟩,x.2⟩
   invFun:=fun y=>⟨y.1.1,y.2⟩
   left_inv:=fun _ => rfl
   right_inv:=fun _ => rfl
   map_mul':=fun _ _ => rfl
   map_add':=fun _ _ => rfl
   commutes':=fun _ => rfl }
 have hhi:∀ n,FiniteDimensional ℚ (LnL n):=fun n =>
  have:=haX n;Module.Finite.equiv (eqv n).toLinearEquiv
 let Un:ℕ → Subgroup Gal(L/ℚ):=fun n=>(LnL n).fixingSubgroup
 have he0:∀ n,IsOpen (Un n:Set Gal(L/ℚ)):=fun n =>
  have:=hhi n;IntermediateField.fixingSubgroup_isOpen (LnL n)
 have hcH:∀ n,∃ _ : (Un n).Normal,Nonempty ((Gal(L/ℚ) ⧸ Un n) ≃* Multiplicative (ZMod (3^n))):=fun n=>by
  have _ := hak n
  let _ : Algebra (Ln n) L:=(IntermediateField.inclusion (hH n)).toAlgebra
  have _ : IsScalarTower ℚ (Ln n) L:=IsScalarTower.of_algebraMap_eq fun _ => rfl
  let rHom:Gal(L/ℚ) →* Gal(Ln n/ℚ):=AlgEquiv.restrictNormalHom (Ln n)
  have hker:rHom.ker=Un n:=by
   ext g
   refine ⟨fun hg x=>Subtype.ext ?_,fun hg=>AlgEquiv.ext fun y=>Subtype.ext ?_⟩
   ·have c:(rHom g ⟨x.1.1,x.2⟩).1=(g x.1).1 :=
     congrArg (fun w:L=>w.1) (AlgEquiv.restrictNormal_commutes g (Ln n) ⟨x.1.1,x.2⟩)
    exact c.symm.trans (congrArg Subtype.val (AlgEquiv.congr_fun hg ⟨x.1.1,x.2⟩))
   ·have c:(rHom g y).1=(g ⟨y.1,hH n y.2⟩).1 :=
     congrArg (fun w:L=>w.1) (AlgEquiv.restrictNormal_commutes g (Ln n) y)
    exact c.trans (congrArg Subtype.val (hg ⟨⟨y.1,hH n y.2⟩,y.2⟩))
  have hn:(Un n).Normal:=hker▸rHom.normal_ker
  exact ⟨hn,⟨((QuotientGroup.quotientMulEquivOfEq hker).symm.trans
   (QuotientGroup.quotientKerEquivOfSurjective rHom
    (AlgEquiv.restrictNormalHom_surjective L))).trans (har n).some⟩⟩
 have haz:∀ n,(Un n).Normal:=fun n=>(hcH n).1
 have hcg:∀ n,
   let _ := haz n
   Nonempty ((Gal(L/ℚ) ⧸ Un n) ≃* Multiplicative (ZMod (3^n))) :=
  fun n=>(hcH n).2
 have hcV:∀ {V:Set Gal(L/ℚ)},IsOpen V → (1:Gal(L/ℚ))∈V → ∃ n,(Un n:Set Gal(L/ℚ)) ⊆ V:=fun {V} hV h1V=>by
  obtain ⟨E,hE_fd,hE_sub⟩:=(krullTopology_mem_nhds_one_iff ℚ L V).mp (hV.mem_nhds h1V)
  obtain ⟨n,hn⟩:=p90 L Ln hO hcK LnL (fun _ _ => Iff.rfl) E
  exact ⟨n,fun g hg=>hE_sub fun x=>hg ⟨x.1,hn x.2⟩⟩
 have hproP:OMA.S_mo_466795.IsProP 3 L:=fun U hUnorm hUopen=>by
  obtain ⟨n,hn⟩:=hcV hUopen U.one_mem
  have _ := haz n;obtain ⟨e⟩:=hcg n
  have:Finite (Gal(L/ℚ) ⧸ Un n) :=
   let _ : NeZero (3^n):=⟨by positivity⟩;𝕸               _ e.symm.toEquiv
  let f:(Gal(L/ℚ) ⧸ Un n) →* (Gal(L/ℚ) ⧸ U):=QuotientGroup.lift (Un n) (QuotientGroup.mk' U) fun g hg=>(QuotientGroup.eq_one_iff g).mpr (hn hg)
  have hf:𝒾                   f:=fun q=>by
   obtain ⟨g,rfl⟩:=QuotientGroup.mk_surjective q;exact ⟨QuotientGroup.mk g,rfl⟩
  exact ⟨Finite.of_surjective f hf,(IsPGroup.of_card (n:=n) (by
   rw [𝓋              e.toEquiv,𝓋              Multiplicative.toAdd,𝓸            ])).of_surjective f hf⟩
 have hab:∀ σ τ:Gal(L/ℚ),σ*τ=τ*σ:=fun σ τ=>by
  ext x;obtain ⟨n,hxn⟩:=(hcK x.1).mp x.2
  have:=haz n;obtain ⟨e⟩:=hcg n
  have hq:QuotientGroup.mk (s:=Un n) (σ*τ)=QuotientGroup.mk (τ*σ):=e.injective (by rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,map_mul,map_mul,mul_comm])
  have hfx:((τ*σ)⁻¹ * (σ*τ)) x=x:=(QuotientGroup.eq.mp hq.symm) ⟨x,hxn⟩
  simpa [mul_assoc] using congrArg (τ*σ) hfx
 have hsc:SecondCountableTopology Gal(L/ℚ):=by
  let B:Set (Set Gal(L/ℚ)) := ⋃ n:ℕ,Set.range fun q:Gal(L/ℚ) ⧸ Un n=>(QuotientGroup.mk (s:=Un n)) ⁻¹' {q}
  have hhT:B.Countable:=Set.countable_iUnion fun n=>by
   have:=haz n;obtain ⟨e⟩:=hcg n
   have:NeZero (3^n):=⟨by positivity⟩
   have:Finite (Gal(L/ℚ) ⧸ Un n):=𝕸               _ e.symm.toEquiv
   exact Set.countable_range _
  refine ⟨⟨B,hhT,(TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
   (fun W hW=>by
    obtain ⟨n,q,rfl⟩:=Ĭ.mp              hW
    obtain ⟨g,rfl⟩:=QuotientGroup.mk_surjective q
    have:=haz n
    have heq:(QuotientGroup.mk (s:=Un n)) ⁻¹' {QuotientGroup.mk g}=(fun x=>g⁻¹ * x) ⁻¹' (Un n:Set Gal(L/ℚ)):=by
     ext x;simp only [Set.mem_preimage,𝔐                    ]
     exact ⟨fun h=>QuotientGroup.eq.mp h.symm,fun h=>(QuotientGroup.eq.mpr h).symm⟩
    change IsOpen ((QuotientGroup.mk (s:=Un n)) ⁻¹' {QuotientGroup.mk g})
    rw [heq];exact (he0 n).preimage (continuous_const.mul continuous_id))
   (fun g V hgV hV=>by
    obtain ⟨n,hn⟩:=hcV (hV.preimage (continuous_const.mul continuous_id)) (by simpa using hgV)
    refine ⟨(QuotientGroup.mk (s:=Un n)) ⁻¹' {QuotientGroup.mk g},Ĭ.mpr              ⟨n,QuotientGroup.mk g,rfl⟩,rfl,fun x hx => ?_⟩
    have:=haz n
    have hgx:g*(g⁻¹ * x)∈V:=hn (QuotientGroup.eq.mp (𝔐.mp                     hx).symm)
    rwa [← mul_assoc,mul_inv_cancel,one_mul] at hgx)).eq_generateFrom⟩⟩
 exact ⟨hsc,hproP,hab⟩
lemma exists_Z3_extension:∃ (L:IntermediateField ℚ (AlgebraicClosure ℚ))
   (Ln:ℕ → IntermediateField ℚ (AlgebraicClosure ℚ)),
   IsGalois ℚ L ∧
   (∀ n,Ln n ≤ L)∧(∀ n,Ln n ≤ Ln (n+1)) ∧
   (∀ n,FiniteDimensional ℚ (Ln n))∧(∀ n,IsGalois ℚ (Ln n)) ∧
   (∀ n,Nonempty (Gal(Ln n/ℚ) ≃* Multiplicative (ZMod (3^n)))) ∧
   (L = ⨆ n:ℕ,Ln n) ∧
   SecondCountableTopology Gal(L/ℚ) ∧
   OMA.S_mo_466795.IsProP 3 L ∧
   (∀ σ τ:Gal(L/ℚ),σ*τ=τ*σ):=by
 classical
 obtain ⟨ξ,hξ,hξ_cube⟩:=p89
 let Fn:ℕ → IntermediateField ℚ (AlgebraicClosure ℚ):=fun n=>ℚ⟮ξ n⟯
 have hd6:∀ n,FiniteDimensional ℚ (Fn n):=fun n=>(isCyclotomic_adjoin_primRoot (𝓐              _ _ (by norm_num)) (hξ n)).1
 have hck:∀ n,IsCyclotomicExtension {3^(n+1)} ℚ (Fn n):=fun n=>(isCyclotomic_adjoin_primRoot (𝓐              _ _ (by norm_num)) (hξ n)).2
 have hcf:∀ n,IsGalois ℚ (Fn n):=fun n =>
  let _ := hck n;IsCyclotomicExtension.isGalois {3^(n+1)} ℚ (Fn n)
 let autF:∀ n,Gal(Fn n/ℚ) ≃* (ZMod (3^(n+1)))ˣ:=fun n =>
  let _ := hck n
  have:NeZero (3^(n+1)):=⟨by positivity⟩
  IsCyclotomicExtension.autEquivPow (Fn n) (𝒢                                     (by positivity))
 let pmSub:∀ n,Subgroup Gal(Fn n/ℚ):=fun n=>{
   carrier:={g | autF n g=1∨autF n g = -1}
   one_mem':=Or.inl (map_one _)
   mul_mem':=fun {a b} ha hb=>by
    change autF n (a*b)=1∨autF n (a*b) = -1
    rw [map_mul];rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> simp [h1,h2]
   inv_mem':=fun {a} ha=>by
    change autF n a⁻¹ = 1∨autF n a⁻¹ = -1
    rw [map_inv];rcases ha with h1 | h1 <;> simp [h1] }
 let Ln:ℕ → IntermediateField ℚ (AlgebraicClosure ℚ):=fun n=>(IntermediateField.fixedField (pmSub n)).map (Fn n).val
 have hh5:∀ n,Ln n ≤ Fn n:=fun n x ⟨y,_,hy⟩=>hy▸y.2
 have haa:∀ n,Fn n ≤ Fn (n+1):=fun n=>by
  rw [IntermediateField.adjoin_le_iff,𝓂                       ,← hξ_cube n]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (ξ (n+1))) 3
 have hO:∀ n,Ln n ≤ Ln (n+1):=fun n x ⟨y,hy,hyx⟩=>by
  refine ⟨⟨x,haa n (hyx▸y.2)⟩,fun ⟨g,hg⟩ => ?_,rfl⟩
  have:=hcf n;have:=hcf (n+1)
  let _ : Algebra (Fn n) (Fn (n+1)):=(IntermediateField.inclusion (haa n)).toAlgebra
  have:IsScalarTower ℚ (Fn n) (Fn (n+1)):=IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g0:Gal(Fn n/ℚ):=g.restrictNormal (Fn n)
  have hg0:g0∈pmSub n:=by
   rcases hg with h1 | hm1
   ·left;have hg1:g=1:=(autF (n+1)).injective (h1.trans (map_one _).symm)
    have hg01:g0=1:=AlgEquiv.ext fun z=>Subtype.ext (by
     have h:=congrArg Subtype.val (AlgEquiv.restrictNormal_commutes g (Fn n) z)
     change (g0 z).1=(g (algebraMap (Fn n) (Fn (n+1)) z)).1 at h
     rw [hg1,AlgEquiv.one_apply] at h;exact h)
    change autF n g0=1;rw [hg01,map_one]
   ·right
    have hgeq:g=(autF (n+1)).symm (-1):=(autF (n+1)).injective (hm1.trans ((autF (n+1)).apply_symm_apply _).symm)
    have hea:∀ k (h:Gal(Fn k/ℚ)),h=(autF k).symm (-1) → (h ⟨ξ k,IntermediateField.mem_adjoin_simple_self ℚ _⟩).1=(ξ k)⁻¹ := by
     intro k h hheq
     let _ := hck k
     let _ : NumberField (Fn k):=let _ := hd6 k;{}
     have hpos:0 < 3^(k+1):=by positivity
     have:NeZero (3^(k+1)):=⟨hpos.ne'⟩
     have hζ:=IsCyclotomicExtension.zeta_spec (3^(k+1)) ℚ (Fn k)
     obtain ⟨r,-,hr⟩:=hζ.eq_pow_of_pow_eq_one (Subtype.ext (hξ k).pow_eq_one:(⟨ξ k,IntermediateField.mem_adjoin_simple_self ℚ _⟩:Fn k)^(3^(k+1))=1)
     have h1:=autEquivPow_symm_zeta (Fn k)
      (𝒢                                     (n:=3^(k+1)) hpos) (-1)
     obtain ⟨m',hm'⟩:∃ m',3^(k+1)=m'+1:=⟨3^(k+1)-1,by omega⟩
     have hv:((-1:(ZMod (3^(k+1)))ˣ):ZMod (3^(k+1))).val=m':=by
      change (-1:ZMod (3^(k+1))).val=m';rw [hm'];exact 𝔙                m'
     have hinv:h (IsCyclotomicExtension.zeta (3^(k+1)) ℚ (Fn k))=(IsCyclotomicExtension.zeta (3^(k+1)) ℚ (Fn k))⁻¹ := mul_left_cancel₀ (hζ.ne_zero hpos.ne') (by
       rw [mul_inv_cancel₀ (hζ.ne_zero hpos.ne'),hheq,h1,hv,← pow_succ',← hm',hζ.pow_eq_one])
     have h2:h ⟨ξ k,IntermediateField.mem_adjoin_simple_self ℚ _⟩=(⟨ξ k,IntermediateField.mem_adjoin_simple_self ℚ _⟩)⁻¹ := by
      rw [← hr,map_pow,hinv,inv_pow]
     exact congrArg Subtype.val h2
    have hiB:g0=(autF n).symm (-1):=by
     have hξint:IsIntegral ℚ (ξ n):=IsIntegral.tower_top ((hξ n).isIntegral (by positivity))
     let hpb:=IntermediateField.adjoin.powerBasis hξint
     apply AlgEquiv.coe_toAlgHom_injective;refine hpb.algHom_ext ?_
     apply Subtype.ext
     have hl:(g0 ⟨ξ n,IntermediateField.mem_adjoin_simple_self ℚ _⟩).1=(ξ n)⁻¹ := by
      have hc:(g0 ⟨ξ n,IntermediateField.mem_adjoin_simple_self ℚ _⟩).1=(g ⟨ξ n,haa n (IntermediateField.mem_adjoin_simple_self ℚ _)⟩).1 :=
       congrArg Subtype.val (AlgEquiv.restrictNormal_commutes g (Fn n)
        ⟨ξ n,IntermediateField.mem_adjoin_simple_self ℚ _⟩)
      have:(g ⟨ξ n,haa n (IntermediateField.mem_adjoin_simple_self ℚ _)⟩).1=(ξ n)⁻¹ := by
       have:(⟨ξ n,haa n (IntermediateField.mem_adjoin_simple_self ℚ _)⟩:Fn (n+1))=⟨ξ (n+1),IntermediateField.mem_adjoin_simple_self ℚ _⟩^3:=Subtype.ext (hξ_cube n).symm
       rw [this,map_pow];change ((g ⟨ξ (n+1),_⟩).1)^3 = _
       rw [hea (n+1) g hgeq,inv_pow,hξ_cube n]
      exact hc.trans this
     exact hl.trans (hea n _ rfl).symm
    rw [hiB,(autF n).apply_symm_apply]
  have hc:(g ⟨y.1,haa n y.2⟩).1=(g0 y).1 :=
   congrArg Subtype.val (AlgEquiv.restrictNormal_commutes g (Fn n) y).symm
  have hfix:(g0 y).1=y.1:=congrArg Subtype.val (hy ⟨g0,hg0⟩)
  apply Subtype.ext;change (g ⟨x,_⟩).1=x
  have hyeq:(⟨y.1,haa n y.2⟩:Fn (n+1))=⟨x,haa n (hyx▸y.2)⟩:=Subtype.ext hyx
  rw [← hyeq,hc,hfix];exact hyx
 have hbw:∀ {a b:ℕ},a ≤ b → Ln a ≤ Ln b:=fun {a b} hab=>by
  induction hab with
  | refl=>exact le_rfl
  | step _ ih=>exact ih.trans (hO _)
 have haX:∀ n,FiniteDimensional ℚ (Ln n):=fun n=>by
  have:=hd6 n
  exact Module.Finite.equiv (IntermediateField.equivMap
   (IntermediateField.fixedField (pmSub n)) (Fn n).val).toLinearEquiv
 have he8:∀ n,(pmSub n).Normal:=fun n=>⟨fun g hg k=>by
   change autF n (k*g*k⁻¹)=1∨autF n (k*g*k⁻¹) = -1
   have:autF n (k*g*k⁻¹)=autF n g:=by
    rw [map_mul,map_mul,map_inv,mul_comm (autF n k),mul_inv_cancel_right]
   rw [this];exact hg⟩
 have hau:∀ n,IsGalois ℚ (Ln n)∧Nonempty (Gal(Ln n/ℚ) ≃* Multiplicative (ZMod (3^n))):=by
  intro n
  have:=hd6 n;have:=hcf n;have:=he8 n
  let Kn:IntermediateField ℚ (Fn n):=IntermediateField.fixedField (pmSub n)
  have:IsGalois ℚ Kn:=IsGalois.of_fixedField_normal_subgroup (pmSub n)
  let eField:Kn ≃ₐ[ℚ] Ln n:=IntermediateField.equivMap Kn (Fn n).val
  have hgal:IsGalois ℚ (Ln n):=by
   exact IsGalois.of_algEquiv eField
  let eGal1:Gal(Ln n/ℚ) ≃* Gal(Kn/ℚ):={
    toFun:=fun g=>eField.trans (g.trans eField.symm)
    invFun:=fun h=>eField.symm.trans (h.trans eField)
    left_inv:=fun g=>by ext x;simp
    right_inv:=fun h=>by ext x;simp
    map_mul':=fun g₁ g₂=>by ext x;simp [AlgEquiv.mul_apply] }
  have haR:𝒾                   (AlgEquiv.restrictNormalHom Kn:Gal(Fn n/ℚ) →* Gal(Kn/ℚ)):=AlgEquiv.restrictNormalHom_surjective (Fn n)
  have hker:(AlgEquiv.restrictNormalHom Kn:Gal(Fn n/ℚ) →* Gal(Kn/ℚ)).ker=pmSub n:=by
   rw [← IntermediateField.fixingSubgroup_fixedField (pmSub n)]
   ext g
   simp only [MonoidHom.mem_ker,IntermediateField.mem_fixingSubgroup_iff,AlgEquiv.ext_iff]
   exact ⟨fun h x hx=>(AlgEquiv.restrictNormal_commutes g Kn ⟨x,hx⟩).symm.trans (congrArg Subtype.val (h ⟨x,hx⟩)),fun h x=>Subtype.ext ((AlgEquiv.restrictNormal_commutes g Kn x).trans (h x.1 x.2))⟩
  let eGal2:Gal(Kn/ℚ) ≃* (Gal(Fn n/ℚ) ⧸ pmSub n):=(QuotientGroup.quotientKerEquivOfSurjective _ haR).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hker)
  have:NeZero (3^(n+1)):=⟨by positivity⟩
  have:IsCyclic (ZMod (3^(n+1)))ˣ:=ZMod.isCyclic_units_of_prime_pow 3 𝒵               (by decide) (n+1)
  have:IsCyclic Gal(Fn n/ℚ):=isCyclic_of_surjective _ (autF n).symm.surjective
  have hcycQ:IsCyclic (Gal(Fn n/ℚ) ⧸ pmSub n):=isCyclic_of_surjective (QuotientGroup.mk' (pmSub n)) QuotientGroup.mk_surjective
  have hgC:𝓠        Gal(Fn n/ℚ)=2*3^n:=by
   rw [𝓋              (autF n).toEquiv,𝒻                       ,ZMod.card_units_eq_totient,Ĉ                     𝒵               (𝕱            n),Nat.succ_sub_one];ring
  have hfw:𝓠        (pmSub n)=2:=by
   have h1m:(1:(ZMod (3^(n+1)))ˣ) ≠ -1:=fun h=>by
    have hv:=congrArg (fun u:(ZMod (3^(n+1)))ˣ=>(u:ZMod (3^(n+1))).val) h
    have h3:3 ≤ 3^(n+1):=le_self_pow₀ (by norm_num) (Ġ                n)
    have:Fact (1 < 3^(n+1)):=⟨by omega⟩
    obtain ⟨k,hk⟩:∃ k,3^(n+1)=k+1:=⟨3^(n+1)-1,by omega⟩
    change (1:ZMod (3^(n+1))).val=(-1:ZMod (3^(n+1))).val at hv
    rw [𝓾           ,hk,𝔙               ] at hv;omega
   let g1:pmSub n:=⟨(autF n).symm 1,Or.inl ((autF n).apply_symm_apply 1)⟩
   let gm:pmSub n:=⟨(autF n).symm (-1),Or.inr ((autF n).apply_symm_apply (-1))⟩
   classical
   let e2:Bool ≃ pmSub n:={
     toFun:=fun b=>cond b g1 gm
     invFun:=fun g=>if autF n g.1=1 then true else false
     left_inv:=fun b=>by cases b <;> simp [g1,gm,h1m.symm]
     right_inv:=fun ⟨g,hg⟩=>by
      rcases hg with h | h
      ·simp only [h,↓reduceIte,cond_true]
       exact Subtype.ext ((autF n).injective (by simp [g1,h]))
      ·simp only [show autF n g≠1 from h▸h1m.symm,↓reduceIte,cond_false]
       exact Subtype.ext ((autF n).injective (by simp [gm,h])) }
   simpa using (𝓋              e2).symm
  have hgg:𝓠        (Gal(Fn n/ℚ) ⧸ pmSub n)=3^n:=by
   have h:=Subgroup.card_eq_card_quotient_mul_card_subgroup (pmSub n)
   rw [hgC,hfw,mul_comm _ 2] at h;exact 𝓬                         (by norm_num) h.symm
  let ea:=(𝔚                   hgg).toAddEquiv
  let eZ:Multiplicative (ZMod (𝓠        (Gal(Fn n/ℚ) ⧸ pmSub n))) ≃*
    Multiplicative (ZMod (3^n)) :=
   {
    toFun:=fun x=>Multiplicative.ofAdd (ea (Multiplicative.toAdd x))
    invFun:=fun y=>Multiplicative.ofAdd (ea.symm (Multiplicative.toAdd y))
    left_inv:=fun _ => by simp
    right_inv:=fun _ => by simp
    map_mul':=fun x y=>by simp [← ofAdd_add] }
  exact ⟨hgal,⟨eGal1.trans (eGal2.trans ((zmodCyclicMulEquiv hcycQ).symm.trans eZ))⟩⟩
 have hak:∀ n,IsGalois ℚ (Ln n):=fun n=>(hau n).1
 have har:∀ n,Nonempty (Gal(Ln n/ℚ) ≃* Multiplicative (ZMod (3^n))):=fun n=>(hau n).2
 let L:IntermediateField ℚ (AlgebraicClosure ℚ) := ⨆ n:ℕ,Ln n
 have hH:∀ n,Ln n ≤ L:=fun n=>le_iSup Ln n
 have hdir:Directed (· ≤ ·) Ln:=fun i j=>⟨max i j,hbw (le_max_left i j),hbw (le_max_right i j)⟩
 have hcK:∀ x:AlgebraicClosure ℚ,x∈L ↔ ∃ n,x∈Ln n:=by
  let U:IntermediateField ℚ (AlgebraicClosure ℚ):={
    carrier:={x | ∃ n,x∈Ln n}
    add_mem':=fun {a b} ⟨i,hi⟩ ⟨j,hj⟩=>⟨max i j,add_mem (hbw (le_max_left i j) hi) (hbw (le_max_right i j) hj)⟩
    zero_mem':=⟨0,zero_mem _⟩
    mul_mem':=fun {a b} ⟨i,hi⟩ ⟨j,hj⟩=>⟨max i j,mul_mem (hbw (le_max_left i j) hi) (hbw (le_max_right i j) hj)⟩
    one_mem':=⟨0,one_mem _⟩
    algebraMap_mem':=fun q=>⟨0,(Ln 0).algebraMap_mem q⟩
    inv_mem':=fun {a} ⟨i,hi⟩=>⟨i,inv_mem hi⟩ }
  have hLU:L=U:=le_antisymm (iSup_le fun n x hx=>show ∃ k,x∈Ln k from ⟨n,hx⟩)
   (fun x hx=>let ⟨n,hn⟩:=(show ∃ k,x∈Ln k from hx);hH n hn)
  exact fun x=>by rw [hLU];rfl
 have hei:IsGalois ℚ L:=by
  have hni:∀ i,Normal ℚ (Ln i):=fun i=>(hak i).to_normal
  have:Normal ℚ L:=IntermediateField.normal_iSup (h:=hni) ℚ (AlgebraicClosure ℚ) Ln
  exact {}
 obtain ⟨hsc,hproP,hab⟩:=p91 L Ln hH hcK haX hak har hO
 exact ⟨L,Ln,hei,hH,hO,haX,hak,har,rfl,hsc,hproP,hab⟩
lemma not_three_dvd_of_norm_neg_one {d:ℕ} (hd:2 ≤ d) (hsq:Squarefree d)
  {r s:ℚ} (hrs:r^2 - (d:ℚ)*s^2 = -1):¬ (3∣d):=by
 have:Fact (𝓩         3):=⟨𝒵              ⟩
 set den:ℕ:=r.den*s.den
 have hc4:0 < den:=mul_pos r.pos s.pos
 set x:ℤ:=r.num*(s.den:ℤ)
 set y:ℤ:=s.num*(r.den:ℤ)
 set z:ℤ:=(den:ℤ)
 have heqQ:(x:ℚ)^2+(z:ℚ)^2=(d:ℚ)*(y:ℚ)^2:=by
  have hr:(x:ℚ)=r*(z:ℚ):=by
   simp only [x,z,den];push_cast
   calc (r.num:ℚ)*(s.den:ℚ)=(r*(r.den:ℚ))*(s.den:ℚ):=by
         rw [𝕧                 ]
     _ = r*((r.den:ℚ)*(s.den:ℚ)):=by ring
  have hs:(y:ℚ)=s*(z:ℚ):=by
   simp only [y,z,den];push_cast
   calc (s.num:ℚ)*(r.den:ℚ)=(s*(s.den:ℚ))*(r.den:ℚ):=by
         rw [𝕧                 ]
     _ = s*((r.den:ℚ)*(s.den:ℚ)):=by ring
  rw [hr,hs];linear_combination (z:ℚ)^2*hrs
 have heqZ:x^2+z^2=(d:ℤ)*y^2:=by exact_mod_cast heqQ
 have heqN:x.natAbs^2+den^2=d*y.natAbs^2:=by
  have:((x.natAbs^2+den^2:ℕ):ℤ)=((d*y.natAbs^2:ℕ):ℤ):=by
   simp only [𝔶           ,𝓓           ,𝔨           ,Int.natCast_natAbs,sq_abs];exact heqZ
  exact_mod_cast this
 have hfh:0 < x.natAbs^2+den^2:=by positivity
 have heW:y.natAbs≠0:=fun h0=>by simp [h0] at heqN;omega
 have he3:∀ (N:ℕ),∀ a b:ℕ,a^2+b^2=N → 0 < N → Even (padicValNat 3 (a^2+b^2)):=by
  intro N;refine 𝖜                       N fun N ih a b hab hN => ?_
  by_cases h3:3∣a^2+b^2
  ·have h3ab:3∣a∧3∣b:=by
    have hrem:((a % 3)^2 % 3+(b % 3)^2 % 3) % 3=0:=by
     have h0:(a^2+b^2) % 3=0:=Nat.mod_eq_zero_of_dvd h3
     rwa [Nat.add_mod,ĸ           a,ĸ           b] at h0
    have ha3:a % 3 < 3:=𝓲          a (by norm_num)
    have hb3:b % 3 < 3:=𝓲          b (by norm_num)
    rw [𝖞                      ,𝖞                      ]
    rcases (by omega:a % 3=0∨a % 3=1∨a % 3=2) with ha | ha | ha <;>
     rcases (by omega:b % 3=0∨b % 3=1∨b % 3=2) with hb | hb | hb <;>
     simp_all
   obtain ⟨⟨a',rfl⟩,⟨b',rfl⟩⟩:=h3ab
   have hfac:(3*a')^2+(3*b')^2=3^2*(a'^2+b'^2):=by ring
   have hpos':0 < a'^2+b'^2:=by rw [hfac] at hab;omega
   have hlt':a'^2+b'^2 < N:=by rw [← hab,hfac];omega
   rw [hfac,padicValNat.mul (by norm_num) hpos'.ne',padicValNat.prime_pow]
   exact (even_two).add (ih _ hlt' a' b' rfl hpos')
  ·rw [padicValNat.eq_zero_of_not_dvd h3];exact Even.zero
 intro h3d
 have hfJ:Even (padicValNat 3 (d*y.natAbs^2)):=heqN▸he3 _ x.natAbs den rfl hfh
 have hvd:padicValNat 3 d=1:=by
  have hge:1 ≤ padicValNat 3 d:=one_le_padicValNat_of_dvd (by omega) h3d
  have hlt:¬ (2 ≤ padicValNat 3 d):=fun h2=>(by norm_num:¬ IsUnit 3) (hsq 3 (by
    simpa [sq] using dvd_trans (pow_dvd_pow 3 h2) pow_padicValNat_dvd))
  omega
 rw [padicValNat.mul (by omega) (pow_ne_zero 2 heW),hvd,padicValNat.pow] at hfJ
 obtain ⟨t,ht⟩:=hfJ;omega
open scoped IntermediateField in
lemma exists_real_quad_cyclotomic (E:IntermediateField ℚ (AlgebraicClosure ℚ))
  [FiniteDimensional ℚ E] [IsGalois ℚ E]
  (hbm:𝓠        Gal(E/ℚ)=2) (haA:Module.finrank ℚ E=2)
  (tE:Gal(E/ℚ)) (ha6:tE≠1) (hbP:tE^2=1)
  (embC:AlgebraicClosure ℚ →+* ℂ) (hbG:∀ x:E,(embC x.1).im=0)
  (hhb:∃ b:E,b*tE b = -1) :
  ∃ (D:ℕ) (cz:ZMod D → ℤ) (_ : 5 ≤ D),¬ (3∣D)∧(∃ χ:DirichletCharacter ℂ D,χ.IsPrimitive∧χ≠1∧χ (-1)=1∧∀ x:ZMod D,χ x=(cz x:ℂ))∧(∀ n:ℕ,2 ≤ n → ∃ (Zn:IntermediateField ℚ (AlgebraicClosure ℚ)),∃ (_ : FiniteDimensional ℚ Zn) (_ : IsCyclotomicExtension {D*3^n} ℚ Zn)
     (hEZ:E ≤ Zn),
    let _ : NeZero (D*3^n):=⟨mul_ne_zero (by omega) (by positivity)⟩
    ∀ (u:(ZMod (D*3^n))ˣ),
     let σu:Gal(Zn/ℚ):=(IsCyclotomicExtension.autEquivPow Zn
      (𝒢                                     (mul_pos (by omega) (by positivity)))).symm u
     (cz ((u:ZMod (D*3^n)).val:ZMod D)=1 → ∀ x:E,(σu ⟨x.1,hEZ x.2⟩).1=x.1) ∧
     (cz ((u:ZMod (D*3^n)).val:ZMod D) = -1 → ∀ x:E,(σu ⟨x.1,hEZ x.2⟩).1=(tE x).1)):=by
 classical
 obtain ⟨d,hd2,hd_sq,ad,haG,hτ_ad⟩:∃ (d:ℕ),2 ≤ d∧Squarefree d∧∃ ad:E,ad^2=(d:E)∧tE ad = -ad:=by
  obtain ⟨x₀,hx₀⟩:∃ x₀:E,tE x₀≠x₀:=by
   by_contra hall;push Not at hall;exact ha6 (AlgEquiv.ext hall)
  set y:E:=x₀-tE x₀
  have heW:y≠0:=sub_ne_zero.mpr (Ne.symm hx₀)
  have hτy:tE y = -y:=by
   dsimp only [y];rw [map_sub,show tE (tE x₀)=x₀ from AlgEquiv.congr_fun hbP x₀];ring
  have hτ_y2:tE (y^2)=y^2:=by rw [map_pow,hτy,neg_sq]
  have hg8:∃ q:ℚ,algebraMap ℚ E q=y^2:=by
   have hmem:y^2∈IntermediateField.fixedField (⊤ : Subgroup Gal(E/ℚ)):=fun ⟨g,_⟩=>by
    have huniv:({1,tE}:Finset Gal(E/ℚ))=𝓀          :=𝔫                              (𝕢                  _)
      (by rw [𝕌               ,← 𝒻                       ,hbm,Ę                ha6.symm])
    have hgmem:g∈({1,tE}:Finset Gal(E/ℚ)):=by rw [huniv];exact 𝒴               g
    rcases 𝓧.mp                 hgmem with rfl | hg
    ·rfl
    ·rw [Ă.mp                    hg];exact hτ_y2
   rwa [IsGalois.fixedField_top,IntermediateField.mem_bot] at hmem
  obtain ⟨q,hq⟩:=hg8
  have hfC:0 < q:=by
   have hC:(q:ℂ)=(embC y.1)^2:=by
    have:=congrArg (fun w:E=>embC w.1) hq
    simpa [eq_ratCast] using this
   have hre:=congrArg Ć          hC
   rw [sq,𝕽             ,hbG y,mul_zero,sub_zero,Complex.ratCast_re] at hre
   have heE:(embC y.1).re≠0:=fun hr=>heW (Subtype.ext (embC.injective (by
     change embC y.1=embC 0;rw [map_zero];exact 𝖕           hr (hbG y))))
   have:(0:ℝ) < (q:ℝ):=by rw [hre];exact mul_self_pos.mpr heE
   exact_mod_cast this
  set M0:ℕ:=(q.num*(q.den:ℤ)).toNat
  have hdz:(M0:ℚ)=q*(q.den:ℚ)^2:=by
   have hnn:0 ≤ q.num*(q.den:ℤ):=mul_nonneg (Rat.num_nonneg.mpr hfC.le) (𝔏               _)
   have hz:(M0:ℤ)=q.num*(q.den:ℤ):=Ė                   hnn
   have hq':(M0:ℚ)=(q.num:ℚ)*(q.den:ℚ):=by exact_mod_cast hz
   rw [hq',← 𝕧                 ];ring
  have hM0_pos:0 < M0:=by
   by_contra h0;push Not at h0
   have:M0=0:=by omega
   rw [this,𝔯            ] at hdz
   have hc4:(0:ℚ) < (q.den:ℚ)^2:=pow_pos (ķ.mpr            q.pos) 2
   exact (mul_pos hfC hc4).ne' hdz.symm
  obtain ⟨d,s,hds,hd_sq⟩:=Nat.sq_mul_squarefree M0
  have hs_pos:0 < s:=𝒿                  fun h0=>by simp [h0] at hds;omega
  set ad:E:=y*algebraMap ℚ E ((q.den:ℚ)/(s:ℚ))
  have haG:ad^2=(d:E):=by
   dsimp only [ad];rw [mul_pow,← hq,← map_pow,← map_mul]
   have hrat:q*((q.den:ℚ)/(s:ℚ))^2=(d:ℚ):=by
    have hdsQ:(s:ℚ)^2*(d:ℚ)=q*(q.den:ℚ)^2:=by
     rw [← hdz];exact_mod_cast hds
    field_simp [show (s:ℚ)≠0 by positivity];linarith
   rw [hrat];simp
  have hτ_ad:tE ad = -ad:=by
   dsimp only [ad];rw [map_mul,hτy,tE.commutes ((q.den:ℚ)/(s:ℚ))];ring
  have hef:ad≠0:=mul_ne_zero heW (by
   have:((q.den:ℚ)/(s:ℚ))≠0:=div_ne_zero (𝓑.mpr                q.pos.ne') (by positivity)
   exact (map_ne_zero (algebraMap ℚ E)).mpr this)
  have hd2:2 ≤ d:=by
   by_contra hlt;push Not at hlt
   have:d=0∨d=1:=by omega
   rcases this with rfl | rfl
   ·simp at hds;omega
   ·simp only [𝔁           ] at haG
    have:ad=1∨ad = -1:=sq_eq_one_iff.mp haG
    rcases this with h1 | hm1
    ·rw [h1,map_one] at hτ_ad;norm_num at hτ_ad
    ·rw [hm1,map_neg,map_one,neg_neg] at hτ_ad;norm_num at hτ_ad
  exact ⟨d,hd2,hd_sq,ad,haG,hτ_ad⟩
 have hd3:¬ (3∣d):=by
  obtain ⟨b,hcB⟩:=hhb
  have hfV:∀ w:E,tE w=w → ∃ q:ℚ,(q:E)=w:=fun w hw=>by
   have hmem:w∈IntermediateField.fixedField (⊤ : Subgroup Gal(E/ℚ)):=fun ⟨g,_⟩=>by
    have huniv:({1,tE}:Finset Gal(E/ℚ))=𝓀          :=𝔫                              (𝕢                  _)
      (by rw [𝕌               ,← 𝒻                       ,hbm,Ę                ha6.symm])
    have hgmem:g∈({1,tE}:Finset Gal(E/ℚ)):=by rw [huniv];exact 𝒴               g
    rcases 𝓧.mp                 hgmem with rfl | hg
    ·rfl
    ·rw [Ă.mp                    hg];exact hw
   rw [IsGalois.fixedField_top,IntermediateField.mem_bot] at hmem
   exact hmem
  have hef:ad≠0:=fun h0=>by
   rw [h0,zero_pow (by norm_num)] at haG
   exact (𝓑.mpr                (by omega):(d:E)≠0) haG.symm
  obtain ⟨r,hr⟩:=hfV ((b+tE b)/2) (by
   rw [map_div₀,map_add,map_ofNat,show tE (tE b)=b from AlgEquiv.congr_fun hbP b,add_comm])
  obtain ⟨s,hs⟩:=hfV ((b-tE b)/(2*ad)) (by
   rw [map_div₀,map_sub,map_mul,map_ofNat,hτ_ad,show tE (tE b)=b from AlgEquiv.congr_fun hbP b];field_simp [hef];ring)
  have he6:b=(r:E)+(s:E)*ad:=by
   rw [hr,hs];field_simp [hef];ring
  have hτb_eq:tE b=(r:E) - (s:E)*ad:=by
   rw [he6,map_add,map_mul,map_ratCast,map_ratCast,hτ_ad];ring
  have hrs_E:((r^2 - (d:ℚ)*s^2:ℚ):E) = -1:=by
   have hnb:=hcB;rw [hτb_eq,he6] at hnb
   have hcalc:(r:E)^2 - (d:E)*(s:E)^2=((r:E)+(s:E)*ad)*((r:E) - (s:E)*ad):=by
    rw [← haG];ring
   push_cast;rw [hcalc,hnb]
  have hrs:r^2 - (d:ℚ)*s^2 = -1:=(algebraMap ℚ E).injective (by simpa using hrs_E)
  exact MO466795.not_three_dvd_of_norm_neg_one hd2 hd_sq hrs
 obtain ⟨D,cz,hD5,hD3,hD_cases,χ,hprim,hne,heven,hcz⟩:=MO466795.exists_fundamental_even_quad_char hd2 hd_sq hd3
 have hb8:E=ℚ⟮ad.1⟯ := by
  have hle:ℚ⟮ad.1⟯ ≤ E:=by
   rw [IntermediateField.adjoin_le_iff,𝓂                       ];exact ad.2
  have hgJ:Module.finrank ℚ ℚ⟮ad.1⟯ = 2:=by
   let inc:=IntermediateField.inclusion hle
   let _ : Algebra ℚ⟮ad.1⟯ E:=inc.toRingHom.toAlgebra
   have:IsScalarTower ℚ ℚ⟮ad.1⟯ E:=IsScalarTower.of_algebraMap_eq fun _ => rfl
   have hmul:=Module.finrank_mul_finrank ℚ ℚ⟮ad.1⟯ E
   rw [haA] at hmul
   have hne1:Module.finrank ℚ ℚ⟮ad.1⟯ ≠ 1:=fun h1=>by
    have hbot:ℚ⟮ad.1⟯ = ⊥ := by
     have hle_b:(⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ≤ ℚ⟮ad.1⟯ := bot_le
     have:𝔰                   ℚ (AlgebraicClosure ℚ):=AlgebraicClosure.isAlgebraic ℚ
     have:FiniteDimensional ℚ ℚ⟮ad.1⟯ := IntermediateField.adjoin.finiteDimensional
      (𝕎                               (R:=ℚ) ad.1).isIntegral
     exact (IntermediateField.eq_of_le_of_finrank_eq hle_b (by rw [IntermediateField.finrank_bot,h1])).symm
    have:ad.1∈(⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)):=hbot▸IntermediateField.mem_adjoin_simple_self ℚ ad.1
    obtain ⟨q,hq⟩:=IntermediateField.mem_bot.mp this
    have hqE:ad=(q:E):=Subtype.ext hq.symm
    rw [hqE,map_ratCast] at hτ_ad
    have hq0:(q:E)=0:=by linear_combination hτ_ad/2
    rw [hq0] at hqE;rw [hqE,zero_pow (by norm_num)] at haG
    exact (𝓑.mpr                (by omega):(d:E)≠0) haG.symm
   have hdvd:Module.finrank ℚ ℚ⟮ad.1⟯ ∣ 2:=⟨_,hmul.symm⟩
   have hpos:0 < Module.finrank ℚ ℚ⟮ad.1⟯ := 𝕝                     hdvd (by norm_num)
   have hle2:Module.finrank ℚ ℚ⟮ad.1⟯ ≤ 2:=𝓌             (by norm_num) hdvd
   omega
  exact (IntermediateField.eq_of_le_of_finrank_eq hle (hgJ.trans haA.symm)).symm
 have hbQ:∀ n:ℕ,2 ≤ n → ∃ (Zn:IntermediateField ℚ (AlgebraicClosure ℚ)),∃ (_ : FiniteDimensional ℚ Zn) (_ : IsCyclotomicExtension {D*3^n} ℚ Zn)
    (hEZ:E ≤ Zn),
   let _ : NeZero (D*3^n):=⟨mul_ne_zero (by omega) (by positivity)⟩
   ∀ (u:(ZMod (D*3^n))ˣ),
    let σu:Gal(Zn/ℚ):=(IsCyclotomicExtension.autEquivPow Zn
     (𝒢                                     (by positivity))).symm u
    (cz ((u:ZMod (D*3^n)).val:ZMod D)=1 → ∀ x:E,(σu ⟨x.1,hEZ x.2⟩).1=x.1) ∧
    (cz ((u:ZMod (D*3^n)).val:ZMod D) = -1 → ∀ x:E,(σu ⟨x.1,hEZ x.2⟩).1=(tE x).1):=by
  intro n hn2
  have:NeZero D:=⟨by omega⟩
  set m:=D*3^n
  have hE:0 < m:=mul_pos (by omega) (by positivity)
  have:NeZero m:=⟨hE.ne'⟩
  obtain ⟨zm_bar,hzm_bar⟩:=MO466795.exists_primRoot_qbar m hE
  let Zn:IntermediateField ℚ (AlgebraicClosure ℚ):=ℚ⟮zm_bar⟯
  obtain ⟨hZn_fd,hZn_cyc⟩:=MO466795.isCyclotomic_adjoin_primRoot hE hzm_bar
  have:=hZn_fd;have:=hZn_cyc;have:NumberField Zn:={}
  set zZ:Zn:=IsCyclotomicExtension.zeta m ℚ Zn
  have hzZ:IsPrimitiveRoot zZ m:=IsCyclotomicExtension.zeta_spec m ℚ Zn
  set zD:Zn:=zZ^(3^n)
  have hzD:IsPrimitiveRoot zD D:=hzZ.pow hE (by rw [mul_comm])
  let gZ:Zn:=∑ b:(ZMod D)ˣ,(cz b:Zn)*zD^(b:ZMod D).val
  have hfY:gZ^2=(D:Zn):=by
   have hzDC:IsPrimitiveRoot (embC zD.1) D:=hzD.map_of_injective (f:=embC.comp Zn.val.toRingHom)
     (embC.injective.comp Subtype.val_injective)
   obtain ⟨_,hsqC⟩:=MO466795.gaussSum_shift_and_sq D hprim heven hcz hzDC
   apply Subtype.ext;apply embC.injective
   simpa [gZ,map_pow,map_sum,map_mul,map_intCast,map_natCast] using hsqC
  have hσ_gZ:∀ u:(ZMod m)ˣ,(IsCyclotomicExtension.autEquivPow Zn
     (𝒢                                     hE)).symm u gZ =
    (cz ((u:ZMod m).val:ZMod D):Zn)*gZ:=by
   intro u
   have hzDC:IsPrimitiveRoot (embC zD.1) D:=hzD.map_of_injective (f:=embC.comp Zn.val.toRingHom)
     (embC.injective.comp Subtype.val_injective)
   obtain ⟨hshC,_⟩:=MO466795.gaussSum_shift_and_sq D hprim heven hcz hzDC
   set σu:=(IsCyclotomicExtension.autEquivPow Zn
    (𝒢                                     hE)).symm u
   have hσ_zD:σu zD=zD^(u:ZMod m).val:=by
    dsimp only [zD];rw [map_pow,MO466795.autEquivPow_symm_zeta Zn (𝒢                                     hE) u,← pow_mul,mul_comm _ (3^n),pow_mul]
   let ι:Zn →+* ℂ:=embC.comp Zn.val.toRingHom
   apply (embC.injective.comp Subtype.val_injective:𝒹                  ι)
   have h1:=hshC (u:ZMod m).val
   have hl:ι (σu gZ)=∑ b:(ZMod D)ˣ,(cz b:ℂ)*(ι zD^(b:ZMod D).val)^(u:ZMod m).val:=by
    simp only [gZ,map_sum,map_mul,map_intCast,map_pow,hσ_zD,← pow_mul,mul_comm (u:ZMod m).val]
   have hr:ι ((cz ((u:ZMod m).val:ZMod D):Zn)*gZ)=(cz ((u:ZMod m).val:ZMod D):ℂ)*∑ b:(ZMod D)ˣ,(cz b:ℂ)*ι zD^(b:ZMod D).val:=by
    simp only [gZ,map_mul,map_intCast,map_sum,map_pow]
   exact hl.trans (h1.trans hr.symm)
  let sZ:Zn:=if D=d then gZ else gZ/2
  have hiw:sZ^2=(d:Zn):=by
   dsimp only [sZ];split_ifs with hDd
   ·rw [hfY,hDd]
   ·have h4:D=4*d:=hD_cases.resolve_left hDd
    rw [div_pow,hfY,h4];push_cast;ring
  have hfP:sZ.1=ad.1∨sZ.1 = -ad.1:=by
   have h1:sZ.1^2=ad.1^2:=by
    have a1:sZ.1^2=(d:AlgebraicClosure ℚ):=by exact_mod_cast hiw
    have a2:ad.1^2=(d:AlgebraicClosure ℚ):=by exact_mod_cast haG
    exact a1.trans a2.symm
   exact sq_eq_sq_iff_eq_or_eq_neg.mp h1
  have hhQ:ad.1∈Zn:=by
   rcases hfP with h | h
   ·exact h▸sZ.2
   ·have:ad.1 = -sZ.1:=by rw [h,neg_neg]
    rw [this];exact neg_mem sZ.2
  have hEZ:E ≤ Zn:=by
   rw [hb8,IntermediateField.adjoin_le_iff,𝓂                       ];exact hhQ
  refine ⟨Zn,hZn_fd,hZn_cyc,hEZ,fun u => ?_⟩
  set σu:=(IsCyclotomicExtension.autEquivPow Zn
   (𝒢                                     hE)).symm u
  have hσ_sZ:σu sZ=(cz ((u:ZMod m).val:ZMod D):Zn)*sZ:=by
   dsimp only [sZ];split_ifs
   ·exact hσ_gZ u
   ·rw [map_div₀,hσ_gZ u,map_ofNat,mul_div_assoc]
  have hσ_ad:σu ⟨ad.1,hEZ ad.2⟩=(cz ((u:ZMod m).val:ZMod D):Zn)*⟨ad.1,hEZ ad.2⟩:=by
   rcases hfP with h | h
   ·have he:(⟨ad.1,hEZ ad.2⟩:Zn)=sZ:=Subtype.ext h.symm
    rw [he,hσ_sZ]
   ·have he:(⟨ad.1,hEZ ad.2⟩:Zn) = -sZ:=Subtype.ext (by change ad.1 = -sZ.1;rw [h,neg_neg])
    rw [he,map_neg,hσ_sZ,mul_neg]
  have hfH:∀ (f:Gal(E/ℚ)),(σu ⟨ad.1,hEZ ad.2⟩).1=(f ad).1 → ∀ x:E,(σu ⟨x.1,hEZ x.2⟩).1=(f x).1:=by
   intro f hf x
   let incEZ:E →ₐ[ℚ] Zn:=IntermediateField.inclusion hEZ
   have halg:(Zn.val.comp (σu.toAlgHom.comp incEZ))=E.val.comp f.toAlgHom:=by
    have htop:IntermediateField.adjoin ℚ ({ad}:Set E) = ⊤ := by
     ext y;refine ⟨fun _ => trivial,fun _ => ?_⟩
     have hmeq:=IntermediateField.adjoin_map ℚ ({ad}:Set E) E.val
     rw [𝓢                  ,IntermediateField.coe_val,← hb8] at hmeq
     have hy:y.1∈(IntermediateField.adjoin ℚ ({ad}:Set E)).map E.val:=hmeq.symm▸y.2
     obtain ⟨z,hz,hzy⟩:=hy
     exact (show z=y from Subtype.ext hzy)▸hz
    let hpb:=IntermediateField.adjoin.powerBasis
     (𝕎                               (R:=ℚ) ad).isIntegral
    ext y
    have hy:y∈(IntermediateField.adjoin ℚ ({ad}:Set E)).toSubalgebra:=htop.symm▸𝕵              
    have heq_sub:(Zn.val.comp (σu.toAlgHom.comp incEZ)).comp
      (IntermediateField.adjoin ℚ ({ad}:Set E)).val =
      (E.val.comp f.toAlgHom).comp (IntermediateField.adjoin ℚ ({ad}:Set E)).val:=by
     apply hpb.algHom_ext
     have hg:(hpb.gen:E)=ad:=by
      dsimp only [hpb];rw [IntermediateField.adjoin.powerBasis_gen];rfl
     change (σu ⟨(hpb.gen:E).1,hEZ (hpb.gen:E).2⟩).1=(f (hpb.gen:E)).1
     simp only [hg];exact hf
    exact AlgHom.congr_fun heq_sub ⟨y,hy⟩
   exact AlgHom.congr_fun halg x
  exact ⟨fun h1=>hfH 1 (by rw [hσ_ad,h1,Ą           ,one_mul];rfl),fun hm1=>hfH tE (by rw [hσ_ad,hm1,ą           ,Ą           ,neg_one_mul,hτ_ad];rfl)⟩
 exact ⟨D,cz,hD5,hD3,⟨χ,hprim,hne,heven,hcz⟩,hbQ⟩
open scoped IntermediateField in
noncomputable def resFixOf (N:IntermediateField ℚ (AlgebraicClosure ℚ)) [IsGalois ℚ N]
  (U:Subgroup Gal(N/ℚ)) [hUn:U.Normal] :
  Gal(N/ℚ) →* Gal(((IntermediateField.fixedField U).map N.val)/ℚ) :=
 have hle:(IntermediateField.fixedField U).map N.val ≤ N:=by
  rintro _ ⟨z,-,rfl⟩;exact z.2
 {
  toFun:=fun g =>
   have hmap:∀ {x:AlgebraicClosure ℚ}
     (hx:x∈(IntermediateField.fixedField U).map N.val),
     (g ⟨x,hle hx⟩).1∈(IntermediateField.fixedField U).map N.val:=fun {x} hx=>by
    obtain ⟨z,hz,rfl⟩:=hx
    refine ⟨g z,fun u => ?_,rfl⟩
    have h1:g⁻¹ * u.1*g∈U:=by simpa [mul_assoc] using hUn.conj_mem u.1 u.2 g⁻¹
    have h2:(g*(g⁻¹ * u.1*g)) z=g z:=congrArg g (hz ⟨_,h1⟩)
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul] at h2;exact h2
   have hmap':∀ {x:AlgebraicClosure ℚ}
     (hx:x∈(IntermediateField.fixedField U).map N.val),
     (g⁻¹ ⟨x,hle hx⟩).1∈(IntermediateField.fixedField U).map N.val:=fun {x} hx=>by
    obtain ⟨z,hz,rfl⟩:=hx
    refine ⟨g⁻¹ z,fun u => ?_,rfl⟩
    have h1:g*u.1*g⁻¹ ∈ U:=hUn.conj_mem u.1 u.2 g
    have h2:(g⁻¹ * (g*u.1*g⁻¹)) z=g⁻¹ z :=
     congrArg (fun w:N=>g⁻¹ w) (hz ⟨_,h1⟩)
    rw [← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul] at h2;exact h2
   {
    toFun:=fun y=>⟨(g ⟨y.1,hle y.2⟩).1,hmap y.2⟩
    invFun:=fun y=>⟨(g⁻¹ ⟨y.1,hle y.2⟩).1,hmap' y.2⟩
    left_inv:=fun y=>Subtype.ext (by
     change ((g⁻¹ * g) ⟨y.1,hle y.2⟩).1=y.1;simp)
    right_inv:=fun y=>Subtype.ext (by
     change ((g*g⁻¹) ⟨y.1,hle y.2⟩).1=y.1;simp)
    map_mul':=fun a b=>Subtype.ext (show (g (⟨a.1,hle a.2⟩*⟨b.1,hle b.2⟩)).1 = _
     from congrArg Subtype.val (map_mul g ⟨a.1,hle a.2⟩ ⟨b.1,hle b.2⟩))
    map_add':=fun a b=>Subtype.ext (show (g (⟨a.1,hle a.2⟩+⟨b.1,hle b.2⟩)).1 = _
     from congrArg Subtype.val (map_add g ⟨a.1,hle a.2⟩ ⟨b.1,hle b.2⟩))
    commutes':=fun q=>Subtype.ext (show (g (algebraMap ℚ N q)).1 = _
     from congrArg Subtype.val (g.commutes q)) }
  map_one':=by ext;rfl
  map_mul':=fun _ _ => by ext;rfl }
open scoped IntermediateField in
lemma fixOf_props (N:IntermediateField ℚ (AlgebraicClosure ℚ)) [IsGalois ℚ N]
  (U:Subgroup Gal(N/ℚ)) [U.Normal] (hUo:IsOpen (U:Set Gal(N/ℚ))) :
  let F:=(IntermediateField.fixedField U).map N.val
  IsClosed (U:Set Gal(N/ℚ))∧FiniteDimensional ℚ F∧IsGalois ℚ F∧(∀ g:Gal(N/ℚ),(∀ y:F,resFixOf N U g y=y) ↔ g∈U)∧𝒾                   (resFixOf N U)∧Nonempty (Gal(F/ℚ) ≃* (Gal(N/ℚ) ⧸ U)):=by
 have hle:(IntermediateField.fixedField U).map N.val ≤ N:=by
  rintro _ ⟨z,-,rfl⟩;exact z.2
 have hUc:IsClosed (U:Set Gal(N/ℚ)):=U.isClosed_of_isOpen hUo
 let F0:=IntermediateField.fixedField U
 have hdU:F0.fixingSubgroup=U:=InfiniteGalois.fixingSubgroup_fixedField ⟨U,hUc⟩
 have hfd0:FiniteDimensional ℚ F0:=(InfiniteGalois.isOpen_iff_finite F0).mp (hdU.symm▸hUo)
 let eqv:F0 ≃ₐ[ℚ] F0.map N.val:=IntermediateField.equivMap F0 N.val
 have hfd:FiniteDimensional ℚ (F0.map N.val):=Module.Finite.equiv eqv.toLinearEquiv
 have hbot:IntermediateField.fixedField (resFixOf N U).range = ⊥ := by
  rw [eq_bot_iff];intro y hy
  obtain ⟨z,-,hzy⟩:=y.2
  have hfG:z∈IntermediateField.fixedField (⊤ : Subgroup Gal(N/ℚ)):=fun ⟨g,_⟩=>by
   have h1:((resFixOf N U g) y).1=y.1 :=
    congrArg Subtype.val (hy ⟨resFixOf N U g,g,rfl⟩)
   apply Subtype.ext;change (g z).1=z.1
   rw [show z=⟨y.1,hle y.2⟩ from Subtype.ext hzy];simpa [resFixOf] using h1
  have hft:IntermediateField.fixedField (⊤ : Subgroup Gal(N/ℚ)) = ⊥ := by
   rw [← IntermediateField.fixingSubgroup_bot,InfiniteGalois.fixedField_fixingSubgroup]
  rw [hft] at hfG
  obtain ⟨q,hq⟩:=IntermediateField.mem_bot.mp hfG
  exact IntermediateField.mem_bot.mpr ⟨q,Subtype.ext (by rw [← hzy,← hq];rfl)⟩
 have hgal:IsGalois ℚ (F0.map N.val):=by
  rw [← isGalois_iff_isGalois_bot,← hbot]
  exact IsGalois.of_fixed_field (F0.map N.val) (resFixOf N U).range
 have _ : Normal ℚ F0:=Normal.of_algEquiv eqv.symm
 have hcI:∀ g:Gal(N/ℚ),(∀ y:F0.map N.val,resFixOf N U g y=y) ↔ g∈U:=by
  intro g
  have hmemU:g∈U ↔ ∀ z∈F0,g z=z:=by
   rw [← hdU];exact IntermediateField.mem_fixingSubgroup_iff F0 g
  rw [hmemU]
  refine ⟨fun h z hz=>Subtype.ext (by
   have h1:((resFixOf N U g) ⟨z.1,z,hz,rfl⟩).1=z.1 :=
    congrArg Subtype.val (h ⟨z.1,z,hz,rfl⟩)
   simpa [resFixOf] using h1),fun h y => ?_⟩
  obtain ⟨z,hz,hzy⟩:=y.2;apply Subtype.ext
  dsimp only [resFixOf,MonoidHom.coe_mk,OneHom.coe_mk,AlgEquiv.coe_mk,Equiv.coe_fn_mk]
  rw [show (⟨y.1,hle y.2⟩:N)=z from Subtype.ext hzy.symm,h z hz];exact hzy
 have hf0:𝒾                   (resFixOf N U):=fun σ=>by
  let σ0:Gal(F0/ℚ):=eqv.trans (σ.trans eqv.symm)
  obtain ⟨g,hg⟩:=AlgEquiv.restrictNormalHom_surjective N σ0
  refine ⟨g,AlgEquiv.ext fun y=>Subtype.ext ?_⟩
  obtain ⟨z,hz,hzy⟩:=y.2
  have h2:((algebraMap F0 N) ((AlgEquiv.restrictNormalHom F0 g) ⟨z,hz⟩)).1=(g z).1 :=
   congrArg Subtype.val (AlgEquiv.restrictNormal_commutes g F0 ⟨z,hz⟩)
  rw [hg] at h2
  dsimp only [resFixOf,MonoidHom.coe_mk,OneHom.coe_mk,AlgEquiv.coe_mk,Equiv.coe_fn_mk]
  rw [show (⟨y.1,hle y.2⟩:N)=z from Subtype.ext hzy.symm,← h2]
  change (eqv (σ0 ⟨z,hz⟩)).1=(σ y).1
  simp [σ0,show eqv ⟨z,hz⟩=y from Subtype.ext hzy]
 have heI:(resFixOf N U).ker=U:=by
  ext g;simp only [MonoidHom.mem_ker,AlgEquiv.ext_iff];exact hcI g
 exact ⟨hUc,hfd,hgal,hcI,hf0,⟨((QuotientGroup.quotientMulEquivOfEq heI).symm.trans
   (QuotientGroup.quotientKerEquivOfSurjective (resFixOf N U) hf0)).symm⟩⟩
private noncomputable def p92 {A B C:Type*} [Group A] [Group B] [Group C]
  (f:A →* B) (g:A →* C) (hf:𝒾                   f) (hg:𝒾                   g)
  (hk:f.ker=g.ker):B ≃* C :=
 (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
  ((QuotientGroup.quotientMulEquivOfEq hk).trans
   (QuotientGroup.quotientKerEquivOfSurjective g hg))
open scoped IntermediateField in
lemma exists_dihedral_tower_of_semidirect
  (L K N:IntermediateField ℚ (AlgebraicClosure ℚ))
  [IsGalois ℚ L] [IsGalois ℚ K] [IsGalois ℚ N]
  (hdW:∀ a b:Gal(L/ℚ),a*b=b*a)
  (Ln:ℕ → IntermediateField ℚ (AlgebraicClosure ℚ))
  (hH:∀ n,Ln n ≤ L) (hO:∀ n,Ln n ≤ Ln (n+1))
  (haX:∀ n,FiniteDimensional ℚ (Ln n)) (hak:∀ n,IsGalois ℚ (Ln n))
  (har:∀ n,Nonempty (Gal(Ln n/ℚ) ≃* Multiplicative (ZMod (3^n))))
  (invAut:MulAut Gal(L/ℚ)) (haU:∀ σ:Gal(L/ℚ),invAut σ=σ⁻¹)
  (hbK:invAut*invAut=1)
  (φ:Gal(K/ℚ) →* MulAut Gal(L/ℚ))
  (e:Gal(N/ℚ) →* (Gal(L/ℚ) ⋊[φ] Gal(K/ℚ)))
  (hhz:Function.Bijective e)
  (hc9:Continuous (fun g:Gal(N/ℚ)=>(e g).left))
  (UE:Subgroup Gal(N/ℚ)) [hbe:UE.Normal] (haN:IsOpen (UE:Set Gal(N/ℚ)))
  (hφ_in:∀ g:Gal(N/ℚ),g∈UE → φ (e g).right=1)
  (hφ_out:∀ g:Gal(N/ℚ),g∉UE → φ (e g).right=invAut)
  (hφ_keep:∀ (n:ℕ) (h:Gal(K/ℚ)){σ:Gal(L/ℚ)},σ∈((Ln n).comap L.val).fixingSubgroup → (φ h) σ∈((Ln n).comap L.val).fixingSubgroup)
  (tE:Gal(((IntermediateField.fixedField UE).map N.val)/ℚ)) (ha6:tE≠1) :
  let E:=(IntermediateField.fixedField UE).map N.val
  ∃ (M:ℕ → IntermediateField ℚ (AlgebraicClosure ℚ)),(∀ k,FiniteDimensional ℚ (M k))∧(∀ k,IsGalois ℚ (M k))∧(∀ k,M k ≤ M (k+1))∧∃ (hEM:∀ k,E ≤ M k),(∀ k,Nonempty
     ((@AlgEquiv ↥E ↥(M k) ↥(M k) _ _ _ (IntermediateField.inclusion (hEM k)).toAlgebra
       (IntermediateField.inclusion (hEM k)).toAlgebra) ≃*
      Multiplicative (ZMod (3^k)))) ∧
    (∀ (k:ℕ) (g h:Gal(M k/ℚ)),(∀ x:E,(g ⟨x.1,hEM k x.2⟩).1=(tE x).1) → (∀ x:E,(h ⟨x.1,hEM k x.2⟩).1=x.1) → g*h*g⁻¹ = h⁻¹):=by
 intro E
 have _ := haU
 let fixOf:Subgroup Gal(N/ℚ) → IntermediateField ℚ (AlgebraicClosure ℚ):=fun U=>(IntermediateField.fixedField U).map N.val
 let resFix:∀ (U:Subgroup Gal(N/ℚ)) [U.Normal],Gal(N/ℚ) →* Gal(fixOf U/ℚ):=fun U _ => resFixOf N U
 have haY:=(fixOf_props N UE haN).2.2.2.1
 let LnL:ℕ → IntermediateField ℚ L:=fun n=>(Ln n).comap L.val
 let Un:ℕ → Subgroup Gal(L/ℚ):=fun n=>(LnL n).fixingSubgroup
 have hap:∀ n,IsOpen (Un n:Set Gal(L/ℚ))∧∃ (_ : (Un n).Normal),Nonempty ((Gal(L/ℚ) ⧸ Un n) ≃* Multiplicative (ZMod (3^n))):=fun n=>by
  have:=haX n;have:=hak n
  let eqv:Ln n ≃ₐ[ℚ] LnL n:={
    toFun:=fun x=>⟨⟨x.1,hH n x.2⟩,x.2⟩,invFun:=fun y=>⟨y.1.1,y.2⟩,
    left_inv:=fun _ => rfl,right_inv:=fun _ => rfl,
    map_mul':=fun _ _ => rfl,map_add':=fun _ _ => rfl,commutes':=fun _ => rfl }
  have:FiniteDimensional ℚ (LnL n):=Module.Finite.equiv eqv.toLinearEquiv
  have:Normal ℚ (LnL n):=Normal.of_algEquiv eqv
  let res:Gal(L/ℚ) →* Gal(LnL n/ℚ):=AlgEquiv.restrictNormalHom (LnL n)
  have hker:res.ker=Un n:=by
   ext g;simp only [MonoidHom.mem_ker,Un,IntermediateField.mem_fixingSubgroup_iff,AlgEquiv.ext_iff]
   exact ⟨fun h x hx=>(AlgEquiv.restrictNormal_commutes g (LnL n) ⟨x,hx⟩).symm.trans
     (congrArg Subtype.val (h ⟨x,hx⟩)),
    fun h x=>Subtype.ext ((AlgEquiv.restrictNormal_commutes g (LnL n) x).trans (h x.1 x.2))⟩
  have hn':(Un n).Normal:=hker▸res.normal_ker
  let eG:Gal(LnL n/ℚ) ≃* Gal(Ln n/ℚ):={
    toFun:=fun g=>eqv.trans (g.trans eqv.symm),
    invFun:=fun h=>eqv.symm.trans (h.trans eqv),
    left_inv:=fun _ => by ext;rfl,right_inv:=fun _ => by ext;rfl,
    map_mul':=fun _ _ => by ext;rfl }
  exact ⟨IntermediateField.fixingSubgroup_isOpen (LnL n),hn',⟨((QuotientGroup.quotientMulEquivOfEq hker).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective res
     (AlgEquiv.restrictNormalHom_surjective L))).trans (eG.trans (har n).some)⟩⟩
 let Vn:ℕ → Subgroup Gal(N/ℚ):=fun n=>{
   carrier:={g | (e g).left∈Un n∧g∈UE}
   one_mem':=⟨by simp [(Un n).one_mem],UE.one_mem⟩
   mul_mem':=fun {a b} ha hb=>⟨by
    rw [map_mul,SemidirectProduct.mul_left]
    exact (Un n).mul_mem ha.1 (hφ_keep n (e a).right hb.1),UE.mul_mem ha.2 hb.2⟩
   inv_mem':=fun {a} ha=>⟨by
    rw [map_inv,SemidirectProduct.inv_left]
    exact hφ_keep n (e a).right⁻¹ ((Un n).inv_mem ha.1),UE.inv_mem ha.2⟩ }
 have hbb:∀ n,(Vn n).Normal:=fun n=>⟨fun g hg k=>⟨by
  simp only [map_mul,map_inv,SemidirectProduct.mul_left,SemidirectProduct.inv_left,SemidirectProduct.mul_right,hφ_in g hg.2,mul_one]
  have _ := hbK
  have hc:(φ (e k).right) ((φ (e k).right)⁻¹ (e k).left)=(e k).left:=MulEquiv.apply_symm_apply (φ (e k).right) _
  rw [hc,hdW ((e k).left),mul_inv_cancel_right]
  exact hφ_keep n (e k).right hg.1,hbe.conj_mem g hg.2 k⟩⟩
 have hbf:∀ n,IsOpen (Vn n:Set Gal(N/ℚ)):=fun n=>((hap n).1.preimage hc9).inter haN
 let M:ℕ → IntermediateField ℚ (AlgebraicClosure ℚ):=fun n=>fixOf (Vn n)
 have hgF:∀ n,FiniteDimensional ℚ (M n):=fun n =>
  have:=hbb n;(fixOf_props N (Vn n) (hbf n)).2.1
 have h7:∀ n,IsGalois ℚ (M n):=fun n =>
  have:=hbb n;(fixOf_props N (Vn n) (hbf n)).2.2.1
 have hEM:∀ n,E ≤ M n:=fun n x ⟨z,hz,hzx⟩=>⟨z,fun u=>hz ⟨u.1,u.2.2⟩,hzx⟩
 have haj:∀ n,M n ≤ M (n+1):=fun n x ⟨z,hz,hzx⟩=>⟨z,fun u=>hz ⟨u.1,⟨fun y=>u.2.1 ⟨y.1,hO n y.2⟩,u.2.2⟩⟩,hzx⟩
 have haf:∀ n,Nonempty
   ((@AlgEquiv ↥E ↥(M n) ↥(M n) _ _ _ (IntermediateField.inclusion (hEM n)).toAlgebra
     (IntermediateField.inclusion (hEM n)).toAlgebra) ≃*
    Multiplicative (ZMod (3^n))):=fun n=>by
  have:=hbb n;have:=(hap n).2.1;have:=h7 n
  let _ : Algebra E (M n):=(IntermediateField.inclusion (hEM n)).toAlgebra
  have fp:=fixOf_props N (Vn n) (hbf n)
  let leftQ:UE →* (Gal(L/ℚ) ⧸ Un n):={
    toFun:=fun g=>QuotientGroup.mk (e g.1).left
    map_one':=by simp
    map_mul':=fun a b=>by
     change QuotientGroup.mk (e (a.1*b.1)).left = _
     rw [map_mul,SemidirectProduct.mul_left,hφ_in a.1 a.2,MulAut.one_apply,QuotientGroup.mk_mul] }
  have hcj:𝒾                   leftQ:=fun q=>by
   obtain ⟨σ,rfl⟩:=QuotientGroup.mk_surjective q
   obtain ⟨g,hg⟩:=hhz.2 (SemidirectProduct.inl σ)
   have hgUE:g∈UE:=by
    by_contra hnot
    have h1:=hφ_out g hnot
    rw [hg,SemidirectProduct.right_inl,map_one] at h1
    have:=(hap 1).2.1
    obtain ⟨τ,hτ⟩:=(hap 1).2.2.some.surjective (Multiplicative.ofAdd 1)
    obtain ⟨s,rfl⟩:=QuotientGroup.mk_surjective τ
    have hs1:invAut s=s:=by rw [← h1];rfl
    rw [haU] at hs1
    have h2:(Multiplicative.ofAdd (1:ZMod 3))^2=1:=by
     rw [← hτ,← map_pow,← QuotientGroup.mk_pow,sq,show s*s=1 from eq_inv_iff_mul_eq_one.mp hs1.symm,QuotientGroup.mk_one,map_one]
    exact (by decide:(Multiplicative.ofAdd (1:ZMod 3))^2≠1) h2
   exact ⟨⟨g,hgUE⟩,by simp [leftQ,hg]⟩
  let resME:UE →* Gal(M n/E):={
    toFun:=fun g =>
     {
      (resFix (Vn n) g.1).toRingEquiv with
      commutes':=fun x=>Subtype.ext (by
       have h1:(resFix UE g.1 x).1=x.1:=congrArg Subtype.val ((haY g.1).mpr g.2 x)
       have h2:(resFix (Vn n) g.1 ⟨x.1,hEM n x.2⟩).1=(resFix UE g.1 x).1:=by
        simp [resFix,resFixOf]
       exact h2.trans h1) }
    map_one':=by ext;rfl
    map_mul':=fun _ _ => by ext;rfl }
  have hco:𝒾                   resME:=fun σ=>by
   obtain ⟨g,hgres⟩:=fp.2.2.2.2.1 (σ.restrictScalars ℚ)
   have hgUE:g∈UE:=(haY g).mp fun x=>Subtype.ext (by
    have h1:(resFix (Vn n) g ⟨x.1,hEM n x.2⟩).1=x.1:=by
     rw [hgres];exact congrArg Subtype.val (σ.commutes x)
    simpa [resFix,resFixOf] using h1)
   exact ⟨⟨g,hgUE⟩,AlgEquiv.ext fun y=>congrArg (· y) hgres⟩
  have hkers:resME.ker=leftQ.ker:=by
   ext g
   simp only [MonoidHom.mem_ker,leftQ,MonoidHom.coe_mk,OneHom.coe_mk,QuotientGroup.eq_one_iff]
   exact ⟨fun h=>(fp.2.2.2.1 g.1 |>.mp fun y=>AlgEquiv.congr_fun h y).1,fun h=>AlgEquiv.ext fun y=>(fp.2.2.2.1 g.1).mpr ⟨h,g.2⟩ y⟩
  exact ⟨(p92 resME leftQ hco hcj hkers).trans
   (hap n).2.2.some⟩
 have hbC:∀ (n:ℕ) (g h:Gal(M n/ℚ)),(∀ x:E,(g ⟨x.1,hEM n x.2⟩).1=(tE x).1) → (∀ x:E,(h ⟨x.1,hEM n x.2⟩).1=x.1) → g*h*g⁻¹ = h⁻¹ := by
  intro n g h hgE hhE
  have:=hbb n;have:=h7 n
  have fp:=fixOf_props N (Vn n) (hbf n)
  obtain ⟨gN,rfl⟩:=fp.2.2.2.2.1 g
  obtain ⟨hN,rfl⟩:=fp.2.2.2.2.1 h
  have hf4:hN∈UE:=(haY hN).mp fun x=>Subtype.ext (by
   simpa [resFix,resFixOf] using hhE x)
  have hdT:gN∉UE:=fun hmem=>ha6 (AlgEquiv.ext fun x=>Subtype.ext (by
   have h1:=congrArg Subtype.val ((haY gN).mpr hmem x)
   have h2:(resFix (Vn n) gN ⟨x.1,hEM n x.2⟩).1=(resFix UE gN x).1:=by
    simp [resFix,resFixOf]
   exact (hgE x).symm.trans (h2.trans h1)))
  have hfa:gN*hN*gN⁻¹ * hN∈Vn n:=by
   refine ⟨?_,UE.mul_mem (hbe.conj_mem hN hf4 gN) hf4⟩
   have hmap:(e (gN*hN*gN⁻¹ * hN)).left=1:=by
    simp only [map_mul,map_inv,SemidirectProduct.mul_left,SemidirectProduct.inv_left,SemidirectProduct.mul_right,SemidirectProduct.inv_right,hφ_out gN hdT,hφ_in hN hf4,mul_one,mul_inv_cancel,MulAut.one_apply]
    have hc:invAut (invAut⁻¹ (e gN).left)=(e gN).left:=MulEquiv.apply_symm_apply invAut _
    rw [hc,haU,hdW (e gN).left,mul_inv_cancel_right,inv_mul_cancel]
   rw [hmap];exact (Un n).one_mem
  have htriv:resFix (Vn n) (gN*hN*gN⁻¹ * hN)=1:=AlgEquiv.ext ((fp.2.2.2.1 _).mpr hfa)
  simp only [map_mul,map_inv] at htriv
  exact eq_inv_of_mul_eq_one_left htriv
 exact ⟨M,hgF,h7,haj,hEM,haf,hbC⟩
end
end MO466795
open scoped IntermediateField
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466795.main) := by
 classical
 intro hmain
 obtain ⟨L,Ln,hei,hH,hO,haX,hak,har,hL_sup,hL_sc,hL_proP,hdW⟩:=MO466795.exists_Z3_extension
 obtain ⟨ζ5,hζ5⟩:=MO466795.exists_primRoot_qbar 5 (by norm_num)
 let K:IntermediateField ℚ (AlgebraicClosure ℚ):=ℚ⟮ζ5⟯
 obtain ⟨hK_fd,hK_cyc⟩:=MO466795.isCyclotomic_adjoin_primRoot (by norm_num) hζ5
 have hip:IsGalois ℚ K:=IsCyclotomicExtension.isGalois {5} ℚ K
 have hiy:Finite Gal(K/ℚ):=inferInstance
 let _ : TopologicalSpace (ZMod 5)ˣ := ⊥
 have _ : DiscreteTopology (ZMod 5)ˣ:=⟨rfl⟩
 have _ : DiscreteTopology Gal(K/ℚ):=Finite.instDiscreteTopology
 let autK:Gal(K/ℚ) ≃* (ZMod 5)ˣ:=IsCyclotomicExtension.autEquivPow K (𝒢                                     (by norm_num))
 have hhj:𝓠        Gal(K/ℚ)=4:=by
  rw [𝓋              autK.toEquiv,𝒻                       ];decide
 have hhw:(𝓠        Gal(K/ℚ)).Coprime 3:=by rw [hhj];decide
 let invAut:MulAut Gal(L/ℚ):={
   toFun:=fun σ=>σ⁻¹
   invFun:=fun σ=>σ⁻¹
   left_inv:=inv_inv
   right_inv:=inv_inv
   map_mul':=fun σ τ=>by rw [mul_inv_rev,hdW τ⁻¹ σ⁻¹] }
 have hbK:invAut*invAut=1:=MulEquiv.ext fun σ=>inv_inv σ
 let φ5:(ZMod 5)ˣ →* MulAut Gal(L/ℚ):={
   toFun:=fun u=>if u^2=1 then 1 else invAut
   map_one':=by simp
   map_mul':=fun u v=>by
    have hcase:∀ a b:(ZMod 5)ˣ,((a*b)^2=1 ↔ (a^2=1 ↔ b^2=1)):=by decide
    by_cases hu:u^2=1 <;> by_cases hv:v^2=1
    ·rw [if_pos hu,if_pos hv,if_pos ((hcase u v).mpr (iff_of_true hu hv)),one_mul]
    ·rw [if_pos hu,if_neg hv,if_neg (fun h=>hv (((hcase u v).mp h).mp hu)),one_mul]
    ·rw [if_neg hu,if_pos hv,if_neg (fun h=>hu (((hcase u v).mp h).mpr hv)),mul_one]
    ·rw [if_neg hu,if_neg hv,if_pos ((hcase u v).mpr (iff_of_false hu hv)),hbK] }
 let φ:Gal(K/ℚ) →* MulAut Gal(L/ℚ):=φ5.comp autK.toMonoidHom
 have hK_disc:DiscreteTopology Gal(K/ℚ):=by
  rw [discreteTopology_iff_isOpen_singleton_one]
  have h1:({(1:Gal(K/ℚ))}:Set Gal(K/ℚ))=((⊤ : IntermediateField ℚ K).fixingSubgroup:Set Gal(K/ℚ)):=by
   ext g;simp [AlgEquiv.ext_iff]
  rw [h1];exact IntermediateField.fixingSubgroup_isOpen ⊤
 have hφ_cont:Continuous (fun x:Gal(K/ℚ) × Gal(L/ℚ)=>φ x.1 x.2):=by
  rw [continuous_prod_of_discrete_left]
  intro h;dsimp only [φ,φ5,MonoidHom.comp_apply,MonoidHom.coe_mk,OneHom.coe_mk]
  split_ifs
  ·exact continuous_id
  ·exact continuous_inv
 obtain ⟨N,hN_gal,⟨e⟩⟩:=hmain 3 𝒵               L K hei hip hL_sc hL_proP hiy hhw φ hφ_cont
 let G:=Gal(L/ℚ) ⋊[φ] Gal(K/ℚ)
 let _ : TopologicalSpace G:=TopologicalSpace.induced SemidirectProduct.equivProd inferInstance
 let rightHom:Gal(N/ℚ) →* (ZMod 5)ˣ:=autK.toMonoidHom.comp (SemidirectProduct.rightHom.comp e.toMonoidHom)
 have haI:𝒾                   rightHom:=autK.surjective.comp (SemidirectProduct.rightHom_surjective.comp e.surjective)
 have hbq:Continuous rightHom:=by
  have hc1:Continuous (fun x:G=>x.right):=continuous_snd.comp (continuous_induced_dom:Continuous (fun x:G=>(x.left,x.right)))
  have hc2:Continuous (autK:Gal(K/ℚ) → (ZMod 5)ˣ):=continuous_of_discreteTopology
  exact hc2.comp (hc1.comp e.continuous)
 have:𝔰                   ℚ (AlgebraicClosure ℚ):=AlgebraicClosure.isAlgebraic ℚ
 let embC:AlgebraicClosure ℚ →ₐ[ℚ] ℂ:=IsAlgClosed.lift
 have hh:∀ z:AlgebraicClosure ℚ,∃ w:AlgebraicClosure ℚ,embC w=star (embC z):=by
  intro z
  let p:Polynomial ℚ:=minpoly ℚ z
  have hroot:𝔸                (star (embC z)) p=0:=by
   have h1:𝔸                (embC z) p=0:=by
    rw [Ő                            ,minpoly.aeval ℚ z,map_zero]
   have h2:=congrArg (starRingEnd ℂ) h1
   simp only [𝓫                   ,Polynomial.eval₂_eq_sum_range,map_sum,map_mul,map_pow,map_zero] at h2 ⊢
   rw [← h2];refine 𝒥                rfl fun i _ => ?_
   congr 1;simp [eq_ratCast]
  have hha:p≠0:=minpoly.ne_zero (𝕔                             z)
  have hsplits:(p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits:=IsAlgClosed.splits _
  have hhx:(p.map (algebraMap ℚ ℂ))=(p.map (algebraMap ℚ (AlgebraicClosure ℚ))).map embC.toRingHom:=by
   rw [ł                 ];congr 1;ext q;exact (embC.commutes q).symm
  have hbB:star (embC z)∈((p.map (algebraMap ℚ (AlgebraicClosure ℚ))).map embC.toRingHom).roots:=by
   rw [← hhx,𝕓                    (ŀ                      hha),𝔞.def                ,𝓯                  ,← 𝓫                   ];exact hroot
  rw [hsplits.eq_prod_roots_of_monic ((minpoly.monic (𝕔                             z)).map _),Ł                           ,Ś               ] at hbB
  simp only [Function.comp_def,Ŀ                 ,Ń               ,ń               ] at hbB
  let ms:Multiset (Polynomial ℂ):=ś            (fun a=>𝒬           -𝒞            (embC a))
   (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots
  have h0not:(0:Polynomial ℂ)∉ms:=fun h0=>by
   obtain ⟨w,-,hw⟩:=Ċ.mp                h0;exact 𝔱                          (embC w) hw
  change star (embC z)∈ms.prod.roots at hbB
  rw [Ľ                              ms h0not] at hbB
  rw [ř                ] at hbB
  obtain ⟨_,hqm,hqr⟩:=hbB
  obtain ⟨w,-,rfl⟩:=Ċ.mp                hqm
  rw [ľ                       ,Ř                     ] at hqr
  exact ⟨w,hqr.symm⟩
 let conjQ:Gal(AlgebraicClosure ℚ/ℚ):={
   toFun:=fun z=>(hh z).choose
   invFun:=fun z=>(hh z).choose
   left_inv:=fun z=>embC.injective (by
    change embC (hh (hh z).choose).choose=embC z
    rw [(hh _).choose_spec,(hh z).choose_spec,star_star])
   right_inv:=fun z=>embC.injective (by
    change embC (hh (hh z).choose).choose=embC z
    rw [(hh _).choose_spec,(hh z).choose_spec,star_star])
   map_mul':=fun a b=>embC.injective (by
    change embC (hh (a*b)).choose=embC ((hh a).choose*(hh b).choose)
    rw [(hh (a*b)).choose_spec,map_mul,map_mul,(hh a).choose_spec,(hh b).choose_spec,star_mul,mul_comm])
   map_add':=fun a b=>embC.injective (by
    change embC (hh (a+b)).choose=embC ((hh a).choose+(hh b).choose)
    rw [(hh (a+b)).choose_spec,map_add,map_add,(hh a).choose_spec,(hh b).choose_spec,star_add])
   commutes':=fun q=>embC.injective (by
    change embC (hh _).choose=embC _
    rw [(hh _).choose_spec,embC.commutes,eq_ratCast,star_ratCast]) }
 let conjN:Gal(N/ℚ):=conjQ.restrictNormal N
 have haW:∀ x:N,embC (conjN x).1=star (embC x.1):=fun x=>by
  have hc:(conjN x).1=conjQ x.1:=AlgEquiv.restrictNormal_commutes conjQ N x
  rw [hc];exact (hh x.1).choose_spec
 have hd4:conjN^2=1:=by
  ext x;apply embC.injective
  change embC (conjN (conjN x)).1=embC x.1
  rw [haW,haW,star_star]
 have hcC:(rightHom conjN)^2=1:=by rw [← map_pow,hd4,map_one]
 let UQ:Subgroup Gal(N/ℚ):=rightHom.ker
 let sqHom:(ZMod 5)ˣ →* (ZMod 5)ˣ:={ toFun:=fun u=>u^2,map_one':=one_pow 2,map_mul':=fun a b=>mul_pow a b 2 }
 let UE:Subgroup Gal(N/ℚ):=(sqHom.comp rightHom).ker
 have hd9:UQ ≤ UE:=fun g hg=>by
  change (rightHom g)^2=1;rw [show rightHom g=1 from hg,one_pow]
 have hfb:IsOpen (UQ:Set Gal(N/ℚ)):=(isOpen_discrete ({1}:Set (ZMod 5)ˣ)).preimage hbq
 have haN:IsOpen (UE:Set Gal(N/ℚ)):=(isOpen_discrete ({1}:Set (ZMod 5)ˣ)).preimage
   ((continuous_of_discreteTopology (f:=sqHom)).comp hbq)
 have heX:UQ.Normal:=rightHom.normal_ker
 have hbe:UE.Normal:=(sqHom.comp rightHom).normal_ker
 let fixOf:Subgroup Gal(N/ℚ) → IntermediateField ℚ (AlgebraicClosure ℚ):=fun U=>(IntermediateField.fixedField U).map N.val
 have hbv:∀ U,fixOf U ≤ N:=fun U x ⟨z,_,hzx⟩=>hzx▸z.2
 let resFix:∀ (U:Subgroup Gal(N/ℚ)) [U.Normal],Gal(N/ℚ) →* Gal(fixOf U/ℚ):=fun U _ => MO466795.resFixOf N U
 have hbE:∀ (U:Subgroup Gal(N/ℚ)) [U.Normal],IsOpen (U:Set Gal(N/ℚ)) → IsClosed (U:Set Gal(N/ℚ))∧FiniteDimensional ℚ (fixOf U)∧IsGalois ℚ (fixOf U)∧(∀ g:Gal(N/ℚ),(∀ y:fixOf U,resFix U g y=y) ↔ g∈U)∧𝒾                   (resFix U)∧Nonempty (Gal(fixOf U/ℚ) ≃* (Gal(N/ℚ) ⧸ U)):=fun U _ hUo=>MO466795.fixOf_props N U hUo
 have:=heX;have:=hbe
 obtain ⟨_,hQ_fd,hQ_gal,hfI,_,⟨eGalQ⟩⟩:=hbE UQ hfb
 obtain ⟨_,hE_fd,hE_gal,haY,_,⟨eGalE⟩⟩:=hbE UE haN
 have:=hQ_fd;have:=hQ_gal;have:=hE_fd;have:=hE_gal
 set Q:=fixOf UQ
 set E:=fixOf UE
 have hEQ:E ≤ Q:=fun x ⟨z,hz,hzx⟩=>⟨z,fun u=>hz ⟨u.1,hd9 u.2⟩,hzx⟩
 let isoQ:Gal(Q/ℚ) ≃* (ZMod 5)ˣ:=eGalQ.trans (QuotientGroup.quotientKerEquivOfSurjective rightHom haI)
 have hbm:𝓠        Gal(E/ℚ)=2:=by
  rw [𝓋              eGalE.toEquiv]
  have hq:=𝓋              (QuotientGroup.quotientKerEquivRange (sqHom.comp rightHom)).toEquiv
  rw [hq]
  have hrange:(sqHom.comp rightHom).range=sqHom.range:=by
   ext u;simp only [MonoidHom.mem_range,MonoidHom.comp_apply]
   exact ⟨fun ⟨g,hg⟩=>⟨rightHom g,hg⟩,fun ⟨v,hv⟩=>let ⟨g,hg⟩:=haI v;⟨g,hg▸hv⟩⟩
  rw [hrange,𝒻                       ]
  have:𝓭            sqHom.range=2:=by decide
  exact this
 have haA:Module.finrank ℚ E=2:=by
  rw [← IsGalois.card_aut_eq_finrank,hbm]
 let u2_5:(ZMod 5)ˣ:=𝒦                  2 (by decide)
 let ρQ:Gal(Q/ℚ):=isoQ.symm u2_5
 obtain ⟨gρ,hgρ⟩:=haI u2_5
 let ρ:Gal(Q/ℚ):=resFix UQ gρ
 let tE:Gal(E/ℚ):=resFix UE gρ
 have ha6:tE≠1:=fun h1=>by
  have hmem:gρ∈UE:=(haY gρ).mp (fun y=>AlgEquiv.congr_fun h1 y)
  have:(rightHom gρ)^2=1:=hmem
  rw [hgρ] at this;exact (by decide:u2_5^2≠1) this
 have hbP:tE^2=1:=by
  have hmem:gρ^2∈UE:=by
   change (rightHom (gρ^2))^2=1;rw [map_pow,hgρ];decide
  ext y
  have h1:=(haY (gρ^2)).mpr hmem y
  have h2:resFix UE (gρ^2)=tE^2:=map_pow (resFix UE) gρ 2
  exact congrArg Subtype.val (h2▸h1)
 have hρ2_ne:ρ^2≠1:=fun h1=>by
  have h2:resFix UQ (gρ^2)=ρ^2:=map_pow (resFix UQ) gρ 2
  have hmem:gρ^2∈UQ:=(hfI (gρ^2)).mp fun y=>by rw [h2,h1];rfl
  have:rightHom (gρ^2)=1:=hmem
  rw [map_pow,hgρ] at this;exact (by decide:u2_5^2≠1) this
 have hρ4:ρ^4=1:=by
  have h2:resFix UQ (gρ^4)=ρ^4:=map_pow (resFix UQ) gρ 4
  have hmem:gρ^4∈UQ:=by change rightHom (gρ^4)=1;rw [map_pow,hgρ];decide
  exact AlgEquiv.ext fun y=>h2▸(hfI (gρ^4)).mpr hmem y
 have hρ_E:∀ x:E,(ρ ⟨x.1,hEQ x.2⟩).1=(tE x).1:=fun _ => by
  simp [ρ,tE,resFix,MO466795.resFixOf]
 have hbG:∀ x:E,(embC x.1).im=0:=fun x=>by
  have hfx:(conjN ⟨x.1,hbv UE x.2⟩).1=x.1 :=
   congrArg Subtype.val ((haY conjN).mpr hcC x)
  have hst:=haW ⟨x.1,hbv UE x.2⟩
  rw [hfx] at hst
  have him:=congrArg İ          hst
  change (embC x.1).im=((starRingEnd ℂ) (embC x.1)).im at him
  rw [Complex.conj_im] at him;linarith
 have hhb:∃ b:E,b*tE b = -1:=by
  obtain ⟨w₀,hw₀⟩:∃ w₀:Q,(ρ^2) w₀≠w₀:=by
   by_contra hall;push Not at hall;exact hρ2_ne (AlgEquiv.ext hall)
  set w:Q:=w₀ - (ρ^2) w₀
  have hit:w≠0:=sub_ne_zero.mpr (Ne.symm hw₀)
  have hρ2w:(ρ^2) w = -w:=by
   dsimp only [w];rw [map_sub,← AlgEquiv.mul_apply,← pow_add,show 2+2=4 from rfl,hρ4,AlgEquiv.one_apply,neg_sub]
  set bQ:Q:=ρ w/w
  have hρ2_bQ:(ρ^2) bQ=bQ:=by
   have hρ3:(ρ^2) (ρ w) = -ρ w:=by
    have:(ρ^2) (ρ w)=ρ ((ρ^2) w):=by simp [sq,AlgEquiv.mul_apply]
    rw [this,hρ2w,map_neg]
   dsimp only [bQ];rw [map_div₀,hρ3,hρ2w,neg_div_neg_eq]
  have hbQ_E:bQ.1∈E:=by
   obtain ⟨z,hzQ,hzb⟩:=bQ.2
   refine ⟨z,fun u => ?_,hzb⟩
   have hgv:rightHom u.1=1∨rightHom u.1 = -1:=by
    have h5:∀ v:(ZMod 5)ˣ,v^2=1 → v=1∨v = -1:=by decide
    exact h5 (rightHom u.1) u.2
   rcases hgv with h1 | hm1
   ·exact hzQ ⟨u.1,h1⟩
   ·have hu2sq:u2_5^2 = -1:=Units.ext rfl
    have hprod:(gρ^2)⁻¹ * u.1∈UQ:=by
     change rightHom ((gρ^2)⁻¹ * u.1)=1
     rw [map_mul,map_inv,map_pow,hm1,hgρ,hu2sq,inv_mul_cancel]
    have hfx:((gρ^2)⁻¹ * u.1) z=z:=hzQ ⟨_,hprod⟩
    have h2:u.1 z=(gρ^2) z:=by
     have h4:=congrArg (fun w:N=>(gρ^2) w) hfx
     change ((gρ^2)*((gρ^2)⁻¹ * u.1)) z=(gρ^2) z at h4
     rwa [← mul_assoc,mul_inv_cancel,one_mul] at h4
    have h3:((gρ^2) z).1=((ρ^2) bQ).1:=by
     have h2':resFix UQ (gρ^2)=ρ^2:=map_pow (resFix UQ) gρ 2
     have hzeq:z=⟨bQ.1,hbv UQ bQ.2⟩:=Subtype.ext hzb
     rw [← h2',hzeq];simp [resFix,MO466795.resFixOf]
    apply Subtype.ext;change (u.1 z).1=z.1;rw [h2,h3,hρ2_bQ];exact hzb.symm
  let b:E:=⟨bQ.1,hbQ_E⟩
  have hcB:b*tE b = -1:=by
   apply Subtype.ext
   have h1:(tE b).1=(ρ bQ).1:=(hρ_E b).symm
   change bQ.1*(tE b).1=(-1:Q).1
   rw [h1]
   change (bQ*ρ bQ).1=(-1:Q).1;congr 1
   dsimp only [bQ];rw [map_div₀]
   have:ρ (ρ w) = -w:=by rw [← hρ2w,sq];rfl
   rw [this,div_mul_div_cancel₀' ((map_ne_zero ρ).mpr hit),neg_div_self hit]
  exact ⟨b,hcB⟩
 obtain ⟨D,cz,hD5,hD3,⟨χ,hprim,hne,heven,hcz⟩,hbQ⟩:=MO466795.exists_real_quad_cyclotomic E hbm haA tE ha6 hbP embC hbG hhb
 obtain ⟨M,hgF,h7,haj,hEM,haf,hbC⟩:=MO466795.exists_dihedral_tower_of_semidirect L K N hdW Ln hH hO haX hak
   har invAut (fun _ => rfl) hbK φ e.toMulEquiv.toMonoidHom e.bijective
   ((continuous_fst.comp (continuous_induced_dom:Continuous (fun x:G=>(x.left,x.right)))).comp e.continuous)
   UE haN
   (fun g hg=>by
    have h1:(autK (e g).right)^2=1:=hg
    dsimp only [φ,φ5,MonoidHom.comp_apply,MonoidHom.coe_mk,OneHom.coe_mk]
    exact if_pos h1)
   (fun g hg=>by
    have h1:(autK (e g).right)^2≠1:=hg
    dsimp only [φ,φ5,MonoidHom.comp_apply,MonoidHom.coe_mk,OneHom.coe_mk]
    exact if_neg h1)
   (fun n h {σ} hσ=>by
    dsimp only [φ,φ5,MonoidHom.comp_apply,MonoidHom.coe_mk,OneHom.coe_mk]
    split_ifs
    ·exact hσ
    ·exact inv_mem hσ)
   tE ha6
 exact MO466795.no_dihedral_three_tower E hD5 hD3 cz ⟨χ,hprim,hne,heven,hcz⟩ tE
  hbQ M hgF h7 hEM haj haf hbC
