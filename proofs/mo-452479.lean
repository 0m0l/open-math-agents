import OMAStatements.S_mo_452479
import Mathlib
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Normed
open ArithmeticFunction renaming vonMangoldt_nonneg → 𝒞,vonMangoldt → 𝒢,zeta → 𝒭,LSeriesSummable_mul → 𝒽,vonMangoldt_le_log → 𝒿,abs_moebius_le_one → 𝓍,log → 𝓘,mul_apply → 𝓨,moebius_eq_zero_of_not_squarefree → 𝓩,LSeries_mul' → 𝓭,pmul_apply → 𝓵,coe_mul_zeta_apply → 𝓼,isMultiplicative_moebius → 𝔧,moebius_apply_prime → 𝔱,vonMangoldt_sum → 𝔷,zeta_apply_ne → Ą,vonMangoldt_ne_zero_iff → ą,vonMangoldt_mul_zeta → Ć,vonMangoldt_eq_zero_iff → ć,pmul_comm → Ĉ,one_apply → ĉ,natCoe_apply → Ċ,moebius_mul_coe_zeta → ċ,map_zero → Č,log_apply → č,intCoe_apply → Ď,coe_moebius_mul_coe_zeta → ď,add_apply → Đ
open Complex renaming norm_real → 𝒩,ofReal_natCast → 𝒳,re_le_norm → 𝒻,ofReal_one → 𝒼,ofReal_re → 𝓀,norm_cpow_eq_rpow_re_of_pos → 𝓈,ofReal_sub → 𝓋,ofReal_div → 𝓐,abs_im_le_norm → 𝓓,re → 𝓚,ofReal_im → 𝓢,norm_conj → 𝓪,mul_im → 𝓲,sub_re → 𝓸,mul_re → 𝓹,ofReal_sum → 𝓾,add_im → 𝔃,I_re → 𝔆,I_im → 𝔇,continuous_ofReal → 𝔊,conj_ofReal → 𝔍,ofReal_pow → 𝔐,ofReal_mul → 𝔑,add_re → 𝔚,ofReal_ne_zero → 𝔜,ofReal_intCast → 𝔝,norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le → 𝔣,neg_re → 𝔫,norm_deriv_le_of_forall_mem_sphere_norm_le → 𝔭,real_smul → 𝔴,continuous_conj → 𝔸,continuous_re → 𝕃,exp → 𝕇,norm_natCast → 𝕉,Gamma_ofReal → 𝕊,ofReal_cpow → 𝕑,ofReal_add → 𝕕,norm_le_abs_re_add_abs_im → 𝕙,cpow_one → 𝕣,cpow_add → 𝕤,one_im → 𝕫,ext → 𝕾,ofReal_ofNat → 𝖀,cpow_neg_one → 𝖁,betaIntegral → 𝖂,ofReal_zero → 𝖅,one_re → Ā,I → ħ,sub_im → ń,sq_norm → Ņ,smul_im → ņ,re_add_im → Ň,reCLM → ň
open Filter.Eventually renaming of_forall → 𝓖
open Finset renaming mem_filter → 𝒠,sum_congr → 𝒡,range → 𝒣,mem_Icc → 𝒤,Icc → 𝒥,sum_le_sum → 𝒧,mem_Ioc → 𝒪,Ioc → 𝒬,sum_const → 𝒯,mem_range → 𝒰,sum_le_sum_of_subset_of_nonneg → 𝒱,mul_sum → 𝒲,mem_product → 𝒶,sum_sub_distrib → 𝒺,sum_nonneg → 𝓉,sum_filter → 𝓎,sum_mul → 𝓑,sum_filter_add_sum_filter_not → 𝓗,card_range → 𝓣,sum_add_distrib → 𝓥,mem_sigma → 𝓮,mem_image → 𝓯,sum_fiberwise_of_maps_to → 𝓷,sum_apply → 𝓺,sum_eq_single → 𝔅,insert_Icc_add_one_left_eq_Icc → 𝔋,sum_comm → 𝔎,sum_eq_zero → 𝔓,sum_subset → 𝔞,mem_insert → 𝔟,sum_sigma → 𝔤,sum_image → 𝔥,card_le_card → 𝔩,sum_insert → 𝔶,sum_map → 𝕌,mem_map → 𝕍,disjoint_left → 𝕏,card_image_le → 𝕐,sum_product → 𝕖,sum_biUnion → 𝕗,mem_biUnion → 𝕘,sum_nbij' → 𝕥,mem_union → 𝕦,measurableSet_biUnion → 𝕩,Icc_subset_Icc_right → 𝕬,sum_bij → 𝕯,sum_range_by_parts → 𝕱,sum_filter_ne_zero → 𝕲,abs_sum_le_sum_abs → 𝕳,mem_insert_of_mem → 𝕷,sum_range_succ → 𝕿,filter_subset → 𝖄,sum_product' → 𝖌,coe_filter → 𝖖,sum_union → 𝖘,sum_div → ă
open Function renaming update_of_ne → 𝔀,comp → 𝕮,comp_def → 𝖋,onFun → ľ,mulSupport → Ŀ,mem_mulSupport → ŀ,comp_apply → Ł
open Int renaming cast_natCast → 𝓡,mul_ediv_cancel_left → 𝔖,toNat_of_nonneg → 𝕜,cast_zero → 𝕞,natAbs_natCast → 𝕢,fract → 𝖃,natAbs_of_nonneg → 𝖕,fract_nonneg → Ě,fract_lt_one → ě,cast_sum → Ĭ,card_Icc → ĭ,toNat → ķ
open Nat renaming cast_nonneg → 𝒨,cast_ofNat → 𝒴,cast_mul → 𝓂,pos_of_ne_zero → 𝓄,cast_le → 𝓅,cast_pow → 𝓆,mul_le_mul_left → 𝓇,lt_floor_add_one → 𝓒,zero_le → 𝓠,cast_one → 𝓧,floor_le → 𝓰,cast_add → 𝓱,mem_divisors → 𝓽,le_div_iff_mul_le → 𝔄,le_ceil → 𝔌,div_mul_le_self → 𝔏,le_of_dvd → 𝔔,lt_pow_succ_log_self → 𝔕,totient_pos → 𝔗,div_le_self → 𝔘,log_mono_right → 𝔛,cast_sub → 𝔡,lt_succ_of_le → 𝔢,cast_ne_zero → 𝔦,le_succ → 𝔨,prime_of_mem_primeFactors → 𝔪,mem_divisorsAntidiagonal → 𝔬,pow_log_le_self → 𝔮,div_le_div_left → 𝔯,eq_zero_or_pos → 𝔵,le_floor_iff → 𝕀,strong_induction_on → 𝕁,le_mul_of_pos_right → 𝕂,sub_le → 𝕅,Primes → 𝕆,one_le_iff_ne_zero → 𝕈,pow_le_pow_right → 𝕔,ceil_lt_add_one → 𝕛,prime_two → 𝕝,sub_add_cancel → 𝕟,floor_le_floor → 𝕠,add_sub_cancel → 𝕡,card_Icc → 𝕧,floor_natCast → 𝕨,coprime_comm → 𝕪,div_pos → 𝕭,even_or_odd → 𝕰,totient_eq_card_coprime → 𝕴,gcd_add_mul_right_right → 𝕵,dvd_of_mem_primeFactors → 𝕶,range_succ_eq_Icc_zero → 𝕹,eq_of_mul_eq_mul_right → 𝕺,support_factorization → 𝕼,cast_zero → 𝕽,succ_pos → 𝖆,ne_of_gt → 𝖇,mul_comm → 𝖈,cast_pos → 𝖉,card_Ioc → 𝖊,div_lt_iff_lt_mul → 𝖍,odd_mul → 𝖏,log_pow → 𝖐,not_odd_iff_even → 𝖒,not_even_iff_odd → 𝖓,le_log_of_pow_le → 𝖔,mod_lt → 𝖚,div_mul_cancel → 𝖞,dvd_prime_pow → ā,add_sub_of_le → Ă,not_odd_zero → Ę,gcd_eq_right → ę,totient_mul → ĝ,mod_add_div → Ğ,mul_le_mul → Ģ,log_eq_iff → ģ,floor_mono → Ĥ,find_spec → ĥ,find_min' → Ħ,gcd_comm → Ī,find_min → ī,div_one → ı,sub_lt → Ĳ,find → Ĺ
open Nat.Coprime renaming symm → ĳ,pow_left → Ĵ,mul → ĵ,coprime_dvd_right → Ķ
open Rat renaming cast_def → 𝔲,den_div_eq_of_coprime → 𝕻,den_intFract → Ė,cast_intCast → ė,num_nonneg → ġ,cast_sub → ĩ
open Real renaming sqrt → 𝒜,log → 𝒝,norm_eq_abs → 𝒦,rpow_le_rpow_of_exponent_le → 𝒵,log_nonneg → 𝒷,log_le_log → 𝒸,rpow_neg → 𝒹,Gamma → 𝒾,rpow_nonneg → 𝓁,sqrt_mul → 𝓃,sqrt_le_sqrt → 𝓊,one_le_rpow → 𝓌,rpow_natCast → 𝓏,sqrt_sq → 𝓔,rpow_add → 𝓙,sqrt_nonneg → 𝓛,rpow_pos_of_pos → 𝓜,mul_rpow → 𝓦,rpow_le_rpow → 𝓫,log_natCast_nonneg → 𝓬,rpow_mul_natCast → 𝓴,log_pow → 𝓶,sq_sqrt → 𝓿,le_sqrt_of_sq_le → 𝔂,rpow_def_of_pos → 𝔈,log_le_sub_one_of_pos → 𝔉,rpow_one → 𝔒,pi_pos → 𝔙,rpow_le_rpow_of_nonpos → 𝔰,log_two_lt_d9 → 𝔳,rpow_mul → 𝔹,exp → 𝔾,log_pos → 𝕄,Gamma_pos_of_pos → 𝕎,sqrt_pos → 𝕚,Gamma_add_one → 𝖗,sqrt_eq_rpow → 𝖛,rpow_neg_one → 𝖜,instPreorder → 𝖝,rpow_ofNat → Ĕ,exp_le_exp → ĕ,sqrt_div' → Ĝ,rpow_two → Ġ,instLE → Ĩ
open Set renaming uIcc_of_le → 𝓳,disjoint_left → 𝔺,mem_setOf_eq → 𝔿,mem_Ioc → 𝕒,mem_iUnion → 𝕸,uIcc → 𝖎,InjOn → đ,mem_Ioi → İ
open ZMod renaming isUnit_iff_coprime → 𝓻,stdAddChar_coe → 𝖑,stdAddChar → ē,finEquiv → ğ


/-! mo-452479 (wCS, 6-7 Dec 2026): weighted count of 3-term progressions of prime powers with a cubic
product cutoff, by the circle method (major arcs: Siegel-Walfisz; minor arcs: Vaughan) on boxes, a staircase
approximation of the region `ab(a+b) <= 2X`, a dyadic cusp bound, and the area integral. -/

-- Kit copied (dependency closure, unchanged bodies) from the accepted proof
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/493316ba28312baa16eecbb141fc121011c74a8c/proofs/oeis-a284049.lean (via LTS Wiki)
-- (solver @avivorly; circle-method kit C1.A284049 and the Siegel-Walfisz kit OAI.LargePrimeGaps)
section
section
namespace C1.A284049
end C1.A284049
end
section
namespace C1.A284049
open Filter
open scoped Asymptotics
end C1.A284049
end
section
namespace C1.A284049
open MeasureTheory AddCircle
open scoped ComplexConjugate
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
abbrev Torus:=AddCircle (1:ℝ)
noncomputable def trigSum (S:Finset ℤ) (w:ℤ->ℝ) (t:Torus):ℂ:=
  ∑ i∈S,(w i:ℂ)*fourier i t
theorem continuous_trigSum (S:Finset ℤ) (w:ℤ->ℝ):Continuous (trigSum S w):=
  continuous_finsetSum S fun i _=>continuous_const.mul (map_continuous (fourier i))
theorem fourierCoeff_difference (S T:Finset ℤ) (w v:ℤ->ℝ) (d:ℤ):
    fourierCoeff (fun t:Torus=>trigSum S w t*conj (trigSum T v t)) d=
      ∑ i∈S,∑ j∈T,if i-j=d then (w i:ℂ)*(v j:ℂ) else 0:=by
  let f (i j:ℤ) (t:Torus):ℂ:=((w i:ℂ)*(v j:ℂ))*fourier (i-j) t
  have hmul:(fun t:Torus=>trigSum S w t*conj (trigSum T v t))=
      ∑ i∈S,∑ j∈T,f i j:=by
    funext t
    simp only [trigSum,map_sum,map_mul,𝔍                  ,𝓺               ]
    rw [𝓑             ]
    simp_rw [𝒲             ]
    refine 𝒡                rfl fun i _=>𝒡                rfl fun j _=>?_
    simp only [f,sub_eq_add_neg,fourier_add,fourier_neg]
    ring
  have hf (i j:ℤ):Integrable (f i j) haarAddCircle:=
    (continuous_const.mul (map_continuous (fourier (i-j)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hmul,fourierCoeff.sum S _ (fun i _=>integrable_finsetSum' T (fun j _=>hf i j))]
  rw [𝓺               ]
  refine 𝒡                rfl fun i _=>?_
  rw [fourierCoeff.sum T _ (fun j _=>hf i j)]
  rw [𝓺               ]
  refine 𝒡                rfl fun j _=>?_
  change fourierCoeff (fun t:Torus=>((w i:ℂ)*(v j:ℂ))*fourier (i-j) t) d=_
  rw [fourierCoeff.const_mul,fourierCoeff_fourier]
  by_cases h:i-j=d
  · simp [Pi.single,h]
  · simp [Pi.single,h,Ne.symm h]
theorem fourierCoeff_difference_on_intervals (X L d:ℤ) (w v:ℤ->ℝ)
    (hd:0<=d) (hLX:L+d<=X):
    fourierCoeff (fun t:Torus=>
      trigSum (𝒥          1 X) w t*conj (trigSum (𝒥          1 L) v t)) d=
      ∑ j∈𝒥          1 L,(w (j+d):ℂ)*(v j:ℂ):=by
  classical
  rw [fourierCoeff_difference,𝔎              ]
  apply 𝒡                rfl
  intro j hj
  obtain ⟨hjl,hju⟩:=𝒤.mp              hj
  have hmem:j+d∈𝒥          1 X:=𝒤.mpr              ⟨by omega,by omega⟩
  rw [𝔅                    (j+d)]
  · rw [if_pos (by omega:j+d-j=d)]
  · intro i _ hi
    rw [if_neg (show i-j≠d by omega)]
  · exact fun h=>(h hmem).elim
theorem integral_trigSum_norm_sq (S:Finset ℤ) (w:ℤ->ℝ):
    (∫ t:Torus, ‖trigSum S w t‖ ^2 ∂haarAddCircle)=∑ i∈S,w i^2:=by
  have h:=fourierCoeff_difference S S w w 0
  have hdiag:(∑ i∈S,∑ j∈S,if i-j=0 then (w i:ℂ)*(w j:ℂ) else 0)=
      ∑ i∈S,(w i:ℂ)^2:=by
    apply 𝒡                rfl
    intro i hi
    rw [𝔅                    i]
    · simp [pow_two]
    · intro j _ hj
      simp [sub_eq_zero,Ne.symm hj]
    · exact fun h=>(h hi).elim
  rw [hdiag,fourierCoeff] at h
  simpa only [neg_zero,fourier_zero,one_smul,Complex.mul_conj,<-Ņ              ,
    integral_complex_ofReal,<-𝔐                 ,<-𝓾                 ,Complex.ofReal_inj] using h
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
theorem sum_vonMangoldt_sq_le (N:ℕ):
    ∑ j∈𝒥          (1:ℤ) (N:ℤ),(Λ j.toNat)^2<=(N:ℝ)*(𝒝        N)^2:=by
  calc
    _ ≤ ∑ _j∈𝒥          (1:ℤ) (N:ℤ),(𝒝        N)^2:=by
      apply 𝒧                
      intro j hj
      have ⟨hj₁,hjN⟩:=𝒤.mp              hj
      have hjpos:0<j.toNat:=by omega
      have hle:j.toNat<=N:=by omega
      have hlog:=𝒸               (by exact_mod_cast hjpos:0<(j.toNat:ℝ))
        (by exact_mod_cast hle:(j.toNat:ℝ)<=(N:ℝ))
      have hnonneg:0<=Λ j.toNat:=𝒞                                    
      gcongr
      exact 𝒿.trans                                     hlog
    _=_:=by simp [ĭ           ,nsmul_eq_mul]
def truncateArithmetic (U:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ:=
  ⟨fun n=>if n<=U then f n else 0,by simp⟩
theorem vaughan_identity (U V:ℕ):
    let u:=truncateArithmetic U (μ:ArithmeticFunction ℝ)
    let v:=truncateArithmetic V Λ
    Λ=v+u*𝓘                     -u*v*ζ+(μ-u)*(Λ-v)*ζ:=by
  dsimp only
  rw [ <-Ć                                      ]
  calc
    Λ = truncateArithmetic V Λ+((μ:ArithmeticFunction ℝ)*ζ)*
        (Λ-truncateArithmetic V Λ):=by
      rw [ď                                          ,one_mul]
      ring
    _=_:=by ring
end C1.A284049
end
section
namespace C1.A284049
open Filter MeasureTheory AddCircle
open scoped ArithmeticFunction.vonMangoldt ComplexConjugate
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
noncomputable def mangoldtSum (N:ℕ):Torus->ℂ:=
  trigSum (𝒥          1 (N:ℤ)) (fun q=>Λ q.toNat)
noncomputable def mangoldtProduct (T L:ℕ) (t:Torus):ℂ:=
  mangoldtSum T t*conj (mangoldtSum L t)
theorem fourierCoeff_indicator_compl {f:Torus->ℂ} (hf:Integrable f haarAddCircle)
    {A:Set Torus} (hA:MeasurableSet A) (d:ℤ):
    fourierCoeff f d=fourierCoeff (A.indicator f) d+fourierCoeff (Aᶜ.indicator f) d:=by
  have hs:f=A.indicator f+Aᶜ.indicator f:=by
    funext t
    by_cases ht:t∈A<;>simp [ht]
  exact (congrArg (fun g=>fourierCoeff g d) hs).trans
    (congrFun (fourierCoeff.add (hf.indicator hA) (hf.indicator hA.compl)) d)
end C1.A284049
end
section
namespace C1.A284049
open AddCircle
open scoped ComplexConjugate ArithmeticFunction.vonMangoldt
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
noncomputable def unweightedSum (N:ℕ):Torus->ℂ:=
  trigSum (𝒥          1 (N:ℤ)) (fun _=>1)
theorem fourierCoeff_unweightedProduct {T L d:ℕ} (hTL:L+d<=T):
    fourierCoeff (fun t:Torus=>unweightedSum T t*conj (unweightedSum L t)) (d:ℤ)=(L:ℂ):=by
  simpa [unweightedSum,ĭ           ] using
    fourierCoeff_difference_on_intervals (T:ℤ) (L:ℤ) (d:ℤ)
      (fun _=>1) (fun _=>1) (by positivity) (by exact_mod_cast hTL)
theorem norm_fourier_one (i:ℤ) (t:Torus): ‖fourier i t‖ =1:=by
  rw [fourier_apply]
  exact Circle.norm_coe _
theorem fourier_one_eq_exp (β:ℝ):
    fourier 1 (β:Torus)=𝕇           (ħ        *(↑(2*Real.pi*β):ℂ)):=by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring
theorem norm_fourier_one_sub_one_le (β:ℝ):
    ‖fourier 1 (β:Torus)-1‖ <=2*Real.pi* |β| :=by
  rw [fourier_one_eq_exp]
  have h:=@Real.norm_exp_I_mul_ofReal_sub_one_le (2*Real.pi*β)
  simpa [𝒦               ,abs_mul,abs_of_pos 𝔙          ] using h
theorem fourier_natCast_eq_pow (n:ℕ) (t:Torus):
    fourier (n:ℤ) t=fourier 1 t^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [Nat.cast_succ,fourier_add,pow_succ,ih]
theorem trigSum_eq_range (N:ℕ) (w:ℤ->ℝ) (t:Torus):
    trigSum (𝒥          1 (N:ℤ)) w t=
      ∑ i∈𝒣            N,(w ((i:ℤ)+1):ℂ)*fourier ((i:ℤ)+1) t:=by
  let e:ℕ↪ℤ:=⟨fun i=>(i:ℤ)+1,fun i j he=>by
    change (i:ℤ)+1=(j:ℤ)+1 at he
    omega⟩
  have hI:(𝒣            N).map e=𝒥          (1:ℤ) (N:ℤ):=by
    ext q
    constructor
    · intro hq
      obtain ⟨i,hi,rfl⟩:=𝕍.mp              hq
      have hiN:=𝒰.mp                hi
      change (i:ℤ)+1∈𝒥          1 (N:ℤ)
      exact 𝒤.mpr              ⟨by omega,by omega⟩
    · intro hq
      obtain ⟨hl,hu⟩:=𝒤.mp              hq
      refine 𝕍.mpr              ⟨(q-1).toNat,𝒰.mpr                (by omega),?_⟩
      change ((q-1).toNat:ℤ)+1=q
      omega
  rw [trigSum,<-hI,𝕌             ]
  rfl
theorem unweightedSum_eq_geomSum (N:ℕ) (t:Torus):
    unweightedSum N t=(∑ i∈𝒣            N,fourier 1 t^i)*fourier 1 t:=by
  rw [unweightedSum,trigSum_eq_range,𝓑             ]
  apply 𝒡                rfl
  intro i _
  change (1:ℂ)*fourier ((i:ℤ)+1) t=_
  rw [one_mul,fourier_add,fourier_natCast_eq_pow]
theorem norm_unweightedSum_le_inv (N:ℕ) {β:ℝ} (hβ₀:β≠0) (hβ: |β| <=1/2):
    ‖unweightedSum N (β:Torus)‖ <=1/(2* |β|):=by
  let t:Torus:=β
  let z:=fourier 1 t
  have hz: ‖z‖ =1:=norm_fourier_one 1 t
  have hsep:4* |β| <= ‖z-1‖ :=by
    change 4* |β| <= ‖fourier 1 (β:Torus)-1‖
    rw [fourier_one_eq_exp,Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [show 2*Real.pi*β/2=Real.pi*β by ring]
    have hangle: |Real.pi*β| <=Real.pi/2:=by
      rw [abs_mul,abs_of_pos 𝔙          ]
      linarith [mul_le_mul_of_nonneg_left hβ 𝔙.le          ]
    have hsin:=Real.mul_abs_le_abs_sin hangle
    rw [abs_mul,abs_of_pos 𝔙          ] at hsin
    have hid:2/Real.pi*(Real.pi* |β|)=2* |β| :=by
      field_simp
    rw [hid] at hsin
    rw [𝒦               ,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)<=2)]
    linarith
  have hprod: ‖unweightedSum N t‖ * ‖z-1‖ <=2:=by
    rw [unweightedSum_eq_geomSum,norm_mul,hz,mul_one,<-norm_mul,geom_sum_mul]
    change ‖z^N-1‖ <=2
    simpa only [norm_pow,hz,one_pow,norm_one,one_add_one_eq_two] using
      norm_sub_le (z^N) (1:ℂ)
  have hβpos:0< |β| :=abs_pos.mpr hβ₀
  apply (le_div_iff₀ (by positivity)).2
  have hmul:=mul_le_mul_of_nonneg_left hsep (norm_nonneg (unweightedSum N t))
  change ‖unweightedSum N t‖ *(2* |β|)<=1
  nlinarith
theorem norm_fourier_weighted_sum_le (w:ℕ->ℂ) (N:ℕ) (β:ℝ) {W:ℝ} (hW:0<=W)
    (hpartial:∀ n,n<=N-> ‖∑ i∈𝒣            n,w i‖ <=W):
    ‖∑ i∈𝒣            N,fourier ((i:ℤ)+1) (β:Torus)*w i‖ <=
      W*(1+2*Real.pi* |β| *(N:ℝ)):=by
  let f (i:ℕ):=fourier ((i:ℤ)+1) (β:Torus)
  let F (n:ℕ):=∑ i∈𝒣            n,w i
  let D:=2*Real.pi* |β|
  have hD:0<=D:=by dsimp [D];positivity
  have hnorm (i:ℕ): ‖f i‖ =1:=norm_fourier_one _ _
  have hstep (i:ℕ): ‖f (i+1)-f i‖ <=D:=by
    have hadd:f (i+1)=f i*fourier 1 (β:Torus):=by
      simp only [f,𝓱           ,𝓧           ,fourier_add]
    rw [hadd,<-mul_sub_one,norm_mul,hnorm,one_mul]
    exact norm_fourier_one_sub_one_le β
  have habel:(∑ i∈𝒣            N,f i*w i)=f (N-1)*F N-
      ∑ i∈𝒣            (N-1),(f (i+1)-f i)*F (i+1):=by
    simpa only [smul_eq_mul,F] using 𝕱                         f w N
  change ‖∑ i∈𝒣            N,f i*w i‖ <=W*(1+D*(N:ℝ))
  rw [habel]
  calc
    _ ≤ ‖f (N-1)*F N‖ + ‖∑ i∈𝒣            (N-1),(f (i+1)-f i)*F (i+1)‖ :=
      norm_sub_le _ _
    _ ≤W+∑ i∈𝒣            (N-1),D*W:=by
      rw [norm_mul,hnorm,one_mul]
      apply add_le_add (hpartial N le_rfl)
      apply (norm_sum_le _ _).trans
      apply 𝒧                
      intro i hi
      have hiN:i+1<=N:=by have:=𝒰.mp                hi;omega
      rw [norm_mul]
      exact mul_le_mul (hstep i) (hpartial _ hiN) (norm_nonneg _) hD
    _ ≤_:=by
      have hN:((N-1:ℕ):ℝ)<=(N:ℝ):=by exact_mod_cast 𝕅          N 1
      simp only [𝒯               ,𝓣                ,nsmul_eq_mul]
      have hbound:=mul_le_mul_of_nonneg_right hN (mul_nonneg hD hW)
      nlinarith
theorem fourier_at_sum (i:ℤ) (a β:ℝ):
    fourier i ((a+β:ℝ):Torus)=fourier i (a:Torus)*fourier i (β:Torus):=by
  rw [AddCircle.coe_add]
  simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
theorem norm_mangoldtSum_sub_unweighted_le (T:ℕ) (a β:ℝ) (γ:ℂ) {W:ℝ} (hW:0<=W)
    (hpartial:∀ n,n<=T-> ‖mangoldtSum n (a:Torus)-γ*(n:ℂ)‖ <=W):
    ‖mangoldtSum T ((a+β:ℝ):Torus)-γ*unweightedSum T (β:Torus)‖ <=
      W*(1+2*Real.pi* |β| *(T:ℝ)):=by
  let w (i:ℕ):ℂ:=(Λ (i+1):ℂ)*fourier ((i:ℤ)+1) (a:Torus)-γ
  have hnat (i:ℕ):((i:ℤ)+1).toNat=i+1:=by omega
  have hpartial' (n:ℕ) (hn:n<=T): ‖∑ i∈𝒣            n,w i‖ <=W:=by
    have he:(∑ i∈𝒣            n,w i)=mangoldtSum n (a:Torus)-γ*(n:ℂ):=by
      simp [w,𝒺                     ,mangoldtSum,trigSum_eq_range,hnat,nsmul_eq_mul,mul_comm]
    rw [he]
    exact hpartial n hn
  have hsum:mangoldtSum T ((a+β:ℝ):Torus)-γ*unweightedSum T (β:Torus)=
      ∑ i∈𝒣            T,fourier ((i:ℤ)+1) (β:Torus)*w i:=by
    rw [mangoldtSum,trigSum_eq_range,unweightedSum,trigSum_eq_range, 𝒲             ,<-𝒺                     ]
    apply 𝒡                rfl
    intro i _
    rw [fourier_at_sum]
    simp only [hnat,𝒼                 ,one_mul,w]
    ring
  rw [hsum]
  exact norm_fourier_weighted_sum_le w T β hW hpartial'
theorem norm_unweightedSum_le_card (N:ℕ) (t:Torus): ‖unweightedSum N t‖ <=(N:ℝ):=by
  rw [unweightedSum,trigSum_eq_range]
  calc
    _<=∑ i∈𝒣            N, ‖(↑(1:ℝ):ℂ)*fourier ((i:ℤ)+1) t‖ :=norm_sum_le _ _
    _ =_:=by simp only [𝒼                 ,one_mul,norm_fourier_one,𝒯               , 𝓣                ,nsmul_eq_mul,mul_one]
theorem norm_unweightedProduct_tail_le (T L:ℕ) (d:ℤ) {β:ℝ}
    (hβ₀:β≠0) (hβ: |β| <=1/2):
    ‖unweightedSum T (β:Torus)*conj (unweightedSum L (β:Torus))*
      fourier (-d) (β:Torus)‖ <=1/(4* |β| ^2):=by
  rw [norm_mul,norm_fourier_one,mul_one,norm_mul,𝓪                ]
  have h:=mul_le_mul (norm_unweightedSum_le_inv T hβ₀ hβ) (norm_unweightedSum_le_inv L hβ₀ hβ)
    (norm_nonneg _) (by positivity)
  calc
    _<=(1/(2* |β|))*(1/(2* |β|)):=h
    _ =_:=by
      rw [div_mul_div_comm,one_mul]
      congr 1
      ring
theorem norm_mangoldtProduct_sub_model_le (T L:ℕ) (t s:Torus) (γ:ℂ) {ε:ℝ} (hε:0<=ε)
    (hT: ‖mangoldtSum T t-γ*unweightedSum T s‖ <=ε)
    (hL: ‖mangoldtSum L t-γ*unweightedSum L s‖ <=ε):
    ‖mangoldtProduct T L t-(γ*conj γ)*(unweightedSum T s*conj (unweightedSum L s))‖ <=
      ε*(‖γ‖ *((T:ℝ)+(L:ℝ))+ε):=by
  let x:=mangoldtSum T t
  let y:=mangoldtSum L t
  let u:=γ*unweightedSum T s
  let v:=γ*unweightedSum L s
  have hu: ‖u‖ <= ‖γ‖ *(T:ℝ):=by
    dsimp [u]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_unweightedSum_le_card T s) (norm_nonneg _)
  have hv: ‖v‖ <= ‖γ‖ *(L:ℝ):=by
    dsimp [v]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_unweightedSum_le_card L s) (norm_nonneg _)
  have hy: ‖y‖ <=ε+ ‖γ‖ *(L:ℝ):=by
    calc
      _= ‖(y-v)+v‖ :=by rw [sub_add_cancel]
      _<= ‖y-v‖ + ‖v‖ :=norm_add_le _ _
      _<=_:=add_le_add hL hv
  have hsplit:x*conj y-u*conj v=(x-u)*conj y+u*conj (y-v):=by
    rw [map_sub]
    ring
  calc
    _ = ‖x*conj y-u*conj v‖ :=by
      unfold mangoldtProduct
      dsimp [x,y,u,v]
      rw [map_mul]
      congr 1
      ring
    _ ≤ ‖(x-u)*conj y‖ + ‖u*conj (y-v)‖ :=by
      rw [hsplit]
      exact norm_add_le _ _
    _ ≤ ε*(ε+ ‖γ‖ *(L:ℝ))+ ‖γ‖ *(T:ℝ)*ε:=by
      simp only [norm_mul,𝓪                ]
      exact add_le_add (mul_le_mul hT hy (norm_nonneg _) hε)
        (mul_le_mul hu hL (norm_nonneg _) (by positivity))
    _=_:=by ring
end C1.A284049
end
section
namespace C1.A284049
open MeasureTheory Set AddCircle
open scoped ComplexConjugate
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
noncomputable def inverseSquareKernel (x:ℝ):ℝ:=(1/4:ℝ)* |x| ^(-2:ℝ)
theorem inverseSquareKernel_even (x:ℝ):inverseSquareKernel (-x)=inverseSquareKernel x:=by
  simp only [inverseSquareKernel,abs_neg]
theorem inverseSquareKernel_nonneg (x:ℝ):0<=inverseSquareKernel x:=by
  unfold inverseSquareKernel
  positivity
theorem inverseSquareKernel_on_pos {δ:ℝ} (hδ:0<δ):
    Set.EqOn inverseSquareKernel (fun x=>(1/4:ℝ)*x^(-2:ℝ)) (Ioi δ):=by
  intro x hx
  have hx':0<x:=hδ.trans hx
  simp only [inverseSquareKernel,abs_of_pos hx']
theorem inverseSquareKernel_integrableOn_pos {δ:ℝ} (hδ:0<δ):
    IntegrableOn inverseSquareKernel (Ioi δ):=by
  have h:IntegrableOn (fun x:ℝ=>(1/4:ℝ)*x^(-2:ℝ)) (Ioi δ):=
    (integrableOn_Ioi_rpow_of_lt (a:=-2) (by norm_num) hδ).const_mul (1/4:ℝ)
  exact h.congr_fun (inverseSquareKernel_on_pos hδ).symm measurableSet_Ioi
theorem inverseSquareKernel_integrableOn_neg {δ:ℝ} (hδ:0<δ):
    IntegrableOn inverseSquareKernel (Iic (-δ)):=by
  have hpos:IntegrableOn inverseSquareKernel (Ioi (-(-δ))):=by
    simpa only [neg_neg] using inverseSquareKernel_integrableOn_pos hδ
  have h:IntegrableOn (fun x:ℝ=>inverseSquareKernel (-x)) (Iio (-δ)):=hpos.comp_neg_Iio
  have h':IntegrableOn inverseSquareKernel (Iio (-δ)):=by
    simpa only [inverseSquareKernel_even] using h
  exact Iff.mpr (integrableOn_Iic_iff_integrableOn_Iio
    (μ:=volume) (f:=inverseSquareKernel) (b:=-δ)) h'
theorem integral_inverseSquareKernel_pos {δ:ℝ} (hδ:0<δ):
    (∫ x in Ioi δ,inverseSquareKernel x)=1/(4*δ):=by
  rw [setIntegral_congr_fun measurableSet_Ioi (inverseSquareKernel_on_pos hδ),integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hδ]
  norm_num [𝖜                ]
  field_simp
theorem norm_integral_unweightedProduct_on_tail_le {E:Set ℝ} (hE:MeasurableSet E) {δ:ℝ}
    (hδ:0<δ) (htail:∀ x∈E,δ< |x| ∧ |x| <=1/2) (T L:ℕ) (d:ℤ):
    ‖∫ x in E,unweightedSum T (x:Torus)*conj (unweightedSum L (x:Torus))*
        fourier (-d) (x:Torus)‖ <=1/(2*δ):=by
  let U:=Ioi δ∪Iic (-δ)
  have hsub:E⊆U:=by
    intro x hx
    have hx':=(htail x hx).1
    by_cases h:0<=x
    · exact Or.inl (by rwa [abs_of_nonneg h] at hx')
    · exact Or.inr (by
        rw [abs_of_neg (lt_of_not_ge h)] at hx'
        exact mem_Iic.mpr (by linarith))
  have hpos:=inverseSquareKernel_integrableOn_pos hδ
  have hneg:=inverseSquareKernel_integrableOn_neg hδ
  have hInt:IntegrableOn inverseSquareKernel U:=hpos.union hneg
  have hnorm (x:ℝ) (hx:x∈E):
      ‖unweightedSum T (x:Torus)*conj (unweightedSum L (x:Torus))*
        fourier (-d) (x:Torus)‖ <=inverseSquareKernel x:=by
    obtain ⟨haway,hnear⟩:=htail x hx
    have hx₀:x≠0:=by
      intro h
      rw [h,abs_zero] at haway
      linarith
    refine (norm_unweightedProduct_tail_le T L d hx₀ hnear).trans_eq ?_
    rw [inverseSquareKernel,𝒹             (abs_nonneg x),Ĕ              ]
    have hpos:0< |x| :=abs_pos.mpr hx₀
    field_simp
  have hdisj:Disjoint (Ioi δ) (Iic (-δ)):=𝔺.2                 (fun x hx hy=>by
    have h₁:=mem_Ioi.mp hx
    have h₂:=mem_Iic.mp hy
    linarith)
  have heq:(∫ x in Iic (-δ),inverseSquareKernel x)=∫ x in Ioi δ,inverseSquareKernel x:=by
    rw [ <-integral_comp_neg_Ioi]
    simp only [inverseSquareKernel_even]
  calc
    _ ≤ ∫ x in E,inverseSquareKernel x:=
      norm_integral_le_of_norm_le (hInt.mono_set hsub)
        ((ae_restrict_mem hE).mono fun x hx=>hnorm x hx)
    _ ≤ ∫ x in U,inverseSquareKernel x:=
      setIntegral_mono_set hInt (𝓖                           inverseSquareKernel_nonneg)
        (𝓖                           hsub)
    _ =_:=by
      unfold U
      rw [setIntegral_union hdisj measurableSet_Iic hpos hneg,heq,integral_inverseSquareKernel_pos hδ]
      field_simp
      norm_num
def centralArc (δ:ℝ):Set Torus:=(fun x:ℝ=>(x:Torus)) '' Icc (-δ) δ
theorem isClosed_centralArc (δ:ℝ):IsClosed (centralArc δ):=
  (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
theorem norm_fourierCoeff_unweightedProduct_off_centralArc_le {δ:ℝ}
    (hδ:0<δ) (T L:ℕ) (d:ℤ):
    ‖fourierCoeff ((centralArc δ)ᶜ.indicator
      (fun t=>unweightedSum T t*conj (unweightedSum L t))) d‖ <=1/(2*δ):=by
  let B:=(fun x:ℝ=>(x:Torus)) ⁻¹' (centralArc δ)ᶜ
  have hB:MeasurableSet B:=
    (isClosed_centralArc δ).measurableSet.compl.preimage (AddCircle.continuous_mk' 1).measurable
  have hfun (x:ℝ):fourier (-d) (x:Torus)•(centralArc δ)ᶜ.indicator
        (fun t=>unweightedSum T t*conj (unweightedSum L t)) (x:Torus)=
      B.indicator (fun y:ℝ=>unweightedSum T (y:Torus)*conj (unweightedSum L (y:Torus))*
        fourier (-d) (y:Torus)) x:=by
    by_cases hx:x∈B
    · have h:=hx
      change (x:Torus)∈(centralArc δ)ᶜ at h
      rw [indicator_of_mem h,indicator_of_mem hx,smul_eq_mul,mul_comm]
    · have h:=hx
      change (x:Torus)∉(centralArc δ)ᶜ at h
      rw [indicator_of_notMem h,indicator_of_notMem hx,smul_zero]
  rw [fourierCoeff_eq_intervalIntegral _ _ (-1/2)]
  have hend:(-1/2:ℝ)+1=1/2:=by norm_num
  rw [hend,one_div_one,one_smul,
    intervalIntegral.integral_of_le (by norm_num:(-1/2:ℝ)<=1/2)]
  simp_rw [hfun]
  rw [setIntegral_indicator hB]
  apply norm_integral_unweightedProduct_on_tail_le (measurableSet_Ioc.inter hB) hδ
  intro x hx
  refine ⟨?_,abs_le.mpr ⟨by linarith [hx.1.1],hx.1.2⟩⟩
  by_contra! hclose
  exact hx.2 ⟨x,abs_le.mp hclose,rfl⟩
end C1.A284049
end
section
namespace C1.A284049
open MeasureTheory Set AddCircle
open scoped ComplexConjugate
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
def shiftedArc (δ:ℝ) (a:Torus):Set Torus:=
  (fun t=>t-a) ⁻¹' centralArc δ
theorem isClosed_shiftedArc (δ:ℝ) (a:Torus):IsClosed (shiftedArc δ a):=
  (isClosed_centralArc δ).preimage (continuous_id.sub continuous_const)
theorem haarAddCircle_real_shiftedArc {δ:ℝ} (hδ:0<=δ) (hhalf:δ<1/2) (a:Torus):
    haarAddCircle.real (shiftedArc δ a)=2*δ:=by
  change (haarAddCircle ((fun t:Torus=>t-a) ⁻¹' centralArc δ)).toReal=_
  simp_rw [sub_eq_add_neg]
  rw [measure_preimage_add_right]
  have hv:(volume:Measure Torus)=haarAddCircle:=by
    rw [volume_eq_smul_haarAddCircle]
    simp
  rw [ <-hv,AddCircle.add_projection_respects_measure 1 (-1/2)
    (isClosed_centralArc δ).measurableSet]
  have hsub:Icc (-δ) δ⊆Ioc (-1/2:ℝ) (-1/2+1):=by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have heq:QuotientAddGroup.mk ⁻¹' centralArc δ∩Ioc (-1/2:ℝ) (-1/2+1)=
      Icc (-δ) δ:=by
    ext x
    constructor
    · rintro ⟨⟨y,hy,he⟩,hx⟩
      have hyx:=(AddCircle.coe_eq_coe_iff_of_mem_Ioc (hsub hy) hx).mp he
      exact hyx▸hy
    · intro hx
      exact ⟨⟨x,hx,rfl⟩,hsub hx⟩
  rw [heq,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith:0<=δ- -δ)]
  ring
theorem fourier_mul_add (d:ℤ) (a t:Torus):
    fourier d (a+t)=fourier d a*fourier d t:=by
  simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
theorem norm_fourier_mul (d:ℤ) (t:Torus) (z:ℂ):
    ‖fourier d t*z‖ = ‖z‖ :=by
  rw [norm_mul,fourier_apply,Circle.norm_coe,one_mul]
theorem fourierCoeff_indicator_eq_setIntegral {A:Set Torus} (hA:MeasurableSet A)
    (f:Torus->ℂ) (d:ℤ):
    fourierCoeff (A.indicator f) d=∫ t in A,fourier (-d) t*f t ∂haarAddCircle:=by
  unfold fourierCoeff
  have h (t:Torus):fourier (-d) t•A.indicator f t=
      A.indicator (fun u=>fourier (-d) u*f u) t:=by
    by_cases ht:t∈A
    · rw [indicator_of_mem ht,indicator_of_mem ht,smul_eq_mul]
    · rw [indicator_of_notMem ht,indicator_of_notMem ht,smul_zero]
  simp_rw [h,integral_indicator hA]
theorem fourierCoeff_shiftedArc {δ:ℝ} (a:Torus) (f:Torus->ℂ) (d:ℤ):
    fourierCoeff ((shiftedArc δ a).indicator (fun t=>f (t-a))) d=
      fourier (-d) a*fourierCoeff ((centralArc δ).indicator f) d:=by
  unfold fourierCoeff
  conv_lhs=>
    rw [ <-integral_add_left_eq_self a (μ:=haarAddCircle)
      (f:=fun t=>fourier (-d) t•(shiftedArc δ a).indicator (fun u=>f (u-a)) t)]
  have h (t:Torus):
      (shiftedArc δ a).indicator (fun u=>f (u-a)) (a+t)=(centralArc δ).indicator f t:=by
    have hmem:a+t∈shiftedArc δ a↔t∈centralArc δ:=by
      change a+t-a∈centralArc δ↔t∈centralArc δ
      rw [add_comm a t,add_sub_cancel_right]
    by_cases ht:t∈centralArc δ
    · rw [indicator_of_mem (hmem.mpr ht),indicator_of_mem ht,add_comm a t,add_sub_cancel_right]
    · rw [indicator_of_notMem (hmem.not.mpr ht),indicator_of_notMem ht]
  simp_rw [h,fourier_mul_add,smul_eq_mul,mul_assoc,integral_const_mul]
theorem norm_fourierCoeff_centralArc_sub_length_le {δ:ℝ} (hδ:0<δ) {T L d:ℕ}
    (hTL:L+d<=T):
    ‖fourierCoeff ((centralArc δ).indicator
      (fun t=>unweightedSum T t*conj (unweightedSum L t))) (d:ℤ)-(L:ℂ)‖ <=
        1/(2*δ):=by
  let f:Torus->ℂ:=fun t=>unweightedSum T t*conj (unweightedSum L t)
  let A:=centralArc δ
  have hA:MeasurableSet A:=(isClosed_centralArc δ).measurableSet
  have hf (n:ℕ):Continuous (unweightedSum n):=continuous_trigSum _ _
  have hcont:Continuous (fun t=>fourier (-(d:ℤ)) t*f t):=
    (fourier (-(d:ℤ))).continuous.mul ((hf T).mul (𝔸.comp                       (hf L)))
  have hInt:Integrable (fun t=>fourier (-(d:ℤ)) t*f t) haarAddCircle:=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfull:(∫ t,fourier (-(d:ℤ)) t*f t ∂haarAddCircle)=(L:ℂ):=by
    exact fourierCoeff_unweightedProduct hTL
  have hdiff:fourierCoeff (Aᶜ.indicator f) (d:ℤ)=
      (L:ℂ)-fourierCoeff (A.indicator f) (d:ℤ):=by
    rw [fourierCoeff_indicator_eq_setIntegral hA.compl,fourierCoeff_indicator_eq_setIntegral hA,
      setIntegral_compl hA hInt,hfull]
  rw [norm_sub_rev,<-hdiff]
  exact norm_fourierCoeff_unweightedProduct_off_centralArc_le hδ T L d
theorem norm_fourierCoeff_indicator_sub_le {A:Set Torus} (hA:MeasurableSet A)
    {f g:Torus->ℂ} (hf:Continuous f) (hg:Continuous g) {E:ℝ}
    (hE:∀ t∈A, ‖f t-g t‖ <=E) (d:ℤ):
    ‖fourierCoeff (A.indicator f) d-fourierCoeff (A.indicator g) d‖ <=
      E*haarAddCircle.real A:=by
  have hInt (u:Torus->ℂ) (hu:Continuous u):
      IntegrableOn (fun t=>fourier (-d) t*u t) A haarAddCircle:=
    ((fourier (-d)).continuous.mul hu).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.integrableOn
  rw [fourierCoeff_indicator_eq_setIntegral hA,fourierCoeff_indicator_eq_setIntegral hA,
     <-integral_sub (hInt f hf) (hInt g hg)]
  apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
  intro t ht
  change ‖fourier (-d) t*f t-fourier (-d) t*g t‖ <=E
  rw [ <-mul_sub,norm_fourier_mul]
  exact hE t ht
theorem fourierCoeff_indicator_const_mul {A:Set Torus} (hA:MeasurableSet A)
    (f:Torus->ℂ) (c:ℂ) (d:ℤ):
    fourierCoeff (A.indicator (fun t=>c*f t)) d=c*fourierCoeff (A.indicator f) d:=by
  rw [fourierCoeff_indicator_eq_setIntegral hA,fourierCoeff_indicator_eq_setIntegral hA,
     <-integral_const_mul]
  simp only [mul_left_comm _ c]
theorem fourierCoeff_biUnion_indicator {ι:Type*} (I:Finset ι) (A:ι->Set Torus)
    (hA:∀ i∈I,MeasurableSet (A i))
    (hdisj:(↑I:Set ι).Pairwise (fun i j=>Disjoint (A i) (A j)))
    {f:Torus->ℂ} (hf:Continuous f) (d:ℤ):
    fourierCoeff ((⋃ i∈I,A i).indicator f) d=
      ∑ i∈I,fourierCoeff ((A i).indicator f) d:=by
  classical
  rw [fourierCoeff_indicator_eq_setIntegral (𝕩                            _ hA)]
  rw [integral_biUnion_finset I hA hdisj]
  · exact 𝒡                rfl (fun i hi=>(fourierCoeff_indicator_eq_setIntegral (hA i hi) f d).symm)
  · intro i _
    exact ((fourier (-d)).continuous.mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.integrableOn
end C1.A284049
end
section
namespace C1.A284049
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
def ramanujanDivisorSum (q d:ℕ):ℤ:=
  ∑ e∈q.divisors,if e∣d then (e:ℤ)*μ (q/e) else 0
noncomputable def ramanujanPhase (q a d:ℕ):ℂ:= 𝕇           (2*(Real.pi:ℂ)*ħ        *((a*d:ℕ):ℂ)/(q:ℂ))
noncomputable def ramanujanPhaseSum (q d:ℕ):ℂ:=
  ∑ a∈(𝒣            q).filter (fun a=>a.Coprime q),ramanujanPhase q a d
theorem sum_ramanujanPhase (q d:ℕ) (hq:0<q):
    (∑ a∈𝒣            q,ramanujanPhase q a d)=if q∣d then (q:ℂ) else 0:=by
  let _:NeZero q:=⟨hq.ne'⟩
  let e:=ğ             q
  have he (a:Fin q):e.toEquiv a=(a.val:ZMod q):=by
    apply ZMod.val_injective q
    rw [ZMod.val_natCast_of_lt a.isLt]
    cases q with
    | zero=>exact Fin.elim0 a
    | succ n=>rfl
  have hcast:((d:ℕ):ZMod q)=0↔q∣d:=ZMod.natCast_eq_zero_iff d q
  calc
    _=∑ a:Fin q,ramanujanPhase q a d:=(Fin.sum_univ_eq_sum_range _ _).symm
    _ =∑ a:ZMod q,ē               ((d:ZMod q)*a):=by
      apply Fintype.sum_equiv e.toEquiv
      intro a
      rw [he]
      rw [mul_comm,<-𝓂           ,<-𝓡               ,𝖑                  ]
      simp only [ramanujanPhase,𝓡               ]
    _ = _:=by
      by_cases h:q∣d
      · simp [h,hcast.mpr h,nsmul_eq_mul]
      · rw [if_neg h]
        have hd0:(d:ZMod q)≠0:=fun hd=>h (hcast.mp hd)
        exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hd0)
theorem sum_ramanujanPhase_multiples {q e:ℕ} (he:e∈q.divisors) (d:ℕ):
    (∑ a∈𝒣            q,if e∣a then ramanujanPhase q a d else 0)=
      if q/e∣d then ((q/e:ℕ):ℂ) else 0:=by
  have hepos:=Nat.pos_of_mem_divisors he
  obtain ⟨hedvd,hq⟩:=𝓽.mp                he
  have hqeq:q/e*e=q:=𝖞                  hedvd
  have hdpos:0<q/e:=𝕭           (𝔔             (𝓄                  hq) hedvd) hepos
  let g (a:ℕ):=a*e
  have hG:(𝒣            (q/e)).image g=(𝒣            q).filter (fun a=>e∣a):=by
    ext a
    constructor
    · intro ha
      obtain ⟨k,hk,rfl⟩:=𝓯.mp                ha
      have hlt:=Nat.mul_lt_mul_of_pos_right (𝒰.mp                hk) hepos
      exact 𝒠.mpr                 ⟨𝒰.mpr                (hqeq▸hlt),dvd_mul_left _ _⟩
    · intro ha
      obtain ⟨haR,haD⟩:=𝒠.mp                 ha
      have haeq:=𝖞                  haD
      have hlt:a/e*e<q/e*e:=by simpa only [haeq,hqeq] using 𝒰.mp                haR
      exact 𝓯.mpr                ⟨a/e,𝒰.mpr                (Nat.lt_of_mul_lt_mul_right hlt),haeq⟩
  rw [ <-𝓎                ,<-hG,𝔥               ]
  · rw [ <-sum_ramanujanPhase (q/e) d hdpos]
    apply 𝒡                rfl
    intro a _
    unfold ramanujanPhase g
    congr 1
    have hc:((q/e:ℕ):ℂ)*(e:ℂ)=(q:ℂ):=by exact_mod_cast hqeq
    apply (div_eq_div_iff (𝔦.mpr                hq) (𝔦.mpr                hdpos.ne')).2
    push_cast
    rw [ <-hc]
    ring
  · intro a _ b _ hab
    exact 𝕺                          hepos hab
theorem sum_moebius_common_divisors (q a:ℕ) (hq:0<q):
    (∑ e∈q.divisors,if e∣a then (μ e:ℂ) else 0)=if a.Coprime q then 1 else 0:=by
  have hG:q.divisors.filter (fun e=>e∣a)=(a.gcd q).divisors:=by
    ext e
    have hq0:q≠0:=hq.ne'
    have hg0:a.gcd q≠0:=(Nat.gcd_pos_of_pos_right a hq).ne'
    simp only [𝒠                ,𝓽               ,Nat.dvd_gcd_iff]
    tauto
  rw [ <-𝓎                ,hG,<-Ĭ           ]
  have hz:=congrArg (fun f:ArithmeticFunction ℤ=>f (a.gcd q))
    ċ                                      
  change (μ*ζ:ArithmeticFunction ℤ) (a.gcd q)=(1:ArithmeticFunction ℤ) (a.gcd q) at hz
  rw [𝓼                                    ,ĉ                           ] at hz
  simp only [hz,Nat.coprime_iff_gcd_eq_one,Int.cast_ite,Int.cast_one,𝕞            ]
theorem sum_divisor_complement (q:ℕ) (f:ℕ->ℕ->ℂ):
    (∑ e∈q.divisors,f e (q/e))=∑ e∈q.divisors,f (q/e) e:=by
  calc
    _ =∑ p∈q.divisorsAntidiagonal,f p.1 p.2:=by
      rw [ <-Nat.map_div_right_divisors,𝕌             ]
      rfl
    _ =_:=by
      rw [ <-Nat.map_div_left_divisors,𝕌             ]
      rfl
theorem ramanujanPhaseSum_eq_divisorSum {q:ℕ} (hq:0<q) (d:ℕ):
    ramanujanPhaseSum q d=(ramanujanDivisorSum q d:ℂ):=by
  unfold ramanujanPhaseSum
  rw [𝓎                ]
  calc
    _ = ∑ a∈𝒣            q,ramanujanPhase q a d*
        ∑ e∈q.divisors,if e∣a then (μ e:ℂ) else 0:=by
      apply 𝒡                rfl
      intro a _
      rw [sum_moebius_common_divisors q a hq]
      split_ifs<;>simp
    _ = ∑ e∈q.divisors,(μ e:ℂ)*
        ∑ a∈𝒣            q,if e∣a then ramanujanPhase q a d else 0:=by
      simp only [𝒲             ]
      rw [𝔎              ]
      apply 𝒡                rfl
      intro e _
      apply 𝒡                rfl
      intro a _
      split_ifs<;>simp [mul_comm]
    _ =∑ e∈q.divisors,if q/e∣d then (μ e:ℂ)*(q/e:ℕ) else 0:=by
      apply 𝒡                rfl
      intro e he
      rw [sum_ramanujanPhase_multiples he]
      split_ifs<;>simp
    _ =∑ e∈q.divisors,if e∣d then (μ (q/e):ℂ)*(e:ℂ) else 0:=
      sum_divisor_complement q (fun e j=>if j∣d then (μ e:ℂ)*(j:ℂ) else 0)
    _ =_:=by
      simp only [ramanujanDivisorSum,Ĭ           ]
      apply 𝒡                rfl
      intro e _
      split_ifs<;>simp [mul_comm]
end C1.A284049
end
section
namespace C1.A284049
open scoped ArithmeticFunction.Moebius
noncomputable def singularWeight (d:ℕ):ArithmeticFunction ℝ:=
  ⟨fun q=>(μ q:ℝ)^2*(ramanujanDivisorSum q d:ℝ)/(q.totient:ℝ)^2,by simp⟩
theorem singularWeight_apply (d q:ℕ):
    singularWeight d q=(μ q:ℝ)^2*(ramanujanDivisorSum q d:ℝ)/(q.totient:ℝ)^2:=rfl
end C1.A284049
end
section
namespace C1.A284049
open scoped ArithmeticFunction.Moebius
end C1.A284049
end
section
namespace C1.A284049
open AddCircle
open MeasureTheory Set
open scoped ArithmeticFunction.Moebius ComplexConjugate
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
def primeArcIndices (Q:ℕ):Finset (Σ _:ℕ,ℕ):=
  (𝒥          1 Q).sigma fun q=>(𝒣            q).filter (fun a=>a.Coprime q)
noncomputable def primeArcCenter (i:Σ _:ℕ,ℕ):Torus:=
  ((i.2:ℝ)/(i.1:ℝ):ℝ)
noncomputable def primeArcWeight (q:ℕ):ℝ:=(μ q:ℝ)/(q.totient:ℝ)
theorem neg_fourier_primeArcCenter (q a d:ℕ):
    fourier (-(d:ℤ)) (primeArcCenter ⟨q,a⟩)=conj (ramanujanPhase q a d):=by
  rw [primeArcCenter,fourier_coe_apply,ramanujanPhase,<-Complex.exp_conj]
  congr 1
  simp only [Int.cast_neg,𝓡               ,𝓐                 ,𝒳                     , 𝒼                 ,div_one,map_div₀,map_mul,map_ofNat,𝔍                  ,
    Complex.conj_I,map_natCast,𝓂           ]
  ring
theorem sum_neg_fourier_primeArcCenter {q:ℕ} (hq:0<q) (d:ℕ):
    (∑ a∈(𝒣            q).filter (fun a=>a.Coprime q),
      fourier (-(d:ℤ)) (primeArcCenter ⟨q,a⟩))=(ramanujanDivisorSum q d:ℂ):=by
  simp_rw [neg_fourier_primeArcCenter,<-map_sum]
  change conj (ramanujanPhaseSum q d)=_
  rw [ramanujanPhaseSum_eq_divisorSum hq,map_intCast]
theorem sum_primeArc_main_eq (Q L d:ℕ):
    (∑ i∈primeArcIndices Q,(primeArcWeight i.1:ℂ)*conj (primeArcWeight i.1:ℂ)*
      fourier (-(d:ℤ)) (primeArcCenter i)*(L:ℂ))=
        ((∑ q∈𝒥          1 Q,singularWeight d q:ℝ):ℂ)*(L:ℂ):=by
  rw [primeArcIndices,𝔤               ,𝓾                 ,𝓑             ]
  apply 𝒡                rfl
  intro q hq
  have hq₀:0<q:=(𝒤.mp              hq).1
  simp only [𝔍                  ]
  rw [ <-𝓑             ,<-𝒲             ,sum_neg_fourier_primeArcCenter hq₀,
    singularWeight_apply,𝓐                 ,𝔑                 ,𝔐                 , 𝔐                 ,𝔝                     ,𝔝                     , 𝒳                     ,primeArcWeight,𝓐                 ,𝔝                     , 𝒳                     ]
  ring
theorem abs_primeArcWeight_le_one {q:ℕ} (hq:0<q): |primeArcWeight q| <=1:=by
  have hφ:(1:ℝ)<=q.totient:=by exact_mod_cast 𝔗.mpr               hq
  have hφ₀:(0:ℝ)<q.totient:=zero_lt_one.trans_le hφ
  have hμ: |(μ q:ℝ)| <=1:=by exact_mod_cast 𝓍                                    
  rw [primeArcWeight,abs_div,abs_of_pos hφ₀]
  exact (div_le_one hφ₀).2 (hμ.trans hφ)
theorem sum_primeArcWeight_sq_le (Q:ℕ):
    (∑ i∈primeArcIndices Q,primeArcWeight i.1^2)<=(Q:ℝ):=by
  rw [primeArcIndices,𝔤               ]
  calc
    _ ≤ ∑ _q∈𝒥          1 Q,(1:ℝ):=by
      apply 𝒧                
      intro q hq
      have hq₀:0<q:=(𝒤.mp              hq).1
      have hcard:((𝒣            q).filter (fun a=>a.Coprime q)).card=q.totient:=by
        simp only [𝕴                          ,𝕪               ]
      change (∑ _a∈(𝒣            q).filter (fun a=>a.Coprime q),primeArcWeight q^2)<=1
      rw [𝒯               ,nsmul_eq_mul,hcard]
      have hφ:(1:ℝ)<=q.totient:=by exact_mod_cast 𝔗.mpr               hq₀
      have hφ₀:(0:ℝ)<q.totient:=zero_lt_one.trans_le hφ
      have hμ: |(μ q:ℝ)| <=1:=by exact_mod_cast 𝓍                                    
      have hμ₂:(μ q:ℝ)^2<=1:=by
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hμ 2
      have he:(q.totient:ℝ)*(primeArcWeight q)^2=(μ q:ℝ)^2/q.totient:=by
        rw [primeArcWeight]
        field_simp
      rw [he]
      exact (div_le_one hφ₀).2 (hμ₂.trans hφ)
    _=_:=by simp
theorem card_primeArcIndices_le (Q:ℕ):(primeArcIndices Q).card<=Q^2:=by
  rw [primeArcIndices,Finset.card_sigma]
  calc
    _ ≤∑ _q∈𝒥          1 Q,Q:=by
      apply 𝒧                
      intro q hq
      exact (Finset.card_filter_le _ _).trans (by simpa using (𝒤.mp              hq).2)
    _=_:=by simp [pow_two]
def primeMajorArcs (Q:ℕ) (δ:ℝ):Set Torus:=
  ⋃ i∈primeArcIndices Q,shiftedArc δ (primeArcCenter i)
theorem measurableSet_primeMajorArcs (Q:ℕ) (δ:ℝ):MeasurableSet (primeMajorArcs Q δ):= 𝕩                            _ (fun i _=>(isClosed_shiftedArc δ (primeArcCenter i)).measurableSet)
end C1.A284049
end
section
namespace C1.A284049
def rationalArc (a:ℚ) (δ:ℝ):Set ℝ:={t | |t-(a:ℝ)| <=δ}
theorem isClosed_rationalArc (a:ℚ) (δ:ℝ):IsClosed (rationalArc a δ):=
  isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const
theorem exists_minorArc_approximation {α δ:ℝ} {Q N:ℕ} (hN:0<N)
    (hδ:1/((N:ℝ)+1)<=δ)
    (hminor:∀ a:ℚ,a.den<=Q->α∉rationalArc a δ):
    ∃ a:ℚ,Q<a.den∧a.den<=N∧ |α-(a:ℝ)| <=1/(a.den:ℝ)^2:=by
  obtain ⟨a,hdist,haN⟩:=Real.exists_rat_abs_sub_le_and_den_le α hN
  have hden:(0:ℝ)<(a.den:ℝ):=by exact_mod_cast a.den_pos
  have hone:(1:ℝ)<=(a.den:ℝ):=by exact_mod_cast a.den_pos
  have hN₀:(0:ℝ)<(N:ℝ)+1:=by positivity
  have hbound:1/(((N:ℝ)+1)*(a.den:ℝ))<=δ:=by
    apply le_trans _ hδ
    apply one_div_le_one_div_of_le hN₀
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hone hN₀.le
  have haQ:Q<a.den:=by
    by_contra! h
    exact hminor a h (hdist.trans hbound)
  refine ⟨a,haQ,haN,hdist.trans ?_⟩
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_two]
  have hdenN:(a.den:ℝ)<=(N:ℝ):=by exact_mod_cast haN
  exact mul_le_mul_of_nonneg_right (by linarith) hden.le
theorem rational_separation {a b:ℚ} (hab:a≠b):
    1/((a.den:ℝ)*(b.den:ℝ))<= |(a:ℝ)-(b:ℝ)| :=by
  have ha₀:(0:ℝ)<(a.den:ℝ):=by exact_mod_cast a.den_pos
  have hb₀:(0:ℝ)<(b.den:ℝ):=by exact_mod_cast b.den_pos
  let z:ℤ:=a.num*(b.den:ℤ)-b.num*(a.den:ℤ)
  have hz:z≠0:=by
    intro h
    have he:(a:ℝ)=(b:ℝ):=by
      rw [𝔲           ,𝔲           ,div_eq_div_iff ha₀.ne' hb₀.ne']
      exact_mod_cast sub_eq_zero.mp h
    exact hab (by exact_mod_cast he)
  have hz₁:(1:ℤ)<= |z| :=by have:=abs_pos.mpr hz;omega
  have hsub:(a:ℝ)-(b:ℝ)=(z:ℝ)/((a.den:ℝ)*(b.den:ℝ)):=by
    rw [𝔲           ,𝔲           ]
    dsimp [z]
    push_cast
    field_simp
  rw [hsub,abs_div,abs_of_pos (mul_pos ha₀ hb₀)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hz₁) (by positivity)
theorem rationalArcs_disjoint {a b:ℚ} {δ:ℝ} {Q:ℕ}
    (ha:a.den<=Q) (hb:b.den<=Q) (hab:a≠b)
    (hδ:0<=δ) (hsize:2*δ*(Q:ℝ)^2<1):
    Disjoint (rationalArc a δ) (rationalArc b δ):=by
  rw [𝔺                ]
  intro α hαa hαb
  have ha₀:(0:ℝ)<(a.den:ℝ):=by exact_mod_cast a.den_pos
  have hb₀:(0:ℝ)<(b.den:ℝ):=by exact_mod_cast b.den_pos
  have hden:(a.den:ℝ)*(b.den:ℝ)<=(Q:ℝ)^2:=by
    rw [pow_two]
    exact mul_le_mul (by exact_mod_cast ha) (by exact_mod_cast hb) hb₀.le (by positivity)
  have hsep:2*δ<1/((a.den:ℝ)*(b.den:ℝ)):=by
    apply (lt_div_iff₀ (mul_pos ha₀ hb₀)).2
    exact (mul_le_mul_of_nonneg_left hden (by positivity)).trans_lt hsize
  have hclose: |(a:ℝ)-(b:ℝ)| <=2*δ:=by
    have hl: |(a:ℝ)-α| <=δ:=by rwa [abs_sub_comm]
    have hr: |α-(b:ℝ)| <=δ:=hαb
    calc
      _<= |(a:ℝ)-α| + |α-(b:ℝ)| :=abs_sub_le _ _ _
      _<=2*δ:=by linarith
  exact (not_lt_of_ge ((rational_separation hab).trans hclose)) hsep
theorem rationalApprox_mul_sub_int_separation {α:ℝ} (a:ℚ)
    (happrox: |α-(a:ℝ)| <=1/(a.den:ℝ)^2) {n:ℕ}
    (hn:0<n) (hnq:2*n<=a.den) (m:ℤ):
    1/(2*(a.den:ℝ))<= |(n:ℝ)*α-(m:ℝ)| :=by
  let b:ℚ:=(m:ℚ)/(n:ℚ)
  have hden_dvd:b.den∣n:=by
    have hb:b=Rat.divInt m (n:ℤ):=by
      simpa only [b,𝓡               ] using Rat.intCast_div_eq_divInt m (n:ℤ)
    rw [hb]
    exact_mod_cast Rat.den_dvd m (n:ℤ)
  have hbden:b.den<=n:=𝔔             hn hden_dvd
  have hab:a≠b:=by
    intro hab
    have h:=hab▸hnq
    omega
  have ha₀:(0:ℝ)<(a.den:ℝ):=by exact_mod_cast a.den_pos
  have hb₀:(0:ℝ)<(b.den:ℝ):=by exact_mod_cast b.den_pos
  have hn₀:(0:ℝ)<(n:ℝ):=by exact_mod_cast hn
  have hnq':2*(n:ℝ)<=(a.den:ℝ):=by exact_mod_cast hnq
  have hsep:1/((a.den:ℝ)*(n:ℝ))<= |(a:ℝ)-(b:ℝ)| :=by
    apply le_trans _ (rational_separation hab)
    apply one_div_le_one_div_of_le (mul_pos ha₀ hb₀)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbden) ha₀.le
  have htri:=abs_sub_le (a:ℝ) α (b:ℝ)
  have hnear: |(a:ℝ)-α| <=1/(a.den:ℝ)^2:=by rwa [abs_sub_comm]
  have hdist:1/((a.den:ℝ)*(n:ℝ))<=1/(a.den:ℝ)^2+ |α-(b:ℝ)| :=by
    linarith
  have hr:(n:ℝ)* |α-(b:ℝ)| = |(n:ℝ)*α-(m:ℝ)| :=by
    have hb:(b:ℝ)=(m:ℝ)/(n:ℝ):=by simp [b]
    calc
      _= |(n:ℝ)*(α-(b:ℝ))| :=by rw [abs_mul,abs_of_pos hn₀]
      _ =_:=by
        congr 1
        rw [hb]
        field_simp
  have hmul:=mul_le_mul_of_nonneg_left hdist hn₀.le
  rw [mul_add,hr] at hmul
  have hcancel:(n:ℝ)*(1/((a.den:ℝ)*(n:ℝ)))=1/(a.den:ℝ):=by
    field_simp
  rw [hcancel,mul_one_div] at hmul
  have hsmall:(n:ℝ)/(a.den:ℝ)^2<=1/(2*(a.den:ℝ)):=by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right hnq' ha₀.le]
  have hhalf:1/(a.den:ℝ)=2*(1/(2*(a.den:ℝ))):=by field_simp
  linarith
end C1.A284049
end
section
namespace C1.A284049
open AddCircle Set
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
theorem of_mem_primeArcIndices {Q:ℕ} {i:Σ _:ℕ,ℕ} (hi:i∈primeArcIndices Q):
    0< i.1∧i.1<=Q∧i.2< i.1∧i.2.Coprime i.1:=by
  obtain ⟨hq,ha⟩:=𝓮.mp                hi
  obtain ⟨hq₀,hqQ⟩:=𝒤.mp              hq
  obtain ⟨haq,hcop⟩:=𝒠.mp                 ha
  exact ⟨hq₀,hqQ,𝒰.mp                haq,hcop⟩
theorem reducedFractions_ne {Q:ℕ} {i j:Σ _:ℕ,ℕ}
    (hi:i∈primeArcIndices Q) (hj:j∈primeArcIndices Q) (hij:i≠j):
    (i.2:ℝ)/i.1≠(j.2:ℝ)/j.1:=by
  obtain ⟨q,a⟩:=i
  obtain ⟨r,b⟩:=j
  obtain ⟨hq,_,_,ha⟩:=of_mem_primeArcIndices hi
  obtain ⟨hr,_,_,hb⟩:=of_mem_primeArcIndices hj
  change (a:ℝ)/q≠(b:ℝ)/r
  intro he
  have hq₀:(q:ℝ)≠0:=by exact_mod_cast hq.ne'
  have hr₀:(r:ℝ)≠0:=by exact_mod_cast hr.ne'
  have hcross:a*r=b*q:=by
    exact_mod_cast (div_eq_div_iff hq₀ hr₀).mp he
  have hd₁:q∣a*r:=hcross▸dvd_mul_left q b
  have hd₂:r∣b*q:=hcross▸dvd_mul_left r a
  have heq:q=r:=Nat.dvd_antisymm (ha.symm.dvd_of_dvd_mul_left hd₁) (hb.symm.dvd_of_dvd_mul_left hd₂)
  subst r
  have hab:a=b:=𝕺                          hq hcross
  subst b
  exact hij rfl
theorem primeArcCenters_separation {Q:ℕ} {i j:Σ _:ℕ,ℕ}
    (hi:i∈primeArcIndices Q) (hj:j∈primeArcIndices Q) (hij:i≠j) (k:ℤ):
    1/((i.1:ℝ)*(j.1:ℝ))<= |(i.2:ℝ)/i.1-(j.2:ℝ)/j.1-(k:ℝ)| :=by
  obtain ⟨hq,_,ha,_⟩:=of_mem_primeArcIndices hi
  obtain ⟨hr,_,hb,_⟩:=of_mem_primeArcIndices hj
  have hq₀:(0:ℝ)< i.1:=by exact_mod_cast hq
  have hr₀:(0:ℝ)<j.1:=by exact_mod_cast hr
  let x:ℝ:=(i.2:ℝ)/i.1
  let y:ℝ:=(j.2:ℝ)/j.1
  have hx₀:0<=x:=by positivity
  have hy₀:0<=y:=by positivity
  have hx₁:x<1:=(div_lt_one hq₀).mpr (by exact_mod_cast ha)
  have hy₁:y<1:=(div_lt_one hr₀).mpr (by exact_mod_cast hb)
  let z:ℤ:=(i.2:ℤ)*(j.1:ℤ)-(j.2:ℤ)*(i.1:ℤ)-k*(i.1:ℤ)*(j.1:ℤ)
  have he:x-y-(k:ℝ)=(z:ℝ)/((i.1:ℝ)*(j.1:ℝ)):=by
    dsimp [x,y,z]
    push_cast
    field_simp
  have hz:z≠0:=by
    intro hz
    have hk:(k:ℝ)=x-y:=by rw [hz,𝕞            ,zero_div] at he;linarith
    have hklo:(-1:ℝ)<k:=by linarith
    have hkhi:(k:ℝ)<1:=by linarith
    have hlo:(-1:ℤ)<k:=by exact_mod_cast hklo
    have hhi:k<1:=by exact_mod_cast hkhi
    have hk₀:k=0:=by omega
    rw [hk₀,𝕞            ] at hk
    exact reducedFractions_ne hi hj hij (by change x=y;linarith)
  have hz₁:(1:ℤ)<= |z| :=by have:=abs_pos.mpr hz;omega
  change _<= |x-y-(k:ℝ)|
  rw [he,abs_div,abs_of_pos (mul_pos hq₀ hr₀)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hz₁) (by positivity)
theorem primeMajorArcs_pairwiseDisjoint {Q:ℕ} {δ:ℝ} (hδ:0<=δ)
    (hsize:2*δ*(Q:ℝ)^2<1):
    (↑(primeArcIndices Q):Set (Σ _:ℕ,ℕ)).Pairwise
      (fun i j=>Disjoint (shiftedArc δ (primeArcCenter i)) (shiftedArc δ (primeArcCenter j))):=by
  intro i hi j hj hij
  rw [𝔺                ]
  intro t hti htj
  obtain ⟨β,hβ,hti⟩:=hti
  obtain ⟨η,hη,htj⟩:=htj
  change (β:Torus)=t-primeArcCenter i at hti
  change (η:Torus)=t-primeArcCenter j at htj
  let x:ℝ:=(i.2:ℝ)/i.1
  let y:ℝ:=(j.2:ℝ)/j.1
  have hzero:((x-y+β-η:ℝ):Torus)=0:=by
    rw [AddCircle.coe_sub,AddCircle.coe_add,AddCircle.coe_sub]
    change primeArcCenter i-primeArcCenter j+(β:Torus)-(η:Torus)=0
    rw [hti,htj]
    abel
  obtain ⟨k,hk⟩:=(AddCircle.coe_eq_zero_iff (1:ℝ)).mp hzero
  have hk':(k:ℝ)=x-y+β-η:=by simpa only [zsmul_eq_mul,mul_one] using hk
  have hnear: |x-y-(k:ℝ)| <=2*δ:=by
    rw [show x-y-(k:ℝ)=η-β by linarith]
    calc
      _ ≤ |η| + |β| :=by
        simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le η (0:ℝ) β
      _<=_:=by linarith [abs_le.mpr hβ,abs_le.mpr hη]
  obtain ⟨hq,hqQ,_,_⟩:=of_mem_primeArcIndices hi
  obtain ⟨hr,hrQ,_,_⟩:=of_mem_primeArcIndices hj
  have hprod:(i.1:ℝ)*(j.1:ℝ)<=(Q:ℝ)^2:=by
    rw [pow_two]
    exact_mod_cast Ģ              hqQ hrQ
  have hpos:0<(i.1:ℝ)*(j.1:ℝ):=by positivity
  have hsmall:2*δ<1/((i.1:ℝ)*(j.1:ℝ)):=
    (lt_div_iff₀ hpos).2 ((mul_le_mul_of_nonneg_left hprod (by positivity)).trans_lt hsize)
  exact (not_lt_of_ge ((primeArcCenters_separation hi hj hij k).trans hnear)) hsmall
theorem exists_primeArcCenter_of_rat {Q:ℕ} {a:ℚ} (ha:a.den<=Q):
    ∃ i∈primeArcIndices Q,primeArcCenter i=((a:ℝ):Torus):=by
  let b:=𝖃         a
  let i:Σ _:ℕ,ℕ:=⟨b.den,b.num.natAbs⟩
  have hden:b.den=a.den:=Ė                a
  have hnum:0<=b.num:=ġ.mpr              (Ě                a)
  have hbnum:(b.num.natAbs:ℝ)=(b.num:ℝ):=by
    simpa only [𝓡               ] using congrArg (fun n:ℤ=>(n:ℝ)) (𝖕                    hnum)
  have hb:(b:ℝ)=(b.num.natAbs:ℝ)/b.den:=by
    rw [𝔲           ,hbnum]
  have hb₁:(b:ℝ)<1:=by exact_mod_cast ě                a
  have hbden:(0:ℝ)<b.den:=by exact_mod_cast b.den_pos
  have hab:b.num.natAbs<b.den:=by
    rw [hb,div_lt_one hbden] at hb₁
    exact_mod_cast hb₁
  have hle:i.1<=Q:=by
    change b.den<=Q
    rwa [hden]
  refine ⟨i,𝓮.mpr                ⟨𝒤.mpr              ⟨b.den_pos,hle⟩,
    𝒠.mpr                 ⟨𝒰.mpr                hab,b.reduced⟩⟩,?_⟩
  change (((b.num.natAbs:ℝ)/b.den:ℝ):Torus)=_
  rw [ <-hb]
  have hcast:(b:ℝ)=(a:ℝ)-(⌊a⌋:ℤ):=by
    simp only [b,𝖃        ,ĩ           ,ė               ]
  have hfloor:(((⌊a⌋:ℤ):ℝ):Torus)=0:=
    (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨⌊a⌋,by simp [zsmul_eq_mul]⟩
  rw [hcast,AddCircle.coe_sub,hfloor,sub_zero]
theorem coe_mem_primeMajorArcs_of_rationalArc {Q:ℕ} {a:ℚ} {α δ:ℝ}
    (ha:a.den<=Q) (hα:α∈rationalArc a δ):
    (α:Torus)∈primeMajorArcs Q δ:=by
  obtain ⟨i,hi,hc⟩:=exists_primeArcCenter_of_rat ha
  refine 𝕸.mpr              ⟨i,𝕸.mpr              ⟨hi,?_⟩⟩
  refine ⟨α-(a:ℝ),abs_le.mp hα,?_⟩
  change (((α-(a:ℝ)):ℝ):Torus)=(α:Torus)-primeArcCenter i
  rw [hc,AddCircle.coe_sub]
theorem exists_primeMinorArc_approximation {α δ:ℝ} {Q N:ℕ} (hN:0<N)
    (hδ:1/((N:ℝ)+1)<=δ) (hminor:(α:Torus)∉primeMajorArcs Q δ):
    ∃ a:ℚ,Q<a.den∧a.den<=N∧ |α-(a:ℝ)| <=1/(a.den:ℝ)^2:=
  exists_minorArc_approximation hN hδ
    (fun _ ha hα=>hminor (coe_mem_primeMajorArcs_of_rationalArc ha hα))
end C1.A284049
end
section
namespace C1.A284049
open AddCircle
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
noncomputable def centeredFrequency (β:ℝ):ℝ:=β-(round β:ℤ)
theorem abs_centeredFrequency_le_half (β:ℝ): |centeredFrequency β| <=1/2:=
  abs_sub_round β
theorem coe_centeredFrequency (β:ℝ):(centeredFrequency β:Torus)=(β:Torus):=by
  have hz:(((round β:ℤ):ℝ):Torus)=0:=
    (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨round β,by simp [zsmul_eq_mul]⟩
  rw [centeredFrequency,AddCircle.coe_sub,hz,sub_zero]
theorem norm_unweightedSum_centered_le (N:ℕ) {β:ℝ} (hβ:centeredFrequency β≠0):
    ‖unweightedSum N (β:Torus)‖ <=min (N:ℝ) (1/(2* |centeredFrequency β|)):=by
  refine le_min (norm_unweightedSum_le_card N _) ?_
  rw [ <-coe_centeredFrequency β]
  exact norm_unweightedSum_le_inv N hβ (abs_centeredFrequency_le_half β)
theorem norm_shiftedUnweightedSum_eq (N:ℕ) (m:ℤ) (t:Torus):
    ‖∑ j∈𝒥          1 (N:ℤ),fourier (m+j) t‖ = ‖unweightedSum N t‖ :=by
  simp_rw [fourier_add,<-𝒲             ,norm_mul]
  have h: ‖fourier m t‖ =1:=by rw [fourier_apply,Circle.norm_coe]
  rw [h,one_mul]
  simp only [unweightedSum,trigSum,𝒼                 ,one_mul]
theorem centeredFrequency_mul_separation {α:ℝ} (a:ℚ)
    (happrox: |α-(a:ℝ)| <=1/(a.den:ℝ)^2) {u v:ℕ}
    (huv:u<v) (hblock:2*(v-u)<=a.den):
    1/(2*(a.den:ℝ))<= |centeredFrequency ((v:ℝ)*α)-centeredFrequency ((u:ℝ)*α)| :=by
  let m:ℤ:=round ((v:ℝ)*α)-round ((u:ℝ)*α)
  have h:=rationalApprox_mul_sub_int_separation a happrox (Nat.sub_pos_of_lt huv) hblock m
  have he:((v-u:ℕ):ℝ)*α-(m:ℝ)=
      centeredFrequency ((v:ℝ)*α)-centeredFrequency ((u:ℝ)*α):=by
    simp only [𝔡            huv.le,m,Int.cast_sub,centeredFrequency]
    ring
  rwa [ <-he]
end C1.A284049
end
section
namespace C1.A284049
open AddCircle
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
theorem sum_geometricSums_of_absolute_separation {α:ℝ} {q:ℕ} (hq:0<q)
    (S:Finset ℕ) (N:ℝ) (M:ℕ->ℕ) (hN₀:0<=N)
    (hN:∀ n∈S, ‖unweightedSum (M n) (((n:ℝ)*α:ℝ):Torus)‖ <=N)
    (hsep:∀ u∈S,∀ v∈S,u≠v->
      1 /(2*(q:ℝ))<=
        abs (|centeredFrequency ((u:ℝ)*α)| - |centeredFrequency ((v:ℝ)*α)|)):
    (∑ n∈S, ‖unweightedSum (M n) (((n:ℝ)*α:ℝ):Torus)‖)<=
      N+(q:ℝ)*∑ j∈𝒥          1 q,1/(j:ℝ):=by
  classical
  let f (n:ℕ):=centeredFrequency ((n:ℝ)*α)
  let b (n:ℕ):=⌊2*(q:ℝ)* |f n|⌋₊
  let g (j:ℕ):ℝ:=if j=0 then N else (q:ℝ)/(j:ℝ)
  have hq':0<(q:ℝ):=by exact_mod_cast hq
  have hscaled (n:ℕ):0<=2*(q:ℝ)* |f n| :=by positivity
  have hb (n:ℕ):(b n:ℝ)<=2*(q:ℝ)* |f n| :=𝓰            (hscaled n)
  have hlt (n:ℕ):2*(q:ℝ)* |f n| <(b n:ℝ)+1:=𝓒                    _
  have hcap (n:ℕ):b n<=q:=by
    apply Nat.floor_le_of_le
    calc
      _<=2*(q:ℝ)*(1/2):=mul_le_mul_of_nonneg_left (abs_centeredFrequency_le_half _) (by positivity)
      _=_:=by ring
  have hinj:đ         b ↑S:=by
    intro u hu v hv he
    by_contra hne
    have hlo:=hb u
    have hhi:=hlt u
    rw [he] at hlo hhi
    have hvlo:=hb v
    have hvhi:=hlt v
    have hclose:abs (2*(q:ℝ)* |f u| -2*(q:ℝ)* |f v|)<1:=
      abs_lt.mpr ⟨by linarith,by linarith⟩
    rw [ <-mul_sub,abs_mul,abs_of_nonneg (by positivity:0<=2*(q:ℝ))] at hclose
    have hfar:=mul_le_mul_of_nonneg_left (hsep u hu v hv hne) (by positivity:0<=2*(q:ℝ))
    change 2*(q:ℝ)*(1/(2*(q:ℝ)))<=2*(q:ℝ)*abs (|f u| - |f v|) at hfar
    have hone:2*(q:ℝ)*(1/(2*(q:ℝ)))=1:=by field_simp
    linarith
  have hterm (n:ℕ) (hn:n∈S):
      ‖unweightedSum (M n) (((n:ℝ)*α:ℝ):Torus)‖ <=g (b n):=by
    by_cases hb₀:b n=0
    · simp only [g,if_pos hb₀]
      exact hN n hn
    · simp only [g,if_neg hb₀]
      have hbpos:0<(b n:ℝ):=by exact_mod_cast 𝓄                  hb₀
      have hf₀:f n≠0:=by
        intro he
        have h:=hb n
        rw [he,abs_zero,mul_zero] at h
        linarith
      refine (norm_unweightedSum_centered_le (M n) hf₀).trans ((min_le_right _ _).trans ?_)
      apply (div_le_div_iff₀ (by positivity:0<2* |f n|) hbpos).2
      nlinarith only [hb n]
  have himage:S.image b⊆insert 0 (𝒥          1 q):=by
    intro j hj
    obtain ⟨n,_,rfl⟩:=𝓯.mp                hj
    by_cases hn:b n=0
    · simp [hn]
    · exact 𝕷                        (𝒤.mpr              ⟨𝓄                  hn,hcap n⟩)
  calc
    _<=∑ n∈S,g (b n):=𝒧                 hterm
    _=∑ j∈S.image b,g j:=(𝔥                hinj).symm
    _ ≤∑ j∈insert 0 (𝒥          1 q),g j:= 𝒱                                     himage (fun j _ _=>by dsimp [g];split_ifs<;>positivity)
    _ =_:=by
      have hz:g 0=N:=by simp [g]
      rw [𝔶                 (by simp),hz,𝒲             ]
      congr 1
      refine 𝒡                rfl (fun j hj=>?_)
      have hj₀:j≠0:=by have:=(𝒤.mp              hj).1;omega
      simp only [g,if_neg hj₀]
      ring
theorem sum_norm_unweightedSum_shortBlock_of_bound {α:ℝ} (a:ℚ)
    (happrox: |α-(a:ℝ)| <=1/(a.den:ℝ)^2)
    (S:Finset ℕ) (N:ℝ) (M:ℕ->ℕ) (hN₀:0<=N)
    (hN:∀ n∈S, ‖unweightedSum (M n) (((n:ℝ)*α:ℝ):Torus)‖ <=N)
    (hblock:∀ u∈S,∀ v∈S,u<v->2*(v-u)<=a.den):
    (∑ n∈S, ‖unweightedSum (M n) (((n:ℝ)*α:ℝ):Torus)‖)<=
      2*N+2*(a.den:ℝ)*∑ j∈𝒥          1 a.den,1/(j:ℝ):=by
  classical
  let f (n:ℕ):=centeredFrequency ((n:ℝ)*α)
  let P:Finset ℕ:=S.filter (fun n=>0<=f n)
  let C:Finset ℕ:=S.filter (fun n=>¬0<=f n)
  have hsep (u:ℕ) (hu:u∈S) (v:ℕ) (hv:v∈S) (hne:u≠v):
      1/(2*(a.den:ℝ))<= |f u-f v| :=by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_sub_comm]
      exact centeredFrequency_mul_separation a happrox h (hblock u hu v hv h)
    · exact centeredFrequency_mul_separation a happrox h (hblock v hv u hu h)
  have hP:=sum_geometricSums_of_absolute_separation (α:=α) a.den_pos P N M hN₀
    (fun n hn=>hN n (𝒠.mp                 hn).1)
    (fun u hu v hv hne=>by
      obtain ⟨huS,hu₀⟩:=𝒠.mp                 hu
      obtain ⟨hvS,hv₀⟩:=𝒠.mp                 hv
      change _<=abs (|f u| - |f v|)
      rw [abs_of_nonneg hu₀,abs_of_nonneg hv₀]
      exact hsep u huS v hvS hne)
  have hC:=sum_geometricSums_of_absolute_separation (α:=α) a.den_pos C N M hN₀
    (fun n hn=>hN n (𝒠.mp                 hn).1)
    (fun u hu v hv hne=>by
      obtain ⟨huS,hu₀⟩:=𝒠.mp                 hu
      obtain ⟨hvS,hv₀⟩:=𝒠.mp                 hv
      change _<=abs (|f u| - |f v|)
      rw [abs_of_neg (lt_of_not_ge hu₀),abs_of_neg (lt_of_not_ge hv₀)]
      rw [show-f u- -f v=-(f u-f v) by ring,abs_neg]
      exact hsep u huS v hvS hne)
  have hsum:=add_le_add hP hC
  dsimp only [P,C] at hsum
  rw [𝓗                                   ] at hsum
  exact hsum.trans_eq (by ring)
theorem sum_norm_unweightedSum_shortBlock_le {α:ℝ} (a:ℚ)
    (happrox: |α-(a:ℝ)| <=1/(a.den:ℝ)^2)
    (S:Finset ℕ) (N:ℕ) (M:ℕ->ℕ) (hM:∀ n∈S,M n<=N)
    (hblock:∀ u∈S,∀ v∈S,u<v->2*(v-u)<=a.den):
    (∑ n∈S, ‖unweightedSum (M n) (((n:ℝ)*α:ℝ):Torus)‖)<=
      2*(N:ℝ)+2*(a.den:ℝ)*∑ j∈𝒥          1 a.den,1/(j:ℝ):=
  sum_norm_unweightedSum_shortBlock_of_bound a happrox S N M (by positivity)
    (fun n hn=>(norm_unweightedSum_le_card _ _).trans (by exact_mod_cast hM n hn)) hblock
theorem sum_reciprocal_le_one_add_log (q:ℕ):
    (∑ j∈𝒥          1 q,1/(j:ℝ))<=1+𝒝        (q:ℝ):=by
  have h:=harmonic_le_one_add_log q
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using h
theorem sum_norm_unweightedSum_initialBlock_le {α:ℝ} (a:ℚ)
    (happrox: |α-(a:ℝ)| <=1/(a.den:ℝ)^2)
    (S:Finset ℕ) (M:ℕ->ℕ) (hsmall:∀ n∈S,0<n∧2*n<=a.den):
    (∑ n∈S, ‖unweightedSum (M n) (((n:ℝ)*α:ℝ):Torus)‖)<=
      2*(a.den:ℝ)*(2+𝒝        (a.den:ℝ)):=by
  have hq:0<(a.den:ℝ):=by exact_mod_cast a.den_pos
  have hnorm (n:ℕ) (hn:n∈S):
      ‖unweightedSum (M n) (((n:ℝ)*α:ℝ):Torus)‖ <=(a.den:ℝ):=by
    obtain ⟨hp,hb⟩:=hsmall n hn
    have hgap:=centeredFrequency_mul_separation a happrox hp (by simpa only [Nat.sub_zero] using hb)
    have hzero:centeredFrequency 0=0:=by simp [centeredFrequency]
    simp only [𝕽            ,zero_mul,hzero,sub_zero] at hgap
    have hne:centeredFrequency ((n:ℝ)*α)≠0:=by
      intro hz
      rw [hz,abs_zero] at hgap
      exact (not_lt_of_ge hgap) (by positivity)
    have hmain:=(norm_unweightedSum_centered_le (M n) hne).trans (min_le_right _ _)
    refine hmain.trans ((div_le_iff₀ (by positivity)).2 ?_)
    have h:=(div_le_iff₀ (by positivity:0<2*(a.den:ℝ))).1 hgap
    nlinarith only [h]
  have hblock (u:ℕ) (_:u∈S) (v:ℕ) (hv:v∈S) (_:u<v):
      2*(v-u)<=a.den:=
    (𝓇                   _ (𝕅          _ _)).trans (hsmall v hv).2
  calc
    _ ≤2*(a.den:ℝ)+2*(a.den:ℝ)*∑ j∈𝒥          1 a.den,1/(j:ℝ):=
      sum_norm_unweightedSum_shortBlock_of_bound a happrox S a.den M hq.le hnorm hblock
    _ ≤2*(a.den:ℝ)+2*(a.den:ℝ)*(1+𝒝        (a.den:ℝ)):=by
      gcongr
      exact sum_reciprocal_le_one_add_log a.den
    _=_:=by ring
theorem sum_norm_unweightedSum_le_of_dirichlet {α:ℝ} (a:ℚ)
    (happrox: |α-(a:ℝ)| <=1/(a.den:ℝ)^2)
    (S:Finset ℕ) (U N:ℕ) (M:ℕ->ℕ)
    (hU:∀ n∈S,n<=U) (hM:∀ n∈S,M n<=N):
    (∑ n∈S, ‖unweightedSum (M n) (((n:ℝ)*α:ℝ):Torus)‖)<=
      ((U/(a.den/2+1)+1:ℕ):ℝ)*
        (2*(N:ℝ)+2*(a.den:ℝ)*(1+𝒝        (a.den:ℝ))):=by
  classical
  let w:=a.den/2+1
  let B:=𝒣            (U/w+1)
  let g (n:ℕ):=n/w
  have hw:0<w:=by dsimp [w];omega
  have hmaps (n:ℕ) (hn:n∈S):g n∈B:=
    𝒰.mpr                (𝔢                 (Nat.div_le_div_right (hU n hn)))
  have hblock (b u v:ℕ) (hu:u∈S.filter (fun n=>g n=b))
      (hv:v∈S.filter (fun n=>g n=b)) (huv:u<v):2*(v-u)<=a.den:=by
    have he:u/w=v/w:=(𝒠.mp                 hu).2.trans (𝒠.mp                 hv).2.symm
    have hu':=Ğ               u w
    have hv':=Ğ               v w
    rw [he] at hu'
    have hrem:=𝖚          v hw
    have hdiff:v-u<=w-1:=by omega
    have hwidth:2*(w-1)<=a.den:=by dsimp [w];omega
    exact (𝓇                   2 hdiff).trans hwidth
  have hharm:=sum_reciprocal_le_one_add_log a.den
  rw [ <-𝓷                               hmaps]
  calc
    _ ≤ ∑ _b∈B,(2*(N:ℝ)+2*(a.den:ℝ)*(1+𝒝        (a.den:ℝ))):=by
      refine 𝒧                 (fun b _=>?_)
      refine (sum_norm_unweightedSum_shortBlock_le a happrox _ N M
        (fun n hn=>hM n (𝒠.mp                 hn).1)
        (fun u hu v hv huv=>hblock b u v hu hv huv)).trans ?_
      gcongr
    _=_:=by simp only [𝒯               ,nsmul_eq_mul,B,𝓣                ,w]
end C1.A284049
end
section
namespace C1.A284049
open AddCircle
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
theorem sum_norm_unweightedSum_dyadicBlock_le {α:ℝ} (a:ℚ)
    (happrox: |α-(a:ℝ)| <=1/(a.den:ℝ)^2)
    (S:Finset ℕ) (T L:ℕ) (hL:0<L) (P:ℕ->ℕ)
    (hS:∀ n∈S,L<=n∧n<=2*L) (hP:∀ n∈S,P n<=T/n):
    (∑ n∈S, ‖unweightedSum (P n) (((n:ℝ)*α:ℝ):Torus)‖)<=
      16*((T:ℝ)/(a.den:ℝ))+
        (8*(L:ℝ)+4*(a.den:ℝ))*(1+𝒝        (a.den:ℝ)):=by
  let q:=a.den
  let w:=q/2+1
  let H:=1+𝒝        (q:ℝ)
  have hq:0<(q:ℝ):=by exact_mod_cast a.den_pos
  have hL':0<(L:ℝ):=by exact_mod_cast hL
  have hlog:0<=𝒝        (q:ℝ):=𝒷               (by exact_mod_cast a.den_pos)
  have hH:0<=H:=by dsimp [H];linarith
  by_cases hsmall:4*L<=q
  · have hs (n:ℕ) (hn:n∈S):0<n∧2*n<=a.den:=by
      obtain ⟨hnL,hnU⟩:=hS n hn
      exact ⟨hL.trans_le hnL,by change _<=q;omega⟩
    calc
      _ ≤2*(q:ℝ)*(2+𝒝        (q:ℝ)):=
        sum_norm_unweightedSum_initialBlock_le a happrox S P hs
      _<=4*(q:ℝ)*H:=by dsimp [H];nlinarith only [mul_nonneg hq.le hlog]
      _ ≤_:=by
        change 4*(q:ℝ)*H<=16*((T:ℝ)/(q:ℝ))+(8*(L:ℝ)+4*(q:ℝ))*H
        have h₁:0<=(T:ℝ)/(q:ℝ):=by positivity
        have h₂:0<=(L:ℝ)*H:=by positivity
        nlinarith only [h₁,h₂]
  · have hP' (n:ℕ) (hn:n∈S):P n<=T/L:=
      (hP n hn).trans (𝔯                   (hS n hn).1 hL)
    have hraw:=sum_norm_unweightedSum_le_of_dirichlet a happrox S (2*L) (T/L) P
      (fun n hn=>(hS n hn).2) hP'
    have hwidth:q<=2*w:=by dsimp [w];omega
    have hnum:((2*L)/w)*q<=4*L:=by
      calc
        _<=((2*L)/w)*(2*w):=𝓇                   _ hwidth
        _=2*(((2*L)/w)*w):=by ring
        _ ≤_:=by
          have h:=𝔏                   (2*L) w
          omega
    have hcount:(((2*L)/w+1:ℕ):ℝ)<=4*(L:ℝ)/(q:ℝ)+1:=by
      rw [𝓱           ,𝓧           ]
      gcongr
      exact (le_div_iff₀ hq).2 (by exact_mod_cast hnum)
    have hlen:((T/L:ℕ):ℝ)<=(T:ℝ)/(L:ℝ):=
      (le_div_iff₀ hL').2 (by exact_mod_cast 𝔏                   T L)
    have hpeak:4*(L:ℝ)/(q:ℝ)+1<=8*(L:ℝ)/(q:ℝ):=by
      have hlt:(q:ℝ)<4*(L:ℝ):=by exact_mod_cast lt_of_not_ge hsmall
      have hone:=(le_div_iff₀ hq).2 (show (1:ℝ)*(q:ℝ)<=4*(L:ℝ) by linarith)
      calc
        _<=4*(L:ℝ)/(q:ℝ)+4*(L:ℝ)/(q:ℝ):=add_le_add le_rfl hone
        _=_:=by ring
    change _<=(((2*L)/w+1:ℕ):ℝ)*(2*((T/L:ℕ):ℝ)+2*(q:ℝ)*H) at hraw
    calc
      _<=(((2*L)/w+1:ℕ):ℝ)*(2*((T/L:ℕ):ℝ)+2*(q:ℝ)*H):=hraw
      _ ≤(4*(L:ℝ)/(q:ℝ)+1)*(2*((T:ℝ)/(L:ℝ))+2*(q:ℝ)*H):=by
        gcongr
      _ =(4*(L:ℝ)/(q:ℝ)+1)*(2*((T:ℝ)/(L:ℝ)))+
            (8*(L:ℝ)+2*(q:ℝ))*H:=by
        field_simp;ring
      _ ≤ (8*(L:ℝ)/(q:ℝ))*(2*((T:ℝ)/(L:ℝ)))+
            (8*(L:ℝ)+4*(q:ℝ))*H:=by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hpeak (by positivity)
        · apply mul_le_mul_of_nonneg_right _ hH
          linarith
      _ = _:=by
        change (8*(L:ℝ)/(q:ℝ))*(2*((T:ℝ)/(L:ℝ)))+
          (8*(L:ℝ)+4*(q:ℝ))*H=
          16*((T:ℝ)/(q:ℝ))+(8*(L:ℝ)+4*(q:ℝ))*H
        field_simp;ring
theorem sum_norm_unweightedSum_typeI_le {α:ℝ} (a:ℚ)
    (happrox: |α-(a:ℝ)| <=1/(a.den:ℝ)^2)
    (S:Finset ℕ) (T D:ℕ) (P:ℕ->ℕ)
    (hS:∀ n∈S,0<n∧n<=D) (hP:∀ n∈S,P n<=T/n):
    (∑ n∈S, ‖unweightedSum (P n) (((n:ℝ)*α:ℝ):Torus)‖)<=
      ((Nat.log 2 D+1:ℕ):ℝ)*
        (16*((T:ℝ)/(a.den:ℝ))+
          (8*(D:ℝ)+4*(a.den:ℝ))*(1+𝒝        (a.den:ℝ))):=by
  classical
  let B:=𝒣            (Nat.log 2 D+1)
  let H:=1+𝒝        (a.den:ℝ)
  let C:=16*((T:ℝ)/(a.den:ℝ))+(8*(D:ℝ)+4*(a.den:ℝ))*H
  have hH:0<=H:=by
    have h:=𝒷               (show (1:ℝ)<=a.den by exact_mod_cast a.den_pos)
    dsimp [H]
    linarith
  by_cases hD:D=0
  · have hS₀:S=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun n hn=>by
      have:=hS n hn
      omega
    rw [hS₀,Finset.sum_empty]
    positivity
  have hmaps (n:ℕ) (hn:n∈S):Nat.log 2 n∈B:=
    𝒰.mpr                (𝔢                 (𝔛                  (hS n hn).2))
  rw [ <-𝓷                               hmaps]
  calc
    _ ≤ ∑ _k∈B,C:=by
      apply 𝒧                
      intro k hk
      let L:=2^k
      have hL:0<L:=by dsimp [L];positivity
      have hLD:L<=D:=by
        have hk':k<=Nat.log 2 D:=by
          have h:=𝒰.mp                hk
          omega
        exact (𝕔                    (by decide) hk').trans (𝔮                   2 hD)
      have hb (n:ℕ) (hn:n∈S.filter (fun n=>Nat.log 2 n=k)):
          L<=n∧n<=2*L:=by
        obtain ⟨hnS,he⟩:=𝒠.mp                 hn
        have h₁:=𝔮                   2 (𝖇            (hS n hnS).1)
        have h₂:=𝔕                        (by decide:1<2) n
        rw [he] at h₁ h₂
        exact ⟨h₁,by rw [Nat.pow_succ,𝖈           ] at h₂;exact h₂.le⟩
      refine (sum_norm_unweightedSum_dyadicBlock_le a happrox _ T L hL P hb
        (fun n hn=>hP n (𝒠.mp                 hn).1)).trans ?_
      change 16*_+(8*(L:ℝ)+4*(a.den:ℝ))*H<=C
      dsimp [C]
      gcongr
    _=_:=by simp only [𝒯               ,nsmul_eq_mul,B,𝓣                ,C,H]
end C1.A284049
end
section
namespace C1.A284049
open AddCircle
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
noncomputable def arithmeticExpSum (T:ℕ) (f:ArithmeticFunction ℝ) (t:Torus):ℂ:=
  ∑ n∈𝒥          1 T,(f n:ℂ)*fourier (n:ℤ) t
theorem natSum_eq_trigSum (T:ℕ) (w:ℕ->ℝ) (t:Torus):
    (∑ n∈𝒥          1 T,(w n:ℂ)*fourier (n:ℤ) t)=
      trigSum (𝒥          1 (T:ℤ)) (fun n=>w n.toNat) t:=by
  let e:ℕ↪ℤ:=⟨Int.ofNat,fun _ _ h=>Int.ofNat.inj h⟩
  have hI:(𝒥          1 T).map e=𝒥          (1:ℤ) (T:ℤ):=by
    ext n
    constructor
    · intro hn
      obtain ⟨k,hk,rfl⟩:=𝕍.mp              hn
      obtain ⟨hl,hu⟩:=𝒤.mp              hk
      change (k:ℤ)∈𝒥          1 (T:ℤ)
      exact 𝒤.mpr              ⟨by omega,by omega⟩
    · intro hn
      obtain ⟨hl,hu⟩:=𝒤.mp              hn
      refine 𝕍.mpr              ⟨n.toNat,𝒤.mpr              ⟨by omega,by omega⟩,?_⟩
      change (n.toNat:ℤ)=n
      omega
  rw [trigSum,<-hI,𝕌             ]
  rfl
theorem arithmeticExpSum_vonMangoldt (T:ℕ) (t:Torus):
    arithmeticExpSum T Λ t=mangoldtSum T t:=
  natSum_eq_trigSum T _ t
theorem unweightedSum_eq_natSum (T:ℕ) (t:Torus):
    unweightedSum T t=∑ n∈𝒥          1 T,fourier (n:ℤ) t:=by
  simpa only [𝒼                 ,one_mul,unweightedSum] using
    (natSum_eq_trigSum T (fun _=>1) t).symm
theorem arithmeticExpSum_add (T:ℕ) (f g:ArithmeticFunction ℝ) (t:Torus):
    arithmeticExpSum T (f+g) t=arithmeticExpSum T f t+arithmeticExpSum T g t:=by
  simp only [arithmeticExpSum,Đ                           ,𝕕                 ,
    add_mul,𝓥                     ]
theorem arithmeticExpSum_sub (T:ℕ) (f g:ArithmeticFunction ℝ) (t:Torus):
    arithmeticExpSum T (f-g) t=arithmeticExpSum T f t-arithmeticExpSum T g t:=by
  have h (n:ℕ):(f-g) n=f n-g n:=rfl
  simp only [arithmeticExpSum,h,𝓋                 ,
    sub_mul,𝒺                     ]
theorem arithmeticExpSum_mul (T:ℕ) (f g:ArithmeticFunction ℝ) (t:Torus):
    arithmeticExpSum T (f*g) t=
      ∑ d∈𝒥          1 T,(f d:ℂ)*
        ∑ e∈𝒥          1 (T/d),(g e:ℂ)*fourier ((d:ℤ)*(e:ℤ)) t:=by
  let S:=(𝒥          1 T).sigma (fun n=>n.divisorsAntidiagonal)
  let R:=(𝒥          1 T).sigma (fun d=>𝒥          1 (T/d))
  let φ (p:Σ _:ℕ,ℕ×ℕ):Σ _:ℕ,ℕ:=⟨p.2.1,p.2.2⟩
  have hS (p:Σ _:ℕ,ℕ×ℕ) (hp:p∈S):
      0<p.1∧p.1<=T∧p.2.1*p.2.2=p.1:=by
    obtain ⟨hn,hp⟩:=𝓮.mp                hp
    obtain ⟨hl,hu⟩:=𝒤.mp              hn
    exact ⟨hl,hu,(𝔬.mp                            hp).1⟩
  calc
    _ =∑ p∈S,((f p.2.1:ℂ)*(g p.2.2:ℂ))*fourier (p.1:ℤ) t:=by
      dsimp only [arithmeticExpSum,S]
      rw [𝔤               ]
      apply 𝒡                rfl
      intro n _
      simp only [𝓨                           ,𝓾                 ,𝔑                 ,𝓑             ]
    _ = ∑ p∈R,((f p.1:ℂ)*(g p.2:ℂ))*fourier ((p.1:ℤ)*(p.2:ℤ)) t:=by
      refine 𝕯              (fun p _=>φ p) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hn,hT,heq⟩:=hS p hp
        have hprod:0<p.2.1*p.2.2:=by rwa [heq]
        have hd:=Nat.pos_of_mul_pos_right hprod
        have he:=Nat.pos_of_mul_pos_left hprod
        have hdT:p.2.1<=T:=(𝕂                       _ he).trans (heq▸hT)
        apply 𝓮.mpr               
        refine ⟨𝒤.mpr              ⟨hd,hdT⟩,𝒤.mpr              ⟨he,?_⟩⟩
        apply (𝔄                     hd).2
        change p.2.2*p.2.1<=T
        simpa only [mul_comm p.2.2 p.2.1,heq] using hT
      · intro p hp z hz he
        have hpair₁:=congrArg (fun s:Σ _:ℕ,ℕ=>s.1) he
        have hpair₂:=congrArg (fun s:Σ _:ℕ,ℕ=>s.2) he
        change p.2.1=z.2.1 at hpair₁
        change p.2.2=z.2.2 at hpair₂
        have hfirst:p.1=z.1:=by
          rw [ <-(hS p hp).2.2,<-(hS z hz).2.2,hpair₁,hpair₂]
        exact Sigma.ext hfirst (heq_of_eq (Prod.ext hpair₁ hpair₂))
      · intro p hp
        obtain ⟨hd,he⟩:=𝓮.mp                hp
        have hd₀:=(𝒤.mp              hd).1
        obtain ⟨he₀,heT⟩:=𝒤.mp              he
        have hprod:0<p.1*p.2:=Nat.mul_pos hd₀ he₀
        have hT:p.1*p.2<=T:=by
          rw [mul_comm]
          exact (𝔄                     hd₀).mp heT
        refine ⟨⟨p.1*p.2,p.1,p.2⟩,𝓮.mpr                ⟨?_,?_⟩,rfl⟩
        · exact 𝒤.mpr              ⟨hprod,hT⟩
        · exact 𝔬.mpr                            ⟨rfl,hprod.ne'⟩
      · intro p hp
        dsimp only [φ]
        rw [ <-𝓂           ,(hS p hp).2.2]
    _ =_:=by
      dsimp only [R]
      rw [𝔤               ]
      apply 𝒡                rfl
      intro d _
      rw [𝒲             ]
      exact 𝒡                rfl fun _ _=>mul_assoc _ _ _
def vaughanCutoff (U:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ:=
  ⟨fun n=>if n<=U then f n else 0,by simp⟩
theorem mangoldtSum_vaughan (T U V:ℕ) (t:Torus):
    let u:=vaughanCutoff U (μ:ArithmeticFunction ℝ)
    let v:=vaughanCutoff V Λ
    mangoldtSum T t=
      arithmeticExpSum T v t+
      arithmeticExpSum T (u*𝓘                     ) t-
      arithmeticExpSum T (u*v*ζ) t+
      arithmeticExpSum T ((μ-u)*((Λ-v)*ζ)) t:=by
  intro u v
  rw [ <-arithmeticExpSum_vonMangoldt]
  have hv:Λ=v+u*𝓘                     -u*v*ζ+(μ-u)*(Λ-v)*ζ:=
    vaughan_identity U V
  calc
    _ =arithmeticExpSum T (v+u*𝓘                     -u*v*ζ+(μ-u)*(Λ-v)*ζ) t:=
      congrArg (fun f=>arithmeticExpSum T f t) hv
    _ =_:=by
      simp only [arithmeticExpSum_add,arithmeticExpSum_sub,mul_assoc]
end C1.A284049
end
section
namespace C1.A284049
open AddCircle
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
noncomputable def residueMangoldtPrefix (N q r:ℕ):ℝ:=
  ∑ n∈𝒥          1 N with n %q=r,Λ n
noncomputable def residueMangoldtMean (N q r:ℕ):ℝ:=
  if r.Coprime q then (N:ℝ)/(q.totient:ℝ) else 0
theorem fourier_primeArcCenter_eq_phase (q a n:ℕ):
    fourier (n:ℤ) (primeArcCenter ⟨q,a⟩)=ramanujanPhase q n a:=by
  rw [primeArcCenter,fourier_coe_apply,ramanujanPhase]
  apply congrArg 𝕇          
  simp only [𝓡               ,𝓐                 ,𝒳                     , 𝒼                 ,div_one,𝓂           ]
  ring
theorem ramanujanPhase_mod (q a n:ℕ) (hq:0<q):
    ramanujanPhase q (n %q) a=ramanujanPhase q n a:=by
  let _:NeZero q:=⟨hq.ne'⟩
  have phase (r:ℕ):ramanujanPhase q r a=ē               ((r:ZMod q)*(a:ZMod q)):=by
    rw [ <-𝓂           ,<-𝓡               ,𝖑                  ]
    simp only [ramanujanPhase,𝓡               ]
  rw [phase,phase,ZMod.natCast_mod]
theorem mangoldtSum_primeArcCenter_eq_residuePrefix (N q a:ℕ) (hq:0<q):
    mangoldtSum N (primeArcCenter ⟨q,a⟩)=
      ∑ r∈𝒣            q,(residueMangoldtPrefix N q r:ℂ)*ramanujanPhase q r a:=by
  rw [ <-arithmeticExpSum_vonMangoldt]
  have hm (n:ℕ) (_:n∈𝒥          1 N):n %q∈𝒣            q:=
    𝒰.mpr                (𝖚          n hq)
  unfold arithmeticExpSum
  rw [ <-𝓷                               hm]
  refine 𝒡                rfl fun r _=>?_
  rw [residueMangoldtPrefix,𝓾                 ,𝓑             ]
  refine 𝒡                rfl fun n hn=>?_
  have he:=(𝒠.mp                 hn).2
  rw [fourier_primeArcCenter_eq_phase,<-ramanujanPhase_mod q a n hq,he]
theorem ramanujanPhaseSum_of_coprime {q a:ℕ} (hq:0<q) (ha:a.Coprime q):
    ramanujanPhaseSum q a=(μ q:ℂ):=by
  rw [ramanujanPhaseSum_eq_divisorSum hq,ramanujanDivisorSum]
  have hq₀:q≠0:=hq.ne'
  have hs:(∑ e∈q.divisors,if e∣a then (e:ℤ)*μ (q/e) else 0)=μ q:=by
    rw [𝔅                    1]
    · simp
    · intro e he hne
      have hd:¬e∣a:=by
        intro hd
        have hg:=Nat.dvd_gcd hd (𝓽.mp                he).1
        change a.gcd q=1 at ha
        rw [ha] at hg
        exact hne (Nat.dvd_one.mp hg)
      simp only [if_neg hd]
    · intro hmiss
      exact (hmiss (𝓽.mpr                ⟨one_dvd _,hq₀⟩)).elim
  exact congrArg (fun z:ℤ=>(z:ℂ)) hs
theorem sum_residueMangoldtMean_phase (N q a:ℕ) (hq:0<q) (ha:a.Coprime q):
    (∑ r∈𝒣            q,(residueMangoldtMean N q r:ℂ)*ramanujanPhase q r a)=
      (primeArcWeight q:ℂ)*(N:ℂ):=by
  have he (r:ℕ):(residueMangoldtMean N q r:ℂ)*ramanujanPhase q r a=
      if r.Coprime q then ((N:ℂ)/(q.totient:ℂ))*ramanujanPhase q r a else 0:=by
    by_cases hr:r.Coprime q
    · simp only [residueMangoldtMean,if_pos hr,𝓐                 ,𝒳                     ]
    · simp only [residueMangoldtMean,if_neg hr,𝖅                  ,zero_mul]
  simp_rw [he]
  rw [ <-𝓎                ,<-𝒲             ]
  change ((N:ℂ)/(q.totient:ℂ))*ramanujanPhaseSum q a=_
  rw [ramanujanPhaseSum_of_coprime hq ha,primeArcWeight]
  simp only [𝓐                 ,𝔝                     ,𝒳                     ]
  ring
theorem norm_mangoldtSum_primeArcCenter_sub_le_of_residue (N q a:ℕ) (hq:0<q) (ha:a.Coprime q)
    {B:ℝ} (hB:∀ r<q, |residueMangoldtPrefix N q r-residueMangoldtMean N q r| <=B):
    ‖mangoldtSum N (primeArcCenter ⟨q,a⟩)-(primeArcWeight q:ℂ)*(N:ℂ)‖ <=(q:ℝ)*B:=by
  rw [mangoldtSum_primeArcCenter_eq_residuePrefix N q a hq,<-sum_residueMangoldtMean_phase N q a hq ha,
     <-𝒺                     ]
  calc
    _ ≤ ∑ r∈𝒣            q, ‖(residueMangoldtPrefix N q r:ℂ)*ramanujanPhase q r a-
        (residueMangoldtMean N q r:ℂ)*ramanujanPhase q r a‖ :=norm_sum_le _ _
    _ ≤ ∑ _r∈𝒣            q,B:=by
      refine 𝒧                 fun r hr=>?_
      have hp: ‖ramanujanPhase q r a‖ =1:=by
        rw [ <-fourier_primeArcCenter_eq_phase,fourier_apply,Circle.norm_coe]
      rw [ <-sub_mul,norm_mul,hp,mul_one,<-𝓋                 ,𝒩                ,𝒦               ]
      exact hB r (𝒰.mp                hr)
    _=_:=by simp only [𝒯               ,nsmul_eq_mul,𝓣                ]
end C1.A284049
end
section
namespace C1.A284049
open scoped ArithmeticFunction.vonMangoldt
noncomputable def noncoprimeMangoldtPrefix (N q:ℕ):ℝ:=
  ∑ n∈𝒥          1 N with ¬n.Coprime q,Λ n
theorem noncoprimeMangoldtPrefix_nonneg (N q:ℕ):0<=noncoprimeMangoldtPrefix N q:= 𝓉                 fun _ _=>𝒞                                    
theorem noncoprimeMangoldtPrefix_le (N q:ℕ) (hN:0<N) (hq:0<q):
    noncoprimeMangoldtPrefix N q<=((q:ℝ)+1)*((Nat.log 2 N:ℝ)+1)*𝒝        (N:ℝ):=by
  let S:=(𝒥          1 N).filter (fun n=>¬n.Coprime q)
  let S':=S.filter IsPrimePow
  let P:=𝒣            (q+1)×ˢ 𝒣            (Nat.log 2 N+1)
  have hcut:(∑ n∈S',Λ n)=∑ n∈S,Λ n:=by
    refine 𝔞                 (𝖄                    _ _) fun n hn hmiss=>?_
    exact ć.mpr                                          (fun hp=>hmiss (𝒠.mpr                 ⟨hn,hp⟩))
  have himage:S'⊆P.image (fun pk:ℕ×ℕ=>pk.1^pk.2):=by
    intro n hn
    obtain ⟨hS,hpow⟩:=𝒠.mp                 hn
    obtain ⟨hI,hnc⟩:=𝒠.mp                 hS
    obtain ⟨p,k,hp,hk,hpk⟩:=(isPrimePow_nat_iff n).mp hpow
    have hpd:p∣q:=by
      by_contra hnd
      have hc:=Ĵ                    k (hp.coprime_iff_not_dvd.mpr hnd)
      exact hnc (hpk▸hc)
    have hpq:=𝔔             hq hpd
    have htop:p^k<=N:=hpk.le.trans (𝒤.mp              hI).2
    have hkN:k<=Nat.log 2 N:=𝖔                    (by decide)
      ((Nat.pow_le_pow_left hp.two_le k).trans htop)
    exact 𝓯.mpr                ⟨(p,k),𝒶.mpr                 
      ⟨𝒰.mpr                (𝔢                 hpq),𝒰.mpr                (𝔢                 hkN)⟩,hpk⟩
  have hcard:S'.card<=(q+1)*(Nat.log 2 N+1):=by
    calc
      _<=(P.image (fun pk:ℕ×ℕ=>pk.1^pk.2)).card:=𝔩                   himage
      _<=P.card:=𝕐                   
      _=_:=by simp [P]
  have hlog:0<=𝒝        (N:ℝ):=𝒷               (by exact_mod_cast hN)
  change (∑ n∈S,Λ n)<=_
  rw [ <-hcut]
  calc
    _ ≤ ∑ _n∈S',𝒝        (N:ℝ):=by
      refine 𝒧                 fun n hn=>?_
      obtain ⟨hl,hu⟩:=𝒤.mp              (𝒠.mp                 (𝒠.mp                 hn).1).1
      exact 𝒿.trans                                    
        (𝒸               (by exact_mod_cast hl) (by exact_mod_cast hu))
    _=(S'.card:ℝ)*𝒝        (N:ℝ):=by simp only [𝒯               ,nsmul_eq_mul]
    _<=_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog
theorem abs_residueMangoldtPrefix_sub_mean_le_of_not_coprime (N q r:ℕ) (hr:¬r.Coprime q):
    |residueMangoldtPrefix N q r-residueMangoldtMean N q r| <=noncoprimeMangoldtPrefix N q:=by
  have hN:0<=residueMangoldtPrefix N q r:=𝓉                 fun _ _=>𝒞                                    
  rw [residueMangoldtMean,if_neg hr,sub_zero,abs_of_nonneg hN]
  apply 𝒱                                    
  · intro n hn
    obtain ⟨hnI,hnr⟩:=𝒠.mp                 hn
    refine 𝒠.mpr                 ⟨hnI,fun hcop=>hr ?_⟩
    rw [ <-hnr,ZMod.coprime_mod_iff_coprime]
    exact hcop
  · exact fun _ _ _=>𝒞                                    
end C1.A284049
end
section
namespace C1.A284049
open scoped ArithmeticFunction.vonMangoldt
noncomputable def twistedMangoldtPrefix (N:ℕ) {q:ℕ} (χ:DirichletCharacter ℂ q):ℂ:=
  ∑ n∈𝒥          1 N,χ (n:ZMod q)*(Λ n:ℂ)
noncomputable def principalTerm (N:ℕ) {q:ℕ} (χ:DirichletCharacter ℂ q):ℂ:=by
  classical
  exact if χ=1 then N else 0
noncomputable def twistedMangoldtError (N:ℕ) {q:ℕ} (χ:DirichletCharacter ℂ q):ℂ:=
  twistedMangoldtPrefix N χ-principalTerm N χ
theorem abs_residueMangoldtPrefix_sub_mean_le_of_characters (N q r:ℕ) (hq:0<q)
    (hr:r<q) (hc:r.Coprime q)
    {B:ℝ} (hB:∀ χ:DirichletCharacter ℂ q, ‖twistedMangoldtError N χ‖ <=B):
    |residueMangoldtPrefix N q r-residueMangoldtMean N q r| <=B:=by
  classical
  let _:NeZero q:=⟨hq.ne'⟩
  let φ:=q.totient
  have hφ:0<(φ:ℝ):=𝖉.mpr            (𝔗.mpr               hq)
  have hφ₀:(φ:ℂ)≠0:=𝔦.mpr                (𝔗.mpr               hq).ne'
  let u:=(r:ZMod q)
  have hu:IsUnit u:=(𝓻                       r q).mpr hc
  have huinv:IsUnit u⁻¹:=by
    obtain ⟨v,hv⟩:=hu
    rw [ <-hv,ZMod.inv_coe_unit]
    exact (v⁻¹).isUnit
  have hres (n:ℕ):u=(n:ZMod q)↔n %q=r:=by
    change (r:ZMod q)=(n:ZMod q)↔_
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hr,eq_comm]
  have hprefix:(∑ χ:DirichletCharacter ℂ q,χ u⁻¹*twistedMangoldtPrefix N χ)=
      (φ:ℂ)*(residueMangoldtPrefix N q r:ℂ):=by
    unfold twistedMangoldtPrefix
    simp_rw [𝒲             ,<-mul_assoc]
    rw [𝔎              ]
    simp_rw [ <-𝓑             ,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    rw [residueMangoldtPrefix,𝓎                ,𝓾                 ,𝒲             ]
    refine 𝒡                rfl fun n _=>?_
    by_cases hn:n %q=r
    · simp only [if_pos hn,if_pos ((hres n).2 hn),φ]
    · have hz:u≠(n:ZMod q):=fun he=>hn ((hres n).1 he)
      simp only [if_neg hn,if_neg hz,𝖅                  ,zero_mul,mul_zero]
  have hprincipal:(∑ χ:DirichletCharacter ℂ q,χ u⁻¹*principalTerm N χ)=(N:ℂ):=by
    rw [𝔅                    1]
    · simp only [principalTerm,if_true,MulChar.one_apply huinv,one_mul]
    · intro χ _ hχ
      simp only [principalTerm,if_neg hχ,mul_zero]
    · simp
  have hsum:(∑ χ:DirichletCharacter ℂ q,χ u⁻¹*twistedMangoldtError N χ)=
      (φ:ℂ)*(↑(residueMangoldtPrefix N q r-residueMangoldtMean N q r):ℂ):=by
    simp_rw [twistedMangoldtError,mul_sub,𝒺                     ,hprefix,hprincipal]
    simp only [residueMangoldtMean,if_pos hc,𝓋                 ,𝓐                 , 𝒳                     ,mul_sub]
    congr 1
    change (N:ℂ)=(φ:ℂ)*((N:ℂ)/(φ:ℂ))
    rw [ <-mul_div_assoc,mul_div_cancel_left₀ _ hφ₀]
  have hupper: ‖∑ χ:DirichletCharacter ℂ q,χ u⁻¹*twistedMangoldtError N χ‖ <=(φ:ℝ)*B:=by
    calc
      _<=∑ χ:DirichletCharacter ℂ q, ‖χ u⁻¹*twistedMangoldtError N χ‖ :=norm_sum_le _ _
      _ ≤∑ _χ:DirichletCharacter ℂ q,B:=by
        refine 𝒧                 fun χ _=>?_
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hB χ)
      _ = _:=by
        rw [𝒯               ,nsmul_eq_mul,Finset.card_univ,<-Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  rw [hsum,norm_mul,𝕉                   ,𝒩                ,𝒦               ] at hupper
  exact (mul_le_mul_iff_of_pos_left hφ).1 hupper
theorem norm_twistedMangoldtError_le_of_primitive (N q:ℕ) (hq:0<q)
    (χ:DirichletCharacter ℂ q) {B:ℝ}
    (hB:∀ d≤q,0<d->∀ ψ:DirichletCharacter ℂ d,ψ.IsPrimitive->
      ‖twistedMangoldtError N ψ‖ <=B):
    ‖twistedMangoldtError N χ‖ <=B+noncoprimeMangoldtPrefix N q:=by
  classical
  let _:NeZero q:=⟨hq.ne'⟩
  let ψ:=χ.primitiveCharacter
  have hprincipal:χ=1↔ψ=1:=by
    constructor
    · rintro rfl
      exact DirichletCharacter.primitiveCharacter_one
    · intro hψ
      have he:=congrArg (DirichletCharacter.changeLevel χ.conductor_dvd_level) hψ
      simpa only [ψ,DirichletCharacter.changeLevel_primitiveCharacter,DirichletCharacter.changeLevel_one] using he
  have hmain:principalTerm N χ=principalTerm N ψ:=by
    unfold principalTerm
    by_cases hχ:χ=1
    · simp only [if_pos hχ,if_pos (hprincipal.mp hχ)]
    · simp only [if_neg hχ,if_neg (fun h=>hχ (hprincipal.mpr h))]
  have hdiff: ‖twistedMangoldtPrefix N χ-twistedMangoldtPrefix N ψ‖ <=
      noncoprimeMangoldtPrefix N q:=by
    rw [twistedMangoldtPrefix,twistedMangoldtPrefix,<-𝒺                     ,
      noncoprimeMangoldtPrefix,𝓎                ]
    refine (norm_sum_le _ _).trans (𝒧                 fun n _=>?_)
    by_cases hcop:n.Coprime q
    · have he:=χ.primitiveCharacter_apply_of_isCoprime (a:=(n:ℤ))
        (Nat.isCoprime_iff_coprime.mpr hcop)
      simp only [𝓡               ] at he
      simp only [ψ,he,sub_self,norm_zero,if_neg (not_not_intro hcop)]
      exact le_rfl
    · have hz:χ (n:ZMod q)=0:=
        MulChar.map_nonunit χ (fun hu=>hcop ((𝓻                       n q).mp hu))
      rw [hz,zero_mul,zero_sub,norm_neg,norm_mul,𝒩                ,𝒦               ,
        abs_of_nonneg 𝒞                                    ,if_pos hcop]
      exact mul_le_of_le_one_left 𝒞                                     (ψ.norm_le_one _)
  have hd:0<χ.conductor:=Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hq
  have hψ:=hB χ.conductor (𝔔             hq χ.conductor_dvd_level) hd ψ χ.primitiveCharacter_isPrimitive
  have heq:twistedMangoldtError N χ=twistedMangoldtError N ψ+
      (twistedMangoldtPrefix N χ-twistedMangoldtPrefix N ψ):=by
    unfold twistedMangoldtError
    rw [hmain]
    ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hψ hdiff)
end C1.A284049
end
section
namespace C1.A284049
open AddCircle
open scoped ArithmeticFunction.vonMangoldt
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
theorem norm_mangoldtSum_sub_mean_trivial (N q:ℕ) (hq:0<q) (t:Torus):
    ‖mangoldtSum N t-(primeArcWeight q:ℂ)*(N:ℂ)‖ <=
      (N:ℝ)*(1+𝒝        (N:ℝ)):=by
  have hsum: ‖mangoldtSum N t‖ <=(N:ℝ)*𝒝        (N:ℝ):=by
    rw [ <-arithmeticExpSum_vonMangoldt,arithmeticExpSum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n∈𝒥          1 N,𝒝        (N:ℝ):=by
        refine 𝒧                 fun n hn=>?_
        obtain ⟨hl,hu⟩:=𝒤.mp              hn
        have hphase: ‖fourier (n:ℤ) t‖ =1:=by rw [fourier_apply,Circle.norm_coe]
        rw [norm_mul,hphase,mul_one,𝒩                ,𝒦               ,
          abs_of_nonneg 𝒞                                    ]
        exact 𝒿.trans                                    
          (𝒸               (by exact_mod_cast hl) (by exact_mod_cast hu))
      _=_:=by simp [𝕧           ,nsmul_eq_mul]
  have hweight: ‖(primeArcWeight q:ℂ)*(N:ℂ)‖ <=(N:ℝ):=by
    rw [norm_mul,𝒩                ,𝒦               ,𝕉                   ]
    exact mul_le_of_le_one_left (𝒨               _) (abs_primeArcWeight_le_one hq)
  calc
    _<= ‖mangoldtSum N t‖ + ‖(primeArcWeight q:ℂ)*(N:ℂ)‖ :=norm_sub_le _ _
    _<=(N:ℝ)*𝒝        (N:ℝ)+(N:ℝ):=add_le_add hsum hweight
    _=_:=by ring
theorem norm_mangoldtSum_primeArcCenter_sub_le_of_primitive (N q a:ℕ)
    (hq:0<q) (ha:a.Coprime q) {B:ℝ} (hB₀:0<=B)
    (hB:∀ d≤q,0<d->∀ ψ:DirichletCharacter ℂ d,ψ.IsPrimitive->
      ‖twistedMangoldtError N ψ‖ <=B):
    ‖mangoldtSum N (primeArcCenter ⟨q,a⟩)-(primeArcWeight q:ℂ)*(N:ℂ)‖ <=
      (q:ℝ)*(B+noncoprimeMangoldtPrefix N q):=by
  apply norm_mangoldtSum_primeArcCenter_sub_le_of_residue N q a hq ha
  intro r hr
  by_cases hc:r.Coprime q
  · exact abs_residueMangoldtPrefix_sub_mean_le_of_characters N q r hq hr hc
      (fun χ=>norm_twistedMangoldtError_le_of_primitive N q hq χ hB)
  · exact (abs_residueMangoldtPrefix_sub_mean_le_of_not_coprime N q r hc).trans
      (le_add_of_nonneg_left hB₀)
def PrimitiveMangoldtEstimate:Prop:=
  ∃ C :ℝ,0<=C∧∃ N₀:ℕ,∀ N≥N₀,∀ d:ℕ,0<d->
    (d:ℝ)<=𝒝        (N:ℝ)^40->
    ∀ χ:DirichletCharacter ℂ d,χ.IsPrimitive->
      ‖twistedMangoldtError N χ‖ <=C*(N:ℝ)/𝒝        (N:ℝ)^240
theorem rational_prefix_large_of_primitive {N₀ N q a:ℕ} {H X C:ℝ}
    (hH:16<=H) (hX:0<X) (hC:0<=C) (hcoef:4*C*(4:ℝ)^240<=H)
    (hpolynomial:16*H^222<=X) (hN:0<N) (hNN₀:N₀<=N)
    (hNX:(N:ℝ)<=2*X) (hq:0<q) (ha:a.Coprime q) (hqH:(q:ℝ)<=H^20)
    (hlog₀:H/4<=𝒝        (N:ℝ)) (hlog₁:𝒝        (N:ℝ)<=2*H)
    (hcount:(Nat.log 2 N:ℝ)+1<=2*H)
    (hprim:∀ M≥N₀,∀ d:ℕ,0<d->(d:ℝ)<=𝒝        (M:ℝ)^40->
      ∀ χ:DirichletCharacter ℂ d,χ.IsPrimitive->
        ‖twistedMangoldtError M χ‖ <=C*(M:ℝ)/𝒝        (M:ℝ)^240):
    ‖mangoldtSum N (primeArcCenter ⟨q,a⟩)-(primeArcWeight q:ℂ)*(N:ℂ)‖ <=X/H^180:=by
  let L:=𝒝        (N:ℝ)
  let B:=C*(N:ℝ)/L^240
  have hHp:0<H:=by linarith only [hH]
  have hH₁:1<=H:=by linarith only [hH]
  have hLp:0<L:=lt_of_lt_of_le (by positivity:0<H/4) hlog₀
  have hB:0<=B:=by dsimp only [B];positivity
  have hqL:(q:ℝ)<=L^40:=by
    have hsq:H<=(H/4)^2:=by
      have hx:=mul_le_mul_of_nonneg_right hH hHp.le
      nlinarith only [hx]
    calc
      _<=H^20:=hqH
      _<=((H/4)^2)^20:=pow_le_pow_left₀ hHp.le hsq _
      _=(H/4)^40:=by rw [ <-pow_mul]
      _<=L^40:=pow_le_pow_left₀ (by positivity) hlog₀ _
  have hraw:=norm_mangoldtSum_primeArcCenter_sub_le_of_primitive N q a hq ha hB
    (fun d hd hd₀ χ hχ=>hprim N hNN₀ d hd₀ ((𝓅.mpr           hd).trans hqL) χ hχ)
  have herr:B<=(2*C*(4:ℝ)^240)*X/H^240:=by
    calc
      _ ≤C*(2*X)/L^240:=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hNX hC) (by positivity)
      _ ≤C*(2*X)/(H/4)^240:=div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hlog₀ _)
      _=_:=by rw [div_pow];field_simp
  have hmain:(q:ℝ)*B<=X/(2*H^180):=by
    calc
      _ ≤H^20*((2*C*(4:ℝ)^240)*X/H^240):=
        mul_le_mul hqH herr hB (by positivity)
      _ ≤ _ :=by
        refine (le_div_iff₀ (by positivity:0<2*H^180)).2 ?_
        have hc:4*C*(4:ℝ)^240<=H^40:=hcoef.trans (by
          simpa only [pow_one] using pow_le_pow_right₀ hH₁ (show 1<=40 by decide))
        calc
          _=(4*C*(4:ℝ)^240)*X/H^40:=by field_simp;ring
          _ ≤H^40*X/H^40:=div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc hX.le) (by positivity)
          _=_:=by field_simp
  have hbad:noncoprimeMangoldtPrefix N q<=8*H^22:=by
    have hq':(q:ℝ)+1<=2*H^20:=by
      have ht:1<=H^20:=one_le_pow₀ hH₁
      linarith only [hqH,ht]
    refine (noncoprimeMangoldtPrefix_le N q hN hq).trans ?_
    calc
      _ ≤(2*H^20)*(2*H)*(2*H):=
        mul_le_mul (mul_le_mul hq' hcount (by positivity) (by positivity)) hlog₁ hLp.le (by positivity)
      _=_:=by ring
  have hnonunit:(q:ℝ)*noncoprimeMangoldtPrefix N q<=X/(2*H^180):=by
    calc
      _<=H^20*(8*H^22):=mul_le_mul hqH hbad (noncoprimeMangoldtPrefix_nonneg _ _) (by positivity)
      _ ≤_:=by
        refine (le_div_iff₀ (by positivity:0<2*H^180)).2 ?_
        convert hpolynomial using 1<;>first | rfl | ring
  refine hraw.trans ?_
  rw [mul_add]
  exact (add_le_add hmain hnonunit).trans_eq (by field_simp;ring)
theorem rational_prefix_small_at_scale {N q a:ℕ} {H Z:ℝ}
    (hH:1<=H) (hZ:0<=Z) (hq:0<q) (hNZ:(N:ℝ)<=Z)
    (hlogN:𝒝        (N:ℝ)<=2*H) (hsmall:3*H^181<=Z):
    ‖mangoldtSum N (primeArcCenter ⟨q,a⟩)-(primeArcWeight q:ℂ)*(N:ℂ)‖ <=Z^2/H^180:=by
  have hlog₀:0<=𝒝        (N:ℝ):=by
    by_cases hn:N=0
    · simp [hn]
    · exact 𝒷               (by exact_mod_cast 𝓄                  hn)
  calc
    _<=(N:ℝ)*(1+𝒝        (N:ℝ)):=norm_mangoldtSum_sub_mean_trivial N q hq _
    _ ≤Z*(3*H):=mul_le_mul hNZ (by linarith only [hH,hlogN])
      (by linarith only [hlog₀]) hZ
    _ ≤ _:=by
      refine (le_div_iff₀ (pow_pos (zero_lt_one.trans_le hH) _)).2 ?_
      calc
        _=3*H^181*Z:=by ring
        _<=Z*Z:=mul_le_mul_of_nonneg_right hsmall hZ
        _=_:=by ring
end C1.A284049
end
section
namespace C1.A284049
open AddCircle
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
end C1.A284049
end
section
namespace C1.A284049
end C1.A284049
end
section
namespace C1.A284049
open AddCircle
open scoped ComplexConjugate
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
noncomputable def hyperbolaLinearAt (T:ℕ) (R:Finset ℕ) (b:ℕ->ℂ)
    (t:Torus) (m:ℕ):ℂ:=
  ∑ n∈R,if m*n<=T then b n*fourier ((m:ℤ)*(n:ℤ)) t else 0
noncomputable def hyperbolaKernel (T:ℕ) (S:Finset ℕ) (t:Torus) (n r:ℕ):ℂ:=
  ∑ m∈S with m*n<=T∧m*r<=T,
    fourier ((m:ℤ)*((n:ℤ)-(r:ℤ))) t
theorem norm_sum_weighted_sq_le {ι:Type*} (S:Finset ι) {a b:ι->ℂ}
    (ha:∀ i∈S, ‖a i‖ <=1):
    ‖∑ i∈S,a i*b i‖ ^2<=(S.card:ℝ)*∑ i∈S, ‖b i‖ ^2:=by
  have hnorm: ‖∑ i∈S,a i*b i‖ <=∑ i∈S, ‖b i‖ :=by
    refine (norm_sum_le _ _).trans (𝒧                 fun i hi=>?_)
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha i hi) (norm_nonneg (b i))
  have h:=Finset.sum_mul_sq_le_sq_mul_sq S (fun _=>(1:ℝ)) (fun i=> ‖b i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by simpa using h)
theorem sum_hyperbolaNormSq_eq (T:ℕ) (S R:Finset ℕ) (b:ℕ->ℂ) (t:Torus):
    (↑(∑ m∈S, ‖hyperbolaLinearAt T R b t m‖ ^2:ℝ):ℂ)=
      ∑ n∈R,∑ r∈R,b n*conj (b r)*hyperbolaKernel T S t n r:=by
  classical
  let c (m n:ℕ):ℂ:=if m*n<=T then b n*fourier ((m:ℤ)*(n:ℤ)) t else 0
  have hLin (m:ℕ):hyperbolaLinearAt T R b t m=∑ n∈R,c m n:=rfl
  calc
    _ =∑ m∈S,∑ n∈R,∑ r∈R,c m n*conj (c m r):=by
      rw [𝓾                 ]
      apply 𝒡                rfl
      intro m _
      rw [𝔐                 ,<-Complex.mul_conj',hLin,map_sum,𝓑             ]
      simp only [𝒲             ]
    _ =∑ n∈R,∑ r∈R,∑ m∈S,c m n*conj (c m r):=by
      rw [𝔎              ]
      exact 𝒡                rfl fun _ _=>𝔎              
    _ = _ :=by
      apply 𝒡                rfl
      intro n _
      apply 𝒡                rfl
      intro r _
      rw [hyperbolaKernel,𝒲             ,𝓎                ]
      apply 𝒡                rfl
      intro m _
      by_cases hn:m*n<=T<;>by_cases hr:m*r<=T
      · simp only [c,hn,hr,and_self,if_true,map_mul]
        have hf:fourier ((m:ℤ)*(n:ℤ)) t*conj (fourier ((m:ℤ)*(r:ℤ)) t)=
            fourier ((m:ℤ)*((n:ℤ)-(r:ℤ))) t:=by
          rw [ <-fourier_neg,<-fourier_add]
          apply congrArg (fun z:ℤ=>fourier z t)
          ring
        calc
          _ = b n*conj (b r)*
              (fourier ((m:ℤ)*(n:ℤ)) t*conj (fourier ((m:ℤ)*(r:ℤ)) t)):=by ring
          _=_:=by rw [hf]
      · simp [c,hn,hr]
      · simp [c,hn,hr]
      · simp [c,hn,hr]
theorem norm_hyperbolaBilinear_sq_le (T:ℕ) (S R:Finset ℕ) (a b:ℕ->ℂ)
    (t:Torus) {B:ℝ} (hB:0<=B)
    (ha:∀ m∈S, ‖a m‖ <=1) (hb:∀ n∈R, ‖b n‖ <=B):
    ‖∑ m∈S,a m*hyperbolaLinearAt T R b t m‖ ^2<=
      (S.card:ℝ)*(B^2*∑ n∈R,∑ r∈R, ‖hyperbolaKernel T S t n r‖):=by
  refine (norm_sum_weighted_sq_le S ha).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hnonneg:(0:ℝ)<=∑ m∈S, ‖hyperbolaLinearAt T R b t m‖ ^2:= 𝓉                 fun _ _=>sq_nonneg _
  have he: ‖(↑(∑ m∈S, ‖hyperbolaLinearAt T R b t m‖ ^2:ℝ):ℂ)‖ =
      ∑ m∈S, ‖hyperbolaLinearAt T R b t m‖ ^2:=by
    rw [𝒩                ,𝒦               ,abs_of_nonneg hnonneg]
  rw [ <-he,sum_hyperbolaNormSq_eq]
  refine (norm_sum_le _ _).trans ?_
  simp only [𝒲             ]
  refine 𝒧                 fun n hn=>(norm_sum_le _ _).trans ?_
  refine 𝒧                 fun r hr=>?_
  rw [norm_mul,norm_mul,𝓪                ,pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hb n hn) (hb r hr) (norm_nonneg _) hB) (norm_nonneg _)
theorem norm_Ioc_fourier_eq (L U:ℕ) (t:Torus):
    ‖∑ m∈𝒬          L U,fourier (m:ℤ) t‖ = ‖unweightedSum (U-L) t‖ :=by
  have hindex:
      (∑ m∈𝒬          L U,fourier (m:ℤ) t)=
        ∑ j∈𝒥          1 ((U-L:ℕ):ℤ),fourier ((L:ℤ)+j) t:=by
    refine 𝕯              (fun m _=>(m:ℤ)-(L:ℤ)) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmL,hmU⟩:=𝒪.mp              hm
      exact 𝒤.mpr              ⟨by omega,by omega⟩
    · intro m _ n _ h
      omega
    · intro j hj
      obtain ⟨hj₁,hj₂⟩:=𝒤.mp              hj
      refine ⟨((L:ℤ)+j).toNat,𝒪.mpr              ⟨by omega,by omega⟩,by omega⟩
    · intro m _
      apply congrArg (fun z:ℤ=>fourier z t)
      omega
  rw [hindex,norm_shiftedUnweightedSum_eq]
theorem norm_hyperbolaKernel_swap (T:ℕ) (S:Finset ℕ) (t:Torus) (n r:ℕ):
    ‖hyperbolaKernel T S t n r‖ = ‖hyperbolaKernel T S t r n‖ :=by
  have h:hyperbolaKernel T S t n r=conj (hyperbolaKernel T S t r n):=by
    unfold hyperbolaKernel
    have hfilter:S.filter (fun m=>m*r<=T∧m*n<=T)=
        S.filter (fun m=>m*n<=T∧m*r<=T):=
      Finset.filter_congr fun _ _=>and_comm
    rw [hfilter,map_sum]
    refine 𝒡                rfl (fun m _=>?_)
    rw [ <-fourier_neg]
    apply congrArg (fun z:ℤ=>fourier z t)
    ring
  rw [h,𝓪                ]
theorem norm_hyperbolaKernel_Ioc_eq (T L U n r:ℕ) (hn:0<n)
    (hrn:r<=n) (α:ℝ):
    ‖hyperbolaKernel T (𝒬          L U) (α:Torus) n r‖ =
      ‖unweightedSum (min U (T/n)-L) ((((n-r:ℕ):ℝ)*α:ℝ):Torus)‖ :=by
  let V:=min U (T/n)
  have hindex:(𝒬          L U).filter (fun m=>m*n<=T∧m*r<=T)= 𝒬          L V:=by
    ext m
    simp only [𝒠                ,𝒪             ,V,le_min_iff,𝔄                     hn]
    exact ⟨fun h=>⟨h.1.1,h.1.2,h.2.1⟩,
      fun h=>⟨⟨h.1,h.2.1⟩,h.2.2,(𝓇                   m hrn).trans h.2.2⟩⟩
  dsimp only [hyperbolaKernel]
  rw [hindex]
  have hphase (m:ℕ):fourier ((m:ℤ)*((n:ℤ)-(r:ℤ))) (α:Torus)=
      fourier (m:ℤ) ((((n-r:ℕ):ℝ)*α:ℝ):Torus):=by
    rw [fourier_coe_apply,fourier_coe_apply]
    push_cast [𝔡            hrn]
    apply congrArg 𝕇          
    ring
  simp_rw [hphase]
  exact norm_Ioc_fourier_eq L V _
theorem sum_norm_hyperbolaKernel_left_le {α:ℝ} (a:ℚ)
    (happrox: |α-(a:ℝ)| <=1/(a.den:ℝ)^2)
    (T L U M n:ℕ) (R:Finset ℕ) (hn:0<n) (hnM:n<=M)
    (hR:∀ r∈R,0<r∧r<=M):
    (∑ r∈R, ‖hyperbolaKernel T (𝒬          L U) (α:Torus) n r‖)<=
      2 *(((M/(a.den/2+1)+1:ℕ):ℝ)*
        (2*((U-L:ℕ):ℝ)+2*(a.den:ℝ)*(1+𝒝        (a.den:ℝ)))):=by
  let P:=R.filter (fun r=>r<=n)
  let Q:=R.filter (fun r=>¬r<=n)
  let gap₁ (r:ℕ):=n-r
  let gap₂ (r:ℕ):=r-n
  let len (r:ℕ):=min U (T/r)-L
  let value (r d:ℕ):= ‖unweightedSum (len r) ((((d:ℝ)*α:ℝ):Torus))‖
  let K:=((M/(a.den/2+1)+1:ℕ):ℝ)*
    (2*((U-L:ℕ):ℝ)+2*(a.den:ℝ)*(1+𝒝        (a.den:ℝ)))
  have hlen (r:ℕ):len r<=U-L:=Nat.sub_le_sub_right (min_le_left _ _) _
  have hinj₁:đ         gap₁ ↑P:=by
    intro x hx y hy he
    have hx':=(𝒠.mp                 hx).2
    have hy':=(𝒠.mp                 hy).2
    change n-x=n-y at he
    omega
  have hinj₂:đ         gap₂ ↑Q:=by
    intro x hx y hy he
    have hx':=(𝒠.mp                 hx).2
    have hy':=(𝒠.mp                 hy).2
    change x-n=y-n at he
    omega
  have hcap₁ (d:ℕ) (hd:d∈P.image gap₁):d<=M:=by
    obtain ⟨r,_,rfl⟩:=𝓯.mp                hd
    exact (𝕅          _ _).trans hnM
  have hcap₂ (d:ℕ) (hd:d∈Q.image gap₂):d<=M:=by
    obtain ⟨r,hr,rfl⟩:=𝓯.mp                hd
    exact (𝕅          _ _).trans (hR r (𝒠.mp                 hr).1).2
  have hP:(∑ r∈P, ‖hyperbolaKernel T (𝒬          L U) (α:Torus) n r‖)<=K:=by
    calc
      _ =∑ r∈P,value n (gap₁ r):=by
        refine 𝒡                rfl (fun r hr=>?_)
        exact norm_hyperbolaKernel_Ioc_eq T L U n r hn (𝒠.mp                 hr).2 α
      _=∑ d∈P.image gap₁,value n d:=(𝔥                hinj₁).symm
      _ ≤K:=sum_norm_unweightedSum_le_of_dirichlet a happrox (P.image gap₁) M (U-L)
        (fun _=>len n) hcap₁ (fun _ _=>hlen n)
  have hQ:(∑ r∈Q, ‖hyperbolaKernel T (𝒬          L U) (α:Torus) n r‖)<=K:=by
    calc
      _ =∑ r∈Q,value (n+gap₂ r) (gap₂ r):=by
        refine 𝒡                rfl (fun r hr=>?_)
        obtain ⟨hrR,hrn⟩:=𝒠.mp                 hr
        have he:n+gap₂ r=r:=by dsimp [gap₂];omega
        rw [he,norm_hyperbolaKernel_swap]
        exact norm_hyperbolaKernel_Ioc_eq T L U r n (hR r hrR).1 (by omega) α
      _=∑ d∈Q.image gap₂,value (n+d) d:=by rw [𝔥                hinj₂]
      _ ≤K:=sum_norm_unweightedSum_le_of_dirichlet a happrox (Q.image gap₂) M (U-L)
        (fun d=>len (n+d)) hcap₂ (fun d _=>hlen (n+d))
  have h:=add_le_add hP hQ
  dsimp only [P,Q] at h
  rw [𝓗                                   ] at h
  exact h.trans_eq (by change K+K=2*K;ring)
theorem norm_hyperbolaBilinear_Ioc_sq_le_of_dirichlet {α:ℝ} (a₀:ℚ)
    (happrox: |α-(a₀:ℝ)| <=1/(a₀.den:ℝ)^2)
    (T L U M:ℕ) (R:Finset ℕ) (a b:ℕ->ℂ) {B:ℝ} (hB:0<=B)
    (ha:∀ m∈𝒬          L U, ‖a m‖ <=1) (hb:∀ n∈R, ‖b n‖ <=B)
    (hR:∀ n∈R,0<n∧n<=M):
    ‖∑ m∈𝒬          L U,a m*hyperbolaLinearAt T R b (α:Torus) m‖ ^2<=
      ((U -L:ℕ):ℝ)*B^2*(R.card:ℝ)*
        (2*(((M/(a₀.den/2+1)+1:ℕ):ℝ)*
          (2*((U-L:ℕ):ℝ)+2*(a₀.den:ℝ)*(1+𝒝        (a₀.den:ℝ))))):=by
  let H:=2*(((M/(a₀.den/2+1)+1:ℕ):ℝ)*
    (2*((U-L:ℕ):ℝ)+2*(a₀.den:ℝ)*(1+𝒝        (a₀.den:ℝ))))
  have hsum:(∑ n∈R,∑ r∈R, ‖hyperbolaKernel T (𝒬          L U) (α:Torus) n r‖)<=
      (R.card:ℝ)*H:=by
    calc
      _ ≤∑ _n∈R,H:=𝒧                 fun n hn=>
        sum_norm_hyperbolaKernel_left_le a₀ happrox T L U M n R (hR n hn).1 (hR n hn).2 hR
      _=_:=by simp only [𝒯               ,nsmul_eq_mul]
  refine (norm_hyperbolaBilinear_sq_le T (𝒬          L U) R a b (α:Torus) hB ha hb).trans ?_
  rw [𝖊           ]
  calc
    _<=((U-L:ℕ):ℝ)*(B^2*((R.card:ℝ)*H)):=by gcongr
    _ = _:=by
      change ((U-L:ℕ):ℝ)*(B^2*((R.card:ℝ)*H))=
        ((U-L:ℕ):ℝ)*B^2*(R.card:ℝ)*H
      ring
end C1.A284049
end
section
namespace C1.A284049
open AddCircle
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
noncomputable def typeIIBlockBound (T U V q:ℕ) (B:ℝ):ℝ:=
  8 * (T:ℝ)*B^2*
    (4*((T:ℝ)/(q:ℝ))+(T:ℝ)/(V:ℝ)+
      (2*((T:ℝ)/(U:ℝ))+(q:ℝ))*(1+𝒝        (q:ℝ)))
theorem cast_nat_div_le (T n:ℕ) (hn:0<n):
    ((T/n:ℕ):ℝ)<=(T:ℝ)/(n:ℝ):=
  (le_div_iff₀ (by exact_mod_cast hn)).2 (by exact_mod_cast 𝔏                   T n)
theorem norm_typeII_block_sq_le {α:ℝ} (a₀:ℚ)
    (happrox: |α-(a₀:ℝ)| <=1/(a₀.den:ℝ)^2)
    (T U V L P:ℕ) (hU:0<U) (hV:0<V) (hUL:U<=L)
    (hP:P<=T/(V+1)) (hspan:P-L<=2*L)
    (a b:ℕ->ℂ) {B:ℝ} (hB:0<=B)
    (ha:∀ m∈𝒬          L P, ‖a m‖ <=1)
    (hb:∀ n∈𝒬          V (T/L), ‖b n‖ <=B):
    ‖∑ m∈𝒬          L P,a m*hyperbolaLinearAt T (𝒬          V (T/L)) b (α:Torus) m‖ ^2<=
      typeIIBlockBound T U V a₀.den B:=by
  let q:=a₀.den
  let w:=q/2+1
  let M:=T/L
  let S:=P-L
  let H:=1+𝒝        (q:ℝ)
  let R:=𝒬          V M
  have hL:0<L:=hU.trans_le hUL
  have hq:0<(q:ℝ):=by exact_mod_cast a₀.den_pos
  have hH:0<=H:=by
    dsimp [H]
    have:=𝒷               (show (1:ℝ)<=q by exact_mod_cast a₀.den_pos)
    linarith
  have hR (n:ℕ) (hn:n∈R):0<n∧n<=M:=by
    obtain ⟨hl,hu⟩:=𝒪.mp              hn
    exact ⟨hV.trans hl,hu⟩
  have hraw:=norm_hyperbolaBilinear_Ioc_sq_le_of_dirichlet a₀ happrox T L P M R a b hB ha hb hR
  have hRC:(R.card:ℝ)<=M:=by
    rw [show R.card=M-V by exact 𝖊            V M]
    exact_mod_cast 𝕅          M V
  have hSM:(S:ℝ)*(M:ℝ)<=2*(T:ℝ):=by
    have hNat:S*M<=2*T:=by
      calc
        _<=(2*L)*M:=Nat.mul_le_mul_right _ hspan
        _=2*(M*L):=by ring
        _<=_:=𝓇                   _ (𝔏                   T L)
    exact_mod_cast hNat
  have hS:(S:ℝ)<=(T:ℝ)/(V:ℝ):=by
    have hNat:S<=T/V:=
      ((𝕅          P L).trans hP).trans (𝔯                   (𝔨           V) hV)
    exact (show (S:ℝ)<=((T/V:ℕ):ℝ) by exact_mod_cast hNat).trans (cast_nat_div_le T V hV)
  have hM:(M:ℝ)<=(T:ℝ)/(U:ℝ):=
    (show (M:ℝ)<=((T/U:ℕ):ℝ) by exact_mod_cast 𝔯                   hUL hU).trans
      (cast_nat_div_le T U hU)
  have hcount:(((M/w+1:ℕ):ℝ))<=2*(M:ℝ)/(q:ℝ)+1:=by
    rw [𝓱           ,𝓧           ]
    gcongr
    refine (le_div_iff₀ hq).2 ?_
    have hwidth:q<=2*w:=by dsimp [w];omega
    have hn:(M/w)*q<=2*M:=by
      calc
        _<=(M/w)*(2*w):=𝓇                   _ hwidth
        _=2*((M/w)*w):=by ring
        _<=_:=𝓇                   _ (𝔏                   M w)
    exact_mod_cast hn
  have hfactor:2*((((M/w+1:ℕ):ℝ))*(2*(S:ℝ)+2*(q:ℝ)*H))<=
      4 *(4*((T:ℝ)/(q:ℝ))+(T:ℝ)/(V:ℝ)+
        (2*((T:ℝ)/(U:ℝ))+(q:ℝ))*H):=by
    calc
      _<=2*((2*(M:ℝ)/(q:ℝ)+1)*(2*(S:ℝ)+2*(q:ℝ)*H)):=by gcongr
      _ =4*(2*((S:ℝ)*(M:ℝ))/(q:ℝ)+(S:ℝ)+(2*(M:ℝ)+(q:ℝ))*H):=by
        field_simp
        ring
      _ ≤ _ :=by
        have ht:2*((S:ℝ)*(M:ℝ))/(q:ℝ)<=4*((T:ℝ)/(q:ℝ)):=by
          calc
            _<=2*(2*(T:ℝ))/(q:ℝ):=by gcongr
            _=_:=by ring
        gcongr
  have houter:(S:ℝ)*B^2*(R.card:ℝ)<=2*(T:ℝ)*B^2:=by
    calc
      _<=(S:ℝ)*B^2*(M:ℝ):=by gcongr
      _=((S:ℝ)*(M:ℝ))*B^2:=by ring
      _<=_:=by gcongr
  refine hraw.trans ?_
  change (S:ℝ)*B^2*(R.card:ℝ)*
      (2*((((M/w+1:ℕ):ℝ))*(2*(S:ℝ)+2*(q:ℝ)*H)))<=_
  calc
    _ ≤(2*(T:ℝ)*B^2)*(4*(4*((T:ℝ)/(q:ℝ))+(T:ℝ)/(V:ℝ)+
      (2*((T:ℝ)/(U:ℝ))+(q:ℝ))*H)):=by gcongr
    _=_:=by dsimp [typeIIBlockBound,H,q];ring
end C1.A284049
end
section
namespace C1.A284049
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta
theorem vaughanCutoff_apply (U:ℕ) (f:ArithmeticFunction ℝ) (n:ℕ):
    vaughanCutoff U f n=if n<=U then f n else 0:=rfl
theorem sub_vaughanCutoff_apply (U:ℕ) (f:ArithmeticFunction ℝ) (n:ℕ):
    (f-vaughanCutoff U f) n=if n<=U then 0 else f n:=by
  change f n-(if n<=U then f n else 0)=_
  split<;>simp
theorem abs_real_moebius_le_one (n:ℕ): |(μ:ArithmeticFunction ℝ) n| <=1:=by
  rw [Ď                              ]
  exact_mod_cast 𝓍                                     (n:=n)
theorem abs_cutoff_moebius_le_one (U n:ℕ):
    |vaughanCutoff U (μ:ArithmeticFunction ℝ) n| <=1:=by
  rw [vaughanCutoff_apply]
  split
  · exact abs_real_moebius_le_one n
  · simp
theorem abs_sub_cutoff_moebius_le_one (U n:ℕ):
    |((μ:ArithmeticFunction ℝ)-vaughanCutoff U μ) n| <=1:=by
  rw [sub_vaughanCutoff_apply]
  split
  · simp
  · exact abs_real_moebius_le_one n
theorem cutoff_vonMangoldt_bounds (V n:ℕ):
    0<=vaughanCutoff V Λ n∧vaughanCutoff V Λ n<=Λ n:=by
  rw [vaughanCutoff_apply]
  split<;>simp [𝒞                                    ]
theorem sub_cutoff_vonMangoldt_bounds (V n:ℕ):
    0<=(Λ-vaughanCutoff V Λ) n∧(Λ-vaughanCutoff V Λ) n<=Λ n:=by
  rw [sub_vaughanCutoff_apply]
  split<;>simp [𝒞                                    ]
theorem cutoff_moebius_mul_vonMangoldt_support (U V n:ℕ) (hn:U*V<n):
    (vaughanCutoff U (μ:ArithmeticFunction ℝ)*vaughanCutoff V Λ) n=0:=by
  rw [𝓨                           ]
  apply 𝔓                 
  intro p hp
  have hprod:=(𝔬.mp                            hp).1
  by_cases hu:p.1<=U
  · have hv:¬p.2<=V:=by
      intro hv
      have h:=Ģ              hu hv
      omega
    simp only [vaughanCutoff_apply V,if_neg hv,mul_zero]
  · simp only [vaughanCutoff_apply U,if_neg hu,zero_mul]
theorem abs_cutoff_moebius_mul_vonMangoldt_le (U V n:ℕ):
    |(vaughanCutoff U (μ:ArithmeticFunction ℝ)*vaughanCutoff V Λ) n| <= 𝒝        (n:ℝ):=by
  rw [𝓨                           ,<-𝒦               ]
  calc
    _ ≤ ∑ p∈n.divisorsAntidiagonal, ‖vaughanCutoff U (μ:ArithmeticFunction ℝ) p.1*
        vaughanCutoff V Λ p.2‖ :=norm_sum_le _ _
    _ ≤ ∑ p∈n.divisorsAntidiagonal,Λ p.2:=by
      refine 𝒧                 fun p _=>?_
      have hv:=cutoff_vonMangoldt_bounds V p.2
      rw [norm_mul,𝒦               ,𝒦               ,abs_of_nonneg hv.1]
      simpa only [one_mul] using
        (mul_le_mul (abs_cutoff_moebius_le_one U p.1) hv.2 hv.1 (by norm_num:(0:ℝ)<=1))
    _ =𝒝        (n:ℝ):=by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>Λ d),𝔷                                 ]
theorem sub_cutoff_vonMangoldt_mul_zeta_bounds (V n:ℕ):
    0 ≤((Λ-vaughanCutoff V Λ)*ζ) n∧
      ((Λ-vaughanCutoff V Λ)*ζ) n<=𝒝        (n:ℝ):=by
  rw [𝓼                                    ,<-𝔷                                 ]
  exact ⟨𝓉                 fun d _=>(sub_cutoff_vonMangoldt_bounds V d).1, 𝒧                 fun d _=>(sub_cutoff_vonMangoldt_bounds V d).2⟩
theorem sub_cutoff_vonMangoldt_mul_zeta_support (V n:ℕ) (hn:n<=V):
    ((Λ-vaughanCutoff V Λ)*ζ) n=0:=by
  rw [𝓼                                    ]
  refine 𝔓                  fun d hd=>?_
  obtain ⟨hdiv,hn₀⟩:=𝓽.mp                hd
  have hdV:=(𝔔             (𝓄                  hn₀) hdiv).trans hn
  rw [sub_vaughanCutoff_apply,if_pos hdV]
end C1.A284049
end
section
namespace C1.A284049
open AddCircle
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
theorem inner_eq_hyperbola (T V L m:ℕ) (hL:0<L) (hm:L< m)
    (g:ArithmeticFunction ℝ) (hg:∀ n≤V,g n=0) (t:Torus):
    (∑ n∈𝒥          1 (T/m),(g n:ℂ)*fourier ((m:ℤ)*(n:ℤ)) t)=
      hyperbolaLinearAt T (𝒬          V (T/L)) (fun n=>(g n:ℂ)) t m:=by
  let S:=𝒬          V (T/m)
  let R:=𝒬          V (T/L)
  let a (n:ℕ):=(g n:ℂ)*fourier ((m:ℤ)*(n:ℤ)) t
  have h₁:(∑ n∈S,a n)=∑ n∈𝒥          1 (T/m),a n:=by
    refine 𝔞                 (fun n hn=>?_) (fun n hn hmiss=>?_)
    · obtain ⟨hl,hu⟩:=𝒪.mp              hn
      exact 𝒤.mpr              ⟨Nat.zero_lt_of_lt hl,hu⟩
    · have hnV:n<=V:=by
        have hu:=(𝒤.mp              hn).2
        by_contra! hl
        exact hmiss (𝒪.mpr              ⟨hl,hu⟩)
      simp [a,hg n hnV]
  have h₂:R.filter (fun n=>m*n<=T)=S:=by
    have hm₀:=hL.trans hm
    have hq:=𝔯                   hm.le hL (a:=T)
    ext n
    simp only [S,R,𝒠                ,𝒪             ]
    rw [mul_comm m n,<-𝔄                     hm₀]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.trans hq⟩,h.2⟩⟩
  change (∑ n∈𝒥          1 (T/m),a n)=∑ n∈R,if m*n<=T then a n else 0
  rw [ <-𝓎                ,h₂,h₁]
theorem norm_arithmeticExpSum_mul_typeII_le {α:ℝ} (a₀:ℚ)
    (happrox: |α-(a₀:ℝ)| <=1/(a₀.den:ℝ)^2)
    (T U V:ℕ) (hU:0<U) (hV:0<V) (f g:ArithmeticFunction ℝ)
    {B:ℝ} (hB:0<=B) (hf:∀ n, |f n| <=1) (hg:∀ n≤T, |g n| <=B)
    (hfs:∀ n≤U,f n=0) (hgs:∀ n≤V,g n=0):
    ‖arithmeticExpSum T (f*g) (α:Torus)‖ <=
      ((Nat.log 2 (T/(V+1))+1:ℕ):ℝ)* 𝒜         (typeIIBlockBound T U V a₀.den B):=by
  let E:=T/(V+1)
  let S:=𝒬          U E
  let D:=𝒣            (Nat.log 2 E+1)
  let F (m:ℕ):=(f m:ℂ)*∑ n∈𝒥          1 (T/m),
    (g n:ℂ)*fourier ((m:ℤ)*(n:ℤ)) (α:Torus)
  have hfull:arithmeticExpSum T (f*g) (α:Torus)=∑ m∈𝒥          1 T,F m:=
    arithmeticExpSum_mul T f g _
  have hcut :(∑ m∈S,F m)=∑ m∈𝒥          1 T,F m:=by
    refine 𝔞                 (fun m hm=>?_) (fun m hm hmiss=>?_)
    · obtain ⟨hl,hu⟩:=𝒪.mp              hm
      exact 𝒤.mpr              ⟨hU.trans hl,hu.trans (𝔘               _ _)⟩
    · by_cases hmu:m<=U
      · simp [F,hfs m hmu]
      · have hmE:E< m:=by
          by_contra! hmE
          exact hmiss (𝒪.mpr              ⟨lt_of_not_ge hmu,hmE⟩)
        have hm₀:=(𝒤.mp              hm).1
        have hmul:T< m*(V+1):=(𝖍                     (𝖆            V)).mp hmE
        have hdiv:T/m<V+1:=
          (𝖍                     hm₀).mpr (by simpa only [mul_comm] using hmul)
        have hzero:(∑ n∈𝒥          1 (T/m),(g n:ℂ)*
            fourier ((m:ℤ)*(n:ℤ)) (α:Torus))=0:=by
          refine 𝔓                  fun n hn=>?_
          have hn':n<=V:=(𝒤.mp              hn).2.trans (Nat.le_of_lt_succ hdiv)
          simp [hgs n hn']
        simp only [F,hzero,mul_zero]
  rw [hfull,<-hcut]
  have hmaps (m:ℕ) (hm:m∈S):Nat.log 2 m∈D:=
    𝒰.mpr                (𝔢                 (𝔛                  (𝒪.mp              hm).2))
  rw [ <-𝓷                               hmaps]
  refine (norm_sum_le _ _).trans ?_
  let C:=𝒜         (typeIIBlockBound T U V a₀.den B)
  calc
    _ ≤ ∑ _k∈D,C:=by
      refine 𝒧                 fun k _=>?_
      let L:=max U (2^k-1)
      let P:=min E (2^(k+1)-1)
      have hUL:U<=L:=le_max_left _ _
      have hL:=hU.trans_le hUL
      have hP:P<=E:=min_le_left _ _
      have hspan:P-L<=2*L:=by
        have hPow:0<2^k:=by positivity
        have h₂:2^(k+1)=2^k*2:=pow_succ _ _
        have hPl:P<=2^(k+1)-1:=min_le_right _ _
        have hLl:2^k-1<=L:=le_max_right _ _
        omega
      have hblock:S.filter (fun m=>Nat.log 2 m=k)=𝒬          L P:=by
        ext m
        simp only [S,𝒠                ,𝒪             ,L,P,max_lt_iff,le_min_iff]
        constructor
        · rintro ⟨⟨hmU,hmE⟩,hlog⟩
          have hmn:m≠0:=(hU.trans hmU).ne'
          have h:=(ģ              (Or.inr ⟨by decide,hmn⟩)).mp hlog
          have hpow:0<2^k:=by positivity
          omega
        · rintro ⟨⟨hmU,hmlo⟩,hmE,hmhi⟩
          have hmn:m≠0:=(hU.trans hmU).ne'
          have hpow:0<2^(k+1):=by positivity
          exact ⟨⟨hmU,hmE⟩,(ģ              (Or.inr ⟨by decide,hmn⟩)).mpr ⟨by omega,by omega⟩⟩
      rw [hblock]
      have heq:(∑ m∈𝒬          L P,F m)=∑ m∈𝒬          L P,
          (f m:ℂ)*hyperbolaLinearAt T (𝒬          V (T/L)) (fun n=>(g n:ℂ)) (α:Torus) m:=by
        refine 𝒡                rfl fun m hm=>?_
        simp only [F,inner_eq_hyperbola T V L m hL (𝒪.mp              hm).1 g hgs]
      rw [heq]
      refine le_trans (le_of_eq (𝓔            (norm_nonneg _)).symm) (𝓊                 ?_)
      refine norm_typeII_block_sq_le a₀ happrox T U V L P hU hV hUL hP hspan
        (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) hB ?_ ?_
      · intro m _
        simpa only [𝒩                ,𝒦               ] using hf m
      · intro n hn
        simpa only [𝒩                ,𝒦               ] using
          hg n ((𝒪.mp              hn).2.trans (𝔘               _ _))
    _=_:=by simp only [𝒯               ,nsmul_eq_mul,D,𝓣                ,E,C]
end C1.A284049
end
section
namespace C1.A284049
open AddCircle
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
theorem sum_Icc_one_eq_range {R:Type*} [AddCommMonoid R] (N:ℕ) (f:ℕ->R):
    (∑ n∈𝒥          1 N,f n)=∑ i∈𝒣            N,f (i+1):=by
  refine 𝕯              (fun n _=>n-1) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hl,hu⟩:=𝒤.mp              hn
    exact 𝒰.mpr                (by omega)
  · intro n hn m hm he
    have hl:=(𝒤.mp              hn).1
    have hl':=(𝒤.mp              hm).1
    omega
  · intro i hi
    have hi':=𝒰.mp                hi
    exact ⟨i+1,𝒤.mpr              ⟨by omega,by omega⟩,by omega⟩
  · intro n hn
    rw [𝕟                  (𝒤.mp              hn).1]
noncomputable def logExpSum (N:ℕ) (t:Torus):ℂ:=
  ∑ n∈𝒥          1 N,(𝒝        (n:ℝ):ℂ)*fourier (n:ℤ) t
theorem log_increment_sum (N:ℕ):
    (∑ i∈𝒣            N,(𝒝        (((i+1+1:ℕ):ℝ))- 𝒝        (((i+1:ℕ):ℝ))))=𝒝        (((N+1:ℕ):ℝ)):=by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [𝕿                    ,ih]
    change 𝒝        (((N+1:ℕ):ℝ))+
      (𝒝        (((N+1+1:ℕ):ℝ))-𝒝        (((N+1:ℕ):ℝ)))= 𝒝        (((N+1+1:ℕ):ℝ))
    ring
theorem norm_logExpSum_le_of_prefix (N:ℕ) (t:Torus) {W:ℝ}
    (hprefix:∀ n≤N, ‖unweightedSum n t‖ <=W):
    ‖logExpSum N t‖ <=2*𝒝        (N:ℝ)*W:=by
  by_cases hN:N=0
  · subst N
    simp [logExpSum]
  have hpos:0<N:=𝓄                  hN
  let f (i:ℕ):ℂ:=(𝒝        (((i+1:ℕ):ℝ)):ℂ)
  let g (i:ℕ):ℂ:=fourier ((i+1:ℕ):ℤ) t
  let F (n:ℕ):ℂ:=∑ i∈𝒣            n,g i
  let a (i:ℕ):ℝ:=𝒝        (((i+1+1:ℕ):ℝ))-𝒝        (((i+1:ℕ):ℝ))
  have hF (n:ℕ):F n=unweightedSum n t:=by
    rw [unweightedSum_eq_natSum,sum_Icc_one_eq_range]
  have hLast: ‖f (N-1)‖ =𝒝        (N:ℝ):=by
    simp only [f,𝕟                  hpos,𝒩                ,𝒦               ]
    exact abs_of_nonneg (𝒷               (by exact_mod_cast hpos))
  have hinc (i:ℕ): ‖f (i+1)-f i‖ =a i:=by
    dsimp only [f,a]
    rw [ <-𝓋                 ,𝒩                ,𝒦               ]
    apply abs_of_nonneg
    apply sub_nonneg.mpr
    exact 𝒸               (by positivity) (by exact_mod_cast 𝔨           (i+1))
  have habel:logExpSum N t=f (N-1)*F N-
      ∑ i∈𝒣            (N-1),(f (i+1)-f i)*F (i+1):=by
    rw [logExpSum,sum_Icc_one_eq_range]
    simpa only [f,g,F,smul_eq_mul] using 𝕱                         f g N
  rw [habel]
  calc
    _<= ‖f (N-1)*F N‖ +
          ‖∑ i∈𝒣            (N-1),(f (i+1)-f i)*F (i+1)‖ :=norm_sub_le _ _
    _ ≤ 𝒝        (N:ℝ)*W+∑ i∈𝒣            (N-1),a i*W:=by
      apply add_le_add
      · rw [norm_mul,hLast,hF]
        exact mul_le_mul_of_nonneg_left (hprefix N le_rfl) (𝒷               (by exact_mod_cast hpos))
      · refine (norm_sum_le _ _).trans (𝒧                 fun i hi=>?_)
        have hi':i+1<=N:=by have:=𝒰.mp                hi;omega
        rw [norm_mul,hF,<-hinc]
        exact mul_le_mul_of_nonneg_left (hprefix _ hi') (norm_nonneg _)
    _ =_:=by
      rw [ <-𝓑             ,log_increment_sum,𝕟                  hpos]
      ring
theorem exists_prefix_for_logExpSum (N:ℕ) (t:Torus):
    ∃ p≤N, ‖logExpSum N t‖ <=2*𝒝        (N:ℝ)* ‖unweightedSum p t‖ :=by
  obtain ⟨i,hi,hmax⟩:=Finset.exists_max_image (𝒥          0 N)
    (fun j=> ‖unweightedSum j t‖) ⟨0,𝒤.mpr              ⟨le_rfl,𝓠           _⟩⟩
  refine ⟨i,(𝒤.mp              hi).2,norm_logExpSum_le_of_prefix N t ?_⟩
  exact fun p hp=>hmax p (𝒤.mpr              ⟨𝓠           _,hp⟩)
end C1.A284049
end
section
namespace C1.A284049
open AddCircle
open scoped ArithmeticFunction.zeta
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
noncomputable def typeIBound (T D q:ℕ):ℝ:=
  ((Nat.log 2 D+1:ℕ):ℝ)*
    (16*((T:ℝ)/(q:ℝ))+
      (8*(D:ℝ)+4*(q:ℝ))*(1+𝒝        (q:ℝ)))
theorem fourier_mul_frequency (d n:ℕ) (α:ℝ):
    fourier ((d:ℤ)*(n:ℤ)) (α:Torus)=
      fourier (n:ℤ) (((d:ℝ)*α:ℝ):Torus):=by
  rw [fourier_coe_apply,fourier_coe_apply]
  push_cast
  apply congrArg 𝕇          
  ring
theorem norm_sum_le_typeIBound {α:ℝ} (a:ℚ)
    (happrox: |α-(a:ℝ)| <=1/(a.den:ℝ)^2)
    (S:Finset ℕ) (T D:ℕ) {C:ℝ} (hC:0<=C) (F:ℕ->ℂ)
    (hS:∀ d∈S,0<d∧d<=D)
    (hF:∀ d:ℕ,∃ p≤T/d,
      ‖F d‖ <=C* ‖unweightedSum p (((d:ℝ)*α:ℝ):Torus)‖):
    ‖∑ d∈S,F d‖ <=C*typeIBound T D a.den:=by
  choose P hP hbound using hF
  calc
    _<=∑ d∈S, ‖F d‖ :=norm_sum_le _ _
    _ ≤∑ d∈S,C* ‖unweightedSum (P d) (((d:ℝ)*α:ℝ):Torus)‖ := 𝒧                 fun d _=>hbound d
    _ =C*∑ d∈S, ‖unweightedSum (P d) (((d:ℝ)*α:ℝ):Torus)‖ :=
      (𝒲              ..).symm
    _ ≤_:=mul_le_mul_of_nonneg_left
      (sum_norm_unweightedSum_typeI_le a happrox S T D P hS (fun d _=>hP d)) hC
theorem sum_Icc_mul_cutoff (T D:ℕ) (f g:ℕ->ℂ)
    (hD:∀ n,D<n->f n=0):
    (∑ d∈𝒥          1 (min T D),f d*g d)=∑ d∈𝒥          1 T,f d*g d:=by
  refine 𝔞                 (𝕬                           (min_le_left _ _)) ?_
  intro d hd hmiss
  simp only [𝒤             ,le_min_iff,not_and] at hmiss
  obtain ⟨hdlo,hdhi⟩:=𝒤.mp              hd
  rw [hD d (lt_of_not_ge (hmiss hdlo hdhi)),zero_mul]
theorem norm_arithmeticExpSum_mul_log_le {α:ℝ} (a:ℚ)
    (happrox: |α-(a:ℝ)| <=1/(a.den:ℝ)^2)
    (T D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ} (hA:0<=A)
    (hf:∀ n, |f n| <=A) (hD:∀ n,D<n->f n=0) (hT:0<T):
    ‖arithmeticExpSum T (f*𝓘                     ) (α:Torus)‖ <=
      (2*A*𝒝        (T:ℝ))*typeIBound T D a.den:=by
  let S:=𝒥          1 (min T D)
  let F (d:ℕ):=(f d:ℂ)*logExpSum (T/d) (((d:ℝ)*α:ℝ):Torus)
  have hfull:arithmeticExpSum T (f*𝓘                     ) (α:Torus)=
      ∑ d∈𝒥          1 T,F d:=by
    rw [arithmeticExpSum_mul]
    simp only [F,logExpSum,č                           ,fourier_mul_frequency]
  have heq:(∑ d∈S,F d)=∑ d∈𝒥          1 T,F d:=
    sum_Icc_mul_cutoff T D (fun d=>(f d:ℂ)) _ (fun d hd=>by simp [hD d hd])
  rw [hfull,<-heq]
  have hlogT:0<=𝒝        (T:ℝ):=𝒷               (by exact_mod_cast hT)
  apply norm_sum_le_typeIBound a happrox S T D (by positivity) F
  · intro d hd
    obtain ⟨hdlo,hdhi⟩:=𝒤.mp              hd
    exact ⟨hdlo,hdhi.trans (min_le_right _ _)⟩
  · intro d
    let t:Torus:=(((d:ℝ)*α:ℝ):Torus)
    obtain ⟨p,hp,hmax⟩:=exists_prefix_for_logExpSum (T/d) t
    refine ⟨p,hp,?_⟩
    have hlog:𝒝        ((T/d:ℕ):ℝ)<=𝒝        (T:ℝ):=by
      by_cases hq:T/d=0
      · simpa [hq] using hlogT
      · exact 𝒸               (by exact_mod_cast 𝓄                  hq)
          (by exact_mod_cast 𝔘               T d)
    change ‖(f d:ℂ)*logExpSum (T/d) t‖ <=
      2*A*𝒝        (T:ℝ)* ‖unweightedSum p t‖
    rw [norm_mul,𝒩                ,𝒦               ]
    calc
      _ ≤A*(2*𝒝        ((T/d:ℕ):ℝ)* ‖unweightedSum p t‖):=by
        gcongr
        exact hf d
      _<=A*(2*𝒝        (T:ℝ)* ‖unweightedSum p t‖):=by gcongr
      _=_:=by ring
theorem norm_arithmeticExpSum_mul_zeta_le {α:ℝ} (a:ℚ)
    (happrox: |α-(a:ℝ)| <=1/(a.den:ℝ)^2)
    (T D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ} (hA:0<=A)
    (hf:∀ n∈𝒥          1 (min T D), |f n| <=A)
    (hD:∀ n,D<n->f n=0):
    ‖arithmeticExpSum T (f*ζ) (α:Torus)‖ <=A*typeIBound T D a.den:=by
  let S:=𝒥          1 (min T D)
  let t (d:ℕ):Torus:=(((d:ℝ)*α:ℝ):Torus)
  let F (d:ℕ):ℂ:=if d∈S then (f d:ℂ)*unweightedSum (T/d) (t d) else 0
  have hfull:arithmeticExpSum T (f*ζ) (α:Torus)=
      ∑ d∈𝒥          1 T,(f d:ℂ)*unweightedSum (T/d) (t d):=by
    rw [arithmeticExpSum_mul]
    refine 𝒡                rfl fun d _=>congrArg ((f d:ℂ)*·) ?_
    rw [unweightedSum_eq_natSum]
    apply 𝒡                rfl
    intro n hn
    have hn₀:n≠0:=𝖇            (𝒤.mp              hn).1
    rw [Ċ                              ,Ą                                hn₀]
    simpa only [𝓧           ,𝒼                 ,one_mul] using fourier_mul_frequency d n α
  rw [hfull,<-sum_Icc_mul_cutoff T D (fun d=>(f d:ℂ)) _ (fun d hd=>by simp [hD d hd])]
  have heq:(∑ d∈𝒥          1 (min T D),(f d:ℂ)*unweightedSum (T/d) (t d))=
      ∑ d∈S,F d:=𝒡                rfl fun d hd=>(if_pos hd).symm
  rw [heq]
  apply norm_sum_le_typeIBound a happrox S T D hA F
  · intro d hd
    obtain ⟨hdlo,hdhi⟩:=𝒤.mp              hd
    exact ⟨hdlo,hdhi.trans (min_le_right _ _)⟩
  · intro d
    refine ⟨T/d,le_rfl,?_⟩
    by_cases hd:d∈S
    · dsimp only [F]
      rw [if_pos hd,norm_mul,𝒩                ,𝒦               ]
      exact mul_le_mul_of_nonneg_right (hf d hd) (norm_nonneg _)
    · simpa only [F,if_neg hd,norm_zero] using mul_nonneg hA (norm_nonneg (unweightedSum (T/d) (t d)))
end C1.A284049
end
section
namespace C1.A284049
open AddCircle
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
theorem norm_mangoldtCutoff_le (T V:ℕ) (hT:0<T) (t:Torus):
    ‖arithmeticExpSum T (vaughanCutoff V Λ) t‖ <=(V:ℝ)*𝒝        (T:ℝ):=by
  let S:=𝒥          1 (min T V)
  let A (n:ℕ):=(vaughanCutoff V Λ n:ℂ)*fourier (n:ℤ) t
  have hs:(∑ n∈S,A n)=∑ n∈𝒥          1 T,A n:=by
    refine 𝔞                 (𝕬                           (min_le_left _ _)) (fun n hn hmiss=>?_)
    obtain ⟨hnl,hnu⟩:=𝒤.mp              hn
    have hnV:V<n:=by
      by_contra! h
      exact hmiss (𝒤.mpr              ⟨hnl,le_min hnu h⟩)
    simp [A,vaughanCutoff_apply,if_neg hnV.not_ge]
  change ‖∑ n∈𝒥          1 T,A n‖ <=_
  rw [ <-hs]
  calc
    _<=∑ n∈S, ‖A n‖ :=norm_sum_le _ _
    _ ≤ ∑ _n∈S,𝒝        (T:ℝ):=by
      refine 𝒧                 fun n hn=>?_
      obtain ⟨hnl,hnu⟩:=𝒤.mp              hn
      have hF: ‖fourier (n:ℤ) t‖ =1:=by rw [fourier_apply,Circle.norm_coe]
      dsimp only [A]
      rw [norm_mul,hF,mul_one,𝒩                ,𝒦               ,
        abs_of_nonneg (cutoff_vonMangoldt_bounds V n).1]
      exact (cutoff_vonMangoldt_bounds V n).2.trans
        (𝒿.trans                                    
          (𝒸               (by exact_mod_cast hnl) (by exact_mod_cast hnu.trans (min_le_left T V))))
    _=(S.card:ℝ)*𝒝        (T:ℝ):=by simp only [𝒯               ,nsmul_eq_mul]
    _ ≤_:=by
      have hc:S.card<=V:=by simpa only [S,𝕧           ,𝕡                 ] using min_le_right T V
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (𝒷               (by exact_mod_cast hT))
noncomputable def vaughanMinorArcBound (T U V q:ℕ):ℝ:=
  (V:ℝ)*𝒝        (T:ℝ)+
    (2*𝒝        (T:ℝ))*typeIBound T U q+ 𝒝        (T:ℝ)*typeIBound T (U*V) q+
    ((Nat.log 2 (T/(V+1))+1:ℕ):ℝ)* 𝒜         (typeIIBlockBound T U V q (𝒝        (T:ℝ)))
theorem norm_mangoldtSum_le_vaughanMinorArcBound {α:ℝ} (a:ℚ)
    (happrox: |α-(a:ℝ)| <=1/(a.den:ℝ)^2)
    (T U V:ℕ) (hT:0<T) (hU:0<U) (hV:0<V):
    ‖mangoldtSum T (α:Torus)‖ <=vaughanMinorArcBound T U V a.den:=by
  let u:=vaughanCutoff U (μ:ArithmeticFunction ℝ)
  let v:=vaughanCutoff V Λ
  let t:Torus:=(α:Torus)
  let L:=𝒝        (T:ℝ)
  have hL:0<=L:=𝒷               (by exact_mod_cast hT)
  let S:=arithmeticExpSum T v t
  let I₁:=arithmeticExpSum T (u*𝓘                     ) t
  let I₂:=arithmeticExpSum T (u*v*ζ) t
  let II:=arithmeticExpSum T ((μ-u)*((Λ-v)*ζ)) t
  have heq:mangoldtSum T t=S+I₁-I₂+II:=mangoldtSum_vaughan T U V t
  have h₀: ‖S‖ <=(V:ℝ)*L:=norm_mangoldtCutoff_le T V hT t
  have h₁: ‖I₁‖ <=(2*L)*typeIBound T U a.den:=by
    simpa only [mul_one] using norm_arithmeticExpSum_mul_log_le a happrox T U u zero_le_one
      (abs_cutoff_moebius_le_one U) (fun n hn=>by simp [u,vaughanCutoff_apply,if_neg hn.not_ge]) hT
  have h₂: ‖I₂‖ <=L*typeIBound T (U*V) a.den:=by
    refine norm_arithmeticExpSum_mul_zeta_le a happrox T (U*V) (u*v) hL ?_
      (cutoff_moebius_mul_vonMangoldt_support U V)
    intro n hn
    obtain ⟨hnl,hnu⟩:=𝒤.mp              hn
    exact (abs_cutoff_moebius_mul_vonMangoldt_le U V n).trans
      (𝒸               (by exact_mod_cast hnl) (by exact_mod_cast hnu.trans (min_le_left T (U*V))))
  have h₃: ‖II‖ <=((Nat.log 2 (T/(V+1))+1:ℕ):ℝ)* 𝒜         (typeIIBlockBound T U V a.den L):=by
    refine norm_arithmeticExpSum_mul_typeII_le a happrox T U V hU hV (μ-u) ((Λ-v)*ζ) hL
      (abs_sub_cutoff_moebius_le_one U) ?_ ?_ (sub_cutoff_vonMangoldt_mul_zeta_support V)
    · intro n hn
      have h:=sub_cutoff_vonMangoldt_mul_zeta_bounds V n
      rw [abs_of_nonneg h.1]
      by_cases hn₀:n=0
      · simpa [hn₀] using hL
      · exact h.2.trans (𝒸               (by exact_mod_cast 𝓄                  hn₀) (by exact_mod_cast hn))
    · intro n hn
      dsimp only [u]
      rw [sub_vaughanCutoff_apply,if_pos hn]
  calc
    _= ‖S+I₁-I₂+II‖ :=congrArg norm heq
    _<= ‖S+I₁-I₂‖ + ‖II‖ :=norm_add_le _ _
    _<= ‖S+I₁‖ + ‖I₂‖ + ‖II‖ :=add_le_add (norm_sub_le _ _) le_rfl
    _<= ‖S‖ + ‖I₁‖ + ‖I₂‖ + ‖II‖ :=add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _<=_:=add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃
end C1.A284049
end
section
namespace C1.A284049
open AddCircle
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
def arcDenominatorCutoff (k:ℕ):ℕ:=(k+2)^20
theorem vaughanMinorArcBound_le_of_scales (T Q q:ℕ)
    (X H W:ℝ) (hX:0<X) (hH₁:1<=H) (hW:0<W)
    (hWdef:W=X/H^20) (hTr:(T:ℝ)=2*X)
    (hQW:((Q*Q:ℕ):ℝ)<=W) (hQW₁:(Q:ℝ)<=W) (hqW:(q:ℝ)<=W)
    (hdivQ:(T:ℝ)/(Q:ℝ)=2*W) (hdivq:(T:ℝ)/(q:ℝ)<=2*W)
    (hlogq₀:0<=𝒝        (q:ℝ)) (hlogq:1+𝒝        (q:ℝ)<=3*H)
    (hL₀:0<=𝒝        (T:ℝ)) (hL:𝒝        (T:ℝ)<=2*H)
    (hdyadic:∀ n:ℕ,n<=T->((Nat.log 2 n+1:ℕ):ℝ)<=2*H):
    vaughanMinorArcBound T Q Q q<=900*X/H^3:=by
  let L:=𝒝        (T:ℝ)
  have hH:0<H:=zero_lt_one.trans_le hH₁
  have hlog₁:0<=1+𝒝        (q:ℝ):=by linarith only [hlogq₀]
  have hWT:W<=T:=by
    have hW':W<=X:=hWdef▸div_le_self hX.le (one_le_pow₀ hH₁)
    rw [hTr]
    linarith
  have hI (n:ℕ) (hn:(n:ℝ)<=W):typeIBound T n q<=136*H^2*W:=by
    have hnT:n<=T:=𝓅.mp           (hn.trans hWT)
    calc
      _ ≤ (2*H)*(16*(2*W)+(8*W+4*W)*(3*H)):=by
        dsimp only [typeIBound]
        refine mul_le_mul (hdyadic n hnT) ?_ (by positivity) (by positivity)
        apply add_le_add (mul_le_mul_of_nonneg_left hdivq (by norm_num))
        refine mul_le_mul ?_ hlogq hlog₁ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left hn (by norm_num))
          (mul_le_mul_of_nonneg_left hqW (by norm_num))
      _ ≤_:=by
        have hdiff:0<=H*W*(H-1):=mul_nonneg (by positivity) (sub_nonneg.mpr hH₁)
        nlinarith only [hdiff]
  have hII:typeIIBlockBound T Q Q q L<=1600*X*H^3*W:=by
    have hinner:4*((T:ℝ)/(q:ℝ))+(T:ℝ)/(Q:ℝ)+
        (2*((T:ℝ)/(Q:ℝ))+(q:ℝ))*(1+𝒝        (q:ℝ))<=25*H*W:=by
      rw [hdivQ]
      calc
        _ ≤4*(2*W)+2*W+(2*(2*W)+W)*(3*H):=by
          apply add_le_add (add_le_add (mul_le_mul_of_nonneg_left hdivq (by norm_num)) le_rfl)
          exact mul_le_mul (add_le_add le_rfl hqW) hlogq hlog₁ (by positivity)
        _ ≤_:=by
          have hdiff:0<=W*(H-1):=mul_nonneg hW.le (sub_nonneg.mpr hH₁)
          nlinarith only [hdiff]
    calc
      _ ≤ 8*(2*X)*(2*H)^2*(25*H*W):=by
        dsimp only [typeIIBlockBound]
        refine mul_le_mul ?_ hinner ?_ ?_
        · rw [hTr]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀ hL 2) (by positivity)
        · positivity
        · positivity
      _=_:=by ring
  have hdecay (i j:ℕ) (hij:i+j<=20):H^i*W<=X/H^j:=by
    refine (le_div_iff₀ (pow_pos hH _)).2 ?_
    calc
      _=H^(i+j)*X/H^20:=by rw [pow_add,hWdef];ring
      _ ≤H^20*X/H^20:=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH₁ hij) hX.le) (by positivity)
      _=_:=by field_simp
  have hroot:𝒜         (typeIIBlockBound T Q Q q L)<=40*X/H^4:=by
    rw [Real.sqrt_le_left (by positivity)]
    calc
      _<=1600*X*H^3*W:=hII
      _=1600*X*(H^3*W):=by ring
      _<=1600*X*(X/H^8):=mul_le_mul_of_nonneg_left (hdecay 3 8 (by decide)) (by positivity)
      _=_:=by field_simp;ring
  calc
    _ ≤ W*(2*H)+(2*(2*H))*(136*H^2*W)+(2*H)*(136*H^2*W)+
        (2*H)*(40*X/H^4):=by
      dsimp only [vaughanMinorArcBound]
      have hcount:=hdyadic (T/(Q+1)) (𝔘               _ _)
      have h₁:=hI Q hQW₁
      have h₂:=hI (Q*Q) hQW
      have hInonneg (n:ℕ):0<=typeIBound T n q:=by
        dsimp only [typeIBound]
        positivity
      apply add_le_add _ (mul_le_mul hcount hroot (𝓛                _) (by positivity))
      apply add_le_add _ (mul_le_mul hL h₂ (hInonneg _) (by positivity))
      apply add_le_add (mul_le_mul hQW₁ hL hL₀ hW.le)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) h₁ (hInonneg _) (by positivity)
    _=2*(H^1*W)+816*(H^3*W)+80*(X/H^3):=by field_simp;ring
    _ ≤ _ :=by
      have h₁:=hdecay 1 3 (by decide)
      have h₃:=hdecay 3 3 (by decide)
      have hpositive:0<=X/H^3:=by positivity
      rw [mul_div_assoc (900:ℝ) X (H^3)]
      calc
        _ ≤ 2*(X/H^3)+816*(X/H^3)+80*(X/H^3):=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
            (mul_le_mul_of_nonneg_left h₃ (by norm_num))) le_rfl
        _<=_:=by linarith only [hpositive]
theorem minor_arc_bound_at_scale (k:ℕ)
    (hscale:((k:ℝ)+2)^60<=(4:ℝ)^(k+1)) (α:ℝ) (a:ℚ)
    (ha₁:arcDenominatorCutoff k<a.den)
    (ha₂:a.den<=4^(k+1)/arcDenominatorCutoff k)
    (happrox: |α-(a:ℝ)| <=1/(a.den:ℝ)^2):
    ‖mangoldtSum (2*4^(k+1)) (α:Torus)‖ <=
      900*(4:ℝ)^(k+1)/((k:ℝ)+2)^3:=by
  let Xn:ℕ:=4^(k+1)
  let X:=(Xn:ℝ)
  let T:=2*Xn
  let Q:=arcDenominatorCutoff k
  let q:=a.den
  let H:=(k:ℝ)+2
  let W:=X/H^20
  let L:=𝒝        (T:ℝ)
  have hX:0<X:=by dsimp [X,Xn];positivity
  have hH₁:1<=H:=by dsimp [H];linarith [show (0:ℝ)<=k by positivity]
  have hH:0<H:=zero_lt_one.trans_le hH₁
  have hW:0<W:=by dsimp [W];positivity
  have hQ:0<Q:=by dsimp [Q,arcDenominatorCutoff];positivity
  have hQr:(Q:ℝ)=H^20:=by
    simp only [Q,arcDenominatorCutoff,𝓆           ,𝓱           ,𝒴             ,H]
  have hTr:(T:ℝ)=2*X:=by simp only [T,𝓂           ,𝒴             ,X]
  have hT:0<T:=by dsimp [T,Xn];positivity
  have hscale':H^60<=X:=by simpa only [H,X,Xn,𝓆           ,𝒴             ] using hscale
  have hQW:((Q*Q:ℕ):ℝ)<=W:=by
    rw [𝓂           ,hQr]
    refine (le_div_iff₀ (pow_pos hH _)).2 ?_
    calc
      H^20*H^20*H^20=H^60:=by ring
      _<=_:=hscale'
  have hQW₁:(Q:ℝ)<=W:=(show (Q:ℝ)<=((Q*Q:ℕ):ℝ) by
    exact_mod_cast 𝕂                       Q hQ).trans hQW
  have hqW:(q:ℝ)<=W:=by
    refine (le_div_iff₀ (pow_pos hH _)).2 ?_
    rw [ <-hQr]
    have hm:q*Q<=Xn:=(𝔄                     hQ).mp ha₂
    have hr:((q*Q:ℕ):ℝ)<=(Xn:ℝ):=𝓅.mpr           hm
    simpa only [𝓂           ,X] using hr
  have hqT:q<=T:=ha₂.trans ((𝔘               _ _).trans (by dsimp [T];omega))
  have hdivQ:(T:ℝ)/(Q:ℝ)=2*W:=by rw [hTr,hQr];dsimp [W];ring
  have hdivq:(T:ℝ)/(q:ℝ)<=2*W:=by
    rw [ <-hdivQ]
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hQ) (by exact_mod_cast ha₁.le)
  have hTp:T=2^(2*(k+1)+1):=by
    dsimp [T,Xn]
    rw [pow_add (2:ℕ) (2*(k+1)) 1,pow_mul (2:ℕ) 2 (k+1)]
    exact 𝖈            _ _
  have hdyadic (n:ℕ) (hn:n<=T):((Nat.log 2 n+1:ℕ):ℝ)<=2*H:=by
    have hn':=𝔛                  (b:=2) hn
    rw [hTp,𝖐           (by decide:1<2)] at hn'
    have hn'':Nat.log 2 n+1<=2*(k+2):=by omega
    have hr:((Nat.log 2 n+1:ℕ):ℝ)<=((2*(k+2):ℕ):ℝ):=𝓅.mpr           hn''
    simpa only [H,𝓂           ,𝓱           ,𝓧           ,𝒴             ] using hr
  have hL₀:0<=L:=𝒷               (by exact_mod_cast hT)
  have hL:L<=2*H:=by
    have hlog₂:𝒝        2<=1:=by
      have he:(2:ℝ)-1=1:=by norm_num
      rw [ <-he]
      exact 𝔉                          (by norm_num)
    have hi:2*(k+1)+1<=2*(k+2):=by omega
    have hir:((2*(k+1)+1:ℕ):ℝ)<=((2*(k+2):ℕ):ℝ):=𝓅.mpr           hi
    have hiH:((2*(k+1)+1:ℕ):ℝ)<=2*H:=by
      simpa only [H,𝓂           ,𝓱           ,𝓧           ,𝒴             ] using hir
    dsimp only [L]
    rw [hTp,𝓆           ,𝒴             ,𝓶           ]
    calc
      _<=((2*(k+1)+1:ℕ):ℝ)*1:=mul_le_mul_of_nonneg_left hlog₂ (𝒨               _)
      _<=_:=by simpa only [mul_one] using hiH
  have hlogq:1+𝒝        (q:ℝ)<=3*H:=by
    have hlog:=𝒸               (by exact_mod_cast a.den_pos) (by exact_mod_cast hqT:(q:ℝ)<=T)
    change 𝒝        (q:ℝ)<=L at hlog
    linarith
  have hlogq₀:0<=𝒝        (q:ℝ):= 𝒷               (by exact_mod_cast a.den_pos)
  have hXr:X=(4:ℝ)^(k+1):=by simp only [X,Xn,𝓆           ,𝒴             ]
  rw [ <-hXr]
  exact (norm_mangoldtSum_le_vaughanMinorArcBound a happrox T Q Q hT hQ hQ).trans
    (vaughanMinorArcBound_le_of_scales T Q q X H W hX hH₁ hW rfl hTr hQW hQW₁ hqW
      hdivQ hdivq hlogq₀ hlogq hL₀ hL hdyadic)
end C1.A284049
end
section
namespace C1.A284049
open Filter Topology
theorem eventually_indexPow_le_exp (d:ℕ) (C:ℝ) (hC:0<=C) {r:ℝ} (hr:1<r):
    ∀ᶠ k:ℕ in atTop,C*((k:ℝ)+2)^d<=r^(k+1):=by
  have hlim:=(tendsto_pow_const_div_const_pow_of_one_lt d hr).const_mul (C*(3:ℝ)^d)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (eventually_lt_nhds zero_lt_one),eventually_ge_atTop (1:ℕ)] with k hk h₁
  have hk₁:(1:ℝ)<=k:=by exact_mod_cast h₁
  have hbase:(k:ℝ)+2<=3*(k:ℝ):=by linarith
  have hpow:((k:ℝ)+2)^d<=(3*(k:ℝ))^d:=pow_le_pow_left₀ (by positivity) hbase d
  have hr₀:0<r:=zero_lt_one.trans hr
  change (C*(3:ℝ)^d)*((k:ℝ)^d/r^k)<1 at hk
  calc
    _<=C*(3*(k:ℝ))^d:=mul_le_mul_of_nonneg_left hpow hC
    _=(C*(3:ℝ)^d)*(k:ℝ)^d:=by rw [mul_pow,mul_assoc]
    _ ≤r^k:=by
      rw [ <-mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hk
      exact hk.le
    _<=_:=pow_le_pow_right₀ hr.le (𝔨           k)
theorem eventually_indexPow_le_scale (d:ℕ) (C:ℝ) (hC:0<=C):
    ∀ᶠ k:ℕ in atTop,C*((k:ℝ)+2)^d<=(4:ℝ)^(k+1):=
  eventually_indexPow_le_exp d C hC (by norm_num)
end C1.A284049
end
section
namespace C1.A284049
open AddCircle Filter
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
def RationalPrefixEstimates:Prop:=
  ∀ᶠ k:ℕ in atTop,∀ i∈primeArcIndices (arcDenominatorCutoff k),
    ∀ n ≤2*4^(k+1),
      ‖mangoldtSum n (primeArcCenter i)-(primeArcWeight i.1:ℂ)*(n:ℂ)‖ <=
        (4:ℝ)^(k+1)/((k:ℝ)+2)^180
end C1.A284049
end
section
namespace C1.A284049
open AddCircle Filter
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
theorem log_and_count_at_scale (k N:ℕ) (hN:N<=2*4^(k+1)):
    (Nat.log 2 N:ℝ)+1<=2*((k:ℝ)+2)∧
      𝒝        (N:ℝ)<=2*((k:ℝ)+2):=by
  have he:(2:ℕ)*4^(k+1)=2^(2*(k+1)+1):=by
    rw [pow_add (2:ℕ) (2*(k+1)) 1,pow_mul (2:ℕ) 2 (k+1)]
    exact 𝖈            _ _
  have hcnt:=𝔛                  (b:=2) hN
  rw [he,𝖐           (by decide:1<2)] at hcnt
  have hn:Nat.log 2 N+1<=2*(k+2):=by omega
  have hnr:((Nat.log 2 N+1:ℕ):ℝ)<=((2*(k+2):ℕ):ℝ):=𝓅.mpr           hn
  have hcount:(Nat.log 2 N:ℝ)+1<=2*((k:ℝ)+2):=by
    simpa only [𝓱           ,𝓂           ,𝒴             ,𝓧           ] using hnr
  refine ⟨hcount,?_⟩
  by_cases hN₀:N=0
  · simp only [hN₀,𝕽            ,Real.log_zero]
    positivity
  have hlog₂:𝒝        2<=1:=by
    have h:=𝔉                          (by norm_num:(0:ℝ)<2)
    rwa [show (2:ℝ)-1=1 by norm_num] at h
  have hp:=𝔕                        (by decide:1<2) N
  have hpr:(N:ℝ)<=(2:ℝ)^(Nat.log 2 N+1):=by
    have hh:(N:ℝ)<=((2^(Nat.log 2 N+1):ℕ):ℝ):=𝓅.mpr           hp.le
    simpa only [𝓆           ,𝒴             ] using hh
  calc
    _ ≤𝒝        ((2:ℝ)^(Nat.log 2 N+1)):= 𝒸               (𝖉.mpr            (𝓄                  hN₀)) hpr
    _=((Nat.log 2 N+1:ℕ):ℝ)*𝒝        2:=𝓶            _ _
    _<=((Nat.log 2 N+1:ℕ):ℝ)*1:=mul_le_mul_of_nonneg_left hlog₂ (𝒨               _)
    _<=_:=by simpa only [mul_one,𝓱           ,𝓧           ] using hcount
theorem log_at_least_quarter_index {k N:ℕ} (hN:2^(k+1)<=N):
    ((k:ℝ)+2)/4<=𝒝        (N:ℝ):=by
  have hlog₂:(1:ℝ)/2<=𝒝        2:=by
    have h:=Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<2)
    rwa [show (1:ℝ)-2⁻¹=1/2 by norm_num] at h
  have hcast:(2:ℝ)^(k+1)<=(N:ℝ):=by
    have h:((2^(k+1):ℕ):ℝ)<=(N:ℝ):=𝓅.mpr           hN
    simpa only [𝓆           ,𝒴             ] using h
  calc
    _ ≤((k+1:ℕ):ℝ)*(1/2):=by
      push_cast
      linarith [𝒨               (α:=ℝ) k]
    _<=((k+1:ℕ):ℝ)*𝒝        2:=mul_le_mul_of_nonneg_left hlog₂ (𝒨               _)
    _=𝒝        ((2:ℝ)^(k+1)):=(𝓶            _ _).symm
    _<=_:=𝒸               (by positivity) hcast
theorem primeArcIndex_bounds {Q q a:ℕ} (hi:(⟨q,a⟩:Σ _:ℕ,ℕ)∈primeArcIndices Q):
    0<q∧q<=Q∧a.Coprime q:=by
  obtain ⟨hq,ha⟩:=𝓮.mp                hi
  obtain ⟨hpos,htop⟩:=𝒤.mp              hq
  exact ⟨hpos,htop,(𝒠.mp                 ha).2⟩
theorem rationalPrefixEstimate_at_scale (k N₀ Q:ℕ) (C:ℝ) (hC:0<=C)
    (hH:16<=(k:ℝ)+2)
    (hcoef:4*C*(4:ℝ)^240<=(k:ℝ)+2)
    (hlarge:16*((k:ℝ)+2)^222<=(4:ℝ)^(k+1))
    (hsub:3*((k:ℝ)+2)^181<=(2:ℝ)^(k+1))
    (hthreshold:(N₀:ℝ)<=(2:ℝ)^(k+1))
    (hQreal:(Q:ℝ)<=((k:ℝ)+2)^20)
    (hprim:∀ N≥N₀,∀ d:ℕ,0<d->(d:ℝ)<=𝒝        (N:ℝ)^40->
      ∀ χ:DirichletCharacter ℂ d,χ.IsPrimitive->
        ‖twistedMangoldtError N χ‖ <=C*(N:ℝ)/𝒝        (N:ℝ)^240):
    ∀ i ∈primeArcIndices Q,∀ N≤2*4^(k+1),
      ‖mangoldtSum N (primeArcCenter i)-(primeArcWeight i.1:ℂ)*(N:ℂ)‖ <=
        (4:ℝ)^(k+1)/((k:ℝ)+2)^180:=by
  rintro ⟨q,a⟩ hi N hN
  obtain ⟨hq₀,hqQ,haC⟩:=primeArcIndex_bounds (Q:=Q) (q:=q) (a:=a) hi
  let H:=(k:ℝ)+2
  let Z:=(2:ℝ)^(k+1)
  let X:=(4:ℝ)^(k+1)
  obtain ⟨hcount,hlogN⟩:=log_and_count_at_scale k N hN
  have hZsq:Z^2=X:=by
    dsimp [Z,X]
    rw [ <-pow_mul,mul_comm (k+1) 2,pow_mul]
    norm_num
  have hqH:(q:ℝ)<=H^20:=(𝓅.mpr           hqQ).trans hQreal
  by_cases hsubN:N<=2^(k+1)
  · have hNZ:(N:ℝ)<=Z:=by
      have hc:(N:ℝ)<=((2^(k+1):ℕ):ℝ):=𝓅.mpr           hsubN
      simpa only [Z,𝓆           ,𝒴             ] using hc
    have hH₁:1<=H:=(show (1:ℝ)<=16 by norm_num).trans hH
    have hZn:0<=Z:=pow_nonneg (by norm_num) _
    have hs:=rational_prefix_small_at_scale (N:=N) (q:=q) (a:=a) (H:=H) (Z:=Z)
      hH₁ hZn hq₀ hNZ hlogN hsub
    rw [hZsq] at hs
    exact hs
  · have hZN:(2:ℕ)^(k+1)<=N:=(lt_of_not_ge hsubN).le
    have hNpos:0<N:=(pow_pos (by decide:0<(2:ℕ)) (k+1)).trans_le hZN
    have hN₀N:N₀<=N:=by
      have hZn:((2^(k+1):ℕ):ℝ)=Z:=by simp only [Z,𝓆           ,𝒴             ]
      have hc:(N₀:ℝ)<=((2^(k+1):ℕ):ℝ):=by rw [hZn];exact hthreshold
      exact (𝓅.mp           hc).trans hZN
    have hNX:(N:ℝ)<=2*X:=by
      have hc:(N:ℝ)<=((2*4^(k+1):ℕ):ℝ):=𝓅.mpr           hN
      simpa only [X,𝓂           ,𝓆           ,𝒴             ] using hc
    have hXp:0<X:=pow_pos (by norm_num) _
    exact rational_prefix_large_of_primitive (N₀:=N₀) (N:=N) (q:=q) (a:=a) (H:=H) (X:=X)
      hH hXp hC hcoef hlarge hNpos hN₀N
      hNX hq₀ haC hqH (log_at_least_quarter_index hZN) hlogN hcount hprim
theorem rationalPrefixEstimates_of_primitiveMangoldtEstimate (h:PrimitiveMangoldtEstimate):
    RationalPrefixEstimates:=by
  obtain ⟨C,hC,N₀,hprim⟩:=h
  let C₀:=max (16:ℝ) (4*C*(4:ℝ)^240)
  let K:=⌈C₀⌉₊
  have hpoly:=eventually_indexPow_le_scale 222 16 (by norm_num)
  have hsmall:=eventually_indexPow_le_exp 181 3 (by norm_num) (by norm_num:(1:ℝ)<2)
  have hN₀:=eventually_indexPow_le_exp 0 (N₀:ℝ) (𝒨               _) (by norm_num:(1:ℝ)<2)
  unfold RationalPrefixEstimates
  filter_upwards [eventually_ge_atTop K,hpoly,hsmall,hN₀] with k hk hlarge hsub hthreshold
  have hkR:(K:ℝ)<=(k:ℝ):=𝓅.mpr           hk
  have hHC:C₀<=(k:ℝ)+2:=(𝔌           C₀).trans
    (hkR.trans (le_add_of_nonneg_right (by norm_num:(0:ℝ)<=2)))
  have hH:16<=(k:ℝ)+2:=(le_max_left _ _).trans hHC
  have hcoef:4*C*(4:ℝ)^240<=(k:ℝ)+2:=(le_max_right _ _).trans hHC
  have hth:(N₀:ℝ)<=(2:ℝ)^(k+1):=by simpa only [pow_zero,mul_one] using hthreshold
  have hQreal:(arcDenominatorCutoff k:ℝ)<=((k:ℝ)+2)^20:=by
    simp only [arcDenominatorCutoff,𝓆           ,𝓱           ,𝒴             ,le_refl]
  exact rationalPrefixEstimate_at_scale k N₀ (arcDenominatorCutoff k) C hC hH hcoef hlarge hsub hth hQreal hprim
end C1.A284049
end
section
namespace C1.A284049
open scoped Classical
def RealPrimitiveMangoldtEstimate:Prop:=
  ∃ M : ℝ,0<M∧∃ x₀:ℝ,1<x₀∧
    ∀ x ≥ x₀,∀ d:ℕ,0<d->(d:ℝ)<=(𝒝        x)^(40:ℝ)->
      ∀ χ :DirichletCharacter ℂ d,χ.IsPrimitive->
        ‖twistedMangoldtPrefix ⌊x⌋₊ χ-(if χ=1 then (x:ℂ) else 0)‖ <=
          M*x*(𝒝        x)^(-240:ℝ)
theorem primitiveMangoldtEstimate_of_real (h:RealPrimitiveMangoldtEstimate):
    PrimitiveMangoldtEstimate:=by
  obtain ⟨M,hM,x₀,hx₀,hSW⟩:=h
  refine ⟨M,hM.le,⌈x₀⌉₊,?_⟩
  intro N hN d hd hdlog χ hχ
  have hx:x₀<=(N:ℝ):=(𝔌           x₀).trans (𝓅.mpr           hN)
  have hlog:0<=𝒝        (N:ℝ):=𝒷               (hx₀.le.trans hx)
  have hdlog':(d:ℝ)<=(𝒝        (N:ℝ))^(40:ℝ):=by
    simpa only [ <-𝒴              (R:=ℝ) (n:=40),𝓏                ] using hdlog
  have hb:=hSW (N:ℝ) hx d hd hdlog' χ hχ
  rw [𝕨                ,𝒳                     , 𝒹             hlog,<-𝒴              (R:=ℝ) (n:=240),𝓏                ,
     <-div_eq_mul_inv] at hb
  exact hb
end C1.A284049
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
noncomputable def primeCharacterPrefix (x:ℝ) {q:ℕ} (χ:DirichletCharacter ℂ q):ℂ:=
  ∑ n∈𝒬          0 ⌊x⌋₊,χ (n:ZMod q)*(𝒢                              n:ℂ)
noncomputable def primeCharacterError (x:ℝ) {q:ℕ} (χ:DirichletCharacter ℂ q):ℂ:=
  primeCharacterPrefix x χ-if χ=1 then (x:ℂ) else 0
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
def SiegelWalfisz:Prop:=
  ∀ A B :ℝ,0<A->0<B->∃ M:ℝ,0<M∧∃ x₀:ℝ,1<x₀∧
    ∀ x :ℝ,x₀<=x->∀ d:ℕ,0<d->(d:ℝ)<=(𝒝        x)^B->
      ∀ χ:DirichletCharacter ℂ d,χ.IsPrimitive->
        ‖primeCharacterError x χ‖ <=M*x*(𝒝        x)^(-A)
theorem eventually_log_rpow_le_rpow (a:ℝ) {s:ℝ} (hs:0<s):
    ∀ᶠ x:ℝ in atTop,(𝒝        x)^a<=x^s:=by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [𝒦               ,abs_of_nonneg (𝓁                (𝒷               hx) _),
    abs_of_nonneg (𝓁                (by linarith:0<=x) _),one_mul] using h
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
noncomputable def poleRemovedL {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q):ℂ->ℂ:=
  if χ=1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction
noncomputable def primeLogDerivativeRegular {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (s:ℂ):ℂ:=
  -deriv (poleRemovedL χ) s/poleRemovedL χ s
theorem poleRemovedL_differentiable {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q):Differentiable ℂ (poleRemovedL χ):=by
  unfold poleRemovedL
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · exact DirichletCharacter.differentiable_LFunction hχ
theorem poleRemovedL_ne_zero {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1<=s.re):
    poleRemovedL χ s≠0:=by
  unfold poleRemovedL
  split_ifs with hχ
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [DirichletCharacter.LFunctionTrivChar₁,𝔀                     hs1]
      refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
theorem primeLogDerivativeRegular_analyticAt {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:poleRemovedL χ s≠0):
    AnalyticAt ℂ (primeLogDerivativeRegular χ) s:=by
  have h:=(poleRemovedL_differentiable χ).analyticAt s
  exact h.deriv.neg.div h hs
theorem primeLogDerivativeRegular_eq {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1<s.re):
    primeLogDerivativeRegular χ s=
      LSeries (fun n:ℕ=>χ (n:ZMod q)*(𝒢                              n:ℂ)) s-
        (if χ=1 then 1/(s-1) else 0):=by
  have hs1:s≠1:=by intro h;simp [h] at hs
  have hL:=DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  change LSeries (fun n:ℕ=>χ (n:ZMod q)*(𝒢                              n:ℂ)) s=
    -deriv (LSeries (fun n:ℕ=>χ (n:ZMod q))) s/
      LSeries (fun n:ℕ=>χ (n:ZMod q)) s at hL
  rw [hL,<-DirichletCharacter.LFunction_eq_LSeries χ hs,
     <-DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
  by_cases hχ:χ=1
  · subst χ
    have hn:=DirichletCharacter.LFunction_ne_zero_of_one_le_re
      (1:DirichletCharacter ℂ q) (.inr hs1) hs.le
    simp only [primeLogDerivativeRegular,poleRemovedL,↓reduceIte]
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
      DirichletCharacter.LFunctionTrivChar₁,𝔀                     hs1]
    change-((s-1)*deriv (DirichletCharacter.LFunction (1:DirichletCharacter ℂ q)) s+
      DirichletCharacter.LFunction (1:DirichletCharacter ℂ q) s)/
      ((s-1)*DirichletCharacter.LFunction (1:DirichletCharacter ℂ q) s)=_
    field_simp
    ring
  · simp [primeLogDerivativeRegular,poleRemovedL,hχ]
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
noncomputable def discrepancyTail (A:ℝ->ℂ) (u:ℝ) (s:ℂ):ℂ:=
  ∫ t in Ioi u,A t*(t:ℂ)^(-(s+1))
lemma discrepancyTail_integrable {A:ℝ->ℂ} {u D:ℝ} (hu:0<u) (hD:0<=D)
    (hA:Measurable A) (hbound:∀ t,u<t-> ‖A t‖ <=D) {s:ℂ} (hs:0<s.re):
    IntegrableOn (fun t=>A t*(t:ℂ)^(-(s+1))) (Ioi u):=by
  have hp:(-(s+1)).re< -1:=by simp only [neg_re,add_re,one_re];linarith
  have hi:=(integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm:=(integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul,𝒦               ,abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
lemma discrepancyTail_norm_le {A:ℝ->ℂ} {u D:ℝ} (hu:0<u) (_hD:0<=D)
    (_hA:Measurable A) (hbound:∀ t,u<t-> ‖A t‖ <=D) {s:ℂ} (hs:0<s.re):
    ‖discrepancyTail A u s‖ <=D*u^(-s.re)/s.re:=by
  have hi:=(integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1< -1) hu).const_mul D
  calc
    _ ≤∫ t in Ioi u,D*t^(-s.re-1):=by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re,add_re,one_re,neg_add_rev]
      have he:-1+-s.re=-s.re-1:=by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (𝓁                (hu.trans ht).le _)
    _ =_:=by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith:-s.re-1< -1) hu]
      ring_nf
lemma discrepancyTail_eq_mellin {A:ℝ->ℂ} {u:ℝ} (hu:0<=u) (s:ℂ):
    discrepancyTail A u s=mellin ((Ioi u).indicator A) (-s):=by
  rw [mellin]
  simp_rw [ <-Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he:Ioi u∩Ioi 0=Ioi u:=Set.inter_eq_left.mpr (fun t ht=>hu.trans_lt ht)
  rw [he]
  unfold discrepancyTail
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring
lemma discrepancyTail_differentiableAt {A:ℝ->ℂ} {u D:ℝ} (hu:0<u) (hD:0<=D)
    (hA:Measurable A) (hbound:∀ t,u<t-> ‖A t‖ <=D) {s:ℂ} (hs:0<s.re):
    DifferentiableAt ℂ (discrepancyTail A u) s:=by
  let B:=(Ioi u).indicator A
  have hm:Measurable B:=hA.indicator measurableSet_Ioi
  have hb:∀ t, ‖B t‖ <=D:=by
    intro t
    by_cases ht:u<t
    · simpa [B,ht] using hbound t ht
    · simpa [B,ht] using hD
  have hloc:LocallyIntegrableOn B (Ioi 0):=
    ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
      (.of_forall (fun t=>(hb t).trans (le_abs_self D)))).locallyIntegrableOn _
  have htop:B=O[atTop] (fun t:ℝ=>t^(-(0:ℝ))):=by
    refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot:B=O[𝓝[>] 0] (fun t:ℝ=>t^(-(-s.re-1))):=by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B,not_lt.mpr ht.le]
  have hd:=mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs:(-s).re<0) hbot (by simp:-s.re-1<(-s).re)
  have he:discrepancyTail A u=fun z=>mellin B (-z):=funext (discrepancyTail_eq_mellin hu.le)
  rw [he]
  exact hd.comp s differentiableAt_id.neg
open Finset
lemma periodic_sum_norm_le {f:ℕ->ℂ} {q:ℕ} (hq:0<q)
    (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
    (hb:∀ n, ‖f n‖ <=1) (N:ℕ): ‖∑ n∈range N,f n‖ <=q:=by
  induction N using 𝕁                       with
  | h N ih=>
    by_cases hN:N<q
    · calc
        _<=∑ n∈range N, ‖f n‖ :=norm_sum_le _ _
        _<=∑ _n∈range N,(1:ℝ):=sum_le_sum (fun n _=>hb n)
        _=N:=by simp
        _<=q:=by exact_mod_cast hN.le
    · have he:q+(N-q)=N:=Ă                 (not_lt.mp hN)
      rw [ <-he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (Ĳ          (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma char_sum_range_zero {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ≠1):∑ n∈range q,χ (n:ZMod q)=0:=by
  rw [ <-Fin.sum_univ_eq_sum_range]
  have he:=(ğ             q).toEquiv.sum_comp χ
  cases q with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ q=>
    have hz:=he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i:Fin (q+1),χ i)=0 at hz
    calc
      _ =∑ i:Fin (q+1),χ (i:Fin (q+1)):=by
        apply 𝒡                rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _=0:=hz
lemma char_sum_Icc_norm_le {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ≠1) (N:ℕ): ‖∑ n∈Icc 1 N,χ (n:ZMod q)‖ <=q+1:=by
  have hr:=periodic_sum_norm_le (NeZero.pos q)
    (f:=fun n=>χ (n:ZMod q)) (by intro n;simp)
    (char_sum_range_zero hχ) (fun n=>χ.norm_le_one _) (N+1)
  have he:∑ n∈range (N+1),χ (n:ZMod q)=
      χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q):=by
    rw [𝕹                         ,<-𝔋                                     (𝓠           N)]
    simp
  rw [he] at hr
  calc
    _= ‖(χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q))-χ 0‖ :=by congr 1;ring
    _<= ‖χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q)‖ + ‖χ 0‖ :=norm_sub_le _ _
    _<=q+1:=add_le_add hr (χ.norm_le_one _)
noncomputable def seriesDiscrepancy (f:ℕ->ℂ) (c:ℂ) (t:ℝ):ℂ:=
  (∑ n∈Icc 1 ⌊t⌋₊,f n)-c*t
lemma measurable_seriesDiscrepancy (f:ℕ->ℂ) (c:ℂ):
    Measurable (seriesDiscrepancy f c):=by
  exact ((measurable_of_countable (fun N:ℕ=>∑ n∈Icc 1 N,f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul 𝔊.measurable                        )
noncomputable def regularSeries (f:ℕ->ℂ) (c:ℂ) (s:ℂ):ℂ:=
  c+s*discrepancyTail (seriesDiscrepancy f c) 1 s
lemma regularSeries_differentiableAt {f:ℕ->ℂ} {c:ℂ} {D:ℝ} (hD:0<=D)
    (hb:∀ t,1<t-> ‖seriesDiscrepancy f c t‖ <=D) {s:ℂ} (hs:0<s.re):
    DifferentiableAt ℂ (regularSeries f c) s:=by
  exact (differentiableAt_const c).add (differentiableAt_id.mul
    (discrepancyTail_differentiableAt zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs))
lemma regularSeries_eq_LSeries_sub {f:ℕ->ℂ} {c:ℂ} {D:ℝ}
    (hf:∀ n, ‖f n‖ <=1) (hD:0<=D)
    (hb:∀ t,1<t-> ‖seriesDiscrepancy f c t‖ <=D) {s:ℂ} (hs:1<s.re):
    regularSeries f c s=LSeries f s-c/(s-1):=by
  have hO:(fun n=>∑ k∈Icc 1 n, ‖f k‖)=O[atTop] (fun n=>(n:ℝ)^(1:ℝ)):=by
    refine isBigO_iff.mpr ⟨1,.of_forall (fun n=>?_)⟩
    simp only [𝔒            ,one_mul,𝒦               ]
    rw [abs_of_nonneg (sum_nonneg (fun _ _=>norm_nonneg _))]
    calc
      _<=∑ _k∈Icc 1 n,(1:ℝ):=sum_le_sum (fun n _=>hf n)
      _<= |(n:ℝ)| :=by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA:=discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (zero_lt_one.trans hs)
  have hi:=integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re< -1) zero_lt_one
  have he (t:ℝ) (ht:1<t):
      (∑ k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1))=
      seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):=by
    have ht0:(t:ℂ)≠0:=by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1:(t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):=by
      nth_rw 1 [ <-𝕣                (t:ℂ)]
      rw [ <-𝕤                _ _ ht0]
      congr 1
      ring
    dsimp [seriesDiscrepancy]
    rw [sub_mul,mul_assoc c,ht1]
    ring
  have hs0:s-1≠0:=by intro h;have:=congrArg 𝓚          h;simp at this;linarith
  have hv:∫ t in Ioi (1:ℝ),(t:ℂ)^(-s)=1/(s-1):=by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re< -1) zero_lt_one]
    simp only [ofReal_one,one_cpow]
    have he:-s+1=-(s-1):=by ring
    rw [he,neg_div_neg_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_add hiA (hi.const_mul c),integral_const_mul,hv]
  dsimp [regularSeries,discrepancyTail]
  field_simp [hs0]
  ring
lemma sum_Icc_zero_eq {f:ℕ->ℂ} (hf:f 0=0) (N:ℕ):
    ∑ k∈Icc 0 N,f k=∑ k∈Icc 1 N,f k:=by
  rw [ <-𝔋                                     (𝓠           N)]
  simp [hf]
lemma weighted_sum_abel {f:ℕ->ℂ} (hf:f 0=0) {N:ℕ} (hN:1<=N)
    {s:ℂ} (hs:0<s.re):
    ∑ n ∈Icc 1 N,f n*(n:ℂ)^(-s)=
      (∑ n∈Icc 1 N,f n)*(N:ℂ)^(-s)+
        s*∫ t in (1:ℝ)..N,(∑ n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)):=by
  have hNR:(1:ℝ)<=N:=by exact_mod_cast hN
  have hs0:s≠0:=Complex.ne_zero_of_re_pos hs
  have hd (t:ℝ) (ht:t∈Set.Icc 1 (N:ℝ)):
      HasDerivAt (fun t:ℝ=>(t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:=by
    rw [show-(s+1)=-s-1 by ring]
    exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
  have hcont:ContinuousOn (fun t:ℝ=>(-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):=by
    intro t ht
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
  have hi:IntegrableOn (deriv (fun t:ℝ=>(t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)):=
    hcont.integrableOn_Icc.congr_fun (fun t ht=>(hd t ht).deriv.symm) measurableSet_Icc
  have ha:=sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht=>(hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
  have he:(insert 1 (𝒬          1 N):Finset ℕ)=𝒥          1 N:=by
    ext k
    simp only [𝔟                ,𝒪             ,𝒤             ]
    omega
  have hint:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
      deriv (fun t:ℝ=>(t:ℂ)^(-s)) t*∑ k∈Icc 0 ⌊t⌋₊,f k)=
      (-s)*∫ t in (1:ℝ)..N,(∑ k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)):=by
    rw [intervalIntegral.integral_of_le hNR,<-integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
    ring
  simp only [𝓧           ,𝒳                     ,𝒼                 ] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,sum_Icc_zero_eq hf,Finset.Icc_self,sum_singleton] at ha
  conv_lhs=>rw [ <-he,sum_insert (by simp)]
  simp only [𝓧           ,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring
lemma cpow_sub_eq_mul_intervalIntegral {N:ℝ} (hN:1<=N) (s:ℂ):
    (N:ℂ)^(1-s)-1=(1-s)*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
  by_cases hs:s=1
  · subst s
    simp
  · have hn:(0:ℝ)∉𝖎        1 N:=by rw [𝓳              hN];simp
    rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
    simp only [𝒼                 ,one_cpow]
    have he:-s+1=1-s:=by ring
    rw [he]
    field_simp
lemma regularSeries_cutoff {f:ℕ->ℂ} {c:ℂ} {D:ℝ} (hf:f 0=0)
    (hD:0<=D) (hb:∀ t,1<t-> ‖seriesDiscrepancy f c t‖ <=D)
    {N:ℕ} (hN:1<=N) {s:ℂ} (hs:0<s.re):
    regularSeries f c s=(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s))-
      seriesDiscrepancy f c N*(N:ℂ)^(-s)+
      s*discrepancyTail (seriesDiscrepancy f c) N s-
      c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
  have hNR:(1:ℝ)<=N:=by exact_mod_cast hN
  have hn0:(N:ℂ)≠0:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi:=discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  have htail:=intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hp:∀ t∈Set.Icc (1:ℝ) (N:ℝ),
      (t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):=by
    intro t ht
    have ht0:(t:ℂ)≠0:=by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
    nth_rw 1 [ <-𝕣                (t:ℂ)]
    rw [ <-𝕤                _ _ ht0]
    congr 1
    ring
  have hip:IntervalIntegrable (fun t:ℝ=>(t:ℂ)^(-s)) volume 1 N:=
    intervalIntegral.intervalIntegrable_cpow (.inr (by rw [𝓳              hNR];simp))
  have hiA:IntervalIntegrable (fun t:ℝ=>seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) volume 1 N:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint:(∫ t in (1:ℝ)..N,(∑ n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)))=
      (∫ t in (1:ℝ)..N,seriesDiscrepancy f c t*(t:ℂ)^(-(s+1)))+
        c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
    rw [ <-intervalIntegral.integral_const_mul,<-intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [𝓳              hNR] at ht
    dsimp [seriesDiscrepancy]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab:=weighted_sum_abel hf hN hs
  rw [hint,<-htail] at hab
  have hpow:(N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):=by
    nth_rw 1 [ <-𝕣                (N:ℂ)]
    rw [ <-𝕤                _ _ hn0]
    congr 1
  have hc:=cpow_sub_eq_mul_intervalIntegral hNR s
  simp only [𝒳                     ] at hc
  dsimp [regularSeries,discrepancyTail]
  rw [hab]
  simp only [seriesDiscrepancy,𝕨                ,𝒳                     ]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring
lemma sum_cpow_norm_le {f:ℕ->ℂ} (hf:∀ n, ‖f n‖ <=1) {ε:ℝ} (hε:0<ε)
    {s:ℂ} (hs:1-ε<=s.re) {N:ℕ} (_hN:1<=N):
    ‖∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)‖ <=
      (∑' n:ℕ,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by
  have hsumm:Summable (fun n:ℕ=>(n:ℝ)^(-1-ε)):=
    Real.summable_nat_rpow.mpr (by linarith)
  calc
    _<=∑ n∈Icc 1 N, ‖f n*(n:ℂ)^(-s)‖ :=norm_sum_le _ _
    _ ≤ ∑ n∈Icc 1 N,(n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):=by
      apply sum_le_sum
      intro n hn
      have hn1:(1:ℝ)<=n:=by exact_mod_cast (mem_Icc.mp hn).1
      have hnN:(n:ℝ)<=N:=by exact_mod_cast (mem_Icc.mp hn).2
      have hn0:=zero_lt_one.trans_le hn1
      rw [norm_mul]
      have hn0C:(n:ℂ)=((n:ℝ):ℂ):=by simp
      rw [hn0C,𝓈                                   hn0,𝔫             ]
      calc
        _ ≤(n:ℝ)^(-s.re):=by
          simpa using mul_le_mul_of_nonneg_right (hf n) (𝓁                hn0.le (-s.re))
        _<=(n:ℝ)^(-1+ε):=𝒵                                hn1 (by linarith)
        _=(n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):=by rw [ <-𝓙             hn0];congr 1;ring
        _ ≤_:=mul_le_mul_of_nonneg_left (𝓫                 hn0.le hnN (by positivity))
          (𝓁                hn0.le _)
    _=(∑ n∈Icc 1 N,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by rw [sum_mul]
    _ ≤_:=mul_le_mul_of_nonneg_right (hsumm.sum_le_tsum _ (fun n _=>𝓁                n.cast_nonneg _))
      (𝓁                N.cast_nonneg _)
lemma norm_intervalIntegral_cpow_le {ε N:ℝ} (hε:0<ε) (hN:1<=N)
    {s:ℂ} (hs:1-ε<=s.re):
    ‖∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖ <=N^ε/ε:=by
  have hn:(0:ℝ)∉𝖎        1 N:=by rw [𝓳              hN];simp
  calc
    _ ≤ ∫ t in (1:ℝ)..N,t^(-1+ε):=by
      apply intervalIntegral.norm_integral_le_of_norm_le hN
        (.of_forall (fun t ht=>?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
      rw [𝓈                                   (zero_lt_one.trans ht.1),𝔫             ]
      exact 𝒵                                ht.1.le (by linarith)
    _ =(N^ε-1)/ε:=by
      rw [integral_rpow (.inl (by linarith:-1< -1+ε))]
      have he:-1+ε+1=ε:=by ring
      simp [he]
    _<=_:=div_le_div_of_nonneg_right (by linarith) hε.le
lemma regularSeries_norm_cutoff {f:ℕ->ℂ} {c:ℂ} {D ε:ℝ}
    (hf0:f 0=0) (hf:∀ n, ‖f n‖ <=1) (hc: ‖c‖ <=1) (hD:0<=D)
    (hb:∀ t,1<=t-> ‖seriesDiscrepancy f c t‖ <=D)
    (hε:0<ε) (hε1:ε<=1/2) {N:ℕ} (hN:1<=N) {s:ℂ}
    (hs:1-ε<=s.re) (hNs:D*(1+‖s‖)<=N):
    ‖regularSeries f c s‖ <=((∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):=by
  have hNR:(1:ℝ)<=N:=by exact_mod_cast hN
  have hNP:=zero_lt_one.trans_le hNR
  have hs0:0<s.re:=by linarith
  have hhalf:1/2<=s.re:=by linarith
  have htail:=discrepancyTail_norm_le hNP hD (measurable_seriesDiscrepancy f c)
    (fun t ht=>hb t (hNR.trans ht.le)) hs0
  have hboundary: ‖seriesDiscrepancy f c N*(N:ℂ)^(-s)‖ <=D*(N:ℝ)^(-s.re):=by
    rw [norm_mul,<-𝒳                      N,𝓈                                   hNP,𝔫             ]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (𝓁                hNP.le _)
  have hsmall: ‖seriesDiscrepancy f c N*(N:ℂ)^(-s)‖ +
      ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖ <=2*(N:ℝ)^ε:=by
    have ht:D*(N:ℝ)^(-s.re)/s.re<=2*D*(N:ℝ)^(-s.re):=by
      apply (div_le_iff₀ hs0).mpr
      have hn:=𝓁                hNP.le (-s.re)
      nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
    have he:(N:ℝ)*(N:ℝ)^(-s.re)<=(N:ℝ)^ε:=by
      nth_rw 1 [ <-𝔒             (N:ℝ)]
      rw [ <-𝓙             hNP]
      apply 𝒵                                hNR
      linarith
    calc
      _ ≤D*(N:ℝ)^(-s.re)+ ‖s‖*(2*D*(N:ℝ)^(-s.re)):=by
        nth_rw 2 [norm_mul]
        exact add_le_add hboundary (mul_le_mul_of_nonneg_left (htail.trans ht) (norm_nonneg s))
      _ ≤2*(N:ℝ)*(N:ℝ)^(-s.re):=by
        have hcoeff:D+2*‖s‖*D<=2*(N:ℝ):=by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (𝓁                hNP.le (-s.re))]
      _<=_:=by nlinarith [he]
  have hi: ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖ <=(N:ℝ)^ε/ε:=by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by
      simpa using norm_intervalIntegral_cpow_le hε hNR hs)
  have hp:(N:ℝ)^ε<=(N:ℝ)^(2*ε):=𝒵                                hNR (by linarith)
  rw [regularSeries_cutoff hf0 hD (fun t ht=>hb t ht.le) hN hs0]
  calc
    _ ≤ ‖∑ n ∈Icc 1 N,f n*(n:ℂ)^(-s)‖ +
        (‖seriesDiscrepancy f c N*(N:ℂ)^(-s)‖ +
        ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖)+
        ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖ :=by
      calc
        _<= ‖(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s))-seriesDiscrepancy f c N*(N:ℂ)^(-s)+
             s*discrepancyTail (seriesDiscrepancy f c) N s‖ +
             ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖ :=norm_sub_le _ _
        _<=(‖(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s))-seriesDiscrepancy f c N*(N:ℂ)^(-s)‖ +
             ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖)+
             ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖ :=add_le_add (norm_add_le _ _) le_rfl
        _ ≤_:=by
          have htri:=norm_sub_le (∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) (seriesDiscrepancy f c N*(N:ℂ)^(-s))
          linarith
    _ ≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε)+
      2*(N:ℝ)^ε+(N:ℝ)^ε/ε:=add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) hsmall) hi
    _ ≤ ((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε)+
      2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:=by
        linarith [div_le_div_of_nonneg_right hp hε.le]
    _=_:=by ring
lemma regularSeries_norm_small_power {ε:ℝ} (hε:0<ε) (hε1:ε<=1/2):
    ∃ K:ℝ,0<K∧∀ (f:ℕ->ℂ) (c:ℂ) (D:ℝ),
      f 0=0->(∀ n, ‖f n‖ <=1)-> ‖c‖ <=1->0<=D->
      (∀ t,1<=t-> ‖seriesDiscrepancy f c t‖ <=D)->
      ∀ s:ℂ,1-ε<=s.re->
      ‖regularSeries f c s‖ <=K*((D+1)*(‖s‖+2))^(2*ε):=by
  let K₀:=(∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε
  have hK₀:0<K₀:=by
    have ht:0<=∑' n:ℕ,(n:ℝ)^(-1-ε):=tsum_nonneg (fun n=>𝓁                n.cast_nonneg _)
    dsimp [K₀]
    positivity
  refine ⟨K₀*2^(2*ε),by positivity,?_⟩
  intro f c D hf0 hf hc hD hb s hs
  let B:=(D+1)*(‖s‖+2)
  have hB:1<=B:=by dsimp [B];nlinarith [norm_nonneg s]
  let N:=⌈B⌉₊
  have hBN:B<=(N:ℝ):=𝔌           B
  have hN:1<=N:=by exact_mod_cast (hB.trans hBN)
  have hN2:(N:ℝ)<=2*B:=by
    have:=𝕛                   (zero_lt_one.trans_le hB).le
    change (N:ℝ)<B+1 at this
    linarith
  have hcut:=regularSeries_norm_cutoff hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖)<=(N:ℝ) from (by dsimp [B] at hBN;nlinarith [norm_nonneg s]))
  calc
    _<=K₀*(N:ℝ)^(2*ε):=hcut
    _ ≤K₀*(2*B)^(2*ε):=mul_le_mul_of_nonneg_left
      (𝓫                 N.cast_nonneg hN2 (by positivity)) hK₀.le
    _=_:=by rw [𝓦             (by norm_num) (by linarith:0<=B)];ring
def positiveCoefficients (f:ℕ->ℂ) (n:ℕ):ℂ:=if n=0 then 0 else f n
lemma positiveCoefficients_zero (f:ℕ->ℂ):positiveCoefficients f 0=0:=by simp [positiveCoefficients]
lemma positiveCoefficients_norm_le {f:ℕ->ℂ} (hf:∀ n, ‖f n‖ <=1) (n:ℕ):
    ‖positiveCoefficients f n‖ <=1:=by
  by_cases hn:n=0<;>simp [positiveCoefficients,hn,hf]
lemma sum_positiveCoefficients (f:ℕ->ℂ) (N:ℕ):
    ∑ n∈Icc 1 N,positiveCoefficients f n=∑ n∈Icc 1 N,f n:=by
  apply sum_congr rfl
  intro n hn
  simp [positiveCoefficients,show n≠0 from 𝖇            (mem_Icc.mp hn).1]
lemma LSeries_positiveCoefficients (f:ℕ->ℂ) (s:ℂ):
    LSeries (positiveCoefficients f) s=LSeries f s:=by
  apply LSeries_congr
  intro n hn
  simp [positiveCoefficients,hn]
lemma discrepancy_character_bound {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ≠1) (t:ℝ):
    ‖seriesDiscrepancy (positiveCoefficients (fun n=>χ (n:ZMod q))) 0 t‖ <=q+1:=by
  simpa [seriesDiscrepancy,sum_positiveCoefficients] using char_sum_Icc_norm_le hχ ⌊t⌋₊
lemma discrepancy_constant_bound {t:ℝ} (ht:1<=t):
    ‖seriesDiscrepancy (positiveCoefficients (fun _=>1)) 1 t‖ <=1:=by
  simp only [seriesDiscrepancy,sum_positiveCoefficients,𝒯               ,nsmul_eq_mul,
    mul_one,𝕧           ,𝕡                 ,one_mul]
  rw [ <-𝒳                     ,<-𝓋                 ,𝒩                ,𝒦               ]
  have ht0:=(show (0:ℝ)<=t by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr (𝓰            ht0))]
  have:=𝓒                    t
  linarith
lemma regularSeries_character_eq {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ≠1) {s:ℂ} (hs:0<s.re):
    regularSeries (positiveCoefficients (fun n=>χ (n:ZMod q))) 0 s=χ.LFunction s:=by
  let f:=positiveCoefficients (fun n=>χ (n:ZMod q))
  have hfrac:AnalyticOnNhd ℂ (regularSeries f 0) {s:ℂ | 0<s.re}:=by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro s hs
    exact (regularSeries_differentiableAt (by positivity:(0:ℝ)<=q+1)
      (fun t _=>discrepancy_character_bound hχ t) hs).differentiableWithinAt
  have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0<s.re}:=
    fun s _=>(DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have he:regularSeries f 0=ᶠ[𝓝 (2:ℂ)] χ.LFunction:=by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with z hz
    rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n=>χ.norm_le_one _))
      (by positivity:(0:ℝ)<=q+1) (fun t _=>discrepancy_character_bound hχ t) hz]
    simp only [zero_div,sub_zero]
    rw [LSeries_positiveCoefficients,DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ)∈{s:ℂ | 0<s.re} by norm_num) he hs
lemma LFunction_norm_small_power {ε:ℝ} (hε:0<ε) (hε1:ε<=1/2):
    ∃ K:ℝ,0<K∧∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ≠1->
      ∀ s:ℂ,1-ε<=s.re->
      ‖χ.LFunction s‖ <=K*((q+2)*(‖s‖+2))^(2*ε):=by
  obtain ⟨K,hK,h⟩:=regularSeries_norm_small_power hε hε1
  refine ⟨K,hK,fun q _ χ hχ s hs=>?_⟩
  have he:=h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n=>χ.norm_le_one _))
    (by simp) (by positivity) (fun t _=>discrepancy_character_bound hχ t) s hs
  rw [regularSeries_character_eq hχ (by linarith)] at he
  convert he using 1
  congr 3
  ring
lemma regularSeries_deriv_norm_small_power {ε:ℝ} (hε:0<ε) (hε1:ε<=1/2):
    ∃ K:ℝ,0<K∧∀ (f:ℕ->ℂ) (c:ℂ) (D:ℝ),
      f 0=0->(∀ n, ‖f n‖ <=1)-> ‖c‖ <=1->0<=D->
      (∀ t,1<=t-> ‖seriesDiscrepancy f c t‖ <=D)->
      ∀ s:ℂ,1-ε/2<=s.re->
      ‖deriv (regularSeries f c) s‖ <=K*((D+1)*(‖s‖+2))^(2*ε):=by
  obtain ⟨K,hK,h⟩:=regularSeries_norm_small_power hε hε1
  refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
  intro f c D hf0 hf hc hD hb s hs
  have hε2:0<ε/2:=by positivity
  have hre (z:ℂ) (hz:dist z s<=ε/2):1-ε<=z.re:=by
    have hd:=𝒻                  (s-z)
    rw [𝓸             ,<-dist_eq_norm,dist_comm] at hd
    linarith
  have hd:DiffContOnCl ℂ (regularSeries f c) (Metric.ball s (ε/2)):=by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    exact (regularSeries_differentiableAt hD (fun t ht=>hb t ht.le) (by
      have:=hre z (Metric.mem_closedBall.mp hz)
      linarith)).differentiableWithinAt
  have hbnd (z:ℂ) (hz:z∈Metric.sphere s (ε/2)):
      ‖regularSeries f c z‖ <=K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):=by
    have hdist:=Metric.mem_sphere.mp hz
    have hzR:=hre z hdist.le
    have hnorm: ‖z‖+2<=2*(‖s‖+2):=by
      have: ‖z‖ <=dist z s+ ‖s‖ :=by simpa [dist_eq_norm] using norm_add_le (z-s) s
      rw [hdist] at this
      nlinarith [norm_nonneg s]
    calc
      _<=K*((D+1)*(‖z‖+2))^(2*ε):=h f c D hf0 hf hc hD hb z hzR
      _ ≤K*(2*((D+1)*(‖s‖+2)))^(2*ε):=mul_le_mul_of_nonneg_left
        (𝓫                 (by positivity) (by nlinarith) (by positivity)) hK.le
      _=_:=by rw [𝓦             (by positivity) (by positivity)];ring
  have hder:=𝔭                                                  hε2 hd hbnd
  convert hder using 1
  ring
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
open Finset
open Complex Filter Topology Finset
lemma power_series_tail_bound {a:ℕ->ℝ} {M r z:ℝ} (_hM:0<=M)
    (hr:0<r) (hz:0<=z) (hzr:z<r)
    (hb:∀ n, |a n| <=M/r^n) (N:ℕ):
    |∑' n:ℕ,a (n+N)*z^(n+N)| <=M*(z/r)^N/(1-z/r):=by
  have hρ:0<=z/r:=div_nonneg hz hr.le
  have hρ1:z/r<1:=(div_lt_one hr).mpr hzr
  have hg:=(summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
  have hbound (n:ℕ): ‖a (n+N)*z^(n+N)‖ <=(M*(z/r)^N)*(z/r)^n:=by
    rw [𝒦               ,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    calc
      _<=(M/r^(n+N))*z^(n+N):=mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hz _)
      _=M*(z/r)^(n+N):=by rw [div_pow];ring
      _=_:=by rw [pow_add];ring
  have hn:=hg.of_nonneg_of_le (fun n=>norm_nonneg _) hbound
  calc
    _= ‖∑' n:ℕ,a (n+N)*z^(n+N)‖ :=(𝒦                _).symm
    _<=∑' n:ℕ, ‖a (n+N)*z^(n+N)‖ :=norm_tsum_le_tsum_norm hn
    _<=∑' n:ℕ,(M*(z/r)^N)*(z/r)^n:=hn.tsum_le_tsum hbound hg
    _=_:=by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1];rfl
lemma residue_lower_bound_of_taylor {a:ℕ->ℝ} {R M r z:ℝ} {N:ℕ}
    (hM:0<=M) (hr:0<r) (hz:1<z) (hzr:z<r)
    (hb:∀ n, |a n| <=M/r^n) (ha0:1-R<=a 0)
    (ha:∀ n,-R<=a n) (hN:1<=N)
    (hvalue:(∑' n:ℕ,a n*z^n)<=R/(z-1))
    (htail:M*(z/r)^N/(1-z/r)<=1/2):
    (z-1)/2<=R*z^N:=by
  have heach:∀ n,(if n=0 then 1 else (0:ℝ))-R*z^n<=a n*z^n:=by
    intro n
    by_cases hn:n=0
    · simpa [hn] using ha0
    · simp only [hn,↓reduceIte,zero_sub]
      nlinarith [mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
  have hsum:=𝒧                 (s:=range N) (fun n _=>heach n)
  have hzero:(∑ n∈range N,if n=0 then 1 else (0:ℝ))=1:=by
    simp [show 0<N by omega]
  rw [sum_sub_distrib,hzero,<-mul_sum] at hsum
  have htail':=power_series_tail_bound hM hr (zero_lt_one.trans hz).le hzr hb N
  have ht:-(1/2:ℝ)<=∑' n:ℕ,a (n+N)*z^(n+N):=by
    have:=(abs_le.mp (htail'.trans htail)).1
    linarith
  have hs:Summable (fun n:ℕ=>a n*z^n):=by
    have hρ:0<=z/r:=by positivity
    have hρ1:z/r<1:=(div_lt_one hr).mpr hzr
    apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
    intro n
    rw [𝒦               ,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
    calc
      _<=(M/r^n)*z^n:=mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
      _=M*(z/r)^n:=by rw [div_mul_eq_mul_div,div_pow];ring
  have hdecomp:=hs.sum_add_tsum_nat_add N
  have hm:1/2<=R/(z-1)+R*(∑ n∈range N,z^n):=by linarith
  have hgeom:=geom_sum_mul z N
  have hv:=(le_div_iff₀ (sub_pos.mpr hz)).mp
    (show (1/2:ℝ)<=(R+R*(∑ n∈range N,z^n)*(z-1))/(z-1) from by
      rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
      exact hm)
  have hid:R+R*(∑ n∈range N,z^n)*(z-1)=R*z^N:=by
    rw [mul_assoc R,hgeom]
    ring
  rw [hid] at hv
  linarith
noncomputable def signedTaylorCoeff (H:ℂ->ℂ) (n:ℕ):ℝ:=
  (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma signedTaylorCoeff_hasSum {H:ℂ->ℂ} {r z:ℝ}
    (hf:DifferentiableOn ℂ H (Metric.ball 2 r)) (hz: |z| <r):
    HasSum (fun n=>signedTaylorCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re:=by
  have hmem:((2-z:ℝ):ℂ)∈Metric.ball (2:ℂ) r:=by
    rw [Metric.mem_ball,dist_eq_norm]
    have he:((2-z:ℝ):ℂ)-(2:ℂ)=-(z:ℂ):=by push_cast;ring
    simpa [he,𝒩                ,𝒦               ] using hz
  have hs:=(Complex.hasSum_taylorSeries_on_ball hf hmem).map ň             𝕃                    
  change HasSum (fun n=>((n.factorial:ℂ)⁻¹*
    ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
  convert hs using 1
  funext n
  dsimp [signedTaylorCoeff]
  have he:((2-z:ℝ):ℂ)-(2:ℂ)=-(z:ℂ):=by push_cast;ring
  rw [he,show (-(z:ℂ))^n=(-1:ℂ)^n*(z:ℂ)^n by rw [ <-mul_pow];congr 1;ring]
  have hmul:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2)=
      ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:=by ring
  rw [hmul]
  simp only [ <-𝔐                 ,𝓹             ,𝓀                ,𝓢                ,
    mul_zero,sub_zero]
lemma signedTaylorCoeff_norm_bound {H:ℂ->ℂ} {r M:ℝ} (hr:0<r)
    (hf:DiffContOnCl ℂ H (Metric.ball 2 r))
    (hb:∀ s∈Metric.sphere 2 r, ‖H s‖ <=M) (n:ℕ):
    |signedTaylorCoeff H n| <=M/r^n:=by
  have hder:=𝔣                                                          n hr hf hb
  have hfact:(n.factorial:ℝ)≠0:=by positivity
  calc
    _<= ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖ :=Complex.abs_re_le_norm _
    _=(n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖ :=by simp [norm_pow]
    _<=(n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):=by gcongr
    _=_:=by field_simp
lemma signedTaylorCoeff_pole (R:ℝ) (n:ℕ):
    signedTaylorCoeff (fun s:ℂ=>(R:ℂ)/(s-1)) n=R:=by
  unfold signedTaylorCoeff
  simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
  have hi:iteratedDeriv n (fun s:ℂ=>(s-1)⁻¹) 2=(-1:ℂ)^n*n.factorial:=by
    rw [iteratedDeriv_eq_iterate]
    simpa only [one_mul,one_pow,show (2:ℂ)-1=1 by norm_num,one_zpow,mul_one] using
      congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
  rw [hi]
  have hf:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hp:(-1:ℂ)^n*(-1:ℂ)^n=1:=by rw [ <-mul_pow];simp
  have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial))=R:=by
    calc
      _=((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial):=by ring
      _=_:=by rw [hp,inv_mul_cancel₀ hf];ring
  rw [he,𝓀                ]
lemma signedTaylorCoeff_sub {F G:ℂ->ℂ} (hF:AnalyticAt ℂ F 2)
    (hG:AnalyticAt ℂ G 2) (n:ℕ):
    signedTaylorCoeff (fun s=>F s-G s) n=signedTaylorCoeff F n-signedTaylorCoeff G n:=by
  unfold signedTaylorCoeff
  have hd:=iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
  change iteratedDeriv n (fun s=>F s-G s) 2=_ at hd
  rw [hd,mul_sub,𝓸             ]
open scoped ComplexOrder in
lemma signedTaylorCoeff_LSeries_nonneg {a:ℕ->ℂ} (ha:∀ n,0<=a n)
    (hc:LSeries.abscissaOfAbsConv a<(2:ℝ)) (n:ℕ):
    0<=signedTaylorCoeff (LSeries a) n:=by
  have h:=LSeries.iteratedDeriv_alternating ha hc n
  have hf:(0:ℝ)<=(n.factorial:ℝ)⁻¹:=by positivity
  have hr:=(Complex.nonneg_iff.mp h).1
  unfold signedTaylorCoeff
  have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2=
      (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):=by ring
  rw [he]
  simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma LSeries_two_re_ge_one {a:ℕ->ℂ} (ha:∀ n,0<=a n)
    (ha1:1<=a 1) (hc:LSeries.abscissaOfAbsConv a<(2:ℝ)):
    1<=(LSeries a 2).re:=by
  have hs:LSeriesSummable a 2:=LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
  have hl:=hs.le_tsum 1 (fun n _=>LSeries.term_nonneg (ha n) 2)
  have hterm:LSeries.term a 2 1=a 1:=by simp
  rw [hterm] at hl
  exact (Complex.le_def.mp (ha1.trans hl)).1
open scoped ComplexOrder in
lemma signedTaylorCoeff_regular_nonneg {H:ℂ->ℂ} {a:ℕ->ℂ} {R:ℝ}
    (ha:∀ n,0<=a n) (ha1:1<=a 1)
    (hc:LSeries.abscissaOfAbsConv a<(2:ℝ))
    (he:H=ᶠ[𝓝 (2:ℂ)] fun s=>LSeries a s-(R:ℂ)/(s-1)):
    1-R<=(H 2).re∧∀ n,-R<=signedTaylorCoeff H n:=by
  have hL:AnalyticAt ℂ (LSeries a) 2:=LSeries_analyticOnNhd a 2 (by simpa using hc)
  have hP:AnalyticAt ℂ (fun s:ℂ=>(R:ℂ)/(s-1)) 2:=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  constructor
  · rw [he.self_of_nhds]
    have h:=LSeries_two_re_ge_one ha ha1 hc
    simp only [show (2:ℂ)-1=1 by norm_num,div_one,𝓸             ,𝓀                ]
    linarith
  · intro n
    unfold signedTaylorCoeff
    rw [he.iteratedDeriv_eq]
    change-R<=signedTaylorCoeff (fun s=>LSeries a s-(R:ℂ)/(s-1)) n
    rw [signedTaylorCoeff_sub hL hP,signedTaylorCoeff_pole]
    linarith [signedTaylorCoeff_LSeries_nonneg ha hc n]
lemma residue_polynomial_lower {a:ℕ->ℝ} {R A Q z ε:ℝ}
    (hA:0<=A) (hQ:2<=Q) (hQA:12*A<=Q)
    (hz:1<z) (hz1:z<=5/4) (hzε:60*(z-1)<=ε)
    (hb:∀ n, |a n| <=(A*Q^4)/(3/2)^n)
    (ha0:1-R<=a 0) (ha:∀ n,-R<=a n)
    (hv:(∑' n:ℕ,a n*z^n)<=R/(z-1)):
    ((z-1)/(2*z))*Q^(-ε)<=R:=by
  have hQ0:0<Q:=by linarith
  have hQ1:1<=Q:=by linarith
  have hlogQ:0<𝒝        Q:=𝕄            (by linarith)
  have hz0:0<z:=by linarith
  have hlogz:0<𝒝        z:=𝕄            hz
  let N:ℕ:=⌈60*𝒝        Q⌉₊
  have hNlo:60*𝒝        Q<=(N:ℝ):=𝔌           _
  have hNhi:(N:ℝ)<60*𝒝        Q+1:=𝕛                   (by positivity)
  have hN:1<=N:=by
    have:0<(N:ℝ):=lt_of_lt_of_le (by positivity) hNlo
    exact_mod_cast (show 1<=N from 𝕈.mpr                      (by exact_mod_cast this.ne'))
  have hρ:0<=z/(3/2):=by positivity
  have hρ1:z/(3/2)<=5/6:=by linarith
  have hlogρ:𝒝        (5/6:ℝ)<=-(1/6:ℝ):=by
    have:=𝔉                          (by norm_num:(0:ℝ)<5/6)
    linarith
  have hdecay:(z/(3/2))^N<=Q^(-10:ℝ):=by
    calc
      _<=(5/6:ℝ)^N:=pow_le_pow_left₀ hρ hρ1 N
      _ =𝔾        (𝒝        (5/6:ℝ)*(N:ℝ)):=by
        rw [ <-𝓏                ,𝔈                    (by norm_num:(0:ℝ)<5/6)]
      _ ≤𝔾        (𝒝        Q*(-10)):=by
        apply ĕ.mpr              
        have hN0:(0:ℝ)<=N:=𝒨               N
        nlinarith [mul_le_mul_of_nonneg_right hlogρ hN0]
      _=_:=(𝔈                    hQ0 _).symm
  have htail:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2))<=1/2:=by
    have hden:0<1-z/(3/2):=by linarith
    have hpow:Q^4*Q^(-10:ℝ)<=Q⁻¹:=by
      calc
        _ =Q^(-6:ℝ):=by
          rw [ <-𝓏                ,<-𝓙             hQ0]
          norm_num
        _<=Q^(-1:ℝ):=𝒵                                hQ1 (by norm_num)
        _=Q⁻¹:=𝖜                 Q
    have hp:(A*Q^4)*(z/(3/2))^N<=A/Q:=by
      calc
        _<=(A*Q^4)*Q^(-10:ℝ):=mul_le_mul_of_nonneg_left hdecay (by positivity)
        _<=A*Q⁻¹:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hpow hA
        _=_:=by rw [div_eq_mul_inv]
    have hAQ:A/Q<=1/12:=(div_le_iff₀ hQ0).mpr (by linarith)
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hres:=residue_lower_bound_of_taylor (by positivity:(0:ℝ)<=A*Q^4)
    (by norm_num:(0:ℝ)<3/2) hz (by linarith:z<3/2) hb ha0 ha hN hv htail
  have hzpow:z^N<=z*Q^ε:=by
    have hlogz':60*𝒝        z<=ε:=by
      have:=𝔉                          hz0
      linarith
    calc
      _=𝔾        (𝒝        z*(N:ℝ)):=by rw [ <-𝓏                ,𝔈                    hz0]
      _ ≤𝔾        (𝒝        z+(𝒝        Q)*ε):=by
        apply ĕ.mpr              
        have h1:=mul_le_mul_of_nonneg_left hNhi.le hlogz.le
        have h2:=mul_le_mul_of_nonneg_left hlogz' hlogQ.le
        nlinarith
      _=_:=by rw [Real.exp_add,Real.exp_log hz0,𝔈                    hQ0]
  have hR:0<=R:=by
    by_contra! h
    have:=mul_neg_of_neg_of_pos h (pow_pos hz0 N)
    linarith
  have hres':(z-1)/2<=R*(z*Q^ε):=hres.trans (mul_le_mul_of_nonneg_left hzpow hR)
  rw [𝒹             hQ0.le,<-div_eq_mul_inv]
  apply (div_le_iff₀ (𝓜                    hQ0 ε)).mpr
  apply (div_le_iff₀ (by positivity:(0:ℝ)<2*z)).mpr
  nlinarith
open Complex Filter Topology Finset Set MeasureTheory
noncomputable def zetaRegular:ℂ->ℂ:=
  regularSeries (positiveCoefficients (fun _=>1)) 1
lemma zetaRegular_differentiableAt {s:ℂ} (hs:0<s.re):
    DifferentiableAt ℂ zetaRegular s:=
  regularSeries_differentiableAt zero_le_one (fun _ ht=>discrepancy_constant_bound ht.le) hs
lemma zetaRegular_eq_of_one_lt_re {s:ℂ} (hs:1<s.re):
    zetaRegular s=riemannZeta s-1/(s-1):=by
  rw [zetaRegular,regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (by simp))
    zero_le_one (fun _ ht=>discrepancy_constant_bound ht.le) hs,LSeries_positiveCoefficients]
  rw [show (fun _:ℕ=>(1:ℂ))=1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma poleRemovedZeta_eq {s:ℂ} (hs:0<s.re):
    DirichletCharacter.LFunctionTrivChar₁ 1 s=(s-1)*zetaRegular s+1:=by
  have hF:AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {s:ℂ | 0<s.re}:=
    fun z _=>(DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hG:AnalyticOnNhd ℂ (fun s:ℂ=>(s-1)*zetaRegular s+1) {s:ℂ | 0<s.re}:=by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro z hz
    exact (((differentiableAt_id.sub_const 1).mul (zetaRegular_differentiableAt hz)).add_const 1).differentiableWithinAt
  have he:DirichletCharacter.LFunctionTrivChar₁ 1=ᶠ[𝓝 (2:ℂ)]
      fun s:ℂ=>(s-1)*zetaRegular s+1:=by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with z hz
    have hz1:z≠1:=by intro h;simp [h] at hz
    rw [DirichletCharacter.LFunctionTrivChar₁,𝔀                     hz1,
      DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
      zetaRegular_eq_of_one_lt_re hz]
    field_simp
    ring
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ)∈{s:ℂ | 0<s.re} by norm_num) he hs
lemma zetaRegular_eq {s:ℂ} (hs:0<s.re) (hs1:s≠1):
    zetaRegular s=riemannZeta s-1/(s-1):=by
  have h:=poleRemovedZeta_eq hs
  rw [DirichletCharacter.LFunctionTrivChar₁,𝔀                     hs1,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] at h
  have hn:s-1≠0:=sub_ne_zero.mpr hs1
  apply (mul_left_cancel₀ hn)
  rw [mul_sub,mul_div_cancel₀ _ hn]
  linear_combination-h
lemma regularSeries_norm_simple {f:ℕ->ℂ} {c:ℂ} {D:ℝ} (hD:0<=D)
    (hb:∀ t,1<t-> ‖seriesDiscrepancy f c t‖ <=D) {s:ℂ} (hs:0<s.re):
    ‖regularSeries f c s‖ <= ‖c‖+‖s‖*D/s.re:=by
  have h:=discrepancyTail_norm_le zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  simp only [Real.one_rpow,mul_one] at h
  calc
    _<= ‖c‖+‖s*discrepancyTail (seriesDiscrepancy f c) 1 s‖ :=norm_add_le _ _
    _<= ‖c‖+‖s‖*(D/s.re):=by rw [norm_mul];gcongr
    _=_:=by ring
lemma closedBall_two_re_norm {s:ℂ} (hs:s∈Metric.closedBall 2 (7/4:ℝ)):
    (1/4:ℝ)<=s.re∧ ‖s‖ <=4:=by
  have hd:=Metric.mem_closedBall.mp hs
  have hr:=𝒻                  ((2:ℂ)-s)
  rw [𝓸             ,<-dist_eq_norm,dist_comm] at hr
  have hn: ‖s‖ <=dist s 2+‖(2:ℂ)‖ :=by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
  norm_num at hr hn
  constructor<;>linarith
lemma zetaRegular_norm_le_seventeen {s:ℂ} (hs:s∈Metric.closedBall 2 (7/4:ℝ)):
    ‖zetaRegular s‖ <=17:=by
  obtain ⟨hre,hnorm⟩:=closedBall_two_re_norm hs
  have hp:0<s.re:=by linarith
  have h:=regularSeries_norm_simple zero_le_one (fun _ ht=>discrepancy_constant_bound ht.le) hp
  change ‖zetaRegular s‖ <=_ at h
  norm_num at h
  have hq: ‖s‖/s.re<=16:=(div_le_iff₀ hp).mpr (by linarith)
  linarith
lemma LFunction_norm_polynomial {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ≠1) {s:ℂ} (hs:s∈Metric.closedBall 2 (7/4:ℝ)):
    ‖χ.LFunction s‖ <=16*((q:ℝ)+1):=by
  obtain ⟨hre,hnorm⟩:=closedBall_two_re_norm hs
  have hp:0<s.re:=by linarith
  have hb:=regularSeries_norm_simple (by positivity:(0:ℝ)<=q+1)
    (fun t _=>discrepancy_character_bound hχ t) hp
  rw [regularSeries_character_eq hχ hp] at hb
  simp only [norm_zero,zero_add] at hb
  apply hb.trans
  apply (div_le_iff₀ hp).mpr
  nlinarith [𝒨               (α:=ℝ) q]
noncomputable def regularizedZetaProduct (P:ℂ->ℂ) (s:ℂ):ℂ:=
  zetaRegular s*P s+dslope P 1 s
lemma regularizedZetaProduct_differentiableOn {P:ℂ->ℂ}
    (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re}):
    DifferentiableOn ℂ (regularizedZetaProduct P) {s:ℂ | 0<s.re}:=by
  have hs:{s:ℂ | 0<s.re}∈𝓝 (1:ℂ):=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hd:=(Complex.differentiableOn_dslope hs).mpr hP
  have hz:DifferentiableOn ℂ zetaRegular {s:ℂ | 0<s.re}:=
    fun s hs=>(zetaRegular_differentiableAt hs).differentiableWithinAt
  exact (hz.mul hP).add hd
lemma regularizedZetaProduct_eq {P:ℂ->ℂ} {s:ℂ} (hs:0<s.re) (hs1:s≠1):
    regularizedZetaProduct P s=riemannZeta s*P s-P 1/(s-1):=by
  rw [regularizedZetaProduct,zetaRegular_eq hs hs1,dslope_of_ne P hs1,slope_def_field]
  ring
lemma regularizedZetaProduct_bound {P:ℂ->ℂ} {B:ℝ}
    (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re}) (_hB:0<=B)
    (hb:∀ s∈Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ <=B):
    DiffContOnCl ℂ (regularizedZetaProduct P) (Metric.ball 2 (3/2:ℝ))∧
      ∀ s∈Metric.closedBall (2:ℂ) (3/2:ℝ), ‖regularizedZetaProduct P s‖ <=21*B:=by
  have hsRe (s:ℂ) (hs:s∈Metric.closedBall 2 (7/4:ℝ)):0<s.re:=by
    have:=(closedBall_two_re_norm hs).1
    linarith
  have hder (s:ℂ) (hs:s∈Metric.closedBall 2 (3/2:ℝ)): ‖deriv P s‖ <=4*B:=by
    have hsub:Metric.closedBall s (1/4:ℝ)⊆Metric.closedBall (2:ℂ) (7/4:ℝ):=by
      intro z hz
      have hdist:=dist_triangle z s (2:ℂ)
      have hz':=Metric.mem_closedBall.mp hz
      have hs':=Metric.mem_closedBall.mp hs
      apply Metric.mem_closedBall.mpr
      linarith
    have hdiff:DiffContOnCl ℂ P (Metric.ball s (1/4:ℝ)):=by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num:(1/4:ℝ)≠0)]
      exact hP.mono (fun z hz=>hsRe z (hsub hz))
    have h:=𝔭                                                  (by norm_num:(0:ℝ)<1/4)
      hdiff (fun z hz=>hb z (hsub (Metric.sphere_subset_closedBall hz)))
    convert h using 1;ring
  have hone:(1:ℂ)∈Metric.closedBall (2:ℂ) (3/2:ℝ):=by
    norm_num [Metric.mem_closedBall,dist_eq_norm]
  have hdslope (s:ℂ) (hs:s∈Metric.closedBall 2 (3/2:ℝ)): ‖dslope P 1 s‖ <=4*B:=by
    by_cases hs1:s=1
    · subst s
      simpa only [dslope_same] using hder 1 hone
    · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
      have hd:=(convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz=>(hP z (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
          ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
            (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
  constructor
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num:(3/2:ℝ)≠0)]
    exact (regularizedZetaProduct_differentiableOn hP).mono
      (fun z hz=>hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))
  · intro s hs
    have hs':=Metric.closedBall_subset_closedBall (by norm_num:(3/2:ℝ)<=7/4) hs
    calc
      _<= ‖zetaRegular s*P s‖+‖dslope P 1 s‖ :=norm_add_le _ _
      _<=17*B+4*B:=by rw [norm_mul];gcongr;exact zetaRegular_norm_le_seventeen hs';exact hb s hs';exact hdslope s hs
      _=_:=by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def PrimePowerEq (p:ℕ) (f g:ArithmeticFunction ℂ):Prop:=
  ∀ k:ℕ,f (p^k)=g (p^k)
lemma PrimePowerEq.refl (p:ℕ) (f:ArithmeticFunction ℂ):PrimePowerEq p f f:=fun _=>rfl
lemma PrimePowerEq.mul {p:ℕ} (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
    (hf:PrimePowerEq p f f') (hg:PrimePowerEq p g g'):PrimePowerEq p (f*g) (f'*g'):=by
  intro k
  simp only [𝓨                           ]
  apply 𝒡                rfl
  intro x hx
  obtain ⟨i,hi,hxi⟩:=(ā                 hp).mp (𝓽.mp               
    (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
  obtain ⟨j,hj,hxj⟩:=(ā                 hp).mp (𝓽.mp               
    (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
  rw [hxi,hxj,hf,hg]
lemma primePower_zeta {p:ℕ} (hp:p.Prime) (k:ℕ):
    (𝒭                      :ArithmeticFunction ℂ) (p^k)=1:=by
  simp [hp.ne_zero]
lemma primePower_one {p:ℕ} (hp:p.Prime) (k:ℕ):
    (1:ArithmeticFunction ℂ) (p^k)=(0:ℂ)^k:=by
  cases k with
  | zero=>simp
  | succ k=>
    have hn:p^(k+1)≠1:=by
      have h:1<p^(k+1):=one_lt_pow₀ hp.one_lt (by omega)
      omega
    simp [hp.ne_one]
lemma primePower_character {q p:ℕ} (χ:DirichletCharacter ℂ q) (hp:p.Prime) (k:ℕ):
    toArithmeticFunction (χ ·) (p^k)=χ (p:ZMod q)^k:=by
  simp [toArithmeticFunction,hp.ne_zero]
lemma arithmetic_convolution_nonneg {f g:ArithmeticFunction ℂ}
    (hf:∀ n,0<=f n) (hg:∀ n,0<=g n) (n:ℕ):0<=(f*g) n:=by
  rw [𝓨                           ]
  exact 𝓉                 (fun x _=>mul_nonneg (hf x.1) (hg x.2))
noncomputable def biquadraticCoefficients {q r:ℕ}
    (χ:DirichletCharacter ℂ q) (ψ:DirichletCharacter ℂ r):ArithmeticFunction ℂ:= 𝒭                      *toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·)*
    (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma biquadraticCoefficients_multiplicative {q r:ℕ}
    (χ:DirichletCharacter ℂ q) (ψ:DirichletCharacter ℂ r):
    (biquadraticCoefficients χ ψ).IsMultiplicative:=by
  exact ((isMultiplicative_zeta.natCast.mul (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ)).mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction χ).pmul (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ))
lemma biquadraticCoefficients_comm {q r:ℕ}
    (χ:DirichletCharacter ℂ q) (ψ:DirichletCharacter ℂ r):
    biquadraticCoefficients χ ψ=biquadraticCoefficients ψ χ:=by
  unfold biquadraticCoefficients
  rw [Ĉ                           ]
  ring
lemma biquadratic_prime_zero {q r p:ℕ}
    (χ:DirichletCharacter ℂ q) (ψ:DirichletCharacter ℂ r) (hp:p.Prime)
    (hχ:χ (p:ZMod q)=0):
    PrimePowerEq p (biquadraticCoefficients χ ψ) ψ.zetaMul:=by
  have hf:PrimePowerEq p (toArithmeticFunction (χ ·)) 1:=by
    intro k
    rw [primePower_character χ hp,hχ,primePower_one hp]
  have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:=by
    intro k
    rw [𝓵                            ,primePower_character χ hp,primePower_character ψ hp,
      hχ,<-mul_pow,zero_mul,primePower_one hp]
  have h:=((PrimePowerEq.refl p (𝒭                      :ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  simpa only [mul_one,biquadraticCoefficients,DirichletCharacter.zetaMul] using h
lemma biquadratic_prime_one {q r p:ℕ}
    (χ:DirichletCharacter ℂ q) (ψ:DirichletCharacter ℂ r) (hp:p.Prime)
    (hχ:χ (p:ZMod q)=1):
    PrimePowerEq p (biquadraticCoefficients χ ψ) (ψ.zetaMul*ψ.zetaMul):=by
  have hf:PrimePowerEq p (toArithmeticFunction (χ ·)) 𝒭                      :=by
    intro k
    rw [primePower_character χ hp,hχ,one_pow,primePower_zeta hp]
  have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      (toArithmeticFunction (ψ ·)):=by
    intro k
    rw [𝓵                            ,primePower_character χ hp,hχ,one_pow,one_mul]
  have h:=((PrimePowerEq.refl p (𝒭                      :ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  have he:(𝒭                      :ArithmeticFunction ℂ)*𝒭                      *
      toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·)=ψ.zetaMul*ψ.zetaMul:=by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h
lemma biquadratic_prime_neg_one {q r p:ℕ}
    (χ:DirichletCharacter ℂ q) (ψ:DirichletCharacter ℂ r) (hp:p.Prime)
    (hχ:χ (p:ZMod q)=-1) (hψ:ψ (p:ZMod r)=-1):
    PrimePowerEq p (biquadraticCoefficients χ ψ) (χ.zetaMul*χ.zetaMul):=by
  have hg:PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):=by
    intro k
    rw [primePower_character ψ hp,primePower_character χ hp,hχ,hψ]
  have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      𝒭                      :=by
    intro k
    rw [𝓵                            ,primePower_character χ hp,primePower_character ψ hp,
      hχ,hψ,<-mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
  have h:=((PrimePowerEq.refl p (𝒭                      :ArithmeticFunction ℂ)).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
  have he:(𝒭                      :ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
      toArithmeticFunction (χ ·)*𝒭                      =χ.zetaMul*χ.zetaMul:=by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h
lemma biquadraticCoefficients_nonneg {q r:ℕ} {χ:DirichletCharacter ℂ q}
    {ψ:DirichletCharacter ℂ r} (hχ:χ^2=1) (hψ:ψ^2=1) (n:ℕ):
    0<=biquadraticCoefficients χ ψ n:=by
  have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0<=biquadraticCoefficients χ ψ (p^k):=by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
    · rw [biquadratic_prime_zero χ ψ hp h0 k]
      exact DirichletCharacter.zetaMul_nonneg hψ _
    · rw [biquadratic_prime_one χ ψ hp h1 k]
      exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hψ)
        (DirichletCharacter.zetaMul_nonneg hψ) _
    · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_zero ψ χ hp h0 k]
        exact DirichletCharacter.zetaMul_nonneg hχ _
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_one ψ χ hp h1 k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
      · rw [biquadratic_prime_neg_one χ ψ hp hm hm' k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  · simpa only [(biquadraticCoefficients_multiplicative χ ψ).multiplicative_factorization _ hn,
      Finsupp.prod,𝕼                        ] using
      Finset.prod_nonneg (fun p hp'=>hp p (𝔪                             hp') _)
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma quadratic_character_im {q:ℕ} {χ:DirichletCharacter ℂ q} (hχ:χ^2=1)
    (a:ZMod q):(χ a).im=0:=by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h<;>simp [h]
lemma regularSeries_im_zero {f:ℕ->ℂ} {c:ℂ} {D:ℝ}
    (hf:∀ n,(f n).im=0) (hc:c.im=0) (hD:0<=D)
    (hb:∀ t,1<t-> ‖seriesDiscrepancy f c t‖ <=D) {x:ℝ} (hx:0<x):
    (regularSeries f c x).im=0:=by
  have hi:=discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (show 0<(x:ℂ).re from hx)
  have he:(discrepancyTail (seriesDiscrepancy f c) 1 x).im=0:=by
    unfold discrepancyTail
    change RCLike.im (∫ t in Ioi (1:ℝ),seriesDiscrepancy f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
    rw [ <-integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:=by
      rw [show-((x:ℂ)+1)=(-(x+1):ℝ) by push_cast;rfl,
         <-𝕑                   (by exact (zero_lt_one.trans ht).le:0<=t)]
      rfl
    change (seriesDiscrepancy f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
    rw [𝓲             ,hp,mul_zero,zero_add]
    have hz:(seriesDiscrepancy f c t).im=0:=by simp [seriesDiscrepancy,𝓲             ,hc,hf]
    rw [hz,zero_mul]
  simp [regularSeries,𝓲             ,hc,he]
lemma quadratic_LFunction_im {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ≠1) (hχ2:χ^2=1) {x:ℝ} (hx:0<x):(χ.LFunction x).im=0:=by
  rw [ <-regularSeries_character_eq hχ hx]
  apply regularSeries_im_zero _ (by simp) (by positivity:(0:ℝ)<=q+1)
    (fun t _=>discrepancy_character_bound hχ t) hx
  intro n
  simp only [positiveCoefficients]
  split_ifs<;>simp [quadratic_character_im hχ2]
lemma LSeries_character_summable {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1<s.re):
    LSeriesSummable (toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))) s:=by
  apply (LSeriesSummable_congr _ (fun h=>(χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
  exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma LSeries_character_eq {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1<s.re):
    LSeries (toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))) s=χ.LFunction s:=by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma LSeries_zeta_complex_eq {s:ℂ} (hs:1<s.re):
    LSeries (𝒭                      :ArithmeticFunction ℂ) s=riemannZeta s:=by
  rw [ <-LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  intro n hn
  simp [hn]
lemma LSeries_zetaMul_eq {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1<s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:=by
  have hz:LSeriesSummable (𝒭                      :ArithmeticFunction ℂ) s:=by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
    intro n hn
    simp [hn]
  rw [DirichletCharacter.zetaMul,𝓭                               hz
    (LSeries_character_summable χ hs),LSeries_character_eq χ hs,LSeries_zeta_complex_eq hs]
open scoped ComplexOrder in
lemma quadratic_LFunction_re_pos_of_one_lt {q:ℕ} [NeZero q]
    {χ:DirichletCharacter ℂ q} (hχ2:χ^2=1) {x:ℝ} (hx:1<x):
    0<(χ.LFunction x).re:=by
  have hp:=LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ2)
    (χ.isMultiplicative_zetaMul.map_one▸zero_lt_one)
    (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs=>χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
  rw [LSeries_zetaMul_eq χ hx] at hp
  have hr:=(Complex.pos_iff.mp hp).1
  rw [𝓹             ,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
  exact (mul_pos_iff.mp hr).resolve_right (fun h=>(riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma quadratic_LFunction_re_pos_one {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ≠1) (hχ2:χ^2=1):0<(χ.LFunction 1).re:=by
  have hc:Continuous (fun x:ℝ=>(χ.LFunction x).re):=
    𝕃.comp                     ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      𝔊                        )
  have hn:0<=(χ.LFunction 1).re:=by
    apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds:
      Tendsto (fun x:ℝ=>(χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (quadratic_LFunction_re_pos_of_one_lt hχ2 hx).le
  refine lt_of_le_of_ne hn ?_
  intro he
  apply DirichletCharacter.LFunction_apply_one_ne_zero hχ
  apply 𝕾          
  · simpa using he.symm
  · simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one
lemma quadratic_LFunction_re_pos_of_no_root {q:ℕ} [NeZero q]
    {χ:DirichletCharacter ℂ q} (hχ:χ≠1) (hχ2:χ^2=1)
    {β:ℝ} (hβ:0<β) (hβ1:β<=1)
    (hz:∀ x∈Set.Icc β 1,χ.LFunction x≠0):0<(χ.LFunction β).re:=by
  by_contra! hn
  have hc:Continuous (fun x:ℝ=>(χ.LFunction x).re):=
    𝕃.comp                     ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      𝔊                        )
  obtain ⟨x,hx,hxe⟩:=intermediate_value_Icc hβ1 hc.continuousOn
    (show (0:ℝ)∈Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
      ⟨hn,(quadratic_LFunction_re_pos_one hχ hχ2).le⟩)
  apply hz x hx
  apply 𝕾          
  · simpa using hxe
  · simpa using quadratic_LFunction_im hχ hχ2 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
noncomputable def productCharacter {q r:ℕ} (χ:DirichletCharacter ℂ q)
    (ψ:DirichletCharacter ℂ r):DirichletCharacter ℂ (q*r):=
  χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma changeLevel_natCast {q m:ℕ} (χ:DirichletCharacter ℂ q) (hqm:q∣m)
    {n:ℕ} (hn:n.Coprime m):
    χ.changeLevel hqm (n:ZMod m)=χ (n:ZMod q):=by
  have h:=χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
  simp only [ZMod.coe_unitOfCoprime] at h
  rw [ZMod.cast_natCast hqm] at h
  exact h
lemma productCharacter_apply {q r n:ℕ} (χ:DirichletCharacter ℂ q)
    (ψ:DirichletCharacter ℂ r):productCharacter χ ψ (n:ZMod (q*r))=
      χ (n:ZMod q)*ψ (n:ZMod r):=by
  by_cases hn:n.Coprime (q*r)
  · simp only [productCharacter,MulChar.mul_apply,changeLevel_natCast _ _ hn]
  · rw [MulChar.map_nonunit _ (by rwa [𝓻                      ])]
    by_cases hq:n.Coprime q
    · have hr:¬n.Coprime r:=fun hr=>hn (hq.mul_right hr)
      rw [ψ.map_nonunit (by rwa [𝓻                      ]),mul_zero]
    · rw [χ.map_nonunit (by rwa [𝓻                      ]),zero_mul]
lemma productCharacter_quadratic {q r:ℕ} {χ:DirichletCharacter ℂ q}
    {ψ:DirichletCharacter ℂ r} (hχ:χ^2=1) (hψ:ψ^2=1):
    (productCharacter χ ψ)^2=1:=by
  simp [productCharacter,mul_pow,<-map_pow,hχ,hψ]
lemma productCharacter_ne_one_of_levels_ne {q r:ℕ} [NeZero q] [NeZero r]
    {χ:DirichletCharacter ℂ q} {ψ:DirichletCharacter ℂ r}
    (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (hψ2:ψ^2=1) (hqr:q≠r):
    productCharacter χ ψ≠1:=by
  intro h
  have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:=by rw [ <-map_pow,hψ2,map_one]
  have he :χ.changeLevel (dvd_mul_right q r)=ψ.changeLevel (dvd_mul_left r q):=by
    calc
      _ = (χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
          ψ.changeLevel (dvd_mul_left r q):=by rw [mul_assoc,<-pow_two,h2,mul_one]
      _=_:=by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
  have hc:=congrArg DirichletCharacter.conductor he
  rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
    hχ,hψ] at hc
  exact hqr hc
lemma productCharacter_toArithmeticFunction {q r:ℕ} (χ:DirichletCharacter ℂ q)
    (ψ:DirichletCharacter ℂ r):
    toArithmeticFunction (productCharacter χ ψ ·)=
      (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):=by
  ext n
  by_cases hn:n=0
  · simp [hn]
  · rw [𝓵                            ]
    simp [toArithmeticFunction,hn,productCharacter_apply]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma zeta_product_residue_lower {P:ℂ->ℂ} {a:ℕ->ℂ} {A B Q β ε:ℝ}
    (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re})
    (hB:0<=B) (hb:∀ s∈Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ <=B)
    (hA:0<=A) (hQ:2<=Q) (hQA:12*A<=Q) (hBQ:21*B<=A*Q^4)
    (hβ:3/4<=β) (hβ1:β<1) (hβε:60*(1-β)<=ε)
    (ha:∀ n,0<=a n) (ha1:1<=a 1) (haC:LSeries.abscissaOfAbsConv a<=1)
    (haP:∀ s:ℂ,1<s.re->LSeries a s=riemannZeta s*P s)
    (hvalue:(riemannZeta β*P β).re<=0) (hreal:(P 1).im=0):
    ((1-β)/(2*(2-β)))*Q^(-ε)<=(P 1).re:=by
  let H:=regularizedZetaProduct P
  have hR:P 1=((P 1).re:ℂ):=by apply 𝕾          <;>simp [hreal]
  obtain ⟨hf,hbound⟩:=regularizedZetaProduct_bound hP hB hb
  have he:H=ᶠ[𝓝 (2:ℂ)] fun s=>LSeries a s-((P 1).re:ℂ)/(s-1):=by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
    have hs1:s≠1:=by intro h;simp [h] at hs
    rw [show H s=regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq (by linarith) hs1,
       <-haP s hs,hR]
    simp only [𝓀                ]
  have hac:LSeries.abscissaOfAbsConv a<(2:ℝ):=haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
  obtain ⟨ha0,han⟩:=signedTaylorCoeff_regular_nonneg ha ha1 hac he
  have hz:1<2-β:=by linarith
  have hz0:0<2-β:=by linarith
  have hzr:2-β<(3/2:ℝ):=by linarith
  have hv:(∑' n:ℕ,signedTaylorCoeff H n*(2-β)^n)<=(P 1).re/((2-β)-1):=by
    rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
    have hβ0:0<β:=by linarith
    have hβne:(β:ℂ)≠1:=by intro h;have:=congrArg 𝓚          h;simp at this;linarith
    rw [show (2-(2-β):ℝ)=β by ring]
    change (regularizedZetaProduct P β).re<=_
    rw [regularizedZetaProduct_eq hβ0 hβne,𝓸             ,hR,
       <-𝒼                 ,<-𝓋                 ,<-𝓐                 ,𝓀                ]
    have hid:(P 1).re/(β-1)=-(P 1).re/((2-β)-1):=by
      rw [show β-1=-((2-β)-1) by ring,div_neg,neg_div]
    simp only [𝒼                 ,𝓀                ]
    rw [hid,neg_div,sub_neg_eq_add]
    exact add_le_of_nonpos_left hvalue
  have hn (n:ℕ): |signedTaylorCoeff H n| <=(A*Q^4)/(3/2)^n:=by
    apply (signedTaylorCoeff_norm_bound (by norm_num:(0:ℝ)<3/2) hf
      (fun s hs=>(hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
  have hr:=residue_polynomial_lower (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
    (by simpa [signedTaylorCoeff] using ha0) han hv
  convert hr using 1
  congr 2
  ring
lemma zeta_re_neg_near_one {β:ℝ} (hβ:99/100<=β) (hβ1:β<1):
    (riemannZeta β).re<0:=by
  have hβ0:0<β:=by linarith
  have hβne:(β:ℂ)≠1:=by intro h;have:=congrArg 𝓚          h;simp at this;linarith
  have hmem:(β:ℂ)∈Metric.closedBall 2 (7/4:ℝ):=by
    rw [Metric.mem_closedBall,dist_eq_norm,<-𝖀                   ,<-𝓋                 , 𝒩                ,𝒦               ,abs_of_neg (by linarith:β-2<0)]
    linarith
  have hb:=(𝒻                  (zetaRegular β)).trans (zetaRegular_norm_le_seventeen hmem)
  rw [zetaRegular_eq hβ0 hβne,𝓸             ,<-𝒼                 ,
     <-𝓋                 ,<-𝓐                 ,𝓀                ] at hb
  have hd:1/(β-1)<=-100:=(div_le_iff_of_neg (by linarith:β-1<0)).mpr (by linarith)
  linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma LSeries_zeta_complex_summable {s:ℂ} (hs:1<s.re):
    LSeriesSummable (𝒭                      :ArithmeticFunction ℂ) s:=by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  simp [hn]
lemma biquadraticCoefficients_summable {q r:ℕ} [NeZero q] [NeZero r]
    (χ:DirichletCharacter ℂ q) (ψ:DirichletCharacter ℂ r) {s:ℂ} (hs:1<s.re):
    LSeriesSummable (biquadraticCoefficients χ ψ) s:=by
  rw [biquadraticCoefficients,<-productCharacter_toArithmeticFunction]
  exact 𝒽                                     
    (𝒽                                     
      (𝒽                                      (LSeries_zeta_complex_summable hs) (LSeries_character_summable χ hs))
      (LSeries_character_summable ψ hs)) (LSeries_character_summable (productCharacter χ ψ) hs)
lemma LSeries_biquadratic_eq {q r:ℕ} [NeZero q] [NeZero r]
    (χ:DirichletCharacter ℂ q) (ψ:DirichletCharacter ℂ r) {s:ℂ} (hs:1<s.re):
    LSeries (biquadraticCoefficients χ ψ) s=
      riemannZeta s*(χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s):=by
  have hz:=LSeries_zeta_complex_summable hs
  have hχ:=LSeries_character_summable χ hs
  have hψ:=LSeries_character_summable ψ hs
  have hp:=LSeries_character_summable (productCharacter χ ψ) hs
  rw [biquadraticCoefficients,<-productCharacter_toArithmeticFunction, 𝓭                               (𝒽                                      (𝒽                                      hz hχ) hψ) hp, 𝓭                               (𝒽                                      hz hχ) hψ, 𝓭                               hz hχ,LSeries_zeta_complex_eq hs,
    LSeries_character_eq χ hs,LSeries_character_eq ψ hs,
    LSeries_character_eq (productCharacter χ ψ) hs]
  ring
lemma quadratic_residue_lower_of_no_root {q:ℕ} [NeZero q]
    {χ:DirichletCharacter ℂ q} (hχ:χ≠1) (hχ2:χ^2=1)
    {β ε:ℝ} (hβ:99/100<=β) (hβ1:β<1) (hβε:60*(1-β)<=ε)
    (hq:(4032:ℝ)<=q+1) (hz:∀ x∈Set.Icc β 1,χ.LFunction x≠0):
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)<= ‖χ.LFunction 1‖ :=by
  have hQ:(2:ℝ)<=q+1:=by linarith
  have hpow:(q:ℝ)+1<=((q:ℝ)+1)^4:=le_self_pow₀ (by linarith) (by norm_num)
  have hv:(riemannZeta β*χ.LFunction β).re<=0:=by
    rw [𝓹             ,quadratic_LFunction_im hχ hχ2 (by linarith),mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ hβ1).le
      (quadratic_LFunction_re_pos_of_no_root hχ hχ2 (by linarith) hβ1.le hz).le
  apply le_trans _ (𝒻                  _)
  apply zeta_product_residue_lower (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn (by positivity)
    (fun s hs=>LFunction_norm_polynomial hχ hs) (by norm_num) hQ
    (by norm_num;exact hq) (by nlinarith) (by linarith) hβ1 hβε
    (DirichletCharacter.zetaMul_nonneg hχ2)
    (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs=>χ.LSeriesSummable_zetaMul hs))
    (fun s hs=>LSeries_zetaMul_eq χ hs) hv
    (by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one)
lemma biquadratic_norm_bound {q r:ℕ} [NeZero q] [NeZero r]
    {χ:DirichletCharacter ℂ q} {ψ:DirichletCharacter ℂ r}
    (hχ:χ≠1) (hψ:ψ≠1) (hp:productCharacter χ ψ≠1)
    {s:ℂ} (hs:s∈Metric.closedBall 2 (7/4:ℝ)):
    ‖χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s‖ <=
      16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:=by
  have hq0:(0:ℝ)<=q:=𝒨               q
  have hr0:(0:ℝ)<=r:=𝒨               r
  have hp':=LFunction_norm_polynomial hp hs
  simp only [𝓂           ] at hp'
  calc
    _ ≤(16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):=by
      simp only [norm_mul]
      gcongr
      · exact LFunction_norm_polynomial hχ hs
      · exact LFunction_norm_polynomial hψ hs
    _<=_:=by nlinarith [mul_nonneg hq0 hr0]
lemma biquadratic_residue_lower_of_root {q r:ℕ} [NeZero q] [NeZero r]
    {χ:DirichletCharacter ℂ q} {ψ:DirichletCharacter ℂ r}
    (hχ:χ≠1) (hχ2:χ^2=1) (hψ:ψ≠1) (hψ2:ψ^2=1)
    (hp:productCharacter ψ χ≠1) {β ε:ℝ}
    (hβ:3/4<=β) (hβ1:β<1) (hβε:60*(1-β)<=ε)
    (hq:(12*(21*16^3*((r:ℝ)+1)^2))<=q+1) (hq1:(2:ℝ)<=q+1)
    (hz:ψ.LFunction β=0):
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)<=
      ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖ :=by
  let P:=fun s=>ψ.LFunction s*χ.LFunction s*(productCharacter ψ χ).LFunction s
  have hd:Differentiable ℂ P:=
    ((DirichletCharacter.differentiable_LFunction hψ).mul
      (DirichletCharacter.differentiable_LFunction hχ)).mul
      (DirichletCharacter.differentiable_LFunction hp)
  have hpow:((q:ℝ)+1)^2<=((q:ℝ)+1)^4:=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hb:∀ s∈Metric.closedBall (2:ℂ) (7/4:ℝ),
      ‖P s‖ <=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:=fun s hs=>biquadratic_norm_bound hψ hχ hp hs
  have hiψ:(ψ.LFunction 1).im=0:=by simpa using quadratic_LFunction_im hψ hψ2 (x:=1) zero_lt_one
  have hiχ:(χ.LFunction 1).im=0:=by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one
  have hip:((productCharacter ψ χ).LFunction 1).im=0:=by
    simpa using quadratic_LFunction_im hp (productCharacter_quadratic hψ2 hχ2) (x:=1) zero_lt_one
  have hreal:(P 1).im=0:=by simp [P,𝓲             ,hiψ,hiχ,hip]
  have hR:=zeta_product_residue_lower (P:=P) (a:=biquadraticCoefficients ψ χ)
    (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
    hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
    (by nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity:(0:ℝ)<=21*16^3*((r:ℝ)+1)^2)])
    hβ hβ1 hβε (biquadraticCoefficients_nonneg hψ2 hχ2)
    (by simp only [(biquadraticCoefficients_multiplicative ψ χ).map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs=>biquadraticCoefficients_summable ψ χ hs))
    (fun s hs=>LSeries_biquadratic_eq ψ χ hs) (by simp [P,hz]) hreal
  have:=hR.trans (𝒻                  (P 1))
  simpa only [P,norm_mul] using this
lemma quadratic_siegel_eventual {ε:ℝ} (hε:0<ε) (hε1:ε<=1):
    ∃ c Q₀:ℝ,0<c∧∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
      χ.IsPrimitive->χ≠1->χ^2=1->Q₀<=(q:ℝ)+1->c*((q:ℝ)+1)^(-ε)<= ‖χ.LFunction 1‖ :=by
  classical
  let β₀:ℝ:=1-ε/240
  have hβ₀:99/100<=β₀:=by dsimp [β₀];linarith
  have hβ₀1:β₀<1:=by dsimp [β₀];linarith
  by_cases hex:∃ r:ℕ,∃ ψ:DirichletCharacter ℂ (r+1),
      ψ.IsPrimitive∧ψ≠1∧ψ^2=1∧∃ β∈Set.Icc β₀ 1,ψ.LFunction β=0
  · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩:=hex
    have hβ1:β<1:=lt_of_le_of_ne hβI.2 (by
      intro he
      apply DirichletCharacter.LFunction_apply_one_ne_zero hψ
      simpa [he] using hzero)
    have hβ:99/100<=β:=hβ₀.trans hβI.1
    have hβε:60*(1-β)<=ε/2:=by dsimp [β₀] at hβI;linarith [hβI.1]
    obtain ⟨K,hK,hgrowth⟩:=LFunction_norm_small_power (by linarith:0<ε/4)
      (by linarith:ε/4<=1/2)
    let D:ℝ:=3*((r:ℝ)+3)
    let U:ℝ:= ‖ψ.LFunction 1‖*K*D^(ε/2)
    have hD:0<D:=by dsimp [D];positivity
    have hU:0<U:=by
      exact mul_pos (mul_pos (norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hψ)) hK)
        (𝓜                    hD _)
    let c:ℝ:=(1-β)/(2*(2-β))/U
    have hc:0<c:=div_pos (div_pos (by linarith) (by linarith)) hU
    refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
    intro q _ χ hχprim hχ hχ2 hq
    have hq1:(2:ℝ)<=q+1:=by have:=(le_max_right _ _).trans hq;have:(0:ℝ)<=r:=𝒨               r;linarith
    have hqr:r+1≠q:=by
      have hr:=(le_max_right _ _).trans hq
      intro he
      rw [ <-he] at hr
      push_cast at hr
      linarith
    have hp:productCharacter ψ χ≠1:=
      productCharacter_ne_one_of_levels_ne hψprim hχprim hχ2 hqr
    have hl:=biquadratic_residue_lower_of_root hχ hχ2 hψ hψ2 hp
      (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
    have hb:=hgrowth ((r+1)*q) (productCharacter ψ χ) hp 1 (by simp;linarith)
    have hQ0:0<(q:ℝ)+1:=by positivity
    have he:2*(ε/4)=ε/2:=by ring
    rw [he] at hb
    have hbase:(((r+1)*q:ℕ):ℝ)+2<=((r:ℝ)+3)*((q:ℝ)+1):=by push_cast;nlinarith [𝒨               (α:=ℝ) q,𝒨               (α:=ℝ) r]
    have hb': ‖(productCharacter ψ χ).LFunction 1‖ <=K*D^(ε/2)*((q:ℝ)+1)^(ε/2):=by
      apply hb.trans
      simp only [norm_one]
      calc
        K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2)<=K*(D*((q:ℝ)+1))^(ε/2):=by
          apply mul_le_mul_of_nonneg_left _ hK.le
          apply 𝓫                 (by positivity) _ (by linarith)
          dsimp [D]
          nlinarith
        _=_:=by rw [𝓦             hD.le hQ0.le];ring
    have hupper: ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖ <=
        U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖ :=by
      calc
        _<= ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)):=by gcongr
        _=_:=by dsimp [U];ring
    have hlow:=hl.trans hupper
    have hQp:0<((q:ℝ)+1)^(ε/2):=𝓜                    hQ0 _
    have hexp:((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):=by
      rw [ <-𝓙             hQ0];congr 1;ring
    have hfinal:U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2))<=
        U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by
      calc
        U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2))=
            ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):=by
          rw [mul_assoc c,hexp]
          dsimp [c]
          field_simp
        _<=U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
    exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
  · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
    intro q hq χ hχprim hχ hχ2 hqbig
    apply quadratic_residue_lower_of_no_root hχ hχ2 hβ₀ hβ₀1
      (by dsimp [β₀];linarith) hqbig
    intro x hx hz
    apply hex
    cases q with
    | zero=>exact (NeZero.ne 0 rfl).elim
    | succ q=>exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma finite_positive_lower {ι:Type*} (S:Finset ι) (f:ι->ℝ)
    (hf:∀ i∈S,0<f i):∃ c:ℝ,0<c∧∀ i∈S,c<=f i:=by
  classical
  induction S using Finset.induction_on with
  | empty=>exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S ha ih=>
    obtain ⟨c,hc,hcb⟩:=ih (fun i hi=>hf i (𝕷                        hi))
    refine ⟨min c (f a),lt_min hc (hf a (Finset.mem_insert_self _ _)),?_⟩
    intro i hi
    rcases 𝔟.mp                 hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcb i hi)
lemma LFunction_one_finite_lower (N:ℕ):
    ∃ c:ℝ,0<c∧∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
      q<=N->χ≠1->c<= ‖χ.LFunction 1‖ :=by
  classical
  induction N with
  | zero=>exact ⟨1,zero_lt_one,fun q _ χ hq _=>(NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
  | succ N ih=>
    obtain ⟨c,hc,hcb⟩:=ih
    obtain ⟨d,hd,hdb⟩:=finite_positive_lower
      ((Finset.univ:Finset (DirichletCharacter ℂ (N+1))).filter (·≠1))
      (fun χ=> ‖χ.LFunction 1‖) (fun χ hχ=>
        norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero (𝒠.mp                 hχ).2))
    refine ⟨min c d,lt_min hc hd,?_⟩
    intro q _ χ hq hχ
    rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
    · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
    · exact (min_le_left _ _).trans (hcb q χ hq hχ)
theorem quadratic_siegel {ε:ℝ} (hε:0<ε) (hε1:ε<=1):
    ∃ c:ℝ,0<c∧∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
      χ.IsPrimitive->χ≠1->χ^2=1->c*((q:ℝ)+1)^(-ε)<= ‖χ.LFunction 1‖ :=by
  obtain ⟨c,Q₀,hc,hcb⟩:=quadratic_siegel_eventual hε hε1
  obtain ⟨d,hd,hdb⟩:=LFunction_one_finite_lower ⌈Q₀⌉₊
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro q _ χ hχp hχ hχ2
  by_cases hq:Q₀<=(q:ℝ)+1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (𝓁                (by positivity) _)).trans
      (hcb q χ hχp hχ hχ2 hq)
  · have hqn:q<=⌈Q₀⌉₊:=by
      have:=𝔌           Q₀
      have:(q:ℝ)<=(⌈Q₀⌉₊:ℝ):=by linarith
      exact_mod_cast this
    have hp:((q:ℝ)+1)^(-ε)<=1:=Real.rpow_le_one_of_one_le_of_nonpos (by have:=𝒨               (α:=ℝ) q;linarith) (by linarith)
    exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
      ((min_le_right _ _).trans (hdb q χ hqn hχ))
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
lemma periodic_sum_norm_le_mul {f:ℕ->ℂ} {q:ℕ} {D:ℝ} (hq:0<q) (hD:0<=D)
    (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
    (hb:∀ n,‖f n‖ <=D) (N:ℕ): ‖∑ n∈range N,f n‖ <=q*D:=by
  induction N using 𝕁                       with
  | h N ih=>
    by_cases hN:N<q
    · calc
        _<=∑ n∈range N,‖f n‖ :=norm_sum_le _ _
        _<=∑ _n∈range N,D:=sum_le_sum (fun n _=>hb n)
        _=N*D:=by simp
        _<=q*D:=mul_le_mul_of_nonneg_right (by exact_mod_cast hN.le) hD
    · have he:q+(N-q)=N:=Ă                 (not_lt.mp hN)
      rw [ <-he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (Ĳ          (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
noncomputable def characterMean {q:ℕ} (χ:DirichletCharacter ℂ q):ℂ:=
  (∑ n∈range q,χ (n:ZMod q))/(q:ℂ)
lemma characterMean_norm_le {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q):
    ‖characterMean χ‖ <=1:=by
  rw [characterMean,norm_div,𝕉                   ]
  apply (div_le_one (by exact_mod_cast NeZero.pos q:(0:ℝ)<q)).mpr
  calc
    _<=∑ n∈range q,‖χ (n:ZMod q)‖ :=norm_sum_le _ _
    _<=∑ _n∈range q,(1:ℝ):=sum_le_sum (fun n _=>χ.norm_le_one _)
    _=q:=by simp
lemma characterMean_eq_zero {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q} (hχ:χ≠1):
    characterMean χ=0:=by simp [characterMean,char_sum_range_zero hχ]
lemma discrepancy_characterMean_bound {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {t:ℝ} (ht:1<=t):
    ‖seriesDiscrepancy (positiveCoefficients (fun n=>χ (n:ZMod q))) (characterMean χ) t‖ <=2*q+3:=by
  let c:=characterMean χ
  have hc: ‖c‖ <=1:=characterMean_norm_le χ
  have hb (n:ℕ): ‖χ (n:ZMod q)-c‖ <=2:=(norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n:ZMod q)])
  have hz:∑ n∈range q,(χ (n:ZMod q)-c)=0:=by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    dsimp [c,characterMean]
    have hq:(q:ℂ)≠0:=by exact_mod_cast NeZero.ne q
    field_simp
    ring
  have hr:=periodic_sum_norm_le_mul (NeZero.pos q) (by norm_num:(0:ℝ)<=2)
    (f:=fun n=>χ (n:ZMod q)-c) (by intro n;simp) hz hb (⌊t⌋₊+1)
  have he:∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)=
      χ (0:ZMod q)-c+∑ n∈Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):=by
    rw [𝕹                         ,<-𝔋                                     (𝓠           ⌊t⌋₊)]
    simp
    ring
  have ht0:0<=t:=by linarith
  have hfloor: ‖(⌊t⌋₊:ℂ)-(t:ℂ)‖ <=1:=by
    rw [ <-𝒳                     ,<-𝓋                 ,𝒩                ,𝒦               ,
      abs_of_nonpos (sub_nonpos.mpr (𝓰            ht0))]
    have:=𝓒                    t
    linarith
  have heq:seriesDiscrepancy (positiveCoefficients (fun n=>χ (n:ZMod q))) c t=
      (∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):=by
    rw [he]
    simp only [seriesDiscrepancy,sum_positiveCoefficients,sum_sub_distrib,sum_const,𝕧           , 𝕡                 ,nsmul_eq_mul]
    ring
  rw [heq]
  calc
    _ ≤ ‖∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤(q:ℝ)*2+2+1:=by
      gcongr
      · simpa using hb 0
      · rw [norm_mul];exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
    _=_:=by ring
lemma LFunction_regularSeries_characterMean {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1<s.re):
    χ.LFunction s=regularSeries (positiveCoefficients (fun n=>χ (n:ZMod q))) (characterMean χ) s+
      characterMean χ/(s-1):=by
  rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n=>χ.norm_le_one _))
    (by positivity:(0:ℝ)<=2*q+3) (fun t ht=>discrepancy_characterMean_bound χ ht.le) hs,
    sub_add_cancel,LSeries_positiveCoefficients,<-χ.LFunction_eq_LSeries hs]
lemma LFunction_deriv_norm_small_power {ε:ℝ} (hε:0<ε) (hε1:ε<=1/2):
    ∃ K:ℝ,0<K∧∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ≠1->
      ∀ s:ℂ,1-ε/2<=s.re-> ‖deriv χ.LFunction s‖ <=K*((q+2)*(‖s‖+2))^(2*ε):=by
  obtain ⟨K,hK,h⟩:=regularSeries_deriv_norm_small_power hε hε1
  refine ⟨K,hK,?_⟩
  intro q _ χ hχ s hs
  have he:regularSeries (positiveCoefficients (fun n=>χ (n:ZMod q))) 0=ᶠ[𝓝 s] χ.LFunction:=by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith:0<s.re))] with z hz
    exact regularSeries_character_eq hχ hz
  rw [ <-he.deriv_eq]
  have hb:=h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n=>χ.norm_le_one _))
    (by simp) (by positivity) (fun t _=>discrepancy_character_bound hχ t) s hs
  convert hb using 1
  congr 3
  ring
noncomputable def characterRegular {q:ℕ} (χ:DirichletCharacter ℂ q):ℂ->ℂ:=
  regularSeries (positiveCoefficients (fun n=>χ (n:ZMod q))) (characterMean χ)
lemma character_line_bounds {ε:ℝ} (hε:0<ε) (hε1:ε<=1/2):
    ∃ K :ℝ,1<=K∧∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q) (t:ℝ),
      (∀ s:ℂ,1<=s.re-> ‖s‖+2<=4*(|t|+2)->
        ‖characterRegular χ s‖ <=K*((q+2)*(|t|+2))^(2*ε))∧
      (χ≠1->∀ s:ℂ,1<=s.re-> ‖s‖+2<=4*(|t|+2)->
        ‖deriv χ.LFunction s‖ <=K*((q+2)*(|t|+2))^(2*ε)):=by
  obtain ⟨K₀,hK₀,h₀⟩:=regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩:=LFunction_deriv_norm_small_power hε hε1
  let K:=1+K₀*8^(2*ε)+K₁*4^(2*ε)
  have hp₀:0<=K₀*8^(2*ε):=by positivity
  have hp₁:0<=K₁*4^(2*ε):=by positivity
  have hK:1<=K:=by dsimp [K];linarith
  refine ⟨K,hK,?_⟩
  intro q _ χ t
  have hq:(0:ℝ)<=q:=𝒨               q
  have ht:0<= |t| :=abs_nonneg t
  have hp:0<=((q:ℝ)+2)*(|t|+2):=by positivity
  have he:0<=2*ε:=by positivity
  constructor
  · intro s hs hn
    have hb:=h₀ _ (characterMean χ) (2*q+3) (positiveCoefficients_zero _)
      (positiveCoefficients_norm_le (fun n=>χ.norm_le_one _)) (characterMean_norm_le χ)
      (by positivity) (fun t ht=>discrepancy_characterMean_bound χ ht) s (by linarith)
    change ‖characterRegular χ s‖ <=_ at hb
    have hb':(2*q+3+1)*(‖s‖+2)<=8*(((q:ℝ)+2)*(|t|+2)):=by
      nlinarith [mul_nonneg (show (0:ℝ)<=2*q+4 by positivity) (sub_nonneg.mpr hn)]
    calc
      _<=K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):=hb
      _ ≤K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε):=
        mul_le_mul_of_nonneg_left (𝓫                 (by positivity) hb' he) hK₀.le
      _=(K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):=by rw [𝓦             (by norm_num) hp];ring
      _<=_:=by gcongr;dsimp [K];linarith
  · intro hχ s hs hn
    have hb:=h₁ q χ hχ s (by linarith)
    have hb':(q+2)*(‖s‖+2)<=4*(((q:ℝ)+2)*(|t|+2)):=by
      nlinarith [mul_nonneg (show (0:ℝ)<=q+2 by positivity) (sub_nonneg.mpr hn)]
    calc
      _<=K₁*((q+2)*(‖s‖+2))^(2*ε):=hb
      _ ≤K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε):=
        mul_le_mul_of_nonneg_left (𝓫                 (by positivity) hb' he) hK₁.le
      _=(K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):=by rw [𝓦             (by norm_num) hp];ring
      _<=_:=by gcongr;dsimp [K];linarith
lemma line_growth_lipschitz {f:ℂ->ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
    (hb:∀ s:ℂ,1<=s.re-> ‖s‖+2<=4*(|t|+2)-> ‖deriv f s‖ <=D)
    {z w:ℂ} (hz:1<=z.re) (hw:1<=w.re)
    (hzn: ‖z‖+2<=4*(|t|+2)) (hwn: ‖w‖+2<=4*(|t|+2)):
    ‖f z-f w‖ <=D*‖z-w‖ :=by
  let S:={s:ℂ | 1<=s.re}∩Metric.closedBall 0 (4*(|t|+2)-2)
  have hS:Convex ℝ S:=(convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _=>hf z) ?_ hS
      ⟨hw,by simp [Metric.mem_closedBall,dist_zero_right];linarith⟩
      ⟨hz,by simp [Metric.mem_closedBall,dist_zero_right];linarith⟩
  intro s hs
  exact hb s hs.1 (by have:=hs.2;simp only [Metric.mem_closedBall,dist_zero_right] at this;linarith)
end
lemma three_four_one_lower {a D E:ℝ} (ha:0<=a) (hD:1<=D) (hE:1<=E)
    (h:∀ δ:ℝ,0<δ->δ<=1->1<=(2*D/δ)^3*(a+D*δ)^4*E):
    1/(256*D^6*E)<=a:=by
  have hD0:0<D:=by linarith
  have hE0:0<E:=by linarith
  let δ:=1/(256*D^7*E)
  have hδ:0<δ:=by dsimp [δ];positivity
  have hδ1:δ<=1:=by
    have hp:(1:ℝ)<=D^7:=one_le_pow₀ hD
    have hp':(1:ℝ)<=D^7*E:=one_le_mul_of_one_le_of_one_le hp hE
    dsimp [δ]
    apply (div_le_one (by positivity)).mpr
    linarith
  have he:1/(256*D^6*E)=D*δ:=by dsimp [δ];field_simp
  rw [he]
  by_contra! han
  have hb:a+D*δ<=2*D*δ:=by linarith
  have hh:=h δ hδ hδ1
  have hu:(2*D/δ)^3*(a+D*δ)^4*E<=(2*D/δ)^3*(2*D*δ)^4*E:=by gcongr
  have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:=by dsimp [δ];field_simp;norm_num
  rw [hv] at hu
  linarith
open Complex Filter Topology Finset
lemma line_sample_norm {δ t u:ℝ} (hδ:0<=δ) (hδ1:δ<=1) (hu: |u| <=2*|t|):
    ‖(1:ℂ)+δ+I*u‖+2<=4*(|t|+2):=by
  have h:=𝕙                                 ((1:ℂ)+δ+I*u)
  simp only [𝔚             ,Ā             ,𝓀                ,𝓹             ,𝔆           , 𝔇           ,𝓢                ,mul_zero,zero_mul,sub_self,add_zero,𝔃             , 𝕫             ,𝓲             ,one_mul,zero_add] at h
  rw [abs_of_nonneg (by linarith:(0:ℝ)<=1+δ)] at h
  linarith [abs_nonneg t]
lemma LFunction_norm_le_regular_add_pole {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1<s.re):
    ‖χ.LFunction s‖ <= ‖characterRegular χ s‖+1/‖s-1‖ :=by
  rw [LFunction_regularSeries_characterMean χ hs]
  apply (norm_add_le _ _).trans
  dsimp [characterRegular]
  apply add_le_add le_rfl
  rw [norm_div]
  exact div_le_div_of_nonneg_right (characterMean_norm_le χ) (norm_nonneg _)
lemma characterRegular_eq_nonprincipal {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ≠1) {s:ℂ} (hs:0<s.re):characterRegular χ s=χ.LFunction s:=by
  rw [characterRegular,characterMean_eq_zero hχ,regularSeries_character_eq hχ hs]
lemma nonprincipal_line_lower_aux {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ≠1) {t c K P:ℝ} (hc:0<c) (_hc1:c<=1) (hK:1<=K) (hP:1<=P)
    (hr:∀ ψ:DirichletCharacter ℂ q,∀ s:ℂ,1<=s.re-> ‖s‖+2<=4*(|t|+2)->
      ‖characterRegular ψ s‖ <=K*P)
    (hd:∀ s:ℂ,1<=s.re-> ‖s‖+2<=4*(|t|+2)-> ‖deriv χ.LFunction s‖ <=K*P)
    (hsi:χ^2=1->c/P<= ‖χ.LFunction 1‖):
    min (c/2) (1/(256*K^6*(K+K/c)))/P^8<= ‖χ.LFunction (1+I*t)‖ :=by
  have hK0:0<K:=by linarith
  have hP0:0<P:=by linarith
  have hhc:0<K+K/c:=by positivity
  have hKP:1<=K*P:=one_le_mul_of_one_le_of_one_le hK hP
  have hn0: ‖(1:ℂ)+I*t‖+2<=4*(|t|+2):=by
    simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
  have hn1: ‖(1:ℂ)‖+2<=4*(|t|+2):=by norm_num;linarith [abs_nonneg t]
  by_cases hsmall:χ^2=1∧ |t| <=c/(2*K*P^2)
  · have hdiff:=line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
    have hnorm: ‖(1:ℂ)-(1+I*t)‖=|t| :=by
      rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul, 𝒩                ,𝒦               ]
    rw [hnorm] at hdiff
    have hdiff': ‖χ.LFunction 1-χ.LFunction (1+I*t)‖ <=c/(2*P):=by
      calc
        _<=K*P*|t| :=hdiff
        _<=K*P*(c/(2*K*P^2)):=mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _=_:=by field_simp
    have hval:c/(2*P)<= ‖χ.LFunction (1+I*t)‖ :=by
      have htri:=norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
      rw [sub_add_cancel] at htri
      have he:c/P=2*(c/(2*P)):=by ring
      have hsi':=hsi hsmall.1
      rw [he] at hsi'
      linarith
    have hP8:P<=P^8:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)<=8 by norm_num)
    calc
      _<=(c/2)/P^8:=div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _<=(c/2)/P:=div_le_div_of_nonneg_left (by positivity) hP0 hP8
      _=c/(2*P):=by ring
      _<=_:=hval
  · have hLo:1/(256*(K*P)^6*((K+K/c)*P^2))<= ‖χ.LFunction (1+I*t)‖ :=by
      apply three_four_one_lower (norm_nonneg _) hKP
        (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
      intro δ hδ hδ1
      have hrδ:((1:ℂ)+δ+I*t).re=1+δ:=by simp
      have hrδ2:((1:ℂ)+δ+2*I*t).re=1+δ:=by simp
      have hnδ:=line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
      have hnδ2: ‖(1:ℂ)+δ+2*I*t‖+2<=4*(|t|+2):=by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast;ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul];norm_num)
      have hL0: ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖ <=2*(K*P)/δ:=by
        have hn: ‖(1:ℂ)+δ‖+2<=4*(|t|+2):=by
          simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
        have hreg:=hr (1:DirichletCharacter ℂ q) (1+δ) (by simp;linarith) hn
        have hp:=LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ q)
          (s:=1+δ) (by simp;linarith)
        have hden: ‖(1:ℂ)+δ-1‖=δ:=by simp [𝒩                ,𝒦               ,abs_of_pos hδ]
        rw [hden] at hp
        change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ q) (1+δ)‖ <=_
        apply (hp.trans (add_le_add hreg le_rfl)).trans
        apply (le_div_iff₀ hδ).mpr
        have hd:(K*P)*δ<=K*P:=mul_le_of_le_one_right (by positivity) hδ1
        field_simp
        nlinarith
      have hLχ: ‖χ.LFunction (1+δ+I*t)‖ <= ‖χ.LFunction (1+I*t)‖+(K*P)*δ:=by
        have hl:=line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
          (z:=1+δ+I*t) (w:=1+I*t) (by simp;linarith) (by simp) hnδ hn0
        have hden: ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by
          rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,𝒩                ,𝒦               ,abs_of_pos hδ]
        rw [hden] at hl
        have ht:=norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
        rw [sub_add_cancel] at ht
        linarith
      have hL2: ‖(χ^2).LFunction (1+δ+2*I*t)‖ <=(K+K/c)*P^2:=by
        by_cases hχ2:χ^2=1
        · have ht:c/(2*K*P^2)< |t| :=lt_of_not_ge (fun ht=>hsmall ⟨hχ2,ht⟩)
          have ht0:0< |t| :=(by positivity:0<c/(2*K*P^2)).trans ht
          have hp:=LFunction_norm_le_regular_add_pole (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2];linarith)
          have hn:2*|t| <= ‖(1:ℂ)+δ+2*I*t-1‖ :=by
            have h:=𝓓                      ((1:ℂ)+δ+2*I*t-1)
            simpa [abs_mul] using h
          have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖ <=K*P^2/c:=by
            apply (div_le_div_of_nonneg_left zero_le_one (by positivity:0<2*|t|) hn).trans
            apply (div_le_iff₀ (by positivity:0<2*|t|)).mpr
            have ht':=(div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
            rw [div_mul_eq_mul_div]
            apply (le_div_iff₀ hc).mpr
            nlinarith
          have hreg:=hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2];linarith) hnδ2
          have hP2:P<=P^2:=by nlinarith
          have h:=hp.trans (add_le_add hreg hfrac)
          apply h.trans
          calc
            K*P+K*P^2/c<=K*P^2+K*P^2/c:=add_le_add (mul_le_mul_of_nonneg_left hP2 hK0.le) le_rfl
            _=_:=by ring
        · have hreg:=hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2];linarith) hnδ2
          rw [characterRegular_eq_nonprincipal hχ2 (by rw [hrδ2];linarith)] at hreg
          have hP2:P<=P^2:=by nlinarith
          exact hreg.trans (by nlinarith [mul_le_mul_of_nonneg_left hP2 hK0.le,div_pos hK0 hc])
      have hprod:=χ.norm_LFunction_product_ge_one hδ t
      simp only [norm_mul,norm_pow] at hprod
      exact hprod.trans (by gcongr)
    calc
      _<=(1/(256*K^6*(K+K/c)))/P^8:=div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _=1/(256*(K*P)^6*((K+K/c)*P^2)):=by field_simp
      _<=_:=hLo
lemma nonprincipal_line_lower {ε:ℝ} (hε:0<ε) (hε1:ε<=1):
    ∃ c :ℝ,0<c∧∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
      χ.IsPrimitive->χ≠1->∀ t:ℝ,
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)<= ‖χ.LFunction (1+I*t)‖ :=by
  obtain ⟨K,hK,hgrowth⟩:=character_line_bounds (by linarith:0<ε/16) (by linarith:ε/16<=1/2)
  obtain ⟨c₀,hc₀,hsiegel⟩:=quadratic_siegel (by linarith:0<ε/8) (by linarith:ε/8<=1)
  let c:=min c₀ 1
  have hc:0<c:=lt_min hc₀ zero_lt_one
  have hc1:c<=1:=min_le_right _ _
  let d:=min (c/2) (1/(256*K^6*(K+K/c)))
  have hK0:0<K:=by linarith
  have hd:0<d:=by dsimp [d];positivity
  refine ⟨d,hd,?_⟩
  intro q _ χ hχp hχ t
  let X:ℝ:=((q:ℝ)+2)*(|t|+2)
  let P:ℝ:=X^(ε/8)
  have hX:1<=X:=by dsimp [X];nlinarith [𝒨               (α:=ℝ) q,abs_nonneg t]
  have hX0:0<X:=by linarith
  have hP:1<=P:=𝓌                hX (by positivity)
  have he:2*(ε/16)=ε/8:=by ring
  have hsi:χ^2=1->c/P<= ‖χ.LFunction 1‖ :=by
    intro hχ2
    have hq:(q:ℝ)+1<=X:=by dsimp [X];nlinarith [𝒨               (α:=ℝ) q,abs_nonneg t]
    calc
      c/P=c*X^(-(ε/8)):=by rw [𝒹             hX0.le];rfl
      _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)):=by
        apply mul_le_mul (min_le_left _ _) (𝔰                           (by positivity) hq (by linarith))
          (𝓁                hX0.le _) hc₀.le
      _<=_:=hsiegel q χ hχp hχ hχ2
  have hh:=nonprincipal_line_lower_aux hχ hc hc1 hK hP
    (fun ψ s hs hn=>by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
    (fun s hs hn=>by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
  have hP8:P^8=X^ε:=by
    dsimp [P]
    rw [ <-𝓴                     hX0.le]
    congr 1
    norm_num
  change d/P^8<=_ at hh
  rw [hP8] at hh
  change d*X^(-ε)<=_
  simpa only [𝒹             hX0.le,div_eq_mul_inv] using hh
lemma character_interior_lower {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {t K P δ:ℝ} (hK:1<=K) (hP:1<=P) (hδ:0<δ) (hδ1:δ<=1)
    (hr:∀ ψ:DirichletCharacter ℂ q,∀ s:ℂ,1<=s.re-> ‖s‖+2<=4*(|t|+2)->
      ‖characterRegular ψ s‖ <=K*P):
    δ/(2*K*P)<= ‖χ.LFunction (1+δ+I*t)‖ :=by
  have hKP:1<=K*P:=one_le_mul_of_one_le_of_one_le hK hP
  have hKP0:0<K*P:=by linarith
  have hb (ψ:DirichletCharacter ℂ q) (u:ℝ) (hu: |u| <=2*|t|):
      ‖ψ.LFunction (1+δ+I*u)‖ <=2*K*P/δ:=by
    have hp:=LFunction_norm_le_regular_add_pole ψ (s:=1+δ+I*u) (by simp;linarith)
    have hn:δ<= ‖(1:ℂ)+δ+I*u-1‖ :=by
      simpa using 𝒻                  ((1:ℂ)+δ+I*u-1)
    have hreg:=hr ψ (1+δ+I*u) (by simp;linarith) (line_sample_norm hδ.le hδ1 hu)
    have hfrac:=div_le_div_of_nonneg_left zero_le_one hδ hn
    apply (hp.trans (add_le_add hreg hfrac)).trans
    apply (le_div_iff₀ hδ).mpr
    have hd:=mul_le_of_le_one_right hKP0.le hδ1
    have he:(K*P+1/δ)*δ=K*P*δ+1:=by field_simp
    rw [he]
    nlinarith
  have h0: ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖ <=2*K*P/δ:=by
    simpa using hb (1:DirichletCharacter ℂ q) 0 (by simp)
  have h2: ‖(χ^2).LFunction (1+δ+2*I*t)‖ <=2*K*P/δ:=by
    simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast;ring] using hb (χ^2) (2*t) (by rw [abs_mul];norm_num)
  have hh:=χ.norm_LFunction_product_ge_one hδ t
  simp only [norm_mul,norm_pow] at hh
  have hu:1<=(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ):=hh.trans (by gcongr)
  have hp:(1:ℝ)^4<=((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4:=by convert hu using 1<;>first | rfl | ring
  have hv:=le_of_pow_le_pow_left₀ (by norm_num:(4:ℕ)≠0) (by positivity) hp
  apply (div_le_iff₀ (by positivity:0<2*K*P)).mpr
  have he:(2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ:=by ring
  rw [he] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).mp hv
lemma nonprincipal_strip_lower_aux {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ≠1) {t c K P δ:ℝ} (hc:0<c) (hK:1<=K) (hP:1<=P)
    (hδ:0<=δ) (hδ1:δ<=1)
    (hr:∀ ψ:DirichletCharacter ℂ q,∀ s:ℂ,1<=s.re-> ‖s‖+2<=4*(|t|+2)->
      ‖characterRegular ψ s‖ <=K*P)
    (hd:∀ s:ℂ,1<=s.re-> ‖s‖+2<=4*(|t|+2)-> ‖deriv χ.LFunction s‖ <=K*P)
    (hl:c/P<= ‖χ.LFunction (1+I*t)‖):
    (c/(4*K^2))/P^3<= ‖χ.LFunction (1+δ+I*t)‖ :=by
  have hK0:0<K:=by linarith
  have hP0:0<P:=by linarith
  by_cases hnear:δ<=c/(2*K*P^2)
  · have hn0: ‖(1:ℂ)+I*t‖+2<=4*(|t|+2):=by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ:=line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hdif:=line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp;linarith) hn0 hnδ
    have hnorm: ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,𝒩                ,𝒦               ,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb: ‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖ <=c/(2*P):=by
      apply hdif.trans
      calc
        K*P*δ<=K*P*(c/(2*K*P^2)):=mul_le_mul_of_nonneg_left hnear (by positivity)
        _=_:=by field_simp
    have htri:=norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva:c/(2*P)<= ‖χ.LFunction (1+δ+I*t)‖ :=by
      have he:c/P=2*(c/(2*P)):=by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3:P<=P^3:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)<=3 by norm_num)
    have hK2:1<=K^2:=one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)<=4*K^2 by positivity)]
  · have hδ0:0<δ:=(by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    apply le_trans ?_ (character_interior_lower χ hK hP hδ0 hδ1 hr)
    calc
      (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp;norm_num
      _<=δ/(2*K*P):=div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)
lemma nonprincipal_strip_lower {ε:ℝ} (hε:0<ε) (hε1:ε<=1):
    ∃ c :ℝ,0<c∧∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
      χ.IsPrimitive->χ≠1->∀ σ t:ℝ,1<=σ->σ<=2->
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)<= ‖χ.LFunction (σ+I*t)‖ :=by
  obtain ⟨K,hK,hg⟩:=character_line_bounds (by linarith:0<ε/6) (by linarith:ε/6<=1/2)
  obtain ⟨c,hc,hl⟩:=nonprincipal_line_lower (by linarith:0<ε/3) (by linarith:ε/3<=1)
  have hK0:0<K:=by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X:ℝ:=((q:ℝ)+2)*(|t|+2)
  let P:ℝ:=X^(ε/3)
  have hX:1<=X:=by dsimp [X];nlinarith [𝒨               (α:=ℝ) q,abs_nonneg t]
  have hX0:0<X:=by linarith
  have hP:1<=P:=𝓌                hX (by positivity)
  have he:2*(ε/6)=ε/3:=by ring
  have hl':c/P<= ‖χ.LFunction (1+I*t)‖ :=by
    have hh:=hl q χ hχp hχ t
    change c*X^(-(ε/3))<=_ at hh
    change c/X^(ε/3)<=_
    simpa only [𝒹             hX0.le,div_eq_mul_inv] using hh
  have hb:=nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn=>by simpa only [he] using (hg q ψ t).1 s hs hn)
    (fun s hs hn=>by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
  have hP3:P^3=X^ε:=by dsimp [P];rw [ <-𝓴                     hX0.le];congr 1;norm_num
  rw [hP3] at hb
  have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:=by push_cast;ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)<=_
  simpa only [𝒹             hX0.le,div_eq_mul_inv] using hb
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
lemma zetaRegular_bounds {ε:ℝ} (hε:0<ε) (hε1:ε<=1/2):
    ∃ K:ℝ,1<=K∧∀ s:ℂ,1-ε/2<=s.re->
      ‖zetaRegular s‖ <=K*(‖s‖+2)^(2*ε)∧
      ‖deriv zetaRegular s‖ <=K*(‖s‖+2)^(2*ε):=by
  obtain ⟨K₀,hK₀,h₀⟩:=regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩:=regularSeries_deriv_norm_small_power hε hε1
  let K:=1+(K₀+K₁)*2^(2*ε)
  have hK:1<=K:=by dsimp [K];linarith [show 0<(K₀+K₁)*2^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro s hs
  have hb₀:=h₀ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht=>discrepancy_constant_bound ht) s (by linarith)
  have hb₁:=h₁ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht=>discrepancy_constant_bound ht) s hs
  change ‖zetaRegular s‖ <=_ at hb₀
  change ‖deriv zetaRegular s‖ <=_ at hb₁
  norm_num only [one_add_one_eq_two] at hb₀ hb₁
  rw [𝓦             (by norm_num) (by positivity)] at hb₀ hb₁
  constructor
  · apply hb₀.trans
    have hc:K₀*2^(2*ε)<=K:=by dsimp [K];nlinarith [𝓜                    (by norm_num:(0:ℝ)<2) (2*ε)]
    calc
      _=(K₀*2^(2*ε))*(‖s‖+2)^(2*ε):=by ring
      _<=_:=mul_le_mul_of_nonneg_right hc (by positivity)
  · apply hb₁.trans
    have hc:K₁*2^(2*ε)<=K:=by dsimp [K];nlinarith [𝓜                    (by norm_num:(0:ℝ)<2) (2*ε)]
    calc
      _=(K₁*2^(2*ε))*(‖s‖+2)^(2*ε):=by ring
      _<=_:=mul_le_mul_of_nonneg_right hc (by positivity)
lemma zeta_deriv_eq_regular {s:ℂ} (hs:0<s.re) (hs1:s≠1):
    deriv riemannZeta s=deriv zetaRegular s-1/(s-1)^2:=by
  have he:riemannZeta=ᶠ[𝓝 s] fun z=>zetaRegular z+1/(z-1):=by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
      eventually_ne_nhds hs1] with z hz hz1
    rw [zetaRegular_eq hz hz1,sub_add_cancel]
  rw [he.deriv_eq]
  have hd:=(hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
  have hh:=(zetaRegular_differentiableAt hs).hasDerivAt.add hd
  simpa only [Pi.add_def,Pi.div_def,id_eq,zero_mul,one_mul,zero_sub,neg_div,sub_eq_add_neg,zero_add] using hh.deriv
lemma horizontal_growth_lipschitz {f:ℂ->ℂ} {t D:ℝ}
    (hf:∀ s:ℂ,1<=s.re->s.im=t->DifferentiableAt ℂ f s)
    (hb:∀ s:ℂ,1<=s.re->s.im=t-> ‖s‖+2<=4*(|t|+2)-> ‖deriv f s‖ <=D)
    {z w:ℂ} (hz:1<=z.re) (hw:1<=w.re) (hzt:z.im=t) (hwt:w.im=t)
    (hzn: ‖z‖+2<=4*(|t|+2)) (hwn: ‖w‖+2<=4*(|t|+2)):
    ‖f z-f w‖ <=D*‖z-w‖ :=by
  let S:=({s:ℂ | 1<=s.re}∩{s:ℂ | s.im=t})∩Metric.closedBall 0 (4*(|t|+2)-2)
  have hi:Convex ℝ {s:ℂ | s.im=t}:=convex_hyperplane (.mk 𝔃              ņ              ) t
  have hS:Convex ℝ S:=((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz=>hf z hz.1.1 hz.1.2) ?_ hS
    ⟨⟨hw,hwt⟩,by simp [Metric.mem_closedBall,dist_zero_right];linarith⟩
    ⟨⟨hz,hzt⟩,by simp [Metric.mem_closedBall,dist_zero_right];linarith⟩
  intro s hs
  exact hb s hs.1.1 hs.1.2 (by have:=hs.2;simp only [Metric.mem_closedBall,dist_zero_right] at this;linarith)
lemma zeta_high_line_bounds {ε:ℝ} (hε:0<ε) (hε1:ε<=1/2):
    ∃ K :ℝ,1<=K∧∀ t:ℝ,1<= |t| ->
      (∀ ψ:DirichletCharacter ℂ 1,∀ s:ℂ,1<=s.re-> ‖s‖+2<=4*(|t|+2)->
        ‖characterRegular ψ s‖ <=K*(|t|+2)^(2*ε))∧
      (∀ s:ℂ,1<=s.re->s.im=t-> ‖s‖+2<=4*(|t|+2)->
        ‖deriv riemannZeta s‖ <=K*(|t|+2)^(2*ε)):=by
  obtain ⟨K₀,hK₀,h₀⟩:=character_line_bounds hε hε1
  obtain ⟨K₁,hK₁,h₁⟩:=zetaRegular_bounds hε hε1
  let K:=K₀*3^(2*ε)+K₁*4^(2*ε)+1
  have hK₀':0<K₀:=by linarith
  have hK₁':0<K₁:=by linarith
  have hK:1<=K:=by dsimp [K];linarith [show 0<K₀*3^(2*ε) by positivity,show 0<K₁*4^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro t ht
  have hP:1<=(|t|+2)^(2*ε):=𝓌                (by linarith [abs_nonneg t]) (by positivity)
  constructor
  · intro ψ s hs hn
    have hb:=(h₀ 1 ψ t).1 s hs hn
    norm_num only [𝓧           ,show (1:ℝ)+2=3 by norm_num] at hb
    rw [𝓦             (by norm_num) (by positivity)] at hb
    apply hb.trans
    have hc:K₀*3^(2*ε)<=K:=by dsimp [K];linarith [show 0<K₁*4^(2*ε) by positivity]
    convert mul_le_mul_of_nonneg_right hc (by positivity:0<=(|t|+2)^(2*ε)) using 1<;>try exact (rfl:Ĩ          =𝖝.toLE                )
    ring
  · intro s hs him hn
    have hs1:s≠1:=by intro h;simp [h] at him;rw [ <-him] at ht;norm_num at ht
    have hd:=(h₁ s (by linarith)).2
    have hden:1<= ‖s-1‖ :=by
      have h:=𝓓                      (s-1)
      simp only [ń             ,𝕫             ,sub_zero,him] at h
      exact ht.trans h
    have hfrac: ‖(1:ℂ)/(s-1)^2‖ <=1:=by
      simp only [norm_div,norm_one,norm_pow]
      exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
    rw [zeta_deriv_eq_regular (by linarith) hs1]
    apply (norm_sub_le _ _).trans
    have hnorm:=𝓫                 (by positivity:0<= ‖s‖+2) hn (by positivity:0<=2*ε)
    rw [𝓦             (by norm_num) (by positivity)] at hnorm
    have hc:K₁*4^(2*ε)+1<=K:=by dsimp [K];linarith [show 0<K₀*3^(2*ε) by positivity]
    calc
      _<=K₁*(‖s‖+2)^(2*ε)+1:=add_le_add hd hfrac
      _<=(K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):=by nlinarith
      _=(K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):=by ring
      _<=_:=mul_le_mul_of_nonneg_right hc (by positivity)
lemma zeta_high_line_lower_aux {t K P:ℝ} (ht:1<= |t|) (hK:1<=K) (hP:1<=P)
    (hr:∀ ψ:DirichletCharacter ℂ 1,∀ s:ℂ,1<=s.re-> ‖s‖+2<=4*(|t|+2)->
      ‖characterRegular ψ s‖ <=K*P)
    (hd:∀ s:ℂ,1<=s.re->s.im=t-> ‖s‖+2<=4*(|t|+2)-> ‖deriv riemannZeta s‖ <=K*P):
    (1/(512*K^7))/P^7<= ‖riemannZeta (1+I*t)‖ :=by
  have hK0:0<K:=by linarith
  have hP0:0<P:=by linarith
  have hKP:1<=K*P:=one_le_mul_of_one_le_of_one_le hK hP
  have hh :1/(256*(K*P)^6*(2*K*P))<= ‖riemannZeta (1+I*t)‖ :=by
    apply three_four_one_lower (norm_nonneg _) hKP (by linarith)
    intro δ hδ hδ1
    have hn0: ‖(1:ℂ)+I*t‖+2<=4*(|t|+2):=by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ:=line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hL0: ‖DirichletCharacter.LFunctionTrivChar 1 (1+δ)‖ <=2*(K*P)/δ:=by
      have hn: ‖(1:ℂ)+δ‖+2<=4*(|t|+2):=by
        simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
      have hreg:=hr 1 (1+δ) (by simp;linarith) hn
      have hp:=LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ) (by simp;linarith)
      have hden: ‖(1:ℂ)+δ-1‖=δ:=by simp [𝒩                ,𝒦               ,abs_of_pos hδ]
      rw [hden] at hp
      change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ 1) (1+δ)‖ <=_
      apply (hp.trans (add_le_add hreg le_rfl)).trans
      apply (le_div_iff₀ hδ).mpr
      have hd:=mul_le_of_le_one_right (by positivity:0<=K*P) hδ1
      field_simp
      nlinarith
    have hL1: ‖riemannZeta (1+δ+I*t)‖ <= ‖riemannZeta (1+I*t)‖+(K*P)*δ:=by
      have hf (s:ℂ) (_hs:1<=s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:=by
        apply differentiableAt_riemannZeta
        intro hs
        simp [hs] at him
        rw [ <-him] at ht
        norm_num at ht
      have hl:=horizontal_growth_lipschitz hf hd (z:=1+δ+I*t) (w:=1+I*t)
        (by simp;linarith) (by simp) (by simp) (by simp) hnδ hn0
      have hden: ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by
        rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,𝒩                ,𝒦               ,abs_of_pos hδ]
      rw [hden] at hl
      have hh:=norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
      rw [sub_add_cancel] at hh
      linarith
    have hL2: ‖riemannZeta (1+δ+2*I*t)‖ <=2*K*P:=by
      have hn: ‖(1:ℂ)+δ+2*I*t‖+2<=4*(|t|+2):=by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast;ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul];norm_num)
      have hp:=LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ+2*I*t) (by simp;linarith)
      rw [DirichletCharacter.LFunction_modOne_eq] at hp
      have hreg:=hr 1 (1+δ+2*I*t) (by simp;linarith) hn
      have hden:1<= ‖(1:ℂ)+δ+2*I*t-1‖ :=by
        have hb:=𝓓                      ((1:ℂ)+δ+2*I*t-1)
        simp [abs_mul] at hb
        linarith
      have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖ <=1:=div_le_one_of_le₀ hden (norm_nonneg _)
      linarith
    have hprod:=(1:DirichletCharacter ℂ 1).norm_LFunction_product_ge_one hδ t
    simp only [one_pow,DirichletCharacter.LFunction_modOne_eq,norm_mul,norm_pow] at hprod
    have hL0': ‖riemannZeta (1+δ)‖ <=2*(K*P)/δ:=by
      simpa only [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] using hL0
    exact hprod.trans (by gcongr)
  convert hh using 1<;>try exact (rfl:Ĩ          =𝖝.toLE                )
  field_simp
  ring
lemma zeta_high_line_lower {ε:ℝ} (hε:0<ε) (hε1:ε<=1):
    ∃ c:ℝ,0<c∧∀ t:ℝ,1<= |t| ->
      c*(|t|+2)^(-ε)<= ‖riemannZeta (1+I*t)‖ :=by
  obtain ⟨K,hK,hg⟩:=zeta_high_line_bounds (by linarith:0<ε/14) (by linarith:ε/14<=1/2)
  have hK0:0<K:=by linarith
  refine ⟨1/(512*K^7),by positivity,?_⟩
  intro t ht
  let P:ℝ:=(|t|+2)^(ε/7)
  have hP:1<=P:=𝓌                (by linarith [abs_nonneg t]) (by positivity)
  have he:2*(ε/14)=ε/7:=by ring
  have hh:=zeta_high_line_lower_aux ht hK hP
    (fun ψ s hs hn=>by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn=>by simpa only [he] using (hg t ht).2 s hs him hn)
  have hP7:P^7=(|t|+2)^ε:=by
    dsimp [P]
    rw [ <-𝓴                     (by positivity:0<= |t|+2)]
    congr 1
    norm_num
  rw [hP7] at hh
  simpa only [𝒹             (by positivity:0<= |t|+2),div_eq_mul_inv] using hh
lemma zeta_high_strip_lower_aux {t c K P δ:ℝ} (ht:1<= |t|) (hc:0<c) (hK:1<=K) (hP:1<=P)
    (hδ:0<=δ) (hδ1:δ<=1)
    (hr:∀ ψ:DirichletCharacter ℂ 1,∀ s:ℂ,1<=s.re-> ‖s‖+2<=4*(|t|+2)->
      ‖characterRegular ψ s‖ <=K*P)
    (hd:∀ s:ℂ,1<=s.re->s.im=t-> ‖s‖+2<=4*(|t|+2)-> ‖deriv riemannZeta s‖ <=K*P)
    (hl:c/P<= ‖riemannZeta (1+I*t)‖):
    (c/(4*K^2))/P^3<= ‖riemannZeta (1+δ+I*t)‖ :=by
  have hK0:0<K:=by linarith
  have hP0:0<P:=by linarith
  by_cases hnear:δ<=c/(2*K*P^2)
  · have hn0: ‖(1:ℂ)+I*t‖+2<=4*(|t|+2):=by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ:=line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hf (s:ℂ) (_hs:1<=s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:=by
      apply differentiableAt_riemannZeta
      intro hs
      simp [hs] at him
      rw [ <-him] at ht
      norm_num at ht
    have hdif:=horizontal_growth_lipschitz hf hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp;linarith) (by simp) (by simp) hn0 hnδ
    have hnorm: ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,𝒩                ,𝒦               ,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb: ‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖ <=c/(2*P):=by
      apply hdif.trans
      calc
        K*P*δ<=K*P*(c/(2*K*P^2)):=mul_le_mul_of_nonneg_left hnear (by positivity)
        _=_:=by field_simp
    have htri:=norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva:c/(2*P)<= ‖riemannZeta (1+δ+I*t)‖ :=by
      have he:c/P=2*(c/(2*P)):=by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3:P<=P^3:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)<=3 by norm_num)
    have hK2:1<=K^2:=one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)<=4*K^2 by positivity)]
  · have hδ0:0<δ:=(by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    have hInt:=character_interior_lower (1:DirichletCharacter ℂ 1) hK hP hδ0 hδ1 hr
    rw [DirichletCharacter.LFunction_modOne_eq] at hInt
    apply le_trans ?_ hInt
    calc
      (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp;norm_num
      _<=δ/(2*K*P):=div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)
lemma zeta_high_strip_lower {ε:ℝ} (hε:0<ε) (hε1:ε<=1):
    ∃ c :ℝ,0<c∧∀ σ t:ℝ,1<=σ->σ<=2->1<= |t| ->
        c*(|t|+2)^(-ε)<= ‖riemannZeta (σ+I*t)‖ :=by
  obtain ⟨K,hK,hg⟩:=zeta_high_line_bounds (by linarith:0<ε/6) (by linarith:ε/6<=1/2)
  obtain ⟨c,hc,hl⟩:=zeta_high_line_lower (by linarith:0<ε/3) (by linarith:ε/3<=1)
  have hK0:0<K:=by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro σ t hσ hσ2 ht
  let X:ℝ:=(|t|+2)
  let P:ℝ:=X^(ε/3)
  have hX:1<=X:=by dsimp [X];linarith [abs_nonneg t]
  have hX0:0<X:=by linarith
  have hP:1<=P:=𝓌                hX (by positivity)
  have he:2*(ε/6)=ε/3:=by ring
  have hl':c/P<= ‖riemannZeta (1+I*t)‖ :=by
    have hh:=hl t ht
    change c*X^(-(ε/3))<=_ at hh
    change c/X^(ε/3)<=_
    simpa only [𝒹             hX0.le,div_eq_mul_inv] using hh
  have hb:=zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn=>by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn=>by simpa only [he] using (hg t ht).2 s hs him hn) hl'
  have hP3:P^3=X^ε:=by dsimp [P];rw [ <-𝓴                     hX0.le];congr 1;norm_num
  rw [hP3] at hb
  have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:=by push_cast;ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)<=_
  simpa only [𝒹             hX0.le,div_eq_mul_inv] using hb
lemma principal_deriv_eq_regular {s:ℂ} (hs:0<s.re):
    deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s=zetaRegular s+(s-1)*deriv zetaRegular s:=by
  have he:poleRemovedL (1:DirichletCharacter ℂ 1)=ᶠ[𝓝 s] (fun z=>(z-1)*zetaRegular z+1):=by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
    simpa only [poleRemovedL,ite_true] using poleRemovedZeta_eq hz
  have hh:=(((hasDerivAt_id s).sub_const 1).mul (zetaRegular_differentiableAt hs).hasDerivAt).add_const 1
  rw [he.deriv_eq]
  simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma principal_deriv_growth {ε:ℝ} (hε:0<ε) (hε1:ε<=1):
    ∃ K:ℝ,0<K∧∀ s:ℂ,1-ε/4<=s.re->
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s‖ <=K*(‖s‖+2)*(‖s‖+2)^ε:=by
  obtain ⟨K,hK,hb⟩:=zetaRegular_bounds (by linarith:0<ε/2) (by linarith:ε/2<=1/2)
  have hK0:0<K:=by linarith
  refine ⟨K,hK0,?_⟩
  intro s hs
  obtain ⟨hl,hd⟩:=hb s (by linarith)
  rw [show 2*(ε/2)=ε by ring] at hl hd
  rw [principal_deriv_eq_regular (by linarith)]
  have hn: ‖s-1‖ <= ‖s‖+1:=by simpa using norm_sub_le s 1
  calc
    _ ≤ ‖zetaRegular s‖+‖s-1‖*‖deriv zetaRegular s‖ :=by
      apply (norm_add_le _ _).trans_eq
      rw [norm_mul]
    _<=K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):=by gcongr
    _=_:=by ring
lemma principal_strip_lower {ε:ℝ} (hε:0<ε) (hε1:ε<=1):
    ∃ c:ℝ,0<c∧∀ σ t:ℝ,1<=σ->σ<=2->
      c*(|t|+2)/((|t|+2)^ε)<= ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ :=by
  obtain ⟨c₀,hc₀,hl⟩:=zeta_high_strip_lower hε hε1
  let F:=poleRemovedL (1:DirichletCharacter ℂ 1)
  let S:Set ℂ:=(fun p:ℝ×ℝ=>(p.1:ℂ)+I*p.2) '' (Set.Icc 1 2×ˢ Set.Icc (-1) 1)
  have hS:IsCompact S:=(isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hmem (z:ℂ):z∈S↔1<=z.re∧z.re<=2∧ |z.im| <=1:=by
    constructor
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      simpa [abs_le,and_assoc] using And.intro hu hv
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
      simpa only [mul_comm] using Ň                 z
  have hc:ContinuousOn (fun z=>(F z)⁻¹) S:=by
    intro z hz
    exact (((poleRemovedL_differentiable 1).continuous.continuousAt).inv₀
      (poleRemovedL_ne_zero 1 ((hmem z).mp hz).1)).continuousWithinAt
  obtain ⟨M,hM⟩:=hS.exists_bound_of_continuousOn hc
  let D:=max M 1
  have hD:0<D:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c:=min (c₀/3) (1/(3*D))
  have hc:0<c:=by dsimp [c];positivity
  refine ⟨c,hc,?_⟩
  intro σ t hσ hσ2
  let z:ℂ:=(σ:ℂ)+I*t
  have hz:1<=z.re:=by simpa [z] using hσ
  have hT:1<= |t|+2:=by linarith [abs_nonneg t]
  have hP:1<=(|t|+2)^ε:=𝓌                hT hε.le
  by_cases ht:1<= |t|
  · have hz1:z≠1:=by intro hh;have hi:=congrArg Complex.im hh;simp [z] at hi;simp [hi] at ht;norm_num at ht
    have he:F z=(z-1)*riemannZeta z:=by
      simp only [F,poleRemovedL,ite_true,DirichletCharacter.LFunctionTrivChar₁,𝔀                     hz1,
        DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq]
    have hnorm:(|t|+2)/3<= ‖z-1‖ :=by
      have hi:=𝓓                      (z-1)
      simp [z] at hi
      linarith
    have hlow:=hl σ t hσ hσ2 ht
    rw [𝒹             (by positivity:0<= |t|+2),<-div_eq_mul_inv] at hlow
    change c*(|t|+2)/( |t|+2)^ε<= ‖F z‖
    rw [he,norm_mul]
    calc
      _ ≤(c₀/3)*(|t|+2)/(|t|+2)^ε:=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)
      _=((|t|+2)/3)*(c₀/(|t|+2)^ε):=by ring
      _<=_:=mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
  · have ht1: |t| <=1:=le_of_not_ge ht
    have hzS:z∈S:=(hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
    have hb:=(hM z hzS).trans (le_max_left M 1)
    have hn:0< ‖F z‖ :=norm_pos_iff.mpr (poleRemovedL_ne_zero 1 hz)
    rw [norm_inv,inv_eq_one_div] at hb
    have hlow:1/D<= ‖F z‖ :=by
      apply (div_le_iff₀ hD).mpr
      have hh:=(div_le_iff₀ hn).mp hb
      nlinarith
    change c*(|t|+2)/(|t|+2)^ε<= ‖F z‖
    apply le_trans ?_ hlow
    calc
      _<=c*(|t|+2):=div_le_self (by positivity) hP
      _<=(1/(3*D))*3:=mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _=1/D:=by ring
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
noncomputable def logRiesz (f:ℂ->ℂ) (s:ℂ):ℂ:=(-deriv f s/f s)/(s*(s+1))
lemma near_line_denominator {z w:ℂ} {r:ℝ} (hz:1<=z.re) (hr:r<=1/4)
    (hw:w∈Metric.closedBall z r):
    w≠0∧w+1≠0∧(|z.im|+2)^2<=16*‖w‖*‖w+1‖ :=by
  have hd: ‖w-z‖ <=r:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre:=𝒻                  (z-w)
  rw [𝓸             ,norm_sub_rev] at hre
  have hwre:3/4<=w.re:=by linarith
  have hw0:w≠0:=by intro h;simp [h] at hwre;norm_num at hwre
  have hw1:w+1≠0:=by
    intro h
    have:=congrArg 𝓚          h
    simp at this
    linarith
  have hna:3/4<= ‖w‖ :=hwre.trans (𝒻                  w)
  have hnb:3/4<= ‖w+1‖ :=by
    have h:=𝒻                  (w+1)
    simp only [𝔚             ,Ā             ] at h
    linarith
  have ha: |z.im| <= ‖w‖+r:=by
    have ht:=norm_add_le (z-w) w
    rw [sub_add_cancel,norm_sub_rev] at ht
    linarith [𝓓                      z]
  have hb: |z.im| <= ‖w+1‖+r:=by
    have ht:=norm_add_le (z-w) (w+1)
    rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
    have hi:=𝓓                      (z+1)
    simp only [𝔃             ,𝕫             ,add_zero] at hi
    linarith
  have ha': |z.im|+2<=4*‖w‖ :=by linarith
  have hb': |z.im|+2<=4*‖w+1‖ :=by linarith
  refine ⟨hw0,hw1,?_⟩
  have hp:=mul_le_mul ha' hb' (by positivity:0<= |z.im|+2) (by positivity:0<=4*‖w‖)
  nlinarith
lemma logRiesz_local {f:ℂ->ℂ} {z:ℂ} {r m M:ℝ}
    (hr:0<r) (hr1:r<=1/4) (hm:0< m) (hM:0<=M) (hz:1<=z.re)
    (hf:∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb:∀ w∈Metric.closedBall z r,‖deriv f w‖ <=M)
    (hl:m<= ‖f z‖) (hMr:M*r<=m/2):
    (∀ w∈Metric.closedBall z r,f w≠0)∧
      DiffContOnCl ℂ (logRiesz f) (Metric.ball z r)∧
      ∀ w∈Metric.closedBall z r,‖logRiesz f w‖ <=(32*M/m)/(|z.im|+2)^2:=by
  have hmem:z∈Metric.closedBall z r:=Metric.mem_closedBall_self hr.le
  have hlo (w:ℂ) (hw:w∈Metric.closedBall z r):m/2<= ‖f w‖ :=by
    have hd:=Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw=>(hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
    have hdist: ‖z-w‖ <=r:=by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
    have hd':=hd.trans (mul_le_mul_of_nonneg_left hdist hM)
    have ht:=norm_add_le (f z-f w) (f w)
    rw [sub_add_cancel] at ht
    linarith
  have hne (w:ℂ) (hw:w∈Metric.closedBall z r):f w≠0:=by
    exact norm_pos_iff.mp ((by positivity:0< m/2).trans_le (hlo w hw))
  refine ⟨hne,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    obtain ⟨hw0,hw1,_⟩:=near_line_denominator hz hr1 hw
    exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
  · intro w hw
    obtain ⟨hw0,hw1,hden⟩:=near_line_denominator hz hr1 hw
    have hnorm:0< ‖w‖*‖w+1‖ :=mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
    have hb₀: ‖deriv f w‖/‖f w‖ <=2*M/m:=by
      apply (div_le_div₀ hM (hb w hw) (by positivity:0< m/2) (hlo w hw)).trans_eq
      ring
    have hb₁:1/(‖w‖*‖w+1‖)<=16/(|z.im|+2)^2:=by
      apply (div_le_div_iff₀ hnorm (by positivity)).mpr
      nlinarith
    simp only [logRiesz,norm_div,norm_neg,norm_mul]
    calc
      _=(‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):=by ring
      _<=(2*M/m)*(16/(|z.im|+2)^2):=mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
      _=_:=by ring
lemma logRiesz_iteratedDeriv_bound {f:ℂ->ℂ} {z:ℂ} {r m M:ℝ}
    (n:ℕ) (hr:0<r) (hr1:r<=1/4) (hm:0< m) (hM:0<=M) (hz:1<=z.re)
    (hf:∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb:∀ w∈Metric.closedBall z r,‖deriv f w‖ <=M)
    (hl:m<= ‖f z‖) (hMr:M*r<=m/2):
    ‖iteratedDeriv n (logRiesz f) z‖ <=(n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:=by
  have hh:=logRiesz_local hr hr1 hm hM hz hf hb hl hMr
  exact 𝔣                                                          n hr hh.2.1
    (fun w hw=>hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma logRiesz_power_bound {f:ℂ->ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
    (hP:1<=P) (hW:0<W) (hc:0<c) (hK:0<K) (hd:0<d)
    (hd1:d<=1/4) (hKd:K*d<=c/2) (hz:1<=z.re)
    (hf:∀ w∈Metric.closedBall z (d/P^2),AnalyticAt ℂ f w)
    (hb:∀ w∈Metric.closedBall z (d/P^2), ‖deriv f w‖ <=K*W*P)
    (hl:c*W/P<= ‖f z‖):
    ‖iteratedDeriv n (logRiesz f) z‖ <=
      ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:=by
  have hP0:0<P:=by linarith
  have hr1:d/P^2<=1/4:=by
    apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
  have hMr:(K*W*P)*(d/P^2)<=(c*W/P)/2:=by
    calc
      _=(K*d)*W/P:=by field_simp
      _<=(c/2)*W/P:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKd hW.le) hP0.le
      _=_:=by ring
  have hh:=logRiesz_iteratedDeriv_bound n (by positivity:0<d/P^2) hr1
    (by positivity:0<c*W/P) (by positivity:0<=K*W*P) hz hf hb hl hMr
  apply hh.trans_eq
  rw [div_pow,pow_add,pow_mul]
  field_simp
lemma near_strip_geometry {σ t d P η:ℝ} (hσ:1<=σ) (hσ2:σ<=2)
    (hP:1<=P) (hd:0<=d) (hd1:d<=1/4) (hdη:d<=η/4)
    {w:ℂ} (hw:w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2)):
    1-η/4<=w.re∧ ‖w‖+2<=3*(|t|+2):=by
  have hr:d/P^2<=d:=div_le_self hd (one_le_pow₀ hP)
  have hdist: ‖w-((σ:ℂ)+I*t)‖ <=d/P^2:=by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre:=𝒻                  (((σ:ℂ)+I*t)-w)
  simp only [𝓸             ,𝔚             ,𝓀                ,𝓹             , 𝔆           ,𝔇           ,𝓢                ,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
  have hnorm:=norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
  rw [sub_add_cancel] at hnorm
  have hnz:=𝕙                                 ((σ:ℂ)+I*t)
  simp only [𝔚             ,𝔃             ,𝓀                ,𝓢                , 𝓹             ,𝓲             ,𝔆           ,𝔇           ,zero_mul,mul_zero,
    one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith:0<=σ)] at hnz
  constructor<;>linarith [abs_nonneg t]
lemma nonprincipal_logRiesz_bound (n:ℕ):
    ∃ D : ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
      χ.IsPrimitive->χ≠1->∀ σ t:ℝ,1<=σ->σ<=2->
        ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ <=
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):=by
  let ε:ℝ:=1/(4*(n+1:ℕ))
  have hε:0<ε:=by dsimp [ε];positivity
  have hε1:ε<=1:=by
    dsimp [ε]
    apply (div_le_one (by positivity:0<4*((n+1:ℕ):ℝ))).mpr
    have hn:(1:ℝ)<=(n+1:ℕ):=by exact_mod_cast (𝖆            n)
    linarith
  obtain ⟨c,hc,hl⟩:=nonprincipal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩:=LFunction_deriv_norm_small_power (by linarith:0<ε/2) (by linarith:ε/2<=1/2)
  let K:=K₀*3^ε
  have hK:0<K:=by dsimp [K];positivity
  let d:=min (min (1/4) (ε/4)) (c/(2*K))
  have hd:0<d:=by dsimp [d];positivity
  have hd1:d<=1/4:=(min_le_left _ _).trans (min_le_left _ _)
  have hdε:d<=ε/4:=(min_le_left _ _).trans (min_le_right _ _)
  have hKd:K*d<=c/2:=by
    have h:=min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d<=c/(2*K) at h
    have hh:=mul_le_mul_of_nonneg_left h hK.le
    have he:K*(c/(2*K))=c/2:=by field_simp
    rwa [he] at hh
  let D:=(n.factorial:ℝ)*(32*K/c)/d^n
  have hD:0<D:=by dsimp [D];positivity
  refine ⟨D,hD,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X:ℝ:=((q:ℝ)+2)*(|t|+2)
  let P:ℝ:=X^ε
  have hX:1<=X:=by dsimp [X];nlinarith [𝒨               (α:=ℝ) q,abs_nonneg t]
  have hX0:0<X:=by linarith
  have hP:1<=P:=𝓌                hX hε.le
  have hlow:c*1/P<= ‖χ.LFunction (σ+I*t)‖ :=by
    have h:=hl q χ hχp hχ σ t hσ hσ2
    change c*X^(-ε)<=_ at h
    simpa only [mul_one,𝒹             hX0.le,div_eq_mul_inv] using h
  have hbound:∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2), ‖deriv χ.LFunction w‖ <=K*1*P:=by
    intro w hw
    obtain ⟨hre,hnorm⟩:=near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h:=hb q χ hχ w (by linarith)
    rw [show 2*(ε/2)=ε by ring] at h
    have hn:((q:ℝ)+2)*(‖w‖+2)<=3*X:=by
      dsimp [X]
      nlinarith [mul_nonneg (show (0:ℝ)<=q+2 by positivity) (sub_nonneg.mpr hnorm)]
    calc
      _<=K₀*((q+2)*(‖w‖+2))^ε:=h
      _<=K₀*(3*X)^ε:=mul_le_mul_of_nonneg_left (𝓫                 (by positivity) hn hε.le) hK₀.le
      _=K*1*P:=by rw [𝓦             (by norm_num) hX0.le];dsimp [K,P];ring
  have hh:=logRiesz_power_bound n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _=>(DirichletCharacter.differentiable_LFunction hχ).analyticAt w) hbound hlow
  have he:ε*(2*n+2:ℕ)=1/2:=by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow:P^(2*n+2)=X^(1/2:ℝ):=by
    dsimp [P]
    rw [ <-𝓴                     hX0.le,he]
  simp only [𝔃             ,𝓢                ,𝓲             ,𝔆           ,𝔇           ,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ <=D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [𝓦             (by positivity) (by positivity),𝒹             (by positivity:0<= |t|+2)]
  have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:=by
    rw [ <-𝓙             (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [ <-ht]
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
noncomputable def rieszKernel:ℝ->ℂ:=(Ioc 0 1).indicator (fun t=>1-(t:ℂ))
lemma hasMellin_rieszKernel {s:ℂ} (hs:0<s.re):
    HasMellin rieszKernel s (1/(s*(s+1))):=by
  have h₀:=hasMellin_one_Ioc hs
  have h₁:=hasMellin_cpow_Ioc 1 (by simp;linarith:0<s.re+(1:ℂ).re)
  have hh:=hasMellin_sub h₀.1 h₁.1
  rw [h₀.2,h₁.2] at hh
  have he:(fun t:ℝ=>(Ioc 0 1).indicator (fun _:ℝ=>(1:ℂ)) t-
      (Ioc 0 1).indicator (fun t:ℝ=>(t:ℂ)^(1:ℂ)) t)=rieszKernel:=by
    ext t
    by_cases ht:t∈Ioc (0:ℝ) 1<;>simp [rieszKernel,ht]
  rw [he] at hh
  have hs0:s≠0:=by intro h;simp [h] at hs
  have hs1:s+1≠0:=by intro h;have:=congrArg 𝓚          h;simp at this;linarith
  have heval:1/s-1/(s+1)=1/(s*(s+1)):=by field_simp;ring
  rwa [heval] at hh
lemma rieszKernel_eq_max {x:ℝ} (hx:0<x):rieszKernel x=(max (1-x) 0:ℝ):=by
  by_cases hx1:x<=1
  · simp [rieszKernel,𝕒          ,hx,hx1]
  · simp [rieszKernel,𝕒          ,hx,hx1,max_eq_right (by linarith:1-x<=(0:ℝ))]
lemma rieszKernel_continuousAt {x:ℝ} (hx:0<x):ContinuousAt rieszKernel x:=by
  have he:rieszKernel=ᶠ[𝓝 x] (fun x:ℝ=>((max (1-x) 0:ℝ):ℂ)):=by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact rieszKernel_eq_max hy
  exact (show ContinuousAt (fun x:ℝ=>((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma rieszDenominator_bound {s:ℂ} (hs:1<=s.re):
    ‖1/(s*(s+1))‖ <=2/(1+s.im^2):=by
  have ha:1<= ‖s‖ :=hs.trans (𝒻                  s)
  have hb:1<= ‖s+1‖ :=by have h:=𝒻                  (s+1);simp at h;linarith
  have hai: |s.im| <= ‖s‖ :=𝓓                      s
  have hbi: |s.im| <= ‖s+1‖ :=by simpa using 𝓓                      (s+1)
  have hp:1<= ‖s‖*‖s+1‖ :=one_le_mul_of_one_le_of_one_le ha hb
  have hpi:s.im^2<= ‖s‖*‖s+1‖ :=by
    simpa only [ <-sq,sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div,norm_one,norm_mul]
  apply (div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
  nlinarith
lemma rieszDenominator_verticalIntegrable {σ:ℝ} (hσ:1<=σ):
    VerticalIntegrable (fun s:ℂ=>1/(s*(s+1))) σ:=by
  have hne (t:ℝ):(σ:ℂ)+(t:ℂ)*I≠0:=by
    intro h
    have:=congrArg 𝓚          h
    simp at this
    linarith
  have hne1 (t:ℝ):(σ:ℂ)+(t:ℂ)*I+1≠0:=by
    intro h
    have:=congrArg 𝓚          h
    simp at this
    linarith
  have hm:Continuous (fun t:ℝ=>1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):=by
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    exact mul_ne_zero (hne t) (hne1 t)
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  have hb:=rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
  simpa only [𝔃             ,𝓢                ,𝓲             ,𝔆           ,mul_zero, 𝓀                ,𝔇           ,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma rieszKernel_mellinInv {σ x:ℝ} (hσ:1<=σ) (hx:0<x):
    mellinInv σ (fun s:ℂ=>1/(s*(s+1))) x=rieszKernel x:=by
  have hσ0:(0:ℝ)<σ:=by linarith
  have hm (t:ℝ):mellin rieszKernel (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)):=
    (hasMellin_rieszKernel (by simpa using hσ0)).2
  have hF:VerticalIntegrable (mellin rieszKernel) σ:=by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact rieszDenominator_verticalIntegrable hσ
  rw [ <-mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using hσ0)).1 hF
    (rieszKernel_continuousAt hx)]
  simp only [mellinInv,hm]
open Complex Filter Topology
lemma principal_logRiesz_bound (n:ℕ):
    ∃ D : ℝ,0<D∧∀ σ t:ℝ,1<=σ->σ<=2->
        ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ <=
          D*(|t|+2)^(-(3/2:ℝ)):=by
  let ε:ℝ:=1/(4*(n+1:ℕ))
  have hε:0<ε:=by dsimp [ε];positivity
  have hε1:ε<=1:=by
    dsimp [ε]
    apply (div_le_one (by positivity:0<4*((n+1:ℕ):ℝ))).mpr
    have hn:(1:ℝ)<=(n+1:ℕ):=by exact_mod_cast (𝖆            n)
    linarith
  obtain ⟨c,hc,hl⟩:=principal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩:=principal_deriv_growth hε hε1
  let K:=3*K₀*3^ε
  have hK:0<K:=by dsimp [K];positivity
  let d:=min (min (1/4) (ε/4)) (c/(2*K))
  have hd:0<d:=by dsimp [d];positivity
  have hd1:d<=1/4:=(min_le_left _ _).trans (min_le_left _ _)
  have hdε:d<=ε/4:=(min_le_left _ _).trans (min_le_right _ _)
  have hKd:K*d<=c/2:=by
    have h:=min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d<=c/(2*K) at h
    have hh:=mul_le_mul_of_nonneg_left h hK.le
    have he:K*(c/(2*K))=c/2:=by field_simp
    rwa [he] at hh
  let D:=(n.factorial:ℝ)*(32*K/c)/d^n
  have hD:0<D:=by dsimp [D];positivity
  refine ⟨D,hD,?_⟩
  intro σ t hσ hσ2
  let X:ℝ:=(|t|+2)
  let P:ℝ:=X^ε
  have hX:1<=X:=by dsimp [X];linarith [abs_nonneg t]
  have hX0:0<X:=by linarith
  have hP:1<=P:=𝓌                hX hε.le
  have hlow:c*(|t|+2)/P<= ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ :=hl σ t hσ hσ2
  have hbound:∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2),
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) w‖ <=K*(|t|+2)*P:=by
    intro w hw
    obtain ⟨hre,hnorm⟩:=near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h:=hb w hre
    calc
      _<=K₀*(‖w‖+2)*(‖w‖+2)^ε:=h
      _<=K₀*(3*X)*(3*X)^ε:=by gcongr
      _=K*(|t|+2)*P:=by rw [𝓦             (by norm_num) hX0.le];dsimp [K,P,X];ring
  have hh:=logRiesz_power_bound n hP (by positivity:0< |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _=>(poleRemovedL_differentiable (1:DirichletCharacter ℂ 1)).analyticAt w) hbound hlow
  have he:ε*(2*n+2:ℕ)=1/2:=by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow:P^(2*n+2)=X^(1/2:ℝ):=by
    dsimp [P]
    rw [ <-𝓴                     hX0.le,he]
  simp only [𝔃             ,𝓢                ,𝓲             ,𝔆           ,𝔇           ,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ <=D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [𝒹             (by positivity:0<= |t|+2)]
  have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:=by
    rw [ <-𝓙             (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [ <-ht]
lemma primitive_logRiesz_bound (n:ℕ):
    ∃ D : ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
      χ.IsPrimitive->∀ σ t:ℝ,1<=σ->σ<=2->
        ‖iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+I*t)‖ <=
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):=by
  obtain ⟨D₀,hD₀,h₀⟩:=nonprincipal_logRiesz_bound n
  obtain ⟨D₁,hD₁,h₁⟩:=principal_logRiesz_bound n
  refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
  intro q _ χ hχp σ t hσ hσ2
  have hq:1<=((q:ℝ)+2)^(1/2:ℝ):=𝓌                (by linarith [𝒨               (α:=ℝ) q]) (by norm_num)
  by_cases hχ:χ=1
  · subst χ
    have hq1:q=1:=by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
    subst q
    have hq':1<=((1:ℝ)+2)^(1/2:ℝ):=by simpa only [𝓧           ] using hq
    have hb:=h₁ σ t hσ hσ2
    apply hb.trans
    have hc:D₁<=max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):=by
      calc
        D₁<=max D₀ D₁:=le_max_right _ _
        _<=_:=le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
    simpa only [𝓧           ] using mul_le_mul_of_nonneg_right hc (by positivity:0<=(|t|+2)^(-(3/2:ℝ)))
  · have hb:=h₀ q χ hχp hχ σ t hσ hσ2
    simp only [poleRemovedL,hχ,ite_false]
    apply hb.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
lemma logRiesz_poleRemoved_analyticAt {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1<=s.re):AnalyticAt ℂ (logRiesz (poleRemovedL χ)) s:=by
  have h₀:s≠0:=by intro h;simp [h] at hs;norm_num at hs
  have h₁:s+1≠0:=by
    intro h
    have hh:=congrArg 𝓚          h
    simp at hh
    linarith
  exact (primeLogDerivativeRegular_analyticAt χ (poleRemovedL_ne_zero χ hs)).div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma analyticAt_iteratedDeriv_local {f:ℂ->ℂ} {z:ℂ} (h:AnalyticAt ℂ f z) (n:ℕ):
    AnalyticAt ℂ (iteratedDeriv n f) z:=by
  induction n with
  | zero=>simpa using h
  | succ n ih=>rw [iteratedDeriv_succ];exact ih.deriv
lemma vertical_contDiff {f:ℂ->ℂ} {z a:ℂ}
    (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)):
    ContDiff ℝ ⊤ (fun t:ℝ=>f (z+a*t)):=by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hr:ContDiffAt ℝ ⊤ (fun t:ℝ=>(t:ℂ)) t:=Complex.ofRealCLM.contDiff.contDiffAt
  exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
    (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma vertical_iteratedDeriv {f:ℂ->ℂ} {z a:ℂ}
    (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) (n:ℕ):
    iteratedDeriv n (fun t:ℝ=>f (z+a*t))=
      fun t:ℝ=>a^n*iteratedDeriv n f (z+a*t):=by
  induction n with
  | zero=>ext t;simp
  | succ n ih=>
    rw [iteratedDeriv_succ,ih]
    funext t
    have ha:HasDerivAt (fun t:ℝ=>z+a*t) a t:=by
      convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1<;>simp
    have hd:=((analyticAt_iteratedDeriv_local (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
    rw [iteratedDeriv_succ]
    simpa only [𝖋                ,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
noncomputable def decayMajorant (t:ℝ):ℝ:=(1+|t|)^(-(3/2:ℝ))
lemma decayMajorant_integrable:Integrable decayMajorant:=by
  change Integrable (fun t:ℝ=>(1+|t|)^(-(3/2:ℝ)))
  simpa only [𝒦               ] using
    (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ)<3/2))
lemma integrable_of_decay_bound {g:ℝ->ℂ} {M:ℝ} (hg:Continuous g)
    (hb:∀ t, ‖g t‖ <=M*decayMajorant t):Integrable g:=by
  exact (decayMajorant_integrable.const_mul M).mono' hg.aestronglyMeasurable (𝓖                           hb)
lemma integral_norm_le_of_decay_bound {g:ℝ->ℂ} {M:ℝ} (hg:Continuous g)
    (hb:∀ t, ‖g t‖ <=M*decayMajorant t):
    ∫ t, ‖g t‖ <=M*(∫ t,decayMajorant t):=by
  rw [ <-integral_const_mul]
  exact integral_mono (integrable_of_decay_bound hg hb).norm
    (decayMajorant_integrable.const_mul M) hb
lemma fourierInv_decay {g:ℝ->ℂ} (hg:ContDiff ℝ ⊤ g)
    (hi:∀ n:ℕ,Integrable (iteratedDeriv n g)) (n:ℕ) {M u:ℝ}
    (hb:(∫ t, ‖iteratedDeriv n g t‖)<=M) (hu:0< |u|):
    ‖𝓕⁻ g u‖ <=M/|u|^n:=by
  have he:=congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _=>hi n) (n:=n) (by simp)) (-u)
  have hn:=VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) (iteratedDeriv n g) (-u)
  change ‖𝓕 (iteratedDeriv n g) (-u)‖ <=_ at hn
  have hn':=hn.trans hb
  rw [he,norm_smul,norm_pow] at hn'
  have hc: ‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u| :=by
    simp [𝒩                ,𝒦               ,abs_of_pos 𝔙          ]
  simp only [Complex.ofReal_neg] at hn'
  rw [hc] at hn'
  rw [Real.fourierInv_eq_fourier_neg]
  apply (le_div_iff₀ (pow_pos hu n)).mpr
  have hπ:(1:ℝ)<=2*Real.pi:=by linarith [Real.pi_gt_three]
  have hpow: |u|^n<=(2*Real.pi*|u|)^n:=by
    gcongr
    exact le_mul_of_one_le_left hu.le hπ
  nlinarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma mellinInv_const_mul (σ:ℝ) (f:ℂ->ℂ) (a:ℂ) (x:ℝ):
    mellinInv σ (fun s=>a*f s) x=a*mellinInv σ f x:=by
  simp [mellinInv,smul_eq_mul,𝔴                ,mul_left_comm,integral_const_mul,mul_assoc]
lemma mellinInv_term_riesz {σ y:ℝ} (hσ:1<=σ) (hy:0<y)
    (a:ℕ->ℂ) (n:ℕ):
    mellinInv σ (fun s=>LSeries.term a s n/(s*(s+1))) y=
      if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y):=by
  by_cases hn:n=0
  · simp [hn,mellinInv]
  rw [if_neg hn]
  have hi:=rieszKernel_mellinInv hσ (mul_pos (𝖉.mpr            (𝓄                  hn)) hy)
  rw [ <-hi]
  simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,𝔴                ]
  rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
  congr 1
  rw [ <-integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [𝔑                 ,Complex.mul_cpow_ofReal_nonneg (𝒨               n) hy.le]
  simp only [𝒳                     ,Complex.cpow_neg]
  ring
lemma riesz_inverse_integrand_norm {σ y:ℝ} (hy:0<y) (a:ℕ->ℂ) (n:ℕ) (t:ℝ):
    ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
      (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖ :=by
  simp only [norm_mul,norm_div,norm_one,𝓈                                   hy, 𝔫             ,𝔚             ,𝓀                ,𝓹             ,𝓢                , 𝔆           ,𝔇           ,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
  ring
lemma riesz_inverse_integrand_summable {σ y:ℝ} (hσ:1<=σ) (hy:0<y)
    (a:ℕ->ℂ) (ha:LSeriesSummable a (σ:ℂ)):
    (∀ n:ℕ,Integrable (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))))∧
    Summable (fun n:ℕ=>∫ t:ℝ, ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):=by
  have hc (n:ℕ):Continuous (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):=by
    have hz (t:ℝ):(σ:ℂ)+t*I≠0:=by
      intro hh;have:=congrArg 𝓚          hh;simp at this;linarith
    have hz1 (t:ℝ):(σ:ℂ)+t*I+1≠0:=by
      intro hh;have:=congrArg 𝓚          hh;simp at this;linarith
    have hd:Continuous (fun t:ℝ=>((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)):=by fun_prop
    have he:Continuous (fun t:ℝ=>-((σ:ℂ)+t*I)):=by fun_prop
    apply (he.const_cpow (.inl (𝔜.mpr                      hy.ne'))).mul
    apply Continuous.div _ hd (fun t=>mul_ne_zero (hz t) (hz1 t))
    by_cases hn:n=0
    · simpa [hn] using (continuous_const:Continuous (fun _t:ℝ=>(0:ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t:ℝ=>(σ:ℂ)+t*I) by fun_prop).const_cpow
          (.inl (𝔦.mpr                hn))
      · intro t;exact Complex.cpow_ne_zero_iff.mpr (.inl (𝔦.mpr                hn))
  have hnorm (n:ℕ):Integrable (fun t:ℝ=> ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):=by
    simp_rw [riesz_inverse_integrand_norm hy]
    exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
  refine ⟨fun n=>(integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n),?_⟩
  simp_rw [riesz_inverse_integrand_norm hy,integral_const_mul]
  exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma mellinInv_LSeries_riesz {σ y:ℝ} (hσ:1<=σ) (hy:0<y)
    (a:ℕ->ℂ) (ha:LSeriesSummable a (σ:ℂ)):
    mellinInv σ (fun s=>LSeries a s/(s*(s+1))) y=
      ∑' n:ℕ,if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y):=by
  obtain ⟨hi,hs⟩:=riesz_inverse_integrand_summable hσ hy a ha
  have he:=integral_tsum_of_summable_integral_norm hi hs
  simp only [mellinInv,smul_eq_mul,𝔴                ]
  simp only [LSeries,<-tsum_div_const,<-tsum_mul_left]
  rw [ <-he,<-tsum_mul_left]
  apply tsum_congr
  intro n
  exact mellinInv_term_riesz hσ hy a n
noncomputable def rieszSum (a:ℕ->ℂ) (x:ℝ):ℂ:=
  ∑ n∈𝒬          0 ⌊x⌋₊,a n*(1-(n:ℂ)/(x:ℂ))
lemma rieszKernel_tsum_eq {x:ℝ} (hx:0<x) (a:ℕ->ℂ):
    (∑' n:ℕ,if n=0 then 0 else a n*rieszKernel ((n:ℝ)*(1/x)))=rieszSum a x:=by
  classical
  rw [tsum_eq_sum (s:=𝒬          0 ⌊x⌋₊)]
  · apply 𝒡                rfl
    intro n hn
    obtain ⟨hn0,hnx⟩:=𝒪.mp              hn
    have hn0':(0:ℝ)<n:=by exact_mod_cast hn0
    have hnx':(n:ℝ)<=x:=(𝕀                hx.le).mp hnx
    have hm0:0<(n:ℝ)*(1/x):=mul_pos hn0' (one_div_pos.mpr hx)
    have hm1:(n:ℝ)*(1/x)<=1:=by rw [mul_one_div];exact (div_le_one hx).mpr hnx'
    rw [if_neg (by omega:n≠0),rieszKernel,
      Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
    push_cast
    ring
  · intro n hn
    by_cases hn0:n=0
    · simp [hn0]
    have hnx:x<(n:ℝ):=by
      have hnot:¬n<=⌊x⌋₊:=by intro h;exact hn (𝒪.mpr              ⟨𝓄                  hn0,h⟩)
      exact lt_of_not_ge (fun h=>hnot ((𝕀                hx.le).mpr h))
    have hm1:¬(n:ℝ)*(1/x)<=1:=by rw [mul_one_div];exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
    rw [if_neg hn0,rieszKernel,
      Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h=>hm1 h.2),mul_zero]
lemma rieszSum_mellinInv {σ x:ℝ} (hσ:1<=σ) (hx:0<x)
    (a:ℕ->ℂ) (ha:LSeriesSummable a (σ:ℂ)):
    mellinInv σ (fun s=>LSeries a s/(s*(s+1))) (1/x)=rieszSum a x:=by
  rw [mellinInv_LSeries_riesz hσ (one_div_pos.mpr hx) a ha,rieszKernel_tsum_eq hx]
open Complex Real Set MeasureTheory Filter Topology
noncomputable def poleRieszKernel (y:ℝ):ℂ:=
  (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*rieszKernel y-rieszKernel y)
lemma hasMellin_poleRieszKernel {s:ℂ} (hs:1<s.re):
    HasMellin poleRieszKernel s (1/((s-1)*s*(s+1))):=by
  have h₀:=hasMellin_rieszKernel (s:=s) (by linarith)
  have h₁:=hasMellin_rieszKernel (s:=s+(-1)) (by simp;linarith)
  have hshift:MellinConvergent (fun t:ℝ=>(t:ℂ)^(-1:ℂ)•rieszKernel t) s:=
    MellinConvergent.cpow_smul.mpr h₁.1
  have hm:=mellin_cpow_smul rieszKernel s (-1)
  have hh:=hasMellin_sub hshift h₀.1
  rw [hm,h₁.2,h₀.2] at hh
  have hhalf:=hasMellin_const_smul hh.1 (1/2:ℂ)
  rw [hh.2] at hhalf
  have he:(1/2:ℂ)•(1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
      1/((s-1)*s*(s+1)):=by
    have hs0:s≠0:=by intro h;simp [h] at hs;norm_num at hs
    have hs1:s-1≠0:=by intro h;have:=congrArg 𝓚          h;simp at this;linarith
    have hs2:s+1≠0:=by intro h;have:=congrArg 𝓚          h;simp at this;linarith
    rw [show s+-1+1=s by ring,<-sub_eq_add_neg]
    simp only [smul_eq_mul]
    field_simp [hs0,hs1,hs2]
    ring
  rw [he] at hhalf
  change HasMellin (fun t:ℝ=>(1/2:ℂ)*((t:ℂ)^(-1:ℂ)*rieszKernel t-rieszKernel t)) s _
  simpa only [smul_eq_mul] using hhalf
lemma poleRieszKernel_continuousAt {y:ℝ} (hy:0<y):
    ContinuousAt poleRieszKernel y:=by
  apply continuousAt_const.mul
  apply ContinuousAt.sub _ (rieszKernel_continuousAt hy)
  apply ContinuousAt.mul _ (rieszKernel_continuousAt hy)
  simp only [𝖁                   ]
  have hr:ContinuousAt (fun t:ℝ=>(t:ℂ)) y:=𝔊.continuousAt                        
  exact hr.inv₀ (𝔜.mpr                      hy.ne')
lemma poleRiesz_verticalIntegrable {σ:ℝ} (hσ:1<σ):
    VerticalIntegrable (fun s:ℂ=>1/((s-1)*s*(s+1))) σ:=by
  have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:=by
    apply mul_ne_zero
    · apply mul_ne_zero
      · intro h;have:=congrArg 𝓚          h;simp at this;linarith
      · intro h;have:=congrArg 𝓚          h;simp at this;linarith
    · intro h;have:=congrArg 𝓚          h;simp at this;linarith
  have hc:Continuous (fun t:ℝ=>1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):=
    continuous_const.div (by fun_prop) hn
  apply ((rieszDenominator_verticalIntegrable hσ.le).norm.const_mul (1/(σ-1))).mono'
    hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_div,norm_one,norm_mul,norm_mul]
  have hl:σ-1<= ‖(σ:ℂ)+t*I-1‖ :=by simpa using 𝒻                  ((σ:ℂ)+t*I-1)
  have hn0:0<‖(σ:ℂ)+t*I-1‖ :=lt_of_lt_of_le (by linarith) hl
  have hh:1/‖(σ:ℂ)+t*I-1‖ <=1/(σ-1):=one_div_le_one_div_of_le (by linarith) hl
  simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
    using mul_le_mul_of_nonneg_right hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma poleRiesz_mellinInv {σ y:ℝ} (hσ:1<σ) (hy:0<y):
    mellinInv σ (fun s:ℂ=>1/((s-1)*s*(s+1))) y=poleRieszKernel y:=by
  have hm (t:ℝ):mellin poleRieszKernel (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)):=
    (hasMellin_poleRieszKernel (by simpa using hσ)).2
  have hf:VerticalIntegrable (mellin poleRieszKernel) σ:=by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact poleRiesz_verticalIntegrable hσ
  rw [ <-mellinInv_mellin_eq σ poleRieszKernel hy
    (hasMellin_poleRieszKernel (by simpa using hσ)).1 hf (poleRieszKernel_continuousAt hy)]
  simp only [mellinInv,hm]
lemma poleRieszKernel_inv {x:ℝ} (hx:1<=x):
    poleRieszKernel (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):=by
  have hx0:0<x:=by linarith
  have hy:0<1/x:=one_div_pos.mpr hx0
  have hy1:1/x<=1:=(div_le_one hx0).mpr hx
  rw [poleRieszKernel,rieszKernel_eq_max hy,max_eq_left (by linarith:0<=1-1/x)]
  simp only [𝖁                   ,𝓐                 ,𝒼                 ,inv_div,div_one, 𝓋                 ,𝕕                 ,𝔑                 ,𝖀                   ]
  have hn:(x:ℂ)≠0:=𝔜.mpr                      hx0.ne'
  field_simp
  ring
lemma mellinInv_integrable {σ y:ℝ} (hy:0<y) {f:ℂ->ℂ}
    (hf:VerticalIntegrable f σ):
    Integrable (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):=by
  have he:Continuous (fun t:ℝ=>-((σ:ℂ)+t*I)):=by fun_prop
  have hc:=he.const_cpow (.inl (𝔜.mpr                      hy.ne'))
  apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with t
  change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖ <=y^(-σ)*‖f ((σ:ℂ)+t*I)‖
  simp only [norm_mul,𝓈                                   hy,𝔫             , 𝔚             ,𝓀                ,𝓹             ,𝓢                ,𝔆           ,𝔇           ,
    mul_zero,zero_mul,sub_self,add_zero,le_refl]
lemma mellinInv_add_of_verticalIntegrable {σ y:ℝ} (hy:0<y) {f g:ℂ->ℂ}
    (hf:VerticalIntegrable f σ) (hg:VerticalIntegrable g σ):
    mellinInv σ (fun s=>f s+g s) y=mellinInv σ f y+mellinInv σ g y:=by
  simp only [mellinInv,smul_eq_mul,𝔴                ,mul_add]
  rw [integral_add (mellinInv_integrable hy hf) (mellinInv_integrable hy hg),mul_add]
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
noncomputable def logRieszVertical {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    (σ t:ℝ):ℂ:=logRiesz (poleRemovedL χ) (σ+2*π*t*I)
lemma logRieszVertical_contDiff {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {σ:ℝ} (hσ:1<=σ):ContDiff ℝ ⊤ (logRieszVertical χ σ):=by
  have h:∀ t:ℝ,AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):=by
    intro t
    apply logRiesz_poleRemoved_analyticAt
    simpa using hσ
  convert vertical_contDiff h using 1
  ext t
  dsimp [logRieszVertical]
  congr 1
  ring
lemma logRieszVertical_iteratedDeriv {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {σ:ℝ} (hσ:1<=σ) (n:ℕ) (t:ℝ):
    iteratedDeriv n (logRieszVertical χ σ) t=
      ((2:ℂ)*π*I)^n*iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+2*π*t*I):=by
  have h:∀ t:ℝ,AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):=by
    intro t
    apply logRiesz_poleRemoved_analyticAt
    simpa using hσ
  have he:logRieszVertical χ σ=(fun t:ℝ=>logRiesz (poleRemovedL χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):=by
    ext t
    dsimp [logRieszVertical]
    congr 1
    ring
  simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (vertical_iteratedDeriv h n) t
lemma logRieszVertical_bound (n:ℕ):
    ∃ D : ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ.IsPrimitive->
      ∀ σ t:ℝ,1<=σ->σ<=2->
        ‖iteratedDeriv n (logRieszVertical χ σ) t‖ <=
          (D*((q:ℝ)+2)^(1/2:ℝ))*decayMajorant t:=by
  obtain ⟨D,hD,hb⟩:=primitive_logRiesz_bound n
  refine ⟨(2*π)^n*D,by positivity,?_⟩
  intro q _ χ hp σ t hσ hσ2
  have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):=by push_cast;ring
  rw [logRieszVertical_iteratedDeriv χ hσ,norm_mul,norm_pow,he]
  have hc: ‖(2:ℂ)*π*I‖=2*π:=by simp [abs_of_pos pi_pos]
  rw [hc]
  have ht:(|2*π*t|+2)^(-(3/2:ℝ))<=decayMajorant t:=by
    dsimp [decayMajorant]
    apply 𝔰                           (by positivity)
    · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
      norm_num
      nlinarith [abs_nonneg t,pi_gt_three]
    · norm_num
  calc
    _ ≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))):=
      mul_le_mul_of_nonneg_left (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
    _<=(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*decayMajorant t):=by gcongr
    _=_:=by ring
lemma logRieszVertical_integrable {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1<=σ) (hσ2:σ<=2) (n:ℕ):
    Integrable (iteratedDeriv n (logRieszVertical χ σ)):=by
  obtain ⟨D,hD,hb⟩:=logRieszVertical_bound n
  exact integrable_of_decay_bound
    ((logRieszVertical_contDiff χ hσ).continuous_iteratedDeriv n (by simp))
    (hb q χ hp σ · hσ hσ2)
lemma logRiesz_mellinInv_bound (n:ℕ):
    ∃ D : ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ.IsPrimitive->
      ∀ σ x:ℝ,1<=σ->σ<=2->1<x->
        ‖mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)‖ <=
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(𝒝        x)^n:=by
  obtain ⟨D,hD,hb⟩:=logRieszVertical_bound n
  let J:ℝ:=∫ t,decayMajorant t
  refine ⟨D*(|J|+1),by dsimp [J];positivity,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have hx0:0<x:=by linarith
  have hlog:0<𝒝        x:=𝕄            hx
  have hi:=logRieszVertical_integrable χ hp hσ hσ2
  have hg:=logRieszVertical_contDiff χ hσ
  have hb':(∫ t, ‖iteratedDeriv n (logRieszVertical χ σ) t‖)<=D*((q:ℝ)+2)^(1/2:ℝ)*J:=
    integral_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
  have hf:=fourierInv_decay hg hi n hb' (u:=𝒝        x) (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul, 𝓈                                   (one_div_pos.mpr hx0)]
  have he:-(𝒝        (1/x))=𝒝        x:=by simp
  rw [he]
  change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (𝒝        x)‖ <=_
  rw [one_div,Real.inv_rpow hx0.le,<-𝒹             hx0.le,neg_neg]
  have hJ:J<= |J|+1:=by linarith [le_abs_self J]
  have hfac:0<=D*((q:ℝ)+2)^(1/2:ℝ):=by positivity
  calc
    _<=x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|𝒝        x|^n):=mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(𝒝        x)^n):=by
      rw [abs_of_pos hlog]
      gcongr
    _=_:=by ring
open Complex Real Set MeasureTheory Filter Topology
noncomputable def primeCoefficients {q:ℕ} (χ:DirichletCharacter ℂ q) (n:ℕ):ℂ:=
  χ (n:ZMod q)*(𝒢                              n:ℂ)
noncomputable def characterMain {q:ℕ} (χ:DirichletCharacter ℂ q):ℂ:=by
  classical
  exact if χ=1 then 1 else 0
lemma characterMain_norm_le {q:ℕ} (χ:DirichletCharacter ℂ q): ‖characterMain χ‖ <=1:=by
  unfold characterMain
  split_ifs<;>norm_num
lemma primeCoefficients_summable {q:ℕ} (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1<s.re):
    LSeriesSummable (primeCoefficients χ) s:=DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma primeCoefficients_norm_le {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (n:ℕ):
    ‖primeCoefficients χ n‖ <=𝒝        n:=by
  rw [primeCoefficients,norm_mul,𝒩                ,𝒦               ,
    abs_of_nonneg 𝒞                                    ]
  exact (mul_le_of_le_one_left 𝒞                                     (χ.norm_le_one _)).trans
    𝒿                                    
lemma primeRiesz_identity {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1<s.re):
    LSeries (primeCoefficients χ) s/(s*(s+1))=
      logRiesz (poleRemovedL χ) s+characterMain χ*(1/((s-1)*s*(s+1))):=by
  have he:=primeLogDerivativeRegular_eq χ hs
  change primeLogDerivativeRegular χ s=LSeries (primeCoefficients χ) s-_ at he
  have hlog:logRiesz (poleRemovedL χ) s=primeLogDerivativeRegular χ s/(s*(s+1)):=rfl
  have hs0:s≠0:=by intro h;simp [h] at hs;norm_num at hs
  have hs1:s-1≠0:=by intro h;have:=congrArg 𝓚          h;simp at this;linarith
  have hs2:s+1≠0:=by intro h;have:=congrArg 𝓚          h;simp at this;linarith
  rw [hlog,he,characterMain]
  split_ifs<;>field_simp<;>ring
lemma logRiesz_verticalIntegrable {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1<=σ) (hσ2:σ<=2):
    VerticalIntegrable (logRiesz (poleRemovedL χ)) σ:=by
  have hπ:(2*π:ℝ)≠0:=by positivity
  have hi:=(logRieszVertical_integrable χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
  simp only [iteratedDeriv_zero] at hi
  have he:(fun t:ℝ=>logRieszVertical χ σ ((2*π)⁻¹*t))=
      (fun t:ℝ=>logRiesz (poleRemovedL χ) (σ+t*I)):=by
    ext t
    dsimp [logRieszVertical]
    congr 1
    push_cast
    field_simp
  rwa [he] at hi
lemma primeRiesz_mellinInv {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    (hp:χ.IsPrimitive) {σ x:ℝ} (hσ:1<σ) (hσ2:σ<=2) (hx:0<x):
    mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)=
      rieszSum (primeCoefficients χ) x-characterMain χ*poleRieszKernel (1/x):=by
  have he :rieszSum (primeCoefficients χ) x=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*poleRieszKernel (1/x):=by
    rw [ <-rieszSum_mellinInv hσ.le hx _ (primeCoefficients_summable χ (by simpa using hσ))]
    calc
      _ = mellinInv σ (fun s=>logRiesz (poleRemovedL χ) s+
          characterMain χ*(1/((s-1)*s*(s+1)))) (1/x):=by
        unfold mellinInv
        congr 1
        apply integral_congr_ae
        filter_upwards [] with t
        rw [primeRiesz_identity χ (by simpa using hσ)]
      _ = mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+
          mellinInv σ (fun s=>characterMain χ*(1/((s-1)*s*(s+1)))) (1/x):=
        mellinInv_add_of_verticalIntegrable (one_div_pos.mpr hx)
          (logRiesz_verticalIntegrable χ hp hσ.le hσ2) ((poleRiesz_verticalIntegrable hσ).const_mul _)
      _=_:=by rw [mellinInv_const_mul,poleRiesz_mellinInv hσ (one_div_pos.mpr hx)]
  linear_combination-he
lemma primeRiesz_error_bound (n:ℕ):
    ∃ D : ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ.IsPrimitive->
      ∀ σ x:ℝ,1<σ->σ<=2->1<x->
        ‖rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2‖ <=
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(𝒝        x)^n+1:=by
  obtain ⟨D,hD,hb⟩:=logRiesz_mellinInv_bound n
  refine ⟨D,hD,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have he:=primeRiesz_mellinInv χ hp hσ hσ2 (by linarith:0<x)
  rw [poleRieszKernel_inv hx.le] at he
  have he':rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*((-1+1/(2*x):ℝ):ℂ):=by
    push_cast at he ⊢
    linear_combination-he
  rw [he']
  apply (norm_add_le _ _).trans
  apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
  rw [norm_mul,𝒩                ,𝒦               ]
  have ht: |-1+1/(2*x)| <=1:=by
    rw [abs_le]
    have hx0:0<x:=by linarith
    have ht0:0<=1/(2*x):=by positivity
    have ht1:1/(2*x)<=1:=(div_le_one (by positivity)).mpr (by linarith)
    constructor<;>linarith
  exact (mul_le_mul (characterMain_norm_le χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
noncomputable def weightedPrefix (a:ℕ->ℂ) (x:ℝ):ℂ:=
  ∑ n∈𝒬          0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n
lemma weightedPrefix_difference {x h:ℝ} (hh:0<=h) (a:ℕ->ℂ):
    weightedPrefix a (x+h)-weightedPrefix a x=
      (h:ℂ)*(∑ n∈𝒬          0 ⌊x⌋₊,a n)+
      ∑ n∈𝒬          ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n:=by
  classical
  have hfloor:⌊x⌋₊<=⌊x+h⌋₊:=Ĥ              (by linarith)
  have he:𝒬          0 ⌊x+h⌋₊=𝒬          0 ⌊x⌋₊∪𝒬          ⌊x⌋₊ ⌊x+h⌋₊:=by
    ext n
    simp only [𝒪             ,𝕦               ]
    omega
  have hd:Disjoint (𝒬          0 ⌊x⌋₊) (𝒬          ⌊x⌋₊ ⌊x+h⌋₊):=by
    rw [𝕏                   ]
    intro n h₁ h₂
    simp only [𝒪             ] at h₁ h₂
    omega
  unfold weightedPrefix
  rw [he,𝖘                hd]
  have hs:(∑ n∈𝒬          0 ⌊x⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n)=
      (h:ℂ)*(∑ n∈𝒬          0 ⌊x⌋₊,a n)+
      ∑ n∈𝒬          0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n:=by
    rw [𝒲             ,<-𝓥                     ]
    apply 𝒡                rfl
    intro n _
    push_cast
    ring
  rw [hs]
  ring
lemma weightedPrefix_tail_bound {x h L:ℝ} (hx:0<=x) (hh:0<=h) (hL:0<=L)
    (a:ℕ->ℂ) (ha:∀ n∈𝒬          ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖ <=L):
    ‖∑ n∈𝒬          ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n‖ <=(h+1)*(h*L):=by
  have hfloor:⌊x⌋₊<=⌊x+h⌋₊:=Ĥ              (by linarith)
  have hn (n:ℕ) (hn:n∈𝒬          ⌊x⌋₊ ⌊x+h⌋₊):
      0<=x+h-(n:ℝ)∧x+h-(n:ℝ)<=h:=by
    obtain ⟨h₁,h₂⟩:=𝒪.mp              hn
    have hlo:x<(n:ℝ):=by
      have hn':(⌊x⌋₊:ℝ)+1<=n:=by exact_mod_cast h₁
      linarith [𝓒                    x]
    have hup:(n:ℝ)<=x+h:=(𝕀                (by linarith)).mp h₂
    constructor<;>linarith
  have hc:((𝒬          ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)<=h+1:=by
    rw [𝖊           ,𝔡            hfloor]
    have hlo:=𝓒                    x
    have hup:=𝓰            (by linarith:0<=x+h)
    linarith
  calc
    _<=∑ n∈𝒬          ⌊x⌋₊ ⌊x+h⌋₊, ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖ :=norm_sum_le _ _
    _ ≤∑ _n∈𝒬          ⌊x⌋₊ ⌊x+h⌋₊,h*L:=by
      apply 𝒧                
      intro n hn'
      rw [norm_mul,𝒩                ,𝒦               ,abs_of_nonneg (hn n hn').1]
      exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
    _=((𝒬          ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L):=by simp
    _<=_:=mul_le_mul_of_nonneg_right hc (mul_nonneg hh hL)
lemma prefix_unsmoothing {x h L:ℝ} (hx:0<=x) (hh:0<h) (hL:0<=L)
    (a:ℕ->ℂ) (δ:ℂ) (ha:∀ n∈𝒬          ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖ <=L):
    ‖(∑ n∈𝒬          0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ <=
      (‖weightedPrefix a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
        ‖weightedPrefix a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:=by
  let T:=∑ n∈𝒬          ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n
  let E (y:ℝ):=weightedPrefix a y-δ*(y:ℂ)^2/2
  have he:(h:ℂ)*((∑ n∈𝒬          0 ⌊x⌋₊,a n)-δ*(x:ℂ))=
      (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:=by
    have hd:=weightedPrefix_difference (x:=x) hh.le a
    change weightedPrefix a (x+h)-weightedPrefix a x=_+T at hd
    dsimp [E]
    push_cast
    linear_combination-hd
  have hn :h*‖(∑ n∈𝒬          0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ <=
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by
    calc
      _ = ‖(h:ℂ)*((∑ n∈𝒬          0 ⌊x⌋₊,a n)-δ*(x:ℂ))‖ :=by
        rw [norm_mul,𝒩                ,𝒦               ,abs_of_pos hh]
      _= ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖ :=congrArg norm he
      _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by
        have hT: ‖T‖ <=(h+1)*(h*L):=weightedPrefix_tail_bound hx hh.le hL a ha
        have hδ: ‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:=by
          simp [norm_pow,𝒩                ,𝒦               ,abs_of_pos hh]
        rw [hδ]
        exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
  have hd:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by field_simp
  dsimp [E] at hn hd
  apply (mul_le_mul_iff_left₀ hh).mp
  rw [mul_comm _ h,mul_comm _ h,hd]
  exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma weightedPrefix_eq_mul_rieszSum (a:ℕ->ℂ) {x:ℝ} (hx:0<x):
    weightedPrefix a x=(x:ℂ)*rieszSum a x:=by
  unfold weightedPrefix rieszSum
  rw [𝒲             ]
  apply 𝒡                rfl
  intro n hn
  have hx0:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
  push_cast
  field_simp
lemma rpow_one_add_inv_log {x:ℝ} (hx:1<x):
    x^(1+1/𝒝        x)=𝔾        1*x:=by
  have hx0:0<x:=by linarith
  have hlog:𝒝        x≠0:=(𝕄            hx).ne'
  rw [𝓙             hx0,𝔒            ,𝔈                    hx0]
  rw [mul_one_div_cancel hlog]
  ring
lemma primeWeighted_error_bound (a:ℝ):
    ∃ D : ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ.IsPrimitive->
      ∀ x :ℝ,1<x->1<=𝒝        x->
        ‖weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2‖ <=
          D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(𝒝        x)^(-a)+x:=by
  obtain ⟨D,hD,hb⟩:=primeRiesz_error_bound ⌈a⌉₊
  refine ⟨D*𝔾        1,by positivity,?_⟩
  intro q _ χ hp x hx hL
  have hx0:0<x:=by linarith
  have hlog:0<𝒝        x:=𝕄            hx
  have hσ:1<1+1/𝒝        x:=by linarith [one_div_pos.mpr hlog]
  have hσ2:1+1/𝒝        x<=2:=by
    have:1/𝒝        x<=1:=(div_le_one hlog).mpr hL
    linarith
  have he:weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2=
      (x:ℂ)*(rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2):=by
    rw [weightedPrefix_eq_mul_rieszSum _ hx0]
    ring
  rw [he,norm_mul,𝒩                ,𝒦               ,abs_of_pos hx0]
  calc
    _ ≤x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/𝒝        x)/(𝒝        x)^⌈a⌉₊+1):=
      mul_le_mul_of_nonneg_left (hb q χ hp _ x hσ hσ2 hx) hx0.le
    _ =D*𝔾        1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(𝒝        x)^(-(⌈a⌉₊:ℝ))+x:=by
      rw [rpow_one_add_inv_log hx,𝒹             hlog.le,𝓏                ]
      ring
    _ ≤_:=by
      have hn:a<=(⌈a⌉₊:ℝ):=𝔌           a
      gcongr
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
lemma primeCharacterError_log_bound (A B:ℝ) (hA:0<A) (hB:0<B):
    ∃ M :ℝ,0<M∧∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ.IsPrimitive->
      ∀ x:ℝ,2<=x->1<=𝒝        x->(𝒝        x)^(2*A+2)<=x->
        (q:ℝ)<=(𝒝        x)^B->
        ‖primeCharacterError x χ‖ <=M*x*(𝒝        x)^(-A):=by
  obtain ⟨D,hD,hb⟩:=primeWeighted_error_bound (B+2*A+2)
  refine ⟨15*D+8,by positivity,?_⟩
  intro q _ χ hp x hx hL hpower hq
  let L:=𝒝        x
  let K:=A+2
  let a:=B+2*A+2
  let Q:=((q:ℝ)+2)^(1/2:ℝ)
  let h:=x/L^K
  have hx0:0<x:=by linarith
  have hx1:1<x:=by linarith
  have hL0:0<L:=lt_of_lt_of_le zero_lt_one hL
  have hK:0<K:=by dsimp [K];linarith
  have ha:0<a:=by dsimp [a];linarith
  have hpK:0<L^K:=𝓜                    hL0 _
  have hh0:0<h:=div_pos hx0 hpK
  have hK1:1<=L^K:=𝓌                hL hK.le
  have hhx:h<=x:=(div_le_self hx0.le hK1)
  have hKh:L^K<=x:=by
    apply (𝒵                                hL (show K<=2*A+2 by dsimp [K];linarith)).trans
    exact hpower
  have hh1:1<=h:=(le_div_iff₀ hpK).mpr (by simpa using hKh)
  have hyx:x<=x+h:=by linarith
  have hy:1<x+h:=by linarith
  have hy2:x+h<=2*x:=by linarith
  have hLy:L<=𝒝        (x+h):=𝒸               hx0 hyx
  have hLy1:1<=𝒝        (x+h):=hL.trans hLy
  have hLy2:𝒝        (x+h)<=2*L:=by
    calc
      _<=𝒝        (x^2):=𝒸               (by linarith) (by nlinarith)
      _=_:=by rw [𝓶           ];rfl
  have hQ0:0<=Q:=by dsimp [Q];positivity
  have hQ:Q<=3*L^B:=by
    have hq2:1<=(q:ℝ)+2:=by have:=𝒨               (α:=ℝ) q;linarith
    have hqpow:Q<=(q:ℝ)+2:=by
      simpa only [𝔒            ] using 𝒵                                hq2 (show (1/2:ℝ)<=1 by norm_num)
    have hLB:1<=L^B:=𝓌                hL hB.le
    linarith
  let E (y:ℝ):= ‖weightedPrefix (primeCoefficients χ) y-characterMain χ*(y:ℂ)^2/2‖
  have hEx:E x<=D*Q*x^2*L^(-a)+x:=hb q χ hp x hx1 hL
  have hEy:E (x+h)<=4*D*Q*x^2*L^(-a)+2*x:=by
    calc
      _<=D*Q*(x+h)^2*(𝒝        (x+h))^(-a)+(x+h):=hb q χ hp (x+h) hy hLy1
      _ ≤D*Q*(2*x)^2*L^(-a)+2*x:=by
        apply add_le_add _ hy2
        apply mul_le_mul _ (𝔰                           hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
        gcongr
      _=_:=by ring
  have hcoeff (n:ℕ) (hn:n∈𝒬          ⌊x⌋₊ ⌊x+h⌋₊):
      ‖primeCoefficients χ n‖ <=2*L:=by
    have hn0:0<(n:ℝ):=by exact_mod_cast (show 0<n by have:=(𝒪.mp              hn).1;omega)
    have hnx:(n:ℝ)<=x+h:=(𝕀                (by linarith:0<=x+h)).mp (𝒪.mp              hn).2
    exact (primeCoefficients_norm_le χ n).trans ((𝒸               hn0 hnx).trans hLy2)
  have heq:primeCharacterError x χ=
      (∑ n∈𝒬          0 ⌊x⌋₊,primeCoefficients χ n)-characterMain χ*(x:ℂ):=by
    classical
    simp only [primeCharacterError,primeCharacterPrefix,primeCoefficients,characterMain]
    split_ifs<;>simp
  rw [heq]
  have hu:=prefix_unsmoothing hx0.le hh0 (show 0<=2*L by positivity)
    (primeCoefficients χ) (characterMain χ) hcoeff
  change _<=(E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 at hu
  have hδ: ‖characterMain χ‖*h/2<=h:=by
    have:=mul_le_mul_of_nonneg_right (characterMain_norm_le χ) hh0.le
    linarith
  have htail:(h+1)*(2*L)<=4*h*L:=by nlinarith
  have herr :(E (x+h)+E x)/h<=15*D*x*L^(-A)+3*x*L^(-A):=by
    calc
      _ ≤(5*D*Q*x^2*L^(-a)+3*x)/h:=by
        apply div_le_div_of_nonneg_right _ hh0.le
        linarith
      _<=(5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:=by gcongr
      _=(15*D*L^B*x^2*L^(-a)+3*x)/h:=by ring
      _ = 15*D*x*L^(-A)+3*L^K:=by
        dsimp [h]
        rw [div_eq_mul_inv,inv_div]
        have hr:L^B*L^(-a)*L^K=L^(-A):=by
          rw [ <-𝓙             hL0,<-𝓙             hL0]
          congr 1
          dsimp [a,K]
          ring
        field_simp
        linear_combination 15*D*x*hr
      _ ≤ _ :=by
        have ht:L^K<=x*L^(-A):=by
          calc
            _=L^(2*A+2)*L^(-A):=by rw [ <-𝓙             hL0];congr 1;dsimp [K];ring
            _<=_:=mul_le_mul_of_nonneg_right hpower (by positivity)
        nlinarith [ht]
  have hsmall:h<=x*L^(-A):=by
    dsimp [h]
    rw [div_eq_mul_inv,<-𝒹             hL0.le]
    exact mul_le_mul_of_nonneg_left
      (𝒵                                hL (show-K<=-A by dsimp [K];linarith)) hx0.le
  have htail':4*h*L<=4*x*L^(-A):=by
    calc
      _ =4*x*L^(1-K):=by
        dsimp [h]
        rw [div_eq_mul_inv,Real.rpow_sub hL0,𝔒            ]
        ring
      _ ≤_:=mul_le_mul_of_nonneg_left
        (𝒵                                hL (show 1-K<=-A by dsimp [K];linarith)) (by positivity)
  calc
    _<=(E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2:=hu
    _ ≤(15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A):=
      add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
    _=_:=by ring
theorem siegelWalfisz:SiegelWalfisz:=by
  intro A B hA hB
  obtain ⟨M,hM,hb⟩:=primeCharacterError_log_bound A B hA hB
  have hevent:∀ᶠ x:ℝ in atTop,2<=x∧1<=𝒝        x∧(𝒝        x)^(2*A+2)<=x:=by
    filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (𝔾        1),
      eventually_log_rpow_le_rpow (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx hex hp
    refine ⟨hx,?_,by simpa only [𝔒            ] using hp⟩
    rw [ <-Real.log_exp (1:ℝ)]
    exact 𝒸               (Real.exp_pos _) hex
  obtain ⟨x₀,hx₀⟩:=eventually_atTop.mp hevent
  refine ⟨M,hM,max x₀ 2,by have:=le_max_right x₀ (2:ℝ);linarith,?_⟩
  intro x hx d hd hdlog χ hχ
  let:NeZero d:=⟨ne_of_gt hd⟩
  obtain ⟨hx2,hlog,hpower⟩:=hx₀ x ((le_max_left _ _).trans hx)
  exact hb d χ hχ x hx2 hlog hpower hdlog
end LargePrimeGaps
end OAI
end
namespace C1.A284049
open scoped Classical
theorem real_character_input:RealPrimitiveMangoldtEstimate:=by
  obtain ⟨M,hM,x₀,hx₀,hSW⟩:=
    OAI.LargePrimeGaps.siegelWalfisz 240 40 (by norm_num) (by norm_num)
  refine ⟨M,hM,x₀,hx₀,?_⟩
  intro x hx d hd hdlog χ hχ
  have hinterval:𝒬          0 ⌊x⌋₊=𝒥          1 ⌊x⌋₊:=by
    ext n
    simp only [𝒪             ,𝒤             ]
    omega
  simpa only [OAI.LargePrimeGaps.primeCharacterError,OAI.LargePrimeGaps.primeCharacterPrefix,
    hinterval,twistedMangoldtPrefix] using hSW x hx d hd hdlog χ hχ
end C1.A284049
end
section
namespace WCS452479
open C1.A284049
open MeasureTheory AddCircle
open scoped ComplexConjugate ArithmeticFunction.vonMangoldt
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
noncomputable def trigSum2 (S:Finset ℤ) (w:ℤ->ℝ) (t:Torus):ℂ:=
  ∑ i∈S,(w i:ℂ)*fourier (2*i) t
theorem continuous_trigSum2 (S:Finset ℤ) (w:ℤ->ℝ):Continuous (trigSum2 S w):=
  continuous_finsetSum S fun i _=>continuous_const.mul (map_continuous (fourier (2*i)))
theorem trigSum2_eq (S:Finset ℤ) (w:ℤ->ℝ) (t:Torus):
    trigSum2 S w t=trigSum S w ((2:ℕ)•t):=by
  unfold trigSum2 trigSum
  refine 𝒡                rfl fun i _=>?_
  congr 1
  rw [fourier_apply,fourier_apply,<-natCast_zsmul,smul_smul]
  congr 2
  push_cast
  ring
theorem fourierCoeff_triple (A B C:Finset ℤ) (w v u:ℤ->ℝ) (d:ℤ):
    fourierCoeff (fun t:Torus=>trigSum A w t*trigSum B v t*conj (trigSum2 C u t)) d=
      ∑ a∈A,∑ b∈B,∑ c∈C,
        if a+b-2*c=d then ((w a:ℂ)*(v b:ℂ)*(u c:ℂ)) else 0:=by
  let f (a b c:ℤ) (t:Torus):ℂ:=((w a:ℂ)*(v b:ℂ)*(u c:ℂ))*fourier (a+b-2*c) t
  have hmul:(fun t:Torus=>trigSum A w t*trigSum B v t*conj (trigSum2 C u t))=
      ∑ a∈A,∑ b∈B,∑ c∈C,f a b c:=by
    funext t
    simp only [trigSum,trigSum2,map_sum,map_mul,𝔍                  ,𝓺               ]
    rw [Finset.sum_mul_sum,𝓑             ]
    refine 𝒡                rfl fun a _=>?_
    rw [𝓑             ]
    refine 𝒡                rfl fun b _=>?_
    rw [𝒲             ]
    refine 𝒡                rfl fun c _=>?_
    simp only [f,sub_eq_add_neg,fourier_add,fourier_neg]
    ring
  have hf (a b c:ℤ):Integrable (f a b c) haarAddCircle:=
    (continuous_const.mul (map_continuous (fourier (a+b-2*c)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hmul,fourierCoeff.sum A _ (fun a _=>integrable_finsetSum' B
      (fun b _=>integrable_finsetSum' C (fun c _=>hf a b c)))]
  rw [𝓺               ]
  refine 𝒡                rfl fun a _=>?_
  rw [fourierCoeff.sum B _ (fun b _=>integrable_finsetSum' C (fun c _=>hf a b c))]
  rw [𝓺               ]
  refine 𝒡                rfl fun b _=>?_
  rw [fourierCoeff.sum C _ (fun c _=>hf a b c)]
  rw [𝓺               ]
  refine 𝒡                rfl fun c _=>?_
  change fourierCoeff (fun t:Torus=>((w a:ℂ)*(v b:ℂ)*(u c:ℂ))*
    fourier (a+b-2*c) t) d=_
  rw [fourierCoeff.const_mul,fourierCoeff_fourier]
  by_cases h:a+b-2*c=d
  · simp [Pi.single,h]
  · simp [Pi.single,h,Ne.symm h]
noncomputable def ioc (u v:ℕ):Finset ℤ:=𝒬          (u:ℤ) (v:ℤ)
noncomputable def triCount (u₁ u₂ v₁ v₂:ℕ):ℝ:=
  ∑ a∈ioc u₁ u₂,∑ b∈ioc v₁ v₂,
    if 2∣a+b then Λ a.toNat*Λ b.toNat*Λ ((a+b)/2).toNat else 0
noncomputable def evenCount (u₁ u₂ v₁ v₂:ℕ):ℝ:=
  ∑ a∈ioc u₁ u₂,∑ b∈ioc v₁ v₂,if 2∣a+b then (1:ℝ) else 0
theorem sum_doubled_eq (T:ℕ) (u:ℤ->ℝ) {a b:ℤ} (ha:0<a) (hb:0<b)
    (haT:a<=T) (hbT:b<=T):
    (∑ c∈𝒥          (1:ℤ) (T:ℤ),if a+b-2*c=0 then (u c:ℂ) else 0)=
      if 2∣a+b then (u ((a+b)/2):ℂ) else 0:=by
  by_cases h2:2∣a+b
  · rw [if_pos h2]
    obtain ⟨m,hm⟩:=h2
    have hmem:m∈𝒥          (1:ℤ) (T:ℤ):=𝒤.mpr              ⟨by omega,by omega⟩
    rw [𝔅                    m]
    · rw [if_pos (by omega),hm,𝔖                        _ (by norm_num)]
    · intro c _ hc
      rw [if_neg (by omega)]
    · exact fun h=>(h hmem).elim
  · rw [if_neg h2]
    apply 𝔓                 
    intro c _
    rw [if_neg]
    intro h
    exact h2 ⟨c,by omega⟩
end WCS452479
end
section
namespace WCS452479
open C1.A284049
open MeasureTheory AddCircle Set Filter
open scoped ComplexConjugate ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
theorem log_at_least_half_index {k N:ℕ} (hk:2<=k) (hN:2^(k+1)<=N):
    2*((k:ℝ)+2)/4<=𝒝        (N:ℝ):=by
  have hlog₂:(0.69:ℝ)<=𝒝        2:=by
    have:=Real.log_two_gt_d9
    linarith
  have hcast:(2:ℝ)^(k+1)<=(N:ℝ):=by
    have h:((2^(k+1):ℕ):ℝ)<=(N:ℝ):=𝓅.mpr           hN
    simpa only [𝓆           ,𝒴             ] using h
  have hk':(2:ℝ)<=k:=by exact_mod_cast hk
  calc
    _ ≤((k+1:ℕ):ℝ)*0.69:=by
      push_cast
      linarith
    _<=((k+1:ℕ):ℝ)*𝒝        2:=mul_le_mul_of_nonneg_left hlog₂ (𝒨               _)
    _=𝒝        ((2:ℝ)^(k+1)):=(𝓶            _ _).symm
    _<=_:=𝒸               (by positivity) hcast
theorem prefixEstimate_at_scale2 (k N₀ Q:ℕ) (C:ℝ) (hC:0<=C) (hk:2<=k)
    (hH:16<=(k:ℝ)+2)
    (hcoef:4*C*(4:ℝ)^240<=(k:ℝ)+2)
    (hlarge:16*(2*((k:ℝ)+2))^222<=(4:ℝ)^(k+1))
    (hsub:3*((k:ℝ)+2)^181<=(2:ℝ)^(k+1))
    (hthreshold:(N₀:ℝ)<=(2:ℝ)^(k+1))
    (hQreal:(Q:ℝ)<=2*((k:ℝ)+2)^20)
    (hprim:∀ N≥N₀,∀ d:ℕ,0<d->(d:ℝ)<=𝒝        (N:ℝ)^40->
      ∀ χ:DirichletCharacter ℂ d,χ.IsPrimitive->
        ‖twistedMangoldtError N χ‖ <=C*(N:ℝ)/𝒝        (N:ℝ)^240):
    ∀ i ∈primeArcIndices Q,∀ N≤2*4^(k+1),
      ‖mangoldtSum N (primeArcCenter i)-(primeArcWeight i.1:ℂ)*(N:ℂ)‖ <=
        (4:ℝ)^(k+1)/((k:ℝ)+2)^180:=by
  rintro ⟨q,a⟩ hi N hN
  obtain ⟨hq₀,hqQ,haC⟩:=primeArcIndex_bounds (Q:=Q) (q:=q) (a:=a) hi
  let H:=(k:ℝ)+2
  let H':=2*((k:ℝ)+2)
  let Z:=(2:ℝ)^(k+1)
  let X:=(4:ℝ)^(k+1)
  obtain ⟨hcount,hlogN⟩:=log_and_count_at_scale k N hN
  have hZsq:Z^2=X:=by
    dsimp [Z,X]
    rw [ <-pow_mul,mul_comm (k+1) 2,pow_mul]
    norm_num
  have hHpos:0<H:=by dsimp [H];positivity
  by_cases hsubN:N<=2^(k+1)
  · have hNZ:(N:ℝ)<=Z:=by
      have hc:(N:ℝ)<=((2^(k+1):ℕ):ℝ):=𝓅.mpr           hsubN
      simpa only [Z,𝓆           ,𝒴             ] using hc
    have hH₁:1<=H:=(show (1:ℝ)<=16 by norm_num).trans hH
    have hZn:0<=Z:=pow_nonneg (by norm_num) _
    have hs:=rational_prefix_small_at_scale (N:=N) (q:=q) (a:=a) (H:=H) (Z:=Z)
      hH₁ hZn hq₀ hNZ hlogN hsub
    rw [hZsq] at hs
    exact hs
  · have hZN:(2:ℕ)^(k+1)<=N:=(lt_of_not_ge hsubN).le
    have hNpos:0<N:=(pow_pos (by decide:0<(2:ℕ)) (k+1)).trans_le hZN
    have hN₀N:N₀<=N:=by
      have hZn:((2^(k+1):ℕ):ℝ)=Z:=by simp only [Z,𝓆           ,𝒴             ]
      have hc:(N₀:ℝ)<=((2^(k+1):ℕ):ℝ):=by rw [hZn];exact hthreshold
      exact (𝓅.mp           hc).trans hZN
    have hNX:(N:ℝ)<=2*X:=by
      have hc:(N:ℝ)<=((2*4^(k+1):ℕ):ℝ):=𝓅.mpr           hN
      simpa only [X,𝓂           ,𝓆           ,𝒴             ] using hc
    have hXp:0<X:=pow_pos (by norm_num) _
    have hH':16<=H':=by dsimp [H'];linarith
    have hcoef':4*C*(4:ℝ)^240<=H':=by dsimp [H'];linarith
    have hqH:(q:ℝ)<=H'^20:=by
      have h1:(q:ℝ)<=2*H^20:=(𝓅.mpr           hqQ).trans hQreal
      have h2:2*H^20<=H'^20:=by
        have e:H'^20=2^20*H^20:=mul_pow _ _ _
        rw [e]
        have:(0:ℝ)<=H^20:=by positivity
        have:(2:ℝ)<=2^20:=by norm_num
        nlinarith
      exact h1.trans h2
    have hlog₀:H'/4<=𝒝        (N:ℝ):=log_at_least_half_index hk hZN
    have hlog₁:𝒝        (N:ℝ)<=2*H':=by dsimp [H'];linarith
    have hcount':(Nat.log 2 N:ℝ)+1<=2*H':=by dsimp [H'];linarith
    have h:=rational_prefix_large_of_primitive (N₀:=N₀) (N:=N) (q:=q) (a:=a) (H:=H')
      (X:=X) hH' hXp hC hcoef' hlarge hNpos hN₀N hNX hq₀ haC hqH hlog₀ hlog₁ hcount' hprim
    refine h.trans ?_
    apply div_le_div_of_nonneg_left hXp.le (by positivity)
    apply pow_le_pow_left₀ hHpos.le
    dsimp [H',H]
    linarith
theorem eventually_prefixEstimates2:
    ∀ᶠ k:ℕ in atTop,∀ i∈primeArcIndices (2*arcDenominatorCutoff k),
      ∀ n ≤2*4^(k+1),
        ‖mangoldtSum n (primeArcCenter i)-(primeArcWeight i.1:ℂ)*(n:ℂ)‖ <=
          (4:ℝ)^(k+1)/((k:ℝ)+2)^180:=by
  obtain ⟨C,hC,N₀,hprim⟩:=primitiveMangoldtEstimate_of_real real_character_input
  let C₀:=max (16:ℝ) (4*C*(4:ℝ)^240)
  let K:=⌈C₀⌉₊
  have hpoly:=eventually_indexPow_le_scale 222 (16*2^222) (by norm_num)
  have hsmall:=eventually_indexPow_le_exp 181 3 (by norm_num) (by norm_num:(1:ℝ)<2)
  have hN₀:=eventually_indexPow_le_exp 0 (N₀:ℝ) (𝒨               _) (by norm_num:(1:ℝ)<2)
  filter_upwards [eventually_ge_atTop (max K 2),hpoly,hsmall,hN₀] with k hk hlarge hsub hthreshold
  have hkK:K<=k:=(le_max_left _ _).trans hk
  have hk2:2<=k:=(le_max_right _ _).trans hk
  have hkR:(K:ℝ)<=(k:ℝ):=𝓅.mpr           hkK
  have hHC:C₀<=(k:ℝ)+2:=(𝔌           C₀).trans
    (hkR.trans (le_add_of_nonneg_right (by norm_num:(0:ℝ)<=2)))
  have hH:16<=(k:ℝ)+2:=(le_max_left _ _).trans hHC
  have hcoef:4*C*(4:ℝ)^240<=(k:ℝ)+2:=(le_max_right _ _).trans hHC
  have hth:(N₀:ℝ)<=(2:ℝ)^(k+1):=by simpa only [pow_zero,mul_one] using hthreshold
  have hlarge':16*(2*((k:ℝ)+2))^222<=(4:ℝ)^(k+1):=by
    rw [mul_pow,<-mul_assoc];exact hlarge
  have hQreal:((2*arcDenominatorCutoff k:ℕ):ℝ)<=2*((k:ℝ)+2)^20:=by
    simp only [arcDenominatorCutoff,𝓂           ,𝓆           ,𝓱           ,𝒴             ,le_refl]
  exact prefixEstimate_at_scale2 k N₀ (2*arcDenominatorCutoff k) C hC hk2 hH hcoef hlarge' hsub hth
    hQreal hprim
theorem exists_primeArcCenter_of_rat' {Q:ℕ} {a:ℚ} (ha:a.den<=Q):
    ∃ i∈primeArcIndices Q,primeArcCenter i=((a:ℝ):Torus)∧i.1=a.den:=by
  let b:=𝖃         a
  let i:Σ _:ℕ,ℕ:=⟨b.den,b.num.natAbs⟩
  have hden:b.den=a.den:=Ė                a
  have hnum:0<=b.num:=ġ.mpr              (Ě                a)
  have hbnum:(b.num.natAbs:ℝ)=(b.num:ℝ):=by
    simpa only [𝓡               ] using congrArg (fun n:ℤ=>(n:ℝ)) (𝖕                    hnum)
  have hb:(b:ℝ)=(b.num.natAbs:ℝ)/b.den:=by
    rw [𝔲           ,hbnum]
  have hb₁:(b:ℝ)<1:=by exact_mod_cast ě                a
  have hbden:(0:ℝ)<b.den:=by exact_mod_cast b.den_pos
  have hab:b.num.natAbs<b.den:=by
    rw [hb,div_lt_one hbden] at hb₁
    exact_mod_cast hb₁
  have hle:i.1<=Q:=by
    change b.den<=Q
    rwa [hden]
  refine ⟨i,𝓮.mpr                ⟨𝒤.mpr              ⟨b.den_pos,hle⟩,
    𝒠.mpr                 ⟨𝒰.mpr                hab,b.reduced⟩⟩,?_,hden⟩
  change (((b.num.natAbs:ℝ)/b.den:ℝ):Torus)=_
  rw [ <-hb]
  have hcast:(b:ℝ)=(a:ℝ)-(⌊a⌋:ℤ):=by
    simp only [b,𝖃        ,ĩ           ,ė               ]
  have hfloor:(((⌊a⌋:ℤ):ℝ):Torus)=0:=
    (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨⌊a⌋,by simp [zsmul_eq_mul]⟩
  rw [hcast,AddCircle.coe_sub,hfloor,sub_zero]
def halfDen (q:ℕ):ℕ:=q/Nat.gcd q 2
theorem den_two_mul_div {q r:ℕ} (hq:0<q) (hr:r.Coprime q):
    ((2*r:ℚ)/q).den=halfDen q:=by
  rcases 𝕰               q with ⟨m,hm⟩ | hodd
  ·
    have hm0:0< m:=by omega
    have hrm:r.Coprime m:=Ķ                             ⟨2,by omega⟩ hr
    have hgcd:Nat.gcd q 2=2:=by
      rw [hm,<-two_mul];exact ę                (dvd_mul_right 2 m)
    have hval:((2*r:ℚ)/q)=(r:ℚ)/(m:ℚ):=by
      rw [hm];push_cast;field_simp;ring
    rw [hval,halfDen,hgcd,show q/2=m by omega]
    have:=𝕻                         (a:=(r:ℤ)) (b:=(m:ℤ)) (by exact_mod_cast hm0)
      (by simpa [𝕢                 ] using hrm)
    simpa using this
  · have hgcd:Nat.gcd q 2=1:=by
      rcases hodd with ⟨m,hm⟩
      rw [hm];simp [Ī           ,𝕵                          ]
    have hcop:(2*r).Coprime q:=ĵ               (ĳ                (by
      rw [𝕪               ,Nat.Prime.coprime_iff_not_dvd 𝕝            ]
      exact Nat.odd_iff.mp hodd |>fun h=>by omega)) hr
    rw [halfDen,hgcd,ı          ]
    have hcop':(((2*r:ℕ):ℤ)).natAbs.Coprime ((q:ℤ)).natAbs:=by
      rw [𝕢                 ,𝕢                 ];exact hcop
    have h:=𝕻                         (a:=((2*r:ℕ):ℤ)) (b:=(q:ℤ))
      (by exact_mod_cast hq) hcop'
    have h2:((2*r:ℚ)/q)=((((2*r:ℕ):ℤ):ℚ)/((q:ℤ):ℚ)):=by push_cast;ring
    rw [h2];exact_mod_cast h
theorem halfDen_le (q:ℕ):halfDen q<=q:=𝔘               _ _
theorem exists_double_center {Q:ℕ} {i:Σ _:ℕ,ℕ} (hi:i∈primeArcIndices Q):
    ∃ j∈primeArcIndices Q,primeArcCenter j=(2:ℕ)•primeArcCenter i∧j.1=halfDen i.1:=by
  obtain ⟨hq,hqQ,hr⟩:=primeArcIndex_bounds (Q:=Q) (q:=i.1) (a:=i.2) hi
  have hden:=den_two_mul_div hq hr
  obtain ⟨j,hj,hc,hj1⟩:=exists_primeArcCenter_of_rat' (Q:=Q) (a:=(2*i.2:ℚ)/i.1)
    (by rw [hden];exact (halfDen_le _).trans hqQ)
  refine ⟨j,hj,?_,by rw [hj1,hden]⟩
  rw [hc,primeArcCenter,<-AddCircle.coe_nsmul]
  congr 1
  push_cast
  ring
theorem den_half_le (a:ℚ):(a/2).den<=2*a.den:=by
  have h:=Rat.mul_den_dvd a (1/2)
  have h2:((1:ℚ)/2).den=2:=by norm_num
  rw [h2] at h
  rw [div_eq_mul_one_div,mul_comm 2]
  exact 𝔔             (by positivity) h
theorem double_minor_approx {α δ:ℝ} {Q N:ℕ} (hN:0<N) (hδ:1/((N:ℝ)+1)<=2*δ)
    (hminor:(α:Torus)∉primeMajorArcs (2*Q) δ):
    ∃ a:ℚ,Q<a.den∧a.den<=N∧ |2*α-(a:ℝ)| <=1/(a.den:ℝ)^2:=by
  apply exists_minorArc_approximation hN hδ
  intro a ha hα
  apply hminor
  apply coe_mem_primeMajorArcs_of_rationalArc (a:=a/2)
  · exact (den_half_le a).trans (by omega)
  · change |α-((a/2:ℚ):ℝ)| <=δ
    have h: |2*α-(a:ℝ)| <=2*δ:=hα
    have:α-((a/2:ℚ):ℝ)=(2*α-(a:ℝ))/2:=by push_cast;ring
    rw [this,abs_div,abs_two]
    linarith
theorem norm_doubled_minor_le (k:ℕ) (hscale:((k:ℝ)+2)^60<=(4:ℝ)^(k+1))
    {δ:ℝ} (hδ:1/(((4^(k+1)/arcDenominatorCutoff k:ℕ):ℝ)+1)<=2*δ)
    (hNpos:0<4^(k+1)/arcDenominatorCutoff k)
    {t:Torus} (ht:t∉primeMajorArcs (2*arcDenominatorCutoff k) δ):
    ‖mangoldtSum (2*4^(k+1)) ((2:ℕ)•t)‖ <=900*(4:ℝ)^(k+1)/((k:ℝ)+2)^3:=by
  induction t using QuotientAddGroup.induction_on with
  | H α=>
    obtain ⟨a,ha₁,ha₂,happrox⟩:=double_minor_approx hNpos hδ ht
    have h:=minor_arc_bound_at_scale k hscale (2*α) a ha₁ ha₂ happrox
    have he:(2:ℕ)•((α:ℝ):Torus)=((2*α:ℝ):Torus):=by
      rw [ <-AddCircle.coe_nsmul];congr 1;push_cast;ring
    change ‖mangoldtSum (2*4^(k+1)) ((2:ℕ)•((α:ℝ):Torus))‖ <=_
    rw [he]
    exact h
theorem trigSum_Icc_sub (u v:ℕ) (huv:u<=v) (w:ℤ->ℝ) (t:Torus):
    trigSum (𝒥          1 (v:ℤ)) w t-trigSum (𝒥          1 (u:ℤ)) w t=
      trigSum (ioc u v) w t:=by
  have h:𝒥          1 (v:ℤ)=𝒥          1 (u:ℤ)∪ioc u v:=by
    ext x
    simp only [𝕦               ,𝒤             ,ioc,𝒪             ]
    omega
  have hd:Disjoint (𝒥          1 (u:ℤ)) (ioc u v):=by
    rw [𝕏                   ]
    intro x hx hx'
    simp only [𝒤             ,ioc,𝒪             ] at hx hx'
    omega
  rw [h,trigSum,trigSum,trigSum,𝖘                hd]
  ring
noncomputable def ivSum (u v:ℕ):Torus->ℂ:=trigSum (ioc u v) (fun n=>Λ n.toNat)
noncomputable def ivOne (u v:ℕ):Torus->ℂ:=trigSum (ioc u v) (fun _=>1)
theorem ivSum_eq (u v:ℕ) (huv:u<=v) (t:Torus):
    ivSum u v t=mangoldtSum v t-mangoldtSum u t:=
  (trigSum_Icc_sub u v huv _ t).symm
theorem ivOne_eq (u v:ℕ) (huv:u<=v) (t:Torus):
    ivOne u v t=unweightedSum v t-unweightedSum u t:=
  (trigSum_Icc_sub u v huv _ t).symm
theorem norm_trigSum_le (S:Finset ℤ) (w:ℤ->ℝ) (t:Torus):
    ‖trigSum S w t‖ <=∑ i∈S, |w i| :=by
  unfold trigSum
  refine (norm_sum_le _ _).trans (𝒧                 fun i _=>?_)
  rw [norm_mul,fourier_apply,Circle.norm_coe,mul_one,𝒩                ,𝒦               ]
theorem card_ioc (u v:ℕ) (huv:u<=v):((ioc u v).card:ℝ)=(v:ℝ)-u:=by
  rw [ioc,Int.card_Ioc]
  rw [show ((v:ℤ)-(u:ℤ)).toNat=v-u by omega]
  rw [𝔡            huv]
theorem norm_ivOne_le (u v:ℕ) (huv:u<=v) (t:Torus): ‖ivOne u v t‖ <=(v:ℝ)-u:=by
  refine (norm_trigSum_le _ _ t).trans ?_
  simp only [abs_one,𝒯               ,nsmul_eq_mul,mul_one]
  rw [card_ioc u v huv]
theorem vonMangoldt_le_log_of_le {n T:ℕ} (hn:n<=T):Λ n<=𝒝        T:=by
  rcases 𝔵                  n with rfl | hpos
  · simp only [Č                          ]
    exact 𝓬                       T
  · exact 𝒿.trans                                    
      (𝒸               (by exact_mod_cast hpos) (by exact_mod_cast hn))
theorem norm_ivSum_le (u v T:ℕ) (huv:u<=v) (hvT:v<=T) (t:Torus):
    ‖ivSum u v t‖ <=((v:ℝ)-u)*𝒝        T:=by
  refine (norm_trigSum_le _ _ t).trans ?_
  calc
    _ ≤∑ _i∈ioc u v,𝒝        T:=by
      apply 𝒧                
      intro i hi
      simp only [ioc,𝒪             ] at hi
      rw [abs_of_nonneg 𝒞                                    ]
      exact vonMangoldt_le_log_of_le (by omega)
    _=_:=by rw [𝒯               ,nsmul_eq_mul,card_ioc u v huv]
theorem norm_mangoldtSum_le (T:ℕ) (t:Torus): ‖mangoldtSum T t‖ <=(T:ℝ)*𝒝        T:=by
  have h:=norm_ivSum_le 0 T T (𝓠           _) le_rfl t
  rw [ivSum_eq 0 T (𝓠           _) t] at h
  have h0:mangoldtSum 0 t=0:=by
    simp [mangoldtSum,trigSum]
  rw [h0,sub_zero] at h
  simpa using h
theorem norm_ivSum_sub_le (u v T:ℕ) (huv:u<=v) (hvT:v<=T) (a β:ℝ) (γ:ℂ) {W:ℝ}
    (hW:0<=W) (hpartial:∀ n,n<=T-> ‖mangoldtSum n (a:Torus)-γ*(n:ℂ)‖ <=W):
    ‖ivSum u v ((a+β:ℝ):Torus)-γ*ivOne u v (β:Torus)‖ <=
      2*(W*(1+2*Real.pi* |β| *(T:ℝ))):=by
  have hv:=norm_mangoldtSum_sub_unweighted_le v a β γ hW (fun n hn=>hpartial n (hn.trans hvT))
  have hu:=norm_mangoldtSum_sub_unweighted_le u a β γ hW
    (fun n hn=>hpartial n (hn.trans (huv.trans hvT)))
  have hmono (m:ℕ) (hm:m<=T):W*(1+2*Real.pi* |β| *(m:ℝ))<=
      W*(1+2*Real.pi* |β| *(T:ℝ)):=by
    apply mul_le_mul_of_nonneg_left _ hW
    have:(m:ℝ)<=T:=by exact_mod_cast hm
    have:0<=2*Real.pi* |β| :=by positivity
    nlinarith
  rw [ivSum_eq u v huv,ivOne_eq u v huv]
  have he:mangoldtSum v ((a+β:ℝ):Torus)-mangoldtSum u ((a+β:ℝ):Torus)-
      γ*(unweightedSum v (β:Torus)-unweightedSum u (β:Torus))=
      (mangoldtSum v ((a+β:ℝ):Torus)-γ*unweightedSum v (β:Torus))-
      (mangoldtSum u ((a+β:ℝ):Torus)-γ*unweightedSum u (β:Torus)):=by ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  linarith [hv.trans (hmono v hvT),hu.trans (hmono u (huv.trans hvT))]
end WCS452479
end
section
namespace WCS452479
open C1.A284049
open MeasureTheory AddCircle Set Filter
open scoped ComplexConjugate ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
noncomputable def dSum (T:ℕ):Torus->ℂ:=trigSum2 (𝒥          1 (T:ℤ)) (fun n=>Λ n.toNat)
noncomputable def dOne (T:ℕ):Torus->ℂ:=trigSum2 (𝒥          1 (T:ℤ)) (fun _=>1)
theorem dSum_eq (T:ℕ) (t:Torus):dSum T t=mangoldtSum T ((2:ℕ)•t):=by
  rw [dSum,trigSum2_eq];rfl
theorem dOne_eq (T:ℕ) (t:Torus):dOne T t=unweightedSum T ((2:ℕ)•t):=by
  rw [dOne,trigSum2_eq];rfl
noncomputable def triF (u₁ u₂ v₁ v₂ T:ℕ) (t:Torus):ℂ:=
  ivSum u₁ u₂ t*ivSum v₁ v₂ t*conj (dSum T t)
noncomputable def triG (u₁ u₂ v₁ v₂ T:ℕ) (t:Torus):ℂ:=
  ivOne u₁ u₂ t*ivOne v₁ v₂ t*conj (dOne T t)
theorem continuous_triF (u₁ u₂ v₁ v₂ T:ℕ):Continuous (triF u₁ u₂ v₁ v₂ T):=
  ((continuous_trigSum _ _).mul (continuous_trigSum _ _)).mul
    (𝔸.comp                       (continuous_trigSum2 _ _))
theorem continuous_triG (u₁ u₂ v₁ v₂ T:ℕ):Continuous (triG u₁ u₂ v₁ v₂ T):=
  ((continuous_trigSum _ _).mul (continuous_trigSum _ _)).mul
    (𝔸.comp                       (continuous_trigSum2 _ _))
theorem mem_ioc {u v:ℕ} {a:ℤ} (ha:a∈ioc u v):(u:ℤ)<a∧a<=v:=by
  simpa [ioc,𝒪             ] using ha
theorem fourierCoeff_triple_box (u₁ u₂ v₁ v₂ T:ℕ) (hu:u₂<=T) (hv:v₂<=T) (w v u:ℤ->ℝ):
    fourierCoeff (fun t:Torus=>trigSum (ioc u₁ u₂) w t*trigSum (ioc v₁ v₂) v t*
      conj (trigSum2 (𝒥          1 (T:ℤ)) u t)) 0=
      ∑ a∈ioc u₁ u₂,∑ b∈ioc v₁ v₂,
        if 2∣a+b then ((w a:ℂ)*(v b:ℂ)*(u ((a+b)/2):ℂ)) else 0:=by
  rw [fourierCoeff_triple]
  refine 𝒡                rfl fun a ha=>𝒡                rfl fun b hb=>?_
  obtain ⟨ha₁,ha₂⟩:=mem_ioc ha
  obtain ⟨hb₁,hb₂⟩:=mem_ioc hb
  have hfac:(∑ c∈𝒥          (1:ℤ) (T:ℤ),
      if a+b-2*c=0 then ((w a:ℂ)*(v b:ℂ)*(u c:ℂ)) else 0)=
      ((w a:ℂ)*(v b:ℂ))*∑ c∈𝒥          (1:ℤ) (T:ℤ),
        if a+b-2*c=0 then (u c:ℂ) else 0:=by
    rw [𝒲             ]
    refine 𝒡                rfl fun c _=>?_
    split_ifs<;>simp
  rw [hfac,sum_doubled_eq T u (by omega) (by omega) (by omega) (by omega)]
  split_ifs<;>simp
theorem fourierCoeff_triF (u₁ u₂ v₁ v₂ T:ℕ) (hu:u₂<=T) (hv:v₂<=T):
    fourierCoeff (triF u₁ u₂ v₁ v₂ T) 0=(triCount u₁ u₂ v₁ v₂:ℂ):=by
  have h:=fourierCoeff_triple_box u₁ u₂ v₁ v₂ T hu hv (fun n=>Λ n.toNat) (fun n=>Λ n.toNat)
    (fun n=>Λ n.toNat)
  unfold triF ivSum dSum
  rw [h,triCount]
  push_cast
  refine 𝒡                rfl fun a _=>𝒡                rfl fun b _=>?_
  split_ifs<;>simp
theorem fourierCoeff_triG (u₁ u₂ v₁ v₂ T:ℕ) (hu:u₂<=T) (hv:v₂<=T):
    fourierCoeff (triG u₁ u₂ v₁ v₂ T) 0=(evenCount u₁ u₂ v₁ v₂:ℂ):=by
  have h:=fourierCoeff_triple_box u₁ u₂ v₁ v₂ T hu hv (fun _=>1) (fun _=>1) (fun _=>1)
  unfold triG ivOne dOne
  rw [h,evenCount]
  push_cast
  refine 𝒡                rfl fun a _=>𝒡                rfl fun b _=>?_
  split_ifs<;>simp
theorem norm_fourierCoeff_off_centralArc_le_of_kernel {δ M:ℝ} (hδ:0<δ) (hM:0<=M)
    (g:Torus->ℂ) (hg:Continuous g)
    (hbound:∀ x:ℝ,δ< |x| -> |x| <=1/2-> ‖g (x:Torus)‖ <=M*inverseSquareKernel x)
    (d:ℤ):
    ‖fourierCoeff ((centralArc δ)ᶜ.indicator g) d‖ <=M*(1/(2*δ)):=by
  let B:=(fun x:ℝ=>(x:Torus)) ⁻¹' (centralArc δ)ᶜ
  have hB:MeasurableSet B:=
    (isClosed_centralArc δ).measurableSet.compl.preimage (AddCircle.continuous_mk' 1).measurable
  have hfun (x:ℝ):fourier (-d) (x:Torus)•(centralArc δ)ᶜ.indicator g (x:Torus)=
      B.indicator (fun y:ℝ=>g (y:Torus)*fourier (-d) (y:Torus)) x:=by
    by_cases hx:x∈B
    · have h:=hx
      change (x:Torus)∈(centralArc δ)ᶜ at h
      rw [indicator_of_mem h,indicator_of_mem hx,smul_eq_mul,mul_comm]
    · have h:=hx
      change (x:Torus)∉(centralArc δ)ᶜ at h
      rw [indicator_of_notMem h,indicator_of_notMem hx,smul_zero]
  rw [fourierCoeff_eq_intervalIntegral _ _ (-1/2)]
  have hend:(-1/2:ℝ)+1=1/2:=by norm_num
  rw [hend,one_div_one,one_smul,
    intervalIntegral.integral_of_le (by norm_num:(-1/2:ℝ)<=1/2)]
  simp_rw [hfun]
  rw [setIntegral_indicator hB]
  let E:=Ioc (-1/2:ℝ) (1/2)∩B
  have hE:MeasurableSet E:=measurableSet_Ioc.inter hB
  have htail:∀ x∈E,δ< |x| ∧ |x| <=1/2:=by
    intro x hx
    refine ⟨?_,abs_le.mpr ⟨by linarith [hx.1.1],hx.1.2⟩⟩
    by_contra! hclose
    exact hx.2 ⟨x,abs_le.mp hclose,rfl⟩
  let U:=Ioi δ∪Iic (-δ)
  have hsub:E⊆U:=by
    intro x hx
    have hx':=(htail x hx).1
    by_cases h:0<=x
    · exact Or.inl (by rwa [abs_of_nonneg h] at hx')
    · exact Or.inr (by
        rw [abs_of_neg (lt_of_not_ge h)] at hx'
        exact mem_Iic.mpr (by linarith))
  have hpos:=inverseSquareKernel_integrableOn_pos hδ
  have hneg:=inverseSquareKernel_integrableOn_neg hδ
  have hInt:IntegrableOn inverseSquareKernel U:=hpos.union hneg
  have hnorm (x:ℝ) (hx:x∈E):
      ‖g (x:Torus)*fourier (-d) (x:Torus)‖ <=M*inverseSquareKernel x:=by
    obtain ⟨haway,hnear⟩:=htail x hx
    rw [norm_mul,fourier_apply,Circle.norm_coe,mul_one]
    exact hbound x haway hnear
  have hdisj:Disjoint (Ioi δ) (Iic (-δ)):=𝔺.2                 (fun x hx hy=>by
    have h₁:=mem_Ioi.mp hx
    have h₂:=mem_Iic.mp hy
    linarith)
  have heq:(∫ x in Iic (-δ),inverseSquareKernel x)=∫ x in Ioi δ,inverseSquareKernel x:=by
    rw [ <-integral_comp_neg_Ioi]
    simp only [inverseSquareKernel_even]
  calc
    _ ≤ ∫ x in E,M*inverseSquareKernel x:=
      norm_integral_le_of_norm_le ((hInt.mono_set hsub).const_mul M)
        ((ae_restrict_mem hE).mono fun x hx=>hnorm x hx)
    _=M*∫ x in E,inverseSquareKernel x:=integral_const_mul _ _
    _ ≤ M*∫ x in U,inverseSquareKernel x:=by
      apply mul_le_mul_of_nonneg_left _ hM
      exact setIntegral_mono_set hInt (𝓖                           inverseSquareKernel_nonneg)
        (𝓖                           hsub)
    _ =_:=by
      congr 1
      unfold U
      rw [setIntegral_union hdisj measurableSet_Iic hpos hneg,heq,integral_inverseSquareKernel_pos hδ]
      field_simp
      norm_num
theorem norm_ivOne_le_inv (u v:ℕ) (huv:u<=v) {β:ℝ} (hβ₀:β≠0) (hβ: |β| <=1/2):
    ‖ivOne u v (β:Torus)‖ <=1/ |β| :=by
  rw [ivOne_eq u v huv]
  refine (norm_sub_le _ _).trans ?_
  have h1:=norm_unweightedSum_le_inv v hβ₀ hβ
  have h2:=norm_unweightedSum_le_inv u hβ₀ hβ
  have hb:0< |β| :=abs_pos.mpr hβ₀
  have:1/(2* |β|)+1/(2* |β|)=1/ |β| :=by field_simp;ring
  linarith
theorem norm_dOne_le (T:ℕ) (t:Torus): ‖dOne T t‖ <=T:=by
  rw [dOne_eq];exact norm_unweightedSum_le_card T _
theorem norm_fourierCoeff_triG_off_le {δ:ℝ} (hδ:0<δ) (u₁ u₂ v₁ v₂ T:ℕ)
    (hu:u₁<=u₂) (hv:v₁<=v₂):
    ‖fourierCoeff ((centralArc δ)ᶜ.indicator (triG u₁ u₂ v₁ v₂ T)) 0‖ <=2*T/δ:=by
  have h:=norm_fourierCoeff_off_centralArc_le_of_kernel hδ (by positivity:(0:ℝ)<=4*T)
    (triG u₁ u₂ v₁ v₂ T) (continuous_triG _ _ _ _ _) (fun x hx hx2=>by
      have hx0:x≠0:=by
        intro h;rw [h,abs_zero] at hx;linarith
      have hpos:0< |x| :=abs_pos.mpr hx0
      rw [triG,norm_mul,norm_mul,𝓪                ]
      have h1:=norm_ivOne_le_inv u₁ u₂ hu hx0 hx2
      have h2:=norm_ivOne_le_inv v₁ v₂ hv hx0 hx2
      have h3:=norm_dOne_le T (x:Torus)
      have hk:4*(T:ℝ)*inverseSquareKernel x=(T:ℝ)*(1/ |x|)*(1/ |x|):=by
        rw [inverseSquareKernel,𝒹             (abs_nonneg x),Ĕ              ]
        field_simp
      rw [hk]
      calc
        _ ≤(1/ |x|)*(1/ |x|)*(T:ℝ):=by
          gcongr
        _=_:=by ring) 0
  calc
    _<=4*(T:ℝ)*(1/(2*δ)):=h
    _=_:=by field_simp;ring
theorem norm_triple_sub_le (x y z x' y' z':ℂ) {e₁ e₂ B:ℝ}
    (hx: ‖x-x'‖ <=e₁) (hy: ‖y-y'‖ <=e₁) (hz: ‖z-z'‖ <=e₂)
    (hyB: ‖y‖ <=B) (hzB: ‖z‖ <=B) (hx'B: ‖x'‖ <=B) (hy'B: ‖y'‖ <=B):
    ‖x*y*conj z-x'*y'*conj z'‖ <=(2*e₁+e₂)*B^2:=by
  have he:x*y*conj z-x'*y'*conj z'=
      (x-x')*y*conj z+x'*(y-y')*conj z+x'*y'*(conj z-conj z'):=by ring
  have hB:0<=B:=(norm_nonneg _).trans hyB
  have he₁:0<=e₁:=(norm_nonneg _).trans hx
  have he₂:0<=e₂:=(norm_nonneg _).trans hz
  rw [he]
  have hzc: ‖conj z-conj z'‖ = ‖z-z'‖ :=by rw [ <-map_sub,𝓪                ]
  calc
    _ ≤ ‖(x-x')*y*conj z‖ + ‖x'*(y-y')*conj z‖ + ‖x'*y'*(conj z-conj z')‖ :=
      norm_add₃_le
    _ ≤e₁*B*B+B*e₁*B+B*B*e₂:=by
      rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,𝓪                ,hzc]
      gcongr
    _=_:=by ring
end WCS452479
end
section
namespace WCS452479
open C1.A284049
open MeasureTheory AddCircle Set Filter
open scoped ComplexConjugate ArithmeticFunction.vonMangoldt
local instance:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
noncomputable def arcK (i:Σ _:ℕ,ℕ):ℝ:=
  primeArcWeight i.1^2*primeArcWeight (halfDen i.1)
noncomputable def singC (Q:ℕ):ℝ:=∑ i∈primeArcIndices Q,arcK i
theorem abs_arcK_le_one {Q:ℕ} {i:Σ _:ℕ,ℕ} (hi:i∈primeArcIndices Q): |arcK i| <=1:=by
  obtain ⟨hq,_,_⟩:=primeArcIndex_bounds (Q:=Q) (q:=i.1) (a:=i.2) hi
  have h1:=abs_primeArcWeight_le_one hq
  have hh:0<halfDen i.1:=by
    unfold halfDen
    exact 𝕭           (𝔔             hq (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hq)
  have h2:=abs_primeArcWeight_le_one hh
  rw [arcK,abs_mul,abs_pow]
  have: |primeArcWeight i.1| ^2<=1:=by
    have h0:=abs_nonneg (primeArcWeight i.1)
    nlinarith
  calc _<=1*1:=mul_le_mul this h2 (abs_nonneg _) (by norm_num)
    _=1:=by norm_num
theorem haarAddCircle_real_centralArc {δ:ℝ} (hδ:0<=δ) (hhalf:δ<1/2):
    haarAddCircle.real (centralArc δ)=2*δ:=by
  have h:=haarAddCircle_real_shiftedArc hδ hhalf (0:Torus)
  have hs:shiftedArc δ 0=centralArc δ:=by
    ext t
    simp [shiftedArc]
  rwa [hs] at h
theorem integrable_of_continuous {f:Torus->ℂ} (hf:Continuous f):Integrable f haarAddCircle:=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem arc_estimate (u₁ u₂ v₁ v₂ T Q:ℕ) (hu:u₁<=u₂) (hv:v₁<=v₂) (huT:u₂<=T)
    (hvT:v₂<=T) {δ W:ℝ} (hδ:0<δ) (hhalf:δ<1/2) (hW:0<=W)
    (hprefix:∀ i∈primeArcIndices Q,∀ n≤T,
      ‖mangoldtSum n (primeArcCenter i)-(primeArcWeight i.1:ℂ)*(n:ℂ)‖ <=W)
    {i:Σ _:ℕ,ℕ} (hi:i∈primeArcIndices Q):
    ‖fourierCoeff ((shiftedArc δ (primeArcCenter i)).indicator (triF u₁ u₂ v₁ v₂ T)) 0-
        (arcK i:ℂ)*(evenCount u₁ u₂ v₁ v₂:ℂ)‖ <=
      3 *(2*(W*(1+2*Real.pi*δ*(T:ℝ))))*((T:ℝ)*(1+𝒝        T))^2*
        (2*δ)+2*T/δ:=by
  obtain ⟨j,hj,hcj,hj1⟩:=exists_double_center hi
  obtain ⟨hq,_,_⟩:=primeArcIndex_bounds (Q:=Q) (q:=i.1) (a:=i.2) hi
  obtain ⟨hqj,_,_⟩:=primeArcIndex_bounds (Q:=Q) (q:=j.1) (a:=j.2) hj
  set c:=primeArcCenter i with hc
  set ε:ℝ:=2*(W*(1+2*Real.pi*δ*(T:ℝ))) with hε
  set B:ℝ:=(T:ℝ)*(1+𝒝        T) with hB
  have hT0:(0:ℝ)<=T:=𝒨               _
  have hlogT:0<=𝒝        T:=𝓬                       T
  have hTB:(T:ℝ)<=B:=by rw [hB];nlinarith
  have hTlB:(T:ℝ)*𝒝        T<=B:=by rw [hB];nlinarith
  have hA:MeasurableSet (centralArc δ):=(isClosed_centralArc δ).measurableSet
  have hfc:=fourierCoeff_shiftedArc (δ:=δ) c (fun s=>triF u₁ u₂ v₁ v₂ T (s+c)) 0
  have hsh:(fun t=>triF u₁ u₂ v₁ v₂ T (t-c+c))=triF u₁ u₂ v₁ v₂ T:=by
    funext t
    rw [sub_add_cancel]
  rw [hsh,neg_zero,fourier_zero,one_mul] at hfc
  rw [hfc]
  set γ:ℂ:=(primeArcWeight i.1:ℂ) with hγ
  set γ':ℂ:=(primeArcWeight j.1:ℂ) with hγ'
  have hγ1: ‖γ‖ <=1:=by
    rw [hγ,𝒩                ,𝒦               ];exact abs_primeArcWeight_le_one hq
  have hγ'1: ‖γ'‖ <=1:=by
    rw [hγ',𝒩                ,𝒦               ];exact abs_primeArcWeight_le_one hqj
  have hK:(arcK i:ℂ)=γ*γ*conj γ':=by
    rw [hγ,hγ',𝔍                  ,arcK,hj1]
    push_cast
    ring
  have hE :∀ s∈centralArc δ, ‖triF u₁ u₂ v₁ v₂ T (s+c)-
      (arcK i:ℂ)*triG u₁ u₂ v₁ v₂ T s‖ <=3*ε*B^2:=by
    rintro s ⟨β,hβ,rfl⟩
    have hβδ: |β| <=δ:=abs_le.mpr ⟨hβ.1,hβ.2⟩
    let a:ℝ:=(i.2:ℝ)/(i.1:ℝ)
    let aj:ℝ:=(j.2:ℝ)/(j.1:ℝ)
    have hca:c=((a:ℝ):Torus):=rfl
    have hcj':primeArcCenter j=((aj:ℝ):Torus):=rfl
    have hsc:((β:ℝ):Torus)+c=((a+β:ℝ):Torus):=by
      rw [hca,<-AddCircle.coe_add,add_comm]
    have h2s:(2:ℕ)•((a+β:ℝ):Torus)=((aj+2*β:ℝ):Torus):=by
      rw [AddCircle.coe_add,smul_add,<-hca,<-hcj,hcj',<-AddCircle.coe_nsmul,
         <-AddCircle.coe_add]
      congr 2
      push_cast
      ring
    have h2b:(2:ℕ)•((β:ℝ):Torus)=((2*β:ℝ):Torus):=by
      rw [ <-AddCircle.coe_nsmul];congr 1;push_cast;ring
    have hpi:∀ n≤T, ‖mangoldtSum n ((a:ℝ):Torus)-γ*(n:ℂ)‖ <=W:=hprefix i hi
    have hpj:∀ n≤T, ‖mangoldtSum n ((aj:ℝ):Torus)-γ'*(n:ℂ)‖ <=W:=hprefix j hj
    have hmono:2*(W*(1+2*Real.pi* |β| *(T:ℝ)))<=ε:=by
      rw [hε]
      have:2*Real.pi* |β| *(T:ℝ)<=2*Real.pi*δ*(T:ℝ):=by
        have:=𝔙          
        gcongr
      nlinarith
    have hx:=(norm_ivSum_sub_le u₁ u₂ T hu huT a β γ hW hpi).trans hmono
    have hy:=(norm_ivSum_sub_le v₁ v₂ T hv hvT a β γ hW hpi).trans hmono
    have hz0:=norm_mangoldtSum_sub_unweighted_le T aj (2*β) γ' hW hpj
    have hz: ‖mangoldtSum T ((aj+2*β:ℝ):Torus)-γ'*unweightedSum T ((2*β:ℝ):Torus)‖
         <=ε:=by
      refine hz0.trans ?_
      rw [hε]
      have:2*Real.pi* |2*β| *(T:ℝ)<=2*(2*Real.pi*δ*(T:ℝ)):=by
        rw [abs_mul,abs_two]
        have:=𝔙          
        have:2*Real.pi*(2* |β|)*(T:ℝ)=2*(2*Real.pi* |β| *(T:ℝ)):=by ring
        rw [this]
        gcongr
      nlinarith
    rw [hsc]
    unfold triF triG
    rw [dSum_eq,dOne_eq,h2s,h2b,hK]
    have hyB: ‖ivSum v₁ v₂ ((a+β:ℝ):Torus)‖ <=B:=by
      refine (norm_ivSum_le v₁ v₂ T hv hvT _).trans ?_
      have:((v₂:ℝ)-v₁)<=T:=by
        have:(v₂:ℝ)<=T:=by exact_mod_cast hvT
        have:(0:ℝ)<=v₁:=𝒨               _
        linarith
      nlinarith
    have hzB: ‖mangoldtSum T ((aj+2*β:ℝ):Torus)‖ <=B:=
      (norm_mangoldtSum_le T _).trans hTlB
    have hiv (w₁ w₂:ℕ) (hw:w₁<=w₂) (hwT:w₂<=T):
        ‖γ*ivOne w₁ w₂ ((β:ℝ):Torus)‖ <=B:=by
      rw [norm_mul]
      have h1:=norm_ivOne_le w₁ w₂ hw ((β:ℝ):Torus)
      have:((w₂:ℝ)-w₁)<=T:=by
        have:(w₂:ℝ)<=T:=by exact_mod_cast hwT
        have:(0:ℝ)<=w₁:=𝒨               _
        linarith
      calc _<=1*((w₂:ℝ)-w₁):=mul_le_mul hγ1 h1 (norm_nonneg _) (by norm_num)
        _<=B:=by linarith
    have key:=norm_triple_sub_le (ivSum u₁ u₂ ((a+β:ℝ):Torus))
      (ivSum v₁ v₂ ((a+β:ℝ):Torus)) (mangoldtSum T ((aj+2*β:ℝ):Torus))
      (γ*ivOne u₁ u₂ ((β:ℝ):Torus)) (γ*ivOne v₁ v₂ ((β:ℝ):Torus))
      (γ'*unweightedSum T ((2*β:ℝ):Torus)) hx hy hz hyB hzB (hiv u₁ u₂ hu huT)
      (hiv v₁ v₂ hv hvT)
    have hre:γ*γ*conj γ'*(ivOne u₁ u₂ ((β:ℝ):Torus)*ivOne v₁ v₂ ((β:ℝ):Torus)*
        conj (unweightedSum T ((2*β:ℝ):Torus)))=
        γ *ivOne u₁ u₂ ((β:ℝ):Torus)*(γ*ivOne v₁ v₂ ((β:ℝ):Torus))*
          conj (γ'*unweightedSum T ((2*β:ℝ):Torus)):=by
      rw [map_mul];ring
    rw [hre]
    calc _<=(2*ε+ε)*B^2:=key
      _=3*ε*B^2:=by ring
  have hcf:Continuous (fun s=>triF u₁ u₂ v₁ v₂ T (s+c)):=
    (continuous_triF _ _ _ _ _).comp (continuous_id.add continuous_const)
  have hcg:Continuous (fun s=>(arcK i:ℂ)*triG u₁ u₂ v₁ v₂ T s):=
    continuous_const.mul (continuous_triG _ _ _ _ _)
  have h2:=norm_fourierCoeff_indicator_sub_le hA hcf hcg hE 0
  rw [fourierCoeff_indicator_const_mul hA,haarAddCircle_real_centralArc hδ.le hhalf] at h2
  have h3:=fourierCoeff_indicator_compl (integrable_of_continuous (continuous_triG u₁ u₂ v₁ v₂ T))
    hA 0
  rw [fourierCoeff_triG u₁ u₂ v₁ v₂ T huT hvT] at h3
  have h4:=norm_fourierCoeff_triG_off_le hδ u₁ u₂ v₁ v₂ T hu hv
  have hKn: ‖(arcK i:ℂ)‖ <=1:=by
    rw [𝒩                ,𝒦               ];exact abs_arcK_le_one hi
  set P:=fourierCoeff ((centralArc δ).indicator fun s=>triF u₁ u₂ v₁ v₂ T (s+c)) 0
  set G₁:=fourierCoeff ((centralArc δ).indicator (triG u₁ u₂ v₁ v₂ T)) 0
  set G₂:=fourierCoeff ((centralArc δ)ᶜ.indicator (triG u₁ u₂ v₁ v₂ T)) 0
  have hsplit:P-(arcK i:ℂ)*(evenCount u₁ u₂ v₁ v₂:ℂ)=
      (P-(arcK i:ℂ)*G₁)-(arcK i:ℂ)*G₂:=by
    rw [h3];ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have h5: ‖(arcK i:ℂ)*G₂‖ <=2*T/δ:=by
    rw [norm_mul]
    calc _<=1*(2*T/δ):=mul_le_mul hKn h4 (norm_nonneg _) (by norm_num)
      _=_:=one_mul _
  linarith
theorem norm_minor_le (u₁ u₂ v₁ v₂ T:ℕ) {A:Set Torus} (hA:MeasurableSet A) {L:ℝ}
    (hL:0<=L) (hbound:∀ t∈A, ‖dSum T t‖ <=L):
    ‖fourierCoeff (A.indicator (triF u₁ u₂ v₁ v₂ T)) 0‖ <=
      L *(𝒜         (∑ n∈ioc u₁ u₂,(Λ n.toNat)^2)* 𝒜         (∑ n∈ioc v₁ v₂,(Λ n.toNat)^2)):=by
  set f:Torus->ℝ:=fun t=> ‖ivSum u₁ u₂ t‖
  set g:Torus->ℝ:=fun t=> ‖ivSum v₁ v₂ t‖
  have hfc:Continuous f:=(continuous_trigSum _ _).norm
  have hgc:Continuous g:=(continuous_trigSum _ _).norm
  have hfg:Continuous (fun t=>L*(f t*g t)):=continuous_const.mul (hfc.mul hgc)
  have hint:Integrable (fun t=>L*(f t*g t)) haarAddCircle:=
    hfg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [fourierCoeff_indicator_eq_setIntegral hA]
  have hpt:∀ t∈A, ‖fourier (-0) t*triF u₁ u₂ v₁ v₂ T t‖ <=L*(f t*g t):=by
    intro t ht
    rw [norm_fourier_mul,triF,norm_mul,norm_mul,𝓪                ]
    have:=hbound t ht
    have h0:0<=f t*g t:=mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc _=(f t*g t)* ‖dSum T t‖ :=rfl
      _<=(f t*g t)*L:=mul_le_mul_of_nonneg_left this h0
      _=_:=by ring
  have hHolder:=integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=f) (g:=g) (μ:=haarAddCircle) (ae_of_all _ fun t=>norm_nonneg _)
    (ae_of_all _ fun t=>norm_nonneg _)
    (by
      rw [show ENNReal.ofReal 2=2 by norm_num]
      exact hfc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (by
      rw [show ENNReal.ofReal 2=2 by norm_num]
      exact hgc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hf2:(∫ t,f t^(2:ℝ) ∂haarAddCircle)=∑ n∈ioc u₁ u₂,(Λ n.toNat)^2:=by
    simp only [f,Ġ            ]
    exact integral_trigSum_norm_sq _ _
  have hg2:(∫ t,g t^(2:ℝ) ∂haarAddCircle)=∑ n∈ioc v₁ v₂,(Λ n.toNat)^2:=by
    simp only [g,Ġ            ]
    exact integral_trigSum_norm_sq _ _
  rw [hf2,hg2,<-𝖛                ,<-𝖛                ] at hHolder
  calc
    _ ≤∫ t in A, ‖fourier (-0) t*triF u₁ u₂ v₁ v₂ T t‖ ∂haarAddCircle:=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t in A,L*(f t*g t) ∂haarAddCircle:=by
      apply setIntegral_mono_on _ hint.integrableOn hA hpt
      exact ((integrable_of_continuous ((fourier (-0)).continuous.mul
        (continuous_triF u₁ u₂ v₁ v₂ T))).norm).integrableOn
    _ ≤ ∫ t,L*(f t*g t) ∂haarAddCircle:=
      setIntegral_le_integral hint (ae_of_all _ fun t=>
        mul_nonneg hL (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _=L*∫ t,f t*g t ∂haarAddCircle:=integral_const_mul _ _
    _<=_:=mul_le_mul_of_nonneg_left hHolder hL
theorem box_general (u₁ u₂ v₁ v₂ T Q:ℕ) (hu:u₁<=u₂) (hv:v₁<=v₂) (huT:u₂<=T)
    (hvT:v₂<=T) {δ W L:ℝ} (hδ:0<δ) (hhalf:δ<1/2) (hW:0<=W) (hL:0<=L)
    (hsize:2*δ*(Q:ℝ)^2<1)
    (hprefix:∀ i∈primeArcIndices Q,∀ n≤T,
      ‖mangoldtSum n (primeArcCenter i)-(primeArcWeight i.1:ℂ)*(n:ℂ)‖ <=W)
    (hminor:∀ t,t∉primeMajorArcs Q δ-> ‖dSum T t‖ <=L):
    |triCount u₁ u₂ v₁ v₂-singC Q*evenCount u₁ u₂ v₁ v₂| <=
      (Q:ℝ)^2*(3*(2*(W*(1+2*Real.pi*δ*(T:ℝ))))*
        ((T:ℝ)*(1+𝒝        T))^2*(2*δ)+2*T/δ)+
      L *(𝒜         (∑ n∈ioc u₁ u₂,(Λ n.toNat)^2)* 𝒜         (∑ n∈ioc v₁ v₂,(Λ n.toNat)^2)):=by
  set M:=primeMajorArcs Q δ
  have hM:MeasurableSet M:=measurableSet_primeMajorArcs Q δ
  have hF:=integrable_of_continuous (continuous_triF u₁ u₂ v₁ v₂ T)
  have hsplit:=fourierCoeff_indicator_compl hF hM 0
  rw [fourierCoeff_triF u₁ u₂ v₁ v₂ T huT hvT] at hsplit
  have hdisj:=primeMajorArcs_pairwiseDisjoint (Q:=Q) hδ.le hsize
  have hmaj:fourierCoeff (M.indicator (triF u₁ u₂ v₁ v₂ T)) 0=
      ∑ i∈primeArcIndices Q,fourierCoeff ((shiftedArc δ (primeArcCenter i)).indicator
        (triF u₁ u₂ v₁ v₂ T)) 0:=
    fourierCoeff_biUnion_indicator (primeArcIndices Q) (fun i=>shiftedArc δ (primeArcCenter i))
      (fun i _=>(isClosed_shiftedArc δ _).measurableSet) hdisj (continuous_triF u₁ u₂ v₁ v₂ T) 0
  set R:ℝ:=3*(2*(W*(1+2*Real.pi*δ*(T:ℝ))))*
      ((T:ℝ)*(1+𝒝        T))^2*(2*δ)+2*T/δ
  have hR:0<=R:=by positivity
  have hmajor: ‖fourierCoeff (M.indicator (triF u₁ u₂ v₁ v₂ T)) 0-
      (singC Q:ℂ)*(evenCount u₁ u₂ v₁ v₂:ℂ)‖ <=(Q:ℝ)^2*R:=by
    rw [hmaj,singC]
    push_cast
    rw [𝓑             ,<-𝒺                     ]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i∈primeArcIndices Q,R:=𝒧                 fun i hi=>
          arc_estimate u₁ u₂ v₁ v₂ T Q hu hv huT hvT hδ hhalf hW hprefix hi
      _=((primeArcIndices Q).card:ℝ)*R:=by rw [𝒯               ,nsmul_eq_mul]
      _ ≤ (Q:ℝ)^2*R:=by
          apply mul_le_mul_of_nonneg_right _ hR
          exact_mod_cast card_primeArcIndices_le Q
  have hminor':=norm_minor_le u₁ u₂ v₁ v₂ T hM.compl hL (fun t ht=>hminor t ht)
  have hc:(triCount u₁ u₂ v₁ v₂:ℂ)-(singC Q:ℂ)*(evenCount u₁ u₂ v₁ v₂:ℂ)=
      (fourierCoeff (M.indicator (triF u₁ u₂ v₁ v₂ T)) 0-
        (singC Q:ℂ)*(evenCount u₁ u₂ v₁ v₂:ℂ))+
      fourierCoeff (Mᶜ.indicator (triF u₁ u₂ v₁ v₂ T)) 0:=by
    rw [hsplit];ring
  have habs: |triCount u₁ u₂ v₁ v₂-singC Q*evenCount u₁ u₂ v₁ v₂| =
      ‖(triCount u₁ u₂ v₁ v₂:ℂ)-(singC Q:ℂ)*(evenCount u₁ u₂ v₁ v₂:ℂ)‖ :=by
    rw [ <-𝔑                 ,<-𝓋                 ,𝒩                ,𝒦               ]
  rw [habs,hc]
  refine (norm_add_le _ _).trans ?_
  linarith
end WCS452479
end
section
namespace WCS452479
open C1.A284049
open Filter Topology
open scoped ArithmeticFunction.Moebius
noncomputable def gW (m:ℕ):ℝ:=if Odd m then (μ m:ℝ)/((m.totient:ℝ)^2) else 0
theorem gW_zero:gW 0=0:=by simp [gW]
theorem gW_one:gW 1=1:=by simp [gW]
theorem gW_mul {m n:ℕ} (h:m.Coprime n):gW (m*n)=gW m*gW n:=by
  unfold gW
  by_cases hm:Odd m<;>by_cases hn:Odd n
  · rw [if_pos (hm.mul hn),if_pos hm,if_pos hn,
      𝔧.map_mul_of_coprime                                           h,ĝ               h]
    push_cast
    ring
  · have:¬Odd (m*n):=fun h'=>hn (𝖏.mp           h').2
    simp [this,hn]
  · have:¬Odd (m*n):=fun h'=>hm (𝖏.mp           h').1
    simp [this,hm]
  · have:¬Odd (m*n):=fun h'=>hm (𝖏.mp           h').1
    simp [this,hm]
theorem totient_ge_rpow {m:ℕ} (hm:Odd m) (hsq:Squarefree m):
    (m:ℝ)^((3:ℝ)/5)<=(m.totient:ℝ):=by
  have hm0:m≠0:=by rintro rfl;exact (Ę                hm)
  have hφ:(m.totient:ℝ)=∏ p∈m.primeFactors,((p:ℝ)-1):=by
    rw [Nat.totient_eq_prod_factorization hm0]
    rw [Finsupp.prod,𝕼                        ]
    push_cast
    refine Finset.prod_congr rfl fun p hp=>?_
    have hp':=𝔪                             hp
    have h1:m.factorization p=1:=by
      have:=Squarefree.natFactorization_le_one p hsq
      have h0:0< m.factorization p:=Nat.Prime.factorization_pos_of_dvd hp' hm0
        (𝕶                           hp)
      omega
    rw [h1,pow_zero,one_mul,𝔡            hp'.one_le]
    simp
  have hmprod:(m:ℝ)=∏ p∈m.primeFactors,(p:ℝ):=by
    have h:=Nat.prod_primeFactors_of_squarefree hsq
    have h':((∏ p∈m.primeFactors,p:ℕ):ℝ)=(m:ℝ):=by rw [h]
    rw [ <-h',Nat.cast_prod]
  rw [hφ,hmprod,<-Real.finsetProd_rpow _ _ (fun p _=>by positivity)]
  apply Finset.prod_le_prod (fun p _=>by positivity)
  intro p hp
  have hp':=𝔪                             hp
  have hp3:3<=p:=by
    have h2:=hp'.two_le
    rcases Nat.lt_or_ge p 3 with h | h
    · have:p=2:=by omega
      subst this
      exact absurd (𝕶                           hp) (by
        intro hd;exact (𝖓.mpr                    hm) (even_iff_two_dvd.mpr hd))
    · exact h
  have hp3r:(3:ℝ)<=p:=by exact_mod_cast hp3
  have key:(p:ℝ)^((3:ℝ)/5)<=(p:ℝ)-1:=by
    have hpos:(0:ℝ)<p:=by linarith
    have h5:((p:ℝ)^((3:ℝ)/5))^(5:ℕ)=(p:ℝ)^(3:ℕ):=by
      rw [ <-𝓏                ,<-𝔹             hpos.le]
      norm_num
    have hq:((p:ℝ)-1)^(5:ℕ)>=(p:ℝ)^(3:ℕ):=by
      set q:ℝ:=(p:ℝ)-1 with hqdef
      have hq2:2<=q:=by rw [hqdef];linarith
      have hp:(p:ℝ)=q+1:=by rw [hqdef];ring
      rw [hp]
      have h1:(q+1)^3<=(3/2*q)^3:=pow_le_pow_left₀ (by linarith) (by linarith) 3
      have h4:4<=q^2:=by nlinarith
      have h2:4*q^3<=q^5:=by
        have:q^5=q^2*q^3:=by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
      have h3:(3/2*q)^3=27/8*q^3:=by ring
      have:0<=q^3:=by positivity
      linarith
    by_contra hc
    push_neg at hc
    have hp1:(0:ℝ)<=(p:ℝ)-1:=by linarith
    have:=pow_lt_pow_left₀ hc hp1 (by norm_num:(5:ℕ)≠0)
    rw [h5] at this
    linarith
  exact key
theorem abs_gW_le (m:ℕ): |gW m| <=((m:ℝ)^((6:ℝ)/5))⁻¹:=by
  unfold gW
  split_ifs with hm
  · by_cases hsq:Squarefree m
    · have hφ:=totient_ge_rpow hm hsq
      have hm0:m≠0:=by rintro rfl;exact (Ę                hm)
      have hmpos:(0:ℝ)< m:=by exact_mod_cast 𝓄                  hm0
      have hpow:(m:ℝ)^((6:ℝ)/5)=((m:ℝ)^((3:ℝ)/5))^2:=by
        rw [ <-𝓏                ,<-𝔹             hmpos.le];norm_num
      have hr0:0<(m:ℝ)^((3:ℝ)/5):=𝓜                    hmpos _
      rw [abs_div,abs_pow,Nat.abs_cast,hpow]
      have hμ: |(μ m:ℝ)| <=1:=by
        have:=𝓍                                     (n:=m)
        exact_mod_cast this
      calc
        _ ≤1/(m.totient:ℝ)^2:=by
          apply div_le_div_of_nonneg_right hμ (by positivity)
        _ ≤_:=by
          rw [one_div]
          apply inv_anti₀ (by positivity)
          exact pow_le_pow_left₀ hr0.le hφ 2
    · rw [𝓩                                                    hsq]
      simp only [𝕞            ,zero_div,abs_zero]
      positivity
  · simp only [abs_zero]
    positivity
theorem summable_abs_gW:Summable (fun m=> ‖gW m‖):=by
  have h:=Real.summable_nat_rpow_inv.mpr (by norm_num:(1:ℝ)<6/5)
  refine Summable.of_nonneg_of_le (fun m=>norm_nonneg _) (fun m=>?_) h
  rw [𝒦               ]
  exact abs_gW_le m
theorem summable_gW:Summable gW:=summable_abs_gW.of_norm
theorem tsum_gW_prime_pow {p:ℕ} (hp:p.Prime):∑' e,gW (p^e)=1+gW p:=by
  rw [tsum_eq_sum (s:=𝒣            2)]
  · simp [𝕿                    ,gW_one]
  · intro e he
    simp only [𝒰               ,not_lt] at he
    unfold gW
    split_ifs
    · rw [𝓩                                                   ]
      · simp
      · intro hsq
        have:=(Nat.squarefree_pow_iff hp.one_lt.ne' (by omega)).mp hsq
        exact absurd this.2 (by omega)
    · rfl
theorem gW_prime {p:ℕ} (hp:p.Prime) (h2:2<p):gW p=-1/((p:ℝ)-1)^2:=by
  have hodd:Odd p:=hp.odd_of_ne_two (by omega)
  rw [gW,if_pos hodd,𝔱                                      hp,Nat.totient_prime hp, 𝔡            hp.one_le]
  simp
theorem gW_two:gW 2=0:=by
  simp [gW]
theorem tsum_gW_eq:
    ∑' m,gW m=∏' p:{p:ℕ//p.Prime∧2<p},(1-1/((p.val:ℝ)-1)^2):=by
  rw [ <-EulerProduct.eulerProduct_tprod gW_one (fun h=>gW_mul h) summable_abs_gW gW_zero]
  have hF:(fun p:𝕆         =>∑' e,gW ((p:ℕ)^e))=fun p:𝕆         =>1+gW p:=by
    funext p;exact tsum_gW_prime_pow p.2
  rw [hF]
  have hsupp:Ŀ                   (fun p:𝕆         =>1+gW (p:ℕ))⊆
      {p:𝕆          | 2<(p:ℕ)}:=by
    intro p hp
    simp only [ŀ                      ] at hp
    simp only [𝔿               ]
    by_contra h
    have h2:(p:ℕ)=2:=le_antisymm (by omega) p.2.two_le
    apply hp
    rw [h2,gW_two,add_zero]
  rw [ <-tprod_subtype_eq_of_mulSupport_subset hsupp]
  let e:{p:𝕆         //p∈{p:𝕆          | 2<(p:ℕ)}}≃{p:ℕ//p.Prime∧2<p}:=
    { toFun:=fun x=>⟨x.1.1,x.1.2,x.2⟩
      invFun:=fun y=>⟨⟨y.1,y.2.1⟩,y.2.2⟩
      left_inv:=fun x=>rfl
      right_inv:=fun y=>rfl}
  rw [ <-e.tprod_eq]
  congr 1
  funext x
  have hx:=x.2
  simp only [𝔿               ] at hx
  change 1+gW x.1.1=1-1/((x.1.1:ℝ)-1)^2
  rw [gW_prime x.1.2 hx]
  ring
theorem halfDen_odd {q:ℕ} (hq:Odd q):halfDen q=q:=by
  unfold halfDen
  have:Nat.gcd q 2=1:=by
    rcases hq with ⟨m,rfl⟩
    simp [Ī           ,𝕵                          ]
  rw [this,ı          ]
theorem halfDen_even (m:ℕ) (hm:0< m):halfDen (2*m)=m:=by
  unfold halfDen
  rw [ę                (dvd_mul_right 2 m)]
  omega
theorem moebius_cube (n:ℕ):((μ n:ℤ):ℝ)^3=((μ n:ℤ):ℝ):=by
  have h:=𝓍                                     (n:=n)
  set z:ℤ:=μ n
  have h1:-1<=z:=(abs_le.mp h).1
  have h2:z<=1:=(abs_le.mp h).2
  interval_cases z<;>norm_num
noncomputable def hW (q:ℕ):ℝ:=(q.totient:ℝ)*(primeArcWeight q^2*primeArcWeight (halfDen q))
theorem singC_eq (Q:ℕ):singC Q=∑ q∈𝒥          1 Q,hW q:=by
  unfold singC primeArcIndices
  rw [𝔤               ]
  refine 𝒡                rfl fun q hq=>?_
  simp only [arcK]
  rw [𝒯               ,nsmul_eq_mul,hW]
  have hc:((𝒣            q).filter (fun a=>a.Coprime q)).card=q.totient:=by
    rw [𝕴                          ]
    congr 1
    ext a
    simp only [𝒠                ,𝕪               ]
  rw [hc]
theorem hW_eq (q:ℕ) (hq:0<q):hW q=gW q+(if 2∣q then gW (q/2) else 0):=by
  rcases 𝕰               q with hev | hodd
  · obtain ⟨m,rfl⟩:=hev
    have hm:0< m:=by omega
    have h2:2∣m+m:=⟨m,by ring⟩
    rw [if_pos h2,show (m+m)/2=m by omega]
    have hgq:gW (m+m)=0:=by
      unfold gW;rw [if_neg];rw [𝖒                   ];exact ⟨m,rfl⟩
    rw [hgq,zero_add,hW,show m+m=2*m by ring,halfDen_even m hm]
    rcases 𝕰               m with hme | hmo
    ·
      have hgm:gW m=0:=by
        unfold gW;rw [if_neg (𝖒.mpr                    hme)]
      rw [hgm,primeArcWeight,𝓩                                                   ]
      · simp
      · intro hsq
        obtain ⟨r,rfl⟩:=hme
        have:2*2∣2*(r+r):=⟨r,by ring⟩
        have:=hsq 2 this
        exact absurd (Nat.isUnit_iff.mp this) (by norm_num)
    · have hcop:Nat.Coprime 2 m:=(Nat.coprime_two_left).mpr hmo
      unfold gW primeArcWeight
      rw [if_pos hmo,𝔧.map_mul_of_coprime                                           hcop, ĝ               hcop]
      simp only [𝔱                                      𝕝            ,Nat.totient_two]
      push_cast
      have hφ:(m.totient:ℝ)≠0:=by
        exact_mod_cast (𝔗.mpr               hm).ne'
      field_simp
      exact moebius_cube m
  · have hn2:¬2∣q:=fun h=>(𝖓.mpr                    hodd) (even_iff_two_dvd.mpr h)
    rw [if_neg hn2,add_zero,hW,halfDen_odd hodd,gW,if_pos hodd,primeArcWeight]
    have hφ:(q.totient:ℝ)≠0:=by exact_mod_cast (𝔗.mpr               hq).ne'
    field_simp
    exact moebius_cube q
theorem sum_even_part (Q:ℕ):
    (∑ q∈𝒥          1 Q,(if 2∣q then gW (q/2) else 0))=∑ m∈𝒥          1 (Q/2),gW m:=by
  rw [ <-𝓎                ]
  apply 𝕥                (fun q=>q/2) (fun m=>2*m)
  · intro q hq
    simp only [𝒠                ,𝒤             ] at hq
    simp only [𝒤             ]
    obtain ⟨⟨h1,h2⟩,⟨r,rfl⟩⟩:=hq
    omega
  · intro m hm
    simp only [𝒤             ] at hm
    simp only [𝒠                ,𝒤             ]
    refine ⟨⟨by omega,by omega⟩,⟨m,rfl⟩⟩
  · intro q hq
    simp only [𝒠                ] at hq
    obtain ⟨r,rfl⟩:=hq.2
    try simp only
    omega
  · intro m _
    try simp only
    omega
  · intro q _
    rfl
theorem singC_eq_gW (Q:ℕ):
    singC Q=∑ m∈𝒥          1 Q,gW m+∑ m∈𝒥          1 (Q/2),gW m:=by
  rw [singC_eq,<-sum_even_part,<-𝓥                     ]
  refine 𝒡                rfl fun q hq=>?_
  exact hW_eq q (𝒤.mp              hq).1
theorem tendsto_sum_Icc_gW:
    Tendsto (fun Q:ℕ=>∑ m∈𝒥          1 Q,gW m) atTop (𝓝 (∑' m,gW m)):=by
  have h:=summable_gW.hasSum.tendsto_sum_nat
  have h':=h.comp (tendsto_add_atTop_nat 1)
  refine h'.congr fun Q=>?_
  simp only [𝕮            ]
  rw [Finset.range_eq_Ico]
  have:Finset.Ico 0 (Q+1)=insert 0 (𝒥          1 Q):=by
    ext x;simp only [Finset.mem_Ico,𝔟                ,𝒤             ];omega
  rw [this,𝔶                 (by simp),gW_zero,zero_add]
theorem tendsto_singC:
    Tendsto singC atTop
      (𝓝 (2*∏' p:{p:ℕ//p.Prime∧2<p},(1-1/((p.val:ℝ)-1)^2))):=by
  rw [ <-tsum_gW_eq]
  have h1:=tendsto_sum_Icc_gW
  have h2:=tendsto_sum_Icc_gW.comp (Nat.tendsto_div_const_atTop (by norm_num:(2:ℕ)≠0))
  have h:=h1.add h2
  rw [show (∑' m,gW m)+(∑' m,gW m)=2*∑' m,gW m by ring] at h
  refine h.congr fun Q=>?_
  rw [singC_eq_gW]
  rfl
theorem abs_singC_le (Q:ℕ): |singC Q| <=2*∑' m, ‖gW m‖ :=by
  rw [singC_eq_gW]
  have hb (n:ℕ): |∑ m∈𝒥          1 n,gW m| <=∑' m, ‖gW m‖ :=by
    refine (𝕳                         _ _).trans ?_
    simp only [ <-𝒦               ]
    exact summable_abs_gW.sum_le_tsum _ (fun i _=>norm_nonneg _)
  calc _<= |∑ m∈𝒥          1 Q,gW m| + |∑ m∈𝒥          1 (Q/2),gW m| :=abs_add_le _ _
    _<=_:=by linarith [hb Q,hb (Q/2)]
end WCS452479
end
section
namespace WCS452479
open C1.A284049
open scoped ArithmeticFunction.vonMangoldt
noncomputable def stTerm (X:ℕ) (x y:ℤ):ℝ:=
  if |x*(x^2-4*y^2)| <=(X:ℤ) then
    Λ (x-2*y).toNat*Λ x.toNat*Λ (x+2*y).toNat
  else 0
noncomputable def abTerm (X:ℕ) (a b:ℤ):ℝ:=
  if 4∣b-a∧a*b*(a+b)<=2*(X:ℤ) then
    Λ a.toNat*Λ b.toNat*Λ ((a+b)/2).toNat
  else 0
theorem vonMangoldt_toNat_ne_zero {z:ℤ} (h:Λ z.toNat≠0):2<=z:=by
  have h1:z.toNat≠0:=by
    intro h0;rw [h0] at h;simp at h
  have h2:z.toNat≠1:=by
    intro h0;rw [h0] at h;simp at h
  omega
theorem abTerm_symm (X:ℕ) (a b:ℤ):abTerm X a b=abTerm X b a:=by
  unfold abTerm
  have h1:(4∣b-a)↔(4∣a-b):=
    ⟨fun h=>by have:=dvd_neg.mpr h;rwa [neg_sub] at this,
     fun h=>by have:=dvd_neg.mpr h;rwa [neg_sub] at this⟩
  have h2:a*b*(a+b)=b*a*(b+a):=by ring
  rw [h2,add_comm a b]
  by_cases h:4∣b-a
  · have h':4∣a-b:=h1.mp h
    simp only [h,h',true_and]
    split_ifs<;>ring
  · have h':¬4∣a-b:=fun h''=>h (h1.mpr h'')
    simp [h,h']
theorem abTerm_nonneg (X:ℕ) (a b:ℤ):0<=abTerm X a b:=by
  unfold abTerm
  split_ifs
  · exact mul_nonneg (mul_nonneg 𝒞                                    
      𝒞                                    ) 𝒞                                    
  · exact le_rfl
theorem weightedSum_eq_ab (X:ℕ):
    (∑ x∈𝒥          (-(X:ℤ)) (X:ℤ),∑ y∈𝒥          (-(X:ℤ)) (X:ℤ),stTerm X x y)=
      ∑ a∈ioc 0 (2*X),∑ b∈ioc 0 (2*X),abTerm X a b:=by
  rw [ <-𝖌                  ,<-𝖌                  ]
  refine Finset.sum_bij_ne_zero (fun p _ _=>(p.1-2*p.2,p.1+2*p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ hp hne
    simp only [𝒶                 ,𝒤             ] at hp
    unfold stTerm at hne
    have hc: |x*(x^2-4*y^2)| <=(X:ℤ):=by
      by_contra h;exact hne (by rw [if_neg h])
    rw [if_pos hc] at hne
    have ha:=vonMangoldt_toNat_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have hx:=vonMangoldt_toNat_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have hb:=vonMangoldt_toNat_ne_zero (right_ne_zero_of_mul hne)
    have hprod:x*(x^2-4*y^2)=x*((x-2*y)*(x+2*y)):=by ring
    have hpos:0<(x-2*y)*(x+2*y):=mul_pos (by omega) (by omega)
    have hxle:x<=(X:ℤ):=by
      have h1:x<=x*((x-2*y)*(x+2*y)):=le_mul_of_one_le_right (by omega) (by omega)
      rw [ <-hprod] at h1
      exact h1.trans ((le_abs_self _).trans hc)
    simp only [𝒶                 ,ioc,𝒪             ]
    push_cast
    omega
  · rintro ⟨x,y⟩ _ _ ⟨x',y'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨a,b⟩ hp hne
    simp only [𝒶                 ,ioc,𝒪             ] at hp
    unfold abTerm at hne
    have hc:4∣b-a∧a*b*(a+b)<=2*(X:ℤ):=by
      by_contra h;exact hne (by rw [if_neg h])
    rw [if_pos hc] at hne
    obtain ⟨⟨r,hr⟩,hprod⟩:=hc
    refine ⟨(a+2*r,r),?_,?_,?_⟩
    · simp only [𝒶                 ,𝒤             ]
      have ha:=vonMangoldt_toNat_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      have hb:=vonMangoldt_toNat_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
      have hab:a*b*(a+b)>=a+b:=by
        have h1:1<=a*b:=one_le_mul_of_one_le_of_one_le (by omega) (by omega)
        nlinarith
      omega
    · unfold stTerm
      have hx:a+2*r-2*r=a:=by ring
      have hy:a+2*r+2*r=b:=by omega
      have hm:(a+b)/2=a+2*r:=by omega
      have habs: |(a+2*r)*((a+2*r)^2-4*r^2)| <=(X:ℤ):=by
        have:(a+2*r)*((a+2*r)^2-4*r^2)*2=a*b*(a+b):=by
          rw [show b=a+4*r by omega];ring
        have hpos:0<=a*b*(a+b):=by
          have ha:=vonMangoldt_toNat_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
          have hb:=vonMangoldt_toNat_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
          positivity
        rw [abs_le]
        constructor<;>nlinarith
      rw [if_pos habs,hx,hy]
      intro h0
      apply hne
      rw [hm]
      linarith [h0]
    · simp only [Prod.mk.injEq]
      omega
  · rintro ⟨x,y⟩ _ hne
    try dsimp only
    unfold stTerm at hne ⊢
    unfold abTerm
    have hc: |x*(x^2-4*y^2)| <=(X:ℤ):=by
      by_contra h;exact hne (by rw [if_neg h])
    rw [if_pos hc] at hne
    have ha:=vonMangoldt_toNat_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have hx:=vonMangoldt_toNat_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have hb:=vonMangoldt_toNat_ne_zero (right_ne_zero_of_mul hne)
    have h4:4∣x+2*y-(x-2*y):=⟨y,by ring⟩
    have hc':(x-2*y)*(x+2*y)*(x-2*y+(x+2*y))<=2*(X:ℤ):=by
      have:(x-2*y)*(x+2*y)*(x-2*y+(x+2*y))=2*(x*(x^2-4*y^2)):=by
        ring
      rw [this]
      have:=(le_abs_self (x*(x^2-4*y^2))).trans hc
      omega
    rw [if_pos hc,if_pos ⟨h4,hc'⟩]
    have hm:(x-2*y+(x+2*y))/2=x:=by omega
    rw [hm]
    ring
noncomputable def triCount4 (u₁ u₂ v₁ v₂:ℕ):ℝ:=
  ∑ a∈ioc u₁ u₂,∑ b∈ioc v₁ v₂,
    if 4∣b-a then Λ a.toNat*Λ b.toNat*Λ ((a+b)/2).toNat else 0
theorem triCount4_le (u₁ u₂ v₁ v₂:ℕ):triCount4 u₁ u₂ v₁ v₂<=triCount u₁ u₂ v₁ v₂:=by
  unfold triCount4 triCount
  apply 𝒧                ;intro a _
  apply 𝒧                ;intro b _
  have hnn:0<=Λ a.toNat*Λ b.toNat*Λ ((a+b)/2).toNat:=
    mul_nonneg (mul_nonneg 𝒞                                    
      𝒞                                    ) 𝒞                                    
  by_cases h4:4∣b-a
  · have h2:2∣a+b:=by
      obtain ⟨r,hr⟩:=h4;exact ⟨a+2*r,by omega⟩
    rw [if_pos h4,if_pos h2]
  · rw [if_neg h4];split_ifs<;>linarith
theorem triCount4_nonneg (u₁ u₂ v₁ v₂:ℕ):0<=triCount4 u₁ u₂ v₁ v₂:=by
  unfold triCount4
  apply 𝓉                ;intro a _
  apply 𝓉                ;intro b _
  split_ifs
  · exact mul_nonneg (mul_nonneg 𝒞                                    
      𝒞                                    ) 𝒞                                    
  · exact le_rfl
theorem isPrimePow_even_eq_two_pow {n:ℕ} (hn:IsPrimePow n) (h2:2∣n):
    ∃ j,n=2^j∧1<=j:=by
  obtain ⟨p,k,hp,hk,rfl⟩:=hn
  have hp':=hp.nat_prime
  have:p=2:=((Nat.prime_dvd_prime_iff_eq 𝕝             hp').mp
    (Nat.Prime.dvd_of_dvd_pow 𝕝             h2)).symm
  exact ⟨k,by rw [this],hk⟩
end WCS452479
end
section
namespace WCS452479
open C1.A284049
open Filter Topology
open scoped ArithmeticFunction.vonMangoldt
theorem log_two_mul_four_pow_le (k:ℕ):
    𝒝        ((2*4^(k+1):ℕ):ℝ)<=2*((k:ℝ)+2):=by
  have h:((2*4^(k+1):ℕ):ℝ)=(2:ℝ)^(2*k+3):=by
    push_cast
    rw [show (4:ℝ)=2^2 by norm_num,<-pow_mul,<-pow_succ']
    ring_nf
  rw [h,𝓶           ]
  have hl:𝒝        2<=1:=by
    have:=𝔳                 ;linarith
  have:((2*k+3:ℕ):ℝ)*𝒝        2<=((2*k+3:ℕ):ℝ)*1:=
    mul_le_mul_of_nonneg_left hl (𝒨               _)
  push_cast at this ⊢
  linarith
theorem major_error_le (X H:ℝ) (hH:1<=H) (hX:0<X) (hX1:1<=X)
    (hlog:𝒝        (2*X)<=2*H):
    (2 *H^20)^2*(3*(2*(X/H^180*(1+2*Real.pi*(H^60/X)*(2*X))))*
        ((2*X)*(1+𝒝        (2*X)))^2*(2*(H^60/X))+2*(2*X)/(H^60/X))
       <=30000*X^2/H^18:=by
  have hH0:0<H:=by linarith
  have hpi:Real.pi<3.15:=Real.pi_lt_d2
  have hH60:1<=H^60:=one_le_pow₀ hH
  have hA1:X/H^180*(1+2*Real.pi*(H^60/X)*(2*X))<=14*X/H^120:=by
    have he:2*Real.pi*(H^60/X)*(2*X)=4*Real.pi*H^60:=by
      field_simp;ring
    rw [he]
    have h1:1+4*Real.pi*H^60<=14*H^60:=by nlinarith [𝔙          ]
    calc X/H^180*(1+4*Real.pi*H^60)<=X/H^180*(14*H^60):=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 14*X/H^120:=by
          rw [show (180:ℕ)=120+60 by norm_num,pow_add];field_simp
  have hA2:((2*X)*(1+𝒝        (2*X)))^2<=36*X^2*H^2:=by
    have hl0:0<=𝒝        (2*X):=𝒷               (by linarith)
    have hb:1+𝒝        (2*X)<=3*H:=by linarith
    have h3:(2*X)*(1+𝒝        (2*X))<=(2*X)*(3*H):=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have h4:0<=(2*X)*(1+𝒝        (2*X)):=by positivity
    calc ((2*X)*(1+𝒝        (2*X)))^2<=((2*X)*(3*H))^2:=
          pow_le_pow_left₀ h4 h3 2
      _=36*X^2*H^2:=by ring
  have hterm1:3*(2*(X/H^180*(1+2*Real.pi*(H^60/X)*(2*X))))*
      ((2*X)*(1+𝒝        (2*X)))^2*(2*(H^60/X))<=6048*X^2/H^58:=by
    calc _<=3*(2*(14*X/H^120))*(36*X^2*H^2)*(2*(H^60/X)):=by
          gcongr
      _ = 6048*X^2/H^58:=by
          rw [show (120:ℕ)=58+2+60 by norm_num,pow_add,pow_add]
          field_simp
          ring
  have hterm2:2*(2*X)/(H^60/X)<=4*X^2/H^58:=by
    rw [div_div_eq_mul_div]
    have:2*(2*X)*X/H^60=4*X^2/H^60:=by ring
    rw [this]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_right₀ hH (by norm_num)
  calc _<=(2*H^20)^2*(6048*X^2/H^58+4*X^2/H^58):=by
        gcongr
    _ = 24208*X^2/H^18:=by
        rw [show (58:ℕ)=18+40 by norm_num,pow_add]
        field_simp
        ring
    _ ≤ 30000*X^2/H^18:=by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [sq_nonneg X]
theorem box_scale_of (k:ℕ) (X H:ℝ) (hXdef:X=(4:ℝ)^(k+1)) (hHdef:H=(k:ℝ)+2)
    (hpre:∀ i∈primeArcIndices (2*arcDenominatorCutoff k),∀ n≤2*4^(k+1),
      ‖mangoldtSum n (primeArcCenter i)-(primeArcWeight i.1:ℂ)*(n:ℂ)‖ <=X/H^180)
    (hX100:16*H^100<=X) (hX60:H^60<=X)
    (u₁ u₂ v₁ v₂:ℕ) (hu:u₁<=u₂) (hv:v₁<=v₂) (huT:u₂<=2*4^(k+1))
    (hvT:v₂<=2*4^(k+1)):
    |triCount u₁ u₂ v₁ v₂-singC (2*arcDenominatorCutoff k)*evenCount u₁ u₂ v₁ v₂| <=
      30000*X^2/H^18+900*X/H^3*
        (𝒜         (∑ n∈ioc u₁ u₂,(Λ n.toNat)^2)* 𝒜         (∑ n∈ioc v₁ v₂,(Λ n.toNat)^2)):=by
  have hX:0<X:=by rw [hXdef];positivity
  have hX1:1<=X:=by rw [hXdef];exact one_le_pow₀ (by norm_num)
  have hH:1<=H:=by rw [hHdef];linarith [𝒨               (α:=ℝ) k]
  have hH0:0<H:=by linarith
  have hcr:((arcDenominatorCutoff k:ℕ):ℝ)=H^20:=by
    rw [hHdef];simp only [arcDenominatorCutoff,𝓆           ,𝓱           ,𝒴             ]
  have hQr:((2*arcDenominatorCutoff k:ℕ):ℝ)=2*H^20:=by
    rw [𝓂           ,hcr];norm_num
  have h4r:((4^(k+1):ℕ):ℝ)=X:=by rw [hXdef];norm_num
  have hTr:((2*4^(k+1):ℕ):ℝ)=2*X:=by rw [𝓂           ,h4r];norm_num
  have hδ:0<H^60/X:=by positivity
  have h60100:H^60<=H^100:=pow_le_pow_right₀ hH (by norm_num)
  have h2060:H^20<=H^60:=pow_le_pow_right₀ hH (by norm_num)
  have hH100:0<H^100:=by positivity
  have hhalf:H^60/X<1/2:=by
    rw [div_lt_iff₀ hX];linarith
  have hsize:2*(H^60/X)*((2*arcDenominatorCutoff k:ℕ):ℝ)^2<1:=by
    rw [hQr]
    have:2*(H^60/X)*(2*H^20)^2=8*H^100/X:=by
      field_simp;ring
    rw [this,div_lt_one hX]
    linarith
  have hW:0<=X/H^180:=by positivity
  have hL:0<=900*X/H^3:=by positivity
  have hc0:0<arcDenominatorCutoff k:=by unfold arcDenominatorCutoff;positivity
  have hle:arcDenominatorCutoff k<=4^(k+1):=by
    have:((arcDenominatorCutoff k:ℕ):ℝ)<=((4^(k+1):ℕ):ℝ):=by
      rw [hcr,h4r];linarith
    exact_mod_cast this
  have hND:0<4^(k+1)/arcDenominatorCutoff k:=𝕭           hle hc0
  have hδND:1/(((4^(k+1)/arcDenominatorCutoff k:ℕ):ℝ)+1)<=2*(H^60/X):=by
    have hdiv:X/H^20<=((4^(k+1)/arcDenominatorCutoff k:ℕ):ℝ)+1:=by
      have h1:=Nat.lt_div_mul_add (a:=4^(k+1)) hc0
      have h':((4^(k+1):ℕ):ℝ)<((4^(k+1)/arcDenominatorCutoff k:ℕ):ℝ)*
          (arcDenominatorCutoff k:ℝ)+(arcDenominatorCutoff k:ℝ):=by exact_mod_cast h1
      rw [hcr,h4r] at h'
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc 1/(((4^(k+1)/arcDenominatorCutoff k:ℕ):ℝ)+1)<=1/(X/H^20):=
          one_div_le_one_div_of_le (by positivity) hdiv
      _=H^20/X:=by field_simp
      _ ≤ 2*(H^60/X):=by
          rw [mul_div_assoc']
          apply div_le_div_of_nonneg_right _ hX.le
          linarith
  have hscale:((k:ℝ)+2)^60<=(4:ℝ)^(k+1):=by rw [ <-hHdef,<-hXdef];exact hX60
  have hminor:∀ t,t∉primeMajorArcs (2*arcDenominatorCutoff k) (H^60/X)->
      ‖dSum (2*4^(k+1)) t‖ <=900*X/H^3:=by
    intro t ht
    rw [dSum_eq]
    have:=norm_doubled_minor_le k hscale hδND hND ht
    rw [ <-hHdef,<-hXdef] at this
    exact this
  have hbox:=box_general u₁ u₂ v₁ v₂ (2*4^(k+1)) (2*arcDenominatorCutoff k) hu hv huT hvT
    hδ hhalf hW hL hsize hpre hminor
  refine hbox.trans ?_
  have hlog:𝒝        (2*X)<=2*H:=by
    have:=log_two_mul_four_pow_le k
    rw [hTr,<-hHdef] at this
    exact this
  have hmaj:=major_error_le X H hH hX hX1 hlog
  rw [hQr,hTr]
  linarith
theorem eventually_box_scale:
    ∀ᶠ k:ℕ in atTop,∀ u₁ u₂ v₁ v₂:ℕ,u₁<=u₂->v₁<=v₂->u₂<=2*4^(k+1)->
      v₂<=2*4^(k+1)->
      |triCount u₁ u₂ v₁ v₂-singC (2*arcDenominatorCutoff k)*evenCount u₁ u₂ v₁ v₂| <=
        30000*((4:ℝ)^(k+1))^2/((k:ℝ)+2)^18+
        900 *(4:ℝ)^(k+1)/((k:ℝ)+2)^3*
          (𝒜         (∑ n∈ioc u₁ u₂,(Λ n.toNat)^2)* 𝒜         (∑ n∈ioc v₁ v₂,(Λ n.toNat)^2)):=by
  have h100:=eventually_indexPow_le_scale 100 16 (by norm_num)
  have h60:=eventually_indexPow_le_scale 60 1 (by norm_num)
  filter_upwards [eventually_prefixEstimates2,h100,h60] with k hpre h100k h60k
  intro u₁ u₂ v₁ v₂ hu hv huT hvT
  exact box_scale_of k _ _ rfl rfl hpre h100k (by simpa using h60k) u₁ u₂ v₁ v₂ hu hv huT hvT
theorem sum_vonMangoldt_sq_ioc_le (u v T:ℕ) (huv:u<=v) (hvT:v<=T):
    ∑ n∈ioc u v,(Λ n.toNat)^2<=((v:ℝ)-u)*𝒝        T^2:=by
  calc
    _ ≤ ∑ _n∈ioc u v,𝒝        T^2:=by
      apply 𝒧                
      intro n hn
      obtain ⟨h1,h2⟩:=mem_ioc hn
      exact pow_le_pow_left₀ 𝒞                                    
        (vonMangoldt_le_log_of_le (by omega)) 2
    _=_:=by rw [𝒯               ,nsmul_eq_mul,card_ioc u v huv]
theorem sum_vonMangoldt_Icc_le (v:ℕ):∑ n∈𝒥          0 v,Λ n<=6*v:=by
  have h:=Chebyshev.psi_le_const_mul_self (x:=(v:ℝ)) (𝒨               _)
  rw [Chebyshev.psi_eq_sum_Icc,𝕨                ] at h
  have hl:𝒝        4+4<=6:=by
    have h4:𝒝        4=2*𝒝        2:=by
      rw [show (4:ℝ)=2^2 by norm_num,𝓶           ];norm_num
    rw [h4];linarith [𝔳                 ]
  calc _<=(𝒝        4+4)*v:=h
    _<=6*v:=mul_le_mul_of_nonneg_right hl (𝒨               _)
theorem sum_vonMangoldt_sq_ioc_le' (u v T:ℕ) (hvT:v<=T):
    ∑ n∈ioc u v,(Λ n.toNat)^2<=6*v*𝒝        T:=by
  have hsub:∑ n∈ioc u v,(Λ n.toNat)^2<=∑ n∈ioc u v,Λ n.toNat*𝒝        T:=by
    apply 𝒧                
    intro n hn
    obtain ⟨h1,h2⟩:=mem_ioc hn
    rw [sq]
    exact mul_le_mul_of_nonneg_left (vonMangoldt_le_log_of_le (by omega))
      𝒞                                    
  refine hsub.trans ?_
  rw [ <-𝓑             ]
  apply mul_le_mul_of_nonneg_right _ (𝓬                       T)
  have hmap:∑ n∈ioc u v,Λ n.toNat<=∑ n∈𝒥          0 v,Λ n:=by
    rw [ioc]
    have:(𝒬          (u:ℤ) (v:ℤ)).image ķ        ⊆𝒥          0 v:=by
      intro n hn
      simp only [𝓯               ,𝒪             ] at hn
      obtain ⟨z,⟨h1,h2⟩,rfl⟩:=hn
      simp only [𝒤             ]
      omega
    rw [ <-𝔥                (g:=ķ        ) (fun x hx y hy h=>by
      simp only [Finset.coe_Ioc,𝕒          ] at hx hy
      omega)]
    exact 𝒱                                     this
      (fun _ _ _=>𝒞                                    )
  exact hmap.trans (sum_vonMangoldt_Icc_le v)
noncomputable def parC (v₁:ℕ) (a:ℤ) (m:ℕ):ℝ:=
  ∑ b∈ioc v₁ (v₁+m),if 2∣a+b then (1:ℝ) else 0
theorem parC_step (v₁:ℕ) (a:ℤ) (m:ℕ):parC v₁ a (m+2)=parC v₁ a m+1:=by
  unfold parC
  have hsplit:ioc v₁ (v₁+(m+2))=
      insert ((v₁:ℤ)+m+2) (insert ((v₁:ℤ)+m+1) (ioc v₁ (v₁+m))):=by
    ext x;simp only [ioc,𝔟                ,𝒪             ];push_cast;omega
  have h1:((v₁:ℤ)+m+1)∉ioc v₁ (v₁+m):=by
    simp only [ioc,𝒪             ];push_cast;omega
  have h2:((v₁:ℤ)+m+2)∉insert ((v₁:ℤ)+m+1) (ioc v₁ (v₁+m)):=by
    simp only [ioc,𝔟                ,𝒪             ];push_cast;omega
  rw [hsplit,𝔶                 h2,𝔶                 h1]
  by_cases hp:2∣a+((v₁:ℤ)+m+1)
  · have hq:¬2∣a+((v₁:ℤ)+m+2):=by omega
    rw [if_pos hp,if_neg hq];ring
  · have hq:2∣a+((v₁:ℤ)+m+2):=by omega
    rw [if_neg hp,if_pos hq];ring
theorem parC_zero (v₁:ℕ) (a:ℤ):parC v₁ a 0=0:=by
  simp [parC,ioc]
theorem parC_one (v₁:ℕ) (a:ℤ):parC v₁ a 1=0∨parC v₁ a 1=1:=by
  unfold parC
  have h:ioc v₁ (v₁+1)={((v₁:ℤ)+1)}:=by
    ext x;simp only [ioc,Finset.mem_singleton,𝒪             ];push_cast;omega
  rw [h,Finset.sum_singleton]
  split_ifs<;>simp
theorem abs_parC_sub_le (v₁:ℕ) (a:ℤ) (m:ℕ): |parC v₁ a m-(m:ℝ)/2| <=1/2:=by
  induction m using 𝕁                       with
  | _ m ih=>
    match m with
    | 0=>simp [parC_zero]
    | 1=>
      rcases parC_one v₁ a with h | h<;>rw [h]<;>norm_num [abs_le]
    | m+2=>
      rw [parC_step]
      have:=ih m (by omega)
      push_cast
      have he:parC v₁ a m+1-((m:ℝ)+2)/2=parC v₁ a m-(m:ℝ)/2:=by ring
      rw [he];exact this
theorem card_parity_ioc (v₁ v₂:ℕ) (hv:v₁<=v₂) (a:ℤ):
    |(∑ b∈ioc v₁ v₂,if 2∣a+b then (1:ℝ) else 0)-((v₂:ℝ)-v₁)/2| <=1/2:=by
  have h:=abs_parC_sub_le v₁ a (v₂-v₁)
  unfold parC at h
  rw [show v₁+(v₂-v₁)=v₂ by omega,𝔡            hv] at h
  exact h
theorem abs_evenCount_sub_le (u₁ u₂ v₁ v₂:ℕ) (hu:u₁<=u₂) (hv:v₁<=v₂):
    |evenCount u₁ u₂ v₁ v₂-((u₂:ℝ)-u₁)*(((v₂:ℝ)-v₁)/2)| <=((u₂:ℝ)-u₁)/2:=by
  have hc:((u₂:ℝ)-u₁)=((ioc u₁ u₂).card:ℝ):=(card_ioc u₁ u₂ hu).symm
  have hsum:evenCount u₁ u₂ v₁ v₂-((u₂:ℝ)-u₁)*(((v₂:ℝ)-v₁)/2)=
      ∑ a∈ioc u₁ u₂,((∑ b∈ioc v₁ v₂,if 2∣a+b then (1:ℝ) else 0)-
        ((v₂:ℝ)-v₁)/2):=by
    rw [𝒺                     ,𝒯               ,nsmul_eq_mul,<-hc]
    rfl
  rw [hsum]
  calc _  <=∑ a∈ioc u₁ u₂, |(∑ b∈ioc v₁ v₂,if 2∣a+b then (1:ℝ) else 0)-
          ((v₂:ℝ)-v₁)/2| :=𝕳                         _ _
    _<=∑ _a∈ioc u₁ u₂,(1/2:ℝ):=𝒧                 fun a _=>card_parity_ioc v₁ v₂ hv a
    _=((u₂:ℝ)-u₁)/2:=by rw [𝒯               ,nsmul_eq_mul,<-hc];ring
end WCS452479
end
section
namespace WCS452479
open C1.A284049
open Filter Topology
open scoped ArithmeticFunction.vonMangoldt
theorem even_pp_mem_image {n:ℤ} {T:ℕ} (hn0:0<n) (hnT:n<=T) (h2:2∣n)
    (hp:Λ n.toNat≠0):
    n∈(𝒣            (Nat.log 2 T+1)).image (fun j:ℕ=>((2:ℤ)^j)):=by
  have hpp:IsPrimePow n.toNat:=ą.mp                                          hp
  have h2':2∣n.toNat:=by
    obtain ⟨r,hr⟩:=h2;exact ⟨r.toNat,by omega⟩
  obtain ⟨j,hj,_⟩:=isPrimePow_even_eq_two_pow hpp h2'
  have hjT:2^j<=T:=by
    have:n.toNat<=T:=by omega
    rw [hj] at this;exact this
  have hjl:j<=Nat.log 2 T:=𝖔                    (by norm_num) hjT
  refine 𝓯.mpr                ⟨j,𝒰.mpr                (by omega),?_⟩
  have:(n.toNat:ℤ)=n:=𝕜                   hn0.le
  rw [ <-this,hj];push_cast;try ring
theorem card_even_pp_le (T:ℕ) (S:Finset ℤ) (hS:∀ n∈S,0<n∧n<=T∧2∣n∧Λ n.toNat≠0):
    (S.card:ℝ)<=Nat.log 2 T+1:=by
  have hsub:S⊆(𝒣            (Nat.log 2 T+1)).image (fun j:ℕ=>((2:ℤ)^j)):=by
    intro n hn
    obtain ⟨h0,hT,h2,hp⟩:=hS n hn
    exact even_pp_mem_image h0 hT h2 hp
  have:=(𝔩                   hsub).trans 𝕐                   
  rw [𝓣                ] at this
  exact_mod_cast this
theorem card_ioc_le (v₁ v₂ T:ℕ) (hv:v₂<=T):((ioc v₁ v₂).card:ℝ)<=T:=by
  have hsub:ioc v₁ v₂⊆ioc 0 T:=by
    intro x hx;obtain ⟨h1,h2⟩:=mem_ioc hx
    simp only [ioc,𝒪             ];push_cast;omega
  have h1:=𝔩                   hsub
  have h2:((ioc 0 T).card:ℝ)=T:=by rw [card_ioc 0 T (𝓠           _)];simp
  calc ((ioc v₁ v₂).card:ℝ)<=((ioc 0 T).card:ℝ):=by exact_mod_cast h1
    _=T:=h2
theorem triCount_sub_triCount4_le (u₁ u₂ v₁ v₂ T:ℕ) (hu:u₂<=T) (hv:v₂<=T) (hT:1<=T):
    triCount u₁ u₂ v₁ v₂-triCount4 u₁ u₂ v₁ v₂<=
      2*(T:ℝ)*𝒝        T^3*(Nat.log 2 T+1):=by
  unfold triCount triCount4
  rw [ <-𝒺                     ]
  simp_rw [ <-𝒺                     ]
  set L:=𝒝        T
  have hL:0<=L:=𝓬                       T
  have hpt:∀ a∈ioc u₁ u₂,∀ b∈ioc v₁ v₂,
      ((if 2∣a+b then Λ a.toNat*Λ b.toNat*Λ ((a+b)/2).toNat else 0)-
        (if 4∣b-a then Λ a.toNat*Λ b.toNat*Λ ((a+b)/2).toNat else 0))<=
      L ^3*((if 2∣a∧Λ a.toNat≠0 then 1 else 0)+
        (if 2∣a+b∧2∣(a+b)/2∧Λ ((a+b)/2).toNat≠0 then 1 else 0)):=by
    intro a ha b hb
    obtain ⟨ha1,ha2⟩:=mem_ioc ha
    obtain ⟨hb1,hb2⟩:=mem_ioc hb
    have hF0:0<=Λ a.toNat*Λ b.toNat*Λ ((a+b)/2).toNat:=
      mul_nonneg (mul_nonneg 𝒞                                    
        𝒞                                    ) 𝒞                                    
    have hFle:Λ a.toNat*Λ b.toNat*Λ ((a+b)/2).toNat<=L^3:=by
      have h1:Λ a.toNat<=L:=vonMangoldt_le_log_of_le (by omega)
      have h2:Λ b.toNat<=L:=vonMangoldt_le_log_of_le (by omega)
      have h3:Λ ((a+b)/2).toNat<=L:=vonMangoldt_le_log_of_le (by omega)
      calc _<=L*L*L:=by
            gcongr<;>first | exact 𝒞                                     | exact hL
        _=L^3:=by ring
    have hnn:0<=L^3*((if 2∣a∧Λ a.toNat≠0 then (1:ℝ) else 0)+
        (if 2∣a+b∧2∣(a+b)/2∧Λ ((a+b)/2).toNat≠0 then 1 else 0)):=by
      apply mul_nonneg (by positivity)
      apply add_nonneg<;>split_ifs<;>norm_num
    by_cases h4:4∣b-a
    · have h2:2∣a+b:=by obtain ⟨r,hr⟩:=h4;exact ⟨a+2*r,by omega⟩
      rw [if_pos h2,if_pos h4,sub_self];exact hnn
    · rw [if_neg h4,sub_zero]
      by_cases h2:2∣a+b
      · rw [if_pos h2]
        by_cases hF:Λ a.toNat*Λ b.toNat*Λ ((a+b)/2).toNat=0
        · rw [hF];exact hnn
        · have hΛa:Λ a.toNat≠0:=fun h=>hF (by rw [h];ring)
          have hΛm:Λ ((a+b)/2).toNat≠0:=fun h=>hF (by rw [h];ring)
          by_cases hae:2∣a
          · rw [if_pos ⟨hae,hΛa⟩]
            have:(0:ℝ)<=(if 2∣a+b∧2∣(a+b)/2∧Λ ((a+b)/2).toNat≠0
                then 1 else 0):=by split_ifs<;>norm_num
            nlinarith
          · have hme:2∣(a+b)/2:=by omega
            rw [if_pos (show 2∣a+b∧2∣(a+b)/2∧Λ ((a+b)/2).toNat≠0 from
              ⟨h2,hme,hΛm⟩)]
            have:(0:ℝ)<=(if 2∣a∧Λ a.toNat≠0 then 1 else 0):=by
              split_ifs<;>norm_num
            nlinarith
      · rw [if_neg h2];exact hnn
  calc
    _ ≤ ∑ a∈ioc u₁ u₂,∑ b∈ioc v₁ v₂,L^3*((if 2∣a∧Λ a.toNat≠0 then (1:ℝ) else 0)+
          (if 2∣a+b∧2∣(a+b)/2∧Λ ((a+b)/2).toNat≠0 then 1 else 0)):= 𝒧                 fun a ha=>𝒧                 fun b hb=>hpt a ha b hb
    _ = L ^3*(∑ a∈ioc u₁ u₂,∑ b∈ioc v₁ v₂,
          (if 2∣a∧Λ a.toNat≠0 then (1:ℝ) else 0)+
        ∑ a∈ioc u₁ u₂,∑ b∈ioc v₁ v₂,
          (if 2∣a+b∧2∣(a+b)/2∧Λ ((a+b)/2).toNat≠0 then (1:ℝ) else 0)):=by
        rw [ <-𝓥                     ,𝒲             ]
        refine 𝒡                rfl fun a _=>?_
        rw [ <-𝓥                     ,𝒲             ]
    _ ≤ L ^ 3 * ((T : ℝ)*(Nat.log 2 T+1)+(T:ℝ)*(Nat.log 2 T+1)):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add
        ·
          rw [𝔎              ]
          calc _<=∑ _b∈ioc v₁ v₂,((Nat.log 2 T:ℝ)+1):=by
                apply 𝒧                ;intro b _
                rw [ <-𝓎                ,𝒯               ,nsmul_eq_mul,mul_one]
                apply card_even_pp_le T
                intro n hn
                simp only [𝒠                ] at hn
                obtain ⟨h1,h2⟩:=mem_ioc hn.1
                exact ⟨by omega,by omega,hn.2.1,hn.2.2⟩
            _ ≤ (T:ℝ)*(Nat.log 2 T+1):=by
                rw [𝒯               ,nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (card_ioc_le v₁ v₂ T hv) (by positivity)
        · calc _  <=  ∑ _a∈ioc u₁ u₂,((Nat.log 2 T:ℝ)+1):=by
                apply 𝒧                ;intro a ha
                obtain ⟨ha1,ha2⟩:=mem_ioc ha
                rw [ <-𝓎                ,𝒯               ,nsmul_eq_mul,mul_one]
                have hc:=Finset.card_le_card_of_injOn (fun b=>(a+b)/2)
                  (s:=(ioc v₁ v₂).filter (fun b=>2∣a+b∧2∣(a+b)/2∧
                    Λ ((a+b)/2).toNat≠0))
                  (t:=(𝒣            (Nat.log 2 T+1)).image (fun j:ℕ=>((2:ℤ)^j)))
                  (fun b hb=>by
                    simp only [𝖖                ,𝔿               ] at hb
                    obtain ⟨hb0,⟨c,hc⟩,hb2,hb3⟩:=hb
                    obtain ⟨hb4,hb5⟩:=mem_ioc hb0
                    have hm:(a+b)/2=c:=by
                      rw [hc];exact 𝔖                        c (by norm_num)
                    show (a+b)/2∈_
                    rw [hm] at hb2 hb3 ⊢
                    exact even_pp_mem_image (by omega) (by omega) hb2 hb3)
                  (fun b hb b' hb' h=>by
                    simp only [𝖖                ,𝔿               ] at hb hb'
                    obtain ⟨_,⟨c,hc⟩,_,_⟩:=hb
                    obtain ⟨_,⟨c',hc'⟩,_,_⟩:=hb'
                    have h':(a+b)/2=(a+b')/2:=h
                    rw [hc,hc',𝔖                        c (by norm_num), 𝔖                        c' (by norm_num)] at h'
                    omega)
                have:=hc.trans 𝕐                   
                rw [𝓣                ] at this
                exact_mod_cast this
            _ ≤ (T:ℝ)*(Nat.log 2 T+1):=by
                rw [𝒯               ,nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (card_ioc_le u₁ u₂ T hu) (by positivity)
    _=2*(T:ℝ)*L^3*(Nat.log 2 T+1):=by ring
end WCS452479
end
section
namespace WCS452479
open C1.A284049
open Filter Topology
open scoped ArithmeticFunction.vonMangoldt
noncomputable def Nn (X:ℕ):ℝ:=(X:ℝ)^((1:ℝ)/3)
theorem Nn_nonneg (X:ℕ):0<=Nn X:=𝓁                (𝒨               _) _
theorem tendsto_Nn:Tendsto Nn atTop atTop:=
  (tendsto_rpow_atTop (by norm_num:(0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
noncomputable def C2:ℝ:=∏' p:{p:ℕ//p.Prime∧2<p},(1-1/((p.val:ℝ)-1)^2)
noncomputable def scaleK (Y:ℝ):ℕ:=Nat.log 4 ⌈Y⌉₊
theorem scaleK_spec {Y:ℝ} (hY:1<=Y):
    Y<=(4:ℝ)^(scaleK Y+1)∧(4:ℝ)^(scaleK Y)<=Y+1:=by
  have hn:⌈Y⌉₊≠0:=by
    have:0<⌈Y⌉₊:=Nat.ceil_pos.mpr (by linarith)
    omega
  constructor
  · have h:=𝔕                        (by norm_num:1<4) ⌈Y⌉₊
    have h':(⌈Y⌉₊:ℝ)<((4^(Nat.log 4 ⌈Y⌉₊).succ:ℕ):ℝ):=by exact_mod_cast h
    push_cast at h'
    exact (𝔌           Y).trans h'.le
  · have h:=𝔮                   4 hn
    have h':((4^Nat.log 4 ⌈Y⌉₊:ℕ):ℝ)<=(⌈Y⌉₊:ℝ):=by exact_mod_cast h
    push_cast at h'
    exact h'.trans (𝕛                   (by linarith)).le
theorem tendsto_scaleK_Nn {M:ℝ} (hM:1<=M):
    Tendsto (fun X:ℕ=>scaleK (M*Nn X)) atTop atTop:=by
  rw [tendsto_atTop]
  intro K
  have hev:=tendsto_Nn.eventually_ge_atTop ((4:ℝ)^(K+1))
  filter_upwards [hev] with X hX
  have hY:1<=M*Nn X:=by
    have:(1:ℝ)<=4^(K+1):=one_le_pow₀ (by norm_num)
    nlinarith
  have h1:=(scaleK_spec hY).1
  have h2:(4:ℝ)^(K+1)<=(4:ℝ)^(scaleK (M*Nn X)+1):=by
    have:Nn X<=M*Nn X:=le_mul_of_one_le_left (Nn_nonneg X) hM
    linarith
  have h3:=(pow_le_pow_iff_right₀ (by norm_num:(1:ℝ)<4)).mp h2
  omega
theorem tendsto_inv_H:Tendsto (fun k:ℕ=>1/((k:ℝ)+2)) atTop (𝓝 0):=by
  have h:Tendsto (fun k:ℕ=>(k:ℝ)+2) atTop atTop:=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  exact h.inv_tendsto_atTop.congr (fun k=>by simp [one_div])
theorem tendsto_pow_div_four_pow:Tendsto (fun k:ℕ=>((k:ℝ)+2)^4/(4:ℝ)^k) atTop (𝓝 0):=by
  have h:=tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num:(1:ℝ)<4)
  have h':=h.const_mul 81
  rw [mul_zero] at h'
  refine squeeze_zero' (Eventually.of_forall fun k=>by positivity) ?_ h'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk':(1:ℝ)<=k:=by exact_mod_cast hk
  have:((k:ℝ)+2)^4<=81*(k:ℝ)^4:=by
    have:(k:ℝ)+2<=3*k:=by linarith
    calc ((k:ℝ)+2)^4<=(3*(k:ℝ))^4:=pow_le_pow_left₀ (by positivity) this 4
      _=81*(k:ℝ)^4:=by ring
  calc ((k:ℝ)+2)^4/(4:ℝ)^k<=81*(k:ℝ)^4/(4:ℝ)^k:=
        div_le_div_of_nonneg_right this (by positivity)
    _=81*((k:ℝ)^4/(4:ℝ)^k):=by ring
theorem abs_floor_sub_le (r:ℝ) (hr:0<=r): |(⌊r⌋₊:ℝ)-r| <=1:=by
  have h1:=𝓰            hr
  have h2:=𝓒                    r
  rw [abs_le];constructor<;>linarith
theorem tendsto_floor_diff {α₁ α₂:ℝ} (h₁:0<=α₁) (h₂:α₁<=α₂):
    Tendsto (fun X:ℕ=>((⌊α₂*Nn X⌋₊:ℝ)-⌊α₁*Nn X⌋₊)/Nn X) atTop (𝓝 (α₂-α₁)):=by
  have hinv:Tendsto (fun X:ℕ=>2/Nn X) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_Nn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun X=>norm_nonneg _) ?_ hinv
  filter_upwards [tendsto_Nn.eventually_gt_atTop 0] with X hX
  rw [𝒦               ]
  have e1:=abs_floor_sub_le (α₂*Nn X) (mul_nonneg (h₁.trans h₂) hX.le)
  have e2:=abs_floor_sub_le (α₁*Nn X) (mul_nonneg h₁ hX.le)
  have he:((⌊α₂*Nn X⌋₊:ℝ)-⌊α₁*Nn X⌋₊)/Nn X-(α₂-α₁)=
      (((⌊α₂*Nn X⌋₊:ℝ)-α₂*Nn X)-((⌊α₁*Nn X⌋₊:ℝ)-α₁*Nn X))/Nn X:=by
    field_simp;try ring
  rw [he,abs_div,abs_of_pos hX]
  apply div_le_div_of_nonneg_right _ hX.le
  calc _<= |(⌊α₂*Nn X⌋₊:ℝ)-α₂*Nn X| + |(⌊α₁*Nn X⌋₊:ℝ)-α₁*Nn X| :=abs_sub _ _
    _<=2:=by linarith
theorem le_two_cutoff (k:ℕ):k<=2*arcDenominatorCutoff k:=by
  unfold arcDenominatorCutoff
  have h1:k<=(k+2)^20:=(Nat.le_add_right k 2).trans (Nat.le_self_pow (by norm_num) _)
  exact h1.trans (Nat.le_mul_of_pos_left _ (by norm_num))
theorem tendsto_two_cutoff:Tendsto (fun k:ℕ=>2*arcDenominatorCutoff k) atTop atTop:=
  tendsto_atTop_mono le_two_cutoff tendsto_id
theorem tendsto_twoC_scale {M:ℝ} (hM:1<=M):
    Tendsto (fun X:ℕ=>2*arcDenominatorCutoff (scaleK (M*Nn X))) atTop atTop:=
  tendsto_two_cutoff.comp (tendsto_scaleK_Nn hM)
theorem tendsto_singC_scale {M:ℝ} (hM:1<=M):
    Tendsto (fun X:ℕ=>singC (2*arcDenominatorCutoff (scaleK (M*Nn X)))) atTop
      (𝓝 (2*C2)):=by
  have h3:=tendsto_singC.comp (tendsto_twoC_scale hM)
  simp only [𝖋                ] at h3
  unfold C2
  exact h3
set_option maxHeartbeats 1000000 in
theorem box_remainder_bound {M:ℝ} (hM:1<=M) {α₁ α₂ β₁ β₂:ℝ} (h₁:0<=α₁) (h₂:α₁<=α₂)
    (h₃:0<=β₁) (h₄:β₁<=β₂) (hαM:α₂<=M) (hβM:β₂<=M):
    ∀ᶠ X:ℕ in atTop,
      |triCount4 ⌊α₁*Nn X⌋₊ ⌊α₂*Nn X⌋₊ ⌊β₁*Nn X⌋₊ ⌊β₂*Nn X⌋₊/Nn X^2-
        singC (2*arcDenominatorCutoff (scaleK (M*Nn X)))*
          ((((⌊α₂*Nn X⌋₊:ℝ)-⌊α₁*Nn X⌋₊)/Nn X)*
            (((⌊β₂*Nn X⌋₊:ℝ)-⌊β₁*Nn X⌋₊)/Nn X)/2)| <=
      37200*64*M^2*(1/((scaleK (M*Nn X):ℝ)+2))+
        8*(2*∑' m, ‖gW m‖)*M*(1/Nn X)+
        1536*M^2*(((scaleK (M*Nn X):ℝ)+2)^4/(4:ℝ)^(scaleK (M*Nn X))):=by
  have hbox:=(tendsto_scaleK_Nn hM).eventually eventually_box_scale
  filter_upwards [hbox,tendsto_Nn.eventually_ge_atTop 1] with X hb hN1
  set N:=Nn X with hNdef
  set k:=scaleK (M*N) with hkdef
  set Xk:ℝ:=(4:ℝ)^(k+1) with hXk
  set H:ℝ:=(k:ℝ)+2 with hHdef
  set T:=2*4^(k+1) with hTdef
  set Kc:=2*∑' m, ‖gW m‖ with hKc
  have hN0:0<N:=by linarith
  have hH1:1<=H:=by rw [hHdef];linarith [𝒨               (α:=ℝ) k]
  have hY:1<=M*N:=by nlinarith [mul_le_mul hM hN1 zero_le_one (by linarith:(0:ℝ)<=M)]
  obtain ⟨hk1,hk2⟩:=scaleK_spec hY
  rw [ <-hkdef] at hk1 hk2
  have hk1':M*N<=Xk:=by rw [hXk];exact hk1
  have hTr:(T:ℝ)=2*Xk:=by
    simp only [hTdef,𝓂           ,𝓆           ,𝒴             ,hXk]
  have hXkN:Xk<=8*M*N:=by
    rw [hXk,pow_succ];linarith
  have h4k:(4:ℝ)^k<=2*M*N:=by linarith
  have hfl (r:ℝ) (hr0:0<=r) (hr:r<=M):⌊r*N⌋₊<=T:=by
    have h1:(⌊r*N⌋₊:ℝ)<=r*N:=𝓰            (mul_nonneg hr0 hN0.le)
    have h2:r*N<=M*N:=mul_le_mul_of_nonneg_right hr hN0.le
    have h3:(⌊r*N⌋₊:ℝ)<=(T:ℝ):=by
      have hX0:0<Xk:=by rw [hXk];positivity
      rw [hTr];linarith
    exact_mod_cast h3
  have hmono (a b:ℝ) (hab:a<=b):⌊a*N⌋₊<=⌊b*N⌋₊:= 𝕠                  (mul_le_mul_of_nonneg_right hab hN0.le)
  set u₁:=⌊α₁*N⌋₊
  set u₂:=⌊α₂*N⌋₊
  set v₁:=⌊β₁*N⌋₊
  set v₂:=⌊β₂*N⌋₊
  have hu:u₁<=u₂:=hmono _ _ h₂
  have hv:v₁<=v₂:=hmono _ _ h₄
  have huT:u₂<=T:=hfl α₂ (h₁.trans h₂) hαM
  have hvT:v₂<=T:=hfl β₂ (h₃.trans h₄) hβM
  have hest:=hb u₁ u₂ v₁ v₂ hu hv huT hvT
  have hlogT:𝒝        T<=2*H:=log_two_mul_four_pow_le k
  have hlog0:0<=𝒝        T:=𝓬                       T
  have hu21:((u₂:ℝ)-u₁)<=T:=by
    have:(u₂:ℝ)<=T:=by exact_mod_cast huT
    have:(0:ℝ)<=u₁:=𝒨               _
    linarith
  have hv21:((v₂:ℝ)-v₁)<=T:=by
    have:(v₂:ℝ)<=T:=by exact_mod_cast hvT
    have:(0:ℝ)<=v₁:=𝒨               _
    linarith
  have hsI:=sum_vonMangoldt_sq_ioc_le u₁ u₂ T hu huT
  have hsJ:=sum_vonMangoldt_sq_ioc_le v₁ v₂ T hv hvT
  have hsqrt:𝒜         (∑ n∈ioc u₁ u₂,(Λ n.toNat)^2)* 𝒜         (∑ n∈ioc v₁ v₂,(Λ n.toNat)^2)<=(T:ℝ)*𝒝        T^2:=by
    have hc:(0:ℝ)<=(T:ℝ)*𝒝        T^2:=by positivity
    have h1:𝒜         (∑ n∈ioc u₁ u₂,(Λ n.toNat)^2)<= 𝒜         ((T:ℝ)*𝒝        T^2):= 𝓊                 (hsI.trans (mul_le_mul_of_nonneg_right hu21 (by positivity)))
    have h2:𝒜         (∑ n∈ioc v₁ v₂,(Λ n.toNat)^2)<= 𝒜         ((T:ℝ)*𝒝        T^2):= 𝓊                 (hsJ.trans (mul_le_mul_of_nonneg_right hv21 (by positivity)))
    calc _<=𝒜         ((T:ℝ)*𝒝        T^2)*𝒜         ((T:ℝ)*𝒝        T^2):=
          mul_le_mul h1 h2 (𝓛                _) (𝓛                _)
      _=_:=Real.mul_self_sqrt hc
  have hXk0:0<Xk:=by positivity
  have hH0:0<H:=by linarith
  have hE : |triCount u₁ u₂ v₁ v₂-singC (2*arcDenominatorCutoff k)*evenCount u₁ u₂ v₁ v₂| <=
      37200*Xk^2/H:=by
    refine hest.trans ?_
    have hT2:(T:ℝ)*𝒝        T^2<=2*Xk*(4*H^2):=by
      have h3:𝒝        T^2<=(2*H)^2:=pow_le_pow_left₀ hlog0 hlogT 2
      calc (T:ℝ)*𝒝        T^2<=(T:ℝ)*(2*H)^2:=
            mul_le_mul_of_nonneg_left h3 (𝒨               _)
        _=2*Xk*(4*H^2):=by rw [hTr];ring
    have hA:30000*Xk^2/H^18<=30000*Xk^2/H:=by
      apply div_le_div_of_nonneg_left (by positivity) hH0
      calc H=H^1:=(pow_one H).symm
        _<=H^18:=pow_le_pow_right₀ hH1 (by norm_num)
    have hB :900*Xk/H^3*(𝒜         (∑ n∈ioc u₁ u₂,(Λ n.toNat)^2)* 𝒜         (∑ n∈ioc v₁ v₂,(Λ n.toNat)^2))<=7200*Xk^2/H:=by
      calc _<=900*Xk/H^3*(2*Xk*(4*H^2)):=
            mul_le_mul_of_nonneg_left (hsqrt.trans hT2) (by positivity)
        _=7200*Xk^2/H:=by field_simp;try ring
    have hsum:30000*Xk^2/H+7200*Xk^2/H=37200*Xk^2/H:=by ring
    linarith
  have hEv:=abs_evenCount_sub_le u₁ u₂ v₁ v₂ hu hv
  have hKs: |singC (2*arcDenominatorCutoff k)| <=Kc:=abs_singC_le _
  have hKc0:0<=Kc:=(abs_nonneg _).trans hKs
  have hT1:1<=T:=by rw [hTdef];exact 𝕈.mpr                      (by positivity)
  have hdiff:=triCount_sub_triCount4_le u₁ u₂ v₁ v₂ T huT hvT hT1
  have hdiff0:0<=triCount u₁ u₂ v₁ v₂-triCount4 u₁ u₂ v₁ v₂:=by
    linarith [triCount4_le u₁ u₂ v₁ v₂]
  have hlog2:(Nat.log 2 T:ℝ)+1<=3*H:=by
    have hT2:T=2^(2*k+3):=by
      rw [hTdef,show (4:ℕ)=2^2 by norm_num,<-pow_mul];ring
    have:Nat.log 2 T=2*k+3:=by rw [hT2];exact 𝖐           (by norm_num) _
    rw [this,hHdef];push_cast;linarith [𝒨               (α:=ℝ) k]
  have hdiffB:triCount u₁ u₂ v₁ v₂-triCount4 u₁ u₂ v₁ v₂<=96*Xk*H^4:=by
    refine hdiff.trans ?_
    have h3:𝒝        T^3<=(2*H)^3:=pow_le_pow_left₀ hlog0 hlogT 3
    have hl0:(0:ℝ)<=(Nat.log 2 T:ℝ)+1:=by positivity
    have hT0:(0:ℝ)<=(T:ℝ):=𝒨               _
    calc 2*(T:ℝ)*𝒝        T^3*((Nat.log 2 T:ℝ)+1)
         <=2*(T:ℝ)*(2*H)^3*(3*H):=by gcongr
      _=96*Xk*H^4:=by rw [hTr];ring
  have hid:triCount4 u₁ u₂ v₁ v₂/N^2-
      singC (2*arcDenominatorCutoff k)*((((u₂:ℝ)-u₁)/N)*(((v₂:ℝ)-v₁)/N)/2)=
      ((triCount u₁ u₂ v₁ v₂-singC (2*arcDenominatorCutoff k)*evenCount u₁ u₂ v₁ v₂)+
        singC (2*arcDenominatorCutoff k)*
          (evenCount u₁ u₂ v₁ v₂-((u₂:ℝ)-u₁)*(((v₂:ℝ)-v₁)/2))-
        (triCount u₁ u₂ v₁ v₂-triCount4 u₁ u₂ v₁ v₂))/N^2:=by
    field_simp;try ring
  rw [hid,abs_div,abs_of_pos (by positivity:(0:ℝ)<N^2)]
  rw [div_le_iff₀ (by positivity:(0:ℝ)<N^2)]
  have hS: |singC (2*arcDenominatorCutoff k)*
      (evenCount u₁ u₂ v₁ v₂-((u₂:ℝ)-u₁)*(((v₂:ℝ)-v₁)/2))| <=Kc*(T/2):=by
    rw [abs_mul]
    exact mul_le_mul hKs (hEv.trans (by linarith)) (abs_nonneg _) hKc0
  have htri:=abs_add_le (triCount u₁ u₂ v₁ v₂-singC (2*arcDenominatorCutoff k)*
    evenCount u₁ u₂ v₁ v₂) (singC (2*arcDenominatorCutoff k)*
      (evenCount u₁ u₂ v₁ v₂-((u₂:ℝ)-u₁)*(((v₂:ℝ)-v₁)/2)))
  have hsub:=abs_sub (triCount u₁ u₂ v₁ v₂-singC (2*arcDenominatorCutoff k)*
    evenCount u₁ u₂ v₁ v₂+singC (2*arcDenominatorCutoff k)*
      (evenCount u₁ u₂ v₁ v₂-((u₂:ℝ)-u₁)*(((v₂:ℝ)-v₁)/2)))
    (triCount u₁ u₂ v₁ v₂-triCount4 u₁ u₂ v₁ v₂)
  rw [abs_of_nonneg hdiff0] at hsub
  have b1:37200*Xk^2/H<=37200*64*M^2*(1/H)*N^2:=by
    have hsq:Xk^2<=(8*M*N)^2:=pow_le_pow_left₀ hXk0.le hXkN 2
    have:37200*64*M^2*(1/H)*N^2=37200*(8*M*N)^2/H:=by
      field_simp;try ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hH0.le
  have b2:Kc*(T/2)<=8*Kc*M*(1/N)*N^2:=by
    have:8*Kc*M*(1/N)*N^2=Kc*(8*M*N):=by field_simp;try ring
    rw [this,hTr]
    apply mul_le_mul_of_nonneg_left _ hKc0
    linarith
  have b3:96*Xk*H^4<=1536*M^2*(H^4/(4:ℝ)^k)*N^2:=by
    have h4pos:(0:ℝ)<4^k:=by positivity
    have hXk':Xk=4*(4:ℝ)^k:=by rw [hXk,pow_succ];ring
    have hsq:((4:ℝ)^k)^2<=(2*M*N)^2:=pow_le_pow_left₀ h4pos.le h4k 2
    have hH4:0<=H^4:=by positivity
    have:1536*M^2*(H^4/(4:ℝ)^k)*N^2=
        96*H^4*(4*(2*M*N)^2)/(4:ℝ)^k:=by
      field_simp;try ring
    rw [this,hXk',le_div_iff₀ h4pos]
    have:96*(4*(4:ℝ)^k)*H^4*(4:ℝ)^k=96*H^4*(4*((4:ℝ)^k)^2):=by
      ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  linarith
theorem tendsto_box {α₁ α₂ β₁ β₂:ℝ} (h₁:0<=α₁) (h₂:α₁<=α₂) (h₃:0<=β₁) (h₄:β₁<=β₂):
    Tendsto (fun X:ℕ=>triCount4 ⌊α₁*Nn X⌋₊ ⌊α₂*Nn X⌋₊ ⌊β₁*Nn X⌋₊ ⌊β₂*Nn X⌋₊/
      Nn X^2) atTop (𝓝 (C2*((α₂-α₁)*(β₂-β₁)))):=by
  set M:=α₂+β₂+1 with hMdef
  have hM:1<=M:=by linarith
  have hαM:α₂<=M:=by linarith
  have hβM:β₂<=M:=by linarith
  have hmain:=(tendsto_singC_scale hM).mul
    (((tendsto_floor_diff h₁ h₂).mul (tendsto_floor_diff h₃ h₄)).div_const 2)
  have hlim:(2*C2)*((α₂-α₁)*(β₂-β₁)/2)=C2*((α₂-α₁)*(β₂-β₁)):=by ring
  rw [hlim] at hmain
  have hzero:Tendsto (fun X:ℕ=>
      37200*64*M^2*(1/((scaleK (M*Nn X):ℝ)+2))+
        8*(2*∑' m, ‖gW m‖)*M*(1/Nn X)+
        1536*M^2*(((scaleK (M*Nn X):ℝ)+2)^4/(4:ℝ)^(scaleK (M*Nn X))))
      atTop (𝓝 0):=by
    have t1:=(tendsto_inv_H.comp (tendsto_scaleK_Nn hM)).const_mul (37200*64*M^2)
    have t2:=(tendsto_const_nhds.div_atTop tendsto_Nn:Tendsto (fun X:ℕ=>1/Nn X) atTop
      (𝓝 0)).const_mul (8*(2*∑' m, ‖gW m‖)*M)
    have t3:=(tendsto_pow_div_four_pow.comp (tendsto_scaleK_Nn hM)).const_mul (1536*M^2)
    have:=(t1.add t2).add t3
    simp only [mul_zero,add_zero] at this
    exact this
  have hrem :Tendsto (fun X:ℕ=>
      triCount4 ⌊α₁*Nn X⌋₊ ⌊α₂*Nn X⌋₊ ⌊β₁*Nn X⌋₊ ⌊β₂*Nn X⌋₊/Nn X^2-
        singC (2*arcDenominatorCutoff (scaleK (M*Nn X)))*
          ((((⌊α₂*Nn X⌋₊:ℝ)-⌊α₁*Nn X⌋₊)/Nn X)*
            (((⌊β₂*Nn X⌋₊:ℝ)-⌊β₁*Nn X⌋₊)/Nn X)/2)) atTop (𝓝 0):=by
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [box_remainder_bound hM h₁ h₂ h₃ h₄ hαM hβM] with X hX
    rw [𝒦               ];exact hX
  have:=hmain.add hrem
  simp only [add_zero] at this
  refine this.congr fun X=>?_
  try simp only [𝕮            ]
  ring
end WCS452479
end
section
namespace WCS452479
open MeasureTheory Set
noncomputable def areaF (α:ℝ):ℝ:=(𝒜         (α^2+8/α)-α)/2
theorem areaF_pos {α:ℝ} (hα:0<α):0<areaF α:=by
  unfold areaF
  have h8:0<8/α:=by positivity
  have h1:α<𝒜         (α^2+8/α):=(Real.lt_sqrt hα.le).2 (by linarith)
  linarith
theorem areaF_curve {α:ℝ} (hα:0<α):α*areaF α*(α+areaF α)=2:=by
  unfold areaF
  have hr2:𝒜         (α^2+8/α)^2=α^2+8/α:=𝓿            (by positivity)
  have h8:α*(8/α)=8:=by field_simp
  linear_combination (α/4)*hr2+(1/4)*h8
theorem areaF_eq_of_curve {a b:ℝ} (ha:0<a) (hb:0<b) (h:a*b*(a+b)=2):
    areaF a=b:=by
  unfold areaF
  have e:a^2+8/a=(a+2*b)^2:=by
    have:8/a=4*b*(a+b):=by
      rw [div_eq_iff ha.ne']
      linear_combination-4*h
    rw [this];ring
  rw [e,𝓔            (by linarith)]
  ring
theorem areaF_antitoneOn:AntitoneOn areaF (Set.Ioi 0):=by
  intro a ha b hb hab
  simp only [İ          ] at ha hb
  have hx:=areaF_pos ha
  have hy:=areaF_pos hb
  have cx:=areaF_curve ha
  have cy:=areaF_curve hb
  by_contra hlt
  rw [not_le] at hlt
  have h1:a*areaF a<b*areaF b:=by
    nlinarith [mul_le_mul_of_nonneg_right hab hx.le,mul_lt_mul_of_pos_left hlt hb]
  have h2:a*areaF a*(a+areaF a)<b*areaF b*(b+areaF b):=
    mul_lt_mul'' h1 (by linarith) (by positivity) (by positivity)
  linarith
noncomputable def areaT (u:ℝ):ℝ:=(2/(u*(1-u)))^((1:ℝ)/3)
noncomputable def areaA (u:ℝ):ℝ:=(1-u)*areaT u
noncomputable def areaA' (u:ℝ):ℝ:=-(areaT u*(1+u)/(3*u))
lemma areaT_pos {u:ℝ} (hu:u∈Ioo (0:ℝ) 1):0<areaT u:=by
  obtain ⟨h0,h1⟩:=hu
  have hp:0<u*(1-u):=mul_pos h0 (by linarith)
  unfold areaT
  exact 𝓜                    (div_pos two_pos hp) _
lemma areaT_cube {u:ℝ} (hu:u∈Ioo (0:ℝ) 1):areaT u^3=2/(u*(1-u)):=by
  obtain ⟨h0,h1⟩:=hu
  have hp:0<u*(1-u):=mul_pos h0 (by linarith)
  unfold areaT
  rw [ <-𝓏                ,<-𝔹             (div_pos two_pos hp).le]
  norm_num
lemma areaT_hasDerivAt {u:ℝ} (hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt areaT (areaT u*(2*u-1)/(3*(u*(1-u)))) u:=by
  obtain ⟨h0,h1⟩:=hu
  have hp:0<u*(1-u):=mul_pos h0 (by linarith)
  have hu0:u≠0:=h0.ne'
  have hu1:1-u≠0:=by linarith
  have hd:HasDerivAt (fun v:ℝ=>v*(1-v)) (1-2*u) u:=by
    have:=(hasDerivAt_id' u).mul ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u))
    exact this.congr_deriv (by simp only [Pi.sub_apply];ring)
  have hX:HasDerivAt (fun v:ℝ=>2/(v*(1-v))) (-(2*(1-2*u))/(u*(1-u))^2) u:=by
    have:=(hasDerivAt_const u (2:ℝ)).div hd hp.ne'
    exact this.congr_deriv (by ring)
  have hX0:(2/(u*(1-u)))≠0:=(div_pos two_pos hp).ne'
  have:=hX.rpow_const (p:=(1:ℝ)/3) (Or.inl hX0)
  unfold areaT
  refine this.congr_deriv ?_
  rw [Real.rpow_sub_one hX0]
  field_simp<;>ring
lemma areaA_hasDerivAt {u:ℝ} (hu:u∈Ioo (0:ℝ) 1):HasDerivAt areaA (areaA' u) u:=by
  have hu0:u≠0:=hu.1.ne'
  have hu1:1-u≠0:=by linarith [hu.2]
  have:=((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u)).mul (areaT_hasDerivAt hu)
  have h:HasDerivAt (fun y=>(1-y)*areaT y) (areaA' u) u:=by
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply]
    unfold areaA'
    field_simp
    ring
  exact h
lemma areaA_pos {u:ℝ} (hu:u∈Ioo (0:ℝ) 1):0<areaA u:=
  mul_pos (by linarith [hu.2]) (areaT_pos hu)
lemma areaF_areaA {u:ℝ} (hu:u∈Ioo (0:ℝ) 1):areaF (areaA u)=u*areaT u:=by
  have hT:=areaT_pos hu
  have hc:=areaT_cube hu
  have hp:0<u*(1-u):=mul_pos hu.1 (by linarith [hu.2])
  have hu0:u≠0:=hu.1.ne'
  have hu1:1-u≠0:=by linarith [hu.2]
  refine areaF_eq_of_curve (areaA_pos hu) (mul_pos hu.1 hT) ?_
  unfold areaA
  calc (1-u)*areaT u*(u*areaT u)*((1-u)*areaT u+u*areaT u)
      =u*(1-u)*areaT u^3:=by ring
    _=2:=by rw [hc];field_simp
lemma areaA_left_inv {u:ℝ} (hu:u∈Ioo (0:ℝ) 1):
    areaF (areaA u)/(areaA u+areaF (areaA u))=u:=by
  have hT:=areaT_pos hu
  rw [areaF_areaA hu]
  unfold areaA
  have e:(1-u)*areaT u+u*areaT u=areaT u:=by ring
  rw [e,mul_div_assoc,div_self hT.ne',mul_one]
lemma areaA_injOn:InjOn areaA (Ioo (0:ℝ) 1):=by
  intro u hu v hv huv
  rw [ <-areaA_left_inv hu,<-areaA_left_inv hv,huv]
lemma areaA_image:areaA '' Ioo (0:ℝ) 1=Ioi (0:ℝ):=by
  ext a
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact areaA_pos hu
  · intro ha
    rw [mem_Ioi] at ha
    have hb:=areaF_pos ha
    have hc:=areaF_curve ha
    set b:=areaF a with hbdef
    have hab:0<a+b:=by linarith
    have hu:b/(a+b)∈Ioo (0:ℝ) 1:=
      ⟨by positivity,by rw [div_lt_one hab];linarith⟩
    refine ⟨b/(a+b),hu,?_⟩
    have hT:areaT (b/(a+b))=a+b:=by
      unfold areaT
      have hab':a+b≠0:=hab.ne'
      have e:b/(a+b)*(1-b/(a+b))=a*b/(a+b)^2:=by
        field_simp
        ring
      have e2:2/(b/(a+b)*(1-b/(a+b)))=(a+b)^3:=by
        rw [e,div_div_eq_mul_div,div_eq_iff (by positivity)]
        linear_combination-(a+b)^2*hc
      rw [e2,show ((1:ℝ)/3)=((3:ℕ):ℝ)⁻¹ by norm_num,
        Real.pow_rpow_inv_natCast hab.le (by norm_num)]
    unfold areaA
    rw [hT]
    have hab':a+b≠0:=hab.ne'
    field_simp
    ring
lemma area_integrand {u:ℝ} (hu:u∈Ioo (0:ℝ) 1):
    |areaA' u| •areaF (areaA u)=
      (2:ℝ)^((2:ℝ)/3)/3*(u^((1:ℝ)/3-1)*(1-u)^((1:ℝ)/3-1)+
        u^((4:ℝ)/3-1)*(1-u)^((1:ℝ)/3-1)):=by
  obtain ⟨h0,h1⟩:=hu
  have h1':0<1-u:=by linarith
  have hT:=areaT_pos ⟨h0,h1⟩
  have hp:0<u*(1-u):=mul_pos h0 h1'
  rw [smul_eq_mul,areaF_areaA ⟨h0,h1⟩,areaA',abs_neg,abs_of_pos (by positivity)]
  have e1:(1:ℝ)/3-1=-(2/3):=by norm_num
  have e2:(4:ℝ)/3-1=1+-(2/3):=by norm_num
  rw [e1,e2,𝓙             h0,𝔒            ]
  have hT2:areaT u^2=(2:ℝ)^((2:ℝ)/3)*
      (u^(-(2/3:ℝ))*(1-u)^(-(2/3:ℝ))):=by
    unfold areaT
    have e3:(1:ℝ)/3*((2:ℕ):ℝ)=2/3:=by norm_num
    rw [ <-𝓏                ,<-𝔹             (div_pos two_pos hp).le,e3,
      Real.div_rpow (by norm_num) hp.le,𝓦             h0.le h1'.le,𝒹             h0.le, 𝒹             h1'.le]
    ring
  have e4:areaT u*(1+u)/(3*u)*(u*areaT u)=areaT u^2*(1+u)/3:=by
    field_simp
  rw [e4,hT2]
  ring
lemma area_beta_integrand_eq {p q x:ℝ} (hx:x∈𝖎        (0:ℝ) 1):
    ((x^(p-1)*(1-x)^(q-1):ℝ):ℂ)=
      (x:ℂ)^((p:ℂ)-1)*(1-(x:ℂ))^((q:ℂ)-1):=by
  rw [𝓳              zero_le_one] at hx
  obtain ⟨h0,h1⟩:=hx
  push_cast
  rw [𝕑                   h0,𝕑                   (by linarith)]
  push_cast
  ring_nf
lemma area_beta_intervalIntegrable {p q:ℝ} (hp:0<p) (hq:0<q):
    IntervalIntegrable (fun x:ℝ=>x^(p-1)*(1-x)^(q-1)) volume 0 1:=by
  have hc:=Complex.betaIntegral_convergent (u:=(p:ℂ)) (v:=(q:ℂ)) (by simpa using hp)
    (by simpa using hq)
  have hn:=hc.norm
  rw [intervalIntegrable_iff] at hn ⊢
  refine hn.congr_fun (fun x hx=>?_) measurableSet_uIoc
  rw [Set.uIoc_of_le zero_le_one] at hx
  have hx':x∈𝖎        (0:ℝ) 1:=by
    rw [𝓳              zero_le_one];exact ⟨hx.1.le,hx.2⟩
  simp only
  rw [ <-area_beta_integrand_eq hx',𝒩                ,𝒦               ,abs_of_nonneg]
  have h0:0<=x:=hx.1.le
  have h1:0<=1-x:=by linarith [hx.2]
  positivity
theorem area_beta_real {p q:ℝ} (hp:0<p) (hq:0<q):
    ∫ x in (0:ℝ)..1,x^(p-1)*(1-x)^(q-1)= 𝒾          p*𝒾          q/𝒾          (p+q):=by
  have h:=Complex.Gamma_mul_Gamma_eq_betaIntegral (s:=(p:ℂ)) (t:=(q:ℂ))
    (by simpa using hp) (by simpa using hq)
  have hB:𝖂                    (p:ℂ) (q:ℂ)=
      ((∫ x in (0:ℝ)..1,x^(p-1)*(1-x)^(q-1):ℝ):ℂ):=by
    rw [𝖂                   ,<-intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx=>?_
    exact (area_beta_integrand_eq hx).symm
  rw [hB,<-𝕕                 ,𝕊                   ,𝕊                   , 𝕊                   ] at h
  have h':𝒾          p*𝒾          q= 𝒾          (p+q)*∫ x in (0:ℝ)..1,x^(p-1)*(1-x)^(q-1):=by
    exact_mod_cast h
  have hG:𝒾          (p+q)≠0:=(𝕎                     (by linarith)).ne'
  field_simp
  linarith
lemma area_beta_setIntegral {p q:ℝ} (hp:0<p) (hq:0<q):
    ∫ x in Set.Ioo (0:ℝ) 1,x^(p-1)*(1-x)^(q-1)= 𝒾          p*𝒾          q/𝒾          (p+q):=by
  rw [ <-integral_Ioc_eq_integral_Ioo,<-intervalIntegral.integral_of_le zero_le_one]
  exact area_beta_real hp hq
lemma area_beta_integrableOn {p q:ℝ} (hp:0<p) (hq:0<q):
    IntegrableOn (fun x:ℝ=>x^(p-1)*(1-x)^(q-1)) (Set.Ioo (0:ℝ) 1):=by
  have:=area_beta_intervalIntegrable hp hq
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at this
  exact this
lemma area_cov (g:ℝ->ℝ):
    ∫ a in Ioi (0:ℝ),g a=∫ u in Ioo (0:ℝ) 1, |areaA' u| •g (areaA u):=by
  rw [ <-areaA_image]
  exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u hu=>(areaA_hasDerivAt hu).hasDerivWithinAt) areaA_injOn g
lemma area_int1:IntegrableOn (fun u:ℝ=>u^((1:ℝ)/3-1)*(1-u)^((1:ℝ)/3-1))
    (Ioo (0:ℝ) 1):=
  area_beta_integrableOn (by norm_num) (by norm_num)
lemma area_int2:IntegrableOn (fun u:ℝ=>u^((4:ℝ)/3-1)*(1-u)^((1:ℝ)/3-1))
    (Ioo (0:ℝ) 1):=
  area_beta_integrableOn (by norm_num) (by norm_num)
lemma area_eq_beta:
    ∫ u in Ioo (0:ℝ) 1, |areaA' u| •areaF (areaA u)=
      ∫ u in Ioo (0:ℝ) 1,(2:ℝ)^((2:ℝ)/3)/3*
        (u^((1:ℝ)/3-1)*(1-u)^((1:ℝ)/3-1)+
          u^((4:ℝ)/3-1)*(1-u)^((1:ℝ)/3-1)):=
  setIntegral_congr_fun measurableSet_Ioo (fun _ hu=>area_integrand hu)
theorem integrableOn_areaF:MeasureTheory.IntegrableOn areaF (Set.Ioi 0):=by
  rw [ <-areaA_image,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun u hu=>(areaA_hasDerivAt hu).hasDerivWithinAt) areaA_injOn]
  have h:IntegrableOn (fun u:ℝ=>(2:ℝ)^((2:ℝ)/3)/3*
      (u^((1:ℝ)/3-1)*(1-u)^((1:ℝ)/3-1)+
        u^((4:ℝ)/3-1)*(1-u)^((1:ℝ)/3-1))) (Ioo (0:ℝ) 1):=
    (area_int1.add area_int2).const_mul _
  exact h.congr_fun (fun u hu=>(area_integrand hu).symm) measurableSet_Ioo
theorem integral_areaF:∫ α in Set.Ioi (0:ℝ),areaF α= 𝒾          (1/3)^2/((2:ℝ)^((1:ℝ)/3)*𝒾          (2/3)):=by
  rw [area_cov areaF,area_eq_beta,integral_const_mul,integral_add area_int1 area_int2,
    area_beta_setIntegral (p:=1/3) (q:=1/3) (by norm_num) (by norm_num),
    area_beta_setIntegral (p:=4/3) (q:=1/3) (by norm_num) (by norm_num)]
  have g1:𝒾          ((4:ℝ)/3)=1/3*𝒾          (1/3):=by
    rw [show (4:ℝ)/3=1/3+1 by norm_num,𝖗                  (by norm_num)]
  have g2:𝒾          ((4:ℝ)/3+1/3)=2/3*𝒾          (2/3):=by
    rw [show (4:ℝ)/3+1/3=2/3+1 by norm_num,𝖗                  (by norm_num)]
  have g3:𝒾          ((1:ℝ)/3+1/3)=𝒾          (2/3):=by norm_num
  rw [g1,g2,g3]
  have hG:0<𝒾          (2/3):=𝕎                     (by norm_num)
  have hc:(0:ℝ)<2^((1:ℝ)/3):=by positivity
  have h23:(2:ℝ)^((2:ℝ)/3)=2/2^((1:ℝ)/3):=by
    rw [eq_div_iff hc.ne',<-𝓙             two_pos]
    norm_num
  rw [h23]
  have hG0:𝒾          (2/3)≠0:=hG.ne'
  have hc0:(2:ℝ)^((1:ℝ)/3)≠0:=hc.ne'
  field_simp
  ring
end WCS452479
end
section
namespace WCS452479
open C1.A284049
open Filter Topology
open scoped ArithmeticFunction.vonMangoldt
theorem region_iff {α β:ℝ} (hα:0<α) (hβ:0<β):
    α*β*(α+β)<=2↔β<=areaF α:=by
  have hf:=areaF_pos hα
  have hc:=areaF_curve hα
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have:α*areaF α*(α+areaF α)<α*β*(α+β):=by
      have h1:α*areaF α<α*β:=mul_lt_mul_of_pos_left hlt hα
      have h2:α+areaF α<α+β:=by linarith
      exact mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    linarith
  · intro h
    have h1:α*β<=α*areaF α:=mul_le_mul_of_nonneg_left h hα.le
    have h2:α+β<=α+areaF α:=by linarith
    calc α*β*(α+β)<=α*areaF α*(α+areaF α):=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _=2:=hc
theorem areaF_le_two_div_sq {α:ℝ} (hα:0<α):areaF α<=2/α^2:=by
  have hf:=areaF_pos hα
  have hc:=areaF_curve hα
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_pos hα hf,mul_pos (mul_pos hα hf) hf]
theorem areaF_le_of_ge {α δ:ℝ} (hδ:0<δ) (hδ1:δ<=1) (hα:2/δ<=α):areaF α<=δ:=by
  have hα0:0<α:=lt_of_lt_of_le (by positivity) hα
  refine (areaF_le_two_div_sq hα0).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h1:(2/δ)^2<=α^2:=pow_le_pow_left₀ (by positivity) hα 2
  have h2:(2/δ)^2=4/δ^2:=by ring
  rw [h2,div_le_iff₀ (by positivity)] at h1
  nlinarith
theorem inv_sq_le_areaF {α:ℝ} (hα:1<=α):1/α^2<=areaF α:=by
  have hα0:0<α:=by linarith
  rw [ <-region_iff hα0 (by positivity)]
  have:α*(1/α^2)*(α+1/α^2)=1+1/α^3:=by field_simp;try ring
  rw [this]
  have:1/α^3<=1:=by
    rw [div_le_one (by positivity)];exact one_le_pow₀ hα
  linarith
theorem Nn_cube (X:ℕ):Nn X^3=X:=by
  unfold Nn
  rw [show ((1:ℝ)/3)=((3:ℕ):ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (𝒨               _) (by norm_num)
theorem region_int_iff (X:ℕ) (hX:0<Nn X) {a b:ℤ} (ha:0<a) (hb:0<b):
    a*b*(a+b)<=2*(X:ℤ)↔(b:ℝ)/Nn X<=areaF ((a:ℝ)/Nn X):=by
  have ha':(0:ℝ)<a:=by exact_mod_cast ha
  have hb':(0:ℝ)<b:=by exact_mod_cast hb
  rw [ <-region_iff (by positivity) (by positivity)]
  have hcube:=Nn_cube X
  have he:(a:ℝ)/Nn X*((b:ℝ)/Nn X)*((a:ℝ)/Nn X+(b:ℝ)/Nn X)=
      ((a*b*(a+b):ℤ):ℝ)/X:=by
    rw [ <-hcube];push_cast;try ring
  rw [he,div_le_iff₀ (by rw [ <-hcube];positivity)]
  constructor
  · intro h;have:((a*b*(a+b):ℤ):ℝ)<=((2*(X:ℤ):ℤ):ℝ):=by exact_mod_cast h
    push_cast at this ⊢;linarith
  · intro h
    have:((a*b*(a+b):ℤ):ℝ)<=((2*(X:ℤ):ℤ):ℝ):=by push_cast at h ⊢;linarith
    exact_mod_cast this
noncomputable def fullSum (X:ℕ):ℝ:=∑ p∈ioc 0 (2*X)×ˢ ioc 0 (2*X),abTerm X p.1 p.2
noncomputable def bulkSum (X v:ℕ):ℝ:=
  ∑ p∈(ioc 0 (2*X)×ˢ ioc 0 (2*X)).filter (fun p=>(v:ℤ)<p.1∧(v:ℤ)<p.2),
    abTerm X p.1 p.2
noncomputable def cuspSum (X v:ℕ):ℝ:=
  ∑ p∈(ioc 0 (2*X)×ˢ ioc 0 (2*X)).filter (fun p=>p.1<=(v:ℤ)),abTerm X p.1 p.2
theorem bulkSum_le_fullSum (X v:ℕ):bulkSum X v<=fullSum X:= 𝒱                                     (𝖄                    _ _)
    (fun p _ _=>abTerm_nonneg X p.1 p.2)
theorem cuspSum_symm (X v:ℕ):
    cuspSum X v=∑ p∈(ioc 0 (2*X)×ˢ ioc 0 (2*X)).filter (fun p=>p.2<=(v:ℤ)),
      abTerm X p.1 p.2:=by
  unfold cuspSum
  refine 𝕥                (fun p=>(p.2,p.1)) (fun p=>(p.2,p.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp;simp only [𝒠                ,𝒶                 ] at hp ⊢;tauto
  · intro p hp;simp only [𝒠                ,𝒶                 ] at hp ⊢;tauto
  · intro p _;rfl
  · intro p _;rfl
  · intro p _;exact abTerm_symm X p.1 p.2
theorem fullSum_le (X v:ℕ):fullSum X<=bulkSum X v+2*cuspSum X v:=by
  unfold fullSum
  set S:=ioc 0 (2*X)×ˢ ioc 0 (2*X)
  have hsplit:=𝓗                                    S
    (fun p:ℤ×ℤ=>(v:ℤ)<p.1∧(v:ℤ)<p.2) (fun p=>abTerm X p.1 p.2)
  rw [ <-hsplit]
  have hrest:∑ p∈S.filter (fun p:ℤ×ℤ=>¬((v:ℤ)<p.1∧(v:ℤ)<p.2)),
      abTerm X p.1 p.2<=cuspSum X v+cuspSum X v:=by
    nth_rewrite 2 [cuspSum_symm]
    rw [cuspSum]
    have hsub:S.filter (fun p:ℤ×ℤ=>¬((v:ℤ)<p.1∧(v:ℤ)<p.2))⊆
        S.filter (fun p=>p.1<=(v:ℤ))∪S.filter (fun p=>p.2<=(v:ℤ)):=by
      intro p hp
      simp only [𝒠                ,𝕦               ] at hp ⊢
      by_cases h:p.1<=(v:ℤ)
      · exact Or.inl ⟨hp.1,h⟩
      · exact Or.inr ⟨hp.1,by omega⟩
    calc _  <=∑ p∈S.filter (fun p=>p.1<=(v:ℤ))∪S.filter (fun p=>p.2<=(v:ℤ)),
          abTerm X p.1 p.2:= 𝒱                                     hsub (fun p _ _=>abTerm_nonneg X p.1 p.2)
      _ ≤ _ :=by
          have h:=Finset.sum_union_inter (s₁:=S.filter (fun p=>p.1<=(v:ℤ)))
            (s₂:=S.filter (fun p=>p.2<=(v:ℤ))) (f:=fun p:ℤ×ℤ=>abTerm X p.1 p.2)
          have h0:0<=∑ p∈S.filter (fun p=>p.1<=(v:ℤ))∩S.filter (fun p=>p.2<=(v:ℤ)),
              abTerm X p.1 p.2:=𝓉                 (fun p _=>abTerm_nonneg X p.1 p.2)
          linarith
  unfold bulkSum
  linarith
noncomputable def boxSet (u₁ u₂ v₁ v₂:ℕ):Finset (ℤ×ℤ):=ioc u₁ u₂×ˢ ioc v₁ v₂
theorem triCount4_eq_sum (u₁ u₂ v₁ v₂:ℕ):
    triCount4 u₁ u₂ v₁ v₂=∑ p∈boxSet u₁ u₂ v₁ v₂,
      (if 4∣p.2-p.1 then Λ p.1.toNat*Λ p.2.toNat*Λ ((p.1+p.2)/2).toNat else 0):=by
  rw [triCount4,boxSet,𝕖                 ]
theorem abTerm_le_ite (X:ℕ) (a b:ℤ):
    abTerm X a b<=(if 4∣b-a then Λ a.toNat*Λ b.toNat*Λ ((a+b)/2).toNat else 0):=by
  unfold abTerm
  have hnn:0<=Λ a.toNat*Λ b.toNat*Λ ((a+b)/2).toNat:=
    mul_nonneg (mul_nonneg 𝒞                                    
      𝒞                                    ) 𝒞                                    
  by_cases h4:4∣b-a
  · rw [if_pos h4];split_ifs<;>linarith
  · rw [if_neg h4];split_ifs with h
    · exact absurd h.1 h4
    · exact le_rfl
theorem abTerm_eq_ite_of_region (X:ℕ) {a b:ℤ} (h:a*b*(a+b)<=2*(X:ℤ)):
    abTerm X a b=(if 4∣b-a then Λ a.toNat*Λ b.toNat*Λ ((a+b)/2).toNat else 0):=by
  unfold abTerm
  by_cases h4:4∣b-a
  · rw [if_pos ⟨h4,h⟩,if_pos h4]
  · rw [if_neg (fun h'=>h4 h'.1),if_neg h4]
theorem region_le_two_X {X:ℕ} {a b:ℤ} (ha:0<a) (hb:0<b)
    (h:a*b*(a+b)<=2*(X:ℤ)):a<=2*(X:ℤ)∧b<=2*(X:ℤ):=by
  have h1:1<=a*b:=one_le_mul_of_one_le_of_one_le (by omega) (by omega)
  constructor<;>nlinarith
noncomputable def stripA (δ:ℝ) (K j:ℕ):ℝ:=δ+j*((2/δ-δ)/K)
noncomputable def topIn (δ:ℝ) (K j:ℕ):ℝ:=max δ (areaF (stripA δ K (j+1)))
noncomputable def topOut (δ:ℝ) (K j:ℕ):ℝ:=max δ (areaF (stripA δ K j))
theorem stripA_zero (δ:ℝ) (K:ℕ):stripA δ K 0=δ:=by simp [stripA]
theorem stripA_K (δ:ℝ) {K:ℕ} (hK:0<K):stripA δ K K=2/δ:=by
  unfold stripA
  have:(K:ℝ)≠0:=by exact_mod_cast hK.ne'
  field_simp;try ring
theorem stripA_mono (δ:ℝ) (hδ:0<δ) (hδ1:δ<=1) (K:ℕ):Monotone (stripA δ K):=by
  intro i j hij
  unfold stripA
  have hh:0<=(2/δ-δ)/K:=by
    apply div_nonneg _ (𝒨               _)
    have:1<=2/δ:=by rw [le_div_iff₀ hδ];linarith
    linarith
  have:(i:ℝ)<=j:=by exact_mod_cast hij
  nlinarith
end WCS452479
end
section
namespace WCS452479
open C1.A284049
open Filter Topology
open scoped ArithmeticFunction.vonMangoldt
theorem floor_mono_N {N a b:ℝ} (hN:0<=N) (hab:a<=b):⌊a*N⌋₊<=⌊b*N⌋₊:= 𝕠                  (mul_le_mul_of_nonneg_right hab hN)
theorem lt_of_floor_lt {r:ℝ} {z:ℤ} (hr:0<=r) (h:((⌊r⌋₊:ℕ):ℤ)<z):r<z:=by
  have h1:=𝓒                    r
  have h2:((⌊r⌋₊:ℕ):ℝ)+1<=(z:ℝ):=by
    have:((⌊r⌋₊:ℕ):ℤ)+1<=z:=h
    exact_mod_cast this
  linarith
theorem le_of_le_floor {r:ℝ} {z:ℤ} (hz:0<=z) (h:z<=((⌊r⌋₊:ℕ):ℤ)) (hr:0<=r):
    (z:ℝ)<=r:=by
  have h1:((⌊r⌋₊:ℕ):ℝ)<=r:=𝓰            hr
  have h2:(z:ℝ)<=((⌊r⌋₊:ℕ):ℝ):=by exact_mod_cast h
  linarith
theorem le_floor_of_le {r:ℝ} {z:ℤ} (hz:0<=z) (h:(z:ℝ)<=r):z<=((⌊r⌋₊:ℕ):ℤ):=by
  have h1:((z.toNat:ℕ):ℝ)<=r:=by
    have e1:((z.toNat:ℕ):ℤ)=z:=𝕜                   hz
    have e2:((z.toNat:ℕ):ℝ)=(z:ℝ):=by exact_mod_cast e1
    rw [e2];exact h
  have h2:z.toNat<=⌊r⌋₊:=Nat.le_floor h1
  omega
theorem boxes_disjoint (u:ℕ->ℕ) (hu:Monotone u) (w:ℕ->ℕ) (v:ℕ) (K:ℕ):
    ((𝒣            K:Finset ℕ):Set ℕ).PairwiseDisjoint
      (fun j=>boxSet (u j) (u (j+1)) v (w j)):=by
  intro i _ j _ hij
  simp only [ľ             ]
  rw [𝕏                   ]
  intro p hpi hpj
  simp only [boxSet,𝒶                 ] at hpi hpj
  obtain ⟨hi1,hi2⟩:=mem_ioc hpi.1
  obtain ⟨hj1,hj2⟩:=mem_ioc hpj.1
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have:=hu (show i+1<=j by omega)
    have:((u (i+1):ℕ):ℤ)<=u j:=by exact_mod_cast this
    omega
  · have:=hu (show j+1<=i by omega)
    have:((u (j+1):ℕ):ℤ)<=u i:=by exact_mod_cast this
    omega
theorem inner_le_bulk (X:ℕ) {δ:ℝ} (hδ:0<δ) (hδ1:δ<=1) (K:ℕ) (hN:0<Nn X):
    ∑ j ∈𝒣            K,triCount4 ⌊stripA δ K j*Nn X⌋₊ ⌊stripA δ K (j+1)*Nn X⌋₊
        ⌊δ*Nn X⌋₊ ⌊topIn δ K j*Nn X⌋₊<=bulkSum X ⌊δ*Nn X⌋₊:=by
  set N:=Nn X
  set u:ℕ->ℕ:=fun j=>⌊stripA δ K j*N⌋₊ with hu
  set v:=⌊δ*N⌋₊
  set w:ℕ->ℕ:=fun j=>⌊topIn δ K j*N⌋₊ with hw
  have humono:Monotone u:=fun i j hij=>floor_mono_N hN.le (stripA_mono δ hδ hδ1 K hij)
  have hstrip_ge (j:ℕ):δ<=stripA δ K j:=by
    have:=stripA_mono δ hδ hδ1 K (𝓠           j);rwa [stripA_zero] at this
  have hvu (j:ℕ):v<=u j:=floor_mono_N hN.le (hstrip_ge j)
  have hin:∀ j∈𝒣            K,∀ p∈boxSet (u j) (u (j+1)) v (w j),
      (if 4∣p.2-p.1 then Λ p.1.toNat*Λ p.2.toNat*Λ ((p.1+p.2)/2).toNat else 0)=
        abTerm X p.1 p.2∧
      p∈(ioc 0 (2*X)×ˢ ioc 0 (2*X)).filter (fun p=>(v:ℤ)<p.1∧(v:ℤ)<p.2):=by
    intro j _ p hp
    simp only [boxSet,𝒶                 ] at hp
    obtain ⟨ha1,ha2⟩:=mem_ioc hp.1
    obtain ⟨hb1,hb2⟩:=mem_ioc hp.2
    have hva:(v:ℤ)<p.1:=lt_of_le_of_lt (by exact_mod_cast hvu j) ha1
    have ha0:0<p.1:=lt_of_le_of_lt (by positivity) hva
    have hb0:0<p.2:=lt_of_le_of_lt (by positivity) hb1
    have hbδ:δ*N<p.2:=lt_of_floor_lt (by positivity) hb1
    have hbtop:(p.2:ℝ)<=topIn δ K j*N:=
      le_of_le_floor hb0.le hb2 (mul_nonneg ((le_max_left _ _).trans' hδ.le) hN.le)
    have htop:topIn δ K j=areaF (stripA δ K (j+1)):=by
      unfold topIn
      rcases le_total δ (areaF (stripA δ K (j+1))) with h | h
      · exact max_eq_right h
      · exfalso
        have:topIn δ K j=δ:=max_eq_left h
        rw [this] at hbtop
        linarith
    have haα:(p.1:ℝ)<=stripA δ K (j+1)*N:=
      le_of_le_floor ha0.le ha2 (mul_nonneg ((hstrip_ge _).trans' hδ.le) hN.le)
    have hreg:p.1*p.2*(p.1+p.2)<=2*(X:ℤ):=by
      rw [region_int_iff X hN ha0 hb0]
      have hpos:(0:ℝ)<(p.1:ℝ)/N:=by
        have:(0:ℝ)<p.1:=by exact_mod_cast ha0
        positivity
      have h1:(p.1:ℝ)/N<=stripA δ K (j+1):=by rw [div_le_iff₀ hN];exact haα
      have h2:=areaF_antitoneOn hpos (show stripA δ K (j+1)∈Set.Ioi 0 from
        lt_of_lt_of_le hδ (hstrip_ge _)) h1
      have h3:(p.2:ℝ)/N<=areaF (stripA δ K (j+1)):=by
        rw [div_le_iff₀ hN,<-htop];exact hbtop
      linarith
    obtain ⟨ha2X,hb2X⟩:=region_le_two_X ha0 hb0 hreg
    refine ⟨(abTerm_eq_ite_of_region X hreg).symm,?_⟩
    simp only [𝒠                ,𝒶                 ,ioc,𝒪             ]
    push_cast
    exact ⟨⟨⟨ha0,ha2X⟩,⟨hb0,hb2X⟩⟩,hva,by omega⟩
  calc
    _ = ∑ j∈𝒣            K,∑ p∈boxSet (u j) (u (j+1)) v (w j),abTerm X p.1 p.2:=by
        refine 𝒡                rfl fun j hj=>?_
        rw [triCount4_eq_sum]
        exact 𝒡                rfl fun p hp=>(hin j hj p hp).1
    _ = ∑ p∈(𝒣            K).biUnion (fun j=>boxSet (u j) (u (j+1)) v (w j)),
          abTerm X p.1 p.2:=(𝕗                  (boxes_disjoint u humono w v K)).symm
    _ ≤ bulkSum X v:=by
        apply 𝒱                                     _ (fun p _ _=>abTerm_nonneg X p.1 p.2)
        intro p hp
        obtain ⟨j,hj,hpj⟩:=𝕘.mp                  hp
        exact (hin j hj p hpj).2
theorem bulk_le_outer (X:ℕ) {δ:ℝ} (hδ:0<δ) (hδ1:δ<=1) {K:ℕ} (hK:0<K)
    (hN:0<Nn X):
    bulkSum X ⌊δ*Nn X⌋₊<=∑ j∈𝒣            K,triCount4 ⌊stripA δ K j*Nn X⌋₊
        ⌊stripA δ K (j+1)*Nn X⌋₊ ⌊δ*Nn X⌋₊ ⌊topOut δ K j*Nn X⌋₊:=by
  set N:=Nn X
  set u:ℕ->ℕ:=fun j=>⌊stripA δ K j*N⌋₊ with hu
  set v:=⌊δ*N⌋₊
  set w:ℕ->ℕ:=fun j=>⌊topOut δ K j*N⌋₊ with hw
  have humono:Monotone u:=fun i j hij=>floor_mono_N hN.le (stripA_mono δ hδ hδ1 K hij)
  have hstrip_ge (j:ℕ):δ<=stripA δ K j:=by
    have:=stripA_mono δ hδ hδ1 K (𝓠           j);rwa [stripA_zero] at this
  have hu0:u 0=v:=by
    show ⌊stripA δ K 0*N⌋₊=⌊δ*N⌋₊
    rw [stripA_zero]
  have hcover:∀ p∈(ioc 0 (2*X)×ˢ ioc 0 (2*X)).filter
      (fun p=>(v:ℤ)<p.1∧(v:ℤ)<p.2),abTerm X p.1 p.2≠0->
      p∈(𝒣            K).biUnion (fun j=>boxSet (u j) (u (j+1)) v (w j)):=by
    intro p hp hne
    simp only [𝒠                ,𝒶                 ] at hp
    obtain ⟨⟨hpa,hpb⟩,hva,hvb⟩:=hp
    obtain ⟨ha1,ha2⟩:=mem_ioc hpa
    obtain ⟨hb1,hb2⟩:=mem_ioc hpb
    have ha0:0<p.1:=by omega
    have hb0:0<p.2:=by omega
    have hreg:p.1*p.2*(p.1+p.2)<=2*(X:ℤ):=by
      by_contra h
      apply hne
      unfold abTerm
      rw [if_neg (fun h'=>h h'.2)]
    have hreg':=(region_int_iff X hN ha0 hb0).mp hreg
    have hapos:(0:ℝ)<(p.1:ℝ)/N:=by
      have:(0:ℝ)<p.1:=by exact_mod_cast ha0
      positivity
    have hbδ:δ<(p.2:ℝ)/N:=by
      rw [lt_div_iff₀ hN];exact lt_of_floor_lt (by positivity) hvb
    have haδ:δ<(p.1:ℝ)/N:=by
      rw [lt_div_iff₀ hN];exact lt_of_floor_lt (by positivity) hva
    have haR:(p.1:ℝ)/N<2/δ:=by
      by_contra h
      push_neg at h
      have:=areaF_le_of_ge hδ hδ1 h
      linarith
    have haK:p.1<=(u K:ℤ):=by
      simp only [hu,stripA_K δ hK]
      apply le_floor_of_le ha0.le
      rw [div_lt_iff₀ hN] at haR;linarith
    have hex:∃ i,p.1<=(u i:ℤ):=⟨K,haK⟩
    classical
    set m:=Ĺ        hex with hm
    have hm1:p.1<=(u m:ℤ):=ĥ             hex
    have hmK:m<=K:=Ħ             hex haK
    have hm0:m≠0:=by
      intro h0
      rw [h0,hu0] at hm1
      omega
    have hprev:¬p.1<=(u (m-1):ℤ):=ī            hex (by omega)
    refine 𝕘.mpr                  ⟨m-1,𝒰.mpr                (by omega),?_⟩
    simp only [boxSet,𝒶                 ,ioc,𝒪             ]
    have hm':m-1+1=m:=by omega
    refine ⟨⟨by omega,by rw [hm'];exact hm1⟩,hvb,?_⟩
    have hgt:stripA δ K (m-1)<(p.1:ℝ)/N:=by
      rw [lt_div_iff₀ hN]
      exact lt_of_floor_lt (mul_nonneg ((hstrip_ge _).trans' hδ.le) hN.le) (lt_of_not_ge hprev)
    have hanti:=areaF_antitoneOn (show stripA δ K (m-1)∈Set.Ioi 0 from
      lt_of_lt_of_le hδ (hstrip_ge _)) hapos hgt.le
    have hbtop:(p.2:ℝ)<=topOut δ K (m-1)*N:=by
      have:(p.2:ℝ)/N<=topOut δ K (m-1):=
        hreg'.trans (hanti.trans (le_max_right _ _))
      rwa [div_le_iff₀ hN] at this
    exact le_floor_of_le hb0.le hbtop
  calc
    bulkSum X v=∑ p∈((ioc 0 (2*X)×ˢ ioc 0 (2*X)).filter
        (fun p=>(v:ℤ)<p.1∧(v:ℤ)<p.2)).filter (fun p=>abTerm X p.1 p.2≠0),
          abTerm X p.1 p.2:=by
        rw [𝕲                        ];rfl
    _ ≤ ∑ p∈(𝒣            K).biUnion (fun j=>boxSet (u j) (u (j+1)) v (w j)),
          abTerm X p.1 p.2:=by
        apply 𝒱                                     _ (fun p _ _=>abTerm_nonneg X p.1 p.2)
        intro p hp
        simp only [𝒠                ] at hp
        exact hcover p (by simp only [𝒠                ];exact hp.1) hp.2
    _ = ∑ j∈𝒣            K,∑ p∈boxSet (u j) (u (j+1)) v (w j),abTerm X p.1 p.2:= 𝕗                  (boxes_disjoint u humono w v K)
    _ ≤ _:=by
        refine 𝒧                 fun j _=>?_
        rw [triCount4_eq_sum]
        exact 𝒧                 fun p _=>abTerm_le_ite X p.1 p.2
noncomputable def prof (δ α:ℝ):ℝ:=max δ (areaF α)-δ
theorem prof_antitoneOn {δ:ℝ} (hδ:0<δ):AntitoneOn (prof δ) (Set.Ici δ):=by
  intro x hx y hy hxy
  unfold prof
  have:=areaF_antitoneOn (show x∈Set.Ioi 0 from lt_of_lt_of_le hδ hx)
    (show y∈Set.Ioi 0 from lt_of_lt_of_le hδ hy) hxy
  have:max δ (areaF y)<=max δ (areaF x):=max_le_max le_rfl this
  linarith
theorem prof_nonneg (δ α:ℝ):0<=prof δ α:=by
  unfold prof;linarith [le_max_left δ (areaF α)]
theorem stripA_succ_sub (δ:ℝ) (K j:ℕ):
    stripA δ K (j+1)-stripA δ K j=(2/δ-δ)/K:=by
  unfold stripA;push_cast;try ring
theorem riemann_bounds {δ:ℝ} (hδ:0<δ) (hδ1:δ<=1) {K:ℕ} (hK:0<K):
    (∑ j∈𝒣            K,(stripA δ K (j+1)-stripA δ K j)*(topIn δ K j-δ))<=
      ∫ α in δ..(2/δ),prof δ α∧
    ∫ α in δ..(2/δ),prof δ α<=
      ∑ j∈𝒣            K,(stripA δ K (j+1)-stripA δ K j)*(topOut δ K j-δ):=by
  have hmono:=stripA_mono δ hδ hδ1 K
  have hge (j:ℕ):δ<=stripA δ K j:=by
    have:=hmono (𝓠           j);rwa [stripA_zero] at this
  have hint (j:ℕ):IntervalIntegrable (prof δ) MeasureTheory.volume (stripA δ K j)
      (stripA δ K (j+1)):=by
    apply AntitoneOn.intervalIntegrable
    refine (prof_antitoneOn hδ).mono ?_
    intro x hx
    rw [𝓳              (hmono (𝔨           j))] at hx
    exact (hge j).trans hx.1
  have hsum:=intervalIntegral.sum_integral_adjacent_intervals (a:=stripA δ K) (n:=K)
    (fun j _=>hint j)
  rw [stripA_zero,stripA_K δ hK] at hsum
  rw [ <-hsum]
  have hstrip (j:ℕ):
      (stripA δ K (j+1)-stripA δ K j)*(topIn δ K j-δ)<=
        ∫ α in stripA δ K j..stripA δ K (j+1),prof δ α∧
      ∫ α in stripA δ K j..stripA δ K (j+1),prof δ α<=
        (stripA δ K (j+1)-stripA δ K j)*(topOut δ K j-δ):=by
    have hle:=hmono (𝔨           j)
    constructor
    · have h:=intervalIntegral.integral_mono_on hle intervalIntegrable_const (hint j)
        (fun x hx=>(prof_antitoneOn hδ) ((hge j).trans hx.1)
          ((hge j).trans hle) hx.2)
      rw [intervalIntegral.integral_const,smul_eq_mul] at h
      unfold prof at h
      unfold topIn
      exact h
    · have h:=intervalIntegral.integral_mono_on hle (hint j) intervalIntegrable_const
        (fun x hx=>(prof_antitoneOn hδ) (hge j) ((hge j).trans hx.1) hx.1)
      rw [intervalIntegral.integral_const,smul_eq_mul] at h
      unfold prof at h
      unfold topOut
      exact h
  exact ⟨𝒧                 fun j _=>(hstrip j).1,𝒧                 fun j _=>(hstrip j).2⟩
theorem riemann_gap {δ:ℝ} (hδ:0<δ) (hδ1:δ<=1) {K:ℕ}:
    (∑ j∈𝒣            K,(stripA δ K (j+1)-stripA δ K j)*(topOut δ K j-δ))-
      (∑ j∈𝒣            K,(stripA δ K (j+1)-stripA δ K j)*(topIn δ K j-δ))<=
      (2/δ-δ)/K*prof δ δ:=by
  rw [ <-𝒺                     ]
  simp_rw [stripA_succ_sub]
  have h:∀ j∈𝒣            K,(2/δ-δ)/K*(topOut δ K j-δ)-
      (2/δ-δ)/K*(topIn δ K j-δ)=
      (2/δ-δ)/K*(prof δ (stripA δ K j)-prof δ (stripA δ K (j+1))):=by
    intro j _;unfold topOut topIn prof;ring
  rw [𝒡                rfl h,<-𝒲             ,Finset.sum_range_sub',stripA_zero]
  rcases 𝔵                  K with hK | hK
  · subst hK;simp
  · have hh:0<=(2/δ-δ)/K:=by
      apply div_nonneg _ (𝒨               _)
      have:1<=2/δ:=by rw [le_div_iff₀ hδ];linarith
      linarith
    have:=prof_nonneg δ (stripA δ K K)
    nlinarith
end WCS452479
end
section
namespace WCS452479
open C1.A284049
open Filter Topology
open scoped ArithmeticFunction.vonMangoldt
theorem sum_inv_sqrt_le (n:ℕ):
    ∑ a∈𝒥          1 n,1/𝒜         a<=2*𝒜         n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn1:(0:ℝ)<((n+1:ℕ):ℝ):=by positivity
    have hs1:0<𝒜         ((n+1:ℕ):ℝ):=𝕚.mpr             hn1
    have hs0:0<=𝒜         (n:ℝ):=𝓛                _
    have hle:𝒜         (n:ℝ)<=𝒜         ((n+1:ℕ):ℝ):= 𝓊                 (by push_cast;linarith)
    have hsq:𝒜         ((n+1:ℕ):ℝ)^2=(n:ℝ)+1:=by
      rw [𝓿            hn1.le];push_cast;try ring
    have hsq0:𝒜         (n:ℝ)^2=(n:ℝ):=𝓿            (𝒨               _)
    have key:1/𝒜         ((n+1:ℕ):ℝ)<=
        2*𝒜         ((n+1:ℕ):ℝ)-2*𝒜         (n:ℝ):=by
      rw [div_le_iff₀ hs1]
      nlinarith
    linarith
theorem geom_le {r:ℝ} (hr:1<r) (I:ℕ):∑ i∈𝒣            I,r^i<=r^I/(r-1):=by
  rw [geom_sum_eq hr.ne',div_le_div_iff_of_pos_right (by linarith)]
  linarith
theorem abTerm_le_log_cube (X:ℕ) {a b:ℤ} (ha:0<a) (hb:0<b):
    abTerm X a b<=𝒝        (2*X)^3:=by
  unfold abTerm
  split_ifs with h
  · obtain ⟨ha2,hb2⟩:=region_le_two_X ha hb h.2
    have hT:((2*X:ℕ):ℝ)=2*(X:ℝ):=by push_cast;try ring
    have h1:Λ a.toNat<=𝒝        (2*X):=by
      rw [ <-hT];exact vonMangoldt_le_log_of_le (by omega)
    have h2:Λ b.toNat<=𝒝        (2*X):=by
      rw [ <-hT];exact vonMangoldt_le_log_of_le (by omega)
    have h3:Λ ((a+b)/2).toNat<=𝒝        (2*X):=by
      rw [ <-hT];exact vonMangoldt_le_log_of_le (by omega)
    have hl:0<=𝒝        (2*X):=le_trans 𝒞                                     h1
    calc _<=𝒝        (2*X)*𝒝        (2*X)*𝒝        (2*X):=by
          gcongr<;>first | exact 𝒞                                     | exact hl
      _=_:=by ring
  · have : 0 ≤ 𝒝        (2 * (X : ℝ)):=by
      rcases 𝔵                  X with h0 | h0
      · simp [h0]
      · exact 𝒷               (by have:(1:ℝ)<=X:=by exact_mod_cast h0
                                  linarith)
    positivity
theorem region_b_sq {X:ℕ} {a b:ℤ} (ha:0<a) (hb:0<b)
    (h:a*b*(a+b)<=2*(X:ℤ)):(b:ℝ)<=𝒜         (2*X/a):=by
  have ha':(0:ℝ)<a:=by exact_mod_cast ha
  have hb':(0:ℝ)<b:=by exact_mod_cast hb
  have h':((a*b*(a+b):ℤ):ℝ)<=((2*(X:ℤ):ℤ):ℝ):=by exact_mod_cast h
  push_cast at h'
  apply 𝔂                    
  rw [le_div_iff₀ ha']
  nlinarith
theorem deep_bound (X A:ℕ):
    ∑ p∈(ioc 0 (2*X)×ˢ ioc 0 (2*X)).filter (fun p=>p.1<=(A:ℤ)),abTerm X p.1 p.2<= 𝒝        (2*X)^3*(𝒜         (2*X)*(2*𝒜         A)):=by
  have hL1 : 0  <=  𝒝        (2 *(X:ℝ)):=by
    rcases 𝔵                  X with h0 | h0
    · simp [h0]
    · exact 𝒷               (by have:(1:ℝ)<=X:=by exact_mod_cast h0
                                linarith)
  set L:=𝒝        (2*(X:ℝ))^3 with hLdef
  have hL:0<=L:=pow_nonneg hL1 3
  have hfil:(ioc 0 (2*X)×ˢ ioc 0 (2*X)).filter (fun p:ℤ×ℤ=>p.1<=(A:ℤ))=
      ((ioc 0 (2*X)).filter (fun a=>a<=(A:ℤ)))×ˢ ioc 0 (2*X):=by
    ext p;simp only [𝒠                ,𝒶                 ];tauto
  rw [hfil,𝕖                 ]
  have hinner:∀ a∈(ioc 0 (2*X)).filter (fun a=>a<=(A:ℤ)),
      ∑ b∈ioc 0 (2*X),abTerm X a b<=L*𝒜         (2*X/a):=by
    intro a ha
    simp only [𝒠                ] at ha
    obtain ⟨ha1,ha2⟩:=mem_ioc ha.1
    have ha0:0<a:=by omega
    set B:=⌊𝒜         (2*X/a)⌋₊
    have hsplit:=𝓗                                    (ioc 0 (2*X))
      (fun b=>b<=(B:ℤ)) (fun b=>abTerm X a b)
    rw [ <-hsplit]
    have hzero:∑ b∈(ioc 0 (2*X)).filter (fun b=>¬b<=(B:ℤ)),abTerm X a b=0:=by
      apply 𝔓                 
      intro b hb
      simp only [𝒠                ] at hb
      obtain ⟨hb1,hb2⟩:=mem_ioc hb.1
      unfold abTerm
      rw [if_neg]
      intro h
      apply hb.2
      have:=region_b_sq ha0 (by omega) h.2
      exact le_floor_of_le (by omega) this
    rw [hzero,add_zero]
    calc _  <=∑ _b∈(ioc 0 (2*X)).filter (fun b=>b<=(B:ℤ)),L:=by
          apply 𝒧                ;intro b hb
          simp only [𝒠                ] at hb
          obtain ⟨hb1,hb2⟩:=mem_ioc hb.1
          exact abTerm_le_log_cube X ha0 (by omega)
      _ = (((ioc 0 (2*X)).filter (fun b=>b<=(B:ℤ))).card:ℝ)*L:=by
          rw [𝒯               ,nsmul_eq_mul]
      _ ≤ (B:ℝ)*L:=by
          apply mul_le_mul_of_nonneg_right _ hL
          have hsub:(ioc 0 (2*X)).filter (fun b=>b<=(B:ℤ))⊆ioc 0 B:=by
            intro b hb;simp only [𝒠                ] at hb
            obtain ⟨hb1,hb2⟩:=mem_ioc hb.1
            simp only [ioc,𝒪             ];push_cast;omega
          have:=𝔩                   hsub
          have hc:((ioc 0 B).card:ℝ)=B:=by rw [card_ioc 0 B (𝓠           _)];simp
          calc _<=((ioc 0 B).card:ℝ):=by exact_mod_cast this
            _=B:=hc
      _ ≤ 𝒜         (2*X/a)*L:=
          mul_le_mul_of_nonneg_right (𝓰            (𝓛                _)) hL
      _=L*𝒜         (2*X/a):=by ring
  calc
    _ ≤ ∑ a∈(ioc 0 (2*X)).filter (fun a=>a<=(A:ℤ)),L*𝒜         (2*X/a):= 𝒧                 hinner
    _ ≤ ∑ a∈ioc 0 A,L*𝒜         (2*X/a):=by
        apply 𝒱                                     _ (fun _ _ _=>by positivity)
        intro a ha
        simp only [𝒠                ] at ha
        obtain ⟨ha1,ha2⟩:=mem_ioc ha.1
        simp only [ioc,𝒪             ];push_cast;omega
    _ = ∑ n ∈𝒥          1 A,L*𝒜         (2*X/n):=by
        apply 𝕥                (fun a:ℤ=>a.toNat) (fun n:ℕ=>(n:ℤ))
        · intro a ha
          obtain ⟨h1,h2⟩:=mem_ioc ha
          simp only [𝒤             ];omega
        · intro n hn
          simp only [𝒤             ] at hn
          simp only [ioc,𝒪             ];omega
        · intro a ha
          obtain ⟨h1,h2⟩:=mem_ioc ha
          show ((a.toNat:ℕ):ℤ)=a
          omega
        · intro n _;simp
        · intro a ha
          obtain ⟨h1,h2⟩:=mem_ioc ha
          show L*𝒜         (2*X/(a:ℝ))=L*𝒜         (2*X/((a.toNat:ℕ):ℝ))
          have:((a.toNat:ℕ):ℝ)=(a:ℝ):=by
            have:((a.toNat:ℕ):ℤ)=a:=𝕜                   (by omega)
            exact_mod_cast this
          rw [this]
    _ = L*(𝒜         (2*X)*∑ a∈𝒥          1 A,1/𝒜         a):=by
        rw [𝒲             ,𝒲             ]
        refine 𝒡                rfl fun n _=>?_
        rw [Real.sqrt_div (by positivity)]
        ring
    _ ≤ _:=by
        apply mul_le_mul_of_nonneg_left _ hL
        exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_le A) (𝓛                _)
end WCS452479
end
section
namespace WCS452479
open C1.A284049
open Filter Topology
open scoped ArithmeticFunction.vonMangoldt
noncomputable def deepSum (X A:ℕ):ℝ:=
  ∑ p∈(ioc 0 (2*X)×ˢ ioc 0 (2*X)).filter (fun p=>p.1<=(A:ℤ)),abTerm X p.1 p.2
noncomputable def Bv (X c:ℕ):ℕ:=⌊𝒜         (2*X/c)⌋₊
theorem cusp_cover (X v A0 I:ℕ) (hA0:1<=A0) (hvI:v<=A0*2^I):
    cuspSum X v<=deepSum X A0+∑ i∈𝒣            I,
      triCount4 (A0*2^i) (A0*2^(i+1)) 0 (Bv X (A0*2^i)):=by
  unfold cuspSum deepSum
  set S:=ioc 0 (2*X)×ˢ ioc 0 (2*X)
  have hsplit:=𝓗                                    (S.filter (fun p:ℤ×ℤ=>p.1<=(v:ℤ)))
    (fun p:ℤ×ℤ=>p.1<=(A0:ℤ)) (fun p=>abTerm X p.1 p.2)
  rw [ <-hsplit]
  apply add_le_add
  · apply 𝒱                                     _ (fun p _ _=>abTerm_nonneg X p.1 p.2)
    intro p hp
    simp only [𝒠                ] at hp ⊢
    exact ⟨hp.1.1,hp.2⟩
  · set u : ℕ->ℕ:=fun i=>A0*2^i with hu
    set w:ℕ->ℕ:=fun i=>Bv X (A0*2^i) with hw
    have humono:Monotone u:=fun i j hij=> 𝓇                   _ (𝕔                    (by norm_num) hij)
    have hcover:∀ p∈(S.filter (fun p:ℤ×ℤ=>p.1<=(v:ℤ))).filter
        (fun p:ℤ×ℤ=>¬p.1<=(A0:ℤ)),abTerm X p.1 p.2≠0->
        p∈(𝒣            I).biUnion (fun i=>boxSet (u i) (u (i+1)) 0 (w i)):=by
      intro p hp hne
      simp only [𝒠                ,S,𝒶                 ] at hp
      obtain ⟨⟨⟨hpa,hpb⟩,hpv⟩,hpA⟩:=hp
      obtain ⟨ha1,ha2⟩:=mem_ioc hpa
      obtain ⟨hb1,hb2⟩:=mem_ioc hpb
      have ha0:0<p.1:=by omega
      have hb0:0<p.2:=by omega
      have hreg:p.1*p.2*(p.1+p.2)<=2*(X:ℤ):=by
        by_contra h;apply hne;unfold abTerm;rw [if_neg (fun h'=>h h'.2)]
      have hex:∃ m,p.1<=(u m:ℤ):=⟨I,by
        have:(v:ℤ)<=(A0*2^I:ℕ):=by exact_mod_cast hvI
        simp only [hu];omega⟩
      classical
      set m:=Ĺ        hex
      have hm1:p.1<=(u m:ℤ):=ĥ             hex
      have hmI:m<=I:=Ħ             hex (by
        have:(v:ℤ)<=(A0*2^I:ℕ):=by exact_mod_cast hvI
        simp only [hu];omega)
      have hm0:m≠0:=by
        intro h0
        have:p.1<=(u 0:ℤ):=h0▸hm1
        simp only [hu,pow_zero,mul_one] at this
        exact hpA this
      have hprev:¬p.1<=(u (m-1):ℤ):=ī            hex (by omega)
      refine 𝕘.mpr                  ⟨m-1,𝒰.mpr                (by omega),?_⟩
      simp only [boxSet,𝒶                 ,ioc,𝒪             ]
      have hm':m-1+1=m:=by omega
      refine ⟨⟨by omega,by rw [hm'];exact hm1⟩,by push_cast;omega,?_⟩
      have hb:=region_b_sq ha0 hb0 hreg
      have hum:(0:ℝ)<(u (m-1):ℝ):=by
        simp only [hu];push_cast;positivity
      have hlt:(u (m-1):ℝ)<=(p.1:ℝ):=by
        have:(u (m-1):ℤ)<p.1:=lt_of_not_ge hprev
        exact_mod_cast this.le
      have hmono2:𝒜         (2*X/p.1)<=𝒜         (2*X/(u (m-1):ℕ)):=by
        apply 𝓊                
        exact div_le_div_of_nonneg_left (by positivity) hum hlt
      exact le_floor_of_le hb0.le (hb.trans hmono2)
    calc _=∑ p∈((S.filter (fun p:ℤ×ℤ=>p.1<=(v:ℤ))).filter
          (fun p:ℤ×ℤ=>¬p.1<=(A0:ℤ))).filter (fun p=>abTerm X p.1 p.2≠0),
            abTerm X p.1 p.2:=by rw [𝕲                        ]
      _ ≤ ∑ p∈(𝒣            I).biUnion (fun i=>boxSet (u i) (u (i+1)) 0 (w i)),
            abTerm X p.1 p.2:=by
          apply 𝒱                                     _ (fun p _ _=>abTerm_nonneg X p.1 p.2)
          intro p hp
          simp only [𝒠                ] at hp
          exact hcover p (by simp only [𝒠                ];exact hp.1) hp.2
      _ = ∑ i∈𝒣            I,∑ p∈boxSet (u i) (u (i+1)) 0 (w i),abTerm X p.1 p.2:= 𝕗                  (boxes_disjoint u humono w 0 I)
      _ ≤ _:=by
          refine 𝒧                 fun i _=>?_
          rw [triCount4_eq_sum]
          exact 𝒧                 fun p _=>abTerm_le_ite X p.1 p.2
theorem evenCount_le (u₁ u₂ v₁ v₂:ℕ) (hu:u₁<=u₂) (hv:v₁<=v₂):
    evenCount u₁ u₂ v₁ v₂<=((u₂:ℝ)-u₁)*((v₂:ℝ)-v₁):=by
  unfold evenCount
  calc _<=∑ _a∈ioc u₁ u₂,∑ _b∈ioc v₁ v₂,(1:ℝ):=by
        apply 𝒧                ;intro a _
        apply 𝒧                ;intro b _
        split_ifs<;>norm_num
    _ = _:=by simp only [𝒯               ,nsmul_eq_mul,mul_one,card_ioc u₁ u₂ hu,
        card_ioc v₁ v₂ hv]
theorem evenCount_nonneg (u₁ u₂ v₁ v₂:ℕ):0<=evenCount u₁ u₂ v₁ v₂:=by
  unfold evenCount
  apply 𝓉                ;intro a _
  apply 𝓉                ;intro b _
  split_ifs<;>norm_num
theorem triCount4_le_box (u₁ u₂ v₁ v₂ Q:ℕ) (hu:u₁<=u₂) (hv:v₁<=v₂) {E:ℝ}
    (hest: |triCount u₁ u₂ v₁ v₂-singC Q*evenCount u₁ u₂ v₁ v₂| <=E):
    triCount4 u₁ u₂ v₁ v₂<=(2*∑' m, ‖gW m‖)*(((u₂:ℝ)-u₁)*((v₂:ℝ)-v₁))+E:=by
  have h1:=triCount4_le u₁ u₂ v₁ v₂
  have h2:triCount u₁ u₂ v₁ v₂<=singC Q*evenCount u₁ u₂ v₁ v₂+E:=by
    have:=(abs_le.mp hest).2;linarith
  have h3 :singC Q*evenCount u₁ u₂ v₁ v₂<=
      (2*∑' m, ‖gW m‖)*(((u₂:ℝ)-u₁)*((v₂:ℝ)-v₁)):=by
    have he0:=evenCount_nonneg u₁ u₂ v₁ v₂
    have hKs:=abs_singC_le Q
    calc singC Q*evenCount u₁ u₂ v₁ v₂<= |singC Q| *evenCount u₁ u₂ v₁ v₂:=
          mul_le_mul_of_nonneg_right (le_abs_self _) he0
      _ ≤ (2*∑' m, ‖gW m‖)*(((u₂:ℝ)-u₁)*((v₂:ℝ)-v₁)):=
          mul_le_mul hKs (evenCount_le u₁ u₂ v₁ v₂ hu hv) he0 ((abs_nonneg _).trans hKs)
  linarith
end WCS452479
end
section
namespace WCS452479
open C1.A284049
open Filter Topology
open scoped ArithmeticFunction.vonMangoldt
theorem scaleK_mono {Y Z:ℝ} (h:Y<=Z):scaleK Y<=scaleK Z:= 𝔛                  (Nat.ceil_mono h)
theorem two_mul_sqrt_cube (N:ℝ) (hN:0<=N):𝒜         (2*N^3)=𝒜         2*N*𝒜         N:=by
  rw [show 2*N^3=2*N^2*N by ring,𝓃             (by positivity),𝓃             (by positivity), 𝓔            hN]
theorem sqrt_pow_seven (H:ℝ) (hH:0<=H):𝒜         (H^7)=H^3*𝒜         H:=by
  rw [show H^7=(H^3)^2*H by ring,𝓃             (by positivity),𝓔            (by positivity)]
theorem sqrt_sqrt_pow_eight (H:ℝ) (hH:0<=H):𝒜         (𝒜         (H^8))=H^2:=by
  rw [show H^8=(H^4)^2 by ring,𝓔            (by positivity),
    show H^4=(H^2)^2 by ring,𝓔            (by positivity)]
theorem log_two_X_le (X:ℕ) (hN:1<=Nn X):
    𝒝        (2*X)<=5*((scaleK (Nn X):ℝ)+2):=by
  set N:=Nn X
  set k:=scaleK N
  obtain ⟨h1,_⟩:=scaleK_spec hN
  have hX:(X:ℝ)=N^3:=(Nn_cube X).symm
  have hN0:0<N:=by linarith
  rw [hX]
  have hlogN:𝒝        N<=(k+1:ℕ)*𝒝        4:=by
    rw [ <-𝓶           ]
    exact 𝒸               hN0 (by push_cast;exact h1)
  have hl4:𝒝        4<1.39:=by
    have:𝒝        4=2*𝒝        2:=by
      rw [show (4:ℝ)=2^2 by norm_num,𝓶           ];norm_num
    rw [this];linarith [𝔳                 ]
  have hl2:𝒝        2<0.7:=by linarith [𝔳                 ]
  rw [Real.log_mul (by norm_num) (by positivity),𝓶           ]
  push_cast at hlogN ⊢
  have hk:(0:ℝ)<=k:=𝒨               _
  have:𝒝        N<=((k:ℝ)+1)*1.39:=by
    calc 𝒝        N<=((k:ℝ)+1)*𝒝        4:=hlogN
      _<=((k:ℝ)+1)*1.39:=mul_le_mul_of_nonneg_left hl4.le (by positivity)
  nlinarith
theorem tendsto_pow7_div_four_pow:Tendsto (fun k:ℕ=>((k:ℝ)+2)^7/(4:ℝ)^k) atTop (𝓝 0):=by
  have h:=(tendsto_pow_const_div_const_pow_of_one_lt 7 (by norm_num:(1:ℝ)<4)).const_mul (3^7)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun k=>by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk':(1:ℝ)<=k:=by exact_mod_cast hk
  have:((k:ℝ)+2)^7<=3^7*(k:ℝ)^7:=by
    rw [ <-mul_pow];exact pow_le_pow_left₀ (by positivity) (by linarith) 7
  calc ((k:ℝ)+2)^7/(4:ℝ)^k<=3^7*(k:ℝ)^7/(4:ℝ)^k:=
        div_le_div_of_nonneg_right this (by positivity)
    _=3^7*((k:ℝ)^7/(4:ℝ)^k):=by ring
theorem eventually_N_div_H7_ge (c:ℝ):
    ∀ᶠ X:ℕ in atTop,c<=Nn X/((scaleK (Nn X):ℝ)+2)^7:=by
  have hk:=tendsto_scaleK_Nn (M:=1) le_rfl
  simp only [one_mul] at hk
  have h0:=(tendsto_pow7_div_four_pow.comp hk).eventually
    (gt_mem_nhds (show (0:ℝ)<1/(2*(max c 1)) by positivity))
  filter_upwards [h0,tendsto_Nn.eventually_ge_atTop 1] with X hX hN
  simp only [𝕮            ] at hX
  set N:=Nn X
  set k:=scaleK N
  obtain ⟨_,h2⟩:=scaleK_spec hN
  have hH:0<((k:ℝ)+2)^7:=by positivity
  have h4:(0:ℝ)<4^k:=by positivity
  have hc1:0< max c 1:=lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [le_div_iff₀ hH]
  have h5:((k:ℝ)+2)^7*(2*max c 1)<1*4^k:=by
    rw [div_lt_div_iff₀ h4 (by positivity)] at hX;exact hX
  calc c*((k:ℝ)+2)^7<=max c 1*((k:ℝ)+2)^7:=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hH.le
    _=(((k:ℝ)+2)^7*(2*max c 1))/2:=by ring
    _<=(4:ℝ)^k/2:=by linarith
    _<=N:=by linarith
end WCS452479
end
section
namespace WCS452479
open C1.A284049
open Filter Topology
open scoped ArithmeticFunction.vonMangoldt
theorem sqrt_sqrt_pow_four (z:ℝ) (hz:0<=z):𝒜         (𝒜         z)^4=z:=by
  rw [show (4:ℕ)=2*2 by norm_num,pow_mul,𝓿            (𝓛                _), 𝓿            hz]
theorem sqrt_sqrt_div_pow (y:ℝ) (hy:0<=y) (i:ℕ):
    𝒜         (𝒜         (y/2^i))=𝒜         (𝒜         y)*(𝒜         (𝒜         2))⁻¹^i:=by
  have hr:𝒜         (𝒜         2)^4=2:=sqrt_sqrt_pow_four 2 (by norm_num)
  rw [ <-pow_left_inj₀ (𝓛                _) (by positivity) (by norm_num:(4:ℕ)≠0)]
  rw [sqrt_sqrt_pow_four _ (by positivity),mul_pow,sqrt_sqrt_pow_four _ hy,<-pow_mul,
    mul_comm i 4,pow_mul,inv_pow,hr,inv_pow]
  field_simp
theorem q_geom_le (I:ℕ):∑ i∈𝒣            I,(𝒜         (𝒜         2))⁻¹^i<=7:=by
  set q:=(𝒜         (𝒜         2))⁻¹
  have hs2:(7/6:ℝ)<=𝒜         (𝒜         2):=by
    apply 𝔂                    
    apply 𝔂                    
    norm_num
  have hq0:0<q:=by positivity
  have hq:q<=6/7:=by
    rw [inv_le_comm₀ (by positivity) (by norm_num)];linarith
  have hq1:q<1:=by linarith
  rw [geom_sum_eq hq1.ne,div_le_iff_of_neg (by linarith)]
  have:0<=q^I:=by positivity
  nlinarith
noncomputable def cuspErr (H:ℝ):ℝ:=
  250*𝒜         2/𝒜         H+7680000/H^4+1209600*𝒜         2/𝒜         (𝒜         H)
theorem tendsto_cuspErr:Tendsto cuspErr atTop (𝓝 0):=by
  have hs:Tendsto 𝒜         atTop atTop:=Real.tendsto_sqrt_atTop
  have t1:Tendsto (fun H:ℝ=>250*𝒜         2/𝒜         H) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop hs
  have t2:Tendsto (fun H:ℝ=>7680000/H^4) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have t3:Tendsto (fun H:ℝ=>1209600*𝒜         2/𝒜         (𝒜         H)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (hs.comp hs)
  have:=(t1.add t2).add t3
  simp only [add_zero] at this
  exact this
set_option maxHeartbeats 4000000 in
theorem cusp_bound_at {K₀:ℕ}
    (hK₀:∀ k≥K₀,∀ u₁ u₂ v₁ v₂:ℕ,u₁<=u₂->v₁<=v₂->u₂<=2*4^(k+1)->
      v₂<=2*4^(k+1)->
      |triCount u₁ u₂ v₁ v₂-singC (2*arcDenominatorCutoff k)*evenCount u₁ u₂ v₁ v₂| <=
        30000*((4:ℝ)^(k+1))^2/((k:ℝ)+2)^18+
        900 *(4:ℝ)^(k+1)/((k:ℝ)+2)^3*
          (𝒜         (∑ n∈ioc u₁ u₂,(Λ n.toNat)^2)* 𝒜         (∑ n∈ioc v₁ v₂,(Λ n.toNat)^2)))
    (X:ℕ) {δ:ℝ} (hδ:0<δ) (hδ8:δ<=1/8) (hN:1<=Nn X)
    (hkN:K₀<=scaleK (Nn X))
    (hA:2<=Nn X/((scaleK (Nn X):ℝ)+2)^7)
    (hδA:2/((scaleK (Nn X):ℝ)+2)^7<=δ):
    cuspSum X ⌊δ*Nn X⌋₊<=
      (5*(2*∑' m, ‖gW m‖)*𝒜         δ+cuspErr ((scaleK (Nn X):ℝ)+2))*Nn X^2:=by
  set N:=Nn X with hNdef
  set kN:=scaleK N with hkNdef
  set H:ℝ:=(kN:ℝ)+2 with hHdef
  set Kc:=2*∑' m, ‖gW m‖ with hKcdef
  have hH2:2<=H:=by rw [hHdef];linarith [𝒨               (α:=ℝ) kN]
  have hH0:0<H:=by linarith
  have hN0:0<N:=by linarith
  have hX:(X:ℝ)=N^3:=(Nn_cube X).symm
  have hKc0:0<=Kc:=by rw [hKcdef];exact mul_nonneg (by norm_num) (tsum_nonneg fun _=>norm_nonneg _)
  clear_value Kc H N
  set A0:=⌊N/H^7⌋₊ with hA0def
  set v:=⌊δ*N⌋₊ with hvdef
  have hH7:0<H^7:=by positivity
  have hA0le:(A0:ℝ)<=N/H^7:=𝓰            (by positivity)
  have hA0ge:N/(2*H^7)<=(A0:ℝ):=by
    have:=𝓒                    (N/H^7)
    rw [ <-hA0def] at this
    have:N/(2*H^7)=(N/H^7)/2:=by field_simp
    rw [this];linarith
  have hA01:1<=A0:=by
    have:(1:ℝ)<=A0:=by
      have:(1:ℝ)<=N/(2*H^7):=by
        rw [le_div_iff₀ (by positivity)];rw [le_div_iff₀ hH7] at hA;linarith
      linarith
    exact_mod_cast this
  have hA0pos:(0:ℝ)<A0:=by exact_mod_cast hA01
  have hvA:A0<=v:=by
    apply 𝕠                 
    rw [div_le_iff₀ hH7]
    rw [div_le_iff₀ hH7] at hδA
    nlinarith
  set I:=Nat.log 2 (v/A0)+1 with hIdef
  have hvI:v<=A0*2^I:=by
    have h:=𝔕                        (by norm_num:1<2) (v/A0)
    have h2:=Nat.lt_mul_div_succ v (show 0<A0 by omega)
    calc v<=A0*(v/A0+1):=by nlinarith [Nat.div_add_mod v A0,𝖚          v (show 0<A0 by omega)]
      _<=A0*2^I:=𝓇                   _ (by rw [hIdef];exact h)
  have hAI:A0*2^I<=2*v:=by
    have hne:v/A0≠0:=by
      have:=𝕭           hvA (by omega:0<A0);omega
    have h:=𝔮                   2 hne
    have h2:A0*2^Nat.log 2 (v/A0)<=v:=
      (𝓇                   _ h).trans (Nat.mul_div_le v A0)
    calc A0*2^I=2*(A0*2^Nat.log 2 (v/A0)):=by rw [hIdef,pow_succ];ring
      _<=2*v:=by omega
  have hvle:(v:ℝ)<=δ*N:=𝓰            (by positivity)
  clear_value I v A0 kN
  have hcov:=cusp_cover X v A0 I hA01 hvI
  have hdeep:deepSum X A0<=250*𝒜         2/𝒜         H*N^2:=by
    refine (deep_bound X A0).trans ?_
    have hlog:=log_two_X_le X (by rw [ <-hNdef];exact hN)
    rw [ <-hNdef,<-hkNdef,<-hHdef] at hlog
    have hlog0:0<=𝒝        (2*X):=by
      rw [hX];apply 𝒷              
      have:=one_le_pow₀ (n:=3) hN;linarith
    have h1:𝒝        (2*X)^3<=(5*H)^3:=pow_le_pow_left₀ hlog0 hlog 3
    have h2:𝒜         (2*X)=𝒜         2*N*𝒜         N:=by
      rw [hX];exact two_mul_sqrt_cube N hN0.le
    have h3:𝒜         A0<=𝒜         N/(H^3*𝒜         H):=by
      rw [ <-sqrt_pow_seven H hH0.le,<-Ĝ              _ (by positivity)]
      exact 𝓊                 hA0le
    have hsH:0<𝒜         H:=𝕚.mpr             hH0
    have hsN:𝒜         N^2=N:=𝓿            hN0.le
    rw [h2]
    calc 𝒝        (2*X)^3*(𝒜         2*N*𝒜         N*(2*𝒜         A0))
        ≤ (5*H)^3*(𝒜         2*N*𝒜         N*(2*𝒜         A0)):=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (5*H)^3*(𝒜         2*N*𝒜         N*(2*(𝒜         N/(H^3*𝒜         H)))):=by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          gcongr
      _ = 250*𝒜         2/𝒜         H*(N*𝒜         N^2):=by
          field_simp;try ring
      _=250*𝒜         2/𝒜         H*N^2:=by rw [hsN];ring
  have hX0:(0:ℝ)<X:=by rw [hX];positivity
  have hsqrtX:𝒜         X=N*𝒜         N:=by
    rw [hX,show N^3=N^2*N by ring,𝓃             (by positivity),𝓔            hN0.le]
  have hsNsq:𝒜         N^2=N:=𝓿            hN0.le
  have hsH:0<𝒜         H:=𝕚.mpr             hH0
  have hssH:0<𝒜         (𝒜         H):=𝕚.mpr             hsH
  have hbox : ∀ i∈𝒣            I,
      triCount4 (A0*2^i) (A0*2^(i+1)) 0 (Bv X (A0*2^i))<=
        Kc*𝒜         (2*X*(A0*2^i:ℕ))+
        1920000*(2*X/A0)/H^18+
        172800*𝒜         X*𝒜         (𝒜         (2*X/A0/2^i))/H^2:=by
    intro i hi
    have hiI:i<I:=𝒰.mp                hi
    set c:=A0*2^i with hcdef
    set B:=Bv X c with hBdef
    clear_value B c
    have hc1:1<=c:=by rw [hcdef];exact 𝕈.mpr                      (by positivity)
    have hcpos:(0:ℝ)<c:=by exact_mod_cast hc1
    have hcv:c<=v:=by
      have:A0*2^i*2<=A0*2^I:=by
        rw [mul_assoc,<-pow_succ]
        exact 𝓇                   _ (𝕔                    (by norm_num) hiI)
      omega
    have hcR:(c:ℝ)<=δ*N:=le_trans (by exact_mod_cast hcv) hvle
    have hsq:4*N<=𝒜         (2*X/c):=by
      apply 𝔂                    
      rw [le_div_iff₀ hcpos,hX]
      have:(c:ℝ)*(4*N)^2<=δ*N*(16*N^2):=by nlinarith
      nlinarith
    have hBge:3*N<=(B:ℝ):=by
      have:=𝓒                    (𝒜         (2*X/c))
      rw [show ⌊𝒜         (2*X/c)⌋₊=B from hBdef.symm] at this
      linarith
    have hB1:(1:ℝ)<=B:=by linarith
    have hBle:(B:ℝ)<=𝒜         (2*X/c):=by
      rw [hBdef];exact 𝓰            (𝓛                _)
    obtain ⟨ki,hkidef⟩:∃ k:ℕ,k=scaleK (B:ℝ):=⟨_,rfl⟩
    obtain ⟨hki1,hki2⟩:=scaleK_spec hB1
    rw [ <-hkidef] at hki1 hki2
    have hkiN:kN<=ki:=by rw [hkidef,hkNdef];exact scaleK_mono (by linarith)
    set Hi:ℝ:=(ki:ℝ)+2 with hHidef
    have hHiH:H<=Hi:=by rw [hHdef,hHidef];exact_mod_cast (by omega:kN+2<=ki+2)
    have hHi0:0<Hi:=by linarith
    clear_value Hi
    obtain ⟨Ti,hTidef⟩:∃ T:ℕ,T=2*4^(ki+1):=⟨_,rfl⟩
    have hTir:(Ti:ℝ)=2*(4:ℝ)^(ki+1):=by
      simp only [hTidef,𝓂           ,𝓆           ,𝒴             ]
    have hcN:(c:ℝ)<=N:=by
      have:=mul_le_mul_of_nonneg_right hδ8 hN0.le
      linarith
    have h4pos:(0:ℝ)<(4:ℝ)^(ki+1):=by positivity
    have hu2:A0*2^(i+1)<=Ti:=by
      have he:((A0*2^(i+1):ℕ):ℝ)=2*(c:ℝ):=by
        rw [hcdef];push_cast;try ring
      have:((A0*2^(i+1):ℕ):ℝ)<=(Ti:ℝ):=by
        rw [he,hTir];linarith
      exact_mod_cast this
    have hv2:B<=Ti:=by
      have:(B:ℝ)<=(Ti:ℝ):=by rw [hTir];linarith
      exact_mod_cast this
    have hcu:c<=A0*2^(i+1):=by
      rw [hcdef,pow_succ,<-mul_assoc];exact 𝕂                       _ (by norm_num)
    have hu2':A0*2^(i+1)<=2*4^(ki+1):=by rw [ <-hTidef];exact hu2
    have hv2':B<=2*4^(ki+1):=by rw [ <-hTidef];exact hv2
    have hest:=hK₀ ki (le_trans hkN hkiN) c (A0*2^(i+1)) 0 B hcu (𝓠           _) hu2' hv2'
    have hb:=triCount4_le_box c (A0*2^(i+1)) 0 B _ hcu (𝓠           _) hest
    rw [ <-hKcdef,<-hHidef] at hb
    refine hb.trans ?_
    have hlen:((A0*2^(i+1):ℕ):ℝ)-c=c:=by rw [hcdef];push_cast;try ring
    have hmain:Kc*((((A0*2^(i+1):ℕ):ℝ)-c)*((B:ℝ)-((0:ℕ):ℝ)))<=
        Kc*𝒜         (2*X*c):=by
      rw [hlen,𝕽            ,sub_zero]
      apply mul_le_mul_of_nonneg_left _ hKc0
      have:(c:ℝ)*B<=(c:ℝ)*𝒜         (2*X/c):=mul_le_mul_of_nonneg_left hBle hcpos.le
      refine this.trans (le_of_eq ?_)
      rw [show (2*X*c:ℝ)=(c:ℝ)^2*(2*X/c) by field_simp;try ring, 𝓃             (by positivity),𝓔            hcpos.le]
    have hXk:(4:ℝ)^(ki+1)<=8*B:=by rw [pow_succ];linarith
    have hXk0:(0:ℝ)<(4:ℝ)^(ki+1):=by positivity
    have hlogT:𝒝        Ti<=2*Hi:=by
      rw [hTidef,hHidef];exact log_two_mul_four_pow_le ki
    have hlog0:0<=𝒝        Ti:=𝓬                       _
    have hsI:=sum_vonMangoldt_sq_ioc_le' c (A0*2^(i+1)) Ti hu2
    have hsJ:=sum_vonMangoldt_sq_ioc_le' 0 B Ti hv2
    have hsIJ :𝒜         (∑ n∈ioc c (A0*2^(i+1)),(Λ n.toNat)^2)* 𝒜         (∑ n∈ioc 0 B,(Λ n.toNat)^2)<=Hi*𝒜         (288*c*B):=by
      rw [ <-𝓃             (𝓉                 fun _ _=>sq_nonneg _)]
      have hI':∑ n∈ioc c (A0*2^(i+1)),(Λ n.toNat)^2<=24*c*Hi:=by
        refine hsI.trans ?_
        have he:((A0*2^(i+1):ℕ):ℝ)=2*c:=by rw [hcdef];push_cast;try ring
        rw [he]
        have:=mul_le_mul_of_nonneg_left hlogT (by positivity:(0:ℝ)<=12*c)
        linarith
      have hJ':∑ n∈ioc 0 B,(Λ n.toNat)^2<=12*B*Hi:=by
        refine hsJ.trans ?_
        have:=mul_le_mul_of_nonneg_left hlogT (by positivity:(0:ℝ)<=6*B)
        linarith
      calc 𝒜         ((∑ n∈ioc c (A0*2^(i+1)),(Λ n.toNat)^2)*
            ∑ n∈ioc 0 B,(Λ n.toNat)^2)<=𝒜         ((24*c*Hi)*(12*B*Hi)):= 𝓊                 (mul_le_mul hI' hJ' (𝓉                 fun _ _=>sq_nonneg _)
              (by positivity))
        _ = Hi*𝒜         (288*c*B):=by
            rw [show (24*c*Hi)*(12*B*Hi)=Hi^2*(288*c*B) by ring, 𝓃             (by positivity),𝓔            hHi0.le]
    have hcB:(c:ℝ)*B^2<=2*X:=by
      have h1:(B:ℝ)^2<=2*X/c:=by
        calc (B:ℝ)^2<=𝒜         (2*X/c)^2:=pow_le_pow_left₀ (by positivity) hBle 2
          _=2*X/c:=𝓿            (by positivity)
      rw [le_div_iff₀ hcpos] at h1;linarith
    have hE2:900*(4:ℝ)^(ki+1)/Hi^3*
        (𝒜         (∑ n∈ioc c (A0*2^(i+1)),(Λ n.toNat)^2)* 𝒜         (∑ n∈ioc 0 B,(Λ n.toNat)^2))<=
        172800*𝒜         X*𝒜         (𝒜         (2*X/A0/2^i))/H^2:=by
      have hstep1:900*(4:ℝ)^(ki+1)/Hi^3*
          (𝒜         (∑ n∈ioc c (A0*2^(i+1)),(Λ n.toNat)^2)* 𝒜         (∑ n∈ioc 0 B,(Λ n.toNat)^2))<=
          900*(8*B)/Hi^3*(Hi*𝒜         (288*c*B)):=by
        gcongr
      have hstep2:(B:ℝ)*𝒜         (288*c*B)<=24*𝒜         X*𝒜         B:=by
        have e1:(B:ℝ)*𝒜         (288*c*B)=𝒜         (288*(c*B^2)*B):=by
          rw [show (288*(c*B^2)*B:ℝ)=(B:ℝ)^2*(288*c*B) by ring, Real.sqrt_mul' _ (by positivity:(0:ℝ)<=288*c*B), 𝓔            (by positivity:(0:ℝ)<=B)]
        rw [e1]
        calc 𝒜         (288*(c*B^2)*B)<=𝒜         (288*(2*X)*B):= 𝓊                 (by nlinarith)
          _ = 24*𝒜         X*𝒜         B:=by
              rw [show (288*(2*X)*B:ℝ)=24^2*(X*B) by ring, 𝓃             (by positivity),𝓔            (by norm_num), 𝓃             (by positivity)]
              ring
      have hstep3:𝒜         B<=𝒜         (𝒜         (2*X/A0/2^i)):=by
        apply 𝓊                
        refine hBle.trans (le_of_eq ?_)
        congr 1
        rw [hcdef];push_cast;field_simp
      calc _  <=900*(8*B)/Hi^3*(Hi*𝒜         (288*c*B)):=hstep1
        _=7200*((B:ℝ)*𝒜         (288*c*B))/Hi^2:=by field_simp;try ring
        _ ≤ 7200*(24*𝒜         X*𝒜         (𝒜         (2*X/A0/2^i)))/Hi^2:=by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left
              (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 (by positivity))) (by norm_num)
        _ ≤ 7200*(24*𝒜         X*𝒜         (𝒜         (2*X/A0/2^i)))/H^2:=by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact pow_le_pow_left₀ hH0.le hHiH 2
        _=_:=by ring
    have hE1:30000*((4:ℝ)^(ki+1))^2/Hi^18<=1920000*(2*X/A0)/H^18:=by
      have h1:((4:ℝ)^(ki+1))^2<=64*(2*X/A0):=by
        have:(B:ℝ)^2<=2*X/A0:=by
          have hcA:(A0:ℝ)<=c:=by
            rw [hcdef];push_cast
            exact le_mul_of_one_le_right (𝒨               _) (one_le_pow₀ (by norm_num))
          calc (B:ℝ)^2<=2*X/c:=by rw [le_div_iff₀ hcpos];linarith
            _<=2*X/A0:=div_le_div_of_nonneg_left (by positivity) hA0pos hcA
        calc ((4:ℝ)^(ki+1))^2<=(8*B)^2:=pow_le_pow_left₀ hXk0.le hXk 2
          _=64*(B:ℝ)^2:=by ring
          _<=64*(2*X/A0):=by linarith
      calc 30000*((4:ℝ)^(ki+1))^2/Hi^18<=30000*(64*(2*X/A0))/Hi^18:=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 30000*(64*(2*X/A0))/H^18:=by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact pow_le_pow_left₀ hH0.le hHiH 18
        _=1920000*(2*X/A0)/H^18:=by ring
    calc _<=Kc*𝒜         (2*X*c)+(1920000*(2*X/A0)/H^18+
          172800*𝒜         X*𝒜         (𝒜         (2*X/A0/2^i))/H^2):=
          add_le_add hmain (add_le_add hE1 hE2)
      _=_:=(add_assoc _ _ _).symm
  have hsum:=𝒧                 hbox
  rw [𝓥                     ,𝓥                     ] at hsum
  have hratio:2*X/A0<=4*N^2*H^7:=by
    rw [div_le_iff₀ hA0pos,hX]
    have:N<=2*H^7*A0:=by
      rw [div_le_iff₀ (by positivity)] at hA0ge;linarith
    nlinarith
  have hsq2i (i:ℕ):𝒜         ((2:ℝ)^i)=𝒜         2^i:=by
    rw [show (2:ℝ)^i=(𝒜         2^i)^2 by
      rw [ <-pow_mul,mul_comm,pow_mul,𝓿            (by norm_num)]]
    exact 𝓔            (by positivity)
  have hmainS :∑ i∈𝒣            I,Kc*𝒜         (2*X*(A0*2^i:ℕ))<=
      5*Kc*𝒜         δ*N^2:=by
    have he:∀ i∈𝒣            I,Kc*𝒜         (2*X*(A0*2^i:ℕ))=
        Kc*𝒜         (2*X*A0)*𝒜         2^i:=by
      intro i _
      push_cast
      rw [show (2*X*(A0*2^i):ℝ)=(2*X*A0)*2^i by ring, 𝓃             (by positivity),hsq2i]
      ring
    rw [𝒡                rfl he,<-𝒲             ]
    have hs2:(1.4:ℝ)<=𝒜         2:=by
      apply 𝔂                    ;norm_num
    have hgeo:=geom_le (show 1<𝒜         2 by linarith) I
    have hpowI:𝒜         (2*X*A0)*𝒜         2^I<=2*𝒜         δ*N^2:=by
      rw [ <-hsq2i,<-𝓃             (by positivity)]
      have h1:(2*X*A0*2^I:ℝ)<=4*δ*N^4:=by
        have hAI':((A0*2^I:ℕ):ℝ)<=2*(v:ℝ):=by exact_mod_cast hAI
        push_cast at hAI'
        rw [hX]
        nlinarith
      calc 𝒜         (2*X*A0*2^I)<=𝒜         (4*δ*N^4):=𝓊                 h1
        _ = 2 *𝒜         δ*N^2:=by
            rw [show (4*δ*N^4:ℝ)=(2*N^2)^2*δ by ring, 𝓃             (by positivity),𝓔            (by positivity)]
            ring
    calc Kc*𝒜         (2*X*A0)*∑ i∈𝒣            I,𝒜         2^i
        ≤ Kc*𝒜         (2*X*A0)*(𝒜         2^I/(𝒜         2-1)):=
          mul_le_mul_of_nonneg_left hgeo (by positivity)
      _=Kc*(𝒜         (2*X*A0)*𝒜         2^I)/(𝒜         2-1):=by ring
      _ ≤ Kc*(2*𝒜         δ*N^2)/(𝒜         2-1):=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpowI hKc0) (by linarith)
      _ ≤ Kc*(2*𝒜         δ*N^2)/0.4:=by
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _=5*Kc*𝒜         δ*N^2:=by ring
  have hI:(I:ℝ)<=H^7/2:=by
    have hlog:Nat.log 2 (v/A0)<=v/A0:=Nat.log_le_self 2 _
    have hdiv:((v/A0:ℕ):ℝ)<=(v:ℝ)/A0:=Nat.cast_div_le
    have hvA0:(v:ℝ)/A0<=H^7/4:=by
      rw [div_le_iff₀ hA0pos]
      have:N<=2*H^7*A0:=by
        rw [div_le_iff₀ (by positivity)] at hA0ge;linarith
      nlinarith
    have hH7:(4:ℝ)<=H^7:=by
      calc (4:ℝ)<=2^7:=by norm_num
        _<=H^7:=pow_le_pow_left₀ (by norm_num) hH2 7
    have:(I:ℝ)=(Nat.log 2 (v/A0):ℝ)+1:=by rw [hIdef];push_cast;try ring
    rw [this]
    have:(Nat.log 2 (v/A0):ℝ)<=((v/A0:ℕ):ℝ):=by exact_mod_cast hlog
    linarith
  have hE1S:∑ _i∈𝒣            I,1920000*(2*X/A0)/H^18<=7680000/H^4*N^2:=by
    rw [𝒯               ,𝓣                ,nsmul_eq_mul]
    calc (I:ℝ)*(1920000*(2*X/A0)/H^18)
        ≤ (H^7/2)*(1920000*(4*N^2*H^7)/H^18):=by
          gcongr
      _=3840000/H^4*N^2:=by field_simp;try ring
      _<=7680000/H^4*N^2:=by gcongr;norm_num
  have hE2S : ∑ i∈𝒣            I,
      172800*𝒜         X*𝒜         (𝒜         (2*X/A0/2^i))/H^2<=
      1209600*𝒜         2/𝒜         (𝒜         H)*N^2:=by
    have he:∀ i∈𝒣            I,
        172800*𝒜         X*𝒜         (𝒜         (2*X/A0/2^i))/H^2=
        172800*𝒜         X*𝒜         (𝒜         (2*X/A0))/H^2*
          (𝒜         (𝒜         2))⁻¹^i:=by
      intro i _
      rw [sqrt_sqrt_div_pow _ (by positivity)]
      ring
    rw [𝒡                rfl he,<-𝒲             ]
    have hq:=q_geom_le I
    have hss:𝒜         (𝒜         (2*X/A0))<= 𝒜         2*𝒜         N*𝒜         (𝒜         (H^7)):=by
      calc 𝒜         (𝒜         (2*X/A0))<=𝒜         (𝒜         (4*N^2*H^7)):= 𝓊                 (𝓊                 hratio)
        _ = 𝒜         2*𝒜         N*𝒜         (𝒜         (H^7)):=by
            rw [show (4*N^2*H^7:ℝ)=(2*N)^2*H^7 by ring, 𝓃             (by positivity),𝓔            (by positivity), 𝓃             (by positivity),𝓃             (by norm_num)]
    have h8:𝒜         (𝒜         (H^7))*𝒜         (𝒜         H)=H^2:=by
      rw [ <-𝓃             (𝓛                _),<-𝓃             (by positivity),
        show H^7*H=H^8 by ring]
      exact sqrt_sqrt_pow_eight H hH0.le
    calc 172800*𝒜         X*𝒜         (𝒜         (2*X/A0))/H^2*
          ∑ i∈𝒣            I,(𝒜         (𝒜         2))⁻¹^i
         <=172800*𝒜         X*(𝒜         2*𝒜         N*𝒜         (𝒜         (H^7)))/
            H^2*7:=by gcongr
      _=1209600*𝒜         2*(N*𝒜         N^2)*
            (𝒜         (𝒜         (H^7))/H^2):=by rw [hsqrtX];ring
      _ = 1209600*𝒜         2/𝒜         (𝒜         H)*N^2:=by
          rw [hsNsq,show 𝒜         (𝒜         (H^7))/H^2=1/𝒜         (𝒜         H) by
            rw [div_eq_div_iff (by positivity) hssH.ne',one_mul,h8]]
          ring
  have hfinal:cuspSum X v<=250*𝒜         2/𝒜         H*N^2+
      5*Kc*𝒜         δ*N^2+7680000/H^4*N^2+
      1209600*𝒜         2/𝒜         (𝒜         H)*N^2:=by
    linarith
  calc cuspSum X v<=_:=hfinal
    _=(5*Kc*𝒜         δ+cuspErr H)*N^2:=by unfold cuspErr;ring
theorem cusp_small {δ:ℝ} (hδ:0<δ) (hδ8:δ<=1/8) {ε:ℝ} (hε:0<ε):
    ∀ᶠ X:ℕ in atTop,
      cuspSum X ⌊δ*Nn X⌋₊<=(5*(2*∑' m, ‖gW m‖)*𝒜         δ+ε)*Nn X^2:=by
  obtain ⟨K₀,hK₀⟩:=eventually_atTop.mp eventually_box_scale
  have hk:=tendsto_scaleK_Nn (M:=1) le_rfl
  simp only [one_mul] at hk
  have hH:Tendsto (fun X:ℕ=>((scaleK (Nn X):ℝ)+2)) atTop atTop:=
    tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp hk)
  have e1:=(tendsto_cuspErr.comp hH).eventually (ge_mem_nhds hε)
  have e2:=hk.eventually (eventually_ge_atTop K₀)
  have e3:=eventually_N_div_H7_ge 2
  have h7:Tendsto (fun X:ℕ=>2/((scaleK (Nn X):ℝ)+2)^7) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp hH)
  have e4:=h7.eventually (ge_mem_nhds hδ)
  filter_upwards [e1,e2,e3,e4,tendsto_Nn.eventually_ge_atTop 1] with X h1 h2 h3 h4 h5
  try simp only [Ł                  ] at h1
  refine (cusp_bound_at hK₀ X hδ hδ8 h5 h2 h3 h4).trans ?_
  have hN2:0<=Nn X^2:=by positivity
  exact mul_le_mul_of_nonneg_right (by linarith) hN2
end WCS452479
end
section
namespace WCS452479
open C1.A284049
open Filter Topology MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
theorem C2_nonneg:0<=C2:=by
  unfold C2
  rw [ <-tsum_gW_eq]
  have h:=EulerProduct.eulerProduct_hasProd gW_one (fun h=>gW_mul h) summable_abs_gW gW_zero
  refine h.nonneg (fun p=>?_)
  rw [tsum_gW_prime_pow p.2]
  have h1:=abs_gW_le (p:ℕ)
  have hp1:(1:ℝ)<=(p:ℕ):=by exact_mod_cast p.2.one_lt.le
  have h2:((p:ℕ):ℝ)^((6:ℝ)/5)>=1:=𝓌                hp1 (by norm_num)
  have h3:(((p:ℕ):ℝ)^((6:ℝ)/5))⁻¹<=1:=inv_le_one_of_one_le₀ h2
  have:=neg_abs_le (gW (p:ℕ))
  linarith
theorem prof_le_areaF {δ α:ℝ} (hδ:0<=δ) (hα:0<α):prof δ α<=areaF α:=by
  unfold prof
  have:=(areaF_pos hα).le
  rcases le_total δ (areaF α) with h | h
  · rw [max_eq_right h];linarith
  · rw [max_eq_left h];linarith
theorem areaF_intervalIntegrable {a b:ℝ} (ha:0<a) (hab:a<=b):
    IntervalIntegrable areaF volume a b:=by
  apply AntitoneOn.intervalIntegrable
  refine areaF_antitoneOn.mono ?_
  intro x hx
  rw [𝓳              hab] at hx
  exact lt_of_lt_of_le ha hx.1
theorem prof_intervalIntegrable {δ a b:ℝ} (hδ:0<δ) (ha:δ<=a) (hab:a<=b):
    IntervalIntegrable (prof δ) volume a b:=by
  apply AntitoneOn.intervalIntegrable
  refine (prof_antitoneOn hδ).mono ?_
  intro x hx
  rw [𝓳              hab] at hx
  exact ha.trans hx.1
theorem I_le_A {δ:ℝ} (hδ:0<δ) (hδ1:δ<=1):
    ∫ α in δ..(2/δ),prof δ α<=∫ α in Set.Ioi 0,areaF α:=by
  have hR:δ<=2/δ:=by
    rw [le_div_iff₀ hδ];nlinarith
  calc ∫ α in δ..(2/δ),prof δ α<=∫ α in δ..(2/δ),areaF α:=by
        apply intervalIntegral.integral_mono_on hR (prof_intervalIntegrable hδ le_rfl hR)
          (areaF_intervalIntegrable hδ hR)
        intro x hx
        exact prof_le_areaF hδ.le (lt_of_lt_of_le hδ hx.1)
    _=∫ α in Set.Ioc δ (2/δ),areaF α:=intervalIntegral.integral_of_le hR
    _ ≤ ∫ α in Set.Ioi 0,areaF α:=by
        apply setIntegral_mono_set integrableOn_areaF
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact (areaF_pos hx).le
        · exact 𝓖                           (fun x hx=>lt_of_lt_of_le hδ (le_of_lt hx.1))
theorem I_ge (n:ℕ):
    (∫ α in Set.Ioc (1/((n:ℝ)+1)) ((n:ℝ)+1),areaF α)-1/((n:ℝ)+1)<=
      ∫ α in (1/((n:ℝ)+1)^2)..(2/(1/((n:ℝ)+1)^2)),
        prof (1/((n:ℝ)+1)^2) α:=by
  set m:ℝ:=(n:ℝ)+1 with hm
  have hm1:1<=m:=by rw [hm];linarith [𝒨               (α:=ℝ) n]
  have hm0:0< m:=by linarith
  set δ:=1/m^2 with hδ
  set a:=1/m with ha
  have hδ0:0<δ:=by positivity
  have ha0:0<a:=by positivity
  have hδa:δ<=a:=by
    rw [hδ,ha,div_le_div_iff₀ (by positivity) hm0];nlinarith
  have ham:a<=m:=by
    rw [ha,div_le_iff₀ hm0];nlinarith
  have hmR:m<=2/δ:=by
    rw [hδ,div_div_eq_mul_div,div_one];nlinarith
  have hδm:δ<=m:=hδa.trans ham
  rw [ <-intervalIntegral.integral_add_adjacent_intervals (prof_intervalIntegrable hδ0 le_rfl hδm)
    (prof_intervalIntegrable hδ0 hδm hmR)]
  have h2:0<=∫ α in m..(2/δ),prof δ α:=
    intervalIntegral.integral_nonneg hmR (fun x _=>prof_nonneg δ x)
  have h1:∫ α in δ..m,(areaF α-δ)<=∫ α in δ..m,prof δ α:=by
    apply intervalIntegral.integral_mono_on hδm
      ((areaF_intervalIntegrable hδ0 hδm).sub intervalIntegrable_const)
      (prof_intervalIntegrable hδ0 le_rfl hδm)
    intro x _
    unfold prof
    linarith [le_max_right δ (areaF x)]
  have h3:∫ α in δ..m,(areaF α-δ)=(∫ α in δ..m,areaF α)-(m-δ)*δ:=by
    rw [intervalIntegral.integral_sub (areaF_intervalIntegrable hδ0 hδm) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul]
  have h4:∫ α in δ..m,areaF α=(∫ α in δ..a,areaF α)+∫ α in a..m,areaF α:=
    (intervalIntegral.integral_add_adjacent_intervals (areaF_intervalIntegrable hδ0 hδa)
      (areaF_intervalIntegrable ha0 ham)).symm
  have h5:0<=∫ α in δ..a,areaF α:=
    intervalIntegral.integral_nonneg hδa (fun x hx=>(areaF_pos (lt_of_lt_of_le hδ0 hx.1)).le)
  have h6:∫ α in a..m,areaF α=∫ α in Set.Ioc a m,areaF α:=
    intervalIntegral.integral_of_le ham
  have h7:(m-δ)*δ<=a:=by
    rw [hδ,ha]
    have:(m-1/m^2)*(1/m^2)<=m*(1/m^2):=by
      apply mul_le_mul_of_nonneg_right _ (by positivity);linarith [show 0<1/m^2 by positivity]
    calc _<=m*(1/m^2):=this
      _=1/m:=by field_simp
  linarith
theorem tendsto_Sn:Tendsto (fun n:ℕ=>∫ α in Set.Ioc (1/((n:ℝ)+1)) ((n:ℝ)+1),areaF α)
    atTop (𝓝 (∫ α in Set.Ioi 0,areaF α)):=by
  have hU:(⋃ n:ℕ,Set.Ioc (1/((n:ℝ)+1)) ((n:ℝ)+1))=Set.Ioi 0:=by
    ext x
    simp only [𝕸             ,𝕒          ,İ          ]
    constructor
    · rintro ⟨n,h1,_⟩;exact lt_of_le_of_lt (by positivity) h1
    · intro hx
      obtain ⟨n,hn⟩:=exists_nat_gt (max x (1/x))
      refine ⟨n,?_,?_⟩
      · rw [div_lt_iff₀ (by positivity)]
        have:1/x<n:=lt_of_le_of_lt (le_max_right _ _) hn
        rw [div_lt_iff₀ hx] at this
        nlinarith
      · have:x<n:=lt_of_le_of_lt (le_max_left _ _) hn
        linarith
  have hmono:Monotone (fun n:ℕ=>Set.Ioc (1/((n:ℝ)+1)) ((n:ℝ)+1)):=by
    intro i j hij x hx
    simp only [𝕒          ] at hx ⊢
    have hij':(i:ℝ)<=j:=by exact_mod_cast hij
    constructor
    · refine lt_of_le_of_lt ?_ hx.1
      apply one_div_le_one_div_of_le (by positivity);linarith
    · linarith [hx.2]
  have h:=tendsto_setIntegral_of_monotone (μ:=volume) (f:=areaF)
    (fun n=>measurableSet_Ioc) hmono (by rw [hU];exact integrableOn_areaF)
  rw [hU] at h
  exact h
end WCS452479
end
section
namespace WCS452479
open C1.A284049
open Filter Topology MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
theorem exists_good_n {ε:ℝ} (hε:0<ε):∃ n:ℕ,2<=n∧
    10*(2*∑' m, ‖gW m‖)*(1/((n:ℝ)+1))<=ε/8∧
    C2*(1/((n:ℝ)+1))<=ε/8∧
    C2*((∫ α in Set.Ioi 0,areaF α)-
      ∫ α in Set.Ioc (1/((n:ℝ)+1)) ((n:ℝ)+1),areaF α)<=ε/8:=by
  set Kc:=2*∑' m, ‖gW m‖
  have hKc:0<=Kc:=mul_nonneg (by norm_num) (tsum_nonneg fun _=>norm_nonneg _)
  have hC:=C2_nonneg
  have hinv:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0):=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have e1:=(hinv.const_mul (10*Kc)).eventually (ge_mem_nhds (by
    rw [mul_zero];positivity:(10*Kc)*0<ε/8))
  have e2:=(hinv.const_mul C2).eventually (ge_mem_nhds (by
    rw [mul_zero];positivity:C2*0<ε/8))
  have e3:=((tendsto_const_nhds.sub tendsto_Sn).const_mul C2).eventually (ge_mem_nhds (by
    rw [sub_self,mul_zero];positivity:C2*((∫ α in Set.Ioi 0,areaF α)-
      ∫ α in Set.Ioi 0,areaF α)<ε/8))
  obtain ⟨n,hn⟩:=(e1.and (e2.and (e3.and (eventually_ge_atTop 2)))).exists
  exact ⟨n,hn.2.2.2,hn.1,hn.2.1,hn.2.2.1⟩
set_option maxHeartbeats 1000000 in
theorem tendsto_fullSum:
    Tendsto (fun X:ℕ=>fullSum X/Nn X^2) atTop (𝓝 (C2*∫ α in Set.Ioi 0,areaF α)):=by
  set A:=∫ α in Set.Ioi 0,areaF α
  have hC:=C2_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn2,hn1,hn3,hn4⟩:=exists_good_n hε
  set m:ℝ:=(n:ℝ)+1 with hm
  have hm0:0< m:=by positivity
  have hm3 : 3 ≤ m := by rw [hm];have:(2:ℝ)<=n:=by exact_mod_cast hn2
                         linarith
  set δ:ℝ:=1/m^2 with hδ
  have hδ0:0<δ:=by positivity
  have hδ8:δ<=1/8:=by
    rw [hδ,div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
  have hδ1:δ<=1:=by linarith
  have hsqδ:𝒜         δ=1/m:=by
    rw [hδ,Ĝ              _ (by positivity),Real.sqrt_one,𝓔            hm0.le]
  set G:ℝ:=2/δ*(areaF δ+1) with hG
  have hG0:0<G:=by have:=areaF_pos hδ0;positivity
  set K:ℕ:=⌈8*(C2+1)*G/ε⌉₊+1 with hK
  have hK0:0<K:=by omega
  have hgap :C2*((2/δ-δ)/K*prof δ δ)<=ε/8:=by
    have hp:prof δ δ<=areaF δ+1:=by
      have:=prof_le_areaF hδ0.le hδ0;linarith
    have hp0:=prof_nonneg δ δ
    have hR:0<=2/δ-δ:=by
      have:1<=2/δ:=by rw [le_div_iff₀ hδ0];linarith
      linarith
    have hKr:8*(C2+1)*G/ε<=K:=by
      rw [hK];push_cast
      linarith [𝔌           (8*(C2+1)*G/ε)]
    have hKpos:(0:ℝ)<K:=by exact_mod_cast hK0
    have h1 :(2/δ-δ)/K*prof δ δ<=G/K:=by
      rw [hG,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hKpos]
      have:2/δ-δ<=2/δ:=by linarith
      calc (2/δ-δ)*prof δ δ<=2/δ*(areaF δ+1):=
            mul_le_mul this hp hp0 (by positivity)
        _=2/δ*(areaF δ+1):=rfl
    have h2:G/K<=ε/(8*(C2+1)):=by
      rw [div_le_div_iff₀ hKpos (by positivity)]
      rw [div_le_iff₀ hε] at hKr
      nlinarith
    calc C2*((2/δ-δ)/K*prof δ δ)<=C2*(ε/(8*(C2+1))):=
          mul_le_mul_of_nonneg_left (h1.trans h2) hC
      _ ≤ ε/8:=by
          rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  set inner:ℕ->ℝ:=fun X=>∑ j∈𝒣            K,triCount4 ⌊stripA δ K j*Nn X⌋₊
      ⌊stripA δ K (j+1)*Nn X⌋₊ ⌊δ*Nn X⌋₊ ⌊topIn δ K j*Nn X⌋₊ with hinner
  set outer:ℕ->ℝ:=fun X=>∑ j∈𝒣            K,triCount4 ⌊stripA δ K j*Nn X⌋₊
      ⌊stripA δ K (j+1)*Nn X⌋₊ ⌊δ*Nn X⌋₊ ⌊topOut δ K j*Nn X⌋₊ with houter
  have hstrip_ge (j:ℕ):δ<=stripA δ K j:=by
    have:=stripA_mono δ hδ0 hδ1 K (𝓠           j);rwa [stripA_zero] at this
  have hlimIn:Tendsto (fun X=>inner X/Nn X^2) atTop
      (𝓝 (∑ j∈𝒣            K,C2*((stripA δ K (j+1)-stripA δ K j)*(topIn δ K j-δ)))):=by
    simp only [hinner,ă             ]
    apply tendsto_finset_sum
    intro j _
    exact tendsto_box (hδ0.le.trans (hstrip_ge j)) (stripA_mono δ hδ0 hδ1 K (𝔨           j))
      hδ0.le (le_max_left _ _)
  have hlimOut:Tendsto (fun X=>outer X/Nn X^2) atTop
      (𝓝 (∑ j∈𝒣            K,C2*((stripA δ K (j+1)-stripA δ K j)*(topOut δ K j-δ)))):=by
    simp only [houter,ă             ]
    apply tendsto_finset_sum
    intro j _
    exact tendsto_box (hδ0.le.trans (hstrip_ge j)) (stripA_mono δ hδ0 hδ1 K (𝔨           j))
      hδ0.le (le_max_left _ _)
  rw [ <-𝒲             ] at hlimIn hlimOut
  set Lin:=∑ j∈𝒣            K,(stripA δ K (j+1)-stripA δ K j)*(topIn δ K j-δ)
  set Uout:=∑ j∈𝒣            K,(stripA δ K (j+1)-stripA δ K j)*(topOut δ K j-δ)
  obtain ⟨hLin,hUout⟩:=riemann_bounds hδ0 hδ1 hK0
  have hgap':=riemann_gap hδ0 hδ1 (K:=K)
  have hIA:=I_le_A hδ0 hδ1
  have hIge:=I_ge n
  rw [ <-hm] at hIge
  have hev1:=hlimIn.eventually (lt_mem_nhds (show C2*Lin-ε/8<C2*Lin by linarith))
  have hev2:=hlimOut.eventually (gt_mem_nhds (show C2*Uout<C2*Uout+ε/8 by linarith))
  have hev3:=cusp_small hδ0 hδ8 (show 0<ε/16 by positivity)
  set Kc:=2*∑' m, ‖gW m‖ with hKcdef
  have hKc:0<=Kc:=mul_nonneg (by norm_num) (tsum_nonneg fun _=>norm_nonneg _)
  filter_upwards [hev1,hev2,hev3,tendsto_Nn.eventually_gt_atTop 0] with X h1 h2 h3 hN
  have hN2:0<Nn X^2:=by positivity
  have hlow:inner X<=fullSum X:=
    (inner_le_bulk X hδ0 hδ1 K hN).trans (bulkSum_le_fullSum X _)
  have hup:fullSum X<=outer X+2*cuspSum X ⌊δ*Nn X⌋₊:=
    (fullSum_le X _).trans (by linarith [bulk_le_outer X hδ0 hδ1 hK0 hN])
  rw [Real.dist_eq,abs_lt]
  have hcusp:2*cuspSum X ⌊δ*Nn X⌋₊/Nn X^2<=2*(5*Kc*𝒜         δ+ε/16):=by
    rw [div_le_iff₀ hN2];linarith
  have hsK:10*Kc*𝒜         δ<=ε/8:=by rw [hsqδ];linarith
  constructor
  ·
    have:inner X/Nn X^2<=fullSum X/Nn X^2:=div_le_div_of_nonneg_right hlow hN2.le
    have hL:C2*Lin>=C2*((∫ α in Set.Ioc (1/m) m,areaF α)-1/m)-ε/8:=by
      have:C2*Uout-C2*Lin<=ε/8:=by
        have:=mul_le_mul_of_nonneg_left hgap' hC
        rw [mul_sub] at this;linarith
      have:C2*(∫ α in δ..(2/δ),prof δ α)<=C2*Uout:=mul_le_mul_of_nonneg_left hUout hC
      have:C2*((∫ α in Set.Ioc (1/m) m,areaF α)-1/m)<=
          C2*(∫ α in δ..(2/δ),prof δ α):=mul_le_mul_of_nonneg_left hIge hC
      linarith
    have:C2*((∫ α in Set.Ioc (1/m) m,areaF α)-1/m)>=C2*A-ε/8-ε/8:=by
      linarith
    linarith
  ·
    have h4:fullSum X/Nn X^2<=outer X/Nn X^2+2*cuspSum X ⌊δ*Nn X⌋₊/Nn X^2:=by
      rw [ <-add_div];exact div_le_div_of_nonneg_right hup hN2.le
    have h5:C2*Uout<=C2*A+ε/8:=by
      have:C2*Uout-C2*Lin<=ε/8:=by
        have:=mul_le_mul_of_nonneg_left hgap' hC
        rw [mul_sub] at this;linarith
      have:C2*Lin<=C2*(∫ α in δ..(2/δ),prof δ α):=mul_le_mul_of_nonneg_left hLin hC
      have:C2*(∫ α in δ..(2/δ),prof δ α)<=C2*A:=mul_le_mul_of_nonneg_left hIA hC
      linarith
    linarith
theorem final:Tendsto (fun X:ℕ=>OMA.S_mo_452479.weightedSum X/(X:ℝ)^(2/3:ℝ)) atTop
    (𝓝 (4*OMA.S_mo_452479.twinPrimeConstant*𝒾          (1/3)^2/
      (2^(7/3:ℝ)*𝒾          (2/3)))):=by
  have hsum (X:ℕ):OMA.S_mo_452479.weightedSum X=fullSum X:=by
    have h1:OMA.S_mo_452479.weightedSum X=∑ x∈𝒥          (-(X:ℤ)) (X:ℤ),
        ∑ y∈𝒥          (-(X:ℤ)) (X:ℤ),stTerm X x y:=rfl
    rw [h1,weightedSum_eq_ab,fullSum,𝕖                 ]
  have hpow (X:ℕ):(X:ℝ)^(2/3:ℝ)=Nn X^2:=by
    unfold Nn
    rw [ <-𝓏                ,<-𝔹             (𝒨               _)]
    norm_num
  have hconst:4*OMA.S_mo_452479.twinPrimeConstant*𝒾          (1/3)^2/
      (2^(7/3:ℝ)*𝒾          (2/3))=C2*∫ α in Set.Ioi 0,areaF α:=by
    rw [integral_areaF]
    have h73:(2:ℝ)^(7/3:ℝ)=4*(2:ℝ)^((1:ℝ)/3):=by
      rw [show (7/3:ℝ)=2+1/3 by norm_num,𝓙             (by norm_num)]
      norm_num
    rw [h73]
    unfold C2 OMA.S_mo_452479.twinPrimeConstant
    have hG:𝒾          (2/3)≠0:=(𝕎                     (by norm_num)).ne'
    have h2:(2:ℝ)^((1:ℝ)/3)≠0:=by positivity
    field_simp
    try ring
  rw [hconst]
  refine tendsto_fullSum.congr fun X=>?_
  rw [hsum,hpow]
end WCS452479
end

theorem OMA.solution : type_of% @OMA.S_mo_452479.main := WCS452479.final
