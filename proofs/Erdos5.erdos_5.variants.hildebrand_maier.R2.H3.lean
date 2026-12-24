import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_R2
import Mathlib
open ArithmeticFunction renaming vonMangoldt → 𝒧,moebius → 𝒴,vonMangoldt_apply_prime → 𝓽,isMultiplicative_zeta → 𝔴,zeta → ĕ,vonMangoldt_le_log → Ė,one_apply → ė,mul_zeta_apply → Ę,mul_apply → ę,moebius_ne_zero_iff_squarefree → Ě,moebius_apply_prime → ě,isMultiplicative_moebius → Ĝ,add_apply → ĝ,abs_moebius_le_one → Ğ
open ArithmeticFunction.IsMultiplicative renaming prod_primeFactors → 𝕰,map_prod → 𝕱
open Complex renaming exp → 𝒵,ofReal_zero → 𝒹,ofReal_mul → 𝒾,ofReal_natCast → 𝓀,norm_real → 𝓃,ofReal_sum → 𝓉,I → 𝓚,continuous_re → 𝓬,ofReal_pow → 𝓷,continuous_ofReal → 𝓼,mul_re → 𝓿,ofReal_div → 𝔁,ofRealCLM → 𝔆,norm_exp → 𝔋,ofReal_inv → 𝔖,re_sum → 𝔝,ofReal_re → 𝔞,ofReal_im → 𝔟,ofReal_sub → 𝔵,real_smul → 𝕂,exp_sum → 𝕏,neg_re → 𝕓,norm_natCast → 𝕔,natCast_log → 𝕙,ofReal_one → 𝕜,exp_add → 𝕹,neg_im → 𝕼,ofReal_intCast → 𝖆,ofReal_prod → 𝖖,re_le_norm → 𝖛,div_re → Ċ,add_re → ċ,re → Ī
open Filter.Eventually renaming of_forall → 𝔡
open Finset renaming univ → 𝒝,mem_filter → 𝒞,sum_congr → 𝒡,mem_univ → 𝒥,mul_sum → 𝒦,sum_le_sum → 𝒨,Ioc → 𝒩,mem_Ioc → 𝒪,mem_image → 𝒱,Icc → 𝒶,sum_filter → 𝒺,sum_add_distrib → 𝒻,sum_le_sum_of_subset_of_nonneg → 𝒼,sum_nonneg → 𝒽,sum_coe_sort → 𝒿,card_univ → 𝓁,sum_const → 𝓂,prod_congr → 𝓄,mem_Icc → 𝓇,sum_sub_distrib → 𝓈,sum_div → 𝓊,sum_comm → 𝓏,mem_insert_of_mem → 𝓐,prod_mul_distrib → 𝓒,mem_range → 𝓖,mem_insert_self → 𝓗,card_image_of_injective → 𝓘,sum_mul → 𝓛,card_le_card_of_injOn → 𝓜,prod_le_prod → 𝓪,card_le_card → 𝓳,range → 𝓴,mem_erase → 𝓶,mem_Ico → 𝓸,mem_product → 𝓹,induction_on → 𝔀,sum_mul_sum → 𝔂,sum_subset → 𝔉,sum_equiv → 𝔌,sum_product' → 𝔏,prod_pos → 𝔔,Ico → 𝔗,sum_eq_zero → 𝔘,mem_biUnion → 𝔙,mem_image_of_mem → 𝔛,dvd_lcm → 𝔢,prod_const → 𝔣,sum_neg_distrib → 𝔥,dvd_prod_of_mem → 𝔦,sum_apply → 𝔩,le_sup → 𝔪,single_le_sum → 𝔫,prod_coe_sort → 𝔬,card_insert_of_notMem → 𝔯,powersetCard → 𝔱,mem_powerset → 𝔲,sum_Ico_eq_sum_range → 𝔳,ext_iff → 𝔷,sum_subtype → 𝔸,subset_univ → 𝔹,prod_insert → 𝔺,image_image → 𝔾,card_image_of_injOn → 𝔿,abs_sum_le_sum_abs → 𝕄,sum_insert → 𝕆,mem_insert → 𝕇,sum_image → 𝕌,prod_inv_distrib → 𝕍,prod_le_prod' → 𝕕,filter_subset → 𝕖,card_le_univ → 𝕛,prod_filter → 𝕞,mem_subtype → 𝕟,eq_empty_iff_forall_notMem → 𝕢,sum_ite_eq → 𝕤,range_mono → 𝕥,sum_le_univ_sum_of_nonneg → 𝕨,sum_fiberwise_of_maps_to → 𝕯,mem_sigma → 𝕳,sum_mul_sq_le_sq_mul_sq → 𝕴,nonempty_iff_ne_empty → 𝕻,prod_subtype_of_mem → 𝖀,prod_ne_zero_iff → 𝖅,card_biUnion_le → 𝖈,card_singleton → 𝖋,card_filter_le → 𝖌,sum_singleton → 𝖒,sum_erase_add → 𝖓,disjoint_left → 𝖔,card_image_le → 𝖕,sum_powerset → 𝖙,notMem_erase → 𝖚,prod_nonneg → 𝖝,prod_le_one → 𝖞,card_le_one → 𝖟,lcm_insert → Ą,mem_coe → Ē,lcm_dvd → ē,sup_le → Ģ,prod → ĩ,ext → Į
open Fintype renaming card → 𝒣,mem_piFinset → 𝒰,card_fin → 𝓆,sum_equiv → 𝓙,piFinset → 𝓥,sum_prod_type → 𝓫,equivFin → 𝓵,card_perm → 𝕡,prod_sum → 𝕭,card_fun → 𝕮,card_congr → 𝖘,sum_mul_sum → ń,prod_equiv → Ņ,ofInjective → ņ,card_subtype_compl → Ň,card_piFinset → ň
open Function renaming Injective → 𝒢,comp_def → 𝒷,comp_apply → 𝓅,Surjective → 𝓨,support → ŀ,id_def → Ł,Bijective → Ń
open Int renaming natAbs_natCast → 𝔄,emod_eq_emod_iff_emod_sub_eq_zero → 𝔓,dvd_of_emod_eq_zero → 𝕐,natAbs_dvd_natAbs → 𝕘,natAbs → 𝕩,natAbs_eq_zero → ĉ,natAbs_sub_le → đ,natCast_inj → Ĥ
open List renaming map_map → 𝖐,map_cons → ħ,finRange → Ĩ
open NNReal renaming coe_nonneg → 𝔈,mk → 𝕗,coe_le_coe → ă,coe_mk → ġ
open Nat renaming Primes → 𝒠,Prime → 𝒯,cast_nonneg → 𝒲,ModEq → 𝓍,modEq_zero_iff_dvd → 𝓎,prod_primeFactors_of_squarefree → 𝓠,primesLE → 𝓢,cast_add → 𝓣,Coprime → 𝓦,mem_primeFactors → 𝓧,div_add_mod → 𝓭,mem_divisors → 𝓯,pos_of_ne_zero → 𝓰,cast_one → 𝓱,prime_of_mem_primeFactors → 𝓲,mod_eq_of_lt → 𝓺,mem_primesLE → 𝓻,cast_mul → 𝔃,mul_comm → 𝔑,mul_le_mul_left → 𝔕,cast_prod → 𝔚,mod_lt → 𝔜,pos_of_mem_divisors → 𝔤,floor_le → 𝔨,le_floor_iff → 𝔮,div_le_div_right → 𝔰,sub_add_cancel → 𝕅,le_of_dvd → 𝕎,div_mul_le_self → 𝕠,totient_eq_div_primeFactors_mul → 𝕧,coprime_primes → 𝕫,add_sub_cancel → 𝕬,cast_sub → 𝕵,cast_pow → 𝕶,floor_natCast → 𝕷,mul_one → 𝕽,mul_add → 𝕾,add_mod → 𝕿,totient_pos → 𝖁,cast_ofNat → 𝖄,eq_of_mul_eq_mul_left → 𝖇,cast_zero → 𝖉,eq_zero_of_dvd_of_lt → 𝖊,add_sub_cancel_left → 𝖑,card_Icc → 𝖗,factorial_ne_zero → 𝖜,lt_floor_add_one → ā,add_right_cancel → Ă,primeCounting' → ć,div_mul_cancel → Ĉ,dvd_prime_pow → ď,add_sub_of_le → Đ,div_le_self → ģ,mul_assoc → ĭ,div_self → İ,card_Ioc → ı,add_mul → Ĵ
open Nat.ModEq renaming refl → 𝕸,add_left_cancel → 𝕺,add_right_cancel' → ľ,add_right_cancel → Ŀ
open Rat renaming cast_natCast → 𝔒,cast_sum → 𝕀,cast_inv → 𝕁
open Real renaming log → 𝒜,exp → 𝒤,log_nonneg → 𝒬,norm_eq_abs → 𝒭,tendsto_log_atTop → 𝒸,log_le_log → 𝓋,exp_pos → 𝓑,sqrt → 𝓓,exp_le_exp → 𝓡,rpow_one → 𝓩,summable_one_div_nat_rpow → 𝓮,rpow_def_of_pos → 𝓾,one_le_exp → 𝔅,rpow_add → 𝔇,log_pos → 𝔍,rpow_nonneg → 𝔎,rpow_natCast → 𝔧,rpow_neg → 𝔭,exp_log → 𝔶,log_le_sub_one_of_pos → 𝕃,rpow_sub → 𝕉,exp_sum → 𝕑,exp_add → 𝕒,rpow_pos_of_pos → 𝕚,add_one_le_exp → 𝕝,sq_sqrt → 𝕲,rpow_le_rpow_of_nonpos → 𝖂,isLittleO_log_id_atTop → 𝖃,log_pow → 𝖍,log_mul → 𝖎,log_exp → 𝖏,exp_le_one_iff → Ā,sqrt_eq_rpow → Ć,exp_nat_mul → Ď,log_prod → Ħ,log_inv → Ĭ
open Set renaming range → 𝒳,indicator_of_notMem → 𝓌,indicator_of_mem → 𝓔,mem_univ → 𝔐,mem_ofPred_eq → 𝕊,mem_range → 𝕣,countable_univ → 𝕪,mem_range_self → ą,ofPred_forall → č,InjOn → ğ,mem_preimage → Ġ,not_subset → ĥ,indicator → ī,mem_Icc → ĳ,mem_pi → ĵ,univ → ļ
open ZMod renaming chineseRemainder → 𝔊,val_natCast → Č


/-! Step H3 of reduction Erdos5.erdos_5.variants.hildebrand_maier.R2: positive lower density of large prime gaps from Bombieri-Vinogradov and H2.
The development below is from the Lean formalization OAI.NumberTheory.PrimeGaps by OpenAI
(github.com/openai/math, Apache License 2.0), ported to this Mathlib with small edits (lemma renames),
restricted to the declarations this step needs, with identifiers shortened and whitespace compressed
to fit the size cap. No statement was changed. -/

section
namespace OAI
namespace LargePrimeGaps
noncomputable def prime (n:ℕ):ℕ:=Nat.nth 𝒯 (n - 1)
noncomputable def largeGapIndices (C:ℝ) (N:ℕ):Finset ℕ:=by
  classical
  exact (𝒶 1 N).filter fun n =>
    C * 𝒜 (prime n:ℝ) < (prime (n + 1):ℝ) - (prime n:ℝ)
def lP (p:ℕ):ℕ:=ć p + 1
noncomputable def successor (p:ℕ):ℕ:=prime (lP p + 1)
theorem Iq (n:ℕ):𝒯 (prime n) :=
  Nat.prime_nth_prime _
theorem oZ {p:ℕ} (hp:𝒯 p):prime (lP p) = p:=by
  simpa [prime,lP,ć] using Nat.nth_count hp
theorem N7 (p:ℕ):0 < lP p:=by
  simp [lP]
theorem RQ {n:ℕ} (hn:0 < n):lP (prime n) = n:=by
  simp [lP,prime,Nat.primeCounting'_nth_eq,𝕅 hn]
theorem N8 {m n:ℕ} (hm:0 < m) (hmn:m < n) :
    prime m < prime n:=by
  apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
  omega
theorem TA {p:ℕ} (hp:𝒯 p):p < successor p:=by
  calc
    p = prime (lP p):=(oZ hp).symm
    _ < successor p:=N8 (N7 _) (Nat.lt_succ_self _)
theorem Rr (p:ℕ):𝒯 (successor p):=Iq _
noncomputable def oI (X h:ℕ):Finset ℕ:=by
  classical
  exact (𝒩 X (2 * X)).filter fun m =>
    (∃ p,𝒯 p ∧ m < p ∧ p ≤ m + h) ∧
      ∀ q,m + h < q → q ≤ m + 2 * h → ¬ 𝒯 q
noncomputable def nT (X h:ℕ):Finset ℕ:=by
  classical
  exact (𝒩 X (2 * X + h)).filter fun p => 𝒯 p ∧ p + h < successor p
theorem ED {X h m:ℕ} (hm:m ∈ oI X h) :
    ∃ p ∈ nT X h,m ∈ 𝔗 (p - h) p:=by
  classical
  obtain ⟨SM,⟨hex,hempty⟩⟩:=𝒞.mp hm
  obtain ⟨hp,hpprime,hmp,Vk⟩:=hex
  let S:=(𝒩 m (m + h)).filter 𝒯
  have hSne:S.Nonempty:=⟨hp,by simp [S,hpprime,hmp,Vk]⟩
  let p:=S.max' hSne
  have hpS:p ∈ S:=Finset.max'_mem S hSne
  obtain ⟨SN,hpprime⟩:=𝒞.mp hpS
  obtain ⟨hmp,Vk⟩:=𝒪.mp SN
  have hn:m + 2 * h < successor p:=by
    by_contra! Xg
    have hnext:=Rr p
    have hlt:=TA hpprime
    by_cases oA:successor p ≤ m + h
    · have hnS:successor p ∈ S:=by
        simp only [S,𝒞,𝒪]
        exact ⟨⟨lt_trans hmp hlt,oA⟩,hnext⟩
      have:=Finset.le_max' S (successor p) hnS
      exact (not_le_of_gt hlt) this
    · exact hempty (successor p) (by omega) Xg hnext
  refine ⟨p,?_,?_⟩
  · simp only [nT,𝒞,𝒪]
    obtain ⟨U7,Uj⟩:=𝒪.mp SM
    exact ⟨⟨by omega,by omega⟩,hpprime,by omega⟩
  · simp only [𝓸]
    omega
theorem QS (X h:ℕ) :
    (oI X h).card ≤ (nT X h).card * h:=by
  classical
  calc
    (oI X h).card ≤
        ((nT X h).biUnion fun p=>𝔗 (p - h) p).card:=by
      apply 𝓳
      intro m hm
      obtain ⟨p,hp,hmp⟩:=ED hm
      exact 𝔙.mpr ⟨p,hp,hmp⟩
    _ ≤ ∑ p ∈ nT X h,(𝔗 (p - h) p).card:=𝖈
    _ ≤ ∑ _p ∈ nT X h,h:=by
      apply 𝒨
      intro p _
      rw [Nat.card_Ico]
      omega
    _ = (nT X h).card * h:=by simp
theorem RU:ğ lP {p | 𝒯 p}:=by
  intro p hp q hq h
  simpa [oZ hp,oZ hq] using congrArg prime h
theorem zG (C:ℝ) (X h N:ℕ) (hN:0 < N)
    (hrange:2 * X + h ≤ prime N)
    (Cr:∀ p ∈ nT X h,C * 𝒜 (p:ℝ) ≤ (h:ℝ)) :
    (nT X h).card ≤ (largeGapIndices C N).card:=by
  classical
  apply 𝓜 lP
  · intro p hp
    obtain ⟨SN,hpprime,Xh⟩:=𝒞.mp hp
    obtain ⟨_,Xz⟩:=𝒪.mp SN
    have hipos:=N7 p
    have XE:lP p ≤ N:=by
      by_contra! hi
      have:=N8 hN hi
      rw [oZ hpprime] at this
      omega
    have Yk:(p:ℝ) + (h:ℝ) < (successor p:ℝ):=by exact_mod_cast Xh
    change lP p ∈ largeGapIndices C N
    simp only [largeGapIndices,𝒞,𝓇]
    refine ⟨⟨hipos,XE⟩,?_⟩
    rw [oZ hpprime]
    have YQ:=Cr p hp
    change C * 𝒜 (p:ℝ) < (successor p:ℝ) - (p:ℝ)
    linarith
  · intro p hp q hq h
    exact RU (𝒞.mp hp).2.1 (𝒞.mp hq).2.1 h
theorem R8 {ι:Type*} (s:Finset ι) (w u:ι → ℝ)
    (hw:∀ i ∈ s,0 ≤ w i) (hu:∀ i ∈ s,0 ≤ u i) :
    (∑ i ∈ s,w i * u i) ^ 2 ≤
      (∑ i ∈ s with 0 < u i,w i) * (∑ i ∈ s,w i * u i ^ 2):=by
  classical
  rw [𝒺]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i hi
    split_ifs
    · exact hw i hi
    · exact le_rfl
  · intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i hi
    by_cases hui:0 < u i
    · simp only [if_pos hui]
      nlinarith [sq_nonneg (w i * u i)]
    · have V0:u i = 0:=le_antisymm (le_of_not_gt hui) (hu i hi)
      simp [V0]
theorem Nb {ι:Type*} (s:Finset ι) (w u v:ι → ℝ)
    (hw:∀ i ∈ s,0 ≤ w i) (hv:∀ i ∈ s,0 ≤ v i)
    (Uk:∀ i ∈ s,0 < v i → 1 ≤ v i) :
    (∑ i ∈ s with 0 < u i,w i) ≤
      (∑ i ∈ s with 0 < u i ∧ v i = 0,w i) + ∑ i ∈ s,w i * v i:=by
  classical
  simp only [𝒺,← 𝒻]
  apply 𝒨
  intro i hi
  by_cases hui:0 < u i
  · by_cases hvi:v i = 0
    · simp [hui,hvi]
    · simp only [hui,hvi,and_false,ite_false,ite_true,zero_add]
      exact le_mul_of_one_le_right (hw i hi) (Uk i hi (lt_of_le_of_ne (hv i hi) (Ne.symm hvi)))
  · simp only [hui,false_and,ite_false,zero_add]
    exact mul_nonneg (hw i hi) (hv i hi)
theorem TY {ι:Type*} [DecidableEq ι] (s t:Finset ι) (w:ι → ℝ)
    (ht:t ⊆ s) :
    (∑ i ∈ t,w i) ^ 2 ≤ (t.card:ℝ) * ∑ i ∈ s,w i ^ 2:=by
  have hc:=𝕴 t (fun _=>(1:ℝ)) w
  simp only [one_mul,one_pow,𝓂,nsmul_eq_mul,mul_one] at hc
  refine hc.trans ?_
  apply mul_le_mul_of_nonneg_left _ (𝒲 _)
  exact 𝒼 ht (fun _ _ _=>sq_nonneg _)
theorem Qm {ι:Type*} [DecidableEq ι]
    (s:Finset ι) (w u v:ι → ℝ) (X a K b M:ℝ)
    (hX:0 < X) (ha:0 < a) (hK:0 < K) (hM:0 < M)
    (hb:b < a ^ 2 / K)
    (hw:∀ i ∈ s,0 ≤ w i) (hu:∀ i ∈ s,0 ≤ u i)
    (hv:∀ i ∈ s,0 ≤ v i) (Uk:∀ i ∈ s,0 < v i → 1 ≤ v i)
    (QV:a * X ≤ ∑ i ∈ s,w i * u i)
    (N9:(∑ i ∈ s,w i * u i ^ 2) ≤ K * X)
    (M4:(∑ i ∈ s,w i * v i) ≤ b * X)
    (EH:(∑ i ∈ s,w i ^ 2) ≤ M * X) :
    (a ^ 2 / K - b) ^ 2 / M * X ≤
      ((s.filter fun i=>0 < u i ∧ v i = 0).card:ℝ):=by
  classical
  let A:=s.filter fun i=>0 < u i
  let T:=s.filter fun i=>0 < u i ∧ v i = 0
  have U8:0 ≤ ∑ i ∈ A,w i := 𝒽 fun i hi=>hw i (𝒞.mp hi).1
  have Xj:=R8 s w u hw hu
  have U9:=mul_self_le_mul_self (le_of_lt (mul_pos ha hX)) QV
  have WA:(a ^ 2 * X) * X ≤ ((∑ i ∈ A,w i) * K) * X:=by
    calc
      _ = (a * X) * (a * X):=by ring
      _ ≤ (∑ i ∈ s,w i * u i) * (∑ i ∈ s,w i * u i):=U9
      _ = (∑ i ∈ s,w i * u i) ^ 2:=by ring
      _ ≤ (∑ i ∈ A,w i) * (∑ i ∈ s,w i * u i ^ 2):=Xj
      _ ≤ (∑ i ∈ A,w i) * (K * X):=mul_le_mul_of_nonneg_left N9 U8
      _ = _:=by ring
  have VA:a ^ 2 / K * X ≤ ∑ i ∈ A,w i:=by
    rw [div_mul_eq_mul_div,div_le_iff₀ hK]
    exact (mul_le_mul_iff_left₀ hX).mp (by nlinarith only [WA])
  have Xk:=Nb s w u v hw hv Uk
  have VE:(a ^ 2 / K - b) * X ≤ ∑ i ∈ T,w i:=by
    dsimp [A] at VA
    dsimp [T]
    linarith
  have Vc:0 ≤ (a ^ 2 / K - b) * X:=mul_nonneg (sub_nonneg.mpr hb.le) hX.le
  have UF:=mul_self_le_mul_self Vc VE
  have Xl:=TY s T w (𝕖 _ s)
  have TD:(0:ℝ) ≤ T.card:=𝒲 _
  have VF:(a ^ 2 / K - b) ^ 2 * X * X ≤ (T.card:ℝ) * M * X:=by
    calc
      _ = ((a ^ 2 / K - b) * X) * ((a ^ 2 / K - b) * X):=by ring
      _ ≤ (∑ i ∈ T,w i) * (∑ i ∈ T,w i):=UF
      _ = (∑ i ∈ T,w i) ^ 2:=by ring
      _ ≤ (T.card:ℝ) * (∑ i ∈ s,w i ^ 2):=Xl
      _ ≤ (T.card:ℝ) * (M * X):=mul_le_mul_of_nonneg_left EH TD
      _ = _:=by ring
  rw [div_mul_eq_mul_div,div_le_iff₀ hM]
  exact (mul_le_mul_iff_left₀ hX).mp VF
noncomputable def theta (n:ℕ):ℝ:=if 𝒯 n then 𝒜 n else 0
noncomputable def average (X:ℕ) (f:ℕ → ℝ):ℝ :=
  (∑ m ∈ 𝒩 X (2 * X),f m) / (X:ℝ)
noncomputable def detector (X:ℕ) (B:Finset ℕ) (m:ℕ):ℝ :=
  (∑ b ∈ B,theta (m + b)) / 𝒜 (X:ℝ)
noncomputable def aD (lam:ℝ) (X:ℕ):ℕ :=
  ⌊lam * 𝒜 (X:ℝ)⌋₊
theorem b9 {X:ℕ} (hX:2 ≤ X):0 < 𝒜 (X:ℝ) := 𝔍 (by exact_mod_cast (show 1 < X by omega))
theorem theta_nonneg (n:ℕ):0 ≤ theta n:=by
  by_cases hn:𝒯 n
  · simp only [theta,if_pos hn]
    exact (b9 hn.two_le).le
  · simp [theta,hn]
theorem S9 (n:ℕ):0 < theta n ↔ 𝒯 n:=by
  by_cases hn:𝒯 n
  · simp only [theta,hn,iff_true]
    exact b9 hn.two_le
  · simp [theta,hn]
theorem Cu {X:ℕ} (hX:2 ≤ X) (B:Finset ℕ) (m:ℕ) :
    0 ≤ detector X B m :=
  div_nonneg (𝒽 fun _ _=>theta_nonneg _) (b9 hX).le
theorem Aw {X:ℕ} (hX:2 ≤ X) (B:Finset ℕ) (m:ℕ) :
    0 < detector X B m ↔ ∃ b ∈ B,𝒯 (m + b):=by
  rw [detector,div_pos_iff_of_pos_right (b9 hX),
    Finset.sum_pos_iff_of_nonneg (fun _ _=>theta_nonneg _)]
  simp only [S9]
theorem R9 {X m:ℕ} (hX:2 ≤ X) (hm:X < m)
    (B:Finset ℕ) (hv:0 < detector X B m):1 ≤ detector X B m:=by
  obtain ⟨b,hb,hp⟩:=(Aw hX B m).mp hv
  have hlog:𝒜 (X:ℝ) ≤ theta (m + b):=by
    rw [theta,if_pos hp]
    apply 𝓋 (by exact_mod_cast (show 0 < X by omega))
    exact_mod_cast (show X ≤ m + b by omega)
  have hsum:=𝔫 (fun q (_:q ∈ B)=>theta_nonneg (m + q)) hb
  rw [detector,le_div_iff₀ (b9 hX),one_mul]
  exact hlog.trans hsum
theorem Nc {X:ℕ} (hX:2 ≤ X) (h m:ℕ) :
    0 < detector X (𝒩 0 h) m ↔
      ∃ p,𝒯 p ∧ m < p ∧ p ≤ m + h:=by
  rw [Aw hX]
  constructor
  · rintro ⟨b,hb,hp⟩
    obtain ⟨hb0,YS⟩:=𝒪.mp hb
    exact ⟨m + b,hp,by omega,by omega⟩
  · rintro ⟨p,hp,hmp,hph⟩
    refine ⟨p - m,?_,?_⟩
    · simp only [𝒪]
      omega
    · simpa [Đ hmp.le] using hp
theorem KI {X:ℕ} (hX:2 ≤ X) (h m:ℕ) :
    detector X (𝒩 h (2 * h)) m = 0 ↔
      ∀ q,m + h < q → q ≤ m + 2 * h → ¬ 𝒯 q:=by
  have hnonneg:=Cu hX (𝒩 h (2 * h)) m
  have heq:detector X (𝒩 h (2 * h)) m = 0 ↔
      ¬ 0 < detector X (𝒩 h (2 * h)) m:=by
    constructor <;> intro nh <;> linarith
  rw [heq,Aw hX]
  constructor
  · intro hnone q Yv Yw hp
    apply hnone
    refine ⟨q - m,?_,?_⟩
    · simp only [𝒪]
      omega
    · simpa [Đ (show m ≤ q by omega)] using hp
  · intro hnone
    rintro ⟨b,hb,hp⟩
    obtain ⟨Yx,Yy⟩:=𝒪.mp hb
    exact hnone (m + b) (by omega) (by omega) hp
theorem DM {X:ℕ} (hX:2 ≤ X) (h:ℕ) :
    oI X h = (𝒩 X (2 * X)).filter fun m =>
      0 < detector X (𝒩 0 h) m ∧ detector X (𝒩 h (2 * h)) m = 0:=by
  classical
  ext m
  simp only [oI,𝒞,Nc hX,
    KI hX]
theorem Fy {X h:ℕ} (hX:2 ≤ X) (w:ℕ → ℝ)
    (a K b M:ℝ) (ha:0 < a) (hK:0 < K) (hM:0 < M) (hb:b < a ^ 2 / K)
    (hw:∀ m ∈ 𝒩 X (2 * X),0 ≤ w m)
    (QV:a ≤ average X (fun m=>w m * detector X (𝒩 0 h) m))
    (N9:average X (fun m=>w m * detector X (𝒩 0 h) m ^ 2) ≤ K)
    (M4:average X (fun m=>w m * detector X (𝒩 h (2 * h)) m) ≤ b)
    (EH:average X (fun m=>w m ^ 2) ≤ M) :
    (a ^ 2 / K - b) ^ 2 / M * (X:ℝ) ≤ ((oI X h).card:ℝ):=by
  classical
  have OT:(0:ℝ) < X:=by exact_mod_cast (show 0 < X by omega)
  rw [DM hX]
  apply Qm _ w _ _ (X:ℝ) a K b M OT ha hK hM hb hw
  · intro m _
    exact Cu hX _ m
  · intro m _
    exact Cu hX _ m
  · intro m hm hv
    exact R9 hX (𝒪.mp hm).1 _ hv
  · exact (le_div_iff₀ OT).mp QV
  · exact (div_le_iff₀ OT).mp N9
  · exact (div_le_iff₀ OT).mp M4
  · exact (div_le_iff₀ OT).mp EH
open Filter
theorem Vd (n:ℕ):n ≤ prime n:=by
  have:=Nat.add_two_le_nth_prime (n - 1)
  change n ≤ Nat.nth 𝒯 (n - 1)
  omega
theorem Qe:Tendsto prime atTop atTop :=
  tendsto_atTop_mono Vd tendsto_id
theorem Qn {n:ℕ} (hn:0 < n):Nat.primeCounting (prime n) = n:=by
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  change Nat.count 𝒯 (prime n + 1) = n
  rw [Nat.count_succ,if_pos (Iq n)]
  have:=RQ hn
  exact this
theorem DN :
    ∀ᶠ n:ℕ in atTop,
      (n:ℝ) * 𝒜 (prime n:ℝ) ≤ (𝒜 4 + 1) * (prime n:ℝ):=by
  have Um:=(tendsto_natCast_atTop_atTop.comp Qe).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num:(0:ℝ) < 1))
  filter_upwards [Um,eventually_ge_atTop 1] with n hn hnpos
  simp only [𝓅,𝕷,Qn (by omega:0 < n)] at hn
  exact (le_div_iff₀ (b9 (Iq n).two_le)).mp hn
noncomputable def kL (N:ℕ):ℕ:=prime N / 3
theorem qC:Tendsto kL atTop atTop :=
  (Nat.tendsto_div_const_atTop (by norm_num:(3:ℕ) ≠ 0)).comp Qe
theorem Fz :
    ∀ᶠ N:ℕ in atTop,2 ≤ kL N ∧
      (N:ℝ) * 𝒜 (kL N:ℝ) ≤
        (6 * (𝒜 4 + 1)) * (kL N:ℝ):=by
  filter_upwards [DN,
    qC.eventually (eventually_ge_atTop 2)] with N Um hX
  refine ⟨hX,?_⟩
  have hprime:kL N ≤ prime N:=ģ _ _
  have hlog:𝒜 (kL N:ℝ) ≤ 𝒜 (prime N:ℝ) := 𝓋 (by exact_mod_cast (show 0 < kL N by omega))
      (by exact_mod_cast hprime)
  have V5:prime N ≤ 6 * kL N:=by
    have hmod:=𝔜 (prime N) (by norm_num:0 < 3)
    have hdiv:=𝓭 (prime N) 3
    change 2 ≤ prime N / 3 at hX
    change prime N ≤ 6 * (prime N / 3)
    omega
  have hsize:(prime N:ℝ) ≤ 6 * (kL N:ℝ):=by exact_mod_cast V5
  have hA:0 ≤ 𝒜 4 + 1:=by positivity
  calc
    (N:ℝ) * 𝒜 (kL N:ℝ) ≤
        (N:ℝ) * 𝒜 (prime N:ℝ):=mul_le_mul_of_nonneg_left hlog (𝒲 _)
    _ ≤ (𝒜 4 + 1) * (prime N:ℝ):=Um
    _ ≤ (6 * (𝒜 4 + 1)) * (kL N:ℝ):=by
      nlinarith [mul_le_mul_of_nonneg_left hsize hA]
theorem kF {lam:ℝ} (c8:0 ≤ lam) {X:ℕ} (hX:2 ≤ X) :
    (aD lam X:ℝ) ≤ lam * 𝒜 (X:ℝ) := 𝔨 (mul_nonneg c8 (b9 hX).le)
theorem Jy (lam:ℝ) (c8:0 < lam) :
    ∀ᶠ X:ℕ in atTop,aD lam X ≤ X:=by
  have he:=tendsto_natCast_atTop_atTop.eventually (𝖃.bound
    (by positivity:0 < 1 / lam))
  filter_upwards [he,eventually_ge_atTop 2] with X hbound hX
  have hlog:=b9 hX
  simp only [𝒭,id_eq,abs_of_nonneg hlog.le,
    abs_of_nonneg (show (0:ℝ) ≤ (X:ℝ) from 𝒲 X)] at hbound
  have hmul:lam * 𝒜 (X:ℝ) ≤ (X:ℝ):=by
    calc
      lam * 𝒜 (X:ℝ) ≤ lam * ((1 / lam) * (X:ℝ)) :=
        mul_le_mul_of_nonneg_left hbound c8.le
      _ = (X:ℝ):=by field_simp
  exact_mod_cast (kF c8.le hX).trans hmul
theorem Az (C:ℝ) (hC:0 < C) :
    ∀ᶠ X:ℕ in atTop,∀ p:ℕ,0 < p → p ≤ 3 * X →
      C * 𝒜 (p:ℝ) ≤ (aD (C + 1) X:ℝ):=by
  have hlim:Tendsto (fun X:ℕ=>𝒜 (X:ℝ)) atTop atTop :=
    𝒸.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop (C * 𝒜 3 + 1)),
    eventually_ge_atTop 2] with X hlog hX
  intro p hp hpX
  have OT:(0:ℝ) < X:=by exact_mod_cast (show 0 < X by omega)
  have Oa:𝒜 (p:ℝ) ≤ 𝒜 (3 * (X:ℝ)) := 𝓋 (by exact_mod_cast hp) (by exact_mod_cast hpX)
  rw [𝖎 (by norm_num) OT.ne'] at Oa
  have hfloor:=ā ((C + 1) * 𝒜 (X:ℝ))
  change (C + 1) * 𝒜 (X:ℝ) < (aD (C + 1) X:ℝ) + 1 at hfloor
  nlinarith [mul_le_mul_of_nonneg_left Oa hC.le]
theorem JE {C delta lam A:ℝ} {X N:ℕ}
    (hdelta:0 < delta) (c8:0 < lam) (hA:0 < A)
    (hX:2 ≤ X) (hN:0 < N)
    (hrange:2 * X + aD lam X ≤ prime N)
    (Cr:∀ p ∈ nT X (aD lam X),
      C * 𝒜 (p:ℝ) ≤ (aD lam X:ℝ))
    (OV:(N:ℝ) * 𝒜 (X:ℝ) ≤ A * (X:ℝ))
    (SO:delta * (X:ℝ) ≤ ((oI X (aD lam X)).card:ℝ)) :
    delta / (A * lam) * (N:ℝ) ≤ ((largeGapIndices C N).card:ℝ):=by
  have hcount:=QS X (aD lam X)
  have Ve:=zG C X (aD lam X) N hN
    hrange Cr
  have hmul:delta * (X:ℝ) ≤
      ((largeGapIndices C N).card:ℝ) * (lam * 𝒜 (X:ℝ)):=by
    calc
      delta * (X:ℝ) ≤ ((oI X (aD lam X)).card:ℝ):=SO
      _ ≤ ((nT X (aD lam X)).card:ℝ) * (aD lam X:ℝ) :=
        by exact_mod_cast hcount
      _ ≤ ((largeGapIndices C N).card:ℝ) * (aD lam X:ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Ve) (𝒲 _)
      _ ≤ ((largeGapIndices C N).card:ℝ) * (lam * 𝒜 (X:ℝ)) :=
        mul_le_mul_of_nonneg_left (kF c8.le hX) (𝒲 _)
  have hcomp:=mul_le_mul_of_nonneg_left OV hdelta.le
  have Yl:=mul_le_mul_of_nonneg_left hmul hA.le
  have hpos:=b9 hX
  apply (mul_le_mul_iff_left₀ hpos).mp
  apply (mul_le_mul_iff_right₀ (mul_pos hA c8)).mp
  calc
    (A * lam) * (delta / (A * lam) * (N:ℝ) * 𝒜 (X:ℝ)) =
        delta * ((N:ℝ) * 𝒜 (X:ℝ)):=by field_simp [hA.ne',c8.ne']
    _ ≤ A * (delta * (X:ℝ)):=by nlinarith
    _ ≤ (A * lam) * (((largeGapIndices C N).card:ℝ) * 𝒜 (X:ℝ)):=by
      nlinarith
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
noncomputable def e6 {ι:Type*} (X:ℕ) (d:ι → ℕ):ι → ℝ :=
  fun i=>𝒜 (d i:ℝ) / 𝒜 (X:ℝ)
noncomputable def aV {ι:Type*} [Fintype ι]
    (X:ℕ) (F:(ι → ℝ) → ℝ) (d:ι → ℕ):ℝ :=
  (∏ i,(𝒴 (d i):ℝ)) * F (e6 X d)
noncomputable def aO {ι:Type*} [Fintype ι] [DecidableEq ι]
    (X:ℕ) (F:(ι → ℝ) → ℝ) (m:ℕ) (b:ι → ℕ):ℝ :=
  ∑ d ∈ 𝓥 (fun i=>(m + b i).divisors),aV X F d
def eo {ι:Type*} [Fintype ι] (F:(ι → ℝ) → ℝ) (rho:ℝ):Prop :=
  ∀ v:ι → ℝ,(∀ i,0 ≤ v i) → rho < ∑ i,v i → F v = 0
theorem gY {ι:Type*} [Fintype ι]
    {X:ℕ} {F:(ι → ℝ) → ℝ} {d:ι → ℕ} :
    aV X F d ≠ 0 ↔
      (∀ i,Squarefree (d i)) ∧ F (e6 X d) ≠ 0:=by
  simp only [aV,mul_ne_zero_iff,𝖅, 𝒥,forall_true_left,Int.cast_ne_zero, Ě]
theorem kP {ι:Type*} {X:ℕ} (hX:2 ≤ X)
    {d:ι → ℕ} (hd:∀ i,0 < d i) (i:ι):0 ≤ e6 X d i:=by
  exact div_nonneg (𝒬 (by exact_mod_cast hd i)) (b9 hX).le
theorem q5 {ι:Type*} [Fintype ι]
    {X:ℕ} (hX:2 ≤ X) {F:(ι → ℝ) → ℝ} {rho:ℝ}
    (cD:eo F rho) {d:ι → ℕ} (hd:∀ i,0 < d i)
    (hF:F (e6 X d) ≠ 0) :
    ((∏ i,d i:ℕ):ℝ) ≤ 𝒤 (rho * 𝒜 (X:ℝ)):=by
  have hsum:∑ i,e6 X d i ≤ rho:=by
    by_contra! hgt
    exact hF (cD _ (kP hX hd) hgt)
  have hlog:∑ i,𝒜 (d i:ℝ) ≤ rho * 𝒜 (X:ℝ):=by
    apply (div_le_iff₀ (b9 hX)).mp
    simpa only [e6,𝓊] using hsum
  calc
    ((∏ i,d i:ℕ):ℝ) = 𝒤 (∑ i,𝒜 (d i:ℝ)):=by
      rw [𝕑,𝔚]
      apply 𝓄 rfl
      intro i _
      exact (𝔶 (by exact_mod_cast hd i)).symm
    _ ≤ 𝒤 (rho * 𝒜 (X:ℝ)):=𝓡.mpr hlog
theorem vT {ι:Type*} [Fintype ι]
    {X:ℕ} (hX:2 ≤ X) {F:(ι → ℝ) → ℝ} {rho:ℝ}
    (cD:eo F rho) {d:ι → ℕ} (hd:∀ i,0 < d i)
    (hF:F (e6 X d) ≠ 0) (i:ι) :
    d i ≤ ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊:=by
  have hprod:0 < ∏ i,d i:=𝔔 fun i _=>hd i
  have hle:d i ≤ ∏ i,d i:=𝕎 hprod (𝔦 _ (𝒥 i))
  exact (𝔮 (𝓑 _).le).mpr
    ((by exact_mod_cast hle:(d i:ℝ) ≤ ((∏ i,d i:ℕ):ℝ)).trans
      (q5 hX cD hd hF))
theorem uO {ι:Type*} [Fintype ι]
    (X:ℕ) (F:(ι → ℝ) → ℝ) (d:ι → ℕ) :
    |aV X F d| ≤ |F (e6 X d)|:=by
  rw [aV,abs_mul,Finset.abs_prod]
  have hp:(∏ i,|(𝒴 (d i):ℝ)|) ≤ 1:=by
    apply 𝖞
    · intro i _
      exact abs_nonneg _
    · intro i _
      exact_mod_cast (Ğ (n:=d i))
  simpa using mul_le_mul_of_nonneg_right hp (abs_nonneg (F (e6 X d)))
theorem Ob {ι:Type*} [Fintype ι] [DecidableEq ι]
    {X:ℕ} (hX:2 ≤ X) {F:(ι → ℝ) → ℝ} {rho:ℝ}
    (cD:eo F rho) (m:ℕ) (hm:0 < m) (b:ι → ℕ) :
    aO X F m b =
      ∑ d ∈ (𝓥 (fun _:ι => 𝒶 1 ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊)).filter
          (fun d=>∀ i,d i ∣ m + b i),aV X F d:=by
  classical
  unfold aO
  symm
  apply 𝔉
  · intro d hd
    have Ym:=𝒰.mp (𝒞.mp hd).1
    have WB:=(𝒞.mp hd).2
    apply 𝒰.mpr
    intro i
    exact 𝓯.mpr ⟨WB i,by omega⟩
  · intro d hd Uq
    by_contra hne
    have Ao:∀ i,0 < d i:=by
      intro i
      have hdmem:=𝒰.mp hd i
      exact 𝔤 hdmem
    have hF:=(gY.mp hne).2
    apply Uq
    apply 𝒞.mpr
    refine ⟨𝒰.mpr (fun i=>?_),fun i=>?_⟩
    · exact 𝓇.mpr ⟨Ao i,vT hX cD Ao hF i⟩
    · exact (𝓯.mp (𝒰.mp hd i)).1
def dY (X q c:ℕ):Finset ℕ :=
  (𝒩 X (2 * X)).filter fun m=>m % q = c
theorem vV (X:ℕ) {q c:ℕ} (hq:0 < q) (hc:c < q) :
    |((dY X q c).card:ℝ) - (X:ℝ) / (q:ℝ)| ≤ 2:=by
  have Oa:(dY X q c).card ≤
      (𝒶 (X / q) ((2 * X) / q)).card:=by
    apply 𝓜 (fun m=>m / q)
    · intro m hm
      obtain ⟨SM,hmc⟩:=𝒞.mp hm
      obtain ⟨U7,Uj⟩:=𝒪.mp SM
      exact 𝓇.mpr ⟨𝔰 U7.le,𝔰 Uj⟩
    · intro m hm n hn heq
      have hmc:=(𝒞.mp hm).2
      have hnc:=(𝒞.mp hn).2
      have Ur:=𝓭 m q
      have hndiv:=𝓭 n q
      change m / q = n / q at heq
      rw [heq,hmc] at Ur
      rw [hnc] at hndiv
      omega
  have V6:(Finset.Ioo (X / q) ((2 * X) / q)).card ≤
      (dY X q c).card:=by
    apply 𝓜 (fun k=>q * k + c)
    · intro k hk
      obtain ⟨Yz,YA⟩:=Finset.mem_Ioo.mp hk
      have hrX:=𝔜 X hq
      have Xm:=𝔜 (2 * X) hq
      have WC:=𝓭 X q
      have V7:=𝓭 (2 * X) q
      change q * k + c ∈ dY X q c
      simp only [dY,𝒞,𝒪]
      refine ⟨⟨?_,?_⟩,?_⟩
      · have hh:=𝔕 q (show X / q + 1 ≤ k by omega)
        simp only [𝕾,𝕽] at hh
        omega
      · have hh:=𝔕 q (show k + 1 ≤ (2 * X) / q by omega)
        simp only [𝕾,𝕽] at hh
        omega
      · simp [𝕿,𝓺 hc]
    · intro k _ l _ heq
      exact 𝖇 hq (Ă heq)
  rw [𝖗] at Oa
  rw [Nat.card_Ioo] at V6
  have hord:X / q ≤ (2 * X) / q:=𝔰 (by omega)
  have hu:(dY X q c).card + X / q ≤ (2 * X) / q + 1:=by omega
  have hl:(2 * X) / q ≤ (dY X q c).card + X / q + 1:=by omega
  have hrX:=𝔜 X hq
  have Xm:=𝔜 (2 * X) hq
  have WC:=𝓭 X q
  have V7:=𝓭 (2 * X) q
  have VJ:(dY X q c).card * q ≤ X + 2 * q:=by
    have hh:=𝔕 q hu
    rw [𝔑]
    simp only [𝕾,𝕽] at hh
    omega
  have VK:X ≤ (dY X q c).card * q + 2 * q:=by
    have hh:=𝔕 q hl
    rw [𝔑]
    simp only [𝕾,𝕽] at hh
    omega
  have S8:(0:ℝ) < q:=by exact_mod_cast hq
  have VN:((dY X q c).card:ℝ) * q ≤ (X:ℝ) + 2 * q:=by
    exact_mod_cast VJ
  have XB:(X:ℝ) ≤ ((dY X q c).card:ℝ) * q + 2 * q:=by
    exact_mod_cast VK
  have hu':((dY X q c).card:ℝ) ≤ (X:ℝ) / q + 2:=by
    have hh:=(le_div_iff₀ S8).mpr VN
    simpa [add_div,S8.ne'] using hh
  have hl':(X:ℝ) / q ≤ ((dY X q c).card:ℝ) + 2:=by
    apply (div_le_iff₀ S8).mpr
    nlinarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩
def bD {ι:Type*} [Fintype ι] (d:ι → ℕ):ℕ:=𝒝.lcm d
theorem kS {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,0 < d i):0 < bD d:=by
  apply 𝓰
  exact Finset.lcm_ne_zero_iff.mpr fun i _=>(hd i).ne'
theorem q6 {ι:Type*} [Fintype ι] (d:ι → ℕ) :
    bD d ∣ ∏ i,d i := ē fun _ hi=>𝔦 d hi
theorem O1 {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,0 < d i):bD d ≤ ∏ i,d i := 𝕎 (𝔔 fun i _=>hd i) (q6 d)
theorem Tf {ι:Type*} (s:Finset ι) (d:ι → ℕ) (m c:ℕ) :
    𝓍 (s.lcm d) m c ↔ ∀ i ∈ s,𝓍 (d i) m c:=by
  classical
  constructor
  · intro h i hi
    exact h.of_dvd (𝔢 hi)
  · induction s using 𝔀 with
    | empty=>intro _; exact Nat.modEq_one
    | @insert a s ha ih =>
      intro h
      rw [Ą]
      exact Nat.mod_lcm (h a (𝓗 a s))
        (ih fun i hi=>h i (𝓐 hi))
theorem k7 {ι:Type*} [Fintype ι]
    (d b:ι → ℕ) {c:ℕ} (hc:∀ i,d i ∣ c + b i) (m:ℕ) :
    (∀ i,d i ∣ m + b i) ↔ 𝓍 (bD d) m c:=by
  rw [bD,Tf]
  simp only [𝒥,forall_true_left]
  constructor
  · intro hm i
    apply Ŀ (𝕸 (b i))
    exact (𝓎.mpr (hm i)).trans (𝓎.mpr (hc i)).symm
  · intro hm i
    exact ((hm i |>.add_right (b i)).dvd_iff (dvd_refl (d i))).mpr (hc i)
def jL {ι:Type*} [Fintype ι] (d b:ι → ℕ):Prop :=
  ∃ c < bD d,∀ i,d i ∣ c + b i
theorem zH {ι:Type*} [Fintype ι] {d b:ι → ℕ}
    (hd:∀ i,0 < d i) {m:ℕ} (hm:∀ i,d i ∣ m + b i):jL d b:=by
  refine ⟨m % bD d,𝔜 _ (kS hd),?_⟩
  apply (k7 d b hm _).mpr
  simp [𝓍]
def qE {ι:Type*} [Fintype ι] (d b:ι → ℕ):Prop :=
  ∀ p,𝒯 p → p ∣ bD d →
    ∀ i j,p ∣ d i → p ∣ d j → 𝓍 p (b i) (b j)
theorem oB {ι:Type*} [Fintype ι]
    {d b:ι → ℕ} (h:jL d b):qE d b:=by
  obtain ⟨c,_,hc⟩:=h
  intro p _ _ i j hpi hpj
  apply 𝕺 (𝕸 c)
  exact (𝓎.mpr (hpi.trans (hc i))).trans
    (𝓎.mpr (hpj.trans (hc j))).symm
theorem r5 {n k:ℕ} (hn:Squarefree n)
    (h:∀ p,𝒯 p → p ∣ n → p ∣ k):n ∣ k:=by
  by_cases hk:k = 0
  · simp [hk]
  rw [← 𝓠 hn,Nat.prod_primeFactors_dvd_iff hk]
  intro p hp
  obtain ⟨hpp,hpn,_⟩:=𝓧.mp hp
  exact 𝓧.mpr ⟨hpp,h p hpp hpn,hk⟩
theorem oC {ι:Type*} [Fintype ι]
    {d b:ι → ℕ} (hd:∀ i,Squarefree (d i)) (h:qE d b) :
    jL d b:=by
  classical
  have Ao:∀ i,0 < d i:=fun i=>𝓰 (hd i).ne_zero
  let P:={p:ℕ // p ∈ (bD d).primeFactors}
  have hp:∀ p:P,𝒯 p.val:=fun p=>𝓲 p.property
  have hit:∀ p:P,∃ i,p.val ∣ d i:=by
    intro p
    have hpq:=(𝓧.mp p.property).2.1
    obtain ⟨i,_,hi⟩:=((hp p).prime.dvd_finsetProd_iff d).mp
      (hpq.trans (q6 d))
    exact ⟨i,hi⟩
  choose idx hidx using hit
  let a:P → ℕ:=fun p=>(p.val - b (idx p) % p.val) % p.val
  obtain ⟨c,hc⟩:=Nat.chineseRemainderOfFinset a (fun p:P=>p.val) 𝒝
    (fun p _=>(hp p).ne_zero) (by
      intro p _ q _ hpq
      exact (𝕫 (hp p) (hp q)).mpr fun heq=>hpq (Subtype.ext heq))
  apply zH Ao (m:=c)
  intro i
  apply r5 (hd i)
  intro p hpp hpi
  have hpq:p ∣ bD d:=hpi.trans (𝔢 (𝒥 i))
  let p':P:=⟨p,𝓧.mpr ⟨hpp,hpq,(kS Ao).ne'⟩⟩
  have hshift:𝓍 p (b (idx p')) (b i):=h p hpp hpq (idx p') i (hidx p') hpi
  have hres:𝓍 p c (a p'):=hc p' (𝒥 _)
  have hb:b (idx p') % p < p:=𝔜 _ hpp.pos
  have hzero:𝓍 p (a p' + b (idx p')) 0:=by
    change (((p - b (idx p') % p) % p + b (idx p')) % p) = 0 % p
    rw [Nat.zero_mod,𝕿,Nat.mod_mod]
    calc
      ((p - b (idx p') % p) % p + b (idx p') % p) % p =
          ((p - b (idx p') % p) + b (idx p') % p) % p:=by
            rw [𝕿 (p - b (idx p') % p) (b (idx p') % p) p, 𝓺 hb]
      _ = 0:=by rw [𝕅 hb.le,Nat.mod_self]
  exact 𝓎.mp ((hres.add hshift.symm).trans hzero)
theorem n7 {ι:Type*} [Fintype ι]
    {d b:ι → ℕ} (hd:∀ i,Squarefree (d i)) :
    jL d b ↔ qE d b :=
  ⟨oB,oC hd⟩
noncomputable def j6 {ι:Type*} [Fintype ι] (X:ℕ) (d b:ι → ℕ):Finset ℕ :=
  (𝒩 X (2 * X)).filter fun m=>∀ i,d i ∣ m + b i
theorem q7 {ι:Type*} [Fintype ι] (X:ℕ)
    (d b:ι → ℕ) {c:ℕ} (hc:c < bD d) (yD:∀ i,d i ∣ c + b i) :
    j6 X d b = dY X (bD d) c:=by
  classical
  ext m
  simp only [j6,dY,𝒞]
  rw [k7 d b yD,𝓍,𝓺 hc]
theorem nU {ι:Type*} [Fintype ι] (X:ℕ)
    {d b:ι → ℕ} (hd:∀ i,0 < d i) (h:¬ jL d b) :
    j6 X d b = ∅:=by
  classical
  apply 𝕢.mpr
  intro m hm
  exact h (zH hd (𝒞.mp hm).2)
theorem Nd {ι:Type*} [Fintype ι] (X:ℕ)
    {d b:ι → ℕ} (hd:∀ i,0 < d i) (h:jL d b) :
    |((j6 X d b).card:ℝ) - (X:ℝ) / (bD d:ℝ)| ≤ 2:=by
  obtain ⟨c,hc,yD⟩:=h
  rw [q7 X d b hc yD]
  exact vV X (kS hd) hc
theorem qo {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,Squarefree (d i)):Squarefree (bD d):=by
  have hq:0 < bD d:=kS fun i=>𝓰 (hd i).ne_zero
  apply Squarefree.squarefree_of_dvd (y:=primorial (bD d))
  · apply ē
    intro i _
    apply r5 (hd i)
    intro p hp hpi
    apply hp.dvd_primorial_iff.mpr
    exact 𝕎 hq (hpi.trans (𝔢 (𝒥 i)))
  · exact squarefree_primorial _
theorem DQ {m c a q:ℕ} (hq:0 < q)
    (hmc:𝓍 q m c) (hcop:¬ 𝓦 (c + a) q) (hlt:q < m + a) :
    ¬ 𝒯 (m + a):=by
  intro hp
  have hnq:𝓦 (m + a) q:=hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hq hlt)
  apply hcop
  rw [Nat.coprime_iff_gcd_eq_one,← (hmc.add_right a).gcd_eq]
  exact hnq.gcd_eq_one
noncomputable def kA {ι:Type*} [Fintype ι] (d b:ι → ℕ):ℝ:=by
  classical
  exact if jL d b then (bD d:ℝ)⁻¹ else 0
theorem JG {ι:Type*} [Fintype ι] (X:ℕ)
    {d b:ι → ℕ} (hd:∀ i,0 < d i) :
    |((j6 X d b).card:ℝ) - (X:ℝ) * kA d b| ≤ 2:=by
  classical
  by_cases h:jL d b
  · simpa [kA,h,div_eq_mul_inv] using Nd X hd h
  · simp [kA,h,nU X hd h]
theorem Iv {ι:Type*} [Fintype ι]
    (X:ℕ) (s:Finset (ι → ℕ)) (A:(ι → ℕ) → ℝ) (b:ι → ℕ) :
    (∑ m ∈ 𝒩 X (2 * X),∑ d ∈ s,if ∀ i,d i ∣ m + b i then A d else 0) =
      ∑ d ∈ s,A d * ((j6 X d b).card:ℝ):=by
  classical
  rw [𝓏]
  apply 𝒡 rfl
  intro d _
  rw [← 𝒺]
  simp only [j6,𝓂,nsmul_eq_mul,mul_comm]
theorem KO {ι:Type*} [Fintype ι]
    {X:ℕ} (hX:0 < X) (s:Finset (ι → ℕ)) (A:(ι → ℕ) → ℝ)
    (b:ι → ℕ) (hs:∀ d ∈ s,∀ i,0 < d i) :
    |average X (fun m=>∑ d ∈ s,if ∀ i,d i ∣ m + b i then A d else 0) -
        ∑ d ∈ s,A d * kA d b| ≤
      2 / (X:ℝ) * ∑ d ∈ s,|A d|:=by
  classical
  have hXR:(0:ℝ) < X:=by exact_mod_cast hX
  have hexp:average X (fun m=>∑ d ∈ s,if ∀ i,d i ∣ m + b i then A d else 0) -
      ∑ d ∈ s,A d * kA d b =
      (X:ℝ)⁻¹ * ∑ d ∈ s,A d * (((j6 X d b).card:ℝ) -
        (X:ℝ) * kA d b):=by
    unfold average
    rw [Iv]
    simp only [𝓊,𝒦,← 𝓈]
    apply 𝒡 rfl
    intro d _
    field_simp [hXR.ne']
  rw [hexp,abs_mul,abs_of_pos (inv_pos.mpr hXR)]
  have he:|∑ d ∈ s,A d * (((j6 X d b).card:ℝ) -
        (X:ℝ) * kA d b)| ≤ 2 * ∑ d ∈ s,|A d|:=by
    apply (𝕄 _ _).trans
    rw [𝒦]
    apply 𝒨
    intro d hd
    rw [abs_mul,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (JG X (hs d hd)) (abs_nonneg _)
  calc
    _ ≤ (X:ℝ)⁻¹ * (2 * ∑ d ∈ s,|A d|):=mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hXR.le)
    _ = _:=by ring
def g4 (n Y:ℕ):Finset (Fin n → ℕ) :=
  (𝓥 (fun _:Fin n=>𝒶 1 Y)).filter fun d=>∏ i,d i ≤ Y
theorem AG (n Y:ℕ) :
    ((g4 (n + 1) Y).card:ℝ) ≤
      (Y:ℝ) * (harmonic Y:ℝ) ^ n:=by
  classical
  let B:=𝓥 (fun _:Fin n=>𝒶 1 Y)
  let A:(Fin n → ℕ) → Finset (Fin (n + 1) → ℕ) :=
    fun e=>(𝒶 1 (Y / ∏ i,e i)).image fun v=>Fin.cons v e
  have hsubset:g4 (n + 1) Y ⊆ B.biUnion A:=by
    intro d hd
    obtain ⟨KQ,hprod⟩:=𝒞.mp hd
    have WE:Fin.tail d ∈ B:=𝒰.mpr
      fun i=>(𝒰.mp KQ) i.succ
    have Ao:∀ i,0 < d i:=fun i=>(𝓇.mp
      (𝒰.mp KQ i)).1
    have WH:0 < ∏ i:Fin n,Fin.tail d i:=𝔔 fun i _=>Ao i.succ
    refine 𝔙.mpr ⟨Fin.tail d,WE,?_⟩
    apply 𝒱.mpr
    refine ⟨d 0,𝓇.mpr ⟨Ao 0,?_⟩,Fin.cons_self_tail d⟩
    apply (Nat.le_div_iff_mul_le WH).mpr
    simpa only [Fin.prod_univ_succ,Fin.tail] using hprod
  have hcard:(g4 (n + 1) Y).card ≤
      ∑ e ∈ B,Y / ∏ i,e i:=by
    calc
      _ ≤ (B.biUnion A).card:=𝓳 hsubset
      _ ≤ ∑ e ∈ B,(A e).card:=𝖈
      _ ≤ ∑ e ∈ B,(𝒶 1 (Y / ∏ i,e i)).card := 𝒨 fun _ _=>𝖕
      _ = _:=by simp only [𝖗,𝕬]
  calc
    ((g4 (n + 1) Y).card:ℝ) ≤
        ∑ e ∈ B,((Y / ∏ i,e i:ℕ):ℝ):=by exact_mod_cast hcard
    _ ≤ ∑ e ∈ B,(Y:ℝ) / ((∏ i,e i:ℕ):ℝ) := 𝒨 fun _ _=>Nat.cast_div_le
    _ = (Y:ℝ) * ∑ e ∈ B,∏ i,(e i:ℝ)⁻¹:=by
      simp only [div_eq_mul_inv,𝔚,𝕍,𝒦]
    _ = (Y:ℝ) * (harmonic Y:ℝ) ^ n:=by
      congr 1
      dsimp only [B]
      rw [Finset.sum_prod_piFinset _ (fun (_:Fin n) (a:ℕ)=>(a:ℝ)⁻¹)]
      simp only [𝔣,𝓁,𝓆]
      congr 1
      simp only [harmonic_eq_sum_Icc,𝕀,𝕁,𝔒]
theorem vW (n Y:ℕ) :
    ((g4 (n + 1) Y).card:ℝ) ≤
      (Y:ℝ) * (1 + 𝒜 (Y:ℝ)) ^ n:=by
  apply (AG n Y).trans
  apply mul_le_mul_of_nonneg_left _ (𝒲 Y)
  apply pow_le_pow_left₀ (by
    simp only [harmonic_eq_sum_Icc,𝕀,𝕁,𝔒]
    exact 𝒽 fun _ _=>inv_nonneg.mpr (𝒲 _))
  exact harmonic_le_one_add_log Y
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
theorem qQ {n X:ℕ} (hX:2 ≤ X)
    {F:(Fin n → ℝ) → ℝ} {rho:ℝ} (cD:eo F rho)
    (m:ℕ) (hm:0 < m) (b:Fin n → ℕ) :
    aO X F m b =
      ∑ d ∈ g4 n ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊,
        if ∀ i,d i ∣ m + b i then aV X F d else 0:=by
  classical
  rw [Ob hX cD m hm b,← 𝒺]
  symm
  apply 𝔉
  · intro d hd
    simp only [𝒞] at hd ⊢
    exact ⟨(𝒞.mp hd.1).1,hd.2⟩
  · intro d hd Uq
    by_contra hne
    simp only [𝒞] at hd
    obtain ⟨KQ,hdiv⟩:=hd
    have Ao:∀ i,0 < d i:=fun i =>
      (𝓇.mp (𝒰.mp KQ i)).1
    have hF:=(gY.mp hne).2
    have hp:∏ i,d i ≤ ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊ :=
      (𝔮 (𝓑 _).le).mpr (q5 hX cD Ao hF)
    exact Uq (𝒞.mpr ⟨𝒞.mpr ⟨KQ,hp⟩,hdiv⟩)
noncomputable def kT {n:ℕ} (X:ℕ) (F:(Fin n → ℝ) → ℝ)
    (rho:ℝ) (b:Fin n → ℕ):ℝ :=
  ∑ d ∈ g4 n ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊,
    aV X F d * kA d b
theorem JH {n X:ℕ} (hX:2 ≤ X)
    {F:(Fin (n + 1) → ℝ) → ℝ} {rho M:ℝ} (cD:eo F rho)
    (hM:0 ≤ M) (hbound:∀ v,(∀ i,0 ≤ v i) → |F v| ≤ M)
    (b:Fin (n + 1) → ℕ) :
    |average X (fun m=>aO X F m b) - kT X F rho b| ≤
      2 * M / (X:ℝ) * ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊ *
       (1 + 𝒜 (⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊:ℝ)) ^ n:=by
  classical
  let Y:ℕ:=⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊
  let s:=g4 (n + 1) Y
  have hs:∀ d ∈ s,∀ i,0 < d i:=by
    intro d hd i
    exact (𝓇.mp (𝒰.mp (𝒞.mp hd).1 i)).1
  have heq:average X (fun m=>aO X F m b) =
      average X (fun m=>∑ d ∈ s,if ∀ i,d i ∣ m + b i then aV X F d else 0):=by
    unfold average
    congr 1
    apply 𝒡 rfl
    intro m hm
    exact qQ hX cD m
      (lt_trans (by omega:0 < X) (𝒪.mp hm).1) b
  rw [heq]
  have he:=KO (by omega:0 < X) s (aV X F) b hs
  have he':|average X (fun m=>∑ d ∈ s,if ∀ i,d i ∣ m + b i then aV X F d else 0) -
      kT X F rho b| ≤ 2 / (X:ℝ) * ∑ d ∈ s,|aV X F d|:=by
    convert he using 1
    congr 2
    unfold average
    congr 1
    apply 𝒡 rfl
    intro m _
    apply 𝒡 rfl
    intro d _
    split_ifs <;> rfl
  apply he'.trans
  have habs:∑ d ∈ s,|aV X F d| ≤ (s.card:ℝ) * M:=by
    calc
      _ ≤ ∑ _d ∈ s,M:=𝒨 fun d hd =>
        (uO X F d).trans (hbound _ (kP hX (hs d hd)))
      _ = _:=by simp
  have hcard:=vW n Y
  have hXR:(0:ℝ) < X:=by exact_mod_cast (by omega:0 < X)
  calc
    2 / (X:ℝ) * ∑ d ∈ s,|aV X F d| ≤
        2 / (X:ℝ) * ((s.card:ℝ) * M) :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    _ ≤ 2 / (X:ℝ) * (((Y:ℝ) * (1 + 𝒜 (Y:ℝ)) ^ n) * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hM) (by positivity)
    _ = _:=by ring
theorem vE {n X:ℕ} (hX:2 ≤ X)
    (hlog:1 ≤ 𝒜 (X:ℝ)) {F:(Fin (n + 1) → ℝ) → ℝ} {rho M:ℝ}
    (i7:0 ≤ rho) (cD:eo F rho) (hM:0 ≤ M)
    (hbound:∀ v,(∀ i,0 ≤ v i) → |F v| ≤ M) (b:Fin (n + 1) → ℕ) :
    |average X (fun m=>aO X F m b) - kT X F rho b| ≤
      (2 * M * (1 + rho) ^ n) * (𝒜 (X:ℝ)) ^ n * 𝒤 (-(1 - rho) * 𝒜 (X:ℝ)):=by
  let L:=𝒜 (X:ℝ)
  let Y:ℕ:=⌊𝒤 (rho * L)⌋₊
  have hL:0 ≤ L:=le_trans (by norm_num) hlog
  have hY:1 ≤ Y:=(𝔮 (𝓑 _).le).mpr
    (by simpa using Real.one_le_exp_iff.mpr (mul_nonneg i7 hL))
  have XF:(0:ℝ) < Y:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hY)
  have hfloor:(Y:ℝ) ≤ 𝒤 (rho * L):=𝔨 (𝓑 _).le
  have Yn:𝒜 (Y:ℝ) ≤ rho * L:=by
    simpa only [𝖏] using 𝓋 XF hfloor
  have XG:0 ≤ 𝒜 (Y:ℝ):=𝒬 (by exact_mod_cast hY)
  have W8:1 + 𝒜 (Y:ℝ) ≤ (1 + rho) * L:=by nlinarith
  have hXR:(0:ℝ) < X:=by exact_mod_cast (by omega:0 < X)
  apply (JH hX cD hM hbound b).trans
  calc
    2 * M / (X:ℝ) * (Y:ℝ) * (1 + 𝒜 (Y:ℝ)) ^ n ≤
        2 * M / (X:ℝ) * 𝒤 (rho * L) * ((1 + rho) * L) ^ n:=by
      gcongr
    _ = (2 * M * (1 + rho) ^ n) * L ^ n * 𝒤 (-(1 - rho) * L):=by
      rw [show -(1 - rho) * L = rho * L - L by ring,Real.exp_sub,𝔶 hXR]
      rw [mul_pow]
      ring
def nP (n Y q:ℕ):Finset (Fin n → ℕ) :=
  (𝓥 (fun _:Fin n=>𝒶 1 Y)).filter
    fun d=>(∀ i,Squarefree (d i)) ∧ bD d = q
theorem FH {q:ℕ} (hq:Squarefree q) :
    q.divisors.card = 2 ^ q.primeFactors.card:=by
  rw [Nat.card_divisors hq.ne_zero]
  calc
    _ = ∏ _p ∈ q.primeFactors,(2:ℕ):=by
      apply 𝓄 rfl
      intro p hp
      have h:=𝓧.mp hp
      rw [Nat.factorization_eq_one_of_squarefree hq h.1 h.2.1]
    _ = _:=by simp
theorem Cv (n Y q:ℕ) (hq:0 < q) :
    (nP n Y q).card ≤ (q.divisors.card) ^ n:=by
  classical
  calc
    _ ≤ (𝓥 (fun _:Fin n=>q.divisors)).card:=by
      apply 𝓳
      intro d hd
      have hd':=(𝒞.mp hd).2
      apply 𝒰.mpr
      intro i
      apply 𝓯.mpr
      exact ⟨hd'.2 ▸ 𝔢 (𝒥 i),hq.ne'⟩
    _ = _:=by simp
theorem yF (n Y q:ℕ) (hq:Squarefree q) :
    (nP n Y q).card ≤ (2 ^ n) ^ q.primeFactors.card:=by
  have h:=Cv n Y q (𝓰 hq.ne_zero)
  rw [FH hq,← pow_mul,𝔑,pow_mul] at h
  exact h
def jY {ι:Type*} [Fintype ι] (d b:ι → ℕ) (a:ℕ):Prop :=
  ∃ c < bD d,(∀ i,d i ∣ c + b i) ∧ 𝓦 (c + a) (bD d)
noncomputable def f9 {ι:Type*} [Fintype ι] (d b:ι → ℕ) (a:ℕ):ℝ:=by
  classical
  exact if jY d b a then ((bD d).totient:ℝ)⁻¹ else 0
noncomputable def gQ (X H q:ℕ):NNReal :=
  ((𝓴 (H + 1)) ×ˢ (𝓴 q)).sup fun ac =>
    if 𝓦 (ac.2 + ac.1) q then
      𝕗 (|(∑ m ∈ dY X q ac.2,theta (m + ac.1)) - (X:ℝ) / q.totient|)
        (abs_nonneg _) else 0
theorem Qo {X H q a c:ℕ} (ha:a ≤ H) (hc:c < q)
    (hcop:𝓦 (c + a) q) :
    |(∑ m ∈ dY X q c,theta (m + a)) - (X:ℝ) / q.totient| ≤
      (gQ X H q:ℝ):=by
  have hm:(a,c) ∈ (𝓴 (H + 1)) ×ˢ (𝓴 q):=by simp; omega
  have h:=𝔪 (f:=fun ac:ℕ × ℕ =>
    if 𝓦 (ac.2 + ac.1) q then
      𝕗 (|(∑ m ∈ dY X q ac.2,theta (m + ac.1)) -
        (X:ℝ) / q.totient|) (abs_nonneg _) else 0) hm
  have hr:=ă.mpr h
  simpa only [Prod.fst,Prod.snd,if_pos hcop,ġ,gQ] using hr
theorem oT {ι:Type*} [Fintype ι]
    {d b:ι → ℕ} {a c:ℕ} (hc:c < bD d)
    (yD:∀ i,d i ∣ c + b i) :
    jY d b a ↔ 𝓦 (c + a) (bD d):=by
  constructor
  · rintro ⟨c',hc',WI,WJ⟩
    have hmod:=(k7 d b yD c').mp WI
    change c' % bD d = c % bD d at hmod
    rw [𝓺 hc',𝓺 hc] at hmod
    simpa [hmod] using WJ
  · intro hcop
    exact ⟨c,hc,yD,hcop⟩
theorem uW {ι:Type*} [Fintype ι]
    {d b:ι → ℕ} {a:ℕ} (h:jY d b a):jL d b:=by
  obtain ⟨c,hc,hs,_⟩:=h
  exact ⟨c,hc,hs⟩
theorem JI {ι:Type*} [Fintype ι]
    {X H a:ℕ} {d b:ι → ℕ} (hd:∀ i,0 < d i)
    (hmod:bD d ≤ X) (ha:a ≤ H) :
    |(∑ m ∈ j6 X d b,theta (m + a)) - (X:ℝ) * f9 d b a| ≤
      (gQ X H (bD d):ℝ):=by
  classical
  by_cases h:jL d b
  · obtain ⟨c,hc,yD⟩:=h
    by_cases hcop:𝓦 (c + a) (bD d)
    · rw [q7 X d b hc yD,f9,
        if_pos ((oT hc yD).mpr hcop)]
      simpa only [div_eq_mul_inv] using Qo (X:=X) ha hc hcop
    · have hr:¬ jY d b a :=
        fun hr=>hcop ((oT hc yD).mp hr)
      have hz:∑ m ∈ j6 X d b,theta (m + a) = 0:=by
        apply 𝔘
        intro m hm
        obtain ⟨hmX,Ur⟩:=𝒞.mp hm
        have YB:=(𝒪.mp hmX).1
        have hn:=DQ (kS hd)
          ((k7 d b yD m).mp Ur) hcop (by omega)
        simp [theta,hn]
      simp only [hz,f9,if_neg hr,mul_zero,sub_zero,abs_zero]
      exact 𝔈 _
  · rw [nU X hd h]
    have hr:¬ jY d b a:=fun hr=>h (uW hr)
    simp only [Finset.sum_empty,f9,if_neg hr,mul_zero,sub_zero,abs_zero]
    exact 𝔈 _
def Bn {ι:Type*} [Fintype ι] (d b:ι → ℕ) (a:ℕ):Prop :=
  qE d b ∧ ∀ p,𝒯 p → p ∣ bD d →
    ∀ i,p ∣ d i → ¬ 𝓍 p (b i) a
theorem pW {ι:Type*} [Fintype ι]
    {d b:ι → ℕ} {a:ℕ} (hd:∀ i,Squarefree (d i)) :
    jY d b a ↔ Bn d b a:=by
  constructor
  · intro h
    refine ⟨oB (uW h),?_⟩
    obtain ⟨c,_,yD,hcop⟩:=h
    intro p hp hpq i hpi hba
    have hcb:𝓍 p (c + b i) 0:=𝓎.mpr (hpi.trans (yD i))
    have hca:p ∣ c + a:=𝓎.mp ((hba.add_left c).symm.trans hcb)
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hca hpq) hcop
  · rintro ⟨hlocal,WK⟩
    obtain ⟨c,hc,yD⟩:=oC hd hlocal
    refine ⟨c,hc,yD,?_⟩
    by_contra hcop
    obtain ⟨p,hp,Xn,hpq⟩:=𝒯.not_coprime_iff_dvd.mp hcop
    obtain ⟨i,_,hpi⟩:=(hp.prime.dvd_finsetProd_iff d).mp
      (hpq.trans (q6 d))
    apply WK p hp hpq i hpi
    have hcb:𝓍 p (c + b i) 0:=𝓎.mpr (hpi.trans (yD i))
    have hca:𝓍 p (c + a) 0:=𝓎.mpr Xn
    exact 𝕺 (𝕸 c) (hcb.trans hca.symm)
theorem Iw {ι:Type*} [Fintype ι]
    (X a:ℕ) (s:Finset (ι → ℕ)) (A:(ι → ℕ) → ℝ) (b:ι → ℕ) :
    (∑ m ∈ 𝒩 X (2 * X),
      (∑ d ∈ s,if ∀ i,d i ∣ m + b i then A d else 0) * theta (m + a)) =
      ∑ d ∈ s,A d * ∑ m ∈ j6 X d b,theta (m + a):=by
  classical
  simp only [𝓛,ite_mul,zero_mul]
  rw [𝓏]
  apply 𝒡 rfl
  intro d _
  rw [← 𝒺,← 𝒦]
  rfl
theorem BW {ι:Type*} [Fintype ι]
    {X H a:ℕ} (hX:0 < X) (ha:a ≤ H)
    (s:Finset (ι → ℕ)) (A:(ι → ℕ) → ℝ) (b:ι → ℕ)
    (hs:∀ d ∈ s,(∀ i,0 < d i) ∧ bD d ≤ X) :
    |average X (fun m =>
        (∑ d ∈ s,if ∀ i,d i ∣ m + b i then A d else 0) * theta (m + a)) -
      ∑ d ∈ s,A d * f9 d b a| ≤
      (X:ℝ)⁻¹ * ∑ d ∈ s,|A d| * (gQ X H (bD d):ℝ):=by
  classical
  have hXR:(0:ℝ) < X:=by exact_mod_cast hX
  have hexp:average X (fun m =>
      (∑ d ∈ s,if ∀ i,d i ∣ m + b i then A d else 0) * theta (m + a)) -
        ∑ d ∈ s,A d * f9 d b a =
      (X:ℝ)⁻¹ * ∑ d ∈ s,A d * ((∑ m ∈ j6 X d b,theta (m + a)) -
        (X:ℝ) * f9 d b a):=by
    unfold average
    rw [Iw]
    let T:(ι → ℕ) → ℝ:=fun d=>∑ m ∈ j6 X d b,theta (m + a)
    change (∑ d ∈ s,A d * T d) / X - (∑ d ∈ s,A d * f9 d b a) =
      (X:ℝ)⁻¹ * ∑ d ∈ s,A d * (T d - (X:ℝ) * f9 d b a)
    rw [𝓊,𝒦,← 𝓈]
    apply 𝒡 rfl
    intro d _
    field_simp [hXR.ne']
  rw [hexp,abs_mul,abs_of_pos (inv_pos.mpr hXR)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hXR.le)
  apply (𝕄 _ _).trans
  apply 𝒨
  intro d hd
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (JI (hs d hd).1 (hs d hd).2 ha)
    (abs_nonneg _)
theorem yI (n Y:ℕ) (s:Finset (Fin n → ℕ))
    (E:ℕ → ℝ) (hE:∀ q,0 ≤ E q)
    (KQ:∀ d ∈ s,∀ i,d i ∈ 𝒶 1 Y)
    (hsq:∀ d ∈ s,∀ i,Squarefree (d i))
    (hmod:∀ d ∈ s,bD d ≤ Y) :
    (∑ d ∈ s,E (bD d)) ≤
      ∑ q ∈ 𝒶 1 Y,if Squarefree q then
        (((2 ^ n) ^ q.primeFactors.card:ℕ):ℝ) * E q else 0:=by
  classical
  have hmap:∀ d ∈ s,bD d ∈ 𝒶 1 Y:=by
    intro d hd
    exact 𝓇.mpr ⟨kS
      (fun i=>(𝓇.mp (KQ d hd i)).1),hmod d hd⟩
  rw [← 𝕯 hmap]
  apply 𝒨
  intro q YC
  let T:=s.filter fun d=>bD d = q
  have hT:T ⊆ nP n Y q:=by
    intro d hd
    obtain ⟨hds,hdq⟩:=𝒞.mp hd
    simp only [nP,𝒞,𝒰]
    exact ⟨KQ d hds,hsq d hds,hdq⟩
  have heq:(∑ d ∈ T,E (bD d)) = (T.card:ℝ) * E q:=by
    calc
      _ = ∑ _d ∈ T,E q:=𝒡 rfl fun d hd=>by
        rw [(𝒞.mp hd).2]
      _ = _:=by simp
  change (∑ d ∈ T,E (bD d)) ≤ _
  rw [heq]
  by_cases hq:Squarefree q
  · rw [if_pos hq]
    have hcard:=(𝓳 hT).trans (yF n Y q hq)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hE q)
  · rw [if_neg hq]
    have hT0:T = ∅:=by
      apply 𝕢.mpr
      intro d hd
      obtain ⟨hds,hdq⟩:=𝒞.mp hd
      exact hq (hdq ▸ qo (hsq d hds))
    simp [hT0]
def qu (n Y:ℕ):Finset (Fin n → ℕ) :=
  (g4 n Y).filter fun d=>∀ i,Squarefree (d i)
theorem sO {n X:ℕ} (hX:2 ≤ X)
    {F:(Fin n → ℝ) → ℝ} {rho:ℝ} (cD:eo F rho)
    (m:ℕ) (hm:0 < m) (b:Fin n → ℕ) :
    aO X F m b =
      ∑ d ∈ qu n ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊,
        if ∀ i,d i ∣ m + b i then aV X F d else 0:=by
  classical
  rw [qQ hX cD m hm b]
  symm
  apply 𝔉 (𝕖 _ _)
  intro d hd hnot
  have hz:aV X F d = 0:=by
    by_contra hne
    exact hnot (𝒞.mpr ⟨hd,(gY.mp hne).1⟩)
  simp only [hz,ite_self]
noncomputable def lU {n:ℕ} (X:ℕ)
    (F:(Fin n → ℝ) → ℝ) (rho:ℝ) (b:Fin n → ℕ) (a:ℕ):ℝ :=
  ∑ d ∈ qu n ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊,
    aV X F d * f9 d b a
theorem QW {X:ℕ} (hX:2 ≤ X) {rho:ℝ} (qG:rho ≤ 1) :
    ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊ ≤ X:=by
  have hXR:(0:ℝ) < X:=by exact_mod_cast (by omega:0 < X)
  apply Nat.floor_le_of_le
  calc
    𝒤 (rho * 𝒜 (X:ℝ)) ≤ 𝒤 (𝒜 (X:ℝ)):=by
      apply 𝓡.mpr
      nlinarith [b9 hX]
    _ = _:=𝔶 hXR
theorem LY {n X H a:ℕ} (hX:2 ≤ X) (ha:a ≤ H)
    {F:(Fin n → ℝ) → ℝ} {rho M:ℝ} (qG:rho ≤ 1)
    (cD:eo F rho) (hM:0 ≤ M)
    (hbound:∀ v,(∀ i,0 ≤ v i) → |F v| ≤ M) (b:Fin n → ℕ) :
    |average X (fun m=>aO X F m b * theta (m + a)) -
      lU X F rho b a| ≤
      M / (X:ℝ) * ∑ q ∈ 𝒶 1 ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊,
        if Squarefree q then (((2 ^ n) ^ q.primeFactors.card:ℕ):ℝ) *
          (gQ X H q:ℝ) else 0:=by
  classical
  let Y:ℕ:=⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊
  let s:=qu n Y
  have KQ:∀ d ∈ s,∀ i,d i ∈ 𝒶 1 Y:=by
    intro d hd i
    exact 𝒰.mp (𝒞.mp (𝒞.mp hd).1).1 i
  have hpos:∀ d ∈ s,∀ i,0 < d i:=fun d hd i=>(𝓇.mp (KQ d hd i)).1
  have hsq:∀ d ∈ s,∀ i,Squarefree (d i):=fun d hd=>(𝒞.mp hd).2
  have hmod:∀ d ∈ s,bD d ≤ Y:=by
    intro d hd
    exact (O1 (hpos d hd)).trans (𝒞.mp (𝒞.mp hd).1).2
  have hs:∀ d ∈ s,(∀ i,0 < d i) ∧ bD d ≤ X :=
    fun d hd=>⟨hpos d hd,(hmod d hd).trans (QW hX qG)⟩
  have he:=BW (by omega:0 < X) ha s (aV X F) b hs
  have hexp:average X (fun m=>aO X F m b * theta (m + a)) =
      average X (fun m=>(∑ d ∈ s,if ∀ i,d i ∣ m + b i then
        aV X F d else 0) * theta (m + a)):=by
    unfold average
    congr 1
    apply 𝒡 rfl
    intro m hm
    dsimp only
    rw [sO hX cD m (by
      have:=(𝒪.mp hm).1
      omega) b]
  rw [hexp]
  have he':|average X (fun m=>(∑ d ∈ s,if ∀ i,d i ∣ m + b i then
        aV X F d else 0) * theta (m + a)) - lU X F rho b a| ≤
      (X:ℝ)⁻¹ * ∑ d ∈ s,|aV X F d| *
        (gQ X H (bD d):ℝ):=by
    convert he using 1
    congr 2
    unfold average
    congr 1
    apply 𝒡 rfl
    intro m _
    dsimp only
    congr 1
    apply 𝒡 rfl
    intro d _
    split_ifs <;> rfl
  apply he'.trans
  have hcoeff:∑ d ∈ s,|aV X F d| *
      (gQ X H (bD d):ℝ) ≤
      M * ∑ d ∈ s,(gQ X H (bD d):ℝ):=by
    rw [𝒦]
    apply 𝒨
    intro d hd
    exact mul_le_mul_of_nonneg_right
      ((uO X F d).trans (hbound _ (kP hX (hpos d hd))))
      (𝔈 _)
  have V8:=yI n Y s
    (fun q=>(gQ X H q:ℝ)) (fun q=>𝔈 _) KQ hsq hmod
  calc
    (X:ℝ)⁻¹ * ∑ d ∈ s,|aV X F d| *
        (gQ X H (bD d):ℝ) ≤
      (X:ℝ)⁻¹ * (M * ∑ d ∈ s,(gQ X H (bD d):ℝ)) :=
        mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ ≤ (X:ℝ)⁻¹ * (M * ∑ q ∈ 𝒶 1 Y,if Squarefree q then
        (((2 ^ n) ^ q.primeFactors.card:ℕ):ℝ) * (gQ X H q:ℝ) else 0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left V8 hM) (by positivity)
    _ = _:=by ring
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def qB {j:ℕ} (t:Fin j → ℝ):ℝ:=∑ i,t i
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def alpha (lambda:ℝ) (j:ℕ):ℝ:=lambda^j / j.factorial
noncomputable def f8 {j:ℕ} (f:(Fin (j+1) → ℝ) → ℝ)
    (t:Fin j → ℝ):ℝ:=∫ u:ℝ,f (Fin.snoc t u)
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def fG {j:ℕ} (f:(Fin j → ℝ) → ℝ):ℝ:=∫ t,f t^2
noncomputable def lZ (lambda:ℝ) (k:ℕ)
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ):ℝ :=
  ∑ j ∈ 𝓴 (k+1),alpha lambda j * fG (f j)
noncomputable def Oc (lambda:ℝ) (k:ℕ)
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ):ℝ :=
  lambda * ∑ j ∈ 𝓴 (k+1),alpha lambda j *
    fG (fun t=>f j t + f8 (f (j+1)) t)
@[simp] theorem Wz (j:ℕ):fG (0:(Fin j → ℝ) → ℝ) = 0:=by
  simp [fG]
@[simp] theorem Ue (j:ℕ) :
    f8 (0:(Fin (j+1) → ℝ) → ℝ) = 0:=by
  funext t
  simp [f8]
def g3 {j:ℕ} (f:(Fin j → ℝ) → ℝ):Prop :=
  ∀ (e:Equiv.Perm (Fin j)) (t:Fin j → ℝ),f (t ∘ e) = f t
def aP (j:ℕ) (tau:ℝ):Set (Fin j → ℝ) :=
  {t | (∀ i,0 < t i) ∧ qB t < tau}
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
theorem vX {j:ℕ} {f:(Fin (j+1) → ℝ) → ℝ}
    (hf:ŀ f ⊆ {t | ∀ i,0 < t i}) (t:Fin j → ℝ) :
    f8 f t = ∫ u in Ici (0:ℝ),f (Fin.snoc t u):=by
  unfold f8
  rw [← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards [] with u
  by_cases hu:u ∈ Ici (0:ℝ)
  · rw [𝓔 hu]
  · rw [𝓌 hu]
    by_contra hn
    apply hu
    change 0 ≤ u
    simpa only [Fin.snoc_last] using (hf hn (Fin.last j)).le
def dN (tau:ℝ) (k:ℕ) (f:(j:ℕ) → (Fin j → ℝ) → ℝ):Prop :=
  0 < k ∧
  (∀ j,j ≤ k → ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
    tsupport (f j) ⊆ aP j tau ∧ g3 (f j)) ∧
  (∀ j,k < j → f j = 0)
def gT (k n:ℕ):ℕ:=(ĕ ^ k) n
theorem LZ (k:ℕ):gT k 1 = 1:=by
  exact (𝔴.pow).1
theorem vY (k n:ℕ) :
    gT (k+1) n = ∑ d ∈ n.divisors,gT k d:=by
  simp only [gT,pow_succ,Ę]
theorem JK (k:ℕ) {p:ℕ} (hp:𝒯 p) :
    gT k p = k:=by
  induction k with
  | zero=>simp [gT,hp.ne_one]
  | succ k ih =>
    rw [vY,hp.divisors]
    simp [hp.ne_one.symm,LZ,ih,Nat.add_comm]
theorem Cw (k:ℕ) {q:ℕ} (hq:Squarefree q) :
    gT k q = k ^ q.primeFactors.card:=by
  rw [gT,← 𝕰
    (𝔴.pow) hq]
  calc
    _ = ∏ p ∈ q.primeFactors,k:=𝓄 rfl fun p hp =>
      JK k (𝓲 hp)
    _ = _:=by simp
theorem JL (f:ℕ → ℝ) (hf:∀ n,0 ≤ f n) (Q:ℕ) :
    (∑ q ∈ 𝒶 1 Q,(∑ d ∈ q.divisors,f d) / (q:ℝ)) ≤
      (∑ d ∈ 𝒶 1 Q,f d / (d:ℝ)) * (harmonic Q:ℝ):=by
  classical
  let s:=(𝒶 1 Q).sigma fun q=>q.divisors
  let t:=(𝒶 1 Q) ×ˢ (𝒶 1 Q)
  let e:(a:ℕ) × ℕ → ℕ × ℕ:=fun x=>(x.2,x.1/x.2)
  have V9:∀ x ∈ s,e x ∈ t:=by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq,hd⟩:=𝕳.mp hx
    obtain ⟨hq1,Vm⟩:=𝓇.mp hq
    obtain ⟨hdq,hq0⟩:=𝓯.mp hd
    have hd0:0 < d:=Nat.pos_of_dvd_of_pos hdq hq1
    have Wa:d ≤ q:=𝕎 hq1 hdq
    have VO:0 < q/d:=Nat.div_pos Wa hd0
    exact 𝓹.mpr ⟨𝓇.mpr ⟨hd0,Wa.trans Vm⟩,
      𝓇.mpr ⟨VO,(ģ q d).trans Vm⟩⟩
  have Wb:ğ e s:=by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩:=𝕳.mp hx
    obtain ⟨hq',hd'⟩:=𝕳.mp hy
    have hed:d = d':=congrArg Prod.fst he
    have heq:q/d = q'/d':=congrArg Prod.snd he
    have hdq:d ∣ q:=(𝓯.mp hd).1
    have Xo:d' ∣ q':=(𝓯.mp hd').1
    have hqq:q = q':=by
      rw [← Ĉ hdq,← Ĉ Xo,heq,hed]
    subst d'
    subst q'
    rfl
  have hsum:(∑ q ∈ 𝒶 1 Q,(∑ d ∈ q.divisors,f d) / (q:ℝ)) =
      ∑ x ∈ s,f (e x).1 / (e x).1 / (e x).2:=by
    dsimp only [s]
    rw [Finset.sum_sigma]
    apply 𝒡 rfl
    intro q hq
    rw [𝓊]
    apply 𝒡 rfl
    intro d hd
    have hdq:=(𝓯.mp hd).1
    dsimp only [e]
    rw [div_div,← 𝔃,Nat.mul_div_cancel' hdq]
  rw [hsum]
  calc
    _ = ∑ x ∈ s.image e,f x.1 / (x.1:ℝ) / (x.2:ℝ):=by
      rw [𝕌 Wb]
    _ ≤ ∑ x ∈ t,f x.1 / (x.1:ℝ) / (x.2:ℝ) := 𝒼 (Finset.image_subset_iff.mpr V9)
        (fun x _ _=>div_nonneg (div_nonneg (hf _) (𝒲 _)) (𝒲 _))
    _ = _:=by
      simp only [t,Finset.sum_product,div_eq_mul_inv,𝓛,𝒦,
        harmonic_eq_sum_Icc,𝕀,𝕁,𝔒]
      rw [𝓏]
theorem vF (k Q:ℕ) :
    (∑ q ∈ 𝒶 1 Q,(gT k q:ℝ) / (q:ℝ)) ≤
      (harmonic Q:ℝ) ^ k:=by
  induction k with
  | zero =>
    by_cases hQ:Q = 0
    · subst Q; simp
    · have hQ1:1 ≤ Q:=Nat.one_le_iff_ne_zero.mpr hQ
      simp [gT,ė,ite_div,hQ1]
  | succ k ih =>
    have h:=JL (fun n=>(gT k n:ℝ))
      (fun n=>𝒲 _) Q
    simp only [vY,Nat.cast_sum] at ⊢
    apply h.trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ih (by
      simp only [harmonic_eq_sum_Icc,𝕀,𝕁,𝔒]
      exact 𝒽 fun _ _=>inv_nonneg.mpr (𝒲 _))
theorem oD (T Q:ℕ) :
    (∑ q ∈ 𝒶 1 Q,if Squarefree q then (T:ℝ)^q.primeFactors.card / q else 0) ≤
      (harmonic Q:ℝ)^T:=by
  classical
  apply (𝒨 (g:=fun q=>(gT T q:ℝ)/(q:ℝ)) ?_).trans
    (vF T Q)
  intro q _
  split_ifs with hq
  · rw [Cw T hq,𝕶]
  · positivity
theorem KR {q:ℕ} (hq:Squarefree q) :
    q ≤ 2 ^ q.primeFactors.card * q.totient:=by
  rw [𝕧,𝓠 hq, İ (𝓰 hq.ne_zero),one_mul]
  calc
    q = ∏ p ∈ q.primeFactors,p:=(𝓠 hq).symm
    _ ≤ ∏ p ∈ q.primeFactors,2 * (p-1):=by
      apply 𝕕
      intro p hp
      have:=(𝓲 hp).two_le
      omega
    _ = _:=by rw [𝓒,𝔣]
theorem FU (K Q:ℕ) (E:ℕ → ℝ) (hE:∀ q,0 ≤ E q)
    {X L:ℝ} (hX:0 ≤ X) (hL:0 ≤ L)
    (hb:∀ q ∈ 𝒶 1 Q,Squarefree q →
      E q ≤ X/(q:ℝ) * (L + 2^q.primeFactors.card)) :
    (∑ q ∈ 𝒶 1 Q,if Squarefree q then (K:ℝ)^q.primeFactors.card * E q else 0)^2 ≤
      (∑ q ∈ 𝒶 1 Q,E q) * X *
        (L * (harmonic Q:ℝ)^(K^2) + (harmonic Q:ℝ)^(2*K^2)):=by
  classical
  let s:=𝒶 1 Q
  let w:ℕ → ℝ:=fun q=>if Squarefree q then (K:ℝ)^q.primeFactors.card else 0
  have hcs:=𝕴 s (fun q=>𝓓 (E q))
    (fun q=>w q * 𝓓 (E q))
  have heq1:∀ q,𝓓 (E q) * (w q * 𝓓 (E q)) = w q * E q:=by
    intro q
    calc
      _ = w q * (𝓓 (E q))^2:=by ring
      _ = _:=by rw [𝕲 (hE q)]
  simp only [heq1,mul_pow,𝕲 (hE _)] at hcs
  have EH:(∑ q ∈ s,w q ^ 2 * E q) ≤
      X * (L * (harmonic Q:ℝ)^(K^2) + (harmonic Q:ℝ)^(2*K^2)):=by
    have hterm:∀ q ∈ s,w q^2 * E q ≤
        X * (L * (if Squarefree q then ((K^2:ℕ):ℝ)^q.primeFactors.card / q else 0) +
          (if Squarefree q then ((2*K^2:ℕ):ℝ)^q.primeFactors.card / q else 0)):=by
      intro q hq
      have S8:(0:ℝ) < q:=by exact_mod_cast (𝓇.mp hq).1
      by_cases hsq:Squarefree q
      · simp only [w,if_pos hsq]
        calc
          _ ≤ ((K:ℝ)^q.primeFactors.card)^2 * (X/(q:ℝ) * (L+2^q.primeFactors.card)) :=
            mul_le_mul_of_nonneg_left (hb q hq hsq) (sq_nonneg _)
          _ = _:=by
            rw [𝔃,𝖄,𝕶,mul_pow,← pow_mul,𝔑,
              pow_mul]
            ring
      · simp [w,hsq]
    calc
      _ ≤ ∑ q ∈ s,X * (L *
          (if Squarefree q then ((K^2:ℕ):ℝ)^q.primeFactors.card / q else 0) +
          (if Squarefree q then ((2*K^2:ℕ):ℝ)^q.primeFactors.card / q else 0)) := 𝒨 hterm
      _ = X * (L * (∑ q ∈ s,if Squarefree q then ((K^2:ℕ):ℝ)^q.primeFactors.card/q else 0) +
          ∑ q ∈ s,if Squarefree q then ((2*K^2:ℕ):ℝ)^q.primeFactors.card/q else 0):=by
        simp only [𝒦,𝒻,mul_add]
      _ ≤ _:=mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (oD (K^2) Q) hL)
          (oD (2*K^2) Q)) hX
  have WL:0 ≤ ∑ q ∈ s,E q:=𝒽 fun q _=>hE q
  have h:=hcs.trans (mul_le_mul_of_nonneg_left EH WL)
  simp only [w,ite_mul,zero_mul] at h
  simpa only [mul_assoc] using h
theorem KV {X H q a c:ℕ} (hX:1 ≤ X) (hq:0 < q)
    (hqX:q ≤ X) (ha:a ≤ H) (hc:c < q) (hsq:Squarefree q) :
    |(∑ m ∈ dY X q c,theta (m+a)) - (X:ℝ)/q.totient| ≤
      (X:ℝ)/(q:ℝ) * (3 * 𝒜 (2*X+H) + 2^q.primeFactors.card):=by
  have S8:(0:ℝ) < q:=by exact_mod_cast hq
  have Xp:(0:ℝ) < q.totient:=by exact_mod_cast 𝖁.mpr hq
  have hXq:(1:ℝ) ≤ (X:ℝ)/q:=(le_div_iff₀ S8).mpr (by simpa using (show (q:ℝ) ≤ X by exact_mod_cast hqX))
  have UG:(1:ℝ) ≤ 2*X+H:=by exact_mod_cast (show 1 ≤ 2*X+H by omega)
  have hlog:0 ≤ 𝒜 (2*X+H):=𝒬 UG
  have Wd:∀ m ∈ dY X q c,theta (m+a) ≤ 𝒜 (2*X+H):=by
    intro m hm
    have Uj:=(𝒪.mp (𝒞.mp hm).1).2
    by_cases hp:𝒯 (m+a)
    · rw [theta,if_pos hp]
      exact 𝓋 (by exact_mod_cast hp.pos) (by exact_mod_cast (show m+a ≤ 2*X+H by omega))
    · simpa [theta,hp]
  have hsum:(∑ m ∈ dY X q c,theta (m+a)) ≤
      3 * ((X:ℝ)/q) * 𝒜 (2*X+H):=by
    calc
      _ ≤ ∑ m ∈ dY X q c,𝒜 (2*X+H):=𝒨 Wd
      _ = ((dY X q c).card:ℝ) * 𝒜 (2*X+H):=by simp
      _ ≤ ((X:ℝ)/q+2) * 𝒜 (2*X+H):=by
        apply mul_le_mul_of_nonneg_right _ hlog
        have hh:=(abs_le.mp (vV X hq hc)).2
        linarith
      _ ≤ _:=mul_le_mul_of_nonneg_right (by linarith) hlog
  have Xq:(X:ℝ)/q.totient ≤ (X:ℝ)/q * (2:ℝ)^q.primeFactors.card:=by
    have ht:(q:ℝ) ≤ (2:ℝ)^q.primeFactors.card * q.totient:=by
      exact_mod_cast KR hsq
    apply (div_le_iff₀ Xp).mpr
    have hx:=mul_le_mul_of_nonneg_left ht (show 0 ≤ (X:ℝ)/q by positivity)
    field_simp at hx ⊢
    nlinarith
  calc
    _ ≤ (∑ m ∈ dY X q c,theta (m+a)) + (X:ℝ)/q.totient:=by
      have hs0:0 ≤ ∑ m ∈ dY X q c,theta (m+a) := 𝒽 fun m _=>theta_nonneg (m+a)
      have ht0:0 ≤ (X:ℝ)/q.totient:=by positivity
      exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
    _ ≤ 3 * ((X:ℝ)/q) * 𝒜 (2*X+H) + (X:ℝ)/q * 2^q.primeFactors.card :=
      add_le_add hsum Xq
    _ = _:=by ring
theorem Qr {X H q:ℕ} (hX:1 ≤ X) (hq:0 < q)
    (hqX:q ≤ X) (hsq:Squarefree q) :
    (gQ X H q:ℝ) ≤
      (X:ℝ)/(q:ℝ) * (3 * 𝒜 (2*X+H) + 2^q.primeFactors.card):=by
  have hnonneg:0 ≤ (X:ℝ)/(q:ℝ) *
      (3 * 𝒜 (2*X+H) + 2^q.primeFactors.card):=by
    have:0 ≤ 𝒜 (2*X+H):=𝒬 (by
      exact_mod_cast (show 1 ≤ 2*X+H by omega))
    positivity
  change gQ X H q ≤ 𝕗 _ hnonneg
  apply Ģ
  rintro ⟨a,c⟩ hac
  have ha:a ≤ H:=by simpa using (𝓹.mp hac).1
  have hc:c < q:=𝓖.mp (𝓹.mp hac).2
  dsimp only
  split_ifs
  · exact KV hX hq hqX ha hc hsq
  · exact zero_le
noncomputable def eO (f:ℕ → ℝ) (L U q c:ℕ):ℝ :=
  ∑ n ∈ (𝒩 L U).filter (fun n=>n % q = c),f n
noncomputable def kG (f:ℕ → ℝ) (Y q c:ℕ):ℝ :=
  eO f 0 Y q c
theorem nV (f:ℕ → ℝ) {L U:ℕ} (hLU:L ≤ U) (q c:ℕ) :
    kG f U q c - kG f L q c = eO f L U q c:=by
  classical
  have hunion:𝒩 0 U = 𝒩 0 L ∪ 𝒩 L U:=by
    ext n
    simp only [𝒪,Finset.mem_union]
    omega
  have hd:Disjoint ((𝒩 0 L).filter fun n=>n % q = c)
      ((𝒩 L U).filter fun n=>n % q = c):=by
    apply 𝖔.mpr
    intro n hn hm
    have hl:=(𝒪.mp (𝒞.mp hn).1).2
    have hu:=(𝒪.mp (𝒞.mp hm).1).1
    omega
  simp only [kG,eO,hunion,Finset.filter_union,Finset.sum_union hd]
  ring
theorem F3 (f:ℕ → ℝ) (X q a:ℕ) {c:ℕ} (hc:c < q) :
    (∑ m ∈ dY X q c,f (m+a)) =
      eO f (X+a) (2*X+a) q ((c+a)%q):=by
  classical
  apply Finset.sum_bij (fun m _=>m+a)
  · intro m hm
    obtain ⟨hm,hmc⟩:=𝒞.mp hm
    obtain ⟨U7,Uj⟩:=𝒪.mp hm
    apply 𝒞.mpr
    refine ⟨𝒪.mpr ⟨by omega,by omega⟩,?_⟩
    have hh:𝓍 q m c:=by
      change m % q = c % q
      rw [hmc,𝓺 hc]
    exact hh.add_right a
  · intro m _ n _ heq
    omega
  · intro n hn
    obtain ⟨hn,hnc⟩:=𝒞.mp hn
    obtain ⟨YH,YI⟩:=𝒪.mp hn
    have ha:a ≤ n:=by omega
    refine ⟨n-a,𝒞.mpr ⟨𝒪.mpr ⟨by omega,by omega⟩,?_⟩, 𝕅 ha⟩
    have hh:𝓍 q ((n-a)+a) (c+a):=by
      change ((n-a)+a) % q = (c+a) % q
      simpa only [𝕅 ha] using hnc
    have hhc:=ľ a hh
    simpa only [𝓍,𝓺 hc] using hhc
  · intro m _
    rfl
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
theorem Cz (n:ℕ):theta n ≤ 𝒧 n:=by
  by_cases hn:𝒯 n
  · simp [theta,hn,𝓽 hn]
  · simp [theta,hn]
theorem JM (Y:ℕ) :
    (∑ n ∈ 𝒩 0 Y,(𝒧 n - theta n)) =
      Chebyshev.psi Y - Chebyshev.theta Y:=by
  simp only [𝓈,Chebyshev.psi,Chebyshev.theta,𝕷,
    theta,𝒺]
theorem Ek (f:ℕ → ℝ) (hf:∀ n,0 ≤ f n) (L U q c:ℕ) :
    0 ≤ eO f L U q c:=𝒽 fun n _=>hf n
theorem DU {U:ℕ} (hU:1 ≤ U) (L q c:ℕ) :
    |eO 𝒧 L U q c - eO theta L U q c| ≤
      2 * 𝓓 U * 𝒜 U:=by
  have hdiff:0 ≤ eO 𝒧 L U q c -
      eO theta L U q c:=by
    rw [eO,eO,← 𝓈]
    exact 𝒽 fun n _=>sub_nonneg.mpr (Cz n)
  rw [abs_of_nonneg hdiff,eO,eO,← 𝓈]
  calc
    _ ≤ ∑ n ∈ 𝒩 0 U,(𝒧 n - theta n):=by
      apply 𝒼
      · intro n hn
        obtain ⟨hn,_⟩:=𝒞.mp hn
        obtain ⟨YU,Wf⟩:=𝒪.mp hn
        exact 𝒪.mpr ⟨by omega,Wf⟩
      · intro n _ _
        exact sub_nonneg.mpr (Cz n)
    _ = Chebyshev.psi U - Chebyshev.theta U:=JM U
    _ ≤ _:=Chebyshev.psi_sub_theta_le (by exact_mod_cast hU)
theorem Bp {L U bound:ℕ} (hU:U ≤ bound) (hb:1 ≤ bound)
    (q c:ℕ):eO theta L U q c ≤ (U-L:ℕ) * 𝒜 bound:=by
  have hlog:0 ≤ 𝒜 (bound:ℝ):=𝒬 (by exact_mod_cast hb)
  calc
    _ ≤ ∑ n ∈ (𝒩 L U).filter (fun n=>n % q = c),𝒜 bound:=by
      apply 𝒨
      intro n hn
      have Wf:=(𝒪.mp (𝒞.mp hn).1).2
      by_cases hp:𝒯 n
      · rw [theta,if_pos hp]
        exact 𝓋 (by exact_mod_cast hp.pos) (by exact_mod_cast Wf.trans hU)
      · simpa [theta,hp]
    _ = (((𝒩 L U).filter (fun n=>n % q = c)).card:ℝ) * 𝒜 bound:=by simp
    _ ≤ (U-L:ℕ) * 𝒜 bound:=by
      apply mul_le_mul_of_nonneg_right _ hlog
      exact_mod_cast (𝖌 (𝒩 L U) (fun n=>n % q = c)).trans_eq
        (ı L U)
theorem CJ {X H a:ℕ} (hX:1 ≤ X) (ha:a ≤ H) (q c:ℕ) :
    |eO theta (X+a) (2*X+a) q c - eO theta X (2*X) q c| ≤
      2*(H:ℝ) * 𝒜 (2*X+H):=by
  have hid:eO theta (X+a) (2*X+a) q c - eO theta X (2*X) q c =
      eO theta (2*X) (2*X+a) q c - eO theta X (X+a) q c:=by
    rw [← nV theta (by omega),← nV theta (by omega),
      ← nV theta (by omega),← nV theta (by omega)]
    ring
  rw [hid]
  have hA:=Bp (L:=2*X) (U:=2*X+a) (bound:=2*X+H)
    (by omega) (by omega) q c
  have hB:=Bp (L:=X) (U:=X+a) (bound:=2*X+H)
    (by omega) (by omega) q c
  simp only [𝖑,𝓣,𝔃,𝖄] at hA hB
  have hA0:=Ek theta theta_nonneg (2*X) (2*X+a) q c
  have hB0:=Ek theta theta_nonneg X (X+a) q c
  have haR:(a:ℝ) ≤ H:=by exact_mod_cast ha
  have hlog:0 ≤ 𝒜 (2*(X:ℝ)+H):=𝒬 (by
    exact_mod_cast (show 1 ≤ 2*X+H by omega))
  have YV:=mul_le_mul_of_nonneg_right haR hlog
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
noncomputable def gW (x:ℝ) (q:ℕ):NNReal :=
  (𝓴 q).sup fun c=>if 𝓦 c q then
    𝕗 (|kG 𝒧 ⌊x⌋₊ q c - x/q.totient|)
      (abs_nonneg _) else 0
theorem Bq (X:ℕ) {q c:ℕ} (hc:c < q) (hcop:𝓦 c q) :
    |kG 𝒧 X q c - (X:ℝ)/q.totient| ≤
      (gW X q:ℝ):=by
  have h:=𝔪 (f:=fun c=>if 𝓦 c q then
    𝕗 (|kG 𝒧 ⌊(X:ℝ)⌋₊ q c -
      (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (𝓖.mpr hc)
  have hr:=ă.mpr h
  simpa only [if_pos hcop,ġ,𝕷,gW] using hr
def dQ:Prop :=
  ∀ A:ℝ,0 < A → ∃ b:ℝ,0 < b ∧ ∃ M:ℝ,0 < M ∧ ∃ x₀:ℝ,1 < x₀ ∧
    ∀ x:ℝ,x₀ ≤ x →
      (∑ q ∈ 𝒶 1 ⌊x^(1/2:ℝ) * (𝒜 x)^(-b)⌋₊,
        (gW x q:ℝ)) ≤ M*x*(𝒜 x)^(-A)
theorem s7 (X:ℕ) {q c:ℕ}
    (hc:c < q) (hcop:𝓦 c q) :
    |eO 𝒧 X (2*X) q c - (X:ℝ)/q.totient| ≤
      (gW (2*X:ℕ) q:ℝ) + (gW X q:ℝ):=by
  rw [← nV _ (by omega)]
  have hid:kG 𝒧 (2*X) q c -
      kG 𝒧 X q c - (X:ℝ)/q.totient =
      (kG 𝒧 (2*X) q c - ((2*X:ℕ):ℝ)/q.totient) -
      (kG 𝒧 X q c - (X:ℝ)/q.totient):=by
    push_cast
    ring
  rw [hid]
  exact (abs_sub _ _).trans (add_le_add (Bq (2*X) hc hcop)
    (Bq X hc hcop))
theorem yJ {X H q a c:ℕ} (hX:1 ≤ X)
    (ha:a ≤ H) (hc:c < q) (hcop:𝓦 (c+a) q) :
    |(∑ m ∈ dY X q c,theta (m+a)) - (X:ℝ)/q.totient| ≤
      (gW (2*X:ℕ) q:ℝ) + (gW X q:ℝ) +
        2 * 𝓓 (2*(X:ℝ)) * 𝒜 (2*(X:ℝ)) +
        2*(H:ℝ) * 𝒜 (2*X+H):=by
  let r:=(c+a)%q
  have hq:0 < q:=by omega
  have hr:r < q:=𝔜 _ hq
  have WM:𝓦 r q:=by
    change Nat.gcd ((c+a)%q) q = 1
    rw [← Nat.gcd_rec q (c+a),Nat.gcd_comm]
    exact hcop
  rw [F3 theta X q a hc]
  have hs:=CJ hX ha q r
  have hp:=DU (U:=2*X) (by omega) X q r
  have he:=s7 X hr WM
  have htri:=abs_sub_le (eO theta (X+a) (2*X+a) q r)
    (eO theta X (2*X) q r) ((X:ℝ)/q.totient)
  have Vq:=abs_sub_le (eO theta X (2*X) q r)
    (eO 𝒧 X (2*X) q r) ((X:ℝ)/q.totient)
  rw [abs_sub_comm (eO 𝒧 _ _ _ _)] at hp
  norm_cast at hp
  simpa only [r] using (show |eO theta (X+a) (2*X+a) q r - (X:ℝ)/q.totient| ≤
      (gW (2*X:ℕ) q:ℝ) + (gW X q:ℝ) +
        2 * 𝓓 (2*(X:ℝ)) * 𝒜 (2*(X:ℝ)) +
        2*(H:ℝ) * 𝒜 (2*X+H) by
    push_cast at hp
    linarith)
theorem DX {X H q:ℕ} (hX:1 ≤ X) :
    (gQ X H q:ℝ) ≤
      (gW (2*X:ℕ) q:ℝ) + (gW X q:ℝ) +
        2 * 𝓓 (2*(X:ℝ)) * 𝒜 (2*(X:ℝ)) +
        2*(H:ℝ) * 𝒜 (2*X+H):=by
  have hlog:0 ≤ 𝒜 (2*(X:ℝ)):=𝒬 (by
    exact_mod_cast (show 1 ≤ 2*X by omega))
  have Yo:0 ≤ 𝒜 (2*(X:ℝ)+H):=𝒬 (by
    exact_mod_cast (show 1 ≤ 2*X+H by omega))
  have hnonneg:0 ≤ (gW (2*X:ℕ) q:ℝ) + (gW X q:ℝ) +
      2 * 𝓓 (2*(X:ℝ)) * 𝒜 (2*(X:ℝ)) +
      2*(H:ℝ) * 𝒜 (2*X+H):=by positivity
  change gQ X H q ≤ 𝕗 _ hnonneg
  apply Ģ
  rintro ⟨a,c⟩ hac
  have ha:a ≤ H:=by simpa using (𝓹.mp hac).1
  have hc:c < q:=𝓖.mp (𝓹.mp hac).2
  dsimp only
  split_ifs with hcop
  · exact yJ hX ha hc hcop
  · exact zero_le
theorem zK {X:ℕ} (hX:1 ≤ X) (H Q:ℕ) :
    (∑ q ∈ 𝒶 1 Q,(gQ X H q:ℝ)) ≤
      (∑ q ∈ 𝒶 1 Q,(gW (2*X:ℕ) q:ℝ)) +
      (∑ q ∈ 𝒶 1 Q,(gW X q:ℝ)) +
      (Q:ℝ) * (2 * 𝓓 (2*(X:ℝ)) * 𝒜 (2*(X:ℝ)) +
        2*(H:ℝ) * 𝒜 (2*X+H)):=by
  apply (𝒨 (fun q _=>DX (H:=H) (q:=q) hX)).trans_eq
  simp only [𝒻,𝓂,𝖗,𝕬,
    nsmul_eq_mul]
  ring
noncomputable def jf (rho:ℝ) (X:ℕ):ℕ:=⌊(X:ℝ)^rho⌋₊
theorem F5 {rho:ℝ} (i7:rho < 1/2) (b:ℝ) :
    ∀ᶠ x:ℝ in atTop,x^rho ≤ x^(1/2:ℝ) * (𝒜 x)^(-b):=by
  have h:=(isLittleO_log_rpow_rpow_atTop b (show (0:ℝ) < 1/2-rho by linarith)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h,eventually_gt_atTop 1] with x hx hx1
  have hx0:0 < x:=by linarith
  have hL:0 < 𝒜 x:=𝔍 hx1
  simp only [𝒭,abs_of_nonneg (𝔎 hL.le _),
    abs_of_nonneg (𝔎 hx0.le _),one_mul] at hx
  rw [𝔭 hL.le,← div_eq_mul_inv]
  apply (le_div_iff₀ (𝕚 hL b)).mpr
  calc
    _ ≤ x^rho * x^(1/2-rho):=mul_le_mul_of_nonneg_left hx (𝔎 hx0.le _)
    _ = _:=by rw [← 𝔇 hx0]; congr 1; ring
theorem JN (x:ℝ) (Q:ℕ) :
    0 ≤ ∑ q ∈ 𝒶 1 Q,(gW x q:ℝ):=by positivity
theorem zL (k6:dQ) {rho:ℝ}
    (i7:0 ≤ rho) (jZ:rho < 1/2) {k:ℕ} (hk:1 ≤ k) (A:ℕ) :
    Tendsto (fun X:ℕ =>
      ((∑ q ∈ 𝒶 1 (jf rho X),(gW (k*X:ℕ) q:ℝ)) / X) *
        (𝒜 (X:ℝ))^A) atTop (nhds 0):=by
  obtain ⟨b,hb,M,hM,x₀,hx₀,hest⟩:=k6 (A+1) (by positivity)
  have XH:(0:ℝ) < k:=by exact_mod_cast (show 0<k by omega)
  have Vr:Tendsto (fun X:ℕ=>(X:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have UK:Tendsto (fun X:ℕ=>((k*X:ℕ):ℝ)) atTop atTop:=by
    simpa only [𝔃] using Vr.const_mul_atTop XH
  have Ut:Tendsto (fun X:ℕ=>𝒜 (X:ℝ)) atTop atTop :=
    𝒸.comp Vr
  have hlim:Tendsto (fun X:ℕ=>(M*(k:ℝ)) / 𝒜 (X:ℝ)) atTop (nhds 0):=by
    simpa only [div_eq_mul_inv,mul_zero,𝒷] using
      (tendsto_inv_atTop_zero.comp Ut).const_mul (M*(k:ℝ))
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop 2] with X hX
    exact mul_nonneg (div_nonneg (JN _ _) (𝒲 _))
      (pow_nonneg (b9 hX).le _)
  · filter_upwards [eventually_ge_atTop 2,UK.eventually (eventually_ge_atTop x₀),
        UK.eventually (F5 jZ b)] with X hX hx TJ
    have hX0:(0:ℝ) < X:=by exact_mod_cast (show 0<X by omega)
    have Qg:0 < 𝒜 (X:ℝ):=b9 hX
    have YJ:(0:ℝ) < ((k*X:ℕ):ℝ):=by positivity
    have Wg:(X:ℝ) ≤ ((k*X:ℕ):ℝ):=by exact_mod_cast (Nat.le_mul_of_pos_left X hk)
    have Xr:𝒜 (X:ℝ) ≤ 𝒜 ((k*X:ℕ):ℝ):=𝓋 hX0 Wg
    have hQ:jf rho X ≤
        ⌊(((k*X:ℕ):ℝ))^(1/2:ℝ) * (𝒜 ((k*X:ℕ):ℝ))^(-b)⌋₊ :=
      Nat.floor_le_floor ((Real.rpow_le_rpow hX0.le Wg i7).trans TJ)
    have hsum:(∑ q ∈ 𝒶 1 (jf rho X),
        (gW (k*X:ℕ) q:ℝ)) ≤
        M * ((k*X:ℕ):ℝ) * (𝒜 ((k*X:ℕ):ℝ))^(-(A+1:ℝ)):=by
      apply le_trans _ (hest _ hx)
      apply 𝒼 (Finset.Icc_subset_Icc le_rfl hQ)
      intro q _ _
      exact 𝔈 _
    have XC:(𝒜 ((k*X:ℕ):ℝ))^(-(A+1:ℝ)) ≤
        (𝒜 (X:ℝ))^(-(A+1:ℝ)) := 𝖂 Qg Xr (by have:=𝒲 (α:=ℝ) A; linarith)
    calc
      _ ≤ (M * ((k*X:ℕ):ℝ) * (𝒜 ((k*X:ℕ):ℝ))^(-(A+1:ℝ)) / X) *
          (𝒜 (X:ℝ))^A :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum hX0.le) (by positivity)
      _ ≤ (M * ((k*X:ℕ):ℝ) * (𝒜 (X:ℝ))^(-(A+1:ℝ)) / X) *
          (𝒜 (X:ℝ))^A:=by gcongr
      _ = (M*(k:ℝ)) / 𝒜 (X:ℝ):=by
        rw [𝔭 Qg.le]
        have hnat:(A:ℝ)+1 = ((A+1:ℕ):ℝ):=by push_cast; rfl
        rw [hnat,𝔧,pow_succ,𝔃]
        field_simp
theorem r6 (H:ℕ → ℕ) {D B:ℝ}
    (hH:∀ᶠ X:ℕ in atTop,(H X:ℝ) ≤ D*(𝒜 (X:ℝ))^B) :
    ∀ᶠ X:ℕ in atTop,H X ≤ X:=by
  have hlim:Tendsto (fun X:ℕ=>D * ((𝒜 (X:ℝ))^B / (X:ℝ)))
      atTop (nhds 0):=by
    have hh:=((isLittleO_log_rpow_rpow_atTop B (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero
      ).comp tendsto_natCast_atTop_atTop
    simpa only [𝓩,𝒷,mul_zero] using hh.const_mul D
  filter_upwards [hH,hlim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    eventually_ge_atTop 1] with X Uh oA hX
  have hX0:(0:ℝ)<X:=by exact_mod_cast (show 0<X by omega)
  have hh:D*(𝒜 (X:ℝ))^B ≤ (X:ℝ):=by
    rw [← mul_div_assoc] at oA
    exact (div_lt_one hX0).mp oA |>.le
  exact_mod_cast Uh.trans hh
theorem CQ {X H:ℕ} (hX:3 ≤ X) (hH:H ≤ X) :
    𝒜 (2*(X:ℝ)+H) ≤ 2 * 𝒜 (X:ℝ):=by
  have YZ:(3:ℝ) ≤ X:=by exact_mod_cast hX
  have YM:(H:ℝ) ≤ X:=by exact_mod_cast hH
  have hX0:(0:ℝ)<X:=by linarith
  calc
    _ ≤ 𝒜 ((X:ℝ)^2):=𝓋 (by positivity) (by nlinarith)
    _ = _:=by rw [𝖍]; norm_num
theorem F6 {x L:ℝ} (hx:0<x) (rho b:ℝ) :
    x^rho * x^b * L / x = L / x^(1-rho-b):=by
  rw [div_eq_mul_inv L,← 𝔭 hx.le]
  have he : -(1-rho-b) = rho+b-1:=by ring
  rw [he,𝕉 hx,𝔇 hx,𝓩]
  ring
theorem BZ (H:ℕ → ℕ) {rho D B:ℝ}
    (jZ:rho < 1/2) (hD:0 < D)
    (hH:∀ᶠ X:ℕ in atTop,(H X:ℝ) ≤ D*(𝒜 (X:ℝ))^B) (A:ℕ) :
    Tendsto (fun X:ℕ =>
      ((jf rho X:ℝ) *
        (2*𝓓 (2*(X:ℝ))*𝒜 (2*(X:ℝ)) +
          2*(H X:ℝ)*𝒜 (2*(X:ℝ)+H X)) / X) *
        (𝒜 (X:ℝ))^A) atTop (nhds 0):=by
  have WO:Tendsto (fun X:ℕ =>
      (𝒜 (X:ℝ))^((A:ℝ)+1) / (X:ℝ)^(1/2-rho)) atTop (nhds 0):=by
    exact ((isLittleO_log_rpow_rpow_atTop ((A:ℝ)+1) (by linarith)).tendsto_div_nhds_zero
      ).comp tendsto_natCast_atTop_atTop
  have WQ:Tendsto (fun X:ℕ =>
      (𝒜 (X:ℝ))^(B+(A:ℝ)+1) / (X:ℝ)^(1-rho)) atTop (nhds 0):=by
    exact ((isLittleO_log_rpow_rpow_atTop (B+(A:ℝ)+1) (by linarith)).tendsto_div_nhds_zero
      ).comp tendsto_natCast_atTop_atTop
  have hlim:=(WO.const_mul 8).add (WQ.const_mul (4*D))
  simp only [mul_zero,add_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop 3] with X hX
    have Vt:0 ≤ 𝒜 (2*(X:ℝ)):=𝒬 (by
      exact_mod_cast (show 1 ≤ 2*X by omega))
    have Vv:0 ≤ 𝒜 (2*(X:ℝ)+H X):=𝒬 (by
      exact_mod_cast (show 1 ≤ 2*X+H X by omega))
    have hlog:0 ≤ 𝒜 (X:ℝ):=(b9 (by omega)).le
    positivity
  · filter_upwards [hH,r6 H hH,
      eventually_ge_atTop 3] with X Uh Xt hX
    have hX0:(0:ℝ)<X:=by exact_mod_cast (show 0<X by omega)
    have hL:0<𝒜 (X:ℝ):=b9 (by omega)
    have Vt:𝒜 (2*(X:ℝ)) ≤ 2*𝒜 (X:ℝ):=by
      simpa only [𝖉,add_zero] using CQ (H:=0) hX (Nat.zero_le X)
    have Vv:=CQ hX Xt
    have XL:0 ≤ 𝒜 (2*(X:ℝ)):=𝒬 (by
      exact_mod_cast (show 1 ≤ 2*X by omega))
    have XM:0 ≤ 𝒜 (2*(X:ℝ)+H X):=𝒬 (by
      exact_mod_cast (show 1 ≤ 2*X+H X by omega))
    have hroot:𝓓 (2*(X:ℝ)) ≤ 2*(X:ℝ)^(1/2:ℝ):=by
      rw [← Ć]
      apply (Real.sqrt_le_left (by positivity)).mpr
      nlinarith [𝕲 hX0.le]
    have hQ:(jf rho X:ℝ) ≤ (X:ℝ)^rho := 𝔨 (𝔎 hX0.le _)
    calc
      _ ≤ ((X:ℝ)^rho *
          (2*(2*(X:ℝ)^(1/2:ℝ))*(2*𝒜 (X:ℝ)) +
            2*(D*(𝒜 (X:ℝ))^B)*(2*𝒜 (X:ℝ))) / X) *
          (𝒜 (X:ℝ))^A:=by gcongr
      _ = 8*((𝒜 (X:ℝ))^((A:ℝ)+1)/(X:ℝ)^(1/2-rho)) +
          (4*D)*((𝒜 (X:ℝ))^(B+(A:ℝ)+1)/(X:ℝ)^(1-rho)):=by
        have XO:(𝒜 (X:ℝ))^((A:ℝ)+1) = (𝒜 (X:ℝ))^A * 𝒜 (X:ℝ):=by
          rw [𝔇 hL,𝔧,𝓩]
        have Xv:(𝒜 (X:ℝ))^(B+(A:ℝ)+1) =
            (𝒜 (X:ℝ))^B * (𝒜 (X:ℝ))^A * 𝒜 (X:ℝ):=by
          rw [𝔇 hL,𝔇 hL,𝔧,𝓩]
        rw [XO,Xv]
        have h1:=F6 (L:=𝒜 (X:ℝ)) hX0 rho (1/2)
        have h2:=F6 (L:=𝒜 (X:ℝ)) hX0 rho 0
        simp only [Real.rpow_zero,mul_one,sub_zero] at h2
        have hex:(1:ℝ)-rho-1/2 = 1/2-rho:=by ring
        rw [hex] at h1
        calc
          _ = 8 * (𝒜 (X:ℝ))^A *
                ((X:ℝ)^rho*(X:ℝ)^(1/2:ℝ)*𝒜 (X:ℝ)/(X:ℝ)) +
              (4*D)*(𝒜 (X:ℝ))^B*(𝒜 (X:ℝ))^A *
                ((X:ℝ)^rho*𝒜 (X:ℝ)/(X:ℝ)):=by ring
          _ = _:=by rw [h1,h2]; ring
theorem Iz (k6:dQ) (H:ℕ → ℕ)
    {rho D B:ℝ} (i7:0 ≤ rho) (jZ:rho < 1/2) (hD:0 < D)
    (hH:∀ᶠ X:ℕ in atTop,(H X:ℝ) ≤ D*(𝒜 (X:ℝ))^B) (A:ℕ) :
    Tendsto (fun X:ℕ =>
      ((∑ q ∈ 𝒶 1 (jf rho X),(gQ X (H X) q:ℝ)) / X) *
        (𝒜 (X:ℝ))^A) atTop (nhds 0):=by
  have h1:=zL k6 i7 jZ (k:=1) (by norm_num) A
  have h2:=zL k6 i7 jZ (k:=2) (by norm_num) A
  have htail:=BZ H jZ hD hH A
  have hlim:=(h2.add h1).add htail
  simp only [add_zero,one_mul] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hL:=(b9 hX).le
    positivity
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hh:=mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (zK (X:=X) (by omega)
        (H X) (jf rho X)) (show (0:ℝ)≤X by positivity))
      (pow_nonneg (b9 hX).le A)
    convert hh using 1 <;> try with_reducible_and_instances rfl
    ring
theorem sP (Q:ℕ):0 ≤ (harmonic Q:ℝ):=by
  simp only [harmonic,𝕀,𝕁,𝔒]
  positivity
theorem Od {Q X:ℕ} (XP:Q ≤ X) (hL:1 ≤ 𝒜 (X:ℝ)) :
    (harmonic Q:ℝ) ≤ 2 * 𝒜 (X:ℝ):=by
  have hmono:(harmonic Q:ℝ) ≤ (harmonic X:ℝ):=by
    simp only [harmonic,𝕀,𝕁,𝔒]
    exact 𝒼 (𝕥 XP) (by intros; positivity)
  have hh:=harmonic_le_one_add_log X
  linarith
theorem Sb {rho:ℝ} (i7:rho ≤ 1) {X:ℕ} (hX:1 ≤ X) :
    jf rho X ≤ X:=by
  have hX1:(1:ℝ) ≤ X:=by exact_mod_cast hX
  have hh:=Real.rpow_le_rpow_of_exponent_le hX1 i7
  rw [𝓩] at hh
  have hfloor:=𝔨 (𝔎 (𝒲 X) rho)
  exact_mod_cast hfloor.trans hh
theorem IG (K:ℕ) {X H Q:ℕ}
    (hX:3 ≤ X) (hH:H ≤ X) (hQ:Q ≤ X) (hL:1 ≤ 𝒜 (X:ℝ)) :
    3*𝒜 (2*(X:ℝ)+H)*(harmonic Q:ℝ)^(K^2) +
      (harmonic Q:ℝ)^(2*K^2) ≤
    (6*(2:ℝ)^(K^2)+(2:ℝ)^(2*K^2)) * (𝒜 (X:ℝ))^(2*K^2+1):=by
  have hL0:0 ≤ 𝒜 (X:ℝ):=by linarith
  have Wh:=Od hQ hL
  have hlog:=CQ hX hH
  have WR:(𝒜 (X:ℝ))^(K^2+1) ≤ (𝒜 (X:ℝ))^(2*K^2+1) :=
    pow_le_pow_right₀ hL (by omega)
  have hpow2:(𝒜 (X:ℝ))^(2*K^2) ≤ (𝒜 (X:ℝ))^(2*K^2+1) :=
    pow_le_pow_right₀ hL (by omega)
  calc
    _ ≤ (3*(2*𝒜 (X:ℝ)))*(2*𝒜 (X:ℝ))^(K^2) +
        (2*𝒜 (X:ℝ))^(2*K^2):=by
      apply add_le_add
      · apply mul_le_mul
        · linarith
        · exact pow_le_pow_left₀ (sP Q) Wh _
        · exact pow_nonneg (sP Q) _
        · positivity
      · exact pow_le_pow_left₀ (sP Q) Wh _
    _ = 6*(2:ℝ)^(K^2)*(𝒜 (X:ℝ))^(K^2+1) +
        (2:ℝ)^(2*K^2)*(𝒜 (X:ℝ))^(2*K^2):=by rw [mul_pow,mul_pow,pow_succ]; ring
    _ ≤ _:=by nlinarith [mul_le_mul_of_nonneg_left WR (show (0:ℝ)≤6*2^(K^2) by positivity),
      mul_le_mul_of_nonneg_left hpow2 (show (0:ℝ)≤2^(2*K^2) by positivity)]
noncomputable def kV (K X H Q:ℕ):ℝ :=
  ∑ q ∈ 𝒶 1 Q,if Squarefree q then (K:ℝ)^q.primeFactors.card *
    (gQ X H q:ℝ) else 0
theorem w7 (K X H Q:ℕ):0 ≤ kV K X H Q:=by
  classical
  apply 𝒽
  intro q _
  split_ifs <;> positivity
theorem JO (K:ℕ) {X H Q:ℕ}
    (hX:3 ≤ X) (hH:H ≤ X) (hQ:Q ≤ X) (hL:1 ≤ 𝒜 (X:ℝ)) :
    (kV K X H Q)^2 ≤
      (∑ q ∈ 𝒶 1 Q,(gQ X H q:ℝ)) * X *
      ((6*(2:ℝ)^(K^2)+(2:ℝ)^(2*K^2)) * (𝒜 (X:ℝ))^(2*K^2+1)):=by
  have hlog:0 ≤ 3 * 𝒜 (2*(X:ℝ)+H):=by
    have hh:0 ≤ 𝒜 (2*(X:ℝ)+H):=𝒬 (by
      exact_mod_cast (show 1 ≤ 2*X+H by omega))
    positivity
  apply (FU K Q (fun q=>(gQ X H q:ℝ))
    (fun q=>𝔈 _) (𝒲 X) hlog ?_).trans
  · apply mul_le_mul_of_nonneg_left (IG K hX hH hQ hL)
    positivity
  · intro q hq hsq
    obtain ⟨hq1,Vm⟩:=𝓇.mp hq
    exact Qr (by omega) hq1 (Vm.trans hQ) hsq
theorem IL (k6:dQ) (K:ℕ) (H:ℕ → ℕ)
    {rho D B:ℝ} (i7:0 ≤ rho) (jZ:rho < 1/2) (hD:0 < D)
    (hH:∀ᶠ X:ℕ in atTop,(H X:ℝ) ≤ D*(𝒜 (X:ℝ))^B) (A:ℕ) :
    Tendsto (fun X:ℕ=>(kV K X (H X) (jf rho X) / X) *
      (𝒜 (X:ℝ))^A) atTop (nhds 0):=by
  let c:ℝ:=6*(2:ℝ)^(K^2)+(2:ℝ)^(2*K^2)
  have hc:0 ≤ c:=by dsimp [c]; positivity
  have hlim:=(Iz k6 H i7 jZ hD hH
    (2*K^2+1+2*A)).const_mul c
  simp only [mul_zero] at hlim
  have hsqrt:=hlim.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  have Ut:Tendsto (fun X:ℕ=>𝒜 (X:ℝ)) atTop atTop :=
    𝒸.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ hsqrt
  · filter_upwards [eventually_ge_atTop 2] with X hX
    exact mul_nonneg (div_nonneg (w7 _ _ _ _) (𝒲 _))
      (pow_nonneg (b9 hX).le _)
  · filter_upwards [eventually_ge_atTop 3,r6 H hH,
      Ut.eventually (eventually_ge_atTop 1)] with X hX Uh Qg
    have hX0:(0:ℝ)<X:=by exact_mod_cast (show 0<X by omega)
    have hs:=JO K hX Uh
      (Sb (by linarith:rho ≤ 1) (by omega)) Qg
    have hh:((kV K X (H X) (jf rho X) / X) *
        (𝒜 (X:ℝ))^A)^2 ≤
        c * (((∑ q ∈ 𝒶 1 (jf rho X),(gQ X (H X) q:ℝ)) / X) *
          (𝒜 (X:ℝ))^(2*K^2+1+2*A)):=by
      have hm:=mul_le_mul_of_nonneg_right hs
        (show 0 ≤ (𝒜 (X:ℝ))^(2*A)/(X:ℝ)^2 by positivity)
      dsimp only [c]
      convert hm using 1 <;> try with_reducible_and_instances rfl
      · rw [mul_pow,div_pow,← pow_mul,𝔑 A 2]
        ring
      · rw [pow_add]
        field_simp
    have hnonneg:0 ≤ (kV K X (H X) (jf rho X) / X) *
        (𝒜 (X:ℝ))^A:=by
      apply mul_nonneg (div_nonneg (w7 _ _ _ _) hX0.le)
      exact pow_nonneg (by linarith) _
    have hh':=Real.sqrt_le_sqrt hh
    simpa only [Real.sqrt_sq hnonneg] using hh'
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def g7 (H:Finset ℤ) (p:ℕ):ℕ :=
  (H.image fun a=>a % (p:ℤ)).card
noncomputable def d5 (H:Finset ℤ) (p:ℕ):ℝ :=
  (1 - (g7 H p:ℝ)/(p:ℝ)) / (1 - 1/(p:ℝ))^H.card
noncomputable def g9 (H:Finset ℤ):ℝ :=
  ∏' p:𝒠,d5 H p
noncomputable def qH (H:Finset ℤ) (y:ℕ):ℝ :=
  ∏ p ∈ 𝓢 y,d5 H p
theorem CX (H:Finset ℤ) (p:ℕ):g7 H p ≤ H.card := 𝖕
theorem Nh (s:ℕ) {u:ℝ} (hu0:0 ≤ u) (hu1:u ≤ 1) :
    0 ≤ (1-u)^s - (1-(s:ℝ)*u) ∧
    (1-u)^s - (1-(s:ℝ)*u) ≤ (s:ℝ)^2*u^2:=by
  induction s with
  | zero=>simp
  | succ s ih =>
    have hid:(1-u)^(s+1) - (1-((s+1:ℕ):ℝ)*u) =
        (1-u)*((1-u)^s-(1-(s:ℝ)*u))+(s:ℝ)*u^2:=by
      rw [pow_succ,𝓣,𝓱]
      ring
    rw [hid]
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) ih.1) (by positivity)
    · have hh:=mul_le_mul_of_nonneg_left ih.2 (by linarith:0≤1-u)
      have hpos:0 ≤ (s:ℝ)^2*u^2:=by positivity
      have hsm:(1-u)*((s:ℝ)^2*u^2) ≤ (s:ℝ)^2*u^2:=by nlinarith
      push_cast
      nlinarith [sq_nonneg u,𝒲 (α:=ℝ) s]
theorem El (s:ℕ) {p:ℕ} (hp:2 ≤ p) :
    |(1-(s:ℝ)/(p:ℝ))/(1-1/(p:ℝ))^s - 1| ≤
      ((s:ℝ)^2 * (2:ℝ)^s) / (p:ℝ)^2:=by
  have hpR:(2:ℝ)≤p:=by exact_mod_cast hp
  have hp0:(0:ℝ)<p:=by linarith
  have hu0:0 ≤ (1:ℝ)/p:=by positivity
  have hu1:(1:ℝ)/p ≤ 1/2:=(one_div_le_one_div_of_le (by norm_num) hpR)
  have hs:=Nh s hu0 (by linarith)
  have hm:(s:ℝ)*(1/(p:ℝ))=(s:ℝ)/(p:ℝ):=by ring
  rw [hm] at hs
  have hd0:0 < (1-(1:ℝ)/p)^s:=pow_pos (by linarith) _
  have hdp:(1/2:ℝ)^s ≤ (1-1/(p:ℝ))^s :=
    pow_le_pow_left₀ (by norm_num) (by linarith) s
  have hnum:(1-(s:ℝ)/(p:ℝ))/(1-1/(p:ℝ))^s ≤ 1:=by
    apply (div_le_one hd0).mpr
    nlinarith [hs.1]
  rw [abs_of_nonpos (by linarith:(1-(s:ℝ)/(p:ℝ))/(1-1/(p:ℝ))^s-1≤0)]
  calc
    _ = ((1-1/(p:ℝ))^s - (1-(s:ℝ)/(p:ℝ))) / (1-1/(p:ℝ))^s:=by simp only [sub_div,div_self hd0.ne']; ring
    _ ≤ ((s:ℝ)^2 * (1/(p:ℝ))^2) / (1-1/(p:ℝ))^s:=by
      apply div_le_div_of_nonneg_right _ hd0.le
      exact hs.2
    _ ≤ ((s:ℝ)^2 * (1/(p:ℝ))^2) / (1/2:ℝ)^s :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hdp
    _ = _:=by simp only [div_pow,one_pow]; field_simp
theorem DY (H:Finset ℤ) {p:ℕ}
    (hp:2 * H.sup 𝕩 < p):g7 H p = H.card:=by
  apply 𝔿
  intro a ha b hb hab
  have hd:(p:ℤ) ∣ a-b:=𝕐
    (𝔓.mp hab)
  have UN:p ∣ (a-b).natAbs:=by
    simpa only [𝔄] using 𝕘.mpr hd
  have hlt:(a-b).natAbs < p:=by
    have h1:=𝔪 (f:=𝕩) ha
    have h2:=𝔪 (f:=𝕩) hb
    have h3:=đ a b
    omega
  exact sub_eq_zero.mp (ĉ.mp (𝖊 UN hlt))
theorem F7 (H:Finset ℤ) {p:ℕ} (hp:2 ≤ p)
    (Wi:2 * H.sup 𝕩 < p) :
    |d5 H p - 1| ≤ ((H.card:ℝ)^2 * (2:ℝ)^H.card) / (p:ℝ)^2:=by
  simpa only [d5,DY H Wi] using
    El H.card hp
theorem EI (H:Finset ℤ) :
    Summable (fun p:ℕ=>if p.Prime then d5 H p - 1 else 0):=by
  have hh:Summable (fun p:ℕ=>((H.card:ℝ)^2 * (2:ℝ)^H.card) / (p:ℝ)^2):=by
    simpa only [mul_one_div] using
      ((Real.summable_one_div_nat_pow.mpr (by norm_num:1<2)).mul_left
        ((H.card:ℝ)^2 * (2:ℝ)^H.card))
  apply hh.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (max 2 (2*H.sup 𝕩+1))] with p hp
  split_ifs with hprime
  · rw [𝒭]
    exact F7 H (by omega) (by omega)
  · simp only [norm_zero]
    positivity
theorem F9 (H:Finset ℤ) :
    Multipliable (fun p:𝒠=>d5 H p):=by
  apply (𝒠.multipliable_iff_multipliable_ite (d5 H)).mpr
  have hh:=Real.multipliable_one_add_of_summable (EI H)
  apply hh.congr
  intro p
  split_ifs <;> ring
def iw (H:Finset ℤ):ℕ :=
  ∏ a ∈ H,∏ b ∈ H.erase a,(a-b).natAbs
theorem Br (H:Finset ℤ):0 < iw H:=by
  classical
  apply 𝔔
  intro a _
  apply 𝔔
  intro b hb
  have hba:b ≠ a:=(𝓶.mp hb).1
  exact Int.natAbs_pos.mpr (sub_ne_zero.mpr hba.symm)
theorem sW {H:Finset ℤ} {p:ℕ}
    {a b:ℤ} (ha:a ∈ H) (hb:b ∈ H) (hab:a ≠ b)
    (hmod:a % (p:ℤ) = b % (p:ℤ)):p ∣ iw H:=by
  have hd:(p:ℤ) ∣ a-b:=𝕐
    (𝔓.mp hmod)
  have UN:p ∣ (a-b).natAbs:=by
    simpa only [𝔄] using 𝕘.mpr hd
  exact UN.trans ((𝔦 (fun b=>(a-b).natAbs)
    (𝓶.mpr ⟨hab.symm,hb⟩)).trans
    (𝔦 (fun a=>∏ b ∈ H.erase a,(a-b).natAbs) ha))
theorem B8 (H:Finset ℤ) {p:ℕ}
    (hp:¬p ∣ iw H):g7 H p = H.card:=by
  apply 𝔿
  intro a ha b hb hab
  by_contra hne
  exact hp (sW ha hb hne hab)
theorem O2 (H:Finset ℤ) {M:ℕ}
    (hM:∀ a ∈ H,∀ b ∈ H,(a-b).natAbs ≤ M) :
    iw H ≤ M^(H.card*(H.card-1)):=by
  classical
  calc
    _ ≤ ∏ a ∈ H,M^(H.card-1):=by
      apply 𝕕
      intro a ha
      calc
        _ ≤ ∏ _b ∈ H.erase a,M:=𝕕 fun b hb =>
          hM a ha b (𝓶.mp hb).2
        _ = _:=by simp [Finset.card_erase_of_mem ha]
    _ = _:=by simp [← pow_mul,𝔑]
theorem s8 {x:ℝ} (hx:1/2 ≤ x) :
    |𝒜 x| ≤ 2*|x-1|:=by
  have hx0:0<x:=by linarith
  by_cases hx1:1 ≤ x
  · rw [abs_of_nonneg (𝒬 hx1),abs_of_nonneg (by linarith)]
    linarith [𝕃 hx0]
  · have hx1':x ≤ 1:=le_of_not_ge hx1
    rw [abs_of_nonpos (Real.log_nonpos hx0.le hx1'),abs_of_nonpos (by linarith)]
    have hh:=𝕃 (inv_pos.mpr hx0)
    rw [Ĭ] at hh
    have hi:x⁻¹-1 ≤ 2*(1-x):=by
      have hh:(1:ℝ) / x ≤ 2*(1-x)+1:=(div_le_iff₀ hx0).mpr (by nlinarith)
      simpa only [one_div] using (sub_le_iff_le_add).mpr hh
    linarith
theorem Ga {u:ℝ} (hu0:0≤u) (hu1:u≤1/2) :
    |𝒜 (1-u)| ≤ 2*u:=by
  have hh:=s8 (x:=1-u) (by linarith)
  simpa only [sub_sub_cancel_left,abs_neg,abs_of_nonneg hu0] using hh
theorem Bv (H:Finset ℤ) {p:ℕ} (hp:2 ≤ p)
    (hps:2 * H.card ≤ p):1/2 ≤ d5 H p:=by
  have hp0:(0:ℝ)<p:=by exact_mod_cast (show 0<p by omega)
  have hs:(2:ℝ)*H.card ≤ p:=by exact_mod_cast hps
  have hn:(g7 H p:ℝ) ≤ H.card:=by exact_mod_cast CX H p
  have hpR:(2:ℝ)≤p:=by exact_mod_cast hp
  have hd0:0 ≤ 1-(1:ℝ)/p:=by
    have hh:=one_div_le_one_div_of_le (by norm_num:(0:ℝ)<2) hpR
    linarith
  have hd1:1-(1:ℝ)/p ≤ 1:=sub_le_self _ (by positivity)
  have hpow:(1-(1:ℝ)/p)^H.card ≤ 1:=pow_le_one₀ hd0 hd1
  have hn0:1/2 ≤ 1-(g7 H p:ℝ)/p:=by
    have hh:(g7 H p:ℝ)/p ≤ 1/2:=(div_le_iff₀ hp0).mpr (by linarith)
    linarith
  unfold d5
  have Ao:0 < 1-(1:ℝ)/p:=by
    have hh:=one_div_le_one_div_of_le (by norm_num:(0:ℝ)<2) hpR
    linarith
  exact hn0.trans (le_div_self (by linarith) (pow_pos Ao _) hpow)
theorem JQ (H:Finset ℤ) {p:ℕ} (hp:2 ≤ p)
    (hps:2*H.card ≤ p) (hdiv:¬p ∣ iw H) :
    |𝒜 (d5 H p)| ≤
      2*((H.card:ℝ)^2*(2:ℝ)^H.card)/(p:ℝ)^2:=by
  have h1:=s8 (Bv H hp hps)
  have h2:|d5 H p-1| ≤ ((H.card:ℝ)^2*(2:ℝ)^H.card)/(p:ℝ)^2:=by
    simpa only [d5,B8 H hdiv] using
      El H.card hp
  calc
    _ ≤ 2*|d5 H p-1|:=h1
    _ ≤ 2*(((H.card:ℝ)^2*(2:ℝ)^H.card)/(p:ℝ)^2):=by gcongr
    _ = _:=by ring
theorem L6 (H:Finset ℤ) {p:ℕ} (hp:2 ≤ p)
    (hps:2*H.card ≤ p) :
    |𝒜 (d5 H p)| ≤ 4*(H.card:ℝ)/(p:ℝ):=by
  have hp0:(0:ℝ)<p:=by exact_mod_cast (show 0<p by omega)
  have hpR:(2:ℝ)≤p:=by exact_mod_cast hp
  have hs:(2:ℝ)*H.card ≤ p:=by exact_mod_cast hps
  have hn:(g7 H p:ℝ) ≤ H.card:=by exact_mod_cast CX H p
  have hn0:0 ≤ (g7 H p:ℝ)/p:=by positivity
  have hn1:(g7 H p:ℝ)/p ≤ 1/2:=(div_le_iff₀ hp0).mpr (by linarith)
  have hq1:(1:ℝ)/p ≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hpR
  have Vt:=Ga hn0 hn1
  have Vv:=Ga (by positivity:0≤(1:ℝ)/p) hq1
  rw [d5,Real.log_div (by linarith:(1-(g7 H p:ℝ)/p) ≠ 0)
    (pow_ne_zero _ (by linarith:(1-(1:ℝ)/p) ≠ 0)),𝖍]
  calc
    _ ≤ |𝒜 (1-(g7 H p:ℝ)/p)| +
          |(H.card:ℝ)*𝒜 (1-(1:ℝ)/p)|:=abs_sub _ _
    _ = |𝒜 (1-(g7 H p:ℝ)/p)| +
          (H.card:ℝ)*|𝒜 (1-(1:ℝ)/p)|:=by rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ H.card from 𝒲 _)]
    _ ≤ 2*((g7 H p:ℝ)/p) + (H.card:ℝ)*(2*((1:ℝ)/p)):=by gcongr
    _ ≤ _:=by
      have hh:=div_le_div_of_nonneg_right hn hp0.le
      calc
        _ ≤ 2*((H.card:ℝ)/p) + (H.card:ℝ)*(2*((1:ℝ)/p)):=by gcongr
        _ = _:=by ring
theorem CY {S:Finset ℕ} {y:ℕ} (hy:0 < y)
    (hS:∀ n ∈ S,y < n):(∑ n ∈ S,(1:ℝ)/(n:ℝ)^2) ≤ 1/(y:ℝ):=by
  classical
  by_cases hempty:S = ∅
  · subst S
    simp
  let N:=S.sup id
  have hsub:S ⊆ 𝔗 y (N+1):=by
    intro n hn
    exact 𝓸.mpr ⟨(hS n hn).le,Nat.lt_succ_iff.mpr (𝔪 (f:=id) hn)⟩
  have hN:y ≤ N+1:=by
    obtain ⟨n,hn⟩:=𝕻.mpr hempty
    exact (𝓸.mp (hsub hn)).1.trans (𝓸.mp (hsub hn)).2.le
  have Xw:(∑ n ∈ 𝔗 y (N+1),((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1))) =
      1/(y:ℝ)-1/(N+1:ℕ):=by
    rw [Finset.sum_Ico_eq_sub _ hN]
    have hh (k:ℕ):(∑ n ∈ 𝓴 k,((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1))) =
        (1:ℝ)/(0:ℕ)-1/(k:ℝ):=by
      simpa only [𝓣,𝓱] using
        Finset.sum_range_sub' (fun n:ℕ=>(1:ℝ)/(n:ℝ)) k
    rw [hh,hh]
    ring
  have hstep (n:ℕ) (hn:y < n) :
      (1:ℝ)/(n:ℝ)^2 ≤ (1:ℝ)/((n:ℝ)-1)-1/(n:ℝ):=by
    have hn1:(1:ℝ)<n:=by exact_mod_cast (show 1<n by omega)
    have hid:(1:ℝ)/((n:ℝ)-1)-1/(n:ℝ) = 1/((n:ℝ)*((n:ℝ)-1)):=by
      field_simp [show (n:ℝ) ≠ 0 by linarith,show (n:ℝ)-1 ≠ 0 by linarith]
      ring
    rw [hid]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  let T:=S.image (fun n=>n-1)
  have hi:ğ (fun n:ℕ=>n-1) ↑S:=by
    intro n hn m hm he
    have:=hS n hn
    have:=hS m hm
    change n-1=m-1 at he
    omega
  have he:(∑ n ∈ S,((1:ℝ)/((n:ℝ)-1)-1/(n:ℝ))) =
      ∑ n ∈ T,((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1)):=by
    rw [𝕌 hi]
    apply 𝒡 rfl
    intro n hn
    rw [𝕵 (by have:=hS n hn; omega),𝓱]
    congr 2
    ring
  calc
    _ ≤ ∑ n ∈ S,((1:ℝ)/((n:ℝ)-1)-1/(n:ℝ)) := 𝒨 fun n hn=>hstep n (hS n hn)
    _ = _:=he
    _ ≤ ∑ n ∈ 𝔗 y (N+1),((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1)):=by
      apply 𝒼
      · intro m hm
        obtain ⟨n,hn,rfl⟩:=𝒱.mp hm
        have:=hS n hn
        have hsup:n ≤ N:=𝔪 (f:=id) hn
        simp only [𝓸]
        change y ≤ n-1 ∧ n-1<N+1
        omega
      · intro n hn _
        have hn0:(0:ℝ)<n:=by exact_mod_cast (hy.trans_le (𝓸.mp hn).1)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hn0 (by linarith))
    _ = 1/(y:ℝ)-1/(N+1:ℕ):=Xw
    _ ≤ _:=sub_le_self _ (by positivity)
theorem B9 {D y:ℕ} (hD:0 < D) (hy:1 < y)
    (S:Finset ℕ) (hS:∀ p ∈ S,𝒯 p ∧ y < p ∧ p ∣ D) :
    (∑ p ∈ S,(1:ℝ)/(p:ℝ)) ≤ 𝒜 D / ((y:ℝ)*𝒜 y):=by
  have hy0:(0:ℝ)<y:=by exact_mod_cast (show 0<y by omega)
  have hy1:(1:ℝ)<y:=by exact_mod_cast hy
  have WS:0 < 𝒜 (y:ℝ):=𝔍 hy1
  have hsub:S ⊆ D.primeFactors:=fun p hp =>
    𝓧.mpr ⟨(hS p hp).1,(hS p hp).2.2,hD.ne'⟩
  have hprod:(∏ p ∈ S,p) ≤ D:=𝕎 hD
    ((Finset.prod_dvd_prod_of_subset S D.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd D))
  have Vf:(0:ℝ) < ∏ p ∈ S,(p:ℝ):=𝔔 fun p hp=>by
    exact_mod_cast (hS p hp).1.pos
  have WT:(∑ p ∈ S,𝒜 (p:ℝ)) ≤ 𝒜 D:=by
    rw [← Ħ (s:=S) (f:=fun p:ℕ=>(p:ℝ))
      (fun p hp=>(ne_of_gt (by exact_mod_cast (hS p hp).1.pos:(0:ℝ)<p)))]
    exact 𝓋 Vf (by
      simpa only [𝔚] using (show ((∏ p ∈ S,p:ℕ):ℝ) ≤ (D:ℝ) by exact_mod_cast hprod))
  calc
    _ ≤ ∑ p ∈ S,𝒜 (p:ℝ) / ((y:ℝ)*𝒜 y):=by
      apply 𝒨
      intro p hp
      have hpy:(y:ℝ)≤p:=by exact_mod_cast (hS p hp).2.1.le
      have WV:=𝓋 hy0 hpy
      calc
        _ ≤ 1/(y:ℝ):=one_div_le_one_div_of_le hy0 hpy
        _ = 𝒜 (y:ℝ)/((y:ℝ)*𝒜 y):=by field_simp
        _ ≤ _:=div_le_div_of_nonneg_right WV (by positivity)
    _ = (∑ p ∈ S,𝒜 (p:ℝ))/((y:ℝ)*𝒜 y):=(𝓊 _ _ _).symm
    _ ≤ _:=div_le_div_of_nonneg_right WT (by positivity)
noncomputable def jV (H:Finset ℤ) (y:ℕ):ℝ :=
  2*((H.card:ℝ)^2*(2:ℝ)^H.card)/(y:ℝ) +
    4*(H.card:ℝ)*𝒜 (iw H)/((y:ℝ)*𝒜 y)
theorem Gb (H:Finset ℤ) {y:ℕ} (hy:1<y)
    (hys:2*H.card ≤ y) (S:Finset ℕ)
    (hS:∀ p ∈ S,𝒯 p ∧ y < p) :
    (∑ p ∈ S,|𝒜 (d5 H p)|) ≤ jV H y:=by
  classical
  let K:ℝ:=2*((H.card:ℝ)^2*(2:ℝ)^H.card)
  have hK:0≤K:=by dsimp [K]; positivity
  have hsum:(∑ p ∈ S,|𝒜 (d5 H p)|) ≤
      (∑ p ∈ S,K*(1/(p:ℝ)^2)) +
      ∑ p ∈ S.filter (fun p=>p ∣ iw H),4*(H.card:ℝ)*(1/(p:ℝ)):=by
    rw [𝒺,← 𝒻]
    apply 𝒨
    intro p hp
    by_cases hd:p ∣ iw H
    · simp only [hd,ite_true]
      have hh:=L6 H (hS p hp).1.two_le (hys.trans (hS p hp).2.le)
      calc
        _ ≤ 4*(H.card:ℝ)/(p:ℝ):=hh
        _ ≤ K*(1/(p:ℝ)^2) + 4*(H.card:ℝ)*(1/(p:ℝ)):=by
          have h0:0≤K*(1/(p:ℝ)^2):=by positivity
          simpa only [mul_one_div] using
            (le_add_of_nonneg_left h0:4*(H.card:ℝ)*(1/(p:ℝ)) ≤
              K*(1/(p:ℝ)^2) + 4*(H.card:ℝ)*(1/(p:ℝ)))
    · simp only [hd,ite_false,add_zero]
      simpa only [K,mul_one_div] using
        JQ H (hS p hp).1.two_le (hys.trans (hS p hp).2.le) hd
  have hinv:=CY (show 0<y by omega) (fun p hp=>(hS p hp).2)
  have hdiv:=B9 (Br H) hy
    (S.filter (fun p=>p ∣ iw H)) (by
      intro p hp
      obtain ⟨hpS,hd⟩:=𝒞.mp hp
      exact ⟨(hS p hpS).1,(hS p hpS).2,hd⟩)
  calc
    _ ≤ _:=hsum
    _ = K*(∑ p ∈ S,1/(p:ℝ)^2) +
        4*(H.card:ℝ)*(∑ p ∈ S.filter (fun p=>p ∣ iw H),1/(p:ℝ)):=by
      rw [𝒦,𝒦]
    _ ≤ K*(1/(y:ℝ)) + 4*(H.card:ℝ)*(𝒜 (iw H)/((y:ℝ)*𝒜 y)):=by
      exact add_le_add (mul_le_mul_of_nonneg_left hinv hK)
        (mul_le_mul_of_nonneg_left hdiv (by positivity))
    _ = _:=by unfold jV K; ring
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def gd (H:Finset ℤ) (y p:ℕ):ℝ :=
  if p.Prime ∧ y<p then d5 H p else 1
noncomputable def nW (H:Finset ℤ) (y:ℕ):ℝ :=
  ∏' p:ℕ,gd H y p
theorem zO (H:Finset ℤ) {y:ℕ} (hys:2*H.card ≤ y) (p:ℕ) :
    0 < gd H y p:=by
  unfold gd
  split_ifs with h
  · have hh:=Bv H h.1.two_le (hys.trans h.2.le)
    linarith
  · norm_num
theorem p7 (H:Finset ℤ) {y:ℕ} (hy:1<y)
    (hys:2*H.card ≤ y) :
    Summable (fun p:ℕ=>𝒜 (gd H y p)) ∧
    |∑' p:ℕ,𝒜 (gd H y p)| ≤ jV H y:=by
  have hfin (S:Finset ℕ) :
      (∑ p ∈ S,|𝒜 (gd H y p)|) ≤ jV H y:=by
    have hh:=Gb H hy hys (S.filter (fun p=>p.Prime ∧ y<p))
      (fun p hp=>(𝒞.mp hp).2)
    simpa only [𝒺,gd,apply_ite 𝒜,
      Real.log_one,apply_ite abs,abs_zero] using hh
  have hs:=summable_of_sum_le (fun p=>abs_nonneg (𝒜 (gd H y p))) hfin
  refine ⟨summable_abs_iff.mp hs,?_⟩
  calc
    _ ≤ ∑' p:ℕ,|𝒜 (gd H y p)|:=by
      simpa only [𝒭] using norm_tsum_le_tsum_norm (f:=fun p:ℕ=>𝒜 (gd H y p)) (by
        simpa only [𝒭] using hs)
    _ ≤ _:=hs.tsum_le_of_sum_le hfin
theorem CZ (H:Finset ℤ) {y:ℕ} (hy:1<y)
    (hys:2*H.card ≤ y) :
    0 < nW H y ∧ |𝒜 (nW H y)| ≤ jV H y:=by
  have hs:=p7 H hy hys
  have he:nW H y = 𝒤 (∑' p:ℕ,𝒜 (gd H y p)) :=
    (Real.rexp_tsum_eq_tprod (zO H hys) hs.1).symm
  rw [he,𝖏]
  exact ⟨𝓑 _,hs.2⟩
theorem QX (H:Finset ℤ) {y:ℕ} (hy:1<y)
    (hys:2*H.card ≤ y) (oA:jV H y ≤ 1) :
    |nW H y - 1| ≤ 2*jV H y:=by
  obtain ⟨hpos,hlog⟩:=CZ H hy hys
  have he:=Real.abs_exp_sub_one_le (hlog.trans oA)
  rw [𝔶 hpos] at he
  exact he.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
theorem vG (H:Finset ℤ) {y:ℕ} (hy:1<y)
    (hys:2*H.card ≤ y) :
    g9 H = qH H y * nW H y:=by
  classical
  let head:ℕ → ℝ:=fun p=>if p ∈ 𝓢 y then d5 H p else 1
  have hh:HasProd head (qH H y):=by
    have hh:HasProd head (∏ p ∈ 𝓢 y,head p) :=
      hasProd_prod_of_ne_finset_one (s:=𝓢 y) (f:=head)
      (fun p hp=>if_neg hp)
    simpa only [head,qH,Finset.prod_ite_mem,Finset.inter_self] using hh
  have ht:=Real.hasProd_of_hasSum_log (zO H hys)
    (p7 H hy hys).1.hasSum
  have hp:(fun p=>head p * gd H y p) =
      (fun p:ℕ=>if p.Prime then d5 H p else 1):=by
    funext p
    simp only [head,gd,𝓻]
    split_ifs <;> first | omega | simp_all
  have htt:HasProd (gd H y) (nW H y):=by
    simpa only [nW,← ht.tprod_eq] using ht
  have Tz:=hh.mul htt
  rw [hp] at Tz
  simpa only [g9,𝒠.tprod_eq_tprod_ite] using Tz.tprod_eq
noncomputable def j7 {s q:ℕ} [NeZero q] (a:Fin s → ZMod q):ℝ :=
  ∑ x:ZMod q,∏ i:Fin s,if IsUnit (x-a i) then (1:ℝ) else 0
noncomputable def dV {s q:ℕ} [NeZero q] (a:Fin s → ZMod q):ℝ :=
  ((q:ℝ)/q.totient)^s * j7 a / q
theorem QY (q:ℕ) [NeZero q] :
    (∑ x:ZMod q,if IsUnit x then (1:ℝ) else 0) = (q.totient:ℝ):=by
  classical
  have he:(𝒝.filter fun x:ZMod q=>IsUnit x) =
      𝒝.image (fun x:(ZMod q)ˣ=>(x:ZMod q)):=by
    ext x
    simp only [𝒞,𝒥,true_and,𝒱]
    change IsUnit x ↔ ∃ u:(ZMod q)ˣ,(u:ZMod q) = x
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨u,hu⟩
    · rintro ⟨u,rfl⟩
      exact u.isUnit
  simp only [← 𝒺,𝓂,nsmul_eq_mul,mul_one,he]
  rw [𝓘 _ Units.val_injective,𝓁,
    ZMod.card_units_eq_totient]
theorem IQ {q:ℕ} [NeZero q] (x:ZMod q) :
    (∑ a:ZMod q,if IsUnit (x-a) then (1:ℝ) else 0) = (q.totient:ℝ):=by
  classical
  have hh:=(Equiv.subLeft x).sum_comp (fun a:ZMod q=>if IsUnit a then (1:ℝ) else 0)
  exact hh.trans (QY q)
theorem Sd (s q:ℕ) [NeZero q] :
    (∑ a:Fin s → ZMod q,j7 a) = (q:ℝ)*(q.totient:ℝ)^s:=by
  classical
  unfold j7
  rw [𝓏]
  have hf (x:ZMod q) :
      (∑ a:Fin s → ZMod q,∏ i:Fin s,if IsUnit (x-a i) then (1:ℝ) else 0) =
      (q.totient:ℝ)^s:=by
    calc
      _ = ∏ _i:Fin s,∑ b:ZMod q,if IsUnit (x-b) then (1:ℝ) else 0 :=
        (𝕭 (fun (_i:Fin s) (b:ZMod q) =>
          if IsUnit (x-b) then (1:ℝ) else 0)).symm
      _ = _:=by simp only [IQ,𝔣,𝓁,𝓆]
  simp_rw [hf]
  simp
theorem JR (s q:ℕ) [NeZero q] :
    (∑ a:Fin s → ZMod q,dV a) = (q:ℝ)^s:=by
  classical
  have hq:(q:ℝ) ≠ 0:=by exact_mod_cast NeZero.ne q
  have ht:(q.totient:ℝ) ≠ 0:=by
    exact_mod_cast (𝖁.mpr (NeZero.pos q)).ne'
  unfold dV
  rw [← 𝓊,← 𝒦,Sd]
  rw [div_pow]
  field_simp
theorem Se {s m n:ℕ} [NeZero m] [NeZero n]
    (hcop:m.Coprime n) (a:Fin s → ZMod (m*n)) :
    j7 a =
      j7 (fun i=>(𝔊 hcop (a i)).1) *
      j7 (fun i=>(𝔊 hcop (a i)).2):=by
  classical
  let e:=𝔊 hcop
  have hu (y:ZMod (m*n)):IsUnit y ↔ IsUnit (e y):=by
    constructor
    · intro hy
      exact hy.map e.toMonoidHom
    · intro hy
      have hh:=hy.map e.symm.toMonoidHom
      change IsUnit (e.symm (e y)) at hh
      simpa only [e.symm_apply_apply] using hh
  have hi (x:ZMod (m*n)) (i:Fin s) :
      (if IsUnit (x-a i) then (1:ℝ) else 0) =
      (if IsUnit ((e x).1-(e (a i)).1) then (1:ℝ) else 0) *
      (if IsUnit ((e x).2-(e (a i)).2) then (1:ℝ) else 0):=by
    simp only [hu,e.map_sub,Prod.isUnit_iff,Prod.fst_sub,Prod.snd_sub]
    split_ifs <;> first | omega | simp_all
  unfold j7
  simp_rw [hi,𝓒]
  have he:=e.toEquiv.sum_comp (fun x:ZMod m × ZMod n =>
      (∏ i:Fin s,if IsUnit (x.1-(e (a i)).1) then (1:ℝ) else 0) *
      (∏ i:Fin s,if IsUnit (x.2-(e (a i)).2) then (1:ℝ) else 0))
  change _ = _ at he
  calc
    _ = ∑ x:ZMod m × ZMod n,
      (∏ i:Fin s,if IsUnit (x.1-(e (a i)).1) then (1:ℝ) else 0) *
      (∏ i:Fin s,if IsUnit (x.2-(e (a i)).2) then (1:ℝ) else 0):=he
    _ = _:=by
      rw [𝓫]
      exact (ń
        (fun x:ZMod m=>∏ i:Fin s,if IsUnit (x-(e (a i)).1) then (1:ℝ) else 0)
        (fun x:ZMod n=>∏ i:Fin s,if IsUnit (x-(e (a i)).2) then (1:ℝ) else 0)).symm
theorem JT {s m n:ℕ} [NeZero m] [NeZero n]
    (hcop:m.Coprime n) (a:Fin s → ZMod (m*n)) :
    dV a =
      dV (fun i=>(𝔊 hcop (a i)).1) *
      dV (fun i=>(𝔊 hcop (a i)).2):=by
  rw [dV,Se hcop,Nat.totient_mul hcop]
  simp only [dV,𝔃,mul_div_mul_comm,mul_pow]
  ring
theorem Ru (s:ℕ) (P:Fin s → Prop) [DecidablePred P] :
    (∏ i:Fin s,if P i then (1:ℝ) else 0) = if ∀ i,P i then 1 else 0:=by
  classical
  by_cases h:∀ i,P i
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i,hi⟩:=not_forall.mp h
    exact Finset.prod_eq_zero (𝒥 i) (if_neg hi)
theorem Rw {s p:ℕ} [NeZero p] (hp:𝒯 p) (a:Fin s → ZMod p) :
    j7 a = (p:ℝ) - (𝒝.image a).card:=by
  classical
  let:Fact p.Prime:=⟨hp⟩
  have he:(𝒝.filter fun x:ZMod p=>∀ i,x ≠ a i) = 𝒝 \ 𝒝.image a:=by
    ext x
    simp [eq_comm]
  unfold j7
  simp_rw [isUnit_iff_ne_zero,sub_ne_zero,Ru]
  simp only [← 𝒺,𝓂,nsmul_eq_mul,mul_one,he]
  rw [Finset.card_sdiff_of_subset (𝔹 _),𝕵]
  · simp [ZMod.card]
  · exact 𝓳 (𝔹 _)
theorem Gd {s p:ℕ} [NeZero p] (hp:𝒯 p) (a:Fin s → ZMod p) :
    dV a =
      (1 - ((𝒝.image a).card:ℝ)/(p:ℝ)) / (1-1/(p:ℝ))^s:=by
  classical
  have hp0:(p:ℝ) ≠ 0:=by exact_mod_cast hp.ne_zero
  have hp1:(p:ℝ)-1 ≠ 0:=sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  rw [dV,Rw hp,Nat.totient_prime hp]
  rw [𝕵 hp.one_le,𝓱]
  have hd:(1:ℝ)-1/p = ((p:ℝ)-1)/p:=by field_simp
  rw [hd]
  simp only [div_pow]
  field_simp
noncomputable def gR {s:ℕ} (a:Fin s → ℤ) (q:ℕ):ℝ :=
  if h:q=0 then 0 else
    let _:NeZero q:=⟨h⟩
    dV (fun i=>(a i:ZMod q))
theorem nD {s q:ℕ} [NeZero q] (a:Fin s → ℤ) :
    gR a q = dV (fun i=>(a i:ZMod q)):=by
  simp only [gR,dif_neg (NeZero.ne q)]
theorem Sh {s m n:ℕ} [NeZero m] [NeZero n]
    (hcop:m.Coprime n) (a:Fin s → ℤ) :
    gR a (m*n) = gR a m * gR a n:=by
  simp only [nD]
  rw [JT hcop]
  simp only [map_intCast,Prod.fst_intCast,Prod.snd_intCast]
theorem Sj {s:ℕ} (a:Fin s → ℤ):gR a 1 = 1:=by
  classical
  have hu (x:ZMod 1):IsUnit x:=by
    convert isUnit_one (M:=ZMod 1) using 1
    exact Subsingleton.elim _ _
  simp only [nD,dV,j7,hu,ite_true]
  simp
theorem Qt {s:ℕ} (a:Fin s → ℤ) (P:Finset ℕ)
    (hP:∀ p ∈ P,𝒯 p) :
    gR a (∏ p ∈ P,p) = ∏ p ∈ P,gR a p:=by
  classical
  induction P using 𝔀 with
  | empty=>simp [Sj]
  | @insert p P hp ih =>
    have hpP:=hP p (𝓗 p P)
    have hP' (q) (hq:q ∈ P):=hP q (𝓐 hq)
    let hp0:NeZero p:=⟨hpP.ne_zero⟩
    let TK:NeZero (∏ q ∈ P,q):=⟨𝖅.mpr
      (fun q hq=>(hP' q hq).ne_zero)⟩
    have hc:p.Coprime (∏ q ∈ P,q):=𝓦.prod_right fun q hq=>by
      apply hpP.coprime_iff_not_dvd.mpr
      intro hd
      have he:=((hP' q hq).dvd_iff_eq hpP.ne_one).mp hd
      exact hp (he.symm ▸ hq)
    simp only [𝔺 hp]
    rw [Sh hc,ih hP']
theorem Gh {s q:ℕ} [NeZero q] (a:Fin s → ZMod q) :
    0 ≤ j7 a:=by
  unfold j7
  positivity
theorem SX {s q:ℕ} [NeZero q] (a:Fin s → ZMod q) :
    j7 a ≤ (q:ℝ):=by
  classical
  calc
    _ ≤ ∑ _x:ZMod q,(1:ℝ):=by
      unfold j7
      apply 𝒨
      intro x _
      exact 𝖞 (fun _ _=>by positivity) (fun _ _=>by split_ifs <;> norm_num)
    _ = _:=by simp
theorem nF {s q:ℕ} [NeZero q] (a:Fin s → ZMod q) :
    0 ≤ dV a :=
  div_nonneg (mul_nonneg (by positivity) (Gh a)) (𝒲 _)
theorem KX {s q:ℕ} [NeZero q] (a:Fin s → ZMod q) :
    dV a ≤ (q:ℝ)^s:=by
  have hq:(0:ℝ)<q:=by exact_mod_cast NeZero.pos q
  have ht:(1:ℝ) ≤ q.totient:=by exact_mod_cast 𝖁.mpr (NeZero.pos q)
  have hdiv:(q:ℝ)/q.totient ≤ q:=(div_le_self hq.le ht)
  unfold dV
  calc
    _ ≤ (q:ℝ)^s * q / q:=div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hdiv s) (SX a)
        (Gh a) (by positivity)) hq.le
    _ = _:=mul_div_cancel_right₀ _ hq.ne'
theorem JX (H:Finset ℤ) {q:ℕ} [NeZero q] :
    g7 H q = (H.image fun a:ℤ=>(a:ZMod q)).card:=by
  classical
  have he:(H.image fun a=>a % (q:ℤ)).image (fun a:ℤ=>(a:ZMod q)) =
      H.image (fun a:ℤ=>(a:ZMod q)):=by
    rw [𝔾]
    congr 1
    funext a
    exact ZMod.intCast_mod a q
  rw [← he]
  symm
  apply 𝔿
  intro a ha b hb heq
  obtain ⟨a',_,rfl⟩:=𝒱.mp ha
  obtain ⟨b',_,rfl⟩:=𝒱.mp hb
  have hh:=(ZMod.intCast_eq_intCast_iff _ _ q).mp heq
  change (a' % (q:ℤ)) % (q:ℤ) = (b' % (q:ℤ)) % (q:ℤ) at hh
  simpa only [Int.emod_emod] using hh
theorem O4 {s p:ℕ} (hp:𝒯 p) (a:Fin s → ℤ)
    (ha:𝒢 a) :
    gR a p = d5 (𝒝.image a) p:=by
  let:NeZero p:=⟨hp.ne_zero⟩
  rw [nD,Gd hp,d5,
    JX,𝔾, 𝓘 _ ha,𝓁,𝓆]
  rfl
theorem KY {s y:ℕ} (a:Fin s → ℤ) (ha:𝒢 a) :
    gR a (∏ p ∈ 𝓢 y,p) = qH (𝒝.image a) y:=by
  rw [Qt a _ (fun p hp=>(𝓻.mp hp).2)]
  exact 𝓄 rfl fun p hp=>O4 (𝓻.mp hp).2 a ha
def vZ (h q c:ℕ):Finset ℕ:=(𝓴 h).filter fun n=>n%q=c
theorem K3 (h:ℕ) {q c:ℕ} (hq:0<q) (hc:c<q) :
    h/q ≤ (vZ h q c).card ∧ (vZ h q c).card ≤ h/q+1:=by
  have hlo:(𝓴 (h/q)).card ≤ (vZ h q c).card:=by
    apply 𝓜 (fun k=>q*k+c)
    · intro k hk
      have hh:=𝔕 q (Nat.succ_le_of_lt (𝓖.mp hk))
      have hh':q*k+q ≤ q*(h/q):=by simpa only [Nat.mul_succ] using hh
      refine 𝒞.mpr ⟨𝓖.mpr (by
        change q*k+c<h
        have hd:q*(h/q) ≤ h:=by simpa only [𝔑] using 𝕠 h q
        omega),?_⟩
      simp only [𝕿,Nat.mul_mod_right,zero_add,𝓺 hc]
    · intro k _ l _ heq
      exact 𝖇 hq (Ă heq)
  have hup:(vZ h q c).card ≤ (𝓴 (h/q+1)).card:=by
    apply 𝓜 (fun n=>n/q)
    · intro n hn
      have hh:n/q ≤ h/q:=𝔰 (𝓖.mp (𝒞.mp hn).1).le
      exact 𝓖.mpr (by dsimp only; omega)
    · intro n hn m hm heq
      have WX:=(𝒞.mp hn).2
      have WZ:=(𝒞.mp hm).2
      have Wj:=𝓭 n q
      have Wk:=𝓭 m q
      change n/q=m/q at heq
      rw [heq,WX] at Wj
      rw [WZ] at Wk
      omega
  simpa only [Finset.card_range] using And.intro hlo hup
noncomputable def tO (a:ℤ) (h q:ℕ) [NeZero q] (r:ZMod q):Finset (Fin h) :=
  𝒝.filter fun n=>(a:ZMod q)+(n:ℕ)=r
theorem w8 (a:ℤ) (h q:ℕ) [NeZero q] (r:ZMod q) :
    h/q ≤ (tO a h q r).card ∧ (tO a h q r).card ≤ h/q+1:=by
  classical
  have hpred (n:ℕ):(a:ZMod q)+(n:ZMod q)=r ↔ n%q=(r-(a:ZMod q)).val:=by
    rw [← eq_sub_iff_add_eq']
    constructor
    · intro he
      simpa only [Č] using congrArg ZMod.val he
    · intro he
      apply ZMod.val_injective q
      simpa only [Č] using he
  have hc:(tO a h q r).card = (vZ h q (r-(a:ZMod q)).val).card:=by
    apply Finset.card_bij (fun (n:Fin h) _=>(n:ℕ))
    · intro n hn
      refine 𝒞.mpr ⟨𝓖.mpr n.isLt,?_⟩
      exact (hpred n).mp (𝒞.mp hn).2
    · intro n _ m _ he
      exact Fin.ext he
    · intro n hn
      obtain ⟨hn,hmod⟩:=𝒞.mp hn
      refine ⟨⟨n,𝓖.mp hn⟩,?_,rfl⟩
      exact 𝒞.mpr ⟨𝒥 _,(hpred n).mpr hmod⟩
  rw [hc]
  exact K3 h (NeZero.pos q) (ZMod.val_lt _)
noncomputable def jM {s h q:ℕ} (a:Fin s → ℤ) (n:Fin s → Fin h):Fin s → ZMod q :=
  fun i=>(a i:ZMod q)+(n i:ℕ)
theorem L7 {s h q:ℕ} [NeZero q] (a:Fin s → ℤ) (r:Fin s → ZMod q) :
    (𝒝.filter fun n:Fin s → Fin h=>jM a n = r).card =
      ∏ i:Fin s,(tO (a i) h q (r i)).card:=by
  classical
  have he:(𝒝.filter fun n:Fin s → Fin h=>jM a n = r) = 𝓥 (fun i=>tO (a i) h q (r i)):=by
    ext n
    simp only [𝒞,𝒥,true_and,𝒰,
      tO,funext_iff,jM]
  rw [he,ň]
theorem L9 {s h q:ℕ} [NeZero q] (a:Fin s → ℤ)
    (f:(Fin s → ZMod q) → ℝ) (hf:∀ r,0≤f r) :
    ((h/q:ℕ):ℝ)^s * (∑ r,f r) ≤ (∑ n:Fin s → Fin h,f (jM a n)) ∧
    (∑ n:Fin s → Fin h,f (jM a n)) ≤ ((h/q+1:ℕ):ℝ)^s * (∑ r,f r):=by
  classical
  have he:(∑ n:Fin s → Fin h,f (jM a n)) =
      ∑ r:Fin s → ZMod q,
        ((𝒝.filter fun n:Fin s → Fin h=>jM a n = r).card:ℝ) * f r:=by
    rw [← Finset.sum_fiberwise 𝒝 (jM (q:=q) a) (fun n=>f (jM a n))]
    apply 𝒡 rfl
    intro r _
    calc
      _ = ∑ _n ∈ 𝒝.filter (fun n:Fin s → Fin h=>jM a n = r),f r:=by
        apply 𝒡 rfl
        intro n hn
        rw [(𝒞.mp hn).2]
      _ = _:=by simp
  rw [he]
  have hcard (r:Fin s → ZMod q):((h/q:ℕ):ℝ)^s ≤
      ((𝒝.filter fun n:Fin s → Fin h=>jM a n = r).card:ℝ) ∧
      ((𝒝.filter fun n:Fin s → Fin h=>jM a n = r).card:ℝ) ≤
        ((h/q+1:ℕ):ℝ)^s:=by
    rw [L7,𝔚]
    constructor
    · calc
        _ = ∏ _i:Fin s,((h/q:ℕ):ℝ):=by simp
        _ ≤ _:=𝓪 (fun _ _=>by positivity) fun i _=>by
          exact_mod_cast (w8 (a i) h q (r i)).1
    · calc
        _ ≤ ∏ _i:Fin s,((h/q+1:ℕ):ℝ) := 𝓪 (fun _ _=>by positivity) fun i _=>by
            exact_mod_cast (w8 (a i) h q (r i)).2
        _ = _:=by simp
  simp only [𝒦]
  exact ⟨𝒨 fun r _=>mul_le_mul_of_nonneg_right (hcard r).1 (hf r), 𝒨 fun r _=>mul_le_mul_of_nonneg_right (hcard r).2 (hf r)⟩
def cw {s h:ℕ} (a:Fin s → ℤ) (n:Fin s → Fin h):Fin s → ℤ :=
  fun i=>a i + (n i:ℕ)
theorem K4 {s h:ℕ} (a:Fin s → ℤ) {i j:Fin s} (hij:i≠j) :
    (𝒝.filter fun n:Fin s → Fin h=>cw a n i = cw a n j).card ≤
      h^(s-1):=by
  classical
  have hc:𝒣 {k:Fin s // k ≠ j} = s-1:=by
    rw [Ň]
    simp
  calc
    _ ≤ (𝒝:Finset ({k:Fin s // k ≠ j} → Fin h)).card:=by
      apply 𝓜 (fun n k=>n k.val)
      · intro n _
        exact 𝒥 _
      · intro n hn m hm he
        have hi:=congrFun he ⟨i,hij⟩
        have hn':=(𝒞.mp hn).2
        have hm':=(𝒞.mp hm).2
        funext k
        by_cases hk:k=j
        · subst k
          unfold cw at hn' hm'
          have hci:(n i:ℕ)=(m i:ℕ):=congrArg Fin.val hi
          apply Fin.ext
          omega
        · exact congrFun he ⟨k,hk⟩
    _ = _:=by simp only [𝓁,𝕮,𝓆,hc]
theorem IT {s h:ℕ} (a:Fin s → ℤ) :
    (𝒝.filter fun n:Fin s → Fin h=>¬ 𝒢 (cw a n)).card ≤
      s^2 * h^(s-1):=by
  classical
  let pairs:Finset (Fin s × Fin s):=𝒝.filter fun ij=>ij.1 ≠ ij.2
  let bad (ij:Fin s × Fin s):=𝒝.filter fun n:Fin s → Fin h =>
    cw a n ij.1 = cw a n ij.2
  have hsub:(𝒝.filter fun n:Fin s → Fin h=>¬ 𝒢 (cw a n)) ⊆
      pairs.biUnion bad:=by
    intro n hn
    have hni:=(𝒞.mp hn).2
    simp only [𝒢,not_forall] at hni
    obtain ⟨i,j,he,hne⟩:=hni
    exact 𝔙.mpr ⟨(i,j),𝒞.mpr ⟨𝒥 _,hne⟩,
      𝒞.mpr ⟨𝒥 _,he⟩⟩
  calc
    _ ≤ (pairs.biUnion bad).card:=𝓳 hsub
    _ ≤ pairs.card * h^(s-1):=Finset.card_biUnion_le_card_mul pairs bad _ fun ij hij =>
      K4 a (𝒞.mp hij).2
    _ ≤ s^2 * h^(s-1):=Nat.mul_le_mul_right _ (by
      calc
        pairs.card ≤ (𝒝:Finset (Fin s × Fin s)).card:=𝖌 _ _
        _ = _:=by simp [pow_two])
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def aW {s h:ℕ} (a:Fin s → ℤ):Finset (Fin s → Fin h) :=
  𝒝.filter fun n=>𝒢 (cw a n)
noncomputable def lV {s h:ℕ} (a:Fin s → ℤ) (q:ℕ):ℝ :=
  (∑ n:Fin s → Fin h,gR (cw a n) q)/(h:ℝ)^s
noncomputable def fO {s h:ℕ} (a:Fin s → ℤ) (q:ℕ):ℝ :=
  (∑ n ∈ aW (h:=h) a,gR (cw a n) q)/(h:ℝ)^s
noncomputable def i9 {s h:ℕ} (a:Fin s → ℤ):ℝ :=
  (∑ n ∈ aW (h:=h) a,g9 (𝒝.image (cw a n)))/(h:ℝ)^s
theorem O5 {s h q:ℕ} [NeZero q] (a:Fin s → ℤ) (n:Fin s → Fin h) :
    gR (cw a n) q = dV (jM (q:=q) a n):=by
  rw [nD]
  congr 1
  funext i
  simp only [cw,jM,Int.cast_add,Int.cast_natCast]
theorem w9 {s h q:ℕ} [NeZero q] (hh:0<h) (hq:q≤h)
    (a:Fin s → ℤ) :
    (1-(q:ℝ)/h)^s ≤ lV (h:=h) a q ∧
    lV (h:=h) a q ≤ (1+(q:ℝ)/h)^s:=by
  have Sl:(0:ℝ)<h:=by exact_mod_cast hh
  have S8:(q:ℝ)≤h:=by exact_mod_cast hq
  have hdiv:((h/q:ℕ):ℝ)*(q:ℝ) ≤ h:=by exact_mod_cast 𝕠 h q
  have hfloor:(h:ℝ)-(q:ℝ) ≤ ((h/q:ℕ):ℝ)*(q:ℝ):=by
    have he:=𝓭 h q
    have hm:=𝔜 h (NeZero.pos q)
    have heR:((h/q:ℕ):ℝ)*(q:ℝ)+(h%q:ℕ)=h:=by
      exact_mod_cast (by simpa only [𝔑] using he:h/q*q+h%q=h)
    have hmR:((h%q:ℕ):ℝ)<q:=by exact_mod_cast hm
    linarith
  have hb:=L9 (h:=h) a (@dV s q _) nF
  rw [JR] at hb
  simp_rw [← O5] at hb
  unfold lV
  constructor
  · calc
      _ = ((h:ℝ)-(q:ℝ))^s/(h:ℝ)^s:=by rw [← div_pow]; congr 1; field_simp
      _ ≤ (((h/q:ℕ):ℝ)*(q:ℝ))^s/(h:ℝ)^s:=div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr S8) hfloor s) (by positivity)
      _ ≤ _:=by rw [mul_pow]; exact div_le_div_of_nonneg_right hb.1 (by positivity)
  · calc
      _ ≤ (((h/q+1:ℕ):ℝ)*(q:ℝ))^s/(h:ℝ)^s:=by
        rw [mul_pow]; exact div_le_div_of_nonneg_right hb.2 (by positivity)
      _ ≤ ((h:ℝ)+(q:ℝ))^s/(h:ℝ)^s:=div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) s) (by positivity)
      _ = _:=by rw [← div_pow]; congr 1; field_simp
theorem r7 {s h q:ℕ} [NeZero q] (a:Fin s → ℤ) :
    fO (h:=h) a q ≤ lV (h:=h) a q:=by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply 𝒼 (𝕖 _ _)
  intro n _ _
  rw [nD]
  exact nF _
theorem AH {s h q:ℕ} [NeZero q] (hh:0<h)
    (a:Fin s → ℤ) :
    lV (h:=h) a q - fO (h:=h) a q ≤
      (s:ℝ)^2*(q:ℝ)^s/(h:ℝ):=by
  classical
  by_cases hs:s=0
  · subst s
    have hall:aW (h:=h) a = 𝒝:=by
      ext n
      simp [aW,𝒢]
    simp [lV,fO,hall]
  have Sl:(0:ℝ)<h:=by exact_mod_cast hh
  have hsum:=Finset.sum_filter_add_sum_filter_not (𝒝:Finset (Fin s → Fin h))
    (fun n=>𝒢 (cw a n)) (fun n=>gR (cw a n) q)
  have hb:(∑ n ∈ 𝒝.filter (fun n:Fin s → Fin h=>¬𝒢 (cw a n)),
      gR (cw a n) q) ≤ (s:ℝ)^2*(h:ℝ)^(s-1)*(q:ℝ)^s:=by
    calc
      _ ≤ ((𝒝.filter fun n:Fin s → Fin h=>¬𝒢 (cw a n)).card:ℝ) *
          (q:ℝ)^s:=by
        simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ ((q:ℝ)^s) (fun n _=>by
          rw [nD]
          exact KX _)
      _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast IT (h:=h) a)
        (by positivity)
  unfold lV fO aW
  rw [← sub_div]
  calc
    _ ≤ ((s:ℝ)^2*(h:ℝ)^(s-1)*(q:ℝ)^s)/(h:ℝ)^s:=by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [hsum]
    _ = _:=by
      have hp:(h:ℝ)^s=(h:ℝ)^(s-1)*(h:ℝ):=by
        rw [← pow_succ]; congr 1; omega
      rw [hp]
      field_simp
noncomputable def j9 (s h q:ℕ):ℝ :=
  |(1-(q:ℝ)/h)^s-1| + |(1+(q:ℝ)/h)^s-1| + (s:ℝ)^2*(q:ℝ)^s/h
theorem C4 {s h q:ℕ} [NeZero q] (hh:0<h) (hq:q≤h)
    (a:Fin s → ℤ) :
    |fO (h:=h) a q-1| ≤ j9 s h q:=by
  have hb:=w9 hh hq a
  have hd:=AH (q:=q) hh a
  have hle:=r7 (q:=q) (h:=h) a
  unfold j9
  apply abs_le.mpr
  constructor
  · have hl:=neg_abs_le ((1-(q:ℝ)/h)^s-1)
    have hpos:=abs_nonneg ((1+(q:ℝ)/h)^s-1)
    linarith
  · have hu:=le_abs_self ((1+(q:ℝ)/h)^s-1)
    have hpos:=abs_nonneg ((1-(q:ℝ)/h)^s-1)
    have hnn:0≤(s:ℝ)^2*(q:ℝ)^s/h:=by positivity
    linarith
noncomputable def dH (s M y:ℕ):ℝ :=
  2*((s:ℝ)^2*(2:ℝ)^s)/(y:ℝ) +
    4*(s:ℝ)*((s*(s-1):ℕ):ℝ)*𝒜 M/((y:ℝ)*𝒜 y)
theorem EK {s M y:ℕ} (a:Fin s → ℤ)
    (ha:𝒢 a) (hy:1<y)
    (hd:∀ i j,(a i-a j).natAbs ≤ M) :
    jV (𝒝.image a) y ≤ dH s M y:=by
  have hc:(𝒝.image a).card=s:=by
    rw [𝓘 _ ha,𝓁,𝓆]
  have hb:=O2 (𝒝.image a) (M:=M) (by
    intro x hx z hz
    obtain ⟨i,_,rfl⟩:=𝒱.mp hx
    obtain ⟨j,_,rfl⟩:=𝒱.mp hz
    exact hd i j)
  rw [hc] at hb
  have hl:𝒜 (iw (𝒝.image a)) ≤
      ((s*(s-1):ℕ):ℝ)*𝒜 M:=by
    rw [← 𝖍]
    apply 𝓋
    · exact_mod_cast Br (𝒝.image a)
    · exact_mod_cast hb
  unfold jV dH
  rw [hc]
  apply add_le_add le_rfl
  calc
    _ ≤ 4*(s:ℝ)*(((s*(s-1):ℕ):ℝ)*𝒜 M)/((y:ℝ)*𝒜 y) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity))
        (mul_nonneg (by positivity) (𝒬 (by exact_mod_cast (show 1≤y by omega))))
    _ = _:=by ring
def nI {s h:ℕ} (a:Fin s → ℤ) (M:ℕ):Prop :=
  ∀ (n:Fin s → Fin h) i j,(cw a n i-cw a n j).natAbs ≤ M
theorem Cc (s:ℕ) {M y:ℕ} (hM:0<M) (hy:1<y) :
    0 ≤ dH s M y:=by
  have Yp:0≤𝒜 (M:ℝ):=𝒬 (by exact_mod_cast hM)
  have WS:0≤𝒜 (y:ℝ):=𝒬 (by exact_mod_cast (show 1≤y by omega))
  unfold dH
  positivity
theorem C7 {s h M y:ℕ} (a:Fin s → ℤ)
    (hy:1<y) (hys:2*s≤y) (hd:nI (h:=h) a M)
    (hB:dH s M y≤1) :
    |i9 (h:=h) a-fO (h:=h) a (primorial y)| ≤
      2*dH s M y*fO (h:=h) a (primorial y):=by
  classical
  let:NeZero (primorial y):=⟨(primorial_pos y).ne'⟩
  have hpoint (n:Fin s → Fin h) (hn:n∈aW a) :
      |g9 (𝒝.image (cw a n))-gR (cw a n) (primorial y)| ≤
      2*dH s M y*gR (cw a n) (primorial y):=by
    have hi:=(𝒞.mp hn).2
    have hc:(𝒝.image (cw a n)).card=s:=by
      rw [𝓘 _ hi,𝓁,𝓆]
    have hut:=EK (cw a n) hi hy (hd n)
    have ht:=QX (𝒝.image (cw a n)) hy (by simpa only [hc] using hys)
      (hut.trans hB)
    have hp:0 ≤ gR (cw a n) (primorial y):=by
      rw [nD]
      exact nF _
    rw [vG _ hy (by simpa only [hc] using hys),
      ← KY _ hi,← primorial_eq_prod_primesLE]
    calc
      _ = gR (cw a n) (primorial y)*|nW (𝒝.image (cw a n)) y-1|:=by
        rw [← mul_sub_one,abs_mul,abs_of_nonneg hp]
      _ ≤ gR (cw a n) (primorial y)*(2*dH s M y) :=
        mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hut (by norm_num))) hp
      _ = _:=by ring
  unfold i9 fO
  rw [← sub_div,abs_div,abs_of_nonneg (by positivity:0≤(h:ℝ)^s),← 𝓈]
  calc
    _ ≤ (∑ n ∈ aW a,|g9 (𝒝.image (cw a n))-
        gR (cw a n) (primorial y)|)/(h:ℝ)^s :=
      div_le_div_of_nonneg_right (𝕄 _ _) (by positivity)
    _ ≤ (∑ n ∈ aW a,2*dH s M y*
        gR (cw a n) (primorial y))/(h:ℝ)^s :=
      div_le_div_of_nonneg_right (𝒨 hpoint) (by positivity)
    _ = _:=by rw [← 𝒦]; ring
theorem Oe {s h M y:ℕ} (a:Fin s → ℤ) (hh:0<h)
    (hM:0<M) (hy:1<y) (hys:2*s≤y) (hd:nI (h:=h) a M)
    (hB:dH s M y≤1) (hq:primorial y≤h) :
    |i9 (h:=h) a-1| ≤ j9 s h (primorial y) +
      2*dH s M y*(1+(primorial y:ℝ)/h)^s:=by
  let:NeZero (primorial y):=⟨(primorial_pos y).ne'⟩
  have hb:=Cc s hM hy
  calc
    _ ≤ |i9 (h:=h) a-fO (h:=h) a (primorial y)| +
        |fO (h:=h) a (primorial y)-1|:=abs_sub_le _ _ _
    _ ≤ 2*dH s M y*fO (h:=h) a (primorial y) +
        j9 s h (primorial y):=add_le_add
      (C7 a hy hys hd hB) (C4 hh hq a)
    _ ≤ 2*dH s M y*(1+(primorial y:ℝ)/h)^s +
        j9 s h (primorial y):=add_le_add_left
      (mul_le_mul_of_nonneg_left ((r7 (q:=primorial y) a).trans (w9 hh hq a).2)
        (show 0 ≤ 2*dH s M y from mul_nonneg (by norm_num) hb)) _
    _ = _:=by ring
noncomputable def jC (s:ℕ):ℝ:=2*((s:ℝ)+1)*𝒜 4
noncomputable def e8 (s h:ℕ):ℕ:=⌊𝒜 h/jC s⌋₊
theorem lA (s:ℕ):0<jC s:=by
  unfold jC
  positivity
theorem nQ (s:ℕ):Tendsto (e8 s) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Tendsto.atTop_div_const (lA s)
    (𝒸.comp tendsto_natCast_atTop_atTop))
theorem EO (s:ℕ) :
    Tendsto (fun h:ℕ=>(e8 s h:ℝ)/𝒜 h) atTop (𝓝 (1/jC s)):=by
  have hh:=(tendsto_nat_floor_mul_div_atTop (a:=1/jC s)
    (one_div_nonneg.mpr (lA s).le)).comp
    (𝒸.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  simpa only [e8,one_div_mul_eq_div,𝒷] using hh
theorem C8 (s:ℕ) :
    Tendsto (fun h:ℕ=>𝒜 h/(e8 s h:ℝ)) atTop (𝓝 (jC s)):=by
  simpa only [inv_div,one_div,inv_inv] using (EO s).inv₀
    (one_div_ne_zero (lA s).ne')
theorem v7 (s:ℕ) {h:ℕ} (hh:0<h) :
    (primorial (e8 s h):ℝ)^(s+1) ≤ (h:ℝ)^(1/2:ℝ):=by
  have Sl:(0:ℝ)<h:=by exact_mod_cast hh
  have hlog:0≤𝒜 (h:ℝ):=𝒬 (by exact_mod_cast hh)
  have hfloor:=𝔨 (div_nonneg hlog (lA s).le)
  change (e8 s h:ℝ) ≤ 𝒜 h/jC s at hfloor
  have hb:=(le_div_iff₀ (lA s)).mp hfloor
  have hexp:((e8 s h:ℝ)*((s:ℝ)+1))*𝒜 4 ≤ 𝒜 h*(1/2):=by
    unfold jC at hb
    nlinarith
  calc
    _ ≤ ((4:ℝ)^(e8 s h))^(s+1):=pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast primorial_le_four_pow (e8 s h)) _
    _ = 𝒤 (((e8 s h:ℝ)*((s:ℝ)+1))*𝒜 4):=by
      rw [← pow_mul,← 𝔶 (by norm_num:(0:ℝ)<4),← Ď]
      rw [𝖏]
      push_cast
      congr 1
    _ ≤ _:=by rw [𝓾 Sl]; exact 𝓡.mpr hexp
theorem nC (s r:ℕ) (hr:r ≤ s+1) :
    Tendsto (fun h:ℕ=>(primorial (e8 s h):ℝ)^r/(h:ℝ)) atTop (𝓝 0):=by
  have ht:Tendsto (fun h:ℕ=>(h:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact 𝔡 fun h=>by positivity
  · filter_upwards [eventually_ge_atTop 1] with h hh
    have Sl:(0:ℝ)<h:=by exact_mod_cast hh
    calc
      _ ≤ (primorial (e8 s h):ℝ)^(s+1)/(h:ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (Nat.pow_le_pow_right
          (primorial_pos (e8 s h)) hr)) Sl.le
      _ ≤ (h:ℝ)^(1/2:ℝ)/(h:ℝ):=div_le_div_of_nonneg_right
        (v7 s (by omega)) Sl.le
      _ = _:=by
        have he:=𝕉 Sl (1/2:ℝ) 1
        norm_num only [𝓩,show (1/2:ℝ)-1=-(1/2) by norm_num] at he
        exact he.symm
theorem kW (s:ℕ) :
    Tendsto (fun h:ℕ=>(primorial (e8 s h):ℝ)/(h:ℝ)) atTop (𝓝 0):=by
  simpa only [pow_one] using nC s 1 (by omega)
theorem yP (s:ℕ) {K:ℕ} (hK:0<K) :
    Tendsto (fun h:ℕ=>𝒜 (K*h:ℕ)/(e8 s h:ℝ)) atTop (𝓝 (jC s)):=by
  have hy:=tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (nQ s)
  have hz:Tendsto (fun h:ℕ=>𝒜 (K:ℝ)/(e8 s h:ℝ)) atTop (𝓝 0):=by
    simpa only [mul_zero,div_eq_mul_inv,Pi.inv_apply,𝓅] using hy.inv_tendsto_atTop.const_mul (𝒜 (K:ℝ))
  have ht:=hz.add (C8 s)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with h hh
  rw [𝔃,𝖎 (by exact_mod_cast hK.ne') (by exact_mod_cast (show h≠0 by omega)),add_div]
theorem o7 (s:ℕ) {K:ℕ} (hK:0<K) :
    Tendsto (fun h:ℕ=>dH s (K*h) (e8 s h)) atTop (𝓝 0):=by
  have hy:=tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (nQ s)
  have hl:=𝒸.comp hy
  have ht:=(hy.inv_tendsto_atTop.const_mul (2*((s:ℝ)^2*(2:ℝ)^s))).add
    (((yP s hK).mul hl.inv_tendsto_atTop).const_mul
      (4*(s:ℝ)*((s*(s-1):ℕ):ℝ)))
  simp only [mul_zero,add_zero] at ht
  convert ht using 1
  ext h
  unfold dH
  simp only [div_eq_mul_inv,mul_inv_rev,Pi.inv_apply,𝓅]
  ring
theorem IU (s:ℕ) :
    Tendsto (fun h:ℕ=>j9 s h (primorial (e8 s h))) atTop (𝓝 0):=by
  have hq:=kW s
  have hl:=((tendsto_const_nhds (x:=(1:ℝ)).sub hq).pow s).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have hu:=((tendsto_const_nhds (x:=(1:ℝ)).add hq).pow s).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have hd:=(nC s s (by omega)).const_mul ((s:ℝ)^2)
  have ht:=(hl.abs.add hu.abs).add hd
  simp only [sub_zero,one_pow,sub_self,add_zero,abs_zero,mul_zero] at ht
  convert ht using 1
  ext h
  unfold j9
  ring
noncomputable def K5 (s K h:ℕ):ℝ :=
  j9 s h (primorial (e8 s h)) +
    2*dH s (K*h) (e8 s h)*
      (1+(primorial (e8 s h):ℝ)/h)^s
theorem K6 (s:ℕ) {K:ℕ} (hK:0<K) :
    Tendsto (K5 s K) atTop (𝓝 0):=by
  have ht:=(IU s).add
    (((o7 s hK).const_mul 2).mul
      ((tendsto_const_nhds (x:=(1:ℝ))).add (kW s) |>.pow s))
  simp only [mul_zero,zero_mul,add_zero] at ht
  exact ht
theorem AO (s:ℕ) {K:ℕ} (hK:0<K) :
    ∀ᶠ h:ℕ in atTop,∀ a:Fin s → ℤ,nI (h:=h) a (K*h) →
      |i9 (h:=h) a-1| ≤ K5 s K h:=by
  have hB:=(o7 s hK).eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1))
  have hq:=(kW s).eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1))
  filter_upwards [eventually_ge_atTop 1,(nQ s).eventually_ge_atTop 2,
      (nQ s).eventually_ge_atTop (2*s),hB,hq] with h hh hy hys hB hq
  intro a hd
  have XQ:primorial (e8 s h) ≤ h:=by
    have Sl:(0:ℝ)<h:=by exact_mod_cast hh
    have ht:=(div_lt_one Sl).mp hq
    exact_mod_cast ht.le
  exact Oe a (by omega) (Nat.mul_pos hK (by omega)) (by omega) hys hd hB.le XQ
theorem Mb (s:ℕ) {K:ℕ} (hK:0<K) {ε:ℝ} (hε:0<ε) :
    ∃ h₀:ℕ,∀ h≥h₀,∀ a:Fin s → ℤ,nI (h:=h) a (K*h) →
      |i9 (h:=h) a-1| < ε:=by
  have he:=(K6 s hK).eventually (gt_mem_nhds hε)
  have hb:=(AO s hK).and he
  obtain ⟨h₀,hh₀⟩:=Filter.eventually_atTop.mp hb
  exact ⟨h₀,fun h hh a hd=>((hh₀ h hh).1 a hd).trans_lt (hh₀ h hh).2⟩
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
theorem l8 (s:ℝ) (n:ℕ) :
    0 ≤ 𝒧 n / ((n:ℝ)^s*𝒜 n):=by
  positivity
theorem C9 (s:ℝ) (n:ℕ) :
    𝒧 n / ((n:ℝ)^s*𝒜 n) ≤ 1/(n:ℝ)^s:=by
  by_cases hn:n≤1
  · interval_cases n <;> simp
    positivity
  have hnR:(1:ℝ)<n:=by exact_mod_cast (show 1<n by omega)
  have hlog:0<𝒜 (n:ℝ):=𝔍 hnR
  have hpow:0<(n:ℝ)^s:=𝕚 (by linarith) _
  calc
    _ ≤ 𝒜 (n:ℝ)/((n:ℝ)^s*𝒜 n) :=
      div_le_div_of_nonneg_right Ė (mul_pos hpow hlog).le
    _ = _:=by field_simp
theorem Gk (X:ℕ) {s:ℝ} (hs:1<s) :
    (∑ p ∈ 𝓢 X,1/(p:ℝ)^s) ≤ 𝒜 (riemannZeta (s:ℂ)).re:=by
  have hsum:Summable (fun n:ℕ=>𝒧 n / ((n:ℝ)^s*𝒜 n)) :=
    (𝓮.mpr hs).of_nonneg_of_le
      (l8 s) (C9 s)
  rw [log_riemannZeta_eq hs]
  calc
    _ = ∑ p ∈ 𝓢 X,𝒧 p / ((p:ℝ)^s*𝒜 p):=by
      apply 𝒡 rfl
      intro p hp
      have hpP:=(𝓻.mp hp).2
      have hl:𝒜 (p:ℝ)≠0:=(𝔍 (by exact_mod_cast hpP.one_lt)).ne'
      rw [𝓽 hpP]
      field_simp
    _ ≤ _:=Summable.sum_le_tsum _ (fun n _=>l8 s n) hsum
theorem Mc (X:ℕ) (hX:2≤X) :
    (∑ p ∈ 𝓢 X,(1:ℝ)/p) ≤ 𝒤 1*𝒜 (riemannZeta ((1+1/𝒜 X:ℝ):ℂ)).re:=by
  have hlog:0<𝒜 (X:ℝ):=𝔍 (by exact_mod_cast hX)
  have hs:1<(1:ℝ)+1/𝒜 X:=lt_add_of_pos_right 1 (one_div_pos.mpr hlog)
  calc
    _ ≤ ∑ p ∈ 𝓢 X,𝒤 1*(1/(p:ℝ)^(1+1/𝒜 X)):=by
      apply 𝒨
      intro p hp
      have hpP:=(𝓻.mp hp).2
      have hpX:=(𝓻.mp hp).1
      have hp0:(0:ℝ)<p:=by exact_mod_cast hpP.pos
      have XR:𝒜 (p:ℝ)≤𝒜 (X:ℝ):=𝓋 hp0 (by exact_mod_cast hpX)
      have he:(p:ℝ)^(1/𝒜 X:ℝ) ≤ 𝒤 1:=by
        rw [𝓾 hp0]
        apply 𝓡.mpr
        simpa only [mul_one_div] using (div_le_one hlog).mpr XR
      calc
        _ = (p:ℝ)^(1/𝒜 X:ℝ)/(p:ℝ)^(1+1/𝒜 X:ℝ):=by
          rw [𝔇 hp0,𝓩]
          field_simp
        _ ≤ 𝒤 1/(p:ℝ)^(1+1/𝒜 X:ℝ):=div_le_div_of_nonneg_right he (by positivity)
        _ = _:=by ring
    _ = 𝒤 1*(∑ p ∈ 𝓢 X,1/(p:ℝ)^(1+1/𝒜 X:ℝ)):=by rw [𝒦]
    _ ≤ _:=mul_le_mul_of_nonneg_left (Gk X hs) (𝓑 _).le
theorem oW :
    ∀ᶠ X:ℕ in atTop,(∑ p ∈ 𝓢 X,(1:ℝ)/p) ≤ 𝒤 1*(1+𝒜 (𝒜 X)):=by
  have hlog:=𝒸.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx:Tendsto (fun X:ℕ=>(1:ℝ)+1/𝒜 X) atTop (𝓝[>] 1):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [one_div,add_zero,Pi.inv_apply,𝒷] using tendsto_const_nhds.add hlog.inv_tendsto_atTop
    · filter_upwards [eventually_ge_atTop 2] with X hX
      exact lt_add_of_pos_right 1 (one_div_pos.mpr (𝔍 (by exact_mod_cast hX)))
  have hζ:Tendsto (fun s:ℝ=>𝒜 (riemannZeta (s:ℂ)).re + 𝒜 (s-1))
      (𝓝[>] 1) (𝓝 0) :=
    log_riemannZeta_add_log_sub_isLittleO_ofReal.tendsto_zero_of_tendsto tendsto_const_nhds
  have hb:=(hζ.comp hx).eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1))
  filter_upwards [hb,eventually_ge_atTop 2] with X W9 hX
  have he:𝒜 (riemannZeta ((1+1/𝒜 X:ℝ):ℂ)).re ≤ 1+𝒜 (𝒜 X):=by
    dsimp only [𝓅] at W9
    rw [add_sub_cancel_left,one_div,Ĭ] at W9
    simp only [one_div] at *
    linarith
  exact (Mc X hX).trans (mul_le_mul_of_nonneg_left he (𝓑 _).le)
open Asymptotics
theorem Ni :
    ∃ c>0,∃ ε>0,∀ z:ℂ,z≠0 → ‖z‖<ε →
      ‖z*riemannZeta (1+z)-1‖ ≤ c*‖z‖:=by
  obtain ⟨c,hc,hbound⟩:=(differentiable_riemannZeta₁ 1).isBigO_sub.exists_pos
  have hb:=hbound.bound
  rw [Metric.eventually_nhds_iff] at hb
  obtain ⟨ε,hε,hεb⟩:=hb
  refine ⟨c,hc,ε,hε,fun z hz hze=>?_⟩
  have hs:(1:ℂ)+z≠1:=by simpa using hz
  have ht:=@hεb (1+z) (by simpa only [dist_eq_norm,add_sub_cancel_left] using hze)
  have he:z*riemannZeta (1+z) = riemannZeta₁ (1+z):=by
    rw [riemannZeta_eq_inv_sub_mul hs,add_sub_cancel_left,← mul_assoc,mul_inv_cancel₀ hz,one_mul]
  simpa only [riemannZeta₁_one,add_sub_cancel_left,he] using ht
theorem En :
    ∃ c>0,∃ ε>0,∀ z:ℂ,z≠0 → ‖z‖<ε →
      ‖z*riemannZeta (1+z)-1‖ ≤ c*‖z‖ ∧
      1/2 ≤ ‖z*riemannZeta (1+z)‖ ∧ ‖z*riemannZeta (1+z)‖ ≤ 3/2:=by
  obtain ⟨c,hc,ε,hε,hb⟩:=Ni
  refine ⟨c,hc,min ε (1/(2*c)),lt_min hε (by positivity),fun z hz hze=>?_⟩
  have he:=hb z hz (hze.trans_le (min_le_left _ _))
  have XD:c*‖z‖<1/2:=by
    have hh:=hze.trans_le (min_le_right _ _)
    have hm:=(lt_div_iff₀ (show 0<2*c by positivity)).mp hh
    nlinarith
  refine ⟨he,?_,?_⟩
  · have ht:=norm_sub_norm_le (1:ℂ) (z*riemannZeta (1+z))
    rw [norm_one,norm_sub_rev] at ht
    linarith
  · have ht:=norm_sub_norm_le (z*riemannZeta (1+z)) (1:ℂ)
    rw [norm_one] at ht
    linarith
theorem q8 {ι:Type*} (s:Finset ι) (f g:ι → ℂ)
    (B e:ι → ℝ) (hB:∀ i∈s,1≤B i)
    (hf:∀ i∈s,‖f i‖≤B i) (hg:∀ i∈s,‖g i‖≤B i)
    (he:∀ i∈s,‖f i-g i‖≤e i) :
    ‖(∏ i∈s,f i)-(∏ i∈s,g i)‖ ≤ (∏ i∈s,B i)*(∑ i∈s,e i):=by
  classical
  induction s using 𝔀 with
  | empty=>simp
  | @insert a s ha ih =>
    have Wm:∀ i∈s,1≤B i:=fun i hi=>hB i (𝓐 hi)
    have hfs:∀ i∈s,‖f i‖≤B i:=fun i hi=>hf i (𝓐 hi)
    have hgs:∀ i∈s,‖g i‖≤B i:=fun i hi=>hg i (𝓐 hi)
    have hes:∀ i∈s,‖f i-g i‖≤e i:=fun i hi=>he i (𝓐 hi)
    have XS:=hB a (𝓗 _ _)
    have hga:=hg a (𝓗 _ _)
    have hea:=he a (𝓗 _ _)
    have Wn:0≤e a:=(norm_nonneg _).trans hea
    have TK:0≤∏ i∈s,B i:=𝖝 (fun i hi=>(Wm i hi).trans' zero_le_one)
    have Yq:0≤∑ i∈s,e i:=𝒽 fun i hi=>(norm_nonneg _).trans (hes i hi)
    have hprod:‖∏ i∈s,f i‖≤∏ i∈s,B i:=by
      rw [norm_prod]
      exact 𝓪 (fun i _=>norm_nonneg _) hfs
    have hi:=ih Wm hfs hgs hes
    simp only [𝔺 ha,𝕆 ha]
    calc
      _ = ‖(f a-g a)*(∏ i∈s,f i)+g a*((∏ i∈s,f i)-(∏ i∈s,g i))‖:=by congr 1; ring
      _ ≤ ‖f a-g a‖*‖∏ i∈s,f i‖+‖g a‖*‖(∏ i∈s,f i)-(∏ i∈s,g i)‖:=by
        simpa only [norm_mul] using norm_add_le ((f a-g a)*(∏ i∈s,f i)) (g a*((∏ i∈s,f i)-(∏ i∈s,g i)))
      _ ≤ e a*(∏ i∈s,B i)+B a*((∏ i∈s,B i)*(∑ i∈s,e i)):=by
        gcongr
      _ ≤ (B a*(∏ i∈s,B i))*(e a+∑ i∈s,e i):=by
        nlinarith [mul_nonneg Wn TK,mul_nonneg (sub_nonneg.mpr XS) (mul_nonneg Wn TK)]
theorem O6 {ι:Type*} (s:Finset ι) (f:ι → ℂ)
    {B e:ℝ} (hB:1≤B) (hf:∀ i∈s,‖f i‖≤B) (he:∀ i∈s,‖f i-1‖≤e) :
    ‖(∏ i∈s,f i)-1‖ ≤ B^s.card*(s.card*e):=by
  simpa only [𝔣,𝓂,nsmul_eq_mul,Finset.prod_const_one,one_pow]
    using q8 s f (fun _=>1) (fun _=>B) (fun _=>e)
      (fun _ _=>hB) hf (by simpa using fun _ _=>hB) he
noncomputable def jc {ι:Type*} (s:Finset ι):Finset (Finset ι):=by
  classical
  exact s.powerset.erase ∅
theorem tQ {ι:Type*} {s S:Finset ι} :
    S∈jc s ↔ S.Nonempty ∧ S⊆s:=by
  classical
  simp [jc,𝕻]
theorem K8 {ι:Type*} {s:Finset ι} (hs:s.Nonempty) :
    (∑ S∈jc s,(-1:ℤ)^S.card) = -1:=by
  classical
  have h:=𝖓 s.powerset (fun S=>(-1:ℤ)^S.card) (Finset.empty_mem_powerset s)
  rw [Finset.sum_powerset_neg_one_pow_card_of_nonempty hs] at h
  simpa only [Finset.card_empty,pow_zero,add_eq_zero_iff_eq_neg,jc] using h
theorem M5 {ι:Type*} (s:Finset ι) (f:ι → ℤ) {c:ℂ} (hc:c≠0) :
    (∏ i∈s,c^(f i)) = c^(∑ i∈s,f i):=by
  classical
  induction s using 𝔀 with
  | empty=>simp
  | @insert a s ha ih=>simp only [𝔺 ha,𝕆 ha,zpow_add₀ hc,ih]
noncomputable def oX {ι:Type*} (s:Finset ι) (w:ι → ℂ):ℂ :=
  ∏ S∈jc s,(∑ i∈S,w i)^(-((-1:ℤ)^S.card))
theorem Qv {a:ℂ} (ha:1/2≤‖a‖):‖a⁻¹-1‖≤2*‖a-1‖:=by
  have ha0:a≠0:=norm_pos_iff.mp (by linarith)
  have he:a⁻¹-1 = -(a-1)/a:=by field_simp; ring
  rw [he,norm_div,norm_neg]
  apply (div_le_iff₀ (by linarith:0<‖a‖)).mpr
  nlinarith [norm_nonneg (a-1)]
noncomputable def cV (u:ℝ):ℂ:=1+𝓚*(u:ℂ)
@[simp] theorem Qj (u:ℝ):(cV u).re=1:=by simp [cV]
theorem M6 (u:ℝ):‖cV u‖≤1+|u|:=by
  simpa [cV] using norm_add_le (1:ℂ) (𝓚*(u:ℂ))
theorem Sm {ι:Type*} (S:Finset ι) (u:ι → ℝ) :
    (∑ i∈S,cV (u i)).re=(S.card:ℝ):=by simp
theorem xg {ι:Type*} {S:Finset ι} (hS:S.Nonempty) (u:ι → ℝ) :
    1≤‖∑ i∈S,cV (u i)‖:=by
  have hc:(1:ℝ)≤S.card:=by exact_mod_cast hS.card_pos
  have hr:=𝖛 (∑ i∈S,cV (u i))
  rw [Sm] at hr
  exact hc.trans hr
theorem s6 {ι:Type*} {S:Finset ι} (hS:S.Nonempty) (u:ι → ℝ) :
    ∑ i∈S,cV (u i)≠0 :=
  norm_pos_iff.mp ((by norm_num:(0:ℝ)<1).trans_le (xg hS u))
theorem xB {ι:Type*} (S:Finset ι) (u:ι → ℝ)
    {U:ℝ} (hu:∀ i∈S,|u i|≤U) :
    ‖∑ i∈S,cV (u i)‖ ≤ S.card*(1+U):=by
  calc
    _ ≤ ∑ i∈S,‖cV (u i)‖:=norm_sum_le _ _
    _ ≤ ∑ _i∈S,(1+U):=𝒨 fun i hi=>(M6 _).trans (by linarith [hu i hi])
    _ = _:=by simp; ring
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
theorem I7 {ι:Type*} (s:Finset ι) (f:ι → ℂ)
    {e:ℝ} (he:0≤e) (hf:∀ i∈s,‖f i‖≤2) (hd:∀ i∈s,‖f i-1‖≤e) :
    ‖(∏ i∈s,f i)-1-(∑ i∈s,(f i-1))‖ ≤ (s.card:ℝ)^2*2^s.card*e^2:=by
  classical
  induction s using 𝔀 with
  | empty=>simp
  | @insert a s ha ih =>
    have hfs:∀ i∈s,‖f i‖≤2:=fun i hi=>hf i (𝓐 hi)
    have hds:∀ i∈s,‖f i-1‖≤e:=fun i hi=>hd i (𝓐 hi)
    have hfa:=hf a (𝓗 _ _)
    have hda:=hd a (𝓗 _ _)
    have hi:=ih hfs hds
    have hsum:‖∑ i∈s,(f i-1)‖≤ s.card*e:=by
      exact (norm_sum_le _ _).trans (by simpa using 𝒨 hds)
    have hcard:0≤(s.card:ℝ):=𝒲 _
    have hpow:(1:ℝ)≤2^s.card:=one_le_pow₀ (by norm_num)
    simp only [𝔺 ha,𝕆 ha,𝔯 ha, 𝓣,𝓱,pow_succ]
    calc
      _ = ‖f a*((∏ i∈s,f i)-1-(∑ i∈s,(f i-1)))+(f a-1)*(∑ i∈s,(f i-1))‖:=by congr 1; ring
      _ ≤ ‖f a‖*‖(∏ i∈s,f i)-1-(∑ i∈s,(f i-1))‖+‖f a-1‖*‖∑ i∈s,(f i-1)‖:=by
        simpa only [norm_mul] using norm_add_le (f a*((∏ i∈s,f i)-1-(∑ i∈s,(f i-1)))) ((f a-1)*(∑ i∈s,(f i-1)))
      _ ≤ 2*((s.card:ℝ)^2*2^s.card*e^2)+e*(s.card*e):=by gcongr
      _ ≤ ((s.card:ℝ)+1)^2*(2^s.card*2)*e^2:=by
        have hcoeff:(s.card:ℝ)≤(4*(s.card:ℝ)+2)*2^s.card:=by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg e)]
theorem qI {a:ℂ} {r:ℝ} (ha:‖a‖≤r) :
    1-r≤‖1-a‖:=by
  have hh:=norm_sub_norm_le (1:ℂ) a
  rw [norm_one] at hh
  linarith
theorem l6 {a:ℂ} {r:ℝ} (hr:r≤1/2) (ha:‖a‖≤r)
    {σ:ℤ} (hσ:σ=1 ∨ σ= -1) :
    ‖(1-a)^σ-1‖≤2*r:=by
  have hr0:0≤r:=(norm_nonneg _).trans ha
  have hl:=qI ha
  have hn:1-a≠0:=norm_pos_iff.mp (by linarith)
  obtain rfl | rfl:=hσ
  · simpa only [zpow_one,sub_sub_cancel_left,norm_neg] using ha.trans (by linarith:r≤2*r)
  · rw [zpow_neg_one]
    have hid:(1-a)⁻¹-1=a/(1-a):=by field_simp; ring
    rw [hid,norm_div]
    apply (div_le_iff₀ (by linarith:0<‖1-a‖)).mpr
    nlinarith
theorem La {a:ℂ} {r:ℝ} (hr:r≤1/2) (ha:‖a‖≤r)
    {σ:ℤ} (hσ:σ=1 ∨ σ= -1) :
    ‖(1-a)^σ-1+(σ:ℂ)*a‖≤2*r^2:=by
  have hr0:0≤r:=(norm_nonneg _).trans ha
  have hl:=qI ha
  have hn:1-a≠0:=norm_pos_iff.mp (by linarith)
  obtain rfl | rfl:=hσ
  · simp; positivity
  · simp only [zpow_neg_one,Int.cast_neg,Int.cast_one,neg_one_mul]
    have hid:(1-a)⁻¹-1+-a=a^2/(1-a):=by field_simp; ring
    rw [hid,norm_div,norm_pow]
    apply (div_le_iff₀ (by linarith:0<‖1-a‖)).mpr
    nlinarith [sq_nonneg r,norm_nonneg a,sq_nonneg (r-‖a‖)]
noncomputable def l9 {ι:Type*} (s:Finset ι) (σ:ι → ℤ)
    (a:ι → ℂ) (ρ:ℝ):ℂ :=
  (1+(ρ:ℂ)*(∑ i∈s,(σ i:ℂ)*a i))*(∏ i∈s,(1-a i)^(σ i))
theorem I8 {ι:Type*} (s:Finset ι) (σ:ι → ℤ)
    (a:ι → ℂ) {ρ r:ℝ} (hr0:0≤r) (hr:r≤1/2)
    (Xb:0≤ρ) (hρ:ρ≤2) (XT:|ρ-1|≤2*r)
    (hσ:∀ i∈s,σ i=1 ∨ σ i= -1) (ha:∀ i∈s,‖a i‖≤r) :
    ‖l9 s σ a ρ-1‖ ≤
      ((1+s.card)*(4*(s.card:ℝ)^2*2^s.card+2*s.card)+2*s.card+2*(s.card:ℝ)^2)*r^2:=by
  classical
  let A:ℂ:=∑ i∈s,(σ i:ℂ)*a i
  let T:ℂ:=∏ i∈s,(1-a i)^(σ i)
  have hsig (i:ι) (hi:i∈s):‖(σ i:ℂ)‖=1:=by
    rcases hσ i hi with hh | hh <;> simp [hh]
  have hA:‖A‖≤ s.card*r:=by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i∈s,r:=𝒨 fun i hi=>by rw [norm_mul,hsig i hi,one_mul]; exact ha i hi
      _ = _:=by simp
  have he:‖T-1+A‖≤(4*(s.card:ℝ)^2*2^s.card+2*s.card)*r^2:=by
    have hf:∀ i∈s,‖(1-a i)^(σ i)‖≤2:=by
      intro i hi
      have hh:=l6 hr (ha i hi) (hσ i hi)
      have hn:=norm_sub_norm_le ((1-a i)^(σ i)) (1:ℂ)
      rw [norm_one] at hn
      linarith
    have hprod:=I7 s (fun i=>(1-a i)^(σ i)) (by positivity:0≤2*r)
      hf (fun i hi=>l6 hr (ha i hi) (hσ i hi))
    have herr:‖∑ i∈s,((1-a i)^(σ i)-1+(σ i:ℂ)*a i)‖≤ s.card*(2*r^2):=by
      exact (norm_sum_le _ _).trans (by simpa using 𝒨 (fun i hi=>La hr (ha i hi) (hσ i hi)))
    have hid:T-1+A = (T-1-(∑ i∈s,((1-a i)^(σ i)-1)))+
        (∑ i∈s,((1-a i)^(σ i)-1+(σ i:ℂ)*a i)):=by
      rw [𝒻]; dsimp [A]; ring
    rw [hid]
    exact (norm_add_le _ _).trans ((add_le_add hprod herr).trans (by ring_nf; rfl))
  have hP:‖1+(ρ:ℂ)*A‖≤1+s.card:=by
    calc
      _ ≤ 1+ρ*‖A‖:=by simpa only [norm_one,norm_mul,𝓃,𝒭,abs_of_nonneg Xb] using norm_add_le (1:ℂ) ((ρ:ℂ)*A)
      _ ≤ 1+2*(s.card*r):=by gcongr
      _ ≤ 1+s.card:=by nlinarith [𝒲 (α:=ℝ) s.card]
  have hid:l9 s σ a ρ-1 =
      (1+(ρ:ℂ)*A)*(T-1+A)+((ρ:ℂ)-1)*A-(ρ:ℂ)*A^2:=by dsimp [l9,A,T]; ring
  rw [hid]
  calc
    _ ≤ ‖1+(ρ:ℂ)*A‖*‖T-1+A‖+‖(ρ:ℂ)-1‖*‖A‖+‖(ρ:ℂ)‖*‖A‖^2:=by
      have h1:=norm_sub_le ((1+(ρ:ℂ)*A)*(T-1+A)+((ρ:ℂ)-1)*A) ((ρ:ℂ)*A^2)
      have h2:=norm_add_le ((1+(ρ:ℂ)*A)*(T-1+A)) (((ρ:ℂ)-1)*A)
      simp only [norm_mul,norm_pow] at h1 h2
      linarith
    _ ≤ (1+s.card)*((4*(s.card:ℝ)^2*2^s.card+2*s.card)*r^2)+(2*r)*(s.card*r)+2*(s.card*r)^2:=by
      have Y0:‖(ρ:ℂ)‖≤2:=by simpa only [𝓃,𝒭,abs_of_nonneg Xb] using hρ
      have Y1:‖(ρ:ℂ)-1‖≤2*r:=by exact_mod_cast XT
      gcongr
    _ = _:=by ring
theorem AY {z:ℂ} (hz:z.re≤0) :
    ‖𝒵 z-1‖ ≤ ‖z‖:=by
  have hd (t:ℝ):HasDerivAt (fun t:ℝ=>𝒵 ((t:ℂ)*z))
      (𝒵 ((t:ℂ)*z)*z) t:=by
    simpa using ((𝔆.hasDerivAt (x:=t)).mul_const z).cexp
  have hb (t:ℝ) (ht:t∈Set.Ico (0:ℝ) 1) :
      ‖𝒵 ((t:ℂ)*z)*z‖ ≤ ‖z‖:=by
    rw [norm_mul,𝔋]
    have he:𝒤 ((t:ℂ)*z).re ≤ 1:=by
      rw [Ā]
      simpa only [𝓿,𝔞,𝔟,zero_mul,sub_zero]
        using mul_nonpos_of_nonneg_of_nonpos ht.1 hz
    exact mul_le_of_le_one_left (norm_nonneg z) he
  simpa only [𝕜,one_mul,𝒹,zero_mul,
    Complex.exp_zero] using norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _=>(hd t).hasDerivWithinAt) hb
noncomputable def bY {ι:Type*} (p:ℕ) (z:ι → ℂ) (S:Finset ι):ℂ := 𝒵 (-(𝒜 p:ℂ)*(∑ i∈S,z i))
theorem Bw {ι:Type*} {p:ℕ} (hp:1≤p)
    (z:ι → ℂ) (S:Finset ι) (hz:∀ i∈S,0≤(z i).re) :
    ‖bY p z S‖ ≤ 1:=by
  rw [bY,𝔋,Ā]
  have hlog:0≤𝒜 (p:ℝ):=𝒬 (by exact_mod_cast hp)
  have hs:0≤∑ i∈S,(z i).re:=𝒽 hz
  simpa only [𝓿,𝕓,𝔞,𝕼, 𝔟,neg_zero,zero_mul,sub_zero,𝔝]
    using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog) hs
theorem Bz {ι:Type*} {p:ℕ} (hp:1≤p)
    (z:ι → ℂ) (S:Finset ι) (hz:∀ i∈S,0≤(z i).re) :
    ‖bY p z S-1‖ ≤ 𝒜 p*(∑ i∈S,‖z i‖):=by
  have hlog:0≤𝒜 (p:ℝ):=𝒬 (by exact_mod_cast hp)
  have hexp:(-(𝒜 p:ℂ)*(∑ i∈S,z i)).re≤0:=by
    have hs:0≤∑ i∈S,(z i).re:=𝒽 hz
    simpa only [𝓿,𝕓,𝔞,𝕼, 𝔟,neg_zero,zero_mul,sub_zero,𝔝]
      using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog) hs
  calc
    _ ≤ ‖-(𝒜 p:ℂ)*(∑ i∈S,z i)‖:=AY hexp
    _ = 𝒜 p*‖∑ i∈S,z i‖:=by rw [norm_mul,norm_neg,𝓃,𝒭,abs_of_nonneg hlog]
    _ ≤ _:=mul_le_mul_of_nonneg_left (norm_sum_le _ _) hlog
@[simp] theorem nY {ι:Type*} (p:ℕ) (S:Finset ι) :
    bY p (fun _=>(0:ℂ)) S = 1:=by simp [bY]
noncomputable def kB {ι:Type*} (p δ:ℕ) (A:Finset (Finset ι)) (z:ι → ℂ):ℂ :=
  1+((p:ℂ)-δ)⁻¹*(∑ S∈A,(-1:ℂ)^S.card*bY p z S)
noncomputable def jG {ι:Type*} (p δ:ℕ) (A B:Finset (Finset ι)) (z:ι → ℂ):ℂ :=
  kB p δ A z * ∏ S∈B,(1-(p:ℂ)⁻¹*bY p z S)^((-1:ℤ)^S.card)
theorem qJ (n:ℕ):(-1:ℤ)^n=1 ∨ (-1:ℤ)^n= -1:=by
  rcases Nat.even_or_odd n with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow
theorem kM {ι:Type*} {p:ℕ} (hp:1≤p)
    (z:ι → ℂ) (S:Finset ι) (hz:∀ i∈S,0≤(z i).re) :
    ‖(p:ℂ)⁻¹*bY p z S‖ ≤ (p:ℝ)⁻¹:=by
  rw [norm_mul,norm_inv,𝕔]
  exact mul_le_of_le_one_right (by positivity) (Bw hp z S hz)
theorem v8 {p δ:ℕ} (hp:2≤p) (hδ:δ≤1) :
    0<(p:ℝ)-δ ∧ ((p:ℝ)-δ)⁻¹≤2*(p:ℝ)⁻¹ ∧
      0≤(p:ℝ)/((p:ℝ)-δ) ∧ (p:ℝ)/((p:ℝ)-δ)≤2 ∧
        |(p:ℝ)/((p:ℝ)-δ)-1|≤2*(p:ℝ)⁻¹:=by
  have hpR:(2:ℝ)≤p:=by exact_mod_cast hp
  have hdR:(δ:ℝ)≤1:=by exact_mod_cast hδ
  have hd0:(0:ℝ)≤δ:=by positivity
  have hp0:(0:ℝ)<p:=by linarith
  have hpd:(0:ℝ)<p-δ:=by linarith
  refine ⟨hpd,?_,by positivity,?_,?_⟩
  · rw [inv_eq_one_div,← div_eq_mul_inv]
    apply (div_le_div_iff₀ hpd hp0).mpr
    linarith
  · exact (div_le_iff₀ hpd).mpr (by linarith)
  · have hid:(p:ℝ)/(p-δ)-1 = δ/(p-δ):=by field_simp; ring
    rw [hid,abs_of_nonneg (by positivity)]
    change (δ:ℝ)/((p:ℝ)-δ)≤2/(p:ℝ)
    apply (div_le_div_iff₀ hpd hp0).mpr
    nlinarith
theorem Ry {ι:Type*} {p δ:ℕ} (hp:2≤p) (hδ:δ≤1)
    (A:Finset (Finset ι)) (z:ι → ℂ) :
    jG p δ A A z = l9 A
      (fun S=>(-1:ℤ)^S.card) (fun S=>(p:ℂ)⁻¹*bY p z S)
      ((p:ℝ)/((p:ℝ)-δ)):=by
  have hp0:(p:ℂ)≠0:=by exact_mod_cast (by omega:p≠0)
  have hpd:(p:ℂ)-(δ:ℂ)≠0:=by exact_mod_cast (v8 hp hδ).1.ne'
  unfold jG kB l9
  congr 1
  push_cast
  rw [𝒦,𝒦]
  congr 1
  apply 𝒡 rfl
  intro S _
  field_simp
theorem Da {ι:Type*} {p δ:ℕ} (hp:2≤p) (hδ:δ≤1)
    (A:Finset (Finset ι)) (z:ι → ℂ) (hz:∀ S∈A,∀ i∈S,0≤(z i).re) :
    ‖jG p δ A A z-1‖ ≤
      ((1+A.card)*(4*(A.card:ℝ)^2*2^A.card+2*A.card)+2*A.card+2*(A.card:ℝ)^2)/(p:ℝ)^2:=by
  rw [Ry hp hδ]
  have hd:=v8 hp hδ
  have hr:(p:ℝ)⁻¹≤1/2:=by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ (by exact_mod_cast (by omega:0<p)) (by norm_num)).mpr
    have hh:(2:ℝ)≤p:=by exact_mod_cast hp
    linarith
  simpa only [inv_pow,div_eq_mul_inv] using
    I8 A (fun S=>(-1:ℤ)^S.card)
      (fun S=>(p:ℂ)⁻¹*bY p z S) (by positivity) hr hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2
      (fun S _=>qJ S.card)
      (fun S hS=>kM (by omega) z S (hz S hS))
theorem Oi {a b:ℂ} (ha:‖a‖≤1/2) (hb:‖b‖≤1/2)
    {σ:ℤ} (hσ:σ=1 ∨ σ= -1) :
    ‖(1-a)^σ-(1-b)^σ‖≤4*‖a-b‖:=by
  have hla:=qI ha
  have hlb:=qI hb
  have hna:1-a≠0:=norm_pos_iff.mp (by linarith)
  have hnb:1-b≠0:=norm_pos_iff.mp (by linarith)
  obtain rfl | rfl:=hσ
  · simp only [zpow_one]
    have hid:(1-a)-(1-b)= -(a-b):=by ring
    rw [hid,norm_neg]
    nlinarith [norm_nonneg (a-b)]
  · simp only [zpow_neg_one]
    have hid:(1-a)⁻¹-(1-b)⁻¹=(a-b)/((1-a)*(1-b)):=by field_simp; ring
    rw [hid,norm_div,norm_mul]
    have hp:1/4≤‖1-a‖*‖1-b‖:=by nlinarith
    apply (div_le_iff₀ (by positivity:0<‖1-a‖*‖1-b‖)).mpr
    nlinarith [norm_nonneg (a-b)]
theorem oF {p:ℕ} (hp:2≤p):(p:ℝ)⁻¹≤1/2:=by
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (by exact_mod_cast (by omega:0<p)) (by norm_num)).mpr
  have hh:(2:ℝ)≤p:=by exact_mod_cast hp
  linarith
theorem Oj {ι:Type*} {p δ:ℕ} (hp:2≤p) (hδ:δ≤1)
    (A:Finset (Finset ι)) (z:ι → ℂ) (hz:∀ S∈A,∀ i∈S,0≤(z i).re) :
    ‖kB p δ A z‖ ≤ 𝒤 (2*A.card*(p:ℝ)⁻¹):=by
  have hsum:‖∑ S∈A,(-1:ℂ)^S.card*bY p z S‖≤A.card:=by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _S∈A,(1:ℝ):=𝒨 fun S hS=>by
        simpa only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
          using Bw (by omega) z S (hz S hS)
      _ = _:=by simp
  have hd:=v8 hp hδ
  have hn:‖((p:ℂ)-δ)⁻¹‖≤2*(p:ℝ)⁻¹:=by
    rw [norm_inv,← 𝓀 p,← 𝓀 δ,
      ← 𝔵,𝓃,𝒭,abs_of_pos hd.1]
    exact hd.2.1
  calc
    _ ≤ 1+‖((p:ℂ)-δ)⁻¹‖*‖∑ S∈A,(-1:ℂ)^S.card*bY p z S‖:=by
      simpa only [kB,norm_one,norm_mul] using norm_add_le (1:ℂ)
        (((p:ℂ)-δ)⁻¹*(∑ S∈A,(-1:ℂ)^S.card*bY p z S))
    _ ≤ 1+(2*(p:ℝ)⁻¹)*A.card:=by gcongr
    _ = 2*A.card*(p:ℝ)⁻¹+1:=by ring
    _ ≤ _:=𝕝 _
theorem Ol {ι:Type*} {p:ℕ} (hp:2≤p)
    (B:Finset (Finset ι)) (z:ι → ℂ) (hz:∀ S∈B,∀ i∈S,0≤(z i).re) :
    ‖∏ S∈B,(1-(p:ℂ)⁻¹*bY p z S)^((-1:ℤ)^S.card)‖ ≤ 𝒤 (2*B.card*(p:ℝ)⁻¹):=by
  have hb (S:Finset ι) (hS:S∈B) :
      ‖(1-(p:ℂ)⁻¹*bY p z S)^((-1:ℤ)^S.card)‖≤𝒤 (2*(p:ℝ)⁻¹):=by
    have hh:=l6 (oF hp)
      (kM (by omega) z S (hz S hS)) (qJ S.card)
    have hn:=norm_sub_norm_le ((1-(p:ℂ)⁻¹*bY p z S)^((-1:ℤ)^S.card)) (1:ℂ)
    rw [norm_one] at hn
    exact (show _ ≤ 2*(p:ℝ)⁻¹+1 by linarith).trans (𝕝 _)
  calc
    _ ≤ ∏ _S∈B,𝒤 (2*(p:ℝ)⁻¹):=by
      rw [norm_prod]
      exact 𝓪 (fun _ _=>norm_nonneg _) hb
    _ = 𝒤 (2*B.card*(p:ℝ)⁻¹):=by
      rw [← 𝕑]
      congr 1
      simp only [𝓂,nsmul_eq_mul]
      ring
theorem Om {ι:Type*} {p δ:ℕ} (hp:2≤p) (hδ:δ≤1)
    (A B:Finset (Finset ι)) (z:ι → ℂ) (hz:∀ i,0≤(z i).re) :
    ‖jG p δ A B z‖ ≤ 𝒤 (2*(A.card+B.card)*(p:ℝ)⁻¹):=by
  rw [jG,norm_mul]
  calc
    _ ≤ 𝒤 (2*A.card*(p:ℝ)⁻¹)*𝒤 (2*B.card*(p:ℝ)⁻¹) :=
      mul_le_mul (Oj hp hδ A z (fun _ _ i _=>hz i))
        (Ol hp B z (fun _ _ i _=>hz i)) (norm_nonneg _) (𝓑 _).le
    _ = _:=by rw [← 𝕒]; congr 1; ring
theorem Md {ι:Type*} [Fintype ι] {p δ:ℕ}
    (hp:2≤p) (hδ:δ≤1) (A:Finset (Finset ι))
    (z:ι → ℂ) (hz:∀ i,0≤(z i).re) :
    ‖kB p δ A z-kB p δ A (fun _=>0)‖ ≤
      2*A.card*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖):=by
  classical
  have hlog:0≤𝒜 (p:ℝ):=𝒬 (by exact_mod_cast (by omega:1≤p))
  have hs (S:Finset ι):∑ i∈S,‖z i‖≤∑ i,‖z i‖ := 𝕨 (fun _=>norm_nonneg _)
  have he (S:Finset ι):‖bY p z S-1‖≤𝒜 p*(∑ i,‖z i‖) :=
    (Bz (by omega) z S (fun i _=>hz i)).trans (mul_le_mul_of_nonneg_left (hs S) hlog)
  have hd:=v8 hp hδ
  have hn:‖((p:ℂ)-δ)⁻¹‖≤2*(p:ℝ)⁻¹:=by
    rw [norm_inv,← 𝓀 p,← 𝓀 δ,
      ← 𝔵,𝓃,𝒭,abs_of_pos hd.1]
    exact hd.2.1
  have hid:kB p δ A z-kB p δ A (fun _=>0) =
      ((p:ℂ)-δ)⁻¹*∑ S∈A,(-1:ℂ)^S.card*(bY p z S-1):=by
    simp only [kB,nY,mul_one,𝓈,mul_sub]
    ring
  rw [hid,norm_mul]
  have hsum:‖∑ S∈A,(-1:ℂ)^S.card*(bY p z S-1)‖≤
      A.card*(𝒜 p*(∑ i,‖z i‖)):=by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _S∈A,𝒜 p*(∑ i,‖z i‖):=𝒨 fun S _=>by
        simpa only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] using he S
      _ = _:=by simp
  calc
    _ ≤ (2*(p:ℝ)⁻¹)*(A.card*(𝒜 p*(∑ i,‖z i‖))):=by gcongr
    _ = _:=by ring
theorem Me {ι:Type*} [Fintype ι] {p:ℕ}
    (hp:2≤p) (B:Finset (Finset ι)) (z:ι → ℂ) (hz:∀ i,0≤(z i).re) :
    ‖(∏ S∈B,(1-(p:ℂ)⁻¹*bY p z S)^((-1:ℤ)^S.card)) -
      (∏ S∈B,(1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card))‖ ≤ 𝒤 (2*B.card*(p:ℝ)⁻¹)*(4*B.card*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖)):=by
  classical
  have hlog:0≤𝒜 (p:ℝ):=𝒬 (by exact_mod_cast (by omega:1≤p))
  have hs (S:Finset ι):∑ i∈S,‖z i‖≤∑ i,‖z i‖ := 𝕨 (fun _=>norm_nonneg _)
  have he (S:Finset ι):‖bY p z S-1‖≤𝒜 p*(∑ i,‖z i‖) :=
    (Bz (by omega) z S (fun i _=>hz i)).trans (mul_le_mul_of_nonneg_left (hs S) hlog)
  have hbn (w:ι → ℂ) (hw:∀ i,0≤(w i).re) (S:Finset ι) :
      ‖(1-(p:ℂ)⁻¹*bY p w S)^((-1:ℤ)^S.card)‖≤𝒤 (2*(p:ℝ)⁻¹):=by
    have hh:=l6 (oF hp)
      (kM (by omega) w S (fun i _=>hw i)) (qJ S.card)
    have hn:=norm_sub_norm_le ((1-(p:ℂ)⁻¹*bY p w S)^((-1:ℤ)^S.card)) (1:ℂ)
    rw [norm_one] at hn
    exact (show _ ≤ 2*(p:ℝ)⁻¹+1 by linarith).trans (𝕝 _)
  have hg (S:Finset ι):‖(1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card)‖≤𝒤 (2*(p:ℝ)⁻¹):=by
    simpa only [nY,mul_one] using hbn (fun _=>0) (by simp) S
  have hd (S:Finset ι) :
      ‖(1-(p:ℂ)⁻¹*bY p z S)^((-1:ℤ)^S.card)-(1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card)‖≤
        4*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖):=by
    have ha:=(kM (by omega:1≤p) z S (fun i _=>hz i)).trans (oF hp)
    have hb:‖(p:ℂ)⁻¹‖≤1/2:=by simpa only [norm_inv,𝕔] using oF hp
    calc
      _ ≤ 4*‖(p:ℂ)⁻¹*bY p z S-(p:ℂ)⁻¹‖:=Oi ha hb (qJ S.card)
      _ = 4*(p:ℝ)⁻¹*‖bY p z S-1‖:=by
        rw [← mul_sub_one,norm_mul,norm_inv,𝕔,mul_assoc]
      _ ≤ 4*(p:ℝ)⁻¹*(𝒜 p*(∑ i,‖z i‖)):=mul_le_mul_of_nonneg_left (he S) (by positivity)
      _ = _:=by ring
  have hh:=q8 B
    (fun S=>(1-(p:ℂ)⁻¹*bY p z S)^((-1:ℤ)^S.card))
    (fun S=>(1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card))
    (fun _=>𝒤 (2*(p:ℝ)⁻¹)) (fun _=>4*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖))
    (fun _ _=>𝔅 (by positivity)) (fun S _=>hbn z hz S)
    (fun S _=>hg S) (fun S _=>hd S)
  have ht:∏ _S∈B,𝒤 (2*(p:ℝ)⁻¹)=𝒤 (2*B.card*(p:ℝ)⁻¹):=by
    rw [← 𝕑]
    congr 1
    simp only [𝓂,nsmul_eq_mul]
    ring
  rw [ht] at hh
  convert hh using 1
  simp only [𝓂,nsmul_eq_mul]
  ring
theorem Mh {ι:Type*} [Fintype ι] {p δ:ℕ}
    (hp:2≤p) (hδ:δ≤1) (A B:Finset (Finset ι))
    (z:ι → ℂ) (hz:∀ i,0≤(z i).re) :
    ‖jG p δ A B z-jG p δ A B (fun _=>0)‖ ≤ 𝒤 (2*(A.card+B.card)*(p:ℝ)⁻¹)*
        ((2*A.card+4*B.card)*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖)):=by
  let T:=fun w:ι → ℂ=>∏ S∈B,(1-(p:ℂ)⁻¹*bY p w S)^((-1:ℤ)^S.card)
  have hT:=Ol hp B z (fun _ _ i _=>hz i)
  have Y3:‖T z-T (fun _=>0)‖≤ 𝒤 (2*B.card*(p:ℝ)⁻¹)*(4*B.card*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖)):=by
    simpa only [T,nY,mul_one] using Me hp B z hz
  have hp0:=Oj hp hδ A (fun _=>0) (by simp)
  have hPd:=Md hp hδ A z hz
  have hlog:0≤𝒜 (p:ℝ):=𝒬 (by exact_mod_cast (by omega:1≤p))
  have XZ:1≤𝒤 (2*A.card*(p:ℝ)⁻¹):=𝔅 (by positivity)
  have hid:jG p δ A B z-jG p δ A B (fun _=>0) =
      (kB p δ A z-kB p δ A (fun _=>0))*T z +
        kB p δ A (fun _=>0)*(T z-T (fun _=>0)):=by dsimp [jG,T]; ring
  rw [hid]
  calc
    _ ≤ ‖kB p δ A z-kB p δ A (fun _=>0)‖*‖T z‖ +
        ‖kB p δ A (fun _=>0)‖*‖T z-T (fun _=>0)‖:=by
      simpa only [norm_mul] using norm_add_le
        ((kB p δ A z-kB p δ A (fun _=>0))*T z)
        (kB p δ A (fun _=>0)*(T z-T (fun _=>0)))
    _ ≤ (2*A.card*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖))*𝒤 (2*B.card*(p:ℝ)⁻¹)+ 𝒤 (2*A.card*(p:ℝ)⁻¹)*(𝒤 (2*B.card*(p:ℝ)⁻¹)*
          (4*B.card*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖))):=by gcongr
    _ ≤ 𝒤 (2*A.card*(p:ℝ)⁻¹)*
        ((2*A.card*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖))*𝒤 (2*B.card*(p:ℝ)⁻¹))+ 𝒤 (2*A.card*(p:ℝ)⁻¹)*(𝒤 (2*B.card*(p:ℝ)⁻¹)*
          (4*B.card*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖))):=by
      have hnn:0 ≤ (2*(A.card:ℝ)*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖))*𝒤 (2*B.card*(p:ℝ)⁻¹):=by positivity
      exact add_le_add (le_mul_of_one_le_left hnn XZ) le_rfl
    _ = _:=by
      rw [show 2*((A.card:ℝ)+B.card)*(p:ℝ)⁻¹=2*A.card*(p:ℝ)⁻¹+2*B.card*(p:ℝ)⁻¹ by ring, 𝕒]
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
noncomputable def cP {ι α:Type*} [Fintype ι] (b:ι → α)
    (R:Finset α):Finset (Finset ι):=by
  classical
  exact R.biUnion fun r=>jc (𝒝.filter fun i=>b i=r)
theorem n8 {ι α:Type*} [Fintype ι] (b:ι → α)
    (R:Finset α) (S:Finset ι) :
    S∈cP b R ↔ S.Nonempty ∧ ∃ r∈R,∀ i∈S,b i=r:=by
  classical
  simp only [cP,𝔙,tQ]
  constructor
  · rintro ⟨r,hr,hS,hsub⟩
    exact ⟨hS,r,hr,fun i hi=>(𝒞.mp (hsub hi)).2⟩
  · rintro ⟨hS,r,hr,hsub⟩
    exact ⟨r,hr,hS,fun i hi=>𝒞.mpr ⟨𝒥 _,hsub i hi⟩⟩
theorem p8 {ι α:Type*} [Fintype ι] (b:ι → α)
    {r s:α} (hrs:r≠s) :
    Disjoint (jc (𝒝.filter fun i=>b i=r))
      (jc (𝒝.filter fun i=>b i=s)):=by
  classical
  apply 𝖔.mpr
  intro S X0 hSs
  rcases tQ.mp X0 with ⟨hS,hR⟩
  have hT:=(tQ.mp hSs).2
  rcases hS with ⟨i,hi⟩
  exact hrs ((𝒞.mp (hR hi)).2.symm.trans (𝒞.mp (hT hi)).2)
theorem oc {ι α:Type*} [Fintype ι] (b:ι → α)
    (R:Finset α) (hR:∀ r∈R,∃ i,b i=r) :
    (∑ S∈cP b R,(-1:ℤ)^S.card) = -(R.card:ℤ):=by
  classical
  rw [cP,Finset.sum_biUnion]
  · have hs (r:α) (hr:r∈R):(𝒝.filter fun i=>b i=r).Nonempty:=by
      rcases hR r hr with ⟨i,hi⟩
      exact ⟨i,𝒞.mpr ⟨𝒥 _,hi⟩⟩
    calc
      _ = ∑ _r∈R,(-1:ℤ):=𝒡 rfl (fun r hr=>K8 (hs r hr))
      _ = _:=by simp
  · intro r _ s _ hrs
    exact p8 b hrs
theorem dK {ι α:Type*} [Fintype ι] [DecidableEq α] (b:ι → α)
    (S:Finset ι) :
    S∈cP b (𝒝.image b) ↔
      S.Nonempty ∧ ∀ i∈S,∀ j∈S,b i=b j:=by
  classical
  rw [n8]
  constructor
  · rintro ⟨hS,r,_,hb⟩
    exact ⟨hS,fun i hi j hj=>(hb i hi).trans (hb j hj).symm⟩
  · rintro ⟨hS,hb⟩
    rcases hS with ⟨i,hi⟩
    exact ⟨⟨i,hi⟩,b i,𝔛 _ (𝒥 _),fun j hj=>hb j hj i hi⟩
theorem Lb {ι α:Type*} [Fintype ι]
    (p δ:ℕ) (b:ι → α) (R:Finset α) (hR:∀ r∈R,∃ i,b i=r) :
    kB p δ (cP b R) (fun _=>0) =
      1-((p:ℂ)-δ)⁻¹*(R.card:ℂ):=by
  have hs:(∑ S∈cP b R,(-1:ℂ)^S.card) = -(R.card:ℂ):=by
    exact_mod_cast oc b R hR
  simp only [kB,nY,mul_one,hs]
  ring
theorem s9 {ι α β:Type*} [Fintype ι]
    (p δ:ℕ) (b:ι → α) (R:Finset α) (c:ι → β) (T:Finset β)
    (hR:∀ r∈R,∃ i,b i=r) (hT:∀ t∈T,∃ i,c i=t)
    (hp:1-(p:ℂ)⁻¹≠0) :
    jG p δ (cP b R) (cP c T) (fun _=>0) =
      (1-((p:ℂ)-δ)⁻¹*(R.card:ℂ))*(1-(p:ℂ)⁻¹)^(-(T.card:ℤ)):=by
  rw [jG,Lb p δ b R hR]
  simp only [nY,mul_one]
  rw [M5 _ _ hp,oc c T hT]
noncomputable def dM {ι:Type*} [Fintype ι] (b:ι → ℤ):Finset (Finset ι) :=
  cP b (𝒝.image b)
noncomputable def gP {ι:Type*} [Fintype ι] (b:ι → ℤ) (p:ℕ):Finset (Finset ι) :=
  cP (fun i=>b i%(p:ℤ)) (𝒝.image fun i=>b i%(p:ℤ))
noncomputable def d6 {ι:Type*} [Fintype ι] (b:ι → ℤ) (p:ℕ) (a:ℤ):Finset (Finset ι) :=
  cP (fun i=>b i%(p:ℤ)) ((𝒝.image fun i=>b i%(p:ℤ)).erase (a%(p:ℤ)))
theorem m8 {ι:Type*} [Fintype ι] (b:ι → ℤ) (p:ℕ) (a:ℤ) (S:Finset ι) :
    S∈d6 b p a ↔ S.Nonempty ∧
      (∀ i∈S,∀ j∈S,b i%(p:ℤ)=b j%(p:ℤ)) ∧ ∀ i∈S,b i%(p:ℤ)≠a%(p:ℤ):=by
  rw [d6,n8]
  constructor
  · rintro ⟨hS,r,hr,hb⟩
    exact ⟨hS,(fun i hi j hj=>(hb i hi).trans (hb j hj).symm),fun i hi =>
      (hb i hi) ▸ (𝓶.mp hr).1⟩
  · rintro ⟨hS,hb,ha⟩
    rcases hS with ⟨i,hi⟩
    exact ⟨⟨i,hi⟩,b i%(p:ℤ),𝓶.mpr ⟨ha i hi, 𝔛 _ (𝒥 _)⟩,fun j hj=>hb j hj i hi⟩
theorem q9 {ι:Type*} [Fintype ι] (b:ι → ℤ) (p:ℕ)
    (h:∀ i j,b i%(p:ℤ)=b j%(p:ℤ) → b i=b j):gP b p=dM b:=by
  apply Į
  intro S
  constructor
  · intro hs
    rcases (dK (fun i=>b i%(p:ℤ)) S).mp hs with ⟨hn,he⟩
    exact (dK b S).mpr ⟨hn,fun i hi j hj=>h i j (he i hi j hj)⟩
  · intro hs
    rcases (dK b S).mp hs with ⟨hn,he⟩
    exact (dK (fun i=>b i%(p:ℤ)) S).mpr
      ⟨hn,fun i hi j hj=>congrArg (fun a=>a%(p:ℤ)) (he i hi j hj)⟩
theorem yQ {ι:Type*} [Fintype ι] (b:ι → ℤ) (p:ℕ) (a:ℤ)
    (h:∀ i j,b i%(p:ℤ)=b j%(p:ℤ) → b i=b j) (ha:∀ i,b i%(p:ℤ)≠a%(p:ℤ)) :
    d6 b p a=dM b:=by
  rw [d6]
  have hn:a%(p:ℤ)∉(𝒝.image fun i=>b i%(p:ℤ)):=by
    intro hm
    rcases 𝒱.mp hm with ⟨i,_,hi⟩
    exact ha i hi
  rw [Finset.erase_eq_of_notMem hn]
  exact q9 b p h
theorem oK {p:ℕ} (hp:2≤p):1-(p:ℂ)⁻¹≠0:=by
  have hpR:(2:ℝ)≤p:=by exact_mod_cast hp
  have hr:1-(p:ℝ)⁻¹≠0:=by
    have:=(inv_lt_one₀ (by linarith:0<(p:ℝ))).mpr (by linarith:1<(p:ℝ))
    linarith
  have hc:((1-(p:ℝ)⁻¹:ℝ):ℂ)≠0:=by exact_mod_cast hr
  simpa using hc
theorem O7 {ι:Type*} [Fintype ι] (b:ι → ℤ) {p:ℕ} (hp:2≤p) :
    jG p 0 (gP b p) (dM b) (fun _=>0) =
      (d5 (𝒝.image b) p:ℂ):=by
  rw [gP,dM,s9 p 0 _ _ _ _
    (fun r hr=>by rcases 𝒱.mp hr with ⟨i,_,hi⟩; exact ⟨i,hi⟩)
    (fun r hr=>by rcases 𝒱.mp hr with ⟨i,_,hi⟩; exact ⟨i,hi⟩)
    (oK hp)]
  simp only [𝖉,sub_zero,zpow_neg,zpow_natCast,d5,g7, 𝔾,𝒷]
  push_cast
  simp only [div_eq_mul_inv]
  ring
theorem Nj (H:Finset ℤ) (p:ℕ) (a:ℤ) :
    g7 (insert a H) p = ((H.image fun b=>b%(p:ℤ)).erase (a%(p:ℤ))).card+1:=by
  unfold g7
  rw [Finset.image_insert]
  have h:=Finset.card_erase_add_one (𝓗 (a%(p:ℤ))
    (H.image fun b=>b%(p:ℤ)))
  simpa only [Finset.erase_insert_eq_erase] using h.symm
theorem QZ {ι:Type*} [Fintype ι] (b:ι → ℤ) (a:ℤ)
    (ha:∀ i,b i≠a) {p:ℕ} (hp:2≤p) :
    jG p 1 (d6 b p a) (dM b) (fun _=>0) =
      (d5 (insert a (𝒝.image b)) p:ℂ):=by
  have ha':a∉𝒝.image b:=by
    simpa only [𝒱,𝒥,true_and,not_exists] using ha
  rw [d6,dM,s9 p 1 _ _ _ _
    (fun r hr=>by
      rcases 𝒱.mp (𝓶.mp hr).2 with ⟨i,_,hi⟩
      exact ⟨i,hi⟩)
    (fun r hr=>by rcases 𝒱.mp hr with ⟨i,_,hi⟩; exact ⟨i,hi⟩)
    (oK hp)]
  have hp0:(p:ℂ)≠0:=by exact_mod_cast (by omega:p≠0)
  have hp1:(p:ℂ)-1≠0:=by
    intro he
    have hh:(p:ℂ)=1:=sub_eq_zero.mp he
    have:p=1:=by exact_mod_cast hh
    omega
  have Yr:=oK hp
  simp only [𝓱,zpow_neg,zpow_natCast,d5,
    Nj,𝔯 ha',𝔾,𝒷]
  push_cast
  rw [pow_succ]
  field_simp
  ring
theorem jI {ι:Type*} {f:ι → ℂ}
    (hf:Summable (fun i=>‖f i-1‖)):Multipliable f:=by
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hf
theorem uY {ι:Type*} {f:ι → ℂ}
    (hf:Summable (fun i=>‖f i-1‖)) :
    ‖(∏' i,f i)-1‖≤𝒤 (∑' i,‖f i-1‖)-1:=by
  have hm:=jI hf
  apply le_of_tendsto ((hm.hasProd.sub_const 1).norm)
  filter_upwards [] with S
  calc
    _ ≤ 𝒤 (∑ i∈S,‖f i-1‖)-1:=by
      simpa only [add_sub_cancel] using Finset.norm_prod_one_add_sub_one_le S (fun i=>f i-1)
    _ ≤ _:=sub_le_sub_right (𝓡.mpr (hf.sum_le_tsum S (fun _ _=>norm_nonneg _))) 1
theorem zP {ι:Type*} (S:Finset ι) {f:ι → ℂ}
    (hf:Summable (fun i=>‖f i-1‖)) :
    (∏' i,f i) = (∏ i∈S,f i)*(∏' i:{i // i∉S},f i):=by
  classical
  have hs:=jI (hf.subtype (fun i=>i∈S))
  have ht:=jI (hf.subtype (fun i=>i∉S))
  have hh:=hs.tprod_mul_tprod_compl ht
  rw [Finset.tprod_subtype'] at hh
  exact hh.symm
theorem zQ {ι:Type*} (S:Finset ι) {f:ι → ℂ}
    (hf:Summable (fun i=>‖f i-1‖)) :
    ‖(∏' i,f i)-(∏ i∈S,f i)‖ ≤
      ‖∏ i∈S,f i‖*(𝒤 (∑' i:{i // i∉S},‖f i-1‖)-1):=by
  rw [zP S hf,← mul_sub_one,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (uY (hf.subtype (fun i=>i∉S))) (norm_nonneg _)
theorem Mj {ι:Type*} (S:Finset ι) {f g:ι → ℂ}
    (hf:Summable (fun i=>‖f i-1‖)) (hg:Summable (fun i=>‖g i-1‖))
    (B e:ι → ℝ) (hB:∀ i∈S,1≤B i)
    (hfn:∀ i∈S,‖f i‖≤B i) (hgn:∀ i∈S,‖g i‖≤B i)
    (he:∀ i∈S,‖f i-g i‖≤e i) :
    ‖(∏' i,f i)-(∏' i,g i)‖ ≤ (∏ i∈S,B i)*
      ((∑ i∈S,e i)+(𝒤 (∑' i:{i // i∉S},‖f i-1‖)-1)+
        (𝒤 (∑' i:{i // i∉S},‖g i-1‖)-1)):=by
  have hpf:‖∏ i∈S,f i‖≤∏ i∈S,B i:=by
    rw [norm_prod]
    exact 𝓪 (fun _ _=>norm_nonneg _) hfn
  have hpg:‖∏ i∈S,g i‖≤∏ i∈S,B i:=by
    rw [norm_prod]
    exact 𝓪 (fun _ _=>norm_nonneg _) hgn
  have hdf:=zQ S hf
  have hdg:=zQ S hg
  have hp:=q8 S f g B e hB hfn hgn he
  have hfp:0≤𝒤 (∑' i:{i // i∉S},‖f i-1‖)-1 :=
    sub_nonneg.mpr (𝔅 (tsum_nonneg fun _=>norm_nonneg _))
  have hgp:0≤𝒤 (∑' i:{i // i∉S},‖g i-1‖)-1 :=
    sub_nonneg.mpr (𝔅 (tsum_nonneg fun _=>norm_nonneg _))
  have htri:=norm_sub_le_norm_sub_add_norm_sub (∏' i,f i) (∏ i∈S,f i) (∏' i,g i)
  have Vq:=norm_sub_le_norm_sub_add_norm_sub (∏ i∈S,f i) (∏ i∈S,g i) (∏' i,g i)
  rw [norm_sub_rev (∏ i∈S,g i)] at Vq
  calc
    _ ≤ ‖(∏' i,f i)-(∏ i∈S,f i)‖+‖(∏ i∈S,f i)-(∏ i∈S,g i)‖+
        ‖(∏' i,g i)-(∏ i∈S,g i)‖:=by linarith
    _ ≤ (∏ i∈S,B i)*(𝒤 (∑' i:{i // i∉S},‖f i-1‖)-1)+
        (∏ i∈S,B i)*(∑ i∈S,e i)+
        (∏ i∈S,B i)*(𝒤 (∑' i:{i // i∉S},‖g i-1‖)-1):=by
      exact add_le_add (add_le_add (hdf.trans (mul_le_mul_of_nonneg_right hpf hfp)) hp)
        (hdg.trans (mul_le_mul_of_nonneg_right hpg hgp))
    _ = _:=by ring
theorem Db {ι:Type*} (S:Finset ι) (n:ι → ℕ)
    (hn:𝒢 n) {y:ℕ} (hy:0<y) (hl:∀ i∈S,y<n i) :
    (∑ i∈S,(1:ℝ)/(n i:ℝ)^2) ≤ 1/(y:ℝ):=by
  classical
  rw [← 𝕌 (f:=fun k:ℕ=>(1:ℝ)/(k:ℝ)^2) (fun _ _ _ _ h=>hn h)]
  apply CY hy
  intro k hk
  rcases 𝒱.mp hk with ⟨i,hi,rfl⟩
  exact hl i hi
theorem oY {ι:Type*} (n:ι → ℕ)
    (hn:𝒢 n) {y:ℕ} (hy:0<y) (hl:∀ i,y<n i)
    (f:ι → ℝ) {K:ℝ} (hK:0≤K) (hf:∀ i,0≤f i)
    (hbound:∀ i,f i≤K/(n i:ℝ)^2) :
    Summable f ∧ (∑' i,f i)≤K/(y:ℝ):=by
  have hh (S:Finset ι):(∑ i∈S,f i)≤K/(y:ℝ):=by
    calc
      _ ≤ ∑ i∈S,K/(n i:ℝ)^2:=𝒨 fun i _=>hbound i
      _ = K*(∑ i∈S,(1:ℝ)/(n i:ℝ)^2):=by rw [𝒦]; simp [div_eq_mul_inv]
      _ ≤ K*(1/(y:ℝ)):=mul_le_mul_of_nonneg_left
        (Db S n hn hy (fun i _=>hl i)) hK
      _ = _:=by ring
  exact ⟨summable_of_sum_le hf hh,Real.tsum_le_of_sum_le hf hh⟩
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
section O8
open scoped FourierTransform SchwartzMap
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
noncomputable def Jw:V ≃L[ℝ] V :=
  Units.mk0 ((2*Real.pi)⁻¹) (inv_ne_zero (by positivity)) • ContinuousLinearEquiv.refl ℝ V
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem xG (u:V) :
    Jw u = (2*Real.pi)⁻¹ • u:=rfl
noncomputable def je (G:SchwartzMap V ℂ):SchwartzMap V ℂ :=
  (((2*Real.pi)^Module.finrank ℝ V)⁻¹:ℝ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Jw (𝓕⁻ G)
theorem Ml (G:SchwartzMap V ℂ) (v:V) :
    (∫ u:V,je G u * 𝒵 (-𝓚*(inner ℝ u v:ℂ))) = G v:=by
  let A:ℝ:=2*Real.pi
  have hA:0<A:=by dsimp [A]; positivity
  let f:=fun u:V=>(𝓕⁻ G) u * 𝒵 (-𝓚*((A*inner ℝ u v:ℝ):ℂ))
  have TQ:(∫ u:V,f (A⁻¹ • u)) = A^Module.finrank ℝ V • ∫ u:V,f u:=by
    simpa only [inv_pow,inv_inv] using Measure.integral_comp_smul_of_nonneg volume f A⁻¹ (hR:= (inv_pos.mpr hA).le)
  have hinv:(∫ u:V,f u) = G v:=by
    have hh:=congrArg (fun H:SchwartzMap V ℂ=>H v) (FourierTransform.fourier_fourierInv_eq (F:=SchwartzMap V ℂ) G)
    rw [SchwartzMap.fourier_coe,Real.fourier_eq'] at hh
    convert hh using 1
    apply integral_congr_ae
    filter_upwards [] with u
    dsimp only [f,A]
    rw [smul_eq_mul,mul_comm]
    congr 2
    push_cast
    ring_nf
  calc
    _ = ∫ u:V,(A^Module.finrank ℝ V)⁻¹ • f (A⁻¹ • u):=by
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [je,smul_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply,𝓅,
        xG]
      dsimp only [f,A]
      rw [real_inner_smul_left]
      have ht:2*Real.pi*((2*Real.pi)⁻¹*inner ℝ u v) = inner ℝ u v:=by field_simp
      rw [ht]
      simp only [𝕂,mul_assoc]
    _ = (A^Module.finrank ℝ V)⁻¹ • ∫ u:V,f (A⁻¹ • u):=integral_smul _ _
    _ = (A^Module.finrank ℝ V)⁻¹ • (A^Module.finrank ℝ V • G v):=by rw [TQ,hinv]
    _ = G v:=by rw [smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hA.ne'),one_smul]
noncomputable def qK (ℓ:V →L[ℝ] ℝ) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F):SchwartzMap V ℂ :=
  (show HasCompactSupport (fun v=>𝒵 (ℓ v:ℂ)*F v) from hF.mul_left).toSchwartzMap
    (((𝔆.contDiff.comp ℓ.contDiff).cexp).mul hFs)
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem BG (ℓ:V →L[ℝ] ℝ) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (v:V) :
    qK ℓ F hF hFs v = 𝒵 (ℓ v:ℂ)*F v:=rfl
noncomputable def bU (ℓ:V →L[ℝ] ℝ) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F):SchwartzMap V ℂ :=
  je (qK ℓ F hF hFs)
theorem qv (ℓ:V →L[ℝ] ℝ) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (v:V) :
    (∫ u:V,bU ℓ F hF hFs u * 𝒵 (-(ℓ v:ℂ)-𝓚*(inner ℝ u v:ℂ))) = F v:=by
  calc
    _ = 𝒵 (-(ℓ v:ℂ)) *
        ∫ u:V,bU ℓ F hF hFs u * 𝒵 (-𝓚*(inner ℝ u v:ℂ)):=by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with u
      rw [sub_eq_add_neg,𝕹]
      ring_nf
    _ = 𝒵 (-(ℓ v:ℂ)) * (𝒵 (ℓ v:ℂ)*F v):=by
      rw [bU,Ml,BG]
    _ = F v:=by rw [← mul_assoc,← 𝕹]; simp
end O8
def g8 (y:ℕ):Finset 𝒠:=(𝓢 y).subtype 𝒯
@[simp] theorem o8 (y:ℕ) (p:𝒠) :
    p∈g8 y ↔ (p:ℕ)≤y:=by
  exact (𝕟 (p:=𝒯) (s:=𝓢 y) (a:=p)).trans
    (by rw [𝓻]; exact and_iff_left p.property)
noncomputable def g5 {ι:Type*} (δ:ℕ) (A:ℕ → Finset (Finset ι))
    (B:Finset (Finset ι)) (z:ι → ℂ):ℂ :=
  ∏' p:𝒠,jG p δ (A p) B z
noncomputable def dS (m:ℕ):ℝ :=
  (1+m)*(4*(m:ℝ)^2*2^m+2*m)+2*m+2*(m:ℝ)^2
theorem kd (m:ℕ):0≤dS m:=by
  unfold dS
  positivity
theorem n9 {ι:Type*} {δ:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι))
    (z:ι → ℂ) (hz:∀ i,0≤(z i).re) {y:ℕ} (hy:0<y)
    (hgen:∀ p:𝒠,y<(p:ℕ) → A p=B) :
    Summable (fun p:𝒠=>‖jG p δ (A p) B z-1‖):=by
  apply (g8 y).summable_compl_iff.mp
  apply (oY
    (fun p:{p:𝒠 // p∉g8 y}=>(p.val:ℕ))
    (fun _ _ he=>Subtype.ext (Subtype.ext he)) hy
    (fun p=>by have:=p.property; simp only [o8,not_le] at this; exact this)
    (fun p=>‖jG p.val δ (A p.val) B z-1‖)
    (kd B.card) (fun _=>norm_nonneg _) ?_).1
  intro p
  have hp:y<(p.val:ℕ):=by
    have:=p.property
    simpa only [o8,not_le] using this
  rw [hgen p.val hp]
  exact Da p.val.property.two_le hδ B z (fun _ _ i _=>hz i)
theorem Dd {ι:Type*} {δ:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι))
    (z:ι → ℂ) (hz:∀ i,0≤(z i).re) {y:ℕ} (hy:0<y)
    (hgen:∀ p:𝒠,y<(p:ℕ) → A p=B) :
    (∑' p:{p:𝒠 // p∉g8 y},‖jG p.val δ (A p.val) B z-1‖) ≤
      dS B.card/(y:ℝ):=by
  apply (oY
    (fun p:{p:𝒠 // p∉g8 y}=>(p.val:ℕ))
    (fun _ _ he=>Subtype.ext (Subtype.ext he)) hy
    (fun p=>by have:=p.property; simp only [o8,not_le] at this; exact this)
    (fun p=>‖jG p.val δ (A p.val) B z-1‖)
    (kd B.card) (fun _=>norm_nonneg _) ?_).2
  intro p
  have hp:y<(p.val:ℕ):=by
    have:=p.property
    simpa only [o8,not_le] using this
  rw [hgen p.val hp]
  exact Da p.val.property.two_le hδ B z (fun _ _ i _=>hz i)
noncomputable def c7 (y:ℕ):ℝ :=
  ∑ p∈g8 y,(p:ℝ)⁻¹
theorem Nk {ι:Type*} [Fintype ι] {δ:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι))
    (z:ι → ℂ) (hz:∀ i,0≤(z i).re) {y R:ℕ} (hy:2≤y)
    (hA:∀ p:𝒠,(A p).card≤R) (hB:B.card≤R)
    (hgen:∀ p:𝒠,y<(p:ℕ) → A p=B) :
    ‖g5 δ A B z-g5 δ A B (fun _=>0)‖ ≤ 𝒤 (4*R*c7 y)*
        (𝒤 (2*R)*6*R*𝒜 y*(∑ i,‖z i‖)*c7 y+
          2*(𝒤 (dS B.card/(y:ℝ))-1)):=by
  let Z:ℝ:=∑ i,‖z i‖
  have hZ:0≤Z:=𝒽 fun _ _=>norm_nonneg _
  have hy0:0<y:=by omega
  have Y4:(0:ℝ)<y:=by exact_mod_cast hy0
  have hly:0≤𝒜 (y:ℝ):=𝒬 (by exact_mod_cast (by omega:1≤y))
  have hf:=n9 hδ A B z hz hy0 hgen
  have hg:=n9 hδ A B (fun _=>0) (by simp) hy0 hgen
  let b:𝒠 → ℝ:=fun p=>𝒤 (4*R*(p:ℝ)⁻¹)
  let e:𝒠 → ℝ:=fun p=>𝒤 (2*R)*6*R*𝒜 y*Z*(p:ℝ)⁻¹
  have hbn (p:𝒠):1≤b p:=𝔅 (by positivity)
  have hnorm (w:ι → ℂ) (hw:∀ i,0≤(w i).re) (p:𝒠) :
      ‖jG p δ (A p) B w‖≤b p:=by
    apply (Om p.property.two_le hδ (A p) B w hw).trans
    apply 𝓡.mpr
    have haR:((A p).card:ℝ)≤R:=by exact_mod_cast hA p
    have hbR:(B.card:ℝ)≤R:=by exact_mod_cast hB
    have hp0:0≤(p:ℝ)⁻¹:=by positivity
    nlinarith
  have hd (p:𝒠) (hp:p∈g8 y) :
      ‖jG p δ (A p) B z-jG p δ (A p) B (fun _=>0)‖≤e p:=by
    have haR:((A p).card:ℝ)≤R:=by exact_mod_cast hA p
    have hbR:(B.card:ℝ)≤R:=by exact_mod_cast hB
    have hp0:(0:ℝ)<p:=by exact_mod_cast p.property.pos
    have hpl:0≤𝒜 (p:ℝ):=𝒬 (by exact_mod_cast p.property.one_le)
    have hpu:𝒜 (p:ℝ)≤𝒜 (y:ℝ) := 𝓋 hp0 (by exact_mod_cast (o8 y p).mp hp)
    have hp2:(p:ℝ)⁻¹≤1/2:=oF p.property.two_le
    have hpe:2*((A p).card+B.card)*(p:ℝ)⁻¹≤2*R:=by
      nlinarith [mul_nonneg (by positivity:(0:ℝ)≤R) (sub_nonneg.mpr hp2),
        mul_nonneg (show 0≤(p:ℝ)⁻¹ by positivity) (show (0:ℝ)≤2*R-((A p).card+B.card) by linarith)]
    have hpc:(2*(A p).card+4*B.card:ℝ)≤6*R:=by linarith
    calc
      _ ≤ 𝒤 (2*((A p).card+B.card)*(p:ℝ)⁻¹)*
          ((2*(A p).card+4*B.card)*(p:ℝ)⁻¹*𝒜 p*Z) :=
        Mh p.property.two_le hδ (A p) B z hz
      _ ≤ 𝒤 (2*R)*((6*R)*(p:ℝ)⁻¹*𝒜 y*Z):=by gcongr
      _ = e p:=by dsimp only [e]; ring
  have hh:=Mj (g8 y) hf hg b e
    (fun p _=>hbn p) (fun p _=>hnorm z hz p)
    (fun p _=>hnorm (fun _=>0) (by simp) p) hd
  have Wq:(∏ p∈g8 y,b p) = 𝒤 (4*R*c7 y):=by
    dsimp only [b,c7]
    rw [← 𝕑,𝒦]
  have W0:(∑ p∈g8 y,e p) = 𝒤 (2*R)*6*R*𝒜 y*Z*c7 y:=by
    simp only [e,c7,𝒦]
  have htf:=Dd hδ A B z hz hy0 hgen
  have htg:=Dd hδ A B (fun _=>0) (by simp) hy0 hgen
  rw [Wq,W0] at hh
  calc
    _ ≤ 𝒤 (4*R*c7 y)*
        (𝒤 (2*R)*6*R*𝒜 y*Z*c7 y+
          (𝒤 (dS B.card/(y:ℝ))-1)+
          (𝒤 (dS B.card/(y:ℝ))-1)):=by
      apply hh.trans
      gcongr
    _ = _:=by dsimp only [Z]; ring
theorem qO {a b:ℤ} {D p:ℕ}
    (ha:a.natAbs≤D) (hb:b.natAbs≤D) (hp:2*D<p)
    (hab:a%(p:ℤ)=b%(p:ℤ)):a=b:=by
  have hd:(p:ℤ)∣a-b:=𝕐
    (𝔓.mp hab)
  have UN:p∣(a-b).natAbs:=by
    simpa only [𝔄] using 𝕘.mpr hd
  have hlt:(a-b).natAbs<p:=by have:=đ a b; omega
  exact sub_eq_zero.mp (ĉ.mp (𝖊 UN hlt))
theorem Dh {ι:Type*} [Fintype ι] (b:ι → ℤ)
    {D p:ℕ} (hb:∀ i,(b i).natAbs≤D) (hp:2*D<p) :
    gP b p=dM b :=
  q9 b p (fun i j he=>qO (hb i) (hb j) hp he)
theorem v9 {ι:Type*} [Fintype ι] (b:ι → ℤ)
    (a:ℤ) (ha:∀ i,b i≠a) {D p:ℕ} (hb:∀ i,(b i).natAbs≤D)
    (UO:a.natAbs≤D) (hp:2*D<p) :
    d6 b p a=dM b :=
  yQ b p a
    (fun i j he=>qO (hb i) (hb j) hp he)
    (fun i he=>ha i (qO (hb i) UO hp he))
theorem oL {ι:Type*} [Fintype ι] (S:Finset (Finset ι)) :
    S.card≤2^𝒣 ι:=by
  classical
  simpa only [Fintype.card_finset] using 𝕛 S
theorem r8 (H:Finset ℤ) :
    HasProd (fun p:𝒠=>(d5 H p:ℂ)) (g9 H:ℂ):=by
  exact (F9 H).hasProd.map Complex.ofRealHom.toMonoidHom
    𝓼
theorem J4 {ι:Type*} [Fintype ι] (b:ι → ℤ) :
    g5 0 (gP b) (dM b) (fun _=>0) =
      (g9 (𝒝.image b):ℂ):=by
  rw [g5]
  exact ((r8 _).congr_fun fun p =>
    O7 b p.property.two_le).tprod_eq
theorem Mr {ι:Type*} [Fintype ι] (b:ι → ℤ) (a:ℤ)
    (ha:∀ i,b i≠a) :
    g5 1 (fun p=>d6 b p a) (dM b) (fun _=>0) =
      (g9 (insert a (𝒝.image b)):ℂ):=by
  rw [g5]
  exact ((r8 _).congr_fun fun p =>
    QZ b a ha p.property.two_le).tprod_eq
theorem Q7 {ι:Type*} {p:ℕ} (hp:0<p)
    (z:ι → ℂ) (S:Finset ι) :
    (p:ℂ)^(-(1+∑ i∈S,z i)) = (p:ℂ)⁻¹*bY p z S:=by
  have hp0:(p:ℂ)≠0:=by exact_mod_cast hp.ne'
  rw [Complex.cpow_def_of_ne_zero hp0,← 𝕙]
  rw [show (𝒜 p:ℂ)*(-(1+∑ i∈S,z i)) =
    -(𝒜 p:ℂ)+(-(𝒜 p:ℂ)*(∑ i∈S,z i)) by ring, 𝕹,Complex.exp_neg,𝕙,Complex.exp_log hp0]
  simp only [bY,𝕙]
noncomputable def lW {ι:Type*} (B:Finset (Finset ι)) (z:ι → ℂ):ℂ :=
  ∏ S∈B,riemannZeta (1+∑ i∈S,z i)^((-1:ℤ)^S.card)
theorem Lc {ι:Type*} (B:Finset (Finset ι)) (z:ι → ℂ)
    (hB:∀ S∈B,S.Nonempty) (hz:∀ i,0<(z i).re) :
    HasProd (fun p:𝒠 =>
      ∏ S∈B,(1-(p:ℂ)⁻¹*bY p z S)^(-((-1:ℤ)^S.card)))
      (lW B z):=by
  apply hasProd_prod
  intro S hS
  have hs:1<(1+∑ i∈S,z i).re:=by
    simp only [ċ,Complex.one_re,𝔝]
    exact lt_add_of_pos_right _ (Finset.sum_pos (fun i _=>hz i) (hB S hS))
  have he:=riemannZeta_eulerProduct_hasProd hs
  have hc (p:𝒠):(p:ℂ)^(-(1+∑ i∈S,z i)) =
      (p:ℂ)⁻¹*bY p z S:=Q7 p.property.pos z S
  rcases qJ S.card with hp | hn
  · simpa only [hp,zpow_neg_one,zpow_one,hc] using he
  · have he':=he.inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)
    simpa only [hn,neg_neg,zpow_one,zpow_neg_one,inv_inv,hc] using he'
theorem J6 {ι:Type*} {p:ℕ} (hp:2≤p)
    (z:ι → ℂ) (S:Finset ι) (hz:∀ i∈S,0≤(z i).re) :
    1-(p:ℂ)⁻¹*bY p z S ≠ 0:=by
  have hpR:(1:ℝ)<p:=by exact_mod_cast (by omega:1<p)
  have hb:=(kM (by omega) z S hz).trans_lt
    ((inv_lt_one₀ (by positivity:(0:ℝ)<p)).mpr hpR)
  intro he
  rw [← sub_eq_zero.mp he,norm_one] at hb
  exact hb.false
theorem O9 {ι:Type*} {p:ℕ} (hp:2≤p) (δ:ℕ)
    (A B:Finset (Finset ι)) (z:ι → ℂ) (hz:∀ i,0≤(z i).re) :
    kB p δ A z = jG p δ A B z *
      ∏ S∈B,(1-(p:ℂ)⁻¹*bY p z S)^(-((-1:ℤ)^S.card)):=by
  rw [jG,mul_assoc,← 𝓒]
  have he:(∏ S∈B,(1-(p:ℂ)⁻¹*bY p z S)^((-1:ℤ)^S.card) *
      (1-(p:ℂ)⁻¹*bY p z S)^(-((-1:ℤ)^S.card))) = 1:=by
    apply Finset.prod_eq_one
    intro S _
    rw [← zpow_add₀ (J6 hp z S (fun i _=>hz i)),add_neg_cancel,
      zpow_zero]
  rw [he,mul_one]
theorem SY {ι:Type*} (δ:ℕ)
    (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι)) (z:ι → ℂ)
    (hB:∀ S∈B,S.Nonempty) (hz:∀ i,0<(z i).re) {H:ℂ}
    (hH:HasProd (fun p:𝒠=>jG p δ (A p) B z) H) :
    HasProd (fun p:𝒠=>kB p δ (A p) z) (H*lW B z):=by
  exact (hH.mul (Lc B z hB hz)).congr_fun fun p =>
    O9 p.property.two_le δ (A p) B z (fun i=>(hz i).le)
abbrev fq {κ:Type*} (A:κ → Type*) :=
  Σ P:Finset κ,(p:P) → A p
noncomputable def jv {κ:Type*} {A:κ → Type*}
    (w:(p:κ) → A p → ℂ) (c:fq A):ℂ :=
  ∏ p:c.1,w p (c.2 p)
noncomputable def jw {κ:Type*} [DecidableEq κ] {A:κ → Type*} [∀ p,Fintype (A p)]
    (w:(p:κ) → A p → ℂ) (p:κ):ℝ:=∑ a,‖w p a‖
theorem kH {κ:Type*} [DecidableEq κ] {A:κ → Type*} [∀ p,Fintype (A p)]
    (w:(p:κ) → A p → ℂ) (p:κ):0≤jw w p := 𝒽 fun _ _=>norm_nonneg _
theorem Dj {κ:Type*} [DecidableEq κ] {A:κ → Type*} [∀ p,Fintype (A p)]
    (w:(p:κ) → A p → ℂ) (P:Finset κ) :
    (∑ c:(p:P) → A p,‖jv w ⟨P,c⟩‖) = ∏ p∈P,jw w p:=by
  classical
  simp only [jv,norm_prod,jw]
  rw [← 𝕭 (fun (p:P) (a:A p)=>‖w p a‖)]
  exact 𝔬 P (fun p=>∑ a,‖w p a‖)
theorem Sz {κ:Type*} [DecidableEq κ] {A:κ → Type*} [∀ p,Fintype (A p)]
    (w:(p:κ) → A p → ℂ) (P:Finset κ) :
    (∑ c:(p:P) → A p,jv w ⟨P,c⟩) = ∏ p∈P,∑ a,w p a:=by
  classical
  simp only [jv]
  rw [← 𝕭 (fun (p:P) (a:A p)=>w p a)]
  exact 𝔬 P (fun p=>∑ a,w p a)
theorem oM {κ:Type*} [DecidableEq κ] {A:κ → Type*} [∀ p,Fintype (A p)]
    (w:(p:κ) → A p → ℂ) (hw:Summable (jw w)) :
    Summable (fun c:fq A=>‖jv w c‖):=by
  classical
  apply (summable_sigma_of_nonneg (fun _=>norm_nonneg _)).mpr
  refine ⟨fun _=>(hasSum_fintype _).summable,?_⟩
  simp_rw [tsum_fintype,Dj]
  exact summable_finsetProd_of_summable_nonneg (kH w) hw
theorem Pd {κ:Type*} [DecidableEq κ] {A:κ → Type*} [∀ p,Fintype (A p)]
    (w:(p:κ) → A p → ℂ) (hw:Summable (jw w)) :
    HasProd (fun p=>1+∑ a,w p a) (∑' c:fq A,jv w c):=by
  classical
  have hs:=(oM w hw).of_norm
  apply hasProd_one_add_of_hasSum_prod
  exact hs.hasSum.sigma fun P=>by
    simpa only [Sz] using
      hasSum_fintype (fun c:(p:P) → A p=>jv w ⟨P,c⟩)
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
theorem Ka {κ:Type*} [DecidableEq κ] {A:κ → Type*} [∀ p,Fintype (A p)]
    (w:(p:κ) → A p → ℂ) (hw:Summable (jw w)) :
    (∑' c:fq A,‖jv w c‖) ≤ 𝒤 (∑' p,jw w p):=by
  classical
  have hc:=oM w hw
  rw [hc.tsum_sigma]
  simp_rw [tsum_fintype,Dj]
  have hs:=summable_finsetProd_of_summable_nonneg (kH w) hw
  apply hs.tsum_le_of_sum_le
  intro T
  calc
    _ ≤ ∑ s∈(T.biUnion id).powerset,∏ p∈s,jw w p := 𝒼 (fun s hs=>𝔲.mpr
        (Finset.subset_biUnion_of_mem id hs))
        (fun s _ _=>𝖝 fun _ _=>kH w _)
    _ = ∏ p∈T.biUnion id,(1+jw w p):=(Finset.prod_one_add _).symm
    _ ≤ 𝒤 (∑ p∈T.biUnion id,jw w p) :=
      Real.prod_one_add_le_exp_sum _ (kH w)
    _ ≤ _:=𝓡.mpr (hw.sum_le_tsum _ fun p _=>kH w p)
theorem Ja {ι:Type*} {p:ℕ} (hp:1≤p)
    (z:ι → ℂ) (S:Finset ι) (hS:S.Nonempty) {ε:ℝ} (hε:0≤ε)
    (hz:∀ i∈S,ε≤(z i).re) :
    ‖bY p z S‖ ≤ (p:ℝ)^(-ε):=by
  have hpR:(0:ℝ)<p:=by exact_mod_cast (by omega:0<p)
  have hl:0≤𝒜 (p:ℝ):=𝒬 (by exact_mod_cast hp)
  obtain ⟨i,hi⟩:=hS
  have hs:ε≤∑ j∈S,(z j).re:=(hz i hi).trans
    (𝔫 (fun j hj=>hε.trans (hz j hj)) hi)
  rw [bY,𝔋,𝓾 hpR]
  apply 𝓡.mpr
  simp only [𝓿,𝕓,𝔞,𝕼, 𝔟,neg_zero,zero_mul,sub_zero,𝔝]
  nlinarith
noncomputable def oG {ι:Type*} (δ:ℕ) (z:ι → ℂ)
    (p:𝒠) (S:Finset ι):ℂ :=
  ((p:ℂ)-δ)⁻¹*((-1:ℂ)^S.card*bY p z S)
theorem EU {ι:Type*} {δ:ℕ} (hδ:δ≤1)
    (z:ι → ℂ) (p:𝒠) (S:Finset ι) (hS:S.Nonempty)
    {ε:ℝ} (hε:0≤ε) (hz:∀ i∈S,ε≤(z i).re) :
    ‖oG δ z p S‖ ≤ 2/(p:ℝ)^(1+ε):=by
  have hd:=v8 p.property.two_le hδ
  have he':‖(p:ℂ)-δ‖ = (p:ℝ)-δ:=by
    have h:=Complex.norm_of_nonneg hd.1.le
    simpa using h
  have hp0:(0:ℝ)<p:=by exact_mod_cast p.property.pos
  calc
    _ = ((p:ℝ)-δ)⁻¹*‖bY p z S‖:=by
      simp only [oG,norm_mul,norm_inv,he',norm_pow,norm_neg,
        norm_one,one_pow,one_mul]
    _ ≤ (2*(p:ℝ)⁻¹)*(p:ℝ)^(-ε) :=
      mul_le_mul hd.2.1 (Ja p.property.one_le z S hS hε hz)
        (norm_nonneg _) (by positivity)
    _ = _:=by rw [𝔭 hp0.le,𝔇 hp0,𝓩]; field_simp
theorem EW {s:ℝ} (hs:1<s) :
    (∑' p:𝒠,1/(p:ℝ)^s) ≤ 𝒜 (riemannZeta (s:ℂ)).re:=by
  have hsum:Summable (fun n:ℕ=>𝒧 n / ((n:ℝ)^s*𝒜 n)) :=
    (𝓮.mpr hs).of_nonneg_of_le
      (l8 s) (C9 s)
  have hprime:=(𝓮.mpr hs).comp_injective
    (fun p q:𝒠=>Subtype.ext)
  have he (p:𝒠) :
      𝒧 (p:ℕ)/((p:ℝ)^s*𝒜 (p:ℝ)) = 1/(p:ℝ)^s:=by
    have hl:𝒜 (p:ℝ)≠0:=(𝔍 (by exact_mod_cast p.property.one_lt)).ne'
    rw [𝓽 p.property]
    field_simp
  rw [log_riemannZeta_eq hs]
  apply hprime.tsum_le_tsum_of_inj (fun p:𝒠=>(p:ℕ)) (fun _ _=>Subtype.ext)
    (fun n _=>l8 s n) (fun p=>(he p).symm.le) hsum
noncomputable def ko {ι:Type*} (δ:ℕ) (A:ℕ → Finset (Finset ι))
    (z:ι → ℂ) (p:𝒠) (S:{S // S∈A p}):ℂ:=oG δ z p S
theorem tj {ι:Type*} {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (z:ι → ℂ) {ε:ℝ} (hε:0≤ε)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (hz:∀ i,ε≤(z i).re) (p:𝒠) :
    jw (ko δ A z) p ≤ (2*R)/(p:ℝ)^(1+ε):=by
  classical
  have hb:∀ S:{S // S∈A p},‖ko δ A z p S‖ ≤ 2/(p:ℝ)^(1+ε) :=
    fun S=>EU hδ z p S (hA p S S.property) hε (fun _ _=>hz _)
  have hh:=𝒨 (s:=𝒝) (fun S _=>hb S)
  have hs:((A p).card:ℝ) ≤ R:=by exact_mod_cast hR p
  simp only [𝓂,nsmul_eq_mul,𝓁,Fintype.card_coe] at hh
  exact hh.trans (by calc
    _ ≤ (R:ℝ)*(2/(p:ℝ)^(1+ε)):=mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _:=by ring)
theorem lX {ι:Type*} {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (z:ι → ℂ) {ε:ℝ} (hε:0<ε)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (hz:∀ i,ε≤(z i).re) :
    Summable (jw (ko δ A z)):=by
  have hs:=(𝓮.mpr (by linarith:1<1+ε)).comp_injective
    (fun p q:𝒠=>Subtype.ext)
  have hs':Summable (fun p:𝒠=>(2*R)/(p:ℝ)^(1+ε)):=by
    simpa only [𝒷,mul_one_div] using hs.mul_left (2*R:ℝ)
  exact hs'.of_nonneg_of_le (kH _) (tj hδ A z
    hε.le hA hR hz)
theorem Kd {ι:Type*} {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (z:ι → ℂ) {ε:ℝ} (hε:0<ε)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (hz:∀ i,ε≤(z i).re) :
    HasProd (fun p:𝒠=>kB p δ (A p) z)
      (∑' c:fq (fun p:𝒠=>{S // S∈A p}),
        jv (ko δ A z) c):=by
  apply (Pd _ (lX hδ A z hε hA hR hz)).congr_fun
  intro p
  simp only [kB,ko,oG,← 𝒦,
    ]
  congr 2
  exact (𝒿 (A p) (fun S=>(-1:ℂ)^S.card*bY p z S)).symm
theorem Dk {ι:Type*} {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (z:ι → ℂ) {ε:ℝ} (hε:0<ε)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (hz:∀ i,ε≤(z i).re) :
    (∑' c:fq (fun p:𝒠=>{S // S∈A p}),
        ‖jv (ko δ A z) c‖) ≤ 𝒤 ((2*R)*𝒜 (riemannZeta ((1+ε:ℝ):ℂ)).re):=by
  have hsum:=lX hδ A z hε hA hR hz
  refine (Ka _ hsum).trans (𝓡.mpr ?_)
  have hs:=(𝓮.mpr (by linarith:1<1+ε)).comp_injective
    (fun p q:𝒠=>Subtype.ext)
  have hs':Summable (fun p:𝒠=>(2*R)/(p:ℝ)^(1+ε)):=by
    simpa only [𝒷,mul_one_div] using hs.mul_left (2*R:ℝ)
  calc
    _ ≤ ∑' p:𝒠,(2*R)/(p:ℝ)^(1+ε) :=
      hsum.tsum_le_tsum (tj hδ A z hε.le hA hR hz) hs'
    _ = (2*R:ℝ)*(∑' p:𝒠,1/(p:ℝ)^(1+ε)):=by
      simp only [← tsum_mul_left,mul_one_div]
    _ ≤ _:=mul_le_mul_of_nonneg_left (EW (by linarith)) (by positivity)
noncomputable def gI {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (p:𝒠):Finset ι:=by
  classical
  exact if hp:p∈c.1 then (c.2 ⟨p,hp⟩).val else ∅
@[simp] theorem jT {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) {p:𝒠} (hp:p∈c.1) :
    gI c p = (c.2 ⟨p,hp⟩).val:=by simp [gI,hp]
@[simp] theorem qw {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) {p:𝒠} (hp:p∉c.1) :
    gI c p = ∅:=by simp [gI,hp]
noncomputable def gC {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (i:ι):ℕ:=by
  classical
  exact ∏ p∈c.1.filter (fun p=>i∈gI c p),(p:ℕ)
theorem oN {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (i:ι) :
    Squarefree (gC c i):=by
  classical
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p _ q _ hpq
    exact Nat.coprime_iff_isRelPrime.mp ((𝕫 p.property q.property).mpr
      (fun he=>hpq (Subtype.ext he)))
  · intro p _
    exact p.property.prime.squarefree
theorem wc {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (p:𝒠) (i:ι) :
    (p:ℕ) ∣ gC c i ↔ i∈gI c p:=by
  classical
  rw [gC,p.property.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,hpq⟩
    have he:p=q:=Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hpq)
    simpa [he] using (𝒞.mp hq).2
  · intro hi
    have hp:p∈c.1:=by
      by_contra hn
      simp [qw c hn] at hi
    exact ⟨p,𝒞.mpr ⟨hp,hi⟩,dvd_refl _⟩
noncomputable def jE {ι:Type*} [Fintype ι] (d:ι → ℕ):Finset 𝒠:=by
  classical
  exact (𝒝.biUnion fun i=>(d i).primeFactors).subtype 𝒯
theorem BH {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,d i≠0) (p:𝒠):p∈jE d ↔ ∃ i,(p:ℕ)∣d i:=by
  classical
  refine (𝕟 (a:=(⟨p.val,p.property⟩:{n:ℕ // 𝒯 n}))).trans ?_
  simp only [𝔙,𝒥,true_and,𝓧,
    p.property,true_and]
  constructor
  · rintro ⟨i,hi,_⟩
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,hi,hd i⟩
noncomputable def dO {ι:Type*} [Fintype ι]
    (d:ι → ℕ) (p:𝒠):Finset ι:=by
  classical
  exact 𝒝.filter fun i=>(p:ℕ)∣d i
@[simp] theorem Pe {ι:Type*} [Fintype ι]
    (d:ι → ℕ) (p:𝒠) (i:ι):i∈dO d p ↔ (p:ℕ)∣d i:=by
  classical
  simp [dO]
theorem m4 {ι:Type*} [Fintype ι] (d:ι → ℕ)
    (hd:∀ i,d i≠0) (p:𝒠) :
    (dO d p).Nonempty ↔ p∈jE d:=by
  rw [BH hd]
  simp [Finset.Nonempty]
theorem EY {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (p:𝒠)
    (h:(gI c p).Nonempty):gI c p∈A p:=by
  classical
  by_cases hp:p∈c.1
  · rw [jT c hp]
    exact (c.2 ⟨p,hp⟩).property
  · simp [qw c hp] at h
theorem wA {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (p:𝒠) :
    dO (gC c) p = gI c p:=by
  ext i
  simp [wc]
theorem Qw {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (c:fq (fun p:𝒠=>{S // S∈A p})) :
    jE (gC c) = c.1:=by
  classical
  ext p
  rw [← m4 _ (fun i=>(oN c i).ne_zero),
    wA]
  by_cases hp:p∈c.1
  · simp only [hp,iff_true,jT c hp]
    exact hA p _ (c.2 ⟨p,hp⟩).property
  · simp [hp]
theorem RV {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    {c e:fq (fun p:𝒠=>{S // S∈A p})}
    (h:∀ p,gI c p = gI e p):c=e:=by
  classical
  have hc (p:𝒠):p∈c.1 ↔ (gI c p).Nonempty:=by
    by_cases hp:p∈c.1
    · simp only [hp,true_iff,jT c hp]
      exact hA p _ (c.2 ⟨p,hp⟩).property
    · simp [hp]
  have he (p:𝒠):p∈e.1 ↔ (gI e p).Nonempty:=by
    by_cases hp:p∈e.1
    · simp only [hp,true_iff,jT e hp]
      exact hA p _ (e.2 ⟨p,hp⟩).property
    · simp [hp]
  have hce:c.1=e.1:=Į fun p=>by rw [hc,he,h]
  rcases c with ⟨P,c⟩
  rcases e with ⟨Q,e⟩
  dsimp only at hce
  subst Q
  congr 1
  funext p
  apply Subtype.ext
  simpa only [jT ⟨P,c⟩ p.property,
    jT ⟨P,e⟩ p.property] using h p
def cZ {ι:Type*} [Fintype ι] (A:ℕ → Finset (Finset ι)) :=
  {d:ι → ℕ // (∀ i,Squarefree (d i)) ∧
    ∀ p:𝒠,(dO d p).Nonempty → dO d p∈A p}
noncomputable def ro {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    (d:cZ A):fq (fun p:𝒠=>{S // S∈A p}) :=
  ⟨jE d.val,fun p=>⟨dO d.val p,
    d.property.2 p ((m4 d.val
      (fun i=>(d.property.1 i).ne_zero) p).mpr p.property)⟩⟩
theorem Eo {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    (d:cZ A) (p:𝒠) :
    gI (ro d) p = dO d.val p:=by
  classical
  by_cases hp:p∈jE d.val
  · exact jT (ro d) hp
  · rw [qw (ro d) hp]
    apply Eq.symm
    exact Finset.not_nonempty_iff_eq_empty.mp (fun h=>hp
      ((m4 d.val (fun i=>(d.property.1 i).ne_zero) p).mp h))
theorem Gm {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    (d:cZ A):gC (ro d) = d.val:=by
  funext i
  apply (Nat.Squarefree.ext_iff (oN _ i) (d.property.1 i)).mpr
  intro p hp
  let p':𝒠:=⟨p,hp⟩
  exact (wc (ro d) p' i).trans
    ((Iff.of_eq (congrArg (fun S:Finset ι=>i∈S) (Eo d p'))).trans
      (Pe d.val p' i))
noncomputable def T8 {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})):cZ A :=
  ⟨gC c,oN c,fun p h=>by
    rw [wA] at h ⊢
    exact EY c p h⟩
noncomputable def qP {ι:Type*} [Fintype ι]
    (A:ℕ → Finset (Finset ι)) (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty) :
    fq (fun p:𝒠=>{S // S∈A p}) ≃ cZ A where
  toFun:=T8
  invFun:=ro
  left_inv c:=by
    apply RV hA
    intro p
    rw [Eo]
    exact wA c p
  right_inv d:=Subtype.ext (Gm d)
theorem Gp {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    {M:Type*} [CommMonoid M]
    (c:fq (fun p:𝒠=>{S // S∈A p})) (f:𝒠 → ι → M) :
    (∏ i,∏ p∈c.1.filter (fun p=>i∈gI c p),f p i) =
      ∏ p∈c.1,∏ i∈gI c p,f p i:=by
  classical
  simp_rw [𝕞]
  rw [Finset.prod_comm]
  apply 𝓄 rfl
  intro p _
  rw [← 𝕞]
  congr 1
  ext i
  simp
theorem Nl {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (i:ι) :
    𝒴 (gC c i) =
      ∏ _p∈c.1.filter (fun p=>i∈gI c p),(-1:ℤ):=by
  classical
  unfold gC
  rw [𝕱 (fun p:𝒠=>(p:ℕ))
    Ĝ _ (fun p _ q _ hpq =>
      (𝕫 p.property q.property).mpr (fun h=>hpq (Subtype.ext h)))]
  apply 𝓄 rfl
  intro p _
  exact ě p.property
theorem Gq {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) :
    (∏ i,𝒴 (gC c i)) =
      ∏ p∈c.1,(-1:ℤ)^(gI c p).card:=by
  classical
  simp_rw [Nl]
  rw [Gp c (fun _ _=>(-1:ℤ))]
  simp only [𝔣]
theorem Q8 {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (i:ι) :
    𝒜 (gC c i) =
      ∑ p∈c.1.filter (fun p=>i∈gI c p),𝒜 (p:ℕ):=by
  classical
  rw [gC,𝔚]
  exact Ħ (fun p _=>by exact_mod_cast p.property.ne_zero)
theorem Ld {ι:Type*} (p:ℕ) (z:ι → ℂ) (S:Finset ι) :
    bY p z S = ∏ i∈S,𝒵 (-(𝒜 p:ℂ)*z i):=by
  rw [bY,𝒦,𝕏]
theorem Qy {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (z:ι → ℂ) :
    (∏ p∈c.1,bY p z (gI c p)) = 𝒵 (-∑ i,(𝒜 (gC c i):ℂ)*z i):=by
  classical
  simp_rw [Ld]
  rw [← Gp c (fun p i=>𝒵 (-(𝒜 (p:ℕ):ℂ)*z i)),
    ← 𝔥,𝕏]
  apply 𝓄 rfl
  intro i _
  rw [← 𝕏,Q8,𝓉]
  congr 1
  simp only [𝓛,← 𝔥,neg_mul]
noncomputable def iz {ι:Type*} [Fintype ι] (δ:ℕ) (d:ι → ℕ):ℂ :=
  ∏ p∈jE d,((p:ℂ)-δ)⁻¹
noncomputable def aZ {ι:Type*} [Fintype ι] (δ:ℕ)
    (d:ι → ℕ) (z:ι → ℂ):ℂ :=
  iz δ d * (∏ i,(𝒴 (d i):ℂ)) * 𝒵 (-∑ i,(𝒜 (d i):ℂ)*z i)
theorem kO {ι:Type*} [Fintype ι]
    {A:ℕ → Finset (Finset ι)} (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (δ:ℕ) (c:fq (fun p:𝒠=>{S // S∈A p})) (z:ι → ℂ) :
    jv (ko δ A z) c =
      aZ δ (gC c) z:=by
  classical
  have hcast:(∏ i,(𝒴 (gC c i):ℂ)) =
      ∏ p∈c.1,(-1:ℂ)^(gI c p).card:=by
    exact_mod_cast Gq c
  rw [aZ,iz,Qw hA c,hcast,
    ← Qy c z,← 𝓒,← 𝓒]
  unfold jv ko oG
  rw [← 𝔬 c.1]
  apply 𝓄 rfl
  intro p _
  rw [← jT c p.property]
  ring
theorem og {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (z:ι → ℂ) {ε:ℝ} (hε:0<ε)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (hz:∀ i,ε≤(z i).re) :
    Summable (fun d:cZ A=>‖aZ δ d.val z‖):=by
  apply (qP A hA).summable_iff.mp
  change Summable (fun c=>‖aZ δ (gC c) z‖)
  simp_rw [← kO hA δ]
  exact oM _ (lX hδ A z hε hA hR hz)
theorem Ph {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (z:ι → ℂ) {ε:ℝ} (hε:0<ε)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (hz:∀ i,ε≤(z i).re) :
    HasProd (fun p:𝒠=>kB p δ (A p) z)
      (∑' d:cZ A,aZ δ d.val z):=by
  rw [← (qP A hA).tsum_eq
    (fun d=>aZ δ d.val z)]
  change HasProd _ (∑' c,aZ δ (gC c) z)
  simp_rw [← kO hA δ]
  exact Kd hδ A z hε hA hR hz
theorem Kh {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (z:ι → ℂ) {ε:ℝ} (hε:0<ε)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (hz:∀ i,ε≤(z i).re) :
    (∑' d:cZ A,‖aZ δ d.val z‖) ≤ 𝒤 ((2*R)*𝒜 (riemannZeta ((1+ε:ℝ):ℂ)).re):=by
  rw [← (qP A hA).tsum_eq
    (fun d=>‖aZ δ d.val z‖)]
  change (∑' c,‖aZ δ (gC c) z‖) ≤ _
  simp_rw [← kO hA δ]
  exact Dk hδ A z hε hA hR hz
theorem Nm {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι)) (z:ι → ℂ) {ε:ℝ} (hε:0<ε)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (hz:∀ i,ε≤(z i).re)
    (hB:∀ S∈B,S.Nonempty) {H:ℂ}
    (hH:HasProd (fun p:𝒠=>jG p δ (A p) B z) H) :
    (∑' d:cZ A,aZ δ d.val z) =
      H*lW B z:=by
  exact (Ph hδ A z hε hA hR hz).unique
    (SY δ A B z hB (fun i=>hε.trans_le (hz i)) hH)
theorem Pk {ι:Type*} (s:Finset ι) (d:ι → ℕ)
    {p:ℕ} (hp:𝒯 p):p∣s.lcm d ↔ ∃ i∈s,p∣d i:=by
  classical
  induction s using 𝔀 with
  | empty=>simp [hp.not_dvd_one]
  | @insert i s hi ih =>
    rw [Ą]
    change p∣Nat.lcm (d i) (s.lcm d) ↔ _
    simp only [hp.dvd_lcm,ih,𝕇,exists_eq_or_imp]
theorem rD {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,d i≠0) :
    jE d = (bD d).primeFactors.subtype 𝒯:=by
  ext p
  change p∈jE d ↔
    (⟨p.val,p.property⟩:{n:ℕ // 𝒯 n})∈(bD d).primeFactors.subtype 𝒯
  rw [BH hd p,𝕟,𝓧]
  have hq0:𝒝.lcm d ≠ 0 :=
    (kS (fun i=>𝓰 (hd i))).ne'
  simp only [p.property,true_and,bD,Pk _ _ p.property, 𝒥,true_and]
  exact ⟨fun h=>⟨h,hq0⟩,fun h=>h.1⟩
theorem zR {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,Squarefree (d i)):bD d = ∏ p∈jE d,(p:ℕ):=by
  rw [rD (fun i=>(hd i).ne_zero)]
  change bD d = ĩ ((bD d).primeFactors.subtype 𝒯)
    (fun p:{n:ℕ // 𝒯 n}=>p.val)
  rw [𝖀 (fun p:ℕ=>p)
    (fun p hp=>𝓲 hp)]
  exact (𝓠 (qo hd)).symm
theorem zS {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,Squarefree (d i)) :
    (bD d).totient = ∏ p∈jE d,((p:ℕ)-1):=by
  rw [rD (fun i=>(hd i).ne_zero)]
  change (bD d).totient = ĩ ((bD d).primeFactors.subtype 𝒯)
    (fun p:{n:ℕ // 𝒯 n}=>p.val-1)
  rw [𝖀 (fun p:ℕ=>p-1)
    (fun p hp=>𝓲 hp)]
  rw [𝕧, 𝓠 (qo hd), İ (kS (fun i=>𝓰 (hd i).ne_zero)),one_mul]
theorem Np {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,Squarefree (d i)):iz 0 d = (bD d:ℂ)⁻¹:=by
  simp only [iz,𝖉,sub_zero,𝕍]
  rw [zR hd,𝔚]
theorem Oo {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,Squarefree (d i)):iz 1 d = ((bD d).totient:ℂ)⁻¹:=by
  simp only [iz,𝓱,𝕍]
  rw [zS hd,𝔚]
  congr 1
  apply 𝓄 rfl
  intro p _
  simp only [𝕵 p.property.one_le,𝓱]
open scoped ContDiff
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
noncomputable def aR (ι:Type*) [Fintype ι]:EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ∑ i,EuclideanSpace.proj i
@[simp] theorem oq {ι:Type*} [Fintype ι] (v:EuclideanSpace ℝ ι) :
    aR ι v = ∑ i,v i:=by simp [aR]
noncomputable def jR {ι:Type*} (L:ℝ) (d:ι → ℕ):EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i=>𝒜 (d i)/L)
@[simp] theorem Nq {ι:Type*} (L:ℝ) (d:ι → ℕ) (i:ι) :
    jR L d i = 𝒜 (d i)/L:=rfl
noncomputable def f6 {ι:Type*} (L:ℝ) (u:EuclideanSpace ℝ ι) (i:ι):ℂ :=
  (1+𝓚*(u i:ℂ))/(L:ℂ)
@[simp] theorem U6 {ι:Type*} (L:ℝ) (u:EuclideanSpace ℝ ι) (i:ι) :
    (f6 L u i).re = L⁻¹:=by
  simp [f6,Complex.div_ofReal_re]
theorem vH {ι:Type*} [Fintype ι] (δ:ℕ) (d:ι → ℕ)
    (z w:ι → ℂ) (h:∀ i,(z i).re=(w i).re) :
    ‖aZ δ d z‖ = ‖aZ δ d w‖:=by
  simp only [aZ,norm_mul,𝔋,𝕓, 𝔝,𝓿,𝔞,𝔟,zero_mul,
    sub_zero,h]
theorem kZ {ι:Type*} [Fintype ι] (δ:ℕ) (d:ι → ℕ)
    (L:ℝ) (u:EuclideanSpace ℝ ι) :
    ‖aZ δ d (f6 L u)‖ =
      ‖aZ δ d (fun _=>(L⁻¹:ℝ))‖:=by
  apply vH
  intro i
  simp
theorem l5 {ι:Type*} [Fintype ι]
    (δ:ℕ) (d:ι → ℕ) (L:ℝ) :
    Continuous (fun u:EuclideanSpace ℝ ι=>aZ δ d (f6 L u)):=by
  unfold aZ f6
  fun_prop
theorem Ra {ι:Type*} [Fintype ι] (L:ℝ) (d:ι → ℕ)
    (u:EuclideanSpace ℝ ι) :
    (∑ i,(𝒜 (d i):ℂ)*f6 L u i) =
      (aR ι (jR L d):ℂ) + 𝓚*(inner ℝ u (jR L d):ℂ):=by
  simp only [oq,𝓉,PiLp.inner_apply,
    Real.inner_apply,Nq,𝒦,
    ← 𝒻]
  apply 𝒡 rfl
  intro i _
  simp only [f6,𝒾,𝔖,div_eq_mul_inv]
  ring
theorem tq {ι:Type*} [Fintype ι]
    (δ:ℕ) (d:ι → ℕ) (L:ℝ) (F:EuclideanSpace ℝ ι → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) :
    (∫ u:EuclideanSpace ℝ ι,bU (aR ι) F hF hFs u *
      aZ δ d (f6 L u)) =
    iz δ d * (∏ i,(𝒴 (d i):ℂ)) *
      F (jR L d):=by
  simp only [aZ,Ra,neg_add_rev]
  rw [← qv (aR ι) F hF hFs (jR L d),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [sub_eq_add_neg]
  ring_nf
theorem rT {ι:Type*} [Fintype ι]
    (δ:ℕ) (d:ι → ℕ) (L:ℝ) (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) :
    Integrable (fun u=>Φ u * aZ δ d (f6 L u)):=by
  apply Φ.integrable.mul_bdd (l5 δ d L).aestronglyMeasurable
  filter_upwards [] with u
  exact (kZ δ d L u).le
noncomputable def lG {ι:Type*} [Fintype ι] (δ:ℕ)
    (A:ℕ → Finset (Finset ι)) (L:ℝ) (F:EuclideanSpace ℝ ι → ℂ):ℂ :=
  ∑' d:cZ A,
    iz δ d.val * (∏ i,(𝒴 (d.val i):ℂ)) *
      F (jR L d.val)
theorem r9 {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) {L:ℝ} (hL:0<L)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R)
    (F:EuclideanSpace ℝ ι → ℂ) (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) :
    lG δ A L F =
      ∫ u:EuclideanSpace ℝ ι,bU (aR ι) F hF hFs u *
        ∑' d:cZ A,aZ δ d.val (f6 L u):=by
  let:Countable (cZ A):=by unfold cZ; infer_instance
  let Φ:=bU (aR ι) F hF hFs
  have hs:=og hδ A (fun _=>(L⁻¹:ℝ)) (inv_pos.mpr hL)
    hA hR (fun _=>le_rfl)
  have hint (d:cZ A) :
      Integrable (fun u=>Φ u * aZ δ d.val (f6 L u)) :=
    rT δ d.val L Φ
  have hsum:Summable (fun d:cZ A =>
      ∫ u:EuclideanSpace ℝ ι,‖Φ u*aZ δ d.val (f6 L u)‖):=by
    simp_rw [norm_mul,kZ,integral_mul_const]
    exact hs.mul_left _
  have he:=(hasSum_integral_of_summable_integral_norm hint hsum).tsum_eq
  simp only [tq,Φ] at he
  rw [lG,he]
  apply integral_congr_ae
  filter_upwards [] with u
  exact tsum_mul_left
theorem pQ {ι:Type*} [Fintype ι] (d b:ι → ℕ) :
    (∀ p:𝒠,(dO d p).Nonempty →
      dO d p∈gP (fun i=>(b i:ℤ)) p) ↔ qE d b:=by
  constructor
  · intro h p hp _ i j hi hj
    have hm:=h ⟨p,hp⟩ ⟨i,by simp [dO,hi]⟩
    rw [gP,dK] at hm
    have he:=hm.2 i (by simp [dO,hi]) j (by simp [dO,hj])
    change b i % p = b j % p
    exact_mod_cast he
  · intro h p hp
    rw [gP,dK]
    refine ⟨hp,?_⟩
    intro i hi j hj
    have hi':p.val∣d i:=by simpa [dO] using hi
    have hj':p.val∣d j:=by simpa [dO] using hj
    have hq:p.val∣bD d:=hi'.trans (𝔢 (𝒥 i))
    have he:b i % p.val=b j % p.val:=h p.val p.property hq i j hi' hj'
    exact_mod_cast he
theorem tw {ι:Type*} [Fintype ι] (d b:ι → ℕ) (a:ℕ) :
    (∀ p:𝒠,(dO d p).Nonempty →
      dO d p∈d6 (fun i=>(b i:ℤ)) p a) ↔
      Bn d b a:=by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · apply (pQ d b).mp
      intro p hp
      have hm:=(m8 _ _ _ _).mp (h p hp)
      rw [gP,dK]
      exact ⟨hm.1,hm.2.1⟩
    · intro p hp _ i hi he
      have hm:=(m8 _ _ _ _).mp
        (h ⟨p,hp⟩ ⟨i,by simp [dO,hi]⟩)
      apply hm.2.2 i (by simp [dO,hi])
      change b i % p=a % p at he
      exact_mod_cast he
  · rintro ⟨h,hmark⟩ p hp
    rw [m8]
    have hu:=(pQ d b).mpr h p hp
    rw [gP,dK] at hu
    refine ⟨hu.1,hu.2,?_⟩
    intro i hi he
    have hi':p.val∣d i:=by simpa [dO] using hi
    apply hmark p.val p.property (hi'.trans (𝔢 (𝒥 i))) i hi'
    change b i % p.val=a % p.val
    exact_mod_cast he
theorem A8 {n:ℕ} (X:ℕ)
    (F:(Fin n → ℝ) → ℝ) (b:Fin n → ℕ) :
    lG 0 (gP (fun i=>(b i:ℤ))) (𝒜 X)
      (fun v=>(F v.ofLp:ℂ)) =
      ∑' d:Fin n → ℕ,((aV X F d * kA d b:ℝ):ℂ):=by
  let P:=fun d:Fin n → ℕ=>(∀ i,Squarefree (d i)) ∧
    ∀ p:𝒠,(dO d p).Nonempty →
      dO d p∈gP (fun i=>(b i:ℤ)) p
  change (∑' d:{d // P d},iz 0 d.val *
    (∏ i,(𝒴 (d.val i):ℂ)) *
      (F (jR (𝒜 X) d.val).ofLp:ℂ)) = _
  refine (tsum_subtype {d | P d} (fun d=>iz 0 d *
    (∏ i,(𝒴 (d i):ℂ)) *
      (F (jR (𝒜 X) d).ofLp:ℂ))).trans ?_
  apply tsum_congr
  intro d
  by_cases hd:P d
  · rw [𝓔 (show d ∈ {d | P d} from hd),Np hd.1]
    have hc:=(n7 hd.1).mpr ((pQ d b).mp hd.2)
    simp only [aV,kA,if_pos hc,𝒾, 𝖖,𝖆,𝔖,𝓀]
    change (bD d:ℂ)⁻¹ * (∏ i,(𝒴 (d i):ℂ)) *
      (F (e6 X d):ℂ) = _
    ring
  · rw [𝓌 (show d ∉ {d | P d} from hd)]
    have hv:aV X F d * kA d b = 0:=by
      by_contra hv
      have hf:=(gY.mp (mul_ne_zero_iff.mp hv).1).1
      have hc:jL d b:=by
        by_contra hc
        exact (mul_ne_zero_iff.mp hv).2 (by simp [kA,hc])
      exact hd ⟨hf,(pQ d b).mpr
        ((n7 hf).mp hc)⟩
    rw [hv,𝒹]
theorem Dl {n:ℕ} (X:ℕ)
    (F:(Fin n → ℝ) → ℝ) (b:Fin n → ℕ) (a:ℕ) :
    lG 1 (fun p=>d6 (fun i=>(b i:ℤ)) p a) (𝒜 X)
      (fun v=>(F v.ofLp:ℂ)) =
      ∑' d:Fin n → ℕ,((aV X F d * f9 d b a:ℝ):ℂ):=by
  let P:=fun d:Fin n → ℕ=>(∀ i,Squarefree (d i)) ∧
    ∀ p:𝒠,(dO d p).Nonempty →
      dO d p∈d6 (fun i=>(b i:ℤ)) p a
  change (∑' d:{d // P d},iz 1 d.val *
    (∏ i,(𝒴 (d.val i):ℂ)) *
      (F (jR (𝒜 X) d.val).ofLp:ℂ)) = _
  refine (tsum_subtype {d | P d} (fun d=>iz 1 d *
    (∏ i,(𝒴 (d i):ℂ)) *
      (F (jR (𝒜 X) d).ofLp:ℂ))).trans ?_
  apply tsum_congr
  intro d
  by_cases hd:P d
  · rw [𝓔 (show d ∈ {d | P d} from hd),Oo hd.1]
    have hc:=(pW hd.1).mpr ((tw d b a).mp hd.2)
    simp only [aV,f9,if_pos hc,𝒾, 𝖖,𝖆,𝔖,𝓀]
    change ((bD d).totient:ℂ)⁻¹ * (∏ i,(𝒴 (d i):ℂ)) *
      (F (e6 X d):ℂ) = _
    ring
  · rw [𝓌 (show d ∉ {d | P d} from hd)]
    have hv:aV X F d * f9 d b a = 0:=by
      by_contra hv
      have hf:=(gY.mp (mul_ne_zero_iff.mp hv).1).1
      have hc:jY d b a:=by
        by_contra hc
        exact (mul_ne_zero_iff.mp hv).2 (by simp [f9,hc])
      exact hd ⟨hf,(tw d b a).mpr
        ((pW hf).mp hc)⟩
    rw [hv,𝒹]
theorem tA {n X:ℕ} (hX:2≤X)
    {F:(Fin n → ℝ) → ℝ} {rho:ℝ} (cD:eo F rho)
    {d:Fin n → ℕ} (hd:aV X F d≠0) :
    d ∈ g4 n ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊:=by
  obtain ⟨hsq,hF⟩:=gY.mp hd
  have hp:∀ i,0<d i:=fun i=>𝓰 (hsq i).ne_zero
  refine 𝒞.mpr ⟨𝒰.mpr ?_,?_⟩
  · intro i
    exact 𝓇.mpr ⟨hp i,vT hX cD hp hF i⟩
  · exact (𝔮 (𝓑 _).le).mpr (q5 hX cD hp hF)
theorem vI {n X:ℕ} (hX:2≤X)
    {F:(Fin n → ℝ) → ℝ} {rho:ℝ} (cD:eo F rho) (b:Fin n → ℕ) :
    lG 0 (gP (fun i=>(b i:ℤ))) (𝒜 X)
      (fun v=>(F v.ofLp:ℂ)) = (kT X F rho b:ℂ):=by
  rw [A8,kT,𝓉]
  apply tsum_eq_sum
  intro d hd
  have hc:aV X F d=0:=by
    by_contra hc
    exact hd (tA hX cD hc)
  simp only [hc,zero_mul,𝒹]
theorem wT {n X:ℕ} (hX:2≤X)
    {F:(Fin n → ℝ) → ℝ} {rho:ℝ} (cD:eo F rho) (b:Fin n → ℕ) (a:ℕ) :
    lG 1 (fun p=>d6 (fun i=>(b i:ℤ)) p a) (𝒜 X)
      (fun v=>(F v.ofLp:ℂ)) = (lU X F rho b a:ℂ):=by
  rw [Dl,lU,𝓉]
  apply tsum_eq_sum
  intro d hd
  have hc:aV X F d=0:=by
    by_contra hc
    exact hd (𝒞.mpr ⟨tA hX cD hc,
      (gY.mp hc).1⟩)
  simp only [hc,zero_mul,𝒹]
theorem EZ {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) (K:EuclideanSpace ℝ ι → ℂ)
    {R B:ℝ} (hR:0<R) (hB:0≤B) (hKm:AEStronglyMeasurable K volume)
    (hK:∀ u,‖K u‖≤B) (k:ℕ) :
    ‖∫ u in {u | R<‖u‖},Φ u*K u‖ ≤
      (B/R^k) * ∫ u,‖u‖^k*‖Φ u‖:=by
  let S:Set (EuclideanSpace ℝ ι):={u | R<‖u‖}
  have hS:MeasurableSet S:=(isOpen_lt continuous_const continuous_norm).measurableSet
  have hp:Integrable (fun u=>Φ u*K u) :=
    Φ.integrable.mul_bdd hKm (𝔡 hK)
  have ht:Integrable (fun u:EuclideanSpace ℝ ι=>‖u‖^k*‖Φ u‖) :=
    SchwartzMap.integrable_pow_mul volume Φ k
  have hm:∀ᵐ u ∂volume.restrict S,
      ‖Φ u*K u‖ ≤ (B/R^k)*(‖u‖^k*‖Φ u‖):=by
    filter_upwards [ae_restrict_mem hS] with u hu
    have hpow:R^k≤‖u‖^k:=pow_le_pow_left₀ hR.le hu.le k
    rw [norm_mul]
    have Wr:1≤‖u‖^k/R^k:=(one_le_div (pow_pos hR k)).mpr hpow
    calc
      ‖Φ u‖*‖K u‖ ≤ ‖Φ u‖*B:=mul_le_mul_of_nonneg_left (hK u) (norm_nonneg _)
      _ ≤ (‖Φ u‖*B)*(‖u‖^k/R^k):=le_mul_of_one_le_right (by positivity) Wr
      _ = (B/R^k)*(‖u‖^k*‖Φ u‖):=by ring
  calc
    _ ≤ ∫ u in S,‖Φ u*K u‖:=norm_integral_le_integral_norm _
    _ ≤ ∫ u in S,(B/R^k)*(‖u‖^k*‖Φ u‖) :=
      integral_mono_ae hp.integrableOn.norm ((ht.const_mul _).integrableOn) hm
    _ ≤ ∫ u,(B/R^k)*(‖u‖^k*‖Φ u‖) :=
      setIntegral_le_integral (ht.const_mul _) (by filter_upwards [] with u; positivity)
    _ = _:=integral_const_mul _ _
theorem rE {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) {L:ℝ} (hL:0<L)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) :
    Continuous (fun u:EuclideanSpace ℝ ι =>
      ∑' d:cZ A,aZ δ d.val (f6 L u)):=by
  refine continuous_tsum (fun d=>l5 δ d.val L)
    (og hδ A (fun _=>(L⁻¹:ℝ)) (inv_pos.mpr hL) hA hR
      (fun _=>by simp)) ?_
  intro d u
  exact (kZ δ d.val L u).le
theorem rF {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) {L:ℝ} (hL:0<L)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (u:EuclideanSpace ℝ ι) :
    ‖∑' d:cZ A,aZ δ d.val (f6 L u)‖ ≤ 𝒤 ((2*R)*𝒜 (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re):=by
  exact (norm_tsum_le_tsum_norm (og hδ A _ (inv_pos.mpr hL)
    hA hR (by intro i; simp))).trans
    (Kh hδ A _ (inv_pos.mpr hL) hA hR (by intro i; simp))
theorem Jb {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) {L U:ℝ} (hL:0<L) (hU:0<U)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R)
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) (k:ℕ) :
    ‖∫ u in {u | U<‖u‖},Φ u *
      (∑' d:cZ A,aZ δ d.val (f6 L u))‖ ≤
      (𝒤 ((2*R)*𝒜 (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re)/U^k) *
        ∫ u,‖u‖^k*‖Φ u‖:=by
  apply EZ Φ _ hU (𝓑 _).le
    (rE hδ A hL hA hR).aestronglyMeasurable
    (rF hδ A hL hA hR)
theorem A9 :
    ∃ L₀>0,∀ L:ℝ,L₀≤L → ∀ R:ℕ, 𝒤 ((2*R)*𝒜 (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re) ≤ ((3/2)*L)^(2*R):=by
  obtain ⟨c,hc,ε,hε,SD⟩:=En
  refine ⟨1+ε⁻¹,by positivity,fun L hL R=>?_⟩
  have hL0:0<L:=lt_of_lt_of_le (by positivity) hL
  have Ya:L⁻¹<ε:=(inv_lt_comm₀ hL0 hε).mpr (by linarith)
  have hnorm:‖(L⁻¹:ℂ)‖=L⁻¹:=by
    rw [show (L⁻¹:ℂ)=((L⁻¹:ℝ):ℂ) by simp,𝓃,𝒭,
      abs_of_pos (inv_pos.mpr hL0)]
  have hb:=(SD (L⁻¹:ℂ) (inv_ne_zero (by exact_mod_cast hL0.ne')) (by rw [hnorm]; exact Ya)).2.2
  rw [norm_mul,hnorm] at hb
  have hz:(riemannZeta ((1+L⁻¹:ℝ):ℂ)).re ≤ (3/2)*L:=by
    have hcast:((1+L⁻¹:ℝ):ℂ)=1+(L⁻¹:ℂ):=by simp
    rw [hcast]
    apply (𝖛 _).trans
    calc
      _ = L * (L⁻¹ * ‖riemannZeta (1+(L⁻¹:ℂ))‖):=by field_simp
      _ ≤ L*(3/2):=mul_le_mul_of_nonneg_left hb hL0.le
      _ = _:=by ring
  have hzpos:0<(riemannZeta ((1+L⁻¹:ℝ):ℂ)).re :=
    riemannZeta_re_pos_of_one_lt (by linarith [inv_pos.mpr hL0])
  calc
    _ = (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re^(2*R):=by
      rw [show (2:ℝ)*R=((2*R:ℕ):ℝ) by norm_cast,Ď,𝔶 hzpos]
    _ ≤ _:=pow_le_pow_left₀ hzpos.le hz _
theorem Kj {ι:Type*} (i:ι) :
    jc {i} = {{i}}:=by
  classical
  ext S
  simp [jc,Finset.subset_singleton_iff]
  aesop
theorem Pq {ι:Type*} [DecidableEq ι] {i j:ι} (hij:i≠j) :
    jc {i,j} = {{i},{j},{i,j}}:=by
  classical
  ext S
  simp only [jc,𝓶,𝔲, 𝕇,Finset.mem_singleton]
  constructor
  · rintro ⟨hne,he⟩
    have h:S=∅ ∨ S={i} ∨ S={j} ∨ S={i,j}:=by
      have hp:=𝔲.mpr he
      simp [Finset.powerset_insert] at hp
      aesop
    exact h.resolve_left (hne)
  · rintro (rfl|rfl|rfl) <;> simp
theorem Oq {ι:Type*} (i:ι) (w:ι → ℂ) :
    oX {i} w = w i:=by
  simp [oX,Kj]
theorem RW {ι:Type*} [DecidableEq ι] {i j:ι} (hij:i≠j) (w:ι → ℂ) :
    oX {i,j} w = w i*w j/(w i+w j):=by
  rw [oX,Pq hij]
  have h1:({j}:Finset ι)≠{i,j}:=by simp [𝔷,hij]
  have h2:({i}:Finset ι)≠{j}:=by simp [hij]
  have h3:({i}:Finset ι)≠{i,j}:=by simp [𝔷,hij.symm]
  simp [h1,h2,h3,hij,div_eq_mul_inv]
  ring
@[simp] theorem uZ (y:ℕ) :
    c7 y = ∑ p∈𝓢 y,(1:ℝ)/p:=by
  simp only [c7,g8,one_div]
  exact Finset.sum_subtype_of_mem (fun p:ℕ=>(p:ℝ)⁻¹) (fun p hp=>(𝓻.mp hp).2)
theorem u6:Monotone dS:=by
  intro m n hmn
  unfold dS
  gcongr
  norm_num
theorem m5 (y:ℕ):0≤c7 y:=by
  unfold c7
  exact 𝒽 (fun _ _=>by positivity)
theorem Nr {x:ℝ} (hx:0≤x) (hx1:x≤1) :
    𝒤 x-1≤2*x:=by
  have h:=Real.norm_exp_sub_one_sub_id_le (x:=x) (by simpa only [𝒭,abs_of_nonneg hx] using hx1)
  rw [𝒭,𝒭,abs_of_nonneg hx] at h
  have hh:=(abs_le.mp h).2
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
noncomputable def jg (R:ℕ) (s:ℝ) (y:ℕ):ℝ := 𝒤 (4*R*c7 y)*
    (𝒤 (2*R)*6*R*𝒜 y*(y:ℝ)^(-s)*c7 y+
      2*(𝒤 (dS R/(y:ℝ))-1))
theorem Kk {ι:Type*} [Fintype ι] {δ:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι))
    (z:ι → ℂ) (hz:∀ i,0≤(z i).re) {y R:ℕ} (hy:2≤y)
    (hA:∀ p:𝒠,(A p).card≤R) (hB:B.card≤R)
    (hgen:∀ p:𝒠,y<(p:ℕ) → A p=B) {s:ℝ}
    (Ro:∑ i,‖z i‖ ≤ (y:ℝ)^(-s)) :
    ‖g5 δ A B z-g5 δ A B (fun _=>0)‖ ≤ jg R s y:=by
  apply (Nk hδ A B z hz hy hA hB hgen).trans
  unfold jg
  have hlog:0≤𝒜 (y:ℝ):=𝒬 (by exact_mod_cast (by omega:1≤y))
  have hr:=m5 y
  have hK:=u6 hB
  gcongr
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
theorem m6 (a:ℝ) {s:ℝ} (hs:0<s) :
    Tendsto (fun y:ℕ=>(𝒜 (y:ℝ))^a/(y:ℝ)^s) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop a hs).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
theorem Km (R:ℕ) {s:ℝ} (hs:0<s) :
    Tendsto (jg R s) atTop (𝓝 0):=by
  let c:ℝ:=𝒤 1
  let a:ℝ:=4*R*c
  let M:ℝ:=𝒤 a
  let K:ℝ:=dS R
  let E₁:ℕ → ℝ:=fun y=>(M*𝒤 (2*R)*6*R*c)*
    ((𝒜 (y:ℝ))^(a+2)/(y:ℝ)^s)
  let E₂:ℕ → ℝ:=fun y=>(4*M*K)*((𝒜 (y:ℝ))^a/(y:ℝ))
  have h₁:Tendsto E₁ atTop (𝓝 0):=by
    simpa only [mul_zero,E₁] using (m6 (a+2) hs).const_mul _
  have h₂:Tendsto E₂ atTop (𝓝 0):=by
    simpa only [mul_zero,𝓩,E₂] using
      (m6 a (s:=1) zero_lt_one).const_mul (4*M*K)
  have he:∀ᶠ y:ℕ in atTop,0≤jg R s y ∧
      jg R s y ≤ E₁ y+E₂ y:=by
    have ht:=𝒸.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [oW,ht.eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (max K 1)] with y hr hl hy
    change 1 ≤ 𝒜 (y:ℝ) at hl
    have hy0:(0:ℝ)<y:=lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hy)
    have hK0:0≤K:=kd R
    have hKy:K/(y:ℝ)≤1:=(div_le_one hy0).mpr ((le_max_left _ _).trans hy)
    have hp0:=m5 y
    have hr':c7 y ≤ c*(1+𝒜 (𝒜 y)):=by
      simpa only [uZ,c] using hr
    have hr'':c7 y ≤ c*𝒜 y:=by
      apply hr'.trans
      apply mul_le_mul_of_nonneg_left _ (𝓑 _).le
      linarith [𝕃 (show 0<𝒜 (y:ℝ) by linarith)]
    have hp:𝒤 (4*R*c7 y) ≤ M*(𝒜 (y:ℝ))^a:=by
      calc
        _ ≤ 𝒤 (4*R*(c*(1+𝒜 (𝒜 y)))):=by gcongr
        _ = _:=by
          rw [𝓾 (show 0<𝒜 (y:ℝ) by linarith)]
          dsimp only [M,a]
          rw [← 𝕒]
          congr 1
          ring
    have hex:𝒤 (K/(y:ℝ))-1 ≤ 2*(K/(y:ℝ)) :=
      Nr (by positivity) hKy
    have hnonneg:0≤𝒤 (K/(y:ℝ))-1:=sub_nonneg.mpr (𝔅 (by positivity))
    constructor
    · unfold jg
      exact mul_nonneg (𝓑 _).le (add_nonneg (by positivity) (mul_nonneg (by norm_num) hnonneg))
    · calc
        _ ≤ (M*(𝒜 (y:ℝ))^a)*
              (𝒤 (2*R)*6*R*𝒜 y*(y:ℝ)^(-s)*(c*𝒜 y)+4*K/(y:ℝ)):=by
            unfold jg
            apply mul_le_mul hp ?_ (add_nonneg (by positivity) (mul_nonneg (by norm_num) hnonneg))
              (by positivity)
            gcongr
            calc
              _ ≤ 2*(2*(K/(y:ℝ))):=mul_le_mul_of_nonneg_left hex (by norm_num)
              _ = _:=by ring
        _ = E₁ y+E₂ y:=by
          dsimp only [E₁,E₂]
          rw [𝔭 hy0.le,𝔇 (show 0<𝒜 (y:ℝ) by linarith),Real.rpow_two]
          ring
  apply squeeze_zero'
  · exact he.mono (fun _=>And.left)
  · exact he.mono (fun _=>And.right)
  · simpa only [add_zero] using h₁.add h₂
section Rz
open scoped FourierTransform SchwartzMap ContDiff
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
open LineDeriv
theorem Mt (G:SchwartzMap V ℂ) (m u:V) :
    je (∂_{m} G) u = -𝓚*(inner ℝ u m:ℂ)*je G u:=by
  have hg:(inner ℝ · m).HasTemperateGrowth:=by fun_prop
  simp only [je,SchwartzMap.fourierInv_lineDerivOp_eq,
    smul_apply,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,𝓅,
    xG,SchwartzMap.smulLeftCLM_apply hg,real_inner_smul_left,
    smul_eq_mul,𝕂]
  push_cast
  field_simp
theorem RA (G H:SchwartzMap V ℂ) (u:V) :
    je (G+H) u = je G u+je H u:=by
  simp only [je,FourierTransform.fourierInv_add,map_add,smul_add,add_apply]
theorem xO (c:ℂ) (G:SchwartzMap V ℂ) (u:V) :
    je (c • G) u = c*je G u:=by
  simp only [je,FourierTransform.fourierInv_smul,map_smul,smul_apply,𝕂,smul_eq_mul]
  ring
noncomputable def o9 (ℓ:V →L[ℝ] ℝ) (m:V) (G:SchwartzMap V ℂ) :
    SchwartzMap V ℂ:=(ℓ m:ℂ) • G + (-1:ℂ) • (∂_{m} G)
theorem Dm (ℓ:V →L[ℝ] ℝ) (m:V)
    (G:SchwartzMap V ℂ) (u:V) :
    je (o9 ℓ m G) u =
      ((ℓ m:ℂ)+𝓚*(inner ℝ u m:ℂ))*je G u:=by
  rw [o9,RA,xO,
    xO,Mt]
  ring
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem Nu (ℓ:V →L[ℝ] ℝ) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (m v:V) :
    o9 ℓ m (qK ℓ F hF hFs) v = 𝒵 (ℓ v:ℂ)*(-fderiv ℝ F v m):=by
  have hlin:=𝔆.hasFDerivAt.comp v ℓ.hasFDerivAt
  have he:=hlin.cexp
  have hf:=he.mul ((hFs.differentiable (by simp)).differentiableAt.hasFDerivAt (x:=v))
  simp only [o9,add_apply,smul_apply,smul_eq_mul,
    SchwartzMap.lineDerivOp_apply_eq_fderiv,BG]
  change (ℓ m:ℂ)*(𝒵 (ℓ v:ℂ)*F v) +
    -1*(fderiv ℝ (fun v=>𝒵 (ℓ v:ℂ)*F v) v m) = _
  have hd:=congrArg (fun A:V →L[ℝ] ℂ=>A m) hf.fderiv
  simp only [𝓅,add_apply,
    smul_apply,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,smul_eq_mul] at hd
  change (fderiv ℝ (fun x=>𝒵 (ℓ x:ℂ)*F x) v) m = 𝒵 (ℓ v:ℂ)*fderiv ℝ F v m + F v*(𝒵 (ℓ v:ℂ)*(ℓ m:ℂ)) at hd
  rw [hd]
  ring
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem pC (F:V → ℂ) (hFs:ContDiff ℝ ∞ F) (m:V) :
    ContDiff ℝ ∞ (fun v => -fderiv ℝ F v m):=by
  exact (hFs.fderiv_right (by simp)).clm_apply contDiff_const |>.neg
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem Bc (ℓ:V →L[ℝ] ℝ) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (m:V) :
    o9 ℓ m (qK ℓ F hF hFs) =
      qK ℓ (fun v => -fderiv ℝ F v m) (hF.fderiv_apply ℝ m |>.neg)
        (pC F hFs m):=by
  ext v
  exact Nu ℓ F hF hFs m v
theorem DZ (ℓ:V →L[ℝ] ℝ) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (m u:V) :
    bU ℓ (fun v => -fderiv ℝ F v m) (hF.fderiv_apply ℝ m |>.neg)
        (pC F hFs m) u =
      ((ℓ m:ℂ)+𝓚*(inner ℝ u m:ℂ))*bU ℓ F hF hFs u:=by
  unfold bU
  rw [← Bc,Dm]
noncomputable def dL (ms:List V) (F:V → ℂ):V → ℂ :=
  ms.foldr (fun m H v => -fderiv ℝ H v m) F
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem k3 (ms:List V) (F:V → ℂ) (hF:HasCompactSupport F) :
    HasCompactSupport (dL ms F):=by
  induction ms with
  | nil=>exact hF
  | cons m ms ih=>exact (ih.fderiv_apply ℝ m).neg
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem lB (ms:List V) (F:V → ℂ) (hFs:ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (dL ms F):=by
  induction ms with
  | nil=>exact hFs
  | cons m ms ih=>exact pC _ ih m
theorem qL (ℓ:V →L[ℝ] ℝ) (ms:List V) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (u:V) :
    bU ℓ (dL ms F) (k3 ms F hF)
        (lB ms F hFs) u =
      (ms.map (fun m=>((ℓ m:ℂ)+𝓚*(inner ℝ u m:ℂ)))).prod *
        bU ℓ F hF hFs u:=by
  induction ms with
  | nil=>simp [dL]
  | cons m ms ih =>
    change bU ℓ (fun v => -fderiv ℝ (dL ms F) v m) _ _ u = _
    rw [DZ ℓ (dL ms F)
      (k3 ms F hF) (lB ms F hFs),ih]
    simp only [ħ,List.prod_cons,mul_assoc]
theorem oH (ℓ:V →L[ℝ] ℝ) (ms:List V) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (v:V) :
    (∫ u:V,bU ℓ F hF hFs u *
      (ms.map (fun m=>((ℓ m:ℂ)+𝓚*(inner ℝ u m:ℂ)))).prod * 𝒵 (-(ℓ v:ℂ)-𝓚*(inner ℝ u v:ℂ))) = dL ms F v:=by
  rw [← qv ℓ (dL ms F)
    (k3 ms F hF) (lB ms F hFs) v]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [qL,mul_comm (bU ℓ F hF hFs u)]
end Rz
noncomputable def gJ {ι:Type*} (B:Finset (Finset ι)) (w:ι → ℂ):ℂ :=
  ∏ S∈B,(∑ i∈S,w i)^(-((-1:ℤ)^S.card))
noncomputable def kQ {ι:Type*} (B:Finset (Finset ι)) (z:ι → ℂ):ℂ :=
  ∏ S∈B,((∑ i∈S,z i)*riemannZeta (1+∑ i∈S,z i))^((-1:ℤ)^S.card)
theorem Qz {ι α:Type*} [Fintype ι] (b:ι → α)
    (R:Finset α) (w:ι → ℂ) :
    gJ (cP b R) w =
      ∏ r∈R,oX (𝒝.filter fun i=>b i=r) w:=by
  classical
  unfold gJ cP oX
  rw [Finset.prod_biUnion]
  intro r _ s _ hrs
  exact p8 b hrs
theorem Lg {ι:Type*} (B:Finset (Finset ι))
    (w:ι → ℂ) {c:ℂ} (hc:c≠0) {t:ℕ}
    (ht:(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ)) :
    gJ B (fun i=>c*w i) = c^t*gJ B w:=by
  classical
  unfold gJ
  simp_rw [← 𝒦,mul_zpow]
  rw [𝓒,M5 _ _ hc,𝔥,ht,
    neg_neg,zpow_natCast]
theorem Dp {ι:Type*} (B:Finset (Finset ι)) (z:ι → ℂ)
    (hz:∀ S∈B,∑ i∈S,z i≠0) :
    lW B z=gJ B z*kQ B z:=by
  classical
  unfold lW gJ kQ
  rw [← 𝓒]
  apply 𝓄 rfl
  intro S hS
  rw [mul_zpow,← mul_assoc,← zpow_add₀ (hz S hS),neg_add_cancel,zpow_zero,one_mul]
theorem E0 {ι:Type*} [Fintype ι]
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty) (u:ι → ℝ)
    {U:ℝ} (hU:0≤U) (hu:∀ i,|u i|≤U) :
    ‖gJ B (fun i=>cV (u i))‖ ≤
      ((max (𝒣 ι) 1:ℕ)*(1+U):ℝ)^B.card:=by
  have hbase:(1:ℝ)≤(max (𝒣 ι) 1:ℕ)*(1+U):=by
    have h:(1:ℝ)≤(max (𝒣 ι) 1:ℕ):=by exact_mod_cast le_max_right _ _
    nlinarith
  rw [gJ,norm_prod]
  calc
    _ ≤ ∏ _S∈B,((max (𝒣 ι) 1:ℕ)*(1+U):ℝ):=by
      apply 𝓪 (fun _ _=>norm_nonneg _)
      intro S hS
      rcases neg_one_pow_eq_or ℤ S.card with h | h
      · rw [h,zpow_neg_one,norm_inv]
        exact (inv_le_one_of_one_le₀ (xg (hB S hS) u)).trans hbase
      · rw [h,neg_neg,zpow_one]
        apply (xB S u (fun i _=>hu i)).trans
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (𝕛 S).trans (le_max_left _ _)
    _ = _:=by simp
theorem Gt {ι:Type*} (B:Finset (Finset ι)) (z:ι → ℂ)
    {c ε:ℝ} (hc:0<c) (hε:0≤ε)
    (hz:∀ S∈B,
      ‖(∑ i∈S,z i)*riemannZeta (1+∑ i∈S,z i)-1‖≤c*ε ∧
      1/2≤‖(∑ i∈S,z i)*riemannZeta (1+∑ i∈S,z i)‖ ∧
      ‖(∑ i∈S,z i)*riemannZeta (1+∑ i∈S,z i)‖≤3/2) :
    ‖kQ B z-1‖ ≤ 2^B.card*(B.card*(2*c*ε)):=by
  apply O6 _ _ (by norm_num:(1:ℝ)≤2)
  · intro S hS
    rcases neg_one_pow_eq_or ℤ S.card with h | h
    · rw [h,zpow_one]
      linarith [(hz S hS).2.2]
    · rw [h,zpow_neg_one,norm_inv]
      exact (inv_le_comm₀ (by linarith [(hz S hS).2.1] :
        0<‖(∑ i∈S,z i)*riemannZeta (1+∑ i∈S,z i)‖) (by norm_num)).mpr
        (by simpa only [one_div] using (hz S hS).2.1)
  · intro S hS
    rcases neg_one_pow_eq_or ℤ S.card with h | h
    · rw [h,zpow_one]
      nlinarith [(hz S hS).1]
    · rw [h,zpow_neg_one]
      exact (Qv (hz S hS).2.1).trans (by nlinarith [(hz S hS).1])
theorem E3 :
    ∃ c>0,∃ ε>0,∀ {ι:Type*} [Fintype ι] (B:Finset (Finset ι)),
      (∀ S∈B,S.Nonempty) → ∀ u:ι → ℝ,∀ {L U:ℝ},0<L → 0≤U →
      (∀ i,|u i|≤U) → (𝒣 ι:ℝ)*(1+U)/L<ε →
      ‖kQ B (fun i=>cV (u i)/(L:ℂ))-1‖ ≤
        2^B.card*(B.card*(2*c*((𝒣 ι:ℝ)*(1+U)/L))):=by
  obtain ⟨c,hc,ε,hε,SD⟩:=En
  refine ⟨c,hc,ε,hε,?_⟩
  intro ι _ B hB u L U hL hU hu oA
  apply Gt B _ hc (by positivity)
  intro S hS
  have hsum:(∑ i∈S,cV (u i)/(L:ℂ)) =
      (∑ i∈S,cV (u i))/(L:ℂ):=(𝓊 _ _ _).symm
  have hnz:(∑ i∈S,cV (u i)/(L:ℂ))≠0:=by
    rw [hsum]
    exact div_ne_zero (s6 (hB S hS) u) (by exact_mod_cast hL.ne')
  have hn:‖∑ i∈S,cV (u i)/(L:ℂ)‖ ≤ (𝒣 ι:ℝ)*(1+U)/L:=by
    rw [hsum,norm_div,𝓃,𝒭,abs_of_pos hL]
    apply div_le_div_of_nonneg_right _ hL.le
    apply (xB S u (fun i _=>hu i)).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast 𝕛 S) (by positivity)
  have hp:=SD _ hnz (hn.trans_lt oA)
  exact ⟨hp.1.trans (mul_le_mul_of_nonneg_left hn hc.le),hp.2⟩
theorem vN {ι:Type*}
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty) (u:ι → ℝ)
    {t:ℕ} (ht:(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ)) {L:ℝ} (hL:0<L) :
    (L:ℂ)^t*lW B (fun i=>cV (u i)/(L:ℂ)) =
      gJ B (fun i=>cV (u i))*
        kQ B (fun i=>cV (u i)/(L:ℂ)):=by
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  have hnz:∀ S∈B,∑ i∈S,cV (u i)/(L:ℂ)≠0:=by
    intro S hS
    rw [← 𝓊]
    exact div_ne_zero (s6 (hB S hS) u) hLc
  have hk:gJ B (fun i=>cV (u i)/(L:ℂ)) =
      (L:ℂ)⁻¹^t*gJ B (fun i=>cV (u i)):=by
    simpa only [div_eq_mul_inv,mul_comm] using
      Lg B (fun i=>cV (u i)) (inv_ne_zero hLc) ht
  rw [Dp _ _ hnz,hk,inv_pow,← mul_assoc,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero t hLc),one_mul]
noncomputable def e5 (R y:ℕ):ℝ := 𝒤 (4*R*c7 y+dS R/(y:ℝ))
theorem Ep {ι:Type*} {δ:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι))
    (z:ι → ℂ) (hz:∀ i,0≤(z i).re) {y R:ℕ} (hy:0<y)
    (hA:∀ p:𝒠,(A p).card≤R) (hB:B.card≤R)
    (hgen:∀ p:𝒠,y<(p:ℕ) → A p=B) :
    ‖g5 δ A B z‖ ≤ e5 R y:=by
  have hf:=n9 hδ A B z hz hy hgen
  have ht:=uY (hf.subtype (fun p=>p∉g8 y))
  have htail:=Dd hδ A B z hz hy hgen
  have hpref:‖∏ p∈g8 y,jG p δ (A p) B z‖ ≤ 𝒤 (4*R*c7 y):=by
    rw [norm_prod]
    calc
      _ ≤ ∏ p∈g8 y,𝒤 (4*R*(p:ℝ)⁻¹):=by
        apply 𝓪 (fun _ _=>norm_nonneg _)
        intro p _
        apply (Om p.property.two_le hδ (A p) B z hz).trans
        apply 𝓡.mpr
        have haR:((A p).card:ℝ)≤R:=by exact_mod_cast hA p
        have hbR:(B.card:ℝ)≤R:=by exact_mod_cast hB
        have hp0:0≤(p:ℝ)⁻¹:=by positivity
        nlinarith
      _ = _:=by rw [← 𝕑]; congr 1; simp [c7,𝒦]
  have hn:‖∏' p:{p:𝒠 // p∉g8 y},jG p.val δ (A p.val) B z‖ ≤ 𝒤 (dS R/(y:ℝ)):=by
    have hh:=norm_le_norm_sub_add (∏' p:{p:𝒠 // p∉g8 y},
      jG p.val δ (A p.val) B z) 1
    rw [norm_one] at hh
    have he:𝒤 (∑' p:{p:𝒠 // p∉g8 y},
      ‖jG p.val δ (A p.val) B z-1‖) ≤ 𝒤 (dS R/(y:ℝ)):=by
      apply 𝓡.mpr
      apply htail.trans
      exact div_le_div_of_nonneg_right (u6 hB) (by positivity)
    linarith
  unfold g5
  rw [zP (g8 y) hf,norm_mul]
  apply (mul_le_mul hpref hn (norm_nonneg _) (𝓑 _).le).trans_eq
  exact (𝕒 _ _).symm
theorem zU {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι))
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R)
    (hB:∀ S∈B,S.Nonempty) {y:ℕ} (hy:0<y)
    (hgen:∀ p:𝒠,y<(p:ℕ) → A p=B)
    (u:ι → ℝ) {t:ℕ} (ht:(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ))
    {L:ℝ} (hL:0<L) :
    (L:ℂ)^t*(∑' d:cZ A,
      aZ δ d.val (fun i=>cV (u i)/(L:ℂ))) =
      g5 δ A B (fun i=>cV (u i)/(L:ℂ))*
      gJ B (fun i=>cV (u i))*
      kQ B (fun i=>cV (u i)/(L:ℂ)):=by
  have hz (i:ι):(cV (u i)/(L:ℂ)).re = 1/L:=by
    simp [cV,Ċ]
  have hn (i:ι):0≤(cV (u i)/(L:ℂ)).re:=by rw [hz]; positivity
  have hH:=jI
    (n9 hδ A B _ hn hy hgen)
  rw [Nm hδ A B _ (by positivity:0<1/L) hA hR
    (fun i=>(hz i).ge) hB hH.hasProd]
  have he:=vN B hB u ht hL
  change (L:ℂ)^t*(g5 δ A B _*_) = _
  calc
    _ = g5 δ A B _*((L:ℂ)^t*lW B _):=by ring
    _ = _:=by rw [he]; ring
theorem QC {H H₀ K N:ℂ} {E M Z:ℝ}
    (hE:‖H-H₀‖≤E) (hM:‖H₀‖≤M) (hZ:‖N-1‖≤Z) :
    ‖H*K*N-H₀*K‖ ≤ ‖K‖*(E*(1+Z)+M*Z):=by
  have he0:0≤E:=(norm_nonneg _).trans hE
  have hM0:0≤M:=(norm_nonneg _).trans hM
  have hN:‖N‖≤1+Z:=by
    have:=norm_le_norm_sub_add N 1
    rw [norm_one] at this
    linarith
  calc
    _ = ‖K*((H-H₀)*N+H₀*(N-1))‖:=by congr 1; ring
    _ ≤ ‖K‖*(‖H-H₀‖*‖N‖+‖H₀‖*‖N-1‖):=by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [norm_mul] using (norm_add_le ((H-H₀)*N) (H₀*(N-1)))) (norm_nonneg _)
    _ ≤ _:=by gcongr
theorem Dq :
    ∃ c>0,∃ ε>0,∀ {ι:Type*} [Fintype ι] {δ R:ℕ},δ≤1 →
      ∀ (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι)),
      (∀ p:𝒠,∀ S∈A p,S.Nonempty) →
      (∀ p:𝒠,(A p).card≤R) →
      (∀ S∈B,S.Nonempty) → B.card≤R → ∀ {y:ℕ},2≤y →
      (∀ p:𝒠,y<(p:ℕ) → A p=B) →
      ∀ (u:ι → ℝ) {t:ℕ},(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ) →
      ∀ {L U s:ℝ},0<L → 0≤U → (∀ i,|u i|≤U) →
      (𝒣 ι:ℝ)*(1+U)/L<ε →
      (∑ i,‖cV (u i)/(L:ℂ)‖)≤(y:ℝ)^(-s) →
      ‖(L:ℂ)^t*(∑' d:cZ A,
        aZ δ d.val (fun i=>cV (u i)/(L:ℂ))) -
        g5 δ A B (fun _=>0)*gJ B (fun i=>cV (u i))‖ ≤
      ‖gJ B (fun i=>cV (u i))‖*
        (jg R s y*(1+2^B.card*(B.card*(2*c*((𝒣 ι:ℝ)*(1+U)/L))))+
         e5 R y*(2^B.card*(B.card*(2*c*((𝒣 ι:ℝ)*(1+U)/L))))):=by
  obtain ⟨c,hc,ε,hε,SD⟩:=E3
  refine ⟨c,hc,ε,hε,?_⟩
  intro ι _ δ R hδ A B hA hR hB Rb y hy hgen u t ht L U s hL hU hu oA Ro
  rw [zU hδ A B hA hR hB (by omega) hgen u ht hL]
  apply QC
  · exact Kk hδ A B _
      (fun i=>by simp [cV,Ċ]; positivity) hy hR Rb hgen Ro
  · exact Ep hδ A B _ (by simp) (by omega) hR Rb hgen
  · exact SD B hB u hL hU hu oA
noncomputable def eD {ι:Type*} (B:Finset (Finset ι))
    (u:EuclideanSpace ℝ ι):ℂ:=gJ B (fun i=>cV (u i))
theorem wB {ι:Type*} [Fintype ι]
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty):Continuous (eD B):=by
  unfold eD gJ
  apply continuous_finsetProd
  intro S hS
  apply Continuous.zpow₀
  · apply continuous_finsetSum
    intro i _
    unfold cV
    fun_prop
  · intro u
    exact Or.inl (s6 (hB S hS) (fun i=>u i))
theorem qU {ι:Type*} [Fintype ι]
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty) (u:EuclideanSpace ℝ ι) :
    ‖eD B u‖ ≤ ((max (𝒣 ι) 1:ℕ):ℝ)^B.card*
      2^(B.card-1)*(1+‖u‖^B.card):=by
  apply (E0 B hB (fun i=>u i) (norm_nonneg _)
    (fun i=>by simpa only [𝒭] using PiLp.norm_apply_le u i)).trans
  rw [mul_pow,mul_assoc]
  gcongr
  simpa only [one_pow] using add_pow_le (by norm_num:(0:ℝ)≤1) (norm_nonneg u) B.card
theorem tB {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) (k:ℕ) :
    Integrable (fun u=>‖Φ u‖*(1+‖u‖^k)):=by
  have hi:=Φ.integrable.norm.add (SchwartzMap.integrable_pow_mul volume Φ k)
  apply hi.congr
  filter_upwards [] with u
  dsimp; ring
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
theorem lJ {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ)
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty) :
    Integrable (fun u=>Φ u*eD B u):=by
  have hm:=(tB Φ B.card).const_mul
    (((max (𝒣 ι) 1:ℕ):ℝ)^B.card*2^(B.card-1))
  apply hm.mono' ((Φ.continuous.mul (wB B hB)).aestronglyMeasurable)
  filter_upwards [] with u
  simp only [Pi.mul_apply]
  rw [norm_mul]
  calc
    _ ≤ ‖Φ u‖*(((max (𝒣 ι) 1:ℕ):ℝ)^B.card*2^(B.card-1)*(1+‖u‖^B.card)) :=
      mul_le_mul_of_nonneg_left (qU B hB u) (norm_nonneg _)
    _ = _:=by ring
noncomputable def dD {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) (B:Finset (Finset ι)):ℂ :=
  ∫ u,Φ u*eD B u
noncomputable def lK {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) (B:Finset (Finset ι)):ℝ :=
  ∫ u,‖Φ u*eD B u‖
theorem Lh {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ)
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty)
    (S:Set (EuclideanSpace ℝ ι)) (hS:MeasurableSet S)
    (f:EuclideanSpace ℝ ι → ℂ) (hf:IntegrableOn (fun u=>Φ u*f u) S)
    (H:ℂ) {E:ℝ} (hE:0≤E)
    (he:∀ u∈S,‖f u-H*eD B u‖≤‖eD B u‖*E) :
    ‖(∫ u in S,Φ u*f u)-H*(∫ u in S,Φ u*eD B u)‖ ≤
      lK Φ B*E:=by
  have hi:=lJ Φ B hB
  have hH:IntegrableOn (fun u=>Φ u*(H*eD B u)) S:=by
    simpa only [mul_left_comm] using (hi.const_mul H).integrableOn (s:=S)
  have Yb:H*(∫ u in S,Φ u*eD B u) =
      ∫ u in S,Φ u*(H*eD B u):=by
    rw [← integral_const_mul]
    congr 1; ext u; ring
  rw [Yb,← integral_sub hf hH]
  calc
    _ ≤ ∫ u in S,‖Φ u*f u-Φ u*(H*eD B u)‖:=norm_integral_le_integral_norm _
    _ ≤ ∫ u in S,‖Φ u*eD B u‖*E:=by
      apply integral_mono_ae (hf.sub hH).norm (hi.norm.mul_const E).integrableOn
      filter_upwards [ae_restrict_mem hS] with u hu
      simp only [Pi.sub_apply]
      rw [← mul_sub,norm_mul,norm_mul]
      nlinarith [mul_le_mul_of_nonneg_left (he u hu) (norm_nonneg (Φ u))]
    _ ≤ ∫ u,‖Φ u*eD B u‖*E :=
      setIntegral_le_integral (hi.norm.mul_const E) (by filter_upwards [] with u; positivity)
    _ = lK Φ B*E:=by rw [integral_mul_const]; rfl
theorem nZ (R:ℕ) {s:ℝ} (hs:0<s) :
    Tendsto (fun y:ℕ=>e5 R y/(y:ℝ)^s) atTop (𝓝 0):=by
  let c:ℝ:=𝒤 1
  let a:ℝ:=4*R*c
  let M:ℝ:=𝒤 (a+dS R)
  have hlim:=(m6 a hs).const_mul M
  apply squeeze_zero' _ _ (by simpa only [mul_zero] using hlim)
  · filter_upwards [] with y
    unfold e5
    positivity
  · have ht:=𝒸.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [oW,
      ht.eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop 1] with y hr hl hy
    change 1≤𝒜 (y:ℝ) at hl
    have hly:0<𝒜 (y:ℝ):=by linarith
    have hr':c7 y ≤ c*(1+𝒜 (𝒜 y)):=by
      simpa only [uZ,c] using hr
    have hK:dS R/(y:ℝ)≤dS R :=
      div_le_self (kd R) hy
    have hb:e5 R y ≤ M*(𝒜 (y:ℝ))^a:=by
      calc
        _ ≤ 𝒤 (4*R*(c*(1+𝒜 (𝒜 y)))+dS R):=by
          unfold e5
          gcongr
        _ = _:=by
          rw [𝓾 hly]
          dsimp only [M,a]
          rw [← 𝕒]
          congr 1
          ring
    calc
      _ ≤ (M*(𝒜 (y:ℝ))^a)/(y:ℝ)^s :=
        div_le_div_of_nonneg_right hb (𝔎 (by positivity) _)
      _ = M*((𝒜 (y:ℝ))^a/(y:ℝ)^s):=by ring
noncomputable def kq (R:ℕ) (c s:ℝ) (y:ℕ):ℝ :=
  jg R s y*(1+(2^R*(R*(2*c)))*(y:ℝ)^(-s))+
    e5 R y*(2^R*(R*(2*c)))*(y:ℝ)^(-s)
theorem Lj (R:ℕ) (c:ℝ) {s:ℝ} (hs:0<s) :
    Tendsto (kq R c s) atTop (𝓝 0):=by
  have hy:Tendsto (fun y:ℕ=>(y:ℝ)^(-s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₁:=(Km R hs).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).add (hy.const_mul (2^R*(R*(2*c)))))
  have h₂:=(nZ R hs).mul_const (2^R*(R*(2*c)))
  have he:(fun y:ℕ=>e5 R y/(y:ℝ)^s*(2^R*(R*(2*c)))) =
      (fun y:ℕ=>e5 R y*(2^R*(R*(2*c)))*(y:ℝ)^(-s)):=by
    ext y
    rw [𝔭 (by positivity:(0:ℝ)≤y)]
    ring
  rw [he] at h₂
  unfold kq
  simpa only [zero_mul,mul_zero,add_zero,zero_add] using h₁.add h₂
theorem rV {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ)
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty) (k:ℕ) :
    Integrable (fun u=>‖u‖^k*‖Φ u*eD B u‖):=by
  have hi:=((SchwartzMap.integrable_pow_mul volume Φ k).add
    (SchwartzMap.integrable_pow_mul volume Φ (k+B.card))).const_mul
    (((max (𝒣 ι) 1:ℕ):ℝ)^B.card*2^(B.card-1))
  apply hi.mono' ((continuous_norm.pow k).mul
    ((Φ.continuous.mul (wB B hB)).norm)).aestronglyMeasurable
  filter_upwards [] with u
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity),norm_mul]
  calc
    _ ≤ ‖u‖^k*(‖Φ u‖*((((max (𝒣 ι) 1:ℕ):ℝ)^B.card*
      2^(B.card-1))*(1+‖u‖^B.card))):=by
      gcongr; exact qU B hB u
    _ = _:=by rw [pow_add]; ring
theorem Je {V:Type*} [NormedAddCommGroup V]
    [MeasurableSpace V] [BorelSpace V] (μ:Measure V) (f:V → ℂ)
    (hf:Integrable f μ) (k:ℕ) (hk:Integrable (fun u=>‖u‖^k*‖f u‖) μ)
    {U:ℝ} (hU:0<U) :
    ‖∫ u in {u | U<‖u‖},f u ∂μ‖ ≤ (∫ u,‖u‖^k*‖f u‖ ∂μ)/U^k:=by
  let S:Set V:={u | U<‖u‖}
  have hS:MeasurableSet S:=measurableSet_lt measurable_const continuous_norm.measurable
  have hbound:∀ᵐ u ∂μ.restrict S,‖f u‖≤(U^k)⁻¹*(‖u‖^k*‖f u‖):=by
    filter_upwards [ae_restrict_mem hS] with u hu
    have hp:U^k≤‖u‖^k:=pow_le_pow_left₀ hU.le hu.le k
    have hdiv:1≤(U^k)⁻¹*‖u‖^k:=by
      rw [← div_eq_inv_mul]
      exact (one_le_div (pow_pos hU k)).mpr hp
    calc
      _ ≤ ((U^k)⁻¹*‖u‖^k)*‖f u‖:=by nlinarith [norm_nonneg (f u)]
      _ = _:=by ring
  calc
    _ ≤ ∫ u in S,‖f u‖ ∂μ:=norm_integral_le_integral_norm _
    _ ≤ ∫ u in S,(U^k)⁻¹*(‖u‖^k*‖f u‖) ∂μ :=
      integral_mono_ae hf.integrableOn.norm ((hk.const_mul _).integrableOn) hbound
    _ ≤ ∫ u,(U^k)⁻¹*(‖u‖^k*‖f u‖) ∂μ :=
      setIntegral_le_integral (hk.const_mul _) (by filter_upwards [] with u; positivity)
    _ = _:=by rw [integral_const_mul]; ring
theorem Jg {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ)
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty) (k:ℕ)
    {U:ℝ} (hU:0<U) :
    ‖∫ u in {u | U<‖u‖},Φ u*eD B u‖ ≤
      (∫ u,‖u‖^k*‖Φ u*eD B u‖)/U^k :=
  Je volume _ (lJ Φ B hB) k
    (rV Φ B hB k) hU
theorem wC (R:ℕ) (s:ℝ) {y:ℕ} (hy:1≤y) :
    0≤jg R s y:=by
  have hl:0≤𝒜 (y:ℝ):=𝒬 (by exact_mod_cast hy)
  have hp:=m5 y
  have he:0≤𝒤 (dS R/(y:ℝ))-1 :=
    sub_nonneg.mpr (𝔅 (by
      exact div_nonneg (kd R) (by positivity)))
  unfold jg
  positivity
theorem Mv (R:ℕ) {c:ℝ} (hc:0≤c) (s:ℝ)
    {y:ℕ} (hy:1≤y):0≤kq R c s y:=by
  have he:=wC R s hy
  have hm:0≤e5 R y:=(𝓑 _).le
  unfold kq
  positivity
theorem Jh {ι:Type*} [Fintype ι] (u:ι → ℝ)
    {L U:ℝ} (hL:0<L) (hu:∀ i,|u i|≤U) :
    (∑ i,‖cV (u i)/(L:ℂ)‖) ≤ (𝒣 ι:ℝ)*(1+U)/L:=by
  calc
    _ ≤ ∑ _i:ι,(1+U)/L:=by
      apply 𝒨
      intro i _
      rw [norm_div,𝓃,𝒭,abs_of_pos hL]
      apply div_le_div_of_nonneg_right _ hL.le
      exact (M6 (u i)).trans (by linarith [hu i])
    _ = _:=by simp; ring
theorem tW :
    ∃ c>0,∃ ε>0,∀ {ι:Type*} [Fintype ι] {δ R:ℕ},δ≤1 →
      ∀ (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι)),
      (∀ p:𝒠,∀ S∈A p,S.Nonempty) →
      (∀ p:𝒠,(A p).card≤R) →
      (∀ S∈B,S.Nonempty) → B.card≤R → ∀ {y:ℕ},2≤y →
      (∀ p:𝒠,y<(p:ℕ) → A p=B) →
      ∀ (u:ι → ℝ) {t:ℕ},(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ) →
      ∀ {L U s:ℝ},0<L → 0≤U → (∀ i,|u i|≤U) →
      (𝒣 ι:ℝ)*(1+U)/L<ε →
      (𝒣 ι:ℝ)*(1+U)/L≤(y:ℝ)^(-s) →
      ‖(L:ℂ)^t*(∑' d:cZ A,
        aZ δ d.val (fun i=>cV (u i)/(L:ℂ))) -
        g5 δ A B (fun _=>0)*gJ B (fun i=>cV (u i))‖ ≤
      ‖gJ B (fun i=>cV (u i))‖*kq R c s y:=by
  obtain ⟨c,hc,ε,hε,SH⟩:=Dq
  refine ⟨c,hc,ε,hε,?_⟩
  intro ι _ δ R hδ A B hA hR hB Rb y hy hgen u t ht L U s hL hU hu oA Ro
  apply (SH hδ A B hA hR hB Rb hy hgen u ht hL hU hu oA
    ((Jh u hL hu).trans Ro)).trans
  have hE:=wC R s (show 1≤y by omega)
  have hCB:(B.card:ℝ)≤R:=by exact_mod_cast Rb
  have h2:(2:ℝ)^B.card≤2^R:=pow_le_pow_right₀ (by norm_num) Rb
  have hζ:2^B.card*(B.card*(2*c*((𝒣 ι:ℝ)*(1+U)/L))) ≤
      (2^R*(R*(2*c)))*(y:ℝ)^(-s):=by
    calc
      _ ≤ 2^R*(R*(2*c*(y:ℝ)^(-s))):=by gcongr
      _ = _:=by ring
  unfold kq
  have hM:0≤e5 R y:=(𝓑 _).le
  have hmul:=mul_le_mul_of_nonneg_left hζ hM
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (add_le_add_right hζ 1) hE
  · calc
      _ ≤ e5 R y*((2^R*(R*(2*c)))*(y:ℝ)^(-s)):=hmul
      _ = _:=by ring
theorem Bd {ι:Type*} [Fintype ι] {δ R:ℕ}
    (hδ:δ≤1) (A:ℕ → Finset (Finset ι)) {L:ℝ} (hL:0<L)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R)
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) :
    Integrable (fun u=>Φ u * (∑' d:cZ A,
      aZ δ d.val (f6 L u))):=by
  exact Φ.integrable.mul_bdd
    (rE hδ A hL hA hR).aestronglyMeasurable
    (𝔡 (rF hδ A hL hA hR))
theorem Lk {V:Type*} [MeasurableSpace V]
    (μ:Measure V) (f g:V → ℂ) (hf:Integrable f μ) (hg:Integrable g μ)
    (S:Set V) (hS:MeasurableSet S) (H:ℂ) {E:ℝ}
    (he:‖(∫ u in S,f u ∂μ)-H*(∫ u in S,g u ∂μ)‖≤E) :
    ‖(∫ u,f u ∂μ)-H*(∫ u,g u ∂μ)‖ ≤
      E + ‖∫ u in Sᶜ,f u ∂μ‖ + ‖H‖*‖∫ u in Sᶜ,g u ∂μ‖:=by
  rw [← integral_add_compl hS hf,← integral_add_compl hS hg]
  calc
    _ = ‖((∫ u in S,f u ∂μ)-H*(∫ u in S,g u ∂μ)) +
      ((∫ u in Sᶜ,f u ∂μ)-H*(∫ u in Sᶜ,g u ∂μ))‖:=by congr 1; ring
    _ ≤ ‖(∫ u in S,f u ∂μ)-H*(∫ u in S,g u ∂μ)‖ +
      ‖(∫ u in Sᶜ,f u ∂μ)-H*(∫ u in Sᶜ,g u ∂μ)‖:=norm_add_le _ _
    _ ≤ E + (‖∫ u in Sᶜ,f u ∂μ‖ + ‖H‖*‖∫ u in Sᶜ,g u ∂μ‖):=by
      apply add_le_add he
      simpa only [norm_mul] using norm_sub_le (∫ u in Sᶜ,f u ∂μ)
        (H*(∫ u in Sᶜ,g u ∂μ))
    _ = _:=by ring
theorem wW :
    ∃ c>0,∃ ε>0,∀ {ι:Type*} [Fintype ι] {δ R:ℕ},δ≤1 →
      ∀ (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι)),
      (∀ p:𝒠,∀ S∈A p,S.Nonempty) →
      (∀ p:𝒠,(A p).card≤R) →
      (∀ S∈B,S.Nonempty) → B.card≤R → ∀ {y:ℕ},2≤y →
      (∀ p:𝒠,y<(p:ℕ) → A p=B) →
      ∀ (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) {t:ℕ},
      (∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ) →
      ∀ {L U s:ℝ},0<L → 0<U →
      (𝒣 ι:ℝ)*(1+U)/L<ε →
      (𝒣 ι:ℝ)*(1+U)/L≤(y:ℝ)^(-s) → ∀ k₁ k₂:ℕ,
      ‖(L:ℂ)^t*(∫ u,Φ u*(∑' d:cZ A,
        aZ δ d.val (f6 L u))) -
        g5 δ A B (fun _=>0)*dD Φ B‖ ≤
      lK Φ B*kq R c s y +
      L^t*(𝒤 ((2*R)*𝒜 (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re)/U^k₁)*
        (∫ u,‖u‖^k₁*‖Φ u‖) +
      e5 R y*(∫ u,‖u‖^k₂*‖Φ u*eD B u‖)/U^k₂:=by
  obtain ⟨c,hc,ε,hε,SH⟩:=tW
  refine ⟨c,hc,ε,hε,?_⟩
  intro ι _ δ R hδ A B hA hR hB Rb y hy hgen Φ t ht L U s hL hU oA SZ k₁ k₂
  let T:=fun u:EuclideanSpace ℝ ι=>∑' d:cZ A,
    aZ δ d.val (f6 L u)
  let S:Set (EuclideanSpace ℝ ι):={u | ‖u‖≤U}
  have hS:MeasurableSet S:=measurableSet_le continuous_norm.measurable measurable_const
  have hSc:Sᶜ={u | U<‖u‖}:=by ext u; simp [S]
  have hT:Integrable (fun u=>Φ u*T u):=Bd hδ A hL hA hR Φ
  have hcT:Integrable (fun u=>Φ u*((L:ℂ)^t*T u)):=by
    simpa only [mul_left_comm] using hT.const_mul ((L:ℂ)^t)
  have hK:=lJ Φ B hB
  have hpoint:∀ u∈S,‖(L:ℂ)^t*T u-g5 δ A B (fun _=>0)*
      eD B u‖≤‖eD B u‖*kq R c s y:=by
    intro u hu
    have hui:∀ i,|u i|≤U:=by
      intro i
      have hh:|u i|≤‖u‖:=by simpa only [𝒭] using PiLp.norm_apply_le u i
      exact hh.trans hu
    exact SH hδ A B hA hR hB Rb hy hgen (fun i=>u i) ht hL hU.le hui oA SZ
  have he:=Lh Φ B hB S hS (fun u=>(L:ℂ)^t*T u)
    hcT.integrableOn (g5 δ A B (fun _=>0))
    (Mv R hc.le s (y:=y) (by omega)) hpoint
  have hall:=Lk volume (fun u=>Φ u*((L:ℂ)^t*T u))
    (fun u=>Φ u*eD B u) hcT hK S hS
    (g5 δ A B (fun _=>0)) he
  have hid:∀ D:Set (EuclideanSpace ℝ ι),
      (∫ u in D,Φ u*((L:ℂ)^t*T u)) = (L:ℂ)^t*∫ u in D,Φ u*T u:=by
    intro D
    rw [← integral_const_mul]
    congr 1; ext u; ring
  have Ws:(∫ u,Φ u*((L:ℂ)^t*T u))=(L:ℂ)^t*∫ u,Φ u*T u:=by
    rw [← integral_const_mul]
    congr 1; ext u; ring
  rw [Ws,hid,hSc] at hall
  apply hall.trans
  rw [norm_mul,norm_pow,𝓃,𝒭,abs_of_pos hL]
  apply add_le_add
  · apply add_le_add_right
    have hb:=Jb hδ A hL hU hA hR Φ k₁
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (pow_nonneg hL.le t)
  · have hH:=Ep hδ A B (fun _=>(0:ℂ)) (by intro i; simp)
      (y:=y) (by omega) hR Rb hgen
    have hb:=Jg Φ B hB k₂ hU
    calc
      _ ≤ e5 R y*((∫ u,‖u‖^k₂*‖Φ u*eD B u‖)/U^k₂) :=
        mul_le_mul hH hb (norm_nonneg _) (𝓑 _).le
      _ = _:=by ring
noncomputable def gX (b:ℕ) (L:ℝ):ℕ:=⌊L^b⌋₊
noncomputable def jD (b:ℕ):ℝ:=(4*(b:ℝ))⁻¹
theorem xP {b:ℕ} (hb:0<b):0<jD b:=by
  unfold jD
  positivity
theorem rG {b:ℕ} (hb:0<b) :
    Tendsto (gX b) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_pow_atTop (by omega:b≠0))
theorem Ot (C:ℝ) {L:ℝ} (hL:0<L) :
    C*(1+𝓓 L)/L = C*(L^(-1:ℝ)+L^(-(1/2):ℝ)):=by
  have hp:L^(1/2:ℝ)/L = L^(-(1/2):ℝ):=by
    calc
      _ = L^(1/2:ℝ)/L^(1:ℝ):=by rw [𝓩]
      _ = L^((1/2:ℝ)-1):=(𝕉 hL _ _).symm
      _ = _:=by norm_num
  rw [Ć,Real.rpow_neg_one,← hp]
  ring
theorem Nv (C:ℝ) :
    Tendsto (fun L:ℝ=>C*(1+𝓓 L)/L) atTop (𝓝 0):=by
  have h₁:=tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1)
  have h₂:=tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/2)
  have hh:=(h₁.add h₂).const_mul C
  simp only [add_zero,mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  exact (Ot C hL).symm
theorem Nw (C:ℝ) {L:ℝ} (hL:0<L) :
    (C*(1+𝓓 L)/L)/(L^(-(1/4):ℝ)) =
      C*(L^(-(3/4):ℝ)+L^(-(1/4):ℝ)):=by
  rw [Ot C hL,mul_div_assoc,add_div,← 𝕉 hL,← 𝕉 hL]
  norm_num
theorem Cd (C:ℝ) :
    ∀ᶠ L:ℝ in atTop,C*(1+𝓓 L)/L≤L^(-(1/4):ℝ):=by
  have h₁:=tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<3/4)
  have h₂:=tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/4)
  have hh:=(h₁.add h₂).const_mul C
  simp only [add_zero,mul_zero] at hh
  filter_upwards [hh.eventually_lt_const zero_lt_one,eventually_gt_atTop (0:ℝ)] with L h hL
  apply (div_le_one (𝕚 hL _)).mp
  rw [Nw C hL]
  exact h.le
theorem Ny {b:ℕ} (hb:0<b) {L:ℝ} (hL:1≤L) :
    L^(-(1/4):ℝ) ≤ (gX b L:ℝ)^(-jD b):=by
  have hLb:1≤L^b:=one_le_pow₀ hL
  have hy:0<(gX b L:ℝ):=by
    have:1≤gX b L:=(Nat.one_le_floor_iff _).mpr hLb
    exact_mod_cast (show 0<gX b L by omega)
  have hyle:(gX b L:ℝ)≤L^b:=𝔨 (by positivity)
  have hb0:(b:ℝ)≠0:=by exact_mod_cast hb.ne'
  have hexp:(b:ℝ)*(-jD b)=-(1/4:ℝ):=by
    unfold jD
    field_simp
  calc
    _ = L^((b:ℝ)*(-jD b)):=by rw [hexp]
    _ = (L^b)^(-jD b):=by
      rw [Real.rpow_mul (by linarith),𝔧]
    _ ≤ _:=𝖂 hy hyle (by
      have:=xP hb; linarith)
theorem D4 {b:ℕ} (hb:0<b) (C:ℝ) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,0<L ∧ 2≤gX b L ∧
      C*(1+𝓓 L)/L<ε ∧
      C*(1+𝓓 L)/L≤(gX b L:ℝ)^(-jD b):=by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (rG hb).eventually (eventually_ge_atTop 2),
    (Nv C).eventually_lt_const hε,
    Cd C] with L hL hy Yc hbound
  exact ⟨by linarith,hy,Yc,hbound.trans (Ny hb hL)⟩
theorem E4 (a:ℕ → ℝ)
    (ha:Tendsto (fun y:ℕ=>a y/(y:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ y:ℕ in atTop,a y≤y:=by
  filter_upwards [ha.eventually_lt_const zero_lt_one,eventually_ge_atTop 1] with y h hy
  exact ((div_le_one (by exact_mod_cast hy:0<(y:ℝ))).mp h.le)
theorem wD (a:ℕ → ℝ)
    (ha:Tendsto (fun y:ℕ=>a y/(y:ℝ)) atTop (𝓝 0))
    {b:ℕ} (hb:0<b) :
    ∀ᶠ L:ℝ in atTop,a (gX b L)≤L^b:=by
  filter_upwards [(rG hb).eventually (E4 a ha),
    eventually_ge_atTop (0:ℝ)] with L h hL
  exact h.trans (𝔨 (pow_nonneg hL b))
theorem Qk {L:ℝ} (hL:0≤L) (n:ℕ) :
    (𝓓 L)^(2*n) = L^n:=by rw [pow_mul,𝕲 hL]
theorem Nz {L Z I:ℝ} (hL:0<L) (hI:0≤I) (R t:ℕ)
    (hZ:Z≤((3/2:ℝ)*L)^(2*R)) :
    L^t*(Z/(𝓓 L)^(2*(2*R+t+1)))*I≤((3/2:ℝ)^(2*R)*I)/L:=by
  rw [Qk hL.le]
  calc
    _ ≤ L^t*((((3/2:ℝ)*L)^(2*R))/L^(2*R+t+1))*I:=by gcongr
    _ = _:=by rw [mul_pow,pow_add,pow_add,pow_one]; field_simp
theorem NA {L Z I:ℝ} (hL:0<L) (hI:0≤I) (b:ℕ)
    (hZ:Z≤L^b) :
    Z*I/(𝓓 L)^(2*(b+1))≤I/L:=by
  rw [Qk hL.le]
  calc
    _ ≤ L^b*I/L^(b+1):=by gcongr
    _ = _:=by rw [pow_succ]; field_simp
theorem mo {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) (B:Finset (Finset ι))
    (hB:∀ S∈B,S.Nonempty) (R t b:ℕ) (Rb:B.card≤R) (hb:0<b)
    (ht:(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ)) :
    ∃ E:ℝ → ℝ,Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ L:ℝ in atTop,∀ δ:ℕ,δ≤1 → ∀ A:ℕ → Finset (Finset ι),
      (∀ p:𝒠,∀ S∈A p,S.Nonempty) →
      (∀ p:𝒠,(A p).card≤R) →
      (∀ p:𝒠,gX b L<(p:ℕ) → A p=B) →
      ‖(L:ℂ)^t*(∫ u,Φ u*(∑' d:cZ A,
        aZ δ d.val (f6 L u))) -
        g5 δ A B (fun _=>0)*dD Φ B‖ ≤ E L:=by
  obtain ⟨c,hc,ε,hε,Vg⟩:=wW
  obtain ⟨L₀,hL₀,hz⟩:=A9
  let I₁:ℝ:=(3/2:ℝ)^(2*R)*(∫ u,‖u‖^(2*(2*R+t+1))*‖Φ u‖)
  let I₂:ℝ:=∫ u,‖u‖^(2*(b+1))*‖Φ u*eD B u‖
  let E:ℝ → ℝ:=fun L=>lK Φ B*
    kq R c (jD b) (gX b L) + I₁/L + I₂/L
  refine ⟨E,?_,?_⟩
  · have SH:=((Lj R c (xP hb)).comp
      (rG hb)).const_mul (lK Φ B)
    have h₁:Tendsto (fun L:ℝ=>I₁/L) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
    have h₂:Tendsto (fun L:ℝ=>I₂/L) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
    simpa only [mul_zero,add_zero,𝒷,E] using (SH.add h₁).add h₂
  · have hM:Tendsto (fun y:ℕ=>e5 R y/(y:ℝ)) atTop (𝓝 0):=by
      simpa only [𝓩] using nZ R zero_lt_one
    filter_upwards [D4 hb (𝒣 ι:ℝ) hε,
      wD (e5 R) hM hb,
      eventually_ge_atTop L₀] with L TQ SI Xx
    intro δ hδ A hA hR hgen
    obtain ⟨hL,hy,oA,SZ⟩:=TQ
    have hbound:=Vg hδ A B hA hR hB Rb hy hgen Φ ht hL
      (Real.sqrt_pos.mpr hL) oA SZ (2*(2*R+t+1)) (2*(b+1))
    apply hbound.trans
    apply add_le_add
    · apply add_le_add_right
      exact Nz hL (integral_nonneg (fun _=>by positivity)) R t (hz L Xx R)
    · exact NA hL (integral_nonneg (fun _=>by positivity)) b SI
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
section S5
open scoped FourierTransform SchwartzMap ContDiff
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
noncomputable def cO (ℓ:V →L[ℝ] ℝ) (m u:V):ℂ :=
  (ℓ m:ℂ)+𝓚*(inner ℝ u m:ℂ)
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem Er (ℓ:V →L[ℝ] ℝ) (m u:V) :
    (cO ℓ m u).re = ℓ m:=by simp [cO]
noncomputable def jt {α:Type*} [Fintype α] (m:α → V) (y:α → ℝ):V :=
  ∑ i,y i • m i
noncomputable def c9 (α:Type*) [Fintype α]:Measure (α → ℝ) :=
  Measure.pi (fun _:α=>volume.restrict (Ioi 0))
instance {α:Type*} [Fintype α]:SigmaFinite (c9 α):=by
  unfold c9
  infer_instance
theorem jh (α:Type*) [Fintype α] :
    c9 α = volume.restrict (Set.pi univ (fun _:α=>Ioi (0:ℝ))):=by
  rw [volume_pi,Measure.restrict_pi_pi]
  rfl
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem ND {α:Type*} [Fintype α] (ℓ:V →L[ℝ] ℝ)
    (m:α → V) (u:V) (y:α → ℝ) :
    (∏ i,𝒵 (-cO ℓ (m i) u * (y i:ℂ))) = 𝒵 (-(ℓ (jt m y):ℂ)-𝓚*(inner ℝ u (jt m y):ℂ)):=by
  rw [← 𝕏]
  congr 1
  simp only [jt,map_sum,map_smul,smul_eq_mul,inner_sum,inner_smul_right, 𝓉,𝒾]
  rw [← 𝔥,𝒦,← 𝓈]
  apply 𝒡 rfl
  intro i _
  unfold cO
  ring
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem Lm {α:Type*} [Fintype α] (ℓ:V →L[ℝ] ℝ)
    (m:α → V) (u:V) (y:α → ℝ) :
    ‖∏ i,𝒵 (-cO ℓ (m i) u * (y i:ℂ))‖ =
      ∏ i,𝒤 (-ℓ (m i) * y i):=by
  rw [norm_prod]
  apply 𝓄 rfl
  intro i _
  simp [𝔋,cO]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem E5 {α:Type*} [Fintype α]
    (ℓ:V →L[ℝ] ℝ) (m:α → V) (hm:∀ i,0<ℓ (m i)) (u:V) :
    (∫ y,∏ i,𝒵 (-cO ℓ (m i) u * (y i:ℂ))
      ∂c9 α) = ∏ i,(cO ℓ (m i) u)⁻¹:=by
  rw [c9,integral_fintype_prod_eq_prod
    (fun i (y:ℝ)=>𝒵 (-cO ℓ (m i) u * (y:ℂ)))]
  apply 𝓄 rfl
  intro i _
  simpa using integral_exp_mul_complex_Ioi (a:=-cO ℓ (m i) u)
    (by simp [hm i]) 0
theorem wX {α:Type*} [Fintype α]
    (Ψ:SchwartzMap V ℂ) (ℓ:V →L[ℝ] ℝ) (m:α → V) (hm:∀ i,0<ℓ (m i)) :
    Integrable (fun z:V × (α → ℝ)=>Ψ z.1 *
      ∏ i,𝒵 (-cO ℓ (m i) z.1 * (z.2 i:ℂ)))
      (volume.prod (c9 α)):=by
  have he:Integrable (fun y:α → ℝ=>∏ i,𝒤 (-ℓ (m i)*y i))
      (c9 α):=by
    exact Integrable.fintype_prod (f:=fun i y=>𝒤 (-ℓ (m i)*y))
      (μ:=fun _=>volume.restrict (Ioi 0))
      (fun i=>integrableOn_exp_mul_Ioi (by linarith [hm i]) 0)
  have hb:=(Ψ.integrable (μ:=volume)).norm.mul_prod he
  apply hb.mono'
  · apply Continuous.aestronglyMeasurable
    apply Continuous.mul (Ψ.continuous.comp continuous_fst)
    apply continuous_finsetProd
    intro i _
    unfold cO
    fun_prop
  · filter_upwards [] with z
    rw [norm_mul,Lm]
theorem wI {α:Type*} [Fintype α]
    (Ψ:SchwartzMap V ℂ) (ℓ:V →L[ℝ] ℝ) (m:α → V) (hm:∀ i,0<ℓ (m i)) :
    (∫ u:V,Ψ u*(∏ i,(cO ℓ (m i) u)⁻¹)) =
      ∫ y,(∫ u:V,Ψ u * 𝒵 (-(ℓ (jt m y):ℂ)-𝓚*(inner ℝ u (jt m y):ℂ)))
        ∂c9 α:=by
  calc
    _ = ∫ u:V,∫ y,Ψ u*(∏ i,𝒵 (-cO ℓ (m i) u * (y i:ℂ)))
        ∂c9 α:=by
      apply integral_congr_ae
      filter_upwards [] with u
      rw [integral_const_mul,E5 ℓ m hm]
    _ = ∫ y,(∫ u:V,Ψ u*(∏ i,𝒵 (-cO ℓ (m i) u * (y i:ℂ))))
        ∂c9 α :=
      integral_integral_swap (wX Ψ ℓ m hm)
    _ = _:=by simp only [ND]
theorem D5 {α:Type*} [Fintype α]
    (ℓ:V →L[ℝ] ℝ) (F:V → ℂ) (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F)
    (m:α → V) (hm:∀ i,0<ℓ (m i)) :
    (∫ u:V,bU ℓ F hF hFs u*(∏ i,(cO ℓ (m i) u)⁻¹)) =
      ∫ y,F (jt m y) ∂c9 α:=by
  rw [wI _ ℓ m hm]
  simp only [qv]
theorem pD {α:Type*} [Fintype α]
    (ℓ:V →L[ℝ] ℝ) (ms:List V) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F)
    (m:α → V) (hm:∀ i,0<ℓ (m i)) :
    (∫ u:V,bU ℓ F hF hFs u *
      (ms.map (fun m=>cO ℓ m u)).prod *
      (∏ i,(cO ℓ (m i) u)⁻¹)) =
      ∫ y,dL ms F (jt m y) ∂c9 α:=by
  rw [← D5 ℓ (dL ms F)
    (k3 ms F hF) (lB ms F hFs) m hm]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [qL ℓ ms F hF hFs u]
  simp only [cO,mul_comm (bU ℓ F hF hFs u)]
end S5
theorem Mw {ι:Type*} (S:Finset ι) (hS:S.card≤2) (w:ι → ℂ) :
    oX S w = (∏ i∈S,w i)*if S.card=2 then (∑ i∈S,w i)⁻¹ else 1:=by
  classical
  have hc:S.card=0 ∨ S.card=1 ∨ S.card=2:=by omega
  rcases hc with hc|hc|hc
  · have hs:S=∅:=Finset.card_eq_zero.mp hc
    subst S
    simp [oX,jc]
  · obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp hc
    simp [Oq]
  · obtain ⟨i,j,hij,rfl⟩:=Finset.card_eq_two.mp hc
    simp [RW hij,hij,div_eq_mul_inv]
theorem u7 {ι α:Type*} [Fintype ι]
    (b:ι → α) (R:Finset α) (hR:∀ i,b i∈R)
    (hcard:∀ r∈R,(𝒝.filter fun i=>b i=r).card≤2) (w:ι → ℂ) :
    gJ (cP b R) w =
      (∏ i,w i)*(∏ r∈R.filter (fun r=>(𝒝.filter fun i=>b i=r).card=2),
        (∑ i∈𝒝.filter (fun i=>b i=r),w i)⁻¹):=by
  classical
  rw [Qz]
  calc
    _ = ∏ r∈R,(∏ i∈𝒝.filter (fun i=>b i=r),w i)*
        (if (𝒝.filter (fun i=>b i=r)).card=2 then
          (∑ i∈𝒝.filter (fun i=>b i=r),w i)⁻¹ else 1):=by
      apply 𝓄 rfl
      intro r hr
      exact Mw _ (hcard r hr) w
    _ = _:=by
      rw [𝓒,Finset.prod_fiberwise_of_maps_to (fun i _=>hR i)]
      congr 1
      exact (𝕞 ..).symm
section Ou
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
noncomputable def e9 (ι:Type*) [Fintype ι] :
    List (EuclideanSpace ℝ ι):=by
  classical
  exact 𝒝.toList.map (fun i=>EuclideanSpace.single i (1:ℝ))
noncomputable def j3 {ι α:Type*} [Fintype ι]
    (b:ι → α) (R:Finset α):Finset α:=by
  classical
  exact R.filter (fun r=>(𝒝.filter (fun i=>b i=r)).card=2)
noncomputable def ow {ι α:Type*} [Fintype ι]
    (b:ι → α) (r:α):EuclideanSpace ℝ ι:=by
  classical
  exact ∑ i∈𝒝.filter (fun i=>b i=r),EuclideanSpace.single i (1:ℝ)
@[simp] theorem Gv {ι:Type*} [Fintype ι]
    (i:ι) (u:EuclideanSpace ℝ ι) :
    cO (aR ι) (EuclideanSpace.single i (1:ℝ)) u =
      cV (u i):=by
  classical
  simp [cO,cV,oq,EuclideanSpace.inner_single_right]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem Pv {α:Type*} (ℓ:V →L[ℝ] ℝ) (S:Finset α)
    (m:α → V) (u:V) :
    cO ℓ (∑ i∈S,m i) u = ∑ i∈S,cO ℓ (m i) u:=by
  simp [cO,map_sum,inner_sum,𝓉,𝒦,𝒻]
@[simp] theorem u9 {ι α:Type*} [Fintype ι]
    (b:ι → α) (r:α) (u:EuclideanSpace ℝ ι) :
    cO (aR ι) (ow b r) u =
      ∑ i∈𝒝.filter (fun i=>b i=r),cV (u i):=by
  classical
  simp [ow,Pv]
@[simp] theorem lD {ι:Type*} [Fintype ι]
    (u:EuclideanSpace ℝ ι) :
    ((e9 ι).map (fun m=>cO (aR ι) m u)).prod =
      ∏ i,cV (u i):=by
  classical
  simp [e9,𝖐,𝒷]
theorem RD {ι α:Type*} [Fintype ι]
    (b:ι → α) (R:Finset α) (r:j3 b R) :
    0 < aR ι (ow b r.val):=by
  classical
  have hr:(𝒝.filter (fun i=>b i=r.val)).card=2 :=
    (𝒞.mp r.property).2
  have h:=congrArg Ī (u9 b r.val (0:EuclideanSpace ℝ ι))
  simp only [Er,𝔝,Qj,𝓂] at h
  rw [h,hr]
  norm_num
theorem Jj {ι α:Type*} [Fintype ι]
    (b:ι → α) (R:Finset α) (hR:∀ i,b i∈R)
    (hcard:∀ r∈R,(𝒝.filter fun i=>b i=r).card≤2)
    (F:EuclideanSpace ℝ ι → ℂ) (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) :
    dD (bU (aR ι) F hF hFs) (cP b R) =
      ∫ y,dL (e9 ι) F
        (jt (fun r:j3 b R=>ow b r.val) y)
          ∂c9 (j3 b R):=by
  classical
  rw [← pD (aR ι) (e9 ι)
    F hF hFs (fun r:j3 b R=>ow b r.val) (RD b R)]
  unfold dD
  apply integral_congr_ae
  filter_upwards [] with u
  rw [eD,u7 b R hR hcard,lD]
  simp only [u9]
  have hp:=𝔬 (s:=j3 b R)
    (f:=fun r:α=>(∑ i∈𝒝.filter (fun i=>b i=r),cV (u i))⁻¹)
  rw [hp,mul_assoc]
  rfl
end Ou
theorem Dr {ι:Type*} [Fintype ι] (b:ι → ℤ) :
    ∀ S∈dM b,S.Nonempty:=by
  intro S hS
  exact ((n8 b (𝒝.image b) S).mp hS).1
theorem NR {ι:Type*} [Fintype ι] (b:ι → ℤ) (p:ℕ) :
    ∀ S∈gP b p,S.Nonempty:=by
  intro S hS
  exact ((n8 _ _ S).mp hS).1
theorem E9 {ι:Type*} [Fintype ι] (b:ι → ℤ) (p:ℕ) (a:ℤ) :
    ∀ S∈d6 b p a,S.Nonempty:=by
  intro S hS
  exact ((m8 b p a S).mp hS).1
theorem Pw {ι:Type*} [Fintype ι] (b:ι → ℤ) :
    (∑ S∈dM b,(-1:ℤ)^S.card) = -((𝒝.image b).card:ℤ):=by
  apply oc
  intro r hr
  obtain ⟨i,_,hi⟩:=𝒱.mp hr
  exact ⟨i,hi⟩
theorem qX {ι:Type*} [Fintype ι]
    (F:EuclideanSpace ℝ ι → ℂ) (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F)
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty) (t β:ℕ) (hβ:0<β)
    (ht:(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ)) :
    ∃ E:ℝ → ℝ,Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ L:ℝ in atTop,∀ b:ι → ℤ,dM b=B → ∀ D:ℕ,
      (∀ i,(b i).natAbs≤D) → 2*D≤gX β L →
      ‖(L:ℂ)^t*lG 0 (gP b) L F -
        (g9 (𝒝.image b):ℂ)*
          dD (bU (aR ι) F hF hFs) B‖ ≤ E L:=by
  obtain ⟨E,hE,hbound⟩:=mo
    (bU (aR ι) F hF hFs) B hB
    (2^𝒣 ι) t β (oL B) hβ ht
  refine ⟨E,hE,?_⟩
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with L hbound hL
  intro b hb D hD hDL
  have hA:=fun p:𝒠=>NR b p
  have hR:=fun p:𝒠=>oL (gP b p)
  have hgen:∀ p:𝒠,gX β L<(p:ℕ) → gP b p=B:=by
    intro p hp
    exact (Dh b hD (hDL.trans_lt hp)).trans hb
  have h:=hbound 0 (by omega) (gP b) hA hR hgen
  rw [← r9 (by omega) (gP b) hL hA hR F hF hFs] at h
  rw [← hb,J4] at h
  simpa only [hb] using h
theorem rW {ι:Type*} [Fintype ι]
    (F:EuclideanSpace ℝ ι → ℂ) (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F)
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty) (t β:ℕ) (hβ:0<β)
    (ht:(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ)) :
    ∃ E:ℝ → ℝ,Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ L:ℝ in atTop,∀ b:ι → ℤ,dM b=B → ∀ a:ℤ,
      (∀ i,b i≠a) → ∀ D:ℕ,(∀ i,(b i).natAbs≤D) → a.natAbs≤D →
      2*D≤gX β L →
      ‖(L:ℂ)^t*lG 1 (fun p=>d6 b p a) L F -
        (g9 (insert a (𝒝.image b)):ℂ)*
          dD (bU (aR ι) F hF hFs) B‖ ≤ E L:=by
  obtain ⟨E,hE,hbound⟩:=mo
    (bU (aR ι) F hF hFs) B hB
    (2^𝒣 ι) t β (oL B) hβ ht
  refine ⟨E,hE,?_⟩
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with L hbound hL
  intro b hb a ha D hD UO hDL
  have hA:=fun p:𝒠=>E9 b p a
  have hR:=fun p:𝒠=>oL (d6 b p a)
  have hgen:∀ p:𝒠,gX β L<(p:ℕ) → d6 b p a=B:=by
    intro p hp
    exact (v9 b a ha hD UO (hDL.trans_lt hp)).trans hb
  have h:=hbound 1 (by omega) (fun p=>d6 b p a) hA hR hgen
  rw [← r9 (by omega) (fun p=>d6 b p a)
    hL hA hR F hF hFs] at h
  rw [← hb,Mr b a ha] at h
  simpa only [hb] using h
theorem wY {n:ℕ}
    (F:(Fin (n+1) → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (qG:rho<1) (cD:eo F rho)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)))
    (M:ℝ) (hM:0≤M) (hbound:∀ v,(∀ i,0≤v i) → |F v|≤M)
    (B:Finset (Finset (Fin (n+1)))) (hB:∀ S∈B,S.Nonempty)
    (t β:ℕ) (hβ:0<β) (ht:(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ)) :
    ∃ E:ℕ → ℝ,Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ X:ℕ in atTop,∀ b:Fin (n+1) → ℕ,
      dM (fun i=>(b i:ℤ))=B → ∀ D:ℕ,
      (∀ i,b i≤D) → 2*D≤gX β (𝒜 X) →
      ‖(𝒜 X:ℂ)^t*(average X (fun m=>aO X F m b):ℂ) -
        (g9 (𝒝.image fun i=>(b i:ℤ)):ℂ)*
          dD (bU (aR (Fin (n+1)))
            (fun v=>(F v.ofLp:ℂ)) hF hFs) B‖ ≤ E X:=by
  obtain ⟨E,hE,S6⟩:=qX
    (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)) hF hFs B hB t β hβ ht
  let err:ℝ → ℝ:=fun L=>(2*M*(1+rho)^n)*L^(n+t)*𝒤 (-(1-rho)*L)
  have herr:Tendsto err atTop (𝓝 0):=by
    have h:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (n+t:ℕ) (1-rho) (by linarith)).const_mul (2*M*(1+rho)^n)
    simpa only [𝔧,mul_zero,mul_assoc,err] using h
  have hlog:Tendsto (fun X:ℕ=>𝒜 (X:ℝ)) atTop atTop :=
    𝒸.comp tendsto_natCast_atTop_atTop
  refine ⟨fun X=>err (𝒜 X)+E (𝒜 X),?_,?_⟩
  · simpa only [𝒷,add_zero] using (herr.comp hlog).add (hE.comp hlog)
  filter_upwards [hlog.eventually S6,eventually_ge_atTop 2,
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with X Wt hX hL
  intro b hb D hD hDL
  have hb':∀ i,((b i:ℤ)).natAbs≤D:=by simpa only [𝔄] using hD
  have hden:=Wt (fun i=>(b i:ℤ)) hb D hb' hDL
  rw [vI hX cD b] at hden
  have hcomp:‖(𝒜 X:ℂ)^t*(average X (fun m=>aO X F m b):ℂ)-
      (𝒜 X:ℂ)^t*(kT X F rho b:ℂ)‖ ≤ err (𝒜 X):=by
    rw [← mul_sub,← 𝔵,norm_mul,norm_pow,𝓃, 𝓃,𝒭,𝒭,abs_of_nonneg (by linarith:0≤𝒜 X)]
    have hh:=mul_le_mul_of_nonneg_left
      (vE hX hL i7 cD hM hbound b)
      (pow_nonneg (by linarith:0≤𝒜 X) t)
    convert hh using 1
    all_goals first | rfl | (simp only [err,pow_add]; ring)
  apply le_trans ?_ (add_le_add hcomp hden)
  simpa only [dist_eq_norm] using (dist_triangle
    ((𝒜 X:ℂ)^t*(average X (fun m=>aO X F m b):ℂ))
    ((𝒜 X:ℂ)^t*(kT X F rho b:ℂ)) _)
theorem zV (k6:dQ) {n:ℕ}
    (F:(Fin n → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (jZ:rho<1/2) (cD:eo F rho)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)))
    (M:ℝ) (hM:0≤M) (hbound:∀ v,(∀ i,0≤v i) → |F v|≤M)
    (B:Finset (Finset (Fin n))) (hB:∀ S∈B,S.Nonempty)
    (t β:ℕ) (hβ:0<β) (ht:(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ))
    (H:ℕ → ℕ) {D₀ B₀:ℝ} (hD₀:0<D₀)
    (hH:∀ᶠ X:ℕ in atTop,(H X:ℝ)≤D₀*(𝒜 (X:ℝ))^B₀) :
    ∃ E:ℕ → ℝ,Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ X:ℕ in atTop,∀ b:Fin n → ℕ,
      dM (fun i=>(b i:ℤ))=B → ∀ a:ℕ,a≤H X →
      (∀ i,b i≠a) → ∀ D:ℕ,(∀ i,b i≤D) → a≤D →
      2*D≤gX β (𝒜 X) →
      ‖(𝒜 X:ℂ)^t*(average X (fun m=>aO X F m b*theta (m+a)):ℂ) -
        (g9 (insert (a:ℤ) (𝒝.image fun i=>(b i:ℤ))):ℂ)*
          dD (bU (aR (Fin n))
            (fun v=>(F v.ofLp:ℂ)) hF hFs) B‖ ≤ E X:=by
  obtain ⟨E,hE,S6⟩:=rW
    (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)) hF hFs B hB t β hβ ht
  let err:ℕ → ℝ:=fun X=>M*(kV (2^n) X (H X) (jf rho X)/X)*
    (𝒜 (X:ℝ))^t
  have herr:Tendsto err atTop (𝓝 0):=by
    have h:=(IL k6 (2^n) H i7 jZ hD₀ hH t).const_mul M
    simpa only [mul_zero,mul_assoc,err] using h
  have hlog:Tendsto (fun X:ℕ=>𝒜 (X:ℝ)) atTop atTop :=
    𝒸.comp tendsto_natCast_atTop_atTop
  refine ⟨fun X=>err X+E (𝒜 X),?_,?_⟩
  · simpa only [𝒷,add_zero] using herr.add (hE.comp hlog)
  filter_upwards [hlog.eventually S6,eventually_ge_atTop 2] with X Wt hX
  intro b hb a haH ha D hD UO hDL
  have hb':∀ i,((b i:ℤ)).natAbs≤D:=by simpa only [𝔄] using hD
  have ha':∀ i,(b i:ℤ)≠(a:ℤ):=fun i he=>ha i (by exact_mod_cast he)
  have hden:=Wt (fun i=>(b i:ℤ)) hb a ha' D hb'
    (by simpa only [𝔄] using UO) hDL
  rw [wT hX cD b a] at hden
  have hXR:(0:ℝ)<X:=by exact_mod_cast (by omega:0<X)
  have hY:⌊𝒤 (rho*𝒜 (X:ℝ))⌋₊ = jf rho X:=by
    unfold jf
    rw [𝓾 hXR,mul_comm rho]
  have he:=LY hX haH (by linarith:rho≤1) cD hM hbound b
  rw [hY] at he
  have he':|average X (fun m=>aO X F m b*theta (m+a))-
      lU X F rho b a| ≤
      M/X*kV (2^n) X (H X) (jf rho X):=by
    simpa only [kV,𝕶] using he
  have hcomp:‖(𝒜 X:ℂ)^t*(average X (fun m=>aO X F m b*theta (m+a)):ℂ)-
      (𝒜 X:ℂ)^t*(lU X F rho b a:ℂ)‖ ≤ err X:=by
    rw [← mul_sub,← 𝔵,norm_mul,norm_pow,𝓃, 𝓃,𝒭,𝒭,
      abs_of_nonneg (b9 hX).le]
    have hh:=mul_le_mul_of_nonneg_left he' (pow_nonneg (b9 hX).le t)
    convert hh using 1
    all_goals first | rfl | (simp only [err]; ring)
  apply le_trans ?_ (add_le_add hcomp hden)
  simpa only [dist_eq_norm] using (dist_triangle
    ((𝒜 X:ℂ)^t*(average X (fun m=>aO X F m b*theta (m+a)):ℂ))
    ((𝒜 X:ℂ)^t*(lU X F rho b a:ℂ)) _)
open Topology
open scoped Convolution ContDiff Pointwise
noncomputable def pH {ι:Type*} [Fintype ι] (T:ℝ):Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i,-T≤x i ∧ x i≤0}
theorem oO {ι:Type*} [Fintype ι] (T:ℝ) :
    IsCompact (pH (ι:=ι) T):=by
  have h:=(isCompact_univ_pi (fun _:ι=>isCompact_Icc (a := -T) (b:=(0:ℝ)))).image
    (PiLp.homeomorph 2 (fun _:ι=>ℝ)).symm.continuous
  convert h using 1
  ext x
  constructor
  · intro hx
    refine ⟨x.ofLp,?_,?_⟩
    · simpa only [pH,𝕊,ĵ,𝔐,true_imp_iff,ĳ] using hx
    · rfl
  · rintro ⟨y,hy,rfl⟩
    change ∀ i,-T≤y i ∧ y i≤0
    simpa only [ĵ,𝔐,true_imp_iff,ĳ] using hy
noncomputable def jW {ι:Type*} [Fintype ι] (T:ℝ):EuclideanSpace ℝ ι → ℝ :=
  (pH T).indicator (fun _=>1)
theorem BK {ι:Type*} [Fintype ι] (T:ℝ) :
    HasCompactSupport (jW (ι:=ι) T):=by
  apply (oO T).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (oO T).isClosed
  exact Set.support_indicator_subset
theorem mC {ι:Type*} [Fintype ι] (T:ℝ) :
    Integrable (jW (ι:=ι) T):=by
  apply (integrable_indicator_iff (oO T).measurableSet).mpr
  exact continuous_const.continuousOn.integrableOn_compact (oO T)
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
noncomputable def jU {ι:Type*} [Fintype ι]
    (T:ℝ) (f:EuclideanSpace ℝ ι → ℝ):EuclideanSpace ℝ ι → ℝ :=
  jW T ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] f
theorem Gw {ι:Type*} [Fintype ι]
    (T:ℝ) (f:EuclideanSpace ℝ ι → ℝ) (hf:HasCompactSupport f) :
    HasCompactSupport (jU T f) :=
  HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ) (BK T) hf
theorem Jk {ι:Type*} [Fintype ι]
    (T:ℝ) (f:EuclideanSpace ℝ ι → ℝ) (hf:HasCompactSupport f)
    (hfs:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (jU T f) :=
  hf.contDiff_convolution_right _ (mC T).locallyIntegrable hfs
noncomputable def Fd {ι:Type*} [Fintype ι]
    (f:EuclideanSpace ℝ ι → ℝ) (v:EuclideanSpace ℝ ι):ℝ :=
  ∫ y in {y | ∀ i,v i≤y i},f y
theorem Ln {ι:Type*} [Fintype ι]
    (T:ℝ) (f:EuclideanSpace ℝ ι → ℝ)
    (hf:∀ y,f y≠0 → ∀ i,y i≤T)
    (v:EuclideanSpace ℝ ι) (hv:∀ i,0≤v i) :
    jU T f v = Fd f v:=by
  have hs:MeasurableSet {y:EuclideanSpace ℝ ι | ∀ i,v i≤y i}:=by
    rw [č]
    exact (isClosed_iInter fun i=>isClosed_le (continuous_const (y:=v i)) (PiLp.continuous_apply 2 (fun _:ι=>ℝ) i)).measurableSet
  unfold jU Fd
  rw [convolution_def]
  change (∫ t,jW T t * f (v-t)) = _
  rw [← integral_sub_left_eq_self (fun t=>jW T t * f (v-t)) volume v]
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [sub_sub_cancel]
  by_cases hfy:f y=0
  · simp [ī,hfy]
  · by_cases hy:∀ i,v i≤y i
    · rw [𝓔 (s:={y:EuclideanSpace ℝ ι | ∀ i,v i≤y i}) hy]
      have Py:v-y∈pH T:=by
        intro i
        change -T≤v i-y i ∧ v i-y i≤0
        constructor <;> linarith [hf y hfy i,hv i,hy i]
      simp [jW,𝓔 Py]
    · rw [𝓌 (s:={y:EuclideanSpace ℝ ι | ∀ i,v i≤y i}) hy]
      have Py:v-y∉pH T:=by
        intro h
        apply hy
        intro i
        have:=(h i).2
        change v i-y i≤0 at this
        linarith
      simp [jW,𝓌 Py]
section RG
variable {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
noncomputable def d7 (ms:List V) (F:V → ℂ):V → ℂ :=
  ms.foldr (fun m H v => -fderiv ℝ H v m) F
theorem nJ (ms:List V) (F:V → ℂ)
    (hF:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (d7 ms F):=by
  induction ms with
  | nil=>exact hF
  | cons m ms ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const |>.neg
theorem qV (ms:List V) (F:V → ℂ)
    (hF:HasCompactSupport F):HasCompactSupport (d7 ms F):=by
  induction ms with
  | nil=>exact hF
  | cons m ms ih=>exact (ih.fderiv_apply ℝ m).neg
theorem rH (ms:List V) (F:W → ℂ)
    (hF:ContDiff ℝ ∞ F) (A:V →L[ℝ] W) (c:W) :
    d7 ms (fun v=>F (c+A v)) =
      fun v=>d7 (ms.map A) F (c+A v):=by
  induction ms with
  | nil=>rfl
  | cons m ms ih =>
    have hd:=nJ (ms.map A) F hF
    have hA (v:V):HasFDerivAt (fun v=>c+A v) A v:=by
      simpa using (A.hasFDerivAt (x:=v)).const_add c
    ext v
    change -fderiv ℝ (d7 ms (fun v=>F (c+A v))) v m = _
    rw [ih]
    have he:=((hd.differentiable (by simp) (c+A v)).hasFDerivAt.comp v (hA v)).fderiv
    simp only [𝒷] at he
    rw [he]
    rfl
theorem Ds (ms:List V) (F:V → ℂ) :
    tsupport (d7 ms F) ⊆ tsupport F:=by
  induction ms with
  | nil=>exact Set.Subset.rfl
  | cons m ms ih =>
    change tsupport (fun v => - fderiv ℝ (d7 ms F) v m) ⊆ _
    change tsupport (-(fun v=>fderiv ℝ (d7 ms F) v m)) ⊆ _
    rw [tsupport_neg]
    exact (tsupport_fderiv_apply_subset ℝ m).trans ih
end RG
noncomputable def pI (n:ℕ):(Fin n → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  let A:(Fin n → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) :=
    { toFun:=fun x=>Fin.cons 0 x
      map_add':=by intros; ext i; cases i using Fin.cases <;> simp
      map_smul':=by intros; ext i; cases i using Fin.cases <;> simp }
  A.toContinuousLinearMap
@[simp] theorem UZ (n:ℕ) (x:Fin n → ℝ) :
    pI n x = Fin.cons 0 x:=rfl
noncomputable def jX (n:ℕ):List (Fin n → ℝ) :=
  (Ĩ n).map (fun i=>Pi.single i 1)
theorem QD (n:ℕ) (i:Fin n) :
    pI n (Pi.single i 1) = Pi.single i.succ 1:=by
  ext j
  cases j using Fin.cases with
  | zero=>simp
  | succ j=>simp [Pi.single_apply,Fin.succ_inj]
theorem Rd (n:ℕ) :
    jX (n+1) = Pi.single 0 1 :: (jX n).map (pI n):=by
  simp only [jX,List.finRange_succ,ħ,𝖐]
  congr 1
  apply List.map_congr_left
  intro i _
  exact (QD n i).symm
theorem Dt {n:ℕ} (a:ℝ) (x:Fin n → ℝ) :
    Fin.cons a x = Pi.single 0 a + pI n x:=by
  ext i
  cases i using Fin.cases <;> simp
theorem Lq (n:ℕ) (a:ℝ) :
    IsClosedEmbedding (fun x:Fin n → ℝ=>(Fin.cons a x:Fin (n+1) → ℝ)):=by
  have h:𝒢 (pI n):=by
    intro x y hxy
    ext i
    have:=congrFun hxy i.succ
    simpa using this
  have he:=LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr h)
  have hc:=(Homeomorph.addLeft (Pi.single 0 a:Fin (n+1) → ℝ)).isClosedEmbedding.comp he
  convert hc using 1
  funext x
  exact Dt a x
theorem D6 (n:ℕ) (y:Fin n → ℝ) :
    IsClosedEmbedding (fun a:ℝ=>(Fin.cons a y:Fin (n+1) → ℝ)):=by
  have he:IsClosedEmbedding (fun a:ℝ=>a • (Pi.single 0 1:Fin (n+1) → ℝ)) :=
    isClosedEmbedding_smul_left (by intro h; have:=congrFun h 0; simp at this)
  have hc:=(Homeomorph.addRight (Fin.cons 0 y:Fin (n+1) → ℝ)).isClosedEmbedding.comp he
  convert hc using 1
  ext a i
  cases i using Fin.cases <;> simp
noncomputable def iE {n:ℕ} (v:Fin n → ℝ):Measure (Fin n → ℝ) :=
  Measure.pi (fun i=>volume.restrict (Ioi (v i)))
instance {n:ℕ} (v:Fin n → ℝ):SigmaFinite (iE v):=by
  unfold iE
  infer_instance
instance {n:ℕ} (v:Fin n → ℝ):IsFiniteMeasureOnCompacts (iE v):=by
  unfold iE
  infer_instance
theorem Pz {n:ℕ} (v:Fin (n+1) → ℝ)
    (f:(Fin (n+1) → ℝ) → ℂ) (hf:Integrable f (iE v)) :
    (∫ x,f x ∂iE v) =
      ∫ y,(∫ a in Ioi (v 0),f (Fin.cons a y)) ∂iE (fun i=>v i.succ):=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0
  have hm:=measurePreserving_piFinSuccAbove
    (fun i:Fin (n+1)=>volume.restrict (Ioi (v i))) 0
  have he:∀ p:ℝ × (Fin n → ℝ),e.symm p = Fin.cons p.1 p.2:=by
    intro p
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  dsimp only [e] at he
  have hprod:Integrable (fun p:ℝ × (Fin n → ℝ)=>f (Fin.cons p.1 p.2))
      ((volume.restrict (Ioi (v 0))).prod (iE (fun i=>v i.succ))):=by
    have hh:=(hm.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
    simpa only [Fin.zero_succAbove,he,𝒷,iE] using hh
  calc
    _ = ∫ p:ℝ × (Fin n → ℝ),f (Fin.cons p.1 p.2)
        ∂((volume.restrict (Ioi (v 0))).prod (iE (fun i=>v i.succ))):=by
      have hh:=hm.symm.integral_comp' f
      simpa only [Fin.zero_succAbove,he,iE] using hh.symm
    _ = _:=integral_prod_symm _ hprod
theorem Dv {n:ℕ} (a:ℝ) (y:Fin n → ℝ) :
    Fin.cons a y = a • (Pi.single 0 1:Fin (n+1) → ℝ) + Fin.cons 0 y:=by
  ext i
  cases i using Fin.cases <;> simp
theorem QE {n:ℕ} (y:Fin n → ℝ) (a:ℝ) :
    HasDerivAt (fun a=>(Fin.cons a y:Fin (n+1) → ℝ)) (Pi.single 0 1) a:=by
  have he:(fun a:ℝ=>(Fin.cons a y:Fin (n+1) → ℝ)) =
      fun a=>a • (Pi.single 0 1:Fin (n+1) → ℝ) + Fin.cons 0 y :=
    funext (fun a=>Dv a y)
  rw [he]
  simpa using ((hasDerivAt_id a).smul_const (Pi.single 0 1:Fin (n+1) → ℝ)).add_const
    (Fin.cons 0 y)
theorem PN {n:ℕ} (y:Fin n → ℝ) :
    ContDiff ℝ ∞ (fun a=>(Fin.cons a y:Fin (n+1) → ℝ)):=by
  have he:(fun a:ℝ=>(Fin.cons a y:Fin (n+1) → ℝ)) =
      fun a=>a • (Pi.single 0 1:Fin (n+1) → ℝ) + Fin.cons 0 y :=
    funext (fun a=>Dv a y)
  rw [he]
  fun_prop
theorem PW {n:ℕ} (a:ℝ) :
    ContDiff ℝ ∞ (fun y:Fin n → ℝ=>(Fin.cons a y:Fin (n+1) → ℝ)):=by
  simp_rw [Dt]
  fun_prop
theorem Gz (n:ℕ) (F:(Fin n → ℝ) → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (v:Fin n → ℝ) :
    (∫ x,d7 (jX n) F x ∂iE v) = F v:=by
  induction n with
  | zero =>
    simp only [jX,List.finRange_zero,List.map_nil,d7,List.foldr_nil]
    unfold iE
    rw [Measure.pi_of_empty (x:=v)]
    exact integral_dirac F v
  | succ n ih =>
    rw [Rd]
    let ms:=(jX n).map (pI n)
    let H:=d7 ms F
    have Yd:HasCompactSupport H:=qV ms F hF
    have hHs:ContDiff ℝ ∞ H:=nJ ms F hFs
    have Tz:Integrable (d7 (Pi.single 0 1 :: ms) F) (iE v) :=
      (nJ _ F hFs).continuous.integrable_of_hasCompactSupport
        (qV _ F hF)
    rw [Pz v _ Tz]
    have hinner (y:Fin n → ℝ) :
        (∫ a in Ioi (v 0),d7 (Pi.single 0 1 :: ms) F (Fin.cons a y)) =
          H (Fin.cons (v 0) y):=by
      have hc:HasCompactSupport (fun a:ℝ=>H (Fin.cons a y)) :=
        Yd.comp_isClosedEmbedding (D6 n y)
      have hs:ContDiff ℝ ∞ (fun a:ℝ=>H (Fin.cons a y)) :=
        hHs.comp (PN y)
      have hd (a:ℝ):deriv (fun a:ℝ=>H (Fin.cons a y)) a =
          fderiv ℝ H (Fin.cons a y) (Pi.single 0 1):=by
        exact ((hHs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a
          (QE y a)).deriv
      have he:(fun a:ℝ=>d7 (Pi.single 0 1 :: ms) F (Fin.cons a y)) =
          fun a => -deriv (fun a:ℝ=>H (Fin.cons a y)) a:=by
        funext a
        rw [hd]
        rfl
      rw [he,integral_neg,HasCompactSupport.integral_Ioi_deriv_eq (hs.of_le (by simp)) hc,neg_neg]
    simp_rw [hinner]
    let G:(Fin n → ℝ) → ℂ:=fun y=>F (Fin.cons (v 0) y)
    have Yf:HasCompactSupport G:=hF.comp_isClosedEmbedding (Lq n (v 0))
    have Yh:ContDiff ℝ ∞ G:=hFs.comp (PW (v 0))
    have hg:(fun y:Fin n → ℝ=>H (Fin.cons (v 0) y)) = d7 (jX n) G:=by
      have he:=rH (jX n) F hFs (pI n)
        (Pi.single 0 (v 0))
      simpa only [← Dt] using he.symm
    rw [hg,ih G Yf Yh (fun i=>v i.succ)]
    dsimp only [G]
    congr 1
    ext i
    cases i using Fin.cases <;> rfl
noncomputable def fD {ι:Type*} [Fintype ι]
    (T:ℝ) (F:EuclideanSpace ℝ ι → ℂ):EuclideanSpace ℝ ι → ℂ :=
  jW T ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] F
theorem yT {ι:Type*} [Fintype ι]
    (T:ℝ) (F:EuclideanSpace ℝ ι → ℂ) (hF:HasCompactSupport F) :
    HasCompactSupport (fD T F) :=
  HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ) (BK T) hF
theorem zW {ι:Type*} [Fintype ι]
    (T:ℝ) (F:EuclideanSpace ℝ ι → ℂ) (hF:HasCompactSupport F)
    (hFs:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (fD T F) :=
  hF.contDiff_convolution_right _ (mC T).locallyIntegrable hFs
theorem Ci {ι:Type*} [Fintype ι]
    (T:ℝ) (F:EuclideanSpace ℝ ι → ℂ)
    (hF:∀ y,F y≠0 → ∀ i,y i≤T)
    (v:EuclideanSpace ℝ ι) (hv:∀ i,0≤v i) :
    fD T F v = ∫ y in {y | ∀ i,v i≤y i},F y:=by
  have hs:MeasurableSet {y:EuclideanSpace ℝ ι | ∀ i,v i≤y i}:=by
    rw [č]
    exact (isClosed_iInter fun i=>isClosed_le (continuous_const (y:=v i))
      (PiLp.continuous_apply 2 (fun _:ι=>ℝ) i)).measurableSet
  unfold fD
  rw [convolution_def]
  change (∫ t,jW T t • F (v-t)) = _
  rw [← integral_sub_left_eq_self (fun t=>jW T t • F (v-t)) volume v]
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [sub_sub_cancel]
  by_cases hFy:F y=0
  · simp [ī,hFy]
  · by_cases hy:∀ i,v i≤y i
    · rw [𝓔 (s:={y:EuclideanSpace ℝ ι | ∀ i,v i≤y i}) hy]
      have Py:v-y∈pH T:=by
        intro i
        change -T≤v i-y i ∧ v i-y i≤0
        constructor <;> linarith [hF y hFy i,hv i,hy i]
      simp [jW,𝓔 Py]
    · rw [𝓌 (s:={y:EuclideanSpace ℝ ι | ∀ i,v i≤y i}) hy]
      have Py:v-y∉pH T:=by
        intro h
        apply hy
        intro i
        have:=(h i).2
        change v i-y i≤0 at this
        linarith
      simp [jW,𝓌 Py]
theorem GO {ι:Type*} [Fintype ι]
    (T:ℝ) (ms:List (EuclideanSpace ℝ ι)) (F:EuclideanSpace ℝ ι → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) :
    dL ms (fD T F) =
      fD T (dL ms F):=by
  induction ms with
  | nil=>rfl
  | cons m ms ih =>
    ext v
    change -fderiv ℝ (dL ms (fD T F)) v m = _
    rw [ih]
    have hc:=k3 ms F hF
    have hs:=lB ms F hFs
    unfold fD
    rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (mC T).locallyIntegrable (hs.of_le (by simp)) v).fderiv]
    rw [convolution_precompR_apply _ (mC T).locallyIntegrable
      (hc.fderiv ℝ) (hs.continuous_fderiv (by simp))]
    simp only [convolution_def,ContinuousLinearMap.lsmul_apply,
      dL,List.foldr_cons,smul_neg,integral_neg]
noncomputable def iG (n:ℕ):List (EuclideanSpace ℝ (Fin n)) :=
  (jX n).map (EuclideanSpace.equiv (Fin n) ℝ).symm
theorem yW (n:ℕ) (F:EuclideanSpace ℝ (Fin n) → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (v:EuclideanSpace ℝ (Fin n)) :
    (∫ x in {x | ∀ i,v i≤x i},dL (iG n) F x) = F v:=by
  let e:=(EuclideanSpace.equiv (Fin n) ℝ).symm
  have hc:HasCompactSupport (fun x=>F (e x)) :=
    hF.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding
  have hs:ContDiff ℝ ∞ (fun x=>F (e x)):=hFs.comp e.contDiff
  have Wv:=Gz n (fun x=>F (e x)) hc hs v.ofLp
  have ha:=rH (jX n) F hFs e.toContinuousLinearMap 0
  simp only [zero_add] at ha
  have htail:iE v.ofLp = volume.restrict (Ici v.ofLp):=by
    unfold iE
    rw [← Measure.restrict_pi_pi]
    exact Measure.restrict_congr_set (Measure.univ_pi_Ioi_ae_eq_Ici (μ:=fun _=>volume))
  change d7 (jX n) (fun x=>F (e x)) =
    fun x=>dL (iG n) F (e x) at ha
  rw [htail,ha] at Wv
  have he:=(PiLp.volume_preserving_toLp (Fin n)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (dL (iG n) F) {x | ∀ i,v i≤x i}
  convert he.symm.trans Wv using 1
  exact congrArg F (by simp [e])
@[simp] theorem zX (n:ℕ) (u:EuclideanSpace ℝ (Fin n)) :
    ((iG n).map
      (fun m=>cO (aR (Fin n)) m u)).prod =
      ∏ i,cV (u i):=by
  simp only [iG,jX,𝖐]
  change ((Ĩ n).map (fun i =>
    cO (aR (Fin n)) (EuclideanSpace.single i (1:ℝ)) u)).prod = _
  rw [← Fin.prod_univ_def]
  apply 𝓄 rfl
  intro i _
  convert Gv i u using 1
  congr 2
  exact Subsingleton.elim _ _
theorem yZ (n:ℕ) (F:EuclideanSpace ℝ (Fin n) → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) :
    dL (e9 (Fin n)) F =
      dL (iG n) F:=by
  ext v
  rw [← oH (aR (Fin n))
    (e9 (Fin n)) F hF hFs v,
    ← oH (aR (Fin n))
    (iG n) F hF hFs v]
  apply integral_congr_ae
  filter_upwards [] with u
  change bU _ F hF hFs u *
    ((e9 (Fin n)).map (fun m=>cO _ m u)).prod * _ =
    bU _ F hF hFs u *
    ((iG n).map (fun m=>cO _ m u)).prod * _
  rw [lD,zX]
theorem tZ (n:ℕ) (T:ℝ)
    (F:EuclideanSpace ℝ (Fin n) → ℂ) (hF:HasCompactSupport F)
    (hFs:ContDiff ℝ ∞ F) (hT:∀ y∈tsupport F,∀ i,y i≤T)
    (v:EuclideanSpace ℝ (Fin n)) (hv:∀ i,0≤v i) :
    dL (e9 (Fin n)) (fD T F) v =
      F v:=by
  rw [yZ n _ (yT T F hF)
    (zW T F hF hFs),GO T _ F hF hFs]
  rw [Ci T _ _ v hv]
  · exact yW n F hF hFs v
  · intro y hy i
    exact hT y (Ds (iG n) F
      (subset_tsupport _ hy)) i
theorem zY {ι:Type*} [Fintype ι]
    (T:ℝ) (f:EuclideanSpace ℝ ι → ℝ) :
    fD T (fun y=>(f y:ℂ)) =
      fun v=>(jU T f v:ℂ):=by
  ext v
  simp only [fD,jU,convolution_def,
    ContinuousLinearMap.lsmul_apply,ContinuousLinearMap.mul_apply', 𝕂,← 𝒾,integral_complex_ofReal]
noncomputable def aE {n:ℕ} (tau:ℝ) (f:(Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → ℝ :=
  fun v=>jU tau (fun y=>f y.ofLp) (WithLp.toLp 2 v)
theorem f7 {n:ℕ} (tau:ℝ) (f:(Fin n → ℝ) → ℝ)
    (hf:HasCompactSupport f):HasCompactSupport (aE tau f):=by
  have hfc:HasCompactSupport (fun y:EuclideanSpace ℝ (Fin n)=>f y.ofLp) :=
    hf.comp_isClosedEmbedding (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isClosedEmbedding
  exact (Gw tau _ hfc).comp_isClosedEmbedding
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.isClosedEmbedding
theorem gN {n:ℕ} (tau:ℝ) (f:(Fin n → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (aE tau f):=by
  have hfc:HasCompactSupport (fun y:EuclideanSpace ℝ (Fin n)=>f y.ofLp) :=
    hf.comp_isClosedEmbedding (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isClosedEmbedding
  have hF:ContDiff ℝ ∞ (fun y:EuclideanSpace ℝ (Fin n)=>f y.ofLp) :=
    hfs.comp (EuclideanSpace.equiv (Fin n) ℝ).contDiff
  exact (Jk tau _ hfc hF).comp
    (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff
theorem wJ {n:ℕ} {tau:ℝ} {f:(Fin n → ℝ) → ℝ}
    (hf:tsupport f ⊆ aP n tau) (y:Fin n → ℝ) (hy:y∈tsupport f)
    (i:Fin n):y i≤tau:=by
  have hh:=hf hy
  exact (𝔫 (fun j _=>(hh.1 j).le) (𝒥 i)).trans hh.2.le
theorem fF {n:ℕ} (tau:ℝ) (f:(Fin n → ℝ) → ℝ)
    (hf:tsupport f ⊆ aP n tau) (v:Fin n → ℝ) (hv:∀ i,0≤v i) :
    aE tau f v = ∫ y in Ici v,f y:=by
  unfold aE
  rw [Ln tau _ _ _ hv]
  · unfold Fd
    have hm:=(PiLp.volume_preserving_ofLp (Fin n)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding f (Ici v)
    exact hm
  · intro y hy i
    exact wJ hf y.ofLp (subset_tsupport f hy) i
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
theorem jA {n:ℕ} (tau:ℝ) (f:(Fin n → ℝ) → ℝ)
    (hf:tsupport f ⊆ aP n tau):eo (aE tau f) tau:=by
  intro v hv hsum
  rw [fF tau f hf v hv]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  by_contra hne
  have hh:=hf (subset_tsupport f hne)
  have he:tau≤qB y :=
    hsum.le.trans (𝒨 (fun i _=>hy i))
  exact (not_lt_of_ge he) hh.2
theorem m7 {n:ℕ} (tau:ℝ) (f:(Fin n → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f)
    (hsupp:tsupport f ⊆ aP n tau)
    (v:EuclideanSpace ℝ (Fin n)) (hv:∀ i,0≤v i) :
    dL (e9 (Fin n))
      (fun y:EuclideanSpace ℝ (Fin n)=>(aE tau f y.ofLp:ℂ)) v =
      (f v.ofLp:ℂ):=by
  have hfc:HasCompactSupport (fun y:EuclideanSpace ℝ (Fin n)=>(f y.ofLp:ℂ)) :=
    (hf.comp_isClosedEmbedding (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isClosedEmbedding).comp_left
      𝒹
  have hF:ContDiff ℝ ∞ (fun y:EuclideanSpace ℝ (Fin n)=>(f y.ofLp:ℂ)) :=
    𝔆.contDiff.comp (hfs.comp (EuclideanSpace.equiv (Fin n) ℝ).contDiff)
  have hT:∀ y∈tsupport (fun y:EuclideanSpace ℝ (Fin n)=>(f y.ofLp:ℂ)),
      ∀ i,y i≤tau:=by
    intro y hy i
    have hsub:=tsupport_comp_subset (g:=(Complex.ofReal:ℝ → ℂ)) 𝒹
      (fun y:EuclideanSpace ℝ (Fin n)=>f y.ofLp)
    have hp:=tsupport_comp_subset_preimage f (EuclideanSpace.equiv (Fin n) ℝ).continuous
    exact wJ hsupp y.ofLp (hp (hsub hy)) i
  have hh:=tZ n tau _ hfc hF hT v hv
  rw [zY] at hh
  convert hh using 1
  congr 2
noncomputable def kR (n m:ℕ) :
    ((Fin n → ℝ) × (Fin m → ℝ)) ≃ᵐ (Fin (n+m) → ℝ) :=
  (Fin.appendHomeomorph n m).toMeasurableEquiv
@[simp] theorem sw (n m:ℕ) (p:(Fin n → ℝ) × (Fin m → ℝ)) :
    kR n m p = Fin.append p.1 p.2:=rfl
theorem mK (n m:ℕ) :
    MeasurePreserving (kR n m):=by
  let e:=(MeasurableEquiv.sumPiEquivProdPi (fun _:Fin n ⊕ Fin m=>ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _:Fin (n+m)=>ℝ) finSumFinEquiv)
  have he:kR n m=e:=by
    ext p i
    change Fin.append p.1 p.2 i = e p i
    cases i using Fin.addCases with
    | left i=>simp [e,MeasurableEquiv.coe_piCongrLeft,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm,Equiv.piCongrLeft]
    | right i=>simp [e,MeasurableEquiv.coe_piCongrLeft,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm,Equiv.piCongrLeft]
  rw [he]
  exact (volume_measurePreserving_piCongrLeft (fun _:Fin (n+m)=>ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _:Fin n ⊕ Fin m=>ℝ))
noncomputable def aY {n m:ℕ} (f:(Fin n → ℝ) → ℝ)
    (g:(Fin m → ℝ) → ℝ) (v:Fin (n+m) → ℝ):ℝ :=
  f (fun i=>v (i.castAdd m)) * g (fun i=>v (i.natAdd n))
@[simp] theorem jN {n m:ℕ} (f:(Fin n → ℝ) → ℝ)
    (g:(Fin m → ℝ) → ℝ) (v:Fin n → ℝ) (w:Fin m → ℝ) :
    aY f g (Fin.append v w)=f v*g w:=by
  simp [aY]
theorem bF {n m:ℕ} (f:(Fin n → ℝ) → ℝ)
    (g:(Fin m → ℝ) → ℝ) (hf:HasCompactSupport f) (hg:HasCompactSupport g) :
    HasCompactSupport (aY f g):=by
  have hk:IsCompact ((tsupport f) ×ˢ (tsupport g)):=hf.isCompact.prod hg.isCompact
  have hh:HasCompactSupport (fun p:(Fin n → ℝ) × (Fin m → ℝ)=>f p.1*g p.2):=by
    apply hk.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hk.isClosed
    intro p hp
    have hm:=mul_ne_zero_iff.mp hp
    exact ⟨subset_tsupport f hm.1,subset_tsupport g hm.2⟩
  exact hh.comp_isClosedEmbedding (Fin.appendHomeomorph n m).symm.isClosedEmbedding
theorem bZ {n m:ℕ} (f:(Fin n → ℝ) → ℝ)
    (g:(Fin m → ℝ) → ℝ) (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (aY f g):=by
  unfold aY
  exact (hf.comp (contDiff_pi.mpr (fun i=>contDiff_apply ℝ ℝ (i.castAdd m)))).mul
    (hg.comp (contDiff_pi.mpr (fun i=>contDiff_apply ℝ ℝ (i.natAdd n))))
theorem d9 {n m:ℕ} {a b:ℝ}
    (f:(Fin n → ℝ) → ℝ) (g:(Fin m → ℝ) → ℝ)
    (hf:tsupport f ⊆ aP n a) (hg:tsupport g ⊆ aP m b) :
    tsupport (aY f g) ⊆ aP (n+m) (a+b):=by
  intro v hv
  have hleft:(fun i:Fin n=>v (i.castAdd m)) ∈ tsupport f:=by
    exact tsupport_comp_subset_preimage (f:=fun x:Fin (n+m) → ℝ =>
      fun i:Fin n=>x (i.castAdd m)) f
      (continuous_pi (fun i=>continuous_apply _)) (tsupport_mul_subset_left hv)
  have hright:(fun i:Fin m=>v (i.natAdd n)) ∈ tsupport g:=by
    exact tsupport_comp_subset_preimage (f:=fun x:Fin (n+m) → ℝ =>
      fun i:Fin m=>x (i.natAdd n)) g
      (continuous_pi (fun i=>continuous_apply _)) (tsupport_mul_subset_right hv)
  refine ⟨?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i=>exact (hf hleft).1 i
    | right i=>exact (hg hright).1 i
  · change (∑ i,v i)<a+b
    rw [Fin.sum_univ_add]
    exact add_lt_add (hf hleft).2 (hg hright).2
theorem Rg {n m:ℕ} (f:(Fin n → ℝ) → ℝ)
    (g:(Fin m → ℝ) → ℝ) (v:Fin n → ℝ) (w:Fin m → ℝ) :
    (∫ y in Ici (Fin.append v w),aY f g y) =
      (∫ y in Ici v,f y)*(∫ y in Ici w,g y):=by
  have hd:(kR n m) ⁻¹' Ici (Fin.append v w) = (Ici v) ×ˢ (Ici w):=by
    ext p
    change (∀ i,Fin.append v w i≤Fin.append p.1 p.2 i) ↔ _
    constructor
    · intro h
      exact ⟨fun i=>by simpa using h (i.castAdd m),fun i=>by simpa using h (i.natAdd n)⟩
    · rintro ⟨h1,h2⟩ i
      cases i using Fin.addCases with
      | left i=>simpa using h1 i
      | right i=>simpa using h2 i
  have hm:=(mK n m).setIntegral_preimage_emb
    (kR n m).measurableEmbedding (aY f g) (Ici (Fin.append v w))
  rw [hd] at hm
  rw [← hm]
  simp only [sw,jN]
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  exact integral_prod_mul f g
theorem pJ {n m:ℕ} {a b:ℝ}
    (f:(Fin n → ℝ) → ℝ) (g:(Fin m → ℝ) → ℝ)
    (hf:tsupport f ⊆ aP n a) (hg:tsupport g ⊆ aP m b)
    (v:Fin n → ℝ) (w:Fin m → ℝ) (hv:∀ i,0≤v i) (hw:∀ i,0≤w i) :
    aE (a+b) (aY f g) (Fin.append v w) =
      aE a f v*aE b g w:=by
  rw [fF (a+b) _ (d9 f g hf hg),
    fF a f hf _ hv,fF b g hg _ hw,Rg]
  intro i
  cases i using Fin.addCases with
  | left i=>simpa using hv i
  | right i=>simpa using hw i
@[simp] theorem Ov (X:ℕ) {n m:ℕ}
    (d:Fin n → ℕ) (e:Fin m → ℕ) :
    e6 X (Fin.append d e)=Fin.append (e6 X d) (e6 X e):=by
  ext i
  cases i using Fin.addCases <;> simp [e6]
@[simp] theorem Kp (X:ℕ) {n m:ℕ}
    (F:(Fin n → ℝ) → ℝ) (G:(Fin m → ℝ) → ℝ) (d:Fin n → ℕ) (e:Fin m → ℕ) :
    aV X (aY F G) (Fin.append d e)=
      aV X F d*aV X G e:=by
  simp only [aV,Ov,jN,Fin.prod_univ_add,
    Fin.append_left,Fin.append_right]
  ring
theorem zj (X M:ℕ) {n m:ℕ}
    (F:(Fin n → ℝ) → ℝ) (G:(Fin m → ℝ) → ℝ) (b:Fin n → ℕ) (c:Fin m → ℕ) :
    aO X (aY F G) M (Fin.append b c)=
      aO X F M b*aO X G M c:=by
  classical
  unfold aO
  rw [𝔂,←𝔏]
  symm
  apply 𝔌 (Fin.appendEquiv n m)
  · intro p
    simp only [𝓹,𝒰,Fin.appendEquiv_apply]
    constructor
    · rintro ⟨h1,h2⟩ i
      cases i using Fin.addCases with
      | left i=>simpa using h1 i
      | right i=>simpa using h2 i
    · intro h
      exact ⟨fun i=>by simpa using h (i.castAdd m),fun i=>by simpa using h (i.natAdd n)⟩
  · intro p _
    exact (Kp X F G p.1 p.2).symm
theorem mD {ι:Type*} [Fintype ι] [DecidableEq ι]
    {X:ℕ} (hX:2≤X) (M:ℕ) (b:ι → ℕ) (F G:(ι → ℝ) → ℝ)
    (hFG:∀ v,(∀ i,0≤v i) → F v=G v):aO X F M b=aO X G M b:=by
  apply 𝒡 rfl
  intro d hd
  unfold aV
  congr 1
  apply hFG
  apply kP hX
  intro i
  exact 𝔤 ((𝒰.mp hd) i)
theorem k8 {n m:ℕ} {a b:ℝ}
    (f:(Fin n → ℝ) → ℝ) (g:(Fin m → ℝ) → ℝ)
    (hf:tsupport f ⊆ aP n a) (hg:tsupport g ⊆ aP m b)
    {X:ℕ} (hX:2≤X) (M:ℕ) (s:Fin n → ℕ) (t:Fin m → ℕ) :
    aO X (aE (a+b) (aY f g)) M (Fin.append s t)=
      aO X (aE a f) M s*aO X (aE b g) M t:=by
  rw [←zj]
  apply mD hX
  intro v hv
  let v1:Fin n → ℝ:=fun i=>v (i.castAdd m)
  let v2:Fin m → ℝ:=fun i=>v (i.natAdd n)
  have he:v=Fin.append v1 v2:=by ext i; cases i using Fin.addCases <;> simp [v1,v2]
  rw [he,jN]
  exact pJ f g hf hg v1 v2 (fun i=>hv _) (fun i=>hv _)
@[simp] theorem QG (X:ℕ) {n:ℕ} (d:Fin n → ℕ) (e:ℕ) :
    e6 X (Fin.snoc d e) = Fin.snoc (e6 X d) (𝒜 e/𝒜 X):=by
  ext i
  cases i using Fin.lastCases <;> simp [e6]
theorem GZ (X:ℕ) {n:ℕ}
    (F:(Fin (n+1) → ℝ) → ℝ) (d:Fin n → ℕ) :
    aV X F (Fin.snoc d 1)=
      aV X (fun v=>F (Fin.snoc v 0)) d:=by
  simp [aV,QG,Fin.prod_univ_castSucc]
theorem zA {X M a n:ℕ} (hX:2≤X) (hM:X<M+a)
    (F:(Fin (n+1) → ℝ) → ℝ) {rho:ℝ} (i7:rho<1) (hb:eo F rho)
    (d:Fin n → ℕ) (hd:∀ i,0<d i):aV X F (Fin.snoc d (M+a))=0:=by
  have hp:0<M+a:=by omega
  have U3:=kP hX (d:=Fin.snoc d (M+a)) (by
    intro i; cases i using Fin.lastCases <;> simp [hp,hd])
  have hs:rho<∑ i,e6 X (Fin.snoc d (M+a)) i:=by
    apply i7.trans
    apply lt_of_lt_of_le _ (𝔫 (fun i _=>U3 i) (𝒥 (Fin.last n)))
    simp only [e6,Fin.snoc_last]
    apply (lt_div_iff₀ (b9 hX)).mpr
    simpa only [one_mul] using Real.log_lt_log (by exact_mod_cast (by omega:0<X))
      (by exact_mod_cast hM)
  rw [aV,hb _ U3 hs,mul_zero]
theorem SK (X M:ℕ) {n:ℕ} (F:(Fin (n+1) → ℝ) → ℝ)
    (b:Fin n → ℕ) (a:ℕ) :
    aO X F M (Fin.snoc b a)=
      ∑ r∈(M+a).divisors,∑ d∈𝓥 (fun i=>(M+b i).divisors),
        aV X F (Fin.snoc d r):=by
  classical
  unfold aO
  rw [←𝔏]
  symm
  apply 𝔌 (Fin.snocEquiv (fun _:Fin (n+1)=>ℕ))
  · intro p
    simp only [𝓹,𝒰,Fin.snocEquiv]
    constructor
    · rintro ⟨h1,h2⟩ i
      cases i using Fin.lastCases with
      | last=>simpa using h1
      | cast i=>simpa using h2 i
    · intro h
      exact ⟨by simpa using h (Fin.last n),fun i=>by simpa using h i.castSucc⟩
  · intro p _
    rfl
theorem xQ {X M a n:ℕ} (hX:2≤X) (hM:X<M+a)
    (hp:𝒯 (M+a)) (F:(Fin (n+1) → ℝ) → ℝ)
    {rho:ℝ} (i7:rho<1) (hb:eo F rho) (b:Fin n → ℕ) :
    aO X F M (Fin.snoc b a)=aO X (fun v=>F (Fin.snoc v 0)) M b:=by
  rw [SK,hp.divisors]
  rw [𝕆 (by simpa using hp.ne_one.symm),𝖒]
  have hz:(∑ d∈𝓥 (fun i=>(M+b i).divisors),
      aV X F (Fin.snoc d (M+a)))=0:=by
    apply 𝔘
    intro d hd
    exact zA hX hM F i7 hb d
      (fun i=>𝔤 ((𝒰.mp hd) i))
  rw [hz,add_zero]
  apply 𝒡 rfl
  intro d _
  exact GZ X F d
@[simp] theorem Ow {ι α:Type*} [Fintype ι]
    (b:ι → α) (r:α) (i:ι):ow b r i=if b i=r then 1 else 0:=by
  classical
  simp [ow,WithLp.ofLp_sum,𝔩]
theorem NU {ι α:Type*} [Fintype ι]
    (b:ι → α) (R:Finset α) (y:j3 b R → ℝ) (hy:∀ r,0≤y r) (i:ι) :
    0≤jt (fun r:j3 b R=>ow b r.val) y i:=by
  classical
  simp only [jt,WithLp.ofLp_sum,𝔩,PiLp.smul_apply,smul_eq_mul,Ow]
  exact 𝒽 (fun r _=>mul_nonneg (hy r) (by split_ifs <;> norm_num))
theorem Ly {ι α:Type*} [Fintype ι]
    (b:ι → α) (R:Finset α) (i:ι)
    (hi:(𝒝.filter fun j=>b j=b i).card=1)
    (y:j3 b R → ℝ) :
    jt (fun r:j3 b R=>ow b r.val) y i=0:=by
  classical
  simp only [jt,WithLp.ofLp_sum,𝔩,PiLp.smul_apply,smul_eq_mul,Ow]
  apply 𝔘
  intro r _
  have hr:b i≠r.val:=by
    intro he
    have hh:=(𝒞.mp r.property).2
    rw [←he,hi] at hh
    norm_num at hh
  simp [hr]
theorem vO {n:ℕ} {tau:ℝ}
    (f:(Fin n → ℝ) → ℝ) (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f)
    (hsupp:tsupport f ⊆ aP n tau)
    {α:Type*} (b:Fin n → α) (R:Finset α) (hR:∀ i,b i∈R)
    (hcard:∀ r∈R,(𝒝.filter fun i=>b i=r).card≤2)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin n)=>(aE tau f v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin n)=>(aE tau f v.ofLp:ℂ))) :
    dD (bU (aR (Fin n))
      (fun v=>(aE tau f v.ofLp:ℂ)) hF hFs) (cP b R) =
      ∫ y,(f (jt (fun r:j3 b R=>ow b r.val) y).ofLp:ℂ)
        ∂c9 (j3 b R):=by
  rw [Jj b R hR hcard]
  apply integral_congr_ae
  rw [jh]
  filter_upwards [ae_restrict_mem (MeasurableSet.pi 𝕪 (fun _ _=>measurableSet_Ioi))] with y hy
  exact m7 tau f hf hfs hsupp _
    (NU b R y (fun r=>(hy r (𝔐 r)).le))
theorem tD {n:ℕ} {tau:ℝ}
    (f:(Fin n → ℝ) → ℝ) (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f)
    (hsupp:tsupport f ⊆ aP n tau)
    {α:Type*} (b:Fin n → α) (R:Finset α) (hR:∀ i,b i∈R)
    (hcard:∀ r∈R,(𝒝.filter fun i=>b i=r).card≤2)
    (i:Fin n) (hi:(𝒝.filter fun j=>b j=b i).card=1)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin n)=>(aE tau f v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin n)=>(aE tau f v.ofLp:ℂ))) :
    dD (bU (aR (Fin n))
      (fun v=>(aE tau f v.ofLp:ℂ)) hF hFs) (cP b R)=0:=by
  rw [vO f hf hfs hsupp b R hR hcard]
  apply integral_eq_zero_of_ae
  filter_upwards [] with y
  have hz:f (jt (fun r:j3 b R=>ow b r.val) y).ofLp=0:=by
    by_contra hne
    have hh:=(hsupp (subset_tsupport f hne)).1 i
    have he:=Ly b R i hi y
    change 0<jt (fun r:j3 b R=>ow b r.val) y i at hh
    rw [he] at hh
    exact lt_irrefl _ hh
  simp [hz]
@[simp] theorem U4 {n:ℕ} {α:Type*} (y z:Fin n → α) (i:Fin n) :
    Fin.append y z (i.addNat n)=z i:=by
  rw [←Fin.natAdd_eq_addNat,Fin.append_right]
def Dw (n:ℕ):Fin (n+n) → Fin n:=Fin.append id id
theorem Kq {n:ℕ} (r:Fin n) {K:Type*} [AddCommMonoid K]
    (w:Fin (n+n) → K) :
    (∑ i∈𝒝.filter (fun i=>Dw n i=r),w i)=w (r.castAdd n)+w (r.natAdd n):=by
  classical
  rw [𝒺,Fin.sum_univ_add]
  simp [Dw]
@[simp] theorem Tj {n:ℕ} (r:Fin n) :
    (𝒝.filter fun i=>Dw n i=r).card=2:=by
  simpa using Kq r (fun _=>(1:ℕ))
theorem z4 {n:ℕ} (i j:Fin n):i.castAdd n ≠ j.addNat n:=by
  intro h
  have hval:=congrArg Fin.val h
  simp only [Fin.val_castAdd,Fin.val_addNat] at hval
  omega
theorem NV {n:ℕ} (i j:Fin n):i.addNat n ≠ j.castAdd n :=
  (z4 j i).symm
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
theorem wZ {C:ℝ} (hC:0<C)
    (W:ℕ → ℕ → ℝ) (a K b M:ℝ)
    (ha:0<a) (hK:0<K) (hM:0<M) (hb:b<a^2/K)
    (hw:∀ᶠ X:ℕ in atTop,∀ m ∈ 𝒩 X (2*X),0≤W X m)
    (QV:∀ᶠ X:ℕ in atTop,
      a≤average X (fun m=>W X m*detector X (𝒩 0 (aD (C+1) X)) m))
    (N9:∀ᶠ X:ℕ in atTop,
      average X (fun m=>W X m*detector X (𝒩 0 (aD (C+1) X)) m^2)≤K)
    (M4:∀ᶠ X:ℕ in atTop,
      average X (fun m=>W X m*detector X
        (𝒩 (aD (C+1) X) (2*aD (C+1) X)) m)≤b)
    (EH:∀ᶠ X:ℕ in atTop,average X (fun m=>W X m^2)≤M) :
    ∃ c:ℝ,0<c ∧ ∃ N₀:ℕ,∀ N≥N₀,c*(N:ℝ)≤((largeGapIndices C N).card:ℝ):=by
  let delta:=(a^2/K-b)^2/M
  have hd:0<delta:=div_pos (sq_pos_of_pos (sub_pos.mpr hb)) hM
  let A:=6*(𝒜 4+1)
  have hA:0<A:=by dsimp [A]; positivity
  have hL:0<C+1:=by linarith
  refine ⟨delta/(A*(C+1)),div_pos hd (mul_pos hA hL),?_⟩
  apply eventually_atTop.mp
  have SO:∀ᶠ X:ℕ in atTop,
      delta*(X:ℝ)≤((oI X (aD (C+1) X)).card:ℝ):=by
    filter_upwards [eventually_ge_atTop 2,hw,QV,N9,M4,EH]
      with X hX hW hF hD hS hQ
    exact Fy hX (W X) a K b M ha hK hM hb hW hF hD hS hQ
  filter_upwards [Fz,eventually_ge_atTop 1,
    qC.eventually (Jy (C+1) hL),
    qC.eventually (Az C hC),
    qC.eventually SO] with N OV hN Yj Cr hcount
  apply JE hd hL hA OV.1 (by omega)
  · have hdiv:=𝕠 (prime N) 3
    change (prime N/3)*3≤prime N at hdiv
    change 2*kL N+aD (C+1) (kL N)≤prime N
    change (kL N)*3≤prime N at hdiv
    omega
  · intro p hp
    have hmem:=𝒪.mp (𝒞.mp hp).1
    exact Cr p (by omega) (by omega)
  · exact OV.2
  · exact hcount
def tP {ι:Type*} (r:Setoid ι) (α:Type*) :=
  {b:ι → α // Setoid.ker b = r}
noncomputable def Fw {ι α:Type*} {r:Setoid ι} (b:tP r α) :
    Quotient r → α :=
  Quotient.lift b.val (by
    intro i j hij
    rw [←b.property] at hij
    exact hij)
@[simp] theorem VT {ι α:Type*} {r:Setoid ι} (b:tP r α) (i:ι) :
    Fw b (Quotient.mk r i)=b.val i:=rfl
theorem Ox {ι α:Type*} {r:Setoid ι} (b:tP r α) :
    𝒢 (Fw b):=by
  intro x y
  induction x using Quotient.inductionOn with | h i =>
    induction y using Quotient.inductionOn with | h j =>
      intro h
      apply Quotient.sound
      rw [←b.property]
      exact h
noncomputable def eW {ι α:Type*} [Fintype ι] [Fintype α]
    (r:Setoid ι):Finset (ι → α):=𝒝.filter (fun b=>Setoid.ker b=r)
@[simp] theorem nL {ι α:Type*} [Fintype ι] [Fintype α]
    (r:Setoid ι) (b:ι → α):b∈eW r ↔ Setoid.ker b=r:=by
  simp [eW]
noncomputable instance UC (ι:Type*) [Fintype ι]:Fintype (Setoid ι) := ņ (fun r:Setoid ι=>r.r) (fun _ _ h=>Setoid.ext (by intro i j; exact Iff.of_eq (congrFun (congrFun h i) j)))
theorem Dx {ι α K:Type*} [Fintype ι] [Fintype α] [AddCommMonoid K]
    (f:(ι → α) → K) :
    (∑ r:Setoid ι,∑ b∈eW (α:=α) r,f b)=∑ b:ι → α,f b:=by
  classical
  simp only [eW]
  exact 𝕯 (fun _ _=>𝒥 _) _
theorem wL {ι α β:Type*} [Fintype ι]
    (a:ι → α) (b:ι → β) (hab:∀ i j,a i=a j ↔ b i=b j) :
    cP a (𝒝.image a)=cP b (𝒝.image b):=by
  classical
  ext S
  simp only [dK]
  constructor <;> rintro ⟨hS,h⟩
  · exact ⟨hS,fun i hi j hj=>(hab i j).mp (h i hi j hj)⟩
  · exact ⟨hS,fun i hi j hj=>(hab i j).mpr (h i hi j hj)⟩
theorem RH {m n:ℕ} {α:Type*} (a:Fin m → α) (b:Fin n → α) (r:α) :
    (𝒝.filter fun i=>Fin.append a b i=r).card=
      (𝒝.filter fun i=>a i=r).card+(𝒝.filter fun i=>b i=r).card:=by
  classical
  simp only [Finset.card_eq_sum_ones,𝒺,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
theorem Lz {m n:ℕ} {α:Type*}
    (a:Fin m → α) (b:Fin n → α) (ha:𝒢 a) (hb:𝒢 b) (r:α) :
    (𝒝.filter fun i=>Fin.append a b i=r).card≤2:=by
  classical
  rw [RH]
  have h1:(𝒝.filter fun i=>a i=r).card≤1:=by
    apply 𝖟.mpr
    intro i hi j hj
    exact ha ((𝒞.mp hi).2.trans (𝒞.mp hj).2.symm)
  have h2:(𝒝.filter fun i=>b i=r).card≤1:=by
    apply 𝖟.mpr
    intro i hi j hj
    exact hb ((𝒞.mp hi).2.trans (𝒞.mp hj).2.symm)
  omega
theorem Oy {m n:ℕ} {α:Type*}
    (a:Fin m → α) (b:Fin n → α) (ha:𝒢 a)
    (i:Fin m) (hi:a i∉𝒳 b) :
    (𝒝.filter fun j=>Fin.append a b j=Fin.append a b (i.castAdd n)).card=1:=by
  classical
  have he:(𝒝.filter fun j=>Fin.append a b j=Fin.append a b (i.castAdd n))=
      {i.castAdd n}:=by
    ext j
    cases j using Fin.addCases with
    | left j=>simp [ha.eq_iff]
    | right j =>
      have hn:b j≠a i:=fun h=>hi ⟨j,h⟩
      have hne:Fin.natAdd m j≠i.castAdd n:=by
        intro h
        have hv:=congrArg Fin.val h
        simp only [Fin.val_natAdd,Fin.val_castAdd] at hv
        omega
      simp [hn,hne]
  rw [he,𝖋]
theorem NW {m n:ℕ} {α:Type*}
    (a:Fin m → α) (b:Fin n → α) (hb:𝒢 b)
    (i:Fin n) (hi:b i∉𝒳 a) :
    (𝒝.filter fun j=>Fin.append a b j=Fin.append a b (i.natAdd m)).card=1:=by
  classical
  have he:(𝒝.filter fun j=>Fin.append a b j=Fin.append a b (i.natAdd m))=
      {i.natAdd m}:=by
    ext j
    cases j using Fin.addCases with
    | left j =>
      have hn:a j≠b i:=fun h=>hi ⟨j,h⟩
      have hne:j.castAdd n≠Fin.natAdd m i:=by
        intro h
        have hv:=congrArg Fin.val h
        simp only [Fin.val_natAdd,Fin.val_castAdd] at hv
        omega
      simp [hn,hne]
    | right j=>simp [hb.eq_iff]
  rw [he,𝖋]
theorem mL {m n:ℕ} {tau:ℝ}
    (f:(Fin m → ℝ) → ℝ) (g:(Fin n → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hg:HasCompactSupport g)
    (hfs:ContDiff ℝ ∞ f) (hgs:ContDiff ℝ ∞ g)
    (hsf:tsupport f ⊆ aP m tau) (hsg:tsupport g ⊆ aP n tau)
    {α:Type*} (a:Fin m → α) (b:Fin n → α)
    (ha:𝒢 a) (hb:𝒢 b) (hab:𝒳 a≠𝒳 b)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin (m+n)) =>
      (aE (tau+tau) (aY f g) v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin (m+n)) =>
      (aE (tau+tau) (aY f g) v.ofLp:ℂ))) :
    dD (bU (aR (Fin (m+n)))
      (fun v=>(aE (tau+tau) (aY f g) v.ofLp:ℂ)) hF hFs)
      (cP (Fin.append a b) (𝒝.image (Fin.append a b)))=0:=by
  classical
  have hh:∃ i:Fin (m+n),
      (𝒝.filter fun j=>Fin.append a b j=Fin.append a b i).card=1:=by
    by_cases hsub:𝒳 a⊆𝒳 b
    · have hnot:¬𝒳 b⊆𝒳 a:=fun h=>hab (Set.Subset.antisymm hsub h)
      obtain ⟨v,⟨i,rfl⟩,hi⟩:=ĥ.mp hnot
      exact ⟨i.natAdd m,NW a b hb i hi⟩
    · obtain ⟨v,⟨i,rfl⟩,hi⟩:=ĥ.mp hsub
      exact ⟨i.castAdd n,Oy a b ha i hi⟩
  obtain ⟨i,hi⟩:=hh
  exact tD (aY f g)
    (bF f g hf hg) (bZ f g hfs hgs)
    (d9 f g hsf hsg) (Fin.append a b) _
    (fun i=>𝔛 _ (𝒥 _))
    (fun r _=>Lz a b ha hb r) i hi hF hFs
noncomputable def RY {ι α:Type*} {r:Setoid ι} (b:tP r α) :
    Quotient r ↪ α:=⟨Fw b,Ox b⟩
noncomputable def RZ {ι α:Type*} (r:Setoid ι) (e:Quotient r ↪ α) :
    tP r α:=⟨fun i=>e (Quotient.mk r i),by
  apply Setoid.ext
  intro i j
  change e (Quotient.mk r i)=e (Quotient.mk r j) ↔ r i j
  rw [e.injective.eq_iff,Quotient.eq]⟩
noncomputable def Oz {ι α:Type*} (r:Setoid ι) :
    tP r α ≃ (Quotient r ↪ α) where
  toFun:=RY
  invFun:=RZ r
  left_inv b:=by apply Subtype.ext; rfl
  right_inv e:=by
    apply Function.Embedding.ext
    intro x
    induction x using Quotient.inductionOn with | h i=>rfl
noncomputable def RI {ι α:Type*} [Fintype ι] [Fintype α] (r:Setoid ι) :
    {b // b∈eW (α:=α) r} ≃ (Quotient r ↪ α) :=
  (Equiv.subtypeEquivRight (fun b=>nL r b)).trans (Oz r)
theorem oP {lam:ℝ} (c8:0≤lam) :
    Tendsto (fun X:ℕ=>(aD lam X:ℝ)/𝒜 X) atTop (𝓝 lam):=by
  have hlog:Tendsto (fun X:ℕ=>𝒜 (X:ℝ)) atTop atTop :=
    𝒸.comp tendsto_natCast_atTop_atTop
  have hinv:=tendsto_inv_atTop_zero.comp hlog
  have hlo:Tendsto (fun X:ℕ=>lam-(𝒜 (X:ℝ))⁻¹) atTop (𝓝 lam):=by
    simpa using tendsto_const_nhds.sub hinv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hL:=b9 hX
    apply (le_div_iff₀ hL).mpr
    have hh:=(ā (lam*𝒜 (X:ℝ))).le
    dsimp [aD]
    have he:(lam-(𝒜 (X:ℝ))⁻¹)*𝒜 X=lam*𝒜 X-1:=by
      field_simp
    rw [he]
    linarith
  · filter_upwards [eventually_ge_atTop 2] with X hX
    exact (div_le_iff₀ (b9 hX)).mpr (kF c8 hX)
theorem lH {lam:ℝ} (c8:0<lam) :
    Tendsto (aD lam) atTop atTop:=by
  exact tendsto_nat_floor_atTop.comp ((𝒸.comp tendsto_natCast_atTop_atTop).const_mul_atTop c8)
theorem n5 {lam:ℝ} (c8:0≤lam) (K:ℕ) :
    ∀ᶠ X:ℕ in atTop,K*aD lam X≤gX 2 (𝒜 X):=by
  have hlog:Tendsto (fun X:ℕ=>𝒜 (X:ℝ)) atTop atTop :=
    𝒸.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hlog.eventually_ge_atTop ((K:ℝ)*lam)] with X hX hL
  apply (𝔮 (by positivity:0≤(𝒜 (X:ℝ))^2)).mpr
  push_cast
  have hh:=kF c8 hX
  nlinarith [mul_le_mul_of_nonneg_left hh (𝒲 K),
    mul_le_mul_of_nonneg_right hL (b9 hX).le]
theorem p9 (s:ℕ) {K:ℕ} (hK:0<K)
    (H:ℕ → ℕ) (a:ℕ → Fin s → ℤ) (hH:Tendsto H atTop atTop)
    (hdiam:∀ᶠ X:ℕ in atTop,nI (h:=H X) (a X) (K*H X)) :
    Tendsto (fun X=>i9 (h:=H X) (a X)) atTop (𝓝 1):=by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨h₀,hh₀⟩:=Mb s hK hε
  filter_upwards [hH.eventually_ge_atTop h₀,hdiam] with X hX hd
  exact (by simpa only [Real.dist_eq] using hh₀ (H X) hX (a X) hd)
noncomputable def bT {ι:Type*} [Fintype ι] (r:Setoid ι):ι → ℕ :=
  fun i=>(𝓵 (Quotient r) (Quotient.mk r i)).val
theorem n6 {ι:Type*} [Fintype ι] (r:Setoid ι) :
    Setoid.ker (bT r)=r:=by
  apply Setoid.ext
  intro i j
  change (𝓵 (Quotient r) (Quotient.mk r i)).val=
    (𝓵 (Quotient r) (Quotient.mk r j)).val ↔ r i j
  rw [Fin.val_inj,(𝓵 (Quotient r)).injective.eq_iff,Quotient.eq]
theorem qd {s h:ℕ} (a:ℤ) (n:Fin s → Fin h) :
    𝒢 (cw (fun _=>a) n) ↔ 𝒢 n:=by
  constructor
  · intro hn i j he
    apply hn
    simp [cw,he]
  · intro hn i j he
    apply hn
    have hv:(n i:ℕ)=(n j:ℕ):=by
      exact_mod_cast (add_left_cancel he:(n i:ℤ)=(n j:ℤ))
    exact Fin.ext hv
noncomputable def jF {ι:Type*} [Fintype ι] (r:Setoid ι) (h:ℕ) (a:ℤ) :
    {b // b∈eW (α:=Fin h) r} ≃
    {n // n∈aW (s:=𝒣 (Quotient r)) (h:=h) (fun _=>a)} :=
  (RI r).trans
    ((Equiv.embeddingCongr (𝓵 (Quotient r)) (Equiv.refl (Fin h))).trans
      ((Equiv.subtypeInjectiveEquivEmbedding _ _).symm.trans
        (Equiv.subtypeEquivRight (fun n=>by
          simp only [aW,𝒞,𝒥,true_and,
            qd]))))
@[simp] theorem Mz {ι:Type*} [Fintype ι] (r:Setoid ι) (h:ℕ) (a:ℤ)
    (b:{b // b∈eW (α:=Fin h) r}) (j:Fin (𝒣 (Quotient r))) :
    (jF r h a b).val j=
      Fw ⟨b.val,(nL r b.val).mp b.property⟩
        ((𝓵 (Quotient r)).symm j):=rfl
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
theorem G7 {ι α β:Type*} (b:ι → α) (f:α → β) (hf:𝒢 f) :
    Setoid.ker (f∘b)=Setoid.ker b:=by
  apply Setoid.ext
  intro i j
  exact hf.eq_iff
theorem NY {ι:Type*} [Fintype ι] (r:Setoid ι) :
    Setoid.ker (fun i=>(bT r i:ℤ))=r:=by
  have h:=G7 (bT r) (fun n:ℕ=>(n:ℤ)) (by intro m n hm; exact_mod_cast (show (m:ℤ)=(n:ℤ) from hm))
  exact h.trans (n6 r)
theorem OC {ι:Type*} [Fintype ι] (b c:ι → ℤ)
    (h:Setoid.ker b=Setoid.ker c):dM b=dM c:=by
  classical
  ext S
  simp only [dM,dK]
  have hc (i j:ι):b i=b j ↔ c i=c j:=by
    change (Setoid.ker b) i j ↔ (Setoid.ker c) i j
    rw [h]
  constructor <;> rintro ⟨hS,he⟩
  · exact ⟨hS,fun i hi j hj=>(hc i j).mp (he i hi j hj)⟩
  · exact ⟨hS,fun i hi j hj=>(hc i j).mpr (he i hi j hj)⟩
noncomputable def j4 {ι:Type*} [Fintype ι] (r:Setoid ι) :
    Finset (Finset ι):=dM (fun i=>(bT r i:ℤ))
theorem Et (X M:ℕ) (F:(Fin 0 → ℝ) → ℝ) (b:Fin 0 → ℕ) :
    aO X F M b=F 0:=by
  classical
  have h:𝓥 (fun i=>(M+b i).divisors)={(0:Fin 0 → ℕ)}:=by
    ext d
    simp [funext_iff]
  rw [aO,h,𝖒]
  simp only [aV,Fin.prod_univ_zero,one_mul]
  congr 1
  ext i
  exact Fin.elim0 i
theorem D7 {X M b:ℕ} (hX:2≤X) (hM:X<M+b)
    (hp:𝒯 (M+b)) (G:(Fin 1 → ℝ) → ℝ) {rho:ℝ}
    (i7:rho<1) (cD:eo G rho) :
    aO X G M (fun _=>b)=G 0:=by
  have ht:(fun _:Fin 1=>b)=Fin.snoc (0:Fin 0 → ℕ) b:=by ext i; fin_cases i; rfl
  rw [ht,xQ hX hM hp G i7 cD,Et]
  congr 1
theorem z5 {X M b Y:ℕ} (hX:2≤X) (hY:M+b≤Y) (RO:1≤Y) :
    theta (M+b)/𝒜 X≤𝒜 Y/𝒜 X:=by
  apply div_le_div_of_nonneg_right _ (b9 hX).le
  by_cases hp:𝒯 (M+b)
  · rw [theta,if_pos hp]
    exact 𝓋 (by exact_mod_cast hp.pos) (by exact_mod_cast hY)
  · rw [theta,if_neg hp]
    exact 𝒬 (by exact_mod_cast RO)
theorem Jm {X M b Y:ℕ} (hX:2≤X) (hM:X<M+b)
    (hY:M+b≤Y) (RO:1≤Y) (G:(Fin 1 → ℝ) → ℝ) {rho:ℝ}
    (i7:rho<1) (cD:eo G rho) (hG:G 0=1) :
    theta (M+b)/𝒜 X≤(𝒜 Y/𝒜 X)*aO X G M (fun _=>b)^2:=by
  by_cases hp:𝒯 (M+b)
  · rw [D7 hX hM hp G i7 cD,hG,one_pow,mul_one]
    exact z5 hX hY RO
  · rw [theta,if_neg hp,zero_div]
    exact mul_nonneg (div_nonneg (𝒬 (by exact_mod_cast RO))
      (b9 hX).le) (sq_nonneg _)
theorem G8 {α:Type*} [DecidableEq α]
    (B:Finset α) (f:α → ℝ) :
    (∑ b∈B,f b)^2=(∑ b∈B,f b^2)+∑ b∈B,∑ c∈B.erase b,f b*f c:=by
  rw [pow_two,𝔂,←𝒻]
  apply 𝒡 rfl
  intro b hb
  rw [←𝖓 B (fun c=>f b*f c) hb]
  ring
theorem LD {X M Y:ℕ} (hX:2≤X) (RO:1≤Y)
    (B:Finset ℕ) (hM:∀ b∈B,X<M+b) (hY:∀ b∈B,M+b≤Y)
    (G:(Fin 1 → ℝ) → ℝ) {rho:ℝ}
    (i7:rho<1) (cD:eo G rho) (hG:G 0=1) :
    detector X B M^2≤(𝒜 Y/𝒜 X)*detector X B M+
      (𝒜 Y/𝒜 X)^2*∑ b∈B,∑ c∈B.erase b,
        aO X G M (fun _=>b)^2*aO X G M (fun _=>c)^2:=by
  classical
  let t:=fun b=>theta (M+b)/𝒜 X
  let q:=𝒜 Y/𝒜 X
  let D:=fun b=>aO X G M (fun _=>b)
  have ht (b:ℕ):0≤t b:=div_nonneg (theta_nonneg _) (b9 hX).le
  have hq:0≤q:=div_nonneg (𝒬 (by exact_mod_cast RO)) (b9 hX).le
  have he:detector X B M=∑ b∈B,t b:=by rw [detector,𝓊]
  have Oa (b:ℕ) (hb:b∈B):t b≤q:=z5 hX (hY b hb) RO
  have SI (b:ℕ) (hb:b∈B):t b≤q*(D b)^2 :=
    Jm hX (hM b hb) (hY b hb) RO G i7 cD hG
  rw [he,G8,𝒦,𝒦]
  apply add_le_add
  · apply 𝒨
    intro b hb
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (Oa b hb) (ht b)
  · apply 𝒨
    intro b hb
    rw [𝒦]
    apply 𝒨
    intro c hc
    have hcB:=Finset.mem_of_mem_erase hc
    have hh:=mul_le_mul (SI b hb) (SI c hcB) (ht c)
      (mul_nonneg hq (sq_nonneg (D b)))
    dsimp [q,D] at hh
    nlinarith
noncomputable def cW {n s h:ℕ} (p:Fin n → Fin s)
    (a:Fin s → ℕ) (u:Fin s → Fin h):Fin n → ℕ :=
  fun i=>a (p i)+(u (p i):ℕ)
theorem xT {n s h:ℕ} (p:Fin n → Fin s)
    (a:Fin s → ℕ) (u:Fin s → Fin h)
    (hu:u∈aW (fun j=>(a j:ℤ))) :
    dM (fun i=>(cW p a u i:ℤ))=
      dM (fun i=>((p i).val:ℤ)):=by
  apply OC
  apply Setoid.ext
  intro i j
  have hi:=(𝒞.mp hu).2
  change ((cW p a u i:ℤ)=(cW p a u j:ℤ)) ↔
    ((p i).val:ℤ)=((p j).val:ℤ)
  have he (i:Fin n):(cW p a u i:ℤ)=cw (fun j=>(a j:ℤ)) u (p i):=by
    simp only [cW,cw,𝓣]
  rw [he,he,hi.eq_iff]
  constructor
  · intro h; rw [h]
  · intro h; apply Fin.ext; exact_mod_cast h
theorem z6 {n s h:ℕ} (p:Fin n → Fin s)
    (hp:𝓨 p) (a:Fin s → ℕ) (u:Fin s → Fin h) :
    (𝒝.image fun i=>(cW p a u i:ℤ))=
      𝒝.image (cw (fun j=>(a j:ℤ)) u):=by
  classical
  ext x
  simp only [𝒱,𝒥,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨p i,by simp only [cw,cW,𝓣]⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩:=hp j
    exact ⟨i,by simp only [cw,cW,𝓣]⟩
theorem qg {n s:ℕ} (p:Fin n → Fin s)
    (hp:𝓨 p) :
    (∑ S∈dM (fun i=>((p i).val:ℤ)),(-1:ℤ)^S.card)=-(s:ℤ):=by
  classical
  rw [Pw]
  have he:(𝒝.image fun i=>((p i).val:ℤ))=
      𝒝.image (fun j:Fin s=>(j.val:ℤ)):=by
    ext x
    simp only [𝒱,𝒥,true_and]
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨p i,rfl⟩
    · rintro ⟨j,rfl⟩; obtain ⟨i,rfl⟩:=hp j; exact ⟨i,rfl⟩
  rw [he,𝓘]
  · simp only [𝓁,𝓆]
  · intro i j hij; apply Fin.ext; exact_mod_cast (show (i.val:ℤ)=(j.val:ℤ) from hij)
theorem N4 {s h:ℕ} (a:Fin s → ℤ)
    (f g:(Fin s → Fin h) → ℂ) {L E:ℝ} (hL:0<L) (hE:0≤E)
    (herr:∀ u∈aW a,‖(L:ℂ)^s*f u-g u‖≤E) :
    ‖(∑ u∈aW a,f u)-(∑ u∈aW a,g u)/(L:ℂ)^s‖≤((h:ℝ)/L)^s*E:=by
  classical
  have hb:‖∑ u∈aW a,((L:ℂ)^s*f u-g u)‖≤(h:ℝ)^s*E:=by
    calc
      _ ≤ ∑ _u∈aW (h:=h) a,E:=norm_sum_le_of_le _ herr
      _ = ((aW (h:=h) a).card:ℝ)*E:=by simp
      _ ≤ (h:ℝ)^s*E:=by
        apply mul_le_mul_of_nonneg_right _ hE
        have hc:=𝓳 (show aW (h:=h) a⊆𝒝 from 𝔹 _)
        simpa only [𝓁,𝕮,𝓆,𝕶] using
          (show ((aW (h:=h) a).card:ℝ)≤(𝒣 (Fin s → Fin h):ℝ) from by exact_mod_cast hc)
  rw [𝓈,←𝒦] at hb
  have hLc:(L:ℂ)≠0:=by exact_mod_cast ne_of_gt hL
  have he:(∑ u∈aW a,f u)-(∑ u∈aW a,g u)/(L:ℂ)^s=
      ((L:ℂ)^s*(∑ u∈aW a,f u)-∑ u∈aW a,g u)/(L:ℂ)^s:=by
    field_simp [hLc]
  rw [he,norm_div,norm_pow,𝓃,𝒭,abs_of_pos hL]
  apply (div_le_iff₀ (pow_pos hL _)).mpr
  apply le_trans hb
  apply le_of_eq
  rw [div_pow]
  field_simp
theorem sI (s:ℕ) (H:ℕ → ℕ) (a:ℕ → Fin s → ℤ)
    (L E:ℕ → ℝ) (lam:ℝ)
    (f g:(X:ℕ) → (Fin s → Fin (H X)) → ℂ)
    (hL:∀ᶠ X in atTop,0<L X)
    (hHL:Tendsto (fun X=>(H X:ℝ)/L X) atTop (𝓝 lam))
    (hE:Tendsto E atTop (𝓝 0))
    (herr:∀ᶠ X in atTop,∀ u∈aW (a X),‖(L X:ℂ)^s*f X u-g X u‖≤E X) :
    Tendsto (fun X=>(∑ u∈aW (a X),f X u)-
      (∑ u∈aW (a X),g X u)/(L X:ℂ)^s) atTop (𝓝 0):=by
  apply squeeze_zero_norm' (a:=fun X=>((H X:ℝ)/L X)^s*|E X|)
  · filter_upwards [hL,herr] with X Qg hX
    exact N4 (a X) (f X) (g X) Qg (abs_nonneg _) (fun u hu =>
      (hX u hu).trans (le_abs_self _))
  · simpa only [abs_zero,mul_zero] using (hHL.pow s).mul hE.abs
theorem wM {s h K:ℕ} (a:Fin s → ℕ) (ha:∀ j,a j≤K*h) :
    nI (h:=h) (fun j=>(a j:ℤ)) ((K+1)*h):=by
  intro u i j
  dsimp [cw]
  have hi:=(u i).isLt
  have hj:=(u j).isLt
  have hai:=ha i
  have haj:=ha j
  have hk:K*h+h=(K+1)*h:=by ring
  omega
theorem tJ {n s K:ℕ} {lam:ℝ} (c8:0<lam)
    (p:Fin (n+1) → Fin s) (hp:𝓨 p)
    (a:ℕ → Fin s → ℕ)
    (ha:∀ᶠ X:ℕ in atTop,∀ j,a X j≤K*aD lam X)
    (F:(Fin (n+1) → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (qG:rho<1) (cD:eo F rho)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)))
    (M:ℝ) (hM:0≤M) (hbound:∀ v,(∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X:ℕ=>∑ u∈aW (h:=aD lam X) (fun j=>(a X j:ℤ)),
      (average X (fun m=>aO X F m (cW p (a X) u)):ℂ)) atTop
      (𝓝 ((lam:ℂ)^s*dD
        (bU (aR (Fin (n+1)))
          (fun v=>(F v.ofLp:ℂ)) hF hFs) (dM (fun i=>((p i).val:ℤ))))):=by
  classical
  let B:=dM (fun i=>((p i).val:ℤ))
  let c:=dD (bU (aR (Fin (n+1)))
    (fun v=>(F v.ofLp:ℂ)) hF hFs) B
  let H:=aD lam
  let az:=fun X j=>(a X j:ℤ)
  let f:=fun X (u:Fin s → Fin (H X)) =>
    (average X (fun m=>aO X F m (cW p (a X) u)):ℂ)
  let g:=fun X (u:Fin s → Fin (H X)) =>
    (g9 (𝒝.image (cw (az X) u)):ℂ)*c
  obtain ⟨E,hE,herr⟩:=wY F rho i7 qG cD
    hF hFs M hM hbound B (Dr _) s 2 (by omega)
    (qg p hp)
  have TU:∀ᶠ X in atTop,∀ u∈aW (az X),
      ‖(𝒜 X:ℂ)^s*f X u-g X u‖≤E X:=by
    filter_upwards [herr,ha,n5 c8.le (2*(K+1))]
      with X hX haX TJ
    intro u hu
    have hb (i:Fin (n+1)):cW p (a X) u i≤(K+1)*H X:=by
      have hi:=(u (p i)).isLt
      have hh:=haX (p i)
      dsimp [H] at hi
      dsimp [cW,H]
      rw [Ĵ,one_mul]
      omega
    have hz:=hX (cW p (a X) u) (xT p (a X) u hu)
       ((K+1)*H X) hb (by simpa only [ĭ] using TJ)
    rw [z6 p hp] at hz
    exact hz
  have hL:∀ᶠ X:ℕ in atTop,0<𝒜 X:=by
    filter_upwards [eventually_ge_atTop 2] with X hX
    exact b9 hX
  have hHL:=oP c8.le
  have he:=sI s H az (fun X=>𝒜 X) E lam f g hL hHL hE TU
  have Uv:Tendsto (fun X=>i9 (h:=H X) (az X)) atTop (𝓝 1):=by
    apply p9 s (K:=K+1) (by omega) H az (lH c8)
    filter_upwards [ha] with X hX
    exact wM (a X) hX
  have hmain:Tendsto (fun X=>(∑ u∈aW (az X),g X u)/(𝒜 X:ℂ)^s)
      atTop (𝓝 ((lam:ℂ)^s*c)):=by
    have hh:=((𝓼.continuousAt.tendsto.comp hHL).pow s).mul
      (𝓼.continuousAt.tendsto.comp Uv)
    have hh':=hh.mul_const c
    simp only [𝕜,mul_one] at hh'
    apply hh'.congr'
    filter_upwards [hL,(lH c8).eventually_ge_atTop 1] with X Qg Uh
    have Ww:((H X:ℕ):ℂ)≠0:=by exact_mod_cast (show H X≠0 by dsimp [H]; omega)
    have Xc:(𝒜 X:ℂ)≠0:=by exact_mod_cast ne_of_gt Qg
    change (((H X:ℝ)/(𝒜 X):ℝ):ℂ)^s * (i9 (h:=H X) (az X):ℂ)*c =
      (∑ u∈aW (az X),g X u)/(𝒜 X:ℂ)^s
    simp only [g,←𝓛,←𝓉,i9, 𝔁,𝓷,𝓀]
    rw [div_pow]
    field_simp
  have h:=he.add hmain
  simp only [sub_add_cancel,zero_add] at h
  exact h
theorem Rh {X:ℕ} (f g:ℕ → ℝ)
    (h:∀ m∈𝒩 X (2*X),f m≤g m):average X f≤average X g:=by
  exact div_le_div_of_nonneg_right (𝒨 h) (𝒲 X)
theorem T9 (X:ℕ) (f g:ℕ → ℝ) :
    average X (fun m=>f m+g m)=average X f+average X g:=by
  rw [average,𝒻,add_div]
  rfl
theorem kJ (X:ℕ) (c:ℝ) (f:ℕ → ℝ) :
    average X (fun m=>c*f m)=c*average X f:=by
  simp only [average,←𝒦,mul_div_assoc]
theorem iW {α:Type*} (X:ℕ) (S:Finset α) (f:α → ℕ → ℝ) :
    average X (fun m=>∑ i∈S,f i m)=∑ i∈S,average X (f i):=by
  unfold average
  rw [𝓏,𝓊]
theorem z7 {X Y:ℕ} (hX:2≤X) (RO:1≤Y)
    (B:Finset ℕ) (hM:∀ m ∈ 𝒩 X (2*X),∀ b ∈ B,X < m+b)
    (hY:∀ m ∈ 𝒩 X (2*X),∀ b ∈ B,m+b ≤ Y)
    (W:ℕ → ℝ) (hW:∀ m∈𝒩 X (2*X),0≤W m)
    (G:(Fin 1 → ℝ) → ℝ) {rho:ℝ}
    (i7:rho<1) (cD:eo G rho) (hG:G 0=1) :
    average X (fun m=>W m*detector X B m^2)≤
      (𝒜 Y/𝒜 X)*average X (fun m=>W m*detector X B m)+
      (𝒜 Y/𝒜 X)^2*∑ b∈B,∑ c∈B.erase b,
        average X (fun m=>W m*aO X G m (fun _=>b)^2*
          aO X G m (fun _=>c)^2):=by
  classical
  have hh:=Rh (X:=X) (fun m=>W m*detector X B m^2)
    (fun m=>W m*((𝒜 Y/𝒜 X)*detector X B m+
      (𝒜 Y/𝒜 X)^2*∑ b∈B,∑ c∈B.erase b,
        aO X G m (fun _=>b)^2*aO X G m (fun _=>c)^2)) (by
      intro m hm
      exact mul_le_mul_of_nonneg_left (LD hX RO B
        (hM m hm) (hY m hm) G i7 cD hG) (hW m hm))
  have he:(fun m=>W m*((𝒜 Y/𝒜 X)*detector X B m+
      (𝒜 Y/𝒜 X)^2*∑ b∈B,∑ c∈B.erase b,
        aO X G m (fun _=>b)^2*aO X G m (fun _=>c)^2))=
      (fun m=>(𝒜 Y/𝒜 X)*(W m*detector X B m)+
        (𝒜 Y/𝒜 X)^2*(∑ b∈B,∑ c∈B.erase b,
          W m*aO X G m (fun _=>b)^2*aO X G m (fun _=>c)^2)):=by
    funext m
    have hs:(∑ b∈B,∑ c∈B.erase b,
        W m*aO X G m (fun _=>b)^2*aO X G m (fun _=>c)^2)=
        W m*(∑ b∈B,∑ c∈B.erase b,
          aO X G m (fun _=>b)^2*aO X G m (fun _=>c)^2):=by
      simp only [𝒦,mul_assoc]
    rw [hs]
    ring
  rw [he,T9,kJ,kJ,
    iW] at hh
  simpa only [iW] using hh
theorem tK {lam:ℝ} (c8:0≤lam) :
    Tendsto (fun X:ℕ=>𝒜 (2*X+2*aD lam X)/𝒜 X) atTop (𝓝 1):=by
  have hlog:Tendsto (fun X:ℕ=>𝒜 (X:ℝ)) atTop atTop :=
    𝒸.comp tendsto_natCast_atTop_atTop
  have hinv:Tendsto (fun X:ℕ=>(𝒜 (X:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hH:Tendsto (fun X:ℕ=>(aD lam X:ℝ)/(X:ℝ)) atTop (𝓝 0):=by
    have U5:Tendsto (fun X:ℕ=>𝒜 (X:ℝ)/(X:ℝ)) atTop (𝓝 0) :=
      𝖃.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    apply squeeze_zero' (Eventually.of_forall (fun X=>div_nonneg (𝒲 _) (𝒲 _)))
    · filter_upwards [eventually_ge_atTop 2] with X hX
      exact div_le_div_of_nonneg_right (kF c8 hX) (𝒲 X)
    · simpa only [mul_div_assoc,mul_zero] using U5.const_mul lam
  have harg:Tendsto (fun X:ℕ=>2+2*(aD lam X:ℝ)/(X:ℝ)) atTop (𝓝 2):=by
    simpa only [mul_zero,add_zero,mul_div_assoc] using tendsto_const_nhds.add (hH.const_mul 2)
  have hh:=((Real.continuousAt_log (by norm_num:(2:ℝ)≠0)).tendsto.comp harg).mul hinv
  have hh':=(tendsto_const_nhds (x:=(1:ℝ))).add hh
  simp only [mul_zero,add_zero] at hh'
  apply hh'.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hXP:0<(X:ℝ):=by exact_mod_cast (show 0<X by omega)
  have hL:=b9 hX
  have hA:0<2+2*(aD lam X:ℝ)/(X:ℝ):=by positivity
  have he:(2*(X:ℝ)+2*aD lam X)=(X:ℝ)*(2+2*(aD lam X:ℝ)/(X:ℝ)):=by
    field_simp
  simp only [𝓅]
  rw [he,𝖎 hXP.ne' hA.ne',add_div,div_self hL.ne']
  rfl
theorem w5 {tau:ℝ} (iJ:0<tau) :
    ∃ f:(Fin 1 → ℝ) → ℝ,ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f⊆aP 1 tau ∧ (∀ v,0≤f v) ∧ (∫ v,f v)=1:=by
  have hopen:IsOpen (aP 1 tau):=by
    have he:aP 1 tau=(fun v:Fin 1 → ℝ=>v 0) ⁻¹' Ioo 0 tau:=by
      ext v
      simp [aP,qB,Fin.forall_fin_one]
    rw [he]
    exact isOpen_Ioo.preimage (continuous_apply 0)
  have hmem:(fun _:Fin 1=>tau/2)∈aP 1 tau:=by
    simp only [aP,𝕊,qB,Fin.sum_univ_one]
    constructor
    · intro i; positivity
    · linarith
  obtain ⟨f,hs,hc,hf,h01,h1⟩:=exists_contDiff_tsupport_subset (n:=(⊤:ℕ∞)) (hopen.mem_nhds hmem)
  have hn:∀ v,0≤f v:=fun v=>(h01 (ą v)).1
  let A:=∫ v,f v
  have hA:0<A:=integral_pos_of_integrable_nonneg_nonzero hf.continuous
    (hf.continuous.integrable_of_hasCompactSupport hc) hn (by rw [h1]; norm_num)
  let g:=fun v=>f v/A
  have hgc:HasCompactSupport g:=hc.comp_left (g:=fun x:ℝ=>x/A) (by simp)
  have hgs:tsupport g⊆aP 1 tau :=
    (tsupport_comp_subset (g:=fun x:ℝ=>x/A) (by simp) f).trans hs
  refine ⟨g,hf.div_const A,hgc,hgs,fun v=>div_nonneg (hn v) hA.le,?_⟩
  rw [show g=(fun v=>f v/A) from rfl,integral_div]
  exact div_self hA.ne'
theorem MA {tau:ℝ} (iJ:0<tau) :
    ∃ f:(Fin 1 → ℝ) → ℝ,ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f⊆aP 1 tau ∧
      eo (aE tau f) tau ∧
      ContDiff ℝ ∞ (aE tau f) ∧
      HasCompactSupport (aE tau f) ∧
      aE tau f 0=1:=by
  obtain ⟨f,hf,hc,hs,_hn,h1⟩:=w5 iJ
  refine ⟨f,hf,hc,hs,jA tau f hs,
    gN tau f hc hf,f7 tau f hc,?_⟩
  rw [fF tau f hs 0 (fun _=>le_rfl)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,h1]
  intro v hv
  by_contra hne
  apply hv
  intro i
  exact (hs (subset_tsupport f hne)).1 i |>.le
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
theorem Kr {s K:ℕ} {lam:ℝ} (c8:0<lam)
    (a:ℕ → Fin s → ℕ)
    (ha:∀ᶠ X:ℕ in atTop,∀ j,a X j≤K*aD lam X) (c:ℂ) :
    Tendsto (fun X:ℕ =>
      (∑ u∈aW (h:=aD lam X) (fun j=>(a X j:ℤ)),
        (g9 (𝒝.image (cw (fun j=>(a X j:ℤ)) u)):ℂ)*c)/
        (𝒜 X:ℂ)^s) atTop (𝓝 ((lam:ℂ)^s*c)):=by
  classical
  let H:=aD lam
  let az:=fun X j=>(a X j:ℤ)
  have hL:∀ᶠ X:ℕ in atTop,0<𝒜 X:=by
    filter_upwards [eventually_ge_atTop 2] with X hX
    exact b9 hX
  have hHL:=oP c8.le
  have Uv:Tendsto (fun X=>i9 (h:=H X) (az X)) atTop (𝓝 1):=by
    apply p9 s (K:=K+1) (by omega) H az (lH c8)
    filter_upwards [ha] with X hX
    exact wM (a X) hX
  have hh:=((𝓼.continuousAt.tendsto.comp hHL).pow s).mul
    (𝓼.continuousAt.tendsto.comp Uv)
  have hh':=hh.mul_const c
  simp only [𝕜,mul_one] at hh'
  apply hh'.congr'
  filter_upwards [hL,(lH c8).eventually_ge_atTop 1] with X Qg Uh
  have Ww:((H X:ℕ):ℂ)≠0:=by exact_mod_cast (show H X≠0 by dsimp [H]; omega)
  have Xc:(𝒜 X:ℂ)≠0:=by exact_mod_cast ne_of_gt Qg
  change (((H X:ℝ)/(𝒜 X):ℝ):ℂ)^s * (i9 (h:=H X) (az X):ℂ)*c = _
  simp only [←𝓛,←𝓉,i9, 𝔁,𝓷,𝓀]
  dsimp only [az,H]
  dsimp only [H] at Ww
  rw [div_pow]
  field_simp [Ww]
theorem R5 {s h:ℕ} (a:Fin (s+1) → ℕ) (u:Fin (s+1) → Fin h)
    (hu:u∈aW (fun j=>(a j:ℤ))) :
    (fun j:Fin s=>u j.castSucc)∈aW (fun j:Fin s=>(a j.castSucc:ℤ)):=by
  classical
  simp only [aW,𝒞,𝒥,true_and] at hu ⊢
  exact hu.comp (Fin.castSucc_injective s)
theorem LG {n s h:ℕ} (p:Fin n → Fin s)
    (a:Fin (s+1) → ℕ) (u:Fin (s+1) → Fin h)
    (hu:u∈aW (fun j=>(a j:ℤ))) (i:Fin n) :
    cW p (fun j=>a j.castSucc) (fun j=>u j.castSucc) i≠
      a (Fin.last s)+(u (Fin.last s):ℕ):=by
  intro he
  have hj:cw (fun j=>(a j:ℤ)) u (p i).castSucc=
      cw (fun j=>(a j:ℤ)) u (Fin.last s):=by
    dsimp only [cW] at he
    dsimp only [cw]
    exact_mod_cast he
  have hi:=(𝒞.mp hu).2 hj
  exact Fin.castSucc_ne_last (p i) hi
theorem D8 {n s h:ℕ} (p:Fin n → Fin s)
    (hp:𝓨 p) (a:Fin (s+1) → ℕ) (u:Fin (s+1) → Fin h) :
    insert ((a (Fin.last s)+(u (Fin.last s):ℕ):ℕ):ℤ)
      (𝒝.image fun i=>(cW p (fun j=>a j.castSucc)
        (fun j=>u j.castSucc) i:ℤ))=
      𝒝.image (cw (fun j=>(a j:ℤ)) u):=by
  classical
  rw [z6 p hp]
  ext x
  simp only [𝕇,𝒱,𝒥,true_and]
  constructor
  · rintro (rfl | ⟨j,rfl⟩)
    · exact ⟨Fin.last s,by simp only [cw,𝓣]⟩
    · exact ⟨j.castSucc,rfl⟩
  · rintro ⟨j,rfl⟩
    cases j using Fin.lastCases with
    | last=>left; simp only [cw,𝓣]
    | cast j=>exact Or.inr ⟨j,rfl⟩
theorem wN (k6:dQ) {n s K:ℕ}
    {lam:ℝ} (c8:0<lam) (p:Fin n → Fin s) (hp:𝓨 p)
    (a:ℕ → Fin (s+1) → ℕ)
    (ha:∀ᶠ X:ℕ in atTop,∀ j,a X j≤K*aD lam X)
    (F:(Fin n → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (jZ:rho<1/2) (cD:eo F rho)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)))
    (M:ℝ) (hM:0≤M) (hbound:∀ v,(∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X:ℕ=>∑ u∈aW (h:=aD lam X) (fun j=>(a X j:ℤ)),
      (average X (fun m=>aO X F m
        (cW p (fun j=>a X j.castSucc) (fun j=>u j.castSucc))*
        theta (m+(a X (Fin.last s)+(u (Fin.last s):ℕ)))):ℂ)/(𝒜 X:ℂ)) atTop
      (𝓝 ((lam:ℂ)^(s+1)*dD
        (bU (aR (Fin n))
          (fun v=>(F v.ofLp:ℂ)) hF hFs) (dM (fun i=>((p i).val:ℤ))))):=by
  classical
  let B:=dM (fun i=>((p i).val:ℤ))
  let c:=dD (bU (aR (Fin n))
    (fun v=>(F v.ofLp:ℂ)) hF hFs) B
  let H:=aD lam
  let az:=fun X j=>(a X j:ℤ)
  let f:=fun X (u:Fin (s+1) → Fin (H X)) =>
    (average X (fun m=>aO X F m
      (cW p (fun j=>a X j.castSucc) (fun j=>u j.castSucc))*
      theta (m+(a X (Fin.last s)+(u (Fin.last s):ℕ)))):ℂ)/(𝒜 X:ℂ)
  let g:=fun X (u:Fin (s+1) → Fin (H X)) =>
    (g9 (𝒝.image (cw (az X) u)):ℂ)*c
  have hD:(0:ℝ)<(K+1:ℕ)*lam:=mul_pos (by positivity) c8
  have hH:∀ᶠ X:ℕ in atTop,(((K+1)*H X:ℕ):ℝ)≤((K+1:ℕ):ℝ)*lam*(𝒜 X)^(1:ℝ):=by
    filter_upwards [eventually_ge_atTop 2] with X hX
    simpa only [𝔃,𝓩,mul_assoc] using
      mul_le_mul_of_nonneg_left (kF c8.le hX) (𝒲 (K+1))
  obtain ⟨E,hE,herr⟩:=zV k6 F rho i7 jZ cD
    hF hFs M hM hbound B (Dr _) s 2 (by omega)
    (qg p hp) (fun X=>(K+1)*H X) hD hH
  have hL:∀ᶠ X:ℕ in atTop,0<𝒜 X:=by
    filter_upwards [eventually_ge_atTop 2] with X hX
    exact b9 hX
  have TU:∀ᶠ X in atTop,∀ u∈aW (az X),
      ‖(𝒜 X:ℂ)^(s+1)*f X u-g X u‖≤E X:=by
    filter_upwards [herr,ha,hL,n5 c8.le (2*(K+1))]
      with X hX haX Qg TJ
    intro u hu
    have hb (j:Fin (s+1)):a X j+(u j:ℕ)≤(K+1)*H X:=by
      have hi:=(u j).isLt
      have hh:=haX j
      dsimp [H] at hi
      dsimp [H]
      rw [Ĵ,one_mul]
      omega
    have hz:=hX (cW p (fun j=>a X j.castSucc) (fun j=>u j.castSucc))
      (xT p _ _ (R5 (a X) u hu))
      (a X (Fin.last s)+(u (Fin.last s):ℕ)) (hb (Fin.last s))
      (LG p (a X) u hu) ((K+1)*H X)
      (fun i=>hb (p i).castSucc) (hb (Fin.last s))
      (by simpa only [ĭ] using TJ)
    rw [D8 p hp] at hz
    have Xc:(𝒜 X:ℂ)≠0:=by exact_mod_cast ne_of_gt Qg
    convert hz using 1
    dsimp [f,g,c,az]
    congr 1
    rw [pow_succ]
    field_simp
  have he:=sI (s+1) H az (fun X=>𝒜 X) E lam f g
    hL (oP c8.le) hE TU
  have hmain:Tendsto (fun X=>(∑ u∈aW (az X),g X u)/(𝒜 X:ℂ)^(s+1))
      atTop (𝓝 ((lam:ℂ)^(s+1)*c)):=by
    simpa only [g,az,H,←𝓛] using Kr c8 a ha c
  have hh:=he.add hmain
  simp only [sub_add_cancel,zero_add] at hh
  exact hh
noncomputable def iF {ι:Type*} [Fintype ι] (r:Setoid ι) :
    ι → Fin (𝒣 (Quotient r)) :=
  fun i=>𝓵 (Quotient r) (Quotient.mk r i)
theorem k4 {ι:Type*} [Fintype ι] (r:Setoid ι) :
    𝓨 (iF r):=by
  intro j
  obtain ⟨i,hi⟩:=Quotient.mk_surjective ((𝓵 (Quotient r)).symm j)
  refine ⟨i,?_⟩
  simp only [iF,hi,Equiv.apply_symm_apply]
theorem j5 {n:ℕ} (r:Setoid (Fin n)) (h a:ℕ)
    (b:{b // b∈eW (α:=Fin h) r}) :
    cW (iF r) (fun _=>a)
      (jF r h a b).val=(fun i=>a+(b.val i:ℕ)):=by
  funext i
  simp only [cW,iF,Mz,Equiv.symm_apply_apply]
  rfl
theorem Jp {n:ℕ} (r:Setoid (Fin n)) (h a X:ℕ)
    (F:(Fin n → ℝ) → ℝ) :
    (∑ b∈eW (α:=Fin h) r,
      (average X (fun m=>aO X F m (fun i=>a+(b i:ℕ))):ℂ))=
    ∑ u∈aW (s:=𝒣 (Quotient r)) (h:=h) (fun _=>(a:ℤ)),
      (average X (fun m=>aO X F m (cW (iF r) (fun _=>a) u)):ℂ):=by
  classical
  conv_lhs=>rw [←𝒿]
  conv_rhs=>rw [←𝒿]
  apply 𝓙 (jF r h a)
  intro b
  rw [j5]
theorem N5 {n K:ℕ} {lam:ℝ} (c8:0<lam)
    (r:Setoid (Fin (n+1))) (a:ℕ → ℕ)
    (ha:∀ᶠ X:ℕ in atTop,a X≤K*aD lam X)
    (F:(Fin (n+1) → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (qG:rho<1) (cD:eo F rho)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)))
    (M:ℝ) (hM:0≤M) (hbound:∀ v,(∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X:ℕ=>∑ b∈eW (α:=Fin (aD lam X)) r,
      (average X (fun m=>aO X F m (fun i=>a X+(b i:ℕ))):ℂ)) atTop
      (𝓝 ((lam:ℂ)^𝒣 (Quotient r)*dD
        (bU (aR (Fin (n+1)))
          (fun v=>(F v.ofLp:ℂ)) hF hFs)
        (dM (fun i=>(bT r i:ℤ))))):=by
  have hh:=tJ c8 (iF r) (k4 r)
    (fun X _=>a X) (ha.mono (fun _ h _=>h)) F rho i7 qG cD hF hFs M hM hbound
  have he:(fun X:ℕ=>∑ b∈eW (α:=Fin (aD lam X)) r,
      (average X (fun m=>aO X F m (fun i=>a X+(b i:ℕ))):ℂ))=
      (fun X:ℕ=>∑ u∈aW (h:=aD lam X) (fun _=>(a X:ℤ)),
        (average X (fun m=>aO X F m (cW (iF r) (fun _=>a X) u)):ℂ)):=by
    funext X
    exact Jp r _ _ _ F
  rw [he]
  exact hh
theorem Bh {n K:ℕ} {lam:ℝ} (c8:0<lam)
    (a:ℕ → ℕ) (ha:∀ᶠ X:ℕ in atTop,a X≤K*aD lam X)
    (F:(Fin (n+1) → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (qG:rho<1) (cD:eo F rho)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)))
    (M:ℝ) (hM:0≤M) (hbound:∀ v,(∀ i,0≤v i) → |F v|≤M)
    (k:Setoid (Fin (n+1)) → ℂ) :
    Tendsto (fun X:ℕ=>∑ b:Fin (n+1) → Fin (aD lam X),
      k (Setoid.ker b)*(average X (fun m=>aO X F m (fun i=>a X+(b i:ℕ))):ℂ)) atTop
      (𝓝 (∑ r:Setoid (Fin (n+1)),k r*((lam:ℂ)^𝒣 (Quotient r)*dD
        (bU (aR (Fin (n+1)))
          (fun v=>(F v.ofLp:ℂ)) hF hFs)
        (dM (fun i=>(bT r i:ℤ)))))):=by
  classical
  have hh:=tendsto_finsetSum 𝒝 (fun r _ =>
    (N5 c8 r a ha F rho i7 qG cD hF hFs M hM hbound).const_mul (k r))
  apply hh.congr'
  exact Eventually.of_forall (fun X=>by
    dsimp only
    calc
      (∑ r:Setoid (Fin (n+1)),k r*∑ b∈eW (α:=Fin (aD lam X)) r,
        (average X (fun m=>aO X F m (fun i=>a X+(b i:ℕ))):ℂ)) =
        ∑ r:Setoid (Fin (n+1)),∑ b∈eW (α:=Fin (aD lam X)) r,
          k (Setoid.ker b)*(average X (fun m=>aO X F m (fun i=>a X+(b i:ℕ))):ℂ):=by
        apply 𝒡 rfl
        intro r _
        rw [𝒦]
        apply 𝒡 rfl
        intro b hb
        rw [(nL r b).mp hb]
      _ = _:=Dx _
    apply 𝒡 (by ext b; simp)
    intro b _
    rfl)
def bR {n:ℕ} (e:Equiv.Perm (Fin n)):Fin (n+n) → Fin n:=Fin.append id e
theorem wO {n:ℕ} (e:Equiv.Perm (Fin n)) (r:Fin n) {K:Type*} [AddCommMonoid K]
    (w:Fin (n+n) → K) :
    (∑ i∈𝒝.filter (fun i=>bR e i=r),w i)=w (r.castAdd n)+w ((e.symm r).natAdd n):=by
  classical
  rw [𝒺,Fin.sum_univ_add]
  simp [bR,←Equiv.eq_symm_apply]
@[simp] theorem vh {n:ℕ} (e:Equiv.Perm (Fin n)) (r:Fin n) :
    (𝒝.filter fun i=>bR e i=r).card=2:=by
  simpa using wO e r (fun _=>(1:ℕ))
theorem qM {n:ℕ} (e:Equiv.Perm (Fin n)) (r:Fin n) :
    @Finset.filter (Fin (n+n)) (fun i=>bR e i=r)
      (fun _=>Classical.propDecidable _) 𝒝 =
      𝒝.filter (fun i=>bR e i=r):=by
  ext i
  simp only [𝒞,𝒥,true_and]
theorem OD {n:ℕ} (e:Equiv.Perm (Fin n)) (w:Fin (n+n) → ℂ) :
    gJ (cP (bR e) 𝒝) w =
      (∏ i,w i)*(∏ i:Fin n,(w (i.castAdd n)+w ((e.symm i).natAdd n))⁻¹):=by
  rw [u7 (bR e) 𝒝 (fun i=>𝒥 _) (by
    intro r _
    rw [qM,vh])]
  simp only [qM,vh,Finset.filter_true,
    wO]
noncomputable def l7 {n:ℕ} (e:Equiv.Perm (Fin n)) (i:Fin n):EuclideanSpace ℝ (Fin (n+n)) :=
  EuclideanSpace.single (i.castAdd n) 1+EuclideanSpace.single ((e.symm i).natAdd n) 1
theorem BL {n:ℕ} (e:Equiv.Perm (Fin n)) (i:Fin n) (u:EuclideanSpace ℝ (Fin (n+n))) :
    cO (aR (Fin (n+n))) (l7 e i) u =
      cV (u (i.castAdd n))+cV (u ((e.symm i).natAdd n)):=by
  unfold l7
  simp only [cO,map_add,inner_add_right,Complex.ofReal_add,
    oq]
  simp [cV,EuclideanSpace.inner_single_right]
  ring
theorem P7 {n:ℕ} (e:Equiv.Perm (Fin n)) (i:Fin n) :
    0<aR (Fin (n+n)) (l7 e i):=by
  have h:=congrArg Ī (BL e i 0)
  simp only [Er,ċ,Qj] at h
  rw [h]
  norm_num
theorem qN {n:ℕ} (e:Equiv.Perm (Fin n)) (y:Fin n → ℝ) :
    (jt (l7 e) y).ofLp=Fin.append y (y ∘ e):=by
  classical
  ext i
  cases i using Fin.addCases with
  | left i=>simp [jt,l7,WithLp.ofLp_sum,𝔩,
      smul_eq_mul,Pi.single_apply,𝒻,z4]
  | right i =>
    have he (x:Fin n):i=e.symm x ↔ x=e i:=by
      constructor
      · intro h; rw [h]; simp
      · intro h; rw [h]; simp
    simp [jt,l7,WithLp.ofLp_sum,𝔩,
      smul_eq_mul,Pi.single_apply,𝒻,NV,he]
theorem xW {n:ℕ} (e:Equiv.Perm (Fin n))
    (F:EuclideanSpace ℝ (Fin (n+n)) → ℂ) (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) :
    dD (bU (aR (Fin (n+n))) F hF hFs)
      (cP (bR e) 𝒝) =
      ∫ y,dL (e9 (Fin (n+n))) F (jt (l7 e) y)
        ∂c9 (Fin n):=by
  rw [←pD (aR (Fin (n+n)))
    (e9 (Fin (n+n))) F hF hFs (l7 e) (P7 e)]
  unfold dD
  apply integral_congr_ae
  filter_upwards [] with u
  rw [eD,OD,lD]
  simp only [BL,mul_assoc]
theorem z8 {n:ℕ} (e:Equiv.Perm (Fin n)) {tau:ℝ}
    (f:(Fin n → ℝ) → ℝ) (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f)
    (hsupp:tsupport f ⊆ aP n tau) (hsym:g3 f)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin (n+n)) =>
      (aE (tau+tau) (aY f f) v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin (n+n)) =>
      (aE (tau+tau) (aY f f) v.ofLp:ℂ))) :
    dD (bU (aR (Fin (n+n)))
      (fun v=>(aE (tau+tau) (aY f f) v.ofLp:ℂ)) hF hFs)
      (cP (bR e) 𝒝) = (fG f:ℂ):=by
  rw [xW]
  have he:(∫ y,dL (e9 (Fin (n+n)))
      (fun v:EuclideanSpace ℝ (Fin (n+n)) =>
        (aE (tau+tau) (aY f f) v.ofLp:ℂ)) (jt (l7 e) y)
      ∂c9 (Fin n)) =
      ∫ y,(f y^2:ℂ) ∂c9 (Fin n):=by
    apply integral_congr_ae
    rw [jh]
    filter_upwards [ae_restrict_mem (MeasurableSet.pi 𝕪 (fun _ _=>measurableSet_Ioi))] with y hy
    rw [m7 (tau+tau) (aY f f)
      (bF f f hf hf) (bZ f f hfs hfs)
      (d9 f f hsupp hsupp)]
    · rw [qN,jN,hsym,pow_two]
      simp only [𝒾]
    · intro i
      rw [qN]
      cases i using Fin.addCases with
      | left i=>simpa using (hy i (𝔐 i)).le
      | right i=>simpa using (hy (e i) (𝔐 (e i))).le
  rw [he]
  simp_rw [←𝓷]
  rw [integral_complex_ofReal,jh]
  congr 1
  unfold fG
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hfz:f y=0:=by
    by_contra hne
    exact hy (fun i _=>(hsupp (subset_tsupport f hne)).1 i)
  simp [hfz]
def Ri {ι α:Type*} (e:Equiv.Perm ι):(ι → α) ≃ (ι → α) where
  toFun f:=f ∘ e
  invFun f:=f ∘ e.symm
  left_inv f:=by funext i; simp
  right_inv f:=by funext i; simp
theorem oQ {n:ℕ} {α:Type*}
    (a b:Fin n → α) (hb:𝒢 b)
    (hab:𝒳 a=𝒳 b):∃ e:Equiv.Perm (Fin n),b=a ∘ e:=by
  classical
  have hs:∀ i,∃ j,a j=b i:=by
    intro i
    have:b i ∈ 𝒳 a:=hab.symm ▸ ą i
    exact this
  choose e he using hs
  have hei:𝒢 e:=by
    intro i j hij
    apply hb
    rw [←he i,←he j,hij]
  exact ⟨Equiv.ofBijective e ⟨hei,Finite.surjective_of_injective hei⟩,by funext i; exact (he i).symm⟩
noncomputable def cE {n:ℕ} (X h a:ℕ)
    (F:(Fin n → ℝ) → ℝ) (k:Setoid (Fin n) → ℝ) (m:ℕ):ℝ :=
  ∑ b:Fin n → Fin h,k (Setoid.ker b)*aO X F m (fun i=>a+(b i:ℕ))
noncomputable def bC {n p:ℕ}
    (k:Setoid (Fin n) → ℝ) (l:Setoid (Fin p) → ℝ):Setoid (Fin (n+p)) → ℝ :=
  fun r=>k (Setoid.comap (Fin.castAdd p) r)*l (Setoid.comap (Fin.natAdd n) r)
@[simp] theorem Dz {n p:ℕ} {α:Type*}
    (b:Fin n → α) (c:Fin p → α) :
    Setoid.comap (Fin.castAdd p) (Setoid.ker (Fin.append b c))=Setoid.ker b:=by
  apply Setoid.ext
  intro i j
  change Fin.append b c (i.castAdd p)=Fin.append b c (j.castAdd p) ↔ b i=b j
  simp only [Fin.append_left]
@[simp] theorem Bj {n p:ℕ} {α:Type*}
    (b:Fin n → α) (c:Fin p → α) :
    Setoid.comap (Fin.natAdd n) (Setoid.ker (Fin.append b c))=Setoid.ker c:=by
  apply Setoid.ext
  intro i j
  change Fin.append b c (i.natAdd n)=Fin.append b c (j.natAdd n) ↔ c i=c j
  simp only [Fin.append_right]
theorem zC {n p:ℕ} (X h a m:ℕ)
    (F:(Fin n → ℝ) → ℝ) (G:(Fin p → ℝ) → ℝ)
    (k:Setoid (Fin n) → ℝ) (l:Setoid (Fin p) → ℝ) :
    cE X h a F k m * cE X h a G l m =
    cE X h a (aY F G) (bC k l) m:=by
  classical
  unfold cE
  rw [𝔂,←𝔏]
  apply 𝔌 (Fin.appendEquiv n p)
  · intro bc; simp
  intro bc _
  rw [show (Fin.appendEquiv n p) bc=Fin.append bc.1 bc.2 from rfl]
  simp only [bC,Dz,Bj]
  have he:(fun i=>a+((Fin.append bc.1 bc.2 i :Fin h):ℕ))=
      Fin.append (fun i=>a+(bc.1 i:ℕ)) (fun i=>a+(bc.2 i:ℕ)):=by
    funext i
    cases i using Fin.addCases <;> simp
  rw [he,zj]
  ring
theorem OE (X h a:ℕ) {n:ℕ}
    (F:(Fin n → ℝ) → ℝ) (k:Setoid (Fin n) → ℝ) :
    average X (cE X h a F k)=
    ∑ b:Fin n → Fin h,k (Setoid.ker b)*average X (fun m=>aO X F m (fun i=>a+(b i:ℕ))):=by
  unfold cE
  rw [iW]
  simp only [kJ]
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
theorem H7 {n K:ℕ} {lam:ℝ} (c8:0<lam)
    (a:ℕ → ℕ) (ha:∀ᶠ X:ℕ in atTop,a X≤K*aD lam X)
    (F:(Fin (n+1) → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (qG:rho<1) (cD:eo F rho)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)))
    (M:ℝ) (hM:0≤M) (hbound:∀ v,(∀ i,0≤v i) → |F v|≤M)
    (k:Setoid (Fin (n+1)) → ℝ) :
    Tendsto (fun X:ℕ=>(average X (cE X (aD lam X) (a X) F k):ℂ)) atTop
      (𝓝 (∑ r:Setoid (Fin (n+1)),(k r:ℂ)*((lam:ℂ)^𝒣 (Quotient r)*dD
        (bU (aR (Fin (n+1)))
          (fun v=>(F v.ofLp:ℂ)) hF hFs)
        (dM (fun i=>(bT r i:ℤ)))))):=by
  simpa only [OE,𝓉,𝒾] using
    Bh c8 a ha F rho i7 qG cD hF hFs M hM hbound
      (fun r=>(k r:ℂ))
theorem average_const {X:ℕ} (hX:X≠0) (c:ℝ):average X (fun _=>c)=c:=by
  unfold average
  simp only [𝓂,ı,nsmul_eq_mul]
  rw [show 2*X-X=X by omega]
  simp [hX]
@[simp] theorem Rj (X h a m:ℕ)
    (F:(Fin 0 → ℝ) → ℝ) (k:Setoid (Fin 0) → ℝ) :
    cE X h a F k m=k ⊥*F 0:=by
  unfold cE
  simp only [Et]
  have he (b:Fin 0 → Fin h):Setoid.ker b=⊥:=by
    apply Setoid.ext
    intro i
    exact Fin.elim0 i
  simp only [he,𝓂,𝓁,𝕮,𝓆,pow_zero,one_nsmul]
theorem Cj {n K:ℕ} {lam:ℝ} (c8:0<lam)
    (a:ℕ → ℕ) (ha:∀ᶠ X:ℕ in atTop,a X≤K*aD lam X)
    (F:(Fin n → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (qG:rho<1) (cD:eo F rho)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F)
    (k:Setoid (Fin n) → ℝ) :
    ∃ c:ℝ,Tendsto (fun X:ℕ=>average X (cE X (aD lam X) (a X) F k))
      atTop (𝓝 c):=by
  cases n with
  | zero =>
    refine ⟨k ⊥*F 0,?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with X hX
    have he:cE X (aD lam X) (a X) F k=(fun _=>k ⊥*F 0) :=
      funext (fun m=>Rj X _ _ m F k)
    rw [he,average_const (by omega:X≠0)]
  | succ n =>
    have hc:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)) :=
      (hF.comp_isClosedEmbedding (EuclideanSpace.equiv (Fin (n+1)) ℝ).toHomeomorph.isClosedEmbedding).comp_left
        𝒹
    have hs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)) :=
      𝔆.contDiff.comp (hFs.comp (EuclideanSpace.equiv (Fin (n+1)) ℝ).contDiff)
    obtain ⟨M,hM⟩:=hFs.continuous.bounded_above_of_compact_support hF
    have hM0:0≤M:=(norm_nonneg (F 0)).trans (hM 0)
    have hh:=H7 c8 a ha F rho i7 qG cD hc hs M hM0
      (fun v _=>by simpa only [𝒭] using hM v) k
    exact ⟨_,𝓬.continuousAt.tendsto.comp hh⟩
theorem eo.tensor {n p:ℕ} {F:(Fin n → ℝ) → ℝ} {G:(Fin p → ℝ) → ℝ}
    {a b:ℝ} (hF:eo F a) (hG:eo G b) :
    eo (aY F G) (a+b):=by
  intro v hv hsum
  unfold aY
  rw [Fin.sum_univ_add] at hsum
  by_cases hf:a<∑ i:Fin n,v (i.castAdd p)
  · rw [hF _ (fun i=>hv (i.castAdd p)) hf,zero_mul]
  · rw [hG _ (fun i=>hv (i.natAdd n)) (by linarith),mul_zero]
theorem DA {n K:ℕ} {lam:ℝ} (c8:0<lam)
    (a:ℕ → ℕ) (ha:∀ᶠ X:ℕ in atTop,a X≤K*aD lam X)
    (F:(Fin n → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (Yt:4*rho<1) (cD:eo F rho)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F)
    (k:Setoid (Fin n) → ℝ) :
    ∃ c:ℝ,Tendsto (fun X:ℕ=>average X
      (fun m=>cE X (aD lam X) (a X) F k m^4)) atTop (𝓝 c):=by
  let F2:=aY F F
  let k2:=bC k k
  have hc2:=bF F F hF hF
  have hs2:=bZ F F hFs hFs
  obtain ⟨c,hc⟩:=Cj c8 a ha (aY F2 F2)
    ((rho+rho)+(rho+rho)) (by positivity) (by linarith)
    ((cD.tensor cD).tensor (cD.tensor cD))
    (bF F2 F2 hc2 hc2) (bZ F2 F2 hs2 hs2)
    (bC k2 k2)
  refine ⟨c,?_⟩
  convert hc using 1
  ext X
  congr 1
  funext m
  rw [←zC,←zC]
  ring
theorem QH {α:Type*} (S:Finset α) (f:α → ℝ) :
    (∑ i∈S,f i)^4≤(S.card:ℝ)^3*∑ i∈S,f i^4:=by
  have h1:=sq_sum_le_card_mul_sum_sq (s:=S) (f:=f)
  have h2:=sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun i=>f i^2)
  have h3:=mul_self_le_mul_self (sq_nonneg (∑ i∈S,f i)) h1
  have h4:=mul_le_mul_of_nonneg_left h2 (sq_nonneg (S.card:ℝ))
  simp only [←pow_mul] at h3 h4
  nlinarith only [h3,h4]
noncomputable def aF (n:ℕ) (r:Setoid (Fin n)):ℝ :=
  if r=⊥ then (n.factorial:ℝ)⁻¹ else 0
noncomputable def lQ (tau lam:ℝ) (k:ℕ)
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ) (X m:ℕ):ℝ :=
  ∑ j:Fin (k+1),cE X (aD lam X) (aD lam X+1)
    (aE tau (f j)) (aF j) m
theorem nS {lam:ℝ} (c8:0<lam) :
    ∀ᶠ X:ℕ in atTop,aD lam X+1≤2*aD lam X:=by
  filter_upwards [(lH c8).eventually_ge_atTop 1] with X hX
  omega
theorem ME {α:Type*} [Fintype α]
    (f:α → ℕ → ℕ → ℝ)
    (h:∀ j,∃ c:ℝ,Tendsto (fun X=>average X (fun m=>f j X m^4)) atTop (𝓝 c)) :
    ∃ M:ℝ,0<M ∧ ∀ᶠ X:ℕ in atTop,
      average X (fun m=>(∑ j,f j X m)^4)≤M:=by
  classical
  choose c hc using h
  let C:=(𝒣 α:ℝ)^3*∑ j,c j
  have ht:Tendsto (fun X=>(𝒣 α:ℝ)^3*∑ j,average X (fun m=>f j X m^4))
      atTop (𝓝 C):=(tendsto_finsetSum 𝒝 (fun j _=>hc j)).const_mul _
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [(tendsto_order.mp ht).2 (|C|+1) (by linarith [le_abs_self C])] with X hX
  apply le_trans ?_ hX.le
  calc
    _ ≤ average X (fun m=>(𝒣 α:ℝ)^3*∑ j,f j X m^4) :=
      Rh _ _ (fun m _=>by
        simpa only [𝓁] using
          (QH 𝒝 (fun j=>f j X m)))
    _ = _:=by rw [kJ,iW]
theorem Jq {tau lam:ℝ} {k:ℕ}
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ) (hf:dN tau k f)
    (iJ:0≤tau) (Uw:4*tau<1) (c8:0<lam) :
    ∃ M:ℝ,0<M ∧ ∀ᶠ X:ℕ in atTop,
      average X (fun m=>lQ tau lam k f X m^4)≤M:=by
  apply ME
  intro j
  have hfj:=hf.2.1 j (by omega:(j:ℕ)≤k)
  exact DA c8 (fun X=>aD lam X+1)
    (nS c8) (aE tau (f j)) tau iJ Uw
    (jA tau (f j) hfj.2.2.1)
    (f7 tau (f j) hfj.2.1)
    (gN tau (f j) hfj.2.1 hfj.1) (aF j)
noncomputable def dG {n:ℕ} (e:Equiv.Perm (Fin n)):Setoid (Fin (n+n)) :=
  Setoid.ker (bR e)
@[simp] theorem Ew {n:ℕ} (e:Equiv.Perm (Fin n)) :
    Setoid.comap (Fin.castAdd n) (dG e)=⊥:=by
  apply Setoid.ext
  intro i j
  change bR e (i.castAdd n)=bR e (j.castAdd n) ↔ i=j
  simp [bR]
@[simp] theorem DB {n:ℕ} (e:Equiv.Perm (Fin n)) :
    Setoid.comap (Fin.natAdd n) (dG e)=⊥:=by
  apply Setoid.ext
  intro i j
  change bR e (i.natAdd n)=bR e (j.natAdd n) ↔ i=j
  simp [bR]
theorem LI {n:ℕ}:𝒢 (@dG n):=by
  intro e f hef
  apply Equiv.ext
  intro i
  have he:(dG e) ((e i).castAdd n) (i.natAdd n):=by
    change bR e ((e i).castAdd n)=bR e (i.natAdd n)
    simp [bR]
  rw [hef] at he
  change bR f ((e i).castAdd n)=bR f (i.natAdd n) at he
  simpa [bR] using he
theorem rJ {n:ℕ} (e:Equiv.Perm (Fin n)) :
    𝒣 (Quotient (dG e))=n:=by
  have hs:𝓨 (bR e):=by
    intro j
    exact ⟨j.castAdd n,by simp [bR]⟩
  have eqv:Quotient (dG e) ≃ Fin n :=
    Setoid.quotientKerEquivOfSurjective (bR e) hs
  exact (𝖘 eqv).trans (𝓆 n)
theorem wP {α β:Type*} (f:α → β) :
    Setoid.ker f=⊥ ↔ 𝒢 f:=by
  constructor
  · intro h x y hxy
    change (Setoid.ker f) x y at hxy
    rw [h] at hxy
    exact hxy
  · intro h
    apply Setoid.ext
    intro x y
    exact h.eq_iff
theorem jS {m n:ℕ} (r:Setoid (Fin (m+n)))
    (h:Setoid.comap (Fin.castAdd n) r=⊥) :
    𝒢 (fun i:Fin m=>bT r (i.castAdd n)):=by
  apply (wP _).mp
  have he:Setoid.ker (fun i:Fin m=>bT r (i.castAdd n))=
      Setoid.comap (Fin.castAdd n) (Setoid.ker (bT r)):=rfl
  rw [he,n6,h]
theorem jO {m n:ℕ} (r:Setoid (Fin (m+n)))
    (h:Setoid.comap (Fin.natAdd m) r=⊥) :
    𝒢 (fun i:Fin n=>bT r (i.natAdd m)):=by
  apply (wP _).mp
  have he:Setoid.ker (fun i:Fin n=>bT r (i.natAdd m))=
      Setoid.comap (Fin.natAdd m) (Setoid.ker (bT r)):=rfl
  rw [he,n6,h]
theorem BT {m n:ℕ} {α:Type*} (a:Fin m → α) (b:Fin n → α)
    (ha:𝒢 a) (hb:𝒢 b) (hab:𝒳 a=𝒳 b):m=n:=by
  have e:Fin m ≃ Fin n:=(Equiv.ofInjective a ha).trans
    ((Equiv.setCongr hab).trans (Equiv.ofInjective b hb).symm)
  simpa using 𝖘 e
theorem Ez {n:ℕ} (r:Setoid (Fin (n+n)))
    (hleft:Setoid.comap (Fin.castAdd n) r=⊥)
    (hright:Setoid.comap (Fin.natAdd n) r=⊥)
    (hrange:𝒳 (fun i:Fin n=>bT r (i.castAdd n))= 𝒳 (fun i:Fin n=>bT r (i.natAdd n))) :
    ∃ e:Equiv.Perm (Fin n),r=dG e:=by
  let a:=fun i:Fin n=>bT r (i.castAdd n)
  let b:=fun i:Fin n=>bT r (i.natAdd n)
  have ha:𝒢 a:=jS r hleft
  have hb:𝒢 b:=jO r hright
  obtain ⟨e,he⟩:=oQ a b hb hrange
  refine ⟨e,?_⟩
  rw [←n6 r]
  have hf:bT r=a ∘ bR e:=by
    funext i
    cases i using Fin.addCases with
    | left i=>simp [a,bR]
    | right i=>simpa [b,bR] using congrFun he i
  rw [hf,G7 _ _ ha]
  rfl
theorem OH {n:ℕ} (e:Equiv.Perm (Fin n)) :
    j4 (dG e)=cP (bR e) 𝒝:=by
  classical
  have hi:𝒝.image (bR e)=𝒝:=by
    ext j
    simp only [𝒱,𝒥,true_and,iff_true]
    exact ⟨j.castAdd n,by simp [bR]⟩
  rw [←hi]
  unfold j4 dM
  ext S
  simp only [dK]
  have he (i j:Fin (n+n)) :
      (bT (dG e) i:ℤ)=(bT (dG e) j:ℤ) ↔
        bR e i=bR e j:=by
    change (Setoid.ker (fun x=>(bT (dG e) x:ℤ))) i j ↔
      (dG e) i j
    rw [NY]
  simp_rw [he]
theorem DG {n:ℕ} (c:ℂ) (A:Setoid (Fin (n+n)) → ℂ)
    (hzero:∀ r,r∉𝒳 (@dG n) → A r=0)
    (hvalue:∀ e:Equiv.Perm (Fin n),A (dG e)=c) :
    (∑ r,A r)=(n.factorial:ℂ)*c:=by
  classical
  calc
    _ = ∑ r∈𝒝.image (@dG n),A r:=by
      symm
      apply 𝔉 (𝔹 _)
      intro r _ hr
      apply hzero r
      rintro ⟨e,rfl⟩
      exact hr (𝔛 _ (𝒥 e))
    _ = ∑ e:Equiv.Perm (Fin n),A (dG e) := 𝕌 (fun _ _ _ _ h=>LI h)
    _ = _:=by simp [hvalue,𝕡]
theorem g6 {n:ℕ} (F:(Fin n → ℝ) → ℝ) (hF:HasCompactSupport F) :
    HasCompactSupport (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)) :=
  (hF.comp_isClosedEmbedding (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isClosedEmbedding).comp_left
    𝒹
theorem iQ {n:ℕ} (F:(Fin n → ℝ) → ℝ) (hF:ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)) :=
  𝔆.contDiff.comp (hF.comp (EuclideanSpace.equiv (Fin n) ℝ).contDiff)
noncomputable def dW {n:ℕ} (tau:ℝ) (f:(Fin n → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hs:ContDiff ℝ ∞ f) (r:Setoid (Fin n)):ℂ :=
  dD (bU (aR (Fin n))
    (fun v=>(aE tau f v.ofLp:ℂ))
    (g6 _ (f7 tau f hf))
    (iQ _ (gN tau f hf hs))) (j4 r)
theorem vk {m n:ℕ} {tau:ℝ}
    (f:(Fin m → ℝ) → ℝ) (g:(Fin n → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hg:HasCompactSupport g)
    (hfs:ContDiff ℝ ∞ f) (hgs:ContDiff ℝ ∞ g)
    (hsf:tsupport f⊆aP m tau) (hsg:tsupport g⊆aP n tau)
    (r:Setoid (Fin (m+n)))
    (hl:Setoid.comap (Fin.castAdd n) r=⊥) (hr:Setoid.comap (Fin.natAdd m) r=⊥)
    (hne:𝒳 (fun i:Fin m=>bT r (i.castAdd n))≠
      𝒳 (fun i:Fin n=>bT r (i.natAdd m))) :
    dW (tau+tau) (aY f g)
      (bF f g hf hg) (bZ f g hfs hgs) r=0:=by
  let a:=fun i:Fin m=>bT r (i.castAdd n)
  let b:=fun i:Fin n=>bT r (i.natAdd m)
  have ha:=jS r hl
  have hb:=jO r hr
  have he:Fin.append a b=bT r:=by
    funext i
    cases i using Fin.addCases <;> simp [a,b]
  have VY:j4 r=
      cP (Fin.append a b) (𝒝.image (Fin.append a b)):=by
    unfold j4 dM
    ext S
    simp only [dK,he,Ĥ]
  unfold dW
  rw [VY]
  convert mL f g hf hg hfs hgs hsf hsg a b ha hb hne
    (g6 _ (f7 _ _ (bF f g hf hg)))
    (iQ _ (gN _ _
      (bF f g hf hg) (bZ f g hfs hgs))) using 1
  congr 2
  ext x
  simp
theorem MJ {n:ℕ} {tau:ℝ}
    (f:(Fin n → ℝ) → ℝ) (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f)
    (hsf:tsupport f⊆aP n tau) (hsym:g3 f)
    (e:Equiv.Perm (Fin n)) :
    dW (tau+tau) (aY f f)
      (bF f f hf hf) (bZ f f hfs hfs) (dG e)=
      (fG f:ℂ):=by
  unfold dW
  rw [OH]
  exact z8 e f hf hfs hsf hsym _ _
theorem qW {n:ℕ} {tau:ℝ} (lam:ℝ)
    (f:(Fin n → ℝ) → ℝ) (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f)
    (hsf:tsupport f⊆aP n tau) (hsym:g3 f) :
    (∑ r:Setoid (Fin (n+n)),
      (bC (aF n) (aF n) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*dW (tau+tau) (aY f f)
          (bF f f hf hf) (bZ f f hfs hfs) r))=
      (alpha lam n*fG f:ℂ):=by
  classical
  let A:=fun r:Setoid (Fin (n+n)) =>
      (bC (aF n) (aF n) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*dW (tau+tau) (aY f f)
          (bF f f hf hf) (bZ f f hfs hfs) r)
  have hz:∀ r,r∉𝒳 (@dG n) → A r=0:=by
    intro r hr
    by_cases hl:Setoid.comap (Fin.castAdd n) r=⊥
    · by_cases hr':Setoid.comap (Fin.natAdd n) r=⊥
      · have hne:𝒳 (fun i:Fin n=>bT r (i.castAdd n))≠
            𝒳 (fun i:Fin n=>bT r (i.natAdd n)):=by
          intro he
          obtain ⟨e,rfl⟩:=Ez r hl hr' he
          exact hr ⟨e,rfl⟩
        simp only [A,vk f f hf hf hfs hfs hsf hsf r hl hr' hne,mul_zero]
      · simp only [A,bC,aF,if_neg hr',mul_zero,𝒹,zero_mul]
    · simp only [A,bC,aF,if_neg hl,zero_mul,𝒹]
  have hv:∀ e:Equiv.Perm (Fin n),A (dG e)=
      ((n.factorial:ℂ)⁻¹)^2*((lam:ℂ)^n*(fG f:ℂ)):=by
    intro e
    simp only [A,bC,Ew,DB,aF,
      ↓reduceIte,𝒾,𝔖,𝓀,
      rJ,MJ f hf hfs hsf hsym e,pow_two]
  have hh:=DG _ A hz hv
  change (∑ r,A r)=_
  rw [hh]
  have hn:(n.factorial:ℂ)≠0:=by exact_mod_cast n.factorial_ne_zero
  simp only [alpha,𝔁,𝓷,𝓀]
  field_simp
theorem rO {m n:ℕ} (hmn:m≠n) {tau:ℝ} (lam:ℝ)
    (f:(Fin m → ℝ) → ℝ) (g:(Fin n → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hg:HasCompactSupport g)
    (hfs:ContDiff ℝ ∞ f) (hgs:ContDiff ℝ ∞ g)
    (hsf:tsupport f⊆aP m tau) (hsg:tsupport g⊆aP n tau) :
    (∑ r:Setoid (Fin (m+n)),
      (bC (aF m) (aF n) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*dW (tau+tau) (aY f g)
          (bF f g hf hg) (bZ f g hfs hgs) r))=0:=by
  apply 𝔘
  intro r _
  by_cases hl:Setoid.comap (Fin.castAdd n) r=⊥
  · by_cases hr:Setoid.comap (Fin.natAdd m) r=⊥
    · have hne:𝒳 (fun i:Fin m=>bT r (i.castAdd n))≠
          𝒳 (fun i:Fin n=>bT r (i.natAdd m)):=by
        intro he
        exact hmn (BT _ _ (jS r hl)
          (jO r hr) he)
      rw [vk f g hf hg hfs hgs hsf hsg r hl hr hne,mul_zero,mul_zero]
    · simp only [bC,aF,if_neg hr,mul_zero,𝒹,zero_mul]
  · simp only [bC,aF,if_neg hl,zero_mul,𝒹]
theorem Ie {n X:ℕ} (hX:2≤X) (h a m:ℕ)
    (F G:(Fin n → ℝ) → ℝ) (k:Setoid (Fin n) → ℝ)
    (hFG:∀ v,(∀ i,0≤v i) → F v=G v) :
    cE X h a F k m=cE X h a G k m:=by
  apply 𝒡 rfl
  intro b _
  rw [mD hX m _ F G hFG]
theorem Fe {n p X:ℕ} (hX:2≤X) (h a m:ℕ) {tau:ℝ}
    (f:(Fin n → ℝ) → ℝ) (g:(Fin p → ℝ) → ℝ)
    (hf:tsupport f⊆aP n tau) (hg:tsupport g⊆aP p tau)
    (k:Setoid (Fin n) → ℝ) (l:Setoid (Fin p) → ℝ) :
    cE X h a (aE tau f) k m*
      cE X h a (aE tau g) l m=
    cE X h a (aE (tau+tau) (aY f g)) (bC k l) m:=by
  rw [zC]
  apply Ie hX
  intro v hv
  let v1:=fun i:Fin n=>v (i.castAdd p)
  let v2:=fun i:Fin p=>v (i.natAdd n)
  have he:v=Fin.append v1 v2:=by
    funext i
    cases i using Fin.addCases <;> simp [v1,v2]
  rw [he,jN]
  exact (pJ f g hf hg v1 v2 (fun i=>hv _) (fun i=>hv _)).symm
@[simp] theorem Tk {tau:ℝ} (f:(Fin 0 → ℝ) → ℝ)
    (hsf:tsupport f⊆aP 0 tau) (v:Fin 0 → ℝ) :
    aE tau f v=f 0:=by
  rw [fF tau f hsf v (fun i=>Fin.elim0 i)]
  rw [Measure.volume_pi_eq_dirac (0:Fin 0 → ℝ)]
  have he:Ici v=(ļ:Set (Fin 0 → ℝ)):=by
    ext x
    simp only [Set.mem_Ici,𝔐,iff_true]
    exact fun i=>Fin.elim0 i
  rw [he,setIntegral_univ]
  exact integral_dirac f 0
@[simp] theorem Vw (f:(Fin 0 → ℝ) → ℝ):fG f=f 0^2:=by
  unfold fG
  have he:(fun x=>f x^2)=(fun _:Fin 0 → ℝ=>f 0^2):=by
    funext x
    rw [Subsingleton.elim x 0]
  rw [he,Measure.volume_pi_eq_dirac (0:Fin 0 → ℝ)]
  simp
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
theorem mJ {n:ℕ} {tau:ℝ}
    (f:(Fin n → ℝ) → ℝ) (hsupp:tsupport f⊆aP n tau)
    (hsym:g3 f) (e:Equiv.Perm (Fin n))
    (v:Fin n → ℝ) (hv:∀ i,0≤v i) :
    aE tau f (v ∘ e)=aE tau f v:=by
  change aE tau f (fun i=>v (e i))=aE tau f v
  rw [fF tau f hsupp _ (fun i=>hv (e i)),
    fF tau f hsupp _ hv]
  let q:=MeasurableEquiv.piCongrLeft (fun _:Fin n=>ℝ) e.symm
  have hq:MeasurePreserving q volume volume :=
    volume_measurePreserving_piCongrLeft (fun _:Fin n=>ℝ) e.symm
  have TW (x:Fin n → ℝ):q x=x ∘ e:=by
    funext i
    simp [q,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  have he:q ⁻¹' {x:Fin n → ℝ | ∀ i,v (e i)≤x i}={x:Fin n → ℝ | ∀ i,v i≤x i}:=by
    ext x
    simp only [Ġ,𝕊,TW,𝓅]
    constructor
    · intro h i
      simpa using h (e.symm i)
    · intro h i
      exact h (e i)
  have hh:=hq.integral_comp' (fun x=>({x:Fin n → ℝ | ∀ i,v (e i)≤x i}).indicator f x)
  have W2:(fun x=>({x:Fin n → ℝ | ∀ i,v (e i)≤x i}).indicator f (q x))=
      ({x:Fin n → ℝ | ∀ i,v i≤x i}).indicator f:=by
    funext x
    have hx:(∀ i,v (e i)≤q x i) ↔ ∀ i,v i≤x i:=by
      simpa only [Ġ,𝕊] using
        (Set.ext_iff.mp he x)
    have hm:q x∈{x:Fin n → ℝ | ∀ i,v (e i)≤x i} ↔ x∈{x:Fin n → ℝ | ∀ i,v i≤x i}:=hx
    by_cases hvx:x∈{x:Fin n → ℝ | ∀ i,v i≤x i}
    · rw [𝓔 (hm.mpr hvx),𝓔 hvx,TW,hsym]
    · rw [𝓌 (fun h=>hvx (hm.mp h)),𝓌 hvx]
  rw [W2,integral_indicator (by measurability),integral_indicator (by measurability)] at hh
  exact hh.symm
theorem qz {n X m:ℕ} (hX:2≤X)
    (F:(Fin n → ℝ) → ℝ)
    (hF:∀ (e:Equiv.Perm (Fin n)) v,(∀ i,0≤v i) → F (v ∘ e)=F v)
    (e:Equiv.Perm (Fin n)) (b:Fin n → ℕ) :
    aO X F m (b ∘ e)=aO X F m b:=by
  classical
  unfold aO
  symm
  apply 𝔌 (Ri e)
  · intro d
    simp only [𝒰,Ri,Equiv.coe_fn_mk,𝓅]
    exact e.surjective.forall
  · intro d hd
    change aV X F d=aV X F (d ∘ e)
    unfold aV
    have hp:∀ i,0<d i:=fun i=>𝔤 ((𝒰.mp hd) i)
    have he:e6 X (d ∘ e)=(e6 X d) ∘ e:=rfl
    rw [he,hF e _ (kP hX hp)]
    congr 1
    exact (Ņ e _ _ (fun _=>rfl)).symm
noncomputable def cQ {h n:ℕ}
    (S:{S:Finset (Fin h) // S.card=n}):Fin n ↪ Fin h :=
  S.1.orderEmbOfFin S.2 |>.toEmbedding
theorem qA {h n:ℕ} (S:{S:Finset (Fin h) // S.card=n}) :
    𝒝.image (cQ S)=S.1:=by
  classical
  ext x
  simp only [𝒱,𝒥,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact (S.1.orderIsoOfFin S.2 i).2
  · intro hx
    refine ⟨(S.1.orderIsoOfFin S.2).symm ⟨x,hx⟩,?_⟩
    change ((S.1.orderIsoOfFin S.2) ((S.1.orderIsoOfFin S.2).symm ⟨x,hx⟩)).val=x
    simp
noncomputable def kC {h n:ℕ}
    (t:{S:Finset (Fin h) // S.card=n} × Equiv.Perm (Fin n)) :
    {b:Fin n → Fin h // 𝒢 b} :=
  ⟨cQ t.1 ∘ t.2,(cQ t.1).injective.comp t.2.injective⟩
theorem pU {h n:ℕ}
    (t:{S:Finset (Fin h) // S.card=n} × Equiv.Perm (Fin n)) :
    𝒝.image (kC t).val=t.1.1:=by
  classical
  rw [←qA t.1]
  ext x
  simp only [𝒱,𝒥,true_and,kC,𝓅]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨t.2 i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨t.2.symm i,by simpa using hi⟩
theorem xZ (h n:ℕ) :
    Ń (kC (h:=h) (n:=n)):=by
  classical
  constructor
  · rintro ⟨S,e⟩ ⟨T,d⟩ he
    have hST:S=T:=by
      apply Subtype.ext
      rw [←pU (S,e),←pU (T,d),he]
    subst T
    have hed:e=d:=by
      apply Equiv.ext
      intro i
      apply (cQ S).injective
      exact congrFun (congrArg Subtype.val he) i
    subst d
    rfl
  · intro b
    let S:{S:Finset (Fin h) // S.card=n} :=
      ⟨𝒝.image b.val,by rw [𝓘 _ b.2]; simp⟩
    have he:𝒳 (cQ S)=𝒳 b.val:=by
      ext x
      have hh:=𝔷.mp (qA S) x
      simpa only [𝒱,𝒥,true_and,S,𝕣] using hh
    obtain ⟨e,he⟩:=oQ (cQ S) b.val b.2 he
    exact ⟨(S,e),Subtype.ext he.symm⟩
noncomputable def k9 {n:ℕ} (X h a:ℕ)
    (F:(Fin n → ℝ) → ℝ) (m:ℕ):ℝ :=
  ∑ S:{S:Finset (Fin h) // S.card=n},
    aO X F m (fun i=>a+(cQ S i:ℕ))
theorem Jr {n X h a m:ℕ} (hX:2≤X)
    (F:(Fin n → ℝ) → ℝ)
    (hsym:∀ (e:Equiv.Perm (Fin n)) v,(∀ i,0≤v i) → F (v ∘ e)=F v) :
    cE X h a F (aF n) m=k9 X h a F m:=by
  classical
  unfold cE
  have he:(∑ b:Fin n → Fin h,aF n (Setoid.ker b)*
      aO X F m (fun i=>a+(b i:ℕ)))=
      ∑ b:{b:Fin n → Fin h // 𝒢 b},
        (n.factorial:ℝ)⁻¹*aO X F m (fun i=>a+(b.val i:ℕ)):=by
    simp only [aF,Setoid.ker_eq_bot_iff,ite_mul,zero_mul]
    rw [←𝒺]
    exact 𝔸 (p:=fun b:Fin n → Fin h=>𝒢 b)
      (𝒝.filter fun b:Fin n → Fin h=>𝒢 b) (by simp) _
  rw [he]
  rw [←𝓙 (Equiv.ofBijective kC (xZ h n))
    (fun t=>(n.factorial:ℝ)⁻¹*aO X F m (fun i=>a+((kC t).val i:ℕ)))
    _ (fun _=>rfl)]
  rw [𝓫]
  unfold k9
  apply 𝒡 rfl
  intro S _
  have hd (e:Equiv.Perm (Fin n)) :
      aO X F m (fun i=>a+((kC (S,e)).val i:ℕ))=
      aO X F m (fun i=>a+(cQ S i:ℕ)) :=
    qz hX F hsym e (fun i=>a+(cQ S i:ℕ))
  simp only [hd,𝓂,𝓁,𝕡,𝓆,nsmul_eq_mul]
  have hn:(n.factorial:ℝ)≠0:=by exact_mod_cast 𝖜 n
  field_simp
noncomputable def jz (tau lam:ℝ) (k:ℕ)
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ) (X m:ℕ):ℝ :=
  ∑ j:Fin (k+1),k9 X (aD lam X) (aD lam X+1)
    (aE tau (f j)) m
theorem oz {tau lam:ℝ} {k X:ℕ}
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ) (hf:dN tau k f)
    (hX:2≤X) (m:ℕ):lQ tau lam k f X m=jz tau lam k f X m:=by
  unfold lQ jz
  apply 𝒡 rfl
  intro j _
  have hfj:=hf.2.1 j (by omega:(j:ℕ)≤k)
  exact Jr hX _ (mJ _ hfj.2.2.1 hfj.2.2.2)
theorem Fh {tau lam:ℝ} {k:ℕ}
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ) (hf:dN tau k f)
    (iJ:0≤tau) (Uw:4*tau<1) (c8:0<lam) :
    ∃ M:ℝ,0<M ∧ ∀ᶠ X:ℕ in atTop,
      average X (fun m=>jz tau lam k f X m^4)≤M:=by
  obtain ⟨M,hM,h⟩:=Jq f hf iJ Uw c8
  refine ⟨M,hM,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with X hX hX2
  simpa only [oz f hf hX2] using hX
noncomputable def f5 (s h:ℕ):Fin (s+1) → ℕ :=
  Fin.snoc (fun _=>h+1) 1
theorem LJ {s h:ℕ} (u:Fin s → Fin h) (c:Fin h) :
    Fin.snoc u c∈aW (fun j=>(f5 s h j:ℤ)) ↔
      u∈aW (fun _:Fin s=>((h+1:ℕ):ℤ)):=by
  classical
  simp only [aW,𝒞,𝒥,true_and]
  constructor
  · intro hu i j hij
    have he:cw (fun j=>(f5 s h j:ℤ)) (Fin.snoc u c) i.castSucc=
        cw (fun j=>(f5 s h j:ℤ)) (Fin.snoc u c) j.castSucc:=by
      simpa [cw,f5] using hij
    exact Fin.castSucc_injective s (hu he)
  · intro hu i j hij
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last=>rfl
      | cast j =>
        have hj:=(u j).isLt
        have hc:=c.isLt
        simp only [cw,f5,Fin.snoc_last,Fin.snoc_castSucc,𝓱,𝓣] at hij
        omega
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        have hi:=(u i).isLt
        have hc:=c.isLt
        simp only [cw,f5,Fin.snoc_last,Fin.snoc_castSucc,𝓱,𝓣] at hij
        omega
      | cast j =>
        congr 1
        apply hu
        simpa [cw,f5] using hij
noncomputable def RJ (s h:ℕ) :
    ({u // u∈aW (s:=s) (h:=h) (fun _=>((h+1:ℕ):ℤ))} × Fin h) ≃
    {u // u∈aW (s:=s+1) (h:=h) (fun j=>(f5 s h j:ℤ))} where
  toFun t:=⟨Fin.snoc t.1.1 t.2,(LJ t.1.1 t.2).mpr t.1.2⟩
  invFun v:=(⟨Fin.init v.1,by
      have hv:Fin.snoc (Fin.init v.1) (v.1 (Fin.last s))=v.1:=Fin.snoc_init_self v.1
      exact (LJ _ _).mp (hv.symm ▸ v.2)⟩,v.1 (Fin.last s))
  left_inv t:=by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp [Fin.init]
    · simp
  right_inv v:=by
    apply Subtype.ext
    exact Fin.snoc_init_self v.1
theorem P8 {s h:ℕ} (F:(Fin (s+1) → Fin h) → ℂ) :
    (∑ u∈aW (s:=s) (h:=h) (fun _=>((h+1:ℕ):ℤ)),∑ c:Fin h,F (Fin.snoc u c))=
      ∑ v∈aW (s:=s+1) (h:=h) (fun j=>(f5 s h j:ℤ)),F v:=by
  classical
  conv_lhs=>rw [←𝒿]
  conv_rhs=>rw [←𝒿]
  calc
    _ = ∑ t:{u // u∈aW (s:=s) (h:=h) (fun _=>((h+1:ℕ):ℤ))} × Fin h,
      F (Fin.snoc t.1.val t.2):=(𝓫 _).symm
    _ = _:=𝓙 (RJ s h) _ _ (fun _=>rfl)
theorem Kt {n:ℕ} (r:Setoid (Fin n)) (h X:ℕ)
    (F:(Fin n → ℝ) → ℝ) :
    (∑ b∈eW (α:=Fin h) r,∑ c:Fin h,
      (average X (fun m=>aO X F m (fun i=>h+1+(b i:ℕ))*theta (m+(1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ))=
    ∑ v∈aW (s:=𝒣 (Quotient r)+1) (h:=h)
      (fun j=>(f5 (𝒣 (Quotient r)) h j:ℤ)),
      (average X (fun m=>aO X F m
        (cW (iF r) (fun j=>f5 _ h j.castSucc)
          (fun j=>v j.castSucc))*
        theta (m+(f5 (𝒣 (Quotient r)) h (Fin.last (𝒣 (Quotient r)))+(v (Fin.last _):ℕ)))):ℂ)/(𝒜 X:ℂ):=by
  classical
  rw [←P8]
  simp only [f5,Fin.snoc_castSucc,Fin.snoc_last]
  conv_lhs=>rw [←𝒿]
  conv_rhs=>rw [←𝒿]
  apply 𝓙 (jF r h ((h+1:ℕ):ℤ))
  intro b
  have he:=j5 r h (h+1) b
  simp only [he]
theorem Ih {lam:ℝ} (c8:0<lam) (s:ℕ) :
    ∀ᶠ X:ℕ in atTop,∀ j,f5 s (aD lam X) j≤2*aD lam X:=by
  filter_upwards [nS c8] with X hX j
  cases j using Fin.lastCases with
  | last=>simp only [f5,Fin.snoc_last]; omega
  | cast j=>simpa only [f5,Fin.snoc_castSucc] using hX
theorem P9 (k6:dQ) {n:ℕ}
    {lam:ℝ} (c8:0<lam) (r:Setoid (Fin n))
    (F:(Fin n → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (jZ:rho<1/2) (cD:eo F rho)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)))
    (M:ℝ) (hM:0≤M) (hbound:∀ v,(∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X:ℕ=>∑ b∈eW (α:=Fin (aD lam X)) r,∑ c:Fin (aD lam X),
      (average X (fun m=>aO X F m (fun i=>aD lam X+1+(b i:ℕ))*
        theta (m+(1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ)) atTop
      (𝓝 ((lam:ℂ)^(𝒣 (Quotient r)+1)*dD
        (bU (aR (Fin n))
          (fun v=>(F v.ofLp:ℂ)) hF hFs)
        (dM (fun i=>(bT r i:ℤ))))):=by
  have hh:=wN k6 c8 (iF r) (k4 r)
    (fun X=>f5 _ (aD lam X)) (Ih c8 _)
    F rho i7 jZ cD hF hFs M hM hbound
  apply hh.congr'
  exact Eventually.of_forall fun X=>(Kt r _ X F).symm
noncomputable def jd (X h m:ℕ):ℝ :=
  (∑ c:Fin h,theta (m+(1+(c:ℕ))))/𝒜 X
theorem RP (X:ℕ) (f:ℕ → ℝ) (a:ℝ) :
    average X (fun m=>f m/a)=average X f/a:=by
  simpa only [div_eq_mul_inv,mul_comm] using kJ X a⁻¹ f
theorem D9 {n X h:ℕ}
    (F:(Fin n → ℝ) → ℝ) (k:Setoid (Fin n) → ℝ) :
    (average X (fun m=>cE X h (h+1) F k m*jd X h m):ℂ)=
      ∑ b:Fin n → Fin h,(k (Setoid.ker b):ℂ)*∑ c:Fin h,
        (average X (fun m=>aO X F m (fun i=>h+1+(b i:ℕ))*theta (m+(1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ):=by
  classical
  have he (m:ℕ):cE X h (h+1) F k m*jd X h m=
      ∑ b:Fin n → Fin h,∑ c:Fin h,
        k (Setoid.ker b)*(aO X F m (fun i=>h+1+(b i:ℕ))*theta (m+(1+(c:ℕ))))/𝒜 X:=by
    unfold cE jd
    rw [←mul_div_assoc,𝔂,𝓊]
    apply 𝒡 rfl
    intro b _
    rw [𝓊]
    apply 𝒡 rfl
    intro c _
    rw [mul_assoc]
  simp only [he,iW,RP,kJ, 𝓉,𝔁,𝒾]
  apply 𝒡 rfl
  intro b _
  simp only [𝒦,mul_div_assoc]
theorem Ku (k6:dQ) {n:ℕ}
    {lam:ℝ} (c8:0<lam)
    (F:(Fin n → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (jZ:rho<1/2) (cD:eo F rho)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F)
    (k:Setoid (Fin n) → ℝ) :
    Tendsto (fun X:ℕ=>(average X (fun m =>
      cE X (aD lam X) (aD lam X+1) F k m*
        jd X (aD lam X) m):ℂ)) atTop
      (𝓝 (∑ r:Setoid (Fin n),(k r:ℂ)*((lam:ℂ)^(𝒣 (Quotient r)+1)*dD
        (bU (aR (Fin n))
          (fun v=>(F v.ofLp:ℂ)) (g6 F hF) (iQ F hFs))
        (j4 r)))):=by
  classical
  obtain ⟨M,hM⟩:=hFs.continuous.bounded_above_of_compact_support hF
  have hh:=tendsto_finsetSum 𝒝 (fun r _ =>
    (P9 k6 c8 r F rho i7 jZ cD
      (g6 F hF) (iQ F hFs) M
      ((norm_nonneg (F 0)).trans (hM 0)) (fun v _=>by simpa only [𝒭] using hM v)).const_mul (k r:ℂ))
  apply hh.congr'
  exact Eventually.of_forall (fun X=>by
    dsimp only
    rw [D9]
    calc
      (∑ r:Setoid (Fin n),(k r:ℂ)*∑ b∈eW (α:=Fin (aD lam X)) r,
        ∑ c:Fin (aD lam X),
        (average X (fun m=>aO X F m (fun i=>aD lam X+1+(b i:ℕ))*
          theta (m+(1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ)) =
        ∑ r:Setoid (Fin n),∑ b∈eW (α:=Fin (aD lam X)) r,
          (k (Setoid.ker b):ℂ)*∑ c:Fin (aD lam X),
            (average X (fun m=>aO X F m (fun i=>aD lam X+1+(b i:ℕ))*
              theta (m+(1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ):=by
        apply 𝒡 rfl
        intro r _
        rw [𝒦]
        apply 𝒡 rfl
        intro b hb
        rw [(nL r b).mp hb]
      _ = _:=Dx _
    apply 𝒡 (by ext b; simp)
    intro b _
    rfl)
theorem rP (k6:dQ) {n p:ℕ} {tau lam:ℝ}
    (iJ:0≤tau) (oR:2*tau<1/2) (c8:0<lam)
    (f:(Fin n → ℝ) → ℝ) (g:(Fin p → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hg:HasCompactSupport g)
    (hfs:ContDiff ℝ ∞ f) (hgs:ContDiff ℝ ∞ g)
    (hsf:tsupport f⊆aP n tau) (hsg:tsupport g⊆aP p tau) :
    Tendsto (fun X:ℕ=>(average X (fun m =>
      cE X (aD lam X) (aD lam X+1) (aE tau f) (aF n) m*
      cE X (aD lam X) (aD lam X+1) (aE tau g) (aF p) m*
      jd X (aD lam X) m):ℂ))
      atTop (𝓝 ((lam:ℂ)*∑ r:Setoid (Fin (n+p)),
      (bC (aF n) (aF p) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*dW (tau+tau) (aY f g)
          (bF f g hf hg) (bZ f g hfs hgs) r))):=by
  have hh:=Ku k6 c8
    (aE (tau+tau) (aY f g)) (tau+tau) (by positivity) (by linarith)
    (jA _ _ (d9 f g hsf hsg))
    (f7 _ _ (bF f g hf hg))
    (gN _ _ (bF f g hf hg) (bZ f g hfs hgs))
    (bC (aF n) (aF p))
  have he:(∑ r:Setoid (Fin (n+p)),
      (bC (aF n) (aF p) r:ℂ)*
        ((lam:ℂ)^(𝒣 (Quotient r)+1)*dW (tau+tau) (aY f g)
          (bF f g hf hg) (bZ f g hfs hgs) r))=
      (lam:ℂ)*∑ r:Setoid (Fin (n+p)),
      (bC (aF n) (aF p) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*dW (tau+tau) (aY f g)
          (bF f g hf hg) (bZ f g hfs hgs) r):=by
    rw [𝒦]
    apply 𝒡 rfl
    intro r _
    rw [pow_succ]
    ring
  change Tendsto _ _ (𝓝 (∑ r:Setoid (Fin (n+p)),
      (bC (aF n) (aF p) r:ℂ)*
        ((lam:ℂ)^(𝒣 (Quotient r)+1)*dW (tau+tau) (aY f g)
          (bF f g hf hg) (bZ f g hfs hgs) r))) at hh
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  congr 2
  funext m
  rw [Fe hX _ _ m f g hsf hsg _ _]
theorem DH (k6:dQ) {n:ℕ} {tau lam:ℝ}
    (iJ:0≤tau) (oR:2*tau<1/2) (c8:0<lam)
    (f:(Fin n → ℝ) → ℝ) (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f)
    (hsf:tsupport f⊆aP n tau) (hsym:g3 f) :
    Tendsto (fun X:ℕ=>average X (fun m =>
      cE X (aD lam X) (aD lam X+1) (aE tau f) (aF n) m^2*
      jd X (aD lam X) m))
      atTop (𝓝 (lam*alpha lam n*fG f)):=by
  have hh:=rP k6 iJ oR c8 f f hf hf hfs hfs hsf hsf
  rw [qW lam f hf hfs hsf hsym] at hh
  have hh':=𝓬.continuousAt.tendsto.comp hh
  simpa [𝒷,𝓿,←pow_two,mul_assoc] using hh'
theorem Eb (k6:dQ) {n p:ℕ} (hnp:n≠p) {tau lam:ℝ}
    (iJ:0≤tau) (oR:2*tau<1/2) (c8:0<lam)
    (f:(Fin n → ℝ) → ℝ) (g:(Fin p → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hg:HasCompactSupport g)
    (hfs:ContDiff ℝ ∞ f) (hgs:ContDiff ℝ ∞ g)
    (hsf:tsupport f⊆aP n tau) (hsg:tsupport g⊆aP p tau) :
    Tendsto (fun X:ℕ=>average X (fun m =>
      cE X (aD lam X) (aD lam X+1) (aE tau f) (aF n) m*
      cE X (aD lam X) (aD lam X+1) (aE tau g) (aF p) m*
      jd X (aD lam X) m))
      atTop (𝓝 0):=by
  have hh:=rP k6 iJ oR c8 f g hf hg hfs hgs hsf hsg
  rw [rO hnp lam f g hf hg hfs hgs hsf hsg,mul_zero] at hh
  exact 𝓬.continuousAt.tendsto.comp hh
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
theorem Jt (k6:dQ) {tau lam:ℝ} {k:ℕ}
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ) (hf:dN tau k f)
    (iJ:0≤tau) (oR:2*tau<1/2) (c8:0<lam) :
    Tendsto (fun X:ℕ=>average X (fun m=>lQ tau lam k f X m^2*
      jd X (aD lam X) m))
      atTop (𝓝 (lam*lZ lam k f)):=by
  classical
  let H:=fun (j:Fin (k+1)) X m=>cE X (aD lam X) (aD lam X+1)
       (aE tau (f j)) (aF j) m
  have hp (i j:Fin (k+1)) :
      Tendsto (fun X:ℕ=>average X (fun m=>H i X m*H j X m*jd X (aD lam X) m)) atTop
        (𝓝 (if i=j then lam*alpha lam i*fG (f i) else 0)):=by
    have hfi:=hf.2.1 i (by omega:(i:ℕ)≤k)
    have hfj:=hf.2.1 j (by omega:(j:ℕ)≤k)
    by_cases hij:i=j
    · subst j
      simp only [↓reduceIte]
      simpa only [H,pow_two] using DH k6 iJ oR c8
        (f i) hfi.2.1 hfi.1 hfi.2.2.1 hfi.2.2.2
    · simp only [if_neg hij]
      have hne:(i:ℕ)≠(j:ℕ):=fun h=>hij (Fin.ext h)
      exact Eb k6 hne iJ oR c8
        (f i) (f j) hfi.2.1 hfj.2.1 hfi.1 hfj.1 hfi.2.2.1 hfj.2.2.1
  have hs:=tendsto_finsetSum 𝒝 fun i _ =>
    tendsto_finsetSum 𝒝 fun j _=>hp i j
  have he (X:ℕ):average X (fun m=>lQ tau lam k f X m^2*jd X (aD lam X) m)=
      ∑ i:Fin (k+1),∑ j:Fin (k+1),average X (fun m=>H i X m*H j X m*jd X (aD lam X) m):=by
    unfold lQ
    simp only [pow_two,𝓛,𝒦,iW]
    rw [𝓏]
  simp only [𝕤,𝒥,↓reduceIte] at hs
  have hv:(∑ i:Fin (k+1),lam*alpha lam i*fG (f i))=lam*lZ lam k f:=by
    simp only [mul_assoc,←𝒦]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j:ℕ=>alpha lam j*fG (f j)) (k+1)
  rw [hv] at hs
  exact hs.congr' (Eventually.of_forall fun X=>(he X).symm)
theorem yA {n:ℕ} (f:(Fin (n+1) → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (f8 f):=by
  let K:=(fun v:Fin (n+1) → ℝ => -v (Fin.last n)) '' tsupport f
  have hK:IsCompact K:=hf.isCompact.image (continuous_apply _ |>.neg)
  let g:(Fin n → ℝ) → ℝ → ℝ:=fun t u=>f (Fin.snoc t (-u))
  have hgs:∀ t u,t∈(ļ:Set (Fin n → ℝ)) → u∉K → g t u=0:=by
    intro t u _ hu
    by_contra hn
    apply hu
    refine ⟨Fin.snoc t (-u),subset_tsupport f hn,?_⟩
    simp
  have hsm:ContDiff ℝ ∞ (fun p:(Fin n → ℝ) × ℝ=>(Fin.snoc p.1 (-p.2):Fin (n+1) → ℝ)):=by
    apply contDiff_pi.mpr
    intro i
    cases i using Fin.lastCases with
    | last=>simpa using contDiff_snd.neg
    | cast i=>simpa [𝒷] using (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have hh:=MeasureTheory.contDiffOn_convolution_right_with_param
    (μ:=volume) (ContinuousLinearMap.mul ℝ ℝ) isOpen_univ hK hgs
    (f:=fun _:ℝ=>(1:ℝ)) (continuous_const.locallyIntegrable) (hfs.comp hsm).contDiffOn
  have hg:ContDiff ℝ ∞ (fun p:(Fin n → ℝ) × ℝ =>
      ((fun _:ℝ=>(1:ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] g p.1) p.2):=by
    rwa [Set.univ_prod_univ,contDiffOn_univ] at hh
  have H:=hg.comp (contDiff_id.prodMk (contDiff_const (c:=(0:ℝ))))
  change ContDiff ℝ ∞ (fun x=>∫ t:ℝ,f (Fin.snoc x t))
  simpa only [𝒷,convolution_def,ContinuousLinearMap.mul_apply',one_mul,
    zero_sub,g,neg_neg,f8,id_eq] using H
theorem pL {n:ℕ} (f:(Fin (n+1) → ℝ) → ℝ)
    (hf:HasCompactSupport f) :
    tsupport (f8 f) ⊆
      (fun v:Fin (n+1) → ℝ=>fun i:Fin n=>v i.castSucc) '' tsupport f:=by
  have hk:=hf.isCompact.image (continuous_pi (fun i:Fin n=>continuous_apply i.castSucc))
  apply closure_minimal _ hk.isClosed
  intro t ht
  by_contra hn
  apply ht
  unfold f8
  apply integral_eq_zero_of_ae
  filter_upwards [] with u
  by_contra hfu
  exact hn ⟨Fin.snoc t u,subset_tsupport f hfu,by ext i; simp⟩
theorem wQ {n:ℕ} (f:(Fin (n+1) → ℝ) → ℝ)
    (hf:HasCompactSupport f):HasCompactSupport (f8 f):=by
  exact (hf.isCompact.image (continuous_pi (fun i:Fin n=>continuous_apply i.castSucc))).of_isClosed_subset
    (isClosed_tsupport _) (pL f hf)
theorem lN {n:ℕ} {tau:ℝ}
    (f:(Fin (n+1) → ℝ) → ℝ) (hf:HasCompactSupport f)
    (hs:tsupport f⊆aP (n+1) tau) :
    tsupport (f8 f) ⊆aP n tau:=by
  intro t ht
  obtain ⟨v,hv,rfl⟩:=pL f hf ht
  have hv':=hs hv
  refine ⟨fun i=>hv'.1 i.castSucc,?_⟩
  have hh:qB v=qB (fun i:Fin n=>v i.castSucc)+v (Fin.last n):=by
    exact Fin.sum_univ_castSucc (fun i=>v i)
  have hp:=hv'.1 (Fin.last n)
  linarith [hv'.2]
noncomputable def N6 {n:ℕ} (e:Equiv.Perm (Fin n)):Equiv.Perm (Fin (n+1)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e (Equiv.refl (Fin 1))).trans finSumFinEquiv)
@[simp] theorem Uz {n:ℕ} (e:Equiv.Perm (Fin n)) (i:Fin n) :
    N6 e i.castSucc=(e i).castSucc:=by
  change finSumFinEquiv ((Equiv.sumCongr e (Equiv.refl (Fin 1)))
    (finSumFinEquiv.symm (Fin.castAdd 1 i)))=Fin.castAdd 1 (e i)
  simp
@[simp] theorem Vh {n:ℕ} (e:Equiv.Perm (Fin n)) :
    N6 e (Fin.last n)=Fin.last n:=by
  change finSumFinEquiv ((Equiv.sumCongr e (Equiv.refl (Fin 1)))
    (finSumFinEquiv.symm (Fin.natAdd n (0:Fin 1))))=Fin.natAdd n (0:Fin 1)
  simp
theorem Ju {n:ℕ} (f:(Fin (n+1) → ℝ) → ℝ)
    (hs:g3 f):g3 (f8 f):=by
  intro e t
  unfold f8
  apply integral_congr_ae
  filter_upwards [] with u
  have he:Fin.snoc (t ∘ e) u=(Fin.snoc t u:Fin (n+1) → ℝ) ∘ N6 e:=by
    ext i
    cases i using Fin.lastCases <;> simp
  rw [he,hs]
theorem M7 {n:ℕ} (v:Fin n → ℝ) :
    Measure.pi (fun i=>volume.restrict (Ici (v i)))=volume.restrict (Ici v):=by
  rw [←Measure.restrict_pi_pi]
  congr 1
  ext x
  simp
theorem RK {n:ℕ} (v:Fin (n+1) → ℝ)
    (f:(Fin (n+1) → ℝ) → ℝ) (hf:IntegrableOn f (Ici v)) :
    (∫ x in Ici v,f x)=∫ y in Ici (fun i:Fin n=>v i.castSucc),
      ∫ a in Ici (v (Fin.last n)),f (Fin.snoc y a):=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) (Fin.last n)
  have hm:=measurePreserving_piFinSuccAbove
    (fun i:Fin (n+1)=>volume.restrict (Ici (v i))) (Fin.last n)
  have he:∀ p:ℝ × (Fin n → ℝ),e.symm p=Fin.snoc p.2 p.1:=by
    intro p
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  have hfi:Integrable f (Measure.pi (fun i=>volume.restrict (Ici (v i)))):=by
    rw [M7]
    exact hf
  have hh:=hm.symm.integral_comp' f
  have hi:=(hm.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hfi
  dsimp only [e] at he
  simp only [Fin.succAbove_last_apply,he,𝒷,M7] at hh hi
  rw [←hh]
  exact integral_prod_symm _ hi
theorem Ec {n:ℕ} {tau:ℝ}
    (f:(Fin (n+1) → ℝ) → ℝ) (hf:HasCompactSupport f)
    (hfs:ContDiff ℝ ∞ f) (hs:tsupport f⊆aP (n+1) tau)
    (v:Fin n → ℝ) (hv:∀ i,0≤v i) :
    aE tau f (Fin.snoc v 0)=aE tau (f8 f) v:=by
  have hs':=lN f hf hs
  rw [fF tau f hs,fF tau _ hs' _ hv]
  · rw [RK _ _ (hfs.continuous.integrable_of_hasCompactSupport hf).integrableOn]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
    apply setIntegral_congr_fun measurableSet_Ici
    intro t _
    exact (vX (fun _ h=>(hs (subset_tsupport f h)).1) t).symm
  · intro i
    cases i using Fin.lastCases <;> simp [hv]
noncomputable def mO (f:(j:ℕ) → (Fin j → ℝ) → ℝ)
    (j:ℕ) (t:Fin j → ℝ):ℝ:=f j t+f8 (f (j+1)) t
theorem dN.all_properties {tau:ℝ} {k:ℕ}
    {f:(j:ℕ) → (Fin j → ℝ) → ℝ} (hf:dN tau k f) (j:ℕ) :
    ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
    tsupport (f j)⊆aP j tau ∧ g3 (f j):=by
  by_cases hj:j≤k
  · exact hf.2.1 j hj
  · rw [hf.2.2 j (by omega)]
    refine ⟨contDiff_const,HasCompactSupport.zero,by simp,?_⟩
    intro e v
    rfl
theorem pN {tau:ℝ} {k:ℕ}
    {f:(j:ℕ) → (Fin j → ℝ) → ℝ} (hf:dN tau k f) :
    dN tau k (mO f):=by
  refine ⟨hf.1,?_,?_⟩
  · intro j _
    obtain ⟨hjs,hjc,hjt,Xd⟩:=hf.all_properties j
    obtain ⟨hns,hnc,hnt,hny⟩:=hf.all_properties (j+1)
    refine ⟨hjs.add (yA _ hnc hns),
      hjc.add (wQ _ hnc),?_,?_⟩
    · exact (tsupport_add (f j) (f8 (f (j+1)))).trans
        (Set.union_subset hjt (lN _ hnc hnt))
    · intro e v
      exact congrArg₂ (·+·) (Xd e v) (Ju _ hny e v)
  · intro j hj
    have h1:=hf.2.2 j hj
    have h2:=hf.2.2 (j+1) (by omega)
    ext t
    simp [mO,h1,h2]
theorem Ck {tau:ℝ} {k:ℕ}
    {f:(j:ℕ) → (Fin j → ℝ) → ℝ} (hf:dN tau k f)
    (j:ℕ) (v:Fin j → ℝ) (hv:∀ i,0≤v i) :
    aE tau (mO f j) v=
      aE tau (f j) v+aE tau (f (j+1)) (Fin.snoc v 0):=by
  obtain ⟨hjs,hjc,hjt,Xd⟩:=hf.all_properties j
  obtain ⟨hns,hnc,hnt,hny⟩:=hf.all_properties (j+1)
  have hg:=(pN hf).all_properties j
  rw [Ec _ hnc hns hnt v hv,
    fF tau _ hg.2.2.1 _ hv,fF tau _ hjt _ hv,
    fF tau _ (lN _ hnc hnt) _ hv]
  exact integral_add (hjs.continuous.integrable_of_hasCompactSupport hjc).integrableOn
    ((yA _ hnc hns).continuous.integrable_of_hasCompactSupport
      (wQ _ hnc)).integrableOn
theorem S7 {n:ℕ} (X M:ℕ) (F G:(Fin n → ℝ) → ℝ) (b:Fin n → ℕ) :
    aO X (F+G) M b=aO X F M b+aO X G M b:=by
  simp only [aO,aV,Pi.add_apply,mul_add,𝒻]
theorem z9 {tau:ℝ} {k X M a:ℕ}
    {f:(j:ℕ) → (Fin j → ℝ) → ℝ} (hf:dN tau k f)
    (iJ:tau<1) (hX:2≤X) (hM:X<M+a) (hp:𝒯 (M+a))
    (j:ℕ) (b:Fin j → ℕ) :
    aO X (aE tau (f j)) M b+
      aO X (aE tau (f (j+1))) M (Fin.snoc b a)=
      aO X (aE tau (mO f j)) M b:=by
  have hn:=hf.all_properties (j+1)
  rw [xQ hX hM hp _ iJ (jA tau _ hn.2.2.1)]
  rw [←S7]
  apply mD hX
  intro v hv
  exact (Ck hf j v hv).symm
theorem Ij (X h m:ℕ) :
    jd X h m=detector X (𝒩 0 h) m:=by
  unfold jd detector
  congr 1
  have he:𝒩 0 h=𝔗 1 (h+1):=by
    ext i
    simp only [𝒪,𝓸]
    omega
  rw [he,𝔳]
  simp only [Nat.add_sub_cancel_right]
  exact Fin.sum_univ_eq_sum_range (fun c:ℕ=>theta (m+(1+c))) h
theorem nO (k6:dQ) {tau lam:ℝ} {k:ℕ}
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ) (hf:dN tau k f)
    (iJ:0≤tau) (oR:2*tau<1/2) (c8:0<lam) :
    Tendsto (fun X:ℕ=>average X (fun m=>jz tau lam k f X m^2*
      detector X (𝒩 0 (aD lam X)) m))
      atTop (𝓝 (lam*lZ lam k f)):=by
  apply (Jt k6 f hf iJ oR c8).congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  simp only [oz f hf hX,Ij]
noncomputable def w6 (F:(j:ℕ) → (Fin j → ℝ) → ℝ)
    (X M h a:ℕ) (S:Finset (Fin h)):ℝ :=
  aO X (F S.card) M (fun i=>a+(cQ ⟨S,rfl⟩ i:ℕ))
theorem lC {h n:ℕ} (S:{S:Finset (Fin h) // S.card=n}) :
    𝒳 (cQ S)=(S.val:Set (Fin h)):=by
  ext x
  have hh:=𝔷.mp (qA S) x
  simpa only [𝕣,𝒱,𝒥,true_and,Ē] using hh
theorem Kw {X M h a n:ℕ} (hX:2≤X)
    (F:(j:ℕ) → (Fin j → ℝ) → ℝ)
    (hF:∀ j (e:Equiv.Perm (Fin j)) v,(∀ i,0≤v i) → F j (v ∘ e)=F j v)
    (S:Finset (Fin h)) (hn:S.card=n) (b:Fin n → Fin h)
    (hb:𝒢 b) (hr:𝒳 b=(S:Set (Fin h))) :
    w6 F X M h a S=aO X (F n) M (fun i=>a+(b i:ℕ)):=by
  subst n
  obtain ⟨e,he⟩:=oQ (cQ ⟨S,rfl⟩) b hb
    ((lC ⟨S,rfl⟩).trans hr.symm)
  rw [he]
  exact (qz hX (F S.card) (hF S.card) e
    (fun i=>a+(cQ ⟨S,rfl⟩ i:ℕ))).symm
theorem Bk {h:ℕ} (S:Finset (Fin h)) {c:Fin h} (hc:c∉S) :
    𝒢 (Fin.snoc (cQ ⟨S,rfl⟩) c):=by
  intro i j hij
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last=>rfl
    | cast j =>
      simp only [Fin.snoc_last,Fin.snoc_castSucc] at hij
      have hj:cQ ⟨S,rfl⟩ j∈S:=by
        have hh:cQ ⟨S,rfl⟩ j∈𝒳 (cQ ⟨S,rfl⟩):=⟨j,rfl⟩
        rwa [lC] at hh
      exact False.elim (hc (hij.symm ▸ hj))
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last,Fin.snoc_castSucc] at hij
      have hi:cQ ⟨S,rfl⟩ i∈S:=by
        have hh:cQ ⟨S,rfl⟩ i∈𝒳 (cQ ⟨S,rfl⟩):=⟨i,rfl⟩
        rwa [lC] at hh
      exact False.elim (hc (hij ▸ hi))
    | cast j =>
      simp only [Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc ((cQ ⟨S,rfl⟩).injective hij)
theorem Fj {h:ℕ} (S:Finset (Fin h)) (c:Fin h) :
    𝒳 (Fin.snoc (cQ ⟨S,rfl⟩) c)=↑(insert c S:Finset (Fin h)):=by
  ext x
  simp only [𝕣,Ē,𝕇]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.lastCases with
    | last=>simp
    | cast i =>
      right
      simp only [Fin.snoc_castSucc]
      have hh:cQ ⟨S,rfl⟩ i∈𝒳 (cQ ⟨S,rfl⟩):=⟨i,rfl⟩
      rwa [lC] at hh
  · rintro (rfl | hx)
    · exact ⟨Fin.last _,by simp⟩
    · have hx':x∈𝒳 (cQ ⟨S,rfl⟩):=by rwa [lC]
      obtain ⟨i,rfl⟩:=hx'
      exact ⟨i.castSucc,by simp⟩
theorem Ky {X M h a:ℕ} (hX:2≤X)
    (F:(j:ℕ) → (Fin j → ℝ) → ℝ)
    (hF:∀ j (e:Equiv.Perm (Fin j)) v,(∀ i,0≤v i) → F j (v ∘ e)=F j v)
    (S:Finset (Fin h)) {c:Fin h} (hc:c∉S) :
    w6 F X M h a (insert c S)=
      aO X (F (S.card+1)) M
        (Fin.snoc (fun i=>a+(cQ ⟨S,rfl⟩ i:ℕ)) (a+(c:ℕ))):=by
  rw [Kw hX F hF _ (𝔯 hc)
    _ (Bk S hc) (Fj S c)]
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp
noncomputable def jP (tau:ℝ) (f:(j:ℕ) → (Fin j → ℝ) → ℝ)
    (X M h a:ℕ) (B:Finset (Fin h)):ℝ :=
  ∑ S∈B.powerset,w6 (fun j=>aE tau (f j)) X M h a S
theorem Cm {tau:ℝ} {k X M h a:ℕ}
    {f:(j:ℕ) → (Fin j → ℝ) → ℝ} (hf:dN tau k f)
    (iJ:tau<1) (hX:2≤X) (c:Fin h) (hM:X<M+(a+(c:ℕ)))
    (hp:𝒯 (M+(a+(c:ℕ)))) :
    jP tau f X M h a 𝒝=
      jP tau (mO f) X M h a (𝒝.erase c):=by
  classical
  have hsym:∀ j (e:Equiv.Perm (Fin j)) v,(∀ i,0≤v i) →
      aE tau (f j) (v ∘ e)=aE tau (f j) v:=by
    intro j
    have hj:=hf.all_properties j
    exact mJ _ hj.2.2.1 hj.2.2.2
  have he:(𝒝:Finset (Fin h))=insert c (𝒝.erase c):=by simp
  unfold jP
  conv_lhs=>rw [he,Finset.sum_powerset_insert (𝖚 c 𝒝),←𝒻]
  apply 𝒡 rfl
  intro S hS
  have hc:c∉S:=fun h=>𝖚 c 𝒝 ((𝔲.mp hS) h)
  rw [Ky hX _ hsym S hc]
  exact z9 hf iJ hX hM hp S.card _
theorem BU {X M h a n:ℕ}
    (F:(j:ℕ) → (Fin j → ℝ) → ℝ) (S:Finset (Fin h)) (hn:S.card=n) :
    w6 F X M h a S=
      aO X (F n) M (fun i=>a+(cQ ⟨S,hn⟩ i:ℕ)):=by
  subst n
  rfl
theorem Qa (X M h a n:ℕ)
    (F:(j:ℕ) → (Fin j → ℝ) → ℝ) :
    (∑ S ∈ 𝔱 n (𝒝:Finset (Fin h)),w6 F X M h a S)=
      k9 X h a (F n) M:=by
  classical
  rw [𝔸 (p:=fun S:Finset (Fin h)=>S.card=n)
    (𝔱 n 𝒝) (by intro S; simp)]
  unfold k9
  apply 𝒡 rfl
  intro S _
  exact BU F S.val S.property
@[simp] theorem Aa (tau:ℝ) (n:ℕ) :
    aE tau (0:(Fin n → ℝ) → ℝ)=0:=by
  ext v
  simp [aE,jU,convolution_def]
@[simp] theorem Vz (X M:ℕ) {n:ℕ} (b:Fin n → ℕ) :
    aO X (0:(Fin n → ℝ) → ℝ) M b=0:=by
  simp [aO,aV]
@[simp] theorem QI (X h a M n:ℕ) :
    k9 X h a (0:(Fin n → ℝ) → ℝ) M=0:=by
  simp [k9]
theorem uj {tau:ℝ} {k X M h a:ℕ}
    {f:(j:ℕ) → (Fin j → ℝ) → ℝ} (hf:dN tau k f) (hk:k≤h) :
    jP tau f X M h a 𝒝=
      ∑ j:Fin (k+1),k9 X h a (aE tau (f j)) M:=by
  unfold jP
  rw [𝖙]
  simp only [𝓁,𝓆,Qa]
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>k9 X h a (aE tau (f j)) M) (k+1)]
  symm
  apply 𝔉 (𝕥 (by omega:k+1≤h+1))
  intro j _ hj
  have hjk:k<j:=by simp only [𝓖,not_lt] at hj; omega
  rw [hf.2.2 j hjk,Aa,QI]
theorem vP {tau lam:ℝ} {k X M:ℕ}
    {f:(j:ℕ) → (Fin j → ℝ) → ℝ} (hf:dN tau k f)
    (hk:k≤aD lam X) :
    jz tau lam k f X M=
      jP tau f X M (aD lam X) (aD lam X+1) 𝒝:=by
  exact (uj hf hk).symm
noncomputable def i6 {n:ℕ} (X h a:ℕ)
    (F:(Fin n → ℝ) → ℝ) (B:Finset (Fin h)) (m:ℕ):ℝ :=
  ∑ S:{S:Finset (Fin h) // S.card=n},
    if S.val⊆B then aO X F m (fun i=>a+(cQ S i:ℕ)) else 0
noncomputable def e4 {n:ℕ} (X h a:ℕ)
    (F:(Fin n → ℝ) → ℝ) (A:Setoid (Fin n) → ℝ) (B:Finset (Fin h)) (m:ℕ):ℝ :=
  ∑ b:Fin n → Fin h,A (Setoid.ker b)*
    (if ∀ i,b i∈B then aO X F m (fun i=>a+(b i:ℕ)) else 0)
theorem LL {h n:ℕ}
    (S:{S:Finset (Fin h) // S.card=n}) (e:Equiv.Perm (Fin n)) (B:Finset (Fin h)) :
    (∀ i,(kC (S,e)).val i∈B) ↔ S.val⊆B:=by
  constructor
  · intro hi x hx
    rw [←pU (S,e)] at hx
    obtain ⟨i,_,rfl⟩:=𝒱.mp hx
    exact hi i
  · intro hS i
    apply hS
    rw [←pU (S,e)]
    exact 𝒱.mpr ⟨i,𝒥 _,rfl⟩
theorem Fk {n X h a m:ℕ} (hX:2≤X)
    (F:(Fin n → ℝ) → ℝ) (B:Finset (Fin h))
    (hsym:∀ (e:Equiv.Perm (Fin n)) v,(∀ i,0≤v i) → F (v ∘ e)=F v) :
    e4 X h a F (aF n) B m=i6 X h a F B m:=by
  classical
  unfold e4
  have he:(∑ b:Fin n → Fin h,aF n (Setoid.ker b)*
      (if ∀ i,b i∈B then aO X F m (fun i=>a+(b i:ℕ)) else 0))=
      ∑ b:{b:Fin n → Fin h // 𝒢 b},
        (n.factorial:ℝ)⁻¹*(if ∀ i,b.val i∈B then aO X F m (fun i=>a+(b.val i:ℕ)) else 0):=by
    simp only [aF,Setoid.ker_eq_bot_iff,ite_mul,zero_mul]
    rw [←𝒺]
    exact 𝔸 (p:=fun b:Fin n → Fin h=>𝒢 b)
      (𝒝.filter fun b:Fin n → Fin h=>𝒢 b) (by simp) _
  rw [he]
  rw [←𝓙 (Equiv.ofBijective kC (xZ h n))
    (fun t=>(n.factorial:ℝ)⁻¹*(if ∀ i,(kC t).val i∈B then
      aO X F m (fun i=>a+((kC t).val i:ℕ)) else 0)) _ (fun _=>rfl)]
  rw [𝓫]
  unfold i6
  apply 𝒡 rfl
  intro S _
  have hd (e:Equiv.Perm (Fin n)) :
      aO X F m (fun i=>a+((kC (S,e)).val i:ℕ))=
      aO X F m (fun i=>a+(cQ S i:ℕ)) :=
    qz hX F hsym e (fun i=>a+(cQ S i:ℕ))
  simp only [hd,LL,𝓂,𝓁,𝕡,𝓆,nsmul_eq_mul]
  have hn:(n.factorial:ℝ)≠0:=by exact_mod_cast 𝖜 n
  rw [←mul_assoc,mul_inv_cancel₀ hn,one_mul]
theorem Ip (X M h a n:ℕ)
    (F:(j:ℕ) → (Fin j → ℝ) → ℝ) (B:Finset (Fin h)) :
    (∑ S ∈ 𝔱 n (𝒝:Finset (Fin h)),
      if S⊆B then w6 F X M h a S else 0)=
      i6 X h a (F n) B M:=by
  classical
  rw [𝔸 (p:=fun S:Finset (Fin h)=>S.card=n)
    (𝔱 n 𝒝) (by intro S; simp)]
  unfold i6
  apply 𝒡 rfl
  intro S _
  rw [BU F S.val S.property]
@[simp] theorem Ed (X h a M n:ℕ) (B:Finset (Fin h)) :
    i6 X h a (0:(Fin n → ℝ) → ℝ) B M=0:=by
  simp [i6]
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
theorem tL {tau:ℝ} {k X M h a:ℕ}
    {f:(j:ℕ) → (Fin j → ℝ) → ℝ} (hf:dN tau k f) (hk:k≤h)
    (B:Finset (Fin h)) :
    jP tau f X M h a B=
      ∑ j:Fin (k+1),i6 X h a (aE tau (f j)) B M:=by
  classical
  unfold jP
  have he:B.powerset=(𝒝.powerset:Finset (Finset (Fin h))).filter (fun S=>S⊆B):=by
    ext S
    simp
  rw [he,𝒺,𝖙]
  simp only [𝓁,𝓆,Ip]
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>i6 X h a (aE tau (f j)) B M) (k+1)]
  symm
  apply 𝔉 (𝕥 (by omega:k+1≤h+1))
  intro j _ hj
  have hjk:k<j:=by simp only [𝓖,not_lt] at hj; omega
  rw [hf.2.2 j hjk,Aa,Ed]
noncomputable def lY (tau lam:ℝ) (k:ℕ)
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ) (X m:ℕ) (c:Fin (aD lam X)):ℝ :=
  ∑ j:Fin (k+1),e4 X (aD lam X) (aD lam X+1)
    (aE tau (f j)) (aF j) (𝒝.erase c) m
theorem uq {tau lam:ℝ} {k X m:ℕ}
    {f:(j:ℕ) → (Fin j → ℝ) → ℝ} (hf:dN tau k f)
    (hX:2≤X) (hk:k≤aD lam X) (c:Fin (aD lam X)) :
    lY tau lam k f X m c=
      jP tau f X m (aD lam X) (aD lam X+1) (𝒝.erase c):=by
  rw [tL hf hk]
  unfold lY
  apply 𝒡 rfl
  intro j _
  have hj:=hf.all_properties j
  exact Fk hX _ _ (mJ _ hj.2.2.1 hj.2.2.2)
theorem Fo {tau lam:ℝ} {k X m:ℕ}
    {f:(j:ℕ) → (Fin j → ℝ) → ℝ} (hf:dN tau k f)
    (iJ:tau<1) (hX:2≤X) (hk:k≤aD lam X) (hm:X < m)
    (c:Fin (aD lam X)) (hp:𝒯 (m+(aD lam X+1+(c:ℕ)))) :
    jz tau lam k f X m=lY tau lam k (mO f) X m c:=by
  rw [vP hf hk,
    uq (pN hf) hX hk]
  exact Cm hf iJ hX c (by omega) hp
theorem OI {s h:ℕ} (a:ℤ) (F:(Fin (s+1) → Fin h) → ℂ) :
    (∑ u∈aW (s:=s) (h:=h) (fun _=>a),∑ c:Fin h,
       if ∀ j,u j≠c then F (Fin.snoc u c) else 0)=
      ∑ v∈aW (s:=s+1) (h:=h) (fun _=>a),F v:=by
  classical
  simp only [aW,𝒺,qd]
  have he (u:Fin s → Fin h) :
      (if 𝒢 u then ∑ c:Fin h,if ∀ j,u j≠c then F (Fin.snoc u c) else 0 else 0)=
        ∑ c:Fin h,if 𝒢 u ∧ c∉𝒳 u then F (Fin.snoc u c) else 0:=by
    by_cases hu:𝒢 u <;> simp [hu,𝕣]
  simp only [he]
  rw [𝓏]
  calc
    _ = ∑ t:Fin h × (Fin s → Fin h),
        if 𝒢 t.2 ∧ t.1∉𝒳 t.2 then F (Fin.snoc t.2 t.1) else 0 :=
      (𝓫 _).symm
    _ = _:=by
      apply 𝓙 (Fin.snocEquiv (fun _:Fin (s+1)=>Fin h))
      intro t
      change (if 𝒢 t.2 ∧ t.1∉𝒳 t.2 then F (Fin.snoc t.2 t.1) else 0)=
        (if 𝒢 (Fin.snoc t.2 t.1) then F (Fin.snoc t.2 t.1) else 0)
      exact if_congr Fin.snoc_injective_iff.symm rfl rfl
theorem ML {n h:ℕ} (r:Setoid (Fin n)) (a:ℕ)
    (b:{b // b∈eW (α:=Fin h) r}) (c:Fin h) :
    (∀ i,b.val i≠c) ↔ ∀ j,(jF r h a b).val j≠c:=by
  constructor
  · intro hb j
    obtain ⟨i,hi⟩:=(k4 r) j
    have he:=congrFun (j5 r h a b) i
    simp only [cW,hi] at he
    have hv:(jF r h a b).val j=b.val i:=by
      apply Fin.ext
      omega
    simpa only [hv] using hb i
  · intro hb i
    have he:=congrFun (j5 r h a b) i
    simp only [cW] at he
    have hv:(jF r h a b).val (iF r i)=b.val i:=by
      apply Fin.ext
      omega
    simpa only [hv] using hb (iF r i)
theorem wR {n:ℕ} (r:Setoid (Fin n)) (h X:ℕ)
    (F:(Fin n → ℝ) → ℝ) :
    (∑ b∈eW (α:=Fin h) r,∑ c:Fin h,if ∀ i,b i≠c then
      (average X (fun m=>aO X F m (fun i=>h+1+(b i:ℕ))*theta (m+(h+1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ)
      else 0)=
    ∑ v∈aW (s:=𝒣 (Quotient r)+1) (h:=h) (fun _=>((h+1:ℕ):ℤ)),
      (average X (fun m=>aO X F m
        (cW (iF r) (fun _=>h+1) (fun j=>v j.castSucc))*
        theta (m+(h+1+(v (Fin.last _):ℕ)))):ℂ)/(𝒜 X:ℂ):=by
  classical
  rw [←OI]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  conv_lhs=>rw [←𝒿]
  conv_rhs=>rw [←𝒿]
  apply 𝓙 (jF r h ((h+1:ℕ):ℤ))
  intro b
  rw [j5 r h (h+1) b]
  apply 𝒡 rfl
  intro c _
  simp only [←ML r (h+1) b c]
theorem Cn (k6:dQ) {n:ℕ}
    {lam:ℝ} (c8:0<lam) (r:Setoid (Fin n))
    (F:(Fin n → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (jZ:rho<1/2) (cD:eo F rho)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)))
    (M:ℝ) (hM:0≤M) (hbound:∀ v,(∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X:ℕ=>∑ b∈eW (α:=Fin (aD lam X)) r,∑ c:Fin (aD lam X),
      if ∀ i,b i≠c then (average X (fun m=>aO X F m (fun i=>aD lam X+1+(b i:ℕ))*
        theta (m+(aD lam X+1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ) else 0) atTop
      (𝓝 ((lam:ℂ)^(𝒣 (Quotient r)+1)*dD
        (bU (aR (Fin n))
          (fun v=>(F v.ofLp:ℂ)) hF hFs)
        (dM (fun i=>(bT r i:ℤ))))):=by
  have ha:∀ᶠ X:ℕ in atTop,∀ _j:Fin (𝒣 (Quotient r)+1),
      aD lam X+1≤2*aD lam X:=by
    filter_upwards [nS c8] with X hX j
    exact hX
  have hh:=wN k6 c8 (iF r) (k4 r)
    (fun X _=>aD lam X+1) ha F rho i7 jZ cD hF hFs M hM hbound
  apply hh.congr'
  exact Eventually.of_forall fun X=>(wR r _ X F).symm
noncomputable def gG (X h:ℕ) (H:ℕ → Fin h → ℝ):ℝ :=
  average X (fun m=>∑ c:Fin h,H m c*theta (m+(h+1+(c:ℕ)))/𝒜 X)
theorem Bl {n X h:ℕ}
    (F:(Fin n → ℝ) → ℝ) (k:Setoid (Fin n) → ℝ) :
    (gG X h (fun m c=>e4 X h (h+1) F k (𝒝.erase c) m):ℂ)=
      ∑ b:Fin n → Fin h,(k (Setoid.ker b):ℂ)*∑ c:Fin h,if ∀ i,b i≠c then
        (average X (fun m=>aO X F m (fun i=>h+1+(b i:ℕ))*theta (m+(h+1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ)
        else 0:=by
  classical
  unfold gG e4
  simp only [𝓶,𝒥,and_true,𝓛,𝓊,
    iW,𝓉]
  rw [𝓏]
  apply 𝒡 rfl
  intro b _
  rw [𝒦]
  apply 𝒡 rfl
  intro c _
  by_cases hb:∀ i,b i≠c
  · simp only [if_pos hb]
    simp only [←mul_div_assoc,RP]
    simp only [mul_assoc,kJ,𝔁,𝒾]
  · simp only [if_neg hb,mul_zero,zero_mul,zero_div]
    simp [average]
theorem Fp (k6:dQ) {n:ℕ}
    {lam:ℝ} (c8:0<lam)
    (F:(Fin n → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (jZ:rho<1/2) (cD:eo F rho)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F)
    (k:Setoid (Fin n) → ℝ) :
    Tendsto (fun X:ℕ=>(gG X (aD lam X) (fun m c =>
      e4 X (aD lam X) (aD lam X+1) F k (𝒝.erase c) m):ℂ)) atTop
      (𝓝 (∑ r:Setoid (Fin n),(k r:ℂ)*((lam:ℂ)^(𝒣 (Quotient r)+1)*dD
        (bU (aR (Fin n))
          (fun v=>(F v.ofLp:ℂ)) (g6 F hF) (iQ F hFs))
        (j4 r)))):=by
  classical
  obtain ⟨M,hM⟩:=hFs.continuous.bounded_above_of_compact_support hF
  have hh:=tendsto_finsetSum 𝒝 (fun r _ =>
    (Cn k6 c8 r F rho i7 jZ cD
      (g6 F hF) (iQ F hFs) M
      ((norm_nonneg (F 0)).trans (hM 0)) (fun v _=>by simpa only [𝒭] using hM v)).const_mul (k r:ℂ))
  apply hh.congr'
  exact Eventually.of_forall (fun X=>by
    dsimp only
    rw [Bl]
    calc
      (∑ r:Setoid (Fin n),(k r:ℂ)*∑ b∈eW (α:=Fin (aD lam X)) r,
        ∑ c:Fin (aD lam X),if ∀ i,b i≠c then
        (average X (fun m=>aO X F m (fun i=>aD lam X+1+(b i:ℕ))*
          theta (m+(aD lam X+1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ) else 0) =
        ∑ r:Setoid (Fin n),∑ b∈eW (α:=Fin (aD lam X)) r,
          (k (Setoid.ker b):ℂ)*∑ c:Fin (aD lam X),if ∀ i,b i≠c then
            (average X (fun m=>aO X F m (fun i=>aD lam X+1+(b i:ℕ))*
              theta (m+(aD lam X+1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ) else 0:=by
        apply 𝒡 rfl
        intro r _
        rw [𝒦]
        apply 𝒡 rfl
        intro b hb
        rw [(nL r b).mp hb]
      _ = _:=Dx _
    apply 𝒡 (by ext b; simp)
    intro b _
    rfl)
theorem QJ {n p:ℕ} (X h a m:ℕ)
    (F:(Fin n → ℝ) → ℝ) (G:(Fin p → ℝ) → ℝ)
    (k:Setoid (Fin n) → ℝ) (l:Setoid (Fin p) → ℝ) (B:Finset (Fin h)) :
    e4 X h a F k B m*e4 X h a G l B m=
      e4 X h a (aY F G) (bC k l) B m:=by
  classical
  unfold e4
  rw [𝔂,←𝔏]
  apply 𝔌 (Fin.appendEquiv n p)
  · intro bc; simp
  intro bc _
  rw [show (Fin.appendEquiv n p) bc=Fin.append bc.1 bc.2 from rfl]
  simp only [bC,Dz,Bj]
  have he:(fun i=>a+((Fin.append bc.1 bc.2 i :Fin h):ℕ))=
      Fin.append (fun i=>a+(bc.1 i:ℕ)) (fun i=>a+(bc.2 i:ℕ)):=by
    funext i
    cases i using Fin.addCases <;> simp
  rw [he,zj]
  have hc:(∀ i,Fin.append bc.1 bc.2 i∈B) ↔ (∀ i,bc.1 i∈B) ∧ (∀ j,bc.2 j∈B):=by
    simp only [Fin.forall_fin_add,Fin.append_left,Fin.append_right]
  simp only [hc]
  split_ifs <;> simp_all
  all_goals ring
theorem Ee {n X:ℕ} (hX:2≤X) (h a m:ℕ)
    (F G:(Fin n → ℝ) → ℝ) (k:Setoid (Fin n) → ℝ) (B:Finset (Fin h))
    (hFG:∀ v,(∀ i,0≤v i) → F v=G v) :
    e4 X h a F k B m=e4 X h a G k B m:=by
  apply 𝒡 rfl
  intro b _
  rw [mD hX m _ F G hFG]
theorem DJ {n p X:ℕ} (hX:2≤X) (h a m:ℕ) {tau:ℝ}
    (f:(Fin n → ℝ) → ℝ) (g:(Fin p → ℝ) → ℝ)
    (hf:tsupport f⊆aP n tau) (hg:tsupport g⊆aP p tau)
    (k:Setoid (Fin n) → ℝ) (l:Setoid (Fin p) → ℝ) (B:Finset (Fin h)) :
    e4 X h a (aE tau f) k B m*
      e4 X h a (aE tau g) l B m=
    e4 X h a (aE (tau+tau) (aY f g)) (bC k l) B m:=by
  rw [QJ]
  apply Ee hX
  intro v hv
  let v1:=fun i:Fin n=>v (i.castAdd p)
  let v2:=fun i:Fin p=>v (i.natAdd n)
  have he:v=Fin.append v1 v2:=by
    funext i
    cases i using Fin.addCases <;> simp [v1,v2]
  rw [he,jN]
  exact (pJ f g hf hg v1 v2 (fun i=>hv _) (fun i=>hv _)).symm
theorem Qb {X h:ℕ} {H G:ℕ → Fin h → ℝ}
    (he:∀ m c,H m c=G m c):gG X h H=gG X h G:=by
  unfold gG
  congr 1
  funext m
  exact 𝒡 rfl fun c _=>by rw [he]
theorem Kz {α:Type*} (X h:ℕ) (S:Finset α)
    (H:α → ℕ → Fin h → ℝ) :
    gG X h (fun m c=>∑ i∈S,H i m c)=∑ i∈S,gG X h (H i):=by
  unfold gG
  simp only [𝓛,𝓊,iW]
  rw [𝓏]
theorem pO (k6:dQ) {n p:ℕ} {tau lam:ℝ}
    (iJ:0≤tau) (oR:2*tau<1/2) (c8:0<lam)
    (f:(Fin n → ℝ) → ℝ) (g:(Fin p → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hg:HasCompactSupport g)
    (hfs:ContDiff ℝ ∞ f) (hgs:ContDiff ℝ ∞ g)
    (hsf:tsupport f⊆aP n tau) (hsg:tsupport g⊆aP p tau) :
    Tendsto (fun X:ℕ=>(gG X (aD lam X) (fun m c =>
      e4 X (aD lam X) (aD lam X+1) (aE tau f) (aF n) (𝒝.erase c) m*
      e4 X (aD lam X) (aD lam X+1) (aE tau g) (aF p) (𝒝.erase c) m):ℂ))
      atTop (𝓝 ((lam:ℂ)*∑ r:Setoid (Fin (n+p)),
      (bC (aF n) (aF p) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*dW (tau+tau) (aY f g)
          (bF f g hf hg) (bZ f g hfs hgs) r))):=by
  have hh:=Fp k6 c8
    (aE (tau+tau) (aY f g)) (tau+tau) (by positivity) (by linarith)
    (jA _ _ (d9 f g hsf hsg))
    (f7 _ _ (bF f g hf hg))
    (gN _ _ (bF f g hf hg) (bZ f g hfs hgs))
    (bC (aF n) (aF p))
  have he:(∑ r:Setoid (Fin (n+p)),
      (bC (aF n) (aF p) r:ℂ)*
        ((lam:ℂ)^(𝒣 (Quotient r)+1)*dW (tau+tau) (aY f g)
          (bF f g hf hg) (bZ f g hfs hgs) r))=
      (lam:ℂ)*∑ r:Setoid (Fin (n+p)),
      (bC (aF n) (aF p) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*dW (tau+tau) (aY f g)
          (bF f g hf hg) (bZ f g hfs hgs) r):=by
    rw [𝒦]
    apply 𝒡 rfl
    intro r _
    rw [pow_succ]
    ring
  change Tendsto _ _ (𝓝 (∑ r:Setoid (Fin (n+p)),
      (bC (aF n) (aF p) r:ℂ)*
        ((lam:ℂ)^(𝒣 (Quotient r)+1)*dW (tau+tau) (aY f g)
          (bF f g hf hg) (bZ f g hfs hgs) r))) at hh
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  apply congrArg (fun z:ℝ=>(z:ℂ))
  symm
  apply Qb
  intro m c
  exact DJ hX _ _ m f g hsf hsg _ _ _
theorem zD (k6:dQ) {n:ℕ} {tau lam:ℝ}
    (iJ:0≤tau) (oR:2*tau<1/2) (c8:0<lam)
    (f:(Fin n → ℝ) → ℝ) (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f)
    (hsf:tsupport f⊆aP n tau) (hsym:g3 f) :
    Tendsto (fun X:ℕ=>gG X (aD lam X) (fun m c =>
      e4 X (aD lam X) (aD lam X+1) (aE tau f) (aF n) (𝒝.erase c) m^2))
      atTop (𝓝 (lam*alpha lam n*fG f)):=by
  have hh:=pO k6 iJ oR c8 f f hf hf hfs hfs hsf hsf
  rw [qW lam f hf hfs hsf hsym] at hh
  have hh':=𝓬.continuousAt.tendsto.comp hh
  simpa [𝒷,𝓿,←pow_two,mul_assoc] using hh'
theorem Ac (k6:dQ) {n p:ℕ} (hnp:n≠p) {tau lam:ℝ}
    (iJ:0≤tau) (oR:2*tau<1/2) (c8:0<lam)
    (f:(Fin n → ℝ) → ℝ) (g:(Fin p → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hg:HasCompactSupport g)
    (hfs:ContDiff ℝ ∞ f) (hgs:ContDiff ℝ ∞ g)
    (hsf:tsupport f⊆aP n tau) (hsg:tsupport g⊆aP p tau) :
    Tendsto (fun X:ℕ=>gG X (aD lam X) (fun m c =>
      e4 X (aD lam X) (aD lam X+1) (aE tau f) (aF n) (𝒝.erase c) m*
      e4 X (aD lam X) (aD lam X+1) (aE tau g) (aF p) (𝒝.erase c) m))
      atTop (𝓝 0):=by
  have hh:=pO k6 iJ oR c8 f g hf hg hfs hgs hsf hsg
  rw [rO hnp lam f g hf hg hfs hgs hsf hsg,mul_zero] at hh
  exact 𝓬.continuousAt.tendsto.comp hh
theorem Eh (k6:dQ) {tau lam:ℝ} {k:ℕ}
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ) (hf:dN tau k f)
    (iJ:0≤tau) (oR:2*tau<1/2) (c8:0<lam) :
    Tendsto (fun X:ℕ=>gG X (aD lam X) (fun m c=>lY tau lam k f X m c^2))
      atTop (𝓝 (lam*lZ lam k f)):=by
  classical
  let H:=fun (j:Fin (k+1)) X m (c:Fin (aD lam X)) =>
    e4 X (aD lam X) (aD lam X+1)
      (aE tau (f j)) (aF j) (𝒝.erase c) m
  have hp (i j:Fin (k+1)) :
      Tendsto (fun X:ℕ=>gG X (aD lam X) (fun m c=>H i X m c*H j X m c)) atTop
        (𝓝 (if i=j then lam*alpha lam i*fG (f i) else 0)):=by
    have hfi:=hf.2.1 i (by omega:(i:ℕ)≤k)
    have hfj:=hf.2.1 j (by omega:(j:ℕ)≤k)
    by_cases hij:i=j
    · subst j
      simp only [↓reduceIte]
      simpa only [H,pow_two] using zD k6 iJ oR c8
        (f i) hfi.2.1 hfi.1 hfi.2.2.1 hfi.2.2.2
    · simp only [if_neg hij]
      have hne:(i:ℕ)≠(j:ℕ):=fun h=>hij (Fin.ext h)
      exact Ac k6 hne iJ oR c8
        (f i) (f j) hfi.2.1 hfj.2.1 hfi.1 hfj.1 hfi.2.2.1 hfj.2.2.1
  have hs:=tendsto_finsetSum 𝒝 fun i _ =>
    tendsto_finsetSum 𝒝 fun j _=>hp i j
  have he (X:ℕ):gG X (aD lam X) (fun m c=>lY tau lam k f X m c^2)=
      ∑ i:Fin (k+1),∑ j:Fin (k+1),gG X (aD lam X) (fun m c=>H i X m c*H j X m c):=by
    simp only [lY,pow_two,𝓛,𝒦,Kz]
    rw [𝓏]
  simp only [𝕤,𝒥,↓reduceIte] at hs
  have hv:(∑ i:Fin (k+1),lam*alpha lam i*fG (f i))=lam*lZ lam k f:=by
    simp only [mul_assoc,←𝒦]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j:ℕ=>alpha lam j*fG (f j)) (k+1)
  rw [hv] at hs
  exact hs.congr' (Eventually.of_forall fun X=>(he X).symm)
theorem Tm (X h m:ℕ) :
    detector X (𝒩 h (2*h)) m=
      (∑ c:Fin h,theta (m+(h+1+(c:ℕ))))/𝒜 X:=by
  unfold detector
  congr 1
  have he:𝒩 h (2*h)=𝔗 (h+1) (h+1+h):=by
    ext i
    simp only [𝒪,𝓸]
    omega
  rw [he,𝔳]
  simp only [𝖑]
  symm
  exact Fin.sum_univ_eq_sum_range (fun c:ℕ=>theta (m+(h+1+c))) h
theorem tM {tau lam:ℝ} {k X:ℕ}
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ) (hf:dN tau k f)
    (iJ:tau<1) (hX:2≤X) (hk:k≤aD lam X) :
    average X (fun m=>jz tau lam k f X m^2*
      detector X (𝒩 (aD lam X) (2*aD lam X)) m)=
      gG X (aD lam X) (fun m c=>lY tau lam k (mO f) X m c^2):=by
  classical
  unfold gG average
  congr 1
  apply 𝒡 rfl
  intro m hm
  simp only [Tm,←mul_div_assoc,𝒦,𝓊]
  apply 𝒡 rfl
  intro c _
  by_cases hp:𝒯 (m+(aD lam X+1+(c:ℕ)))
  · rw [Fo hf iJ hX hk (𝒪.mp hm).1 c hp]
  · simp [theta,hp]
theorem vQ (k6:dQ) {tau lam:ℝ} {k:ℕ}
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ) (hf:dN tau k f)
    (iJ:0≤tau) (oR:2*tau<1/2) (c8:0<lam) :
    Tendsto (fun X:ℕ=>average X (fun m=>jz tau lam k f X m^2*
      detector X (𝒩 (aD lam X) (2*aD lam X)) m))
      atTop (𝓝 (Oc lam k f)):=by
  have hh:=Eh k6 (mO f) (pN hf)
    iJ oR c8
  change Tendsto _ _ (𝓝 (Oc lam k f)) at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2,(lH c8).eventually_ge_atTop k] with X hX hk
  exact (tM f hf (by linarith) hX hk).symm
theorem qZ {n:ℕ} (e:Equiv.Perm (Fin n)) {tau:ℝ}
    (f:(Fin n → ℝ) → ℝ) (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f)
    (hsupp:tsupport f ⊆ aP n tau) (hsym:∀ y,f (y ∘ e)=f y)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin (n+n)) =>
      (aE (tau+tau) (aY f f) v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin (n+n)) =>
      (aE (tau+tau) (aY f f) v.ofLp:ℂ))) :
    dD (bU (aR (Fin (n+n)))
      (fun v=>(aE (tau+tau) (aY f f) v.ofLp:ℂ)) hF hFs)
      (cP (bR e) 𝒝) = (fG f:ℂ):=by
  rw [xW]
  have he:(∫ y,dL (e9 (Fin (n+n)))
      (fun v:EuclideanSpace ℝ (Fin (n+n)) =>
        (aE (tau+tau) (aY f f) v.ofLp:ℂ)) (jt (l7 e) y)
      ∂c9 (Fin n)) =
      ∫ y,(f y^2:ℂ) ∂c9 (Fin n):=by
    apply integral_congr_ae
    rw [jh]
    filter_upwards [ae_restrict_mem (MeasurableSet.pi 𝕪 (fun _ _=>measurableSet_Ioi))] with y hy
    rw [m7 (tau+tau) (aY f f)
      (bF f f hf hf) (bZ f f hfs hfs)
      (d9 f f hsupp hsupp)]
    · rw [qN,jN,hsym,pow_two]
      simp only [𝒾]
    · intro i
      rw [qN]
      cases i using Fin.addCases with
      | left i=>simpa using (hy i (𝔐 i)).le
      | right i=>simpa using (hy (e i) (𝔐 (e i))).le
  rw [he]
  simp_rw [←𝓷]
  rw [integral_complex_ofReal,jh]
  congr 1
  unfold fG
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hfz:f y=0:=by
    by_contra hne
    exact hy (fun i _=>(hsupp (subset_tsupport f hne)).1 i)
  simp [hfz]
theorem Ql {n d:ℕ} (f:(Fin n → ℝ) → ℝ) (g:(Fin d → ℝ) → ℝ) :
    fG (aY f g)=fG f*fG g:=by
  unfold fG
  rw [←(mK n d).integral_comp
    (kR n d).measurableEmbedding]
  simp only [sw,jN,mul_pow]
  rw [Measure.volume_eq_prod]
  exact integral_prod_mul (fun x=>f x^2) (fun y=>g y^2)
noncomputable def lT {n:ℕ} (e:Equiv.Perm (Fin n)) (d:ℕ):Equiv.Perm (Fin (n+d)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e (Equiv.refl (Fin d))).trans finSumFinEquiv)
@[simp] theorem M8 {n d:ℕ} (e:Equiv.Perm (Fin n)) (i:Fin n) :
    lT e d (i.castAdd d)=(e i).castAdd d:=by
  simp [lT]
@[simp] theorem LO {n d:ℕ} (e:Equiv.Perm (Fin n)) (i:Fin d) :
    lT e d (i.natAdd n)=i.natAdd n:=by
  simp [lT]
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
theorem LQ {n d:ℕ} (e:Equiv.Perm (Fin n))
    (f:(Fin n → ℝ) → ℝ) (g:(Fin d → ℝ) → ℝ)
    (hf:∀ y,f (y ∘ e)=f y) (v:Fin (n+d) → ℝ) :
    aY f g (v ∘ lT e d)=aY f g v:=by
  simp only [aY,𝓅,M8,LO]
  congr 1
  exact hf (fun i=>v (i.castAdd d))
noncomputable def kD {n:ℕ} {α:Type*} (a:Fin n → α) (d:ℕ) :
    Fin (n+d) → α ⊕ Fin d:=Fin.append (Sum.inl ∘ a) Sum.inr
@[simp] theorem zE {n d:ℕ} {α:Type*} (a:Fin n → α) (i:Fin n) :
    kD a d (i.castAdd d)=Sum.inl (a i):=by simp [kD]
@[simp] theorem wS {n d:ℕ} {α:Type*} (a:Fin n → α) (i:Fin d) :
    kD a d (i.natAdd n)=Sum.inr i:=by simp [kD]
theorem Ak {n:ℕ} {α:Type*} (a:Fin n → α) (d:ℕ)
    (ha:𝒢 a):𝒢 (kD a d):=by
  intro i j h
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [zE,wS,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl] at h
  · exact congrArg (Fin.castAdd d) (ha h)
  · exact congrArg (Fin.natAdd n) h
theorem OJ {n p:ℕ} {α:Type*} (a:Fin n → α) (b:Fin p → α)
    (d:ℕ) (hab:𝒳 a≠𝒳 b) :
    𝒳 (kD a d)≠𝒳 (kD b d):=by
  intro he
  apply hab
  ext x
  have hh:∀ {n:ℕ} (a:Fin n → α),Sum.inl x∈𝒳 (kD a d) ↔ x∈𝒳 a:=by
    intro n a
    constructor
    · rintro ⟨i,hi⟩
      cases i using Fin.addCases with
      | left i=>exact ⟨i,by simpa using hi⟩
      | right i=>simp at hi
    · rintro ⟨i,rfl⟩; exact ⟨i.castAdd d,by simp⟩
  rw [←hh a,←hh b,he]
noncomputable def j8 {n p:ℕ} (r:Setoid (Fin (n+p))) (d:ℕ) :
    Fin ((n+d)+(p+d)) → ℕ ⊕ Fin d :=
  Fin.append (kD (fun i:Fin n=>bT r (i.castAdd p)) d)
    (kD (fun i:Fin p=>bT r (i.natAdd n)) d)
noncomputable def kN {n p:ℕ} (r:Setoid (Fin (n+p))) (d:ℕ) :
    Finset (Finset (Fin ((n+d)+(p+d)))):=by
  classical
  exact cP (j8 r d) (𝒝.image (j8 r d))
theorem zF {n d:ℕ} (i:Fin n) (j:Fin d):i.castAdd d≠j.natAdd n:=by
  intro h
  have hh:=congrArg Fin.val h
  simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
  have hi:=i.isLt
  omega
theorem Jx {n d:ℕ} (i:Fin d) (j:Fin n):i.natAdd n≠j.castAdd d :=
  (zF j i).symm
theorem MO {n d:ℕ} (e:Equiv.Perm (Fin n)) :
    kN (n:=n) (p:=n) (dG e) d=
      cP (bR (lT e d)) 𝒝:=by
  classical
  have he:=wL (j8 (n:=n) (p:=n) (dG e) d)
    (bR (lT e d))
  have hh:∀ i j,j8 (n:=n) (p:=n) (dG e) d i=j8 (n:=n) (p:=n) (dG e) d j ↔
      bR (lT e d) i=bR (lT e d) j:=by
    intro i j
    have hr (i j:Fin (n+n)):bT (dG e) i=bT (dG e) j ↔
        bR e i=bR e j:=by
      change (Setoid.ker (bT (dG e))) i j ↔ _
      rw [n6]
      rfl
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [j8,Fin.append_left,Fin.append_right,bR] <;>
      rename_i i j <;> cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [zE,wS,M8,LO,
        Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Fin.castAdd_inj,Fin.natAdd_inj,
        hr,bR,Fin.append_left,Fin.append_right,Ł,Equiv.apply_eq_iff_eq,
        zF,Jx]
  have he':kN (dG e) d=
      cP (bR (lT e d))
        (𝒝.image (bR (lT e d))):=by
    ext S
    simpa only [kN,dK] using 𝔷.mp (he hh) S
  rw [he']
  congr 1
  ext i
  simp only [𝒱,𝒥,true_and,iff_true]
  exact ⟨i.castAdd (n+d),by simp [bR]⟩
noncomputable def k5 {n p d:ℕ} (f:(Fin n → ℝ) → ℝ)
    (g:(Fin p → ℝ) → ℝ) (w:(Fin d → ℝ) → ℝ) :
    (Fin ((n+d)+(p+d)) → ℝ) → ℝ:=aY (aY f w) (aY g w)
theorem jB {n p d:ℕ} (f:(Fin n → ℝ) → ℝ)
    (g:(Fin p → ℝ) → ℝ) (w:(Fin d → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hg:HasCompactSupport g) (hw:HasCompactSupport w) :
    HasCompactSupport (k5 f g w) :=
  bF _ _ (bF f w hf hw) (bF g w hg hw)
theorem m9 {n p d:ℕ} (f:(Fin n → ℝ) → ℝ)
    (g:(Fin p → ℝ) → ℝ) (w:(Fin d → ℝ) → ℝ)
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (hw:ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (k5 f g w) :=
  bZ _ _ (bZ f w hf hw) (bZ g w hg hw)
noncomputable def jQ {n p d:ℕ} (tau sigma:ℝ)
    (f:(Fin n → ℝ) → ℝ) (g:(Fin p → ℝ) → ℝ) (w:(Fin d → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hg:HasCompactSupport g) (hw:HasCompactSupport w)
    (hfs:ContDiff ℝ ∞ f) (hgs:ContDiff ℝ ∞ g) (hws:ContDiff ℝ ∞ w)
    (r:Setoid (Fin (n+p))):ℂ :=
  dD (bU (aR (Fin ((n+d)+(p+d))))
    (fun v=>(aE ((tau+sigma)+(tau+sigma)) (k5 f g w) v.ofLp:ℂ))
    (g6 _ (f7 _ _ (jB f g w hf hg hw)))
    (iQ _ (gN _ _
      (jB f g w hf hg hw) (m9 f g w hfs hgs hws))))
      (kN r d)
theorem vq {n p d:ℕ} {tau sigma:ℝ}
    (f:(Fin n → ℝ) → ℝ) (g:(Fin p → ℝ) → ℝ) (w:(Fin d → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hg:HasCompactSupport g) (hw:HasCompactSupport w)
    (hfs:ContDiff ℝ ∞ f) (hgs:ContDiff ℝ ∞ g) (hws:ContDiff ℝ ∞ w)
    (hsf:tsupport f⊆aP n tau) (hsg:tsupport g⊆aP p tau)
    (hsw:tsupport w⊆aP d sigma)
    (r:Setoid (Fin (n+p)))
    (hl:Setoid.comap (Fin.castAdd p) r=⊥) (hr:Setoid.comap (Fin.natAdd n) r=⊥)
    (hne:𝒳 (fun i:Fin n=>bT r (i.castAdd p))≠
      𝒳 (fun i:Fin p=>bT r (i.natAdd n))) :
    jQ tau sigma f g w hf hg hw hfs hgs hws r=0:=by
  unfold jQ
  convert mL (aY f w) (aY g w)
    (bF f w hf hw) (bF g w hg hw)
    (bZ f w hfs hws) (bZ g w hgs hws)
    (d9 f w hsf hsw) (d9 g w hsg hsw)
    (kD _ d) (kD _ d)
    (Ak _ d (jS r hl))
    (Ak _ d (jO r hr))
    (OJ _ _ d hne)
    (g6 _ (f7 _ _ (jB f g w hf hg hw)))
    (iQ _ (gN _ _ (jB f g w hf hg hw)
      (m9 f g w hfs hgs hws))) using 1
  congr 2
  ext x
  simp only [kN,j8,dK]
theorem MQ {n d:ℕ} {tau sigma:ℝ}
    (f:(Fin n → ℝ) → ℝ) (w:(Fin d → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hw:HasCompactSupport w)
    (hfs:ContDiff ℝ ∞ f) (hws:ContDiff ℝ ∞ w)
    (hsf:tsupport f⊆aP n tau) (hsw:tsupport w⊆aP d sigma)
    (hsym:g3 f) (e:Equiv.Perm (Fin n)) :
    jQ tau sigma f f w hf hf hw hfs hfs hws (dG e)=
      (fG f*fG w:ℂ):=by
  unfold jQ
  rw [MO]
  have hh:=qZ (lT e d) (aY f w)
    (bF f w hf hw) (bZ f w hfs hws)
    (d9 f w hsf hsw) (LQ e f w (fun y=>hsym e y))
    (g6 _ (f7 _ _ (jB f f w hf hf hw)))
    (iQ _ (gN _ _ (jB f f w hf hf hw)
      (m9 f f w hfs hfs hws)))
  rw [Ql,𝒾] at hh
  convert hh using 1
  rfl
noncomputable def gO (s d h:ℕ):Fin (s+d) → ℕ :=
  Fin.append (fun _=>h+1) (fun _=>1)
theorem Rk {s d h:ℕ} (u:Fin s → Fin h) (v:Fin d → Fin h) :
    Fin.append u v∈aW (fun j=>(gO s d h j:ℤ)) ↔
      u∈aW (fun _=>((h+1:ℕ):ℤ)) ∧ v∈aW (fun _=>(1:ℤ)):=by
  classical
  simp only [aW,𝒞,𝒥,true_and]
  constructor
  · intro hu
    constructor
    · intro i j hij
      have he:cw (fun k=>(gO s d h k:ℤ)) (Fin.append u v) (i.castAdd d)=
          cw (fun k=>(gO s d h k:ℤ)) (Fin.append u v) (j.castAdd d):=by
        simpa [cw,gO] using hij
      exact Fin.castAdd_inj.mp (hu he)
    · intro i j hij
      have he:cw (fun k=>(gO s d h k:ℤ)) (Fin.append u v) (i.natAdd s)=
          cw (fun k=>(gO s d h k:ℤ)) (Fin.append u v) (j.natAdd s):=by
        simpa [cw,gO] using hij
      have he':=congrArg Fin.val (hu he)
      simp only [Fin.val_natAdd] at he'
      exact Fin.ext (Nat.add_left_cancel he')
  · rintro ⟨hu,hv⟩ i j hij
    cases i using Fin.addCases with
    | left i =>
      cases j using Fin.addCases with
      | left j =>
        congr 1
        apply hu
        simpa [cw,gO] using hij
      | right j =>
        have hi:=(u i).isLt
        have hj:=(v j).isLt
        simp only [cw,gO,Fin.append_left,Fin.append_right,𝓣,𝓱] at hij
        omega
    | right i =>
      cases j using Fin.addCases with
      | left j =>
        have hi:=(v i).isLt
        have hj:=(u j).isLt
        simp only [cw,gO,Fin.append_left,Fin.append_right,𝓣,𝓱] at hij
        omega
      | right j =>
        congr 1
        apply hv
        simpa [cw,gO] using hij
noncomputable def Tv (s d h:ℕ) :
    ({u // u∈aW (s:=s) (h:=h) (fun _=>((h+1:ℕ):ℤ))} ×
      {v // v∈aW (s:=d) (h:=h) (fun _=>(1:ℤ))}) ≃
    {u // u∈aW (s:=s+d) (h:=h) (fun j=>(gO s d h j:ℤ))} where
  toFun t:=⟨Fin.append t.1.1 t.2.1,(Rk t.1.1 t.2.1).mpr ⟨t.1.2,t.2.2⟩⟩
  invFun v:=by
    let v1:=fun i:Fin s=>v.1 (i.castAdd d)
    let v2:=fun i:Fin d=>v.1 (i.natAdd s)
    have he:Fin.append v1 v2=v.1:=by
      funext i
      cases i using Fin.addCases <;> simp [v1,v2]
    have hv:v1∈aW (fun _=>((h+1:ℕ):ℤ)) ∧ v2∈aW (fun _=>(1:ℤ)) :=
      (Rk v1 v2).mp (he.symm ▸ v.2)
    exact (⟨v1,hv.1⟩,⟨v2,hv.2⟩)
  left_inv t:=by
    apply Prod.ext <;> apply Subtype.ext <;> funext i <;> simp
  right_inv v:=by
    apply Subtype.ext
    funext i
    cases i using Fin.addCases <;> simp
theorem R6 {s d h:ℕ} {K:Type*} [AddCommMonoid K]
    (F:(Fin (s+d) → Fin h) → K) :
    (∑ u∈aW (s:=s) (h:=h) (fun _=>((h+1:ℕ):ℤ)),
      ∑ v∈aW (s:=d) (h:=h) (fun _=>(1:ℤ)),F (Fin.append u v))=
      ∑ w∈aW (s:=s+d) (h:=h) (fun j=>(gO s d h j:ℤ)),F w:=by
  classical
  conv_lhs=>rw [←𝒿]; arg 2; ext u; rw [←𝒿]
  conv_rhs=>rw [←𝒿]
  calc
    _ = ∑ t:{u // u∈aW (s:=s) (h:=h) (fun _=>((h+1:ℕ):ℤ))} ×
      {v // v∈aW (s:=d) (h:=h) (fun _=>(1:ℤ))},F (Fin.append t.1.val t.2.val) :=
        (𝓫 _).symm
    _ = _:=𝓙 (Tv s d h) _ _ (fun _=>rfl)
theorem MW {lam:ℝ} (c8:0<lam) (s d:ℕ) :
    ∀ᶠ X:ℕ in atTop,∀ j,gO s d (aD lam X) j≤2*aD lam X:=by
  filter_upwards [nS c8] with X hX j
  cases j using Fin.addCases with
  | left j=>simpa only [gO,Fin.append_left] using hX
  | right j=>simp only [gO,Fin.append_right]; omega
noncomputable def jK {n p:ℕ} (r:Setoid (Fin (n+p))) (d:ℕ) :
    Fin ((n+d)+(p+d)) → Fin (𝒣 (Quotient r)+d) :=
  Fin.append
    (Fin.append (fun i:Fin n=>(iF r (i.castAdd p)).castAdd d) (Fin.natAdd _))
    (Fin.append (fun i:Fin p=>(iF r (i.natAdd n)).castAdd d) (Fin.natAdd _))
theorem KD {n p:ℕ} (r:Setoid (Fin (n+p))) (d:ℕ) :
    𝓨 (jK r d):=by
  intro i
  cases i using Fin.addCases with
  | left i =>
    obtain ⟨j,hj⟩:=k4 r i
    cases j using Fin.addCases with
    | left j=>exact ⟨(j.castAdd d).castAdd (p+d),by simp [jK,hj]⟩
    | right j=>exact ⟨(j.castAdd d).natAdd (n+d),by simp [jK,hj]⟩
  | right i=>exact ⟨(i.natAdd n).castAdd (p+d),by simp [jK]⟩
noncomputable def lO {n p d h:ℕ} (b:Fin (n+p) → Fin h) (c:Fin d → Fin h) :
    Fin ((n+d)+(p+d)) → ℕ :=
  Fin.append
    (Fin.append (fun i:Fin n=>h+1+(b (i.castAdd p):ℕ)) (fun i=>1+(c i:ℕ)))
    (Fin.append (fun i:Fin p=>h+1+(b (i.natAdd n):ℕ)) (fun i=>1+(c i:ℕ)))
theorem RM {n p d h:ℕ} (r:Setoid (Fin (n+p)))
    (b:{b // b∈eW (α:=Fin h) r}) (c:Fin d → Fin h) :
    cW (jK r d) (gO _ d h)
      (Fin.append (jF r h (h+1) b).val c)=lO b.val c:=by
  funext i
  have hb:=j5 r h (h+1) b
  cases i using Fin.addCases <;> rename_i i <;> cases i using Fin.addCases <;>
    simp only [jK,lO,Fin.append_left,Fin.append_right,cW,
      gO,Fin.append_left,Fin.append_right]
  · exact congrFun hb _
  · exact congrFun hb _
theorem LV {n p d h X:ℕ} (r:Setoid (Fin (n+p)))
    (F:(Fin ((n+d)+(p+d)) → ℝ) → ℝ) :
    (∑ b∈eW (α:=Fin h) r,∑ c∈aW (s:=d) (h:=h) (fun _=>(1:ℤ)),
      (average X (fun m=>aO X F m (lO b c)):ℂ))=
    ∑ v∈aW (s:=𝒣 (Quotient r)+d) (h:=h)
      (fun j=>(gO _ d h j:ℤ)),
      (average X (fun m=>aO X F m (cW (jK r d)
        (gO _ d h) v)):ℂ):=by
  classical
  rw [←R6]
  conv_lhs=>rw [←𝒿]
  conv_rhs=>rw [←𝒿]
  apply 𝓙 (jF r h ((h+1:ℕ):ℤ))
  intro b
  apply 𝒡 rfl
  intro c _
  have he:=RM r b c
  convert congrArg (fun sh=>(average X (fun m=>aO X F m sh):ℂ)) he.symm using 1
  norm_cast
theorem LW {n d:ℕ} {tau sigma:ℝ} (lam:ℝ)
    (f:(Fin n → ℝ) → ℝ) (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f)
    (hsf:tsupport f⊆aP n tau) (hsym:g3 f)
    (w:(Fin d → ℝ) → ℝ) (hw:HasCompactSupport w) (hws:ContDiff ℝ ∞ w)
    (hsw:tsupport w⊆aP d sigma) :
    (∑ r:Setoid (Fin (n+n)),
      (bC (aF n) (aF n) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*jQ tau sigma f f w hf hf hw hfs hfs hws r))=
      (alpha lam n*fG f*fG w:ℂ):=by
  classical
  let A:=fun r:Setoid (Fin (n+n)) =>
      (bC (aF n) (aF n) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*jQ tau sigma f f w hf hf hw hfs hfs hws r)
  have hz:∀ r,r∉𝒳 (@dG n) → A r=0:=by
    intro r hr
    by_cases hl:Setoid.comap (Fin.castAdd n) r=⊥
    · by_cases hr':Setoid.comap (Fin.natAdd n) r=⊥
      · have hne:𝒳 (fun i:Fin n=>bT r (i.castAdd n))≠
            𝒳 (fun i:Fin n=>bT r (i.natAdd n)):=by
          intro he
          obtain ⟨e,rfl⟩:=Ez r hl hr' he
          exact hr ⟨e,rfl⟩
        simp only [A,vq f f w hf hf hw hfs hfs hws hsf hsf hsw r hl hr' hne,mul_zero]
      · simp only [A,bC,aF,if_neg hr',mul_zero,𝒹,zero_mul]
    · simp only [A,bC,aF,if_neg hl,zero_mul,𝒹]
  have hv:∀ e:Equiv.Perm (Fin n),A (dG e)=
      ((n.factorial:ℂ)⁻¹)^2*((lam:ℂ)^n*((fG f:ℂ)*(fG w:ℂ))):=by
    intro e
    simp only [A,bC,Ew,DB,aF,
      ↓reduceIte,𝒾,𝔖,𝓀,
      rJ,MQ f w hf hw hfs hws hsf hsw hsym e,𝒾,pow_two]
  have hh:=DG _ A hz hv
  change (∑ r,A r)=_
  rw [hh]
  have hn:(n.factorial:ℂ)≠0:=by exact_mod_cast n.factorial_ne_zero
  simp only [alpha,𝔁,𝓷,𝓀]
  field_simp
theorem MY {m n d:ℕ} (hmn:m≠n) {tau sigma:ℝ} (lam:ℝ)
    (f:(Fin m → ℝ) → ℝ) (g:(Fin n → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hg:HasCompactSupport g)
    (hfs:ContDiff ℝ ∞ f) (hgs:ContDiff ℝ ∞ g)
    (hsf:tsupport f⊆aP m tau) (hsg:tsupport g⊆aP n tau)
    (w:(Fin d → ℝ) → ℝ) (hw:HasCompactSupport w) (hws:ContDiff ℝ ∞ w)
    (hsw:tsupport w⊆aP d sigma) :
    (∑ r:Setoid (Fin (m+n)),
      (bC (aF m) (aF n) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*jQ tau sigma f g w hf hg hw hfs hgs hws r))=0:=by
  apply 𝔘
  intro r _
  by_cases hl:Setoid.comap (Fin.castAdd n) r=⊥
  · by_cases hr:Setoid.comap (Fin.natAdd m) r=⊥
    · have hne:𝒳 (fun i:Fin m=>bT r (i.castAdd n))≠
          𝒳 (fun i:Fin n=>bT r (i.natAdd m)):=by
        intro he
        exact hmn (BT _ _ (jS r hl)
          (jO r hr) he)
      rw [vq f g w hf hg hw hfs hgs hws hsf hsg hsw r hl hr hne,mul_zero,mul_zero]
    · simp only [bC,aF,if_neg hr,mul_zero,𝒹,zero_mul]
  · simp only [bC,aF,if_neg hl,zero_mul,𝒹]
theorem OL {n p:ℕ} (r:Setoid (Fin (n+p))) (d:ℕ) :
    dM (fun i=>((jK r d i).val:ℤ))=kN r d:=by
  classical
  have he:∀ i j,(jK r d i).val=(jK r d j).val ↔
      j8 r d i=j8 r d j:=by
    intro i j
    rw [Fin.val_inj]
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [j8,jK,Fin.append_left,Fin.append_right] <;>
      rename_i i j <;> cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right,zE,wS,
        Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Fin.castAdd_inj,Fin.natAdd_inj,
        zF,Jx,bT,iF,Fin.val_inj]
  ext S
  simp only [dM,kN,dK,Ĥ,he]
theorem QN {n p d:ℕ} {lam:ℝ} (c8:0<lam)
    (r:Setoid (Fin (n+p)))
    (F:(Fin ((n+(d+1))+(p+(d+1))) → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (qG:rho<1) (cD:eo F rho)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin ((n+(d+1))+(p+(d+1))))=>(F v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin ((n+(d+1))+(p+(d+1))))=>(F v.ofLp:ℂ)))
    (M:ℝ) (hM:0≤M) (hbound:∀ v,(∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X:ℕ=>∑ b∈eW (α:=Fin (aD lam X)) r,
      ∑ c∈aW (s:=d+1) (h:=aD lam X) (fun _=>(1:ℤ)),
        (average X (fun m=>aO X F m (lO b c)):ℂ)) atTop
      (𝓝 ((lam:ℂ)^(𝒣 (Quotient r)+(d+1))*dD
        (bU (aR (Fin ((n+(d+1))+(p+(d+1)))))
          (fun v=>(F v.ofLp:ℂ)) hF hFs) (kN r (d+1)))):=by
  have hh:=tJ c8 (jK r (d+1))
    (KD r (d+1)) (fun X=>gO _ (d+1) (aD lam X))
    (MW c8 _ (d+1)) F rho i7 qG cD hF hFs M hM hbound
  convert hh using 1
  · funext X
    exact LV r F
  · congr 3
    exact (OL (n:=n) (p:=p) r (d+1)).symm
noncomputable def jo {d:ℕ} (X h:ℕ) (H:ℕ → ℝ)
    (W:(Fin d → ℝ) → ℝ):ℝ :=
  average X (fun m=>∑ c∈aW (s:=d) (h:=h) (fun _=>(1:ℤ)),
    H m * aO X W m (fun i=>1+(c i:ℕ))^2)
theorem MZ {d:ℕ} {α:Type*} (X h:ℕ) (S:Finset α)
    (H:α → ℕ → ℝ) (W:(Fin d → ℝ) → ℝ) :
    jo X h (fun m=>∑ i∈S,H i m) W=∑ i∈S,jo X h (H i) W:=by
  unfold jo
  simp only [𝓛,iW]
  rw [𝓏]
theorem OO {n p d X h:ℕ} {tau sigma:ℝ} (hX:2≤X)
    (f:(Fin n → ℝ) → ℝ) (g:(Fin p → ℝ) → ℝ) (w:(Fin d → ℝ) → ℝ)
    (hsf:tsupport f⊆aP n tau) (hsg:tsupport g⊆aP p tau)
    (hsw:tsupport w⊆aP d sigma)
    (M:ℕ) (b:Fin (n+p) → Fin h) (c:Fin d → Fin h) :
    aO X (aE ((tau+sigma)+(tau+sigma)) (k5 f g w)) M (lO b c)=
      aO X (aE tau f) M (fun i=>h+1+(b (i.castAdd p):ℕ))*
      aO X (aE tau g) M (fun i=>h+1+(b (i.natAdd n):ℕ))*
      aO X (aE sigma w) M (fun i=>1+(c i:ℕ))^2:=by
  unfold k5 lO
  rw [k8 _ _ (d9 f w hsf hsw)
    (d9 g w hsg hsw) hX,
    k8 f w hsf hsw hX,
    k8 g w hsg hsw hX]
  ring
theorem OP {n p d X:ℕ} {tau sigma:ℝ} (hX:2≤X) (h:ℕ)
    (f:(Fin n → ℝ) → ℝ) (g:(Fin p → ℝ) → ℝ) (w:(Fin d → ℝ) → ℝ)
    (hsf:tsupport f⊆aP n tau) (hsg:tsupport g⊆aP p tau)
    (hsw:tsupport w⊆aP d sigma)
    (k:Setoid (Fin n) → ℝ) (l:Setoid (Fin p) → ℝ) :
    (jo X h (fun m=>cE X h (h+1) (aE tau f) k m*
      cE X h (h+1) (aE tau g) l m) (aE sigma w):ℂ)=
      ∑ b:Fin (n+p) → Fin h,(bC k l (Setoid.ker b):ℂ)*
        ∑ c∈aW (s:=d) (h:=h) (fun _=>(1:ℤ)),
        (average X (fun m=>aO X (aE ((tau+sigma)+(tau+sigma))
          (k5 f g w)) m (lO b c)):ℂ):=by
  have he (m:ℕ) (c:Fin d → Fin h) :
      cE X h (h+1) (aE tau f) k m*
      cE X h (h+1) (aE tau g) l m*
      aO X (aE sigma w) m (fun i=>1+(c i:ℕ))^2=
      ∑ b:Fin (n+p) → Fin h,bC k l (Setoid.ker b)*
        aO X (aE ((tau+sigma)+(tau+sigma)) (k5 f g w)) m (lO b c):=by
    simp only [cE,𝓛,𝒦]
    rw [𝓏,←𝔏]
    apply 𝔌 (Fin.appendEquiv n p)
    · intro bc; simp
    intro bc _
    rw [show (Fin.appendEquiv n p) bc=Fin.append bc.1 bc.2 from rfl,
      OO hX f g w hsf hsg hsw]
    simp only [bC,Dz,Bj,Fin.append_left,Fin.append_right]
    ring
  unfold jo
  simp only [he,iW,kJ,𝓉,𝒾]
  rw [𝓏]
  apply 𝒡 rfl
  intro b _
  rw [𝒦]
theorem QO {n p d:ℕ} {lam:ℝ} (c8:0<lam)
    (F:(Fin ((n+(d+1))+(p+(d+1))) → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (qG:rho<1) (cD:eo F rho)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin ((n+(d+1))+(p+(d+1))))=>(F v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin ((n+(d+1))+(p+(d+1))))=>(F v.ofLp:ℂ)))
    (M:ℝ) (hM:0≤M) (hbound:∀ v,(∀ i,0≤v i) → |F v|≤M)
    (k:Setoid (Fin (n+p)) → ℝ) :
    Tendsto (fun X:ℕ=>∑ b:Fin (n+p) → Fin (aD lam X),(k (Setoid.ker b):ℂ)*
      ∑ c∈aW (s:=d+1) (h:=aD lam X) (fun _=>(1:ℤ)),
        (average X (fun m=>aO X F m (lO b c)):ℂ)) atTop
      (𝓝 (∑ r:Setoid (Fin (n+p)),(k r:ℂ)*((lam:ℂ)^(𝒣 (Quotient r)+(d+1))*dD
        (bU (aR (Fin ((n+(d+1))+(p+(d+1)))))
          (fun v=>(F v.ofLp:ℂ)) hF hFs) (kN r (d+1))))):=by
  have hh:=tendsto_finsetSum 𝒝 (fun r _ =>
    (QN c8 r F rho i7 qG cD hF hFs M hM hbound).const_mul (k r:ℂ))
  apply hh.congr'
  exact Eventually.of_forall fun X=>by
    dsimp only
    calc
      (∑ r:Setoid (Fin (n+p)),(k r:ℂ)*∑ b∈eW (α:=Fin (aD lam X)) r,
        ∑ c∈aW (s:=d+1) (h:=aD lam X) (fun _=>(1:ℤ)),
          (average X (fun m=>aO X F m (lO b c)):ℂ)) =
        ∑ r:Setoid (Fin (n+p)),∑ b∈eW (α:=Fin (aD lam X)) r,
          (k (Setoid.ker b):ℂ)*∑ c∈aW (s:=d+1) (h:=aD lam X) (fun _=>(1:ℤ)),
          (average X (fun m=>aO X F m (lO b c)):ℂ):=by
        apply 𝒡 rfl
        intro r _
        rw [𝒦]
        apply 𝒡 rfl
        intro b hb
        rw [(nL r b).mp hb]
      _ = _:=Dx _
    apply 𝒡 (by ext b; simp)
    intro b _
    rfl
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
theorem sK {n p d:ℕ} {tau sigma lam:ℝ}
    (iJ:0≤tau) (LX:0 ≤ sigma) (cD:2*(tau+sigma)<1) (c8:0<lam)
    (f:(Fin n → ℝ) → ℝ) (g:(Fin p → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hg:HasCompactSupport g)
    (hfs:ContDiff ℝ ∞ f) (hgs:ContDiff ℝ ∞ g)
    (hsf:tsupport f⊆aP n tau) (hsg:tsupport g⊆aP p tau)
    (w:(Fin (d+1) → ℝ) → ℝ) (hw:HasCompactSupport w) (hws:ContDiff ℝ ∞ w)
    (hsw:tsupport w⊆aP (d+1) sigma) :
    Tendsto (fun X:ℕ=>(jo X (aD lam X) (fun m =>
      cE X (aD lam X) (aD lam X+1) (aE tau f) (aF n) m*
      cE X (aD lam X) (aD lam X+1) (aE tau g) (aF p) m)
      (aE sigma w):ℂ)) atTop
      (𝓝 ((lam:ℂ)^(d+1)*∑ r:Setoid (Fin (n+p)),
        (bC (aF n) (aF p) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*jQ tau sigma f g w hf hg hw hfs hgs hws r))):=by
  let P:=k5 f g w
  have hPc:HasCompactSupport P:=jB f g w hf hg hw
  have hPs:ContDiff ℝ ∞ P:=m9 f g w hfs hgs hws
  have hPb:tsupport P⊆aP _ ((tau+sigma)+(tau+sigma)) :=
    d9 _ _ (d9 f w hsf hsw) (d9 g w hsg hsw)
  let F:=aE ((tau+sigma)+(tau+sigma)) P
  have hFc:=f7 ((tau+sigma)+(tau+sigma)) P hPc
  have hFs:=gN ((tau+sigma)+(tau+sigma)) P hPc hPs
  obtain ⟨M,hMb⟩:=hFs.continuous.bounded_above_of_compact_support hFc
  have hh:=QO (n:=n) (p:=p) (d:=d) c8 F ((tau+sigma)+(tau+sigma))
    (by positivity) (by linarith) (jA _ P hPb)
    (g6 F hFc) (iQ F hFs)
    (max 0 M) (le_max_left _ _) (fun v _=>by simpa only [𝒭] using (hMb v).trans (le_max_right 0 M))
    (bC (aF n) (aF p))
  have he:(∑ r:Setoid (Fin (n+p)),
      (bC (aF n) (aF p) r:ℂ)*
        ((lam:ℂ)^(𝒣 (Quotient r)+(d+1))*jQ tau sigma f g w hf hg hw hfs hgs hws r)) =
      (lam:ℂ)^(d+1)*∑ r:Setoid (Fin (n+p)),
      (bC (aF n) (aF p) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*jQ tau sigma f g w hf hg hw hfs hgs hws r):=by
    rw [𝒦]
    apply 𝒡 rfl
    intro r _
    rw [pow_add]
    ring
  change Tendsto _ _ (𝓝 (∑ r:Setoid (Fin (n+p)),
      (bC (aF n) (aF p) r:ℂ)*
        ((lam:ℂ)^(𝒣 (Quotient r)+(d+1))*jQ tau sigma f g w hf hg hw hfs hgs hws r))) at hh
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  exact (OP hX _ f g w hsf hsg hsw _ _).symm
theorem Ej {n d:ℕ} {tau sigma lam:ℝ}
    (iJ:0≤tau) (LX:0 ≤ sigma) (cD:2*(tau+sigma)<1) (c8:0<lam)
    (f:(Fin n → ℝ) → ℝ) (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f)
    (hsf:tsupport f⊆aP n tau) (hsym:g3 f)
    (w:(Fin (d+1) → ℝ) → ℝ) (hw:HasCompactSupport w) (hws:ContDiff ℝ ∞ w)
    (hsw:tsupport w⊆aP (d+1) sigma) :
    Tendsto (fun X:ℕ=>jo X (aD lam X) (fun m =>
      cE X (aD lam X) (aD lam X+1) (aE tau f) (aF n) m^2)
      (aE sigma w)) atTop
      (𝓝 (lam^(d+1)*alpha lam n*fG f*fG w)):=by
  have hh:=sK iJ LX cD c8 f f hf hf hfs hfs hsf hsf w hw hws hsw
  rw [LW lam f hf hfs hsf hsym w hw hws hsw] at hh
  have hh':=𝓬.continuousAt.tendsto.comp hh
  simpa [𝒷,←𝓷,𝓿,←pow_two,mul_assoc] using hh'
theorem Fv {n p d:ℕ} (hnp:n≠p) {tau sigma lam:ℝ}
    (iJ:0≤tau) (LX:0 ≤ sigma) (cD:2*(tau+sigma)<1) (c8:0<lam)
    (f:(Fin n → ℝ) → ℝ) (g:(Fin p → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hg:HasCompactSupport g)
    (hfs:ContDiff ℝ ∞ f) (hgs:ContDiff ℝ ∞ g)
    (hsf:tsupport f⊆aP n tau) (hsg:tsupport g⊆aP p tau)
    (w:(Fin (d+1) → ℝ) → ℝ) (hw:HasCompactSupport w) (hws:ContDiff ℝ ∞ w)
    (hsw:tsupport w⊆aP (d+1) sigma) :
    Tendsto (fun X:ℕ=>jo X (aD lam X) (fun m =>
      cE X (aD lam X) (aD lam X+1) (aE tau f) (aF n) m*
      cE X (aD lam X) (aD lam X+1) (aE tau g) (aF p) m)
      (aE sigma w)) atTop (𝓝 0):=by
  have hh:=sK iJ LX cD c8 f g hf hg hfs hgs hsf hsg w hw hws hsw
  rw [MY hnp lam f g hf hg hfs hgs hsf hsg w hw hws hsw,mul_zero] at hh
  exact 𝓬.continuousAt.tendsto.comp hh
theorem KG {tau sigma lam:ℝ} {k d:ℕ}
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ) (hf:dN tau k f)
    (iJ:0≤tau) (LX:0 ≤ sigma) (cD:2*(tau+sigma)<1) (c8:0<lam)
    (w:(Fin (d+1) → ℝ) → ℝ) (hw:HasCompactSupport w) (hws:ContDiff ℝ ∞ w)
    (hsw:tsupport w⊆aP (d+1) sigma) :
    Tendsto (fun X:ℕ=>jo X (aD lam X) (fun m=>lQ tau lam k f X m^2)
      (aE sigma w)) atTop (𝓝 (lam^(d+1)*fG w*lZ lam k f)):=by
  classical
  let H:=fun (j:Fin (k+1)) X m=>cE X (aD lam X) (aD lam X+1)
       (aE tau (f j)) (aF j) m
  have hp (i j:Fin (k+1)) :
      Tendsto (fun X:ℕ=>jo X (aD lam X) (fun m=>H i X m*H j X m)
        (aE sigma w)) atTop
        (𝓝 (if i=j then lam^(d+1)*alpha lam i*fG (f i)*fG w else 0)):=by
    have hfi:=hf.2.1 i (by omega:(i:ℕ)≤k)
    have hfj:=hf.2.1 j (by omega:(j:ℕ)≤k)
    by_cases hij:i=j
    · subst j
      simp only [↓reduceIte]
      simpa only [H,pow_two] using Ej iJ LX cD c8
        (f i) hfi.2.1 hfi.1 hfi.2.2.1 hfi.2.2.2 w hw hws hsw
    · simp only [if_neg hij]
      have hne:(i:ℕ)≠(j:ℕ):=fun h=>hij (Fin.ext h)
      exact Fv hne iJ LX cD c8
        (f i) (f j) hfi.2.1 hfj.2.1 hfi.1 hfj.1 hfi.2.2.1 hfj.2.2.1 w hw hws hsw
  have hs:=tendsto_finsetSum 𝒝 fun i _ =>
    tendsto_finsetSum 𝒝 fun j _=>hp i j
  have he (X:ℕ):jo X (aD lam X) (fun m=>lQ tau lam k f X m^2)
      (aE sigma w)=
      ∑ i:Fin (k+1),∑ j:Fin (k+1),jo X (aD lam X) (fun m=>H i X m*H j X m)
        (aE sigma w):=by
    unfold lQ
    simp only [pow_two,𝔂,MZ]
    rfl
  simp only [𝕤,𝒥,↓reduceIte] at hs
  have hv:(∑ i:Fin (k+1),lam^(d+1)*alpha lam i*fG (f i)*fG w)=
      lam^(d+1)*fG w*lZ lam k f:=by
    have he:∀ i:Fin (k+1),lam^(d+1)*alpha lam i*fG (f i)*fG w=
        (lam^(d+1)*fG w)*(alpha lam i*fG (f i)):=fun _=>by ring
    simp only [he,←𝒦]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j:ℕ=>alpha lam j*fG (f j)) (k+1)
  rw [hv] at hs
  exact hs.congr' (Eventually.of_forall fun X=>(he X).symm)
theorem Qc {h:ℕ} (b:Fin 2 → Fin h) :
    b∈aW (fun _=>(1:ℤ)) ↔ b 0≠b 1:=by
  simp only [aW,𝒞,𝒥,true_and]
  constructor
  · intro hb he
    have hh:cw (fun _=>(1:ℤ)) b 0=cw (fun _=>(1:ℤ)) b 1:=by simp only [cw,he]
    have hi:=hb hh
    exact (by decide:(0:Fin 2)≠1) hi
  · intro hb i j hij
    have he:b i=b j:=by
      apply Fin.ext
      exact_mod_cast (add_left_cancel (show (1:ℤ)+(b i:ℤ)=1+(b j:ℤ) from hij))
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hb he)
    · exact False.elim (hb he.symm)
    · rfl
theorem Qd {h:ℕ} (F:Fin h → Fin h → ℝ) :
    (∑ v∈aW (s:=2) (h:=h) (fun _=>(1:ℤ)),F (v 0) (v 1))=
      ∑ b:Fin h,∑ c:Fin h,if b≠c then F b c else 0:=by
  classical
  have he:aW (s:=2) (h:=h) (fun _=>(1:ℤ))=𝒝.filter (fun b=>b 0≠b 1):=by
    ext b
    simp only [Qc,𝒞,𝒥,true_and]
  rw [he,𝒺]
  calc
    _ = ∑ bc:Fin h × Fin h,if bc.1≠bc.2 then F bc.1 bc.2 else 0 := 𝓙 (finTwoArrowEquiv (Fin h)) _ _ (fun _=>rfl)
    _ = _:=𝓫 _
theorem Rm (h:ℕ) (F:ℕ → ℝ) :
    (∑ b∈𝒩 0 h,F b)=∑ b:Fin h,F (1+b):=by
  have he:𝒩 0 h=𝔗 1 (h+1):=by
    ext b
    simp only [𝒪,𝓸]
    omega
  rw [he,𝔳]
  simp only [𝕬,Finset.sum_range]
theorem OQ (h:ℕ) (F:ℕ → ℕ → ℝ) :
    (∑ b∈𝒩 0 h,∑ c∈(𝒩 0 h).erase b,F b c)=
      ∑ b:Fin h,∑ c:Fin h,if b≠c then F (1+b) (1+c) else 0:=by
  classical
  have he (b:ℕ):(∑ c∈(𝒩 0 h).erase b,F b c)=
      ∑ c∈𝒩 0 h,if b≠c then F b c else 0:=by
    rw [←Finset.filter_ne,𝒺]
  simp_rw [he,Rm]
  apply 𝒡 rfl
  intro b _
  apply 𝒡 rfl
  intro c _
  congr 1
  simp only [ne_eq,Nat.add_left_cancel_iff,Fin.val_inj]
theorem Jv {tau:ℝ} {X:ℕ} (hX:2≤X) (h:ℕ)
    (H:ℕ → ℝ) (g:(Fin 1 → ℝ) → ℝ)
    (hgs:tsupport g⊆aP 1 tau) :
    jo X h H (aE (tau+tau) (aY g g))=
      ∑ b∈𝒩 0 h,∑ c∈(𝒩 0 h).erase b,
        average X (fun m=>H m*aO X (aE tau g) m (fun _=>b)^2*
          aO X (aE tau g) m (fun _=>c)^2):=by
  classical
  have hd (m:ℕ) (v:Fin 2 → Fin h) :
      aO X (aE (tau+tau) (aY g g)) m (fun i=>1+(v i:ℕ))=
        aO X (aE tau g) m (fun _=>1+(v 0:ℕ))*
        aO X (aE tau g) m (fun _=>1+(v 1:ℕ)):=by
    convert k8 g g hgs hgs hX m
      (fun _=>1+(v 0:ℕ)) (fun _=>1+(v 1:ℕ)) using 1
    congr 1
    funext i
    fin_cases i <;> rfl
  unfold jo
  simp_rw [hd,mul_pow,←mul_assoc]
  rw [iW]
  rw [Qd (fun b c:Fin h=>average X (fun m =>
    H m*aO X (aE tau g) m (fun _=>1+(b:ℕ))^2*
      aO X (aE tau g) m (fun _=>1+(c:ℕ))^2)),
    OQ]
theorem Bm {tau lam:ℝ} {k:ℕ}
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ) (hf:dN tau k f)
    (iJ:0≤tau) (cD:6*tau<1) (c8:0<lam)
    (g:(Fin 1 → ℝ) → ℝ) (hgc:HasCompactSupport g) (hgs:ContDiff ℝ ∞ g)
    (hgt:tsupport g⊆aP 1 tau) :
    Tendsto (fun X:ℕ=>jo X (aD lam X)
      (fun m=>jz tau lam k f X m^2)
      (aE (tau+tau) (aY g g)))
      atTop (𝓝 (lam^2*fG g^2*lZ lam k f)):=by
  have hh:=KG f hf iJ (by linarith:0≤tau+tau)
    (by linarith:2*(tau+(tau+tau))<1) c8 (d:=1) (aY g g)
    (bF g g hgc hgc) (bZ g g hgs hgs)
    (d9 g g hgt hgt)
  rw [Ql,←pow_two] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  simp only [oz f hf hX]
theorem DK (k6:dQ) {tau lam:ℝ} {k:ℕ}
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ) (hf:dN tau k f)
    (iJ:0≤tau) (cD:6*tau<1) (c8:0<lam)
    (hw:0<lZ lam k f)
    (g:(Fin 1 → ℝ) → ℝ) (hgc:HasCompactSupport g) (hgs:ContDiff ℝ ∞ g)
    (hgt:tsupport g⊆aP 1 tau) (hg0:aE tau g 0=1) :
    ∀ᶠ X:ℕ in atTop,
      average X (fun m=>jz tau lam k f X m^2*
        detector X (𝒩 0 (aD lam X)) m^2)≤
      (lam+lam^2*fG g^2+1)*lZ lam k f:=by
  let q:=fun X:ℕ=>𝒜 (2*X+2*aD lam X)/𝒜 X
  let Z:=jz tau lam k f
  let E:=fun X:ℕ=>jo X (aD lam X) (fun m=>Z X m^2)
    (aE (tau+tau) (aY g g))
  have hlim:=((tK c8.le).mul
    (nO k6 f hf iJ (by linarith) c8)).add
    (((tK c8.le).pow 2).mul
      (Bm f hf iJ cD c8 g hgc hgs hgt))
  simp only [one_mul,one_pow] at hlim
  have hlim':Tendsto (fun X:ℕ=>q X*average X (fun m=>Z X m^2*
      detector X (𝒩 0 (aD lam X)) m)+q X^2*E X)
      atTop (𝓝 ((lam+lam^2*fG g^2)*lZ lam k f)):=by
    convert hlim using 1
    congr 1
    ring
  have hstrict:(lam+lam^2*fG g^2)*lZ lam k f<
      (lam+lam^2*fG g^2+1)*lZ lam k f:=by nlinarith
  have hu:=hlim'.eventually_lt_const hstrict
  filter_upwards [eventually_ge_atTop 2,hu] with X hX hU
  apply le_trans _ hU.le
  have hh:=z7 (X:=X) (Y:=2*X+2*aD lam X)
    hX (by omega) (𝒩 0 (aD lam X))
    (by intro m hm b hb; have:=𝒪.mp hm; have:=𝒪.mp hb; omega)
    (by intro m hm b hb; have:=𝒪.mp hm; have:=𝒪.mp hb; omega)
    (fun m=>Z X m^2) (fun _ _=>sq_nonneg _) (aE tau g)
    (by linarith:tau<1) (jA tau g hgt) hg0
  rw [←Jv hX (aD lam X) (fun m=>Z X m^2) g hgt] at hh
  simpa only [𝓣,𝔃,𝖄,q,E] using hh
theorem index_density_of_bombieriVinogradov
    (Xy:∀ {lambda tau epsilon:ℝ},0 < lambda → 0 < tau → 0 < epsilon →
      ∃ k:ℕ,∃ f:(j:ℕ) → (Fin j → ℝ) → ℝ,dN tau k f ∧ f 0 = 0 ∧
        0 < lZ lambda k f ∧ Oc lambda k f / lZ lambda k f ≤ epsilon)
    (k6:dQ)
    (C:ℝ) (hC:0<C) :
    ∃ c:ℝ,0<c ∧ ∃ N₀:ℕ,∀ N:ℕ,N₀≤N →
      c*(N:ℝ)≤((largeGapIndices C N).card:ℝ):=by
  let tau:ℝ:=1/8
  let lam:ℝ:=C+1
  have iJ:0<tau:=by norm_num [tau]
  have c8:0<lam:=by dsimp [lam]; linarith
  obtain ⟨g,hgs,hgc,hgt,YN,YO,W3,hg0⟩:=MA iJ
  let D:=lam+lam^2*fG g^2+1
  have hD:0<D:=by dsimp [D]; positivity
  let eps:=lam^2/(16*D)
  have Vi:0<eps:=by dsimp [eps]; positivity
  obtain ⟨k,f,hf,YP,hw,hv⟩:=Xy c8 iJ Vi
  let w:=lZ lam k f
  have hw':0<w:=hw
  let a:=lam*w/2
  let K:=D*w
  let b:=2*(eps*w)
  have ha:0<a:=by dsimp [a]; positivity
  have hK:0<K:=mul_pos hD hw'
  have hab:a^2/K=4*(eps*w):=by
    dsimp [a,K,eps]
    field_simp
    ring
  have hb:b<a^2/K:=by
    rw [hab]
    dsimp [b]
    nlinarith [mul_pos Vi hw']
  obtain ⟨M,hM,VZ⟩:=Fh f hf iJ.le
    (by norm_num [tau]:4*tau<1) c8
  apply wZ hC
    (fun X m=>jz tau lam k f X m^2) a K b M ha hK hM hb
  · exact Eventually.of_forall fun _ _ _=>sq_nonneg _
  · have hlim:=nO k6 f hf iJ.le
      (by norm_num [tau]:2*tau<1/2) c8
    have hlt:a<lam*lZ lam k f:=by
      change lam*w/2<lam*w
      nlinarith [mul_pos c8 hw']
    exact Eventually.mono ((tendsto_order.mp hlim).1 a hlt) fun _ h=>h.le
  · exact DK k6 f hf iJ.le
      (by norm_num [tau]:6*tau<1) c8 hw g hgc hgs hgt hg0
  · have hlim:=vQ k6 f hf iJ.le
      (by norm_num [tau]:2*tau<1/2) c8
    have hV:Oc lam k f≤eps*w:=(div_le_iff₀ hw).mp hv
    have hlt:Oc lam k f<b:=by
      dsimp [b]
      nlinarith [mul_pos Vi hw']
    exact Eventually.mono ((tendsto_order.mp hlim).2 b hlt) fun _ h=>h.le
  · filter_upwards [VZ] with X hX
    simpa only [←pow_mul] using hX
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
noncomputable def R7 (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ :=
  ⟨fun n=>if n≤T then f n else 0,by simp⟩
@[simp] theorem Ud (T n:ℕ) (f:ArithmeticFunction ℝ) :
    R7 T f n=if n≤T then f n else 0:=rfl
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
noncomputable def Rq (x:ℝ):ℂ:=𝒵 (𝓚*(2*Real.pi*x:ℝ))
@[simp] theorem W5:Rq 0=1:=by simp [Rq]
@[simp] theorem W7 (x:ℝ):‖Rq x‖=1:=by simp [Rq,𝔋]
@[simp] theorem Xf (m:ℤ):Rq m=1:=by
  unfold Rq
  have he:𝓚 * ((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*𝓚):=by
    push_cast
    ring
  rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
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
noncomputable def ju {q:ℕ} (X:ℕ) (f:ArithmeticFunction ℝ)
    (χ:DirichletCharacter ℂ q):ℂ :=
  ∑ n∈𝒶 1 X,(f n:ℂ)*χ (n:ZMod q)
@[simp] theorem Tw {q:ℕ} (X:ℕ)
    (f g:ArithmeticFunction ℝ) (χ:DirichletCharacter ℂ q) :
    ju X (f+g) χ=ju X f χ+ju X g χ:=by
  simp [ju,ĝ,add_mul,𝒻]
@[simp] theorem Tx {q:ℕ} (X:ℕ)
    (f g:ArithmeticFunction ℝ) (χ:DirichletCharacter ℂ q) :
    ju X (f-g) χ=ju X f χ-ju X g χ:=by
  unfold ju
  rw [←𝓈]
  apply 𝒡 rfl
  intro n _
  change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
  push_cast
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
open Complex Filter Topology Finset Set MeasureTheory
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def rS (p:ℕ) (f g:ArithmeticFunction ℂ):Prop :=
  ∀ k:ℕ,f (p^k) = g (p^k)
lemma rS.refl (p:ℕ) (f:ArithmeticFunction ℂ):rS p f f:=fun _=>rfl
lemma rS.mul {p:ℕ} (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
    (hf:rS p f f') (hg:rS p g g'):rS p (f*g) (f'*g'):=by
  intro k
  simp only [ę]
  apply 𝒡 rfl
  intro x hx
  obtain ⟨i,hi,hxi⟩:=(ď hp).mp (𝓯.mp
    (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
  obtain ⟨j,hj,hxj⟩:=(ď hp).mp (𝓯.mp
    (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
  rw [hxi,hxj,hf,hg]
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
end
section
open Complex Finset ArithmeticFunction
end
section
open Complex Filter Topology Set MeasureTheory Finset
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
end
open Complex Filter Topology Finset
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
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
end LargePrimeGaps
end OAI
end

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_R2.H3 :=
  fun hBV hFam => OAI.LargePrimeGaps.index_density_of_bombieriVinogradov
    (fun h1 h2 h3 => hFam _ _ _ h1 h2 h3) hBV
