import OMAReductions.R_Erdos67_erdos_67_variants_complex_R3_H4_R1
import Mathlib
-- Reused by lts-wiki: OMA.R_Erdos67_erdos_67_variants_complex_R3_H4_R1.H1 states the same proposition as OMA.R_oeis_a237695_R1_H4_R1.H1,
-- solved in proofs/oeis-a237695.R1.H4.R1.H1.lean (LTS 0824946). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/08249460d8b382f9e872efe81d7c7f1977299fb7/proofs/oeis-a237695.R1.H4.R1.H1.lean (via LTS Wiki)

-- Problem: A237695: Maximum length of a +- 1 sequence of discrepancy n
-- Proof of the step oeis-a237695.R1.H4.R1.H1
-- Credit: @gearashi
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/c105b9ba5ecb2fb4a274f29894cdea056c3da215 (files named below)
/-!
# Proof of the step oeis-a237695.R1.H4.R1.H1

What is proved, in the order of the statement:
* **Mean value theorem for Dirichlet polynomials**: handles the large-`T` range `T > X / 2`.
* Brun–Titchmarsh prime count in short intervals `(u, u + h]`: `#{p prime : u < p ≤ u + h} ≤ C * h / log h` for `u ≥ 2`,
  `h ≥ 2`.
* (assumed for what follows) **MRT Proposition A.3**, the mean-square bound for the Dirichlet polynomial of `1_S f`.
* (assumed for what follows) **Matomäki–Radziwiłł Proposition 1 for `f = 1` on `T ≤ X / 2`**.
* **Matomäki–Radziwiłł–Tao Fourier uniformity in short intervals** (Proposition 2.4 of Tao 2016; Theorem 2.3 of
  Matomäki–Radziwiłł–Tao 2015): non-pretentious `S¹`-valued completely multiplicative functions have small
  logarithmically averaged short-interval exponential sums uniformly in the frequency `α ∈ ℝ`.

Most of this file is not new. It repeats accepted files of this repository for Erdős Problem 67 (the Erdős discrepancy
problem), because a proof for one problem cannot import the files of another. With `E` for
`Erdos67.erdos_67.R2.H2.R1.H1` the repeated files are the reductions E.R1.H1.R1.H1.R1.H1.R1,
E.R1.H1.R1.H1.R1.H2.R1.H2.R1, E.R1.H1.R1.H1.R1.H2.R1, E.R1.H1.R1.H1.R1, E.R1.H1.R1 and the proofs
E.R1.H1.R1.H1.R1.H1.R1.H1, E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1, E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1,
E.R1.H1.R1.H1.R1.H2.R1.H1, E.R1.H1.R1.H1.R1.H2.R1.H3, E.R1.H1.R1.H1.R1.H3, E.R1.H1.R1.H2.

Changes: merged into one file, one copy of repeated lemmas, unused lemmas dropped, shorter names and layout, named
hypotheses in slow `nlinarith` calls.

Origin of parts of these files:
* The step on long windows was first filed as
  proofs/Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.lean, its Mertens and Bonferroni lemmas
  come from proofs/Erdos1100.erdos_1100.parts.i.lean.
* The Mertens and Bonferroni lemmas come from proofs/Erdos1100.erdos_1100.parts.i.lean.
* `E.R1.H1.R1.H2` is marked SPDX-License-Identifier: Apache-2.0, Copyright (c) 2026.
-/
noncomputable section
open ArithmeticFunction renaming isMultiplicative_moebius→pU,moebius_apply_of_squarefree→bK,moebius_apply_one→pT,moebius_mul_coe_zeta→pS,mul_apply→pR,natCoe_apply→pQ,one_apply→pP,vonMangoldt_apply_prime→pO,vonMangoldt_nonneg→Ł,vonMangoldt_sum→pN,zeta_apply→pM
open Chebyshev renaming psi_le_const_mul_self→EW,psi_sub_theta_eq_sum_not_prime→EV,psi_sub_theta_le→EU,psi→jb,theta_le_log4_mul_x→ET,theta→dJ
open Complex renaming I_sq→q9,I→Ì,conj_I→bd,conj_natCast→lc,conj_ofReal→ĩ,continuous_conj→jZ,continuous_ofReal→cO,cpow_def_of_ne_zero→ca,exp_add→Ď,exp_conj→ax,exp_int_mul_two_pi_mul_I→ go,exp_mul_I→ gn,exp→Ã,log→ r4,measurable_ofReal→ñ,mul_conj→Ϣ,normSq_apply→aw,normSq_eq_norm_sq→ŉ,norm_conj→ϗ,norm_def→ gS,norm_exp_ofReal_mul_I→ø,norm_natCast→ϖ,norm_real→Û,ofReal_cos→fN,ofReal_exp→Ź,ofReal_injective→jL,ofReal_log→mm,ofReal_mul→ϭ,ofReal_one→fM,ofReal_re→ gm,ofReal_sin→fL,ofReal_sum→fK,ofReal_zero→e8,re_le_norm→ml,re_sum→cz,real_smul→mM,re→ja,sq_norm→nE,star_def→bE
open Continuous renaming div→σ,fourierInv_fourier_eq→BD,inv₀→fh,mul→d4,pow→BC,smul→BB
open DirichletCharacter renaming card_eq_totient_of_hasEnoughRootsOfUnity→pL,norm_le_one→d3,sum_char_inv_mul_char_eq→pK,unit_norm_eq_one→pJ
open Filter renaming atTop→Ů,eventually_atTop→Ψ,eventually_ge_atTop→Ĩ
open Filter.Eventually renaming of_forall→È
open Finset renaming Icc→Â,Ico→î,Ioc→Ő,abs_sum_le_sum_abs→ŝ,card_eq_sum_ones→dI,card_filter_le→bD,card_image_of_injective→nD,card_le_card→ŀ,card_powersetCard→uj,card_range→ak,card_union_of_disjoint→ik,card_univ→ g3,disjoint_filter_filter→ij,disjoint_filter→kB,disjoint_left→Η,filter_congr→mj,filter_insert→BA,filter_subset→eI,filter_union→fg,induction_on→ff,insert_erase→ES,le_sup→q7,measurable_sum→Į,mem_Icc→Ä,mem_Ico→Ţ,mem_Ioc→č,mem_biUnion→fR,mem_coe→cH,mem_erase→wV,mem_filter→Å,mem_image→ż,mem_insert_of_mem→aQ,mem_insert_self→bh,mem_insert→ı,mem_powersetCard→Ń,mem_powerset→κ,mem_product→cG,mem_range→ĕ,mem_sigma→Ż,mem_singleton→lo,mem_union→Ϥ,mem_univ→it,mul_sum→Õ,notMem_empty→jK,prod_add→pr,prod_boole→ns,prod_congr→nr,prod_const_one→en,prod_insert→fQ,prod_neg→pq,prod_nonneg→cF,prod_pos→is,range→Ñ,sum_Ico_eq_sum_range→i',sum_Ico_succ_top→ku,sum_Ioc_consecutive→jf,sum_add_distrib→ħ,sum_biUnion→Gh,sum_bij→je,sum_boole→bJ,sum_comm→Ē,sum_congr→Ç,sum_const→Ą,sum_div→pI,sum_empty→aA,sum_eq_single→bR,sum_eq_zero→Ϯ,sum_fiberwise_of_maps_to→ϟ,sum_filter→Č,sum_image→az,sum_insert→Š,sum_le_sum_of_subset_of_nonneg→Ô,sum_le_sum→Í,sum_mul_sum→Ĵ,sum_mul→Ζ,sum_nbij'→ay,sum_nonneg→ï,sum_product'→mi,sum_range_succ→ag,sum_sigma'→nq,sum_singleton→ln,sum_sub_distrib→ĝ,sum_subset→dg,sum_union→ϣ,univ→Ϭ
open Fintype renaming card→q6
open Function renaming uncurry→ú
open Int renaming ediv_mul_cancel→nC,gcd→ii,natAbs_pos→tP
open Measurable renaming ite→ς
open MeasureTheory renaming IntegrableOn→ϥ,Integrable→ô,IsFiniteMeasure→ü,ae_restrict_iff'→Ā,compl_mem_ae_iff→wU,integrableOn_const→Ŀ,integrable_const→e6,integrable_finset_sum→ŗ,integral_Ioc_eq_integral_Ioo→wT,integral_add→aY,integral_comp_exp_Ioi→pH,integral_const_mul→ð,integral_finset_sum→Ŗ,integral_indicator→i9,integral_integral_swap→pp,integral_mono_of_nonneg→eY,integral_nonneg→lb,integral_sub_left_eq_self→mL,integral_sub→po,integral_zero_measure→pG,isFiniteMeasure_restrict→ğ,setIntegral_congr_fun→Ŝ,setIntegral_const→ui,setIntegral_indicator→pF,setIntegral_le_integral→bI,setIntegral_mono_on→ŕ,setIntegral_union→aL
open MeasureTheory.Integrable renaming const_mul→Bz,of_bound→ķ
open MeasureTheory.Measure renaming integral_comp_mul_left→ gQ,prod_restrict→ei,restrict_empty→kt,restrict_univ→kA
open MeasureTheory.MeasureSpace renaming volume→Ë
open Metric renaming sphere→fJ
open MulZeroClass renaming mul_zero→aa,zero_mul→eX
open Nat renaming Coprime→û,Primes→pn,Prime→ò,add_sub_cancel→Δ,card_Icc→aO,card_Ico→ig,card_Ioc→wS,cast_add→ie,cast_div_le→cy,cast_le→xz,cast_mul→wR,cast_nonneg→Ğ,cast_ofNat→tO,cast_one→bC,cast_pow→wQ,cast_sub→Ϗ,cast_sum→ic,ceil_le→Ŷ,ceil_lt_add_one→Ϩ,ceil_mono→uh,ceil_pos→ib,choose_eq_zero_of_lt→la,coprime_of_squarefree_mul→jd,coprime_primes→ gP,div_add_mod→eH,div_div_eq_div_mul→mh,div_dvd_of_dvd→ gO,div_le_div_right→Χ,div_le_self→ο,div_lt_iff_lt_mul→bQ,div_lt_self→ r3,div_mul_le_self→Œ,div_pos→bg,divisor_le→tN,dvd_of_mem_divisors→bf,dvd_of_mem_primeFactors→jY,eq_of_mul_eq_mul_left→aP,factorial_pos→pE,factorial→ē,floor_div_eq_div→fI,floor_le_floor→pm,floor_le→ĵ,floor_lt→wP,floor_mono→fH,floor_natCast→dH,gcd_comm→wO,gcd_dvd_left→eh,gcd_dvd_right→pD,gcd_eq_left→ r2,gcd_rec→xy,gcd→bB,isUnit_iff→tM,lcm_pos→xx,lcm→Θ,le_add_right→q5,le_ceil→Ŭ,le_div_iff_mul_le→Ž,le_floor_iff→Γ,le_floor→ϻ,le_mul_of_pos_left→mg,le_mul_of_pos_right→ϫ,le_of_dvd→ś,le_succ→xw,log→ź,lt_div_mul_add→df,lt_floor_add_one→Υ,lt_pow_succ_log_self→dS,measurable_ceil→ϧ,measurable_floor→Τ,mem_divisorsAntidiagonal→jJ,mem_divisors→Β,mem_primeFactors→fG,minFac_dvd→ks,minFac_prime→i7,mod_add_div→ r1,mod_lt→ gN,mul_add→xv,mul_div_cancel'→đ,mul_div_cancel_left→be,mul_div_le→de,mul_le_mul_left→aV,mul_le_mul_right→fF,mul_pos→Ϟ,one_le_ceil_iff→ gl,one_le_iff_ne_zero→mf,ordProj_dvd→cx,pos_iff_ne_zero→nB,pos_of_dvd_of_pos→av,pos_of_mem_divisors→eg,pos_of_ne_zero→dd,pow_le_pow_right→aG,pow_log_le_self→cE,prime_of_mem_primeFactors→ϴ,sqrt→ER,squarefree_iff_prime_squarefree→ gr,squarefree_mul→Ϻ,strong_induction_on→lm,sub_one_lt_floor→ϝ,totient_mul→aZ,totient_pos→cw,totient_prime→ia,totient→á,zero_le→np
open Nat.Coprime renaming prod_right→i8
open Nat.Primes renaming not_summable_one_div→By
open NormOneClass renaming norm_one→jI
open Pi renaming zero_apply→wN
open Real renaming add_one_le_exp→ì,add_one_lt_exp→fP,cos_le_one→q4,cos_sq_add_sin_sq→ll,cos→Ŵ,exp_add→ą,exp_le_exp→ď,exp_log→ĥ,exp_nat_mul→aK,exp_neg→Ε,exp_one_lt_d9→ī,exp_pos→ã,exp_sub→ų,exp→Á,fourier_real_eq_integral_exp_smul→fe,le_log_iff_exp_le→bt,log_div→ĳ,log_exp→İ,log_le_iff_le_exp→el,log_le_log_iff→no,log_le_log→Ø,log_le_sub_one_of_pos→Ù,log_lt_log→q3,log_mul→ug,log_nonneg→ľ,log_pos→Ė,log_pow→ϊ,log_rpow→kz,log_sqrt→tL,log_two_gt_d9→nA,log_two_lt_d9→ gq,log→À,mul_self_sqrt→Ī,norm_eq_abs→ģ,norm_of_nonneg→Ï,one_le_exp→q0,one_le_rpow→d0,one_sub_inv_le_log_of_pos→ir,one_sub_sq_div_two_le_cos→Ϧ,pi_gt_three→pC,pi_lt_four→qZ,pi_ne_zero→qY,pi_pos→fd,pi→Ð,rpow_add→aj,rpow_le_rpow_of_exponent_le→ę,rpow_le_rpow→dE,rpow_mul→ai,rpow_natCast→Ų,rpow_neg→ gk,rpow_nonneg→dZ,rpow_one→ah,rpow_pos_of_pos→Ę,rpow_two→ky,sin_neg→uf,sin→ű,sq_sqrt→aJ,sqrt_eq_rpow→ g2,sqrt_eq_zero'→ gp,sqrt_le_sqrt→ÿ,sqrt_mul→kx,sqrt_nonneg→ž,sqrt_pos→ gj,sqrt_sq→Ű,sqrt→Æ,tendsto_log_atTop→ō
open Set renaming Icc_subset_Icc→pl,Icc→me,Iic_disjoint_Ioc→eW,Iic_disjoint_Ioi→nn,Iic_union_Ioc_eq_Iic→cN,Iic_union_Ioi→nm,Iic→wM,InjOn→Bx,Ioc_subset_Icc_self→ζ,Ioc→h_,Ioi_inter_Iic→Bw,Ioi→kr,PairwiseDisjoint→nl,indicator_apply→ŵ,indicator_nonneg→Ρ,indicator→Ķ,mem_Icc→b',mem_Ioi→xu,mem_compl_iff→pB,mem_empty_iff_false→lk,mem_inter_iff→bA,uIcc_of_le→fE
open Sigma.mk renaming inj_iff→mK
open Star renaming star→au
open ZMod renaming isUnit_iff_coprime→k_,natCast_zmod_val→md
open _root_ renaming ArithmeticFunction→tQ,Continuous→Ě,DecidableEq→q8,DirichletCharacter→õ,Disjoint→e7,Finset→ý,HasDerivAt→i_,IntervalIntegrable→ç,IsUnit→ gR,Measurable→ó,NeZero→ gM,Set→iq,Squarefree→ώ,ZMod→γ,abs_add_le→i6,abs_div→jH,abs_le→ϛ,abs_mul→Ÿ,abs_neg→ek,abs_nonneg→ύ,abs_of_neg→mc,abs_of_nonneg→é,abs_of_nonpos→Ŕ,abs_of_pos→ĸ,abs_one→EQ,abs_pow→EP,abs_sub_comm→pj,abs_sub→pk,add_le_add→Ĳ,add_zero→jG,congrArg→eV,congrFun→z3,continuous_const→Ϲ,continuous_finset_sum→Ϝ,continuous_id→Bv,div_div_div_cancel_left'→nj,div_eq_mul_inv→Ş,div_eq_mul_one_div→tK,div_le_div_iff_of_pos_right→aI,div_le_div_iff₀→ä,div_le_div_of_nonneg_left→Ü,div_le_div_of_nonneg_right→Ċ,div_le_iff₀→Đ,div_le_one→Ō,div_le_self→qX,div_lt_iff₀→cD,div_mul_div_comm→kq,div_mul_eq_mul_div→tJ,div_nonneg→bz,div_pos→dD,div_pow→dC,div_self→qW,div_sub_one→qV,dvd_mul_left→jF,dvd_mul_of_dvd_right→qU,dvd_mul_right→ϓ,dvd_trans→nz,eq_or_lt_of_le→ gL,geom_sum_eq→qT,hasDerivAt_id→Bu,if_neg→Α,if_pos→aF,iff_false→ g1,integrableOn_Ioi_rpow_of_lt→dB,integrable_inv_one_add_sq→ĺ,integral_comp_neg_Ioi→pA,integral_complex_ofReal→ω,interior_subset→k9,intervalIntegrable_const→ĭ,intervalIntegrable_iff_integrableOn_Ioc_of_le→å,inv_anti₀→kw,inv_mul_eq_div→b0,le_div_iff₀→Ă,le_max_left→ö,le_max_right→ù,le_of_eq→dR,le_of_mul_le_mul_left→cb,le_or_gt→cM,le_refl→ph,le_rfl→Ο,le_total→mb,le_trans→Ò,lt_of_le_of_lt→dQ,lt_of_le_of_ne→ma,lt_of_lt_of_le→ă,lt_trans→qS,map_add→EO,map_mul→ϒ,map_one→EN,map_sum→jE,max_eq_left→Gg,max_eq_right→EL,measurableSet_Icc→φ,measurableSet_Iic→ej,measurableSet_Ioc→ĉ,measurableSet_Ioi→Ņ,measurableSet_Ioo→ue,measurableSet_le→ŋ,measurableSet_lt→eU,measurable_const→Ê,measurable_fst→ń,measurable_id→þ,measurable_of_countable→υ,measurable_snd→ϸ,measure_Icc_lt_top→tI,measure_Ioc_lt_top→Ĥ,min_eq_left→Gf,min_eq_right→EK,min_le_left→qR,min_le_right→pg,mul_add→lj,mul_assoc→bG,mul_comm→Ϛ,mul_div_assoc'→ū,mul_div_assoc→ni,mul_dvd_mul_left→kp,mul_le_mul_of_nonneg_left→É,mul_le_mul_of_nonneg_right→æ,mul_le_mul→ŷ,mul_le_of_le_one_left→pz,mul_le_of_le_one_right→pf,mul_nonneg→Ĉ,mul_one_div→an,mul_one→ł,mul_pos→EJ,mul_pow→ g0,mul_right_injective₀→pe,mul_sub→li,neg_div_neg_eq→z2,neg_neg→ud,norm_add_le→al,norm_div→dP,norm_inv→bp,norm_mul→í,norm_nonneg→Þ,norm_star→ny,norm_sub_le→ň,norm_sum_le→Ĭ,nsmul_eq_mul→ě,one_div_le_one_div_of_le→ņ,one_div_mul_one_div→ rZ,one_div_pow→qQ,one_div→aH,one_le_div→i5,one_le_mul_of_one_le_of_one_le→ko,one_le_pow₀→bo,one_mul→Ř,one_pos→lh,one_pow→ gZ,pow_add→uc,pow_le_pow_left₀→Ö,pow_le_pow_right₀→Ť,pow_mul→EI,pow_nonneg→l',pow_one→ub,pow_pos→lg,pow_succ→cL,smul_eq_mul→Ĺ,sq_abs→Ϫ,sq_nonneg→Ú,sq_pos_of_ne_zero→ua,sq_pos_of_pos→bn,sq_sum_le_card_mul_sum_sq→ee,squarefree_one→z1,starRingEnd→Ý,star_mul'→wL,star_sum→z0,sub_le_iff_le_add→t',sub_nonneg→ţ,sub_self→qP,sub_zero→qO,tendsto_natCast_atTop_atTop→dA,two_mul→fD,zero_le_one→aU,zero_sub→zZ
open intervalIntegral renaming integral_add_adjacent_intervals→œ,integral_add→Ģ,integral_comp_add_right→cC,integral_comp_div→dG,integral_comp_mul_right→cB,integral_comp_neg→dF,integral_comp_sub_right→cA,integral_congr→ef,integral_const_mul→ê,integral_const→Ħ,integral_eq_sub_of_hasDerivAt→ r0,integral_mono_interval→Ľ,integral_mono_on→ċ,integral_nonneg→â,integral_of_le→à,sum_integral_adjacent_intervals→bH
section
open Filter Finset Complex
open scoped Topology Classical BigOperators
def tG:Prop:=∀η:ℝ,0<η→∃bx:ℕ,2≤bx∧∀qN:ℕ,bx≤qN→∃A:ℝ,1≤A∧∀X:ℕ,A≤(X:ℝ)→∀H∈Â bx qN,∀z:ℕ→fJ (0:ℂ) 1,let g:ℕ→ℂ:=fun n=>if n=0 then 0 else n.factorization.prod fun p e=>(z p).1^e;(∀(q:ℕ)(χ:õ ℂ q)(t:ℝ),1≤q→(q:ℝ)≤A→|t|≤A*(X:ℝ)→A<∑p∈(Â 1 X).filter ò,(1-(g p*au (χ (p:γ q))*Ã (-Ì*t*À (p:ℝ))).re)/(p:ℝ))→∀α:ℝ,∑n∈Â (ER X+1) X,(1/((H:ℝ)*(n:ℝ)))*‖∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))‖≤η*À (X:ℝ)
end
section
open Finset
section
lemma jA{n:ℕ}[gM n](x y:γ n):∑χ:õ ℂ n,χ x*au (χ y)=if gR y∧y=x then(n.totient:ℂ)else 0:=by
 by_cases hy:gR y
 ·have B_:∀χ:õ ℂ n,au (χ y)=χ y⁻¹:=by
   intro χ;have h1:χ y*χ y⁻¹=1:=by rw[←ϒ,ZMod.mul_inv_of_unit y hy,EN]
   have hn:‖χ y‖=1:=by obtain⟨u,rfl⟩:=hy;exact pJ χ u
   have kv:χ y≠0:=by intro h;rw[h]at hn;simp at hn
   have:au (χ y)=(χ y)⁻¹:=by rw[Complex.inv_def,ŉ,hn];simp[bE]
   rw[this,eq_comm];exact eq_inv_of_mul_eq_one_right h1
  simp_rw[B_];rw[Ç rfl (fun χ _=>Ϛ (χ x) (χ y⁻¹))];rw[pK ℂ hy x];simp[hy]
 ·have:∀χ:õ ℂ n,χ y=0:=fun χ=>χ.map_nonunit hy;simp[this,hy]
lemma g9{n:ℕ}[gM n](J:ý ℕ)(F:ℕ→ℂ):∑χ:õ ℂ n,(∑m∈J,F m*χ (m:γ n))*au (∑m∈J,F m*χ (m:γ n))=n.totient*∑b∈(Ϭ:ý (γ n)).filter gR,(∑m∈J.filter (fun m:ℕ=>(m:γ n)=b),F m)*au (∑m∈J.filter (fun m:ℕ=>(m:γ n)=b),F m):=by
 have lhs:∀χ:õ ℂ n,(∑m∈J,F m*χ (m:γ n))*au (∑m∈J,F m*χ (m:γ n))=∑m∈J,∑m'∈J,(F m*au (F m'))*(χ (m:γ n)*au (χ (m':γ n))):=by intro χ;rw[z0,Ĵ];refine Ç rfl fun m _=>Ç rfl fun m' _=>?_;rw[wL];ring
 simp_rw[lhs];rw[Ē];simp_rw[Ē (s:=(Ϭ:ý (õ ℂ n)))];simp_rw[←Õ,jA];have rhs:∀b:γ n,(∑m∈J.filter (fun m:ℕ=>(m:γ n)=b),F m)*au (∑m∈J.filter (fun m:ℕ=>(m:γ n)=b),F m)=∑m∈J,∑m'∈J,if(m:γ n)=b∧(m':γ n)=b then F m*au (F m')else 0:=by intro b;rw[z0,Ĵ,Č];refine Ç rfl fun m _=>?_;rw[Č];split_ifs with h1<;>simp[h1]
 simp_rw[rhs];rw[Õ];simp_rw[Õ];conv_rhs=>rw[Ē]
 refine Ç rfl fun m _=>?_;conv_rhs=>rw[Ē]
 refine Ç rfl fun m' _=>?_;rw[Č];by_cases hu:gR (m':γ n)∧(m':γ n)=m
 ·rw[aF hu,bR (m':γ n)];·rw[aF hu.1,aF ⟨hu.2.symm,rfl⟩];ring
  ·intro b _ hb;split_ifs with h1 h2<;>simp_all
  ·simp
 ·rw[Α hu,aa];symm;apply Ϯ;intro b _;split_ifs with h1 h2;·exfalso;apply hu;rw[h2.1,h2.2];exact⟨h1,rfl⟩
  ·simp
  ·simp
lemma gd{n:ℕ}[gM n](J:ý ℕ)(F:ℕ→ℂ):∑χ:õ ℂ n,‖∑m∈J,F m*χ (m:γ n)‖^2=n.totient*∑b∈(Ϭ:ý (γ n)).filter gR,‖∑m∈J.filter (fun m:ℕ=>(m:γ n)=b),F m‖^2:=by
 have fO:∀w:ℂ,(‖w‖^2:ℝ)=(w*au w).re:=by intro w;rw[bE,Ϣ,ŉ,gm]
 simp_rw[fO];rw[←cz,g9,←cz];simp[Complex.re_ofReal_mul]
lemma da(n:ℕ)[gM n]:((Ϭ:ý (γ n)).filter gR).card≤n.totient:=by
 classical
  have ar:(Ϭ:ý (γ n)).filter gR⊆Finset.image (Units.val:(γ n)ˣ→γ n) (Ϭ:ý (γ n)ˣ):=by intro x hx;rw[Å]at hx;obtain⟨u,rfl⟩:=hx.2;exact Finset.mem_image_of_mem _ (it u)
  calc _≤_:=ŀ ar
  _≤(Ϭ:ý (γ n)ˣ).card:=Finset.card_image_le
  _=n.totient:=by rw[g3,ZMod.card_units_eq_totient]
lemma k5{n:ℕ}[gM n](J:ý ℕ)(F:ℕ→ℂ):∑b∈(Ϭ:ý (γ n)).filter gR,‖∑m∈J.filter (fun m:ℕ=>(m:γ n)=b),F m‖≤Æ (∑χ:õ ℂ n,‖∑m∈J,F m*χ (m:γ n)‖^2):=by
 rw[gd];set s:=(Ϭ:ý (γ n)).filter gR;have h1:=ee (s:=s) (f:=fun b=>‖∑m∈J.filter (fun m:ℕ=>(m:γ n)=b),F m‖);have h2:(s.card:ℝ)≤n.totient:=by exact_mod_cast da n
 have h3:0≤∑b∈s,‖∑m∈J.filter (fun m:ℕ=>(m:γ n)=b),F m‖^2:=ï fun _ _=>by positivity
 rw[←Ű (ï fun _ _=>Þ _:(0:ℝ)≤_)];apply ÿ;calc _≤_:=h1
 _≤_:=by gcongr
lemma c0{n:ℕ}[gM n](J:ý ℕ)(Φ:ý ℕ→ℝ):∑b∈(Ñ n).filter (fun b=>û b n),Φ (J.filter (fun m=>m%n=b))=∑b∈(Ϭ:ý (γ n)).filter gR,Φ (J.filter (fun m:ℕ=>(m:γ n)=b)):=by
 apply ay (fun b:ℕ=>(b:γ n)) (fun x:γ n=>x.val);·intro b hb;simp only[Å,ĕ]at hb;simp only[Å,it,true_and];exact(k_ b n).2 hb.2
 ·intro x hx;simp only[Å,it,true_and]at hx;simp only[Å,ĕ];refine⟨ZMod.val_lt x,?_⟩;rw[←k_,md];exact hx
 ·intro b hb;simp only[Å,ĕ]at hb;exact ZMod.val_cast_of_lt hb.1
 ·intro x _;exact md x
 ·intro b hb;simp only[Å,ĕ]at hb;congr 1;ext m;simp only[Å,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hb.1]
lemma ge{n:ℕ}[gM n](J:ý ℕ)(F:ℕ→ℂ):∑b∈(Ñ n).filter (fun b=>û b n),‖∑m∈J.filter (fun m=>m%n=b),F m‖≤Æ (∑χ:õ ℂ n,‖∑m∈J,F m*χ (m:γ n)‖^2):=by rw[c0 J (fun s=>‖∑m∈s,F m‖)];exact k5 J F
lemma fV(f:ℕ→ℂ)(hf:∀n,‖f n‖≤1)(N L d:ℕ)(hd:0<d):‖∑m∈Ioc (N/d) ((N+L)/d),f m‖≤‖∑m∈Ioc (N/d) (N/d+L/d),f m‖+1:=by
 rw[Nat.add_div hd];split_ifs;·rw[Finset.sum_Ioc_succ_top (q5 _ _)];exact(al _ _).trans (by gcongr;exact hf _)
 ·simp
lemma jy(F:ℕ→ℝ)(hF:∀u,0≤F u)(S T:ý ℕ)(c d:ℕ)(hd:0<d)(ob:∀n∈S,(n+c)/d∈T):∑n∈S,F ((n+c)/d)≤d*∑u∈T,F u:=by
 rw[←ϟ ob,Õ];apply Í;intro u _;rw[Ç rfl (fun n hn=>by rw[(Å.1 hn).2]),Ą,ě];have hc:(S.filter (fun n=>(n+c)/d=u)).card≤(Ñ d).card:=by
  apply Finset.card_le_card_of_injOn (fun n=>(n+c)%d);·intro n _;simp only[Finset.coe_range,Set.mem_Iio];exact gN _ hd
  ·intro n hn n' w5 he;simp only[Finset.coe_filter,Set.mem_setOf_eq]at hn w5;have e1:=eH (n+c) d;have e2:=eH (n'+c) d;simp only at he;rw[hn.2,he]at e1;rw[w5.2]at e2;omega
 rw[ak]at hc;have:((S.filter (fun n=>(n+c)/d=u)).card:ℝ)≤d:=by exact_mod_cast hc
 exact æ this (hF u)
lemma iB(f:ℕ→ℂ)(Z h:ℕ):∫x in(Z:ℝ)..(2*(Z:ℝ)),‖(1/((h:ℝ):ℂ))*∑n∈Icc ⌈x⌉₊ ⌊x+(h:ℝ)⌋₊,f n‖^2=∑u∈î Z (2*Z),‖(1/((h:ℝ):ℂ))*∑n∈Ioc u (u+h),f n‖^2:=by
 set F:ℝ→ℝ:=fun x=>‖(1/((h:ℝ):ℂ))*∑n∈Icc ⌈x⌉₊ ⌊x+(h:ℝ)⌋₊,f n‖^2 with o3;set c:ℕ→ℝ:=fun u=>‖(1/((h:ℝ):ℂ))*∑n∈Ioc u (u+h),f n‖^2 with vY;have hF:∀u:ℕ,∀x∈Set.Ioo (u:ℝ) (u+1),F x=c u:=by
  intro u x hx;have h1:⌈x⌉₊=u+1:=by rw[Nat.ceil_eq_iff (by omega)];push_cast;constructor<;>linarith[hx.1,hx.2]
  have h2:⌊x+(h:ℝ)⌋₊=u+h:=by rw[Nat.floor_eq_iff (by linarith[hx.1,(Ğ u:(0:ℝ)≤u),(Ğ h:(0:ℝ)≤h)])];push_cast;constructor<;>linarith[hx.1,hx.2]
  have h3:Icc (u+1) (u+h)=Ioc u (u+h):=by ext m;simp only[Ä,č];omega
  simp only[o3,vY,h1,h2,h3]
 have mO:∀u:ℕ,ç F Ë (u:ℝ) ((u:ℝ)+1)∧∫x in(u:ℝ)..((u:ℝ)+1),F x=c u:=by
  intro u;have eF:(u:ℝ)≤u+1:=by linarith
  constructor;·rw[å eF,integrableOn_Ioc_iff_integrableOn_Ioo];refine(Ŀ (C:=c u) ?_).congr_fun (fun x hx=>(hF u x hx).symm) ue;simp
  ·rw[à eF,wT,Ŝ ue (hF u)];simp
 have dq:=bH (μ:=Ë) (f:=F) (a:=fun k:ℕ=>((Z+k:ℕ):ℝ)) (n:=Z) (fun k _=>by have:=(mO (Z+k)).1;simpa[ie,add_assoc]using this);have e0:((Z+0:ℕ):ℝ)=Z:=by simp
 have eZ:((Z+Z:ℕ):ℝ)=2*Z:=by push_cast;ring
 simp only[e0,eZ]at dq;rw[←dq,i',show 2*Z-Z=Z by omega];refine Ç rfl fun k _=>?_;have:=(mO (Z+k)).2;rw[show(((Z+(k+1):ℕ)):ℝ)=((Z+k:ℕ):ℝ)+1 by push_cast;ring];exact this
lemma fn(ψ:ℕ→ℂ)(q:ℕ)(jt:∀m,ψ (m+q)=ψ m)(x t:ℕ):ψ (x+q*t)=ψ x:=by induction t with|zero=>simp|succ t ih=>rw[show x+q*(t+1)=(x+q*t)+q by ring,jt,ih]
lemma fk(g:ℕ→ℂ)(aX:∀m n,g (m*n)=g m*g n)(hb:∀n,‖g n‖≤1)(ψ:ℕ→ℂ)(q:ℕ)(hq:0<q)(jt:∀m,ψ (m+q)=ψ m)(BI:∀m,‖ψ m‖≤1)(A B:ℕ):‖∑m∈Ioc A B,g m*ψ m‖≤∑d∈q.divisors,∑b∈(Ñ (q/d)).filter (fun b=>û b (q/d)),‖∑m∈(Ioc (A/d) (B/d)).filter (fun m=>m%(q/d)=b),g m‖:=by
 have kP:∀m∈Ioc A B,bB m q∈q.divisors:=fun m _=>Β.2 ⟨pD m q,hq.ne'⟩;rw[←ϟ kP];refine(Ĭ _ _).trans (Í fun d hd=>?_);have vJ:d∣q:=bf hd;have qy:0<d:=eg hd;set q':=q/d with Cn;have uR:q=d*q':=(đ vJ).symm;have x6:0<q':=bg (ś hq vJ) qy;have uk:∑m∈(Ioc A B).filter (fun m=>bB m q=d),g m*ψ m=∑m'∈(Ioc (A/d) (B/d)).filter (fun m'=>û m' q'),g (d*m')*ψ (d*m'):=by
  apply ay (fun m:ℕ=>m/d) (fun m':ℕ=>d*m');·intro m hm;simp only[Å,č]at hm⊢;obtain⟨⟨h1,h2⟩,h3⟩:=hm;have vM:d∣m:=h3▸eh m q;refine⟨⟨Nat.div_lt_div_of_lt_of_dvd vM h1,Χ h2⟩,?_⟩;have:=Nat.coprime_div_gcd_div_gcd (m:=m) (n:=q) (by rw[h3];exact qy);rwa[h3]at this
  ·intro m' lF;simp only[Å,č]at lF⊢;obtain⟨⟨h1,h2⟩,h3⟩:=lF;refine⟨⟨?_,?_⟩,?_⟩;·have:=(bQ qy).1 h1;linarith[Ϛ m' d]
   ·have:=(Ž qy).1 h2;linarith[Ϛ m' d]
   ·rw[uR,Nat.gcd_mul_left,h3,ł]
  ·intro m hm;simp only[Å]at hm;have vM:d∣m:=hm.2▸eh m q;exact đ vM
  ·intro m' _;exact be m' qy
  ·intro m hm;simp only[Å]at hm;have vM:d∣m:=hm.2▸eh m q;rw[đ vM]
 rw[uk];have sE:∀m'∈(Ioc (A/d) (B/d)).filter (fun m'=>û m' q'),m'%q'∈(Ñ q').filter (fun b=>û b q'):=by intro m' lF;simp only[Å,ĕ]at lF⊢;refine⟨gN _ x6,?_⟩;have:=lF.2;unfold û at this⊢;rw[←xy,wO,this]
 rw[←ϟ sE];refine(Ĭ _ _).trans (Í fun b rJ=>?_);simp only[Å,ĕ]at rJ;have gz:((Ioc (A/d) (B/d)).filter (fun m'=>û m' q')).filter (fun m'=>m'%q'=b)=(Ioc (A/d) (B/d)).filter (fun m'=>m'%q'=b):=by
  rw[Finset.filter_filter];apply mj;intro m' _;constructor;·exact fun h=>h.2
  ·intro h;refine⟨?_,h⟩;have:=rJ.2;rw[←h]at this;unfold û at this⊢;rw[←xy,wO]at this;exact this
 rw[gz];have kc:∀m'∈(Ioc (A/d) (B/d)).filter (fun m'=>m'%q'=b),g (d*m')*ψ (d*m')=(g d*ψ (d*b))*g m':=by
  intro m' lF;simp only[Å]at lF;have:d*m'=d*b+q*(m'/q'):=by
   conv_lhs=>rw[←r1 m' q',lF.2]
   rw[uR];ring
  rw[this,fn ψ q jt,←this,aX];ring
 rw[Ç rfl kc,←Õ,í];have h1:‖g d*ψ (d*b)‖≤1:=by
  rw[í];calc
  ‖g d‖*‖ψ (d*b)‖≤1*1:=by
   gcongr;·exact hb d
   ·exact BI _
  _=1:=by ring
 calc _≤1*‖∑m'∈(Ioc (A/d) (B/d)).filter (fun m'=>m'%q'=b),g m'‖:=by gcongr
 _=_:=Ř _
lemma gJ(F:ℕ→ℂ)(L K:ℕ):∑j∈Ioc 0 (K*L),F j=∑k∈Ñ K,∑j∈Ioc (k*L) (k*L+L),F j:=by induction K with|zero=>simp|succ K ih=>rw[ag,←ih,show(K+1)*L=K*L+L by ring,jf _ (np _) (q5 _ _)]
lemma l4(v w:ℕ→ℂ)(hv:∀j,‖v j‖≤1)(hw:∀j,‖w j‖≤1)(H L:ℕ)(hL:0<L)(δ:ℝ)(dp:∀k j:ℕ,k*L<j→j≤k*L+L→‖w j-w (k*L)‖≤δ):‖∑j∈Icc 1 H,v j*w j‖≤∑k∈Ñ (H/L),‖∑j∈Ioc (k*L) (k*L+L),v j‖+(H/L:ℕ)*L*δ+L:=by
 have gF:Icc 1 H=Ioc 0 H:=by ext j;simp only[Ä,č];omega
 have Be:H/L*L≤H:=Œ H L;rw[gF,←jf _ (np _) Be,gJ];have a_:∀k:ℕ,‖∑j∈Ioc (k*L) (k*L+L),v j*w j‖≤‖∑j∈Ioc (k*L) (k*L+L),v j‖+L*δ:=by
  intro k;have e:∑j∈Ioc (k*L) (k*L+L),v j*w j=w (k*L)*∑j∈Ioc (k*L) (k*L+L),v j+∑j∈Ioc (k*L) (k*L+L),v j*(w j-w (k*L)):=by rw[Õ,←ħ];refine Ç rfl fun j _=>by ring
  rw[e];refine(al _ _).trans (Ĳ ?_ ?_)
  ·rw[í];calc _≤1*‖∑j∈Ioc (k*L) (k*L+L),v j‖:=by gcongr;exact hw _
   _=_:=Ř _
  ·refine(Ĭ _ _).trans ?_;calc
   ∑j∈Ioc (k*L) (k*L+L),‖v j*(w j-w (k*L))‖≤∑j∈Ioc (k*L) (k*L+L),δ:=by
    refine Í fun j hj=>?_;rw[č]at hj;rw[í];calc
    _≤1*δ:=by
     gcongr;·exact hv j
     ·exact dp k j hj.1 hj.2
    _=δ:=Ř _
   _=L*δ:=by rw[Ą,wS,ě,Nat.add_sub_cancel_left]
 have Ch:‖∑j∈Ioc (H/L*L) H,v j*w j‖≤L:=by
  refine(Ĭ _ _).trans ?_;calc
  ∑j∈Ioc (H/L*L) H,‖v j*w j‖≤∑j∈Ioc (H/L*L) H,(1:ℝ):=by
   refine Í fun j _=>?_;rw[í];calc
   _≤(1:ℝ)*1:=by
    gcongr;·exact hv j
    ·exact hw j
   _=1:=Ř _
  _≤L:=by
   rw[Ą,wS,ě,ł];have:=r1 H L;have h2:=gN H hL;have:H-H/L*L≤L:=by have:H/L*L=L*(H/L):=Ϛ _ _;omega
   exact_mod_cast this
 refine(al _ _).trans ?_;have dq:‖∑k∈Ñ (H/L),∑j∈Ioc (k*L) (k*L+L),v j*w j‖≤∑k∈Ñ (H/L),‖∑j∈Ioc (k*L) (k*L+L),v j‖+(H/L:ℕ)*L*δ:=by refine(Ĭ _ _).trans ?_;refine(Í fun k _=>a_ k).trans ?_;rw[ħ,Ą,ak,ě];linarith
 linarith
lemma fx(β x y:ℝ):‖Ã (2*Ð*Ì*β*x)-Ã (2*Ð*Ì*β*y)‖≤2*Ð*|β| *|x-y|:=by
 have e:Ã (2*Ð*Ì*β*x)-Ã (2*Ð*Ì*β*y)=Ã (2*Ð*Ì*β*y)*(Ã (Ì*((2*Ð*β*(x-y):ℝ):ℂ))-1):=by rw[li,←Ď,ł];congr 2;push_cast;ring
 rw[e,í];have h1:‖Ã (2*Ð*Ì*β*y)‖=1:=by rw[show(2*Ð*Ì*β*y:ℂ)=((2*Ð*β*y:ℝ):ℂ)*Ì by push_cast;ring];exact ø _
 rw[h1,Ř];refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (dR ?_);rw[ģ,Ÿ,Ÿ,Ÿ,ĸ (by norm_num:(0:ℝ)<2),ĸ fd]
lemma g7(g:ℕ→ℂ)(aX:∀m n,g (m*n)=g m*g n)(hb:∀n,‖g n‖≤1)(q:ℕ)(hq:0<q)(a:ℤ)(α:ℝ)(H L:ℕ)(hL:0<L)(n:ℕ):‖∑j∈Icc 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))‖≤∑k∈Ñ (H/L),∑d∈q.divisors,∑b∈(Ñ (q/d)).filter (fun b=>û b (q/d)),‖∑m∈(Ioc ((n+k*L)/d) ((n+k*L+L)/d)).filter (fun m=>m%(q/d)=b),g m‖+(H/L:ℕ)*L*(2*Ð*|α-a/q| *L)+L:=by
 set β:ℝ:=α-a/q with wY;set θ:ℝ:=(a:ℝ)/q with lt;set ψ:ℕ→ℂ:=fun m=>Ã (2*Ð*Ì*θ*((m:ℝ):ℂ))with ls;set v:ℕ→ℂ:=fun j=>g (n+j)*ψ (n+j)with rc;set w:ℕ→ℂ:=fun j=>Ã (2*Ð*Ì*β*((j:ℝ):ℂ))*Ã (-(2*Ð*Ì*θ*((n:ℝ):ℂ)))with iD;have eC:∀r:ℝ,‖Ã (2*Ð*Ì*(r:ℂ))‖=1:=by intro r;rw[show(2*Ð*Ì*(r:ℂ))=((2*Ð*r:ℝ):ℂ)*Ì by push_cast;ring];exact ø _
 have us:∀m,‖ψ m‖≤1:=by intro m;simp only[ls];rw[show(2*Ð*Ì*θ*((m:ℝ):ℂ))=2*Ð*Ì*((θ*m:ℝ):ℂ)by push_cast;ring,eC]
 have B2:∀j,‖w j‖≤1:=by intro j;simp only[iD];rw[í,show(2*Ð*Ì*β*((j:ℝ):ℂ))=2*Ð*Ì*((β*j:ℝ):ℂ)by push_cast;ring,show-(2*Ð*Ì*θ*((n:ℝ):ℂ))=2*Ð*Ì*((-(θ*n)):ℝ)by push_cast;ring,eC,eC,Ř]
 have B4:∀j,‖v j‖≤1:=by
  intro j;simp only[rc];rw[í];calc
  _≤(1:ℝ)*1:=by
   gcongr;·exact hb _
   ·exact us _
  _=1:=Ř _
 have jt:∀m,ψ (m+q)=ψ m:=by
  intro m;simp only[ls];have:(2*Ð*Ì*θ*(((m+q:ℕ):ℝ):ℂ))=2*Ð*Ì*θ*((m:ℝ):ℂ)+(a:ℂ)*(2*Ð*Ì):=by
   simp only[lt];have Cn:(q:ℂ)≠0:=by exact_mod_cast hq.ne'
   push_cast;field_simp
  rw[this,Ď,go,ł]
 have dp:∀k j:ℕ,k*L<j→j≤k*L+L→‖w j-w (k*L)‖≤2*Ð*|β| *L:=by
  intro k j h1 h2;simp only[iD];rw[←sub_mul,í,show-(2*Ð*Ì*θ*((n:ℝ):ℂ))=2*Ð*Ì*((-(θ*n)):ℝ)by push_cast;ring,eC,ł];refine(fx β j ((k*L:ℕ):ℝ)).trans ?_;have t_:((k*L:ℕ):ℝ)<j:=by exact_mod_cast h1
  have nx:(j:ℝ)≤((k*L:ℕ):ℝ)+L:=by exact_mod_cast h2
  have:|(j:ℝ)-((k*L:ℕ):ℝ)|≤L:=by rw[ϛ];constructor<;>linarith
  gcongr
 have dY:∀j,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))=v j*w j:=by
  intro j;simp only[rc,iD,ls];have e4:∀x y z w':ℂ,x*y*(z*w')=x*(y*z*w'):=by intros;ring
  rw[e4,←Ď,←Ď];congr 2;simp only[wY,lt];push_cast;ring
 rw[Ç rfl (fun j _=>dY j)];refine(l4 v w B4 B2 H L hL _ dp).trans ?_;gcongr with k hk;have ly:∑j∈Ioc (k*L) (k*L+L),v j=∑m∈Ioc (n+k*L) (n+k*L+L),g m*ψ m:=by
  apply ay (fun j:ℕ=>n+j) (fun m:ℕ=>m-n);·intro j hj;simp only[č]at hj⊢;omega
  ·intro m hm;simp only[č]at hm⊢;omega
  ·intro j _;simp
  ·intro m hm;simp only[č]at hm;omega
  ·intro j _;rfl
 rw[ly];exact fk g aX hb ψ q hq jt us (n+k*L) (n+k*L+L)
lemma ea(a b:ℝ)(ha:1≤a)(d_:a≤b):Á (Æ (À a))≤Á (Æ (À b)):=ď.2 (ÿ (Ø (by linarith) d_))
lemma ed(H Z:ℝ)(hH:1≤H)(hZ:Á (À H^2)≤Z):H≤Á (Æ (À Z)):=by
 have hl:0≤À H:=ľ hH;have AR:0<Z:=ă (ã _) hZ;have h1:À H^2≤À Z:=by rw[←İ (À H^2)];exact Ø (ã _) hZ
 have h2:À H≤Æ (À Z):=by rw[←Ű hl];exact ÿ h1
 calc H=Á (À H):=(ĥ (by linarith)).symm
 _≤_:=ď.2 h2
lemma kn(C bZ:ℝ)(mG:∀X h:ℝ,bZ≤X→10≤h→h≤Á (Æ (À X))→∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀M:ℝ,1≤M→(∀t:ℝ,|t|≤X→M≤∑p∈(Â 1 ⌊X⌋₊).filter ò,(1-(f p*Ã (-Ì*t*À (p:ℝ))).re)/(p:ℝ))→(1/X)*∫x in X..(2*X),‖(1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,f n‖^2≤C*(Á (-M)*M+À (À h)^2/À h^2+1/À X^(1/50:ℝ)))(f:ℕ→ℂ)(ou:f 1=1)(sX:∀m n:ℕ,f (m*n)=f m*f n)(h9:∀n:ℕ,‖f n‖≤1)(Z h:ℕ)(oL:bZ≤Z)(tC:10≤h)(qF:10≤Z)(vv:(h:ℝ)≤Á (Æ (À Z)))(M:ℝ)(oZ:1≤M)(hM:∀t:ℝ,|t|≤Z→M≤∑p∈(Â 1 Z).filter ò,(1-(f p*Ã (-Ì*t*À (p:ℝ))).re)/(p:ℝ)):∑u∈î Z (2*Z),‖∑n∈Ioc u (u+h),f n‖^2≤(h:ℝ)^2*Z*(C*(Á (-M)*M+À (À h)^2/À h^2+1/À Z^(1/50:ℝ))):=by
 have oF:(0:ℝ)<Z:=by
  have:(10:ℝ)≤Z:=by exact_mod_cast qF
  linarith
 have vu:(0:ℝ)<h:=by exact_mod_cast(by omega:0<h)
 have mO:=mG Z h oL (by exact_mod_cast tC) vv f ou sX h9 M oZ (by simpa[dH]using hM);rw[iB]at mO;have e:∀u,‖(1/((h:ℝ):ℂ))*∑n∈Ioc u (u+h),f n‖^2=‖∑n∈Ioc u (u+h),f n‖^2/(h:ℝ)^2:=by intro u;rw[í,g0,dP,jI,Û,ģ,ĸ vu];ring
 simp_rw[e,←pI]at mO;set S:=∑u∈î Z (2*Z),‖∑n∈Ioc u (u+h),f n‖^2;set R:=C*(Á (-M)*M+À (À h)^2/À h^2+1/À Z^(1/50:ℝ));have:S=(h:ℝ)^2*Z*(1/(Z:ℝ)*(S/(h:ℝ)^2)):=by field_simp
 rw[this];gcongr
lemma gu(a b:ℝ)(ha:0≤a)(hb:0≤b):Æ (a+b)≤Æ a+Æ b:=by rw[←Ű (by positivity:0≤Æ a+Æ b)];apply ÿ;nlinarith[aJ ha,aJ hb,ž a,ž b]
lemma g4(s:ý ℕ)(x:ℕ→ℝ)(hx:∀n,0≤x n):∑n∈s,Æ (x n)≤Æ (s.card*∑n∈s,x n):=by have h1:=ee (s:=s) (f:=fun n=>Æ (x n));simp only[aJ (hx _)]at h1;rw[←Ű (ï fun n _=>ž (x n))];exact ÿ h1
lemma gf(ť:ℕ)[gM ť]:(q6 (õ ℂ ť):ℝ)≤ť:=by rw[←Nat.card_eq_fintype_card,pL];exact_mod_cast Nat.totient_le ť
lemma l6(C bZ:ℝ)(mG:∀X h:ℝ,bZ≤X→10≤h→h≤Á (Æ (À X))→∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀M:ℝ,1≤M→(∀t:ℝ,|t|≤X→M≤∑p∈(Â 1 ⌊X⌋₊).filter ò,(1-(f p*Ã (-Ì*t*À (p:ℝ))).re)/(p:ℝ))→(1/X)*∫x in X..(2*X),‖(1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,f n‖^2≤C*(Á (-M)*M+À (À h)^2/À h^2+1/À X^(1/50:ℝ)))(g:ℕ→ℂ)(rA:g 1=1)(aX:∀m n:ℕ,g (m*n)=g m*g n)(hb:∀n:ℕ,‖g n‖≤1)(ť:ℕ)[gM ť](d L c Y Z:ℕ)(hd:0<d)(ob:∀n∈î Y (2*Y),(n+c)/d∈î Z (2*(2*Z)))(yE:d*Z≤Y)(oL:bZ≤Z)(tC:10≤L/d)(qF:10≤Z)(vv:((L/d:ℕ):ℝ)≤Á (Æ (À Z)))(M:ℝ)(oZ:1≤M)(E:ℝ)(hM:∀χ:õ ℂ ť,∀Z':ℕ,(Z'=Z∨Z'=2*Z)→∀t:ℝ,|t|≤Z'→M≤∑p∈(Â 1 Z').filter ò,(1-(g p*χ (p:γ ť)*Ã (-Ì*t*À (p:ℝ))).re)/(p:ℝ))(hE:∀Z':ℕ,(Z'=Z∨Z'=2*Z)→C*(Á (-M)*M+À (À ((L/d:ℕ):ℝ))^2/À ((L/d:ℕ):ℝ)^2+1/À Z'^(1/50:ℝ))≤E):∑n∈î Y (2*Y),∑b∈(Ñ ť).filter (fun b=>û b ť),‖∑m∈(Ioc ((n+c)/d) ((n+c+L)/d)).filter (fun m=>m%ť=b),g m‖≤Y*((L/d:ℕ):ℝ)*Æ (6*ť*E)+Y*Æ (2*ť):=by
 set h:=L/d with hh;set F:õ ℂ ť→ℕ→ℝ:=fun χ u=>‖∑m∈Ioc u (u+h),g m*χ (m:γ ť)‖^2 with o3;set N:ℝ:=(q6 (õ ℂ ť):ℝ)with wg;have hN:N≤ť:=gf ť;have xo:∀χ u,0≤F χ u:=fun χ u=>by positivity
 have ou:∀χ:õ ℂ ť,(fun m:ℕ=>g m*χ (m:γ ť)) 1=1:=by intro χ;simp[rA]
 have sX:∀χ:õ ℂ ť,∀m n:ℕ,(fun m:ℕ=>g m*χ (m:γ ť)) (m*n)=(fun m:ℕ=>g m*χ (m:γ ť)) m*(fun m:ℕ=>g m*χ (m:γ ť)) n:=by intro χ m n;simp only[aX,wR,ϒ];ring
 have h9:∀χ:õ ℂ ť,∀n:ℕ,‖(fun m:ℕ=>g m*χ (m:γ ť)) n‖≤1:=by
  intro χ n;simp only[í];calc
  _≤(1:ℝ)*1:=by
   gcongr;·exact hb n
   ·exact d3 χ _
  _=1:=Ř _
 have a_:∀χ:õ ℂ ť,∀Z':ℕ,(Z'=Z∨Z'=2*Z)→∑u∈î Z' (2*Z'),F χ u≤(h:ℝ)^2*Z'*E:=by
  intro χ Z' rO;have oH:Z≤Z':=by rcases rO with rfl|rfl<;>omega
  have oG:(Z:ℝ)≤Z':=by exact_mod_cast oH
  have:=kn C bZ mG _ (ou χ) (sX χ) (h9 χ) Z' h (oL.trans oG) tC (by omega) (vv.trans (ea _ _ (by exact_mod_cast(show 1≤Z by omega)) oG)) M oZ (fun t ht=>by simpa[bG]using hM χ Z' rO t ht);refine this.trans ?_;gcongr;exact hE Z' rO
 have tt:0≤E:=by
  have h1:=a_ 1 Z (Or.inl rfl);have h2:0≤∑u∈î Z (2*Z),F 1 u:=ï fun u _=>xo 1 u;have h3:(0:ℝ)<(h:ℝ)^2*Z:=by
   have:(0:ℝ)<h:=by exact_mod_cast(by omega:0<h)
   have:(0:ℝ)<Z:=by exact_mod_cast(by omega:0<Z)
   positivity
  by_contra p';push_neg at p';nlinarith
 have vC:∀χ:õ ℂ ť,∑u∈î Z (2*(2*Z)),F χ u≤3*(h:ℝ)^2*Z*E:=by intro χ;rw[←Finset.sum_Ico_consecutive _ (by omega:Z≤2*Z) (by omega:2*Z≤2*(2*Z))];have h1:=a_ χ Z (Or.inl rfl);have h2:=a_ χ (2*Z) (Or.inr rfl);push_cast at h2;linarith
 have js:∀n,∑b∈(Ñ ť).filter (fun b=>û b ť),‖∑m∈(Ioc ((n+c)/d) ((n+c+L)/d)).filter (fun m=>m%ť=b),g m‖≤Æ (2*∑χ,F χ ((n+c)/d))+Æ (2*N):=by
  intro n;refine(ge (Ioc ((n+c)/d) ((n+c+L)/d)) g).trans ?_;refine Ò ?_ (gu _ _ (by positivity) (by positivity));apply ÿ;have:∀χ:õ ℂ ť,‖∑m∈Ioc ((n+c)/d) ((n+c+L)/d),g m*χ (m:γ ť)‖^2≤2*F χ ((n+c)/d)+2:=by intro χ;have h1:=fV (fun m=>g m*χ (m:γ ť)) (h9 χ) (n+c) L d hd;rw[←hh]at h1;have h0:=Þ (∑m∈Ioc ((n+c)/d) ((n+c+L)/d),g m*χ (m:γ ť));simp only[o3];set x:=‖∑m∈Ioc ((n+c)/d) ((n+c)/d+h),g m*χ (m:γ ť)‖;nlinarith[mul_self_le_mul_self h0 h1,Ú (x-1)]
  calc _≤∑χ:õ ℂ ť,(2*F χ ((n+c)/d)+2):=Í fun χ _=>this χ
  _=2*∑χ,F χ ((n+c)/d)+2*N:=by rw[ħ,Õ,Ą,g3,ě,wg];ring
 refine(Í fun n _=>js n).trans ?_;rw[ħ,Ą,ig,ě,show 2*Y-Y=Y by omega];have E':Æ (2*N)≤Æ (2*ť):=ÿ (by linarith);have FC:(0:ℝ)≤Y:=Ğ Y;have iI:∑n∈î Y (2*Y),Æ (2*∑χ,F χ ((n+c)/d))≤Y*(h:ℝ)*Æ (6*ť*E):=by
  refine(g4 _ _ (fun n=>by positivity)).trans ?_;rw[ig,show 2*Y-Y=Y by omega];have hC:∑n∈î Y (2*Y),2*∑χ,F χ ((n+c)/d)≤2*(N*(3*(h:ℝ)^2*Y*E)):=by
   rw[←Õ];gcongr;rw[Ē];calc∑χ:õ ℂ ť,∑n∈î Y (2*Y),F χ ((n+c)/d)≤∑χ:õ ℂ ť,(d:ℝ)*(3*(h:ℝ)^2*Z*E):=by refine Í fun χ _=>?_;refine(jy (F χ) (xo χ) _ _ c d hd ob).trans ?_;gcongr;exact vC χ
   _≤∑χ:õ ℂ ť,3*(h:ℝ)^2*Y*E:=by
    refine Í fun χ _=>?_;have:(d:ℝ)*Z≤Y:=by exact_mod_cast yE
    have h3:0≤3*(h:ℝ)^2*E:=by positivity
    nlinarith
   _=N*(3*(h:ℝ)^2*Y*E):=by rw[Ą,g3,ě]
  calc
  Æ (Y*∑n∈î Y (2*Y),2*∑χ,F χ ((n+c)/d))≤Æ ((Y*h)^2*(6*ť*E)):=by
   apply ÿ;have h4:0≤3*(h:ℝ)^2*Y*E:=by positivity
   calc _≤(Y:ℝ)*(2*(N*(3*(h:ℝ)^2*Y*E))):=by gcongr
   _≤(Y:ℝ)*(2*(ť*(3*(h:ℝ)^2*Y*E))):=by gcongr
   _=_:=by ring
  _=Y*h*Æ (6*ť*E):=by rw[kx (by positivity),Ű (by positivity)]
 have:(Y:ℝ)*Æ (2*N)≤Y*Æ (2*ť):=by gcongr
 linarith
lemma eb(q L:ℕ)(hq:0<q):∑d∈q.divisors,((L/d:ℕ):ℝ)≤L*(1+À q):=by
 have h1:∀d∈q.divisors,((L/d:ℕ):ℝ)≤L*(1/(d:ℝ)):=by intro d _;rw[an];exact cy
 refine(Í h1).trans ?_;rw[←Õ];gcongr;have ar:q.divisors⊆Icc 1 q:=by intro d hd;rw[Ä];exact⟨eg hd,tN hd⟩
 calc∑d∈q.divisors,1/(d:ℝ)≤∑d∈Icc 1 q,1/(d:ℝ):=Ô ar (fun _ _ _=>by positivity)
 _=(harmonic q:ℝ):=by rw[harmonic_eq_sum_Icc];push_cast;simp only[aH]
 _≤1+À q:=harmonic_le_one_add_log q
lemma gx(H h:ℝ)(tC:10≤Æ H)(w7:Æ H≤h)(CS:h≤H):À (À h)^2/À h^2≤4*(À (À H)^2/À H^2):=by
 have o1:0<H:=by by_contra hc;push_neg at hc;have:Æ H=0:=gp.2 hc;linarith
 have du:0<h:=by linarith
 have he:Á 1≤10:=by have:=ī;linarith
 have sK:1≤À h:=by rw[←İ 1];exact Ø (ã 1) (by linarith)
 have vc:À h≤À H:=Ø du CS;have AC:À H/2≤À h:=by
  have:À (Æ H)=À H/2:=by rw[tL o1.le]
  rw[←this];exact Ø (by linarith) w7
 have CE:0≤À (À h):=ľ sK;have CF:À (À h)≤À (À H):=Ø (by linarith) vc;have FZ:0<À H:=by linarith
 rw[Đ (by positivity)];have h1:À (À h)^2≤À (À H)^2:=by gcongr
 have h2:À H^2≤4*À h^2:=by nlinarith
 calc À (À h)^2≤À (À H)^2:=h1
 _=4*(À (À H)^2/À H^2)*(À H^2/4):=by field_simp
 _≤4*(À (À H)^2/À H^2)*À h^2:=by gcongr;linarith
lemma br(x:ℝ)(hx:0≤x):x^(3/2:ℝ)=x*Æ x:=by
 rw[show(3/2:ℝ)=1+1/2 by norm_num,g2];rcases hx.eq_or_lt with h|h;·subst h;simp only[eX];exact Real.zero_rpow (by norm_num)
 ·rw[aj h,ah]
lemma Ļ(k:ℕ)(δ:ℝ)(dp:0<δ):∀ᶠx:ℝ in Ů,À x^k≤δ*Æ x:=by have h:=(isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num:(0:ℝ)<1/2)).bound dp;filter_upwards[h,Ĩ (1:ℝ)]with x hx nL;have d9:0≤À x:=ľ nL;rw[ģ,ģ,é (by positivity),é (by positivity),Ų]at hx;rw[g2];exact hx
lemma k6(ε C:ℝ)(nu:0<ε)(pW:ε≤1)(hC:0<C):∃bx:ℕ,∀H:ℕ,bx≤H→1≤À H^(3/2:ℝ)∧10≤Æ H∧0<⌊ε*H/(24*À H^(3/2:ℝ))⌋₊∧(⌊ε*H/(24*À H^(3/2:ℝ))⌋₊:ℝ)*(2*Ð*À H^(3/2:ℝ)+1)≤ε*H/3∧((H/⌊ε*H/(24*À H^(3/2:ℝ))⌋₊:ℕ):ℝ)*À H^(3/2:ℝ)*Æ (2*À H^(3/2:ℝ))≤ε*H/3∧(∀d:ℕ,1≤d→(d:ℝ)≤À H^(3/2:ℝ)→Æ H≤((⌊ε*H/(24*À H^(3/2:ℝ))⌋₊/d:ℕ):ℝ)∧((⌊ε*H/(24*À H^(3/2:ℝ))⌋₊/d:ℕ):ℝ)≤H)∧162*C*À H^(3/2:ℝ)*(1+À (À H^(3/2:ℝ)))^2*(4*(À (À H)^2/À H^2))≤ε^2:=by
 have tf:∀ᶠH:ℝ in Ů,3≤À H:=ō.eventually (Ĩ 3);have tX:=Ļ 8 (ε^2/1000) (by positivity);have yO:∀ᶠH:ℝ in Ů,À H^8≤ε^2/1000*Æ H:=by filter_upwards[tX]with H hH;exact hH
 have Dj:∀ᶠH:ℝ in Ů,À (À H)^4≤ε^2/(5000*C)*Æ (À H):=ō.eventually (Ļ 4 _ (by positivity));have Di:∀ᶠH:ℝ in Ů,100≤Æ H:=by filter_upwards[Ĩ (10000:ℝ)]with H hH;rw[show(100:ℝ)=Æ 10000 by rw[show(10000:ℝ)=100^2 by norm_num,Ű (by norm_num)]];exact ÿ hH
 have kY:=(tf.and (yO.and (Dj.and Di)));obtain⟨bx,gW⟩:=Ψ.1 (dA.eventually kY);refine⟨bx,fun H hH=>?_⟩;obtain⟨b1,b2,b3,b4⟩:=gW H hH;set x:=À (H:ℝ)with hx;set s:=Æ x with hs;set W:=x^(3/2:ℝ)with hW;set sH:=Æ (H:ℝ)with Ce;have f':(0:ℝ)<H:=by by_contra hc;push_neg at hc;have:sH=0:=gp.2 hc;linarith
 have uO:sH^2=H:=aJ f'.le;have dX:0<x:=by linarith
 have w0:s^2=x:=aJ dX.le;have rj:1≤ s:=by rw[hs,show(1:ℝ)=Æ 1 by simp];exact ÿ (by linarith)
 have xW:s≤x:=by
  calc s=s*1:=(ł s).symm
  _≤ s*s:=by gcongr
  _=x:=by rw[←w0];ring
 have y5:W=x*s:=br x dX.le;have oQ:x≤W:=by rw[y5];exact le_mul_of_one_le_right dX.le rj
 have y4:W≤x^2:=by rw[y5,sq];exact É xW dX.le
 have f9:0<W:=by linarith
 have BW:1≤x:=by linarith
 have fs:∀k:ℕ,k≤8→x^k≤x^8:=fun k hk=>Ť BW hk;have x1:sH≤H:=by
  calc sH=sH*1:=(ł sH).symm
  _≤ sH*sH:=by gcongr;linarith
  _=H:=by rw[←uO];ring
 have BV:x^8≤ε^2/1000*sH:=b2;set L:=⌊ε*H/(24*W)⌋₊with hL;have zq:(L:ℝ)≤ε*H/(24*W):=ĵ (by positivity);have zr:ε*H/(24*W)-1<L:=ϝ _;have AW:W^2≤x^4:=by
  calc W^2≤(x^2)^2:=Ö f9.le y4 2
  _=x^4:=by ring
 have FI:W^3≤x^6:=by
  have:W^3=W^2*W:=by ring
  rw[this];calc W^2*W≤x^4*x^2:=by gcongr
  _=x^6:=by ring
 have z':=fs 4 (by norm_num);have E4:=fs 6 (by norm_num);have pu:Ð<3.15:=Real.pi_lt_d2;have fv:24*W^2*(sH+2)≤ε*H:=by
  have h1:24*W^2*(sH+2)≤24*(ε^2/1000*sH)*(2*sH):=by
   have:W^2≤ε^2/1000*sH:=by linarith
   have:sH+2≤2*sH:=by linarith
   gcongr
  have h2:24*(ε^2/1000*sH)*(2*sH)=48*ε^2/1000*H:=by rw[←uO];ring
  have h3:48*ε^2/1000*H≤ε*H:=by
   have:ε^2≤ε:=by rw[sq];exact pz nu.le pW
   have h4:0≤ε*H:=by positivity
   calc 48*ε^2/1000*H=(48/1000)*(ε^2*H):=by ring
   _≤(48/1000)*(ε*H):=by gcongr
   _≤ε*H:=by linarith
  linarith
 have F7:ε*H/(24*W)≥W*(sH+2):=by
  rw[ge_iff_le,Ă (by positivity)];calc W*(sH+2)*(24*W)=24*W^2*(sH+2):=by ring
  _≤ε*H:=fv
 refine⟨by linarith,by linarith,?_,?_,?_,?_,?_⟩
 ·have h1:1*(sH+2)≤W*(sH+2):=by gcongr;linarith
  have:(1:ℝ)<L:=by linarith
  exact_mod_cast(show(0:ℝ)<L by linarith)
 ·have qK:(0:ℝ)≤L:=Ğ L;have Fe:Ð*W≤3.15*W:=æ pu.le f9.le;calc(L:ℝ)*(2*Ð*W+1)≤L*(8*W):=by gcongr;linarith
  _≤(ε*H/(24*W))*(8*W):=by gcongr
  _=ε*H/3:=by field_simp;ring
 ·have cQ:(0:ℝ)<L:=by
   have h1:1*(sH+2)≤W*(sH+2):=by gcongr;linarith
   linarith
  have fO:Æ (2*W)≤2*W:=by
   have:2*W*1≤2*W*(2*W):=by gcongr;linarith
   calc Æ (2*W)≤Æ ((2*W)^2):=ÿ (by linarith[show(2*W)^2=2*W*(2*W)by ring])
   _=2*W:=Ű (by positivity)
  have Bc:6*W^2≤ε*L:=by
   have h1:144*W^3+24*W≤ε^2*H:=by
    have BY:=fs 2 (by norm_num);have:24*W≤24*x^8:=by linarith
    have:144*W^3≤144*x^8:=by linarith
    have:168*x^8≤168*(ε^2/1000*sH):=by linarith
    have hm:ε^2*sH≤ε^2*H:=É x1 (Ú ε);have:ε^2≤1:=by rw[sq];nlinarith only[nu,pW]
    have mu:ε^2*sH≥0:=by positivity
    linarith
   have h2:ε*(ε*H/(24*W)-1)*(24*W)=ε^2*H-24*ε*W:=by field_simp
   have h3:6*W^2*(24*W)≤ε*(ε*H/(24*W)-1)*(24*W):=by rw[h2];have:ε*W≤W:=pz f9.le pW;linarith[show 6*W^2*(24*W)=144*W^3 by ring]
   have h4:6*W^2≤ε*(ε*H/(24*W)-1):=le_of_mul_le_mul_right h3 (by positivity);have:=É zr.le nu.le;linarith
  calc((H/L:ℕ):ℝ)*W*Æ (2*W)≤(H/L)*W*(2*W):=by gcongr;exact cy
  _=H*(2*W^2)/L:=by ring
  _≤H*(ε*L/3)/L:=by gcongr;linarith
  _=ε*H/3:=by field_simp
 ·intro d nw AL;have rC:(0:ℝ)<d:=by exact_mod_cast nw
  have fb:((L/d:ℕ):ℝ)=⌊(L:ℝ)/d⌋₊:=by rw[fI]
  constructor
  ·rw[fb];have h1:(L:ℝ)/d-1<⌊(L:ℝ)/d⌋₊:=ϝ _;have h2:(L:ℝ)/W≤L/d:=by gcongr
   have h3:(ε*H/(24*W)-1)/W≤L/W:=by gcongr
   have h4:sH+2-1/W≤(ε*H/(24*W)-1)/W:=by
    rw[Ă f9];have:(sH+2-1/W)*W=W*(sH+2)-1:=by field_simp
    linarith
   have h5:1/W≤1:=by rw[Ō f9];linarith
   linarith
  ·have h1:((L/d:ℕ):ℝ)≤L:=by exact_mod_cast ο L d
   have h2:ε*H/(24*W)≤H:=by rw[Đ (by positivity)];have:ε*H≤1*H:=æ pW f'.le;have:1*H≤(24*W)*H:=æ (by linarith) f'.le;linarith[Ϛ (H:ℝ) (24*W)]
   linarith
 ·have hy:1≤À x:=by rw[←İ 1];exact Ø (ã 1) (by have:=ī;linarith)
  set y:=À x with BS;have rs:À W=3/2*y:=by rw[hW,kz dX]
  rw[rs];have E1:y^4≤ε^2/(5000*C)*s:=b3;have h1:(1+3/2*y)^2≤25/4*y^2:=by
   have mO:25/4*y^2-(1+3/2*y)^2=(4*y+1)*(y-1):=by ring
   have:=Ĉ (by linarith:0≤4*y+1) (by linarith:0≤y-1);linarith
  have mP:x^2=s^4:=by rw[←w0];ring
  have Ah:0<s:=by linarith
  calc 162*C*W*(1+3/2*y)^2*(4*(y^2/x^2))≤162*C*W*(25/4*y^2)*(4*(y^2/x^2)):=by gcongr
  _=4050*C*y^4/s:=by rw[y5,mP,←w0];field_simp;ring
  _≤4050*C*(ε^2/(5000*C)*s)/s:=by gcongr
  _≤ε^2:=by rw[show 4050*C*(ε^2/(5000*C)*s)/s=4050/5000*ε^2 by field_simp];have:=Ú ε;linarith
lemma jm(η Z:ℝ)(nt:0<η)(hZ:Á ((1/η)^50)≤Z):1/À Z^(1/50:ℝ)≤η:=by
 have hB:0<(1/η)^50:=by positivity
 have AR:0<Z:=ă (ã _) hZ;have d9:(1/η)^50≤À Z:=by rw[←İ ((1/η)^50)];exact Ø (ã _) hZ
 have h1:((1/η)^50)^(1/50:ℝ)≤À Z^(1/50:ℝ):=dE hB.le d9 (by norm_num);have h2:((1/η)^50)^(1/50:ℝ)=1/η:=by rw[show(1/50:ℝ)=((50:ℕ):ℝ)⁻¹by norm_num];exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
 rw[h2]at h1;have h3:0<À Z^(1/50:ℝ):=ă (by positivity) h1;rw[Đ h3];calc(1:ℝ)=η*(1/η):=by field_simp
 _≤η*À Z^(1/50:ℝ):=by gcongr
lemma fy(M:ℝ)(hM:0≤M):Á (-M)*M≤2*Á (-(M/2)):=by
 have h1:M/2+1≤Á (M/2):=ì _;have h2:Á (-M)=Á (-(M/2))*Á (-(M/2)):=by rw[←ą];ring_nf
 have h3:Á (-(M/2))*Á (M/2)=1:=by rw[←ą];simp
 have h4:0<Á (-(M/2)):=ã _;rw[h2];have:M≤2*Á (M/2):=by linarith
 calc Á (-(M/2))*Á (-(M/2))*M≤Á (-(M/2))*Á (-(M/2))*(2*Á (M/2)):=by gcongr
 _=2*Á (-(M/2))*(Á (-(M/2))*Á (M/2)):=by ring
 _=2*Á (-(M/2)):=by rw[h3,ł]
lemma ki(η:ℝ)(nt:0<η):1≤ max 1 (2*À (2/η))∧Á (-(max 1 (2*À (2/η))))*max 1 (2*À (2/η))≤η:=by
 refine⟨ö _ _,?_⟩;set M:=max 1 (2*À (2/η));have DQ:0≤M:=Ò aU (ö _ _);refine(fy M DQ).trans ?_;have h1:À (2/η)≤M/2:=by have:=ù 1 (2*À (2/η));linarith
 have h2:Á (-(M/2))≤Á (-À (2/η)):=ď.2 (by linarith);rw[Ε (À (2/η)),ĥ (by positivity)]at h2;have:2*(2/η)⁻¹=η:=by field_simp
 linarith
lemma iA(C bZ:ℝ)(hC:0<C)(mG:∀X h:ℝ,bZ≤X→10≤h→h≤Á (Æ (À X))→∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀M:ℝ,1≤M→(∀t:ℝ,|t|≤X→M≤∑p∈(Â 1 ⌊X⌋₊).filter ò,(1-(f p*Ã (-Ì*t*À (p:ℝ))).re)/(p:ℝ))→(1/X)*∫x in X..(2*X),‖(1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,f n‖^2≤C*(Á (-M)*M+À (À h)^2/À h^2+1/À X^(1/50:ℝ)))(ε:ℝ)(nu:0<ε):∃bx:ℕ,∀H:ℕ,bx≤H→∃(gK:ℝ)(bY:ℕ),1≤gK∧∀Y:ℕ,bY≤Y→∀g:ℕ→ℂ,g 1=1→(∀m n:ℕ,g (m*n)=g m*g n)→(∀n:ℕ,‖g n‖≤1)→(∀(ť:ℕ)(χ:õ ℂ ť)(Z:ℕ)(t:ℝ),1≤ť→(ť:ℝ)≤À H^(3/2:ℝ)→(Y:ℝ)≤2*À H^(3/2:ℝ)*Z→Z≤2*Y→|t|≤Z→ gK≤∑p∈(Â 1 Z).filter ò,(1-(g p*au (χ (p:γ ť))*Ã (-Ì*t*À (p:ℝ))).re)/(p:ℝ))→∀(α:ℝ)(a:ℤ)(q:ℕ),1≤q→(q:ℝ)≤À H^(3/2:ℝ)→|(q:ℝ)*α-a|≤À H^(3/2:ℝ)/H→∑n∈î Y (2*Y),‖∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))‖≤ε*H*Y:=by
 set mN:=min ε 1 with BM;have uv:0< mN:=lt_min nu lh;have uu:mN≤1:=pg _ _;have xG:mN≤ε:=qR _ _;obtain⟨bx,gW⟩:=k6 mN C uv uu hC;refine⟨bx,fun H hH=>?_⟩;obtain⟨A1,A2,A3,A4,A5,A6,A7⟩:=gW H hH;set W:=À H^(3/2:ℝ)with hW;set L:=⌊mN*H/(24*W)⌋₊with hL;have v':0<W:=by linarith
 have rs:0≤À W:=ľ A1;set η:=mN^2/(162*C*W*(1+À W)^2)with nt;have ut:0<η:=by positivity
 obtain⟨oZ,DO⟩:=ki η ut;set gK:=max 1 (2*À (2/η))with Ba;set T:=max (max (max bZ (H:ℝ)) (Á ((1/η)^50))) (Á (À H^2))with hT;have DG:(H:ℝ)≤T:=Ò (ù _ _) (Ò (ö _ _) (ö _ _));have o1:(0:ℝ)≤H:=Ğ H;refine⟨gK,⌈W*(T+1)+2*H+4*W+1⌉₊,oZ,?_⟩;intro Y hY g rA aX hb vX α a q w1 n2 sa;have FA:W*(T+1)+2*H+4*W+1≤Y:=Ŷ.1 hY;have FF:0≤W*(T+1):=Ĉ v'.le (by linarith);have x5:0<q:=w1;have qK:0<L:=A3;set K:=H/L with hK;set E:=C*(3*η)with hE;have m9:∀d∈q.divisors,1≤d∧(d:ℝ)≤W:=fun d hd=>⟨eg hd,Ò (by exact_mod_cast tN hd) n2⟩;have CL:∀k∈Ñ K,∀d∈q.divisors,∑n∈î Y (2*Y),∑b∈(Ñ (q/d)).filter (fun b=>û b (q/d)),‖∑m∈(Ioc ((n+k*L)/d) ((n+k*L+L)/d)).filter (fun m=>m%(q/d)=b),g m‖≤Y*((L/d:ℕ):ℝ)*Æ (18*W*C*η)+Y*Æ (2*W):=by
  intro k hk d hd;obtain⟨nw,AL⟩:=m9 d hd;have vJ:d∣q:=bf hd;have kN:0<q/d:=bg (ś x5 vJ) nw;have:gM (q/d):=⟨kN.ne'⟩;have nZ:((q/d:ℕ):ℝ)≤W:=Ò (by exact_mod_cast ο q d) n2;set Z:=Y/d with hZ;have rC:(0:ℝ)<d:=by exact_mod_cast nw
  have Dq:(Y:ℝ)/d-1≤Z:=by have h1:(Y:ℝ)/d-1<⌊(Y:ℝ)/d⌋₊:=ϝ _;rw[fI]at h1;linarith
  have FB:(Y:ℝ)/W≤(Y:ℝ)/d:=by gcongr
  have y_:T+1≤(Y:ℝ)/W:=by rw[Ă v'];linarith[Ϛ (T+1) W]
  have xj:T≤Z:=by linarith
  have tg:bZ≤Z:=Ò (Ò (ö _ _) (Ò (ö _ _) (ö _ _))) xj;have D8:(H:ℝ)≤Z:=Ò DG xj;have AG:Á ((1/η)^50)≤Z:=Ò (Ò (ù _ _) (ö _ _)) xj;have vG:Á (À H^2)≤Z:=Ò (ù _ _) xj;obtain⟨Br,Bq⟩:=A6 d nw AL;have tC:10≤L/d:=by have:(10:ℝ)≤((L/d:ℕ):ℝ):=Ò A2 Br;exact_mod_cast this
  have zU:(10:ℝ)≤H:=by have h1:=Ī (Ğ H:(0:ℝ)≤H);have h2:10*1≤Æ (H:ℝ)*Æ (H:ℝ):=ŷ A2 (by linarith) (by norm_num) (by linarith);linarith
  have qF:10≤Z:=by exact_mod_cast zU.trans D8
  have vv:((L/d:ℕ):ℝ)≤Á (Æ (À Z)):=Ò Bq (ed H Z (by linarith) vG);have Fn:k*L+L≤H:=by
   have w_:k+1≤K:=ĕ.1 hk;calc k*L+L=(k+1)*L:=by ring
   _≤K*L:=fF L w_
   _≤H:=Œ H L
  have Dt:H+4*d≤Y:=by
   have:(H:ℝ)+4*d≤Y:=by linarith
   exact_mod_cast this
  have ob:∀n∈î Y (2*Y),(n+k*L)/d∈î Z (2*(2*Z)):=by
   intro n hn;rw[Ţ]at hn⊢;constructor;·exact Χ (by omega)
   ·rw[bQ nw];have h1:Y<Y/d*d+d:=df nw;rw[←hZ]at h1;have e:2*(2*Z)*d=4*(Z*d):=by ring
    rw[e];omega
  have yE:d*Z≤Y:=de Y d;have hM:∀χ:õ ℂ (q/d),∀Z':ℕ,(Z'=Z∨Z'=2*Z)→∀t:ℝ,|t|≤Z'→ gK≤∑p∈(Â 1 Z').filter ò,(1-(g p*χ (p:γ (q/d))*Ã (-Ì*t*À (p:ℝ))).re)/(p:ℝ):=by
   intro χ Z' rO t ht;have oH:Z≤Z':=by rcases rO with rfl|rfl<;>omega
   have yY:Z'≤2*Y:=by have:Z≤Y:=ο Y d;rcases rO with rfl|rfl<;>omega
   have yZ:(Y:ℝ)≤2*W*Z':=by
    have oG:(Z:ℝ)≤Z':=by exact_mod_cast oH
    have h1:(d:ℝ)*((Y:ℝ)/d-1)=Y-d:=by field_simp
    have h2:(d:ℝ)*((Y:ℝ)/d-1)≤d*Z:=by gcongr
    have AR:(0:ℝ)≤Z:=Ğ Z;have h3:(d:ℝ)*Z≤W*Z:=by gcongr
    have h4:(H:ℝ)+4*d≤Y:=by exact_mod_cast Dt
    have h5:W*Z≤W*Z':=by gcongr
    linarith
   have:=vX (q/d) χ⁻¹ Z' t kN nZ yZ yY ht;refine this.trans (dR ?_);refine Ç rfl fun p _=>?_;rw[MulChar.star_apply',inv_inv]
  have Eb:∀Z':ℕ,(Z'=Z∨Z'=2*Z)→C*(Á (-gK)*gK+À (À ((L/d:ℕ):ℝ))^2/À ((L/d:ℕ):ℝ)^2+1/À Z'^(1/50:ℝ))≤E:=by
   intro Z' rO;have oH:Z≤Z':=by rcases rO with rfl|rfl<;>omega
   have e2:À (À ((L/d:ℕ):ℝ))^2/À ((L/d:ℕ):ℝ)^2≤η:=by
    refine(gx H _ A2 Br Bq).trans ?_;rw[nt,Ă (by positivity)];calc _=162*C*W*(1+À W)^2*(4*(À (À H)^2/À H^2)):=by ring
    _≤_:=A7
   have e3:1/À Z'^(1/50:ℝ)≤η:=by
    apply jm η _ ut;have:(Z:ℝ)≤Z':=by exact_mod_cast oH
    linarith
   have:Á (-gK)*gK+À (À ((L/d:ℕ):ℝ))^2/À ((L/d:ℕ):ℝ)^2+1/À Z'^(1/50:ℝ)≤3*η:=by linarith
   exact É this hC.le
  have Dk:=l6 C bZ mG g rA aX hb (q/d) d L (k*L) Y Z nw ob yE tg tC qF vv gK oZ E hM Eb;refine Dk.trans ?_;have rj:Æ (6*((q/d:ℕ):ℝ)*E)≤Æ (18*W*C*η):=by
   apply ÿ;have Ee:0≤C*η:=by positivity
   calc 6*((q/d:ℕ):ℝ)*E=18*(((q/d:ℕ):ℝ)*(C*η)):=by rw[hE];ring
   _≤18*(W*(C*η)):=by gcongr
   _=18*W*C*η:=by ring
  have w0:Æ (2*((q/d:ℕ):ℝ))≤Æ (2*W):=ÿ (by linarith);gcongr
 have f':(0:ℝ)<H:=by by_contra hc;push_neg at hc;have:Æ (H:ℝ)=0:=gp.2 hc;linarith
 set β:=|α-a/q|with wY;have BP:0≤β:=ύ _;have pt:(1:ℝ)≤q:=by exact_mod_cast w1
 have BO:((K*L:ℕ):ℝ)*β≤W:=by
  have e:α-a/q=((q:ℝ)*α-a)/q:=by field_simp
  have h1:β≤W/H:=by
   rw[wY,e,jH,ĸ (by linarith:(0:ℝ)<q)];calc|(q:ℝ)*α-a|/q≤|(q:ℝ)*α-a|:=qX (ύ _) pt
   _≤W/H:=sa
  have h2:((K*L:ℕ):ℝ)≤H:=by exact_mod_cast Œ H L
  calc((K*L:ℕ):ℝ)*β≤H*(W/H):=by gcongr
  _=W:=by field_simp
 set S1:=Æ (18*W*C*η)with tm;have hS1:S1*(1+À W)=mN/3:=by
  have:18*W*C*η=(mN/(3*(1+À W)))^2:=by rw[nt];field_simp;ring
  rw[tm,this,Ű (by positivity)];field_simp
 set tH:ℝ:=(K:ℝ)*L*(2*Ð*β*L)+L with wu;have jt:∀n∈î Y (2*Y),‖∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))‖≤(∑k∈Ñ K,∑d∈q.divisors,∑b∈(Ñ (q/d)).filter (fun b=>û b (q/d)),‖∑m∈(Ioc ((n+k*L)/d) ((n+k*L+L)/d)).filter (fun m=>m%(q/d)=b),g m‖)+tH:=by intro n _;have:=g7 g aX hb q x5 a α H L qK n;rw[←hK,←wY]at this;rw[wu];linarith
 have Ds:(0:ℝ)≤Y:=Ğ Y;have DJ:0≤S1:=ž _;have uZ:∀k∈Ñ K,∑d∈q.divisors,((Y:ℝ)*((L/d:ℕ):ℝ)*S1+Y*Æ (2*W))≤Y*S1*(L*(1+À W))+W*(Y*Æ (2*W)):=by
  intro k _;rw[ħ,Ą,ě];have h1:∑d∈q.divisors,(Y:ℝ)*((L/d:ℕ):ℝ)*S1=Y*S1*∑d∈q.divisors,((L/d:ℕ):ℝ):=by rw[Õ];refine Ç rfl fun d _=>by ring
  rw[h1];have h2:=eb q L x5;have h3:À q≤À W:=Ø (by linarith) n2;have h4:((q.divisors.card:ℕ):ℝ)≤W:=Ò (by exact_mod_cast Nat.card_divisors_le_self q) n2;have h5:(L:ℝ)*(1+À q)≤L*(1+À W):=by gcongr
  have h6:0≤(Y:ℝ)*Æ (2*W):=by positivity
  have h7:(Y:ℝ)*S1*∑d∈q.divisors,((L/d:ℕ):ℝ)≤Y*S1*(L*(1+À W)):=by gcongr;linarith
  have h8:((q.divisors.card:ℕ):ℝ)*((Y:ℝ)*Æ (2*W))≤W*(Y*Æ (2*W)):=by gcongr
  linarith
 calc∑n∈î Y (2*Y),‖∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))‖≤∑n∈î Y (2*Y),((∑k∈Ñ K,∑d∈q.divisors,∑b∈(Ñ (q/d)).filter (fun b=>û b (q/d)),‖∑m∈(Ioc ((n+k*L)/d) ((n+k*L+L)/d)).filter (fun m=>m%(q/d)=b),g m‖)+tH):=Í jt
 _=(∑k∈Ñ K,∑d∈q.divisors,∑n∈î Y (2*Y),∑b∈(Ñ (q/d)).filter (fun b=>û b (q/d)),‖∑m∈(Ioc ((n+k*L)/d) ((n+k*L+L)/d)).filter (fun m=>m%(q/d)=b),g m‖)+Y*tH:=by rw[ħ,Ą,ig,show 2*Y-Y=Y by omega,ě,Ē];congr 1;exact Ç rfl fun k _=>Ē
 _≤(∑k∈Ñ K,∑d∈q.divisors,((Y:ℝ)*((L/d:ℕ):ℝ)*S1+Y*Æ (2*W)))+Y*tH:=by gcongr with k hk d hd;exact CL k hk d hd
 _≤(∑k∈Ñ K,(Y*S1*(L*(1+À W))+W*(Y*Æ (2*W))))+Y*tH:=by gcongr with k hk;exact uZ k hk
 _=K*(Y*S1*(L*(1+À W))+W*(Y*Æ (2*W)))+Y*tH:=by rw[Ą,ak,ě]
 _≤ε*H*Y:=by
  have Be:((K*L:ℕ):ℝ)≤H:=by exact_mod_cast Œ H L
  have DX:(K:ℝ)*L≤H:=by exact_mod_cast Œ H L
  have e1:(K:ℝ)*(Y*S1*(L*(1+À W)))=Y*(K*L)*(S1*(1+À W)):=by ring
  have e2:(K:ℝ)*(W*(Y*Æ (2*W)))=Y*((K:ℝ)*W*Æ (2*W)):=by ring
  have e3:(Y:ℝ)*tH=Y*(2*Ð*(((K*L:ℕ):ℝ)*β)*L+L):=by rw[wu];push_cast;ring
  rw[lj,e1,e2,e3,hS1];have t1:(Y:ℝ)*(K*L)*(mN/3)≤Y*H*(mN/3):=by gcongr
  have t2:(Y:ℝ)*((K:ℝ)*W*Æ (2*W))≤Y*(mN*H/3):=by gcongr
  have t3:2*Ð*(((K*L:ℕ):ℝ)*β)*L+L≤L*(2*Ð*W+1):=by
   have:2*Ð*(((K*L:ℕ):ℝ)*β)*L≤2*Ð*W*L:=by gcongr
   linarith
  have t4:(Y:ℝ)*(2*Ð*(((K*L:ℕ):ℝ)*β)*L+L)≤Y*(mN*H/3):=by gcongr;linarith
  have t5:mN*H*Y≤ε*H*Y:=by gcongr
  nlinarith only[t1,t2,t4,t5]
open Filter Complex
def l_:Prop:=∃C:ℝ,0<C∧∃bZ:ℝ,∀X h:ℝ,bZ≤X→10≤h→h≤Á (Æ (À X))→∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀M:ℝ,1≤M→(∀t:ℝ,|t|≤X→M≤∑p∈(Â 1 ⌊X⌋₊).filter ò,(1-(f p*Ã (-Ì*t*À (p:ℝ))).re)/(p:ℝ))→(1/X)*∫x in X..(2*X),‖(1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,f n‖^2≤C*(Á (-M)*M+À (À h)^2/À h^2+1/À X^(1/50:ℝ))
def o':Prop:=∀ε:ℝ,0<ε→∃bx:ℕ,∀H:ℕ,bx≤H→∃bY:ℕ,∀Y:ℕ,bY≤Y→∀g:ℕ→ℂ,g 1=1→(∀m n:ℕ,g (m*n)=g m*g n)→(∀n:ℕ,‖g n‖≤1)→∀(α:ℝ)(a:ℤ)(q:ℕ),ii a q=1→À H^(3/2:ℝ)<q→(q:ℝ)≤H/À H^(3/2:ℝ)→|(q:ℝ)*α-a|≤À H^(3/2:ℝ)/H→∑n∈î Y (2*Y),‖∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))‖≤ε*H*Y
lemma g_(z:ℕ→fJ (0:ℂ) 1):(fun n:ℕ=>if n=0 then(0:ℂ)else n.factorization.prod fun p e=>(z p).1^e) 1=1:=by simp
lemma gw(z:ℕ→fJ (0:ℂ) 1)(a b:ℕ):(fun n:ℕ=>if n=0 then(0:ℂ)else n.factorization.prod fun p e=>(z p).1^e) (a*b)=(fun n:ℕ=>if n=0 then(0:ℂ)else n.factorization.prod fun p e=>(z p).1^e) a*(fun n:ℕ=>if n=0 then(0:ℂ)else n.factorization.prod fun p e=>(z p).1^e) b:=by
 dsimp only;by_cases ha:a=0;·simp[ha]
 by_cases hb:b=0;·simp[hb]
 have d_:a*b≠0:=mul_ne_zero ha hb;simp only[ha,hb,d_,↓reduceIte,Nat.factorization_mul ha hb];exact Finsupp.prod_add_index' (fun _=>pow_zero _) (fun _ _ _=>uc _ _ _)
lemma eN(z:ℕ→fJ (0:ℂ) 1)(n:ℕ):‖(fun n:ℕ=>if n=0 then(0:ℂ)else n.factorization.prod fun p e=>(z p).1^e) n‖≤1:=by
 dsimp only;by_cases hn:n=0;·simp[hn]
 ·rw[Α hn,Finsupp.prod,norm_prod];refine dR (Finset.prod_eq_one fun p _=>?_);rw[norm_pow,mem_sphere_zero_iff_norm.mp (z p).2,gZ]
lemma iW(F:ℕ→ℝ)(hF:∀n,0≤F n)(bY s X:ℕ)(c:ℝ)(hc:0≤c)(a_:∀Y:ℕ,bY≤Y→Y≤X→∑n∈î Y (2*Y),F n≤c)(hs:bY≤ s+1):∑n∈Icc (s+1) X,F n≤c*(ź 2 X+1):=by
 have mO:∀k:ℕ,∑n∈(î (s+1) ((s+1)*2^k)).filter (·≤X),F n≤c*k:=by
  intro k;induction k with
  |zero=>simp
  |succ k ih=>
   have Ν:î (s+1) ((s+1)*2^(k+1))=î (s+1) ((s+1)*2^k)∪î ((s+1)*2^k) (2*((s+1)*2^k)):=by
    rw[show 2*((s+1)*2^k)=(s+1)*2^(k+1)by ring];rw[Finset.Ico_union_Ico_eq_Ico];·exact ϫ _ (by positivity)
    ·exact aV _ (aG (by norm_num) (xw k))
   rw[Ν,fg,ϣ]
   ·have hb:∑n∈(î ((s+1)*2^k) (2*((s+1)*2^k))).filter (·≤X),F n≤c:=by
     by_cases hY:(s+1)*2^k≤X
     ·calc _≤∑n∈î ((s+1)*2^k) (2*((s+1)*2^k)),F n:=Ô (eI _ _) (fun i _ _=>hF i)
      _≤c:=a_ _ (Ò hs (ϫ _ (by positivity))) hY
     ·rw[Ϯ];·exact hc
      intro n hn;simp only[Å,Ţ]at hn;omega
    push_cast;linarith
   ·exact ij (Finset.Ico_disjoint_Ico_consecutive _ _ _)
 calc∑n∈Icc (s+1) X,F n≤∑n∈(î (s+1) ((s+1)*2^(ź 2 X+1))).filter (·≤X),F n:=by apply Ô _ (fun i _ _=>hF i);intro n hn;simp only[Ä]at hn;simp only[Å,Ţ];refine⟨⟨hn.1,?_⟩,hn.2⟩;have h1:X<2^(ź 2 X+1):=dS (by norm_num) X;have h2:2^(ź 2 X+1)≤(s+1)*2^(ź 2 X+1):=mg _ (by omega);omega
 _≤c*((ź 2 X+1:ℕ):ℝ):=mO _
 _=c*(ź 2 X+1):=by push_cast;ring
lemma dL(N:ℕ)(hN:2≤N):∑p∈(Ioc N (2*N)).filter ò,(1:ℝ)/p≤2*À 4/À N:=by
 set S:=(Ioc N (2*N)).filter ò with hS;have oX:(0:ℝ)<N:=by exact_mod_cast(by omega:0<N)
 have vb:0<À N:=Ė (by exact_mod_cast(by omega:1<N));have h1:∑p∈S,(1:ℝ)/p≤S.card*(1/N):=by rw[←ě,←Ą];apply Í;intro p hp;simp only[hS,Å,č]at hp;exact ņ oX (by exact_mod_cast hp.1.1.le)
 have h2:(S.card:ℝ)*À N≤∑p∈S,À p:=by rw[←ě,←Ą];apply Í;intro p hp;simp only[hS,Å,č]at hp;exact Ø oX (by exact_mod_cast hp.1.1.le)
 have h3:∑p∈S,À p≤dJ (2*N):=by
  unfold dJ;have CZ:⌊(2*(N:ℝ))⌋₊=2*N:=by rw[show(2*(N:ℝ))=((2*N:ℕ):ℝ)by push_cast;ring,dH]
  rw[CZ];apply Ô;·intro p hp;simp only[hS,Å,č]at hp⊢;exact⟨⟨by omega,hp.1.2⟩,hp.2⟩
  ·intro p _ _;exact Real.log_natCast_nonneg p
 have h4:dJ (2*N)≤À 4*(2*N):=ET (by positivity);have h5:(S.card:ℝ)*(1/N)≤2*À 4/À N:=by rw[an,ä oX vb];nlinarith
 linarith
lemma jz:∃C:ℝ,0<C∧∀Z X:ℕ,2≤Z→Z≤X→(X:ℝ)≤(Z:ℝ)^3→∑p∈(Ioc Z X).filter ò,(1:ℝ)/p≤C:=by
 refine⟨12*À 4/À 2,by positivity,?_⟩;intro Z X hZ yX oN;have oF:(0:ℝ)<Z:=by exact_mod_cast(by omega:0<Z)
 have rr:0<À Z:=Ė (by exact_mod_cast(by omega:1<Z));have mv:0<À 4:=Ė (by norm_num);have of:0<À 2:=Ė (by norm_num);have mO:∀k:ℕ,∑p∈(Ioc Z (Z*2^k)).filter ò,(1:ℝ)/p≤k*(2*À 4/À Z):=by
  intro k;induction k with
  |zero=>simp
  |succ k ih=>
   have Ν:Ioc Z (Z*2^(k+1))=Ioc Z (Z*2^k)∪Ioc (Z*2^k) (2*(Z*2^k)):=by
    rw[show 2*(Z*2^k)=Z*2^(k+1)by ring];rw[Finset.Ioc_union_Ioc_eq_Ioc];·exact ϫ _ (by positivity)
    ·exact aV _ (aG (by norm_num) (xw k))
   rw[Ν,fg,ϣ]
   ·have hb:=dL (Z*2^k) (Ò hZ (ϫ _ (by positivity)));have ex:2*À 4/À ((Z*2^k:ℕ):ℝ)≤2*À 4/À Z:=by apply Ü (by positivity) rr;apply Ø oF;exact_mod_cast ϫ _ (by positivity)
    push_cast;linarith
   ·exact ij (Finset.Ioc_disjoint_Ioc_of_le Ο)
 have ar:(Ioc Z X).filter ò⊆(Ioc Z (Z*2^(ź 2 X+1))).filter ò:=by intro p hp;simp only[Å,č]at hp⊢;refine⟨⟨hp.1.1,?_⟩,hp.2⟩;have h1:X<2^(ź 2 X+1):=dS (by norm_num) X;have h2:2^(ź 2 X+1)≤Z*2^(ź 2 X+1):=mg _ (by omega);omega
 have cm:(0:ℝ)<X:=by exact_mod_cast(by omega:0<X)
 have va:À X≤3*À Z:=by have:=Ø cm oN;rw[ϊ]at this;push_cast at this;linarith
 have yl:À 2≤À X:=Ø (by norm_num) (by exact_mod_cast(Ò hZ yX));have hk:((ź 2 X:ℕ):ℝ)*À 2≤À X:=by
  have h:=cE 2 (show X≠0 by omega);have h':((2:ℝ)^(ź 2 X))≤X:=by exact_mod_cast h
  have:=Ø (by positivity) h';rwa[ϊ]at this
 calc∑p∈(Ioc Z X).filter ò,(1:ℝ)/p≤∑p∈(Ioc Z (Z*2^(ź 2 X+1))).filter ò,(1:ℝ)/p:=Ô ar (fun _ _ _=>by positivity)
 _≤((ź 2 X+1:ℕ):ℝ)*(2*À 4/À Z):=mO _
 _≤12*À 4/À 2:=by push_cast;rw[ū,ä rr of];have sP:((ź 2 X:ℕ):ℝ)*À 2≤3*À Z:=Ò hk va;have xk:À 2≤À Z:=Ø (by norm_num) (by exact_mod_cast hZ);nlinarith
lemma jo(wi:l_)(ε:ℝ)(nu:0<ε):∃bx:ℕ,∀H:ℕ,bx≤H→∃(gK:ℝ)(bY:ℕ),1≤gK∧∀Y:ℕ,bY≤Y→∀g:ℕ→ℂ,g 1=1→(∀m n:ℕ,g (m*n)=g m*g n)→(∀n:ℕ,‖g n‖≤1)→(∀(ť:ℕ)(χ:õ ℂ ť)(Z:ℕ)(t:ℝ),1≤ť→(ť:ℝ)≤À H^(3/2:ℝ)→(Y:ℝ)≤2*À H^(3/2:ℝ)*Z→Z≤2*Y→|t|≤Z→ gK≤∑p∈(Â 1 Z).filter ò,(1-(g p*au (χ (p:γ ť))*Ã (-Ì*t*À (p:ℝ))).re)/(p:ℝ))→∀(α:ℝ)(a:ℤ)(q:ℕ),1≤q→(q:ℝ)≤À H^(3/2:ℝ)→|(q:ℝ)*α-a|≤À H^(3/2:ℝ)/H→∑n∈î Y (2*Y),‖∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))‖≤ε*H*Y:=by obtain⟨C,hC,bZ,mG⟩:=wi;exact iA C bZ hC mG ε nu
lemma fz(s:ý ℕ)(P:ℕ→ℕ→Prop)(ex:∀H a b,a≤b→P H a→P H b)(h:∀H∈s,∃a,P H a):∃a,∀H∈s,P H a:=by
 classical
  induction s using ff with
  |empty=>exact⟨0,by simp⟩
  |insert x s hx ih=>
   obtain⟨a,ha⟩:=ih (fun H hH=>h H (aQ hH));obtain⟨b,hb⟩:=h x (bh x s);refine⟨max a b,fun H hH=>?_⟩;rcases ı.mp hH with rfl|hH;·exact ex _ _ _ (ù _ _) hb
   ·exact ex _ _ _ (ö _ _) (ha H hH)
lemma dT(w:ℂ)(hw:‖w‖≤1)(p:ℕ):0≤(1-w.re)/(p:ℝ)∧(1-w.re)/(p:ℝ)≤2*(1/(p:ℝ)):=by
 have h1:w.re≤1:=(ml w).trans hw;have h2:-w.re≤1:=((neg_le_abs w.re).trans (Complex.abs_re_le_norm w)).trans hw;have hp:(0:ℝ)≤p:=Ğ p;constructor;·exact bz (by linarith) hp
 ·rw[an];exact Ċ (by linarith) hp
lemma gt(τ:ℕ→ℝ)(r_:∀p,0≤τ p)(r9:∀p,τ p≤2*(1/(p:ℝ)))(CT:ℝ)(Bp:0<CT)(oA:∀Z X:ℕ,2≤Z→Z≤X→(X:ℝ)≤(Z:ℝ)^3→∑p∈(Ioc Z X).filter ò,(1:ℝ)/p≤CT)(Z X:ℕ)(xk:2≤Z)(oN:(X:ℝ)≤(Z:ℝ)^3):∑p∈(Icc 1 X).filter ò,τ p-2*CT≤∑p∈(Icc 1 Z).filter ò,τ p:=by
 rcases cM X Z with DA|yX
 ·have:∑p∈(Icc 1 X).filter ò,τ p≤∑p∈(Icc 1 Z).filter ò,τ p:=by
   apply Ô;·intro p hp;simp only[Å,Ä]at hp⊢;exact⟨⟨hp.1.1,hp.1.2.trans DA⟩,hp.2⟩
   ·intro p _ _;exact r_ p
  linarith
 ·have Ν:(Icc 1 X).filter ò=(Icc 1 Z).filter ò∪(Ioc Z X).filter ò:=by
   ext p;simp only[Å,Ä,č,Ϥ];constructor
   ·rintro⟨⟨h1,h2⟩,h3⟩;by_cases Cr:p≤Z;·exact Or.inl ⟨⟨h1,Cr⟩,h3⟩
    ·exact Or.inr ⟨⟨by omega,h2⟩,h3⟩
   ·rintro(⟨⟨h1,h2⟩,h3⟩|⟨⟨h1,h2⟩,h3⟩);·exact⟨⟨h1,by omega⟩,h3⟩
    ·exact⟨⟨by omega,h2⟩,h3⟩
  have dv:e7 ((Icc 1 Z).filter ò) ((Ioc Z X).filter ò):=by rw[Η];intro p h1 h2;simp only[Å,Ä,č]at h1 h2;omega
  rw[Ν,ϣ dv];have:∑p∈(Ioc Z X).filter ò,τ p≤2*CT:=by
   calc∑p∈(Ioc Z X).filter ò,τ p≤∑p∈(Ioc Z X).filter ò,2*(1/(p:ℝ)):=Í fun p _=>r9 p
   _=2*∑p∈(Ioc Z X).filter ò,(1:ℝ)/p:=by rw[Õ]
   _≤2*CT:=by gcongr;exact oA Z X xk yX.le oN
  linarith
lemma main_R01:l_→ o'→tG:=by
 intro wi zm;obtain⟨CT,Bp,oA⟩:=jz;intro η nt;set ε:=η*À 2/2 with r';have of:0<À 2:=Ė (by norm_num);have nu:0<ε:=by positivity
 obtain⟨Hm,Bi⟩:=jo wi ε nu;obtain⟨Hn,D6⟩:=zm ε nu;have C2:∀ᶠH:ℝ in Ů,1≤À H∧À H^2≤1*Æ H∧1≤H:=(ō.eventually (Ĩ 1)).and ((Ļ 2 1 lh).and (Ĩ 1));obtain⟨Hd,D7⟩:=Ψ.1 (dA.eventually C2);set bx:=max (max Hm Hn) (max Hd 2)with gW;have qG:∀H:ℕ,bx≤H→1≤À H^(3/2:ℝ)∧À H^(3/2:ℝ)≤H:=by
  intro H hH;obtain⟨h1,h2,h3⟩:=D7 H (Ò (Ò (ö _ _) (ù _ _)) hH);have dX:0≤À H:=by linarith
  rw[br _ dX];have rj:1≤Æ (À H):=by rw[show(1:ℝ)=Æ 1 by simp];exact ÿ h1
  constructor;·exact ko h1 rj
  ·have hs:Æ (À H)≤À H:=by
    calc Æ (À H)=Æ (À H)*1:=(ł _).symm
    _≤Æ (À H)*Æ (À H):=by gcongr
    _=À H:=Ī dX
   have Cd:1≤Æ (H:ℝ):=by rw[show(1:ℝ)=Æ 1 by simp];exact ÿ h3
   have Ce:Æ (H:ℝ)≤H:=by
    calc Æ (H:ℝ)=Æ (H:ℝ)*1:=(ł _).symm
    _≤Æ (H:ℝ)*Æ (H:ℝ):=by gcongr
    _=H:=Ī (by linarith)
   calc À H*Æ (À H)≤À H*À H:=by gcongr
   _=À H^2:=by ring
   _≤1*Æ H:=h2
   _≤H:=by linarith
 refine⟨bx,Ò (ù _ _) (ù _ _),fun qN Bh=>?_⟩;choose! rY o6 DP using Bi;choose! l7 y0 using D6;set B:ℕ→ℝ:=fun H=>rY H+2*CT+(o6 H:ℝ)^2+(l7 H:ℝ)^2+64*(À H^(3/2:ℝ))^6+2 with hB;obtain⟨a,ha⟩:=fz (Icc bx qN) (fun H a=>B H≤(a:ℝ)) (fun H a b d_ h=>Ò h (by exact_mod_cast d_)) (fun H _=>⟨⌈B H⌉₊,Ŭ _⟩);refine⟨((max a 2:ℕ):ℝ),by exact_mod_cast(Ò (by norm_num) (ù a 2)),?_⟩;intro X hX H hH z g hyp α;set A:ℝ:=((max a 2:ℕ):ℝ)with hA;obtain⟨o1,-⟩:=Ä.1 hH;have zF:Hm≤H:=Ò (Ò (ö _ _) (ö _ _)) o1;have zE:Hn≤H:=Ò (Ò (ù _ _) (ö _ _)) o1;obtain⟨oQ,FG⟩:=qG H o1;set W:=À H^(3/2:ℝ)with hW;have wE:B H≤A:=Ò (ha H hH) (by rw[hA];exact_mod_cast ö a 2);have Eo:(2:ℝ)≤A:=by rw[hA];exact_mod_cast ù a 2
 obtain⟨oZ,yk⟩:=DP H zF;have yi:=y0 H zE;have rA:g 1=1:=g_ z;have xe:∀m n:ℕ,g (m*n)=g m*g n:=gw z;have pv:∀n:ℕ,‖g n‖≤1:=eN z;have FH:0≤W^6:=by positivity
 have Ef:rY H+2*CT≤A∧(o6 H:ℝ)^2≤A∧(l7 H:ℝ)^2≤A∧64*W^6≤A:=by have h1:=Ú (o6 H:ℝ);have h2:=Ú (l7 H:ℝ);simp only[hB]at wE;refine⟨by linarith,by linarith,by linarith,by linarith⟩
 obtain⟨F9,Eh,zN,Ei⟩:=Ef;have DC:W≤W^6:=by
  calc W=W^1:=(ub W).symm
  _≤W^6:=Ť oQ (by norm_num)
 have y1:A≤(X:ℝ):=hX;have v9:(2:ℝ)≤X:=Ò Eo y1;have f':(0:ℝ)<H:=by linarith
 set s:=ER X with hs;have E_:Æ (X:ℝ)<s+1:=Real.real_sqrt_lt_nat_sqrt_succ;have xX:8*W^3≤Æ (X:ℝ):=by rw[show 8*W^3=Æ ((8*W^3)^2)by rw[Ű (by positivity)]];apply ÿ;nlinarith only[Ei,y1]
 have oI:∀bY:ℕ,(bY:ℝ)^2≤A→bY≤ s:=by
  intro bY oJ;rw[hs,Nat.le_sqrt];have:((bY*bY:ℕ):ℝ)≤X:=by push_cast;nlinarith only[oJ,y1]
  exact_mod_cast this
 have a_:∀Y:ℕ,s+1≤Y→Y≤X→∑n∈î Y (2*Y),1/((H:ℝ)*(n:ℝ))*‖∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))‖≤ε:=by
  intro Y Dx Dv;have AT:(0:ℝ)<Y:=by exact_mod_cast(by omega:0<Y)
  have Fz:Æ (X:ℝ)<Y:=by
   have:((s+1:ℕ):ℝ)≤Y:=by exact_mod_cast Dx
   push_cast at this;linarith
  have dq:∑n∈î Y (2*Y),‖∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))‖≤ε*H*Y:=by
   set Q:=⌊(H:ℝ)/W⌋₊with hQ;have v':0<W:=by linarith
   have FT:1≤Q:=(Nat.one_le_floor_iff _).2 (by rw[Ă v'];linarith);obtain⟨j,k,vl,CM,Fo⟩:=Real.exists_int_int_abs_mul_sub_le α (n:=Q) (by omega);have FR:1/((Q:ℝ)+1)≤W/H:=by have h1:(H:ℝ)/W<Q+1:=Υ _;rw[cD v']at h1;rw[ä (by positivity) f'];linarith
   have qy:0< ii j k:=Int.gcd_pos_iff.2 (Or.inr vl.ne');set d:=ii j k with hd;set a':=j/(d:ℤ)with nb;set qi:=k/(d:ℤ)with Fc;have hj:j=a'*d:=(nC (Int.gcd_dvd_left j k)).symm;have hk:k=qi*d:=(nC (Int.gcd_dvd_right j k)).symm;have yF:(0:ℤ)<d:=by exact_mod_cast qy
   have uU:0<qi:=by by_contra hc;push_neg at hc;have:=mul_nonpos_of_nonpos_of_nonneg hc yF.le;linarith
   set q:=qi.toNat with Am;have uR:(q:ℤ)=qi:=Int.toNat_of_nonneg uU.le;have w1:1≤q:=by omega
   have ck:ii a' q=1:=by rw[uR];exact Int.gcd_ediv_gcd_ediv_gcd qy
   have pt:(q:ℝ)=(qi:ℝ):=by exact_mod_cast uR
   have AJ:(1:ℝ)≤(d:ℝ):=by exact_mod_cast qy
   have Fb:(q:ℝ)≤k:=by
    rw[pt,hk];push_cast;have:(0:ℝ)<qi:=by exact_mod_cast uU
    nlinarith only[this,AJ]
   have Cm:(q:ℝ)≤H/W:=by
    have h1:(k:ℝ)≤Q:=by exact_mod_cast CM
    have h2:(Q:ℝ)≤H/W:=ĵ (by positivity);linarith
   have eG:|(q:ℝ)*α-a'|≤W/H:=by
    have e:(k:ℝ)*α-j=d*((q:ℝ)*α-a'):=by rw[pt,hk,hj];push_cast;ring
    have h1:|(q:ℝ)*α-a'|≤|(k:ℝ)*α-j|:=by rw[e,Ÿ,ĸ (by linarith:(0:ℝ)<d)];nlinarith only[ύ ((q:ℝ)*α-a'),AJ]
    linarith
   rcases cM (q:ℝ) W with n2|n2
   ·refine yk Y (Ò (oI _ Eh) (by omega)) g rA xe pv ?_ α a' q w1 n2 eG;intro ť χ Z t sp nZ Du Dr ht;set τ:ℕ→ℝ:=fun p=>(1-(g p*au (χ (p:γ ť))*Ã (-Ì*t*À (p:ℝ))).re)/(p:ℝ)with BJ;have hw:∀p:ℕ,‖g p*au (χ (p:γ ť))*Ã (-Ì*t*À (p:ℝ))‖≤1:=by
     intro p;rw[í,í,ny,show-Ì*t*À (p:ℝ)=((-(t*À p):ℝ):ℂ)*Ì by push_cast;ring,ø,ł];calc
     ‖g p‖*‖χ (p:γ ť)‖≤1*1:=by
      gcongr;·exact pv p
      ·exact d3 χ _
     _=1:=Ř _
    have r_:∀p,0≤τ p:=fun p=>(dT _ (hw p) p).1;have r9:∀p,τ p≤2*(1/(p:ℝ)):=fun p=>(dT _ (hw p) p).2;have Dq:(Y:ℝ)≤2*W*Z:=Du;have oF:(0:ℝ)<Z:=by by_contra hc;push_neg at hc;have:2*W*(Z:ℝ)≤0:=mul_nonpos_of_nonneg_of_nonpos (by linarith) hc;linarith
    have rN:Æ (X:ℝ)<2*W*Z:=by linarith
    have xk:2≤Z:=by
     have h1:8*W^3<2*W*Z:=dQ xX rN;have h2:W≤W^3:=by
      calc W=W^1:=(ub W).symm
      _≤W^3:=Ť oQ (by norm_num)
     have h3:2*W*4≤2*W*Z:=by nlinarith only[h1,h2,oQ]
     have h4:(4:ℝ)≤Z:=cb h3 (by linarith);exact_mod_cast(show(2:ℝ)≤Z by linarith)
    have oN:(X:ℝ)≤(Z:ℝ)^3:=by
     have xZ:0≤Æ (X:ℝ):=ž _;have h1:Æ (X:ℝ)^3≤(2*W*Z)^3:=by exact Ö xZ rN.le 3
     have h2:(2*W*Z)^3=8*W^3*Z^3:=by ring
     have h3:(X:ℝ)*(8*W^3)≤Æ (X:ℝ)^3:=by
      have:Æ (X:ℝ)^3=(X:ℝ)*Æ X:=by rw[cL,aJ (by positivity)]
      rw[this];gcongr
     have h4:(X:ℝ)*(8*W^3)≤(8*W^3)*Z^3:=by linarith
     have h5:(0:ℝ)<8*W^3:=by positivity
     nlinarith only[h4,h5]
    have B7:=gt τ r_ r9 CT Bp oA Z X xk oN;have so:(ť:ℝ)≤A:=by linarith
    have xU:|t|≤A*X:=by
     have h1:(Z:ℝ)≤2*Y:=by exact_mod_cast Dr
     have h2:(Y:ℝ)≤X:=by exact_mod_cast Dv
     have h3:(2:ℝ)*X≤A*X:=by gcongr
     linarith
    have:=hyp ť χ t sp so xU;simp only[BJ]at B7;linarith
   ·exact yi Y (Ò (oI _ zN) (by omega)) g rA xe pv α a' q ck n2 Cm eG
  have hF:∀n∈î Y (2*Y),1/((H:ℝ)*(n:ℝ))*‖∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))‖≤1/((H:ℝ)*Y)*‖∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))‖:=by
   intro n hn;have w5:(Y:ℝ)≤n:=by exact_mod_cast(Ţ.1 hn).1
   gcongr
  refine(Í hF).trans ?_;rw[←Õ];calc 1/((H:ℝ)*Y)*_≤1/((H:ℝ)*Y)*(ε*H*Y):=by gcongr
  _=ε:=by field_simp
 have C7:=iW (fun n=>1/((H:ℝ)*(n:ℝ))*‖∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))‖) (fun n=>by positivity) (s+1) s X ε nu.le a_ Ο;refine C7.trans ?_;have bX:X≠0:=by intro h;rw[h]at v9;norm_num at v9
 have FV:(ź 2 X:ℝ)*À 2≤À X:=by
  have h1:((2^ź 2 X:ℕ):ℝ)≤X:=by exact_mod_cast cE 2 bX
  have h2:=Ø (by positivity) h1;push_cast at h2;rwa[ϊ]at h2
 have w8:À 2≤À X:=Ø (by norm_num) v9;rw[r'];have:((ź 2 X:ℝ)+1)*À 2≤2*À X:=by linarith
 calc η*À 2/2*((ź 2 X:ℝ)+1)=η/2*(((ź 2 X:ℝ)+1)*À 2):=by ring
 _≤η/2*(2*À X):=by gcongr
 _=η*À X:=by ring
end
end
section
open Finset
def pd:Prop:=∃C fC ϙ:ℝ,0<C∧∀X h ė ā:ℝ,ϙ≤X→3≤h→h≤Á (Æ (À X))→fC≤ė→À ā^(480:ℕ)≤ė→ė≤ā→ā≤h→ā≤Á (Æ (À X))→let S:iq ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))≤Á (Æ (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then ė else Á ((j:ℝ)^(4*j)*À ā^(j-1)*À ė))≤p∧(p:ℝ)≤(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))};∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀M:ℝ,1≤M→(∀t:ℝ,|t|≤X→M≤∑p∈(Â 1 ⌊X⌋₊).filter ò,(1-(f p*Ã (-Ì*t*À (p:ℝ))).re)/(p:ℝ))→(1/X)*∫x in X..(2*X),‖(1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,S.indicator f n‖^2≤C*(Á (-M)*M+À h^(1/3:ℝ)/ė^(1/12:ℝ)+1/À X^(1/50:ℝ))
def o_:Prop:=∃C fC ϙ:ℝ,0<C∧∀X h ė ā:ℝ,ϙ≤X→3≤h→h≤Á (Æ (À X))→fC≤ė→À ā^(480:ℕ)≤ė→ė≤ā→ā≤h→ā≤Á (Æ (À X))→let S:iq ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))≤Á (Æ (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then ė else Á ((j:ℝ)^(4*j)*À ā^(j-1)*À ė))≤p∧(p:ℝ)≤(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))};(1/X)*∫x in X..(2*X),|(1/h)*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,S.indicator (fun _=>(1:ℝ)) n-(1/X)*∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=>(1:ℝ)) n|^2≤C*(À h^(1/3:ℝ)/ė^(1/12:ℝ)+1/À X^(1/50:ℝ))
def o8:Prop:=∃C ϙ:ℝ,0<C∧∀X bZ ė ā:ℝ,ϙ≤X→Æ X≤bZ→bZ≤X→10<ė→ė<ā→ā≤Á (Æ (À bZ))→let S:iq ℕ:={n|∀j:ℕ,1≤j→(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))≤Á (Æ (À bZ))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then ė else Á ((j:ℝ)^(4*j)*À ā^(j-1)*À ė))≤p∧(p:ℝ)≤(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))};∑n∈Â 1 ⌊X⌋₊,Sᶜ.indicator (fun _=>(1:ℝ)) n≤C*(À ė/À ā)*X
lemma jk{E:Type*}[MeasurableSpace E](F:ℕ→ℕ→E)(h:ℝ):ó (fun x:ℝ=>F ⌈x⌉₊ ⌊x+h⌋₊):=by have h1:ó (fun x:ℝ=>(⌈x⌉₊,⌊x+h⌋₊)):=ϧ.prodMk (Τ.comp (þ.add_const h));exact(υ (fun p:ℕ×ℕ=>F p.1 p.2)).comp h1
lemma cP(F:ℕ→ℕ→ℝ)(h B X:ℝ)(hX:X≤2*X)(hF:∀x∈h_ X (2*X),|F ⌈x⌉₊ ⌊x+h⌋₊|≤B):ç (fun x:ℝ=>F ⌈x⌉₊ ⌊x+h⌋₊) Ë X (2*X):=by rw[å hX];have:ü (Ë.restrict (h_ X (2*X))):=⟨by simp⟩;refine ķ (jk F h).aestronglyMeasurable B ?_;exact(Ā ĉ).2 (È fun x hx=>by rw[ģ];exact hF x hx)
lemma bW(u v w:ℝ→ℝ)(X a b c:ℝ)(hX:X≤2*X)(hu:ç u Ë X (2*X))(hv:ç v Ë X (2*X))(hw:ç w Ë X (2*X))(js:∀x∈me X (2*X),u x≤a*v x+b*w x+c):∫x in X..(2*X),u x≤a*(∫x in X..(2*X),v x)+b*(∫x in X..(2*X),w x)+c*X:=by have h1:∫x in X..(2*X),u x≤∫x in X..(2*X),(a*v x+b*w x+c):=ċ hX hu (((hv.const_mul a).add (hw.const_mul b)).add ĭ) js;refine h1.trans (dR ?_);rw[Ģ ((hv.const_mul a).add (hw.const_mul b)) ĭ,Ģ (hv.const_mul a) (hw.const_mul b),ê,ê,Ħ,Ĺ];ring
lemma eM(S:iq ℕ)(f:ℕ→ℂ)(hf:∀n,‖f n‖≤1)(I:ý ℕ)(h D:ℝ)(hh:0<h):‖(1/(h:ℂ))*∑n∈I,f n‖^2≤2*‖(1/(h:ℂ))*∑n∈I,S.indicator f n‖^2+6*(((I.card:ℝ)/h-1)^2+(1-D)^2+|(1/h)*∑n∈I,S.indicator (fun _=>(1:ℝ)) n-D|^2):=by
 have e':‖(1/(h:ℂ))‖=1/h:=by rw[dP,jI,Û,ģ,ĸ hh]
 set cS:=∑n∈I,S.indicator (fun _=>(1:ℝ)) n with Df;have Ν:∑n∈I,f n=∑n∈I,S.indicator f n+∑n∈I,Sᶜ.indicator f n:=by rw[←ħ];exact Ç rfl fun n _=>(z3 (Set.indicator_self_add_compl S f) n).symm
 have rG:‖∑n∈I,Sᶜ.indicator f n‖≤I.card-cS:=by
  have e:(I.card:ℝ)-cS=∑n∈I,Sᶜ.indicator (fun _=>(1:ℝ)) n:=by rw[Df,dI,ic,bC,←ĝ];refine Ç rfl fun n _=>?_;by_cases hn:n∈S<;>simp[Ķ,hn]
  rw[e];refine(Ĭ _ _).trans (Í fun n _=>?_);by_cases hn:n∈S;·simp[Ķ,hn]
  ·simp only[Ķ,pB,hn,not_false_eq_true,if_true];exact hf n
 set AS:=(1/(h:ℂ))*∑n∈I,S.indicator f n;set B:=(1/h)*((I.card:ℝ)-cS)with hB;have tw:0≤B:=by rw[hB];exact Ĉ (by positivity) (Ò (Þ _) rG)
 have hA:‖(1/(h:ℂ))*∑n∈I,f n‖≤‖AS‖+B:=by rw[Ν,lj];refine(al _ _).trans (add_le_add_right ?_ _);rw[í,e',hB];exact É rG (by positivity)
 have Eg:B=((I.card:ℝ)/h-1)+(1-D)+(D-(1/h)*cS):=by rw[hB];ring
 have Ej:B^2≤3*(((I.card:ℝ)/h-1)^2+(1-D)^2+|(1/h)*cS-D|^2):=by rw[Eg,Ϫ];nlinarith[Ú (((I.card:ℝ)/h-1)-(1-D)),Ú ((1-D)-(D-(1/h)*cS)),Ú (((I.card:ℝ)/h-1)-(D-(1/h)*cS))]
 have h1:‖(1/(h:ℂ))*∑n∈I,f n‖^2≤(‖AS‖+B)^2:=Ö (Þ _) hA 2;nlinarith[Ú (‖AS‖-B)]
lemma ϲ(x h:ℝ)(hx:0≤x)(hh:1≤h):|(((Â ⌈x⌉₊ ⌊x+h⌋₊).card:ℕ):ℝ)/h-1|≤1/h:=by
 have du:0<h:=by linarith
 have tW:(x:ℝ)≤⌈x⌉₊:=Ŭ x;have oB:(⌈x⌉₊:ℝ)<x+1:=Ϩ hx;have ou:(⌊x+h⌋₊:ℝ)≤x+h:=ĵ (by linarith);have yA:x+h-1<(⌊x+h⌋₊:ℝ):=ϝ _;have eF:⌈x⌉₊≤⌊x+h⌋₊+1:=by
  have:(⌈x⌉₊:ℝ)<⌊x+h⌋₊+1+1:=by linarith
  have h2:⌈x⌉₊<⌊x+h⌋₊+1+1:=by exact_mod_cast this
  have h3:(⌈x⌉₊:ℝ)≤⌊x+h⌋₊+1:=by linarith
  exact_mod_cast h3
 rw[aO];have fb:(((⌊x+h⌋₊+1-⌈x⌉₊:ℕ)):ℝ)=⌊x+h⌋₊+1-⌈x⌉₊:=by rw[Ϗ eF];push_cast;ring
 rw[fb,ϛ];constructor
 ·rw[show-(1/h)=(h-1)/h-1 by field_simp;ring];have:h-1≤(⌊x+h⌋₊:ℝ)+1-⌈x⌉₊:=by linarith
  have:=Ċ this du.le;linarith
 ·rw[show 1/h=(h+1)/h-1 by field_simp;ring];have:(⌊x+h⌋₊:ℝ)+1-⌈x⌉₊≤h+1:=by linarith
  have:=Ċ this du.le;linarith
lemma gc(c:ℕ→Prop)(X B:ℝ)(hX:1≤X)(yN:∑n∈Â 1 ⌊2*X⌋₊,({n|c n}ᶜ:iq ℕ).indicator (fun _=>(1:ℝ)) n≤B):|1-(1/X)*∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,({n|X≤n∧(n:ℝ)≤2*X∧c n}:iq ℕ).indicator (fun _=>(1:ℝ)) n|≤1/X+B/X:=by
 have bX:0<X:=by linarith
 set I:=Â ⌈X⌉₊ ⌊2*X⌋₊with hI;have ϐ:=ϲ X X (by linarith) hX;rw[show X+X=2*X by ring]at ϐ;rw[←hI]at ϐ;have hc:(I.card:ℝ)/X-1≥-(1/X)∧(I.card:ℝ)/X-1≤1/X:=by rw[ϛ]at ϐ;exact⟨ϐ.1,ϐ.2⟩
 have Ν:∑n∈I,({n|X≤n∧(n:ℝ)≤2*X∧c n}:iq ℕ).indicator (fun _=>(1:ℝ)) n=I.card-∑n∈I,({n|c n}ᶜ:iq ℕ).indicator (fun _=>(1:ℝ)) n:=by rw[dI,ic,bC,←ĝ];refine Ç rfl fun n hn=>?_;rw[hI,Ä]at hn;have h1:X≤(n:ℝ):=Ò (Ŭ X) (by exact_mod_cast hn.1);have h2:(n:ℝ)≤2*X:=Ò (by exact_mod_cast hn.2) (ĵ (by linarith));by_cases vW:c n<;>simp[Ķ,vW,h1,h2]
 have ar:∑n∈I,({n|c n}ᶜ:iq ℕ).indicator (fun _=>(1:ℝ)) n≤B:=by
  refine Ò (Ô ?_ ?_) yN;·intro n hn;rw[hI,Ä]at hn;rw[Ä];refine⟨?_,hn.2⟩;have:1≤⌈X⌉₊:=gl.2 (by linarith);omega
  ·intro n _ _;by_cases vW:c n<;>simp[Ķ,vW]
 have gB:0≤∑n∈I,({n|c n}ᶜ:iq ℕ).indicator (fun _=>(1:ℝ)) n:=ï fun n _=>by by_cases vW:c n<;>simp[Ķ,vW]
 rw[Ν,ϛ];have e:(1/X)*((I.card:ℝ)-∑n∈I,({n|c n}ᶜ:iq ℕ).indicator (fun _=>(1:ℝ)) n)=(I.card:ℝ)/X-(∑n∈I,({n|c n}ᶜ:iq ℕ).indicator (fun _=>(1:ℝ)) n)/X:=by field_simp
 rw[e];have h3:(∑n∈I,({n|c n}ᶜ:iq ℕ).indicator (fun _=>(1:ℝ)) n)/X≤B/X:=Ċ ar bX.le;have h4:0≤(∑n∈I,({n|c n}ᶜ:iq ℕ).indicator (fun _=>(1:ℝ)) n)/X:=by positivity
 constructor<;>linarith[hc.1,hc.2]
lemma k0(fC:ℝ):∃fX:ℝ,10≤fX∧∀h:ℝ,fX≤h→fC≤À h^(480:ℕ)∧11≤À h^(480:ℕ)∧À h^(480:ℕ)<h∧À h^(1/3:ℝ)/(À h^(480:ℕ))^(1/12:ℝ)≤À (À h)^2/À h^2∧1/h^2≤À (À h)^2/À h^2∧1≤À (À h):=by
 have e1:∀ᶠh:ℝ in Ů,max (max fC 11) (Á 1)≤À h:=ō.eventually (Ĩ _);have e2:=Ļ 480 1 lh;have e3:=Ĩ (2:ℝ);obtain⟨Μ,kR⟩:=Ψ.1 (e1.and (e2.and e3));refine⟨max Μ 10,ù _ _,fun h hh=>?_⟩;obtain⟨a1,a2,a3⟩:=kR h (Ò (ö _ _) hh);set y:=À h with hy;have z9:Á 1≤y:=Ò (ù _ _) a1;have z8:max fC 11≤y:=Ò (ö _ _) a1;have Fr:(1:ℝ)<Á 1:=by have:=ì (1:ℝ);linarith
 have sb:1≤y:=by linarith
 have CC:1≤À y:=by rw[←İ 1];exact Ø (ã 1) z9
 have fs:y≤y^(480:ℕ):=by
  calc y=y^1:=(ub y).symm
  _≤y^480:=Ť sb (by norm_num)
 have du:0<h:=by linarith
 have fO:Æ h<h:=by
  have:1<Æ h:=by rw[show(1:ℝ)=Æ 1 by simp];exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  nlinarith[Ī du.le]
 have E0:y≤h:=by have:=Ù du;linarith
 refine⟨Ò (Ò (ö _ _) z8) fs,Ò (Ò (ù _ _) z8) fs,by linarith,?_,?_,CC⟩
 ·have e:(y^(480:ℕ))^(1/12:ℝ)=y^(40:ℕ):=by rw[←Ų,←ai (by linarith),←Ų];norm_num
  rw[e];have Gc:y^(1/3:ℝ)≤y:=by
   calc y^(1/3:ℝ)≤y^(1:ℝ):=ę sb (by norm_num)
   _=y:=ah y
  have xM:y^(3:ℕ)≤y^(40:ℕ):=Ť sb (by norm_num);have pZ:0<y:=by linarith
  rw[ä (by positivity) (by positivity)];calc y^(1/3:ℝ)*y^2≤y*y^2:=by gcongr
  _=y^(3:ℕ):=by ring
  _≤y^(40:ℕ):=xM
  _=1*y^(40:ℕ):=(Ř _).symm
  _≤À y^2*y^(40:ℕ):=by gcongr;nlinarith
 ·have pZ:0<y:=by linarith
  rw[ä (by positivity) (by positivity)];calc 1*y^2≤À y^2*y^2:=by gcongr;nlinarith
  _≤À y^2*h^2:=by gcongr
lemma ϱ(F:ℕ→ℂ)(hF:∀n,‖F n‖≤1)(x h:ℝ)(hx:0≤x)(hh:1≤h):‖(1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,F n‖≤2:=by
 have du:0<h:=by linarith
 have hc:=ϲ x h hx hh;rw[ϛ]at hc;have ϐ:(((Â ⌈x⌉₊ ⌊x+h⌋₊).card:ℕ):ℝ)≤h+1:=by have:=hc.2;rw[qV du.ne',aI du]at this;linarith
 rw[í,dP,jI,Û,ģ,ĸ du];have hs:‖∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,F n‖≤h+1:=by
  refine(Ĭ _ _).trans ?_;calc∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,‖F n‖≤∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,(1:ℝ):=Í fun n _=>hF n
  _=_:=by rw[Ą,ě,ł]
  _≤h+1:=ϐ
 calc 1/h*‖∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,F n‖≤1/h*(h+1):=by gcongr
 _=1+1/h:=by field_simp
 _≤2:=by
  have:1/h≤1:=by rw[Ō du];exact hh
  linarith
lemma gv(f:ℕ→ℂ)(hf:∀n,‖f n‖≤1)(X h:ℝ)(hX:1≤X)(hh:1≤h):(1/X)*∫x in X..(2*X),‖(1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,f n‖^2≤4:=by
 have bX:0<X:=by linarith
 have hint:=cP (fun a b=>‖(1/(h:ℂ))*∑n∈Â a b,f n‖^2) h 4 X (by linarith) (fun x hx=>by have:=ϱ f hf x h (by linarith[hx.1]) hh;rw[é (by positivity)];nlinarith[Þ ((1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,f n)]);have h1:∫x in X..(2*X),‖(1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,f n‖^2≤∫x in X..(2*X),(4:ℝ):=by refine ċ (by linarith) hint ĭ ?_;intro x hx;have:=ϱ f hf x h (by linarith[hx.1]) hh;nlinarith[Þ ((1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,f n)]
 rw[Ħ,Ĺ]at h1;calc(1/X)*_≤(1/X)*((2*X-X)*4):=by gcongr
 _=4:=by field_simp;ring
lemma o5(c:ℕ→Prop)(f:ℕ→ℂ)(h9:∀n,‖f n‖≤1)(X h:ℝ)(hX:1≤X)(hh:1≤h)(zY xt B:ℝ)(nv:(1/X)*∫x in X..(2*X),‖(1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,({n|X≤n∧(n:ℝ)≤2*X∧c n}:iq ℕ).indicator f n‖^2≤zY)(sP:(1/X)*∫x in X..(2*X),|(1/h)*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,({n|X≤n∧(n:ℝ)≤2*X∧c n}:iq ℕ).indicator (fun _=>(1:ℝ)) n-(1/X)*∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,({n|X≤n∧(n:ℝ)≤2*X∧c n}:iq ℕ).indicator (fun _=>(1:ℝ)) n|^2≤xt)(AA:∑n∈Â 1 ⌊2*X⌋₊,({n|c n}ᶜ:iq ℕ).indicator (fun _=>(1:ℝ)) n≤B):(1/X)*∫x in X..(2*X),‖(1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,f n‖^2≤2*zY+6*xt+6*(1/h^2+(1/X+B/X)^2):=by
 have bX:0<X:=by linarith
 have du:0<h:=by linarith
 set S:iq ℕ:={n|X≤n∧(n:ℝ)≤2*X∧c n}with hS;set D:=(1/X)*∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=>(1:ℝ)) n with hD;have rV:=gc c X B hX AA;rw[←hS,←hD]at rV;have tw:0≤B:=Ò (ï fun n _=>Ρ (fun _ _=>aU) n) AA;have vo:∀n,‖S.indicator f n‖≤1:=by intro n;by_cases hn:n∈S<;>simp[Ķ,hn,h9 n]
 have vV:∀x:ℝ,0≤x→0≤(1/h)*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,S.indicator (fun _=>(1:ℝ)) n∧(1/h)*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,S.indicator (fun _=>(1:ℝ)) n≤2:=by intro x hx;have hw:=ϱ (fun n=>((S.indicator (fun _=>(1:ℝ)) n:ℝ):ℂ)) (fun n=>by by_cases hn:n∈S<;>simp[Ķ,hn]) x h hx hh;have gB:0≤∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,S.indicator (fun _=>(1:ℝ)) n:=ï fun n _=>Ρ (fun _ _=>aU) n;refine⟨by positivity,?_⟩;rw[←fK,←fM,←Complex.ofReal_div,←ϭ,Û,ģ,é (by positivity)]at hw;exact hw
 have Bn:0≤D∧D≤2:=by
  have:=vV X bX.le;have yK:=ϲ X X bX.le hX;rw[show X+X=2*X by ring]at yK;have gB:0≤∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=>(1:ℝ)) n:=ï fun n _=>Ρ (fun _ _=>aU) n;have eF:∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=>(1:ℝ)) n≤((Â ⌈X⌉₊ ⌊2*X⌋₊).card:ℝ):=by rw[dI,ic,bC];exact Í fun n _=>by by_cases hn:n∈S<;>simp[Ķ,hn]
  rw[ϛ]at yK;have oB:((Â ⌈X⌉₊ ⌊2*X⌋₊).card:ℝ)≤2*X:=by have:=yK.2;rw[qV bX.ne',aI bX]at this;linarith
  refine⟨by rw[hD];positivity,?_⟩;rw[hD];calc(1/X)*_≤(1/X)*(2*X):=by gcongr;linarith
  _=2:=by field_simp
 have hu:=cP (fun a b=>‖(1/(h:ℂ))*∑n∈Â a b,f n‖^2) h 4 X (by linarith) (fun x hx=>by have:=ϱ f h9 x h (by linarith[hx.1]) hh;rw[é (by positivity)];nlinarith[Þ ((1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,f n)]);have hv:=cP (fun a b=>‖(1/(h:ℂ))*∑n∈Â a b,S.indicator f n‖^2) h 4 X (by linarith) (fun x hx=>by have:=ϱ (S.indicator f) vo x h (by linarith[hx.1]) hh;rw[é (by positivity)];nlinarith[Þ ((1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,S.indicator f n)]);have hw:=cP (fun a b=>|(1/h)*∑n∈Â a b,S.indicator (fun _=>(1:ℝ)) n-D|^2) h 4 X (by linarith) (fun x hx=>by obtain⟨c1,c2⟩:=vV x (by linarith[hx.1]);rw[é (by positivity),Ϫ];nlinarith[Bn.1,Bn.2]);have js:∀x∈me X (2*X),‖(1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,f n‖^2≤2*‖(1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,S.indicator f n‖^2+6*|(1/h)*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,S.indicator (fun _=>(1:ℝ)) n-D|^2+6*(1/h^2+(1/X+B/X)^2):=by
  intro x hx;have h1:=eM S f h9 (Â ⌈x⌉₊ ⌊x+h⌋₊) h D du;have h2:=ϲ x h (by linarith[hx.1]) hh;have h3:(((Â ⌈x⌉₊ ⌊x+h⌋₊).card:ℝ)/h-1)^2≤1/h^2:=by rw[←Ϫ,aH,←inv_pow,←aH];exact Ö (ύ _) h2 2
  have h4:(1-D)^2≤(1/X+B/X)^2:=by rw[←Ϫ];exact Ö (ύ _) rV 2
  linarith
 have hint:=bW _ _ _ X 2 6 (6*(1/h^2+(1/X+B/X)^2)) (by linarith) hu hv hw js;have CN:(1/X)*∫x in X..(2*X),|(1/h)*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,S.indicator (fun _=>(1:ℝ)) n-D|^2≤xt:=sP;calc(1/X)*∫x in X..(2*X),‖(1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,f n‖^2≤(1/X)*(2*(∫x in X..(2*X),‖(1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,S.indicator f n‖^2)+6*(∫x in X..(2*X),|(1/h)*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,S.indicator (fun _=>(1:ℝ)) n-D|^2)+6*(1/h^2+(1/X+B/X)^2)*X):=by gcongr
 _=2*((1/X)*∫x in X..(2*X),‖(1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,S.indicator f n‖^2)+6*((1/X)*∫x in X..(2*X),|(1/h)*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,S.indicator (fun _=>(1:ℝ)) n-D|^2)+6*(1/h^2+(1/X+B/X)^2):=by field_simp
 _≤2*zY+6*xt+6*(1/h^2+(1/X+B/X)^2):=by have:=nv;linarith
lemma jx(Ϡ ů aT C EM u Lx r X ρ eP:ℝ)(cR:0≤Ϡ)(ey:0≤ů)(ww:0≤EM)(hu:0≤u)(zp:0≤Lx)(hr:r≤u)(hh:eP≤u)(AV:1/X^2≤Lx)(wX:ρ^2=480^2*u)(hC:2*Ϡ+6*ů+18+48*480^2*aT^2≤C):2*(Ϡ*(EM+r+Lx))+6*(ů*(r+Lx))+6*(eP+(1/X+2*aT*ρ)^2)≤C*(EM+u+Lx):=by
 have h1:(1/X+2*aT*ρ)^2≤2*Lx+8*480^2*aT^2*u:=by
  have:(1/X+2*aT*ρ)^2≤2*(1/X)^2+2*(2*aT*ρ)^2:=by nlinarith[Ú (1/X-2*aT*ρ)]
  have e:(2*aT*ρ)^2=4*aT^2*ρ^2:=by ring
  rw[e,wX,dC,gZ]at this;linarith
 have h2:Ϡ*r≤Ϡ*u:=É hr cR;have h3:ů*r≤ů*u:=É hr ey;have F8:0≤aT^2*u:=by positivity
 have h4:(2*Ϡ+6*ů+18+48*480^2*aT^2)*(EM+u+Lx)≤C*(EM+u+Lx):=æ hC (by positivity);nlinarith[Ĉ cR ww,Ĉ ey ww,Ĉ ey zp,Ĉ cR zp,Ĉ cR hu,Ĉ (Ú aT) ww,Ĉ (Ú aT) zp]
lemma kj(X:ℝ)(hX:2≤X):1/X^2≤1/À X^(1/50:ℝ):=by
 have bX:0<X:=by linarith
 have hl:0<À X:=Ė (by linarith);have CJ:À X≤X:=by have:=Ù bX;linarith
 have h1:À X^(1/50:ℝ)≤X^2:=by
  rcases mb (À X) 1 with h|h
  ·calc À X^(1/50:ℝ)≤1:=Real.rpow_le_one hl.le h (by norm_num)
   _≤X^2:=by nlinarith
  ·calc À X^(1/50:ℝ)≤À X^(1:ℝ):=ę h (by norm_num)
   _=À X:=ah _
   _≤X:=CJ
   _≤X^2:=by nlinarith
 exact ņ (by positivity) h1
lemma main_R02:pd→ o_→ o8→l_:=by
 rintro⟨Ϡ,qM,cV,cR,DZ⟩⟨ů,bF,bb,ey,zv⟩⟨aT,gg,wC,DY⟩;obtain⟨fX,xd,vt⟩:=k0 (max qM bF);have w8:0<À 2:=Ė (by norm_num);set C:ℝ:=4*À fX^2/À 2^2+(2*Ϡ+6*ů+18+48*480^2*aT^2)with rW;have wD:0<C:=by positivity
 refine⟨C,wD,max (max cV bb) (max gg 3),fun X h hX tC lf f ou sX h9 M oZ oY=>?_⟩;have oN:3≤X:=Ò (Ò (ù _ _) (ù _ _)) hX;have v9:2≤X:=by linarith
 have oO:cV≤X:=Ò (Ò (ö _ _) (ö _ _)) hX;have lU:bb≤X:=Ò (Ò (ù _ _) (ö _ _)) hX;have v_:gg≤X:=Ò (Ò (ö _ _) (ù _ _)) hX;have FW:0<À X:=Ė (by linarith);have ww:0≤Á (-M)*M:=by positivity
 have zo:0≤1/À X^(1/50:ℝ):=by positivity
 have tV:Á 2≤10:=by
  have:=ī;have h2:Á 2=Á 1*Á 1:=by rw[←ą];norm_num
  nlinarith[ã 1]
 have yo:2≤À h:=by rw[←İ 2];exact Ø (ã 2) (by linarith)
 have mQ:0≤À (À h)^2/À h^2:=by positivity
 rcases lt_or_ge h fX with dN|fv
 ·have hs:=gv f h9 X h (by linarith) (by linarith);have CF:À 2≤À (À h):=Ø (by norm_num) yo;have CG:À h≤À fX:=Ø (by linarith) dN.le;have hu:À 2^2/À fX^2≤À (À h)^2/À h^2:=by gcongr
  have At:0<À fX:=by linarith
  have h4:4≤C*(À (À h)^2/À h^2):=by
   have:4=4*À fX^2/À 2^2*(À 2^2/À fX^2):=by field_simp
   rw[this];have lC:0≤2*Ϡ+6*ů+18+48*480^2*aT^2:=by positivity
   calc 4*À fX^2/À 2^2*(À 2^2/À fX^2)≤4*À fX^2/À 2^2*(À (À h)^2/À h^2):=by gcongr
   _≤C*(À (À h)^2/À h^2):=by gcongr;rw[rW];linarith
  have:C*(À (À h)^2/À h^2)≤C*(Á (-M)*M+À (À h)^2/À h^2+1/À X^(1/50:ℝ)):=by gcongr;linarith
  linarith
 ·obtain⟨a1,a2,a3,a4,a5,a6⟩:=vt h fv;set ė:=À h^(480:ℕ)with we;have k1:=DZ X h ė h oO (by linarith) lf (Ò (ö _ _) a1) Ο a3.le Ο lf;have k2:=zv X h ė h lU (by linarith) lf (Ò (ù _ _) a1) Ο a3.le Ο lf;have uK:Æ (2*X)≤X:=by
   calc Æ (2*X)≤Æ (X^2):=ÿ (by nlinarith)
   _=X:=Ű (by linarith)
  have k3:=DY (2*X) X ė h (by linarith) uK (by linarith) (by linarith) a3 lf;dsimp only at k1 k2 k3;have BH:=k1 f ou sX h9 M oZ oY;have rF:=o5 _ f h9 X h (by linarith) (by linarith) _ _ _ BH k2 k3;have wX:À ė/À h=480*(À (À h)/À h):=by rw[we,ϊ];push_cast;ring
  have xq:aT*(À ė/À h)*(2*X)/X=2*aT*(480*(À (À h)/À h)):=by rw[wX];field_simp
  rw[xq]at rF;refine rF.trans ?_;have jv:=jx Ϡ ů aT C (Á (-M)*M) (À (À h)^2/À h^2) (1/À X^(1/50:ℝ)) (À h^(1/3:ℝ)/ė^(1/12:ℝ)) X (480*(À (À h)/À h)) (1/h^2) cR.le ey.le ww mQ zo a4 a5 (kj X v9) (by ring) (by
   rw[rW];have:0≤4*À fX^2/À 2^2:=by positivity
   linarith);linarith
def pc:Prop:=∃C ϙ:ℝ,0<C∧∀X h:ℝ,ϙ≤X→1≤h→h≤X→∀a:ℕ→ℂ,(∀m,‖a m‖≤1)→(∀m:ℕ,((m:ℝ)<X∨4*X< m)→a m=0)→∀B:ℝ,(∀T:ℝ,X/h≤T→(X/h)/T*((∫t in(-(2*T))..(-T),‖∑m∈Â ⌈X⌉₊ ⌊4*X⌋₊,a m*(m:ℂ)^(-(1+Ì*t))‖^2)+∫t in T..(2*T),‖∑m∈Â ⌈X⌉₊ ⌊4*X⌋₊,a m*(m:ℂ)^(-(1+Ì*t))‖^2)≤B)→(1/X)*∫x in X..(2*X),‖(1/(h:ℂ))*∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,a m‖^2≤C*((∫t in(-(X/h))..(X/h),‖∑m∈Â ⌈X⌉₊ ⌊4*X⌋₊,a m*(m:ℂ)^(-(1+Ì*t))‖^2)+B)
def tE:Prop:=∃C fC ϙ:ℝ,0<C∧∀X ė ā T:ℝ,ϙ≤X→fC≤ė→À ā^(480:ℕ)≤ė→ė≤ā→ā≤Á (Æ (À X))→1≤T→let S:iq ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))≤Á (Æ (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then ė else Á ((j:ℝ)^(4*j)*À ā^(j-1)*À ė))≤p∧(p:ℝ)≤(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))};∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀M:ℝ,1≤M→(∀t:ℝ,|t|≤X→M≤∑p∈(Â 1 ⌊X⌋₊).filter ò,(1-(f p*Ã (-Ì*t*À (p:ℝ))).re)/(p:ℝ))→∫t in(-T)..T,‖∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Ì*t))‖^2≤C*(T/(X/ā)+1)*(À ā^(1/3:ℝ)/ė^(1/12:ℝ)+Á (-M)*M+1/À X^(1/50:ℝ))
lemma bv(I:ý ℕ)(c:ℕ→ℂ)(hI:∀m∈I,0< m):Ě (fun t:ℝ=>‖∑m∈I,c m*(m:ℂ)^(-(1+Ì*t))‖^2):=by
 apply BC;apply Continuous.norm;apply Ϝ;intro m hm;apply d4 Ϲ;have ld:(m:ℂ)≠0:=by exact_mod_cast(hI m hm).ne'
 have:(fun t:ℝ=>(m:ℂ)^(-(1+Ì*t)))=fun t:ℝ=>Ã (r4 m*(-(1+Ì*t))):=by funext t;rw[ca ld]
 rw[this];fun_prop
lemma eO(g:ℝ→ℝ)(hg:Ě g)(sW:∀t,0≤g t)(a b c:ℝ)(d_:a≤b)(Fy:b≤c):∫t in b..c,g t≤∫t in a..c,g t:=by have h:=œ (μ:=Ë) (hg.intervalIntegrable a b) (hg.intervalIntegrable b c);have h0:0≤∫t in a..b,g t:=â d_ (fun t _=>sW t);linarith
set_option maxHeartbeats 1000000 in lemma main_R03:pc→tE→pd:=by
 rintro⟨Ϡ,cV,cR,zk⟩⟨ů,bF,bb,ey,zi⟩;refine⟨5*Ϡ*ů,max bF 3,max (max cV bb) (Á 1),by positivity,fun X h ė ā hX h3 lf f_ jQ jc tn t0=>?_⟩;intro S f ou sX h9 M oZ oY;have oO:cV≤X:=Ò (Ò (ö _ _) (ö _ _)) hX;have lU:bb≤X:=Ò (Ò (ù _ _) (ö _ _)) hX;have tZ:Á 1≤X:=Ò (ù _ _) hX;have bX:0<X:=ă (ã 1) tZ;have zh:bF≤ė:=Ò (ö _ _) f_;have A_:3≤ė:=Ò (ù _ _) f_;have rT:1≤À X:=by rw[←İ 1];exact Ø (ã 1) tZ
 have du:0<h:=by linarith
 have yu:h≤X:=by
  have hs:Æ (À X)≤À X:=by
   have:=Ī (show(0:ℝ)≤À X by linarith);have h1:1≤Æ (À X):=by rw[show(1:ℝ)=Æ 1 by simp];exact ÿ rT
   nlinarith
  calc h≤Á (Æ (À X)):=lf
  _≤Á (À X):=ď.2 hs
  _=X:=ĥ bX
 have v8:1≤X/h:=by rw[Ă du];linarith
 have oh:0≤À ā:=ľ (by linarith);set a:ℕ→ℂ:=S.indicator f with ha;have d_:∀m,‖a m‖≤1:=fun m=>by by_cases hm:m∈S<;>simp[ha,Ķ,hm,h9 m]
 have uG:∀m:ℕ,((m:ℝ)<X∨4*X< m)→a m=0:=by
  intro m hm;have:m∉S:=by
   intro hS;rcases hm with hm|hm;·exact absurd hS.1 (not_le.2 hm)
   ·have:=hS.2.1;linarith
  simp[ha,Ķ,this]
 set F:ℝ→ℂ:=fun t=>∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Ì*t))with hF;have wG:∀t:ℝ,∑m∈Â ⌈X⌉₊ ⌊4*X⌋₊,a m*(m:ℂ)^(-(1+Ì*t))=F t:=by
  intro t;simp only[hF,ha];symm;apply dg;·intro m hm;simp only[Ä]at hm⊢;exact⟨hm.1,Ò hm.2 (pm (by linarith))⟩
  ·intro m hm lF;have:m∉S:=by intro hS;apply lF;simp only[Ä]at hm⊢;exact⟨hm.1,ϻ hS.2.1⟩
   simp[Ķ,this]
 have t9:Ě (fun t:ℝ=>‖F t‖^2):=by simp only[hF];refine bv _ _ (fun m hm=>?_);simp only[Ä]at hm;have:1≤⌈X⌉₊:=gl.2 bX;omega
 set E:=À ā^(1/3:ℝ)/ė^(1/12:ℝ)+Á (-M)*M+1/À X^(1/50:ℝ)with hE;have tt:0≤E:=by
  rw[hE];have:0≤À ā^(1/3:ℝ):=dZ oh _;have:0<ė^(1/12:ℝ):=Ę (by linarith) _;have:0<À X^(1/50:ℝ):=Ę (by linarith) _;have:0≤Á (-M)*M:=by positivity
  positivity
 have wf:∀T,1≤T→∫t in(-T)..T,‖F t‖^2≤ů*(T/(X/ā)+1)*E:=by intro T hT;have:=zi X ė ā T lU zh jQ jc t0 hT;exact this f ou sX h9 M oZ oY
 have oW:0<ā:=by linarith
 have rU:∫t in(-(X/h))..(X/h),‖F t‖^2≤2*ů*E:=by
  refine(wf (X/h) v8).trans ?_;have:X/h/(X/ā)≤1:=by rw[nj _ _ bX.ne',Ō du];exact tn
  have zL:0≤ů*E:=by positivity
  nlinarith
 have hB:∀T,X/h≤T→(X/h)/T*((∫t in(-(2*T))..(-T),‖∑m∈Â ⌈X⌉₊ ⌊4*X⌋₊,a m*(m:ℂ)^(-(1+Ì*t))‖^2)+∫t in T..(2*T),‖∑m∈Â ⌈X⌉₊ ⌊4*X⌋₊,a m*(m:ℂ)^(-(1+Ì*t))‖^2)≤3*ů*E:=by
  intro T hT;simp only[wG];have y_:1≤T:=v8.trans hT;have oT:0<T:=by linarith
  have Ν:(∫t in(-(2*T))..(-T),‖F t‖^2)+(∫t in T..(2*T),‖F t‖^2)≤∫t in(-(2*T))..(2*T),‖F t‖^2:=by have e1:=œ (μ:=Ë) (t9.intervalIntegrable (-(2*T)) (-T)) (t9.intervalIntegrable (-T) T);have e2:=œ (μ:=Ë) (t9.intervalIntegrable (-(2*T)) T) (t9.intervalIntegrable T (2*T));have h0:0≤∫t in(-T)..T,‖F t‖^2:=â (by linarith) (fun t _=>by positivity);linarith
  have h2:=wf (2*T) (by linarith);have Dy:0≤X/h/T:=by positivity
  calc X/h/T*((∫t in(-(2*T))..(-T),‖F t‖^2)+∫t in T..(2*T),‖F t‖^2)≤X/h/T*(ů*(2*T/(X/ā)+1)*E):=by gcongr;exact Ν.trans h2
  _=ů*E*(2*(ā/h)+X/h/T):=by field_simp
  _≤ů*E*(2*1+1):=by
   have zL:0≤ů*E:=by positivity
   have q1:ā/h≤1:=by rw[Ō du];exact tn
   have q2:X/h/T≤1:=by rw[Ō oT];exact hT
   gcongr
  _=3*ů*E:=by ring
 have iI:=zk X h oO (by linarith) yu a d_ uG (3*ů*E) hB;simp only[wG]at iI;have wv:E≤Á (-M)*M+À h^(1/3:ℝ)/ė^(1/12:ℝ)+1/À X^(1/50:ℝ):=by
  rw[hE];have:À ā^(1/3:ℝ)≤À h^(1/3:ℝ):=dE oh (Ø (by linarith) tn) (by norm_num);have:0<ė^(1/12:ℝ):=Ę (by linarith) _;have:À ā^(1/3:ℝ)/ė^(1/12:ℝ)≤À h^(1/3:ℝ)/ė^(1/12:ℝ):=by gcongr
  linarith
 calc(1/X)*∫x in X..(2*X),‖(1/(h:ℂ))*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,S.indicator f n‖^2≤Ϡ*((∫t in(-(X/h))..(X/h),‖F t‖^2)+3*ů*E):=iI
 _≤Ϡ*(2*ů*E+3*ů*E):=by gcongr
 _=5*Ϡ*ů*E:=by ring
 _≤_:=by
  have:0≤5*Ϡ*ů:=by positivity
  exact É wv this
def pb:Prop:=∃C ϙ:ℝ,0<C∧∀X Μ:ℝ,ϙ≤X→1≤Μ→Μ≤X/À X^(1/5:ℝ)→∀a:ℕ→ℝ,(∀m,|a m|≤1)→∀B:ℝ,(∀T:ℝ,X/Μ≤T→(X/Μ)/T*∫t in T..(2*T),‖∑m∈Â ⌈X⌉₊ ⌊4*X⌋₊,(a m:ℂ)*(m:ℂ)^(-(1+Ì*t))‖^2≤B)→(1/X)*∫x in X..(2*X),|(1/Μ)*∑m∈Â ⌈x⌉₊ ⌊x+Μ⌋₊,a m-(1/(X/À X^(1/5:ℝ)))*∑m∈Â ⌈x⌉₊ ⌊x+X/À X^(1/5:ℝ)⌋₊,a m|^2≤C*(1/À X^(2/15:ℝ)+(∫t in(À X^(1/15:ℝ))..(X/Μ),‖∑m∈Â ⌈X⌉₊ ⌊4*X⌋₊,(a m:ℂ)*(m:ℂ)^(-(1+Ì*t))‖^2)+B)
def o9:Prop:=∃C fC ϙ:ℝ,0<C∧∀X ė ā T:ℝ,ϙ≤X→fC≤ė→À ā^(480:ℕ)≤ė→ė≤ā→ā≤Á (Æ (À X))→À X^(1/15:ℝ)≤T→let S:iq ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))≤Á (Æ (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then ė else Á ((j:ℝ)^(4*j)*À ā^(j-1)*À ė))≤p∧(p:ℝ)≤(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))};∫t in(À X^(1/15:ℝ))..T,‖∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=>(1:ℂ)) n*(n:ℂ)^(-(1+Ì*t))‖^2≤C*(T/(X/ā)+1)*(À ā^(1/3:ℝ)/ė^(1/12:ℝ)+1/À X^(1/50:ℝ))
def o7:Prop:=∃C fC ϙ:ℝ,0<C∧∀X ė ā x y:ℝ,ϙ≤X→fC≤ė→À ā^(480:ℕ)≤ė→ė≤ā→ā≤Á (Æ (À X))→X≤x→x+y≤2*X→X/À X^(1/5:ℝ)≤y→let S:iq ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))≤Á (Æ (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then ė else Á ((j:ℝ)^(4*j)*À ā^(j-1)*À ė))≤p∧(p:ℝ)≤(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))};|(1/y)*∑n∈Â ⌈x⌉₊ ⌊x+y⌋₊,S.indicator (fun _=>(1:ℝ)) n-(1/X)*∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=>(1:ℝ)) n|≤C/À X^(1/21:ℝ)
lemma a7(F:ℕ→ℕ→ℕ→ℝ)(h h':ℝ):ó (fun x:ℝ=>F ⌈x⌉₊ ⌊x+h⌋₊ ⌊x+h'⌋₊):=by have h1:ó (fun x:ℝ=>(⌈x⌉₊,⌊x+h⌋₊,⌊x+h'⌋₊)):=ϧ.prodMk ((Τ.comp (þ.add_const h)).prodMk (Τ.comp (þ.add_const h')));exact(υ (fun p:ℕ×ℕ×ℕ=>F p.1 p.2.1 p.2.2)).comp h1
lemma ϔ(G:ℝ→ℝ)(hG:ó G)(B X:ℝ)(hX:X≤2*X)(hb:∀x∈h_ X (2*X),|G x|≤B):ç G Ë X (2*X):=by rw[å hX];have:ü (Ë.restrict (h_ X (2*X))):=⟨by simp⟩;refine ķ hG.aestronglyMeasurable B ?_;exact(Ā ĉ).2 (È fun x hx=>by rw[ģ];exact hb x hx)
lemma k7:∃Xa:ℝ,∀X:ℝ,Xa≤X→0<X∧1≤À X∧Á (Æ (À X))≤X/À X^(1/5:ℝ)∧Á (Æ (À X))≤X/À X^(1/15:ℝ):=by
 refine⟨Á 16,fun X hX=>?_⟩;have bX:0<X:=ă (ã _) hX;set x:=À X with hx;have BZ:16≤x:=by rw[hx,←İ 16];exact Ø (ã _) hX
 have nL:1≤x:=by linarith
 have hs:Æ x≤x/2:=by rw[Real.sqrt_le_left (by linarith)];nlinarith
 have hl:À x≤x/2:=by
  have:=Ù (show 0<x/2 by linarith);have e:À (x/2)=À x-À 2:=ĳ (by linarith) (by norm_num);have:À 2≤1:=by have:=gq;linarith
  linarith
 have mO:∀r:ℝ,0<r→ r≤1→Á (Æ x)*x^r≤X:=by
  intro r sn ps;have h1:x^r=Á (r*À x):=by rw[Real.rpow_def_of_pos (by linarith),Ϛ]
  rw[h1,←ą,←ĥ bX];apply ď.2;have:r*À x≤À x:=by have Fl:0≤À x:=ľ nL;nlinarith
  linarith
 have lC:∀r:ℝ,0<x^r:=fun r=>Ę (by linarith) r;refine⟨bX,nL,?_,?_⟩;·rw[Ă (lC _)];exact mO _ (by norm_num) (by norm_num)
 ·rw[Ă (lC _)];exact mO _ (by norm_num) (by norm_num)
lemma cg(S:iq ℕ)(x y:ℝ)(hx:0≤x)(hy:1≤y):0≤∑n∈Â ⌈x⌉₊ ⌊x+y⌋₊,S.indicator (fun _=>(1:ℝ)) n∧∑n∈Â ⌈x⌉₊ ⌊x+y⌋₊,S.indicator (fun _=>(1:ℝ)) n≤2*y:=by
 have pZ:0<y:=by linarith
 have hc:=ϲ x y hx hy;rw[ϛ]at hc;have ϐ:(((Â ⌈x⌉₊ ⌊x+y⌋₊).card:ℕ):ℝ)≤y+1:=by have:=hc.2;rw[qV pZ.ne',aI pZ]at this;linarith
 constructor;·exact ï fun n _=>Ρ (fun _ _=>aU) n
 ·calc∑n∈Â ⌈x⌉₊ ⌊x+y⌋₊,S.indicator (fun _=>(1:ℝ)) n≤∑n∈Â ⌈x⌉₊ ⌊x+y⌋₊,(1:ℝ):=Í fun n _=>by by_cases hn:n∈S<;>simp[Ķ,hn]
  _=_:=by rw[Ą,ě,ł]
  _≤y+1:=ϐ
  _≤2*y:=by linarith
lemma kl(S:iq ℕ)(X Ŋ D K:ℝ)(hX:0<X)(f7:1≤Ŋ)(oo:Ŋ≤X)(hD:0≤D∧D≤2)(hK:0≤K)(zu:∀x,X≤x→x+Ŋ≤2*X→|(1/Ŋ)*∑n∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,S.indicator (fun _=>(1:ℝ)) n-D|≤K):∫x in X..(2*X),|(1/Ŋ)*∑n∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,S.indicator (fun _=>(1:ℝ)) n-D|^2≤X*K^2+4*Ŋ:=by
 have iM:0<Ŋ:=by linarith
 set g:ℝ→ℝ:=fun x=>|(1/Ŋ)*∑n∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,S.indicator (fun _=>(1:ℝ)) n-D|^2 with hg;have pv:∀x,0≤x→ g x≤4:=by
  intro x hx;obtain⟨b1,b2⟩:=cg S x Ŋ hx f7;have c1:0≤(1/Ŋ)*∑n∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,S.indicator (fun _=>(1:ℝ)) n:=by positivity
  have c2:(1/Ŋ)*∑n∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,S.indicator (fun _=>(1:ℝ)) n≤2:=by
   calc(1/Ŋ)*_≤(1/Ŋ)*(2*Ŋ):=by gcongr
   _=2:=by field_simp
  simp only[hg];rw[Ϫ];nlinarith[hD.1,hD.2]
 have iH:ó g:=by have:=a7 (fun a b _=>|(1/Ŋ)*∑n∈Â a b,S.indicator (fun _=>(1:ℝ)) n-D|^2) Ŋ 0;exact this
 have AB:ç g Ë X (2*X):=ϔ g iH 4 X (by linarith) (fun x hx=>by rw[é (by positivity)];exact pv x (by linarith[hx.1]));set c:=2*X-Ŋ with hc;have y2:X≤c:=by linarith
 have oB:c≤2*X:=by linarith
 have vq:ç g Ë X c:=AB.mono_set (by rw[fE y2,fE (by linarith)];exact pl Ο oB);have vp:ç g Ë c (2*X):=AB.mono_set (by rw[fE oB,fE (by linarith)];exact pl y2 Ο);rw[←œ vq vp];have h1:∫x in X..c,g x≤∫x in X..c,K^2:=by refine ċ y2 vq ĭ ?_;intro x hx;simp only[hg];rw[Ϫ];have:=zu x hx.1 (by linarith[hx.2]);have h0:=ύ ((1/Ŋ)*∑n∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,S.indicator (fun _=>(1:ℝ)) n-D);nlinarith[Ϫ ((1/Ŋ)*∑n∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,S.indicator (fun _=>(1:ℝ)) n-D)]
 have h2:∫x in c..(2*X),g x≤∫x in c..(2*X),(4:ℝ):=by refine ċ oB vp ĭ ?_;intro x hx;exact pv x (by linarith[hx.1])
 rw[Ħ,Ĺ]at h1 h2;have:(c-X)*K^2≤X*K^2:=by
  have:c-X≤X:=by linarith
  exact æ this (Ú K)
 have:(2*X-c)*4=4*Ŋ:=by rw[hc];ring
 linarith
lemma j3(Ϡ ů aT E R xA lK l5 wW:ℝ)(cR:0≤Ϡ)(ey:0≤ů)(hE:0≤E)(EB:xA≤wW)(hK:lK≤wW)(h5:l5≤wW)(wv:E≤R)(zR:wW≤R):2*(Ϡ*(xA+2*ů*E+3*ů*E))+2*(aT^2*lK+4*l5)≤(2*Ϡ+10*Ϡ*ů+2*aT^2+8)*R:=by have a1:Ϡ*xA≤Ϡ*R:=É (EB.trans zR) cR;have a2:Ϡ*ů*E≤Ϡ*ů*R:=É wv (Ĉ cR ey);have a3:aT^2*lK≤aT^2*R:=É (hK.trans zR) (Ú _);have a4:l5≤R:=h5.trans zR;nlinarith
lemma j2(u v w:ℝ):|u-w|^2≤2*|u-v|^2+2*|v-w|^2:=by rw[Ϫ,Ϫ,Ϫ];nlinarith[Ú (u-2*v+w)]
set_option maxHeartbeats 1000000 in lemma main_R04:pb→ o9→ o7→ o_:=by
 rintro⟨Ϡ,cV,cR,rT⟩⟨ů,bF,bb,ey,Bd⟩⟨aT,mJ,gg,wC,zu⟩;obtain⟨Xa,xl⟩:=k7;refine⟨2*Ϡ+10*Ϡ*ů+2*aT^2+8,max (max bF mJ) 3,max (max cV bb) (max gg Xa),by positivity,fun X h ė ā hX h3 lf f_ jQ jc tn t0=>?_⟩;intro S;have oO:cV≤X:=Ò (Ò (ö _ _) (ö _ _)) hX;have lU:bb≤X:=Ò (Ò (ù _ _) (ö _ _)) hX;have v_:gg≤X:=Ò (Ò (ö _ _) (ù _ _)) hX;obtain⟨bX,pw,tY,Do⟩:=xl X (Ò (Ò (ù _ _) (ù _ _)) hX);have zi:bF≤ė:=Ò (Ò (ö _ _) (ö _ _)) f_;have A_:mJ≤ė:=Ò (Ò (ù _ _) (ö _ _)) f_;have DM:3≤ė:=Ò (ù _ _) f_;set L:=À X with o0;set Ŋ:=X/L^(1/5:ℝ)with f7;set į:=L^(1/15:ℝ)with gV;set E:=À ā^(1/3:ℝ)/ė^(1/12:ℝ)+1/L^(1/50:ℝ)with hE;set a:ℕ→ℝ:=S.indicator (fun _=>(1:ℝ))with ha;have du:0<h:=by linarith
 have sS:h≤Ŋ:=lf.trans tY;have DU:∀r:ℝ,1≤L^r∨r<0:=fun r=>by
  rcases lt_or_ge r 0 with hr|hr;·exact Or.inr hr
  ·exact Or.inl (d0 pw hr)
 have oS:0<į:=Ę (by linarith) _;have lX:į≤X/h:=by have h1:h≤X/į:=lf.trans Do;rw[Ă du];rw[Ă oS]at h1;linarith
 have oh:0≤À ā:=ľ (by linarith);have tt:0≤E:=by rw[hE];have:0≤À ā^(1/3:ℝ):=dZ oh _;have:0<ė^(1/12:ℝ):=Ę (by linarith) _;have:0<L^(1/50:ℝ):=Ę (by linarith) _;positivity
 set F:ℝ→ℂ:=fun t=>∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=>(1:ℂ)) n*(n:ℂ)^(-(1+Ì*t))with hF;have a9:∀m,((a m:ℝ):ℂ)=S.indicator (fun _=>(1:ℂ)) m:=by intro m;by_cases hm:m∈S<;>simp[ha,Ķ,hm]
 have wG:∀t:ℝ,∑m∈Â ⌈X⌉₊ ⌊4*X⌋₊,(a m:ℂ)*(m:ℂ)^(-(1+Ì*t))=F t:=by
  intro t;simp only[hF,a9];symm;apply dg;·intro m hm;simp only[Ä]at hm⊢;exact⟨hm.1,Ò hm.2 (pm (by linarith))⟩
  ·intro m hm lF;have:m∉S:=by intro hS;apply lF;simp only[Ä]at hm⊢;exact⟨hm.1,ϻ hS.2.1⟩
   simp[Ķ,this]
 have t9:Ě (fun t:ℝ=>‖F t‖^2):=by simp only[hF];refine bv _ _ (fun m hm=>?_);simp only[Ä]at hm;have:1≤⌈X⌉₊:=gl.2 bX;omega
 have wk:∀T,į≤T→∫t in į..T,‖F t‖^2≤ů*(T/(X/ā)+1)*E:=by intro T hT;have:=Bd X ė ā T lU zi jQ jc t0 hT;exact this
 have ze:0<ā:=by linarith
 have D4:∫t in į..(X/h),‖F t‖^2≤2*ů*E:=by
  refine(wk (X/h) lX).trans ?_;have:X/h/(X/ā)≤1:=by rw[nj _ _ bX.ne',Ō du];exact tn
  have zL:0≤ů*E:=by positivity
  nlinarith
 have hB:∀T,X/h≤T→(X/h)/T*∫t in T..(2*T),‖∑m∈Â ⌈X⌉₊ ⌊4*X⌋₊,(a m:ℂ)*(m:ℂ)^(-(1+Ì*t))‖^2≤3*ů*E:=by
  intro T hT;simp only[wG];have oT:0<T:=ă (by positivity) hT;have h1:∫t in T..(2*T),‖F t‖^2≤∫t in į..(2*T),‖F t‖^2:=eO _ t9 (fun t=>by positivity) į T (2*T) (lX.trans hT) (by linarith);have h2:=wk (2*T) (by linarith[lX.trans hT]);have Dy:0≤X/h/T:=by positivity
  calc X/h/T*∫t in T..(2*T),‖F t‖^2≤X/h/T*(ů*(2*T/(X/ā)+1)*E):=by gcongr;exact h1.trans h2
  _=ů*E*(2*(ā/h)+X/h/T):=by field_simp
  _≤ů*E*(2*1+1):=by
   have zL:0≤ů*E:=by positivity
   have q1:ā/h≤1:=by rw[Ō du];exact tn
   have q2:X/h/T≤1:=by rw[Ō oT];exact hT
   gcongr
  _=3*ů*E:=by ring
 have rU:=rT X h oO (by linarith) sS a (fun m=>by by_cases hm:m∈S<;>simp[ha,Ķ,hm]) (3*ů*E) hB;simp only[wG]at rU;set D:=(1/X)*∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=>(1:ℝ)) n with hD;have lJ:1≤Ŋ:=by linarith
 have F3:1≤L^(1/5:ℝ):=d0 pw (by norm_num);have oo:Ŋ≤X:=by rw[f7,Đ (by linarith)];nlinarith
 have rV:0≤D∧D≤2:=by
  obtain⟨b1,b2⟩:=cg S X X bX.le (by linarith);rw[show X+X=2*X by ring]at b1 b2;refine⟨by rw[hD];positivity,?_⟩;rw[hD];calc(1/X)*_≤(1/X)*(2*X):=by gcongr
  _=2:=by field_simp
 set K:=aT/L^(1/21:ℝ)with hK;have Bf:0≤K:=by have:0<L^(1/21:ℝ):=Ę (by linarith) _;positivity
 have t7:=kl S X Ŋ D K bX lJ oo rV Bf (fun x hx iC=>by have:=zu X ė ā x Ŋ v_ A_ jQ jc t0 hx iC Ο;exact this);set g:ℝ→ℝ:=fun x=>|(1/h)*∑n∈Â ⌈x⌉₊ ⌊x+h⌋₊,S.indicator (fun _=>(1:ℝ)) n-D|^2 with rz;set l3:ℝ→ℝ:=fun x=>|(1/h)*∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,a m-(1/Ŋ)*∑m∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,a m|^2 with os;set kh:ℝ→ℝ:=fun x=>|(1/Ŋ)*∑n∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,S.indicator (fun _=>(1:ℝ)) n-D|^2 with or;have qD:∀y,1≤y→∀x,0≤x→0≤(1/y)*∑n∈Â ⌈x⌉₊ ⌊x+y⌋₊,S.indicator (fun _=>(1:ℝ)) n∧(1/y)*∑n∈Â ⌈x⌉₊ ⌊x+y⌋₊,S.indicator (fun _=>(1:ℝ)) n≤2:=by
  intro y hy x hx;obtain⟨b1,b2⟩:=cg S x y hx hy;have pZ:0<y:=by linarith
  refine⟨by positivity,?_⟩;calc(1/y)*_≤(1/y)*(2*y):=by gcongr
  _=2:=by field_simp
 have CU:ç g Ë X (2*X):=ϔ g (a7 (fun a b _=>|(1/h)*∑n∈Â a b,S.indicator (fun _=>(1:ℝ)) n-D|^2) h 0) 4 X (by linarith) (fun x hx=>by obtain⟨c1,c2⟩:=qD h (by linarith) x (by linarith[hx.1]);rw[rz];dsimp only;rw[é (by positivity),Ϫ];nlinarith[rV.1,rV.2]);have vA:ç l3 Ë X (2*X):=ϔ l3 (a7 (fun a b c=>|(1/h)*∑m∈Â a b,S.indicator (fun _=>(1:ℝ)) m-(1/Ŋ)*∑m∈Â a c,S.indicator (fun _=>(1:ℝ)) m|^2) h Ŋ) 4 X (by linarith) (fun x hx=>by obtain⟨c1,c2⟩:=qD h (by linarith) x (by linarith[hx.1]);obtain⟨d1,d2⟩:=qD Ŋ lJ x (by linarith[hx.1]);rw[os,ha];dsimp only;rw[é (by positivity),Ϫ];nlinarith);have vz:ç kh Ë X (2*X):=ϔ kh (a7 (fun a b _=>|(1/Ŋ)*∑n∈Â a b,S.indicator (fun _=>(1:ℝ)) n-D|^2) Ŋ 0) 4 X (by linarith) (fun x hx=>by obtain⟨c1,c2⟩:=qD Ŋ lJ x (by linarith[hx.1]);rw[or];dsimp only;rw[é (by positivity),Ϫ];nlinarith[rV.1,rV.2]);have js:∀x∈me X (2*X),g x≤2*l3 x+2*kh x:=by intro x _;rw[rz,os,or,ha];exact j2 _ _ _
 have hint:∫x in X..(2*X),g x≤2*(∫x in X..(2*X),l3 x)+2*(∫x in X..(2*X),kh x):=by have h1:=ċ (by linarith) CU ((vA.const_mul 2).add (vz.const_mul 2)) js;rw[Ģ (vA.const_mul 2) (vz.const_mul 2),ê,ê]at h1;exact h1
 have D5:(1/X)*∫x in X..(2*X),l3 x≤Ϡ*(1/L^(2/15:ℝ)+(∫t in į..(X/h),‖F t‖^2)+3*ů*E):=rU;have D2:∫x in X..(2*X),kh x≤X*K^2+4*Ŋ:=t7;have cQ:0<L:=by linarith
 have Cg:∀r:ℝ,0<L^r:=fun r=>Ę cQ r;have s7:∀r:ℝ,1/50≤r→1/L^r≤1/L^(1/50:ℝ):=fun r hr=>ņ (Cg _) (ę pw hr);have zv:K^2=aT^2*(1/L^(2/21:ℝ)):=by rw[hK,dC,←Ų (L^(1/21:ℝ)),←ai cQ.le];norm_num;ring
 have qq:Ŋ/X=1/L^(1/5:ℝ):=by rw[f7];field_simp
 have wv:E≤À h^(1/3:ℝ)/ė^(1/12:ℝ)+1/L^(1/50:ℝ):=by rw[hE];have:À ā^(1/3:ℝ)≤À h^(1/3:ℝ):=dE oh (Ø (by linarith) tn) (by norm_num);have:0<ė^(1/12:ℝ):=Ę (by linarith) _;gcongr
 have zQ:1/L^(1/50:ℝ)≤À h^(1/3:ℝ)/ė^(1/12:ℝ)+1/L^(1/50:ℝ):=by have:0≤À h^(1/3:ℝ)/ė^(1/12:ℝ):=bz (dZ (ľ (by linarith)) _) (dZ (by linarith) _);linarith
 have jv:=j3 Ϡ ů aT E _ (1/L^(2/15:ℝ)) (1/L^(2/21:ℝ)) (1/L^(1/5:ℝ)) (1/L^(1/50:ℝ)) cR.le ey.le tt (s7 _ (by norm_num)) (s7 _ (by norm_num)) (s7 _ (by norm_num)) wv zQ;calc(1/X)*∫x in X..(2*X),g x≤(1/X)*(2*(∫x in X..(2*X),l3 x)+2*(∫x in X..(2*X),kh x)):=by gcongr
 _=2*((1/X)*∫x in X..(2*X),l3 x)+2*((1/X)*∫x in X..(2*X),kh x):=by ring
 _≤2*(Ϡ*(1/L^(2/15:ℝ)+2*ů*E+3*ů*E))+2*(aT^2*(1/L^(2/21:ℝ))+4*(1/L^(1/5:ℝ))):=by
  have e1:Ϡ*(1/L^(2/15:ℝ)+(∫t in į..(X/h),‖F t‖^2)+3*ů*E)≤Ϡ*(1/L^(2/15:ℝ)+2*ů*E+3*ů*E):=by gcongr
  have e2:(1/X)*∫x in X..(2*X),kh x≤aT^2*(1/L^(2/21:ℝ))+4*(1/L^(1/5:ℝ)):=by
   calc(1/X)*∫x in X..(2*X),kh x≤(1/X)*(X*K^2+4*Ŋ):=by gcongr
   _=K^2+4*(Ŋ/X):=by field_simp
   _=_:=by rw[zv,qq]
  linarith
 _≤_:=jv
end
section
open Finset MeasureTheory Set
def pa:Prop:=∃C:ℝ,0<C∧∀X T:ℝ,1≤X→1≤T→∀a:ℕ→ℂ,(∀n:ℕ,‖a n‖≤1)→∫t in(-T)..T,‖∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,a n*(n:ℂ)^(-(1+Ì*t))‖^2≤C*(T/X+1)
def tD:Prop:=∃C fC ϙ:ℝ,0<C∧∀X ė ā T:ℝ,ϙ≤X→fC≤ė→À ā^(480:ℕ)≤ė→ė≤ā→ā≤Á (Æ (À X))→À X^(1/15:ℝ)≤T→T≤X/2→let S:iq ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))≤Á (Æ (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then ė else Á ((j:ℝ)^(4*j)*À ā^(j-1)*À ė))≤p∧(p:ℝ)≤(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))};∫t in(À X^(1/15:ℝ))..T,‖∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=>(1:ℂ)) n*(n:ℂ)^(-(1+Ì*t))‖^2≤C*(T/(X/ā)+1)*(À ā^(1/3:ℝ)/ė^(1/12:ℝ)+1/À X^(1/50:ℝ))
lemma main_R06:pa→tD→ o9:=by
 rintro⟨Ϡ,cR,zn⟩⟨ů,bF,bb,ey,wi⟩;refine⟨max (3*Ϡ) ů,max bF (Á 1),max bb (Á 100),by positivity,?_⟩;intro X ė ā T hX f_ jQ jc t0 hT S;have lU:bb≤X:=Ò (ö _ _) hX;have tZ:Á 100≤X:=Ò (ù _ _) hX;have cm:0<X:=ă (ã _) tZ;have y3:1≤X:=Ò (by linarith[ì (100:ℝ)]) tZ;have tp:bF≤ė:=Ò (ö _ _) f_;have zg:Á 1≤ė:=Ò (ù _ _) f_;have zk:1≤ė:=Ò (by linarith[ì (1:ℝ)]) zg;have mE:0<ė:=by linarith
 have oW:0<ā:=ă mE jc;have hL:100≤À X:=(bt cm).2 tZ;have cQ:0<À X:=by linarith
 have gV:1≤À X^(1/15:ℝ):=d0 (by linarith) (by positivity);have y_:1≤T:=Ò gV hT;by_cases AY:T≤X/2
 ·have h:=wi X ė ā T lU tp jQ jc t0 hT AY;have gB:0≤(T/(X/ā)+1)*(À ā^(1/3:ℝ)/ė^(1/12:ℝ)+1/À X^(1/50:ℝ)):=by have od:1≤À ā:=(bt oW).2 (Ò zg jc);positivity
  calc∫t in(À X^(1/15:ℝ))..T,‖∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=>(1:ℂ)) n*(n:ℂ)^(-(1+Ì*t))‖^2≤ů*(T/(X/ā)+1)*(À ā^(1/3:ℝ)/ė^(1/12:ℝ)+1/À X^(1/50:ℝ)):=h
  _≤ max (3*Ϡ) ů*(T/(X/ā)+1)*(À ā^(1/3:ℝ)/ė^(1/12:ℝ)+1/À X^(1/50:ℝ)):=by rw[bG,bG];exact æ (ù _ _) gB
 ·push_neg at AY;have iQ:∀m∈Â ⌈X⌉₊ ⌊2*X⌋₊,0< m:=fun m hm=>by have:X≤(m:ℝ):=Ò (Ŭ X) (by exact_mod_cast(Ä.1 hm).1);exact_mod_cast(by linarith:(0:ℝ)< m)
  have vU:=bv (Â ⌈X⌉₊ ⌊2*X⌋₊) (S.indicator (fun _=>(1:ℂ))) iQ;have ar:∫t in(À X^(1/15:ℝ))..T,‖∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=>(1:ℂ)) n*(n:ℂ)^(-(1+Ì*t))‖^2≤∫t in(-T)..T,‖∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=>(1:ℂ)) n*(n:ℂ)^(-(1+Ì*t))‖^2:=Ľ (by linarith) hT Ο (È fun _=>Ú _) (vU.intervalIntegrable (-T) T);have ys:∀n:ℕ,‖S.indicator (fun _=>(1:ℂ)) n‖≤1:=fun n=>by by_cases hn:n∈S<;>simp[hn]
  have yf:=zn X T y3 y_ (S.indicator (fun _=>(1:ℂ))) ys;have Ey:1≤2*(T/X):=by rw[ū,i5 cm];linarith
  have y9:T/X+1≤3*(T/X):=by linarith
  have od:1≤À ā:=(bt oW).2 (Ò zg jc);have lH:1≤À ā^(1/3:ℝ):=d0 od (by positivity);have qI:ė^(1/12:ℝ)≤ė:=by
   calc ė^(1/12:ℝ)≤ė^(1:ℝ):=ę zk (by norm_num)
   _=ė:=ah ė
  have zd:1/ā≤À ā^(1/3:ℝ)/ė^(1/12:ℝ):=by
   calc 1/ā≤1/ė:=Ü aU mE jc
   _≤1/ė^(1/12:ℝ):=Ü aU (Ę mE _) qI
   _≤À ā^(1/3:ℝ)/ė^(1/12:ℝ):=Ċ lH (Ę mE _).le
  have tl:T/X=(T/(X/ā))*(1/ā):=by field_simp
  have lO:T/X≤(T/(X/ā)+1)*(À ā^(1/3:ℝ)/ė^(1/12:ℝ)+1/À X^(1/50:ℝ)):=by
   rw[tl];have h1:T/(X/ā)≤T/(X/ā)+1:=by linarith
   have h2:1/ā≤À ā^(1/3:ℝ)/ė^(1/12:ℝ)+1/À X^(1/50:ℝ):=by linarith[show(0:ℝ)≤1/À X^(1/50:ℝ)by positivity]
   exact ŷ h1 h2 (by positivity) (by positivity)
  have gB:0≤(T/(X/ā)+1)*(À ā^(1/3:ℝ)/ė^(1/12:ℝ)+1/À X^(1/50:ℝ)):=by positivity
  calc∫t in(À X^(1/15:ℝ))..T,‖∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=>(1:ℂ)) n*(n:ℂ)^(-(1+Ì*t))‖^2≤Ϡ*(T/X+1):=ar.trans yf
  _≤Ϡ*(3*(T/X)):=É y9 cR.le
  _=(3*Ϡ)*(T/X):=by ring
  _≤(3*Ϡ)*((T/(X/ā)+1)*(À ā^(1/3:ℝ)/ė^(1/12:ℝ)+1/À X^(1/50:ℝ))):=É lO (by positivity)
  _≤ max (3*Ϡ) ů*((T/(X/ā)+1)*(À ā^(1/3:ℝ)/ė^(1/12:ℝ)+1/À X^(1/50:ℝ))):=æ (ö _ _) gB
  _=_:=by ring
end
section
open Finset Real MeasureTheory
open scoped Classical BigOperators
def tF:Prop:=∃C:ℝ,0<C∧∀u h:ℝ,2≤u→2≤h→(((Â 1 ⌊u+h⌋₊).filter (fun p=>ò p∧u<(p:ℝ))).card:ℝ)≤C*h/À h
end
section
open Finset
def ć(P:ý ℕ):ℝ:=∑p∈P,(1:ℝ)/p
def Ġ(P:ý ℕ)(n:ℕ):ℝ:=∑p∈P,if p∣n then(1:ℝ)else 0
lemma bM(P:ý ℕ):0≤ć P:=by exact ï fun p _=>by positivity
lemma Ϙ(N p:ℕ):(∑n∈Â 1 N,if p∣n then(1:ℝ)else 0)=(N/p:ℕ):=by
 have hI:Â 1 N=Ő 0 N:=by ext n;simp only[Ä,č];omega
 rw[hI,←Č];simp only[Ą,ě,ł,Nat.Ioc_filter_dvd_card_eq_div]
lemma fB(N p:ℕ):(N:ℝ)/p-1≤(N/p:ℕ):=by have h:=ϝ ((N:ℝ)/p);rw[fI]at h;exact h.le
lemma c3(P:ý ℕ)(N:ℕ):(N:ℝ)*ć P-P.card≤∑n∈Â 1 N,Ġ P n:=by
 unfold Ġ ć;rw[Ē];simp_rw[Ϙ];calc(N:ℝ)*(∑p∈P,(1:ℝ)/p)-P.card=∑p∈P,((N:ℝ)/p-1):=by rw[ĝ,Õ];simp only[Ą,ě,ł,an]
 _≤∑p∈P,((N/p:ℕ):ℝ):=Í fun p _=>fB N p
lemma c5(N p q:ℕ)(hp:p.Prime)(hq:q.Prime):(∑n∈Â 1 N,(if p∣n then(1:ℝ)else 0)*(if q∣n then(1:ℝ)else 0))≤(N:ℝ)*((1:ℝ)/p)*((1:ℝ)/q)+if p=q then(N:ℝ)/p else 0:=by
 by_cases h:p=q
 ·subst q;have dY:∀n:ℕ,(if p∣n then(1:ℝ)else 0)*(if p∣n then(1:ℝ)else 0)=if p∣n then(1:ℝ)else 0:=by intro n;split_ifs<;>norm_num
  simp_rw[dY];rw[Ϙ];simp only[ite_true];have hb:((N/p:ℕ):ℝ)≤(N:ℝ)/p:=cy;have lC:0≤(N:ℝ)*((1:ℝ)/p)*((1:ℝ)/p):=by positivity
  linarith
 ·have hc:û p q:=(gP hp hq).2 h;have dY:∀n:ℕ,(if p∣n then(1:ℝ)else 0)*(if q∣n then(1:ℝ)else 0)=if p*q∣n then(1:ℝ)else 0:=by intro n;have hd:p*q∣n↔p∣n∧q∣n:=⟨fun hn=>⟨nz (ϓ p q) hn,nz (jF q p) hn⟩,fun hn=>hc.mul_dvd_of_dvd_of_dvd hn.1 hn.2⟩;by_cases p6:p∣n<;>by_cases Cj:q∣n<;>simp[p6,Cj,hd]
  simp_rw[dY];rw[Ϙ,Α h,jG];calc((N/(p*q):ℕ):ℝ)≤(N:ℝ)/(p*q:ℕ):=cy
  _=(N:ℝ)*((1:ℝ)/p)*((1:ℝ)/q):=by push_cast;simp only[Ş,mul_inv_rev];ring
lemma bU(P:ý ℕ)(hP:∀p∈P,p.Prime)(N:ℕ):(∑n∈Â 1 N,Ġ P n^2)≤(N:ℝ)*(ć P^2+ć P):=by
 have fu:∀n:ℕ,Ġ P n^2=∑p∈P,∑q∈P,(if p∣n then(1:ℝ)else 0)*(if q∣n then(1:ℝ)else 0):=by intro n;rw[Ġ,pow_two,Ĵ]
 simp_rw[fu];rw[Ē];simp_rw[Ē (s:=Â 1 N)];calc(∑p∈P,∑q∈P,∑n∈Â 1 N,(if p∣n then(1:ℝ)else 0)*(if q∣n then(1:ℝ)else 0))≤∑p∈P,∑q∈P,((N:ℝ)*((1:ℝ)/p)*((1:ℝ)/q)+if p=q then(N:ℝ)/p else 0):=by exact Í fun p hp=>Í fun q hq=>c5 N p q (hP p hp) (hP q hq)
 _=(N:ℝ)*(ć P^2+ć P):=by
  simp_rw[ħ];have hd:∀p∈P,(∑q∈P,if p=q then(N:ℝ)/p else 0)=(N:ℝ)/p:=by intro p hp;simp[hp]
  rw[Ç rfl (fun p hp=>hd p hp)];have iI:(∑p∈P,∑q∈P,(N:ℝ)*((1:ℝ)/p)*((1:ℝ)/q))=(N:ℝ)*ć P^2:=by rw[←Ĵ,←Õ];unfold ć;ring
  have qg:(∑p∈P,(N:ℝ)/p)=(N:ℝ)*ć P:=by unfold ć;rw[Õ];exact Ç rfl fun p _=>by ring
  rw[iI,qg];ring
lemma dl(P:ý ℕ)(hP:∀p∈P,p.Prime)(N:ℕ):(∑n∈Â 1 N,(Ġ P n-ć P)^2)≤(N:ℝ)*ć P+2*ć P*P.card:=by
 have h1:=c3 P N;have h2:=bU P hP N;have hA:=bM P;have fu:(∑n∈Â 1 N,(Ġ P n-ć P)^2)=(∑n∈Â 1 N,Ġ P n^2)-2*ć P*(∑n∈Â 1 N,Ġ P n)+(N:ℝ)*ć P^2:=by simp_rw[sub_sq];rw[ħ,ĝ];simp only[Ą,aO,Δ,ě];congr 2;rw[Õ];exact Ç rfl fun n _=>by ring
 rw[fu];nlinarith[Ĉ hA (ţ.mpr h1)]
open Finset
lemma c9(z:ℂ)(hz:‖z‖=1)(n:ℕ):‖∑k∈Ñ n,z^k‖*‖z-1‖≤2:=by
 rw[←í,geom_sum_mul];calc‖z^n-1‖≤‖z^n‖+‖(1:ℂ)‖:=ň _ _
 _=2:=by rw[norm_pow,hz,gZ,jI];norm_num
lemma bs(z:ℂ)(hz:‖z‖=1)(η:ℝ)(nt:0<η)(lz:η≤‖z-1‖)(n:ℕ):‖∑k∈Ñ n,z^k‖≤2/η:=by
 apply(Ă nt).2;calc‖∑k∈Ñ n,z^k‖*η≤‖∑k∈Ñ n,z^k‖*‖z-1‖:=by gcongr
 _≤2:=c9 z hz n
lemma eT(z:ℂ)(hz:‖z‖=1)(η L:ℝ)(nt:0<η)(hL:0≤L)(lz:η≤‖z-1‖)(c:ℕ→ℂ)(hc:∀n,‖c n‖≤1)(om:∀n,‖c (n+1)-c n‖≤L)(n:ℕ):‖∑k∈Ñ n,c k*z^k‖≤(2/η)*(1+n*L):=by
 have he:=Finset.sum_range_by_parts c (fun k=>z^k) n;simp only[Ĺ]at he;rw[he];refine(ň _ _).trans ?_;have yw:‖c (n-1)*∑k∈Ñ n,z^k‖≤2/η:=by
  rw[í];calc _≤1*(2/η):=by exact ŷ (hc _) (bs z hz η nt lz n) (Þ _) (by norm_num)
  _=_:=Ř _
 have wZ:‖∑k∈Ñ (n-1),(c (k+1)-c k)*∑j∈Ñ (k+1),z^j‖≤(n:ℝ)*(L*(2/η)):=by
  refine(Ĭ _ _).trans ?_;calc _≤∑k∈Ñ (n-1),L*(2/η):=by apply Í;intro k hk;rw[í];exact ŷ (om k) (bs z hz η nt lz (k+1)) (Þ _) hL
  _≤(n:ℝ)*(L*(2/η)):=by rw[Ą,ak,ě];gcongr;exact_mod_cast Nat.sub_le n 1
 linarith
lemma cq(x:ℝ):4*|x-(round x:ℝ)|≤‖Ã (2*Ð*Ì*x)-1‖:=by
 let k:=round x;have hk:|x-(k:ℝ)|≤1/2:=abs_sub_round x;have he:Ã (2*Ð*Ì*x)=Ã (Ì*((2*Ð*(x-(k:ℝ)):ℝ):ℂ)):=by
  have hs:(2*Ð*Ì*(x:ℂ))=Ì*((2*Ð*(x-(k:ℝ)):ℝ):ℂ)+(k:ℂ)*(2*Ð*Ì):=by push_cast;ring
  rw[hs,Ď,go,ł]
 rw[he,Complex.norm_exp_I_mul_ofReal_sub_one];have pu:0<Ð:=fd;have yP:|Ð*(x-(k:ℝ))|≤Ð/2:=by rw[Ÿ,ĸ pu];nlinarith
 have hs:=Real.mul_abs_le_abs_sin yP;rw[show 2*Ð*(x-(k:ℝ))/2=Ð*(x-(k:ℝ))by ring];simp only[ģ,Ÿ,é (show(0:ℝ)≤2 by norm_num)];rw[Ÿ,ĸ pu]at hs;have hh:2/Ð*(Ð*|x-(k:ℝ)|)=2*|x-(k:ℝ)|:=by field_simp
 rw[hh]at hs;change 4*|x-(k:ℝ)|≤_;linarith
lemma cp(α:ℝ)(a d:ℤ)(q:ℕ)(ck:ii a q=1)(hd:d≠0)(iK:2*d.natAbs≤q)(sa:|(q:ℝ)*α-a|≤1/q):2/(q:ℝ)≤‖Ã (2*Ð*Ì*(α*d:ℝ))-1‖:=by
 have rC:0<d.natAbs:=tP.2 hd;have hq:0<q:=by omega
 have pt:(0:ℝ)<q:=by exact_mod_cast hq
 let k:ℤ:=round (α*(d:ℝ));have kv:d*a-k*(q:ℤ)≠0:=by
  intro he;have Ck:(q:ℤ)∣d*a:=by refine⟨k,?_⟩;linarith
  have C9:(q:ℤ)∣d:=Int.dvd_of_dvd_mul_left_of_gcd_one Ck (by simpa[Int.gcd_comm]using ck);have eF:=Int.natAbs_le_of_dvd_ne_zero C9 hd;simp only[Int.natAbs_natCast]at eF;omega
 have Cu:(1:ℝ)≤|(d:ℝ)*a-k*q|:=by exact_mod_cast Int.one_le_abs kv
 have vJ:|(d:ℝ)|≤(q:ℝ)/2:=by
  have hh:2*(d.natAbs:ℝ)≤q:=by exact_mod_cast iK
  have vR:(d.natAbs:ℝ)=|(d:ℝ)|:=by rw[←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw[vR]at hh;linarith
 have C3:|(d:ℝ)| *|(q:ℝ)*α-a|≤1/2:=by
  calc _≤((q:ℝ)/2)*(1/q):=by gcongr
  _=1/2:=by field_simp
 have dY:(d:ℝ)*a-k*q=(q:ℝ)*(α*d-k)-d*(q*α-a):=by ring
 have nP:|(d:ℝ)*a-k*q|≤(q:ℝ)*|α*d-k|+|(d:ℝ)| *|(q:ℝ)*α-a|:=by
  rw[dY];calc _≤|(q:ℝ)*(α*d-k)|+|(d:ℝ)*((q:ℝ)*α-a)|:=pk _ _
  _=_:=by rw[Ÿ,Ÿ,ĸ pt]
 have vO:2/(q:ℝ)≤4*|α*d-k|:=by apply(Đ pt).2;nlinarith
 exact vO.trans (cq (α*d))
lemma cd(b:ℕ→ℂ)(L:ℝ)(dr:∀n,‖b (n+1)-b n‖≤L)(n k:ℕ):‖b (n+k)-b n‖≤(k:ℝ)*L:=by
 induction k with
 |zero=>simp
 |succ k ih=>
  have he:b (n+(k+1))-b n=(b (n+k+1)-b (n+k))+(b (n+k)-b n):=by simp only[Nat.add_assoc];ring
  rw[he];calc _≤‖b (n+k+1)-b (n+k)‖+‖b (n+k)-b n‖:=al _ _
  _≤L+(k:ℝ)*L:=Ĳ (dr _) ih
  _=((k+1:ℕ):ℝ)*L:=by push_cast;ring
lemma cf(b:ℕ→ℂ)(L:ℝ)(hL:0≤L)(hb:∀n,‖b n‖≤1)(dr:∀n,‖b (n+1)-b n‖≤L)(p r m:ℕ):‖b (p*(m+1))*au (b (r*(m+1)))-b (p*m)*au (b (r*m))‖≤((p:ℝ)+r)*L:=by
 have he:b (p*(m+1))*au (b (r*(m+1)))-b (p*m)*au (b (r*m))=(b (p*(m+1))-b (p*m))*au (b (r*(m+1)))+b (p*m)*au (b (r*(m+1))-b (r*m)):=by rw[star_sub];ring
 rw[he];refine(al _ _).trans ?_;simp only[í,ny];have hp:=cd b L dr (p*m) p;have hr:=cd b L dr (r*m) r;have hp:‖b (p*(m+1))-b (p*m)‖≤(p:ℝ)*L:=by simpa[xv]using hp
 have hr:‖b (r*(m+1))-b (r*m)‖≤(r:ℝ)*L:=by simpa[xv]using hr
 have h1:‖b (p*(m+1))-b (p*m)‖*‖b (r*(m+1))‖≤(p:ℝ)*L:=by
  calc _≤((p:ℝ)*L)*1:=ŷ hp (hb _) (Þ _) (by positivity)
  _=_:=ł _
 have h2:‖b (p*m)‖*‖b (r*(m+1))-b (r*m)‖≤(r:ℝ)*L:=by
  calc _≤1*((r:ℝ)*L):=ŷ (hb _) hr (Þ _) (by norm_num)
  _=_:=Ř _
 nlinarith
open Finset
lemma dz(z:ℂ)(hz:‖z‖=1)(η L:ℝ)(nt:0<η)(hL:0≤L)(lz:η≤‖z-1‖)(c:ℕ→ℂ)(hc:∀n,‖c n‖≤1)(om:∀n,‖c (n+1)-c n‖≤L)(n:ℕ):‖∑k∈Icc 1 n,c k*z^k‖≤(2/η)*(1+n*L):=by
 have ly:(∑m∈Icc 1 n,c m*z^m)=z*∑k∈Ñ n,c (k+1)*z^k:=by
  rw[Õ];apply ay (fun m:ℕ=>m-1) (fun k=>k+1);·intro m hm;simp only[Ä,ĕ]at hm⊢;omega
  ·intro k hk;simp only[Ä,ĕ]at hk⊢;omega
  ·intro m hm;simp only[Ä]at hm;omega
  ·intro k hk;omega
  ·intro m hm;have jP:=(Ä.1 hm).1;have he:m-1+1=m:=by omega
   have hp:z^m=z^(m-1)*z:=by
    calc z^m=z^(m-1+1):=eV (fun j=>z^j) he.symm
    _=_:=cL z (m-1)
   rw[hp,he];ring
 rw[ly,í,hz,Ř];exact eT z hz η L nt hL lz (fun k=>c (k+1)) (fun k=>hc (k+1)) (fun k=>om (k+1)) n
lemma bT(b:ℕ→ℂ)(L:ℝ)(hL:0≤L)(hb:∀n,‖b n‖≤1)(dr:∀n,‖b (n+1)-b n‖≤L)(α:ℝ)(a:ℤ)(q N p r R:ℕ)(ck:ii a q=1)(tS:p≠r)(u0:p≤R)(Al:r≤R)(hq:2*R≤q)(eG:|(q:ℝ)*α-a|≤1/q):‖∑m∈Icc 1 N,(Ã (2*Ð*Ì*α*((p*m:ℕ):ℂ))*b (p*m))*au (Ã (2*Ð*Ì*α*((r*m:ℕ):ℂ))*b (r*m))‖≤(q:ℝ)*(1+2*(N:ℝ)*R*L):=by
 let d:ℤ:=(p:ℤ)-r;have hd:d≠0:=by
  dsimp[d];intro he;have:p=r:=by exact_mod_cast sub_eq_zero.mp he
  exact tS this
 have Fu:d.natAbs≤R:=by simpa[d]using Int.natAbs_coe_sub_coe_le_of_le u0 Al
 have uS:0<q:=by have:=tP.2 hd;omega
 have pt:(0:ℝ)<q:=by exact_mod_cast uS
 let z:ℂ:=Ã (2*Ð*Ì*((α*d:ℝ):ℂ));have hz:‖z‖=1:=by dsimp[z];rw[show(2*Ð*Ì*((α*d:ℝ):ℂ))=(((2*Ð*(α*d):ℝ)):ℂ)*Ì by push_cast;ring];exact ø _
 have lz:2/(q:ℝ)≤‖z-1‖:=cp α a d q ck hd (by omega) eG;let c:ℕ→ℂ:=fun m=>b (p*m)*au (b (r*m));have hc:∀m,‖c m‖≤1:=by intro m;simp only[c,í,ny];nlinarith[hb (p*m),hb (r*m),Þ (b (p*m)),Þ (b (r*m))]
 have om:∀m,‖c (m+1)-c m‖≤2*(R:ℝ)*L:=by
  intro m;refine(cf b L hL hb dr p r m).trans ?_;have Fi:(p:ℝ)≤R:=by exact_mod_cast u0
  have Fa:(r:ℝ)≤R:=by exact_mod_cast Al
  have:=æ (show(p:ℝ)+r≤2*R by linarith) hL;exact this
 have lD:∀m:ℕ,Ã (2*Ð*Ì*α*((p*m:ℕ):ℂ))*au (Ã (2*Ð*Ì*α*((r*m:ℕ):ℂ)))=z^m:=by intro m;simp only[z,d,bE];rw[←ax,←Ď,←Complex.exp_nat_mul];congr 1;push_cast;simp only[ϒ,map_ofNat,ĩ,bd,lc];ring
 have he:(∑m∈Icc 1 N,(Ã (2*Ð*Ì*α*((p*m:ℕ):ℂ))*b (p*m))*au (Ã (2*Ð*Ì*α*((r*m:ℕ):ℂ))*b (r*m)))=∑m∈Icc 1 N,c m*z^m:=by apply Ç rfl;intro m hm;rw[wL,←lD m];dsimp[c];ring
 rw[he];have hh:=dz z hz (2/q) (2*(R:ℝ)*L) (by positivity) (by positivity) lz c hc om N;have xP:(2:ℝ)/(2/q)=q:=by field_simp
 rw[xP]at hh;convert hh using 1<;>ring
open Finset
lemma dU(s:ý ℕ)(F:ℕ→ℂ):‖∑n∈s,F n‖^2≤ s.card*∑n∈s,‖F n‖^2:=by have h:=Ĭ s F;have h2:=ee (s:=s) (f:=fun n=>‖F n‖);exact(Ö (Þ _) h 2).trans h2
lemma dM(z:ℂ):‖z‖^2=(z*au z).re:=by rw[bE,Ϣ,ŉ,gm]
lemma dm(z:ℂ):z*au z=(‖z‖^2:ℝ):=by rw[bE,Ϣ,ŉ]
lemma g5(N p:ℕ)(hp:0<p)(F:ℕ→ℂ)(hs:∀n,N<n→F n=0):(∑n∈(Icc 1 N).filter (fun n=>p∣n),F n)=∑m∈Icc 1 N,F (p*m):=by
 have sl:(∑n∈(Icc 1 N).filter (fun n=>p∣n),F n)=∑m∈Icc 1 (N/p),F (p*m):=by
  apply ay (fun n:ℕ=>n/p) (fun m:ℕ=>p*m)
  ·intro n hn;simp only[Å,Ä]at hn⊢;refine⟨?_,Χ hn.1.2⟩;have w4:n≠0:=by omega
   have eF:p≤n:=ś hn.1.1 hn.2;exact(Ž hp).2 (by simpa using eF)
  ·intro m hm;simp only[Å,Ä]at hm⊢;refine⟨⟨by nlinarith,?_⟩,ϓ _ _⟩;have:=(Ž hp).1 hm.2;nlinarith
  ·intro n hn;exact đ (Å.1 hn).2
  ·intro m hm;exact be m hp
  ·intro n hn;rw[đ (Å.1 hn).2]
 rw[sl];apply dg;·intro m hm;exact Ä.2 ⟨(Ä.1 hm).1,(Ä.1 hm).2.trans (ο N p)⟩
 ·intro m hm n9;apply hs;have fv:N/p< m:=by simp only[Ä]at hm n9;omega
  have h:=(bQ hp).1 fv;nlinarith
lemma bl(P:ý ℕ)(hP:∀p∈P,p.Prime)(N:ℕ)(g a:ℕ→ℂ)(aX:∀m n,g (m*n)=g m*g n)(hs:∀n,N<n→a n=0):(∑n∈Icc 1 N,(Ġ P n:ℂ)*(g n*a n))=∑m∈Icc 1 N,g m*∑p∈P,g p*a (p*m):=by
 unfold Ġ;simp only[fK,apply_ite,fM,e8];simp_rw[Ζ];rw[Ē];have he:∀p∈P,(∑n∈Icc 1 N,(if p∣n then(1:ℂ)else 0)*(g n*a n))=∑m∈Icc 1 N,g m*(g p*a (p*m)):=by intro p hp;simp only[ite_mul,Ř,eX];rw[←Č];rw[g5 N p (hP p hp).pos (fun n=>g n*a n) (by intro n hn;rw[hs n hn,aa])];apply Ç rfl;intro m hm;rw[aX];ring
 rw[Ç rfl he,Ē];apply Ç rfl;intro m hm;rw[Õ]
lemma ec(N p:ℕ)(hp:0<p)(a:ℕ→ℂ)(ha:∀n,‖a n‖≤1)(hs:∀n,N<n→a n=0):‖∑m∈Icc 1 N,a (p*m)*au (a (p*m))‖≤(N:ℝ)/p:=by
 simp_rw[dm];rw[←fK,Û,ģ,é (ï fun m hm=>Ú _)];have he:(∑m∈Icc 1 N,‖a (p*m)‖^2)=∑m∈Icc 1 (N/p),‖a (p*m)‖^2:=by
  symm;apply dg;·intro m hm;exact Ä.2 ⟨(Ä.1 hm).1,(Ä.1 hm).2.trans (ο N p)⟩
  ·intro m hm n9;have fv:N/p< m:=by simp only[Ä]at hm n9;omega
   have vZ:N<p*m:=by have:=(bQ hp).1 fv;nlinarith
   simp[hs _ vZ]
 rw[he];calc _≤∑m∈Icc 1 (N/p),(1:ℝ):=by apply Í;intro m hm;have hn:=ha (p*m);nlinarith[Þ (a (p*m))]
 _=((N/p:ℕ):ℝ):=by simp
 _≤(N:ℝ)/p:=cy
lemma dk(P:ý ℕ)(hP:∀p∈P,p.Prime)(N:ℕ)(g a:ℕ→ℂ)(hg:∀n,‖g n‖≤1)(ha:∀n,‖a n‖≤1)(hs:∀n,N<n→a n=0)(B:ℝ)(hB:0≤B)(kW:∀p∈P,∀r∈P,p≠r→‖∑m∈Icc 1 N,a (p*m)*au (a (r*m))‖≤B):(∑m∈Icc 1 N,‖∑p∈P,g p*a (p*m)‖^2)≤(N:ℝ)*ć P+(P.card:ℝ)^2*B:=by
 have he:∀m,‖∑p∈P,g p*a (p*m)‖^2=∑p∈P,∑r∈P,((g p*au (g r))*(a (p*m)*au (a (r*m)))).re:=by intro m;rw[dM,z0,Ĵ,cz];apply Ç rfl;intro p hp;rw[cz];apply Ç rfl;intro r hr;rw[wL];congr 1;ring
 simp_rw[he];rw[Ē];simp_rw[Ē (s:=Icc 1 N)];have a9:∀p∈P,∀r∈P,(∑m∈Icc 1 N,((g p*au (g r))*(a (p*m)*au (a (r*m)))).re)≤(if p=r then(N:ℝ)/p else 0)+B:=by
  intro p hp r hr;rw[←cz,←Õ];have s6:‖g p*au (g r)‖≤1:=by rw[í,ny];nlinarith[hg p,hg r,Þ (g p),Þ (g r)]
  have hh:((g p*au (g r))*∑m∈Icc 1 N,a (p*m)*au (a (r*m))).re≤‖∑m∈Icc 1 N,a (p*m)*au (a (r*m))‖:=by refine(ml _).trans ?_;rw[í];simpa using æ s6 (Þ (∑m∈Icc 1 N,a (p*m)*au (a (r*m))))
  by_cases tS:p=r;·subst r;simp only[ite_true];exact hh.trans ((ec N p (hP p hp).pos a ha hs).trans (by linarith))
  ·simp only[Α tS,zero_add];exact hh.trans (kW p hp r hr tS)
 calc _≤∑p∈P,∑r∈P,((if p=r then(N:ℝ)/p else 0)+B):=Í fun p hp=>Í fun r hr=>a9 p hp r hr
 _=(N:ℝ)*ć P+(P.card:ℝ)^2*B:=by
  simp_rw[ħ];have hd:∀p∈P,(∑r∈P,if p=r then(N:ℝ)/p else 0)=(N:ℝ)/p:=by intro p hp;simp[hp]
  rw[Ç rfl hd];simp only[Ą,ě];unfold ć;rw[Õ];congr 1;·exact Ç rfl fun p hp=>by ring
  ·ring
lemma ho(P:ý ℕ)(hP:∀p∈P,p.Prime)(N:ℕ)(g a:ℕ→ℂ)(aX:∀m n,g (m*n)=g m*g n)(hg:∀n,‖g n‖≤1)(ha:∀n,‖a n‖≤1)(hs:∀n,N<n→a n=0)(B δ:ℝ)(hB:0≤B)(dp:0<δ)(kW:∀p∈P,∀r∈P,p≠r→‖∑m∈Icc 1 N,a (p*m)*au (a (r*m))‖≤B)(hN:2*P.card≤N)(wE:(P.card:ℝ)^2*B≤(N:ℝ)*ć P)(hA:8≤δ^2*ć P):‖∑n∈Icc 1 N,g n*a n‖≤δ*N:=by
 let A:=ć P;have zP:0<A:=by
  have p_:=bM P;dsimp[A];by_contra hc;have hh:ć P=0:=by linarith
  rw[hh,aa]at hA;norm_num at hA
 let S:ℂ:=∑n∈Icc 1 N,g n*a n;let T:ℂ:=∑n∈Icc 1 N,(Ġ P n:ℂ)*(g n*a n);let E:ℂ:=∑n∈Icc 1 N,((A-Ġ P n:ℝ):ℂ)*(g n*a n);have mX:(A:ℂ)*S=T+E:=by dsimp[S,T,E];rw[Õ,←ħ];apply Ç rfl;intro n hn;push_cast;ring
 have hT:‖T‖^2≤2*(N:ℝ)^2*A:=by
  dsimp[T];rw[bl P hP N g a aX hs];refine(dU _ _).trans ?_;simp only[aO,Δ];have yg:=dk P hP N g a hg ha hs B hB kW;have a9:∀m∈Icc 1 N,‖g m*∑p∈P,g p*a (p*m)‖^2≤‖∑p∈P,g p*a (p*m)‖^2:=by intro m hm;rw[í];apply Ö (by positivity);simpa using æ (hg m) (Þ (∑p∈P,g p*a (p*m)))
  have hh:=Í a9;dsimp[A];nlinarith[Ĉ (Ğ N:(0:ℝ)≤N) (ţ.mpr hh),Ĉ (Ğ N:(0:ℝ)≤N) (ţ.mpr yg),Ĉ (Ğ N:(0:ℝ)≤N) (ţ.mpr wE)]
 have hE:‖E‖^2≤2*(N:ℝ)^2*A:=by
  dsimp[E];refine(dU _ _).trans ?_;simp only[aO,Δ];have a9:∀n∈Icc 1 N,‖((A-Ġ P n:ℝ):ℂ)*(g n*a n)‖^2≤(Ġ P n-A)^2:=by
   intro n hn;rw[í,Û,ģ,í];have CV:‖g n‖*‖a n‖≤1:=by nlinarith[hg n,ha n,Þ (g n),Þ (a n)]
   have hh:|A-Ġ P n| *(‖g n‖*‖a n‖)≤|A-Ġ P n|:=by simpa using É CV (ύ (A-Ġ P n))
   calc _≤|A-Ġ P n|^2:=Ö (by positivity) hh 2
   _=(Ġ P n-A)^2:=by rw[Ϫ];ring
  have hh:=Í a9;have hv:=dl P hP N;have DN:2*(P.card:ℝ)≤N:=by exact_mod_cast hN
  have p_:0≤(N:ℝ):=Ğ N;dsimp[A]at*;nlinarith[Ĉ p_ (ţ.mpr hh),Ĉ p_ (ţ.mpr hv),Ĉ (Ĉ p_ zP.le) (ţ.mpr DN)]
 have hS:A*‖S‖≤‖T‖+‖E‖:=by have hh:=al T E;rw[←mX,í,Û,ģ,ĸ zP]at hh;exact hh
 have DH:A^2*‖S‖^2≤8*(N:ℝ)^2*A:=by have E8:=Ö (by positivity:0≤A*‖S‖) hS 2;nlinarith[Ú (‖T‖-‖E‖)]
 have Ek:8≤δ^2*A:=hA;have iO:‖S‖^2≤(δ*N)^2:=by
  have hh:8*(N:ℝ)^2*A≤(δ*N)^2*A^2:=by have:=æ Ek (by positivity:0≤(N:ℝ)^2*A);nlinarith
  exact(mul_le_mul_iff_of_pos_right (bn zP)).1 (by nlinarith[DH,hh])
 exact(sq_le_sq₀ (Þ S) (by positivity)).1 iO
open Finset
lemma eK(F:ℕ→ℂ)(n H:ℕ):(∑j∈Â 1 H,F (n+j))=∑m∈Â (n+1) (n+H),F m:=by
 apply ay (fun j:ℕ=>n+j) (fun m:ℕ=>m-n);·intro j hj;simp only[Ä]at hj⊢;omega
 ·intro m hm;simp only[Ä]at hm⊢;omega
 ·intro j _;omega
 ·intro m hm;simp only[Ä]at hm;omega
 ·intro j _;rfl
lemma ce(w:ℕ→ℂ)(hw:∀n,‖w n‖≤1)(H m:ℕ)(hH:0<H):‖(∑n∈î (m+1-H) (m+1),w n)-(∑n∈î (m-H) m,w n)‖≤2:=by
 by_cases Bi:H≤ m
 ·have CB:m-H< m:=by omega
  have w7:m+1-H=(m-H)+1:=by omega
  rw[w7,ku (by omega:m-H+1≤ m),Finset.sum_eq_sum_Ico_succ_bot CB w];have dY:(∑n∈î (m-H+1) m,w n)+w m-(w (m-H)+∑n∈î (m-H+1) m,w n)=w m-w (m-H):=by ring
  rw[dY];exact(ň _ _).trans (by linarith[hw m,hw (m-H)])
 ·have h0:m-H=0:=by omega
  have h1:m+1-H=0:=by omega
  rw[h0,h1,ku (np m),add_sub_cancel_left];exact(hw m).trans (by norm_num)
lemma cI(F:ℕ→ℂ)(H Y:ℕ)(hH:0<H):∃b:ℕ→ℂ,b 0=0∧(∀n,2*Y+H<n→b n=0)∧(∀n,‖b n‖≤1)∧(∀n,‖b (n+1)-b n‖≤2/(H:ℝ))∧(∑n∈î Y (2*Y),‖∑j∈Â 1 H,F (n+j)‖)=(H:ℝ)*‖∑m∈Â 1 (2*Y+H),F m*b m‖:=by
 classical
  choose c hc yJ using fun n:ℕ=>Complex.exists_norm_eq_mul_self (∑j∈Â 1 H,F (n+j));let T:=î Y (2*Y);let w:ℕ→ℂ:=fun n=>if n∈T then c n else 0;let S:ℕ→ℂ:=fun m=>∑n∈î (m-H) m,w n;let b:ℕ→ℂ:=fun m=>(H:ℂ)⁻¹*S m;have t8:(0:ℝ)<H:=by exact_mod_cast hH
  have F6:(H:ℂ)≠0:=by exact_mod_cast hH.ne'
  have hw:∀n,‖w n‖≤1:=by intro n;dsimp[w];split_ifs<;>simp[hc]
  refine⟨b,?_,?_,?_,?_,?_⟩;·simp[b,S]
  ·intro m hm;have hS:S m=0:=by
    apply Ϯ;intro n hn;simp only[Ţ]at hn;have Cv:n∉T:=by simp only[T,Ţ];omega
    simp[w,Cv]
   simp[b,hS]
  ·intro m;have DI:‖S m‖≤((î (m-H) m).card:ℝ):=by
    calc‖S m‖≤∑n∈î (m-H) m,‖w n‖:=Ĭ _ _
    _≤∑n∈î (m-H) m,(1:ℝ):=Í fun n _=>hw n
    _=_:=by simp
   have ϐ:((î (m-H) m).card:ℝ)≤H:=by rw[ig];exact_mod_cast(show m-(m-H)≤H by omega)
   change‖(H:ℂ)⁻¹*S m‖≤1;rw[í,bp,ϖ];calc(H:ℝ)⁻¹*‖S m‖≤(H:ℝ)⁻¹*H:=by gcongr;exact DI.trans ϐ
   _=1:=inv_mul_cancel₀ t8.ne'
  ·intro m;change‖(H:ℂ)⁻¹*S (m+1)-(H:ℂ)⁻¹*S m‖≤2/(H:ℝ);rw[←li,í,bp,ϖ];calc(H:ℝ)⁻¹*‖S (m+1)-S m‖≤(H:ℝ)⁻¹*2:=by gcongr;exact ce w hw H m hH
   _=2/(H:ℝ):=by ring
  ·have oU:∀m:ℕ,S m=∑n∈T,if n< m∧m≤n+H then c n else 0:=by
    intro m;change(∑n∈î (m-H) m,if n∈T then c n else 0)=_;rw[←Č];have gz:(î (m-H) m).filter (fun n=>n∈T)=T.filter (fun n=>n< m∧m≤n+H):=by ext n;simp only[Å,Ţ,Nat.sub_le_iff_le_add];tauto
    rw[gz,Č]
   have ft:∀n∈T,(∑m∈Â 1 (2*Y+H),if n< m∧m≤n+H then F m*c n else 0)=c n*(∑j∈Â 1 H,F (n+j)):=by
    intro n hn;have w5:Y≤n∧n<2*Y:=by simpa[T]using hn
    rw[←Č];have gz:(Â 1 (2*Y+H)).filter (fun m=>n< m∧m≤n+H)=Â (n+1) (n+H):=by ext m;simp only[Å,Ä];omega
    rw[gz,←Ζ,←eK F n H];ring
   have dq:(H:ℂ)*(∑m∈Â 1 (2*Y+H),F m*b m)=((∑n∈T,‖∑j∈Â 1 H,F (n+j)‖:ℝ):ℂ):=by
    calc(H:ℂ)*(∑m∈Â 1 (2*Y+H),F m*b m)=∑m∈Â 1 (2*Y+H),F m*S m:=by rw[Õ];refine Ç rfl fun m _=>?_;dsimp[b];field_simp
    _=∑m∈Â 1 (2*Y+H),∑n∈T,if n< m∧m≤n+H then F m*c n else 0:=by simp_rw[oU,Õ,mul_ite,aa]
    _=∑n∈T,∑m∈Â 1 (2*Y+H),if n< m∧m≤n+H then F m*c n else 0:=Ē
    _=∑n∈T,c n*(∑j∈Â 1 H,F (n+j)):=Ç rfl ft
    _=((∑n∈T,‖∑j∈Â 1 H,F (n+j)‖:ℝ):ℂ):=by simp_rw[←yJ];simp
   have e':=eV norm dq;have mr:0≤∑n∈T,‖∑j∈Â 1 H,F (n+j)‖:=ï fun n _=>Þ _;rw[í,ϖ,Û,ģ,é mr]at e';exact e'.symm
lemma c4(g:ℕ→ℂ)(α:ℝ)(n H:ℕ):‖∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))‖=‖∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*((n+j:ℕ):ℂ))‖:=by
 have dY:(∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*((n+j:ℕ):ℂ)))=Ã (2*Ð*Ì*α*(n:ℂ))*(∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))):=by rw[Õ];refine Ç rfl fun j _=>?_;rw[ie,lj,Ď];ring
 have e':‖Ã (2*Ð*Ì*α*(n:ℂ))‖=1:=by rw[show 2*Ð*Ì*α*(n:ℂ)=(((2*Ð*α*n:ℝ):ℂ)*Ì)by push_cast;ring];exact ø _
 rw[dY,í,e',Ř]
lemma cJ(g:ℕ→ℂ)(α:ℝ)(H Y:ℕ)(hH:0<H):∃b:ℕ→ℂ,b 0=0∧(∀n,2*Y+H<n→b n=0)∧(∀n,‖b n‖≤1)∧(∀n,‖b (n+1)-b n‖≤2/(H:ℝ))∧(∑n∈î Y (2*Y),‖∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))‖)=(H:ℝ)*‖∑m∈Â 1 (2*Y+H),g m*Ã (2*Ð*Ì*α*(m:ℂ))*b m‖:=by obtain⟨b,AN,lQ,tc,lR,dY⟩:=cI (fun m=>g m*Ã (2*Ð*Ì*α*(m:ℂ))) H Y hH;refine⟨b,AN,lQ,tc,lR,?_⟩;rw[←dY];exact Ç rfl fun n _=>c4 g α n H
open Finset Filter
lemma dx(L:ℝ):∃P:ý ℕ,(∀p∈P,p.Prime)∧L<ć P:=by
 classical
  have iK:∃s:ý pn,L<∑p∈s,(1:ℝ)/(p:ℕ):=by
   by_contra h;have tb:∀s:ý pn,(∑p∈s,(1:ℝ)/(p:ℕ))≤L:=by intro s;exact le_of_not_gt (fun hs=>h ⟨s,hs⟩)
   exact By (summable_of_sum_le (fun p=>by positivity) tb)
  obtain⟨s,hs⟩:=iK;refine⟨s.image (fun p:pn=>(p:ℕ)),?_,?_⟩;·intro p hp;obtain⟨r,_,rfl⟩:=ż.mp hp;exact r.property
  ·unfold ć;rw[az];·exact hs
   ·intro p _ q _ hpq;exact Subtype.ext hpq
lemma dn(x:ℝ)(hx:1≤x):x≤x^(3/2:ℝ):=by
 calc x=x^(1:ℝ):=(ah x).symm
 _≤x^(3/2:ℝ):=ę hx (by norm_num)
lemma ev(A:ℝ)(hA:0<A)(k R:ℕ):∃bx:ℕ,∀H:ℕ,bx≤H→0<H∧1≤À H^(3/2:ℝ)∧(2*R:ℝ)≤À H^(3/2:ℝ)∧8*R*(k:ℝ)^2≤(À H^(3/2:ℝ))*A∧∃bY:ℕ,∀Y:ℕ,bY≤Y→H≤Y∧2*k≤2*Y+H∧2*H*(k:ℝ)^2≤((2*Y+H:ℕ):ℝ)*A:=by
 let T:ℝ:=max 1 (max (2*R:ℝ) (8*R*(k:ℝ)^2/A));have s0:∀ᶠH:ℕ in Ů,T≤À (H:ℝ)∧1≤H:=by have d9:∀ᶠx:ℝ in Ů,T≤À x:=ō.eventually (Ĩ T);exact(dA.eventually d9).and (Ĩ 1)
 obtain⟨bx,gW⟩:=Ψ.1 s0;refine⟨bx,fun H hH=>?_⟩;obtain⟨d9,mG⟩:=gW H hH;have rd:1≤T:=ö _ _;have B8:(2*R:ℝ)≤T:=(ö _ _).trans (ù _ _);have xU:8*R*(k:ℝ)^2/A≤T:=(ù _ _).trans (ù _ _);have rt:1≤À (H:ℝ):=rd.trans d9;have hW:=dn _ rt;refine⟨mG,rt.trans hW,B8.trans (d9.trans hW),?_,?_⟩;·exact(Đ hA).1 (xU.trans (d9.trans hW))
 ·let bY:=H+2*k+⌈2*(H:ℝ)*(k:ℝ)^2/A⌉₊+1;refine⟨bY,fun Y hY=>?_⟩;have Bj:H≤Y:=by dsimp[bY]at hY;omega
  have Fm:2*k≤Y:=by dsimp[bY]at hY;omega
  have s8:⌈2*(H:ℝ)*(k:ℝ)^2/A⌉₊≤Y:=by dsimp[bY]at hY;omega
  have vN:2*(H:ℝ)*(k:ℝ)^2/A≤Y:=Ŷ.1 s8;have ss:2*(H:ℝ)*(k:ℝ)^2≤(Y:ℝ)*A:=(Đ hA).1 vN;refine⟨Bj,by omega,?_⟩;calc 2*(H:ℝ)*(k:ℝ)^2≤(Y:ℝ)*A:=ss
  _≤((2*Y+H:ℕ):ℝ)*A:=by gcongr;exact_mod_cast(show Y≤2*Y+H by omega)
lemma b6(A W H N k R q:ℝ)(hA:0<A)(hW:0<W)(hH:0<H)(hN:0≤N)(hk:0≤k)(hR:0≤R)(hq:0≤q)(oQ:1≤W)(n2:q≤H/W)(iK:8*R*k^2≤W*A)(Ai:2*H*k^2≤N*A):k^2*(q*(1+4*N*R/H))≤N*A:=by
 have Fd:q≤H:=n2.trans (qX hH.le oQ);have n0:q*W≤H:=(Ă hW).1 n2;have x4:q/H≤1/W:=by apply(ä hH hW).2;simpa using n0
 have iI:4*N*R*k^2/W≤N*A/2:=by apply(Đ hW).2;have hh:=É iK hN;nlinarith
 calc k^2*(q*(1+4*N*R/H))=k^2*q+(4*N*R*k^2)*(q/H):=by ring
 _≤k^2*H+(4*N*R*k^2)*(1/W):=by gcongr
 _≤N*A/2+N*A/2:=by
  apply Ĳ;·nlinarith
  ·simpa only[Ş,Ř]using iI
 _=N*A:=by ring
open Finset
lemma d7:∀ε:ℝ,0<ε→∃bx:ℕ,∀H:ℕ,bx≤H→∃bY:ℕ,∀Y:ℕ,bY≤Y→∀g:ℕ→ℂ,g 1=1→(∀m n:ℕ,g (m*n)=g m*g n)→(∀n:ℕ,‖g n‖≤1)→∀(α:ℝ)(a:ℤ)(q:ℕ),ii a q=1→À H^(3/2:ℝ)<q→(q:ℝ)≤H/À H^(3/2:ℝ)→|(q:ℝ)*α-a|≤À H^(3/2:ℝ)/H→(∑n∈î Y (2*Y),‖∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))‖)≤ε*H*Y:=by
 intro ε nu;let δ:ℝ:=ε/3;have dp:0<δ:=by dsimp[δ];positivity
 obtain⟨P,hP,rp⟩:=dx (8/δ^2);have rX:0<ć P:=qS (by positivity) rp;have hA:8≤δ^2*ć P:=by have hh:=(cD (bn dp)).1 rp;nlinarith
 let R:ℕ:=P.sup id;have u0:∀p∈P,p≤R:=by intro p hp;exact q7 (f:=id) hp
 obtain⟨bx,gW⟩:=ev (ć P) rX P.card R;refine⟨bx,fun H hH=>?_⟩;obtain⟨f',oQ,DD,DE,bY,oJ⟩:=gW H hH;refine⟨bY,fun Y hY g EG aX hg α a q ck uT uV eG=>?_⟩;obtain⟨Bj,tq,fv⟩:=oJ Y hY;let N:ℕ:=2*Y+H;let W:ℝ:=À H^(3/2:ℝ);have t8:(0:ℝ)<H:=by exact_mod_cast f'
 have f9:0<W:=ă zero_lt_one oQ;have pt:(0:ℝ)<q:=f9.trans uT;have Cl:2*R≤q:=by have hh:(2*R:ℝ)≤q:=DD.trans uT.le;exact_mod_cast hh
 have n0:(q:ℝ)*W≤H:=(Ă f9).1 uV;have vB:W/(H:ℝ)≤1/q:=by apply(ä t8 pt).2;simpa[Ϛ]using n0
 have oE:|(q:ℝ)*α-a|≤1/q:=eG.trans vB;obtain⟨b,EH,lQ,hb,lR,vI⟩:=cJ g α H Y f';let u:ℕ→ℂ:=fun n=>Ã (2*Ð*Ì*α*(n:ℂ))*b n;have lD:∀n:ℕ,‖Ã (2*Ð*Ì*α*(n:ℂ))‖=1:=by intro n;rw[show 2*Ð*Ì*α*(n:ℂ)=(((2*Ð*α*n:ℝ):ℂ)*Ì)by push_cast;ring];exact ø _
 have hu:∀n,‖u n‖≤1:=by intro n;dsimp[u];rw[í,lD n,Ř];exact hb n
 have sc:∀n,N<n→u n=0:=by intro n hn;simp[u,lQ n hn]
 let B:ℝ:=(q:ℝ)*(1+4*(N:ℝ)*R/H);have hB:0≤B:=by dsimp[B];positivity
 have kW:∀p∈P,∀r∈P,p≠r→‖∑m∈Â 1 N,u (p*m)*au (u (r*m))‖≤B:=by intro p hp r hr tS;have hh:=bT b (2/(H:ℝ)) (by positivity) hb lR α a q N p r R ck tS (u0 p hp) (u0 r hr) Cl oE;change _≤(q:ℝ)*(1+4*(N:ℝ)*R/H);convert hh using 1<;>ring
 have wE:(P.card:ℝ)^2*B≤(N:ℝ)*ć P:=by exact b6 (ć P) W H N P.card R q rX f9 t8 (by positivity) (by positivity) (by positivity) (by positivity) oQ uV DE fv
 have hK:=ho P hP N g u aX hg hu sc B δ hB dp kW tq wE hA;have D0:‖∑m∈Â 1 N,g m*Ã (2*Ð*Ì*α*(m:ℂ))*b m‖≤δ*N:=by simpa[u,bG]using hK
 have qJ:(N:ℝ)≤3*Y:=by dsimp[N];exact_mod_cast(show 2*Y+H≤3*Y by omega)
 have xI:δ*(N:ℝ)≤ε*Y:=by
  calc δ*(N:ℝ)≤δ*(3*Y):=É qJ dp.le
  _=ε*Y:=by dsimp[δ];ring
 calc(∑n∈î Y (2*Y),‖∑j∈Â 1 H,g (n+j)*Ã (2*Ð*Ì*α*(j:ℂ))‖)=(H:ℝ)*‖∑m∈Â 1 N,g m*Ã (2*Ð*Ì*α*(m:ℂ))*b m‖:=vI
 _≤(H:ℝ)*(δ*N):=É D0 t8.le
 _≤(H:ℝ)*(ε*Y):=É xI t8.le
 _=ε*H*Y:=by ring
lemma sol_L02:o':=by exact d7
end
section
open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt Classical
lemma es(ab:ℕ→ℝ)(nY:∀k:ℕ,ab k=(k:ℝ)*log (k:ℝ)-(k:ℝ))(k:ℕ)(hk:1≤k):ab k-ab (k-1)≤log (k:ℝ):=by
 rcases gL hk with rfl|sP;·simp[nY]
 ·have nv:(1:ℝ)≤(k-1:ℕ):=by exact_mod_cast(show 1≤k-1 by omega)
  have c6:(0:ℝ)<(k:ℝ):=by positivity
  have f6:(0:ℝ)<((k-1:ℕ):ℝ):=by positivity
  have fb:((k-1:ℕ):ℝ)=(k:ℝ)-1:=by rw[Ϗ (by omega:1≤k),bC]
  have d9:log ((k:ℝ)/((k-1:ℕ):ℝ))≤(k:ℝ)/((k-1:ℕ):ℝ)-1:=Ù (dD c6 f6);have aX:((k-1:ℕ):ℝ)*log ((k:ℝ)/((k-1:ℕ):ℝ))≤1:=by
   have h1:=É d9 f6.le;have h2:((k-1:ℕ):ℝ)*((k:ℝ)/((k-1:ℕ):ℝ)-1)=1:=by field_simp[f6.ne'];linarith[fb]
   linarith
  rw[ĳ c6.ne' f6.ne']at aX;simp only[nY];rw[fb]at aX⊢;linarith
lemma er(ab:ℕ→ℝ)(nY:∀k:ℕ,ab k=(k:ℝ)*log (k:ℝ)-(k:ℝ))(k:ℕ)(hk:1≤k):log (k:ℝ)≤ab (k+1)-ab k:=by
 have c6:(0:ℝ)<(k:ℝ):=by positivity
 have f5:(0:ℝ)<((k+1:ℕ):ℝ):=by positivity
 have d9:log ((k:ℝ)/((k+1:ℕ):ℝ))≤(k:ℝ)/((k+1:ℕ):ℝ)-1:=Ù (dD c6 f5);have aX:((k+1:ℕ):ℝ)*log ((k:ℝ)/((k+1:ℕ):ℝ))≤-1:=by
  have h1:=É d9 f5.le;have h2:((k+1:ℕ):ℝ)*((k:ℝ)/((k+1:ℕ):ℝ)-1)=-1:=by field_simp[f5.ne'];push_cast;ring
  linarith
 rw[ĳ c6.ne' f5.ne']at aX;simp only[nY];push_cast at aX⊢;linarith
lemma fj(N:ℕ)(hN:1≤N):(N:ℝ)*log (N:ℝ)-(N:ℝ)≤∑n∈Icc 1 N,log (n:ℝ)∧∑n∈Icc 1 N,log (n:ℝ)≤(N:ℝ)*log (N:ℝ)-(N:ℝ)+log (N:ℝ)+2:=by
 obtain⟨ab,nY⟩:∃s:ℕ→ℝ,∀k:ℕ,s k=(k:ℝ)*log (k:ℝ)-(k:ℝ):=⟨_,fun _=>rfl⟩;have sJ:∑n∈Icc 1 N,(ab n-ab (n-1))≤∑n∈Icc 1 N,log (n:ℝ):=Í fun k hk=>es ab nY k (Ä.mp hk).1;have mz:∑n∈Icc 1 N,log (n:ℝ)≤∑n∈Icc 1 N,(ab (n+1)-ab n):=Í fun k hk=>er ab nY k (Ä.mp hk).1;have mT:∀M:ℕ,∑n∈Icc 1 M,(ab n-ab (n-1))=ab M-ab 0:=by
  intro M;induction M with
  |zero=>simp
  |succ m ih=>
   have gF:Icc 1 (m+1)=insert (m+1) (Icc 1 m):=by ext k;simp only[Ä,ı];omega
   rw[gF,Š (by simp only[Ä];omega),ih];simp only[Δ];ring
 have mS:∀M:ℕ,∑n∈Icc 1 M,(ab (n+1)-ab n)=ab (M+1)-ab 1:=by
  intro M;induction M with
  |zero=>simp
  |succ m ih=>
   have gF:Icc 1 (m+1)=insert (m+1) (Icc 1 m):=by ext k;simp only[Ä,ı];omega
   rw[gF,Š (by simp only[Ä];omega),ih];ring
 have uD:=mT N;have uC:=mS N;have xo:ab 0=0:=by simp[nY]
 have D':ab 1=-1:=by simp[nY]
 constructor;·rw[uD,xo,qO]at sJ;rw[←nY];exact sJ
 ·rw[uC,D']at mz;have co:(0:ℝ)<(N:ℝ):=by positivity
  have m4:log ((N:ℝ)+1)-log (N:ℝ)≤1/(N:ℝ):=by
   rw[←ĳ (by positivity) co.ne'];have:=Ù (dD (by positivity:(0:ℝ)<(N:ℝ)+1) co);have m9:((N:ℝ)+1)/(N:ℝ)-1=1/(N:ℝ):=by field_simp[co.ne'];ring
   linarith
  have zl:(N:ℝ)*(log ((N:ℝ)+1)-log (N:ℝ))≤1:=by have:=É m4 co.le;rwa[mul_one_div_cancel co.ne']at this
  have Gb:(1:ℝ)/(N:ℝ)≤1:=by rw[Ō co];exact_mod_cast hN
  simp only[nY]at mz;push_cast at mz;nlinarith
lemma ao(N:ℕ):∑n∈Icc 1 N,log (n:ℝ)=∑d∈Icc 1 N,Λ d*((N/d:ℕ):ℝ):=by
 have h1:∑n∈Icc 1 N,log (n:ℝ)=∑n∈Icc 1 N,∑d∈Icc 1 N,if d∣n then Λ d else 0:=by
  refine Ç rfl fun n hn=>?_;have lE:0<n:=(Ä.mp hn).1;have u3:n≤N:=(Ä.mp hn).2;rw[←pN,←Č];refine Ç ?_ fun _ _=>rfl;ext d;simp only[Β,Å,Ä];constructor;·rintro⟨vK,-⟩;exact⟨⟨av vK lE,Ò (ś lE vK) u3⟩,vK⟩
  ·rintro⟨-,vK⟩;exact⟨vK,lE.ne'⟩
 rw[h1,Ē];refine Ç rfl fun d hd=>?_;rw[←Č,Ą,ě,Ϛ];congr 1;norm_cast;have cj:0<d:=(Ä.mp hd).1;have ϐ:((Icc 1 N).filter (fun n=>d∣n)).card=N/d:=by
  have te:((Icc 1 N).filter (fun n=>d∣n))=(Icc 1 (N/d)).image (fun k=>d*k):=by
   ext n;simp only[Å,Ä,ż];constructor
   ·rintro⟨⟨mZ,Cx⟩,k,rfl⟩;refine⟨k,⟨?_,?_⟩,rfl⟩;·by_contra vl;push Not at vl;interval_cases k;simp at mZ
    ·exact(Ž cj).mpr (by rw[Ϛ];exact Cx)
   ·rintro⟨k,⟨nv,oj⟩,rfl⟩;exact⟨⟨Ϟ cj nv,by rw[Ϛ];exact(Ž cj).mp oj⟩,ϓ d k⟩
  rw[te,nD _ (pe cj.ne'),aO];exact Δ (N/d) 1
 exact ϐ
lemma bN(N:ℕ)(hN:1≤N):|∑d∈Icc 1 N,Λ d/(d:ℝ)-log (N:ℝ)|≤12:=by
 have co:(0:ℝ)<(N:ℝ):=by positivity
 have dq:=ao N;have mB:=fj N hN;have x8:∑d∈Icc 1 N,Λ d≤(log 4+4)*(N:ℝ):=by
  have Ea:∑d∈Icc 1 N,Λ d=jb (N:ℝ):=by rw[jb,dH];refine Ç ?_ fun _ _=>rfl;ext d;simp only[Ä,č];omega
  rw[Ea];exact EW co.le
 have mv:log 4≤2:=by
  have h4:(4:ℝ)=(2:ℝ)^2:=by norm_num
  rw[h4,ϊ];push_cast;have h2:log 2≤1:=by have:=Ù (by norm_num:(0:ℝ)<2);linarith
  linarith
 have sd:∑d∈Icc 1 N,Λ d*((N/d:ℕ):ℝ)≤(N:ℝ)*∑d∈Icc 1 N,Λ d/(d:ℝ):=by
  rw[Õ];refine Í fun d hd=>?_;have cj:(0:ℝ)<(d:ℝ):=by have:=(Ä.mp hd).1;positivity
  have qt:((N/d:ℕ):ℝ)≤(N:ℝ)/(d:ℝ):=by rw[Ă cj];exact_mod_cast Œ N d
  have xK:0≤Λ d:=Ł;calc Λ d*((N/d:ℕ):ℝ)≤Λ d*((N:ℝ)/(d:ℝ)):=É qt xK
  _=(N:ℝ)*(Λ d/(d:ℝ)):=by ring
 have sI:(N:ℝ)*∑d∈Icc 1 N,Λ d/(d:ℝ)-∑d∈Icc 1 N,Λ d≤∑d∈Icc 1 N,Λ d*((N/d:ℕ):ℝ):=by
  rw[Õ,←ĝ];refine Í fun d hd=>?_;have cj:(0:ℝ)<(d:ℝ):=by have:=(Ä.mp hd).1;positivity
  have qu:(N:ℝ)/(d:ℝ)-1≤((N/d:ℕ):ℝ):=by
   have h1:N<(N/d+1)*d:=by have:=eH N d;have Cz:N%d<d:=gN N (Ä.mp hd).1;nlinarith
   have h2:(N:ℝ)<(((N/d:ℕ):ℝ)+1)*(d:ℝ):=by exact_mod_cast h1
   have h3:(N:ℝ)/(d:ℝ)<((N/d:ℕ):ℝ)+1:=(cD cj).mpr h2;linarith
  have xK:0≤Λ d:=Ł;calc(N:ℝ)*(Λ d/(d:ℝ))-Λ d=Λ d*((N:ℝ)/(d:ℝ)-1):=by ring
  _≤Λ d*((N/d:ℕ):ℝ):=É qu xK
 have oe:log (N:ℝ)≤(N:ℝ):=by have:=Ù co;linarith
 have h1:(N:ℝ)*log (N:ℝ)-(N:ℝ)≤(N:ℝ)*∑d∈Icc 1 N,Λ d/(d:ℝ):=by linarith[mB.1,dq,sd]
 have h2:(N:ℝ)*∑d∈Icc 1 N,Λ d/(d:ℝ)≤(N:ℝ)*log (N:ℝ)+10*(N:ℝ):=by
  have Ew:(2:ℝ)≤2*(N:ℝ):=by
   have:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hN
   linarith
  nlinarith[mB.2,dq,sI,x8,mv,oe,Ew]
 rw[ϛ];constructor
 ·have:(N:ℝ)*(-12)≤(N:ℝ)*(∑d∈Icc 1 N,Λ d/(d:ℝ)-log (N:ℝ)):=by nlinarith
  exact cb this co
 ·have:(N:ℝ)*(∑d∈Icc 1 N,Λ d/(d:ℝ)-log (N:ℝ))≤(N:ℝ)*12:=by nlinarith
  exact cb this co
lemma aB(N:ℕ):∑d∈(Icc 1 N).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤40:=by
 have yH:(Icc 1 N).filter (fun d=>¬d.Prime)⊆(Ñ (N+1)).biUnion fun k=>(î (2^k) (2^(k+1))).filter (fun d=>¬d.Prime):=by intro d hd;simp only[Å,Ä]at hd;simp only[fR,ĕ,Å,Ţ];refine⟨ź 2 d,?_,⟨cE 2 (by omega),dS (by norm_num) d⟩,hd.2⟩;have u8:ź 2 d<d:=Nat.log_lt_self 2 (by omega);omega
 have dv:nl (Ñ (N+1):iq ℕ) fun k=>(î (2^k) (2^(k+1))).filter (fun d=>¬d.Prime):=by
  intro a _ b _ d_;change e7 _ _;rw[Η];intro d C' C_;simp only[Å,Ţ]at C' C_;rcases lt_or_gt_of_ne d_ with u8|u8;·have:2^(a+1)≤2^b:=aG (by norm_num) u8;omega
  ·have:2^(b+1)≤2^a:=aG (by norm_num) u8;omega
 have h1:∑d∈(Icc 1 N).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤∑k∈Ñ (N+1),∑d∈(î (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ):=by rw[←Gh dv];exact Ô yH fun d _ _=>bz Ł (Ğ d)
 have dr:∀k:ℕ,∑d∈(î (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤2*Æ 2*((k+1:ℝ)*(Æ 2)⁻¹^k):=by
  intro k;have iF:(0:ℝ)<((2^k:ℕ):ℝ):=by positivity
  have qh:∑d∈(î (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤(∑d∈(î (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d)/((2^k:ℕ):ℝ):=by rw[pI];refine Í fun d hd=>?_;have vS:2^k≤d:=(Ţ.mp (Å.mp hd).1).1;exact Ü Ł iF (by exact_mod_cast vS)
  have nU:∑d∈(î (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d≤jb ((2^(k+1):ℕ):ℝ)-dJ ((2^(k+1):ℕ):ℝ):=by rw[EV,dH];refine Ô ?_ fun _ _ _=>Ł;intro d hd;simp only[Å,Ţ,č]at hd⊢;have F':0<2^k:=Nat.two_pow_pos k;exact⟨⟨by omega,le_of_lt hd.1.2⟩,hd.2⟩
  have kU:=EU (x:=((2^(k+1):ℕ):ℝ)) (by have:1≤2^(k+1):=Nat.one_le_pow _ _ (by norm_num);exact_mod_cast this);have of:log 2≤1:=by have:=Ù (by norm_num:(0:ℝ)<2);linarith
  have jr:∀j:ℕ,Æ ((2:ℝ)^j)=(Æ 2)^j:=by intro j;induction j with|zero=>simp|succ m ih=>rw[cL,kx (by positivity),ih,cL]
  have mV:Æ ((2^(k+1):ℕ):ℝ)=Æ 2*(Æ 2)^k:=by rw[wQ,tO,pow_succ',kx (by norm_num),jr]
  have uX:((2^k:ℕ):ℝ)=(Æ 2)^k*(Æ 2)^k:=by rw[←g0,Ī (by norm_num)];norm_cast
  have u':log ((2^(k+1):ℕ):ℝ)≤(k+1:ℝ):=by rw[wQ,tO,ϊ];push_cast;nlinarith
  have mY:2*Æ ((2^(k+1):ℕ):ℝ)*log ((2^(k+1):ℕ):ℝ)≤2*Æ 2*(Æ 2)^k*(k+1:ℝ):=by
   rw[mV];have An:0≤2*(Æ 2*(Æ 2)^k):=by positivity
   nlinarith
  calc∑d∈(î (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤(2*Æ ((2^(k+1):ℕ):ℝ)*log ((2^(k+1):ℕ):ℝ))/((2^k:ℕ):ℝ):=by exact Ò qh (Ċ (Ò nU kU) iF.le)
  _≤(2*Æ 2*(Æ 2)^k*(k+1:ℝ))/((2^k:ℕ):ℝ):=Ċ mY iF.le
  _=2*Æ 2*((k+1:ℝ)*(Æ 2)⁻¹^k):=by
   rw[uX,inv_pow];have uL:(Æ 2)^k≠0:=by positivity
   field_simp[uL]
 set r:ℝ:=(Æ 2)⁻¹;have x3:(7:ℝ)/5<Æ 2:=(lt_sqrt (by norm_num)).mpr (by norm_num);have x2:Æ 2<(3:ℝ)/2:=(sqrt_lt' (by norm_num)).mpr (by norm_num);have fr:0<r:=by positivity
 have rl:r<5/7:=by rw[show r=(Æ 2)⁻¹from rfl,inv_lt_comm₀ (by positivity) (by norm_num)];linarith
 have xs:(2:ℝ)/7<1-r:=by linarith
 have iT:0<1-r:=by linarith
 have iL:∀M:ℕ,(1-r)*∑k∈Ñ M,((k+1:ℝ)*r^k)=(∑k∈Ñ M,r^k)-(M:ℝ)*r^M:=by intro M;induction M with|zero=>simp|succ m ih=>rw[ag,ag,lj,ih];push_cast;rw[cL];ring
 have sT:∀M:ℕ,(1-r)*∑k∈Ñ M,r^k=1-r^M:=by intro M;induction M with|zero=>simp|succ m ih=>rw[ag,lj,ih,cL];ring
 have oq:∑k∈Ñ (N+1),((k+1:ℝ)*r^k)≤1/(1-r)^2:=by
  rw[Ă (lg iT 2)];have hA:(1-r)*∑k∈Ñ (N+1),((k+1:ℝ)*r^k)≤∑k∈Ñ (N+1),r^k:=by
   rw[iL];have:(0:ℝ)≤((N+1:ℕ):ℝ)*r^(N+1):=by positivity
   linarith
  have hB:(1-r)*∑k∈Ñ (N+1),r^k≤1:=by
   rw[sT];have:(0:ℝ)≤r^(N+1):=by positivity
   linarith
  have aX:=É hA iT.le;calc(∑k∈Ñ (N+1),((k+1:ℝ)*r^k))*(1-r)^2=(1-r)*((1-r)*∑k∈Ñ (N+1),((k+1:ℝ)*r^k)):=by ring
  _≤(1-r)*∑k∈Ñ (N+1),r^k:=aX
  _≤1:=hB
 have mU:∑k∈Ñ (N+1),∑d∈(î (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤2*Æ 2*(1/(1-r)^2):=by
  calc _≤∑k∈Ñ (N+1),(2*Æ 2*((k+1:ℝ)*r^k)):=Í fun k _=>dr k
  _=2*Æ 2*∑k∈Ñ (N+1),((k+1:ℝ)*r^k):=by rw[Õ]
  _≤2*Æ 2*(1/(1-r)^2):=É oq (by positivity)
 have iO:2*Æ 2*(1/(1-r)^2)≤40:=by
  have fO:(4:ℝ)/49≤(1-r)^2:=by nlinarith
  have eP:1/(1-r)^2≤49/4:=by rw[Đ (lg iT 2)];nlinarith
  nlinarith
 exact Ò (Ò h1 mU) iO
lemma d8(N:ℕ)(hN:1≤N):|∑p∈(Icc 1 N).filter ò,log (p:ℝ)/(p:ℝ)-log (N:ℝ)|≤52:=by
 have Ν:∑d∈Icc 1 N,Λ d/(d:ℝ)=(∑p∈(Icc 1 N).filter ò,log (p:ℝ)/(p:ℝ))+(∑d∈(Icc 1 N).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)):=by rw[←sum_filter_add_sum_filter_not (Icc 1 N) ò (fun d=>Λ d/(d:ℝ))];congr 1;refine Ç rfl fun p hp=>?_;rw[pO (Å.mp hp).2]
 have h1:=bN N hN;have h2:=aB N;have h3:0≤∑d∈(Icc 1 N).filter (fun d=>¬d.Prime),Λ d/(d:ℝ):=ï fun d _=>bz Ł (Ğ d);rw[Ν]at h1;rw[ϛ]at h1⊢;constructor<;>linarith
lemma ap{a b:ℕ}(ha:2≤a)(d_:a≤b):|∑p∈(Ioc a b).filter ò,(1:ℝ)/(p:ℝ)-log (log (b:ℝ)/log (a:ℝ))|≤160/log (a:ℝ):=by
 have cl:(0:ℝ)<(a:ℝ):=by positivity
 have ϳ:0<log (a:ℝ):=Ė (by exact_mod_cast(by omega:1<a));rcases gL d_ with rfl|u8;·simp[qW ϳ.ne'];positivity
 let A:ℕ→ℝ:=fun n=>∑p∈(Icc 1 n).filter ò,log (p:ℝ)/(p:ℝ);let R:ℕ→ℝ:=fun n=>A n-log (n:ℝ);have hR:∀n:ℕ,1≤n→|R n|≤52:=fun n hn=>d8 n hn;have kU:∀n:ℕ,2≤n→(if n.Prime then(1:ℝ)/(n:ℝ)else 0)=(A n-A (n-1))/log (n:ℝ):=by
  intro n hn;have oc:log (n:ℝ)≠0:=(Ė (by exact_mod_cast(by omega:1<n))).ne';have gF:Icc 1 n=insert n (Icc 1 (n-1)):=by ext k;simp only[Ä,ı];omega
  have j5:n∉Icc 1 (n-1):=by simp only[Ä];omega
  have tx:A n-A (n-1)=if n.Prime then log (n:ℝ)/(n:ℝ)else 0:=by
   simp only[A,gF];by_cases hp:n.Prime
   ·rw[BA,aF hp,Š];·simp[hp]
    ·intro h;exact j5 (Å.mp h).1
   ·rw[BA,Α hp];simp[hp]
  rw[tx];split_ifs with hp;·field_simp[oc]
  ·simp
 have p2:∑p∈(Ioc a b).filter ò,(1:ℝ)/(p:ℝ)=∑n∈Icc (a+1) b,(A n-A (n-1))/log (n:ℝ):=by
  rw[Č];have zz:Ioc a b=Icc (a+1) b:=by ext k;simp only[č,Ä];omega
  rw[zz];refine Ç rfl fun n hn=>?_;exact kU n (by have:=(Ä.mp hn).1;omega)
 have na:∀m:ℕ,∑n∈Icc (a+1) (a+1+m),(A n-A (n-1))/log (n:ℝ)=A (a+1+m)/log ((a+1+m:ℕ):ℝ)-A a/log ((a+1:ℕ):ℝ)+∑n∈Icc (a+1) (a+m),A n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by
  intro m;induction m with
  |zero=>
   simp only[jG,Icc_self,ln,Δ];have l0:Icc (a+1) a=∅:=by ext k;simp only[Ä,jK,g1];omega
   rw[l0,aA,jG];ring
  |succ m ih=>
   have h1:Icc (a+1) (a+1+(m+1))=insert (a+1+(m+1)) (Icc (a+1) (a+1+m)):=by ext k;simp only[Ä,ı];omega
   have h2:Icc (a+1) (a+(m+1))=insert (a+1+m) (Icc (a+1) (a+m)):=by ext k;simp only[Ä,ı];omega
   rw[h1,Š (by simp only[Ä];omega),ih];rw[h2,Š (by simp only[Ä];omega)];have nV:a+1+(m+1)-1=a+1+m:=by omega
   have kZ:a+1+m+1=a+1+(m+1):=by omega
   rw[nV,kZ];ring
 have v3:∑n∈Icc (a+1) b,(A n-A (n-1))/log (n:ℝ)=A b/log (b:ℝ)-A a/log ((a+1:ℕ):ℝ)+∑n∈Icc (a+1) (b-1),A n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by
  have hm:=na (b-(a+1));have rJ:a+1+(b-(a+1))=b:=by omega
  have oD:a+(b-(a+1))=b-1:=by omega
  rwa[rJ,oD]at hm
 have o4:∀n,A n=log (n:ℝ)+R n:=fun n=>by simp[R]
 have eE:0<log (b:ℝ):=Ė (by exact_mod_cast(by omega:1<b));have as:0<log ((a+1:ℕ):ℝ):=Ė (by exact_mod_cast(by omega:1<a+1));have jO:∀n∈Icc (a+1) (b-1),0≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=by
  intro n hn;have oa:2≤n:=by have:=(Ä.mp hn).1;omega
  have CD:0<log (n:ℝ):=Ė (by exact_mod_cast(by omega:1<n));have eF:log (n:ℝ)≤log ((n+1:ℕ):ℝ):=Ø (by positivity) (by exact_mod_cast(by omega:n≤n+1));exact ţ.mpr (ņ CD eF)
 have j4:∀m:ℕ,∑n∈Icc (a+1) (a+m),(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))=1/log ((a+1:ℕ):ℝ)-1/log ((a+1+m:ℕ):ℝ):=by
  intro m;induction m with
  |zero=>
   have:Icc (a+1) (a+0)=∅:=by ext k;simp only[Ä,jK,g1];omega
   rw[this,aA];simp
  |succ m ih=>
   have h2:Icc (a+1) (a+(m+1))=insert (a+1+m) (Icc (a+1) (a+m)):=by ext k;simp only[Ä,ı];omega
   rw[h2,Š (by simp only[Ä];omega),ih];have kZ:a+1+m+1=a+1+(m+1):=by omega
   rw[kZ];ring
 have kK:∑n∈Icc (a+1) (b-1),(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))=1/log ((a+1:ℕ):ℝ)-1/log (b:ℝ):=by
  have hm:=j4 (b-(a+1));have rJ:a+1+(b-(a+1))=b:=by omega
  have oD:a+(b-(a+1))=b-1:=by omega
  rwa[rJ,oD]at hm
 have kJ:∀m:ℕ,∑n∈Icc (a+1) (a+m),(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))=log (log ((a+1+m:ℕ):ℝ))-log (log ((a+1:ℕ):ℝ)):=by
  intro m;induction m with
  |zero=>
   have:Icc (a+1) (a+0)=∅:=by ext k;simp only[Ä,jK,g1];omega
   rw[this,aA];simp
  |succ m ih=>
   have h2:Icc (a+1) (a+(m+1))=insert (a+1+m) (Icc (a+1) (a+m)):=by ext k;simp only[Ä,ı];omega
   rw[h2,Š (by simp only[Ä];omega),ih];have kZ:a+1+m+1=a+1+(m+1):=by omega
   rw[kZ];ring
 have p1:∑n∈Icc (a+1) (b-1),(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))=log (log (b:ℝ))-log (log ((a+1:ℕ):ℝ)):=by
  have hm:=kJ (b-(a+1));have rJ:a+1+(b-(a+1))=b:=by omega
  have oD:a+(b-(a+1))=b-1:=by omega
  rwa[rJ,oD]at hm
 have mR:∀n∈Icc (a+1) (b-1),|log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))|≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=by
  intro n hn;have oa:2≤n:=by have:=(Ä.mp hn).1;omega
  have b7:0<log (n:ℝ):=Ė (by exact_mod_cast(by omega:1<n));have bO:0<log ((n+1:ℕ):ℝ):=Ė (by exact_mod_cast(by omega:1<n+1));have sM:log (n:ℝ)≤log ((n+1:ℕ):ℝ):=Ø (by positivity) (by exact_mod_cast(by omega:n≤n+1));have sJ:1-log (n:ℝ)/log ((n+1:ℕ):ℝ)≤log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)):=by rw[←ĳ bO.ne' b7.ne'];have h1:=Ù (dD b7 bO);rw[ĳ b7.ne' bO.ne']at h1;rw[ĳ bO.ne' b7.ne'];linarith
  have mz:log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ))≤log ((n+1:ℕ):ℝ)/log (n:ℝ)-1:=by rw[←ĳ bO.ne' b7.ne'];exact Ù (dD bO b7)
  have zt:log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))=1-log (n:ℝ)/log ((n+1:ℕ):ℝ):=by field_simp[b7.ne',bO.ne']
  have vy:log ((n+1:ℕ):ℝ)-log (n:ℝ)≤1:=by
   rw[←ĳ (by positivity:((n+1:ℕ):ℝ)≠0) (by positivity:(n:ℝ)≠0)];have h1:=Ù (dD (by positivity:(0:ℝ)<((n+1:ℕ):ℝ)) (by positivity:(0:ℝ)<(n:ℝ)));have h2:((n+1:ℕ):ℝ)/(n:ℝ)-1≤1:=by rw[t',Đ (by positivity:(0:ℝ)<(n:ℝ))];push_cast;linarith[show(2:ℝ)≤(n:ℝ)by exact_mod_cast oa]
   linarith
  have rD:(log ((n+1:ℕ):ℝ)/log (n:ℝ)-1)-(1-log (n:ℝ)/log ((n+1:ℕ):ℝ))≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=by
   have xc:(log ((n+1:ℕ):ℝ)/log (n:ℝ)-1)-(1-log (n:ℝ)/log ((n+1:ℕ):ℝ))=(log ((n+1:ℕ):ℝ)-log (n:ℝ))*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by field_simp[b7.ne',bO.ne']
   rw[xc];have mr:0≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=ţ.mpr (ņ b7 sM);nlinarith
  rw[zt,ϛ];constructor<;>linarith
 have gU:log ((a+1:ℕ):ℝ)-log (a:ℝ)≤1:=by
  rw[←ĳ (by positivity:((a+1:ℕ):ℝ)≠0) cl.ne'];have h1:=Ù (dD (by positivity:(0:ℝ)<((a+1:ℕ):ℝ)) cl);have h2:((a+1:ℕ):ℝ)/(a:ℝ)-1≤1:=by rw[t',Đ cl];push_cast;linarith[show(2:ℝ)≤(a:ℝ)by exact_mod_cast ha]
  linarith
 have ru:0≤log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))∧log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))≤1/log (a:ℝ):=by
  have eF:log (a:ℝ)≤log ((a+1:ℕ):ℝ):=Ø cl (by exact_mod_cast(by omega:a≤a+1));constructor;·exact ţ.mpr (Ø ϳ eF)
  ·rw[←ĳ as.ne' ϳ.ne'];have h1:=Ù (dD as ϳ);have h2:log ((a+1:ℕ):ℝ)/log (a:ℝ)-1=(log ((a+1:ℕ):ℝ)-log (a:ℝ))/log (a:ℝ):=by field_simp[ϳ.ne']
   rw[h2]at h1;exact Ò h1 (Ċ gU ϳ.le)
 have rK:0≤1-log (a:ℝ)/log ((a+1:ℕ):ℝ)∧1-log (a:ℝ)/log ((a+1:ℕ):ℝ)≤1/log (a:ℝ):=by
  have eF:log (a:ℝ)≤log ((a+1:ℕ):ℝ):=Ø cl (by exact_mod_cast(by omega:a≤a+1));constructor;·rw[ţ,Ō as];exact eF
  ·have h1:1-log (a:ℝ)/log ((a+1:ℕ):ℝ)=(log ((a+1:ℕ):ℝ)-log (a:ℝ))/log ((a+1:ℕ):ℝ):=by field_simp[as.ne']
   rw[h1];calc(log ((a+1:ℕ):ℝ)-log (a:ℝ))/log ((a+1:ℕ):ℝ)≤1/log ((a+1:ℕ):ℝ):=Ċ gU as.le
   _≤1/log (a:ℝ):=ņ ϳ eF
 have iJ:log (log (b:ℝ)/log (a:ℝ))=log (log (b:ℝ))-log (log (a:ℝ)):=ĳ eE.ne' ϳ.ne';rw[p2,v3,iJ];have qx:A b/log (b:ℝ)-A a/log ((a+1:ℕ):ℝ)+(∑n∈Icc (a+1) (b-1),A n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)))-(log (log (b:ℝ))-log (log (a:ℝ)))=(R b/log (b:ℝ)-R a/log ((a+1:ℕ):ℝ)+∑n∈Icc (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)))+((1-log (a:ℝ)/log ((a+1:ℕ):ℝ))-(log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))))+∑n∈Icc (a+1) (b-1),(log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))):=by
  have lw:∑n∈Icc (a+1) (b-1),A n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))=(∑n∈Icc (a+1) (b-1),log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)))+(∑n∈Icc (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))):=by rw[←ħ];refine Ç rfl fun n _=>?_;rw[o4 n];ring
  rw[lw,ĝ,p1,o4 b,o4 a];have Dh:(log (b:ℝ)+R b)/log (b:ℝ)=1+R b/log (b:ℝ):=by field_simp[eE.ne']
  have Dm:(log (a:ℝ)+R a)/log ((a+1:ℕ):ℝ)=log (a:ℝ)/log ((a+1:ℕ):ℝ)+R a/log ((a+1:ℕ):ℝ):=by ring
  rw[Dh,Dm];ring
 rw[qx];have xb:1/log (b:ℝ)≤1/log (a:ℝ):=ņ ϳ (Ø cl (by exact_mod_cast d_));have ry:1/log ((a+1:ℕ):ℝ)≤1/log (a:ℝ):=ņ ϳ (Ø cl (by exact_mod_cast(by omega:a≤a+1)));have zc:|∑n∈Icc (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))|≤52/log (a:ℝ):=by
  calc _≤∑n∈Icc (a+1) (b-1),|R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))|:=ŝ _ _
  _≤∑n∈Icc (a+1) (b-1),52*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by refine Í fun n hn=>?_;rw[Ÿ,é (jO n hn)];exact æ (hR n (by have:=(Ä.mp hn).1;omega)) (jO n hn)
  _=52*(1/log ((a+1:ℕ):ℝ)-1/log (b:ℝ)):=by rw[←Õ,kK]
  _≤52/log (a:ℝ):=by
   have:0≤1/log (b:ℝ):=by positivity
   linarith[show 52*(1/log ((a+1:ℕ):ℝ))≤52*(1/log (a:ℝ))by linarith,show 52*(1/log (a:ℝ))=52/log (a:ℝ)by ring]
 have tU:|∑n∈Icc (a+1) (b-1),(log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ))))|≤1/log (a:ℝ):=by
  calc _≤∑n∈Icc (a+1) (b-1),|log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))|:=ŝ _ _
  _≤∑n∈Icc (a+1) (b-1),(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=Í mR
  _=1/log ((a+1:ℕ):ℝ)-1/log (b:ℝ):=kK
  _≤1/log (a:ℝ):=by
   have:0≤1/log (b:ℝ):=by positivity
   linarith
 have FN:|R b/log (b:ℝ)|≤52/log (a:ℝ):=by
  rw[jH,ĸ eE];calc|R b|/log (b:ℝ)≤52/log (b:ℝ):=Ċ (hR b (by omega)) eE.le
  _≤52/log (a:ℝ):=by
   have:52/log (b:ℝ)=52*(1/log (b:ℝ)):=by ring
   have:52/log (a:ℝ)=52*(1/log (a:ℝ)):=by ring
   linarith
 have FO:|R a/log ((a+1:ℕ):ℝ)|≤52/log (a:ℝ):=by
  rw[jH,ĸ as];calc|R a|/log ((a+1:ℕ):ℝ)≤52/log ((a+1:ℕ):ℝ):=Ċ (hR a (by omega)) as.le
  _≤52/log (a:ℝ):=by
   have:52/log ((a+1:ℕ):ℝ)=52*(1/log ((a+1:ℕ):ℝ)):=by ring
   have:52/log (a:ℝ)=52*(1/log (a:ℝ)):=by ring
   linarith
 have yj:|(1-log (a:ℝ)/log ((a+1:ℕ):ℝ))-(log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ)))|≤1/log (a:ℝ):=by rw[ϛ];constructor<;>linarith[rK.1,rK.2,ru.1,ru.2]
 have Ag:=i6 ((R b/log (b:ℝ)-R a/log ((a+1:ℕ):ℝ)+∑n∈Icc (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)))+((1-log (a:ℝ)/log ((a+1:ℕ):ℝ))-(log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))))) (∑n∈Icc (a+1) (b-1),(log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))));have Af:=i6 (R b/log (b:ℝ)-R a/log ((a+1:ℕ):ℝ)+∑n∈Icc (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))) ((1-log (a:ℝ)/log ((a+1:ℕ):ℝ))-(log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))));have Ae:=i6 (R b/log (b:ℝ)-R a/log ((a+1:ℕ):ℝ)) (∑n∈Icc (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)));have Ad:=pk (R b/log (b:ℝ)) (R a/log ((a+1:ℕ):ℝ));have zT:52/log (a:ℝ)+52/log (a:ℝ)+52/log (a:ℝ)+1/log (a:ℝ)+1/log (a:ℝ)≤160/log (a:ℝ):=by
  have:0≤(log (a:ℝ))⁻¹:=by positivity
  ring_nf;linarith
 linarith
lemma d5(N:ℕ)(hN:3≤N):∑p∈(Icc 1 N).filter ò,(1:ℝ)/(p:ℝ)≤log (log (N:ℝ))+400:=by
 have Ν:(Icc 1 N).filter ò=insert 2 ((Ioc 2 N).filter ò):=by
  ext p;simp only[Å,Ä,ı,č];constructor
  ·rintro⟨⟨tT,ya⟩,hp⟩;rcases gL hp.two_le with rfl|AD;·left;rfl
   ·right;exact⟨⟨AD,ya⟩,hp⟩
  ·rintro(rfl|⟨⟨AD,ya⟩,hp⟩);·exact⟨⟨by omega,by omega⟩,Nat.prime_two⟩
   ·exact⟨⟨by omega,ya⟩,hp⟩
 rw[Ν,Š (by simp)];have hm:=ap (a:=2) (b:=N) Ο (by omega);rw[ϛ]at hm;have dt:0<log (2:ℝ):=Ė (by norm_num);have ve:(1:ℝ)/2≤log (2:ℝ):=by have h:=Ù (by norm_num:(0:ℝ)<(1:ℝ)/2);rw[ĳ (by norm_num) (by norm_num),log_one,zZ]at h;linarith
 have vd:log (2:ℝ)≤1:=by have:=Ù (by norm_num:(0:ℝ)<2);linarith
 have m5:0<log (N:ℝ):=Ė (by exact_mod_cast(by omega:1<N));have ym:-log (log (2:ℝ))≤1:=by
  have:=Ù (dD lh dt);rw[ĳ one_ne_zero dt.ne',log_one,zZ]at this;have eP:1/log (2:ℝ)≤2:=by rw[Đ dt];linarith
  linarith
 have qw:160/log (2:ℝ)≤320:=by rw[Đ dt];linarith
 have iJ:log (log (N:ℝ)/log (2:ℝ))=log (log (N:ℝ))-log (log (2:ℝ)):=ĳ m5.ne' dt.ne';push_cast at hm⊢;linarith[hm.2,iJ,ym,qw]
lemma ct(r m:ℕ)(hr:1≤r):∑k∈Ñ (m+1),((-1:ℝ)^k*(Nat.choose r k:ℝ))=(-1:ℝ)^m*(Nat.choose (r-1) m:ℝ):=by
 induction m with
 |zero=>simp
 |succ m ih=>
  rw[ag,ih];have p9:Nat.choose r (m+1)=Nat.choose (r-1) m+Nat.choose (r-1) (m+1):=by
   have:r=(r-1)+1:=by omega
   conv_lhs=>rw[this]
   rw[Nat.choose_succ_succ,add_comm]
  rw[p9,ie,cL];ring
lemma aM(r Ω:ℕ):∑k∈Ñ (2*Ω+2),((-1:ℝ)^k*(Nat.choose r k:ℝ))≤(if r=0 then(1:ℝ)else 0)∧(if r=0 then(1:ℝ)else 0)≤∑k∈Ñ (2*Ω+1),((-1:ℝ)^k*(Nat.choose r k:ℝ)):=by
 rcases eq_or_ne r 0 with rfl|sn
 ·constructor
  ·rw[bR 0];·simp
   ·intro k _ hk;simp[la (dd hk)]
   ·simp
  ·rw[bR 0];·simp
   ·intro k _ hk;simp[la (dd hk)]
   ·simp
 ·have ps:1≤r:=dd sn;simp only[Α sn];constructor
  ·rw[ct r (2*Ω+1) ps];have fs:(-1:ℝ)^(2*Ω+1)=-1:=by rw[cL,EI];norm_num
   rw[fs];have:(0:ℝ)≤(Nat.choose (r-1) (2*Ω+1):ℝ):=Ğ _;linarith
  ·rw[ct r (2*Ω) ps];have fs:(-1:ℝ)^(2*Ω)=1:=by rw[EI];norm_num
   rw[fs,Ř];exact Ğ _
lemma bS{α:Type*}[q8 α](S:ý α)(f:α→ℝ)(hf:∀x∈S,0≤f x)(k:ℕ):∑A∈S.powersetCard k,(∏x∈A,f x)≤(∑x∈S,f x)^k/(ē k:ℝ):=by
 rw[Ă (by positivity:(0:ℝ)<(ē k:ℝ))];induction k with
 |zero=>simp
 |succ k ih=>
  have dr:((k+1:ℕ):ℝ)*∑A∈S.powersetCard (k+1),(∏x∈A,f x)≤(∑x∈S,f x)*∑B∈S.powersetCard k,(∏x∈B,f x):=by
   have h1:((k+1:ℕ):ℝ)*∑A∈S.powersetCard (k+1),(∏x∈A,f x)=∑A∈S.powersetCard (k+1),∑x∈A,f x*∏y∈A.erase x,f y:=by rw[Õ];refine Ç rfl fun A hA=>?_;have ϐ:A.card=k+1:=(Ń.mp hA).2;have a9:∀x∈A,f x*∏y∈A.erase x,f y=∏y∈A,f y:=fun x hx=>mul_prod_erase A f hx;rw[Ç rfl a9,Ą,ϐ,ě]
   rw[h1,Ζ];have h2:∑A∈S.powersetCard (k+1),∑x∈A,f x*∏y∈A.erase x,f y=∑x∈S,f x*∑B∈(S.erase x).powersetCard k,(∏y∈B,f y):=by
    trans∑p∈(S.powersetCard (k+1)).sigma (fun A=>A),f p.2*∏y∈p.1.erase p.2,f y;·rw[sum_sigma]
    trans∑p∈S.sigma (fun x=>(S.erase x).powersetCard k),f p.1*∏y∈p.2,f y
    ·refine sum_nbij (fun p=>⟨p.2,p.1.erase p.2⟩) ?_ ?_ ?_ ?_
     ·intro⟨A,x⟩hp;simp only[Ż,Ń]at hp⊢;refine⟨hp.1.1 hp.2,?_,?_⟩;·intro y hy;rw[wV]at hy⊢;exact⟨hy.1,hp.1.1 hy.2⟩
      ·rw[card_erase_of_mem hp.2,hp.1.2];omega
     ·intro⟨wK,x₁⟩hp₁⟨wJ,BE⟩hp₂ dY;simp only[cH,Ż,Ń]at hp₁ hp₂;simp only[mK]at dY;obtain⟨rfl,hB⟩:=dY;have py:wK.erase x₁=wJ.erase x₁:=eq_of_heq hB;have hA:wK=wJ:=by rw[←ES hp₁.2,py,ES hp₂.2]
      subst hA;rfl
     ·intro⟨x,B⟩hp;simp only[cH,Ż,Ń]at hp;have z_:x∉B:=fun hx=>(wV.mp (hp.2.1 hx)).1 rfl;refine⟨⟨insert x B,x⟩,?_,?_⟩
      ·simp only[cH,Ż,Ń,ı,true_or,and_true];refine⟨?_,?_⟩
       ·intro y hy;rcases ı.mp hy with rfl|BR;·exact hp.1
        ·exact(wV.mp (hp.2.1 BR)).2
       ·rw[card_insert_of_notMem z_,hp.2.2]
      ·simp[erase_insert z_]
     ·intro⟨A,x⟩_;rfl
    ·rw[sum_sigma];refine Ç rfl fun x _=>?_;rw[Õ]
   rw[h2];refine Í fun x hx=>?_;refine É ?_ (hf x hx);refine Ô ?_ fun B hB _=>cF fun y hy=>hf y ((Ń.mp hB).1 hy);intro B hB;simp only[Ń]at hB⊢;exact⟨Subset.trans hB.1 (erase_subset x S),hB.2⟩
  have lO:(ē (k+1):ℝ)=((k+1:ℕ):ℝ)*(ē k:ℝ):=by rw[Nat.factorial_succ,wR]
  rw[lO,pow_succ'];calc(∑A∈S.powersetCard (k+1),(∏x∈A,f x))*(((k+1:ℕ):ℝ)*(ē k:ℝ))=(ē k:ℝ)*(((k+1:ℕ):ℝ)*∑A∈S.powersetCard (k+1),(∏x∈A,f x)):=by ring
  _≤(ē k:ℝ)*((∑x∈S,f x)*∑B∈S.powersetCard k,(∏x∈B,f x)):=É dr (Ğ _)
  _=(∑x∈S,f x)*((∑B∈S.powersetCard k,(∏x∈B,f x))*(ē k:ℝ)):=by ring
  _≤(∑x∈S,f x)*(∑x∈S,f x)^k:=É ih (ï hf)
lemma aD{α:Type*}[q8 α](S:ý α)(f:α→ℝ):∏x∈S,(1-f x)=∑k∈Ñ (S.card+1),(-1:ℝ)^k*∑A∈S.powersetCard k,(∏x∈A,f x):=by
 have h1:∏x∈S,(1-f x)=∑A∈S.powerset,(-1:ℝ)^A.card*(∏x∈A,f x):=by
  have ar:∀x,(1-f x)=(-f x)+1:=fun x=>by ring
  simp_rw[ar,pr];refine Ç rfl fun A _=>?_;simp only[en,ł,pq]
 rw[h1];have Dg:S.powerset=(Ñ (S.card+1)).biUnion (fun k=>S.powersetCard k):=by
  ext A;simp only[κ,fR,ĕ,Ń];constructor;·intro hA;exact⟨A.card,Nat.lt_succ_of_le (ŀ hA),hA,rfl⟩
  ·rintro⟨_,_,hA,_⟩;exact hA
 have dv:nl (Ñ (S.card+1):iq ℕ) (fun k=>S.powersetCard k):=by intro a _ b _ d_;change e7 _ _;rw[Η];intro A Em El;exact d_ ((Ń.mp Em).2.symm.trans (Ń.mp El).2)
 rw[Dg,Gh dv];refine Ç rfl fun k _=>?_;rw[Õ];refine Ç rfl fun A hA=>?_;rw[(Ń.mp hA).2]
lemma Ξ(S:ý ℕ)(hS:∀p∈S,p.Prime)(M Ω:ℕ):let gh:ℝ:=∑p∈S,(1:ℝ)/(p:ℝ);|(((Icc 1 M).filter (fun m=>∀p∈S,¬p∣m)).card:ℝ)-(M:ℝ)*∏p∈S,(1-(1:ℝ)/(p:ℝ))|≤(M:ℝ)*(∑k∈Icc (2*Ω+1) S.card,gh^k/(ē k:ℝ))+∑k∈Ñ (2*Ω+2),(S.card:ℝ)^k:=by
 intro gh;have kT:∀m:ℕ,∀A∈S.powerset,(∏p∈A,p)∣m↔∀p∈A,p∣m:=by
  intro m A hA;have xr:∀p∈A,p.Prime:=fun p hp=>hS p (κ.mp hA hp);induction A using ff with
  |empty=>simp
  |insert a B ha ih=>
   rw[fQ ha];have Dn:a.Prime:=xr a (bh a B);have zM:∀p∈B,p.Prime:=fun p hp=>xr p (aQ hp);have ck:û a (∏p∈B,p):=by refine i8 fun p hp=>?_;have kv:a≠p:=fun h=>ha (h▸hp);exact(gP Dn (zM p hp)).mpr kv
   have rg:B∈S.powerset:=κ.mpr (Subset.trans (subset_insert a B) (κ.mp hA));constructor
   ·intro h;intro p hp;rcases ı.mp hp with rfl|Ct;·exact nz (ϓ p _) h
    ·exact(ih rg zM).mp (nz (jF _ a) h) p Ct
   ·intro kY;exact ck.mul_dvd_of_dvd_of_dvd (kY a (bh a B)) ((ih rg zM).mpr fun p hp=>kY p (aQ hp))
 have lP:∀A∈S.powerset,(((Icc 1 M).filter (fun m=>∀p∈A,p∣m)).card:ℝ)=((M/∏p∈A,p:ℕ):ℝ):=by
  intro A hA;have bu:0<∏p∈A,p:=is fun p hp=>(hS p (κ.mp hA hp)).pos;have ot:(Icc 1 M).filter (fun m=>∀p∈A,p∣m)=(Icc 1 (M/∏p∈A,p)).image (fun k=>(∏p∈A,p)*k):=by
   ext m;simp only[Å,Ä,ż];constructor
   ·rintro⟨⟨jP,CA⟩,kY⟩;have m8:(∏p∈A,p)∣m:=(kT m A hA).mpr kY;obtain⟨k,rfl⟩:=m8;refine⟨k,⟨?_,?_⟩,rfl⟩;·by_contra vl;push Not at vl;interval_cases k;simp at jP
    ·exact(Ž bu).mpr (by rw[Ϛ];exact CA)
   ·rintro⟨k,⟨nv,oj⟩,rfl⟩;refine⟨⟨Ϟ bu nv,by rw[Ϛ];exact(Ž bu).mp oj⟩,?_⟩;exact(kT _ A hA).mp (ϓ _ k)
  rw[ot,nD _ (pe bu.ne'),aO,Δ]
 have jU:∀K:ℕ,∑m∈Icc 1 M,∑k∈Ñ K,((-1:ℝ)^k*(Nat.choose (S.filter (·∣m)).card k:ℝ))=∑k∈Ñ K,(-1:ℝ)^k*∑A∈S.powersetCard k,((M/∏p∈A,p:ℕ):ℝ):=by
  intro K;rw[Ē];refine Ç rfl fun k _=>?_;rw[←Õ];congr 1;have Da:∀m∈Icc 1 M,(Nat.choose (S.filter (·∣m)).card k:ℝ)=∑A∈S.powersetCard k,if∀p∈A,p∣m then(1:ℝ)else 0:=by
   intro m _;rw[←Č,Ą,ě,ł];congr 1;rw[←uj];congr 1;ext A;simp only[Ń,Å,subset_iff];constructor;·rintro⟨hA,ϐ⟩;exact⟨⟨fun p hp=>(hA hp).1,ϐ⟩,fun p hp=>(hA hp).2⟩
   ·rintro⟨⟨hA,ϐ⟩,kY⟩;exact⟨fun p hp=>⟨hA hp,kY p hp⟩,ϐ⟩
  rw[Ç rfl Da,Ē];refine Ç rfl fun A hA=>?_;rw[←Č,Ą,ě,ł];exact lP A (κ.mpr (Ń.mp hA).1)
 have iN:∀K:ℕ,K≤2*Ω+2→|(∑k∈Ñ K,(-1:ℝ)^k*∑A∈S.powersetCard k,((M/∏p∈A,p:ℕ):ℝ))-(M:ℝ)*∑k∈Ñ K,(-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ))|≤∑k∈Ñ (2*Ω+2),(S.card:ℝ)^k:=by
  intro K hK;rw[Õ,←ĝ];calc _≤∑k∈Ñ K,|(-1:ℝ)^k*∑A∈S.powersetCard k,((M/∏p∈A,p:ℕ):ℝ)-(M:ℝ)*((-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ)))|:=ŝ _ _
  _≤∑k∈Ñ K,(S.card:ℝ)^k:=by
   refine Í fun k _=>?_;have lO:(-1:ℝ)^k*∑A∈S.powersetCard k,((M/∏p∈A,p:ℕ):ℝ)-(M:ℝ)*((-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ)))=(-1:ℝ)^k*∑A∈S.powersetCard k,(((M/∏p∈A,p:ℕ):ℝ)-(M:ℝ)*(∏p∈A,(1:ℝ)/(p:ℝ))):=by rw[ĝ,←Õ];ring
   rw[lO,Ÿ,EP,ek,EQ,gZ,Ř];calc _≤∑A∈S.powersetCard k,|((M/∏p∈A,p:ℕ):ℝ)-(M:ℝ)*(∏p∈A,(1:ℝ)/(p:ℝ))|:=ŝ _ _
   _≤∑_A∈S.powersetCard k,(1:ℝ):=by
    refine Í fun A hA=>?_;have bu:0<∏p∈A,p:=is fun p hp=>(hS p ((Ń.mp hA).1 hp)).pos;have n5:(∏p∈A,(1:ℝ)/(p:ℝ))=1/((∏p∈A,p:ℕ):ℝ):=by rw[prod_div_distrib,en,Nat.cast_prod]
    rw[n5,an,ϛ];have rm:(0:ℝ)<((∏p∈A,p:ℕ):ℝ):=by exact_mod_cast bu
    constructor
    ·have h1:M<(M/∏p∈A,p+1)*(∏p∈A,p):=by have:=eH M (∏p∈A,p);have:=gN M bu;nlinarith
     have h2:(M:ℝ)<(((M/∏p∈A,p:ℕ):ℝ)+1)*((∏p∈A,p:ℕ):ℝ):=by exact_mod_cast h1
     have h3:(M:ℝ)/((∏p∈A,p:ℕ):ℝ)<((M/∏p∈A,p:ℕ):ℝ)+1:=(cD rm).mpr h2;linarith
    ·have h1:((M/∏p∈A,p:ℕ):ℝ)≤(M:ℝ)/((∏p∈A,p:ℕ):ℝ):=by rw[Ă rm];exact_mod_cast Œ M (∏p∈A,p)
     linarith
   _=((S.powersetCard k).card:ℝ):=by simp
   _≤(S.card:ℝ)^k:=by
    rw[uj];have vD:(1:ℝ)≤(ē k:ℝ):=by exact_mod_cast pE k
    exact Ò (Nat.choose_le_pow_div k S.card) (qX (by positivity) vD)
  _≤∑k∈Ñ (2*Ω+2),(S.card:ℝ)^k:=Ô (range_mono hK) fun _ _ _=>by positivity
 have jN:∀K:ℕ,2*Ω+1≤K→|(∑k∈Ñ K,(-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ)))-∏p∈S,(1-(1:ℝ)/(p:ℝ))|≤∑k∈Icc (2*Ω+1) S.card,gh^k/(ē k:ℝ):=by
  intro K hK;rw[aD];have ux:∀k,S.card<k→(-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ))=0:=by intro k hk;rw[powersetCard_eq_empty.mpr hk,aA,aa]
  have oy:(∑k∈Ñ K,(-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ)))-(∑k∈Ñ (S.card+1),(-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ)))=-∑k∈Icc K S.card,(-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ)):=by
   by_cases DW:K≤S.card+1
   ·have Ν:Ñ (S.card+1)=Ñ K∪Icc K S.card:=by ext k;simp only[ĕ,Ϥ,Ä];omega
    have hd:e7 (Ñ K) (Icc K S.card):=by rw[Η];intro k nv sP;simp only[ĕ,Ä]at nv sP;omega
    rw[Ν,ϣ hd];ring
   ·push Not at DW;have gF:Icc K S.card=∅:=by ext k;simp only[Ä,jK,g1];omega
    rw[gF,aA,neg_zero];have Ν:Ñ K=Ñ (S.card+1)∪Icc (S.card+1) (K-1):=by ext k;simp only[ĕ,Ϥ,Ä];omega
    have hd:e7 (Ñ (S.card+1)) (Icc (S.card+1) (K-1)):=by rw[Η];intro k nv sP;simp only[ĕ,Ä]at nv sP;omega
    rw[Ν,ϣ hd];have uH:∑k∈Icc (S.card+1) (K-1),(-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ))=0:=Ϯ fun k hk=>ux k (by have:=(Ä.mp hk).1;omega);rw[uH,jG,qP]
  rw[oy,ek];calc _≤∑k∈Icc K S.card,|(-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ))|:=ŝ _ _
  _≤∑k∈Icc K S.card,gh^k/(ē k:ℝ):=by refine Í fun k _=>?_;rw[Ÿ,EP,ek,EQ,gZ,Ř,é (ï fun A _=>cF fun p _=>by positivity)];exact bS S (fun p=>(1:ℝ)/(p:ℝ)) (fun p _=>by positivity) k
  _≤∑k∈Icc (2*Ω+1) S.card,gh^k/(ē k:ℝ):=by
   refine Ô ?_ fun k _ _=>?_;·intro k hk;simp only[Ä]at hk⊢;omega
   ·have:0≤gh:=ï fun p _=>by positivity
    positivity
 have jT:(((Icc 1 M).filter (fun m=>∀p∈S,¬p∣m)).card:ℝ)=∑m∈Icc 1 M,if(S.filter (·∣m)).card=0 then(1:ℝ)else 0:=by rw[←Č,Ą,ě,ł];congr 1;congr 1;ext m;simp only[Å,card_eq_zero,filter_eq_empty_iff]
 have m3:∑k∈Ñ (2*Ω+2),(-1:ℝ)^k*∑A∈S.powersetCard k,((M/∏p∈A,p:ℕ):ℝ)≤(((Icc 1 M).filter (fun m=>∀p∈S,¬p∣m)).card:ℝ):=by rw[jT,←jU];exact Í fun m _=>(aM (S.filter (·∣m)).card Ω).1
 have lM:(((Icc 1 M).filter (fun m=>∀p∈S,¬p∣m)).card:ℝ)≤∑k∈Ñ (2*Ω+1),(-1:ℝ)^k*∑A∈S.powersetCard k,((M/∏p∈A,p:ℕ):ℝ):=by rw[jT,←jU];exact Í fun m _=>(aM (S.filter (·∣m)).card Ω).2
 have ou:=iN (2*Ω+2) Ο;have yA:=iN (2*Ω+1) (by omega);have rd:=jN (2*Ω+2) (by omega);have nQ:=jN (2*Ω+1) Ο;rw[ϛ]at ou yA rd nQ⊢;have wh:(0:ℝ)≤(M:ℝ):=Ğ M;constructor;·have jP:=É rd.1 wh;linarith[m3,ou.1,jP]
 ·have mu:=É nQ.2 wh;linarith[lM,yA.2,mu]
lemma jj(L:ℝ)(hL:0≤L)(k:ℕ)(hk:2*Á 1*L≤k)(nv:1≤k):L^k/(ē k:ℝ)≤(1/2)^k:=by
 have rv:(0:ℝ)<k:=by exact_mod_cast nv
 have lO:(k:ℝ)^k/(ē k:ℝ)≤Á k:=Real.pow_div_factorial_le_exp (x:=(k:ℝ)) rv.le k;have rB:(0:ℝ)<ē k:=by exact_mod_cast pE k
 have h1:L^k/(ē k:ℝ)≤L^k*Á k/(k:ℝ)^k:=by
  rw[ä rB (by positivity)];rw[Đ rB]at lO;calc L^k*(k:ℝ)^k≤L^k*(Á k*ē k):=by gcongr
  _=L^k*Á k*ē k:=by ring
 refine h1.trans ?_;have C4:Á (k:ℝ)=Á 1^k:=by rw[←aK,ł]
 rw[C4,←g0,←dC];apply Ö (by positivity);rw[Đ rv];linarith
lemma eo(L:ℝ)(hL:0≤L)(s n:ℕ)(hs:2*Á 1*L≤ s)(rj:1≤ s):∑k∈Â s n,L^k/(ē k:ℝ)≤2*(1/2)^s:=by
 calc∑k∈Â s n,L^k/(ē k:ℝ)≤∑k∈Â s n,((1:ℝ)/2)^k:=by refine Í fun k hk=>?_;rw[Ä]at hk;exact jj L hL k (Ò hs (by exact_mod_cast hk.1)) (Ò rj hk.1)
 _≤2*(1/2)^s:=by
  rcases cM s n with Cb|Cb
  ·have e:∑k∈Â s n,((1:ℝ)/2)^k=(1/2)^s*∑i∈Ñ (n+1-s),((1:ℝ)/2)^i:=by
    have gF:Â s n=î s (n+1):=by ext x;simp only[Ä,Ţ];omega
    rw[Õ,gF,i'];refine Ç rfl fun i _=>by rw[uc]
   rw[e,Ϛ 2];gcongr;rw[qT (by norm_num)];have:(0:ℝ)≤(1/2)^(n+1-s):=by positivity
   rw[div_le_iff_of_neg (by norm_num)];linarith
  ·rw[Finset.Icc_eq_empty (by omega),aA];positivity
lemma iw(P Q:ℝ)(hP:10<P)(jc:P^2<Q):∏p∈(Icc 1 ⌊Q⌋₊).filter (fun p:ℕ=>p.Prime∧P≤(p:ℝ)),(1-(1:ℝ)/p)≤4*Á 80*(À P/À Q)∧∑p∈(Icc 1 ⌊Q⌋₊).filter (fun p:ℕ=>p.Prime∧P≤(p:ℝ)),(1:ℝ)/p≤À (À Q)+81:=by
 set S:=(Icc 1 ⌊Q⌋₊).filter (fun p:ℕ=>p.Prime∧P≤(p:ℝ))with hS;set a:=⌈P⌉₊with ha;set b:=⌊Q⌋₊with hb;have A':0<P:=by linarith
 have wd:100<Q:=by nlinarith
 have pw:P≤a:=Ŭ P;have tY:(a:ℝ)<P+1:=Ϩ A'.le;have tf:(b:ℝ)≤Q:=ĵ (by linarith);have tX:Q-1<b:=ϝ Q;have Dp:(10:ℝ)<a:=ă hP pw;have d_:a≤b:=by
  have:(a:ℝ)≤b:=by nlinarith
  exact_mod_cast this
 have yW:2≤a:=by exact_mod_cast(show(2:ℝ)≤a by linarith)
 have u5:=ap yW d_;have Fk:2≤À (a:ℝ):=by
  rw[←İ 2];exact Ø (ã 2) (by
   have:=ī;have h2:Á 2=Á 1*Á 1:=by rw[←ą];norm_num
   nlinarith[ã 1])
 have zT:160/À (a:ℝ)≤80:=by rw[Đ (by linarith)];linarith
 set T:=(Ioc a b).filter ò with hT;have DF:T⊆S:=by
  intro p hp;simp only[hT,hS,Å,č,Ä]at hp⊢;refine⟨⟨by omega,hp.1.2⟩,hp.2,?_⟩;have:(a:ℝ)<p:=by exact_mod_cast hp.1.1
  linarith
 have gB:∀p∈S,(0:ℝ)≤1/p:=fun p _=>by positivity
 have FX:∑p∈T,(1:ℝ)/p≤∑p∈S,(1:ℝ)/p:=Ô DF (fun p hp _=>gB p hp);rw[ϛ]at u5;have CI:(b:ℝ)≥Æ Q:=by
  have fO:Æ Q*Æ Q=Q:=Ī (by linarith);have Cf:10≤Æ Q:=by rw[show(10:ℝ)=Æ 100 by rw[show(100:ℝ)=10^2 by norm_num,Ű (by norm_num)]];exact ÿ wd.le
  nlinarith
 have Ar:À Q/2≤À (b:ℝ):=by have:À (Æ Q)=À Q/2:=tL (by linarith);rw[←this];exact Ø (gj.2 (by linarith)) CI
 have u_:À (a:ℝ)≤2*À P:=by
  have h1:(a:ℝ)≤P^2:=by nlinarith
  have:À (P^2)=2*À P:=by rw[ϊ];norm_num
  rw[←this];exact Ø (by linarith) h1
 have CK:0<À P:=Ė (by linarith);have oh:0<À Q:=Ė (by linarith);have lI:0<À (b:ℝ):=by linarith
 have sO:0<À (a:ℝ):=by linarith
 constructor
 ·have ds:∏p∈S,(1-(1:ℝ)/p)≤∏p∈S,Á (-(1/(p:ℝ))):=by
   apply Finset.prod_le_prod
   ·intro p hp;have yb:2≤p:=(Å.1 hp).2.1.two_le;have:(1:ℝ)/p≤1:=by rw[Ō (by positivity)];exact_mod_cast(by omega:1≤p)
    linarith
   ·intro p _;have:=ì (-(1/(p:ℝ)));linarith
  rw[←Real.exp_sum]at ds;refine ds.trans ?_;have hL:À (À (b:ℝ)/À (a:ℝ))-80≤∑p∈S,(1:ℝ)/p:=by linarith
  have h1:Á (∑p∈S,-(1/(p:ℝ)))≤Á (80-À (À (b:ℝ)/À (a:ℝ))):=by apply ď.2;rw[Finset.sum_neg_distrib];linarith
  refine h1.trans ?_;rw[ų,ĥ (by positivity)];rw[div_div_eq_mul_div,ni];have h2:À (a:ℝ)/À (b:ℝ)≤4*(À P/À Q):=by
   rw[Đ lI];calc À (a:ℝ)≤2*À P:=u_
   _=4*(À P/À Q)*(À Q/2):=by field_simp;ring
   _≤4*(À P/À Q)*À (b:ℝ):=by gcongr
  calc Á 80*(À (a:ℝ)/À (b:ℝ))≤Á 80*(4*(À P/À Q)):=by gcongr
  _=4*Á 80*(À P/À Q):=by ring
 ·have y':∑p∈S,(1:ℝ)/p≤∑p∈T,(1:ℝ)/p+1:=by
   have ar:S⊆insert a T:=by
    intro p hp;simp only[hS,hT,Å,Ä,ı,č]at hp⊢;by_cases w3:p=a;·exact Or.inl w3
    ·right;refine⟨⟨?_,hp.1.2⟩,hp.2.1⟩;have h1:P≤(p:ℝ):=hp.2.2;have h2:a≤p:=Ŷ.2 h1;omega
   calc∑p∈S,(1:ℝ)/p≤∑p∈insert a T,(1:ℝ)/p:=Ô ar (fun _ _ _=>by positivity)
   _≤(1:ℝ)/a+∑p∈T,(1:ℝ)/p:=by
    by_cases AQ:a∈T
    ·rw[Finset.insert_eq_of_mem AQ];have:(0:ℝ)≤1/a:=by positivity
     linarith
    ·rw[Š AQ]
   _≤∑p∈T,(1:ℝ)/p+1:=by
    have:(1:ℝ)/a≤1:=by rw[Ō (by linarith)];linarith
    linarith
  have h1:À (À (b:ℝ)/À (a:ℝ))≤À (À Q):=by rw[ĳ lI.ne' sO.ne'];have h2:À (À (b:ℝ))≤À (À Q):=Ø lI (Ø (by linarith) tf);have h3:0≤À (À (a:ℝ)):=ľ (by linarith);linarith
  linarith
lemma fp(X P Q:ℝ)(hX:0≤X)(hP:10<P)(jc:P^2<Q)(Ω:ℕ)(hd:2*Á 1*(À (À Q)+81)≤2*Ω+1):(((Icc 1 ⌊X⌋₊).filter (fun n=>¬∃p:ℕ,p.Prime∧p∣n∧P≤(p:ℝ)∧(p:ℝ)≤Q)).card:ℝ)≤X*(4*Á 80*(À P/À Q))+X*(2*(1/2)^(2*Ω+1))+(2*Ω+2)*(Q+1)^(2*Ω+1):=by
 set S:=(Icc 1 ⌊Q⌋₊).filter (fun p:ℕ=>p.Prime∧P≤(p:ℝ))with hS;have AZ:∀p∈S,p.Prime:=fun p hp=>(Å.1 hp).2.1;have zf:0<Q:=by nlinarith
 have yx:(Icc 1 ⌊X⌋₊).filter (fun n=>¬∃p:ℕ,p.Prime∧p∣n∧P≤(p:ℝ)∧(p:ℝ)≤Q)=(Icc 1 ⌊X⌋₊).filter (fun m=>∀p∈S,¬p∣m):=by
  apply mj;intro n _;constructor;·intro h p hp p6;simp only[hS,Å,Ä]at hp;exact h ⟨p,hp.2.1,p6,hp.2.2,Ò (by exact_mod_cast hp.1.2) (ĵ zf.le)⟩
  ·rintro h⟨p,hp,p6,h1,h2⟩;refine h p ?_ p6;simp only[hS,Å,Ä];exact⟨⟨hp.one_lt.le,ϻ h2⟩,hp,h1⟩
 rw[yx];have hb:=Ξ S AZ ⌊X⌋₊ Ω;simp only at hb;rw[ϛ]at hb;obtain⟨ds,dq⟩:=iw P Q hP jc;rw[←hS]at ds dq;have hM:(⌊X⌋₊:ℝ)≤X:=ĵ hX;have st:0≤∏p∈S,(1-(1:ℝ)/p):=by
  apply cF;intro p hp;have yb:=(AZ p hp).two_le;have:(1:ℝ)/p≤1:=by rw[Ō (by positivity)];exact_mod_cast(by omega:1≤p)
  linarith
 have qK:0≤∑p∈S,(1:ℝ)/p:=ï fun p _=>by positivity
 have oh:0≤À (À Q):=ľ (by rw[←İ 1];exact Ø (ã 1) (by have:=ī;nlinarith));have kL:=eo (∑p∈S,(1:ℝ)/p) qK (2*Ω+1) S.card (by
  have:2*Á 1*(∑p∈S,(1:ℝ)/p)≤2*Á 1*(À (À Q)+81):=by gcongr
  push_cast;linarith) (by omega);have sg:0≤∑k∈Icc (2*Ω+1) S.card,(∑p∈S,(1:ℝ)/p)^k/(ē k:ℝ):=ï fun k _=>by positivity
 have yL:(S.card:ℝ)≤Q:=by
  have h1:S.card≤⌊Q⌋₊:=by
   calc S.card≤(Icc 1 ⌊Q⌋₊).card:=bD _ _
   _=⌊Q⌋₊:=by simp
  exact Ò (by exact_mod_cast h1) (ĵ zf.le)
 have fs:∑k∈Ñ (2*Ω+2),(S.card:ℝ)^k≤(2*Ω+2)*(Q+1)^(2*Ω+1):=by
  calc
  ∑k∈Ñ (2*Ω+2),(S.card:ℝ)^k≤∑k∈Ñ (2*Ω+2),(Q+1)^(2*Ω+1):=by
   refine Í fun k hk=>?_;rw[ĕ]at hk;calc(S.card:ℝ)^k≤(Q+1)^k:=by gcongr;linarith
   _≤(Q+1)^(2*Ω+1):=Ť (by linarith) (by omega)
  _=(2*Ω+2)*(Q+1)^(2*Ω+1):=by rw[Ą,ak,ě];push_cast;ring
 have h1:(⌊X⌋₊:ℝ)*∏p∈S,(1-(1:ℝ)/p)≤X*(4*Á 80*(À P/À Q)):=ŷ hM ds st hX;have h2:(⌊X⌋₊:ℝ)*∑k∈Icc (2*Ω+1) S.card,(∑p∈S,(1:ℝ)/p)^k/(ē k:ℝ)≤X*(2*(1/2)^(2*Ω+1)):=ŷ hM kL sg hX;linarith[hb.2]
lemma jn(r:ℝ)(hr:1000≤r):(6*r+490)*(r^2+2)≤r^4-r:=by nlinarith[Ú (r-1000),Ĉ (by linarith:(0:ℝ)≤r-1000) (by linarith:(0:ℝ)≤r),Ĉ (Ĉ (by linarith:(0:ℝ)≤r-1000) (by linarith:(0:ℝ)≤r)) (by linarith:(0:ℝ)≤r)]
lemma gI:∃ϙ:ℝ,∀X:ℝ,ϙ≤X→2≤À X∧(2*(⌈Á 1*(À (À X)+81)⌉₊:ℝ)+2)*(Á (Æ (À X))+1)^(2*⌈Á 1*(À (À X)+81)⌉₊+1)≤X/À X∧2*(1/2:ℝ)^(2*⌈Á 1*(À (À X)+81)⌉₊+1)≤1/À X:=by
 have e1:∀ᶠX:ℝ in Ů,(10:ℝ)^12≤À X:=ō.eventually (Ĩ _);have e2:∀ᶠX:ℝ in Ů,À (À X)^2≤1*Æ (À X):=ō.eventually (Ļ 2 1 lh);obtain⟨ϙ,dw⟩:=Ψ.1 (e1.and e2);refine⟨max ϙ 1,fun X hX=>?_⟩;obtain⟨a1,a2⟩:=dw X (Ò (ö _ _) hX);set x:=À X with hx;set y:=À x with hy;have mP:2≤x:=by linarith
 have bX:0<X:=by linarith[ù ϙ 1,hX]
 set D:=⌈Á 1*(y+81)⌉₊with hD;have pZ:0≤y:=ľ (by linarith);have C5:Á 1≤3:=by have:=ī;linarith
 have tV:2≤Á 1:=by have:=ì (1:ℝ);linarith
 have zJ:(D:ℝ)≤3*y+244:=by have:=Ϩ (by positivity:(0:ℝ)≤Á 1*(y+81));nlinarith
 have wy:Á 1*(y+81)≤D:=Ŭ _;set sx:=Æ x with xW;set r:=Æ sx with hr;have nR:0≤ sx:=ž _;have sh:sx*sx=x:=Ī (by linarith);have p5:r*r=sx:=Ī nR;have sn:0≤r:=ž _;have lA:1000≤r:=by
  by_contra hc;push_neg at hc;have h1:sx<1000^2:=by nlinarith
  have h2:x<(1000^2)^2:=by nlinarith
  norm_num at h2;linarith
 have BQ:y≤r:=by
  have h1:y^2≤ sx:=by linarith
  nlinarith
 refine⟨by linarith,?_,?_⟩
 ·set E:=Á sx with hE;have wx:1≤E:=q0 nR;have h1:(2*(D:ℝ)+2)≤Á (2*D+2):=by have:=ì (2*(D:ℝ)+2);linarith
  have h2:(E+1)^(2*D+1)≤Á ((2*D+1)*(sx+1)):=by
   have xp:E+1≤Á (sx+1):=by rw[ą];have:(2:ℝ)≤Á 1:=tV;nlinarith
   calc(E+1)^(2*D+1)≤Á (sx+1)^(2*D+1):=by gcongr
   _=Á ((2*D+1)*(sx+1)):=by rw[←aK];push_cast;ring_nf
  have h3:(2*(D:ℝ)+2)*(E+1)^(2*D+1)≤Á ((2*D+2)*(sx+2)):=by
   calc(2*(D:ℝ)+2)*(E+1)^(2*D+1)≤Á (2*D+2)*Á ((2*D+1)*(sx+1)):=ŷ h1 h2 (by positivity) (by positivity)
   _=Á ((2*D+2)+(2*D+1)*(sx+1)):=(ą _ _).symm
   _≤Á ((2*D+2)*(sx+2)):=by apply ď.2;nlinarith
  have h4:(2*(D:ℝ)+2)*(sx+2)≤x-y:=by
   have hp:=jn r lA;have:(2*(D:ℝ)+2)*(sx+2)≤(6*r+490)*(r^2+2):=by
    have:2*(D:ℝ)+2≤6*r+490:=by linarith
    have hs:sx+2=r^2+2:=by rw[←p5];ring
    rw[hs];gcongr
   have z':x=r^4:=by rw[←sh,←p5];ring
   linarith
  have h5:X/x=Á (x-y):=by rw[ų,hx,ĥ bX,hy,ĥ (by linarith)]
  rw[h5];exact h3.trans (ď.2 h4)
 ·have w8:(0.69:ℝ)≤À 2:=by have:=nA;linarith
  have hn:(4:ℝ)*(y+81)≤((2*D+1:ℕ):ℝ):=by push_cast;nlinarith
  have zS:(2:ℝ)^(2*D+1)=Á (((2*D+1:ℕ):ℝ)*À 2):=by rw[aK,ĥ (by norm_num)]
  have yq:À 2≤1:=by have:=gq;linarith
  have fv:y+À 2≤((2*D+1:ℕ):ℝ)*À 2:=by nlinarith
  have Et:2*x≤(2:ℝ)^(2*D+1):=by
   rw[zS];calc 2*x=Á (y+À 2):=by rw[ą,hy,ĥ (by linarith),ĥ (by norm_num)];ring
   _≤_:=ď.2 fv
  rw[qQ,←tK,ä (by positivity) (by linarith)];linarith
lemma fo:∃ϙ:ℝ,∀X P Q:ℝ,ϙ≤X→10<P→P<Q→Q≤Á (Æ (À X))→(((Icc 1 ⌊X⌋₊).filter (fun n=>¬∃p:ℕ,p.Prime∧p∣n∧P≤(p:ℝ)∧(p:ℝ)≤Q)).card:ℝ)≤(4*Á 80+4)*(À P/À Q)*X:=by
 obtain⟨ϙ,dw⟩:=gI;refine⟨max ϙ 1,fun X P Q hX hP jc hQ=>?_⟩;obtain⟨b1,b2,b3⟩:=dw X (Ò (ö _ _) hX);have bX:0<X:=by linarith[ù ϙ 1]
 have CK:1≤À P:=by rw[←İ 1];exact Ø (ã 1) (by have:=ī;linarith)
 have oh:0<À Q:=Ė (by linarith);have xE:0≤À P/À Q:=by positivity
 have ϐ:(((Icc 1 ⌊X⌋₊).filter (fun n=>¬∃p:ℕ,p.Prime∧p∣n∧P≤(p:ℝ)∧(p:ℝ)≤Q)).card:ℝ)≤X:=by have h1:=bD (Icc 1 ⌊X⌋₊) (fun n=>¬∃p:ℕ,p.Prime∧p∣n∧P≤(p:ℝ)∧(p:ℝ)≤Q);rw[aO,Δ]at h1;exact Ò (by exact_mod_cast h1) (ĵ bX.le)
 have hC:(2:ℝ)≤4*Á 80+4:=by have:=ã 80;linarith
 rcases cM Q (P^2)with dN|fv
 ·have h1:À Q≤2*À P:=by
   have:À (P^2)=2*À P:=by rw[ϊ];norm_num
   rw[←this];exact Ø (by linarith) dN
  have h2:1/2≤À P/À Q:=by rw[Ă oh];linarith
  calc _≤X:=ϐ
  _=2*(1/2)*X:=by ring
  _≤(4*Á 80+4)*(À P/À Q)*X:=by gcongr
 ·set D:=⌈Á 1*(À (À X)+81)⌉₊with hD;have yp:À Q≤À X:=by
   have h1:À Q≤Æ (À X):=by rw[←İ (Æ (À X))];exact Ø (by linarith) hQ
   have h2:Æ (À X)≤À X:=by
    have hs:=Ī (show(0:ℝ)≤À X by linarith);have rj:1≤Æ (À X):=by rw[show(1:ℝ)=Æ 1 by simp];exact ÿ (by linarith)
    nlinarith
   linarith
  have hd:2*Á 1*(À (À Q)+81)≤2*D+1:=by
   have h1:À (À Q)≤À (À X):=Ø oh yp;have h2:Á 1*(À (À X)+81)≤D:=Ŭ _;have h3:Á 1*(À (À Q)+81)≤Á 1*(À (À X)+81):=by gcongr
   linarith
  have CR:=fp X P Q bX.le hP fv D hd;have FS:(Q+1)^(2*D+1)≤(Á (Æ (À X))+1)^(2*D+1):=by gcongr;linarith
  have vn:1/À X≤À P/À Q:=by rw[ä (by linarith) oh];nlinarith
  have xS:X*(2*(1/2)^(2*D+1))≤X*(À P/À Q):=by gcongr;exact b3.trans vn
  have xR:(2*(D:ℝ)+2)*(Q+1)^(2*D+1)≤X*(À P/À Q):=by
   calc(2*(D:ℝ)+2)*(Q+1)^(2*D+1)≤(2*(D:ℝ)+2)*(Á (Æ (À X))+1)^(2*D+1):=by gcongr
   _≤X/À X:=b2
   _=X*(1/À X):=by ring
   _≤X*(À P/À Q):=by gcongr
  calc _≤X*(4*Á 80*(À P/À Q))+X*(2*(1/2)^(2*D+1))+(2*D+2)*(Q+1)^(2*D+1):=CR
  _≤X*(4*Á 80*(À P/À Q))+X*(À P/À Q)+X*(À P/À Q):=by linarith
  _≤(4*Á 80+4)*(À P/À Q)*X:=by nlinarith
lemma lr(ė ā:ℝ)(hP:10<ė)(jc:ė<ā)(j:ℕ)(hj:2≤j):10<Á ((j:ℝ)^(4*j)*À ā^(j-1)*À ė)∧Á ((j:ℝ)^(4*j)*À ā^(j-1)*À ė)<Á ((j:ℝ)^(4*j+2)*À ā^j)∧À (Á ((j:ℝ)^(4*j)*À ā^(j-1)*À ė))/À (Á ((j:ℝ)^(4*j+2)*À ā^j))=(À ė/À ā)/(j:ℝ)^2∧(j:ℝ)≤(j:ℝ)^(4*j+2)*À ā^j:=by
 have FY:1<À ė:=by rw[←İ 1];exact q3 (ã 1) (by have:=ī;linarith)
 have DT:À ė<À ā:=q3 (by linarith) jc;have qm:(1:ℝ)≤j:=by exact_mod_cast(by omega:1≤j)
 have CO:(1:ℝ)≤(j:ℝ)^(4*j):=bo qm;have zs:(1:ℝ)≤À ā^(j-1):=bo (by linarith);have mD:À ā^j=À ā^(j-1)*À ā:=by rw[←cL];congr 1;omega
 have j9:(j:ℝ)^(4*j+2)=(j:ℝ)^(4*j)*(j:ℝ)^2:=by rw[uc]
 have xa:(4:ℝ)≤(j:ℝ)^2:=by
  have:(2:ℝ)≤j:=by exact_mod_cast hj
  nlinarith
 refine⟨?_,?_,?_,?_⟩
 ·have h1:À ė≤(j:ℝ)^(4*j)*À ā^(j-1)*À ė:=by have:=ko CO zs;nlinarith
  calc(10:ℝ)<ė:=hP
  _=Á (À ė):=(ĥ (by linarith)).symm
  _≤_:=ď.2 h1
 ·apply Real.exp_lt_exp.2;rw[j9,mD];have lC:0<(j:ℝ)^(4*j)*À ā^(j-1):=by positivity
  have:À ė<(j:ℝ)^2*À ā:=by nlinarith
  nlinarith
 ·rw[İ,İ,j9,mD];have:(0:ℝ)<À ā:=by linarith
  field_simp
 ·rw[j9];have h1:(j:ℝ)≤(j:ℝ)^2:=by nlinarith
  have h2:(1:ℝ)≤À ā^j:=bo (by linarith);have h3:(j:ℝ)^2≤(j:ℝ)^(4*j)*(j:ℝ)^2:=by nlinarith
  nlinarith
lemma ga:o8:=by
 obtain⟨ϙ,dw⟩:=fo;refine⟨2*(4*Á 80+4),max ϙ 1,by positivity,fun X bZ ė ā hX ti th hP jc hQ=>?_⟩;intro S;have y3:1≤X:=Ò (ù _ _) hX;have oM:ϙ≤X:=Ò (ö _ _) hX;set ng:ℝ:=4*Á 80+4 with Bo;set ρ:=À ė/À ā with wX;have xE:0≤ρ:=bz (ľ (by linarith)) (ľ (by linarith));set B:=Á (Æ (À bZ))with hB;have oK:0<bZ:=ă (gj.2 (by linarith)) ti;have xq:B≤Á (Æ (À X)):=ď.2 (ÿ (Ø oK th));set J:=⌊Æ (À bZ)⌋₊+1 with hJ;have jt:∀j:ℕ,1≤j→(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))≤B→j≤J∧(((Icc 1 ⌊X⌋₊).filter (fun n=>¬∃p:ℕ,p.Prime∧p∣n∧(if j=1 then ė else Á ((j:ℝ)^(4*j)*À ā^(j-1)*À ė))≤p∧(p:ℝ)≤(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j)))).card:ℝ)≤ng*(ρ/(j:ℝ)^2)*X:=by
  intro j hj px;by_cases qm:j=1;·subst qm;simp only[if_true]at px⊢;refine⟨by omega,?_⟩;have:=dw X ė ā oM hP jc (px.trans xq);simpa using this
  ·simp only[qm,if_false]at px⊢;obtain⟨f1,f2,f3,f4⟩:=lr ė ā hP jc j (by omega);refine⟨?_,?_⟩
   ·have h1:(j:ℝ)≤Æ (À bZ):=by have:=Ø (ã _) px;rw[İ,hB,İ]at this;linarith
    have:=ϻ h1;omega
   ·have:=dw X _ _ oM f1 f2 (px.trans xq);rw[f3]at this;exact this
 have dq:∑n∈Icc 1 ⌊X⌋₊,Sᶜ.indicator (fun _=>(1:ℝ)) n=(((Icc 1 ⌊X⌋₊).filter (fun n=>n∉S)).card:ℝ):=by rw[Finset.card_filter,ic];refine Ç rfl fun n _=>?_;by_cases hn:n∈S<;>simp[Ķ,hn]
 rw[dq];have ar:(Icc 1 ⌊X⌋₊).filter (fun n=>n∉S)⊆((Icc 1 J).filter (fun j:ℕ=>(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))≤B)).biUnion (fun j:ℕ=>(Icc 1 ⌊X⌋₊).filter (fun n=>¬∃p:ℕ,p.Prime∧p∣n∧(if j=1 then ė else Á ((j:ℝ)^(4*j)*À ā^(j-1)*À ė))≤p∧(p:ℝ)≤(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j)))):=by
  intro n hn;rw[Å]at hn;obtain⟨ye,Cw⟩:=hn;have:∃j:ℕ,1≤j∧(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))≤B∧¬∃p:ℕ,p.Prime∧p∣n∧(if j=1 then ė else Á ((j:ℝ)^(4*j)*À ā^(j-1)*À ė))≤p∧(p:ℝ)≤(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j)):=by by_contra yI;apply Cw;intro j hj px;by_contra kv;exact yI ⟨j,hj,px,kv⟩
  obtain⟨j,hj,px,kv⟩:=this;rw[fR];refine⟨j,?_,?_⟩;·rw[Å,Ä];exact⟨⟨hj,(jt j hj px).1⟩,px⟩
  ·rw[Å];exact⟨ye,kv⟩
 have ϐ:=(ŀ ar).trans Finset.card_biUnion_le;have s9:(((Icc 1 ⌊X⌋₊).filter (fun n=>n∉S)).card:ℝ)≤∑j∈(Icc 1 J).filter (fun j:ℕ=>(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))≤B),(((Icc 1 ⌊X⌋₊).filter (fun n=>¬∃p:ℕ,p.Prime∧p∣n∧(if j=1 then ė else Á ((j:ℝ)^(4*j)*À ā^(j-1)*À ė))≤p∧(p:ℝ)≤(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j)))).card:ℝ):=by exact_mod_cast ϐ
 refine s9.trans ?_;have bX:(0:ℝ)≤X:=by linarith
 calc _≤∑j∈(Icc 1 J).filter (fun j:ℕ=>(if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j))≤B),ng*(ρ/(j:ℝ)^2)*X:=by refine Í fun j hj=>?_;rw[Å,Ä]at hj;exact(jt j hj.1.1 hj.2).2
 _≤∑j∈Icc 1 J,ng*(ρ/(j:ℝ)^2)*X:=Ô (eI _ _) (fun _ _ _=>by positivity)
 _=ng*ρ*X*∑j∈Icc 1 J,((j:ℝ)^2)⁻¹:=by rw[Õ];refine Ç rfl fun j _=>by ring
 _≤ng*ρ*X*2:=by
  gcongr;have zy:Icc 1 J=Ioo 0 (J+1):=by ext j;simp only[Ä,Finset.mem_Ioo];omega
  rw[zy];have:=sum_Ioo_inv_sq_le (α:=ℝ) 0 (J+1);simpa using this
 _=2*ng*ρ*X:=by ring
end
section
open MeasureTheory Set Complex
open scoped FourierTransform
lemma iz(c:ℝ):(1:ℂ)+c*I≠0:=by intro h;have:=eV ja h;simp at this
lemma iy(c:ℝ):(1:ℂ)-c*I≠0:=by intro h;have:=eV ja h;simp at this
lemma gX:Ě (fun x:ℝ=>((Á (-|x|):ℝ):ℂ)):=by fun_prop
lemma iU(x:ℝ)(hx:0<x):(fun x:ℝ=>((Á (-|x|):ℝ):ℂ)) x=Ã ((-1:ℂ)*x):=by simp[ĸ hx,Ź]
lemma iV(x:ℝ)(hx:x≤0):(fun x:ℝ=>((Á (-|x|):ℝ):ℂ)) x=Ã ((1:ℂ)*x):=by simp[Ŕ hx,Ź]
lemma cT:ô (fun x:ℝ=>((Á (-|x|):ℝ):ℂ)):=by
 have h1:ϥ (fun x:ℝ=>((Á (-|x|):ℝ):ℂ)) (kr 0):=by have:=integrableOn_exp_mul_complex_Ioi (a:=-1) (by simp) 0;exact this.congr_fun (fun x hx=>(iU x hx).symm) Ņ
 have h2:ϥ (fun x:ℝ=>((Á (-|x|):ℝ):ℂ)) (wM 0):=by have:=integrableOn_exp_mul_complex_Iic (a:=1) (by simp) 0;exact this.congr_fun (fun x hx=>(iV x hx).symm) ej
 have:=h2.union h1;rwa[nm,integrableOn_univ]at this
lemma ez(ξ:ℝ):𝓕 (fun x:ℝ=>((Á (-|x|):ℝ):ℂ)) ξ=((2/(1+(2*Ð*ξ)^2):ℝ):ℂ):=by
 rw[fe];set g:ℝ→ℂ:=fun v=>Ã (↑(-2*Ð*v*ξ)*Ì)•(fun x:ℝ=>((Á (-|x|):ℝ):ℂ)) v with hg;have sV:ô g:=by
  refine cT.norm.mono' ?_ (È fun v=>?_);·exact(BB (by fun_prop:Ě fun v:ℝ=>Ã (↑(-2*Ð*v*ξ)*Ì)) gX).aestronglyMeasurable
  ·simp only[hg,Ĺ,í];rw[ø,Ř]
 rw[←integral_add_compl (Ņ (a:=(0:ℝ))) sV,compl_Ioi];set c:ℝ:=2*Ð*ξ with hc;have e1:∫v in kr (0:ℝ),g v=∫v in kr (0:ℝ),Ã ((-1-c*I)*v):=by refine Ŝ Ņ fun v hv=>?_;simp only[hg,Ĺ,iU v hv,←Ď];congr 1;rw[hc];push_cast;ring
 have e2:∫v in wM (0:ℝ),g v=∫v in wM (0:ℝ),Ã ((1-c*I)*v):=by refine Ŝ ej fun v hv=>?_;simp only[hg,Ĺ,iV v hv,←Ď];congr 1;rw[hc];push_cast;ring
 rw[e1,e2,integral_exp_mul_complex_Ioi (by simp) 0,integral_exp_mul_complex_Iic (by simp) 0];have h1:=iz c;have h2:=iy c;have h3:(-1:ℂ)-c*I≠0:=by intro h;apply h1;linear_combination-h
 have jw:((1+c^2:ℝ):ℂ)≠0:=by exact_mod_cast(by positivity:(1+c^2:ℝ)≠0)
 have AK:(1:ℂ)+(c:ℂ)^2≠0:=by exact_mod_cast jw
 have Dc:((2/(1+c^2):ℝ):ℂ)=2/(1+(c:ℂ)^2):=by push_cast;ring
 rw[Dc];simp only[e8,aa,Complex.exp_zero];field_simp;linear_combination(-2*(c:ℂ)^2)*q9
lemma cK:ô (𝓕 (fun x:ℝ=>((Á (-|x|):ℝ):ℂ))):=by
 have h:ô fun ξ:ℝ=>((2*(1+(2*Ð*ξ)^2)⁻¹:ℝ):ℂ):=by have:=(ĺ.comp_mul_left' (by positivity:(2*Ð)≠0));exact(this.const_mul 2).ofReal
 refine h.congr (È fun ξ=>?_);rw[ez];push_cast;ring
lemma Ŏ(x:ℝ):∫t:ℝ,Ã (↑(t*x)*I)*((1+t^2:ℝ):ℂ)⁻¹=Ð*Á (-|x|):=by
 have eP:=z3 (BD gX cT cK) x;rw[Real.fourierInv_eq_fourier_neg,fe]at eP;simp only[ez,Ĺ]at eP;set G:ℝ→ℂ:=fun t=>Ã (↑(t*x)*I)*((1+t^2:ℝ):ℂ)⁻¹with hG;have ar:(fun v:ℝ=>Ã (↑(-2*Ð*v*-x)*I)*((2/(1+(2*Ð*v)^2):ℝ):ℂ))=fun v=>2*G (2*Ð*v):=by funext v;simp only[hG];push_cast;ring_nf
 rw[ar,ð,gQ G (2*Ð)]at eP;have pu:0<Ð:=fd;rw[ĸ (inv_pos.2 (by positivity:(0:ℝ)<2*Ð))]at eP;rw[mM]at eP;have kv:((2*Ð)⁻¹:ℝ)≠0:=by positivity
 have:(2:ℂ)*(((2*Ð)⁻¹:ℝ):ℂ)=((Ð:ℝ):ℂ)⁻¹:=by push_cast;field_simp
 calc∫t,G t=(Ð:ℂ)*(2*((((2*Ð)⁻¹:ℝ):ℂ)*∫t,G t)):=by rw[←bG,←bG,bG (Ð:ℂ),this,mul_inv_cancel₀ (by exact_mod_cast pu.ne'),Ř]
 _=_:=by rw[eP]
def Ć(δ:ℝ):ℝ→ℝ:=Ķ (Icc 0 δ) Á
def b9(δ c:ℝ):ℝ:=((Á (2*δ)+1)*Á (-|c|)-Á δ*(Á (-|δ-c|)+Á (-|δ+c|)))/2
lemma aq(c a b:ℝ)(d_:a≤b):∫z in Icc a b,Á (2*z+c)=(Á (2*b+c)-Á (2*a+c))/2:=by
 rw[integral_Icc_eq_integral_Ioc,←à d_];have hd:∀z∈Set.uIcc a b,i_ (fun z=>Á (2*z+c)/2) (Á (2*z+c)) z:=by intro z _;have:=((Bu z).const_mul 2|>.add_const c).exp.div_const 2;exact this.congr_deriv (by simp only[id];ring)
 rw[r0 hd (by exact(by fun_prop:Ě fun z=>Á (2*z+c)).intervalIntegrable a b)];ring
lemma jp(δ:ℝ)(dp:0<δ)(c:ℝ):∫z,Ć δ (z+c)*Ć δ z=b9 δ c:=by
 have ds:(fun z=>Ć δ (z+c)*Ć δ z)=Ķ (Icc 0 δ∩Icc (-c) (δ-c)) (fun z=>Á (2*z+c)):=by
  funext z;simp only[Ć,ŵ,b',bA];by_cases h1:0≤z+c∧z+c≤δ<;>by_cases h2:0≤z∧z≤δ;·rw[aF h1,aF h2,aF ⟨h2,by constructor<;>linarith[h1.1,h1.2]⟩,←ą];ring_nf
  ·rw[Α h2,aa,Α (fun h=>h2 h.1)]
  ·rw[Α h1,eX,Α (fun h=>h1 ⟨by linarith[h.2.1],by linarith[h.2.2]⟩)]
  ·rw[Α h1,eX,Α (fun h=>h2 h.1)]
 rw[ds,i9 (φ.inter φ)];set E:=Á δ with hE;have tt:0<E:=ã δ;rcases cM 0 c with oC|oC
 ·rcases cM c δ with s5|s5
  ·have gz:Icc 0 δ∩Icc (-c) (δ-c)=Icc 0 (δ-c):=by
    ext z;simp only[bA,b'];constructor;·rintro⟨⟨a,_⟩,⟨_,d⟩⟩;exact⟨a,d⟩
    ·rintro⟨a,d⟩;exact⟨⟨a,by linarith⟩,⟨by linarith,d⟩⟩
   rw[gz,aq c 0 (δ-c) (by linarith),b9,é oC,é (by linarith:0≤δ-c),é (by linarith:0≤δ+c)];have e1:Á (2*(δ-c)+c)=E^2/Á c:=by rw[show 2*(δ-c)+c=δ+δ-c by ring,ų,ą];ring
   have e2:Á (2*0+c)=Á c:=by ring_nf
   have e3:Á (2*δ)=E^2:=by rw[fD,ą];ring
   have e4:Á (-(δ-c))=Á c/E:=by rw[show-(δ-c)=c-δ by ring,ų]
   have e5:Á (-(δ+c))=1/(E*Á c):=by rw[Ε,ą];ring
   rw[e1,e2,e3,e4,e5,Ε];have:=ã c;field_simp;ring
  ·have gz:Icc 0 δ∩Icc (-c) (δ-c)=∅:=by ext z;simp only[bA,b',lk,g1];rintro⟨⟨a,_⟩,⟨_,d⟩⟩;linarith
   rw[gz,kt,pG,b9,é oC,mc (by linarith:δ-c<0),é (by linarith:0≤δ+c)];have e3:Á (2*δ)=E^2:=by rw[fD,ą];ring
   have e4:Á (-(-(δ-c)))=E/Á c:=by rw[ud,ų]
   have e5:Á (-(δ+c))=1/(E*Á c):=by rw[Ε,ą];ring
   rw[e3,e4,e5,Ε];have:=ã c;field_simp;ring
 ·rcases cM (-δ) c with s5|s5
  ·have gz:Icc 0 δ∩Icc (-c) (δ-c)=Icc (-c) δ:=by
    ext z;simp only[bA,b'];constructor;·rintro⟨⟨_,b⟩,⟨c',_⟩⟩;exact⟨c',b⟩
    ·rintro⟨a,b⟩;exact⟨⟨by linarith,b⟩,⟨a,by linarith⟩⟩
   rw[gz,aq c (-c) δ (by linarith),b9,mc oC,é (by linarith:0≤δ-c),é (by linarith:0≤δ+c)];have e1:Á (2*δ+c)=E^2*Á c:=by rw[ą,fD,ą];ring
   have e2:Á (2*-c+c)=1/Á c:=by rw[show 2*-c+c=-c by ring,Ε];ring
   have e3:Á (2*δ)=E^2:=by rw[fD,ą];ring
   have e4:Á (-(δ-c))=Á c/E:=by rw[show-(δ-c)=c-δ by ring,ų]
   have e5:Á (-(δ+c))=1/(E*Á c):=by rw[Ε,ą];ring
   rw[e1,e2,e3,e4,e5,ud];have:=ã c;field_simp;ring
  ·have gz:Icc 0 δ∩Icc (-c) (δ-c)=∅:=by ext z;simp only[bA,b',lk,g1];rintro⟨⟨_,b⟩,⟨c',_⟩⟩;linarith
   rw[gz,kt,pG,b9,mc oC,é (by linarith:0≤δ-c),mc (by linarith:δ+c<0)];have e3:Á (2*δ)=E^2:=by rw[fD,ą];ring
   have e4:Á (-(δ-c))=Á c/E:=by rw[show-(δ-c)=c-δ by ring,ų]
   have e5:Á (-(-(δ+c)))=E*Á c:=by rw[ud,ą]
   rw[e3,e4,e5,ud];have:=ã c;field_simp;ring
def Ū(δ t:ℝ):ℝ:=((Á (2*δ)+1)-2*Á δ*Ŵ (δ*t))/(1+t^2)
lemma ŭ(x:ℝ):ô fun t:ℝ=>Ã (↑(t*x)*I)*((1+t^2:ℝ):ℂ)⁻¹:=by
 refine ĺ.mono' ?_ (È fun t=>?_);·exact(d4 (by fun_prop) (fh (by fun_prop) (fun t=>by exact_mod_cast(by positivity:(1+t^2:ℝ)≠0)))).aestronglyMeasurable
 ·rw[í,ø,Ř,bp,Û,Ï (by positivity)]
lemma gH(δ:ℝ)(c:ℝ):∫t:ℝ,Ã (↑(-(t*c))*I)*(Ū δ t:ℂ)=(2*Ð*b9 δ c:ℝ):=by
 have fu:∀t:ℝ,Ã (↑(-(t*c))*I)*(Ū δ t:ℂ)=((Á (2*δ)+1:ℝ):ℂ)*(Ã (↑(t*-c)*I)*((1+t^2:ℝ):ℂ)⁻¹)-(Á δ:ℂ)*(Ã (↑(t*(δ-c))*I)*((1+t^2:ℝ):ℂ)⁻¹+Ã (↑(t*-(δ+c))*I)*((1+t^2:ℝ):ℂ)⁻¹):=by
  intro t;have hd:(1:ℂ)+(t:ℂ)^2≠0:=by exact_mod_cast(by positivity:(1+t^2:ℝ)≠0)
  simp only[Ū];push_cast;rw[Complex.cos];have f1:Ã (↑t*(↑δ-↑c)*I)=Ã (-(↑t*↑c)*I)*Ã (↑δ*↑t*I):=by rw[←Ď];congr 1;ring
  have f2:Ã (↑t*-(↑δ+↑c)*I)=Ã (-(↑t*↑c)*I)*Ã (-(↑δ*↑t)*I):=by rw[←Ď];congr 1;ring
  have f3:Ã (↑t*-↑c*I)=Ã (-(↑t*↑c)*I):=by congr 1;ring
  rw[f1,f2,f3];field_simp
 simp_rw[fu];rw[po (by exact(ŭ (-c)).const_mul _) (by exact((ŭ (δ-c)).add (ŭ (-(δ+c)))).const_mul _),ð,ð,aY (ŭ (δ-c)) (ŭ (-(δ+c))),Ŏ,Ŏ,Ŏ,ek,ek,b9];push_cast;ring
lemma š(δ z:ℝ):0≤Ć δ z:=by unfold Ć;exact Ρ (fun _ _=>(ã _).le) z
lemma di(δ z:ℝ):Ć δ z≤Á δ:=by
 unfold Ć;rw[ŵ];split_ifs with h;·exact ď.2 h.2
 ·exact(ã δ).le
lemma ſ(δ:ℝ):ó (Ć δ):=Real.measurable_exp.indicator φ
lemma cc(δ a:ℝ):ô fun v=>Ć δ (a-v):=by have h:ô (Ć δ):=(Real.continuous_exp.integrableOn_Icc).integrable_indicator φ;exact h.comp_sub_left a
lemma db(δ t:ℝ):|Ū δ t|≤(Á δ+1)^2*(1+t^2)⁻¹:=by
 unfold Ū;have hd:0<1+t^2:=by positivity
 rw[jH,ĸ hd,Ş];gcongr;have hc:=Real.abs_cos_le_one (δ*t);have he:=ã δ;have e2:Á (2*δ)=Á δ^2:=by rw[fD,ą];ring
 rw[e2,ϛ];constructor<;>nlinarith[ϛ.1 hc]
lemma l8(δ c:ℝ):ô fun t:ℝ=>Ã (↑(-(t*c))*I)*(Ū δ t:ℂ):=by
 refine(ĺ.const_mul ((Á δ+1)^2)).mono' ?_ (È fun t=>?_);·refine(d4 (by fun_prop) ?_).aestronglyMeasurable;unfold Ū;refine cO.comp (σ (by fun_prop) (by fun_prop) (fun t=>by positivity))
 ·rw[í,ø,Ř,Û,ģ];exact db δ t
lemma ox(δ:ℝ)(dp:0<δ)(M:ý ℕ)(Ι:ℕ→ℝ)(b:ℕ→ℂ):∫v,‖∑m∈M,b m*(Ć δ (Ι m-v):ℂ)‖^2=(1/(2*Ð))*∫t,‖∑m∈M,b m*Ã (↑(-(t*Ι m))*I)‖^2*Ū δ t:=by
 have fO:∀w:ℂ,((‖w‖^2:ℝ):ℂ)=w*(Ý ℂ) w:=by intro w;rw[Ϣ,ŉ]
 apply jL;have hL:((∫v,‖∑m∈M,b m*(Ć δ (Ι m-v):ℂ)‖^2:ℝ):ℂ)=∑m∈M,∑n∈M,b m*(Ý ℂ) (b n)*(b9 δ (Ι m-Ι n):ℂ):=by
  rw[←ω];simp_rw[fO,jE,ϒ,ĩ,Ĵ];have a9:∀m n:ℕ,ô fun v:ℝ=>b m*(Ć δ (Ι m-v):ℂ)*((Ý ℂ) (b n)*(Ć δ (Ι n-v):ℂ)):=by
   intro m n;refine((cc δ (Ι n)).const_mul (‖b m‖*‖b n‖*Á δ)).mono' ?_ ?_;·exact(((by fun_prop:Ě fun _:ℝ=>b m).aestronglyMeasurable.mul (ñ.comp ((ſ δ).comp (Ê.sub þ))).aestronglyMeasurable).mul ((by fun_prop:Ě fun _:ℝ=>(Ý ℂ) (b n)).aestronglyMeasurable.mul (ñ.comp ((ſ δ).comp (Ê.sub þ))).aestronglyMeasurable))
   ·refine È fun v=>?_;rw[í,í,í,Û,Û,ϗ,Ï (š _ _),Ï (š _ _)];have h1:=di δ (Ι m-v);have h2:=š δ (Ι n-v);have:=Þ (b m);have:=Þ (b n);calc‖b m‖*Ć δ (Ι m-v)*(‖b n‖*Ć δ (Ι n-v))=‖b m‖*‖b n‖*Ć δ (Ι m-v)*Ć δ (Ι n-v):=by ring
    _≤‖b m‖*‖b n‖*Á δ*Ć δ (Ι n-v):=by gcongr
  rw[Ŗ _ (fun m _=>ŗ _ (fun n _=>a9 m n))];refine Ç rfl fun m _=>?_;rw[Ŗ _ (fun n _=>a9 m n)];refine Ç rfl fun n _=>?_;have e:(fun v:ℝ=>b m*(Ć δ (Ι m-v):ℂ)*((Ý ℂ) (b n)*(Ć δ (Ι n-v):ℂ)))=fun v=>(b m*(Ý ℂ) (b n))*((Ć δ (Ι m-v)*Ć δ (Ι n-v):ℝ):ℂ):=by funext v;push_cast;ring
  rw[e,ð,ω];congr 2;have:=mL (fun z=>Ć δ (z+(Ι m-Ι n))*Ć δ z) (μ:=Ë) (Ι n);rw[←jp δ dp (Ι m-Ι n),←this];congr 1;funext v;congr 2;ring
 have hR:(((1/(2*Ð))*∫t,‖∑m∈M,b m*Ã (↑(-(t*Ι m))*I)‖^2*Ū δ t:ℝ):ℂ)=∑m∈M,∑n∈M,b m*(Ý ℂ) (b n)*(b9 δ (Ι m-Ι n):ℂ):=by
  rw[ϭ,←ω];have ov:∀(t x:ℝ),(Ý ℂ) (Ã (↑(-(t*x))*I))=Ã (↑(t*x)*I):=by intro t x;rw[←ax,ϒ,ĩ,bd];push_cast;ring_nf
  have hint:∀m n:ℕ,ô fun t:ℝ=>b m*(Ý ℂ) (b n)*(Ã (↑(-(t*(Ι m-Ι n)))*I)*(Ū δ t:ℂ)):=fun m n=>(l8 δ (Ι m-Ι n)).const_mul _;have e:∀t:ℝ,(((‖∑m∈M,b m*Ã (↑(-(t*Ι m))*I)‖^2*Ū δ t:ℝ)):ℂ)=∑m∈M,∑n∈M,b m*(Ý ℂ) (b n)*(Ã (↑(-(t*(Ι m-Ι n)))*I)*(Ū δ t:ℂ)):=by
   intro t;rw[ϭ,fO,jE,Ĵ,Ζ];refine Ç rfl fun m _=>?_;rw[Ζ];refine Ç rfl fun n _=>?_;rw[ϒ,ov];have:Ã (↑(-(t*(Ι m-Ι n)))*I)=Ã (↑(-(t*Ι m))*I)*Ã (↑(t*Ι n)*I):=by rw[←Ď];congr 1;push_cast;ring
   rw[this];ring
  simp_rw[e];rw[Ŗ _ (fun m _=>ŗ _ (fun n _=>hint m n)),Õ];refine Ç rfl fun m _=>?_;rw[Ŗ _ (fun n _=>hint m n),Õ];refine Ç rfl fun n _=>?_;rw[ð,gH];have pu:(Ð:ℂ)≠0:=by exact_mod_cast qY
  push_cast;field_simp
 rw[hL,hR]
lemma iY(δ t:ℝ):(Á (2*δ)+1)-2*Á δ*Ŵ (δ*t)=(Á δ-1)^2+2*Á δ*(1-Ŵ (δ*t)):=by rw[show Á (2*δ)=Á δ^2 by rw[fD,ą];ring];ring
lemma aN(δ t:ℝ):0≤Ū δ t:=by unfold Ū;rw[iY];have:=q4 (δ*t);have:=ã δ;positivity
lemma kk(δ t:ℝ)(dp:0≤δ):Ū δ t≤Á (2*δ)*δ^2:=by
 unfold Ū;rw[iY,Đ (by positivity)];have hE:=ã δ;have h1:Á δ-1≤δ*Á δ:=by
  have:=ì (-δ);have h2:Á (-δ)*Á δ=1:=by rw[←ą];simp
  nlinarith
 have h0:0≤Á δ-1:=by linarith[ì δ]
 have hc:1-Ŵ (δ*t)≤(δ*t)^2/2:=by have:=Ϧ (x:=δ*t);linarith
 have xp:Á (2*δ)=Á δ^2:=by rw[fD,ą];ring
 have wx:1≤Á δ:=by linarith[ì δ]
 rw[xp];have fO:(Á δ-1)^2≤(δ*Á δ)^2:=Ö h0 h1 2;have:2*Á δ*(1-Ŵ (δ*t))≤Á δ*(δ*t)^2:=by nlinarith
 nlinarith[Ú (δ*t),Ú δ]
lemma jB(δ t:ℝ):t^2*Ū δ t≤(Á δ+1)^2:=by
 have hd:0<1+t^2:=by positivity
 have h:=db δ t;have h0:=aN δ t;rw[é h0]at h;have:t^2*Ū δ t≤(1+t^2)*Ū δ t:=by nlinarith
 calc t^2*Ū δ t≤(1+t^2)*Ū δ t:=this
 _≤(1+t^2)*((Á δ+1)^2*(1+t^2)⁻¹):=by gcongr
 _=(Á δ+1)^2:=by field_simp
def ό(M:ý ℕ)(a:ℕ→ℂ)(δ y:ℝ):ℂ:=∑m∈M,a m*(if y≤(m:ℝ)∧(m:ℝ)≤y*Á δ then 1 else 0)
lemma cW(M:ý ℕ)(hM:∀m∈M,0< m)(a:ℕ→ℂ)(δ y:ℝ)(hy:0<y):ό M a δ y=(y:ℂ)*∑m∈M,(a m/(m:ℂ))*(Ć δ (À m-À y):ℂ):=by
 unfold ό;rw[Õ];refine Ç rfl fun m hm=>?_;have ld:(0:ℝ)< m:=by exact_mod_cast hM m hm
 have vr:(y≤(m:ℝ)∧(m:ℝ)≤y*Á δ)↔(0≤À m-À y∧À m-À y≤δ):=by
  have hl:À (y*Á δ)=À y+δ:=by rw[ug hy.ne' (ã δ).ne',İ]
  constructor;·rintro⟨h1,h2⟩;refine⟨ţ.2 (Ø hy h1),?_⟩;have:=Ø ld h2;linarith
  ·rintro⟨h1,h2⟩;refine⟨(no hy ld).1 (by linarith),?_⟩;exact(no ld (by positivity)).1 (by linarith)
 unfold Ć;rw[ŵ];simp only[b'];by_cases h:y≤(m:ℝ)∧(m:ℝ)≤y*Á δ
 ·rw[aF h,aF (vr.1 h),ų,ĥ ld,ĥ hy];have BS:(y:ℂ)≠0:=by exact_mod_cast hy.ne'
  have lF:(m:ℂ)≠0:=by exact_mod_cast ld.ne'
  push_cast;field_simp
 ·rw[Α h,Α (fun h'=>h (vr.2 h'))];simp
lemma jh(δ:ℝ)(dp:0<δ)(M:ý ℕ)(hM:∀m∈M,0< m)(a:ℕ→ℂ)(ϑ Ŧ:ℝ)(jV:0<ϑ)(hY:ϑ≤Ŧ):∫y in ϑ..Ŧ,‖ό M a δ y‖^2≤Ŧ^3*((1/(2*Ð))*∫t,‖∑m∈M,(a m/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2*Ū δ t):=by
 set b:ℕ→ℂ:=fun m=>a m/(m:ℂ)with hb;set F:ℝ→ℂ:=fun v=>∑m∈M,b m*(Ć δ (À m-v):ℂ)with hF;rw[←ox δ dp M (fun m=>À m) b];set B0:ℝ:=∑m∈M,‖b m‖*Á δ with tw;have zI:∀v,‖F v‖≤∑m∈M,‖b m‖*Ć δ (À m-v):=by intro v;refine(Ĭ _ _).trans (dR (Ç rfl fun m _=>?_));rw[í,Û,Ï (š _ _)]
 have o2:ô fun v=>∑m∈M,‖b m‖*Ć δ (À m-v):=ŗ _ fun m _=>(cc δ _).const_mul _;have zG:∀v,∑m∈M,‖b m‖*Ć δ (À m-v)≤B0:=fun v=>Í fun m _=>É (di _ _) (Þ _);have D_:ó F:=Į M (fun m _=>Ê.mul (ñ.comp ((ſ δ).comp (Ê.sub þ))));have iR:AEStronglyMeasurable F:=D_.aestronglyMeasurable;have iS:ô fun v=>‖F v‖^2:=by refine(o2.const_mul B0).mono' (iR.norm.pow 2) (È fun v=>?_);rw[Ï (by positivity)];have h1:=zI v;have h2:=zG v;have h0:0≤‖F v‖:=Þ _;nlinarith
 have iE:∫y in ϑ..Ŧ,‖ό M a δ y‖^2=∫y in kr ϑ,(wM Ŧ).indicator (fun y=>‖ό M a δ y‖^2) y:=by rw[à hY,pF ej,Bw]
 rw[iE,←ĥ jV,←pH];have js:∀x:ℝ,Á x•(wM Ŧ).indicator (fun y=>‖ό M a δ y‖^2) (Á x)≤Ŧ^3*‖F x‖^2:=by
  intro x;rw[Ĺ,ŵ];split_ifs with h
  ·rw[cW M hM a δ _ (ã x),İ,í,Û,Ï (ã x).le];have hx:Á x≤Ŧ:=h;have he:=ã x;have:Á x*(Á x*‖F x‖)^2=Á x^3*‖F x‖^2:=by ring
   rw[this];gcongr
  ·rw[aa];exact Ĉ (l' (by linarith) 3) (Ú _)
 calc∫x in kr (À ϑ),Á x•(wM Ŧ).indicator (fun y=>‖ό M a δ y‖^2) (Á x)≤∫x in kr (À ϑ),Ŧ^3*‖F x‖^2:=by refine eY (È fun x=>?_) (iS.const_mul _).integrableOn (È js);simp only[wN,Ĺ];exact Ĉ (ã x).le (Ρ (fun _ _=>by positivity) _)
 _≤∫x,Ŧ^3*‖F x‖^2:=bI (iS.const_mul _) (È fun x=>Ĉ (l' (by linarith) 3) (Ú _))
 _=Ŧ^3*∫x,‖F x‖^2:=ð _ _
lemma aR(g:ℝ→ℝ)(sW:∀t,0≤g t)(xf:Ě g)(G0:ℝ)(pv:∀t,g t≤G0)(H B:ℝ)(hH:0<H)(hB:∀T:ℝ,H≤T→∫t in T..(2*T),g t≤B*(T/H)):∫t in kr H,g t*(H^2/t^2)≤2*B:=by
 have hint:ϥ (fun t=>g t*(H^2/t^2)) (kr H):=by
  have h2:ϥ (fun t:ℝ=>t^(-2:ℝ)) (kr H):=dB (by norm_num) hH;refine(h2.const_mul (G0*H^2)).mono' ?_ ?_;·exact(xf.measurable.mul (Ê.div (þ.pow_const 2))).aestronglyMeasurable
  ·refine(Ā Ņ).2 (È fun t ht=>?_);have mq:0<t:=qS hH ht;rw[Ï (Ĉ (sW t) (by positivity)),gk mq.le,ky,Ş];have:=pv t;have hp:0≤H^2*(t^2)⁻¹:=by positivity
   nlinarith
 have tw:0≤B:=by have:=hB H Ο;have gB:0≤∫t in H..(2*H),g t:=â (by linarith) (fun t _=>sW t);have:0≤B*(H/H):=Ò gB this;rwa[qW hH.ne',ł]at this
 set a:ℕ→ℝ:=fun k=>2^k*H with ha;have yn:=intervalIntegral_tendsto_integral_Ioi H hint (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)|>.atTop_mul_const hH);refine le_of_tendsto' yn fun K=>?_;have a_:∀k:ℕ,∫t in a k..a (k+1),g t*(H^2/t^2)≤B*(1/2)^k:=by
  intro k;have v2:H≤a k:=by simp only[ha];have:(1:ℝ)≤2^k:=bo (by norm_num);nlinarith
  have v1:0<a k:=ă hH v2;have uI:a (k+1)=2*a k:=by simp only[ha];ring
  rw[uI];calc
  ∫t in a k..(2*a k),g t*(H^2/t^2)≤∫t in a k..(2*a k),g t*(H^2/a k^2):=by
   refine ċ (by linarith) ?_ ?_ fun t ht=>?_;·rw[å (by linarith)];exact hint.mono_set (fun t ht=>dQ v2 ht.1)
   ·exact(xf.mul Ϲ).intervalIntegrable _ _
   ·have mq:0<t:=ă v1 ht.1;apply É _ (sW t);apply Ü (by positivity) (by positivity);exact Ö v1.le ht.1 2
  _=(H^2/a k^2)*∫t in a k..(2*a k),g t:=by rw[←ê];congr 1;funext t;ring
  _≤(H^2/a k^2)*(B*(a k/H)):=by gcongr;exact hB (a k) v2
  _=B*(1/2)^k:=by
   simp only[ha];field_simp;have:(2:ℝ)^k*(1/2)^k=1:=by rw[←g0];norm_num
   linear_combination(-B)*this
 have D1:∀k<K,ç (fun t=>g t*(H^2/t^2)) Ë (a k) (a (k+1)):=by
  intro k _;have v2:H≤a k:=by simp only[ha];have:(1:ℝ)≤2^k:=bo (by norm_num);nlinarith
  have eF:a k≤a (k+1):=by simp only[ha];rw[cL];nlinarith[lg (by norm_num:(0:ℝ)<2) k]
  rw[å eF];exact hint.mono_set (fun t ht=>dQ v2 ht.1)
 have h0:a 0=H:=by simp[ha]
 have dq:=bH D1;rw[h0]at dq;have hK:a K=2^K*H:=rfl;rw[←hK,←dq];calc∑k∈Ñ K,∫t in a k..a (k+1),g t*(H^2/t^2)≤∑k∈Ñ K,B*(1/2)^k:=Í fun k _=>a_ k
 _=B*∑k∈Ñ K,(1/2:ℝ)^k:=by rw[Õ]
 _≤B*2:=by gcongr;have:=sum_geometric_two_le K;simpa using this
 _=2*B:=by ring
def ŧ(H t:ℝ):ℝ:=if t^2≤H^2 then 1 else H^2/t^2
lemma e9(H t:ℝ):0≤ŧ H t:=by unfold ŧ;split_ifs<;>positivity
lemma jg(H t:ℝ):ŧ H t≤1:=by
 unfold ŧ;split_ifs with h;·exact Ο
 ·push_neg at h;rw[Ō (dQ (Ú H) h)];exact h.le
lemma lq(H t:ℝ):ŧ H (-t)=ŧ H t:=by simp[ŧ]
lemma kC(H:ℝ):ó (ŧ H):=ς (ŋ (þ.pow_const 2) Ê) Ê (Ê.div (þ.pow_const 2))
lemma iv(H:ℝ)(hH:1≤H):ô (ŧ H):=by
 refine(ĺ.const_mul (2*H^2)).mono' (kC H).aestronglyMeasurable (È fun t=>?_);rw[Ï (e9 H t)];have hd:0<1+t^2:=by positivity
 unfold ŧ;split_ifs with ht;·rw[←Ş,Ă hd];nlinarith
 ·push_neg at ht;have mq:0<t^2:=by nlinarith
  rw[←Ş,ä mq hd];nlinarith[Ĉ (Ú H) (by nlinarith:(0:ℝ)≤t^2-1)]
lemma ji(f:ℝ→ℝ)(kS:∀t,0≤f t)(m7:Ě f)(F0:ℝ)(h9:∀t,f t≤F0)(H B:ℝ)(hH:1≤H)(hB:∀T:ℝ,H≤T→H/T*((∫t in(-(2*T))..(-T),f t)+∫t in T..(2*T),f t)≤B):∫t,f t*ŧ H t≤(∫t in(-H)..H,f t)+4*B:=by
 have o1:0<H:=by linarith
 have hint:ô fun t=>f t*ŧ H t:=(iv H hH).bdd_mul (c:=F0) m7.aestronglyMeasurable (È fun t=>by rw[Ï (kS t)];exact h9 t)|>.congr (È fun t=>by ring);have rh:∀g:ℝ→ℝ,(∀t,0≤g t)→Ě g→(∀t,g t≤F0)→(∀T:ℝ,H≤T→∫t in T..(2*T),g t≤B*(T/H))→∫t in kr H,g t*ŧ H t≤2*B:=by
  intro g sW xf pv CW;have:=aR g sW xf F0 pv H B o1 CW;refine Ò (dR (Ŝ Ņ fun t ht=>?_)) this;have uF:H<t:=ht;have:¬t^2≤H^2:=by push_neg;nlinarith
  simp only[ŧ,Α this]
 have a_:∀T:ℝ,H≤T→(∫t in(-(2*T))..(-T),f t)+∫t in T..(2*T),f t≤B*(T/H):=by
  intro T hT;have lX:0<T:=by linarith
  have:=hB T hT;rw[tJ,Đ lX]at this;rw[ū,Ă o1];linarith
 have lC:∀T:ℝ,H≤T→∫t in T..(2*T),f t≤B*(T/H):=by intro T hT;have:=a_ T hT;have:0≤∫t in(-(2*T))..(-T),f t:=â (by linarith) fun t _=>kS t;linarith
 have p':∀T:ℝ,H≤T→∫t in T..(2*T),f (-t)≤B*(T/H):=by intro T hT;have:=a_ T hT;rw[dF (fun t=>f t)];have:0≤∫t in T..(2*T),f t:=â (by linarith) fun t _=>kS t;rw[show-(2*T)=-(2*T)from rfl];linarith
 have h1:=rh f kS m7 h9 lC;have h2:=rh (fun t=>f (-t)) (fun t=>kS _) (m7.comp continuous_neg) (fun t=>h9 _) p';have Ν:∫t,f t*ŧ H t=(∫t in wM (-H),f t*ŧ H t)+(∫t in Ioc (-H) H,f t*ŧ H t)+∫t in kr H,f t*ŧ H t:=by rw[←aL (eW (ph _)) ĉ hint.integrableOn hint.integrableOn,cN (by linarith),←aL (nn Ο) Ņ hint.integrableOn hint.integrableOn,nm,kA]
 have yj:∫t in Ioc (-H) H,f t*ŧ H t≤∫t in(-H)..H,f t:=by
  rw[à (by linarith)];refine ŕ hint.integrableOn (m7.integrableOn_Icc.mono_set ζ) ĉ fun t _=>?_;calc f t*ŧ H t≤f t*1:=É (jg H t) (kS t)
  _=f t:=ł _
 have Au:∫t in wM (-H),f t*ŧ H t≤2*B:=by
  have e:∫t in wM (-H),f t*ŧ H t=∫t in kr H,f (-t)*ŧ H t:=by rw[←pA H (fun x=>f x*ŧ H x)];simp only[lq]
  rw[e];exact h2
 linarith
lemma fc(m:ℕ)(hm:0< m)(t:ℝ):(m:ℂ)^(-(1+Ì*t))=1/(m:ℂ)*Ã (↑(-(t*À m))*I):=by
 have ld:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
 have d9:r4 (m:ℂ)=((À m:ℝ):ℂ):=by rw[show(m:ℂ)=((m:ℝ):ℂ)by push_cast;rfl,mm (Ğ m)]
 rw[ca ld,d9];have:((À m:ℝ):ℂ)*-(1+Ì*t)=-((À m:ℝ):ℂ)+↑(-(t*À m))*I:=by push_cast;ring
 rw[this,Ď,Complex.exp_neg,←Ź,ĥ (by exact_mod_cast hm)];push_cast;ring
lemma nf(u U H t:ℝ)(hu:0<u)(B6:u≤U)(wb:U≤3)(wa:1≤U*H):Ū (À (1+u)) t≤25*U^2*ŧ H t:=by
 have rQ:0<U:=ă hu B6;set δ:=À (1+u)with dp;have jq:0≤δ:=ľ (by linarith);have BN:δ≤u:=by have:=Ù (by linarith:(0:ℝ)<1+u);linarith
 have gC:Á δ=1+u:=ĥ (by linarith);have h1:=kk δ t jq;have h2:=jB δ t;have zf:=aN δ t;rw[gC]at h2;have tV:Á (2*δ)=(1+u)^2:=by rw[fD,ą,gC];ring
 rw[tV]at h1;have hA:Ū δ t≤16*U^2:=by
  calc Ū δ t≤(1+u)^2*δ^2:=h1
  _≤4^2*U^2:=by gcongr<;>nlinarith
  _=16*U^2:=by ring
 unfold ŧ;split_ifs with hw;·linarith
 ·push_neg at hw;have nQ:0<t^2:=dQ (Ú H) hw;have Ej:t^2*Ū δ t≤25:=by nlinarith
  rw[ū,Ă nQ];have:1≤U^2*H^2:=by nlinarith
  nlinarith
def ũ(M:ý ℕ)(a:ℕ→ℂ)(x u:ℝ):ℂ:=∑m∈M,a m*(if x≤(m:ℝ)∧(m:ℝ)≤x*(1+u)then 1 else 0)
def Ũ(M:ý ℕ)(a:ℕ→ℂ)(x u:ℝ):ℂ:=∑m∈M,a m*(if x<(m:ℝ)∧(m:ℝ)≤x*(1+u)then 1 else 0)
lemma cX(M:ý ℕ)(a:ℕ→ℂ):ó (ú (ũ M a)):=by
 have:ú (ũ M a)=fun p:ℝ×ℝ=>∑m∈M,a m*(if p.1≤(m:ℝ)∧(m:ℝ)≤p.1*(1+p.2)then(1:ℂ)else 0):=by funext p;rfl
 rw[this];refine Į M fun m _=>Ê.mul (ς ?_ Ê Ê);exact(ŋ ń Ê).inter (ŋ Ê (ń.mul (Ê.add ϸ)))
lemma bP(M:ý ℕ)(a:ℕ→ℂ):ó (ú (Ũ M a)):=by
 have:ú (Ũ M a)=fun p:ℝ×ℝ=>∑m∈M,a m*(if p.1<(m:ℝ)∧(m:ℝ)≤p.1*(1+p.2)then(1:ℂ)else 0):=by funext p;rfl
 rw[this];refine Į M fun m _=>Ê.mul (ς ?_ Ê Ê);exact(eU ń Ê).inter (ŋ Ê (ń.mul (Ê.add ϸ)))
lemma dW(p:Prop)[Decidable p]:‖(if p then(1:ℂ)else 0)‖≤1:=by split_ifs<;>simp
lemma b8(M:ý ℕ)(a:ℕ→ℂ)(x u:ℝ):‖ũ M a x u‖≤∑m∈M,‖a m‖:=by refine(Ĭ _ _).trans (Í fun m _=>?_);rw[í];exact pf (Þ _) (dW _)
lemma bc(M:ý ℕ)(a:ℕ→ℂ)(x u:ℝ):‖Ũ M a x u‖≤∑m∈M,‖a m‖:=by refine(Ĭ _ _).trans (Í fun m _=>?_);rw[í];exact pf (Þ _) (dW _)
lemma eA(M:ý ℕ)(a:ℕ→ℂ)(x u:ℝ)(hu:-1<u):ũ M a x u=ό M a (À (1+u)) x:=by unfold ũ ό;rw[ĥ (by linarith)]
lemma nd(M:ý ℕ)(a:ℕ→ℂ)(u:ℝ):(fun x=>‖Ũ M a x u‖^2)=ᵐ[Ë]fun x=>‖ũ M a x u‖^2:=by
 have jv:((M.image (fun m:ℕ=>(m:ℝ))):iq ℝ).Finite:=Finset.finite_toSet _;refine(Filter.eventually_of_mem (wU.2 (jv.measure_zero Ë)) ?_);intro x hx;simp only[pB,Finset.coe_image,Set.mem_image,cH,not_exists,not_and]at hx;have:Ũ M a x u=ũ M a x u:=by
  unfold Ũ ũ;refine Ç rfl fun m hm=>?_;have kv:x≠(m:ℝ):=fun h=>hx m hm h.symm;congr 1;by_cases h:x≤(m:ℝ);·have h':x<(m:ℝ):=ma h kv;simp[h,h']
  ·have h':¬x<(m:ℝ):=fun EC=>h EC.le;simp[h,h']
 simp only[this]
def cu(M:ý ℕ)(a:ℕ→ℂ)(H:ℝ):ℝ:=∫t,‖∑m∈M,(a m/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2*ŧ H t
lemma dc(M:ý ℕ)(a:ℕ→ℂ):Ě fun t:ℝ=>‖∑m∈M,(a m/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2:=by fun_prop
lemma cv(M:ý ℕ)(a:ℕ→ℂ)(t:ℝ):‖∑m∈M,(a m/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2≤(∑m∈M,‖a m/(m:ℂ)‖)^2:=by gcongr;refine(Ĭ _ _).trans (Í fun m _=>?_);rw[í,ø,ł]
lemma eu(M:ý ℕ)(hM:∀m∈M,0< m)(a:ℕ→ℂ)(V:ℝ→ℝ→ℂ)(tj:ó (ú V))(N:ℝ)(rP:∀x u,‖V x u‖≤N)(ϑ Ŧ U H:ℝ)(jV:0<ϑ)(hY:ϑ≤Ŧ)(hU:0<U)(wb:U≤3)(hH:1≤H)(wa:1≤U*H)(hV:∀u,0<u→(fun x=>‖V x u‖^2)=ᵐ[Ë]fun x=>‖ό M a (À (1+u)) x‖^2):(∫x in ϑ..Ŧ,∫u in(0:ℝ)..U,‖V x u‖^2)≤U*(Ŧ^3*((1/(2*Ð))*(25*U^2*cu M a H))):=by
 set f:ℝ→ℝ:=fun t=>‖∑m∈M,(a m/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2 with hf;set F0:=(∑m∈M,‖a m/(m:ℂ)‖)^2;have ip:0≤N:=Ò (Þ _) (rP 0 0);set μ:=Ë.restrict (Ioc ϑ Ŧ);set ν:=Ë.restrict (Ioc (0:ℝ) U);have hG:ô (ú fun x u=>‖V x u‖^2) (μ.prod ν):=by have:ü μ:=ğ.2 Ĥ.ne;have:ü ν:=ğ.2 Ĥ.ne;refine ķ ((tj.norm.pow_const 2).aestronglyMeasurable) (N^2) (È fun p=>?_);simp only[ú];rw[Ï (by positivity)];exact Ö (Þ _) (rP _ _) 2
 rw[à hY];have CP:∀x,∫u in(0:ℝ)..U,‖V x u‖^2=∫u,‖V x u‖^2∂ν:=fun x=>à hU.le;simp_rw[CP];rw[pp hG];have C0:∀u,ô fun t=>f t*Ū (À (1+u)) t:=by
  intro u;refine(ĺ.const_mul (F0*(Á (À (1+u))+1)^2)).mono' ((dc M a).aestronglyMeasurable.mul ?_) (È fun t=>?_);·unfold Ū;exact(σ (by fun_prop) (by fun_prop) (fun t=>by positivity)).aestronglyMeasurable
  ·rw[Ï (Ĉ (Ú _) (aN _ _))];have h1:=cv M a t;have h2:=db (À (1+u)) t;rw[é (aN _ _)]at h2;have h3:0≤f t:=Ú _;calc f t*Ū (À (1+u)) t≤F0*((Á (À (1+u))+1)^2*(1+t^2)⁻¹):=ŷ h1 h2 (aN _ _) (Ú _)
   _=_:=by ring
 have CY:ô fun t=>f t*ŧ H t:=(iv H hH).bdd_mul (c:=F0) (dc M a).aestronglyMeasurable (È fun t=>by rw[Ï (Ú _)];exact cv M a t)|>.congr (È fun t=>by ring);have ft:∀u∈Ioc (0:ℝ) U,∫x,‖V x u‖^2∂μ≤Ŧ^3*((1/(2*Ð))*(25*U^2*cu M a H)):=by
  intro u hu;have mQ:0<u:=hu.1;have dp:0<À (1+u):=Ė (by linarith);rw[integral_congr_ae (ae_restrict_of_ae (hV u mQ)),←à hY];refine(jh (À (1+u)) dp M hM a ϑ Ŧ jV hY).trans ?_;have Dw:0≤Ŧ^3:=by
   have:0<Ŧ:=by linarith
   positivity
  refine É (É ?_ (by positivity)) Dw;unfold cu;rw[←ð];refine integral_mono (C0 u) (CY.const_mul _) fun t=>?_;have:=nf u U H t mQ hu.2 wb wa;have h3:0≤f t:=Ú _;calc f t*Ū (À (1+u)) t≤f t*(25*U^2*ŧ H t):=É this h3
  _=25*U^2*(f t*ŧ H t):=by ring
 have qo:ô (fun u=>∫x,‖V x u‖^2∂μ) ν:=hG.integral_prod_right;calc∫u,∫x,‖V x u‖^2∂μ∂ν≤∫u,Ŧ^3*((1/(2*Ð))*(25*U^2*cu M a H))∂ν:=ŕ qo (e6 _) ĉ ft
 _=U*(Ŧ^3*((1/(2*Ð))*(25*U^2*cu M a H))):=by rw[ui,Real.volume_real_Ioc_of_le hU.le,qO,Ĺ]
lemma fW(V:ℝ→ℝ→ℂ)(tj:ó (ú V))(N:ℝ)(rP:∀x u,‖V x u‖≤N)(g:ℝ→ℝ×ℝ)(hg:ó g)(a b:ℝ):ç (fun w=>‖V (g w).1 (g w).2‖^2) Ë a b:=by
 have hm:ó fun w=>‖V (g w).1 (g w).2‖^2:=by
  have:(fun w=>‖V (g w).1 (g w).2‖^2)=(fun p:ℝ×ℝ=>‖ú V p‖^2)∘g:=by funext w;rfl
  rw[this];exact(tj.norm.pow_const 2).comp hg
 refine⟨?_,?_⟩<;>·have:ü (Ë.restrict (Ioc (min a b) (max a b))):=ğ.2 Ĥ.ne;first|exact ķ hm.aestronglyMeasurable (N^2) (È fun w=>by rw[Ï (by positivity)];exact Ö (Þ _) (rP _ _) 2)|(have:ü (Ë.restrict (Ioc a b)):=ğ.2 Ĥ.ne;exact ķ hm.aestronglyMeasurable (N^2) (È fun w=>by rw[Ï (by positivity)];exact Ö (Þ _) (rP _ _) 2))|(have:ü (Ë.restrict (Ioc b a)):=ğ.2 Ĥ.ne;exact ķ hm.aestronglyMeasurable (N^2) (È fun w=>by rw[Ï (by positivity)];exact Ö (Þ _) (rP _ _) 2))
lemma jl(z w:ℂ):‖z-w‖^2≤2*‖z‖^2+2*‖w‖^2:=by have h:=ň z w;have h0:=Þ (z-w);nlinarith[Ú (‖z‖-‖w‖),Þ z,Þ w]
lemma j1(M:ý ℕ)(a:ℕ→ℂ)(X h x:ℝ)(hX:0<X)(hh:0<h)(lf:h≤X)(nL:X≤x)(mP:x≤2*X)(lu:Â ⌈x⌉₊ ⌊x+h⌋₊⊆M):‖∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,a m‖^2≤(1/h)*(2*X*(∫u in(0:ℝ)..(3*h/X),‖ũ M a x u‖^2)+3*X*(∫u in(0:ℝ)..(3*h/X),‖Ũ M a (x+h) u‖^2)):=by
 have dX:0<x:=by linarith
 set U:=3*h/X with hU;set S:=∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,a m with oV;set N:=∑m∈M,‖a m‖;have za:S=∑m∈M,a m*(if x≤(m:ℝ)∧(m:ℝ)≤x+h then 1 else 0):=by
  have sZ:Â ⌈x⌉₊ ⌊x+h⌋₊=M.filter (fun m:ℕ=>x≤(m:ℝ)∧(m:ℝ)≤x+h):=by
   ext m;simp only[Å,Ä];constructor;·intro hm;refine⟨lu (Ä.2 hm),Ŷ.1 hm.1,?_⟩;exact(Γ (by linarith)).1 hm.2
   ·rintro⟨_,h1,h2⟩;exact⟨Ŷ.2 h1,(Γ (by linarith)).2 h2⟩
  rw[oV,sZ,Č];refine Ç rfl fun m _=>?_;split_ifs<;>simp
 have hS:∀w,h≤w→S=ũ M a x (w/x)-Ũ M a (x+h) ((w-h)/(x+h)):=by
  intro w hw;rw[za,ũ,Ũ,←ĝ];refine Ç rfl fun m _=>?_;have e1:x*(1+w/x)=x+w:=by field_simp
  have e2:(x+h)*(1+(w-h)/(x+h))=x+w:=by
   have:x+h≠0:=by linarith
   field_simp;ring
  rw[e1,e2,←li];congr 1;rcases cM (m:ℝ) (x+h)with h2|h2
  ·have h3:(m:ℝ)≤x+w:=by linarith
   have h4:¬(x+h<(m:ℝ)):=not_lt.2 h2;by_cases h1:x≤(m:ℝ);·simp[h1,h2,h3,h4]
   ·simp[h1,h4]
  ·have h1:x≤(m:ℝ):=by linarith
   have nx:¬(m:ℝ)≤x+h:=not_le.2 h2;by_cases h3:(m:ℝ)≤x+w;·simp[h1,nx,h2,h3]
   ·simp[nx,h3]
 have xi:∀w,h≤w→‖S‖^2≤2*‖ũ M a x (w/x)‖^2+2*‖Ũ M a (x+h) ((w-h)/(x+h))‖^2:=by intro w hw;rw[hS w hw];exact jl _ _
 have jS:ç (fun w=>‖ũ M a x (w/x)‖^2) Ë h (3*h):=fW (ũ M a) (cX M a) N (b8 M a) (fun w=>(x,w/x)) (Ê.prodMk (þ.div_const x)) h (3*h);have jR:ç (fun w=>‖Ũ M a (x+h) ((w-h)/(x+h))‖^2) Ë h (3*h):=fW (Ũ M a) (bP M a) N (bc M a) (fun w=>(x+h,(w-h)/(x+h))) (Ê.prodMk ((þ.sub_const h).div_const (x+h))) h (3*h);have kc:‖S‖^2=(1/(2*h))*∫w in h..(3*h),‖S‖^2:=by rw[Ħ,Ĺ];field_simp;ring
 have ex:∫w in h..(3*h),‖S‖^2≤∫w in h..(3*h),(2*‖ũ M a x (w/x)‖^2+2*‖Ũ M a (x+h) ((w-h)/(x+h))‖^2):=ċ (by linarith) ĭ ((jS.const_mul 2).add (jR.const_mul 2)) fun w hw=>xi w hw.1;rw[Ģ (jS.const_mul 2) (jR.const_mul 2),ê,ê]at ex;have FL:∫w in h..(3*h),‖ũ M a x (w/x)‖^2≤2*X*∫u in(0:ℝ)..U,‖ũ M a x u‖^2:=by
  rw[dG (fun u=>‖ũ M a x u‖^2) dX.ne',Ĺ];have hi:ç (fun u=>‖ũ M a x u‖^2) Ë 0 U:=fW (ũ M a) (cX M a) N (b8 M a) (fun u=>(x,u)) (Ê.prodMk þ) 0 U;have eF:∫u in(h/x)..(3*h/x),‖ũ M a x u‖^2≤∫u in(0:ℝ)..U,‖ũ M a x u‖^2:=by
   refine Ľ (by positivity) ?_ ?_ (È fun u=>Ú _) hi;·rw[aI dX];linarith
   ·rw[hU,ä dX hX];nlinarith
  have gB:0≤∫u in(0:ℝ)..U,‖ũ M a x u‖^2:=â (by positivity) fun u _=>Ú _;calc x*∫u in(h/x)..(3*h/x),‖ũ M a x u‖^2≤x*∫u in(0:ℝ)..U,‖ũ M a x u‖^2:=É eF dX.le
  _≤2*X*∫u in(0:ℝ)..U,‖ũ M a x u‖^2:=æ mP gB
 have FK:∫w in h..(3*h),‖Ũ M a (x+h) ((w-h)/(x+h))‖^2≤3*X*∫u in(0:ℝ)..U,‖Ũ M a (x+h) u‖^2:=by
  have iC:0<x+h:=by linarith
  rw[cA (fun v=>‖Ũ M a (x+h) (v/(x+h))‖^2) h,dG (fun u=>‖Ũ M a (x+h) u‖^2) iC.ne',Ĺ];have hi:ç (fun u=>‖Ũ M a (x+h) u‖^2) Ë 0 U:=fW (Ũ M a) (bP M a) N (bc M a) (fun u=>(x+h,u)) (Ê.prodMk þ) 0 U;have eF:∫u in((h-h)/(x+h))..((3*h-h)/(x+h)),‖Ũ M a (x+h) u‖^2≤∫u in(0:ℝ)..U,‖Ũ M a (x+h) u‖^2:=by rw[qP,zero_div];refine Ľ Ο (bz (by linarith) iC.le) ?_ (È fun u=>Ú _) hi;rw[hU,ä iC hX];nlinarith
  have gB:0≤∫u in(0:ℝ)..U,‖Ũ M a (x+h) u‖^2:=â (by positivity) fun u _=>Ú _;calc(x+h)*∫u in((h-h)/(x+h))..((3*h-h)/(x+h)),‖Ũ M a (x+h) u‖^2≤(x+h)*∫u in(0:ℝ)..U,‖Ũ M a (x+h) u‖^2:=É eF iC.le
  _≤3*X*∫u in(0:ℝ)..U,‖Ũ M a (x+h) u‖^2:=æ (by linarith) gB
 rw[kc];have Eu:0<1/(2*h):=by positivity
 calc(1/(2*h))*∫w in h..(3*h),‖S‖^2≤(1/(2*h))*(2*(2*X*∫u in(0:ℝ)..U,‖ũ M a x u‖^2)+2*(3*X*∫u in(0:ℝ)..U,‖Ũ M a (x+h) u‖^2)):=by refine É (ex.trans ?_) Eu.le;linarith
 _=_:=by ring
lemma i0(V:ℝ→ℝ→ℂ)(tj:ó (ú V))(N:ℝ)(rP:∀x u,‖V x u‖≤N)(U ϑ Ŧ:ℝ)(hU:0≤U)(hY:ϑ≤Ŧ):ç (fun x=>∫u in(0:ℝ)..U,‖V x u‖^2) Ë ϑ Ŧ:=by
 rw[å hY];have:ü (Ë.restrict (Ioc ϑ Ŧ)):=ğ.2 Ĥ.ne;have:ü (Ë.restrict (Ioc (0:ℝ) U)):=ğ.2 Ĥ.ne;have hG:ô (ú fun x u=>‖V x u‖^2) ((Ë.restrict (Ioc ϑ Ŧ)).prod (Ë.restrict (Ioc (0:ℝ) U))):=by refine ķ ((tj.norm.pow_const 2).aestronglyMeasurable) (N^2) (È fun p=>?_);simp only[ú];rw[Ï (by positivity)];exact Ö (Þ _) (rP _ _) 2
 refine hG.integral_prod_left.congr (È fun x=>?_);simp only[ú];rw[à hU]
lemma kH:pc:=by
 refine⟨50000,1,by norm_num,?_⟩;intro X h y3 Fq lf a Gd zW B hB;have bX:0<X:=by linarith
 have du:0<h:=by linarith
 set M:=Â ⌈X⌉₊ ⌊4*X⌋₊with Bb;have hM:∀m∈M,0< m:=fun m hm=>ă (ib.2 bX) (Ä.1 hm).1;set f:ℝ→ℝ:=fun t=>‖∑m∈M,(a m/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2 with hf;have Ed:∀t:ℝ,‖∑m∈M,a m*(m:ℂ)^(-(1+Ì*t))‖^2=f t:=by intro t;simp only[hf];congr 2;refine Ç rfl fun m hm=>?_;rw[fc m (hM m hm) t];ring
 simp_rw[Ed]at hB⊢;set H:=X/h with hH;set U:=3*h/X with hU;have mG:1≤H:=(i5 du).2 lf;have rQ:0<U:=by positivity
 have wb:U≤3:=by rw[hU,Đ bX];linarith
 have wa:1≤U*H:=by
  have:U*H=3:=by rw[hU,hH];field_simp
  linarith
 set N:=∑m∈M,‖a m‖;set I1:ℝ→ℝ:=fun x=>∫u in(0:ℝ)..U,‖ũ M a x u‖^2 with rU;set I2:ℝ→ℝ:=fun y=>∫u in(0:ℝ)..U,‖Ũ M a y u‖^2 with t7;have lu:∀x,X≤x→x≤2*X→Â ⌈x⌉₊ ⌊x+h⌋₊⊆M:=by intro x nL mP m hm;rw[Ä]at hm⊢;exact⟨Ò (uh nL) hm.1,Ò hm.2 (fH (by linarith))⟩
 have js:∀x∈Ioc X (2*X),‖(1/(h:ℂ))*∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,a m‖^2≤(1/h^3)*(2*X*I1 x+3*X*I2 (x+h)):=by
  intro x hx;have:=j1 M a X h x bX du lf hx.1.le hx.2 (lu x hx.1.le hx.2);rw[í,g0,dP,jI,Û,Ï du.le];calc(1/h)^2*‖∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,a m‖^2≤(1/h)^2*((1/h)*(2*X*I1 x+3*X*I2 (x+h))):=É this (by positivity)
  _=_:=by field_simp
 have wp:ç I1 Ë X (2*X):=i0 (ũ M a) (cX M a) N (b8 M a) U X (2*X) rQ.le (by linarith);have zD:ç I2 Ë X (3*X):=i0 (Ũ M a) (bP M a) N (bc M a) U X (3*X) rQ.le (by linarith);have wo:ç (fun x=>I2 (x+h)) Ë X (2*X):=by have:=(i0 (Ũ M a) (bP M a) N (bc M a) U (X+h) (2*X+h) rQ.le (by linarith)).comp_add_right h;simpa using this
 have D3:∀x,0≤I1 x:=fun x=>â rQ.le fun u _=>Ú _;have zC:∀x,0≤I2 x:=fun x=>â rQ.le fun u _=>Ú _;have DK:ç (fun x=>(1/h^3)*(2*X*I1 x+3*X*I2 (x+h))) Ë X (2*X):=((wp.const_mul (2*X)).add (wo.const_mul (3*X))).const_mul _;have dr:∫x in X..(2*X),‖(1/(h:ℂ))*∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,a m‖^2≤∫x in X..(2*X),(1/h^3)*(2*X*I1 x+3*X*I2 (x+h)):=by rw[à (by linarith),à (by linarith)];refine eY (È fun x=>Ú _) ((å (by linarith)).1 DK) ?_;exact(Ā ĉ).2 (È js)
 rw[ê,Ģ (wp.const_mul _) (wo.const_mul _),ê,ê]at dr;set K:=(1/(2*Ð))*(25*U^2*cu M a H)with hK;have A9:∫x in X..(2*X),I1 x≤U*((2*X)^3*K):=eu M hM a (ũ M a) (cX M a) N (b8 M a) X (2*X) U H bX (by linarith) rQ wb mG wa (fun u hu=>È fun x=>by simp only;rw[eA M a x u (by linarith)]);have A8:∫x in X..(2*X),I2 (x+h)≤U*((3*X)^3*K):=by rw[cC I2 h];refine Ò (Ľ (by linarith) (by linarith) (by linarith) (È zC) zD) ?_;exact eu M hM a (Ũ M a) (bP M a) N (bc M a) X (3*X) U H bX (by linarith) rQ wb mG wa (fun u hu=>(nd M a u).trans (È fun x=>by simp only;rw[eA M a x u (by linarith)]))
 have hJ:cu M a H≤(∫t in(-H)..H,f t)+4*B:=by have:=ji f (fun t=>Ú _) (dc M a) _ (cv M a) H B mG hB;exact this
 have tw:0≤B:=by have h1:=hB H Ο;have h2:0≤(∫t in(-(2*H))..(-H),f t)+∫t in H..(2*H),f t:=add_nonneg (â (by linarith) fun t _=>Ú _) (â (by linarith) fun t _=>Ú _);rw[qW (by linarith)]at h1;linarith
 have F5:0≤∫t in(-H)..H,f t:=â (by linarith) fun t _=>Ú _;have zx:0≤cu M a H:=lb fun t=>Ĉ (Ú _) (e9 _ _);have pu:6≤2*Ð:=by have:=pC;linarith
 have FJ:U*X=3*h:=by rw[hU];field_simp
 have iO:(1/X)*((1/h^3)*(2*X*(U*((2*X)^3*K))+3*X*(U*((3*X)^3*K))))=97*25*27*((1/(2*Ð))*cu M a H):=by rw[hK];have:U=3*h/X:=hU;rw[this];field_simp;ring
 have Bf:0≤K:=by positivity
 calc(1/X)*∫x in X..(2*X),‖(1/(h:ℂ))*∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,a m‖^2≤(1/X)*((1/h^3)*(2*X*(U*((2*X)^3*K))+3*X*(U*((3*X)^3*K)))):=by refine É (dr.trans ?_) (by positivity);refine É ?_ (by positivity);have:=É A9 (by positivity:(0:ℝ)≤2*X);have:=É A8 (by positivity:(0:ℝ)≤3*X);linarith
 _=97*25*27*((1/(2*Ð))*cu M a H):=iO
 _≤97*25*27*((1/6)*cu M a H):=by gcongr
 _≤50000*((∫t in(-H)..H,f t)+B):=by nlinarith
def bw(è ë c:ℝ):ℝ:=(Á (è+ë-|è-ë-c|)-Á (è-|è-c|)-Á (ë-|-ë-c|)+Á (-|c|))/2
lemma eS(è ë:ℝ)(ϵ:0<è)(ϩ:0<ë)(c:ℝ):∫z,Ć è (z+c)*Ć ë z=bw è ë c:=by
 set a:ℝ:=max 0 (-c)with ha;set b:ℝ:=min ë (è-c)with hb;have ds:∀z:ℝ,Ć è (z+c)*Ć ë z=Ķ (Icc a b) (fun z=>Á (2*z+c)) z:=by
  intro z;unfold Ć;simp only[ŵ,b',ha,hb,max_le_iff,le_min_iff];by_cases h1:0≤z+c∧z+c≤è<;>by_cases h2:0≤z∧z≤ë;·have h3:(0≤z∧-c≤z)∧z≤ë∧z≤è-c:=⟨⟨h2.1,by linarith⟩,h2.2,by linarith⟩;rw[aF h1,aF h2,aF h3,←ą];congr 1;ring
  ·have h3:¬((0≤z∧-c≤z)∧z≤ë∧z≤è-c):=fun h=>h2 ⟨h.1.1,h.2.1⟩;rw[aF h1,Α h2,Α h3,aa]
  ·have h3:¬((0≤z∧-c≤z)∧z≤ë∧z≤è-c):=fun h=>h1 ⟨by linarith[h.1.2],by linarith[h.2.2]⟩;rw[Α h1,aF h2,Α h3,eX]
  ·have h3:¬((0≤z∧-c≤z)∧z≤ë∧z≤è-c):=fun h=>h2 ⟨h.1.1,h.2.1⟩;rw[Α h1,Α h2,Α h3,eX]
 simp_rw[ds];rw[i9 φ];unfold bw;by_cases d_:a≤b
 ·rw[aq c a b d_];have h1:0≤b:=Ò (ö _ _) d_;have h2:-c≤b:=Ò (ù _ _) d_;have h3:a≤ë:=Ò d_ (qR _ _);have h4:a≤è-c:=Ò d_ (pg _ _);have t_:0≤ë:=ϩ.le;have nx:0≤è-c:=Ò h1 (pg _ _);have F_:-c≤ë:=Ò h2 (qR _ _);rcases mb 0 (-c)with oC|oC<;>rcases mb ë (è-c)with hd|hd
  ·have nb:a=-c:=EL oC;have qE:b=ë:=Gf hd;rw[nb,qE,é (by linarith:0≤è-ë-c),é (by linarith:0≤è-c),Ŕ (by linarith:-ë-c≤0),Ŕ (by linarith:c≤0)];have e1:è+ë-(è-ë-c)=2*ë+c:=by ring
   have e2:è-(è-c)=c:=by ring
   have e3:ë- -(-ë-c)=-c:=by ring
   have e4:- -c=c:=by ring
   have e5:2*-c+c=-c:=by ring
   rw[e1,e2,e3,e4,e5];ring
  ·have nb:a=-c:=EL oC;have qE:b=è-c:=EK hd;rw[nb,qE,Ŕ (by linarith:è-ë-c≤0),é (by linarith:0≤è-c),Ŕ (by linarith:-ë-c≤0),Ŕ (by linarith:c≤0)];have e1:è+ë- -(è-ë-c)=2*(è-c)+c:=by ring
   have e2:è-(è-c)=c:=by ring
   have e3:ë- -(-ë-c)=-c:=by ring
   have e4:- -c=c:=by ring
   have e5:2*-c+c=-c:=by ring
   rw[e1,e2,e3,e4,e5];ring
  ·have nb:a=0:=Gg oC;have qE:b=ë:=Gf hd;rw[nb,qE,é (by linarith:0≤è-ë-c),é (by linarith:0≤è-c),Ŕ (by linarith:-ë-c≤0),é (by linarith:0≤c)];have e1:è+ë-(è-ë-c)=2*ë+c:=by ring
   have e2:è-(è-c)=c:=by ring
   have e3:ë- -(-ë-c)=-c:=by ring
   have e5:2*0+c=c:=by ring
   rw[e1,e2,e3,e5];ring
  ·have nb:a=0:=Gg oC;have qE:b=è-c:=EK hd;rw[nb,qE,Ŕ (by linarith:è-ë-c≤0),é (by linarith:0≤è-c),Ŕ (by linarith:-ë-c≤0),é (by linarith:0≤c)];have e1:è+ë- -(è-ë-c)=2*(è-c)+c:=by ring
   have e2:è-(è-c)=c:=by ring
   have e3:ë- -(-ë-c)=-c:=by ring
   have e5:2*0+c=c:=by ring
   rw[e1,e2,e3,e5];ring
 ·push_neg at d_;rw[Set.Icc_eq_empty_of_lt d_,setIntegral_empty];have dv:è<c∨c< -ë:=by
   simp only[ha,hb,min_lt_iff,lt_max_iff]at d_;rcases d_ with(h|h)|(h|h);·linarith
   ·left;linarith
   ·right;linarith
   ·linarith
  rcases dv with hc|hc
  ·rw[Ŕ (by linarith:è-ë-c≤0),Ŕ (by linarith:è-c≤0),Ŕ (by linarith:-ë-c≤0),é (by linarith:0≤c)];have e1:è+ë- -(è-ë-c)=2*è-c:=by ring
   have e2:è- -(è-c)=2*è-c:=by ring
   have e3:ë- -(-ë-c)=-c:=by ring
   rw[e1,e2,e3];ring
  ·rw[é (by linarith:0≤è-ë-c),é (by linarith:0≤è-c),é (by linarith:0≤-ë-c),Ŕ (by linarith:c≤0)];have e1:è+ë-(è-ë-c)=2*ë+c:=by ring
   have e2:è-(è-c)=c:=by ring
   have e3:ë-(-ë-c)=2*ë+c:=by ring
   have e4:- -c=c:=by ring
   rw[e1,e2,e3,e4];ring
def Î(δ t:ℝ):ℂ:=(Ã ((δ:ℂ)*(1+Ì*(t:ℂ)))-1)/(1+Ì*(t:ℂ))
lemma ő(t:ℝ):(1:ℂ)+Ì*(t:ℂ)≠0:=by intro h;have:=eV ja h;simp at this
lemma fT(t:ℝ):(1:ℂ)-Ì*(t:ℂ)≠0:=by intro h;have:=eV ja h;simp at this
lemma iu(δ t:ℝ):(Ý ℂ) (Î δ t)=(Ã ((δ:ℂ)*(1-Ì*(t:ℂ)))-1)/(1-Ì*(t:ℂ)):=by unfold Î;rw[map_div₀,map_sub,EN,←ax,ϒ,ĩ,EO,EN,ϒ,bd,ĩ];ring_nf
lemma fi(è ë t:ℝ):Î è t*(Ý ℂ) (Î ë t)=(Ã ((è:ℂ)*(1+Ì*t))-1)*(Ã ((ë:ℂ)*(1-Ì*t))-1)*((1+t^2:ℝ):ℂ)⁻¹:=by
 rw[iu];unfold Î;have h1:=ő t;have h2:=fT t;have h3:(1+Ì*(t:ℂ))*(1-Ì*(t:ℂ))=((1+t^2:ℝ):ℂ):=by push_cast;linear_combination-((t:ℂ)^2)*q9
 rw[kq,h3,Ş]
lemma Κ(δ t:ℝ)(dp:0≤δ):‖Î δ t‖≤(Á δ+1)/Æ (1+t^2):=by
 unfold Î;rw[dP];have jw:‖(1:ℂ)+Ì*(t:ℂ)‖=Æ (1+t^2):=by rw[gS,aw];simp[sq]
 rw[jw];gcongr;calc‖Ã ((δ:ℂ)*(1+Ì*(t:ℂ)))-1‖≤‖Ã ((δ:ℂ)*(1+Ì*(t:ℂ)))‖+‖(1:ℂ)‖:=ň _ _
 _=Á δ+1:=by rw[Complex.norm_exp,jI];congr 1;simp[lj]
lemma eJ(è ë c:ℝ)(ϵ:0≤è)(ϩ:0≤ë):ô fun t:ℝ=>Ã (↑(-(t*c))*I)*(Î è t*(Ý ℂ) (Î ë t)):=by
 refine(ĺ.const_mul ((Á è+1)*(Á ë+1))).mono' ?_ (È fun t=>?_)
 ·have tW:Ě (fun t:ℝ=>Î è t):=by unfold Î;exact σ (by fun_prop) (by fun_prop) ő
  have oB:Ě (fun t:ℝ=>(Ý ℂ) (Î ë t)):=jZ.comp (by unfold Î;exact σ (by fun_prop) (by fun_prop) ő);exact((by fun_prop:Ě fun t:ℝ=>Ã (↑(-(t*c))*I)).mul (tW.mul oB)).aestronglyMeasurable
 ·rw[í,ø,Ř,í,ϗ];have h1:=Κ è t ϵ;have h2:=Κ ë t ϩ;have fO:Æ (1+t^2)*Æ (1+t^2)=1+t^2:=Ī (by positivity);calc‖Î è t‖*‖Î ë t‖≤((Á è+1)/Æ (1+t^2))*((Á ë+1)/Æ (1+t^2)):=by gcongr
  _=(Á è+1)*(Á ë+1)*(1+t^2)⁻¹:=by rw[kq,fO,Ş]
lemma gb(è ë c:ℝ):∫t:ℝ,Ã (↑(-(t*c))*I)*(Î è t*(Ý ℂ) (Î ë t))=(2*Ð*bw è ë c:ℝ):=by
 have fu:∀t:ℝ,Ã (↑(-(t*c))*I)*(Î è t*(Ý ℂ) (Î ë t))=(Á (è+ë):ℂ)*(Ã (↑(t*(è-ë-c))*I)*((1+t^2:ℝ):ℂ)⁻¹)-(Á è:ℂ)*(Ã (↑(t*(è-c))*I)*((1+t^2:ℝ):ℂ)⁻¹)-(Á ë:ℂ)*(Ã (↑(t*(-ë-c))*I)*((1+t^2:ℝ):ℂ)⁻¹)+(Ã (↑(t*(-c))*I)*((1+t^2:ℝ):ℂ)⁻¹):=by
  intro t;rw[fi];have e1:Ã ((è:ℂ)*(1+Ì*t))=(Á è:ℂ)*Ã (↑(t*è)*I):=by rw[Ź,←Ď];congr 1;push_cast;ring
  have e2:Ã ((ë:ℂ)*(1-Ì*t))=(Á ë:ℂ)*Ã (↑(t*(-ë))*I):=by rw[Ź,←Ď];congr 1;push_cast;ring
  have EF:(Á (è+ë):ℂ)=(Á è:ℂ)*(Á ë:ℂ):=by rw[ą];push_cast;rfl
  have f1:Ã (↑(t*(è-ë-c))*I)=Ã (↑(-(t*c))*I)*Ã (↑(t*è)*I)*Ã (↑(t*(-ë))*I):=by rw[←Ď,←Ď];congr 1;push_cast;ring
  have f2:Ã (↑(t*(è-c))*I)=Ã (↑(-(t*c))*I)*Ã (↑(t*è)*I):=by rw[←Ď];congr 1;push_cast;ring
  have f3:Ã (↑(t*(-ë-c))*I)=Ã (↑(-(t*c))*I)*Ã (↑(t*(-ë))*I):=by rw[←Ď];congr 1;push_cast;ring
  have f4:Ã (↑(t*(-c))*I)=Ã (↑(-(t*c))*I):=by congr 1;push_cast;ring
  rw[e1,e2,EF,f1,f2,f3,f4];ring
 simp_rw[fu];have i1:ô fun t:ℝ=>(Á (è+ë):ℂ)*(Ã (↑(t*(è-ë-c))*I)*((1+t^2:ℝ):ℂ)⁻¹):=(ŭ (è-ë-c)).const_mul _;have i2:ô fun t:ℝ=>(Á è:ℂ)*(Ã (↑(t*(è-c))*I)*((1+t^2:ℝ):ℂ)⁻¹):=(ŭ (è-c)).const_mul _;have i3:ô fun t:ℝ=>(Á ë:ℂ)*(Ã (↑(t*(-ë-c))*I)*((1+t^2:ℝ):ℂ)⁻¹):=(ŭ (-ë-c)).const_mul _;have i4:ô fun t:ℝ=>Ã (↑(t*(-c))*I)*((1+t^2:ℝ):ℂ)⁻¹:=ŭ (-c);have z4:ô fun t:ℝ=>(Á (è+ë):ℂ)*(Ã (↑(t*(è-ë-c))*I)*((1+t^2:ℝ):ℂ)⁻¹)-(Á è:ℂ)*(Ã (↑(t*(è-c))*I)*((1+t^2:ℝ):ℂ)⁻¹):=i1.sub i2;have xD:ô fun t:ℝ=>(Á (è+ë):ℂ)*(Ã (↑(t*(è-ë-c))*I)*((1+t^2:ℝ):ℂ)⁻¹)-(Á è:ℂ)*(Ã (↑(t*(è-c))*I)*((1+t^2:ℝ):ℂ)⁻¹)-(Á ë:ℂ)*(Ã (↑(t*(-ë-c))*I)*((1+t^2:ℝ):ℂ)⁻¹):=z4.sub i3;rw[aY xD i4,po z4 i3,po i1 i2,ð,ð,ð,Ŏ,Ŏ,Ŏ,Ŏ,ek];unfold bw;have h1:(Á (è+ë):ℂ)*(↑Ð*↑(Á (-|è-ë-c|)))=↑Ð*↑(Á (è+ë-|è-ë-c|)):=by rw[ų,Ε];push_cast;ring
 have h2:(Á è:ℂ)*(↑Ð*↑(Á (-|è-c|)))=↑Ð*↑(Á (è-|è-c|)):=by rw[ų,Ε];push_cast;ring
 have h3:(Á ë:ℂ)*(↑Ð*↑(Á (-|-ë-c|)))=↑Ð*↑(Á (ë-|-ë-c|)):=by rw[ų,Ε];push_cast;ring
 rw[h1,h2,h3];push_cast;ring
lemma af(è ë:ℝ)(ϵ:0<è)(ϩ:0<ë)(M:ý ℕ)(Ι:ℕ→ℝ)(b:ℕ→ℂ):∫v,(∑m∈M,b m*(Ć è (Ι m-v):ℂ))*(Ý ℂ) (∑n∈M,b n*(Ć ë (Ι n-v):ℂ))=(1/(2*Ð):ℂ)*∫t,((‖∑m∈M,b m*Ã (↑(-(t*Ι m))*I)‖^2:ℝ):ℂ)*(Î è t*(Ý ℂ) (Î ë t)):=by
 have fO:∀w:ℂ,((‖w‖^2:ℝ):ℂ)=w*(Ý ℂ) w:=by intro w;rw[Ϣ,ŉ]
 have hL:∫v,(∑m∈M,b m*(Ć è (Ι m-v):ℂ))*(Ý ℂ) (∑n∈M,b n*(Ć ë (Ι n-v):ℂ))=∑m∈M,∑n∈M,b m*(Ý ℂ) (b n)*(bw è ë (Ι m-Ι n):ℂ):=by
  simp_rw[jE,ϒ,ĩ,Ĵ];have a9:∀m n:ℕ,ô fun v:ℝ=>b m*(Ć è (Ι m-v):ℂ)*((Ý ℂ) (b n)*(Ć ë (Ι n-v):ℂ)):=by
   intro m n;refine((cc ë (Ι n)).const_mul (‖b m‖*‖b n‖*Á è)).mono' ?_ ?_;·exact(((by fun_prop:Ě fun _:ℝ=>b m).aestronglyMeasurable.mul (ñ.comp ((ſ è).comp (Ê.sub þ))).aestronglyMeasurable).mul ((by fun_prop:Ě fun _:ℝ=>(Ý ℂ) (b n)).aestronglyMeasurable.mul (ñ.comp ((ſ ë).comp (Ê.sub þ))).aestronglyMeasurable))
   ·refine È fun v=>?_;rw[í,í,í,Û,Û,ϗ,Ï (š _ _),Ï (š _ _)];have h1:=di è (Ι m-v);have h2:=š ë (Ι n-v);have:=Þ (b m);have:=Þ (b n);calc‖b m‖*Ć è (Ι m-v)*(‖b n‖*Ć ë (Ι n-v))=‖b m‖*‖b n‖*Ć è (Ι m-v)*Ć ë (Ι n-v):=by ring
    _≤‖b m‖*‖b n‖*Á è*Ć ë (Ι n-v):=by gcongr
  rw[Ŗ _ (fun m _=>ŗ _ (fun n _=>a9 m n))];refine Ç rfl fun m _=>?_;rw[Ŗ _ (fun n _=>a9 m n)];refine Ç rfl fun n _=>?_;have e:(fun v:ℝ=>b m*(Ć è (Ι m-v):ℂ)*((Ý ℂ) (b n)*(Ć ë (Ι n-v):ℂ)))=fun v=>(b m*(Ý ℂ) (b n))*((Ć è (Ι m-v)*Ć ë (Ι n-v):ℝ):ℂ):=by funext v;push_cast;ring
  rw[e,ð,ω];congr 2;have:=mL (fun z=>Ć è (z+(Ι m-Ι n))*Ć ë z) (μ:=Ë) (Ι n);rw[←eS è ë ϵ ϩ (Ι m-Ι n),←this];congr 1;funext v;congr 2;ring
 have hR:(1/(2*Ð):ℂ)*∫t,((‖∑m∈M,b m*Ã (↑(-(t*Ι m))*I)‖^2:ℝ):ℂ)*(Î è t*(Ý ℂ) (Î ë t))=∑m∈M,∑n∈M,b m*(Ý ℂ) (b n)*(bw è ë (Ι m-Ι n):ℂ):=by
  have ov:∀(t x:ℝ),(Ý ℂ) (Ã (↑(-(t*x))*I))=Ã (↑(t*x)*I):=by intro t x;rw[←ax,ϒ,ĩ,bd];push_cast;ring_nf
  have hint:∀m n:ℕ,ô fun t:ℝ=>b m*(Ý ℂ) (b n)*(Ã (↑(-(t*(Ι m-Ι n)))*I)*(Î è t*(Ý ℂ) (Î ë t))):=fun m n=>(eJ è ë (Ι m-Ι n) ϵ.le ϩ.le).const_mul _;have e:∀t:ℝ,((‖∑m∈M,b m*Ã (↑(-(t*Ι m))*I)‖^2:ℝ):ℂ)*(Î è t*(Ý ℂ) (Î ë t))=∑m∈M,∑n∈M,b m*(Ý ℂ) (b n)*(Ã (↑(-(t*(Ι m-Ι n)))*I)*(Î è t*(Ý ℂ) (Î ë t))):=by
   intro t;rw[fO,jE,Ĵ,Ζ];refine Ç rfl fun m _=>?_;rw[Ζ];refine Ç rfl fun n _=>?_;rw[ϒ,ov];have:Ã (↑(-(t*(Ι m-Ι n)))*I)=Ã (↑(-(t*Ι m))*I)*Ã (↑(t*Ι n)*I):=by rw[←Ď];congr 1;push_cast;ring
   rw[this];ring
  simp_rw[e];rw[Ŗ _ (fun m _=>ŗ _ (fun n _=>hint m n)),Õ];refine Ç rfl fun m _=>?_;rw[Ŗ _ (fun n _=>hint m n),Õ];refine Ç rfl fun n _=>?_;rw[ð,gb];have pu:(Ð:ℂ)≠0:=by exact_mod_cast qY
  push_cast;field_simp
 rw[hL,hR]
lemma fa(è ë:ℝ)(ϵ:0<è)(ϩ:0<ë)(Ϸ aE:ℝ)(M:ý ℕ)(Ι:ℕ→ℝ)(b:ℕ→ℂ):∫v,‖(Ϸ:ℂ)*(∑m∈M,b m*(Ć è (Ι m-v):ℂ))+(aE:ℂ)*(∑m∈M,b m*(Ć ë (Ι m-v):ℂ))‖^2=(1/(2*Ð))*∫t,‖∑m∈M,b m*Ã (↑(-(t*Ι m))*I)‖^2*‖(Ϸ:ℂ)*Î è t+(aE:ℂ)*Î ë t‖^2:=by
 have fO:∀w:ℂ,((‖w‖^2:ℝ):ℂ)=w*(Ý ℂ) w:=by intro w;rw[Ϣ,ŉ]
 set F1:ℝ→ℂ:=fun v=>∑m∈M,b m*(Ć è (Ι m-v):ℂ);set F2:ℝ→ℂ:=fun v=>∑m∈M,b m*(Ć ë (Ι m-v):ℂ);set D:ℝ→ℂ:=fun t=>∑m∈M,b m*Ã (↑(-(t*Ι m))*I);have kg:∀ġ Ĝ:ℝ,0<ġ→0<Ĝ→ô fun v=>(∑m∈M,b m*(Ć ġ (Ι m-v):ℂ))*(Ý ℂ) (∑n∈M,b n*(Ć Ĝ (Ι n-v):ℂ)):=by
  intro ġ Ĝ aW ci;have:(fun v=>(∑m∈M,b m*(Ć ġ (Ι m-v):ℂ))*(Ý ℂ) (∑n∈M,b n*(Ć Ĝ (Ι n-v):ℂ)))=fun v=>∑m∈M,∑n∈M,b m*(Ć ġ (Ι m-v):ℂ)*((Ý ℂ) (b n)*(Ć Ĝ (Ι n-v):ℂ)):=by funext v;simp_rw[jE,ϒ,ĩ,Ĵ]
  rw[this];refine ŗ _ fun m _=>ŗ _ fun n _=>?_;refine((cc Ĝ (Ι n)).const_mul (‖b m‖*‖b n‖*Á ġ)).mono' ?_ ?_;·exact(((by fun_prop:Ě fun _:ℝ=>b m).aestronglyMeasurable.mul (ñ.comp ((ſ ġ).comp (Ê.sub þ))).aestronglyMeasurable).mul ((by fun_prop:Ě fun _:ℝ=>(Ý ℂ) (b n)).aestronglyMeasurable.mul (ñ.comp ((ſ Ĝ).comp (Ê.sub þ))).aestronglyMeasurable))
  ·refine È fun v=>?_;rw[í,í,í,Û,Û,ϗ,Ï (š _ _),Ï (š _ _)];have h1:=di ġ (Ι m-v);have h2:=š Ĝ (Ι n-v);have:=Þ (b m);have:=Þ (b n);calc‖b m‖*Ć ġ (Ι m-v)*(‖b n‖*Ć Ĝ (Ι n-v))=‖b m‖*‖b n‖*Ć ġ (Ι m-v)*Ć Ĝ (Ι n-v):=by ring
   _≤‖b m‖*‖b n‖*Á ġ*Ć Ĝ (Ι n-v):=by gcongr
 have ke:∀ġ Ĝ:ℝ,0<ġ→0<Ĝ→ô fun t:ℝ=>((‖D t‖^2:ℝ):ℂ)*(Î ġ t*(Ý ℂ) (Î Ĝ t)):=by
  intro ġ Ĝ aW ci;set B0:ℝ:=∑m∈M,‖b m‖;have tv:∀t,‖D t‖≤B0:=fun t=>(Ĭ _ _).trans (Í fun m _=>by rw[í,ø,ł]);refine(ĺ.const_mul (B0^2*((Á ġ+1)*(Á Ĝ+1)))).mono' ?_ (È fun t=>?_)
  ·have yM:Ě D:=Ϝ M fun m _=>by fun_prop
   have tW:Ě (fun t:ℝ=>Î ġ t):=by unfold Î;exact σ (by fun_prop) (by fun_prop) ő
   have oB:Ě (fun t:ℝ=>(Ý ℂ) (Î Ĝ t)):=jZ.comp (by unfold Î;exact σ (by fun_prop) (by fun_prop) ő);exact((cO.comp (yM.norm.pow 2)).mul (tW.mul oB)).aestronglyMeasurable
  ·rw[í,Û,Ï (Ú _),í,ϗ];have h1:=Κ ġ t aW.le;have h2:=Κ Ĝ t ci.le;have xY:Æ (1+t^2)*Æ (1+t^2)=1+t^2:=Ī (by positivity);have h3:‖D t‖^2≤B0^2:=Ö (Þ _) (tv t) 2;have h4:‖Î ġ t‖*‖Î Ĝ t‖≤(Á ġ+1)*(Á Ĝ+1)*(1+t^2)⁻¹:=by
    calc‖Î ġ t‖*‖Î Ĝ t‖≤((Á ġ+1)/Æ (1+t^2))*((Á Ĝ+1)/Æ (1+t^2)):=by gcongr
    _=(Á ġ+1)*(Á Ĝ+1)*(1+t^2)⁻¹:=by rw[kq,xY,Ş]
   calc‖D t‖^2*(‖Î ġ t‖*‖Î Ĝ t‖)≤B0^2*((Á ġ+1)*(Á Ĝ+1)*(1+t^2)⁻¹):=by gcongr
   _=B0^2*((Á ġ+1)*(Á Ĝ+1))*(1+t^2)⁻¹:=by ring
 apply jL;rw[←ω,ϭ,←ω];have eL:(fun v=>((‖(Ϸ:ℂ)*F1 v+(aE:ℂ)*F2 v‖^2:ℝ):ℂ))=fun v=>((Ϸ^2:ℝ):ℂ)*(F1 v*(Ý ℂ) (F1 v))+((Ϸ*aE:ℝ):ℂ)*(F1 v*(Ý ℂ) (F2 v))+((aE*Ϸ:ℝ):ℂ)*(F2 v*(Ý ℂ) (F1 v))+((aE^2:ℝ):ℂ)*(F2 v*(Ý ℂ) (F2 v)):=by funext v;rw[fO,EO,ϒ,ϒ,ĩ,ĩ];push_cast;ring
 have eR:(fun t=>(((‖D t‖^2*‖(Ϸ:ℂ)*Î è t+(aE:ℂ)*Î ë t‖^2:ℝ)):ℂ))=fun t=>((Ϸ^2:ℝ):ℂ)*(((‖D t‖^2:ℝ):ℂ)*(Î è t*(Ý ℂ) (Î è t)))+((Ϸ*aE:ℝ):ℂ)*(((‖D t‖^2:ℝ):ℂ)*(Î è t*(Ý ℂ) (Î ë t)))+((aE*Ϸ:ℝ):ℂ)*(((‖D t‖^2:ℝ):ℂ)*(Î ë t*(Ý ℂ) (Î è t)))+((aE^2:ℝ):ℂ)*(((‖D t‖^2:ℝ):ℂ)*(Î ë t*(Ý ℂ) (Î ë t))):=by funext t;rw[ϭ,fO ((Ϸ:ℂ)*Î è t+(aE:ℂ)*Î ë t),EO,ϒ,ϒ,ĩ,ĩ];push_cast;ring
 rw[eL,eR];have ur:ô fun v=>((Ϸ^2:ℝ):ℂ)*(F1 v*(Ý ℂ) (F1 v)):=(kg è è ϵ ϵ).const_mul _;have uq:ô fun v=>((Ϸ*aE:ℝ):ℂ)*(F1 v*(Ý ℂ) (F2 v)):=(kg è ë ϵ ϩ).const_mul _;have uo:ô fun v=>((aE*Ϸ:ℝ):ℂ)*(F2 v*(Ý ℂ) (F1 v)):=(kg ë è ϩ ϵ).const_mul _;have xC:ô fun v=>((aE^2:ℝ):ℂ)*(F2 v*(Ý ℂ) (F2 v)):=(kg ë ë ϩ ϩ).const_mul _;have nI:ô fun v=>((Ϸ^2:ℝ):ℂ)*(F1 v*(Ý ℂ) (F1 v))+((Ϸ*aE:ℝ):ℂ)*(F1 v*(Ý ℂ) (F2 v)):=ur.add uq;have nH:ô fun v=>((Ϸ^2:ℝ):ℂ)*(F1 v*(Ý ℂ) (F1 v))+((Ϸ*aE:ℝ):ℂ)*(F1 v*(Ý ℂ) (F2 v))+((aE*Ϸ:ℝ):ℂ)*(F2 v*(Ý ℂ) (F1 v)):=nI.add uo;have un:ô fun t=>((Ϸ^2:ℝ):ℂ)*(((‖D t‖^2:ℝ):ℂ)*(Î è t*(Ý ℂ) (Î è t))):=(ke è è ϵ ϵ).const_mul _;have um:ô fun t=>((Ϸ*aE:ℝ):ℂ)*(((‖D t‖^2:ℝ):ℂ)*(Î è t*(Ý ℂ) (Î ë t))):=(ke è ë ϵ ϩ).const_mul _;have ul:ô fun t=>((aE*Ϸ:ℝ):ℂ)*(((‖D t‖^2:ℝ):ℂ)*(Î ë t*(Ý ℂ) (Î è t))):=(ke ë è ϩ ϵ).const_mul _;have xB:ô fun t=>((aE^2:ℝ):ℂ)*(((‖D t‖^2:ℝ):ℂ)*(Î ë t*(Ý ℂ) (Î ë t))):=(ke ë ë ϩ ϩ).const_mul _;have nG:ô fun t=>((Ϸ^2:ℝ):ℂ)*(((‖D t‖^2:ℝ):ℂ)*(Î è t*(Ý ℂ) (Î è t)))+((Ϸ*aE:ℝ):ℂ)*(((‖D t‖^2:ℝ):ℂ)*(Î è t*(Ý ℂ) (Î ë t))):=un.add um;have nF:ô fun t=>((Ϸ^2:ℝ):ℂ)*(((‖D t‖^2:ℝ):ℂ)*(Î è t*(Ý ℂ) (Î è t)))+((Ϸ*aE:ℝ):ℂ)*(((‖D t‖^2:ℝ):ℂ)*(Î è t*(Ý ℂ) (Î ë t)))+((aE*Ϸ:ℝ):ℂ)*(((‖D t‖^2:ℝ):ℂ)*(Î ë t*(Ý ℂ) (Î è t))):=nG.add ul;rw[aY nH xC,aY nI uo,aY ur uq,aY nF xB,aY nG ul,aY un um,ð,ð,ð,ð,ð,ð,ð,ð];rw[af è è ϵ ϵ M Ι b,af è ë ϵ ϩ M Ι b,af ë è ϩ ϵ M Ι b,af ë ë ϩ ϩ M Ι b];simp only[D];push_cast;ring
lemma bV(θ:ℝ):‖Ã ((θ:ℂ)*I)-1-(θ:ℂ)*I‖≤θ^2:=by
 have vT:|Ŵ θ-1|≤θ^2/2:=by have h1:=q4 θ;have h2:=Ϧ (x:=θ);rw[ϛ];constructor<;>linarith
 have sk:|ű θ-θ|≤θ^2/2:=by
  suffices h:∀u:ℝ,0≤u→|ű u-u|≤u^2/2 by
   rcases mb 0 θ with h0|h0;·exact h θ h0
   ·have:=h (-θ) (by linarith);rw[uf,neg_sq]at this;rwa[show-ű θ- -θ=-(ű θ-θ)by ring,ek]at this
  intro u hu;have eF:ű u≤u:=Real.sin_le hu;rw[Ŕ (by linarith)];have vx:u-u^2/2≤ű u:=by
   have hf:∀x∈me (0:ℝ) u,i_ (fun t=>ű t-t+t^2/2) (Ŵ x-1+x) x:=by
    intro x _;have h1:i_ ű (Ŵ x) x:=Real.hasDerivAt_sin x;have h2:i_ (fun t:ℝ=>t) 1 x:=Bu x;have h3:i_ (fun t:ℝ=>t^2/2) x x:=by simpa using((hasDerivAt_pow 2 x).div_const 2)
    exact(h1.sub h2).add h3
   have ex:MonotoneOn (fun t=>ű t-t+t^2/2) (me 0 u):=by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_;·exact(by fun_prop:Ě fun t:ℝ=>ű t-t+t^2/2).continuousOn
    ·exact fun x hx=>(hf x (k9 hx)).differentiableAt.differentiableWithinAt
    ·intro x hx;rw[(hf x (k9 hx)).deriv];have dX:0≤x:=(k9 hx).1;have h1:1-Ŵ x≤x:=by
      by_cases nL:x≤2;·have:=Ϧ (x:=x);nlinarith
      ·have:=Real.neg_one_le_cos x;linarith
     linarith
   have:=ex (Set.left_mem_Icc.2 hu) (Set.right_mem_Icc.2 hu) hu;simp at this;linarith
  linarith
 have Ci:(Ã ((θ:ℂ)*I)-1-(θ:ℂ)*I).re=Ŵ θ-1:=by rw[gn];simp[←fN,←fL]
 have CQ:(Ã ((θ:ℂ)*I)-1-(θ:ℂ)*I).im=ű θ-θ:=by rw[gn];simp[←fN,←fL]
 rw[gS,aw,Ci,CQ];have B':(Ŵ θ-1)^2≤(θ^2/2)^2:=by rw[←Ϫ (Ŵ θ-1)];exact Ö (ύ _) vT 2
 have uK:(ű θ-θ)^2≤(θ^2/2)^2:=by rw[←Ϫ (ű θ-θ)];exact Ö (ύ _) sk 2
 calc Æ ((Ŵ θ-1)*(Ŵ θ-1)+(ű θ-θ)*(ű θ-θ))≤Æ ((θ^2)^2):=by apply ÿ;nlinarith
 _=θ^2:=Ű (Ú θ)
lemma a0(δ t:ℝ)(dp:0<δ):‖Î δ t/((Á δ-1:ℝ):ℂ)-1‖≤2*Á δ*δ*|t|:=by
 have gC:0<Á δ-1:=by linarith[fP dp.ne']
 have AF:((Á δ-1:ℝ):ℂ)≠0:=by exact_mod_cast gC.ne'
 have jw:=ő t;have iL:Î δ t/((Á δ-1:ℝ):ℂ)-1=((Á δ:ℂ)*(Ã (((δ*t:ℝ):ℂ)*I)-1-((δ*t:ℝ):ℂ)*I)+Ì*(t:ℂ)*(((Á δ*δ-(Á δ-1):ℝ):ℂ)))/(((Á δ-1:ℝ):ℂ)*(1+Ì*(t:ℂ))):=by
  unfold Î;have fu:Ã ((δ:ℂ)*(1+Ì*(t:ℂ)))=(Á δ:ℂ)*Ã (((δ*t:ℝ):ℂ)*I):=by rw[Ź,←Ď];congr 1;push_cast;ring
  rw[fu];field_simp;push_cast;ring
 rw[iL,dP,í,Û,Ï gC.le];have m_:‖(1:ℂ)+Ì*(t:ℂ)‖=Æ (1+t^2):=by rw[gS,aw];simp[sq]
 rw[m_];have mY:‖(Á δ:ℂ)*(Ã (((δ*t:ℝ):ℂ)*I)-1-((δ*t:ℝ):ℂ)*I)+Ì*(t:ℂ)*(((Á δ*δ-(Á δ-1):ℝ):ℂ))‖≤Á δ*(δ*t)^2+|t| *(Á δ*δ^2):=by
  refine(al _ _).trans (Ĳ ?_ ?_);·rw[í,Û,Ï (ã δ).le];exact É (bV (δ*t)) (ã δ).le
  ·rw[í,í,Complex.norm_I,Ř,Û,Û,ģ,ģ];have h1:0≤Á δ*δ-(Á δ-1):=by
    have:=ì (-δ);have h2:Á (-δ)*Á δ=1:=by rw[←ą];simp
    nlinarith[ã δ]
   have h2:Á δ*δ-(Á δ-1)≤Á δ*δ^2:=by
    have h3:Á δ-1≥δ:=by linarith[ì δ]
    have h4:Á δ-1≤δ*Á δ:=by linarith
    nlinarith[ã δ]
   rw[é h1];exact É h2 (ύ t)
 have vx:δ≤Á δ-1:=by linarith[ì δ]
 have p3:0<Æ (1+t^2):=gj.2 (by positivity);have Bt:1≤Æ (1+t^2):=Real.one_le_sqrt.2 (by nlinarith[Ú t]);have uE:|t|≤Æ (1+t^2):=by rw[←Real.sqrt_sq_eq_abs];exact ÿ (by nlinarith[Ú t])
 have xV:t^2≤|t| *Æ (1+t^2):=by
  calc t^2=|t| *|t|:=by rw[←Ϫ t,sq]
  _≤|t| *Æ (1+t^2):=É uE (ύ t)
 rw[Đ (EJ gC p3)];calc‖(Á δ:ℂ)*(Ã (((δ*t:ℝ):ℂ)*I)-1-((δ*t:ℝ):ℂ)*I)+Ì*(t:ℂ)*(((Á δ*δ-(Á δ-1):ℝ):ℂ))‖≤Á δ*(δ*t)^2+|t| *(Á δ*δ^2):=mY
 _=Á δ*δ^2*(t^2+|t|):=by ring
 _≤Á δ*δ^2*(|t| *Æ (1+t^2)+|t| *Æ (1+t^2)):=by gcongr;nlinarith
 _=2*Á δ*δ*|t| *(δ*Æ (1+t^2)):=by ring
 _≤2*Á δ*δ*|t| *((Á δ-1)*Æ (1+t^2)):=by gcongr
lemma bL(δ t:ℝ):‖Î δ t‖^2=((Á δ-1)^2+2*Á δ*(1-Ŵ (δ*t)))/(1+t^2):=by
 unfold Î;rw[dP,dC];have jw:‖(1:ℂ)+Ì*(t:ℂ)‖^2=1+t^2:=by rw[nE,aw];simp[sq]
 rw[jw];congr 1;have fu:Ã ((δ:ℂ)*(1+Ì*(t:ℂ)))=(Á δ:ℂ)*(Ŵ (δ*t)+ű (δ*t)*I):=by
  have:(δ:ℂ)*(1+Ì*(t:ℂ))=(δ:ℂ)+((δ*t:ℝ):ℂ)*I:=by push_cast;ring
  rw[this,Ď,←Ź,gn];simp[fN,fL]
 rw[fu,nE,aw];simp only[sub_re,sub_im,mul_re,mul_im,add_re,add_im,gm,Complex.ofReal_im,Complex.I_re,Complex.I_im,one_re,one_im,aa,qO,eX,jG,ł];have AM:=ll (δ*t);nlinarith[Ú (Á δ),AM]
lemma ϯ(δ t:ℝ)(dp:0<δ)(hO:δ≤1):‖Î δ t/((Á δ-1:ℝ):ℂ)‖^2≤9:=by
 have gC:0<Á δ-1:=by linarith[fP dp.ne']
 have vx:δ≤Á δ-1:=by linarith[ì δ]
 have hE:Á δ≤3:=by have:=ď.2 hO;linarith[ī]
 rw[dP,dC,Û,Ï gC.le,bL];have h1:Á δ-1≤δ*Á δ:=by
  have:=ì (-δ);have h2:Á (-δ)*Á δ=1:=by rw[←ą];simp
  nlinarith[ã δ]
 have hc:1-Ŵ (δ*t)≤(δ*t)^2/2:=by have:=Ϧ (x:=δ*t);linarith
 have mY:((Á δ-1)^2+2*Á δ*(1-Ŵ (δ*t)))/(1+t^2)≤Á δ^2*δ^2:=by
  rw[Đ (by positivity)];have wx:1≤Á δ:=by linarith[ì δ]
  have fO:(Á δ-1)^2≤(δ*Á δ)^2:=Ö gC.le h1 2;nlinarith[Ú (δ*t),Ú δ,ã δ]
 rw[Đ (bn gC)];calc((Á δ-1)^2+2*Á δ*(1-Ŵ (δ*t)))/(1+t^2)≤Á δ^2*δ^2:=mY
 _≤3^2*(Á δ-1)^2:=by gcongr
 _=9*(Á δ-1)^2:=by ring
lemma ϰ(δ t:ℝ)(dp:0<δ)(hO:δ≤1)(ht:t≠0):‖Î δ t/((Á δ-1:ℝ):ℂ)‖^2≤16/(δ^2*t^2):=by
 have gC:0<Á δ-1:=by linarith[fP dp.ne']
 have vx:δ≤Á δ-1:=by linarith[ì δ]
 have hE:Á δ≤3:=by have:=ď.2 hO;linarith[ī]
 rw[dP,dC,Û,Ï gC.le];have h1:=Κ δ t dp.le;have h2:‖Î δ t‖^2≤(Á δ+1)^2/(1+t^2):=by
  calc‖Î δ t‖^2≤((Á δ+1)/Æ (1+t^2))^2:=Ö (Þ _) h1 2
  _=(Á δ+1)^2/(1+t^2):=by rw[dC,aJ (by positivity)]
 have nQ:0<t^2:=ua ht;have h3:(Á δ+1)^2/(1+t^2)≤16/t^2:=by
  rw[ä (by positivity) nQ];have fO:(Á δ+1)^2≤16:=by nlinarith[ã δ]
  nlinarith[nQ]
 have h4:‖Î δ t‖^2≤16/t^2:=Ò h2 h3;rw[ä (bn gC) (by positivity)];calc‖Î δ t‖^2*(δ^2*t^2)≤(16/t^2)*(δ^2*t^2):=by gcongr
 _=16*δ^2:=by field_simp
 _≤16*(Á δ-1)^2:=by gcongr
lemma dh(δ t:ℝ)(dp:0<δ)(ht:|δ*t|≤1):δ^2/4≤‖Î δ t‖^2:=by
 rw[bL];have vx:δ≤Á δ-1:=by linarith[ì δ]
 have wx:1≤Á δ:=by linarith[ì δ]
 have vT:1-Ŵ (δ*t)≥(δ*t)^2/8:=by
  have uB:1-Ŵ (δ*t)=2*ű (δ*t/2)^2:=by have:=Real.cos_two_mul (δ*t/2);have AM:=ll (δ*t/2);rw[show 2*(δ*t/2)=δ*t by ring]at this;linarith
  rw[uB];set u:=|δ*t|/2;have mQ:0≤u:=by positivity
  have E7:u≤1/2:=by simp only[u];linarith
  have sk:u/2≤ű u:=by
   by_cases h0:u=0;·simp[h0]
   ·have B5:0<u:=ma mQ (Ne.symm h0);have:=Real.sin_gt_sub_cube B5;nlinarith[Ú u]
  have fO:ű (δ*t/2)^2=ű u^2:=by
   rcases mb 0 (δ*t)with h|h;·simp[u,é h]
   ·simp[u,Ŕ h,neg_div,uf]
  rw[fO];have fs:(u/2)^2≤ű u^2:=Ö (by positivity) sk 2;have E6:(δ*t)^2=(2*u)^2:=by simp only[u];rw[mul_div_cancel₀ _ (by norm_num),Ϫ]
  nlinarith
 rw[ä (by norm_num) (by positivity)];have fO:δ^2≤(Á δ-1)^2:=Ö dp.le vx 2;nlinarith[Ú (δ*t)]
lemma ŏ(A B:ℝ)(hA:0≤A)(En:A≤B):((Â ⌈A⌉₊ ⌊B⌋₊).card:ℝ)≤B-A+1:=by
 rw[aO];by_cases h:⌈A⌉₊≤⌊B⌋₊+1;·rw[Ϗ h,ie,bC];have h1:(⌊B⌋₊:ℝ)≤B:=ĵ (Ò hA En);have h2:A≤(⌈A⌉₊:ℝ):=Ŭ A;linarith
 ·push_neg at h;have:⌊B⌋₊+1-⌈A⌉₊=0:=Nat.sub_eq_zero_of_le h.le;rw[this,Nat.cast_zero];linarith
lemma et(X į:ℝ)(hX:10≤X)(gV:1≤į)(y8:į≤X/4)(a:ℕ→ℂ)(ha:∀m,‖a m‖≤1):let M:=Â ⌈X⌉₊ ⌊4*X⌋₊;∫t in(-į)..į,‖∑m∈M,(a m/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2≤384*Ð:=by
 intro M;set δ:=1/į with dp;have jq:0<δ:=by positivity
 have hO:δ≤1:=by rw[dp,Ō (by linarith)];exact gV
 set b:ℕ→ℂ:=fun m=>a m/(m:ℂ);set F:ℝ→ℂ:=fun v=>∑m∈M,b m*(Ć δ (À m-v):ℂ);set D:ℝ→ℂ:=fun t=>∑m∈M,b m*Ã (↑(-(t*À m))*I);have jW:∀m∈M,0< m:=fun m hm=>by have:(X:ℝ)≤ m:=Ò (Ŭ X) (by exact_mod_cast(Ä.1 hm).1);exact_mod_cast(by linarith:(0:ℝ)< m)
 have w2:=fa δ δ jq jq 1 0 M (fun m=>À m) b;simp only[fM,Ř,e8,eX,jG]at w2;have ts:∀v:ℝ,v∉Icc (À X-δ) (À (4*X))→F v=0:=by
  intro v hv;refine Ϯ fun m hm=>?_;have jP:X≤(m:ℝ):=Ò (Ŭ X) (by exact_mod_cast(Ä.1 hm).1);have mu:(m:ℝ)≤4*X:=Ò (by exact_mod_cast(Ä.1 hm).2) (ĵ (by linarith));have Ax:À X≤À m:=Ø (by linarith) jP;have w8:À m≤À (4*X):=Ø (by exact_mod_cast jW m hm) mu;have n9:À m-v∉Icc 0 δ:=by intro qd;apply hv;exact⟨by linarith[qd.2],by linarith[qd.1]⟩
  simp[Ć,Set.indicator_of_notMem n9]
 have wt:∀v∈Icc (À X-δ) (À (4*X)),‖F v‖≤4*δ:=by
  intro v hv;set y:=Á v;have hy:0<y:=ã v;have hW:=cW M jW a δ y hy;rw[İ]at hW;have D9:‖F v‖=‖ό M a δ y‖/y:=by rw[hW,í,Û,Ï hy.le,mul_div_cancel_left₀ _ hy.ne']
  rw[D9,Đ hy];have DB:‖ό M a δ y‖≤((Â ⌈y⌉₊ ⌊y*Á δ⌋₊).card:ℝ):=by
   unfold ό;calc‖∑m∈M,a m*(if y≤(m:ℝ)∧(m:ℝ)≤y*Á δ then 1 else 0)‖≤∑m∈M,‖a m*(if y≤(m:ℝ)∧(m:ℝ)≤y*Á δ then 1 else 0)‖:=Ĭ _ _
   _≤∑m∈M,(if y≤(m:ℝ)∧(m:ℝ)≤y*Á δ then(1:ℝ)else 0):=by
    refine Í fun m _=>?_;split_ifs;·rw[ł];exact ha m
    ·simp
   _=((M.filter (fun m:ℕ=>y≤(m:ℝ)∧(m:ℝ)≤y*Á δ)).card:ℝ):=by rw[bJ]
   _≤((Â ⌈y⌉₊ ⌊y*Á δ⌋₊).card:ℝ):=by exact_mod_cast ŀ fun m hm=>by rw[Å]at hm;exact Ä.2 ⟨Ŷ.2 hm.2.1,(Γ (by positivity)).2 hm.2.2⟩
  have ϐ:=ŏ y (y*Á δ) hy.le (by nlinarith[ì δ]);have yD:Á δ-1≤3*δ:=by
   have h1:Á δ-1≤δ*Á δ:=by
    have:=ì (-δ);have h2:Á (-δ)*Á δ=1:=by rw[←ą];simp
    nlinarith[ã δ]
   have h2:Á δ≤3:=Ò (ď.2 hO) (by linarith[ī]);nlinarith
  have z7:X/3≤y:=by
   have:Á (À X-δ)≤y:=ď.2 hv.1;rw[ų,ĥ (by linarith)]at this;have h2:Á δ≤3:=Ò (ď.2 hO) (by linarith[ī]);calc X/3≤X/Á δ:=Ü (by linarith) (ã δ) h2
   _≤y:=this
  have Bs:1≤y*δ:=by rw[dp];rw[an,i5 (by linarith)];linarith
  nlinarith
 have wj:∫v,‖F v‖^2≤48*δ^2:=by
  set I:=Icc (À X-δ) (À (4*X));have zA:(fun v=>‖F v‖^2)=I.indicator (fun v=>‖F v‖^2):=by
   funext v;rw[ŵ];split_ifs with h;·rfl
   ·simp[ts v h]
  rw[zA,i9 φ];have iR:ó F:=Į M fun m _=>Ê.mul (ñ.comp ((ſ δ).comp (Ê.sub þ)));have ws:ϥ (fun v=>‖F v‖^2) I:=by refine(Ŀ (C:=(4*δ)^2) (hs:=tI.ne)).mono' (iR.norm.pow_const 2).aestronglyMeasurable ?_;refine(Ā φ).2 (È fun v hv=>?_);rw[Ï (Ú _)];exact Ö (Þ _) (wt v hv) 2
  have eF:∫v in I,‖F v‖^2≤∫_ in I,(4*δ)^2:=ŕ ws (Ŀ (hs:=tI.ne)) φ fun v hv=>Ö (Þ _) (wt v hv) 2;rw[ui,Ĺ,Measure.real_def,Real.volume_Icc]at eF;have CH:À (4*X)-(À X-δ)≤3:=by
   rw[ug (by norm_num) (by linarith)];have mv:À 4≤2:=by
    have:(4:ℝ)≤Á 2:=by have:=ì (1:ℝ);rw[show(2:ℝ)=1+1 by ring,ą];nlinarith
    exact(el (by norm_num)).2 this
   linarith
  have vg:0≤À (4*X)-(À X-δ):=by have:À X≤À (4*X):=Ø (by linarith) (by linarith);linarith
  rw[ENNReal.toReal_ofReal vg]at eF;nlinarith
 have rR:ô fun t=>‖D t‖^2*‖Î δ t‖^2:=by
  set B0:ℝ:=∑m∈M,‖b m‖;have tv:∀t,‖D t‖≤B0:=fun t=>(Ĭ _ _).trans (Í fun m _=>by rw[í,ø,ł]);refine(ĺ.const_mul (B0^2*(Á δ+1)^2)).mono' ?_ (È fun t=>?_)
  ·have yM:Ě D:=Ϝ M fun m _=>by fun_prop
   have yG:Ě (fun t:ℝ=>Î δ t):=by unfold Î;exact σ (by fun_prop) (by fun_prop) ő
   exact((yM.norm.pow 2).mul (yG.norm.pow 2)).aestronglyMeasurable
  ·rw[Ï (by positivity)];have h1:‖D t‖^2≤B0^2:=Ö (Þ _) (tv t) 2;have h2:‖Î δ t‖^2≤(Á δ+1)^2*(1+t^2)⁻¹:=by
    calc‖Î δ t‖^2≤((Á δ+1)/Æ (1+t^2))^2:=Ö (Þ _) (Κ δ t jq.le) 2
    _=(Á δ+1)^2*(1+t^2)⁻¹:=by rw[dC,aJ (by positivity),Ş]
   calc‖D t‖^2*‖Î δ t‖^2≤B0^2*((Á δ+1)^2*(1+t^2)⁻¹):=by gcongr
   _=B0^2*(Á δ+1)^2*(1+t^2)⁻¹:=by ring
 have A0:(δ^2/4)*∫t in(-į)..į,‖D t‖^2≤∫t,‖D t‖^2*‖Î δ t‖^2:=by
  rw[à (by linarith),←ð];have tu:Ě fun t=>‖D t‖^2:=(Ϝ M fun m _=>by fun_prop).norm.pow 2;calc
  ∫t in Ioc (-į) į,(δ^2/4)*‖D t‖^2≤∫t in Ioc (-į) į,‖D t‖^2*‖Î δ t‖^2:=by
   refine ŕ ((tu.integrableOn_Icc.mono_set ζ).const_mul _) rR.integrableOn ĉ fun t ht=>?_;have uF:|δ*t|≤1:=by rw[Ÿ,ĸ jq,dp,aH,inv_mul_le_iff₀ (by linarith),ł,ϛ];exact⟨ht.1.le,ht.2⟩
   have w7:=dh δ t jq uF;nlinarith[Ú ‖D t‖]
  _≤∫t,‖D t‖^2*‖Î δ t‖^2:=bI rR (È fun t=>by positivity)
 have pu:0<2*Ð:=by positivity
 have rH:(1/(2*Ð))*((δ^2/4)*∫t in(-į)..į,‖D t‖^2)≤48*δ^2:=by
  calc(1/(2*Ð))*((δ^2/4)*∫t in(-į)..į,‖D t‖^2)≤(1/(2*Ð))*∫t,‖D t‖^2*‖Î δ t‖^2:=by gcongr
  _=∫v,‖F v‖^2:=w2.symm
  _≤48*δ^2:=wj
 have xJ:0<δ^2:=bn jq;have jv:δ^2*(∫t in(-į)..į,‖D t‖^2)≤δ^2*(384*Ð):=by
  have:=É rH (by positivity:(0:ℝ)≤8*Ð);have F4:8*Ð*(1/(2*Ð)*(δ^2/4*∫t in(-į)..į,‖D t‖^2))=δ^2*∫t in(-į)..į,‖D t‖^2:=by field_simp;ring
  have FQ:8*Ð*(48*δ^2)=δ^2*(384*Ð):=by ring
  linarith
 exact cb jv xJ
lemma jD(M:ý ℕ)(a:ℕ→ℝ)(t:ℝ):‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-((-t)*À m))*I)‖^2=‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2:=by
 have oz:∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-((-t)*À m))*I)=(Ý ℂ) (∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)):=by rw[jE];refine Ç rfl fun m _=>?_;rw[ϒ,map_div₀,ĩ,map_natCast,←ax,ϒ,ĩ,bd];congr 2;push_cast;ring
 rw[oz,ϗ]
lemma dy(M:ý ℕ)(a:ℕ→ℝ)(į H B δ Ĕ:ℝ)(gV:1≤į)(c8:į≤H)(dp:0<δ)(hO:δ≤1)(fq:0<Ĕ)(fY:Ĕ≤1)(rb:δ≤4*Ĕ)(wq:1≤6*δ*H)(mF:1≤Ĕ*H)(dN:∫t in(-į)..į,‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2≤384*Ð)(hB:∀T:ℝ,H≤T→H/T*∫t in T..(2*T),‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2≤B):∫t,‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2*‖((Á δ-1)⁻¹:ℂ)*Î δ t+(-((Á Ĕ-1)⁻¹):ℂ)*Î Ĕ t‖^2≤900*(į*Ĕ)^2*(384*Ð)+72*(∫t in į..H,‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2)+4736*B:=by
 set f:ℝ→ℝ:=fun t=>‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2;set w:ℝ→ℝ:=fun t=>‖((Á δ-1)⁻¹:ℂ)*Î δ t+(-((Á Ĕ-1)⁻¹):ℂ)*Î Ĕ t‖^2;have kS:∀t,0≤f t:=fun t=>Ú _;have m7:Ě f:=(Ϝ M fun m _=>by fun_prop).norm.pow 2;have lN:∀t,f (-t)=f t:=fun t=>jD M a t;set F0:ℝ:=(∑m∈M,‖(a m:ℂ)/(m:ℂ)‖)^2;have h9:∀t,f t≤F0:=fun t=>by refine Ö (Þ _) ((Ĭ _ _).trans (Í fun m _=>?_)) 2;rw[í,ø,ł]
 have Ac:∀t,0≤w t:=fun t=>Ú _;have xN:Ě w:=by
  have tW:Ě (fun t:ℝ=>Î δ t):=by unfold Î;exact σ (by fun_prop) (by fun_prop) ő
  have oB:Ě (fun t:ℝ=>Î Ĕ t):=by unfold Î;exact σ (by fun_prop) (by fun_prop) ő
  exact((Ϲ.mul tW).add (Ϲ.mul oB)).norm.pow 2
 have nO:∀t,w t=‖Î δ t/((Á δ-1:ℝ):ℂ)-Î Ĕ t/((Á Ĕ-1:ℝ):ℂ)‖^2:=by intro t;unfold w;congr 2;push_cast;ring
 have fZ:∀t,w t≤36:=by
  intro t;rw[nO];have h1:=ϯ δ t dp hO;have h2:=ϯ Ĕ t fq fY;have h3:‖Î δ t/((Á δ-1:ℝ):ℂ)-Î Ĕ t/((Á Ĕ-1:ℝ):ℂ)‖^2≤2*‖Î δ t/((Á δ-1:ℝ):ℂ)‖^2+2*‖Î Ĕ t/((Á Ĕ-1:ℝ):ℂ)‖^2:=by have hn:=ň (Î δ t/((Á δ-1:ℝ):ℂ)) (Î Ĕ t/((Á Ĕ-1:ℝ):ℂ));have fO:=Ö (Þ _) hn 2;nlinarith[Ú (‖Î δ t/((Á δ-1:ℝ):ℂ)‖-‖Î Ĕ t/((Á Ĕ-1:ℝ):ℂ)‖)]
  linarith
 have gy:∀t,t≠0→w t≤1184*(H^2/t^2):=by
  intro t ht;rw[nO];have h1:=ϰ δ t dp hO ht;have h2:=ϰ Ĕ t fq fY ht;have h3:‖Î δ t/((Á δ-1:ℝ):ℂ)-Î Ĕ t/((Á Ĕ-1:ℝ):ℂ)‖^2≤2*‖Î δ t/((Á δ-1:ℝ):ℂ)‖^2+2*‖Î Ĕ t/((Á Ĕ-1:ℝ):ℂ)‖^2:=by have hn:=ň (Î δ t/((Á δ-1:ℝ):ℂ)) (Î Ĕ t/((Á Ĕ-1:ℝ):ℂ));have fO:=Ö (Þ _) hn 2;nlinarith[Ú (‖Î δ t/((Á δ-1:ℝ):ℂ)‖-‖Î Ĕ t/((Á Ĕ-1:ℝ):ℂ)‖)]
  have nQ:0<t^2:=ua ht;have nw:1/δ^2≤36*H^2:=by rw[Đ (bn dp)];nlinarith
  have Fv:1/Ĕ^2≤H^2:=by rw[Đ (bn fq)];nlinarith
  have t_:16/(δ^2*t^2)≤576*(H^2/t^2):=by rw[show 16/(δ^2*t^2)=16*(1/δ^2)/t^2 by ring,show 576*(H^2/t^2)=16*(36*H^2)/t^2 by ring];gcongr
  have nx:16/(Ĕ^2*t^2)≤16*(H^2/t^2):=by rw[show 16/(Ĕ^2*t^2)=16*(1/Ĕ^2)/t^2 by ring,show 16*(H^2/t^2)=16*H^2/t^2 by ring];gcongr
  linarith
 have nM:∀t,|t|≤į→w t≤900*(į*Ĕ)^2:=by
  intro t ht;rw[nO];have ar:Î δ t/((Á δ-1:ℝ):ℂ)-Î Ĕ t/((Á Ĕ-1:ℝ):ℂ)=(Î δ t/((Á δ-1:ℝ):ℂ)-1)-(Î Ĕ t/((Á Ĕ-1:ℝ):ℂ)-1):=by ring
  rw[ar];have h1:=a0 δ t dp;have h2:=a0 Ĕ t fq;have wx:Á δ≤3:=Ò (ď.2 hO) (by linarith[ī]);have xp:Á Ĕ≤3:=Ò (ď.2 fY) (by linarith[ī]);have h3:‖(Î δ t/((Á δ-1:ℝ):ℂ)-1)-(Î Ĕ t/((Á Ĕ-1:ℝ):ℂ)-1)‖≤30*(į*Ĕ):=by
   calc‖(Î δ t/((Á δ-1:ℝ):ℂ)-1)-(Î Ĕ t/((Á Ĕ-1:ℝ):ℂ)-1)‖≤‖Î δ t/((Á δ-1:ℝ):ℂ)-1‖+‖Î Ĕ t/((Á Ĕ-1:ℝ):ℂ)-1‖:=ň _ _
   _≤2*Á δ*δ*|t|+2*Á Ĕ*Ĕ*|t|:=Ĳ h1 h2
   _≤2*3*(4*Ĕ)*į+2*3*Ĕ*į:=by gcongr
   _=30*(į*Ĕ):=by ring
  calc‖(Î δ t/((Á δ-1:ℝ):ℂ)-1)-(Î Ĕ t/((Á Ĕ-1:ℝ):ℂ)-1)‖^2≤(30*(į*Ĕ))^2:=Ö (Þ _) h3 2
  _=900*(į*Ĕ)^2:=by ring
 have hint:ô fun t=>f t*w t:=by
  have mG:1≤H:=Ò gV c8;refine(ĺ.const_mul (F0*(36+1184*H^2))).mono' (m7.mul xN).aestronglyMeasurable (È fun t=>?_);rw[Ï (Ĉ (kS t) (Ac t))];have Aa:w t≤(36+1184*H^2)*(1+t^2)⁻¹:=by
   rw[←Ş,Ă (by positivity)];by_cases rd:|t|≤1
   ·have h1:=fZ t;have nQ:t^2≤1:=by rw[←Ϫ t];nlinarith[ύ t,rd]
    nlinarith[Ú H]
   ·push_neg at rd;have mq:t≠0:=fun h=>by simp[h]at rd;linarith
    have h1:=gy t mq;have nQ:1<t^2:=by nlinarith[Ϫ t]
    have h2:w t*t^2≤1184*H^2:=by have:=æ h1 (by positivity:(0:ℝ)≤t^2);rwa[ū,div_mul_cancel₀ _ (by positivity)]at this
    have h3:=fZ t;nlinarith
  calc f t*w t≤F0*((36+1184*H^2)*(1+t^2)⁻¹):=by gcongr;exact h9 t
  _=F0*(36+1184*H^2)*(1+t^2)⁻¹:=by ring
 have Ν:∫t,f t*w t=(∫t in wM (-H),f t*w t)+(∫t in Ioc (-H) (-į),f t*w t)+(∫t in Ioc (-į) į,f t*w t)+(∫t in Ioc į H,f t*w t)+(∫t in kr H,f t*w t):=by have h1:=aL (t:=Ioc (-H) (-į)) (eW (ph (-H))) ĉ hint.integrableOn hint.integrableOn;rw[cN (by linarith)]at h1;have h2:=aL (t:=Ioc (-į) į) (eW (ph (-į))) ĉ hint.integrableOn hint.integrableOn;rw[cN (by linarith)]at h2;have h3:=aL (t:=Ioc į H) (eW (ph į)) ĉ hint.integrableOn hint.integrableOn;rw[cN (by linarith)]at h3;have h4:=aL (nn (ph H)) Ņ hint.integrableOn hint.integrableOn;rw[nm,kA]at h4;linarith
 have py:∀T:ℝ,H≤T→∫t in T..(2*T),f t≤B*(T/H):=by
  intro T hT;have o1:0<H:=by linarith
  have lX:0<T:=by linarith
  have:=hB T hT;rw[tJ,Đ lX]at this;rw[ū,Ă o1];linarith
 have Ff:∫t in kr H,f t*w t≤2368*B:=by
  have kL:=aR f kS m7 F0 h9 H B (by linarith) py;have xQ:ϥ (fun t=>f t*(H^2/t^2)) (kr H):=by
   have h2:ϥ (fun t:ℝ=>t^(-2:ℝ)) (kr H):=dB (by norm_num) (by linarith);refine(h2.const_mul (F0*H^2)).mono' (m7.measurable.mul (Ê.div (þ.pow_const 2))).aestronglyMeasurable ?_;refine(Ā Ņ).2 (È fun t ht=>?_);have mq:0<t:=qS (by linarith) ht;rw[Ï (Ĉ (kS t) (by positivity)),gk mq.le,ky,Ş];have:=h9 t;have hp:0≤H^2*(t^2)⁻¹:=by positivity
   nlinarith
  calc
  ∫t in kr H,f t*w t≤∫t in kr H,1184*(f t*(H^2/t^2)):=by
   refine ŕ hint.integrableOn (xQ.const_mul 1184) Ņ fun t ht=>?_;have mq:t≠0:=by linarith[xu.1 ht]
   have:=gy t mq;nlinarith[kS t]
  _=1184*∫t in kr H,f t*(H^2/t^2):=ð _ _
  _≤1184*(2*B):=by gcongr
  _=2368*B:=by ring
 have tT:∫t in wM (-H),f t*w t≤2368*B:=by
  have kL:=aR f kS m7 F0 h9 H B (by linarith) py;have xQ:ϥ (fun t=>f t*(H^2/t^2)) (kr H):=by
   have h2:ϥ (fun t:ℝ=>t^(-2:ℝ)) (kr H):=dB (by norm_num) (by linarith);refine(h2.const_mul (F0*H^2)).mono' (m7.measurable.mul (Ê.div (þ.pow_const 2))).aestronglyMeasurable ?_;refine(Ā Ņ).2 (È fun t ht=>?_);have mq:0<t:=qS (by linarith) ht;rw[Ï (Ĉ (kS t) (by positivity)),gk mq.le,ky,Ş];have:=h9 t;have hp:0≤H^2*(t^2)⁻¹:=by positivity
   nlinarith
  have dY:∫t in wM (-H),f t*w t=∫t in kr H,f t*w (-t):=by rw[←pA H (fun t=>f t*w t)];refine Ŝ Ņ fun t _=>by rw[lN]
  rw[dY];calc
  ∫t in kr H,f t*w (-t)≤∫t in kr H,1184*(f t*(H^2/t^2)):=by
   refine ŕ ?_ (xQ.const_mul 1184) Ņ fun t ht=>?_;·have:ϥ (fun t=>f (-t)*w (-t)) (kr H):=(hint.comp_neg).integrableOn;exact this.congr_fun (fun t _=>by dsimp only;rw[lN]) Ņ
   ·have mq:-t≠0:=by linarith[xu.1 ht]
    have:=gy (-t) mq;rw[neg_sq]at this;nlinarith[kS t]
  _=1184*∫t in kr H,f t*(H^2/t^2):=ð _ _
  _≤1184*(2*B):=by gcongr
  _=2368*B:=by ring
 have Fh:∫t in Ioc (-į) į,f t*w t≤900*(į*Ĕ)^2*(384*Ð):=by
  calc∫t in Ioc (-į) į,f t*w t≤∫t in Ioc (-į) į,(900*(į*Ĕ)^2)*f t:=by refine ŕ hint.integrableOn ((m7.integrableOn_Icc.mono_set ζ).const_mul _) ĉ fun t ht=>?_;have xT:|t|≤į:=ϛ.2 ⟨ht.1.le,ht.2⟩;have:=nM t xT;nlinarith[kS t]
  _=900*(į*Ĕ)^2*∫t in(-į)..į,f t:=by rw[ð,←à (by linarith)]
  _≤900*(į*Ĕ)^2*(384*Ð):=by gcongr
 have Fg:∫t in Ioc į H,f t*w t≤36*∫t in į..H,f t:=by
  calc∫t in Ioc į H,f t*w t≤∫t in Ioc į H,36*f t:=by refine ŕ hint.integrableOn ((m7.integrableOn_Icc.mono_set ζ).const_mul _) ĉ fun t _=>?_;have:=fZ t;nlinarith[kS t]
  _=36*∫t in į..H,f t:=by rw[ð,←à c8]
 have yb:∫t in Ioc (-H) (-į),f t*w t≤36*∫t in į..H,f t:=by
  calc∫t in Ioc (-H) (-į),f t*w t≤∫t in Ioc (-H) (-į),36*f t:=by refine ŕ hint.integrableOn ((m7.integrableOn_Icc.mono_set ζ).const_mul _) ĉ fun t _=>?_;have:=fZ t;nlinarith[kS t]
  _=36*∫t in(-H)..(-į),f t:=by rw[ð,←à (by linarith)]
  _=36*∫t in į..H,f t:=by congr 1;rw[←dF f];refine ef fun t _=>lN t
 linarith
def Ó(M:ý ℕ)(a:ℕ→ℂ)(x u:ℝ):ℂ:=(1/(x*u):ℂ)*∑m∈M,a m*(if x≤(m:ℝ)∧(m:ℝ)≤x*(1+u)then 1 else 0)
def ļ(M:ý ℕ)(a:ℕ→ℂ)(x u:ℝ):ℂ:=(1/(x*u):ℂ)*∑m∈M,a m*(if x<(m:ℝ)∧(m:ℝ)≤x*(1+u)then 1 else 0)
lemma gY(M:ý ℕ)(a:ℕ→ℂ):ó (ú (Ó M a)):=by have h1:ó fun p:ℝ×ℝ=>(1/(p.1*p.2):ℂ):=Ê.div ((ñ.comp ń).mul (ñ.comp ϸ));have h2:ó fun p:ℝ×ℝ=>∑m∈M,a m*(if p.1≤(m:ℝ)∧(m:ℝ)≤p.1*(1+p.2)then(1:ℂ)else 0):=Į M fun m _=>Ê.mul (ς ((ŋ ń Ê).inter (ŋ Ê (ń.mul (Ê.add ϸ)))) Ê Ê);exact h1.mul h2
lemma k8(M:ý ℕ)(a:ℕ→ℂ):ó (ú (ļ M a)):=by have h1:ó fun p:ℝ×ℝ=>(1/(p.1*p.2):ℂ):=Ê.div ((ñ.comp ń).mul (ñ.comp ϸ));have h2:ó fun p:ℝ×ℝ=>∑m∈M,a m*(if p.1<(m:ℝ)∧(m:ℝ)≤p.1*(1+p.2)then(1:ℂ)else 0):=Į M fun m _=>Ê.mul (ς ((eU ń Ê).inter (ŋ Ê (ń.mul (Ê.add ϸ)))) Ê Ê);exact h1.mul h2
lemma nh(M:ý ℕ)(a:ℕ→ℂ)(u:ℝ):(fun x=>ļ M a x u)=ᵐ[Ë](fun x=>Ó M a x u):=by have u1:Ë (⋃m∈M,({(m:ℝ)}:iq ℝ))=0:=measure_biUnion_null_iff M.countable_toSet|>.2 fun m _=>Real.volume_singleton;filter_upwards[wU.2 u1]with x hx;unfold ļ Ó;congr 1;refine Ç rfl fun m hm=>?_;have kv:x≠(m:ℝ):=fun h=>hx (Set.mem_biUnion hm (by simp[h]));have:(x<(m:ℝ))↔(x≤(m:ℝ)):=⟨le_of_lt,fun h=>ma h kv⟩;simp only[this]
lemma eB(M:ý ℕ)(a:ℕ→ℂ)(x u:ℝ)(hu:0<u):Ó M a x u=(1/(x*(Á (À (1+u))-1)):ℂ)*ό M a (À (1+u)) x:=by unfold Ó ό;rw[ĥ (by linarith)];congr 1;push_cast;ring
lemma Ś(M:ý ℕ)(a:ℕ→ℂ)(x u:ℝ)(hx:0<x)(hu:0<u):‖Ó M a x u‖≤(∑m∈M,‖a m‖)/(x*u):=by unfold Ó;rw[í,aH,bp,í,Û,Û,Ï hx.le,Ï hu.le,b0];gcongr;refine(Ĭ _ _).trans (Í fun m _=>?_);split_ifs<;>simp
lemma b_(M:ý ℕ)(a:ℕ→ℂ)(x u:ℝ)(hx:0<x)(hu:0<u):‖ļ M a x u‖≤(∑m∈M,‖a m‖)/(x*u):=by unfold ļ;rw[í,aH,bp,í,Û,Û,Ï hx.le,Ï hu.le,b0];gcongr;refine(Ĭ _ _).trans (Í fun m _=>?_);split_ifs<;>simp
lemma ϡ(M:ý ℕ)(a:ℕ→ℂ)(u:ℝ):ó (fun x:ℝ=>Ó M a x u):=by unfold Ó;have h1:ó fun x:ℝ=>(1/((x:ℂ)*(u:ℂ))):=Ê.div ((ñ.comp þ).mul Ê);have h2:ó fun x:ℝ=>∑m∈M,a m*(if x≤(m:ℝ)∧(m:ℝ)≤x*(1+u)then(1:ℂ)else 0):=Į M fun m _=>Ê.mul (ς ((ŋ þ Ê).inter (ŋ Ê (þ.mul_const (1+u)))) Ê Ê);exact h1.mul h2
lemma cZ(M:ý ℕ)(a:ℕ→ℂ)(x:ℝ):ó (fun u:ℝ=>Ó M a x u):=by unfold Ó;have h1:ó fun u:ℝ=>(1/((x:ℂ)*(u:ℂ))):=Ê.div (Ê.mul (ñ.comp þ));have h2:ó fun u:ℝ=>∑m∈M,a m*(if x≤(m:ℝ)∧(m:ℝ)≤x*(1+u)then(1:ℂ)else 0):=Į M fun m _=>Ê.mul (ς ((ŋ (Ê:ó fun _:ℝ=>x) Ê).inter (ŋ Ê ((Ê:ó fun _:ℝ=>x).mul (Ê.add þ)))) Ê Ê);exact h1.mul h2
lemma cY(M:ý ℕ)(a:ℕ→ℂ)(x:ℝ):ó (fun u:ℝ=>ļ M a x u):=by unfold ļ;have h1:ó fun u:ℝ=>(1/((x:ℂ)*(u:ℂ))):=Ê.div (Ê.mul (ñ.comp þ));have h2:ó fun u:ℝ=>∑m∈M,a m*(if x<(m:ℝ)∧(m:ℝ)≤x*(1+u)then(1:ℂ)else 0):=Į M fun m _=>Ê.mul (ς ((eU (Ê:ó fun _:ℝ=>x) Ê).inter (ŋ Ê ((Ê:ó fun _:ℝ=>x).mul (Ê.add þ)))) Ê Ê);exact h1.mul h2
lemma gi(M:ý ℕ)(a:ℕ→ℂ)(h:ℝ):ó (ú fun x v=>ļ M a (x+h) v):=by have h1:ó fun p:ℝ×ℝ=>(1/(((p.1+h:ℝ):ℂ)*(p.2:ℂ))):=Ê.div ((ñ.comp (ń.add_const h)).mul (ñ.comp ϸ));have h2:ó fun p:ℝ×ℝ=>∑m∈M,a m*(if p.1+h<(m:ℝ)∧(m:ℝ)≤(p.1+h)*(1+p.2)then(1:ℂ)else 0):=Į M fun m _=>Ê.mul (ς ((eU (ń.add_const h) Ê).inter (ŋ Ê ((ń.add_const h).mul (Ê.add ϸ)))) Ê Ê);exact h1.mul h2
lemma g6(M:ý ℕ)(a:ℕ→ℂ)(ha:∀m,‖a m‖≤1)(X x h ß:ℝ)(hX:10≤X)(nL:X≤x)(mP:x≤2*X)(du:0≤h)(lf:h≤X/2)(a8:0<ß)(lv:ß≤1)(Ga:1≤X*ß):‖Ó M a (x+h) ß-Ó M a x ß‖≤10*(h/(X*ß)+1/(X*ß)):=by
 have dX:0<x:=by linarith
 have iC:0<x+h:=by linarith
 set S1:=∑m∈M,a m*(if x+h≤(m:ℝ)∧(m:ℝ)≤(x+h)*(1+ß)then 1 else 0);set S2:=∑m∈M,a m*(if x≤(m:ℝ)∧(m:ℝ)≤x*(1+ß)then 1 else 0);have zb:‖S2‖≤x*ß+1:=by
  calc‖S2‖≤∑m∈M,‖a m*(if x≤(m:ℝ)∧(m:ℝ)≤x*(1+ß)then 1 else 0)‖:=Ĭ _ _
  _≤∑m∈M,(if x≤(m:ℝ)∧(m:ℝ)≤x*(1+ß)then(1:ℝ)else 0):=by
   refine Í fun m _=>?_;split_ifs;·rw[ł];exact ha m
   ·simp
  _=((M.filter (fun m:ℕ=>x≤(m:ℝ)∧(m:ℝ)≤x*(1+ß))).card:ℝ):=by rw[bJ]
  _≤((Â ⌈x⌉₊ ⌊x*(1+ß)⌋₊).card:ℝ):=by exact_mod_cast ŀ fun m hm=>by rw[Å]at hm;exact Ä.2 ⟨Ŷ.2 hm.2.1,(Γ (by positivity)).2 hm.2.2⟩
  _≤x*(1+ß)-x+1:=ŏ x (x*(1+ß)) dX.le (by nlinarith)
  _=x*ß+1:=by ring
 have vP:‖S1-S2‖≤3*h+2:=by
  have ar:S1-S2=∑m∈M,a m*((if x+h≤(m:ℝ)∧(m:ℝ)≤(x+h)*(1+ß)then(1:ℂ)else 0)-(if x≤(m:ℝ)∧(m:ℝ)≤x*(1+ß)then 1 else 0)):=by simp only[S1,S2,←ĝ,←li]
  rw[ar];have js:∀m∈M,‖a m*((if x+h≤(m:ℝ)∧(m:ℝ)≤(x+h)*(1+ß)then(1:ℂ)else 0)-(if x≤(m:ℝ)∧(m:ℝ)≤x*(1+ß)then 1 else 0))‖≤(if x≤(m:ℝ)∧(m:ℝ)≤x+h then(1:ℝ)else 0)+(if x*(1+ß)≤(m:ℝ)∧(m:ℝ)≤(x+h)*(1+ß)then 1 else 0):=by
   intro m _;have pw:=ha m;by_cases h1:x+h≤(m:ℝ)∧(m:ℝ)≤(x+h)*(1+ß)<;>by_cases h2:x≤(m:ℝ)∧(m:ℝ)≤x*(1+ß);·rw[aF h1,aF h2,qP,aa,norm_zero];positivity
   ·rw[aF h1,Α h2,qO,ł];have h3:x*(1+ß)≤(m:ℝ)∧(m:ℝ)≤(x+h)*(1+ß):=⟨by by_contra hc;push_neg at hc;exact h2 ⟨by linarith[h1.1],hc.le⟩,h1.2⟩;rw[aF h3];linarith[show(0:ℝ)≤ if x≤(m:ℝ)∧(m:ℝ)≤x+h then 1 else 0 by positivity]
   ·rw[Α h1,aF h2,zZ,mul_neg_one,norm_neg];have h3:x≤(m:ℝ)∧(m:ℝ)≤x+h:=⟨h2.1,by by_contra hc;push_neg at hc;exact h1 ⟨hc.le,by nlinarith[h2.2]⟩⟩;rw[aF h3];linarith[show(0:ℝ)≤ if x*(1+ß)≤(m:ℝ)∧(m:ℝ)≤(x+h)*(1+ß)then 1 else 0 by positivity]
   ·rw[Α h1,Α h2,qP,aa,norm_zero];positivity
  have ta:∑m∈M,(if x≤(m:ℝ)∧(m:ℝ)≤x+h then(1:ℝ)else 0)≤h+1:=by
   rw[bJ];calc((M.filter (fun m:ℕ=>x≤(m:ℝ)∧(m:ℝ)≤x+h)).card:ℝ)≤((Â ⌈x⌉₊ ⌊x+h⌋₊).card:ℝ):=by exact_mod_cast ŀ fun m hm=>by rw[Å]at hm;exact Ä.2 ⟨Ŷ.2 hm.2.1,(Γ (by linarith)).2 hm.2.2⟩
   _≤(x+h)-x+1:=ŏ x (x+h) dX.le (by linarith)
   _=h+1:=by ring
  have s':∑m∈M,(if x*(1+ß)≤(m:ℝ)∧(m:ℝ)≤(x+h)*(1+ß)then(1:ℝ)else 0)≤2*h+1:=by
   rw[bJ];calc((M.filter (fun m:ℕ=>x*(1+ß)≤(m:ℝ)∧(m:ℝ)≤(x+h)*(1+ß))).card:ℝ)≤((Â ⌈x*(1+ß)⌉₊ ⌊(x+h)*(1+ß)⌋₊).card:ℝ):=by exact_mod_cast ŀ fun m hm=>by rw[Å]at hm;exact Ä.2 ⟨Ŷ.2 hm.2.1,(Γ (by positivity)).2 hm.2.2⟩
   _≤(x+h)*(1+ß)-x*(1+ß)+1:=ŏ _ _ (by positivity) (by nlinarith)
   _=h*(1+ß)+1:=by ring
   _≤2*h+1:=by nlinarith
  calc‖∑m∈M,a m*((if x+h≤(m:ℝ)∧(m:ℝ)≤(x+h)*(1+ß)then(1:ℂ)else 0)-(if x≤(m:ℝ)∧(m:ℝ)≤x*(1+ß)then 1 else 0))‖≤∑m∈M,‖a m*((if x+h≤(m:ℝ)∧(m:ℝ)≤(x+h)*(1+ß)then(1:ℂ)else 0)-(if x≤(m:ℝ)∧(m:ℝ)≤x*(1+ß)then 1 else 0))‖:=Ĭ _ _
  _≤∑m∈M,((if x≤(m:ℝ)∧(m:ℝ)≤x+h then(1:ℝ)else 0)+(if x*(1+ß)≤(m:ℝ)∧(m:ℝ)≤(x+h)*(1+ß)then 1 else 0)):=Í js
  _=(∑m∈M,(if x≤(m:ℝ)∧(m:ℝ)≤x+h then(1:ℝ)else 0))+∑m∈M,(if x*(1+ß)≤(m:ℝ)∧(m:ℝ)≤(x+h)*(1+ß)then(1:ℝ)else 0):=ħ
  _≤(h+1)+(2*h+1):=Ĳ ta s'
  _=3*h+2:=by ring
 have Ν:Ó M a (x+h) ß-Ó M a x ß=(1/((x+h)*ß):ℂ)*(S1-S2)+((1/((x+h)*ß):ℂ)-(1/(x*ß):ℂ))*S2:=by unfold Ó;simp only[S1,S2];push_cast;ring
 rw[Ν];have rI:(1/((x+h)*ß):ℂ)-(1/(x*ß):ℂ)=(((-h)/((x+h)*x*ß):ℝ):ℂ):=by
  have h1:((x+h):ℂ)≠0:=by exact_mod_cast iC.ne'
  have h2:(x:ℂ)≠0:=by exact_mod_cast dX.ne'
  have h3:(ß:ℂ)≠0:=by exact_mod_cast a8.ne'
  push_cast;field_simp;ring
 have sA:‖(1/((x+h)*ß):ℂ)*(S1-S2)‖≤(3*h+2)/(X*ß):=by
  rw[í,aH,bp,í,show((x:ℂ)+(h:ℂ))=((x+h:ℝ):ℂ)by push_cast;rfl,Û,Û,Ï iC.le,Ï a8.le,b0];calc‖S1-S2‖/((x+h)*ß)≤(3*h+2)/((x+h)*ß):=by gcongr
  _≤(3*h+2)/(X*ß):=Ü (by linarith) (by positivity) (by nlinarith)
 have sz:‖((1/((x+h)*ß):ℂ)-(1/(x*ß):ℂ))*S2‖≤2*(h/(X*ß)):=by
  rw[rI,í,Û,ģ,jH,ek,é du,ĸ (by positivity:0<(x+h)*x*ß)];have E2:x*ß+1≤2*(x*ß):=by nlinarith
  calc h/((x+h)*x*ß)*‖S2‖≤h/((x+h)*x*ß)*(2*(x*ß)):=by gcongr;linarith
  _=2*(h/(x+h)):=by field_simp
  _≤2*(h/(X*ß)):=by
   have:X*ß≤x+h:=by nlinarith[lv,nL,du]
   gcongr
 calc‖(1/((x+h)*ß):ℂ)*(S1-S2)+((1/((x+h)*ß):ℂ)-(1/(x*ß):ℂ))*S2‖≤‖(1/((x+h)*ß):ℂ)*(S1-S2)‖+‖((1/((x+h)*ß):ℂ)-(1/(x*ß):ℂ))*S2‖:=al _ _
 _≤(3*h+2)/(X*ß)+2*(h/(X*ß)):=Ĳ sA sz
 _≤10*(h/(X*ß)+1/(X*ß)):=by
  have h3:(3*h+2)/(X*ß)=3*(h/(X*ß))+2*(1/(X*ß)):=by ring
  linarith[bz du (EJ (by linarith:(0:ℝ)<X) a8).le,bz aU (EJ (by linarith:(0:ℝ)<X) a8).le]
lemma fA(M:ý ℕ)(hM:∀m∈M,0< m)(a:ℕ→ℂ)(u ß ϑ Ŧ:ℝ)(hu:0<u)(e_:0<ß)(jV:0<ϑ)(hY:ϑ≤Ŧ):∫y in ϑ..Ŧ,‖Ó M a y u-Ó M a y ß‖^2≤Ŧ*((1/(2*Ð))*∫t,‖∑m∈M,(a m/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2*‖((Á (À (1+u))-1)⁻¹:ℂ)*Î (À (1+u)) t+(-((Á (À (1+ß))-1)⁻¹):ℂ)*Î (À (1+ß)) t‖^2):=by
 set δ:=À (1+u);set Ĕ:=À (1+ß);have dp:0<δ:=Ė (by linarith);have fq:0<Ĕ:=Ė (by linarith);set Ϸ:ℝ:=(Á δ-1)⁻¹;set aE:ℝ:=-((Á Ĕ-1)⁻¹);set b:ℕ→ℂ:=fun m=>a m/(m:ℂ);set F:ℝ→ℂ:=fun v=>(Ϸ:ℂ)*(∑m∈M,b m*(Ć δ (À m-v):ℂ))+(aE:ℂ)*(∑m∈M,b m*(Ć Ĕ (À m-v):ℂ));have w2:=fa δ Ĕ dp fq Ϸ aE M (fun m=>À m) b;have fb:∀t:ℝ,‖((Á δ-1)⁻¹:ℂ)*Î δ t+(-((Á Ĕ-1)⁻¹):ℂ)*Î Ĕ t‖^2=‖(Ϸ:ℂ)*Î δ t+(aE:ℂ)*Î Ĕ t‖^2:=by intro t;simp only[Ϸ,aE];push_cast;rfl
 simp_rw[fb];change∫y in ϑ..Ŧ,‖Ó M a y u-Ó M a y ß‖^2≤Ŧ*((1/(2*Ð))*∫t,‖∑m∈M,b m*Ã (↑(-(t*À m))*I)‖^2*‖(Ϸ:ℂ)*Î δ t+(aE:ℂ)*Î Ĕ t‖^2);rw[←w2];have iR:ó F:=by have m1:ó fun v=>∑m∈M,b m*(Ć δ (À m-v):ℂ):=Į M fun m _=>Ê.mul (ñ.comp ((ſ δ).comp (Ê.sub þ)));have m2:ó fun v=>∑m∈M,b m*(Ć Ĕ (À m-v):ℂ):=Į M fun m _=>Ê.mul (ñ.comp ((ſ Ĕ).comp (Ê.sub þ)));exact(Ê.mul m1).add (Ê.mul m2)
 have iS:ô fun v=>‖F v‖^2:=by
  have v0:∀d:ℝ,0<d→ô fun v=>‖∑m∈M,b m*(Ć d (À m-v):ℂ)‖^2:=by intro d hd;set B0:=∑m∈M,‖b m‖*Á d;have o2:ô fun v=>∑m∈M,‖b m‖*Ć d (À m-v):=ŗ _ fun m _=>(cc d _).const_mul _;have hm:ó fun v=>∑m∈M,b m*(Ć d (À m-v):ℂ):=Į M fun m _=>Ê.mul (ñ.comp ((ſ d).comp (Ê.sub þ)));refine(o2.const_mul B0).mono' (hm.norm.pow_const 2).aestronglyMeasurable (È fun v=>?_);rw[Ï (Ú _)];have h1:‖∑m∈M,b m*(Ć d (À m-v):ℂ)‖≤∑m∈M,‖b m‖*Ć d (À m-v):=(Ĭ _ _).trans (dR (Ç rfl fun m _=>by rw[í,Û,Ï (š _ _)]));have h2:∑m∈M,‖b m‖*Ć d (À m-v)≤B0:=Í fun m _=>É (di _ _) (Þ _);nlinarith[Þ (∑m∈M,b m*(Ć d (À m-v):ℂ))]
  refine(((v0 δ dp).const_mul (2*Ϸ^2)).add ((v0 Ĕ fq).const_mul (2*aE^2))).mono' (iR.norm.pow_const 2).aestronglyMeasurable (È fun v=>?_);rw[Ï (Ú _)];set bj:=(Ϸ:ℂ)*(∑m∈M,b m*(Ć δ (À m-v):ℂ));set bi:=(aE:ℂ)*(∑m∈M,b m*(Ć Ĕ (À m-v):ℂ));have nP:‖bj+bi‖^2≤2*‖bj‖^2+2*‖bi‖^2:=by have fO:=Ö (Þ _) (al bj bi) 2;nlinarith[Ú (‖bj‖-‖bi‖)]
  have mZ:‖bj‖^2=Ϸ^2*‖∑m∈M,b m*(Ć δ (À m-v):ℂ)‖^2:=by simp[bj,g0,Ϫ]
  have oa:‖bi‖^2=aE^2*‖∑m∈M,b m*(Ć Ĕ (À m-v):ℂ)‖^2:=by simp[bi,g0,Ϫ]
  dsimp only[Pi.add_apply,F];linarith
 have iE:∫y in ϑ..Ŧ,‖Ó M a y u-Ó M a y ß‖^2=∫y in kr ϑ,(wM Ŧ).indicator (fun y=>‖Ó M a y u-Ó M a y ß‖^2) y:=by rw[à hY,pF ej,Bw]
 rw[iE,←ĥ jV,←pH];have js:∀x:ℝ,Á x•(wM Ŧ).indicator (fun y=>‖Ó M a y u-Ó M a y ß‖^2) (Á x)≤Ŧ*‖F x‖^2:=by
  intro x;rw[Ĺ,ŵ];split_ifs with h
  ·have yB:0<Á x:=ã x;have ty:Ó M a (Á x) u-Ó M a (Á x) ß=F x:=by
    rw[eB M a _ u hu,eB M a _ ß e_,cW M hM a δ _ yB,cW M hM a Ĕ _ yB,İ];have Fs:((Á x:ℝ):ℂ)≠0:=by exact_mod_cast yB.ne'
    simp only[F,Ϸ,aE,b];push_cast;field_simp;ring
   rw[ty];exact æ h (Ú _)
  ·rw[aa];exact Ĉ (by linarith) (Ú _)
 calc∫x in kr (À ϑ),Á x•(wM Ŧ).indicator (fun y=>‖Ó M a y u-Ó M a y ß‖^2) (Á x)≤∫x in kr (À ϑ),Ŧ*‖F x‖^2:=by refine eY (È fun x=>?_) (iS.const_mul _).integrableOn (È js);simp only[wN,Ĺ];exact Ĉ (ã x).le (Ρ (fun _ _=>by positivity) _)
 _≤∫x,Ŧ*‖F x‖^2:=bI (iS.const_mul _) (È fun x=>Ĉ (by linarith) (Ú _))
 _=Ŧ*∫x,‖F x‖^2:=ð _ _
lemma ϕ(g:ℝ→ℂ)(xe:ó g)(K r6 r5:ℝ)(ht:r6≤r5)(hB:∀t∈Icc r6 r5,‖g t‖≤K):ç (fun t=>‖g t‖^2) Ë r6 r5:=by rw[å ht];refine(Ŀ (C:=K^2) (hs:=Ĥ.ne)).mono' (xe.norm.pow_const 2).aestronglyMeasurable ?_;refine(Ā ĉ).2 (È fun t uF=>?_);rw[Ï (Ú _)];exact Ö (Þ _) (hB t ⟨uF.1.le,uF.2⟩) 2
lemma fU(bj bi j0:ℂ):‖bj-bi-j0‖^2≤3*‖bj‖^2+3*‖bi‖^2+3*‖j0‖^2:=by have h1:‖bj-bi-j0‖≤‖bj‖+‖bi‖+‖j0‖:=(ň (bj-bi) j0).trans (Ĳ (ň bj bi) Ο);have h2:‖bj-bi-j0‖^2≤(‖bj‖+‖bi‖+‖j0‖)^2:=Ö (Þ _) h1 2;nlinarith[Ú (‖bj‖-‖bi‖),Ú (‖bi‖-‖j0‖),Ú (‖j0‖-‖bj‖)]
lemma fS(M:ý ℕ)(a:ℕ→ℂ)(X h x ß:ℝ)(hX:10≤X)(hh:1≤h)(lf:h≤X/2)(nL:X≤x)(mP:x≤2*X)(e_:0<ß)(lu:Â ⌈x⌉₊ ⌊x+h⌋₊⊆M):‖(1/h:ℂ)*(∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,a m)-Ó M a x ß‖^2≤54*(X/h)*(∫u in(h/(3*X))..(3*h/X),‖Ó M a x u-Ó M a x ß‖^2)+36*(X/h)*(∫v in(h/(3*X))..(3*h/X),‖ļ M a (x+h) v-Ó M a (x+h) ß‖^2)+12*‖Ó M a (x+h) ß-Ó M a x ß‖^2:=by
 have dX:0<x:=by linarith
 have du:0<h:=by linarith
 have iC:0<x+h:=by linarith
 set Ň:=h/(3*X)with iP;set ş:=3*h/X with mC;have cn:0<Ň:=by positivity
 have ba:Ň≤ş:=by rw[iP,mC,ä (by positivity) (by linarith)];nlinarith
 set S:=∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,a m with oV;have za:S=∑m∈M,a m*(if x≤(m:ℝ)∧(m:ℝ)≤x+h then 1 else 0):=by
  have sZ:Â ⌈x⌉₊ ⌊x+h⌋₊=M.filter (fun m:ℕ=>x≤(m:ℝ)∧(m:ℝ)≤x+h):=by
   ext m;simp only[Å,Ä];constructor;·intro hm;exact⟨lu (Ä.2 hm),Ŷ.1 hm.1,(Γ (by linarith)).1 hm.2⟩
   ·rintro⟨_,h1,h2⟩;exact⟨Ŷ.2 h1,(Γ (by linarith)).2 h2⟩
  rw[oV,sZ,Č];refine Ç rfl fun m _=>by split_ifs<;>simp
 have iL:∀θ:ℝ,2≤θ→θ≤3→(1/h:ℂ)*S-Ó M a x ß=(θ:ℂ)*(Ó M a x (θ*h/x)-Ó M a x ß)-((θ-1:ℝ):ℂ)*(ļ M a (x+h) ((θ-1)*h/(x+h))-Ó M a (x+h) ß)-((θ-1:ℝ):ℂ)*(Ó M a (x+h) ß-Ó M a x ß):=by
  intro θ pV BK;have BL:(θ:ℂ)≠0:=by exact_mod_cast(by linarith:θ≠0)
  have z6:((θ-1:ℝ):ℂ)≠0:=by exact_mod_cast(by linarith:θ-1≠0)
  have Fp:(h:ℂ)≠0:=by exact_mod_cast du.ne'
  have E3:(x:ℂ)≠0:=by exact_mod_cast dX.ne'
  have BU:((x+h:ℝ):ℂ)≠0:=by exact_mod_cast iC.ne'
  have hS:(1/h:ℂ)*S=(θ:ℂ)*Ó M a x (θ*h/x)-((θ-1:ℝ):ℂ)*ļ M a (x+h) ((θ-1)*h/(x+h)):=by
   unfold Ó ļ;have c1:(θ:ℂ)*(1/((x:ℂ)*((θ*h/x:ℝ):ℂ)))=(1/h:ℂ):=by push_cast;field_simp
   have c2:((θ-1:ℝ):ℂ)*(1/(((x+h:ℝ):ℂ)*(((θ-1)*h/(x+h):ℝ):ℂ)))=(1/h:ℂ):=by
    have h1:(θ:ℂ)-1≠0:=by exact_mod_cast(by linarith:θ-1≠0)
    have h2:(x:ℂ)+(h:ℂ)≠0:=by exact_mod_cast iC.ne'
    push_cast;field_simp
   rw[←bG,c1,←bG,c2,←li,za];congr 1;rw[←ĝ];refine Ç rfl fun m _=>?_;have e1:x*(1+θ*h/x)=x+θ*h:=by field_simp
   have e2:(x+h)*(1+(θ-1)*h/(x+h))=x+θ*h:=by have:x+h≠0:=iC.ne';field_simp;ring
   rw[e1,e2,←li];congr 1;rcases cM (m:ℝ) (x+h)with h2|h2
   ·have h3:(m:ℝ)≤x+θ*h:=by nlinarith
    have h4:¬(x+h<(m:ℝ)):=not_lt.2 h2;by_cases h1:x≤(m:ℝ);·simp[h1,h2,h3,h4]
    ·simp[h1,h4]
   ·have h1:x≤(m:ℝ):=by linarith
    have nx:¬(m:ℝ)≤x+h:=not_le.2 h2;by_cases h3:(m:ℝ)≤x+θ*h;·simp[h1,nx,h2,h3]
    ·simp[nx,h3]
  rw[hS];push_cast;ring
 have js:∀θ∈Icc (2:ℝ) 3,‖(1/h:ℂ)*S-Ó M a x ß‖^2≤27*‖Ó M a x (θ*h/x)-Ó M a x ß‖^2+12*‖ļ M a (x+h) ((θ-1)*h/(x+h))-Ó M a (x+h) ß‖^2+12*‖Ó M a (x+h) ß-Ó M a x ß‖^2:=by
  intro θ lt;rw[iL θ lt.1 lt.2];have h3:=fU ((θ:ℂ)*(Ó M a x (θ*h/x)-Ó M a x ß)) (((θ-1:ℝ):ℂ)*(ļ M a (x+h) ((θ-1)*h/(x+h))-Ó M a (x+h) ß)) (((θ-1:ℝ):ℂ)*(Ó M a (x+h) ß-Ó M a x ß));have z5:‖(θ:ℂ)‖^2≤9:=by rw[Û,Ï (by linarith[lt.1])];nlinarith[lt.1,lt.2]
  have xF:‖((θ-1:ℝ):ℂ)‖^2≤4:=by rw[Û,Ï (by linarith[lt.1])];nlinarith[lt.1,lt.2]
  simp only[í,g0]at h3;nlinarith[Ú ‖Ó M a x (θ*h/x)-Ó M a x ß‖,Ú ‖ļ M a (x+h) ((θ-1)*h/(x+h))-Ó M a (x+h) ß‖,Ú ‖Ó M a (x+h) ß-Ó M a x ß‖]
 set N:=∑m∈M,‖a m‖;set K:=N/(X*Ň)+N/(X*ß);have jS:ç (fun θ=>‖Ó M a x (θ*h/x)-Ó M a x ß‖^2) Ë 2 3:=by
  refine ϕ _ (((cZ M a x).comp ((þ.mul_const h).div_const x)).sub Ê) K 2 3 (by norm_num) fun θ lt=>?_;have hu:Ň≤θ*h/x:=by
   rw[iP,ä (by positivity) dX];have pV:h≤θ*h:=by nlinarith[lt.1,du]
   have oN:x≤3*X:=by linarith
   exact ŷ pV oN dX.le (by linarith)
  have h1:=Ś M a x (θ*h/x) dX (ă cn hu);have h2:=Ś M a x ß dX e_;have ip:0≤N:=ï fun m _=>Þ _;calc‖Ó M a x (θ*h/x)-Ó M a x ß‖≤‖Ó M a x (θ*h/x)‖+‖Ó M a x ß‖:=ň _ _
  _≤N/(x*(θ*h/x))+N/(x*ß):=Ĳ h1 h2
  _≤N/(X*Ň)+N/(X*ß):=Ĳ (Ü ip (by positivity) (by nlinarith)) (Ü ip (by positivity) (by nlinarith))
 have jR:ç (fun θ=>‖ļ M a (x+h) ((θ-1)*h/(x+h))-Ó M a (x+h) ß‖^2) Ë 2 3:=by
  refine ϕ _ (((cY M a (x+h)).comp (((þ.sub_const 1).mul_const h).div_const (x+h))).sub Ê) K 2 3 (by norm_num) fun θ lt=>?_;have hv:Ň≤(θ-1)*h/(x+h):=by
   rw[iP,ä (by positivity) iC];have pV:h≤(θ-1)*h:=by nlinarith[lt.1,du]
   have oN:x+h≤3*X:=by linarith
   exact ŷ pV oN iC.le (by linarith)
  have h1:=b_ M a (x+h) ((θ-1)*h/(x+h)) iC (ă cn hv);have h2:=Ś M a (x+h) ß iC e_;have ip:0≤N:=ï fun m _=>Þ _;calc‖ļ M a (x+h) ((θ-1)*h/(x+h))-Ó M a (x+h) ß‖≤‖ļ M a (x+h) ((θ-1)*h/(x+h))‖+‖Ó M a (x+h) ß‖:=ň _ _
  _≤N/((x+h)*((θ-1)*h/(x+h)))+N/((x+h)*ß):=Ĳ h1 h2
  _≤N/(X*Ň)+N/(X*ß):=Ĳ (Ü ip (by positivity) (by nlinarith)) (Ü ip (by positivity) (by nlinarith))
 have kc:‖(1/h:ℂ)*S-Ó M a x ß‖^2=∫_ in(2:ℝ)..3,‖(1/h:ℂ)*S-Ó M a x ß‖^2:=by rw[Ħ,Ĺ];norm_num
 have ex:∫_ in(2:ℝ)..3,‖(1/h:ℂ)*S-Ó M a x ß‖^2≤∫θ in(2:ℝ)..3,(27*‖Ó M a x (θ*h/x)-Ó M a x ß‖^2+12*‖ļ M a (x+h) ((θ-1)*h/(x+h))-Ó M a (x+h) ß‖^2+12*‖Ó M a (x+h) ß-Ó M a x ß‖^2):=ċ (by norm_num) ĭ (((jS.const_mul 27).add (jR.const_mul 12)).add ĭ) js;rw[Ģ ((jS.const_mul 27).add (jR.const_mul 12)) ĭ,Ģ (jS.const_mul 27) (jR.const_mul 12),ê,ê,Ħ,Ħ,Ĺ,Ĺ]at ex;have nV:∫θ in(2:ℝ)..3,‖Ó M a x (θ*h/x)-Ó M a x ß‖^2≤(2*X/h)*∫u in Ň..ş,‖Ó M a x u-Ó M a x ß‖^2:=by
  have e1:(fun θ:ℝ=>‖Ó M a x (θ*h/x)-Ó M a x ß‖^2)=fun θ=>‖Ó M a x (θ*(h/x))-Ó M a x ß‖^2:=by funext θ;rw[ni]
  rw[e1,cB (fun u=>‖Ó M a x u-Ó M a x ß‖^2) (by positivity:h/x≠0),Ĺ];have hi:ç (fun u=>‖Ó M a x u-Ó M a x ß‖^2) Ë Ň ş:=by
   refine ϕ _ ((cZ M a x).sub Ê) K Ň ş ba fun u hu=>?_;have h1:=Ś M a x u dX (ă cn hu.1);have h2:=Ś M a x ß dX e_;have ip:0≤N:=ï fun m _=>Þ _;calc‖Ó M a x u-Ó M a x ß‖≤‖Ó M a x u‖+‖Ó M a x ß‖:=ň _ _
   _≤N/(x*u)+N/(x*ß):=Ĳ h1 h2
   _≤N/(X*Ň)+N/(X*ß):=Ĳ (Ü ip (by positivity) (by nlinarith[hu.1])) (Ü ip (by positivity) (by nlinarith))
  have eF:∫u in(2*(h/x))..(3*(h/x)),‖Ó M a x u-Ó M a x ß‖^2≤∫u in Ň..ş,‖Ó M a x u-Ó M a x ß‖^2:=by
   refine Ľ ?_ ?_ ?_ (È fun _=>Ú _) hi;·rw[iP,ū,ä (by positivity) dX];nlinarith
   ·rw[ū,ū,ä dX dX];nlinarith
   ·rw[mC,ū,ä dX (by linarith)];nlinarith
  have gB:0≤∫u in Ň..ş,‖Ó M a x u-Ó M a x ß‖^2:=â ba fun _ _=>Ú _;have eP:(h/x)⁻¹≤2*X/h:=by rw[inv_div];exact Ċ mP du.le
  calc(h/x)⁻¹*∫u in(2*(h/x))..(3*(h/x)),‖Ó M a x u-Ó M a x ß‖^2≤(h/x)⁻¹*∫u in Ň..ş,‖Ó M a x u-Ó M a x ß‖^2:=by gcongr
  _≤(2*X/h)*∫u in Ň..ş,‖Ó M a x u-Ó M a x ß‖^2:=by gcongr
 have uJ:∫θ in(2:ℝ)..3,‖ļ M a (x+h) ((θ-1)*h/(x+h))-Ó M a (x+h) ß‖^2≤(3*X/h)*∫v in Ň..ş,‖ļ M a (x+h) v-Ó M a (x+h) ß‖^2:=by
  have e2:(fun θ:ℝ=>‖ļ M a (x+h) ((θ-1)*h/(x+h))-Ó M a (x+h) ß‖^2)=fun θ=>‖ļ M a (x+h) ((θ-1)*(h/(x+h)))-Ó M a (x+h) ß‖^2:=by funext θ;rw[ni]
  rw[e2,cA (fun s=>‖ļ M a (x+h) (s*(h/(x+h)))-Ó M a (x+h) ß‖^2) 1,cB (fun v=>‖ļ M a (x+h) v-Ó M a (x+h) ß‖^2) (by positivity:h/(x+h)≠0),Ĺ];have hi:ç (fun v=>‖ļ M a (x+h) v-Ó M a (x+h) ß‖^2) Ë Ň ş:=by
   refine ϕ _ ((cY M a (x+h)).sub Ê) K Ň ş ba fun v hv=>?_;have h1:=b_ M a (x+h) v iC (ă cn hv.1);have h2:=Ś M a (x+h) ß iC e_;have ip:0≤N:=ï fun m _=>Þ _;calc‖ļ M a (x+h) v-Ó M a (x+h) ß‖≤‖ļ M a (x+h) v‖+‖Ó M a (x+h) ß‖:=ň _ _
   _≤N/((x+h)*v)+N/((x+h)*ß):=Ĳ h1 h2
   _≤N/(X*Ň)+N/(X*ß):=Ĳ (Ü ip (by positivity) (by nlinarith[hv.1])) (Ü ip (by positivity) (by nlinarith))
  have eF:∫v in((2-1)*(h/(x+h)))..((3-1)*(h/(x+h))),‖ļ M a (x+h) v-Ó M a (x+h) ß‖^2≤∫v in Ň..ş,‖ļ M a (x+h) v-Ó M a (x+h) ß‖^2:=by
   refine Ľ ?_ ?_ ?_ (È fun _=>Ú _) hi;·norm_num;rw[iP,ä (by positivity) iC];nlinarith
   ·norm_num;rw[ū,ä iC iC];nlinarith
   ·norm_num;rw[mC,ū,ä iC (by linarith)];nlinarith
  have gB:0≤∫v in Ň..ş,‖ļ M a (x+h) v-Ó M a (x+h) ß‖^2:=â ba fun _ _=>Ú _;have eP:(h/(x+h))⁻¹≤3*X/h:=by rw[inv_div];exact Ċ (by linarith) du.le
  calc(h/(x+h))⁻¹*∫v in((2-1)*(h/(x+h)))..((3-1)*(h/(x+h))),‖ļ M a (x+h) v-Ó M a (x+h) ß‖^2≤(h/(x+h))⁻¹*∫v in Ň..ş,‖ļ M a (x+h) v-Ó M a (x+h) ß‖^2:=by gcongr
  _≤(3*X/h)*∫v in Ň..ş,‖ļ M a (x+h) v-Ó M a (x+h) ß‖^2:=by gcongr
 have t_:27*∫θ in(2:ℝ)..3,‖Ó M a x (θ*h/x)-Ó M a x ß‖^2≤27*((2*X/h)*∫u in Ň..ş,‖Ó M a x u-Ó M a x ß‖^2):=by linarith[nV]
 have nx:12*∫θ in(2:ℝ)..3,‖ļ M a (x+h) ((θ-1)*h/(x+h))-Ó M a (x+h) ß‖^2≤12*((3*X/h)*∫v in Ň..ş,‖ļ M a (x+h) v-Ó M a (x+h) ß‖^2):=by linarith[uJ]
 have h0:‖(1/h:ℂ)*S-Ó M a x ß‖^2=(3-2)*‖(1/h:ℂ)*S-Ó M a x ß‖^2:=by ring
 rw[h0];calc(3-2)*‖(1/h:ℂ)*S-Ó M a x ß‖^2≤27*((2*X/h)*∫u in Ň..ş,‖Ó M a x u-Ó M a x ß‖^2)+12*((3*X/h)*∫v in Ň..ş,‖ļ M a (x+h) v-Ó M a (x+h) ß‖^2)+(3-2)*(12*‖Ó M a (x+h) ß-Ó M a x ß‖^2):=ex.trans (Ĳ (Ĳ t_ nx) Ο)
 _=_:=by ring
lemma b5(M:ý ℕ)(hM:∀m∈M,0< m)(a:ℕ→ℝ)(V:ℝ→ℝ→ℂ)(tj:ó (ú V))(y7:∀u,(fun x=>V x u)=ᵐ[Ë](fun x=>Ó M (fun m=>(a m:ℂ)) x u))(X ϑ Ŧ Ň ş ß į H B:ℝ)(hX:10≤X)(jV:X≤ϑ)(hY:ϑ≤Ŧ)(v6:Ŧ≤3*X)(iP:0<Ň)(hU:Ň≤ş)(mC:ş≤1)(e_:0<ß)(lv:ß≤1)(gD:ş≤2*ß)(gV:1≤į)(c8:į≤H)(l2:1≤3*Ň*H)(l1:1≤(ß/2)*H)(y6:∀x∈Ioc ϑ Ŧ,∀u∈Ioc Ň ş,‖V x u‖≤(∑m∈M,‖(a m:ℂ)‖)/(X*Ň))(dN:∫t in(-į)..į,‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2≤384*Ð)(hB:∀T:ℝ,H≤T→H/T*∫t in T..(2*T),‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2≤B):∫x in ϑ..Ŧ,(∫u in Ň..ş,‖V x u-Ó M (fun m=>(a m:ℂ)) x ß‖^2)≤(ş-Ň)*(3*X/(2*Ð))*(900*(į*À (1+ß))^2*(384*Ð)+72*(∫t in į..H,‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2)+4736*B):=by
 set aC:ℕ→ℂ:=fun m=>(a m:ℂ);set N:=∑m∈M,‖aC m‖;set K:=N/(X*Ň)+N/(X*ß);have ip:0≤N:=ï fun m _=>Þ _;have hG:ô (ú fun x u=>‖V x u-Ó M aC x ß‖^2) ((Ë.restrict (Ioc ϑ Ŧ)).prod (Ë.restrict (Ioc Ň ş))):=by
  have:ü (Ë.restrict (Ioc ϑ Ŧ)):=ğ.2 Ĥ.ne;have:ü (Ë.restrict (Ioc Ň ş)):=ğ.2 Ĥ.ne;have iH:ó (ú fun x u=>‖V x u-Ó M aC x ß‖^2):=((tj.sub ((ϡ M aC ß).comp ń)).norm).pow_const 2;refine(e6 (K^2)).mono' iH.aestronglyMeasurable ?_;have n6:∀ᵐp∂((Ë.restrict (Ioc ϑ Ŧ)).prod (Ë.restrict (Ioc Ň ş))),p.1∈Ioc ϑ Ŧ∧p.2∈Ioc Ň ş:=by rw[ei];exact(Ā (ĉ.prod ĉ)).2 (È fun p hp=>hp)
  filter_upwards[n6]with p hp;simp only[ú];rw[Ï (Ú _)];have dX:0<p.1:=by linarith[hp.1.1]
  have h1:=y6 p.1 hp.1 p.2 hp.2;have h2:=Ś M aC p.1 ß dX e_;have h3:‖V p.1 p.2-Ó M aC p.1 ß‖≤K:=by
   calc‖V p.1 p.2-Ó M aC p.1 ß‖≤‖V p.1 p.2‖+‖Ó M aC p.1 ß‖:=ň _ _
   _≤N/(X*Ň)+N/(p.1*ß):=Ĳ h1 h2
   _≤N/(X*Ň)+N/(X*ß):=Ĳ Ο (Ü ip (by positivity) (by nlinarith[hp.1.1]))
  exact Ö (Þ _) h3 2
 have nS:∫x in ϑ..Ŧ,(∫u in Ň..ş,‖V x u-Ó M aC x ß‖^2)=∫u in Ň..ş,(∫x in ϑ..Ŧ,‖V x u-Ó M aC x ß‖^2):=by simp_rw[à hY,à hU];exact pp hG
 rw[nS];set R:=(3*X/(2*Ð))*(900*(į*À (1+ß))^2*(384*Ð)+72*(∫t in į..H,‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2)+4736*B);have ft:∀u∈Icc Ň ş,∫x in ϑ..Ŧ,‖V x u-Ó M aC x ß‖^2≤R:=by
  intro u hu;have mQ:0<u:=ă iP hu.1;have Dl:∫x in ϑ..Ŧ,‖V x u-Ó M aC x ß‖^2=∫x in ϑ..Ŧ,‖Ó M aC x u-Ó M aC x ß‖^2:=by simp_rw[à hY];refine setIntegral_congr_ae ĉ ?_;filter_upwards[y7 u]with x hx _;rw[hx]
  rw[Dl];have Cy:=fA M hM aC u ß ϑ Ŧ mQ e_ (by linarith) hY;set δ:=À (1+u);set Ĕ:=À (1+ß);have jq:0<δ:=Ė (by linarith);have hO:δ≤1:=by have:=Ù (by linarith:(0:ℝ)<1+u);linarith[hu.2]
  have pX:0<Ĕ:=Ė (by linarith);have fY:Ĕ≤1:=by have:=Ù (by linarith:(0:ℝ)<1+ß);linarith
  have xH:u/2≤δ:=by
   have h1:1-1/(1+u)≤À (1+u):=by have:=ir (by linarith:(0:ℝ)<1+u);simpa[aH]using this
   have h2:u/2≤1-1/(1+u):=by rw[show 1-1/(1+u)=u/(1+u)by field_simp;ring];exact Ü mQ.le (by linarith) (by linarith[hu.2])
   linarith
  have tR:ß/2≤Ĕ:=by
   have h1:1-1/(1+ß)≤À (1+ß):=by have:=ir (by linarith:(0:ℝ)<1+ß);simpa[aH]using this
   have h2:ß/2≤1-1/(1+ß):=by rw[show 1-1/(1+ß)=ß/(1+ß)by field_simp;ring];exact Ü e_.le (by linarith) (by linarith)
   linarith
  have uw:δ≤u:=by have:=Ù (by linarith:(0:ℝ)<1+u);linarith
  have rb:δ≤4*Ĕ:=by linarith[hu.2]
  have wq:1≤6*δ*H:=by nlinarith[hu.1]
  have mF:1≤Ĕ*H:=by nlinarith
  have Ca:=dy M a į H B δ Ĕ gV c8 jq hO pX fY rb wq mF dN hB;have nW:0≤∫t,‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2*‖((Á δ-1)⁻¹:ℂ)*Î δ t+(-((Á Ĕ-1)⁻¹):ℂ)*Î Ĕ t‖^2:=lb fun t=>by positivity
  calc∫x in ϑ..Ŧ,‖Ó M aC x u-Ó M aC x ß‖^2≤Ŧ*((1/(2*Ð))*∫t,‖∑m∈M,(aC m/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2*‖((Á δ-1)⁻¹:ℂ)*Î δ t+(-((Á Ĕ-1)⁻¹):ℂ)*Î Ĕ t‖^2):=Cy
  _≤(3*X)*((1/(2*Ð))*(900*(į*Ĕ)^2*(384*Ð)+72*(∫t in į..H,‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2)+4736*B)):=by have h1:Ŧ*((1/(2*Ð))*∫t,‖∑m∈M,(aC m/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2*‖((Á δ-1)⁻¹:ℂ)*Î δ t+(-((Á Ĕ-1)⁻¹):ℂ)*Î Ĕ t‖^2)≤(3*X)*((1/(2*Ð))*∫t,‖∑m∈M,(aC m/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2*‖((Á δ-1)⁻¹:ℂ)*Î δ t+(-((Á Ĕ-1)⁻¹):ℂ)*Î Ĕ t‖^2):=æ v6 (Ĉ (by positivity) nW);exact h1.trans (É (É Ca (by positivity)) (by linarith))
  _=R:=by ring
 have wn:ç (fun u=>∫x in ϑ..Ŧ,‖V x u-Ó M aC x ß‖^2) Ë Ň ş:=by rw[å hU];refine hG.integral_prod_right.congr (È fun u=>?_);simp only[ú];rw[à hY]
 calc∫u in Ň..ş,∫x in ϑ..Ŧ,‖V x u-Ó M aC x ß‖^2≤∫_ in Ň..ş,R:=ċ hU wn ĭ ft
 _=(ş-Ň)*R:=by rw[Ħ,Ĺ]
 _=_:=by simp only[R];ring
set_option maxHeartbeats 800000 in lemma bq(X Μ h:ℝ)(a:ℕ→ℝ)(B:ℝ)(hX:Á 100000≤X)(kR:1≤Μ)(lL:Μ≤h)(f7:h≤X/À X^(1/5:ℝ))(ha:∀m,|a m|≤1)(hB:∀T:ℝ,X/Μ≤T→(X/Μ)/T*∫t in T..(2*T),‖∑m∈Â ⌈X⌉₊ ⌊4*X⌋₊,(a m:ℂ)*(m:ℂ)^(-(1+Ì*t))‖^2≤B):let M:=Â ⌈X⌉₊ ⌊4*X⌋₊;let ß:=À X^(-(2/15:ℝ));(1/X)*∫x in X..(2*X),‖(1/h:ℂ)*(∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,(a m:ℂ))-Ó M (fun m=>(a m:ℂ)) x ß‖^2≤1000000000*(1/À X^(2/15:ℝ)+(∫t in(À X^(1/15:ℝ))..(X/Μ),‖∑m∈M,(a m:ℂ)*(m:ℂ)^(-(1+Ì*t))‖^2)+B):=by
 intro M ß;set L:=À X with o0;have hL:(100000:ℝ)≤L:=by rw[o0];exact(bt (ă (ã _) hX)).2 hX
 have cQ:0<L:=by linarith
 have cm:0<X:=ă (ã _) hX;have oP:10≤X:=by
  have:(10:ℝ)≤Á 100000:=by have:=ì (100000:ℝ);linarith
  linarith
 have t6:(2:ℝ)≤L^(1/15:ℝ):=by
  have h1:(2:ℝ)^(15:ℕ)≤L:=by norm_num;linarith
  calc(2:ℝ)=((2:ℝ)^(15:ℕ))^(1/15:ℝ):=by rw[←Ų,←ai (by norm_num)];norm_num
  _≤L^(1/15:ℝ):=dE (by positivity) h1 (by positivity)
 have rS:(4:ℝ)≤L^(2/15:ℝ):=by
  have:L^(2/15:ℝ)=(L^(1/15:ℝ))^2:=by rw[←Ų,←ai cQ.le];norm_num
  rw[this];nlinarith
 have lY:(8:ℝ)≤L^(1/5:ℝ):=by
  have:L^(1/5:ℝ)=(L^(1/15:ℝ))^3:=by rw[←Ų,←ai cQ.le];norm_num
  rw[this];nlinarith[Ú (L^(1/15:ℝ))]
 have ch:ß=1/L^(2/15:ℝ):=by simp only[ß,o0];rw[gk cQ.le,aH]
 have a8:0<ß:=by rw[ch];positivity
 have lv:ß≤1/4:=by rw[ch,ä (by positivity) (by norm_num)];linarith
 have du:0<h:=by linarith
 have vw:h≤X/2:=by have:X/L^(1/5:ℝ)≤X/8:=Ü cm.le (by norm_num) lY;linarith
 set į:=L^(1/15:ℝ);set H:=X/Μ;have lV:1≤į:=by linarith
 have c8:į≤H:=by
  have h1:L^(1/5:ℝ)≤X/h:=by rw[Ă du];have t_:=(Ă (by positivity:(0:ℝ)<L^(1/5:ℝ))).1 f7;linarith
  have h2:X/h≤X/Μ:=Ü cm.le (by linarith) lL;have h3:į≤L^(1/5:ℝ):=ę (by linarith) (by norm_num);linarith
 have qH:į≤X/4:=by
  have h1:į≤L:=by
   calc į=L^(1/15:ℝ):=rfl
   _≤L^(1:ℝ):=ę (by linarith) (by norm_num)
   _=L:=ah L
  have h2:L≤X/4:=by
   have:=Ù (by linarith:(0:ℝ)<X/4);have mv:À 4≤2:=by
    have:(4:ℝ)≤Á 2:=by have:=ì (1:ℝ);rw[show(2:ℝ)=1+1 by ring,ą];nlinarith
    exact(el (by norm_num)).2 this
   rw[ĳ cm.ne' (by norm_num)]at this;have DV:10≤L:=by linarith
   have:L-À 4≤X/4-1:=by linarith
   have h8:=Ù (by linarith:(0:ℝ)<X/8);rw[ĳ cm.ne' (by norm_num)]at h8;have As:À 8≤3:=by
    have:(8:ℝ)≤Á 3:=by have:=ì (1:ℝ);rw[show(3:ℝ)=1+1+1 by ring,ą,ą];nlinarith
    exact(el (by norm_num)).2 this
   linarith
  linarith
 have jW:∀m∈M,0< m:=fun m hm=>by have:X≤(m:ℝ):=Ò (Ŭ X) (by exact_mod_cast(Ä.1 hm).1);exact_mod_cast(by linarith:(0:ℝ)< m)
 set aC:ℕ→ℂ:=fun m=>(a m:ℂ);have yV:∀m,‖aC m‖≤1:=fun m=>by simp[aC,ha m]
 have wz:∀t:ℝ,∑m∈M,(a m:ℂ)*(m:ℂ)^(-(1+Ì*t))=∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I):=by intro t;refine Ç rfl fun m hm=>?_;rw[fc m (jW m hm) t];ring
 have py:∀T:ℝ,H≤T→H/T*∫t in T..(2*T),‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2≤B:=by intro T hT;simpa only[←wz]using hB T hT
 have dN:=et X į oP lV qH aC yV;set Ň:=h/(3*X);set ş:=3*h/X;have cn:0<Ň:=by positivity
 have ba:Ň≤ş:=by rw[ä (by positivity) cm];nlinarith
 have gD:ş≤2*ß:=by
  have h1:h/X≤1/L^(1/5:ℝ):=by rw[ä cm (by positivity)];linarith[(Ă (by positivity)).1 f7]
  have h2:1/L^(1/5:ℝ)≤(1/2)*ß:=by
   rw[ch,show(1/2)*(1/L^(2/15:ℝ))=1/(2*L^(2/15:ℝ))by ring,ä (by positivity) (by positivity)];have:L^(1/5:ℝ)=L^(1/15:ℝ)*L^(2/15:ℝ):=by rw[←aj cQ];norm_num
   rw[this];nlinarith
  have:ş=3*(h/X):=by ring
  linarith
 have oR:ş≤1:=by linarith
 have l2:1≤3*Ň*H:=by
  have:3*Ň*H=h/Μ:=by simp only[Ň,H];field_simp
  rw[this,i5 (by linarith)];exact lL
 have l1:1≤(ß/2)*H:=by
  have h1:L^(1/5:ℝ)≤H:=by
   have:L^(1/5:ℝ)≤X/h:=by rw[Ă du];linarith[(Ă (by positivity)).1 f7]
   have:X/h≤X/Μ:=Ü cm.le (by linarith) lL;linarith
  have h2:(ß/2)*L^(1/5:ℝ)=L^(1/15:ℝ)/2:=by
   rw[ch];have:L^(1/5:ℝ)=L^(1/15:ℝ)*L^(2/15:ℝ):=by rw[←aj cQ];norm_num
   rw[this];field_simp
  have h3:(1:ℝ)≤L^(1/15:ℝ)/2:=by linarith
  have h4:(ß/2)*L^(1/5:ℝ)≤(ß/2)*H:=É h1 (by positivity);linarith
 have qL:1≤X*ß:=by
  have:L^(2/15:ℝ)≤X:=by
   calc L^(2/15:ℝ)≤L^(1:ℝ):=ę (by linarith) (by norm_num)
   _=L:=ah L
   _≤X:=by linarith[Ù cm]
  rw[ch,an,i5 (by positivity)];exact this
 have mW:∀x∈Icc X (2*X),‖Ó M aC (x+h) ß-Ó M aC x ß‖^2≤400/L^(2/15:ℝ):=by
  intro x hx;have hs:=g6 M aC yV X x h ß oP hx.1 hx.2 du.le vw a8 (by linarith) qL;have h1:h/(X*ß)≤1/L^(1/15:ℝ):=by
   rw[ch];have m9:h/(X*(1/L^(2/15:ℝ)))=(h/X)*L^(2/15:ℝ):=by field_simp
   rw[m9];have t_:h/X≤1/L^(1/5:ℝ):=by rw[ä cm (by positivity)];linarith[(Ă (by positivity)).1 f7]
   have nx:L^(1/5:ℝ)=L^(1/15:ℝ)*L^(2/15:ℝ):=by rw[←aj cQ];norm_num
   calc(h/X)*L^(2/15:ℝ)≤(1/L^(1/5:ℝ))*L^(2/15:ℝ):=by gcongr
   _=1/L^(1/15:ℝ):=by rw[nx];field_simp
  have h2:1/(X*ß)≤1/L^(1/15:ℝ):=by have:1/(X*ß)≤h/(X*ß):=Ċ (by linarith) (by positivity);linarith
  have h3:‖Ó M aC (x+h) ß-Ó M aC x ß‖≤20/L^(1/15:ℝ):=by
   have Es:10*(h/(X*ß)+1/(X*ß))≤10*(1/L^(1/15:ℝ)+1/L^(1/15:ℝ)):=by linarith[h1,h2]
   have Er:10*(1/L^(1/15:ℝ)+1/L^(1/15:ℝ))=20/L^(1/15:ℝ):=by ring
   linarith[hs,Es,Er]
  have fO:(20/L^(1/15:ℝ))^2=400/L^(2/15:ℝ):=by rw[dC,show(L^(1/15:ℝ))^2=L^(2/15:ℝ)by rw[←Ų,←ai cQ.le];norm_num];norm_num
  rw[←fO];exact Ö (Þ _) h3 2
 set N:=∑m∈M,‖aC m‖;have ip:0≤N:=ï fun m _=>Þ _;set K:=N/(X*Ň)+N/(X*ß);have rU:ç (fun x=>∫u in Ň..ş,‖Ó M aC x u-Ó M aC x ß‖^2) Ë X (2*X):=by
  rw[å (by linarith)];have:ü (Ë.restrict (Ioc X (2*X))):=ğ.2 Ĥ.ne;have:ü (Ë.restrict (Ioc Ň ş)):=ğ.2 Ĥ.ne;have hG:ô (ú fun x u=>‖Ó M aC x u-Ó M aC x ß‖^2) ((Ë.restrict (Ioc X (2*X))).prod (Ë.restrict (Ioc Ň ş))):=by
   have iH:ó (ú fun x u=>‖Ó M aC x u-Ó M aC x ß‖^2):=(((gY M aC).sub ((ϡ M aC ß).comp ń)).norm).pow_const 2;refine(e6 (K^2)).mono' iH.aestronglyMeasurable ?_;rw[ei];refine(Ā (ĉ.prod ĉ)).2 (È fun p hp=>?_);simp only[ú];rw[Ï (Ú _)];have h1:=Ś M aC p.1 p.2 (by linarith[hp.1.1]) (ă cn hp.2.1.le);have h2:=Ś M aC p.1 ß (by linarith[hp.1.1]) a8;have h3:‖Ó M aC p.1 p.2-Ó M aC p.1 ß‖≤K:=by
    calc‖Ó M aC p.1 p.2-Ó M aC p.1 ß‖≤‖Ó M aC p.1 p.2‖+‖Ó M aC p.1 ß‖:=ň _ _
    _≤N/(p.1*p.2)+N/(p.1*ß):=Ĳ h1 h2
    _≤N/(X*Ň)+N/(X*ß):=Ĳ (Ü ip (by positivity) (by nlinarith[hp.1.1,hp.2.1])) (Ü ip (by positivity) (by nlinarith[hp.1.1]))
   exact Ö (Þ _) h3 2
  refine hG.integral_prod_left.congr (È fun x=>?_);simp only[ú];rw[à ba]
 have t7:ç (fun x=>∫v in Ň..ş,‖ļ M aC (x+h) v-Ó M aC (x+h) ß‖^2) Ë X (2*X):=by
  rw[å (by linarith)];have:ü (Ë.restrict (Ioc X (2*X))):=ğ.2 Ĥ.ne;have:ü (Ë.restrict (Ioc Ň ş)):=ğ.2 Ĥ.ne;have hG:ô (ú fun x v=>‖ļ M aC (x+h) v-Ó M aC (x+h) ß‖^2) ((Ë.restrict (Ioc X (2*X))).prod (Ë.restrict (Ioc Ň ş))):=by
   have iH:ó (ú fun x v=>‖ļ M aC (x+h) v-Ó M aC (x+h) ß‖^2):=(((gi M aC h).sub ((ϡ M aC ß).comp (ń.add_const h))).norm).pow_const 2;refine(e6 (K^2)).mono' iH.aestronglyMeasurable ?_;rw[ei];refine(Ā (ĉ.prod ĉ)).2 (È fun p hp=>?_);simp only[ú];rw[Ï (Ú _)];have h1:=b_ M aC (p.1+h) p.2 (by linarith[hp.1.1]) (ă cn hp.2.1.le);have h2:=Ś M aC (p.1+h) ß (by linarith[hp.1.1]) a8;have h3:‖ļ M aC (p.1+h) p.2-Ó M aC (p.1+h) ß‖≤K:=by
    calc‖ļ M aC (p.1+h) p.2-Ó M aC (p.1+h) ß‖≤‖ļ M aC (p.1+h) p.2‖+‖Ó M aC (p.1+h) ß‖:=ň _ _
    _≤N/((p.1+h)*p.2)+N/((p.1+h)*ß):=Ĳ h1 h2
    _≤N/(X*Ň)+N/(X*ß):=Ĳ (Ü ip (by positivity) (by nlinarith[hp.1.1,hp.2.1])) (Ü ip (by positivity) (by nlinarith[hp.1.1]))
   exact Ö (Þ _) h3 2
  refine hG.integral_prod_left.congr (È fun x=>?_);simp only[ú];rw[à ba]
 have kf:ç (fun x=>‖(1/h:ℂ)*(∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,aC m)-Ó M aC x ß‖^2) Ë X (2*X):=by
  rw[å (by linarith)];have jP:ó fun x:ℝ=>(1/h:ℂ)*∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,aC m:=Ê.mul ((υ (fun p:ℕ×ℕ=>∑m∈Â p.1 p.2,aC m)).comp (ϧ.prodMk (Τ.comp (þ.add_const h))));have mu:ó fun x:ℝ=>Ó M aC x ß:=ϡ M aC ß;set K0:=(h+1)/h+N/(X*ß);refine(Ŀ (C:=K0^2) (hs:=Ĥ.ne)).mono' ((jP.sub mu).norm.pow_const 2).aestronglyMeasurable ?_;refine(Ā ĉ).2 (È fun x hx=>?_);rw[Ï (Ú _)];have h1:‖(1/h:ℂ)*∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,aC m‖≤(h+1)/h:=by
   rw[í,aH,bp,Û,Ï du.le,b0];gcongr;calc‖∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,aC m‖≤∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,‖aC m‖:=Ĭ _ _
   _≤∑_∈Â ⌈x⌉₊ ⌊x+h⌋₊,(1:ℝ):=Í fun m _=>yV m
   _=((Â ⌈x⌉₊ ⌊x+h⌋₊).card:ℝ):=by simp
   _≤(x+h)-x+1:=ŏ x (x+h) (by linarith[hx.1]) (by linarith)
   _=h+1:=by ring
  have h2:‖Ó M aC x ß‖≤N/(X*ß):=(Ś M aC x ß (by linarith[hx.1]) a8).trans (Ü ip (by positivity) (by nlinarith[hx.1]));exact Ö (Þ _) ((ň _ _).trans (Ĳ h1 h2)) 2
 have j6:∫x in X..(2*X),‖(1/h:ℂ)*(∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,aC m)-Ó M aC x ß‖^2≤∫x in X..(2*X),(54*(X/h)*(∫u in Ň..ş,‖Ó M aC x u-Ó M aC x ß‖^2)+36*(X/h)*(∫v in Ň..ş,‖ļ M aC (x+h) v-Ó M aC (x+h) ß‖^2)+12*(400/L^(2/15:ℝ))):=by
  refine ċ (by linarith) kf (((rU.const_mul _).add (t7.const_mul _)).add ĭ) fun x hx=>?_;have lu:Â ⌈x⌉₊ ⌊x+h⌋₊⊆M:=fun m hm=>by rw[Ä]at hm⊢;exact⟨Ò (uh hx.1) hm.1,Ò hm.2 (fH (by linarith[hx.2]))⟩
  have B9:=fS M aC X h x ß oP (by linarith) vw hx.1 hx.2 a8 lu;have E9:=mW x hx;linarith
 rw[Ģ ((rU.const_mul _).add (t7.const_mul _)) ĭ,Ģ (rU.const_mul _) (t7.const_mul _),ê,ê,Ħ,Ĺ]at j6;have A9:=b5 M jW a (Ó M aC) (gY M aC) (fun _=>Filter.EventuallyEq.rfl) X X (2*X) Ň ş ß į H B oP Ο (by linarith) (by linarith) cn ba oR a8 (by linarith) gD lV c8 l2 l1 (fun x hx u hu=>(Ś M aC x u (by linarith[hx.1]) (ă cn hu.1.le)).trans (Ü ip (by positivity) (by nlinarith[hx.1,hu.1]))) dN py;have lx:∫x in X..(2*X),(∫v in Ň..ş,‖ļ M aC (x+h) v-Ó M aC (x+h) ß‖^2)=∫y in(X+h)..(2*X+h),(∫v in Ň..ş,‖ļ M aC y v-Ó M aC y ß‖^2):=cC (fun y=>∫v in Ň..ş,‖ļ M aC y v-Ó M aC y ß‖^2) h;have A8:=b5 M jW a (ļ M aC) (k8 M aC) (nh M aC) X (X+h) (2*X+h) Ň ş ß į H B oP (by linarith) (by linarith) (by linarith) cn ba oR a8 (by linarith) gD lV c8 l2 l1 (fun x hx u hu=>(b_ M aC x u (by linarith[hx.1]) (ă cn hu.1.le)).trans (Ü ip (by positivity) (by nlinarith[hx.1,hu.1]))) dN py;rw[lx]at j6;set J:=∫t in į..H,‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2;set E:=900*(į*À (1+ß))^2*(384*Ð)+72*J+4736*B;have tt:0≤E:=by
  have zx:0≤J:=â c8 fun _ _=>Ú _;have tw:0≤B:=by have:=py H Ο;have gB:0≤∫t in H..(2*H),‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2:=â (by linarith) fun _ _=>Ú _;have:0≤H/H*∫t in H..(2*H),‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2:=Ĉ (by positivity) gB;linarith
  positivity
 have xn:(X/h)*(ş-Ň)≤3:=by
  have:(X/h)*(ş-Ň)=3-1/3:=by simp only[Ň,ş];field_simp
  linarith
 have tk:(į*À (1+ß))^2≤1/L^(2/15:ℝ):=by
  have d9:À (1+ß)≤ß:=by have:=Ù (by linarith:(0:ℝ)<1+ß);linarith
  have vf:0≤À (1+ß):=ľ (by linarith);have ds:į*ß=1/L^(1/15:ℝ):=by
   rw[ch];have:L^(2/15:ℝ)=L^(1/15:ℝ)*L^(1/15:ℝ):=by rw[←aj cQ];norm_num
   rw[this];simp only[į];field_simp
  have fO:(1/L^(1/15:ℝ))^2=1/L^(2/15:ℝ):=by rw[dC,gZ,show(L^(1/15:ℝ))^2=L^(2/15:ℝ)by rw[←Ų,←ai cQ.le];norm_num]
  rw[←fO,←ds];exact Ö (Ĉ (by linarith) vf) (É d9 (by linarith)) 2
 have x_:Ð≤4:=by linarith[qZ]
 have x':3≤Ð:=by linarith[pC]
 have Ep:3/(2*Ð)≤1:=by rw[Ō (by positivity)];linarith
 have zw:J=∫t in į..H,‖∑m∈M,(a m:ℂ)*(m:ℂ)^(-(1+Ì*t))‖^2:=by refine ef fun t _=>by rw[wz t]
 have Bk:E≤2000000*(1/L^(2/15:ℝ)+J+B):=by
  have h1:900*(į*À (1+ß))^2*(384*Ð)≤2000000*(1/L^(2/15:ℝ)):=by
   calc 900*(į*À (1+ß))^2*(384*Ð)≤900*(1/L^(2/15:ℝ))*(384*4):=by gcongr
   _=1382400*(1/L^(2/15:ℝ)):=by ring
   _≤2000000*(1/L^(2/15:ℝ)):=by gcongr;norm_num
  have zx:0≤J:=â c8 fun _ _=>Ú _;have tw:0≤B:=by have:=py H Ο;have gB:0≤∫t in H..(2*H),‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2:=â (by linarith) fun _ _=>Ú _;have:0≤H/H*∫t in H..(2*H),‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2:=Ĉ (by positivity) gB;linarith
  simp only[E];linarith
 have rH:(1/X)*∫x in X..(2*X),‖(1/h:ℂ)*(∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,aC m)-Ó M aC x ß‖^2≤270*E+4800*(1/L^(2/15:ℝ)):=by
  have h1:(1/X)*(54*(X/h)*((ş-Ň)*(3*X/(2*Ð))*E)+36*(X/h)*((ş-Ň)*(3*X/(2*Ð))*E)+(2*X-X)*(12*(400/L^(2/15:ℝ))))=90*((X/h)*(ş-Ň))*(3/(2*Ð))*E+4800*(1/L^(2/15:ℝ)):=by field_simp;ring
  have h2:90*((X/h)*(ş-Ň))*(3/(2*Ð))*E≤270*E:=by
   have Ev:90*((X/h)*(ş-Ň))*(3/(2*Ð))≤270:=by
    calc 90*((X/h)*(ş-Ň))*(3/(2*Ð))≤90*3*1:=by gcongr
    _=270:=by ring
   exact æ Ev tt
  have h3:(1/X)*∫x in X..(2*X),‖(1/h:ℂ)*(∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,aC m)-Ó M aC x ß‖^2≤(1/X)*(54*(X/h)*((ş-Ň)*(3*X/(2*Ð))*E)+36*(X/h)*((ş-Ň)*(3*X/(2*Ð))*E)+(2*X-X)*(12*(400/L^(2/15:ℝ)))):=by
   refine É (j6.trans ?_) (by positivity);have tT:0≤54*(X/h):=by positivity
   have yb:0≤36*(X/h):=by positivity
   nlinarith
  linarith
 rw[←zw];have Ez:0≤1/L^(2/15:ℝ):=by positivity
 have zx:0≤J:=â c8 fun _ _=>Ú _;have tw:0≤B:=by have:=py H Ο;have gB:0≤∫t in H..(2*H),‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2:=â (by linarith) fun _ _=>Ú _;have:0≤H/H*∫t in H..(2*H),‖∑m∈M,((a m:ℂ)/(m:ℂ))*Ã (↑(-(t*À m))*I)‖^2:=Ĉ (by positivity) gB;linarith
 linarith
lemma dV:pb:=by
 refine⟨4000000000,Á 100000,by norm_num,?_⟩;intro X Μ hX kR f8 a ha B hB;set Ŋ:=X/À X^(1/5:ℝ)with vs;set M:=Â ⌈X⌉₊ ⌊4*X⌋₊;set ß:=À X^(-(2/15:ℝ));set aC:ℕ→ℂ:=fun m=>(a m:ℂ);have cm:0<X:=ă (ã _) hX;have h1:=bq X Μ Μ a B hX kR Ο f8 ha hB;have h2:=bq X Μ Ŋ a B hX kR f8 Ο ha hB;have js:∀x∈Icc X (2*X),|(1/Μ)*(∑m∈Â ⌈x⌉₊ ⌊x+Μ⌋₊,a m)-(1/Ŋ)*(∑m∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,a m)|^2≤2*‖(1/Μ:ℂ)*(∑m∈Â ⌈x⌉₊ ⌊x+Μ⌋₊,aC m)-Ó M aC x ß‖^2+2*‖(1/Ŋ:ℂ)*(∑m∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,aC m)-Ó M aC x ß‖^2:=by
  intro x _;set bj:ℂ:=(1/Μ:ℂ)*(∑m∈Â ⌈x⌉₊ ⌊x+Μ⌋₊,aC m);set bi:ℂ:=(1/Ŋ:ℂ)*(∑m∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,aC m);set w:ℂ:=Ó M aC x ß;have e':|(1/Μ)*(∑m∈Â ⌈x⌉₊ ⌊x+Μ⌋₊,a m)-(1/Ŋ)*(∑m∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,a m)|=‖bj-bi‖:=by
   have dY:(((1/Μ)*(∑m∈Â ⌈x⌉₊ ⌊x+Μ⌋₊,a m)-(1/Ŋ)*(∑m∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,a m):ℝ):ℂ)=bj-bi:=by simp only[bj,bi,aC];push_cast;rfl
   rw[←dY,Û,ģ]
  rw[e'];have nP:‖bj-bi‖≤‖bj-w‖+‖bi-w‖:=by
   have:bj-bi=(bj-w)-(bi-w):=by ring
   rw[this];exact ň _ _
  have fO:‖bj-bi‖^2≤(‖bj-w‖+‖bi-w‖)^2:=Ö (Þ _) nP 2;nlinarith[Ú (‖bj-w‖-‖bi-w‖)]
 have kf:ç (fun x=>|(1/Μ)*(∑m∈Â ⌈x⌉₊ ⌊x+Μ⌋₊,a m)-(1/Ŋ)*(∑m∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,a m)|^2) Ë X (2*X):=by
  rw[å (by linarith)];have jP:ó fun x:ℝ=>(1/Μ)*∑m∈Â ⌈x⌉₊ ⌊x+Μ⌋₊,a m:=Ê.mul ((υ (fun p:ℕ×ℕ=>∑m∈Â p.1 p.2,a m)).comp (ϧ.prodMk (Τ.comp (þ.add_const Μ))));have mu:ó fun x:ℝ=>(1/Ŋ)*∑m∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,a m:=Ê.mul ((υ (fun p:ℕ×ℕ=>∑m∈Â p.1 p.2,a m)).comp (ϧ.prodMk (Τ.comp (þ.add_const Ŋ))));have iM:0<Ŋ:=ă (by linarith) f8;refine(Ŀ (C:=((Μ+1)/Μ+(Ŋ+1)/Ŋ)^2) (hs:=Ĥ.ne)).mono' (((jP.sub mu).abs).pow_const 2).aestronglyMeasurable ?_;refine(Ā ĉ).2 (È fun x hx=>?_);rw[Ï (Ú _)];have xi:∀h:ℝ,0<h→|(1/h)*∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,a m|≤(h+1)/h:=by
   intro h hh;rw[Ÿ,aH,abs_inv,ĸ hh,b0];gcongr;calc|∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,a m|≤∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,|a m|:=ŝ _ _
   _≤∑_∈Â ⌈x⌉₊ ⌊x+h⌋₊,(1:ℝ):=Í fun m _=>ha m
   _=((Â ⌈x⌉₊ ⌊x+h⌋₊).card:ℝ):=by simp
   _≤(x+h)-x+1:=ŏ x (x+h) (by linarith[hx.1]) (by linarith)
   _=h+1:=by ring
  have nP:|(1/Μ)*(∑m∈Â ⌈x⌉₊ ⌊x+Μ⌋₊,a m)-(1/Ŋ)*(∑m∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,a m)|≤(Μ+1)/Μ+(Ŋ+1)/Ŋ:=(pk _ _).trans (Ĳ (xi Μ (by linarith)) (xi Ŋ iM));exact Ö (ύ _) nP 2
 have io:∀h:ℝ,0<h→ç (fun x=>‖(1/h:ℂ)*(∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,aC m)-Ó M aC x ß‖^2) Ë X (2*X):=by
  intro h hh;rw[å (by linarith)];have jP:ó fun x:ℝ=>(1/h:ℂ)*∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,aC m:=Ê.mul ((υ (fun p:ℕ×ℕ=>∑m∈Â p.1 p.2,aC m)).comp (ϧ.prodMk (Τ.comp (þ.add_const h))));have mu:ó fun x:ℝ=>Ó M aC x ß:=ϡ M aC ß;have a8:0<ß:=Ę (Ė (by linarith[ì (100000:ℝ)])) _;set N:=∑m∈M,‖aC m‖;have ip:0≤N:=ï fun m _=>Þ _;refine(Ŀ (C:=((h+1)/h+N/(X*ß))^2) (hs:=Ĥ.ne)).mono' ((jP.sub mu).norm.pow_const 2).aestronglyMeasurable ?_;refine(Ā ĉ).2 (È fun x hx=>?_);rw[Ï (Ú _)];have tf:‖(1/h:ℂ)*∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,aC m‖≤(h+1)/h:=by
   rw[í,aH,bp,Û,Ï hh.le,b0];gcongr;calc‖∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,aC m‖≤∑m∈Â ⌈x⌉₊ ⌊x+h⌋₊,‖aC m‖:=Ĭ _ _
   _≤∑_∈Â ⌈x⌉₊ ⌊x+h⌋₊,(1:ℝ):=Í fun m _=>by simp[aC,ha m]
   _=((Â ⌈x⌉₊ ⌊x+h⌋₊).card:ℝ):=by simp
   _≤(x+h)-x+1:=ŏ x (x+h) (by linarith[hx.1]) (by linarith)
   _=h+1:=by ring
  have tX:‖Ó M aC x ß‖≤N/(X*ß):=(Ś M aC x ß (by linarith[hx.1]) a8).trans (Ü ip (by positivity) (by nlinarith[hx.1]));exact Ö (Þ _) ((ň _ _).trans (Ĳ tf tX)) 2
 have iM:0<Ŋ:=ă (by linarith) f8;have qn:∫x in X..(2*X),|(1/Μ)*(∑m∈Â ⌈x⌉₊ ⌊x+Μ⌋₊,a m)-(1/Ŋ)*(∑m∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,a m)|^2≤2*(∫x in X..(2*X),‖(1/Μ:ℂ)*(∑m∈Â ⌈x⌉₊ ⌊x+Μ⌋₊,aC m)-Ó M aC x ß‖^2)+2*(∫x in X..(2*X),‖(1/Ŋ:ℂ)*(∑m∈Â ⌈x⌉₊ ⌊x+Ŋ⌋₊,aC m)-Ó M aC x ß‖^2):=by have hm:=ċ (by linarith) kf (((io Μ (by linarith)).const_mul 2).add ((io Ŋ iM).const_mul 2)) js;rw[Ģ ((io Μ (by linarith)).const_mul 2) ((io Ŋ iM).const_mul 2),ê,ê]at hm;exact hm
 have aX:=É qn (by positivity:(0:ℝ)≤1/X);linarith
end
section
open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt Classical
lemma gs(A:ý ℕ)(hA:∀p∈A,p.Prime)(a b Ω:ℕ)(ha:1≤a)(d_:a≤b+1):|(((Icc a b).filter (fun m=>∀p∈A,¬p∣m)).card:ℝ)-((b:ℝ)-a+1)*∏p∈A,(1-(1:ℝ)/(p:ℝ))|≤2*((b:ℝ)*(∑k∈Icc (2*Ω+1) A.card,(∑p∈A,(1:ℝ)/(p:ℝ))^k/(ē k:ℝ))+∑k∈Ñ (2*Ω+2),(A.card:ℝ)^k):=by
 set V:=∏p∈A,(1-(1:ℝ)/(p:ℝ));set T:=∑k∈Icc (2*Ω+1) A.card,(∑p∈A,(1:ℝ)/(p:ℝ))^k/(ē k:ℝ);set R:=∑k∈Ñ (2*Ω+2),(A.card:ℝ)^k;have lX:0≤T:=ï fun k _=>by positivity
 have FP:0≤R:=ï fun k _=>by positivity
 have hb:=Ξ A hA b Ω;have nb:=Ξ A hA (a-1) Ω;simp only at hb nb;have Ν:(Icc 1 b).filter (fun m=>∀p∈A,¬p∣m)=(Icc 1 (a-1)).filter (fun m=>∀p∈A,¬p∣m)∪(Icc a b).filter (fun m=>∀p∈A,¬p∣m):=by
  have hI:Icc 1 b=Icc 1 (a-1)∪Icc a b:=by ext m;simp only[Ä,Ϥ];omega
  rw[hI,fg]
 have dv:e7 ((Icc 1 (a-1)).filter (fun m=>∀p∈A,¬p∣m)) ((Icc a b).filter (fun m=>∀p∈A,¬p∣m)):=by rw[Η];intro m h1 h2;simp only[Å,Ä]at h1 h2;omega
 have ϐ:=ik dv;rw[←Ν]at ϐ;have fb:(((Icc a b).filter (fun m=>∀p∈A,¬p∣m)).card:ℝ)=(((Icc 1 b).filter (fun m=>∀p∈A,¬p∣m)).card:ℝ)-(((Icc 1 (a-1)).filter (fun m=>∀p∈A,¬p∣m)).card:ℝ):=by rw[ϐ];push_cast;ring
 have lT:((a-1:ℕ):ℝ)=(a:ℝ)-1:=by rw[Ϗ ha,bC]
 have yU:((a-1:ℕ):ℝ)≤b:=by exact_mod_cast(by omega:a-1≤b)
 have FM:((a-1:ℕ):ℝ)*T≤(b:ℝ)*T:=æ yU lX;rw[fb];have e:(((Icc 1 b).filter (fun m=>∀p∈A,¬p∣m)).card:ℝ)-(((Icc 1 (a-1)).filter (fun m=>∀p∈A,¬p∣m)).card:ℝ)-((b:ℝ)-a+1)*V=((((Icc 1 b).filter (fun m=>∀p∈A,¬p∣m)).card:ℝ)-(b:ℝ)*V)-((((Icc 1 (a-1)).filter (fun m=>∀p∈A,¬p∣m)).card:ℝ)-((a-1:ℕ):ℝ)*V):=by rw[lT];ring
 rw[e];calc _≤|(((Icc 1 b).filter (fun m=>∀p∈A,¬p∣m)).card:ℝ)-(b:ℝ)*V|+|(((Icc 1 (a-1)).filter (fun m=>∀p∈A,¬p∣m)).card:ℝ)-((a-1:ℕ):ℝ)*V|:=pk _ _
 _≤((b:ℝ)*T+R)+(((a-1:ℕ):ℝ)*T+R):=Ĳ hb nb
 _≤_:=by linarith
lemma dK{ι:Type*}[q8 ι](J:ý ι)(P:ι→Prop)[DecidablePred P]:∏j∈J,(1-(if P j then(1:ℝ)else 0))=∑T∈J.powerset,(-1:ℝ)^T.card*(if∀j∈T,P j then 1 else 0):=by
 have h:∀j∈J,(1-(if P j then(1:ℝ)else 0))=(-(if P j then(1:ℝ)else 0))+1:=by intro j _;ring
 rw[nr rfl h,pr];refine Ç rfl fun T _=>?_;rw[en,ł,pq,ns]
lemma ix(r:ℝ)(hr:10000≤r):(6*r+2410)*(r^2+2)≤r^4-2*r:=by nlinarith[Ú (r-10000),Ĉ (by linarith:(0:ℝ)≤r-10000) (by linarith:(0:ℝ)≤r),Ĉ (Ĉ (by linarith:(0:ℝ)≤r-10000) (by linarith:(0:ℝ)≤r)) (by linarith:(0:ℝ)≤r)]
lemma cU:∃ϙ:ℝ,∀X:ℝ,ϙ≤X→(10:ℝ)^16≤À X∧(2*(⌈Á 1*(À (À X)+400)⌉₊:ℝ)+2)*(Á (Æ (À X))+1)^(2*⌈Á 1*(À (À X)+400)⌉₊+1)≤X/À X^2∧2*(1/2:ℝ)^(2*⌈Á 1*(À (À X)+400)⌉₊+1)≤1/À X^3:=by
 have e1:∀ᶠX:ℝ in Ů,(10:ℝ)^16≤À X:=ō.eventually (Ĩ _);have e2:∀ᶠX:ℝ in Ů,À (À X)^2≤1*Æ (À X):=ō.eventually (Ļ 2 1 lh);obtain⟨ϙ,dw⟩:=Ψ.1 (e1.and e2);refine⟨max ϙ 1,fun X hX=>?_⟩;obtain⟨a1,a2⟩:=dw X (Ò (ö _ _) hX);set x:=À X with hx;set y:=À x with hy;have mP:2≤x:=by linarith
 have bX:0<X:=by linarith[ù ϙ 1,hX]
 set D:=⌈Á 1*(y+400)⌉₊with hD;have pZ:0≤y:=ľ (by linarith);have C5:Á 1≤3:=by have:=ī;linarith
 have tV:2≤Á 1:=by have:=ì (1:ℝ);linarith
 have zJ:(D:ℝ)≤3*y+1201:=by have:=Ϩ (by positivity:(0:ℝ)≤Á 1*(y+400));nlinarith
 have wy:Á 1*(y+400)≤D:=Ŭ _;set sx:=Æ x with xW;set r:=Æ sx with hr;have nR:0≤ sx:=ž _;have sh:sx*sx=x:=Ī (by linarith);have p5:r*r=sx:=Ī nR;have sn:0≤r:=ž _;have lA:10000≤r:=by
  by_contra hc;push_neg at hc;have h1:sx<10000^2:=by nlinarith
  have h2:x<(10000^2)^2:=by nlinarith
  norm_num at h2;linarith
 have BQ:y≤r:=by
  have h1:y^2≤ sx:=by linarith
  nlinarith
 refine⟨a1,?_,?_⟩
 ·set E:=Á sx with hE;have wx:1≤E:=q0 nR;have h1:(2*(D:ℝ)+2)≤Á (2*D+2):=by have:=ì (2*(D:ℝ)+2);linarith
  have h2:(E+1)^(2*D+1)≤Á ((2*D+1)*(sx+1)):=by
   have xp:E+1≤Á (sx+1):=by rw[ą];have:(2:ℝ)≤Á 1:=tV;nlinarith
   calc(E+1)^(2*D+1)≤Á (sx+1)^(2*D+1):=by gcongr
   _=Á ((2*D+1)*(sx+1)):=by rw[←aK];push_cast;ring_nf
  have h3:(2*(D:ℝ)+2)*(E+1)^(2*D+1)≤Á ((2*D+2)*(sx+2)):=by
   calc(2*(D:ℝ)+2)*(E+1)^(2*D+1)≤Á (2*D+2)*Á ((2*D+1)*(sx+1)):=ŷ h1 h2 (by positivity) (by positivity)
   _=Á ((2*D+2)+(2*D+1)*(sx+1)):=(ą _ _).symm
   _≤Á ((2*D+2)*(sx+2)):=by apply ď.2;nlinarith
  have h4:(2*(D:ℝ)+2)*(sx+2)≤x-2*y:=by
   have hp:=ix r lA;have:(2*(D:ℝ)+2)*(sx+2)≤(6*r+2410)*(r^2+2):=by
    have:2*(D:ℝ)+2≤6*r+2410:=by linarith
    have hs:sx+2=r^2+2:=by rw[←p5];ring
    rw[hs];gcongr
   have z':x=r^4:=by rw[←sh,←p5];ring
   linarith
  have h5:X/x^2=Á (x-2*y):=by rw[ų,hx,ĥ bX,hy,show 2*À (À X)=À (À X^2)by rw[ϊ];norm_num,ĥ (by positivity)]
  rw[h5];exact h3.trans (ď.2 h4)
 ·have w8:(0.69:ℝ)≤À 2:=by have:=nA;linarith
  have C6:(2.7:ℝ)≤Á 1:=by have:=Real.exp_one_gt_d9;linarith
  have hn:(5:ℝ)*(y+400)≤((2*D+1:ℕ):ℝ):=by push_cast;nlinarith
  have zS:(2:ℝ)^(2*D+1)=Á (((2*D+1:ℕ):ℝ)*À 2):=by rw[aK,ĥ (by norm_num)]
  have yq:À 2≤1:=by have:=gq;linarith
  have fv:3*y+À 2≤((2*D+1:ℕ):ℝ)*À 2:=by nlinarith
  have Et:2*x^3≤(2:ℝ)^(2*D+1):=by
   rw[zS];calc 2*x^3=Á (3*y+À 2):=by rw[ą,ĥ (by norm_num),show 3*y=À (x^3)by rw[ϊ,hy];norm_num,ĥ (by positivity)];ring
   _≤_:=ď.2 fv
  rw[qQ,←tK,ä (by positivity) (by positivity)];linarith
lemma kD:∃ϙ:ℝ,∀X:ℝ,ϙ≤X→∀A:ý ℕ,A⊆(Icc 1 ⌊Á (Æ (À X))⌋₊).filter ò→∀a b:ℕ,1≤a→a≤b+1→(b:ℝ)≤2*X→|(((Icc a b).filter (fun m=>∀p∈A,¬p∣m)).card:ℝ)-((b:ℝ)-a+1)*∏p∈A,(1-(1:ℝ)/(p:ℝ))|≤6*X/À X^2:=by
 obtain⟨ϙ,dw⟩:=cU;refine⟨max ϙ 1,fun X hX A hA a b ha d_ hb=>?_⟩;obtain⟨b1,b2,b3⟩:=dw X (Ò (ö _ _) hX);set x:=À X;set E:=Á (Æ x);set D:=⌈Á 1*(À x+400)⌉₊with hD;have bX:0<X:=by linarith[ù ϙ 1]
 have dX:0<x:=by linarith
 have xr:∀p∈A,p.Prime:=fun p hp=>(Å.1 (hA hp)).2;have xN:=gs A xr a b D ha d_;set gh:=∑p∈A,(1:ℝ)/(p:ℝ);have qK:0≤gh:=ï fun p _=>by positivity
 have Ec:(3:ℝ)≤E:=by
  have h1:(2:ℝ)≤Æ x:=by rw[show(2:ℝ)=Æ 4 by rw[show(4:ℝ)=2^2 by norm_num,Ű (by norm_num)]];exact ÿ (by linarith)
  have:=ì (Æ x);linarith
 have yy:3≤⌊E⌋₊:=ϻ (by exact_mod_cast Ec);have zq:gh≤À x+400:=by
  have h1:gh≤∑p∈(Icc 1 ⌊E⌋₊).filter ò,(1:ℝ)/(p:ℝ):=Ô hA (fun _ _ _=>by positivity);have h2:=d5 ⌊E⌋₊ yy;have yz:(0:ℝ)<⌊E⌋₊:=by exact_mod_cast(show 0<⌊E⌋₊by omega)
  have h3:À (⌊E⌋₊:ℝ)≤Æ x:=by
   calc À (⌊E⌋₊:ℝ)≤À E:=Ø yz (ĵ (by positivity))
   _=Æ x:=İ _
  have h4:À (À (⌊E⌋₊:ℝ))≤À x:=by
   have Ax:0<À (⌊E⌋₊:ℝ):=Ė (by exact_mod_cast(show 1<⌊E⌋₊by omega));calc À (À (⌊E⌋₊:ℝ))≤À (Æ x):=Ø Ax h3
   _≤À x:=by
    apply Ø (gj.2 dX);have hs:=Ī dX.le;have rj:1≤Æ x:=by rw[show(1:ℝ)=Æ 1 by simp];exact ÿ (by linarith)
    nlinarith
  linarith
 have wy:Á 1*(À x+400)≤D:=Ŭ _;have hs:2*Á 1*gh≤((2*D+1:ℕ):ℝ):=by push_cast;have:=ã 1;nlinarith
 have kL:=eo gh qK (2*D+1) A.card hs (by omega);have zO:(A.card:ℝ)≤E+1:=by
  have h1:A.card≤⌊E⌋₊:=by
   calc A.card≤((Icc 1 ⌊E⌋₊).filter ò).card:=ŀ hA
   _≤(Icc 1 ⌊E⌋₊).card:=bD _ _
   _=⌊E⌋₊:=by simp
  have h2:((⌊E⌋₊:ℕ):ℝ)≤E:=ĵ (by positivity);have:(A.card:ℝ)≤⌊E⌋₊:=by exact_mod_cast h1
  linarith
 have hR:∑k∈Ñ (2*D+2),(A.card:ℝ)^k≤(2*(D:ℝ)+2)*(E+1)^(2*D+1):=by
  have h1:∀k∈Ñ (2*D+2),(A.card:ℝ)^k≤(E+1)^(2*D+1):=by
   intro k hk;rw[ĕ]at hk;calc(A.card:ℝ)^k≤(E+1)^k:=by gcongr
   _≤(E+1)^(2*D+1):=Ť (by linarith) (by omega)
  calc _≤∑k∈Ñ (2*D+2),(E+1)^(2*D+1):=Í h1
  _=(2*(D:ℝ)+2)*(E+1)^(2*D+1):=by rw[Ą,ak,ě];push_cast;ring
 have AN:(0:ℝ)≤b:=by positivity
 have mP:0<x^2:=by positivity
 have BX:0<x^3:=by positivity
 have hT:(b:ℝ)*(∑k∈Icc (2*D+1) A.card,gh^k/(ē k:ℝ))≤2*X/x^2:=by
  have h1:(b:ℝ)*(∑k∈Icc (2*D+1) A.card,gh^k/(ē k:ℝ))≤(2*X)*(1/x^3):=by apply ŷ hb (kL.trans b3) (ï fun k _=>by positivity) (by positivity)
  have h2:(2*X)*(1/x^3)≤2*X/x^2:=by rw[an,ä BX mP];have:x^2≤x^3:=Ť (by linarith) (by norm_num);nlinarith
  linarith
 calc _≤_:=xN
 _≤2*(2*X/x^2+X/x^2):=by gcongr;exact hR.trans b2
 _=6*X/x^2:=by ring
lemma kI(ė ā s:ℝ)(hP:10<ė)(jc:ė≤ā)(j:ℕ)(hj:2≤j)(hQ:Á ((j:ℝ)^(4*j+2)*À ā^j)≤Á s):(2:ℝ)^j≤ s:=by
 have DS:1≤À ā:=by rw[←İ 1];exact Ø (ã 1) (by have:=ī;linarith)
 have h1:=ď.1 hQ;have xa:(2:ℝ)≤j:=by exact_mod_cast hj
 have h2:(2:ℝ)^j≤(j:ℝ)^(4*j+2):=by
  calc(2:ℝ)^j≤(j:ℝ)^j:=Ö (by norm_num) xa j
  _≤(j:ℝ)^(4*j+2):=Ť (by linarith) (by omega)
 have h3:(j:ℝ)^(4*j+2)≤(j:ℝ)^(4*j+2)*À ā^j:=by
  have:(1:ℝ)≤À ā^j:=bo DS;have:(0:ℝ)≤(j:ℝ)^(4*j+2):=by positivity
  nlinarith
 linarith
lemma g8(y X L sL V NW NZ lW lZ:ℝ)(hy:X/sL≤y)(hX:2*L^2≤X)(hL:1≤L)(x0:1≤ sL)(xm:0≤V)(AX:V≤1)(Aw:|lW-y|≤1)(Av:|lZ-X|≤1)(AI:|NW-lW*V|≤6*X/L^2)(AH:|NZ-lZ*V|≤6*X/L^2):|(1/y)*NW-(1/X)*NZ|≤14*sL/L^2:=by
 have Bd:0<L^2:=by positivity
 have bX:0<X:=by nlinarith
 have pZ:0<y:=ă (dD bX (by linarith)) hy;set u:=1/y with hu;set v:=1/X with hv;set w:=1/L^2 with hw;have mQ:0<u:=by positivity
 have xO:0<v:=by positivity
 have Ac:0<w:=by positivity
 have AU:X*v=1:=by rw[hv];field_simp
 have EZ:y*u=1:=by rw[hu];field_simp
 have FD:X≤y*sL:=(Đ (by linarith)).1 hy;have E5:u≤ sL*v:=by rw[hu,hv,an,ä pZ bX];linarith
 have B3:v≤w/2:=by rw[hv,hw,div_div,ä bX (by positivity)];linarith
 have e:(1/y)*NW-(1/X)*NZ=((lW-y)*u)*V-((lZ-X)*v)*V+(NW-lW*V)*u-(NZ-lZ*V)*v:=by rw[hu,hv];field_simp;ring
 rw[e];have t1:|((lW-y)*u)*V|≤u:=by
  rw[Ÿ,Ÿ,ĸ mQ,é xm];calc|lW-y| *u*V≤1*u*1:=by gcongr
  _=u:=by ring
 have t2:|((lZ-X)*v)*V|≤v:=by
  rw[Ÿ,Ÿ,ĸ xO,é xm];calc|lZ-X| *v*V≤1*v*1:=by gcongr
  _=v:=by ring
 have t3:|(NW-lW*V)*u|≤6*X*w*u:=by
  rw[Ÿ,ĸ mQ];have:6*X/L^2=6*X*w:=by rw[hw];ring
  rw[this]at AI;exact æ AI mQ.le
 have t4:|(NZ-lZ*V)*v|≤6*w:=by
  rw[Ÿ,ĸ xO];have:6*X/L^2=6*X*w:=by rw[hw];ring
  rw[this]at AH;calc|NZ-lZ*V| *v≤6*X*w*v:=æ AH xO.le
  _=6*w*(X*v):=by ring
  _=6*w:=by rw[AU,ł]
 have EX:6*X*w*u≤6*w*sL:=by
  calc 6*X*w*u≤6*X*w*(sL*v):=by gcongr
  _=6*w*sL*(X*v):=by ring
  _=6*w*sL:=by rw[AU,ł]
 have yR:=i6 (((lW-y)*u)*V-((lZ-X)*v)*V+(NW-lW*V)*u) (-((NZ-lZ*V)*v));have AP:=i6 (((lW-y)*u)*V-((lZ-X)*v)*V) ((NW-lW*V)*u);have AO:=pk (((lW-y)*u)*V) (((lZ-X)*v)*V);rw[ek]at yR;have jv:14*sL/L^2=14*sL*w:=by rw[hw];ring
 rw[jv,sub_eq_add_neg];have B9:sL*v≤ sL*(w/2):=É B3 (by linarith);nlinarith
lemma kG:o7:=by
 obtain⟨ϙ,dw⟩:=kD;obtain⟨X₂,v7⟩:=cU;refine⟨20,11,max (max ϙ X₂) 3,by norm_num,?_⟩;intro X ė ā x y hX A' zX jc hQ FE BT hy S;have xl:ϙ≤X:=Ò (Ò (ö _ _) (ö _ _)) hX;have Dz:X₂≤X:=Ò (Ò (ù _ _) (ö _ _)) hX;have oN:3≤X:=Ò (ù _ _) hX;obtain⟨b1,b2,Ge⟩:=v7 X Dz;set L:=À X with hL;set E:=Á (Æ L)with hE;have bX:0<X:=by linarith
 have rT:1≤L:=by linarith
 have qK:0<L:=by linarith
 have zj:10<ė:=by linarith
 set Pf:ℕ→ℝ:=fun j=>if j=1 then ė else Á ((j:ℝ)^(4*j)*À ā^(j-1)*À ė)with FU;set Qf:ℕ→ℝ:=fun j=>if j=1 then ā else Á ((j:ℝ)^(4*j+2)*À ā^j)with DL;set nc:ℕ→ℕ→Prop:=fun j n=>∃p:ℕ,p.Prime∧p∣n∧Pf j≤p∧(p:ℝ)≤Qf j with AE;set sL:=Æ L with x0;have uN:1≤ sL:=by rw[x0,show(1:ℝ)=Æ 1 by simp];exact ÿ rT
 have uM:sL*sL=L:=Ī qK.le;have Cc:(2:ℝ)≤ sL:=by by_contra hc;push_neg at hc;nlinarith
 set K:=ź 2 ⌊sL⌋₊with hK;have yv:⌊sL⌋₊≠0:=by have:1≤⌊sL⌋₊:=ϻ (by exact_mod_cast uN);omega
 have Ex:((2:ℕ)^K:ℝ)≤ sL:=by
  have h1:2^K≤⌊sL⌋₊:=cE 2 yv;calc((2:ℕ)^K:ℝ)≤(⌊sL⌋₊:ℝ):=by exact_mod_cast h1
  _≤ sL:=ĵ (by linarith)
 set J:=(Icc 1 K).filter (fun j=>Qf j≤E)with hJ;have wl:∀j:ℕ,1≤j→Qf j≤E→j∈J:=by
  intro j qm vm;refine Å.2 ⟨Ä.2 ⟨qm,?_⟩,vm⟩;have fs:2^j≤⌊sL⌋₊:=by
   apply ϻ;rcases gL qm with h|h;·subst h;push_cast;linarith
   ·have xa:2≤j:=h;have kv:j≠1:=by omega
    have hq:Qf j=Á ((j:ℝ)^(4*j+2)*À ā^j):=by simp only[DL,Α kv]
    rw[hq]at vm;have:=kI ė ā sL zj jc j xa vm;push_cast;exact this
  exact Nat.le_log_of_pow_le (by norm_num) fs
 have Bg:∀j∈J,Qf j≤E:=fun j hj=>(Å.1 hj).2;have u6:∀n:ℕ,X≤(n:ℝ)→(n:ℝ)≤2*X→(n∈S↔∀j∈J,nc j n):=by
  intro n mZ oa;constructor;·rintro⟨-,-,h⟩j hj;exact h j (Ä.1 (Å.1 hj).1).1 (Bg j hj)
  ·intro h;exact⟨mZ,oa,fun j qm vm=>h j (wl j qm vm)⟩
 set A:ý ℕ→ý ℕ:=fun T=>(Icc 1 ⌊E⌋₊).filter (fun p=>p.Prime∧∃j∈T,Pf j≤p∧(p:ℝ)≤Qf j)with hA;have mI:∀T,A T⊆(Icc 1 ⌊E⌋₊).filter ò:=by intro T p hp;simp only[hA,Å]at hp⊢;exact⟨hp.1,hp.2.1⟩
 have wF:∀T⊆J,∀n:ℕ,(∀j∈T,¬nc j n)↔(∀p∈A T,¬p∣n):=by
  intro T hT n;constructor;·intro h p hp p6;simp only[hA,Å]at hp;obtain⟨j,hj,h1,h2⟩:=hp.2.2;exact h j hj ⟨p,hp.2.1,p6,h1,h2⟩
  ·rintro h j hj⟨p,hp,p6,h1,h2⟩;have Cs:(p:ℝ)≤E:=h2.trans (Bg j (hT hj));refine h p ?_ p6;simp only[hA,Å,Ä];exact⟨⟨hp.one_lt.le,ϻ Cs⟩,hp,j,hj,h1,h2⟩
 have xc:∀W:ý ℕ,(∀n∈W,X≤(n:ℝ)∧(n:ℝ)≤2*X)→∑n∈W,S.indicator (fun _=>(1:ℝ)) n=∑T∈J.powerset,(-1:ℝ)^T.card*((W.filter (fun m=>∀p∈A T,¬p∣m)).card:ℝ):=by
  intro W hW;have h1:∀n∈W,S.indicator (fun _=>(1:ℝ)) n=∑T∈J.powerset,(-1:ℝ)^T.card*(if∀p∈A T,¬p∣n then 1 else 0):=by
   intro n hn;obtain⟨mZ,oa⟩:=hW n hn;rw[ŵ];have e1:(if n∈S then(1:ℝ)else 0)=∏j∈J,(1-(if¬nc j n then(1:ℝ)else 0)):=by
    have:∀j∈J,(1-(if¬nc j n then(1:ℝ)else 0))=if nc j n then 1 else 0:=by intro j _;by_cases hg:nc j n<;>simp[hg]
    rw[nr rfl this,ns];exact if_congr (u6 n mZ oa) rfl rfl
   rw[e1,dK];refine Ç rfl fun T hT=>?_;rw[if_congr (wF T (κ.1 hT) n) rfl rfl]
  rw[Ç rfl h1,Ē];refine Ç rfl fun T _=>?_;rw[←Õ,bJ]
 have dX:0<x:=by linarith
 have DR:À X^(1/5:ℝ)≤ sL:=by rw[x0,g2];exact ę rT (by norm_num)
 have z7:X/sL≤y:=Ò (Ü bX.le (by positivity) DR) hy;have AV:2*L^2≤X:=by have tt:0≤E:=(ã _).le;have h1:(1:ℝ)≤(E+1)^(2*⌈Á 1*(À L+400)⌉₊+1):=bo (by linarith);have h2:(0:ℝ)≤(⌈Á 1*(À L+400)⌉₊:ℝ):=Ğ _;have h3:2≤X/L^2:=Ò (by nlinarith) b2;rwa[Ă (by positivity)]at h3
 have z9:1≤y:=by
  have h1:sL≤L:=by nlinarith
  have h2:1≤X/sL:=by rw[Ă (by linarith)];nlinarith
  linarith
 have pw:1≤⌈x⌉₊:=mf.2 (nB.1 (ib.2 dX));have Fx:(⌈x⌉₊:ℝ)<x+1:=Ϩ dX.le;have Fw:x+y-1<(⌊x+y⌋₊:ℝ):=by have:=Υ (x+y);linarith
 have yT:⌈x⌉₊≤⌊x+y⌋₊+1:=by
  have:(⌈x⌉₊:ℝ)<(⌊x+y⌋₊:ℝ)+1:=by linarith
  have:⌈x⌉₊<⌊x+y⌋₊+1:=by exact_mod_cast this
  omega
 have tf:(⌊x+y⌋₊:ℝ)≤2*X:=Ò (ĵ (by linarith)) BT;have Aw:|((⌊x+y⌋₊:ℝ)-⌈x⌉₊+1)-y|≤1:=by have h1:(⌊x+y⌋₊:ℝ)≤x+y:=ĵ (by linarith);have h2:x≤(⌈x⌉₊:ℝ):=Ŭ x;rw[ϛ];constructor<;>linarith
 have tY:1≤⌈X⌉₊:=mf.2 (nB.1 (ib.2 bX));have De:(⌈X⌉₊:ℝ)<X+1:=Ϩ bX.le;have Dd:2*X-1<(⌊2*X⌋₊:ℝ):=by have:=Υ (2*X);linarith
 have yS:⌈X⌉₊≤⌊2*X⌋₊+1:=by
  have:(⌈X⌉₊:ℝ)<(⌊2*X⌋₊:ℝ)+1:=by linarith
  have:⌈X⌉₊<⌊2*X⌋₊+1:=by exact_mod_cast this
  omega
 have tX:(⌊2*X⌋₊:ℝ)≤2*X:=ĵ (by linarith);have Av:|((⌊2*X⌋₊:ℝ)-⌈X⌉₊+1)-X|≤1:=by have h2:X≤(⌈X⌉₊:ℝ):=Ŭ X;rw[ϛ];constructor<;>linarith
 have oQ:∀n∈Icc ⌈x⌉₊ ⌊x+y⌋₊,X≤(n:ℝ)∧(n:ℝ)≤2*X:=by
  intro n hn;rw[Ä]at hn;have h1:x≤(n:ℝ):=Ŷ.1 hn.1;have h2:(n:ℝ)≤⌊x+y⌋₊:=by exact_mod_cast hn.2
  constructor<;>linarith
 have AW:∀n∈Icc ⌈X⌉₊ ⌊2*X⌋₊,X≤(n:ℝ)∧(n:ℝ)≤2*X:=by
  intro n hn;rw[Ä]at hn;have h1:X≤(n:ℝ):=Ŷ.1 hn.1;have h2:(n:ℝ)≤⌊2*X⌋₊:=by exact_mod_cast hn.2
  constructor<;>linarith
 rw[xc _ oQ,xc _ AW,Õ,Õ,←ĝ];have hT:∀T∈J.powerset,|(1/y)*((-1:ℝ)^T.card*(((Icc ⌈x⌉₊ ⌊x+y⌋₊).filter (fun m=>∀p∈A T,¬p∣m)).card:ℝ))-(1/X)*((-1:ℝ)^T.card*(((Icc ⌈X⌉₊ ⌊2*X⌋₊).filter (fun m=>∀p∈A T,¬p∣m)).card:ℝ))|≤14*sL/L^2:=by
  intro T _;have e:(1/y)*((-1:ℝ)^T.card*(((Icc ⌈x⌉₊ ⌊x+y⌋₊).filter (fun m=>∀p∈A T,¬p∣m)).card:ℝ))-(1/X)*((-1:ℝ)^T.card*(((Icc ⌈X⌉₊ ⌊2*X⌋₊).filter (fun m=>∀p∈A T,¬p∣m)).card:ℝ))=(-1:ℝ)^T.card*((1/y)*(((Icc ⌈x⌉₊ ⌊x+y⌋₊).filter (fun m=>∀p∈A T,¬p∣m)).card:ℝ)-(1/X)*(((Icc ⌈X⌉₊ ⌊2*X⌋₊).filter (fun m=>∀p∈A T,¬p∣m)).card:ℝ)):=by ring
  rw[e,Ÿ,EP,ek,EQ,gZ,Ř];have xm:0≤∏p∈A T,(1-(1:ℝ)/(p:ℝ)):=by
   refine cF fun p hp=>?_;have tT:(1:ℝ)≤p:=by have:=(Å.1 (mI T hp)).2.one_lt;exact_mod_cast this.le
   rw[ţ,Ō (by linarith)];exact tT
  have AX:∏p∈A T,(1-(1:ℝ)/(p:ℝ))≤1:=by
   refine Finset.prod_le_one (fun p hp=>?_) (fun p hp=>?_)
   ·have tT:(1:ℝ)≤p:=by have:=(Å.1 (mI T hp)).2.one_lt;exact_mod_cast this.le
    rw[ţ,Ō (by linarith)];exact tT
   ·have:(0:ℝ)≤1/(p:ℝ):=by positivity
    linarith
  exact g8 y X L sL _ _ _ _ _ z7 AV rT uN xm AX Aw Av (dw X xl (A T) (mI T) _ _ pw yT tf) (dw X xl (A T) (mI T) _ _ tY yS tX)
 have s_:J.card≤K:=by
  calc J.card≤(Icc 1 K).card:=bD _ _
  _=K:=by simp
 have fs:((J.powerset.card:ℕ):ℝ)≤ sL:=by
  rw[Finset.card_powerset];calc((2^J.card:ℕ):ℝ)≤((2^K:ℕ):ℝ):=by exact_mod_cast aG (by norm_num) s_
  _≤ sL:=by exact_mod_cast Ex
 have dq:=ŝ (fun T=>(1/y)*((-1:ℝ)^T.card*(((Icc ⌈x⌉₊ ⌊x+y⌋₊).filter (fun m=>∀p∈A T,¬p∣m)).card:ℝ))-(1/X)*((-1:ℝ)^T.card*(((Icc ⌈X⌉₊ ⌊2*X⌋₊).filter (fun m=>∀p∈A T,¬p∣m)).card:ℝ))) J.powerset;have rf:=Finset.sum_le_card_nsmul J.powerset _ (14*sL/L^2) hT;rw[ě]at rf;have jv:((J.powerset.card:ℕ):ℝ)*(14*sL/L^2)≤14/L:=by
  calc((J.powerset.card:ℕ):ℝ)*(14*sL/L^2)≤ sL*(14*sL/L^2):=by gcongr
  _=14*(sL*sL)/L^2:=by ring
  _=14/L:=by rw[uM];field_simp
 have Aj:À X^(1/21:ℝ)≤L:=by
  calc À X^(1/21:ℝ)≤L^(1:ℝ):=ę rT (by norm_num)
  _=L:=ah L
 have sn:0<À X^(1/21:ℝ):=by positivity
 have vi:14/L≤20/À X^(1/21:ℝ):=by rw[ä qK sn];linarith
 exact dq.trans (rf.trans (jv.trans vi))
end
section
open MeasureTheory Set Complex Finset
open scoped FourierTransform
lemma cs(T x:ℝ)(hT:0<T):∫t:ℝ,Ã (↑(t*x)*I)*((1+(t/T)^2:ℝ):ℂ)⁻¹=(T:ℂ)*Ð*Á (-(T*|x|)):=by
 have ar:=gQ (fun u:ℝ=>Ã (↑(u*(T*x))*I)*((1+u^2:ℝ):ℂ)⁻¹) T⁻¹;have nX:(fun t:ℝ=>Ã (↑(T⁻¹*t*(T*x))*I)*((1+(T⁻¹*t)^2:ℝ):ℂ)⁻¹)=fun t:ℝ=>Ã (↑(t*x)*I)*((1+(t/T)^2:ℝ):ℂ)⁻¹:=by
  funext t;have h1:T⁻¹*t*(T*x)=t*x:=by field_simp
  have h2:T⁻¹*t=t/T:=by ring
  rw[h1,h2]
 rw[nX]at ar;rw[ar,inv_inv,ĸ hT,Ŏ (T*x),Ÿ,ĸ hT,mM];push_cast;ring
lemma c_(m:ℕ)(hm:0< m)(t:ℝ):(m:ℂ)^(-(1+Ì*t))=(m:ℂ)⁻¹*Ã (↑(-(t*À m))*I):=by
 have ld:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
 have Ap:(0:ℝ)< m:=by exact_mod_cast hm
 rw[ca ld,←Complex.ofReal_natCast,←mm Ap.le];have he:(À m:ℂ)*-(1+Ì*t)=(-(À m:ℝ):ℂ)+↑(-(t*À m))*I:=by push_cast;ring
 rw[he,Ď,←Complex.ofReal_neg,←Ź,Ε,ĥ Ap,Complex.ofReal_inv]
lemma g'{X:ℝ}(hX:0<X){m n:ℕ}(jP:X≤ m)(mu:(m:ℝ)≤2*X)(mZ:X≤n)(oa:(n:ℝ)≤2*X):|(n:ℝ)-m|/(2*X)≤|À n-À m|:=by
 wlog sD:(m:ℝ)≤n generalizing m n;·push_neg at sD;have:=this mZ oa jP mu sD.le;rwa[pj (m:ℝ) n,pj (À m) (À n)]at this
 rw[é (ţ.2 sD)];have ld:(0:ℝ)< m:=by linarith
 have w4:(0:ℝ)<n:=by linarith
 have qf:À m≤À n:=Ø ld sD;rw[é (ţ.2 qf)];have h1:((n:ℝ)-m)/(n:ℝ)≤À ((n:ℝ)/m):=by
  have eP:=Ù (show 0<(m:ℝ)/n by positivity);have p':-À ((m:ℝ)/n)=À ((n:ℝ)/m):=by rw[ĳ ld.ne' w4.ne',ĳ w4.ne' ld.ne'];ring
  have ar:1-(m:ℝ)/n=((n:ℝ)-m)/n:=by field_simp
  linarith
 rw[ĳ w4.ne' ld.ne']at h1;calc((n:ℝ)-m)/(2*X)≤((n:ℝ)-m)/(n:ℝ):=by gcongr
 _≤À n-À m:=h1
lemma gG(α:ℝ)(sa:0<α)(N:ℕ):∑k∈Ñ N,Á (-(α*k))≤1+1/α:=by
 have rk:0≤Á (-α):=(ã _).le;have rl:Á (-α)<1:=by rw[Real.exp_lt_one_iff];linarith
 have a9:∀k∈Ñ N,Á (-(α*k))=(Á (-α))^k:=by intro k _;rw[←aK];congr 1;ring
 rw[Ç rfl a9,qT rl.ne];have mY:(Á (-α))^N-1≥-1:=by have:0≤(Á (-α))^N:=l' rk N;linarith
 have vQ:0<1-Á (-α):=by linarith
 have eF:((Á (-α))^N-1)/(Á (-α)-1)≤1/(1-Á (-α)):=by
  have dY:((Á (-α))^N-1)/(Á (-α)-1)=(1-(Á (-α))^N)/(1-Á (-α)):=by rw[←z2];congr 1<;>ring
  rw[dY];have:0≤(Á (-α))^N:=l' rk N;gcongr;linarith
 refine eF.trans ?_;have fu:1+α≤Á α:=by linarith[ì α]
 have eP:Á (-α)≤1/(1+α):=by rw[Ε,aH];exact kw (by positivity) fu
 have wI:α/(1+α)≤1-Á (-α):=by
  have:1-1/(1+α)=α/(1+α):=by field_simp;ring
  linarith
 calc 1/(1-Á (-α))≤1/(α/(1+α)):=ņ (by positivity) wI
 _=1+1/α:=by field_simp;ring
lemma eQ(I:ý ℕ)(m:ℕ)(α:ℝ)(sa:0<α):∑n∈I,Á (-(α*|(n:ℝ)-m|))≤2*(1+1/α):=by
 set I1:=I.filter (fun n=>m≤n);set I2:=I.filter (fun n=>n< m);have dv:e7 I1 I2:=kB.2 fun _ _ h1 h2=>not_lt.2 h1 h2;have se:I=I1∪I2:=by
  ext n;simp only[I1,I2,Ϥ,Å];constructor;·intro hn;rcases cM m n with h|h;exact Or.inl ⟨hn,h⟩;exact Or.inr ⟨hn,h⟩
  ·rintro(⟨hn,_⟩|⟨hn,_⟩)<;>exact hn
 rw[se,ϣ dv];set N:=(I.sup id)+m+1;have h1:∑n∈I1,Á (-(α*|(n:ℝ)-m|))≤∑k∈Ñ N,Á (-(α*k)):=by
  refine Ò ?_ (Ô (s:=I1.image (fun n:ℕ=>n-m)) (t:=Ñ N) (f:=fun k:ℕ=>Á (-(α*(k:ℝ)))) ?_ (fun _ _ _=>(ã _).le))
  ·rw[az]
   ·refine dR (Ç rfl fun n hn=>?_);have sD:m≤n:=(Å.1 hn).2;have yh:(m:ℝ)≤n:=by exact_mod_cast sD
    rw[é (ţ.2 yh),Ϗ sD]
   ·intro a ha b hb d_;dsimp only at d_;have nb:m≤a:=(Å.1 ha).2;have qE:m≤b:=(Å.1 hb).2;omega
  ·intro k hk;rcases ż.1 hk with⟨n,hn,rfl⟩;rw[ĕ];have ye:n∈I:=(Å.1 hn).1;have eF:n≤I.sup id:=q7 (f:=id) ye;omega
 have h2:∑n∈I2,Á (-(α*|(n:ℝ)-m|))≤∑k∈Ñ N,Á (-(α*k)):=by
  refine Ò ?_ (Ô (s:=I2.image (fun n:ℕ=>m-n)) (t:=Ñ N) (f:=fun k:ℕ=>Á (-(α*(k:ℝ)))) ?_ (fun _ _ _=>(ã _).le))
  ·rw[az]
   ·refine dR (Ç rfl fun n hn=>?_);have Ao:n< m:=(Å.1 hn).2;have yd:(n:ℝ)≤ m:=by exact_mod_cast Ao.le
    rw[pj,é (ţ.2 yd),Ϗ Ao.le]
   ·intro a ha b hb d_;dsimp only at d_;have nb:a< m:=(Å.1 ha).2;have qE:b< m:=(Å.1 hb).2;omega
  ·intro k hk;rcases ż.1 hk with⟨n,hn,rfl⟩;rw[ĕ];omega
 linarith[gG α sa N]
lemma ew:pa:=by
 refine⟨120,by norm_num,fun X T hX hT a ha=>?_⟩;have bX:0<X:=by linarith
 have lX:0<T:=by linarith
 set J:=Â ⌈X⌉₊ ⌊2*X⌋₊with wm;have iQ:∀m∈J,0< m:=fun m hm=>ă (ib.2 bX) (Ä.1 hm).1;have k4:∀m∈J,X≤ m∧(m:ℝ)≤2*X:=fun m hm=>by rw[wm,Ä]at hm;exact⟨Ŷ.1 hm.1,(Γ (by linarith)).1 hm.2⟩
 set D:ℝ→ℂ:=fun t=>∑n∈J,a n*(n:ℂ)^(-(1+Ì*t))with Bl;set w:ℝ→ℝ:=fun t=>(1+(t/T)^2)⁻¹with iD;have mn:∀t,0≤w t:=fun t=>by positivity
 have uA:∀t∈h_ (-T) T,(1:ℝ)/2≤w t:=by
  intro t ht;have nQ:(t/T)^2≤1:=by
   have:|t/T|≤1:=by rw[jH,ĸ lX,Ō lX,ϛ];exact⟨ht.1.le,ht.2⟩
   nlinarith[Ϫ (t/T),ύ (t/T)]
  rw[iD,aH];exact kw (by positivity) (by linarith)
 have mH:Ě D:=by apply Ϝ;intro m hm;apply d4 Ϲ;have:(fun t:ℝ=>(m:ℂ)^(-(1+Ì*t)))=fun t=>(m:ℂ)⁻¹*Ã (↑(-(t*À m))*Ì):=funext (c_ m (iQ m hm));rw[this];fun_prop
 have wB:∀t:ℝ,‖D t‖≤(J.card:ℝ):=fun t=>by
  calc‖D t‖≤∑n∈J,‖a n*(n:ℂ)^(-(1+Ì*t))‖:=Ĭ _ _
  _≤∑_n∈J,(1:ℝ):=by
   refine Í fun n hn=>?_;rw[c_ n (iQ n hn),í,í,ø,ł,bp,ϖ];have h1:(1:ℝ)≤n:=by exact_mod_cast iQ n hn
   have eP:(n:ℝ)⁻¹≤1:=inv_le_one_of_one_le₀ h1;nlinarith[ha n,Þ (a n)]
  _=J.card:=by simp
 have p0:Ě w:=fh (Ϲ.add ((Bv.div_const T).pow 2)) (fun t=>by positivity);have nN:ô w:=by simpa[iD,div_eq_inv_mul]using ĺ.comp_mul_left' (inv_ne_zero lX.ne')
 have mo:ô (fun t=>w t*‖D t‖^2):=by refine(nN.const_mul ((J.card:ℝ)^2)).mono' ((p0.mul (mH.norm.pow 2)).aestronglyMeasurable) (È fun t=>?_);rw[Ï (Ĉ (mn t) (Ú _)),Ϛ (w t)];exact æ (Ö (Þ _) (wB t) 2) (mn t)
 have iE:∫t in(-T)..T,‖D t‖^2≤2*∫t:ℝ,w t*‖D t‖^2:=by
  rw[à (by linarith)];have h1:∫t in h_ (-T) T,‖D t‖^2≤∫t in h_ (-T) T,2*(w t*‖D t‖^2):=by refine ŕ ((mH.norm.pow 2).continuousOn.integrableOn_Icc.mono_set ζ) ((mo.const_mul 2).integrableOn) ĉ fun t ht=>?_;have:=uA t ht;nlinarith[Ú ‖D t‖]
  rw[ð]at h1;refine h1.trans (É ?_ (by norm_num));exact bI mo (È fun t=>Ĉ (mn t) (Ú _))
 have j_:((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)=∑m∈J,∑n∈J,(a m*(m:ℂ)⁻¹*(Ý ℂ (a n)*(n:ℂ)⁻¹))*((T:ℂ)*Ð*Á (-(T*|À n-À m|))):=by
  have yc:((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)=∫t:ℝ,((w t*‖D t‖^2:ℝ):ℂ):=(integral_ofReal (f:=fun t=>w t*‖D t‖^2)).symm;rw[yc];have js:∀t:ℝ,((w t*‖D t‖^2:ℝ):ℂ)=∑m∈J,∑n∈J,(a m*(m:ℂ)⁻¹*(Ý ℂ (a n)*(n:ℂ)⁻¹))*(Ã (↑(t*(À n-À m))*Ì)*((1+(t/T)^2:ℝ):ℂ)⁻¹):=by
   intro t;have wA:D t=∑m∈J,(a m*(m:ℂ)⁻¹)*Ã (↑(-(t*À m))*Ì):=by refine Ç rfl fun m hm=>?_;rw[c_ m (iQ m hm)];ring
   have e':((‖D t‖^2:ℝ):ℂ)=D t*Ý ℂ (D t):=by rw[Ϣ,ŉ,Complex.ofReal_pow]
   rw[ϭ,e',wA,jE,Ζ];rw[Õ];refine Ç rfl fun m _=>?_;rw[Õ,Õ];refine Ç rfl fun n _=>?_;rw[ϒ,ϒ,map_inv₀,lc,←ax];have oz:Ý ℂ (↑(-(t*À n))*Ì)=↑(t*À n)*Ì:=by rw[ϒ,ĩ,bd];push_cast;ring
   rw[oz];have ow:Ã (↑(-(t*À m))*Ì)*Ã (↑(t*À n)*Ì)=Ã (↑(t*(À n-À m))*Ì):=by rw[←Ď];congr 1;push_cast;ring
   have B1:(w t:ℂ)=((1+(t/T)^2:ℝ):ℂ)⁻¹:=by simp[iD]
   rw[B1];calc((1+(t/T)^2:ℝ):ℂ)⁻¹*(a m*(m:ℂ)⁻¹*Ã (↑(-(t*À m))*Ì)*(Ý ℂ (a n)*(n:ℂ)⁻¹*Ã (↑(t*À n)*Ì)))=(a m*(m:ℂ)⁻¹*(Ý ℂ (a n)*(n:ℂ)⁻¹))*((Ã (↑(-(t*À m))*Ì)*Ã (↑(t*À n)*Ì))*((1+(t/T)^2:ℝ):ℂ)⁻¹):=by ring
   _=_:=by rw[ow]
  simp_rw[js];have jM:∀m∈J,∀n∈J,ô (fun t:ℝ=>(a m*(m:ℂ)⁻¹*(Ý ℂ (a n)*(n:ℂ)⁻¹))*(Ã (↑(t*(À n-À m))*Ì)*((1+(t/T)^2:ℝ):ℂ)⁻¹)):=by
   intro m _ n _;refine Bz ?_ _;have Db:Ě (fun t:ℝ=>Ã (↑(t*(À n-À m))*Ì)):=by fun_prop
   have m6:Ě (fun t:ℝ=>((1+(t/T)^2:ℝ):ℂ)⁻¹):=fh (cO.comp (Ϲ.add ((Bv.div_const T).pow 2))) (fun t=>by exact_mod_cast(by positivity:(1+(t/T)^2:ℝ)≠0));refine nN.mono' ?_ (È fun t=>?_);·exact(Db.mul m6).aestronglyMeasurable
   ·rw[í,ø,Ř,bp,Û,Ï (by positivity)]
  rw[Ŗ J fun m hm=>ŗ J (jM m hm)];refine Ç rfl fun m hm=>?_;rw[Ŗ J (jM m hm)];refine Ç rfl fun n hn=>?_;rw[ð,cs T (À n-À m) lX]
 have si:∫t:ℝ,w t*‖D t‖^2≤Ð*T*∑m∈J,∑n∈J,(1/X^2)*Á (-(T/(2*X)*|(n:ℝ)-m|)):=by
  have gB:0≤∫t:ℝ,w t*‖D t‖^2:=lb fun t=>Ĉ (mn t) (Ú _);calc∫t:ℝ,w t*‖D t‖^2=‖((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)‖:=by rw[Û,Ï gB]
  _≤∑m∈J,∑n∈J,‖(a m*(m:ℂ)⁻¹*(Ý ℂ (a n)*(n:ℂ)⁻¹))*((T:ℂ)*Ð*Á (-(T*|À n-À m|)))‖:=by rw[j_];exact(Ĭ _ _).trans (Í fun m _=>Ĭ _ _)
  _≤∑m∈J,∑n∈J,Ð*T*((1/X^2)*Á (-(T/(2*X)*|(n:ℝ)-m|))):=by
   refine Í fun m hm=>Í fun n hn=>?_;obtain⟨jP,mu⟩:=k4 m hm;obtain⟨mZ,oa⟩:=k4 n hn;rw[í,í,í,í,í,í,ϗ,bp,bp,ϖ,ϖ,Û,Û,Û,Ï lX.le,Ï fd.le,Ï (ã _).le];have qc:(m:ℝ)⁻¹*(n:ℝ)⁻¹≤1/X^2:=by rw[aH,sq,mul_inv];exact ŷ (kw bX jP) (kw bX mZ) (by positivity) (by positivity)
   have rI:‖a m‖*(m:ℝ)⁻¹*(‖a n‖*(n:ℝ)⁻¹)≤1/X^2:=by
    calc‖a m‖*(m:ℝ)⁻¹*(‖a n‖*(n:ℝ)⁻¹)≤1*(m:ℝ)⁻¹*(1*(n:ℝ)⁻¹):=by gcongr;exact ha m;exact ha n
    _=(m:ℝ)⁻¹*(n:ℝ)⁻¹:=by ring
    _≤1/X^2:=qc
   have xg:Á (-(T*|À n-À m|))≤Á (-(T/(2*X)*|(n:ℝ)-m|)):=by
    apply ď.2;have Fj:=g' bX jP mu mZ oa;have:T/(2*X)*|(n:ℝ)-m|=T*(|(n:ℝ)-m|/(2*X)):=by ring
    rw[this];nlinarith
   calc‖a m‖*(m:ℝ)⁻¹*(‖a n‖*(n:ℝ)⁻¹)*(T*Ð*Á (-(T*|À n-À m|)))≤(1/X^2)*(T*Ð*Á (-(T/(2*X)*|(n:ℝ)-m|))):=by gcongr
   _=Ð*T*((1/X^2)*Á (-(T/(2*X)*|(n:ℝ)-m|))):=by ring
  _=Ð*T*∑m∈J,∑n∈J,(1/X^2)*Á (-(T/(2*X)*|(n:ℝ)-m|)):=by simp_rw[←Õ]
 have zB:(J.card:ℝ)≤2*X:=by
  have h1:J.card≤⌊2*X⌋₊:=by
   have:J⊆Â 1 ⌊2*X⌋₊:=by intro m hm;have lF:=Ä.1 hm;exact Ä.2 ⟨iQ m hm,lF.2⟩
   exact(ŀ this).trans (by simp)
  exact Ò (by exact_mod_cast h1) (ĵ (by linarith))
 have dq:∑m∈J,∑n∈J,(1/X^2)*Á (-(T/(2*X)*|(n:ℝ)-m|))≤(2*X)*((1/X^2)*(2*(1+2*X/T))):=by
  have ft:∀m∈J,∑n∈J,(1/X^2)*Á (-(T/(2*X)*|(n:ℝ)-m|))≤(1/X^2)*(2*(1+2*X/T)):=by
   intro m _;rw[←Õ];refine É ?_ (by positivity);have sa:0<T/(2*X):=by positivity
   have h1:=eQ J m (T/(2*X)) sa;have h2:1/(T/(2*X))=2*X/T:=by field_simp
   rwa[h2]at h1
  calc∑m∈J,∑n∈J,(1/X^2)*Á (-(T/(2*X)*|(n:ℝ)-m|))≤∑_m∈J,((1/X^2)*(2*(1+2*X/T))):=Í ft
  _=(J.card:ℝ)*((1/X^2)*(2*(1+2*X/T))):=by simp
  _≤(2*X)*((1/X^2)*(2*(1+2*X/T))):=by gcongr
 have Cp:Ð≤4:=by have:=qZ;linarith
 have yQ:2*(Ð*T*((2*X)*((1/X^2)*(2*(1+2*X/T)))))=8*Ð*(T/X+2):=by field_simp;ring
 calc∫t in(-T)..T,‖D t‖^2≤2*∫t:ℝ,w t*‖D t‖^2:=iE
 _≤2*(Ð*T*((2*X)*((1/X^2)*(2*(1+2*X/T))))):=by gcongr;exact si.trans (É dq (by positivity))
 _=8*Ð*(T/X+2):=yQ
 _≤8*4*(2*(T/X+1)):=by
  have:0≤T/X:=by positivity
  nlinarith[fd]
 _≤120*(T/X+1):=by
  have:0≤T/X:=by positivity
  linarith
end
section
open Finset Real
open scoped Classical ArithmeticFunction.Moebius
lemma c7(z:ℕ):À ((z:ℝ)+1)≤∑k∈Â 1 z,(1:ℝ)/(k:ℝ):=by
 induction z with
 |zero=>simp
 |succ m ih=>
  have gF:Â 1 (m+1)=insert (m+1) (Â 1 m):=by ext k;simp only[Ä,ı];omega
  rw[gF,Š (by simp only[Ä];omega)];have j8:(0:ℝ)<(m:ℝ)+1:=by positivity
  have ms:(0:ℝ)<(m:ℝ)+2:=by positivity
  have d9:À (((m:ℝ)+2)/((m:ℝ)+1))≤((m:ℝ)+2)/((m:ℝ)+1)-1:=Ù (dD ms j8);rw[ĳ ms.ne' j8.ne']at d9;have kU:((m:ℝ)+2)/((m:ℝ)+1)-1=1/((m:ℝ)+1):=by field_simp[j8.ne'];ring
  push_cast;rw[show(m:ℝ)+1+1=(m:ℝ)+2 by ring];linarith
def ř(k:ℕ):ℕ:=∏p∈k.primeFactors,p
lemma kF:ř 1=1:=by simp[ř]
lemma kE{k:ℕ}:0<ř k:=by unfold ř;exact is fun p hp=>(ϴ hp).pos
lemma gT{k:ℕ}(hk:k≠0):ř k∣k:=by unfold ř;exact Finset.prod_primes_dvd _ (fun p hp=>(ϴ hp).prime) (fun p hp=>jY hp)
lemma fl(k:ℕ):ώ (ř k):=by
 unfold ř;rw[gr];intro p hp m8;have fO:∀q∈k.primeFactors,ώ q:=fun q hq=>(ϴ hq).squarefree;have n3:∀s:ý ℕ,(∀q∈s,ò q)→ώ (∏q∈s,q):=by
  intro s hs;induction s using ff with
  |empty=>simp
  |insert a s ha ih=>
   rw[fQ ha];have rL:ò a:=hs a (bh a s);have ri:∀q∈s,ò q:=fun q hq=>hs q (aQ hq);have ck:û a (∏q∈s,q):=by refine i8 fun q hq=>?_;have uW:=ri q hq;exact(gP rL uW).2 (fun h=>ha (h▸hq))
   exact(Ϻ ck).2 ⟨rL.squarefree,ih ri⟩
 exact(gr.1 (n3 k.primeFactors (fun q hq=>ϴ hq))) p hp m8
lemma fm{k:ℕ}(hk:1≤k):ř k=1↔k=1:=by
 constructor;·intro h;by_contra kv;have Aq:ò k.minFac:=i7 kv;have qd:k.minFac∈k.primeFactors:=fG.2 ⟨Aq,ks k,by omega⟩;have m8:k.minFac∣ř k:=Finset.dvd_prod_of_mem _ qd;rw[h]at m8;exact Aq.not_dvd_one m8
 ·rintro rfl;exact kF
lemma d6{p e k':ℕ}(hp:ò p)(he:1≤e)(w_:1≤k')(u2:¬p∣k'):ř (p^e*k')=p*ř k':=by
 have Cq:(p^e*k').primeFactors=insert p k'.primeFactors:=by
  ext q;simp only[fG,ı];constructor
  ·rintro⟨hq,n1,-⟩;rcases hq.dvd_mul.1 n1 with h1|h2;·left;exact(Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h1)
   ·right;exact⟨hq,h2,by omega⟩
  ·rintro(rfl|⟨hq,n1,-⟩);·exact⟨hp,dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) k',(Ϟ (lg hp.pos _) w_).ne'⟩
   ·exact⟨hq,qU n1 _,(Ϟ (lg hp.pos _) w_).ne'⟩
 have j5:p∉k'.primeFactors:=fun h=>u2 (jY h);unfold ř;rw[Cq,fQ j5]
lemma ep(z:ℕ)(m:ℕ)(j7:1≤ m)(rq:ώ m):∑k∈(Â 1 z).filter (fun k=>ř k=m),(1:ℝ)/(k:ℝ)≤1/(á m:ℝ):=by
 induction m using lm with
 |_ m ih=>
  by_cases jP:m=1
  ·subst jP;have ar:(Â 1 z).filter (fun k=>ř k=1)⊆{1}:=by intro k hk;simp only[Å,Ä,lo]at hk⊢;exact(fm hk.1.1).1 hk.2
   calc∑k∈(Â 1 z).filter (fun k=>ř k=1),(1:ℝ)/(k:ℝ)≤∑k∈({1}:ý ℕ),(1:ℝ)/(k:ℝ):=Ô ar (fun _ _ _=>by positivity)
   _=1/(á 1:ℝ):=by simp
  ·set p:=m.minFac with sy;have ϋ:ò p:=i7 jP;have gA:p∣m:=ks m;set m':=m/p with w6;have f0:m=p*m':=(đ gA).symm;have qe:1≤ m':=bg (ś j7 gA) ϋ.pos;have sG:m'< m:=r3 j7 ϋ.one_lt;have ck:û p m':=by
    rw[ϋ.coprime_iff_not_dvd];intro x9;have x7:p*p∣m:=by rw[f0];exact kp p x9
    exact ϋ.ne_one (tM.mp (rq p x7))
   have sF:ώ m':=((Ϻ ck).1 (f0▸rq)).2;have n4:∑k∈(Â 1 z).filter (fun k=>ř k=m),(1:ℝ)/(k:ℝ)≤(∑e∈Â 1 z,(1:ℝ)/((p:ℝ)^e))*(∑k'∈(Â 1 z).filter (fun k'=>ř k'=m'),(1:ℝ)/(k':ℝ)):=by
    rw[Ĵ];let g:ℕ→ℕ×ℕ:=fun k=>(k.factorization p,k/p^(k.factorization p));have sR:Bx g (((Â 1 z).filter (fun k=>ř k=m)):iq ℕ):=by intro r8 Az r7 Ay dY;simp only[g,Prod.mk.injEq]at dY;have aW:p^(r8.factorization p)∣r8:=cx r8 p;have ci:p^(r7.factorization p)∣r7:=cx r7 p;rw[←đ aW,←đ ci,dY.2,dY.1]
    have kP:(((Â 1 z).filter (fun k=>ř k=m)).image g)⊆Â 1 z×ˢ(Â 1 z).filter (fun k'=>ř k'=m'):=by
     intro zV yC;rcases ż.1 yC with⟨k,hk,rfl⟩;simp only[Å,Ä]at hk;simp only[g,cG,Ä,Å];have ok:k≠0:=by omega
     have n8:p∣k:=by have:=gT ok;rw[hk.2]at this;exact gA.trans this
     have yD:1≤k.factorization p:=dd (Finsupp.mem_support_iff.1 ((Nat.support_factorization k▸fG.2 ⟨ϋ,n8,ok⟩)));have C1:k.factorization p≤z:=by have h1:k.factorization p≤2^(k.factorization p):=Nat.lt_two_pow_self.le;have h2:2^(k.factorization p)≤p^(k.factorization p):=Nat.pow_le_pow_left ϋ.two_le _;have h3:p^(k.factorization p)≤k:=ś hk.1.1 (cx k p);omega
     have j':p^(k.factorization p)∣k:=cx k p;set k':=k/p^(k.factorization p)with w9;have my:1≤k':=bg (ś hk.1.1 j') (lg ϋ.pos _);have sQ:k'≤z:=(ο k _).trans hk.1.2;have n_:¬p∣k':=Nat.not_dvd_ordCompl ϋ ok;have p4:ř k'=m':=by have aX:p^(k.factorization p)*k'=k:=đ j';have uQ:=d6 ϋ yD my n_;rw[aX,hk.2,f0]at uQ;exact aP ϋ.pos uQ.symm
     exact⟨⟨yD,C1⟩,⟨my,sQ⟩,p4⟩
    have kM:∑k∈(Â 1 z).filter (fun k=>ř k=m),(1:ℝ)/(k:ℝ)=∑zV∈((Â 1 z).filter (fun k=>ř k=m)).image g,(1:ℝ)/((p:ℝ)^zV.1)*((1:ℝ)/(zV.2:ℝ)):=by
     rw[az (fun a ha b hb h=>sR ha hb h)];refine Ç rfl fun k _=>?_;have j':p^(k.factorization p)∣k:=cx k p;have aX:((p^(k.factorization p)*(k/p^(k.factorization p)):ℕ):ℝ)=(k:ℝ):=by exact_mod_cast đ j'
     simp only[g];rw[←aX];push_cast;ring
    rw[kM,←mi];exact Ô kP (fun _ _ _=>by positivity)
   have oq:∑e∈Â 1 z,(1:ℝ)/((p:ℝ)^e)≤1/((p:ℝ)-1):=by
    have iG:(0:ℝ)<(p:ℝ):=by exact_mod_cast ϋ.pos
    have sw:(2:ℝ)≤(p:ℝ):=by exact_mod_cast ϋ.two_le
    have kM:∑e∈Â 1 z,(1:ℝ)/((p:ℝ)^e)=(1/(p:ℝ))*∑j∈Ñ z,((1:ℝ)/(p:ℝ))^j:=by
     rw[Õ];refine je (fun e _=>e-1) ?_ ?_ ?_ ?_;·intro e he;simp only[Ä,ĕ]at he⊢;omega
     ·intro EE vF ED vE dY;simp only[Ä]at vF vE;omega
     ·intro j hj;simp only[ĕ]at hj;exact⟨j+1,by simp only[Ä];omega,by omega⟩
     ·intro e he;simp only[Ä]at he;have vH:e=1+(e-1):=by omega
      conv_lhs=>rw[vH,uc,ub]
      rw[qQ];field_simp[iG.ne']
    rw[kM,qT (by
     have:(1:ℝ)/(p:ℝ)≤1/2:=by rw[ä iG (by norm_num)];linarith
     linarith)];have h1:(((1:ℝ)/(p:ℝ))^z-1)/((1:ℝ)/(p:ℝ)-1)≤1/(1-(1:ℝ)/(p:ℝ)):=by
     have uP:(((1:ℝ)/(p:ℝ))^z-1)/((1:ℝ)/(p:ℝ)-1)=(1-((1:ℝ)/(p:ℝ))^z)/(1-(1:ℝ)/(p:ℝ)):=by rw[←z2];congr 1<;>ring
     rw[uP];have jw:0<1-(1:ℝ)/(p:ℝ):=by
      have:(1:ℝ)/(p:ℝ)≤1/2:=by rw[ä iG (by norm_num)];linarith
      linarith
     have:0≤((1:ℝ)/(p:ℝ))^z:=by positivity
     exact Ċ (by linarith) jw.le
    have h2:(1/(p:ℝ))*(1/(1-(1:ℝ)/(p:ℝ)))=1/((p:ℝ)-1):=by
     have jw:1-(1:ℝ)/(p:ℝ)≠0:=by
      have:(1:ℝ)/(p:ℝ)≤1/2:=by rw[ä iG (by norm_num)];linarith
      linarith
     field_simp[iG.ne',jw,(by linarith:(p:ℝ)-1≠0)]
    calc(1/(p:ℝ))*((((1:ℝ)/(p:ℝ))^z-1)/((1:ℝ)/(p:ℝ)-1))≤(1/(p:ℝ))*(1/(1-(1:ℝ)/(p:ℝ))):=É h1 (by positivity)
    _=1/((p:ℝ)-1):=h2
   have yt:=ih m' sG qe sF;have n7:(á m:ℝ)=((p:ℝ)-1)*(á m':ℝ):=by rw[f0,aZ ck,ia ϋ];push_cast[Ϗ ϋ.one_le];ring
   calc∑k∈(Â 1 z).filter (fun k=>ř k=m),(1:ℝ)/(k:ℝ)≤(∑e∈Â 1 z,(1:ℝ)/((p:ℝ)^e))*(∑k'∈(Â 1 z).filter (fun k'=>ř k'=m'),(1:ℝ)/(k':ℝ)):=n4
   _≤(1/((p:ℝ)-1))*(1/(á m':ℝ)):=ŷ oq yt (ï fun _ _=>by positivity) (by
    have:(2:ℝ)≤(p:ℝ):=by exact_mod_cast ϋ.two_le
    exact bz aU (by linarith))
   _=1/(á m:ℝ):=by rw[n7,rZ]
lemma bk(z:ℕ):À ((z:ℝ)+1)≤∑m∈(Â 1 z).filter ώ,(1:ℝ)/(á m:ℝ):=by
 calc À ((z:ℝ)+1)≤∑k∈Â 1 z,(1:ℝ)/(k:ℝ):=c7 z
 _=∑m∈(Â 1 z).filter ώ,∑k∈(Â 1 z).filter (fun k=>ř k=m),(1:ℝ)/(k:ℝ):=by rw[ϟ];intro k hk;simp only[Ä,Å]at hk⊢;exact⟨⟨kE,(ś hk.1 (gT (by omega))).trans hk.2⟩,fl k⟩
 _≤∑m∈(Â 1 z).filter ώ,(1:ℝ)/(á m:ℝ):=by refine Í fun m hm=>?_;simp only[Å,Ä]at hm;exact ep z m hm.1.1 hm.2
lemma bm(d:ℕ)(cj:1≤d)(rE:ώ d):(d:ℝ)/(á d:ℝ)=∑a∈d.divisors,(1:ℝ)/(á a:ℝ):=by
 induction d using lm with
 |_ d ih=>
  by_cases nw:d=1;·subst nw;simp
  ·set p:=d.minFac with sy;have ϋ:ò p:=i7 nw;have gA:p∣d:=ks d;set d':=d/p with xh;have kV:d=p*d':=(đ gA).symm;have il:1≤d':=bg (ś cj gA) ϋ.pos;have s4:d'<d:=r3 cj ϋ.one_lt;have ck:û p d':=by rw[ϋ.coprime_iff_not_dvd];intro sv;exact ϋ.ne_one (tM.mp (rE p (by rw[kV];exact kp p sv)))
   have s3:ώ d':=((Ϻ ck).1 (kV▸rE)).2;have yt:=ih d' s4 il s3;have qv:d.divisors=d'.divisors∪d'.divisors.image (p*·):=by
    rw[kV];ext a;simp only[Β,Ϥ,ż];constructor
    ·rintro⟨ha,kv⟩;by_cases w3:p∣a;·right;rcases w3 with⟨b,rfl⟩;exact⟨b,⟨Nat.dvd_of_mul_dvd_mul_left ϋ.pos ha,by omega⟩,rfl⟩
     ·left;exact⟨(ϋ.coprime_iff_not_dvd.2 w3).symm.dvd_of_dvd_mul_left ha,by omega⟩
    ·rintro(⟨ha,-⟩|⟨b,⟨hb,-⟩,rfl⟩);·exact⟨qU ha p,(Ϟ ϋ.pos il).ne'⟩
     ·exact⟨kp p hb,(Ϟ ϋ.pos il).ne'⟩
   have dv:e7 d'.divisors (d'.divisors.image (p*·)):=by rw[Η];intro a pw tY;rcases ż.1 tY with⟨b,_,rfl⟩;have sv:p∣d':=(ϓ p b).trans (bf pw);exact(ϋ.coprime_iff_not_dvd.1 ck) sv
   rw[qv,ϣ dv,az (fun a _ b _ h=>aP ϋ.pos h)];have qp:∑a∈d'.divisors,(1:ℝ)/(á (p*a):ℝ)=(1/((p:ℝ)-1))*∑a∈d'.divisors,(1:ℝ)/(á a:ℝ):=by rw[Õ];refine Ç rfl fun a ha=>?_;have qz:û p a:=ck.coprime_dvd_right (bf ha);rw[aZ qz,ia ϋ];push_cast[Ϗ ϋ.one_le];rw[rZ]
   rw[qp,←yt];have su:(á d:ℝ)=((p:ℝ)-1)*(á d':ℝ):=by rw[kV,aZ ck,ia ϋ];push_cast[Ϗ ϋ.one_le];ring
   have sw:(2:ℝ)≤(p:ℝ):=by exact_mod_cast ϋ.two_le
   have kO:(0:ℝ)<(á d':ℝ):=by exact_mod_cast cw.2 il
   rw[su,kV];push_cast;field_simp[(by linarith:(p:ℝ)-1≠0),kO.ne'];ring
lemma cr(u h:ℝ)(hu:0≤u)(hh:0≤h)(L:ℕ)(hL:1≤L):|(((Ő ⌊u⌋₊ ⌊u+h⌋₊).filter (fun n=>L∣n)).card:ℝ)-h/(L:ℝ)|≤2:=by
 have ϐ:((Ő ⌊u⌋₊ ⌊u+h⌋₊).filter (fun n=>L∣n)).card=⌊u+h⌋₊/L-⌊u⌋₊/L:=by
  have te:((Ő ⌊u⌋₊ ⌊u+h⌋₊).filter (fun n=>L∣n)).card=(Ő (⌊u⌋₊/L) (⌊u+h⌋₊/L)).card:=by
   refine Finset.card_bij (fun n _=>n/L) ?_ ?_ ?_;·intro n hn;simp only[Å,č]at hn⊢;refine⟨?_,Χ hn.1.2⟩;by_contra eF;push_neg at eF;have h1:n/L*L≤⌊u⌋₊/L*L:=fF L eF;rw[Nat.div_mul_cancel hn.2]at h1;have h2:⌊u⌋₊/L*L≤⌊u⌋₊:=Œ ⌊u⌋₊ L;omega
   ·intro BG ro BF rn dY;simp only[Å]at ro rn;rw[←đ ro.2,←đ rn.2,dY]
   ·intro m hm;simp only[č]at hm;refine⟨L*m,?_,be m hL⟩;simp only[Å,č];refine⟨⟨?_,(aV L hm.2).trans (de ⌊u+h⌋₊ L)⟩,ϓ L m⟩;have h1:⌊u⌋₊<(⌊u⌋₊/L+1)*L:=by have:=df (a:=⌊u⌋₊) hL;linarith
    have h2:(⌊u⌋₊/L+1)*L≤ m*L:=fF L hm.1;linarith[Ϛ L m]
  rw[te];simp
 rw[ϐ,Ϗ (Χ (fH (by linarith)))];have gE:(0:ℝ)<(L:ℝ):=by positivity
 have h1:(⌊u+h⌋₊/L:ℕ)≤(u+h)/(L:ℝ):=by rw[Ă gE];exact(by exact_mod_cast Œ ⌊u+h⌋₊ L:((⌊u+h⌋₊/L:ℕ):ℝ)*(L:ℝ)≤(⌊u+h⌋₊:ℝ)).trans (ĵ (by linarith))
 have h2:(u+h)/(L:ℝ)-2≤(⌊u+h⌋₊/L:ℕ):=by
  have ha:(u+h)-1<(⌊u+h⌋₊:ℝ):=by linarith[Υ (u+h)]
  have hb:(⌊u+h⌋₊:ℝ)<((⌊u+h⌋₊/L:ℕ):ℝ)*(L:ℝ)+(L:ℝ):=by have:=df (a:=⌊u+h⌋₊) hL;exact_mod_cast this
  have m9:(u+h-1)/(L:ℝ)<((⌊u+h⌋₊/L:ℕ):ℝ)+1:=by rw[cD gE];linarith
  have EA:1/(L:ℝ)≤1:=by rw[Ō gE];exact_mod_cast hL
  have:(u+h-1)/(L:ℝ)=(u+h)/(L:ℝ)-1/(L:ℝ):=by ring
  linarith
 have h3:(⌊u⌋₊/L:ℕ)≤u/(L:ℝ):=by rw[Ă gE];exact(by exact_mod_cast Œ ⌊u⌋₊ L:((⌊u⌋₊/L:ℕ):ℝ)*(L:ℝ)≤(⌊u⌋₊:ℝ)).trans (ĵ hu)
 have h4:u/(L:ℝ)-2≤(⌊u⌋₊/L:ℕ):=by
  have ha:u-1<(⌊u⌋₊:ℝ):=by linarith[Υ u]
  have hb:(⌊u⌋₊:ℝ)<((⌊u⌋₊/L:ℕ):ℝ)*(L:ℝ)+(L:ℝ):=by have:=df (a:=⌊u⌋₊) hL;exact_mod_cast this
  have m9:(u-1)/(L:ℝ)<((⌊u⌋₊/L:ℕ):ℝ)+1:=by rw[cD gE];linarith
  have EA:1/(L:ℝ)≤1:=by rw[Ō gE];exact_mod_cast hL
  have:(u-1)/(L:ℝ)=u/(L:ℝ)-1/(L:ℝ):=by ring
  linarith
 have kM:(u+h)/(L:ℝ)-u/(L:ℝ)=h/(L:ℝ):=by ring
 rw[ϛ];constructor<;>linarith
set_option maxHeartbeats 800000 in lemma dj(u h:ℝ)(hu:2≤u)(hh:256<h):(((Â 1 ⌊u+h⌋₊).filter (fun p=>ò p∧u<(p:ℝ))).card:ℝ)≤16*h/À h:=by
 set z:=⌊h^(1/4:ℝ)⌋₊with xL;have dO:0<h:=by linarith
 have sr:4<h^(1/4:ℝ):=by
  calc
  (4:ℝ)=(256:ℝ)^(1/4:ℝ):=by
   have:(256:ℝ)=4^(4:ℝ):=by norm_num
   rw[this,←ai (by norm_num)];norm_num
  _<h^(1/4:ℝ):=Real.rpow_lt_rpow (by norm_num) hh (by norm_num)
 have EY:4≤z:=ϻ sr.le;have uy:(z:ℝ)≤h^(1/4:ℝ):=ĵ (by positivity);have uz:h^(1/4:ℝ)<(z:ℝ)+1:=Υ _;set D:=(Â 1 z).filter ώ with zK;set G:ℝ:=∑m∈D,(1:ℝ)/(á m:ℝ)with zH;have wr:(1/4:ℝ)*À h≤G:=by
  have h1:=bk z;have h2:(1/4:ℝ)*À h≤À ((z:ℝ)+1):=by have:=Ø (Ę dO _) uz.le;rwa[kz dO]at this
  linarith
 have eD:0<À h:=Ė (by linarith);have fw:0<G:=ă (by positivity) wr;let aS:ℕ→ℝ:=fun d=>((μ d:ℤ):ℝ)*((d:ℝ)/(á d:ℝ))*(∑m∈D.filter (fun m=>m≤z/d∧û m d),(1:ℝ)/(á m:ℝ))/G;have vj:aS 1=1:=by simp only[aS,pT,Int.cast_one,bC,Nat.totient_one,div_one,Ř,Nat.div_one,Nat.coprime_one_right_eq_true,and_true];have ot:D.filter (fun m=>m≤z)=D:=Finset.filter_true_of_mem fun m hm=>(Ä.mp (Å.mp hm).1).2;rw[ot];exact qW fw.ne'
 have kQ:∀d∈D,|aS d|≤1:=by
  intro d hd;simp only[D,Å,Ä]at hd;have uY:(0:ℝ)<(á d:ℝ):=by exact_mod_cast cw.2 hd.1.1
  have qb:|((μ d:ℤ):ℝ)|≤1:=by
   have:|μ d|≤1:=by rw[bK hd.2];simp
   exact_mod_cast this
  have lB:((d:ℝ)/(á d:ℝ))*(∑m∈D.filter (fun m=>m≤z/d∧û m d),(1:ℝ)/(á m:ℝ))≤G:=by
   rw[bm d hd.1.1 hd.2,Ĵ];set S:=d.divisors×ˢD.filter (fun m=>m≤z/d∧û m d);let f:ℕ×ℕ→ℕ:=fun am=>am.1*am.2;have sR:Bx f (S:iq (ℕ×ℕ)):=by
    intro iX kd jX lS dY;simp only[S,cH,cG,Β,D,Å]at kd lS;have rA:bB (iX.1*iX.2) d=iX.1:=by have ck:û iX.2 d:=kd.2.2.2;rw[ck.gcd_mul_right_cancel,r2 kd.1.1]
    have CX:bB (jX.1*jX.2) d=jX.1:=by have ck:û jX.2 d:=lS.2.2.2;rw[ck.gcd_mul_right_cancel,r2 lS.1.1]
    have rM:iX.1=jX.1:=by rw[←rA,←CX];exact eV (fun t=>bB t d) dY
    have cl:0< iX.1:=av kd.1.1 hd.1.1;have f0:iX.2=jX.2:=by dsimp only[f]at dY;exact aP cl (rM▸dY)
    exact Prod.ext rM f0
   have kP:S.image f⊆D:=by
    intro n hn;rcases ż.1 hn with⟨am,lT,rfl⟩;simp only[S,cG,Β,D,Å,Ä]at lT⊢;have cl:0<am.1:=av lT.1.1 hd.1.1;have v5:am.1≤d:=ś hd.1.1 lT.1.1;have kb:û am.1 am.2:=(lT.2.2.2.coprime_dvd_right lT.1.1).symm;have v4:ώ am.1:=hd.2.squarefree_of_dvd lT.1.1;refine⟨⟨Ϟ cl lT.2.1.1.1,?_⟩,(Ϻ kb).2 ⟨v4,lT.2.1.2⟩⟩;calc am.1*am.2≤d*(z/d):=Nat.mul_le_mul v5 lT.2.2.1
    _≤z:=de z d
   have kM:∑am∈S,(1:ℝ)/(á am.1:ℝ)*((1:ℝ)/(á am.2:ℝ))=∑n∈S.image f,(1:ℝ)/(á n:ℝ):=by rw[az (fun x hx y hy h=>sR hx hy h)];refine Ç rfl fun am lT=>?_;simp only[S,cG,Β,Å]at lT;have kb:û am.1 am.2:=(lT.2.2.2.coprime_dvd_right lT.1.1).symm;simp only[f,aZ kb];push_cast;ring
   rw[←mi,kM];exact Ô kP (fun _ _ _=>by positivity)
  have gB:0≤((d:ℝ)/(á d:ℝ))*(∑m∈D.filter (fun m=>m≤z/d∧û m d),(1:ℝ)/(á m:ℝ)):=by
   have:0≤∑m∈D.filter (fun m=>m≤z/d∧û m d),(1:ℝ)/(á m:ℝ):=ï fun _ _=>by positivity
   positivity
  simp only[aS];rw[bG,jH,Ÿ,é gB,ĸ fw,Ō fw];calc|((μ d:ℤ):ℝ)| *(((d:ℝ)/(á d:ℝ))*_)≤1*(((d:ℝ)/(á d:ℝ))*_):=æ qb gB
  _=((d:ℝ)/(á d:ℝ))*_:=Ř _
  _≤G:=lB
 have pY:∀r∈D,∑d∈D.filter (fun d=>r∣d),aS d/(d:ℝ)=((μ r:ℤ):ℝ)/(G*(á r:ℝ)):=by
  intro r hr;simp only[D,Å,Ä]at hr;have fr:0<r:=hr.1.1;set Kr:=D.filter (fun k=>k≤z/r∧û k r);have td:∑d∈D.filter (fun d=>r∣d),aS d/(d:ℝ)=∑k∈Kr,aS (r*k)/((r*k:ℕ):ℝ):=by
   refine je (fun d _=>d/r) ?_ ?_ ?_ ?_
   ·intro d hd;simp only[Kr,D,Å,Ä]at hd⊢;have c6:1≤d/r:=bg (ś hd.1.1.1 hd.2) fr;have rx:d/r≤z/r:=Χ hd.1.1.2;have vL:r*(d/r)=d:=đ hd.2;have qB:û (d/r) r:=by rw[Nat.coprime_comm];exact jd (vL.symm▸hd.1.2)
    have vk:ώ (d/r):=hd.1.2.squarefree_of_dvd (gO hd.2);exact⟨⟨⟨c6,rx.trans (ο z r)⟩,vk⟩,rx,qB⟩
   ·intro ġ aW Ĝ ci dY;simp only[Å]at aW ci;rw[←đ aW.2,←đ ci.2,dY]
   ·intro k hk;simp only[Kr,D,Å,Ä]at hk;refine⟨r*k,?_,be k fr⟩;simp only[D,Å,Ä];refine⟨⟨⟨Ϟ fr hk.1.1.1,(aV r hk.2.1).trans (de z r)⟩,(Ϻ hk.2.2.symm).2 ⟨hr.2,hk.1.2⟩⟩,ϓ r k⟩
   ·intro d hd;simp only[Å]at hd;rw[đ hd.2]
  rw[td];have fu:∑k∈Kr,aS (r*k)/((r*k:ℕ):ℝ)=(((μ r:ℤ):ℝ)/(G*(á r:ℝ)))*∑k∈Kr,∑m∈D.filter (fun m=>m≤z/(r*k)∧û m (r*k)),((μ k:ℤ):ℝ)/((á k:ℝ)*(á m:ℝ)):=by
   rw[Õ];refine Ç rfl fun k hk=>?_;simp only[Kr,D,Å,Ä]at hk;have mA:û r k:=hk.2.2.symm;have sm:((r*k:ℕ):ℝ)≠0:=by exact_mod_cast(Ϟ fr hk.1.1.1).ne'
   have p7:(á (r*k):ℝ)=(á r:ℝ)*(á k:ℝ):=by rw[aZ mA];push_cast;ring
   have sC:((μ (r*k):ℤ):ℝ)=((μ r:ℤ):ℝ)*((μ k:ℤ):ℝ):=by rw[pU.map_mul_of_coprime mA];push_cast;ring
   simp only[aS,p7,sC];have nX:(((μ r:ℤ):ℝ)*((μ k:ℤ):ℝ)*(((r*k:ℕ):ℝ)/((á r:ℝ)*(á k:ℝ)))*∑m∈D.filter (fun m=>m≤z/(r*k)∧û m (r*k)),(1:ℝ)/(á m:ℝ))/G/((r*k:ℕ):ℝ)=(((μ r:ℤ):ℝ)/(G*(á r:ℝ)))*∑m∈D.filter (fun m=>m≤z/(r*k)∧û m (r*k)),((μ k:ℤ):ℝ)/((á k:ℝ)*(á m:ℝ)):=by
    have h1:(((μ r:ℤ):ℝ)*((μ k:ℤ):ℝ)*(((r*k:ℕ):ℝ)/((á r:ℝ)*(á k:ℝ)))*∑m∈D.filter (fun m=>m≤z/(r*k)∧û m (r*k)),(1:ℝ)/(á m:ℝ))/G/((r*k:ℕ):ℝ)=((((μ r:ℤ):ℝ)*((μ k:ℤ):ℝ))/(G*(á r:ℝ)*(á k:ℝ)))*∑m∈D.filter (fun m=>m≤z/(r*k)∧û m (r*k)),(1:ℝ)/(á m:ℝ):=by field_simp[sm,fw.ne',(show(á r:ℝ)≠0 by exact_mod_cast(cw.2 fr).ne'),(show(á k:ℝ)≠0 by exact_mod_cast(cw.2 hk.1.1.1).ne')]
    rw[h1,Õ,Õ];refine Ç rfl fun m _=>by ring
   exact nX
  rw[fu];have qr:∑k∈Kr,∑m∈D.filter (fun m=>m≤z/(r*k)∧û m (r*k)),((μ k:ℤ):ℝ)/((á k:ℝ)*(á m:ℝ))=1:=by
   have nS:∑k∈Kr,∑m∈D.filter (fun m=>m≤z/(r*k)∧û m (r*k)),((μ k:ℤ):ℝ)/((á k:ℝ)*(á m:ℝ))=∑n∈Kr,(1/(á n:ℝ))*∑k∈n.divisors,((μ k:ℤ):ℝ):=by
    conv_lhs=>rw[nq]
    conv_rhs=>rw[Ç rfl (fun n _=>Õ n.divisors _ _)];rw[nq]
    refine je (fun km _=>⟨km.1*km.2,km.1⟩) ?_ ?_ ?_ ?_
    ·intro km mw;simp only[Ż,Kr,D,Å,Ä,Β]at mw⊢;have ka:û km.2 km.1:=mw.2.2.2.coprime_dvd_right (jF km.1 r);have qA:û km.2 r:=mw.2.2.2.coprime_dvd_right (ϓ r km.1);have og:km.1*km.2≤z/r:=by
      have h1:km.2≤(z/r)/km.1:=by rw[mh];exact mw.2.2.1
      exact(aV km.1 h1).trans (de (z/r) km.1)
     refine⟨⟨⟨⟨Ϟ mw.1.1.1.1 mw.2.1.1.1,og.trans (ο z r)⟩,(Ϻ ka.symm).2 ⟨mw.1.1.2,mw.2.1.2⟩⟩,og,mw.1.2.2.mul_left qA⟩,ϓ km.1 km.2,(Ϟ mw.1.1.1.1 mw.2.1.1.1).ne'⟩
    ·intro ra oi q_ yr dY;simp only[mK,heq_eq_eq]at dY;rcases dY with⟨ds,ol⟩;simp only[Ż,Kr,D,Å,Ä]at oi;have f0:ra.2=q_.2:=aP oi.1.1.1.1 (ol▸ds);cases ra;cases q_;simp only at ol f0;subst ol;subst f0;rfl
    ·intro nk ju;simp only[Ż,Kr,D,Å,Ä,Β]at ju;have c6:1≤nk.2:=av ju.2.1 ju.1.1.1.1;have j7:1≤nk.1/nk.2:=bg (ś ju.1.1.1.1 ju.2.1) c6;have aX:nk.2*(nk.1/nk.2)=nk.1:=đ ju.2.1;have qC:û nk.2 (nk.1/nk.2):=jd (aX.symm▸ju.1.1.2);refine⟨⟨nk.2,nk.1/nk.2⟩,?_,?_⟩
     ·simp only[Ż,Kr,D,Å,Ä];have mx:nk.2≤nk.1:=ś ju.1.1.1.1 ju.2.1;have u7:nk.1/nk.2≤z/(r*nk.2):=by rw[←mh];exact Χ ju.1.2.1
      refine⟨⟨⟨⟨c6,mx.trans ju.1.1.1.2⟩,ju.1.1.2.squarefree_of_dvd ju.2.1⟩,mx.trans ju.1.2.1,ju.1.2.2.coprime_dvd_left ju.2.1⟩,⟨⟨j7,(ο nk.1 nk.2).trans ju.1.1.1.2⟩,ju.1.1.2.squarefree_of_dvd (gO ju.2.1)⟩,u7,(ju.1.2.2.coprime_dvd_left (gO ju.2.1)).mul_right qC.symm⟩
     ·simp only[aX]
    ·intro km mw;simp only[Ż,Å]at mw;have ka:û km.1 km.2:=(mw.2.2.2.coprime_dvd_right (jF km.1 r)).symm;rw[aZ ka];push_cast;ring
   rw[nS];have tA:1∈Kr:=by simp only[Kr,D,Å,Ä];exact⟨⟨⟨Ο,by omega⟩,z1⟩,bg hr.1.2 fr,Nat.coprime_one_left r⟩
   rw[bR 1];·simp
   ·intro n _ mZ;have qa:∑k∈n.divisors,(μ k:ℤ)=0:=by
     have:=pS;have h:=z3 (eV DFunLike.coe this) n;simp only[pR,pP,Α mZ]at h;have h1:∀x∈n.divisorsAntidiagonal,(μ x.1:ℤ)*((ArithmeticFunction.zeta:ArithmeticFunction ℕ):ArithmeticFunction ℤ) x.2=μ x.1:=by
      intro x hx;have mP:x.2≠0:=by intro h0;have hm:=(jJ.1 hx).1;rw[h0,aa]at hm;exact(jJ.1 hx).2 hm.symm
      rw[pQ,pM,Α mP];simp
     rw[Ç rfl h1,Nat.sum_divisorsAntidiagonal (f:=fun a _=>(μ a:ℤ))]at h;exact h
    have u4:∑k∈n.divisors,((μ k:ℤ):ℝ)=0:=by exact_mod_cast qa
    rw[u4,aa]
   ·intro h;exact absurd tA h
  rw[qr,ł]
 have wc:∑ġ∈D,∑Ĝ∈D,aS ġ*aS Ĝ/(Θ ġ Ĝ:ℝ)=1/G:=by
  have kM:∑ġ∈D,∑Ĝ∈D,aS ġ*aS Ĝ/(Θ ġ Ĝ:ℝ)=∑r∈D,(á r:ℝ)*(∑d∈D.filter (fun d=>r∣d),aS d/(d:ℝ))^2:=by
   have a9:∀ġ∈D,∀Ĝ∈D,aS ġ*aS Ĝ/(Θ ġ Ĝ:ℝ)=∑r∈D,if r∣ġ∧r∣Ĝ then(á r:ℝ)*(aS ġ/(ġ:ℝ))*(aS Ĝ/(Ĝ:ℝ))else 0:=by
    intro ġ aW Ĝ ci;simp only[D,Å,Ä]at aW ci;have sU:0<bB ġ Ĝ:=Nat.gcd_pos_of_pos_left Ĝ aW.1.1;have qk:((bB ġ Ĝ:ℕ):ℝ)*(Θ ġ Ĝ:ℝ)=(ġ:ℝ)*(Ĝ:ℝ):=by exact_mod_cast Nat.gcd_mul_lcm ġ Ĝ
    have nT:(bB ġ Ĝ:ℝ)=∑r∈(bB ġ Ĝ).divisors,(á r:ℝ):=by exact_mod_cast(Nat.sum_totient (bB ġ Ĝ)).symm
    have ar:(bB ġ Ĝ).divisors=D.filter (fun r=>r∣ġ∧r∣Ĝ):=by
     ext r;simp only[Β,D,Å,Ä];constructor;·rintro⟨Ak,-⟩;have ps:r∣ġ:=Ak.trans (eh ġ Ĝ);have p5:r∣Ĝ:=Ak.trans (pD ġ Ĝ);exact⟨⟨⟨av ps aW.1.1,(ś aW.1.1 ps).trans aW.1.2⟩,aW.2.squarefree_of_dvd ps⟩,ps,p5⟩
     ·rintro⟨-,ps,p5⟩;exact⟨Nat.dvd_gcd ps p5,sU.ne'⟩
    rw[←Č,←ar,←Ζ,←Ζ,←nT];have s2:(ġ:ℝ)≠0:=by exact_mod_cast(by omega:ġ≠0)
    have s1:(Ĝ:ℝ)≠0:=by exact_mod_cast(by omega:Ĝ≠0)
    have qj:(Θ ġ Ĝ:ℝ)≠0:=by have:0<Θ ġ Ĝ:=xx aW.1.1 ci.1.1;positivity
    field_simp[s2,s1,qj];calc aS ġ*aS Ĝ*(ġ:ℝ)*(Ĝ:ℝ)=aS ġ*aS Ĝ*((ġ:ℝ)*(Ĝ:ℝ)):=by ring
    _=aS ġ*aS Ĝ*(((bB ġ Ĝ:ℕ):ℝ)*(Θ ġ Ĝ:ℝ)):=by rw[←qk]
    _=aS ġ*aS Ĝ*(Θ ġ Ĝ:ℝ)*((bB ġ Ĝ:ℕ):ℝ):=by ring
   calc∑ġ∈D,∑Ĝ∈D,aS ġ*aS Ĝ/(Θ ġ Ĝ:ℝ)=∑ġ∈D,∑Ĝ∈D,∑r∈D,if r∣ġ∧r∣Ĝ then(á r:ℝ)*(aS ġ/(ġ:ℝ))*(aS Ĝ/(Ĝ:ℝ))else 0:=by refine Ç rfl fun ġ aW=>Ç rfl fun Ĝ ci=>a9 ġ aW Ĝ ci
   _=∑ġ∈D,∑r∈D,∑Ĝ∈D,if r∣ġ∧r∣Ĝ then(á r:ℝ)*(aS ġ/(ġ:ℝ))*(aS Ĝ/(Ĝ:ℝ))else 0:=Ç rfl fun ġ _=>Ē
   _=∑r∈D,∑ġ∈D,∑Ĝ∈D,if r∣ġ∧r∣Ĝ then(á r:ℝ)*(aS ġ/(ġ:ℝ))*(aS Ĝ/(Ĝ:ℝ))else 0:=Ē
   _=∑r∈D,(á r:ℝ)*(∑d∈D.filter (fun d=>r∣d),aS d/(d:ℝ))^2:=by
    refine Ç rfl fun r _=>?_;conv_rhs=>rw[sq,Ĵ,Õ,Č]
    refine Ç rfl fun ġ _=>?_;split_ifs with h1
    ·conv_rhs=>rw[Õ,Č]
     refine Ç rfl fun Ĝ _=>?_;by_cases h2:r∣Ĝ<;>simp[h1,h2];ring
    ·simp[h1]
  rw[kM];calc∑r∈D,(á r:ℝ)*(∑d∈D.filter (fun d=>r∣d),aS d/(d:ℝ))^2=∑r∈D,(á r:ℝ)*(((μ r:ℤ):ℝ)/(G*(á r:ℝ)))^2:=Ç rfl fun r hr=>by rw[pY r hr]
  _=(1/G^2)*∑r∈D,(1:ℝ)/(á r:ℝ):=by
   rw[Õ];refine Ç rfl fun r hr=>?_;simp only[D,Å,Ä]at hr;have sB:((μ r:ℤ):ℝ)^2=1:=by rw[bK hr.2];push_cast;simp[←EI,Ϛ 2]
   have p8:(á r:ℝ)≠0:=by exact_mod_cast(cw.2 hr.1.1).ne'
   rw[dC,sB];field_simp[fw.ne',p8]
  _=(1/G^2)*G:=rfl
  _=1/G:=by field_simp[fw.ne']
 set iZ:=(Â 1 ⌊u+h⌋₊).filter (fun p=>ò p∧u<(p:ℝ));set l9:=iZ.filter (fun p=>p≤z);set jC:=iZ.filter (fun p=>z<p);have kX:(iZ.card:ℝ)=(l9.card:ℝ)+(jC.card:ℝ):=by
  have:iZ.card=l9.card+jC.card:=by
   rw[←ik (kB.2 fun _ _ h1 h2=>by omega)];congr 1;ext p;simp only[l9,jC,Ϥ,Å];constructor
   ·intro hp;by_cases Co:p≤z;·exact Or.inl ⟨hp,Co⟩
    ·exact Or.inr ⟨hp,by omega⟩
   ·rintro(⟨hp,_⟩|⟨hp,_⟩)<;>exact hp
  exact_mod_cast this
 have sj:(l9.card:ℝ)≤(z:ℝ):=by
  have ar:l9⊆Â 1 z:=fun p hp=>by simp only[l9,iZ,Å,Ä]at hp⊢;exact⟨hp.1.1.1,hp.2⟩
  have:=ŀ ar;simpa using(xz.2 this:(l9.card:ℝ)≤((Â 1 z).card:ℝ))
 have sN:(jC.card:ℝ)≤∑n∈Ő ⌊u⌋₊ ⌊u+h⌋₊,(∑d∈D.filter (fun d=>d∣n),aS d)^2:=by
  have ar:jC⊆Ő ⌊u⌋₊ ⌊u+h⌋₊:=by intro p hp;simp only[jC,iZ,Å,Ä,č]at hp⊢;exact⟨wP (by linarith)|>.2 hp.1.2.2,hp.1.1.2⟩
  calc(jC.card:ℝ)=∑_p∈jC,(1:ℝ):=by simp
  _=∑p∈jC,(∑d∈D.filter (fun d=>d∣p),aS d)^2:=by
   refine Ç rfl fun p hp=>?_;simp only[jC,iZ,Å]at hp;have sY:D.filter (fun d=>d∣p)={1}:=by
    ext d;simp only[D,Å,Ä,lo];constructor
    ·rintro⟨⟨⟨_,Ft⟩,_⟩,C8⟩;rcases(Nat.dvd_prime hp.1.2.1).1 C8 with rfl|rfl;·rfl
     ·omega
    ·rintro rfl;exact⟨⟨⟨Ο,by omega⟩,z1⟩,one_dvd p⟩
   rw[sY,ln,vj,gZ]
  _≤∑n∈Ő ⌊u⌋₊ ⌊u+h⌋₊,(∑d∈D.filter (fun d=>d∣n),aS d)^2:=Ô ar (fun _ _ _=>Ú _)
 have j_:∑n∈Ő ⌊u⌋₊ ⌊u+h⌋₊,(∑d∈D.filter (fun d=>d∣n),aS d)^2=∑ġ∈D,∑Ĝ∈D,aS ġ*aS Ĝ*(((Ő ⌊u⌋₊ ⌊u+h⌋₊).filter (fun n=>Θ ġ Ĝ∣n)).card:ℝ):=by
  have h1:∑n∈Ő ⌊u⌋₊ ⌊u+h⌋₊,(∑d∈D.filter (fun d=>d∣n),aS d)^2=∑n∈Ő ⌊u⌋₊ ⌊u+h⌋₊,∑ġ∈D,∑Ĝ∈D,if Θ ġ Ĝ∣n then aS ġ*aS Ĝ else 0:=by
   refine Ç rfl fun n _=>?_;rw[sq,Ĵ,Č];refine Ç rfl fun ġ _=>?_;split_ifs with h1;·rw[Č];refine Ç rfl fun Ĝ _=>?_;by_cases h2:Ĝ∣n<;>simp[h1,h2,Nat.lcm_dvd_iff]
   ·symm;refine Ϯ fun Ĝ _=>?_;rw[Α (fun h3=>h1 ((Nat.dvd_lcm_left ġ Ĝ).trans h3))]
  rw[h1,Ē];refine Ç rfl fun ġ _=>?_;rw[Ē];refine Ç rfl fun Ĝ _=>?_;rw[←Č,Ą,ě];ring
 have m0:∑ġ∈D,∑Ĝ∈D,aS ġ*aS Ĝ*(((Ő ⌊u⌋₊ ⌊u+h⌋₊).filter (fun n=>Θ ġ Ĝ∣n)).card:ℝ)≤h*(1/G)+2*(z:ℝ)^2:=by
  rw[←wc,Õ];have kU:∑ġ∈D,∑Ĝ∈D,aS ġ*aS Ĝ*(((Ő ⌊u⌋₊ ⌊u+h⌋₊).filter (fun n=>Θ ġ Ĝ∣n)).card:ℝ)-∑ġ∈D,h*∑Ĝ∈D,aS ġ*aS Ĝ/(Θ ġ Ĝ:ℝ)≤2*(z:ℝ)^2:=by
   rw[←ĝ];calc∑ġ∈D,(∑Ĝ∈D,aS ġ*aS Ĝ*(((Ő ⌊u⌋₊ ⌊u+h⌋₊).filter (fun n=>Θ ġ Ĝ∣n)).card:ℝ)-h*∑Ĝ∈D,aS ġ*aS Ĝ/(Θ ġ Ĝ:ℝ))=∑ġ∈D,∑Ĝ∈D,aS ġ*aS Ĝ*((((Ő ⌊u⌋₊ ⌊u+h⌋₊).filter (fun n=>Θ ġ Ĝ∣n)).card:ℝ)-h/(Θ ġ Ĝ:ℝ)):=by refine Ç rfl fun ġ _=>?_;rw[Õ,←ĝ];refine Ç rfl fun Ĝ _=>by ring
   _≤∑ġ∈D,∑Ĝ∈D,(2:ℝ):=by
    refine Í fun ġ aW=>Í fun Ĝ ci=>?_;have vh:1≤Θ ġ Ĝ:=xx (Ä.mp (Å.mp aW).1).1 (Ä.mp (Å.mp ci).1).1;have hc:=cr u h (by linarith) dO.le (Θ ġ Ĝ) vh;calc aS ġ*aS Ĝ*((((Ő ⌊u⌋₊ ⌊u+h⌋₊).filter _).card:ℝ)-h/(Θ ġ Ĝ:ℝ))≤|aS ġ*aS Ĝ*((((Ő ⌊u⌋₊ ⌊u+h⌋₊).filter _).card:ℝ)-h/(Θ ġ Ĝ:ℝ))|:=le_abs_self _
    _=|aS ġ| *|aS Ĝ| *|(((Ő ⌊u⌋₊ ⌊u+h⌋₊).filter _).card:ℝ)-h/(Θ ġ Ĝ:ℝ)|:=by rw[Ÿ,Ÿ]
    _≤1*1*2:=by gcongr;exact kQ ġ aW;exact kQ Ĝ ci
    _=2:=by norm_num
   _=2*(D.card:ℝ)^2:=by simp[sq];ring
   _≤2*(z:ℝ)^2:=by
    have Bm:(D.card:ℝ)≤(z:ℝ):=by have:=ŀ (eI ώ (Â 1 z));simpa using(xz.2 this:(D.card:ℝ)≤((Â 1 z).card:ℝ))
    gcongr
  linarith
 have tr:h*(1/G)≤4*h/À h:=by rw[an,ä fw eD];nlinarith
 have nJ:(z:ℝ)^2≤h/À h:=by
  have h1:(z:ℝ)^2≤(h^(1/4:ℝ))^2:=sq_le_sq' (by linarith) uy;have h2:(h^(1/4:ℝ))^2=h^(1/2:ℝ):=by rw[sq,←aj dO];norm_num
  have lG:À h≤h^(1/2:ℝ):=by
   have ha:À (h^(1/4:ℝ))≤h^(1/4:ℝ):=by linarith[Ù (Ę dO (1/4:ℝ))]
   rw[kz dO]at ha;have hb:h^(1/4:ℝ)*h^(1/4:ℝ)=h^(1/2:ℝ):=by rw[←aj dO];norm_num
   nlinarith[Ę dO (1/4:ℝ)]
  have h3:h^(1/2:ℝ)≤h/À h:=by
   rw[Ă eD];have hb:h^(1/2:ℝ)*h^(1/2:ℝ)=h:=by rw[←aj dO];norm_num
   calc h^(1/2:ℝ)*À h≤h^(1/2:ℝ)*h^(1/2:ℝ):=É lG (by positivity)
   _=h:=hb
  linarith
 have nK:(z:ℝ)≤(z:ℝ)^2:=by
  have:(1:ℝ)≤(z:ℝ):=by exact_mod_cast(by omega:1≤z)
  nlinarith
 have wH:4*h/À h=4*(h/À h):=by ring
 have tB:16*h/À h=16*(h/À h):=by ring
 have qs:0≤h/À h:=by positivity
 linarith[kX,sj,sN,j_,m0,tr,nJ,nK,wH,tB,qs]
lemma sol_L23:tF:=by
 refine⟨16,by norm_num,fun u h hu hh=>?_⟩;by_cases tz:h≤256
 ·have eD:0<À h:=Ė (by linarith);have u9:À h≤8:=by
   have h1:À h≤À 256:=Ø (by linarith) tz;have h2:(256:ℝ)=2^8:=by norm_num
   rw[h2,ϊ]at h1;push_cast at h1;linarith[Ù (by norm_num:(0:ℝ)<2)]
  have ar:(Â 1 ⌊u+h⌋₊).filter (fun p=>ò p∧u<(p:ℝ))⊆Ő ⌊u⌋₊ ⌊u+h⌋₊:=by intro p hp;simp only[Å,Ä,č]at hp⊢;exact⟨(wP (by linarith)).2 hp.2.2,hp.1.2⟩
  have ϐ:(((Â 1 ⌊u+h⌋₊).filter (fun p=>ò p∧u<(p:ℝ))).card:ℝ)≤h+1:=by
   have h1:((Â 1 ⌊u+h⌋₊).filter (fun p=>ò p∧u<(p:ℝ))).card≤⌊u+h⌋₊-⌊u⌋₊:=by simpa using ŀ ar
   have h2:(((Â 1 ⌊u+h⌋₊).filter (fun p=>ò p∧u<(p:ℝ))).card:ℝ)≤(⌊u+h⌋₊:ℝ)-(⌊u⌋₊:ℝ):=by rw[←Ϗ (fH (by linarith))];exact_mod_cast h1
   linarith[ĵ (by linarith:0≤u+h),Υ u]
  rw[Ă eD];nlinarith
 ·push_neg at tz;exact dj u h hu tz
end
lemma sol_L04:type_of%@kH:=@kH
lemma sol_L07:type_of%@ew:=@ew
lemma sol_L05:type_of%@dV:=@dV
lemma sol_L06:type_of%@kG:=@kG
lemma sol_L03:type_of%@ga:=@ga
end
theorem OMA.solution : OMA.R_Erdos67_erdos_67_variants_complex_R3_H4_R1.H1 := by
  unfold OMA.R_Erdos67_erdos_67_variants_complex_R3_H4_R1.H1
  refine And.intro sol_L07 ?_
  refine And.intro sol_L23 ?_
  intro n_R05
  intro n_R09
  exact (main_R01 (main_R02 (main_R03 sol_L04 n_R05) (main_R04 sol_L05 (main_R06 sol_L07 n_R09) sol_L06) sol_L03) sol_L02)
