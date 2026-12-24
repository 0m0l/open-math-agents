import OMAReductions.R_Erdos67_erdos_67_variants_complex_R3
import Mathlib
-- Problem: Erdős Problem 67 (the Erdős discrepancy problem), complex variant
-- Reduction Erdos67.erdos_67.variants.complex.R3.H4.R1 of Erdos67.erdos_67.variants.complex.R3.H4
-- Credit: @gearashi
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/c105b9ba5ecb2fb4a274f29894cdea056c3da215 (files named below)
/-!
# The step Erdos67.erdos_67.variants.complex.R3.H4 from 3 parts

The parts are described at `H1` to `H3`. The remaining steps of the argument are proved here.

Most of this file is not new. It repeats accepted files of this repository for Erdős Problem 67 (the Erdős discrepancy
problem), because a proof for one problem cannot import the files of another. With `E` for
`Erdos67.erdos_67.R2.H2.R1.H1` the repeated files are the reductions E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1,
E.R1.H1.R1.H1.R1.H1.R1.H2.R1, E.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1 and the proofs E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.

Changes: merged into one file, one copy of repeated lemmas, unused lemmas dropped, shorter names and layout, named
hypotheses in slow `nlinarith` calls, no private definitions.
-/

namespace OMA.R_Erdos67_erdos_67_variants_complex_R3_H4_R1

section
open Finset (Icc Ioc)
open Real (log exp sqrt)
open Complex (I)
open scoped Classical

/--
* **Mean value theorem for Dirichlet polynomials**: handles the large-`T` range `T > X / 2`.
* Brun–Titchmarsh prime count in short intervals `(u, u + h]`: `#{p prime : u < p ≤ u + h} ≤ C * h / log h` for `u ≥ 2`,
  `h ≥ 2`.
* (assumed for what follows) **MRT Proposition A.3**, the mean-square bound for the Dirichlet polynomial of `1_S f`.
* (assumed for what follows) **Matomäki–Radziwiłł Proposition 1 for `f = 1` on `T ≤ X / 2`**.
* **Matomäki–Radziwiłł–Tao Fourier uniformity in short intervals** (Proposition 2.4 of Tao 2016; Theorem 2.3 of
  Matomäki–Radziwiłł–Tao 2015): non-pretentious `S¹`-valued completely multiplicative functions have small
  logarithmically averaged short-interval exponential sums uniformly in the frequency `α ∈ ℝ`.
-/
def H1 : Prop :=
  (∃C:ℝ,0<C∧∀X T:ℝ,1≤X→1≤T→∀a:ℕ→ ℂ,(∀n:ℕ,‖a n‖≤1)→∫t in (-T)..T,‖∑n∈Icc ⌈X⌉₊ ⌊2*X⌋₊,a n*(n:ℂ)^(-(1+I*t))‖^2≤C*(T/X+1)) ∧
  (∃C:ℝ,0<C∧∀u h:ℝ,2≤u→2≤h→(((Icc 1 ⌊u+h⌋₊).filter (fun p=> Nat.Prime p∧u<(p:ℝ))).card:ℝ)≤C*h/log h) ∧
  ((∃C P₀ X₁:ℝ,0<C∧∀X P₁ Q₁ T:ℝ,X₁≤X→ P₀≤P₁→ log Q₁^(480:ℕ)≤P₁→ P₁≤Q₁→ Q₁≤exp (sqrt (log X))→1≤T→ let S:Set ℕ:={n | X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→(if j=1 then Q₁ else exp ((j:ℝ)^(4*j+2)*log Q₁^j))≤exp (sqrt (log X))→∃p:ℕ,p.Prime∧p ∣ n∧(if j=1 then P₁ else exp ((j:ℝ)^(4*j)*log Q₁^(j-1)*log P₁))≤p∧(p:ℝ)≤(if j=1 then Q₁ else exp ((j:ℝ)^(4*j+2)*log Q₁^j))};∀f:ℕ→ ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀M:ℝ,1≤M→(∀t:ℝ,|t|≤X→ M≤∑p∈(Icc 1 ⌊X⌋₊).filter Nat.Prime,(1-(f p*Complex.exp (-I*t*log (p:ℝ))).re)/(p:ℝ))→∫t in (-T)..T,‖∑n∈Icc ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+I*t))‖^2≤C*(T/(X/Q₁)+1)*(log Q₁^(1/3:ℝ)/P₁^(1/12:ℝ)+exp (-M)*M+1/log X^(1/50:ℝ))) →
  (∃C P₀ X₁:ℝ,0<C∧∀X P₁ Q₁ T:ℝ,X₁≤X→ P₀≤P₁→ log Q₁^(480:ℕ)≤P₁→ P₁≤Q₁→ Q₁≤exp (sqrt (log X))→ log X^(1/15:ℝ)≤T→ T≤X/2→ let S:Set ℕ:={n | X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→(if j=1 then Q₁ else exp ((j:ℝ)^(4*j+2)*log Q₁^j))≤exp (sqrt (log X))→∃p:ℕ,p.Prime∧p ∣ n∧(if j=1 then P₁ else exp ((j:ℝ)^(4*j)*log Q₁^(j-1)*log P₁))≤p∧(p:ℝ)≤(if j=1 then Q₁ else exp ((j:ℝ)^(4*j+2)*log Q₁^j))};∫t in (log X^(1/15:ℝ))..T,‖∑n∈Icc ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=> (1:ℂ)) n*(n:ℂ)^(-(1+I*t))‖^2≤C*(T/(X/Q₁)+1)*(log Q₁^(1/3:ℝ)/P₁^(1/12:ℝ)+1/log X^(1/50:ℝ))) →
  (∀η:ℝ,0<η→∃H₀:ℕ,2≤H₀∧∀H₁:ℕ,H₀≤H₁→∃A:ℝ,1≤A∧∀X:ℕ,A≤(X:ℝ)→∀H∈Icc H₀ H₁,∀z:ℕ→ Metric.sphere (0:ℂ) 1,let g:ℕ→ ℂ:=fun n=> if n=0 then 0 else n.factorization.prod fun p e=> (z p).1^e; (∀(q:ℕ) (χ:DirichletCharacter ℂ q) (t:ℝ),1≤q→(q:ℝ)≤A→|t|≤A*(X:ℝ)→ A<∑p∈(Icc 1 X).filter Nat.Prime,(1-(g p*star (χ (p:ZMod q))*Complex.exp (-I*t*log (p:ℝ))).re)/(p:ℝ))→∀α:ℝ,∑n∈Icc (Nat.sqrt X+1) X,(1/((H:ℝ)*(n:ℝ)))*‖∑j∈Icc 1 H,g (n+j)*Complex.exp (2*Real.pi*I*α*(j:ℂ))‖≤η*log (X:ℝ)))

/--
* **First scale `𝒯_1`**: bounded via Ramaré decomposition + Dirichlet polynomial MVT.
* the exponential sum bound behind the Richert type bound.
* **Exceptional set `𝒰`** (for `f = 1` on `[(log X)^(1/15), T]`).
-/
def H2 : Prop :=
  (∃C P₀ X₁:ℝ,0<C∧∀X P₁ Q₁ T:ℝ,X₁≤X→ P₀≤P₁→ log Q₁^(480:ℕ)≤P₁→ P₁≤Q₁→ Q₁≤exp (sqrt (log X))→1≤T→ T≤X/2→ let Pj:ℕ→ ℝ:=fun j=> if j=1 then P₁ else exp ((j:ℝ)^(4*j)*log Q₁^(j-1)*log P₁); let Qj:ℕ→ ℝ:=fun j=> if j=1 then Q₁ else exp ((j:ℝ)^(4*j+2)*log Q₁^j); let S:Set ℕ:={n | X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→ Qj j≤exp (sqrt (log X))→∃p:ℕ,p.Prime∧p ∣ n∧Pj j≤p∧(p:ℝ)≤Qj j};∀f:ℕ→ ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀T₁:Set ℝ,MeasurableSet T₁→ T₁ ⊆ Set.Icc (-T) T→ let H1s:ℝ:=P₁^(1/12:ℝ)/log Q₁^(1/3:ℝ); let I1:Finset ℕ:=Icc ⌊H1s*log P₁⌋₊ ⌊H1s*log Q₁⌋₊; let T1Set:Set ℝ:={t∈T₁ | ∀v∈I1,‖∑p∈((Icc ⌈max P₁ (exp ((v:ℝ)/H1s))⌉₊ ⌊min Q₁ (exp (((v+1:ℕ):ℝ)/H1s))⌋₊).filter Nat.Prime),f p*(p:ℂ)^(-(1+I*t))‖≤exp (-(1/8:ℝ)*(v:ℝ)/H1s)};∫t in T1Set,‖∑n∈Icc ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+I*t))‖^2≤C*(T/(X/Q₁)+1)*(log Q₁^(1/3:ℝ)/P₁^(1/12:ℝ))) ∧
  (∃c C:ℝ,0<c∧0<C∧∀(τ:ℝ) (N M:ℕ),3≤|τ|→2≤N→ N≤M→ M≤2*N→(N:ℝ)≤|τ|^2→‖∑n∈Ioc N M,(n:ℂ)^(-I*(τ:ℂ))‖≤C*(N:ℝ)*exp (-c*(log (N:ℝ))^3/(log |τ|)^2)) ∧
  (∃C P₀ X₁:ℝ,0<C∧∀X P₁ Q₁ T:ℝ,X₁≤X→ P₀≤P₁→ log Q₁^(480:ℕ)≤P₁→ P₁≤Q₁→ Q₁≤exp (sqrt (log X))→ log X^(1/15:ℝ)≤T→ T≤X/2→ let Pj:ℕ→ ℝ:=fun j=> if j=1 then P₁ else exp ((j:ℝ)^(4*j)*log Q₁^(j-1)*log P₁); let Qj:ℕ→ ℝ:=fun j=> if j=1 then Q₁ else exp ((j:ℝ)^(4*j+2)*log Q₁^j); let Jset:Finset ℕ:=(Icc 1 ⌊sqrt (log X)⌋₊).filter (fun j=> Qj j≤exp (sqrt (log X))); let S:Set ℕ:={n | X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→ Qj j≤exp (sqrt (log X))→∃p:ℕ,p.Prime∧p ∣ n∧Pj j≤p∧(p:ℝ)≤Qj j}; let T₁:Set ℝ:=Set.Icc (log X^(1/15:ℝ)) T; let isSmall:ℕ→ ℝ→ Prop:=fun j t=> let Hj:ℝ:=(j:ℝ)^2*P₁^(1/12:ℝ)/log Q₁^(1/3:ℝ); let αj:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));∀v∈Icc ⌊Hj*log (Pj j)⌋₊ ⌊Hj*log (Qj j)⌋₊,‖∑p∈((Icc ⌈max (Pj j) (exp ((v:ℝ)/Hj))⌉₊ ⌊min (Qj j) (exp (((v+1:ℕ):ℝ)/Hj))⌋₊).filter Nat.Prime),(1:ℂ)*(p:ℂ)^(-(1+I*t))‖≤exp (-αj*(v:ℝ)/Hj);∫t in {t∈T₁ | ∀j∈Jset,¬ isSmall j t},‖∑n∈Icc ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=> (1:ℂ)) n*(n:ℂ)^(-(1+I*t))‖^2≤C*(T/(X/Q₁)+1)*(1/log X^(1/50:ℝ)))

/--
* (assumed for what follows) Brun–Titchmarsh prime count in short intervals `(u, u + h]`: `#{p prime : u < p ≤ u + h} ≤
  C * h / log h` for `u ≥ 2`, `h ≥ 2`.
* **Near-peak pointwise bound (`T₀`)**: when `M₀ < (1/8) log log X` and `|t - t₁| ≤ (log X)^(1/16)`, `|F(1 + it)| ≪
  exp(-M₀ / 2) / (1 + |t - t₁|) + (log X)^(-1/16)`.
-/
def H3 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ u h : ℝ, 2 ≤ u → 2 ≤ h → (((Icc 1 ⌊u + h⌋₊).filter (fun p => Nat.Prime p ∧ u < (p : ℝ))).card : ℝ) ≤ C * h / log h) →
  (∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ : ℝ, X₁ ≤ X → P₀ ≤ P₁ → log Q₁ ^ (480 : ℕ) ≤ P₁ → P₁ ≤ Q₁ → Q₁ ≤ exp (sqrt (log X)) → let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j → (if j = 1 then Q₁ else exp ((j : ℝ) ^ (4 * j + 2) * log Q₁ ^ j)) ≤ exp (sqrt (log X)) → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then P₁ else exp ((j : ℝ) ^ (4 * j) * log Q₁ ^ (j - 1) * log P₁)) ≤ p ∧ (p : ℝ) ≤ (if j = 1 then Q₁ else exp ((j : ℝ) ^ (4 * j + 2) * log Q₁ ^ j))}; ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) → ∀ t₁ : ℝ, |t₁| ≤ X → let M₀ : ℝ := ∑ p ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 - (f p * Complex.exp (-I * t₁ * log (p : ℝ))).re) / (p : ℝ); M₀ < (1 / 8 : ℝ) * log (log X) → (∀ t : ℝ, |t| ≤ X → M₀ ≤ ∑ p ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 - (f p * Complex.exp (-I * t * log (p : ℝ))).re) / (p : ℝ)) → ∀ t : ℝ, |t| ≤ X / 2 → |t - t₁| ≤ log X ^ (1 / 16 : ℝ) → ‖∑ n ∈ Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + I * t))‖ ≤ C * (exp (-M₀ / 2) / (1 + |t - t₁|) + 1 / log X ^ (1 / 16 : ℝ)))

end

section
open Complex renaming I→Æ,cpow_def_of_ne_zero→ſ,exp_add→ŵ,exp→Ï,log→f9,norm_exp_ofReal_mul_I→ĳ,norm_natCast→Ā,norm_real→ş,ofReal_exp→ϱ,real_smul→c6,re→ g6
open Continuous renaming continuousOn→la,div_const→k',div→aE,fourierInv_fourier_eq→k_,inv₀→cd,mul→Ź,pow→aD,smul→k9,sub→k8
open ContinuousAt renaming continuousWithinAt→jx,div→jw
open ContinuousOn renaming integrableOn_Icc→jv
open Filter.Eventually renaming of_forall→Ñ
open Fin renaming sum_univ_eq_sum_range→bS
open Finset renaming Icc→Ä,card_image_le→Ϝ,card_le_card→ĕ,card_pos→eW,card_union_le→cl,induction_on→cP,le_max'→e5,le_sup→fQ,max'_mem→eV,measurableSet_biInter→å,mem_Icc→Ã,mem_filter→Â,mem_image→í,mem_insert_of_mem→Χ,mem_insert_self→bR,mem_insert→ħ,mem_product→ϳ,mem_range→ı,mem_sdiff→aC,mem_union→ĝ,mem_univ→σ,min'_le→e3,min'_mem→eU,mul_sum→Ù,notMem_empty→cO,not_nonempty_iff_eq_empty→Ĉ,prod_coe_sort→Ų,prod_congr→Ł,prod_insert→ŕ,prod_le_prod→ž,prod_pos→ċ,range→Ì,single_le_sum→ck,sum_add_distrib→ě,sum_apply'→ao,sum_coe_sort→cN,sum_comm→Ĺ,sum_congr→Ç,sum_const→ů,sum_div→e0,sum_empty→ŉ,sum_eq_single→ϛ,sum_eq_zero→ķ,sum_fiberwise_of_maps_to→Ũ,sum_filter→Ţ,sum_image→ň,sum_insert→ŀ,sum_le_sum_of_subset_of_nonneg→è,sum_le_sum→Ë,sum_mul→İ,sum_nonneg→š,sum_product'→cM,sum_range_succ'→bQ,sum_subset→Š,sum_union→dE,univ→Ē
open Finsupp renaming add_apply→an,single_apply→ú
open Fintype renaming prod_sum→du
open Function renaming onFun→dD
open MeasureTheory renaming IntegrableOn→Ü,Integrable→ρ,integrable_finset_sum→am,integral_Icc_eq_integral_Ioc→á,integral_add→ű,integral_biUnion_finset→δ,integral_const_mul→Ò,integral_finset_sum→Ě,setIntegral_congr_fun→ł,setIntegral_const→ja,setIntegral_mono_on→ü,setIntegral_mono_set→Ĕ,setIntegral_nonneg→ϕ,setIntegral_union→œ
open MeasureTheory.Integrable renaming const_mul→k7
open MeasureTheory.Measure renaming integral_comp_mul_left→ay
open MeasureTheory.MeasureSpace renaming volume→Ķ
open MulZeroClass renaming mul_zero→kA
open Nat renaming Prime→ë,add_sub_cancel→Φ,card_Icc→ϔ,cast_mul→i',cast_nonneg→Ŀ,cast_one→aJ,cast_sub→Η,ceil_le→Ö,ceil_pos→ÿ,factorial→Í,factorization_mul→Ϥ,factorization_prod→ϓ,floor_le→Ċ,floor_mono→Υ,lcm→Ń,le_ceil→Ž,le_div_iff_mul_le→c5,le_floor_iff→Ð,le_induction→ς,lt_floor_add_one→Į,mul_div_cancel'→î,mul_div_cancel_left→cj,mul_pos→γ,pos_of_mul_pos_left→ci,pos_of_ne_zero→eT,prime_dvd_prime_iff_eq→ģ,sub_add_cancel→ā,sub_eq_zero_of_le→ϣ,sub_le→ŋ
open Nat.Coprime renaming prod_right→kz
open Real renaming add_one_le_exp→Ý,exp_add→ĉ,exp_le_exp→æ,exp_log→ñ,exp_lt_exp→bd,exp_nat_mul→Đ,exp_neg→τ,exp_one_lt_d9→dC,exp_pos→Î,exp_zero→bP,exp→Á,fourier_real_eq_integral_exp_smul→Ϩ,log_div→ch,log_exp→Ĭ,log_le_log→Ô,log_le_sub_one_of_pos→Þ,log_mul→Ĝ,log_nonneg→Ĩ,log_pow→ī,log→À,norm_of_nonneg→Ĳ,one_le_exp→Ř,one_le_rpow→ō,pi_pos→i_,pi→ó,rpow_add→bO,rpow_def_of_pos→ϧ,rpow_le_rpow_of_exponent_le→Ī,rpow_le_rpow→eS,rpow_mul→bN,rpow_natCast→Ψ,rpow_one→bM,sqrt→é
open Set renaming Icc→ê,InjOn→fP,Ioc→i9,disjoint_left→ŭ,indicator_of_mem→ĭ,indicator_of_notMem→Ą,mem_iUnion→Ŭ,mem_setOf_eq→Ŵ,mem_union→cc,uIcc_of_le→bI,uIcc→mq
open Subtype renaming coe_eta→aI
open _root_ renaming Continuous→þ,Disjoint→fR,Finset→ė,Fin→ţ,HasDerivAt→cL,MeasurableSet→Ă,Set→cg,abs_le→eR,abs_of_nonneg→ŧ,abs_of_pos→bc,abs_sub_comm→bj,add_mul→mo,congrArg→fO,congrFun→fN,continuousAt_const→ g5,continuous_abs→ų,continuous_const→Ø,continuous_finset_sum→ï,continuous_id→Ŧ,dif_pos→mn,div_le_div_iff₀→Ď,div_le_div_of_nonneg_right→ð,div_le_div₀→k6,div_le_iff₀→ē,div_le_one_of_le₀→ö,div_le_self→fM,div_nonneg→ϰ,div_one→hO,div_pos→hN,div_pow→hK,dvd_mul_of_dvd_right→ax,dvd_mul_right→k5,dvd_pow_self→bi,dvd_trans→dB,geom_sum_eq→mJ,if_neg→Ļ,if_pos→bb,integrable_inv_one_add_sq→c4,inv_anti₀→fL,ite_true→cK,le_div_iff₀→ĥ,le_max_left→à,le_max_right→Ú,le_min→ g4,le_of_eq→cJ,le_trans→Ê,lt_div_iff₀→k4,lt_of_lt_of_le→Ó,lt_or_gt_of_ne→cI,map_mul→mm,measurableSet_Icc→Ō,measurableSet_Iic→hF,measurableSet_Ioi→bh,measurableSet_le→Ϣ,measurableSet_lt→i8,measurable_const→ŗ,min_le_right→ml,mul_assoc→dA,mul_comm→Ζ,mul_div_assoc→aN,mul_le_mul_of_nonneg_left→É,mul_le_mul_of_nonneg_right→Õ,mul_le_mul→Œ,mul_left_cancel₀→ba,mul_nonneg→ù,mul_one_div→mI,mul_one→cf,mul_pos→ϯ,mul_pow→eQ,neg_div→eP,norm_add_le→mH,norm_div→fK,norm_inv→cH,norm_mul→Ģ,norm_nonneg→õ,norm_sub_le→mG,norm_sum_le→ő,norm_zero→β,nsmul_eq_mul→Ϯ,one_div_le_one_div_of_le→ß,one_div→eO,one_le_pow₀→ì,one_mul→aB,pow_add→hE,pow_le_pow_left₀→Û,pow_le_pow_right₀→ý,pow_mul→mj,pow_nonneg→ϭ,pow_one→mi,pow_pos→ă,pow_zero→fJ,smul_eq_mul→aw,sq_nonneg→ò,starRingEnd→Ů,sub_nonneg→cG,zero_add→ky,zero_le_one→mF,zero_pow→kx
open intervalIntegral renaming integral_add_adjacent_intervals→f8,integral_comp_neg→f7,integral_comp_sub_right→f6,integral_congr→f5,integral_eq_sub_of_hasDerivAt→f4,integral_of_le→ä,integral_zero→f3
section
open Finset
lemma Ū(I:ė ℕ)(c:ℕ→ℂ)(hI:∀m∈I,0< m):þ (fun t:ℝ=>‖∑m∈I,c m*(m:ℂ)^(-(1+Æ*t))‖^2):=by
 apply aD;apply Continuous.norm;apply ï;intro m hm;apply Ź Ø;have bv:(m:ℂ)≠0:=by exact_mod_cast(hI m hm).ne'
 have:(fun t:ℝ=>(m:ℂ)^(-(1+Æ*t)))=fun t:ℝ=>Ï (f9 m*(-(1+Æ*t))):=by funext t;rw[ſ bv]
 rw[this];fun_prop
end
section
open Finset MeasureTheory Set
lemma ai(X:ℝ)(f:ℕ→ℂ):þ (fun t:ℝ=>∑p∈(Ä 1 ⌊X⌋₊).filter ë,(1-(f p*Ï (-Æ*t*À (p:ℝ))).re)/(p:ℝ)):=by apply ï;intro p _;apply k';apply k8 Ø;apply Complex.continuous_re.comp;apply Ź Ø;fun_prop
lemma ť(ô L:ℝ)(hL:0≤L):∫t in ê (ô-L) (ô+L),1/(1+|t-ô|)^2≤2:=by
 rw[á,←ä (by linarith)];have gf:∫t in(ô-L)..(ô+L),(1:ℝ)/(1+|t-ô|)^2=∫u in(-L)..L,(1:ℝ)/(1+|u|)^2:=by have h1:=f6 (fun u:ℝ=>(1:ℝ)/(1+|u|)^2) ô (a:=ô-L) (b:=ô+L);simpa only[sub_sub_cancel_left,add_sub_cancel_left]using h1
 rw[gf];have fW:þ (fun u:ℝ=>(1:ℝ)/(1+|u|)^2):=by
  apply aE Ø;·exact(Ø.add ų).pow 2
  ·intro u;positivity
 rw[←f8 (fW.intervalIntegrable (-L) 0) (fW.intervalIntegrable 0 L)];have iu:∫u in(-L)..(0:ℝ),(1:ℝ)/(1+|u|)^2=∫u in(0:ℝ)..L,(1:ℝ)/(1+|u|)^2:=by have h1:=f7 (f:=fun u:ℝ=>(1:ℝ)/(1+|u|)^2) (a:=-L) (b:=0);simpa only[abs_neg,neg_neg,neg_zero]using h1
 rw[iu];have fg:∫u in(0:ℝ)..L,(1:ℝ)/(1+|u|)^2=∫u in(0:ℝ)..L,(1:ℝ)/(1+u)^2:=by refine f5 fun u hu=>?_;rw[bI hL]at hu;rw[ŧ hu.1]
 rw[fg];have gK:∀u∈mq (0:ℝ) L,cL (fun x:ℝ=>-(1:ℝ)/(1+x)) ((1:ℝ)/(1+u)^2) u:=by
  intro u hu;rw[bI hL]at hu;have jc:(1:ℝ)+u≠0:=by linarith[hu.1]
  have h1:cL (fun x:ℝ=>(1:ℝ)+x) 1 u:=(hasDerivAt_id u).const_add 1;have h2:cL (fun x:ℝ=>((1:ℝ)+x)⁻¹) (-1/(1+u)^2) u:=h1.inv jc;have h3:cL (fun x:ℝ=>-(((1:ℝ)+x)⁻¹)) (-(-1/(1+u)^2)) u:=h2.neg;have lM:(fun x:ℝ=>-(1:ℝ)/(1+x))=fun x=>-(((1:ℝ)+x)⁻¹):=by funext x;ring
  have jC:-(-1/(1+u)^2)=(1:ℝ)/(1+u)^2:=by ring
  rwa[lM,←jC]
 have gL:ContinuousOn (fun u:ℝ=>(1:ℝ)/(1+u)^2) (mq 0 L):=by
  intro u hu;rw[bI hL]at hu;have jc:(0:ℝ)<1+u:=by linarith[hu.1]
  exact jx (by
   apply jw g5;·exact(g5.add continuousAt_id).pow 2
   ·positivity)
 have j7:=f4 gK (gL.intervalIntegrable);rw[j7];have mD:0<1+L:=by linarith
 have lC:(-(1:ℝ)/(1+L))-(-(1:ℝ)/(1+0))≤1:=by
  have:(0:ℝ)<1/(1+L):=by positivity
  linarith[show-(1:ℝ)/(1+L)- -(1:ℝ)/(1+0)=1-1/(1+L)by ring]
 linarith
lemma ř(f:ℕ→ℂ)(a b:ℕ):þ (fun t:ℝ=>‖∑p∈(Ä a b).filter ë,f p*(p:ℂ)^(-(1+Æ*t))‖):=by
 apply Continuous.norm;apply ï;intro p hp;apply Ź Ø;have ls:(p:ℂ)≠0:=by exact_mod_cast(Â.1 hp).2.pos.ne'
 have:(fun t:ℝ=>(p:ℂ)^(-(1+Æ*t)))=fun t:ℝ=>Ï (f9 p*(-(1+Æ*t))):=by funext t;rw[ſ ls]
 rw[this];fun_prop
lemma ĺ(s:ė ℕ)(hs:∀j∈s,2≤j):∑j∈s,(1:ℝ)/(j:ℝ)^2≤1:=by
 by_cases Ϲ:s.Nonempty
 ·set M:=s.max' Ϲ;have Ľ:s⊆Ä 2 M:=fun j hj=>Ã.2 ⟨hs j hj,e5 s j hj⟩;calc∑j∈s,(1:ℝ)/(j:ℝ)^2≤∑j∈Ä 2 M,(1:ℝ)/(j:ℝ)^2:=è Ľ fun _ _ _=>by positivity
  _≤∑j∈Ä 2 M,(1/((j-1:ℕ):ℝ)-1/(j:ℝ)):=by
   refine Ë fun j hj=>?_;rw[Ã]at hj;have jl:(0:ℝ)<(j-1:ℕ):=by exact_mod_cast(by omega:0<j-1)
   have mz:(0:ℝ)<j:=by exact_mod_cast(by omega:0<j)
   have ϵ:(1:ℝ)/((j-1:ℕ):ℝ)-1/(j:ℝ)=1/(((j-1:ℕ):ℝ)*(j:ℝ)):=by
    have h1:((j-1:ℕ):ℝ)+1=(j:ℝ):=by exact_mod_cast ā (by omega:1≤j)
    field_simp;linarith
   rw[ϵ];refine ß (by positivity) ?_;have ϲ:((j-1:ℕ):ℝ)≤(j:ℝ):=by exact_mod_cast ŋ j 1
   nlinarith
  _≤1:=by
   have l9:2≤M:=hs M (eV s Ϲ);have e':∀M':ℕ,2≤M'→∑j∈Ä 2 M',(1/((j-1:ℕ):ℝ)-1/(j:ℝ))=1-1/(M':ℝ):=by
    intro M' l_;induction M',l_ using ς with
    |base=>norm_num
    |succ k hk ih=>
     have eG:Ä 2 (k+1)=insert (k+1) (Ä 2 k):=by ext x;simp only[Ã,ħ];omega
     rw[eG,ŀ (by simp),ih,Φ];ring
   rw[e' M l9];have:(0:ℝ)≤1/(M:ℝ):=by positivity
   linarith
 ·rw[Ĉ.1 Ϲ];norm_num
end
section
open MeasureTheory Set Complex
open scoped FourierTransform
lemma aP(c:ℝ):(1:ℂ)+c*I≠0:=by intro h;have:=fO g6 h;simp at this
lemma aO(c:ℝ):(1:ℂ)-c*I≠0:=by intro h;have:=fO g6 h;simp at this
lemma aA:þ (fun x:ℝ=>((Á (-|x|):ℝ):ℂ)):=by fun_prop
lemma a8(x:ℝ)(hx:0<x):(fun x:ℝ=>((Á (-|x|):ℝ):ℂ)) x=Ï ((-1:ℂ)*x):=by simp[bc hx,ϱ]
lemma a9(x:ℝ)(hx:x≤0):(fun x:ℝ=>((Á (-|x|):ℝ):ℂ)) x=Ï ((1:ℂ)*x):=by simp[abs_of_nonpos hx,ϱ]
lemma Κ:ρ (fun x:ℝ=>((Á (-|x|):ℝ):ℂ)):=by
 have h1:Ü (fun x:ℝ=>((Á (-|x|):ℝ):ℂ)) (Ioi 0):=by have:=integrableOn_exp_mul_complex_Ioi (a:=-1) (by simp) 0;exact this.congr_fun (fun x hx=>(a8 x hx).symm) bh
 have h2:Ü (fun x:ℝ=>((Á (-|x|):ℝ):ℂ)) (Iic 0):=by have:=integrableOn_exp_mul_complex_Iic (a:=1) (by simp) 0;exact this.congr_fun (fun x hx=>(a9 x hx).symm) hF
 have:=h2.union h1;rwa[Iic_union_Ioi,integrableOn_univ]at this
lemma Ϗ(ξ:ℝ):𝓕 (fun x:ℝ=>((Á (-|x|):ℝ):ℂ)) ξ=((2/(1+(2*ó*ξ)^2):ℝ):ℂ):=by
 rw[Ϩ];set g:ℝ→ℂ:=fun v=>Ï (↑(-2*ó*v*ξ)*Æ)•(fun x:ℝ=>((Á (-|x|):ℝ):ℂ)) v with hg;have gI:ρ g:=by
  refine Κ.norm.mono' ?_ (Ñ fun v=>?_);·exact(k9 (by fun_prop:þ fun v:ℝ=>Ï (↑(-2*ó*v*ξ)*Æ)) aA).aestronglyMeasurable
  ·simp only[hg,aw,Ģ];rw[ĳ,aB]
 rw[←integral_add_compl (bh (a:=(0:ℝ))) gI,compl_Ioi];set c:ℝ:=2*ó*ξ with hc;have e1:∫v in Ioi (0:ℝ),g v=∫v in Ioi (0:ℝ),Ï ((-1-c*I)*v):=by refine ł bh fun v hv=>?_;simp only[hg,aw,a8 v hv,←ŵ];congr 1;rw[hc];push_cast;ring
 have e2:∫v in Iic (0:ℝ),g v=∫v in Iic (0:ℝ),Ï ((1-c*I)*v):=by refine ł hF fun v hv=>?_;simp only[hg,aw,a9 v hv,←ŵ];congr 1;rw[hc];push_cast;ring
 rw[e1,e2,integral_exp_mul_complex_Ioi (by simp) 0,integral_exp_mul_complex_Iic (by simp) 0];have h1:=aP c;have h2:=aO c;have h3:(-1:ℂ)-c*I≠0:=by intro h;apply h1;linear_combination-h
 have kf:((1+c^2:ℝ):ℂ)≠0:=by exact_mod_cast(by positivity:(1+c^2:ℝ)≠0)
 have kM:(1:ℂ)+(c:ℂ)^2≠0:=by exact_mod_cast kf
 have lV:((2/(1+c^2):ℝ):ℂ)=2/(1+(c:ℂ)^2):=by push_cast;ring
 rw[lV];simp only[Complex.ofReal_zero,kA,Complex.exp_zero];field_simp;linear_combination(-2*(c:ℂ)^2)*Complex.I_sq
lemma Ε:ρ (𝓕 (fun x:ℝ=>((Á (-|x|):ℝ):ℂ))):=by
 have h:ρ fun ξ:ℝ=>((2*(1+(2*ó*ξ)^2)⁻¹:ℝ):ℂ):=by have:=(c4.comp_mul_left' (by positivity:(2*ó)≠0));exact(this.const_mul 2).ofReal
 refine h.congr (Ñ fun ξ=>?_);rw[Ϗ];push_cast;ring
lemma ϡ(x:ℝ):∫t:ℝ,Ï (↑(t*x)*I)*((1+t^2:ℝ):ℂ)⁻¹=ó*Á (-|x|):=by
 have ϟ:=fN (k_ aA Κ Ε) x;rw[Real.fourierInv_eq_fourier_neg,Ϩ]at ϟ;simp only[Ϗ,aw]at ϟ;set G:ℝ→ℂ:=fun t=>Ï (↑(t*x)*I)*((1+t^2:ℝ):ℂ)⁻¹with hG;have Ľ:(fun v:ℝ=>Ï (↑(-2*ó*v*-x)*I)*((2/(1+(2*ó*v)^2):ℝ):ℂ))=fun v=>2*G (2*ó*v):=by funext v;simp only[hG];push_cast;ring_nf
 rw[Ľ,Ò,ay G (2*ó)]at ϟ;have jR:0<ó:=i_;rw[bc (inv_pos.2 (by positivity:(0:ℝ)<2*ó))]at ϟ;rw[c6]at ϟ;have Ϲ:((2*ó)⁻¹:ℝ)≠0:=by positivity
 have:(2:ℂ)*(((2*ó)⁻¹:ℝ):ℂ)=((ó:ℝ):ℂ)⁻¹:=by push_cast;field_simp
 calc∫t,G t=(ó:ℂ)*(2*((((2*ó)⁻¹:ℝ):ℂ)*∫t,G t)):=by rw[←dA,←dA,dA (ó:ℂ),this,mul_inv_cancel₀ (by exact_mod_cast jR.ne'),aB]
 _=_:=by rw[ϟ]
end
section
open MeasureTheory Set Complex Finset
open scoped FourierTransform
lemma Γ(T x:ℝ)(hT:0<T):∫t:ℝ,Ï (↑(t*x)*I)*((1+(t/T)^2:ℝ):ℂ)⁻¹=(T:ℂ)*ó*Á (-(T*|x|)):=by
 have Ľ:=ay (fun u:ℝ=>Ï (↑(u*(T*x))*I)*((1+u^2:ℝ):ℂ)⁻¹) T⁻¹;have h7:(fun t:ℝ=>Ï (↑(T⁻¹*t*(T*x))*I)*((1+(T⁻¹*t)^2:ℝ):ℂ)⁻¹)=fun t:ℝ=>Ï (↑(t*x)*I)*((1+(t/T)^2:ℝ):ℂ)⁻¹:=by
  funext t;have h1:T⁻¹*t*(T*x)=t*x:=by field_simp
  have h2:T⁻¹*t=t/T:=by ring
  rw[h1,h2]
 rw[h7]at Ľ;rw[Ľ,inv_inv,bc hT,ϡ (T*x),abs_mul,bc hT,c6];push_cast;ring
lemma û(m:ℕ)(hm:0< m)(t:ℝ):(m:ℂ)^(-(1+Æ*t))=(m:ℂ)⁻¹*Ï (↑(-(t*À m))*I):=by
 have bv:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
 have kJ:(0:ℝ)< m:=by exact_mod_cast hm
 rw[ſ bv,←Complex.ofReal_natCast,←Complex.ofReal_log kJ.le];have he:(À m:ℂ)*-(1+Æ*t)=(-(À m:ℝ):ℂ)+↑(-(t*À m))*I:=by push_cast;ring
 rw[he,ŵ,←Complex.ofReal_neg,←ϱ,τ,ñ kJ,Complex.ofReal_inv]
lemma av(α:ℝ)(kC:0<α)(N:ℕ):∑k∈Ì N,Á (-(α*k))≤1+1/α:=by
 have fS:0≤Á (-α):=(Î _).le;have h8:Á (-α)<1:=by rw[Real.exp_lt_one_iff];linarith
 have ψ:∀k∈Ì N,Á (-(α*k))=(Á (-α))^k:=by intro k _;rw[←Đ];congr 1;ring
 rw[Ç rfl ψ,mJ h8.ne];have lu:(Á (-α))^N-1≥-1:=by have:0≤(Á (-α))^N:=ϭ fS N;linarith
 have iM:0<1-Á (-α):=by linarith
 have ϲ:((Á (-α))^N-1)/(Á (-α)-1)≤1/(1-Á (-α)):=by
  have Ω:((Á (-α))^N-1)/(Á (-α)-1)=(1-(Á (-α))^N)/(1-Á (-α)):=by rw[←neg_div_neg_eq];congr 1<;>ring
  rw[Ω];have:0≤(Á (-α))^N:=ϭ fS N;gcongr;linarith
 refine ϲ.trans ?_;have gJ:1+α≤Á α:=by linarith[Ý α]
 have ϟ:Á (-α)≤1/(1+α):=by rw[τ,eO];exact fL (by positivity) gJ
 have i7:α/(1+α)≤1-Á (-α):=by
  have:1-1/(1+α)=α/(1+α):=by field_simp;ring
  linarith
 calc 1/(1-Á (-α))≤1/(α/(1+α)):=ß (by positivity) i7
 _=1+1/α:=by field_simp;ring
lemma Ϡ(I:ė ℕ)(m:ℕ)(α:ℝ)(kC:0<α):∑n∈I,Á (-(α*|(n:ℝ)-m|))≤2*(1+1/α):=by
 set I1:=I.filter (fun n=>m≤n);set I2:=I.filter (fun n=>n< m);have ei:fR I1 I2:=Finset.disjoint_filter.2 fun _ _ h1 h2=>not_lt.2 h1 h2;have ϩ:I=I1∪I2:=by
  ext n;simp only[I1,I2,ĝ,Â];constructor;·intro hn;rcases le_or_gt m n with h|h;exact Or.inl ⟨hn,h⟩;exact Or.inr ⟨hn,h⟩
  ·rintro(⟨hn,_⟩|⟨hn,_⟩)<;>exact hn
 rw[ϩ,dE ei];set N:=(I.sup id)+m+1;have h1:∑n∈I1,Á (-(α*|(n:ℝ)-m|))≤∑k∈Ì N,Á (-(α*k)):=by
  refine Ê ?_ (è (s:=I1.image (fun n:ℕ=>n-m)) (t:=Ì N) (f:=fun k:ℕ=>Á (-(α*(k:ℝ)))) ?_ (fun _ _ _=>(Î _).le))
  ·rw[ň]
   ·refine cJ (Ç rfl fun n hn=>?_);have gt:m≤n:=(Â.1 hn).2;have jW:(m:ℝ)≤n:=by exact_mod_cast gt
    rw[ŧ (cG.2 jW),Η gt]
   ·intro a ha b hb bL;dsimp only at bL;have l5:m≤a:=(Â.1 ha).2;have l1:m≤b:=(Â.1 hb).2;omega
  ·intro k hk;rcases í.1 hk with⟨n,hn,rfl⟩;rw[ı];have lx:n∈I:=(Â.1 hn).1;have ϲ:n≤I.sup id:=fQ (f:=id) lx;omega
 have h2:∑n∈I2,Á (-(α*|(n:ℝ)-m|))≤∑k∈Ì N,Á (-(α*k)):=by
  refine Ê ?_ (è (s:=I2.image (fun n:ℕ=>m-n)) (t:=Ì N) (f:=fun k:ℕ=>Á (-(α*(k:ℝ)))) ?_ (fun _ _ _=>(Î _).le))
  ·rw[ň]
   ·refine cJ (Ç rfl fun n hn=>?_);have kH:n< m:=(Â.1 hn).2;have jV:(n:ℝ)≤ m:=by exact_mod_cast kH.le
    rw[bj,ŧ (cG.2 jV),Η kH.le]
   ·intro a ha b hb bL;dsimp only at bL;have l5:a< m:=(Â.1 ha).2;have l1:b< m:=(Â.1 hb).2;omega
  ·intro k hk;rcases í.1 hk with⟨n,hn,rfl⟩;rw[ı];omega
 linarith[av α kC N]
lemma aG{A B:ℝ}(hA:0<A)(hB:0<B){m n:ℕ}(gv:A≤ m)(gu:(m:ℝ)≤B)(ji:A≤n)(jh:(n:ℝ)≤B):|(n:ℝ)-m|/B≤|À n-À m|:=by
 wlog gt:(m:ℝ)≤n generalizing m n;·push_neg at gt;have:=this ji jh gv gu gt.le;rwa[bj (m:ℝ) n,bj (À m) (À n)]at this
 rw[ŧ (cG.2 gt)];have bv:(0:ℝ)< m:=by linarith
 have jj:(0:ℝ)<n:=by linarith
 have fm:À m≤À n:=Ô bv gt;rw[ŧ (cG.2 fm)];have h1:((n:ℝ)-m)/(n:ℝ)≤À ((n:ℝ)/m):=by
  have ϟ:=Þ (show 0<(m:ℝ)/n by positivity);have iu:-À ((m:ℝ)/n)=À ((n:ℝ)/m):=by rw[ch bv.ne' jj.ne',ch jj.ne' bv.ne'];ring
  have Ľ:1-(m:ℝ)/n=((n:ℝ)-m)/n:=by field_simp
  linarith
 rw[ch jj.ne' bv.ne']at h1;calc((n:ℝ)-m)/B≤((n:ℝ)-m)/(n:ℝ):=by gcongr
 _≤À n-À m:=h1
lemma θ(J:ė ℕ)(A B T:ℝ)(hA:0<A)(hB:0<B)(hT:0<T)(hI:∀m∈J,A≤(m:ℝ)∧(m:ℝ)≤B)(c:ℕ→ℂ):∫t in(-T)..T,‖∑n∈J,c n*(n:ℂ)^(-(1+Æ*t))‖^2≤16*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by
 have ah:∀m∈J,0< m:=fun m hm=>by have:(0:ℝ)< m:=Ó hA (hI m hm).1;exact_mod_cast this
 set D:ℝ→ℂ:=fun t=>∑n∈J,c n*(n:ℂ)^(-(1+Æ*t))with kY;set w:ℝ→ℝ:=fun t=>(1+(t/T)^2)⁻¹with dK;have cQ:∀t,0≤w t:=fun t=>by positivity
 have hQ:∀t∈i9 (-T) T,(1:ℝ)/2≤w t:=by
  intro t ht;have mr:(t/T)^2≤1:=by
   have:|t/T|≤1:=by rw[abs_div,bc hT,div_le_one hT,eR];exact⟨ht.1.le,ht.2⟩
   nlinarith only[sq_abs (t/T),abs_nonneg (t/T),this]
  rw[dK,eO];exact fL (by positivity) (by linarith)
 have c3:þ D:=by apply ï;intro m hm;apply Ź Ø;have:(fun t:ℝ=>(m:ℂ)^(-(1+Æ*t)))=fun t=>(m:ℂ)⁻¹*Ï (↑(-(t*À m))*Æ):=funext (û m (ah m hm));rw[this];fun_prop
 set kw:ℝ:=∑n∈J,‖c n‖/(n:ℝ);have i3:∀t:ℝ,‖D t‖≤kw:=fun t=>by
  calc‖D t‖≤∑n∈J,‖c n*(n:ℂ)^(-(1+Æ*t))‖:=ő _ _
  _=kw:=by refine Ç rfl fun n hn=>?_;rw[û n (ah n hn),Ģ,Ģ,ĳ,cf,cH,Ā,div_eq_mul_inv]
 have e7:þ w:=cd (Ø.add ((Ŧ.div_const T).pow 2)) (fun t=>by positivity);have dL:ρ w:=by simpa[dK,div_eq_inv_mul]using c4.comp_mul_left' (inv_ne_zero hT.ne')
 have cR:ρ (fun t=>w t*‖D t‖^2):=by refine(dL.const_mul (kw^2)).mono' ((e7.mul (c3.norm.pow 2)).aestronglyMeasurable) (Ñ fun t=>?_);rw[Ĳ (ù (cQ t) (ò _)),Ζ (w t)];exact Õ (Û (õ _) (i3 t) 2) (cQ t)
 have cq:∫t in(-T)..T,‖D t‖^2≤2*∫t:ℝ,w t*‖D t‖^2:=by
  rw[ä (by linarith)];have h1:∫t in i9 (-T) T,‖D t‖^2≤∫t in i9 (-T) T,2*(w t*‖D t‖^2):=by refine ü ((c3.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ((cR.const_mul 2).integrableOn) measurableSet_Ioc fun t ht=>?_;have:=hQ t ht;nlinarith only[ò ‖D t‖,this]
  rw[Ò]at h1;refine h1.trans (É ?_ (by norm_num));exact setIntegral_le_integral cR (Ñ fun t=>ù (cQ t) (ò _))
 have fx:((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)=∑m∈J,∑n∈J,(c m*(m:ℂ)⁻¹*(Ů ℂ (c n)*(n:ℂ)⁻¹))*((T:ℂ)*ó*Á (-(T*|À n-À m|))):=by
  have jU:((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)=∫t:ℝ,((w t*‖D t‖^2:ℝ):ℂ):=(integral_ofReal (f:=fun t=>w t*‖D t‖^2)).symm;rw[jU];have jP:∀t:ℝ,((w t*‖D t‖^2:ℝ):ℂ)=∑m∈J,∑n∈J,(c m*(m:ℂ)⁻¹*(Ů ℂ (c n)*(n:ℂ)⁻¹))*(Ï (↑(t*(À n-À m))*Æ)*((1+(t/T)^2:ℝ):ℂ)⁻¹):=by
   intro t;have i2:D t=∑m∈J,(c m*(m:ℂ)⁻¹)*Ï (↑(-(t*À m))*Æ):=by refine Ç rfl fun m hm=>?_;rw[û m (ah m hm)];ring
   have it:((‖D t‖^2:ℝ):ℂ)=D t*Ů ℂ (D t):=by rw[Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
   rw[Complex.ofReal_mul,it,i2,map_sum,İ,Ù];refine Ç rfl fun m _=>?_;rw[Ù,Ù];refine Ç rfl fun n _=>?_;rw[mm,mm,map_inv₀,Complex.conj_natCast,←Complex.exp_conj];have iN:Ů ℂ (↑(-(t*À n))*Æ)=↑(t*À n)*Æ:=by rw[mm,Complex.conj_ofReal,Complex.conj_I];push_cast;ring
   rw[iN];have ed:Ï (↑(-(t*À m))*Æ)*Ï (↑(t*À n)*Æ)=Ï (↑(t*(À n-À m))*Æ):=by rw[←ŵ];congr 1;push_cast;ring
   have ld:(w t:ℂ)=((1+(t/T)^2:ℝ):ℂ)⁻¹:=by simp[dK]
   rw[ld];calc((1+(t/T)^2:ℝ):ℂ)⁻¹*(c m*(m:ℂ)⁻¹*Ï (↑(-(t*À m))*Æ)*(Ů ℂ (c n)*(n:ℂ)⁻¹*Ï (↑(t*À n)*Æ)))=(c m*(m:ℂ)⁻¹*(Ů ℂ (c n)*(n:ℂ)⁻¹))*((Ï (↑(-(t*À m))*Æ)*Ï (↑(t*À n)*Æ))*((1+(t/T)^2:ℝ):ℂ)⁻¹):=by ring
   _=_:=by rw[ed]
  simp_rw[jP];have bl:∀m∈J,∀n∈J,ρ (fun t:ℝ=>(c m*(m:ℂ)⁻¹*(Ů ℂ (c n)*(n:ℂ)⁻¹))*(Ï (↑(t*(À n-À m))*Æ)*((1+(t/T)^2:ℝ):ℂ)⁻¹)):=by
   intro m _ n _;refine k7 ?_ _;have lU:þ (fun t:ℝ=>Ï (↑(t*(À n-À m))*Æ)):=by fun_prop
   have di:þ (fun t:ℝ=>((1+(t/T)^2:ℝ):ℂ)⁻¹):=cd (Complex.continuous_ofReal.comp (Ø.add ((Ŧ.div_const T).pow 2))) (fun t=>by exact_mod_cast(by positivity:(1+(t/T)^2:ℝ)≠0));refine dL.mono' ?_ (Ñ fun t=>?_);·exact(lU.mul di).aestronglyMeasurable
   ·rw[Ģ,ĳ,aB,cH,ş,Ĳ (by positivity)]
  rw[Ě J fun m hm=>am J (bl m hm)];refine Ç rfl fun m hm=>?_;rw[Ě J (bl m hm)];refine Ç rfl fun n hn=>?_;rw[Ò,Γ T (À n-À m) hT]
 have gd:∫t:ℝ,w t*‖D t‖^2≤ó*T*∑m∈J,(‖c m‖^2/(m:ℝ)^2)*(2*(1+B/T)):=by
  have cV:0≤∫t:ℝ,w t*‖D t‖^2:=integral_nonneg fun t=>ù (cQ t) (ò _);have dg:∫t:ℝ,w t*‖D t‖^2≤ó*T*∑m∈J,∑n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Á (-(T/B*|(n:ℝ)-m|)):=by
   calc∫t:ℝ,w t*‖D t‖^2=‖((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)‖:=by rw[ş,Ĳ cV]
   _≤∑m∈J,∑n∈J,‖(c m*(m:ℂ)⁻¹*(Ů ℂ (c n)*(n:ℂ)⁻¹))*((T:ℂ)*ó*Á (-(T*|À n-À m|)))‖:=by rw[fx];exact(ő _ _).trans (Ë fun m _=>ő _ _)
   _≤∑m∈J,∑n∈J,ó*T*(((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Á (-(T/B*|(n:ℝ)-m|))):=by
    refine Ë fun m hm=>Ë fun n hn=>?_;obtain⟨gv,gu⟩:=hI m hm;obtain⟨ji,jh⟩:=hI n hn;rw[Ģ,Ģ,Ģ,Ģ,Ģ,Ģ,Complex.norm_conj,cH,cH,Ā,Ā,ş,ş,ş,Ĳ hT.le,Ĳ i_.le,Ĳ (Î _).le];have kO:‖c m‖*(m:ℝ)⁻¹*(‖c n‖*(n:ℝ)⁻¹)≤(‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2:=by
     have dv:0≤(‖c m‖/(m:ℝ)-‖c n‖/(n:ℝ))^2:=ò _;have lP:‖c m‖*(m:ℝ)⁻¹*(‖c n‖*(n:ℝ)⁻¹)=(‖c m‖/(m:ℝ))*(‖c n‖/(n:ℝ)):=by ring
     have jo:‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2=(‖c m‖/(m:ℝ))^2+(‖c n‖/(n:ℝ))^2:=by ring
     rw[lP,jo];nlinarith
    have bB:Á (-(T*|À n-À m|))≤Á (-(T/B*|(n:ℝ)-m|)):=by
     apply æ.2;have lD:=aG hA hB gv gu ji jh;have:T/B*|(n:ℝ)-m|=T*(|(n:ℝ)-m|/B):=by ring
     rw[this];nlinarith only[hT,lD]
    calc‖c m‖*(m:ℝ)⁻¹*(‖c n‖*(n:ℝ)⁻¹)*(T*ó*Á (-(T*|À n-À m|)))≤((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*(T*ó*Á (-(T/B*|(n:ℝ)-m|))):=by gcongr
    _=ó*T*(((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Á (-(T/B*|(n:ℝ)-m|))):=by ring
   _=ó*T*∑m∈J,∑n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Á (-(T/B*|(n:ℝ)-m|)):=by simp_rw[←Ù]
  refine dg.trans (É ?_ (by positivity));have jF:∑m∈J,∑n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Á (-(T/B*|(n:ℝ)-m|))=∑m∈J,(‖c m‖^2/(m:ℝ)^2)*∑n∈J,Á (-(T/B*|(n:ℝ)-m|)):=by
   have lj:∀m∈J,∀n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Á (-(T/B*|(n:ℝ)-m|))=(1/2)*(‖c m‖^2/(m:ℝ)^2*Á (-(T/B*|(n:ℝ)-m|)))+(1/2)*(‖c n‖^2/(n:ℝ)^2*Á (-(T/B*|(m:ℝ)-n|))):=by intro m _ n _;rw[bj (m:ℝ) n];ring
   rw[Ç rfl fun m hm=>Ç rfl fun n hn=>lj m hm n hn];simp_rw[ě];rw[Ĺ (s:=J) (t:=J) (f:=fun m n=>(1/2)*(‖c n‖^2/(n:ℝ)^2*Á (-(T/B*|(m:ℝ)-n|))))];simp_rw[←Ù];ring
  rw[jF];refine Ë fun m _=>É ?_ (by positivity);have h1:=Ϡ J m (T/B) (by positivity);have h2:1/(T/B)=B/T:=by field_simp
  rwa[h2]at h1
 have lo:ó≤4:=by have:=Real.pi_lt_four;linarith only[this]
 have jd:0≤∑n∈J,‖c n‖^2/(n:ℝ)^2:=š fun _ _=>by positivity
 calc∫t in(-T)..T,‖D t‖^2≤2*(ó*T*∑m∈J,(‖c m‖^2/(m:ℝ)^2)*(2*(1+B/T))):=cq.trans (É gd (by norm_num))
 _=4*ó*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by rw[←İ];field_simp;ring
 _≤4*4*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by gcongr
 _=16*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by ring
lemma ć{u:ℝ}(kD:0≤u)(jc:u≤1):Á u-1≤2*u:=by have:=Real.exp_bound (x:=u) (n:=2) (by rw[ŧ kD];exact jc) (by norm_num);simp only[Finset.sum_range_succ,Finset.sum_range_zero,Í,fJ,mi,aJ,hO,ky]at this;have l2:=eR.1 this;nlinarith[ŧ kD]
lemma ϝ(a b c:ℂ):‖a+b+c‖^2≤3*‖a‖^2+3*‖b‖^2+3*‖c‖^2:=by have h1:‖a+b+c‖≤‖a‖+‖b‖+‖c‖:=(mH _ _).trans (by linarith[mH a b]);have h0:0≤‖a+b+c‖:=õ _;nlinarith only[ò (‖a‖-‖b‖),ò (‖b‖-‖c‖),ò (‖c‖-‖a‖),h1,h0]
lemma ū(p m:ℕ)(hp:0<p)(hm:0< m)(t:ℝ):((p*m:ℕ):ℂ)^(-(1+Æ*t))=(p:ℂ)^(-(1+Æ*t))*(m:ℂ)^(-(1+Æ*t)):=by
 rw[û (p*m) (γ hp hm) t,û p hp t,û m hm t];have bs:(0:ℝ)<p:=by exact_mod_cast hp
 have bv:(0:ℝ)< m:=by exact_mod_cast hm
 rw[i',i',Ĝ bs.ne' bv.ne',mul_inv];have he:Ï (↑(-(t*(À p+À m)))*I)=Ï (↑(-(t*À p))*I)*Ï (↑(-(t*À m))*I):=by rw[←ŵ];congr 1;push_cast;ring
 rw[he];ring
end
section
open MeasureTheory Set Complex Finset
open scoped FourierTransform Classical
lemma Ο{È:ℝ}(hP:2≤È)(Å:ℝ):∑p∈(Ä ⌈È⌉₊ ⌊Å⌋₊).filter ë,(1:ℝ)/(p:ℝ)^2≤2/È:=by
 have as:0<È:=by linarith
 set PF:=(Ä ⌈È⌉₊ ⌊Å⌋₊).filter ë;by_cases Ϲ:PF.Nonempty
 ·set M:=PF.max' Ϲ;have ju:2≤⌈È⌉₊:=by have:(2:ℝ)≤(⌈È⌉₊:ℝ):=Ê hP (Ž È);exact_mod_cast this
  have Ľ:PF⊆Ä ⌈È⌉₊ M:=fun p hp=>Ã.2 ⟨(Ã.1 (Â.1 hp).1).1,e5 _ _ hp⟩;calc∑p∈PF,(1:ℝ)/(p:ℝ)^2≤∑n∈Ä ⌈È⌉₊ M,(1:ℝ)/(n:ℝ)^2:=è Ľ fun _ _ _=>by positivity
  _≤∑n∈Ä ⌈È⌉₊ M,(1/((n-1:ℕ):ℝ)-1/(n:ℝ)):=by
   refine Ë fun n hn=>?_;rw[Ã]at hn;have jh:2≤n:=Ê ju hn.1;have ji:(0:ℝ)<(n-1:ℕ):=by exact_mod_cast(by omega:0<n-1)
   have jj:(0:ℝ)<n:=by exact_mod_cast(by omega:0<n)
   have ϵ:(1:ℝ)/((n-1:ℕ):ℝ)-1/(n:ℝ)=1/(((n-1:ℕ):ℝ)*(n:ℝ)):=by
    have h1:((n-1:ℕ):ℝ)+1=(n:ℝ):=by exact_mod_cast ā (by omega:1≤n)
    field_simp;linarith only[h1]
   rw[ϵ];refine ß (by positivity) ?_;have ϲ:((n-1:ℕ):ℝ)≤(n:ℝ):=by exact_mod_cast ŋ n 1
   nlinarith only[ϲ]
  _≤1/((⌈È⌉₊-1:ℕ):ℝ):=by
   have ks:⌈È⌉₊≤M:=(Ã.1 (Â.1 (eV _ Ϲ)).1).1;have e':∀n:ℕ,⌈È⌉₊≤n→∑k∈Ä ⌈È⌉₊ n,(1/((k-1:ℕ):ℝ)-1/(k:ℝ))=1/((⌈È⌉₊-1:ℕ):ℝ)-1/(n:ℝ):=by
    intro n hn;induction n,hn using ς with
    |base=>simp
    |succ k hk ih=>
     have eG:Ä ⌈È⌉₊ (k+1)=insert (k+1) (Ä ⌈È⌉₊ k):=by ext x;simp only[Ã,ħ];omega
     rw[eG,ŀ (by simp),ih,Φ];ring
   rw[e' M ks];have:(0:ℝ)≤1/(M:ℝ):=by positivity
   linarith
  _≤2/È:=by
   have h1:È/2≤((⌈È⌉₊-1:ℕ):ℝ):=by
    have kN:(⌈È⌉₊:ℝ)=((⌈È⌉₊-1:ℕ):ℝ)+1:=by exact_mod_cast(ā (by omega:1≤⌈È⌉₊)).symm
    linarith[Ž È]
   calc 1/((⌈È⌉₊-1:ℕ):ℝ)≤1/(È/2):=ß (by positivity) h1
   _=2/È:=by ring
 ·rw[Ĉ.1 Ϲ,ŉ];positivity
lemma ϴ(A M:ℕ)(hA:1≤A):∑k∈Ä A M,(1:ℝ)/(k:ℝ)^2≤2/(A:ℝ):=by
 by_cases ks:A≤M
 ·by_cases me:A=1
  ·subst me;have μ:Ä 1 M=insert 1 (Ä 2 M):=by ext k;simp only[Ã,ħ];omega
   rw[μ,ŀ (by simp)];have h2:∑k∈Ä 2 M,(1:ℝ)/(k:ℝ)^2≤1:=by exact ĺ (Ä 2 M) fun j hj=>(Ã.1 hj).1
   rw[show(1:ℝ)/((1:ℕ):ℝ)^2=1 by norm_num,show(2:ℝ)/((1:ℕ):ℝ)=2 by norm_num];linarith
  ·have ju:2≤A:=by omega
   have e':∑k∈Ä A M,(1:ℝ)/(k:ℝ)^2≤1/((A-1:ℕ):ℝ)-1/(M:ℝ):=by
    calc
    ∑k∈Ä A M,(1:ℝ)/(k:ℝ)^2≤∑k∈Ä A M,(1/((k-1:ℕ):ℝ)-1/(k:ℝ)):=by
     refine Ë fun k hk=>?_;rw[Ã]at hk;have lG:2≤k:=Ê ju hk.1;have hl:(0:ℝ)<(k-1:ℕ):=by exact_mod_cast(by omega:0<k-1)
     have my:(0:ℝ)<k:=by exact_mod_cast(by omega:0<k)
     have ϵ:(1:ℝ)/((k-1:ℕ):ℝ)-1/(k:ℝ)=1/(((k-1:ℕ):ℝ)*(k:ℝ)):=by
      have h1:((k-1:ℕ):ℝ)+1=(k:ℝ):=by exact_mod_cast ā (by omega:1≤k)
      field_simp;linarith only[h1]
     rw[ϵ];refine ß (by positivity) ?_;have ϲ:((k-1:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast ŋ k 1
     nlinarith only[ϲ]
    _=1/((A-1:ℕ):ℝ)-1/(M:ℝ):=by
     induction M,ks using ς with
     |base=>simp
     |succ m hm ih=>
      have eG:Ä A (m+1)=insert (m+1) (Ä A m):=by ext x;simp only[Ã,ħ];omega
      rw[eG,ŀ (by simp),ih,Φ];ring
   have h1:(A:ℝ)/2≤((A-1:ℕ):ℝ):=by
    have md:(2:ℝ)≤A:=by exact_mod_cast ju
    have Ľ:((A-1:ℕ):ℝ)=(A:ℝ)-1:=by rw[Η (by omega:1≤A),aJ]
    linarith
   have kT:(0:ℝ)≤1/(M:ℝ):=by positivity
   calc∑k∈Ä A M,(1:ℝ)/(k:ℝ)^2≤1/((A-1:ℕ):ℝ):=by linarith
   _≤1/((A:ℝ)/2):=ß (by positivity) h1
   _=2/(A:ℝ):=by ring
 ·have:Ä A M=∅:=Finset.Icc_eq_empty (by omega);rw[this,ŉ];positivity
lemma Ρ(X:ℝ)(hX:1≤X)(N L:ℕ)(hL:1≤L):∑n∈(Ä ⌈X⌉₊ N).filter (fun n=>L∣n),(1:ℝ)/(n:ℝ)^2≤2/(X*(L:ℝ)):=by
 have aM:0<X:=by linarith
 have km:(0:ℝ)<L:=by exact_mod_cast hL
 set A:=max 1 ⌈X/(L:ℝ)⌉₊;have Ľ:(Ä ⌈X⌉₊ N).filter (fun n=>L∣n)⊆(Ä A (N/L)).image (fun k=>L*k):=by
  intro n hn;rw[Â,Ã]at hn;rcases hn.2 with⟨k,rfl⟩;refine í.2 ⟨k,Ã.2 ⟨?_,?_⟩,rfl⟩
  ·apply max_le;·have iq:0<L*k:=Ó (ÿ.2 aM) hn.1.1;exact ci iq
   ·apply Ö.2;rw[ē km];have:X≤((L*k:ℕ):ℝ):=Ö.1 hn.1.1;push_cast at this;linarith
  ·exact(c5 hL).2 (by linarith[hn.1.2])
 calc∑n∈(Ä ⌈X⌉₊ N).filter (fun n=>L∣n),(1:ℝ)/(n:ℝ)^2≤∑n∈(Ä A (N/L)).image (fun k=>L*k),(1:ℝ)/(n:ℝ)^2:=è Ľ fun _ _ _=>by positivity
 _=∑k∈Ä A (N/L),(1:ℝ)/((L*k:ℕ):ℝ)^2:=by rw[ň (fun a _ b _ bL=>ba (by omega:L≠0) bL)]
 _=(1/(L:ℝ)^2)*∑k∈Ä A (N/L),(1:ℝ)/(k:ℝ)^2:=by rw[Ù];refine Ç rfl fun k _=>by push_cast;ring
 _≤(1/(L:ℝ)^2)*(2/(A:ℝ)):=by gcongr;exact ϴ A (N/L) (à _ _)
 _≤2/(X*(L:ℝ)):=by
  have k2:X/(L:ℝ)≤(A:ℝ):=by
   have:(⌈X/(L:ℝ)⌉₊:ℝ)≤(A:ℝ):=by exact_mod_cast Ú 1 ⌈X/(L:ℝ)⌉₊
   exact Ê (Ž _) this
  have mC:(0:ℝ)<A:=by exact_mod_cast(Ó Nat.zero_lt_one (à 1 _))
  have lR:2/(A:ℝ)≤2/(X/(L:ℝ)):=by gcongr
  calc(1/(L:ℝ)^2)*(2/(A:ℝ))≤(1/(L:ℝ)^2)*(2/(X/(L:ℝ))):=by gcongr
  _=2/(X*(L:ℝ)):=by field_simp
lemma υ(p:ℕ)(hp:2≤p)(K:ℕ):∑a∈Ì K,∑b∈Ì K,(1:ℝ)/(p:ℝ)^(max a b)≤1+12/(p:ℝ):=by
 have lr:(2:ℝ)≤p:=by exact_mod_cast hp
 have bs:(0:ℝ)<p:=by linarith
 have gG:∑a∈Ì K,∑b∈Ì K,(1:ℝ)/(p:ℝ)^(max a b)≤∑m∈Ì K,((2*m+1:ℕ):ℝ)/(p:ℝ)^m:=by
  have c0:∀m∈Ì K,(((Ì K×ˢÌ K).filter (fun ab=>max ab.1 ab.2=m)).card:ℝ)≤((2*m+1:ℕ):ℝ):=by
   intro m _;have Ľ:(Ì K×ˢÌ K).filter (fun ab=>max ab.1 ab.2=m)⊆((Ì (m+1)).image (fun a=>(a,m)))∪((Ì m).image (fun b=>(m,b))):=by
    intro ab bL;rw[Â]at bL;have lA:max ab.1 ab.2=m:=bL.2;rw[ĝ];by_cases h2:ab.2=m;·left;refine í.2 ⟨ab.1,ı.2 (by omega),Prod.ext rfl h2.symm⟩
    ·right;have h1:ab.1=m:=by omega
     refine í.2 ⟨ab.2,ı.2 (by omega),Prod.ext h1.symm rfl⟩
   have hc:((Ì K×ˢÌ K).filter (fun ab=>max ab.1 ab.2=m)).card≤2*m+1:=by
    calc _≤(((Ì (m+1)).image (fun a=>(a,m)))∪((Ì m).image (fun b=>(m,b)))).card:=ĕ Ľ
    _≤((Ì (m+1)).image (fun a=>(a,m))).card+((Ì m).image (fun b=>(m,b))).card:=cl _ _
    _≤(Ì (m+1)).card+(Ì m).card:=add_le_add Ϝ Ϝ
    _=2*m+1:=by simp;omega
   exact_mod_cast hc
  rw[←cM];have iv:∀ab∈Ì K×ˢÌ K,max ab.1 ab.2∈Ì K:=by intro ab bL;rw[ϳ,ı,ı]at bL;rw[ı];omega
  rw[←Ũ iv];refine Ë fun m hm=>?_;have cy:∑ab∈(Ì K×ˢÌ K).filter (fun ab=>max ab.1 ab.2=m),(1:ℝ)/(p:ℝ)^(max ab.1 ab.2)=(((Ì K×ˢÌ K).filter (fun ab=>max ab.1 ab.2=m)).card:ℝ)*((1:ℝ)/(p:ℝ)^m):=by rw[Ç rfl fun ab bL=>by rw[(Â.1 bL).2],ů,Ϯ]
  rw[cy];calc _≤((2*m+1:ℕ):ℝ)*((1:ℝ)/(p:ℝ)^m):=by gcongr;exact_mod_cast c0 m hm
  _=((2*m+1:ℕ):ℝ)/(p:ℝ)^m:=by ring
 refine gG.trans ?_;cases K with
 |zero=>simp;positivity
 |succ K'=>
  rw[bQ];simp only[Nat.mul_zero,ky,aJ,fJ,hO];have kE:∑m∈Ì K',((2*(m+1)+1:ℕ):ℝ)/(p:ℝ)^(m+1)≤12/(p:ℝ):=by
   cases K' with
   |zero=>simp;positivity
   |succ g2=>
    rw[bQ];have bv:((2*(0+1)+1:ℕ):ℝ)/(p:ℝ)^(0+1)=3/(p:ℝ):=by norm_num
    rw[bv];have ψ:∀k:ℕ,((2*(k+1+1)+1:ℕ):ℝ)/(p:ℝ)^(k+1+1)≤(5/(p:ℝ)^2)*((7/10:ℝ)^k):=by
     intro k;have lB:((2*(k+1+1)+1:ℕ):ℝ)≤5*((7/5:ℝ)^k):=by induction k with|zero=>norm_num|succ n ih=>push_cast at ih⊢;have h1:(1:ℝ)≤(7/5:ℝ)^n:=ì (by norm_num);have h2:(7/5:ℝ)^(n+1)=(7/5:ℝ)^n*(7/5:ℝ):=pow_succ _ n;rw[h2];nlinarith only[ih]
     have g9:(7/5:ℝ)^k/(p:ℝ)^k≤(7/10:ℝ)^k:=by rw[←hK];exact Û (by positivity) (by rw[ē bs];linarith) k
     calc
     ((2*(k+1+1)+1:ℕ):ℝ)/(p:ℝ)^(k+1+1)≤(5*(7/5:ℝ)^k)/((p:ℝ)^2*(p:ℝ)^k):=by
      have gq:(p:ℝ)^(k+1+1)=(p:ℝ)^2*(p:ℝ)^k:=by ring
      rw[gq];gcongr
     _=(5/(p:ℝ)^2)*((7/5:ℝ)^k/(p:ℝ)^k):=by ring
     _≤(5/(p:ℝ)^2)*((7/10:ℝ)^k):=by gcongr
    have kG:∑k∈Ì g2,((2*(k+1+1)+1:ℕ):ℝ)/(p:ℝ)^(k+1+1)≤9/(p:ℝ):=by
     calc∑k∈Ì g2,((2*(k+1+1)+1:ℕ):ℝ)/(p:ℝ)^(k+1+1)≤∑k∈Ì g2,(5/(p:ℝ)^2)*((7/10:ℝ)^k):=Ë fun k _=>ψ k
     _=(5/(p:ℝ)^2)*∑k∈Ì g2,(7/10:ℝ)^k:=(Ù _ _ _).symm
     _≤(5/(p:ℝ)^2)*(10/3):=by
      gcongr;rw[mJ (by norm_num)];have cV:(0:ℝ)≤(7/10:ℝ)^g2:=by positivity
      have Ω:((7/10:ℝ)^g2-1)/(7/10-1)=(10/3:ℝ)*(1-(7/10:ℝ)^g2):=by ring
      linarith
     _≤9/(p:ℝ):=by
      have:5/(p:ℝ)^2*(10/3)=(50/3:ℝ)/((p:ℝ)*(p:ℝ)):=by ring
      rw[this,Ď (by positivity) bs];nlinarith only[lr]
    have jG:(9:ℝ)/(p:ℝ)+3/(p:ℝ)=12/(p:ℝ):=by ring
    linarith
  linarith
lemma κ(P:ė ℕ)(hP:∀p∈P,p.Prime)(a b:ℕ→ℕ):Ń (∏p∈P,p^a p) (∏p∈P,p^b p)=∏p∈P,p^max (a p) (b p):=by
 classical
  induction P using cP with
  |empty=>simp
  |@insert q s hq ih=>
   have Č:q.Prime:=hP q (bR q s);have ğ:∀p∈s,p.Prime:=fun p hp=>hP p (Χ hp);rw[ŕ hq,ŕ hq,ŕ hq];have fA:∀e1 e2:ℕ→ℕ,Nat.Coprime (q^e1 q) (∏p∈s,p^e2 p):=by intro e1 e2;refine kz fun p hp=>?_;have đ:p.Prime:=ğ p hp;have Ϲ:q≠p:=fun h=>hq (h▸hp);exact((Nat.coprime_primes Č đ).2 Ϲ).pow _ _
   have h1:=fA a a;have h2:=fA b b;have h3:=fA a b;have h4:=fA b a;have d6:0<Ń (q^a q*∏p∈s,p^a p) (q^b q*∏p∈s,p^b p):=by
    apply Nat.lcm_pos;·exact γ (ă Č.pos _) (ċ fun p hp=>ă (ğ p hp).pos _)
    ·exact γ (ă Č.pos _) (ċ fun p hp=>ă (ğ p hp).pos _)
   have dR:0<q^max (a q) (b q)*∏p∈s,p^max (a p) (b p):=γ (ă Č.pos _) (ċ fun p hp=>ă (ğ p hp).pos _);apply Nat.eq_of_factorization_eq d6.ne' dR.ne';intro r;have lN:(q^a q*∏p∈s,p^a p).factorization r=(if r=q then a q else 0)+(if r∈s then a r else 0):=by
    rw[Ϥ (ă Č.pos _).ne' (ċ fun p hp=>ă (ğ p hp).pos _).ne',an,Č.factorization_pow,ú,ϓ (fun p hp=>(ă (ğ p hp).pos _).ne'),ao];congr 1
    ·by_cases cS:r=q;·subst cS;simp
     ·simp[cS,Ne.symm cS]
    ·rw[Ç rfl fun p hp=>by rw[(ğ p hp).factorization_pow]];by_cases ce:r∈s
     ·rw[ϛ r];·simp[ce]
      ·intro p hp de;simp[ú,de]
      ·intro h;exact absurd ce h
     ·rw[Ļ ce];refine ķ fun p hp=>?_;have de:p≠r:=fun h=>ce (h▸hp);simp[ú,de]
   have aV:(q^b q*∏p∈s,p^b p).factorization r=(if r=q then b q else 0)+(if r∈s then b r else 0):=by
    rw[Ϥ (ă Č.pos _).ne' (ċ fun p hp=>ă (ğ p hp).pos _).ne',an,Č.factorization_pow,ú,ϓ (fun p hp=>(ă (ğ p hp).pos _).ne'),ao];congr 1
    ·by_cases cS:r=q;·subst cS;simp
     ·simp[cS,Ne.symm cS]
    ·rw[Ç rfl fun p hp=>by rw[(ğ p hp).factorization_pow]];by_cases ce:r∈s
     ·rw[ϛ r];·simp[ce]
      ·intro p hp de;simp[ú,de]
      ·intro h;exact absurd ce h
     ·rw[Ļ ce];refine ķ fun p hp=>?_;have de:p≠r:=fun h=>ce (h▸hp);simp[ú,de]
   have dj:(q^max (a q) (b q)*∏p∈s,p^max (a p) (b p)).factorization r=(if r=q then max (a q) (b q)else 0)+(if r∈s then max (a r) (b r)else 0):=by
    rw[Ϥ (ă Č.pos _).ne' (ċ fun p hp=>ă (ğ p hp).pos _).ne',an,Č.factorization_pow,ú,ϓ (fun p hp=>(ă (ğ p hp).pos _).ne'),ao];congr 1
    ·by_cases cS:r=q;·subst cS;simp
     ·simp[cS,Ne.symm cS]
    ·rw[Ç rfl fun p hp=>by rw[(ğ p hp).factorization_pow]];by_cases ce:r∈s
     ·rw[ϛ r];·simp[ce]
      ·intro p hp de;simp[ú,de]
      ·intro h;exact absurd ce h
     ·rw[Ļ ce];refine ķ fun p hp=>?_;have de:p≠r:=fun h=>ce (h▸hp);simp[ú,de]
   rw[Nat.factorization_lcm (γ (ă Č.pos _) (ċ fun p hp=>ă (ğ p hp).pos _)).ne' (γ (ă Č.pos _) (ċ fun p hp=>ă (ğ p hp).pos _)).ne',Finsupp.sup_apply,lN,aV,dj];by_cases cS:r=q;·subst cS;simp[hq]
   ·by_cases ce:r∈s<;>simp[cS,ce]
lemma ε(P:ė ℕ)(hP:∀p∈P,p.Prime)(D:ė ℕ)(hD:∀d∈D,0<d∧∀p:ℕ,p.Prime→p∣d→p∈P):∑ĵ∈D,∑Ĵ∈D,(1:ℝ)/(Ń ĵ Ĵ:ℝ)≤Á (12*∑p∈P,(1:ℝ)/(p:ℝ)):=by
 classical
  set K:=D.sup id+1;let bJ:ℕ→(P→ţ K):=fun d p=>⟨min (d.factorization p.1) (K-1),by omega⟩;have ϖ:∀d∈D,∏p:P,(p.1:ℕ)^(bJ d p).1=d:=by
   intro d hd;have fV:0<d:=(hD d hd).1;have fw:∀p:P,d.factorization p.1≤K-1:=by intro p;have h1:d.factorization p.1≤d:=Ê (Nat.lt_pow_self (hP p.1 p.2).one_lt).le (Nat.le_of_dvd fV (Nat.ordProj_dvd d p.1));have h2:d≤D.sup id:=fQ (f:=id) hd;omega
   have Ω:∏p:P,(p.1:ℕ)^(bJ d p).1=∏p∈P,p^d.factorization p:=by rw[←Ų P (fun p=>p^d.factorization p)];refine Ł rfl fun p _=>?_;simp[bJ,Nat.min_eq_left (fw p)]
   rw[Ω];have Ľ:d.primeFactors⊆P:=fun p hp=>(hD d hd).2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp);rw[←Finset.prod_subset Ľ];·exact(Nat.prod_primeFactors_pow_factorization fV.ne').symm
   ·intro p hp lt;have h0:d.factorization p=0:=Nat.factorization_eq_zero_of_not_dvd fun eh=>lt (Nat.mem_primeFactors.mpr ⟨hP p hp,eh,fV.ne'⟩);rw[h0,fJ]
  have bX:fP bJ D:=by intro ĵ b3 Ĵ b2 Ω;rw[←ϖ ĵ b3,←ϖ Ĵ b2,Ω]
  have fp:∀ĵ∈D,∀Ĵ∈D,(Ń ĵ Ĵ:ℝ)=∏p:P,(p.1:ℝ)^max (bJ ĵ p).1 (bJ Ĵ p).1:=by
   intro ĵ b3 Ĵ b2;have h1:=κ P hP (fun p=>if hp:p∈P then(bJ ĵ ⟨p,hp⟩).1 else 0) (fun p=>if hp:p∈P then(bJ Ĵ ⟨p,hp⟩).1 else 0);have g_:∏p∈P,p^(if hp:p∈P then(bJ ĵ ⟨p,hp⟩).1 else 0)=ĵ:=by
    conv_rhs=>rw[←ϖ ĵ b3]
    rw[←Ų P (fun p=>p^(if hp:p∈P then(bJ ĵ ⟨p,hp⟩).1 else 0))];refine Ł rfl fun p _=>by simp only[mn p.2,aI]
   have gq:∏p∈P,p^(if hp:p∈P then(bJ Ĵ ⟨p,hp⟩).1 else 0)=Ĵ:=by
    conv_rhs=>rw[←ϖ Ĵ b2]
    rw[←Ų P (fun p=>p^(if hp:p∈P then(bJ Ĵ ⟨p,hp⟩).1 else 0))];refine Ł rfl fun p _=>by simp only[mn p.2,aI]
   rw[g_,gq]at h1;rw[h1,←Ų P];push_cast;refine Ł rfl fun p _=>by simp only[mn p.2,aI]
  let dG:ℕ×ℕ→(P→ţ K×ţ K):=fun dd p=>(bJ dd.1 p,bJ dd.2 p);have df:fP dG (D×ˢD:ė (ℕ×ℕ)):=by intro x hx y hy g8;rw[Finset.mem_coe,ϳ]at hx hy;have h1:bJ x.1=bJ y.1:=funext fun p=>fO Prod.fst (fN g8 p);have h2:bJ x.2=bJ y.2:=funext fun p=>fO Prod.snd (fN g8 p);exact Prod.ext (bX hx.1 hy.1 h1) (bX hx.2 hy.2 h2)
  have cq:∑ĵ∈D,∑Ĵ∈D,(1:ℝ)/(Ń ĵ Ĵ:ℝ)≤∑ab:P→ţ K×ţ K,∏p:P,(1:ℝ)/(p.1:ℝ)^max (ab p).1.1 (ab p).2.1:=by
   rw[←cM];have cy:∑dd∈D×ˢD,(1:ℝ)/(Ń dd.1 dd.2:ℝ)=∑dd∈D×ˢD,∏p:P,(1:ℝ)/(p.1:ℝ)^max (dG dd p).1.1 (dG dd p).2.1:=by refine Ç rfl fun dd kg=>?_;rw[ϳ]at kg;rw[fp dd.1 kg.1 dd.2 kg.2,eO,←Finset.prod_inv_distrib];refine Ł rfl fun p _=>by simp only[dG,eO]
   rw[cy,←ň (f:=fun ab:P→ţ K×ţ K=>∏p:P,(1:ℝ)/(p.1:ℝ)^max (ab p).1.1 (ab p).2.1) (g:=dG) (fun x hx y hy g8=>df hx hy g8)];exact Finset.sum_le_univ_sum_of_nonneg fun ab=>Finset.prod_nonneg fun p _=>by positivity
  have fv:∑ab:P→ţ K×ţ K,∏p:P,(1:ℝ)/(p.1:ℝ)^max (ab p).1.1 (ab p).2.1=∏p:P,∑a:ţ K,∑b:ţ K,(1:ℝ)/(p.1:ℝ)^max a.1 b.1:=by rw[(du (fun(p:P)(x:ţ K×ţ K)=>(1:ℝ)/(p.1:ℝ)^max x.1.1 x.2.1)).symm];refine Ł rfl fun p _=>Fintype.sum_prod_type _
  calc∑ĵ∈D,∑Ĵ∈D,(1:ℝ)/(Ń ĵ Ĵ:ℝ)≤∏p:P,∑a:ţ K,∑b:ţ K,(1:ℝ)/(p.1:ℝ)^max a.1 b.1:=cq.trans (cJ fv)
  _≤∏p:P,Á (12/(p.1:ℝ)):=by
   refine ž (fun p _=>š fun _ _=>š fun _ _=>by positivity) fun p _=>?_;have h1:∑a:ţ K,∑b:ţ K,(1:ℝ)/(p.1:ℝ)^max a.1 b.1=∑a∈Ì K,∑b∈Ì K,(1:ℝ)/(p.1:ℝ)^max a b:=by have lJ:∀a:ţ K,∑b:ţ K,(1:ℝ)/(p.1:ℝ)^max a.1 b.1=∑b∈Ì K,(1:ℝ)/(p.1:ℝ)^max a.1 b:=fun a=>bS (fun b=>(1:ℝ)/(p.1:ℝ)^max a.1 b) K;simp_rw[lJ];exact bS (fun a=>∑b∈Ì K,(1:ℝ)/(p.1:ℝ)^max a b) K
   rw[h1];exact(υ p.1 (hP p.1 p.2).two_le K).trans (by linarith[Ý (12/(p.1:ℝ))])
  _=Á (12*∑p∈P,(1:ℝ)/(p:ℝ)):=by rw[←Real.exp_sum,Ù,←cN P];congr 1;refine Ç rfl fun p _=>by ring
lemma Ŗ(P:ė ℕ)(hP:∀p∈P,p.Prime):∀(r d:ℕ),(Ē.filter (fun g:ţ r→P=>∏i:ţ r,(g i).1=d)).card≤Í r:=by
 intro r;induction r with
 |zero=>
  intro d;calc(Ē.filter (fun g:ţ 0→P=>∏i:ţ 0,(g i).1=d)).card≤(Ē:ė (ţ 0→P)).card:=Finset.card_filter_le _ _
  _=1:=by simp
  _=Í 0:=rfl
 |succ r ih=>
  intro d;set S:=Ē.filter (fun g:ţ (r+1)→P=>∏i:ţ (r+1),(g i).1=d);by_cases Ϲ:S.Nonempty
  ·obtain⟨g₀,hg₀⟩:=Ϲ;have cw:∏i:ţ (r+1),(g₀ i).1=d:=(Â.1 hg₀).2;set ζ:P:=g₀ 0;have ω:ζ.1.Prime:=hP ζ.1 ζ.2;have Ľ:S⊆Ē.biUnion (fun k:ţ (r+1)=>S.filter (fun g=>g k=ζ)):=by
    intro g hg;have bA:∏i:ţ (r+1),(g i).1=d:=(Â.1 hg).2;have eh:ζ.1∣∏i:ţ (r+1),(g i).1:=by rw[bA,←cw];exact Finset.dvd_prod_of_mem (fun i=>(g₀ i).1) (σ (0:ţ (r+1)))
    obtain⟨k,_,hk⟩:=ω.prime.dvd_finset_prod_iff _|>.1 eh;have gH:(g k).1=ζ.1:=((ģ ω (hP (g k).1 (g k).2)).1 hk).symm;exact Finset.mem_biUnion.2 ⟨k,σ k,Â.2 ⟨hg,Subtype.ext gH⟩⟩
   have j':∀k:ţ (r+1),(S.filter (fun g=>g k=ζ)).card≤Í r:=by
    intro k;let f:(ţ (r+1)→P)→(ţ r→P):=fun g j=>g (k.succAbove j);have j3:fP f (S.filter (fun g=>g k=ζ)):=by
     intro mh iE mg iD ka;funext i;by_cases kL:i=k;·subst kL;rw[(Â.1 iE).2,(Â.1 iD).2]
     ·obtain⟨j,rfl⟩:=Fin.exists_succAbove_eq kL;exact fN ka j
    have gF:(S.filter (fun g=>g k=ζ)).image f⊆Ē.filter (fun h:ţ r→P=>∏j:ţ r,(h j).1=d/ζ.1):=by
     intro h hh;obtain⟨g,hg,rfl⟩:=í.1 hh;have lK:g k=ζ:=(Â.1 hg).2;have bA:∏i:ţ (r+1),(g i).1=d:=(Â.1 (Â.1 hg).1).2;have μ:ζ.1*∏j:ţ r,(g (k.succAbove j)).1=d:=by rw[←lK,←Fin.prod_univ_succAbove (fun i=>(g i).1) k,bA]
     refine Â.2 ⟨σ _,?_⟩;rw[←μ,cj _ ω.pos]
    calc(S.filter (fun g=>g k=ζ)).card=((S.filter (fun g=>g k=ζ)).image f).card:=(Finset.card_image_of_injOn j3).symm
    _≤(Ē.filter (fun h:ţ r→P=>∏j:ţ r,(h j).1=d/ζ.1)).card:=ĕ gF
    _≤Í r:=ih (d/ζ.1)
   calc S.card≤(Ē.biUnion (fun k:ţ (r+1)=>S.filter (fun g=>g k=ζ))).card:=ĕ Ľ
   _≤∑k:ţ (r+1),(S.filter (fun g=>g k=ζ)).card:=Finset.card_biUnion_le
   _≤∑_k:ţ (r+1),Í r:=Ë fun k _=>j' k
   _=(r+1)*Í r:=by simp
   _=Í (r+1):=(Nat.factorial_succ r).symm
  ·rw[Ĉ.1 Ϲ,Finset.card_empty];exact Nat.zero_le _
lemma ϑ(ι:Type*)(s:ė ι)(g:ι→ℕ)(hg:∀i∈s,0<g i)(t:ℝ):((∏i∈s,g i:ℕ):ℂ)^(-(1+Æ*t))=∏i∈s,(g i:ℂ)^(-(1+Æ*t)):=by classical induction s using cP with|empty=>simp|insert a s ha ih=>rw[ŕ ha,ŕ ha];have l4:0<g a:=hg a (bR a s);have lk:0<∏i∈s,g i:=ċ fun i hi=>hg i (Χ hi);rw[ū (g a) (∏i∈s,g i) l4 lk t,ih fun i hi=>hg i (Χ hi)]
lemma η(P:ė ℕ)(hP:∀p∈P,p.Prime)(Ğ Ť:ℝ)(ϊ:0<Ğ)(dX:Ğ≤Ť)(aZ:∀p∈P,Ğ≤(p:ℝ)∧(p:ℝ)≤Ť)(r:ℕ)(M T:ℝ)(hM:0<M)(hT:0<T)(kh:1≤M*Ğ^r)(b f:ℕ→ℂ)(hb:∀m,‖b m‖≤1)(hf:∀p,‖f p‖≤1):∫t in(-T)..T,‖(∑m∈Ä ⌈M⌉₊ ⌊2*M⌋₊,b m*(m:ℂ)^(-(1+Æ*t)))*(∑p∈P,f p*(p:ℂ)^(-(1+Æ*t)))^r‖^2≤32*(T+2*M*Ť^r)*((Í r:ℝ)^2/(M*Ğ^r))*Á (12*∑p∈P,(1:ℝ)/(p:ℝ)):=by
 classical
  set ο:=Ä ⌈M⌉₊ ⌊2*M⌋₊;set bG:=M*Ğ^r;set eL:=2*M*Ť^r;have go:0<Ť:=Ó ϊ dX;by_cases b7:P=∅
  ·by_cases jL:r=0
   ·subst jL;simp only[bG,eL,b7,fJ,cf,ŉ,kA,bP,Nat.factorial_zero,aJ,one_pow,eO];have bu:=θ ο M (2*M) T hM (by linarith) hT (fun m hm=>⟨Ö.1 (Ã.1 hm).1,(Ð (by linarith)).1 (Ã.1 hm).2⟩) b;have jH:∑m∈ο,‖b m‖^2/(m:ℝ)^2≤2/M:=by
     calc
     ∑m∈ο,‖b m‖^2/(m:ℝ)^2≤∑_m∈ο,(1/M^2):=by
      refine Ë fun m hm=>?_;have mv:M≤(m:ℝ):=Ö.1 (Ã.1 hm).1;have h1:‖b m‖^2≤1:=by nlinarith only[hb m,õ (b m),hb]
      calc‖b m‖^2/(m:ℝ)^2≤1/(m:ℝ)^2:=by gcongr
      _≤1/M^2:=by gcongr
     _=(ο.card:ℝ)*(1/M^2):=by simp
     _≤(2*M)*(1/M^2):=by have Ľ:ο⊆Ä 1 ⌊2*M⌋₊:=fun m hm=>Ã.2 ⟨Ê (ÿ.2 hM) (Ã.1 hm).1,(Ã.1 hm).2⟩;have hc:(ο.card:ℝ)≤2*M:=Ê (by exact_mod_cast(ĕ Ľ).trans (by simp)) (Ċ (by linarith));gcongr
     _=2/M:=by field_simp
    calc∫t in(-T)..T,‖∑m∈ο,b m*(m:ℂ)^(-(1+Æ*t))‖^2≤16*(T+2*M)*(2/M):=bu.trans (É jH (by positivity))
    _=32*(T+2*M)*(M⁻¹):=by ring
   ·have h_:1≤r:=eT jL;have h0:∀t:ℝ,(∑p∈P,f p*(p:ℂ)^(-(1+Æ*t)))^r=0:=fun t=>by rw[b7,ŉ,kx jL]
    simp only[h0,kA,β,kx (by norm_num:2≠0),f3];positivity
  ·set D:ė ℕ:=(Ē:ė (ţ r→P)).image (fun g=>∏i:ţ r,(g i).1);set c:ℕ→ℂ:=fun d=>∑g∈Ē.filter (fun g:ţ r→P=>∏i:ţ r,(g i).1=d),∏i:ţ r,f (g i).1;have Ι:∀d∈D,0<d∧(∀p:ℕ,p.Prime→p∣d→p∈P)∧Ğ^r≤(d:ℝ)∧(d:ℝ)≤Ť^r:=by
    intro d hd;obtain⟨g,_,rfl⟩:=í.1 hd;refine⟨ċ fun i _=>(hP (g i).1 (g i).2).pos,?_,?_,?_⟩;·intro p hp Ŕ;obtain⟨i,_,jR⟩:=hp.prime.dvd_finset_prod_iff _|>.1 Ŕ;have Ω:p=(g i).1:=(ģ hp (hP (g i).1 (g i).2)).1 jR;rw[Ω];exact(g i).2
    ·push_cast;calc Ğ^r=∏_i:ţ r,Ğ:=by simp
     _≤∏i:ţ r,((g i).1:ℝ):=ž (fun _ _=>ϊ.le) (fun i _=>(aZ (g i).1 (g i).2).1)
    ·push_cast;calc∏i:ţ r,((g i).1:ℝ)≤∏_i:ţ r,Ť:=ž (fun i _=>by positivity) (fun i _=>(aZ (g i).1 (g i).2).2)
     _=Ť^r:=by simp
   have c1:∀d,‖c d‖≤(Í r:ℝ):=fun d=>by
    calc‖c d‖≤∑g∈Ē.filter (fun g:ţ r→P=>∏i:ţ r,(g i).1=d),‖∏i:ţ r,f (g i).1‖:=ő _ _
    _≤∑_g∈Ē.filter (fun g:ţ r→P=>∏i:ţ r,(g i).1=d),(1:ℝ):=by
     refine Ë fun g _=>?_;rw[norm_prod];calc∏i:ţ r,‖f (g i).1‖≤∏_i:ţ r,(1:ℝ):=ž (fun _ _=>õ _) (fun i _=>hf (g i).1)
     _=1:=by simp
    _=((Ē.filter (fun g:ţ r→P=>∏i:ţ r,(g i).1=d)).card:ℝ):=by simp
    _≤(Í r:ℝ):=by exact_mod_cast Ŗ P hP r d
   have iU:∀t:ℝ,(∑p∈P,f p*(p:ℂ)^(-(1+Æ*t)))^r=∑d∈D,c d*(d:ℂ)^(-(1+Æ*t)):=by
    intro t;have h1:(∑p∈P,f p*(p:ℂ)^(-(1+Æ*t)))^r=∏_i:ţ r,∑p:P,f p.1*(p.1:ℂ)^(-(1+Æ*t)):=by rw[Finset.prod_const,Finset.card_univ,Fintype.card_fin,←cN P]
    rw[h1,du];have ψ:∀g:ţ r→P,(∏i:ţ r,f (g i).1*((g i).1:ℂ)^(-(1+Æ*t)))=(∏i:ţ r,f (g i).1)*((∏i:ţ r,(g i).1:ℕ):ℂ)^(-(1+Æ*t)):=by intro g;rw[Finset.prod_mul_distrib,ϑ _ _ _ (fun i _=>(hP (g i).1 (g i).2).pos) t]
    simp_rw[ψ];rw[←Ũ (g:=fun g:ţ r→P=>∏i:ţ r,(g i).1) (fun g _=>í.2 ⟨g,σ g,rfl⟩)];refine Ç rfl fun d _=>?_;rw[İ];refine Ç rfl fun g hg=>?_;rw[(Â.1 hg).2]
   set bg:=Ä ⌈bG⌉₊ ⌊eL⌋₊;set a:ℕ→ℂ:=fun n=>∑d∈D.filter (fun d=>d∣n∧n/d∈ο),c d*b (n/d);have dU:∀t:ℝ,(∑m∈ο,b m*(m:ℂ)^(-(1+Æ*t)))*(∑p∈P,f p*(p:ℂ)^(-(1+Æ*t)))^r=∑n∈bg,a n*(n:ℂ)^(-(1+Æ*t)):=by
    intro t;rw[iU t,İ];have dP:∀m∈ο,b m*(m:ℂ)^(-(1+Æ*t))*(∑d∈D,c d*(d:ℂ)^(-(1+Æ*t)))=∑d∈D,(c d*b m)*((m*d:ℕ):ℂ)^(-(1+Æ*t)):=by intro m hm;rw[Ù];refine Ç rfl fun d hd=>?_;have bv:0< m:=Ó (ÿ.2 hM) (Ã.1 hm).1;have fV:0<d:=(Ι d hd).1;rw[ū m d bv fV t];ring
    rw[Ç rfl dP,Ĺ];have gE:∀d∈D,∑m∈ο,(c d*b m)*((m*d:ℕ):ℂ)^(-(1+Æ*t))=∑n∈bg,if d∣n∧n/d∈ο then(c d*b (n/d))*(n:ℂ)^(-(1+Æ*t))else 0:=by
     intro d hd;have fV:0<d:=(Ι d hd).1;have gF:ο.image (fun m=>m*d)⊆bg:=by intro n hn;obtain⟨m,hm,rfl⟩:=í.1 hn;rw[Ã]at hm⊢;have gv:M≤(m:ℝ):=Ö.1 hm.1;have gu:(m:ℝ)≤2*M:=(Ð (by linarith)).1 hm.2;have lT:Ğ^r≤(d:ℝ):=(Ι d hd).2.2.1;have lS:(d:ℝ)≤Ť^r:=(Ι d hd).2.2.2;refine⟨Ö.2 (by push_cast;nlinarith only[ă ϊ r,gv,hM,lT]),(Ð (by positivity)).2 (by push_cast;nlinarith only[ă go r,gu,hM,lS])⟩
     symm;rw[←Š gF];·rw[ň (fun x _ y _ g8=>mul_right_cancel₀ fV.ne' g8)];refine Ç rfl fun m hm=>?_;simp[dvd_mul_left,Nat.mul_div_cancel m fV,hm]
     ·intro n _ dw;by_cases ek:d∣n∧n/d∈ο;·exfalso;apply dw;exact í.2 ⟨n/d,ek.2,Nat.div_mul_cancel ek.1⟩
      ·simp[ek]
    rw[Ç rfl gE,Ĺ];refine Ç rfl fun n _=>?_;rw[İ,Ţ]
   simp_rw[dU];have bu:=θ bg bG eL T (by positivity) (by positivity) hT (fun n hn=>⟨Ö.1 (Ã.1 hn).1,(Ð (by positivity)).1 (Ã.1 hn).2⟩) a;have ga:∑n∈bg,‖a n‖^2/(n:ℝ)^2≤2*((Í r:ℝ)^2/bG)*Á (12*∑p∈P,(1:ℝ)/(p:ℝ)):=by
    have iP:∀n,‖a n‖^2≤(Í r:ℝ)^2*∑ĵ∈D,∑Ĵ∈D,if Ń ĵ Ĵ∣n then(1:ℝ)else 0:=by
     intro n;have l3:‖a n‖≤(Í r:ℝ)*∑d∈D,if d∣n then(1:ℝ)else 0:=by
      calc‖a n‖≤∑d∈D.filter (fun d=>d∣n∧n/d∈ο),‖c d*b (n/d)‖:=ő _ _
      _≤∑_d∈D.filter (fun d=>d∣n∧n/d∈ο),(Í r:ℝ):=by refine Ë fun d _=>?_;rw[Ģ];nlinarith only[c1 d,hb (n/d),õ (c d),õ (b (n/d)),hb,c1]
      _≤∑_d∈D.filter (fun d=>d∣n),(Í r:ℝ):=by refine è (fun d hd=>?_) (fun _ _ _=>by positivity);rw[Â]at hd⊢;exact⟨hd.1,hd.2.1⟩
      _=(Í r:ℝ)*∑d∈D,if d∣n then(1:ℝ)else 0:=by rw[ů,Ϯ,Finset.sum_boole];ring
     have hZ:‖a n‖^2≤((Í r:ℝ)*∑d∈D,if d∣n then(1:ℝ)else 0)^2:=Û (õ _) l3 2;have jI:(∑d∈D,if d∣n then(1:ℝ)else 0)^2=∑ĵ∈D,∑Ĵ∈D,if Ń ĵ Ĵ∣n then(1:ℝ)else 0:=by rw[sq,İ];refine Ç rfl fun ĵ _=>?_;rw[Ù];refine Ç rfl fun Ĵ _=>?_;by_cases h1:ĵ∣n<;>by_cases h2:Ĵ∣n<;>simp[h1,h2,Nat.lcm_dvd_iff]
     rw[eQ,jI]at hZ;exact hZ
    calc∑n∈bg,‖a n‖^2/(n:ℝ)^2≤∑n∈bg,((Í r:ℝ)^2*∑ĵ∈D,∑Ĵ∈D,if Ń ĵ Ĵ∣n then(1:ℝ)else 0)/(n:ℝ)^2:=Ë fun n _=>ð (iP n) (ò _)
    _=(Í r:ℝ)^2*∑n∈bg,∑ĵ∈D,∑Ĵ∈D,if Ń ĵ Ĵ∣n then(1:ℝ)/(n:ℝ)^2 else 0:=by rw[Ù];refine Ç rfl fun n _=>?_;rw[aN,e0];congr 1;refine Ç rfl fun ĵ _=>?_;rw[e0];refine Ç rfl fun Ĵ _=>by split_ifs<;>ring
    _=(Í r:ℝ)^2*∑ĵ∈D,∑Ĵ∈D,∑n∈bg.filter (fun n=>Ń ĵ Ĵ∣n),(1:ℝ)/(n:ℝ)^2:=by congr 1;rw[Ĺ];refine Ç rfl fun ĵ _=>?_;rw[Ĺ];refine Ç rfl fun Ĵ _=>by rw[Ţ]
    _≤(Í r:ℝ)^2*∑ĵ∈D,∑Ĵ∈D,2/(bG*(Ń ĵ Ĵ:ℝ)):=by refine É (Ë fun ĵ b3=>Ë fun Ĵ b2=>?_) (ò _);have ix:1≤Ń ĵ Ĵ:=eT (Nat.lcm_ne_zero (Ι ĵ b3).1.ne' (Ι Ĵ b2).1.ne');exact Ρ bG kh ⌊eL⌋₊ (Ń ĵ Ĵ) ix
    _=2*((Í r:ℝ)^2/bG)*∑ĵ∈D,∑Ĵ∈D,(1:ℝ)/(Ń ĵ Ĵ:ℝ):=by rw[Ù,Ù];refine Ç rfl fun ĵ _=>?_;rw[Ù,Ù];refine Ç rfl fun Ĵ _=>by ring
    _≤2*((Í r:ℝ)^2/bG)*Á (12*∑p∈P,(1:ℝ)/(p:ℝ)):=by gcongr;exact ε P hP D (fun d hd=>⟨(Ι d hd).1,(Ι d hd).2.1⟩)
   calc∫t in(-T)..T,‖∑n∈bg,a n*(n:ℂ)^(-(1+Æ*t))‖^2≤16*(T+eL)*(2*((Í r:ℝ)^2/bG)*Á (12*∑p∈P,(1:ℝ)/(p:ℝ))):=bu.trans (É ga (by positivity))
   _=32*(T+2*M*Ť^r)*((Í r:ℝ)^2/(M*Ğ^r))*Á (12*∑p∈P,(1:ℝ)/(p:ℝ)):=by ring
lemma ϐ(r:ℕ):(Í r:ℝ)≤(r:ℝ)^r:=by have h:Í r≤r^r:=Nat.factorial_le_pow r;exact_mod_cast h
lemma Α(m:ℕ)(hm:1≤ m):((m+1:ℝ)/(m:ℝ))^m≤Á 1:=by
 have bv:(0:ℝ)< m:=by exact_mod_cast hm
 have h1:(m+1:ℝ)/(m:ℝ)=1+1/(m:ℝ):=by field_simp
 rw[h1];calc(1+1/(m:ℝ))^m≤(Á (1/(m:ℝ)))^m:=Û (by positivity) (by linarith[Ý (1/(m:ℝ))]) m
 _=Á ((m:ℝ)*(1/(m:ℝ))):=(Đ _ _).symm
 _=Á 1:=by congr 1;field_simp
set_option maxHeartbeats 2000000 in lemma aF{È Å:ℝ}(ĩ:Á 10000≤È)(Ŷ:À Å^(480:ℕ)≤È)(ag:È≤Å){j:ℕ}(bK:2≤j){Ħ ũ:ℝ}(jr:∀k:ℕ,1≤k→À (if k=1 then È else Á ((k:ℝ)^(4*k)*À Å^(k-1)*À È))=if k=1 then À È else(k:ℝ)^(4*k)*À Å^(k-1)*À È)(χ:(99/100:ℝ)*((j:ℝ)^(4*j)*À Å^(j-1)*À È)≤Ħ)(cn:Ħ≤(j:ℝ)^(4*j+2)*À Å^j)(Ŋ:(99/100:ℝ)*(if j-1=1 then À È else((j-1:ℕ):ℝ)^(4*(j-1))*À Å^(j-2)*À È)≤ũ)(cm:ũ≤ if j-1=1 then À Å else((j-1:ℕ):ℝ)^(4*(j-1)+2)*À Å^(j-1)):let ç:ℝ:=((j-1:ℕ):ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ);let ź:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));let Ć:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*((j-1:ℕ):ℝ)));let r:ℕ:=⌈Ħ/ũ⌉₊;1≤r∧Ħ≤(r:ℝ)*ũ∧Á (-2*ź*Ħ)*Á (2*Ć*(r:ℝ)*ũ)*((Í r:ℝ)^2)*Á ((r:ℝ)/ç)≤Á (-Ħ/(30*(j:ℝ)*((j-1:ℕ):ℝ))):=by
 intro ç ź Ć r;have as:0<È:=Ó (Î _) ĩ;have eZ:0<Å:=Ó as ag;have bz:10000≤À È:=by rw[←Ĭ 10000];exact Ô (Î _) ĩ
 have be:10000≤À Å:=Ê bz (Ô as ag);have Ϻ:0<À È:=by linarith only[bz]
 have Ϟ:0<À Å:=by linarith only[be]
 have Ė:(0:ℝ)<j:=by exact_mod_cast(by omega:0<j)
 have ĸ:(0:ℝ)<(j-1:ℕ):=by exact_mod_cast(by omega:0<j-1)
 have Ņ:((j-1:ℕ):ℝ)=(j:ℝ)-1:=by
  have:((j-1:ℕ):ℝ)+1=(j:ℝ):=by exact_mod_cast ā (by omega:1≤j)
  linarith only[this]
 have bw:480*À (À Å)≤À È:=by have h1:=Ô (by positivity) Ŷ;rw[ī]at h1;push_cast at h1;exact h1
 set jb:=(j:ℝ)^(4*j)*À Å^(j-1)*À È;set jA:=(j:ℝ)^(4*j+2)*À Å^j;set az:=if j-1=1 then À È else((j-1:ℕ):ℝ)^(4*(j-1))*À Å^(j-2)*À È;set dH:=if j-1=1 then À Å else((j-1:ℕ):ℝ)^(4*(j-1)+2)*À Å^(j-1);have ń:10000≤az:=by
  by_cases h2:j-1=1;·simp only[az,bb h2];linarith
  ·simp only[az,Ļ h2];have h1:(1:ℝ)≤((j-1:ℕ):ℝ)^(4*(j-1)):=ì (by exact_mod_cast(by omega:1≤j-1));have ca:(1:ℝ)≤À Å^(j-2):=ì (by linarith);calc(10000:ℝ)=1*1*10000:=by ring
   _≤((j-1:ℕ):ℝ)^(4*(j-1))*À Å^(j-2)*À È:=by gcongr
 have Θ:0<ũ:=by linarith
 have bx:dH≤Ħ/(1000*(j:ℝ)*((j-1:ℕ):ℝ)):=by
  rw[ĥ (by positivity)];by_cases h2:j=2;·subst h2;simp only[jb,dH,show 2-1=1 by rfl,cK]at χ⊢;norm_num at χ⊢;nlinarith only[bz,be,χ]
  ·have lI:3≤j:=by omega
   have dZ:j-1≠1:=by omega
   simp only[dH,Ļ dZ];have jg:((j-1:ℕ):ℝ)^(4*(j-1)+2)≤(j:ℝ)^(4*j-2):=by
    have h1:((j-1:ℕ):ℝ)≤(j:ℝ):=by exact_mod_cast ŋ j 1
    have h2:4*(j-1)+2=4*j-2:=by omega
    rw[h2];exact Û ĸ.le h1 _
   have iA:(j:ℝ)^(4*j-2)*(j:ℝ)^2=(j:ℝ)^(4*j):=by rw[←hE];congr 1;omega
   have cY:((j-1:ℕ):ℝ)≤(j:ℝ):=by exact_mod_cast ŋ j 1
   have h1:((j-1:ℕ):ℝ)^(4*(j-1)+2)*(1000*(j:ℝ)*((j-1:ℕ):ℝ))≤1000*(j:ℝ)^(4*j):=by
    calc((j-1:ℕ):ℝ)^(4*(j-1)+2)*(1000*(j:ℝ)*((j-1:ℕ):ℝ))≤(j:ℝ)^(4*j-2)*(1000*(j:ℝ)*(j:ℝ)):=by gcongr
    _=1000*((j:ℝ)^(4*j-2)*(j:ℝ)^2):=by ring
    _=1000*(j:ℝ)^(4*j):=by rw[iA]
   have h2:1000*(j:ℝ)^(4*j)*À Å^(j-1)≤(99/100:ℝ)*jb:=by
    simp only[jb];have cV:0≤(j:ℝ)^(4*j)*À Å^(j-1):=by positivity
    nlinarith only[cV,bz]
   calc((j-1:ℕ):ℝ)^(4*(j-1)+2)*À Å^(j-1)*(1000*(j:ℝ)*((j-1:ℕ):ℝ))=((j-1:ℕ):ℝ)^(4*(j-1)+2)*(1000*(j:ℝ)*((j-1:ℕ):ℝ))*À Å^(j-1):=by ring
   _≤1000*(j:ℝ)^(4*j)*À Å^(j-1):=by gcongr
   _≤(99/100:ℝ)*jb:=h2
   _≤Ħ:=χ
 have bk:ũ≤Ħ/(1000*(j:ℝ)*((j-1:ℕ):ℝ)):=Ê cm bx;have Ę:1000*ũ≤Ħ:=by
  have lH:(1:ℝ)≤(j:ℝ)*((j-1:ℕ):ℝ):=by
   have h1:(1:ℝ)≤(j:ℝ):=by exact_mod_cast(by omega:1≤j)
   have h2:(1:ℝ)≤((j-1:ℕ):ℝ):=by exact_mod_cast(by omega:1≤j-1)
   nlinarith only[ĸ,Ņ,h2]
  have h1:=(ĥ (by positivity:(0:ℝ)<1000*(j:ℝ)*((j-1:ℕ):ℝ))).1 bk;nlinarith only[lH,h1,Ŋ,ń]
 have aK:0<Ħ:=by linarith
 have h_:1≤r:=ÿ.2 (hN (by linarith) Θ);have bq:Ħ≤(r:ℝ)*ũ:=(ē Θ).1 (Ž _);have Ϸ:(r:ℝ)*ũ≤Ħ+ũ:=by have h1:(r:ℝ)<Ħ/ũ+1:=Nat.ceil_lt_add_one (ϰ (by linarith) Θ.le);have h2:(r:ℝ)*ũ<(Ħ/ũ+1)*ũ:=mul_lt_mul_of_pos_right h1 Θ;rw[mo,div_mul_cancel₀ _ Θ.ne',aB]at h2;exact h2.le
 refine⟨h_,bq,?_⟩;have bF:100≤È^(1/12:ℝ)/À Å^(1/3:ℝ):=by
  rw[ĥ (by positivity)];have h1:À Å^(1/3:ℝ)≤È^(1/1440:ℝ):=by
   have jM:À Å^(1/3:ℝ)=(À Å^(480:ℕ))^(1/1440:ℝ):=by rw[←Ψ,←bN Ϟ.le];norm_num
   rw[jM];exact eS (by positivity) Ŷ (by norm_num)
  have h2:100*È^(1/1440:ℝ)≤È^(1/12:ℝ):=by
   have ku:(100:ℝ)≤È^(119/1440:ℝ):=by
    rw[ϧ as];have:(100:ℝ)≤À È*(119/1440:ℝ):=by linarith
    linarith[Ý (À È*(119/1440:ℝ))]
   calc 100*È^(1/1440:ℝ)≤È^(119/1440:ℝ)*È^(1/1440:ℝ):=by gcongr
   _=È^((119/1440:ℝ)+1/1440):=(bO as _ _).symm
   _=È^(1/12:ℝ):=by congr 1;norm_num
  nlinarith only[h1,h2]
 have ύ:100*((j-1:ℕ):ℝ)^2≤ç:=by show 100*((j-1:ℕ):ℝ)^2≤((j-1:ℕ):ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ);rw[aN];have cV:0≤((j-1:ℕ):ℝ)^2:=ò _;nlinarith only[bF]
 have dr:0<ç:=by positivity
 have cr:(0:ℝ)<r:=by exact_mod_cast h_
 have iH:((Í r:ℝ)^2)≤Á (2*(r:ℝ)*À (r:ℝ)):=by
  have h1:(Í r:ℝ)^2≤((r:ℝ)^r)^2:=Û (by positivity) (ϐ r) 2;have h2:((r:ℝ)^r)^2=Á (2*(r:ℝ)*À (r:ℝ)):=by rw[←mj,←Ψ,ϧ cr];congr 1;push_cast;ring
  rw[←h2];exact h1
 have dI:2*ź-2*Ć=1/(12*(j:ℝ)*((j-1:ℕ):ℝ)):=by
  simp only[ź,Ć];have Ľ:(j:ℝ)-((j-1:ℕ):ℝ)=1:=by
   have:((j-1:ℕ):ℝ)+1=(j:ℝ):=by exact_mod_cast ā (by omega:1≤j)
   linarith only[Ņ]
  field_simp;linarith only[Ņ]
 have c8:2*Ć≤1/2:=by
  simp only[Ć];have:(0:ℝ)≤1/(2*((j-1:ℕ):ℝ)):=by positivity
  linarith only[this]
 have fC:2*Ć*ũ≤Ħ/(200*(j:ℝ)*((j-1:ℕ):ℝ)):=by
  calc 2*Ć*ũ≤(1/2)*(Ħ/(1000*(j:ℝ)*((j-1:ℕ):ℝ))):=by refine Œ c8 bk Θ.le (by norm_num)
  _=Ħ/(2000*(j:ℝ)*((j-1:ℕ):ℝ)):=by ring
  _≤Ħ/(200*(j:ℝ)*((j-1:ℕ):ℝ)):=by
   have aK:0<Ħ:=by linarith only[Ŋ,ń,Ę]
   rw[Ď (by positivity) (by positivity)];nlinarith only[ϯ Ė ĸ,aK,ĸ,Ņ,Ŋ,Ė,ń,Ę]
 have h9:(r:ℝ)*ũ≤(1001/1000:ℝ)*Ħ:=by linarith
 have el:(r:ℝ)/ç≤Ħ/(200*(j:ℝ)*((j-1:ℕ):ℝ)):=by
  have aU:(j:ℝ)≤2*((j-1:ℕ):ℝ):=by
   have:((j-1:ℕ):ℝ)+1=(j:ℝ):=by exact_mod_cast ā (by omega:1≤j)
   have:(1:ℝ)≤((j-1:ℕ):ℝ):=by exact_mod_cast(by omega:1≤j-1)
   linarith only[Ņ,this]
  have fT:400*(j:ℝ)*((j-1:ℕ):ℝ)≤ũ*ç:=by
   have lh:(9900:ℝ)≤ũ:=by linarith only[Ŋ,ń]
   nlinarith only[ò ((j-1:ℕ):ℝ),Ņ,ύ,Ŋ,ń,aU]
  have h1:(r:ℝ)/ç≤((1001/1000:ℝ)*Ħ)/(ũ*ç):=by
   rw[Ď dr (by positivity)];have:(r:ℝ)*ũ≤(1001/1000:ℝ)*Ħ:=by linarith only[Ę,Ϸ]
   nlinarith only[Ę,Ϸ,ύ]
  calc(r:ℝ)/ç≤((1001/1000:ℝ)*Ħ)/(ũ*ç):=h1
  _≤((1001/1000:ℝ)*Ħ)/(400*(j:ℝ)*((j-1:ℕ):ℝ)):=by gcongr
  _≤Ħ/(200*(j:ℝ)*((j-1:ℕ):ℝ)):=by rw[Ď (by positivity) (by positivity)];nlinarith only[ϯ Ė ĸ,aK,Ņ,aU,Ŋ,Ė,ĸ,ń,Ę]
 have gN:2*(r:ℝ)*À (r:ℝ)≤Ħ/(30*(j:ℝ)*((j-1:ℕ):ℝ)):=by
  have bV:(r:ℝ)≤2*jA/az:=by
   have h1:(r:ℝ)*ũ≤(1001/1000:ℝ)*Ħ:=by linarith only[Ę,Ϸ]
   have h2:(99/100:ℝ)*az≤ũ:=Ŋ;have cu:0<az:=by linarith only[ń]
   rw[ĥ cu];nlinarith only[cn,Ŋ,ń,Ę,Ϸ]
  have d2:65*(j:ℝ)*((j-1:ℕ):ℝ)*À (r:ℝ)≤ũ:=by
   by_cases h2:j=2
   ·subst h2;simp only[jA,az,show 2-1=1 by rfl,cK]at bV Ŋ⊢;have gh:(r:ℝ)≤2048*À Å^2:=by
     have:2*((2:ℝ)^(4*2+2)*À Å^2)/À È≤2048*À Å^2:=by rw[ē Ϻ];norm_num;nlinarith only[ò (À Å),bz]
     exact Ê bV this
    have d3:À (r:ℝ)≤8+2*À (À Å):=by
     have h1:À (r:ℝ)≤À (2048*À Å^2):=Ô cr gh;rw[Ĝ (by norm_num) (by positivity),ī]at h1;have i6:À 2048≤8:=by
      have lO:(2048:ℝ)≤Á 8:=by
       have cF:(2:ℝ)^8≤Á 8:=by
        have:=Ý (1:ℝ);calc(2:ℝ)^8≤(Á 1)^8:=Û (by norm_num) (by linarith only[this]) 8
        _=Á 8:=by rw[←Đ];norm_num
       have ca:(2048:ℝ)≤(27/10:ℝ)^8:=by norm_num
       have kc:(27/10:ℝ)≤Á 1:=by have:=Real.exp_one_gt_d9;linarith only[this]
       calc(2048:ℝ)≤(27/10:ℝ)^8:=ca
       _≤(Á 1)^8:=Û (by norm_num) kc 8
       _=Á 8:=by rw[←Đ];norm_num
      rw[←Ĭ 8];exact Ô (by norm_num) lO
     push_cast at h1;linarith only[h1,i6]
    norm_num at Ŋ⊢;nlinarith only[bz,bw,d3,Ŋ]
   ·have lI:3≤j:=by omega
    have dZ:j-1≠1:=by omega
    simp only[jA,az,Ļ dZ]at bV Ŋ⊢;have jK:(j:ℝ)^(4*j+2)/((j-1:ℕ):ℝ)^(4*(j-1))≤Á 4*(j:ℝ)^6:=by
     have h1:(j:ℝ)^(4*j+2)=(j:ℝ)^(4*(j-1))*(j:ℝ)^6:=by rw[←hE];congr 1;omega
     rw[h1,mul_div_right_comm,←hK];have h2:((j:ℝ)/((j-1:ℕ):ℝ))^(4*(j-1))=(((j:ℝ)/((j-1:ℕ):ℝ))^(j-1))^4:=by rw[Ζ,mj]
     rw[h2];have h3:((j:ℝ)/((j-1:ℕ):ℝ))^(j-1)≤Á 1:=by
      have b4:(j:ℝ)=((j-1:ℕ):ℝ)+1:=by exact_mod_cast(ā (by omega:1≤j)).symm
      rw[b4];exact Α (j-1) (by omega)
     have h4:(((j:ℝ)/((j-1:ℕ):ℝ))^(j-1))^4≤Á 4:=by
      calc _≤(Á 1)^4:=Û (by positivity) h3 4
      _=Á 4:=by rw[←Đ];norm_num
     gcongr
    have gg:(r:ℝ)≤2*Á 4*(j:ℝ)^6*À Å^2:=by
     have h':À Å^j=À Å^(j-2)*À Å^2:=by rw[←hE];congr 1;omega
     have dc:2*((j:ℝ)^(4*j+2)*À Å^j)/(((j-1:ℕ):ℝ)^(4*(j-1))*À Å^(j-2)*À È)=2*((j:ℝ)^(4*j+2)/((j-1:ℕ):ℝ)^(4*(j-1)))*(À Å^2/À È):=by rw[h'];field_simp
     rw[dc]at bV;have mw:À Å^2/À È≤À Å^2:=fM (by positivity) (by linarith only[bz]);calc(r:ℝ)≤2*((j:ℝ)^(4*j+2)/((j-1:ℕ):ℝ)^(4*(j-1)))*(À Å^2/À È):=bV
     _≤2*(Á 4*(j:ℝ)^6)*À Å^2:=by gcongr
     _=2*Á 4*(j:ℝ)^6*À Å^2:=by ring
    have d3:À (r:ℝ)≤5+6*À (j:ℝ)+2*À (À Å):=by
     have h1:=Ô cr gg;rw[Ĝ (by positivity) (by positivity),Ĝ (by positivity) (by positivity),Ĝ (by norm_num) (Î _).ne',Ĭ,ī,ī]at h1;have lF:À 2≤1:=by linarith only[Þ (by norm_num:(0:ℝ)<2)]
     push_cast at h1;linarith only[h1,lF]
    have gy:À (j:ℝ)≤(j:ℝ):=by linarith only[Þ Ė,Ė]
    have gx:À (À Å)≤À Å:=by linarith only[Þ Ϟ,Ϟ]
    have ϻ:(2:ℝ)≤((j-1:ℕ):ℝ):=by exact_mod_cast(by omega:2≤j-1)
    have fU:(j:ℝ)≤2*((j-1:ℕ):ℝ):=by
     have:((j-1:ℕ):ℝ)+1=(j:ℝ):=by exact_mod_cast ā (by omega:1≤j)
     linarith only[Ņ,ϻ]
    have iB:((j-1:ℕ):ℝ)^8≤((j-1:ℕ):ℝ)^(4*(j-1)):=ý (by linarith only[ϻ]) (by omega);have fq:À Å≤À Å^(j-2):=by
     calc À Å=À Å^1:=(mi _).symm
     _≤À Å^(j-2):=ý (by linarith only[be]) (by omega)
    have e9:9900*((j-1:ℕ):ℝ)^8*À Å≤ũ:=by
     calc 9900*((j-1:ℕ):ℝ)^8*À Å=(99/100:ℝ)*(((j-1:ℕ):ℝ)^8*À Å*10000):=by ring
     _≤(99/100:ℝ)*(((j-1:ℕ):ℝ)^(4*(j-1))*À Å^(j-2)*À È):=by gcongr
     _≤ũ:=Ŋ
    have dN:65*(j:ℝ)*((j-1:ℕ):ℝ)*(5+6*(j:ℝ)+2*À Å)≤9900*((j-1:ℕ):ℝ)^8*À Å:=by
     have gA:((j-1:ℕ):ℝ)^3≤((j-1:ℕ):ℝ)^8:=ý (by linarith only[ϻ]) (by norm_num);have h1:65*(j:ℝ)*((j-1:ℕ):ℝ)≤130*((j-1:ℕ):ℝ)^2:=by nlinarith only[fU,ĸ]
     have h2:5+6*(j:ℝ)+2*À Å≤15*((j-1:ℕ):ℝ)*À Å:=by nlinarith only[fU,ϻ,be]
     calc 65*(j:ℝ)*((j-1:ℕ):ℝ)*(5+6*(j:ℝ)+2*À Å)≤(130*((j-1:ℕ):ℝ)^2)*(15*((j-1:ℕ):ℝ)*À Å):=Œ h1 h2 (by positivity) (by positivity)
     _=1950*((j-1:ℕ):ℝ)^3*À Å:=by ring
     _≤9900*((j-1:ℕ):ℝ)^8*À Å:=by nlinarith only[gA,Ϟ,ϭ ĸ.le 3]
    have fi:0≤65*(j:ℝ)*((j-1:ℕ):ℝ):=by positivity
    nlinarith only[d3,gy,gx,dN,e9,fi]
  have h1:2*(r:ℝ)*À (r:ℝ)≤(2002/1000:ℝ)*Ħ*(À (r:ℝ)/ũ):=by
   have ll:(r:ℝ)*ũ≤(1001/1000:ℝ)*Ħ:=h9;have d1:0≤À (r:ℝ):=Ĩ (by exact_mod_cast h_);have lm:(2002/1000:ℝ)*Ħ*(À (r:ℝ)/ũ)=((2002/1000:ℝ)*Ħ*À (r:ℝ))/ũ:=by ring
   rw[lm,ĥ Θ];nlinarith only[ll,d1]
  have h2:À (r:ℝ)/ũ≤1/(65*(j:ℝ)*((j-1:ℕ):ℝ)):=by rw[Ď Θ (by positivity),aB];linarith only[d2]
  calc 2*(r:ℝ)*À (r:ℝ)≤(2002/1000:ℝ)*Ħ*(1/(65*(j:ℝ)*((j-1:ℕ):ℝ))):=h1.trans (É h2 (by positivity))
  _≤Ħ/(30*(j:ℝ)*((j-1:ℕ):ℝ)):=by rw[mI,Ď (by positivity) (by positivity)];nlinarith only[ϯ Ė ĸ,aK,ĸ,Ņ,Ŋ,Ė,ń,Ę]
 calc Á (-2*ź*Ħ)*Á (2*Ć*(r:ℝ)*ũ)*((Í r:ℝ)^2)*Á ((r:ℝ)/ç)≤Á (-2*ź*Ħ)*Á (2*Ć*(r:ℝ)*ũ)*Á (2*(r:ℝ)*À (r:ℝ))*Á ((r:ℝ)/ç):=by gcongr
 _=Á (-2*ź*Ħ+2*Ć*((r:ℝ)*ũ)+2*(r:ℝ)*À (r:ℝ)+(r:ℝ)/ç):=by rw[←ĉ,←ĉ,←ĉ];congr 1;ring
 _≤Á (-Ħ/(30*(j:ℝ)*((j-1:ℕ):ℝ))):=by
  apply æ.2;have c7:0≤2*Ć:=by
   simp only[Ć];have:(1:ℝ)≤((j-1:ℕ):ℝ):=by exact_mod_cast(by omega:1≤j-1)
   have:1/(2*((j-1:ℕ):ℝ))≤1/2:=by rw[Ď (by positivity) (by norm_num)];linarith only[this]
   linarith only[this]
  have dQ:2*Ć*((r:ℝ)*ũ)≤2*Ć*Ħ+2*Ć*ũ:=by nlinarith only[Ϸ,c7]
  have dk:-2*ź*Ħ+2*Ć*Ħ=-Ħ/(12*(j:ℝ)*((j-1:ℕ):ℝ)):=by
   have:-2*ź*Ħ+2*Ć*Ħ=-(2*ź-2*Ć)*Ħ:=by ring
   rw[this,dI];ring
  have iF:-Ħ/(12*(j:ℝ)*((j-1:ℕ):ℝ))+Ħ/(200*(j:ℝ)*((j-1:ℕ):ℝ))+Ħ/(30*(j:ℝ)*((j-1:ℕ):ℝ))+Ħ/(200*(j:ℝ)*((j-1:ℕ):ℝ))=-(1/12-1/200-1/30-1/200)*(Ħ/((j:ℝ)*((j-1:ℕ):ℝ))):=by ring
  have fa:-Ħ/(30*(j:ℝ)*((j-1:ℕ):ℝ))=-(1/30)*(Ħ/((j:ℝ)*((j-1:ℕ):ℝ))):=by ring
  have f_:0≤Ħ/((j:ℝ)*((j-1:ℕ):ℝ)):=by positivity
  linarith only[fC,el,gN,dQ,dk,iF,fa,f_]
lemma Ŏ{Ğ Ť H:ℝ}(ϊ:1≤Ğ)(hH:1≤H)(aT:Ť≤Ğ*Á (1/H))(P:ė ℕ)(hP:∀p∈P,Ğ≤(p:ℝ)∧(p:ℝ)≤Ť):∑p∈P,(1:ℝ)/(p:ℝ)≤3:=by
 have gl:0<Ğ:=by linarith
 have Ľ:P⊆Ä ⌈Ğ⌉₊ ⌊Ť⌋₊:=fun p hp=>Ã.2 ⟨Ö.2 (hP p hp).1,(Ð (by linarith[(hP p hp).1,(hP p hp).2])).2 (hP p hp).2⟩;have c0:(P.card:ℝ)≤3*Ğ:=by
  have h1:(P.card:ℝ)≤((Ä ⌈Ğ⌉₊ ⌊Ť⌋₊).card:ℝ):=by exact_mod_cast ĕ Ľ
  rw[ϔ]at h1;by_cases ϲ:⌈Ğ⌉₊≤⌊Ť⌋₊+1
  ·rw[Η ϲ]at h1;push_cast at h1;have ha:Ğ≤(⌈Ğ⌉₊:ℝ):=Ž Ğ;have hb:(⌊Ť⌋₊:ℝ)≤Ğ*Á (1/H):=by
    by_cases h0:0≤Ť;·exact(Ċ h0).trans aT
    ·rw[Nat.floor_of_nonpos (by linarith)];push_cast;positivity
   have he:Á (1/H)-1≤2*(1/H):=ć (by positivity) (ö hH (by linarith));have jo:Á (1/H)≤3:=by have:(1:ℝ)/H≤1:=ö hH (by linarith);linarith
   have jt:(1:ℝ)/H≤1:=ö hH (by linarith);have fT:Ğ*(Á (1/H)-1)≤Ğ*2:=É (by linarith) (by linarith);nlinarith only[ϊ,h1,ha,hb,fT]
  ·have:⌊Ť⌋₊+1-⌈Ğ⌉₊=0:=ϣ (by omega);rw[this]at h1;push_cast at h1;linarith
 calc∑p∈P,(1:ℝ)/(p:ℝ)≤∑_p∈P,(1/Ğ):=Ë fun p hp=>ß gl (hP p hp).1
 _=(P.card:ℝ)*(1/Ğ):=by simp
 _≤(3*Ğ)*(1/Ğ):=by gcongr
 _=3:=by field_simp
lemma bf:Á 36≤(10:ℝ)^18:=by
 have h1:Á 36=(Á 1)^36:=by rw[←Đ];norm_num
 rw[h1];have kb:Á 1≤3:=by have:=dC;linarith
 calc(Á 1)^36≤(3:ℝ)^36:=Û (Î _).le kb 36
 _≤(10:ℝ)^18:=by norm_num
set_option maxHeartbeats 600000 in lemma aQ(È Å Hj:ℝ)(j v:ℕ)(Pj Qj:ℕ→ℝ)(ĩ:Á 10000≤È)(ag:È≤Å)(bK:2≤j)(ϫ:Hj=(j:ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ))(fF:1≤Hj)(Ż:À (Pj j)=(j:ℝ)^(4*j)*À Å^(j-1)*À È)(ļ:À (Qj j)=(j:ℝ)^(4*j+2)*À Å^j)(hv:v∈Ä ⌊Hj*À (Pj j)⌋₊ ⌊Hj*À (Qj j)⌋₊):(2*Hj*À (Qj j))^3*Á (-((v:ℝ)/Hj)/(30*(j:ℝ)*((j-1:ℕ):ℝ)))≤(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by
 have as:0<È:=Ó (Î _) ĩ;have eZ:0<Å:=Ó as ag;have bz:10000≤À È:=by have:=Ô (Î _) ĩ;rwa[Ĭ]at this
 have be:10000≤À Å:=Ê bz (Ô as ag);have Ϻ:0<À È:=by linarith
 have Ϟ:0<À Å:=by linarith
 have Ė:(0:ℝ)<(j:ℝ):=by exact_mod_cast(by omega:0<j)
 have ĸ:(0:ℝ)<((j-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<j-1)
 have Ŝ:0<Hj:=by linarith
 have χ:(99/100:ℝ)*((j:ℝ)^(4*j)*À Å^(j-1)*À È)≤(v:ℝ)/Hj:=by
  have h1:(⌊Hj*À (Pj j)⌋₊:ℝ)≤(v:ℝ):=by exact_mod_cast(Ã.1 hv).1
  have h2:Hj*À (Pj j)-1≤(v:ℝ):=by linarith[Į (Hj*À (Pj j))]
  have h3:À (Pj j)-1/Hj≤(v:ℝ)/Hj:=by
   have:(Hj*À (Pj j)-1)/Hj≤(v:ℝ)/Hj:=ð h2 Ŝ.le;have dc:(Hj*À (Pj j)-1)/Hj=À (Pj j)-1/Hj:=by field_simp
   linarith
  rw[Ż]at h3;have fB:(100:ℝ)≤(j:ℝ)^(4*j)*À Å^(j-1)*À È:=by
   have cF:(1:ℝ)≤(j:ℝ)^(4*j):=ì (by exact_mod_cast(by omega:1≤j));have ca:(1:ℝ)≤À Å^(j-1):=ì (by linarith);calc(100:ℝ)≤1*1*10000:=by norm_num
   _≤(j:ℝ)^(4*j)*À Å^(j-1)*À È:=by gcongr
  have ϟ:1/Hj≤1:=ö fF Ŝ.le;linarith
 have iy:0<À (Qj j):=by rw[ļ];positivity
 have d4:À ((2*Hj*À (Qj j))^3*(È^(1/12:ℝ)*(j:ℝ)^2))≤((v:ℝ)/Hj)/(30*(j:ℝ)*((j-1:ℕ):ℝ)):=by
  have kn:Hj≤(j:ℝ)^2*È^(1/12:ℝ):=by rw[ϫ];exact fM (by positivity) (ō (by linarith) (by norm_num))
  have h1:(2*Hj*À (Qj j))^3*(È^(1/12:ℝ)*(j:ℝ)^2)≤8*(j:ℝ)^8*È^(1/3:ℝ)*À (Qj j)^3:=by
   have hp:(È^(1/12:ℝ))^3*È^(1/12:ℝ)=È^(1/3:ℝ):=by rw[←Ψ,←bN as.le,←bO as];congr 1;norm_num
   calc(2*Hj*À (Qj j))^3*(È^(1/12:ℝ)*(j:ℝ)^2)≤(2*((j:ℝ)^2*È^(1/12:ℝ))*À (Qj j))^3*(È^(1/12:ℝ)*(j:ℝ)^2):=by gcongr
   _=8*(j:ℝ)^8*((È^(1/12:ℝ))^3*È^(1/12:ℝ))*À (Qj j)^3:=by ring
   _=8*(j:ℝ)^8*È^(1/3:ℝ)*À (Qj j)^3:=by rw[hp]
  have iw:À ((2*Hj*À (Qj j))^3*(È^(1/12:ℝ)*(j:ℝ)^2))≤À 8+8*À (j:ℝ)+(1/3:ℝ)*À È+3*À (À (Qj j)):=by
   calc À ((2*Hj*À (Qj j))^3*(È^(1/12:ℝ)*(j:ℝ)^2))≤À (8*(j:ℝ)^8*È^(1/3:ℝ)*À (Qj j)^3):=Ô (by positivity) h1
   _=À 8+8*À (j:ℝ)+(1/3:ℝ)*À È+3*À (À (Qj j)):=by rw[Ĝ (by positivity) (by positivity),Ĝ (by positivity) (by positivity),Ĝ (by norm_num) (by positivity),ī,Real.log_rpow as,ī];push_cast;ring
  have d5:À (À (Qj j))≤(4*(j:ℝ)+2)*À (j:ℝ)+(j:ℝ)*À (À Å):=by rw[ļ,Ĝ (by positivity) (by positivity),ī,ī];push_cast;linarith only[]
  have lE:À 8≤8:=by linarith only[Þ (by norm_num:(0:ℝ)<8)]
  have gy:À (j:ℝ)≤(j:ℝ):=by linarith only[Þ Ė,Ė]
  have gx:À (À Å)≤À Å:=by linarith[Þ Ϟ]
  have fo:À ((2*Hj*À (Qj j))^3*(È^(1/12:ℝ)*(j:ℝ)^2))≤8+(12*(j:ℝ)+14)*(j:ℝ)+(1/3:ℝ)*À È+3*(j:ℝ)*À Å:=by nlinarith only[iw,d5,lE,gy,gx]
  have ff:(1/2:ℝ)*(j:ℝ)^2*À Å*À È≤((v:ℝ)/Hj)/(30*(j:ℝ)*((j-1:ℕ):ℝ)):=by
   rw[ĥ (by positivity)];have cY:((j-1:ℕ):ℝ)≤(j:ℝ):=by exact_mod_cast ŋ j 1
   have gC:16*(j:ℝ)^4≤(j:ℝ)^(4*j):=by
    have cF:(j:ℝ)^(4*j)=(j:ℝ)^4*(j:ℝ)^(4*j-4):=by rw[←hE];congr 1;omega
    have ca:(16:ℝ)≤(j:ℝ)^(4*j-4):=by
     calc(16:ℝ)=(2:ℝ)^4:=by norm_num
     _≤(j:ℝ)^4:=Û (by norm_num) (by exact_mod_cast bK) 4
     _≤(j:ℝ)^(4*j-4):=ý (by exact_mod_cast(by omega:1≤j)) (by omega)
    rw[cF];nlinarith only[ϭ Ė.le 4,ca,Ė]
   have fq:À Å≤À Å^(j-1):=by
    calc À Å=À Å^1:=(mi _).symm
    _≤À Å^(j-1):=ý (by linarith) (by omega)
   calc(1/2:ℝ)*(j:ℝ)^2*À Å*À È*(30*(j:ℝ)*((j-1:ℕ):ℝ))=15*((j:ℝ)^3*((j-1:ℕ):ℝ))*À Å*À È:=by ring
   _≤15*(j:ℝ)^4*À Å*À È:=by
    have:(j:ℝ)^3*((j-1:ℕ):ℝ)≤(j:ℝ)^4:=by nlinarith only[ϭ Ė.le 3,cY,Ė]
    gcongr
   _≤(99/100:ℝ)*(j:ℝ)^(4*j)*À Å^(j-1)*À È:=by
    have mE:15*(j:ℝ)^4≤(99/100:ℝ)*(j:ℝ)^(4*j):=by nlinarith only[gC,ϭ Ė.le 4]
    gcongr
   _=(99/100:ℝ)*((j:ℝ)^(4*j)*À Å^(j-1)*À È):=by ring
   _≤(v:ℝ)/Hj:=χ
  have cZ:(4:ℝ)≤(j:ℝ)^2:=by
   have:(2:ℝ)≤(j:ℝ):=by exact_mod_cast bK
   nlinarith only[this]
  have kd:8+(12*(j:ℝ)+14)*(j:ℝ)+(1/3:ℝ)*À È+3*(j:ℝ)*À Å≤(1/2:ℝ)*(j:ℝ)^2*À Å*À È:=by
   have h1:(j:ℝ)≤(j:ℝ)^2:=by
    have:(1:ℝ)≤(j:ℝ):=by exact_mod_cast(by omega:1≤j)
    nlinarith only[this]
   have h2:10000*(j:ℝ)^2*À Å≤(j:ℝ)^2*À Å*À È:=by nlinarith only[bz,ϯ (ă Ė 2) Ϟ]
   have h3:10000*(j:ℝ)^2*À È≤(j:ℝ)^2*À Å*À È:=by nlinarith only[be,ϯ (ă Ė 2) Ϻ]
   have h4:10000*(j:ℝ)^2≤(j:ℝ)^2*À Å:=by nlinarith only[be,ă Ė 2]
   have h5:(j:ℝ)*À Å≤(j:ℝ)^2*À Å:=Õ h1 Ϟ.le;have h6:À È≤(j:ℝ)^2*À È:=by nlinarith only[cZ,Ϻ]
   linarith only[h1,h2,h3,h4,h5,h6,cZ,show(12*(j:ℝ)+14)*(j:ℝ)=12*(j:ℝ)^2+14*(j:ℝ)by ring]
  linarith only[fo,ff,kd]
 have h1:(2*Hj*À (Qj j))^3*(È^(1/12:ℝ)*(j:ℝ)^2)≤Á (((v:ℝ)/Hj)/(30*(j:ℝ)*((j-1:ℕ):ℝ))):=by rw[←ñ (by positivity:(0:ℝ)<(2*Hj*À (Qj j))^3*(È^(1/12:ℝ)*(j:ℝ)^2))];exact æ.2 d4
 have h2:(2*Hj*À (Qj j))^3*Á (-((v:ℝ)/Hj)/(30*(j:ℝ)*((j-1:ℕ):ℝ)))≤1/(È^(1/12:ℝ)*(j:ℝ)^2):=by rw[eP,τ,ĥ (by positivity)];have:=Õ h1 (Î (-(((v:ℝ)/Hj)/(30*(j:ℝ)*((j-1:ℕ):ℝ))))).le;rw[←ĉ,add_neg_cancel,bP]at this;linarith only[show(2*Hj*À (Qj j))^3*(Á (((v:ℝ)/Hj)/(30*(j:ℝ)*((j-1:ℕ):ℝ))))⁻¹*(È^(1/12:ℝ)*(j:ℝ)^2)=(2*Hj*À (Qj j))^3*(È^(1/12:ℝ)*(j:ℝ)^2)*Á (-(((v:ℝ)/Hj)/(30*(j:ℝ)*((j-1:ℕ):ℝ))))by rw[τ];ring,this]
 have jq:(1:ℝ)≤À Å^(1/3:ℝ):=ō (by linarith) (by norm_num);calc _≤1/(È^(1/12:ℝ)*(j:ℝ)^2):=h2
 _=(1/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by ring
 _≤(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by gcongr
set_option maxHeartbeats 8000000 in lemma φ:(∃C a' a_:ℝ,0<C∧∀X È Å T:ℝ,a_≤X→a'≤È→À Å^(480:ℕ)≤È→È≤Å→Å≤Á (é (À X))→1≤T→T≤X/2→let Pj:ℕ→ℝ:=fun j=>if j=1 then È else Á ((j:ℝ)^(4*j)*À Å^(j-1)*À È);let Qj:ℕ→ℝ:=fun j=>if j=1 then Å else Á ((j:ℝ)^(4*j+2)*À Å^j);let ġ:ė ℕ:=(Ä 1 ⌊é (À X)⌋₊).filter (fun j=>Qj j≤Á (é (À X)));let S:cg ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→Qj j≤Á (é (À X))→∃p:ℕ,p.Prime∧p∣n∧Pj j≤p∧(p:ℝ)≤Qj j};∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀Ġ:cg ℝ,Ă Ġ→Ġ⊆ê (-T) T→let ã:ℕ→ℝ→Prop:=fun j t=>let Hj:ℝ:=(j:ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ);let ź:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));∀v∈Ä ⌊Hj*À (Pj j)⌋₊ ⌊Hj*À (Qj j)⌋₊,‖∑p∈((Ä ⌈Max.max (Pj j) (Á ((v:ℝ)/Hj))⌉₊ ⌊Min.min (Qj j) (Á (((v+1:ℕ):ℝ)/Hj))⌋₊).filter ë),f p*(p:ℂ)^(-(1+Æ*t))‖≤Á (-ź*(v:ℝ)/Hj);∀j∈ġ,2≤j→∫t in{t∈Ġ|ã j t∧∀i∈ġ,i<j→¬ã i t},‖∑n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Æ*t))‖^2≤C*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2)):=by
 refine⟨(10:ℝ)^24,Á 10000,Á (Á 1000),by positivity,fun X È Å T hX ĩ Ŷ ag ex Ϧ ľ=>?_⟩;intro Pj Qj ġ S f eY dj aV Ġ č ņ ã j Τ bK;have aM:0<X:=Ó (Î _) hX;have as:0<È:=Ó (Î _) ĩ;have eZ:0<Å:=Ó as ag;have fY:0<T:=by linarith
 have jY:Á 1000≤À X:=by rw[←Ĭ (Á 1000)];exact Ô (Î _) hX
 have bz:10000≤À È:=by rw[←Ĭ 10000];exact Ô (Î _) ĩ
 have be:10000≤À Å:=Ê bz (Ô as ag);have Ϻ:0<À È:=by linarith
 have Ϟ:0<À Å:=by linarith
 have Ė:(0:ℝ)<j:=by exact_mod_cast(by omega:0<j)
 have ĸ:(0:ℝ)<(j-1:ℕ):=by exact_mod_cast(by omega:0<j-1)
 have ϥ:j≠1:=by omega
 have Ż:∀k:ℕ,1≤k→À (Pj k)=if k=1 then À È else(k:ℝ)^(4*k)*À Å^(k-1)*À È:=by intro k _;by_cases hk:k=1<;>simp[Pj,hk]
 have ļ:∀k:ℕ,1≤k→À (Qj k)=if k=1 then À Å else(k:ℝ)^(4*k+2)*À Å^k:=by intro k _;by_cases hk:k=1<;>simp[Qj,hk]
 have Ϙ:∀k:ℕ,1≤k→0<Pj k:=by intro k _;by_cases hk:k=1<;>simp[Pj,hk,as,Î]
 have ŏ:∀k:ℕ,1≤k→0<Qj k:=by intro k _;by_cases hk:k=1<;>simp[Qj,hk,eZ,Î]
 have ϙ:∀k:ℕ,1≤k→Pj k≤Qj k:=by
  intro k hk;by_cases hl:k=1;·simp[Pj,Qj,hl,ag]
  ·simp only[Pj,Qj,Ļ hl];apply æ.2;have lG:2≤k:=by omega
   have h1:(k:ℝ)^(4*k)≤(k:ℝ)^(4*k+2):=ý (by exact_mod_cast(by omega:1≤k)) (by omega);have h2:À Å^(k-1)*À È≤À Å^k:=by
    have jQ:À Å^k=À Å^(k-1)*À Å:=by rw[←pow_succ];congr 1;omega
    rw[jQ];gcongr<;>exact Ô as ag
   calc(k:ℝ)^(4*k)*À Å^(k-1)*À È=(k:ℝ)^(4*k)*(À Å^(k-1)*À È):=by ring
   _≤(k:ℝ)^(4*k+2)*À Å^k:=by gcongr
 have ό:∀k:ℕ,1≤k→Qj k<Pj (k+1):=by
  intro k hk;have fl:À (Qj k)<À (Pj (k+1)):=by
   rw[ļ k hk,Ż (k+1) (by omega),Ļ (show¬(k+1=1)by omega),Φ];by_cases hl:k=1;·subst hl;rw[bb rfl];norm_num;nlinarith only[ϯ Ϟ Ϻ,bz,Ϟ,be]
   ·simp only[Ļ hl];have h1:(k:ℝ)^(4*k+2)≤((k+1:ℕ):ℝ)^(4*(k+1)):=by
     calc(k:ℝ)^(4*k+2)≤((k+1:ℕ):ℝ)^(4*k+2):=Û (by positivity) (by exact_mod_cast Nat.le_succ k) _
     _≤((k+1:ℕ):ℝ)^(4*(k+1)):=ý (by exact_mod_cast(by omega:1≤k+1)) (by omega)
    have kU:0<À Å^k:=ă Ϟ k;have ij:0<((k+1:ℕ):ℝ)^(4*(k+1))*À Å^k:=by positivity
    nlinarith only[Õ h1 kU.le,mul_lt_mul_of_pos_left (show(1:ℝ)<À È by linarith) ij,h1,kU,bz,ij]
  rw[←ñ (ŏ k hk),←ñ (Ϙ (k+1) (by omega))];exact bd.2 fl
 have Ĥ:∀a b:ℕ,1≤a→a<b→Qj a<Pj b:=by intro a b ha bL;induction b,bL using ς with|base=>exact ό a ha|succ k hk ih=>exact lt_trans ih (lt_of_le_of_lt (ϙ k (by omega)) (ό k (by omega)))
 have d8:j-1∈ġ:=by rw[Â,Ã]at Τ⊢;refine⟨⟨by omega,Ê (ŋ j 1) Τ.1.2⟩,?_⟩;exact Ê (Ê (Ĥ (j-1) j (by omega) (by omega)).le (ϙ j (by omega))) Τ.2
 have aY:Qj j≤Á (é (À X)):=(Â.1 Τ).2;have dn:Qj j≤X/4:=by
  have dv:é (À X)≤À X/10:=by
   rw[Real.sqrt_le_left (by linarith[Ý (1000:ℝ)])];have:(100:ℝ)≤À X:=by linarith[Ý (1000:ℝ)]
   nlinarith only[this]
  have ϲ:Á (é (À X))≤Á (À X-À 4):=by
   apply æ.2;have mx:À 4≤4:=by linarith[Þ (by norm_num:(0:ℝ)<4)]
   have:(100:ℝ)≤À X:=by linarith[Ý (1000:ℝ)]
   linarith
  rw[Real.exp_sub,ñ aM,ñ (by norm_num:(0:ℝ)<4)]at ϲ;exact Ê aY ϲ
 set g3:ℝ:=È^(1/12:ℝ)/À Å^(1/3:ℝ)with cE;have bF:100≤g3:=by
  rw[cE,ĥ (by positivity)];have h1:À Å^(1/3:ℝ)≤È^(1/1440:ℝ):=by
   have jM:À Å^(1/3:ℝ)=(À Å^(480:ℕ))^(1/1440:ℝ):=by rw[←Ψ,←bN Ϟ.le];norm_num
   rw[jM];exact eS (by positivity) Ŷ (by norm_num)
  have h2:100*È^(1/1440:ℝ)≤È^(1/12:ℝ):=by
   have ku:(100:ℝ)≤È^(119/1440:ℝ):=by
    rw[ϧ as];have:(100:ℝ)≤À È*(119/1440:ℝ):=by linarith
    linarith[Ý (À È*(119/1440:ℝ))]
   calc 100*È^(1/1440:ℝ)≤È^(119/1440:ℝ)*È^(1/1440:ℝ):=by gcongr
   _=È^((119/1440:ℝ)+1/1440):=(bO as _ _).symm
   _=È^(1/12:ℝ):=by congr 1;norm_num
  nlinarith only[h1,h2]
 set Hj:ℝ:=(j:ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ)with ϫ;set ç:ℝ:=((j-1:ℕ):ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ)with eH;have eI:Hj=(j:ℝ)^2*g3:=by rw[ϫ,cE,aN]
 have b9:ç=((j-1:ℕ):ℝ)^2*g3:=by rw[eH,cE,aN]
 have ώ:100≤Hj:=by have:(1:ℝ)≤(j:ℝ)^2:=ì (by exact_mod_cast(by omega:1≤j));rw[eI];nlinarith only[this,bF]
 have ύ:100≤ç:=by have:(1:ℝ)≤((j-1:ℕ):ℝ)^2:=ì (by exact_mod_cast(by omega:1≤j-1));rw[b9];nlinarith only[this,bF]
 have Ŝ:0<Hj:=by linarith
 have a4:0<ç:=by linarith
 set ź:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)))with e6;set Ć:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*((j-1:ℕ):ℝ)))with g7;set Ij:ė ℕ:=Ä ⌊Hj*À (Pj j)⌋₊ ⌊Hj*À (Qj j)⌋₊with eF;set al:ė ℕ:=Ä ⌊ç*À (Pj (j-1))⌋₊ ⌊ç*À (Qj (j-1))⌋₊with eE;set â:cg ℝ:={t∈Ġ|ã j t∧∀i∈ġ,i<j→¬ã i t}with hr;have Ś:â⊆ê (-T) T:=fun t ht=>ņ ht.1;have bW:∀(a b:ℕ),þ (fun t:ℝ=>‖∑p∈(Ä a b).filter ë,f p*(p:ℂ)^(-(1+Æ*t))‖):=by
  intro a b;apply Continuous.norm;apply ï;intro p hp;have bs:0<p:=(Â.1 hp).2.pos;have:(fun t:ℝ=>f p*(p:ℂ)^(-(1+Æ*t)))=fun t=>f p*((p:ℂ)⁻¹*Ï (↑(-(t*À p))*I)):=funext fun t=>by rw[û p bs t]
  rw[this];fun_prop
 have ą:∀k:ℕ,Ă {t:ℝ|ã k t}:=by
  intro k;let Hk:ℝ:=(k:ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ);let kB:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*(k:ℝ)));have Ω:{t:ℝ|ã k t}=⋂v∈Ä ⌊Hk*À (Pj k)⌋₊ ⌊Hk*À (Qj k)⌋₊,{t:ℝ|‖∑p∈(Ä ⌈max (Pj k) (Á ((v:ℝ)/Hk))⌉₊ ⌊min (Qj k) (Á (((v+1:ℕ):ℝ)/Hk))⌋₊).filter ë,f p*(p:ℂ)^(-(1+Æ*t))‖≤Á (-kB*(v:ℝ)/Hk)}:=by ext t;simp[ã,Hk,kB]
  rw[Ω];exact å _ fun v _=>Ϣ (bW _ _).measurable ŗ
 have ś:Ă â:=by
  have Ω:â=Ġ∩{t|ã j t}∩⋂i∈ġ.filter (·<j),({t|ã i t})ᶜ:=by ext t;simp[â];tauto
  rw[Ω];exact(č.inter (ą j)).inter (å _ fun i _=>(ą i).compl)
 set ø:ė ℕ:=(Ä ⌈Pj j⌉₊ ⌊Qj j⌋₊).filter ë with kk;set Ň:ℕ→ℕ:=fun m=>(ø.filter (fun p=>p∣m)).card with bt;set ď:cg ℕ:={m|∀i:ℕ,1≤ i→i≠j→Qj i≤Á (é (À X))→∃q:ℕ,q.Prime∧q∣m∧Pj i≤(q:ℝ)∧(q:ℝ)≤Qj i}with dm;have aW:∀p∈ø,∀m:ℕ,p*m∈ď↔m∈ď:=by
  intro p hp m;have đ:p.Prime:=(Â.1 hp).2;have Ő:=Ã.1 (Â.1 hp).1;have ϊ:Pj j≤(p:ℝ):=Ö.1 Ő.1;have aT:(p:ℝ)≤Qj j:=(Ð (ŏ j (by omega)).le).1 Ő.2;simp only[dm,Ŵ];constructor
  ·intro h i eb ft gQ;obtain⟨q,hq,dS,jf,ib⟩:=h i eb ft gQ;have jN:q≠p:=by
    intro Ω;subst Ω;rcases cI ft with dx|dy;·linarith only[Ĥ i j eb dx,ib,ϊ,Ĥ,eb,dx]
    ·linarith only[Ĥ j i (by omega) dy,jf,aT,Ĥ,bK,dy]
   rcases hq.dvd_mul.1 dS with ia|dT;·exact absurd ((ģ hq đ).1 ia) jN
   ·exact⟨q,hq,dT,jf,ib⟩
  ·intro h i eb ft gQ;obtain⟨q,hq,dT,jf,ib⟩:=h i eb ft gQ;exact⟨q,hq,ax dT p,jf,ib⟩
 have bY:∀{p m:ℕ},p∈ø→¬p∣m→Ň (p*m)=Ň m+1:=by
  intro p m hp d0;have đ:p.Prime:=(Â.1 hp).2;have ec:ø.filter (fun q=>q∣p*m)=insert p (ø.filter (fun q=>q∣m)):=by
   ext q;simp only[Â,ħ];constructor
   ·rintro⟨eX,dS⟩;have Č:q.Prime:=(Â.1 eX).2;rcases Č.dvd_mul.1 dS with ia|dT;·left;exact(ģ Č đ).1 ia
    ·right;exact⟨eX,dT⟩
   ·rintro(jO|⟨eX,dT⟩);·rw[jO];exact⟨hp,k5 p m⟩
    ·exact⟨eX,ax dT p⟩
  simp only[bt];rw[ec,Finset.card_insert_of_notMem];intro fk;exact d0 (Â.1 fk).2
 have bZ:∀{p m:ℕ},p∈ø→p∣m→Ň (p*m)=Ň m:=by
  intro p m hp eh;have đ:p.Prime:=(Â.1 hp).2;have ec:ø.filter (fun q=>q∣p*m)=ø.filter (fun q=>q∣m):=by
   ext q;simp only[Â];constructor
   ·rintro⟨eX,dS⟩;have Č:q.Prime:=(Â.1 eX).2;rcases Č.dvd_mul.1 dS with ia|dT;·have:q=p:=(ģ Č đ).1 ia;subst this;exact⟨eX,eh⟩
    ·exact⟨eX,dT⟩
   ·rintro⟨eX,dT⟩;exact⟨eX,ax dT p⟩
  simp only[bt];rw[ec]
 set eM:ℝ→ℂ:=fun t=>∑n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Æ*t))with kX;set ŷ:ℕ→ℝ→ℂ:=fun v t=>∑p∈ø.filter (fun(p:ℕ)=>⌊Hj*À (p:ℝ)⌋₊=v),f p*(p:ℂ)^(-(1+Æ*t))with ew;set ę:ℕ→ℝ→ℂ:=fun v t=>∑m∈Ä ⌈X*Á (-(v:ℝ)/Hj)⌉₊ ⌊2*X*Á (-(v:ℝ)/Hj)⌋₊,(ď.indicator f m/((Ň m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Æ*t))with gP;set į:ℝ→ℂ:=fun t=>∑v∈Ij,ŷ v t*ę v t with eC;set dt:ℕ→ℂ:=fun n=>∑p∈ø.filter (fun p=>p^2∣n),(S.indicator f n/((Ň n:ℕ):ℂ)-f p*ď.indicator f (n/p)/((Ň (n/p)+1:ℕ):ℂ))with fy;set bH:ė ℕ:=Ä ⌈X⌉₊ ⌊X*Á (1/Hj)⌋₊∪Ä ⌈2*X⌉₊ ⌊2*X*Á (1/Hj)⌋₊with bp;set eJ:ℕ→ℂ:=fun n=>∑p∈ø.filter (fun p=>p∣n),let m:=n/p;let v:=⌊Hj*À (p:ℝ)⌋₊;let lb:=X≤(n:ℝ)∧(n:ℝ)≤2*X;let lc:=X*Á (-(v:ℝ)/Hj)≤(m:ℝ)∧(m:ℝ)≤2*X*Á (-(v:ℝ)/Hj);((if lb then(1:ℂ)else 0)-(if lc then(1:ℂ)else 0))*(f p*ď.indicator f m/((Ň m+1:ℕ):ℂ))with eg;set dz:ℝ→ℂ:=fun t=>∑n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,dt n*(n:ℂ)^(-(1+Æ*t))with l';set eN:ℝ→ℂ:=fun t=>∑n∈bH,eJ n*(n:ℂ)^(-(1+Æ*t))with ma;have fz:∀t:ℝ,eM t=į t+dz t+eN t:=by
  intro t;set kv:=⌊2*X*Á (1/Hj)⌋₊;set cb:=Ä ⌈X⌉₊ kv;have ko:eM t=∑n∈cb,(if(n:ℝ)≤2*X then S.indicator f n else 0)*(n:ℂ)^(-(1+Æ*t)):=by
   have Ľ:Ä ⌈X⌉₊ ⌊2*X⌋₊⊆cb:=fun n hn=>by rw[Ã]at hn⊢;exact⟨hn.1,Ê hn.2 (Υ (by nlinarith only[Ř (by positivity:(0:ℝ)≤1/Hj),bK,as,be,Ϧ,ľ]))⟩
   rw[←Š Ľ (fun n hn dw=>by rw[Ã]at hn dw;have dy:¬(n:ℝ)≤2*X:=fun ϲ=>dw ⟨hn.1,(Ð (by linarith only[Ϧ,ľ])).2 ϲ⟩;simp[dy])];refine Ç rfl fun n hn=>?_;have ϲ:(n:ℝ)≤2*X:=(Ð (by linarith only[Ϧ,ľ])).1 (Ã.1 hn).2;rw[bb ϲ]
  have gX:dz t=∑n∈cb,(if(n:ℝ)≤2*X then dt n else 0)*(n:ℂ)^(-(1+Æ*t)):=by
   have Ľ:Ä ⌈X⌉₊ ⌊2*X⌋₊⊆cb:=fun n hn=>by rw[Ã]at hn⊢;exact⟨hn.1,Ê hn.2 (Υ (by nlinarith only[Ř (by positivity:(0:ℝ)≤1/Hj),bK,as,be,Ϧ,ľ]))⟩
   rw[←Š Ľ (fun n hn dw=>by rw[Ã]at hn dw;have dy:¬(n:ℝ)≤2*X:=fun ϲ=>dw ⟨hn.1,(Ð (by linarith only[Ϧ,ľ])).2 ϲ⟩;simp[dy])];refine Ç rfl fun n hn=>?_;have ϲ:(n:ℝ)≤2*X:=(Ð (by linarith only[Ϧ,ľ])).1 (Ã.1 hn).2;rw[bb ϲ]
  have gY:eN t=∑n∈cb,eJ n*(n:ℂ)^(-(1+Æ*t)):=by
   refine Š (fun n hn=>?_) (fun n hn dw=>?_)
   ·rw[bp,ĝ]at hn;rw[Ã];rcases hn with h1|h2;·rw[Ã]at h1;exact⟨h1.1,Ê h1.2 (Υ (by nlinarith only[Î (1/Hj),Ϧ,ľ]))⟩
    ·rw[Ã]at h2;exact⟨Ê (Nat.ceil_mono (by linarith only[Ϧ,ľ])) h2.1,h2.2⟩
   ·suffices lQ:eJ n=0 by simp[lQ]
    rw[eg];refine ķ fun p hp=>?_;have cU:p∈ø:=(Â.1 hp).1;have Ŕ:p∣n:=(Â.1 hp).2;have Β:(0:ℝ)<p:=by exact_mod_cast(Â.1 cU).2.pos
    have cX:X≤(n:ℝ):=Ö.1 (Ã.1 hn).1;have g9:(p:ℝ)*((n/p:ℕ):ℝ)=(n:ℝ):=by exact_mod_cast î Ŕ
    set v:=⌊Hj*À (p:ℝ)⌋₊;have ϊ:Á ((v:ℝ)/Hj)≤(p:ℝ):=by rw[←ñ Β];apply æ.2;rw[ē Ŝ,Ζ];exact Ċ (ù Ŝ.le (Ĩ (show(1:ℝ)≤(p:ℝ)by exact_mod_cast(Â.1 cU).2.one_lt.le)))
    have aT:(p:ℝ)<Á (((v:ℝ)+1)/Hj):=by rw[←ñ Β];apply bd.2;rw[k4 Ŝ,Ζ];exact Į _
    have dY:¬(n:ℝ)≤X*Á (1/Hj):=by intro ϲ;apply dw;rw[bp,ĝ];left;exact Ã.2 ⟨(Ã.1 hn).1,(Ð (by positivity)).2 ϲ⟩
    have ct:¬2*X≤(n:ℝ):=by intro lL;apply dw;rw[bp,ĝ];right;exact Ã.2 ⟨Ö.2 lL,(Ã.1 hn).2⟩
    push Not at dY ct;have j4:X≤(n:ℝ)∧(n:ℝ)≤2*X:=⟨cX,ct.le⟩;have j5:X*Á (-(v:ℝ)/Hj)≤((n/p:ℕ):ℝ)∧((n/p:ℕ):ℝ)≤2*X*Á (-(v:ℝ)/Hj):=by
     constructor
     ·have jS:Á (-(v:ℝ)/Hj)*(p:ℝ)≤Á (1/Hj):=by
       have Ω:Á (-(v:ℝ)/Hj)*Á (((v:ℝ)+1)/Hj)=Á (1/Hj):=by rw[←ĉ];congr 1;ring
       calc _≤Á (-(v:ℝ)/Hj)*Á (((v:ℝ)+1)/Hj):=by gcongr
       _=Á (1/Hj):=Ω
      nlinarith only[g9,dY,jS,Ϧ,ľ]
     ·have jS:(1:ℝ)≤Á (-(v:ℝ)/Hj)*(p:ℝ):=by
       have Ω:Á (-(v:ℝ)/Hj)*Á ((v:ℝ)/Hj)=1:=by rw[←ĉ];simp[eP]
       calc(1:ℝ)=Á (-(v:ℝ)/Hj)*Á ((v:ℝ)/Hj):=Ω.symm
       _≤Á (-(v:ℝ)/Hj)*(p:ℝ):=by gcongr
      nlinarith only[g9,ct,jS,Ϧ,ľ]
    simp[j4,j5]
  have fE:į t=∑n∈cb,(∑p∈ø.filter (fun p=>p∣n),let m:=n/p;let v:=⌊Hj*À (p:ℝ)⌋₊;(if X*Á (-(v:ℝ)/Hj)≤(m:ℝ)∧(m:ℝ)≤2*X*Á (-(v:ℝ)/Hj)then f p*ď.indicator f m/((Ň m+1:ℕ):ℂ)else 0))*(n:ℂ)^(-(1+Æ*t)):=by
   have fh:∀p∈ø,⌊Hj*À (p:ℝ)⌋₊∈Ij:=by intro p hp;have g9:=Ã.1 (Â.1 hp).1;have g_:Pj j≤(p:ℝ):=Ö.1 g9.1;have gq:(p:ℝ)≤Qj j:=(Ð (ŏ j (by omega)).le).1 g9.2;rw[eF,Ã];exact⟨Υ (É (Ô (Ϙ j (by omega)) g_) Ŝ.le),Υ (É (Ô (by linarith only[Ϙ j (by omega),g_,Ϙ,bK]) gq) Ŝ.le)⟩
   have kS:į t=∑p∈ø,let v:=⌊Hj*À (p:ℝ)⌋₊;∑m∈Ä ⌈X*Á (-(v:ℝ)/Hj)⌉₊ ⌊2*X*Á (-(v:ℝ)/Hj)⌋₊,(f p*ď.indicator f m/((Ň m+1:ℕ):ℂ))*((p*m:ℕ):ℂ)^(-(1+Æ*t)):=by
    rw[eC];beta_reduce;have dQ:∀v∈Ij,ŷ v t*ę v t=∑p∈ø.filter (fun(p:ℕ)=>⌊Hj*À (p:ℝ)⌋₊=v),∑m∈Ä ⌈X*Á (-(v:ℝ)/Hj)⌉₊ ⌊2*X*Á (-(v:ℝ)/Hj)⌋₊,(f p*ď.indicator f m/((Ň m+1:ℕ):ℂ))*((p*m:ℕ):ℂ)^(-(1+Æ*t)):=by intro v _;rw[ew,İ];refine Ç rfl fun p hp=>?_;rw[gP,Ù];refine Ç rfl fun m hm=>?_;have bs:0<p:=(Â.1 (Â.1 hp).1).2.pos;have bv:0< m:=Ó (ÿ.2 (by positivity)) (Ã.1 hm).1;rw[ū p m bs bv t];ring
    rw[Ç rfl dQ,←Ũ fh];refine Ç rfl fun v _=>Ç rfl fun p hp=>?_;have hv:⌊Hj*À (p:ℝ)⌋₊=v:=(Â.1 hp).2;simp only[hv]
   rw[kS];have dP:∀p∈ø,let v:=⌊Hj*À (p:ℝ)⌋₊;(∑m∈Ä ⌈X*Á (-(v:ℝ)/Hj)⌉₊ ⌊2*X*Á (-(v:ℝ)/Hj)⌋₊,(f p*ď.indicator f m/((Ň m+1:ℕ):ℂ))*((p*m:ℕ):ℂ)^(-(1+Æ*t)))=∑n∈cb,if p∣n then let m:=n/p;(if X*Á (-(v:ℝ)/Hj)≤(m:ℝ)∧(m:ℝ)≤2*X*Á (-(v:ℝ)/Hj)then f p*ď.indicator f m/((Ň m+1:ℕ):ℂ)else 0)*(n:ℂ)^(-(1+Æ*t))else 0:=by
    intro p hp;dsimp only;set v:=⌊Hj*À (p:ℝ)⌋₊;have Β:0<p:=(Â.1 hp).2.pos;have cT:(0:ℝ)<p:=by exact_mod_cast Β
    have ϊ:Á ((v:ℝ)/Hj)≤(p:ℝ):=by rw[←ñ cT];apply æ.2;rw[ē Ŝ,Ζ];exact Ċ (ù Ŝ.le (Ĩ (show(1:ℝ)≤(p:ℝ)by exact_mod_cast(Â.1 hp).2.one_lt.le)))
    have aT:(p:ℝ)<Á (((v:ℝ)+1)/Hj):=by rw[←ñ cT];apply bd.2;rw[k4 Ŝ,Ζ];exact Į _
    set ο:=Ä ⌈X*Á (-(v:ℝ)/Hj)⌉₊ ⌊2*X*Á (-(v:ℝ)/Hj)⌋₊;have ea:ο.image (fun m=>p*m)⊆cb:=by
     intro n hn;obtain⟨m,hm,rfl⟩:=í.1 hn;rw[Ã]at hm⊢;have gv:X*Á (-(v:ℝ)/Hj)≤(m:ℝ):=Ö.1 hm.1;have gu:(m:ℝ)≤2*X*Á (-(v:ℝ)/Hj):=(Ð (by positivity)).1 hm.2;constructor
     ·apply Ö.2;push_cast;have h1:(1:ℝ)≤(p:ℝ)*Á (-(v:ℝ)/Hj):=by
       have Ω:Á ((v:ℝ)/Hj)*Á (-(v:ℝ)/Hj)=1:=by rw[←ĉ];simp[eP]
       calc(1:ℝ)=Á ((v:ℝ)/Hj)*Á (-(v:ℝ)/Hj):=Ω.symm
       _≤(p:ℝ)*Á (-(v:ℝ)/Hj):=by gcongr
      nlinarith only[h1,gv,Ϧ,ľ]
     ·apply(Ð (by positivity)).2;push_cast;have h2:(p:ℝ)*Á (-(v:ℝ)/Hj)≤Á (1/Hj):=by
       have Ω:Á (((v:ℝ)+1)/Hj)*Á (-(v:ℝ)/Hj)=Á (1/Hj):=by rw[←ĉ];congr 1;ring
       calc _≤Á (((v:ℝ)+1)/Hj)*Á (-(v:ℝ)/Hj):=by gcongr
       _=Á (1/Hj):=Ω
      nlinarith only[h2,gu,Ϧ,ľ]
    symm;rw[←Š ea];·rw[ň (fun a _ b _ bL=>ba Β.ne' bL)];refine Ç rfl fun m hm=>?_;rw[Ã]at hm;simp[k5,cj m Β,Ö.1 hm.1,(Ð (by positivity)).1 hm.2]
    ·intro n _ dw;by_cases Ŕ:p∣n
     ·rw[bb Ŕ];have ir:¬(X*Á (-(v:ℝ)/Hj)≤((n/p:ℕ):ℝ)∧((n/p:ℕ):ℝ)≤2*X*Á (-(v:ℝ)/Hj)):=by rintro⟨h1,h2⟩;apply dw;exact í.2 ⟨n/p,Ã.2 ⟨Ö.2 h1,(Ð (by positivity)).2 h2⟩,î Ŕ⟩
      simp[ir]
     ·simp[Ŕ]
   rw[Ç rfl dP,Ĺ];refine Ç rfl fun n _=>?_;rw[İ,Ţ (fun p=>p∣n)]
  rw[ko,fE,gX,gY,←ě,←ě];refine Ç rfl fun n hn=>?_;rw[←mo,←mo];congr 1;have cX:X≤(n:ℝ):=Ö.1 (Ã.1 hn).1;by_cases b0:(n:ℝ)≤2*X
  ·simp only[bb b0];by_cases ip:Ň n=0
   ·have ϋ:ø.filter (fun p=>p∣n)=∅:=Finset.card_eq_zero.1 ip;have db:ø.filter (fun p=>p^2∣n)=∅:=by refine Finset.eq_empty_of_forall_notMem fun p hp=>?_;have:p∈ø.filter (fun p=>p∣n):=Â.2 ⟨(Â.1 hp).1,dB (bi p (by norm_num)) (Â.1 hp).2⟩;rw[ϋ]at this;exact cO p this
    have fj:n∉S:=by intro hS;obtain⟨p,hp,lq,g_,gq⟩:=hS.2.2 j (by omega) aY;have fk:p∈ø.filter (fun p=>p∣n):=Â.2 ⟨Â.2 ⟨Ã.2 ⟨Ö.2 g_,(Ð (ŏ j (by omega)).le).2 gq⟩,hp⟩,lq⟩;rw[ϋ]at fk;exact cO p fk
    simp[Ą fj,fy,eg,ϋ,db]
   ·have lz:(∑p∈ø.filter (fun p=>p∣n),let m:=n/p;let v:=⌊Hj*À (p:ℝ)⌋₊;if X*Á (-(v:ℝ)/Hj)≤(m:ℝ)∧(m:ℝ)≤2*X*Á (-(v:ℝ)/Hj)then f p*ď.indicator f m/((Ň m+1:ℕ):ℂ)else 0)+eJ n=∑p∈ø.filter (fun p=>p∣n),f p*ď.indicator f (n/p)/((Ň (n/p)+1:ℕ):ℂ):=by rw[eg,←ě];refine Ç rfl fun p _=>?_;dsimp only;simp only[cX,b0,and_self,cK];split_ifs<;>ring
    have ef:dt n=∑p∈ø.filter (fun p=>p∣n),if p^2∣n then S.indicator f n/((Ň n:ℕ):ℂ)-f p*ď.indicator f (n/p)/((Ň (n/p)+1:ℕ):ℂ)else 0:=by rw[fy];beta_reduce;rw[←Ţ];congr 1;ext p;simp only[Â];exact⟨fun⟨h1,h2⟩=>⟨⟨h1,dB (bi p (by norm_num)) h2⟩,h2⟩,fun⟨⟨h1,_⟩,h2⟩=>⟨h1,h2⟩⟩
    rw[add_right_comm,lz,ef,←ě];have dO:∀p∈ø.filter (fun p=>p∣n),f p*ď.indicator f (n/p)/((Ň (n/p)+1:ℕ):ℂ)+(if p^2∣n then S.indicator f n/((Ň n:ℕ):ℂ)-f p*ď.indicator f (n/p)/((Ň (n/p)+1:ℕ):ℂ)else 0)=S.indicator f n/((Ň n:ℕ):ℂ):=by
     intro p hp;by_cases dv:p^2∣n;·rw[bb dv];ring
     ·rw[Ļ dv,add_zero];have cU:p∈ø:=(Â.1 hp).1;have Ŕ:p∣n:=(Â.1 hp).2;have đ:p.Prime:=(Â.1 cU).2;have Ő:=Ã.1 (Â.1 cU).1;have d0:¬p∣n/p:=by intro h;apply dv;rcases h with⟨k,hk⟩;exact⟨k,by rw[←î Ŕ,hk];ring⟩
      have cs:Ň n=Ň (n/p)+1:=by conv_lhs=>rw[←î Ŕ];exact bY cU d0
      have eu:n∈S↔n/p∈ď:=by
       constructor;·intro hS;have cW:n∈ď:=fun i eb _ gQ=>hS.2.2 i eb gQ;exact(aW p cU (n/p)).1 (by rwa[î Ŕ])
       ·intro g';have cW:n∈ď:=by rw[←î Ŕ];exact(aW p cU (n/p)).2 g'
        refine⟨cX,b0,fun i eb gQ=>?_⟩;by_cases ho:i=j;·subst ho;exact⟨p,đ,Ŕ,Ö.1 Ő.1,(Ð (ŏ i (by omega)).le).1 Ő.2⟩
        ·exact cW i eb ho gQ
      rw[cs];by_cases g':n/p∈ď;·rw[ĭ g',ĭ (eu.2 g')];rw[←dj p (n/p),î Ŕ]
      ·rw[Ą g',Ą (fun h=>g' (eu.1 h))];simp
    rw[Ç rfl dO,ů,Ϯ];have jT:((Ň n:ℕ):ℂ)≠0:=by exact_mod_cast ip
    change S.indicator f n=((Ň n:ℕ):ℂ)*(S.indicator f n/((Ň n:ℕ):ℂ));field_simp
  ·simp only[Ļ b0,ky,add_zero];rw[eg,←ě];symm;refine ķ fun p _=>?_;dsimp only;simp only[b0,and_false,ite_false];split_ifs<;>ring
 have ar:∀(J:ė ℕ)(c:ℕ→ℂ),(∀m∈J,0< m)→þ (fun t:ℝ=>‖∑m∈J,c m*(m:ℂ)^(-(1+Æ*t))‖^2):=by
  intro J c hJ;apply aD;apply Continuous.norm;apply ï;intro m hm;have:(fun t:ℝ=>c m*(m:ℂ)^(-(1+Æ*t)))=fun t=>c m*((m:ℂ)⁻¹*Ï (↑(-(t*À m))*I)):=funext fun t=>by rw[û m (hJ m hm) t]
  rw[this];fun_prop
 have gW:Ü (fun t=>‖eM t‖^2) â Ķ:=(ar _ _ fun m hm=>Ó (ÿ.2 aM) (Ã.1 hm).1).continuousOn.integrableOn_Icc.mono_set Ś;have b_:Ü (fun t=>‖dz t‖^2) (ê (-T) T) Ķ:=(ar _ _ fun m hm=>Ó (ÿ.2 aM) (Ã.1 hm).1).continuousOn.integrableOn_Icc;have b':Ü (fun t=>‖eN t‖^2) (ê (-T) T) Ķ:=(ar _ _ fun m hm=>by
  rw[bp,ĝ]at hm;rcases hm with h1|h2;·exact Ó (ÿ.2 aM) (Ã.1 h1).1
  ·exact Ó (ÿ.2 (by linarith only[Ϧ,ľ])) (Ã.1 h2).1).continuousOn.integrableOn_Icc;have Ű:∀v,þ (ę v):=fun v=>by
  apply ï;intro m hm;have bv:0< m:=Ó (ÿ.2 (by positivity)) (Ã.1 hm).1;have:(fun t:ℝ=>(ď.indicator f m/((Ň m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Æ*t)))=fun t=>(ď.indicator f m/((Ň m+1:ℕ):ℂ))*((m:ℂ)⁻¹*Ï (↑(-(t*À m))*I)):=funext fun t=>by rw[û m bv t]
  rw[this];fun_prop
 have b6:∀v,þ (ŷ v):=fun v=>by
  apply ï;intro p hp;have bs:0<p:=(Â.1 (Â.1 hp).1).2.pos;have:(fun t:ℝ=>f p*(p:ℂ)^(-(1+Æ*t)))=fun t=>f p*((p:ℂ)⁻¹*Ï (↑(-(t*À p))*I)):=funext fun t=>by rw[û p bs t]
  rw[this];fun_prop
 have bo:Ü (fun t=>‖į t‖^2) â Ķ:=by
  have hc:þ (fun t=>‖į t‖^2):=by apply aD;apply Continuous.norm;apply ï;intro v _;exact(b6 v).mul (Ű v)
  exact hc.continuousOn.integrableOn_Icc.mono_set Ś
 have fd:∫t in â,‖eM t‖^2≤3*(∫t in â,‖į t‖^2)+3*(∫t in(-T)..T,‖dz t‖^2)+3*(∫t in(-T)..T,‖eN t‖^2):=by
  have jP:∀t∈â,‖eM t‖^2≤3*‖į t‖^2+3*‖dz t‖^2+3*‖eN t‖^2:=by intro t _;rw[fz t];exact ϝ _ _ _
  have k3:Ü (fun t=>3*‖į t‖^2) â Ķ:=bo.const_mul 3;have hz:Ü (fun t=>3*‖dz t‖^2) â Ķ:=(b_.mono_set Ś).const_mul 3;have kZ:Ü (fun t=>3*‖eN t‖^2) â Ķ:=(b'.mono_set Ś).const_mul 3;have i5:Ü (fun t=>3*‖į t‖^2+3*‖dz t‖^2) â Ķ:=k3.add hz;have i4:Ü (fun t=>3*‖į t‖^2+3*‖dz t‖^2+3*‖eN t‖^2) â Ķ:=i5.add kZ;have h1:=ü gW i4 ś jP;rw[ű i5 kZ,ű k3 hz,Ò,Ò,Ò]at h1;have mc:∫t in â,‖dz t‖^2≤∫t in(-T)..T,‖dz t‖^2:=by rw[ä (by linarith only[Ϧ]),←á];exact Ĕ b_ (Ñ fun _=>ò _) (Ñ Ś)
  have mb:∫t in â,‖eN t‖^2≤∫t in(-T)..T,‖eN t‖^2:=by rw[ä (by linarith only[Ϧ]),←á];exact Ĕ b' (Ñ fun _=>ò _) (Ñ Ś)
  linarith only[h1,mc,mb]
 have et:T/X+1≤T/(X/Å)+1:=by
  have:T/X≤T/(X/Å):=by
   rw[Ď aM (by positivity)];have fD:(1:ℝ)≤Å:=by linarith only[Ý (10000:ℝ),ĩ,ag]
   have:X/Å≤X:=fM aM.le fD;nlinarith only[this,Ϧ]
  linarith only[this]
 have eD:1/Hj=(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by rw[ϫ];field_simp
 have fH:∫t in(-T)..T,‖dz t‖^2≤1024*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by
  have bu:=θ (Ä ⌈X⌉₊ ⌊2*X⌋₊) X (2*X) T aM (by linarith only[Ϧ,ľ]) fY (fun m hm=>⟨Ö.1 (Ã.1 hm).1,(Ð (by linarith only[Ϧ,ľ])).1 (Ã.1 hm).2⟩) dt;have bm:∀n,‖dt n‖≤2:=fun n=>by
   by_cases Ϲ:(ø.filter (fun p=>p^2∣n)).Nonempty
   ·have Ľ:ø.filter (fun p=>p^2∣n)⊆ø.filter (fun p=>p∣n):=fun p hp=>Â.2 ⟨(Â.1 hp).1,dB (bi p (by norm_num)) (Â.1 hp).2⟩;have b5:(ø.filter (fun p=>p^2∣n)).card≤Ň n:=ĕ Ľ;have ϸ:(0:ℝ)<Ň n:=by exact_mod_cast Ó (eW.2 Ϲ) b5
    calc‖dt n‖≤∑p∈ø.filter (fun p=>p^2∣n),‖S.indicator f n/((Ň n:ℕ):ℂ)-f p*ď.indicator f (n/p)/((Ň (n/p)+1:ℕ):ℂ)‖:=ő _ _
    _≤∑_p∈ø.filter (fun p=>p^2∣n),(2/(Ň n:ℝ)):=by
     refine Ë fun p hp=>?_;have cU:p∈ø:=(Â.1 hp).1;have dv:p^2∣n:=(Â.1 hp).2;have Ŕ:p∣n:=dB (bi p (by norm_num)) dv;have br:p∣n/p:=by rcases dv with⟨k,hk⟩;exact⟨k,ba (Â.1 cU).2.pos.ne' (by rw[î Ŕ,hk];ring)⟩
     have cs:Ň n=Ň (n/p):=by conv_lhs=>rw[←î Ŕ];exact bZ cU br
     have h1:‖S.indicator f n/((Ň n:ℕ):ℂ)‖≤1/(Ň n:ℝ):=by
      rw[fK,Ā];have lv:‖S.indicator f n‖≤1:=by
       by_cases h:n∈S;·rw[ĭ h];exact aV n
       ·rw[Ą h,β];norm_num
      exact ð lv ϸ.le
     have h2:‖f p*ď.indicator f (n/p)/((Ň (n/p)+1:ℕ):ℂ)‖≤1/(Ň n:ℝ):=by
      rw[fK,Ģ,Ā];have gs:‖f p‖*‖ď.indicator f (n/p)‖≤1:=by
       have ha:‖ď.indicator f (n/p)‖≤1:=by
        by_cases h:n/p∈ď;·rw[ĭ h];exact aV _
        ·rw[Ą h,β];norm_num
       nlinarith only[aV p,õ (f p),õ (ď.indicator f (n/p)),aV,ha]
      have ϲ:(Ň n:ℝ)≤((Ň (n/p)+1:ℕ):ℝ):=by rw[cs];push_cast;linarith only[]
      calc _≤1/((Ň (n/p)+1:ℕ):ℝ):=ð gs (Ŀ _)
      _≤1/(Ň n:ℝ):=ß ϸ ϲ
     have hC:1/(Ň n:ℝ)+1/(Ň n:ℝ)=2/(Ň n:ℝ):=by ring
     exact(mG _ _).trans (by linarith only[h1,h2,hC])
    _=((ø.filter (fun p=>p^2∣n)).card:ℝ)*(2/(Ň n:ℝ)):=by simp
    _≤(Ň n:ℝ)*(2/(Ň n:ℝ)):=Õ (by exact_mod_cast b5) (ϰ (by norm_num) ϸ.le)
    _=2:=by field_simp
   ·rw[fy];beta_reduce;rw[Ĉ.1 Ϲ,ŉ,β];norm_num
  have dq:Hj≤Pj j:=by
   have gw:À Hj≤À (Pj j):=by
    rw[Ż j (by omega),Ļ ϥ,ϫ];have h1:À ((j:ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ))≤À ((j:ℝ)^2*È):=by
     apply Ô (by positivity);have l8:È^(1/12:ℝ)≤È:=by
      calc È^(1/12:ℝ)≤È^(1:ℝ):=Ī (by linarith only[Ý (10000:ℝ),ĩ]) (by norm_num)
      _=È:=bM _
     have jq:(1:ℝ)≤À Å^(1/3:ℝ):=ō (by linarith only[be]) (by norm_num);calc(j:ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ)≤(j:ℝ)^2*È/1:=k6 (by positivity) (by gcongr) (by norm_num) jq
     _=(j:ℝ)^2*È:=hO _
    rw[Ĝ (by positivity) as.ne',ī]at h1;have gy:À (j:ℝ)≤(j:ℝ):=by linarith only[Þ Ė,Ė]
    have j2:(j:ℝ)^4≤(j:ℝ)^(4*j):=ý (by exact_mod_cast(by omega:1≤j)) (by omega);have d7:(1:ℝ)≤À Å^(j-1):=ì (by linarith only[be]);push_cast at h1;have iC:(2:ℝ)≤(j:ℝ):=by exact_mod_cast bK
    have cv:2*(j:ℝ)≤(j:ℝ)^2:=by nlinarith only[iC]
    have d9:2*(j:ℝ)+1≤(j:ℝ)^4:=by nlinarith only[Œ cv cv (by positivity) (by positivity),iC,cv,bK]
    have hA:(j:ℝ)^4*À È≤(j:ℝ)^(4*j)*À Å^(j-1)*À È:=by have hm:(j:ℝ)^4*1≤(j:ℝ)^(4*j)*À Å^(j-1):=Œ j2 d7 mF (by positivity);nlinarith only[Õ hm Ϻ.le,hm,Ϻ]
    nlinarith only[Õ d9 Ϻ.le,É (show(1:ℝ)≤À È by linarith) (show(0:ℝ)≤2*(j:ℝ)by positivity),h1,gy,hA,d9,Ϻ,bz,bK]
   rw[←ñ Ŝ,←ñ (Ϙ j (by omega))];exact æ.2 gw
  have fb:∑n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,‖dt n‖^2/(n:ℝ)^2≤16/(X*Pj j):=by
   have ψ:∀n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,‖dt n‖^2/(n:ℝ)^2≤∑p∈ø,if p^2∣n then(4:ℝ)/X^2 else 0:=by
    intro n hn;by_cases ee:∃p∈ø,p^2∣n
    ·rcases ee with⟨ζ,ig,ge⟩;have h1:(4:ℝ)/X^2≤∑p∈ø,if p^2∣n then(4:ℝ)/X^2 else 0:=by have kF:=ck (f:=fun p=>if p^2∣n then(4:ℝ)/X^2 else 0) (fun p _=>by split_ifs<;>positivity) ig;rw[bb ge]at kF;exact kF
     have ms:X≤(n:ℝ):=Ö.1 (Ã.1 hn).1;have h2:‖dt n‖^2≤4:=by nlinarith only[bm n,õ (dt n),bm]
     exact Ê (calc‖dt n‖^2/(n:ℝ)^2≤4/(n:ℝ)^2:=by gcongr
     _≤4/X^2:=by gcongr) h1
    ·push Not at ee;have h0:dt n=0:=by rw[fy];exact ķ fun p hp=>absurd (Â.1 hp).2 (ee p (Â.1 hp).1)
     rw[h0,β,kx (by norm_num),zero_div];exact š fun p _=>by split_ifs<;>positivity
   calc∑n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,‖dt n‖^2/(n:ℝ)^2≤∑n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,∑p∈ø,if p^2∣n then(4:ℝ)/X^2 else 0:=Ë ψ
   _=∑p∈ø,∑n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,if p^2∣n then(4:ℝ)/X^2 else 0:=Ĺ
   _≤∑p∈ø,(2*X/(p:ℝ)^2)*(4/X^2):=by
    refine Ë fun p hp=>?_;rw[←Ţ,ů,Ϯ];refine Õ ?_ (by positivity);have bs:0<p^2:=ă (Â.1 hp).2.pos 2;have Ľ:(Ä ⌈X⌉₊ ⌊2*X⌋₊).filter (fun n=>p^2∣n)⊆(Ä 1 (⌊2*X⌋₊/p^2)).image (fun k=>p^2*k):=by intro n hn;rw[Â,Ã]at hn;rcases hn.2 with⟨k,rfl⟩;exact í.2 ⟨k,Ã.2 ⟨ci (Ó (ÿ.2 aM) hn.1.1),(c5 bs).2 (by linarith only[hn.1.2,hn])⟩,rfl⟩
    have c0:((Ä ⌈X⌉₊ ⌊2*X⌋₊).filter (fun n=>p^2∣n)).card≤⌊2*X⌋₊/p^2:=(ĕ Ľ).trans (Ϝ.trans (by simp));have b4:((⌊2*X⌋₊/p^2:ℕ):ℝ)≤2*X/(p:ℝ)^2:=by
     rw[ĥ (by exact_mod_cast bs)];have h1:((⌊2*X⌋₊/p^2:ℕ):ℝ)*((p^2:ℕ):ℝ)≤(⌊2*X⌋₊:ℝ):=by exact_mod_cast Nat.div_mul_le_self ⌊2*X⌋₊ (p^2)
     have h2:(⌊2*X⌋₊:ℝ)≤2*X:=Ċ (by linarith only[Ϧ,ľ]);push_cast at h1;linarith only[h2,h1]
    exact Ê (by exact_mod_cast c0) b4
   _=(8/X)*∑p∈ø,(1:ℝ)/(p:ℝ)^2:=by rw[Ù];refine Ç rfl fun p hp=>?_;have bs:(p:ℝ)≠0:=Nat.cast_ne_zero.mpr (Â.mp hp).2.ne_zero;field_simp[aM.ne',bs];ring
   _≤(8/X)*(2/Pj j):=by gcongr;exact Ο (by linarith only[ώ,dq]) (Qj j)
   _=16/(X*Pj j):=by ring
  calc∫t in(-T)..T,‖dz t‖^2≤16*(T+2*X)*(16/(X*Pj j)):=bu.trans (É fb (by positivity))
  _=256*(T/X+2)*(1/Pj j):=by field_simp;ring
  _≤256*(2*(T/(X/Å)+1))*(1/Hj):=by
   have h1:T/X+2≤2*(T/(X/Å)+1):=by have h0:0≤T/(X/Å):=ϰ fY.le (hN aM eZ).le;linarith only[et,h0]
   gcongr
  _≤1024*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by
   rw[eD];have:0≤(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by positivity
   linarith only[show 256*(2*(T/(X/Å)+1))*(À Å^(1/3:ℝ)/È^(1/12:ℝ)*(1/(j:ℝ)^2))=512*((T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2))by ring,this]
 have fI:∫t in(-T)..T,‖eN t‖^2≤1024*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by
  have iJ:Á (1/Hj)≤3:=by have h1:(1:ℝ)/Hj≤1:=ö (by linarith only[ώ]) Ŝ.le;linarith only[ć (by positivity:(0:ℝ)≤1/Hj) h1,h1,bK,as,be]
  have bu:=θ bH X (6*X) T aM (by linarith only[Ϧ,ľ]) fY (fun m hm=>by
   rw[bp,ĝ]at hm;rcases hm with h1|h2;·rw[Ã]at h1;exact⟨Ö.1 h1.1,Ê ((Ð (by positivity)).1 h1.2) (by nlinarith only[Ϧ,ľ,iJ])⟩
   ·rw[Ã]at h2;exact⟨Ê (by linarith only[Ϧ,ľ]) (Ö.1 h2.1),Ê ((Ð (by positivity)).1 h2.2) (by nlinarith only[iJ,Ϧ,ľ])⟩) eJ;have bn:∀n,‖eJ n‖≤1:=fun n=>by
   by_cases Ϲ:(ø.filter (fun p=>p∣n)).Nonempty
   ·have ϸ:(0:ℝ)<Ň n:=by exact_mod_cast eW.2 Ϲ
    calc‖eJ n‖≤∑p∈ø.filter (fun p=>p∣n),‖((if X≤(n:ℝ)∧(n:ℝ)≤2*X then(1:ℂ)else 0)-(if X*Á (-(⌊Hj*À (p:ℝ)⌋₊:ℝ)/Hj)≤((n/p:ℕ):ℝ)∧((n/p:ℕ):ℝ)≤2*X*Á (-(⌊Hj*À (p:ℝ)⌋₊:ℝ)/Hj)then(1:ℂ)else 0))*(f p*ď.indicator f (n/p)/((Ň (n/p)+1:ℕ):ℂ))‖:=ő _ _
    _≤∑_p∈ø.filter (fun p=>p∣n),(1/(Ň n:ℝ)):=by
     refine Ë fun p hp=>?_;rw[Ģ,fK,Ģ,Ā];have iL:‖(if X≤(n:ℝ)∧(n:ℝ)≤2*X then(1:ℂ)else 0)-(if X*Á (-(⌊Hj*À (p:ℝ)⌋₊:ℝ)/Hj)≤((n/p:ℕ):ℝ)∧((n/p:ℕ):ℝ)≤2*X*Á (-(⌊Hj*À (p:ℝ)⌋₊:ℝ)/Hj)then(1:ℂ)else 0)‖≤1:=by split_ifs<;>simp
     have gs:‖f p‖*‖ď.indicator f (n/p)‖≤1:=by
      have ha:‖ď.indicator f (n/p)‖≤1:=by
       by_cases h:n/p∈ď;·rw[ĭ h];exact aV _
       ·rw[Ą h,β];norm_num
      nlinarith only[aV p,õ (f p),õ (ď.indicator f (n/p)),aV,ha]
     have cU:p∈ø:=(Â.1 hp).1;have Ŕ:p∣n:=(Â.1 hp).2;have gr:Ň n≤Ň (n/p)+1:=by
      by_cases br:p∣n/p
      ·have h1:Ň n=Ň (n/p):=by
        conv_lhs=>rw[←î Ŕ]
        exact bZ cU br
       omega
      ·have h1:Ň n=Ň (n/p)+1:=by
        conv_lhs=>rw[←î Ŕ]
        exact bY cU br
       omega
     have ϲ:(Ň n:ℝ)≤((Ň (n/p)+1:ℕ):ℝ):=by exact_mod_cast gr
     calc _≤1*(1/((Ň (n/p)+1:ℕ):ℝ)):=Œ iL (ð gs (Ŀ _)) (ϰ (ù (õ _) (õ _)) (Ŀ _)) (by norm_num)
     _≤1/(Ň n:ℝ):=by rw[aB];exact ß ϸ ϲ
    _=(Ň n:ℝ)*(1/(Ň n:ℝ)):=by simp[bt]
    _=1:=by field_simp
   ·rw[eg];beta_reduce;rw[Ĉ.1 Ϲ,ŉ,β];norm_num
  have kp:(bH.card:ℝ)≤8*X/Hj:=by
   have gc:bH.card≤(Ä ⌈X⌉₊ ⌊X*Á (1/Hj)⌋₊).card+(Ä ⌈2*X⌉₊ ⌊2*X*Á (1/Hj)⌋₊).card:=cl _ _;have lX:((Ä ⌈X⌉₊ ⌊X*Á (1/Hj)⌋₊).card:ℝ)≤2*X/Hj+1:=by
    rw[ϔ];by_cases ϲ:⌈X⌉₊≤⌊X*Á (1/Hj)⌋₊+1
    ·rw[Η ϲ];push_cast;have h1:=Ċ (by positivity:(0:ℝ)≤X*Á (1/Hj));have h2:=Ž X;have h3:=ć (by positivity:(0:ℝ)≤1/Hj) (ö (by linarith only[ώ]) Ŝ.le);have h4:X*(Á (1/Hj)-1)≤2*X/Hj:=by
      calc X*(Á (1/Hj)-1)≤X*(2*(1/Hj)):=É h3 aM.le
      _=2*X/Hj:=by ring
     nlinarith only[h1,h2,h4]
    ·have:⌊X*Á (1/Hj)⌋₊+1-⌈X⌉₊=0:=ϣ (by omega);rw[this];push_cast;positivity
   have lW:((Ä ⌈2*X⌉₊ ⌊2*X*Á (1/Hj)⌋₊).card:ℝ)≤4*X/Hj+1:=by
    rw[ϔ];by_cases ϲ:⌈2*X⌉₊≤⌊2*X*Á (1/Hj)⌋₊+1
    ·rw[Η ϲ];push_cast;have h1:=Ċ (by positivity:(0:ℝ)≤2*X*Á (1/Hj));have h2:=Ž (2*X);have h3:=ć (by positivity:(0:ℝ)≤1/Hj) (ö (by linarith only[ώ]) Ŝ.le);have h4:2*X*(Á (1/Hj)-1)≤4*X/Hj:=by
      calc 2*X*(Á (1/Hj)-1)≤2*X*(2*(1/Hj)):=É h3 (by positivity)
      _=4*X/Hj:=by ring
     nlinarith only[h1,h2,h4]
    ·have:⌊2*X*Á (1/Hj)⌋₊+1-⌈2*X⌉₊=0:=ϣ (by omega);rw[this];push_cast;positivity
   have l6:1≤X/Hj:=by
    rw[one_le_div Ŝ];have ey:Pj j≤X:=Ê (ϙ j (by omega)) (by linarith only[Ϧ,ľ,dn]);have ds:Hj≤Pj j:=by
     have gw:À Hj≤À (Pj j):=by
      rw[Ż j (by omega),Ļ ϥ,ϫ];have h1:À ((j:ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ))≤À ((j:ℝ)^2*È):=by
       apply Ô (by positivity);have l8:È^(1/12:ℝ)≤È:=by
        calc È^(1/12:ℝ)≤È^(1:ℝ):=Ī (by linarith only[Ý (10000:ℝ),ĩ]) (by norm_num)
        _=È:=bM _
       have jq:(1:ℝ)≤À Å^(1/3:ℝ):=ō (by linarith only[be]) (by norm_num);calc _≤(j:ℝ)^2*È/1:=k6 (by positivity) (by gcongr) (by norm_num) jq
       _=(j:ℝ)^2*È:=hO _
      rw[Ĝ (by positivity) as.ne',ī]at h1;have gy:À (j:ℝ)≤(j:ℝ):=by linarith only[Þ Ė,Ė]
      have j2:(j:ℝ)^4≤(j:ℝ)^(4*j):=ý (by exact_mod_cast(by omega:1≤j)) (by omega);have d7:(1:ℝ)≤À Å^(j-1):=ì (by linarith only[be]);push_cast at h1;have iC:(2:ℝ)≤(j:ℝ):=by exact_mod_cast bK
      have cv:2*(j:ℝ)≤(j:ℝ)^2:=by nlinarith only[iC]
      have d9:2*(j:ℝ)+1≤(j:ℝ)^4:=by nlinarith only[Œ cv cv (by positivity) (by positivity),iC,cv,bK]
      have hA:(j:ℝ)^4*À È≤(j:ℝ)^(4*j)*À Å^(j-1)*À È:=by have hm:(j:ℝ)^4*1≤(j:ℝ)^(4*j)*À Å^(j-1):=Œ j2 d7 mF (by positivity);nlinarith only[Õ hm Ϻ.le,hm,Ϻ]
      nlinarith only[Õ d9 Ϻ.le,É (show(1:ℝ)≤À È by linarith) (show(0:ℝ)≤2*(j:ℝ)by positivity),h1,gy,hA,d9,Ϻ,bz,bK]
     rw[←ñ Ŝ,←ñ (Ϙ j (by omega))];exact æ.2 gw
    linarith only[ey,ds]
   have b4:(bH.card:ℝ)≤((Ä ⌈X⌉₊ ⌊X*Á (1/Hj)⌋₊).card:ℝ)+((Ä ⌈2*X⌉₊ ⌊2*X*Á (1/Hj)⌋₊).card:ℝ):=by exact_mod_cast gc
   have e2:2*X/Hj=2*(X/Hj):=by ring
   have e4:4*X/Hj=4*(X/Hj):=by ring
   have e8:8*X/Hj=8*(X/Hj):=by ring
   linarith only[lX,lW,l6,b4,e2,e4,e8]
  have fc:∑m∈bH,‖eJ m‖^2/(m:ℝ)^2≤8/(X*Hj):=by
   calc
   ∑m∈bH,‖eJ m‖^2/(m:ℝ)^2≤∑_m∈bH,(1/X^2):=by
    refine Ë fun m hm=>?_;have mu:X≤(m:ℝ):=by
     rw[bp,ĝ]at hm;rcases hm with h1|h2;·exact Ö.1 (Ã.1 h1).1
     ·linarith only[Ö.1 (Ã.1 h2).1,Ϧ,ľ,h2]
    have lw:‖eJ m‖^2≤1:=by nlinarith only[bn m,õ (eJ m),bn]
    calc _≤1/(m:ℝ)^2:=by gcongr
    _≤1/X^2:=by gcongr
   _=(bH.card:ℝ)*(1/X^2):=by simp
   _≤(8*X/Hj)*(1/X^2):=by gcongr
   _=8/(X*Hj):=by field_simp
  calc∫t in(-T)..T,‖eN t‖^2≤16*(T+6*X)*(8/(X*Hj)):=bu.trans (É fc (by positivity))
  _=128*(T/X+6)*(1/Hj):=by field_simp;ring
  _≤128*(6*(T/(X/Å)+1))*(1/Hj):=by
   have h1:T/X+6≤6*(T/(X/Å)+1):=by have h0:0≤T/(X/Å):=ϰ fY.le (hN aM eZ).le;linarith only[et,h0]
   gcongr
  _≤1024*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by
   rw[eD];have:0≤(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by positivity
   linarith only[show 128*(6*(T/(X/Å)+1))*(À Å^(1/3:ℝ)/È^(1/12:ℝ)*(1/(j:ℝ)^2))=768*((T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2))by ring,this]
 have eB:∫t in â,‖į t‖^2≤(10:ℝ)^23*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by
  have dp:∀t∈â,∀v∈Ij,‖ŷ v t‖≤2*Á (-ź*(v:ℝ)/Hj):=by
   intro t ht v hv;have bU:=ht.2.1 v hv;set S_half:=ø.filter (fun(p:ℕ)=>⌊Hj*À (p:ℝ)⌋₊=v);set S_poly:=(Ä ⌈max (Pj j) (Á ((v:ℝ)/Hj))⌉₊ ⌊min (Qj j) (Á (((v+1:ℕ):ℝ)/Hj))⌋₊).filter ë;have Ľ:S_half⊆S_poly:=by
    intro p hp;rw[Â]at hp;have Ő:=Ã.1 (Â.1 hp.1).1;have đ:p.Prime:=(Â.1 hp.1).2;have Β:(0:ℝ)<p:=by exact_mod_cast đ.pos
    have ϊ:Á ((v:ℝ)/Hj)≤(p:ℝ):=by rw[←ñ Β];apply æ.2;rw[ē Ŝ,←hp.2,Ζ];exact Ċ (ù (Ĩ (x:=(p:ℝ)) (by exact_mod_cast đ.one_lt.le)) Ŝ.le)
    have aT:(p:ℝ)≤Á (((v+1:ℕ):ℝ)/Hj):=by rw[←ñ Β];apply æ.2;rw[ĥ Ŝ,←hp.2,Ζ];push_cast;exact(Į _).le
    exact Â.2 ⟨Ã.2 ⟨Ö.2 (max_le (Ö.1 Ő.1) ϊ),(Ð (g4 (ŏ j (by omega)).le (Î _).le)).2 (g4 ((Ð (ŏ j (by omega)).le).1 Ő.2) aT)⟩,đ⟩
   have cx:(S_poly\S_half).card≤1:=by
    refine Finset.card_le_one.2 fun jz ie jy ic=>?_;have iQ:∀p∈S_poly\S_half,(p:ℝ)=Á (((v+1:ℕ):ℝ)/Hj):=by
     intro p hp;rw[aC]at hp;have Ő:=Ã.1 (Â.1 hp.1).1;have đ:p.Prime:=(Â.1 hp.1).2;have Β:(0:ℝ)<p:=by exact_mod_cast đ.pos
     have gk:Pj j≤(p:ℝ):=Ê (à _ _) (Ö.1 Ő.1);have gj:Á ((v:ℝ)/Hj)≤(p:ℝ):=Ê (Ú _ _) (Ö.1 Ő.1);have gn:(p:ℝ)≤Qj j:=Ê ((Ð (g4 (ŏ j (by omega)).le (Î _).le)).1 Ő.2) (min_le_left _ _);have gm:(p:ℝ)≤Á (((v+1:ℕ):ℝ)/Hj):=Ê ((Ð (g4 (ŏ j (by omega)).le (Î _).le)).1 Ő.2) (ml _ _);have il:p∈ø:=Â.2 ⟨Ã.2 ⟨Ö.2 gk,(Ð (ŏ j (by omega)).le).2 gn⟩,đ⟩;have j8:⌊Hj*À (p:ℝ)⌋₊≠v:=fun Ω=>hp.2 (Â.2 ⟨il,Ω⟩);have j9:v≤⌊Hj*À (p:ℝ)⌋₊:=by
      apply Nat.le_floor;have cF:(v:ℝ)/Hj≤À (p:ℝ):=by rw[←Ĭ ((v:ℝ)/Hj)];exact Ô (Î _) gj
      have ca:=(ē Ŝ).1 cF;linarith only[ca]
     have fu:v+1≤⌊Hj*À (p:ℝ)⌋₊:=by omega
     have fn:((v+1:ℕ):ℝ)/Hj≤À (p:ℝ):=by
      rw[ē Ŝ,Ζ];have cF:((v+1:ℕ):ℝ)≤(⌊Hj*À (p:ℝ)⌋₊:ℝ):=by exact_mod_cast fu
      have ca:(⌊Hj*À (p:ℝ)⌋₊:ℝ)≤Hj*À (p:ℝ):=Ċ (ù Ŝ.le (Ĩ (x:=(p:ℝ)) (by exact_mod_cast đ.one_lt.le)));linarith only[cF,ca]
     have gp:Á (((v+1:ℕ):ℝ)/Hj)≤(p:ℝ):=by rw[←ñ Β];exact æ.2 fn
     linarith only[gp,gm]
    exact_mod_cast(iQ jz ie).trans (iQ jy ic).symm
   have ej:‖(∑p∈S_poly,f p*(p:ℂ)^(-(1+Æ*t)))-ŷ v t‖≤Á (-(v:ℝ)/Hj):=by
    have Ω:(∑p∈S_poly,f p*(p:ℂ)^(-(1+Æ*t)))-ŷ v t=∑p∈S_poly\S_half,f p*(p:ℂ)^(-(1+Æ*t)):=by
     have:∑p∈S_poly,f p*(p:ℂ)^(-(1+Æ*t))=(∑p∈S_poly\S_half,f p*(p:ℂ)^(-(1+Æ*t)))+ŷ v t:=by rw[ew,←dE Finset.sdiff_disjoint,Finset.sdiff_union_of_subset Ľ]
     rw[this];ring
    rw[Ω];calc‖∑p∈S_poly\S_half,f p*(p:ℂ)^(-(1+Æ*t))‖≤∑p∈S_poly\S_half,‖f p*(p:ℂ)^(-(1+Æ*t))‖:=ő _ _
    _≤∑_p∈S_poly\S_half,Á (-(v:ℝ)/Hj):=by
     refine Ë fun p hp=>?_;have Ő:=Ã.1 (Â.1 (aC.1 hp).1).1;have bs:0<p:=(Â.1 (aC.1 hp).1).2.pos;rw[û p bs t,Ģ,Ģ,cH,Ā,ĳ,cf];have io:Á ((v:ℝ)/Hj)≤(p:ℝ):=Ê (Ú _ _) (Ö.1 Ő.1);have ϟ:(p:ℝ)⁻¹≤Á (-(v:ℝ)/Hj):=by rw[eP,τ];exact fL (Î _) io
     calc‖f p‖*(p:ℝ)⁻¹≤1*Á (-(v:ℝ)/Hj):=Œ (aV p) ϟ (by positivity) (by norm_num)
     _=Á (-(v:ℝ)/Hj):=aB _
    _=((S_poly\S_half).card:ℝ)*Á (-(v:ℝ)/Hj):=by simp
    _≤1*Á (-(v:ℝ)/Hj):=by gcongr;exact_mod_cast cx
    _=Á (-(v:ℝ)/Hj):=aB _
   have bB:Á (-(v:ℝ)/Hj)≤Á (-ź*(v:ℝ)/Hj):=by
    apply æ.2;have dJ:ź≤1:=by
     simp only[e6];have:(0:ℝ)≤1/(2*(j:ℝ)):=by positivity
     linarith only[this]
    have lg:0≤(v:ℝ)/Hj:=by positivity
    nlinarith only[show-(v:ℝ)/Hj=-(1:ℝ)*((v:ℝ)/Hj)by ring,show-ź*(v:ℝ)/Hj=-ź*((v:ℝ)/Hj)by ring,dJ,lg]
   have jD:‖ŷ v t‖≤‖∑p∈S_poly,f p*(p:ℂ)^(-(1+Æ*t))‖+‖(∑p∈S_poly,f p*(p:ℂ)^(-(1+Æ*t)))-ŷ v t‖:=by have:=mG (∑p∈S_poly,f p*(p:ℂ)^(-(1+Æ*t))) ((∑p∈S_poly,f p*(p:ℂ)^(-(1+Æ*t)))-ŷ v t);simpa using this
   have jJ:‖∑p∈S_poly,f p*(p:ℂ)^(-(1+Æ*t))‖≤Á (-ź*(v:ℝ)/Hj):=bU;linarith only[ej,bB,jD,jJ]
  set ŝ:ℕ→ℝ→ℂ:=fun w t=>∑p∈(Ä ⌈max (Pj (j-1)) (Á ((w:ℝ)/ç))⌉₊ ⌊min (Qj (j-1)) (Á (((w+1:ℕ):ℝ)/ç))⌋₊).filter ë,f p*(p:ℂ)^(-(1+Æ*t));have aX:∀w,þ (ŝ w):=fun w=>by
   apply ï;intro p hp;have bs:0<p:=(Â.1 hp).2.pos;have:(fun t:ℝ=>f p*(p:ℂ)^(-(1+Æ*t)))=fun t=>f p*((p:ℂ)⁻¹*Ï (↑(-(t*À p))*I)):=funext fun t=>by rw[û p bs t]
   rw[this];fun_prop
  have dM:∀v∈Ij,4*Á (-2*ź*((v:ℝ)/Hj))*∫t in â,‖ę v t‖^2≤384*(10:ℝ)^18*(al.card:ℝ)*Á (-((v:ℝ)/Hj)/(30*(j:ℝ)*((j-1:ℕ):ℝ))):=by
   intro v hv;set Ħ:=(v:ℝ)/Hj;have χ:(99/100:ℝ)*((j:ℝ)^(4*j)*À Å^(j-1)*À È)≤Ħ:=by
    have h1:(⌊Hj*À (Pj j)⌋₊:ℝ)≤(v:ℝ):=by exact_mod_cast(Ã.1 hv).1
    have h2:Hj*À (Pj j)-1≤(v:ℝ):=by linarith only[Į (Hj*À (Pj j)),h1]
    have h3:À (Pj j)-1/Hj≤Ħ:=by
     have:(Hj*À (Pj j)-1)/Hj≤Ħ:=ð h2 Ŝ.le;have dc:(Hj*À (Pj j)-1)/Hj=À (Pj j)-1/Hj:=by field_simp
     linarith only[this,dc]
    rw[Ż j (by omega),Ļ ϥ]at h3;have fB:(100:ℝ)≤(j:ℝ)^(4*j)*À Å^(j-1)*À È:=by
     have cF:(1:ℝ)≤(j:ℝ)^(4*j):=ì (by exact_mod_cast(by omega:1≤j));have ca:(1:ℝ)≤À Å^(j-1):=ì (by linarith only[be]);have hC:(1:ℝ)≤(j:ℝ)^(4*j)*À Å^(j-1):=by nlinarith only[cF,ca]
     nlinarith only[hC,bz]
    have ϟ:1/Hj≤1:=ö (by linarith only[ώ]) Ŝ.le;linarith only[h3,fB,ϟ]
   have cn:Ħ≤(j:ℝ)^(4*j+2)*À Å^j:=by
    have h1:(v:ℝ)≤(⌊Hj*À (Qj j)⌋₊:ℝ):=by exact_mod_cast(Ã.1 hv).2
    have h2:(v:ℝ)≤Hj*À (Qj j):=Ê h1 (Ċ (ù Ŝ.le (by rw[ļ j (by omega),Ļ ϥ];positivity)));have h3:Ħ≤À (Qj j):=(ē Ŝ).2 (by linarith only[h2]);rw[ļ j (by omega),Ļ ϥ]at h3;exact h3
   have ii:∀t∈â,‖ę v t‖^2≤∑w∈al,let r:=⌈Ħ/((w:ℝ)/ç)⌉₊;Á (2*Ć*(r:ℝ)*((w:ℝ)/ç))*‖ę v t*(ŝ w t)^r‖^2:=by
    intro t ht;have is:=ht.2.2 (j-1) d8 (by omega);simp only[ã,not_forall,not_le]at is;obtain⟨w,hw,dy⟩:=is;have j6:1≤Á (2*Ć*(⌈Ħ/((w:ℝ)/ç)⌉₊:ℝ)*((w:ℝ)/ç))*‖(ŝ w t)^⌈Ħ/((w:ℝ)/ç)⌉₊‖^2:=by
     set r:=⌈Ħ/((w:ℝ)/ç)⌉₊;have hq:Á (-Ć*(w:ℝ)/ç)≤‖ŝ w t‖:=dy.le;have ln:Á (-Ć*(w:ℝ)/ç)^(2*r)≤‖ŝ w t‖^(2*r):=Û (Î _).le hq (2*r);have jX:Á (2*Ć*(r:ℝ)*((w:ℝ)/ç))*Á (-Ć*(w:ℝ)/ç)^(2*r)=1:=by
      rw[←Đ,←ĉ];push_cast;have:2*Ć*(r:ℝ)*((w:ℝ)/ç)+2*(r:ℝ)*(-Ć*(w:ℝ)/ç)=0:=by ring
      rw[this,bP]
     have dh:‖(ŝ w t)^r‖^2=‖ŝ w t‖^(2*r):=by rw[norm_pow,←mj,Ζ]
     rw[dh,←jX];exact É ln (Î _).le
    have fe:‖ę v t‖^2≤Á (2*Ć*(⌈Ħ/((w:ℝ)/ç)⌉₊:ℝ)*((w:ℝ)/ç))*‖ę v t*(ŝ w t)^⌈Ħ/((w:ℝ)/ç)⌉₊‖^2:=by
     rw[Ģ,eQ];calc‖ę v t‖^2=‖ę v t‖^2*1:=(cf _).symm
     _≤‖ę v t‖^2*(Á (2*Ć*(⌈Ħ/((w:ℝ)/ç)⌉₊:ℝ)*((w:ℝ)/ç))*‖(ŝ w t)^⌈Ħ/((w:ℝ)/ç)⌉₊‖^2):=É j6 (ò _)
     _=_:=by ring
    have lf:w∈al:=hw;exact fe.trans (ck (f:=fun(w:ℕ)=>let r:=⌈Ħ/((w:ℝ)/ç)⌉₊;Á (2*Ć*(r:ℝ)*((w:ℝ)/ç))*‖ę v t*(ŝ w t)^r‖^2) (fun _ _=>by dsimp only;positivity) lf)
   have gD:Ü (fun t=>‖ę v t‖^2) â Ķ:=((Ű v).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ś;have d_:∀w∈al,Ü (fun t=>let r:=⌈Ħ/((w:ℝ)/ç)⌉₊;Á (2*Ć*(r:ℝ)*((w:ℝ)/ç))*‖ę v t*(ŝ w t)^r‖^2) (ê (-T) T) Ķ:=by intro w _;exact((((Ű v).mul ((aX w).pow _)).norm.pow 2).continuousOn.integrableOn_Icc).const_mul _
   have d':∫t in â,‖ę v t‖^2≤∑w∈al,let r:=⌈Ħ/((w:ℝ)/ç)⌉₊;Á (2*Ć*(r:ℝ)*((w:ℝ)/ç))*∫t in(-T)..T,‖ę v t*(ŝ w t)^r‖^2:=by have h1:=ü gD (am al fun w hw=>(d_ w hw).mono_set Ś) ś ii;rw[Ě al fun w hw=>(d_ w hw).mono_set Ś]at h1;refine h1.trans (Ë fun w hw=>?_);dsimp only;rw[Ò];refine É ?_ (Î _).le;rw[ä (by linarith only[Ϧ]),←á];exact Ĕ ((((Ű v).mul ((aX w).pow _)).norm.pow 2).continuousOn.integrableOn_Icc) (Ñ fun _=>ò _) (Ñ Ś)
   have hR:∀w∈al,let r:=⌈Ħ/((w:ℝ)/ç)⌉₊;4*Á (-2*ź*Ħ)*(Á (2*Ć*(r:ℝ)*((w:ℝ)/ç))*∫t in(-T)..T,‖ę v t*(ŝ w t)^r‖^2)≤384*(10:ℝ)^18*Á (-Ħ/(30*(j:ℝ)*((j-1:ℕ):ℝ))):=by
    intro w hw;dsimp only;set ũ:=(w:ℝ)/ç;set r:=⌈Ħ/ũ⌉₊;have Ŋ:(99/100:ℝ)*(if j-1=1 then À È else((j-1:ℕ):ℝ)^(4*(j-1))*À Å^(j-2)*À È)≤ũ:=by
     have h1:(⌊ç*À (Pj (j-1))⌋₊:ℝ)≤(w:ℝ):=by exact_mod_cast(Ã.1 hw).1
     have h2:ç*À (Pj (j-1))-1≤(w:ℝ):=by linarith only[Į (ç*À (Pj (j-1))),h1]
     have h3:À (Pj (j-1))-1/ç≤ũ:=by
      have:(ç*À (Pj (j-1))-1)/ç≤ũ:=ð h2 a4.le;have dc:(ç*À (Pj (j-1))-1)/ç=À (Pj (j-1))-1/ç:=by field_simp
      linarith only[this,dc]
     rw[Ż (j-1) (by omega),show j-1-1=j-2 by omega]at h3;have fB:(100:ℝ)≤(if j-1=1 then À È else((j-1:ℕ):ℝ)^(4*(j-1))*À Å^(j-2)*À È):=by
      split_ifs;·linarith only[bz]
      ·have cF:(1:ℝ)≤((j-1:ℕ):ℝ)^(4*(j-1)):=ì (by exact_mod_cast(by omega:1≤j-1));have ca:(1:ℝ)≤À Å^(j-2):=ì (by linarith only[be]);have hC:(1:ℝ)≤((j-1:ℕ):ℝ)^(4*(j-1))*À Å^(j-2):=by nlinarith only[cF,ca]
       nlinarith only[hC,bz]
     have ϟ:1/ç≤1:=ö (by linarith only[ύ]) a4.le;linarith only[h3,fB,ϟ]
    have cm:ũ≤ if j-1=1 then À Å else((j-1:ℕ):ℝ)^(4*(j-1)+2)*À Å^(j-1):=by
     have h1:(w:ℝ)≤(⌊ç*À (Qj (j-1))⌋₊:ℝ):=by exact_mod_cast(Ã.1 hw).2
     have h2:(w:ℝ)≤ç*À (Qj (j-1)):=Ê h1 (Ċ (ù a4.le (by rw[ļ (j-1) (by omega)];split_ifs<;>positivity)));have h3:ũ≤À (Qj (j-1)):=(ē a4).2 (by linarith only[h2]);rw[ļ (j-1) (by omega)]at h3;exact h3
    obtain⟨h_,bq,jm⟩:=aF ĩ Ŷ ag bK Ż χ cn Ŋ cm;set g1:=(Ä ⌈max (Pj (j-1)) (Á ũ)⌉₊ ⌊min (Qj (j-1)) (Á (((w+1:ℕ):ℝ)/ç))⌋₊).filter ë;set Ğ:=Á ũ;set Ť:=Á (((w+1:ℕ):ℝ)/ç);have aS:Ť=Ğ*Á (1/ç):=by simp only[Ť,Ğ,ũ,←ĉ];congr 1;push_cast;ring
    have dX:Ğ≤Ť:=by rw[aS];exact le_mul_of_one_le_right (Î _).le (Ř (by positivity))
    have aZ:∀p∈g1,Ğ≤(p:ℝ)∧(p:ℝ)≤Ť:=fun p hp=>by have hi:=Ã.1 (Â.1 hp).1;exact⟨Ê (Ú _ _) (Ö.1 hi.1),Ê ((Ð (g4 (ŏ (j-1) (by omega)).le (Î _).le)).1 hi.2) (ml _ _)⟩
    set M:=X*Á (-Ħ);have a3:X≤M*Ğ^r:=by
     have h1:Ğ^r=Á ((r:ℝ)*ũ):=(Đ ũ r).symm;rw[h1];simp only[M];have h2:(1:ℝ)≤Á (-Ħ)*Á ((r:ℝ)*ũ):=by rw[←ĉ];exact Ř (by linarith only[bq])
     nlinarith only[h2,Ϧ,ľ]
    have iR:1≤M*Ğ^r:=Ê (by linarith only[Ý (Á 1000),Ϧ,ľ]) a3;have bu:=η g1 (fun p hp=>(Â.1 hp).2) Ğ Ť (Î _) dX aZ r M T (by positivity) fY iR (fun m=>ď.indicator f m/((Ň m+1:ℕ):ℂ)) f (fun m=>by
     rw[fK,Ā];have h1:‖ď.indicator f m‖≤1:=by
      by_cases h:m∈ď;·rw[ĭ h];exact aV m
      ·rw[Ą h,β];norm_num
     have h2:(1:ℝ)≤((Ň m+1:ℕ):ℝ):=by exact_mod_cast Nat.succ_pos _
     exact ö (Ê h1 h2) (Ŀ _)) aV;have gb:∑p∈g1,(1:ℝ)/(p:ℝ)≤3:=Ŏ (Ř (by positivity)) (by linarith only[ύ]) aS.le g1 aZ;have jn:Á (12*∑p∈g1,(1:ℝ)/(p:ℝ))≤(10:ℝ)^18:=(æ.2 (by linarith only[gb])).trans bf;have kQ:T+2*M*Ť^r≤3*(M*Ğ^r)*Á ((r:ℝ)/ç):=by
     have de:Ť^r=Ğ^r*Á ((r:ℝ)/ç):=by rw[aS,eQ];congr 1;rw[←Đ,mI]
     rw[de];have h1:1≤Á ((r:ℝ)/ç):=Ř (by positivity);have h2:T≤M*Ğ^r:=by linarith only[Ϧ,ľ,a3]
     nlinarith only[ϯ (by positivity:0<M) (ă (Î ũ) r),Ϧ,ľ,a3,h1]
    have kI:∫t in(-T)..T,‖ę v t*(ŝ w t)^r‖^2≤96*(10:ℝ)^18*((Í r:ℝ)^2)*Á ((r:ℝ)/ç):=by
     have ki:∀t,ę v t=∑m∈Ä ⌈M⌉₊ ⌊2*M⌋₊,(ď.indicator f m/((Ň m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Æ*t)):=fun t=>by simp only[ę,M,Ħ,dA,eP]
     have kj:∀t,ŝ w t=∑p∈g1,f p*(p:ℂ)^(-(1+Æ*t)):=fun _=>rfl;calc∫t in(-T)..T,‖ę v t*(ŝ w t)^r‖^2≤32*(T+2*M*Ť^r)*((Í r:ℝ)^2/(M*Ğ^r))*Á (12*∑p∈g1,(1:ℝ)/(p:ℝ)):=by simp_rw[ki,kj];exact bu
     _≤32*(3*(M*Ğ^r)*Á ((r:ℝ)/ç))*((Í r:ℝ)^2/(M*Ğ^r))*(10:ℝ)^18:=by gcongr
     _=96*(10:ℝ)^18*((Í r:ℝ)^2)*Á ((r:ℝ)/ç):=by
      have kT:M≠0:=by positivity
      have ik:Ğ≠0:=(Î _).ne';field_simp[kT,ik];ring
    calc 4*Á (-2*ź*Ħ)*(Á (2*Ć*(r:ℝ)*ũ)*∫t in(-T)..T,‖ę v t*(ŝ w t)^r‖^2)≤4*Á (-2*ź*Ħ)*(Á (2*Ć*(r:ℝ)*ũ)*(96*(10:ℝ)^18*((Í r:ℝ)^2)*Á ((r:ℝ)/ç))):=by gcongr
    _=384*(10:ℝ)^18*(Á (-2*ź*Ħ)*Á (2*Ć*(r:ℝ)*ũ)*((Í r:ℝ)^2)*Á ((r:ℝ)/ç)):=by ring
    _≤384*(10:ℝ)^18*Á (-Ħ/(30*(j:ℝ)*((j-1:ℕ):ℝ))):=by gcongr
   calc 4*Á (-2*ź*Ħ)*∫t in â,‖ę v t‖^2≤4*Á (-2*ź*Ħ)*∑w∈al,let r:=⌈Ħ/((w:ℝ)/ç)⌉₊;Á (2*Ć*(r:ℝ)*((w:ℝ)/ç))*∫t in(-T)..T,‖ę v t*(ŝ w t)^r‖^2:=É d' (by positivity)
   _=∑w∈al,let r:=⌈Ħ/((w:ℝ)/ç)⌉₊;4*Á (-2*ź*Ħ)*(Á (2*Ć*(r:ℝ)*((w:ℝ)/ç))*∫t in(-T)..T,‖ę v t*(ŝ w t)^r‖^2):=Ù _ _ _
   _≤∑_w∈al,(384*(10:ℝ)^18*Á (-Ħ/(30*(j:ℝ)*((j-1:ℕ):ℝ)))):=Ë hR
   _=384*(10:ℝ)^18*(al.card:ℝ)*Á (-Ħ/(30*(j:ℝ)*((j-1:ℕ):ℝ))):=by simp;ring
  have gi:∀t∈â,‖į t‖^2≤(Ij.card:ℝ)*∑v∈Ij,4*Á (-2*ź*((v:ℝ)/Hj))*‖ę v t‖^2:=by
   intro t ht;have h1:‖į t‖^2≤(Ij.card:ℝ)*∑v∈Ij,‖ŷ v t*ę v t‖^2:=by
    calc‖į t‖^2≤(∑v∈Ij,‖ŷ v t*ę v t‖)^2:=Û (õ _) (ő _ _) 2
    _≤(Ij.card:ℝ)*∑v∈Ij,‖ŷ v t*ę v t‖^2:=by have dv:=sq_sum_le_card_mul_sum_sq (s:=Ij) (f:=fun v=>‖ŷ v t*ę v t‖);exact dv
   refine h1.trans (É (Ë fun v hv=>?_) (Ŀ _));rw[Ģ,eQ];have hq:=dp t ht v hv;have ib:‖ŷ v t‖^2≤4*Á (-2*ź*((v:ℝ)/Hj)):=by
    have jo:Á (-ź*(v:ℝ)/Hj)^2=Á (-2*ź*((v:ℝ)/Hj)):=by rw[sq,←ĉ];congr 1;ring
    calc‖ŷ v t‖^2≤(2*Á (-ź*(v:ℝ)/Hj))^2:=Û (õ _) hq 2
    _=4*Á (-ź*(v:ℝ)/Hj)^2:=by ring
    _=4*Á (-2*ź*((v:ℝ)/Hj)):=by rw[jo]
   gcongr
  have fs:∫t in â,‖į t‖^2≤(Ij.card:ℝ)*∑v∈Ij,4*Á (-2*ź*((v:ℝ)/Hj))*∫t in â,‖ę v t‖^2:=by have ev:∀v∈Ij,Ü (fun t=>‖ę v t‖^2) â Ķ:=fun v _=>((Ű v).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ś;have h1:=ü bo ((am Ij fun v hv=>(ev v hv).const_mul _).const_mul (Ij.card:ℝ)) ś gi;rw[Ò,Ě Ij fun v hv=>(ev v hv).const_mul _]at h1;refine h1.trans (cJ (by congr 1;refine Ç rfl fun v _=>Ò _ _))
  have b8:(Ij.card:ℝ)≤2*Hj*À (Qj j):=by
   rw[eF,ϔ];have h1:(⌊Hj*À (Qj j)⌋₊+1-⌊Hj*À (Pj j)⌋₊:ℕ)≤⌊Hj*À (Qj j)⌋₊+1:=ŋ _ _;have aL:(1:ℝ)≤À (Qj j):=by rw[ļ j (by omega),Ļ ϥ];have cF:(1:ℝ)≤(j:ℝ)^(4*j+2):=ì (by exact_mod_cast(by omega:1≤j));have ca:(1:ℝ)≤À Å^j:=ì (by linarith only[be]);nlinarith only[cF,ca]
   have h2:((⌊Hj*À (Qj j)⌋₊+1:ℕ):ℝ)≤Hj*À (Qj j)+1:=by push_cast;linarith only[Ċ (by positivity:(0:ℝ)≤Hj*À (Qj j)),bK,as,be,aL]
   have kt:((⌊Hj*À (Qj j)⌋₊+1-⌊Hj*À (Pj j)⌋₊:ℕ):ℝ)≤((⌊Hj*À (Qj j)⌋₊+1:ℕ):ℝ):=by exact_mod_cast h1
   nlinarith only[ώ,aL,h2,kt]
  have cD:(al.card:ℝ)≤2*Hj*À (Qj j):=by
   rw[eE,ϔ];have h1:(⌊ç*À (Qj (j-1))⌋₊+1-⌊ç*À (Pj (j-1))⌋₊:ℕ)≤⌊ç*À (Qj (j-1))⌋₊+1:=ŋ _ _;have iZ:ç≤Hj:=by rw[b9,eI];gcongr;exact_mod_cast ŋ j 1
   have gz:À (Qj (j-1))≤À (Qj j):=Ô (ŏ (j-1) (by omega)) (Ê (Ĥ (j-1) j (by omega) (by omega)).le (ϙ j (by omega)));have aL:(1:ℝ)≤À (Qj j):=by rw[ļ j (by omega),Ļ ϥ];have cF:(1:ℝ)≤(j:ℝ)^(4*j+2):=ì (by exact_mod_cast(by omega:1≤j));have ca:(1:ℝ)≤À Å^j:=ì (by linarith only[be]);nlinarith only[cF,ca]
   have h2:((⌊ç*À (Qj (j-1))⌋₊+1:ℕ):ℝ)≤ç*À (Qj (j-1))+1:=by have cV:0≤ç*À (Qj (j-1)):=ù a4.le (by rw[ļ (j-1) (by omega)];split_ifs<;>positivity);push_cast;linarith only[Ċ cV]
   have h3:ç*À (Qj (j-1))≤Hj*À (Qj j):=Œ iZ gz (by rw[ļ (j-1) (by omega)];split_ifs<;>positivity) Ŝ.le;have kt:((⌊ç*À (Qj (j-1))⌋₊+1-⌊ç*À (Pj (j-1))⌋₊:ℕ):ℝ)≤((⌊ç*À (Qj (j-1))⌋₊+1:ℕ):ℝ):=by exact_mod_cast h1
   nlinarith only[kt,h2,h3,ώ,aL]
  have iz:∀v∈Ij,(2*Hj*À (Qj j))^3*Á (-((v:ℝ)/Hj)/(30*(j:ℝ)*((j-1:ℕ):ℝ)))≤(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=fun v hv=>aQ È Å Hj j v Pj Qj ĩ ag bK ϫ (by linarith only[ώ]) (by rw[Ż j (by omega),Ļ ϥ]) (by rw[ļ j (by omega),Ļ ϥ]) hv;have iI:(1:ℝ)≤T/(X/Å)+1:=le_add_of_nonneg_left (ϰ fY.le (hN aM eZ).le);have Ϛ:0<2*Hj*À (Qj j):=by
   have:0<À (Qj j):=by rw[ļ j (by omega),Ļ ϥ];positivity
   exact ϯ (ϯ two_pos Ŝ) this
  calc∫t in â,‖į t‖^2≤(Ij.card:ℝ)*∑v∈Ij,(384*(10:ℝ)^18*(al.card:ℝ)*Á (-((v:ℝ)/Hj)/(30*(j:ℝ)*((j-1:ℕ):ℝ)))):=fs.trans (É (Ë dM) (Ŀ _))
  _≤(2*Hj*À (Qj j))*∑v∈Ij,(384*(10:ℝ)^18*(2*Hj*À (Qj j))*Á (-((v:ℝ)/Hj)/(30*(j:ℝ)*((j-1:ℕ):ℝ)))):=Œ b8 (Ë fun v _=>Õ (É cD (by norm_num)) (Î _).le) (š fun v _=>ù (ù (by norm_num) (Ŀ _)) (Î _).le) Ϛ.le
  _=384*(10:ℝ)^18*∑v∈Ij,((2*Hj*À (Qj j))^2*Á (-((v:ℝ)/Hj)/(30*(j:ℝ)*((j-1:ℕ):ℝ)))):=by rw[Ù,Ù];refine Ç rfl fun v _=>by ring
  _≤384*(10:ℝ)^18*∑v∈Ij,((2*Hj*À (Qj j))^3*Á (-((v:ℝ)/Hj)/(30*(j:ℝ)*((j-1:ℕ):ℝ))))/(2*Hj*À (Qj j)):=by refine É (Ë fun v _=>cJ ?_) (by norm_num);have Ϲ:2*Hj*À (Qj j)≠0:=Ϛ.ne';field_simp[Ϲ]
  _≤384*(10:ℝ)^18*∑_v∈Ij,((À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2))/(2*Hj*À (Qj j)):=É (Ë fun v hv=>ð (iz v hv) Ϛ.le) (by norm_num)
  _=384*(10:ℝ)^18*((Ij.card:ℝ)/(2*Hj*À (Qj j)))*((À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2)):=by rw[ů,Ϯ];ring
  _≤384*(10:ℝ)^18*1*((À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2)):=by
   have iK:(Ij.card:ℝ)/(2*Hj*À (Qj j))≤1:=(div_le_one Ϛ).2 b8;have cV:0≤(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by positivity
   exact Õ (É iK (by norm_num)) cV
  _≤(10:ℝ)^23*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by
   have cV:0≤(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by positivity
   have h1:(384:ℝ)*(10:ℝ)^18*1≤(10:ℝ)^23*(T/(X/Å)+1):=by nlinarith only[iI]
   calc 384*(10:ℝ)^18*1*((À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2))≤(10:ℝ)^23*(T/(X/Å)+1)*((À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2)):=Õ h1 cV
   _=_:=by ring
 have dV:0≤(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by positivity
 linarith only[fd,fH,fI,eB,dV]
end
lemma sol_L10:type_of%@φ:=@φ
section
open Finset MeasureTheory Set
set_option maxHeartbeats 800000 in lemma main_R07(hS1:H1)(hS2:H2)(hS3:H3)(n_R10:(∃C a' a_:ℝ,0<C∧∀X È Å T:ℝ,a_≤X→a'≤È→À Å^(480:ℕ)≤È→È≤Å→Å≤Á (é (À X))→1≤T→T≤X/2→let Pj:ℕ→ℝ:=fun j=>if j=1 then È else Á ((j:ℝ)^(4*j)*À Å^(j-1)*À È);let Qj:ℕ→ℝ:=fun j=>if j=1 then Å else Á ((j:ℝ)^(4*j+2)*À Å^j);let ġ:=(Ä 1 ⌊é (À X)⌋₊).filter (fun j=>Qj j≤Á (é (À X)));let S:cg ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j≥1,Qj j≤Á (é (À X))→∃p,p.Prime∧p∣n∧Pj j≤p∧(p:ℝ)≤Qj j};∀f:ℕ→ℂ,f 1=1→(∀m n,f (m*n)=f m*f n)→(∀n,‖f n‖≤1)→∀ô:ℝ,|ô|≤X→let dF:ℝ→ℝ:=fun t=>∑p∈(Ä 1 ⌊X⌋₊).filter ë,(1-(f p*Ï (-Æ*t*À (p:ℝ))).re)/(p:ℝ);(∀t,|t|≤X→dF ô≤dF t)→let Ġ:cg ℝ:=if(1/8:ℝ)*À (À X)≤dF ô then ê (-T) T else{t∈ê (-T) T|À X^(1/16:ℝ)< |t-ô|};let sm:ℕ→ℝ→Prop:=fun j t=>let Hj:=(j:ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ);let ź:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));∀v∈Ä ⌊Hj*À (Pj j)⌋₊ ⌊Hj*À (Qj j)⌋₊,‖∑p∈(Ä ⌈Max.max (Pj j) (Á ((v:ℝ)/Hj))⌉₊ ⌊Min.min (Qj j) (Á (((v+1:ℕ):ℝ)/Hj))⌋₊).filter ë,f p*(p:ℂ)^(-(1+Æ*t))‖≤Á (-ź*(v:ℝ)/Hj);∫t in{t∈Ġ|∀j∈ġ,¬sm j t},‖∑n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Æ*t))‖^2≤C*(T/(X/Å)+1)*(1/À X^(1/50:ℝ)))):(∃C a' a_:ℝ,0<C∧∀X È Å T:ℝ,a_≤X→a'≤È→À Å^(480:ℕ)≤È→È≤Å→Å≤Á (é (À X))→1≤T→T≤X/2→let S:cg ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→(if j=1 then Å else Á ((j:ℝ)^(4*j+2)*À Å^j))≤Á (é (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then È else Á ((j:ℝ)^(4*j)*À Å^(j-1)*À È))≤p∧(p:ℝ)≤(if j=1 then Å else Á ((j:ℝ)^(4*j+2)*À Å^j))};∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀ô:ℝ,|ô|≤X→(∀t:ℝ,|t|≤X→∑p∈(Ä 1 ⌊X⌋₊).filter ë,(1-(f p*Ï (-Æ*ô*À (p:ℝ))).re)/(p:ℝ)≤∑p∈(Ä 1 ⌊X⌋₊).filter ë,(1-(f p*Ï (-Æ*t*À (p:ℝ))).re)/(p:ℝ))→let Δ:ℝ:=∑p∈(Ä 1 ⌊X⌋₊).filter ë,(1-(f p*Ï (-Æ*ô*À (p:ℝ))).re)/(p:ℝ);let Ġ:cg ℝ:=if(1/8:ℝ)*À (À X)≤Δ then ê (-T) T else{t∈ê (-T) T|À X^(1/16:ℝ)< |t-ô|};∫t in Ġ,‖∑n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Æ*t))‖^2≤C*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)+1/À X^(1/50:ℝ))):=by
 have a0:=hS2.1;have a1:=sol_L10;have a2:=n_R10;revert a0 a1 a2;rintro⟨Ϭ,ak,aj,f2,kr⟩⟨ż,Ξ,Μ,f1,kq⟩⟨Ş,Ν,Λ,f0,hz⟩;set C:ℝ:=Ϭ+ż+Ş with a6;refine⟨C,max (max ak Ξ) (max Ν 3),max (max aj Μ) (max Λ (Á 16)),by positivity,fun X È Å T hX ĩ Ŷ ag ex ν ľ=>?_⟩;intro S f eY dj aV ô hU ap Δ Ġ;have gO:aj≤X:=Ê (Ê (à _ _) (à _ _)) hX;have eo:Μ≤X:=Ê (Ê (Ú _ _) (à _ _)) hX;have en:Λ≤X:=Ê (Ê (à _ _) (Ú _ _)) hX;have af:Á 16≤X:=Ê (Ú _ _) (Ê (Ú _ _) hX);have aM:0<X:=Ó (Î 16) af;have gS:ak≤È:=Ê (Ê (à _ _) (à _ _)) ĩ;have eA:Ξ≤È:=Ê (Ê (Ú _ _) (à _ _)) ĩ;have ez:Ν≤È:=Ê (Ê (à _ _) (Ú _ _)) ĩ;have č:Ă Ġ:=by
  dsimp only[Ġ];split_ifs;·exact Ō
  ·exact Ō.inter (i8 ŗ (ų.comp (Ŧ.sub Ø)).measurable)
 have ņ:Ġ⊆ê (-T) T:=by
  dsimp only[Ġ];split_ifs;·exact Set.Subset.rfl
  ·exact fun t ht=>ht.1
 let Pj:ℕ→ℝ:=fun j=>if j=1 then È else Á ((j:ℝ)^(4*j)*À Å^(j-1)*À È);let Qj:ℕ→ℝ:=fun j=>if j=1 then Å else Á ((j:ℝ)^(4*j+2)*À Å^j);let ġ:ė ℕ:=(Ä 1 ⌊é (À X)⌋₊).filter (fun j=>Qj j≤Á (é (À X)));let ã:ℕ→ℝ→Prop:=fun j t=>let Hj:ℝ:=(j:ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ);let ź:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));∀v∈Ä ⌊Hj*À (Pj j)⌋₊ ⌊Hj*À (Qj j)⌋₊,‖∑p∈((Ä ⌈max (Pj j) (Á ((v:ℝ)/Hj))⌉₊ ⌊min (Qj j) (Á (((v+1:ℕ):ℝ)/Hj))⌋₊).filter ë),f p*(p:ℂ)^(-(1+Æ*t))‖≤Á (-ź*(v:ℝ)/Hj);let â:ℕ→cg ℝ:=fun j=>{t∈Ġ|ã j t∧∀i∈ġ,i<j→¬ã i t};let ϒ:cg ℝ:={t∈Ġ|∀j∈ġ,¬ã j t};have ą:∀j:ℕ,Ă {t:ℝ|ã j t}:=by
  intro j;let Hj:ℝ:=(j:ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ);let ź:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));have Ω:{t:ℝ|ã j t}=⋂v∈Ä ⌊Hj*À (Pj j)⌋₊ ⌊Hj*À (Qj j)⌋₊,{t:ℝ|‖∑p∈((Ä ⌈max (Pj j) (Á ((v:ℝ)/Hj))⌉₊ ⌊min (Qj j) (Á (((v+1:ℕ):ℝ)/Hj))⌋₊).filter ë),f p*(p:ℂ)^(-(1+Æ*t))‖≤Á (-ź*(v:ℝ)/Hj)}:=by ext t;simp[ã,Hj,ź]
  rw[Ω];exact å _ fun v _=>Ϣ (ř f _ _).measurable ŗ
 have ś:∀j:ℕ,Ă (â j):=by
  intro j;have Ω:â j=Ġ∩{t|ã j t}∩⋂i∈ġ.filter (·<j),({t|ã i t})ᶜ:=by ext t;simp only[â,Ŵ,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,Â];tauto
  rw[Ω];exact(č.inter (ą j)).inter (å _ fun i _=>(ą i).compl)
 have bE:Ă ϒ:=by
  have Ω:ϒ=Ġ∩⋂j∈ġ,({t|ã j t})ᶜ:=by ext t;simp[ϒ]
  rw[Ω];exact č.inter (å _ fun j _=>(ą j).compl)
 set Ÿ:ℝ→ℝ:=fun t=>‖∑n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Æ*t))‖^2 with i1;have ah:∀m∈Ä ⌈X⌉₊ ⌊2*X⌋₊,0< m:=fun m hm=>Ó (ÿ.2 aM) (Ã.1 hm).1;have a5:Ü Ÿ Ġ Ķ:=(Ū _ _ ah).continuousOn.integrableOn_Icc.mono_set ņ;have bD:(ġ:cg ℕ).PairwiseDisjoint â:=by
  intro i hi j hj ho;rw[dD,ŭ];intro t hV e_;rcases cI ho with dx|dy;·exact e_.2.2 i hi dx hV.2.1
  ·exact hV.2.2 j hj dy e_.2.1
 have bC:fR (⋃j∈ġ,â j) ϒ:=by rw[ŭ];intro t hW jE;simp only[Ŭ]at hW;rcases hW with⟨j,hj,e_⟩;exact jE.2 j hj e_.2.1
 have ϩ:Ġ=(⋃j∈ġ,â j)∪ϒ:=by
  ext t;simp only[cc,Ŭ];constructor
  ·intro ht;by_cases ee:∃j∈ġ,ã j t
   ·left;classical
     set a7:=ġ.filter (fun j=>ã j t);have Ϲ:a7.Nonempty:=by rcases ee with⟨j,hj,bU⟩;exact⟨j,Â.2 ⟨hj,bU⟩⟩
     set j0:=a7.min' Ϲ;have aa:j0∈a7:=eU a7 Ϲ;refine⟨j0,(Â.1 aa).1,ht,(Â.1 aa).2,?_⟩;intro i hi dx bU;exact not_le.2 dx (e3 a7 i (Â.2 ⟨hi,bU⟩))
   ·right;push_neg at ee;exact⟨ht,ee⟩
  ·rintro(⟨j,_,ht,_⟩|⟨ht,_⟩)<;>exact ht
 have μ:∫t in Ġ,Ÿ t=(∑j∈ġ,∫t in â j,Ÿ t)+∫t in ϒ,Ÿ t:=by
  have cz:Ü Ÿ ϒ Ķ:=a5.mono_set (fun t ht=>ht.1);have cB:Ü Ÿ (⋃j∈ġ,â j) Ķ:=a5.mono_set (fun t ht=>by simp only[Ŭ]at ht;rcases ht with⟨_,_,hY,_⟩;exact hY);conv_lhs=>rw[ϩ]
  rw[œ bC bE cB cz];congr 1;exact δ ġ (fun j _=>ś j) bD (fun j _=>a5.mono_set (fun t ht=>ht.1))
 rw[μ];set J2:=ġ.filter (fun j=>2≤j)with Ϫ;have iX:∑j∈ġ,∫t in â j,Ÿ t≤(∫t in â 1,Ÿ t)+∑j∈J2,∫t in â j,Ÿ t:=by
  by_cases h1:1∈ġ
  ·have aR:ġ=insert 1 J2:=by
    ext j;simp only[Ϫ,ħ,Â];constructor;·intro hj;have jl:1≤j:=(Ã.1 (Â.1 hj).1).1;by_cases gB:j=1;exact Or.inl gB;exact Or.inr ⟨hj,by omega⟩
    ·rintro(rfl|⟨hj,_⟩);exact h1;exact hj
   rw[aR,ŀ (by simp[Ϫ])]
  ·have aR:ġ=J2:=by
    ext j;simp only[Ϫ,Â];constructor;·intro hj;have jl:1≤j:=(Ã.1 (Â.1 hj).1).1;have dZ:j≠1:=fun h=>h1 (h▸hj);exact⟨hj,by omega⟩
    ·exact fun h=>h.1
   rw[aR];have cV:0≤∫t in â 1,Ÿ t:=ϕ (ś 1) fun t _=>ò _;linarith
 have cC:â 1={t∈Ġ|∀v∈Ä ⌊(È^(1/12:ℝ)/À Å^(1/3:ℝ))*À È⌋₊ ⌊(È^(1/12:ℝ)/À Å^(1/3:ℝ))*À Å⌋₊,‖∑p∈((Ä ⌈max È (Á ((v:ℝ)/(È^(1/12:ℝ)/À Å^(1/3:ℝ))))⌉₊ ⌊min Å (Á (((v+1:ℕ):ℝ)/(È^(1/12:ℝ)/À Å^(1/3:ℝ))))⌋₊).filter ë),f p*(p:ℂ)^(-(1+Æ*t))‖≤Á (-(1/8:ℝ)*(v:ℝ)/(È^(1/12:ℝ)/À Å^(1/3:ℝ)))}:=by
  ext t;simp only[â,ã,Pj,Qj,Ŵ,cK];have jt:((1:ℕ):ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ)=È^(1/12:ℝ)/À Å^(1/3:ℝ):=by norm_num
  have dJ:-(1/4-(1/12:ℝ)*(1+1/(2*((1:ℕ):ℝ))))=-(1/8:ℝ):=by norm_num
  simp only[jt,dJ];constructor;·rintro⟨ht,bU,_⟩;exact⟨ht,bU⟩
  ·rintro⟨ht,bU⟩;refine⟨ht,bU,fun i hi dx=>?_⟩;have eb:1≤ i:=(Ã.1 (Â.1 hi).1).1;omega
 have l0:∫t in â 1,Ÿ t≤Ϭ*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)):=by rw[cC];exact kr X È Å T gO gS Ŷ ag ex ν ľ f eY dj aV Ġ č ņ
 have lZ:∑j∈J2,∫t in â j,Ÿ t≤ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)):=by
  have ψ:∀j∈J2,∫t in â j,Ÿ t≤ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by intro j hj;have Τ:=Â.1 hj;exact kq X È Å T eo eA Ŷ ag ex ν ľ f eY dj aV Ġ č ņ j Τ.1 Τ.2
  calc∑j∈J2,∫t in â j,Ÿ t≤∑j∈J2,ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=Ë ψ
  _=ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*∑j∈J2,(1:ℝ)/(j:ℝ)^2:=(Ù _ _ _).symm
  _≤ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*1:=by
   have gR:3≤È:=Ê (Ú _ _) (Ê (Ú _ _) ĩ);have as:0<È:=by linarith
   have jp:3≤Å:=Ê gR ag;have eZ:0<Å:=by linarith
   have Ϟ:0≤À Å:=Ĩ (by linarith);exact É (ĺ J2 fun j hj=>(Â.1 hj).2) (by positivity)
  _=ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)):=cf _
 have lY:∫t in ϒ,Ÿ t≤Ş*(T/(X/Å)+1)*(1/À X^(1/50:ℝ)):=hz X È Å T en ez Ŷ ag ex ν ľ f eY dj aV ô hU ap;have gR:3≤È:=Ê (Ú _ _) (Ê (Ú _ _) ĩ);have as:0<È:=by linarith
 have jp:3≤Å:=Ê gR ag;have eZ:0<Å:=by linarith
 have Ϟ:0≤À Å:=Ĩ (by linarith);have j1:0<À X:=by have:=Ô (Î 16) af;rw[Ĭ]at this;linarith
 have b1:0≤T/(X/Å)+1:=by positivity
 have cp:0≤À Å^(1/3:ℝ)/È^(1/12:ℝ):=by positivity
 have co:0≤1/À X^(1/50:ℝ):=by positivity
 have j_:Ϭ*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))+ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))+Ş*(T/(X/Å)+1)*(1/À X^(1/50:ℝ))≤C*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)+1/À X^(1/50:ℝ)):=by rw[a6];nlinarith[ù b1 cp,ù b1 co]
 linarith
set_option maxHeartbeats 800000 in lemma main_R05(hS1:H1)(hS2:H2)(hS3:H3)(n_R10:(∃C a' a_:ℝ,0<C∧∀X È Å T:ℝ,a_≤X→a'≤È→À Å^(480:ℕ)≤È→È≤Å→Å≤Á (é (À X))→1≤T→T≤X/2→let Pj:ℕ→ℝ:=fun j=>if j=1 then È else Á ((j:ℝ)^(4*j)*À Å^(j-1)*À È);let Qj:ℕ→ℝ:=fun j=>if j=1 then Å else Á ((j:ℝ)^(4*j+2)*À Å^j);let ġ:=(Ä 1 ⌊é (À X)⌋₊).filter (fun j=>Qj j≤Á (é (À X)));let S:cg ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j≥1,Qj j≤Á (é (À X))→∃p,p.Prime∧p∣n∧Pj j≤p∧(p:ℝ)≤Qj j};∀f:ℕ→ℂ,f 1=1→(∀m n,f (m*n)=f m*f n)→(∀n,‖f n‖≤1)→∀ô:ℝ,|ô|≤X→let dF:ℝ→ℝ:=fun t=>∑p∈(Ä 1 ⌊X⌋₊).filter ë,(1-(f p*Ï (-Æ*t*À (p:ℝ))).re)/(p:ℝ);(∀t,|t|≤X→dF ô≤dF t)→let Ġ:cg ℝ:=if(1/8:ℝ)*À (À X)≤dF ô then ê (-T) T else{t∈ê (-T) T|À X^(1/16:ℝ)< |t-ô|};let sm:ℕ→ℝ→Prop:=fun j t=>let Hj:=(j:ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ);let ź:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));∀v∈Ä ⌊Hj*À (Pj j)⌋₊ ⌊Hj*À (Qj j)⌋₊,‖∑p∈(Ä ⌈Max.max (Pj j) (Á ((v:ℝ)/Hj))⌉₊ ⌊Min.min (Qj j) (Á (((v+1:ℕ):ℝ)/Hj))⌋₊).filter ë,f p*(p:ℂ)^(-(1+Æ*t))‖≤Á (-ź*(v:ℝ)/Hj);∫t in{t∈Ġ|∀j∈ġ,¬sm j t},‖∑n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Æ*t))‖^2≤C*(T/(X/Å)+1)*(1/À X^(1/50:ℝ)))):(∃C a' a_:ℝ,0<C∧∀X È Å T:ℝ,a_≤X→a'≤È→À Å^(480:ℕ)≤È→È≤Å→Å≤Á (é (À X))→1≤T→let S:cg ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→(if j=1 then Å else Á ((j:ℝ)^(4*j+2)*À Å^j))≤Á (é (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then È else Á ((j:ℝ)^(4*j)*À Å^(j-1)*À È))≤p∧(p:ℝ)≤(if j=1 then Å else Á ((j:ℝ)^(4*j+2)*À Å^j))};∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀M:ℝ,1≤M→(∀t:ℝ,|t|≤X→M≤∑p∈(Ä 1 ⌊X⌋₊).filter ë,(1-(f p*Ï (-Æ*t*À (p:ℝ))).re)/(p:ℝ))→∫t in(-T)..T,‖∑n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Æ*t))‖^2≤C*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)+Á (-M)*M+1/À X^(1/50:ℝ))):=by
 have a0:=hS1.1;have a1:=(main_R07 hS1 hS2 hS3 n_R10);have a2:=(hS3 hS1.2.1);revert a0 a1 a2;rintro⟨Ϭ,f2,kl⟩⟨ż,Ξ,Μ,f1,Ϧ⟩⟨Ş,Ν,Λ,f0,fY⟩;set C:ℝ:=3*Ϭ+ż+4*Ş^2 with a6;refine⟨C,max (max Ξ Ν) 3,max (max Μ Λ) (Á 16),by positivity,fun X È Å T hX ĩ Ŷ ag ex ν=>?_⟩;intro S f eY dj aV M kS iW;have eo:Μ≤X:=Ê (Ê (à _ _) (à _ _)) hX;have en:Λ≤X:=Ê (Ê (Ú _ _) (à _ _)) hX;have af:Á 16≤X:=Ê (Ú _ _) hX;have aM:0<X:=Ó (Î 16) af;have l7:1≤X:=Ê (by have:=Ý (16:ℝ);linarith) af;have eA:Ξ≤È:=Ê (Ê (à _ _) (à _ _)) ĩ;have ez:Ν≤È:=Ê (Ê (Ú _ _) (à _ _)) ĩ;have gR:3≤È:=Ê (Ú _ _) ĩ;have jp:3≤Å:=Ê gR ag;have eZ:0<Å:=by linarith
 have d7:1≤À Å:=by
  have kb:Á 1≤3:=by have:=dC;linarith
  rw[←Ĭ 1];exact Ô (Î 1) (Ê kb jp)
 have kK:16≤À X:=by rw[←Ĭ 16];exact Ô (Î 16) af
 have jZ:1≤À X:=by linarith
 have iG:1≤T/(X/Å)+1:=by
  have:0≤T/(X/Å):=by positivity
  linarith
 have da:0≤À Å^(1/3:ℝ)/È^(1/12:ℝ):=by positivity
 have c':0≤Á (-M)*M:=by positivity
 have c_:0≤1/À X^(1/50:ℝ):=by positivity
 rcases lt_or_ge (X/2) T with kP|ľ
 ·have gM:=kl X T l7 ν (S.indicator f) (fun n=>by by_cases hn:n∈S<;>simp[Set.indicator,hn,aV n]);have mB:T/X+1≤3*(T/X):=by
   have hC:(1:ℝ)/2≤T/X:=by rw[Ď (by norm_num) aM];linarith
   linarith
  have js:(1:ℝ)/Å≤À Å^(1/3:ℝ)/È^(1/12:ℝ):=by
   have h1:È^(1/12:ℝ)≤Å:=by
    calc È^(1/12:ℝ)≤È^(1:ℝ):=Ī (by linarith) (by norm_num)
    _=È:=bM _
    _≤Å:=ag
   have h2:(1:ℝ)≤À Å^(1/3:ℝ):=ō d7 (by norm_num);calc(1:ℝ)/Å≤1/È^(1/12:ℝ):=ß (by positivity) h1
   _≤À Å^(1/3:ℝ)/È^(1/12:ℝ):=by gcongr
  have kR:T/X≤(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)):=by
   have Ω:T/X=(T/(X/Å))*(1/Å):=by field_simp
   rw[Ω];calc(T/(X/Å))*(1/Å)≤(T/(X/Å)+1)*(1/Å):=by gcongr;linarith
   _≤(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)):=by gcongr
  calc∫t in(-T)..T,‖∑n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Æ*t))‖^2≤Ϭ*(T/X+1):=gM
  _≤3*Ϭ*(T/X):=by nlinarith
  _≤3*Ϭ*((T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))):=by gcongr
  _≤C*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)+Á (-M)*M+1/À X^(1/50:ℝ)):=by
   have k1:3*Ϭ≤C:=by rw[a6];linarith[ò Ş]
   calc 3*Ϭ*((T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)))=(3*Ϭ*(T/(X/Å)+1))*(À Å^(1/3:ℝ)/È^(1/12:ℝ)):=by ring
   _≤(C*(T/(X/Å)+1))*(À Å^(1/3:ℝ)/È^(1/12:ℝ)):=by gcongr
   _≤C*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)+Á (-M)*M+1/À X^(1/50:ℝ)):=by gcongr;linarith
 ·set eK:ℝ→ℝ:=fun t=>∑p∈(Ä 1 ⌊X⌋₊).filter ë,(1-(f p*Ï (-Æ*t*À (p:ℝ))).re)/(p:ℝ)with ke;have iO:IsCompact (ê (-X) X):=isCompact_Icc;have Ϲ:(ê (-X) X).Nonempty:=⟨0,by constructor<;>linarith⟩;obtain⟨ô,c9,ap⟩:=iO.exists_isMinOn Ϲ (ai X f).continuousOn;have aq:|ô|≤X:=eR.2 c9;have bT:∀t:ℝ,|t|≤X→eK ô≤eK t:=fun t ht=>ap (eR.1 ht);set Δ:ℝ:=eK ô with iV;have gT:M≤Δ:=iW ô aq;set Ÿ:ℝ→ℝ:=fun t=>‖∑n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Æ*t))‖^2 with i1;have ah:∀m∈Ä ⌈X⌉₊ ⌊2*X⌋₊,0< m:=fun m hm=>Ó (ÿ.2 aM) (Ã.1 hm).1;have gV:þ Ÿ:=Ū _ _ ah;have au:Ü Ÿ (ê (-T) T) Ķ:=gV.continuousOn.integrableOn_Icc;have iY:∫t in(-T)..T,Ÿ t=∫t in ê (-T) T,Ÿ t:=by rw[ä (by linarith),á]
  rw[iY];have ϗ:=Ϧ X È Å T eo eA Ŷ ag ex ν ľ f eY dj aV ô aq bT;dsimp only at ϗ;by_cases c2:(1/8:ℝ)*À (À X)≤Δ
  ·rw[bb c2]at ϗ;calc∫t in ê (-T) T,Ÿ t≤ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)+1/À X^(1/50:ℝ)):=ϗ
   _≤C*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)+Á (-M)*M+1/À X^(1/50:ℝ)):=by
    have k0:ż≤C:=by rw[a6];linarith[ò Ş]
    have h1:ż*(T/(X/Å)+1)≤C*(T/(X/Å)+1):=by gcongr
    calc ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)+1/À X^(1/50:ℝ))≤C*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)+1/À X^(1/50:ℝ)):=by gcongr
    _≤C*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)+Á (-M)*M+1/À X^(1/50:ℝ)):=by gcongr;linarith
  ·rw[Ļ c2]at ϗ;push_neg at c2;set L:ℝ:=À X^(1/16:ℝ)with kV;have km:0<L:=Real.rpow_pos_of_pos (by linarith) _;set aH:cg ℝ:={t∈ê (-T) T| |t-ô|≤L}with iT;set Ġ:cg ℝ:={t∈ê (-T) T|L< |t-ô|}with iS;have cA:Ă aH:=Ō.inter (Ϣ (ų.comp (Ŧ.sub Ø)).measurable ŗ);have č:Ă Ġ:=Ō.inter (i8 ŗ (ų.comp (Ŧ.sub Ø)).measurable);have ei:fR aH Ġ:=ŭ.2 fun t li hY=>not_lt.2 li.2 hY.2;have ϩ:ê (-T) T=aH∪Ġ:=by
    ext t;simp only[aH,Ġ,cc,Ŵ];constructor
    ·intro ht;rcases le_or_gt |t-ô| L with h|h;·exact Or.inl ⟨ht,h⟩
     ·exact Or.inr ⟨ht,h⟩
    ·rintro(⟨ht,_⟩|⟨ht,_⟩)<;>exact ht
   have μ:∫t in ê (-T) T,Ÿ t=(∫t in aH,Ÿ t)+∫t in Ġ,Ÿ t:=by rw[ϩ,œ ei č (au.mono_set (fun t ht=>ht.1)) (au.mono_set (fun t ht=>ht.1))]
   rw[μ];have ep:∀t∈aH,Ÿ t≤2*Ş^2*(Á (-Δ)/(1+|t-ô|)^2+1/L^2):=by
    intro t ht;have f':|t|≤X/2:=by have:=eR.2 ht.1;linarith
    have h3:=fY X È Å en ez Ŷ ag ex f eY dj aV ô aq c2 bT t f' ht.2;have dv:Ÿ t≤(Ş*(Á (-Δ/2)/(1+|t-ô|)+1/L))^2:=by exact Û (õ _) h3 2
    have bL:∀a b:ℝ,(a+b)^2≤2*(a^2+b^2):=fun a b=>by nlinarith[ò (a-b)]
    have gJ:(Á (-Δ/2))^2=Á (-Δ):=by rw[sq,←ĉ];congr 1;ring
    calc Ÿ t≤Ş^2*(Á (-Δ/2)/(1+|t-ô|)+1/L)^2:=by simpa[eQ]using dv
    _≤Ş^2*(2*((Á (-Δ/2)/(1+|t-ô|))^2+(1/L)^2)):=by gcongr;exact bL _ _
    _=2*Ş^2*(Á (-Δ)/(1+|t-ô|)^2+1/L^2):=by rw[hK,hK,gJ,one_pow];ring
   have Ľ:aH⊆ê (ô-L) (ô+L):=by intro t ht;have:=eR.1 ht.2;exact⟨by linarith,by linarith⟩
   set G:ℝ→ℝ:=fun t=>2*Ş^2*(Á (-Δ)/(1+|t-ô|)^2+1/L^2)with i0;have gU:þ G:=by
    apply Ź Ø;apply Continuous.add _ Ø;apply aE Ø;·exact(Ø.add (ų.comp (Ŧ.sub Ø))).pow 2
    ·intro t;positivity
   have fZ:Ü G (ê (ô-L) (ô+L)) Ķ:=gU.continuousOn.integrableOn_Icc;have dl:∫t in aH,Ÿ t≤∫t in ê (ô-L) (ô+L),G t:=by
    calc∫t in aH,Ÿ t≤∫t in aH,G t:=ü (au.mono_set (fun t ht=>ht.1)) (fZ.mono_set Ľ) cA ep
    _≤∫t in ê (ô-L) (ô+L),G t:=Ĕ fZ (Ñ fun t=>by positivity) (Ñ Ľ)
   have fG:∫t in ê (ô-L) (ô+L),G t≤4*Ş^2*(Á (-Δ)+1/L):=by
    have g0:Ü (fun t:ℝ=>Á (-Δ)/(1+|t-ô|)^2) (ê (ô-L) (ô+L)) Ķ:=by
     refine jv (la ?_);apply aE Ø;·exact(Ø.add (ų.comp (Ŧ.sub Ø))).pow 2
     ·intro t;positivity
    have gZ:Ü (fun _:ℝ=>1/L^2) (ê (ô-L) (ô+L)) Ķ:=Ø.continuousOn.integrableOn_Icc;rw[show∫t in ê (ô-L) (ô+L),G t=2*Ş^2*((∫t in ê (ô-L) (ô+L),Á (-Δ)*(1/(1+|t-ô|)^2))+∫t in ê (ô-L) (ô+L),(1/L^2:ℝ))by
     rw[←ű (by
      have:(fun t:ℝ=>Á (-Δ)*(1/(1+|t-ô|)^2))=fun t=>Á (-Δ)/(1+|t-ô|)^2:=by funext t;ring
      rw[this];exact g0) gZ,←Ò];refine ł Ō fun t _=>?_;simp only[i0];ring];rw[Ò,ja,aw];have jB:(Ķ.real (ê (ô-L) (ô+L)))=2*L:=by rw[Real.volume_real_Icc_of_le (by linarith)];ring
    rw[jB];have mf:2*L*(1/L^2)=2*(1/L):=by field_simp
    rw[mf];have ϟ:=ť ô L km.le;have ly:Á (-Δ)*∫t in ê (ô-L) (ô+L),1/(1+|t-ô|)^2≤Á (-Δ)*2:=by gcongr
    nlinarith[ò Ş]
   have bB:Á (-Δ)≤Á (-M)*M:=by
    calc Á (-Δ)≤Á (-M):=æ.2 (by linarith)
    _≤Á (-M)*M:=by have:0<Á (-M):=Î _;nlinarith
   have kW:1/L≤1/À X^(1/50:ℝ):=by refine ß (by positivity) ?_;exact Ī jZ (by norm_num)
   have fX:∫t in aH,Ÿ t≤4*Ş^2*(T/(X/Å)+1)*(Á (-M)*M+1/À X^(1/50:ℝ)):=by
    calc∫t in aH,Ÿ t≤4*Ş^2*(Á (-Δ)+1/L):=dl.trans fG
    _≤4*Ş^2*(Á (-M)*M+1/À X^(1/50:ℝ)):=by gcongr
    _≤4*Ş^2*(T/(X/Å)+1)*(Á (-M)*M+1/À X^(1/50:ℝ)):=by
     have cV:0≤Á (-M)*M+1/À X^(1/50:ℝ):=by positivity
     calc 4*Ş^2*(Á (-M)*M+1/À X^(1/50:ℝ))=4*Ş^2*1*(Á (-M)*M+1/À X^(1/50:ℝ)):=by ring
     _≤4*Ş^2*(T/(X/Å)+1)*(Á (-M)*M+1/À X^(1/50:ℝ)):=by gcongr
   have je:4*Ş^2*(T/(X/Å)+1)*(Á (-M)*M+1/À X^(1/50:ℝ))+ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)+1/À X^(1/50:ℝ))≤C*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)+Á (-M)*M+1/À X^(1/50:ℝ)):=by
    rw[a6];have dW:0≤T/(X/Å)+1:=by positivity
    nlinarith[ù dW da,ù dW c',ù dW c_,ò Ş]
   linarith
set_option maxHeartbeats 800000 in lemma main_R09(hS1:H1)(hS2:H2)(hS3:H3):(∃C a' a_:ℝ,0<C∧∀X È Å T:ℝ,a_≤X→a'≤È→À Å^(480:ℕ)≤È→È≤Å→Å≤Á (é (À X))→À X^(1/15:ℝ)≤T→T≤X/2→let S:cg ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→(if j=1 then Å else Á ((j:ℝ)^(4*j+2)*À Å^j))≤Á (é (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then È else Á ((j:ℝ)^(4*j)*À Å^(j-1)*À È))≤p∧(p:ℝ)≤(if j=1 then Å else Á ((j:ℝ)^(4*j+2)*À Å^j))};∫t in(À X^(1/15:ℝ))..T,‖∑n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=>(1:ℂ)) n*(n:ℂ)^(-(1+Æ*t))‖^2≤C*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)+1/À X^(1/50:ℝ))):=by
 have a0:=hS2.1;have a1:=sol_L10;have a2:=hS2.2.2;revert a0 a1 a2;rintro⟨Ϭ,ak,aj,f2,kr⟩⟨ż,Ξ,Μ,f1,kq⟩⟨Ş,Ν,Λ,f0,hz⟩;set C:ℝ:=Ϭ+ż+Ş with a6;refine⟨C,max (max ak Ξ) (max Ν 3),max (max aj Μ) (max Λ (Á 16)),by positivity,fun X È Å T hX ĩ Ŷ ag ex es ľ=>?_⟩;intro S;have gO:aj≤X:=Ê (Ê (à _ _) (à _ _)) hX;have eo:Μ≤X:=Ê (Ê (Ú _ _) (à _ _)) hX;have en:Λ≤X:=Ê (Ê (à _ _) (Ú _ _)) hX;have af:Á 16≤X:=Ê (Ú _ _) (Ê (Ú _ _) hX);have aM:0<X:=Ó (Î 16) af;have gS:ak≤È:=Ê (Ê (à _ _) (à _ _)) ĩ;have eA:Ξ≤È:=Ê (Ê (Ú _ _) (à _ _)) ĩ;have ez:Ν≤È:=Ê (Ê (à _ _) (Ú _ _)) ĩ;have j1:16≤À X:=(Real.le_log_iff_exp_le aM).2 af;have er:1≤À X^(1/15:ℝ):=ō (by linarith) (by positivity);have ν:1≤T:=Ê er es;let f:ℕ→ℂ:=fun _=>(1:ℂ);have eY:f 1=1:=rfl;have dj:∀m n:ℕ,f (m*n)=f m*f n:=fun _ _=>by simp[f]
 have aV:∀n:ℕ,‖f n‖≤1:=fun _=>by simp[f]
 let Ġ:cg ℝ:=ê (À X^(1/15:ℝ)) T;have č:Ă Ġ:=Ō;have ņ:Ġ⊆ê (-T) T:=fun t ht=>⟨by linarith[ht.1],ht.2⟩;let Pj:ℕ→ℝ:=fun j=>if j=1 then È else Á ((j:ℝ)^(4*j)*À Å^(j-1)*À È);let Qj:ℕ→ℝ:=fun j=>if j=1 then Å else Á ((j:ℝ)^(4*j+2)*À Å^j);let ġ:ė ℕ:=(Ä 1 ⌊é (À X)⌋₊).filter (fun j=>Qj j≤Á (é (À X)));let ã:ℕ→ℝ→Prop:=fun j t=>let Hj:ℝ:=(j:ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ);let ź:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));∀v∈Ä ⌊Hj*À (Pj j)⌋₊ ⌊Hj*À (Qj j)⌋₊,‖∑p∈((Ä ⌈max (Pj j) (Á ((v:ℝ)/Hj))⌉₊ ⌊min (Qj j) (Á (((v+1:ℕ):ℝ)/Hj))⌋₊).filter ë),f p*(p:ℂ)^(-(1+Æ*t))‖≤Á (-ź*(v:ℝ)/Hj);let â:ℕ→cg ℝ:=fun j=>{t∈Ġ|ã j t∧∀i∈ġ,i<j→¬ã i t};let ϒ:cg ℝ:={t∈Ġ|∀j∈ġ,¬ã j t};have ą:∀j:ℕ,Ă {t:ℝ|ã j t}:=by
  intro j;let Hj:ℝ:=(j:ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ);let ź:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));have Ω:{t:ℝ|ã j t}=⋂v∈Ä ⌊Hj*À (Pj j)⌋₊ ⌊Hj*À (Qj j)⌋₊,{t:ℝ|‖∑p∈((Ä ⌈max (Pj j) (Á ((v:ℝ)/Hj))⌉₊ ⌊min (Qj j) (Á (((v+1:ℕ):ℝ)/Hj))⌋₊).filter ë),f p*(p:ℂ)^(-(1+Æ*t))‖≤Á (-ź*(v:ℝ)/Hj)}:=by ext t;simp[ã,Hj,ź]
  rw[Ω];exact å _ fun v _=>Ϣ (ř f _ _).measurable ŗ
 have ś:∀j:ℕ,Ă (â j):=by
  intro j;have Ω:â j=Ġ∩{t|ã j t}∩⋂i∈ġ.filter (·<j),({t|ã i t})ᶜ:=by ext t;simp[â];tauto
  rw[Ω];exact(č.inter (ą j)).inter (å _ fun i _=>(ą i).compl)
 have bE:Ă ϒ:=by
  have Ω:ϒ=Ġ∩⋂j∈ġ,({t|ã j t})ᶜ:=by ext t;simp[ϒ]
  rw[Ω];exact č.inter (å _ fun j _=>(ą j).compl)
 set Ÿ:ℝ→ℝ:=fun t=>‖∑n∈Ä ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Æ*t))‖^2 with i1;have ah:∀m∈Ä ⌈X⌉₊ ⌊2*X⌋₊,0< m:=fun m hm=>Ó (ÿ.2 aM) (Ã.1 hm).1;have a5:Ü Ÿ Ġ Ķ:=(Ū _ _ ah).continuousOn.integrableOn_Icc.mono_set ņ;have bD:(ġ:cg ℕ).PairwiseDisjoint â:=by
  intro i hi j hj ho;rw[dD,ŭ];intro t hV e_;rcases cI ho with dx|dy;·exact e_.2.2 i hi dx hV.2.1
  ·exact hV.2.2 j hj dy e_.2.1
 have bC:fR (⋃j∈ġ,â j) ϒ:=by rw[ŭ];intro t hW jE;simp only[Ŭ]at hW;rcases hW with⟨j,hj,e_⟩;exact jE.2 j hj e_.2.1
 have ϩ:Ġ=(⋃j∈ġ,â j)∪ϒ:=by
  ext t;simp only[cc,Ŭ];constructor
  ·intro ht;by_cases ee:∃j∈ġ,ã j t
   ·left;classical
     set a7:=ġ.filter (fun j=>ã j t);have Ϲ:a7.Nonempty:=by rcases ee with⟨j,hj,bU⟩;exact⟨j,Â.2 ⟨hj,bU⟩⟩
     set j0:=a7.min' Ϲ;have aa:j0∈a7:=eU a7 Ϲ;refine⟨j0,(Â.1 aa).1,ht,(Â.1 aa).2,?_⟩;intro i hi dx bU;exact not_le.2 dx (e3 a7 i (Â.2 ⟨hi,bU⟩))
   ·right;push_neg at ee;exact⟨ht,ee⟩
  ·rintro(⟨j,_,ht,_⟩|⟨ht,_⟩)<;>exact ht
 have fr:∫t in(À X^(1/15:ℝ))..T,Ÿ t=∫t in Ġ,Ÿ t:=by rw[ä es,←á]
 change∫t in(À X^(1/15:ℝ))..T,Ÿ t≤_;rw[fr];have μ:∫t in Ġ,Ÿ t=(∑j∈ġ,∫t in â j,Ÿ t)+∫t in ϒ,Ÿ t:=by
  have cz:Ü Ÿ ϒ Ķ:=a5.mono_set (fun t ht=>ht.1);have cB:Ü Ÿ (⋃j∈ġ,â j) Ķ:=a5.mono_set (fun t ht=>by simp only[Ŭ]at ht;rcases ht with⟨_,_,hY,_⟩;exact hY);conv_lhs=>rw[ϩ]
  rw[œ bC bE cB cz];congr 1;exact δ ġ (fun j _=>ś j) bD (fun j _=>a5.mono_set (fun t ht=>ht.1))
 rw[μ];set J2:=ġ.filter (fun j=>2≤j)with Ϫ;have iX:∑j∈ġ,∫t in â j,Ÿ t≤(∫t in â 1,Ÿ t)+∑j∈J2,∫t in â j,Ÿ t:=by
  by_cases h1:1∈ġ
  ·have aR:ġ=insert 1 J2:=by
    ext j;simp only[Ϫ,ħ,Â];constructor;·intro hj;have jl:1≤j:=(Ã.1 (Â.1 hj).1).1;by_cases gB:j=1;exact Or.inl gB;exact Or.inr ⟨hj,by omega⟩
    ·rintro(rfl|⟨hj,_⟩);exact h1;exact hj
   rw[aR,ŀ (by simp[Ϫ])]
  ·have aR:ġ=J2:=by
    ext j;simp only[Ϫ,Â];constructor;·intro hj;have jl:1≤j:=(Ã.1 (Â.1 hj).1).1;have dZ:j≠1:=fun h=>h1 (h▸hj);exact⟨hj,by omega⟩
    ·exact fun h=>h.1
   rw[aR];have cV:0≤∫t in â 1,Ÿ t:=ϕ (ś 1) fun t _=>ò _;linarith
 have cC:â 1={t∈Ġ|∀v∈Ä ⌊(È^(1/12:ℝ)/À Å^(1/3:ℝ))*À È⌋₊ ⌊(È^(1/12:ℝ)/À Å^(1/3:ℝ))*À Å⌋₊,‖∑p∈((Ä ⌈max È (Á ((v:ℝ)/(È^(1/12:ℝ)/À Å^(1/3:ℝ))))⌉₊ ⌊min Å (Á (((v+1:ℕ):ℝ)/(È^(1/12:ℝ)/À Å^(1/3:ℝ))))⌋₊).filter ë),f p*(p:ℂ)^(-(1+Æ*t))‖≤Á (-(1/8:ℝ)*(v:ℝ)/(È^(1/12:ℝ)/À Å^(1/3:ℝ)))}:=by
  ext t;simp only[â,ã,Pj,Qj,Ŵ,cK];have jt:((1:ℕ):ℝ)^2*È^(1/12:ℝ)/À Å^(1/3:ℝ)=È^(1/12:ℝ)/À Å^(1/3:ℝ):=by norm_num
  have dJ:-(1/4-(1/12:ℝ)*(1+1/(2*((1:ℕ):ℝ))))=-(1/8:ℝ):=by norm_num
  simp only[jt,dJ];constructor;·rintro⟨ht,bU,_⟩;exact⟨ht,bU⟩
  ·rintro⟨ht,bU⟩;refine⟨ht,bU,fun i hi dx=>?_⟩;have eb:1≤ i:=(Ã.1 (Â.1 hi).1).1;omega
 have l0:∫t in â 1,Ÿ t≤Ϭ*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)):=by rw[cC];exact kr X È Å T gO gS Ŷ ag ex ν ľ f eY dj aV Ġ č ņ
 have gR:3≤È:=Ê (Ú _ _) (Ê (Ú _ _) ĩ);have as:0<È:=by linarith
 have jp:3≤Å:=Ê gR ag;have eZ:0<Å:=by linarith
 have Ϟ:0≤À Å:=Ĩ (by linarith);have lZ:∑j∈J2,∫t in â j,Ÿ t≤ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)):=by
  have ψ:∀j∈J2,∫t in â j,Ÿ t≤ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=by intro j hj;have Τ:=Â.1 hj;exact kq X È Å T eo eA Ŷ ag ex ν ľ f eY dj aV Ġ č ņ j Τ.1 Τ.2
  calc∑j∈J2,∫t in â j,Ÿ t≤∑j∈J2,ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*(1/(j:ℝ)^2):=Ë ψ
  _=ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*∑j∈J2,(1:ℝ)/(j:ℝ)^2:=(Ù _ _ _).symm
  _≤ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))*1:=by exact É (ĺ J2 fun j hj=>(Â.1 hj).2) (by positivity)
  _=ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)):=cf _
 have mA:∫t in ϒ,Ÿ t≤Ş*(T/(X/Å)+1)*(1/À X^(1/50:ℝ)):=hz X È Å T en ez Ŷ ag ex es ľ;have jk:0<À X:=by linarith
 have b1:0≤T/(X/Å)+1:=by positivity
 have cp:0≤À Å^(1/3:ℝ)/È^(1/12:ℝ):=by positivity
 have co:0≤1/À X^(1/50:ℝ):=by positivity
 have j_:Ϭ*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))+ż*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ))+Ş*(T/(X/Å)+1)*(1/À X^(1/50:ℝ))≤C*(T/(X/Å)+1)*(À Å^(1/3:ℝ)/È^(1/12:ℝ)+1/À X^(1/50:ℝ)):=by rw[a6];nlinarith[ù b1 cp,ù b1 co]
 linarith
end
end

theorem main : H1 → H2 → H3 → OMA.R_Erdos67_erdos_67_variants_complex_R3.H4 := by
  intro hS1 hS2 hS3
  unfold OMA.R_Erdos67_erdos_67_variants_complex_R3.H4
  refine And.intro hS2.2.1 ?_
  refine And.intro hS1.2.1 ?_
  intro n_R10
  exact ((hS1.2.2 (main_R05 hS1 hS2 hS3 n_R10)) (main_R09 hS1 hS2 hS3))

end OMA.R_Erdos67_erdos_67_variants_complex_R3_H4_R1
