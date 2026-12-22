import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H2_R1
import Mathlib
open ArithmeticFunction renaming moebius → 𝒜,vonMangoldt → 𝒞,zeta → 𝒪,vonMangoldt_nonneg → 𝒸,abs_moebius_le_one → 𝒹,LSeriesSummable_mul → 𝓍,mul_apply → 𝓒,moebius_apply_prime → 𝓫,log → 𝓮,moebius_eq_zero_of_not_squarefree → 𝓯,LSeries_mul' → 𝓵,isMultiplicative_moebius → 𝓽,pmul_apply → 𝓿,one_apply → 𝔃,map_zero → 𝔉,vonMangoldt_sum → 𝔗,moebius_sq_eq_one_of_squarefree → 𝔬,sum_Ioc_mul_zeta_eq_sum → 𝔸,moebius_apply_prime_pow → 𝔹,vonMangoldt_le_log → 𝕆,zeta_apply_ne → 𝕐,intCoe_apply → 𝕓,neg_apply → 𝕗,zeta_apply → Ĭ,vonMangoldt_ne_zero_iff → ĭ,vonMangoldt_mul_zeta → Į,vonMangoldt_apply_prime → į,prodPrimeFactors_apply → İ,pmul_comm → ı,natCoe_apply → Ĳ,mul_zeta_apply → ĳ,log_apply → Ĵ,coe_zeta_mul_moebius → ĵ,coe_zeta_mul_apply → Ķ,coe_mul_zeta_apply → ķ,coe_moebius_mul_coe_zeta → ĸ,add_apply → Ĺ
open Complex renaming norm_real → 𝒱,re_le_norm → 𝓇,ofReal_re → 𝓎,norm_cpow_eq_rpow_re_of_pos → 𝓖,abs_im_le_norm → 𝓜,re → 𝓥,ofReal_im → 𝓩,ofReal_natCast → 𝓪,mul_im → 𝓸,sub_re → 𝔊,mul_re → 𝔋,ofReal_sub → 𝔍,ofReal_one → 𝔎,add_im → 𝔙,I_re → 𝔜,I_im → 𝔝,continuous_ofReal → 𝔡,add_re → 𝔩,real_smul → 𝔪,ofReal_ne_zero → 𝔫,norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le → 𝔱,neg_re → 𝕀,norm_deriv_le_of_forall_mem_sphere_norm_le → 𝕁,continuous_re → 𝕕,ofReal_div → 𝕧,norm_le_abs_re_add_abs_im → 𝕩,cpow_one → 𝕲,cpow_add → 𝕳,one_im → 𝖀,normSq_eq_norm_sq → 𝖇,ext → 𝖕,ofReal_ofNat → 𝖙,norm_natCast → 𝖚,cpow_neg_one → 𝖛,ofReal_sum → ċ,ofReal_mul → Č,norm_conj → ē,I → ĕ,mul_conj → Ě,one_re → Ĥ
open Filter renaming eventually_gt_atTop → 𝓌,Tendsto → 𝓡,atTop → 𝔁,eventually_ge_atTop → 𝔛,eventually_atTop → 𝔧,eventually_ne_atTop → 𝖆,tendsto_id → ę
open Filter.Tendsto renaming div_atTop → 𝕰
open Finset renaming Icc → 𝒠,mem_Icc → 𝒡,sum_congr → 𝒣,mem_filter → 𝒤,sum_le_sum → 𝒥,range → 𝒦,Ioc → 𝒬,sum_le_sum_of_subset_of_nonneg → 𝒭,mul_sum → 𝒯,mem_range → 𝒰,sum_nonneg → 𝒻,sum_filter → 𝒼,mem_sigma → 𝒽,sum_sub_distrib → 𝓀,univ → 𝓄,sum_mul → 𝓅,mem_Ico → 𝓈,sum_add_distrib → 𝓉,abs_sum_le_sum_abs → 𝓗,Ico → 𝓘,mem_Ioc → 𝓛,sum_insert → 𝓠,sum_comm → 𝓣,sum_filter_add_sum_filter_not → 𝓳,sum_range_succ' → 𝓴,sum_image → 𝓶,sum_eq_zero → 𝓻,disjoint_left → 𝔂,Iic → 𝔏,sum_range_succ → 𝔖,prod_le_prod_of_subset_of_le_one → 𝔘,single_le_sum → 𝔚,mem_union → 𝔞,insert_Icc_add_one_left_eq_Icc → 𝔢,sum_Ico_eq_sub → 𝔰,mem_image → 𝔲,sum_erase_add → 𝔳,mem_univ → 𝔷,card_le_card → 𝔾,sum_div → 𝕃,sum_Ioc_consecutive → 𝕄,sum_sigma' → 𝕉,prod_union → 𝕊,prod_congr → 𝕌,mem_insert → 𝕍,sum_const → 𝕎,image_subset_iff → 𝕏,sum_bij → 𝕛,mem_Iic → 𝕝,filter_subset → 𝕞,insert_Ico_add_one_left_eq_Ico → 𝕟,le_sup → 𝕤,prod_insert → 𝕨,sum_subset → 𝕮,sum_ite_eq → 𝕯,sum_union → 𝕵,sum_sigma → 𝕶,Icc_add_one_left_eq_Ioc → 𝕷,add_sum_Ioc_eq_sum_Icc → 𝕼,prod_div_distrib → 𝖐,mem_of_mem_erase → 𝖑,prod_singleton → 𝖗,card_filter_le → 𝖘,sum_singleton → Ā,mem_singleton → ā,range_eq_Ico → Ċ,sum_product → ď,prod_nonneg → Đ,mem_subtype → đ,mem_product → Ē,card_range → Ę,sum_empty → ğ,mem_erase → Ġ,card_univ → ġ,sup_le → ł
open Fintype renaming card → 𝖍,sum_sigma → Ď
open Function renaming update_of_ne → 𝔐,Injective → 𝕡,comp_apply → 𝖖,comp_def → ĉ
open Int renaming cast_natCast → 𝔥,cast_zero → 𝕭,cast_mul → 𝕺,fract → 𝕾,natCast_ediv → Ŀ,fract_nonneg → ŀ,fract_lt_one → Ł
open NNReal renaming coe_le_coe → 𝓱,coe_nonneg → 𝕈
open Nat renaming cast_nonneg → 𝒩,pos_of_ne_zero → 𝒲,mem_divisorsAntidiagonal → 𝒴,mem_divisors → 𝒶,lt_floor_add_one → 𝒷,le_div_iff_mul_le → 𝒾,floor_le → 𝓃,Coprime → 𝓆,totient_pos → 𝓔,Prime → 𝓙,floor_natCast → 𝓢,le_floor_iff → 𝓨,div_mul_cancel → 𝓰,prime_two → 𝓹,le_of_dvd → 𝓺,prod_primeFactors_of_squarefree → 𝓼,pos_of_dvd_of_pos → 𝔀,div_le_self → 𝔄,zero_le → 𝔆,totient → 𝔇,cast_mul → 𝔈,prime_of_mem_primeFactors → 𝔑,pow_dvd_iff_dvd_floorRoot → 𝔒,Primes → 𝔓,cast_one → 𝔔,one_le_iff_ne_zero → 𝔕,mem_primeFactors → 𝔣,cast_pos → 𝔤,pow_log_le_self → 𝔦,squarefree_iff_prime_squarefree → 𝔨,sqrt → 𝔭,mul_le_mul → 𝔮,floor_mono → 𝔯,cast_zero → 𝔶,add_le_add_right → 𝔺,coprime_of_squarefree_mul → 𝔿,card_Icc → 𝕅,lt_pow_succ_log_self → 𝕑,card_eq_fintype_card → 𝕒,cast_ne_zero → 𝕔,lcm_mul_right_right_eq_mul_of_lcm_eq_mul → 𝕖,succ_pos → 𝕚,le_succ → 𝕢,not_odd_iff_even → 𝕥,not_even_iff_odd → 𝕦,div_le_div_left → 𝕪,floor_pos → 𝕫,floorRoot → 𝕬,log_mono_right → 𝕱,cast_sub → 𝕸,cast_pow → 𝕹,add_sub_of_le → 𝕻,totient_mul_of_prime_of_dvd → 𝕽,primeFactors → 𝕿,odd_mul → 𝖂,le_ceil → 𝖃,dvd_one → 𝖄,totient_one → 𝖈,totient_mul → 𝖉,lcm_dvd_mul → 𝖊,lcm_dvd_iff → 𝖋,range_succ_eq_Icc_zero → 𝖎,primeFactors_prime_pow → 𝖏,cast_prod → 𝖔,ModEq → 𝖝,strong_induction_on → 𝖟,ne_of_gt → Ă,le_floor → ă,floor_lt → Ą,totient_dvd_of_dvd → Ĉ,le_log_iff_pow_le → č,div_pos → Ĕ,primeFactors_mul → ė,pow_le_pow_left → ě,mul_div_cancel' → Ĝ,floor_of_nonpos → ĝ,ceil_lt_add_one → Ğ,add_sub_cancel → ģ,totient_prime → ĥ,lt_succ_of_le → Ħ,le_of_lt_succ → ħ,le_floor_iff' → Ĩ,gcd_dvd_right → ĩ,dvd_prime_pow → Ī,dvd_lcm_right → ī,succ_ne_zero → Ļ,le_induction → ļ,gcd_dvd_left → Ľ,div_eq_of_lt → ľ,log_le_self → Ņ
open Rat renaming cast_natCast → 𝔴,cast_sum → 𝕘,cast_inv → 𝕙
open Real renaming log → 𝒝,sqrt → 𝒢,norm_eq_abs → 𝒧,rpow_le_rpow_of_exponent_le → 𝒨,rpow_add → 𝒳,rpow_nonneg → 𝒵,rpow_pos_of_pos → 𝒺,rpow_neg → 𝒿,sqrt_nonneg → 𝓁,log_nonneg → 𝓂,sq_sqrt → 𝓊,log_le_log → 𝓋,one_le_rpow → 𝓏,tendsto_log_atTop → 𝓐,rpow_one → 𝓑,sqrt_eq_rpow → 𝓚,log_pos → 𝓦,mul_rpow → 𝓬,rpow_le_rpow → 𝓭,sqrt_le_sqrt → 𝓲,rpow_le_rpow_of_nonpos → 𝓷,rpow_mul_natCast → 𝓾,rpow_natCast → 𝔅,summable_one_div_nat_rpow → 𝔌,rpow_def_of_pos → 𝔟,exp → 𝔵,log_pow → 𝕂,log_le_sub_one_of_pos → 𝕇,pi_pos → 𝕠,sqrt_le_left → 𝕴,summable_one_div_nat_pow → 𝖁,exp_le_exp → 𝖅,rpow_zero → 𝖌,sqrt_mul → 𝖒,rpow_mul → 𝖓,log_div → 𝖞,rpow_natCast_mul → ć,rpow_ofNat → ĺ,sqrt_pos → ņ,rpow_two → Ň,rpow_sub → ň,log_zero → ŉ
open Set renaming uIcc_of_le → 𝕣,InjOn → 𝖜
open ZMod renaming stdAddChar → 𝓓,isUnit_iff_coprime → 𝓧,stdAddChar_apply → ą,natCast_zmod_val → Ć,stdAddChar_coe → Ė,inv_coe_unit → Ģ,dft → ń


-- Source: 8e42bee04a3fd9de20440d793ce7905a5abea3d7, proofs/Erdos287.erdos_287.variants.prime_conjecture.R1.H2.R1.H2.R1.H2.lean.
-- uses note #1455899
-- uses note #1463437

/-!
# The short-divisor sum for Erdős problem 287

The exact limit is the twin-prime constant. The proof gives the registered
three-fifths lower bound and two-thirds upper bound.

The endpoint estimate is adapted from commit
81f748601260a6b9b71ad1f7aabe89ae5bc82b8d. The arithmetic outline and
finite reindexings are from 8504bcf296672077a636827da9f15115526f36f3.
The qualitative Möbius prime number theorem section adapts the Apache-2.0
PrimeNumberTheoremAnd/Consequences.lean at
471f10c8164d59ed782680c5cd5d884e632e43c9.
-/

-- OAI.NumberTheory.PrimeGaps, commit 3344da59991ed94f9ba711217b29c1d760badfa6.


/- Bombieri–Vinogradov, step H1 of reduction Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R1.
Proof adapted from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6,
OAI.NumberTheory.PrimeGaps (Apache-2.0; theorem OAI.LargePrimeGaps.bombieriVinogradov via
Siegel–Walfisz). Declarations outside the kernel closure of that theorem were removed. -/

-- OrthantIntegrals
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def divisorMultiplicity (k n : ℕ) : ℕ := (𝒪 ^ k) n
theorem divisorMultiplicity_succ (k n : ℕ) :
    divisorMultiplicity (k+1) n = ∑ d ∈ n.divisors, divisorMultiplicity k d := by
  simp only [divisorMultiplicity, pow_succ, ĳ]
theorem reciprocal_divisor_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (Q : ℕ) :
    (∑ q ∈ 𝒠 1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ)) ≤
      (∑ d ∈ 𝒠 1 Q, f d / (d : ℝ)) * (harmonic Q : ℝ) := by
  classical
  let s := (𝒠 1 Q).sigma fun q => q.divisors
  let t := (𝒠 1 Q) ×ˢ (𝒠 1 Q)
  let e : (a : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1/x.2)
  have he_mem : ∀ x ∈ s, e x ∈ t := by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq, hd⟩ := 𝒽.mp hx
    obtain ⟨hq1,hqQ⟩ := 𝒡.mp hq
    obtain ⟨hdq,hq0⟩ := 𝒶.mp hd
    have hd0 : 0 < d := 𝔀 hdq hq1
    have hdle : d ≤ q := 𝓺 hq1 hdq
    have hdivpos : 0 < q/d := Ĕ hdle hd0
    exact Ē.mpr ⟨𝒡.mpr ⟨hd0, hdle.trans hqQ⟩,
      𝒡.mpr ⟨hdivpos, (𝔄 q d).trans hqQ⟩⟩
  have he_inj : 𝖜 e s := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩ := 𝒽.mp hx
    obtain ⟨hq',hd'⟩ := 𝒽.mp hy
    have hed : d = d' := congrArg Prod.fst he
    have heq : q/d = q'/d' := congrArg Prod.snd he
    have hdq : d ∣ q := (𝒶.mp hd).1
    have hdq' : d' ∣ q' := (𝒶.mp hd').1
    have hqq : q = q' := by
      rw [← 𝓰 hdq, ← 𝓰 hdq', heq, hed]
    subst d'
    subst q'
    rfl
  have hsum : (∑ q ∈ 𝒠 1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ)) =
      ∑ x ∈ s, f (e x).1 / (e x).1 / (e x).2 := by
    dsimp only [s]
    rw [𝕶]
    apply 𝒣 rfl
    intro q hq
    rw [𝕃]
    apply 𝒣 rfl
    intro d hd
    have hdq := (𝒶.mp hd).1
    dsimp only [e]
    rw [div_div, ← 𝔈, Ĝ hdq]
  rw [hsum]
  calc
    _ = ∑ x ∈ s.image e, f x.1 / (x.1 : ℝ) / (x.2 : ℝ) := by
      rw [𝓶 he_inj]
    _ ≤ ∑ x ∈ t, f x.1 / (x.1 : ℝ) / (x.2 : ℝ) := 𝒭 (𝕏.mpr he_mem)
        (fun x _ _ => div_nonneg (div_nonneg (hf _) (𝒩 _)) (𝒩 _))
    _ = _ := by
      simp only [t, ď, div_eq_mul_inv, 𝓅, 𝒯,
        harmonic_eq_sum_Icc, 𝕘, 𝕙, 𝔴]
      rw [𝓣]
theorem sum_divisorMultiplicity_reciprocal_le (k Q : ℕ) :
    (∑ q ∈ 𝒠 1 Q, (divisorMultiplicity k q : ℝ) / (q : ℝ)) ≤
      (harmonic Q : ℝ) ^ k := by
  induction k with
  | zero =>
    by_cases hQ : Q = 0
    · subst Q; simp
    · have hQ1 : 1 ≤ Q := 𝔕.mpr hQ
      simp [divisorMultiplicity, 𝔃, ite_div, hQ1]
  | succ k ih =>
    have h := reciprocal_divisor_sum_le (fun n => (divisorMultiplicity k n : ℝ))
      (fun n => 𝒩 _) Q
    simp only [divisorMultiplicity_succ, Nat.cast_sum] at ⊢
    apply h.trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ih (by
      simp only [harmonic_eq_sum_Icc, 𝕘, 𝕙, 𝔴]
      exact 𝒻 fun _ _ => inv_nonneg.mpr (𝒩 _))
noncomputable def residueSlice (f : ℕ → ℝ) (L U q c : ℕ) : ℝ :=
  ∑ n ∈ (𝒬 L U).filter (fun n => n % q = c), f n
noncomputable def residuePrefix (f : ℕ → ℝ) (Y q c : ℕ) : ℝ :=
  residueSlice f 0 Y q c
end LargePrimeGaps
end OAI
-- MangoldtBounds
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def endpointError (x : ℝ) (q : ℕ) : NNReal :=
  (𝒦 q).sup fun c => if 𝓆 c q then
    NNReal.mk (|residuePrefix 𝒞 ⌊x⌋₊ q c - x/q.totient|)
      (abs_nonneg _) else 0
theorem endpointClassError_le (X : ℕ) {q c : ℕ} (hc : c < q) (hcop : 𝓆 c q) :
    |residuePrefix 𝒞 X q c - (X:ℝ)/q.totient| ≤
      (endpointError X q : ℝ) := by
  have h := 𝕤 (f := fun c => if 𝓆 c q then
    NNReal.mk (|residuePrefix 𝒞 ⌊(X:ℝ)⌋₊ q c -
      (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (𝒰.mpr hc)
  have hr := 𝓱.mpr h
  simpa only [if_pos hcop, NNReal.coe_mk, 𝓢, endpointError] using hr
def BombieriVinogradov : Prop :=
  ∀ A : ℝ, 0 < A → ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x →
      (∑ q ∈ 𝒠 1 ⌊x^(1/2:ℝ) * (𝒝 x)^(-b)⌋₊,
        (endpointError x q : ℝ)) ≤ M*x*(𝒝 x)^(-A)
theorem harmonic_le_twice_log {Q X : ℕ} (hQX : Q ≤ X) (hL : 1 ≤ 𝒝 (X:ℝ)) :
    (harmonic Q : ℝ) ≤ 2 * 𝒝 (X:ℝ) := by
  have hmono : (harmonic Q : ℝ) ≤ (harmonic X : ℝ) := by
    simp only [harmonic, 𝕘, 𝕙, 𝔴]
    exact 𝒭 (Finset.range_mono hQX) (by intros; positivity)
  have hh := harmonic_le_one_add_log X
  linarith
end LargePrimeGaps
end OAI
-- CharacterErrors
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
noncomputable def primeCharacterPrefix (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈𝒬 0 ⌊x⌋₊, χ (n:ZMod q)*(𝒞 n:ℂ)
noncomputable def primeCharacterError (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  primeCharacterPrefix x χ-if χ=1 then (x:ℂ) else 0
theorem character_prefix_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : 𝓆 c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterPrefix x χ=
      (q.totient:ℂ)*(residuePrefix 𝒞 ⌊x⌋₊ q c:ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (𝓧 c q).mpr hcop
  have he (n : ℕ) : (c:ZMod q)=(n:ZMod q) ↔ n%q=c := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
    exact eq_comm
  unfold primeCharacterPrefix
  simp_rw [𝒯,←mul_assoc]
  rw [𝓣]
  simp_rw [←𝓅,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
  simp only [residuePrefix,residueSlice,ċ,𝒼,𝒯]
  apply 𝒣 rfl
  intro n _
  split_ifs <;> simp
theorem character_error_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : 𝓆 c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ=
      (q.totient:ℂ)*((residuePrefix 𝒞 ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (𝓧 c q).mpr hcop
  have huinv : IsUnit (c:ZMod q)⁻¹ := by
    obtain ⟨u,hu⟩ := hu
    rw [←hu,Ģ]
    exact (u⁻¹).isUnit
  have ht : (q.totient:ℂ)≠0 := by exact_mod_cast ne_of_gt (𝓔.mpr hq)
  simp only [primeCharacterError,mul_sub,𝓀]
  rw [character_prefix_orthogonality x hq hc hcop]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',𝔷,↓reduceIte,MulChar.one_apply huinv,one_mul]
  push_cast
  field_simp
theorem endpointClassError_le_character_sum (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : 𝓆 c q) :
    |residuePrefix 𝒞 ⌊x⌋₊ q c-x/q.totient|≤
      (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ) := by
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast 𝓔.mpr hq
  apply (le_div_iff₀ hphi).mpr
  have hh := character_error_orthogonality x hq hc hcop
  calc
    _ = ‖(q.totient:ℂ)*((residuePrefix 𝒞 ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖ := by
      rw [norm_mul,𝖚,𝒱,𝒧,mul_comm]
    _ = ‖∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := congrArg norm hh.symm
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply 𝒥
      intro χ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
noncomputable def characterMeanError (x : ℝ) (q : ℕ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ)
theorem characterMeanError_nonneg (x : ℝ) (q : ℕ) : 0≤characterMeanError x q := by
  unfold characterMeanError
  positivity
theorem endpointError_le_characterMeanError (x : ℝ) {q : ℕ} (hq : 0<q) :
    (endpointError x q:ℝ)≤characterMeanError x q := by
  change (endpointError x q:ℝ)≤(⟨characterMeanError x q,characterMeanError_nonneg x q⟩:NNReal)
  apply 𝓱.mpr
  apply ł
  intro c hc
  split_ifs with hcop
  · exact 𝓱.mp (endpointClassError_le_character_sum x hq (𝒰.mp hc) hcop)
  · exact bot_le
theorem vonMangoldt_noncoprime_sum_le (X : ℕ) {q : ℕ} (hq : 0<q) :
    (∑ n∈(𝒬 0 X).filter (fun n => ¬𝓆 n q), 𝒞 n)≤(Nat.log 2 X:ℝ)*𝒝 q := by
  classical
  let S := (𝒬 0 X).filter (fun n => ¬𝓆 n q ∧ 𝒞 n≠0)
  have he : (∑ n∈(𝒬 0 X).filter (fun n => ¬𝓆 n q), 𝒞 n)=∑ n∈S,𝒞 n := by
    simp only [S,𝒼]
    apply 𝒣 rfl
    intro n _
    by_cases hcop : 𝓆 n q <;> by_cases hn : 𝒞 n=0 <;> simp [hcop,hn]
  rw [he]
  have hsub : S⊆(q^(Nat.log 2 X)).divisors := by
    intro n hn
    obtain ⟨hnI,hnq,hnv⟩ := 𝒤.mp hn
    obtain ⟨p,k,hp,_hk,hpkn⟩ := ĭ.mp hnv
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hdp : p∣q := by
      by_contra hd
      have hc := (hp'.coprime_iff_not_dvd).mpr hd
      exact hnq (hpkn ▸ hc.pow_left k)
    have hkX : k≤Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by norm_num : 1<2)
      calc
        2^k≤p^k := ě hp'.two_le k
        _ = n := hpkn
        _ ≤ X := (𝓛.mp hnI).2
    apply 𝒶.mpr
    refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
    rw [←hpkn]
    exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
  calc
    _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,𝒞 n := 𝒭 hsub (fun _ _ _ => 𝒸)
    _ = 𝒝 ((q^(Nat.log 2 X):ℕ):ℝ) := 𝔗
    _ = _ := by rw [𝕹,𝕂]
theorem primitiveCharacter_eq_one_iff {q : ℕ} (hq : 0<q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter=1 ↔ χ=1 := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  constructor
  · intro h
    rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one
theorem primeCharacterPrefix_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒝 q := by
  have hsame (n : ℕ) (hn : 𝓆 n q) :
      χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q) := by
    simpa only [𝔥] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
  have hzero (n : ℕ) (hn : ¬𝓆 n q) : χ (n:ZMod q)=0 :=
    χ.map_nonunit (fun h => hn ((𝓧 n q).mp h))
  calc
    _ = ‖∑ n∈𝒬 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (𝒞 n:ℂ)‖ := by
      congr 1
      simp only [primeCharacterPrefix,sub_mul,𝓀]
    _ ≤ ∑ n∈𝒬 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (𝒞 n:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n∈(𝒬 0 ⌊x⌋₊).filter (fun n => ¬𝓆 n q),𝒞 n := by
      rw [𝒼]
      apply 𝒥
      intro n _
      by_cases hn : 𝓆 n q
      · simp [hn,hsame n hn]
      · simp only [if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,𝒱,𝒧,
          abs_of_nonneg 𝒸]
        exact mul_le_of_le_one_left 𝒸
          (χ.primitiveCharacter.norm_le_one _)
    _ ≤ _ := vonMangoldt_noncoprime_sum_le _ hq
theorem primeCharacterError_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒝 q := by
  have he : primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter=
      primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter := by
    simp only [primeCharacterError,primitiveCharacter_eq_one_iff hq χ]
    ring
  rw [he]
  exact primeCharacterPrefix_primitive_difference x hq χ
theorem primeCharacterError_le_primitive (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ‖≤‖primeCharacterError x χ.primitiveCharacter‖+
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒝 q := by
  have hn := norm_add_le (primeCharacterError x χ.primitiveCharacter)
    (primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter)
  rw [add_sub_cancel] at hn
  exact hn.trans (add_le_add_right (primeCharacterError_primitive_difference x hq χ) _)
theorem characterMeanError_le_primitive_average (x : ℝ) {q : ℕ} (hq : 0<q) :
    characterMeanError x q≤
      (∑ χ : DirichletCharacter ℂ q,‖primeCharacterError x χ.primitiveCharacter‖)/(q.totient:ℝ)+
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒝 q := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast 𝓔.mpr hq
  have hcard : 𝖍 (DirichletCharacter ℂ q)=q.totient := by
    simpa only [𝕒] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  unfold characterMeanError
  calc
    _ ≤ (∑ χ : DirichletCharacter ℂ q,(‖primeCharacterError x χ.primitiveCharacter‖+
        (Nat.log 2 ⌊x⌋₊:ℝ)*𝒝 q))/(q.totient:ℝ) :=
      div_le_div_of_nonneg_right (𝒥 (fun χ _ => primeCharacterError_le_primitive x hq χ)) hphi.le
    _ = _ := by
      rw [𝓉,𝕎,ġ,hcard,nsmul_eq_mul,add_div]
      congr 1
      exact mul_div_cancel_left₀ _ hphi.ne'
noncomputable def primitiveErrorMass (x : ℝ) (d : ℕ) : ℝ :=
  ∑ χ∈(𝓄 : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
    ‖primeCharacterError x χ‖
theorem primitiveErrorMass_nonneg (x : ℝ) (d : ℕ) : 0≤primitiveErrorMass x d := by
  unfold primitiveErrorMass
  positivity
theorem induced_primitive_sum_le (x : ℝ) {q : ℕ} (hq : 0<q) :
    (∑ χ : DirichletCharacter ℂ q,‖primeCharacterError x χ.primitiveCharacter‖)≤
      ∑ d∈q.divisors,primitiveErrorMass x d := by
  classical
  let i : DirichletCharacter ℂ q → Sigma (DirichletCharacter ℂ) :=
    fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
  let lift : Sigma (DirichletCharacter ℂ) → DirichletCharacter ℂ q :=
    fun p => if h : p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
  have hleft (χ : DirichletCharacter ℂ q) : lift (i χ)=χ := by
    dsimp [lift,i]
    rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
  have hi : 𝕡 i := by
    intro χ ψ h
    simpa only [hleft] using congrArg lift h
  let S := q.divisors.sigma (fun d =>
    (𝓄 : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive)
  have hsub : 𝓄.image i⊆S := by
    intro p hp
    obtain ⟨χ,_,rfl⟩ := 𝔲.mp hp
    exact 𝒽.mpr ⟨𝒶.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
      𝒤.mpr ⟨𝔷 _,χ.primitiveCharacter_isPrimitive⟩⟩
  calc
    _ = ∑ p∈𝓄.image i,‖primeCharacterError x p.2‖ := by
      rw [𝓶 (fun _ _ _ _ h => hi h)]
    _ ≤ ∑ p∈S,‖primeCharacterError x p.2‖ := 𝒭 hsub (fun _ _ _ => norm_nonneg _)
    _ = _ := by rw [𝕶]; rfl
theorem endpointError_le_primitive_conductors (x : ℝ) {q : ℕ} (hq : 0<q) :
    (endpointError x q:ℝ)≤(∑ d∈q.divisors,primitiveErrorMass x d)/(q.totient:ℝ)+
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒝 q := by
  apply (endpointError_le_characterMeanError x hq).trans
  apply (characterMeanError_le_primitive_average x hq).trans
  exact add_le_add_left (div_le_div_of_nonneg_right (induced_primitive_sum_le x hq) (𝒩 _)) _
theorem nat_le_card_divisors_mul_totient (q : ℕ) : q≤q.divisors.card*q.totient := by
  calc
    q = ∑ d∈q.divisors,d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d∈q.divisors,q.totient := by
      apply 𝒥
      intro d hd
      exact 𝓺 (𝓔.mpr (𝒲 (𝒶.mp hd).2))
        (Ĉ (𝒶.mp hd).1)
    _ = _ := by simp
theorem divisorMultiplicity_two (q : ℕ) : divisorMultiplicity 2 q=q.divisors.card := by
  rw [show 2=1+1 from rfl,divisorMultiplicity_succ]
  calc
    _ = ∑ _d∈q.divisors,1 := by
      apply 𝒣 rfl
      intro d hd
      simp [divisorMultiplicity,𝕐
        (𝔀 (𝒶.mp hd).1 (𝒲 (𝒶.mp hd).2)).ne']
    _ = _ := by simp
theorem sum_totient_reciprocal_le (Q : ℕ) :
    (∑ q∈𝒠 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2 := by
  apply le_trans (𝒥 (g:=fun q => (divisorMultiplicity 2 q:ℝ)/(q:ℝ)) ?_)
    (sum_divisorMultiplicity_reciprocal_le 2 Q)
  intro q hq
  have hq0 : (0:ℝ)<q := by exact_mod_cast (𝒡.mp hq).1
  have hp : (0:ℝ)<q.totient := by exact_mod_cast 𝓔.mpr (𝒡.mp hq).1
  rw [divisorMultiplicity_two,div_le_div_iff₀ hp hq0,one_mul]
  exact_mod_cast nat_le_card_divisors_mul_totient q
theorem reciprocal_totient_divisor_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (Q : ℕ) :
    (∑ q ∈ 𝒠 1 Q, (∑ d ∈ q.divisors, f d) / (q.totient : ℝ)) ≤
      (∑ d ∈ 𝒠 1 Q, f d / (d.totient : ℝ)) * (harmonic Q : ℝ)^2 := by
  classical
  let s := (𝒠 1 Q).sigma fun q => q.divisors
  let t := (𝒠 1 Q) ×ˢ (𝒠 1 Q)
  let e : (a : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1/x.2)
  have he_mem : ∀ x ∈ s, e x ∈ t := by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq, hd⟩ := 𝒽.mp hx
    obtain ⟨hq1,hqQ⟩ := 𝒡.mp hq
    obtain ⟨hdq,hq0⟩ := 𝒶.mp hd
    have hd0 : 0 < d := 𝔀 hdq hq1
    have hdle : d ≤ q := 𝓺 hq1 hdq
    have hdivpos : 0 < q/d := Ĕ hdle hd0
    exact Ē.mpr ⟨𝒡.mpr ⟨hd0, hdle.trans hqQ⟩,
      𝒡.mpr ⟨hdivpos, (𝔄 q d).trans hqQ⟩⟩
  have he_inj : 𝖜 e s := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩ := 𝒽.mp hx
    obtain ⟨hq',hd'⟩ := 𝒽.mp hy
    have hed : d = d' := congrArg Prod.fst he
    have heq : q/d = q'/d' := congrArg Prod.snd he
    have hdq : d ∣ q := (𝒶.mp hd).1
    have hdq' : d' ∣ q' := (𝒶.mp hd').1
    have hqq : q = q' := by
      rw [← 𝓰 hdq, ← 𝓰 hdq', heq, hed]
    subst d'
    subst q'
    rfl
  have hsum : (∑ q ∈ 𝒠 1 Q, (∑ d ∈ q.divisors, f d) / (q.totient : ℝ)) ≤
      ∑ x ∈ s, f (e x).1 / (e x).1.totient / (e x).2.totient := by
    dsimp only [s]
    rw [𝕶]
    apply 𝒥
    intro q hq
    rw [𝕃]
    apply 𝒥
    intro d hd
    have hdq := (𝒶.mp hd).1
    have hq0 : 0<q := (𝒡.mp hq).1
    have hd0 : 0<d := 𝔀 hdq hq0
    have hk0 : 0<q/d := Ĕ (𝓺 hq0 hdq) hd0
    have ht : (d.totient:ℝ)*(q/d).totient≤q.totient := by
      have hh := Nat.totient_super_multiplicative d (q/d)
      rw [Ĝ hdq] at hh
      exact_mod_cast hh
    dsimp only [e]
    rw [div_div]
    exact div_le_div_of_nonneg_left (hf d) (mul_pos
      (by exact_mod_cast 𝓔.mpr hd0) (by exact_mod_cast 𝓔.mpr hk0)) ht
  apply hsum.trans
  calc
    _ = ∑ x ∈ s.image e, f x.1 / (x.1.totient : ℝ) / (x.2.totient : ℝ) := by
      rw [𝓶 he_inj]
    _ ≤ ∑ x ∈ t, f x.1 / (x.1.totient : ℝ) / (x.2.totient : ℝ) := 𝒭 (𝕏.mpr he_mem)
        (fun x _ _ => div_nonneg (div_nonneg (hf _) (𝒩 _)) (𝒩 _))
    _ = (∑ d∈𝒠 1 Q,f d/(d.totient:ℝ))*(∑ k∈𝒠 1 Q,(1:ℝ)/k.totient) := by
      simp only [t,ď,div_eq_mul_inv,one_mul,𝓅,𝒯]
      rw [𝓣]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_totient_reciprocal_le Q)
      (𝒻 (fun _ _ => div_nonneg (hf _) (𝒩 _)))
theorem endpointErrors_le_primitive_weighted_sum (x : ℝ) (Q : ℕ) :
    (∑ q∈𝒠 1 Q,(endpointError x q:ℝ))≤
      (∑ d∈𝒠 1 Q,primitiveErrorMass x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
      (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*𝒝 Q := by
  calc
    _ ≤ ∑ q∈𝒠 1 Q,((∑ d∈q.divisors,primitiveErrorMass x d)/(q.totient:ℝ)+
        (Nat.log 2 ⌊x⌋₊:ℝ)*𝒝 q) := 𝒥 (fun q hq => endpointError_le_primitive_conductors x (𝒡.mp hq).1)
    _ = (∑ q∈𝒠 1 Q,(∑ d∈q.divisors,primitiveErrorMass x d)/(q.totient:ℝ))+
        ∑ q∈𝒠 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*𝒝 q := 𝓉
    _ ≤ _ := by
      apply add_le_add (reciprocal_totient_divisor_sum_le _ (primitiveErrorMass_nonneg x) Q)
      calc
        _ ≤ ∑ _q∈𝒠 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*𝒝 Q := by
          apply 𝒥
          intro q hq
          exact mul_le_mul_of_nonneg_left (𝓋
            (by exact_mod_cast (𝒡.mp hq).1) (by exact_mod_cast (𝒡.mp hq).2))
            (𝒩 _)
        _ = _ := by simp [mul_assoc]
noncomputable def arithmeticCutoff (T : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n≤T then f n else 0,by simp⟩
theorem arithmeticCutoff_apply (T n : ℕ) (f : ArithmeticFunction ℝ) :
    arithmeticCutoff T f n=if n≤T then f n else 0 := rfl
theorem vaughan_identity (U V : ℕ) :
    𝒞 =
      arithmeticCutoff U 𝒞+
      arithmeticCutoff V (𝒜:ArithmeticFunction ℝ)*𝓮-
      arithmeticCutoff V (𝒜:ArithmeticFunction ℝ)*
        arithmeticCutoff U 𝒞*(𝒪:ArithmeticFunction ℝ)+
      ((𝒜:ArithmeticFunction ℝ)-arithmeticCutoff V 𝒜)*
        (𝒞-arithmeticCutoff U 𝒞)*
        (𝒪:ArithmeticFunction ℝ) := by
  rw [←Į]
  have hmu : (𝒜:ArithmeticFunction ℝ)*𝒪=1 := ĸ
  linear_combination
    (arithmeticCutoff U 𝒞-𝒞)*hmu
noncomputable def vaughanSecondCoefficient (U : ℕ) : ArithmeticFunction ℝ :=
  (𝒞-arithmeticCutoff U 𝒞)*
    (𝒪:ArithmeticFunction ℝ)
theorem vaughanSecondCoefficient_eq (U n : ℕ) :
    vaughanSecondCoefficient U n=
      ∑ d∈n.divisors,if U<d then 𝒞 d else 0 := by
  rw [vaughanSecondCoefficient,ķ]
  apply 𝒣 rfl
  intro d _
  change 𝒞 d-(if d≤U then 𝒞 d else 0)=_
  by_cases hd : d≤U
  · simp [hd,not_lt_of_ge hd]
  · simp [hd,lt_of_not_ge hd]
theorem vaughanSecondCoefficient_nonneg (U n : ℕ) :
    0≤vaughanSecondCoefficient U n := by
  rw [vaughanSecondCoefficient_eq]
  exact 𝒻 (fun _ _ => by split_ifs <;> positivity)
theorem vaughanSecondCoefficient_le_log (U n : ℕ) :
    vaughanSecondCoefficient U n≤𝒝 n := by
  rw [vaughanSecondCoefficient_eq,←𝔗]
  apply 𝒥
  intro d _
  split_ifs
  · rfl
  · exact 𝒸
theorem vaughanSecondCoefficient_zero_of_le {U n : ℕ} (hn : n≤U) :
    vaughanSecondCoefficient U n=0 := by
  rw [vaughanSecondCoefficient_eq]
  apply 𝓻
  intro d hd
  have hdle := 𝓺 (𝒲 (𝒶.mp hd).2)
    (𝒶.mp hd).1
  exact if_neg (by omega)
end LargePrimeGaps
end OAI
-- AdditiveSieve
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
theorem symmetric_kernel_quadratic_le {ι : Type*} (s : Finset ι) (a : ι→ℝ)
    (w : ι→ι→ℝ) (hw : ∀ i∈s,∀ j∈s,0≤w i j)
    (hs : ∀ i∈s,∀ j∈s,w i j=w j i) :
    (∑ i∈s,∑ j∈s,a i*a j*w i j)≤∑ i∈s,a i^2*(∑ j∈s,w i j) := by
  have hh : (∑ i∈s,∑ j∈s,a i*a j*w i j)≤
      ∑ i∈s,∑ j∈s,(a i^2*w i j+a j^2*w i j)/2 := by
    apply 𝒥
    intro i hi
    apply 𝒥
    intro j hj
    have h := mul_nonneg (sq_nonneg (a i-a j)) (hw i hi j hj)
    nlinarith
  have hswap : (∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j) := by
    rw [𝓣]
    apply 𝒣 rfl
    intro i hi
    apply 𝒣 rfl
    intro j hj
    rw [hs j hj i hi]
  calc
    _ ≤ _ := hh
    _ = _ := by
      simp_rw [←𝕃,𝓉]
      rw [hswap]
      simp only [𝒯]
      ring
theorem norm_sum_smul_sq_le_gram {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (v : ι→E) (c : ι→ℂ) :
    ‖∑ i∈s,c i • v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖) := by
  calc
    _ = ∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
      simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,𝒯,map_sum]
      rw [𝓣]
      apply 𝒣 rfl
      intro i _
      apply 𝒣 rfl
      intro j _
      change (c j * (conj (c i) * inner ℂ (v i) (v j))).re = _
      congr 1
      ring
    _ ≤ ∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖ := by
      apply 𝒥
      intro i _
      apply 𝒥
      intro j _
      simpa only [norm_mul,ē,mul_assoc] using 𝓇 (conj (c i)*(c j*inner ℂ (v i) (v j)))
    _ ≤ _ := symmetric_kernel_quadratic_le s (fun i => ‖c i‖)
      (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ _ _ _ => norm_nonneg _)
      (fun i _ j _ => by rw [←inner_conj_symm,ē])
theorem gram_large_sieve {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (v : ι→E) {B : ℝ} (hB : 0≤B)
    (hrows : ∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x : E) :
    (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2 := by
  let c : ι→ℂ := fun i => inner ℂ (v i) x
  let y : E := ∑ i∈s,c i • v i
  let A : ℝ := ∑ i∈s,‖c i‖^2
  have hA : 0≤A := 𝒻 (fun _ _ => sq_nonneg _)
  have hy : ‖y‖^2≤B*A := by
    apply (norm_sum_smul_sq_le_gram s v c).trans
    calc
      _ ≤ ∑ i∈s,‖c i‖^2*B := 𝒥
        (fun i hi => mul_le_mul_of_nonneg_left (hrows i hi) (sq_nonneg _))
      _ = B*A := by rw [←𝓅,mul_comm]
  have hxy : inner ℂ x y=(A:ℂ) := by
    simp only [y,inner_sum,inner_smul_right,A,ċ]
    apply 𝒣 rfl
    intro i _
    change inner ℂ (v i) x * inner ℂ x (v i)=_
    rw [←inner_conj_symm x (v i)]
    simpa only [𝖇,c] using Ě (inner ℂ (v i) x)
  have hn := norm_inner_le_norm (𝕜:=ℂ) x y
  rw [hxy,𝒱,𝒧,abs_of_nonneg hA] at hn
  have hn2 : A^2≤‖x‖^2*‖y‖^2 := by
    nlinarith [norm_nonneg x,norm_nonneg y]
  have hprod := mul_le_mul_of_nonneg_left hy (sq_nonneg ‖x‖)
  change A≤B*‖x‖^2
  by_cases hA0 : A=0
  · rw [hA0]
    exact mul_nonneg hB (sq_nonneg _)
  · apply le_of_mul_le_mul_right (a := A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
    calc
      A*A = A^2 := by ring
      _ ≤ _ := hn2.trans hprod
      _ = (B*‖x‖^2)*A := by ring
noncomputable def bvExp (x : ℝ) : ℂ := Complex.exp (ĕ*(2*Real.pi*x:ℝ))
theorem bvExp_zero : bvExp 0=1 := by simp [bvExp]
theorem norm_bvExp (x : ℝ) : ‖bvExp x‖=1 := by simp [bvExp,Complex.norm_exp]
theorem bvExp_add (x y : ℝ) : bvExp (x+y)=bvExp x*bvExp y := by
  unfold bvExp
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring
theorem conj_bvExp (x : ℝ) : conj (bvExp x)=bvExp (-x) := by
  unfold bvExp
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring
theorem bvExp_nat_mul (n : ℕ) (x : ℝ) : bvExp ((n:ℝ)*x)=bvExp x^n := by
  unfold bvExp
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
theorem bvExp_sub_one_lower {x : ℝ} (hx : |x|≤1/2) :
    4*|x|≤‖bvExp x-1‖ := by
  rw [bvExp,Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs : |Real.pi*x|≤Real.pi/2 := by
    rw [abs_mul,abs_of_pos 𝕠]
    nlinarith [𝕠]
  have h := Real.mul_abs_le_abs_sin hs
  rw [abs_mul,abs_of_pos 𝕠] at h
  have hpi : Real.pi≠0 := ne_of_gt 𝕠
  have he : 2/Real.pi*(Real.pi*|x|)=2*|x| := by field_simp
  rw [he] at h
  have hid : 2*Real.pi*x/2=Real.pi*x := by ring
  rw [hid,𝒧,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith
theorem exponential_sum_bound (N : ℕ) {x : ℝ} (hx : |x|≤1/2) (hx0 : x≠0) :
    ‖∑ n∈𝒦 N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|) := by
  have ha : 0 < |x| := abs_pos.mpr hx0
  have hden := bvExp_sub_one_lower hx
  have hn : 0<‖bvExp x-1‖ := lt_of_lt_of_le (by positivity : 0<4*|x|) hden
  have he := geom_sum_mul (bvExp x) N
  have hnorm := congrArg norm he
  rw [norm_mul] at hnorm
  have hu : ‖bvExp x^N-1‖≤2 := by
    calc
      _ ≤ ‖bvExp x^N‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, norm_bvExp]; norm_num
  have htimes : ‖∑ n∈𝒦 N,bvExp x^n‖*(4*|x|)≤2 := by
    exact (mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans (hnorm.trans_le hu)
  simp_rw [bvExp_nat_mul]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*|x|)).mpr
  nlinarith
theorem reciprocal_sum_le_harmonic {ι : Type*} (s : Finset ι) (t : ι→ℝ) (D : ℕ)
    (ht : ∀ i∈s,1≤t i ∧ t i≤D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
    (∑ i∈s,1/t i)≤(harmonic D:ℝ) := by
  classical
  let r : ι→ℕ := fun i => ⌊t i⌋₊
  have hr : ∀ i∈s,r i∈𝒠 1 D := by
    intro i hi
    exact 𝒡.mpr ⟨ă (by simpa using (ht i hi).1),
      Nat.floor_le_of_le (ht i hi).2⟩
  have hinj : 𝖜 r s := by
    intro i hi j hj he
    by_contra hij
    have h := hsep i hi j hj hij
    have hil := 𝓃 (le_trans (by norm_num : (0:ℝ)≤1) (ht i hi).1)
    have hjl := 𝓃 (le_trans (by norm_num : (0:ℝ)≤1) (ht j hj).1)
    have hiu := 𝒷 (t i)
    have hju := 𝒷 (t j)
    change ⌊t i⌋₊=⌊t j⌋₊ at he
    rw [he] at hil hiu
    rcases le_abs.mp h with h|h <;> linarith
  calc
    _ ≤ ∑ i∈s,1/(r i:ℝ) := by
      apply 𝒥
      intro i hi
      apply one_div_le_one_div_of_le
      · exact_mod_cast (𝒡.mp (hr i hi)).1
      · exact 𝓃 (le_trans (by norm_num : (0:ℝ)≤1) (ht i hi).1)
    _ = ∑ k∈s.image r,1/(k:ℝ) := (𝓶 (f := fun k : ℕ => (1:ℝ)/k) hinj).symm
    _ ≤ ∑ k∈𝒠 1 D,1/(k:ℝ) := 𝒭 (𝕏.mpr hr)
        (fun _ _ _ => by positivity)
    _ = _ := by simp [harmonic_eq_sum_Icc]
theorem reciprocal_sum_le_scaled_harmonic {ι : Type*} (s : Finset ι) (t : ι→ℝ)
    {D : ℕ} (hD : 0<D) (ht : ∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
    (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ) := by
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have hh := reciprocal_sum_le_harmonic s (fun i => (D:ℝ)*t i) D
    (fun i hi => ⟨by have h := mul_le_mul_of_nonneg_left (ht i hi).1 hDr.le
                     field_simp at h
                     nlinarith,
      by nlinarith [(ht i hi).2]⟩)
    (fun i hi j hj hij => by
      rw [←mul_sub,abs_mul,abs_of_pos hDr]
      have h := (div_le_iff₀ hDr).mp (hsep i hi j hj hij)
      nlinarith)
  have hm := mul_le_mul_of_nonneg_left hh hDr.le
  rw [𝒯] at hm
  calc
    _ = ∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)) := by
      apply 𝒣 rfl
      intro i _
      field_simp
    _ ≤ _ := hm
theorem bvExp_int (m : ℤ) : bvExp m=1 := by
  unfold bvExp
  have he : ĕ * ((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*ĕ) := by
    push_cast
    ring
  rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
theorem bvExp_sub_int (x : ℝ) (m : ℤ) : bvExp (x-m)=bvExp x := by
  rw [sub_eq_add_neg,bvExp_add]
  have h : bvExp (-(m:ℝ))=1 := by simpa using bvExp_int (-m)
  rw [h,mul_one]
noncomputable def bvCentered (x : ℝ) : ℝ := x-(⌊x+1/2⌋:ℤ)
theorem abs_bvCentered_le (x : ℝ) : |bvCentered x|≤1/2 := by
  have hl := Int.floor_le (x+1/2)
  have hu := Int.lt_floor_add_one (x+1/2)
  dsimp [bvCentered]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem bvExp_centered (x : ℝ) : bvExp (bvCentered x)=bvExp x := bvExp_sub_int _ _
theorem exponential_sum_centered (N : ℕ) (x : ℝ) :
    (∑ n∈𝒦 N,bvExp ((n:ℝ)*bvCentered x))=
      ∑ n∈𝒦 N,bvExp ((n:ℝ)*x) := by
  simp_rw [bvExp_nat_mul,bvExp_centered]
theorem centered_difference_separated {ι : Type*} (s : Finset ι) (θ : ι→ℝ) {D : ℕ}
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (a : ℝ) {i j : ι} (hi : i∈s) (hj : j∈s) (hij : i≠j) :
    1/(D:ℝ)≤|bvCentered (θ i-a)-bvCentered (θ j-a)| := by
  have h := hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
  dsimp [bvCentered]
  convert h using 2
  push_cast
  ring
theorem exponential_kernel_row_bound {ι : Type*} (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) {i : ι} (hi : i∈s) :
    (∑ j∈s,‖∑ n∈𝒦 N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by
  classical
  let t := s.erase i
  let r := fun j => bvCentered (θ j-θ i)
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have hr : ∀ j∈t,1/(D:ℝ)≤|r j| := by
    intro j hj
    rcases Ġ.mp hj with ⟨hji,hjs⟩
    exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
  have hn : ∀ j∈t,r j≠0 := by
    intro j hj hj0
    have h := hr j hj
    rw [hj0,abs_zero] at h
    exact (not_le_of_gt (one_div_pos.mpr hDr)) h
  have hpair : ∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k| := by
    intro j hj k hk hjk
    exact centered_difference_separated s θ hsep (θ i)
      (𝖑 hj) (𝖑 hk) hjk
  have hhalf : ∀ b:Bool,
      (∑ j∈t.filter (fun j => decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ) := by
    intro b
    apply reciprocal_sum_le_scaled_harmonic _ _ hD
    · intro j hj
      exact ⟨hr j ((𝒤.mp hj).1),(abs_bvCentered_le _).trans (by norm_num)⟩
    · intro j hj k hk hjk
      have h := hpair j ((𝒤.mp hj).1) k ((𝒤.mp hk).1) hjk
      have hjb := (𝒤.mp hj).2
      have hkb := (𝒤.mp hk).2
      cases b <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
      · simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
      · simpa only [abs_of_nonneg hjb,abs_of_nonneg hkb] using h
  have hrec : (∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ) := by
    have hp := hhalf true
    have hm := hhalf false
    simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
    have he := 𝓳 t (fun j => 0≤r j) (fun j => 1/|r j|)
    linarith
  have hoff : (∑ j∈t,‖∑ n∈𝒦 N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (D:ℝ)*(harmonic D:ℝ) := by
    calc
      _ ≤ ∑ j∈t,1/(2*|r j|) := by
        apply 𝒥
        intro j hj
        rw [←exponential_sum_centered]
        exact exponential_sum_bound N (abs_bvCentered_le _) (hn j hj)
      _ = (∑ j∈t,1/|r j|)/2 := by
        rw [𝕃]
        apply 𝒣 rfl
        intro j _
        ring
      _ ≤ _ := by linarith
  rw [←𝔳 _ _ hi]
  have hd : ‖∑ n∈𝒦 N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ) := by simp [bvExp_zero]
  rw [hd]
  linarith
noncomputable def bvExponentialVector (N : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun n => bvExp (-((n:ℕ):ℝ)*θ))
theorem inner_bvExponentialVector (N : ℕ) (θ η : ℝ) :
    inner ℂ (bvExponentialVector N θ) (bvExponentialVector N η)=
      ∑ n∈𝒦 N,bvExp ((n:ℝ)*(θ-η)) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,bvExponentialVector]
  simp_rw [mul_comm (bvExp _)]
  simp_rw [conj_bvExp,←bvExp_add]
  have he : ∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η) := by
    intro n
    ring
  simp_rw [he]
  exact Fin.sum_univ_eq_sum_range (fun n : ℕ => bvExp ((n:ℝ)*(θ-η))) N
theorem inner_bvExponentialVector_coefficients (N : ℕ) (θ : ℝ) (a : Fin N→ℂ) :
    inner ℂ (bvExponentialVector N θ) (WithLp.toLp 2 a)=
      ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,bvExponentialVector]
  apply 𝒣 rfl
  intro n _
  rw [conj_bvExp]
  congr 2
  ring
theorem additive_large_sieve {ι : Type*} (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) (a : Fin N→ℂ) :
    (∑ i∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ i)‖^2)≤
      ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2) := by
  have hH : 0≤(harmonic D:ℝ) := by
    rw [harmonic_eq_sum_Icc,𝕘]
    exact 𝒻 (fun _ _ => by simp only [𝕙,𝔴]; positivity)
  have hB : 0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by positivity
  have hr : ∀ i∈s,(∑ j∈s,‖inner ℂ (bvExponentialVector N (θ i))
      (bvExponentialVector N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by
    intro i hi
    simp_rw [inner_bvExponentialVector]
    have hh := exponential_kernel_row_bound s (fun i => -θ i) hD
      (fun j hj k hk hjk m => by
        have h := hsep j hj k hk hjk (-m)
        have he : -θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)) := by
          push_cast
          ring
        rw [he,abs_neg]
        exact h) N hi
    convert hh using 1
    apply 𝒣 rfl
    intro j _
    congr 1
    apply 𝒣 rfl
    intro n _
    congr 1
    ring
  have h := gram_large_sieve s (fun i => bvExponentialVector N (θ i)) hB hr (WithLp.toLp 2 a)
  simpa only [inner_bvExponentialVector_coefficients,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
theorem rat_abs_lower (r : ℚ) (hr : r≠0) : 1/(r.den:ℝ)≤|(r:ℝ)| := by
  have hn : r.num≠0 := fun h => hr (Rat.zero_of_num_zero h)
  have ha : (1:ℝ)≤|(r.num:ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos : (0:ℝ)<r.den)]
  exact div_le_div_of_nonneg_right ha (𝒩 _)
theorem rational_frequency_separation {r t : ℚ} {Q : ℕ}
    (hr : 0≤r ∧ r<1) (ht : 0≤t ∧ t<1) (hrt : r≠t)
    (hrQ : r.den≤Q) (htQ : t.den≤Q) (m : ℤ) :
    1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m| := by
  have hu0 : r-t-(m:ℚ)≠0 := by
    intro he
    have hm0 : m=0 := by
      have hlo : (-1:ℚ)<(m:ℚ) := by linarith [hr.1,ht.2]
      have hup : (m:ℚ)<1 := by linarith [ht.1,hr.2]
      have h1 : (-1:ℤ) < m := by exact_mod_cast hlo
      have h2 : m<1 := by exact_mod_cast hup
      omega
    simp only [hm0,𝕭,sub_zero,sub_eq_zero] at he
    exact hrt he
  have hd : (r-t-(m:ℚ)).den≤Q^2 := by
    rw [Rat.sub_intCast_den]
    calc
      _ ≤ r.den*t.den := 𝓺 (Nat.mul_pos r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
      _ ≤ Q*Q := 𝔮 hrQ htQ
      _ = _ := by ring
  have hl := rat_abs_lower (r-t-(m:ℚ)) hu0
  push_cast at hl
  exact (one_div_le_one_div_of_le
    (by exact_mod_cast (r-t-(m:ℚ)).den_pos : (0:ℝ)<(r-t-(m:ℚ)).den)
    (by exact_mod_cast hd)).trans hl
theorem rational_additive_large_sieve (s : Finset ℚ) {Q : ℕ} (hQ : 0<Q)
    (hs : ∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q) (N : ℕ) (a : Fin N→ℂ) :
    (∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
      ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2) := by
  have h := additive_large_sieve s (fun r => (r:ℝ)) (pow_pos hQ 2)
    (fun r hr t ht hrt m => rational_frequency_separation
      ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
      (hs r hr).2.2 (hs t ht).2.2 m) N a
  simpa only [𝕹] using h
end LargePrimeGaps
end OAI
-- MultiplicativeSieve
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
theorem conj_stdAddChar {q : ℕ} [NeZero q] (a : ZMod q) :
    conj (𝓓 a)=𝓓 (-a) := by
  rw [ą,ą,AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
theorem conj_gaussSum_eq_dft_inverse {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    conj (gaussSum χ 𝓓)=ń (χ⁻¹ : DirichletCharacter ℂ q) 1 := by
  simp only [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul,mul_one]
  apply 𝒣 rfl
  intro a _
  rw [conj_stdAddChar]
  have h : conj (χ a)=(χ⁻¹) a := MulChar.star_apply' χ a
  rw [h,mul_comm]
theorem primitive_gauss_mul_conjugate {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    gaussSum χ 𝓓*conj (gaussSum χ 𝓓)=(q:ℂ) := by
  have hf : ń χ=(fun k => χ⁻¹ (-k)*gaussSum χ 𝓓) := by
    funext k
    exact hχ.fourierTransform_eq_inv_mul_gaussSum k
  have hh := congrFun (ZMod.dft_dft χ) (-1)
  rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
  change ń (χ⁻¹ : DirichletCharacter ℂ q) (-(-1))*gaussSum χ 𝓓=_ at hh
  simp only [neg_neg,map_one,smul_eq_mul,mul_one] at hh
  rw [conj_gaussSum_eq_dft_inverse,mul_comm]
  exact hh
theorem primitive_gauss_norm_sq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : ‖gaussSum χ 𝓓‖^2=(q:ℝ) := by
  have h := primitive_gauss_mul_conjugate hχ
  rw [Ě,𝖇] at h
  exact_mod_cast h
noncomputable def characterUnitVector {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    EuclideanSpace ℂ (DirichletCharacter ℂ q) := WithLp.toLp 2 (fun χ => χ u)
theorem conj_character_unit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    conj (χ u)=χ (u.val⁻¹) := by
  change star (χ (u:ZMod q))=_
  rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,Ģ]
theorem inner_characterUnitVector {q : ℕ} [NeZero q] (u v : (ZMod q)ˣ) :
    inner ℂ (characterUnitVector u) (characterUnitVector v)=if u=v then (q.totient:ℂ) else 0 := by
  classical
  simp only [PiLp.inner_apply,RCLike.inner_apply,characterUnitVector]
  simp_rw [conj_character_unit]
  have he : (∑ χ : DirichletCharacter ℂ q,χ v*χ (u.val⁻¹))=
      ∑ χ : DirichletCharacter ℂ q,χ (u.val⁻¹)*χ v := by
    apply 𝒣 rfl
    intro χ _
    rw [mul_comm]
  rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
  simp only [Units.val_inj]
theorem character_transform_bound {q : ℕ} [NeZero q] (f : (ZMod q)ˣ→ℂ) :
    (∑ χ : DirichletCharacter ℂ q,‖∑ u : (ZMod q)ˣ, f u*χ u‖^2)≤
      (q.totient:ℝ)*(∑ u : (ZMod q)ˣ,‖f u‖^2) := by
  classical
  have hv : ∀ u : (ZMod q)ˣ,(∑ v : (ZMod q)ˣ,
      ‖inner ℂ (characterUnitVector u) (characterUnitVector v)‖)=(q.totient:ℝ) := by
    intro u
    simp only [inner_characterUnitVector]
    simp_rw [apply_ite norm]
    simp
  have h := norm_sum_smul_sq_le_gram 𝓄 (fun u : (ZMod q)ˣ => characterUnitVector u) f
  simp_rw [hv] at h
  rw [←𝓅,mul_comm] at h
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,characterUnitVector,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul] using h
noncomputable def sequenceCharacterSum {q N : ℕ} (a : Fin N→ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
noncomputable def modularFourierSum {q N : ℕ} [NeZero q] (a : Fin N→ℂ) (u : ZMod q) : ℂ :=
  ∑ n:Fin N,a n*𝓓 (((n:ℕ):ZMod q)*u)
theorem primitive_inverse {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    (χ⁻¹).IsPrimitive := by
  change (χ⁻¹).conductor=q
  rw [DirichletCharacter.conductor_inv]
  exact hχ
theorem multiply_sum_units {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f : ZMod q→ℂ) :
    (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u := by
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro x hx
    have hu : ¬IsUnit x := by
      rintro ⟨u,rfl⟩
      exact hx ⟨u,rfl⟩
    rw [MulChar.map_nonunit _ hu,zero_mul]
  · intro u
    rfl
theorem primitive_character_gauss_expansion {q N : ℕ} [NeZero q]
    (a : Fin N→ℂ) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    gaussSum (χ⁻¹) 𝓓*sequenceCharacterSum a χ=
      ∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u := by
  have hg (n:Fin N) := gaussSum_mulShift_of_isPrimitive 𝓓
    (primitive_inverse hχ) (((n:ℕ):ZMod q))
  simp only [inv_inv] at hg
  unfold sequenceCharacterSum
  rw [𝒯]
  calc
    _ = ∑ n:Fin N,a n*gaussSum (χ⁻¹) (𝓓.mulShift (((n:ℕ):ZMod q))) := by
      apply 𝒣 rfl
      intro n _
      rw [hg]
      ring
    _ = ∑ x:ZMod q,(χ⁻¹) x*modularFourierSum a x := by
      simp only [gaussSum,AddChar.mulShift_apply,𝒯,modularFourierSum]
      rw [𝓣]
      apply 𝒣 rfl
      intro x _
      apply 𝒣 rfl
      intro n _
      ring
    _ = ∑ u:(ZMod q)ˣ,(χ⁻¹) u*modularFourierSum (q:=q) a (u:ZMod q) := multiply_sum_units _ _
    _ = _ := by
      apply 𝒣 rfl
      intro u _
      rw [mul_comm]
theorem primitive_character_energy_le {q N : ℕ} [NeZero q] (a : Fin N→ℂ) :
    (q:ℝ)/(q.totient:ℝ)*
        (∑ χ∈(𝓄 : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖sequenceCharacterSum a χ‖^2)≤
      ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2 := by
  classical
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast 𝓔.mpr (NeZero.pos q)
  have hs : (q:ℝ)*
        (∑ χ∈(𝓄 : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖sequenceCharacterSum a χ‖^2)≤
      (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2) := by
    rw [𝒯]
    calc
      _ = ∑ χ∈(𝓄 : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 := by
        apply 𝒣 rfl
        intro χ hχ
        have hp := (𝒤.mp hχ).2
        have h := congrArg (fun z:ℂ => ‖z‖^2) (primitive_character_gauss_expansion a hp)
        rwa [norm_mul,mul_pow,primitive_gauss_norm_sq (primitive_inverse hp)] at h
      _ ≤ ∑ χ:DirichletCharacter ℂ q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 := 𝒭 (𝕞 _ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ χ:DirichletCharacter ℂ q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*χ u‖^2 := by
        exact Fintype.sum_bijective (fun χ : DirichletCharacter ℂ q => χ⁻¹)
          inv_involutive.bijective _ _ (fun _ => rfl)
      _ ≤ _ := character_transform_bound _
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
noncomputable def unitFrequency {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : ℚ := (u.val.val:ℚ)/q
theorem unitFrequency_den {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : (unitFrequency u).den=q := by
  have hc : 𝓆 u.val.val q := (𝓧 _ _).mp
    (by simpa only [Ć] using u.isUnit)
  have he : unitFrequency u=Rat.divInt (u.val.val:ℤ) (q:ℤ) := by
    rw [Rat.divInt_eq_div]
    simp only [unitFrequency,𝔥]
  rw [he,Rat.den_divInt]
  simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)), Int.natAbs_natCast,
    Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
theorem unitFrequency_bounds {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    0≤unitFrequency u ∧ unitFrequency u<1 := by
  have hq : (0:ℚ)<q := by exact_mod_cast NeZero.pos q
  exact ⟨div_nonneg (𝒩 _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
noncomputable def fareyFrequency {Q : ℕ} (x : Σ q:Fin Q,(ZMod (q.val+1))ˣ) : ℚ := unitFrequency x.2
theorem fareyFrequency_injective (Q : ℕ) :
    𝕡 (fareyFrequency (Q:=Q)) := by
  rintro ⟨q,u⟩ ⟨r,v⟩ he
  have hd := congrArg Rat.den he
  simp only [fareyFrequency,unitFrequency_den] at hd
  have hqr : q=r := Fin.ext (by omega)
  subst r
  have hv : u=v := by
    apply Units.val_injective
    apply ZMod.val_injective
    change (u.val.val:ℚ)/(q.val+1:ℕ)=(v.val.val:ℚ)/(q.val+1:ℕ) at he
    have hq : ((q.val+1:ℕ):ℚ)≠0 := by positivity
    have he' := (div_left_inj' hq).mp he
    exact_mod_cast he'
  subst v
  rfl
theorem modularFourierSum_eq_bvExp {q N : ℕ} [NeZero q] (a : Fin N→ℂ) (u : (ZMod q)ˣ) :
    modularFourierSum (q:=q) a (u:ZMod q)=
      ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(unitFrequency u:ℝ)) := by
  unfold modularFourierSum
  apply 𝒣 rfl
  intro n _
  congr 1
  have he : (((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q) := by simp
  rw [←he]
  have hh := Ė (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
  simp only [𝔥] at hh
  rw [hh]
  unfold bvExp unitFrequency
  push_cast
  congr 1
  ring
theorem multiplicative_large_sieve (Q N : ℕ) (a : Fin N→ℂ) :
    (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
      (∑ χ∈(𝓄 : Finset (DirichletCharacter ℂ (q.val+1))).filter (fun χ => χ.IsPrimitive),
        ‖sequenceCharacterSum a χ‖^2))≤
      ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2) := by
  classical
  by_cases hQ : Q=0
  · subst Q
    simp only [Finset.univ_eq_empty,ğ,𝔶,zero_pow (by decide : 2≠0),
      zero_mul,add_zero]
    positivity
  have hQpos : 0<Q := 𝒲 hQ
  let s : Finset ℚ := 𝓄.image (fareyFrequency (Q:=Q))
  have hs : ∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q := by
    intro r hr
    obtain ⟨⟨q,u⟩,_,rfl⟩ := 𝔲.mp hr
    exact ⟨(unitFrequency_bounds u).1,(unitFrequency_bounds u).2,by
      rw [fareyFrequency,unitFrequency_den]
      omega⟩
  calc
    _ ≤ ∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖modularFourierSum (q:=q.val+1) a (u:ZMod (q.val+1))‖^2 := 𝒥 (fun _ _ => primitive_character_energy_le a)
    _ = ∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2 := by
      dsimp only [s]
      rw [𝓶 (fareyFrequency_injective Q).injOn,Ď]
      apply 𝒣 rfl
      intro q _
      apply 𝒣 rfl
      intro u _
      rw [modularFourierSum_eq_bvExp]
      rfl
    _ ≤ _ := rational_additive_large_sieve s hQpos hs N a
theorem weighted_sum_mul_sq_le {ι : Type*} (s : Finset ι) (w f g : ι→ℝ)
    (hw : ∀ i∈s,0≤w i) :
    (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i _
    exact le_of_eq (by ring)
noncomputable def primitiveCharacterMean (Q : ℕ)
    (f : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) : ℝ :=
  ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
    ∑ χ∈(𝓄 : Finset (DirichletCharacter ℂ (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
theorem primitiveCharacterMean_nonneg {Q : ℕ}
    (f : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ)
    (hf : ∀ q χ,0≤f q χ) : 0≤primitiveCharacterMean Q f := by
  apply 𝒻
  intro q _
  exact mul_nonneg (by positivity) (𝒻 (fun χ _ => hf q χ))
theorem primitiveCharacterMean_cauchy {Q : ℕ}
    (f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    (primitiveCharacterMean Q (fun q χ=>f q χ*g q χ))^2≤
      primitiveCharacterMean Q (fun q χ=>f q χ^2)*
      primitiveCharacterMean Q (fun q χ=>g q χ^2) := by
  classical
  let w : (Σ q:Fin Q,DirichletCharacter ℂ (q.val+1))→ℝ := fun x =>
    if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
  have hw (x : Σ q:Fin Q,DirichletCharacter ℂ (q.val+1)) : 0≤w x := by
    dsimp [w]
    split <;> positivity
  have hsum (a : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
      (∑ x : Σ q:Fin Q,DirichletCharacter ℂ (q.val+1),w x*a x.1 x.2)=
        primitiveCharacterMean Q a := by
    rw [Ď]
    unfold primitiveCharacterMean
    apply 𝒣 rfl
    intro q _
    rw [𝒯,𝒼]
    apply 𝒣 rfl
    intro χ _
    dsimp [w]
    split <;> simp_all
  have h:=weighted_sum_mul_sq_le 𝓄 w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
    (fun x _ => hw x)
  rw [←hsum (fun q χ=>f q χ*g q χ),←hsum (fun q χ=>f q χ^2),
    ←hsum (fun q χ=>g q χ^2)]
  exact h
theorem bilinear_multiplicative_large_sieve (Q M N : ℕ) (a : Fin M→ℂ) (b : Fin N→ℂ) :
    (primitiveCharacterMean Q (fun _ χ=>‖sequenceCharacterSum a χ*sequenceCharacterSum b χ‖))^2≤
      (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
      (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)) := by
  have h:=primitiveCharacterMean_cauchy (Q:=Q)
    (fun _ χ=>‖sequenceCharacterSum a χ‖) (fun _ χ=>‖sequenceCharacterSum b χ‖)
  simp only [norm_mul]
  exact h.trans (mul_le_mul (multiplicative_large_sieve Q M a) (multiplicative_large_sieve Q N b)
    (primitiveCharacterMean_nonneg _ (fun _ _ => sq_nonneg _))
    ((primitiveCharacterMean_nonneg _ (fun _ _ => sq_nonneg _)).trans (multiplicative_large_sieve Q M a)))
theorem exponential_kernel_offdiagonal_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) {i : ι} (hi : i∈s) :
    (∑ j∈s.erase i,‖∑ n∈𝒦 N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (D:ℝ)*(harmonic D:ℝ) := by
  have h:=exponential_kernel_row_bound s θ hD hsep N hi
  rw [←𝔳 _ _ hi] at h
  have hd : ‖∑ n∈𝒦 N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ) := by simp [bvExp_zero]
  rw [hd] at h
  linarith
theorem residue_frequency_separation {q : ℕ} [NeZero q] {a b : ZMod q}
    (hab : a≠b) (m : ℤ) :
    1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m| := by
  have hz : (a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0 := by
    intro he
    have h:=congrArg (fun t:ℤ => (t:ZMod q)) he
    simp only [Int.cast_sub,𝔥,𝕺,ZMod.natCast_self,mul_zero,
      sub_zero,𝕭,Ć] at h
    exact hab (sub_eq_zero.mp h)
  have hnum : (1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)| := by
    exact_mod_cast Int.one_le_abs hz
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have he : (a.val:ℝ)/q-(b.val:ℝ)/q-m=
      ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ) := by
    push_cast
    field_simp
  rw [he,abs_div,abs_of_pos hq]
  simpa only [Int.cast_sub,𝕺,𝔥] using
    div_le_div_of_nonneg_right hnum hq.le
theorem modularFourierSum_one {q N : ℕ} [NeZero q] (u : ZMod q) :
    modularFourierSum (q:=q) (fun _:Fin N=>1) u=
      ∑ n∈𝒦 N,bvExp ((n:ℝ)*((u.val:ℝ)/q)) := by
  unfold modularFourierSum
  rw [←Fin.sum_univ_eq_sum_range]
  apply 𝒣 rfl
  intro n _
  rw [one_mul]
  have he : (((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u := by simp
  rw [←he]
  have hh:=Ė (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
  simp only [𝔥] at hh
  rw [hh]
  unfold bvExp
  push_cast
  congr 1
  ring
theorem primitive_polya_vinogradov {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤𝒢 q*(harmonic q:ℝ) := by
  classical
  let : NeZero q := ⟨by omega⟩
  let : Fact (1<q) := ⟨hq⟩
  let θ : ZMod q→ℝ := fun x=>(x.val:ℝ)/q
  let f : ZMod q→ℝ := fun u=>‖∑ n∈𝒦 N,bvExp ((n:ℝ)*θ u)‖
  have hr : (∑ u∈(𝓄 : Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ) := by
    have h:=exponential_kernel_offdiagonal_bound 𝓄 θ (by omega : 0<q)
      (fun _ _ _ _ hne m => residue_frequency_separation hne m) N (𝔷 (0:ZMod q))
    simpa only [θ,ZMod.val_zero,𝔶,zero_div,sub_zero,f] using h
  have hu : 𝓄.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(𝓄 : Finset (ZMod q)).erase 0 := by
    intro x hx
    obtain ⟨u,_,rfl⟩:=𝔲.mp hx
    exact Ġ.mpr ⟨Units.ne_zero u,𝔷 _⟩
  have hg:=primitive_character_gauss_expansion (fun _:Fin N=>1) hχ
  have hnorm : ‖gaussSum (χ⁻¹) 𝓓‖*
      ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ) := by
    calc
      _ = ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖ := by
        simpa only [norm_mul,sequenceCharacterSum,one_mul] using congrArg norm hg
      _ ≤ ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖ := norm_sum_le _ _
      _ ≤ ∑ u:(ZMod q)ˣ,f (u:ZMod q) := by
        apply 𝒥
        intro u _
        rw [norm_mul,modularFourierSum_one]
        exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
      _ = ∑ x∈𝓄.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x := by
        rw [𝓶 Units.val_injective.injOn]
      _ ≤ ∑ x∈(𝓄 : Finset (ZMod q)).erase 0,f x := 𝒭 hu (fun _ _ _ => norm_nonneg _)
      _ ≤ _ := hr
  have hgn : ‖gaussSum (χ⁻¹) 𝓓‖=𝒢 q := by
    have hs:=primitive_gauss_norm_sq (primitive_inverse hχ)
    rw [←hs,Real.sqrt_sq (norm_nonneg _)]
  rw [hgn] at hnorm
  have hsq : (𝒢 (q:ℝ))^2=(q:ℝ) := 𝓊 (𝒩 _)
  have hpos : 0<𝒢 (q:ℝ) := ņ.mpr (by exact_mod_cast (show 0<q by omega))
  have he : (q:ℝ)*(harmonic q:ℝ)=𝒢 q*(𝒢 q*(harmonic q:ℝ)) := by
    calc
      _ = (𝒢 (q:ℝ))^2*(harmonic q:ℝ) := by rw [hsq]
      _ = _ := by ring
  rw [he] at hnorm
  exact (mul_le_mul_iff_right₀ hpos).mp hnorm
end LargePrimeGaps
end OAI
-- VaughanIdentity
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
theorem monotone_weighted_prefix_bound (g : ℕ→ℂ) (w : ℕ→ℝ) (hw : Monotone w)
    (hw0 : 0≤w 0) {B : ℝ} (hB : 0≤B) (N : ℕ)
    (hg : ∀ n≤N,‖∑ i∈𝒦 n,g i‖≤B) :
    ‖∑ i∈𝒦 N,(w i:ℂ)*g i‖≤2*w (N-1)*B := by
  have hwpos (n : ℕ) : 0≤w n := hw0.trans (hw (𝔆 n))
  have hd (n : ℕ) : 0≤w (n+1)-w n := sub_nonneg.mpr (hw (by omega))
  have he:=Finset.sum_range_by_parts w g N
  simp only [𝔪] at he
  rw [he]
  calc
    _ ≤ ‖(w (N-1):ℂ)*(∑ i∈𝒦 N,g i)‖+
        ‖∑ i∈𝒦 (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈𝒦 (i+1),g j)‖ := norm_sub_le _ _
    _ ≤ w (N-1)*B+(∑ i∈𝒦 (N-1),(w (i+1)-w i)*B) := by
      apply add_le_add
      · rw [norm_mul,𝒱,𝒧,abs_of_nonneg (hwpos _)]
        exact mul_le_mul_of_nonneg_left (hg N le_rfl) (hwpos _)
      · refine (norm_sum_le _ _).trans (𝒥 ?_)
        intro i hi
        rw [norm_mul,𝒱,𝒧,abs_of_nonneg (hd _)]
        exact mul_le_mul_of_nonneg_left (hg (i+1) (by have h:=𝒰.mp hi; omega)) (hd _)
    _ = w (N-1)*B+(w (N-1)-w 0)*B := by
      rw [←𝓅,Finset.sum_range_sub]
    _ ≤ _ := by nlinarith
theorem log_nat_monotone : Monotone (fun n:ℕ=>𝒝 n) := by
  intro n m hnm
  by_cases hn : n=0
  · subst n
    simp only [𝔶,ŉ]
    by_cases hm : m=0
    · simp [hm]
    · exact 𝓂 (by exact_mod_cast 𝔕.mpr hm)
  · exact 𝓋 (by exact_mod_cast 𝒲 hn) (by exact_mod_cast hnm)
theorem primitive_log_character_bound {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n∈𝒦 N,(𝒝 n:ℂ)*χ (n:ZMod q)‖≤
      2*𝒝 N*(𝒢 q*(harmonic q:ℝ)) := by
  have hH : 0≤(harmonic q:ℝ) := by exact_mod_cast (harmonic_pos (by omega : q≠0)).le
  have hB : 0≤𝒢 q*(harmonic q:ℝ) := mul_nonneg (𝓁 _) hH
  have h:=monotone_weighted_prefix_bound (fun n=>χ (n:ZMod q)) (fun n:ℕ=>𝒝 n)
    log_nat_monotone (by simp) hB N (fun n _ => by
      rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
      exact primitive_polya_vinogradov hq hχ n)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_nat_monotone (Nat.sub_le N 1)) (by norm_num)) hB)
theorem primitive_typeI_log_bound {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (X D : ℕ) (a : ℕ→ℂ) :
    ‖∑ d∈𝒠 1 D,a d*χ (d:ZMod q)*
      (∑ n∈𝒦 (X/d+1),(𝒝 n:ℂ)*χ (n:ZMod q))‖≤
      (∑ d∈𝒠 1 D,‖a d‖)*
        (2*𝒝 (X+1:ℕ)*(𝒢 q*(harmonic q:ℝ))) := by
  calc
    _ ≤ ∑ d∈𝒠 1 D,‖a d*χ (d:ZMod q)*
      (∑ n∈𝒦 (X/d+1),(𝒝 n:ℂ)*χ (n:ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ d∈𝒠 1 D,‖a d‖*(2*𝒝 (X+1:ℕ)*(𝒢 q*(harmonic q:ℝ))) := by
      apply 𝒥
      intro d _
      rw [norm_mul,norm_mul]
      apply mul_le_mul
      · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
      · exact (primitive_log_character_bound hq hχ _).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (log_nat_monotone (𝔺 (𝔄 X d) 1)) (by norm_num))
            (mul_nonneg (𝓁 _) (by exact_mod_cast (harmonic_pos (by omega : q≠0)).le)))
      · exact norm_nonneg _
      · exact norm_nonneg _
    _ = _ := by rw [𝓅]
theorem primitive_typeI_bound {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (X D : ℕ) (a : ℕ→ℂ) :
    ‖∑ d∈𝒠 1 D,a d*χ (d:ZMod q)*
      (∑ n∈𝒦 (X/d+1),χ (n:ZMod q))‖≤
      (∑ d∈𝒠 1 D,‖a d‖)*(𝒢 q*(harmonic q:ℝ)) := by
  calc
    _ ≤ ∑ d∈𝒠 1 D,‖a d*χ (d:ZMod q)*
      (∑ n∈𝒦 (X/d+1),χ (n:ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ d∈𝒠 1 D,‖a d‖*(𝒢 q*(harmonic q:ℝ)) := by
      apply 𝒥
      intro d _
      rw [norm_mul,norm_mul]
      apply mul_le_mul
      · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
      · rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
        exact primitive_polya_vinogradov hq hχ (X/d+1)
      · exact norm_nonneg _
      · exact norm_nonneg _
    _ = _ := by rw [𝓅]
noncomputable def sequenceSize {N : ℕ} (a : Fin N→ℂ) : ℝ := 𝒢 (∑ n:Fin N,‖a n‖^2)
theorem sequenceSize_nonneg {N : ℕ} (a : Fin N→ℂ) : 0 ≤ sequenceSize a := 𝓁 _
theorem sequenceSize_sq {N : ℕ} (a : Fin N→ℂ) :
    sequenceSize a^2=∑ n:Fin N,‖a n‖^2 := 𝓊 (𝒻 (fun _ _=>sq_nonneg _))
noncomputable def sequenceMask {N : ℕ} (p : Fin N→Prop) (a : Fin N→ℂ) : Fin N→ℂ :=
  fun n=>if p n then a n else 0
theorem sequenceMask_size_le {N : ℕ} (p : Fin N→Prop) (a : Fin N→ℂ) :
    sequenceSize (sequenceMask p a) ≤ sequenceSize a := by
  apply 𝓲
  apply 𝒥
  intro n _
  dsimp [sequenceMask]
  split <;> simp
theorem sequenceMask_size_partition {N : ℕ} (p : Fin N→Prop) (a : Fin N→ℂ) :
    sequenceSize (sequenceMask p a)^2+sequenceSize (sequenceMask (fun n=>¬p n) a)^2=
      sequenceSize a^2 := by
  rw [sequenceSize_sq,sequenceSize_sq,sequenceSize_sq,←𝓉]
  apply 𝒣 rfl
  intro n _
  by_cases h:p n <;> simp [sequenceMask,h]
theorem sequenceMask_cauchy {M N : ℕ} (p : Fin M→Prop) (r : Fin N→Prop)
    (a : Fin M→ℂ) (b : Fin N→ℂ) :
    sequenceSize (sequenceMask p a)*sequenceSize (sequenceMask r b)+
      sequenceSize (sequenceMask (fun m=>¬p m) a)*sequenceSize (sequenceMask (fun n=>¬r n) b) ≤
      sequenceSize a*sequenceSize b := by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq (𝓄 : Finset Bool)
    (fun z=>if z then sequenceSize (sequenceMask p a) else sequenceSize (sequenceMask (fun m=>¬p m) a))
    (fun z=>if z then sequenceSize (sequenceMask r b) else sequenceSize (sequenceMask (fun n=>¬r n) b))
  simp at h
  rw [sequenceMask_size_partition,sequenceMask_size_partition,←mul_pow] at h
  exact (sq_le_sq₀ (add_nonneg (mul_nonneg (sequenceSize_nonneg _) (sequenceSize_nonneg _))
    (mul_nonneg (sequenceSize_nonneg _) (sequenceSize_nonneg _))) (mul_nonneg (sequenceSize_nonneg a) (sequenceSize_nonneg b))).mp h
noncomputable def sieveBilinearConstant (Q M N : ℕ) : ℝ := 𝒢 ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))* 𝒢 ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
theorem sieveBilinearConstant_nonneg (Q M N : ℕ) : 0 ≤ sieveBilinearConstant Q M N := by
  unfold sieveBilinearConstant
  positivity
theorem bilinear_primitive_mean_le (Q M N : ℕ) (a : Fin M→ℂ) (b : Fin N→ℂ) :
    primitiveCharacterMean Q (fun _ χ=>‖sequenceCharacterSum a χ*sequenceCharacterSum b χ‖) ≤
      sieveBilinearConstant Q M N*sequenceSize a*sequenceSize b := by
  have h:=bilinear_multiplicative_large_sieve Q M N a b
  have hH : 0 ≤ (harmonic (Q^2):ℝ) := by
    by_cases hh:Q=0
    · simp [hh]
    · exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
  have hM : 0 ≤ (M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ) := by positivity
  have hN : 0 ≤ (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ) := by positivity
  have he : (sieveBilinearConstant Q M N*sequenceSize a*sequenceSize b)^2=
      (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
      (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)) := by
    rw [mul_pow,mul_pow,sequenceSize_sq,sequenceSize_sq]
    unfold sieveBilinearConstant
    rw [mul_pow,𝓊 hM,𝓊 hN]
    ring
  rw [←he] at h
  exact (sq_le_sq₀ (primitiveCharacterMean_nonneg _ (fun _ _=>norm_nonneg _))
    (mul_nonneg (mul_nonneg (sieveBilinearConstant_nonneg _ _ _) (sequenceSize_nonneg _))
      (sequenceSize_nonneg _))).mp h
theorem primitiveCharacterMean_mono {Q : ℕ}
    {f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ}
    (h : ∀ q χ,f q χ ≤ g q χ) : primitiveCharacterMean Q f ≤ primitiveCharacterMean Q g := by
  apply 𝒥
  intro q _
  exact mul_le_mul_of_nonneg_left (𝒥 (fun χ _=>h q χ)) (by positivity)
theorem primitiveCharacterMean_add {Q : ℕ}
    (f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    primitiveCharacterMean Q (fun q χ=>f q χ+g q χ)=
      primitiveCharacterMean Q f+primitiveCharacterMean Q g := by
  simp only [primitiveCharacterMean,𝓉,mul_add]
noncomputable def triangularCharacterSum {q M N : ℕ} (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
theorem triangularCharacterSum_split {q M N : ℕ} (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (χ : DirichletCharacter ℂ q) (H : ℕ) :
    triangularCharacterSum a b t χ=
      triangularCharacterSum (sequenceMask (fun m=>t m ≤ H) a) (sequenceMask (fun n=>n.val<H) b) t χ+
      sequenceCharacterSum (sequenceMask (fun m=>¬t m ≤ H) a) χ*
        sequenceCharacterSum (sequenceMask (fun n=>n.val<H) b) χ+
      triangularCharacterSum (sequenceMask (fun m=>¬t m ≤ H) a) (sequenceMask (fun n=>¬n.val<H) b) t χ := by
  unfold triangularCharacterSum sequenceCharacterSum
  rw [𝓅]
  simp only [𝒯,←𝓉]
  apply 𝒣 rfl
  intro m _
  apply 𝒣 rfl
  intro n _
  by_cases hm:t m ≤ H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
    simp [sequenceMask,hm,hn,ht] <;> (try omega) ; ring
theorem triangularCharacterSum_single {q M N L : ℕ} (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (χ : DirichletCharacter ℂ q) (hb : ∀ n,b n≠0→n.val=L) :
    triangularCharacterSum a b t χ=
      sequenceCharacterSum (sequenceMask (fun m=>L<t m) a) χ*sequenceCharacterSum b χ := by
  unfold triangularCharacterSum sequenceCharacterSum
  rw [𝓅]
  simp only [𝒯]
  apply 𝒣 rfl
  intro m _
  apply 𝒣 rfl
  intro n _
  by_cases hn:b n=0
  · simp [hn,sequenceMask]
  · have he:=hb n hn
    by_cases ht:L<t m <;> simp [sequenceMask,he,ht] ; ring
theorem triangular_primitive_mean_dyadic (Q M N k L : ℕ) (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (hb : ∀ n,b n≠0→L ≤ n.val ∧ n.val<L+2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖triangularCharacterSum a b t χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q M N*sequenceSize a*sequenceSize b := by
  induction k generalizing L a b with
  | zero =>
    have he (q:Fin Q) (χ : DirichletCharacter ℂ (q.val+1)) :=
      triangularCharacterSum_single a b t χ (fun n hn=>by have h:=hb n hn; simpa using (by omega : n.val=L))
    simp only [he,𝔶,zero_add,one_mul]
    exact (bilinear_primitive_mean_le Q M N _ _).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sequenceMask_size_le _ _) (sieveBilinearConstant_nonneg _ _ _))
        (sequenceSize_nonneg _))
  | succ k ih =>
    let H:=L+2^k
    let p : Fin M→Prop := fun m=>t m ≤ H
    let r : Fin N→Prop := fun n=>n.val<H
    let a₀:=sequenceMask p a
    let a₁:=sequenceMask (fun m=>¬p m) a
    let b₀:=sequenceMask r b
    let b₁:=sequenceMask (fun n=>¬r n) b
    have hb₀ : ∀ n,b₀ n≠0→L ≤ n.val ∧ n.val<L+2^k := by
      intro n hn
      have hn' : b n≠0 ∧ n.val<H := by
        dsimp [b₀,sequenceMask,r] at hn
        split at hn <;> simp_all
      exact ⟨(hb n hn'.1).1,hn'.2⟩
    have hb₁ : ∀ n,b₁ n≠0→H ≤ n.val ∧ n.val<H+2^k := by
      intro n hn
      have hn' : b n≠0 ∧ ¬n.val<H := by
        dsimp [b₁,sequenceMask,r] at hn
        split at hn <;> simp_all
      have h:=hb n hn'.1
      simp only [pow_succ] at h
      dsimp [H]
      omega
    have hsplit := primitiveCharacterMean_mono (Q:=Q)
      (f:=fun _ χ=>‖triangularCharacterSum a b t χ‖)
      (g:=fun _ χ=>‖triangularCharacterSum a₀ b₀ t χ‖+
        ‖sequenceCharacterSum a₁ χ*sequenceCharacterSum b₀ χ‖+
        ‖triangularCharacterSum a₁ b₁ t χ‖) (fun _ χ=>by
          rw [triangularCharacterSum_split a b t χ H]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
    rw [primitiveCharacterMean_add,primitiveCharacterMean_add] at hsplit
    have h0:=ih L a₀ b₀ hb₀
    have h1:=ih H a₁ b₁ hb₁
    have hR:=bilinear_primitive_mean_le Q M N a₁ b₀
    have hpair:=sequenceMask_cauchy p r a b
    have hcross : sequenceSize a₁*sequenceSize b₀ ≤ sequenceSize a*sequenceSize b :=
      mul_le_mul (sequenceMask_size_le _ _) (sequenceMask_size_le _ _)
        (sequenceSize_nonneg _) (sequenceSize_nonneg _)
    have hC:=sieveBilinearConstant_nonneg Q M N
    have hk : 0 ≤ (k:ℝ)+1 := by positivity
    have hp:=mul_le_mul_of_nonneg_left hpair (mul_nonneg hk hC)
    have hc:=mul_le_mul_of_nonneg_left hcross hC
    change sequenceSize a₀*sequenceSize b₀+sequenceSize a₁*sequenceSize b₁ ≤ _ at hpair
    change ((k:ℝ)+1)*sieveBilinearConstant Q M N*
      (sequenceSize a₀*sequenceSize b₀+sequenceSize a₁*sequenceSize b₁) ≤ _ at hp
    push_cast
    nlinarith only [hsplit,h0,h1,hR,hp,hc]
theorem triangular_primitive_mean_le (Q M N k : ℕ) (hk : N ≤ 2^k)
    (a : Fin M→ℂ) (b : Fin N→ℂ) (t : Fin M→ℕ) :
    primitiveCharacterMean Q (fun _ χ=>‖triangularCharacterSum a b t χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q M N*sequenceSize a*sequenceSize b := by
  apply triangular_primitive_mean_dyadic Q M N k 0 a b t
  intro n _
  exact ⟨𝔆 _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
theorem sum_divisorsAntidiagonal_hyperbola (X : ℕ) (F : ℕ→ℕ→ℂ) :
    (∑ n∈𝒠 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
      ∑ d∈𝒠 1 X,∑ m∈𝒠 1 (X/d),F d m := by
  rw [𝕉,𝕉]
  apply 𝕛 (fun x _ => (⟨x.2.1,x.2.2⟩ : (d:ℕ)×ℕ))
  · rintro ⟨n,d,m⟩ hx
    obtain ⟨hn,hdm⟩:=𝒽.mp hx
    obtain ⟨hn1,hnX⟩:=𝒡.mp hn
    obtain ⟨hdm,hn0⟩:=𝒴.mp hdm
    dsimp only at hn1 hnX hdm hn0
    have hd : 0 < d := by
      by_contra hh
      have he : d=0 := by omega
      simp only [he,zero_mul] at hdm
      omega
    have hm : 0 < m := by
      by_contra hh
      have he : m=0 := by omega
      simp only [he,mul_zero] at hdm
      omega
    exact 𝒽.mpr ⟨𝒡.mpr ⟨hd,by nlinarith⟩,
      𝒡.mpr ⟨hm,(𝒾 hd).mpr (by nlinarith)⟩⟩
  · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
    have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
    have hd:d=d':=congrArg Prod.fst hv
    have hm:m=m':=congrArg Prod.snd hv
    have hn: d*m = n := (𝒴.mp (𝒽.mp hx).2).1
    have hn': d'*m' = n' := (𝒴.mp (𝒽.mp hy).2).1
    subst d'; subst m'
    have hnn:n=n':=hn.symm.trans hn'
    cases hnn; rfl
  · rintro ⟨d,m⟩ hy
    obtain ⟨hd,hm⟩:=𝒽.mp hy
    obtain ⟨hd1,hdX⟩:=𝒡.mp hd
    obtain ⟨hm1,hmX⟩:=𝒡.mp hm
    refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
    exact 𝒽.mpr ⟨𝒡.mpr ⟨by nlinarith,
      by have h: m*d ≤ X:=(𝒾 hd1).mp hmX; nlinarith⟩,
      𝒴.mpr ⟨rfl,by positivity⟩⟩
  · intro x _; rfl
noncomputable def arithmeticCharacterSum {q : ℕ} (X : ℕ) (f : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈𝒠 1 X,(f n:ℂ)*χ (n:ZMod q)
theorem arithmeticCharacterSum_convolution {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      ∑ d∈𝒠 1 X,(f d:ℂ)*χ (d:ZMod q)*
        (∑ m∈𝒠 1 (X/d),(g m:ℂ)*χ (m:ZMod q)) := by
  unfold arithmeticCharacterSum
  calc
    _ = ∑ n∈𝒠 1 X,∑ p∈n.divisorsAntidiagonal,
        (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)) := by
      apply 𝒣 rfl
      intro n _
      rw [𝓒]
      push_cast
      rw [𝓅]
      apply 𝒣 rfl
      intro p hp
      have he: p.1*p.2=n := (𝒴.mp hp).1
      rw [←he,𝔈,map_mul]
      ring
    _ = _ := by
      rw [sum_divisorsAntidiagonal_hyperbola X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
      simp only [𝒯,mul_assoc]
theorem arithmeticCharacterSum_add {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f+g) χ=arithmeticCharacterSum X f χ+arithmeticCharacterSum X g χ := by
  simp [arithmeticCharacterSum,Ĺ,add_mul,𝓉]
theorem arithmeticCharacterSum_sub {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f-g) χ=arithmeticCharacterSum X f χ-arithmeticCharacterSum X g χ := by
  unfold arithmeticCharacterSum
  rw [←𝓀]
  apply 𝒣 rfl
  intro n _
  change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
  push_cast
  ring
theorem vaughan_character_identity {q : ℕ} (X U V : ℕ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X 𝒞 χ=
      arithmeticCharacterSum X (arithmeticCutoff U 𝒞) χ+
      arithmeticCharacterSum X (arithmeticCutoff V 𝒜*𝓮) χ-
      arithmeticCharacterSum X (arithmeticCutoff V 𝒜*
        arithmeticCutoff U 𝒞*𝒪) χ+
      arithmeticCharacterSum X ((𝒜-arithmeticCutoff V 𝒜)*
        vaughanSecondCoefficient U) χ := by
  have h:=congrArg (fun f=>arithmeticCharacterSum X f χ) (vaughan_identity U V)
  simpa only [arithmeticCharacterSum_add,arithmeticCharacterSum_sub,vaughanSecondCoefficient,mul_assoc] using h
end LargePrimeGaps
end OAI
-- VaughanBounds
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
theorem sequenceSize_le_of_norm_le {N : ℕ} (a : Fin N→ℂ) {A : ℝ}
    (hA : 0 ≤ A) (ha : ∀ n,‖a n‖ ≤ A) : sequenceSize a ≤ 𝒢 N*A := by
  have hh : sequenceSize a^2 ≤ (N:ℝ)*A^2 := by
    rw [sequenceSize_sq]
    calc
      _ ≤ ∑ _n:Fin N,A^2 := 𝒥 (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
      _ = _ := by simp
  have hs : (𝒢 (N:ℝ))^2=(N:ℝ) := 𝓊 (𝒩 _)
  apply (sq_le_sq₀ (sequenceSize_nonneg _) (mul_nonneg (𝓁 _) hA)).mp
  simpa only [mul_pow,hs] using hh
noncomputable def vaughanFirstSequence (V M : ℕ) : Fin M→ℂ :=
  fun m=>if V < m.val then (𝒜 m.val:ℂ) else 0
noncomputable def vaughanSecondSequence (U N : ℕ) : Fin N→ℂ :=
  fun n=>(vaughanSecondCoefficient U n.val:ℂ)
theorem vaughanFirstSequence_norm_le (V M : ℕ) (m : Fin M) :
    ‖vaughanFirstSequence V M m‖ ≤ 1 := by
  unfold vaughanFirstSequence
  split_ifs
  · rw [Complex.norm_intCast]
    exact_mod_cast (𝒹 (n:=m.val))
  · simp
theorem vaughanFirstSequence_size_le (V M : ℕ) :
    sequenceSize (vaughanFirstSequence V M) ≤ 𝒢 M := by
  simpa only [mul_one] using sequenceSize_le_of_norm_le (vaughanFirstSequence V M)
    zero_le_one (vaughanFirstSequence_norm_le V M)
theorem vaughanSecondSequence_norm_le (U N : ℕ) (n : Fin N) :
    ‖vaughanSecondSequence U N n‖ ≤ 𝒝 N := by
  rw [vaughanSecondSequence,𝒱,𝒧,
    abs_of_nonneg (vaughanSecondCoefficient_nonneg _ _)]
  exact (vaughanSecondCoefficient_le_log _ _).trans (log_nat_monotone n.isLt.le)
theorem vaughanSecondSequence_size_le (U N : ℕ) :
    sequenceSize (vaughanSecondSequence U N) ≤ 𝒢 N*𝒝 N := by
  apply sequenceSize_le_of_norm_le _ _ (vaughanSecondSequence_norm_le U N)
  simpa using log_nat_monotone (𝔆 N)
theorem vaughan_typeII_block_mean (Q X U V M N k : ℕ) (hk : N ≤ 2^k)
    (p : Fin M→Prop) (r : Fin N→Prop) :
    primitiveCharacterMean Q (fun _ χ=>‖triangularCharacterSum
      (sequenceMask p (vaughanFirstSequence V M))
      (sequenceMask r (vaughanSecondSequence U N)) (fun m=>X/m.val+1) χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q M N*𝒢 M*(𝒢 N*𝒝 N) := by
  have h:=triangular_primitive_mean_le Q M N k hk
    (sequenceMask p (vaughanFirstSequence V M))
    (sequenceMask r (vaughanSecondSequence U N)) (fun m=>X/m.val+1)
  apply h.trans
  have hC : 0 ≤ ((k:ℝ)+1)*sieveBilinearConstant Q M N :=
    mul_nonneg (by positivity) (sieveBilinearConstant_nonneg _ _ _)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left
      ((sequenceMask_size_le _ _).trans (vaughanFirstSequence_size_le _ _)) hC
  · exact (sequenceMask_size_le _ _).trans (vaughanSecondSequence_size_le _ _)
  · exact sequenceSize_nonneg _
  · exact mul_nonneg hC (𝓁 _)
theorem sum_Icc_one_eq_range_of_zero {E : Type*} [AddCommMonoid E]
    (F : ℕ→E) (hF : F 0=0) (N : ℕ) :
    (∑ n∈𝒠 1 N,F n)=∑ n∈𝒦 (N+1),F n := by
  apply 𝕮
  · intro n hn
    have h:=𝒡.mp hn
    exact 𝒰.mpr (by omega)
  · intro n hn hn'
    have h:=𝒰.mp hn
    have hh:¬(1 ≤ n ∧ n ≤ N):=by simpa using hn'
    have he:n=0:=by omega
    simpa [he] using hF
theorem sum_range_filter_prefix {E : Type*} [AddCommMonoid E]
    (F : ℕ→E) {N K : ℕ} (hK : K ≤ N) :
    (∑ n∈𝒦 (N+1),if n<K+1 then F n else 0)=
      ∑ n∈𝒦 (K+1),F n := by
  rw [←𝒼]
  congr 1
  ext n
  simp only [𝒤,𝒰]
  omega
theorem arithmeticCharacterSum_convolution_triangular {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      triangularCharacterSum (fun m:Fin (X+1)=>(f m.val:ℂ))
        (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ := by
  rw [arithmeticCharacterSum_convolution]
  rw [sum_Icc_one_eq_range_of_zero (fun d=>(f d:ℂ)*χ (d:ZMod q)*
    (∑ m∈𝒠 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
  have he : triangularCharacterSum (fun m:Fin (X+1)=>(f m.val:ℂ))
      (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
      ∑ m∈𝒦 (X+1),∑ n∈𝒦 (X+1),
        if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0 := by
    unfold triangularCharacterSum
    trans ∑ m:Fin (X+1),∑ n∈𝒦 (X+1),
      if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
    · apply 𝒣 rfl
      intro m _
      exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>
        if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
    · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈𝒦 (X+1),
        if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
  rw [he]
  apply 𝒣 rfl
  intro m _
  rw [sum_Icc_one_eq_range_of_zero (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
  rw [←sum_range_filter_prefix (fun n=>(g n:ℂ)*χ (n:ZMod q)) (𝔄 X m)]
  rw [𝒯]
  apply 𝒣 rfl
  intro n _
  split_ifs <;> ring
theorem vaughan_typeII_exact {q : ℕ} (X U V : ℕ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((𝒜-arithmeticCutoff V 𝒜)*
        vaughanSecondCoefficient U) χ=
      triangularCharacterSum (vaughanFirstSequence V (X+1))
        (vaughanSecondSequence U (X+1)) (fun m=>X/m.val+1) χ := by
  rw [arithmeticCharacterSum_convolution_triangular]
  congr 1
  funext m
  change (((𝒜 m.val:ℝ)-
    (if m.val ≤ V then (𝒜 m.val:ℝ) else 0):ℝ):ℂ)=_
  by_cases hm:m.val ≤ V
  · simp [vaughanFirstSequence,hm,not_lt_of_ge hm]
  · simp [vaughanFirstSequence,hm,lt_of_not_ge hm]
noncomputable def arithmeticL1 (X : ℕ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ n∈𝒠 1 X,|f n|
theorem arithmeticCharacterSum_le_l1 {q : ℕ} (X : ℕ)
    (f : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    ‖arithmeticCharacterSum X f χ‖ ≤ arithmeticL1 X f := by
  apply (norm_sum_le _ _).trans
  apply 𝒥
  intro n _
  rw [norm_mul,𝒱,𝒧]
  exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
theorem arithmeticL1_cutoff_le (X D : ℕ) (f : ArithmeticFunction ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ n∈𝒠 1 D,|f n| ≤ A) :
    arithmeticL1 X (arithmeticCutoff D f) ≤ (D:ℝ)*A := by
  have he : arithmeticL1 X (arithmeticCutoff D f)=
      ∑ n∈(𝒠 1 X).filter (fun n=>n ≤ D),|f n| := by
    simp only [arithmeticL1,arithmeticCutoff_apply,𝒼]
    apply 𝒣 rfl
    intro n _
    split_ifs <;> simp
  rw [he]
  have hs : (𝒠 1 X).filter (fun n=>n ≤ D) ⊆ 𝒠 1 D := by
    intro n hn
    obtain ⟨hn,hnD⟩:=𝒤.mp hn
    exact 𝒡.mpr ⟨(𝒡.mp hn).1,hnD⟩
  calc
    _ ≤ ∑ _n∈(𝒠 1 X).filter (fun n=>n ≤ D),A := 𝒥 (fun n hn=>hf n (hs hn))
    _ = (((𝒠 1 X).filter (fun n=>n ≤ D)).card:ℝ)*A := by simp
    _ ≤ (D:ℝ)*A := by
      apply mul_le_mul_of_nonneg_right _ hA
      exact_mod_cast (by simpa using 𝔾 hs)
theorem arithmeticCharacterSum_log_convolution_bound {q : ℕ} (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X : ℕ) (f : ArithmeticFunction ℝ) :
    ‖arithmeticCharacterSum X (f*𝓮) χ‖ ≤
      arithmeticL1 X f*(2*𝒝 (X+1:ℕ)*(𝒢 q*(harmonic q:ℝ))) := by
  rw [arithmeticCharacterSum_convolution]
  have he (d : ℕ) : (∑ n∈𝒠 1 (X/d),
      (𝓮 n:ℂ)*χ (n:ZMod q))=
      ∑ n∈𝒦 (X/d+1),(𝒝 n:ℂ)*χ (n:ZMod q) := by
    exact sum_Icc_one_eq_range_of_zero _ (by simp) _
  simp only [he]
  have h:=primitive_typeI_log_bound hq hχ X X (fun d=>(f d:ℂ))
  simpa only [arithmeticL1,𝒱,𝒧] using h
theorem arithmeticCharacterSum_zeta_convolution_bound {q : ℕ} (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X : ℕ) (f : ArithmeticFunction ℝ) :
    ‖arithmeticCharacterSum X (f*(𝒪:ArithmeticFunction ℝ)) χ‖ ≤
      arithmeticL1 X f*(𝒢 q*(harmonic q:ℝ)) := by
  rw [arithmeticCharacterSum_convolution]
  have he (d : ℕ) : (∑ n∈𝒠 1 (X/d),
      ((𝒪:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
      ∑ n∈𝒦 (X/d+1),χ (n:ZMod q) := by
    trans ∑ n∈𝒠 1 (X/d),χ (n:ZMod q)
    · apply 𝒣 rfl
      intro n hn
      have hn0:n≠0:=by have h:=(𝒡.mp hn).1; omega
      simp [Ĳ,𝕐 hn0]
    · exact sum_Icc_one_eq_range_of_zero _ (by simpa using χ.map_zero' (by omega)) _
  simp only [he]
  have h:=primitive_typeI_bound hq hχ X X (fun d=>(f d:ℂ))
  simpa only [arithmeticL1,𝒱,𝒧] using h
theorem arithmeticCutoff_mul_support (U V n : ℕ) (f g : ArithmeticFunction ℝ)
    (hn : U*V < n) : (arithmeticCutoff U f*arithmeticCutoff V g) n=0 := by
  rw [𝓒]
  apply 𝓻
  intro p hp
  have he:p.1*p.2=n:=(𝒴.mp hp).1
  by_cases h1:p.1 ≤ U
  · by_cases h2:p.2 ≤ V
    · have h:=𝔮 h1 h2
      omega
    · simp [arithmeticCutoff_apply,h2]
  · simp [arithmeticCutoff_apply,h1]
theorem vaughanShortCoefficient_abs_le (U V n : ℕ) :
    |(arithmeticCutoff V (𝒜:ArithmeticFunction ℝ)*
      arithmeticCutoff U 𝒞) n| ≤ 𝒝 n := by
  rw [𝓒]
  calc
    _ ≤ ∑ p∈n.divisorsAntidiagonal,
        |arithmeticCutoff V (𝒜:ArithmeticFunction ℝ) p.1*
          arithmeticCutoff U 𝒞 p.2| := 𝓗 _ _
    _ ≤ ∑ p∈n.divisorsAntidiagonal,𝒞 p.2 := by
      apply 𝒥
      intro p _
      rw [abs_mul]
      have hm: |arithmeticCutoff V (𝒜:ArithmeticFunction ℝ) p.1| ≤ 1 := by
        rw [arithmeticCutoff_apply]
        split_ifs
        · rw [𝕓]
          exact_mod_cast (𝒹 (n:=p.1))
        · simp
      have hl: |arithmeticCutoff U 𝒞 p.2| ≤ 𝒞 p.2 := by
        rw [arithmeticCutoff_apply]
        split_ifs
        · exact (abs_of_nonneg 𝒸).le
        · simp
      exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>𝒞 d), 𝔗]
theorem arithmeticCutoff_eq_of_support (D : ℕ) (f : ArithmeticFunction ℝ)
    (hf : ∀ n,D<n→f n=0) : arithmeticCutoff D f=f := by
  ext n
  by_cases hn:n ≤ D
  · simp [arithmeticCutoff_apply,hn]
  · simp [arithmeticCutoff_apply,hn,hf n (lt_of_not_ge hn)]
theorem vonMangoldt_cutoff_l1 (X U : ℕ) :
    arithmeticL1 X (arithmeticCutoff U 𝒞) ≤ (U:ℝ)*𝒝 U := by
  apply arithmeticL1_cutoff_le
  · simpa using log_nat_monotone (𝔆 U)
  · intro n hn
    rw [abs_of_nonneg 𝒸]
    exact 𝕆.trans (log_nat_monotone (𝒡.mp hn).2)
theorem moebius_cutoff_l1 (X V : ℕ) :
    arithmeticL1 X (arithmeticCutoff V (𝒜:ArithmeticFunction ℝ)) ≤ V := by
  have h:=arithmeticL1_cutoff_le X V (𝒜:ArithmeticFunction ℝ)
    zero_le_one (fun n _=>by
      rw [𝕓]
      exact_mod_cast (𝒹 (n:=n)))
  simpa only [mul_one] using h
theorem vaughanShortCoefficient_l1 (X U V : ℕ) :
    arithmeticL1 X (arithmeticCutoff V (𝒜:ArithmeticFunction ℝ)*
      arithmeticCutoff U 𝒞) ≤ (V*U:ℕ)*𝒝 (V*U:ℕ) := by
  let f:=arithmeticCutoff V (𝒜:ArithmeticFunction ℝ)*
    arithmeticCutoff U 𝒞
  have he : arithmeticCutoff (V*U) f=f :=
    arithmeticCutoff_eq_of_support _ _ (fun n hn=>arithmeticCutoff_mul_support V U n _ _ hn)
  change arithmeticL1 X f ≤ _
  rw [←he]
  apply arithmeticL1_cutoff_le
  · simpa using log_nat_monotone (𝔆 (V*U))
  · intro n hn
    exact (vaughanShortCoefficient_abs_le U V n).trans (log_nat_monotone (𝒡.mp hn).2)
theorem primitive_vaughan_bound {q : ℕ} (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X U V : ℕ) :
    ‖arithmeticCharacterSum X 𝒞 χ‖ ≤
      (U:ℝ)*𝒝 U+
      (V:ℝ)*(2*𝒝 (X+1:ℕ)*(𝒢 q*(harmonic q:ℝ)))+
      ((V*U:ℕ)*𝒝 (V*U:ℕ))*(𝒢 q*(harmonic q:ℝ))+
      ‖triangularCharacterSum (vaughanFirstSequence V (X+1))
        (vaughanSecondSequence U (X+1)) (fun m=>X/m.val+1) χ‖ := by
  have hH : 0 ≤ (harmonic q:ℝ) := by exact_mod_cast (harmonic_pos (by omega : q≠0)).le
  have hK : 0 ≤ 𝒢 q*(harmonic q:ℝ) := mul_nonneg (𝓁 _) hH
  have hL : 0 ≤ (2:ℝ)*𝒝 (X+1:ℕ)*(𝒢 q*(harmonic q:ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) (𝓂 (by exact_mod_cast (show 1 ≤ X+1 by omega)))) hK
  have h0 := (arithmeticCharacterSum_le_l1 X (arithmeticCutoff U 𝒞) χ).trans
    (vonMangoldt_cutoff_l1 X U)
  have h1 := (arithmeticCharacterSum_log_convolution_bound hq hχ X
    (arithmeticCutoff V (𝒜:ArithmeticFunction ℝ))).trans
      (mul_le_mul_of_nonneg_right (moebius_cutoff_l1 X V) hL)
  have h2 := (arithmeticCharacterSum_zeta_convolution_bound hq hχ X
    (arithmeticCutoff V (𝒜:ArithmeticFunction ℝ)*
      arithmeticCutoff U 𝒞)).trans
      (mul_le_mul_of_nonneg_right (vaughanShortCoefficient_l1 X U V) hK)
  rw [vaughan_character_identity,vaughan_typeII_exact]
  apply le_trans (norm_add_le _ _)
  apply add_le_add _ le_rfl
  apply le_trans (norm_sub_le _ _)
  apply add_le_add _ h2
  exact (norm_add_le _ _).trans (add_le_add h0 h1)
noncomputable def hyperbolaBlock {q : ℕ} (X D E : ℕ)
    (a b : ℕ→ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m∈𝓘 D E,a m*χ (m:ZMod q)*
    (∑ n∈𝒦 (X/m+1),b n*χ (n:ZMod q))
theorem hyperbolaBlock_eq_triangle {q : ℕ} (X D E : ℕ) (hD : 0 < D)
    (a b : ℕ→ℂ) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X D E a b χ=
      triangularCharacterSum (sequenceMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
        (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ := by
  classical
  have hf : (𝒦 E).filter (fun m=>D ≤ m)=𝓘 D E := by
    ext m
    simp only [𝒤,𝒰,𝓈]
    omega
  have he : triangularCharacterSum
      (sequenceMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
      (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
      ∑ m∈𝒦 E,∑ n∈𝒦 (X/D+1),
        if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0 := by
    unfold triangularCharacterSum sequenceMask
    trans ∑ m:Fin E,∑ n∈𝒦 (X/D+1),
      if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
    · apply 𝒣 rfl
      intro m _
      by_cases hm:D ≤ m.val <;>
        simpa only [hm,ite_true,ite_false] using
          (Fin.sum_univ_eq_sum_range (fun n:ℕ=>
            if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
    · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈𝒦 (X/D+1),
        if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
  rw [he]
  unfold hyperbolaBlock
  rw [←hf,𝒼]
  apply 𝒣 rfl
  intro m _
  by_cases hm:D ≤ m
  · simp only [hm,ite_true]
    rw [←sum_range_filter_prefix (fun n=>b n*χ (n:ZMod q)) (𝕪 hm hD)]
    rw [𝒯]
    apply 𝒣 rfl
    intro n _
    split_ifs <;> ring
  · simp [hm]
theorem sum_Ico_one_pow_two {A : Type*} [AddCommMonoid A] (F : ℕ→A) (k : ℕ) :
    (∑ m∈𝓘 1 (2^k),F m)=
      ∑ j∈𝒦 k,∑ m∈𝓘 (2^j) (2^(j+1)),F m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [𝔖,←ih,Finset.sum_Ico_consecutive]
    · exact one_le_pow₀ (by omega)
    · exact pow_le_pow_right₀ (by omega) (𝕢 k)
theorem vaughan_hyperbolaBlock_mean (Q X U V D E k : ℕ) (hD : 0 < D)
    (hk : X/D+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖hyperbolaBlock X D E
      (fun m=>if V < m then (𝒜 m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q E (X/D+1)*𝒢 E*
        (𝒢 ((X/D+1:ℕ):ℝ)*𝒝 ((X/D+1:ℕ):ℝ)) := by
  have h:=vaughan_typeII_block_mean Q X U V E (X/D+1) k hk
    (fun m=>D ≤ m.val) (fun _=>True)
  have hr : sequenceMask (fun _ : Fin (X/D+1)=>True)
      (vaughanSecondSequence U (X/D+1))=vaughanSecondSequence U (X/D+1) := by
    funext n
    simp [sequenceMask]
  rw [hr] at h
  have he : (fun (_q : Fin Q) (χ : DirichletCharacter ℂ (_q.val+1))=>‖hyperbolaBlock X D E
      (fun m=>if V < m then (𝒜 m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ‖)=
      (fun (_q : Fin Q) (χ : DirichletCharacter ℂ (_q.val+1))=>‖triangularCharacterSum
        (sequenceMask (fun m:Fin E=>D ≤ m.val) (vaughanFirstSequence V E))
        (vaughanSecondSequence U (X/D+1)) (fun m=>X/m.val+1) χ‖) := by
    funext q χ
    rw [hyperbolaBlock_eq_triangle X D E hD]
    rfl
  rw [he]
  exact h
theorem hyperbolaBlock_extend {q : ℕ} (X E : ℕ) (hE : X+1 ≤ E)
    (a b : ℕ→ℂ) (hb : b 0=0) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X 1 (X+1) a b χ=hyperbolaBlock X 1 E a b χ := by
  unfold hyperbolaBlock
  apply 𝕮
  · intro m hm
    exact 𝓈.mpr ⟨(𝓈.mp hm).1,
      ((𝓈.mp hm).2).trans_le hE⟩
  · intro m hm hm'
    have hx : X < m := by
      have h:=𝓈.mp hm
      have hh : ¬(1 ≤ m ∧ m < X+1) := by simpa only [𝓈] using hm'
      omega
    simp [ľ hx,hb]
theorem arithmeticCharacterSum_convolution_dyadic {q : ℕ} (X k : ℕ)
    (hk : X+1 ≤ 2^k) (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      ∑ j∈𝒦 k,hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ := by
  rw [arithmeticCharacterSum_convolution]
  have he : (∑ m∈𝒠 1 X,(f m:ℂ)*χ (m:ZMod q)*
      ∑ n∈𝒠 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
      hyperbolaBlock X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ := by
    unfold hyperbolaBlock
    rw [show 𝓘 1 (X+1)=𝒠 1 X by ext m; simp]
    apply 𝒣 rfl
    intro m _
    rw [sum_Icc_one_eq_range_of_zero (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
  rw [he,hyperbolaBlock_extend X (2^k) hk _ _ (by simp)]
  exact sum_Ico_one_pow_two _ k
theorem vaughan_typeII_dyadic {q : ℕ} (X U V k : ℕ) (hk : X+1 ≤ 2^k)
    (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((𝒜-arithmeticCutoff V 𝒜)*
        vaughanSecondCoefficient U) χ=
      ∑ j∈𝒦 k,hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>if V < m then (𝒜 m:ℂ) else 0)
        (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ := by
  rw [arithmeticCharacterSum_convolution_dyadic X k hk]
  have hf : (fun m=>(((𝒜-
        arithmeticCutoff V 𝒜):ArithmeticFunction ℝ) m:ℂ))=
      (fun m=>if V < m then (𝒜 m:ℂ) else 0) := by
    funext m
    change (((𝒜 m:ℝ)-
      (if m ≤ V then (𝒜 m:ℝ) else 0):ℝ):ℂ)=_
    by_cases hm:m ≤ V
    · simp [hm,not_lt_of_ge hm]
    · simp [hm,lt_of_not_ge hm]
  rw [hf]
end LargePrimeGaps
end OAI
-- DyadicMeans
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
theorem primitiveCharacterMean_sum {ι : Type*} (Q : ℕ) (s : Finset ι)
    (f : ι→(q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    primitiveCharacterMean Q (fun q χ=>∑ i∈s,f i q χ)=
      ∑ i∈s,primitiveCharacterMean Q (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [primitiveCharacterMean]
  | cons a s ha ih =>
    simp only [Finset.sum_cons,primitiveCharacterMean_add,ih]
theorem vaughan_hyperbolaBlock_zero_left {q : ℕ} (X U V D E : ℕ)
    (hE : E ≤ V+1) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X D E
      (fun m=>if V < m then (𝒜 m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ=0 := by
  apply 𝓻
  intro m hm
  have h:=𝓈.mp hm
  have hn:¬V < m:=by omega
  simp [hn]
theorem vaughan_hyperbolaBlock_zero_right {q : ℕ} (X U V D E : ℕ)
    (hD : 0 < D) (hU : X/D ≤ U) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X D E
      (fun m=>if V < m then (𝒜 m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ=0 := by
  apply 𝓻
  intro m hm
  have hmD: D ≤ m:=(𝓈.mp hm).1
  have hnU:X/m ≤ U:=(𝕪 hmD hD).trans hU
  have hz:(∑ n∈𝒦 (X/m+1),(vaughanSecondCoefficient U n:ℂ)*χ (n:ZMod q))=0 := by
    apply 𝓻
    intro n hn
    have hnle:n ≤ U:=by have h:=𝒰.mp hn; omega
    simp [vaughanSecondCoefficient_zero_of_le hnle]
  rw [hz,mul_zero]
theorem vaughan_typeII_active_dyadic {q : ℕ} (X U V k : ℕ) (hk : X+1 ≤ 2^k)
    (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((𝒜-arithmeticCutoff V 𝒜)*
        vaughanSecondCoefficient U) χ=
      ∑ j∈(𝒦 k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
        hyperbolaBlock X (2^j) (2^(j+1))
          (fun m=>if V < m then (𝒜 m:ℂ) else 0)
          (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ := by
  rw [vaughan_typeII_dyadic X U V k hk]
  symm
  apply 𝕮 (𝕞 _ _)
  intro j hj hj'
  have hneg:¬(V+1 < 2^(j+1) ∧ U < X/2^j) := by
    simpa only [𝒤,hj,true_and] using hj'
  by_cases hl:V+1 < 2^(j+1)
  · exact vaughan_hyperbolaBlock_zero_right X U V (2^j) (2^(j+1))
      (pow_pos (by omega) _) (by omega) χ
  · exact vaughan_hyperbolaBlock_zero_left X U V (2^j) (2^(j+1)) (by omega) χ
theorem vaughan_typeII_active_mean (Q X U V k : ℕ) (hk : X+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖arithmeticCharacterSum X
      ((𝒜-arithmeticCutoff V 𝒜)*
        vaughanSecondCoefficient U) χ‖) ≤
      ∑ j∈(𝒦 k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
        ((k:ℝ)+1)*sieveBilinearConstant Q (2^(j+1)) (X/2^j+1)* 𝒢 ((2^(j+1):ℕ):ℝ)*
            (𝒢 ((X/2^j+1:ℕ):ℝ)*𝒝 ((X/2^j+1:ℕ):ℝ)) := by
  have h:=primitiveCharacterMean_mono (Q:=Q)
    (f:=fun _ χ=>‖arithmeticCharacterSum X
      ((𝒜-arithmeticCutoff V 𝒜)*
        vaughanSecondCoefficient U) χ‖)
    (g:=fun _ χ=>∑ j∈(𝒦 k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
      ‖hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>if V < m then (𝒜 m:ℂ) else 0)
        (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ‖) (fun _ χ=>by
          rw [vaughan_typeII_active_dyadic X U V k hk]
          exact norm_sum_le _ _)
  rw [primitiveCharacterMean_sum] at h
  apply h.trans
  apply 𝒥
  intro j _
  exact vaughan_hyperbolaBlock_mean Q X U V (2^j) (2^(j+1)) k
    (pow_pos (by omega) _) ((𝔺 (𝔄 _ _) 1).trans hk)
theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    𝒢 (a+b) ≤ 𝒢 a+𝒢 b := by
  apply (sq_le_sq₀ (𝓁 _) (add_nonneg (𝓁 _) (𝓁 _))).mp
  rw [𝓊 (add_nonneg ha hb)]
  nlinarith [𝓊 ha,𝓊 hb,𝓁 a,𝓁 b]
theorem sqrt_bilinear_expansion {m n z : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hz : 0 ≤ z) :
    (𝒢 (m+z)*𝒢 (n+z))*𝒢 m*𝒢 n ≤
      m*n+𝒢 z*(m*𝒢 n+n*𝒢 m)+z*𝒢 m*𝒢 n := by
  have h:=mul_le_mul (sqrt_add_le_sqrt_add_sqrt hm hz) (sqrt_add_le_sqrt_add_sqrt hn hz)
    (𝓁 _) (by positivity : 0 ≤ 𝒢 m+𝒢 z)
  calc
    _ ≤ ((𝒢 m+𝒢 z)*(𝒢 n+𝒢 z))*𝒢 m*𝒢 n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (𝓁 _)) (𝓁 _)
    _ = (𝒢 m)^2*(𝒢 n)^2+ 𝒢 z*((𝒢 m)^2*𝒢 n+(𝒢 n)^2*𝒢 m)+
        (𝒢 z)^2*𝒢 m*𝒢 n := by ring
    _ = _ := by rw [𝓊 hm,𝓊 hn,𝓊 hz]
theorem sqrt_product_le_twice {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hab : a*b ≤ 4*x) :
    𝒢 a*𝒢 b ≤ 2*𝒢 x := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,𝓊 ha,𝓊 hb,𝓊 hx]
  norm_num
  exact hab
theorem sqrt_bilinear_hyperbolic_bound {m n x t z : ℝ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hx : 0 ≤ x) (ht : 0 < t) (hz : 0 ≤ z)
    (hmn : m*n ≤ 4*x) (hmt : m*t ≤ 4*x) (hnt : n*t ≤ 4*x) :
    (𝒢 (m+z)*𝒢 (n+z))*𝒢 m*𝒢 n ≤
      4*x+𝒢 z*(8*x/𝒢 t)+z*(2*𝒢 x) := by
  have hmn' := sqrt_product_le_twice hm hn hx hmn
  have hmt' := sqrt_product_le_twice hm ht.le hx hmt
  have hnt' := sqrt_product_le_twice hn ht.le hx hnt
  have hcross : (m*𝒢 n+n*𝒢 m)*𝒢 t ≤ 8*x := by
    calc
      _ = (𝒢 m*𝒢 n)*
          (𝒢 m*𝒢 t+𝒢 n*𝒢 t) := by
        calc
          _ = ((𝒢 m)^2*𝒢 n+(𝒢 n)^2*𝒢 m)*𝒢 t := by
            rw [𝓊 hm,𝓊 hn]
          _ = _ := by ring
      _ ≤ (2*𝒢 x)*(4*𝒢 x) :=
        mul_le_mul hmn' (by linarith) (by positivity) (by positivity)
      _ = _ := by nlinarith [𝓊 hx]
  have hc : m*𝒢 n+n*𝒢 m ≤ 8*x/𝒢 t :=
    (le_div_iff₀ (ņ.mpr ht)).mpr hcross
  apply (sqrt_bilinear_expansion hm hn hz).trans
  simpa only [mul_assoc] using
    (add_le_add (add_le_add hmn (mul_le_mul_of_nonneg_left hc (𝓁 _)))
      (mul_le_mul_of_nonneg_left hmn' hz))
theorem vaughan_active_dimensions (X T j : ℕ)
    (hleft : T+1 < 2^(j+1)) (hright : T < X/2^j) :
    (2^(j+1))*(X/2^j+1) ≤ 4*X ∧
    (2^(j+1))*(T+1) ≤ 4*X ∧ (X/2^j+1)*(T+1) ≤ 4*X := by
  have hD : 0 < 2^j := pow_pos (by omega) _
  have hprod : (T+1)*2^j ≤ X := (𝒾 hD).mp (by omega)
  have hX : 2^j ≤ X := by nlinarith
  have hdiv := Nat.div_mul_le_self X (2^j)
  have hpow : 2^(j+1)=2*2^j := by rw [pow_succ]; omega
  have harea : (2^(j+1))*(X/2^j+1) ≤ 4*X := by rw [hpow]; nlinarith
  refine ⟨harea,?_,?_⟩
  · rw [hpow]
    nlinarith
  · exact (Nat.mul_le_mul_left (X/2^j+1) hleft.le).trans (by simpa only [Nat.mul_comm] using harea)
noncomputable def vaughanBilinearBound (Q X T : ℕ) : ℝ :=
  let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
  4*(X:ℝ)+𝒢 z*(8*(X:ℝ)/𝒢 (T+1:ℕ))+z*(2*𝒢 X)
theorem harmonic_real_nonneg (n : ℕ) : 0 ≤ (harmonic n:ℝ) := by
  by_cases hn:n=0
  · simp [hn]
  · exact_mod_cast (harmonic_pos hn).le
theorem vaughanBilinearBound_nonneg (Q X T : ℕ) : 0 ≤ vaughanBilinearBound Q X T := by
  have hh:=harmonic_real_nonneg (Q^2)
  unfold vaughanBilinearBound
  positivity
theorem vaughan_active_bilinear_bound (Q X T j : ℕ)
    (hleft : T+1 < 2^(j+1)) (hright : T < X/2^j) :
    sieveBilinearConstant Q (2^(j+1)) (X/2^j+1)* 𝒢 ((2^(j+1):ℕ):ℝ)*𝒢 ((X/2^j+1:ℕ):ℝ) ≤
        vaughanBilinearBound Q X T := by
  obtain ⟨hmn,hmt,hnt⟩:=vaughan_active_dimensions X T j hleft hright
  apply sqrt_bilinear_hyperbolic_bound (𝒩 _) (𝒩 _)
    (𝒩 _) (by positivity) (mul_nonneg (sq_nonneg _) (harmonic_real_nonneg _))
  · exact_mod_cast hmn
  · exact_mod_cast hmt
  · exact_mod_cast hnt
theorem vaughan_typeII_equal_cutoff_mean (Q X T k : ℕ) (hk : X+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖arithmeticCharacterSum X
      ((𝒜-arithmeticCutoff T 𝒜)*
        vaughanSecondCoefficient T) χ‖) ≤
      (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*𝒝 (X+1:ℕ) := by
  apply (vaughan_typeII_active_mean Q X T T k hk).trans
  let K:=((k:ℝ)+1)*vaughanBilinearBound Q X T*𝒝 (X+1:ℕ)
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))
      (𝓂 (by exact_mod_cast (show 1 ≤ X+1 by omega)))
  apply le_trans (b:=∑ _j∈(𝒦 k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j),K)
  · apply 𝒥
    intro j hj
    obtain ⟨hl,hr⟩ := (𝒤.mp hj).2
    have hb:=vaughan_active_bilinear_bound Q X T j hl hr
    have hlog : 𝒝 ((X/2^j+1:ℕ):ℝ) ≤ 𝒝 (X+1:ℕ) :=
      log_nat_monotone (𝔺 (𝔄 _ _) 1)
    have hlog0 : 0 ≤ 𝒝 ((X/2^j+1:ℕ):ℝ) := 𝓂 (by exact_mod_cast (show 1 ≤ X/2^j+1 by omega))
    calc
      _ = ((k:ℝ)+1)*(sieveBilinearConstant Q (2^(j+1)) (X/2^j+1)* 𝒢 ((2^(j+1):ℕ):ℝ)*𝒢 ((X/2^j+1:ℕ):ℝ))* 𝒝 ((X/2^j+1:ℕ):ℝ) := by ring
      _ ≤ K := mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hlog hlog0
        (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))
  · rw [𝕎,nsmul_eq_mul]
    have hc : (((𝒦 k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j)).card:ℝ) ≤ k := by
      exact_mod_cast (𝖘 (𝒦 k) _).trans_eq (Ę k)
    exact (mul_le_mul_of_nonneg_right hc hK).trans_eq (by dsimp [K]; ring)
theorem primitiveCharacterMean_mono_primitive {Q : ℕ}
    {f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ}
    (h : ∀ q χ,χ.IsPrimitive→f q χ ≤ g q χ) :
    primitiveCharacterMean Q f ≤ primitiveCharacterMean Q g := by
  apply 𝒥
  intro q _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply 𝒥
  intro χ hχ
  exact h q χ (𝒤.mp hχ).2
theorem primitiveCharacterMean_constant_le (Q : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    primitiveCharacterMean Q (fun _ _=>A) ≤ (Q:ℝ)^2*A := by
  classical
  calc
    _ ≤ ∑ _q:Fin Q,(Q:ℝ)*A := by
      apply 𝒥
      intro q _
      let d:=q.val+1
      have hd:0 < d:=by dsimp [d]; omega
      let : NeZero d:=⟨by omega⟩
      have hphi:0 < (d.totient:ℝ):=by exact_mod_cast 𝓔.mpr hd
      have hcard:𝖍 (DirichletCharacter ℂ d)=d.totient := by
        simpa only [𝕒] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
      have hnum:(((𝓄 : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive).card:ℝ) ≤ d.totient := by
        exact_mod_cast (𝖘 (𝓄 : Finset (DirichletCharacter ℂ d)) _).trans_eq
          (by rw [ġ,hcard])
      change (d:ℝ)/d.totient*(∑ _χ∈(𝓄 : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive,A) ≤ _
      rw [𝕎,nsmul_eq_mul]
      calc
        _ ≤ (d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnum hA) (by positivity)
        _ = (d:ℝ)*A := by field_simp
        _ ≤ (Q:ℝ)*A := mul_le_mul_of_nonneg_right (by exact_mod_cast (show d ≤ Q by dsimp [d]; omega)) hA
    _ = _ := by simp; ring
noncomputable def vaughanShortBound (Q X T : ℕ) : ℝ :=
  let K:=𝒢 Q*(1+𝒝 Q)
  (T:ℝ)*𝒝 T+(T:ℝ)*(2*𝒝 (X+1:ℕ)*K)+
    ((T*T:ℕ)*𝒝 (T*T:ℕ))*K
theorem log_nat_nonneg (n : ℕ) : 0 ≤ 𝒝 (n:ℝ) := by
  simpa using log_nat_monotone (𝔆 n)
theorem vaughanShortBound_nonneg (Q X T : ℕ) : 0 ≤ vaughanShortBound Q X T := by
  have hQ:=log_nat_nonneg Q
  have hT:=log_nat_nonneg T
  have hX:=log_nat_nonneg (X+1)
  have hTT:=log_nat_nonneg (T*T)
  unfold vaughanShortBound
  positivity
theorem polya_constant_le {q Q : ℕ} (hqQ : q ≤ Q) :
    𝒢 q*(harmonic q:ℝ) ≤ 𝒢 Q*(1+𝒝 Q) := by
  apply mul_le_mul (𝓲 (by exact_mod_cast hqQ))
    ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (log_nat_monotone hqQ)))
    (harmonic_real_nonneg _) (𝓁 _)
theorem primitive_vaughan_bound_uniform {q Q : ℕ} (hq : 1 < q) (hqQ : q ≤ Q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X T : ℕ) :
    ‖arithmeticCharacterSum X 𝒞 χ‖ ≤
      vaughanShortBound Q X T+
      ‖arithmeticCharacterSum X
        ((𝒜-arithmeticCutoff T 𝒜)*
          vaughanSecondCoefficient T) χ‖ := by
  rw [vaughan_typeII_exact]
  apply (primitive_vaughan_bound hq hχ X T T).trans
  apply add_le_add_left
  unfold vaughanShortBound
  apply add_le_add
  · apply add_le_add_right
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (polya_constant_le hqQ)
      (mul_nonneg (by norm_num) (log_nat_nonneg _))) (𝒩 _)
  · exact mul_le_mul_of_nonneg_left (polya_constant_le hqQ)
      (mul_nonneg (𝒩 _) (log_nat_nonneg _))
theorem finite_vaughan_primitive_mean (Q X T k : ℕ) (hk : X+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun q χ=>if 1 < q.val+1 then
      ‖arithmeticCharacterSum X 𝒞 χ‖ else 0) ≤
      (Q:ℝ)^2*vaughanShortBound Q X T+
        (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*𝒝 (X+1:ℕ) := by
  have h:=primitiveCharacterMean_mono_primitive (Q:=Q)
    (f:=fun q χ=>if 1 < q.val+1 then ‖arithmeticCharacterSum X 𝒞 χ‖ else 0)
    (g:=fun _ χ=>vaughanShortBound Q X T+
      ‖arithmeticCharacterSum X
        ((𝒜-arithmeticCutoff T 𝒜)*
          vaughanSecondCoefficient T) χ‖) (fun q χ hχ=>by
      by_cases hq:1 < q.val+1
      · rw [if_pos hq]
        exact primitive_vaughan_bound_uniform hq (by omega) hχ X T
      · rw [if_neg hq]
        exact add_nonneg (vaughanShortBound_nonneg _ _ _) (norm_nonneg _))
  rw [primitiveCharacterMean_add] at h
  exact h.trans (add_le_add (primitiveCharacterMean_constant_le _ (vaughanShortBound_nonneg _ _ _))
    (vaughan_typeII_equal_cutoff_mean Q X T k hk))
theorem primitive_ne_one {q : ℕ} (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  let : NeZero q:=⟨by omega⟩
  intro he
  have hc:=hχ
  rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
  omega
theorem primeCharacterPrefix_nat {q : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ q) :
    primeCharacterPrefix (X:ℝ) χ=arithmeticCharacterSum X 𝒞 χ := by
  have he : 𝒬 0 X=𝒠 1 X := by ext n; simp; omega
  simp only [primeCharacterPrefix,arithmeticCharacterSum,𝓢,he,mul_comm]
theorem primitiveErrorMass_eq_vonMangoldt_sum (X : ℕ) {q : ℕ} (hq : 1 < q) :
    primitiveErrorMass (X:ℝ) q=
      ∑ χ∈(𝓄 : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ‖arithmeticCharacterSum X 𝒞 χ‖ := by
  apply 𝒣 rfl
  intro χ hχ
  rw [primeCharacterError,if_neg (primitive_ne_one hq (𝒤.mp hχ).2),
    sub_zero,primeCharacterPrefix_nat]
theorem sum_Icc_one_eq_sum_fin {A : Type*} [AddCommMonoid A] (F : ℕ→A) (Q : ℕ) :
    (∑ d∈𝒠 1 Q,F d)=∑ q:Fin Q,F (q.val+1) := by
  classical
  apply 𝕛 (fun d hd=>(⟨d-1,by have h:=𝒡.mp hd; omega⟩:Fin Q))
  · intro d hd
    exact 𝔷 _
  · intro a ha b hb he
    have hh:=congrArg Fin.val he
    have h1:=𝒡.mp ha
    have h2:=𝒡.mp hb
    dsimp at hh
    omega
  · intro q _
    refine ⟨q.val+1,𝒡.mpr ⟨by omega,by omega⟩,?_⟩
    apply Fin.ext
    simp
  · intro d hd
    have h:=𝒡.mp hd
    simp only [show d-1+1=d by omega]
theorem conductor_interval_error_le_vaughan (Q X T k R : ℕ) (hR : 1 ≤ R)
    (hk : X+1 ≤ 2^k) :
    (R:ℝ)*(∑ d∈𝒬 R Q,primitiveErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
      (Q:ℝ)^2*vaughanShortBound Q X T+
        (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*𝒝 (X+1:ℕ) := by
  have hf : (𝒠 1 Q).filter (fun d=>R < d)=𝒬 R Q := by
    ext d
    simp only [𝒤,𝒡,𝓛]
    omega
  have he : (∑ d∈𝒬 R Q,primitiveErrorMass (X:ℝ) d/(d.totient:ℝ))=
      ∑ q:Fin Q,if R < q.val+1 then primitiveErrorMass (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0 := by
    rw [←hf,𝒼,sum_Icc_one_eq_sum_fin]
  rw [he,𝒯]
  apply le_trans (b:=primitiveCharacterMean Q (fun q χ=>if 1 < q.val+1 then
    ‖arithmeticCharacterSum X 𝒞 χ‖ else 0))
  · apply 𝒥
    intro q _
    by_cases hq:R < q.val+1
    · have hq1:1 < q.val+1:=by omega
      simp only [if_pos hq,if_pos hq1]
      rw [←primitiveErrorMass_eq_vonMangoldt_sum X hq1]
      have hrq:(R:ℝ) ≤ q.val+1:=by exact_mod_cast hq.le
      calc
        _ ≤ ((q.val+1:ℕ):ℝ)*(primitiveErrorMass (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hq.le)
            (div_nonneg (primitiveErrorMass_nonneg _ _) (𝒩 _))
        _ = _ := by ring
    · simp only [if_neg hq,mul_zero]
      apply mul_nonneg (by positivity)
      apply 𝒻
      intro χ _
      split_ifs <;> positivity
  · exact finite_vaughan_primitive_mean Q X T k hk
theorem vaughanShortBound_mono {Q P : ℕ} (hQP : Q ≤ P) (X T : ℕ) :
    vaughanShortBound Q X T ≤ vaughanShortBound P X T := by
  have hK : 𝒢 Q*(1+𝒝 Q) ≤ 𝒢 P*(1+𝒝 P) :=
    mul_le_mul (𝓲 (by exact_mod_cast hQP))
      (add_le_add le_rfl (log_nat_monotone hQP))
      (by have h:=log_nat_nonneg Q; positivity) (𝓁 _)
  unfold vaughanShortBound
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK
      (mul_nonneg (by norm_num) (log_nat_nonneg _))) (𝒩 _)))
    (mul_le_mul_of_nonneg_left hK (mul_nonneg (𝒩 _) (log_nat_nonneg _)))
noncomputable def conductorHarmonicBound (Q : ℕ) : ℝ := 1+𝒝 (Q^2:ℕ)
theorem conductorHarmonicBound_pos (Q : ℕ) : 0 < conductorHarmonicBound Q := by
  unfold conductorHarmonicBound
  have h:=log_nat_nonneg (Q^2)
  linarith
theorem conductor_harmonic_le {q Q : ℕ} (hqQ : q ≤ Q) :
    (harmonic (q^2):ℝ) ≤ conductorHarmonicBound Q := by
  exact (harmonic_le_one_add_log _).trans
    (add_le_add le_rfl (log_nat_monotone (ě hqQ 2)))
noncomputable def highConductorBlockBound (Q X T R k : ℕ) : ℝ :=
  2*(Q:ℝ)*vaughanShortBound Q X T+
    ((k:ℝ)*((k:ℝ)+1)*𝒝 (X+1:ℕ))*
      (4*(X:ℝ)/(R:ℝ)+16*𝒢 (conductorHarmonicBound Q)*(X:ℝ)/𝒢 (T+1:ℕ)+
        4*(Q:ℝ)*conductorHarmonicBound Q*𝒢 X)
theorem highConductorBlockBound_nonneg (Q X T R k : ℕ) :
    0 ≤ highConductorBlockBound Q X T R k := by
  have hs:=vaughanShortBound_nonneg Q X T
  have hh:=(conductorHarmonicBound_pos Q).le
  have hl:=log_nat_nonneg (X+1)
  unfold highConductorBlockBound
  positivity
theorem vaughanBilinearBound_doubling (Q X T D : ℕ) (hD : 1 ≤ D) (hQ : 2*D ≤ Q) :
    vaughanBilinearBound (2*D) X T ≤ (D:ℝ)*
      (4*(X:ℝ)/(D:ℝ)+16*𝒢 (conductorHarmonicBound Q)*(X:ℝ)/𝒢 (T+1:ℕ)+
        4*(Q:ℝ)*conductorHarmonicBound Q*𝒢 X) := by
  let H:=conductorHarmonicBound Q
  have hH : 0 ≤ H := (conductorHarmonicBound_pos Q).le
  have hDr : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hQr : 2*(D:ℝ) ≤ Q := by exact_mod_cast hQ
  have hz : ((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ) ≤ ((2*D:ℕ):ℝ)^2*H :=
    mul_le_mul_of_nonneg_left (conductor_harmonic_le hQ) (sq_nonneg _)
  have hs : 𝒢 (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
      ((2*D:ℕ):ℝ)*𝒢 H := by
    apply (𝓲 hz).trans_eq
    rw [𝖒 (sq_nonneg _),Real.sqrt_sq (𝒩 _)]
  have htail : (((2*D:ℕ):ℝ)^2*H)*(2*𝒢 X) ≤
      (D:ℝ)*(4*(Q:ℝ)*H*𝒢 X) := by
    calc
      _ = (2*(D:ℝ))*(4*(D:ℝ)*H*𝒢 X) := by push_cast; ring
      _ ≤ (Q:ℝ)*(4*(D:ℝ)*H*𝒢 X) :=
        mul_le_mul_of_nonneg_right hQr (by positivity)
      _ = _ := by ring
  unfold vaughanBilinearBound
  calc
    _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*𝒢 H)*(8*(X:ℝ)/𝒢 (T+1:ℕ))+
        ((((2*D:ℕ):ℝ)^2*H)*(2*𝒢 X)) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (by positivity)))
        (mul_le_mul_of_nonneg_right hz (by positivity))
    _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*𝒢 H)*(8*(X:ℝ)/𝒢 (T+1:ℕ))+
        (D:ℝ)*(4*(Q:ℝ)*H*𝒢 X) := add_le_add le_rfl htail
    _ = _ := by
      change _=(D:ℝ)*(4*(X:ℝ)/(D:ℝ)+16*𝒢 H*(X:ℝ)/𝒢 (T+1:ℕ)+
        4*(Q:ℝ)*H*𝒢 X)
      push_cast
      field_simp
      ring
end LargePrimeGaps
end OAI
-- ConductorBounds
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
theorem conductor_doubling_error_le (Q X T k D : ℕ) (hD : 1 ≤ D)
    (hQ : 2*D ≤ Q) (hk : X+1 ≤ 2^k) :
    (∑ d∈𝒬 D (2*D),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
      highConductorBlockBound Q X T D k := by
  have hDr : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hdq : ((2*D:ℕ):ℝ) ≤ Q := by exact_mod_cast hQ
  have hsq : (((2*D:ℕ):ℝ)^2) ≤ ((2*D:ℕ):ℝ)*(Q:ℝ) := by
    nlinarith [show (0:ℝ) ≤ ((2*D:ℕ):ℝ) from 𝒩 _]
  have hshort : (((2*D:ℕ):ℝ)^2)*vaughanShortBound (2*D) X T ≤
      (D:ℝ)*(2*(Q:ℝ)*vaughanShortBound Q X T) := by
    calc
      _ ≤ (((2*D:ℕ):ℝ)^2)*vaughanShortBound Q X T :=
        mul_le_mul_of_nonneg_left (vaughanShortBound_mono hQ X T) (sq_nonneg _)
      _ ≤ (((2*D:ℕ):ℝ)*(Q:ℝ))*vaughanShortBound Q X T :=
        mul_le_mul_of_nonneg_right hsq (vaughanShortBound_nonneg _ _ _)
      _ = _ := by push_cast; ring
  have hbilin:=vaughanBilinearBound_doubling Q X T D hD hQ
  have hC : 0 ≤ (k:ℝ)*((k:ℝ)+1)*𝒝 (X+1:ℕ) := by
    have h:=log_nat_nonneg (X+1)
    positivity
  have h:=(conductor_interval_error_le_vaughan (2*D) X T k D hD hk).trans
    (add_le_add hshort (by
      convert mul_le_mul_of_nonneg_left hbilin hC using 1
      ring))
  apply (mul_le_mul_iff_right₀ hDr).mp
  convert h using 1
  unfold highConductorBlockBound
  ring
theorem highConductorBlockBound_antitone_radius (Q X T k : ℕ) {R D : ℕ}
    (hR : 1 ≤ R) (hRD : R ≤ D) :
    highConductorBlockBound Q X T D k ≤ highConductorBlockBound Q X T R k := by
  have hdiv : 4*(X:ℝ)/(D:ℝ) ≤ 4*(X:ℝ)/(R:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < R by omega))
      (by exact_mod_cast hRD)
  have hC : 0 ≤ (k:ℝ)*((k:ℝ)+1)*𝒝 (X+1:ℕ) := by
    have h:=log_nat_nonneg (X+1)
    positivity
  unfold highConductorBlockBound
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hdiv le_rfl) le_rfl) hC)
theorem sum_Ioc_dyadic {A : Type*} [AddCommMonoid A] (F : ℕ→A) (r n : ℕ) :
    (∑ d∈𝒬 (2^r) (2^(r+n)),F d)=
      ∑ j∈𝒦 n,∑ d∈𝒬 (2^(r+j)) (2^(r+j+1)),F d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [𝔖,←ih]
    exact (𝕄 F (show 2^r ≤ 2^(r+n) from
      pow_le_pow_right₀ (by omega) (by omega))
      (show 2^(r+n) ≤ 2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
theorem high_conductor_error_le (X T k r n : ℕ) (hk : X+1 ≤ 2^k) :
    (∑ d∈𝒬 (2^r) (2^(r+n)),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
      (n:ℝ)*highConductorBlockBound (2^(r+n)) X T (2^r) k := by
  rw [sum_Ioc_dyadic]
  calc
    _ ≤ ∑ _j∈𝒦 n,highConductorBlockBound (2^(r+n)) X T (2^r) k := by
      apply 𝒥
      intro j hj
      have hjn:=𝒰.mp hj
      have hD : 1 ≤ 2^(r+j) := one_le_pow₀ (by omega)
      have hpow : 2^(r+j+1)=2*2^(r+j) := by rw [pow_succ]; omega
      rw [hpow]
      apply (conductor_doubling_error_le (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
      · exact highConductorBlockBound_antitone_radius _ _ _ _ (one_le_pow₀ (by omega))
          (pow_le_pow_right₀ (by omega) (by omega))
      · rw [←hpow]
        exact pow_le_pow_right₀ (by omega) (by omega)
    _ = _ := by simp
theorem endpoint_errors_finite_vaughan_reduction (X T k r n : ℕ) (hk : X+1 ≤ 2^k) :
    (∑ q∈𝒠 1 (2^(r+n)),(endpointError (X:ℝ) q:ℝ)) ≤
      ((∑ d∈𝒠 1 (2^r),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ))+
        (n:ℝ)*highConductorBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
      ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*𝒝 (2^(r+n):ℕ) := by
  have hR : 2^r ≤ 2^(r+n) := pow_le_pow_right₀ (by omega) (by omega)
  have hRpos : 1 ≤ 2^r := one_le_pow₀ (by omega)
  have he : 𝒠 1 (2^(r+n))=𝒠 1 (2^r)∪𝒬 (2^r) (2^(r+n)) := by
    ext d
    simp only [𝒡,𝔞,𝓛]
    omega
  have hd : Disjoint (𝒠 1 (2^r)) (𝒬 (2^r) (2^(r+n))) := by
    apply 𝔂.mpr
    intro d h1 h2
    have h1':=𝒡.mp h1
    have h2':=𝓛.mp h2
    omega
  have h:=endpointErrors_le_primitive_weighted_sum (X:ℝ) (2^(r+n))
  simp only [𝓢] at h
  apply h.trans
  rw [he,𝕵 hd]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (high_conductor_error_le X T k r n hk)) (sq_nonneg _)) le_rfl
theorem endpoint_errors_finite_vaughan_reduction_of_le (X T k r n Q : ℕ)
    (hk : X+1 ≤ 2^k) (hQ : Q ≤ 2^(r+n)) :
    (∑ q∈𝒠 1 Q,(endpointError (X:ℝ) q:ℝ)) ≤
      ((∑ d∈𝒠 1 (2^r),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ))+
        (n:ℝ)*highConductorBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
      ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*𝒝 (2^(r+n):ℕ) := by
  apply le_trans ?_ (endpoint_errors_finite_vaughan_reduction X T k r n hk)
  apply 𝒭
  · intro q hq
    have h:=𝒡.mp hq
    exact 𝒡.mpr ⟨h.1,h.2.trans hQ⟩
  · intro q _ _
    exact 𝕈 _
theorem endpointError_le_floor (x : ℝ) (q : ℕ) :
    (endpointError x q:ℝ) ≤ (endpointError (⌊x⌋₊:ℝ) q:ℝ)+
      |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ) := by
  have hb : 0 ≤ (endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ) := by
    positivity
  change (endpointError x q:ℝ) ≤
    ((⟨(endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
  apply 𝓱.mpr
  apply ł
  intro c hc
  split_ifs with hcop
  · apply 𝓱.mp
    change |residuePrefix 𝒞 ⌊x⌋₊ q c-x/q.totient| ≤ _
    calc
      _ ≤ |residuePrefix 𝒞 ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
          |(⌊x⌋₊:ℝ)/q.totient-x/q.totient| := abs_sub_le _ _ _
      _ ≤ (endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ) := by
        apply add_le_add (endpointClassError_le ⌊x⌋₊ (𝒰.mp hc) hcop)
        rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ q.totient from 𝒩 _),abs_sub_comm]
  · exact bot_le
theorem sum_endpointError_le_floor (x : ℝ) (Q : ℕ) :
    (∑ q∈𝒠 1 Q,(endpointError x q:ℝ)) ≤
      (∑ q∈𝒠 1 Q,(endpointError (⌊x⌋₊:ℝ) q:ℝ))+
        |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2 := by
  apply (𝒥 (fun q _ => endpointError_le_floor x q)).trans
  rw [𝓉]
  apply add_le_add le_rfl
  calc
    _ = |x-(⌊x⌋₊:ℝ)| *(∑ q∈𝒠 1 Q,(1:ℝ)/(q.totient:ℝ)) := by
      rw [𝒯]
      apply 𝒣 rfl
      intro q _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_totient_reciprocal_le Q) (abs_nonneg _)
theorem sum_endpointError_le_floor_add_harmonic {x : ℝ} (hx : 0 ≤ x) (Q : ℕ) :
    (∑ q∈𝒠 1 Q,(endpointError x q:ℝ)) ≤
      (∑ q∈𝒠 1 Q,(endpointError (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2 := by
  apply (sum_endpointError_le_floor x Q).trans
  apply add_le_add le_rfl
  have h1 : 0 ≤ x-(⌊x⌋₊:ℝ) := sub_nonneg.mpr (𝓃 hx)
  have h2 : |x-(⌊x⌋₊:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg h1]
    have h:=𝒷 x
    linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 (sq_nonneg (harmonic Q:ℝ))
open Filter Topology
def SiegelWalfisz : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (𝒝 x)^B →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError x χ‖ ≤ M*x*(𝒝 x)^(-A)
theorem primitiveErrorMass_div_le {x M : ℝ} (hM : 0 ≤ M) {d : ℕ} (hd : 0 < d)
    (h : ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ‖primeCharacterError x χ‖ ≤ M) :
    primitiveErrorMass x d/(d.totient:ℝ) ≤ M := by
  classical
  let : NeZero d := ⟨by omega⟩
  have hphi : 0 < (d.totient:ℝ) := by exact_mod_cast 𝓔.mpr hd
  have hcard : 𝖍 (DirichletCharacter ℂ d) = d.totient := by
    simpa only [𝕒] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  apply (div_le_iff₀ hphi).mpr
  calc
    _ ≤ ∑ _χ ∈ (𝓄 : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive, M := by
      exact 𝒥 (fun χ hχ => h χ (𝒤.mp hχ).2)
    _ ≤ ∑ _χ : DirichletCharacter ℂ d, M := 𝒭 (𝕞 _ _) (fun _ _ _ => hM)
    _ = _ := by simp [hcard, mul_comm]
theorem small_conductor_mass_le {x M : ℝ} (hM : 0 ≤ M) (R : ℕ)
    (h : ∀ d : ℕ, 0 < d → d ≤ R → ∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive → ‖primeCharacterError x χ‖ ≤ M) :
    (∑ d ∈ 𝒠 1 R, primitiveErrorMass x d/(d.totient:ℝ)) ≤ (R:ℝ)*M := by
  calc
    _ ≤ ∑ _d ∈ 𝒠 1 R, M := by
      apply 𝒥
      intro d hd
      obtain ⟨hd0, hdR⟩ := 𝒡.mp hd
      exact primitiveErrorMass_div_le hM (by omega) (h d (by omega) hdR)
    _ = _ := by simp
noncomputable def dyadicExponent (x : ℝ) : ℕ := Nat.log 2 ⌊x⌋₊+1
theorem dyadicExponent_mono : Monotone dyadicExponent := by
  intro x y hxy
  exact 𝔺 (𝕱 (𝔯 hxy)) 1
theorem dyadicUpper_bounds {x : ℝ} (hx : 1 ≤ x) :
    x < ((2^(dyadicExponent x):ℕ):ℝ) ∧ ((2^(dyadicExponent x):ℕ):ℝ) ≤ 2*x := by
  have hf : 0 < ⌊x⌋₊ := 𝕫.mpr hx
  have hlo := 𝕑 (by norm_num : 1 < 2) ⌊x⌋₊
  have hup := 𝔦 2 (by omega : ⌊x⌋₊ ≠ 0)
  constructor
  · apply (𝒷 x).trans_le
    exact_mod_cast hlo
  · unfold dyadicExponent
    rw [pow_succ]
    push_cast
    have hh : ((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ x :=
      (by exact_mod_cast hup : ((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ ⌊x⌋₊).trans
        (𝓃 (by linarith))
    push_cast at hh
    nlinarith
theorem log_add_one_le_twice {X : ℕ} (hX : 2 ≤ X) :
    𝒝 (X+1:ℕ) ≤ 2*𝒝 (X:ℝ) := by
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ ≤ 𝒝 ((X:ℝ)^2) := 𝓋 (by positivity) (by push_cast; nlinarith)
    _ = _ := by rw [𝕂]; ring
theorem vaughanBinaryExponent_bounds {X : ℕ} (hX : 2 ≤ X) (hL : 1 ≤ 𝒝 (X:ℝ)) :
    X+1 ≤ 2^(dyadicExponent (X+1:ℕ)) ∧
      (dyadicExponent (X+1:ℕ):ℝ) ≤ 6*𝒝 (X:ℝ) := by
  constructor
  · exact_mod_cast (dyadicUpper_bounds (show (1:ℝ) ≤ (X+1:ℕ) by exact_mod_cast (by omega : 1 ≤ X+1))).1.le
  · rw [dyadicExponent, 𝓢]
    push_cast
    have hn := Real.natLog_le_logb (X+1) 2
    have hl2 : (1:ℝ)/2 ≤ 𝒝 2 := by linarith [Real.log_two_gt_d9]
    have hd : 𝒝 (X+1:ℕ)/𝒝 2 ≤ 4*𝒝 (X:ℝ) := by
      apply (div_le_iff₀ (𝓦 (by norm_num : (1:ℝ)<2))).mpr
      have h := log_add_one_le_twice hX
      nlinarith
    norm_num only [Real.logb, Nat.cast_ofNat] at hn
    linarith
theorem vaughanShortBound_power_le {Q X T : ℕ} (hX : 2 ≤ X)
    (hL : 1 ≤ 𝒝 (X:ℝ)) (hQX : Q ≤ X)
    (hQ : (Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ))
    (hT : (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ)) :
    vaughanShortBound Q X T ≤ 32*(X:ℝ)^(3/8:ℝ)*(𝒝 (X:ℝ))^2 := by
  let x : ℝ := X
  let L : ℝ := 𝒝 x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hL0 : 0 ≤ L := by dsimp [L,x]; linarith
  have htX : (T:ℝ) ≤ x := hT.trans (by
    simpa only [𝓑] using 𝒨 hx1
      (by norm_num : (1/16:ℝ) ≤ 1))
  have htL : 𝒝 (T:ℝ) ≤ L := log_nat_monotone (by change (T:ℝ) ≤ (X:ℝ) at htX; exact_mod_cast htX)
  have hqL : 𝒝 (Q:ℝ) ≤ L := log_nat_monotone hQX
  have hxxL : 𝒝 (X+1:ℕ) ≤ 2*L := log_add_one_le_twice hX
  have hqroot : 𝒢 Q ≤ 2*x^(1/4:ℝ) := by
    apply (𝓲 hQ).trans_eq
    rw [𝖒 (by norm_num : (0:ℝ) ≤ 4), 𝓚, 𝓚, ←𝖓 hx.le]
    norm_num
  have hK : 𝒢 Q*(1+𝒝 Q) ≤ 4*x^(1/4:ℝ)*L := by
    calc
      _ ≤ (2*x^(1/4:ℝ))*(2*L) := mul_le_mul hqroot (by dsimp [L,x] at *; linarith)
        (by have hh:=log_nat_nonneg Q; linarith) (by positivity)
      _ = _ := by ring
  have ht2 : ((T*T:ℕ):ℝ) ≤ x^(1/8:ℝ) := by
    calc
      _ = (T:ℝ)^2 := by push_cast; ring
      _ ≤ (x^(1/16:ℝ))^2 := pow_le_pow_left₀ (𝒩 T) hT 2
      _ = _ := by rw [←𝔅,←𝖓 hx.le]; norm_num
  have httL : 𝒝 (T*T:ℕ) ≤ 2*L := by
    calc
      _ = 2*𝒝 (T:ℝ) := by rw [𝔈, ←pow_two,𝕂]; norm_num
      _ ≤ _ := by linarith
  have he1 : x^(1/16:ℝ) ≤ x^(3/8:ℝ) := 𝒨 hx1 (by norm_num)
  have he2 : x^(5/16:ℝ) ≤ x^(3/8:ℝ) := 𝒨 hx1 (by norm_num)
  have h1 : (T:ℝ)*𝒝 T ≤ x^(3/8:ℝ)*L^2 := by
    calc
      _ ≤ x^(3/8:ℝ)*L := mul_le_mul (hT.trans he1) htL (log_nat_nonneg _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [L,x] at *; nlinarith) (by positivity)
  have h2 : (T:ℝ)*(2*𝒝 (X+1:ℕ)*(𝒢 Q*(1+𝒝 Q))) ≤
      16*x^(3/8:ℝ)*L^2 := by
    calc
      _ ≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)) := by gcongr
      _ = 16*x^(5/16:ℝ)*L^2 := by
        rw [show (5/16:ℝ)=1/16+1/4 by norm_num,𝒳 hx]; ring
      _ ≤ _ := by gcongr
  have h3 : (((T*T:ℕ):ℝ)*𝒝 (T*T:ℕ))*(𝒢 Q*(1+𝒝 Q)) ≤
      8*x^(3/8:ℝ)*L^2 := by
    calc
      _ ≤ (x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L) := by gcongr
      _ = _ := by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,𝒳 hx]; ring
  unfold vaughanShortBound
  dsimp only
  change _ ≤ 32*x^(3/8:ℝ)*L^2
  nlinarith [mul_nonneg (𝒵 hx.le (3/8:ℝ)) (sq_nonneg L)]
theorem conductorHarmonicBound_le {Q X : ℕ} (hQ : Q ≤ X)
    (hL : 1 ≤ 𝒝 (X:ℝ)) :
    conductorHarmonicBound Q ≤ 3*𝒝 (X:ℝ) := by
  unfold conductorHarmonicBound
  rw [𝕹,𝕂]
  have h := log_nat_monotone hQ
  norm_num only [Nat.cast_ofNat]
  linarith
theorem sqrt_conductorHarmonicBound_le {Q X : ℕ} (hQ : Q ≤ X)
    (hL : 1 ≤ 𝒝 (X:ℝ)) :
    𝒢 (conductorHarmonicBound Q) ≤ 2*𝒝 (X:ℝ) := by
  apply (𝓲 (conductorHarmonicBound_le hQ hL)).trans
  apply (𝕴 (by linarith)).mpr
  nlinarith
theorem rpow_absorption {x L a b c : ℝ} (hx : 0 < x) (hL : 0 < L)
    (h : L^a ≤ x^b) : x^(1-b)*L^c ≤ x*L^(c-a) := by
  calc
    _ = (x^(1-b)*L^(c-a))*L^a := by
      rw [mul_assoc,←𝒳 hL,sub_add_cancel]
    _ ≤ (x^(1-b)*L^(c-a))*x^b :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [mul_right_comm,←𝒳 hx,sub_add_cancel,𝓑]
theorem rpow_absorption_of_exponents {x L a b a' b' c : ℝ}
    (hx : 1 ≤ x) (hL : 1 ≤ L) (h : L^a ≤ x^b) (ha : a' ≤ a) (hb : b ≤ b') :
    x^(1-b')*L^c ≤ x*L^(c-a') :=
  rpow_absorption (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
    ((𝒨 hL ha).trans
      (h.trans (𝒨 hx hb)))
theorem eventually_log_rpow_le_rpow (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, (𝒝 x)^a ≤ x^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [𝒧, abs_of_nonneg (𝒵 (𝓂 hx) _),
    abs_of_nonneg (𝒵 (by linarith : 0≤x) _),one_mul] using h
theorem highConductorBlockBound_log_le {Q X T R k : ℕ} {A : ℝ}
    (hA : 0 < A) (hX : 2 ≤ X) (hL : 1 ≤ 𝒝 (X:ℝ)) (hQX : Q ≤ X)
    (hQ : (Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(𝒝 (X:ℝ))^(-A-10))
    (hR : (𝒝 (X:ℝ))^(A+10) ≤ (R:ℝ))
    (hk : (k:ℝ) ≤ 6*𝒝 (X:ℝ))
    (hT : (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ))
    (hTroot : (X:ℝ)^(1/32:ℝ) ≤ 𝒢 (T+1:ℕ))
    (hpower : (𝒝 (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
    highConductorBlockBound Q X T R k ≤
      8000*(X:ℝ)*(𝒝 (X:ℝ))^(-A-3) := by
  let x : ℝ := X
  let L : ℝ := 𝒝 x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hL1 : 1 ≤ L := hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hneg : L^(-A-10) ≤ 1 := by
    simpa only [𝖌] using 𝒨 hL1
      (show -A-10 ≤ 0 by linarith)
  have hQweak : (Q:ℝ) ≤ 4*x^(1/2:ℝ) := by
    apply hQ.trans
    exact (mul_le_mul_of_nonneg_left hneg (by positivity)).trans_eq (mul_one _)
  have hsnonneg := vaughanShortBound_nonneg Q X T
  have hHnonneg := (conductorHarmonicBound_pos Q).le
  have hshort := vaughanShortBound_power_le hX hL hQX hQweak hT
  have hshortAbs : x^(7/8:ℝ)*L^2 ≤ x*L^(-A-3) := by
    convert rpow_absorption_of_exponents (c:=2) hx1 hL1 hpower
      (show A+5 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1/8 by norm_num) using 1 <;> norm_num
    all_goals ring_nf
    all_goals simp
  have hshortTotal : 2*(Q:ℝ)*vaughanShortBound Q X T ≤ 256*x*L^(-A-3) := by
    calc
      _ ≤ 2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2) := by gcongr
      _ = 256*(x^(7/8:ℝ)*L^2) := by
        rw [show (7/8:ℝ)=1/2+3/8 by norm_num, 𝒳 hx]; ring
      _ ≤ _ := by nlinarith [hshortAbs]
  have hcoef : (k:ℝ)*((k:ℝ)+1)*𝒝 (X+1:ℕ) ≤ 84*L^3 := by
    calc
      _ ≤ (6*L)*(7*L)*(2*L) := by
        gcongr
        · dsimp [L,x] at *; linarith
        · exact log_add_one_le_twice hX
      _ = _ := by ring
  have hRpos : 0 < (R:ℝ) := (𝒺 hL0 _).trans_le hR
  have hb1 : 4*x/(R:ℝ) ≤ 4*x*L^(-A-6) := by
    calc
      _ ≤ 4*x/L^(A+10) := div_le_div_of_nonneg_left (by positivity)
        (𝒺 hL0 _) hR
      _ = 4*x*L^(-A-10) := by
        rw [show -A-10=-(A+10) by ring,𝒿 hL0.le,div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (𝒨 hL1 (by linarith)) (by positivity)
  have habs2 : x^(31/32:ℝ)*L ≤ x*L^(-A-6) := by
    convert rpow_absorption_of_exponents (c:=1) hx1 hL1 hpower
      (show A+7 ≤ A+10 by linarith) (le_refl (1/32:ℝ)) using 1 <;> norm_num
    all_goals ring_nf
    all_goals simp
  have hb2 : 16*𝒢 (conductorHarmonicBound Q)*x/𝒢 (T+1:ℕ) ≤
      32*x*L^(-A-6) := by
    calc
      _ ≤ 16*(2*L)*x/x^(1/32:ℝ) := by
        apply div_le_div₀ (by positivity) ?_ (𝒺 hx _) hTroot
        gcongr
        exact sqrt_conductorHarmonicBound_le hQX hL
      _ = 32*(x^(31/32:ℝ)*L) := by
        rw [show (31/32:ℝ)=1-1/32 by norm_num,ň hx,𝓑]
        ring
      _ ≤ _ := by nlinarith [habs2]
  have hb3 : 4*(Q:ℝ)*conductorHarmonicBound Q*𝒢 X ≤ 48*x*L^(-A-6) := by
    calc
      _ ≤ 4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ) := by
        rw [𝓚]
        gcongr
        exact conductorHarmonicBound_le hQX hL
      _ = 48*x*L^(-A-9) := by
        rw [show -A-9=(-A-10)+1 by ring,𝒳 hL0,𝓑]
        have hh : x^(1/2:ℝ)*x^(1/2:ℝ)=x := by rw [←𝒳 hx]; norm_num
        calc
          _ = 48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L) := by ring
          _ = _ := by rw [hh]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (𝒨 hL1 (by linarith)) (by positivity)
  have hbracket := add_le_add (add_le_add hb1 hb2) hb3
  have hlarge : ((k:ℝ)*((k:ℝ)+1)*𝒝 (X+1:ℕ))*
      (4*x/(R:ℝ)+16*𝒢 (conductorHarmonicBound Q)*x/𝒢 (T+1:ℕ)+
        4*(Q:ℝ)*conductorHarmonicBound Q*𝒢 X) ≤ 7056*x*L^(-A-3) := by
    calc
      _ ≤ (84*L^3)*(84*x*L^(-A-6)) := by
        apply mul_le_mul hcoef (by linarith [hbracket]) (by positivity) (by positivity)
      _ = _ := by
        rw [show -A-3=(-A-6)+3 by ring,𝒳 hL0]
        norm_num
        ring
  unfold highConductorBlockBound
  change _ ≤ 8000*x*L^(-A-3)
  nlinarith [mul_pos hx (𝒺 hL0 (-A-3))]
end LargePrimeGaps
end OAI
-- LogParameters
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
theorem exists_vaughan_log_parameters {A : ℝ} (hA : 0 < A) {X : ℕ}
    (hX : 16 ≤ X) (hL : 2 ≤ 𝒝 (X:ℝ))
    (hpower : (𝒝 (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
    ∃ T k r n : ℕ,
      X+1 ≤ 2^k ∧
      2*(X:ℝ)^(1/2:ℝ)*(𝒝 (X:ℝ))^(-A-10) ≤ ((2^(r+n):ℕ):ℝ) ∧
      2^(r+n) ≤ X ∧
      ((2^(r+n):ℕ):ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(𝒝 (X:ℝ))^(-A-10) ∧
      (𝒝 (X:ℝ))^(A+10) ≤ ((2^r:ℕ):ℝ) ∧
      ((2^r:ℕ):ℝ) ≤ 2*(𝒝 (X:ℝ))^(A+10) ∧
      (n:ℝ) ≤ 6*𝒝 (X:ℝ) ∧
      (k:ℝ) ≤ 6*𝒝 (X:ℝ) ∧
      (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ) ∧
      (X:ℝ)^(1/32:ℝ) ≤ 𝒢 (T+1:ℕ) := by
  let x : ℝ := X
  let L : ℝ := 𝒝 x
  let B : ℝ := A+10
  let y : ℝ := 2*x^(1/2:ℝ)*L^(-B)
  let T : ℕ := ⌊x^(1/16:ℝ)⌋₊
  let k : ℕ := dyadicExponent (X+1:ℕ)
  let r : ℕ := dyadicExponent (L^B)
  let m : ℕ := dyadicExponent y
  have hx16 : (16:ℝ) ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx1 : 1 ≤ x := by linarith
  have hx : 0 < x := by linarith
  have hL1 : 1 ≤ L := by dsimp [L,x]; linarith
  have hL0 : 0 < L := by linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hLB : 1 ≤ L^B := 𝓏 hL1 hB.le
  have hneg : L^(-B) ≤ 1 := by
    simpa only [𝖌] using 𝒨 hL1 (neg_nonpos.mpr hB.le)
  have hLL : L^B*L^B ≤ x^(1/2:ℝ) := by
    calc
      _ ≤ x^(1/32:ℝ)*x^(1/32:ℝ) := mul_le_mul hpower hpower (by positivity) (by positivity)
      _ = x^(1/16:ℝ) := by rw [←𝒳 hx]; norm_num
      _ ≤ _ := 𝒨 hx1 (by norm_num)
  have heB : -B = -A-10 := by dsimp [B]; ring
  have hyeq : y = 2*(X:ℝ)^(1/2:ℝ)*(𝒝 (X:ℝ))^(-A-10) := by
    simp only [y,heB,L,x]
  have hLy : L^B ≤ y := by
    have he : L^B*L^(-B)=1 := by rw [←𝒳 hL0]; simp
    calc
      _ = (L^B*L^B)*L^(-B) := by rw [mul_assoc,he,mul_one]
      _ ≤ x^(1/2:ℝ)*L^(-B) := mul_le_mul_of_nonneg_right hLL (by positivity)
      _ ≤ y := by dsimp [y]; nlinarith [mul_nonneg (𝒵 hx.le (1/2:ℝ)) (𝒵 hL0.le (-B))]
  have hy1 : 1 ≤ y := hLB.trans hLy
  have hry : r ≤ m := dyadicExponent_mono hLy
  have hrbounds := dyadicUpper_bounds hLB
  have hmbounds := dyadicUpper_bounds hy1
  have hsqrt : 4*x^(1/2:ℝ) ≤ x := by
    rw [←𝓚]
    have hs : 𝒢 x ≤ x/4 := by
      apply (𝕴 (by positivity)).mpr
      nlinarith
    linarith
  have hymX : 2*y ≤ x := by
    calc
      _ = 4*x^(1/2:ℝ)*L^(-B) := by dsimp [y]; ring
      _ ≤ 4*x^(1/2:ℝ) := (mul_le_mul_of_nonneg_left hneg (by positivity)).trans_eq (mul_one _)
      _ ≤ _ := hsqrt
  have hmX : 2^m ≤ X := by
    have hh : ((2^m:ℕ):ℝ) ≤ (X:ℝ) := hmbounds.2.trans hymX
    exact_mod_cast hh
  have hymk : y ≤ (X+1:ℕ) := by
    have hy0 : 0 ≤ y := by positivity
    have hyx : y ≤ x := by linarith
    push_cast
    change y ≤ x+1
    linarith
  have hmk : m ≤ k := dyadicExponent_mono hymk
  have hkbounds := vaughanBinaryExponent_bounds (show 2 ≤ X by omega) (show 1 ≤ 𝒝 (X:ℝ) by linarith)
  have hrnm : r+(m-r)=m := 𝕻 hry
  refine ⟨T,k,r,m-r,hkbounds.1,?_,?_,?_,?_,?_,?_,hkbounds.2,?_,?_⟩
  · rw [hrnm,←hyeq]
    exact hmbounds.1.le
  · simpa only [hrnm] using hmX
  · rw [hrnm]
    calc
      _ ≤ 2*y := hmbounds.2
      _ = _ := by rw [hyeq]; ring
  · exact hrbounds.1.le
  · exact hrbounds.2
  · exact (by exact_mod_cast (Nat.sub_le m r).trans hmk : ((m-r:ℕ):ℝ) ≤ k).trans hkbounds.2
  · exact 𝓃 (𝒵 hx.le _)
  · have ht := (𝒷 (x^(1/16:ℝ))).le
    have hh := 𝓲 ht
    change 𝒢 (x^(1/16:ℝ)) ≤ 𝒢 ((T:ℝ)+1) at hh
    rw [𝓚,←𝖓 hx.le] at hh
    norm_num at hh
    simpa only [Nat.cast_add,𝔔] using hh
theorem endpoint_errors_nat_log_bound {A M : ℝ} (hA : 0 < A) (hM : 0 ≤ M)
    {X Q : ℕ} (hX : 16 ≤ X) (hL : 2 ≤ 𝒝 (X:ℝ))
    (hpower : (𝒝 (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ))
    (hQ : (Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*(𝒝 (X:ℝ))^(-A-10))
    (hsmall : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (𝒝 (X:ℝ))^(A+11) →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError (X:ℝ) χ‖ ≤ M*(X:ℝ)*(𝒝 (X:ℝ))^(-2*A-14)) :
    (∑ q∈𝒠 1 Q,(endpointError (X:ℝ) q:ℝ)) ≤
      (8*M+192024)*(X:ℝ)*(𝒝 (X:ℝ))^(-A) := by
  obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩ :=
    exists_vaughan_log_parameters hA hX hL hpower
  let P : ℕ := 2^(r+n)
  let R : ℕ := 2^r
  let x : ℝ := X
  let L : ℝ := 𝒝 x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hL1 : 1 ≤ L := by dsimp [L,x]; linarith
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hQP : Q ≤ P := by
    change Q ≤ 2^(r+n)
    exact_mod_cast hQ.trans hcover
  have hH : (harmonic P:ℝ) ≤ 2*L := harmonic_le_twice_log hPX hL1
  have hH2 : (harmonic P:ℝ)^2 ≤ 4*L^2 := by nlinarith [harmonic_real_nonneg P]
  have hsmallR : (∑ d∈𝒠 1 R,primitiveErrorMass x d/(d.totient:ℝ)) ≤
      (R:ℝ)*(M*x*L^(-2*A-14)) := by
    apply small_conductor_mass_le (by positivity)
    intro d hd hdR χ hχ
    apply hsmall d hd ?_ χ hχ
    calc
      (d:ℝ) ≤ R := by exact_mod_cast hdR
      _ ≤ 2*L^(A+10) := hRhi
      _ ≤ L*L^(A+10) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = L^(A+11) := by rw [show A+11=1+(A+10) by ring,𝒳 hL0 1 (A+10),𝓑]
  have hsmallTotal : (∑ d∈𝒠 1 R,primitiveErrorMass x d/(d.totient:ℝ)) *
      (harmonic P:ℝ)^2 ≤ 8*M*x*L^(-A) := by
    calc
      _ ≤ (2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2) := by
        apply mul_le_mul (hsmallR.trans (mul_le_mul_of_nonneg_right hRhi (by positivity))) hH2
          (sq_nonneg _) (by positivity)
      _ = 8*M*x*L^(-A-2) := by
        conv_rhs => rw [show -A-2=(A+10)+(-2*A-14)+2 by ring, 𝒳 hL0,𝒳 hL0,Ň]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (𝒨 hL1 (by linarith)) (by positivity)
  have hhi := highConductorBlockBound_log_le hA (show 2 ≤ X by omega) hL1 hPX
    hP hRlo hkL hT hTroot hpower
  have hhighTotal : ((n:ℝ)*highConductorBlockBound P X T R k)*(harmonic P:ℝ)^2 ≤
      192000*x*L^(-A) := by
    calc
      _ ≤ ((6*L)*(8000*x*L^(-A-3)))*(4*L^2) := by
        apply mul_le_mul (mul_le_mul hn hhi (highConductorBlockBound_nonneg _ _ _ _ _) (by positivity))
          hH2 (sq_nonneg _) (by positivity)
      _ = _ := by
        conv_rhs => rw [show -A=(-A-3)+1+2 by ring,𝒳 hL0,𝒳 hL0, 𝓑,Ň]
        ring
  have hlog2 : (Nat.log 2 X:ℝ) ≤ 6*L := by
    have hmono : Nat.log 2 X ≤ dyadicExponent (X+1:ℕ) := by
      unfold dyadicExponent
      rw [𝓢]
      exact (𝕱 (𝕢 X)).trans (𝕢 _)
    exact (by exact_mod_cast hmono : (Nat.log 2 X:ℝ) ≤ (dyadicExponent (X+1:ℕ):ℝ)).trans
      (vaughanBinaryExponent_bounds (show 2 ≤ X by omega) hL1).2
  have hlogP : 𝒝 (P:ℝ) ≤ L := log_nat_monotone hPX
  have hcost : (P:ℝ)*(Nat.log 2 X:ℝ)*𝒝 P ≤ 24*x*L^(-A) := by
    calc
      _ ≤ (4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L := by
        gcongr
      _ = 24*x^(1/2:ℝ)*L^(-A-8) := by
        rw [show -A-8=(-A-10)+1+1 by ring,𝒳 hL0,𝒳 hL0,𝓑]
        ring
      _ ≤ _ := by
        have hsx : x^(1/2:ℝ) ≤ x := by
          simpa only [𝓑] using (𝒨 hx1
            (by norm_num : (1/2:ℝ) ≤ 1))
        apply mul_le_mul (mul_le_mul_of_nonneg_left hsx (by norm_num : (0:ℝ) ≤ 24))
          (𝒨 hL1 (by linarith)) (by positivity) (by positivity)
  have hfinite := endpoint_errors_finite_vaughan_reduction_of_le X T k r n Q hk hQP
  apply hfinite.trans
  change ((∑ d∈𝒠 1 R,primitiveErrorMass x d/(d.totient:ℝ))+
    (n:ℝ)*highConductorBlockBound P X T R k)*(harmonic P:ℝ)^2+
      (P:ℝ)*(Nat.log 2 X:ℝ)*𝒝 P ≤ (8*M+192024)*x*L^(-A)
  rw [add_mul]
  nlinarith [hsmallTotal,hhighTotal,hcost]
theorem endpoint_errors_real_log_bound {A M x : ℝ} (hA : 0 < A) (hM : 0 ≤ M)
    (hx : 0 ≤ x) (hX : 16 ≤ ⌊x⌋₊) (hL : 2 ≤ 𝒝 (⌊x⌋₊:ℝ))
    (hpower : (𝒝 (⌊x⌋₊:ℝ))^(A+10) ≤ (⌊x⌋₊:ℝ)^(1/32:ℝ))
    (hsmall : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (𝒝 (⌊x⌋₊:ℝ))^(A+11) →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError (⌊x⌋₊:ℝ) χ‖ ≤ M*(⌊x⌋₊:ℝ)*(𝒝 (⌊x⌋₊:ℝ))^(-2*A-14)) :
    (∑ q∈𝒠 1 ⌊x^(1/2:ℝ)*(𝒝 x)^(-(A+10))⌋₊,(endpointError x q:ℝ)) ≤
      ((8*M+192028)*(2:ℝ)^A)*x*(𝒝 x)^(-A) := by
  let X : ℕ := ⌊x⌋₊
  let Q : ℕ := ⌊x^(1/2:ℝ)*(𝒝 x)^(-(A+10))⌋₊
  let L : ℝ := 𝒝 (X:ℝ)
  have hX16 : (16:ℝ) ≤ X := by
    change (16:ℝ) ≤ (⌊x⌋₊:ℝ)
    exact_mod_cast hX
  have hX1 : (1:ℝ) ≤ X := by linarith
  have hX0 : (0:ℝ) < X := by linarith
  have hfloor : (X:ℝ) ≤ x := 𝓃 hx
  have hceil : x < (X:ℝ)+1 := 𝒷 x
  have hL1 : 1 ≤ L := by dsimp [L,X]; linarith
  have hL0 : 0 < L := by linarith
  have hloglo : L ≤ 𝒝 x := 𝓋 hX0 hfloor
  have hlogx0 : 0 < 𝒝 x := hL0.trans_le hloglo
  have hloghi : 𝒝 x ≤ 2*L :=
    calc
      _ ≤ 𝒝 (X+1:ℕ) := 𝓋 (hX0.trans_le hfloor) (by push_cast; linarith)
      _ ≤ _ := log_add_one_le_twice (by omega)
  have hroot : x^(1/2:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ) := by
    rw [←𝓚,←𝓚]
    calc
      _ ≤ 𝒢 (4*(X:ℝ)) := 𝓲 (by linarith)
      _ = _ := by rw [𝖒 (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  have hQ : (Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) := by
    calc
      _ ≤ x^(1/2:ℝ)*(𝒝 x)^(-(A+10)) := 𝓃 (by positivity)
      _ ≤ (2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)) := mul_le_mul hroot
        (𝓷 hL0 hloglo (by linarith)) (by positivity) (by positivity)
      _ = _ := by congr 1; congr 1; ring
  have hneg : L^(-A-10) ≤ 1 := by
    simpa only [𝖌] using 𝒨 hL1
      (show -A-10 ≤ 0 by linarith)
  have hQX : Q ≤ X := by
    have hrootsmall : 2*(X:ℝ)^(1/2:ℝ) ≤ X := by
      rw [←𝓚]
      have hs : 𝒢 (X:ℝ) ≤ (X:ℝ)/2 := by
        apply (𝕴 (by positivity)).mpr
        nlinarith
      linarith
    have hh₁ : 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) ≤ 2*(X:ℝ)^(1/2:ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hneg
        (by positivity : 0 ≤ 2*(X:ℝ)^(1/2:ℝ))
    have hh : (Q:ℝ) ≤ X := hQ.trans (hh₁.trans hrootsmall)
    exact_mod_cast hh
  have hnat := endpoint_errors_nat_log_bound hA hM hX hL hpower hQ hsmall
  have hH : (harmonic Q:ℝ) ≤ 2*L := harmonic_le_twice_log hQX hL1
  have habs : L^2 ≤ (X:ℝ)*L^(-A) := by
    convert rpow_absorption_of_exponents (c:=2) hX1 hL1 hpower
      (show A+2 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
  have htotal : (∑ q∈𝒠 1 Q,(endpointError x q:ℝ)) ≤
      (8*M+192028)*(X:ℝ)*L^(-A) := by
    have hh := sum_endpointError_le_floor_add_harmonic hx Q
    have hH2 : (harmonic Q:ℝ)^2 ≤ 4*L^2 := by nlinarith [harmonic_real_nonneg Q]
    nlinarith [hnat,hh,habs,hH2]
  have hlogscale : L^(-A) ≤ (2:ℝ)^A*(𝒝 x)^(-A) := by
    calc
      _ ≤ (𝒝 x/2)^(-A) := 𝓷 (by linarith)
        (by linarith) (by linarith)
      _ = _ := by
        rw [Real.div_rpow (by linarith : 0 ≤ 𝒝 x) (by norm_num : (0:ℝ) ≤ 2), 𝒿 (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
        ring
  apply htotal.trans
  calc
    _ ≤ (8*M+192028)*x*((2:ℝ)^A*(𝒝 x)^(-A)) := by gcongr
    _ = _ := by ring
theorem bombieriVinogradov_of_siegelWalfisz (hs : SiegelWalfisz) : BombieriVinogradov := by
  intro A hA
  obtain ⟨M,hM,x₀,hx₀,hSW⟩ := hs (2*A+14) (A+11) (by linarith) (by linarith)
  refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
  have hf : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have he : ∀ᶠ x : ℝ in atTop,
      (∑ q∈𝒠 1 ⌊x^(1/2:ℝ)*(𝒝 x)^(-(A+10))⌋₊,(endpointError x q:ℝ)) ≤
        ((8*M+192028)*(2:ℝ)^A)*x*(𝒝 x)^(-A) := by
    filter_upwards [eventually_ge_atTop (0:ℝ),
      tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
      (𝓐.comp hf).eventually_ge_atTop 2,
      hf.eventually_ge_atTop x₀,
      hf.eventually (eventually_log_rpow_le_rpow (A+10) (by norm_num : (0:ℝ)<1/32))]
      with x hx hX hL hxsw hp
    apply endpoint_errors_real_log_bound hA hM.le hx hX hL hp
    intro d hd hdL χ hχ
    convert hSW (⌊x⌋₊:ℝ) hxsw d hd hdL χ hχ using 1
    congr 1
    congr 1
    ring
  obtain ⟨z,hz⟩ := eventually_atTop.mp he
  refine ⟨max z 2,by linarith [le_max_right z (2:ℝ)],?_⟩
  intro x hx
  exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex Filter Topology
noncomputable def poleRemovedL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction
noncomputable def primeLogDerivativeRegular {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (poleRemovedL χ) s / poleRemovedL χ s
theorem poleRemovedL_differentiable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Differentiable ℂ (poleRemovedL χ) := by
  unfold poleRemovedL
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · exact DirichletCharacter.differentiable_LFunction hχ
theorem poleRemovedL_ne_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 ≤ s.re) :
    poleRemovedL χ s ≠ 0 := by
  unfold poleRemovedL
  split_ifs with hχ
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [DirichletCharacter.LFunctionTrivChar₁, 𝔐 hs1]
      refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
theorem primeLogDerivativeRegular_analyticAt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : poleRemovedL χ s ≠ 0) :
    AnalyticAt ℂ (primeLogDerivativeRegular χ) s := by
  have h := (poleRemovedL_differentiable χ).analyticAt s
  exact h.deriv.neg.div h hs
theorem primeLogDerivativeRegular_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    primeLogDerivativeRegular χ s =
      LSeries (fun n : ℕ => χ (n : ZMod q) * (𝒞 n : ℂ)) s -
        (if χ = 1 then 1 / (s - 1) else 0) := by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  change LSeries (fun n : ℕ => χ (n : ZMod q) * (𝒞 n : ℂ)) s =
    -deriv (LSeries (fun n : ℕ => χ (n : ZMod q))) s /
      LSeries (fun n : ℕ => χ (n : ZMod q)) s at hL
  rw [hL, ← DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
  by_cases hχ : χ = 1
  · subst χ
    have hn := DirichletCharacter.LFunction_ne_zero_of_one_le_re
      (1 : DirichletCharacter ℂ q) (.inr hs1) hs.le
    simp only [primeLogDerivativeRegular, poleRemovedL, ↓reduceIte]
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
      DirichletCharacter.LFunctionTrivChar₁, 𝔐 hs1]
    change -((s-1)*deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s +
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) /
      ((s-1)*DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) = _
    field_simp
    ring
  · simp [primeLogDerivativeRegular, poleRemovedL, hχ]
end LargePrimeGaps
end OAI
-- DirichletGrowth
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
noncomputable def discrepancyTail (A : ℝ → ℂ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi u, A t * (t:ℂ)^(-(s+1))
lemma discrepancyTail_integrable {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t => A t * (t:ℂ)^(-(s+1))) (Ioi u) := by
  have hp : (-(s+1)).re < -1 := by simp only [neg_re,add_re,one_re]; linarith
  have hi := (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm := (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, 𝒧, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
lemma discrepancyTail_norm_le {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (_hD : 0 ≤ D)
    (_hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖discrepancyTail A u s‖ ≤ D * u^(-s.re)/s.re := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu).const_mul D
  calc
    _ ≤ ∫ t in Ioi u, D*t^(-s.re-1) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re,add_re,one_re,neg_add_rev]
      have he : -1 + -s.re = -s.re-1 := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (𝒵 (hu.trans ht).le _)
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu]
      ring_nf
lemma discrepancyTail_eq_mellin {A : ℝ → ℂ} {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    discrepancyTail A u s = mellin ((Ioi u).indicator A) (-s) := by
  rw [mellin]
  simp_rw [←Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi u ∩ Ioi 0 = Ioi u := Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
  rw [he]
  unfold discrepancyTail
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring
lemma discrepancyTail_differentiableAt {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (discrepancyTail A u) s := by
  let B := (Ioi u).indicator A
  have hm : Measurable B := hA.indicator measurableSet_Ioi
  have hb : ∀ t, ‖B t‖ ≤ D := by
    intro t
    by_cases ht : u < t
    · simpa [B,ht] using hbound t ht
    · simpa [B,ht] using hD
  have hloc : LocallyIntegrableOn B (Ioi 0) :=
    ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
  have htop : B =O[atTop] (fun t : ℝ => t^(-(0:ℝ))) := by
    refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t^(-(-s.re-1))) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B,not_lt.mpr ht.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs : (-s).re < 0) hbot (by simp : -s.re-1 < (-s).re)
  have he : discrepancyTail A u = fun z => mellin B (-z) := funext (discrepancyTail_eq_mellin hu.le)
  rw [he]
  exact hd.comp s differentiableAt_id.neg
open Finset
lemma periodic_sum_norm_le {f : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hp : ∀ n, f (q+n) = f n) (hz : ∑ n ∈ range q, f n = 0)
    (hb : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ q := by
  induction N using 𝖟 with
  | h N ih =>
    by_cases hN : N < q
    · calc
        _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum (fun n _ => hb n)
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · have he : q+(N-q) = N := 𝕻 (not_lt.mp hN)
      rw [←he, sum_range_add, hz, zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma char_sum_range_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ n ∈ range q, χ (n : ZMod q) = 0 := by
  rw [←Fin.sum_univ_eq_sum_range]
  have he := (ZMod.finEquiv q).toEquiv.sum_comp χ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    have hz := he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i : Fin (q+1), χ i) = 0 at hz
    calc
      _ = ∑ i : Fin (q+1), χ (i : Fin (q+1)) := by
        apply 𝒣 rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _ = 0 := hz
lemma char_sum_Icc_norm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (N : ℕ) : ‖∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ ≤ q+1 := by
  have hr := periodic_sum_norm_le (NeZero.pos q)
    (f := fun n => χ (n : ZMod q)) (by intro n; simp)
    (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (N+1)
  have he : ∑ n ∈ range (N+1), χ (n : ZMod q) =
      χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q) := by
    rw [𝖎, ←𝔢 (𝔆 N)]
    simp
  rw [he] at hr
  calc
    _ = ‖(χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)) - χ 0‖ := by congr 1; ring
    _ ≤ ‖χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ + ‖χ 0‖ := norm_sub_le _ _
    _ ≤ q+1 := add_le_add hr (χ.norm_le_one _)
noncomputable def seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) (t : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊t⌋₊, f n) - c*t
lemma measurable_seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) :
    Measurable (seriesDiscrepancy f c) := by
  exact ((measurable_of_countable (fun N : ℕ => ∑ n ∈ Icc 1 N, f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul 𝔡.measurable)
noncomputable def regularSeries (f : ℕ → ℂ) (c : ℂ) (s : ℂ) : ℂ :=
  c+s*discrepancyTail (seriesDiscrepancy f c) 1 s
lemma regularSeries_differentiableAt {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularSeries f c) s := by
  exact (differentiableAt_const c).add (differentiableAt_id.mul
    (discrepancyTail_differentiableAt zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs))
lemma regularSeries_eq_LSeries_sub {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 1 < s.re) :
    regularSeries f c s = LSeries f s - c/(s-1) := by
  have hO : (fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)) := by
    refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
    simp only [𝓑, one_mul, 𝒧]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ) := sum_le_sum (fun n _ => hf n)
      _ ≤ |(n:ℝ)| := by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (zero_lt_one.trans hs)
  have hi := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one
  have he (t : ℝ) (ht : 1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t:ℂ)^(-(s+1)) =
      seriesDiscrepancy f c t * (t:ℂ)^(-(s+1)) + c*(t:ℂ)^(-s) := by
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1 : (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
      nth_rw 1 [←𝕲 (t:ℂ)]
      rw [←𝕳 _ _ ht0]
      congr 1
      ring
    dsimp [seriesDiscrepancy]
    rw [sub_mul, mul_assoc c, ht1]
    ring
  have hs0 : s-1 ≠ 0 := by intro h; have := congrArg 𝓥 h; simp at this; linarith
  have hv : ∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -s+1 = -(s-1) := by ring
    rw [he, neg_div_neg_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_add hiA (hi.const_mul c), integral_const_mul, hv]
  dsimp [regularSeries,discrepancyTail]
  field_simp [hs0]
  ring
lemma sum_Icc_zero_eq {f : ℕ → ℂ} (hf : f 0 = 0) (N : ℕ) :
    ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k := by
  rw [←𝔢 (𝔆 N)]
  simp [hf]
lemma weighted_sum_abel {f : ℕ → ℂ} (hf : f 0 = 0) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : 0 < s.re) :
    ∑ n ∈ Icc 1 N, f n * (n:ℂ)^(-s) =
      (∑ n ∈ Icc 1 N, f n)*(N:ℂ)^(-s) +
        s*∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hd (t:ℝ) (ht : t ∈ Set.Icc 1 (N:ℝ)) :
      HasDerivAt (fun t : ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t := by
    rw [show -(s+1) = -s-1 by ring]
    exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
  have hcont : ContinuousOn (fun t : ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)) := by
    intro t ht
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
  have hi : IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have ha := sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
  have he : (insert 1 (𝒬 1 N) : Finset ℕ) = 𝒠 1 N := by
    ext k
    simp only [𝕍,𝓛,𝒡]
    omega
  have hint : (∫ t in Set.Ioc (1:ℝ) (N:ℝ),
      deriv (fun t:ℝ => (t:ℂ)^(-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊, f k) =
      (-s)*∫ t in (1:ℝ)..N, (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) := by
    rw [intervalIntegral.integral_of_le hNR, ←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
    ring
  simp only [𝔔, 𝓪, 𝔎] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,sum_Icc_zero_eq hf,Finset.Icc_self,sum_singleton] at ha
  conv_lhs => rw [←he,sum_insert (by simp)]
  simp only [𝔔,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring
lemma cpow_sub_eq_mul_intervalIntegral {N : ℝ} (hN : 1 ≤ N) (s : ℂ) :
    (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  by_cases hs : s = 1
  · subst s
    simp
  · have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [𝕣 hN]; simp
    rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
    simp only [𝔎,one_cpow]
    have he : -s+1 = 1-s := by ring
    rw [he]
    field_simp
lemma regularSeries_cutoff {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hf : f 0 = 0)
    (hD : 0 ≤ D) (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    regularSeries f c s = (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) -
      seriesDiscrepancy f c N * (N:ℂ)^(-s) +
      s*discrepancyTail (seriesDiscrepancy f c) N s -
      c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N:ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hp : ∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
      (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
    intro t ht
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
    nth_rw 1 [←𝕲 (t:ℂ)]
    rw [←𝕳 _ _ ht0]
    congr 1
    ring
  have hip : IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N :=
    intervalIntegral.intervalIntegrable_cpow (.inr (by rw [𝕣 hNR]; simp))
  have hiA : IntervalIntegrable (fun t:ℝ => seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint : (∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
      (∫ t in (1:ℝ)..N, seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) +
        c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [𝕣 hNR] at ht
    dsimp [seriesDiscrepancy]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab := weighted_sum_abel hf hN hs
  rw [hint, ←htail] at hab
  have hpow : (N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s) := by
    nth_rw 1 [←𝕲 (N:ℂ)]
    rw [←𝕳 _ _ hn0]
    congr 1
  have hc := cpow_sub_eq_mul_intervalIntegral hNR s
  simp only [𝓪] at hc
  dsimp [regularSeries,discrepancyTail]
  rw [hab]
  simp only [seriesDiscrepancy,𝓢,𝓪]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring
lemma sum_cpow_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {s : ℂ} (hs : 1-ε ≤ s.re) {N : ℕ} (_hN : 1 ≤ N) :
    ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ ≤
      (∑' n : ℕ, (n:ℝ)^(-1-ε)) * (N:ℝ)^(2*ε) := by
  have hsumm : Summable (fun n : ℕ => (n:ℝ)^(-1-ε)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖f n*(n:ℂ)^(-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε) := by
      apply sum_le_sum
      intro n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      have hn0 := zero_lt_one.trans_le hn1
      rw [norm_mul]
      have hn0C : (n:ℂ) = ((n:ℝ):ℂ) := by simp
      rw [hn0C,𝓖 hn0,𝕀]
      calc
        _ ≤ (n:ℝ)^(-s.re) := by
          simpa using mul_le_mul_of_nonneg_right (hf n) (𝒵 hn0.le (-s.re))
        _ ≤ (n:ℝ)^(-1+ε) := 𝒨 hn1 (by linarith)
        _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε) := by rw [←𝒳 hn0]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (𝓭 hn0.le hnN (by positivity))
          (𝒵 hn0.le _)
    _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsumm.sum_le_tsum _ (fun n _ => 𝒵 n.cast_nonneg _))
      (𝒵 N.cast_nonneg _)
lemma norm_intervalIntegral_cpow_le {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N)
    {s : ℂ} (hs : 1-ε ≤ s.re) :
    ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε := by
  have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [𝕣 hN]; simp
  calc
    _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hN
        (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
      rw [𝓖 (zero_lt_one.trans ht.1),𝕀]
      exact 𝒨 ht.1.le (by linarith)
    _ = (N^ε-1)/ε := by
      rw [integral_rpow (.inl (by linarith : -1 < -1+ε))]
      have he : -1+ε+1 = ε := by ring
      simp [he]
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hε.le
lemma regularSeries_norm_cutoff {f : ℕ → ℂ} {c : ℂ} {D ε : ℝ}
    (hf0 : f 0 = 0) (hf : ∀ n, ‖f n‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D)
    (hε : 0 < ε) (hε1 : ε ≤ 1/2) {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 1-ε ≤ s.re) (hNs : D*(1+‖s‖) ≤ N) :
    ‖regularSeries f c s‖ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNP := zero_lt_one.trans_le hNR
  have hs0 : 0 < s.re := by linarith
  have hhalf : 1/2 ≤ s.re := by linarith
  have htail := discrepancyTail_norm_le hNP hD (measurable_seriesDiscrepancy f c)
    (fun t ht => hb t (hNR.trans ht.le)) hs0
  have hboundary : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re) := by
    rw [norm_mul, ←𝓪 N, 𝓖 hNP,𝕀]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (𝒵 hNP.le _)
  have hsmall : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
      ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖ ≤ 2*(N:ℝ)^ε := by
    have ht : D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re) := by
      apply (div_le_iff₀ hs0).mpr
      have hn := 𝒵 hNP.le (-s.re)
      nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
    have he : (N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε := by
      nth_rw 1 [←𝓑 (N:ℝ)]
      rw [←𝒳 hNP]
      apply 𝒨 hNR
      linarith
    calc
      _ ≤ D*(N:ℝ)^(-s.re) + ‖s‖*(2*D*(N:ℝ)^(-s.re)) := by
        nth_rw 2 [norm_mul]
        exact add_le_add hboundary (mul_le_mul_of_nonneg_left (htail.trans ht) (norm_nonneg s))
      _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re) := by
        have hcoeff : D+2*‖s‖*D ≤ 2*(N:ℝ) := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (𝒵 hNP.le (-s.re))]
      _ ≤ _ := by nlinarith [he]
  have hi : ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by
      simpa using norm_intervalIntegral_cpow_le hε hNR hs)
  have hp : (N:ℝ)^ε ≤ (N:ℝ)^(2*ε) := 𝒨 hNR (by linarith)
  rw [regularSeries_cutoff hf0 hD (fun t ht => hb t ht.le) hN hs0]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ +
        (‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
        ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
        ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := by
      calc
        _ ≤ ‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s) +
             s*discrepancyTail (seriesDiscrepancy f c) N s‖ +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := norm_sub_le _ _
        _ ≤ (‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
             ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by
          have htri := norm_sub_le (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) (seriesDiscrepancy f c N * (N:ℂ)^(-s))
          linarith
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^ε+(N:ℝ)^ε/ε := add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) hsmall) hi
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε := by
        linarith [div_le_div_of_nonneg_right hp hε.le]
    _ = _ := by ring
lemma regularSeries_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖regularSeries f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  let K₀ := (∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε
  have hK₀ : 0 < K₀ := by
    have ht : 0 ≤ ∑' n : ℕ, (n:ℝ)^(-1-ε) := tsum_nonneg (fun n => 𝒵 n.cast_nonneg _)
    dsimp [K₀]
    positivity
  refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
  intro f c D hf0 hf hc hD hb s hs
  let B := (D+1)*(‖s‖+2)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [norm_nonneg s]
  let N := ⌈B⌉₊
  have hBN : B ≤ (N:ℝ) := 𝖃 B
  have hN : 1 ≤ N := by exact_mod_cast (hB.trans hBN)
  have hN2 : (N:ℝ) ≤ 2*B := by
    have := Ğ (zero_lt_one.trans_le hB).le
    change (N:ℝ) < B+1 at this
    linarith
  have hcut := regularSeries_norm_cutoff hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _ ≤ K₀*(N:ℝ)^(2*ε) := hcut
    _ ≤ K₀*(2*B)^(2*ε) := mul_le_mul_of_nonneg_left
      (𝓭 N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _ := by rw [𝓬 (by norm_num) (by linarith : 0 ≤ B)]; ring
def positiveCoefficients (f : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else f n
lemma positiveCoefficients_zero (f : ℕ → ℂ) : positiveCoefficients f 0 = 0 := by simp [positiveCoefficients]
lemma positiveCoefficients_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖positiveCoefficients f n‖ ≤ 1 := by
  by_cases hn : n=0 <;> simp [positiveCoefficients,hn,hf]
lemma sum_positiveCoefficients (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, positiveCoefficients f n = ∑ n ∈ Icc 1 N, f n := by
  apply sum_congr rfl
  intro n hn
  simp [positiveCoefficients,show n ≠ 0 from Ă (mem_Icc.mp hn).1]
lemma LSeries_positiveCoefficients (f : ℕ → ℂ) (s : ℂ) :
    LSeries (positiveCoefficients f) s = LSeries f s := by
  apply LSeries_congr
  intro n hn
  simp [positiveCoefficients,hn]
lemma discrepancy_character_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (t : ℝ) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) 0 t‖ ≤ q+1 := by
  simpa [seriesDiscrepancy,sum_positiveCoefficients] using char_sum_Icc_norm_le hχ ⌊t⌋₊
lemma discrepancy_constant_bound {t : ℝ} (ht : 1 ≤ t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun _ => 1)) 1 t‖ ≤ 1 := by
  simp only [seriesDiscrepancy,sum_positiveCoefficients,𝕎,nsmul_eq_mul,
    mul_one,𝕅,ģ,one_mul]
  rw [←𝓪,←𝔍,𝒱,𝒧]
  have ht0 := (show (0:ℝ) ≤ t by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr (𝓃 ht0))]
  have := 𝒷 t
  linarith
lemma regularSeries_character_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 s = χ.LFunction s := by
  let f := positiveCoefficients (fun n => χ (n : ZMod q))
  have hfrac : AnalyticOnNhd ℂ (regularSeries f 0) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro s hs
    exact (regularSeries_differentiableAt (by positivity : (0:ℝ) ≤ q+1)
      (fun t _ => discrepancy_character_bound hχ t) hs).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ χ.LFunction {s : ℂ | 0 < s.re} :=
    fun s _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have he : regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
      (by positivity : (0:ℝ) ≤ q+1) (fun t _ => discrepancy_character_bound hχ t) hz]
    simp only [zero_div,sub_zero]
    rw [LSeries_positiveCoefficients,DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma LFunction_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
  have he := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
  rw [regularSeries_character_eq hχ (by linarith)] at he
  convert he using 1
  congr 3
  ring
lemma regularSeries_deriv_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖deriv (regularSeries f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
  intro f c D hf0 hf hc hD hb s hs
  have hε2 : 0 < ε/2 := by positivity
  have hre (z:ℂ) (hz : dist z s ≤ ε/2) : 1-ε ≤ z.re := by
    have hd := 𝓇 (s-z)
    rw [𝔊,←dist_eq_norm,dist_comm] at hd
    linarith
  have hd : DiffContOnCl ℂ (regularSeries f c) (Metric.ball s (ε/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    exact (regularSeries_differentiableAt hD (fun t ht => hb t ht.le) (by
      have := hre z (Metric.mem_closedBall.mp hz)
      linarith)).differentiableWithinAt
  have hbnd (z:ℂ) (hz : z ∈ Metric.sphere s (ε/2)) :
      ‖regularSeries f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε) := by
    have hdist := Metric.mem_sphere.mp hz
    have hzR := hre z hdist.le
    have hnorm : ‖z‖+2 ≤ 2*(‖s‖+2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z-s) s
      rw [hdist] at this
      nlinarith [norm_nonneg s]
    calc
      _ ≤ K*((D+1)*(‖z‖+2))^(2*ε) := h f c D hf0 hf hc hD hb z hzR
      _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε) := mul_le_mul_of_nonneg_left
        (𝓭 (by positivity) (by nlinarith) (by positivity)) hK.le
      _ = _ := by rw [𝓬 (by positivity) (by positivity)]; ring
  have hder := 𝕁 hε2 hd hbnd
  convert hder using 1
  ring
end LargePrimeGaps
end OAI
-- TaylorBounds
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
lemma power_series_tail_bound {a : ℕ → ℝ} {M r z : ℝ} (_hM : 0 ≤ M)
    (hr : 0 < r) (hz : 0 ≤ z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (N : ℕ) :
    |∑' n : ℕ, a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r) := by
  have hρ : 0 ≤ z/r := div_nonneg hz hr.le
  have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
  have hg := (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
  have hbound (n : ℕ) : ‖a (n+N)*z^(n+N)‖ ≤ (M*(z/r)^N)*(z/r)^n := by
    rw [𝒧,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    calc
      _ ≤ (M/r^(n+N))*z^(n+N) := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hz _)
      _ = M*(z/r)^(n+N) := by rw [div_pow]; ring
      _ = _ := by rw [pow_add]; ring
  have hn := hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  calc
    _ = ‖∑' n : ℕ, a (n+N)*z^(n+N)‖ := (𝒧 _).symm
    _ ≤ ∑' n : ℕ, ‖a (n+N)*z^(n+N)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (M*(z/r)^N)*(z/r)^n := hn.tsum_le_tsum hbound hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl
lemma residue_lower_bound_of_taylor {a : ℕ → ℝ} {R M r z : ℝ} {N : ℕ}
    (hM : 0 ≤ M) (hr : 0 < r) (hz : 1 < z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (ha0 : 1-R ≤ a 0)
    (ha : ∀ n, -R ≤ a n) (hN : 1 ≤ N)
    (hvalue : (∑' n : ℕ, a n*z^n) ≤ R/(z-1))
    (htail : M*(z/r)^N/(1-z/r) ≤ 1/2) :
    (z-1)/2 ≤ R*z^N := by
  have heach : ∀ n, (if n=0 then 1 else (0:ℝ)) - R*z^n ≤ a n*z^n := by
    intro n
    by_cases hn : n=0
    · simpa [hn] using ha0
    · simp only [hn,↓reduceIte,zero_sub]
      nlinarith [mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
  have hsum := 𝒥 (s := range N) (fun n _ => heach n)
  have hzero : (∑ n ∈ range N, if n=0 then 1 else (0:ℝ)) = 1 := by
    simp [show 0 < N by omega]
  rw [sum_sub_distrib,hzero,←mul_sum] at hsum
  have htail' := power_series_tail_bound hM hr (zero_lt_one.trans hz).le hzr hb N
  have ht : -(1/2:ℝ) ≤ ∑' n : ℕ, a (n+N)*z^(n+N) := by
    have := (abs_le.mp (htail'.trans htail)).1
    linarith
  have hs : Summable (fun n : ℕ => a n*z^n) := by
    have hρ : 0 ≤ z/r := by positivity
    have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
    apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
    intro n
    rw [𝒧,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
    calc
      _ ≤ (M/r^n)*z^n := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
      _ = M*(z/r)^n := by rw [div_mul_eq_mul_div,div_pow]; ring
  have hdecomp := hs.sum_add_tsum_nat_add N
  have hm : 1/2 ≤ R/(z-1)+R*(∑ n ∈ range N, z^n) := by linarith
  have hgeom := geom_sum_mul z N
  have hv := (le_div_iff₀ (sub_pos.mpr hz)).mp
    (show (1/2:ℝ) ≤ (R+R*(∑ n ∈ range N, z^n)*(z-1))/(z-1) from by
      rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
      exact hm)
  have hid : R+R*(∑ n ∈ range N, z^n)*(z-1) = R*z^N := by
    rw [mul_assoc R, hgeom]
    ring
  rw [hid] at hv
  linarith
noncomputable def signedTaylorCoeff (H : ℂ → ℂ) (n : ℕ) : ℝ :=
  (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma signedTaylorCoeff_hasSum {H : ℂ → ℂ} {r z : ℝ}
    (hf : DifferentiableOn ℂ H (Metric.ball 2 r)) (hz : |z| < r) :
    HasSum (fun n => signedTaylorCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re := by
  have hmem : ((2-z:ℝ):ℂ) ∈ Metric.ball (2:ℂ) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
    simpa [he,𝒱,𝒧] using hz
  have hs := (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM 𝕕
  change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
    ((((2-z:ℝ):ℂ)-2)^n * iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
  convert hs using 1
  funext n
  dsimp [signedTaylorCoeff]
  have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
  rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n * (z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
  have hmul : (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
      ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n := by ring
  rw [hmul]
  simp only [←Complex.ofReal_pow,𝔋,𝓎,𝓩,
    mul_zero,sub_zero]
lemma signedTaylorCoeff_norm_bound {H : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ H (Metric.ball 2 r))
    (hb : ∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n : ℕ) :
    |signedTaylorCoeff H n| ≤ M/r^n := by
  have hder := 𝔱 n hr hf hb
  have hfact : (n.factorial:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖ := Complex.abs_re_le_norm _
    _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖ := by simp [norm_pow]
    _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n) := by gcongr
    _ = _ := by field_simp
lemma signedTaylorCoeff_pole (R : ℝ) (n : ℕ) :
    signedTaylorCoeff (fun s : ℂ => (R:ℂ)/(s-1)) n = R := by
  unfold signedTaylorCoeff
  simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
  have hi : iteratedDeriv n (fun s : ℂ => (s-1)⁻¹) 2 = (-1:ℂ)^n*n.factorial := by
    rw [iteratedDeriv_eq_iterate]
    simpa only [one_mul,one_pow, show (2:ℂ)-1=1 by norm_num, one_zpow,mul_one] using
      congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
  rw [hi]
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : (-1:ℂ)^n*(-1:ℂ)^n = 1 := by rw [←mul_pow]; simp
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial)) = R := by
    calc
      _ = ((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial) := by ring
      _ = _ := by rw [hp,inv_mul_cancel₀ hf]; ring
  rw [he,𝓎]
lemma signedTaylorCoeff_sub {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 2)
    (hG : AnalyticAt ℂ G 2) (n : ℕ) :
    signedTaylorCoeff (fun s => F s-G s) n = signedTaylorCoeff F n-signedTaylorCoeff G n := by
  unfold signedTaylorCoeff
  have hd := iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
  change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
  rw [hd,mul_sub,𝔊]
open scoped ComplexOrder in
lemma signedTaylorCoeff_LSeries_nonneg {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) (n : ℕ) :
    0 ≤ signedTaylorCoeff (LSeries a) n := by
  have h := LSeries.iteratedDeriv_alternating ha hc n
  have hf : (0:ℝ) ≤ (n.factorial:ℝ)⁻¹ := by positivity
  have hr := (Complex.nonneg_iff.mp h).1
  unfold signedTaylorCoeff
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
      (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2) := by ring
  rw [he]
  simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma LSeries_two_re_ge_one {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (ha1 : 1 ≤ a 1) (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) :
    1 ≤ (LSeries a 2).re := by
  have hs : LSeriesSummable a 2 := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
  have hl := hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
  have hterm : LSeries.term a 2 1 = a 1 := by simp
  rw [hterm] at hl
  exact (Complex.le_def.mp (ha1.trans hl)).1
open scoped ComplexOrder in
lemma signedTaylorCoeff_regular_nonneg {H : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ}
    (ha : ∀ n, 0 ≤ a n) (ha1 : 1 ≤ a 1)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ))
    (he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
    1-R ≤ (H 2).re ∧ ∀ n, -R ≤ signedTaylorCoeff H n := by
  have hL : AnalyticAt ℂ (LSeries a) 2 := LSeries_analyticOnNhd a 2 (by simpa using hc)
  have hP : AnalyticAt ℂ (fun s : ℂ => (R:ℂ)/(s-1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  constructor
  · rw [he.self_of_nhds]
    have h := LSeries_two_re_ge_one ha ha1 hc
    simp only [show (2:ℂ)-1=1 by norm_num,div_one,𝔊,𝓎]
    linarith
  · intro n
    unfold signedTaylorCoeff
    rw [he.iteratedDeriv_eq]
    change -R ≤ signedTaylorCoeff (fun s => LSeries a s-(R:ℂ)/(s-1)) n
    rw [signedTaylorCoeff_sub hL hP,signedTaylorCoeff_pole]
    linarith [signedTaylorCoeff_LSeries_nonneg ha hc n]
lemma residue_polynomial_lower {a : ℕ → ℝ} {R A Q z ε : ℝ}
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 12*A ≤ Q)
    (hz : 1 < z) (hz1 : z ≤ 5/4) (hzε : 60*(z-1) ≤ ε)
    (hb : ∀ n, |a n| ≤ (A*Q^4)/(3/2)^n)
    (ha0 : 1-R ≤ a 0) (ha : ∀ n, -R ≤ a n)
    (hv : (∑' n : ℕ, a n*z^n) ≤ R/(z-1)) :
    ((z-1)/(2*z))*Q^(-ε) ≤ R := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hlogQ : 0 < 𝒝 Q := 𝓦 (by linarith)
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < 𝒝 z := 𝓦 hz
  let N : ℕ := ⌈60*𝒝 Q⌉₊
  have hNlo : 60*𝒝 Q ≤ (N:ℝ) := 𝖃 _
  have hNhi : (N:ℝ) < 60*𝒝 Q+1 := Ğ (by positivity)
  have hN : 1 ≤ N := by
    have : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact_mod_cast (show 1 ≤ N from 𝔕.mpr (by exact_mod_cast this.ne'))
  have hρ : 0 ≤ z/(3/2) := by positivity
  have hρ1 : z/(3/2) ≤ 5/6 := by linarith
  have hlogρ : 𝒝 (5/6:ℝ) ≤ -(1/6:ℝ) := by
    have := 𝕇 (by norm_num : (0:ℝ) < 5/6)
    linarith
  have hdecay : (z/(3/2))^N ≤ Q^(-10:ℝ) := by
    calc
      _ ≤ (5/6:ℝ)^N := pow_le_pow_left₀ hρ hρ1 N
      _ = 𝔵 (𝒝 (5/6:ℝ)*(N:ℝ)) := by
        rw [←𝔅,𝔟 (by norm_num : (0:ℝ) < 5/6)]
      _ ≤ 𝔵 (𝒝 Q*(-10)) := by
        apply 𝖅.mpr
        have hN0 : (0:ℝ) ≤ N := 𝒩 N
        nlinarith [mul_le_mul_of_nonneg_right hlogρ hN0]
      _ = _ := (𝔟 hQ0 _).symm
  have htail : (A*Q^4)*(z/(3/2))^N/(1-z/(3/2)) ≤ 1/2 := by
    have hden : 0 < 1-z/(3/2) := by linarith
    have hpow : Q^4*Q^(-10:ℝ) ≤ Q⁻¹ := by
      calc
        _ = Q^(-6:ℝ) := by
          rw [←𝔅,←𝒳 hQ0]
          norm_num
        _ ≤ Q^(-1:ℝ) := 𝒨 hQ1 (by norm_num)
        _ = Q⁻¹ := Real.rpow_neg_one Q
    have hp : (A*Q^4)*(z/(3/2))^N ≤ A/Q := by
      calc
        _ ≤ (A*Q^4)*Q^(-10:ℝ) := mul_le_mul_of_nonneg_left hdecay (by positivity)
        _ ≤ A*Q⁻¹ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hA
        _ = _ := by rw [div_eq_mul_inv]
    have hAQ : A/Q ≤ 1/12 := (div_le_iff₀ hQ0).mpr (by linarith)
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hres := residue_lower_bound_of_taylor (by positivity : (0:ℝ) ≤ A*Q^4)
    (by norm_num : (0:ℝ) < 3/2) hz (by linarith : z < 3/2) hb ha0 ha hN hv htail
  have hzpow : z^N ≤ z*Q^ε := by
    have hlogz' : 60*𝒝 z ≤ ε := by
      have := 𝕇 hz0
      linarith
    calc
      _ = 𝔵 (𝒝 z*(N:ℝ)) := by rw [←𝔅,𝔟 hz0]
      _ ≤ 𝔵 (𝒝 z+(𝒝 Q)*ε) := by
        apply 𝖅.mpr
        have h1 := mul_le_mul_of_nonneg_left hNhi.le hlogz.le
        have h2 := mul_le_mul_of_nonneg_left hlogz' hlogQ.le
        nlinarith
      _ = _ := by rw [Real.exp_add,Real.exp_log hz0,𝔟 hQ0]
  have hR : 0 ≤ R := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h (pow_pos hz0 N)
    linarith
  have hres' : (z-1)/2 ≤ R*(z*Q^ε) := hres.trans (mul_le_mul_of_nonneg_left hzpow hR)
  rw [𝒿 hQ0.le,←div_eq_mul_inv]
  apply (div_le_iff₀ (𝒺 hQ0 ε)).mpr
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*z)).mpr
  nlinarith
open Complex Filter Topology Finset Set MeasureTheory
noncomputable def zetaRegular : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun _ => 1)) 1
lemma zetaRegular_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaRegular s :=
  regularSeries_differentiableAt zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs
lemma zetaRegular_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  rw [zetaRegular,regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (by simp))
    zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs,LSeries_positiveCoefficients]
  rw [show (fun _ : ℕ => (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma poleRemovedZeta_eq {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s-1)*zetaRegular s+1 := by
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {s : ℂ | 0 < s.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hG : AnalyticOnNhd ℂ (fun s : ℂ => (s-1)*zetaRegular s+1) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro z hz
    exact (((differentiableAt_id.sub_const 1).mul (zetaRegular_differentiableAt hz)).add_const 1).differentiableWithinAt
  have he : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
      fun s : ℂ => (s-1)*zetaRegular s+1 := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    have hz1 : z ≠ 1 := by intro h; simp [h] at hz
    rw [DirichletCharacter.LFunctionTrivChar₁,𝔐 hz1,
      DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
      zetaRegular_eq_of_one_lt_re hz]
    field_simp
    ring
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) he hs
lemma zetaRegular_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  have h := poleRemovedZeta_eq hs
  rw [DirichletCharacter.LFunctionTrivChar₁,𝔐 hs1,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] at h
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr hs1
  apply (mul_left_cancel₀ hn)
  rw [mul_sub,mul_div_cancel₀ _ hn]
  linear_combination -h
lemma regularSeries_norm_simple {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖regularSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re := by
  have h := discrepancyTail_norm_le zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  simp only [Real.one_rpow,mul_one] at h
  calc
    _ ≤ ‖c‖+‖s*discrepancyTail (seriesDiscrepancy f c) 1 s‖ := norm_add_le _ _
    _ ≤ ‖c‖+‖s‖*(D/s.re) := by rw [norm_mul]; gcongr
    _ = _ := by ring
lemma closedBall_two_re_norm {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4 := by
  have hd := Metric.mem_closedBall.mp hs
  have hr := 𝓇 ((2:ℂ)-s)
  rw [𝔊,←dist_eq_norm,dist_comm] at hr
  have hn : ‖s‖ ≤ dist s 2+‖(2:ℂ)‖ := by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
  norm_num at hr hn
  constructor <;> linarith
lemma zetaRegular_norm_le_seventeen {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖zetaRegular s‖ ≤ 17 := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have h := regularSeries_norm_simple zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hp
  change ‖zetaRegular s‖ ≤ _ at h
  norm_num at h
  have hq : ‖s‖/s.re ≤ 16 := (div_le_iff₀ hp).mpr (by linarith)
  linarith
lemma LFunction_norm_polynomial {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1) := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have hb := regularSeries_norm_simple (by positivity : (0:ℝ) ≤ q+1)
    (fun t _ => discrepancy_character_bound hχ t) hp
  rw [regularSeries_character_eq hχ hp] at hb
  simp only [norm_zero,zero_add] at hb
  apply hb.trans
  apply (div_le_iff₀ hp).mpr
  nlinarith [𝒩 (α:=ℝ) q]
noncomputable def regularizedZetaProduct (P : ℂ → ℂ) (s : ℂ) : ℂ :=
  zetaRegular s*P s+dslope P 1 s
lemma regularizedZetaProduct_differentiableOn {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) :
    DifferentiableOn ℂ (regularizedZetaProduct P) {s : ℂ | 0 < s.re} := by
  have hs : {s : ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hd := (Complex.differentiableOn_dslope hs).mpr hP
  have hz : DifferentiableOn ℂ zetaRegular {s : ℂ | 0 < s.re} :=
    fun s hs => (zetaRegular_differentiableAt hs).differentiableWithinAt
  exact (hz.mul hP).add hd
lemma regularizedZetaProduct_eq {P : ℂ → ℂ} {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    regularizedZetaProduct P s = riemannZeta s*P s-P 1/(s-1) := by
  rw [regularizedZetaProduct,zetaRegular_eq hs hs1,dslope_of_ne P hs1,slope_def_field]
  ring
lemma regularizedZetaProduct_bound {P : ℂ → ℂ} {B : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) (_hB : 0 ≤ B)
    (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
    DiffContOnCl ℂ (regularizedZetaProduct P) (Metric.ball 2 (3/2:ℝ)) ∧
      ∀ s ∈ Metric.closedBall (2:ℂ) (3/2:ℝ), ‖regularizedZetaProduct P s‖ ≤ 21*B := by
  have hsRe (s : ℂ) (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) : 0 < s.re := by
    have := (closedBall_two_re_norm hs).1
    linarith
  have hder (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖deriv P s‖ ≤ 4*B := by
    have hsub : Metric.closedBall s (1/4:ℝ) ⊆ Metric.closedBall (2:ℂ) (7/4:ℝ) := by
      intro z hz
      have hdist := dist_triangle z s (2:ℂ)
      have hz' := Metric.mem_closedBall.mp hz
      have hs' := Metric.mem_closedBall.mp hs
      apply Metric.mem_closedBall.mpr
      linarith
    have hdiff : DiffContOnCl ℂ P (Metric.ball s (1/4:ℝ)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num : (1/4:ℝ) ≠ 0)]
      exact hP.mono (fun z hz => hsRe z (hsub hz))
    have h := 𝕁 (by norm_num : (0:ℝ) < 1/4)
      hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
    convert h using 1; ring
  have hone : (1:ℂ) ∈ Metric.closedBall (2:ℂ) (3/2:ℝ) := by
    norm_num [Metric.mem_closedBall,dist_eq_norm]
  have hdslope (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖dslope P 1 s‖ ≤ 4*B := by
    by_cases hs1 : s = 1
    · subst s
      simpa only [dslope_same] using hder 1 hone
    · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
      have hd := (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hP z (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
          ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
            (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
  constructor
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (3/2:ℝ) ≠ 0)]
    exact (regularizedZetaProduct_differentiableOn hP).mono
      (fun z hz => hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))
  · intro s hs
    have hs' := Metric.closedBall_subset_closedBall (by norm_num : (3/2:ℝ) ≤ 7/4) hs
    calc
      _ ≤ ‖zetaRegular s*P s‖+‖dslope P 1 s‖ := norm_add_le _ _
      _ ≤ 17*B+4*B := by rw [norm_mul]; gcongr; exact zetaRegular_norm_le_seventeen hs'; exact hb s hs'; exact hdslope s hs
      _ = _ := by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def PrimePowerEq (p : ℕ) (f g : ArithmeticFunction ℂ) : Prop :=
  ∀ k : ℕ, f (p^k) = g (p^k)
lemma PrimePowerEq.refl (p : ℕ) (f : ArithmeticFunction ℂ) : PrimePowerEq p f f := fun _ => rfl
lemma PrimePowerEq.mul {p : ℕ} (hp : p.Prime) {f f' g g' : ArithmeticFunction ℂ}
    (hf : PrimePowerEq p f f') (hg : PrimePowerEq p g g') : PrimePowerEq p (f*g) (f'*g') := by
  intro k
  simp only [𝓒]
  apply 𝒣 rfl
  intro x hx
  obtain ⟨i,hi,hxi⟩ := (Ī hp).mp (𝒶.mp
    (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
  obtain ⟨j,hj,hxj⟩ := (Ī hp).mp (𝒶.mp
    (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
  rw [hxi,hxj,hf,hg]
lemma primePower_zeta {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (𝒪 : ArithmeticFunction ℂ) (p^k) = 1 := by
  simp [hp.ne_zero]
lemma primePower_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (1 : ArithmeticFunction ℂ) (p^k) = (0:ℂ)^k := by
  cases k with
  | zero => simp
  | succ k =>
    have hn : p^(k+1) ≠ 1 := by
      have h : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (by omega)
      omega
    simp [hp.ne_one]
lemma primePower_character {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) (k : ℕ) :
    toArithmeticFunction (χ ·) (p^k) = χ (p : ZMod q)^k := by
  simp [toArithmeticFunction,hp.ne_zero]
lemma arithmetic_convolution_nonneg {f g : ArithmeticFunction ℂ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (n : ℕ) : 0 ≤ (f*g) n := by
  rw [𝓒]
  exact 𝒻 (fun x _ => mul_nonneg (hf x.1) (hg x.2))
noncomputable def biquadraticCoefficients {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) : ArithmeticFunction ℂ := 𝒪 * toArithmeticFunction (χ ·) * toArithmeticFunction (ψ ·) *
    (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma biquadraticCoefficients_multiplicative {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    (biquadraticCoefficients χ ψ).IsMultiplicative := by
  exact ((isMultiplicative_zeta.natCast.mul (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ)).mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction χ).pmul (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ))
lemma biquadraticCoefficients_comm {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    biquadraticCoefficients χ ψ = biquadraticCoefficients ψ χ := by
  unfold biquadraticCoefficients
  rw [ı]
  ring
lemma biquadratic_prime_zero {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 0) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) ψ.zetaMul := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) 1 := by
    intro k
    rw [primePower_character χ hp, hχ,primePower_one hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1 := by
    intro k
    rw [𝓿,primePower_character χ hp,primePower_character ψ hp,
      hχ,←mul_pow,zero_mul,primePower_one hp]
  have h := ((PrimePowerEq.refl p (𝒪 : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  simpa only [mul_one,biquadraticCoefficients,DirichletCharacter.zetaMul] using h
lemma biquadratic_prime_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (ψ.zetaMul*ψ.zetaMul) := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) 𝒪 := by
    intro k
    rw [primePower_character χ hp,hχ,one_pow,primePower_zeta hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      (toArithmeticFunction (ψ ·)) := by
    intro k
    rw [𝓿,primePower_character χ hp,hχ,one_pow,one_mul]
  have h := ((PrimePowerEq.refl p (𝒪 : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  have he : (𝒪 : ArithmeticFunction ℂ)*𝒪*
      toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h
lemma biquadratic_prime_neg_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = -1) (hψ : ψ (p : ZMod r) = -1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (χ.zetaMul*χ.zetaMul) := by
  have hg : PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)) := by
    intro k
    rw [primePower_character ψ hp,primePower_character χ hp,hχ,hψ]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      𝒪 := by
    intro k
    rw [𝓿,primePower_character χ hp,primePower_character ψ hp,
      hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
  have h := ((PrimePowerEq.refl p (𝒪 : ArithmeticFunction ℂ)).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
  have he : (𝒪 : ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
      toArithmeticFunction (χ ·)*𝒪 = χ.zetaMul*χ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h
lemma biquadraticCoefficients_nonneg {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) (n : ℕ) :
    0 ≤ biquadraticCoefficients χ ψ n := by
  have hp (p : ℕ) (hp : p.Prime) (k : ℕ) : 0 ≤ biquadraticCoefficients χ ψ (p^k) := by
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
      Finsupp.prod, Nat.support_factorization] using Đ (fun p hp' => hp p (𝔑 hp') _)
end LargePrimeGaps
end OAI
-- SiegelBounds
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma quadratic_character_im {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ^2=1)
    (a : ZMod q) : (χ a).im = 0 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma regularSeries_im_zero {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, (f n).im=0) (hc : c.im=0) (hD : 0 ≤ D)
    (hb : ∀ t, 1<t → ‖seriesDiscrepancy f c t‖ ≤ D) {x : ℝ} (hx : 0<x) :
    (regularSeries f c x).im=0 := by
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (show 0<(x:ℂ).re from hx)
  have he : (discrepancyTail (seriesDiscrepancy f c) 1 x).im=0 := by
    unfold discrepancyTail
    change RCLike.im (∫ t in Ioi (1:ℝ), seriesDiscrepancy f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
    rw [←integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : ((t:ℂ)^(-((x:ℂ)+1))).im=0 := by
      rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
        ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le : 0≤t)]
      rfl
    change (seriesDiscrepancy f c t * (t:ℂ)^(-((x:ℂ)+1))).im=0
    rw [𝓸,hp,mul_zero,zero_add]
    have hz : (seriesDiscrepancy f c t).im=0 := by simp [seriesDiscrepancy,𝓸,hc,hf]
    rw [hz,zero_mul]
  simp [regularSeries,𝓸,hc,he]
lemma quadratic_LFunction_im {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) {x : ℝ} (hx : 0<x) : (χ.LFunction x).im=0 := by
  rw [←regularSeries_character_eq hχ hx]
  apply regularSeries_im_zero _ (by simp) (by positivity : (0:ℝ)≤q+1)
    (fun t _ => discrepancy_character_bound hχ t) hx
  intro n
  simp only [positiveCoefficients]
  split_ifs <;> simp [quadratic_character_im hχ2]
lemma LSeries_character_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s := by
  apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
  exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma LSeries_character_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeries (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma LSeries_zeta_complex_eq {s : ℂ} (hs : 1<s.re) :
    LSeries (𝒪 : ArithmeticFunction ℂ) s=riemannZeta s := by
  rw [←LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  intro n hn
  simp [hn]
lemma LSeries_zetaMul_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) : LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s := by
  have hz : LSeriesSummable (𝒪 : ArithmeticFunction ℂ) s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
    intro n hn
    simp [hn]
  rw [DirichletCharacter.zetaMul,𝓵 hz
    (LSeries_character_summable χ hs),LSeries_character_eq χ hs,LSeries_zeta_complex_eq hs]
open scoped ComplexOrder in
lemma quadratic_LFunction_re_pos_of_one_lt {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ^2=1) {x : ℝ} (hx : 1<x) :
    0<(χ.LFunction x).re := by
  have hp := LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ2)
    (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
    (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
  rw [LSeries_zetaMul_eq χ hx] at hp
  have hr := (Complex.pos_iff.mp hp).1
  rw [𝔋,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
  exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma quadratic_LFunction_re_pos_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) : 0<(χ.LFunction 1).re := by
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    𝕕.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      𝔡)
  have hn : 0≤(χ.LFunction 1).re := by
    apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (quadratic_LFunction_re_pos_of_one_lt hχ2 hx).le
  refine lt_of_le_of_ne hn ?_
  intro he
  apply DirichletCharacter.LFunction_apply_one_ne_zero hχ
  apply 𝖕
  · simpa using he.symm
  · simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one
lemma quadratic_LFunction_re_pos_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β : ℝ} (hβ : 0<β) (hβ1 : β≤1)
    (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) : 0<(χ.LFunction β).re := by
  by_contra! hn
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    𝕕.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      𝔡)
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc hβ1 hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
      ⟨hn,(quadratic_LFunction_re_pos_one hχ hχ2).le⟩)
  apply hz x hx
  apply 𝖕
  · simpa using hxe
  · simpa using quadratic_LFunction_im hχ hχ2 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
noncomputable def productCharacter {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q*r) :=
  χ.changeLevel (dvd_mul_right q r) * ψ.changeLevel (dvd_mul_left r q)
lemma changeLevel_natCast {q m : ℕ} (χ : DirichletCharacter ℂ q) (hqm : q∣m)
    {n : ℕ} (hn : n.Coprime m) :
    χ.changeLevel hqm (n : ZMod m)=χ (n : ZMod q) := by
  have h := χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
  simp only [ZMod.coe_unitOfCoprime] at h
  rw [ZMod.cast_natCast hqm] at h
  exact h
lemma productCharacter_apply {q r n : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : productCharacter χ ψ (n : ZMod (q*r))=
      χ (n : ZMod q)*ψ (n : ZMod r) := by
  by_cases hn : n.Coprime (q*r)
  · simp only [productCharacter,MulChar.mul_apply,changeLevel_natCast _ _ hn]
  · rw [MulChar.map_nonunit _ (by rwa [𝓧])]
    by_cases hq : n.Coprime q
    · have hr : ¬n.Coprime r := fun hr => hn (hq.mul_right hr)
      rw [ψ.map_nonunit (by rwa [𝓧]),mul_zero]
    · rw [χ.map_nonunit (by rwa [𝓧]),zero_mul]
lemma productCharacter_quadratic {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) :
    (productCharacter χ ψ)^2=1 := by
  simp [productCharacter,mul_pow,←map_pow,hχ,hψ]
lemma productCharacter_ne_one_of_levels_ne {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hψ2 : ψ^2=1) (hqr : q≠r) :
    productCharacter χ ψ≠1 := by
  intro h
  have h2 : (ψ.changeLevel (dvd_mul_left r q))^2=1 := by rw [←map_pow,hψ2,map_one]
  have he : χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q) := by
    calc
      _ = (χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
          ψ.changeLevel (dvd_mul_left r q) := by rw [mul_assoc,←pow_two,h2,mul_one]
      _ = _ := by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
  have hc := congrArg DirichletCharacter.conductor he
  rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
    hχ,hψ] at hc
  exact hqr hc
lemma productCharacter_toArithmeticFunction {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) :
    toArithmeticFunction (productCharacter χ ψ ·)=
      (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)) := by
  ext n
  by_cases hn : n=0
  · simp [hn]
  · rw [𝓿]
    simp [toArithmeticFunction,hn,productCharacter_apply]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma zeta_product_residue_lower {P : ℂ → ℂ} {a : ℕ → ℂ} {A B Q β ε : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0<s.re})
    (hB : 0≤B) (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
    (hA : 0≤A) (hQ : 2≤Q) (hQA : 12*A≤Q) (hBQ : 21*B≤A*Q^4)
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (ha : ∀ n, 0≤a n) (ha1 : 1≤a 1) (haC : LSeries.abscissaOfAbsConv a≤1)
    (haP : ∀ s : ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
    (hvalue : (riemannZeta β*P β).re≤0) (hreal : (P 1).im=0) :
    ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re := by
  let H := regularizedZetaProduct P
  have hR : P 1=((P 1).re:ℂ) := by apply 𝖕 <;> simp [hreal]
  obtain ⟨hf,hbound⟩ := regularizedZetaProduct_bound hP hB hb
  have he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1) := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)<(2:ℂ).re))] with s hs
    have hs1 : s≠1 := by intro h; simp [h] at hs
    rw [show H s=regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq (by linarith) hs1,
      ←haP s hs,hR]
    simp only [𝓎]
  have hac : LSeries.abscissaOfAbsConv a<(2:ℝ) := haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
  obtain ⟨ha0,han⟩ := signedTaylorCoeff_regular_nonneg ha ha1 hac he
  have hz : 1<2-β := by linarith
  have hz0 : 0<2-β := by linarith
  have hzr : 2-β<(3/2:ℝ) := by linarith
  have hv : (∑' n : ℕ, signedTaylorCoeff H n*(2-β)^n)≤(P 1).re/((2-β)-1) := by
    rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
    have hβ0 : 0<β := by linarith
    have hβne : (β:ℂ)≠1 := by intro h; have := congrArg 𝓥 h; simp at this; linarith
    rw [show (2-(2-β):ℝ)=β by ring]
    change (regularizedZetaProduct P β).re≤_
    rw [regularizedZetaProduct_eq hβ0 hβne,𝔊,hR,
      ←𝔎,←𝔍,←𝕧,𝓎]
    have hid : (P 1).re/(β-1) = -(P 1).re/((2-β)-1) := by
      rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
    simp only [𝔎,𝓎]
    rw [hid,neg_div,sub_neg_eq_add]
    exact add_le_of_nonpos_left hvalue
  have hn (n : ℕ) : |signedTaylorCoeff H n|≤(A*Q^4)/(3/2)^n := by
    apply (signedTaylorCoeff_norm_bound (by norm_num : (0:ℝ)<3/2) hf
      (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
  have hr := residue_polynomial_lower (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
    (by simpa [signedTaylorCoeff] using ha0) han hv
  convert hr using 1
  congr 2
  ring
lemma zeta_re_neg_near_one {β : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) :
    (riemannZeta β).re<0 := by
  have hβ0 : 0<β := by linarith
  have hβne : (β:ℂ)≠1 := by intro h; have := congrArg 𝓥 h; simp at this; linarith
  have hmem : (β:ℂ) ∈ Metric.closedBall 2 (7/4:ℝ) := by
    rw [Metric.mem_closedBall,dist_eq_norm,←𝖙,←𝔍, 𝒱,𝒧,abs_of_neg (by linarith : β-2<0)]
    linarith
  have hb := (𝓇 (zetaRegular β)).trans (zetaRegular_norm_le_seventeen hmem)
  rw [zetaRegular_eq hβ0 hβne,𝔊,←𝔎,
    ←𝔍,←𝕧,𝓎] at hb
  have hd : 1/(β-1)≤-100 := (div_le_iff_of_neg (by linarith : β-1<0)).mpr (by linarith)
  linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma LSeries_zeta_complex_summable {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (𝒪 : ArithmeticFunction ℂ) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  simp [hn]
lemma biquadraticCoefficients_summable {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (biquadraticCoefficients χ ψ) s := by
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction]
  exact 𝓍
    (𝓍
      (𝓍 (LSeries_zeta_complex_summable hs) (LSeries_character_summable χ hs))
      (LSeries_character_summable ψ hs)) (LSeries_character_summable (productCharacter χ ψ) hs)
lemma LSeries_biquadratic_eq {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeries (biquadraticCoefficients χ ψ) s=
      riemannZeta s*(χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s) := by
  have hz := LSeries_zeta_complex_summable hs
  have hχ := LSeries_character_summable χ hs
  have hψ := LSeries_character_summable ψ hs
  have hp := LSeries_character_summable (productCharacter χ ψ) hs
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction, 𝓵 (𝓍 (𝓍 hz hχ) hψ) hp, 𝓵 (𝓍 hz hχ) hψ, 𝓵 hz hχ,LSeries_zeta_complex_eq hs,
    LSeries_character_eq χ hs,LSeries_character_eq ψ hs,
    LSeries_character_eq (productCharacter χ ψ) hs]
  ring
lemma quadratic_residue_lower_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β ε : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (4032:ℝ)≤q+1) (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  have hQ : (2:ℝ)≤q+1 := by linarith
  have hpow : (q:ℝ)+1≤((q:ℝ)+1)^4 := le_self_pow₀ (by linarith) (by norm_num)
  have hv : (riemannZeta β*χ.LFunction β).re≤0 := by
    rw [𝔋,quadratic_LFunction_im hχ hχ2 (by linarith),mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ hβ1).le
      (quadratic_LFunction_re_pos_of_no_root hχ hχ2 (by linarith) hβ1.le hz).le
  apply le_trans _ (𝓇 _)
  apply zeta_product_residue_lower (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn (by positivity)
    (fun s hs => LFunction_norm_polynomial hχ hs) (by norm_num) hQ
    (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
    (DirichletCharacter.zetaMul_nonneg hχ2)
    (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
    (fun s hs => LSeries_zetaMul_eq χ hs) hv
    (by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one)
lemma biquadratic_norm_bound {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hψ : ψ≠1) (hp : productCharacter χ ψ≠1)
    {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s‖≤
      16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2 := by
  have hq0 : (0:ℝ)≤q := 𝒩 q
  have hr0 : (0:ℝ)≤r := 𝒩 r
  have hp' := LFunction_norm_polynomial hp hs
  simp only [𝔈] at hp'
  calc
    _ ≤ (16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)) := by
      simp only [norm_mul]
      gcongr
      · exact LFunction_norm_polynomial hχ hs
      · exact LFunction_norm_polynomial hψ hs
    _ ≤ _ := by nlinarith [mul_nonneg hq0 hr0]
lemma biquadratic_residue_lower_of_root {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hχ2 : χ^2=1) (hψ : ψ≠1) (hψ2 : ψ^2=1)
    (hp : productCharacter ψ χ≠1) {β ε : ℝ}
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1 : (2:ℝ)≤q+1)
    (hz : ψ.LFunction β=0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
      ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖ := by
  let P := fun s => ψ.LFunction s*χ.LFunction s*(productCharacter ψ χ).LFunction s
  have hd : Differentiable ℂ P :=
    ((DirichletCharacter.differentiable_LFunction hψ).mul
      (DirichletCharacter.differentiable_LFunction hχ)).mul
      (DirichletCharacter.differentiable_LFunction hp)
  have hpow : ((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ),
      ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2 := fun s hs => biquadratic_norm_bound hψ hχ hp hs
  have hiψ : (ψ.LFunction 1).im=0 := by simpa using quadratic_LFunction_im hψ hψ2 (x:=1) zero_lt_one
  have hiχ : (χ.LFunction 1).im=0 := by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one
  have hip : ((productCharacter ψ χ).LFunction 1).im=0 := by
    simpa using quadratic_LFunction_im hp (productCharacter_quadratic hψ2 hχ2) (x:=1) zero_lt_one
  have hreal : (P 1).im=0 := by simp [P,𝓸,hiψ,hiχ,hip]
  have hR := zeta_product_residue_lower (P:=P) (a:=biquadraticCoefficients ψ χ)
    (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
    hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
    (by nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
    hβ hβ1 hβε (biquadraticCoefficients_nonneg hψ2 hχ2)
    (by simp only [(biquadraticCoefficients_multiplicative ψ χ).map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => biquadraticCoefficients_summable ψ χ hs))
    (fun s hs => LSeries_biquadratic_eq ψ χ hs) (by simp [P,hz]) hreal
  have := hR.trans (𝓇 (P 1))
  simpa only [P,norm_mul] using this
lemma quadratic_siegel_eventual {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c Q₀ : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  classical
  let β₀ : ℝ := 1-ε/240
  have hβ₀ : 99/100≤β₀ := by dsimp [β₀]; linarith
  have hβ₀1 : β₀<1 := by dsimp [β₀]; linarith
  by_cases hex : ∃ r : ℕ, ∃ ψ : DirichletCharacter ℂ (r+1),
      ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
  · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩ := hex
    have hβ1 : β<1 := lt_of_le_of_ne hβI.2 (by
      intro he
      apply DirichletCharacter.LFunction_apply_one_ne_zero hψ
      simpa [he] using hzero)
    have hβ : 99/100≤β := hβ₀.trans hβI.1
    have hβε : 60*(1-β)≤ε/2 := by dsimp [β₀] at hβI; linarith [hβI.1]
    obtain ⟨K,hK,hgrowth⟩ := LFunction_norm_small_power (by linarith : 0<ε/4)
      (by linarith : ε/4≤1/2)
    let D : ℝ := 3*((r:ℝ)+3)
    let U : ℝ := ‖ψ.LFunction 1‖*K*D^(ε/2)
    have hD : 0<D := by dsimp [D]; positivity
    have hU : 0<U := by
      exact mul_pos (mul_pos (norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hψ)) hK)
        (𝒺 hD _)
    let c : ℝ := (1-β)/(2*(2-β))/U
    have hc : 0<c := div_pos (div_pos (by linarith) (by linarith)) hU
    refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
    intro q _ χ hχprim hχ hχ2 hq
    have hq1 : (2:ℝ)≤q+1 := by have := (le_max_right _ _).trans hq; have : (0:ℝ)≤r := 𝒩 r; linarith
    have hqr : r+1≠q := by
      have hr := (le_max_right _ _).trans hq
      intro he
      rw [←he] at hr
      push_cast at hr
      linarith
    have hp : productCharacter ψ χ≠1 :=
      productCharacter_ne_one_of_levels_ne hψprim hχprim hχ2 hqr
    have hl := biquadratic_residue_lower_of_root hχ hχ2 hψ hψ2 hp
      (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
    have hb := hgrowth ((r+1)*q) (productCharacter ψ χ) hp 1 (by simp; linarith)
    have hQ0 : 0<(q:ℝ)+1 := by positivity
    have he : 2*(ε/4)=ε/2 := by ring
    rw [he] at hb
    have hbase : (((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1) := by push_cast; nlinarith [𝒩 (α:=ℝ) q,𝒩 (α:=ℝ) r]
    have hb' : ‖(productCharacter ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2) := by
      apply hb.trans
      simp only [norm_one]
      calc
        K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2) := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          apply 𝓭 (by positivity) _ (by linarith)
          dsimp [D]
          nlinarith
        _ = _ := by rw [𝓬 hD.le hQ0.le]; ring
    have hupper : ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖≤
        U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖ := by
      calc
        _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)) := by gcongr
        _ = _ := by dsimp [U]; ring
    have hlow := hl.trans hupper
    have hQp : 0<((q:ℝ)+1)^(ε/2) := 𝒺 hQ0 _
    have hexp : ((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)) := by
      rw [←𝒳 hQ0]; congr 1; ring
    have hfinal : U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
        U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by
      calc
        U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
            ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)) := by
          rw [mul_assoc c,hexp]
          dsimp [c]
          field_simp
        _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
    exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
  · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
    intro q hq χ hχprim hχ hχ2 hqbig
    apply quadratic_residue_lower_of_no_root hχ hχ2 hβ₀ hβ₀1
      (by dsimp [β₀]; linarith) hqbig
    intro x hx hz
    apply hex
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma finite_positive_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i∈S,0<f i) : ∃ c : ℝ, 0<c ∧ ∀ i∈S,c≤f i := by
  classical
  induction S using Finset.induction_on
  · exact ⟨1,zero_lt_one,by simp⟩
  · rename_i a S ha ih
    obtain ⟨c,hc,hcb⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min c (f a),lt_min hc (hf a (Finset.mem_insert_self _ _)),?_⟩
    intro i hi
    rcases 𝕍.mp hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcb i hi)
lemma LFunction_one_finite_lower (N : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      q≤N → χ≠1 → c≤‖χ.LFunction 1‖ := by
  classical
  induction N with
  | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
  | succ N ih =>
    obtain ⟨c,hc,hcb⟩ := ih
    obtain ⟨d,hd,hdb⟩ := finite_positive_lower
      ((𝓄 : Finset (DirichletCharacter ℂ (N+1))).filter (·≠1))
      (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
        norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero (𝒤.mp hχ).2))
    refine ⟨min c d,lt_min hc hd,?_⟩
    intro q _ χ hq hχ
    rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
    · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
    · exact (min_le_left _ _).trans (hcb q χ hq hχ)
theorem quadratic_siegel {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  obtain ⟨c,Q₀,hc,hcb⟩ := quadratic_siegel_eventual hε hε1
  obtain ⟨d,hd,hdb⟩ := LFunction_one_finite_lower ⌈Q₀⌉₊
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro q _ χ hχp hχ hχ2
  by_cases hq : Q₀≤(q:ℝ)+1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (𝒵 (by positivity) _)).trans
      (hcb q χ hχp hχ hχ2 hq)
  · have hqn : q≤⌈Q₀⌉₊ := by
      have := 𝖃 Q₀
      have : (q:ℝ)≤(⌈Q₀⌉₊:ℝ) := by linarith
      exact_mod_cast this
    have hp : ((q:ℝ)+1)^(-ε)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by have := 𝒩 (α:=ℝ) q; linarith) (by linarith)
    exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
      ((min_le_right _ _).trans (hdb q χ hqn hχ))
end LargePrimeGaps
end OAI
-- ZeroFreeBounds
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
lemma periodic_sum_norm_le_mul {f : ℕ → ℂ} {q : ℕ} {D : ℝ} (hq : 0<q) (hD : 0≤D)
    (hp : ∀ n,f (q+n)=f n) (hz : ∑ n∈range q,f n=0)
    (hb : ∀ n,‖f n‖≤D) (N : ℕ) : ‖∑ n∈range N,f n‖≤q*D := by
  induction N using 𝖟 with
  | h N ih =>
    by_cases hN : N<q
    · calc
        _ ≤ ∑ n∈range N,‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n∈range N,D := sum_le_sum (fun n _ => hb n)
        _ = N*D := by simp
        _ ≤ q*D := mul_le_mul_of_nonneg_right (by exact_mod_cast hN.le) hD
    · have he : q+(N-q)=N := 𝕻 (not_lt.mp hN)
      rw [←he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
noncomputable def characterMean {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n∈range q,χ (n : ZMod q))/(q:ℂ)
lemma characterMean_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖characterMean χ‖≤1 := by
  rw [characterMean,norm_div,𝖚]
  apply (div_le_one (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)).mpr
  calc
    _ ≤ ∑ n∈range q,‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈range q,(1:ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
    _ = q := by simp
lemma characterMean_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ≠1) :
    characterMean χ=0 := by simp [characterMean,char_sum_range_zero hχ]
lemma discrepancy_characterMean_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 1≤t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) t‖≤2*q+3 := by
  let c := characterMean χ
  have hc : ‖c‖≤1 := characterMean_norm_le χ
  have hb (n : ℕ) : ‖χ (n : ZMod q)-c‖≤2 := (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n : ZMod q)])
  have hz : ∑ n∈range q,(χ (n : ZMod q)-c)=0 := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    dsimp [c,characterMean]
    have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
    field_simp
    ring
  have hr := periodic_sum_norm_le_mul (NeZero.pos q) (by norm_num : (0:ℝ)≤2)
    (f:=fun n => χ (n : ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
  have he : ∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c) =
      χ (0 : ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n : ZMod q)-c) := by
    rw [𝖎,←𝔢 (𝔆 ⌊t⌋₊)]
    simp
    ring
  have ht0 : 0≤t := by linarith
  have hfloor : ‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1 := by
    rw [←𝓪,←𝔍,𝒱,𝒧,
      abs_of_nonpos (sub_nonpos.mpr (𝓃 ht0))]
    have := 𝒷 t
    linarith
  have heq : seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) c t =
      (∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)) := by
    rw [he]
    simp only [seriesDiscrepancy,sum_positiveCoefficients,sum_sub_distrib,sum_const,𝕅, ģ,nsmul_eq_mul]
    ring
  rw [heq]
  calc
    _ ≤ ‖∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (q:ℝ)*2+2+1 := by
      gcongr
      · simpa using hb 0
      · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
    _ = _ := by ring
lemma LFunction_regularSeries_characterMean {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    χ.LFunction s = regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) s+
      characterMean χ/(s-1) := by
  rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by positivity : (0:ℝ)≤2*q+3) (fun t ht => discrepancy_characterMean_bound χ ht.le) hs,
    sub_add_cancel,LSeries_positiveCoefficients,←χ.LFunction_eq_LSeries hs]
lemma LFunction_deriv_norm_small_power {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,0<K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ≠1 →
      ∀ s : ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_deriv_norm_small_power hε hε1
  refine ⟨K,hK,?_⟩
  intro q _ χ hχ s hs
  have he : regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith : 0<s.re))] with z hz
    exact regularSeries_character_eq hχ hz
  rw [←he.deriv_eq]
  have hb := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
  convert hb using 1
  congr 3
  ring
noncomputable def characterRegular {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ)
lemma character_line_bounds {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,1≤K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      (∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖characterRegular χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
      (χ≠1 → ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := LFunction_deriv_norm_small_power hε hε1
  let K := 1+K₀*8^(2*ε)+K₁*4^(2*ε)
  have hp₀ : 0≤K₀*8^(2*ε) := by positivity
  have hp₁ : 0≤K₁*4^(2*ε) := by positivity
  have hK : 1≤K := by dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  intro q _ χ t
  have hq : (0:ℝ)≤q := 𝒩 q
  have ht : 0≤|t| := abs_nonneg t
  have hp : 0≤((q:ℝ)+2)*(|t|+2) := by positivity
  have he : 0≤2*ε := by positivity
  constructor
  · intro s hs hn
    have hb := h₀ _ (characterMean χ) (2*q+3) (positiveCoefficients_zero _)
      (positiveCoefficients_norm_le (fun n => χ.norm_le_one _)) (characterMean_norm_le χ)
      (by positivity) (fun t ht => discrepancy_characterMean_bound χ ht) s (by linarith)
    change ‖characterRegular χ s‖≤_ at hb
    have hb' : (2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (𝓭 (by positivity) hb' he) hK₀.le
      _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [𝓬 (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith
  · intro hχ s hs hn
    have hb := h₁ q χ hχ s (by linarith)
    have hb' : (q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (𝓭 (by positivity) hb' he) hK₁.le
      _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [𝓬 (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith
lemma line_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖+2≤4*(|t|+2)) (hwn : ‖w‖+2≤4*(|t|+2)) :
    ‖f z-f w‖≤D*‖z-w‖ := by
  let S := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
      ⟨hw,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
      ⟨hz,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)
end
lemma three_four_one_lower {a D E : ℝ} (ha : 0≤a) (hD : 1≤D) (hE : 1≤E)
    (h : ∀ δ : ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
    1/(256*D^6*E)≤a := by
  have hD0 : 0<D := by linarith
  have hE0 : 0<E := by linarith
  let δ := 1/(256*D^7*E)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ1 : δ≤1 := by
    have hp : (1:ℝ)≤D^7 := one_le_pow₀ hD
    have hp' : (1:ℝ)≤D^7*E := one_le_mul_of_one_le_of_one_le hp hE
    dsimp [δ]
    apply (div_le_one (by positivity)).mpr
    linarith
  have he : 1/(256*D^6*E)=D*δ := by dsimp [δ]; field_simp
  rw [he]
  by_contra! han
  have hb : a+D*δ≤2*D*δ := by linarith
  have hh := h δ hδ hδ1
  have hu : (2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E := by gcongr
  have hv : (2*D/δ)^3*(2*D*δ)^4*E=1/2 := by dsimp [δ]; field_simp; norm_num
  rw [hv] at hu
  linarith
open Complex Filter Topology Finset
lemma line_sample_norm {δ t u : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1) (hu : |u|≤2*|t|) :
    ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2) := by
  have h := 𝕩 ((1:ℂ)+δ+I*u)
  simp only [𝔩,Ĥ,𝓎,𝔋,𝔜, 𝔝,𝓩,mul_zero,zero_mul,sub_self,add_zero,𝔙, 𝖀,𝓸,one_mul,zero_add] at h
  rw [abs_of_nonneg (by linarith : (0:ℝ)≤1+δ)] at h
  linarith [abs_nonneg t]
lemma LFunction_norm_le_regular_add_pole {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    ‖χ.LFunction s‖≤‖characterRegular χ s‖+1/‖s-1‖ := by
  rw [LFunction_regularSeries_characterMean χ hs]
  apply (norm_add_le _ _).trans
  dsimp [characterRegular]
  apply add_le_add le_rfl
  rw [norm_div]
  exact div_le_div_of_nonneg_right (characterMean_norm_le χ) (norm_nonneg _)
lemma characterRegular_eq_nonprincipal {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {s : ℂ} (hs : 0<s.re) : characterRegular χ s=χ.LFunction s := by
  rw [characterRegular,characterMean_eq_zero hχ,regularSeries_character_eq hχ hs]
lemma nonprincipal_line_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P : ℝ} (hc : 0<c) (_hc1 : c≤1) (hK : 1≤K) (hP : 1≤P)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖) :
    min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  have hhc : 0<K+K/c := by positivity
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
    simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
  have hn1 : ‖(1:ℂ)‖+2≤4*(|t|+2) := by norm_num; linarith [abs_nonneg t]
  by_cases hsmall : χ^2=1 ∧ |t|≤c/(2*K*P^2)
  · have hdiff := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1:ℂ)-(1+I*t)‖=|t| := by
      rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul, 𝒱,𝒧]
    rw [hnorm] at hdiff
    have hdiff' : ‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P) := by
      calc
        _ ≤ K*P*|t| := hdiff
        _ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _ = _ := by field_simp
    have hval : c/(2*P)≤‖χ.LFunction (1+I*t)‖ := by
      have htri := norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
      rw [sub_add_cancel] at htri
      have he : c/P=2*(c/(2*P)) := by ring
      have hsi' := hsi hsmall.1
      rw [he] at hsi'
      linarith
    have hP8 : P≤P^8 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
    calc
      _ ≤ (c/2)/P^8 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (c/2)/P := div_le_div_of_nonneg_left (by positivity) hP0 hP8
      _ = c/(2*P) := by ring
      _ ≤ _ := hval
  · have hLo : 1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖ := by
      apply three_four_one_lower (norm_nonneg _) hKP
        (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
      intro δ hδ hδ1
      have hrδ : ((1:ℂ)+δ+I*t).re=1+δ := by simp
      have hrδ2 : ((1:ℂ)+δ+2*I*t).re=1+δ := by simp
      have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
      have hnδ2 : ‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ := by
        have hn : ‖(1:ℂ)+δ‖+2≤4*(|t|+2) := by
          simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
        have hreg := hr (1:DirichletCharacter ℂ q) (1+δ) (by simp; linarith) hn
        have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ q)
          (s:=1+δ) (by simp; linarith)
        have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [𝒱,𝒧,abs_of_pos hδ]
        rw [hden] at hp
        change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ q) (1+δ)‖≤_
        apply (hp.trans (add_le_add hreg le_rfl)).trans
        apply (le_div_iff₀ hδ).mpr
        have hd : (K*P)*δ≤K*P := mul_le_of_le_one_right (by positivity) hδ1
        field_simp
        nlinarith
      have hLχ : ‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ := by
        have hl := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
          (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
        have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
          rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,𝒱,𝒧,abs_of_pos hδ]
        rw [hden] at hl
        have ht := norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
        rw [sub_add_cancel] at ht
        linarith
      have hL2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2 := by
        by_cases hχ2 : χ^2=1
        · have ht : c/(2*K*P^2)< |t| := lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
          have ht0 : 0< |t| := (by positivity : 0<c/(2*K*P^2)).trans ht
          have hp := LFunction_norm_le_regular_add_pole (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
          have hn : 2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖ := by
            have h := 𝓜 ((1:ℂ)+δ+2*I*t-1)
            simpa [abs_mul] using h
          have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c := by
            apply (div_le_div_of_nonneg_left zero_le_one (by positivity : 0<2*|t|) hn).trans
            apply (div_le_iff₀ (by positivity : 0<2*|t|)).mpr
            have ht' := (div_lt_iff₀ (by positivity : 0<2*K*P^2)).mp ht
            rw [div_mul_eq_mul_div]
            apply (le_div_iff₀ hc).mpr
            nlinarith
          have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          have hP2 : P≤P^2 := by nlinarith
          have h := hp.trans (add_le_add hreg hfrac)
          apply h.trans
          calc
            K*P+K*P^2/c ≤ K*P^2+K*P^2/c := add_le_add (mul_le_mul_of_nonneg_left hP2 hK0.le) le_rfl
            _ = _ := by ring
        · have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          rw [characterRegular_eq_nonprincipal hχ2 (by rw [hrδ2]; linarith)] at hreg
          have hP2 : P≤P^2 := by nlinarith
          exact hreg.trans (by nlinarith [mul_le_mul_of_nonneg_left hP2 hK0.le,div_pos hK0 hc])
      have hprod := χ.norm_LFunction_product_ge_one hδ t
      simp only [norm_mul,norm_pow] at hprod
      exact hprod.trans (by gcongr)
    calc
      _ ≤ (1/(256*K^6*(K+K/c)))/P^8 := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1/(256*(K*P)^6*((K+K/c)*P^2)) := by field_simp
      _ ≤ _ := hLo
lemma nonprincipal_line_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ t : ℝ,
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖ := by
  obtain ⟨K,hK,hgrowth⟩ := character_line_bounds (by linarith : 0<ε/16) (by linarith : ε/16≤1/2)
  obtain ⟨c₀,hc₀,hsiegel⟩ := quadratic_siegel (by linarith : 0<ε/8) (by linarith : ε/8≤1)
  let c := min c₀ 1
  have hc : 0<c := lt_min hc₀ zero_lt_one
  have hc1 : c≤1 := min_le_right _ _
  let d := min (c/2) (1/(256*K^6*(K+K/c)))
  have hK0 : 0<K := by linarith
  have hd : 0<d := by dsimp [d]; positivity
  refine ⟨d,hd,?_⟩
  intro q _ χ hχp hχ t
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/8)
  have hX : 1≤X := by dsimp [X]; nlinarith [𝒩 (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := 𝓏 hX (by positivity)
  have he : 2*(ε/16)=ε/8 := by ring
  have hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖ := by
    intro hχ2
    have hq : (q:ℝ)+1≤X := by dsimp [X]; nlinarith [𝒩 (α:=ℝ) q,abs_nonneg t]
    calc
      c/P = c*X^(-(ε/8)) := by rw [𝒿 hX0.le]; rfl
      _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)) := by
        apply mul_le_mul (min_le_left _ _) (𝓷 (by positivity) hq (by linarith))
          (𝒵 hX0.le _) hc₀.le
      _ ≤ _ := hsiegel q χ hχp hχ hχ2
  have hh := nonprincipal_line_lower_aux hχ hc hc1 hK hP
    (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
  have hP8 : P^8=X^ε := by
    dsimp [P]
    rw [←𝓾 hX0.le]
    congr 1
    norm_num
  change d/P^8≤_ at hh
  rw [hP8] at hh
  change d*X^(-ε)≤_
  simpa only [𝒿 hX0.le,div_eq_mul_inv] using hh
lemma character_interior_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t K P δ : ℝ} (hK : 1≤K) (hP : 1≤P) (hδ : 0<δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P) :
    δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hKP0 : 0<K*P := by linarith
  have hb (ψ : DirichletCharacter ℂ q) (u : ℝ) (hu : |u|≤2*|t|) :
      ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ := by
    have hp := LFunction_norm_le_regular_add_pole ψ (s:=1+δ+I*u) (by simp; linarith)
    have hn : δ≤‖(1:ℂ)+δ+I*u-1‖ := by
      simpa using 𝓇 ((1:ℂ)+δ+I*u-1)
    have hreg := hr ψ (1+δ+I*u) (by simp; linarith) (line_sample_norm hδ.le hδ1 hu)
    have hfrac := div_le_div_of_nonneg_left zero_le_one hδ hn
    apply (hp.trans (add_le_add hreg hfrac)).trans
    apply (le_div_iff₀ hδ).mpr
    have hd := mul_le_of_le_one_right hKP0.le hδ1
    have he : (K*P+1/δ)*δ=K*P*δ+1 := by field_simp
    rw [he]
    nlinarith
  have h0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*K*P/δ := by
    simpa using hb (1:DirichletCharacter ℂ q) 0 (by simp)
  have h2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ := by
    simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
  have hh := χ.norm_LFunction_product_ge_one hδ t
  simp only [norm_mul,norm_pow] at hh
  have hu : 1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ) := hh.trans (by gcongr)
  have hp : (1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4 := by convert hu using 1 <;> ring
  have hv := le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ)≠0) (by positivity) hp
  apply (div_le_iff₀ (by positivity : 0<2*K*P)).mpr
  have he : (2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ := by ring
  rw [he] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).mp hv
lemma nonprincipal_strip_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P δ : ℝ} (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hl : c/P≤‖χ.LFunction (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hdif := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,𝒱,𝒧,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    apply le_trans ?_ (character_interior_lower χ hK hP hδ0 hδ1 hr)
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)
lemma nonprincipal_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1≤σ → σ≤2 →
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := character_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := nonprincipal_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; nlinarith [𝒩 (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := 𝓏 hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖χ.LFunction (1+I*t)‖ := by
    have hh := hl q χ hχp hχ t
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [𝒿 hX0.le,div_eq_mul_inv] using hh
  have hb := nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←𝓾 hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [𝒿 hX0.le,div_eq_mul_inv] using hb
end LargePrimeGaps
end OAI
-- PrincipalGrowth
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
lemma zetaRegular_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
      ‖deriv zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) := by
  obtain ⟨K₀,hK₀,h₀⟩ := regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := regularSeries_deriv_norm_small_power hε hε1
  let K := 1+(K₀+K₁)*2^(2*ε)
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro s hs
  have hb₀ := h₀ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht => discrepancy_constant_bound ht) s (by linarith)
  have hb₁ := h₁ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht => discrepancy_constant_bound ht) s hs
  change ‖zetaRegular s‖ ≤ _ at hb₀
  change ‖deriv zetaRegular s‖ ≤ _ at hb₁
  norm_num only [one_add_one_eq_two] at hb₀ hb₁
  rw [𝓬 (by norm_num) (by positivity)] at hb₀ hb₁
  constructor
  · apply hb₀.trans
    have hc : K₀*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [𝒺 (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  · apply hb₁.trans
    have hc : K₁*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [𝒺 (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
lemma zeta_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) (hs1 : s≠1) :
    deriv riemannZeta s = deriv zetaRegular s-1/(s-1)^2 := by
  have he : riemannZeta =ᶠ[𝓝 s] fun z => zetaRegular z+1/(z-1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
      eventually_ne_nhds hs1] with z hz hz1
    rw [zetaRegular_eq hz hz1,sub_add_cancel]
  rw [he.deriv_eq]
  have hd := (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
  have hh := (zetaRegular_differentiableAt hs).hasDerivAt.add hd
  simpa only [Pi.add_def, Pi.div_def, id_eq, zero_mul, one_mul, zero_sub, neg_div, sub_eq_add_neg, zero_add] using hh.deriv
lemma horizontal_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re) (hzt : z.im=t) (hwt : w.im=t)
    (hzn : ‖z‖+2 ≤ 4*(|t|+2)) (hwn : ‖w‖+2 ≤ 4*(|t|+2)) :
    ‖f z-f w‖ ≤ D*‖z-w‖ := by
  let S := ({s : ℂ | 1 ≤ s.re} ∩ {s : ℂ | s.im=t}) ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hi : Convex ℝ {s : ℂ | s.im=t} := convex_hyperplane (.mk 𝔙 Complex.smul_im) t
  have hS : Convex ℝ S := ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz => hf z hz.1.1 hz.1.2) ?_ hS
    ⟨⟨hw,hwt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
    ⟨⟨hz,hzt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1.1 hs.1.2 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)
lemma zeta_high_line_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, 1 ≤ |t| →
      (∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖characterRegular ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
      (∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := character_line_bounds hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := zetaRegular_bounds hε hε1
  let K := K₀*3^(2*ε)+K₁*4^(2*ε)+1
  have hK₀' : 0 < K₀ := by linarith
  have hK₁' : 0 < K₁ := by linarith
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro t ht
  have hP : 1 ≤ (|t|+2)^(2*ε) := 𝓏 (by linarith [abs_nonneg t]) (by positivity)
  constructor
  · intro ψ s hs hn
    have hb := (h₀ 1 ψ t).1 s hs hn
    norm_num only [𝔔,show (1:ℝ)+2=3 by norm_num] at hb
    rw [𝓬 (by norm_num) (by positivity)] at hb
    apply hb.trans
    have hc : K₀*3^(2*ε) ≤ K := by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
    convert mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(2*ε)) using 1
    ring
  · intro s hs him hn
    have hs1 : s≠1 := by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
    have hd := (h₁ s (by linarith)).2
    have hden : 1 ≤ ‖s-1‖ := by
      have h := 𝓜 (s-1)
      simp only [Complex.sub_im,𝖀,sub_zero,him] at h
      exact ht.trans h
    have hfrac : ‖(1:ℂ)/(s-1)^2‖ ≤ 1 := by
      simp only [norm_div,norm_one,norm_pow]
      exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
    rw [zeta_deriv_eq_regular (by linarith) hs1]
    apply (norm_sub_le _ _).trans
    have hnorm := 𝓭 (by positivity : 0 ≤ ‖s‖+2) hn (by positivity : 0 ≤ 2*ε)
    rw [𝓬 (by norm_num) (by positivity)] at hnorm
    have hc : K₁*4^(2*ε)+1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
    calc
      _ ≤ K₁*(‖s‖+2)^(2*ε)+1 := add_le_add hd hfrac
      _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε) := by nlinarith
      _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
lemma zeta_high_line_lower_aux {t K P : ℝ} (ht : 1 ≤ |t|) (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hr : ∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
      ‖characterRegular ψ s‖ ≤ K*P)
    (hd : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
    (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖ := by
  have hK0 : 0 < K := by linarith
  have hP0 : 0 < P := by linarith
  have hKP : 1 ≤ K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hh : 1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖ := by
    apply three_four_one_lower (norm_nonneg _) hKP (by linarith)
    intro δ hδ hδ1
    have hn0 : ‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hL0 : ‖DirichletCharacter.LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ := by
      have hn : ‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2) := by
        simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
      have hreg := hr 1 (1+δ) (by simp; linarith) hn
      have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ) (by simp; linarith)
      have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [𝒱,𝒧,abs_of_pos hδ]
      rw [hden] at hp
      change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ 1) (1+δ)‖ ≤ _
      apply (hp.trans (add_le_add hreg le_rfl)).trans
      apply (le_div_iff₀ hδ).mpr
      have hd := mul_le_of_le_one_right (by positivity : 0 ≤ K*P) hδ1
      field_simp
      nlinarith
    have hL1 : ‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ := by
      have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
        apply differentiableAt_riemannZeta
        intro hs
        simp [hs] at him
        rw [←him] at ht
        norm_num at ht
      have hl := horizontal_growth_lipschitz hf hd (z:=1+δ+I*t) (w:=1+I*t)
        (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
      have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
        rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,𝒱,𝒧,abs_of_pos hδ]
      rw [hden] at hl
      have hh := norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
      rw [sub_add_cancel] at hh
      linarith
    have hL2 : ‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P := by
      have hn : ‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ+2*I*t) (by simp; linarith)
      rw [DirichletCharacter.LFunction_modOne_eq] at hp
      have hreg := hr 1 (1+δ+2*I*t) (by simp; linarith) hn
      have hden : 1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖ := by
        have hb := 𝓜 ((1:ℂ)+δ+2*I*t-1)
        simp [abs_mul] at hb
        linarith
      have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1 := div_le_one_of_le₀ hden (norm_nonneg _)
      linarith
    have hprod := (1:DirichletCharacter ℂ 1).norm_LFunction_product_ge_one hδ t
    simp only [one_pow,DirichletCharacter.LFunction_modOne_eq,norm_mul,norm_pow] at hprod
    have hL0' : ‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ := by
      simpa only [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] using hL0
    exact hprod.trans (by gcongr)
  convert hh using 1
  field_simp
  ring
lemma zeta_high_line_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ |t| →
      c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0 < ε/14) (by linarith : ε/14 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨1/(512*K^7),by positivity,?_⟩
  intro t ht
  let P : ℝ := (|t|+2)^(ε/7)
  have hP : 1 ≤ P := 𝓏 (by linarith [abs_nonneg t]) (by positivity)
  have he : 2*(ε/14)=ε/7 := by ring
  have hh := zeta_high_line_lower_aux ht hK hP
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
  have hP7 : P^7=(|t|+2)^ε := by
    dsimp [P]
    rw [←𝓾 (by positivity : 0 ≤ |t|+2)]
    congr 1
    norm_num
  rw [hP7] at hh
  simpa only [𝒿 (by positivity : 0 ≤ |t|+2),div_eq_mul_inv] using hh
lemma zeta_high_strip_lower_aux {t c K P δ : ℝ} (ht : 1 ≤ |t|) (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ 1,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
    (hl : c/P≤‖riemannZeta (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
      apply differentiableAt_riemannZeta
      intro hs
      simp [hs] at him
      rw [←him] at ht
      norm_num at ht
    have hdif := horizontal_growth_lipschitz hf hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,𝒱,𝒧,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖riemannZeta (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    have hInt := character_interior_lower (1:DirichletCharacter ℂ 1) hK hP hδ0 hδ1 hr
    rw [DirichletCharacter.LFunction_modOne_eq] at hInt
    apply le_trans ?_ hInt
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)
lemma zeta_high_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ σ t : ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
        c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := zeta_high_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro σ t hσ hσ2 ht
  let X : ℝ := (|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := 𝓏 hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖riemannZeta (1+I*t)‖ := by
    have hh := hl t ht
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [𝒿 hX0.le,div_eq_mul_inv] using hh
  have hb := zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←𝓾 hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [𝒿 hX0.le,div_eq_mul_inv] using hb
lemma principal_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) :
    deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s = zetaRegular s+(s-1)*deriv zetaRegular s := by
  have he : poleRemovedL (1:DirichletCharacter ℂ 1) =ᶠ[𝓝 s] (fun z => (z-1)*zetaRegular z+1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
    simpa only [poleRemovedL,ite_true] using poleRemovedZeta_eq hz
  have hh := (((hasDerivAt_id s).sub_const 1).mul (zetaRegular_differentiableAt hs).hasDerivAt).add_const 1
  rw [he.deriv_eq]
  simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma principal_deriv_growth {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 1-ε/4 ≤ s.re →
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s‖ ≤ K*(‖s‖+2)*(‖s‖+2)^ε := by
  obtain ⟨K,hK,hb⟩ := zetaRegular_bounds (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨K,hK0,?_⟩
  intro s hs
  obtain ⟨hl,hd⟩ := hb s (by linarith)
  rw [show 2*(ε/2)=ε by ring] at hl hd
  rw [principal_deriv_eq_regular (by linarith)]
  have hn : ‖s-1‖ ≤ ‖s‖+1 := by simpa using norm_sub_le s 1
  calc
    _ ≤ ‖zetaRegular s‖+‖s-1‖*‖deriv zetaRegular s‖ := by
      apply (norm_add_le _ _).trans_eq
      rw [norm_mul]
    _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε) := by gcongr
    _ = _ := by ring
lemma principal_strip_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c*(|t|+2)/((|t|+2)^ε) ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := by
  obtain ⟨c₀,hc₀,hl⟩ := zeta_high_strip_lower hε hε1
  let F := poleRemovedL (1:DirichletCharacter ℂ 1)
  let S : Set ℂ := (fun p : ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hmem (z : ℂ) : z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1 := by
    constructor
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      simpa [abs_le,and_assoc] using And.intro hu hv
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
      simpa only [mul_comm] using Complex.re_add_im z
  have hc : ContinuousOn (fun z => (F z)⁻¹) S := by
    intro z hz
    exact (((poleRemovedL_differentiable 1).continuous.continuousAt).inv₀
      (poleRemovedL_ne_zero 1 ((hmem z).mp hz).1)).continuousWithinAt
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hc
  let D := max M 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c := min (c₀/3) (1/(3*D))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro σ t hσ hσ2
  let z : ℂ := (σ:ℂ)+I*t
  have hz : 1 ≤ z.re := by simpa [z] using hσ
  have hT : 1 ≤ |t|+2 := by linarith [abs_nonneg t]
  have hP : 1 ≤ (|t|+2)^ε := 𝓏 hT hε.le
  by_cases ht : 1 ≤ |t|
  · have hz1 : z≠1 := by intro hh; have hi := congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
    have he : F z=(z-1)*riemannZeta z := by
      simp only [F,poleRemovedL,ite_true,DirichletCharacter.LFunctionTrivChar₁,𝔐 hz1,
        DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq]
    have hnorm : (|t|+2)/3 ≤ ‖z-1‖ := by
      have hi := 𝓜 (z-1)
      simp [z] at hi
      linarith
    have hlow := hl σ t hσ hσ2 ht
    rw [𝒿 (by positivity : 0 ≤ |t|+2),←div_eq_mul_inv] at hlow
    change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
    rw [he,norm_mul]
    calc
      _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)
      _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε) := by ring
      _ ≤ _ := mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
  · have ht1 : |t| ≤ 1 := le_of_not_ge ht
    have hzS : z∈S := (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
    have hb := (hM z hzS).trans (le_max_left M 1)
    have hn : 0 < ‖F z‖ := norm_pos_iff.mpr (poleRemovedL_ne_zero 1 hz)
    rw [norm_inv,inv_eq_one_div] at hb
    have hlow : 1/D ≤ ‖F z‖ := by
      apply (div_le_iff₀ hD).mpr
      have hh := (div_le_iff₀ hn).mp hb
      nlinarith
    change c*(|t|+2)/(|t|+2)^ε ≤ ‖F z‖
    apply le_trans ?_ hlow
    calc
      _ ≤ c*(|t|+2) := div_le_self (by positivity) hP
      _ ≤ (1/(3*D))*3 := mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _ = 1/D := by ring
end LargePrimeGaps
end OAI
-- RieszBounds
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
noncomputable def logRiesz (f : ℂ → ℂ) (s : ℂ) : ℂ := (-deriv f s / f s)/(s*(s+1))
lemma near_line_denominator {z w : ℂ} {r : ℝ} (hz : 1 ≤  z.re) (hr : r ≤ 1/4)
    (hw : w∈Metric.closedBall z r) :
    w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2 ≤ 16*‖w‖*‖w+1‖ := by
  have hd : ‖w-z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := 𝓇 (z-w)
  rw [𝔊,norm_sub_rev] at hre
  have hwre : 3/4 ≤ w.re := by linarith
  have hw0 : w≠0 := by intro h; simp [h] at hwre; norm_num at hwre
  have hw1 : w+1≠0 := by
    intro h
    have := congrArg 𝓥 h
    simp at this
    linarith
  have hna : 3/4 ≤ ‖w‖ := hwre.trans (𝓇 w)
  have hnb : 3/4 ≤ ‖w+1‖ := by
    have h := 𝓇 (w+1)
    simp only [𝔩,Ĥ] at h
    linarith
  have ha : |z.im| ≤ ‖w‖+r := by
    have ht := norm_add_le (z-w) w
    rw [sub_add_cancel,norm_sub_rev] at ht
    linarith [𝓜 z]
  have hb : |z.im| ≤ ‖w+1‖+r := by
    have ht := norm_add_le (z-w) (w+1)
    rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
    have hi := 𝓜 (z+1)
    simp only [𝔙,𝖀,add_zero] at hi
    linarith
  have ha' : |z.im|+2 ≤ 4*‖w‖ := by linarith
  have hb' : |z.im|+2 ≤ 4*‖w+1‖ := by linarith
  refine ⟨hw0,hw1,?_⟩
  have hp := mul_le_mul ha' hb' (by positivity : 0 ≤ |z.im|+2) (by positivity : 0 ≤ 4*‖w‖)
  nlinarith
lemma logRiesz_local {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤  z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    (∀ w∈Metric.closedBall z r,f w≠0) ∧
      DiffContOnCl ℂ (logRiesz f) (Metric.ball z r) ∧
      ∀ w∈Metric.closedBall z r,‖logRiesz f w‖ ≤ (32*M/m)/(|z.im|+2)^2 := by
  have hmem : z∈Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  have hlo (w : ℂ) (hw : w∈Metric.closedBall z r) : m/2 ≤ ‖f w‖ := by
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
    have hdist : ‖z-w‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
    have hd' := hd.trans (mul_le_mul_of_nonneg_left hdist hM)
    have ht := norm_add_le (f z-f w) (f w)
    rw [sub_add_cancel] at ht
    linarith
  have hne (w : ℂ) (hw : w∈Metric.closedBall z r) : f w≠0 := by
    exact norm_pos_iff.mp ((by positivity : 0 < m/2).trans_le (hlo w hw))
  refine ⟨hne,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    obtain ⟨hw0,hw1,_⟩ := near_line_denominator hz hr1 hw
    exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
  · intro w hw
    obtain ⟨hw0,hw1,hden⟩ := near_line_denominator hz hr1 hw
    have hnorm : 0 < ‖w‖*‖w+1‖ := mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
    have hb₀ : ‖deriv f w‖/‖f w‖ ≤ 2*M/m := by
      apply (div_le_div₀ hM (hb w hw) (by positivity : 0 < m/2) (hlo w hw)).trans_eq
      ring
    have hb₁ : 1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2 := by
      apply (div_le_div_iff₀ hnorm (by positivity)).mpr
      nlinarith
    simp only [logRiesz,norm_div,norm_neg,norm_mul]
    calc
      _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)) := by ring
      _  ≤  (2*M/m)*(16/(|z.im|+2)^2) := mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
      _ = _ := by ring
lemma logRiesz_iteratedDeriv_bound {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (n : ℕ) (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤  z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤ (n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n := by
  have hh := logRiesz_local hr hr1 hm hM hz hf hb hl hMr
  exact 𝔱 n hr hh.2.1
    (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma logRiesz_power_bound {f : ℂ → ℂ} {z : ℂ} {P W c K d : ℝ} (n : ℕ)
    (hP : 1 ≤ P) (hW : 0 < W) (hc : 0 < c) (hK : 0 < K) (hd : 0 < d)
    (hd1 : d ≤ 1/4) (hKd : K*d ≤ c/2) (hz : 1 ≤ z.re)
    (hf : ∀ w∈Metric.closedBall z (d/P^2), AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
    (hl : c*W/P ≤ ‖f z‖) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤
      ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2 := by
  have hP0 : 0 < P := by linarith
  have hr1 : d/P^2 ≤ 1/4 := by
    apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
  have hMr : (K*W*P)*(d/P^2) ≤ (c*W/P)/2 := by
    calc
      _ = (K*d)*W/P := by field_simp
      _ ≤ (c/2)*W/P := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKd hW.le) hP0.le
      _ = _ := by ring
  have hh := logRiesz_iteratedDeriv_bound n (by positivity : 0 < d/P^2) hr1
    (by positivity : 0 < c*W/P) (by positivity : 0 ≤ K*W*P) hz hf hb hl hMr
  apply hh.trans_eq
  rw [div_pow,pow_add,pow_mul]
  field_simp
lemma near_strip_geometry {σ t d P η : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2)
    (hP : 1 ≤ P) (hd : 0 ≤ d) (hd1 : d ≤ 1/4) (hdη : d ≤ η/4)
    {w : ℂ} (hw : w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2)) :
    1-η/4 ≤ w.re ∧ ‖w‖+2 ≤ 3*(|t|+2) := by
  have hr : d/P^2 ≤ d := div_le_self hd (one_le_pow₀ hP)
  have hdist : ‖w-((σ:ℂ)+I*t)‖ ≤ d/P^2 := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := 𝓇 (((σ:ℂ)+I*t)-w)
  simp only [𝔊,𝔩,𝓎,𝔋, 𝔜,𝔝,𝓩,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
  have hnorm := norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
  rw [sub_add_cancel] at hnorm
  have hnz := 𝕩 ((σ:ℂ)+I*t)
  simp only [𝔩,𝔙,𝓎,𝓩, 𝔋,𝓸,𝔜,𝔝,zero_mul,mul_zero,
    one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith : 0 ≤ σ)] at hnz
  constructor <;> linarith [abs_nonneg t]
lemma nonprincipal_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  let ε : ℝ := 1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (𝕚 n)
    linarith
  obtain ⟨c,hc,hl⟩ := nonprincipal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := LFunction_deriv_norm_small_power (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  let K := K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [𝒩 (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := 𝓏 hX hε.le
  have hlow : c*1/P ≤ ‖χ.LFunction (σ+I*t)‖ := by
    have h := hl q χ hχp hχ σ t hσ hσ2
    change c*X^(-ε) ≤ _ at h
    simpa only [mul_one,𝒿 hX0.le,div_eq_mul_inv] using h
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2), ‖deriv χ.LFunction w‖ ≤ K*1*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb q χ hχ w (by linarith)
    rw [show 2*(ε/2)=ε by ring] at h
    have hn : ((q:ℝ)+2)*(‖w‖+2) ≤ 3*X := by
      dsimp [X]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ q+2 by positivity) (sub_nonneg.mpr hnorm)]
    calc
      _ ≤ K₀*((q+2)*(‖w‖+2))^ε := h
      _ ≤ K₀*(3*X)^ε := mul_le_mul_of_nonneg_left (𝓭 (by positivity) hn hε.le) hK₀.le
      _ = K*1*P := by rw [𝓬 (by norm_num) hX0.le]; dsimp [K,P]; ring
  have hh := logRiesz_power_bound n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←𝓾 hX0.le,he]
  simp only [𝔙,𝓩,𝓸,𝔜,𝔝,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [𝓬 (by positivity) (by positivity),𝒿 (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←𝒳 (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]
end LargePrimeGaps
end OAI
-- MellinSmoothing
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
noncomputable def rieszKernel : ℝ → ℂ := (Ioc 0 1).indicator (fun t => 1-(t:ℂ))
lemma hasMellin_rieszKernel {s : ℂ} (hs : 0<s.re) :
    HasMellin rieszKernel s (1/(s*(s+1))) := by
  have h₀ := hasMellin_one_Ioc hs
  have h₁ := hasMellin_cpow_Ioc 1 (by simp; linarith : 0<s.re+(1:ℂ).re)
  have hh := hasMellin_sub h₀.1 h₁.1
  rw [h₀.2,h₁.2] at hh
  have he : (fun t : ℝ => (Ioc 0 1).indicator (fun _ : ℝ => (1:ℂ)) t-
      (Ioc 0 1).indicator (fun t : ℝ => (t:ℂ)^(1:ℂ)) t)=rieszKernel := by
    ext t
    by_cases ht : t∈Ioc (0:ℝ) 1 <;> simp [rieszKernel,ht]
  rw [he] at hh
  have hs0 : s≠0 := by intro h; simp [h] at hs
  have hs1 : s+1≠0 := by intro h; have := congrArg 𝓥 h; simp at this; linarith
  have heval : 1/s-1/(s+1)=1/(s*(s+1)) := by field_simp; ring
  rwa [heval] at hh
lemma rieszKernel_eq_max {x : ℝ} (hx : 0<x) : rieszKernel x=(max (1-x) 0:ℝ) := by
  by_cases hx1 : x≤1
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1]
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith : 1-x≤(0:ℝ))]
lemma rieszKernel_continuousAt {x : ℝ} (hx : 0<x) : ContinuousAt rieszKernel x := by
  have he : rieszKernel =ᶠ[𝓝 x] (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact rieszKernel_eq_max hy
  exact (show ContinuousAt (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma rieszDenominator_bound {s : ℂ} (hs : 1≤ s.re) :
    ‖1/(s*(s+1))‖≤2/(1+s.im^2) := by
  have ha : 1≤‖s‖ := hs.trans (𝓇 s)
  have hb : 1≤‖s+1‖ := by have h := 𝓇 (s+1); simp at h; linarith
  have hai : |s.im|≤‖s‖ := 𝓜 s
  have hbi : |s.im|≤‖s+1‖ := by simpa using 𝓜 (s+1)
  have hp : 1≤‖s‖*‖s+1‖ := one_le_mul_of_one_le_of_one_le ha hb
  have hpi : s.im^2≤‖s‖*‖s+1‖ := by
    simpa only [←sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div,norm_one,norm_mul]
  apply (div_le_div_iff₀ (by positivity : 0<‖s‖*‖s+1‖) (by positivity : 0<1+s.im^2)).mpr
  nlinarith
lemma rieszDenominator_verticalIntegrable {σ : ℝ} (hσ : 1≤σ) :
    VerticalIntegrable (fun s : ℂ => 1/(s*(s+1))) σ := by
  have hne (t : ℝ) : (σ:ℂ)+(t:ℂ)*I≠0 := by
    intro h
    have := congrArg 𝓥 h
    simp at this
    linarith
  have hne1 (t : ℝ) : (σ:ℂ)+(t:ℂ)*I+1≠0 := by
    intro h
    have := congrArg 𝓥 h
    simp at this
    linarith
  have hm : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    exact mul_ne_zero (hne t) (hne1 t)
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  have hb := rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
  simpa only [𝔙,𝓩,𝓸,𝔜,mul_zero, 𝓎,𝔝,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma rieszKernel_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x) :
    mellinInv σ (fun s : ℂ => 1/(s*(s+1))) x=rieszKernel x := by
  have hσ0 : (0:ℝ)<σ := by linarith
  have hm (t : ℝ) : mellin rieszKernel (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
    (hasMellin_rieszKernel (by simpa using hσ0)).2
  have hF : VerticalIntegrable (mellin rieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact rieszDenominator_verticalIntegrable hσ
  rw [←mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using hσ0)).1 hF
    (rieszKernel_continuousAt hx)]
  simp only [mellinInv,hm]
open Complex Filter Topology
lemma principal_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤
          D*(|t|+2)^(-(3/2:ℝ)) := by
  let ε : ℝ := 1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (𝕚 n)
    linarith
  obtain ⟨c,hc,hl⟩ := principal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := principal_deriv_growth hε hε1
  let K := 3*K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro σ t hσ hσ2
  let X : ℝ := (|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := 𝓏 hX hε.le
  have hlow : c*(|t|+2)/P ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := hl σ t hσ hσ2
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2),
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) w‖ ≤ K*(|t|+2)*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb w hre
    calc
      _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε := h
      _ ≤ K₀*(3*X)*(3*X)^ε := by gcongr
      _ = K*(|t|+2)*P := by rw [𝓬 (by norm_num) hX0.le]; dsimp [K,P,X]; ring
  have hh := logRiesz_power_bound n hP (by positivity : 0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (poleRemovedL_differentiable (1:DirichletCharacter ℂ 1)).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←𝓾 hX0.le,he]
  simp only [𝔙,𝓩,𝓸,𝔜,𝔝,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [𝒿 (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←𝒳 (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]
lemma primitive_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  obtain ⟨D₀,hD₀,h₀⟩ := nonprincipal_logRiesz_bound n
  obtain ⟨D₁,hD₁,h₁⟩ := principal_logRiesz_bound n
  refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
  intro q _ χ hχp σ t hσ hσ2
  have hq : 1 ≤ ((q:ℝ)+2)^(1/2:ℝ) := 𝓏 (by linarith [𝒩 (α:=ℝ) q]) (by norm_num)
  by_cases hχ : χ=1
  · subst χ
    have hq1 : q=1 := by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
    subst q
    have hq' : 1 ≤ ((1:ℝ)+2)^(1/2:ℝ) := by simpa only [𝔔] using hq
    have hb := h₁ σ t hσ hσ2
    apply hb.trans
    have hc : D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ) := by
      calc
        D₁ ≤ max D₀ D₁ := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
    simpa only [𝔔] using mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(-(3/2:ℝ)))
  · have hb := h₀ q χ hχp hχ σ t hσ hσ2
    simp only [poleRemovedL,hχ,ite_false]
    apply hb.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
lemma logRiesz_poleRemoved_analyticAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) : AnalyticAt ℂ (logRiesz (poleRemovedL χ)) s := by
  have h₀ : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have h₁ : s+1≠0 := by
    intro h
    have hh := congrArg 𝓥 h
    simp at hh
    linarith
  exact (primeLogDerivativeRegular_analyticAt χ (poleRemovedL_ne_zero χ hs)).div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma analyticAt_iteratedDeriv_local {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
lemma vertical_contDiff {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) :
    ContDiff ℝ ⊤ (fun t : ℝ => f (z+a*t)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hr : ContDiffAt ℝ ⊤ (fun t : ℝ => (t:ℂ)) t := Complex.ofRealCLM.contDiff.contDiffAt
  exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
    (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma vertical_iteratedDeriv {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (z+a*t)) =
      fun t : ℝ => a^n * iteratedDeriv n f (z+a*t) := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have ha : HasDerivAt (fun t : ℝ => z+a*t) a t := by
      convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
    have hd := ((analyticAt_iteratedDeriv_local (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
    rw [iteratedDeriv_succ]
    simpa only [ĉ,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
noncomputable def decayMajorant (t : ℝ) : ℝ := (1+|t|)^(-(3/2:ℝ))
lemma decayMajorant_integrable : Integrable decayMajorant := by
  change Integrable (fun t : ℝ => (1+|t|)^(-(3/2:ℝ)))
  simpa only [𝒧] using
    (integrable_one_add_norm (E:=ℝ) (by norm_num : (Module.finrank ℝ ℝ:ℝ) < 3/2))
lemma integrable_of_decay_bound {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t) : Integrable g := by
  exact (decayMajorant_integrable.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma integral_norm_le_of_decay_bound {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t) :
    ∫ t, ‖g t‖ ≤ M*(∫ t, decayMajorant t) := by
  rw [←integral_const_mul]
  exact integral_mono (integrable_of_decay_bound hg hb).norm
    (decayMajorant_integrable.const_mul M) hb
lemma fourierInv_decay {g : ℝ → ℂ} (hg : ContDiff ℝ ⊤ g)
    (hi : ∀ n : ℕ, Integrable (iteratedDeriv n g)) (n : ℕ) {M u : ℝ}
    (hb : (∫ t, ‖iteratedDeriv n g t‖) ≤ M) (hu : 0 < |u|) :
    ‖𝓕⁻ g u‖ ≤ M/|u|^n := by
  have he := congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _ => hi n) (n:=n) (by simp)) (-u)
  have hn := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) (iteratedDeriv n g) (-u)
  change ‖𝓕 (iteratedDeriv n g) (-u)‖ ≤ _ at hn
  have hn' := hn.trans hb
  rw [he,norm_smul,norm_pow] at hn'
  have hc : ‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u| := by
    simp [𝒱,𝒧,abs_of_pos 𝕠]
  simp only [Complex.ofReal_neg] at hn'
  rw [hc] at hn'
  rw [Real.fourierInv_eq_fourier_neg]
  apply (le_div_iff₀ (pow_pos hu n)).mpr
  have hπ : (1:ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hpow : |u|^n ≤ (2*Real.pi*|u|)^n := by
    gcongr
    exact le_mul_of_one_le_left hu.le hπ
  nlinarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma mellinInv_const_mul (σ : ℝ) (f : ℂ → ℂ) (a : ℂ) (x : ℝ) :
    mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x := by
  simp [mellinInv,smul_eq_mul,𝔪,mul_left_comm,integral_const_mul,mul_assoc]
lemma mellinInv_term_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (n : ℕ) :
    mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
      if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  by_cases hn : n=0
  · simp [hn,mellinInv]
  rw [if_neg hn]
  have hi := rieszKernel_mellinInv hσ (mul_pos (𝔤.mpr (𝒲 hn)) hy)
  rw [←hi]
  simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,𝔪]
  rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Č,Complex.mul_cpow_ofReal_nonneg (𝒩 n) hy.le]
  simp only [𝓪,Complex.cpow_neg]
  ring
lemma riesz_inverse_integrand_norm {σ y : ℝ} (hy : 0<y) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
      (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖ := by
  simp only [norm_mul,norm_div,norm_one,𝓖 hy, 𝕀,𝔩,𝓎,𝔋,𝓩, 𝔜,𝔝,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
  ring
lemma riesz_inverse_integrand_summable {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    (∀ n : ℕ, Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
    Summable (fun n : ℕ => ∫ t : ℝ, ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
  have hc (n : ℕ) : Continuous (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))) := by
    have hz (t : ℝ) : (σ:ℂ)+t*I≠0 := by
      intro hh; have := congrArg 𝓥 hh; simp at this; linarith
    have hz1 (t : ℝ) : (σ:ℂ)+t*I+1≠0 := by
      intro hh; have := congrArg 𝓥 hh; simp at this; linarith
    have hd : Continuous (fun t : ℝ => ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)) := by fun_prop
    have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
    apply (he.const_cpow (.inl (𝔫.mpr hy.ne'))).mul
    apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
    by_cases hn : n=0
    · simpa [hn] using (continuous_const : Continuous (fun _t : ℝ => (0:ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (σ:ℂ)+t*I) by fun_prop).const_cpow
          (.inl (𝕔.mpr hn))
      · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (𝕔.mpr hn))
  have hnorm (n : ℕ) : Integrable (fun t : ℝ => ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
    simp_rw [riesz_inverse_integrand_norm hy]
    exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
  refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
  simp_rw [riesz_inverse_integrand_norm hy,integral_const_mul]
  exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma mellinInv_LSeries_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
      ∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  obtain ⟨hi,hs⟩ := riesz_inverse_integrand_summable hσ hy a ha
  have he := integral_tsum_of_summable_integral_norm hi hs
  simp only [mellinInv,smul_eq_mul,𝔪]
  simp only [LSeries,←tsum_div_const,←tsum_mul_left]
  rw [←he,←tsum_mul_left]
  apply tsum_congr
  intro n
  exact mellinInv_term_riesz hσ hy a n
noncomputable def rieszSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈𝒬 0 ⌊x⌋₊, a n*(1-(n:ℂ)/(x:ℂ))
lemma rieszKernel_tsum_eq {x : ℝ} (hx : 0<x) (a : ℕ → ℂ) :
    (∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*(1/x)))=rieszSum a x := by
  classical
  rw [tsum_eq_sum (s:=𝒬 0 ⌊x⌋₊)]
  · apply 𝒣 rfl
    intro n hn
    obtain ⟨hn0,hnx⟩ := 𝓛.mp hn
    have hn0' : (0:ℝ)<n := by exact_mod_cast hn0
    have hnx' : (n:ℝ)≤x := (𝓨 hx.le).mp hnx
    have hm0 : 0<(n:ℝ)*(1/x) := mul_pos hn0' (one_div_pos.mpr hx)
    have hm1 : (n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
    rw [if_neg (by omega : n≠0),rieszKernel,
      Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
    push_cast
    ring
  · intro n hn
    by_cases hn0 : n=0
    · simp [hn0]
    have hnx : x<(n:ℝ) := by
      have hnot : ¬n≤⌊x⌋₊ := by intro h; exact hn (𝓛.mpr ⟨𝒲 hn0,h⟩)
      exact lt_of_not_ge (fun h => hnot ((𝓨 hx.le).mpr h))
    have hm1 : ¬(n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
    rw [if_neg hn0,rieszKernel,
      Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h => hm1 h.2),mul_zero]
lemma rieszSum_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) (1/x)=rieszSum a x := by
  rw [mellinInv_LSeries_riesz hσ (one_div_pos.mpr hx) a ha,rieszKernel_tsum_eq hx]
open Complex Real Set MeasureTheory Filter Topology
noncomputable def poleRieszKernel (y : ℝ) : ℂ :=
  (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*rieszKernel y-rieszKernel y)
lemma hasMellin_poleRieszKernel {s : ℂ} (hs : 1<s.re) :
    HasMellin poleRieszKernel s (1/((s-1)*s*(s+1))) := by
  have h₀ := hasMellin_rieszKernel (s:=s) (by linarith)
  have h₁ := hasMellin_rieszKernel (s:=s+(-1)) (by simp; linarith)
  have hshift : MellinConvergent (fun t : ℝ => (t:ℂ)^(-1:ℂ) • rieszKernel t) s :=
    MellinConvergent.cpow_smul.mpr h₁.1
  have hm := mellin_cpow_smul rieszKernel s (-1)
  have hh := hasMellin_sub hshift h₀.1
  rw [hm,h₁.2,h₀.2] at hh
  have hhalf := hasMellin_const_smul hh.1 (1/2:ℂ)
  rw [hh.2] at hhalf
  have he : (1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
      1/((s-1)*s*(s+1)) := by
    have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
    have hs1 : s-1≠0 := by intro h; have := congrArg 𝓥 h; simp at this; linarith
    have hs2 : s+1≠0 := by intro h; have := congrArg 𝓥 h; simp at this; linarith
    rw [show s+-1+1=s by ring,←sub_eq_add_neg]
    simp only [smul_eq_mul]
    field_simp [hs0,hs1,hs2]
    ring
  rw [he] at hhalf
  change HasMellin (fun t : ℝ => (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*rieszKernel t-rieszKernel t)) s _
  simpa only [smul_eq_mul] using hhalf
lemma poleRieszKernel_continuousAt {y : ℝ} (hy : 0<y) :
    ContinuousAt poleRieszKernel y := by
  apply continuousAt_const.mul
  apply ContinuousAt.sub _ (rieszKernel_continuousAt hy)
  apply ContinuousAt.mul _ (rieszKernel_continuousAt hy)
  simp only [𝖛]
  have hr : ContinuousAt (fun t : ℝ => (t:ℂ)) y := 𝔡.continuousAt
  exact hr.inv₀ (𝔫.mpr hy.ne')
lemma poleRiesz_verticalIntegrable {σ : ℝ} (hσ : 1<σ) :
    VerticalIntegrable (fun s : ℂ => 1/((s-1)*s*(s+1))) σ := by
  have hn (t : ℝ) : ((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · intro h; have := congrArg 𝓥 h; simp at this; linarith
      · intro h; have := congrArg 𝓥 h; simp at this; linarith
    · intro h; have := congrArg 𝓥 h; simp at this; linarith
  have hc : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
    continuous_const.div (by fun_prop) hn
  apply ((rieszDenominator_verticalIntegrable hσ.le).norm.const_mul (1/(σ-1))).mono'
    hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_div,norm_one,norm_mul,norm_mul]
  have hl : σ-1 ≤ ‖(σ:ℂ)+t*I-1‖ := by simpa using 𝓇 ((σ:ℂ)+t*I-1)
  have hn0 : 0<‖(σ:ℂ)+t*I-1‖ := lt_of_lt_of_le (by linarith) hl
  have hh : 1/‖(σ:ℂ)+t*I-1‖ ≤ 1/(σ-1) := one_div_le_one_div_of_le (by linarith) hl
  simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
    using mul_le_mul_of_nonneg_right hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma poleRiesz_mellinInv {σ y : ℝ} (hσ : 1<σ) (hy : 0<y) :
    mellinInv σ (fun s : ℂ => 1/((s-1)*s*(s+1))) y=poleRieszKernel y := by
  have hm (t : ℝ) : mellin poleRieszKernel (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
    (hasMellin_poleRieszKernel (by simpa using hσ)).2
  have hf : VerticalIntegrable (mellin poleRieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact poleRiesz_verticalIntegrable hσ
  rw [←mellinInv_mellin_eq σ poleRieszKernel hy
    (hasMellin_poleRieszKernel (by simpa using hσ)).1 hf (poleRieszKernel_continuousAt hy)]
  simp only [mellinInv,hm]
lemma poleRieszKernel_inv {x : ℝ} (hx : 1≤x) :
    poleRieszKernel (1/x)=((x/2-1+1/(2*x):ℝ):ℂ) := by
  have hx0 : 0<x := by linarith
  have hy : 0<1/x := one_div_pos.mpr hx0
  have hy1 : 1/x≤1 := (div_le_one hx0).mpr hx
  rw [poleRieszKernel,rieszKernel_eq_max hy,max_eq_left (by linarith : 0≤1-1/x)]
  simp only [𝖛,𝕧,𝔎,inv_div,div_one, 𝔍,Complex.ofReal_add,Č,𝖙]
  have hn : (x:ℂ)≠0 := 𝔫.mpr hx0.ne'
  field_simp
  ring
lemma mellinInv_integrable {σ y : ℝ} (hy : 0<y) {f : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) :
    Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)) := by
  have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
  have hc := he.const_cpow (.inl (𝔫.mpr hy.ne'))
  apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with t
  change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖ ≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
  simp only [norm_mul,𝓖 hy,𝕀, 𝔩,𝓎,𝔋,𝓩,𝔜,𝔝,
    mul_zero,zero_mul,sub_self,add_zero,le_refl]
lemma mellinInv_add_of_verticalIntegrable {σ y : ℝ} (hy : 0<y) {f g : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) (hg : VerticalIntegrable g σ) :
    mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y := by
  simp only [mellinInv,smul_eq_mul,𝔪,mul_add]
  rw [integral_add (mellinInv_integrable hy hf) (mellinInv_integrable hy hg),mul_add]
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end LargePrimeGaps
end OAI
-- RieszDecay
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
noncomputable def logRieszVertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) : ℂ := logRiesz (poleRemovedL χ) (σ+2*π*t*I)
lemma logRieszVertical_contDiff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) : ContDiff ℝ ⊤ (logRieszVertical χ σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply logRiesz_poleRemoved_analyticAt
    simpa using hσ
  convert vertical_contDiff h using 1
  ext t
  dsimp [logRieszVertical]
  congr 1
  ring
lemma logRieszVertical_iteratedDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (logRieszVertical χ σ) t=
      ((2:ℂ)*π*I)^n*iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+2*π*t*I) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply logRiesz_poleRemoved_analyticAt
    simpa using hσ
  have he : logRieszVertical χ σ=(fun t : ℝ => logRiesz (poleRemovedL χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))) := by
    ext t
    dsimp [logRieszVertical]
    congr 1
    ring
  simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (vertical_iteratedDeriv h n) t
lemma logRieszVertical_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ t : ℝ, 1≤σ → σ≤2 →
        ‖iteratedDeriv n (logRieszVertical χ σ) t‖ ≤
          (D*((q:ℝ)+2)^(1/2:ℝ))*decayMajorant t := by
  obtain ⟨D,hD,hb⟩ := primitive_logRiesz_bound n
  refine ⟨(2*π)^n*D,by positivity,?_⟩
  intro q _ χ hp σ t hσ hσ2
  have he : (σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ) := by push_cast; ring
  rw [logRieszVertical_iteratedDeriv χ hσ,norm_mul,norm_pow,he]
  have hc : ‖(2:ℂ)*π*I‖=2*π := by simp [abs_of_pos pi_pos]
  rw [hc]
  have ht : (|2*π*t|+2)^(-(3/2:ℝ)) ≤ decayMajorant t := by
    dsimp [decayMajorant]
    apply 𝓷 (by positivity)
    · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
      norm_num
      nlinarith [abs_nonneg t,pi_gt_three]
    · norm_num
  calc
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_left (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*decayMajorant t) := by gcongr
    _ = _ := by ring
lemma logRieszVertical_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) (n : ℕ) :
    Integrable (iteratedDeriv n (logRieszVertical χ σ)) := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  exact integrable_of_decay_bound
    ((logRieszVertical_contDiff χ hσ).continuous_iteratedDeriv n (by simp))
    (hb q χ hp σ · hσ hσ2)
lemma logRiesz_mellinInv_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1≤σ → σ≤2 → 1<x →
        ‖mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(𝒝 x)^n := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  let J : ℝ := ∫ t, decayMajorant t
  refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have hx0 : 0<x := by linarith
  have hlog : 0<𝒝 x := 𝓦 hx
  have hi := logRieszVertical_integrable χ hp hσ hσ2
  have hg := logRieszVertical_contDiff χ hσ
  have hb' : (∫ t, ‖iteratedDeriv n (logRieszVertical χ σ) t‖) ≤ D*((q:ℝ)+2)^(1/2:ℝ)*J :=
    integral_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
  have hf := fourierInv_decay hg hi n hb' (u:=𝒝 x) (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul, 𝓖 (one_div_pos.mpr hx0)]
  have he : -(𝒝 (1/x))=𝒝 x := by simp
  rw [he]
  change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (𝒝 x)‖ ≤ _
  rw [one_div,Real.inv_rpow hx0.le,←𝒿 hx0.le,neg_neg]
  have hJ : J ≤ |J|+1 := by linarith [le_abs_self J]
  have hfac : 0≤ D*((q:ℝ)+2)^(1/2:ℝ) := by positivity
  calc
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|𝒝 x|^n) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(𝒝 x)^n) := by
      rw [abs_of_pos hlog]
      gcongr
    _ = _ := by ring
open Complex Real Set MeasureTheory Filter Topology
noncomputable def primeCoefficients {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n:ZMod q)*(𝒞 n:ℂ)
noncomputable def characterMain {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ=1 then 1 else 0
lemma characterMain_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) : ‖characterMain χ‖≤1 := by
  unfold characterMain
  split_ifs <;> norm_num
lemma primeCoefficients_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (primeCoefficients χ) s := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma primeCoefficients_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖primeCoefficients χ n‖≤𝒝 n := by
  rw [primeCoefficients,norm_mul,𝒱,𝒧,
    abs_of_nonneg 𝒸]
  exact (mul_le_of_le_one_left 𝒸 (χ.norm_le_one _)).trans
    𝕆
lemma primeRiesz_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeries (primeCoefficients χ) s/(s*(s+1))=
      logRiesz (poleRemovedL χ) s+characterMain χ*(1/((s-1)*s*(s+1))) := by
  have he := primeLogDerivativeRegular_eq χ hs
  change primeLogDerivativeRegular χ s=LSeries (primeCoefficients χ) s-_ at he
  have hlog : logRiesz (poleRemovedL χ) s=primeLogDerivativeRegular χ s/(s*(s+1)) := rfl
  have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have hs1 : s-1≠0 := by intro h; have := congrArg 𝓥 h; simp at this; linarith
  have hs2 : s+1≠0 := by intro h; have := congrArg 𝓥 h; simp at this; linarith
  rw [hlog,he,characterMain]
  split_ifs <;> field_simp <;> ring
lemma logRiesz_verticalIntegrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) :
    VerticalIntegrable (logRiesz (poleRemovedL χ)) σ := by
  have hπ : (2*π:ℝ)≠0 := by positivity
  have hi := (logRieszVertical_integrable χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
  simp only [iteratedDeriv_zero] at hi
  have he : (fun t : ℝ => logRieszVertical χ σ ((2*π)⁻¹*t))=
      (fun t : ℝ => logRiesz (poleRemovedL χ) (σ+t*I)) := by
    ext t
    dsimp [logRieszVertical]
    congr 1
    push_cast
    field_simp
  rwa [he] at hi
lemma primeRiesz_mellinInv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ x : ℝ} (hσ : 1<σ) (hσ2 : σ≤2) (hx : 0<x) :
    mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)=
      rieszSum (primeCoefficients χ) x-characterMain χ*poleRieszKernel (1/x) := by
  have he : rieszSum (primeCoefficients χ) x=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*poleRieszKernel (1/x) := by
    rw [←rieszSum_mellinInv hσ.le hx _ (primeCoefficients_summable χ (by simpa using hσ))]
    calc
      _ = mellinInv σ (fun s => logRiesz (poleRemovedL χ) s+
          characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) := by
        unfold mellinInv
        congr 1
        apply integral_congr_ae
        filter_upwards [] with t
        rw [primeRiesz_identity χ (by simpa using hσ)]
      _ = mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+
          mellinInv σ (fun s => characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) :=
        mellinInv_add_of_verticalIntegrable (one_div_pos.mpr hx)
          (logRiesz_verticalIntegrable χ hp hσ.le hσ2) ((poleRiesz_verticalIntegrable hσ).const_mul _)
      _ = _ := by rw [mellinInv_const_mul,poleRiesz_mellinInv hσ (one_div_pos.mpr hx)]
  linear_combination -he
lemma primeRiesz_error_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1<σ → σ≤2 → 1<x →
        ‖rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(𝒝 x)^n+1 := by
  obtain ⟨D,hD,hb⟩ := logRiesz_mellinInv_bound n
  refine ⟨D,hD,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have he := primeRiesz_mellinInv χ hp hσ hσ2 (by linarith : 0<x)
  rw [poleRieszKernel_inv hx.le] at he
  have he' : rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*((-1+1/(2*x):ℝ):ℂ) := by
    push_cast at he ⊢
    linear_combination -he
  rw [he']
  apply (norm_add_le _ _).trans
  apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
  rw [norm_mul,𝒱,𝒧]
  have ht : |-1+1/(2*x)|≤1 := by
    rw [abs_le]
    have hx0 : 0<x := by linarith
    have ht0 : 0≤1/(2*x) := by positivity
    have ht1 : 1/(2*x)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    constructor <;> linarith
  exact (mul_le_mul (characterMain_norm_le χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
noncomputable def weightedPrefix (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈𝒬 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n
lemma weightedPrefix_difference {x h : ℝ} (hh : 0≤h) (a : ℕ → ℂ) :
    weightedPrefix a (x+h)-weightedPrefix a x=
      (h:ℂ)*(∑ n∈𝒬 0 ⌊x⌋₊, a n)+
      ∑ n∈𝒬 ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n := by
  classical
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := 𝔯 (by linarith)
  have he : 𝒬 0 ⌊x+h⌋₊=𝒬 0 ⌊x⌋₊ ∪ 𝒬 ⌊x⌋₊ ⌊x+h⌋₊ := by
    ext n
    simp only [𝓛,𝔞]
    omega
  have hd : Disjoint (𝒬 0 ⌊x⌋₊) (𝒬 ⌊x⌋₊ ⌊x+h⌋₊) := by
    rw [𝔂]
    intro n h₁ h₂
    simp only [𝓛] at h₁ h₂
    omega
  unfold weightedPrefix
  rw [he,𝕵 hd]
  have hs : (∑ n∈𝒬 0 ⌊x⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n)=
      (h:ℂ)*(∑ n∈𝒬 0 ⌊x⌋₊, a n)+
      ∑ n∈𝒬 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n := by
    rw [𝒯,←𝓉]
    apply 𝒣 rfl
    intro n _
    push_cast
    ring
  rw [hs]
  ring
lemma weightedPrefix_tail_bound {x h L : ℝ} (hx : 0≤x) (hh : 0≤h) (hL : 0≤L)
    (a : ℕ → ℂ) (ha : ∀ n∈𝒬 ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖∑ n∈𝒬 ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n‖ ≤ (h+1)*(h*L) := by
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := 𝔯 (by linarith)
  have hn (n : ℕ) (hn : n∈𝒬 ⌊x⌋₊ ⌊x+h⌋₊) :
      0≤x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤h := by
    obtain ⟨h₁,h₂⟩ := 𝓛.mp hn
    have hlo : x<(n:ℝ) := by
      have hn' : (⌊x⌋₊:ℝ)+1≤n := by exact_mod_cast h₁
      linarith [𝒷 x]
    have hup : (n:ℝ)≤x+h := (𝓨 (by linarith)).mp h₂
    constructor <;> linarith
  have hc : ((𝒬 ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ) ≤ h+1 := by
    rw [Nat.card_Ioc,𝕸 hfloor]
    have hlo := 𝒷 x
    have hup := 𝓃 (by linarith : 0≤x+h)
    linarith
  calc
    _ ≤ ∑ n∈𝒬 ⌊x⌋₊ ⌊x+h⌋₊, ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈𝒬 ⌊x⌋₊ ⌊x+h⌋₊, h*L := by
      apply 𝒥
      intro n hn'
      rw [norm_mul,𝒱,𝒧,abs_of_nonneg (hn n hn').1]
      exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
    _ = ((𝒬 ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg hh hL)
lemma prefix_unsmoothing {x h L : ℝ} (hx : 0≤x) (hh : 0<h) (hL : 0≤L)
    (a : ℕ → ℂ) (δ : ℂ) (ha : ∀ n∈𝒬 ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖(∑ n∈𝒬 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖weightedPrefix a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
        ‖weightedPrefix a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2 := by
  let T := ∑ n∈𝒬 ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n
  let E (y : ℝ) := weightedPrefix a y-δ*(y:ℂ)^2/2
  have he : (h:ℂ)*((∑ n∈𝒬 0 ⌊x⌋₊, a n)-δ*(x:ℂ))=
      (E (x+h)-E x)-T+δ*(h:ℂ)^2/2 := by
    have hd := weightedPrefix_difference (x:=x) hh.le a
    change weightedPrefix a (x+h)-weightedPrefix a x = _+T at hd
    dsimp [E]
    push_cast
    linear_combination -hd
  have hn : h*‖(∑ n∈𝒬 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
    calc
      _ = ‖(h:ℂ)*((∑ n∈𝒬 0 ⌊x⌋₊, a n)-δ*(x:ℂ))‖ := by
        rw [norm_mul,𝒱,𝒧,abs_of_pos hh]
      _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖ := congrArg norm he
      _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
        have hT : ‖T‖≤(h+1)*(h*L) := weightedPrefix_tail_bound hx hh.le hL a ha
        have hδ : ‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2 := by
          simp [norm_pow,𝒱,𝒧,abs_of_pos hh]
        rw [hδ]
        exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
  have hd : h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by field_simp
  dsimp [E] at hn hd
  apply (mul_le_mul_iff_left₀ hh).mp
  rw [mul_comm _ h, mul_comm _ h, hd]
  exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma weightedPrefix_eq_mul_rieszSum (a : ℕ → ℂ) {x : ℝ} (hx : 0<x) :
    weightedPrefix a x=(x:ℂ)*rieszSum a x := by
  unfold weightedPrefix rieszSum
  rw [𝒯]
  apply 𝒣 rfl
  intro n hn
  have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  push_cast
  field_simp
lemma rpow_one_add_inv_log {x : ℝ} (hx : 1<x) :
    x^(1+1/𝒝 x)=𝔵 1*x := by
  have hx0 : 0<x := by linarith
  have hlog : 𝒝 x≠0 := (𝓦 hx).ne'
  rw [𝒳 hx0,𝓑,𝔟 hx0]
  rw [mul_one_div_cancel hlog]
  ring
lemma primeWeighted_error_bound (a : ℝ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 1<x → 1≤𝒝 x →
        ‖weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(𝒝 x)^(-a)+x := by
  obtain ⟨D,hD,hb⟩ := primeRiesz_error_bound ⌈a⌉₊
  refine ⟨D*𝔵 1,by positivity,?_⟩
  intro q _ χ hp x hx hL
  have hx0 : 0<x := by linarith
  have hlog : 0<𝒝 x := 𝓦 hx
  have hσ : 1<1+1/𝒝 x := by linarith [one_div_pos.mpr hlog]
  have hσ2 : 1+1/𝒝 x≤2 := by
    have : 1/𝒝 x≤1 := (div_le_one hlog).mpr hL
    linarith
  have he : weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2=
      (x:ℂ)*(rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2) := by
    rw [weightedPrefix_eq_mul_rieszSum _ hx0]
    ring
  rw [he,norm_mul,𝒱,𝒧,abs_of_pos hx0]
  calc
    _ ≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/𝒝 x)/(𝒝 x)^⌈a⌉₊+1) :=
      mul_le_mul_of_nonneg_left (hb q χ hp _ x hσ hσ2 hx) hx0.le
    _ = D*𝔵 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(𝒝 x)^(-(⌈a⌉₊:ℝ))+x := by
      rw [rpow_one_add_inv_log hx,𝒿 hlog.le,𝔅]
      ring
    _ ≤ _ := by
      have hn : a≤(⌈a⌉₊:ℝ) := 𝖃 a
      gcongr
end LargePrimeGaps
end OAI
-- Main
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
lemma primeCharacterError_log_bound (A B : ℝ) (hA : 0<A) (hB : 0<B) :
    ∃ M : ℝ, 0<M ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 2≤x → 1≤𝒝 x → (𝒝 x)^(2*A+2)≤x →
        (q:ℝ)≤(𝒝 x)^B →
        ‖primeCharacterError x χ‖≤M*x*(𝒝 x)^(-A) := by
  obtain ⟨D,hD,hb⟩ := primeWeighted_error_bound (B+2*A+2)
  refine ⟨15*D+8,by positivity,?_⟩
  intro q _ χ hp x hx hL hpower hq
  let L := 𝒝 x
  let K := A+2
  let a := B+2*A+2
  let Q := ((q:ℝ)+2)^(1/2:ℝ)
  let h := x/L^K
  have hx0 : 0<x := by linarith
  have hx1 : 1<x := by linarith
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hK : 0<K := by dsimp [K]; linarith
  have ha : 0<a := by dsimp [a]; linarith
  have hpK : 0<L^K := 𝒺 hL0 _
  have hh0 : 0<h := div_pos hx0 hpK
  have hK1 : 1≤L^K := 𝓏 hL hK.le
  have hhx : h≤x := (div_le_self hx0.le hK1)
  have hKh : L^K≤x := by
    apply (𝒨 hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
    exact hpower
  have hh1 : 1≤h := (le_div_iff₀ hpK).mpr (by simpa using hKh)
  have hyx : x≤x+h := by linarith
  have hy : 1<x+h := by linarith
  have hy2 : x+h≤2*x := by linarith
  have hLy : L≤𝒝 (x+h) := 𝓋 hx0 hyx
  have hLy1 : 1≤𝒝 (x+h) := hL.trans hLy
  have hLy2 : 𝒝 (x+h)≤2*L := by
    calc
      _ ≤ 𝒝 (x^2) := 𝓋 (by linarith) (by nlinarith)
      _ = _ := by rw [𝕂]; rfl
  have hQ0 : 0≤Q := by dsimp [Q]; positivity
  have hQ : Q≤3*L^B := by
    have hq2 : 1≤(q:ℝ)+2 := by have := 𝒩 (α:=ℝ) q; linarith
    have hqpow : Q≤(q:ℝ)+2 := by
      simpa only [𝓑] using 𝒨 hq2 (show (1/2:ℝ)≤1 by norm_num)
    have hLB : 1≤L^B := 𝓏 hL hB.le
    linarith
  let E (y : ℝ) := ‖weightedPrefix (primeCoefficients χ) y-characterMain χ*(y:ℂ)^2/2‖
  have hEx : E x≤D*Q*x^2*L^(-a)+x := hb q χ hp x hx1 hL
  have hEy : E (x+h)≤4*D*Q*x^2*L^(-a)+2*x := by
    calc
      _ ≤ D*Q*(x+h)^2*(𝒝 (x+h))^(-a)+(x+h) := hb q χ hp (x+h) hy hLy1
      _ ≤ D*Q*(2*x)^2*L^(-a)+2*x := by
        apply add_le_add _ hy2
        apply mul_le_mul _ (𝓷 hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
        gcongr
      _ = _ := by ring
  have hcoeff (n : ℕ) (hn : n∈𝒬 ⌊x⌋₊ ⌊x+h⌋₊) :
      ‖primeCoefficients χ n‖≤2*L := by
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by have := (𝓛.mp hn).1; omega)
    have hnx : (n:ℝ)≤x+h := (𝓨 (by linarith : 0≤x+h)).mp (𝓛.mp hn).2
    exact (primeCoefficients_norm_le χ n).trans ((𝓋 hn0 hnx).trans hLy2)
  have heq : primeCharacterError x χ=
      (∑ n∈𝒬 0 ⌊x⌋₊, primeCoefficients χ n)-characterMain χ*(x:ℂ) := by
    classical
    simp only [primeCharacterError,primeCharacterPrefix,primeCoefficients,characterMain]
    split_ifs <;> simp
  rw [heq]
  have hu := prefix_unsmoothing hx0.le hh0 (show 0≤2*L by positivity)
    (primeCoefficients χ) (characterMain χ) hcoeff
  change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 at hu
  have hδ : ‖characterMain χ‖*h/2≤h := by
    have := mul_le_mul_of_nonneg_right (characterMain_norm_le χ) hh0.le
    linarith
  have htail : (h+1)*(2*L)≤4*h*L := by nlinarith
  have herr : (E (x+h)+E x)/h ≤ 15*D*x*L^(-A)+3*x*L^(-A) := by
    calc
      _ ≤ (5*D*Q*x^2*L^(-a)+3*x)/h := by
        apply div_le_div_of_nonneg_right _ hh0.le
        linarith
      _ ≤ (5*D*(3*L^B)*x^2*L^(-a)+3*x)/h := by gcongr
      _ = (15*D*L^B*x^2*L^(-a)+3*x)/h := by ring
      _ = 15*D*x*L^(-A)+3*L^K := by
        dsimp [h]
        rw [div_eq_mul_inv,inv_div]
        have hr : L^B*L^(-a)*L^K=L^(-A) := by
          rw [←𝒳 hL0,←𝒳 hL0]
          congr 1
          dsimp [a,K]
          ring
        field_simp
        linear_combination 15*D*x*hr
      _ ≤ _ := by
        have ht : L^K≤x*L^(-A) := by
          calc
            _ = L^(2*A+2)*L^(-A) := by rw [←𝒳 hL0]; congr 1; dsimp [K]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hpower (by positivity)
        nlinarith [ht]
  have hsmall : h≤x*L^(-A) := by
    dsimp [h]
    rw [div_eq_mul_inv,←𝒿 hL0.le]
    exact mul_le_mul_of_nonneg_left
      (𝒨 hL (show -K≤-A by dsimp [K]; linarith)) hx0.le
  have htail' : 4*h*L≤4*x*L^(-A) := by
    calc
      _ = 4*x*L^(1-K) := by
        dsimp [h]
        rw [div_eq_mul_inv,ň hL0,𝓑]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (𝒨 hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
  calc
    _ ≤ (E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 := hu
    _ ≤ (15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
      add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
    _ = _ := by ring
theorem siegelWalfisz : SiegelWalfisz := by
  intro A B hA hB
  obtain ⟨M,hM,hb⟩ := primeCharacterError_log_bound A B hA hB
  have hevent : ∀ᶠ x : ℝ in atTop, 2≤x ∧ 1≤𝒝 x ∧ (𝒝 x)^(2*A+2)≤x := by
    filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (𝔵 1),
      eventually_log_rpow_le_rpow (2*A+2) (by norm_num : (0:ℝ)<1)] with x hx hex hp
    refine ⟨hx,?_,by simpa only [𝓑] using hp⟩
    rw [←Real.log_exp (1:ℝ)]
    exact 𝓋 (Real.exp_pos _) hex
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hevent
  refine ⟨M,hM,max x₀ 2,by have := le_max_right x₀ (2:ℝ); linarith,?_⟩
  intro x hx d hd hdlog χ hχ
  let : NeZero d := ⟨ne_of_gt hd⟩
  obtain ⟨hx2,hlog,hpower⟩ := hx₀ x ((le_max_left _ _).trans hx)
  exact hb d χ hχ x hx2 hlog hpower hdlog
theorem bombieriVinogradov : BombieriVinogradov :=
  bombieriVinogradov_of_siegelWalfisz siegelWalfisz
end LargePrimeGaps
end OAI



noncomputable section
namespace Erdos287MajorArcs
open Filter
open scoped BigOperators Topology

/-- Removing prime powers from a residue class costs at most the total weight of nonprimes. -/
theorem residue_prime_power_error {x : ℝ} (hx : 1 ≤ x) (b r : ℕ) :
    let s := (𝒬 0 ⌊x⌋₊).filter (fun n => n % b = r)
    |(∑ p ∈ s.filter 𝓙, 𝒝 p) -
       ∑ n ∈ s, 𝒞 n| ≤ 2 * 𝒢 x * 𝒝 x := by
  intro s
  classical
  let W := 𝒞
  have hprime : (∑ p ∈ s.filter 𝓙, 𝒝 p) = ∑ n ∈ s.filter 𝓙, W n := by
    apply 𝒣 rfl
    intro n hn
    exact (į (𝒤.mp hn).2).symm
  have hpartition := 𝓳 (s := s) (p := 𝓙) (f := W)
  have hsplit : (∑ p ∈ s.filter 𝓙, 𝒝 p) - ∑ n ∈ s, W n =
      -(∑ n ∈ s.filter (fun n => ¬n.Prime), W n) := by
    rw [hprime, ← hpartition]
    ring
  rw [hsplit, abs_neg, abs_of_nonneg (𝒻 (fun n _ => by simp [W]))]
  apply le_trans _ (Chebyshev.psi_sub_theta_le hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply 𝒭
  · intro n hn
    have hh := 𝒤.mp hn
    exact 𝒤.mpr ⟨(𝒤.mp hh.1).1, hh.2⟩
  · intro n _ _
    simp [W]

noncomputable def apWeight (w : ℕ → ℝ) (x : ℝ) (b r : ℕ) : ℝ :=
  ∑ p ∈ (𝒬 0 ⌊x⌋₊).filter (fun p => p % b = r), w p

noncomputable def endpointError (x : ℝ) (b : ℕ) : NNReal :=
  (𝒦 b).sup fun r => if 𝓆 r b then
    ⟨|apWeight 𝒞 x b r - x / b.totient|, abs_nonneg _⟩ else 0

def EndpointBV : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧ ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → (∑ b ∈ 𝒠 1 ⌊x^(1/2:ℝ) * 𝒝 x^(-B)⌋₊,
      (endpointError x b : ℝ)) ≤ M * x * 𝒝 x^(-A)

noncomputable def primeWeight (x : ℝ) (b r : ℕ) : ℝ :=
  ∑ p ∈ ((𝒠 0 ⌊x⌋₊).filter 𝓙).filter (fun p => p % b = r), 𝒝 p

theorem primeWeight_Ioc (x : ℝ) (b r : ℕ) :
    primeWeight x b r = ∑ p ∈ ((𝒬 0 ⌊x⌋₊).filter (fun p => p % b = r)).filter 𝓙, 𝒝 p := by
  unfold primeWeight
  apply 𝒣 _ (fun _ _ => rfl)
  ext p
  simp only [𝒤, 𝒡, 𝓛, 𝔆, true_and]
  constructor
  · rintro ⟨⟨hp, hprime⟩, hr⟩
    exact ⟨⟨⟨hprime.pos, hp⟩, hr⟩, hprime⟩
  · rintro ⟨⟨⟨_, hp⟩, hr⟩, hprime⟩
    exact ⟨⟨hp, hprime⟩, hr⟩

private theorem eventually_log_power_le_rpow (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, (𝒝 x)^a ≤ x^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [𝒧, abs_of_nonneg (𝒵 (𝓂 hx) _),
    abs_of_nonneg (𝒵 (by linarith : 0≤x) _), one_mul] using h

/-- Uniform Siegel–Walfisz estimates for the ordinary logarithmic prime weight
in every reduced residue class, at any fixed pair of logarithmic exponents. -/
theorem prime_prefix_log_powers (hBV : EndpointBV) (A K : ℕ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ b : ℕ, 0 < b → (b : ℝ) ≤ 𝒝 x ^ K →
      ∀ r < b, 𝓆 r b →
      |primeWeight x b r - x / b.totient| ≤ C * x / 𝒝 x ^ A := by
  obtain ⟨B,hB,M,hM,x₀,hx₀,hbv⟩ := hBV A (by exact_mod_cast hA)
  refine ⟨M+2,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop x₀,𝓐.eventually_ge_atTop 1,
    eventually_log_power_le_rpow ((K:ℝ)+B) (by norm_num : (0:ℝ)<1/2),
    eventually_log_power_le_rpow ((A+1:ℕ):ℝ) (by norm_num : (0:ℝ)<1/2)]
    with x h₀ hL hmod hroot
  intro b hb hsize r hr hcop
  have hx : 1 < x := hx₀.trans_le h₀
  have hLpos : 0 < 𝒝 x := by linarith
  have hp : 0 < 𝒝 x ^ A := pow_pos hLpos _
  have hlevel : (b:ℝ) ≤ x^(1/2:ℝ) * 𝒝 x^(-B) := by
    refine hsize.trans ?_
    rw [𝒿 hLpos.le,← div_eq_mul_inv]
    apply (le_div_iff₀ (𝒺 hLpos B)).2
    simpa [𝒳 hLpos] using hmod
  have hmem : b ∈ 𝒠 1 ⌊x^(1/2:ℝ) * 𝒝 x^(-B)⌋₊ :=
    𝒡.mpr ⟨hb,(𝓨 (by positivity)).2 hlevel⟩
  have hclass : |apWeight 𝒞 x b r - x / b.totient| ≤
      (endpointError x b : ℝ) := by
    have H := 𝕤 (f := fun i => if 𝓆 i b then
      (⟨|apWeight 𝒞 x b i - x/b.totient|,abs_nonneg _⟩ : NNReal)
      else 0) (𝒰.mpr hr)
    rw [if_pos hcop] at H
    exact 𝓱.mpr H
  have he := (𝔚 (fun i _ => 𝕈 (endpointError x i)) hmem).trans (hbv x h₀)
  rw [𝒿 hLpos.le,𝔅,← div_eq_mul_inv] at he
  have hsmall : 𝒝 x^(A+1) ≤ 𝒢 x := by
    simpa only [𝔅,𝓚] using hroot
  have herr : 2*𝒢 x*𝒝 x ≤ 2*x/𝒝 x^A := by
    apply (le_div_iff₀ hp).2
    calc
      _ = 2*𝒢 x*(𝒝 x^(A+1)) := by rw [pow_succ]; ring
      _ ≤ 2*𝒢 x*𝒢 x := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := by nlinarith only [𝓊 (by linarith : 0 ≤ x)]
  have hprime := residue_prime_power_error hx.le b r
  dsimp only at hprime
  rw [← primeWeight_Ioc] at hprime
  calc
    _ ≤ |primeWeight x b r - apWeight 𝒞 x b r| +
        |apWeight 𝒞 x b r - x / b.totient| := abs_sub_le _ _ _ 
    _ ≤ 2*x/𝒝 x^A + M*x/𝒝 x^A :=
      add_le_add (hprime.trans herr) (hclass.trans he)
    _ = _ := by ring

end Erdos287MajorArcs
end

noncomputable section
namespace Erdos287SquareDivisors
open Filter Finset
open scoped BigOperators Topology

theorem odd_le_totient_sq (r : ℕ) (hr : Odd r) : r ≤ r.totient ^ 2 := by
  revert hr
  induction r using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    intro hodd
    have hoa := (𝖂.mp hodd).2
    have hop := (𝖂.mp hodd).1
    have hp2 := hp.two_le
    have hp3 : 3 ≤ p := by obtain ⟨k,hk⟩ := hop; omega
    by_cases h : p ∣ a
    · rw [𝕽 hp h, mul_pow]
      exact 𝔮 (by nlinarith : p ≤ p^2) (ih hoa)
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h, mul_pow]
      have hdiff : p = (p-1)+1 := by omega
      have hsmall : 2 ≤ p-1 := by omega
      exact 𝔮 (by nlinarith [𝔮 hsmall hsmall] : p ≤ (p-1)^2) (ih hoa)

theorem totient_square (r : ℕ) (hr : 0 < r) : (r^2).totient = r*r.totient := by
  have hh := Nat.totient_gcd_mul_totient_mul r r
  rw [Nat.gcd_self, ← pow_two] at hh
  apply Nat.eq_of_mul_eq_mul_left (𝓔.mpr hr)
  calc
    _ = _ := hh
    _ = _ := by ring

noncomputable def densityTerm (d r : ℕ) : ℝ :=
  if Odd r then (𝒜 r : ℝ) / ((d.lcm (r^2)).totient : ℝ) else 0

/-- A summable majorant independent of the prescribed divisor. -/
theorem densityTerm_le {d : ℕ} (hd : 0 < d) (r : ℕ) :
    |densityTerm d r| ≤ 1 / (r:ℝ) ^ (3/2 : ℝ) := by
  unfold densityTerm
  by_cases ho : Odd r
  · rw [if_pos ho, abs_div, abs_of_nonneg (show (0:ℝ) ≤ ((d.lcm (r^2)).totient : ℝ) from 𝒩 _)]
    have hr : 0 < r := by obtain ⟨k,hk⟩ := ho; omega
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    have hphi := 𝓔.mpr (Nat.lcm_pos hd (pow_pos hr 2))
    have hphi' : (0:ℝ) < (d.lcm (r^2)).totient := by exact_mod_cast hphi
    have hμ : |(𝒜 r : ℝ)| ≤ 1 := by
      exact_mod_cast (𝒹 (n := r))
    have hφ : r * r.totient ≤ (d.lcm (r^2)).totient := by
      rw [← totient_square r hr]
      exact 𝓺 hphi (Ĉ (ī d (r^2)))
    have hh : 𝒢 (r:ℝ) ≤ r.totient := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨𝒩 _,by exact_mod_cast odd_le_totient_sq r ho⟩
    have hp : (r:ℝ) ^ (3/2 : ℝ) ≤ (d.lcm (r^2)).totient := calc
      _ = (r:ℝ)*𝒢 r := by
        rw [show (3/2:ℝ) = 1+1/2 by norm_num,𝒳 hr',𝓑,← 𝓚]
      _ ≤ (r:ℝ) * r.totient := mul_le_mul_of_nonneg_left hh hr'.le
      _ ≤ _ := by exact_mod_cast hφ
    exact (div_le_div_of_nonneg_right hμ hphi'.le).trans (one_div_le_one_div_of_le (𝒺 hr' _) hp)
  · rw [if_neg ho,abs_zero]
    positivity

theorem densityTerm_absolutely_summable {d : ℕ} (hd : 0 < d) :
    Summable (fun r => |densityTerm d r|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (densityTerm_le hd)
    (𝔌.mpr (by norm_num : (1:ℝ) < 3/2))

private def primeDivisorCost (d p : ℕ) : ℕ := if p ∣ d then p else p*(p-1)

private lemma totient_lcm_adjoin_prime {d p r : ℕ} (hd : Squarefree d)
    (hp : p.Prime) (hpr : p.Coprime r) :
    (d.lcm ((p*r)^2)).totient = primeDivisorCost d p * (d.lcm (r^2)).totient := by
  by_cases h : p ∣ d
  · obtain ⟨e,he⟩ := h
    have hpdiv : p ∣ d := ⟨e,he⟩
    have hpe : ¬ p ∣ e := by
      intro hx
      exact (𝔨.mp hd p hp)
        (he ▸ Nat.mul_dvd_mul_left p hx)
    have hce := hp.coprime_iff_not_dvd.mpr hpe
    have hbase : d.lcm (r^2) = p * e.lcm (r^2) := by
      rw [he, Nat.lcm_mul_right_left_eq_mul_of_lcm_eq_mul (hpr.pow_right 2).lcm_eq_mul]
    have hshift : d.lcm ((p*r)^2) = p * d.lcm (r^2) := by
      rw [hbase,he,mul_pow, pow_two p, Nat.mul_assoc p p, Nat.lcm_mul_left, 𝕖 hce.symm.lcm_eq_mul]
      ac_rfl
    rw [hshift,𝕽 hp (dvd_trans hpdiv (Nat.dvd_lcm_left _ _)),
      primeDivisorCost,if_pos hpdiv]
  · have hc := hp.coprime_iff_not_dvd.mpr h
    have hlc : p.Coprime (d.lcm (r^2)) :=
      (hc.mul_right (hpr.pow_right 2)).coprime_dvd_right (𝖊 _ _)
    rw [mul_pow,𝕖 (hc.symm.pow_right 2).lcm_eq_mul, 𝖉 (hlc.symm.pow_right 2),Nat.totient_prime_pow_succ hp 1,
      primeDivisorCost,if_neg h,pow_one,mul_comm]

/-- Factor the complete lcm-totient denominator on the support of Möbius. -/
theorem squarefree_density_denominator {d r : ℕ} (hd : Squarefree d) (hr : Squarefree r) :
    (d.lcm (r^2)).totient = d.totient * ∏ p ∈ r.primeFactors, primeDivisorCost d p := by
  revert hr
  induction r using induction_on_primes with
  | zero => intro hr; exact (hr.ne_zero rfl).elim
  | one => simp
  | prime_mul p a hp ih =>
    intro hpa
    have hc := 𝔿 hpa
    rw [totient_lcm_adjoin_prime hd hp hc, ih hpa.of_mul_right, ė hp.ne_zero hpa.of_mul_right.ne_zero, 𝕊 hc.disjoint_primeFactors, hp.primeFactors,𝖗]
    ac_rfl

private noncomputable def normalizedWeight (d n : ℕ) : ℝ :=
  if Odd n then (𝒜 n : ℝ) /
    (∏ p ∈ n.primeFactors, primeDivisorCost d p : ℕ) else 0

private lemma normalized_eq {d : ℕ} (hd : Squarefree d) (r : ℕ) :
    normalizedWeight d r = (d.totient : ℝ) * densityTerm d r := by
  by_cases ho : Odd r
  · rw [normalizedWeight, densityTerm, if_pos ho, if_pos ho]
    by_cases hr : Squarefree r
    · have hpos : (d.totient:ℝ) ≠ 0 := by
        exact_mod_cast (𝓔.mpr (𝒲 hd.ne_zero)).ne'
      rw [squarefree_density_denominator hd hr, 𝔈]
      simp [div_eq_mul_inv, mul_inv_rev, mul_left_comm, mul_comm, hpos]
    · simp [𝓯 hr]
  · simp [normalizedWeight,densityTerm,ho]

private lemma normalized_mul (d : ℕ) {m n : ℕ} (hc : m.Coprime n) :
    normalizedWeight d (m*n) = normalizedWeight d m * normalizedWeight d n := by
  by_cases hm : Odd m <;> by_cases hn : Odd n
  · have hm0 : m ≠ 0 := by obtain ⟨k,hk⟩ := hm; omega
    have hn0 : n ≠ 0 := by obtain ⟨k,hk⟩ := hn; omega
    simp only [normalizedWeight, 𝖂,hm,hn,true_and,if_true,
      𝓽.map_mul_of_coprime hc, ė hm0 hn0, 𝕊 hc.disjoint_primeFactors, 𝕺,𝔈,mul_div_mul_comm]
  all_goals simp [normalizedWeight,𝖂,hm,hn]

private def eulerFactor (d p : ℕ) : ℝ :=
  if p=2 then 1 else 1 - 1 / (primeDivisorCost d p : ℝ)

private lemma normalized_prime (d : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, normalizedWeight d (p^e)) = eulerFactor d p := by
  rw [tsum_eq_sum (s := ({0,1} : Finset ℕ))]
  · have hOne : normalizedWeight d 1 = 1 := by norm_num [normalizedWeight]
    simp only [𝓠, ā, zero_ne_one, not_false_eq_true, Ā, pow_zero, pow_one, hOne]
    by_cases h : p=2
    · subst p
      norm_num [normalizedWeight,eulerFactor]
    · simp [normalizedWeight,eulerFactor,h,hp.odd_of_ne_two h,hp.primeFactors, 𝓫 hp,sub_eq_add_neg,div_eq_mul_inv]
  · intro e he
    have h0 : e ≠ 0 := by intro h; simp [h] at he
    have h1 : e ≠ 1 := by intro h; simp [h] at he
    simp [normalizedWeight,𝔹 hp h0,h1]

/-- The absolutely convergent Euler product for the squarefree density at every
squarefree prescribed divisor. Its factor at two is one. -/
theorem density_euler_product {d : ℕ} (hd : Squarefree d) :
    HasProd (fun p : 𝔓 => if p.val = 2 then (1:ℝ) else
      1 - 1/(if p.val ∣ d then (p.val:ℝ) else (p.val*(p.val-1):ℕ)))
      ((d.totient:ℝ) * ∑' r : ℕ, densityTerm d r) := by
  have ha := (densityTerm_absolutely_summable (𝒲 hd.ne_zero)).mul_left (d.totient:ℝ)
  have hnorm : Summable (fun r : ℕ => ‖normalizedWeight d r‖) := by
    simpa only [𝒧,normalized_eq hd,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ d.totient from 𝒩 _)] using ha
  have hprod := EulerProduct.eulerProduct_hasProd (f := normalizedWeight d)
    (show normalizedWeight d 1 = 1 by norm_num [normalizedWeight])
    (fun hc => normalized_mul d hc) hnorm (show normalizedWeight d 0 = 0 by simp [normalizedWeight])
  have he := hprod.congr_fun (fun p => (normalized_prime d p.2).symm)
  simp_rw [normalized_eq hd] at he
  rw [tsum_mul_left] at he
  apply he.congr_fun
  intro p
  by_cases hh : p.val ∣ d <;> simp [eulerFactor,primeDivisorCost,hh]

private lemma factor_product {d : ℕ} (hd : Squarefree d) :
    HasProd (fun p : 𝔓 => eulerFactor d p.val)
      ((d.totient:ℝ) * ∑' r : ℕ, densityTerm d r) := by
  apply (density_euler_product hd).congr_fun
  intro p
  by_cases hh : p.val ∣ d <;> simp [eulerFactor,primeDivisorCost,hh]

private lemma base_factor_pos (p : 𝔓) : 0 < eulerFactor 1 p := by
  by_cases he : p.val = 2
  · simp [eulerFactor,he]
  have hdiv : ¬ p.val ∣ 1 := fun hh => p.2.ne_one (𝖄.mp hh)
  have hp := p.2.two_le
  have hh : 1 < p.val*(p.val-1) := by
    exact (by norm_num : 1 < 2*1).trans_le (𝔮 hp (by omega))
  have hr : (1:ℝ) < (p.val*(p.val-1):ℕ) := by exact_mod_cast hh
  rw [eulerFactor,if_neg he,primeDivisorCost,if_neg hdiv]
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hr)).mpr hr)

/-- Relative to the density for d=1, only the finitely many prime divisors
of d change an Euler factor. The formula includes the normalization φ(d). -/
theorem density_relative {d : ℕ} (hd : Squarefree d) :
    (d.totient:ℝ) * (∑' r : ℕ, densityTerm d r) =
    (∑' r : ℕ, densityTerm 1 r) *
    ∏ p ∈ d.primeFactors.subtype 𝓙, (if p.val=2 then (1:ℝ) else
      (1-1/(p.val:ℝ))/(1-1/(p.val*(p.val-1):ℕ))) := by
  classical
  let s := d.primeFactors.subtype 𝓙
  let c : 𝔓 → ℝ := fun p => if p.val ∣ d then
    eulerFactor d p / eulerFactor 1 p else 1
  have hf : HasProd c (∏ p ∈ s, c p) := by
    apply hasProd_prod_of_ne_finset_one
    intro p hp
    have hh : ¬ p.val ∣ d := fun hx => hp (đ.mpr
      (𝔣.mpr ⟨p.2,hx,hd.ne_zero⟩))
    simp [c,hh]
  have hb : HasProd (fun p : 𝔓 => eulerFactor 1 p.val)
      (∑' r : ℕ, densityTerm 1 r) := by
    simpa using factor_product (show Squarefree (1:ℕ) by simp)
  have he : HasProd (fun p : 𝔓 => eulerFactor d p.val)
      ((∑' r : ℕ, densityTerm 1 r) * ∏ p ∈ s,c p) := by
    apply (hb.mul hf).congr_fun
    intro p
    have hone : ¬ p.val ∣ 1 := fun h => p.2.ne_one (𝖄.mp h)
    by_cases h : p.val ∣ d
    · simp only [c,if_pos h]
      field_simp [(base_factor_pos p).ne']
    · simp [c,h,eulerFactor,primeDivisorCost,hone]
  rw [(factor_product hd).unique he]
  congr 1
  apply 𝕌 rfl
  intro p hp
  have hpd := (𝔣.mp (đ.mp hp)).2.1
  by_cases htwo : p.val=2 <;> simp [c,hpd,eulerFactor,primeDivisorCost,p.2.ne_one,htwo,mul_inv_rev]

/-- A tail bound uniform in d. An arbitrary power of log N is available by
choosing the square-divisor cutoff to be a sufficiently large power of log N. -/
theorem density_tail {d R : ℕ} (hd : 0 < d) (hR : 0 < R) :
    (∑' r : ℕ, if R < r then |densityTerm d r| else 0) ≤
      (∑' r : ℕ, 1/(r:ℝ)^(5/4:ℝ)) * (1/(R:ℝ)^(1/4:ℝ)) := by
  have hM := (𝔌.mpr (by norm_num : (1:ℝ)<5/4)).mul_right
    (1/(R:ℝ)^(1/4:ℝ))
  have hb (r : ℕ) : (if R < r then |densityTerm d r| else 0) ≤
      (1/(r:ℝ)^(5/4:ℝ))*(1/(R:ℝ)^(1/4:ℝ)) := by
    by_cases h : R < r
    · rw [if_pos h]
      have hr : (0:ℝ) < r := by exact_mod_cast (hR.trans h)
      have hr' : (0:ℝ) < R := by exact_mod_cast hR
      calc
        _ ≤ _ := densityTerm_le hd r
        _ = (1/(r:ℝ)^(5/4:ℝ))*(1/(r:ℝ)^(1/4:ℝ)) := by
          rw [show (3/2:ℝ)=5/4+1/4 by norm_num,𝒳 hr,one_div_mul_one_div]
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
          (𝒺 hr' _) (𝓭 hr'.le (by exact_mod_cast h.le) (by norm_num))) (by positivity)
    · rw [if_neg h]
      positivity
  have hs : Summable (fun r : ℕ => if R < r then |densityTerm d r| else 0) :=
    Summable.of_nonneg_of_le (fun r => by split <;> positivity) hb hM
  simpa only [tsum_mul_right] using hs.tsum_le_tsum hb hM

theorem squarefree_iff_floorRoot_one (m : ℕ) :
    Squarefree m ↔ 𝕬 2 m = 1 := by
  constructor
  · intro hm
    by_contra hn
    obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd hn
    have hh : p^2 ∣ m := 𝔒.mpr hdiv
    exact (𝔨.mp hm p hp) (by simpa [pow_two] using hh)
  · intro hm
    apply 𝔨.mpr
    intro p hp hdiv
    have hh : p ∣ 𝕬 2 m := 𝔒.mp (by simpa [pow_two] using hdiv)
    rw [hm] at hh
    exact hp.not_dvd_one hh

/-- Finite Möbius expansion of the squarefree indicator, valid at every
positive shift m=2q-1 occurring in the registered sum. -/
theorem squarefree_inversion {m : ℕ} (hm : 0 < m) :
    ∑ r ∈ m.divisors.filter (fun r : ℕ => r^2 ∣ m), 𝒜 r =
      (if Squarefree m then (1:ℤ) else 0) := by
  have hn := Nat.floorRoot_ne_zero.mpr ⟨(by decide : (2:ℕ) ≠ 0),hm.ne'⟩
  have hset : m.divisors.filter (fun r : ℕ => r^2 ∣ m) = (𝕬 2 m).divisors := by
    ext r
    constructor
    · intro h
      exact 𝒶.mpr ⟨𝔒.mp (𝒤.mp h).2,hn⟩
    · intro h
      have hh : r^2 ∣ m := 𝔒.mpr (𝒶.mp h).1
      exact 𝒤.mpr ⟨𝒶.mpr
        ⟨dvd_trans (dvd_pow_self r (by decide : (2:ℕ)≠0)) hh,hm.ne'⟩,hh⟩
  rw [hset, ← Ķ, ĵ, 𝔃]
  by_cases hs : Squarefree m
  · simp [hs,(squarefree_iff_floorRoot_one m).mp hs]
  · have hroot : 𝕬 2 m ≠ 1 := fun h => hs ((squarefree_iff_floorRoot_one m).mpr h)
    simp [hs,hroot]

def hitSet (N r : ℕ) : Finset ℕ :=
  (𝒠 1 N).filter (fun q => r^2 ∣ 2*q-1)

private lemma hits_le (N r : ℕ) : (hitSet N r).card ≤ 2*N/r^2+1 := by
  let f (q : ℕ) := (2*q-1)/r^2
  have hh : (hitSet N r).card ≤ (𝒦 (2*N/r^2+1)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      obtain ⟨hl,hd⟩ := 𝒤.mp hq
      obtain ⟨hq0,hqN⟩ := 𝒡.mp hl
      apply 𝒰.mpr
      exact Ħ (Nat.div_le_div_right (by omega : 2*q-1 ≤ 2*N))
    · intro a ha b hb he
      obtain ⟨hla,hda⟩ := 𝒤.mp ha
      obtain ⟨hlb,hdb⟩ := 𝒤.mp hb
      have ha' := (𝒡.mp hla).1
      have hb' := (𝒡.mp hlb).1
      have heq : 2*a-1 = 2*b-1 := by
        rw [← 𝓰 hda,← 𝓰 hdb]
        exact congrArg (fun x : ℕ => x*r^2) he
      omega
  simpa using hh

private lemma reciprocal_tail (R U : ℕ) (hR : 0 < R) :
    ∑ r ∈ 𝓘 (R+1) (U+1), 1/(r:ℝ)^2 ≤ 1/(R:ℝ) := by
  by_cases hu : R ≤ U
  · suffices hh : ∑ r ∈ 𝓘 (R+1) (U+1), 1/(r:ℝ)^2 ≤ 1/(R:ℝ)-1/(U:ℝ) by
      exact hh.trans (sub_le_self _ (by positivity))
    induction U, hu using ļ with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top (show R+1 ≤ m+1 by omega)]
      have hm0 : (0:ℝ) < m := by exact_mod_cast (hR.trans_le hm)
      have hm1 : (0:ℝ) < (m:ℝ)+1 := by linarith
      have hstep : 1/((m:ℝ)+1)^2 ≤ 1/(m:ℝ)-1/((m:ℝ)+1) := calc
        _ ≤ 1/((m:ℝ)*((m:ℝ)+1)) :=
          one_div_le_one_div_of_le (mul_pos hm0 hm1) (by nlinarith)
        _ = _ := by field_simp [hm0.ne',hm1.ne']; ring
      push_cast
      linarith only [ih,hstep]
  · rw [Finset.Ico_eq_empty_of_le (by omega),ğ]
    positivity

/-- Uniform count controlling the discarded square divisors in the inversion.
Taking U=⌊√(2N)⌋ bounds the entire discarded part by 2N/R+√(2N). -/
theorem square_divisor_hits (N R U : ℕ) (hR : 0 < R) :
    ∑ r ∈ 𝓘 (R+1) (U+1), ((hitSet N r).card : ℝ) ≤ 2*(N:ℝ)/R+U := by
  let I := 𝓘 (R+1) (U+1)
  have hc : (I.card:ℝ) ≤ U := by
    have hh : I.card ≤ U := by simp [I,Nat.card_Ico]
    exact_mod_cast hh
  have hS := reciprocal_tail R U hR
  calc
    _ ≤ ∑ r ∈ I, ((2*(N:ℝ))*(1/(r:ℝ)^2)+1) := by
      apply 𝒥
      intro r hr
      have hk : ((hitSet N r).card:ℝ) ≤ (((2*N/r^2+1:ℕ):ℝ)) := by exact_mod_cast hits_le N r
      have hq := (Nat.cast_div_le (m := 2*N) (n := r^2) (α := ℝ))
      push_cast at hk hq
      rw [mul_one_div]
      exact hk.trans (add_le_add hq le_rfl)
    _ = (2*(N:ℝ))*(∑ r ∈ I, 1/(r:ℝ)^2) + I.card := by
      rw [𝓉, 𝒯]
      simp
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2*(N:ℝ))
      change 2*(N:ℝ)*(∑ r ∈ I, 1/(r:ℝ)^2) ≤ 2*(N:ℝ)*(1/(R:ℝ)) at hh
      simpa only [mul_one_div] using add_le_add hh hc

def inverseTwo (b : ℕ) : ℕ := ((b+1)/2) % b

/-- For an odd modulus the shifted divisor test singles out one reduced class,
including the sole residue at modulus one. -/
theorem inverseTwo_class {b q : ℕ} (hb : Odd b) (hq : 0 < q) :
    (b ∣ 2*q-1 ↔ q % b = inverseTwo b) ∧ (inverseTwo b).Coprime b ∧ inverseTwo b < b := by
  obtain ⟨k,hk⟩ := hb
  let t := (b+1)/2
  have ht : 2*t = b+1 := by dsimp [t]; omega
  have hb0 : 0 < b := by omega
  have h2c : b.Coprime 2 := (𝓹.coprime_iff_not_dvd.mpr (by omega)).symm
  have htmod : 𝖝 b (2*t) 1 := by
    change (2*t)%b = 1%b
    rw [ht]
    simp
  have htq : 𝖝 b 1 (2*q) ↔ b ∣ 2*q-1 := Nat.modEq_iff_dvd' (by omega)
  have hc : b.Coprime t := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply 𝖄.mp
    have H := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd (ĩ b t) 2) (Ľ b t)
    simpa [ht] using H
  refine ⟨⟨?_,?_⟩,?_,Nat.mod_lt _ hb0⟩
  · intro h
    exact 𝖝.cancel_left_of_coprime h2c.gcd_eq_one ((htq.mpr h).symm.trans htmod.symm)
  · intro h
    exact htq.mp (htmod.symm.trans ((show 𝖝 b q t from h).symm.mul_left 2))
  · change (t%b).gcd b = 1
    rw [← Nat.gcd_rec]
    exact hc.gcd_eq_one

private lemma inversion_on_interval {N q : ℕ} (hl : 0 < q) (hu : q ≤ N) :
    (if Squarefree (2*q-1) then (1:ℝ) else 0) =
      ∑ r ∈ 𝒠 1 (𝔭 (2*N)),
        if r^2 ∣ 2*q-1 then (𝒜 r : ℝ) else 0 := by
  have hm : 0 < 2*q-1 := by omega
  have H := squarefree_inversion hm
  have hset : (2*q-1).divisors.filter (fun r : ℕ => r^2 ∣ 2*q-1) =
      (𝒠 1 (𝔭 (2*N))).filter (fun r : ℕ => r^2 ∣ 2*q-1) := by
    ext r
    constructor
    · intro hr
      have hh := (𝒤.mp hr).2
      have hr0 := Nat.pos_of_mem_divisors (𝒤.mp hr).1
      have hsq := 𝓺 hm hh
      exact 𝒤.mpr ⟨𝒡.mpr
        ⟨hr0,Nat.le_sqrt.mpr (by simpa only [← pow_two] using hsq.trans (by omega : 2*q-1 ≤ 2*N))⟩,hh⟩
    · intro hr
      have hh := (𝒤.mp hr).2
      exact 𝒤.mpr ⟨𝒶.mpr
        ⟨dvd_trans (dvd_pow_self r (by decide : (2:ℕ)≠0)) hh,hm.ne'⟩,hh⟩
  rw [hset,𝒼] at H
  exact_mod_cast H.symm

def dyadicPrimes (N : ℕ) : Finset ℕ :=
  ((𝒠 1 N).filter 𝓙).filter (fun q => N ≤ 2*q-1)

noncomputable def squarefreeMass (N d : ℕ) : ℝ := ∑ q ∈ dyadicPrimes N,
  if d ∣ 2*q-1 ∧ Squarefree (2*q-1) then 𝒝 q else 0

noncomputable def progressionMass (N b : ℕ) : ℝ := ∑ q ∈ dyadicPrimes N,
  if b ∣ 2*q-1 then 𝒝 q else 0

theorem finite_density_expansion (N d : ℕ) :
    squarefreeMass N d = ∑ r ∈ 𝒠 1 (𝔭 (2*N)),
      (𝒜 r : ℝ) * progressionMass N (d.lcm (r^2)) := by
  unfold squarefreeMass progressionMass
  simp_rw [𝒯]
  rw [𝓣]
  apply 𝒣 rfl
  intro q hq
  have hI := 𝒡.mp (𝒤.mp (𝒤.mp hq).1).1
  by_cases hd : d ∣ 2*q-1
  · simp only [𝖋,hd,true_and]
    have H := inversion_on_interval hI.1 hI.2
    have ha := congrArg (fun x : ℝ => x*𝒝 q) H
    rw [𝓅] at ha
    convert ha using 1
    · by_cases hs : Squarefree (2*q-1) <;> simp [hs]
    · apply 𝒣 rfl
      intro r hr
      by_cases hh : r^2 ∣ 2*q-1 <;> simp [hh]
  · simp [𝖋,hd]

set_option maxHeartbeats 2000000 in
private lemma density_cutoff {d R : ℕ} (hd : 0 < d) (hR : 0 < R) :
    |(∑ r ∈ 𝒠 1 R, densityTerm d r) - ∑' r : ℕ, densityTerm d r| ≤
      (∑' r : ℕ, 1/(r:ℝ)^(5/4:ℝ)) * (1/(R:ℝ)^(1/4:ℝ)) := by
  let s := 𝒠 1 R
  have ha := densityTerm_absolutely_summable hd
  have hf : Summable (densityTerm d) := ha.of_norm
  have H := hf.sum_add_tsum_compl (s := s)
  rw [_root_.tsum_subtype] at H
  have hi (r : ℕ) : ((s : Set ℕ)ᶜ).indicator (densityTerm d) r =
      if R < r then densityTerm d r else 0 := by
    by_cases hz : r=0
    · subst r
      simp [s,densityTerm]
    by_cases hr : R < r
    · have hnot : r ∉ s := fun h => hr.not_ge (𝒡.mp h).2
      simp [Set.indicator,hnot,hr]
    · have hmem : r ∈ s := 𝒡.mpr ⟨by omega,by omega⟩
      simp [Set.indicator,hmem,hr]
  simp_rw [hi] at H
  have htail : Summable (fun r : ℕ => if R < r then |densityTerm d r| else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split <;> positivity)
      (fun r => show (if R < r then |densityTerm d r| else 0) ≤ |densityTerm d r| by split <;> first | exact le_rfl | exact abs_nonneg _) ha
  have hnorm := tsum_of_norm_bounded (f := fun r : ℕ => if R < r then densityTerm d r else 0)
    htail.hasSum (fun r => by by_cases h : R < r <;> simp [h,𝒧])
  rw [𝒧] at hnorm
  change |(∑ r ∈ s,densityTerm d r)-∑' r : ℕ,densityTerm d r| ≤ _
  have heq : (∑ r ∈ s,densityTerm d r) - ∑' r : ℕ,densityTerm d r =
      -(∑' r : ℕ, if R < r then densityTerm d r else 0) := by linarith only [H]
  rw [heq,abs_neg]
  exact hnorm.trans (density_tail hd hR)

private lemma progression_absolute (N d r : ℕ) (hN : 0 < N) :
    |(𝒜 r : ℝ) * progressionMass N (d.lcm (r^2))| ≤ 𝒝 N * (hitSet N r).card := by
  let F := (dyadicPrimes N).filter (fun q => d.lcm (r^2) ∣ 2*q-1)
  have he : progressionMass N (d.lcm (r^2)) = ∑ q ∈ F,𝒝 q := by
    simp only [progressionMass,F,𝒼]
  have hpos : (0:ℝ) ≤ 𝒝 N := 𝓂 (by exact_mod_cast hN)
  have hq (q : ℕ) (hq : q ∈ F) : 1 ≤ q ∧ q ≤ N :=
    𝒡.mp (𝒤.mp (𝒤.mp (𝒤.mp hq).1).1).1
  have hnon : 0 ≤ ∑ q ∈ F, 𝒝 q := 𝒻 fun q h => 𝓂 (by exact_mod_cast (hq q h).1)
  have hsize : F ⊆ hitSet N r := by
    intro q h
    exact 𝒤.mpr ⟨𝒡.mpr (hq q h), (𝖋.mp (𝒤.mp h).2).2⟩
  have hμ : |(𝒜 r : ℝ)| ≤ 1 := by exact_mod_cast (𝒹 (n := r))
  rw [abs_mul,he,abs_of_nonneg hnon]
  calc
    _ ≤ 1*(∑ q ∈ F, 𝒝 q) := mul_le_mul_of_nonneg_right hμ hnon
    _ = _ := one_mul _
    _ ≤ ∑ _q ∈ F, 𝒝 N := 𝒥 (fun q h => 𝓋 (by exact_mod_cast (hq q h).1) (by exact_mod_cast (hq q h).2))
    _ = (F.card:ℝ)*𝒝 N := by simp
    _ ≤ _ := by
      rw [mul_comm (𝒝 N)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast 𝔾 hsize) hpos

/-- Finite error propagation from the small-modulus prime progressions to the
registered squarefree density. It is uniform in the prescribed divisor. -/
theorem squarefree_mass_discrepancy {N d R : ℕ} (hN : 0 < N) (hd : 0 < d) (hR : 0 < R)
    (hu : R ≤ 𝔭 (2*N)) (ε : ℝ)
    (hap : ∀ r ∈ 𝒠 1 R,
        |(𝒜 r:ℝ)*progressionMass N (d.lcm (r^2)) -
          ((N:ℝ)/2)*densityTerm d r| ≤ ε) :
    |squarefreeMass N d - ((N:ℝ)/2)*∑' r : ℕ,densityTerm d r| ≤
      R*ε + 𝒝 N * (2*(N:ℝ)/R + 𝔭 (2*N)) +
      ((N:ℝ)/2) * ((∑' r : ℕ, 1/(r:ℝ)^(5/4:ℝ))*(1/(R:ℝ)^(1/4:ℝ))) := by
  let U := 𝔭 (2*N)
  let A (r : ℕ) := (𝒜 r:ℝ)*progressionMass N (d.lcm (r^2))
  let s := 𝒠 1 R
  let t := 𝓘 (R+1) (U+1)
  have hsplit : 𝒠 1 U = s ∪ t := by
    ext r
    simp only [s,t,𝔞,𝒡,𝓈]
    omega
  have hdis : Disjoint s t := by
    apply 𝔂.mpr
    intro r hr ht
    have hs := (𝒡.mp hr).2
    have hl := (𝓈.mp ht).1
    omega
  have hmain := finite_density_expansion N d
  change squarefreeMass N d = ∑ r ∈ 𝒠 1 U,A r at hmain
  rw [hsplit,𝕵 hdis] at hmain
  have hsmall : |∑ r ∈ s, (A r-((N:ℝ)/2)*densityTerm d r)| ≤ R*ε := calc
    _ ≤ _ := 𝓗 _ _
    _ ≤ ∑ _r ∈ s, ε := 𝒥 hap
    _ = _ := by simp [s,𝕅]
  have hlog : 0 ≤ 𝒝 N := 𝓂 (by exact_mod_cast hN)
  have hlarge : |∑ r ∈ t, A r| ≤ 𝒝 N*(2*(N:ℝ)/R+U) := calc
    _ ≤ _ := 𝓗 _ _
    _ ≤ ∑ r ∈ t, 𝒝 N*(hitSet N r).card := 𝒥 (fun r _ => progression_absolute N d r hN)
    _ = _ := (𝒯 ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (square_divisor_hits N R U hR) hlog
  let w := (N:ℝ)/2
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have heq : squarefreeMass N d - w*(∑' r : ℕ,densityTerm d r) =
      (∑ r ∈ s,(A r-w*densityTerm d r)) + (∑ r ∈ t,A r) +
        w*((∑ r ∈ s,densityTerm d r)-(∑' r : ℕ,densityTerm d r)) := by
    rw [hmain,𝓀,← 𝒯]
    ring
  change |squarefreeMass N d - w*(∑' r : ℕ,densityTerm d r)| ≤ _
  rw [heq]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg hw]
  exact add_le_add ((abs_add_le ..).trans (add_le_add hsmall hlarge))
    (mul_le_mul_of_nonneg_left (density_cutoff hd hR) hw)

end Erdos287SquareDivisors

namespace Erdos287SquareDivisors
open Filter Finset Erdos287MajorArcs
open scoped BigOperators Topology

private def residuePrimes (N b a : ℕ) : Finset ℕ :=
  ((𝒠 1 N).filter 𝓙).filter (fun q => q % b = a)

private lemma primeWeight_residue (x : ℝ) (b a : ℕ) :
    primeWeight x b a = ∑ q ∈ residuePrimes ⌊x⌋₊ b a, 𝒝 q := by
  apply 𝒣 _ (fun _ _ => rfl)
  ext q
  simp only [residuePrimes,𝒤,𝒡]
  constructor
  · intro ⟨⟨⟨_,h₂⟩,hp⟩,ha⟩
    exact ⟨⟨⟨hp.pos,h₂⟩,hp⟩,ha⟩
  · intro ⟨⟨⟨_,h₂⟩,hp⟩,ha⟩
    exact ⟨⟨⟨𝔆 _,h₂⟩,hp⟩,ha⟩

theorem progressionMass_dyadic {N b : ℕ} (hb : Odd b) :
    progressionMass N b =
      primeWeight N b (inverseTwo b) - primeWeight ((N:ℝ)/2) b (inverseTwo b) := by
  let a := inverseTwo b
  let large := residuePrimes N b a
  let upper := large.filter (fun q => N ≤ 2*q-1)
  have hlo : large.filter (fun q => ¬N ≤ 2*q-1) = residuePrimes (N/2) b a := by
    ext q
    simp only [large,residuePrimes,𝒤,𝒡]
    constructor
    · rintro ⟨⟨⟨⟨h₁,h₂⟩,hp⟩,ha⟩,hh⟩
      exact ⟨⟨⟨h₁,by omega⟩,hp⟩,ha⟩
    · rintro ⟨⟨⟨h₁,h₂⟩,hp⟩,ha⟩
      exact ⟨⟨⟨⟨h₁,by omega⟩,hp⟩,ha⟩,by omega⟩
  have hup : upper = (dyadicPrimes N).filter (fun q => b ∣ 2*q-1) := by
    ext q
    simp only [upper,large,residuePrimes,dyadicPrimes,𝒤,𝒡]
    by_cases hq : 0 < q
    · rw [(inverseTwo_class hb hq).1]
      tauto
    · omega
  have hpart := 𝓳 (s:=large)
    (fun q => N ≤ 2*q-1) (fun q => 𝒝 q)
  rw [hlo] at hpart
  change (∑ q ∈ upper,𝒝 q) + _ = _ at hpart
  rw [hup] at hpart
  simp only [𝒼] at hpart
  rw [primeWeight_residue,primeWeight_residue,𝓢,Nat.floor_div_ofNat,𝓢]
  change progressionMass N b = (∑ q ∈ large,𝒝 q) - ∑ q ∈ residuePrimes (N/2) b a,𝒝 q
  exact eq_sub_of_add_eq hpart

theorem dyadic_log_powers (hBV : EndpointBV) (A K : ℕ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, Odd b → (b:ℝ) ≤ 𝒝 N ^ K →
      |progressionMass N b - ((N:ℝ)/2) / b.totient| ≤ C*(N:ℝ)/𝒝 N ^ A := by
  obtain ⟨D,hD,H⟩ := prime_prefix_log_powers hBV A (K+1) hA
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hhalf := hNat.atTop_div_const (by norm_num : (0:ℝ)<2)
  have hlog := 𝓐.comp hNat
  refine ⟨D+D*2^A,by positivity,?_⟩
  filter_upwards [hNat.eventually H,hhalf.eventually H,
    hlog.eventually_ge_atTop (max (2*(2:ℝ)^K) (2*𝒝 2)),
    hlog.eventually_ge_atTop 2, eventually_ge_atTop (1:ℕ)] with N hu hl hbig htwo hN
  intro b hb hsize
  have hbpos : 0 < b := by obtain ⟨v,hv⟩ := hb; omega
  obtain ⟨_,hc,hr⟩ := inverseTwo_class (q:=1) hb (by decide)
  let L := 𝒝 (N:ℝ)
  have hL : 2 ≤ L := htwo
  have hLp : 0<L := by linarith
  have hx : 0 < (N:ℝ) := by exact_mod_cast hN
  have hlevel : L/2 ≤ 𝒝 ((N:ℝ)/2) := by
    rw [𝖞 hx.ne' (by norm_num)]
    change L/2 ≤ L-𝒝 2
    have := (le_max_right (2*(2:ℝ)^K) (2*𝒝 2)).trans hbig
    change 2*𝒝 2 ≤ L at this
    linarith
  have hK : 2^K ≤ L/2 := by
    have := (le_max_left (2*(2:ℝ)^K) (2*𝒝 2)).trans hbig
    change 2*(2:ℝ)^K ≤ L at this
    linarith
  have hlowpow : L^K ≤ 𝒝 ((N:ℝ)/2)^(K+1) := calc
    _ = (L/2)^K*(2:ℝ)^K := by rw [← mul_pow]; congr 1; ring
    _ ≤ (L/2)^K*(L/2) := mul_le_mul_of_nonneg_left hK (by positivity)
    _ = (L/2)^(K+1) := (pow_succ ..).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hlevel _
  have uu := hu b hbpos (hsize.trans (pow_le_pow_right₀ (by linarith : 1≤L) (𝕢 K)))
    (inverseTwo b) hr hc
  have ll := hl b hbpos (hsize.trans hlowpow) (inverseTwo b) hr hc
  have hlscale : D*((N:ℝ)/2) / 𝒝 ((N:ℝ)/2)^A ≤ (D*2^A)*(N:ℝ)/L^A := calc
    _ ≤ D*(N:ℝ) / (L/2)^A := by gcongr; linarith
    _ = _ := by rw [div_pow]; field_simp [hLp.ne']
  have hab := abs_sub (primeWeight N b (inverseTwo b) - (N:ℝ)/b.totient)
    (primeWeight ((N:ℝ)/2) b (inverseTwo b) - ((N:ℝ)/2)/b.totient)
  rw [progressionMass_dyadic hb]
  calc
    _ = |(primeWeight N b (inverseTwo b) - (N:ℝ)/b.totient) -
      (primeWeight ((N:ℝ)/2) b (inverseTwo b) - ((N:ℝ)/2)/b.totient)| := by congr 1; ring
    _ ≤ _ := hab
    _ ≤ D*(N:ℝ)/L^A + (D*2^A)*(N:ℝ)/L^A := add_le_add uu (ll.trans hlscale)
    _ = _ := by ring

end Erdos287SquareDivisors
namespace Erdos287SquareDivisors
open Filter Finset
open scoped BigOperators Topology

private lemma shift_not_two_dvd {q : ℕ} (hq : 0<q) : ¬2 ∣ 2*q-1 := by
  rintro ⟨k,hk⟩
  omega

private lemma even_progression_mass {b : ℕ} (hb : 2 ∣ b) (N : ℕ) :
    progressionMass N b = 0 := by
  apply 𝓻
  intro q hq
  have hp := (𝒤.mp (𝒤.mp hq).1).2.pos
  exact if_neg (fun hw => shift_not_two_dvd hp (hb.trans hw))

private lemma even_squarefree_mass {d : ℕ} (hd : 2 ∣ d) (N : ℕ) :
    squarefreeMass N d = 0 := by
  apply 𝓻
  intro q hq
  have hp := (𝒤.mp (𝒤.mp hq).1).2.pos
  exact if_neg (fun hw => shift_not_two_dvd hp (hd.trans hw.1))

private lemma weighted_small_progression {N d r : ℕ} (hd : Odd d)
    (ε : ℝ) (he : 0 ≤ ε) (H : Odd (d.lcm (r^2)) →
      |progressionMass N (d.lcm (r^2)) - ((N:ℝ)/2)/(d.lcm (r^2)).totient| ≤ ε) :
    |(𝒜 r:ℝ)*progressionMass N (d.lcm (r^2)) -
       ((N:ℝ)/2)*densityTerm d r| ≤ ε := by
  by_cases ho : Odd r
  · have hl : Odd (d.lcm (r^2)) := by
      apply 𝕦.mp
      intro hh
      have hbad := hh.two_dvd.trans (𝖊 d (r^2))
      exact (𝕦.mpr (hd.mul (show Odd (r^2) from ho.pow))) (even_iff_two_dvd.mpr hbad)
    have hμ : |(𝒜 r:ℝ)| ≤ 1 := by
      exact_mod_cast (𝒹 (n:=r))
    rw [densityTerm,if_pos ho]
    calc
      _ = |(𝒜 r:ℝ)| *
        |progressionMass N (d.lcm (r^2)) - ((N:ℝ)/2)/(d.lcm (r^2)).totient| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ 1*ε := mul_le_mul hμ (H hl) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · have h2 := (𝕥.mp ho).two_dvd
    have hh := h2.trans ((dvd_pow_self r (by decide : 2≠0)).trans (ī d (r^2)))
    simpa [densityTerm,ho,even_progression_mass hh] using he

private lemma scaled_cutoff_error (X L T U C H : ℝ) (hX : 0<X) (hT : 1≤T)
    (hTL : T≤L) (hLT : L≤2*T) (hroot : L^32≤𝒢 X) (hU : U≤2*𝒢 X)
    (hC : 0≤C) (hH : 0≤H) :
    T^32*(C*X/L^40) + L*(2*X/T^32+U) + (X/2)*(H*(1/T^8)) ≤
      (C+6+H)*X/T^8 := by
  have hTp : 0<T := by linarith
  have hLp : 0<L := by linarith
  have h1 : 1≤L := hT.trans hTL
  have hsum : T^32*(C*X/L^40) ≤ C*X/T^8 := calc
    _ ≤ T^32*(C*X/T^40) := by gcongr
    _ = _ := by field_simp [hTp.ne']
  have h31 : T^8 ≤ T^31 := pow_le_pow_right₀ hT (by decide)
  have hdisc : L*(2*X/T^32) ≤ 4*X/T^8 := calc
    _ ≤ (2*T)*(2*X/T^32) := by gcongr
    _ = 4*X/T^31 := by field_simp [hTp.ne']; ring
    _ ≤ _ := by gcongr
  have h9 : L*T^8 ≤ 𝒢 X := calc
    _ ≤ L*L^8 := by gcongr
    _ = L^9 := by ring
    _ ≤ L^32 := pow_le_pow_right₀ h1 (by decide)
    _ ≤ _ := hroot
  have hUerr : L*U ≤ 2*X/T^8 := by
    refine (mul_le_mul_of_nonneg_left hU hLp.le).trans ?_
    apply (le_div_iff₀ (pow_pos hTp _)).2
    calc
      _ = 2*𝒢 X*(L*T^8) := by ring
      _ ≤ 2*𝒢 X*𝒢 X := mul_le_mul_of_nonneg_left h9 (by positivity)
      _ = _ := by nlinarith only [𝓊 hX.le]
  have hcoef : X/2*(H*(1/T^8)) ≤ H*X/T^8 := by
    apply (le_div_iff₀ (pow_pos hTp _)).2
    calc
      _ = X*H/2 := by field_simp [hTp.ne']
      _ ≤ H*X := by nlinarith only [mul_nonneg hH hX.le]
  rw [mul_add]
  calc
    _ ≤ C*X/T^8 + (4*X/T^8+2*X/T^8) + H*X/T^8 :=
      add_le_add (add_le_add hsum (add_le_add hdisc hUerr)) hcoef
    _ = _ := by ring

/-- The uniform squarefree mass estimate, with the displayed normalization
used in the proposed split of the upper short-divisor reduction. -/
theorem squarefree_mass_uniform
    (hprog : ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, Odd b →
       (b:ℝ) ≤ 𝒝 N ^ 66 →
       |progressionMass N b - ((N:ℝ)/2) / b.totient| ≤ C*(N:ℝ)/𝒝 N ^ 40) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ 𝒠 1 ⌊𝒝 (N:ℝ)^2⌋₊,
      |squarefreeMass N d - ((N:ℝ)/2)*(if Odd d then ∑' r:ℕ,densityTerm d r else 0)| ≤
        (N:ℝ)/(10000*((⌊𝒝 (N:ℝ)^2⌋₊:ℕ)+1:ℝ)^2) := by
  obtain ⟨C,hC,H⟩ := hprog
  let V := ∑' r:ℕ, 1/(r:ℝ)^(5/4:ℝ)
  let M := C+6+V
  have hV : 0≤V := tsum_nonneg fun r => by positivity
  have hM : 0<M := by dsimp [M]; linarith
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := 𝓐.comp hNat
  have htend : Tendsto (fun n:ℕ => (⌊𝒝 (n:ℝ)⌋₊:ℝ)) atTop atTop :=
    hNat.comp (tendsto_nat_floor_atTop.comp hlog)
  have hroot : ∀ᶠ x:ℝ in atTop, 𝒝 x ^ 32 ≤ 𝒢 x := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 32 (by norm_num : (0:ℝ)<1/2)).bound
      (by norm_num : (0:ℝ)<1),eventually_ge_atTop (1:ℝ)] with x he hx
    simpa only [𝒧,abs_of_nonneg (𝒵 (𝓂 hx) _),
      abs_of_nonneg (𝒵 (by linarith : 0≤x) _),one_mul,ĺ, 𝓚,abs_of_nonneg (pow_nonneg (𝓂 hx) 32)] using he
  filter_upwards [H,hNat.eventually hroot,htend.eventually_ge_atTop (250000*M),
    htend.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with N hAP h32 hscale h1 hN
  intro d hd
  by_cases ho : Odd d
  · rw [if_pos ho]
    let L := 𝒝 (N:ℝ)
    let T := ⌊L⌋₊
    let R := T^32
    have hT : 1≤(T:ℝ) := h1
    have hTp : 0<(T:ℝ) := by linarith
    have hTL : (T:ℝ)≤L := 𝓃 (𝓂 (by exact_mod_cast hN))
    have hLT : L ≤ 2*(T:ℝ) := by have h := 𝒷 L; change L<(T:ℝ)+1 at h; linarith
    have hLp : 0<L := by linarith
    have hRp : 0<R := by dsimp [R]; exact pow_pos (by exact_mod_cast hTp) _
    have hRc : (R:ℝ) = (T:ℝ)^32 := by simp [R]
    have hRs : (R:ℝ) ≤ 𝒢 (N:ℝ) := by
      rw [hRc]; exact (pow_le_pow_left₀ (by positivity) hTL _).trans h32
    have hx : 0<(N:ℝ) := by exact_mod_cast hN
    have hRu : R ≤ 𝔭 (2*N) := by
      apply Nat.le_sqrt'.2
      have hh := pow_le_pow_left₀ (by positivity : 0≤(R:ℝ)) hRs 2
      rw [𝓊 hx.le] at hh
      have h' : R^2≤N := by exact_mod_cast hh
      omega
    let ε := C*(N:ℝ)/L^40
    have hε : 0≤ε := by dsimp [ε]; positivity
    have hdpos := (𝒡.mp hd).1
    have hsmall (r:ℕ) (hr:r∈𝒠 1 R) :
        |(𝒜 r:ℝ)*progressionMass N (d.lcm (r^2)) -
         ((N:ℝ)/2)*densityTerm d r| ≤ ε := by
      have hrp := (𝒡.mp hr).1
      apply weighted_small_progression ho ε hε
      intro hodd
      apply hAP _ hodd
      have hprod := 𝓺 (Nat.mul_pos hdpos (pow_pos hrp 2)) (𝖊 d (r^2))
      have hdr : (d:ℝ) ≤ L^2 := (𝓨 (by positivity : 0≤L^2)).1 (𝒡.mp hd).2
      have hrr : (r:ℝ) ≤ L^32 := calc
        _ ≤ (R:ℝ) := by exact_mod_cast (𝒡.mp hr).2
        _ = _ := hRc
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hTL _
      calc
        _ ≤ (d:ℝ)*(r:ℝ)^2 := by exact_mod_cast hprod
        _ ≤ L^2*(L^32)^2 := by gcongr
        _ = _ := by ring
    have herr := squarefree_mass_discrepancy hN hdpos hRp hRu ε hsmall
    have hrootU : (𝔭 (2*N):ℝ) ≤ 2*𝒢 (N:ℝ) := by
      have Hsq : (𝔭 (2*N):ℝ)^2 ≤ 2*(N:ℝ) := by exact_mod_cast Nat.sqrt_le' (2*N)
      nlinarith [𝓊 hx.le,𝓁 (N:ℝ),sq_nonneg ((𝔭 (2*N):ℝ) - 2*𝒢 (N:ℝ))]
    have hquarter : (R:ℝ)^(1/4:ℝ) = (T:ℝ)^8 := by
      rw [hRc,← ć (by positivity)]
      norm_num
    rw [hquarter,hRc] at herr
    have hbnd := herr.trans (scaled_cutoff_error (N:ℝ) L T (𝔭 (2*N)) C V hx hT hTL hLT h32 hrootU hC.le hV)
    refine hbnd.trans ?_
    have hD : ((⌊L^2⌋₊:ℕ):ℝ)+1 ≤ 5*(T:ℝ)^2 := calc
      _ ≤ L^2+1 := by gcongr; exact 𝓃 (sq_nonneg L)
      _ ≤ (2*(T:ℝ))^2+1 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg ((T:ℝ)-1)]
    have hT4 : 250000*M ≤ (T:ℝ)^4 := by
      exact hscale.trans (by simpa using (pow_le_pow_right₀ hT (by decide : 1≤4)))
    have hin : M*(10000*((⌊L^2⌋₊:ℕ)+1:ℝ)^2) ≤ (T:ℝ)^8 := calc
      _ ≤ M*(10000*(5*(T:ℝ)^2)^2) := by gcongr
      _ = (250000*M)*(T:ℝ)^4 := by ring
      _ ≤ (T:ℝ)^4*(T:ℝ)^4 := mul_le_mul_of_nonneg_right hT4 (by positivity)
      _ = _ := by ring
    change M*(N:ℝ)/(T:ℝ)^8 ≤ (N:ℝ)/(10000*((⌊L^2⌋₊:ℕ)+1:ℝ)^2)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      _ = (N:ℝ)*(M*(10000*((⌊L^2⌋₊:ℕ)+1:ℝ)^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hin hx.le
  · rw [if_neg ho,even_squarefree_mass (𝕥.mp ho).two_dvd]
    simp only [mul_zero,sub_zero,abs_zero]
    positivity

end Erdos287SquareDivisors
namespace Erdos287SquareDivisors
open Filter Finset
open scoped BigOperators Topology

private lemma registered_mass (N d : ℕ) :
    (∑ q ∈ ((𝒠 1 N).filter 𝓙).filter
        (fun q => N ≤ 2*q-1 ∧ Squarefree (2*q-1)),
      if d ∣ 2*q-1 then 𝒝 q else 0) = squarefreeMass N d := by
  simp only [squarefreeMass,dyadicPrimes,𝒼]
  apply 𝒣 rfl
  intro q hq
  by_cases hp : 𝓙 q <;> by_cases he : N ≤ 2*q-1 <;> by_cases hs : Squarefree (2*q-1) <;>
    by_cases hd : d ∣ 2*q-1 <;> simp [hp,he,hs,hd]

/-- Distribution estimate with the exact finite prime sum and tolerance
of the squarefree distribution hypothesis. -/
theorem squarefree_prime_distribution_of_bv (hBV : Erdos287MajorArcs.EndpointBV) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ 𝒠 1 (⌊𝒝 (N : ℝ) ^ 2⌋₊),
    |(∑ q ∈ ((𝒠 1 N).filter 𝓙).filter
        (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
        if d ∣ 2 * q - 1 then 𝒝 q else 0) -
      (N : ℝ) / 2 * (if Odd d then
        ∑' r : ℕ, if Odd r then
          (𝒜 r : ℝ) / ((d.lcm (r ^ 2)).totient : ℝ)
        else 0
      else 0)| ≤
        (N : ℝ) / (10000 * ((⌊𝒝 (N : ℝ) ^ 2⌋₊ : ℕ) + 1 : ℝ) ^ 2) := by
  filter_upwards [squarefree_mass_uniform (dyadic_log_powers hBV 40 66 (by decide))] with N hN
  intro d hd
  rw [registered_mass]
  exact hN d hd

end Erdos287SquareDivisors

open Filter
open scoped BigOperators

/-- Uniform distribution of the squarefree shifts of the primes, unconditionally. -/
theorem erdos287_squarefree_prime_distribution :
∀ᶠ N : ℕ in atTop, ∀ d ∈ 𝒠 1 (⌊𝒝 (N : ℝ) ^ 2⌋₊),
    |(∑ q ∈ ((𝒠 1 N).filter 𝓙).filter
        (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
        if d ∣ 2 * q - 1 then 𝒝 q else 0) -
      (N : ℝ) / 2 * (if Odd d then
        ∑' r : ℕ, if Odd r then
          (𝒜 r : ℝ) / ((d.lcm (r ^ 2)).totient : ℝ)
        else 0
      else 0)| ≤
        (N : ℝ) / (10000 * ((⌊𝒝 (N : ℝ) ^ 2⌋₊ : ℕ) + 1 : ℝ) ^ 2) :=
  Erdos287SquareDivisors.squarefree_prime_distribution_of_bv OAI.LargePrimeGaps.bombieriVinogradov


end

noncomputable section
namespace ErdosSeriesLimit
open scoped BigOperators Topology
open Filter
noncomputable def summand (b : ℕ) : ℝ :=
  let c := b / Nat.gcd b 2
  ((𝒜 b : ℝ) ^ 2 * (𝒜 c : ℝ)) /
    ((𝔇 b : ℝ) * (𝔇 c : ℝ))

private noncomputable def weight (p : ℕ) : ℝ := 1 / ((p - 1 : ℕ) : ℝ) ^ 2

private lemma weight_nonneg (p : ℕ) : 0 ≤ weight p := by
  unfold weight
  positivity

-- For squarefree b, removing the factor 2 leaves the totient unchanged.
private lemma totient_div_gcd_two {b : ℕ} (hb : Squarefree b) :
    𝔇 (b / Nat.gcd b 2) = 𝔇 b := by
  rcases (Nat.dvd_prime 𝓹).mp (ĩ b 2) with h | h
  · simp [h]
  rw [h]
  have hdvd : 2 ∣ b := h ▸ Ľ b 2
  have hmul : 2 * (b / 2) = b := by
    simpa [mul_comm] using 𝓰 hdvd
  have hcop : 𝓆 2 (b / 2) := 𝔿 (hmul.symm ▸ hb)
  calc
    𝔇 (b / 2) = 𝔇 (2 * (b / 2)) := by
      rw [𝖉 hcop, ĥ 𝓹]
      simp
    _ = 𝔇 b := by rw [hmul]

private lemma abs_summand_le {b : ℕ} (hb : Squarefree b) :
    |summand b| ≤ ∏ p ∈ b.primeFactors, weight p := by
  have hmu : (𝒜 b : ℝ) ^ 2 = 1 := by
    exact_mod_cast 𝔬 hb
  have hmu' : |(𝒜 (b / Nat.gcd b 2) : ℝ)| ≤ 1 := by
    exact_mod_cast 𝒹 (n := b / Nat.gcd b 2)
  have htot : 𝔇 b = ∏ p ∈ b.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, 𝓼 hb,
      Nat.div_self (𝒲 hb.ne_zero), one_mul]
  calc
    |summand b| ≤ 1 / (𝔇 b : ℝ) ^ 2 := by
      simp only [summand, hmu, one_mul, totient_div_gcd_two hb, ← pow_two, abs_div,
        abs_of_nonneg (sq_nonneg (𝔇 b : ℝ))]
      exact div_le_div_of_nonneg_right hmu' (sq_nonneg _)
    _ = ∏ p ∈ b.primeFactors, weight p := by
      simp only [htot, 𝖔, weight, one_div, Finset.prod_inv_distrib,
        Finset.prod_pow]

private def smallPrimes : Finset ℕ := {2, 3, 5, 7}

private def largePrimes (M : ℕ) : Finset ℕ := (𝒠 11 M).filter 𝓙

private lemma mem_smallPrimes_of_prime {p : ℕ} (hp : p.Prime) (hlt : p < 11) :
    p ∈ smallPrimes := by
  have h : ∀ p : Fin 11, p.val.Prime → p.val ∈ smallPrimes := by decide
  exact h ⟨p, hlt⟩ hp

-- Each squarefree index contributes at most the product of its prime weights.
private lemma summand_mass_le (M : ℕ) :
    ∑ b ∈ 𝒠 1 M, |summand b| ≤
      ∏ p ∈ smallPrimes ∪ largePrimes M, (1 + weight p) := by
  classical
  let T := (𝒠 1 M).filter Squarefree
  have hinj : 𝖜 𝕿 ↑T := by
    intro b hb c hc heq
    have hb' := (𝒤.mp hb).2
    have hc' := (𝒤.mp hc).2
    rw [← 𝓼 hb', ← 𝓼 hc', heq]
  have hsubset : T.image 𝕿 ⊆ (smallPrimes ∪ largePrimes M).powerset := by
    intro f hf
    obtain ⟨b, hb, rfl⟩ := 𝔲.mp hf
    apply Finset.mem_powerset.mpr
    intro p hp
    obtain ⟨hprime, hdvd, hb0⟩ := 𝔣.mp hp
    have hbM := (𝒡.mp (𝒤.mp hb).1).2
    have hpM := (𝓺 (𝒲 hb0) hdvd).trans hbM
    by_cases h : p < 11
    · exact Finset.mem_union_left _ (mem_smallPrimes_of_prime hprime h)
    · exact Finset.mem_union_right _
        (𝒤.mpr ⟨𝒡.mpr ⟨by omega, hpM⟩, hprime⟩)
  calc
    ∑ b ∈ 𝒠 1 M, |summand b| = ∑ b ∈ T, |summand b| := by
      symm
      rw [𝒼]
      apply 𝒣 rfl
      intro b _
      by_cases hb : Squarefree b
      · simp [hb]
      · simp [hb, summand, 𝓯 hb]
    _ ≤ ∑ b ∈ T, ∏ p ∈ b.primeFactors, weight p := by
      exact 𝒥 fun b hb => abs_summand_le (𝒤.mp hb).2
    _ = ∑ f ∈ T.image 𝕿, ∏ p ∈ f, weight p := (𝓶 (f := fun f => ∏ p ∈ f, weight p) hinj).symm
    _ ≤ ∑ f ∈ (smallPrimes ∪ largePrimes M).powerset, ∏ p ∈ f, weight p := 𝒭 hsubset fun f _ _ => Đ fun p _ => weight_nonneg p
    _ = _ := (Finset.prod_one_add (f := weight) _).symm

private lemma largePrimes_weight_sum_le (M : ℕ) :
    ∑ p ∈ largePrimes M, weight p ≤ 1 / 16 := by
  let g (k : ℕ) : ℝ := 1 / (4 * ((k : ℝ) + 4))
  calc
    ∑ p ∈ largePrimes M, weight p ≤ ∑ p ∈ (𝒦 M).image (2 * · + 11), weight p := by
      refine 𝒭 (fun p hp => ?_) fun p _ _ => weight_nonneg p
      simp only [largePrimes, 𝒤, 𝒡] at hp
      obtain ⟨k, hk⟩ := hp.2.odd_of_ne_two (by omega)
      exact 𝔲.mpr ⟨k - 5, 𝒰.mpr (by omega), by omega⟩
    _ = ∑ k ∈ 𝒦 M, weight (2 * k + 11) := 𝓶 fun a _ b _ h => by omega
    _ ≤ ∑ k ∈ 𝒦 M, (g k - g (k + 1)) := 𝒥 fun k _ => by
      rw [weight, show 2 * k + 11 - 1 = 2 * k + 10 by omega]
      push_cast [g]
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [𝒩 (α := ℝ) k]
    _ ≤ _ := by
      rw [Finset.sum_range_sub']
      norm_num [g]
      positivity

private lemma prime_product_le (M : ℕ) :
    ∏ p ∈ smallPrimes ∪ largePrimes M, (1 + weight p) ≤ 629 / 216 := by
  have hdisjoint : Disjoint smallPrimes (largePrimes M) := by
    apply 𝔂.mpr
    intro p hp hp'
    have hp11 := (𝒡.mp (𝒤.mp hp').1).1
    simp [smallPrimes] at hp
    omega
  have hsmall : ∏ p ∈ smallPrimes, (1 + weight p) = (3145 : ℝ) / 1152 := by
    norm_num [smallPrimes, 𝕨, weight]
  have := (Real.prod_one_add_le_exp_sum (largePrimes M) weight_nonneg).trans
    (𝖅.mpr (largePrimes_weight_sum_le M))
  have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 16) (by norm_num) (by norm_num)
  rw [𝕊 hdisjoint, hsmall]
  norm_num at this
  linarith

private lemma absoluteBound (M : ℕ) :
    ∑ b ∈ 𝒠 1 M, |summand b| ≤ 629/216 :=
  (summand_mass_le M).trans (prime_product_le M)

private def paritySign (n : ℕ) : ℝ := if 2 ∣ n then -1 else 1

private lemma sign_mul {m n : ℕ} (hmn : m.Coprime n) :
    paritySign (m*n) = paritySign m * paritySign n := by
  by_cases hm : 2 ∣ m <;> by_cases hn : 2 ∣ n
  · have hd : 2 ∣ Nat.gcd m n := Nat.dvd_gcd hm hn
    rw [hmn] at hd
    norm_num at hd
  all_goals simp [paritySign, 𝓹.dvd_mul, hm, hn]

private lemma summand_repr (b : ℕ) :
    summand b = paritySign b * (𝒜 b : ℝ) / (𝔇 b : ℝ)^2 := by
  by_cases hb : Squarefree b
  · have hmu : (𝒜 b : ℝ)^2 = 1 := by
      exact_mod_cast 𝔬 hb
    simp only [summand, hmu, one_mul, totient_div_gcd_two hb, ← pow_two]
    by_cases htwo : 2 ∣ b
    · have hgc : Nat.gcd b 2 = 2 := Nat.gcd_eq_right htwo
      have hh : 2*(b/2)=b := by simpa [mul_comm] using 𝓰 htwo
      have hc : 𝓆 2 (b/2) := 𝔿 (hh.symm ▸ hb)
      have hv : 𝒜 b = - 𝒜 (b/2) := by
        calc
          _ = 𝒜 (2*(b/2)) := congrArg _ hh.symm
          _ = _ := by simp [𝓽.map_mul_of_coprime hc, 𝓫 𝓹]
      simp [paritySign, htwo, hgc, hv]
    · have hgc : Nat.gcd b 2 = 1 := (𝓹.coprime_iff_not_dvd.mpr htwo).symm
      simp [paritySign, htwo, hgc]
  · have hz := 𝓯 hb
    simp [summand, hz]

theorem summand_mul {m n : ℕ} (hc : 𝓆 m n) :
    summand (m*n) = summand m * summand n := by
  simp only [summand_repr, sign_mul hc, 𝖉 hc,
    𝓽.map_mul_of_coprime hc, 𝔈, 𝕺, mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

theorem summable_norm (ha : ∀ M : ℕ, ∑ b ∈ 𝒠 1 M, |summand b| ≤ 629/216) :
    Summable (fun n : ℕ => ‖summand n‖) := by
  apply summable_of_sum_range_le (c := (629 : ℝ)/216) (fun n => norm_nonneg _)
  intro N
  cases N with
  | zero => norm_num
  | succ M =>
    have hset : 𝒦 (M+1) = insert 0 (𝒠 1 M) := by
      ext n
      simp only [𝒰, 𝕍, 𝒡]
      omega
    rw [hset, 𝓠 (by simp)]
    have hz : summand 0 = 0 := by simp [summand]
    simpa [hz, 𝒧] using ha M

def localFactor (p : ℕ) : ℝ := if p = 2 then 2 else 1-1/((p : ℝ)-1)^2

private lemma local_prime {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, summand (p ^ e)) = localFactor p := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · have hOne : summand 1 = 1 := by norm_num [summand_repr, paritySign]
    simp only [𝓠, ā, zero_ne_one, not_false_eq_true, Ā, pow_zero, pow_one, hOne]
    by_cases h : p = 2
    · subst p
      norm_num [localFactor, summand_repr, paritySign, 𝓫 𝓹]
    · have htwo : ¬2 ∣ p := by
        intro hd
        rcases (Nat.dvd_prime hp).1 hd with h1 | h2 <;> omega
      rw [summand_repr, localFactor, if_neg h, paritySign, if_neg htwo, 𝓫 hp, ĥ hp, 𝕸 hp.one_lt.le]
      push_cast
      ring
  · intro e he
    have he0 : e ≠ 0 := by intro h; simp [h] at he
    have he1 : e ≠ 1 := by intro h; simp [h] at he
    simp [summand_repr, 𝔹 hp he0, he1]

theorem local_product :
    HasProd (fun p : 𝔓 => localFactor p) (∑' n : ℕ, summand n) := by
  have hh := EulerProduct.eulerProduct_hasProd (f := summand)
    (show summand 1 = 1 by norm_num [summand_repr, paritySign])
    (fun h => summand_mul h) (summable_norm absoluteBound) (show summand 0 = 0 by simp [summand])
  exact hh.congr_fun (fun p => (local_prime p.2).symm)

private def firstPrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23}

private lemma factor_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ localFactor p := by
  by_cases h : p=2
  · simp [localFactor,h]
  rw [localFactor, if_neg h]
  have hx : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hh : (1 : ℝ) ≤ ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
  exact sub_nonneg.mpr ((div_le_iff₀ (zero_lt_one.trans_le hh)).2 (by linarith))

theorem signed_sum_cap :
    (∑' n : ℕ, summand n) ≤ 2 * (402243205 : ℝ)/603979776 := by
  have ht := EulerProduct.eulerProduct (f := summand)
    (show summand 1 = 1 by norm_num [summand_repr, paritySign])
    (fun h => summand_mul h) (summable_norm absoluteBound) (show summand 0 = 0 by simp [summand])
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (24 : ℕ)] with N hN
  have hset : firstPrimes ⊆ N.primesBelow := by
    intro p hp
    have hsmall : ∀ k ∈ firstPrimes, k < 24 ∧ k.Prime := by decide
    obtain ⟨hl, hprime⟩ := hsmall p hp
    exact 𝒤.mpr ⟨𝒰.mpr (hl.trans_le hN), hprime⟩
  have heq : (∏ p ∈ N.primesBelow, ∑' e : ℕ, summand (p^e)) =
      ∏ p ∈ N.primesBelow, localFactor p := by
    apply 𝕌 rfl
    exact fun p hp => local_prime (𝒤.mp hp).2
  rw [heq]
  calc
    _ ≤ ∏ p ∈ firstPrimes, localFactor p := 𝔘 hset
        (fun p hp => factor_nonneg (𝒤.mp hp).2) (by
          intro p hp hnot
          have h : p ≠ 2 := by intro eq; simp [eq, firstPrimes] at hnot
          simp only [localFactor, if_neg h, sub_le_self_iff]
          positivity)
    _ = _ := by norm_num [firstPrimes, localFactor, 𝕨]

/-- Euler's product over odd primes, with the factor at two set equal to one. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : 𝔓, if (p : ℕ) = 2 then 1 else 1-1/((p : ℝ)-1)^2

theorem signed_sum_eq : (∑' n : ℕ, summand n) = 2*twinPrimeConstant := by
  let two : 𝔓 := ⟨2, 𝓹⟩
  have hc := hasProd_ite_eq two (1/2 : ℝ)
  have he := local_product.mul hc
  have hc' : HasProd (fun p : 𝔓 =>
      if (p : ℕ) = 2 then (1:ℝ) else 1-1/((p:ℝ)-1)^2)
      ((∑' n : ℕ, summand n) * (1/2)) := by
    apply he.congr_fun
    intro p
    by_cases h : p = two
    · subst p
      norm_num [two, localFactor]
      rfl
    · have hval : (p : ℕ) ≠ 2 := fun hh => h (Subtype.ext hh)
      simp [localFactor, hval, h]
  have h := hc'.tprod_eq
  change twinPrimeConstant = _ at h
  linarith

theorem twinPrimeConstant_cap : twinPrimeConstant < 2/3 - 1/2000 := by
  linarith only [signed_sum_eq, signed_sum_cap]

theorem partial_sums_tendsto :
    Tendsto (fun M : ℕ => ∑ b ∈ 𝒠 1 M, summand b)
      atTop (𝓝 (2*twinPrimeConstant)) := by
  have hh := (summable_norm absoluteBound).of_norm.hasSum.tendsto_sum_nat
  rw [signed_sum_eq] at hh
  refine (hh.comp (tendsto_add_atTop_nat 1)).congr (fun M => ?_)
  change (∑ b ∈ 𝒦 (M+1), summand b) = _
  have hset : 𝒦 (M+1) = insert 0 (𝒠 1 M) := by
    ext n
    simp only [𝒰, 𝕍, 𝒡]
    omega
  rw [hset, 𝓠 (by simp)]
  simp [summand]

/-- Product over all integer indices at or above 11, including composite indices. -/
private lemma tail_factors (N : ℕ) (hN : 11 ≤ N) :
    (∏ p ∈ 𝓘 11 N, localFactor p) =
      9*((N:ℝ)-1)/(10*((N:ℝ)-2)) := by
  induction N, hN using ļ with
  | base => norm_num
  | succ N hN ih =>
    rw [Finset.prod_Ico_succ_top hN, ih]
    have hn : (11:ℝ) ≤ N := by exact_mod_cast hN
    have hne : N ≠ 2 := by omega
    rw [localFactor, if_neg hne]
    push_cast
    have h1 : (N:ℝ)-1 ≠ 0 := by linarith
    have h2 : (N:ℝ)-2 ≠ 0 := by linarith
    have hs : (N:ℝ)+1-2 = (N:ℝ)-1 := by ring
    rw [hs]
    field_simp [h1,h2]
    ring

/-- Rational lower margin for the short-divisor lower bound in R1.H2.R1.H2. -/
theorem twinPrimeConstant_floor : (315/512 : ℝ) ≤ twinPrimeConstant := by
  have ht := EulerProduct.eulerProduct (f := summand)
    (show summand 1 = 1 by norm_num [summand_repr, paritySign])
    (fun h => summand_mul h) (summable_norm absoluteBound) (show summand 0 = 0 by simp [summand])
  suffices hh : 2*(315/512 : ℝ) ≤ ∑' n : ℕ, summand n by
    rw [signed_sum_eq] at hh
    linarith
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (11 : ℕ)] with N hN
  have hchoose : N.primesBelow ⊆ smallPrimes ∪ 𝓘 11 N := by
    intro p hp
    obtain ⟨hl, hprime⟩ := 𝒤.mp hp
    have hlt : p < N := 𝒰.mp hl
    by_cases h : 11 ≤ p
    · exact 𝔞.mpr (Or.inr (𝓈.mpr ⟨h,hlt⟩))
    · have hsmall : ∀ i ∈ 𝒦 11, i.Prime → i ∈ smallPrimes := by decide
      exact 𝔞.mpr (Or.inl (hsmall p (𝒰.mpr (by omega)) hprime))
  have hd : Disjoint smallPrimes (𝓘 11 N) := by
    apply 𝔂.mpr
    intro p hs hp
    have hsmall : ∀ i ∈ smallPrimes, i < 11 := by decide
    exact (hsmall p hs).not_ge (𝓈.mp hp).1
  have hnonneg : ∀ p ∈ smallPrimes ∪ 𝓘 11 N, 0 ≤ localFactor p := by
    intro p hp
    rcases 𝔞.mp hp with h | h
    · have hp' : ∀ i ∈ smallPrimes, i.Prime := by decide
      exact factor_nonneg (hp' p h)
    · have hb := (𝓈.mp h).1
      have hb' : (11:ℝ) ≤ p := by exact_mod_cast hb
      rw [localFactor, if_neg (by omega : p ≠ 2)]
      apply sub_nonneg.mpr
      exact (div_le_one (sq_pos_of_pos (by linarith : 0 < (p:ℝ)-1))).mpr (by nlinarith [sq_nonneg ((p:ℝ)-2)])
  have hs : ∏ p ∈ smallPrimes, localFactor p = 2*(175/256 : ℝ) := by
    norm_num [smallPrimes, localFactor, 𝕨]
  have hu : ∏ p ∈ smallPrimes ∪ 𝓘 11 N, localFactor p ≤
      ∏ p ∈ N.primesBelow, localFactor p := 𝔘 hchoose hnonneg (by
      intro p hp hnot
      have hp2 : p ≠ 2 := by
        intro he
        subst p
        exact hnot (𝒤.mpr ⟨𝒰.mpr (by omega),𝓹⟩)
      simp only [localFactor, if_neg hp2, sub_le_self_iff]
      positivity)
  have heq : (∏ p ∈ N.primesBelow, ∑' e : ℕ, summand (p^e)) =
      ∏ p ∈ N.primesBelow, localFactor p := by
    apply 𝕌 rfl
    exact fun p hp => local_prime (𝒤.mp hp).2
  rw [heq]
  apply le_trans _ hu
  rw [𝕊 hd, hs,tail_factors N hN]
  have hN' : (11:ℝ) ≤ N := by exact_mod_cast hN
  have htail : (9/10:ℝ) ≤ 9*((N:ℝ)-1)/(10*((N:ℝ)-2)) := by
    apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<10) (by linarith : 0 < (N:ℝ)-2))).mpr
    linarith
  nlinarith only [htail]

end ErdosSeriesLimit

namespace Erdos287ShortDivisors
open Filter Finset
open scoped BigOperators Topology

/-- Transfer the two Möbius partial-sum limits through the absolutely summable
correction in the logarithmically weighted Dirichlet convolution. -/
theorem logarithmic_convolution_limit (g v₀ v₁ : ℕ → ℝ) (C : ℝ)
    (h₀ : Tendsto v₀ atTop (𝓝 0)) (h₁ : Tendsto v₁ atTop (𝓝 1))
    (hC₀ : ∀ n, |v₀ n| ≤ C) (hC₁ : ∀ n, |v₁ n| ≤ C)
    (hg : Summable (fun b : ℕ => |g (b+1)| * (1 + |𝒝 (b+1 : ℕ)|))) :
    Tendsto (fun n : ℕ => ∑' b : ℕ, g (b+1) *
      (v₁ (n/(b+1)) - 𝒝 (b+1 : ℕ) * v₀ (n/(b+1))))
      atTop (𝓝 (∑' b : ℕ, g (b+1))) := by
  apply tendsto_tsum_of_dominated_convergence (hg.mul_right C)
  · intro b
    have hd : Tendsto (fun n : ℕ => n/(b+1)) atTop atTop := by
      apply tendsto_atTop.2
      intro k
      filter_upwards [eventually_ge_atTop (k*(b+1))] with n hn
      exact (𝒾 (by omega)).2 hn
    have h := (h₁.comp hd).sub ((h₀.comp hd).const_mul (𝒝 (b+1 : ℕ)))
    simpa [ĉ] using h.const_mul (g (b+1))
  · apply Eventually.of_forall
    intro n b
    rw [𝒧, abs_mul]
    calc
      _ ≤ |g (b+1)| * (|v₁ (n/(b+1))| + |𝒝 (b+1 : ℕ) * v₀ (n/(b+1))|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
      _ ≤ |g (b+1)| * (C + |𝒝 (b+1 : ℕ)| * C) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add (hC₁ _)
          (mul_le_mul_of_nonneg_left (hC₀ _) (abs_nonneg _))) (abs_nonneg _)
      _ = _ := by ring

noncomputable def shortSum (N : ℕ) : ℝ :=
  ∑ q ∈ ((Icc 1 N).filter 𝓙).filter
    (fun q => N ≤ 2*q-1 ∧ Squarefree (2*q-1)), 𝒝 q * ∑ d ∈ (2*q-1).divisors.filter (fun d : ℕ => (d:ℝ) ≤ 𝒝 N ^ 2),
      (-(𝒜 d : ℝ)) * 𝒝 d

private lemma half_interval (N : ℕ) :
    ((Icc 1 N).filter 𝓙).filter (fun q => N ≤ 2*q-1 ∧ Squarefree (2*q-1)) =
    (Icc ((N+2)/2) N).filter (fun q => q.Prime ∧ Squarefree (2*q-1)) := by
  ext q
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hq,hN⟩,hp⟩,hw,hs⟩
    exact ⟨⟨by omega,hN⟩,hp,hs⟩
  · rintro ⟨⟨hq,hN⟩,hp,hs⟩
    exact ⟨⟨⟨hp.one_lt.le,hN⟩,hp⟩,by omega,hs⟩

/-- The arithmetic limit implies both registered bounds, including the cleared
denominators and integer endpoints of the lower-bound child. -/
theorem registered_bounds (h : Tendsto (fun N : ℕ => shortSum N / N)
    atTop (𝓝 ErdosSeriesLimit.twinPrimeConstant)) :
    (∀ᶠ N : ℕ in atTop, 3 * (N:ℝ) / 5 ≤ shortSum N) ∧
    (∀ᶠ N : ℕ in atTop, shortSum N ≤ 2 * (N:ℝ) / 3) ∧
    (∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → 3 * (N:ℝ) ≤ 5 *
      ∑ q ∈ (Icc ((N+2)/2) N).filter (fun q => q.Prime ∧ Squarefree (2*q-1)), 𝒝 q * ∑ d ∈ (2*q-1).divisors.filter (fun d : ℕ => (d:ℝ) ≤ 𝒝 N ^ 2),
          (-(𝒜 d : ℝ)) * 𝒝 d) := by
  have hlo : (3/5:ℝ) < ErdosSeriesLimit.twinPrimeConstant :=
    lt_of_lt_of_le (by norm_num) ErdosSeriesLimit.twinPrimeConstant_floor
  have hhi : ErdosSeriesLimit.twinPrimeConstant < (2/3:ℝ) :=
    ErdosSeriesLimit.twinPrimeConstant_cap.trans (by norm_num)
  have both : ∀ᶠ N : ℕ in atTop,
      3 * (N:ℝ) / 5 ≤ shortSum N ∧ shortSum N ≤ 2 * (N:ℝ) / 3 := by
    filter_upwards [h.eventually (Ioo_mem_nhds hlo hhi),eventually_ge_atTop (1:ℕ)] with N hm hn
    have hp : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
    obtain ⟨hl,hu⟩ := hm
    have hl' := (lt_div_iff₀ hp).mp hl
    have hu' := (div_lt_iff₀ hp).mp hu
    constructor <;> linarith
  obtain ⟨m, hm⟩ := eventually_atTop.mp (both.mono fun _ hN => hN.1)
  refine ⟨both.mono (fun _ hN => hN.1),both.mono (fun _ hN => hN.2),max m 1,le_max_right _ _,?_⟩
  intro N hN
  have hh := hm N ((le_max_left m 1).trans hN)
  unfold shortSum at hh
  rw [half_interval] at hh
  linarith only [hh]

theorem minor_large_difference {minor major large weighted : ℕ → ℝ}
    (hshort : Tendsto (fun N : ℕ => shortSum N/N) atTop (𝓝 ErdosSeriesLimit.twinPrimeConstant))
    (hmajor : Tendsto (fun N : ℕ => major N/N) atTop (𝓝 ErdosSeriesLimit.twinPrimeConstant))
    (harcs : ∀ N, minor N + major N = weighted N)
    (hdivisors : ∀ N, large N + shortSum N = weighted N) :
    Tendsto (fun N : ℕ => (minor N-large N) / N) atTop (𝓝 0) := by
  simpa only [sub_self] using (hshort.sub hmajor).congr (fun N => by
    rw [← sub_div]
    congr 1
    linarith only [harcs N,hdivisors N])

end Erdos287ShortDivisors

end

noncomputable section
namespace Erdos287ShortArithmetic
open Finset Nat ArithmeticFunction Erdos287SquareDivisors
open scoped BigOperators ArithmeticFunction.zeta

noncomputable def localWeight (p : ℕ) : ℝ :=
  if p=2 then 0 else (1-1/((p*(p-1):ℕ):ℝ))⁻¹

noncomputable def weightedMu (w : ℕ → ℝ) : ArithmeticFunction ℝ :=
  (𝒜 : ArithmeticFunction ℝ).pmul (prodPrimeFactors w)
noncomputable def correction (w : ℕ → ℝ) : ArithmeticFunction ℝ :=
  prodPrimeFactors (fun p => 1-w p)

private lemma weighted_mult (w : ℕ → ℝ) : (weightedMu w).IsMultiplicative :=
  isMultiplicative_moebius.intCast.pmul (IsMultiplicative.prodPrimeFactors w)

private lemma weighted_prime (w : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    weightedMu w p = -w p := by
  simp [weightedMu,pmul_apply,intCoe_apply,moebius_apply_prime hp,
    prodPrimeFactors_apply hp.ne_zero,hp.primeFactors]

/-- Multiplying the squarefree-supported coefficients by the zeta function
gives the multiplicative correction, at every integer including prime powers. -/
theorem correction_eq_zeta (w : ℕ → ℝ) :
    correction w = weightedMu w * (𝒪 : ArithmeticFunction ℝ) := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (IsMultiplicative.prodPrimeFactors _) _
    ((weighted_mult w).mul isMultiplicative_zeta.natCast)).2
  intro p j hp
  cases j with
  | zero => simp [weightedMu,pmul_apply]
  | succ k =>
    rw [coe_mul_zeta_apply,Nat.sum_divisors_prime_pow hp]
    have hcor : correction w (p^(k+1)) = 1-w p := by
      simp [correction,prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero), 𝖏 (Ļ _) hp]
    have hz (i : ℕ) : weightedMu w (p^(i+2)) = 0 := by
      simp [weightedMu,pmul_apply,intCoe_apply,moebius_apply_prime_pow hp (by omega : i+2≠0),
        show i+2 ≠ 1 by omega]
    have hw1 := (weighted_mult w).map_one
    change correction w (p^(k+1)) = _
    rw [hcor,𝓴,𝓴]
    have hh (i : ℕ) : weightedMu w (p^((i+1)+1)) = 0 := hz i
    simp [hh,hw1,weighted_prime w hp,sub_eq_add_neg]
    ring

/-- Dirichlet convolution by the unweighted Möbius function recovers
the original squarefree-supported coefficients. -/
theorem mobius_correction (w : ℕ → ℝ) :
    (𝒜 : ArithmeticFunction ℝ) * correction w = weightedMu w := by
  rw [correction_eq_zeta,mul_comm (weightedMu w),← mul_assoc,coe_moebius_mul_coe_zeta,one_mul]

/-- The factor 1/n distributes across Dirichlet convolution. -/
theorem harmonic_convolution (w : ℕ → ℝ) (n : ℕ) :
    weightedMu w n / n =
    ∑ t ∈ n.divisorsAntidiagonal,
      ((𝒜 t.1 : ℝ)/t.1) * (correction w t.2/t.2) := by
  rw [← mobius_correction w,mul_apply,div_eq_mul_inv,𝓅]
  apply 𝒣 rfl
  intro t ht
  have he := (𝒴.mp ht).1
  have hh : (t.1:ℝ)*(t.2:ℝ) = n := by exact_mod_cast he
  rw [← hh]
  simp only [intCoe_apply,div_eq_mul_inv,mul_inv_rev]
  ring

/-- For odd squarefree d, the universal density at d=1 times the local
factors gives the main coefficient divided by d. -/
theorem density_prime_factors {d : ℕ} (hodd : Odd d) (hs : Squarefree d) :
    (d:ℝ)*(∑' r:ℕ,densityTerm d r) =
      (∑' r:ℕ,densityTerm 1 r)*∏ p ∈ d.primeFactors,localWeight p := by
  let P := ∏ p ∈ d.primeFactors,(1-(p:ℝ)⁻¹)
  have he : (d.totient:ℝ) = (d:ℝ)*P := by
    have H := congrArg (fun q : ℚ => (q:ℝ)) (Nat.totient_eq_mul_prod_factors d)
    push_cast at H
    exact H
  have hφ : 0<(d.totient:ℝ) := by exact_mod_cast 𝓔.mpr (𝒲 hs.ne_zero)
  have hP : P≠0 := by intro hz; rw [he,hz,mul_zero] at hφ; exact lt_irrefl _ hφ
  have ht := density_relative hs
  let ratio (p:ℕ) : ℝ := if p=2 then 1 else (1-1/(p:ℝ))/(1-1/((p*(p-1):ℕ):ℝ))
  change (d.totient:ℝ)*(∑' r:ℕ,densityTerm d r) =
    (∑' r:ℕ,densityTerm 1 r)*∏ p ∈ d.primeFactors.subtype 𝓙,ratio p.val at ht
  rw [Finset.prod_subtype_of_mem ratio (fun p hp => 𝔑 hp)] at ht
  have hh (p:ℕ) (hp:p∈d.primeFactors) : ratio p = (1-(p:ℝ)⁻¹)*localWeight p := by
    have hne : p≠2 := by
      intro hx
      subst p
      exact (𝕦.mpr hodd) (even_iff_two_dvd.mpr (𝔣.mp hp).2.1)
    simp [ratio,localWeight,hne,div_eq_mul_inv]
  rw [𝕌 rfl hh,Finset.prod_mul_distrib,he] at ht
  change ((d:ℝ)*P)*(∑' r:ℕ,densityTerm d r) =
    (∑' r:ℕ,densityTerm 1 r)*(P*∏ p ∈ d.primeFactors,localWeight p) at ht
  apply mul_left_cancel₀ hP
  linear_combination ht

/-- All coefficients of the divisor main term, also for even d and for d
with a squared prime divisor. -/
theorem squarefree_coefficient (d : ℕ) :
    (𝒜 d:ℝ)*(if Odd d then ∑' r:ℕ,densityTerm d r else 0) =
      (∑' r:ℕ,densityTerm 1 r)*(weightedMu localWeight d/d) := by
  by_cases hd : d=0
  · subst d; simp
  have hdR : (d:ℝ)≠0 := by exact_mod_cast hd
  rw [weightedMu,pmul_apply,intCoe_apply,prodPrimeFactors_apply hd]
  by_cases ho : Odd d
  · rw [if_pos ho]
    by_cases hs : Squarefree d
    · have h := density_prime_factors ho hs
      have hx : (∑' r:ℕ,densityTerm d r) =
          (∑' r:ℕ,densityTerm 1 r)*(∏ p ∈ d.primeFactors,localWeight p)/d := by
        apply (eq_div_iff hdR).2
        simpa only [mul_comm (∑' r:ℕ,densityTerm d r)] using h
      rw [hx]
      ring
    · simp [moebius_eq_zero_of_not_squarefree hs]
  · have h2 : 2∈d.primeFactors := 𝔣.mpr
      ⟨𝓹,(𝕥.mp ho).two_dvd,hd⟩
    have hz : ∏ p ∈ d.primeFactors,localWeight p = 0 :=
      Finset.prod_eq_zero h2 (by simp [localWeight])
    simp [ho,hz]


end Erdos287ShortArithmetic
namespace Erdos287ShortArithmetic
open Finset Nat
open scoped BigOperators Topology

noncomputable def g (n : ℕ) : ℝ := correction localWeight n / n

private lemma local_bound {p : ℕ} (hp : p.Prime) :
    |1-localWeight p| ≤ (if p=2 then (2:ℝ) else 1)/p := by
  by_cases h : p=2
  · subst p; norm_num [localWeight]
  have h3 : 3≤p := by have := hp.two_le; omega
  have hp3 : (3:ℝ)≤p := by exact_mod_cast h3
  have hx : (0:ℝ)<p := by linarith
  let D := ((p*(p-1):ℕ):ℝ)
  have he : D = (p:ℝ)*(p-1) := by
    dsimp [D]; rw [𝔈,𝕸 hp.one_lt.le]; norm_num
  have hD : (p:ℝ)≤D-1 := by rw [he]; nlinarith [sq_nonneg ((p:ℝ)-3)]
  have hDp : 0<D-1 := hx.trans_le hD
  have hD0 : D≠0 := by linarith
  have hDi : 1-1/D ≠ 0 := by
    apply ne_of_gt
    exact sub_pos.mpr ((div_lt_one (by linarith : 0<D)).2 (by linarith))
  rw [localWeight,if_neg h,if_neg h]
  change |1-(1-1/D)⁻¹| ≤ 1/(p:ℝ)
  have heq : 1-(1-1/D)⁻¹ = -(1/(D-1)) := by field_simp [hD0,hDi,hDp.ne']; ring
  rw [heq,abs_neg,abs_of_nonneg (by positivity)]
  gcongr

private lemma local_le_one {p : ℕ} (hp : p.Prime) : |1-localWeight p| ≤ 1 := by
  refine (local_bound hp).trans ?_
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  apply (div_le_iff₀ (by linarith : (0:ℝ)<p)).2
  split <;> linarith

/-- Keeping the primes of any squarefree divisor controls the correction
even when the argument itself has large prime-power factors. -/
theorem correction_bound {n a : ℕ} (hn : n≠0) (ha : Squarefree a) (hdiv : a ∣ n) :
    |correction localWeight n| ≤ 2/(a:ℝ) := by
  classical
  rw [correction,İ hn,Finset.abs_prod]
  have hsub := Nat.primeFactors_mono hdiv hn
  calc
    _ ≤ ∏ p ∈ a.primeFactors, |1-localWeight p| := 𝔘 hsub (fun _ _ => abs_nonneg _)
        (fun p hp _ => local_le_one (𝔑 hp))
    _ ≤ ∏ p ∈ a.primeFactors, (if p=2 then (2:ℝ) else 1)/p :=
      Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp => local_bound (𝔑 hp))
    _ = (if 2∈a.primeFactors then (2:ℝ) else 1)/a := by
      rw [𝖐,Finset.prod_ite_eq']
      rw [← 𝖔,𝓼 ha]
    _ ≤ _ := by
      split
      · exact le_rfl
      · gcongr
        norm_num

/-- A square times a squarefree integer gives an elementary summable
majorant for the correction. A positive power is available in this estimate. -/
theorem correction_quarter_summable : Summable (fun n:ℕ => |g n| *(n:ℝ)^(1/4:ℝ)) := by
  classical
  choose a b fact hsq using Nat.sq_mul_squarefree
  let i (n : ℕ) := (b n,a n)
  have hi : 𝕡 i := by
    intro m n he
    have hb := congrArg Prod.fst he
    have ha := congrArg Prod.snd he
    change b m=b n at hb
    change a m=a n at ha
    rw [← fact m,hb,ha,fact n]
  let f (z:ℕ×ℕ) : ℝ := (1/(z.1:ℝ)^(3/2:ℝ))*(1/(z.2:ℝ)^(7/4:ℝ))
  have h₁ := 𝔌.mpr (by norm_num : (1:ℝ)<3/2)
  have h₂ := 𝔌.mpr (by norm_num : (1:ℝ)<7/4)
  have hf : Summable f := h₁.mul_of_nonneg h₂ (fun _ => by positivity) (fun _ => by positivity)
  have hfi := (hf.comp_injective hi).mul_left 2
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ hfi
  intro n
  by_cases hn : n=0
  · subst n
    simp only [g,𝔶,div_zero,abs_zero,zero_mul,𝖖]
    dsimp [f,i]
    positivity
  have ha0 : a n≠0 := (hsq n).ne_zero
  have hb0 : b n≠0 := by intro hb; have h := fact n; rw [hb] at h; simp at h; exact hn h.symm
  have hnp : (0:ℝ)<n := by exact_mod_cast 𝒲 hn
  have hap : (0:ℝ)<a n := by exact_mod_cast 𝒲 ha0
  have hbp : (0:ℝ)<b n := by exact_mod_cast 𝒲 hb0
  have hdiv : a n ∣ n := ⟨b n^2,by rw [mul_comm (a n)]; exact (fact n).symm⟩
  have hbnd := correction_bound hn (hsq n) hdiv
  have hnPow : (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(3/4:ℝ) = n := by
    rw [← 𝒳 hnp]; norm_num
  have hPow : (n:ℝ)^(3/4:ℝ) = (b n:ℝ)^(3/2:ℝ)*(a n:ℝ)^(3/4:ℝ) := by
    have F : (n:ℝ) = (b n:ℝ)^2*(a n:ℝ) := by exact_mod_cast (fact n).symm
    rw [F,𝓬 (by positivity) hap.le,← ć hbp.le]
    norm_num
  have haPow : (a n:ℝ)^(7/4:ℝ) = (a n:ℝ)*(a n:ℝ)^(3/4:ℝ) := by
    rw [show (7/4:ℝ) = 1+3/4 by norm_num,𝒳 hap,𝓑]
  rw [g,abs_div,abs_of_nonneg hnp.le]
  change _ ≤ 2*((1/(b n:ℝ)^(3/2:ℝ))*(1/(a n:ℝ)^(7/4:ℝ)))
  calc
    _ = |correction localWeight n| / (n:ℝ)^(3/4:ℝ) := by
      apply (eq_div_iff (𝒺 hnp _).ne').2
      rw [mul_assoc,hnPow,div_mul_cancel₀ _ hnp.ne']
    _ ≤ (2/(a n:ℝ))/(n:ℝ)^(3/4:ℝ) := by gcongr
    _ = _ := by
      rw [hPow,haPow]
      ring


end Erdos287ShortArithmetic
namespace Erdos287ShortArithmetic
open Finset Nat ArithmeticFunction Erdos287SquareDivisors
open scoped BigOperators Topology

theorem g_abs_summable : Summable (fun n:ℕ => |g n|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ correction_quarter_summable
  intro n
  by_cases hn : n=0
  · subst n; simp [g]
  have h1 : (1:ℝ)≤n := by exact_mod_cast 𝒲 hn
  exact le_mul_of_one_le_right (abs_nonneg _) (𝓏 h1 (by norm_num))

private lemma g_mult {m n : ℕ} (hmn : m.Coprime n) : g (m*n) = g m*g n := by
  simp only [g,correction,(IsMultiplicative.prodPrimeFactors _).map_mul_of_coprime hmn, 𝔈,mul_div_mul_comm]

private lemma g_one : g 1 = 1 := by norm_num [g,correction,prodPrimeFactors_apply]

private lemma g_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    g (p^(e+1)) = ((1-localWeight p)*(p:ℝ)⁻¹)*((p:ℝ)⁻¹)^e := by
  unfold g correction
  rw [prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero), 𝖏 (Ļ _) hp,𝖗,𝕹]
  rw [pow_succ,div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

private lemma g_local {p : ℕ} (hp : p.Prime) :
    (∑' e:ℕ,g (p^e)) = 1+(1-localWeight p)/((p:ℝ)-1) := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ)<p := by linarith
  have hinv : (p:ℝ)⁻¹<1 := (inv_lt_one₀ hp0).2 hp1
  have geom := summable_geometric_of_lt_one (inv_nonneg.mpr hp0.le) hinv
  have htail : Summable (fun e:ℕ => g (p^(e+1))) := by simpa only [g_power hp] using geom.mul_left ((1-localWeight p)*(p:ℝ)⁻¹)
  have hall : Summable (fun e:ℕ => g (p^e)) := (summable_nat_add_iff 1).1 htail
  rw [hall.tsum_eq_zero_add,pow_zero,g_one]
  simp_rw [g_power hp]
  rw [tsum_mul_left,tsum_geometric_of_lt_one (inv_nonneg.mpr hp0.le) hinv]
  have h1 : 1-(p:ℝ)⁻¹ ≠ 0 := by linarith
  field_simp [hp0.ne',h1,show (p:ℝ)-1≠0 by linarith]

/-- The absolutely convergent correction series supplies the precise limiting
coefficient, including its factor of two. -/
theorem density_times_correction :
    (∑' r:ℕ,densityTerm 1 r)*(∑' n:ℕ,g n) = 2*ErdosSeriesLimit.twinPrimeConstant := by
  have normg : Summable (fun n:ℕ => ‖g n‖) := by simpa only [𝒧] using g_abs_summable
  have eg := EulerProduct.eulerProduct_hasProd (f:=g) g_one (fun hc => g_mult hc) normg
    (by simp [g] : g 0=0)
  have eg' := eg.congr_fun (fun p => (g_local p.2).symm)
  have ed := density_euler_product (show Squarefree (1:ℕ) from squarefree_one)
  simp only [𝖈,𝔔,one_mul] at ed
  have combo := ed.mul eg'
  have et : HasProd (fun p:𝔓 => ErdosSeriesLimit.localFactor p)
      ((∑' r:ℕ,densityTerm 1 r)*(∑' n:ℕ,g n)) := by
    apply combo.congr_fun
    intro p
    have hnd : ¬p.val ∣ 1 := fun hd => p.2.ne_one (𝖄.mp hd)
    by_cases h : p.val=2
    · simp [ErdosSeriesLimit.localFactor,h,localWeight]
      norm_num
    · simp only [ErdosSeriesLimit.localFactor,h,if_false,hnd,localWeight]
      have hp : (3:ℝ)≤p.val := by
        have hpp := p.2.two_le
        exact_mod_cast (show 3≤p.val by omega)
      have hd : ((p.val*(p.val-1):ℕ):ℝ) = (p.val:ℝ)*(p.val-1) := by
        rw [𝔈,𝕸 p.2.one_lt.le]; norm_num
      rw [hd]
      let x : ℝ := p.val
      let B := 1-1/(x*(x-1))
      have hx : 0<x := by change 0<(p.val:ℝ); linarith
      have hx1 : 0<x-1 := by change 0<(p.val:ℝ)-1; linarith
      have hB : 0<B := by
        apply sub_pos.mpr
        exact (div_lt_one (mul_pos hx hx1)).2 (by change 1<(p.val:ℝ)*(p.val-1); nlinarith [sq_nonneg ((p.val:ℝ)-3)])
      change 1-1/(x-1)^2 = B*(1+(1-B⁻¹)/(x-1))
      rw [mul_add,mul_one,← mul_div_assoc,mul_sub,mul_one,mul_inv_cancel₀ hB.ne']
      dsimp only [B]
      field_simp [hx.ne',hx1.ne']
      ring
  exact et.unique ErdosSeriesLimit.local_product |>.trans ErdosSeriesLimit.signed_sum_eq

end Erdos287ShortArithmetic
namespace Erdos287ShortArithmetic
open Filter Finset Nat ArithmeticFunction Erdos287SquareDivisors
open scoped BigOperators Topology

/- The finite hyperbola reindexing is the proof in the merged companion R1.H1, over the reals. -/
private theorem sum_hyperbola (X : ℕ) (F : ℕ→ℕ→ℝ) :
    (∑ n∈𝒠 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
      ∑ d∈𝒠 1 X,∑ m∈𝒠 1 (X/d),F d m := by
  rw [𝕉,𝕉]
  apply 𝕛 (fun x _ => (⟨x.2.1,x.2.2⟩ : (d:ℕ)×ℕ))
  · rintro ⟨n,d,m⟩ hx
    obtain ⟨hn,hdm⟩:=𝒽.mp hx
    obtain ⟨hn1,hnX⟩:=𝒡.mp hn
    obtain ⟨hdm,hn0⟩:=𝒴.mp hdm
    dsimp only at hn1 hnX hdm hn0
    have hd : 0 < d := by
      by_contra hh
      have he : d=0 := by omega
      simp only [he,zero_mul] at hdm
      omega
    have hm : 0 < m := by
      by_contra hh
      have he : m=0 := by omega
      simp only [he,mul_zero] at hdm
      omega
    exact 𝒽.mpr ⟨𝒡.mpr ⟨hd,by nlinarith⟩,
      𝒡.mpr ⟨hm,(𝒾 hd).mpr (by nlinarith)⟩⟩
  · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
    have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
    have hd:d=d':=congrArg Prod.fst hv
    have hm:m=m':=congrArg Prod.snd hv
    have hn: d*m = n := (𝒴.mp (𝒽.mp hx).2).1
    have hn': d'*m' = n' := (𝒴.mp (𝒽.mp hy).2).1
    subst d'; subst m'
    have hnn:n=n':=hn.symm.trans hn'
    cases hnn; rfl
  · rintro ⟨d,m⟩ hy
    obtain ⟨hd,hm⟩:=𝒽.mp hy
    obtain ⟨hd1,hdX⟩:=𝒡.mp hd
    obtain ⟨hm1,hmX⟩:=𝒡.mp hm
    refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
    exact 𝒽.mpr ⟨𝒡.mpr ⟨by nlinarith,
      by have h: m*d ≤ X:=(𝒾 hd1).mp hmX; nlinarith⟩,
      𝒴.mpr ⟨rfl,by positivity⟩⟩
  · intro x _; rfl
noncomputable def v (n:ℕ) : ℝ := (𝒜 n:ℝ)/n
noncomputable def v₀ (X:ℕ) : ℝ := ∑ a ∈ Icc 1 X, v a
noncomputable def v₁ (X:ℕ) : ℝ := ∑ a ∈ Icc 1 X, -v a * 𝒝 a

noncomputable def arithmeticMain (D:ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, (-(𝒜 d:ℝ)*𝒝 d)*
    (if Odd d then ∑' r:ℕ,densityTerm d r else 0)

private lemma reverse_harmonic (n : ℕ) :
    weightedMu localWeight n / n =
    ∑ t ∈ n.divisorsAntidiagonal, g t.1 * v t.2 := by
  rw [← mobius_correction localWeight,mul_comm (𝒜 : ArithmeticFunction ℝ),
    mul_apply,div_eq_mul_inv,𝓅]
  apply 𝒣 rfl
  intro t ht
  have he := (𝒴.mp ht).1
  have hh : (t.1:ℝ)*(t.2:ℝ) = n := by exact_mod_cast he
  rw [← hh]
  simp only [g,v,intCoe_apply,div_eq_mul_inv,mul_inv_rev]
  ring

private lemma main_at_d (d:ℕ) :
    (-(𝒜 d:ℝ)*𝒝 d)*
    (if Odd d then ∑' r:ℕ,densityTerm d r else 0) =
      (∑' r:ℕ,densityTerm 1 r)*
      ∑ t∈d.divisorsAntidiagonal, g t.1*((-v t.2*𝒝 t.2)-𝒝 t.1*v t.2) := by
  have hc := squarefree_coefficient d
  rw [reverse_harmonic] at hc
  calc
    _ = -(𝒝 d)*((𝒜 d:ℝ)*
        (if Odd d then ∑' r:ℕ,densityTerm d r else 0)) := by ring
    _ = (∑' r:ℕ,densityTerm 1 r)*(-(𝒝 d)*(∑ t∈d.divisorsAntidiagonal,g t.1*v t.2)) := by
      rw [hc]; ring
    _ = _ := by
      rw [𝒯]
      congr 1
      apply 𝒣 rfl
      intro t ht
      obtain ⟨he,h0⟩ := 𝒴.mp ht
      have hm : t.1*t.2≠0 := he.trans_ne h0
      have ha : (t.1:ℝ)≠0 := by exact_mod_cast (mul_ne_zero_iff.mp hm).1
      have hb : (t.2:ℝ)≠0 := by exact_mod_cast (mul_ne_zero_iff.mp hm).2
      have hd : (d:ℝ) = (t.1:ℝ)*(t.2:ℝ) := by exact_mod_cast he.symm
      rw [hd,Real.log_mul ha hb]
      ring

/-- Finite partial sums, including all endpoint terms when b divides D. -/
theorem finite_main (D:ℕ) :
    arithmeticMain D = (∑' r:ℕ,densityTerm 1 r)*
      ∑ b ∈ Icc 1 D, g b*(v₁ (D/b)-𝒝 b*v₀ (D/b)) := by
  unfold arithmeticMain
  simp_rw [main_at_d]
  rw [← 𝒯,sum_hyperbola D (fun b a => g b*((-v a*𝒝 a)-𝒝 b*v a))]
  congr 1
  apply 𝒣 rfl
  intro b hb
  rw [← 𝒯,𝓀,← 𝒯]
  rfl

private lemma main_tsum (D:ℕ) :
    (∑ b ∈ Icc 1 D, g b*(v₁ (D/b)-𝒝 b*v₀ (D/b))) =
    ∑' i : ℕ, g (i+1)*(v₁ (D/(i+1))-𝒝 (i+1:ℕ)*v₀ (D/(i+1))) := by
  rw [tsum_eq_sum (s:=𝒦 D)]
  · apply 𝕛 (fun b _ => b-1)
    · intro b hb; have := 𝒡.mp hb; exact 𝒰.mpr (by omega)
    · intro b hb c hc he
      have := 𝒡.mp hb; have := 𝒡.mp hc; omega
    · intro i hi
      have h := 𝒰.mp hi
      exact ⟨i+1,𝒡.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro b hb
      have hh := (𝒡.mp hb).1
      rw [show b-1+1=b by omega]
  · intro i hi
    have h := Nat.le_of_not_gt (fun hm => hi (𝒰.mpr hm))
    rw [ľ (by omega : D < i+1)]
    simp [v₀,v₁]

private lemma g_log_summable : Summable (fun b:ℕ => |g (b+1)| * (1+|𝒝 (b+1:ℕ)|)) := by
  have hc := ((summable_nat_add_iff 1).2 correction_quarter_summable).mul_left 5
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hc
  intro b
  let x := ((b+1:ℕ):ℝ)
  have hx : 1≤x := by dsimp [x]; exact_mod_cast (show 1≤b+1 by omega)
  have hxp : 0<x := by linarith
  have hy : 1≤x^(1/4:ℝ) := 𝓏 hx (by norm_num)
  have hl := 𝕇 (𝒺 hxp (1/4:ℝ))
  rw [Real.log_rpow hxp] at hl
  change |g (b+1)| * (1+|𝒝 x|) ≤ 5*(|g (b+1)| * x^(1/4:ℝ))
  rw [abs_of_nonneg (𝓂 hx)]
  calc
    _ ≤ |g (b+1)| * (5*x^(1/4:ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = _ := by ring

private lemma bound_partial (u:ℕ→ℝ) (c:ℝ) (H:Tendsto u atTop (𝓝 c)) :
    ∃ C : ℝ, ∀ n, |u n|≤C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (H.abs.eventually (eventually_lt_nhds (show |c| < |c|+1 by linarith)))
  let B := ∑ i ∈ 𝒦 N,|u i|
  have hB : 0≤B := 𝒻 fun _ _ => abs_nonneg _
  refine ⟨B+|c|+1,fun n => ?_⟩
  by_cases hn : N≤n
  · have := hN n hn; linarith
  · have hs : |u n|≤B := 𝔚 (fun i _ => abs_nonneg (u i)) (𝒰.mpr (by omega))
    linarith [abs_nonneg c]

set_option maxHeartbeats 2000000 in
/-- Only the two classical unweighted Möbius partial-sum limits enter the
asymptotic for the entire arithmetic main term. -/
theorem arithmetic_main_limit
    (h₀:Tendsto v₀ atTop (𝓝 0)) (h₁:Tendsto v₁ atTop (𝓝 1)) :
    Tendsto arithmeticMain atTop (𝓝 (2*ErdosSeriesLimit.twinPrimeConstant)) := by
  obtain ⟨A,hA⟩ := bound_partial v₀ 0 h₀
  obtain ⟨B,hB⟩ := bound_partial v₁ 1 h₁
  have ht := Erdos287ShortDivisors.logarithmic_convolution_limit g v₀ v₁ (max A B) h₀ h₁
    (fun n => (hA n).trans (le_max_left ..)) (fun n => (hB n).trans (le_max_right ..)) g_log_summable
  have hs : Summable g := g_abs_summable.of_norm
  have hz : (∑' i:ℕ,g (i+1)) = ∑' i:ℕ,g i := by
    conv_rhs => rw [hs.tsum_eq_zero_add]
    simp [g]
  rw [hz] at ht
  have H := ht.const_mul (∑' r:ℕ,densityTerm 1 r)
  rw [density_times_correction] at H
  exact H.congr (fun D => (by rw [finite_main,main_tsum]))

end Erdos287ShortArithmetic
namespace Erdos287ShortArithmetic
open Filter Finset Erdos287SquareDivisors Erdos287ShortDivisors
open scoped BigOperators Topology

/- Exact finite reindexings from commit 8504bcf296672077a636827da9f15115526f36f3. -/
lemma sum_divisors_reindexed (m D : ℕ) (hm : m ≠ 0) (f : ℕ → ℝ) :
    (∑ d ∈ m.divisors.filter (fun d => d ≤ D), f d) =
      ∑ d ∈ 𝒠 1 D, if d ∣ m then f d else 0 := by
  rw [← 𝒼]
  congr 1
  ext d
  simp only [𝒤, 𝒶, 𝒡]
  constructor
  · rintro ⟨⟨hd, _⟩, hD⟩
    exact ⟨⟨𝔀 hd (𝒲 hm), hD⟩, hd⟩
  · rintro ⟨⟨_, hD⟩, hd⟩
    exact ⟨⟨hd, hm⟩, hD⟩

private lemma swap_short_sum (N : ℕ) :
    (∑ q ∈ ((𝒠 1 N).filter 𝓙).filter
      (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)), 𝒝 q * ∑ d ∈ (2 * q - 1).divisors.filter
        (fun d : ℕ => (d : ℝ) ≤ 𝒝 N ^ 2),
        (-(𝒜 d : ℝ)) * 𝒝 d) =
    ∑ d ∈ 𝒠 1 (⌊𝒝 (N : ℝ) ^ 2⌋₊),
      (-(𝒜 d : ℝ) * 𝒝 d) *
        ∑ q ∈ ((𝒠 1 N).filter 𝓙).filter
          (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
          if d ∣ 2 * q - 1 then 𝒝 q else 0 := by
  set D := ⌊𝒝 (N : ℝ) ^ 2⌋₊
  set S := ((𝒠 1 N).filter 𝓙).filter
    (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1))
  set w : ℕ → ℝ := fun d => -(𝒜 d : ℝ) * 𝒝 d
  calc
    _ = ∑ q ∈ S, ∑ d ∈ 𝒠 1 D,
          w d * (if d ∣ 2 * q - 1 then 𝒝 q else 0) := by
      apply 𝒣 rfl
      intro q hq
      have hprime := (𝒤.mp (𝒤.mp hq).1).2
      have hq2 := hprime.two_le
      have hm : 2 * q - 1 ≠ 0 := by omega
      have hd0 {d : ℕ} (hd : d ∈ (2 * q - 1).divisors) : d ≠ 0 := Ă (𝔀 (𝒶.mp hd).1 (𝒲 hm))
      have hcut : (2 * q - 1).divisors.filter (fun d : ℕ => (d : ℝ) ≤ 𝒝 N ^ 2) =
          (2 * q - 1).divisors.filter (fun d => d ≤ D) := by
        ext d
        simp only [𝒤]
        constructor
        · rintro ⟨hd, hlog⟩
          exact ⟨hd, (Ĩ (hd0 hd)).2 hlog⟩
        · rintro ⟨hd, hlog⟩
          exact ⟨hd, (Ĩ (hd0 hd)).1 hlog⟩
      rw [hcut, sum_divisors_reindexed _ _ hm w, 𝒯]
      apply 𝒣 rfl
      intro d _
      split <;> simp_all [mul_comm]
    _ = _ := by
      rw [𝓣]
      simp_rw [𝒯]
      rfl

private def D (N:ℕ) : ℕ := ⌊𝒝 (N:ℝ)^2⌋₊

private noncomputable def distMass (N d:ℕ) : ℝ :=
  ∑ q ∈ ((Icc 1 N).filter 𝓙).filter (fun q => N≤2*q-1 ∧ Squarefree (2*q-1)),
    if d ∣ 2*q-1 then 𝒝 q else 0

private noncomputable def density (d:ℕ) : ℝ :=
  if Odd d then ∑' r:ℕ,densityTerm d r else 0

def Distribution : Prop :=
  ∀ᶠ N:ℕ in atTop, ∀ d ∈ Icc 1 (D N),
    |distMass N d - (N:ℝ)/2*density d| ≤ (N:ℝ)/(10000*((D N:ℝ)+1)^2)

private lemma cutoff_tends : Tendsto D atTop atTop := by
  apply tendsto_nat_floor_atTop.comp
  exact (tendsto_pow_atTop (by decide : 2≠0)).comp
    (𝓐.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

private lemma finite_error {N:ℕ} (hN:0<N) (hD:1≤D N)
    (H:∀ d ∈ Icc 1 (D N),
    |distMass N d - (N:ℝ)/2*density d| ≤ (N:ℝ)/(10000*((D N:ℝ)+1)^2)) :
    |shortSum N / N - arithmeticMain (D N) / 2| ≤ 𝒝 (D N) / D N := by
  let w (d:ℕ) := -(𝒜 d:ℝ)*𝒝 d
  let E := (N:ℝ)/(10000*((D N:ℝ)+1)^2)
  have he : 0≤E := by dsimp [E]; positivity
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hdpos : (0:ℝ)<D N := by exact_mod_cast hD
  have hlog : 0≤𝒝 (D N) := 𝓂 (by exact_mod_cast hD)
  have hw (d:ℕ) (hd:d∈Icc 1 (D N)) : |w d| ≤ 𝒝 (D N) := by
    have HD := 𝒡.mp hd
    have hdpos' : (0:ℝ)<d := by exact_mod_cast HD.1
    have hmu : |(𝒜 d:ℝ)| ≤ 1 := by exact_mod_cast (𝒹 (n:=d))
    dsimp [w]
    rw [abs_mul,abs_neg,abs_of_nonneg (𝓂 (by exact_mod_cast HD.1))]
    calc
      _ ≤ 1*𝒝 (D N) := mul_le_mul hmu (𝓋 hdpos' (by exact_mod_cast HD.2))
        (𝓂 (by exact_mod_cast HD.1)) zero_le_one
      _ = _ := one_mul _
  have hx : shortSum N - (N:ℝ)/2*arithmeticMain (D N) =
      ∑ d ∈ Icc 1 (D N), w d*(distMass N d-(N:ℝ)/2*density d) := by
    rw [shortSum,swap_short_sum,arithmeticMain,𝒯]
    simp_rw [mul_sub]
    rw [𝓀]
    apply congrArg₂ (·-·) rfl
    apply 𝒣 rfl
    intro d hd
    dsimp [w,density]
    ring
  have hb : |shortSum N - (N:ℝ)/2*arithmeticMain (D N)| ≤ (D N:ℝ)*𝒝 (D N)*E := by
    rw [hx]
    calc
      _ ≤ _ := 𝓗 _ _
      _ ≤ ∑ _d ∈ Icc 1 (D N), 𝒝 (D N)*E := by
        apply 𝒥
        intro d hd
        rw [abs_mul]
        exact mul_le_mul (hw d hd) (H d hd) (abs_nonneg _) hlog
      _ = _ := by simp [𝕅,mul_assoc]
  have hid : shortSum N / N - arithmeticMain (D N)/2 =
      (shortSum N-(N:ℝ)/2*arithmeticMain (D N))/N := by field_simp [hn.ne']
  rw [hid,abs_div,abs_of_nonneg hn.le]
  apply (le_div_iff₀ hdpos).2
  calc
    _ ≤ (((D N:ℝ)*𝒝 (D N)*E)/(N:ℝ))*(D N:ℝ) := by gcongr
    _ = 𝒝 (D N) * ((D N:ℝ)^2/(10000*((D N:ℝ)+1)^2)) := by
      dsimp [E]
      field_simp [hn.ne']
    _ ≤ 𝒝 (D N)*1 := by
      apply mul_le_mul_of_nonneg_left _ hlog
      apply (div_le_one (by positivity)).2
      nlinarith [sq_nonneg ((D N:ℝ)+1)]
    _ = _ := mul_one _

/-- The arithmetic and distribution steps together reduce the registered
short-divisor limit to the two classical unweighted Möbius sums. -/
theorem short_limit (hDist : Distribution)
    (h₀:Tendsto v₀ atTop (𝓝 0)) (h₁:Tendsto v₁ atTop (𝓝 1)) :
    Tendsto (fun N:ℕ => shortSum N/N) atTop (𝓝 ErdosSeriesLimit.twinPrimeConstant) := by
  have hdR := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp cutoff_tends
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hdR
  have he : ∀ᶠ N:ℕ in atTop,
      |shortSum N/N-arithmeticMain (D N)/2| ≤ 𝒝 (D N)/D N := by
    filter_upwards [hDist,cutoff_tends.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
      with N h hD hN
    exact finite_error hN hD h
  have hzero : Tendsto (fun N:ℕ => shortSum N/N-arithmeticMain (D N)/2) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) he hl
  have hmain := ((arithmetic_main_limit h₀ h₁).comp cutoff_tends).div_const 2
  have hh := hzero.add hmain
  convert hh using 1
  · ext n; simp
  · ring_nf

end Erdos287ShortArithmetic
namespace Erdos287Mobius
open Filter Finset Asymptotics Erdos287MajorArcs
open scoped BigOperators Topology

theorem psi_error (hBV : EndpointBV) :
    (fun x:ℝ => Chebyshev.psi x - x) =o[atTop] (fun x:ℝ => x) := by
  obtain ⟨B,hB,M,hM,x₀,hx₀,H⟩ := hBV 1 (by norm_num)
  have he : ∀ᶠ x:ℝ in atTop, |Chebyshev.psi x-x|/x ≤ M/𝒝 x := by
    filter_upwards [eventually_ge_atTop x₀,𝓐.eventually_ge_atTop 1,
      (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0:ℝ)<1/2)).bound (by norm_num : (0:ℝ)<1)] with x hx hL hsize
    have hxp : 0<x := by linarith
    have hLp : 0<𝒝 x := by linarith
    have hs : 𝒝 x^B ≤ x^(1/2:ℝ) := by
      simpa only [𝒧,abs_of_nonneg (𝒵 hLp.le _),
        abs_of_nonneg (𝒵 hxp.le _),one_mul] using hsize
    have hq : (1:ℝ) ≤ x^(1/2:ℝ)*𝒝 x^(-B) := by
      rw [𝒿 hLp.le,← div_eq_mul_inv]
      exact (one_le_div (𝒺 hLp _)).2 hs
    have hmem : 1 ∈ 𝒠 1 ⌊x^(1/2:ℝ)*𝒝 x^(-B)⌋₊ :=
      𝒡.mpr ⟨le_rfl,(𝓨 (by positivity)).2 (by simpa using hq)⟩
    have hbound := (𝔚 (fun j _ => 𝕈 (endpointError x j)) hmem).trans (H x hx)
    have hpsi : apWeight 𝒞 x 1 0 = Chebyshev.psi x := by
      simp only [apWeight,Nat.mod_one]
      rw [Chebyshev.psi_eq_sum_Icc,← 𝕼 (show 0≤⌊x⌋₊ by omega)]
      simp
    have hclass : |Chebyshev.psi x-x| ≤ (endpointError x 1:ℝ) := by
      have hh := 𝕤 (f:=fun i => if 𝓆 i 1 then
        (⟨|apWeight 𝒞 x 1 i-x/(1:ℕ).totient|,abs_nonneg _⟩:NNReal) else 0)
        (show 0∈𝒦 1 by decide)
      rw [if_pos (show 𝓆 0 1 by decide)] at hh
      have hraw : |apWeight 𝒞 x 1 0-x/(1:ℕ).totient| ≤ (endpointError x 1:ℝ) := 𝓱.mpr hh
      simpa only [𝖈,𝔔,div_one,hpsi] using hraw
    apply (div_le_iff₀ hxp).2
    exact (hclass.trans hbound).trans_eq (by rw [𝒿 hLp.le,𝓑]; ring)
  apply (isLittleO_iff_tendsto' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using fun h => (hx.ne' h).elim)).2
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun x:ℝ => M/𝒝 x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop 𝓐
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ ht
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with x hh hx
  simpa only [𝒧,abs_div,abs_of_pos hx] using hh

end Erdos287Mobius
/- The qualitative Moebius prime number theorem and its harmonic form in this
section are adapted from PrimeNumberTheoremAnd/Consequences.lean, commit
471f10c8164d59ed782680c5cd5d884e632e43c9 (Apache 2.0). -/
namespace Erdos287Mobius
open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev Topology

noncomputable abbrev Psi (x : ℝ) : ℝ := Chebyshev.psi x
noncomputable def M (x : ℝ) : ℝ := ∑ n ∈ Iic ⌊x⌋₊, (μ n : ℝ)

class WeakPrimeNumberTheorem : Prop where
  bound : (fun x:ℝ => Chebyshev.psi x-x) =o[atTop] (fun x:ℝ => x)
theorem sum_mobius_div_self_le (N : ℕ) : |∑ n ∈ range N, μ n / (n : ℚ)| ≤ 1 := by
  cases N with
  | zero => simp only [range_zero, sum_empty, abs_zero, zero_le_one]
  | succ N =>
  /- simple cases -/
  obtain rfl | hN := N.eq_zero_or_pos
  · simp
  /- annoying case -/
  have h_sum : 1 = (∑ d ∈ range (N + 1), (μ d / d : ℚ)) * N - ∑ d ∈ range (N + 1),
      μ d * 𝕾 (N / d : ℚ) := calc
    (1 : ℚ) = ∑ m ∈ Ioc 0 N, ∑ d ∈ m.divisors, μ d := by
      have (x : ℕ) (hx : x ∈ Ioc 0 N) : ∑ d ∈ divisors x, μ d = if x = 1 then 1 else 0 := by
        rw [mem_Ioc] at hx
        rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, 𝔃]
      rw [sum_congr rfl this]
      simp [hN.ne']
    _ = ∑ d ∈ range (N + 1), μ d * (N / d : ℕ) := by
      simp_rw [← coe_mul_zeta_apply, 𝔸]
      rw [range_eq_Ico, ← 𝕟 (add_one_pos _),
        sum_insert (by simp), Ico_add_one_add_one_eq_Ioc]
      simp
    _ = ∑ d ∈ range (N + 1), (μ d : ℚ) * ⌊(N / d : ℚ)⌋ := by
      simp_rw [Rat.floor_natCast_div_natCast]
      simp [← Ŀ]
    _ = (∑ d ∈ range (N + 1), (μ d / d : ℚ)) * N - ∑ d ∈ range (N + 1),
        μ d * 𝕾 (N / d : ℚ) := by
      simp_rw [sum_mul, ← sum_sub_distrib, mul_comm_div, ← mul_sub, Int.self_sub_fract]
  rw [eq_sub_iff_add_eq, eq_comm, ← eq_div_iff (by norm_num [Nat.pos_iff_ne_zero.mp hN])] at h_sum

  /- Next, we establish bounds for the error term -/
  have hf' (d : ℕ) : |𝕾 ((N : ℚ) / d)| < 1 := by
    rw [abs_of_nonneg (ŀ _)]
    exact Ł _
  have h_bound : |∑ d ∈ range (N + 1), μ d * 𝕾 ((N : ℚ) / d)| ≤ N - 1 := by
    /- range (N + 1) → Icc 1 N + part that evals to 0 -/
    rw [range_eq_Ico, ← 𝕟 (by simp), sum_insert (by simp), 𝔉, 𝕭, zero_mul, zero_add,
      Finset.Ico_add_one_right_eq_Icc, zero_add]
    /- Ico 1 (N + 1) → Ico 1 N ∪ {N + 1} that evals to 0 -/
    rw [← Finset.Ico_insert_right hN, sum_insert (by simp), div_self (by simp; grind), Int.fract_one,
      mul_zero, zero_add]
    /- bound sum -/
    have (d : ℕ) : |μ d * 𝕾 ((N : ℚ) / d)| ≤ 1 := by
      rw [abs_mul, ← one_mul 1]
      refine mul_le_mul ?_ (hf' _).le (abs_nonneg _) zero_le_one
      norm_cast
      exact abs_moebius_le_one
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum fun d _ ↦ this d).trans
    simp [cast_sub (one_le_iff_ne_zero.mpr hN.ne')]

  rw [h_sum, abs_le]
  rw [abs_le, neg_sub] at h_bound
  constructor
  <;> simp only [le_div_iff₀, div_le_iff₀, cast_pos.mpr hN]
  <;> linarith [h_bound.left]



lemma sum_mobius_mul_floor (x : ℝ) (hx : 1 ≤ x) :
  ∑ n ∈ Iic ⌊x⌋₊, (𝒜 n : ℝ) * (⌊x/n⌋ : ℝ) = 1 := by
  norm_cast
  convert 𝔸 μ ⌊x⌋₊ |>.symm using 1
  · rw [Iic_eq_Icc, bot_eq_zero, ← add_sum_Ioc_eq_sum_Icc (by simp)]
    simp only [𝔉, CharP.cast_eq_zero, div_zero, Int.floor_zero, mul_zero,
      zero_add, Ŀ]
    refine sum_congr rfl fun n hn ↦ ?_
    congr
    norm_cast
    rw [← floor_div_natCast, Int.natCast_floor_eq_floor]
    positivity
  · simpa [moebius_mul_coe_zeta, 𝔃]


noncomputable def mu_log : ArithmeticFunction ℝ :=
    ⟨(fun n ↦ μ n * 𝓮 n), (by simp)⟩

lemma mu_log_apply (n : ℕ) : mu_log n = μ n * 𝓮 n := by
  rfl

lemma mu_log_mul_zeta : mu_log * 𝒪 = -Λ := by
  ext n
  rw [coe_mul_zeta_apply]
  simp_rw [mu_log_apply]
  rw [sum_moebius_mul_log_eq]
  rfl

lemma mu_log_eq_mu_mul_neg_lambda : mu_log = μ * -Λ := by
  rw [← mu_log_mul_zeta, mul_comm, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]

lemma sum_mu_Lambda (x : ℝ) : ∑ n ∈ Iic ⌊x⌋₊, (μ n : ℝ) * log n = - ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * Psi (x/k) := by
  rw [Iic_eq_Icc, bot_eq_zero, ← add_sum_Ioc_eq_sum_Icc (by simp), ← add_sum_Ioc_eq_sum_Icc (by simp)]
  simp only [𝔉, 𝕭, CharP.cast_eq_zero, log_zero, mul_zero,
    zero_add, div_zero, zero_mul]
  simp_rw [← log_apply, ← mu_log_apply, mu_log_eq_mu_mul_neg_lambda]
  rw [sum_Ioc_mul_eq_sum_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun n hn ↦ ?_
  simp_rw [𝕗, sum_neg_distrib]
  ring_nf
  congr 2
  unfold Psi
  congr
  rw [← floor_div_natCast]
  rfl

lemma M_log_identity (x : ℝ) (hx : 1 ≤ x) : M x * log x = ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * (log (x/k) - Psi (x/k)) := by
  have h_log_identity : ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * 𝒝 (x / k) = (∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ)) * 𝒝 x - ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * 𝒝 k := by
    rw [𝓅 _ _ _]
    rw [← 𝓀] ; refine 𝒣 rfl fun i hi => ?_ ; by_cases hi' : i = 0 <;> simp +decide [*, 𝖞, ne_of_gt (zero_lt_one.trans_le hx)] ; ring
  generalize_proofs at *
  have h_log_identity' : ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * 𝒝 k = -∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * Psi (x / k) := by
    convert sum_mu_Lambda x using 1
  have h_psi_identity :
      (∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * Psi (x / k)) =
        -∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * 𝒝 k := by
    simpa [neg_neg] using (congrArg Neg.neg h_log_identity').symm
  unfold M
  symm
  calc
    (∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * (𝒝 (x / k) - Psi (x / k))) =
        (∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * 𝒝 (x / k)) -
          ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * Psi (x / k) := by
          simp [mul_sub, 𝓀]
    _ = ((∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ)) * 𝒝 x -
          ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * 𝒝 k) -
          ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * Psi (x / k) := by
          simp [h_log_identity]
    _ = ((∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ)) * 𝒝 x -
          ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * 𝒝 k) -
          (-∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * 𝒝 k) := by
          simp [h_psi_identity]
    _ = (∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ)) * 𝒝 x := by ring

noncomputable def R (x : ℝ) : ℝ := Psi x - x

variable [WeakPrimeNumberTheorem]

lemma R_isLittleO : R =o[atTop] id := WeakPrimeNumberTheorem.bound
omit [WeakPrimeNumberTheorem] in
lemma sum_mobius_div_isBigO : (fun x : ℝ => ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * (x / k)) =O[atTop] id := by
  have h_abs : ∀ x : ℝ, 1 ≤ x → |∑ n ∈ Iic ⌊x⌋₊, (μ n : ℝ) / n| ≤ 1 := by
    intros x hx
    have h_sum : ∑ n ∈ 𝔏 ⌊x⌋₊, (μ n : ℝ) / n = ∑ n ∈ 𝒦 (⌊x⌋₊ + 1), (μ n : ℝ) / n := by
      rw [Ċ] ; rfl
    have := sum_mobius_div_self_le (⌊x⌋₊ + 1) ; simp_all +decide [𝓴]
    norm_cast at *
  rw [Asymptotics.isBigO_iff]
  use 1; filter_upwards [𝔛 1] with x hx; simp_all +decide [div_eq_mul_inv, mul_assoc, mul_comm]
  simpa only [← 𝒯 _ _ _, abs_mul] using mul_le_of_le_one_right (abs_nonneg x) (h_abs x hx)

omit [WeakPrimeNumberTheorem] in
lemma sum_log_div_isBigO : (fun x : ℝ => ∑ k ∈ Iic ⌊x⌋₊, log (x / k)) =O[atTop] id := by
  have h_sum_log : ∀ x : ℝ, 1 ≤ x → |∑ k ∈ 𝔏 ⌊x⌋₊, 𝒝 (x / k)| ≤ 2 * x := by
    have h_sum_log_le_x : ∀ x : ℝ, 1 ≤ x → ∑ k ∈ 𝒠 1 ⌊x⌋₊, 𝒝 (x / k) ≤ x := by
      intro x hx
      have h_sum_log : ∑ k ∈ 𝒠 1 ⌊x⌋₊, 𝒝 (x / (k : ℝ)) ≤ 𝒝 (x ^ ⌊x⌋₊ / Nat.factorial ⌊x⌋₊) := by
        rw [← Real.log_prod]
        · norm_num [𝖐]
          erw [← 𝖔, Finset.prod_Ico_id_eq_factorial]
        · exact fun n hn => div_ne_zero (by positivity) (𝕔.mpr <| by linarith [𝒡.mp hn])
      have h_exp_bound : x ^ ⌊x⌋₊ / Nat.factorial ⌊x⌋₊ ≤ 𝔵 x := by
        have h_term : x ^ ⌊x⌋₊ / (⌊x⌋₊! : ℝ) ≤ ∑' k : ℕ, x ^ k / (k ! : ℝ) := by
          exact Summable.le_tsum (show Summable _ from Real.summable_pow_div_factorial x) ⌊x⌋₊ (fun _ _ => by positivity)
        simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using h_term
      exact h_sum_log.trans (Real.log_le_iff_le_exp (by positivity) |>.2 h_exp_bound)
    intros x hx
    have h_sum_eq : ∑ k ∈ 𝔏 ⌊x⌋₊, 𝒝 (x / k) = ∑ k ∈ 𝒠 1 ⌊x⌋₊, 𝒝 (x / k) := by
      erw [𝔰 _ _] <;> norm_num
      erw [𝔰 _ _] <;> norm_num
    rw [abs_of_nonneg] <;> linarith [h_sum_log_le_x x hx, show 0 ≤ ∑ k ∈ 𝒠 1 ⌊x⌋₊, 𝒝 (x / k) from 𝒻 fun _ _ => 𝓂 <| by rw [le_div_iff₀ <| 𝔤.mpr <| by linarith [𝒡.mp ‹_›]] ; linarith [𝓃 <| show 0 ≤ x by linarith, show (↑‹ℕ› : ℝ) ≤ ⌊x⌋₊ by exact_mod_cast 𝒡.mp ‹_› |>.2]]
  rw [Asymptotics.isBigO_iff]
  exact ⟨2, 𝔧.mpr ⟨1, fun x hx => le_trans (h_sum_log x hx) (by norm_num [abs_of_nonneg (by linarith : 0 ≤ x)])⟩⟩

omit [WeakPrimeNumberTheorem] in
lemma R_locally_bounded (K : ℝ) (hK : 0 ≤ K) : ∃ C, ∀ y ∈ Set.Icc 0 K, |R y| ≤ C := by
  have hR_bounded : BddAbove (Set.image (fun y => |R y|) (Set.Icc 0 K)) := by
    have hR_bounded : ∀ y ∈ Set.Icc 0 K, |R y| ≤ ∑ p ∈ Iic ⌊K⌋₊, log p + K := by
      intro y hy
      simp only [R, Psi, Chebyshev.psi_eq_sum_Icc]
      refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
      · refine le_trans (sub_le_self _ hy.1) ?_
        refine le_trans (𝒭 (Finset.Iic_subset_Iic.mpr <| 𝔯 hy.2) fun ?_ ?_ ?_ => ?_) ?_
        · exact vonMangoldt_nonneg
        · refine le_add_of_le_of_nonneg (𝒥 fun i hi => ?_) hK
          exact vonMangoldt_le_log
      · refine le_trans ?_ (le_add_of_nonneg_left ?_)
        · exact le_trans (sub_le_self _ <| 𝒻 fun _ _ => by exact_mod_cast 𝒸) hy.2
        · exact 𝒻 fun _ _ => Real.log_natCast_nonneg _
    exact ⟨_, Set.forall_mem_image.2 hR_bounded⟩
  exact ⟨hR_bounded.choose, fun y hy => hR_bounded.choose_spec <| Set.mem_image_of_mem _ hy⟩

omit [WeakPrimeNumberTheorem] in
lemma sum_bounded_of_linear_bound {f : ℝ → ℝ} {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (h : ∀ y, 1 ≤ y → |f y| ≤ ε * y + C) (x : ℝ) (hx : 1 ≤ x) :
  ∑ k ∈ Icc 1 ⌊x⌋₊, |f (x / k)| ≤ ε * x * (log x + 1) + C * x := by
    have h_sum_bound : ∑ k ∈ 𝒠 1 ⌊x⌋₊, |f (x / k)| ≤ ε * x * ∑ k ∈ 𝒠 1 ⌊x⌋₊, (1 / (k : ℝ)) + C * ⌊x⌋₊ := by
      have h_sum_bound : ∀ k ∈ 𝒠 1 ⌊x⌋₊, |f (x / k)| ≤ ε * x / k + C := by
        exact fun k hk => by simpa only [mul_div_assoc] using! h (x / k) (by rw [le_div_iff₀ (𝔤.mpr <| 𝒡.mp hk |>.1)] ; nlinarith [𝓃 (show 0 ≤ x by positivity), show (k : ℝ) ≤ ⌊x⌋₊ by exact_mod_cast 𝒡.mp hk |>.2])
      convert! 𝒥 h_sum_bound using 1 ; norm_num [div_eq_mul_inv, 𝒯 _ _ _, 𝓉, mul_comm]
    have h_harmonic : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ 𝒠 1 n, (1 / (k : ℝ)) ≤ 𝒝 n + 1 := by
      intro n _hn
      have h := harmonic_le_one_add_log n
      simpa [harmonic_eq_sum_Icc, 𝕘, 𝕙, 𝔴,
        one_div, add_comm, add_left_comm, add_assoc] using h
    have h_harmonic_x :
        ∑ k ∈ 𝒠 1 ⌊x⌋₊, (1 / (k : ℝ)) ≤ 𝒝 x + 1 := by
      refine (h_harmonic _ <| 𝕫.mpr hx).trans ?_
      have hlog : 𝒝 (⌊x⌋₊ : ℝ) ≤ 𝒝 x := by
        refine 𝓋 (𝔤.mpr <| 𝕫.mpr hx) ?_
        exact 𝓃 (by positivity)
      simpa using add_le_add_right hlog 1
    have h_term1 : ε * x * (∑ k ∈ 𝒠 1 ⌊x⌋₊, (1 / (k : ℝ))) ≤ ε * x * (𝒝 x + 1) := by
      refine mul_le_mul_of_nonneg_left h_harmonic_x ?_
      exact mul_nonneg hε (by positivity)
    have h_term2 : C * (⌊x⌋₊ : ℝ) ≤ C * x := by
      refine mul_le_mul_of_nonneg_left ?_ hC
      exact 𝓃 (by positivity)
    exact h_sum_bound.trans (add_le_add h_term1 h_term2)

lemma sum_abs_R_isLittleO : (fun x : ℝ => ∑ k ∈ Iic ⌊x⌋₊, |R (x / k)|) =o[atTop] (fun x => x * log x) := by
  have h_eps : ∀ ε > 0, ∃ x₀ : ℝ, ∀ x ≥ x₀, (∑ k ∈ 𝒠 1 ⌊x⌋₊, |R (x / k)|) ≤ ε * x * 𝒝 x := by
    intro ε hε_pos
    obtain ⟨A, hA⟩ : ∃ A : ℝ, 0 < A ∧ ∀ y ≥ A, |R y| ≤ (ε / 2) * y := by
      have := R_isLittleO
      rw [Asymptotics.isLittleO_iff] at this
      norm_num at *
      exact Exists.elim (this (half_pos hε_pos)) fun A hA => ⟨Max.max A 1, by positivity, fun y hy => by simpa only [abs_of_nonneg (by linarith [le_max_right A 1] : 0 ≤ y)] using hA y (le_trans (le_max_left A 1) hy)⟩
    obtain ⟨C_A, hC_A⟩ : ∃ C_A : ℝ, ∀ y ∈ Set.Icc 0 A, |R y| ≤ C_A := by
      exact ⟨_, fun y hy => R_locally_bounded A hA.1.le |> Classical.choose_spec |> fun h => h y hy⟩
    have h_sum_bound : ∀ x ≥ max A 2, (∑ k ∈ 𝒠 1 ⌊x⌋₊, |R (x / k)|) ≤ (ε / 2) * x * (𝒝 x + 1) + C_A * x := by
      intros x hx
      have h_sum_bound : ∀ y ≥ 1, |R y| ≤ (ε / 2) * y + C_A := by
        intros y hy
        by_cases hyA : y ≥ A
        · exact le_add_of_le_of_nonneg (hA.right y hyA) (by
          exact le_trans (abs_nonneg _) (hC_A 0 ⟨by norm_num, by linarith⟩))
        · exact le_add_of_nonneg_of_le (by
          positivity) (hC_A y ⟨by
          linarith, by
            linarith⟩)
      have := sum_bounded_of_linear_bound (show 0 ≤ ε / 2 by positivity) (show 0 ≤ C_A by exact le_trans (abs_nonneg _) (hC_A 0 ⟨by norm_num, by linarith⟩)) (fun y hy => h_sum_bound y hy) x (by linarith [le_max_right A 2]) ; aesop
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, ∀ x ≥ x₀, (ε / 2) * (𝒝 x + 1) + C_A ≤ ε * 𝒝 x := by
      exact ⟨𝔵 (2 * (C_A / ε + 1)), fun x hx => by nlinarith [Real.log_exp (2 * (C_A / ε + 1)), 𝓋 (by positivity) hx, mul_div_cancel₀ C_A hε_pos.ne']⟩
    exact ⟨Max.max x₀ (Max.max A 2), fun x hx => le_trans (h_sum_bound x (le_trans (le_max_right _ _) hx)) (by nlinarith [hx₀ x (le_trans (le_max_left _ _) hx), le_max_right x₀ (Max.max A 2), le_max_left x₀ (Max.max A 2), le_max_right A 2, le_max_left A 2, 𝓂 (show x ≥ 1 by linarith [le_max_right x₀ (Max.max A 2), le_max_left x₀ (Max.max A 2), le_max_right A 2, le_max_left A 2])])⟩
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have h_sum_eq : ∀ x : ℝ, x ≥ 1 → (∑ k ∈ 𝔏 ⌊x⌋₊, |R (x / k)|) = (∑ k ∈ 𝒠 1 ⌊x⌋₊, |R (x / k)|) := by
      intro x hx
      have h0 : (0 : ℕ) ∈ 𝔏 ⌊x⌋₊ := by simp [𝕝]
      have hI : (𝔏 ⌊x⌋₊).erase 0 = 𝒠 1 ⌊x⌋₊ := by
        ext n
        simp [𝕝, 𝒡, 𝔕, and_comm]
      rw [← 𝔳 (𝔏 ⌊x⌋₊) (fun k => |R (x / k)|) h0]
      simp [hI, R, Psi, Chebyshev.psi_eq_sum_Icc]
    apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
      have hx' : 0 < x := zero_lt_one.trans hx
      apply lt_of_lt_of_le ha
      change 0 ≤ (∑ k ∈ 𝔏 ⌊x⌋₊, |R (x / k)|)/(x * 𝒝 x)
      exact div_nonneg (𝒻 fun _ _ => abs_nonneg _) (mul_nonneg hx'.le (𝓦 hx).le)
    · intro b hb
      obtain ⟨x₀,hx₀⟩ := h_eps (b/2) (half_pos hb)
      filter_upwards [eventually_ge_atTop x₀,eventually_gt_atTop (1:ℝ)] with x hx hx1
      have hpos := mul_pos (zero_lt_one.trans hx1) (𝓦 hx1)
      change (∑ k ∈ 𝔏 ⌊x⌋₊, |R (x/k)|)/(x * 𝒝 x) < b
      rw [h_sum_eq x hx1.le]
      apply (div_lt_iff₀ hpos).2
      refine (hx₀ x hx).trans_lt ?_
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_right (half_lt_self hb) hpos
  · filter_upwards [𝓌 1] with x hx hx' using absurd hx' (by nlinarith [𝓦 hx])

lemma R_linear_bound (ε : ℝ) (hε : 0 < ε) : ∃ C, 0 ≤ C ∧ ∀ y, 1 ≤ y → |R y| ≤ ε * y + C := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, 0 < A ∧ ∀ y : ℝ, A ≤ y → |R y| ≤ ε * y := by
    have := R_isLittleO.def hε
    rw [𝔧] at this; rcases this with ⟨A, hA⟩ ; exact ⟨Max.max A 1, by positivity, fun y hy => by simpa [abs_of_nonneg (show 0 ≤ y by linarith [le_max_right A 1])] using hA y (le_trans (le_max_left A 1) hy)⟩
  obtain ⟨CA, hCA⟩ : ∃ CA : ℝ, ∀ y ∈ Set.Icc 0 A, |R y| ≤ CA := by
    exact R_locally_bounded A hA.1.le |> fun ⟨CA, hCA⟩ => ⟨CA, fun y hy => hCA y hy⟩
  exact ⟨Max.max CA 0, by positivity, fun y hy => if hy' : y ≤ A then le_trans (hCA y ⟨by linarith, by linarith⟩) (by linarith [le_max_left CA 0, le_max_right CA 0, show 0 ≤ ε * y by nlinarith]) else le_trans (hA.2 y (by linarith)) (by linarith [le_max_left CA 0, le_max_right CA 0, show 0 ≤ ε * y by nlinarith])⟩

lemma sum_abs_R_isLittleO' : (fun x : ℝ => ∑ k ∈ Iic ⌊x⌋₊, |R (x / k)|) =o[atTop] (fun x => x * log x) := by
  apply sum_abs_R_isLittleO

lemma M_isLittleO : M =o[atTop] id := by
  have h_identity : ∀ x ≥ 1, M x * 𝒝 x = ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * (𝒝 (x / k) - Psi (x / k)) := by
    exact fun x a => M_log_identity x a
  have h_term1 : (fun x => ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * 𝒝 (x / k)) =O[atTop] id := by
    have h_abs : ∀ x ≥ 1, |∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * 𝒝 (x / k)| ≤ ∑ k ∈ Iic ⌊x⌋₊, 𝒝 (x / k) := by
      intros x hx
      have h_abs : ∀ k ∈ Iic ⌊x⌋₊, |(μ k : ℝ) * 𝒝 (x / k)| ≤ 𝒝 (x / k) := by
        intros k hk
        have h_abs : |(μ k : ℝ)| ≤ 1 := by
          norm_num [𝒜]
          split_ifs <;> norm_num
        by_cases hk0 : k = 0
        · rw [hk0] ; norm_num [𝔉, 𝔶, ŉ, div_zero, abs_zero]
        · have hx_pos : 0 < x := by positivity
          have hk_pos : 0 < (k : ℝ) := by positivity
          rw [𝖞 hx_pos.ne' hk_pos.ne']
          simp only [abs_mul, ge_iff_le]
          simp_all only [ge_iff_le, mem_Iic]
          exact le_trans (mul_le_of_le_one_left (abs_nonneg _) h_abs) (by rw [abs_of_nonneg] ; exact sub_nonneg_of_le <| 𝓋 hk_pos (Nat.cast_le.mpr hk |>.trans (𝓃 hx_pos.le)))
      exact le_trans (𝓗 _ _) (𝒥 h_abs)
    have h_sum_log : (fun x => ∑ k ∈ Iic ⌊x⌋₊, 𝒝 (x / k)) =O[atTop] id := by
      convert sum_log_div_isBigO using 1
    rw [Asymptotics.isBigO_iff] at *
    exact ⟨h_sum_log.choose, by filter_upwards [h_sum_log.choose_spec, 𝔛 1] with x hx₁ hx₂ using le_trans (h_abs x hx₂) (le_trans (le_abs_self _) hx₁)⟩
  have h_term2 : (fun x => ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * (x / k)) =O[atTop] id := by
    convert sum_mobius_div_isBigO using 1
  have h_term3 : (fun x => ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * R (x / k)) =o[atTop] (fun x => x * 𝒝 x) := by
    have h_abs : ∀ x ≥ 1, |∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * R (x / k)| ≤ ∑ k ∈ Iic ⌊x⌋₊, |R (x / k)| := by
      intros x hx
      have h_abs : ∀ k ∈ Iic ⌊x⌋₊, |(μ k : ℝ) * R (x / k)| ≤ |R (x / k)| := by
        norm_num [abs_mul]
        intro k hk; exact mul_le_of_le_one_left (abs_nonneg _) (mod_cast by exact abs_moebius_le_one)
      exact le_trans (𝓗 _ _) (𝒥 h_abs)
    have h_sum_abs_R : (fun x => ∑ k ∈ Iic ⌊x⌋₊, |R (x / k)|) =o[atTop] (fun x => x * 𝒝 x) := by
      exact sum_abs_R_isLittleO
    rw [Asymptotics.isLittleO_iff] at *
    intro c hc; filter_upwards [h_sum_abs_R hc, 𝔛 1] with x hx₁ hx₂; exact le_trans (h_abs x hx₂) (le_trans (le_abs_self _) hx₁)
  have h_combined : (fun x => M x * 𝒝 x) =o[atTop] (fun x => x * 𝒝 x) := by
    have h_combined : (fun x => M x * 𝒝 x) = (fun x => ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * 𝒝 (x / k)) - (fun x => ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * (x / k)) - (fun x => ∑ k ∈ Iic ⌊x⌋₊, (μ k : ℝ) * R (x / k)) := by
      ext x; by_cases hx : 1 ≤ x <;> simp_all +decide only [ge_iff_le, mul_sub, sum_sub_distrib, not_le, Pi.sub_apply]
      · simp +decide [sub_sub, mul_sub, 𝓀, Psi, R]
      · have hz : (𝔏 (0:ℕ)) = {0} := by ext n; simp
        unfold M R
        simp [Nat.floor_eq_zero.mpr hx,hz]
    rw [h_combined]
    refine Asymptotics.IsLittleO.sub ?_ h_term3
    refine Asymptotics.IsLittleO.sub ?_ ?_
    · refine h_term1.trans_isLittleO ?_
      rw [Asymptotics.isLittleO_iff_tendsto'] <;> norm_num
      · norm_num [← div_div]
        exact le_trans (𝕰 (tendsto_const_nhds.congr' (by filter_upwards [𝖆 0] with x hx; aesop)) (𝓐)) (by norm_num)
      · exact ⟨2, by rintro x hx (rfl | rfl | rfl) <;> norm_num at hx⟩
    · refine h_term2.trans_isLittleO ?_
      rw [Asymptotics.isLittleO_iff_tendsto'] <;> norm_num
      · norm_num [← div_div]
        exact le_trans (𝕰 (tendsto_const_nhds.congr' (by filter_upwards [𝖆 0] with x hx; aesop)) (𝓐)) (by norm_num)
      · exact ⟨2, by rintro x hx (rfl | rfl | rfl) <;> linarith⟩
  rw [Asymptotics.isLittleO_iff_tendsto'] at *
  · refine h_combined.congr' (by filter_upwards [𝓌 1] with x hx using by rw [mul_div_mul_right _ _ (ne_of_gt <| 𝓦 hx)] ; rfl)
  · filter_upwards [𝓌 1] with x hx hx' using absurd hx' <| ne_of_gt <| mul_pos (by positivity) <| 𝓦 hx
  · filter_upwards [𝓌 1] with x hx hx' using by nlinarith [𝓦 hx]
  · filter_upwards [𝓌 0] with x hx hx' using absurd hx' hx.ne'

lemma M_isLittleO' : M =o[atTop] id := by
  exact M_isLittleO


theorem mu_pnt : (fun x : ℝ ↦ ∑ n ∈ range ⌊x⌋₊, μ n) =o[atTop] fun x ↦ x := by
  have h_moebius_sum : (fun x : ℝ => ∑ n ∈ 𝒦 ⌊x⌋₊, (μ n : ℝ)) =o[atTop] (fun x : ℝ => x) := by
    have h_bound : (fun x : ℝ => ∑ n ∈ 𝒦 ⌊x⌋₊, (μ n : ℝ)) =o[atTop] (fun x : ℝ => x) := by
      have h_sum : (fun x : ℝ => ∑ n ∈ 𝒦 (⌊x⌋₊ + 1), (μ n : ℝ)) =o[atTop] (fun x : ℝ => x) := by
        have h_moebius_sum : (fun x : ℝ => ∑ n ∈ 𝔏 ⌊x⌋₊, (μ n : ℝ)) =o[atTop] (fun x : ℝ => x) := by
          convert! M_isLittleO using 1
        simpa only [Ċ] using! h_moebius_sum
      have h_mu_floor : (fun x : ℝ => (μ ⌊x⌋₊ : ℝ)) =o[atTop] (fun x : ℝ => x) := by
        rw [Asymptotics.isLittleO_iff_tendsto'] <;> norm_num
        · refine squeeze_zero_norm (a := fun x : ℝ => 1 / |x|) ?_ ?_
          · intro x; norm_num [abs_div]
            exact mul_le_of_le_one_left (by positivity) (mod_cast by exact abs_moebius_le_one)
          · exact tendsto_const_nhds.div_atTop (tendsto_norm_atTop_atTop)
        · exact ⟨1, by intros; linarith⟩
      simpa [𝔖] using h_sum.sub h_mu_floor
    convert h_bound using 1
  rw [Asymptotics.isLittleO_iff] at *
  simp_all +decide [Norm.norm]


omit [WeakPrimeNumberTheorem] in
lemma sum_mobius_floor (x : ℝ) (hx : 1 ≤ x) : ∑ n ∈ Icc 1 ⌊x⌋₊, (μ n : ℝ) * ⌊x / n⌋ = 1 := by
  classical
  have h := sum_mobius_mul_floor x hx
  have h0 : (0 : ℕ) ∈ Iic ⌊x⌋₊ := by simp [𝕝]
  have hI : (Iic ⌊x⌋₊).erase 0 = Icc 1 ⌊x⌋₊ := by
    ext n
    simp [𝕝, 𝒡, 𝔕, and_comm]
  rw [← 𝔳 (Iic ⌊x⌋₊) (fun n => (μ n : ℝ) * (⌊x / n⌋ : ℝ)) h0] at h
  simpa [hI] using h

lemma sum_mobius_floor_tail_isLittleO (K : ℕ) (hK : 0 < K) :
    (fun x : ℝ => ∑ n ∈ 𝒬 ⌊x/K⌋₊ ⌊x⌋₊, (μ n : ℝ) * (⌊x / (n : ℝ)⌋ : ℝ)) =o[atTop] fun x => x := by
      have h_group : ∀ x : ℝ, x ≥ 1 → ∑ n ∈ 𝒬 ⌊x / (K : ℝ)⌋₊ ⌊x⌋₊, (μ n : ℝ) * ⌊x / n⌋ = ∑ k ∈ 𝓘 1 K, k * (∑ n ∈ 𝒬 ⌊x / (k + 1 : ℝ)⌋₊ ⌊x / (k : ℝ)⌋₊, (μ n : ℝ)) := by
        intro x hx
        have h_group : ∑ n ∈ 𝒬 ⌊x / (K : ℝ)⌋₊ ⌊x⌋₊, (μ n : ℝ) * ⌊x / n⌋ = ∑ k ∈ 𝓘 1 K, ∑ n ∈ 𝒬 ⌊x / (k + 1 : ℝ)⌋₊ ⌊x / (k : ℝ)⌋₊, (μ n : ℝ) * k := by
          have h_group : 𝒬 ⌊x / (K : ℝ)⌋₊ ⌊x⌋₊ = Finset.biUnion (𝓘 1 K) (fun k => 𝒬 (⌊x / (k + 1 : ℝ)⌋₊) (⌊x / (k : ℝ)⌋₊)) := by
            ext n
            simp only [mem_Ioc, mem_biUnion, mem_Ico]
            constructor
            · intro hn
              refine ⟨⌊x / n⌋₊, ?_, ?_, ?_⟩
              all_goals generalize_proofs at *
              · rw [Nat.floor_lt', div_lt_iff₀] <;> norm_num <;> try linarith [show (n : ℝ) ≥ 1 by norm_cast; linarith]
                exact ⟨by rw [le_div_iff₀ (𝔤.mpr <| by linarith)] ; nlinarith [𝓃 (show 0 ≤ x by linarith), 𝒷 x, show (n : ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hn.2], by rw [Ą (by positivity)] at *; rw [div_lt_iff₀ (by positivity)] at *; norm_num at *; linarith⟩
              · rw [Nat.floor_lt', div_lt_iff₀] <;> norm_num <;> try linarith [𝒷 (x / n)]
                nlinarith [𝒷 (x / n), show (n : ℝ) ≥ 1 by norm_cast; linarith, div_mul_cancel₀ x (show (n : ℝ) ≠ 0 by norm_cast; linarith)]
              · refine ă ?_
                rw [le_div_iff₀] <;> norm_num
                · exact le_trans (mul_le_mul_of_nonneg_left (𝓃 (by positivity)) (𝒩 _)) (by rw [mul_div_cancel₀ _ (𝕔.mpr <| by linarith)])
                · exact 𝕫.mpr (by rw [le_div_iff₀ (𝔤.mpr <| pos_of_gt hn.1)] ; nlinarith [𝓃 (show 0 ≤ x by positivity), 𝒷 x, show (n : ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hn.2, div_mul_cancel₀ x (show (K : ℝ) ≠ 0 by positivity)])
            · field_simp
              rintro ⟨a, ⟨ha₁, ha₂⟩, ha₃, ha₄⟩
              refine ⟨lt_of_le_of_lt ?_ ha₃, ha₄.trans ?_⟩
              · gcongr ; norm_cast
              · exact 𝔯 <| div_le_self (by positivity) <| mod_cast ha₁
          rw [h_group, Finset.sum_biUnion]
          · refine 𝒣 rfl fun k hk => 𝒣 rfl fun n hn => ?_
            simp +zetaDelta only [ge_iff_le, mem_Ico, mem_Ioc, mul_eq_mul_left_iff, Int.cast_eq_zero] at *
            rw [Ą (by positivity), 𝓨 (by positivity)] at *
            exact Or.inl <| mod_cast Int.floor_eq_iff.mpr ⟨by rw [le_div_iff₀ <| 𝔤.mpr <| 𝒲 <| by rintro rfl; norm_num at hn; linarith [show x / (k + 1 : ℝ) > 0 by positivity]] ; norm_num; nlinarith [show (k : ℝ) ≥ 1 by norm_cast; linarith, div_mul_cancel₀ x (show (k : ℝ) ≠ 0 by norm_cast; linarith), div_mul_cancel₀ x (show (k + 1 : ℝ) ≠ 0 by positivity)], by rw [div_lt_iff₀ <| 𝔤.mpr <| 𝒲 <| by rintro rfl; norm_num at hn; linarith [show x / (k + 1 : ℝ) > 0 by positivity]] ; norm_num; nlinarith [show (k : ℝ) ≥ 1 by norm_cast; linarith, div_mul_cancel₀ x (show (k : ℝ) ≠ 0 by norm_cast; linarith), div_mul_cancel₀ x (show (k + 1 : ℝ) ≠ 0 by positivity)]⟩
          · intros k hk l hl hkl; simp_all +decide [𝔂]
            field_simp
            intro a ha₁ ha₂ ha₃; contrapose! hkl
            rw [𝓨 (by positivity), Ą (by positivity)] at *
            rw [div_lt_iff₀ (by positivity), le_div_iff₀ (by norm_cast; linarith)] at *
            exact Nat.le_antisymm (ħ <| by { rw [← Nat.cast_lt (α := ℝ)] ; push_cast; nlinarith }) (ħ <| by { rw [← Nat.cast_lt (α := ℝ)] ; push_cast; nlinarith })
        simpa only [mul_comm, 𝒯 _ _ _] using h_group
      have h_M_x_over_k : ∀ k : ℕ, 1 ≤ k → k < K → (fun x : ℝ => ∑ n ∈ 𝒬 ⌊x / (k + 1 : ℝ)⌋₊ ⌊x / (k : ℝ)⌋₊, (μ n : ℝ)) =o[atTop] (fun x => x) := by
        have h_M : (fun x : ℝ => ∑ n ∈ 𝒠 1 ⌊x⌋₊, (μ n : ℝ)) =o[atTop] (fun x => x) := by
          have h_M : (fun x : ℝ => ∑ n ∈ 𝒦 ⌊x⌋₊, (μ n : ℝ)) =o[atTop] (fun x => x) := by
            refine Asymptotics.IsLittleO.of_norm_left ?_
            simpa only [← Int.norm_cast_real, Int.cast_sum] using mu_pnt.norm_left
          have h_M : (fun x : ℝ => ∑ n ∈ 𝒦 (⌊x⌋₊ + 1), (μ n : ℝ)) =o[atTop] (fun x => x) := by
            simp_all +decide only [ge_iff_le, 𝔖]
            refine h_M.add ?_
            rw [Asymptotics.isLittleO_iff_tendsto] <;> norm_num
            refine squeeze_zero_norm' (a := fun x : ℝ => 1 / |x|) ?_ ?_
            · norm_num [abs_div]
              exact ⟨1, fun x hx => mul_le_of_le_one_left (by positivity) (mod_cast by exact abs_moebius_le_one)⟩
            · exact tendsto_const_nhds.div_atTop (tendsto_norm_atTop_atTop)
          convert! h_M.sub (show (fun x : ℝ => (μ 0 : ℝ)) =o[𝔁] fun x : ℝ => x from ?_) using 2 <;> norm_num [𝓴]
          erw [𝔰 _ _] <;> norm_num [𝓴]
        intros k hk_pos hk_lt_K
        have h_M_x_over_k : (fun x : ℝ => ∑ n ∈ 𝒬 ⌊x / (k + 1 : ℝ)⌋₊ ⌊x / (k : ℝ)⌋₊, (μ n : ℝ)) = (fun x : ℝ => ∑ n ∈ 𝒠 1 ⌊x / (k : ℝ)⌋₊, (μ n : ℝ)) - (fun x : ℝ => ∑ n ∈ 𝒠 1 ⌊x / (k + 1 : ℝ)⌋₊, (μ n : ℝ)) := by
          ext x
          simp only [Pi.sub_apply]
          rw [eq_sub_iff_add_eq']
          simp only [show 𝒠 (1 : ℕ) (⌊x / (↑k + 1)⌋₊) = 𝒬 (0 : ℕ) (⌊x / (↑k + 1)⌋₊) by
              simpa using (𝕷 (a := (0 : ℕ)) (b := ⌊x / (↑k + 1)⌋₊)),
            show 𝒠 (1 : ℕ) (⌊x / ↑k⌋₊) = 𝒬 (0 : ℕ) (⌊x / ↑k⌋₊) by
              simpa using (𝕷 (a := (0 : ℕ)) (b := ⌊x / ↑k⌋₊))]
          rw [𝕄] <;> norm_num

          by_cases hx : 0 ≤ x <;> simp_all +decide only [ge_iff_le, floor_div_natCast, not_le]
          · rw [𝒾 (by positivity)]
            exact ă <| by push_cast; nlinarith [𝓃 (show 0 ≤ x / (k + 1) by positivity), 𝒷 (x / (k + 1)), mul_div_cancel₀ x (by positivity : (k + 1 : ℝ) ≠ 0)]
          · rw [ĝ (div_nonpos_of_nonpos_of_nonneg hx.le (by positivity)), ĝ hx.le] ; norm_num
        rw [h_M_x_over_k]
        refine Asymptotics.IsLittleO.sub ?_ ?_
        · field_simp
          refine h_M.comp_tendsto (ę.atTop_mul_const (by positivity)) |> fun h => h.trans_isBigO ?_
          exact Asymptotics.isBigO_iff.mpr ⟨(k : ℝ) ⁻¹, 𝔧.mpr ⟨1, fun x hx => by simp +decide ; ring_nf; norm_num [show k ≠ 0 by linarith]⟩⟩
        · have := h_M.comp_tendsto (show 𝓡 (fun x : ℝ => x / (k + 1)) 𝔁 𝔁 from ę.atTop_div_const (by positivity))
          rw [Asymptotics.isLittleO_iff] at *
          intro c hc; filter_upwards [this (show 0 < c * (k + 1) by positivity), 𝓌 0] with x hx₁ hx₂; simp_all +decide only [ge_iff_le, norm_eq_abs, eventually_atTop, 𝖖, norm_div, cast_nonneg,
    zero_le_one, add_nonneg, abs_of_nonneg]
          exact hx₁.trans (by rw [mul_assoc, mul_div_cancel₀ _ (by positivity)])
      have h_sum_o_x : (fun x : ℝ => ∑ k ∈ 𝓘 1 K, (k : ℝ) * (∑ n ∈ 𝒬 ⌊x / (k + 1 : ℝ)⌋₊ ⌊x / (k : ℝ)⌋₊, (μ n : ℝ))) =o[atTop] (fun x => x) := by
        rw [Asymptotics.isLittleO_iff_tendsto']
        · have h_sum_little_o : ∀ k ∈ 𝓘 1 K, 𝓡 (fun x : ℝ => (∑ n ∈ 𝒬 ⌊x / (k + 1 : ℝ)⌋₊ ⌊x / (k : ℝ)⌋₊, (μ n : ℝ)) / x) 𝔁 (nhds 0) := by
            intro k hk; specialize h_M_x_over_k k (𝓈.mp hk |>.1) (𝓈.mp hk |>.2) ; rw [Asymptotics.isLittleO_iff_tendsto'] at h_M_x_over_k <;> aesop
          simpa [𝕃 _ _ _, mul_div_assoc] using tendsto_finsetSum _ fun k hk => h_sum_little_o k hk |> 𝓡.const_mul _
        · filter_upwards [𝓌 0] with x hx hx' using absurd hx' hx.ne'
      exact h_sum_o_x.congr'
        (by filter_upwards [𝔛 1] with x hx using by rw [h_group x hx])
        (by norm_num)


omit [WeakPrimeNumberTheorem] in
lemma sum_mobius_div_approx (x : ℝ) (K : ℕ) (hK : 0 < K) (hx : 1 ≤ x) :
  |x * (∑ n ∈ Icc 1 ⌊x/K⌋₊, (μ n : ℝ) / n) - 1| ≤ x/K + |∑ n ∈ Ioc ⌊x/K⌋₊ ⌊x⌋₊, (μ n : ℝ) * (⌊x / (n : ℝ)⌋ : ℝ)| := by
    have h_split : ∑ n ∈ 𝒠 1 ⌊x⌋₊, (μ n : ℝ) * ⌊x / (n : ℝ)⌋ = (∑ n ∈ 𝒠 1 ⌊x / (K : ℝ)⌋₊, (μ n : ℝ) * ⌊x / (n : ℝ)⌋) + (∑ n ∈ 𝒬 ⌊x / (K : ℝ)⌋₊ ⌊x⌋₊, (μ n : ℝ) * ⌊x / (n : ℝ)⌋) := by
      erw [𝕄] <;> norm_num
      · rfl
      · exact 𝔯 <| div_le_self (by positivity) <| mod_cast hK
    have h_floor : ∑ n ∈ 𝒠 1 ⌊x / (K : ℝ)⌋₊, (μ n : ℝ) * ⌊x / (n : ℝ)⌋ = x * ∑ n ∈ 𝒠 1 ⌊x / (K : ℝ)⌋₊, (μ n : ℝ) / (n : ℝ) - ∑ n ∈ 𝒠 1 ⌊x / (K : ℝ)⌋₊, (μ n : ℝ) * (x / (n : ℝ) - ⌊x / (n : ℝ)⌋) := by
      rw [𝒯 _ _ _] ; rw [← 𝓀] ; exact 𝒣 rfl fun _ _ => by ring
    have h_bound : |∑ n ∈ 𝒠 1 ⌊x / (K : ℝ)⌋₊, (μ n : ℝ) * (x / (n : ℝ) - ⌊x / (n : ℝ)⌋)| ≤ ⌊x / (K : ℝ)⌋₊ := by
      have h_bound : ∀ n ∈ 𝒠 1 ⌊x / (K : ℝ)⌋₊, |(μ n : ℝ) * (x / (n : ℝ) - ⌊x / (n : ℝ)⌋)| ≤ 1 := by
        norm_num [abs_mul]
        exact fun n hn₁ hn₂ => (mul_le_of_le_one_left (abs_nonneg _) (mod_cast by exact abs_moebius_le_one)).trans (abs_le.mpr ⟨by linarith [ŀ (x / n)], by linarith [Ł (x / n)]⟩)
      exact le_trans (𝓗 _ _) (le_trans (𝒥 h_bound) (by norm_num))
    have h_sum_floor : ∑ n ∈ 𝒠 1 ⌊x⌋₊, (μ n : ℝ) * ⌊x / (n : ℝ)⌋ = 1 := by
      convert sum_mobius_floor x hx using 1
    cases abs_cases (x * ∑ n ∈ 𝒠 1 ⌊x / (K : ℝ) ⌋₊, (μ n : ℝ) / n - 1) <;> cases abs_cases (∑ n ∈ 𝒬 ⌊x / (K : ℝ) ⌋₊ ⌊x⌋₊, (μ n : ℝ) * ⌊x / (n : ℝ) ⌋) <;> linarith [abs_le.mp h_bound, 𝓃 (show 0 ≤ x / (K : ℝ) by positivity), 𝒷 (x / (K : ℝ))]



theorem mu_pnt_alt : (fun x : ℝ ↦ ∑ n ∈ range ⌊x⌋₊, (μ n : ℝ) / n) =o[atTop] fun _ ↦ (1 : ℝ) := by
  rw [Asymptotics.isLittleO_iff_tendsto'] <;> norm_num
  have h_sum_zero : 𝓡 (fun x : ℝ => ∑ n ∈ 𝒠 1 ⌊x⌋₊, (μ n : ℝ) / n) 𝔁 (nhds 0) := by
    set S : ℝ → ℝ := fun y => ∑ n ∈ 𝒠 1 ⌊y⌋₊, (μ n : ℝ) / n
    have h_bound : ∀ K : ℕ, 0 < K → ∀ x : ℝ, 1 ≤ x → |S (x / K)| ≤ 1 / K + 1 / x + |∑ n ∈ 𝒬 ⌊x / K⌋₊ ⌊x⌋₊, (μ n : ℝ) * (⌊x / (n : ℝ)⌋ : ℝ)| / x := by
      intros K hK x hx
      have h_approx : |x * S (x / K) - 1| ≤ x / K + |∑ n ∈ 𝒬 ⌊x / K⌋₊ ⌊x⌋₊, (μ n : ℝ) * (⌊x / (n : ℝ)⌋ : ℝ)| := by
        convert sum_mobius_div_approx x K hK hx using 1
      rw [abs_le] at *
      ring_nf at *
      constructor <;> nlinarith [inv_pos.2 (by positivity : 0 < x), mul_inv_cancel₀ (by positivity : x ≠ 0), abs_nonneg (∑ n ∈ 𝒬 ⌊ (K : ℝ) ⁻¹ * x⌋₊ ⌊x⌋₊, (μ n : ℝ) * ⌊x * (n : ℝ) ⁻¹⌋)]
    have h_tail_zero : ∀ K : ℕ, 0 < K → 𝓡 (fun x : ℝ => |∑ n ∈ 𝒬 ⌊x / K⌋₊ ⌊x⌋₊, (μ n : ℝ) * (⌊x / (n : ℝ)⌋ : ℝ)| / x) 𝔁 (nhds 0) := by
      intro K hK
      have h_tail_zero : 𝓡 (fun x : ℝ => |∑ n ∈ 𝒬 ⌊x / K⌋₊ ⌊x⌋₊, (μ n : ℝ) * (⌊x / (n : ℝ)⌋ : ℝ)| / x) 𝔁 (nhds 0) := by
        have := sum_mobius_floor_tail_isLittleO K hK
        rw [Asymptotics.isLittleO_iff_tendsto'] at this
        · simpa [abs_div] using this.abs.congr' (by filter_upwards [𝓌 0] with x hx using by rw [abs_div, abs_of_nonneg hx.le])
        · filter_upwards [𝓌 0] with x hx hx' using absurd hx' hx.ne'
      convert h_tail_zero using 1
    have h_eps : ∀ ϵ > 0, ∃ Y : ℝ, ∀ y ≥ Y, |S y| < ϵ := by
      intros ϵ hϵ_pos
      obtain ⟨K, hK_pos, hK⟩ : ∃ K : ℕ, 0 < K ∧ 1 / (K : ℝ) < ϵ / 3 := by
        exact ⟨⌊ϵ⁻¹ * 3⌋₊ + 1, 𝕚 _, by rw [div_lt_iff₀] <;> push_cast <;> nlinarith [𝒷 (ϵ⁻¹ * 3), mul_inv_cancel₀ hϵ_pos.ne']⟩
      obtain ⟨Y, hY⟩ : ∃ Y : ℝ, ∀ x ≥ Y, |S (x / K)| < ϵ := by
        have h_tail_zero : 𝓡 (fun x : ℝ => 1 / (K : ℝ) + 1 / x + |∑ n ∈ 𝒬 ⌊x / K⌋₊ ⌊x⌋₊, (μ n : ℝ) * (⌊x / (n : ℝ)⌋ : ℝ)| / x) 𝔁 (nhds (1 / (K : ℝ))) := by
          simpa using 𝓡.add (tendsto_const_nhds.add (tendsto_inv_atTop_zero)) (h_tail_zero K hK_pos)
        exact 𝔧.mp (h_tail_zero.eventually (gt_mem_nhds <| by linarith)) |> fun ⟨Y, hY⟩ ↦ ⟨Max.max Y 1, fun x hx ↦ lt_of_le_of_lt (h_bound K hK_pos x <| le_trans (le_max_right _ _) hx) <| hY x <| le_trans (le_max_left _ _) hx⟩
      use Y / K; intros y hy; specialize hY (y * K) (by nlinarith [show (K : ℝ) ≥ 1 by norm_cast, div_mul_cancel₀ Y (by positivity : (K : ℝ) ≠ 0)]) ; simp_all +decide [ne_of_gt]
    exact Metric.tendsto_atTop.mpr fun ε hε => by simpa using h_eps ε hε
  have h_sum_zero : 𝓡 (fun x : ℝ => ∑ n ∈ 𝒦 (⌊x⌋₊ + 1), (μ n : ℝ) / n) 𝔁 (nhds 0) := by
    convert h_sum_zero using 2 ; erw [𝔰 _ _] <;> norm_num [𝓴]
  simpa [𝔖] using h_sum_zero.sub (show 𝓡 (fun x : ℝ => (μ ⌊x⌋₊ : ℝ) / ⌊x⌋₊) 𝔁 (nhds 0) from tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ => by positivity) (fun x => by simpa using div_le_div_of_nonneg_right (show |(μ ⌊x⌋₊ : ℝ)| ≤ 1 from mod_cast by { unfold 𝒜; aesop }) <| 𝒩 _) <| tendsto_inv_atTop_zero.comp <| tendsto_natCast_atTop_atTop.comp <| tendsto_nat_floor_atTop)


end Erdos287Mobius
namespace Erdos287Mobius
open Filter Finset Asymptotics Erdos287MajorArcs
open scoped BigOperators Topology

theorem psi_four (hBV : EndpointBV) :
    ∃ M:ℝ, 0<M ∧ ∀ᶠ x:ℝ in atTop, |Chebyshev.psi x-x| ≤ M*x/𝒝 x^4 := by
  obtain ⟨B,hB,M,hM,x₀,hx₀,H⟩ := hBV 4 (by norm_num)
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_ge_atTop x₀,𝓐.eventually_ge_atTop 1,
    (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0:ℝ)<1/2)).bound (by norm_num : (0:ℝ)<1)] with x hx hL hsize
  have hxp : 0<x := by linarith
  have hLp : 0<𝒝 x := by linarith
  have hs : 𝒝 x^B ≤ x^(1/2:ℝ) := by
    simpa only [𝒧,abs_of_nonneg (𝒵 hLp.le _),
      abs_of_nonneg (𝒵 hxp.le _),one_mul] using hsize
  have hq : (1:ℝ) ≤ x^(1/2:ℝ)*𝒝 x^(-B) := by
    rw [𝒿 hLp.le,← div_eq_mul_inv]
    exact (one_le_div (𝒺 hLp _)).2 hs
  have hmem : 1 ∈ 𝒠 1 ⌊x^(1/2:ℝ)*𝒝 x^(-B)⌋₊ :=
    𝒡.mpr ⟨le_rfl,(𝓨 (by positivity)).2 (by simpa using hq)⟩
  have hbound := (𝔚 (fun j _ => 𝕈 (endpointError x j)) hmem).trans (H x hx)
  have hpsi : apWeight 𝒞 x 1 0 = Chebyshev.psi x := by
    simp only [apWeight,Nat.mod_one]
    rw [Chebyshev.psi_eq_sum_Icc,← 𝕼 (show 0≤⌊x⌋₊ by omega)]
    simp
  have hclass : |Chebyshev.psi x-x| ≤ (endpointError x 1:ℝ) := by
    have hh := 𝕤 (f:=fun i => if 𝓆 i 1 then
      (⟨|apWeight 𝒞 x 1 i-x/(1:ℕ).totient|,abs_nonneg _⟩:NNReal) else 0)
      (show 0∈𝒦 1 by decide)
    rw [if_pos (show 𝓆 0 1 by decide)] at hh
    have hraw : |apWeight 𝒞 x 1 0-x/(1:ℕ).totient| ≤ (endpointError x 1:ℝ) := 𝓱.mpr hh
    simpa only [𝖈,𝔔,div_one,hpsi] using hraw
  exact (hclass.trans hbound).trans_eq (by rw [𝒿 hLp.le,ĺ]; ring)

end Erdos287Mobius
namespace Erdos287Mobius
open Filter Finset Asymptotics Erdos287ShortArithmetic Erdos287MajorArcs
open scoped BigOperators Topology

theorem v_zero_limit (hBV : EndpointBV) : Tendsto v₀ atTop (𝓝 0) := by
  let : WeakPrimeNumberTheorem := ⟨psi_error hBV⟩
  have H := (isLittleO_one_iff _).1 mu_pnt_alt
  have T := H.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
  apply T.congr
  intro n
  have hI : 𝒦 (n+1) = insert 0 (𝒠 1 n) := by
    ext k; simp only [mem_range,mem_insert,mem_Icc]; omega
  change (∑ k ∈ 𝒦 ⌊((n+1:ℕ):ℝ)⌋₊,(𝒜 k:ℝ)/k) = v₀ n
  rw [𝓢,hI,𝓠 (by simp)]
  simp [v₀,v]

end Erdos287Mobius
namespace Erdos287FloorConvolution
open Filter Finset
open scoped BigOperators Topology

private lemma swap_div (n : ℕ) {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    a≤n/b ↔ b≤n/a := by rw [𝒾 hb,𝒾 ha,mul_comm]

private def blockSet (n j : ℕ) := (Icc 1 n).filter (fun d => Nat.log 2 (n/d) = j)

private def U (u:ℕ→ℝ) (n:ℕ) := ∑ d ∈ Icc 1 n,u d

private lemma range_quotient {n k : ℕ} (hk : 0<k) (u : ℕ→ℝ) :
    (∑ d ∈ (Icc 1 n).filter (fun d=>n/d=k),u d) = U u (n/k)-U u (n/(k+1)) := by
  let s := Icc 1 (n/k)
  let t := n/(k+1)
  have ht : t ≤ n/k := 𝕪 (𝕢 k) hk
  have hlo : s.filter (fun d => d≤t) = Icc 1 t := by
    ext d; simp only [s,mem_filter,mem_Icc]; omega
  have hhi : s.filter (fun d => ¬d≤t) = (Icc 1 n).filter (fun d=>n/d=k) := by
    ext d
    simp only [s,mem_filter,mem_Icc]
    by_cases hd : 0<d
    · have h₁ := swap_div n hd hk
      have h₂ := swap_div n hd (𝕚 k)
      have hdN : n/k≤n := 𝔄 _ _
      change d ≤ n/(k+1) ↔ k+1 ≤ n/d at h₂
      dsimp [t]
      omega
    · omega
  have H := 𝓳 (s:=s) (fun d=>d≤t) u
  rw [hlo,hhi] at H
  exact eq_sub_of_add_eq' H

private noncomputable def block (u E : ℕ→ℝ) (n j : ℕ) :=
  ∑ d ∈ blockSet n j, u d*E (n/d)

private lemma block_fixed (u E : ℕ→ℝ) (hU:Tendsto (U u) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n => block u E n j) atTop (𝓝 0) := by
  let K := Ico (2^j) (2^(j+1))
  have hform (n : ℕ) : block u E n j =
      ∑ k ∈ K,E k*(U u (n/k)-U u (n/(k+1))) := by
    have H (k : ℕ) (hk:k∈K) := range_quotient (n:=n) (show 0<k by
      have := (𝓈.mp hk).1; exact (by positivity : 0<2^j).trans_le this) u
    rw [block,blockSet,𝒼]
    calc
      _ = ∑ d ∈ Icc 1 n, ∑ k ∈ K, if n/d=k then E k*u d else 0 := by
        apply 𝒣 rfl
        intro d hd
        have hd' := 𝒡.mp hd
        have hq : 0<n/d := (𝒾 hd'.1).2 (by simpa using hd'.2)
        have hkq : n/d∈K ↔ Nat.log 2 (n/d)=j := by
          simp only [K,𝓈]
          rw [← č (by decide : 1<2) hq.ne',← Nat.log_lt_iff_lt_pow (by decide : 1<2) hq.ne']
          omega
        rw [𝕯]
        by_cases hh : Nat.log 2 (n/d)=j <;> simp [hkq,hh,mul_comm]
      _ = _ := by
        rw [𝓣]
        apply 𝒣 rfl
        intro k hk
        rw [← H k hk,𝒯,𝒼]
  have hD (k:ℕ) (hk:0<k) : Tendsto (fun n:ℕ=>n/k) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (m*k)] with n hn
    exact (𝒾 hk).2 hn
  have hsum : Tendsto (fun n:ℕ=> ∑ k ∈ K,E k*(U u (n/k)-U u (n/(k+1))))
      atTop (𝓝 (∑ k ∈ K,E k*(0-0))) := by
    apply tendsto_finsetSum
    intro k hk
    have hk0 := (by positivity : 0<2^j).trans_le (𝓈.mp hk).1
    exact ((hU.comp (hD k hk0)).sub (hU.comp (hD (k+1) (𝕚 k)))).const_mul _
  simpa only [hform,sub_self,mul_zero,Finset.sum_const_zero] using hsum

private lemma block_mass {n j : ℕ} :
    (∑ d ∈ blockSet n j,1/(d:ℝ)) ≤ 2 := by
  by_cases hn : n=0
  · subst n; simp [blockSet]
  have hnR : (0:ℝ)<n := by exact_mod_cast 𝒲 hn
  have hpow : 0<(2:ℕ)^j := by positivity
  have hb (d:ℕ) (hd:d∈blockSet n j) : d≤n/2^j ∧ n < 2^(j+1)*d := by
    obtain ⟨hd,hj⟩ := 𝒤.mp hd
    obtain ⟨hd1,hdn⟩ := 𝒡.mp hd
    have hq : 0<n/d := (𝒾 hd1).2 (by simpa using hdn)
    have h₁ := 𝔦 2 hq.ne'
    have h₂ := 𝕑 (by decide : 1<2) (n/d)
    rw [hj] at h₁ h₂
    exact ⟨(swap_div n hpow hd1).1 h₁,(Nat.div_lt_iff_lt_mul hd1).1 h₂⟩
  have hsub : blockSet n j ⊆ Icc 1 (n/2^j) := fun d hd =>
    𝒡.mpr ⟨(𝒡.mp (𝒤.mp hd).1).1,(hb d hd).1⟩
  have hcard : (blockSet n j).card * 2^j ≤ n := by
    apply (𝒾 hpow).1
    simpa [𝕅] using 𝔾 hsub
  calc
    _ ≤ ∑ _d ∈ blockSet n j, (2:ℝ)^(j+1)/n := by
      apply 𝒥
      intro d hd
      have hd0 := (𝒡.mp (𝒤.mp hd).1).1
      apply (div_le_div_iff₀ (by exact_mod_cast hd0 : 0<(d:ℝ)) hnR).2
      simpa only [one_mul] using (show (n:ℝ)≤(2:ℝ)^(j+1)*d by exact_mod_cast (hb d hd).2.le)
    _ = (blockSet n j).card * ((2:ℝ)^(j+1)/n) := by simp
    _ ≤ _ := by
      have hh : ((blockSet n j).card:ℝ)*2^j ≤ n := by exact_mod_cast hcard
      rw [← mul_div_assoc,pow_succ]
      apply (div_le_iff₀ hnR).2
      linarith

private lemma full_blocks (u E:ℕ→ℝ) (n:ℕ) :
    (∑ d ∈ Icc 1 n,u d * E (n/d)) = ∑' j:ℕ,block u E n j := by
  have hlog (d:ℕ) : Nat.log 2 (n/d)≤n := (Ņ _ _).trans (𝔄 _ _)
  rw [tsum_eq_sum (s:=𝒦 (n+1))]
  · simp only [block,blockSet,𝒼]
    rw [𝓣]
    apply 𝒣 rfl
    intro d hd
    simp [𝕯,𝒰.mpr (Ħ (hlog d))]
  · intro j hj
    have he : blockSet n j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro d hd
      have hh := (𝒤.mp hd).2
      exact hj (𝒰.mpr (by have := hlog d; omega))
    simp [block,he]

/-- A convergent harmonic-weighted sequence can be convolved against an
error that decays like the inverse square of the dyadic block index. -/
theorem floor_convolution_zero (u E:ℕ→ℝ) (B:ℝ)
    (hu:∀d:ℕ, |u d| ≤ 1/(d:ℝ)) (hU:Tendsto (fun n=>∑ d ∈ Icc 1 n,u d) atTop (𝓝 0))
    (hE:∀j k:ℕ, 2^j≤k → |E k| ≤ B/((j:ℝ)+1)^2) :
    Tendsto (fun n:ℕ => ∑ d ∈ Icc 1 n,u d*E (n/d)) atTop (𝓝 0) := by
  have hB : 0≤B := by simpa using (abs_nonneg (E 1)).trans (hE 0 1 (by decide))
  have hs : Summable (fun j:ℕ => 2*(B/((j:ℝ)+1)^2)) := by
    have H := (summable_nat_add_iff 1).2 (𝖁.mpr (by norm_num : 1<2))
    simpa [div_eq_mul_inv,mul_assoc] using (H.mul_left B).mul_left 2
  have H := tendsto_tsum_of_dominated_convergence (f:=fun n j:ℕ => block u E n j)
    (g:=fun _:ℕ => (0:ℝ)) hs (fun j=>block_fixed u E hU j) (by
      apply Eventually.of_forall
      intro n j
      rw [𝒧]
      calc
        _ ≤ _ := 𝓗 _ _
        _ ≤ ∑ d ∈ blockSet n j,(1/(d:ℝ))*(B/((j:ℝ)+1)^2) := by
          apply 𝒥
          intro d hd
          obtain ⟨hm,hj⟩ := 𝒤.mp hd
          have hd' := 𝒡.mp hm
          have hq : 0<n/d := (𝒾 hd'.1).2 (by simpa using hd'.2)
          have hh := 𝔦 2 hq.ne'
          rw [hj] at hh
          rw [abs_mul]
          exact mul_le_mul (hu d) (hE j (n/d) hh) (abs_nonneg _) (by positivity)
        _ = _ := (𝓅 ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right block_mass (by positivity))
  simpa only [← full_blocks,tsum_zero] using H

end Erdos287FloorConvolution
namespace Erdos287FloorConvolution
open Filter Finset
open scoped BigOperators Topology

def dyadicWeight (n : ℕ) : ℝ := (Nat.log 2 n:ℝ)+1

private lemma invlog_summable : Summable (fun n:ℕ => (1/(n:ℝ))*(1/(dyadicWeight n)^2)) := by
  let s (n j:ℕ) := (𝒦 n).filter (fun k=>Nat.log 2 k=j)
  have mass (n j:ℕ) : (∑ k ∈ s n j,1/(k:ℝ)) ≤ 2 := by
    have H (k:ℕ) (hk:k∈s n j) : 1/(k:ℝ) ≤ 1/(2:ℝ)^j := by
      by_cases hz : k=0
      · subst k; simp
      have hh := 𝔦 2 hz
      rw [(𝒤.mp hk).2] at hh
      gcongr
      exact_mod_cast hh
    have hsub : s n j ⊆ 𝒦 (2^(j+1)) := by
      intro k hk
      have hh := 𝕑 (by decide : 1<2) k
      rw [(𝒤.mp hk).2] at hh
      exact 𝒰.mpr hh
    calc
      _ ≤ ∑ _k ∈ s n j,1/(2:ℝ)^j := 𝒥 H
      _ = ((s n j).card:ℝ)/(2:ℝ)^j := by simp [div_eq_mul_inv]
      _ ≤ (2:ℝ)^(j+1)/(2:ℝ)^j := by
        gcongr
        exact_mod_cast (𝔾 hsub |>.trans_eq (Ę _))
      _ = 2 := by rw [pow_succ]; field_simp
  have hs : Summable (fun j:ℕ=>2*(1/((j:ℝ)+1)^2)) := by
    simpa using ((summable_nat_add_iff 1).2 (𝖁.mpr (by decide : 1<2))).mul_left 2
  apply summable_of_sum_range_le (c:=∑'j:ℕ,2*(1/((j:ℝ)+1)^2)) (fun k=>by unfold dyadicWeight; positivity)
  intro n
  calc
    _ = ∑ j ∈ 𝒦 (n+1), (∑ k ∈ s n j,1/(k:ℝ))*(1/((j:ℝ)+1)^2) := by
      simp only [s,𝒼,𝓅]
      rw [𝓣]
      apply 𝒣 rfl
      intro k hk
      have hr : Nat.log 2 k∈𝒦 (n+1) := 𝒰.mpr
        ((Ņ _ _).trans_lt (by have := 𝒰.mp hk; omega))
      simp only [ite_mul,zero_mul,𝕯,if_pos hr,dyadicWeight]
    _ ≤ ∑ j ∈ 𝒦 (n+1),2*(1/((j:ℝ)+1)^2) := 𝒥 (fun j _=>mul_le_mul_of_nonneg_right (mass n j) (by positivity))
    _ ≤ _ := hs.sum_le_tsum _ (fun j _=>by positivity)

def partialSum (a:ℕ→ℝ) (N:ℕ) := ∑ m ∈ Icc 1 N,a m
private def K (a:ℕ→ℝ) (m:ℕ) := partialSum a m / ((m:ℝ)*(m+1))

private lemma abel_harmonic (a:ℕ→ℝ) (N:ℕ) :
    (∑ m ∈ Icc 1 N,a m / m) = partialSum a N / ((N:ℝ)+1) + ∑ m ∈ Icc 1 N,K a m := by
  induction N with
  | zero => simp [partialSum]
  | succ n ih =>
    have hI : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext k; simp only [mem_Icc,mem_insert]; omega
    have hn : n+1∉Icc 1 n := by simp
    have hS : partialSum a (n+1) = a (n+1)+partialSum a n := by unfold partialSum; rw [hI,𝓠 hn]
    rw [hI,𝓠 hn,𝓠 hn,ih,K,hS,Nat.cast_succ]
    field_simp [show (n:ℝ)+1≠0 by positivity,show (n:ℝ)+1+1≠0 by positivity]
    ring

set_option maxHeartbeats 1400000 in
/-- A fourth-power dyadic estimate for an ordinary partial sum gives a
second-power tail for the harmonic sum. -/
theorem harmonic_error {a:ℕ→ℝ} {B:ℝ} (hB:0≤B)
    (H:∀n:ℕ, |partialSum a n| ≤ B*(n:ℝ)/(dyadicWeight n)^4) :
    ∃ C W : ℝ, ∀ j n:ℕ, 2^j≤n →
       |(∑ k∈Icc 1 n,a k / k)-C| ≤ W/((j:ℝ)+1)^2 := by
  have hL (n:ℕ) : 1≤dyadicWeight n := by unfold dyadicWeight; linarith [𝒩 (α:=ℝ) (Nat.log 2 n)]
  have hLp (n:ℕ) : 0<dyadicWeight n := lt_of_lt_of_le zero_lt_one (hL n)
  have hm : Summable (fun n:ℕ => |K a n| *(dyadicWeight n)^2) := by
    apply Summable.of_nonneg_of_le (fun _=>by positivity) _ (invlog_summable.mul_left B)
    intro n
    by_cases hz:n=0
    · subst n; simp [K,partialSum]
    have hn : 0<(n:ℝ) := by exact_mod_cast 𝒲 hz
    rw [K,abs_div,abs_of_nonneg (by positivity : 0≤(n:ℝ)*(n+1))]
    calc
      _ ≤ ((B*(n:ℝ)/(dyadicWeight n)^4)/((n:ℝ)*(n+1)))*(dyadicWeight n)^2 := by gcongr; exact H n
      _ = B*((1/((n:ℝ)+1))*(1/(dyadicWeight n)^2)) := by field_simp [hn.ne',(hLp n).ne']
      _ ≤ _ := by gcongr; linarith
  have ha : Summable (fun n:ℕ=> |K a n|) := Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun n=>
    le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (hL n))) hm
  let T := ∑' k:ℕ, |K a k| *(dyadicWeight k)^2
  refine ⟨∑' k:ℕ,K a k,B+T,?_⟩
  intro j n hj
  have hnl : 0<n := (by positivity : 0<(2:ℕ)^j).trans_le hj
  have hnR : 0<(n:ℝ) := by exact_mod_cast hnl
  have hjL : (j:ℝ)+1 ≤ dyadicWeight n := by
    unfold dyadicWeight
    gcongr
    exact (č (by decide) hnl.ne').2 hj
  have hhead : |partialSum a n / ((n:ℝ)+1)| *((j:ℝ)+1)^2 ≤ B := by
    rw [abs_div,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
    calc
      _ ≤ ((B*(n:ℝ)/(dyadicWeight n)^4)/(n:ℝ))*(dyadicWeight n)^2 := by gcongr <;> first | exact H n | linarith
      _ = B/(dyadicWeight n)^2 := by field_simp [hnR.ne',(hLp n).ne']
      _ ≤ B := div_le_self hB (one_le_pow₀ (hL n))
  let t (i:ℕ) := K a (i+(n+1))
  have ht : Summable (fun i:ℕ=> |t i|) := (summable_nat_add_iff _).2 ha
  have hts : Summable (fun i:ℕ=> |t i| *((j:ℝ)+1)^2) := ht.mul_right _
  have hw : (∑' i:ℕ,|t i| *((j:ℝ)+1)^2) ≤ T := by
    have hsub := (summable_nat_add_iff (n+1)).2 hm
    refine (hts.tsum_le_tsum (fun i=>?_ ) hsub).trans ?_
    · have hmon : dyadicWeight n ≤ dyadicWeight (i+(n+1)) := by
        unfold dyadicWeight
        have hl : (Nat.log 2 n:ℝ) ≤ (Nat.log 2 (i+(n+1)):ℝ) := by
          exact_mod_cast (𝕱 (b:=2) (by omega : n ≤ i+(n+1)))
        linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hjL.trans hmon) 2) (abs_nonneg _)
    · have hsplit := hm.sum_add_tsum_nat_add (n+1)
      have hnon : 0 ≤ ∑ k ∈ 𝒦 (n+1), |K a k| * (dyadicWeight k)^2 := 𝒻 fun k _ => by positivity
      dsimp [T]
      linarith only [hsplit,hnon]
  have hab := tsum_of_norm_bounded (f:=t) ht.hasSum (fun i=>by simp [𝒧])
  rw [𝒧] at hab
  have htail : |∑' i:ℕ,t i| *((j:ℝ)+1)^2 ≤ T := by
    refine (mul_le_mul_of_nonneg_right hab (sq_nonneg _)).trans ?_
    rwa [tsum_mul_right] at hw
  have hs : Summable (K a) := ha.of_norm
  have split := hs.sum_add_tsum_nat_add (n+1)
  have hI : (𝒦 (n+1)) = insert 0 (Icc 1 n) := by
    ext k; simp only [mem_range,mem_insert,mem_Icc]; omega
  rw [hI,𝓠 (by simp),show K a 0=0 by simp [K],zero_add] at split
  change _+(∑' i:ℕ,t i) = _ at split
  rw [abel_harmonic,← split]
  apply (le_div_iff₀ (by positivity)).2
  rw [show partialSum a n / ((n:ℝ)+1)+(∑ m∈Icc 1 n,K a m)-((∑ m∈Icc 1 n,K a m)+(∑' i:ℕ,t i)) =
    partialSum a n / ((n:ℝ)+1)-(∑' i:ℕ,t i) by ring]
  exact ((mul_le_mul_of_nonneg_right (abs_sub _ _) (sq_nonneg _)).trans
    (by rw [add_mul]; exact add_le_add hhead htail))

end Erdos287FloorConvolution
namespace Erdos287Mobius
open Filter Finset Asymptotics Erdos287MajorArcs Erdos287FloorConvolution Erdos287ShortArithmetic
open scoped BigOperators Topology

private def a (n:ℕ) : ℝ := 𝒞 n-1

private lemma a_partial (n:ℕ) : partialSum a n = Chebyshev.psi n-n := by
  have he : 𝒠 0 n = insert 0 (𝒠 1 n) := by
    ext k; simp only [mem_Icc,mem_insert]; omega
  rw [partialSum,Chebyshev.psi_eq_sum_Icc,𝓢,he,𝓠 (by simp)]
  simp [a,𝓀,𝕅]

private lemma input_dyadic (hBV : EndpointBV) :
    ∃ B:ℝ, 0≤B ∧ ∀ n:ℕ, |partialSum a n| ≤ B*(n:ℝ)/(dyadicWeight n)^4 := by
  obtain ⟨M,hM,H⟩ := psi_four hBV
  have hN := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually H
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hN.and (eventually_ge_atTop (2:ℕ)))
  let T := ∑ m ∈ 𝒦 N,|partialSum a m| *(dyadicWeight m)^4
  let c := 2/𝒝 2
  have hc : 0<c := by dsimp [c]; positivity
  have hT : 0≤T := 𝒻 fun _ _=>by positivity
  refine ⟨T+M*c^4,by positivity,?_⟩
  intro n
  have hL : 0<dyadicWeight n := by unfold dyadicWeight; positivity
  apply (le_div_iff₀ (pow_pos hL 4)).2
  by_cases hn : N≤n
  · obtain ⟨hψ,h2⟩ := hN n hn
    have hx : (2:ℝ)≤n := by exact_mod_cast h2
    have hl : 0<𝒝 (n:ℝ) := 𝓦 (by linarith)
    have hlog2 : 0<𝒝 2 := 𝓦 (by norm_num)
    have hln : 𝒝 2 ≤ 𝒝 (n:ℝ) := 𝓋 (by norm_num) hx
    have hpow : (2:ℝ)^Nat.log 2 n ≤ n := by
      exact_mod_cast 𝔦 2 (show n≠0 by omega)
    have hbound := 𝓋 (by positivity) hpow
    rw [𝕂] at hbound
    have hweight : dyadicWeight n≤c*𝒝 n := by
      rw [show c*𝒝 n = (2*𝒝 n)/𝒝 2 by dsimp [c]; ring]
      apply (le_div_iff₀ hlog2).2
      unfold dyadicWeight
      nlinarith only [hbound,hln]
    rw [a_partial]
    calc
      _ ≤ (M*(n:ℝ)/𝒝 n^4)*(c*𝒝 n)^4 := mul_le_mul hψ
        (pow_le_pow_left₀ hL.le hweight 4) (by positivity) (by positivity)
      _ = M*c^4*n := by field_simp [hl.ne']
      _ ≤ _ := by gcongr; linarith
  · by_cases hz : n=0
    · subst n; simp [partialSum]
    have hn1 : (1:ℝ)≤n := by exact_mod_cast 𝒲 hz
    have hs : |partialSum a n| *(dyadicWeight n)^4 ≤ T := 𝔚 (f:=fun m:ℕ => |partialSum a m| *(dyadicWeight m)^4)
        (fun m _=>by positivity) (𝒰.mpr (Nat.lt_of_not_ge hn) : n∈𝒦 N)
    refine hs.trans ?_
    calc
      T ≤ T*(n:ℝ) := le_mul_of_one_le_right hT hn1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hM.le (by positivity))) (𝒩 _)

theorem mangoldt_harmonic_error (hBV : EndpointBV) :
    ∃ C W:ℝ, ∀ j n:ℕ, 2^j≤n →
     |(∑ k∈Icc 1 n,(𝒞 k-1)/(k:ℝ))-C| ≤ W/((j:ℝ)+1)^2 := by
  obtain ⟨B,hB,H⟩ := input_dyadic hBV
  exact harmonic_error hB H

end Erdos287Mobius
namespace Erdos287Mobius
open Filter Finset ArithmeticFunction Erdos287ShortArithmetic Erdos287FloorConvolution Erdos287MajorArcs
open scoped BigOperators Topology

private def harmonicize (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n=> f n/n,by simp⟩

private lemma harmonic_mul (f h : ArithmeticFunction ℝ) :
    harmonicize (f*h) = harmonicize f * harmonicize h := by
  ext n
  change (f*h) n / n = _
  rw [𝓒,div_eq_mul_inv,𝓅,𝓒]
  apply 𝒣 rfl
  intro t ht
  have hh : (t.1:ℝ)*(t.2:ℝ) = n := by exact_mod_cast (𝒴.mp ht).1
  change (f t.1*h t.2)*(n:ℝ)⁻¹ = (f t.1/t.1)*(h t.2/t.2)
  rw [← hh]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private lemma finite_harmonic_convolution (f h : ArithmeticFunction ℝ) (n:ℕ) :
    (∑ k ∈ Icc 1 n,(f*h) k/k) =
      ∑ d ∈ Icc 1 n,(f d/d)*∑ k ∈ Icc 1 (n/d),h k/k := by
  have hi (m:ℕ) : 𝒬 0 m = Icc 1 m := by ext k; simp [Nat.lt_iff_add_one_le]
  have H := sum_Ioc_mul_eq_sum_sum (harmonicize f) (harmonicize h) n
  simp_rw [← harmonic_mul,hi] at H
  exact H

private lemma weighted_log_identity (n:ℕ) (hn:1≤n) :
    (∑ d ∈ Icc 1 n, v d*∑ k ∈ Icc 1 (n/d), (𝒞 k-1)/(k:ℝ))
      = v₁ n-1 := by
  let m := (𝒜 : ArithmeticFunction ℝ)
  let z := (𝒪 : ArithmeticFunction ℝ)
  let h := 𝒞-z
  have hm : m*h = -mu_log-1 := by
    change (𝒜 : ArithmeticFunction ℝ) *
      (𝒞-(𝒪 : ArithmeticFunction ℝ)) = _
    rw [mul_sub,coe_moebius_mul_coe_zeta,mu_log_eq_mu_mul_neg_lambda,mul_neg,neg_neg]
  have hsum : (∑ k∈Icc 1 n,(1:ArithmeticFunction ℝ) k/k)=1 := by
    rw [Finset.sum_eq_single 1]
    · simp [one_apply]
    · intro k hk hk1; simp [one_apply,hk1]
    · intro hnot; exact (hnot (𝒡.mpr ⟨le_rfl,hn⟩)).elim
  have hmu (k:ℕ) : (-mu_log:ArithmeticFunction ℝ) k/k = -v k * 𝒝 k := by
    simp [𝕗,mu_log_apply,v,Ĵ]
    ring
  calc
    _ = ∑ d ∈ Icc 1 n,(m d/d)*∑ k ∈ Icc 1 (n/d),h k/k := by
      apply 𝒣 rfl
      intro d hd
      congr 1
      apply 𝒣 rfl
      intro k hk
      have hk0 : k≠0 := Ă (𝒡.mp hk).1
      change (𝒞 k-1)/(k:ℝ) =
        (𝒞 k-(𝒪 : ArithmeticFunction ℝ) k)/k
      simp [Ĭ,hk0]
    _ = ∑ k ∈ Icc 1 n,(m*h) k/k := (finite_harmonic_convolution m h n).symm
    _ = _ := by
      rw [hm]
      change (∑ k ∈ Icc 1 n, ((-mu_log:ArithmeticFunction ℝ) k - (1:ArithmeticFunction ℝ) k)/k) = _
      simp only [sub_div,hmu,𝓀,hsum,v₁]

/-- The logarithmically weighted Möbius harmonic sum tends to one.
The only analytic input is the ordinary endpoint Bombieri–Vinogradov theorem. -/
theorem v_one_limit (hBV : EndpointBV) : Tendsto v₁ atTop (𝓝 1) := by
  obtain ⟨C,W,H⟩ := mangoldt_harmonic_error hBV
  let E (n:ℕ) := (∑ k∈Icc 1 n,(𝒞 k-1)/(k:ℝ))-C
  have hu (d:ℕ) : |v d| ≤ 1/(d:ℝ) := by
    rw [v,abs_div,abs_of_nonneg (show 0≤(d:ℝ) from 𝒩 _)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (𝒹 (n:=d))) (𝒩 _)
  have hz := v_zero_limit hBV
  have hc := floor_convolution_zero v E W hu hz H
  have comb := ((hz.mul_const C).add hc).const_add 1
  simp only [zero_mul,add_zero] at comb
  apply comb.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have h := weighted_log_identity n hn
  change 1 + ((∑ d ∈ Icc 1 n,v d)*C + ∑ d ∈ Icc 1 n,v d*E (n/d)) = v₁ n
  simp only [E,mul_sub,𝓀,← 𝓅]
  linarith only [h]

end Erdos287Mobius
namespace Erdos287ShortDivisors
open Filter Erdos287MajorArcs
open scoped Topology

/-- The normalized short-divisor sum tends to the twin-prime constant. -/
theorem short_limit_of_bv (hBV : EndpointBV) :
    Tendsto (fun N : ℕ => shortSum N / N) atTop (𝓝 ErdosSeriesLimit.twinPrimeConstant) :=
  Erdos287ShortArithmetic.short_limit
    (Erdos287SquareDivisors.squarefree_prime_distribution_of_bv hBV)
    (Erdos287Mobius.v_zero_limit hBV) (Erdos287Mobius.v_one_limit hBV)

end Erdos287ShortDivisors
namespace Erdos287ShortDivisors
open Filter
open scoped Topology

theorem short_divisor_limit :
    Tendsto (fun N : ℕ => shortSum N / N) atTop (𝓝 ErdosSeriesLimit.twinPrimeConstant) :=
  short_limit_of_bv OAI.LargePrimeGaps.bombieriVinogradov

end Erdos287ShortDivisors
end

theorem OMA.solution : OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H2_R1.H2 :=
  (Erdos287ShortDivisors.registered_bounds Erdos287ShortDivisors.short_divisor_limit).2.2
