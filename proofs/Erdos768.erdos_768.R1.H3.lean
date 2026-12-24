import OMAReductions.R_Erdos768_erdos_768_R1
import Mathlib
open ArithmeticFunction renaming moebius → 𝒺,coe_mul_zeta_apply → 𝕃,cardFactors_mul → 𝕎,zeta → 𝕬
open Filter renaming Tendsto → 𝒝,atTop → 𝒞,eventually_gt_atTop → 𝒡,eventually_atTop → 𝒵,tendsto_atTop_atTop → 𝓆,eventually_ge_atTop → 𝓌,map → 𝓥,tendsto_id → 𝕉,tendsto_atTop_mono' → 𝖁,atBot → 𝖉,tendsto_congr' → 𝖑,eventually_and → 𝖒,map_mono → ę
open Filter.Tendsto renaming add → 𝒿,const_mul_atTop → 𝓁,mul → 𝓛,log → 𝓢,div_atTop → 𝓹,congr' → 𝔚,congr → 𝕍,sub → ĳ,sqrt → Ĵ,neg → ĵ,mul_const → Ķ,eventually_ge_atTop → ķ,div_const → ĸ,comp → Ĺ,atTop_mul_neg → ĺ
open Finset renaming mem_filter → 𝒢,Icc → 𝒥,mem_Icc → 𝒭,filter → 𝒳,mem_range → 𝒴,sum_le_sum → 𝓂,sum_congr → 𝓍,mem_Ico → 𝓏,card_le_card → 𝓑,range → 𝓓,prod_ne_zero_iff → 𝓠,mul_sum → 𝓣,image → 𝓪,ext_iff → 𝓯,prod_le_prod' → 𝓰,prod_congr → 𝓳,sum_le_sum_of_subset_of_nonneg → 𝓵,mem_union_right → 𝓸,max_eq_sup_coe → 𝓺,prod_nonneg → 𝔈,max'_mem → 𝔊,sum_eq_single → 𝔐,card_filter_add_card_filter_not → 𝔑,mem_image → 𝔒,induction → 𝔓,card_mono → 𝔔,mem_insert_of_mem → 𝔘,prod_pos → 𝔙,prod_mul_distrib → 𝔞,prod_eq_zero_iff → 𝔟,biUnion → 𝔤,subset_iff → 𝔥,prod_image → 𝔦,card_biUnion_le → 𝔩,Ico → 𝔯,sum_image → 𝔰,le_sup → 𝔱,max' → 𝔲,disjoint_left → 𝔴,mem_sort → 𝔸,le_max' → 𝕀,card_image_of_injOn → 𝕂,sum_sigma' → 𝕆,sum_nonneg → 𝕇,sum_filter → 𝕈,mem_sdiff → 𝕓,image_subset_iff → 𝕕,dvd_prod_of_mem → 𝕚,card_bij → 𝕝,card_filter_le → 𝕟,filter_subset → 𝕤,card_union_le → 𝕥,prod_le_prod → 𝕩,card_biUnion → 𝕪,prod_sdiff → 𝕲,card_image_of_injective → 𝕵,card → 𝕸,mem_univ → 𝕺,card_pos → 𝕻,Iic → 𝕾,sum_bij → 𝕿,mem_singleton_self → 𝖄,sup_le → 𝖅,exists_max_image → 𝖈,sum_range_succ' → 𝖌,mem_insert_self → 𝖍,max_of_nonempty → 𝖎,single_le_sum → 𝖖,mem_of_subset → 𝖗,card_image_le → 𝖘,card_product → 𝖝,card_eq_zero → 𝖞,sup → Ā,max → ā,sum_product → Ą,mem_biUnion → ą,length_sort → Ć,sort_nodup → đ,prod_union → Ē,mem_of_max → ē,card_range → Ĕ,sum_comm → ė,prod_sum → Ę,sup'_le → ĝ,sum_mul → Ğ,sum_ite → ğ,mem_coe → Ġ,le_sup' → ġ,sum_subset → Ň,sum_nbij' → ň
open Fintype renaming piFinset → 𝔄,card_fin → ņ
open Function renaming comp_apply → 𝓅,comp_def → 𝓱,comp → Ė
open List renaming toFinset → 𝔶,idxOf_lt_length_iff → 𝕔,length → 𝖟
open Nat renaming pos_of_ne_zero → 𝒦,prime_of_mem_primeFactors → 𝒩,Coprime → 𝒪,ne_of_gt → 𝒱,factorization → 𝒶,le_of_dvd → 𝒹,cast_nonneg → 𝒻,dvd_of_mem_primeFactors → 𝒼,Prime → 𝒽,pos_of_dvd_of_pos → 𝒾,pos_of_mem_primeFactors → 𝓃,div_le_self → 𝓄,cast_pos → 𝓉,divisors → 𝓐,factorization_eq_zero_of_not_dvd → 𝓘,factorization_le_iff_dvd → 𝓙,dvd_of_mem_divisors → 𝓡,div_mul_cancel → 𝓧,floor_le → 𝓬,one_le_iff_ne_zero → 𝓭,cast_le → 𝓲,gcd_dvd_right → 𝓷,div_dvd_of_dvd → 𝓻,factorization_prod_pow_eq_self → 𝓼,factorization_mul → 𝓽,prod_primeFactors_dvd → 𝓾,choose → 𝔃,pow_log_le_self → 𝔆,mul_div_cancel' → 𝔇,div_pos → 𝔉,squarefree_mul_iff → 𝔌,sub_ne_zero_of_lt → 𝔎,le_of_lt_succ → 𝔏,prime_dvd_prime_iff_eq → 𝔕,primeFactors → 𝔖,dvd_antisymm → 𝔗,prod_primeFactors_of_squarefree → 𝔡,dvd_iff_mod_eq_zero → 𝔧,dvd_div_iff_mul_dvd → 𝔨,le_trans → 𝔬,factorization_prod → 𝔭,factorization_gcd → 𝔳,mem_primeFactors → 𝔹,le_log_of_pow_le → 𝔺,ceil_lt_add_one → 𝕁,coprime_primes → 𝕄,exists_infinite_primes → 𝕊,coprime_iff_gcd_eq_one → 𝕌,pow_succ' → 𝕖,floor_pos → 𝕗,mod_eq_of_lt → 𝕜,dvd_div_of_mul_dvd → 𝕠,mod_add_div → 𝕡,primeFactors_mul → 𝕫,div_mul_le_self → 𝕮,dvd_trans → 𝕰,log_mono_right → 𝕳,le_floor → 𝕶,ceil_pos → 𝕷,dvd_prime_pow → 𝕹,gcd_dvd_left → 𝕼,le_ceil → 𝕽,factorization_eq_zero_iff → 𝖀,one_lt_cast → 𝖂,cast_div_le → 𝖃,div_eq_of_eq_mul_left → 𝖊,add_one_mul_choose_eq → 𝖋,find_spec → 𝖏,squarefree_pow_iff → 𝖚,mod_eq_zero_of_dvd → 𝖛,dvd_of_mod_eq_zero → 𝖜,factorization_pow → Ă,factorization_inj → ă,find → ć,log_pos → Ĉ,le_refl → ĉ,dvd_gcd → Ċ,cast_lt → ċ,primeFactors_pow → č,mul_div_mul_left → Ď,lt_floor_add_one → ď,choose_succ_succ → Đ,sub_pos_of_lt → ě,modEq_iff_dvd → Ĝ,floor → Ģ,ModEq → ģ,mem_divisors → ĥ,le_induction → Ħ,divisors_mul → ħ,cast_ne_zero → Ĩ,one_le_cast → ĩ,gcd_eq_left → Ī,succ → ī,one_le_pow → į,choose_pos → İ,cast_prod → Ĳ,gcd_comm → Ļ,div_self → ļ,cast_sub → Ľ
open Nat.Coprime renaming coprime_dvd_right → 𝓋,coprime_dvd_left → 𝓒,dvd_of_dvd_mul_right → 𝓨,prod_right → 𝓴,dvd_of_dvd_mul_left → 𝔢,symm → 𝔣,prod_left → 𝕐,mul_dvd_of_dvd_of_dvd → 𝕦,disjoint_primeFactors → 𝕧,gcd_mul → 𝖆,pow → 𝖕,pow_right → Ŀ,gcd_eq_one → ŀ
open Nat.Prime renaming dvd_iff_not_coprime → 𝓮,ne_zero → 𝔝,coprime_iff_not_dvd → 𝔮,two_le → 𝕅,pos → 𝕢,one_lt → 𝕯,not_dvd_mul → ł,factorization → Ń
open Real renaming log → 𝒜,sqrt → 𝒠,exp → 𝒣,log_pos → 𝒤,log_nonneg → 𝒧,tendsto_log_atTop → 𝒨,sqrt_pos → 𝒬,le_log_iff_exp_le → 𝒯,log_le_log → 𝒰,sqrt_nonneg → 𝒲,add_one_le_exp → 𝒷,continuous_mul_log → 𝒸,log_mul → 𝓀,exp_pos → 𝓇,lt_log_iff_exp_lt → 𝓈,exp_one_lt_d9 → 𝓊,exp_le_exp → 𝓎,log_exp → 𝓔,mul_self_sqrt → 𝓖,le_sqrt_of_sq_le → 𝓗,log_sqrt → 𝓚,sqrt_eq_rpow → 𝓜,log_div → 𝓦,rpow_def_of_pos → 𝓩,log_le_sub_one_of_pos → 𝓫,logb → 𝓶,exp_neg → 𝓿,exp_add → 𝔀,rpow_natCast → 𝔁,instPreorder → 𝔂,log_le_log_iff → 𝔅,log_two_gt_d9 → 𝔋,log_lt_log → 𝔍,rpow_mul → 𝔛,exp_nonneg → 𝔜,exp_log → 𝔪,rpow_le_rpow_of_exponent_le → 𝔫,log_rpow → 𝔵,instLE → 𝔷,exp_le_one_iff → 𝔾,log_pow → 𝔿,sqrt_le_sqrt → 𝕏,rpow_neg → 𝕑,rpow_add → 𝕒,logb_nonneg → 𝕘,log_natCast_nonneg → 𝕙,tendsto_pow_mul_exp_neg_atTop_nhds_zero → 𝕛,tendsto_exp_atTop → 𝕞,lt_sqrt_of_sq_lt → 𝕣,sqrt_mul → 𝕭,sqrt_div_self → 𝕱,sq_sqrt → 𝕴,differentiableAt_log → 𝖇,tendsto_sqrt_atTop → 𝖐,exp_sub → 𝖓,log_le_iff_le_exp → 𝖔,finset_prod_rpow → 𝖙,norm_of_nonneg → Č,rpow_le_rpow → ĕ,rpow_nonneg → Ě,one_le_exp → Ĥ,sqrt_div → Ĭ,mul_rpow → ĭ,log_inv → ı


-- Step Erdos768.erdos_768.R1.H3 of Erdős Problem 768: the upper bound A(x) <= x exp(-(c0 - eps) S(x)).
-- Adapted from github.com/ericlisg/erdos768-lean (commit e46ab245f1e5eb2d1f0b184874c4e32e02ad16c9), (c) Eric Li and the
-- contributors of that repository (proofs generated with Aristotle by Harmonic), Apache-2.0 licence. Ported from Lean 4.28.
-- The source formalises an unrefereed preprint (arXiv:2606.24872); the argument here is only that source, not new work.

section S0
open scoped Classical BigOperators
namespace Erdos768
def SylowDivisor (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d % p = 1
def Acal : Set ℕ := {n | SylowDivisor n}
noncomputable def Acount (x : ℝ) : ℕ :=
  ((𝒥 1 ⌊x⌋₊).filter SylowDivisor).card
noncomputable def c₀ : ℝ := 1 / (2 * 𝒠 (𝒜 2))
noncomputable def Sscale (x : ℝ) : ℝ := 𝒠 (𝒜 x) * 𝒜 (𝒜 x)
noncomputable def dk (k n : ℕ) : ℕ :=
  ((𝔄 (fun _ : Fin k => n.divisors)).filter
    (fun f => ∏ i, f i = n)).card
abbrev omegaCount (n : ℕ) : ℕ := n.primeFactors.card
abbrev tauCount (n : ℕ) : ℕ := n.divisors.card
abbrev rad (n : ℕ) : ℕ := n.primeFactors.prod id
def sr (r : ℕ) : ℕ := 1 + Nat.log 2 r
def hr (r : ℕ) : ℕ := sr r / 2
noncomputable def Ht (t : ℕ) : ℕ := ⌈𝒜 (t + 2) / (2 * 𝒜 2)⌉₊ + 3
end Erdos768
end S0

section S1
open scoped Classical BigOperators
open Finset

namespace Erdos768
set_option maxHeartbeats 4000000 in
theorem dk_sum_le (X : ℝ) (hX : 1 ≤ X) (k : ℕ) (hk : 1 ≤ k) :
    ∑ n ∈ 𝒥 1 ⌊X⌋₊, (dk k n : ℝ) ≤ X * (1 + 𝒜 X) ^ (k - 1) := by
  have h_bij : ∀ n ∈ 𝒥 1 ⌊X⌋₊, dk k n = 𝕸 (𝒳 (fun f : Fin k → ℕ => ∏ i, f i = n) (𝒥 (fun _ => 1) (fun _ => ⌊X⌋₊))) := by
    intro n hn;
    refine' 𝕝 ( fun f hf => fun i => f i ) _ _ _ <;> simp_all +decide [ 𝒢, 𝒭 ];
    · exact fun a ha₁ ha₂ => ⟨ fun i => 𝒾 ( ha₁ i |>.1 ) hn.1, fun i => 𝔬 ( 𝒹 hn.1 ( ha₁ i |>.1 ) ) hn.2 ⟩;
    · exact fun b hb₁ hb₂ hb₃ a => ⟨ hb₃ ▸ 𝕚 _ ( 𝕺 _ ), by linarith ⟩;
  have h_sum : ∑ n ∈ 𝒥 1 ⌊X⌋₊, dk k n = 𝕸 (𝒳 (fun f : Fin k → ℕ => 1 ≤ ∏ i, f i ∧ ∏ i, f i ≤ ⌊X⌋₊) (𝒥 (fun _ => 1) (fun _ => ⌊X⌋₊))) := by
    rw [ 𝓍 rfl h_bij, Finset.card_filter ];
    simp +decide only [card_filter];
    rw [ ė, 𝓍 rfl ] ; aesop;
  have h_bound : 𝕸 (𝒳 (fun f : Fin k → ℕ => 1 ≤ ∏ i, f i ∧ ∏ i, f i ≤ ⌊X⌋₊) (𝒥 (fun _ => 1) (fun _ => ⌊X⌋₊))) ≤ ∑ f ∈ 𝒥 (fun _ : Fin (k - 1) => 1) (fun _ => ⌊X⌋₊), ⌊X / (∏ i, f i)⌋₊ := by
    rcases k with ( _ | k ) <;> simp_all +decide [ Fin.prod_univ_succ ];
    refine' le_trans ( 𝓑 _ ) _;
    exact 𝔤 ( 𝒥 ( fun _ => 1 ) fun _ => ⌊X⌋₊ ) fun f => 𝓪 ( fun g => Fin.cons g f ) ( 𝒥 1 ⌊X / ∏ i, ( f i : ℝ ) ⌋₊ );
    · intro f hf; simp_all +decide ;
      refine' ⟨ Fin.tail f, _, f 0, _, _ ⟩ <;> simp_all +decide [ Fin.forall_fin_succ, Pi.le_def ];
      · exact ⟨ fun i => hf.1.1.2 i, fun i => hf.1.2.2 i ⟩;
      · rw [ Nat.le_floor_iff ( by positivity ), le_div_iff₀ ] <;> norm_cast;
        · exact le_trans ( mod_cast hf.2.2 ) ( 𝓬 ( by positivity ) );
        · exact 𝔙 fun i _ => hf.1.1.2 i;
    · refine' le_trans ( 𝔩 ) _;
      exact 𝓂 fun _ _ => 𝖘.trans ( by simp );
  have h_sum_bound : ∑ f ∈ 𝒥 (fun _ : Fin (k - 1) => 1) (fun _ => ⌊X⌋₊), (1 / (∏ i, f i) : ℝ) ≤ (1 + 𝒜 ⌊X⌋₊) ^ (k - 1) := by
    have h_sum_bound : ∀ N : ℕ, 1 ≤ N → ∑ f ∈ 𝒥 (fun _ : Fin (k - 1) => 1) (fun _ => N), (1 / (∏ i, f i) : ℝ) ≤ (∑ i ∈ 𝒥 1 N, (1 / (i : ℝ))) ^ (k - 1) := by
      intro N hN
      have h_sum_bound : ∑ f ∈ 𝒥 (fun _ : Fin (k - 1) => 1) (fun _ => N), (1 / (∏ i, f i) : ℝ) = ∏ i : Fin (k - 1), (∑ j ∈ 𝒥 1 N, (1 / (j : ℝ))) := by
        erw [ Ę ];
        refine' 𝕿 ( fun f hf => fun i _ => f i ) _ _ _ _ <;> simp +decide;
        · exact fun a ha₁ ha₂ i => ⟨ ha₁ i, ha₂ i ⟩;
        · simp +contextual [ funext_iff ];
        · exact fun b hb => ⟨ fun i => b i ( 𝕺 i ), ⟨ fun i => hb i |>.1, fun i => hb i |>.2 ⟩, rfl ⟩;
      aesop;
    have h_harmonic_bound : ∀ N : ℕ, 1 ≤ N → ∑ i ∈ 𝒥 1 N, (1 / (i : ℝ)) ≤ 1 + 𝒜 N := by
      intro N hN; induction' hN with N hN ih <;> norm_num [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ] at *;
      rw [ show ( N : ℝ ) + 1 = N * ( 1 + ( N : ℝ ) ⁻¹ ) by nlinarith only [ mul_inv_cancel₀ ( by positivity : ( N : ℝ ) ≠ 0 ) ], 𝓀 ( by positivity ) ( by positivity ) ];
      nlinarith [ inv_pos.mpr ( by positivity : 0 < ( N : ℝ ) * ( 1 + ( N : ℝ ) ⁻¹ ) ), mul_inv_cancel₀ ( by positivity : ( N : ℝ ) * ( 1 + ( N : ℝ ) ⁻¹ ) ≠ 0 ), ı ( 1 + ( N : ℝ ) ⁻¹ ), 𝓫 ( inv_pos.mpr ( by positivity : 0 < ( 1 + ( N : ℝ ) ⁻¹ ) ) ), mul_inv_cancel₀ ( by positivity : ( N : ℝ ) ≠ 0 ), mul_inv_cancel₀ ( by positivity : ( 1 + ( N : ℝ ) ⁻¹ ) ≠ 0 ) ];
    exact le_trans ( h_sum_bound _ <| 𝕗.mpr hX ) ( pow_le_pow_left₀ ( 𝕇 fun _ _ => by positivity ) ( h_harmonic_bound _ <| 𝕗.mpr hX ) _ );
  have h_final_bound : ∑ f ∈ 𝒥 (fun _ : Fin (k - 1) => 1) (fun _ => ⌊X⌋₊), ⌊X / (∏ i, f i)⌋₊ ≤ X * (1 + 𝒜 ⌊X⌋₊) ^ (k - 1) := by
    refine' le_trans _ ( mul_le_mul_of_nonneg_left h_sum_bound <| by positivity );
    norm_num [ 𝓣 _ _ _ ];
    exact 𝓂 fun _ _ => 𝓬 <| div_nonneg ( by positivity ) <| 𝔈 fun _ _ => 𝒻 _;
  refine le_trans ?_ ( h_final_bound.trans ?_ );
  · norm_cast ; aesop;
  · gcongr;
    · exact 𝓉.mpr ( 𝕗.mpr hX );
    · exact 𝓬 <| by positivity;
set_option maxHeartbeats 4000000 in
theorem dk_prime_pow (K p ν : ℕ) (hp : p.Prime) :
    dk K (p ^ ν) = 𝔃 (ν + K - 1) ν := by
  have h_bij : ((𝔄 (fun _ : Fin K => (p ^ ν).divisors)).filter (fun f => ∏ i, f i = p ^ ν)).card = ((𝕾 (fun _ : Fin K => ν)).filter (fun e => ∑ i, e i = ν)).card := by
    refine' 𝕝 ( fun f hf => fun i => 𝒶 ( f i ) p ) _ _ _;
    · simp +zetaDelta at *;
      intro a ha hprod; refine' ⟨ fun i => _, _ ⟩;
      · have := ha i; rw [ 𝕹 hp ] at this; aesop;
      · replace hprod := congr_arg ( fun x => x.factorization p ) hprod ; simp_all +decide [ 𝔝 ];
        rw [ ← hprod, 𝔭 ];
        · rw [ Finset.sum_apply' ];
        · intro i hi; specialize ha i; intro H; simp_all +decide [ Finset.prod_eq_zero hi ] ;
          aesop;
    · intro a₁ ha₁ a₂ ha₂ h; ext i; simp_all +decide [ funext_iff ] ;
      simp_all +decide [ ĥ, 𝕹 hp ];
      obtain ⟨ ⟨ k₁, hk₁, hk₁' ⟩, hk₁'' ⟩ := ha₁.1 i; obtain ⟨ ⟨ k₂, hk₂, hk₂' ⟩, hk₂'' ⟩ := ha₂.1 i; specialize h i; simp_all +decide [ Ă, hp.ne_zero ] ;
    · intro b hb; use fun i => p ^ b i; simp_all +decide [ Ă, Finset.prod_pow_eq_pow_sum ] ;
      exact fun i => ⟨ pow_dvd_pow _ ( hb.1 i ), fun h => absurd h hp.ne_zero ⟩;
  have h_stars_and_bars : ∀ K ν : ℕ, ((𝕾 (fun _ : Fin K => ν)).filter (fun e => ∑ i, e i = ν)).card = 𝔃 (ν + K - 1) ν := by
    intro K ν; induction' K with K ih generalizing ν <;> simp_all +decide [ Fin.sum_univ_succ ] ;
    · cases ν <;> simp +decide;
    · 
      have h_split : 𝒳 (fun e : Fin (K + 1) → ℕ => e 0 + ∑ i : Fin K, e (Fin.succ i) = ν) (𝕾 (fun _ => ν)) = 𝔤 (𝓓 (ν + 1)) (fun i => 𝓪 (fun e : Fin K → ℕ => Fin.cons i e) (𝒳 (fun e : Fin K → ℕ => ∑ i, e i = ν - i) (𝕾 (fun _ => ν - i)))) := by
        ext e; simp [ą, 𝔒];
        constructor <;> intro h;
        · use e 0, h.1 0, fun i => e i.succ;
          exact ⟨ ⟨ fun i => Nat.le_sub_of_add_le <| by linarith [ h.1 i.succ, 𝖖 ( fun a _ => Nat.zero_le ( e ( Fin.succ a ) ) ) ( 𝕺 i ) ], eq_tsub_of_add_eq <| by linarith ⟩, by ext i; cases i using Fin.inductionOn <;> rfl ⟩;
        · rcases h with ⟨ a, ha, b, hb, rfl ⟩ ; simp_all +decide;
          exact fun i => by cases i using Fin.inductionOn <;> [ exact ha; exact le_trans ( hb.1 _ ) ( Nat.sub_le _ _ ) ] ;
      rw [ h_split, 𝕪 ];
      · rw [ 𝓍 rfl fun i hi => 𝕵 _ <| fun x y hxy => by simpa [ Fin.ext_iff ] using hxy ] ; simp_all +decide [ add_comm ];
        exact Nat.recOn ν ( by norm_num ) fun n ih => by simp_all +decide [ 𝔃, add_comm, add_left_comm, 𝖌 ] ;
      · intro i hi j hj hij; simp_all +decide [ 𝔴 ] ;
        intro a x hx₁ hx₂ hx₃ y hy₁ hy₂ hy₃; contrapose! hij; aesop;
  exact h_bij.trans ( h_stars_and_bars K ν )
set_option maxHeartbeats 4000000 in
theorem dk_coprime_mul (K a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : 𝒪 a b) :
    dk K (a * b) = dk K a * dk K b := by
  unfold dk;
  rw [ ← 𝖝 ];
  refine' 𝕝 ( fun f hf => ( fun i => f i |> fun x => x.gcd a, fun i => f i |> fun x => x.gcd b ) ) _ _ _;
  · simp +zetaDelta at *;
    intro f hf hf'; have := hf; simp_all +decide ;
    have h_gcd_prod : (∏ i, Nat.gcd (f i) a) * (∏ i, Nat.gcd (f i) b) = a * b := by
      have h_gcd_prod : ∀ i, Nat.gcd (f i) a * Nat.gcd (f i) b = f i := by
        intro i; rw [ ← 𝖆 ] ;
        · exact Ī ( this i |>.1 );
        · assumption;
      rw [ ← 𝔞, 𝓳 rfl fun _ _ => h_gcd_prod _, hf' ];
    have h_gcd_prod_a : (∏ i, Nat.gcd (f i) a) ∣ a := by
      have h_gcd_prod_a : (∏ i, Nat.gcd (f i) a) ∣ a * b ∧ 𝒪 (∏ i, Nat.gcd (f i) a) b := by
        exact ⟨ h_gcd_prod ▸ dvd_mul_right _ _, 𝕐 fun i _ => 𝓒 ( 𝓷 _ _ ) h ⟩;
      exact h_gcd_prod_a.2.dvd_of_dvd_mul_right h_gcd_prod_a.1
    have h_gcd_prod_b : (∏ i, Nat.gcd (f i) b) ∣ b := by
      refine' 𝔢 _ _;
      exact a;
      · exact 𝕐 fun i _ => 𝓒 ( 𝓷 _ _ ) ( h.symm );
      · exact h_gcd_prod ▸ dvd_mul_left _ _;
    exact ⟨ ⟨ fun i => ⟨ 𝓷 _ _, hf i |>.1 ⟩, 𝔗 h_gcd_prod_a ( Nat.dvd_of_mul_dvd_mul_right ( by positivity ) <| h_gcd_prod ▸ Nat.mul_dvd_mul_left _ h_gcd_prod_b ) ⟩, ⟨ fun i => ⟨ 𝓷 _ _, hf i |>.2 ⟩, 𝔗 h_gcd_prod_b ( Nat.dvd_of_mul_dvd_mul_left ( by positivity ) <| h_gcd_prod ▸ Nat.mul_dvd_mul_right h_gcd_prod_a _ ) ⟩ ⟩;
  · simp +contextual [ funext_iff ];
    intro a₁ ha₁ ha₂ a₂ ha₃ ha₄ ha₅ ha₆ x; have := ha₁ x; have := ha₃ x; simp_all +decide ;
    have h_eq : a₁ x = Nat.gcd (a₁ x) a * Nat.gcd (a₁ x) b ∧ a₂ x = Nat.gcd (a₂ x) a * Nat.gcd (a₂ x) b := by
      have h_eq : ∀ {n : ℕ}, n ∣ a * b → n = Nat.gcd n a * Nat.gcd n b := by
        intros n hn; rw [ ← 𝖆 ] ;
        · rw [ Ī hn ];
        · assumption;
      exact ⟨ h_eq ( ha₁ x ), h_eq ( ha₃ x ) ⟩;
    grind;
  · simp +zetaDelta at *;
    intro a_1 b_1 ha_1 ha_2 hb_1 hb_2; use fun i => a_1 i * b_1 i; simp_all +decide ;
    refine' ⟨ ⟨ fun i => ⟨ mul_dvd_mul ( ha_1 i |>.1 ) ( hb_1 i |>.1 ), ha_1 i |>.2, hb_1 i |>.2 ⟩, _ ⟩, _, _ ⟩;
    · rw [ 𝔞, ha_2, hb_2 ];
    · ext i; simp +decide [ Ļ ] ;
      refine' 𝔗 _ _;
      · refine' 𝓨 _ ( 𝓷 _ _ );
        exact 𝓒 ( 𝕼 _ _ ) ( h.coprime_dvd_right ( hb_1 i |>.1 ) );
      · exact Ċ ( ha_1 i |>.1 ) ( dvd_mul_right _ _ );
    · ext i; simp +decide [ Ļ ] ;
      refine' 𝔗 _ _;
      · refine' 𝔢 _ ( 𝓷 _ _ );
        exact 𝓒 ( 𝕼 _ _ ) ( h.symm.coprime_dvd_right ( ha_1 i |>.1 ) );
      · exact Ċ ( hb_1 i |>.1 ) ( dvd_mul_left _ _ )
set_option maxHeartbeats 4000000 in
theorem pow_le_choose (H ν : ℕ) :
    (ν + 1) ^ H ≤ 𝔃 (ν + 2 ^ H - 1) ν := by
  induction' H with H ih;
  · norm_num;
  · rw [ 𝕖 ];
    rw [ pow_succ' ];
    refine' le_trans ( Nat.mul_le_mul_left _ ih ) _;
    refine' Ħ _ _ _ ( show 2 ^ H ≥ 1 from į _ _ ( by decide ) );
    · simp +arith +decide;
    · intro n hn ih; rw [ show ν + 2 * ( n + 1 ) - 1 = ( ν + 2 * n - 1 ) + 2 by omega, show ν + ( n + 1 ) - 1 = ( ν + n - 1 ) + 1 by omega ] ;
      rcases ν with ( _ | ν ) <;> simp_all +decide [ Đ, add_mul ];
      have := 𝖋 ( ν + n ) ν; have := 𝖋 ( ν + 2 * n ) ν; simp_all +decide [ Đ, add_mul ];
      nlinarith [ İ ( by linarith : ν ≤ ν + n ), İ ( by linarith : ν ≤ ν + 2 * n ), Nat.choose_le_succ ( ν + 2 * n ) ν ]
set_option maxHeartbeats 4000000 in
theorem choose_ratio_ge (J K ν : ℕ) (hJ : 1 ≤ J) (hJK : J ≤ K) (hν : 1 ≤ ν) :
    (K : ℝ) / J ≤ (𝔃 (ν + K - 1) ν : ℝ) / (𝔃 (ν + J - 1) ν : ℝ) := by
  have h_prod : (K : ℝ) / J ≤ ∏ j ∈ 𝓓 ν, (K + j : ℝ) / (J + j) := by
    induction hν <;> simp_all +decide [ Finset.prod_range_succ ];
    rw [ mul_div_mul_comm ];
    exact le_trans ‹_› ( le_mul_of_one_le_right ( by positivity ) ( by rw [ le_div_iff₀ ] <;> norm_cast <;> linarith ) );
  convert h_prod using 1;
  have h_binom : ∀ m : ℕ, (𝔃 (ν + m - 1) ν : ℝ) = (∏ j ∈ 𝓓 ν, (m + j : ℝ)) / Nat.factorial ν := by
    intro m; rw [ eq_div_iff ( by positivity ) ] ; norm_cast;
    rw [ mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose ];
    rw [ Nat.descFactorial_eq_prod_range ];
    rw [ ← Finset.prod_range_reflect ];
    exact 𝓳 rfl fun x hx => by cases ν <;> norm_num at * ; omega;
  rw [ h_binom K, h_binom J, Finset.prod_div_distrib, div_div_div_cancel_right₀ ( by positivity ) ]
set_option maxHeartbeats 4000000 in
theorem local_moment (H : ℕ) (z : ℝ) (hz : 1 ≤ z) (n : ℕ) (hn : 1 ≤ n) :
    z ^ (omegaCount n) * (tauCount n : ℝ) ^ H ≤ (dk ⌈z * (2 : ℝ) ^ H⌉₊ n : ℝ) := by
  have h_mul : (dk ⌈z * 2 ^ H⌉₊ n : ℝ) = (∏ p ∈ n.primeFactors, (dk ⌈z * 2 ^ H⌉₊ (p ^ (𝒶 n p)) : ℝ)) := by
    have h_mul : ∀ {S : Finset ℕ} {f : ℕ → ℕ}, (∀ p ∈ S, 𝒽 p) → (dk ⌈z * 2 ^ H⌉₊ (∏ p ∈ S, p ^ f p)) = (∏ p ∈ S, (dk ⌈z * 2 ^ H⌉₊ (p ^ f p) : ℕ)) := by
      intros S f hf; induction S using 𝔓 <;> simp_all +decide ;
      · convert dk_prime_pow ⌈z * 2 ^ H⌉₊ 2 0 Nat.prime_two using 1 <;> try exact (rfl : 𝔷 = 𝔂.toLE)
        all_goals norm_num;
      · rw [ ← ‹dk ⌈z * 2 ^ H⌉₊ ( ∏ p ∈ _, p ^ f p ) = ∏ p ∈ _, dk ⌈z * 2 ^ H⌉₊ ( p ^ f p ) ›, dk_coprime_mul ];
        · exact į _ _ hf.1.pos;
        · exact 𝔙 fun p hp => pow_pos ( 𝕢 ( hf.2 p hp ) ) _;
        · exact 𝓴 fun p hp => 𝖕 _ _ <| hf.1.coprime_iff_not_dvd.mpr fun h => ‹¬_› <| by have := 𝔕 hf.1 ( hf.2 p hp ) ; aesop;
    convert congr_arg ( ( ↑ ) : ℕ → ℝ ) ( @h_mul n.primeFactors ( fun p => n.factorization p ) fun p hp => 𝒩 hp ) using 1;
    · exact congr_arg _ ( congr_arg _ ( Eq.symm <| 𝓼 <| by positivity ) );
    · norm_cast;
  have h_tau_omega : (tauCount n : ℝ) = (∏ p ∈ n.primeFactors, (𝒶 n p + 1 : ℝ)) ∧ (omegaCount n : ℝ) = n.primeFactors.card := by
    norm_cast;
    exact ⟨ by simpa using Nat.card_divisors ( by positivity ) |> Eq.trans <| by aesop, rfl ⟩;
  have h_per_prime : ∀ p ∈ n.primeFactors, z * (𝒶 n p + 1 : ℝ) ^ H ≤ (𝔃 (𝒶 n p + ⌈z * 2 ^ H⌉₊ - 1) (𝒶 n p) : ℝ) := by
    intro p hp
    have h_per_prime_ineq : z * (𝒶 n p + 1 : ℝ) ^ H ≤ (𝔃 (𝒶 n p + ⌈z * 2 ^ H⌉₊ - 1) (𝒶 n p) : ℝ) := by
      have h_choose_ratio : (⌈z * 2 ^ H⌉₊ : ℝ) / (2 ^ H : ℝ) ≤ (𝔃 (𝒶 n p + ⌈z * 2 ^ H⌉₊ - 1) (𝒶 n p) : ℝ) / (𝔃 (𝒶 n p + 2 ^ H - 1) (𝒶 n p) : ℝ) := by
        convert choose_ratio_ge ( 2 ^ H ) ⌈z * 2 ^ H⌉₊ ( 𝒶 n p ) _ _ _ using 1 <;> norm_num;
        · grind +splitImp;
        · exact 𝔏 <| by rw [ ← @ċ ℝ ] ; push_cast; nlinarith [ 𝕽 ( z * 2 ^ H ), show ( 2 : ℝ ) ^ H > 0 by positivity ] ;
        · exact 𝒦 ( Finsupp.mem_support_iff.mp hp )
      have h_choose_ratio : (𝔃 (𝒶 n p + 2 ^ H - 1) (𝒶 n p) : ℝ) ≥ (𝒶 n p + 1 : ℝ) ^ H := by
        exact_mod_cast pow_le_choose H ( 𝒶 n p );
      rw [ div_le_div_iff₀ ] at * <;> try positivity;
      · nlinarith [ 𝕽 ( z * 2 ^ H ), show ( 0 : ℝ ) < 2 ^ H by positivity, show ( 0 : ℝ ) < ( n.factorization p + 1 ) ^ H by positivity ];
      · exact lt_of_lt_of_le ( by positivity ) h_choose_ratio;
    convert h_per_prime_ineq using 1;
  convert 𝕩 ?_ h_per_prime using 1 <;> try exact (rfl : 𝔷 = 𝔂.toLE)
  all_goals norm_num [ h_mul, h_tau_omega ]
  · norm_num [ 𝔞, Finset.prod_pow ];
  · exact 𝓳 rfl fun p hp => mod_cast dk_prime_pow _ _ _ ( 𝒩 hp );
  · exact fun _ _ _ _ => by positivity;
set_option maxHeartbeats 4000000 in
theorem restricted_moment (X : ℝ) (hX : 3 ≤ X) (H : ℕ) (u : ℝ) (hu : 0 < u)
    (huB : (2 : ℝ) ^ H * 𝒜 (1 + 𝒜 X) < u) :
    ∑ m ∈ (𝒥 1 ⌊X⌋₊).filter (fun m => u ≤ (omegaCount m : ℝ)),
        (tauCount m : ℝ) ^ H
      ≤ X * 𝒣
          (-u * 𝒜 (u / ((2 : ℝ) ^ H * 𝒜 (1 + 𝒜 X))) + u) := by
  set ℓ := 𝒜 (1 + 𝒜 X)
  set B := 2 ^ H * ℓ
  set z := u / B
  have hz : 1 < z := by
    rwa [ one_lt_div ( mul_pos ( pow_pos zero_lt_two _ ) ( 𝒤 ( by linarith [ 𝒤 ( by linarith : 1 < X ) ] ) ) ) ];
  have h_local_moment : ∀ m ∈ 𝒥 1 ⌊X⌋₊, u ≤ (omegaCount m : ℝ) → (tauCount m : ℝ) ^ H ≤ z ^ (-u) * (dk ⌈z * (2 : ℝ) ^ H⌉₊ m : ℝ) := by
    intros m hm hmu
    have h_local_moment_step : z ^ u * (tauCount m : ℝ) ^ H ≤ (dk ⌈z * (2 : ℝ) ^ H⌉₊ m : ℝ) := by
      refine' le_trans _ ( local_moment H z ( by linarith ) m ( by linarith [ 𝒭.mp hm ] ) );
      exact mul_le_mul_of_nonneg_right ( by exact_mod_cast 𝔫 hz.le hmu ) ( by positivity );
    convert mul_le_mul_of_nonneg_left h_local_moment_step ( Ě ( by positivity : 0 ≤ ( z : ℝ ) ) ( -u ) ) using 1 <;> try exact (rfl : 𝔷 = 𝔂.toLE)
    all_goals rw [ ← mul_assoc, ← 𝕒 ( by positivity ) ] ; norm_num [ hu.ne' ];
  have h_sum_le : (∑ m ∈ 𝒥 1 ⌊X⌋₊ with u ≤ (omegaCount m : ℝ), (tauCount m : ℝ) ^ H) ≤ z ^ (-u) * X * (1 + 𝒜 X) ^ (⌈z * (2 : ℝ) ^ H⌉₊ - 1) := by
    refine' le_trans ( 𝓂 fun m hm => h_local_moment m ( 𝒢.mp hm |>.1 ) ( 𝒢.mp hm |>.2 ) ) _;
    have h_sum_le : (∑ m ∈ 𝒥 1 ⌊X⌋₊, (dk ⌈z * (2 : ℝ) ^ H⌉₊ m : ℝ)) ≤ X * (1 + 𝒜 X) ^ (⌈z * (2 : ℝ) ^ H⌉₊ - 1) := by
      convert dk_sum_le X ( by linarith ) ⌈z * 2 ^ H⌉₊ ( 𝕷.mpr ( by positivity ) ) using 1;
    simpa only [ mul_assoc, 𝓣 _ _ _ ] using mul_le_mul_of_nonneg_left ( le_trans ( 𝓵 ( 𝕤 _ _ ) fun _ _ _ => 𝒻 _ ) h_sum_le ) ( by positivity );
  have h_exp_bound : (1 + 𝒜 X) ^ (⌈z * (2 : ℝ) ^ H⌉₊ - 1) ≤ 𝒣 u := by
    have h_exp_bound : (⌈z * (2 : ℝ) ^ H⌉₊ - 1) * ℓ ≤ u := by
      nlinarith [ 𝕁 ( show 0 ≤ u / ( 2 ^ H * 𝒜 ( 1 + 𝒜 X ) ) * 2 ^ H by positivity ), show ( 0 : ℝ ) < 2 ^ H by positivity, show ( 0 : ℝ ) < 𝒜 ( 1 + 𝒜 X ) by exact 𝒤 <| by linarith [ 𝒤 <| show 1 < X by linarith ], mul_div_cancel₀ u <| show ( 2 ^ H * 𝒜 ( 1 + 𝒜 X ) ) ≠ 0 by exact ne_of_gt <| mul_pos ( pow_pos zero_lt_two _ ) <| 𝒤 <| by linarith [ 𝒤 <| show 1 < X by linarith ] ];
    rw [ ← 𝔁, 𝓩 ] <;> norm_num;
    · rw [ Ľ ] <;> norm_num ; linarith;
      positivity;
    · linarith [ 𝒧 ( by linarith : ( 1 : ℝ ) ≤ X ) ];
  convert h_sum_le.trans ( mul_le_mul_of_nonneg_left h_exp_bound <| by positivity ) using 1 <;> try exact (rfl : 𝔷 = 𝔂.toLE)
  all_goals rw [ 𝓩 <| by positivity ] ; ring_nf;
  rw [ mul_assoc, ← 𝔀 ] ; ring_nf
set_option maxHeartbeats 4000000 in
theorem omega_tail (X : ℝ) (hX : 3 ≤ X) (u : ℝ)
    (hu : 𝒜 (1 + 𝒜 X) < u) :
    (((𝒥 1 ⌊X⌋₊).filter (fun m => u ≤ (omegaCount m : ℝ))).card : ℝ)
      ≤ X * 𝒣 (-u * 𝒜 (u / 𝒜 (1 + 𝒜 X)) + u) := by
  convert restricted_moment X hX 0 u _ _ using 1 <;> norm_num;
  · exact lt_of_le_of_lt ( 𝒧 ( by linarith [ 𝒧 ( by linarith : ( 1 : ℝ ) ≤ X ) ] ) ) hu;
  · linarith
set_option maxHeartbeats 4000000 in
def IsPowerful (d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ d → p ^ 2 ∣ d
set_option maxHeartbeats 4000000 in
theorem squarefree_omega_summable :
    Summable (fun r : ℕ =>
      if Squarefree r then (4 : ℝ) ^ (omegaCount r) * (1 / (r : ℝ) ^ (3 / 2 : ℝ)) else 0) := by
  refine' summable_of_sum_le _ _;
  exact 𝒣 ( ∑' p : ℕ, if p.Prime then 4 * ( p : ℝ ) ^ ( - ( 3 / 2 : ℝ ) ) else 0 );
  · exact fun _ => by positivity;
  · intro u
    have h_sum_le : ∑ x ∈ u, (if Squarefree x then (4 : ℝ) ^ (omegaCount x) * (1 / (x : ℝ) ^ (3 / 2 : ℝ)) else 0) ≤ ∏ p ∈ (u.filter Squarefree).biUnion (fun x => x.primeFactors), (1 + 4 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
      have h_sum_le : ∑ x ∈ u, (if Squarefree x then (4 : ℝ) ^ (omegaCount x) * (1 / (x : ℝ) ^ (3 / 2 : ℝ)) else 0) ≤ ∑ x ∈ (u.filter Squarefree), ∏ p ∈ x.primeFactors, (4 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [ 𝕈 ];
        gcongr;
        split_ifs <;> norm_num [ 𝔞 ];
        rename_i hk₁ hk₂;
        rw [ 𝖙 _ _ fun p hp => 𝒻 _ ];
        rw [ 𝕑 ( by positivity ), ← Ĳ, 𝔡 hk₂ ];
      refine le_trans h_sum_le ?_;
      have h_sum_le : ∑ x ∈ (u.filter Squarefree), ∏ p ∈ x.primeFactors, (4 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ∑ t ∈ Finset.powerset ((u.filter Squarefree).biUnion (fun x => x.primeFactors)), ∏ p ∈ t, (4 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        refine' le_trans _ ( 𝓵 _ _ );
        rotate_left;
        exact 𝓪 ( fun x => x.primeFactors ) ( u.filter Squarefree );
        · grind;
        · exact fun _ _ _ => 𝔈 fun _ _ => mul_nonneg zero_le_four ( Ě ( 𝒻 _ ) _ );
        · rw [ 𝔰 ];
          intro x hx y hy; simp_all +decide ;
          intro h; have := 𝔡 hx.2; have := 𝔡 hy.2; aesop;
      convert h_sum_le using 1 <;> try exact (rfl : 𝔷 = 𝔂.toLE)
      all_goals try exact (rfl : 𝔂.toLE = 𝔷)
      all_goals simp +decide [ add_comm ( 1 : ℝ ), Finset.prod_add ];
    have h_prod_le : ∏ p ∈ (u.filter Squarefree).biUnion (fun x => x.primeFactors), (1 + 4 * (p : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 𝒣 (∑ p ∈ (u.filter Squarefree).biUnion (fun x => x.primeFactors), 4 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
      rw [ Real.exp_sum ];
      exact 𝕩 ( fun _ _ => by positivity ) fun _ _ => by rw [ add_comm ] ; exact 𝒷 _;
    refine' le_trans h_sum_le ( le_trans h_prod_le _ );
    refine' 𝓎.mpr ( le_trans _ ( Summable.sum_le_tsum _ _ _ ) );
    any_goals exact 𝔤 ( 𝒳 Squarefree u ) fun x => x.primeFactors;
    · exact 𝓂 fun x hx => by aesop;
    · intro p hp; split_ifs <;> positivity;
    · have h_summable : Summable (fun p : ℕ => (4 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
        exact Summable.mul_left _ <| Real.summable_nat_rpow.2 <| by norm_num;
      exact Summable.of_nonneg_of_le ( fun p => by split_ifs <;> positivity ) ( fun p => by split_ifs <;> first | positivity | aesop ) h_summable
set_option maxHeartbeats 4000000 in
theorem rad_pow_two_dvd (d : ℕ) (hd : IsPowerful d) : (rad d) ^ 2 ∣ d := by
  by_cases hd0 : d = 0;
  · aesop;
  · rw [ ← 𝓙 ] <;> simp_all +decide [ rad ];
    · rw [ 𝔭 ];
      · intro p; by_cases hp : p.Prime <;> by_cases hp' : p ∈ d.primeFactors <;> simp_all +decide [ 𝓘 ] ;
        · rw [ 𝔐 p ] <;> simp_all +decide;
          have := hd p hp hp'; rw [ ← 𝓙 ] at this <;> aesop;
        · intro i hi hi'; rw [ Finsupp.single_apply ] ; aesop;
      · aesop;
    · exact 𝓠.mpr fun p hp => 𝒱 <| 𝓃 hp
set_option maxHeartbeats 4000000 in
theorem smooth_inv_sqrt_sum_le (r : ℕ) (hr : Squarefree r) (M : Finset ℕ)
    (hM0 : ∀ m ∈ M, 0 < m) (hMs : ∀ m ∈ M, ∀ p : ℕ, p.Prime → p ∣ m → p ∣ r) :
    ∑ m ∈ M, (1 : ℝ) / 𝒠 (m : ℝ) ≤ (4 : ℝ) ^ (omegaCount r) := by
  have h_factor : ∀ m ∈ M, ∃ f : ℕ → ℕ, (∀ p, 𝒽 p → f p = 𝒶 m p) ∧ (∀ p, 𝒽 p → p ∣ r → f p ≥ 0) ∧ (∀ p, 𝒽 p → ¬p ∣ r → f p = 0) ∧ m = ∏ p ∈ r.primeFactors, p ^ f p := by
    intro m hm; use fun p => 𝒶 m p; simp_all +decide [ 𝖀 ] ;
    refine' ⟨ fun p pp dp => Or.inl fun h => dp <| hMs m hm p pp h, _ ⟩;
    conv_lhs => rw [ ← 𝓼 ( ne_of_gt ( hM0 m hm ) ) ] ;
    rw [ Finsupp.prod_of_support_subset ] <;> aesop_cat;
  choose! f hf1 hf2 hf3 hf4 using h_factor;
  have h_sqrt : ∀ m ∈ M, (1 / 𝒠 m) = ∏ p ∈ r.primeFactors, (1 / 𝒠 p) ^ f m p := by
    intro m hm; rw [ hf4 m hm ] ; simp +decide [ 𝓜 ] ;
    rw [ ← 𝖙 _ _ fun p hp => by positivity ] ; congr ; ext ; rw [ ← 𝔁, ← 𝔛 ( 𝒻 _ ) ] ; ring_nf;
    rw [ ← hf4 m hm, ← 𝔁, ← 𝔛 ( 𝒻 _ ) ] ; ring_nf;
  have h_sum_prod : ∑ m ∈ M, ∏ p ∈ r.primeFactors, (1 / 𝒠 p) ^ f m p ≤ ∏ p ∈ r.primeFactors, (∑ k ∈ 𝓓 (ī (Ā M (fun m => 𝒶 m p))), (1 / 𝒠 p) ^ k) := by
    rw [ Ę ];
    refine' le_trans _ ( 𝓵 _ fun _ _ _ => 𝔈 fun _ _ => pow_nonneg ( by positivity ) _ );
    rotate_left;
    exact 𝓪 ( fun m => fun p hp => f m p ) M;
    · simp +contextual [ 𝔥 ];
      exact fun m hm p hp hpr hr => 𝔱 ( f := fun m => m.factorization p ) hm |> le_trans ( by rw [ hf1 m hm p hp ] );
    · rw [ 𝔰 ];
      · exact 𝓂 fun x hx => by rw [ ← Finset.prod_attach ] ;
      · intro m hm m' hm' h; have := hf4 m hm; have := hf4 m' hm'; simp +decide [ ← this, ← hf4 m hm ] at *;
        rw [ hf4 m hm, hf4 m' hm' ];
        exact 𝓳 rfl fun p hp => congr_arg _ ( congr_fun ( congr_fun h p ) hp );
  have h_geo_series : ∀ p ∈ r.primeFactors, ∑ k ∈ 𝓓 (ī (Ā M (fun m => 𝒶 m p))), (1 / 𝒠 p) ^ k ≤ 4 := by
    intro p hp
    have h_geo_series_bound : ∑ k ∈ 𝓓 (ī (Ā M (fun m => 𝒶 m p))), (1 / 𝒠 p) ^ k ≤ (1 - 1 / 𝒠 p)⁻¹ := by
      rw [ ← tsum_geometric_of_lt_one ( by positivity ) ( by simpa using inv_lt_one_of_one_lt₀ <| 𝕣 <| mod_cast 𝕯 <| 𝒩 hp ) ];
      exact Summable.sum_le_tsum ( 𝓓 _ ) ( fun _ _ => by positivity ) ( summable_geometric_of_lt_one ( by positivity ) ( by simpa using inv_lt_one_of_one_lt₀ <| 𝕣 <| mod_cast 𝕯 <| 𝒩 hp ) );
    refine le_trans h_geo_series_bound ?_;
    rw [ inv_eq_one_div, div_le_iff₀ ] <;> nlinarith only [ show ( p : ℝ ) ≥ 2 by exact_mod_cast 𝕅 ( 𝒩 hp ), 𝒲 p, 𝕴 <| 𝒻 p, one_div_mul_cancel <| ne_of_gt <| 𝒬.mpr <| 𝓉.mpr <| 𝕢 <| 𝒩 hp ];
  refine le_trans ( 𝓂 fun m hm => h_sqrt m hm ▸ le_rfl ) ( h_sum_prod.trans ?_ );
  exact le_trans ( 𝕩 ( fun _ _ => 𝕇 fun _ _ => by positivity ) h_geo_series ) ( by norm_num [ omegaCount ] )
set_option maxHeartbeats 4000000 in
theorem powerful_sum_le_squarefree {u : Finset ℕ} (hu : ∀ d ∈ u, IsPowerful d) :
    (∑ d ∈ u, (if IsPowerful d then 1 / 𝒠 ((d : ℝ) * (rad d : ℝ)) else 0))
      ≤ ∑' r : ℕ, (if Squarefree r then (4 : ℝ) ^ (omegaCount r) * (1 / (r : ℝ) ^ (3 / 2 : ℝ)) else 0) := by
  have h_group : ∑ d ∈ u, (if IsPowerful d then (1 : ℝ) / 𝒠 (d * rad d) else 0) = ∑ r ∈ u.image rad, ∑ d ∈ u.filter (fun d => rad d = r), (if IsPowerful d then (1 : ℝ) / 𝒠 (d * r) else 0) := by
    rw [ Finset.sum_image' ];
    exact fun x hx => 𝓍 rfl fun y hy => by aesop;
  have h_inner_bound : ∀ r ∈ u.image rad, ∑ d ∈ u.filter (fun d => rad d = r), (if IsPowerful d then (1 : ℝ) / 𝒠 (d * r) else 0) ≤ 4 ^ (omegaCount r) * (1 / (r : ℝ) ^ (3 / 2 : ℝ)) := by
    intro r hr
    have hr_sqfree : Squarefree r := by
      obtain ⟨ d, hd, rfl ⟩ := 𝔒.mp hr;
      have h_rad_sqfree : ∀ {S : Finset ℕ}, (∀ p ∈ S, 𝒽 p) → Squarefree (∏ p ∈ S, p) := by
        intros S hS; induction S using 𝔓 <;> simp_all +decide [ 𝔌 ] ;
        exact ⟨ 𝓴 fun p hp => hS.1.coprime_iff_not_dvd.mpr fun h => by have := 𝔕 hS.1 ( hS.2 p hp ) ; aesop, hS.1.squarefree ⟩;
      exact h_rad_sqfree fun p hp => 𝒩 hp
    have h_block : ∑ d ∈ u.filter (fun d => rad d = r), (if IsPowerful d then (1 : ℝ) / 𝒠 (d * r) else 0) ≤ (1 / (r : ℝ) ^ (3 / 2 : ℝ)) * ∑ m ∈ (u.filter (fun d => rad d = r)).image (fun d => d / r ^ 2), (if ∀ p, 𝒽 p → p ∣ m → p ∣ r then (1 : ℝ) / 𝒠 m else 0) := by
      rw [ 𝔰 ];
      · rw [ 𝓣 _ _ _ ] ; refine 𝓂 fun x hx => ?_; split_ifs <;> norm_num at *;
        · 
          obtain ⟨m, hm⟩ : ∃ m, x = r^2 * m := by
            exact hx.2 ▸ rad_pow_two_dvd x ‹_›;
          by_cases hr : r = 0 <;> simp_all +decide [ mul_comm, mul_left_comm ];
          rw [ show ( r : ℝ ) ^ ( 3 / 2 : ℝ ) = r * 𝒠 r by rw [ 𝓜, ← Real.rpow_one_add' ] <;> norm_num ] ; ring_nf ; norm_num [ hr ];
        · rename_i h₁ h₂; obtain ⟨ p, hp₁, hp₂, hp₃ ⟩ := h₂; have := 𝕰 hp₂ ( 𝓻 <| show r ^ 2 ∣ x from ?_ ) ; simp_all +decide [ 𝓮 ] ;
          · contrapose! hp₂;
            refine' 𝓋 ( 𝓻 _ ) _;
            · exact hx.2 ▸ rad_pow_two_dvd x ( hu x hx.1 );
            · refine' hp₁.coprime_iff_not_dvd.mpr _;
              intro hpx; have := Ċ ( dvd_refl p ) ( show p ∣ r from ?_ ) ; simp_all +decide [ 𝒪, ŀ ] ;
              exact hx.2 ▸ 𝕚 _ ( by aesop );
          · exact hx.2 ▸ rad_pow_two_dvd x h₁;
        · positivity;
      · intros x hx y hy; simp_all +decide;
        intro hxy; have := rad_pow_two_dvd x ( hu x hx.1 ) ; have := rad_pow_two_dvd y ( hu y hy.1 ) ; simp_all +decide ;
    have h_inner_sum : ∑ m ∈ (u.filter (fun d => rad d = r)).image (fun d => d / r ^ 2), (if ∀ p, 𝒽 p → p ∣ m → p ∣ r then (1 : ℝ) / 𝒠 m else 0) ≤ 4 ^ (omegaCount r) := by
      convert smooth_inv_sqrt_sum_le r hr_sqfree ( 𝓪 ( fun d => d / r ^ 2 ) ( 𝒳 ( fun d => rad d = r ) u ) |> 𝒳 ( fun m => ∀ p : ℕ, 𝒽 p → p ∣ m → p ∣ r ) ) _ _ using 1;
      · rw [ 𝕈 ];
      · simp +zetaDelta at *;
        rintro m x hx hx' rfl hm; contrapose! hm; simp_all +decide ;
        cases hm <;> simp_all +decide [ Nat.div_eq_of_lt ];
        exact ⟨ ć ( 𝕊 ( r + 1 ) ), 𝖏 ( 𝕊 ( r + 1 ) ) |>.2, Nat.not_dvd_of_pos_of_lt ( 𝒦 ( by aesop_cat ) ) ( 𝖏 ( 𝕊 ( r + 1 ) ) |>.1 ) ⟩;
      · aesop;
    exact h_block.trans ( by rw [ mul_comm ] ; gcongr );
  refine' le_trans _ ( Summable.sum_le_tsum _ _ _ );
  any_goals exact 𝓪 rad u;
  · convert 𝓂 h_inner_bound using 1;
    refine' 𝓍 rfl fun x hx => _;
    rw [ 𝔒 ] at hx; obtain ⟨ d, hd, rfl ⟩ := hx; simp +decide [ rad ] ;
    rw [ Nat.squarefree_iff_prime_squarefree ] ; norm_num;
    intro p pp dp; rw [ Finset.prod_eq_prod_diff_singleton_mul <| 𝔹.mpr ⟨ pp, ?_, ?_ ⟩ ] at dp <;> norm_num at *;
    · rw [ Nat.mul_dvd_mul_iff_right pp.pos ] at dp;
      simp_all +decide [ 𝓮 pp, Nat.coprime_prod_right_iff ];
      obtain ⟨ q, hq₁, hq₂, hq₃, hq₄, hq₅ ⟩ := dp; have := 𝕄 pp hq₁; aesop;
    · exact dvd_trans ( dvd_of_mul_left_dvd dp ) ( 𝓾 _ );
    · intro h; specialize hu 0; simp_all +decide [ IsPowerful ] ;
  · exact fun _ _ => by positivity;
  · convert squarefree_omega_summable using 1
set_option maxHeartbeats 4000000 in
theorem radical_mult_summable :
    Summable (fun d : ℕ =>
      if IsPowerful d then 1 / 𝒠 ((d : ℝ) * (rad d : ℝ)) else 0) := by
  refine summable_of_sum_le (c := ∑' r : ℕ, (if Squarefree r then (4 : ℝ) ^ (omegaCount r) * (1 / (r : ℝ) ^ (3 / 2 : ℝ)) else 0))
    (fun _ => by positivity) (fun u => ?_)
  have h := powerful_sum_le_squarefree (u := u.filter IsPowerful)
    (fun d hd => (𝒢.mp hd).2)
  refine le_trans (le_of_eq ?_) h
  rw [𝕈]
  refine 𝓍 rfl (fun d _ => ?_)
  by_cases hd : IsPowerful d <;> simp [hd]
set_option maxHeartbeats 4000000 in
theorem radical_defect_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∑ n ∈ 𝒥 1 ⌊X⌋₊, 𝒠 ((n : ℝ) / (rad n : ℝ)) ≤ C * X := by
  set g : ℕ → ℝ := fun d => ∑ e ∈ 𝓐 d, (𝒺 (d / e)) * 𝒠 ((e : ℝ) / (rad e : ℝ));
  have hg_nonneg : ∀ d, 0 ≤ g d := by
    have hg_prime_pow_nonneg : ∀ p a : ℕ, 𝒽 p → 0 ≤ g (p^a) := by
      intro p a hp
      have hg_prime_pow_nonneg : g (p^a) = if a = 0 then 1 else if a = 1 then 0 else (𝒠 (p^a / p) - 𝒠 (p^(a-1) / p)) := by
        rcases a with ( _ | _ | a ) <;> simp_all +decide;
        · aesop;
        · simp +zetaDelta at *;
          rw [ hp.sum_divisors ] ; norm_num [ hp.ne_zero, hp.ne_one, 𝒺 ];
          rcases p with ( _ | _ | p ) <;> simp_all +decide;
          rw [ div_self <| by positivity, if_pos <| hp.squarefree ] ; ring;
        · simp +zetaDelta at *;
          norm_num [ Nat.divisors_prime_pow hp, 𝒺 ];
          rw [ Finset.sum_eq_add ( a + 1 ) ( a + 1 + 1 ) ] <;> norm_num [ 𝕖, Ď, hp.pos ];
          · simp_all +decide [ ← pow_succ', hp.squarefree ];
            rw [ č, č ] <;> norm_num [ hp.ne_zero, hp.ne_one ] ; ring_nf;
            norm_num [ hp.primeFactors, hp.ne_zero ] ; ring;
          · intro c hc₁ hc₂ hc₃ hc₄; rcases c with ( _ | _ | c ) <;> simp_all +decide [ 𝕖, Ď, hp.pos ] ;
            · simp_all +decide [ 𝔌 ];
              simp_all +decide [ 𝒪 ];
            · rw [ ← pow_succ', 𝖚 ] at hc₄ <;> aesop;
            · rw [ show p ^ a / p ^ c = p ^ ( a - c ) by rw [ 𝖊 ( pow_pos hp.pos _ ) ] ; rw [ ← pow_add, Nat.sub_add_cancel hc₁ ] ] at hc₄;
              rw [ 𝖚 ] at hc₄ <;> norm_num at *;
              · omega;
              · exact hp.ne_one;
              · omega;
      rcases a with ( _ | _ | a ) <;> simp_all +decide [ pow_succ, hp.ne_zero ];
      exact le_mul_of_one_le_right ( 𝒲 _ ) ( 𝓗 ( mod_cast hp.one_lt.le ) );
    have hg_mul : ∀ d1 d2 : ℕ, 𝒪 d1 d2 → g (d1 * d2) = g d1 * g d2 := by
      intros d1 d2 h_coprime
      simp [g];
      have h_divisors : (d1 * d2).divisors = 𝓪 (fun (p : ℕ × ℕ) => p.1 * p.2) (d1.divisors ×ˢ d2.divisors) := by
        exact ħ _ _;
      rw [ h_divisors, 𝔰, Ą ];
      · rw [ Ğ ];
        refine' 𝓍 rfl fun i hi => _;
        rw [ 𝓣 _ _ _ ] ; refine' 𝓍 rfl fun j hj => _ ; rw [ Nat.mul_div_mul_comm ( 𝓡 hi ) ( 𝓡 hj ) ] ;
        rw [ 𝕫 ( by aesop ) ( by aesop ) ] ; simp +decide [ *, 𝒺 ] ; ring_nf;
        split_ifs <;> simp_all +decide [ 𝔌 ];
        · rw [ Ē ];
          · rw [ 𝕎 ] <;> simp_all +decide [ 𝒪 ] ; ring_nf;
            · rw [ 𝕭 ( 𝔈 fun _ _ => 𝒻 _ ) ] ; ring;
            · exact ⟨ 𝒱 ( 𝒾 hi.1 ( 𝒦 hi.2 ) ), 𝒹 ( 𝒦 hi.2 ) hi.1 ⟩;
            · exact ⟨ by aesop_cat, 𝒹 ( 𝒦 hj.2 ) hj.1 ⟩;
          · exact 𝕧 ( h_coprime.coprime_dvd_left hi.1 |> 𝓋 hj.1 );
        · exact False.elim <| ‹¬Nat.gcd ( d1 / i ) ( d2 / j ) = 1› <| h_coprime.coprime_dvd_left ( 𝓻 hi.1 ) |> 𝓋 ( 𝓻 hj.1 );
      · intros p hp q hq h_eq; simp_all +decide [ 𝕌 ] ;
        have hp1_eq_q1 : p.1 = q.1 := by
          exact 𝔗 ( by exact 𝓨 ( 𝓒 hp.1.1 <| 𝓋 hq.2 h_coprime ) <| h_eq.symm ▸ dvd_mul_right _ _ ) ( by exact 𝓨 ( 𝓒 hq.1 <| 𝓋 hp.2.1 h_coprime ) <| h_eq.symm ▸ dvd_mul_right _ _ );
        aesop;
    intro d; by_cases hd : d = 0; simp +decide [ hd ] ;
    · simp +zetaDelta at *;
    · rw [ ← 𝓼 hd ];
      have hg_expand : ∀ {S : Finset ℕ}, (∀ p ∈ S, 𝒽 p) → g (∏ p ∈ S, p ^ (𝒶 d p)) = ∏ p ∈ S, g (p ^ (𝒶 d p)) := by
        intro S hS; induction S using 𝔓 <;> simp_all +decide ;
        · simp +zetaDelta at *;
        · rw [ hg_mul, ‹g ( ∏ p ∈ _, p ^ d.factorization p ) = _› ];
          exact 𝓴 fun p hp => 𝖕 _ _ <| hS.1.coprime_iff_not_dvd.mpr fun h => ‹¬_› <| by have := 𝔕 hS.1 ( hS.2 p hp ) ; aesop;
      exact hg_expand ( fun p hp => 𝒩 hp ) ▸ 𝔈 fun p hp => hg_prime_pow_nonneg p _ ( 𝒩 hp )
  have hg_zero : ∀ p : ℕ, 𝒽 p → g p = 0 := by
    intro p hp; simp +decide [ g ] ;
    rw [ hp.sum_divisors ] ; norm_num [ hp.ne_zero, hp.ne_one, 𝒺 ];
    rcases p with ( _ | _ | p ) <;> simp_all +decide;
    rw [ div_self <| by positivity, if_pos <| hp.squarefree ] ; norm_num
  have hg_powerful : ∀ d, ¬IsPowerful d → g d = 0 := by
    intro d hd_not_powerful
    have hg_mul : ∀ a b : ℕ, 𝒪 a b → g (a * b) = g a * g b := by
      intros a b hab_coprime
      simp [g];
      have h_divisors : (a * b).divisors = 𝓪 (fun (d : ℕ × ℕ) => d.1 * d.2) (a.divisors ×ˢ b.divisors) := by
        exact ħ _ _;
      rw [ h_divisors, 𝔰, Ą ];
      · rw [ Ğ ];
        simp +decide only [mul_comm, 𝓣 _ _ _];
        refine' 𝓍 rfl fun x hx => 𝓍 rfl fun y hy => _;
        rw [ 𝕫 ( by aesop ) ( by aesop ) ];
        rw [ Ē ];
        · rw [ show a * b / ( x * y ) = ( a / x ) * ( b / y ) by rw [ Nat.div_mul_div_comm ( 𝓡 hx ) ( 𝓡 hy ) ] ] ; norm_num [ 𝒺 ] ; ring_nf;
          split_ifs <;> simp_all +decide [ 𝔌 ];
          · rw [ 𝕎 ] <;> ring_nf <;> norm_num [ hx.1, hy.1, hx.2, hy.2 ];
            · rw [ 𝕭 ( 𝔈 fun _ _ => 𝒻 _ ) ] ; ring;
            · exact ⟨ 𝒱 ( 𝒾 hx.1 ( 𝒦 hx.2 ) ), 𝒹 ( 𝒦 hx.2 ) hx.1 ⟩;
            · exact ⟨ by aesop_cat, 𝒹 ( 𝒦 hy.2 ) hy.1 ⟩;
          · exact False.elim <| ‹¬Nat.gcd ( a / x ) ( b / y ) = 1› <| hab_coprime.coprime_dvd_left ( 𝓻 hx.1 ) |> 𝓋 ( 𝓻 hy.1 );
        · exact 𝕧 ( hab_coprime.coprime_dvd_left ( 𝓡 hx ) |> 𝓋 ( 𝓡 hy ) );
      · intros x hx y hy; simp_all +decide [ 𝕌 ] ;
        intro h; have := 𝔗 ( show x.1 ∣ y.1 from 𝓨 ( 𝓒 hx.1.1 <| 𝓋 hy.2 hab_coprime ) <| h.symm ▸ dvd_mul_right _ _ ) ( show y.1 ∣ x.1 from 𝓨 ( 𝓒 hy.1 <| 𝓋 hx.2.1 hab_coprime ) <| h.symm ▸ dvd_mul_right _ _ ) ; aesop;
    obtain ⟨p, hp_prime, hp_div, hp_not_div⟩ : ∃ p : ℕ, 𝒽 p ∧ p ∣ d ∧ ¬p ^ 2 ∣ d := by
      contrapose! hd_not_powerful; aesop;
    obtain ⟨m, rfl, hm_not_div⟩ : ∃ m : ℕ, d = p * m ∧ ¬p ∣ m := by
      exact ⟨ d / p, by rw [ 𝔇 hp_div ], by rw [ 𝔨 hp_div ] ; exact fun h => hp_not_div <| by simpa only [ sq ] using h ⟩;
    rw [ hg_mul p m ( hp_prime.coprime_iff_not_dvd.mpr hm_not_div ), hg_zero p hp_prime, MulZeroClass.zero_mul ]
  have hg_le : ∀ d, g d ≤ 𝒠 ((d : ℝ) / (rad d : ℝ)) := by
    have hg_sum : ∀ d : ℕ, d ≠ 0 → ∑ e ∈ 𝓐 d, g e = 𝒠 ((d : ℝ) / (rad d : ℝ)) := by
      intro d hd_ne_zero
      have hg_sum : ∑ e ∈ 𝓐 d, g e = ∑ e ∈ 𝓐 d, 𝒠 ((e : ℝ) / (rad e : ℝ)) * ∑ f ∈ 𝓐 (d / e), (𝒺 f) := by
        simp +decide [ g, mul_comm, 𝓣 _ _ _ ];
        rw [ 𝕆, 𝕆 ];
        refine' 𝕿 ( fun x hx => ⟨ x.snd, x.fst / x.snd ⟩ ) _ _ _ _ <;> simp +decide;
        · exact fun a ha₁ ha₂ ha₃ ha₄ => ⟨ ⟨ dvd_trans ha₃ ha₁, ha₂ ⟩, 𝕠 <| by simpa only [ 𝔇 ha₃ ] using ha₁, 𝒱 <| 𝒾 ha₃ <| 𝒦 ha₄, 𝔬 ( 𝒹 ( 𝒦 ha₄ ) ha₃ ) <| 𝒹 ( 𝒦 ha₂ ) ha₁ ⟩;
        · intro a₁ ha₁ hd_ne_zero ha₂ ha₃ a₂ ha₄ hd_ne_zero' ha₅ ha₆ h₁ h₂; cases a₁; cases a₂; aesop;
        · intro b hb₁ hb₂ hb₃ hb₄ hb₅; use b.fst * b.snd, b.fst; simp_all +decide [ 𝔨 ] ;
          exact 𝒱 ( 𝒾 ( dvd_of_mul_left_dvd hb₃ ) ( 𝒦 hb₂ ) );
      have h_moebius_sum : ∀ m : ℕ, m ≠ 0 → (∑ f ∈ 𝓐 m, (𝒺 f)) = if m = 1 then 1 else 0 := by
        intro m hm_ne_zero
        have h_moebius_sum : ∑ f ∈ 𝓐 m, (𝒺 f) = (𝒺 * 𝕬) m := by
          exact 𝕃.symm
        aesop;
      rw [ hg_sum, 𝔐 d ] <;> simp_all +decide;
      · rw [ ļ ( 𝒦 hd_ne_zero ) ] ; norm_num;
      · exact fun b hb₁ hb₂ => Or.inr <| mod_cast h_moebius_sum ( d / b ) ( 𝒱 <| 𝔉 ( 𝒹 ( 𝒦 hd_ne_zero ) hb₁ ) ( 𝒾 hb₁ ( 𝒦 hd_ne_zero ) ) ) ▸ if_neg ( by contrapose! hb₂; nlinarith [ 𝓧 hb₁, 𝒦 hd_ne_zero ] );
    intro d; specialize hg_sum d; by_cases hd : d = 0 <;> simp_all +decide ;
    · aesop;
    · exact hg_sum ▸ 𝖖 ( fun x _ => hg_nonneg x ) ( by aesop )
  have hg_summable : Summable (fun d : ℕ => g d / (d : ℝ)) := by
    have hg_summable : Summable (fun d : ℕ => if IsPowerful d then 𝒠 ((d : ℝ) / (rad d : ℝ)) / (d : ℝ) else 0) := by
      convert radical_mult_summable using 2 ; norm_num [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, 𝕭, Ĭ ];
      grind +qlia;
    refine' hg_summable.of_nonneg_of_le ( fun d => div_nonneg ( hg_nonneg d ) ( 𝒻 d ) ) ( fun d => _ );
    split_ifs <;> simp_all +decide;
    exact div_le_div_of_nonneg_right ( hg_le d ) ( 𝒻 _ );
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, ∀ N : ℕ, (∑ d ∈ 𝒥 1 N, g d / (d : ℝ)) ≤ C₀ := by
    exact ⟨ _, fun N => Summable.sum_le_tsum ( 𝒥 1 N ) ( fun _ _ => div_nonneg ( hg_nonneg _ ) ( 𝒻 _ ) ) hg_summable ⟩;
  have h_main_estimate : ∀ N : ℕ, 1 ≤ N → (∑ n ∈ 𝒥 1 N, 𝒠 ((n : ℝ) / (rad n : ℝ))) ≤ N * C₀ := by
    intros N hN
    have h_sum_g : (∑ n ∈ 𝒥 1 N, 𝒠 ((n : ℝ) / (rad n : ℝ))) = (∑ d ∈ 𝒥 1 N, g d * (Ģ (N / d) : ℝ)) := by
      have h_sum_g : ∀ n ∈ 𝒥 1 N, 𝒠 ((n : ℝ) / (rad n : ℝ)) = ∑ d ∈ 𝓐 n, g d := by
        intros n hn
        have h_sum_g : ∑ d ∈ 𝓐 n, g d = ∑ e ∈ 𝓐 n, 𝒠 ((e : ℝ) / (rad e : ℝ)) * (∑ d ∈ 𝓐 (n / e), (𝒺 d)) := by
          simp +zetaDelta at *;
          simp +decide only [𝓣 _ _ _];
          rw [ 𝕆, 𝕆 ];
          refine' 𝕿 ( fun x hx => ⟨ x.snd, x.fst / x.snd ⟩ ) _ _ _ _ <;> simp +decide;
          · exact fun a ha₁ ha₂ ha₃ ha₄ => ⟨ ⟨ dvd_trans ha₃ ha₁, ha₂ ⟩, 𝕠 <| by simpa only [ 𝔇 ha₃ ] using ha₁, 𝒱 <| 𝒾 ha₃ <| 𝒦 ha₄, 𝔬 ( 𝒹 ( 𝒦 ha₄ ) ha₃ ) <| 𝒹 ( 𝒦 ha₂ ) ha₁ ⟩;
          · intro a₁ ha₁ hn ha₂ ha₃ a₂ ha₄ hn' ha₅ ha₆ h₁ h₂; cases a₁; cases a₂; aesop;
          · intro b hb₁ hb₂ hb₃ hb₄ hb₅; use b.fst * b.snd, b.fst; simp_all +decide [ 𝔨 ] ;
            exact 𝒱 ( 𝒾 ( dvd_of_mul_left_dvd hb₃ ) ( pos_of_gt hn.1 ) );
          · exact fun _ _ _ _ _ => mul_comm _ _;
        have h_sum_g : ∀ m : ℕ, m ≠ 0 → (∑ d ∈ 𝓐 m, (𝒺 d)) = if m = 1 then 1 else 0 := by
          intros m hm_nonzero
          have h_sum_g : ∑ d ∈ 𝓐 m, (𝒺 d) = (𝒺 * 𝕬) m := by
            exact 𝕃.symm
          aesop;
        simp_all +decide;
        rw [ 𝔐 n ] <;> norm_num;
        · norm_num [ ļ ( by linarith : 0 < n ) ];
        · exact fun b hb₁ hb₂ hb₃ => Or.inr <| mod_cast h_sum_g ( n / b ) ( 𝒱 <| 𝔉 ( 𝒹 hn.1 hb₁ ) <| 𝒾 hb₁ hn.1 ) ▸ if_neg ( by contrapose! hb₃; nlinarith [ 𝓧 hb₁ ] );
        · grind +qlia;
      rw [ 𝓍 rfl h_sum_g ];
      have h_sum_g : ∑ x ∈ 𝒥 1 N, ∑ d ∈ 𝓐 x, g d = ∑ d ∈ 𝒥 1 N, ∑ x ∈ 𝒥 1 N, if d ∣ x then g d else 0 := by
        rw [ ė, 𝓍 rfl ];
        simp +contextual [ ğ ];
        intro x hx₁ hx₂; rw [ ← Ň ( show x.divisors ⊆ 𝒳 ( fun d => d ∣ x ) ( 𝒥 1 N ) from fun y hy => 𝒢.mpr ⟨ 𝒭.mpr ⟨ Nat.pos_of_mem_divisors hy, 𝔬 ( 𝒹 hx₁ ( 𝓡 hy ) ) hx₂ ⟩, 𝓡 hy ⟩ ) ] ; aesop;
      simp_all +decide [ ğ ];
      refine' 𝓍 rfl fun x hx => _;
      rw [ mul_comm, show 𝒳 ( fun y => x ∣ y ) ( 𝒥 1 N ) = 𝓪 ( fun y => x * y ) ( 𝒥 1 ( N / x ) ) from ?_, 𝕵 _ fun y z h => mul_left_cancel₀ ( by linarith [ 𝒭.mp hx ] ) h ];
      · norm_num;
      · ext y; simp [𝔒];
        exact ⟨ fun h => ⟨ y / x, ⟨ 𝔉 ( 𝒹 h.1.1 h.2 ) ( 𝒭.mp hx |>.1 ), Nat.div_le_div_right h.1.2 ⟩, 𝔇 h.2 ⟩, by rintro ⟨ a, ⟨ ha₁, ha₂ ⟩, rfl ⟩ ; exact ⟨ ⟨ by nlinarith [ 𝒭.mp hx |>.1 ], by nlinarith [ 𝒭.mp hx |>.2, 𝕮 N x ] ⟩, by simp +decide ⟩ ⟩;
    have h_sum_g_le : (∑ d ∈ 𝒥 1 N, g d * (Ģ (N / d) : ℝ)) ≤ (∑ d ∈ 𝒥 1 N, g d * (N / d : ℝ)) := by
      gcongr;
      · exact hg_nonneg _;
      · exact_mod_cast 𝖃 ..;
    exact h_sum_g.symm ▸ h_sum_g_le.trans ( by simpa [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, 𝓣 _ _ _ ] using mul_le_mul_of_nonneg_left ( hC₀ N ) ( 𝒻 N ) );
  refine' ⟨ Max.max C₀ 1, _, _ ⟩ <;> norm_num;
  intro X hX; specialize h_main_estimate ⌊X⌋₊ ( 𝕗.mpr hX ) ; simp_all +decide [ rad ] ;
  exact h_main_estimate.trans ( by nlinarith [ 𝓬 ( show 0 ≤ X by positivity ), le_max_left C₀ 1, le_max_right C₀ 1 ] )
set_option maxHeartbeats 4000000 in
theorem radical_defect_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
      (((𝒥 1 ⌊X⌋₊).filter
          (fun n : ℕ => Y < (n : ℝ) / (rad n : ℝ))).card : ℝ)
        ≤ C * X * Y ^ (-(1 : ℝ) / 2) := by
  obtain ⟨ C, hC₀, hC ⟩ := radical_defect_sum;
  refine' ⟨ C, hC₀, fun X Y hX hY => _ ⟩;
  have h_sqrt_le : ∀ n ∈ 𝒳 (fun n : ℕ => Y < (n : ℝ) / (rad n : ℝ)) (𝒥 1 ⌊X⌋₊), 𝒠 Y ≤ 𝒠 ((n : ℝ) / (rad n : ℝ)) := by
    exact fun n hn => 𝕏 <| le_of_lt <| 𝒢.mp hn |>.2;
  have h_card_le_sum : (𝒳 (fun n : ℕ => Y < (n : ℝ) / (rad n : ℝ)) (𝒥 1 ⌊X⌋₊)).card * 𝒠 Y ≤ ∑ n ∈ 𝒥 1 ⌊X⌋₊, 𝒠 ((n : ℝ) / (rad n : ℝ)) := by
    exact le_trans ( by simp ) ( 𝓂 h_sqrt_le ) |> le_trans <| 𝓵 ( 𝕤 _ _ ) fun _ _ _ => 𝒲 _;
  convert le_div_iff₀ ( 𝒬.mpr <| zero_lt_one.trans_le hY ) |>.2 ( h_card_le_sum.trans <| hC X hX ) using 1 <;> try exact (rfl : 𝔷 = 𝔂.toLE)
  all_goals norm_num [ 𝓜, 𝕑 ( by positivity : 0 ≤ Y ) ];
  ring
set_option maxHeartbeats 4000000 in
theorem valuation_bit (Q m n D : ℕ) (hn : n = m * Q) (hQ : Squarefree Q)
    (hm : 0 < m) (hD : D ∣ n) (hDpos : 0 < D) :
    (∀ q ∈ Q.primeFactors,
        D.factorization q - (Nat.gcd D m).factorization q ≤ 1) ∧
      D = (Nat.gcd D m) *
        ∏ q ∈ Q.primeFactors,
          q ^ (D.factorization q - (Nat.gcd D m).factorization q) := by
  constructor;
  · intro q hq;
    rw [ 𝔳 ] <;> norm_num [ hDpos.ne', hm.ne' ];
    have h_factorization : D.factorization q ≤ n.factorization q := by
      exact ( 𝓙 ( by positivity ) ( by aesop ) ) |>.2 hD q;
    simp_all +decide [ 𝓽, ne_of_gt ];
    cases min_cases ( D.factorization q ) ( m.factorization q ) <;> linarith [ show Q.factorization q ≤ 1 from Nat.le_of_not_lt fun h => absurd ( hQ.natFactorization_le_one q ) ( by linarith ) ];
  · refine' ă _ _ _ <;> norm_num [ hm.ne', hDpos.ne' ];
    · exact 𝓠.mpr fun p hp => pow_ne_zero _ <| 𝒱 <| 𝓃 hp;
    · rw [ 𝓽 ] <;> simp_all +decide [ 𝔭, 𝔟, 𝒱 ];
      ext p; by_cases hp : 𝒽 p <;> by_cases hp' : p ∈ Q.primeFactors <;> simp_all +decide [ 𝔳, hm.ne', hDpos.ne' ] ;
      · rw [ 𝔐 p ] <;> simp_all +decide;
      · have h_factorization_D_p : D.factorization p ≤ m.factorization p := by
          have h_factorization_D_p : D.factorization p ≤ (m * Q).factorization p := by
            exact ( 𝓙 ( by positivity ) ( by aesop ) ) |>.2 hD p;
          by_cases hQ : Q = 0 <;> simp_all +decide [ 𝓽, hm.ne' ];
          simp_all +decide [ 𝓘 hp' ];
        simp_all +decide [ Ń ];
        exact fun i hi hi' hi'' => Or.inr <| Finsupp.single_eq_of_ne <| by rintro rfl; exact absurd ( hp' hi' ) hi'';
set_option maxHeartbeats 4000000 in
theorem opt_lower (lam : ℝ) (hlam : 0 < lam) :
    c₀ ≤ max (lam / 2) (lam / 4 + 1 / (4 * lam * 𝒜 2)) := by
  refine' le_max_of_le_right _;
  unfold c₀;
  rw [ div_add_div, div_le_div_iff₀ ] <;> try positivity;
  nlinarith [ sq_nonneg ( lam * 𝒠 ( 𝒜 2 ) - 1 ), 𝒲 ( 𝒜 2 ), 𝓖 ( show 0 ≤ 𝒜 2 by positivity ), 𝒤 one_lt_two, mul_pos hlam ( 𝒬.mpr ( show 0 < 𝒜 2 by positivity ) ), mul_pos hlam ( 𝒤 one_lt_two ) ]
end Erdos768
end S1
section S0
open scoped Classical BigOperators
open Finset
namespace Erdos768Comp
open Erdos768
noncomputable def Dwit (n p : ℕ) : ℕ :=
  (n.divisors.filter (fun d => 1 < d ∧ d % p = 1)).min.getD 0
noncomputable def step (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  if h : S.Nonempty then
    let q := S.max' h
    let rest := S.erase q
    let Splus := rest.filter (fun r => r ∣ Dwit n q)
    let Szero := rest.filter (fun r => ¬ r ∣ Dwit n q)
    if Szero.card < Splus.card then Splus else Szero
  else S
noncomputable def Siter (n : ℕ) (S0 : Finset ℕ) : ℕ → Finset ℕ
  | 0 => S0
  | (i+1) => step n (Siter n S0 i)
noncomputable def qsel (n : ℕ) (S0 : Finset ℕ) (i : ℕ) : ℕ :=
  (Siter n S0 i).max.getD 0
theorem Dwit_spec (n p : ℕ) (hn : n ∈ Acal) (hp : p.Prime) (hpn : p ∣ n) (hn0 : n ≠ 0) :
    Dwit n p ∣ n ∧ 1 < Dwit n p ∧ Dwit n p % p = 1 := by
  unfold Dwit;
  unfold Acal at hn; simp_all +decide [ SylowDivisor ] ;
  obtain ⟨ d, hd₁, hd₂, hd₃ ⟩ := hn p hp hpn; have := Finset.min_of_mem ( show d ∈ { d ∈ n.divisors | 1 < d ∧ d % p = 1 } from by aesop ) ; simp_all +decide [ Finset.min ] ;
  rcases this with ⟨ b, hb ⟩ ; rw [ hb ] ; simp +decide [ Option.getD ] ;
  have := Finset.mem_of_min hb; aesop;
theorem Dwit_not_dvd (n p : ℕ) (hn : n ∈ Acal) (hp : p.Prime) (hpn : p ∣ n) (hn0 : n ≠ 0) :
    ¬ p ∣ Dwit n p := by
  convert 𝔧.not.mpr _;
  rw [ Dwit_spec _ _ hn hp hpn hn0 |>.2.2 ] ; aesop
theorem valuation_bit (Q m D : ℕ) (hQ : Squarefree Q) (hm : m ≠ 0)
    (hD : D ∣ m * Q) (hD0 : D ≠ 0) :
    (∀ q ∈ Q.primeFactors, (D.factorization q) - ((Nat.gcd D m).factorization q) ≤ 1) ∧
      D = Nat.gcd D m * ∏ q ∈ Q.primeFactors, q ^ ((D.factorization q) - ((Nat.gcd D m).factorization q)) := by
  refine' ⟨ fun q hq => _, _ ⟩;
  · have := 𝓙 ( by aesop ) ( by aesop ) |>.2 hD ; simp_all +decide [ 𝓽 ] ;
    replace := this q; simp_all +decide [ 𝔳 ] ;
    have := hQ.natFactorization_le_one q; omega;
  · refine' ă _ _ _;
    · grind;
    · simp_all +decide [ 𝔟 ];
    · ext p; by_cases hp : p.Prime <;> simp_all +decide [ 𝔭, 𝔟 ] ;
      by_cases hpQ : p ∈ Q.primeFactors <;> simp_all +decide [ 𝔳, 𝔐 p ];
      rw [ Finset.sum_eq_zero ] <;> simp_all +decide;
      · have := 𝓙 ( by aesop ) ( by aesop ) |>.2 hD; simp_all +decide ;
        by_cases hQ0 : Q = 0 <;> simp_all +decide [ 𝓽 ];
        replace this := this p; simp_all +decide [ 𝓘 hpQ ] ;
      · intro x hx hxQ hQ0; rw [ Finsupp.single_apply ] ; aesop;
noncomputable def topR (n r : ℕ) : Finset ℕ :=
  ((n.primeFactors.sort (· ≥ ·)).take r).toFinset
noncomputable def qi (n r i : ℕ) : ℕ := qsel n (topR n r) i
noncomputable def rowPos (n r i : ℕ) : Prop :=
  (((Siter n (topR n r) i).erase (qi n r i)).filter (fun z => ¬ z ∣ Dwit n (qi n r i))).card
    < (((Siter n (topR n r) i).erase (qi n r i)).filter (fun z => z ∣ Dwit n (qi n r i))).card
noncomputable def Iplus (n r : ℕ) : Finset ℕ := (𝓓 (hr r)).filter (fun i => rowPos n r i)
noncomputable def Izero (n r : ℕ) : Finset ℕ := (𝓓 (hr r)).filter (fun i => ¬ rowPos n r i)
noncomputable def hplus (n r : ℕ) : ℕ := (Iplus n r).card
noncomputable def Esel (n r : ℕ) : Finset ℕ := Izero n r ∪ 𝔯 (hr r) (hr r + hplus n r)
noncomputable def Qr (n r : ℕ) : ℕ := ∏ j ∈ Esel n r, qi n r j
theorem Siter_subset (n r i : ℕ) : Siter n (topR n r) i ⊆ topR n r := by
  induction' i with i ih;
  · rfl;
  · simp_all +decide [ Siter, step ];
    grind
theorem topR_subset (n r : ℕ) : topR n r ⊆ n.primeFactors := by
  intro z hz
  simp [topR] at hz;
  exact 𝔸 ( α := ℕ ) ( fun x1 x2 => x2 ≤ x1 ) |>.1 ( List.mem_of_mem_take hz )
theorem topR_card (n r : ℕ) (hrn : r ≤ omegaCount n) : (topR n r).card = r := by
  set L := n.primeFactors.sort (· ≥ ·)
  have hL_nodup : L.Nodup := by
    exact đ _ _
  have hL_length : L.length = omegaCount n := by
    aesop;
  unfold topR
  rw [ List.toFinset_card_of_nodup ( hL_nodup.sublist ( List.take_sublist _ _ ) ), List.length_take, hL_length ]
  exact min_eq_left hrn
theorem step_card_ge (n : ℕ) (S : Finset ℕ) :
    S.card / 2 ≤ (step n S).card := by
  by_cases hS : S.Nonempty;
  · unfold step;
    split_ifs;
    have h_card : (𝒳 (fun r => r ∣ Dwit n (S.max' hS)) (S.erase (S.max' hS))).card + (𝒳 (fun r => ¬r ∣ Dwit n (S.max' hS)) (S.erase (S.max' hS))).card = S.card - 1 := by
      rw [ 𝔑, Finset.card_erase_of_mem ( 𝔊 _ hS ) ];
    grind;
  · aesop
theorem Siter_card_ge (n r i : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hi : i ≤ Nat.log 2 r) :
    2 ^ (Nat.log 2 r - i) ≤ (Siter n (topR n r) i).card := by
  induction' i with i ih <;> norm_num at *;
  · rw [ show Siter n ( topR n r ) 0 = topR n r from rfl, topR_card n r hrn ] ; exact 𝔆 2 ( by linarith );
  · rw [ show Nat.log 2 r - i = ( Nat.log 2 r - ( i + 1 ) ) + 1 by omega, pow_succ' ] at *;
    exact le_trans ( by omega ) ( step_card_ge _ _ )
theorem qi_mem_primeFactors (n r i : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hi : i < sr r) :
    qi n r i ∈ n.primeFactors := by
  refine' 𝖗 ( Siter_subset n r i ) _ |> 𝖗 ( topR_subset n r );
  have hq_in_Siter : qi n r i = (Siter n (topR n r) i).max.getD 0 := by
    rfl;
  have h_nonempty : (Siter n (topR n r) i).Nonempty := by
    have h_card : 2 ^ (Nat.log 2 r - i) ≤ (Siter n (topR n r) i).card := by
      apply Siter_card_ge n r i hr1 hrn (by
      exact 𝔏 ( by rw [ show sr r = 1 + Nat.log 2 r from rfl ] at hi; linarith ));
    exact 𝕻.mp ( lt_of_lt_of_le ( by positivity ) h_card );
  have := 𝖎 h_nonempty;
  obtain ⟨ a, ha ⟩ := this; simp_all +decide [ 𝓺 ] ;
  have := ē ha; aesop;
theorem qi_strictAnti (n r i : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hi : i + 1 < sr r) :
    qi n r (i+1) < qi n r i := by
  have h_subset : Siter n (topR n r) (i + 1) ⊆ (Siter n (topR n r) i).erase (qi n r i) := by
    unfold qi;
    unfold qsel;
    rw [ show Siter n ( topR n r ) ( i + 1 ) = step n ( Siter n ( topR n r ) i ) from rfl ] ; unfold step; split_ifs <;> simp_all +decide [ 𝔥 ] ;
    split_ifs <;> simp_all +decide [ Option.getD ];
    · cases h : ā ( Siter n ( topR n r ) i ) <;> simp_all +decide [ 𝔲 ];
      · simp_all +decide [ ā ];
      · intro x hx₁ hx₂ hx₃; contrapose! hx₁; simp_all +decide [ 𝓺 ] ;
        exact le_antisymm ( ġ ( fun x => x ) hx₂ ) ( ĝ _ _ fun x hx => WithBot.coe_le_coe.mp <| h ▸ 𝔱 ( f := WithBot.some ) hx );
    · cases h : ( Siter n ( topR n r ) i ).max <;> simp_all +decide [ 𝔲 ];
      · simp_all +decide [ ā ];
      · intro x hx₁ hx₂ hx₃; contrapose! hx₁; simp_all +decide [ 𝓺 ] ;
        exact le_antisymm ( ġ ( fun x => x ) hx₂ ) ( ĝ _ _ fun x hx => WithBot.coe_le_coe.mp <| h ▸ 𝔱 ( f := WithBot.some ) hx );
  have h_max_lt : ∀ {S T : Finset ℕ}, S ⊆ T.erase (T.max.getD 0) → S.Nonempty → S.max.getD 0 < T.max.getD 0 := by
    intro S T hST hS_nonempty
    have h_max_lt : ∀ x ∈ S, x < T.max.getD 0 := by
      intro x hx; have := hST hx; simp_all +decide [ 𝔥 ] ;
      have := Finset.le_max ( hST hx |>.2 ) ; cases h : T.max <;> simp_all +decide ;
      exact lt_of_le_of_ne this ( hST hx |>.1 );
    obtain ⟨ x, hx ⟩ := 𝖎 hS_nonempty;
    exact hx.symm ▸ h_max_lt x ( ē hx );
  apply h_max_lt h_subset;
  have := Siter_card_ge n r ( i + 1 ) hr1 hrn ( by linarith [ show sr r = 1 + Nat.log 2 r from rfl ] ) ; contrapose! this; aesop;
theorem two_hr_le_sr (r : ℕ) : 2 * hr r ≤ sr r := by
  exact Nat.mul_div_le _ _
theorem hplus_le_hr (n r : ℕ) : hplus n r ≤ hr r := by
  exact 𝕟 _ _ |> le_trans <| by simp +decide [ hr ] ;
theorem Esel_lt_sr (n r j : ℕ) (hj : j ∈ Esel n r) : j < sr r := by
  cases Finset.mem_union.mp hj;
  · exact lt_of_lt_of_le ( 𝒴.mp ( 𝒢.mp ‹_› |>.1 ) ) ( by linarith [ two_hr_le_sr r ] );
  · linarith [ 𝓏.mp ‹_›, hplus_le_hr n r, two_hr_le_sr r ]
theorem qi_lt_of_lt (n r j k : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n)
    (hjk : j < k) (hk : k < sr r) : qi n r k < qi n r j := by
  induction' hjk with k hk ih;
  · exact qi_strictAnti n r j hr1 hrn hk;
  · exact lt_trans ( qi_strictAnti n r k hr1 hrn hk ) ( ih ( Nat.lt_of_succ_lt hk ) )
theorem qi_prime (n r i : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hi : i < sr r) :
    (qi n r i).Prime := by
  exact 𝒩 ( qi_mem_primeFactors n r i hr1 hrn hi )
theorem qi_dvd (n r i : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hi : i < sr r) :
    qi n r i ∣ n := by
  exact 𝒼 ( qi_mem_primeFactors n r i hr1 hrn hi )
theorem qi_injOn_Esel (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) :
    Set.InjOn (qi n r) (Esel n r) := by
  intros j hj k hk h_eq;
  by_contra h_neq;
  cases lt_or_gt_of_ne h_neq <;> have := Esel_lt_sr n r j hj <;> have := Esel_lt_sr n r k hk <;> simp_all +decide;
  · exact absurd h_eq ( ne_of_gt ( qi_lt_of_lt n r j k hr1 hrn ‹_› ‹_› ) );
  · exact absurd h_eq ( ne_of_lt ( qi_lt_of_lt n r k j hr1 hrn ‹_› ‹_› ) )
theorem Esel_card (n r : ℕ) : (Esel n r).card = hr r := by
  have h_union_card : (Izero n r).card + (𝔯 (hr r) (hr r + hplus n r)).card = hr r := by
    simp +arith +decide [ Izero, Iplus, hplus ];
    rw [ add_comm, 𝔑 ] ; aesop;
  rw [ ← h_union_card, show Esel n r = Izero n r ∪ 𝔯 ( hr r ) ( hr r + hplus n r ) from rfl, Finset.card_union_of_disjoint ];
  exact 𝔴.mpr fun x hx₁ hx₂ => by linarith [ 𝓏.mp hx₂, 𝒴.mp ( 𝒢.mp hx₁ |>.1 ) ] ;
theorem Qr_squarefree (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) :
    Squarefree (Qr n r) := by
  have h_prod_squarefree (s : Finset ℕ) (hs : ∀ p ∈ s, 𝒽 p) : Squarefree (∏ p ∈ s, p) := by
    induction s using 𝔓 <;> simp_all +decide [ 𝔌 ];
    exact ⟨ 𝓴 fun p hp => hs.1.coprime_iff_not_dvd.mpr fun h => by have := 𝔕 hs.1 ( hs.2 p hp ) ; aesop, hs.1.squarefree ⟩;
  convert h_prod_squarefree ( ( Esel n r ).image ( qi n r ) ) _ using 1 <;> (try with_reducible_and_instances rfl);
  · rw [ 𝔦 ];
    · rfl;
    · grind +suggestions;
  · rintro p hp; obtain ⟨ j, hj, rfl ⟩ := 𝔒.mp hp; exact qi_prime n r j hr1 hrn ( Esel_lt_sr n r j hj ) ;
theorem Qr_omega (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) :
    omegaCount (Qr n r) = hr r := by
  have h_prime_factors : (Qr n r).primeFactors = (Esel n r).image (qi n r) := by
    convert Nat.primeFactors_prod _;
    · rw [ 𝔦 ];
      · rfl;
      · exact qi_injOn_Esel n r hr1 hrn;
    · simp +zetaDelta at *;
      exact fun x hx => qi_prime n r x hr1 hrn ( Esel_lt_sr n r x hx );
  convert congr_arg 𝕸 h_prime_factors using 1 <;> (try with_reducible_and_instances rfl);
  rw [ 𝕂 ( qi_injOn_Esel n r hr1 hrn ), Esel_card ]
theorem Qr_dvd (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (_hn0 : n ≠ 0) :
    Qr n r ∣ n := by
  refine' 𝕰 _ ( 𝓾 n );
  have h_prod_dvd : ∏ p ∈ (𝓪 (fun j => qi n r j) (Esel n r)), p ∣ ∏ p ∈ n.primeFactors, p := by
    apply_rules [ Finset.prod_dvd_prod_of_subset ];
    exact 𝕕.mpr fun j hj => qi_mem_primeFactors n r j hr1 hrn ( Esel_lt_sr n r j hj );
  rwa [ 𝔦 ( by exact fun x hx y hy hxy => by have := qi_injOn_Esel n r hr1 hrn; aesop ) ] at h_prod_dvd
theorem step_subset (n : ℕ) (S : Finset ℕ) : step n S ⊆ S := by
  unfold step;
  grind
theorem Siter_antitone (n r k l : ℕ) (hkl : k ≤ l) :
    Siter n (topR n r) l ⊆ Siter n (topR n r) k := by
  induction hkl <;> simp_all +decide [ Siter ];
  exact Finset.Subset.trans ( step_subset _ _ ) ‹_›
theorem qi_mem_Siter (n r j : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hj : j < sr r) :
    qi n r j ∈ Siter n (topR n r) j := by
  obtain ⟨q, hq⟩ : ∃ q, q ∈ Siter n (topR n r) j ∧ ∀ p ∈ Siter n (topR n r) j, p ≤ q := by
    refine' ⟨ 𝔲 _ _, 𝔊 _ _, fun p hp => 𝕀 _ _ hp ⟩;
    have := Siter_card_ge n r j hr1 hrn ( by linarith [ show j ≤ Nat.log 2 r from 𝔏 ( by linarith [ show sr r = 1 + Nat.log 2 r from rfl ] ) ] ) ; exact 𝕻.mp ( lt_of_lt_of_le ( by positivity ) this ) ;
  unfold qi;
  unfold qsel;
  rw [ 𝓺 ];
  rw [ show ( Siter n ( topR n r ) j ).sup WithBot.some = ↑q from ?_ ];
  · exact hq.1;
  · exact le_antisymm ( 𝖅 fun x hx => WithBot.coe_le_coe.mpr ( hq.2 x hx ) ) ( 𝔱 ( f := WithBot.some ) hq.1 )
theorem zero_row_later_not_dvd (n r i j : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n)
    (hij : i < j) (hj : j < sr r) (hzero : ¬ rowPos n r i) :
    ¬ qi n r j ∣ Dwit n (qi n r i) := by
  have hi_ne : (Siter n (topR n r) i).Nonempty := by
    exact Set.nonempty_of_mem ( qi_mem_Siter n r i hr1 hrn ( by linarith ) );
  unfold rowPos at hzero; simp_all +decide ;
  have h_mem : qi n r j ∈ Siter n (topR n r) (i + 1) := by
    exact Siter_antitone _ _ _ _ ( by linarith ) ( qi_mem_Siter _ _ _ hr1 hrn hj );
  have h_mem : qi n r j ∈ step n (Siter n (topR n r) i) := by
    exact h_mem;
  unfold step at h_mem; simp_all +decide ;
  have h_mem : qi n r i = (Siter n (topR n r) i).max' hi_ne := by
    unfold qi qsel;
    rw [ 𝓺 ];
    rw [ show ( Siter n ( topR n r ) i ).sup WithBot.some = WithBot.some ( 𝔲 _ hi_ne ) from ?_ ];
    · rfl;
    · exact le_antisymm ( 𝖅 fun x hx => WithBot.coe_le_coe.mpr <| 𝕀 _ _ hx ) ( 𝔱 ( f := WithBot.some ) <| 𝔊 _ hi_ne );
  split_ifs at * <;> simp_all +decide [ Finset.mem_erase, 𝒢 ];
  linarith
theorem pos_row_later_dvd (n r i j : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n)
    (hij : i < j) (hj : j < sr r) (hpos : rowPos n r i) :
    qi n r j ∣ Dwit n (qi n r i) := by
  unfold rowPos at hpos;
  have h_step : step n (Siter n (topR n r) i) = ((Siter n (topR n r) i).erase (qi n r i)).filter (fun z => z ∣ Dwit n (qi n r i)) := by
    unfold step;
    have h_max : (Siter n (topR n r) i).Nonempty := by
      contrapose! hpos; aesop;
    have h_max_eq : (Siter n (topR n r) i).max' h_max = qi n r i := by
      have h_max_eq : (Siter n (topR n r) i).max' h_max = (Siter n (topR n r) i).max.getD 0 := by
        rw [ 𝓺 ];
        rw [ show ( Siter n ( topR n r ) i ).sup WithBot.some = ↑ ( 𝔲 ( Siter n ( topR n r ) i ) h_max ) from ?_ ];
        · rfl;
        · exact le_antisymm ( 𝖅 fun x hx => WithBot.coe_le_coe.mpr <| 𝕀 _ _ hx ) ( 𝔱 ( f := WithBot.some ) <| 𝔊 _ h_max );
      exact h_max_eq;
    aesop;
  have h_mem_step : qi n r j ∈ step n (Siter n (topR n r) i) := by
    apply Siter_antitone n r (i + 1) j (by linarith) (qi_mem_Siter n r j hr1 hrn hj);
  aesop
noncomputable def bvec (n r m j : ℕ) : ℕ := if qi n r j ∣ m then qi n r j else 0
noncomputable def avec (n r m i : ℕ) : ℕ := Nat.gcd (Dwit n (qi n r i)) m
noncomputable def epsv (n r m i k : ℕ) : ℕ :=
  (Dwit n (qi n r i)).factorization (qi n r k) - (avec n r m i).factorization (qi n r k)
theorem Qr_primeFactors (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) :
    (Qr n r).primeFactors = (Esel n r).image (qi n r) := by
  have h_image : Qr n r = ∏ j ∈ Esel n r, qi n r j := by
    rfl;
  have h_prime_factors : ∀ {S : Finset ℕ}, (∀ j ∈ S, (qi n r j).Prime) → (∏ j ∈ S, qi n r j).primeFactors = S.image (fun j => qi n r j) := by
    intros S hS; induction S using 𝔓 <;> simp_all +decide ;
    rw [ 𝕫, ‹ ( ∏ j ∈ _, qi n r j |> 𝔖 ) = _ › ] <;> simp_all +decide [ 𝔝, 𝔟 ];
  exact h_image.symm ▸ h_prime_factors fun j hj => qi_prime n r j hr1 hrn ( Esel_lt_sr n r j hj )
theorem n_eq_m_mul_Qr (n r m : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hn0 : n ≠ 0)
    (hm : m = n / Qr n r) : n = m * Qr n r := by
  rw [ hm, 𝓧 ( Qr_dvd n r hr1 hrn hn0 ) ]
theorem epsv_zero_of_ge (n r m i k : ℕ) (hn : n ∈ Acal) (hr2 : 2 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hi : i < hr r) (hzero : ¬ rowPos n r i)
    (hk : k ∈ Esel n r) (hik : i ≤ k) : epsv n r m i k = 0 := by
  refine' Nat.sub_eq_zero_of_le _;
  by_cases h : qi n r k ∣ Dwit n ( qi n r i ) <;> simp_all +decide [ 𝓘 ];
  by_cases hik' : i < k;
  · exact absurd h ( zero_row_later_not_dvd n r i k ( by linarith ) hrn hik' ( by linarith [ Esel_lt_sr n r k hk ] ) hzero );
  · cases eq_or_lt_of_le hik <;> simp_all +decide;
    exact absurd h ( Dwit_not_dvd n ( qi n r k ) hn ( qi_prime n r k ( by linarith ) hrn ( by linarith [ two_hr_le_sr r ] ) ) ( qi_dvd n r k ( by linarith ) hrn ( by linarith [ two_hr_le_sr r ] ) ) hn0 )
theorem zero_row_recovery (n r m i : ℕ) (hn : n ∈ Acal) (hr2 : 2 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hm : m = n / Qr n r) (hi : i < hr r) (hzero : ¬ rowPos n r i) :
    Dwit n (qi n r i)
      = avec n r m i * ∏ k ∈ (Esel n r).filter (· < i), (qi n r k) ^ (epsv n r m i k) := by
  have h_val : Nat.gcd (Dwit n (qi n r i)) m * ∏ k ∈ Esel n r, qi n r k ^ epsv n r m i k = Dwit n (qi n r i) := by
    have := valuation_bit (Qr n r) m (Dwit n (qi n r i)) (Qr_squarefree n r (by linarith) (by linarith)) (by
    linarith [ 𝔉 ( show n ≥ Qr n r from 𝒹 ( 𝒦 hn0 ) ( Qr_dvd n r ( by linarith ) ( by linarith ) ( by aesop ) ) ) ( 𝒦 ( show Qr n r ≠ 0 from 𝒱 <| 𝒦 <| by intros h; have := Qr_squarefree n r ( by linarith ) ( by linarith ) ; aesop ) ) ]) (by
    rw [ hm, 𝓧 ];
    · exact Dwit_spec n ( qi n r i ) hn ( qi_prime n r i ( by linarith ) hrn ( by linarith [ hr2, hrn, hi, hr r, sr r, two_hr_le_sr r ] ) ) ( qi_dvd n r i ( by linarith ) hrn ( by linarith [ hr2, hrn, hi, hr r, sr r, two_hr_le_sr r ] ) ) hn0 |>.1;
    · exact Qr_dvd n r ( by linarith ) ( by linarith ) hn0) (by
    exact 𝒱 ( 𝒾 ( Dwit_spec n ( qi n r i ) hn ( qi_prime n r i ( by linarith ) ( by linarith ) ( by linarith [ show hr r ≤ sr r from 𝓄 _ _ ] ) ) ( qi_dvd n r i ( by linarith ) ( by linarith ) ( by linarith [ show hr r ≤ sr r from 𝓄 _ _ ] ) ) hn0 |>.1 ) ( 𝒦 hn0 ) ));
    rw [ Qr_primeFactors n r ( by linarith ) ( by linarith ), 𝔦 ] at this;
    · exact this.2.symm;
    · exact qi_injOn_Esel n r ( by linarith ) ( by linarith );
  refine h_val.symm.trans ?_
  congr 1
  symm
  refine' Finset.prod_subset (f := fun k => qi n r k ^ epsv n r m i k) _ _ <;> intro k hk <;> simp_all +decide;
  exact fun h => Or.inr <| epsv_zero_of_ge n r ( n / Qr n r ) i k hn hr2 hrn hn0 hi hzero hk h
noncomputable def Fsel (n r m : ℕ) : Finset ℕ :=
  (𝔯 (hr r) (hr r + hplus n r)).filter (fun f => ¬ qi n r f ∣ m)
noncomputable def Pval (n r m : ℕ) : ℕ := ∏ f ∈ Fsel n r m, qi n r f
noncomputable def Cval (n r m i : ℕ) : ℕ :=
  avec n r m i * ∏ k ∈ (Esel n r) \ (Fsel n r m), (qi n r k) ^ (epsv n r m i k)
noncomputable def Rval (n r : ℕ) : ℕ := ∏ i ∈ Iplus n r, qi n r i
theorem vQr_eq_one (n r k : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hk : k ∈ Esel n r) :
    (Qr n r).factorization (qi n r k) = 1 := by
  convert Nat.factorization_eq_one_of_squarefree _ _ _;
  · exact Qr_squarefree n r hr1 hrn;
  · exact qi_prime n r k hr1 hrn ( Esel_lt_sr n r k hk );
  · exact 𝕚 _ hk
theorem vn_eq (n r m k : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hn0 : n ≠ 0)
    (hm : m = n / Qr n r) (hk : k ∈ Esel n r) :
    n.factorization (qi n r k) = m.factorization (qi n r k) + 1 := by
  convert congr_arg ( fun x : ℕ => x.factorization ( qi n r k ) ) ( n_eq_m_mul_Qr n r m hr1 hrn hn0 hm ) using 1 <;> (try with_reducible_and_instances rfl);
  rw [ 𝓽 ] <;> norm_num [ hn0, hm, Qr_squarefree ];
  · rw [ vQr_eq_one n r k hr1 hrn hk ];
  · exact ⟨ 𝒱 ( 𝒾 ( Qr_dvd n r hr1 hrn hn0 ) ( 𝒦 hn0 ) ), 𝒹 ( 𝒦 hn0 ) ( Qr_dvd n r hr1 hrn hn0 ) ⟩;
  · exact 𝓠.mpr fun x hx => 𝒱 <| 𝓃 <| qi_mem_primeFactors n r x hr1 hrn <| Esel_lt_sr n r x hx
theorem Dwit_prod_eq (n r m i : ℕ) (hn : n ∈ Acal) (hr2 : 2 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hm : m = n / Qr n r) (hi : i < sr r) :
    Dwit n (qi n r i) = avec n r m i * ∏ k ∈ Esel n r, (qi n r k) ^ (epsv n r m i k) := by
  convert valuation_bit _ _ _ _ _ _ _ |> And.right using 1 <;> (try with_reducible_and_instances rfl);
  rotate_left;
  exact Qr n r;
  exact m;
  · exact Qr_squarefree n r ( by linarith ) ( by linarith );
  · exact hm.symm ▸ 𝒱 ( 𝔉 ( 𝒹 ( 𝒦 hn0 ) ( Qr_dvd n r ( by linarith ) ( by linarith ) hn0 ) ) ( 𝒦 ( by
      exact 𝓠.mpr fun x hx => 𝔝 ( qi_prime n r x ( by linarith ) ( by linarith ) ( by linarith [ Esel_lt_sr n r x hx ] ) ) ) ) );
  · convert Dwit_spec n ( qi n r i ) hn ( qi_prime n r i ( by linarith ) ( by linarith ) hi ) ( qi_dvd n r i ( by linarith ) ( by linarith ) hi ) hn0 |> And.left using 1 <;> (try with_reducible_and_instances rfl);
    rw [ hm, 𝓧 ( Qr_dvd n r ( by linarith ) ( by linarith ) hn0 ) ];
  · exact 𝒱 ( 𝒾 ( Dwit_spec n ( qi n r i ) hn ( qi_prime n r i ( by linarith ) ( by linarith ) hi ) ( qi_dvd n r i ( by linarith ) ( by linarith ) hi ) hn0 |>.1 ) ( 𝒦 hn0 ) );
  · rw [ Qr_primeFactors ];
    · rw [ 𝔦 ];
      · rfl;
      · exact qi_injOn_Esel n r ( by linarith ) ( by linarith );
    · linarith;
    · linarith
theorem epsv_one_of_F (n r m i f : ℕ) (hn : n ∈ Acal) (hr2 : 2 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hm : m = n / Qr n r) (hi : i ∈ Iplus n r) (hf : f ∈ Fsel n r m) :
    epsv n r m i f = 1 := by
  refine' tsub_eq_of_eq_add _;
  have h_factorization_D : (Dwit n (qi n r i)).factorization (qi n r f) = 1 := by
    have h_factorization_Dwit : qi n r f ∣ Dwit n (qi n r i) := by
      apply pos_row_later_dvd n r i f (by linarith) (by linarith) (by
      simp_all +decide [ Fsel, Iplus ];
      linarith) (by
      exact Esel_lt_sr n r f ( 𝓸 _ ( 𝓏.mpr ⟨ 𝓏.mp ( 𝒢.mp hf |>.1 ) |>.1, 𝓏.mp ( 𝒢.mp hf |>.1 ) |>.2 ⟩ ) )) (by
      exact 𝒢.mp hi |>.2);
    have h_factorization_Dwit_le : (Dwit n (qi n r i)).factorization (qi n r f) ≤ 1 := by
      have h_factorization_Dwit_le : (Dwit n (qi n r i)).factorization (qi n r f) ≤ (n.factorization (qi n r f)) := by
        have h_factorization_Dwit_le : Dwit n (qi n r i) ∣ n := by
          apply (Dwit_spec n (qi n r i) hn (qi_prime n r i (by linarith) (by linarith) (by
          exact lt_of_lt_of_le ( 𝒴.mp ( 𝒢.mp hi |>.1 ) ) ( 𝓄 _ _ ))) (qi_dvd n r i (by linarith) (by linarith) (by
          exact lt_of_lt_of_le ( 𝒴.mp ( 𝒢.mp hi |>.1 ) ) ( 𝓄 _ _ ))) hn0).left;
        exact 𝓙 ( by aesop ) ( by aesop ) |>.2 h_factorization_Dwit_le _;
      have h_factorization_m : m.factorization (qi n r f) = 0 := by
        exact 𝓘 fun h => 𝒢.mp hf |>.2 h;
      linarith [ vn_eq n r m f ( by linarith ) ( by linarith ) hn0 hm ( by
        exact 𝓸 _ ( 𝓏.mpr ⟨ by linarith [ 𝓏.mp ( 𝒢.mp hf |>.1 ) ], by linarith [ 𝓏.mp ( 𝒢.mp hf |>.1 ) ] ⟩ ) ) ];
    refine' le_antisymm h_factorization_Dwit_le ( 𝒦 _ );
    simp_all +decide [ 𝖀 ];
    exact ⟨ qi_prime n r f ( by linarith ) ( by linarith ) ( by
      exact Esel_lt_sr n r f ( 𝓸 _ ( 𝓏.mpr ⟨ by linarith [ 𝓏.mp ( 𝒢.mp hf |>.1 ) ], by linarith [ 𝓏.mp ( 𝒢.mp hf |>.1 ), hplus_le_hr n r ] ⟩ ) ) ), by
      exact 𝒱 ( 𝒾 ( Dwit_spec n ( qi n r i ) hn ( qi_prime n r i ( by linarith ) ( by linarith ) ( by
        exact lt_of_lt_of_le ( 𝒴.mp ( 𝒢.mp hi |>.1 ) ) ( 𝓄 _ _ ) ) ) ( qi_dvd n r i ( by linarith ) ( by linarith ) ( by
        exact lt_of_lt_of_le ( 𝒴.mp ( 𝒢.mp hi |>.1 ) ) ( 𝓄 _ _ ) ) ) hn0 |>.1 ) ( 𝒦 hn0 ) ) ⟩;
  simp_all +decide [ Fsel ];
  exact 𝓘 ( fun h => hf.2 <| 𝕰 h <| 𝓷 _ _ )
theorem positive_common_product (n r m i : ℕ) (hn : n ∈ Acal) (hr2 : 2 ≤ r)
    (hrn : r ≤ omegaCount n) (hn0 : n ≠ 0) (hm : m = n / Qr n r) (hi : i ∈ Iplus n r) :
    Dwit n (qi n r i) = Pval n r m * Cval n r m i := by
  convert Dwit_prod_eq n r m i hn hr2 hrn hn0 hm _ using 1 <;> (try with_reducible_and_instances rfl);
  · rw [ ← 𝕲 <| show Fsel n r m ⊆ Esel n r from ?_ ];
    · simp +decide [ Pval, Cval, mul_comm, mul_left_comm ];
      exact Or.inl <| Or.inl <| 𝓳 rfl fun x hx => by rw [ epsv_one_of_F n r m i x hn hr2 hrn hn0 hm hi hx ] ; norm_num;
    · exact fun x hx => 𝓸 _ <| 𝓏.mpr ⟨ 𝓏.mp ( 𝒢.mp hx |>.1 ) |>.1, 𝓏.mp ( 𝒢.mp hx |>.1 ) |>.2 ⟩;
  · exact lt_of_lt_of_le ( 𝒴.mp ( 𝒢.mp hi |>.1 ) ) ( 𝓄 _ _ )
theorem Cval_coprime (n r m i : ℕ) (hn : n ∈ Acal) (hr2 : 2 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hm : m = n / Qr n r) (hi : i ∈ Iplus n r) :
    𝒪 (Cval n r m i) (qi n r i) := by
  refine' 𝔣 ( 𝔮 ( qi_prime n r i ( by linarith ) ( by linarith ) ( by
    exact lt_of_lt_of_le ( 𝒴.mp ( 𝒢.mp hi |>.1 ) ) ( 𝓄 _ _ ) |> lt_of_lt_of_le <| ĉ _ ) ) |>.2 _ );
  refine' ł ( qi_prime n r i ( by linarith ) ( by linarith ) ( by
    exact lt_of_lt_of_le ( 𝒴.mp ( 𝒢.mp hi |>.1 ) ) ( 𝓄 _ _ ) |> lt_of_lt_of_le <| ĉ _ ) ) _ _;
  · refine' fun h => _;
    exact Dwit_not_dvd n ( qi n r i ) hn ( qi_prime n r i ( by linarith ) ( by linarith ) ( by
      exact lt_of_lt_of_le ( 𝒴.mp ( 𝒢.mp hi |>.1 ) ) ( 𝓄 _ _ ) ) ) ( qi_dvd n r i ( by linarith ) ( by linarith ) ( by
      exact lt_of_lt_of_le ( 𝒴.mp ( 𝒢.mp hi |>.1 ) ) ( 𝓄 _ _ ) ) ) hn0 ( 𝕰 h ( 𝕼 _ _ ) );
  · rw [ 𝓮 ] <;> norm_num;
    · refine' 𝓴 fun k hk => _;
      by_cases hik : i = k;
      · simp_all +decide [ Iplus, Izero, Esel ];
        linarith;
      · refine' Ŀ _ _;
        have h_distinct : ∀ j k, j < sr r → k < sr r → j ≠ k → qi n r j ≠ qi n r k := by
          intros j k hj hk hneq;
          cases lt_or_gt_of_ne hneq <;> [ exact ne_of_gt ( qi_lt_of_lt n r j k ( by linarith ) ( by linarith ) ‹_› ‹_› ) ; exact ne_of_lt ( qi_lt_of_lt n r k j ( by linarith ) ( by linarith ) ‹_› ‹_› ) ];
        exact 𝕌.mpr ( by have := h_distinct i k ( by linarith [ 𝒴.mp ( 𝒢.mp hi |>.1 ), two_hr_le_sr r ] ) ( by linarith [ Esel_lt_sr n r k ( 𝕓.mp hk |>.1 ), two_hr_le_sr r ] ) hik; have := 𝕄 ( qi_prime n r i ( by linarith ) ( by linarith ) ( by linarith [ 𝒴.mp ( 𝒢.mp hi |>.1 ), two_hr_le_sr r ] ) ) ( qi_prime n r k ( by linarith ) ( by linarith ) ( by linarith [ Esel_lt_sr n r k ( 𝕓.mp hk |>.1 ), two_hr_le_sr r ] ) ) ; tauto );
    · exact qi_prime n r i ( by linarith ) ( by linarith ) ( by
        exact lt_of_lt_of_le ( 𝒴.mp ( 𝒢.mp hi |>.1 ) ) ( 𝓄 _ _ ) |> lt_of_lt_of_le <| ĉ _ )
noncomputable def kappav (n r i : ℕ) : ℕ :=
  ((Dwit n (qi n r i) - 1).primeFactors.sort (· ≤ ·)).idxOf (qi n r i)
theorem qi_dvd_Dwit_sub_one (n r i : ℕ) (hn : n ∈ Acal) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hi : i < sr r) : qi n r i ∣ Dwit n (qi n r i) - 1 := by
  obtain ⟨d, hd⟩ := Dwit_spec n (qi n r i) hn (qi_prime n r i hr1 hrn hi) (qi_dvd n r i hr1 hrn hi) hn0;
  exact ⟨ Dwit n ( qi n r i ) / qi n r i, Nat.sub_eq_of_eq_add <| by linarith [ 𝕡 ( Dwit n ( qi n r i ) ) ( qi n r i ) ] ⟩
theorem kappa_recovery (n r i : ℕ) (hn : n ∈ Acal) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hi : i < sr r) :
    qi n r i = ((Dwit n (qi n r i) - 1).primeFactors.sort (· ≤ ·)).getD (kappav n r i) 0 := by
  have hmem : qi n r i ∈ ((Dwit n (qi n r i) - 1).primeFactors.sort (· ≤ ·)) := by
    rw [ 𝔸 ]
    exact 𝔹.mpr ⟨ qi_prime n r i hr1 hrn hi, qi_dvd_Dwit_sub_one n r i hn hr1 hrn hn0 hi, 𝔎 ( by linarith [ Dwit_spec n ( qi n r i ) hn ( qi_prime n r i hr1 hrn hi ) ( qi_dvd n r i hr1 hrn hi ) hn0 ] ) ⟩
  have hlt := 𝕔.mpr hmem
  unfold kappav
  rw [ List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt ]
theorem Pval_lt_Rval (n r m : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n)
    (hne : (Iplus n r).Nonempty) : Pval n r m < Rval n r := by
  obtain ⟨iM, hiM⟩ : ∃ iM, iM ∈ Iplus n r ∧ ∀ i ∈ Iplus n r, i ≤ iM := by
    exact ⟨ 𝔲 _ hne, 𝔊 _ hne, fun i hi => 𝕀 _ _ hi ⟩
  set a := qi n r iM
  have ha_prime : 𝒽 a := by
    apply qi_prime n r iM hr1 hrn (by
    exact 𝒴.mp ( 𝒢.mp hiM.1 |>.1 ) |> lt_of_lt_of_le <| by linarith [ show hr r ≤ sr r from by linarith [ two_hr_le_sr r ] ] ;)
  have ha_ge_two : 2 ≤ a := by
    exact ha_prime.two_le;
  have h_chain : Pval n r m ≤ (a - 1) ^ (Fsel n r m).card ∧ (a - 1) ^ (Fsel n r m).card ≤ (a - 1) ^ (Iplus n r).card ∧ (a - 1) ^ (Iplus n r).card < a ^ (Iplus n r).card ∧ a ^ (Iplus n r).card ≤ Rval n r := by
    refine' ⟨ _, _, _, _ ⟩;
    · have hP_le : ∀ f ∈ Fsel n r m, qi n r f ≤ a - 1 := by
        intros f hf
        have h_f_lt_a : qi n r f < a := by
          apply qi_lt_of_lt n r iM f hr1 hrn;
          · grind +locals;
          · exact Esel_lt_sr n r f ( 𝓸 _ ( 𝒢.mp hf |>.1 ) )
        exact Nat.le_sub_one_of_lt h_f_lt_a;
      exact le_trans ( 𝓰 hP_le ) ( by norm_num );
    · exact Nat.pow_le_pow_right ( ě ha_ge_two ) ( by simpa using 𝓑 ( show Fsel n r m ⊆ 𝔯 ( hr r ) ( hr r + hplus n r ) from 𝕤 _ _ ) |> le_trans <| by simp +decide [ hplus ] );
    · gcongr ; omega;
    · have h_prod_ge_a_pow : ∀ i ∈ Iplus n r, qi n r i ≥ a := by
        intros i hi
        have h_le : i ≤ iM := hiM.right i hi
        have h_lt : i < sr r := by
          exact lt_of_lt_of_le ( 𝒴.mp ( 𝒢.mp hi |>.1 ) ) ( 𝓄 _ _ )
        have h_lt_iM : iM < sr r := by
          exact 𝒴.mp ( 𝒢.mp hiM.1 |>.1 ) |> lt_of_lt_of_le <| by linarith [ show hr r ≤ sr r from by exact 𝓄 _ _ ] ;
        exact (by
        exact if h : i = iM then h.symm ▸ le_rfl else le_of_lt ( qi_lt_of_lt n r i iM hr1 hrn ( lt_of_le_of_ne h_le h ) h_lt_iM ));
      exact le_trans ( by norm_num ) ( 𝓰 h_prod_ge_a_pow );
  linarith
theorem Izero_eq_sdiff (n r : ℕ) : Izero n r = 𝓓 (hr r) \ Iplus n r := by
  unfold Izero Iplus; ext; aesop;
theorem Esel_congr (n n' r : ℕ) (hIp : Iplus n r = Iplus n' r) : Esel n r = Esel n' r := by
  unfold Esel;
  simp_all +decide [ Izero, hplus ];
  unfold Iplus at hIp;
  simp_all +decide [ 𝓯 ];
  grind
theorem Fsel_congr (n n' r m : ℕ) (hr2 : 2 ≤ r) (_hrn : r ≤ omegaCount n) (hrn' : r ≤ omegaCount n')
    (hIp : Iplus n r = Iplus n' r) (hb : ∀ j, j < sr r → bvec n r m j = bvec n' r m j) :
    Fsel n r m = Fsel n' r m := by
  unfold Fsel;
  simp_all +decide [ 𝓯 ];
  intro a; specialize hb a; simp_all +decide [ bvec ] ;
  by_cases ha : a < sr r <;> simp_all +decide [ hplus ];
  · split_ifs at hb <;> simp_all +decide;
    · exact absurd hb.symm ( 𝔝 ( qi_prime n' r a ( by linarith ) ( by linarith ) ( by linarith ) ) );
    · exact fun h => by rw [ show Iplus n r = Iplus n' r from Finset.ext hIp ] ;
  · have h_card : (Iplus n r).card ≤ hr r ∧ (Iplus n' r).card ≤ hr r := by
      exact ⟨ hplus_le_hr n r, hplus_le_hr n' r ⟩;
    have h_eq : a ≥ hr r + hr r := by
      exact le_trans ( by linarith [ two_hr_le_sr r ] ) ha;
    grind
theorem qi_recon_eq (n n' r m t : ℕ)
    (hn : n ∈ Acal) (hn' : n' ∈ Acal) (hr2 : 2 ≤ r) (ht : omegaCount n = t) (ht' : omegaCount n' = t)
    (hrt : r ≤ t) (hn0 : n ≠ 0) (hn0' : n' ≠ 0)
    (hmn : m = n / Qr n r) (hmn' : m = n' / Qr n' r)
    (hIp : Iplus n r = Iplus n' r)
    (hb : ∀ j, j < sr r → bvec n r m j = bvec n' r m j)
    (ha : ∀ i, i < hr r → avec n r m i = avec n' r m i)
    (he : ∀ i k, i < hr r → k ∈ Esel n r → epsv n r m i k = epsv n' r m i k)
    (hkap : ∀ i, i < hr r → kappav n r i = kappav n' r i) :
    ∀ k, k ∈ Esel n r → k ∉ Fsel n r m → qi n r k = qi n' r k := by
  intro k hk_mem hk_not_in_Fsel; induction' k using Nat.strong_induction_on with k ih; rcases lt_or_ge k ( hr r ) with hk_lt | hk_ge;
  · 
    have h_prod_eq : ∏ j ∈ (Esel n r).filter (· < k), (qi n r j) ^ (epsv n r m k j) = ∏ j ∈ (Esel n r).filter (· < k), (qi n' r j) ^ (epsv n' r m k j) := by
      refine' 𝓳 rfl fun j hj => _;
      by_cases hj_in_Fsel : j ∈ Fsel n r m <;> simp_all +decide [ Fsel ];
      lia;
    have h_simp : Dwit n (qi n r k) = Dwit n' (qi n' r k) := by
      convert zero_row_recovery n r m k hn hr2 ( by linarith ) hn0 hmn hk_lt ( by
        grind +locals ) using 1 <;> (try with_reducible_and_instances rfl);
      convert zero_row_recovery n' r m k hn' hr2 ( by linarith ) hn0' hmn' hk_lt ( by
        unfold Esel at hk_mem; simp_all +decide [ Izero_eq_sdiff ] ;
        contrapose! hk_mem; simp_all +decide [ Iplus ] ; ) using 1 <;> (try with_reducible_and_instances rfl);
      rw [ ha k hk_lt, h_prod_eq, Esel_congr n n' r hIp ];
    rw [ kappa_recovery n r k hn ( by linarith ) ( by linarith ) hn0 ( by linarith [ Esel_lt_sr n r k hk_mem ] ), kappa_recovery n' r k hn' ( by linarith ) ( by linarith ) hn0' ( by linarith [ Esel_lt_sr n r k hk_mem ] ) ] ; aesop ( simp_config := { singlePass := true } ) ;
  · 
    have hk_div_m : qi n r k ∣ m := by
      grind +locals;
    have hq := qi_prime n r k (by omega) (by omega) (Esel_lt_sr n r k hk_mem)
    specialize hb k ( Esel_lt_sr n r k hk_mem ) ; simp_all +decide [ bvec ] ;
    intro hd; exfalso; first | (rw [ if_neg hd ] at hb; exact hq.ne_zero hb) | (rw [ if_neg hd ] at hq; exact Nat.not_prime_zero hq)
theorem qi_dvd_m_of_notMem (n r m i : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hn0 : n ≠ 0)
    (hm : m = n / Qr n r) (hi : i < sr r) (hni : i ∉ Esel n r) : qi n r i ∣ m := by
  have h_div_m : qi n r i ∣ n ∧ ¬ qi n r i ∣ Qr n r := by
    refine' ⟨ _, _ ⟩;
    · exact qi_dvd n r i hr1 hrn hi;
    · rw [ 𝓮 ];
      · rw [ Classical.not_not, Nat.coprime_comm ];
        refine' 𝕐 _;
        intro j hj
        have hne : qi n r j ≠ qi n r i := by
          intro h
          have hji : j ≠ i := fun hh => hni (hh ▸ hj)
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · exact absurd h (ne_of_gt (qi_lt_of_lt n r j i hr1 hrn hlt hi))
          · exact absurd h (ne_of_lt (qi_lt_of_lt n r i j hr1 hrn hgt (Esel_lt_sr n r j hj)))
        exact (𝕄 (qi_prime n r j hr1 hrn (Esel_lt_sr n r j hj)) (qi_prime n r i hr1 hrn hi)).2 hne;
      · exact qi_prime n r i hr1 hrn hi;
  rw [ hm, 𝔨 ];
  · exact 𝕦 ( 𝔣 <| 𝔮 ( qi_prime n r i hr1 hrn hi ) |>.2 h_div_m.2 ) ( Qr_dvd n r hr1 hrn hn0 ) h_div_m.1;
  · exact Qr_dvd n r hr1 hrn hn0
theorem qi_eq_Iplus (n n' r m : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hrn' : r ≤ omegaCount n')
    (hn0 : n ≠ 0) (hn0' : n' ≠ 0) (hmn : m = n / Qr n r) (hmn' : m = n' / Qr n' r)
    (hIp : Iplus n r = Iplus n' r) (hb : ∀ j, j < sr r → bvec n r m j = bvec n' r m j)
    (i : ℕ) (hi : i ∈ Iplus n r) : qi n r i = qi n' r i := by
  by_cases hi' : i < sr r <;> simp_all +decide [ bvec ];
  · have h_not_mem_Esel : i ∉ Esel n r ∧ i ∉ Esel n' r := by
      simp_all +decide [ Esel, Izero ];
      simp_all +decide [ 𝓯, Iplus ];
    have h1 := qi_dvd_m_of_notMem n r (n / Qr n r) i hr1 hrn hn0 rfl hi' h_not_mem_Esel.1
    have h2 := qi_dvd_m_of_notMem n' r (n / Qr n r) i hr1 hrn' hn0' hmn.symm hi' h_not_mem_Esel.2
    have h3 := hb i hi'
    simpa [h1, h2] using h3
  · contrapose! hi';
    exact lt_of_lt_of_le ( 𝒴.mp ( 𝒢.mp hi |>.1 ) ) ( 𝓄 _ _ )
theorem Cval_eq_Iplus (n n' r m : ℕ) (hr1 : 1 ≤ r) (_hrn : r ≤ omegaCount n) (hrn' : r ≤ omegaCount n')
    (hIp : Iplus n r = Iplus n' r) (hb : ∀ j, j < sr r → bvec n r m j = bvec n' r m j)
    (ha : ∀ i, i < hr r → avec n r m i = avec n' r m i) (he : ∀ i k, i < hr r → k ∈ Esel n r → epsv n r m i k = epsv n' r m i k)
    (hqi : ∀ k, k ∈ Esel n r → k ∉ Fsel n r m → qi n r k = qi n' r k)
    (_hr2 : 2 ≤ r) (i : ℕ) (hi : i ∈ Iplus n r) : Cval n r m i = Cval n' r m i := by
  apply congr_arg₂ _ (ha i (by
  exact 𝒴.mp ( 𝒢.mp hi |>.1 ))) (Finset.prod_bij (fun k hk => k) (by
  simp_all +decide;
  intro k hk hk'; rw [ Esel_congr n n' r hIp ] at *; simp_all +decide [ Fsel ] ;
  intro hk'' hk'''; specialize hqi k hk hk'; simp_all +decide [ bvec ] ;
  exact hk' ( by linarith [ show hplus n r = hplus n' r from by rw [ show hplus n r = ( Iplus n r ).card from rfl, show hplus n' r = ( Iplus n' r ).card from rfl, hIp ] ] )) (by
  grind) (by
  simp +zetaDelta at *;
  intro k hk hk'; rw [ Esel_congr n n' r hIp ] at *; simp_all +decide [ Fsel ] ;
  contrapose! hb;
  use k; simp_all +decide [ bvec ] ;
  exact ⟨ by linarith [ show hr r + hplus n r ≤ sr r from by linarith [ two_hr_le_sr r, hplus_le_hr n r ] ], hk' ( by linarith [ show hr r + hplus n r = hr r + hplus n' r from by rw [ show hplus n r = hplus n' r from by { unfold hplus; aesop } ] ] ), Ne.symm <| 𝒱 <| 𝕢 <| qi_prime n' r k hr1 hrn' <| by linarith [ show hr r + hplus n r ≤ sr r from by linarith [ two_hr_le_sr r, hplus_le_hr n r ] ] ⟩) (by
  grind +locals))
theorem Pval_congr_mod (n n' r m : ℕ) (hn : n ∈ Acal) (hn' : n' ∈ Acal) (hr2 : 2 ≤ r)
    (hrn : r ≤ omegaCount n) (hrn' : r ≤ omegaCount n') (hn0 : n ≠ 0) (hn0' : n' ≠ 0)
    (hmn : m = n / Qr n r) (hmn' : m = n' / Qr n' r)
    (hIp : Iplus n r = Iplus n' r) (hb : ∀ j, j < sr r → bvec n r m j = bvec n' r m j)
    (ha : ∀ i, i < hr r → avec n r m i = avec n' r m i) (he : ∀ i k, i < hr r → k ∈ Esel n r → epsv n r m i k = epsv n' r m i k)
    (hqi : ∀ k, k ∈ Esel n r → k ∉ Fsel n r m → qi n r k = qi n' r k)
    (i : ℕ) (hi : i ∈ Iplus n r) :
    ģ (qi n r i) (Pval n r m) (Pval n' r m) := by
  have hPcong_step : (Pval n r m * Cval n r m i) ≡ (Pval n' r m * Cval n' r m i) [MOD qi n r i] := by
    rw [ ← positive_common_product, ← positive_common_product ];
    any_goals assumption;
    · have hDwit_mod : Dwit n (qi n r i) ≡ 1 [MOD qi n r i] ∧ Dwit n' (qi n' r i) ≡ 1 [MOD qi n' r i] := by
        have hPcong_step : ∀ n r i, n ∈ Acal → 1 ≤ r → r ≤ omegaCount n → i < sr r → Dwit n (qi n r i) ≡ 1 [MOD qi n r i] := by
          intros n r i hn hr1 hrn hi
          have hDwit : Dwit n (qi n r i) ∣ n ∧ 1 < Dwit n (qi n r i) ∧ Dwit n (qi n r i) % (qi n r i) = 1 := by
            apply Dwit_spec n (qi n r i) hn (qi_prime n r i hr1 hrn hi) (qi_dvd n r i hr1 hrn hi) (by
            rintro rfl; simp_all +decide [ omegaCount ] ;)
          generalize_proofs at *; (
          rw [ ← hDwit.2.2, ģ, Nat.mod_mod ])
        generalize_proofs at *; (
        apply And.intro (hPcong_step n r i hn (by linarith) hrn (by
        exact 𝒴.mp ( 𝒢.mp hi |>.1 ) |> lt_of_lt_of_le <| 𝓄 _ _)) (hPcong_step n' r i hn' (by linarith) hrn' (by
        exact 𝒴.mp ( 𝒢.mp hi |>.1 ) |> lt_of_lt_of_le <| 𝓄 _ _)));
      rw [ ← qi_eq_Iplus n n' r m ( by linarith ) hrn hrn' hn0 hn0' hmn hmn' hIp hb i hi ] at * ; simp_all +decide [ ģ ];
    · exact hIp ▸ hi;
  have hCval_coprime : 𝒪 (Cval n r m i) (qi n r i) := by
    apply Cval_coprime n r m i hn hr2 hrn hn0 hmn hi;
  have hCval_eq : Cval n r m i = Cval n' r m i := by
    apply Cval_eq_Iplus n n' r m (by linarith) hrn hrn' hIp hb ha he hqi hr2 i hi;
  rw [ Ĝ ] at *;
  simp_all +decide [ ← sub_mul ];
  exact Int.dvd_of_dvd_mul_left_of_gcd_one hPcong_step hCval_coprime.symm
theorem Pval_eq (n n' r m t : ℕ)
    (hn : n ∈ Acal) (hn' : n' ∈ Acal) (hr2 : 2 ≤ r) (ht : omegaCount n = t) (ht' : omegaCount n' = t)
    (hrt : r ≤ t) (hn0 : n ≠ 0) (hn0' : n' ≠ 0)
    (hmn : m = n / Qr n r) (hmn' : m = n' / Qr n' r)
    (hIp : Iplus n r = Iplus n' r)
    (hb : ∀ j, j < sr r → bvec n r m j = bvec n' r m j)
    (ha : ∀ i, i < hr r → avec n r m i = avec n' r m i)
    (he : ∀ i k, i < hr r → k ∈ Esel n r → epsv n r m i k = epsv n' r m i k)
    (hqi : ∀ k, k ∈ Esel n r → k ∉ Fsel n r m → qi n r k = qi n' r k) :
    Pval n r m = Pval n' r m := by
  by_cases hIplus : (Iplus n r).Nonempty;
  · have hPval_congr : Pval n r m ≡ Pval n' r m [MOD Rval n r] := by
      have hPval_congr : ∀ i ∈ Iplus n r, Pval n r m ≡ Pval n' r m [MOD qi n r i] := by
        intros i hi;
        apply Pval_congr_mod n n' r m hn hn' hr2 (by
        grind) (by
        grind) hn0 hn0' hmn hmn' hIp hb ha he hqi i hi;
      have hPval_congr : ∀ i j, i ∈ Iplus n r → j ∈ Iplus n r → i ≠ j → 𝒪 (qi n r i) (qi n r j) := by
        intros i j hi hj hij
        have h_distinct : qi n r i ≠ qi n r j := by
          have h_distinct : StrictAntiOn (qi n r) (Iplus n r) := by
            intros i hi j hj hij;
            apply qi_lt_of_lt;
            · linarith;
            · grind;
            · exact hij;
            · exact 𝒴.mp ( 𝒢.mp hj |>.1 ) |> lt_of_lt_of_le <| by unfold hr; unfold sr; omega;
          exact fun h => hij <| StrictAntiOn.injOn h_distinct hi hj h;
        have h_prime : 𝒽 (qi n r i) ∧ 𝒽 (qi n r j) := by
          exact ⟨ qi_prime n r i ( by linarith ) ( by linarith ) ( by
            exact lt_of_lt_of_le ( 𝒴.mp ( 𝒢.mp hi |>.1 ) ) ( 𝓄 _ _ ) ), qi_prime n r j ( by linarith ) ( by linarith ) ( by
            exact lt_of_lt_of_le ( 𝒴.mp ( 𝒢.mp hj |>.1 ) ) ( by linarith [ show hr r ≤ sr r from by linarith [ two_hr_le_sr r ] ] ) ) ⟩;
        simpa [ h_distinct ] using 𝕄 h_prime.1 h_prime.2;
      have hPval_congr : ∀ {S : Finset ℕ}, (∀ i ∈ S, Pval n r m ≡ Pval n' r m [MOD qi n r i]) → (∀ i j, i ∈ S → j ∈ S → i ≠ j → 𝒪 (qi n r i) (qi n r j)) → Pval n r m ≡ Pval n' r m [MOD ∏ i ∈ S, qi n r i] := by
        intros S hS hS_coprime; induction' S using 𝔓 with i S hiS ih; simp_all +decide [ Ĝ ] ;
        rw [ Finset.prod_insert hiS ];
        rw [ ← Nat.modEq_and_modEq_iff_modEq_mul ];
        · exact ⟨ hS i ( 𝖍 _ _ ), ih ( fun j hj => hS j ( 𝔘 hj ) ) ( fun j k hj hk hjk => hS_coprime j k ( 𝔘 hj ) ( 𝔘 hk ) hjk ) ⟩;
        · exact 𝓴 fun j hj => hS_coprime i j ( 𝖍 _ _ ) ( 𝔘 hj ) ( by rintro rfl; exact hiS hj );
      exact hPval_congr ‹_› ‹_›;
    have hPval_lt_Rval : Pval n r m < Rval n r ∧ Pval n' r m < Rval n r := by
      have hPval_lt_Rval : Pval n r m < Rval n r := by
        apply Pval_lt_Rval;
        · linarith;
        · linarith;
        · assumption
      have hPval_lt_Rval' : Pval n' r m < Rval n' r := by
        apply Pval_lt_Rval n' r m (by linarith) (by linarith) (by
        exact hIp ▸ hIplus)
      rw [show Rval n' r = Rval n r from by
            exact 𝓳 hIp.symm fun i hi => by
              apply Eq.symm; exact (by
                have := qi_eq_Iplus n n' r m (by linarith) (by linarith) (by linarith) hn0 hn0' hmn hmn' hIp hb i hi;
                exact this)] at hPval_lt_Rval'
      exact ⟨hPval_lt_Rval, hPval_lt_Rval'⟩;
    exact 𝕜 hPval_lt_Rval.1 ▸ 𝕜 hPval_lt_Rval.2 ▸ hPval_congr;
  · unfold Pval; simp_all +decide [ Fsel ] ;
    unfold hplus at *; aesop;
theorem Fsel_subset_Esel (n r m : ℕ) : Fsel n r m ⊆ Esel n r := by
  exact fun x hx => 𝓸 _ <| 𝒢.mp hx |>.1
theorem Qr_eq_of_data (n n' r m t : ℕ)
    (_hn : n ∈ Acal) (_hn' : n' ∈ Acal) (hr2 : 2 ≤ r) (ht : omegaCount n = t) (ht' : omegaCount n' = t)
    (hrt : r ≤ t) (_hn0 : n ≠ 0) (_hn0' : n' ≠ 0)
    (_hmn : m = n / Qr n r) (_hmn' : m = n' / Qr n' r)
    (hIp : Iplus n r = Iplus n' r)
    (hb : ∀ j, j < sr r → bvec n r m j = bvec n' r m j)
    (_ha : ∀ i, i < hr r → avec n r m i = avec n' r m i)
    (hqi : ∀ k, k ∈ Esel n r → k ∉ Fsel n r m → qi n r k = qi n' r k)
    (hP : Pval n r m = Pval n' r m) : Qr n r = Qr n' r := by
  have hrn : r ≤ omegaCount n := ht ▸ hrt
  have hrn' : r ≤ omegaCount n' := ht' ▸ hrt
  have hEs : Esel n r = Esel n' r := Esel_congr n n' r hIp
  have hFs : Fsel n r m = Fsel n' r m := Fsel_congr n n' r m hr2 hrn hrn' hIp hb
  have e1 : (∏ k ∈ (Esel n r) \ (Fsel n r m), qi n r k) * (∏ k ∈ Fsel n r m, qi n r k) = Qr n r := 𝕲 (Fsel_subset_Esel n r m)
  have e2 : (∏ k ∈ (Esel n' r) \ (Fsel n' r m), qi n' r k) * (∏ k ∈ Fsel n' r m, qi n' r k)
      = Qr n' r := 𝕲 (Fsel_subset_Esel n' r m)
  have hprodF : (∏ k ∈ Fsel n r m, qi n r k) = (∏ k ∈ Fsel n' r m, qi n' r k) := hP
  have hprodS : (∏ k ∈ (Esel n r) \ (Fsel n r m), qi n r k)
      = (∏ k ∈ (Esel n' r) \ (Fsel n' r m), qi n' r k) := by
    rw [← hEs, ← hFs]
    exact 𝓳 rfl fun k hk =>
      hqi k (𝕓.mp hk).1 (𝕓.mp hk).2
  rw [← e1, ← e2, hprodS, hprodF]
theorem fiber_inj (n n' r m t : ℕ)
    (hn : n ∈ Acal) (hn' : n' ∈ Acal) (hr2 : 2 ≤ r) (ht : omegaCount n = t) (ht' : omegaCount n' = t)
    (hrt : r ≤ t) (hn0 : n ≠ 0) (hn0' : n' ≠ 0)
    (hmn : m = n / Qr n r) (hmn' : m = n' / Qr n' r)
    (hIp : Iplus n r = Iplus n' r)
    (hb : ∀ j, j < sr r → bvec n r m j = bvec n' r m j)
    (ha : ∀ i, i < hr r → avec n r m i = avec n' r m i)
    (he : ∀ i k, i < hr r → k ∈ Esel n r → epsv n r m i k = epsv n' r m i k)
    (hkap : ∀ i, i < hr r → kappav n r i = kappav n' r i) : n = n' := by
  have hqi := qi_recon_eq n n' r m t hn hn' hr2 ht ht' hrt hn0 hn0' hmn hmn' hIp hb ha he hkap
  have hP := Pval_eq n n' r m t hn hn' hr2 ht ht' hrt hn0 hn0' hmn hmn' hIp hb ha he hqi
  have hQr := Qr_eq_of_data n n' r m t hn hn' hr2 ht ht' hrt hn0 hn0' hmn hmn' hIp hb ha hqi hP
  rw [ n_eq_m_mul_Qr n r m ( by linarith ) ( ht ▸ hrt ) hn0 hmn,
    n_eq_m_mul_Qr n' r m ( by linarith ) ( ht' ▸ hrt ) hn0' hmn', hQr ]
noncomputable def fixedFiber (x : ℝ) (t r m : ℕ) : Finset ℕ :=
  (𝒥 1 ⌊x⌋₊).filter (fun n => n ∈ Acal ∧ omegaCount n = t ∧ n / Qr n r = m)
noncomputable def encRec (_x : ℝ) (r m : ℕ) (n : ℕ) :
    Finset ℕ × (Fin (sr r) → ℕ) × (Fin (hr r) → ℕ) × (Fin (hr r) → Fin (sr r) → ℕ) × (Fin (hr r) → ℕ) :=
  (Iplus n r,
   (fun j => bvec n r m j),
   (fun i => avec n r m i),
   (fun i k => if (k : ℕ) ∈ Esel n r then epsv n r m i k else 0),
   (fun i => kappav n r i))
noncomputable def encTarget (x : ℝ) (r m : ℕ) :
    Finset (Finset ℕ × (Fin (sr r) → ℕ) × (Fin (hr r) → ℕ) × (Fin (hr r) → Fin (sr r) → ℕ) × (Fin (hr r) → ℕ)) :=
  (𝓓 (hr r)).powerset ×ˢ
  (𝔄 fun _ => insert 0 m.primeFactors) ×ˢ
  (𝔄 fun _ => m.divisors) ×ˢ
  (𝔄 fun _ => 𝔄 fun _ => ({0, 1} : Finset ℕ)) ×ˢ
  (𝔄 fun _ => 𝓓 (Nat.log 2 ⌊x⌋₊ + 1))
theorem encTarget_card (x : ℝ) (r m : ℕ) :
    (encTarget x r m).card
      = 2 ^ (hr r) * (1 + omegaCount m) ^ (sr r) * (tauCount m) ^ (hr r)
          * 2 ^ (hr r * sr r) * (1 + Nat.log 2 ⌊x⌋₊) ^ (hr r) := by
  unfold encTarget; simp +decide [ ņ ] ; ring;
theorem epsv_le_one (n r m i k : ℕ) (hn : n ∈ Acal) (hr2 : 2 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hm : m = n / Qr n r) (hi : i < sr r) (hk : k ∈ Esel n r) :
    epsv n r m i k ≤ 1 := by
  apply (valuation_bit (Qr n r) m (Dwit n (qi n r i)) (Qr_squarefree n r (by linarith) hrn) (by
  rw [ hm, Ne.eq_def, Nat.div_eq_zero_iff ];
  exact not_or.mpr ⟨ 𝒱 ( 𝔙 fun x hx => 𝕢 ( qi_prime n r x ( by linarith ) ( by linarith ) ( by
    exact Esel_lt_sr n r x hx ) ) ), not_lt_of_ge ( 𝒹 ( 𝒦 hn0 ) ( Qr_dvd n r ( by linarith ) ( by linarith ) hn0 ) ) ⟩) (by
  rw [ hm, 𝓧 ( Qr_dvd n r ( by linarith ) hrn hn0 ) ];
  exact Dwit_spec n ( qi n r i ) hn ( qi_prime n r i ( by linarith ) hrn hi ) ( qi_dvd n r i ( by linarith ) hrn hi ) hn0 |>.1) (by
  exact 𝒱 ( 𝒾 ( Dwit_spec n ( qi n r i ) hn ( qi_prime n r i ( by linarith ) ( by linarith ) hi ) ( qi_dvd n r i ( by linarith ) ( by linarith ) hi ) hn0 |>.1 ) ( 𝒦 hn0 ) ))).left (qi n r k) (by
  convert Qr_primeFactors n r ( by linarith ) hrn |> fun h => h.symm ▸ Finset.mem_image_of_mem _ hk using 1 <;> (try with_reducible_and_instances rfl))
theorem kappav_le_logx (n r i N : ℕ) (hn : n ∈ Acal) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n)
    (hn0 : n ≠ 0) (hi : i < sr r) (hnN : n ≤ N) : kappav n r i ≤ Nat.log 2 N := by
  have h_index : kappav n r i < (Dwit n (qi n r i) - 1).primeFactors.card := by
    have h_index : qi n r i ∈ ((Dwit n (qi n r i) - 1).primeFactors.sort (· ≤ ·)) := by
      convert 𝔸 ( α := ℕ ) ( · ≤ · ) |>.2 _;
      have := qi_dvd_Dwit_sub_one n r i hn hr1 hrn hn0 hi;
      exact 𝔹.mpr ⟨ qi_prime n r i hr1 hrn hi, this, 𝔎 <| Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨ by linarith [ Dwit_spec n ( qi n r i ) hn ( qi_prime n r i hr1 hrn hi ) ( qi_dvd n r i hr1 hrn hi ) hn0 ], by linarith [ Dwit_spec n ( qi n r i ) hn ( qi_prime n r i hr1 hrn hi ) ( qi_dvd n r i hr1 hrn hi ) hn0 ] ⟩ ⟩;
    have h_lt := 𝕔.mpr h_index
    rw [ Ć ] at h_lt
    exact h_lt
  refine le_trans h_index.le ?_;
  refine' 𝔺 ( by decide ) _;
  refine' le_trans _ ( 𝔬 ( 𝒹 ( 𝒦 hn0 ) ( Dwit_spec n ( qi n r i ) hn ( qi_prime n r i hr1 hrn hi ) ( qi_dvd n r i hr1 hrn hi ) hn0 |>.1 ) ) hnN );
  have h_prod_le : ∏ p ∈ (Dwit n (qi n r i) - 1).primeFactors, p ≤ Dwit n (qi n r i) - 1 := by
    exact 𝒹 ( ě ( Dwit_spec n ( qi n r i ) hn ( qi_prime n r i hr1 hrn hi ) ( qi_dvd n r i hr1 hrn hi ) hn0 |>.2.1 ) ) ( 𝓾 _ );
  exact le_trans ( by simpa using 𝓰 fun p hp => 𝕅 <| 𝒩 hp ) ( h_prod_le.trans <| Nat.pred_le _ )
theorem mval_pos (n r m : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hn1 : 1 ≤ n)
    (hm : m = n / Qr n r) : 1 ≤ m := by
  rw [ hm ];
  refine' 𝔉 ( 𝒹 hn1 _ ) ( 𝒾 _ hn1 ); all_goals exact Qr_dvd n r hr1 hrn ( by linarith )
theorem encRec_mapsTo (x : ℝ) (t r m : ℕ) (_hx : 3 ≤ x) (hr2 : 2 ≤ r) (hrt : r ≤ t) :
    ∀ n ∈ fixedFiber x t r m, encRec x r m n ∈ encTarget x r m := by
  intro n hn; simp +decide [ encTarget ] ;
  refine' ⟨ _, _, _, _, _ ⟩;
  · exact fun i hi => 𝒴.mpr ( 𝒢.mp hi |>.1 |> 𝒴.mp );
  · unfold fixedFiber at hn; simp_all +decide [ encRec ] ;
    intro a; unfold bvec; split_ifs <;> simp_all +decide ;
    exact Or.inr ⟨ qi_prime n r a ( by linarith ) ( by linarith ) ( by exact a.2 ), by linarith [ 𝔉 ( show n ≥ Qr n r from 𝒹 ( by linarith ) ( Qr_dvd n r ( by linarith ) ( by linarith ) ( by linarith ) ) ) ( show 0 < Qr n r from 𝒦 ( by
                                                                                                                                                                                                                                        exact 𝓠.mpr fun i hi => 𝔝 ( qi_prime n r i ( by linarith ) ( by linarith ) ( by exact Esel_lt_sr n r i hi ) ) ) ) ] ⟩;
  · unfold fixedFiber at hn; simp_all +decide [ encRec ] ;
    refine' fun a => ⟨ 𝓷 _ _, _ ⟩;
    exact 𝒱 ( mval_pos n r m ( by linarith ) ( by linarith ) ( by linarith ) ( by tauto ) );
  · intro i j; by_cases hij : j.val ∈ Esel n r <;> simp +decide [ *, encRec ] ;
    have := epsv_le_one n r m i j ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp_all +decide [ fixedFiber ];
    · interval_cases epsv n r m i j <;> trivial;
    · linarith;
    · exact lt_of_lt_of_le i.2 ( by linarith [ two_hr_le_sr r ] );
  · intro i; exact kappav_le_logx n r i ⌊x⌋₊ (by
    exact 𝒢.mp hn |>.2.1) (by
    linarith) (by
    unfold fixedFiber at hn; aesop;) (by
    exact 𝒱 ( 𝒭.mp ( 𝒢.mp hn |>.1 ) |>.1 )) (by
    exact lt_of_lt_of_le i.2 ( 𝔏 <| by linarith [ show sr r = 1 + Nat.log 2 r from rfl, show hr r = sr r / 2 from rfl, 𝕮 ( sr r ) 2 ] )) (by
    exact 𝒭.mp ( 𝒢.mp hn |>.1 ) |>.2) ;
theorem encRec_injOn (x : ℝ) (t r m : ℕ) (hr2 : 2 ≤ r) (hrt : r ≤ t) :
    Set.InjOn (encRec x r m) (fixedFiber x t r m) := by
  intro n hn n' hn' h_eq
  have h_eq_conditions : n ∈ Acal ∧ n' ∈ Acal ∧ omegaCount n = t ∧ omegaCount n' = t ∧ n / Qr n r = m ∧ n' / Qr n' r = m := by
    unfold fixedFiber at hn hn'; aesop;
  apply fiber_inj n n' r m t;
  all_goals simp_all +decide [ encRec ];
  all_goals norm_num [ funext_iff ] at *;
  any_goals intro i hi; exact h_eq.2.2.1 ⟨ i, hi ⟩;
  · exact 𝒱 ( 𝒭.mp ( 𝒢.mp hn |>.1 ) |>.1 );
  · exact 𝒱 ( 𝒭.mp ( 𝒢.mp hn' |>.1 ) |>.1 );
  · exact fun j hj => h_eq.2.1 ⟨ j, hj ⟩;
  · intro i k hi hk;
    have := h_eq.2.2.2.1 ⟨ i, hi ⟩ ⟨ k, by
      exact Esel_lt_sr n r k hk ⟩
    generalize_proofs at *;
    grind +suggestions;
  · exact fun i hi => h_eq.2.2.2.2 ⟨ i, hi ⟩
theorem fixed_prefix_card_le (x : ℝ) (t r m : ℕ) (hx : 3 ≤ x) (hr2 : 2 ≤ r) (hrt : r ≤ t) :
    (fixedFiber x t r m).card
      ≤ 2 ^ (hr r) * (1 + omegaCount m) ^ (sr r) * (tauCount m) ^ (hr r)
          * 2 ^ (hr r * sr r) * (1 + Nat.log 2 ⌊x⌋₊) ^ (hr r) := by
  rw [ ← encTarget_card ];
  refine' le_trans _ ( 𝓑 <| show encTarget x r m ≥ 𝓪 ( encRec x r m ) ( fixedFiber x t r m ) from _ );
  · rw [ 𝕂 ] ; exact fun a ha b hb hab => by have := encRec_injOn x t r m hr2 hrt ; exact this ha hb hab;
  · exact 𝕕.mpr fun n hn => encRec_mapsTo x t r m hx hr2 hrt n hn
noncomputable def pnth (n r : ℕ) : ℕ := (n.primeFactors.sort (· ≥ ·)).getD (r - 1) 1
noncomputable def score (n r : ℕ) : ℝ :=
  if r = 1 then 𝒜 (pnth n 1) else (hr r : ℝ) * 𝒜 (pnth n r)
noncomputable def rhoIdx (n : ℕ) : ℕ :=
  if h : (𝒥 1 (omegaCount n)).Nonempty
  then (𝖈 (𝒥 1 (omegaCount n)) (score n) h).choose
  else 1
noncomputable def Qcanon (n : ℕ) : ℕ :=
  if rhoIdx n = 1 then pnth n 1 else Qr n (rhoIdx n)
theorem pnth_le_qi (n r j : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) (hj : j ∈ Esel n r) :
    pnth n r ≤ qi n r j := by
  set L := n.primeFactors.sort (· ≥ ·) with hL_def
  have hL_sorted : List.Pairwise (· ≥ ·) L := by
    exact Finset.pairwise_sort _ _
  have hL_length : L.length = omegaCount n := by
    aesop
  have hL_getD : pnth n r = L.getD (r - 1) 1 := by
    rfl
  have hL_getD' : pnth n r = L.get ⟨r - 1, by
    omega⟩ := by
    grind
  generalize_proofs at *;
  have hq_subset_topR : qi n r j ∈ topR n r := by
    exact Siter_subset n r j |> fun h => h <| qi_mem_Siter n r j hr1 hrn <| Esel_lt_sr n r j hj;
  have hq_mem_take : qi n r j ∈ L.take r := by
    unfold topR at hq_subset_topR; aesop;
  obtain ⟨ k, hk ⟩ := List.mem_iff_get.mp hq_mem_take;
  have := List.pairwise_iff_get.mp hL_sorted; simp_all +decide ;
  by_cases hk_lt_r : k.val < r - 1;
  · specialize this ⟨ k, by
      grind +revert ⟩ ⟨ r - 1, by
      grind ⟩ hk_lt_r
    generalize_proofs at *;
    grind;
  · grind
theorem Qr_ge (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ omegaCount n) :
    (pnth n r) ^ (hr r) ≤ Qr n r := by
  have h := 𝓰 (s := Esel n r) (f := fun _ => pnth n r) (g := fun j => qi n r j) fun j hj => pnth_le_qi n r j hr1 hrn hj
  rw [ Finset.prod_const, Esel_card ] at h
  exact h
theorem rhoIdx_mem (n : ℕ) (h : 1 ≤ omegaCount n) : rhoIdx n ∈ 𝒥 1 (omegaCount n) := by
  unfold rhoIdx; split_ifs ;
  · grind +qlia;
  · exact 𝒭.mpr ⟨ le_rfl, h ⟩
theorem rhoIdx_max (n r : ℕ) (h : 1 ≤ omegaCount n) (hr : r ∈ 𝒥 1 (omegaCount n)) :
    score n r ≤ score n (rhoIdx n) := by
  convert ( 𝖈 ( 𝒥 1 ( omegaCount n ) ) ( score n ) ( by aesop ) ) |> Classical.choose_spec |> And.right |> fun h => h r hr using 1 <;> (try with_reducible_and_instances rfl);
  unfold rhoIdx; aesop;
theorem Qcanon_squarefree (n : ℕ) : Squarefree (Qcanon n) := by
  unfold Qcanon;
  split_ifs;
  · 
    by_cases h_empty : omegaCount n = 0;
    · unfold pnth; aesop;
    · 
      have h_prime : ∃ p, p ∈ n.primeFactors ∧ pnth n 1 = p := by
        unfold pnth;
        rcases x : n.primeFactors.sort ( · ≥ · ) with ( _ | ⟨ p, _ | ⟨ q, l ⟩ ⟩ ) <;> simp_all +decide;
        · replace x := congr_arg 𝖟 x ; simp_all +decide;
        · replace x := congr_arg 𝔶 x; rw [ 𝓯 ] at x; specialize x p; aesop;
        · replace x := congr_arg 𝔶 x; rw [ 𝓯 ] at x; specialize x p; aesop;
      rcases h_prime with ⟨ p, hp₁, hp₂ ⟩ ; rw [ hp₂ ] ; exact Nat.prime_iff.mp ( 𝒩 hp₁ ) |> fun h => h.squarefree;
  · apply Qr_squarefree;
    · unfold rhoIdx at *;
      grind;
    · by_cases h : 1 ≤ omegaCount n <;> simp_all +decide [ rhoIdx ];
      grind +splitIndPred
theorem Qcanon_dvd (n : ℕ) (hn : n ∈ Acal) (h2 : 2 ≤ omegaCount n) : Qcanon n ∣ n := by
  by_cases h : rhoIdx n = 1 <;> simp_all +decide [ Qcanon ];
  · unfold pnth;
    rcases k : n.primeFactors.sort ( fun x1 x2 => x1 ≥ x2 ) <;> simp_all +decide;
    replace k := congr_arg 𝔶 k; rw [ 𝓯 ] at k; specialize k ‹_›; aesop;
  · apply Qr_dvd;
    · exact 𝒭.mp ( rhoIdx_mem n ( by linarith ) ) |>.1;
    · exact 𝒭.mp ( rhoIdx_mem n ( by linarith ) ) |>.2;
    · unfold omegaCount at h2; aesop;
theorem one_le_hr (r : ℕ) (hr2 : 2 ≤ r) : 1 ≤ hr r := by
  unfold hr;
  unfold sr;
  exact 𝔉 ( by linarith [ Ĉ one_lt_two hr2 ] ) zero_lt_two
theorem hr_small_lt (r K : ℕ) (h : hr r < K) : r < 2 ^ (2 * K) := by
  rcases r with ( _ | _ | r ) <;> simp_all +arith +decide [ hr ];
  · grind;
  · unfold sr at h;
    have := Nat.lt_pow_of_log_lt ( by linarith ) ( show Nat.log 2 ( r + 2 ) < 2 * K from by omega ) ; linarith
theorem hr_div_log_tendsto :
    𝒝 (fun t : ℕ => (hr t : ℝ) / (𝒜 t / (2 * 𝒜 2)))
      𝒞 (nhds 1) := by
  have h_hr_log : 𝒝 (fun t : ℕ => (hr t : ℝ) / (Nat.log 2 t / 2)) 𝒞 (nhds 1) := by
    have hr_approx : ∀ t : ℕ, t ≥ 2 → (hr t : ℝ) ≥ (Nat.log 2 t / 2 : ℝ) ∧ (hr t : ℝ) ≤ (Nat.log 2 t / 2 : ℝ) + 1 := by
      intro t ht; rw [ div_add_one, ge_iff_le, div_le_iff₀ ] <;> norm_cast ; simp +arith +decide [ hr ] ;
      unfold sr; rw [ le_div_iff₀ ] <;> norm_cast ; omega;
    generalize_proofs at *;
    have hr_bound : ∀ t : ℕ, t ≥ 2 → |(hr t : ℝ) / (Nat.log 2 t / 2) - 1| ≤ 2 / (Nat.log 2 t) := by
      intro t ht; rw [ abs_le ] ; constructor <;> ring_nf at * <;> nlinarith [ hr_approx t ht, inv_mul_cancel₀ ( show ( Nat.log 2 t : ℝ ) ≠ 0 by exact ne_of_gt <| 𝓉.mpr <| Ĉ one_lt_two ht ), show ( Nat.log 2 t : ℝ ) ≥ 1 by exact_mod_cast Ĉ one_lt_two ht ] ;
    generalize_proofs at *; (
    exact tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero_norm' ( 𝒵.mpr ⟨ 2, fun t ht => by simpa using hr_bound t ht ⟩ ) <| tendsto_const_nhds.div_atTop <| tendsto_natCast_atTop_atTop.comp <| 𝓆.mpr fun x => ⟨ 2 ^ x, fun t ht => 𝔺 ( by norm_num ) ht ⟩ ;);
  have h_log : 𝒝 (fun t : ℕ => (Nat.log 2 t : ℝ) / (𝒜 t / 𝒜 2)) 𝒞 (nhds 1) := by
    have h_log_bound : ∀ t : ℕ, t ≥ 2 → (Nat.log 2 t : ℝ) ≤ (𝒜 t) / (𝒜 2) ∧ (𝒜 t) / (𝒜 2) < (Nat.log 2 t + 1 : ℝ) := by
      intro t ht; rw [ le_div_iff₀ ( 𝒤 one_lt_two ), div_lt_iff₀ ( 𝒤 one_lt_two ) ] ; norm_cast;
      exact ⟨ by rw [ ← 𝔵 zero_lt_two ] ; exact 𝒰 ( by positivity ) ( mod_cast 𝔆 2 ( by positivity ) ), by rw [ ← 𝔵 zero_lt_two ] ; exact 𝔍 ( by positivity ) ( mod_cast Nat.lt_pow_succ_log_self ( by decide ) _ ) ⟩;
    have h_squeeze : ∀ t : ℕ, t ≥ 2 → 1 - 1 / (Nat.log 2 t + 1 : ℝ) ≤ (Nat.log 2 t : ℝ) / (𝒜 t / 𝒜 2) ∧ (Nat.log 2 t : ℝ) / (𝒜 t / 𝒜 2) ≤ 1 := by
      intro t ht; specialize h_log_bound t ht; rw [ one_sub_div ( by positivity ) ] ; rw [ div_le_div_iff₀ ] <;> try linarith [ show 0 < 𝒜 t / 𝒜 2 from div_pos ( 𝒤 <| 𝖂.mpr ht ) ( 𝒤 <| by norm_num ) ] ;
      exact ⟨ by nlinarith, div_le_one_of_le₀ h_log_bound.1 <| by positivity ⟩;
    have h_seq_tendsto : 𝒝 (fun t : ℕ => 1 - 1 / (Nat.log 2 t + 1 : ℝ)) 𝒞 (nhds 1) := by
      exact le_trans ( tendsto_const_nhds.sub <| tendsto_const_nhds.div_atTop <| Filter.tendsto_atTop_add_const_right _ _ <| tendsto_natCast_atTop_atTop.comp <| 𝓆.mpr fun x => ⟨ 2 ^ x, fun t ht => 𝔺 ( by norm_num ) ht ⟩ ) <| by norm_num;
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_seq_tendsto tendsto_const_nhds ( 𝒵.mpr ⟨ 2, fun t ht => h_squeeze t ht |>.1 ⟩ ) ( 𝒵.mpr ⟨ 2, fun t ht => h_squeeze t ht |>.2 ⟩ )
  generalize_proofs at *;
  convert h_hr_log.mul ( h_log.const_mul ( 1 / 1 ) ) using 2 <;> (try with_reducible_and_instances rfl) <;> ring_nf! ; norm_num at *;
  by_cases h : Nat.log 2 ‹_› = 0 <;> simp_all +decide [ mul_assoc ];
  interval_cases ( ‹_› : ℕ ) <;> norm_num at *
theorem sum_inv_hr_le (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (∑ r ∈ 𝒥 2 t, (1 : ℝ) / (hr r)) ≤ (2 * 𝒜 2 + ε) * t / 𝒜 t := by
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ 2 * 𝒜 2 / (1 - δ) < 2 * 𝒜 2 + ε / 2 := by
    have hδ : 𝒝 (fun δ : ℝ => 2 * 𝒜 2 / (1 - δ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * 𝒜 2)) := by
      exact le_trans ( tendsto_const_nhds.div ( tendsto_const_nhds.sub ( 𝕉.mono_left inf_le_left ) ) ( by norm_num ) ) ( by norm_num );
    have := hδ.eventually ( gt_mem_nhds <| show 2 * 𝒜 2 < 2 * 𝒜 2 + ε / 2 by linarith ) ; have := this.and ( Ioo_mem_nhdsGT_of_mem ⟨ le_rfl, zero_lt_one ⟩ ) ; obtain ⟨ δ, hδ₁, hδ₂ ⟩ := this.exists; exact ⟨ δ, hδ₂.1, hδ₂.2, hδ₁ ⟩ ;
  set K := fun t : ℕ => Nat.ceil ((1 - δ) * (hr t : ℝ));
  have h_sum_L : ∃ T : ℕ, ∀ t ≥ T, (∑ r ∈ 𝒳 (fun r => K t ≤ hr r) (𝒥 2 t), (1 / (hr r : ℝ))) ≤ (2 * 𝒜 2 + ε / 2) * t / 𝒜 t := by
    have h_sum_L_bound : ∀ t : ℕ, t ≥ 2 → (∑ r ∈ 𝒳 (fun r => K t ≤ hr r) (𝒥 2 t), (1 / (hr r : ℝ))) ≤ (t : ℝ) / (K t : ℝ) := by
      intros t ht
      have h_card_L : (𝒳 (fun r => K t ≤ hr r) (𝒥 2 t)).card ≤ t := by
        exact le_trans ( 𝕟 _ _ ) ( by simp );
      refine' le_trans ( 𝓂 fun x hx => one_div_le_one_div_of_le _ <| 𝓲.mpr <| 𝒢.mp hx |>.2 ) _ <;> norm_num [ div_eq_mul_inv ];
      · exact 𝕷.mpr ( mul_pos ( by linarith ) ( 𝓉.mpr ( one_le_hr t ht ) ) );
      · exact mul_le_mul_of_nonneg_right ( mod_cast h_card_L ) ( by positivity );
    have h_sum_L_bound' : ∀ t : ℕ, t ≥ 2 → (∑ r ∈ 𝒳 (fun r => K t ≤ hr r) (𝒥 2 t), (1 / (hr r : ℝ))) ≤ (t : ℝ) / ((1 - δ) * (hr t : ℝ)) := by
      intro t ht; specialize h_sum_L_bound t ht; refine le_trans h_sum_L_bound ?_; gcongr;
      · exact mul_pos ( by linarith ) ( 𝓉.mpr ( one_le_hr t ht ) );
      · exact 𝕽 _;
    have h_lim : 𝒝 (fun t : ℕ => (t : ℝ) / ((1 - δ) * (hr t : ℝ)) / (t / 𝒜 t)) 𝒞 (nhds (2 * 𝒜 2 / (1 - δ))) := by
      have h_lim : 𝒝 (fun t : ℕ => (hr t : ℝ) / (𝒜 t / (2 * 𝒜 2))) 𝒞 (nhds 1) := by
        convert hr_div_log_tendsto using 1 <;> (try with_reducible_and_instances rfl);
      have := h_lim.inv₀ ; norm_num at *;
      convert this.const_mul ( 2 * 𝒜 2 / ( 1 - δ ) ) |> 𝔚 _ using 2 <;> (try with_reducible_and_instances rfl);
      · ring;
      · filter_upwards [ 𝒡 1 ] with t ht ; norm_num [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, ne_of_gt ( zero_lt_one.trans_le ( ĩ.mpr ht.le ) ) ];
        exact Or.inl <| Or.inl <| by ring;
    have := h_lim.eventually ( gt_mem_nhds <| show 2 * 𝒜 2 / ( 1 - δ ) < 2 * 𝒜 2 + ε / 2 from hδ_lt.2 );
    simp +zetaDelta at *;
    obtain ⟨ T, hT ⟩ := this; use T + 2; intros t ht; specialize hT t ( by linarith ) ; rw [ div_lt_iff₀ ] at hT;
    · exact le_trans ( h_sum_L_bound' t ( by linarith ) ) ( by simpa only [ mul_div_assoc ] using hT.le );
    · exact div_pos ( 𝓉.mpr ( by linarith ) ) ( 𝒤 ( 𝖂.mpr ( by linarith ) ) );
  have h_sum_S : ∃ T : ℕ, ∀ t ≥ T, (∑ r ∈ 𝒳 (fun r => hr r < K t) (𝒥 2 t), (1 / (hr r : ℝ))) ≤ (ε / 2) * t / 𝒜 t := by
    have h_bound_S : ∀ t : ℕ, t ≥ 2 → (∑ r ∈ 𝒳 (fun r => hr r < K t) (𝒥 2 t), (1 / (hr r : ℝ))) ≤ (2 ^ (2 * K t) : ℝ) := by
      intros t ht
      have h_bound_S : ∀ r ∈ 𝒳 (fun r => hr r < K t) (𝒥 2 t), r < 2 ^ (2 * K t) := by
        intros r hr;
        have := hr_small_lt r ( K t ) ?_ <;> aesop;
      refine' le_trans ( 𝓂 fun x hx => one_div_le_one_div_of_le _ <| show ( hr x : ℝ ) ≥ 1 from _ ) _ <;> norm_num;
      · exact one_le_hr x ( by linarith [ 𝒭.mp ( 𝒢.mp hx |>.1 ) ] );
      · exact_mod_cast le_trans ( 𝓑 <| show 𝒳 ( fun r => hr r < K t ) ( 𝒥 2 t ) ⊆ 𝔯 2 ( 2 ^ ( 2 * K t ) ) from fun x hx => 𝓏.mpr ⟨ 𝒭.mp ( 𝒢.mp hx |>.1 ) |>.1, h_bound_S x hx ⟩ ) ( by norm_num );
    have h_exp_bound : ∀ t : ℕ, t ≥ 2 → (2 ^ (2 * K t) : ℝ) ≤ 4 * (2 ^ (2 * hr t)) ^ (1 - δ) := by
      intros t ht
      have h_exp_bound : (2 : ℝ) ^ (2 * K t) ≤ (2 : ℝ) ^ (2 * ((1 - δ) * (hr t : ℝ) + 1)) := by
        exact_mod_cast 𝔫 one_le_two ( show ( 2 * K t : ℝ ) ≤ 2 * ( ( 1 - δ ) * hr t + 1 ) by linarith [ 𝕁 ( show 0 ≤ ( 1 - δ ) * hr t by exact mul_nonneg ( sub_nonneg.mpr hδ_lt.1.le ) ( 𝒻 _ ) ) ] );
      convert h_exp_bound using 1 <;> (try with_reducible_and_instances rfl) ; norm_num [ 𝕒, 𝔛 ] ; ring_nf;
      norm_num [ pow_mul', ← ĭ ] ; ring_nf;
      rw [ ← 𝔁, ← 𝔛 ( by positivity ), mul_comm, 𝔛 ( by positivity ), 𝔁 ];
    have h_log_bound : ∀ t : ℕ, t ≥ 2 → (2 ^ (2 * hr t) : ℝ) ≤ (t * 2 ^ 2) := by
      intros t ht
      have h_hr_bound : (hr t : ℝ) ≤ 𝒜 t / (2 * 𝒜 2) + 1 := by
        have h_log_bound : (hr t : ℝ) ≤ (Nat.log 2 t : ℝ) / 2 + 1 := by
          rw [ div_add_one, le_div_iff₀ ] <;> norm_cast;
          exact 𝕮 _ _ |> le_trans <| by unfold sr; linarith;
        refine le_trans h_log_bound ?_;
        rw [ div_add_one, div_add_one, div_le_div_iff₀ ] <;> try positivity;
        have := 𝒰 ( by positivity ) ( show ( t : ℝ ) ≥ 2 ^ Nat.log 2 t by exact_mod_cast 𝔆 2 <| by linarith ) ; norm_num at * ; linarith;
      rw [ ← 𝔅 ( by positivity ) ( by positivity ), 𝔿 ];
      rw [ 𝓀 ( by positivity ) ( by positivity ), 𝔿 ] ; norm_num ; nlinarith [ 𝒤 one_lt_two, mul_div_cancel₀ ( 𝒜 t ) ( by positivity : ( 2 * 𝒜 2 ) ≠ 0 ) ];
    have h_lim_zero : 𝒝 (fun t : ℕ => (4 * (t * 2 ^ 2 : ℝ) ^ (1 - δ)) / (t / 𝒜 t)) 𝒞 (nhds 0) := by
      suffices h_simplify : 𝒝 (fun t : ℕ => (4 * (2 ^ 2) ^ (1 - δ) * (t : ℝ) ^ (1 - δ) * 𝒜 t) / t) 𝒞 (nhds 0) by
        refine h_simplify.congr' ?_;
        filter_upwards [ 𝒡 0 ] with t ht using by rw [ ĭ ( by positivity ) ( by positivity ) ] ; rw [ div_div_eq_mul_div ] ; ring;
      have h_factor : 𝒝 (fun t : ℕ => (𝒜 t : ℝ) / t ^ δ) 𝒞 (nhds 0) := by
        suffices h_log : 𝒝 (fun y : ℝ => y / 𝒣 (y * δ)) 𝒞 (nhds 0) by
          have := h_log.comp ( 𝒨.comp tendsto_natCast_atTop_atTop );
          refine this.congr' ( by filter_upwards [ 𝒡 0 ] with t ht using by simp +decide [ 𝓩 ( 𝓉.mpr ht ), mul_comm ] );
        suffices h_z : 𝒝 (fun z : ℝ => z / 𝒣 z) 𝒞 (nhds 0) by
          have := h_z.comp ( 𝕉.atTop_mul_const hδ_pos );
          convert this.div_const δ using 2 <;> (try with_reducible_and_instances rfl) <;> norm_num [ div_eq_mul_inv, mul_assoc, mul_comm δ, hδ_pos.ne' ];
        simpa [ 𝓿, div_eq_mul_inv ] using 𝕛 1;
      convert h_factor.const_mul ( 4 * ( 2 ^ 2 ) ^ ( 1 - δ ) ) using 2 <;> (try with_reducible_and_instances rfl) <;> ring_nf;
      by_cases h : ‹_› = 0 <;> simp +decide [ h, mul_assoc, mul_comm, mul_left_comm ];
      rw [ ← mul_assoc, ← 𝕑 ( by positivity ), ← Real.rpow_neg_one, ← 𝕒 ( by positivity ) ] ; ring_nf;
    have := h_lim_zero.eventually ( gt_mem_nhds <| show 0 < ε / 2 by positivity );
    obtain ⟨ T, hT ⟩ := 𝒵.mp this;
    refine' ⟨ T + 2, fun t ht => le_trans ( h_bound_S t ( by linarith ) ) ( le_trans ( h_exp_bound t ( by linarith ) ) _ ) ⟩;
    have := hT t ( by linarith );
    rw [ div_lt_iff₀ ( div_pos ( 𝓉.mpr ( by linarith ) ) ( 𝒤 ( 𝖂.mpr ( by linarith ) ) ) ) ] at this;
    rw [ mul_div_assoc ];
    exact le_trans ( mul_le_mul_of_nonneg_left ( ĕ ( by positivity ) ( h_log_bound t ( by linarith ) ) ( by linarith ) ) ( by positivity ) ) this.le;
  obtain ⟨ T₁, hT₁ ⟩ := h_sum_L; obtain ⟨ T₂, hT₂ ⟩ := h_sum_S; use Max.max T₁ T₂; intro t ht; specialize hT₁ t ( le_trans ( le_max_left _ _ ) ht ) ; specialize hT₂ t ( le_trans ( le_max_right _ _ ) ht ) ; simp_all +decide [ 𝕈 ] ;
  convert add_le_add hT₁ hT₂ using 1 <;> (try with_reducible_and_instances rfl) <;> ring_nf;
  simpa only [ ← Finset.sum_add_distrib ] using 𝓍 rfl fun x hx => by split_ifs <;> linarith;
theorem sum_log_pnth (n : ℕ) :
    ∑ r ∈ 𝒥 1 (omegaCount n), 𝒜 (pnth n r) = 𝒜 (rad n) := by
  set L := n.primeFactors.sort (· ≥ ·) with hL
  have hlen : L.length = omegaCount n := by rw [hL, Ć]
  have hstep : ∑ r ∈ 𝒥 1 (omegaCount n), 𝒜 (pnth n r)
      = ∑ r ∈ 𝒥 1 L.length, 𝒜 ((L.getD (r-1) 1 : ℕ) : ℝ) := by
    rw [← hlen]
    apply 𝓍 rfl
    intro r _
    simp only [pnth, ← hL]
  rw [hstep]
  have hreindex : ∑ r ∈ 𝒥 1 L.length, 𝒜 ((L.getD (r-1) 1 : ℕ):ℝ)
      = ∑ i ∈ 𝓓 L.length, 𝒜 ((L.getD i 1 : ℕ):ℝ) := by
    apply ň (fun r => r - 1) (fun i => i + 1) <;> simp_all;
    omega
  rw [hreindex]
  have hmap : ∑ i ∈ 𝓓 L.length, 𝒜 ((L.getD i 1 : ℕ):ℝ)
      = (L.map (fun x : ℕ => 𝒜 (x:ℝ))).sum := by
    symm
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [𝖌]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [ih, add_comm]
  rw [hmap]
  have hnodup : L.Nodup := by rw [hL]; exact đ _ _
  have htofin : (L.map (fun x : ℕ => 𝒜 (x:ℝ))).sum
      = ∑ x ∈ L.toFinset, 𝒜 (x:ℝ) := by
    rw [Finset.sum, List.toFinset_val, List.dedup_eq_self.mpr hnodup, Multiset.map_coe,
      Multiset.sum_coe]
  rw [htofin]
  have htoeq : L.toFinset = n.primeFactors := by rw [hL]; exact Finset.sort_toFinset _ _
  rw [htoeq, ← Real.log_prod]
  · congr 1
    rw [rad, Ĳ]; rfl
  · intro p hp
    have := 𝒩 hp
    exact_mod_cast this.ne_zero
theorem log_Qcanon_ge_score (n : ℕ) (h2 : 2 ≤ omegaCount n) :
    score n (rhoIdx n) ≤ 𝒜 (Qcanon n) := by
  by_cases h : rhoIdx n = 1 <;> simp_all +decide [ score ];
  · unfold Qcanon; aesop;
  · rw [ Qcanon ];
    convert 𝒰 ?_ ( 𝓲.mpr ( Qr_ge n ( rhoIdx n ) ?_ ?_ ) ) using 1 <;> (try with_reducible_and_instances rfl) <;> norm_num [ h ];
    · exact pow_pos ( 𝓉.mpr <| 𝒦 <| by
        unfold pnth;
        have h_prime_factors : ∀ x ∈ n.primeFactors.sort (· ≥ ·), x ≠ 0 := by
          exact fun x hx => 𝒱 <| 𝓃 <| 𝔸 ( α := ℕ ) ( · ≥ · ) |>.1 hx;
        grind ) _;
    · exact 𝒭.mp ( rhoIdx_mem n ( by linarith ) ) |>.1;
    · exact 𝒭.mp ( rhoIdx_mem n ( by linarith ) ) |>.2
theorem W_le_M_sum (n : ℕ) (h2 : 2 ≤ omegaCount n) :
    𝒜 (rad n)
      ≤ score n (rhoIdx n) * (1 + ∑ r ∈ 𝒥 2 (omegaCount n), (1 : ℝ) / (hr r)) := by
  have h_score_le : ∀ r ∈ 𝒥 1 (omegaCount n), (if r = 1 then 𝒜 (pnth n 1) else (hr r : ℝ) * 𝒜 (pnth n r)) ≤ score n (rhoIdx n) := by
    intros r hr; exact (by
    exact rhoIdx_max n r ( by linarith ) hr);
  have h_sum_bound : ∑ r ∈ 𝒥 2 (omegaCount n), 𝒜 (pnth n r) ≤ ∑ r ∈ 𝒥 2 (omegaCount n), (score n (rhoIdx n)) / (hr r : ℝ) := by
    gcongr;
    rw [ le_div_iff₀ ( 𝓉.mpr <| one_le_hr _ <| by linarith [ 𝒭.mp ‹_› ] ) ];
    grind +qlia;
  convert add_le_add ( show 𝒜 ( pnth n 1 ) ≤ score n ( rhoIdx n ) from by
                        simpa using h_score_le 1 ( 𝒭.mpr ⟨ by norm_num, by linarith ⟩ ) ) h_sum_bound using 1 <;> (try with_reducible_and_instances rfl);
  · rw [ ← sum_log_pnth ];
    rw [ Finset.Icc_eq_cons_Ioc ( by linarith ), Finset.sum_cons ] ; aesop;
  · simp +decide [ div_eq_mul_inv, mul_add, 𝓣 _ _ _ ]
theorem weighted_prefix (η : ℝ) (hη : 0 < η) :
    ∃ T : ℕ, ∀ n, n ∈ Acal → T ≤ omegaCount n →
      (1 - η) / (2 * 𝒜 2) * 𝒜 (rad n) * 𝒜 (omegaCount n) / (omegaCount n)
        ≤ 𝒜 (Qcanon n) := by
  by_cases hη1 : η ≥ 1;
  · use 1; intros n hn hn'; exact le_trans ( div_nonpos_of_nonpos_of_nonneg ( mul_nonpos_of_nonpos_of_nonneg ( mul_nonpos_of_nonpos_of_nonneg ( div_nonpos_of_nonpos_of_nonneg ( by linarith ) ( by positivity ) ) ( 𝒧 ( mod_cast 𝒦 ( by
      exact 𝓠.mpr fun p hp => 𝒱 <| 𝓃 hp ) ) ) ) ( 𝒧 ( mod_cast 𝓭.mpr ( by
      finiteness ) ) ) ) ( 𝒻 _ ) ) ( 𝒧 ( mod_cast 𝒦 ( by
      exact 𝒱 ( 𝒦 ( by exact fun h => by have := Qcanon_squarefree n; simp_all +decide ) ) ) ) ) ;
  · 
    obtain ⟨ε, hε_pos, hε⟩ : ∃ ε > 0, (1 - η) * (2 * 𝒜 2 + ε) / (2 * 𝒜 2) < 1 := by
      exact ⟨ ( 2 * 𝒜 2 * ( 1 - ( 1 - η ) ) / 2 ) / ( 1 - η ), div_pos ( div_pos ( mul_pos ( mul_pos two_pos ( 𝒤 one_lt_two ) ) ( by linarith ) ) zero_lt_two ) ( by linarith ), by rw [ div_lt_iff₀ ( by positivity ) ] ; nlinarith [ 𝒤 one_lt_two, mul_div_cancel₀ ( 2 * 𝒜 2 * ( 1 - ( 1 - η ) ) / 2 ) ( by linarith : ( 1 - η ) ≠ 0 ) ] ⟩;
    set κ : ℝ := (1 - η) * (2 * 𝒜 2 + ε) / (2 * 𝒜 2) with hκ_def
    have hκ_lt_1 : κ < 1 := by
      exact hε;
    obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℕ, ∀ t : ℕ, T₁ ≤ t → (1 - η) / (2 * 𝒜 2) * (𝒜 t / t) ≤ 1 - κ := by
      have h_log_div_t_zero : 𝒝 (fun t : ℕ => 𝒜 t / t) 𝒞 (nhds 0) := by
        suffices h_log_recip : 𝒝 (fun y : ℝ => y * 𝒜 (1 / y)) (𝓥 (fun x => 1 / x) 𝒞) (nhds 0) by
          exact h_log_recip.comp ( ę tendsto_natCast_atTop_atTop ) |> fun h => h.congr ( by intros; simp +decide ; ring );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [ Pi.neg_def ] using 𝒸.neg.tendsto 0 );
      simpa using h_log_div_t_zero.const_mul _ |> fun h => h.eventually ( ge_mem_nhds <| by linarith );
    obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℕ, ∀ t : ℕ, T₀ ≤ t → (∑ r ∈ 𝒥 2 t, (1 : ℝ) / (hr r)) ≤ (2 * 𝒜 2 + ε) * t / 𝒜 t := by
      convert sum_inv_hr_le ε hε_pos using 1 <;> (try with_reducible_and_instances rfl);
    refine' ⟨ Max.max ( Max.max T₀ T₁ ) 3, fun n hn hn' => _ ⟩ ; simp_all +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm ];
    have h_simplify : (1 - η) / (2 * 𝒜 2) * 𝒜 (rad n) * 𝒜 (omegaCount n) / (omegaCount n) ≤ 𝒜 (rad n) / (1 + ∑ r ∈ 𝒥 2 (omegaCount n), (1 : ℝ) / (hr r)) := by
      have h_simplify : (1 - η) / (2 * 𝒜 2) * 𝒜 (omegaCount n) / (omegaCount n) * (1 + ∑ r ∈ 𝒥 2 (omegaCount n), (1 : ℝ) / (hr r)) ≤ 1 := by
        have := hT₁ ( omegaCount n ) hn'.2.1; have := hT₀ ( omegaCount n ) hn'.1; norm_num at *;
        field_simp at *;
        rw [ div_le_iff₀ ( by norm_cast; linarith ) ] at *;
        rw [ le_div_iff₀ ( 𝒤 <| by norm_cast; linarith ) ] at this;
        nlinarith [ show 0 ≤ ( 1 - η ) * 𝒜 ( omegaCount n ) by exact mul_nonneg ( sub_nonneg.2 hη1.le ) ( 𝒧 ( by norm_cast; linarith ) ) ];
      rw [ le_div_iff₀ ];
      · convert mul_le_mul_of_nonneg_right h_simplify ( 𝒧 <| show ( rad n : ℝ ) ≥ 1 from mod_cast 𝓭.mpr <| by
                                                                            exact 𝓠.mpr fun p hp => 𝒱 <| 𝓃 hp ) using 1 ; ring;
        ring;
      · exact add_pos_of_pos_of_nonneg zero_lt_one <| 𝕇 fun _ _ => by positivity;
    convert h_simplify.trans _ using 1 <;> (try with_reducible_and_instances rfl);
    · unfold rad; norm_num [ Finset.prod_natCast ] ; ring;
    · refine' le_trans _ ( log_Qcanon_ge_score n ( by linarith ) );
      have := W_le_M_sum n ( by linarith );
      rwa [ div_le_iff₀ ( add_pos_of_pos_of_nonneg zero_lt_one <| 𝕇 fun _ _ => by positivity ) ]
end Erdos768Comp
end S0
section S0
open scoped Classical BigOperators
open Finset Filter
namespace Erdos768Comp
open Erdos768
theorem omegaCount_le_log2 (m : ℕ) : omegaCount m ≤ Nat.log 2 m := by
  by_cases hm : m = 0;
  · aesop;
  · exact 𝔺 ( by decide ) ( by exact le_trans ( by simpa using 𝓰 fun p hp => 𝕅 <| 𝒩 hp ) <| 𝒹 ( 𝒦 hm ) <| 𝓾 m )
theorem three_le_Ht (t : ℕ) : 3 ≤ Ht t := by
  unfold Ht; omega
theorem hr_le_Ht {r t : ℕ} (h : r ≤ t) : hr r ≤ Ht t := by
  by_cases ht : t ≤ 1;
  · interval_cases t <;> interval_cases r <;> norm_num [ hr, sr, Ht ];
  · refine Nat.div_le_of_le_mul ?_;
    unfold sr Ht;
    have h_log : (Nat.log 2 t : ℝ) ≤ 𝒜 (t + 2) / 𝒜 2 := by
      rw [ le_div_iff₀ ( 𝒤 ( by norm_num ) ), ← 𝔿 ] ; exact 𝒰 ( by positivity ) ( by norm_cast; linarith [ 𝔆 2 ( by linarith : t ≠ 0 ) ] ) ;
    rw [ show ( 𝒜 ( t + 2 ) / ( 2 * 𝒜 2 ) ) = ( 𝒜 ( t + 2 ) / 𝒜 2 ) / 2 by ring ];
    exact 𝔏 <| by rw [ ← @ċ ℝ ] ; push_cast; linarith [ 𝕽 ( 𝒜 ( t + 2 ) / 𝒜 2 / 2 ), show ( Nat.log 2 r : ℝ ) ≤ Nat.log 2 t from mod_cast 𝕳 h ] ;
theorem sr_le_Lt {r t : ℕ} (hr2 : 2 ≤ r) (hrt : r ≤ t) :
    (sr r : ℝ) ≤ (3 / (2 * 𝒜 2)) * 𝒜 (t + 2) := by
  have h_log_bound : (Nat.log 2 r : ℝ) ≤ 𝒜 r / 𝒜 2 ∧ 𝒜 r ≤ 𝒜 (t + 2) := by
    exact ⟨ by rw [ le_div_iff₀ ( 𝒤 ( by norm_num ) ) ] ; erw [ ← 𝔿 ] ; exact 𝒰 ( by positivity ) ( mod_cast 𝔆 _ <| by linarith ), 𝒰 ( by positivity ) <| by norm_cast; linarith ⟩;
  rw [ div_mul_eq_mul_div, le_div_iff₀ ];
  · rw [ le_div_iff₀ ( 𝒤 one_lt_two ) ] at h_log_bound;
    unfold sr; norm_num; nlinarith [ show ( 𝒜 2 :ℝ ) > 0 by positivity, show ( 𝒜 4 :ℝ ) = 2 * 𝒜 2 by rw [ ← 𝔵 ] <;> norm_num, 𝒰 ( by norm_num ) ( show ( t:ℝ ) + 2 ≥ 4 by norm_cast; linarith ) ] ;
  · positivity
theorem one_add_log2_le (x : ℝ) (hx : 3 ≤ x) :
    (1 + Nat.log 2 ⌊x⌋₊ : ℝ) ≤ 𝒣 (2 * 𝒜 (𝒜 (3 * x))) := by
  rw [ two_mul, 𝔀, 𝔪 ( 𝒤 <| by linarith ) ];
  have h_bound : 1 + Nat.log 2 ⌊x⌋₊ ≤ 1 + 𝒜 x / 𝒜 2 := by
    gcongr;
    rw [ le_div_iff₀ ( 𝒤 ( by norm_num ) ), ← 𝔿 ] ; exact 𝒰 ( by positivity ) ( by exact le_trans ( mod_cast 𝔆 _ <| 𝒱 <| 𝕗.mpr <| by linarith ) <| 𝓬 <| by positivity ) ;
  have h_log_ge_two : 2 ≤ 𝒜 (3 * x) := by
    rw [ 𝒯 ( by positivity ) ];
    have := 𝓊.le ; norm_num1 at * ; rw [ show ( 2 : ℝ ) = 1 + 1 by norm_num, 𝔀 ] ; nlinarith [ 𝒷 1 ];
  rw [ 𝓀 ( by positivity ) ( by positivity ) ] at *;
  have := 𝔋 ; norm_num at * ; nlinarith [ 𝓫 zero_lt_two, 𝒰 ( by positivity ) ( by linarith : ( 3 : ℝ ) ≥ 2 ), mul_div_cancel₀ ( 𝒜 x ) ( ne_of_gt ( 𝒤 one_lt_two ) ) ]
theorem one_le_Lt (t : ℕ) (ht : 2 ≤ t) : 1 ≤ 𝒜 (t + 2) := by
  exact 𝒯 ( by positivity ) |>.2 ( by linarith [ 𝓊.le, show ( t : ℝ ) ≥ 2 by norm_cast ] )
theorem comb_G_le (x : ℝ) (hx : 3 ≤ x) (t r m : ℕ) (hr2 : 2 ≤ r) (hrt : r ≤ t)
    (hm : m ≤ ⌊x⌋₊) :
    ((2 : ℝ) ^ (hr r) * ((1 + omegaCount m : ℕ) : ℝ) ^ (sr r) * 2 ^ (hr r * sr r)
        * ((1 + Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ^ (hr r))
      ≤ 𝒣 (100 * ((𝒜 (t + 2)) ^ 2
          + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x)))) := by
  have h_simplified : 𝒜 (2 ^ (hr r) * (1 + omegaCount m) ^ (sr r) * 2 ^ (hr r * sr r) * (1 + Nat.log 2 ⌊x⌋₊) ^ (hr r)) ≤ 100 * ((𝒜 (t + 2)) ^ 2 + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x))) := by
    have h_simplified : (hr r : ℝ) * 𝒜 2 + (sr r : ℝ) * 𝒜 (1 + omegaCount m) + (hr r * sr r : ℝ) * 𝒜 2 + (hr r : ℝ) * 𝒜 (1 + Nat.log 2 ⌊x⌋₊) ≤ 100 * ((𝒜 (t + 2)) ^ 2 + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x))) := by
      have hlog2 : 𝒜 2 ≤ 1 := by
        exact Real.log_two_lt_d9.le.trans <| by norm_num;
      have hlogx : 𝒜 (1 + Nat.log 2 ⌊x⌋₊) ≤ 2 * 𝒜 (𝒜 (3 * x)) := by
        convert 𝒰 ?_ ( one_add_log2_le x hx ) using 1 <;> (try with_reducible_and_instances rfl);
        · norm_num;
        · positivity
      have hlogm : 𝒜 (1 + omegaCount m) ≤ 2 * 𝒜 (𝒜 (3 * x)) := by
        refine' le_trans _ hlogx;
        gcongr;
        exact le_trans ( omegaCount_le_log2 m ) ( 𝕳 hm )
      have hS : (sr r : ℝ) ≤ (3 / (2 * 𝒜 2)) * 𝒜 (t + 2) := by
        convert sr_le_Lt hr2 hrt using 1 <;> (try with_reducible_and_instances rfl)
      have hHS : (hr r : ℝ) ≤ (sr r : ℝ) := by
        exact_mod_cast 𝓄 _ _
      have hLt : 1 ≤ 𝒜 (t + 2) := by
        exact one_le_Lt t ( by linarith )
      have hLL : 0 ≤ 𝒜 (𝒜 (3 * x)) := by
        exact 𝒧 ( by rw [ 𝒯 ( by positivity ) ] ; exact 𝓊.le.trans ( by norm_num; linarith ) );
      set c : ℝ := 3 / (2 * 𝒜 2)
      have hc_pos : 0 < c := by
        positivity;
      have h_subst : (hr r : ℝ) * 𝒜 2 + (sr r : ℝ) * (2 * 𝒜 (𝒜 (3 * x))) + (hr r * sr r : ℝ) * 𝒜 2 + (hr r : ℝ) * (2 * 𝒜 (𝒜 (3 * x))) ≤ (c + c^2) * (𝒜 (t + 2))^2 + 4 * c * 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x)) := by
        nlinarith [ mul_le_mul_of_nonneg_left hlog2 ( show 0 ≤ ( hr r : ℝ ) by positivity ), mul_le_mul_of_nonneg_left hlog2 ( show 0 ≤ ( sr r : ℝ ) by positivity ), mul_le_mul_of_nonneg_left hlog2 ( show 0 ≤ c * 𝒜 ( t + 2 ) by positivity ), mul_le_mul_of_nonneg_left hlog2 ( show 0 ≤ c ^ 2 * 𝒜 ( t + 2 ) ^ 2 by positivity ) ];
      have hc_approx : c < 2.2 := by
        rw [ div_lt_iff₀ ] <;> have := 𝔋 <;> norm_num at * <;> linarith;
      nlinarith [ mul_le_mul_of_nonneg_left hc_approx.le ( sq_nonneg ( 𝒜 ( t + 2 ) ) ), mul_le_mul_of_nonneg_left hc_approx.le ( mul_nonneg ( 𝒧 ( show ( t:ℝ ) + 2 ≥ 1 by linarith ) ) hLL ) ];
    convert h_simplified using 1 <;> (try with_reducible_and_instances rfl) ; rw [ 𝓀, 𝓀, 𝓀 ] <;> first | positivity | norm_num;
  exact le_trans ( by rw [ 𝔪 ( by positivity ) ] ; norm_cast ) ( 𝓎.mpr h_simplified )
theorem fixed_prefix_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 3 ≤ x → ∀ t r m : ℕ, 2 ≤ r → r ≤ t →
      ((fixedFiber x t r m).card : ℝ)
        ≤ (tauCount m : ℝ) ^ (Ht t) * 𝒣 (C * ((𝒜 (t + 2)) ^ 2
              + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x)))) := by
  refine' ⟨ 100, by norm_num, fun x hx t r m hr2 hrt => _ ⟩;
  by_cases h : ( fixedFiber x t r m ).Nonempty;
  · obtain ⟨ n₀, hn₀ ⟩ := h;
    refine' le_trans _ ( mul_le_mul_of_nonneg_left ( comb_G_le x hx t r m hr2 hrt _ ) _ );
    · refine' le_trans _ ( mul_le_mul_of_nonneg_right ( pow_le_pow_right₀ ( mod_cast 𝓭.mpr <| _ ) <| hr_le_Ht hrt ) <| by positivity );
      · convert fixed_prefix_card_le x t r m hx hr2 hrt using 1 <;> (try with_reducible_and_instances rfl);
        norm_cast ; ring_nf;
      · exact ne_of_gt <| 𝕻.mpr ⟨ 1, Nat.one_mem_divisors.mpr <| by
          intro h; simp_all +decide [ fixedFiber ] ;
          exact absurd ( hn₀.2.2.2.resolve_left ( by exact ne_of_gt ( 𝒦 ( by exact ne_of_gt ( 𝒦 ( by exact ne_of_gt ( 𝒦 ( by exact ne_of_gt ( 𝒦 ( by exact fun h => by have := Qr_dvd n₀ r ( by linarith ) ( by linarith ) ( by linarith ) ; aesop ) ) ) ) ) ) ) ) ) ) ( not_lt_of_ge ( 𝒹 ( by linarith ) ( Qr_dvd n₀ r ( by linarith ) ( by linarith ) ( by linarith ) ) ) ) ⟩;
    · unfold fixedFiber at hn₀;
      norm_num +zetaDelta at *;
      exact hn₀.2.2.2 ▸ 𝓄 _ _ |> le_trans <| hn₀.1.2;
    · positivity;
  · rw [ Finset.not_nonempty_iff_eq_empty.mp h ] ; norm_num ; positivity
theorem pnth1_mem (n : ℕ) (h : 1 ≤ omegaCount n) : pnth n 1 ∈ n.primeFactors := by
  unfold pnth; simp +decide [ omegaCount ] at h ⊢;
  rcases x : n.primeFactors.sort ( fun x1 x2 => x2 ≤ x1 ) with ( _ | ⟨ a, _ | ⟨ b, l ⟩ ⟩ ) <;> simp_all +decide;
  · replace x := congr_arg 𝖟 x ; aesop;
  · replace x := congr_arg 𝔶 x; rw [ 𝓯 ] at x; specialize x a; aesop;
  · replace x := congr_arg 𝔶 x; rw [ 𝓯 ] at x; specialize x a; aesop;
noncomputable def oneprimeSet (x : ℝ) (t m : ℕ) : Finset ℕ :=
  (𝒥 1 ⌊x⌋₊).filter (fun n => n ∈ Acal ∧ omegaCount n = t ∧ n / pnth n 1 = m)
theorem oneprime_card_le (x : ℝ) (t m : ℕ) (ht : 2 ≤ t) :
    (oneprimeSet x t m).card ≤ tauCount m * (1 + Nat.log 2 ⌊x⌋₊) := by
  set f : ℕ → ℕ × ℕ := fun n => (Dwit n (pnth n 1), List.idxOf (pnth n 1) ((Dwit n (pnth n 1) - 1).primeFactors.sort (· ≤ ·))) with hf_def;
  have h_mapsTo : ∀ n ∈ oneprimeSet x t m, f n ∈ m.divisors ×ˢ 𝓓 (1 + Nat.log 2 ⌊x⌋₊) := by
    intro n hn
    simp [f] at *;
    refine' ⟨ ⟨ _, _ ⟩, _ ⟩;
    · have h_coprime : 𝒪 (Dwit n (pnth n 1)) (pnth n 1) := by
        apply 𝔣; exact (by
          have := Dwit_not_dvd n (pnth n 1) (by
          exact 𝒢.mp hn |>.2.1) (by
          exact 𝒩 ( pnth1_mem n ( by linarith [ 𝒢.mp hn ] ) )) (by
          exact 𝒼 ( pnth1_mem n ( by linarith [ 𝒢.mp hn ] ) )) (by
          exact 𝒱 ( 𝒭.mp ( 𝒢.mp hn |>.1 ) |>.1 ))
          exact 𝔮 ( by
            exact 𝒩 ( pnth1_mem n ( by linarith [ 𝒢.mp hn ] ) ) ) |>.2 this);
      have h_div : Dwit n (pnth n 1) ∣ n := by
        apply (Dwit_spec n (pnth n 1) (by
        exact 𝒢.mp hn |>.2.1) (by
        exact 𝒩 ( pnth1_mem n ( by linarith [ 𝒢.mp hn |>.2.2.1 ] ) )) (by
        exact 𝒼 ( pnth1_mem n ( by linarith [ 𝒢.mp hn |>.2.2.1 ] ) )) (by
        unfold oneprimeSet at hn; aesop;)).left;
      have h_div_m : Dwit n (pnth n 1) ∣ m * pnth n 1 := by
        convert h_div using 1 <;> (try with_reducible_and_instances rfl);
        rw [ ← 𝒢.mp hn |>.2.2.2, 𝓧 ];
        exact 𝒼 ( pnth1_mem n ( by linarith [ 𝒢.mp hn |>.2.2.1 ] ) );
      exact h_coprime.dvd_of_dvd_mul_right h_div_m;
    · intro hm; simp_all +decide [ oneprimeSet ] ;
      have := pnth1_mem n ( by linarith ) ; simp_all +decide ;
      exact hn.2.2.2.elim ( fun h => by aesop ) fun h => by linarith [ 𝒹 ( 𝒦 this.2.2 ) this.2.1 ] ;
    · refine' lt_of_lt_of_le ( 𝕔.mpr _ ) _;
      · have := Dwit_spec n ( pnth n 1 ) ?_ ?_ ?_ ?_ <;> simp_all +decide [ 𝔧 ];
        · have := pnth1_mem n ?_ <;> simp_all +decide [ 𝔧 ];
          · exact ⟨ by rw [ ← 𝕡 ( Dwit n ( pnth n 1 ) ) ( pnth n 1 ), ‹n % Dwit n ( pnth n 1 ) = 0 ∧ 1 < Dwit n ( pnth n 1 ) ∧ Dwit n ( pnth n 1 ) % pnth n 1 = 1›.2.2 ] ; norm_num [ Nat.add_mod, Nat.mul_mod, 𝕜 this.1.one_lt ], 𝔎 <| by linarith ⟩;
          · contrapose! this; interval_cases n <;> simp_all +decide ;
        · exact 𝒢.mp hn |>.2.1;
        · exact 𝒩 ( pnth1_mem n ( by linarith [ 𝒢.mp hn |>.2.2.1 ] ) );
        · exact 𝖛 <| 𝒼 <| pnth1_mem n <| by linarith [ 𝒢.mp hn |>.2.2.1 ] ;
        · exact 𝒱 ( 𝒭.mp ( 𝒢.mp hn |>.1 ) |>.1 );
      · have h_Dwit_le_floor : Dwit n (pnth n 1) - 1 ≤ ⌊x⌋₊ := by
          have h_Dwit_le_floor : Dwit n (pnth n 1) ≤ n := by
            have h_Dwit_le_n : Dwit n (pnth n 1) ∣ n := by
              apply (Dwit_spec n (pnth n 1) (by
              exact 𝒢.mp hn |>.2.1) (by
              exact 𝒩 ( pnth1_mem n ( by linarith [ 𝒢.mp hn ] ) )) (by
              exact 𝒼 ( pnth1_mem n ( by linarith [ 𝒢.mp hn ] ) )) (by
              exact 𝒱 ( 𝒭.mp ( 𝒢.mp hn |>.1 ) |>.1 ))).left;
            apply 𝒹 (𝒦 (by
            exact 𝒱 ( 𝒭.mp ( 𝒢.mp hn |>.1 ) |>.1 ))) h_Dwit_le_n;
          exact Nat.sub_le_of_le_add <| by linarith [ show n ≤ ⌊x⌋₊ from 𝒭.mp ( 𝒢.mp hn |>.1 ) |>.2 ] ;
        have h_prime_factors_card : (Dwit n (pnth n 1) - 1).primeFactors.card ≤ Nat.log 2 (Dwit n (pnth n 1) - 1) := by
          exact omegaCount_le_log2 _;
        simp +zetaDelta at *;
        exact le_trans h_prime_factors_card ( 𝔬 ( 𝕳 <| Nat.sub_le_sub_right h_Dwit_le_floor 1 ) <| by simp +arith +decide );
  have h_injOn : ∀ n n' : ℕ, n ∈ oneprimeSet x t m → n' ∈ oneprimeSet x t m → f n = f n' → n = n' := by
    intros n n' hn hn' h_eq
    have hp_mem : ∀ k ∈ oneprimeSet x t m, pnth k 1 ∈ k.primeFactors := by
      intro k hk; exact pnth1_mem k (by grind +locals)
    have hp_dvd : ∀ k ∈ oneprimeSet x t m, pnth k 1 ∣ Dwit k (pnth k 1) - 1 := by
      intro k hk
      have hpk := hp_mem k hk
      have hspec := Dwit_spec k (pnth k 1) (𝒢.mp hk |>.2.1)
        (𝒩 hpk) (𝒼 hpk)
        (𝒱 (𝒭.mp (𝒢.mp hk |>.1) |>.1))
      exact 𝖜 (by
        rw [← 𝕡 (Dwit k (pnth k 1)) (pnth k 1), hspec.2.2]
        norm_num [𝕜 (𝕯 (𝒩 hpk))])
    have hDpos : ∀ k ∈ oneprimeSet x t m, 1 < Dwit k (pnth k 1) := by
      intro k hk
      have hpk := hp_mem k hk
      exact (Dwit_spec k (pnth k 1) (𝒢.mp hk |>.2.1)
        (𝒩 hpk) (𝒼 hpk)
        (𝒱 (𝒭.mp (𝒢.mp hk |>.1) |>.1))).2.1
    have hmemL : ∀ k ∈ oneprimeSet x t m,
        pnth k 1 ∈ (Dwit k (pnth k 1) - 1).primeFactors.sort (· ≤ ·) := by
      intro k hk
      rw [𝔸]
      exact 𝔹.mpr ⟨𝒩 (hp_mem k hk),
        hp_dvd k hk, 𝔎 (hDpos k hk)⟩
    have hDeq : Dwit n (pnth n 1) = Dwit n' (pnth n' 1) := congrArg Prod.fst h_eq
    have hsnd := congrArg Prod.snd h_eq
    simp only [f] at hsnd
    rw [hDeq] at hsnd
    have hmem := hmemL n hn
    rw [hDeq] at hmem
    have hp_eq : pnth n 1 = pnth n' 1 := (List.idxOf_inj hmem).mp hsnd
    have h_n : n = m * pnth n 1 := by
      rw [← 𝒢.mp hn |>.2.2.2, 𝓧 (𝒼 (hp_mem n hn))]
    have h_n' : n' = m * pnth n' 1 := by
      rw [← 𝒢.mp hn' |>.2.2.2, 𝓧 (𝒼 (hp_mem n' hn'))]
    rw [h_n, h_n', hp_eq]
  calc (oneprimeSet x t m).card
      = (𝓪 f (oneprimeSet x t m)).card :=
        (𝕂 (fun n hn n' hn' h => h_injOn n n' hn hn' h)).symm
    _ ≤ (m.divisors ×ˢ 𝓓 (1 + Nat.log 2 ⌊x⌋₊)).card := 𝓑 (𝕕.mpr h_mapsTo)
    _ = tauCount m * (1 + Nat.log 2 ⌊x⌋₊) := by
        rw [𝖝, Ĕ]
theorem oneprime_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 3 ≤ x → ∀ t m : ℕ, 2 ≤ t →
      ((oneprimeSet x t m).card : ℝ)
        ≤ (tauCount m : ℝ) ^ (Ht t) * 𝒣 (C * ((𝒜 (t + 2)) ^ 2
              + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x)))) := by
  refine' ⟨ 2, by norm_num, _ ⟩;
  intros x hx t m ht
  by_cases htau : tauCount m = 0;
  · by_cases hm : m = 0 <;> simp_all +decide [ tauCount ];
    rw [ 𝖞.mpr ] <;> norm_num [ oneprimeSet ];
    · positivity;
    · intro n hn₁ hn₂ hn₃ hn₄; exact ⟨ 𝒱 <| 𝓃 <| pnth1_mem n <| by linarith, 𝒹 hn₁ <| 𝒼 <| pnth1_mem n <| by linarith ⟩ ;
  · 
    have h_bound : (oneprimeSet x t m).card ≤ (tauCount m : ℝ) * 𝒣 (2 * 𝒜 (𝒜 (3 * x))) := by
      refine le_trans ?_ ( mul_le_mul_of_nonneg_left ( one_add_log2_le x hx ) <| 𝒻 _ );
      exact_mod_cast oneprime_card_le x t m ht;
    refine le_trans h_bound ?_;
    gcongr;
    · exact_mod_cast Nat.le_self_pow ( by linarith [ three_le_Ht t ] ) _;
    · nlinarith only [ show 1 ≤ 𝒜 ( t + 2 ) from by rw [ 𝒯 ( by positivity ) ] ; exact 𝓊.le.trans ( by norm_num; linarith [ show ( t : ℝ ) ≥ 2 by norm_cast ] ), show 0 ≤ 𝒜 ( 𝒜 ( 3 * x ) ) from 𝒧 <| by rw [ 𝒯 <| by positivity ] ; exact 𝓊.le.trans <| by norm_num; linarith [ show ( x : ℝ ) ≥ 3 by norm_cast ] ]
theorem canonical_fiber_bound :
    ∃ Cfib : ℝ, 0 < Cfib ∧ ∀ (x : ℝ), 3 ≤ x → ∀ t : ℕ, 2 ≤ t → ∀ m : ℕ,
      (((𝒥 1 ⌊x⌋₊).filter
          (fun n => n ∈ Acal ∧ omegaCount n = t ∧ n / Qcanon n = m)).card : ℝ)
        ≤ (tauCount m : ℝ) ^ (Ht t) * 𝒣 (Cfib * ((𝒜 (t + 2)) ^ 2
              + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x)))) := by
  obtain ⟨C₁, hC₁pos, hfix⟩ := fixed_prefix_exp
  obtain ⟨C₂, hC₂pos, hone⟩ := oneprime_exp
  set Cfib := max C₁ C₂ + 1
  have hCfibpos : 0 < Cfib := by
    positivity
  use Cfib;
  refine' ⟨ hCfibpos, fun x hx t ht m => _ ⟩;
  set F := (𝒥 1 ⌊x⌋₊).filter (fun n => n ∈ Acal ∧ omegaCount n = t ∧ n / Qcanon n = m);
  have hFfib : ∀ r ∈ 𝒥 1 t, ((F.filter (fun n => rhoIdx n = r)).card : ℝ) ≤ (tauCount m : ℝ) ^ (Ht t) * 𝒣 (max C₁ C₂ * ((𝒜 (t + 2)) ^ 2 + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x)))) := by
    intro r hr; by_cases hr1 : r = 1 <;> simp_all +decide ;
    · refine' le_trans _ ( le_trans ( hone x hx t m ht ) _ );
      · refine' mod_cast 𝓑 _;
        simp +contextual [ 𝔥, oneprimeSet ];
        simp +zetaDelta at *;
        unfold Qcanon; aesop;
      · gcongr;
        · exact add_nonneg ( sq_nonneg _ ) ( mul_nonneg ( 𝒧 ( by linarith ) ) ( 𝒧 ( by rw [ 𝒯 ( by positivity ) ] ; exact 𝓊.le.trans ( by norm_num; linarith ) ) ) );
        · exact le_max_right _ _;
    · refine' le_trans _ ( mul_le_mul_of_nonneg_left ( 𝓎.mpr <| mul_le_mul_of_nonneg_right ( le_max_left _ _ ) <| add_nonneg ( sq_nonneg _ ) <| mul_nonneg ( 𝒧 <| by norm_cast; linarith ) <| 𝒧 <| _ ) <| by positivity );
      · refine' le_trans _ ( hfix x hx t r m ( Nat.lt_of_le_of_ne hr.1 ( Ne.symm hr1 ) ) hr.2 );
        refine' mod_cast 𝓑 _;
        simp +contextual [ 𝔥, fixedFiber ];
        simp +zetaDelta at *;
        unfold Qcanon; aesop;
      · exact 𝒯 ( by positivity ) |>.2 ( by exact 𝓊.le.trans ( by norm_num; linarith ) );
  have hFfib_sum : ((F).card : ℝ) ≤ (t : ℝ) * (tauCount m : ℝ) ^ (Ht t) * 𝒣 (max C₁ C₂ * ((𝒜 (t + 2)) ^ 2 + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x)))) := by
    have hFfib_sum : ((F).card : ℝ) = ∑ r ∈ 𝒥 1 t, ((F.filter (fun n => rhoIdx n = r)).card : ℝ) := by
      rw_mod_cast [ ← 𝕪 ];
      · congr with n ; simp +decide;
        intro hn; have := rhoIdx_mem n ( by linarith [ 𝒢.mp hn ] ) ; aesop;
      · exact fun a ha b hb hab => 𝔴.mpr fun x hx₁ hx₂ => hab <| by aesop;
    exact hFfib_sum.symm ▸ le_trans ( 𝓂 hFfib ) ( by norm_num; linarith );
  have h_bound : (t : ℝ) * 𝒣 (max C₁ C₂ * ((𝒜 (t + 2)) ^ 2 + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x)))) ≤ 𝒣 ((max C₁ C₂ + 1) * ((𝒜 (t + 2)) ^ 2 + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x)))) := by
    rw [ ← 𝔅 ( by positivity ) ( by positivity ), 𝓀 ( by positivity ) ( by positivity ), 𝓔, 𝓔 ];
    nlinarith only [ show 𝒜 t ≤ 𝒜 ( t + 2 ) by exact 𝒰 ( by positivity ) ( by linarith ), show 𝒜 ( t + 2 ) ≥ 1 by exact 𝒯 ( by positivity ) |>.2 <| by exact 𝓊.le.trans <| by norm_num; linarith [ show ( t : ℝ ) ≥ 2 by norm_cast ], show 0 ≤ 𝒜 ( 𝒜 ( 3 * x ) ) by exact 𝒧 <| by rw [ 𝒯 <| by positivity ] ; exact 𝓊.le.trans <| by norm_num; linarith, show 0 ≤ max C₁ C₂ by positivity ];
  exact hFfib_sum.trans ( by convert mul_le_mul_of_nonneg_left h_bound ( by positivity : 0 ≤ ( tauCount m : ℝ ) ^ Ht t ) using 1 <;> (try with_reducible_and_instances rfl) ; ring )
theorem omega_Qcanon_le (n : ℕ) (h2 : 2 ≤ omegaCount n) :
    omegaCount (Qcanon n) ≤ Ht (omegaCount n) := by
  by_cases h : rhoIdx n = 1;
  · 
    have hQcanon : Qcanon n = pnth n 1 := by
      unfold Qcanon; aesop;
    have homegaCount_pnth : omegaCount (pnth n 1) ≤ 1 := by
      unfold pnth omegaCount;
      rcases x : n.primeFactors.sort ( fun x1 x2 => x1 ≥ x2 ) with ( _ | ⟨ a, _ | ⟨ b, l ⟩ ⟩ ) <;> simp_all +decide;
      · replace x := congr_arg 𝖟 x; simp_all +decide ;
      · replace x := congr_arg 𝔶 x; rw [ 𝓯 ] at x; specialize x a; aesop;
    exact hQcanon ▸ homegaCount_pnth.trans ( by linarith [ three_le_Ht ( omegaCount n ) ] );
  · rw [ show Qcanon n = Qr n ( rhoIdx n ) from ?_ ];
    · rw [ Qr_omega ];
      · exact hr_le_Ht ( rhoIdx_mem n ( by linarith ) |> 𝒭.mp |> And.right );
      · exact 𝒭.mp ( rhoIdx_mem n ( by linarith ) ) |>.1;
      · exact 𝒭.mp ( rhoIdx_mem n ( by linarith ) ) |>.2;
    · exact if_neg h
end Erdos768Comp
end S0
section S0
open scoped Classical BigOperators
open Finset Filter
namespace Erdos768
theorem tendsto_loglog_aux : 𝒝 (fun x : ℝ => 𝒜 (𝒜 x)) 𝒞 𝒞 :=
  𝒨.comp 𝒨
theorem tendsto_sqrtlog_aux : 𝒝 (fun x : ℝ => 𝒠 (𝒜 x)) 𝒞 𝒞 :=
  𝖐.comp 𝒨
theorem canonical_compression_exists :
    ∃ (Cfib : ℝ) (Q : ℕ → ℕ), 0 < Cfib ∧
      (∀ n, Squarefree (Q n)) ∧
      (∀ n, n ∈ Acal → 2 ≤ omegaCount n → Q n ∣ n) ∧
      (∀ n, n ∈ Acal → 2 ≤ omegaCount n → omegaCount (Q n) ≤ Ht (omegaCount n)) ∧
      (∀ x : ℝ, 3 ≤ x → ∀ t : ℕ, 2 ≤ t → ∀ m : ℕ,
        (((𝒥 1 ⌊x⌋₊).filter
            (fun n => n ∈ Acal ∧ omegaCount n = t ∧ n / Q n = m)).card : ℝ)
          ≤ (tauCount m : ℝ) ^ (Ht t) * 𝒣 (Cfib * ((𝒜 (t + 2)) ^ 2
                + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x))))) ∧
      (∀ η : ℝ, 0 < η → ∃ T : ℕ, ∀ n, n ∈ Acal → T ≤ omegaCount n →
        (1 - η) / (2 * 𝒜 2)
            * 𝒜 (rad n) * 𝒜 (omegaCount n) / (omegaCount n)
          ≤ 𝒜 (Q n)) := by
  obtain ⟨Cfib, hCfib, hfiber⟩ := Erdos768Comp.canonical_fiber_bound
  exact ⟨Cfib, Erdos768Comp.Qcanon, hCfib, Erdos768Comp.Qcanon_squarefree,
    fun n hn h2 => Erdos768Comp.Qcanon_dvd n hn h2,
    fun n _ h2 => Erdos768Comp.omega_Qcanon_le n h2,
    hfiber, Erdos768Comp.weighted_prefix⟩
theorem irregular_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in 𝒞,
      (((𝒥 1 ⌊x⌋₊).filter
          (fun n : ℕ => (n : ℝ) ≤ x * 𝒣 (-4 * Sscale x)
            ∨ 𝒣 (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))).card : ℝ)
        ≤ x * 𝒣 (-(c₀ - ε) * Sscale x) := by
  have h_S_inf : 𝒝 Sscale 𝒞 𝒞 := by
    exact 𝒝.atTop_mul_atTop₀ ( tendsto_sqrtlog_aux ) <| 𝒨.comp <| 𝒨;
  have h_bound : ∀ᶠ x in 𝒞, (((𝒥 1 ⌊x⌋₊).filter
    (fun n : ℕ => (n : ℝ) ≤ x * 𝒣 (-4 * Sscale x) ∨ 𝒣 (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))).card : ℝ) ≤ x * 𝒣 (-2 * Sscale x) * (1 + Classical.choose (Erdos768.radical_defect_tail)) := by
      filter_upwards [ 𝒡 1, h_S_inf.eventually_gt_atTop 0 ] with x hx₁ hx₂;
      have h_card_A : (((𝒥 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ x * 𝒣 (-4 * Sscale x))).card : ℝ) ≤ x * 𝒣 (-4 * Sscale x) := by
        refine' le_trans _ ( 𝓬 ( by positivity ) );
        exact_mod_cast le_trans ( 𝓑 <| show 𝒳 ( fun n : ℕ => ( n : ℝ ) ≤ x * 𝒣 ( -4 * Sscale x ) ) ( 𝒥 1 ⌊x⌋₊ ) ⊆ 𝒥 1 ⌊x * 𝒣 ( -4 * Sscale x ) ⌋₊ from fun n hn => 𝒭.mpr ⟨ 𝒭.mp ( 𝒢.mp hn |>.1 ) |>.1, 𝕶 <| 𝒢.mp hn |>.2 ⟩ ) <| by simp;
      have h_card_B : (((𝒥 1 ⌊x⌋₊).filter (fun n : ℕ => 𝒣 (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))).card : ℝ) ≤ Classical.choose (Erdos768.radical_defect_tail) * x * 𝒣 (-2 * Sscale x) := by
        have := Classical.choose_spec Erdos768.radical_defect_tail;
        convert this.2 x ( 𝒣 ( 4 * Sscale x ) ) hx₁.le ( Ĥ ( by positivity ) ) using 1 <;> (try with_reducible_and_instances rfl) ; norm_num [ 𝓩 ( 𝓇 _ ) ] ; ring_nf;
        norm_num;
      have h_card_union : (((𝒥 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ x * 𝒣 (-4 * Sscale x) ∨ 𝒣 (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))).card : ℝ) ≤ (((𝒥 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ x * 𝒣 (-4 * Sscale x))).card : ℝ) + (((𝒥 1 ⌊x⌋₊).filter (fun n : ℕ => 𝒣 (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))).card : ℝ) := by
        norm_cast
        rw [ Finset.filter_or ]
        exact 𝕥 _ _
      nlinarith [ 𝓇 ( -4 * Sscale x ), 𝓎.mpr ( show -4 * Sscale x ≤ -2 * Sscale x by linarith ) ];
  have h_exp_inf : 𝒝 (fun x => 𝒣 ((2 - (c₀ - ε)) * Sscale x)) 𝒞 𝒞 := by
    refine' 𝕞.comp ( 𝓁 _ h_S_inf );
    unfold c₀; nlinarith [ show 𝒠 ( 𝒜 2 ) > 1 / 2 by exact 𝕣 ( by have := 𝔋; norm_num1 at *; linarith ), 𝒲 ( 𝒜 2 ), 𝓖 ( show 0 ≤ 𝒜 2 by positivity ), mul_div_cancel₀ 1 ( show ( 2 * 𝒠 ( 𝒜 2 ) ) ≠ 0 by positivity ) ] ;
  filter_upwards [ h_bound, h_exp_inf.eventually_gt_atTop ( 1 + Classical.choose ( Erdos768.radical_defect_tail ) ), 𝒡 1 ] with x hx₁ hx₂ hx₃;
  refine le_trans hx₁ ?_;
  rw [ mul_assoc ];
  exact mul_le_mul_of_nonneg_left ( by convert mul_le_mul_of_nonneg_left hx₂.le ( 𝔜 ( -2 * Sscale x ) ) using 1 <;> (try with_reducible_and_instances rfl) ; rw [ ← 𝔀 ] ; ring_nf ) ( by positivity )
theorem neg_t_log_div_mono (a b t : ℝ) (ht : 0 < t) (htb : t ≤ b) (hba : b ≤ a) :
    -t * 𝒜 (t / a) + t ≤ -b * 𝒜 (b / a) + b := by
  by_cases h : a = 0 <;> by_cases h' : b = 0 <;> by_cases h'' : t = 0 <;> simp_all +decide [ 𝓦 ];
  · grind +revert;
  · have := 𝓫 ( show 0 < b / t by exact div_pos ( by linarith ) ht );
    rw [ 𝓦 ] at this <;> try linarith;
    nlinarith [ mul_div_cancel₀ b ht.ne', 𝒰 ( by linarith ) htb, 𝒰 ( by linarith ) hba ]
theorem loglog_ratio_tendsto :
    𝒝
      (fun x : ℝ => 𝒜 (𝒜 (1 + 𝒜 x)) / 𝒜 (𝒜 x))
      𝒞 (nhds 0) := by
  suffices h_log : 𝒝 (fun y : ℝ => 𝒜 (𝒜 (1 + y)) / 𝒜 y) 𝒞 (nhds 0) by
    exact h_log.comp ( 𝒨 );
  suffices h_log : 𝒝 (fun y : ℝ => 𝒜 (𝒜 y + 𝒜 (1 + 1 / y)) / 𝒜 y) 𝒞 (nhds 0) by
    refine h_log.congr' ( by filter_upwards [ 𝒡 0 ] with y hy using by rw [ one_add_div hy.ne', 𝓦 ( by positivity ) ( by positivity ) ] ; ring_nf );
  suffices h_log : 𝒝 (fun y : ℝ => (𝒜 (𝒜 y) + 𝒜 (1 + 𝒜 (1 + 1 / y) / 𝒜 y)) / 𝒜 y) 𝒞 (nhds 0) by
    refine h_log.congr' ( by filter_upwards [ 𝒡 1 ] with y hy using by rw [ one_add_div ( ne_of_gt <| 𝒤 hy ), 𝓦 ( ne_of_gt <| add_pos ( 𝒤 hy ) <| 𝒤 <| by norm_num; linarith ) ( ne_of_gt <| 𝒤 hy ) ] ; ring );
  have h_log_log : 𝒝 (fun y : ℝ => 𝒜 (𝒜 y) / 𝒜 y) 𝒞 (nhds 0) := by
    suffices h_log_z : 𝒝 (fun z : ℝ => 𝒜 z / z) 𝒞 (nhds 0) by
      exact h_log_z.comp ( 𝒨 );
    suffices h_log_recip : 𝒝 (fun w : ℝ => -w * 𝒜 w) (𝓥 (fun z => 1 / z) 𝒞) (nhds 0) by
      exact h_log_recip.congr ( by simp +contextual [ div_eq_inv_mul ] );
    norm_num;
    exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [𝓱, Pi.neg_def, div_eq_mul_inv] using 𝒸.neg.tendsto 0 );
  simpa [ add_div ] using h_log_log.add ( 𝓹 ( 𝓢 ( tendsto_const_nhds.add ( 𝓹 ( 𝓢 ( tendsto_const_nhds.add ( tendsto_inv_atTop_zero ) ) ( by norm_num ) ) ( 𝒨 ) ) ) ( by norm_num ) ) ( 𝒨 ) )
theorem ordinary_rate_exp (C ζ : ℝ) (hC : 0 < C) (hζ : 0 < ζ) :
    ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ, 𝒜 (1 + 𝒜 x) < (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
      -(t : ℝ) * 𝒜 ((t : ℝ) / 𝒜 (1 + 𝒜 x)) + (t : ℝ)
        ≤ -((t : ℝ) / 𝒠 (𝒜 x) / 2 - ζ) * Sscale x := by
  have h_eventually : ∃ x₀ : ℝ, ∀ x ≥ x₀, 3 ≤ 𝒜 x ∧ 1 ≤ 𝒜 (1 + 𝒜 x) ∧ C ≤ 𝒜 (1 + 𝒜 x) ∧ C * (𝒜 (𝒜 (1 + 𝒜 x)) - 𝒜 C + 1) ≤ ζ * 𝒜 (𝒜 x) := by
    have h_log_x_ge_3 : ∃ x₀ : ℝ, ∀ x ≥ x₀, 3 ≤ 𝒜 x := by
      exact ⟨ 𝒣 3, fun x hx => by rw [ 𝒯 ] <;> linarith [ 𝓇 3 ] ⟩;
    obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ℝ, ∀ x ≥ x₁, 1 ≤ 𝒜 (1 + 𝒜 x) := by
      exact 𝒵.mp ( 𝒨.comp ( tendsto_const_nhds.add_atTop ( 𝒨 ) ) |> ķ <| 1 )
    obtain ⟨x₂, hx₂⟩ : ∃ x₂ : ℝ, ∀ x ≥ x₂, C ≤ 𝒜 (1 + 𝒜 x) := by
      exact ⟨ 𝒣 ( 𝒣 C ), fun x hx => by rw [ 𝒯 ] <;> linarith [ 𝒷 C, 𝒷 ( 𝒣 C ), 𝓔 C, 𝓔 ( 𝒣 C ), 𝒰 ( by positivity ) hx ] ⟩
    obtain ⟨x₃, hx₃⟩ : ∃ x₃ : ℝ, ∀ x ≥ x₃, C * (𝒜 (𝒜 (1 + 𝒜 x)) - 𝒜 C + 1) ≤ ζ * 𝒜 (𝒜 x) := by
      have hLL : 𝒝 (fun x : ℝ => 𝒜 (𝒜 x)) 𝒞 𝒞 :=
        tendsto_loglog_aux
      have hg : 𝒝 (fun x => C * (𝒜 (𝒜 (1 + 𝒜 x)) - 𝒜 C + 1) / 𝒜 (𝒜 x)) 𝒞 (nhds 0) := by
        have h1 := loglog_ratio_tendsto.const_mul C
        have h2 : 𝒝 (fun x : ℝ => C * (𝒜 C - 1) / 𝒜 (𝒜 x)) 𝒞 (nhds 0) :=
          tendsto_const_nhds.div_atTop hLL
        have h3 := h1.sub h2
        simp only [mul_zero, sub_zero] at h3
        refine h3.congr' ?_
        filter_upwards [tendsto_loglog_aux |>.eventually_gt_atTop 0] with x hx
        field_simp [hx.ne']
        ring
      have := hg.eventually (gt_mem_nhds hζ)
      rw [𝒵] at this; rcases this with ⟨x₃, hx₃⟩
      exact ⟨max x₃ (𝒣 (𝒣 3)), fun x hx => by
        have hxpos : 𝒣 (𝒣 3) ≤ x := le_trans (le_max_right _ _) hx
        have hLLpos : 0 < 𝒜 (𝒜 x) := by
          have hx0 : (0:ℝ) < x := lt_of_lt_of_le (𝓇 _) hxpos
          have h1 : 𝒣 3 ≤ 𝒜 x := by
            rw [𝒯 hx0]; exact hxpos
          have h2 : (0:ℝ) < 𝒜 x := lt_of_lt_of_le (𝓇 3) h1
          have : (3:ℝ) ≤ 𝒜 (𝒜 x) := by
            rw [𝒯 h2]; exact h1
          linarith
        have := hx₃ x (le_trans (le_max_left _ _) hx)
        rw [div_lt_iff₀ hLLpos] at this; linarith⟩;
    use max (max h_log_x_ge_3.choose (max x₁ x₂)) x₃
    intro x hx
    simp [] at *;
    exact ⟨ h_log_x_ge_3.choose_spec x hx.1.1, hx₁ x hx.1.2.1, hx₂ x hx.1.2.2, hx₃ x hx.2 ⟩;
  obtain ⟨ x₀, hx₀ ⟩ := h_eventually; refine 𝒵.mpr ⟨ x₀, fun x hx t ht₁ ht₂ ↦ ?_ ⟩ ; specialize hx₀ x hx; simp_all +decide [ Sscale ] ;
  have h_mono : -t * 𝒜 (t / (𝒜 (1 + 𝒜 x) * 𝒠 (𝒜 x))) + t ≤ C * 𝒠 (𝒜 x) * (𝒜 (𝒜 (1 + 𝒜 x)) - 𝒜 C + 1) := by
    have := @neg_t_log_div_mono ( 𝒜 ( 1 + 𝒜 x ) * 𝒠 ( 𝒜 x ) ) ( C * 𝒠 ( 𝒜 x ) ) t ?_ ?_ ?_ <;> try nlinarith [ 𝒲 ( 𝒜 x ), 𝓖 ( show 0 ≤ 𝒜 x by linarith ) ];
    convert this using 1 <;> (try with_reducible_and_instances rfl) ; rw [ 𝓦 ( by nlinarith [ 𝒬.mpr ( show 0 < 𝒜 x by linarith ) ] ) ( by nlinarith [ 𝒬.mpr ( show 0 < 𝒜 x by linarith ) ] ) ] ; ring_nf;
    rw [ 𝓀 ( by linarith [ 𝒬.mpr ( show 0 < 𝒜 x by linarith ) ] ) ( by linarith [ 𝒬.mpr ( show 0 < 𝒜 x by linarith ) ] ), 𝓀 ( by linarith [ 𝒬.mpr ( show 0 < 𝒜 x by linarith ) ] ) ( by linarith [ 𝒬.mpr ( show 0 < 𝒜 x by linarith ) ] ) ] ; ring;
  rw [ 𝓦 ( by linarith ) ( by nlinarith [ 𝒲 ( 𝒜 x ), 𝓖 ( show 0 ≤ 𝒜 x by linarith ) ] ) ] at h_mono;
  rw [ 𝓦 ( by linarith ) ( by linarith ) ];
  rw [ 𝓀 ( by linarith ) ( by exact ne_of_gt ( 𝒬.mpr ( by linarith ) ) ), 𝓚 ( by linarith ) ] at h_mono ; ring_nf at * ; norm_num at *;
  rw [ mul_inv_cancel_right₀ ( ne_of_gt ( 𝒬.mpr ( by linarith ) ) ) ];
  nlinarith [ h_mono, mul_le_mul_of_nonneg_right hx₀.2.2.2 ( 𝒲 ( 𝒜 x ) ), 𝒲 ( 𝒜 x ) ]
theorem ordinary_rate (C ζ : ℝ) (hC : 0 < C) (hζ : 0 < ζ) :
    ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ, (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
      (((𝒥 1 ⌊x⌋₊).filter
          (fun n => (t : ℝ) ≤ (omegaCount n : ℝ))).card : ℝ)
        ≤ x * 𝒣 (-((t : ℝ) / 𝒠 (𝒜 x) / 2 - ζ) * Sscale x) := by
  have h_exp : ∀ᶠ x in 𝒞, 𝒜 (1 + 𝒜 x) / 𝒠 (𝒜 x) ≤ 2 * ζ := by
    have h_exp : 𝒝 (fun x : ℝ => 𝒜 (1 + 𝒜 x) / 𝒠 (𝒜 x)) 𝒞 (nhds 0) := by
      suffices h_log : 𝒝 (fun y : ℝ => 𝒜 (1 + y) / 𝒠 y) 𝒞 (nhds 0) by
        exact h_log.comp ( 𝒨 );
      have h_log_bound : ∀ y : ℝ, 1 ≤ y → 𝒜 (1 + y) ≤ 𝒜 y + 𝒜 2 := by
        exact fun y hy => by rw [ ← 𝓀 ( by positivity ) ( by positivity ) ] ; exact 𝒰 ( by positivity ) ( by linarith ) ;
      have h_log_sqrt : 𝒝 (fun y : ℝ => 𝒜 y / 𝒠 y) 𝒞 (nhds 0) := by
        suffices h_log_z : 𝒝 (fun z : ℝ => 2 * 𝒜 z / z) 𝒞 (nhds 0) by
          have := h_log_z.comp ( show 𝒝 ( fun y : ℝ => 𝒠 y ) 𝒞 ( 𝒞 ) by simpa only [ 𝓜 ] using tendsto_rpow_atTop ( by norm_num ) );
          refine this.congr' ( by filter_upwards [ 𝒡 0 ] with y hy using by rw [ 𝓅, 𝓚 hy.le ] ; ring );
        suffices h_log_w : 𝒝 (fun w : ℝ => -2 * w * 𝒜 w) (𝓥 (fun z => 1 / z) 𝒞) (nhds 0) by
          exact h_log_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := 𝒸.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
      refine' squeeze_zero_norm' _ _;
      use fun y => ( 𝒜 y + 𝒜 2 ) / 𝒠 y;
      · filter_upwards [ 𝓌 1 ] with y hy using by rw [ Č ( div_nonneg ( 𝒧 ( by linarith ) ) ( 𝒲 _ ) ) ] ; exact div_le_div_of_nonneg_right ( h_log_bound y hy ) ( 𝒲 _ ) ;
      · have h_add := h_log_sqrt.add ( ( tendsto_const_nhds ( x := 𝒜 2 ) ).div_atTop 𝖐 )
        simpa [ add_div ] using h_add
    exact h_exp.eventually ( ge_mem_nhds <| by positivity );
  filter_upwards [ h_exp, ordinary_rate_exp C ζ hC hζ, 𝓌 3 ] with x hx₁ hx₂ hx₃ t ht;
  by_cases h_case : (t : ℝ) ≤ 𝒜 (1 + 𝒜 x);
  · refine' le_trans _ ( le_mul_of_one_le_right ( by positivity ) ( Ĥ _ ) );
    · exact le_trans ( 𝓲.mpr <| 𝕟 _ _ ) <| by simpa using 𝓬 <| by positivity;
    · refine' mul_nonneg _ _;
      · rw [ div_le_iff₀ ] at hx₁ <;> nlinarith [ 𝒬.mpr ( 𝒤 ( by linarith : 1 < x ) ), 𝓖 ( 𝒧 ( by linarith : 1 ≤ x ) ), mul_div_cancel₀ ( t : ℝ ) ( ne_of_gt ( 𝒬.mpr ( 𝒤 ( by linarith : 1 < x ) ) ) ) ];
      · exact mul_nonneg ( 𝒲 _ ) ( 𝒧 ( show 1 ≤ 𝒜 x from by rw [ 𝒯 ( by positivity ) ] ; exact 𝓊.le.trans ( by norm_num; linarith ) ) );
  · refine' le_trans ( Erdos768.omega_tail x hx₃ t ( not_le.mp h_case ) ) _;
    exact mul_le_mul_of_nonneg_left ( 𝓎.mpr ( hx₂ t ( not_le.mp h_case ) ht ) ) ( by positivity )
noncomputable def NregT (x : ℝ) (t : ℕ) : ℕ :=
  ((𝒥 1 ⌊x⌋₊).filter
    (fun n => SylowDivisor n ∧ omegaCount n = t
      ∧ ¬ ((n : ℝ) ≤ x * 𝒣 (-4 * Sscale x))
      ∧ ¬ (𝒣 (4 * Sscale x) < (n : ℝ) / (rad n : ℝ)))).card
set_option maxHeartbeats 1600000 in
theorem comp_fiber (C δ η : ℝ) (_hC : 0 < C) (hδ : 0 < δ) (_hδC : δ ≤ C)
    (hη : 0 < η) (hη4 : η < 1 / 4) :
    ∃ Cfib : ℝ, 0 < Cfib ∧ ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      δ * 𝒠 (𝒜 x) ≤ (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
      (NregT x t : ℝ) ≤ 𝒣 (Cfib * ((𝒜 (t + 2)) ^ 2
            + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x))))
        * ∑ m ∈ (𝒥 1 ⌊x * 𝒣
              (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2)))⌋₊).filter
            (fun m => (t : ℝ) - Ht t ≤ (omegaCount m : ℝ)),
          (tauCount m : ℝ) ^ (Ht t) := by
  obtain ⟨Cfib, Q, hpos, hsq, hdvd, hom, hfiber, hprefix⟩ := canonical_compression_exists;
  obtain ⟨T, hT⟩ := hprefix η hη
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x ≥ X₀, 1 ≤ 𝒜 x ∧ δ * 𝒠 (𝒜 x) ≥ max (T : ℝ) 3 ∧ 8 * Sscale x ≤ η * 𝒜 x := by
    obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, ∀ x ≥ X₀, 8 * Sscale x ≤ η * 𝒜 x := by
      have h_log_log : 𝒝 (fun x : ℝ => 8 * 𝒠 (𝒜 x) * 𝒜 (𝒜 x) / 𝒜 x) 𝒞 (nhds 0) := by
        suffices h_log : 𝒝 (fun y : ℝ => 8 * 𝒠 y * 𝒜 y / y) 𝒞 (nhds 0) by
          exact h_log.comp ( 𝒨 );
        suffices h_z : 𝒝 (fun z : ℝ => 16 * 𝒜 z / z) 𝒞 (nhds 0) by
          have := h_z.comp ( show 𝒝 ( fun y : ℝ => 𝒠 y ) 𝒞 ( 𝒞 ) from 𝓆.mpr fun x => ⟨ x ^ 2, fun y hy => 𝓗 <| by nlinarith ⟩ );
          refine this.congr' ( by filter_upwards [ 𝒡 0 ] with y hy using by rw [ 𝓅, 𝓚 hy.le ] ; rw [ div_eq_div_iff ] <;> ring_nf <;> norm_num [ hy.le, hy.ne' ] );
        suffices h_w : 𝒝 (fun w : ℝ => -16 * w * 𝒜 w) (𝓥 (fun z => 1 / z) 𝒞) (nhds 0) by
          exact h_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := 𝒸.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 16 );
      have := h_log_log.eventually ( gt_mem_nhds <| show 0 < η by positivity );
      rw [ 𝒵 ] at this; rcases this with ⟨ X₀, hX₀ ⟩ ; exact ⟨ Max.max X₀ 3, fun x hx => by have := hX₀ x ( le_trans ( le_max_left _ _ ) hx ) ; rw [ div_lt_iff₀ ( 𝒤 <| by linarith [ le_max_right X₀ 3 ] ) ] at this; unfold Sscale; linarith ⟩ ;
    obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℝ, ∀ x ≥ X₁, 1 ≤ 𝒜 x ∧ δ * 𝒠 (𝒜 x) ≥ max (T : ℝ) 3 := by
      have h_log_growth : 𝒝 (fun x : ℝ => δ * 𝒠 (𝒜 x)) 𝒞 𝒞 := by
        exact 𝓁 hδ ( tendsto_sqrtlog_aux );
      exact 𝒵.mp ( h_log_growth.eventually_ge_atTop ( Max.max ( T : ℝ ) 3 ) ) |> fun ⟨ X₁, hX₁ ⟩ ↦ ⟨ Max.max X₁ ( 𝒣 1 ), fun x hx ↦ ⟨ by linarith [ 𝓔 1, 𝒰 ( by positivity ) ( show x ≥ 𝒣 1 by linarith [ le_max_right X₁ ( 𝒣 1 ) ] ) ], hX₁ x ( le_trans ( le_max_left X₁ ( 𝒣 1 ) ) hx ) ⟩ ⟩;
    exact ⟨ Max.max X₀ ( Max.max X₁ 3 ), by norm_num, fun x hx => ⟨ hX₁ x ( le_trans ( le_max_of_le_right ( le_max_left _ _ ) ) hx ) |>.1, hX₁ x ( le_trans ( le_max_of_le_right ( le_max_left _ _ ) ) hx ) |>.2, hX₀ x ( le_trans ( le_max_left _ _ ) hx ) ⟩ ⟩;
  refine' ⟨ Cfib, hpos, 𝒵.mpr ⟨ X₀, fun x hx t ht₁ ht₂ => _ ⟩ ⟩;
  have h_m_in_TSet : ∀ n ∈ 𝒳 (fun n => SylowDivisor n ∧ omegaCount n = t ∧ ¬((n : ℝ) ≤ x * 𝒣 (-4 * Sscale x)) ∧ ¬(𝒣 (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))) (𝒥 1 ⌊x⌋₊), (n / Q n : ℕ) ∈ 𝒳 (fun m => (t : ℝ) - Ht t ≤ omegaCount m) (𝒥 1 ⌊x * 𝒣 (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2)))⌋₊) := by
    intro n hn
    have h_log_rad : 𝒜 (rad n) ≥ (1 - η) * 𝒜 x := by
      have h_log_rad : 𝒜 (rad n) ≥ 𝒜 n - 𝒜 (n / rad n) := by
        rw [ 𝓦 ] <;> norm_num;
        · linarith [ 𝒭.mp ( 𝒢.mp hn |>.1 ) ];
        · exact 𝓠.mpr fun p hp => Ĩ.mpr <| 𝒱 <| 𝓃 hp;
      have h_log_n : 𝒜 n ≥ 𝒜 x - 4 * Sscale x := by
        have h_log_n : (n : ℝ) ≥ x * 𝒣 (-4 * Sscale x) := by
          grind;
        have := 𝒰 ( by exact mul_pos ( by linarith ) ( 𝓇 _ ) ) h_log_n; rw [ 𝓀 ( by linarith ) ( by positivity ), 𝓔 ] at this; linarith;
      have h_log_n_div_rad : 𝒜 (n / rad n) ≤ 4 * Sscale x := by
        simp +zetaDelta at *;
        exact 𝖔 ( div_pos ( 𝓉.mpr hn.1.1 ) ( 𝔙 fun p hp => 𝓉.mpr ( 𝓃 hp ) ) ) |>.2 hn.2.2.2.2;
      linarith [ hX₀.2 x hx ]
    have h_log_Q : 𝒜 (Q n) ≥ ((1 - η) ^ 2 * 𝒜 x * 𝒜 t) / (2 * t * 𝒜 2) := by
      have h_log_Q : 𝒜 (Q n) ≥ (1 - η) / (2 * 𝒜 2) * 𝒜 (rad n) * 𝒜 t / t := by
        simp +zetaDelta at *;
        convert hT n hn.2.1 _ using 1 <;> (try with_reducible_and_instances rfl);
        · rw [ hn.2.2.1 ];
        · exact hn.2.2.1.symm ▸ 𝓲.mp ( le_trans ( hX₀.2 x hx |>.2.1.1 ) ht₁ );
      refine le_trans ?_ h_log_Q;
      convert mul_le_mul_of_nonneg_right h_log_rad ( show 0 ≤ ( 1 - η ) * 𝒜 t / ( 2 * t * 𝒜 2 ) by exact div_nonneg ( mul_nonneg ( sub_nonneg.mpr <| by linarith ) <| 𝕙 _ ) <| by exact mul_nonneg ( mul_nonneg zero_le_two <| 𝒻 _ ) <| 𝒧 <| by norm_num ) using 1 <;> (try with_reducible_and_instances rfl) ; ring;
      ring
    have h_m_le : (n / Q n : ℕ) ≤ ⌊x * 𝒣 (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2)))⌋₊ := by
      have h_m_le : (n : ℝ) / (Q n : ℝ) ≤ x * 𝒣 (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2))) := by
        have h_m_le : (n : ℝ) / (Q n : ℝ) ≤ x / 𝒣 ((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2)) := by
          gcongr;
          · linarith;
          · exact le_trans ( 𝓲.mpr <| 𝒭.mp ( 𝒢.mp hn |>.1 ) |>.2 ) <| 𝓬 <| by linarith;
          · rw [ ← 𝔅 ( by positivity ) ( 𝓉.mpr <| 𝒦 <| by
              exact 𝒱 ( 𝒦 fun h => by simpa [ h ] using hsq n ) ), 𝓔 ] ; aesop;
        simpa [ 𝓿 , 𝓱, Pi.neg_def, div_eq_mul_inv] using h_m_le;
      exact 𝕶 <| 𝖃 .. |> le_trans <| h_m_le
    have h_m_ge : (t : ℝ) - Ht t ≤ omegaCount (n / Q n) := by
      have h_m_ge : omegaCount n ≤ omegaCount (Q n) + omegaCount (n / Q n) := by
        have h_m_ge : n.primeFactors ⊆ (Q n).primeFactors ∪ (n / Q n).primeFactors := by
          intro p hp; by_cases h : p ∣ Q n <;> simp_all +decide ;
          · exact Or.inl <| 𝒱 <| 𝒦 <| by specialize hsq n; aesop;
          · refine' ⟨ 𝕠 _, _, _ ⟩;
            · exact 𝕦 ( 𝔣 <| hp.1.coprime_iff_not_dvd.mpr h ) ( hdvd n hn.2.1 <| by
                linarith [ show t ≥ 3 by exact_mod_cast ( by nlinarith [ hX₀.2 x hx ] : ( 3 : ℝ ) ≤ t ) ] ) hp.2.1;
            · exact 𝒱 ( 𝒦 ( by specialize hsq n; aesop ) );
            · exact 𝒹 hn.1.1 ( hdvd n hn.2.1 ( by linarith [ show 2 ≤ omegaCount n from by
                                                                          linarith [ show t ≥ 3 by exact_mod_cast ( by nlinarith [ hX₀.2 x hx ] : ( 3 : ℝ ) ≤ t ) ] ] ) );
        exact le_trans ( 𝔔 h_m_ge ) ( 𝕥 _ _ );
      simp +zetaDelta at *;
      norm_cast at *;
      linarith [ hom n hn.2.1 ( by linarith [ show 2 ≤ omegaCount n from by linarith [ show 3 ≤ omegaCount n from by linarith [ show 3 ≤ t from by exact_mod_cast ( by nlinarith [ hX₀.2 x hx ] : ( 3 : ℝ ) ≤ t ) ] ] ] ) |> le_trans <| show Ht ( omegaCount n ) ≤ Ht t from by aesop ]
    exact (by
    simp +zetaDelta at *;
    exact ⟨ ⟨ 𝔉 ( 𝒹 hn.1.1 ( hdvd n hn.2.1 ( by linarith [ show 2 ≤ omegaCount n from by linarith [ show 2 ≤ t from by exact_mod_cast ( by nlinarith [ hX₀.2 x hx ] : ( 2 :ℝ ) ≤ t ) ] ] ) ) ) ( 𝒦 ( by specialize hsq n; aesop ) ), h_m_le ⟩, h_m_ge ⟩);
  have h_card_F : (𝒳 (fun n => SylowDivisor n ∧ omegaCount n = t ∧ ¬((n : ℝ) ≤ x * 𝒣 (-4 * Sscale x)) ∧ ¬(𝒣 (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))) (𝒥 1 ⌊x⌋₊)).card ≤ ∑ m ∈ 𝒳 (fun m => (t : ℝ) - Ht t ≤ omegaCount m) (𝒥 1 ⌊x * 𝒣 (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2)))⌋₊), (𝒳 (fun n => n ∈ Acal ∧ omegaCount n = t ∧ n / Q n = m) (𝒥 1 ⌊x⌋₊)).card := by
    rw [ ← 𝕪 ];
    · refine 𝔔 ?_;
      intro n hn; specialize h_m_in_TSet n hn; aesop;
    · exact fun a ha b hb hab => 𝔴.mpr fun n hn₁ hn₂ => hab <| by aesop;
  refine' le_trans ( 𝓲.mpr h_card_F ) _;
  push_cast [ 𝓣 _ _ _ ];
  exact 𝓂 fun i hi => by rw [ mul_comm ] ; exact hfiber x ( by linarith ) t ( by exact_mod_cast ( by nlinarith [ hX₀.2 x hx, 𝒲 ( 𝒜 x ), le_max_right ( T : ℝ ) 3 ] : ( 2 : ℝ ) ≤ t ) ) i;
theorem Ht_le_real (t : ℕ) : (Ht t : ℝ) ≤ 𝒜 (t + 2) / (2 * 𝒜 2) + 4 := by
  norm_num [ Ht ];
  linarith [ 𝕁 ( show 0 ≤ 𝒜 ( t + 2 ) / ( 2 * 𝒜 2 ) by exact div_nonneg ( 𝒧 ( by linarith ) ) ( by positivity ) ) ]
theorem pow_Ht_le (t : ℕ) : (2 : ℝ) ^ (Ht t) ≤ 16 * 𝒠 (t + 2) := by
  convert 𝔫 one_le_two ( Ht_le_real t ) using 1 <;> (try with_reducible_and_instances rfl);
  · norm_cast;
  · rw [ 𝓜, 𝕒, 𝓩 ] <;> norm_num;
    · rw [ 𝓩 ( by positivity ) ] ; ring_nf;
      norm_num;
    · positivity
theorem Ht_div_tendsto : 𝒝 (fun t : ℕ => (Ht t : ℝ) / t) 𝒞 (nhds 0) := by
  have h_squeeze : 𝒝 (fun t : ℕ => (𝒜 (t + 2) / (2 * 𝒜 2) + 4) / (t : ℝ)) 𝒞 (nhds 0) := by
    have h_log : 𝒝 (fun t : ℕ => 𝒜 (t + 2) / (t : ℝ)) 𝒞 (nhds 0) := by
      suffices h_log : 𝒝 (fun t : ℕ => (𝒜 t : ℝ) / t + (𝒜 (1 + 2 / (t : ℝ)) : ℝ) / t) 𝒞 (nhds 0) by
        refine h_log.congr' ( by filter_upwards [ 𝒡 0 ] with t ht using by rw [ show ( t : ℝ ) + 2 = t * ( 1 + 2 / t ) by rw [ mul_add, mul_div_cancel₀ _ ( by positivity ) ] ; ring ] ; rw [ 𝓀 ( by positivity ) ( by positivity ) ] ; ring );
      have h_log_t : 𝒝 (fun t : ℕ => (𝒜 t : ℝ) / t) 𝒞 (nhds 0) := by
        suffices h_log_recip : 𝒝 (fun y : ℝ => y * 𝒜 (1 / y)) (𝓥 (fun t => 1 / (t : ℝ)) 𝒞) (nhds 0) by
          exact h_log_recip.comp ( ę tendsto_natCast_atTop_atTop ) |> fun h => h.congr ( by intros; simp +decide ; ring );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [𝓱, Pi.neg_def, div_eq_mul_inv] using 𝒸.neg.tendsto 0 );
      simpa [𝓱, Pi.neg_def, div_eq_mul_inv] using h_log_t.add ( 𝓛 ( 𝓢 ( tendsto_const_nhds.add ( tendsto_const_nhds.mul tendsto_inv_atTop_nhds_zero_nat ) ) ( by norm_num ) ) tendsto_inv_atTop_nhds_zero_nat );
    ring_nf at h_log ⊢;
    simpa [ mul_assoc, mul_comm, mul_left_comm ] using 𝒿 ( h_log.const_mul ( 𝒜 2 ) ⁻¹ |> Ķ ( 1 / 2 : ℝ ) ) ( tendsto_inv_atTop_nhds_zero_nat.mul_const 4 );
  refine' squeeze_zero_norm' _ h_squeeze;
  filter_upwards [ 𝒡 0 ] with t ht using by rw [ Č ( by positivity ) ] ; exact div_le_div_of_nonneg_right ( Ht_le_real t ) ( 𝒻 _ ) ;
theorem crit_hyp_X (η δ C : ℝ) (hδ : 0 < δ) (hδC : δ ≤ C) :
    ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      δ * 𝒠 (𝒜 x) ≤ (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
      (3 : ℝ) ≤ x * 𝒣 (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2))) := by
  have h_bound : ∀ᶠ x in atTop, ∀ t : ℕ, δ * 𝒠 (𝒜 x) ≤ t → t ≤ C * 𝒠 (𝒜 x) → (1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2) ≤ 𝒜 x / 2 := by
    have h_bound : ∀ᶠ x in 𝒞, ∀ t : ℕ, δ * 𝒠 (𝒜 x) ≤ t → t ≤ C * 𝒠 (𝒜 x) → 𝒜 t / t ≤ 𝒜 (C * 𝒠 (𝒜 x)) / (δ * 𝒠 (𝒜 x)) := by
      refine' 𝒵.mpr ⟨ 2, fun x hx t ht₁ ht₂ => _ ⟩;
      gcongr;
      · refine' 𝒧 _;
        by_cases ht : t = 0;
        · exact absurd ht₁ ( by norm_num [ ht ] ; exact mul_pos hδ ( 𝒬.mpr ( 𝒤 ( by linarith ) ) ) );
        · exact le_trans ( mod_cast 𝓭.mpr ht ) ht₂;
      · exact mul_pos hδ ( 𝒬.mpr ( 𝒤 ( by linarith ) ) );
      · exact lt_of_lt_of_le ( mul_pos hδ ( 𝒬.mpr ( 𝒤 ( by linarith ) ) ) ) ht₁;
    have h_lim : 𝒝 (fun x => 𝒜 (C * 𝒠 (𝒜 x)) / (δ * 𝒠 (𝒜 x)) * (1 - η) ^ 2 / (2 * 𝒜 2)) 𝒞 (nhds 0) := by
      have h_lim : 𝒝 (fun x => 𝒜 (C * 𝒠 (𝒜 x)) / 𝒠 (𝒜 x)) 𝒞 (nhds 0) := by
        have h_log_div_y : 𝒝 (fun y : ℝ => 𝒜 y / y) 𝒞 (nhds 0) := by
          suffices h_log_recip : 𝒝 (fun z : ℝ => z * 𝒜 (1 / z)) (𝓥 (fun y => 1 / y) 𝒞) (nhds 0) by
            exact h_log_recip.congr ( by simp +contextual [ div_eq_inv_mul ] );
          norm_num;
          exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [𝓱, Pi.neg_def, div_eq_mul_inv] using 𝒸.neg.tendsto 0 );
        have h_log_div_y : 𝒝 (fun x : ℝ => 𝒜 (C * 𝒠 (𝒜 x)) / (C * 𝒠 (𝒜 x))) 𝒞 (nhds 0) := by
          exact h_log_div_y.comp <| 𝓁 ( by linarith ) <| 𝓆.mpr fun x => ⟨ 𝒣 ( x ^ 2 ), fun y hy => 𝓗 <| by simpa using 𝒰 ( by positivity ) hy ⟩;
        convert h_log_div_y.const_mul C using 2 <;> (try with_reducible_and_instances rfl) <;> ring_nf;
        norm_num [ mul_assoc, mul_comm C, show C ≠ 0 by linarith ];
      convert h_lim.const_mul ( ( 1 - η ) ^ 2 / ( δ * ( 2 * 𝒜 2 ) ) ) using 2 <;> (try with_reducible_and_instances rfl) <;> ring;
    filter_upwards [ h_bound, h_lim.eventually ( gt_mem_nhds <| show 0 < 1 / 2 by norm_num ), 𝒡 1 ] with x hx₁ hx₂ hx₃;
    intro t ht₁ ht₂; have := hx₁ t ht₁ ht₂; rw [ div_le_iff₀ ] at * <;> norm_num at *;
    · rw [ div_lt_iff₀ ( by positivity ) ] at hx₂;
      nlinarith [ show 0 ≤ 𝒜 x * t by exact mul_nonneg ( 𝒧 hx₃.le ) ( 𝒻 _ ), show 0 ≤ 𝒜 x * ( 1 - η ) ^ 2 by exact mul_nonneg ( 𝒧 hx₃.le ) ( sq_nonneg _ ) ];
    · exact 𝓉.mp ( lt_of_lt_of_le ( mul_pos hδ ( 𝒬.mpr ( 𝒤 hx₃ ) ) ) ht₁ );
    · exact mul_pos ( mul_pos two_pos ( 𝓉.mpr ( 𝒦 ( by rintro rfl; norm_num at ht₁; nlinarith [ 𝒬.mpr ( 𝒤 hx₃ ) ] ) ) ) ) ( 𝒤 one_lt_two );
  filter_upwards [ h_bound, 𝒡 9 ] with x hx₁ hx₂ t ht₁ ht₂ ; refine' le_trans _ ( mul_le_mul_of_nonneg_left ( 𝓎.mpr <| neg_le_neg <| hx₁ t ht₁ ht₂ ) <| by positivity ) ; ring_nf ;
  rw [ show 𝒜 x * ( -1 / 2 ) = - ( 𝒜 x / 2 ) by ring, 𝓿, Real.exp_half, 𝔪 ( by positivity ) ] ; ring_nf;
  rw [ ← div_eq_mul_inv, le_div_iff₀ ] <;> nlinarith [ 𝒲 x, 𝕴 ( show 0 ≤ x by linarith ) ]
theorem crit_hyp_u (δ C : ℝ) (hδ : 0 < δ) (_hδC : δ ≤ C) :
    ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      δ * 𝒠 (𝒜 x) ≤ (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
      0 < (t : ℝ) - Ht t := by
  have Ht_lt_t : ∀ᶠ t : ℕ in 𝒞, (Ht t : ℝ) < t := by
    have h_fiber : ∀ᶠ t : ℕ in 𝒞, (Ht t : ℝ) / t < 1 := by
      exact Ht_div_tendsto.eventually ( gt_mem_nhds zero_lt_one );
    filter_upwards [ h_fiber, 𝒡 0 ] with t ht ht' using by rwa [ div_lt_one ( 𝓉.mpr ht' ) ] at ht;
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, ∀ x ≥ x₀, δ * 𝒠 (𝒜 x) ≥ ć (𝒵.mp Ht_lt_t) := by
    have h_sqrt_log_inf : 𝒝 (fun x : ℝ => 𝒠 (𝒜 x)) 𝒞 𝒞 := by
      exact 𝓆.mpr fun x => ⟨ 𝒣 ( x ^ 2 ), fun y hy => 𝓗 <| by simpa using 𝒰 ( by positivity ) hy ⟩;
    exact 𝒵.mp ( h_sqrt_log_inf.eventually_ge_atTop ( ć ( 𝒵.mp Ht_lt_t ) / δ ) ) |> fun ⟨ x₀, hx₀ ⟩ ↦ ⟨ x₀, fun x hx ↦ by nlinarith [ hx₀ x hx, mul_div_cancel₀ ( ć ( 𝒵.mp Ht_lt_t ) : ℝ ) hδ.ne' ] ⟩;
  filter_upwards [ 𝓌 x₀ ] with x hx t ht₁ ht₂;
  exact sub_pos_of_lt ( 𝖏 ( 𝒵.mp Ht_lt_t ) t ( by exact_mod_cast ht₁.trans' ( hx₀ x hx ) ) )
theorem crit_hyp_uB (η δ C : ℝ) (hδ : 0 < δ) (hδC : δ ≤ C) :
    ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      δ * 𝒠 (𝒜 x) ≤ (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
      (2 : ℝ) ^ (Ht t) * 𝒜 (1 + 𝒜 (x * 𝒣
          (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2)))))
        < (t : ℝ) - Ht t := by
  suffices h_suff : ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
    δ * 𝒠 (𝒜 x) ≤ t →
    t ≤ C * 𝒠 (𝒜 x) →
    16 * 𝒠 (C * 𝒠 (𝒜 x) + 2) * 𝒜 (1 + 𝒜 x) +
    (𝒜 (C * 𝒠 (𝒜 x) + 2)) / (2 * 𝒜 2) + 4 <
    (δ * 𝒠 (𝒜 x)) by
      filter_upwards [ h_suff, 𝒡 1, crit_hyp_X η δ C hδ hδC, crit_hyp_u δ C hδ hδC ] with x hx₁ hx₂ hx₃ hx₄;
      intro t ht₁ ht₂
      have h_lhs : (2 : ℝ) ^ (Ht t) * 𝒜 (1 + 𝒜 (x * 𝒣 (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2)))) ) ≤ 16 * 𝒠 (t + 2) * 𝒜 (1 + 𝒜 x) := by
        gcongr;
        · exact 𝒧 ( by linarith [ 𝒧 ( show 1 ≤ x * 𝒣 ( - ( ( 1 - η ) ^ 2 * 𝒜 x * 𝒜 t / ( 2 * t * 𝒜 2 ) ) ) by linarith [ hx₃ t ht₁ ht₂ ] ) ] );
        · exact_mod_cast pow_Ht_le t;
        · exact add_pos_of_pos_of_nonneg zero_lt_one ( 𝒧 ( by linarith [ hx₃ t ht₁ ht₂ ] ) );
        · exact mul_le_of_le_one_right ( by positivity ) ( 𝔾.mpr <| neg_nonpos.mpr <| div_nonneg ( mul_nonneg ( mul_nonneg ( sq_nonneg _ ) <| 𝒧 <| by linarith ) <| 𝕙 _ ) <| mul_nonneg ( mul_nonneg zero_le_two <| 𝒻 _ ) <| 𝒧 <| by norm_num );
      have h_rhs : (t : ℝ) - Ht t ≥ δ * 𝒠 (𝒜 x) - (𝒜 (C * 𝒠 (𝒜 x) + 2)) / (2 * 𝒜 2) - 4 := by
        have h_rhs : (Ht t : ℝ) ≤ 𝒜 (t + 2) / (2 * 𝒜 2) + 4 := by
          convert Ht_le_real t using 1 <;> (try with_reducible_and_instances rfl);
        linarith [ show 𝒜 ( t + 2 ) / ( 2 * 𝒜 2 ) ≤ 𝒜 ( C * 𝒠 ( 𝒜 x ) + 2 ) / ( 2 * 𝒜 2 ) by exact div_le_div_of_nonneg_right ( 𝒰 ( by positivity ) ( by linarith ) ) ( by positivity ) ];
      linarith [ hx₁ t ht₁ ht₂, show 16 * 𝒠 ( t + 2 ) * 𝒜 ( 1 + 𝒜 x ) ≤ 16 * 𝒠 ( C * 𝒠 ( 𝒜 x ) + 2 ) * 𝒜 ( 1 + 𝒜 x ) by exact mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_left ( 𝕏 <| by linarith ) <| by positivity ) <| 𝒧 <| by linarith [ 𝒧 hx₂.le ] ];
  have h_log_sqrt : 𝒝 (fun x : ℝ => (𝒜 (C * 𝒠 (𝒜 x) + 2)) / (2 * 𝒜 2) / 𝒠 (𝒜 x)) 𝒞 (nhds 0) := by
    have h_log_sqrt : 𝒝 (fun x : ℝ => 𝒜 (C * 𝒠 (𝒜 x) + 2) / 𝒠 (𝒜 x)) 𝒞 (nhds 0) := by
      suffices h_log_y : 𝒝 (fun y : ℝ => 𝒜 (C * y + 2) / y) 𝒞 (nhds 0) by
        exact h_log_y.comp ( tendsto_sqrtlog_aux );
      suffices h_log : 𝒝 (fun y : ℝ => (𝒜 y + 𝒜 (C + 2 / y)) / y) 𝒞 (nhds 0) by
        refine h_log.congr' ( by filter_upwards [ 𝒡 0 ] with y hy using by rw [ show C * y + 2 = y * ( C + 2 / y ) by rw [ mul_add, mul_div_cancel₀ _ hy.ne' ] ; ring ] ; rw [ 𝓀 hy.ne' ( by nlinarith [ div_mul_cancel₀ 2 hy.ne' ] ) ] );
      have h_log_y : 𝒝 (fun y : ℝ => 𝒜 y / y) 𝒞 (nhds 0) := by
        suffices h_log_recip : 𝒝 (fun z : ℝ => z * 𝒜 (1 / z)) (𝓥 (fun y => 1 / y) 𝒞) (nhds 0) by
          exact h_log_recip.congr ( by simp +contextual [ div_eq_inv_mul ] );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [𝓱, Pi.neg_def, div_eq_mul_inv] using 𝒸.neg.tendsto 0 );
      simpa [ add_div ] using h_log_y.add ( 𝓹 ( 𝓢 ( tendsto_const_nhds.add ( tendsto_const_nhds.div_atTop 𝕉 ) ) ( by linarith ) ) 𝕉 );
    convert h_log_sqrt.div_const ( 2 * 𝒜 2 ) using 2 <;> (try with_reducible_and_instances rfl) <;> ring;
  have h_sqrt_log : 𝒝 (fun x : ℝ => 𝒠 (C * 𝒠 (𝒜 x) + 2) * 𝒜 (1 + 𝒜 x) / 𝒠 (𝒜 x)) 𝒞 (nhds 0) := by
    suffices h_factor : 𝒝 (fun x : ℝ => 𝒠 (C + 2 / 𝒠 (𝒜 x)) * 𝒜 (1 + 𝒜 x) / (𝒜 x) ^ (1 / 4 : ℝ)) 𝒞 (nhds 0) by
      refine h_factor.congr' ?_;
      filter_upwards [ 𝒡 1 ] with x hx;
      rw [ show C * 𝒠 ( 𝒜 x ) + 2 = ( C + 2 / 𝒠 ( 𝒜 x ) ) * 𝒠 ( 𝒜 x ) by rw [ add_mul, div_mul_cancel₀ _ <| ne_of_gt <| 𝒬.mpr <| 𝒤 hx ] ] ; rw [ 𝕭 <| by exact add_nonneg ( by linarith ) <| div_nonneg zero_le_two <| 𝒲 _ ] ; ring_nf;
      norm_num [ 𝓜, ← 𝔛 ( 𝒧 hx.le ), ← 𝕑 ( 𝒧 hx.le ) ] ; ring_nf;
      rw [ show ( -1 / 4 : ℝ ) = -1 / 2 + 1 / 4 by norm_num, 𝕒 ( 𝒤 hx ) ] ; ring;
    have h_log : 𝒝 (fun x : ℝ => 𝒜 (1 + 𝒜 x) / (𝒜 x) ^ (1 / 4 : ℝ)) 𝒞 (nhds 0) := by
      suffices h_log_y : 𝒝 (fun y : ℝ => 𝒜 (1 + y) / y ^ (1 / 4 : ℝ)) 𝒞 (nhds 0) by
        exact h_log_y.comp ( 𝒨 );
      have h_log_y : 𝒝 (fun y : ℝ => 𝒜 y / y ^ (1 / 4 : ℝ)) 𝒞 (nhds 0) := by
        suffices h_log_z : 𝒝 (fun z : ℝ => -4 * z * 𝒜 z) (𝓥 (fun y => 1 / y ^ (1 / 4 : ℝ)) 𝒞) (nhds 0) by
          refine h_log_z.congr' ( by filter_upwards [ 𝒡 0 ] with y hy using by simpa [ 𝔵 hy, 𝕑 hy.le ] using by ring );
        norm_num;
        exact Ĺ ( by simpa [ mul_assoc ] using ĵ ( tendsto_const_nhds.mul ( 𝒸.tendsto 0 ) ) ) ( tendsto_inv_atTop_zero.comp ( tendsto_rpow_atTop ( by norm_num ) ) );
      have h_log_split : 𝒝 (fun y : ℝ => (𝒜 y + 𝒜 (1 + 1 / y)) / y ^ (1 / 4 : ℝ)) 𝒞 (nhds 0) := by
        simpa [ add_div ] using h_log_y.add ( 𝓹 ( 𝓢 ( tendsto_const_nhds.add ( tendsto_inv_atTop_zero ) ) ( by norm_num ) ) ( tendsto_rpow_atTop ( by norm_num ) ) );
      refine h_log_split.congr' ( by filter_upwards [ 𝒡 0 ] with y hy using by rw [ one_add_div hy.ne', 𝓦 ( by positivity ) ( by positivity ) ] ; ring_nf );
    have hsq : 𝒝 (fun x : ℝ => 𝒠 (𝒜 x)) 𝒞 𝒞 := tendsto_sqrtlog_aux
    have h1 : 𝒝 (fun x : ℝ => 𝒠 (C + 2 / 𝒠 (𝒜 x))) 𝒞 (nhds (𝒠 (C + 0))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsq)).sqrt
    have h2 := h1.mul h_log
    rw [ mul_zero ] at h2
    exact 𝕍 (fun x => by ring) h2
  have h_combined : 𝒝 (fun x : ℝ => (16 * 𝒠 (C * 𝒠 (𝒜 x) + 2) * 𝒜 (1 + 𝒜 x) + (𝒜 (C * 𝒠 (𝒜 x) + 2)) / (2 * 𝒜 2) + 4) / 𝒠 (𝒜 x)) 𝒞 (nhds 0) := by
    have hsq : 𝒝 (fun x : ℝ => 𝒠 (𝒜 x)) 𝒞 𝒞 := tendsto_sqrtlog_aux
    have h4 : 𝒝 (fun x : ℝ => (4 : ℝ) / 𝒠 (𝒜 x)) 𝒞 (nhds 0) := tendsto_const_nhds.div_atTop hsq
    have hsum := ((h_sqrt_log.const_mul 16).add h_log_sqrt).add h4
    rw [ show (16 : ℝ) * 0 + 0 + 0 = 0 by norm_num ] at hsum
    exact 𝕍 (fun x => by ring) hsum
  filter_upwards [ h_combined.eventually ( gt_mem_nhds <| show 0 < δ by positivity ), 𝒡 1 ] with x hx₁ hx₂;
  exact fun t ht₁ ht₂ => by rwa [ div_lt_iff₀ ( 𝒬.mpr ( 𝒤 hx₂ ) ) ] at hx₁;
noncomputable def compExp (η : ℝ) (x : ℝ) (t : ℕ) (Cfib : ℝ) : ℝ :=
  Cfib * ((𝒜 (t + 2)) ^ 2 + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x)))
    - ((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2))
    - ((t : ℝ) - Ht t) * 𝒜 (((t : ℝ) - Ht t) /
        ((2 : ℝ) ^ (Ht t) * 𝒜 (1 + 𝒜 (x * 𝒣
          (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2)))))))
    + ((t : ℝ) - Ht t)
theorem compression_raw (η δ C : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) :
    ∃ Cfib : ℝ, 0 < Cfib ∧ ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      δ * 𝒠 (𝒜 x) ≤ (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
      (NregT x t : ℝ) ≤ x * 𝒣 (compExp η x t Cfib) := by
  obtain ⟨Cfib, hCfib, hcf⟩ := comp_fiber C δ η (lt_of_lt_of_le hδ hδC) hδ hδC hη hη4;
  refine' ⟨ Cfib, hCfib, _ ⟩;
  filter_upwards [ hcf, crit_hyp_X η δ C hδ hδC, crit_hyp_u δ C hδ hδC, crit_hyp_uB η δ C hδ hδC, 𝒡 0 ] with x hx₁ hx₂ hx₃ hx₄ hx₅;
  intro t ht₁ ht₂; specialize hx₁ t ht₁ ht₂; specialize hx₂ t ht₁ ht₂; specialize hx₃ t ht₁ ht₂; specialize hx₄ t ht₁ ht₂;
  convert hx₁.trans ( mul_le_mul_of_nonneg_left ( restricted_moment _ hx₂ _ _ hx₃ hx₄ ) ( 𝔜 _ ) ) using 1 <;> (try with_reducible_and_instances rfl);
  unfold compExp; ring_nf;
  norm_num [ mul_assoc, ← 𝔀 ] ; ring_nf;
  norm_num
noncomputable def compExpLo (η : ℝ) (x : ℝ) (t : ℕ) (Cfib : ℝ) : ℝ :=
  Cfib * ((𝒜 (t + 2)) ^ 2 + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x)))
    - ((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2))
    - ((t : ℝ) - Ht t) * 𝒜 (((t : ℝ) - Ht t) /
        (16 * 𝒠 (t + 2) * 𝒜 (1 + 𝒜 x)))
    + ((t : ℝ) - Ht t)
theorem compExp_le_lo (η δ C Cfib : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) :
    ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      δ * 𝒠 (𝒜 x) ≤ (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
      compExp η x t Cfib ≤ compExpLo η x t Cfib := by
  filter_upwards [ crit_hyp_u δ C hδ hδC, crit_hyp_X η δ C hδ hδC, 𝒡 1 ] with x hx₁ hx₂ hx₃ t ht₁ ht₂;
  unfold compExp compExpLo;
  gcongr;
  any_goals linarith [ hx₁ t ht₁ ht₂ ];
  any_goals exact pow_Ht_le t;
  · exact div_pos ( hx₁ t ht₁ ht₂ ) ( mul_pos ( mul_pos ( by norm_num ) ( 𝒬.mpr ( by positivity ) ) ) ( 𝒤 ( by linarith [ 𝒤 hx₃ ] ) ) );
  · exact mul_pos ( pow_pos ( by norm_num ) _ ) ( 𝒤 ( by linarith [ 𝒤 ( show 1 < x * 𝒣 ( - ( ( 1 - η ) ^ 2 * 𝒜 x * 𝒜 t / ( 2 * t * 𝒜 2 ) ) ) by linarith [ hx₂ t ht₁ ht₂ ] ) ] ) );
  · exact 𝒧 ( by linarith [ 𝒧 ( show 1 ≤ x * 𝒣 ( - ( ( 1 - η ) ^ 2 * 𝒜 x * 𝒜 t / ( 2 * t * 𝒜 2 ) ) ) by linarith [ hx₂ t ht₁ ht₂ ] ) ] );
  · exact add_pos_of_pos_of_nonneg zero_lt_one ( 𝒧 ( by linarith [ hx₂ t ht₁ ht₂ ] ) );
  · exact mul_le_of_le_one_right ( by positivity ) ( 𝔾.mpr <| neg_nonpos.mpr <| div_nonneg ( mul_nonneg ( mul_nonneg ( sq_nonneg _ ) <| 𝒧 <| by linarith ) <| 𝕙 _ ) <| mul_nonneg ( mul_nonneg zero_le_two <| 𝒻 _ ) <| 𝒧 <| by norm_num )
theorem WlogW_upper (t : ℕ) (ht : (Ht t : ℝ) < t) (ht1 : 1 ≤ t) :
    (t : ℝ) * 𝒜 t - ((t : ℝ) - Ht t) * 𝒜 ((t : ℝ) - Ht t)
      ≤ (Ht t : ℝ) * (𝒜 t + 1) := by
  have h_log_div : 𝒜 ((t : ℝ) / ((t : ℝ) - (Ht t : ℝ))) ≤ (t : ℝ) / ((t : ℝ) - (Ht t : ℝ)) - 1 := by
    exact 𝓫 ( div_pos ( by positivity ) ( sub_pos.mpr ht ) );
  rw [ 𝓦 ] at h_log_div <;> try linarith;
  rw [ div_sub_one, le_div_iff₀ ] at h_log_div <;> nlinarith
noncomputable def critBracket (η x : ℝ) (t : ℕ) (Cfib : ℝ) : ℝ :=
  Cfib * ((𝒜 (t + 2)) ^ 2 + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x)))
    + ((t : ℝ) - Ht t)
    + (Ht t : ℝ) * (𝒜 t + 1)
    + (t : ℝ) * (𝒜 16 + (1 / 2) * 𝒜 2)
    + (t : ℝ) * 𝒜 (𝒜 (1 + 𝒜 x))
    - (1 / 2) * (t : ℝ) * 𝒜 ((t : ℝ) / 𝒠 (𝒜 x))
    - (1 - η) ^ 2 * 𝒜 x * 𝒜 ((t : ℝ) / 𝒠 (𝒜 x))
        / (2 * (t : ℝ) * 𝒜 2)
theorem compExpLo_le_bracket (η δ C Cfib : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) :
    ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      δ * 𝒠 (𝒜 x) ≤ (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
      compExpLo η x t Cfib ≤
        (-(t : ℝ) * 𝒜 (𝒜 x) / 4
          - (1 - η) ^ 2 * 𝒜 x * 𝒜 (𝒜 x) / (4 * (t : ℝ) * 𝒜 2))
        + critBracket η x t Cfib := by
  have h_eventually : ∀ᶠ x in 𝒞, 𝒜 x > 0 ∧ 𝒜 (1 + 𝒜 x) > 1 := by
    filter_upwards [ 𝒡 ( 𝒣 1 ), 𝒡 ( 𝒣 ( 𝒣 1 ) ) ] with x hx₁ hx₂ using ⟨ 𝒤 <| by linarith [ 𝒷 1 ], by rw [ gt_iff_lt ] ; rw [ 𝓈 ] <;> linarith [ 𝒷 1, 𝒷 ( 𝒣 1 ), 𝓔 1, 𝓔 ( 𝒣 1 ), 𝔍 ( by positivity ) hx₁, 𝔍 ( by positivity ) hx₂ ] ⟩;
  have h_eventually : ∀ᶠ x in 𝒞, ∀ t : ℕ, δ * 𝒠 (𝒜 x) ≤ t → t ≤ C * 𝒠 (𝒜 x) → 2 ≤ t := by
    have h_eventually : ∀ᶠ x in 𝒞, δ * 𝒠 (𝒜 x) ≥ 2 := by
      have h_eventually : 𝒝 (fun x : ℝ => δ * 𝒠 (𝒜 x)) 𝒞 𝒞 := by
        exact 𝓁 hδ ( tendsto_sqrtlog_aux );
      exact h_eventually.eventually_ge_atTop 2;
    filter_upwards [ h_eventually ] with x hx using fun t ht₁ ht₂ => 𝔏 <| by rw [ ← @ċ ℝ ] ; push_cast; linarith;
  filter_upwards [ h_eventually, ‹∀ᶠ x in 𝒞, 𝒜 x > 0 ∧ 𝒜 ( 1 + 𝒜 x ) > 1›, crit_hyp_u δ C hδ hδC ] with x hx₁ hx₂ hx₃ t ht₁ ht₂;
  have h_step1 : -((t : ℝ) - Ht t) * 𝒜 (((t : ℝ) - Ht t) / (16 * 𝒠 (t + 2) * 𝒜 (1 + 𝒜 x))) ≤ -t * 𝒜 t + Ht t * (𝒜 t + 1) + (t : ℝ) * (𝒜 16 + (1 / 2) * 𝒜 (t + 2)) + (t : ℝ) * 𝒜 (𝒜 (1 + 𝒜 x)) := by
    rw [ 𝓦, 𝓀, 𝓀, 𝓚 ] <;> try positivity;
    · have h_step1 : (t : ℝ) * 𝒜 t - ((t : ℝ) - Ht t) * 𝒜 ((t : ℝ) - Ht t) ≤ Ht t * (𝒜 t + 1) := by
        apply WlogW_upper;
        · linarith [ hx₃ t ht₁ ht₂ ];
        · linarith [ hx₁ t ht₁ ht₂ ];
      nlinarith [ hx₃ t ht₁ ht₂, 𝒧 ( show ( 16 : ℝ ) ≥ 1 by norm_num ), 𝒧 ( show ( t + 2 : ℝ ) ≥ 1 by linarith ), 𝒧 ( show ( 𝒜 ( 1 + 𝒜 x ) ) ≥ 1 by linarith ) ];
    · grind +splitImp;
    · linarith [ hx₃ t ht₁ ht₂ ];
    · exact ne_of_gt ( mul_pos ( mul_pos ( by norm_num ) ( 𝒬.mpr ( by positivity ) ) ) ( by linarith ) );
  have h_step2 : 𝒜 (t + 2) ≤ 𝒜 2 + 𝒜 t := by
    rw [ ← 𝓀, 𝔅 ] <;> norm_cast <;> nlinarith [ hx₁ t ht₁ ht₂ ];
  unfold compExpLo critBracket; ring_nf at *; norm_num at *;
  rw [ 𝓀, 𝓀, ı, 𝓚 ] at * <;> try positivity;
  · nlinarith [ show 0 < 𝒜 2 by positivity, show 0 < 𝒜 ( 2 + t ) by exact 𝒤 <| by linarith, show 0 < 𝒜 ( 𝒜 x + 𝒜 3 ) by exact 𝒤 <| by linarith [ show 1 < 𝒜 x + 𝒜 3 by linarith [ show 1 < 𝒜 3 by rw [ 𝓈 <| by positivity ] ; exact 𝓊.trans_le <| by norm_num ] ], mul_inv_cancel₀ <| show ( t : ℝ ) ≠ 0 by norm_cast; linarith [ hx₁ t ht₁ ht₂ ] ];
  · linarith;
  · exact ne_of_gt ( 𝓉.mpr ( by linarith [ hx₁ t ht₁ ht₂ ] ) );
  · exact inv_ne_zero <| ne_of_gt <| 𝒬.mpr hx₂.1;
  · rintro rfl; norm_num at hx₂
noncomputable def critUpper (η δ C Cfib x : ℝ) : ℝ :=
  Cfib * ((𝒜 (𝒜 x)) ^ 2
      + 𝒜 (𝒜 x) * 𝒜 (𝒜 (3 * x)))
    + C * 𝒠 (𝒜 x)
    + (𝒜 (𝒜 x) / (2 * 𝒜 2) + 4) * (𝒜 (𝒜 x) + 1)
    + C * 𝒠 (𝒜 x) * (𝒜 16 + (1 / 2) * 𝒜 2)
    + C * 𝒠 (𝒜 x) * 𝒜 (𝒜 (1 + 𝒜 x))
    + (1 / 2) * C * 𝒠 (𝒜 x) * max |𝒜 δ| |𝒜 C|
    + (1 - η) ^ 2 * max |𝒜 δ| |𝒜 C| * 𝒠 (𝒜 x)
        / (2 * δ * 𝒜 2)
theorem critBracket_le_upper (η δ C Cfib : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (_hδC : δ ≤ C) (hCfib : 0 < Cfib) :
    ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      δ * 𝒠 (𝒜 x) ≤ (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
      critBracket η x t Cfib ≤ critUpper η δ C Cfib x := by
  have h_eventually : ∀ᶠ x in 𝒞, 1 < 𝒜 x ∧ 1 ≤ 𝒜 (1 + 𝒜 x) ∧ 2 ≤ δ * 𝒠 (𝒜 x) ∧ C * 𝒠 (𝒜 x) + 2 ≤ 𝒜 x := by
    have h_eventually : ∀ᶠ x in 𝒞, 1 < 𝒜 x ∧ 1 ≤ 𝒜 (1 + 𝒜 x) ∧ 2 ≤ δ * 𝒠 (𝒜 x) := by
      have h_eventually : 𝒝 (fun x : ℝ => 𝒜 x) 𝒞 𝒞 ∧ 𝒝 (fun x : ℝ => 𝒜 (1 + 𝒜 x)) 𝒞 𝒞 ∧ 𝒝 (fun x : ℝ => δ * 𝒠 (𝒜 x)) 𝒞 𝒞 := by
        exact ⟨ 𝒨, 𝒨.comp <| tendsto_const_nhds.add_atTop <| 𝒨, 𝓁 hδ <| 𝓆.mpr fun x => ⟨ 𝒣 ( x ^ 2 ), fun y hy => 𝓗 <| by simpa using 𝒰 ( by positivity ) hy ⟩ ⟩;
      exact 𝖒.mpr ⟨ h_eventually.1.eventually_gt_atTop 1, 𝖒.mpr ⟨ h_eventually.2.1.eventually_ge_atTop 1, h_eventually.2.2.eventually_ge_atTop 2 ⟩ ⟩;
    have h_eventually : 𝒝 (fun x => (C * 𝒠 (𝒜 x) + 2) / 𝒜 x) 𝒞 (nhds 0) := by
      have h_factor : 𝒝 (fun x => (C + 2 / 𝒠 (𝒜 x)) / 𝒠 (𝒜 x)) 𝒞 (nhds 0) := by
        exact le_trans ( 𝓹 ( tendsto_const_nhds.add <| tendsto_const_nhds.div_atTop <| tendsto_sqrtlog_aux ) <| tendsto_sqrtlog_aux ) <| by norm_num;
      refine h_factor.congr' ( by filter_upwards [ 𝒡 1 ] with x hx using by rw [ add_div', div_div, 𝓖 ( 𝒧 hx.le ) ] ; ring_nf ; norm_num [ ne_of_gt, 𝒤 hx ] );
    filter_upwards [ h_eventually.eventually ( gt_mem_nhds zero_lt_one ), ‹∀ᶠ x in atTop, 1 < 𝒜 x ∧ 1 ≤ 𝒜 ( 1 + 𝒜 x ) ∧ 2 ≤ δ * 𝒠 ( 𝒜 x ) ›, 𝒡 1 ] with x hx₁ hx₂ hx₃ using ⟨ hx₂.1, hx₂.2.1, hx₂.2.2, by rw [ div_lt_one ( 𝒤 hx₃ ) ] at hx₁; linarith ⟩;
  filter_upwards [ h_eventually ] with x hx t ht₁ ht₂;
  refine' add_le_add ( add_le_add ( add_le_add ( add_le_add ( add_le_add _ _ ) _ ) _ ) _ ) _;
  refine' add_le_add _ _;
  refine' mul_le_mul_of_nonneg_left _ hCfib.le;
  any_goals nlinarith [ show 0 ≤ 𝒜 ( 𝒜 ( 1 + 𝒜 x ) ) by exact 𝒧 hx.2.1 ];
  · refine' add_le_add _ _;
    · exact pow_le_pow_left₀ ( 𝒧 ( by linarith ) ) ( 𝒰 ( by linarith ) ( by linarith ) ) _;
    · refine' mul_le_mul_of_nonneg_right _ ( 𝒧 _ );
      · exact 𝒰 ( by positivity ) ( by linarith );
      · rw [ 𝓀 ] <;> norm_num;
        · linarith [ 𝒤 ( by norm_num : ( 3 : ℝ ) > 1 ) ];
        · rintro rfl; norm_num at hx;
  · gcongr;
    · exact add_nonneg ( div_nonneg ( 𝒧 ( by linarith ) ) ( by positivity ) ) ( by positivity );
    · refine' le_trans ( Ht_le_real t ) _;
      gcongr;
      linarith;
    · linarith [ hx.2.2.1 ];
    · linarith;
  · exact mul_le_mul_of_nonneg_right ht₂ ( by positivity );
  · 
    have h_log_bound : |𝒜 (t / 𝒠 (𝒜 x))| ≤ max |𝒜 δ| |𝒜 C| := by
      have h_log_bound : 𝒜 δ ≤ 𝒜 (t / 𝒠 (𝒜 x)) ∧ 𝒜 (t / 𝒠 (𝒜 x)) ≤ 𝒜 C := by
        exact ⟨ 𝒰 ( by positivity ) ( by rw [ le_div_iff₀ ( 𝒬.mpr ( by linarith ) ) ] ; linarith ), 𝒰 ( by exact div_pos ( 𝓉.mpr ( 𝒦 ( by rintro rfl; norm_num at * ; nlinarith [ 𝒲 ( 𝒜 x ), 𝓖 ( show 0 ≤ 𝒜 x by linarith ) ] ) ) ) ( 𝒬.mpr ( by linarith ) ) ) ( by rw [ div_le_iff₀ ( 𝒬.mpr ( by linarith ) ) ] ; linarith ) ⟩;
      grind;
    nlinarith [ abs_le.mp h_log_bound, show ( 0 : ℝ ) ≤ t by positivity, show ( 0 : ℝ ) ≤ C * 𝒠 ( 𝒜 x ) by exact mul_nonneg ( by linarith ) ( 𝒲 _ ) ];
  · 
    have h_log_bound : |𝒜 (t / 𝒠 (𝒜 x))| ≤ max |𝒜 δ| |𝒜 C| := by
      have h_log_bound : 𝒜 δ ≤ 𝒜 (t / 𝒠 (𝒜 x)) ∧ 𝒜 (t / 𝒠 (𝒜 x)) ≤ 𝒜 C := by
        exact ⟨ 𝒰 ( by positivity ) ( by rw [ le_div_iff₀ ( 𝒬.mpr ( by linarith ) ) ] ; linarith ), 𝒰 ( by exact div_pos ( 𝓉.mpr ( 𝒦 ( by rintro rfl; norm_num at * ; nlinarith [ 𝒲 ( 𝒜 x ), 𝓖 ( show 0 ≤ 𝒜 x by linarith ) ] ) ) ) ( 𝒬.mpr ( by linarith ) ) ) ( by rw [ div_le_iff₀ ( 𝒬.mpr ( by linarith ) ) ] ; linarith ) ⟩;
      grind;
    rw [ neg_div', div_le_div_iff₀ ];
    · refine' le_trans ( mul_le_mul_of_nonneg_right ( neg_le_abs _ ) ( by positivity ) ) _;
      rw [ abs_mul, abs_mul, abs_of_nonneg ( by positivity : 0 ≤ ( 1 - η ) ^ 2 ), abs_of_nonneg ( by linarith : 0 ≤ 𝒜 x ) ];
      refine' le_trans ( mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_left h_log_bound <| by nlinarith [ 𝒤 one_lt_two ] ) <| by positivity ) _;
      field_simp;
      nlinarith [ show 0 ≤ ( 1 - η ) ^ 2 * max |𝒜 δ| |𝒜 C| by positivity, show 0 ≤ ( 1 - η ) ^ 2 * max |𝒜 δ| |𝒜 C| * δ by positivity, show 0 ≤ ( 1 - η ) ^ 2 * max |𝒜 δ| |𝒜 C| * 𝒠 ( 𝒜 x ) by positivity, 𝒲 ( 𝒜 x ), 𝓖 ( show 0 ≤ 𝒜 x by linarith ) ];
    · exact mul_pos ( mul_pos two_pos ( 𝓉.mpr ( 𝒦 ( by rintro rfl; norm_num at * ; nlinarith [ 𝒲 ( 𝒜 x ) ] ) ) ) ) ( 𝒤 one_lt_two );
    · positivity
theorem critUpper_div_S_tendsto (η δ C Cfib : ℝ) (hδ : 0 < δ) (_hδC : δ ≤ C) :
    𝒝 (fun x : ℝ => critUpper η δ C Cfib x / Sscale x)
      𝒞 (nhds 0) := by
  suffices h_simp : 𝒝 (fun x => (Cfib * ((𝒜 (𝒜 x)) ^ 2 + 𝒜 (𝒜 x) * 𝒜 (𝒜 (3 * x))) + C * 𝒠 (𝒜 x) + (𝒜 (𝒜 x) / (2 * 𝒜 2) + 4) * (𝒜 (𝒜 x) + 1) + C * 𝒠 (𝒜 x) * (𝒜 16 + (1 / 2) * 𝒜 2) + C * 𝒠 (𝒜 x) * 𝒜 (𝒜 (1 + 𝒜 x)) + (1 / 2) * C * 𝒠 (𝒜 x) * max |𝒜 δ| |𝒜 C| + (1 - η) ^ 2 * max |𝒜 δ| |𝒜 C| * 𝒠 (𝒜 x) / (2 * δ * 𝒜 2)) / (𝒠 (𝒜 x) * 𝒜 (𝒜 x))) 𝒞 (nhds 0) by
    exact h_simp
  suffices h_div : 𝒝 (fun x => (Cfib * ((𝒜 (𝒜 x)) ^ 2 + 𝒜 (𝒜 x) * 𝒜 (𝒜 (3 * x))) / (𝒠 (𝒜 x) * 𝒜 (𝒜 x)) + C / 𝒜 (𝒜 x) + (𝒜 (𝒜 x) / (2 * 𝒜 2) + 4) * (𝒜 (𝒜 x) + 1) / (𝒠 (𝒜 x) * 𝒜 (𝒜 x)) + C * (𝒜 16 + (1 / 2) * 𝒜 2) / 𝒜 (𝒜 x) + C * 𝒜 (𝒜 (1 + 𝒜 x)) / 𝒜 (𝒜 x) + (1 / 2) * C * max |𝒜 δ| |𝒜 C| / 𝒜 (𝒜 x) + (1 - η) ^ 2 * max |𝒜 δ| |𝒜 C| / (2 * δ * 𝒜 2 * 𝒜 (𝒜 x))) ) 𝒞 (nhds 0) by
    refine h_div.congr' ?_;
    filter_upwards [ 𝒡 1, 𝒡 ( 𝒣 1 ) ] with x hx₁ hx₂;
    field_simp;
    rw [ ← mul_div_mul_right _ _ ( ne_of_gt ( 𝒬.mpr ( 𝒤 hx₁ ) ) ) ] ; ring_nf;
    grind;
  have h_terms : 𝒝 (fun x => Cfib * (𝒜 (𝒜 x) ^ 2 + 𝒜 (𝒜 x) * 𝒜 (𝒜 (3 * x))) / (𝒠 (𝒜 x) * 𝒜 (𝒜 x))) 𝒞 (nhds 0) ∧ 𝒝 (fun x => C / 𝒜 (𝒜 x)) 𝒞 (nhds 0) ∧ 𝒝 (fun x => (𝒜 (𝒜 x) / (2 * 𝒜 2) + 4) * (𝒜 (𝒜 x) + 1) / (𝒠 (𝒜 x) * 𝒜 (𝒜 x))) 𝒞 (nhds 0) := by
    refine' ⟨ _, _, _ ⟩;
    · 
      suffices h_simp : 𝒝 (fun x => (𝒜 (𝒜 x) + 𝒜 (𝒜 (3 * x))) / 𝒠 (𝒜 x)) 𝒞 (nhds 0) by
        convert h_simp.const_mul Cfib |> 𝔚 _ using 2 <;> (try with_reducible_and_instances rfl);
        · ring;
        · filter_upwards [ 𝒡 1, 𝒡 ( 𝒣 1 ) ] with x hx₁ hx₂ using by rw [ ← mul_div_mul_right _ _ ( show 𝒜 ( 𝒜 x ) ≠ 0 from ne_of_gt <| 𝒤 <| show 1 < 𝒜 x from by rw [ 𝓈 <| by positivity ] ; linarith ) ] ; ring;
      suffices h_log : 𝒝 (fun x => (𝒜 (𝒜 x) + 𝒜 (𝒜 x + 𝒜 3)) / 𝒠 (𝒜 x)) 𝒞 (nhds 0) by
        refine h_log.congr' ( by filter_upwards [ 𝒡 0 ] with x hx using by rw [ 𝓀 ( by positivity ) ( by positivity ) ] ; ring_nf );
      suffices h_log : 𝒝 (fun x => (𝒜 (𝒜 x) + 𝒜 (𝒜 x) + 𝒜 (1 + 𝒜 3 / 𝒜 x)) / 𝒠 (𝒜 x)) 𝒞 (nhds 0) by
        refine h_log.congr' ( by filter_upwards [ 𝒡 1 ] with x hx using by rw [ show 𝒜 x + 𝒜 3 = 𝒜 x * ( 1 + 𝒜 3 / 𝒜 x ) by rw [ mul_add, mul_div_cancel₀ _ ( ne_of_gt <| 𝒤 hx ) ] ; ring, 𝓀 ( ne_of_gt <| 𝒤 hx ) ( ne_of_gt <| add_pos zero_lt_one <| div_pos ( 𝒤 <| by norm_num ) <| 𝒤 hx ) ] ; ring );
      have h_log_log : 𝒝 (fun x => 𝒜 (𝒜 x) / 𝒠 (𝒜 x)) 𝒞 (nhds 0) := by
        suffices h_log_y : 𝒝 (fun y => 𝒜 y / 𝒠 y) 𝒞 (nhds 0) by
          exact h_log_y.comp ( 𝒨 );
        suffices h_log_z : 𝒝 (fun z => 2 * 𝒜 z / z) 𝒞 (nhds 0) by
          have := h_log_z.comp ( show 𝒝 ( fun y => 𝒠 y ) 𝒞 ( 𝒞 ) by simpa only [ 𝓜 ] using tendsto_rpow_atTop ( by norm_num ) );
          refine this.congr' ( by filter_upwards [ 𝒡 0 ] with x hx using by rw [ 𝓅, 𝓚 hx.le ] ; ring );
        suffices h_log_w : 𝒝 (fun w => -2 * w * 𝒜 w) (𝓥 (fun z => 1 / z) 𝒞) (nhds 0) by
          exact h_log_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := 𝒸.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
      have h3 : 𝒝 (fun x : ℝ => 𝒜 (1 + 𝒜 3 / 𝒜 x)) 𝒞 (nhds (𝒜 (1 + 0))) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop 𝒨)).log (by norm_num)
      have hsq : 𝒝 (fun x : ℝ => 𝒠 (𝒜 x)) 𝒞 𝒞 := tendsto_sqrtlog_aux
      have h4 := h3.div_atTop hsq
      have h5 := (h_log_log.add h_log_log).add h4
      rw [ show (0 : ℝ) + 0 + 0 = 0 by norm_num ] at h5
      exact 𝕍 (fun x => by ring) h5
    · exact tendsto_const_nhds.div_atTop ( tendsto_loglog_aux );
    · 
      have h_factor : 𝒝 (fun x => (𝒜 (𝒜 x) + 4 * 2 * 𝒜 2) / (2 * 𝒜 2 * 𝒠 (𝒜 x))) 𝒞 (nhds 0) ∧ 𝒝 (fun x => (𝒜 (𝒜 x) + 1) / 𝒜 (𝒜 x)) 𝒞 (nhds 1) := by
        constructor;
        · 
          have h_log_log : 𝒝 (fun x => 𝒜 (𝒜 x) / 𝒠 (𝒜 x)) 𝒞 (nhds 0) := by
            suffices h_log_y : 𝒝 (fun y => 𝒜 y / 𝒠 y) 𝒞 (nhds 0) by
              exact h_log_y.comp ( 𝒨 );
            suffices h_log_z : 𝒝 (fun z => 2 * 𝒜 z / z) 𝒞 (nhds 0) by
              have := h_log_z.comp ( show 𝒝 ( fun y => 𝒠 y ) 𝒞 ( 𝒞 ) by simpa only [ 𝓜 ] using tendsto_rpow_atTop ( by norm_num ) );
              refine this.congr' ( by filter_upwards [ 𝒡 0 ] with x hx using by rw [ 𝓅, 𝓚 hx.le ] ; ring );
            suffices h_log_w : 𝒝 (fun w => -2 * w * 𝒜 w) (𝓥 (fun z => 1 / z) 𝒞) (nhds 0) by
              exact h_log_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
            norm_num;
            exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := 𝒸.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
          convert h_log_log.div_const ( 2 * 𝒜 2 ) |> 𝒿 <| show 𝒝 ( fun x : ℝ => ( 4 * 2 * 𝒜 2 ) / ( 2 * 𝒜 2 * 𝒠 ( 𝒜 x ) ) ) 𝒞 ( nhds 0 ) from ?_ using 2 <;> (try with_reducible_and_instances rfl) <;> ring_nf;
          simpa using 𝓛 ( 𝓛 ( tendsto_const_nhds ) ( tendsto_inv_atTop_zero.sqrt.comp ( 𝒨 ) ) ) tendsto_const_nhds;
        · ring_nf;
          exact le_trans ( 𝒿 ( tendsto_const_nhds.congr' ( by filter_upwards [ 𝒡 ( 𝒣 1 ) ] with x hx using by rw [ mul_inv_cancel₀ ( ne_of_gt ( 𝒤 ( show 1 < 𝒜 x from by rw [ 𝓈 ] <;> linarith [ 𝒷 1 ] ) ) ) ] ) ) ( tendsto_inv_atTop_zero.comp ( tendsto_loglog_aux ) ) ) ( by norm_num );
      convert h_factor.1.mul h_factor.2 using 2 <;> (try with_reducible_and_instances rfl) <;> ring_nf;
      norm_num ; ring;
  have h_log_log : 𝒝 (fun x => 𝒜 (𝒜 (1 + 𝒜 x)) / 𝒜 (𝒜 x)) 𝒞 (nhds 0) := by
    grind +suggestions;
  have h_log_log : 𝒝 (fun x => C * 𝒜 (𝒜 (1 + 𝒜 x)) / 𝒜 (𝒜 x)) 𝒞 (nhds 0) := by
    simpa [ mul_div_assoc ] using h_log_log.const_mul C;
  convert 𝒿 ( 𝒿 ( 𝒿 ( 𝒿 ( 𝒿 ( 𝒿 h_terms.1 h_terms.2.1 ) h_terms.2.2 ) ( tendsto_const_nhds.div_atTop ( tendsto_loglog_aux ) ) ) h_log_log ) ( tendsto_const_nhds.div_atTop ( tendsto_loglog_aux ) ) ) ( tendsto_const_nhds.div_atTop ( 𝓁 ( show 0 < 2 * δ * 𝒜 2 by positivity ) ( tendsto_loglog_aux ) ) ) using 2 <;> (try with_reducible_and_instances rfl) ; ring
theorem critBracket_le (η δ C ζ Cfib : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) (hζ : 0 < ζ) (hCfib : 0 < Cfib) :
    ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      δ * 𝒠 (𝒜 x) ≤ (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
      critBracket η x t Cfib ≤ ζ * Sscale x := by
  have hStendsto : 𝒝 (fun x : ℝ => 𝒜 (𝒜 x)) 𝒞 𝒞 :=
    tendsto_loglog_aux
  have hSpos : ∀ᶠ x : ℝ in 𝒞, 0 < Sscale x := by
    filter_upwards [𝒡 (𝒣 1),
      hStendsto.eventually_gt_atTop 0] with x hx hxL
    have hxpos : (1 : ℝ) < x := lt_trans (by nlinarith [𝓇 1, 𝒷 1]) hx
    have : 0 < 𝒜 x := 𝒤 hxpos
    exact mul_pos (𝒬.mpr this) hxL
  filter_upwards [critBracket_le_upper η δ C Cfib hη hη4 hδ hδC hCfib,
    (critUpper_div_S_tendsto η δ C Cfib hδ hδC).eventually (gt_mem_nhds hζ),
    hSpos] with x hub hlim hSp t ht1 ht2
  refine (hub t ht1 ht2).trans ?_
  rw [div_lt_iff₀ hSp] at hlim
  linarith [hlim]
theorem compExpLo_bound (η δ C ζ Cfib : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) (hζ : 0 < ζ) (hCfib : 0 < Cfib) :
    ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      δ * 𝒠 (𝒜 x) ≤ (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
      compExpLo η x t Cfib ≤ -(((t : ℝ) / 𝒠 (𝒜 x)) / 4
          + (1 - η) ^ 2 / (4 * ((t : ℝ) / 𝒠 (𝒜 x)) * 𝒜 2) - ζ)
          * Sscale x := by
  have hC : 0 < C := lt_of_lt_of_le hδ hδC
  filter_upwards [compExpLo_le_bracket η δ C Cfib hη hη4 hδ hδC,
    critBracket_le η δ C ζ Cfib hη hη4 hδ hδC hζ hCfib, 𝒡 (𝒣 1)] with x h1 h2 hx t ht1 ht2
  have hxpos : (1 : ℝ) < x := lt_trans (by nlinarith [𝓇 1, 𝒷 1]) hx
  have hLpos : 0 < 𝒜 x := 𝒤 hxpos
  have hpos : 0 < 𝒠 (𝒜 x) := 𝒬.mpr hLpos
  have htpos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) ht1
  have hs : 𝒠 (𝒜 x) ≠ 0 := ne_of_gt hpos
  have hsq : 𝒠 (𝒜 x) * 𝒠 (𝒜 x) = 𝒜 x := 𝓖 hLpos.le
  have hlog2 : 𝒜 2 ≠ 0 := ne_of_gt (𝒤 one_lt_two)
  refine (h1 t ht1 ht2).trans ?_
  have e1 : ((t : ℝ) / 𝒠 (𝒜 x)) / 4 * Sscale x
        = (t : ℝ) * 𝒜 (𝒜 x) / 4 := by
    unfold Sscale; field_simp
  have e2 : (1 - η) ^ 2 / (4 * ((t : ℝ) / 𝒠 (𝒜 x)) * 𝒜 2) * Sscale x
        = (1 - η) ^ 2 * 𝒜 x * 𝒜 (𝒜 x) / (4 * (t : ℝ) * 𝒜 2) := by
    unfold Sscale
    have hstep : (1 - η) ^ 2 / (4 * ((t : ℝ) / 𝒠 (𝒜 x)) * 𝒜 2)
          * (𝒠 (𝒜 x) * 𝒜 (𝒜 x))
        = (1 - η) ^ 2 * (𝒠 (𝒜 x) * 𝒠 (𝒜 x)) * 𝒜 (𝒜 x)
          / (4 * (t : ℝ) * 𝒜 2) := by
      field_simp
    rw [hstep, hsq]
  have hRHS : -(((t : ℝ) / 𝒠 (𝒜 x)) / 4
          + (1 - η) ^ 2 / (4 * ((t : ℝ) / 𝒠 (𝒜 x)) * 𝒜 2) - ζ) * Sscale x
        = (-(t : ℝ) * 𝒜 (𝒜 x) / 4
          - (1 - η) ^ 2 * 𝒜 x * 𝒜 (𝒜 x) / (4 * (t : ℝ) * 𝒜 2))
          + ζ * Sscale x := by
    have expand : -(((t : ℝ) / 𝒠 (𝒜 x)) / 4
          + (1 - η) ^ 2 / (4 * ((t : ℝ) / 𝒠 (𝒜 x)) * 𝒜 2) - ζ) * Sscale x
        = -(((t : ℝ) / 𝒠 (𝒜 x)) / 4 * Sscale x)
          - ((1 - η) ^ 2 / (4 * ((t : ℝ) / 𝒠 (𝒜 x)) * 𝒜 2) * Sscale x)
          + ζ * Sscale x := by ring
    rw [expand, e1, e2]; ring
  rw [hRHS]
  have := h2 t ht1 ht2
  linarith [this]
theorem compression_exp_bound (η δ C ζ Cfib : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) (hζ : 0 < ζ) (hCfib : 0 < Cfib) :
    ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      δ * 𝒠 (𝒜 x) ≤ (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
      compExp η x t Cfib ≤ -(((t : ℝ) / 𝒠 (𝒜 x)) / 4
          + (1 - η) ^ 2 / (4 * ((t : ℝ) / 𝒠 (𝒜 x)) * 𝒜 2) - ζ)
          * Sscale x := by
  filter_upwards [compExp_le_lo η δ C Cfib hη hη4 hδ hδC,
    compExpLo_bound η δ C ζ Cfib hη hη4 hδ hδC hζ hCfib] with x h1 h2 t ht1 ht2
  exact (h1 t ht1 ht2).trans (h2 t ht1 ht2)
theorem compression_rate (η δ C ζ : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) (hζ : 0 < ζ) :
    ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      δ * 𝒠 (𝒜 x) ≤ (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
      (NregT x t : ℝ) ≤ x * 𝒣 (-(((t : ℝ) / 𝒠 (𝒜 x)) / 4
          + (1 - η) ^ 2 / (4 * ((t : ℝ) / 𝒠 (𝒜 x)) * 𝒜 2) - ζ)
          * Sscale x) := by
  obtain ⟨Cfib, hCfib, hraw⟩ := compression_raw η δ C hη hη4 hδ hδC
  filter_upwards [hraw, compression_exp_bound η δ C ζ Cfib hη hη4 hδ hδC hζ hCfib, 𝒡 0] with x hx hexp hx0 t ht1 ht2
  refine (hx t ht1 ht2).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact 𝓎.mpr (hexp t ht1 ht2)
theorem opt_lower_eta (η lam : ℝ) (hη : η < 1) (hlam : 0 < lam) :
    (1 - η) * c₀ ≤ max (lam / 2) (lam / 4 + (1 - η) ^ 2 / (4 * lam * 𝒜 2)) := by
  convert mul_le_mul_of_nonneg_left ( opt_lower ( lam / ( 1 - η ) ) ( by exact div_pos hlam ( sub_pos.mpr hη ) ) ) ( sub_nonneg.mpr hη.le ) using 1 <;> (try with_reducible_and_instances rfl);
  rw [ mul_max_of_nonneg _ _ ( by linarith ) ];
  grind
theorem critical_per_t_bound (η δ C ζ : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) (hζ : 0 < ζ) :
    ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      δ * 𝒠 (𝒜 x) ≤ (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
      (NregT x t : ℝ) ≤ x * 𝒣 (-((1 - η) * c₀ - ζ) * Sscale x) := by
  have h₁ : ∀ᶠ x in 𝒞, ∀ t : ℕ,
    δ * 𝒠 (𝒜 x) ≤ (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
    (NregT x t : ℝ) ≤ x * 𝒣 (-((t / 𝒠 (𝒜 x)) / 2 - ζ) * Sscale x) := by
      filter_upwards [ 𝒡 ( 𝒣 1 ), ordinary_rate C ζ ( lt_of_lt_of_le hδ hδC ) hζ ] with x hx₁ hx₂ t ht₁ ht₂;
      refine' le_trans _ ( hx₂ t ht₂ );
      refine' 𝓲.mpr ( 𝔔 _ );
      intro n hn; aesop;
  generalize_proofs at *; (
  have h₂ : ∀ᶠ x in 𝒞, ∀ t : ℕ,
    δ * 𝒠 (𝒜 x) ≤ (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
    (NregT x t : ℝ) ≤ x * 𝒣 (-((t / 𝒠 (𝒜 x)) / 4 + (1 - η) ^ 2 / (4 * (t / 𝒠 (𝒜 x)) * 𝒜 2) - ζ) * Sscale x) := by
      exact compression_rate η δ C ζ hη hη4 hδ hδC hζ
  generalize_proofs at *; (
  filter_upwards [ h₁, h₂, 𝒡 1, 𝒡 ( 𝒣 1 ) ] with x hx₁ hx₂ hx₃ hx₄ t ht₁ ht₂
  have h₃ : Sscale x ≥ 0 := by
    exact mul_nonneg ( 𝒲 _ ) ( 𝒧 ( by rw [ 𝒯 ( by positivity ) ] ; linarith [ 𝒷 1 ] ) )
  generalize_proofs at *; (
  have h₄ : (1 - η) * c₀ ≤ max ((t / 𝒠 (𝒜 x)) / 2) ((t / 𝒠 (𝒜 x)) / 4 + (1 - η) ^ 2 / (4 * (t / 𝒠 (𝒜 x)) * 𝒜 2)) := by
    apply opt_lower_eta η (t / 𝒠 (𝒜 x)) (by linarith) (by
    exact div_pos ( lt_of_lt_of_le ( mul_pos hδ ( 𝒬.mpr ( 𝒤 hx₃ ) ) ) ht₁ ) ( 𝒬.mpr ( 𝒤 hx₃ ) ))
  generalize_proofs at *; (
  cases max_cases ( ( t : ℝ ) / 𝒠 ( 𝒜 x ) / 2 ) ( ( t : ℝ ) / 𝒠 ( 𝒜 x ) / 4 + ( 1 - η ) ^ 2 / ( 4 * ( t / 𝒠 ( 𝒜 x ) ) * 𝒜 2 ) ) <;> simp_all +decide only [mul_assoc];
  · exact le_trans ( hx₁ t ht₁ ht₂ ) ( mul_le_mul_of_nonneg_left ( 𝓎.mpr <| by nlinarith ) <| by linarith );
  · exact le_trans ( hx₂ t ht₁ ht₂ ) ( mul_le_mul_of_nonneg_left ( 𝓎.mpr <| by nlinarith ) <| by linarith )))))
theorem high_tail_bound (C ζ : ℝ) (hC : 0 < C) (hζ : 0 < ζ) :
    ∀ᶠ x : ℝ in 𝒞,
      (((𝒥 1 ⌊x⌋₊).filter
          (fun n => C * 𝒠 (𝒜 x) < (omegaCount n : ℝ))).card : ℝ)
        ≤ x * 𝒣 (-(C / 2 - ζ) * Sscale x) := by
  have h_ordinary_rate : ∀ᶠ x in 𝒞, ∀ t : ℕ, (t : ℝ) ≤ (C + 1) * 𝒠 (𝒜 x) → (((𝒥 1 ⌊x⌋₊).filter (fun n => (t : ℝ) ≤ (omegaCount n : ℝ))).card : ℝ) ≤ x * 𝒣 (-((t : ℝ) / 𝒠 (𝒜 x) / 2 - ζ) * Sscale x) := by
    exact Erdos768.ordinary_rate ( C + 1 ) ζ ( by linarith ) hζ;
  filter_upwards [ h_ordinary_rate, 𝒡 ( 𝒣 1 ) ] with x hx₁ hx₂;
  refine le_trans ?_ ( le_trans ( hx₁ ( Ģ ( C * 𝒠 ( 𝒜 x ) ) + 1 ) ?_ ) ?_ );
  · norm_num +zetaDelta at *;
    exact 𝔔 fun n hn => 𝒢.mpr ⟨ 𝒢.mp hn |>.1, by exact_mod_cast Nat.succ_le_of_lt <| Nat.floor_lt ( by positivity ) |>.2 <| 𝒢.mp hn |>.2 ⟩;
  · norm_num;
    nlinarith [ 𝓬 ( show 0 ≤ C * 𝒠 ( 𝒜 x ) by positivity ), 𝒲 ( 𝒜 x ), 𝓖 ( show 0 ≤ 𝒜 x by exact 𝒧 ( by linarith [ 𝒷 1 ] ) ), 𝓔 1, 𝔍 ( by positivity ) hx₂ ];
  · gcongr;
    · linarith [ 𝓇 1 ];
    · exact mul_nonneg ( 𝒲 _ ) ( 𝒧 ( by rw [ 𝒯 ( by linarith [ 𝓇 1 ] ) ] ; linarith [ 𝒷 1 ] ) );
    · rw [ le_div_iff₀ ( 𝒬.mpr ( 𝒤 ( lt_trans ( by norm_num ) hx₂ ) ) ) ] ; push_cast ; linarith [ ď ( C * 𝒠 ( 𝒜 x ) ) ]
theorem Nreg_zero_le (x : ℝ) : (NregT x 0 : ℝ) ≤ 1 := by
  refine' mod_cast _;
  refine' Finset.card_le_one.mpr _;
  unfold omegaCount; aesop;
theorem Nreg_one_eq_zero (x : ℝ) : NregT x 1 = 0 := by
  refine' 𝖞.mpr ( Finset.filter_eq_empty_iff.mpr _ );
  intro n hn; rintro ⟨ h₁, h₂, h₃, h₄ ⟩ ;
  obtain ⟨p, k, hp, hk⟩ : ∃ p k : ℕ, 𝒽 p ∧ 1 ≤ k ∧ n = p^k := by
    obtain ⟨p, hp⟩ : ∃ p : ℕ, 𝒽 p ∧ p ∣ n ∧ n.primeFactors = {p} := by
      exact Exists.elim ( Finset.card_eq_one.mp h₂ ) fun p hp => ⟨ p, 𝒩 ( hp.symm ▸ 𝖄 _ ), 𝒼 ( hp.symm ▸ 𝖄 _ ), hp ⟩;
    exact ⟨ p, n.factorization p, hp.1, 𝒦 ( Finsupp.mem_support_iff.mp ( by aesop ) ), by nth_rw 1 [ ← 𝓼 ( by linarith [ 𝒭.mp hn ] : n ≠ 0 ) ] ; rw [ Finsupp.prod ] ; aesop ⟩;
  specialize h₁ p hp ; simp_all +decide [ 𝕹 ];
  exact absurd ( h₁ ( Or.inl ( ne_bot_of_gt hk.1 ) ) ) ( by rintro ⟨ m, hm₁, hm₂, hm₃ ⟩ ; rcases m with ( _ | _ | m ) <;> simp_all +decide [ 𝕖 ] )
theorem one_prime_fiber (x : ℝ) (hx : 1 ≤ x) (m : ℕ) :
    (((𝒥 1 ⌊x⌋₊).filter
        (fun n => SylowDivisor n ∧ (∃ p : ℕ, p.Prime ∧ n = p * m ∧
          ∀ q ∈ n.primeFactors, q ≤ p))).card : ℝ)
      ≤ (tauCount m : ℝ) * (1 + 𝓶 2 x) := by
  revert m;
  by_contra h_contra;
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (𝒳 (fun n => SylowDivisor n ∧ ∃ p : ℕ, 𝒽 p ∧ n = p * m ∧ ∀ q ∈ n.primeFactors, q ≤ p) (𝒥 1 ⌊x⌋₊)).card > (tauCount m : ℝ) * (1 + 𝓶 2 x) := by
    exact by push_neg at h_contra; exact h_contra;
  set F := 𝒳 (fun n => SylowDivisor n ∧ ∃ p : ℕ, 𝒽 p ∧ n = p * m ∧ ∀ q ∈ n.primeFactors, q ≤ p) (𝒥 1 ⌊x⌋₊)
  have hF_card : F.card ≤ (𝔤 (𝓐 m) (fun D => 𝔖 (D - 1))).card := by
    have hF_card : ∀ n ∈ F, ∃ D ∈ 𝓐 m, ∃ p ∈ 𝔖 (D - 1), n = p * m := by
      intro n hn
      obtain ⟨hn_sylow, p, hp_prime, hn_eq, hp_max⟩ := (𝒢.mp hn).right
      obtain ⟨D, hD_div, hD_gt1, hD_mod⟩ : ∃ D ∈ 𝓐 n, 1 < D ∧ D % p = 1 := by
        have := hn_sylow p hp_prime ( hn_eq.symm ▸ dvd_mul_right _ _ ) ; aesop;
      have hD_div_m : D ∣ m := by
        have hD_div_m : D ∣ p * m := by
          grind +splitIndPred;
        refine' 𝔢 _ hD_div_m;
        exact 𝔣 ( hp_prime.coprime_iff_not_dvd.mpr fun h => by have := 𝖛 h; aesop );
      use D, by
        exact ĥ.mpr ⟨ hD_div_m, by aesop_cat ⟩, p, by
        simp_all +decide [ 𝓮 ];
        exact ⟨ by rw [ ← 𝕡 D p, hD_mod ] ; norm_num [ hp_prime.ne_one ], 𝔎 hD_gt1 ⟩;
    have hF_card : F ⊆ 𝓪 (fun p => p * m) (𝔤 (𝓐 m) (fun D => 𝔖 (D - 1))) := by
      intro n hn; obtain ⟨ D, hD₁, p, hp₁, rfl ⟩ := hF_card n hn; exact 𝔒.mpr ⟨ p, ą.mpr ⟨ D, hD₁, hp₁ ⟩, rfl ⟩ ;
    exact le_trans ( 𝓑 hF_card ) ( 𝖘 );
  have h_bound : ∀ D ∈ 𝓐 m, (𝔖 (D - 1)).card ≤ 1 + 𝓶 2 x := by
    intro D hD
    have hD_le_x : D - 1 ≤ x := by
      by_cases hm : m = 0 <;> simp_all +decide [ 𝔧 ];
      by_cases hF_empty : F = ∅ <;> simp_all +decide [ 𝓯 ];
      · exact False.elim <| absurd ‹ ( tauCount m : ℝ ) * ( 1 + 𝓶 2 x ) < 0 › <| not_lt_of_ge <| mul_nonneg ( 𝒻 _ ) <| add_nonneg zero_le_one <| 𝕘 ( by norm_num ) <| by linarith;
      · obtain ⟨ n, hn ⟩ := hF_empty; simp_all +decide [ F ] ;
        exact le_trans ( 𝓲.mpr ( 𝒹 ( 𝒦 hm ) ( 𝖜 hD ) ) ) ( by nlinarith [ 𝓬 ( show 0 ≤ x by positivity ), show ( n : ℝ ) ≤ ⌊x⌋₊ by exact_mod_cast hn.1.2, show ( n : ℝ ) ≥ 1 by exact_mod_cast hn.1.1, show ( m : ℝ ) ≤ n by exact_mod_cast hn.2.2.choose_spec.2.1.symm ▸ Nat.le_mul_of_pos_left _ hn.2.2.choose_spec.1.pos ] );
    rcases D with ( _ | _ | D ) <;> norm_num at *;
    · exact add_nonneg zero_le_one ( 𝕘 ( by norm_num ) hx );
    · have h_prime_factors_card : (𝔖 (D + 1)).card ≤ 𝓶 2 (D + 1) := by
        rw [ Real.le_logb_iff_rpow_le ] <;> norm_cast <;> try linarith;
        exact 𝔬 ( by simpa using 𝓰 fun p hp => 𝕅 <| 𝒩 hp ) <| 𝒹 ( Nat.succ_pos _ ) <| 𝓾 _;
      exact le_trans h_prime_factors_card ( by linarith [ show 𝓶 2 ( D + 1 ) ≤ 𝓶 2 x from by gcongr ; linarith ] );
  have h_final_bound : F.card ≤ (𝓐 m).card * (1 + 𝓶 2 x) := by
    refine' le_trans ( 𝓲.mpr hF_card ) _;
    refine' le_trans ( 𝓲.mpr <| 𝔩 ) _;
    simpa using 𝓂 h_bound |> le_trans <| by simp +decide [ mul_add ] ;
  exact absurd h_final_bound ( not_le.mpr hm )
theorem small_t_bound (t : ℕ) (ht2 : 2 ≤ t) :
    ∀ᶠ x : ℝ in 𝒞, (NregT x t : ℝ) ≤ x * 𝒣 (-(c₀ + 1) * Sscale x) := by
  have h_bound : ∀ᶠ x in 𝒞, ((NregT x t : ℝ) ≤
      (1 + 𝓶 2 x) * ∑ mm ∈ 𝒥 1 ⌊x * 𝒣 (-(𝒜 x - 8 * Sscale x) / t)⌋₊, (tauCount mm : ℝ)) := by
        refine' 𝒵.mpr ⟨ 3, fun x hx => _ ⟩;
        have h_fiber : ∀ n ∈ 𝒳 (fun n => SylowDivisor n ∧ omegaCount n = t ∧ ¬(n ≤ x * 𝒣 (-4 * Sscale x)) ∧ ¬(𝒣 (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))) (𝒥 1 ⌊x⌋₊), ∃ p mm : ℕ, p.Prime ∧ n = p * mm ∧ mm ≤ ⌊x * 𝒣 (-(𝒜 x - 8 * Sscale x) / t)⌋₊ ∧ (∀ q ∈ n.primeFactors, q ≤ p) := by
          intro n hn
          obtain ⟨p, hp_prime, hp_div⟩ : ∃ p : ℕ, p.Prime ∧ p ∈ n.primeFactors ∧ ∀ q ∈ n.primeFactors, q ≤ p := by
            have h_prime_factors : n.primeFactors.Nonempty := by
              simp +zetaDelta at *;
              contrapose! hn; interval_cases n <;> simp_all +decide ;
              unfold omegaCount; aesop;
            exact ⟨ 𝔲 _ h_prime_factors, 𝒩 <| 𝔊 _ h_prime_factors, 𝔊 _ h_prime_factors, fun q hq => 𝕀 _ _ hq ⟩;
          refine' ⟨ p, n / p, hp_prime, Eq.symm ( 𝔇 <| 𝒼 hp_div.1 ), _, hp_div.2 ⟩;
          have hp_ge : (p : ℝ) ≥ (x * 𝒣 (-8 * Sscale x)) ^ (1 / t : ℝ) := by
            have hp_ge : (p : ℝ) ≥ (rad n) ^ (1 / t : ℝ) := by
              have hp_ge_rad : (rad n : ℝ) ≤ p ^ t := by
                have hp_ge_rad : (rad n : ℝ) ≤ ∏ q ∈ n.primeFactors, p := by
                  exact_mod_cast 𝓰 fun q hq => hp_div.2 q hq;
                simp_all +decide [ omegaCount ];
              exact le_trans ( ĕ ( 𝒻 _ ) hp_ge_rad ( by positivity ) ) ( by rw [ ← 𝔁, ← 𝔛 ( 𝒻 _ ), mul_one_div_cancel ( by positivity ), Real.rpow_one ] );
            refine le_trans ?_ hp_ge;
            gcongr;
            have h_rad_ge : (rad n : ℝ) ≥ n * 𝒣 (-4 * Sscale x) := by
              simp +zetaDelta at *;
              rw [ div_le_iff₀ ( 𝔙 fun q hq => 𝓉.mpr <| 𝓃 hq ) ] at hn ; rw [ 𝓿 ] at * ; nlinarith [ 𝓇 ( 4 * Sscale x ), mul_inv_cancel₀ ( ne_of_gt <| 𝓇 ( 4 * Sscale x ) ) ];
            refine le_trans ?_ h_rad_ge;
            refine' le_trans _ ( mul_le_mul_of_nonneg_right ( show ( n : ℝ ) ≥ x * 𝒣 ( -4 * Sscale x ) from _ ) ( 𝔜 _ ) );
            · rw [ mul_assoc, ← 𝔀 ] ; ring_nf ; norm_num;
            · grind;
          have h_div_le : (n : ℝ) / p ≤ x / (x * 𝒣 (-8 * Sscale x)) ^ (1 / t : ℝ) := by
            gcongr;
            exact le_trans ( 𝓲.mpr <| 𝒭.mp ( 𝒢.mp hn |>.1 ) |>.2 ) <| 𝓬 <| by positivity;
          refine 𝕶 ?_;
          convert h_div_le.trans _ using 1 <;> (try with_reducible_and_instances rfl);
          · rw [ Nat.cast_div ( 𝒼 hp_div.1 ) ( Ĩ.mpr hp_prime.ne_zero ) ];
          · rw [ 𝓩 ( by positivity ) ] ; ring_nf;
            rw [ 𝓀 ( by positivity ) ( by positivity ), 𝓔 ] ; ring_nf;
            rw [ ← 𝓿 ] ; ring_nf ; norm_num;
        have h_card_le_sum : (𝒳 (fun n => SylowDivisor n ∧ omegaCount n = t ∧ ¬(n ≤ x * 𝒣 (-4 * Sscale x)) ∧ ¬(𝒣 (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))) (𝒥 1 ⌊x⌋₊)).card ≤ ∑ mm ∈ 𝒥 1 ⌊x * 𝒣 (-(𝒜 x - 8 * Sscale x) / t)⌋₊, (𝒳 (fun n => SylowDivisor n ∧ ∃ p : ℕ, p.Prime ∧ n = p * mm ∧ ∀ q ∈ n.primeFactors, q ≤ p) (𝒥 1 ⌊x⌋₊)).card := by
          have h_card_le_sum : 𝒳 (fun n => SylowDivisor n ∧ omegaCount n = t ∧ ¬(n ≤ x * 𝒣 (-4 * Sscale x)) ∧ ¬(𝒣 (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))) (𝒥 1 ⌊x⌋₊) ⊆ 𝔤 (𝒥 1 ⌊x * 𝒣 (-(𝒜 x - 8 * Sscale x) / t)⌋₊) (fun mm => 𝒳 (fun n => SylowDivisor n ∧ ∃ p : ℕ, p.Prime ∧ n = p * mm ∧ ∀ q ∈ n.primeFactors, q ≤ p) (𝒥 1 ⌊x⌋₊)) := by
            intro n hn; specialize h_fiber n hn; simp_all +decide ;
            rcases h_fiber with ⟨ p, hp, a, rfl, ha, h ⟩ ; exact ⟨ a, ⟨ 𝒦 ( by aesop_cat ), ha ⟩, p, hp, rfl, h ⟩ ;
          exact le_trans ( 𝓑 h_card_le_sum ) ( 𝔩 );
        refine' le_trans ( 𝓲.mpr h_card_le_sum ) _;
        rw [ Nat.cast_sum, 𝓣 _ _ _ ];
        refine 𝓂 fun mm _ => ?_
        exact ( one_prime_fiber x ( by linarith ) mm ).trans ( le_of_eq ( mul_comm _ _ ) )
  have h_sum_bound : ∀ᶠ x in 𝒞, ((NregT x t : ℝ) ≤
      (1 + 𝓶 2 x) * (x * 𝒣 (-(𝒜 x - 8 * Sscale x) / t)) * (1 + 𝒜 (x * 𝒣 (-(𝒜 x - 8 * Sscale x) / t))) ) := by
        have h_sum_bound : ∀ᶠ x in 𝒞, (∑ mm ∈ 𝒥 1 ⌊x * 𝒣 (-(𝒜 x - 8 * Sscale x) / t)⌋₊, (tauCount mm : ℝ)) ≤
            (x * 𝒣 (-(𝒜 x - 8 * Sscale x) / t)) * (1 + 𝒜 (x * 𝒣 (-(𝒜 x - 8 * Sscale x) / t))) := by
              have h_sum_bound : ∀ X : ℝ, 1 ≤ X → ∑ mm ∈ 𝒥 1 ⌊X⌋₊, (tauCount mm : ℝ) ≤ X * (1 + 𝒜 X) := by
                intro X hX;
                convert dk_sum_le X hX 2 ( by norm_num ) using 1 <;> (try with_reducible_and_instances rfl);
                · refine' 𝓍 rfl fun n hn => _;
                  refine' congr_arg _ ( 𝕝 ( fun x hx => fun i => if i = 0 then x else n / x ) _ _ _ ) <;> simp +decide;
                  · exact fun a ha hn => ⟨ ⟨ ⟨ ha, hn ⟩, 𝓻 ha, hn ⟩, 𝔇 ha ⟩;
                  · intro a₁ ha₁ hn a₂ ha₂ hn' h; have := congr_fun h 0; have := congr_fun h 1; aesop;
                  · intro b hb₁ hb₂ hb₃ hb₄ hb₅; use b 0; simp_all +decide [ funext_iff, Fin.forall_fin_two ] ;
                    rw [ 𝖊 ] <;> nlinarith [ 𝒾 hb₁ hn.1 ];
                · norm_num;
              have h_exp_bound : 𝒝 (fun x => x * 𝒣 (-(𝒜 x - 8 * Sscale x) / t)) 𝒞 𝒞 := by
                have h_simplify'' : 𝒝 (fun x => 𝒣 (-(𝒜 x - 8 * 𝒠 (𝒜 x) * 𝒜 (𝒜 x)) / t + 𝒜 x)) 𝒞 𝒞 := by
                  refine' 𝕞.comp _;
                  have h_simplify'' : 𝒝 (fun x => (8 * 𝒠 (𝒜 x) * 𝒜 (𝒜 x)) / t + (1 - 1 / t) * 𝒜 x) 𝒞 𝒞 := by
                    have h_simplify'' : 𝒝 (fun x => (1 - 1 / t) * 𝒜 x) 𝒞 𝒞 := by
                      exact 𝓁 ( sub_pos.mpr <| by rw [ div_lt_iff₀ ] <;> norm_cast <;> linarith ) <| 𝒨;
                    refine' 𝖁 _ _ h_simplify'';
                    filter_upwards [ 𝒡 1, 𝒡 ( 𝒣 1 ) ] with x hx₁ hx₂ using le_add_of_nonneg_left <| div_nonneg ( mul_nonneg ( mul_nonneg ( by norm_num ) <| 𝒲 _ ) <| 𝒧 <| by rw [ 𝒯 <| by positivity ] ; linarith [ 𝒷 1 ] ) <| by positivity;
                  convert h_simplify'' using 2 <;> (try with_reducible_and_instances rfl) ; ring;
                refine h_simplify''.congr' ?_;
                filter_upwards [ 𝒡 1 ] with x hx using by rw [ show Sscale x = 𝒠 ( 𝒜 x ) * 𝒜 ( 𝒜 x ) by rfl ] ; rw [ 𝔀, 𝔪 ( by positivity ) ] ; ring_nf;
              filter_upwards [ h_exp_bound.eventually_ge_atTop 1 ] with x hx using h_sum_bound _ hx;
        filter_upwards [ h_bound, h_sum_bound, 𝒡 1 ] with x hx₁ hx₂ hx₃ using le_trans hx₁ <| by simpa only [ mul_assoc ] using mul_le_mul_of_nonneg_left hx₂ <| add_nonneg zero_le_one <| 𝕘 one_lt_two <| by linarith;
  have h_exp_bound : 𝒝 (fun x => 𝒜 (4 * (𝒜 x) ^ 2) + (c₀ + 1) * Sscale x - (𝒜 x - 8 * Sscale x) / t) 𝒞 𝖉 := by
    have h_Sscale_growth : 𝒝 (fun x => Sscale x / 𝒜 x) 𝒞 (nhds 0) := by
      suffices h_simplify : 𝒝 (fun x : ℝ => 𝒠 (𝒜 x) * 𝒜 (𝒜 x) / 𝒜 x) 𝒞 (nhds 0) by
        exact h_simplify;
      suffices h_log_y : 𝒝 (fun y : ℝ => 𝒜 y / 𝒠 y) 𝒞 (nhds 0) by
        have := h_log_y.comp ( 𝒨 );
        refine this.congr' ( by filter_upwards [ 𝒡 1 ] with x hx using by rw [ 𝓅, div_eq_mul_inv ] ; rw [ ← 𝕱 ] ; ring );
      suffices h_log_z : 𝒝 (fun z : ℝ => 2 * 𝒜 z / z) 𝒞 (nhds 0) by
        have := h_log_z.comp ( show 𝒝 ( fun y : ℝ => 𝒠 y ) 𝒞 𝒞 from 𝓆.mpr fun x => ⟨ x ^ 2, fun y hy => 𝓗 <| by nlinarith ⟩ );
        refine this.congr' ( by filter_upwards [ 𝒡 0 ] with x hx using by rw [ 𝓅, 𝓚 hx.le ] ; ring );
      suffices h_log_w : 𝒝 (fun w : ℝ => -2 * w * 𝒜 w) (𝓥 (fun z => 1 / z) 𝒞) (nhds 0) by
        exact h_log_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
      norm_num;
      exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := 𝒸.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
    suffices h_factor : 𝒝 (fun x => 𝒜 x * (𝒜 (4 * (𝒜 x) ^ 2) / 𝒜 x + (c₀ + 1) * (Sscale x / 𝒜 x) - (1 - 8 * (Sscale x / 𝒜 x)) / t)) 𝒞 𝖉 by
      refine h_factor.congr' ?_;
      filter_upwards [ 𝒡 1 ] with x hx;
      field_simp;
      rw [ mul_sub, mul_div_cancel₀ _ ( ne_of_gt ( 𝒤 hx ) ) ] ; ring_nf;
      simpa [ mul_comm, ne_of_gt ( 𝒤 hx ) ] using by ring;
    have h_log_term : 𝒝 (fun x => 𝒜 (4 * (𝒜 x) ^ 2) / 𝒜 x) 𝒞 (nhds 0) := by
      suffices h_simplify'' : 𝒝 (fun x => 𝒜 4 / 𝒜 x + 2 * 𝒜 (𝒜 x) / 𝒜 x) 𝒞 (nhds 0) by
        refine h_simplify''.congr' ( by filter_upwards [ 𝒡 1 ] with x hx using by rw [ 𝓀 ( by positivity ) ( by exact ne_of_gt ( sq_pos_of_pos ( 𝒤 hx ) ) ), 𝔿 ] ; ring );
      have h_log_log : 𝒝 (fun x => 𝒜 (𝒜 x) / 𝒜 x) 𝒞 (nhds 0) := by
        suffices h_log_y : 𝒝 (fun y => 𝒜 y / y) 𝒞 (nhds 0) by
          exact h_log_y.comp ( 𝒨 );
        suffices h_log_z : 𝒝 (fun z => -z * 𝒜 z) (𝓥 (fun y => 1 / y) 𝒞) (nhds 0) by
          exact h_log_z.congr ( by simp +contextual [ div_eq_inv_mul ] );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by simpa [𝓱, Pi.neg_def, div_eq_mul_inv] using 𝒸.neg.tendsto 0 );
      simpa [ mul_div_assoc ] using 𝒿 ( tendsto_const_nhds.div_atTop ( 𝒨 ) ) ( h_log_log.const_mul 2 );
    apply ĺ;
    exact show ( 0 + ( c₀ + 1 ) * 0 - ( 1 - 8 * 0 ) / t : ℝ ) < 0 from by norm_num; positivity;
    · exact 𝒨;
    · exact ĳ ( 𝒿 h_log_term ( tendsto_const_nhds.mul h_Sscale_growth ) ) ( ĸ ( tendsto_const_nhds.sub ( tendsto_const_nhds.mul h_Sscale_growth ) ) _ );
  have h_final : ∀ᶠ x in 𝒞, (1 + 𝓶 2 x) * (1 + 𝒜 (x * 𝒣 (-(𝒜 x - 8 * Sscale x) / t))) ≤ 4 * (𝒜 x) ^ 2 := by
    have h_final : ∀ᶠ x in 𝒞, (1 + 𝓶 2 x) ≤ 2 * 𝒜 x ∧ (1 + 𝒜 (x * 𝒣 (-(𝒜 x - 8 * Sscale x) / t))) ≤ 2 * 𝒜 x := by
      have h_final : ∀ᶠ x in 𝒞, (1 + 𝓶 2 x) ≤ 2 * 𝒜 x := by
        norm_num [ 𝓶 ];
        field_simp;
        exact ⟨ 𝒣 2, fun x hx => by nlinarith [ 𝒷 2, 𝓔 2, 𝒰 ( by positivity ) hx, 𝒤 one_lt_two, mul_le_mul_of_nonneg_right ( 𝔋.le ) ( 𝒧 ( show 1 ≤ x by linarith [ 𝒷 2, 𝓔 2, 𝒰 ( by positivity ) hx ] ) ) ] ⟩;
      have h_final : ∀ᶠ x in 𝒞, 𝒜 (x * 𝒣 (-(𝒜 x - 8 * Sscale x) / t)) ≤ 𝒜 x := by
        have h_final : ∀ᶠ x in 𝒞, -(𝒜 x - 8 * Sscale x) / t ≤ 0 := by
          have h_final : 𝒝 (fun x => (8 * Sscale x) / 𝒜 x) 𝒞 (nhds 0) := by
            have h_final : 𝒝 (fun x => 𝒠 (𝒜 x) * 𝒜 (𝒜 x) / 𝒜 x) 𝒞 (nhds 0) := by
              have h_final : 𝒝 (fun x => 𝒜 (𝒜 x) / 𝒠 (𝒜 x)) 𝒞 (nhds 0) := by
                have h_final : 𝒝 (fun x => 𝒜 x / 𝒠 x) 𝒞 (nhds 0) := by
                  suffices h_log_y : 𝒝 (fun y => 𝒜 (y^2) / y) 𝒞 (nhds 0) by
                    have := h_log_y.comp ( show 𝒝 ( fun x : ℝ => 𝒠 x ) 𝒞 𝒞 from 𝓆.mpr fun x => ⟨ x ^ 2, fun y hy => 𝓗 <| by nlinarith ⟩ );
                    exact this.congr' ( by filter_upwards [ 𝒡 0 ] with x hx using by rw [ 𝓅, 𝕴 hx.le ] );
                  suffices h_log_z : 𝒝 (fun z => 2 * z * 𝒜 (1 / z)) (𝓥 (fun y => 1 / y) 𝒞) (nhds 0) by
                    exact h_log_z.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
                  norm_num +zetaDelta at *;
                  exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := 𝒸.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
                exact h_final.comp ( 𝒨 );
              grind +splitImp;
            convert h_final.const_mul 8 using 2 <;> (try with_reducible_and_instances rfl) <;> norm_num [ Sscale ] ; ring;
          filter_upwards [ h_final.eventually ( gt_mem_nhds <| show 0 < 1 / 2 by norm_num ), 𝒡 1 ] with x hx₁ hx₂ using by rw [ div_le_iff₀ <| by positivity ] ; nlinarith [ 𝒤 hx₂, mul_div_cancel₀ ( 8 * Sscale x ) <| ne_of_gt <| 𝒤 hx₂ ] ;
        filter_upwards [ h_final, 𝒡 0 ] with x hx₁ hx₂ using 𝒰 ( by positivity ) ( by nlinarith [ 𝔾.mpr hx₁ ] );
      filter_upwards [ ‹∀ᶠ x in atTop, 1 + 𝓶 2 x ≤ 2 * 𝒜 x›, h_final, 𝒡 ( 𝒣 1 ) ] with x hx₁ hx₂ hx₃ using ⟨ hx₁, by linarith [ 𝓔 1, 𝒰 ( by positivity ) hx₃.le ] ⟩;
    filter_upwards [ h_final, 𝒡 1 ] with x hx₁ hx₂ using by nlinarith [ show 0 ≤ 1 + 𝓶 2 x from add_nonneg zero_le_one ( 𝕘 ( by norm_num ) ( by linarith ) ) ] ;
  filter_upwards [ h_sum_bound, h_final, h_exp_bound.eventually ( Filter.eventually_lt_atBot 0 ), 𝒡 1 ] with x hx₁ hx₂ hx₃ hx₄;
  refine le_trans hx₁ ?_;
  refine le_trans ?_ ( mul_le_mul_of_nonneg_left ( 𝓎.mpr <| show - ( c₀ + 1 ) * Sscale x ≥ 𝒜 ( 4 * 𝒜 x ^ 2 ) - ( 𝒜 x - 8 * Sscale x ) / t by linarith ) <| by positivity );
  convert mul_le_mul_of_nonneg_left hx₂ ( show 0 ≤ x * 𝒣 ( - ( 𝒜 x - 8 * Sscale x ) / t ) by positivity ) using 1 <;> (try with_reducible_and_instances rfl) ; ring;
  rw [ 𝖓, 𝔪 ( by exact mul_pos zero_lt_four ( sq_pos_of_pos ( 𝒤 hx₄ ) ) ) ] ; ring_nf;
  rw [ ← 𝓿 ] ; ring_nf
set_option maxHeartbeats 1600000 in
theorem low_fiber (η δ : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4) (_hδ : 0 < δ) :
    ∃ (Cfib : ℝ) (T : ℕ), 0 < Cfib ∧ 3 ≤ T ∧ ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      (T : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ δ * 𝒠 (𝒜 x) →
      (NregT x t : ℝ) ≤ 𝒣 (Cfib * ((𝒜 (t + 2)) ^ 2
            + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x))))
        * ∑ m ∈ (𝒥 1 ⌊x * 𝒣
              (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2)))⌋₊),
          (tauCount m : ℝ) ^ (Ht t) := by
  obtain ⟨Cfib, Q, hpos, hsq, hdvd, hom, hfiber, hprefix⟩ := canonical_compression_exists;
  refine' ⟨ Cfib, hprefix η hη |> Classical.choose |> Nat.max 3, hpos, _, _ ⟩;
  · exact le_max_left _ _;
  · obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, ∀ x ≥ X₀, 3 ≤ x ∧ 1 ≤ 𝒜 x ∧ 8 * Sscale x ≤ η * 𝒜 x := by
      have h_Sscale_log : 𝒝 (fun x : ℝ => Sscale x / 𝒜 x) 𝒞 (nhds 0) := by
        unfold Sscale;
        suffices h_log_y : 𝒝 (fun y : ℝ => 𝒜 y / 𝒠 y) 𝒞 (nhds 0) by
          convert h_log_y.comp ( 𝒨 ) using 2 <;> (try with_reducible_and_instances rfl) ; norm_num ; ring_nf;
          rw [ ← 𝕱 ] ; ring;
        suffices h_log_z : 𝒝 (fun z : ℝ => 2 * 𝒜 z / z) 𝒞 (nhds 0) by
          have := h_log_z.comp ( show 𝒝 ( fun y : ℝ => 𝒠 y ) 𝒞 ( 𝒞 ) by simpa only [ 𝓜 ] using tendsto_rpow_atTop ( by norm_num ) );
          refine this.congr' ( by filter_upwards [ 𝒡 0 ] with x hx using by rw [ 𝓅, 𝓚 hx.le ] ; ring );
        suffices h_log_w : 𝒝 (fun w : ℝ => -2 * w * 𝒜 w) (𝓥 (fun z => 1 / z) 𝒞) (nhds 0) by
          exact h_log_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
        norm_num;
        exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := 𝒸.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
      have := h_Sscale_log.eventually ( gt_mem_nhds <| show 0 < η / 8 by positivity );
      rw [ 𝒵 ] at this; rcases this with ⟨ X₀, hX₀ ⟩ ; exact ⟨ Max.max X₀ 3, fun x hx => ⟨ by linarith [ le_max_right X₀ 3 ], by rw [ 𝒯 ( by linarith [ le_max_right X₀ 3 ] ) ] ; exact 𝓊.le.trans ( by norm_num; linarith [ le_max_right X₀ 3 ] ), by have := hX₀ x ( le_trans ( le_max_left X₀ 3 ) hx ) ; rw [ div_lt_iff₀ ( 𝒤 <| by linarith [ le_max_right X₀ 3 ] ) ] at this; linarith ⟩ ⟩ ;
    filter_upwards [ 𝓌 X₀ ] with x hx t ht₁ ht₂;
    have h_log_Q_ge_Mt : ∀ n ∈ ((𝒥 1 ⌊x⌋₊).filter (fun n => SylowDivisor n ∧ omegaCount n = t ∧ ¬((n : ℝ) ≤ x * 𝒣 (-4 * Sscale x)) ∧ ¬(𝒣 (4 * Sscale x) < (n : ℝ) / (rad n : ℝ)))), 𝒜 (Q n) ≥ ((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2)) := by
      intro n hn
      have h_log_rad : 𝒜 (rad n) ≥ (1 - η) * 𝒜 x := by
        have h_log_rad : (n : ℝ) / (rad n : ℝ) ≤ 𝒣 (4 * Sscale x) := by
          grind;
        have h_log_rad : (rad n : ℝ) ≥ (n : ℝ) / 𝒣 (4 * Sscale x) := by
          rw [ ge_iff_le, div_le_iff₀ ] <;> norm_num at *;
          · rwa [ ← div_le_iff₀' ( 𝔙 fun p hp => 𝓉.mpr <| 𝓃 hp ) ];
          · positivity;
        have h_log_rad : 𝒜 (rad n) ≥ 𝒜 (n : ℝ) - 4 * Sscale x := by
          have h_log_rad : 𝒜 (rad n) ≥ 𝒜 (n / 𝒣 (4 * Sscale x)) := by
            exact 𝒰 ( div_pos ( 𝓉.mpr ( 𝒭.mp ( 𝒢.mp hn |>.1 ) |>.1 ) ) ( 𝓇 _ ) ) h_log_rad;
          rwa [ 𝓦 ( by norm_cast; linarith [ 𝒭.mp ( 𝒢.mp hn |>.1 ) ] ) ( by positivity ), 𝓔 ] at h_log_rad;
        have h_log_n : 𝒜 (n : ℝ) ≥ 𝒜 x - 4 * Sscale x := by
          have h_log_n : (n : ℝ) ≥ x * 𝒣 (-4 * Sscale x) := by
            grind;
          have h_log_n : 𝒜 (n : ℝ) ≥ 𝒜 (x * 𝒣 (-4 * Sscale x)) := by
            exact 𝒰 ( mul_pos ( by linarith [ hX₀ x hx ] ) ( 𝓇 _ ) ) h_log_n;
          rw [ 𝓀 ( by linarith [ hX₀ x hx ] ) ( by positivity ), 𝓔 ] at h_log_n ; linarith;
        linarith [ hX₀ x hx ]
      have h_log_Q : 𝒜 (Q n) ≥ (1 - η) / (2 * 𝒜 2) * 𝒜 (rad n) * 𝒜 t / t := by
        have := Classical.choose_spec ( hprefix η hη ) n ( by
          exact 𝒢.mp hn |>.2.1 ) ( by
          norm_num +zetaDelta at *;
          linarith );
        aesop;
      refine le_trans ?_ h_log_Q;
      convert mul_le_mul_of_nonneg_right h_log_rad ( show 0 ≤ ( 1 - η ) * 𝒜 t / ( 2 * t * 𝒜 2 ) by exact div_nonneg ( mul_nonneg ( sub_nonneg.2 <| by linarith ) <| 𝒧 <| ĩ.2 <| by linarith [ show t ≥ 1 by exact 𝓭.2 <| by rintro rfl; norm_num at ht₁ ] ) <| by positivity ) using 1 <;> (try with_reducible_and_instances rfl) ; ring;
      ring;
    have h_n_div_Q_le_floor : ∀ n ∈ ((𝒥 1 ⌊x⌋₊).filter (fun n => SylowDivisor n ∧ omegaCount n = t ∧ ¬((n : ℝ) ≤ x * 𝒣 (-4 * Sscale x)) ∧ ¬(𝒣 (4 * Sscale x) < (n : ℝ) / (rad n : ℝ)))), n / Q n ≤ ⌊x * 𝒣 (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2)))⌋₊ := by
      intro n hn
      have h_n_div_Q_le_floor : (n : ℝ) / Q n ≤ x * 𝒣 (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2))) := by
        have h_n_div_Q_le_floor : (n : ℝ) ≤ x := by
          exact le_trans ( 𝓲.mpr <| 𝒭.mp ( 𝒢.mp hn |>.1 ) |>.2 ) <| 𝓬 <| by linarith [ hX₀ x hx ] ;
        have h_n_div_Q_le_floor : (n : ℝ) / Q n ≤ x * 𝒣 (-𝒜 (Q n)) := by
          rw [ 𝓿, 𝔪 ( 𝓉.mpr <| 𝒦 <| by
            exact 𝒱 ( 𝒦 fun h => by simpa [ h ] using hsq n ) ) ];
          exact mul_le_mul_of_nonneg_right h_n_div_Q_le_floor <| inv_nonneg.2 <| 𝒻 _;
        exact h_n_div_Q_le_floor.trans ( mul_le_mul_of_nonneg_left ( 𝓎.mpr <| neg_le_neg <| h_log_Q_ge_Mt n hn ) <| by linarith [ hX₀ x hx ] );
      exact 𝕶 <| by simpa using h_n_div_Q_le_floor.trans' <| 𝖃 ..;
    have h_card_le_sum : (NregT x t : ℝ) ≤ ∑ m ∈ 𝒥 1 ⌊x * 𝒣 (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2)))⌋₊, (𝒳 (fun n => SylowDivisor n ∧ omegaCount n = t ∧ n / Q n = m) (𝒥 1 ⌊x⌋₊)).card := by
      refine' mod_cast le_trans _ ( 𝔩 );
      refine 𝔔 ?_;
      intro n hn; simp_all +decide ;
      refine' 𝔉 _ ( 𝒾 ( hdvd n hn.2.1 ( by linarith ) ) hn.1.1 );
      exact 𝒹 hn.1.1 ( hdvd n hn.2.1 ( by linarith ) );
    refine le_trans h_card_le_sum ?_;
    push_cast [ 𝓣 _ _ _ ];
    refine 𝓂 fun m _ => ?_
    convert hfiber x ( hX₀ x hx |>.1 ) t ( by norm_cast at *; linarith [ Nat.le_max_left 3 ( Classical.choose ( hprefix η hη ) ), Nat.le_max_right 3 ( Classical.choose ( hprefix η hη ) ) ] ) m using 1 <;> (try with_reducible_and_instances rfl) <;> first | rfl | ring
theorem low_Mt_ge (η δ κ : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4) (hδ : 0 < δ)
    (hκ : κ < (1 - η) ^ 2 / (4 * δ * 𝒜 2)) :
    ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      (3 : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ δ * 𝒠 (𝒜 x) →
      κ * Sscale x ≤ (1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * (t : ℝ) * 𝒜 2) := by
  set Lx := fun x : ℝ => 𝒜 x
  set Sx := fun x : ℝ => 𝒠 (Lx x) * 𝒜 (Lx x);
  have h_t_bound : ∀ᶠ x in 𝒞, ∀ t : ℕ, 3 ≤ (t : ℝ) → (t : ℝ) ≤ δ * 𝒠 (Lx x) →
      𝒜 t / t ≥ 𝒜 (δ * 𝒠 (Lx x)) / (δ * 𝒠 (Lx x)) := by
        have h_antitone : ∀ s t : ℝ, 𝒣 1 ≤ s → s ≤ t → 𝒜 s / s ≥ 𝒜 t / t := by
          intros s t hs ht
          have h_deriv_neg : ∀ s : ℝ, 𝒣 1 < s → deriv (fun s => 𝒜 s / s) s < 0 := by
            intro s hs; norm_num [ show s ≠ 0 by linarith [ 𝓇 1 ] ];
            exact div_neg_of_neg_of_pos ( by linarith [ 𝓔 1, 𝔍 ( by positivity ) hs ] ) ( sq_pos_of_pos ( by linarith [ 𝓇 1 ] ) );
          by_contra h_contra;
          have := exists_deriv_eq_slope ( f := fun s => 𝒜 s / s ) ( show s < t from ht.lt_of_ne ( by rintro rfl; linarith ) ) ; norm_num at *;
          exact absurd ( this ( by exact continuousOn_of_forall_continuousAt fun x hx => DifferentiableAt.continuousAt ( by exact DifferentiableAt.div ( 𝖇 ( by linarith [ hx.1, 𝓇 1 ] ) ) differentiableAt_id ( by linarith [ hx.1, 𝓇 1 ] ) ) ) ( by exact fun x hx => DifferentiableAt.differentiableWithinAt ( by exact DifferentiableAt.div ( 𝖇 ( by linarith [ hx.1, 𝓇 1 ] ) ) differentiableAt_id ( by linarith [ hx.1, 𝓇 1 ] ) ) ) ) ( by rintro ⟨ c, ⟨ hsc, hct ⟩, hcd ⟩ ; have := h_deriv_neg c ( by linarith ) ; rw [ hcd, div_lt_iff₀ ] at this <;> linarith );
        obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, ∀ x ≥ X₀, δ * 𝒠 (Lx x) ≥ 𝒣 1 := by
          have h_sqrt_log : 𝒝 (fun x => δ * 𝒠 (Lx x)) 𝒞 𝒞 := by
            exact 𝓁 hδ ( tendsto_sqrtlog_aux );
          exact 𝒵.mp ( h_sqrt_log.eventually_ge_atTop ( 𝒣 1 ) );
        filter_upwards [ 𝓌 X₀ ] with x hx t ht₁ ht₂ using h_antitone _ _ ( show 𝒣 1 ≤ ( t : ℝ ) by exact le_trans ( 𝓊.le ) ( by norm_num; linarith ) ) ht₂;
  have h_M_min : ∀ᶠ x in 𝒞, ∀ t : ℕ, 3 ≤ (t : ℝ) → (t : ℝ) ≤ δ * 𝒠 (Lx x) →
      (1 - η) ^ 2 * Lx x * 𝒜 t / (2 * t * 𝒜 2) ≥ (1 - η) ^ 2 * Lx x * 𝒜 (δ * 𝒠 (Lx x)) / (2 * δ * 𝒠 (Lx x) * 𝒜 2) := by
        filter_upwards [ h_t_bound, 𝒡 1 ] with x hx₁ hx₂;
        intro t ht₁ ht₂; specialize hx₁ t ht₁ ht₂; rw [ ge_iff_le ] at *; rw [ div_le_div_iff₀ ] at * <;> try positivity;
        · convert mul_le_mul_of_nonneg_left hx₁ ( show 0 ≤ ( 1 - η ) ^ 2 * Lx x * ( 2 * 𝒜 2 ) by exact mul_nonneg ( mul_nonneg ( sq_nonneg _ ) ( 𝒧 hx₂.le ) ) ( by positivity ) ) using 1 <;> (try with_reducible_and_instances rfl) <;> ring;
        · exact lt_of_lt_of_le ( by positivity ) ht₂;
        · exact mul_pos ( mul_pos ( mul_pos two_pos hδ ) ( 𝒬.mpr ( 𝒤 hx₂ ) ) ) ( 𝒤 one_lt_two );
  have h_M_min_div_S : 𝒝 (fun x => (1 - η) ^ 2 * Lx x * 𝒜 (δ * 𝒠 (Lx x)) / (2 * δ * 𝒠 (Lx x) * 𝒜 2) / Sx x) 𝒞 (nhds ((1 - η) ^ 2 / (4 * δ * 𝒜 2))) := by
    suffices h_simplify : 𝒝 (fun x => (1 - η) ^ 2 * 𝒜 (δ * 𝒠 (Lx x)) / (2 * δ * 𝒜 2 * 𝒜 (Lx x))) 𝒞 (nhds ((1 - η) ^ 2 / (4 * δ * 𝒜 2))) by
      refine h_simplify.congr' ?_;
      filter_upwards [ 𝒡 1, 𝒡 ( 𝒣 1 ) ] with x hx₁ hx₂;
      rw [ div_div, div_eq_div_iff ] <;> ring_nf!;
      · rw [ 𝕴 ( 𝒧 hx₁.le ) ] ; ring;
      · exact mul_ne_zero ( mul_ne_zero ( mul_ne_zero hδ.ne' ( by positivity ) ) ( ne_of_gt ( 𝒤 ( show 1 < 𝒜 x from by rw [ 𝓈 ] <;> linarith [ 𝒷 1 ] ) ) ) ) two_ne_zero;
      · exact mul_ne_zero ( mul_ne_zero ( mul_ne_zero ( mul_ne_zero hδ.ne' ( pow_ne_zero 2 ( Real.sqrt_ne_zero'.mpr ( 𝒤 hx₁ ) ) ) ) ( by positivity ) ) ( ne_of_gt ( 𝒤 ( show 1 < 𝒜 x from by rw [ 𝓈 ] <;> linarith [ 𝒷 1 ] ) ) ) ) two_ne_zero;
    suffices h_simplify' : 𝒝 (fun x => (𝒜 δ + (1 / 2) * 𝒜 (Lx x)) / 𝒜 (Lx x)) 𝒞 (nhds (1 / 2)) by
      convert h_simplify'.const_mul ( ( 1 - η ) ^ 2 / ( 2 * δ * 𝒜 2 ) ) |> 𝔚 _ using 2 <;> (try with_reducible_and_instances rfl) <;> norm_num;
      · ring;
      · filter_upwards [ 𝒡 1 ] with x hx using by rw [ 𝓀 ( by positivity ) ( by exact ne_of_gt ( 𝒬.mpr ( 𝒤 hx ) ) ), 𝓚 ( 𝒧 hx.le ) ] ; ring;
    ring_nf;
    exact le_trans ( 𝒿 ( tendsto_const_nhds.mul ( tendsto_inv_atTop_zero.comp ( tendsto_loglog_aux ) ) ) ( 𝔚 ( by filter_upwards [ 𝒡 1, 𝒡 ( 𝒣 1 ) ] with x hx₁ hx₂ using by rw [ mul_inv_cancel₀ ( ne_of_gt ( 𝒤 ( show 1 < 𝒜 x from by rw [ 𝓈 ] <;> linarith [ 𝒷 1 ] ) ) ) ] ) tendsto_const_nhds ) ) ( by norm_num );
  filter_upwards [ h_M_min_div_S.eventually ( lt_mem_nhds hκ ), h_M_min, 𝒡 ( 𝒣 1 ), 𝒡 1 ] with x hx₁ hx₂ hx₃ hx₄;
  intro t ht₁ ht₂; rw [ lt_div_iff₀ ] at hx₁;
  · exact le_trans hx₁.le ( hx₂ t ht₁ ht₂ );
  · exact mul_pos ( 𝒬.mpr ( 𝒤 hx₄ ) ) ( 𝒤 ( show 1 < 𝒜 x from by rw [ 𝓈 ] <;> linarith [ 𝒷 1 ] ) )
theorem low_EP_small (δ ρ Cfib : ℝ) (hδ : 0 < δ) (hρ : 0 < ρ) (hCfib : 0 ≤ Cfib) :
    ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      (t : ℝ) ≤ δ * 𝒠 (𝒜 x) →
      Cfib * ((𝒜 (t + 2)) ^ 2 + 𝒜 (t + 2) * 𝒜 (𝒜 (3 * x)))
        + (((⌈(2 : ℝ) ^ (Ht t)⌉₊ - 1 : ℕ) : ℝ)) * 𝒜 (1 + 𝒜 x)
        ≤ ρ * Sscale x := by
  have h_U_le_rho_S : ∀ᶠ x in 𝒞, Cfib * ((𝒜 (δ * 𝒠 (𝒜 x) + 2)) ^ 2 + 𝒜 (δ * 𝒠 (𝒜 x) + 2) * 𝒜 (𝒜 (3 * x))) + 16 * 𝒠 (δ * 𝒠 (𝒜 x) + 2) * 𝒜 (1 + 𝒜 x) ≤ ρ * Sscale x := by
    suffices h_lim : 𝒝 (fun x : ℝ => (Cfib * ((𝒜 (δ * 𝒠 (𝒜 x) + 2)) ^ 2 + 𝒜 (δ * 𝒠 (𝒜 x) + 2) * 𝒜 (𝒜 (3 * x))) + 16 * 𝒠 (δ * 𝒠 (𝒜 x) + 2) * 𝒜 (1 + 𝒜 x)) / Sscale x) 𝒞 (nhds 0) by
      filter_upwards [ h_lim.eventually ( gt_mem_nhds <| show 0 < ρ by positivity ), 𝒡 3 ] with x hx₁ hx₂;
      rw [ div_lt_iff₀ ] at hx₁ <;> norm_num [ Sscale ] at *;
      · linarith;
      · exact mul_pos ( 𝒬.mpr ( 𝒤 ( by linarith ) ) ) ( 𝒤 ( show 1 < 𝒜 x from by rw [ 𝓈 ( by linarith ) ] ; exact 𝓊.trans_le ( by norm_num; linarith ) ) );
    have h_lim : 𝒝 (fun x : ℝ => (𝒜 (δ * 𝒠 (𝒜 x) + 2)) ^ 2 / Sscale x) 𝒞 (nhds 0) ∧ 𝒝 (fun x : ℝ => (𝒜 (δ * 𝒠 (𝒜 x) + 2)) * 𝒜 (𝒜 (3 * x)) / Sscale x) 𝒞 (nhds 0) ∧ 𝒝 (fun x : ℝ => 𝒠 (δ * 𝒠 (𝒜 x) + 2) * 𝒜 (1 + 𝒜 x) / Sscale x) 𝒞 (nhds 0) := by
      refine' ⟨ _, _, _ ⟩;
      · 
        have h_log : 𝒝 (fun x : ℝ => 𝒜 (δ * 𝒠 (𝒜 x) + 2) / 𝒜 (𝒜 x)) 𝒞 (nhds (1 / 2)) := by
          suffices h_log_split : 𝒝 (fun x : ℝ => (𝒜 (𝒠 (𝒜 x)) + 𝒜 (δ + 2 / 𝒠 (𝒜 x))) / 𝒜 (𝒜 x)) 𝒞 (nhds (1 / 2)) by
            refine h_log_split.congr' ?_;
            filter_upwards [ 𝒡 1 ] with x hx using by rw [ ← 𝓀 ( by exact ne_of_gt <| 𝒬.mpr <| 𝒤 hx ) ( by positivity ), mul_add, mul_div_cancel₀ _ <| ne_of_gt <| 𝒬.mpr <| 𝒤 hx ] ; ring_nf;
          rw [ 𝖑 ( by filter_upwards [ 𝒡 1 ] with x hx using by rw [ 𝓚 ( 𝒧 hx.le ) ] ) ] ; ring_nf ; norm_num;
          exact le_trans ( 𝒿 ( tendsto_const_nhds.congr' ( by filter_upwards [ 𝒡 1, 𝒡 ( 𝒣 1 ) ] with x hx₁ hx₂ using by rw [ mul_inv_cancel₀ ( ne_of_gt ( 𝒤 ( show 1 < 𝒜 x from by rw [ 𝓈 ] <;> linarith ) ) ) ] ) ) ( 𝓛 ( 𝓢 ( tendsto_const_nhds.add ( 𝓛 ( tendsto_inv_atTop_zero.comp ( tendsto_sqrtlog_aux ) ) tendsto_const_nhds ) ) <| by positivity ) <| tendsto_inv_atTop_zero.comp <| 𝒨.comp <| 𝒨 ) ) <| by norm_num;
        have h_rewrite : 𝒝 (fun x : ℝ => (𝒜 (δ * 𝒠 (𝒜 x) + 2) / 𝒜 (𝒜 x)) ^ 2 * (𝒜 (𝒜 x) / 𝒠 (𝒜 x))) 𝒞 (nhds 0) := by
          have h_rewrite : 𝒝 (fun x : ℝ => (𝒜 (𝒜 x) / 𝒠 (𝒜 x))) 𝒞 (nhds 0) := by
            suffices h_log_y : 𝒝 (fun y : ℝ => 𝒜 y / 𝒠 y) 𝒞 (nhds 0) by
              exact h_log_y.comp ( 𝒨 );
            suffices h_log_z : 𝒝 (fun z : ℝ => 2 * 𝒜 z / z) 𝒞 (nhds 0) by
              have := h_log_z.comp ( show 𝒝 ( fun y : ℝ => 𝒠 y ) 𝒞 𝒞 from 𝓆.mpr fun x => ⟨ x ^ 2, fun y hy => 𝓗 <| by nlinarith ⟩ );
              refine this.congr' ( by filter_upwards [ 𝒡 0 ] with x hx using by rw [ 𝓅, 𝓚 hx.le ] ; ring );
            suffices h_log_w : 𝒝 (fun w : ℝ => -2 * w * 𝒜 w) (𝓥 (fun z => 1 / z) 𝒞) (nhds 0) by
              exact h_log_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
            norm_num;
            exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := 𝒸.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
          simpa using 𝓛 ( h_log.pow 2 ) h_rewrite;
        convert h_rewrite using 2 <;> (try with_reducible_and_instances rfl) ; norm_num [ Sscale ] ; ring_nf;
        grind;
      · 
        have h_log_approx : 𝒝 (fun x : ℝ => 𝒜 (δ * 𝒠 (𝒜 x) + 2) / 𝒜 (𝒜 x)) 𝒞 (nhds (1 / 2)) ∧ 𝒝 (fun x : ℝ => 𝒜 (𝒜 (3 * x)) / 𝒜 (𝒜 x)) 𝒞 (nhds 1) := by
          constructor;
          · 
            suffices h_log_split : 𝒝 (fun x : ℝ => (𝒜 (𝒠 (𝒜 x)) + 𝒜 (δ + 2 / 𝒠 (𝒜 x))) / 𝒜 (𝒜 x)) 𝒞 (nhds (1 / 2)) by
              refine h_log_split.congr' ?_;
              filter_upwards [ 𝒡 1 ] with x hx using by rw [ ← 𝓀 ( by exact ne_of_gt <| 𝒬.mpr <| 𝒤 hx ) ( by positivity ), mul_add, mul_div_cancel₀ _ <| ne_of_gt <| 𝒬.mpr <| 𝒤 hx ] ; ring_nf;
            rw [ 𝖑 ( by filter_upwards [ 𝒡 1 ] with x hx using by rw [ 𝓚 ( 𝒧 hx.le ) ] ) ] ; ring_nf ; norm_num;
            exact le_trans ( 𝒿 ( tendsto_const_nhds.congr' ( by filter_upwards [ 𝒡 1, 𝒡 ( 𝒣 1 ) ] with x hx₁ hx₂ using by rw [ mul_inv_cancel₀ ( ne_of_gt ( 𝒤 ( show 1 < 𝒜 x from by rw [ 𝓈 ] <;> linarith ) ) ) ] ) ) ( 𝓛 ( 𝓢 ( tendsto_const_nhds.add ( 𝓛 ( tendsto_inv_atTop_zero.comp ( tendsto_sqrtlog_aux ) ) tendsto_const_nhds ) ) <| by positivity ) <| tendsto_inv_atTop_zero.comp <| 𝒨.comp <| 𝒨 ) ) <| by norm_num;
          · 
            suffices h_log_simplified : 𝒝 (fun x : ℝ => 𝒜 (𝒜 3 + 𝒜 x) / 𝒜 (𝒜 x)) 𝒞 (nhds 1) by
              refine h_log_simplified.congr' ( by filter_upwards [ 𝒡 0 ] with x hx using by rw [ 𝓀 ( by positivity ) ( by positivity ) ] );
            suffices h_log_simplified : 𝒝 (fun x : ℝ => (𝒜 (𝒜 x) + 𝒜 (1 + 𝒜 3 / 𝒜 x)) / 𝒜 (𝒜 x)) 𝒞 (nhds 1) by
              refine h_log_simplified.congr' ( by filter_upwards [ 𝒡 1 ] with x hx using by rw [ one_add_div ( ne_of_gt <| 𝒤 hx ), 𝓦 ( by linarith [ 𝒤 hx, 𝒤 ( show ( 3 : ℝ ) > 1 by norm_num ) ] ) ( by linarith [ 𝒤 hx, 𝒤 ( show ( 3 : ℝ ) > 1 by norm_num ) ] ) ] ; ring_nf );
            ring_nf;
            exact le_trans ( 𝒿 ( tendsto_const_nhds.congr' <| by filter_upwards [ 𝒡 1, 𝒡 ( 𝒣 1 ) ] with x hx₁ hx₂ using by rw [ mul_inv_cancel₀ <| ne_of_gt <| 𝒤 <| show 1 < 𝒜 x from by rw [ 𝓈 <| by positivity ] ; linarith ] ) <| 𝓛 ( 𝓢 ( tendsto_const_nhds.add <| tendsto_const_nhds.mul <| tendsto_inv_atTop_zero.comp <| 𝒨 ) <| by positivity ) <| tendsto_inv_atTop_zero.comp <| 𝒨.comp <| 𝒨 ) <| by norm_num;
        have h_log_log_sqrt : 𝒝 (fun x : ℝ => 𝒜 (𝒜 x) / 𝒠 (𝒜 x)) 𝒞 (nhds 0) := by
          suffices h_log_y : 𝒝 (fun y : ℝ => 𝒜 y / 𝒠 y) 𝒞 (nhds 0) by
            exact h_log_y.comp ( 𝒨 );
          suffices h_log_z : 𝒝 (fun z : ℝ => 2 * 𝒜 z / z) 𝒞 (nhds 0) by
            have := h_log_z.comp ( show 𝒝 ( fun y : ℝ => 𝒠 y ) 𝒞 𝒞 from 𝓆.mpr fun x => ⟨ x ^ 2, fun y hy => 𝓗 <| by nlinarith ⟩ );
            refine this.congr' ( by filter_upwards [ 𝒡 0 ] with x hx using by rw [ 𝓅, 𝓚 hx.le ] ; ring );
          suffices h_log_w : 𝒝 (fun w : ℝ => -2 * w * 𝒜 w) (𝓥 (fun z => 1 / z) 𝒞) (nhds 0) by
            exact h_log_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
          norm_num;
          exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := 𝒸.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
        convert h_log_approx.1.mul ( h_log_approx.2.mul h_log_log_sqrt ) using 2 <;> (try with_reducible_and_instances rfl) <;> norm_num [ Sscale ] ; ring_nf;
        grind;
      · 
        suffices h_simplify : 𝒝 (fun x : ℝ => 𝒠 (δ * 𝒠 (𝒜 x) + 2) / 𝒠 (𝒜 x)) 𝒞 (nhds 0) by
          convert h_simplify.mul ( show 𝒝 ( fun x : ℝ => 𝒜 ( 1 + 𝒜 x ) / 𝒜 ( 𝒜 x ) ) 𝒞 ( nhds 1 ) from ?_ ) using 2 <;> (try with_reducible_and_instances rfl) <;> norm_num [ Sscale ] ; ring;
          suffices h_log : 𝒝 (fun x : ℝ => (𝒜 (𝒜 x) + 𝒜 (1 + 1 / 𝒜 x)) / 𝒜 (𝒜 x)) 𝒞 (nhds 1) by
            refine h_log.congr' ( by filter_upwards [ 𝒡 1 ] with x hx using by rw [ one_add_div ( ne_of_gt <| 𝒤 hx ), 𝓦 ( by linarith [ 𝒤 hx ] ) ( by linarith [ 𝒤 hx ] ) ] ; ring_nf );
          ring_nf;
          exact le_trans ( 𝒿 ( tendsto_const_nhds.congr' ( by filter_upwards [ 𝒡 1, 𝒡 ( 𝒣 1 ) ] with x hx₁ hx₂ using by rw [ mul_inv_cancel₀ ( ne_of_gt ( 𝒤 ( show 1 < 𝒜 x from by rw [ 𝓈 ] <;> linarith ) ) ) ] ) ) ( 𝓛 ( 𝓢 ( tendsto_const_nhds.add ( tendsto_inv_atTop_zero.comp ( 𝒨 ) ) ) ( by norm_num ) ) ( tendsto_inv_atTop_zero.comp ( tendsto_loglog_aux ) ) ) ) ( by norm_num );
        suffices h_simplify : 𝒝 (fun x : ℝ => 𝒠 (δ / 𝒠 (𝒜 x) + 2 / 𝒜 x)) 𝒞 (nhds 0) by
          refine h_simplify.congr' ?_;
          filter_upwards [ 𝒡 1 ] with x hx;
          rw [ ← Ĭ ( by positivity ) ] ; ring_nf;
          rw [ ← 𝕱 ] ; ring_nf;
        exact le_trans ( Ĵ <| 𝒿 ( tendsto_const_nhds.div_atTop <| 𝓆.mpr fun x => ⟨ 𝒣 ( x ^ 2 ), fun y hy => 𝓗 <| by simpa using 𝒰 ( by positivity ) hy ⟩ ) <| tendsto_const_nhds.div_atTop <| 𝒨 ) <| by norm_num;
    convert 𝒿 ( 𝒿 ( h_lim.1.const_mul Cfib ) ( h_lim.2.1.const_mul Cfib ) ) ( h_lim.2.2.const_mul 16 ) using 2 <;> (try with_reducible_and_instances rfl) <;> ring;
  filter_upwards [ h_U_le_rho_S, 𝒡 1 ] with x hx₁ hx₂;
  intro t ht; refine le_trans ?_ hx₁; gcongr;
  · exact 𝒧 ( by linarith );
  · exact 𝒧 ( by rw [ 𝒯 ( by positivity ) ] ; exact 𝓊.le.trans ( by norm_num; linarith ) );
  · exact 𝒧 ( by linarith [ 𝒧 hx₂.le ] );
  · refine' le_trans _ ( mul_le_mul_of_nonneg_left ( 𝕏 <| show ( δ * 𝒠 ( 𝒜 x ) + 2 ) ≥ ( t + 2 ) by nlinarith [ 𝒲 ( 𝒜 x ) ] ) <| by positivity );
    rw [ Ľ ] <;> norm_num;
    exact le_trans ( 𝕁 ( by positivity ) |> le_of_lt ) ( by linarith [ pow_Ht_le t ] )
theorem low_noncritical_bound (η δ : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4) (hδ : 0 < δ)
    (hlow : (1 - η) ^ 2 / (4 * δ * 𝒜 2) > c₀ + 1) :
    ∃ T : ℕ, 3 ≤ T ∧ ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      (T : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ δ * 𝒠 (𝒜 x) →
      (NregT x t : ℝ) ≤ x * 𝒣 (-(c₀ + 1) * Sscale x) := by
  obtain ⟨Cfib, T, hCfib, hT3, hlf⟩ := low_fiber η δ hη hη4 hδ;
  set κ := ((1 - η)^2 / (4 * δ * 𝒜 2) + (c₀ + 1)) / 2;
  set ρ := κ - (c₀ + 1);
  have hκ : c₀ + 1 < κ ∧ κ < (1 - η)^2 / (4 * δ * 𝒜 2) := by
    grind;
  have hρ : 0 < ρ := by
    exact sub_pos_of_lt hκ.1;
  refine' ⟨ T, hT3, _ ⟩;
  filter_upwards [ hlf, low_Mt_ge η δ κ hη hη4 hδ ( by linarith ), low_EP_small δ ρ Cfib hδ hρ hCfib.le, 𝒡 ( 𝒣 1 ), 𝒡 16 ] with x hx₁ hx₂ hx₃ hx₄ hx₅;
  intro t ht₁ ht₂
  have hM_t : (1 - η)^2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2) ≤ 𝒜 x := by
    have hM_t : (1 - η)^2 * 𝒜 t / (2 * t * 𝒜 2) ≤ 1 := by
      have hM_t : 𝒜 t / t ≤ 𝒜 3 / 3 := by
        rw [ div_le_div_iff₀ ] <;> norm_num;
        · norm_num +zetaDelta at *;
          rw [ mul_comm, ← 𝔵, mul_comm, ← 𝔵, 𝔅 ] <;> norm_cast <;> try positivity;
          · exact Ħ ( by norm_num ) ( fun k hk ih => by norm_num [ 𝕖 ] at * ; nlinarith ) t ( show t ≥ 3 by linarith );
          · exact pow_pos ( by linarith ) _;
          · lia;
        · exact 𝓉.mp ( lt_of_lt_of_le ( by positivity ) ht₁ );
      have hM_t : (1 - η)^2 * (𝒜 3 / 3) / (2 * 𝒜 2) ≤ 1 := by
        rw [ div_le_iff₀ ( by positivity ) ];
        have := 𝔋 ; norm_num at * ; nlinarith [ 𝓫 zero_lt_two, 𝓫 zero_lt_three, 𝒤 one_lt_two, 𝔍 ( by norm_num ) ( by norm_num : ( 3 : ℝ ) > 2 ) ];
      convert le_trans _ hM_t using 1 <;> (try with_reducible_and_instances rfl);
      convert mul_le_mul_of_nonneg_left ‹𝒜 t / t ≤ 𝒜 3 / 3› ( show 0 ≤ ( 1 - η ) ^ 2 / ( 2 * 𝒜 2 ) by positivity ) using 1 <;> (try with_reducible_and_instances rfl) <;> ring;
    convert mul_le_mul_of_nonneg_left hM_t ( 𝒧 ( show x ≥ 1 by linarith ) ) using 1 <;> (try with_reducible_and_instances rfl) <;> ring;
  have hX_ge_one : 1 ≤ x * 𝒣 (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2))) := by
    rw [ ← 𝔅 ( by positivity ) ( by positivity ), 𝓀 ( by positivity ) ( by positivity ), 𝓔 ] ; norm_num ; linarith [ 𝓔 1, 𝔍 ( by positivity ) hx₄ ];
  have h_sum_bound : ∑ m ∈ 𝒥 1 ⌊x * 𝒣 (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2)))⌋₊, (tauCount m : ℝ) ^ (Ht t) ≤ x * 𝒣 (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2))) * 𝒣 (((⌈(2 : ℝ) ^ (Ht t)⌉₊ - 1 : ℕ) : ℝ) * 𝒜 (1 + 𝒜 x)) := by
    have h_sum_bound : ∑ m ∈ 𝒥 1 ⌊x * 𝒣 (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2)))⌋₊, (tauCount m : ℝ) ^ (Ht t) ≤ ∑ m ∈ 𝒥 1 ⌊x * 𝒣 (-((1 - η) ^ 2 * 𝒜 x * 𝒜 t / (2 * t * 𝒜 2)))⌋₊, (dk ⌈(2 : ℝ) ^ (Ht t)⌉₊ m : ℝ) := by
      refine 𝓂 fun i hi => ?_
      convert local_moment ( Ht t ) 1 ( by norm_num ) i ( by linarith [ 𝒭.mp hi ] ) using 1 <;> (try with_reducible_and_instances rfl) ; norm_num;
      norm_num;
    refine le_trans h_sum_bound ?_;
    refine le_trans ( dk_sum_le _ ?_ _ ?_ ) ?_;
    · linarith;
    · exact 𝕷.mpr ( by positivity );
    · gcongr;
      rw [ ← 𝔁, 𝓩 ( by linarith [ 𝒧 hX_ge_one ] ) ] ; norm_num;
      rw [ mul_comm ] ; gcongr;
      · exact sub_nonneg_of_le ( mod_cast 𝓭.mpr <| 𝒱 <| 𝕷.mpr <| by positivity );
      · exact add_pos_of_pos_of_nonneg zero_lt_one ( 𝒧 hX_ge_one );
      · exact mul_le_of_le_one_right ( by linarith ) ( 𝔾.mpr ( neg_nonpos.mpr ( div_nonneg ( mul_nonneg ( mul_nonneg ( sq_nonneg _ ) ( 𝒧 ( by linarith ) ) ) ( 𝒧 ( by norm_cast; linarith [ show t ≥ 1 by exact 𝓭.mpr ( by rintro rfl; norm_num at ht₁; linarith ) ] ) ) ) ( mul_nonneg ( mul_nonneg zero_le_two ( 𝒻 _ ) ) ( 𝒧 ( by norm_num ) ) ) ) ) );
  refine le_trans ( hx₁ t ht₁ ht₂ ) ?_;
  refine le_trans ( mul_le_mul_of_nonneg_left h_sum_bound <| 𝔜 _ ) ?_;
  convert mul_le_mul_of_nonneg_left ( 𝓎.mpr ( show Cfib * ( 𝒜 ( t + 2 ) ^ 2 + 𝒜 ( t + 2 ) * 𝒜 ( 𝒜 ( 3 * x ) ) ) + ( ⌈ ( 2 : ℝ ) ^ Ht t⌉₊ - 1 : ℕ ) * 𝒜 ( 1 + 𝒜 x ) - ( ( 1 - η ) ^ 2 * 𝒜 x * 𝒜 t / ( 2 * t * 𝒜 2 ) ) ≤ - ( c₀ + 1 ) * Sscale x from ?_ ) ) ( show 0 ≤ x by positivity ) using 1 <;> (try with_reducible_and_instances rfl);
  · norm_num [ 𝔀, 𝖓, 𝓿 ] ; ring;
  · linarith [ hx₃ t ht₂, hx₂ t ( by linarith [ show ( T : ℝ ) ≥ 3 by norm_cast ] ) ht₂ ]
theorem Nreg_uniform (η δ C ζ : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (hδ : 0 < δ) (hδC : δ ≤ C) (hζ : 0 < ζ)
    (hlowineq : (1 - η) ^ 2 / (4 * δ * 𝒜 2) > c₀ + 1) :
    ∀ᶠ x : ℝ in 𝒞, ∀ t : ℕ,
      (2 : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ C * 𝒠 (𝒜 x) →
      (NregT x t : ℝ) ≤ x * 𝒣 (-((1 - η) * c₀ - ζ) * Sscale x) := by
  have hlog2 : 0 < 𝒜 2 := 𝒤 one_lt_two
  have hc0 : 0 < c₀ := by
    have : 0 < 𝒠 (𝒜 2) := 𝒬.mpr hlog2
    unfold c₀; positivity
  have hle : (1 - η) * c₀ - ζ ≤ c₀ + 1 := by nlinarith [hc0, hη, hζ]
  obtain ⟨T, hT3, hlow⟩ := low_noncritical_bound η δ hη hη4 hδ hlowineq
  have hsmall : ∀ᶠ x : ℝ in 𝒞, ∀ t ∈ 𝔯 2 T,
      (NregT x t : ℝ) ≤ x * 𝒣 (-(c₀ + 1) * Sscale x) :=
    (Finset.eventually_all (𝔯 2 T)).2 (fun t ht => small_t_bound t (𝓏.mp ht).1)
  filter_upwards [hsmall, hlow, critical_per_t_bound η δ C ζ hη hη4 hδ hδC hζ, 𝓌 (𝒣 1)] with x hs hl hcrit hxe t h2 hC
  have hxpos : (0 : ℝ) ≤ x := le_trans (𝓇 1).le hxe
  have hLge1 : 1 ≤ 𝒜 x := by
    rw [𝒯 (lt_of_lt_of_le (𝓇 1) hxe)]; simpa using hxe
  have hSnonneg : 0 ≤ Sscale x := by
    unfold Sscale
    exact mul_nonneg (𝒲 _) (𝒧 hLge1)
  have hdown : ∀ b : ℝ, (NregT x t : ℝ) ≤ x * 𝒣 (-(c₀ + 1) * Sscale x) →
      (NregT x t : ℝ) ≤ x * 𝒣 (-((1 - η) * c₀ - ζ) * Sscale x) := by
    intro _ hb
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hxpos)
    exact 𝓎.mpr (by nlinarith [hle, hSnonneg])
  by_cases htT : t < T
  · exact hdown 0 (hs t (𝓏.mpr ⟨by exact_mod_cast h2, htT⟩))
  · push_neg at htT
    by_cases htδ : (t : ℝ) ≤ δ * 𝒠 (𝒜 x)
    · exact hdown 0 (hl t (by exact_mod_cast htT) htδ)
    · push_neg at htδ
      exact hcrit t (le_of_lt htδ) hC
theorem Sscale_div_log_tendsto :
    𝒝 (fun x : ℝ => Sscale x / 𝒜 x) 𝒞 (nhds 0) := by
  unfold Sscale
  suffices h_log_y : 𝒝 (fun y : ℝ => 𝒜 y / 𝒠 y) 𝒞 (nhds 0) by
    have hcomp := h_log_y.comp 𝒨
    refine hcomp.congr' ?_
    filter_upwards [𝒡 1] with x hx
    have hs : 0 < 𝒠 (𝒜 x) := 𝒬.mpr (𝒤 hx)
    have hL : 𝒠 (𝒜 x) * 𝒠 (𝒜 x) = 𝒜 x := 𝓖 (𝒤 hx).le
    rw [𝓅, div_eq_div_iff hs.ne' (𝒤 hx).ne']
    linear_combination (-𝒜 (𝒜 x)) * hL
  suffices h_log_z : 𝒝 (fun z : ℝ => 2 * 𝒜 z / z) 𝒞 (nhds 0) by
    have := h_log_z.comp ( show 𝒝 ( fun y : ℝ => 𝒠 y ) 𝒞 ( 𝒞 ) by simpa only [ 𝓜 ] using tendsto_rpow_atTop ( by norm_num ) );
    refine this.congr' ( by filter_upwards [ 𝒡 0 ] with x hx using by rw [ 𝓅, 𝓚 hx.le ] ; ring );
  suffices h_log_w : 𝒝 (fun w : ℝ => -2 * w * 𝒜 w) (𝓥 (fun z => 1 / z) 𝒞) (nhds 0) by
    exact h_log_w.congr ( by simp +contextual [ div_eq_mul_inv, mul_assoc, mul_comm ] );
  norm_num;
  exact tendsto_nhdsWithin_of_tendsto_nhds ( by have := 𝒸.tendsto 0; simpa [ mul_assoc ] using this.neg.const_mul 2 );
theorem log_sub_smul_Sscale_atTop (d : ℝ) :
    𝒝 (fun x : ℝ => 𝒜 x - d * Sscale x) 𝒞 𝒞 := by
  have hev : ∀ᶠ x : ℝ in 𝒞, (1 / 2) * 𝒜 x ≤ 𝒜 x - d * Sscale x := by
    have h1 : ∀ᶠ x : ℝ in 𝒞, |d| * (Sscale x / 𝒜 x) < 2⁻¹ :=
      (Sscale_div_log_tendsto.const_mul |d|).eventually
        (by simpa using gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [h1, 𝒡 1, 𝓌 (𝒣 1)]
      with x hx hx1 hxe
    have hlogpos : 0 < 𝒜 x := 𝒤 hx1
    have hLge1 : 1 ≤ 𝒜 x := by
      rw [𝒯 (by positivity)]; simpa using hxe
    have hSnn : 0 ≤ Sscale x := by
      unfold Sscale; exact mul_nonneg (𝒲 _) (𝒧 hLge1)
    have hkey : |d| * Sscale x < (1 / 2) * 𝒜 x := by
      have h2 := mul_lt_mul_of_pos_right hx hlogpos
      rw [mul_assoc, div_mul_cancel₀ _ hlogpos.ne'] at h2
      linarith [h2]
    have hdd : d * Sscale x ≤ |d| * Sscale x := by
      have := le_abs_self (d * Sscale x)
      rwa [abs_mul, abs_of_nonneg hSnn] at this
    linarith [hkey, hdd]
  exact 𝖁 atTop hev
    (𝓁 (show (0:ℝ) < 1/2 by norm_num) 𝒨)
theorem x_mul_exp_neg_Sscale_atTop (d : ℝ) :
    𝒝 (fun x : ℝ => x * 𝒣 (-d * Sscale x)) 𝒞 𝒞 := by
  have hcomp := 𝕞.comp (log_sub_smul_Sscale_atTop d)
  refine hcomp.congr' ?_
  filter_upwards [𝒡 0] with x hx
  rw [𝓅, 𝖓, 𝔪 hx, neg_mul, 𝓿]; ring
theorem id_mul_exp_neg_atTop (b : ℝ) (hb : 0 < b) :
    𝒝 (fun y : ℝ => y * 𝒣 (-b * y)) 𝒞 (nhds 0) := by
  have h := 𝕛 1
  have hs : 𝒝 (fun y : ℝ => b * y) 𝒞 𝒞 := 𝓁 hb tendsto_id
  have h2 := (h.comp hs).const_mul (1 / b)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [𝒡 0] with y hy
  simp only [𝓅, pow_one]
  field_simp
theorem exp_neg_mul_atTop (b : ℝ) (hb : 0 < b) :
    𝒝 (fun y : ℝ => 𝒣 (-b * y)) 𝒞 (nhds 0) := by
  have h : 𝒝 (fun y : ℝ => b * y) 𝒞 𝒞 := 𝓁 hb tendsto_id
  have hbig : 𝒝 (fun y : ℝ => -b * y) 𝒞 𝖉 := by
    have := Filter.tendsto_neg_atTop_atBot.comp h
    refine this.congr ?_; intro y; simp [Ė, neg_mul]
  have := Real.tendsto_exp_atBot.comp hbig
  refine this.congr ?_; intro y; simp [Ė]
theorem poly_mul_exp_neg_Sscale_zero (a b : ℝ) (hb : 0 < b) :
    𝒝 (fun x : ℝ => (a * 𝒠 (𝒜 x) + 2) * 𝒣 (-b * Sscale x))
      𝒞 (nhds 0) := by
  have hy : 𝒝 (fun y : ℝ => (|a| * y + 2) * 𝒣 (-b * y)) 𝒞 (nhds 0) := by
    have h1 : 𝒝 (fun y : ℝ => |a| * (y * 𝒣 (-b * y))) 𝒞 (nhds 0) := by
      simpa using (id_mul_exp_neg_atTop b hb).const_mul |a|
    have h2 : 𝒝 (fun y : ℝ => (2 : ℝ) * 𝒣 (-b * y)) 𝒞 (nhds 0) := by
      simpa using (exp_neg_mul_atTop b hb).const_mul 2
    have hsum : 𝒝 (fun y : ℝ => |a| * (y * 𝒣 (-b * y)) + 2 * 𝒣 (-b * y))
        𝒞 (nhds 0) := by simpa using h1.add h2
    refine hsum.congr' ?_
    filter_upwards with y using by ring
  have hsqrt : 𝒝 (fun x : ℝ => 𝒠 (𝒜 x)) 𝒞 𝒞 := by
    simpa [𝓜, 𝓱, Pi.neg_def, div_eq_mul_inv] using
      (tendsto_rpow_atTop (by norm_num)).comp 𝒨
  refine squeeze_zero_norm' ?_ (hy.comp hsqrt)
  filter_upwards [𝓌 (𝒣 (𝒣 1))] with x hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (𝓇 _) hx
  have hLe : 𝒣 1 ≤ 𝒜 x := by
    rw [𝒯 hxpos]; simpa using hx
  have hLpos : 0 < 𝒜 x := lt_of_lt_of_le (𝓇 1) hLe
  have hLLge1 : 1 ≤ 𝒜 (𝒜 x) := by
    rw [𝒯 hLpos]; simpa using hLe
  have hSge : 𝒠 (𝒜 x) ≤ Sscale x := by
    unfold Sscale
    nlinarith [𝒲 (𝒜 x), hLLge1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (𝔜 _), 𝓅]
  have h1 : |a * 𝒠 (𝒜 x) + 2| ≤ |a| * 𝒠 (𝒜 x) + 2 := by
    calc |a * 𝒠 (𝒜 x) + 2|
        ≤ |a * 𝒠 (𝒜 x)| + |(2 : ℝ)| := abs_add_le _ _
      _ = |a| * 𝒠 (𝒜 x) + 2 := by
          rw [abs_mul, abs_of_nonneg (𝒲 _)]; norm_num
  have h2 : 𝒣 (-b * Sscale x) ≤ 𝒣 (-b * 𝒠 (𝒜 x)) :=
    𝓎.mpr (by nlinarith [hSge])
  have hposb : (0 : ℝ) ≤ |a| * 𝒠 (𝒜 x) + 2 := by positivity
  calc |a * 𝒠 (𝒜 x) + 2| * 𝒣 (-b * Sscale x)
      ≤ (|a| * 𝒠 (𝒜 x) + 2) * 𝒣 (-b * Sscale x) :=
        mul_le_mul_of_nonneg_right h1 (𝔜 _)
    _ ≤ (|a| * 𝒠 (𝒜 x) + 2) * 𝒣 (-b * 𝒠 (𝒜 x)) :=
        mul_le_mul_of_nonneg_left h2 hposb
set_option maxHeartbeats 1600000 in
theorem regular_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in 𝒞,
      (((𝒥 1 ⌊x⌋₊).filter
          (fun n => SylowDivisor n
            ∧ ¬ ((n : ℝ) ≤ x * 𝒣 (-4 * Sscale x))
            ∧ ¬ (𝒣 (4 * Sscale x) < (n : ℝ) / (rad n : ℝ)))).card : ℝ)
        ≤ x * 𝒣 (-(c₀ - ε) * Sscale x) := by
  have hlog2 : 0 < 𝒜 2 := 𝒤 one_lt_two
  have hc0 : 0 < c₀ := by
    have : 0 < 𝒠 (𝒜 2) := 𝒬.mpr hlog2
    unfold c₀; positivity
  set η := min (ε / (4 * c₀)) (1 / 8) with hη_def
  set ζ := ε / 4 with hζ_def
  set C := 2 * c₀ + 2 with hC_def
  set δ := (1 - η) ^ 2 / (4 * (c₀ + 2) * 𝒜 2) with hδ_def
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη4 : η < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h1mη : 0 < 1 - η := by have := lt_of_le_of_lt (min_le_right (ε / (4 * c₀)) (1/8)) (by norm_num : (1:ℝ)/8 < 1); linarith
  have hηc0 : η * c₀ ≤ ε / 4 := by
    have h : η ≤ ε / (4 * c₀) := min_le_left _ _
    calc η * c₀ ≤ ε / (4 * c₀) * c₀ := by exact mul_le_mul_of_nonneg_right h hc0.le
      _ = ε / 4 := by field_simp
  have hζ0 : 0 < ζ := by rw [hζ_def]; positivity
  have hδ0 : 0 < δ := by rw [hδ_def]; exact div_pos (pow_pos h1mη 2) (by positivity)
  have hC0 : 0 < C := by rw [hC_def]; positivity
  have hnum : (1 - η) ^ 2 ≤ 1 := by nlinarith [hη0, h1mη]
  have hden : (1 : ℝ) ≤ 4 * (c₀ + 2) * 𝒜 2 := by
    nlinarith [hc0, 𝔋]
  have hδC : δ ≤ C := by
    have hδ1 : δ ≤ 1 := by rw [hδ_def, div_le_one (by positivity)]; nlinarith [hnum, hden]
    rw [hC_def]; nlinarith [hδ1, hc0]
  have hlowineq : (1 - η) ^ 2 / (4 * δ * 𝒜 2) > c₀ + 1 := by
    have heq : (1 - η) ^ 2 / (4 * δ * 𝒜 2) = c₀ + 2 := by
      rw [hδ_def]
      field_simp
    rw [heq]; linarith
  have hcritrate : c₀ - ε / 2 ≤ (1 - η) * c₀ - ζ := by rw [hζ_def]; nlinarith [hηc0]
  have hhighrate : c₀ - ε / 2 ≤ C / 2 - ζ := by rw [hC_def, hζ_def]; linarith
  filter_upwards [Nreg_uniform η δ C ζ hη0 hη4 hδ0 hδC hζ0 hlowineq,
    high_tail_bound C ζ hC0 hζ0,
    (x_mul_exp_neg_Sscale_atTop (c₀ - ε / 2)).eventually_ge_atTop 1,
    (poly_mul_exp_neg_Sscale_zero (2 * C + 1) (ε / 2) (by positivity)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), 𝓌 (𝒣 1), 𝒡 1]
    with x huni hhigh hD1 hMexp hxe hx1
  have hxpos : (0 : ℝ) < x := lt_trans one_pos hx1
  have hLge1 : 1 ≤ 𝒜 x := by
    rw [𝒯 hxpos]; simpa using hxe
  have hSnn : 0 ≤ Sscale x := by
    unfold Sscale; exact mul_nonneg (𝒲 _) (𝒧 hLge1)
  have hsqrtge1 : 1 ≤ 𝒠 (𝒜 x) := by
    rw [show (1:ℝ) = 𝒠 1 from Real.sqrt_one.symm]; exact 𝕏 hLge1
  set B := x * 𝒣 (-((1 - η) * c₀ - ζ) * Sscale x) with hB_def
  set D := x * 𝒣 (-(c₀ - ε / 2) * Sscale x) with hD_def
  set M := ⌊C * 𝒠 (𝒜 x)⌋₊ with hM_def
  have hDnn : 0 ≤ D := by rw [hD_def]; positivity
  have hBnn : 0 ≤ B := by rw [hB_def]; positivity
  have hBle : B ≤ D := by
    rw [hB_def, hD_def]
    exact mul_le_mul_of_nonneg_left (𝓎.mpr (by nlinarith [hcritrate, hSnn])) hxpos.le
  have hMle : (M : ℝ) ≤ C * 𝒠 (𝒜 x) := by
    rw [hM_def]; exact 𝓬 (by positivity)
  set Rset := (𝒥 1 ⌊x⌋₊).filter
      (fun n => SylowDivisor n ∧ ¬ ((n : ℝ) ≤ x * 𝒣 (-4 * Sscale x))
        ∧ ¬ (𝒣 (4 * Sscale x) < (n : ℝ) / (rad n : ℝ))) with hRset_def
  have hNeq : ∀ t : ℕ, (Rset.filter (fun n => omegaCount n = t)).card = NregT x t := by
    intro t
    rw [hRset_def, Finset.filter_filter]
    unfold NregT
    congr 1
    ext n
    simp only [𝒢]
    tauto
  have hNle : ∀ t : ℕ, (t : ℝ) ≤ C * 𝒠 (𝒜 x) → (NregT x t : ℝ) ≤ 1 + B := by
    intro t ht
    rcases lt_or_ge t 2 with h2 | h2
    · interval_cases t
      · exact le_trans (Nreg_zero_le x) (by linarith [hBnn])
      · rw [Nreg_one_eq_zero]; push_cast; linarith [hBnn]
    · exact le_trans (huni t (by exact_mod_cast h2) ht) (by linarith [hBnn, hBle])
  have hsplit : (Rset.card : ℝ)
      = ((Rset.filter (fun n => omegaCount n ≤ M)).card : ℝ)
        + ((Rset.filter (fun n => ¬ omegaCount n ≤ M)).card : ℝ) := by
    rw [← Nat.cast_add, 𝔑]
  have hlowcard : ((Rset.filter (fun n => omegaCount n ≤ M)).card : ℝ) ≤ (↑M + 1) * (1 + B) := by
    have hfib : (Rset.filter (fun n => omegaCount n ≤ M)).card
        = ∑ t ∈ 𝓓 (M + 1),
            ((Rset.filter (fun n => omegaCount n ≤ M)).filter (fun n => omegaCount n = t)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro n hn
      have h2 := (𝒢.mp (Ġ.mp hn)).2
      exact Ġ.mpr (𝒴.mpr (by omega))
    rw [hfib]
    push_cast
    calc ∑ t ∈ 𝓓 (M + 1),
            (((Rset.filter (fun n => omegaCount n ≤ M)).filter (fun n => omegaCount n = t)).card : ℝ)
        ≤ ∑ _t ∈ 𝓓 (M + 1), (1 + B) := by
          apply 𝓂
          intro t ht
          have hsub : (Rset.filter (fun n => omegaCount n ≤ M)).filter (fun n => omegaCount n = t)
              ⊆ Rset.filter (fun n => omegaCount n = t) := by
            intro n hn
            rw [𝒢] at hn ⊢
            exact ⟨(𝒢.mp hn.1).1, hn.2⟩
          have htM : (t : ℝ) ≤ C * 𝒠 (𝒜 x) := by
            have : t ≤ M := by have := 𝒴.mp ht; omega
            exact le_trans (by exact_mod_cast this) hMle
          have hcard : (((Rset.filter (fun n => omegaCount n ≤ M)).filter (fun n => omegaCount n = t)).card : ℝ)
              ≤ (NregT x t : ℝ) := by
            calc (((Rset.filter (fun n => omegaCount n ≤ M)).filter (fun n => omegaCount n = t)).card : ℝ)
                ≤ ((Rset.filter (fun n => omegaCount n = t)).card : ℝ) := by
                  exact_mod_cast 𝓑 hsub
              _ = (NregT x t : ℝ) := by exact_mod_cast hNeq t
          exact le_trans hcard (hNle t htM)
      _ = (↑M + 1) * (1 + B) := by
          rw [Finset.sum_const, Ĕ]; ring
  have hHle : ((Rset.filter (fun n => ¬ omegaCount n ≤ M)).card : ℝ) ≤ D := by
    have hsub : Rset.filter (fun n => ¬ omegaCount n ≤ M)
        ⊆ (𝒥 1 ⌊x⌋₊).filter (fun n => C * 𝒠 (𝒜 x) < (omegaCount n : ℝ)) := by
      intro n hn
      rw [𝒢] at hn ⊢
      obtain ⟨hnR, hnω⟩ := hn
      refine ⟨(𝒢.mp hnR).1, ?_⟩
      have hMω : M < omegaCount n := by omega
      have : (M : ℝ) + 1 ≤ (omegaCount n : ℝ) := by exact_mod_cast hMω
      have hlt : C * 𝒠 (𝒜 x) < (M : ℝ) + 1 := ď _
      linarith
    calc ((Rset.filter (fun n => ¬ omegaCount n ≤ M)).card : ℝ)
        ≤ (((𝒥 1 ⌊x⌋₊).filter
            (fun n => C * 𝒠 (𝒜 x) < (omegaCount n : ℝ))).card : ℝ) := by
          exact_mod_cast 𝓑 hsub
      _ ≤ x * 𝒣 (-(C / 2 - ζ) * Sscale x) := hhigh
      _ ≤ D := by
          rw [hD_def]
          exact mul_le_mul_of_nonneg_left (𝓎.mpr (by nlinarith [hhighrate, hSnn])) hxpos.le
  have hRle : (Rset.card : ℝ) ≤ (↑M + 1) * (1 + B) + D := by
    rw [hsplit]; linarith [hlowcard, hHle]
  have hstep : (↑M + 1) * (1 + B) + D ≤ (2 * ↑M + 3) * D := by
    have h1B : 1 + B ≤ 2 * D := by linarith [hBle, hD1]
    have hMnn : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1B hMnn, hDnn]
  have hMexp' : (2 * (M : ℝ) + 3) ≤ 𝒣 ((ε / 2) * Sscale x) := by
    have hp : ((2 * C + 1) * 𝒠 (𝒜 x) + 2) < 𝒣 ((ε / 2) * Sscale x) := by
      have hepos := 𝓇 ((ε / 2) * Sscale x)
      rw [neg_mul, 𝓿, ← div_eq_mul_inv, div_lt_one hepos] at hMexp
      exact hMexp
    have hchain : (2 * (M : ℝ) + 3) ≤ (2 * C + 1) * 𝒠 (𝒜 x) + 2 := by
      nlinarith [hMle, hsqrtge1]
    linarith [hp, hchain]
  have hexp_eq : x * 𝒣 (-(c₀ - ε) * Sscale x) = D * 𝒣 ((ε / 2) * Sscale x) := by
    rw [hD_def, mul_assoc, ← 𝔀,
      show -(c₀ - ε) * Sscale x = -(c₀ - ε / 2) * Sscale x + (ε / 2) * Sscale x from by ring]
  calc (Rset.card : ℝ)
      ≤ (↑M + 1) * (1 + B) + D := hRle
    _ ≤ (2 * ↑M + 3) * D := hstep
    _ ≤ 𝒣 ((ε / 2) * Sscale x) * D := mul_le_mul_of_nonneg_right hMexp' hDnn
    _ = D * 𝒣 ((ε / 2) * Sscale x) := by ring
    _ = x * 𝒣 (-(c₀ - ε) * Sscale x) := hexp_eq.symm
end Erdos768
end S0
section Main
open scoped Classical BigOperators
open Filter
namespace Erdos768
theorem upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (Acount x : ℝ) ≤ x * 𝒣 (-(c₀ - ε) * Sscale x) := by
  have h_irregular_bound := Erdos768.irregular_bound ( ε / 2 ) ( by positivity );
  have h_regular_bound := Erdos768.regular_bound ( ε / 2 ) ( by positivity );
  have h_Sscale_bound : ∀ᶠ x in atTop, 𝒜 2 ≤ (ε / 2) * Sscale x := by
    have h_Sscale_bound : 𝒝 Sscale 𝒞 𝒞 := by
      exact 𝒝.atTop_mul_atTop₀ tendsto_sqrtlog_aux tendsto_loglog_aux;
    exact h_Sscale_bound.eventually_ge_atTop ( 𝒜 2 / ( ε / 2 ) ) |> fun h => h.mono fun x hx => by nlinarith [ mul_div_cancel₀ ( 𝒜 2 ) ( by positivity : ( ε / 2 ) ≠ 0 ) ] ;
  filter_upwards [ h_irregular_bound, h_regular_bound, h_Sscale_bound, 𝓌 1 ] with x hx₁ hx₂ hx₃ hx₄;
  
  have h_combined : (Acount x : ℝ) ≤ x * 𝒣 (-(c₀ - ε / 2) * Sscale x) + x * 𝒣 (-(c₀ - ε / 2) * Sscale x) := by
    refine' le_trans _ ( add_le_add hx₁ hx₂ );
    norm_cast;
    refine' le_trans _ ( 𝕥 _ _ );
    refine 𝔔 ?_;
    intro n hn; by_cases h : ( n : ℝ ) ≤ x * 𝒣 ( -4 * Sscale x ) <;> by_cases h' : 𝒣 ( 4 * Sscale x ) < ( n : ℝ ) / ( rad n : ℝ ) <;> aesop;
  rw [ show - ( c₀ - ε ) * Sscale x = - ( c₀ - ε / 2 ) * Sscale x + ( ε / 2 ) * Sscale x by ring, 𝔀 ];
  nlinarith [ 𝒷 ( ε / 2 * Sscale x ), 𝖔 ( by positivity ) |>.1 hx₃, show 0 ≤ x * 𝒣 ( - ( c₀ - ε / 2 ) * Sscale x ) by positivity ]
end Erdos768
end Main

theorem OMA.solution : OMA.R_Erdos768_erdos_768_R1.H3 := by
  intro ε hε
  exact Erdos768.upper_bound ε hε
