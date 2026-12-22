import OMAReductions.R_Erdos1140_erdos_1140_R2
import Mathlib
open ArithmeticFunction renaming moebius → 𝒪,zeta → 𝕳,moebius_eq_or → 𝕴,coe_zeta_mul_apply → 𝕵,coe_mul_zeta_apply → 𝕶,coe_moebius_mul_coe_zeta → 𝕷,coe_mk → 𝕸
open Complex renaming norm_natCast → 𝓚,cpow_neg_one → 𝕀,ofReal_sum → 𝕓,real_smul → 𝕙,norm_real → 𝕚,star_def → 𝕞,ofReal_ofNat → Ď,ofReal_natCast → ď,ofReal_mul → Đ,ofReal_intCast → đ,ofReal_div → Ē,ofReal_add → ē,ofReal → Ĕ,norm_ofNat → ĕ,norm_exp_I_mul_ofReal_sub_one → Ė,norm_cpow_eq_rpow_re_of_pos → ė,normSq_eq_norm_sq → Ę,normSq_eq_conj_mul_self → ę,continuous_ofReal → Ě
open Finset renaming Icc → 𝒜,range → 𝒢,sum_congr → 𝒥,mem_Icc → 𝒬,mem_filter → 𝒯,sum_le_sum → 𝒰,Ioc → 𝒱,univ → 𝒲,Ico → 𝒳,mul_sum → 𝒵,mem_product → 𝒶,sum_comm → 𝒸,filter_subset → 𝒽,mem_range → 𝒾,sum_add_distrib → 𝒿,abs_sum_le_sum_abs → 𝓀,mem_Ioc → 𝓁,sum_filter → 𝓅,mem_univ → 𝓆,mem_Ico → 𝓉,mem_image → 𝓎,Icc_add_one_left_eq_Ioc → 𝓏,sum_nonneg → 𝓖,sum_le_sum_of_subset → 𝓗,sum_range_add → 𝓛,mem_erase → 𝓜,sum_mul → 𝓫,Icc_eq_cons_Ioc → 𝓬,card_le_card → 𝓲,sum_eq_zero → 𝓶,sum_Ico_consecutive → 𝓷,sum_cons → 𝔇,sum_div → 𝔈,single_le_sum → 𝔊,sum_le_sum_of_subset_of_nonneg → 𝔐,card_eq_sum_card_fiberwise → 𝔓,card_range → 𝔔,Ico_add_one_right_eq_Icc → 𝔖,sum_const → 𝔘,card_image_of_injOn → 𝔪,prod_ne_zero_iff → 𝔲,prod_mul_distrib → 𝔳,sum_sub_distrib → 𝔵,sum_Ico_reflect → 𝔶,sum_const_zero → 𝔹,sum_Ico_eq_sub → 𝔾,disjoint_left → 𝕌,card_product → 𝕒,sum_product → 𝕖,prod_insert → 𝕗,prod_attach → 𝕘,prod_congr → 𝕝,sum_union → 𝕣,sum_empty → 𝕤,prod_comm → 𝕥,mem_union → 𝕦,abs_prod → 𝕬,sum_map → 𝕰,mem_coe → 𝕱,sum_range_succ → ě,sum_range_sub' → Ĝ,sum_range_by_parts → ĝ,sum_neg_distrib → Ğ,sum_nbij → ğ,sum_mul_sq_le_sq_mul_sq → Ġ,sum_ite_irrel → ġ,sum_image → Ģ,sum_finset_product' → ģ,sum_fiberwise_of_maps_to → Ĥ,sum_fiberwise' → ĥ,sum_erase_add → Ħ,sum_eq_zero_iff_of_nonneg → ħ,sum_eq_single → Ĩ,sum_coe_sort → ĩ,sum_bij' → Ī,sum_bij → ī,sum_attach → Ĭ,sum_Ico_by_parts → ĭ,sum_Ico_add' → Į,smul_sum → į,single_le_prod' → İ,range_mono → ı,range_eq_Ico → Ĳ,prod_subtype → ĳ,prod_pos → Ĵ,prod_nonneg → ĵ,prod_le_prod → Ķ,prod_le_one → ķ,prod_eq_single → ĸ,prod_coe_sort → Ĺ,prod_apply → ĺ,one_lt_card → Ļ,one_le_prod' → ļ,mul_prod_erase → Ľ,mem_singleton → ľ,mem_map → Ŀ,mem_insert_self → ŀ,mem_insert_of_mem → Ł,induction_on → ł,filter_ne' → Ń,filter_congr → ń,card_singleton → Ņ,card_le_card_of_injOn → ņ,card_insert_of_notMem → Ň,card_image_le → ň,card_filter_le → ŉ,card_filter_add_card_filter_not → Ŋ,card_eq_sum_ones → ŋ,card_eq_sum_card_image → Ō,attach_eq_univ → ō,Ioc_eq_empty_of_le → Ŏ,Icc_succ_left_eq_Ioc → ŏ,Icc_eq_empty → Ő
open Fintype renaming card → 𝓇,prod_sum → 𝕛,sum_prod_type → ć,sum_pow → Ĉ,prod_congr → ĉ,equivFinOfCardEq → Ċ,card_subtype_compl → ċ,card_coe → Č
open Function renaming comp_apply → 𝔉,iterate_succ_apply' → 𝔛,Injective → 𝕊
open Int renaming fract → 𝓥,fract_lt_one → 𝔄,cast_natCast → 𝔅,fract_nonneg → 𝔦,floor_add_fract → 𝕢
open Multiset renaming mem_toFinset → 𝔱,toFinset_sum_count_eq → Ą,toFinset_card_le → ą,count_pos → Ć
open Nat renaming sqrt → 𝒴,cast_nonneg → 𝒷,mul_div_cancel' → 𝒹,pos_of_ne_zero → 𝓂,cast_mul → 𝓃,ne_of_gt → 𝓈,dist → 𝓍,pos_of_mem_divisors → 𝓐,gcd_pos_of_pos_left → 𝓑,cast_add → 𝓓,le_of_dvd → 𝓘,le_div_iff_mul_le → 𝓙,mul_le_mul_right → 𝓠,mul_lt_mul_of_le_of_lt → 𝓢,isCoprime_iff_coprime → 𝓦,coprime_mul_iff_right → 𝓧,totient → 𝓩,div_pos → 𝓪,mul_comm → 𝓭,mem_divisors → 𝓰,zero_le → 𝓱,mul_le_mul_left → 𝓵,cast_one → 𝓹,dist_eq_sub_of_le_right → 𝓺,cast_ofNat → 𝓻,mul_pos → 𝓼,gcd_dvd_right → 𝓾,cast_zero → 𝔀,gcd_dvd_left → 𝔃,dist_eq_sub_of_le → 𝔎,coprime_two_right → 𝔏,div_le_div_right → 𝔑,card_Icc → 𝔞,dvd_mul_right → 𝔟,mod_eq_of_lt → 𝔥,exists_eq_succ_of_ne_zero → 𝔩,div_le_self → 𝔫,mul_le_mul → 𝔯,prime_dvd_prime_iff_eq → 𝔰,eq_of_mul_eq_mul_left → 𝔴,cast_succ → 𝔷,mul_div_cancel_left → 𝕄,castEmbedding_apply → 𝕆,gcd_comm → 𝕍,floor_le → 𝕎,cast_sum → 𝕏,cast_sub → 𝕐,pow_le_pow_left → 𝕟,div_mul_le_self → 𝕠,sub_le → 𝕧,mod_lt → 𝕨,sub_add_cancel → 𝕩,modEq_iff_dvd' → 𝕪,add_sub_cancel → 𝕫,zero_lt_of_lt → 𝕭,lt_succ_sqrt' → 𝕮,le_of_lt_succ → 𝕯,sqrt_le_self → 𝕹,le_of_not_gt → 𝕺,le_add_right → 𝕻,mod_add_div → 𝕿,div_add_mod → 𝖀,cast_div_le → 𝖁,reduceMul → 𝖄,cast_prod → 𝖅,sqrt_le' → 𝖈,add_mod → 𝖉
open Nat.ModEq renaming add_left_cancel' → 𝔢,rfl → 𝕡,comm → ā,cancel_right_of_coprime → Ă,cancel_left_of_coprime → ă
open Polynomial renaming rootMultiplicity_eq_natTrailingDegree → 𝓊,rootMultiplicity_mul → 𝓋,natDegree_mul_le → 𝓒,natDegree_add_le → 𝓯,taylor → 𝓴,natDegree_sum_le_of_forall_le → 𝓿,natDegree_derivative_le → 𝔍,X_add_C_ne_zero → 𝔚,taylor_eq_zero → 𝔡,count_roots → 𝔧,card_roots' → 𝔨,C_ne_zero → 𝔮,taylor_coeff → 𝖌,sum_def → 𝖍,rootMultiplicity_eq_zero → 𝖎,rootMultiplicity_X_sub_C_self → 𝖏,rootMultiplicity_C → 𝖐,natTrailingDegree_neg → 𝖑,natDegree_smul_le → 𝖒,natDegree_prod → 𝖓,natDegree_pow → 𝖔,natDegree_mul → 𝖕,natDegree_monomial_le → 𝖖,natDegree_C_mul_le → 𝖗,mem_support_iff → 𝖘,mem_roots → 𝖙,le_natTrailingDegree → 𝖚,iterate_derivative_sum → 𝖛,iterate_derivative_smul → 𝖜,factorial_smul_hasseDeriv → 𝖝,derivative → 𝖞,coeff_natTrailingDegree_ne_zero → 𝖟,coeff_eq_zero_of_natDegree_lt → Ā
open Rat renaming cast_inv → 𝓸,cast_natCast → 𝔂,cast_sum → 𝔜,cast_add → 𝖇
open Real renaming sqrt → 𝒦,log → 𝒩,norm_eq_abs → 𝒻,sin → 𝓌,log_nonneg → 𝓔,sqrt_nonneg → 𝓣,log_le_log → 𝓨,rpow_add → 𝓽,sqrt_pos → 𝔒,sq_sqrt → 𝔗,rpow_le_rpow_of_exponent_le → 𝔙,rpow_nonneg → 𝔤,lt_log_one_add_of_pos → 𝔭,log_pos → 𝕂,log_div → 𝕃,pi_pos → 𝕔,sqrt_mul → 𝖃,volume_Ioc → Ś,sqrt_sq → ś,sqrt_prod → Ŝ,sqrt_le_iff → ŝ,sqrt_eq_rpow → Ş,sin_pos_of_pos_of_lt_pi → ş,sin_pi_sub → Š,sin_pi_div_two → š
open Set renaming InjOn → 𝕁,uIcc_of_le → 𝖂
open ZMod renaming stdAddChar → 𝒞,natCast_zmod_val → 𝓮,val_cast_of_lt → 𝓳,coe_mul_inv_eq_one → 𝔁,val_ne_zero → 𝔣,natCast_eq_natCast_iff → 𝔬,isUnit_iff_coprime → 𝔸,ringChar_zmod_n → 𝕕,dft → 𝕽,dft_apply → 𝕾,card → 𝖊,val_pos → ő,val_injective → Œ,stdAddChar_coe → œ,ringEquivCongr → Ŕ,prodEquivPi → ŕ,natCast_eq_zero_iff → Ŗ,isPrimitive_stdAddChar → ŗ,injective_stdAddChar → Ř,card_units_eq_totient → ř


open Filter

-- The smoothing argument is from @sturdy4days's merged PR #20140.
-- The Burgess and Pólya–Vinogradov source notices are retained below.

/- Linear smoothing for the quadratic Euler convolution at conductor 8p.
The fourth-moment argument uses the project's accepted Burgess development
for Erdős 1141 R1.H1 (#6435). The Pólya–Vinogradov reciprocal tail uses
the accepted Erdős 1141 R1.H2 proof. Both source attribution notices are
preserved with the corresponding declarations. -/

/- Power-saving prefix cancellation for the character of discriminant 8p. -/

/- The squarefree Burgess fourth moment, including the complete Stepanov estimate,
is extracted from the merged open-math-agents contribution #6435,
Erdos1141.erdos_1141.variants.pollack_1_3.R1.H1. Its original authorship notice follows. -/
/-
Burgess-scale divisor-sum estimate for Pollack's Theorem 1.3.
Adapted from the Pollack17 development imported by Boris Alexeev in plby/lean-proofs,
whose enclosing formalization credits GPT-5.4 Pro and Yuta Oriike,
commit 8822f7ddef30fadbd92e1c6ab4ed897af356af5e, and the BoundedGaps
contributors, frenzymath/FormalPantheon (Apache License 2.0), commit ffbb65c21afc8a36ace67720f1b0df1c63d26bd1. The Burgess modules also credit
their amplifier and subpower lemmas to Erdos587.NVDevelopment.
-/

/- ## Elementary collision estimates for Burgess averaging

Source module `ErdosProblems.Erdos1141.BurgessEnergyArithmetic`. -/

noncomputable section

namespace Pollack17.Burgess

open scoped BigOperators

lemma sum_Icc_inv_natCast_le_one_add_log (n : ℕ) :
    (∑ r ∈ 𝒜          1 n, ((r : ℝ)⁻¹)) ≤ 1 + 𝒩        n := by
  simpa only [harmonic_eq_sum_Icc, 𝔜           , 𝓸           ,
    𝔂               ] using harmonic_le_one_add_log n

lemma sum_Icc_natCast_div_le (q n : ℕ) :
    (∑ r ∈ 𝒜          1 n, (q : ℝ) / r) ≤
      q * (1 + 𝒩        n) := by
  simp_rw [div_eq_mul_inv]
  rw [← 𝒵             ]
  exact mul_le_mul_of_nonneg_left (sum_Icc_inv_natCast_le_one_add_log n)
    (𝒷               q)

lemma card_le_div_add_one_of_pairwise_modEq {s : Finset ℕ} {X h : ℕ}
    (hsX : s ⊆ 𝒜          1 X) (_hh : 0 < h)
    (hmod : ∀ a ∈ s, ∀ b ∈ s, a ≡ b [MOD h]) :
    s.card ≤ X / h + 1 := by
  let f : ℕ → ℕ := fun a ↦ a / h
  have hinj : 𝕁         f s := by
    intro a ha b hb hab
    have hrem : a % h = b % h := hmod a ha b hb
    have hda : h * (a / h) + a % h = a := 𝖀               a h
    have hdb : h * (b / h) + b % h = b := 𝖀               b h
    dsimp [f] at hab
    calc
      a = h * (a / h) + a % h := hda.symm
      _ = h * (b / h) + b % h := by rw [hab, hrem]
      _ = b := hdb
  have himage : s.image f ⊆ 𝒢            (X / h + 1) := by
    intro y hy
    rw [𝓎               ] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    rw [𝒾               ]
    have haX : a ≤ X := (𝒬.mp              (hsX ha)).2
    exact Nat.lt_succ_of_le (𝔑                    haX)
  calc
    s.card = (s.image f).card := (𝔪                          hinj).symm
    _ ≤ (𝒢            (X / h + 1)).card := 𝓲                   himage
    _ = X / h + 1 := 𝔔                 _

lemma card_le_div_add_one_of_fst_pairwise_modEq
    {s : Finset (ℕ × ℕ)} {H a : ℕ}
    (hsH : ∀ z ∈ s, z.1 < H) (ha : 0 < a)
    (hinj : 𝕁         (fun z : ℕ × ℕ ↦ z.1) s)
    (hmod : ∀ z ∈ s, ∀ w ∈ s, z.1 ≡ w.1 [MOD a]) :
    s.card ≤ H / a + 1 := by
  let f : ℕ × ℕ → ℕ := fun z ↦ z.1 + 1
  have hfinj : 𝕁         f s := by
    intro z hz w hw hzw
    apply hinj hz hw
    change z.1 + 1 = w.1 + 1 at hzw
    exact Nat.add_right_cancel hzw
  have hcard : s.card = (s.image f).card :=
    (𝔪                          hfinj).symm
  rw [hcard]
  apply card_le_div_add_one_of_pairwise_modEq
  · intro x hx
    rw [𝓎               ] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    simp only [𝒬             ]
    exact ⟨Nat.succ_pos _, Nat.succ_le_iff.mpr (hsH z hz)⟩
  · exact ha
  · intro x hx y hy
    rw [𝓎               ] at hx hy
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    exact (hmod z hz w hw).add_right 1

def burgessIntervalCollision (p M H u₁ u₂ : ℕ) : Finset (ℕ × ℕ) :=
  ((𝒢            H) ×ˢ (𝒢            H)).filter fun ij ↦
    (M + ij.1) * u₂ ≡ (M + ij.2) * u₁ [MOD p]

def positiveMultiplesUpTo (d U : ℕ) : Finset ℕ :=
  (𝒜          1 U).filter fun u ↦ d ∣ u

lemma positiveMultiplesUpTo_card (d U : ℕ) :
    (positiveMultiplesUpTo d U).card = U / d := by
  have hset : 𝒜          1 U = 𝒱          0 U := by
    ext x
    simp
    omega
  rw [positiveMultiplesUpTo, hset]
  exact Nat.Ioc_filter_dvd_card_eq_div U d

lemma sum_positiveMultiplesUpTo_quotient
    {R : Type*} [AddCommMonoid R] (d U : ℕ) (hd : 0 < d)
    (f : ℕ → R) :
    (∑ u ∈ positiveMultiplesUpTo d U, f (u / d)) =
      ∑ a ∈ 𝒜          1 (U / d), f a := by
  apply ī              (fun u _ ↦ u / d)
  · intro u hu
    change u ∈ (𝒜          1 U).filter (fun u ↦ d ∣ u) at hu
    rw [𝒯                ] at hu
    rw [𝒬             ]
    exact ⟨𝓪           (𝓘             (𝒬.mp              hu.1).1 hu.2) hd,
      𝔑                    (𝒬.mp              hu.1).2⟩
  · intro u₁ hu₁ u₂ hu₂ h
    change u₁ ∈ (𝒜          1 U).filter (fun u ↦ d ∣ u) at hu₁
    change u₂ ∈ (𝒜          1 U).filter (fun u ↦ d ∣ u) at hu₂
    have hd₁ := (𝒯.mp                 hu₁).2
    have hd₂ := (𝒯.mp                 hu₂).2
    calc
      u₁ = d * (u₁ / d) := (𝒹                   hd₁).symm
      _ = d * (u₂ / d) := by rw [h]
      _ = u₂ := 𝒹                   hd₂
  · intro a ha
    refine ⟨d * a, ?_, ?_⟩
    · change d * a ∈ (𝒜          1 U).filter (fun u ↦ d ∣ u)
      rw [𝒯                ]
      constructor
      · rw [𝒬             ] at ha ⊢
        exact ⟨𝓼           hd ha.1,
          by simpa [mul_comm] using (𝓙                     hd).mp ha.2⟩
      · exact dvd_mul_right d a
    · rw [𝕄                      ]
      exact hd
  · intro u hu
    rfl

lemma sum_Icc_natDiv_add_one_cast_le (H n : ℕ) :
    (((∑ a ∈ 𝒜          1 n, (H / a + 1)) : ℕ) : ℝ) ≤
      H * (1 + 𝒩        n) + n := by
  rw [𝕏           ]
  calc
    (∑ a ∈ 𝒜          1 n, (((H / a + 1) : ℕ) : ℝ)) ≤
        ∑ a ∈ 𝒜          1 n, ((H : ℝ) / a + 1) := by
      apply 𝒰                
      intro a ha
      norm_num only [𝓓           , 𝓹           ]
      exact add_le_add (𝖁               (α := ℝ) (m := H) (n := a)) le_rfl
    _ = (∑ a ∈ 𝒜          1 n, (H : ℝ) / a) + n := by
      rw [𝒿                     ]
      simp
    _ ≤ H * (1 + 𝒩        n) + n := by
      gcongr
      exact sum_Icc_natCast_div_le H n

lemma reduced_term_le_common_divisor_sum
    {H U u₁ u₂ : ℕ} (hu₁ : u₁ ∈ 𝒜          1 U) :
    H / (u₁ / u₁.gcd u₂) + 1 ≤
      ∑ d ∈ 𝒜          1 U,
        if d ∣ u₁ ∧ d ∣ u₂ then H / (u₁ / d) + 1 else 0 := by
  let d := u₁.gcd u₂
  have hu₁pos : 0 < u₁ := (𝒬.mp              hu₁).1
  have hdpos : 0 < d := 𝓑                       u₂ hu₁pos
  have hdmem : d ∈ 𝒜          1 U := by
    rw [𝒬             ]
    exact ⟨hdpos, (Nat.gcd_le_left u₂ hu₁pos).trans
      (𝒬.mp              hu₁).2⟩
  calc
    H / (u₁ / u₁.gcd u₂) + 1 =
        if d ∣ u₁ ∧ d ∣ u₂ then H / (u₁ / d) + 1 else 0 := by
      simp [d, 𝔃               , 𝓾                ]
    _ ≤ ∑ d ∈ 𝒜          1 U,
        if d ∣ u₁ ∧ d ∣ u₂ then H / (u₁ / d) + 1 else 0 := by
      exact 𝔊                   
        (s := 𝒜          1 U)
        (f := fun d ↦ if d ∣ u₁ ∧ d ∣ u₂ then H / (u₁ / d) + 1 else 0)
        (fun _ _ ↦ 𝓱           _) hdmem

def burgessDivisorOvercount (H U : ℕ) : ℕ :=
  ∑ u₁ ∈ 𝒜          1 U, ∑ u₂ ∈ 𝒜          1 U,
    ∑ d ∈ 𝒜          1 U,
      if d ∣ u₁ ∧ d ∣ u₂ then H / (u₁ / d) + 1 else 0

lemma burgessDivisorSlice_eq (H U d : ℕ) (hd : 0 < d) :
    (∑ u₁ ∈ 𝒜          1 U, ∑ u₂ ∈ 𝒜          1 U,
      if d ∣ u₁ ∧ d ∣ u₂ then H / (u₁ / d) + 1 else 0) =
      (U / d) * ∑ a ∈ 𝒜          1 (U / d), (H / a + 1) := by
  classical
  simp_rw [ite_and]
  simp_rw [ġ                   ]
  simp only [𝔹                    ]
  rw [← 𝓅                ]
  change (∑ u₁ ∈ positiveMultiplesUpTo d U,
      ∑ u₂ ∈ 𝒜          1 U,
        if d ∣ u₂ then H / (u₁ / d) + 1 else 0) = _
  calc
    (∑ u₁ ∈ positiveMultiplesUpTo d U,
        ∑ u₂ ∈ 𝒜          1 U,
          if d ∣ u₂ then H / (u₁ / d) + 1 else 0) =
      ∑ u₁ ∈ positiveMultiplesUpTo d U,
        ∑ _u₂ ∈ positiveMultiplesUpTo d U,
          (H / (u₁ / d) + 1) := by
      apply 𝒥                rfl
      intro u₁ hu₁
      rw [← 𝓅                ]
      rfl
    _ = (U / d) * ∑ a ∈ 𝒜          1 (U / d), (H / a + 1) := by
      simp_rw [𝔘               ]
      rw [positiveMultiplesUpTo_card]
      simp_rw [Nat.nsmul_eq_mul]
      rw [← 𝒵             ]
      congr 1
      exact sum_positiveMultiplesUpTo_quotient d U hd
        (fun a ↦ H / a + 1)

lemma burgessDivisorOvercount_eq (H U : ℕ) :
    burgessDivisorOvercount H U =
      ∑ d ∈ 𝒜          1 U, (U / d) *
        ∑ a ∈ 𝒜          1 (U / d), (H / a + 1) := by
  rw [burgessDivisorOvercount]
  calc
    (∑ u₁ ∈ 𝒜          1 U, ∑ u₂ ∈ 𝒜          1 U,
        ∑ d ∈ 𝒜          1 U,
          if d ∣ u₁ ∧ d ∣ u₂ then H / (u₁ / d) + 1 else 0) =
      ∑ u₁ ∈ 𝒜          1 U, ∑ d ∈ 𝒜          1 U,
        ∑ u₂ ∈ 𝒜          1 U,
          if d ∣ u₁ ∧ d ∣ u₂ then H / (u₁ / d) + 1 else 0 := by
      apply 𝒥                rfl
      intro u₁ hu₁
      rw [𝒸              ]
    _ = ∑ d ∈ 𝒜          1 U, ∑ u₁ ∈ 𝒜          1 U,
        ∑ u₂ ∈ 𝒜          1 U,
          if d ∣ u₁ ∧ d ∣ u₂ then H / (u₁ / d) + 1 else 0 := by
      rw [𝒸              ]
    _ = _ := by
      apply 𝒥                rfl
      intro d hdmem
      exact burgessDivisorSlice_eq H U d (𝒬.mp              hdmem).1

lemma burgessDivisorOvercount_cast_le (H U : ℕ) (hU : 0 < U) :
    (burgessDivisorOvercount H U : ℝ) ≤
      ((H : ℝ) * (1 + 𝒩        U) + U) *
        ((U : ℝ) * (1 + 𝒩        U)) := by
  rw [burgessDivisorOvercount_eq, 𝕏           ]
  have hlogU : 0 ≤ 1 + 𝒩        U := by
    have : (1 : ℝ) ≤ U := by exact_mod_cast hU
    linarith [𝓔               this]
  calc
    (∑ d ∈ 𝒜          1 U,
        ((((U / d) * ∑ a ∈ 𝒜          1 (U / d), (H / a + 1)) : ℕ) : ℝ)) ≤
      ∑ d ∈ 𝒜          1 U,
        ((U : ℝ) / d) * ((H : ℝ) * (1 + 𝒩        U) + U) := by
      apply 𝒰                
      intro d hdmem
      have hdpos : 0 < d := (𝒬.mp              hdmem).1
      have hdU : d ≤ U := (𝒬.mp              hdmem).2
      have hnpos : 0 < U / d := 𝓪           hdU hdpos
      have hnU : U / d ≤ U := 𝔫               U d
      have hlog : 𝒩        (((U / d : ℕ) : ℝ)) ≤ 𝒩        U := by
        apply 𝓨              
        · exact_mod_cast hnpos
        · exact_mod_cast hnU
      rw [𝓃           ]
      apply mul_le_mul
      · exact 𝖁              
      · calc
          (((∑ a ∈ 𝒜          1 (U / d), (H / a + 1)) : ℕ) : ℝ) ≤
              (H : ℝ) * (1 + 𝒩        (((U / d : ℕ) : ℝ))) +
                (U / d : ℕ) :=
            sum_Icc_natDiv_add_one_cast_le H (U / d)
          _ ≤ (H : ℝ) * (1 + 𝒩        U) + U := by
            gcongr
      · positivity
      · positivity
    _ = ((H : ℝ) * (1 + 𝒩        U) + U) *
        ∑ d ∈ 𝒜          1 U, ((U : ℝ) / d) := by
      rw [𝒵             ]
      apply 𝒥                rfl
      intro d hd
      ring
    _ ≤ ((H : ℝ) * (1 + 𝒩        U) + U) *
        ((U : ℝ) * (1 + 𝒩        U)) := by
      exact mul_le_mul_of_nonneg_left (sum_Icc_natCast_div_le U U)
        (add_nonneg (mul_nonneg (𝒷               H) hlogU) (𝒷               U))

lemma reduced_denominator_sum_cast_le
    (H U : ℕ) :
    ((∑ u₁ ∈ 𝒜          1 U, ∑ u₂ ∈ 𝒜          1 U,
      (H / (u₁ / u₁.gcd u₂) + 1) : ℕ) : ℝ) ≤
      (burgessDivisorOvercount H U : ℝ) := by
  exact_mod_cast 𝒰                 fun u₁ hu₁ ↦
    𝒰                 fun u₂ hu₂ ↦
      reduced_term_le_common_divisor_sum hu₁

lemma burgessIntervalCollision_card_le_of_coprime
    {q M H U u₁ u₂ : ℕ}
    (hH : 0 < H) (hU : 0 < U)
    (hu₁ : u₁ ∈ 𝒜          1 U) (hu₂ : u₂ ∈ 𝒜          1 U)
    (hcop₁ : q.Coprime u₁)
    (hsmall : 2 * (U * H) < q) :
    (burgessIntervalCollision q M H u₁ u₂).card ≤
      H / (u₁ / u₁.gcd u₂) + 1 := by
  let d := u₁.gcd u₂
  let a := u₁ / d
  let b := u₂ / d
  have hu₁pos : 0 < u₁ := (𝒬.mp              hu₁).1
  have hu₂pos : 0 < u₂ := (𝒬.mp              hu₂).1
  have hu₁U : u₁ ≤ U := (𝒬.mp              hu₁).2
  have hu₂U : u₂ ≤ U := (𝒬.mp              hu₂).2
  have hdpos : 0 < d := 𝓑                       u₂ hu₁pos
  have hd₁ : d ∣ u₁ := 𝔃                u₁ u₂
  have hd₂ : d ∣ u₂ := 𝓾                 u₁ u₂
  have hfac₁ : d * a = u₁ := 𝒹                   hd₁
  have hfac₂ : d * b = u₂ := 𝒹                   hd₂
  have hapos : 0 < a := 𝓪           (𝓘             hu₁pos hd₁) hdpos
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hdpos
  apply card_le_div_add_one_of_fst_pairwise_modEq
  · intro z hz
    exact 𝒾.mp               
      (𝒶.mp                  (𝒽                    _ _ hz)).1
  · exact hapos
  · intro z hz w hw hzw
    have hz' := (𝒯.mp                 hz).2
    have hw' := (𝒯.mp                 hw).2
    apply Prod.ext hzw
    change z.1 = w.1 at hzw
    rw [hzw] at hz'
    have hjmodM : M + z.2 ≡ M + w.2 [MOD q] := by
      apply Ă                                 hcop₁.gcd_eq_one
      exact hz'.symm.trans hw'
    have hjmod : z.2 ≡ w.2 [MOD q] :=
      𝔢                          M hjmodM
    have hHq : H < q := by
      have hUHpos : 0 < U * H := 𝓼           hU hH
      have hHle : H ≤ U * H := by
        simpa [mul_comm] using Nat.le_mul_of_pos_right H hU
      omega
    exact hjmod.eq_of_lt_of_lt
      (lt_trans (𝒾.mp               
        (𝒶.mp                  (𝒽                    _ _ hz)).2) hHq)
      (lt_trans (𝒾.mp               
        (𝒶.mp                  (𝒽                    _ _ hw)).2) hHq)
  · intro z hz w hw
    have hz' := (𝒯.mp                 hz).2
    have hw' := (𝒯.mp                 hw).2
    have hsum := hz'.add hw'.symm
    have hred : u₂ * z.1 + u₁ * w.2 ≡
        u₂ * w.1 + u₁ * z.2 [MOD q] := by
      apply 𝔢                          (M * (u₁ + u₂))
      simpa [mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc,
        add_comm, add_left_comm, add_assoc] using hsum
    have hzH := 𝒾.mp               
      (𝒶.mp                  (𝒽                    _ _ hz)).1
    have hzH₂ := 𝒾.mp               
      (𝒶.mp                  (𝒽                    _ _ hz)).2
    have hwH := 𝒾.mp               
      (𝒶.mp                  (𝒽                    _ _ hw)).1
    have hwH₂ := 𝒾.mp               
      (𝒶.mp                  (𝒽                    _ _ hw)).2
    have hterm₁ : u₂ * z.1 < U * H :=
      𝓢                          hu₂U hzH hU
    have hterm₂ : u₁ * w.2 < U * H :=
      𝓢                          hu₁U hwH₂ hU
    have hterm₃ : u₂ * w.1 < U * H :=
      𝓢                          hu₂U hwH hU
    have hterm₄ : u₁ * z.2 < U * H :=
      𝓢                          hu₁U hzH₂ hU
    have heq : u₂ * z.1 + u₁ * w.2 =
        u₂ * w.1 + u₁ * z.2 :=
      hred.eq_of_lt_of_lt (by omega) (by omega)
    have hdeq : d * (b * z.1 + a * w.2) =
        d * (b * w.1 + a * z.2) := by
      calc
        d * (b * z.1 + a * w.2) = u₂ * z.1 + u₁ * w.2 := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, hfac₂, hfac₁]
        _ = u₂ * w.1 + u₁ * z.2 := heq
        _ = d * (b * w.1 + a * z.2) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, hfac₂, hfac₁]
    have hnorm : b * z.1 + a * w.2 = b * w.1 + a * z.2 :=
      𝔴                         hdpos hdeq
    have haw : a * w.2 ≡ 0 [MOD a] :=
      (𝔟                 a w.2).modEq_zero_nat
    have haz : a * z.2 ≡ 0 [MOD a] :=
      (𝔟                 a z.2).modEq_zero_nat
    have hfull : b * z.1 + a * w.2 ≡ b * w.1 + a * z.2 [MOD a] := by
      rw [hnorm]
    have hba : b * z.1 ≡ b * w.1 [MOD a] :=
      ((𝕡.add             haw.symm).trans hfull).trans
        (𝕡.add             haz)
    exact ă                                hab.gcd_eq_one hba

end Pollack17.Burgess

end

/- ## Nonvanishing for the quadratic Stepanov construction

Source module `ErdosProblems.Erdos1141.StepanovBox`. -/

noncomputable section

namespace Pollack17.Stepanov

open Polynomial

open scoped BigOperators

variable {K : Type*} [Field K] {p A : ℕ}

def LowResidueSupport (p A : ℕ) (P : K[X]) : Prop :=
  ∀ n : ℕ, P.coeff n ≠ 0 → n % p < A

theorem choose_cast_eq_zero_of_residue_lt [Fact p.Prime] [CharP K p]
    {n k : ℕ} (h : n % p < k % p) :
    (n.choose k : K) = 0 := by
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := k)
  rw [Nat.choose_eq_zero_of_lt h, zero_mul] at hmod
  exact (CharP.cast_eq_zero_iff K p _).mpr (Nat.modEq_zero_iff_dvd.mp hmod)

theorem LowResidueSupport.taylor [Fact p.Prime] [CharP K p]
    {P : K[X]} (hP : LowResidueSupport p A P) (x : K) :
    LowResidueSupport p A (taylor x P) := by
  intro k hk
  by_contra hkle
  have hkA : A ≤ k % p := 𝕺                hkle
  apply hk
  rw [taylor_coeff, hasseDeriv_apply, 𝖍                 , eval_finsetSum]
  apply 𝓶                 
  intro n hn
  have hnA := hP n (𝖘.mp                          hn)
  have hchoose : (n.choose k : K) = 0 := choose_cast_eq_zero_of_residue_lt (hnA.trans_le hkA)
  simp [hchoose]

theorem LowResidueSupport.rootMultiplicity_mod_lt [Fact p.Prime] [CharP K p] {P : K[X]}
    (hP : LowResidueSupport p A P) (hP0 : P ≠ 0) (x : K) :
    P.rootMultiplicity x % p < A := by
  have hT : 𝓴                 x P ≠ 0 := (𝔡                         x P).not.mpr hP0
  have hcoeff : (𝓴                 x P).coeff (𝓴                 x P).natTrailingDegree ≠ 0 :=
    𝖟.mpr                                          hT
  have hres := hP.taylor x _ hcoeff
  rw [𝓊                                               ]
  exact hres

theorem rootMultiplicity_neg_eq (P : K[X]) (x : K) :
    (-P).rootMultiplicity x = P.rootMultiplicity x := by
  simp only [𝓊                                               , neg_comp,
    𝖑                               ]

theorem rootMultiplicity_pow_eq {f : K[X]} (hf : f ≠ 0) (x : K) (t : ℕ) :
    (f ^ t).rootMultiplicity x = t * f.rootMultiplicity x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, 𝓋                               (mul_ne_zero (pow_ne_zero _ hf) hf), ih]
    ring

theorem add_pow_mul_ne_zero [Fact p.Prime] [CharP K p] {P Q f : K[X]} {x : K} {t : ℕ}
    (hP : LowResidueSupport p A P) (hQ : LowResidueSupport p A Q)
    (hne : P ≠ 0 ∨ Q ≠ 0) (hf : f ≠ 0) (hx : f.rootMultiplicity x = 1)
    (hAt : A ≤ t) (htA : t + A ≤ p) :
    P + f ^ t * Q ≠ 0 := by
  intro hzero
  have hQ0 : Q ≠ 0 := by
    intro hQzero
    have hPzero : P = 0 := by simpa [hQzero] using hzero
    exact hne.elim (fun h => h hPzero) (fun h => h hQzero)
  have hP0 : P ≠ 0 := by
    intro hPzero
    have hprod : f ^ t * Q = 0 := by simpa [hPzero] using hzero
    exact mul_ne_zero (pow_ne_zero _ hf) hQ0 hprod
  have hPmod := hP.rootMultiplicity_mod_lt hP0 x
  have hQmod := hQ.rootMultiplicity_mod_lt hQ0 x
  have hmult : P.rootMultiplicity x = t + Q.rootMultiplicity x := by
    rw [eq_neg_of_add_eq_zero_left hzero, rootMultiplicity_neg_eq,
      𝓋                               (mul_ne_zero (pow_ne_zero _ hf) hQ0),
      rootMultiplicity_pow_eq hf x t, hx, mul_one]
  have htlt : t < p := by omega
  have hsumlt : t + Q.rootMultiplicity x % p < p := by omega
  have hmod : P.rootMultiplicity x % p = t + Q.rootMultiplicity x % p := by
    rw [hmult, 𝖉          , 𝔥                htlt, 𝔥                hsumlt]
  omega

def boxExponent (p : ℕ) {A B : ℕ} (i : Fin A × Fin B) : ℕ := i.1 + p * i.2

theorem boxExponent_mod {A B : ℕ} (hA : A ≤ p) (i : Fin A × Fin B) :
    boxExponent p i % p = i.1 := by
  simp [boxExponent, 𝖉          , 𝔥                (i.1.isLt.trans_le hA)]

theorem boxExponent_injective {A B : ℕ} (hA : A ≤ p) :
    𝕊                  (boxExponent p : Fin A × Fin B → ℕ) := by
  intro i j hij
  have ha : (i.1 : ℕ) = j.1 := by
    simpa only [boxExponent_mod hA] using congrArg (fun n => n % p) hij
  have hp0 : 0 < p := (𝓱           _).trans_lt (i.1.isLt.trans_le hA)
  have hmul : p * (i.2 : ℕ) = p * (j.2 : ℕ) := by
    simpa only [boxExponent, ha, Nat.add_left_cancel_iff] using hij
  exact Prod.ext (Fin.ext ha) (Fin.ext (𝔴                         hp0 hmul))

noncomputable def boxPolynomial {A B : ℕ} (a : Fin A × Fin B → K) : K[X] :=
  ∑ i : Fin A × Fin B, monomial (boxExponent p i) (a i)

theorem boxPolynomial_coeff {A B : ℕ} (hA : A ≤ p)
    (a : Fin A × Fin B → K) (i : Fin A × Fin B) :
    (boxPolynomial (p := p) a).coeff (boxExponent p i) = a i := by
  classical
  rw [boxPolynomial, finsetSum_coeff, Ĩ                    i]
  · simp
  · intro j _ hji
    have hne := (boxExponent_injective hA).ne hji
    simp [coeff_monomial, hne]
  · simp

theorem boxPolynomial_injective {A B : ℕ} (hA : A ≤ p) :
    𝕊                  (boxPolynomial (K := K) (p := p) (A := A) (B := B)) := by
  intro a b hab
  funext i
  simpa only [boxPolynomial_coeff hA] using
    congrArg (fun P : K[X] => P.coeff (boxExponent p i)) hab

theorem boxPolynomial_lowResidueSupport {A B : ℕ} (hA : A ≤ p)
    (a : Fin A × Fin B → K) : LowResidueSupport p A (boxPolynomial (p := p) a) := by
  classical
  intro n hn
  by_contra hnot
  apply hn
  rw [boxPolynomial, finsetSum_coeff]
  apply 𝓶                 
  intro i _
  have hne : boxExponent p i ≠ n := by
    intro h
    have : n % p = i.1 := h ▸ boxExponent_mod hA i
    exact hnot (this ▸ i.1.isLt)
  simp [coeff_monomial, hne]

theorem boxPolynomial_ne_zero {A B : ℕ} (hA : A ≤ p)
    {a : Fin A × Fin B → K} (ha : a ≠ 0) : boxPolynomial (p := p) a ≠ 0 := by
  intro h
  apply ha
  apply boxPolynomial_injective (K := K) hA
  simpa [boxPolynomial] using h

theorem box_auxiliary_ne_zero [Fact p.Prime] [CharP K p]
    {A B t : ℕ} {a b : Fin A × Fin B → K}
    (hab : a ≠ 0 ∨ b ≠ 0) {f : K[X]} {x : K}
    (hf : f ≠ 0) (hx : f.rootMultiplicity x = 1)
    (hAt : A ≤ t) (htA : t + A ≤ p) :
    boxPolynomial (p := p) a + f ^ t * boxPolynomial (p := p) b ≠ 0 := by
  have hAp : A ≤ p := by omega
  exact add_pow_mul_ne_zero (boxPolynomial_lowResidueSupport hAp a)
    (boxPolynomial_lowResidueSupport hAp b)
    (hab.imp (boxPolynomial_ne_zero hAp) (boxPolynomial_ne_zero hAp))
    hf hx hAt htA

end Pollack17.Stepanov

end

/- ## Reduced derivatives for the quadratic Stepanov polynomial

Source module `ErdosProblems.Erdos1141.StepanovDerivative`. -/

noncomputable section

namespace Pollack17.Stepanov

open Polynomial

variable {K : Type*} [Field K]

noncomputable def reducedDerivative (f : K[X]) (t : K) (g : K[X]) : ℕ → K[X]
  | 0 => g
  | k + 1 => f * (reducedDerivative f t g k).derivative +
      C (t - k) * f.derivative * reducedDerivative f t g k

theorem mul_derivative_pow (f : K[X]) (k : ℕ) :
    f * (f ^ k).derivative = C (k : K) * f ^ k * f.derivative := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_pow_succ, pow_succ]
    push_cast
    ring

theorem mul_derivative_pow_mul (f g : K[X]) (k : ℕ) :
    f * (f ^ k * g).derivative =
      C (k : K) * f ^ k * f.derivative * g + f ^ (k + 1) * g.derivative := by
  rw [derivative_mul, mul_add, ← mul_assoc, mul_derivative_pow]
  rw [pow_succ]
  ring

theorem pow_mul_iterate_derivative (f g : K[X]) (t k : ℕ) :
    f ^ k * derivative^[k] (f ^ t * g) =
      f ^ t * reducedDerivative f (t : K) g k := by
  induction k with
  | zero => simp [reducedDerivative]
  | succ k ih =>
    have hderiv := congrArg (fun P : K[X] => f * P.derivative) ih
    rw [mul_derivative_pow_mul, mul_derivative_pow_mul] at hderiv
    simp only [map_natCast] at hderiv
    rw [𝔛                           , reducedDerivative]
    simp only [map_sub, map_natCast]
    linear_combination hderiv - (k : K[X]) * f.derivative * ih

theorem reducedDerivative_natDegree_le (f g : K[X]) (t : K) (k : ℕ) :
    (reducedDerivative f t g k).natDegree ≤ g.natDegree + k * f.natDegree := by
  induction k with
  | zero => simp [reducedDerivative]
  | succ k ih =>
    rw [reducedDerivative]
    apply (𝓯                           _ _).trans
    apply max_le
    · have hderiv := (𝔍                                 
        (reducedDerivative f t g k)).trans (𝕧          _ _)
      have hmul := 𝓒                          
        (p := f) (q := (reducedDerivative f t g k).derivative)
      nlinarith
    · have hderiv := (𝔍                                  f).trans (𝕧          _ _)
      have hconst := 𝖗                             (t - (k : K)) f.derivative
      have hmul := 𝓒                          
        (p := C (t - (k : K)) * f.derivative) (q := reducedDerivative f t g k)
      nlinarith

theorem iterate_derivative_mul_of_derivative_zero (g H : K[X])
    (hH : H.derivative = 0) (k : ℕ) :
    derivative^[k] (g * H) = derivative^[k] g * H := by
  induction k with
  | zero => rfl
  | succ k ih => simp [𝔛                           , ih, derivative_mul, hH]

theorem derivative_frobenius_monomial {p : ℕ} [CharP K p] (b : ℕ) :
    (X ^ (p * b) : K[X]).derivative = 0 := by
  rw [derivative_X_pow]
  simp [𝓃           ]

theorem eval_pow_mul_iterate_derivative_frobenius {p : ℕ} [CharP K p]
    (f g : K[X]) (t k b : ℕ) (x : K) (hx : x ^ p = x) :
    f.eval x ^ k * (derivative^[k] ((f ^ t * g) * X ^ (p * b))).eval x =
      f.eval x ^ t * (reducedDerivative f (t : K) g k).eval x * x ^ b := by
  rw [iterate_derivative_mul_of_derivative_zero _ _ (derivative_frobenius_monomial b)]
  simp only [eval_mul, eval_pow, eval_X]
  rw [pow_mul, hx, ← mul_assoc]
  have h := congrArg (fun P : K[X] => P.eval x) (pow_mul_iterate_derivative f g t k)
  simpa only [eval_mul, eval_pow] using congrArg (fun z : K => z * x ^ b) h

end Pollack17.Stepanov

end

/- ## The linear conditions in the quadratic Stepanov argument

Source module `ErdosProblems.Erdos1141.StepanovConditions`. -/

noncomputable section

namespace Pollack17.Stepanov

open Polynomial

open scoped BigOperators

variable {K : Type*} [Field K] {p A B D : ℕ}

abbrev BoxPair (K : Type*) (A B : ℕ) :=
  (Fin A × Fin B → K) × (Fin A × Fin B → K)

noncomputable def conditionHalf (f : K[X]) (t : K) (k : ℕ)
    (a : Fin A × Fin B → K) : K[X] :=
  ∑ i : Fin A × Fin B,
    a i • (reducedDerivative f t (X ^ (i.1 : ℕ)) k * X ^ (i.2 : ℕ))

noncomputable def conditionPolynomial (f : K[X]) (t : K) (k : ℕ)
    (a : BoxPair K A B) : K[X] := conditionHalf f 0 k a.1 + conditionHalf f t k a.2

theorem conditionHalf_natDegree_le (f : K[X]) (t : K) (k : ℕ)
    (a : Fin A × Fin B → K) :
    (conditionHalf f t k a).natDegree ≤ A + B + k * f.natDegree := by
  classical
  apply 𝓿                                       
  intro i _
  apply (𝖒                            _ _).trans
  have hred := reducedDerivative_natDegree_le f (X ^ (i.1 : ℕ)) t k
  have hmul := 𝓒                          
    (p := reducedDerivative f t (X ^ (i.1 : ℕ)) k) (q := X ^ (i.2 : ℕ))
  simp only [natDegree_X_pow] at hred hmul
  have ha := i.1.isLt
  have hb := i.2.isLt
  omega

theorem conditionPolynomial_natDegree_le (f : K[X]) (t : K) (k : ℕ)
    (a : BoxPair K A B) :
    (conditionPolynomial f t k a).natDegree ≤ A + B + k * f.natDegree := by
  exact (𝓯                           _ _).trans
    (max_le (conditionHalf_natDegree_le f 0 k a.1) (conditionHalf_natDegree_le f t k a.2))

theorem conditionPolynomial_add (f : K[X]) (t : K) (k : ℕ)
    (a b : BoxPair K A B) :
    conditionPolynomial f t k (a + b) =
      conditionPolynomial f t k a + conditionPolynomial f t k b := by
  simp [conditionPolynomial, conditionHalf, add_smul, 𝒿                     ,
    add_add_add_comm]

theorem conditionPolynomial_smul (f : K[X]) (t : K) (k : ℕ)
    (c : K) (a : BoxPair K A B) :
    conditionPolynomial f t k (c • a) = c • conditionPolynomial f t k a := by
  simp [conditionPolynomial, conditionHalf, į              , smul_add, smul_smul]

noncomputable def conditionLinear (f : K[X]) (t : K) (A B D H : ℕ) :
    BoxPair K A B →ₗ[K] (Fin D → Fin H → K) where
  toFun a k j := (conditionPolynomial f t k a).coeff j
  map_add' a b := by
    funext k j
    rw [conditionPolynomial_add, coeff_add]
    rfl
  map_smul' c a := by
    funext k j
    rw [conditionPolynomial_smul, coeff_smul]
    rfl

theorem exists_nonzero_condition_kernel (f : K[X]) (t : K) (A B D H : ℕ)
    (hdim : D * H < 2 * A * B) :
    ∃ a : BoxPair K A B, a ≠ 0 ∧ conditionLinear f t A B D H a = 0 := by
  let T := conditionLinear f t A B D H
  have hker : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hle := T.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    have hsource : Module.finrank K (BoxPair K A B) = 2 * A * B := by
      simp [BoxPair, Module.finrank_prod]
      ring
    have htarget : Module.finrank K (Fin D → Fin H → K) = D * H := by
      simp [Module.finrank_pi_fintype]
    rw [hsource, htarget] at hle
    exact (not_le_of_gt hdim) hle
  obtain ⟨a, ha, hane⟩ := (LinearMap.ker T).ne_bot_iff.mp hker
  exact ⟨a, hane, ha⟩

theorem exists_nonzero_vanishing_conditions (f : K[X]) (t : K) (A B D : ℕ)
    (hdim : D * (A + B + D * f.natDegree + 1) < 2 * A * B) :
    ∃ a : BoxPair K A B, a ≠ 0 ∧
      ∀ k : ℕ, k < D → conditionPolynomial f t k a = 0 := by
  let H := A + B + D * f.natDegree + 1
  obtain ⟨a, ha, hkernel⟩ := exists_nonzero_condition_kernel f t A B D H hdim
  refine ⟨a, ha, ?_⟩
  intro k hk
  have hdegree : (conditionPolynomial f t k a).natDegree < H := by
    have hdeg := conditionPolynomial_natDegree_le f t k a
    have hmul := 𝓠                    f.natDegree hk.le
    omega
  ext n
  rw [coeff_zero]
  by_cases hn : n < H
  · exact congrFun (congrFun hkernel ⟨k, hk⟩) ⟨n, hn⟩
  · exact Ā                                        (hdegree.trans_le (𝕺                hn))

theorem pow_mul_boxPolynomial_eq_sum (f : K[X]) (t : ℕ)
    (a : Fin A × Fin B → K) :
    f ^ t * boxPolynomial (p := p) a =
      ∑ i : Fin A × Fin B, a i • ((f ^ t * X ^ (i.1 : ℕ)) * X ^ (p * i.2)) := by
  classical
  rw [boxPolynomial, 𝒵             ]
  apply 𝒥                rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial, boxExponent, pow_add, smul_eq_C_mul]
  ring

theorem eval_conditionHalf {p : ℕ} [CharP K p]
    (f : K[X]) (t k : ℕ) (a : Fin A × Fin B → K) (x : K) (hx : x ^ p = x) :
    f.eval x ^ k * (derivative^[k] (f ^ t * boxPolynomial (p := p) a)).eval x =
      f.eval x ^ t * (conditionHalf f (t : K) k a).eval x := by
  classical
  rw [pow_mul_boxPolynomial_eq_sum, 𝖛                                ]
  simp only [𝖜                                 , eval_finsetSum, eval_smul,
    conditionHalf, eval_mul, eval_pow, eval_X]
  rw [𝒵             , 𝒵             ]
  apply 𝒥                rfl
  intro i _
  have h := eval_pow_mul_iterate_derivative_frobenius f (X ^ (i.1 : ℕ)) t k i.2 x hx
  change f.eval x ^ k * (a i * _) = f.eval x ^ t * (a i * (_ * _))
  linear_combination a i * h

theorem eval_conditionPolynomial {p : ℕ} [CharP K p]
    (f : K[X]) (t k : ℕ) (a : BoxPair K A B) (x : K)
    (hx : x ^ p = x) (hft : f.eval x ^ t = 1) :
    f.eval x ^ k *
        (derivative^[k] (boxPolynomial (p := p) a.1 + f ^ t * boxPolynomial (p := p) a.2)).eval x =
      (conditionPolynomial f (t : K) k a).eval x := by
  have h0 := eval_conditionHalf f 0 k a.1 x hx
  have ht := eval_conditionHalf f t k a.2 x hx
  simp only [pow_zero, one_mul, 𝔀            ] at h0
  rw [hft, one_mul] at ht
  have hsum : derivative^[k]
      (boxPolynomial (p := p) a.1 + f ^ t * boxPolynomial (p := p) a.2) =
      derivative^[k] (boxPolynomial (p := p) a.1) +
        derivative^[k] (f ^ t * boxPolynomial (p := p) a.2) :=
    iterate_map_add 𝖞                     k _ _
  rw [hsum, eval_add, mul_add, h0, ht, conditionPolynomial, eval_add]

end Pollack17.Stepanov

end

/- ## Root counting for the quadratic Stepanov polynomial

Source module `ErdosProblems.Erdos1141.StepanovRootCount`. -/

noncomputable section

namespace Pollack17.Stepanov

open Polynomial

open scoped BigOperators

variable {K : Type*} [Field K]

theorem le_rootMultiplicity_of_derivatives {p D : ℕ} [Fact p.Prime] [CharP K p]
    {P : K[X]} {x : K} (hP : P ≠ 0) (hDp : D ≤ p)
    (hvanish : ∀ k : ℕ, k < D → (derivative^[k] P).eval x = 0) :
    D ≤ P.rootMultiplicity x := by
  rw [𝓊                                               ]
  apply 𝖚                              
  · exact (𝔡                         x P).not.mpr hP
  · intro k hk
    change (𝓴                 x P).coeff k = 0
    rw [𝖌                      ]
    have hfact : (k.factorial : K) ≠ 0 := by
      rw [ne_eq, CharP.cast_eq_zero_iff K p, (Fact.out : p.Prime).dvd_factorial, not_le]
      exact hk.trans_le hDp
    have hscaled := congrFun (𝖝                                    (R := K) k) P
    have heval := congrArg (fun Q : K[X] => Q.eval x) hscaled
    simp only [nsmul_eq_mul, Module.End.mul_apply, Module.End.natCast_apply,
      nsmul_eq_mul, eval_mul, eval_natCast] at heval
    rw [hvanish k hk] at heval
    exact (mul_eq_zero.mp heval).resolve_left hfact

theorem mul_card_le_natDegree_of_derivatives {p D : ℕ} [Fact p.Prime] [CharP K p]
    {P : K[X]} (hP : P ≠ 0) (hDp : D ≤ p) (S : Finset K)
    (hvanish : ∀ x ∈ S, ∀ k : ℕ, k < D → (derivative^[k] P).eval x = 0) :
    D * S.card ≤ P.natDegree := by
  classical
  by_cases hD : D = 0
  · simp [hD]
  have hmult (x : K) (hx : x ∈ S) : D ≤ P.rootMultiplicity x :=
    le_rootMultiplicity_of_derivatives hP hDp (hvanish x hx)
  have hsubset : S ⊆ P.roots.toFinset := by
    intro x hx
    rw [𝔱                    , ← Ć                 , 𝔧                     ]
    exact (𝓂                  hD).trans_le (hmult x hx)
  calc
    D * S.card = ∑ _x ∈ S, D := by simp [𝓭           ]
    _ ≤ ∑ x ∈ S, P.rootMultiplicity x := 𝒰                 hmult
    _ = ∑ x ∈ S, P.roots.count x := by simp only [𝔧                     ]
    _ ≤ ∑ x ∈ P.roots.toFinset, P.roots.count x := 𝓗                           hsubset
    _ = P.roots.card := Ą                              P.roots
    _ ≤ P.natDegree := 𝔨                      P

theorem boxPolynomial_natDegree_le {p A B : ℕ} (a : Fin A × Fin B → K) :
    (boxPolynomial (p := p) a).natDegree ≤ A + p * B := by
  classical
  apply 𝓿                                       
  intro i _
  apply (𝖖                                (a i)).trans
  dsimp [boxExponent]
  have hmul := 𝓵                   p i.2.isLt.le
  have ha := i.1.isLt.le
  omega

theorem quadratic_fiber_card_bound {p A B D t : ℕ} [Fact p.Prime] [CharP K p]
    (f : K[X]) {x₀ : K} (hf : f ≠ 0) (hroot : f.rootMultiplicity x₀ = 1)
    (hAt : A ≤ t) (htA : t + A ≤ p) (hDp : D ≤ p)
    (hdim : D * (A + B + D * f.natDegree + 1) < 2 * A * B)
    (S : Finset K)
    (hS : ∀ x ∈ S, x ^ p = x ∧ f.eval x ≠ 0 ∧ f.eval x ^ t = 1) :
    D * S.card ≤ A + p * B + t * f.natDegree := by
  classical
  obtain ⟨a, ha, hcond⟩ := exists_nonzero_vanishing_conditions f (t : K) A B D hdim
  have hpair : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (Prod.ext h.1 h.2)
  let F := boxPolynomial (p := p) a.1 + f ^ t * boxPolynomial (p := p) a.2
  have hF : F ≠ 0 := box_auxiliary_ne_zero hpair hf hroot hAt htA
  have hdeg : F.natDegree ≤ A + p * B + t * f.natDegree := by
    apply (𝓯                           _ _).trans
    apply max_le
    · exact (boxPolynomial_natDegree_le a.1).trans (𝕻                _ _)
    · have hmul := 𝓒                          
        (p := f ^ t) (q := boxPolynomial (p := p) a.2)
      rw [𝖔                       ] at hmul
      have hb := boxPolynomial_natDegree_le (p := p) a.2
      omega
  apply (mul_card_le_natDegree_of_derivatives hF hDp S ?_).trans hdeg
  intro x hx k hk
  obtain ⟨hxp, hfx, hft⟩ := hS x hx
  have heval := eval_conditionPolynomial f t k a x hxp hft
  rw [hcond k hk, eval_zero] at heval
  exact (mul_eq_zero.mp heval).resolve_left (pow_ne_zero _ hfx)

end Pollack17.Stepanov

end

/- ## Parameters for the quadratic Stepanov construction

Source module `ErdosProblems.Erdos1141.StepanovParameters`. -/

noncomputable section

namespace Pollack17.Stepanov

open Polynomial

theorem constraints_lt_coefficients {A B D d : ℕ}
    (hB : 1 ≤ B) (hD : D + 1 = 2 * B) (hA : 4 * (d + 1) * B ^ 2 < A) :
    D * (A + B + D * d + 1) < 2 * A * B := by
  have hDle : D ≤ 2 * B := by omega
  have hDd : D * d ≤ 2 * B * d := 𝓠                    d hDle
  have hinner : B + D * d + 1 ≤ 2 * B * (d + 1) := by nlinarith
  have hcost : D * (B + D * d + 1) ≤ 4 * (d + 1) * B ^ 2 := by
    calc
      D * (B + D * d + 1) ≤ (2 * B) * (2 * B * (d + 1)) :=
        𝔯              hDle hinner
      _ = _ := by ring
  have hDA : D * A + A = 2 * A * B := by
    calc
      D * A + A = (D + 1) * A := by ring
      _ = 2 * A * B := by rw [hD]; ring
  calc
    D * (A + B + D * d + 1) = D * A + D * (B + D * d + 1) := by ring
    _ < D * A + A := Nat.add_lt_add_left (hcost.trans_lt hA) _
    _ = 2 * A * B := hDA

theorem half_characteristic_parameters {p B d : ℕ} (hp : 0 < p) (hB : 1 ≤ B)
    (hsmall : 16 * (d + 1) * B ^ 2 ≤ p) :
    let A := (p - 1) / 2
    let D := 2 * B - 1
    A + A ≤ p ∧ D ≤ p ∧ D * (A + B + D * d + 1) < 2 * A * B := by
  dsimp only
  let A := (p - 1) / 2
  let D := 2 * B - 1
  have hdiv := 𝕠                   (p - 1) 2
  have hmod := 𝕿               (p - 1) 2
  have hmodlt := 𝕨          (p - 1) (by norm_num : 0 < 2)
  have hAlower : p ≤ 2 * A + 2 := by dsimp [A]; omega
  have hAupper : A + A ≤ p := by dsimp [A]; omega
  have hD : D + 1 = 2 * B := by dsimp [D]; omega
  have hBsq : B ≤ B ^ 2 := by nlinarith
  have hterm : 1 ≤ (d + 1) * B ^ 2 := by
    change 0 < (d + 1) * B ^ 2
    positivity
  have hprod : B ^ 2 ≤ (d + 1) * B ^ 2 := by
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hlarge : 4 * (d + 1) * B ^ 2 < A := by nlinarith
  have hDp : D ≤ p := by nlinarith
  exact ⟨hAupper, hDp, constraints_lt_coefficients hB hD hlarge⟩

theorem quadratic_fiber_card_bound_small_square
    {K : Type*} [Field K] {p B : ℕ} [Fact p.Prime] [CharP K p]
    (f : K[X]) {x₀ : K} (hf : f ≠ 0) (hroot : f.rootMultiplicity x₀ = 1)
    (hB : 1 ≤ B) (hsmall : 16 * (f.natDegree + 1) * B ^ 2 ≤ p)
    (S : Finset K)
    (hS : ∀ x ∈ S, x ^ p = x ∧ f.eval x ≠ 0 ∧ f.eval x ^ ((p - 1) / 2) = 1) :
    2 * (2 * B - 1) * S.card ≤ p * (2 * B - 1) + p * (f.natDegree + 2) := by
  obtain ⟨hA, hDp, hdim⟩ := half_characteristic_parameters
    (Fact.out : p.Prime).pos hB hsmall
  have hcount := quadratic_fiber_card_bound f hf hroot le_rfl hA hDp hdim S hS
  have hD : (2 * B - 1) + 1 = 2 * B := by omega
  have hAd := 𝓠                    f.natDegree hA
  nlinarith

end Pollack17.Stepanov

end

/- ## Quadratic character sums of polynomials with a simple root

Source module `ErdosProblems.Erdos1141.StepanovCharacterSum`. -/

noncomputable section

namespace Pollack17.Stepanov

open Polynomial

open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

noncomputable def residueFiber (f : (ZMod p)[X]) : Finset (ZMod p) :=
  𝒲.filter           fun x => quadraticChar (ZMod p) (f.eval x) = 1

noncomputable def zeroFiber (f : (ZMod p)[X]) : Finset (ZMod p) :=
  𝒲.filter           fun x => f.eval x = 0

noncomputable def polynomialCharacterSum (f : (ZMod p)[X]) : ℝ :=
  ∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℝ)

theorem polynomialCharacterSum_eq_fibers (f : (ZMod p)[X]) :
    polynomialCharacterSum f = 2 * (residueFiber f).card + (zeroFiber f).card - p := by
  classical
  have hpoint (x : ZMod p) : (quadraticChar (ZMod p) (f.eval x) : ℝ) =
      2 * (if quadraticChar (ZMod p) (f.eval x) = 1 then (1 : ℝ) else 0) +
        (if f.eval x = 0 then 1 else 0) - 1 := by
    by_cases hx : f.eval x = 0
    · simp [hx]
    · rcases quadraticChar_dichotomy hx with h | h <;> norm_num [h, hx]
  have hres : (∑ x : ZMod p,
      if quadraticChar (ZMod p) (f.eval x) = 1 then (1 : ℝ) else 0) = (residueFiber f).card := by
    simp [residueFiber]
  have hzero : (∑ x : ZMod p, if f.eval x = 0 then (1 : ℝ) else 0) = (zeroFiber f).card := by
    simp [zeroFiber]
  simp only [polynomialCharacterSum, hpoint, 𝔵                     ,
    𝒿                     , ← 𝒵             , hres, hzero]
  simp

theorem zeroFiber_card_le {f : (ZMod p)[X]} (hf : f ≠ 0) :
    (zeroFiber f).card ≤ f.natDegree := by
  classical
  have hsubset : zeroFiber f ⊆ f.roots.toFinset := by
    intro x hx
    rw [𝔱                    , 𝖙                    hf]
    exact (𝒯.mp                 hx).2
  exact ((𝓲                   hsubset).trans (ą                         _)).trans
    (𝔨                      f)

theorem residueFiber_spec (f : (ZMod p)[X]) (hp2 : p ≠ 2)
    {x : ZMod p} (hx : x ∈ residueFiber f) :
    x ^ p = x ∧ f.eval x ≠ 0 ∧ f.eval x ^ ((p - 1) / 2) = 1 := by
  have hchar := (𝒯.mp                 hx).2
  have hfx : f.eval x ≠ 0 := by
    intro hzero
    simp [hzero] at hchar
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [𝕕                   ]
  have hpow := quadraticChar_eq_pow_of_char_ne_two' hF (f.eval x)
  have hodd := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hhalf : p / 2 = (p - 1) / 2 := by
    have := Nat.odd_iff.mp hodd
    omega
  refine ⟨?_, hfx, ?_⟩
  · simp
  · simpa only [hchar, Int.cast_one, 𝖊        , hhalf] using hpow.symm

theorem polynomialCharacterSum_le_of_small_square {B : ℕ}
    (f : (ZMod p)[X]) {x₀ : ZMod p} (hf : f ≠ 0) (hroot : f.rootMultiplicity x₀ = 1)
    (hp2 : p ≠ 2) (hB : 1 ≤ B) (hsmall : 16 * (f.natDegree + 1) * B ^ 2 ≤ p) :
    polynomialCharacterSum f ≤
      (p : ℝ) * (f.natDegree + 2) / (2 * B - 1 : ℕ) + f.natDegree := by
  have hcount := quadratic_fiber_card_bound_small_square f hf hroot hB hsmall
    (residueFiber f) (fun _ hx => residueFiber_spec f hp2 hx)
  have hcountR : (2 : ℝ) * (2 * B - 1 : ℕ) * (residueFiber f).card ≤
      (p : ℝ) * (2 * B - 1 : ℕ) + (p : ℝ) * (f.natDegree + 2) := by
    exact_mod_cast hcount
  have hzeros : ((zeroFiber f).card : ℝ) ≤ f.natDegree := by exact_mod_cast zeroFiber_card_le hf
  have hDpos : (0 : ℝ) < (2 * B - 1 : ℕ) := by exact_mod_cast (show 0 < 2 * B - 1 by omega)
  have hquot : (2 : ℝ) * (residueFiber f).card - p ≤
      (p : ℝ) * (f.natDegree + 2) / (2 * B - 1 : ℕ) := by
    apply (le_div_iff₀ hDpos).mpr
    nlinarith
  rw [polynomialCharacterSum_eq_fibers]
  linarith

theorem abs_polynomialCharacterSum_le_of_small_square {B : ℕ}
    (f : (ZMod p)[X]) {x₀ : ZMod p} (hf : f ≠ 0) (hroot : f.rootMultiplicity x₀ = 1)
    (hp2 : p ≠ 2) (hB : 1 ≤ B) (hsmall : 16 * (f.natDegree + 1) * B ^ 2 ≤ p) :
    |polynomialCharacterSum f| ≤
      (p : ℝ) * (f.natDegree + 2) / (2 * B - 1 : ℕ) + f.natDegree := by
  have hu := polynomialCharacterSum_le_of_small_square f hf hroot hp2 hB hsmall
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [𝕕                   ]
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hF
  have ha0 : a ≠ 0 := by
    intro hzero
    simp [hzero] at ha
  let g := C a * f
  have hg : g ≠ 0 := mul_ne_zero (𝔮.mpr                    ha0) hf
  have hgroot : g.rootMultiplicity x₀ = 1 := by
    rw [𝓋                               hg, 𝖐                            , hroot, zero_add]
  have hgdegree : g.natDegree = f.natDegree := by
    rw [𝖕                        (𝔮.mpr                    ha0) hf, natDegree_C, zero_add]
  have hl := polynomialCharacterSum_le_of_small_square g hg hgroot hp2 hB
    (by simpa only [hgdegree] using hsmall)
  have hsum : polynomialCharacterSum g = -polynomialCharacterSum f := by
    simp [polynomialCharacterSum, g, map_mul, ha, Ğ                     ]
  rw [hgdegree, hsum] at hl
  exact abs_le.mpr ⟨by linarith, hu⟩

theorem abs_polynomialCharacterSum_le_card (f : (ZMod p)[X]) :
    |polynomialCharacterSum f| ≤ p := by
  have hpoint (x : ZMod p) : |(quadraticChar (ZMod p) (f.eval x) : ℝ)| ≤ 1 := by
    rcases quadraticChar_isQuadratic (ZMod p) (f.eval x) with h | h | h <;> norm_num [h]
  exact (𝓀                         _ _).trans
    ((𝒰                 (fun x _ => hpoint x)).trans_eq (by simp))

end Pollack17.Stepanov

end

/- ## A square-root bound with a degree-dependent constant

Source module `ErdosProblems.Erdos1141.StepanovSqrt`. -/

noncomputable section

namespace Pollack17.Stepanov

open Polynomial

def simpleRootConstant (d : ℕ) : ℕ :=
  32 * (d + 1) + 64 * (d + 1) * (d + 2) + d

theorem sqrt_div_square_small (p c : ℕ) (hc : 0 < c) :
    c * (𝒴        p / c) ^ 2 ≤ p := by
  have hdiv : c * (𝒴        p / c) ≤ 𝒴        p := by
    simpa only [mul_comm] using 𝕠                   (𝒴        p) c
  have hc2 : c ≤ c ^ 2 := by nlinarith
  calc
    c * (𝒴        p / c) ^ 2 ≤ c ^ 2 * (𝒴        p / c) ^ 2 :=
      𝓠                    _ hc2
    _ = (c * (𝒴        p / c)) ^ 2 := by ring
    _ ≤ (𝒴        p) ^ 2 := 𝕟                   hdiv 2
    _ ≤ p := 𝖈            p

theorem modulus_le_sqrt_mul_div {p c : ℕ} (hp : 0 < p) (hc : 0 < c)
    (hB : 1 ≤ 𝒴        p / c) :
    (p : ℝ) ≤ 4 * c * ((𝒴        p / c : ℕ) : ℝ) * 𝒦         p := by
  let B := 𝒴        p / c
  have hmod := 𝕿               (𝒴        p) c
  have hmodlt := 𝕨          (𝒴        p) hc
  have hfloor : 𝒴        p + 1 ≤ c * (B + 1) := by dsimp [B]; nlinarith
  have hnext : 𝒴        p + 1 ≤ 2 * c * B := by
    calc
      𝒴        p + 1 ≤ c * (B + 1) := hfloor
      _ ≤ c * (2 * B) := 𝓵                   c (by omega)
      _ = _ := by ring
  have hpn : p ≤ 2 * c * B * (𝒴        p + 1) := by
    calc
      p ≤ (𝒴        p + 1) ^ 2 := (𝕮                 p).le
      _ ≤ (2 * c * B) * (𝒴        p + 1) := by
        simpa only [pow_two] using 𝓠                    (𝒴        p + 1) hnext
  have hpr : (p : ℝ) ≤ 2 * c * B * ((𝒴        p : ℝ) + 1) := by exact_mod_cast hpn
  have hs0 : 0 ≤ 𝒦         (p : ℝ) := 𝓣                _
  have hs2 : 𝒦         (p : ℝ) ^ 2 = p := 𝔗            (𝒷               _)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hs1 : 1 ≤ 𝒦         (p : ℝ) := by nlinarith
  have hl2 : (𝒴        p : ℝ) ^ 2 ≤ p := by exact_mod_cast 𝖈            p
  have hl : (𝒴        p : ℝ) ≤ 𝒦         p := by
    nlinarith [𝒷               (α := ℝ) (𝒴        p)]
  calc
    (p : ℝ) ≤ 2 * c * B * ((𝒴        p : ℝ) + 1) := hpr
    _ ≤ 2 * c * B * (2 * 𝒦         p) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

theorem abs_polynomialCharacterSum_le_sqrt
    {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) {x₀ : ZMod p}
    (hf : f ≠ 0) (hroot : f.rootMultiplicity x₀ = 1) :
    |polynomialCharacterSum f| ≤ (simpleRootConstant f.natDegree : ℝ) * 𝒦         p := by
  let d := f.natDegree
  let c := 16 * (d + 1)
  let B := 𝒴        p / c
  have hc : 0 < c := by dsimp [c]; positivity
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hs0 : 0 ≤ 𝒦         (p : ℝ) := 𝓣                _
  have hs2 : 𝒦         (p : ℝ) ^ 2 = p := 𝔗            (𝒷               _)
  have hs1 : 1 ≤ 𝒦         (p : ℝ) := by nlinarith
  have hC : (simpleRootConstant d : ℝ) =
      2 * c + 4 * c * (d + 2) + d := by
    simp only [simpleRootConstant, c, 𝓓           , 𝓃           , 𝓻             , 𝓹           ]
    ring
  by_cases hlarge : 2 * c ≤ 𝒴        p
  · have hB2 : 2 ≤ B := (𝓙                     hc).mpr (by simpa only [mul_comm] using hlarge)
    have hB : 1 ≤ B := by omega
    have hp2 : p ≠ 2 := by
      have hsp := 𝕹                p
      have hc16 : 16 ≤ c := by dsimp [c]; omega
      omega
    have hsmall : 16 * (f.natDegree + 1) * B ^ 2 ≤ p := sqrt_div_square_small p c hc
    have hraw := abs_polynomialCharacterSum_le_of_small_square f hf hroot hp2 hB hsmall
    have hpb : (p : ℝ) ≤ 4 * c * B * 𝒦         p := modulus_le_sqrt_mul_div hp hc hB
    have hDB : (B : ℝ) ≤ (2 * B - 1 : ℕ) := by exact_mod_cast (show B ≤ 2 * B - 1 by omega)
    have hD0 : (0 : ℝ) < (2 * B - 1 : ℕ) := by exact_mod_cast (show 0 < 2 * B - 1 by omega)
    have hpD : (p : ℝ) ≤ 4 * c * (2 * B - 1 : ℕ) * 𝒦         p := by
      apply hpb.trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDB (by positivity)) hs0
    have hquot : (p : ℝ) * (d + 2) / (2 * B - 1 : ℕ) ≤
        4 * c * (d + 2) * 𝒦         p := by
      apply (div_le_iff₀ hD0).mpr
      have h := mul_le_mul_of_nonneg_right hpD (show (0 : ℝ) ≤ d + 2 by positivity)
      nlinarith
    have hd : (d : ℝ) ≤ d * 𝒦         p := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 (𝒷               d)
    calc
      |polynomialCharacterSum f| ≤ (p : ℝ) * (d + 2) / (2 * B - 1 : ℕ) + d := hraw
      _ ≤ 4 * c * (d + 2) * 𝒦         p + d * 𝒦         p := add_le_add hquot hd
      _ ≤ (simpleRootConstant d : ℝ) * 𝒦         p := by
        rw [hC]
        have : 0 ≤ 2 * (c : ℝ) * 𝒦         p := by positivity
        nlinarith
  · have hnext : 𝒴        p + 1 ≤ 2 * c := by omega
    have hpbound : p ≤ (2 * c) ^ 2 :=
      (𝕮                 p).le.trans (𝕟                   hnext 2)
    have hpboundR : (p : ℝ) ≤ (2 * c) ^ 2 := by exact_mod_cast hpbound
    have hsr : 𝒦         (p : ℝ) ≤ 2 * c := by
      nlinarith [𝒷               (α := ℝ) c]
    have hpc : (p : ℝ) ≤ 2 * c * 𝒦         p := by nlinarith
    calc
      |polynomialCharacterSum f| ≤ p := abs_polynomialCharacterSum_le_card f
      _ ≤ 2 * c * 𝒦         p := hpc
      _ ≤ (simpleRootConstant d : ℝ) * 𝒦         p := by
        rw [hC]
        apply mul_le_mul_of_nonneg_right _ hs0
        have : 0 ≤ 4 * (c : ℝ) * (d + 2) + d := by positivity
        linarith

end Pollack17.Stepanov

end

/- ## Arbitrary moments of shifted quadratic character sums

Source module `ErdosProblems.Erdos1141.BurgessMoments`. -/

noncomputable section

namespace Pollack17.Burgess

open Polynomial

open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

noncomputable def qchar (x : ZMod p) : ℝ := (quadraticChar (ZMod p) x : ℝ)

noncomputable def shiftPolynomial {n : ℕ} (v : Fin n → ZMod p) : (ZMod p)[X] :=
  ∏ i : Fin n, (X + C (v i))

theorem shiftPolynomial_ne_zero {n : ℕ} (v : Fin n → ZMod p) : shiftPolynomial v ≠ 0 := by
  apply 𝔲.mpr                      
  intro i _
  exact 𝔚                          (v i)

theorem shiftPolynomial_natDegree {n : ℕ} (v : Fin n → ZMod p) :
    (shiftPolynomial v).natDegree = n := by
  rw [shiftPolynomial, 𝖓                        ]
  · simp
  · intro i _
    exact 𝔚                          (v i)

theorem shiftPolynomial_simple_root {n : ℕ} (v : Fin n → ZMod p) (i : Fin n)
    (hsingle : ∀ j : Fin n, j ≠ i → v j ≠ v i) :
    (shiftPolynomial v).rootMultiplicity (-v i) = 1 := by
  classical
  let Q : (ZMod p)[X] := ∏ j ∈ 𝒲.erase           i, (X + C (v j))
  have hfactor : shiftPolynomial v = (X + C (v i)) * Q := by
    exact (Ľ                     _ _ (𝓆               i)).symm
  have hQeval : Q.eval (-v i) ≠ 0 := by
    simp only [Q, eval_prod, eval_add, eval_X, eval_C]
    apply 𝔲.mpr                      
    intro j hj
    have hne := hsingle j (𝓜.mp                hj).1
    simpa only [sub_eq_add_neg, add_comm] using sub_ne_zero.mpr hne
  have hQroot : Q.rootMultiplicity (-v i) = 0 := 𝖎                                   hQeval
  have hmul : (X + C (v i)) * Q ≠ 0 := hfactor ▸ shiftPolynomial_ne_zero v
  rw [hfactor, 𝓋                               hmul, hQroot, add_zero]
  simpa only [map_neg, sub_neg_eq_add] using
    (𝖏                                        (x := -v i))

theorem correlation_le_of_singleton {n : ℕ} (v : Fin n → ZMod p)
    (hsingle : ∃ i : Fin n, ∀ j : Fin n, j ≠ i → v j ≠ v i) :
    |∑ x : ZMod p, qchar (∏ i : Fin n, (x + v i))| ≤
      (Stepanov.simpleRootConstant n : ℝ) * 𝒦         p := by
  obtain ⟨i, hi⟩ := hsingle
  have h := Stepanov.abs_polynomialCharacterSum_le_sqrt (shiftPolynomial v)
    (shiftPolynomial_ne_zero v) (shiftPolynomial_simple_root v i hi)
  rw [shiftPolynomial_natDegree] at h
  simpa only [Stepanov.polynomialCharacterSum, shiftPolynomial, eval_prod,
    eval_add, eval_X, eval_C, qchar] using h

end Pollack17.Burgess

end

/- ## Counting tuples with no singleton entry

Source module `ErdosProblems.Erdos1141.RepeatedTuples`. -/

noncomputable section

namespace Pollack17.Burgess

open scoped BigOperators

def RepeatedTuple {α : Type*} {n : ℕ} (v : Fin n → α) : Prop :=
  ∀ i : Fin n, ∃ j : Fin n, j ≠ i ∧ v j = v i

theorem repeatedTuple_image_card {α : Type*} [DecidableEq α] {n : ℕ}
    (v : Fin n → α) (hv : RepeatedTuple v) :
    2 * (𝒲.image           v).card ≤ n := by
  have hfiber (a : α) (ha : a ∈ 𝒲.image           v) :
      2 ≤ (𝒲.filter           fun i => v i = a).card := by
    obtain ⟨i, _, rfl⟩ := 𝓎.mp                ha
    obtain ⟨j, hji, hval⟩ := hv i
    apply Ļ.mpr                 
    exact ⟨i, by simp, j, by simp [hval], hji.symm⟩
  calc
    2 * (𝒲.image           v).card = ∑ _a ∈ 𝒲.image           v, 2 := by simp [𝓭           ]
    _ ≤ ∑ a ∈ 𝒲.image           v, (𝒲.filter           fun i => v i = a).card :=
      𝒰                 hfiber
    _ = n := by simpa using (Ō                             v 𝒲          ).symm

theorem exists_tuple_factorization {α : Type*} [DecidableEq α] {n r : ℕ}
    (hn : 0 < n) (v : Fin n → α) (hcard : (𝒲.image           v).card ≤ r) :
    ∃ a : Fin r → α, ∃ b : Fin n → Fin r, v = a ∘ b := by
  classical
  let S := 𝒲.image           v
  let e : S ≃ Fin S.card := Ċ                        (by simp)
  let z : Fin n → S := fun i => ⟨v i, 𝓎.mpr                ⟨i, 𝓆               i, rfl⟩⟩
  let b : Fin n → Fin r := fun i => ⟨(e (z i)).val, (e (z i)).isLt.trans_le hcard⟩
  let a : Fin r → α := fun j =>
    if h : j.val < S.card then (e.symm ⟨j.val, h⟩).val else v ⟨0, hn⟩
  refine ⟨a, b, ?_⟩
  funext i
  dsimp only [𝔉                  , a, b]
  rw [dif_pos (e (z i)).isLt]
  exact (congrArg Subtype.val (e.symm_apply_apply (z i))).symm

noncomputable def repeatedTuples (α : Type*) [Fintype α] (n : ℕ) : Finset (Fin n → α) := by
  classical
  exact 𝒲.filter           RepeatedTuple

theorem repeatedTuples_card_le (α : Type*) [Fintype α] (r : ℕ) :
    (repeatedTuples α (2 * r)).card ≤ (𝓇            α) ^ r * r ^ (2 * r) := by
  classical
  by_cases hr : r = 0
  · subst r
    simpa [repeatedTuples] using
      (ŉ                     (𝒲           : Finset (Fin 0 → α)) RepeatedTuple)
  let T : Finset ((Fin r → α) × (Fin (2 * r) → Fin r)) := 𝒲          
  let compose : ((Fin r → α) × (Fin (2 * r) → Fin r)) → (Fin (2 * r) → α) :=
    fun ab => ab.1 ∘ ab.2
  have hsubset : repeatedTuples α (2 * r) ⊆ T.image compose := by
    intro v hv
    have hrep : RepeatedTuple v := (𝒯.mp                 hv).2
    have htwice := repeatedTuple_image_card v hrep
    have hcard : (𝒲.image           v).card ≤ r := by omega
    obtain ⟨a, b, hab⟩ := exists_tuple_factorization (by omega : 0 < 2 * r) v hcard
    exact 𝓎.mpr                ⟨(a, b), 𝓆               _, hab.symm⟩
  calc
    (repeatedTuples α (2 * r)).card ≤ (T.image compose).card := 𝓲                   hsubset
    _ ≤ T.card := ň                   
    _ = (𝓇            α) ^ r * r ^ (2 * r) := by simp [T]

end Pollack17.Burgess

end

/- ## Products of local quadratic characters

Source module `ErdosProblems.Erdos1141.QuadraticCRT`. -/

noncomputable section

namespace Pollack17.Burgess

open scoped BigOperators

def primeModulus (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

theorem primeModulus_pos (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    0 < primeModulus s := Ĵ               (fun p hp => (hs p hp).pos)

theorem primeSet_pairwise (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Pairwise (fun p r : s => Nat.Coprime (p : ℕ) (r : ℕ)) := by
  intro p r hpr
  exact (hs p p.property).coprime_iff_not_dvd.mpr fun hdvd =>
    hpr (Subtype.ext ((𝔰                          (hs p p.property)
      (hs r r.property)).mp hdvd))

noncomputable def primeCRT (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ZMod (primeModulus s) ≃+* (∀ p : s, ZMod (p : ℕ)) := by
  have hprod : primeModulus s = ∏ p : s, (p : ℕ) :=
    (𝕘                  s (fun p : ℕ => p)).symm
  exact (Ŕ                   hprod).trans
    (ŕ                (fun p : s => (p : ℕ)) (primeSet_pairwise s hs))

theorem primeCRT_natCast (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℕ) (p : s) :
    primeCRT s hs (n : ZMod (primeModulus s)) p = (n : ZMod (p : ℕ)) := by
  simp [primeCRT]

noncomputable def localChar (p : ℕ) (hp : p.Prime) (x : ZMod p) : ℝ :=
  @qchar p ⟨hp⟩ x

noncomputable def productChar (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (x : ZMod (primeModulus s)) : ℝ :=
  ∏ p : s, localChar p (hs p p.property) (primeCRT s hs x p)

theorem productChar_mul (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (a b : ZMod (primeModulus s)) :
    productChar s hs (a * b) = productChar s hs a * productChar s hs b := by
  simp [productChar, localChar, qchar, map_mul, 𝔳                      ]

theorem abs_localChar_le_one (p : ℕ) (hp : p.Prime) (x : ZMod p) :
    |localChar p hp x| ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases quadraticChar_isQuadratic (ZMod p) x with h | h | h <;>
    norm_num [localChar, qchar, h]

theorem abs_productChar_le_one (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (x : ZMod (primeModulus s)) : |productChar s hs x| ≤ 1 := by
  rw [productChar, 𝕬              ]
  exact ķ                  (fun _ _ => abs_nonneg _) fun p _ =>
    abs_localChar_le_one p (hs p p.property) _

theorem productChar_complete_correlation (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    [NeZero (primeModulus s)] [(p : s) → NeZero (p : ℕ)] {n : ℕ} (v : Fin n → ℕ) :
    (∑ x : ZMod (primeModulus s),
        productChar s hs (∏ i : Fin n, (x + v i))) =
      ∏ p : s, ∑ y : ZMod (p : ℕ),
        localChar p (hs p p.property) (∏ i : Fin n, (y + v i)) := by
  let e := primeCRT s hs
  calc
    _ = ∑ y : (∀ p : s, ZMod (p : ℕ)),
        ∏ p : s, localChar p (hs p p.property) (∏ i : Fin n, (y p + v i)) := by
      rw [← e.toEquiv.sum_comp]
      apply 𝒥                rfl
      intro x _
      rw [productChar]
      apply ĉ                 
      intro p
      congr 1
      simp [e]
    _ = _ := by rw [𝕛               ]

theorem prod_prime_gcd (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (d : ℕ) :
    (∏ p ∈ s, p.gcd d) = (primeModulus s).gcd d := by
  classical
  induction s using ł                   with
  | empty => simp [primeModulus]
  | @insert p s hp ih =>
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Ł                        hr)
    have hpp : p.Prime := hs p (ŀ                      p s)
    have hcop : p.Coprime (primeModulus s) := Nat.Coprime.prod_right fun r hr =>
      hpp.coprime_iff_not_dvd.mpr fun hdvd =>
        hp ((𝔰                          hpp (hs' r hr)).mp hdvd ▸ hr)
    rw [𝕗                  hp, ih hs']
    rw [show primeModulus (insert p s) = p * primeModulus s from 𝕗                  hp]
    rw [𝕍            (p * primeModulus s), hcop.gcd_mul d,
      𝕍            d p, 𝕍            d (primeModulus s)]

end Pollack17.Burgess

end

/- ## Averaging the gcd losses in composite-modulus correlations

Source module `ErdosProblems.Erdos1141.BurgessGcdAverage`. -/

noncomputable section

namespace Pollack17.Burgess

open scoped BigOperators

theorem gcd_le_divisor_sum {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    q.gcd n ≤ ∑ d ∈ q.divisors, if d ∣ n then d else 0 := by
  have hg : q.gcd n ∈ q.divisors := 𝓰.mpr                ⟨𝔃                q n, hq⟩
  calc
    q.gcd n = (if q.gcd n ∣ n then q.gcd n else 0) := by simp [𝓾                ]
    _ ≤ _ := 𝔊                    (s := q.divisors)
      (f := fun d => if d ∣ n then d else 0) (fun _ _ => 𝓱           _) hg

theorem sum_gcd_Icc_le {q : ℕ} (hq : q ≠ 0) (V : ℕ) :
    (∑ n ∈ 𝒜          1 V, q.gcd n) ≤ V * q.divisors.card := by
  calc
    _ ≤ ∑ n ∈ 𝒜          1 V, ∑ d ∈ q.divisors, if d ∣ n then d else 0 :=
      𝒰                 fun n _ => gcd_le_divisor_sum hq n
    _ = ∑ d ∈ q.divisors, ∑ n ∈ 𝒜          1 V, if d ∣ n then d else 0 :=
      𝒸              
    _ = ∑ d ∈ q.divisors, d * (V / d) := by
      apply 𝒥                rfl
      intro d _
      rw [← 𝓅                ]
      change (∑ _n ∈ positiveMultiplesUpTo d V, d) = _
      simp [positiveMultiplesUpTo_card, 𝓭           ]
    _ ≤ ∑ _d ∈ q.divisors, V :=
      𝒰                 fun d _ => Nat.mul_div_le V d
    _ = _ := by simp [𝓭           ]

theorem sum_gcd_dist_one_side_le {q V a : ℕ} (hq : q ≠ 0) (ha : a ≤ V)
    (S : Finset ℕ) (hS : S ⊆ 𝒜          1 V)
    (hne : ∀ b ∈ S, b ≠ a)
    (hside : (∀ b ∈ S, b ≤ a) ∨ (∀ b ∈ S, a ≤ b)) :
    (∑ b ∈ S, q.gcd (𝓍        a b)) ≤ V * q.divisors.card := by
  have hinj : 𝕁         (𝓍        a) S := by
    intro b hb c hc hbc
    rcases hside with hl | hr
    · have hb' := hl b hb
      have hc' := hl c hc
      rw [𝓺                           hb', 𝓺                           hc'] at hbc
      omega
    · have hb' := hr b hb
      have hc' := hr c hc
      rw [𝔎                     hb', 𝔎                     hc'] at hbc
      omega
  have hsub : S.image (𝓍        a) ⊆ 𝒜          1 V := by
    intro n hn
    obtain ⟨b, hb, rfl⟩ := 𝓎.mp                hn
    have hbV := (𝒬.mp              (hS hb)).2
    have hbne := hne b hb
    simp only [𝒬             , 𝓍       ]
    omega
  calc
    _ = ∑ n ∈ S.image (𝓍        a), q.gcd n := (Ģ                hinj).symm
    _ ≤ ∑ n ∈ 𝒜          1 V, q.gcd n := 𝓗                           hsub
    _ ≤ _ := sum_gcd_Icc_le hq V

theorem sum_gcd_dist_erase_le {q V a : ℕ} (hq : q ≠ 0) (ha : a ≤ V) :
    (∑ b ∈ (𝒜          1 V).erase a, q.gcd (𝓍        a b)) ≤
      2 * V * q.divisors.card := by
  let L := (𝒜          1 V).filter (fun b => b < a)
  let R := (𝒜          1 V).filter (fun b => a < b)
  have heq : (𝒜          1 V).erase a = L ∪ R := by
    ext b
    simp only [𝓜               , L, R, 𝕦               , 𝒯                , 𝒬             ]
    omega
  have hdisj : Disjoint L R := by
    apply 𝕌.mpr                   
    intro b hbL hbR
    have hL := (𝒯.mp                 hbL).2
    have hR := (𝒯.mp                 hbR).2
    omega
  rw [heq, 𝕣                hdisj]
  have hL := sum_gcd_dist_one_side_le hq ha L (𝒽                    _ _)
    (fun b hb => ne_of_lt (𝒯.mp                 hb).2)
    (Or.inl (fun b hb => le_of_lt (𝒯.mp                 hb).2))
  have hR := sum_gcd_dist_one_side_le hq ha R (𝒽                    _ _)
    (fun b hb => ne_of_gt (𝒯.mp                 hb).2)
    (Or.inr (fun b hb => le_of_lt (𝒯.mp                 hb).2))
  nlinarith

theorem modEq_iff_dvd_dist (p a b : ℕ) : a ≡ b [MOD p] ↔ p ∣ 𝓍        a b := by
  rcases le_total a b with hab | hba
  · rw [𝔎                     hab, 𝕪                  hab]
  · rw [𝓺                           hba, ā             , 𝕪                  hba]

end Pollack17.Burgess

end

/- ## Complete composite correlations with gcd losses

Source module `ErdosProblems.Erdos1141.BurgessCompositeCorrelation`. -/

noncomputable section

namespace Pollack17.Burgess

open scoped BigOperators

theorem simpleRootConstant_one_le (n : ℕ) : 1 ≤ Stepanov.simpleRootConstant n := by
  unfold Stepanov.simpleRootConstant
  omega

theorem local_correlation_le_gcd {p : ℕ} (hp : p.Prime) [NeZero p]
    {n : ℕ} (v : Fin n → ℕ) (i : Fin n) :
    |∑ x : ZMod p, localChar p hp (∏ j : Fin n, (x + v j))| ≤
      (Stepanov.simpleRootConstant n : ℝ) * 𝒦         p *
        ∏ j ∈ 𝒲.erase           i, (p.gcd (𝓍        (v i) (v j)) : ℝ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let g : Fin n → ℕ := fun j => p.gcd (𝓍        (v i) (v j))
  have hg : ∀ j : Fin n, 1 ≤ g j := fun j => 𝓑                       _ hp.pos
  have hprod : (1 : ℝ) ≤ ∏ j ∈ 𝒲.erase           i, (g j : ℝ) := by
    exact_mod_cast ļ                   (s := 𝒲.erase           i) (fun j _ => hg j)
  have hbase : (1 : ℝ) ≤ (Stepanov.simpleRootConstant n : ℝ) * 𝒦         p := by
    have hC : (1 : ℝ) ≤ Stepanov.simpleRootConstant n := by
      exact_mod_cast simpleRootConstant_one_le n
    have hS : (1 : ℝ) ≤ 𝒦         p :=
      Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_lt.le)
    nlinarith
  by_cases hsingle : ∀ j : Fin n, j ≠ i → (v j : ZMod p) ≠ v i
  · have hcorr := correlation_le_of_singleton (fun j => (v j : ZMod p)) ⟨i, hsingle⟩
    exact hcorr.trans (le_mul_of_one_le_right (le_trans zero_le_one hbase) hprod)
  · push Not at hsingle
    obtain ⟨j, hji, hval⟩ := hsingle
    have hdiv : p ∣ 𝓍        (v i) (v j) :=
      (modEq_iff_dvd_dist p (v i) (v j)).mp
        ((𝔬                           _ _ _).mp hval.symm)
    have hgj : g j = p := Nat.gcd_eq_left_iff_dvd.mpr hdiv
    have hpProd : (p : ℝ) ≤ ∏ j ∈ 𝒲.erase           i, (g j : ℝ) := by
      have h := İ                      (s := 𝒲.erase           i)
        (fun j _ => hg j) (𝓜.mpr                ⟨hji, 𝓆               j⟩)
      rw [hgj] at h
      exact_mod_cast h
    have htrivial : |∑ x : ZMod p, localChar p hp (∏ j : Fin n, (x + v j))| ≤ p := by
      calc
        _ ≤ ∑ x : ZMod p, |localChar p hp (∏ j : Fin n, (x + v j))| :=
          𝓀                         _ _
        _ ≤ ∑ _x : ZMod p, (1 : ℝ) :=
          𝒰                 fun x _ => abs_localChar_le_one p hp _
        _ = _ := by simp
    exact htrivial.trans (hpProd.trans
      (le_mul_of_one_le_left (le_trans zero_le_one hprod) hbase))

theorem product_correlation_le_gcd (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    [NeZero (primeModulus s)] {n : ℕ} (v : Fin n → ℕ) (i : Fin n) :
    |∑ x : ZMod (primeModulus s), productChar s hs (∏ j : Fin n, (x + v j))| ≤
      (Stepanov.simpleRootConstant n : ℝ) ^ s.card * 𝒦         (primeModulus s) *
        ∏ j ∈ 𝒲.erase           i, ((primeModulus s).gcd (𝓍        (v i) (v j)) : ℝ) := by
  classical
  have : (p : s) → NeZero (p : ℕ) := fun p => ⟨(hs p p.property).ne_zero⟩
  rw [productChar_complete_correlation s hs v, 𝕬              ]
  refine (Ķ                   (s := (𝒲           : Finset s)) (fun _ _ => abs_nonneg _)
    (fun (p : s) _ => local_correlation_le_gcd (hs p p.property) v i)).trans_eq ?_
  simp only [𝔳                      ]
  have hC : (∏ _p : s, (Stepanov.simpleRootConstant n : ℝ)) =
      (Stepanov.simpleRootConstant n : ℝ) ^ s.card := by simp
  have hsqrt : (∏ p : s, 𝒦         (p : ℕ)) = 𝒦         (primeModulus s) := by
    rw [← Ŝ              _ (fun p _ => 𝒷               _), ← 𝖅            ]
    congr 2
    exact 𝕘                  s (fun p : ℕ => p)
  have hgcd : (∏ p : s, ∏ j ∈ 𝒲.erase           i,
        ((p : ℕ).gcd (𝓍        (v i) (v j)) : ℝ)) =
      ∏ j ∈ 𝒲.erase           i, ((primeModulus s).gcd (𝓍        (v i) (v j)) : ℝ) := by
    rw [𝕥               ]
    apply 𝕝                 rfl
    intro j _
    rw [← 𝖅            ]
    congr 1
    exact (Ĺ                    s (fun p : ℕ => p.gcd (𝓍        (v i) (v j)))).trans
      (prod_prime_gcd s hs _)
  rw [hC, hsqrt, hgcd]

end Pollack17.Burgess

end

/- ## Summing independent difference weights around a distinguished tuple entry

Source module `ErdosProblems.Erdos1141.BurgessStarWeights`. -/

noncomputable section

namespace Pollack17.Burgess

open scoped BigOperators

noncomputable def starWeight {α : Type*} {n : ℕ} (w : α → α → ℝ)
    (v : Fin n → α) (i : Fin n) : ℝ :=
  ∏ j : {j : Fin n // j ≠ i}, w (v i) (v j)

theorem starWeight_nonneg {α : Type*} {n : ℕ} (w : α → α → ℝ)
    (hw : ∀ a b, 0 ≤ w a b) (v : Fin n → α) (i : Fin n) :
    0 ≤ starWeight w v i := ĵ                  fun _ _ => hw _ _

theorem starWeight_eq_prod_erase {α : Type*} {n : ℕ} (w : α → α → ℝ)
    (v : Fin n → α) (i : Fin n) :
    starWeight w v i = ∏ j ∈ 𝒲.erase           i, w (v i) (v j) := by
  exact (ĳ                   (p := fun j => j ≠ i)
    (𝒲.erase           i) (by simp) (fun j => w (v i) (v j))).symm

theorem sum_starWeight {α : Type*} [Fintype α] {n : ℕ}
    (w : α → α → ℝ) (i : Fin n) :
    (∑ v : Fin n → α, starWeight w v i) =
      ∑ a : α, (∑ b : α, w a b) ^ (n - 1) := by
  classical
  let e := Equiv.funSplitAt i α
  let F : (α × ({j : Fin n // j ≠ i} → α)) → ℝ :=
    fun ab => ∏ j : {j : Fin n // j ≠ i}, w ab.1 (ab.2 j)
  have heq (v : Fin n → α) : starWeight w v i = F (e v) := rfl
  have hcard : 𝓇            {j : Fin n // j ≠ i} = n - 1 := by
    simp [ċ                         ]
  calc
    _ = ∑ v : Fin n → α, F (e v) := 𝒥                rfl fun v _ => heq v
    _ = ∑ ab, F ab := e.sum_comp F
    _ = ∑ a : α, ∑ b : ({j : Fin n // j ≠ i} → α),
        ∏ j : {j : Fin n // j ≠ i}, w a (b j) := ć                     _
    _ = ∑ a : α, ∏ _j : {j : Fin n // j ≠ i}, ∑ b : α, w a b := by
      apply 𝒥                rfl
      intro a _
      rw [𝕛               ]
    _ = _ := by simp [hcard]

theorem sum_starWeight_le {α : Type*} [Fintype α] {n : ℕ}
    (w : α → α → ℝ) (hw : ∀ a b, 0 ≤ w a b) {B : ℝ}
    (hB : ∀ a : α, ∑ b : α, w a b ≤ B) (i : Fin n) :
    (∑ v : Fin n → α, starWeight w v i) ≤ (𝓇            α : ℝ) * B ^ (n - 1) := by
  rw [sum_starWeight]
  calc
    _ ≤ ∑ _a : α, B ^ (n - 1) := 𝒰                 fun a _ =>
      pow_le_pow_left₀ (𝓖                 fun b _ => hw a b) (hB a) _
    _ = _ := by simp

end Pollack17.Burgess

end

/- ## An arbitrary-order moment bound from singleton correlation estimates

Source module `ErdosProblems.Erdos1141.BurgessTupleBound`. -/

noncomputable section

namespace Pollack17.Burgess

open scoped BigOperators

theorem sum_tuple_correlations_le {α : Type*} [Fintype α] (r : ℕ)
    (corr : (Fin (2 * r) → α) → ℝ) (w : α → α → ℝ)
    (hw : ∀ a b, 0 ≤ w a b) {B C T : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hrow : ∀ a, ∑ b : α, w a b ≤ T)
    (htrivial : ∀ v, corr v ≤ B)
    (hsingle : ∀ (v : Fin (2 * r) → α) (i : Fin (2 * r)),
      (∀ j, j ≠ i → v j ≠ v i) → corr v ≤ C * starWeight w v i) :
    (∑ v : Fin (2 * r) → α, corr v) ≤
      (𝓇            α : ℝ) ^ r * (r : ℝ) ^ (2 * r) * B +
        C * (2 * r : ℕ) * (𝓇            α : ℝ) * T ^ (2 * r - 1) := by
  classical
  have hpoint (v : Fin (2 * r) → α) :
      corr v ≤ (if RepeatedTuple v then B else 0) + C * ∑ i, starWeight w v i := by
    have hweight : 0 ≤ ∑ i, starWeight w v i :=
      𝓖                 fun i _ => starWeight_nonneg w hw v i
    by_cases hv : RepeatedTuple v
    · rw [if_pos hv]
      exact (htrivial v).trans (le_add_of_nonneg_right (mul_nonneg hC hweight))
    · rw [if_neg hv, zero_add]
      have hsi : ∃ i : Fin (2 * r), ∀ j, j ≠ i → v j ≠ v i := by
        simpa only [RepeatedTuple, not_forall, not_exists, not_and] using hv
      obtain ⟨i, hi⟩ := hsi
      exact (hsingle v i hi).trans (mul_le_mul_of_nonneg_left
        (𝔊                    (fun j _ => starWeight_nonneg w hw v j) (𝓆               i)) hC)
  have hdiag : (∑ v : Fin (2 * r) → α, if RepeatedTuple v then B else 0) ≤
      (𝓇            α : ℝ) ^ r * (r : ℝ) ^ (2 * r) * B := by
    rw [← 𝓅                ]
    change (∑ _v ∈ repeatedTuples α (2 * r), B) ≤ _
    simp only [𝔘               , nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hB
    exact_mod_cast repeatedTuples_card_le α r
  have hweights : (∑ v : Fin (2 * r) → α, ∑ i, starWeight w v i) ≤
      (2 * r : ℕ) * (𝓇            α : ℝ) * T ^ (2 * r - 1) := by
    rw [𝒸              ]
    calc
      _ ≤ ∑ _i : Fin (2 * r), (𝓇            α : ℝ) * T ^ (2 * r - 1) :=
        𝒰                 fun i _ => sum_starWeight_le w hw hrow i
      _ = _ := by simp [mul_assoc]
  calc
    _ ≤ ∑ v : Fin (2 * r) → α,
        ((if RepeatedTuple v then B else 0) + C * ∑ i, starWeight w v i) :=
      𝒰                 fun v _ => hpoint v
    _ = (∑ v : Fin (2 * r) → α, if RepeatedTuple v then B else 0) +
        C * ∑ v : Fin (2 * r) → α, ∑ i, starWeight w v i := by
      rw [𝒿                     , 𝒵             ]
    _ ≤ _ := by
      have h := add_le_add hdiag (mul_le_mul_of_nonneg_left hweights hC)
      simpa only [mul_assoc] using h

end Pollack17.Burgess

end

/- ## Ratio energy with arbitrary coprime natural denominators

Source module `ErdosProblems.Erdos1141.BurgessEnergy`. -/

noncomputable section

namespace Pollack17.Burgess

open scoped BigOperators

def naturalRatioWeight (q M H : ℕ) (D : Finset ℕ) (x : ZMod q) : ℕ :=
  ((𝒢            H ×ˢ D).filter fun iu =>
    (iu.2 : ZMod q)⁻¹ * (M + iu.1 : ℕ) = x).card

noncomputable def naturalRatioEnergy (q M H : ℕ) [NeZero q] (D : Finset ℕ) : ℝ :=
  ∑ x : ZMod q, (naturalRatioWeight q M H D x : ℝ) ^ 2

theorem sum_naturalRatioWeight (q M H : ℕ) [NeZero q] (D : Finset ℕ) :
    ∑ x : ZMod q, naturalRatioWeight q M H D x = H * D.card := by
  have h := 𝔓                                
    (s := 𝒢            H ×ˢ D) (t := 𝒲          )
    (f := fun iu : ℕ × ℕ => (iu.2 : ZMod q)⁻¹ * (M + iu.1 : ℕ)) (by simp)
  simpa only [𝕒                  , 𝔔                , naturalRatioWeight] using h.symm

theorem sum_naturalRatioWeight_mul (q M H : ℕ) [NeZero q]
    (D : Finset ℕ) (f : ZMod q → ℝ) :
    (∑ x : ZMod q, (naturalRatioWeight q M H D x : ℝ) * f x) =
      ∑ i ∈ 𝒢            H, ∑ u ∈ D, f ((u : ZMod q)⁻¹ * (M + i : ℕ)) := by
  calc
    _ = ∑ iu ∈ 𝒢            H ×ˢ D,
        f ((iu.2 : ZMod q)⁻¹ * (M + iu.1 : ℕ)) := by
      rw [← ĥ                     (𝒢            H ×ˢ D)
        (fun iu : ℕ × ℕ => (iu.2 : ZMod q)⁻¹ * (M + iu.1 : ℕ)) f]
      apply 𝒥                rfl
      intro x _
      simp [naturalRatioWeight, nsmul_eq_mul]
    _ = _ := 𝕖                  _ _ _

theorem sum_card_fiber_sq_eq_card_collision
    {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (f : α → β) :
    (∑ y : β, ((s.filter fun a => f a = y).card) ^ 2) =
      (((s ×ˢ s).filter fun ab => f ab.1 = f ab.2).card) := by
  classical
  let c := (s ×ˢ s).filter fun ab => f ab.1 = f ab.2
  have hmap : (c : Set (α × α)).MapsTo (fun ab => f ab.1)
      (𝒲           : Finset β) := by
    intro ab _
    exact 𝓆               _
  change (∑ y : β, ((s.filter fun a => f a = y).card) ^ 2) = c.card
  rw [𝔓                                 hmap]
  apply 𝒥                rfl
  intro y _
  rw [pow_two, ← 𝕒                  ]
  congr 1
  ext ab
  simp only [c, 𝒶                 , 𝒯                ]
  aesop

theorem natural_inv_ratio_eq_iff {q n₁ n₂ u₁ u₂ : ℕ}
    (h₁ : u₁.Coprime q) (h₂ : u₂.Coprime q) :
    (u₁ : ZMod q)⁻¹ * n₁ = (u₂ : ZMod q)⁻¹ * n₂ ↔
      n₁ * u₂ ≡ n₂ * u₁ [MOD q] := by
  rw [← 𝔬                          , 𝓃           , 𝓃           ]
  have hmul₁ := 𝔁                       u₁ h₁
  have hmul₂ := 𝔁                       u₂ h₂
  constructor
  · intro h
    calc
      (n₁ : ZMod q) * u₂ = ((u₁ : ZMod q) * (u₁ : ZMod q)⁻¹) * (n₁ * u₂) := by
        rw [hmul₁, one_mul]
      _ = ((u₁ : ZMod q) * u₂) * ((u₁ : ZMod q)⁻¹ * n₁) := by ring
      _ = ((u₁ : ZMod q) * u₂) * ((u₂ : ZMod q)⁻¹ * n₂) := by rw [h]
      _ = ((u₂ : ZMod q) * (u₂ : ZMod q)⁻¹) * (n₂ * u₁) := by ring
      _ = _ := by rw [hmul₂, one_mul]
  · intro h
    calc
      (u₁ : ZMod q)⁻¹ * n₁ = ((u₂ : ZMod q) * (u₂ : ZMod q)⁻¹) *
          ((u₁ : ZMod q)⁻¹ * n₁) := by rw [hmul₂, one_mul]
      _ = ((u₁ : ZMod q)⁻¹ * (u₂ : ZMod q)⁻¹) * (n₁ * u₂) := by ring
      _ = ((u₁ : ZMod q)⁻¹ * (u₂ : ZMod q)⁻¹) * (n₂ * u₁) := by rw [h]
      _ = ((u₁ : ZMod q) * (u₁ : ZMod q)⁻¹) * ((u₂ : ZMod q)⁻¹ * n₂) := by ring
      _ = _ := by rw [hmul₁, one_mul]

theorem naturalRatioEnergy_eq_sum (q M H : ℕ) [NeZero q] (D : Finset ℕ)
    (hD : ∀ u ∈ D, u.Coprime q) :
    naturalRatioEnergy q M H D =
      ((∑ u ∈ D, ∑ v ∈ D, (burgessIntervalCollision q M H u v).card : ℕ) : ℝ) := by
  let box := 𝒢            H ×ˢ D
  have h := sum_card_fiber_sq_eq_card_collision box
    (fun iu : ℕ × ℕ => (iu.2 : ZMod q)⁻¹ * (M + iu.1 : ℕ))
  have heq : ((box ×ˢ box).filter fun ab =>
      (ab.1.2 : ZMod q)⁻¹ * (M + ab.1.1 : ℕ) =
        (ab.2.2 : ZMod q)⁻¹ * (M + ab.2.1 : ℕ)) =
      ((box ×ˢ box).filter fun ab =>
        (M + ab.1.1) * ab.2.2 ≡ (M + ab.2.1) * ab.1.2 [MOD q]) := by
    apply ń                  
    intro ab hab
    have hmem := 𝒶.mp                  hab
    exact natural_inv_ratio_eq_iff
      (hD ab.1.2 (𝒶.mp                  hmem.1).2)
      (hD ab.2.2 (𝒶.mp                  hmem.2).2)
  rw [heq] at h
  have hcard : (((box ×ˢ box).filter fun ab =>
      (M + ab.1.1) * ab.2.2 ≡ (M + ab.2.1) * ab.1.2 [MOD q]).card) =
      ∑ u ∈ D, ∑ v ∈ D, (burgessIntervalCollision q M H u v).card := by
    simp only [box, burgessIntervalCollision, ŋ                      ,
      𝓅                , 𝕖                 ]
    rw [𝒸              ]
    apply 𝒥                rfl
    intro u _
    calc
      _ = ∑ i ∈ 𝒢            H, ∑ v ∈ D, ∑ j ∈ 𝒢            H,
          if (M + i) * v ≡ (M + j) * u [MOD q] then 1 else 0 := by
        apply 𝒥                rfl
        intro i _
        rw [𝒸              ]
      _ = _ := 𝒸              
  rw [hcard] at h
  have hcast := congrArg (fun n : ℕ => (n : ℝ)) h
  simpa only [naturalRatioEnergy, naturalRatioWeight, box, 𝕏           ,
    Nat.cast_pow] using hcast

theorem naturalRatioEnergy_le {q M H U : ℕ} [NeZero q] (D : Finset ℕ)
    (hD : D ⊆ 𝒜          1 U) (hcop : ∀ u ∈ D, u.Coprime q)
    (hH : 0 < H) (hU : 0 < U) (hsmall : 2 * (U * H) < q) :
    naturalRatioEnergy q M H D ≤
      ((H : ℝ) * (1 + 𝒩        U) + U) * ((U : ℝ) * (1 + 𝒩        U)) := by
  rw [naturalRatioEnergy_eq_sum q M H D hcop]
  have hfirst : (∑ u ∈ D, ∑ v ∈ D, (burgessIntervalCollision q M H u v).card) ≤
      ∑ u ∈ D, ∑ v ∈ D, (H / (u / u.gcd v) + 1) := by
    apply 𝒰                
    intro u hu
    apply 𝒰                
    intro v hv
    exact burgessIntervalCollision_card_le_of_coprime hH hU
      (hD hu) (hD hv) (hcop u hu).symm hsmall
  have hsecond : (∑ u ∈ D, ∑ v ∈ D, (H / (u / u.gcd v) + 1)) ≤
      ∑ u ∈ 𝒜          1 U, ∑ v ∈ 𝒜          1 U, (H / (u / u.gcd v) + 1) := by
    exact (𝒰                 fun u _ => 𝓗                           hD).trans
      (𝓗                           hD)
  calc
    _ ≤ ((∑ u ∈ 𝒜          1 U, ∑ v ∈ 𝒜          1 U,
        (H / (u / u.gcd v) + 1) : ℕ) : ℝ) := by exact_mod_cast hfirst.trans hsecond
    _ ≤ (burgessDivisorOvercount H U : ℝ) := reduced_denominator_sum_cast_le H U
    _ ≤ _ := burgessDivisorOvercount_cast_le H U hU

end Pollack17.Burgess

end

/- ## Weighted Hölder in the integer-power form for Burgess amplification

Source module `ErdosProblems.Erdos1141.BurgessHolder`. -/

noncomputable section

namespace Pollack17.Burgess

open scoped BigOperators

theorem weighted_power_sum_le {ι : Type*} (S : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hz : ∀ i ∈ S, 0 ≤ z i) (k : ℕ) :
    (∑ i ∈ S, w i * z i) ^ (k + 1) ≤
      (∑ i ∈ S, w i) ^ k * ∑ i ∈ S, w i * z i ^ (k + 1) := by
  let W := ∑ i ∈ S, w i
  have hW0 : 0 ≤ W := 𝓖                 hw
  by_cases hW : W = 0
  · have hwi : ∀ i ∈ S, w i = 0 := (ħ                                hw).mp hW
    have hleft : (∑ i ∈ S, w i * z i) = 0 := by
      apply 𝓶                 
      intro i hi
      rw [hwi i hi, zero_mul]
    have hright : (∑ i ∈ S, w i * z i ^ (k + 1)) = 0 := by
      apply 𝓶                 
      intro i hi
      rw [hwi i hi, zero_mul]
    simp [hleft, hright]
  have hWpos : 0 < W := lt_of_le_of_ne hW0 (Ne.symm hW)
  have hj := Real.pow_arith_mean_le_arith_mean_pow S (fun i => w i / W) z
    (fun i hi => div_nonneg (hw i hi) hW0)
    (by rw [← 𝔈             ]; exact div_self hW) hz (k + 1)
  have hj' : ((∑ i ∈ S, w i * z i) / W) ^ (k + 1) ≤
      (∑ i ∈ S, w i * z i ^ (k + 1)) / W := by
    simpa only [div_mul_eq_mul_div, ← 𝔈             ] using hj
  rw [div_pow] at hj'
  have hscaled := (div_le_iff₀ (pow_pos hWpos (k + 1))).mp hj'
  calc
    (∑ i ∈ S, w i * z i) ^ (k + 1) ≤
        ((∑ i ∈ S, w i * z i ^ (k + 1)) / W) * W ^ (k + 1) := hscaled
    _ = W ^ k * ∑ i ∈ S, w i * z i ^ (k + 1) := by
      rw [pow_succ]
      field_simp
    _ = _ := rfl

theorem weighted_even_power_sum_le {ι : Type*} (S : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hz : ∀ i ∈ S, 0 ≤ z i) (k : ℕ) :
    (∑ i ∈ S, w i * z i) ^ (2 * (k + 1)) ≤
      (∑ i ∈ S, w i) ^ (2 * k) * (∑ i ∈ S, w i ^ 2) *
        ∑ i ∈ S, z i ^ (2 * (k + 1)) := by
  have hsum0 : 0 ≤ ∑ i ∈ S, w i * z i :=
    𝓖                 fun i hi => mul_nonneg (hw i hi) (hz i hi)
  have hj := weighted_power_sum_le S w z hw hz k
  have hj2 := pow_le_pow_left₀ (pow_nonneg hsum0 _) hj 2
  have hcs := Ġ                              S w (fun i => z i ^ (k + 1))
  have hpowers (i : ι) : (z i ^ (k + 1)) ^ 2 = z i ^ (2 * (k + 1)) := by
    rw [← pow_mul]
    congr 1
    omega
  simp_rw [hpowers] at hcs
  calc
    (∑ i ∈ S, w i * z i) ^ (2 * (k + 1)) =
        ((∑ i ∈ S, w i * z i) ^ (k + 1)) ^ 2 := by
      rw [← pow_mul]
      congr 1
      omega
    _ ≤ ((∑ i ∈ S, w i) ^ k * ∑ i ∈ S, w i * z i ^ (k + 1)) ^ 2 := hj2
    _ = (∑ i ∈ S, w i) ^ (2 * k) * (∑ i ∈ S, w i * z i ^ (k + 1)) ^ 2 := by
      rw [mul_pow, ← pow_mul]
      congr 2
      omega
    _ ≤ (∑ i ∈ S, w i) ^ (2 * k) *
        ((∑ i ∈ S, w i ^ 2) * ∑ i ∈ S, z i ^ (2 * (k + 1))) :=
      mul_le_mul_of_nonneg_left hcs (pow_nonneg (𝓖                 hw) _)
    _ = _ := by ring

end Pollack17.Burgess

end

/- ## Interval averaging for real multiplicative characters

Source module `ErdosProblems.Erdos1141.BurgessAmplifier`. -/

noncomputable section

namespace Pollack17.Burgess

open scoped BigOperators

lemma abs_sum_range_shift_sub_le (f : ℕ → ℝ)
    (hf : ∀ n, |f n| ≤ 1) (M H h : ℕ) (hh : h ≤ H) :
    |(∑ i ∈ 𝒢            H, f (M + i)) -
      ∑ i ∈ 𝒢            H, f (M + h + i)| ≤ 2 * h := by
  have hH₁ : h + (H - h) = H := Nat.add_sub_of_le hh
  have hH₂ : (H - h) + h = H := 𝕩                  hh
  have hdecomp :
      (∑ i ∈ 𝒢            H, f (M + i)) -
          ∑ i ∈ 𝒢            H, f (M + h + i) =
        (∑ i ∈ 𝒢            h, f (M + i)) -
          ∑ i ∈ 𝒢            h, f (M + H + i) := by
    have hleft := 𝓛                    (fun i ↦ f (M + i)) h (H - h)
    have hright := 𝓛                   
      (fun i ↦ f (M + h + i)) (H - h) h
    rw [hH₁] at hleft
    rw [hH₂] at hright
    rw [hleft, hright]
    have hmiddle :
        (∑ x ∈ 𝒢            (H - h), f (M + (h + x))) =
          ∑ x ∈ 𝒢            (H - h), f (M + h + x) := by
      apply 𝒥                rfl
      intro i _
      congr 1
      omega
    have hsuffix :
        (∑ x ∈ 𝒢            h, f (M + h + ((H - h) + x))) =
          ∑ x ∈ 𝒢            h, f (M + H + x) := by
      apply 𝒥                rfl
      intro i _
      congr 1
      omega
    rw [hmiddle, hsuffix]
    ring
  rw [hdecomp]
  calc
    |(∑ i ∈ 𝒢            h, f (M + i)) -
        ∑ i ∈ 𝒢            h, f (M + H + i)| ≤
        |∑ i ∈ 𝒢            h, f (M + i)| +
          |∑ i ∈ 𝒢            h, f (M + H + i)| := abs_sub _ _
    _ ≤ (∑ i ∈ 𝒢            h, |f (M + i)|) +
        ∑ i ∈ 𝒢            h, |f (M + H + i)| := by
      gcongr <;> exact 𝓀                         _ _
    _ ≤ (∑ _i ∈ 𝒢            h, (1 : ℝ)) +
        ∑ _i ∈ 𝒢            h, (1 : ℝ) := by
      gcongr <;> exact hf _
    _ = 2 * h := by simp; ring

lemma abs_burgess_shift_average_sub_le
    (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    (M H : ℕ) (U V : Finset ℕ) (g : ℕ → ℕ → ℕ)
    (hg : ∀ u ∈ U, ∀ v ∈ V, g u v ≤ H) :
    |((U.card * V.card : ℕ) : ℝ) *
        (∑ i ∈ 𝒢            H, f (M + i)) -
      ∑ u ∈ U, ∑ v ∈ V,
        ∑ i ∈ 𝒢            H, f (M + g u v + i)| ≤
      ∑ u ∈ U, ∑ v ∈ V, ((2 * g u v : ℕ) : ℝ) := by
  let S : ℕ → ℝ := fun h ↦ ∑ i ∈ 𝒢            H, f (M + h + i)
  have hS0 : S 0 = ∑ i ∈ 𝒢            H, f (M + i) := by
    simp [S]
  have heq :
      ((U.card * V.card : ℕ) : ℝ) * S 0 -
          ∑ u ∈ U, ∑ v ∈ V, S (g u v) =
        ∑ u ∈ U, ∑ v ∈ V, (S 0 - S (g u v)) := by
    simp only [𝔵                     ]
    simp
    ring
  rw [← hS0, heq]
  calc
    |∑ u ∈ U, ∑ v ∈ V, (S 0 - S (g u v))| ≤
        ∑ u ∈ U, |∑ v ∈ V, (S 0 - S (g u v))| :=
      𝓀                         _ _
    _ ≤ ∑ u ∈ U, ∑ v ∈ V, |S 0 - S (g u v)| := by
      gcongr
      exact 𝓀                         _ _
    _ ≤ ∑ u ∈ U, ∑ v ∈ V, ((2 * g u v : ℕ) : ℝ) := by
      apply 𝒰                
      intro u hu
      apply 𝒰                
      intro v hv
      simpa [S] using
        abs_sum_range_shift_sub_le f hf M H (g u v) (hg u hu v hv)

lemma abs_burgess_shifted_triple_sum_le_finset
    (f : ℕ → ℝ) (M H : ℕ) (U V : Finset ℕ) (shift : ℕ → ℕ → ℕ) :
    |∑ u ∈ U, ∑ v ∈ V, ∑ i ∈ 𝒢            H,
        f (M + shift u v + i)| ≤
      ∑ i ∈ 𝒢            H, ∑ u ∈ U,
        |∑ v ∈ V, f (M + i + shift u v)| := by
  have hreorder :
      (∑ u ∈ U, ∑ v ∈ V, ∑ i ∈ 𝒢            H,
          f (M + shift u v + i)) =
        ∑ i ∈ 𝒢            H, ∑ u ∈ U,
          ∑ v ∈ V, f (M + i + shift u v) := by
    calc
      (∑ u ∈ U, ∑ v ∈ V, ∑ i ∈ 𝒢            H,
          f (M + shift u v + i)) =
        ∑ u ∈ U, ∑ i ∈ 𝒢            H,
          ∑ v ∈ V, f (M + shift u v + i) := by
          apply 𝒥                rfl
          intro u hu
          rw [𝒸              ]
      _ = ∑ i ∈ 𝒢            H, ∑ u ∈ U,
          ∑ v ∈ V, f (M + shift u v + i) := by
          rw [𝒸              ]
      _ = _ := by
          apply 𝒥                rfl
          intro i hi
          apply 𝒥                rfl
          intro u hu
          apply 𝒥                rfl
          intro v hv
          congr 1
          omega
  rw [hreorder]
  calc
    |∑ i ∈ 𝒢            H, ∑ u ∈ U,
        ∑ v ∈ V, f (M + i + shift u v)| ≤
      ∑ i ∈ 𝒢            H,
        |∑ u ∈ U, ∑ v ∈ V, f (M + i + shift u v)| :=
      𝓀                         _ _
    _ ≤ ∑ i ∈ 𝒢            H, ∑ u ∈ U,
        |∑ v ∈ V, f (M + i + shift u v)| := by
      apply 𝒰                
      intro i hi
      exact 𝓀                         _ _

noncomputable def naturalShiftSum {q : ℕ} (f : ZMod q → ℝ) (V : ℕ) (x : ZMod q) : ℝ :=
  ∑ v ∈ 𝒜          1 V, f (x + v)

noncomputable def amplifierNumerator {q : ℕ} [NeZero q] (f : ZMod q → ℝ)
    (M H : ℕ) (D : Finset ℕ) (V : ℕ) : ℝ :=
  ∑ x : ZMod q, (naturalRatioWeight q M H D x : ℝ) * |naturalShiftSum f V x|

theorem abs_natural_dilated_sum {q : ℕ} (f : ZMod q → ℝ)
    (hmul : ∀ a b, f (a * b) = f a * f b) (M i u V : ℕ)
    (hu : u.Coprime q) (hfu : |f u| = 1) :
    |∑ v ∈ 𝒜          1 V, f (M + i + u * v : ℕ)| =
      |naturalShiftSum f V ((u : ZMod q)⁻¹ * (M + i : ℕ))| := by
  have halg (v : ℕ) : ((M + i + u * v : ℕ) : ZMod q) =
      u * ((u : ZMod q)⁻¹ * (M + i : ℕ) + v) := by
    rw [mul_add, ← mul_assoc, 𝔁                       u hu, one_mul]
    push_cast
    ring
  simp_rw [halg, hmul]
  rw [← 𝒵             , abs_mul, hfu, one_mul]
  rfl

theorem amplifierNumerator_eq_natural {q : ℕ} [NeZero q]
    (f : ZMod q → ℝ) (hmul : ∀ a b, f (a * b) = f a * f b)
    (M H : ℕ) (D : Finset ℕ) (V : ℕ)
    (hD : ∀ u ∈ D, u.Coprime q) (hfD : ∀ u ∈ D, |f u| = 1) :
    amplifierNumerator f M H D V =
      ∑ i ∈ 𝒢            H, ∑ u ∈ D,
        |∑ v ∈ 𝒜          1 V, f (M + i + u * v : ℕ)| := by
  rw [amplifierNumerator, sum_naturalRatioWeight_mul]
  apply 𝒥                rfl
  intro i _
  apply 𝒥                rfl
  intro u hu
  exact (abs_natural_dilated_sum f hmul M i u V (hD u hu) (hfD u hu)).symm

theorem amplified_abs_le {q M H U V : ℕ} [NeZero q]
    (f : ZMod q → ℝ) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hf : ∀ x, |f x| ≤ 1) (D : Finset ℕ)
    (hD : D ⊆ 𝒜          1 U) (hcop : ∀ u ∈ D, u.Coprime q)
    (hfD : ∀ u ∈ D, |f u| = 1) (hUV : U * V ≤ H) :
    (D.card : ℝ) * V * |∑ i ∈ 𝒢            H, f (M + i : ℕ)| ≤
      amplifierNumerator f M H D V + 2 * (D.card : ℝ) * V * (U * V) := by
  let S := ∑ i ∈ 𝒢            H, f (M + i : ℕ)
  let T := ∑ u ∈ D, ∑ v ∈ 𝒜          1 V,
    ∑ i ∈ 𝒢            H, f (M + u * v + i : ℕ)
  have havg := abs_burgess_shift_average_sub_le (fun n => f (n : ZMod q))
    (fun n => hf _) M H D (𝒜          1 V) (fun u v => u * v) (by
      intro u hu v hv
      exact (𝔯              (𝒬.mp              (hD hu)).2
        (𝒬.mp              hv).2).trans hUV)
  have herror : |(D.card : ℝ) * V * S - T| ≤
      2 * (D.card : ℝ) * V * (U * V) := by
    have havg' : |(D.card : ℝ) * V * S - T| ≤
        ∑ u ∈ D, ∑ v ∈ 𝒜          1 V, ((2 * (u * v) : ℕ) : ℝ) := by
      simpa only [𝔞           , 𝕫                 , 𝓃           ] using havg
    refine havg'.trans ?_
    calc
      _ ≤ ∑ _u ∈ D, ∑ _v ∈ 𝒜          1 V, ((2 * (U * V) : ℕ) : ℝ) := by
        apply 𝒰                
        intro u hu
        apply 𝒰                
        intro v hv
        exact_mod_cast 𝓵                   2 (𝔯             
          (𝒬.mp              (hD hu)).2 (𝒬.mp              hv).2)
      _ = _ := by simp; ring
  have hT : |T| ≤ amplifierNumerator f M H D V := by
    rw [amplifierNumerator_eq_natural f hmul M H D V hcop hfD]
    exact abs_burgess_shifted_triple_sum_le_finset
      (fun n => f (n : ZMod q)) M H D (𝒜          1 V) (fun u v => u * v)
  have htri : |(D.card : ℝ) * V * S| ≤ |(D.card : ℝ) * V * S - T| + |T| := by
    simpa only [sub_add_cancel] using abs_add_le ((D.card : ℝ) * V * S - T) T
  rw [abs_mul, abs_of_nonneg (mul_nonneg (𝒷               _) (𝒷               _))] at htri
  exact htri.trans ((add_le_add herror hT).trans_eq (add_comm _ _))

theorem amplifierNumerator_even_power_le {q : ℕ} [NeZero q]
    (f : ZMod q → ℝ) (M H : ℕ) (D : Finset ℕ) (V k : ℕ) :
    amplifierNumerator f M H D V ^ (2 * (k + 1)) ≤
      ((H : ℝ) * D.card) ^ (2 * k) * naturalRatioEnergy q M H D *
        ∑ x : ZMod q, naturalShiftSum f V x ^ (2 * (k + 1)) := by
  have hh := weighted_even_power_sum_le (𝒲           : Finset (ZMod q))
    (fun x => (naturalRatioWeight q M H D x : ℝ))
    (fun x => |naturalShiftSum f V x|)
    (fun x _ => 𝒷               _) (fun x _ => abs_nonneg _) k
  have hsum : (∑ x : ZMod q, (naturalRatioWeight q M H D x : ℝ)) =
      (H : ℝ) * D.card := by exact_mod_cast sum_naturalRatioWeight q M H D
  have habs (x : ZMod q) : |naturalShiftSum f V x| ^ (2 * (k + 1)) =
      naturalShiftSum f V x ^ (2 * (k + 1)) := (even_two_mul _).pow_abs _
  simpa only [hsum, habs, amplifierNumerator, naturalRatioEnergy] using hh

end Pollack17.Burgess

end

/- ## The complete Burgess moment for squarefree quadratic characters

Source module `ErdosProblems.Erdos1141.BurgessCompositeMoment`. -/

noncomputable section

namespace Pollack17.Burgess

open scoped BigOperators

theorem productChar_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    {ι : Type*} [Fintype ι] (f : ι → ZMod (primeModulus s)) :
    productChar s hs (∏ i, f i) = ∏ i, productChar s hs (f i) := by
  classical
  simp only [productChar, localChar, qchar, map_prod, ĺ                , Int.cast_prod]
  rw [𝕥               ]

theorem productChar_moment_expansion (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    [NeZero (primeModulus s)] (V n : ℕ) :
    (∑ x : ZMod (primeModulus s), naturalShiftSum (productChar s hs) V x ^ n) =
      ∑ v : Fin n → (𝒜          1 V), ∑ x : ZMod (primeModulus s),
        productChar s hs (∏ i : Fin n, (x + (v i : ℕ))) := by
  rw [𝒸              ]
  apply 𝒥                rfl
  intro x _
  rw [naturalShiftSum, ← Ĭ                , ō                    , Ĉ              ]
  apply 𝒥                rfl
  intro v _
  exact (productChar_prod s hs (fun i : Fin n => x + (v i : ℕ))).symm

noncomputable def gcdKernel (q a b : ℕ) : ℝ :=
  if b ≠ a then (q.gcd (𝓍        a b) : ℝ) else 0

theorem gcdKernel_nonneg (q a b : ℕ) : 0 ≤ gcdKernel q a b := by
  unfold gcdKernel
  split_ifs <;> positivity

theorem sum_gcdKernel_le {q : ℕ} (hq : q ≠ 0) (V : ℕ) (a : 𝒜          1 V) :
    (∑ b : 𝒜          1 V, gcdKernel q a b) ≤ 2 * V * q.divisors.card := by
  rw [ĩ                   (𝒜          1 V) (fun b : ℕ => gcdKernel q a b)]
  simp only [gcdKernel, ← 𝓅                , Ń                ]
  exact_mod_cast sum_gcd_dist_erase_le hq (𝒬.mp              a.property).2

theorem productChar_even_moment_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    [NeZero (primeModulus s)] (V r : ℕ) :
    (∑ x : ZMod (primeModulus s), naturalShiftSum (productChar s hs) V x ^ (2 * r)) ≤
      (V : ℝ) ^ r * (r : ℝ) ^ (2 * r) * primeModulus s +
        ((Stepanov.simpleRootConstant (2 * r) : ℝ) ^ s.card * 𝒦         (primeModulus s)) *
          (2 * r : ℕ) * V * (2 * V * ((primeModulus s).divisors.card : ℝ)) ^ (2 * r - 1) := by
  classical
  let α := 𝒜          1 V
  let q := primeModulus s
  let corr : (Fin (2 * r) → α) → ℝ := fun v =>
    ∑ x : ZMod q, productChar s hs (∏ i : Fin (2 * r), (x + (v i : ℕ)))
  let w : α → α → ℝ := fun a b => gcdKernel q a b
  let C : ℝ := (Stepanov.simpleRootConstant (2 * r) : ℝ) ^ s.card * 𝒦         q
  have hw : ∀ a b : α, 0 ≤ w a b := fun a b => gcdKernel_nonneg q a b
  have hrow : ∀ a : α, (∑ b : α, w a b) ≤ 2 * V * (q.divisors.card : ℝ) :=
    fun a => sum_gcdKernel_le (NeZero.ne q) V a
  have htrivial (v : Fin (2 * r) → α) : corr v ≤ q := by
    calc
      _ ≤ ∑ _x : ZMod q, (1 : ℝ) := 𝒰                 fun x _ =>
        (le_abs_self _).trans (abs_productChar_le_one s hs _)
      _ = _ := by simp
  have hsingle (v : Fin (2 * r) → α) (i : Fin (2 * r))
      (hi : ∀ j, j ≠ i → v j ≠ v i) : corr v ≤ C * starWeight w v i := by
    have hbound := product_correlation_le_gcd s hs (fun j => (v j : ℕ)) i
    have hwprod : starWeight w v i =
        ∏ j ∈ 𝒲.erase           i, (q.gcd (𝓍        (v i) (v j)) : ℝ) := by
      rw [starWeight_eq_prod_erase]
      apply 𝕝                 rfl
      intro j hj
      have hne : (v j : ℕ) ≠ v i := fun h => hi j (𝓜.mp                hj).1 (Subtype.ext h)
      exact if_pos hne
    rw [hwprod]
    exact (le_abs_self (corr v)).trans hbound
  rw [productChar_moment_expansion]
  have h := sum_tuple_correlations_le r corr w hw (𝒷               q)
    (by dsimp [C]; positivity) hrow htrivial hsingle
  simpa only [α, corr, C, q, Č               , 𝔞           , 𝕫                 ] using h

end Pollack17.Burgess

end

/- A singleton specialization of the accepted squarefree fourth moment. -/
namespace OMA.E1140
open Pollack17.Burgess

theorem public_moment_block {p H U V : ℕ} [Fact p.Prime] {δ : ℝ}
    (hH : 0<H) (hU : 0<U) (hV : 0<V) (hUp : U<p)
    (small : 2*(U*H)<p) (fits : U*V≤H) (hδ : 0≤δ)
    (boundary : 2*((U:ℝ)*V)≤δ*H)
    (budget : ((H:ℝ)*U)^2 * (((H:ℝ)*(1+𝒩        U)+U)*((U:ℝ)*(1+𝒩        U))) *
      ((V:ℝ)^2*16*p+(V:ℝ)^4*(256*(Pollack17.Stepanov.simpleRootConstant 4:ℝ))*𝒦         p)
      ≤ (δ*H*U*V)^4)
    (M : ℕ) : |∑ i ∈ 𝒢            H, qchar ((M+i:ℕ):ZMod p)| ≤ 2*δ*H := by
  classical
  let s : Finset ℕ := {p}
  have hp : p.Prime := Fact.out
  have hs : ∀ l∈s, Nat.Prime l := by simpa [s] using hp
  have qeq : primeModulus s = p := by simp [s,primeModulus]
  have qcast : (primeModulus s:ℝ) = p := by exact_mod_cast qeq
  let : NeZero (primeModulus s) := ⟨qeq ▸ hp.ne_zero⟩
  let f := productChar s hs
  have eval (n : ℕ) : f n=qchar (n:ZMod p) := by
    simp only [f,productChar,primeCRT_natCast]
    let j : s := ⟨p,by simp [s]⟩
    rw [ĸ                     j]
    · rfl
    · intro l _ neq
      exact False.elim (neq (Subtype.ext (ľ.mp                    l.2)))
    · intro hj
      exact False.elim (hj (𝓆               j))
  have cd : (primeModulus s).divisors.card=2 := by
    rw [qeq,hp.divisors,Ň                            (by simpa using hp.ne_one.symm),Ņ                    ]
  let D := 𝒜          1 U
  let A := amplifierNumerator f M H D V
  have hc : D.card=U := by simp [D]
  have cop (u : ℕ) (hu : u∈D) : u.Coprime (primeModulus s) := by
    rw [qeq]
    have mem := 𝒬.mp              hu
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt mem.1 (mem.2.trans_lt hUp))).symm
  have unit (u : ℕ) (hu : u∈D) : |f (u:ZMod (primeModulus s))|=1 := by
    rw [eval]
    have nz : (u:ZMod p)≠0 := (𝔸                       u p |>.mpr (by simpa only [qeq] using cop u hu)).ne_zero
    rcases quadraticChar_isQuadratic (ZMod p) (u:ZMod p) with h|h|h
    · exact False.elim (nz (quadraticChar_eq_zero_iff.mp h))
    · simp [qchar,h]
    · simp [qchar,h]
  have moment : (∑ x, naturalShiftSum f V x^4) ≤
      (V:ℝ)^2*16*p+(V:ℝ)^4*(256*(Pollack17.Stepanov.simpleRootConstant 4:ℝ))*𝒦         p := by
    have h := productChar_even_moment_le s hs V 2
    norm_num only [𝖄            ,Nat.reduceSub,𝓻             ,Nat.reducePow] at h
    apply h.trans_eq
    rw [qcast,cd,show s.card=1 by simp [s]]
    push_cast
    ring
  have energy := naturalRatioEnergy_le (M:=M) D (fun _ a => a) cop hH hU (by rwa [qeq])
  have amp4 := amplifierNumerator_even_power_le f M H D V 1
  norm_num only [Nat.reduceAdd,𝖄            ,hc] at amp4
  have ab : A≤δ*H*U*V := by
    apply le_of_pow_le_pow_left₀ (by decide : 4≠0) (by positivity)
    exact amp4.trans ((mul_le_mul (mul_le_mul_of_nonneg_left energy (by positivity)) moment
      (𝓖                 fun _ _ => by positivity) (by
        have : 0≤𝒩        U := 𝓔               (by exact_mod_cast hU)
        positivity)).trans budget)
  have amp := amplified_abs_le f (M:=M) (productChar_mul s hs) (abs_productChar_le_one s hs) D
    (fun _ h => h) cop unit fits
  simp only [hc,eval] at amp
  have uv : 0<(U:ℝ)*V := by positivity
  apply le_of_mul_le_mul_left _ uv
  calc
    _ ≤ A+2*(U:ℝ)*V*(U*V) := amp
    _ ≤ δ*H*U*V+((U:ℝ)*V)*(δ*H) := add_le_add ab (by
      calc
        _ = ((U:ℝ)*V)*(2*(U*V)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left boundary uv.le)
    _ = _ := by ring
end OMA.E1140

/- Rounding three powers of a common real parameter and bounding the Burgess fourth moment. -/
namespace OMA.E1140

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
theorem scale_budget {t C : ℝ} (large : 128 ≤ t) (cpos : 0 ≤ C) (hc : C ≤ t)
    (p : ℕ) (scale : (p:ℝ) = t^512) :
    ∃ H U V : ℕ, 0<H ∧ 0<U ∧ 0<V ∧ U<p ∧ V<p ∧
      2*(U*H)<p ∧ U*V≤H ∧ (H:ℝ)≤t^252 ∧
      2*((U:ℝ)*V) ≤ t⁻¹*H ∧
      ((H:ℝ)*U)^2 * (((H:ℝ)*(1+𝒩        U)+U)*((U:ℝ)*(1+𝒩        U))) *
        ((V:ℝ)^2*16*p+(V:ℝ)^4*C*𝒦         p) ≤ (t⁻¹*H*U*V)^4 := by
  have ht1 : 1 ≤ t := by linarith
  have ht : 0<t := by linarith
  have h2 : 2≤t := by linarith
  have rise {i j : ℕ} (h : i≤j) : t^i≤t^j := pow_le_pow_right₀ ht1 h
  have strong {i j : ℕ} (h : i<j) : t^i<t^j := pow_lt_pow_right₀ (by linarith) h
  have lows (j : ℕ) : t^j ≤ (⌊t^(j+1)⌋₊:ℝ) := by
    have fl := Nat.lt_floor_add_one (t^(j+1))
    have o : 1≤t^j := one_le_pow₀ ht1
    have two : t^j*2≤t^(j+1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  let H := ⌊t^252⌋₊
  let U := ⌊t^64⌋₊
  let V := ⌊t^128⌋₊
  have hH : t^251 ≤ (H:ℝ) := lows 251
  have hU : t^63 ≤ (U:ℝ) := lows 63
  have hV : t^127 ≤ (V:ℝ) := lows 127
  have HH : (H:ℝ) ≤ t^252 := 𝕎            (by positivity)
  have UU : (U:ℝ) ≤ t^64 := 𝕎            (by positivity)
  have VV : (V:ℝ) ≤ t^128 := 𝕎            (by positivity)
  have upos : (0:ℝ)<U := (pow_pos ht 63).trans_le hU
  have log : 1+𝒩        U ≤ t^4 := by
    have l := 𝓨               upos UU
    rw [Real.log_pow] at l
    have l₂ : 1+𝒩        U ≤ t^2 := by
      have ltlog := Real.log_le_sub_one_of_pos ht
      norm_num at l
      nlinarith only [l, ltlog, mul_nonneg ht.le (show 0≤t-64 by linarith)]
    exact l₂.trans (rise (by decide))
  have Lpos : 0≤1+𝒩        U := by
    have uone : (1:ℝ) ≤ U := (one_le_pow₀ ht1).trans hU
    linarith [𝓔               uone]
  have sqrt : 𝒦         p=t^256 := by
    rw [scale,show t^512=(t^256)^2 by ring,ś            (by positivity)]
  have uv : (U:ℝ)*V≤t^192 := by
    calc
      _ ≤ t^64*t^128 := mul_le_mul UU VV (by positivity) (by positivity)
      _ = _ := by ring
  have hu : (H:ℝ)*U≤t^316 := by
    calc
      _ ≤ t^252*t^64 := mul_le_mul HH UU (by positivity) (by positivity)
      _ = _ := by ring
  have δh : t^250 ≤ t⁻¹*(H:ℝ) := by
    calc
      _ = t⁻¹*t^251 := by rw [show t^251=t*t^250 by ring,←mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (inv_nonneg.mpr ht.le)
  refine ⟨H,U,V,by exact_mod_cast (pow_pos ht 251).trans_le hH,by exact_mod_cast upos,
    by exact_mod_cast (pow_pos ht 127).trans_le hV,?_,?_,?_,?_,HH,?_,?_⟩
  · exact_mod_cast UU.trans_lt (scale.symm ▸ strong (by decide : 64<512))
  · exact_mod_cast VV.trans_lt (scale.symm ▸ strong (by decide : 128<512))
  · have s : 2*((U:ℝ)*H) ≤ t^317 := by
      rw [mul_comm (U:ℝ),show t^317=t*t^316 by ring]
      exact mul_le_mul h2 hu (by positivity) ht.le
    exact_mod_cast s.trans_lt (scale.symm ▸ strong (by decide : 317<512))
  · exact_mod_cast uv.trans ((rise (by decide : 192≤251)).trans hH)
  · calc
      _ ≤ t*t^192 := mul_le_mul h2 uv (by positivity) ht.le
      _ = t^193 := by ring
      _ ≤ _ := (rise (by decide : 193≤250)).trans δh
  · have s1 : ((H:ℝ)*U)^2 ≤ t^632 := by
      calc
        _ ≤ (t^316)^2 := pow_le_pow_left₀ (by positivity) hu _
        _ = _ := by ring
    have hl : (H:ℝ)*(1+𝒩        U) ≤ t^256 := by
      calc
        _ ≤ t^252*t^4 := mul_le_mul HH log Lpos (by positivity)
        _ = _ := by ring
    have first : (H:ℝ)*(1+𝒩        U)+U ≤ t^257 := by
      calc
        _ ≤ t^256+t^256 := add_le_add hl (UU.trans (rise (by decide)))
        _ = 2*t^256 := by ring
        _ ≤ t*t^256 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by ring
    have second : (U:ℝ)*(1+𝒩        U) ≤ t^68 := by
      calc
        _ ≤ t^64*t^4 := mul_le_mul UU log Lpos (by positivity)
        _ = _ := by ring
    have s2 : ((H:ℝ)*(1+𝒩        U)+U)*((U:ℝ)*(1+𝒩        U)) ≤ t^325 := by
      calc
        _ ≤ t^257*t^68 := mul_le_mul first second (by positivity) (by positivity)
        _ = _ := by ring
    have v2 : (V:ℝ)^2≤(t^128)^2 := pow_le_pow_left₀ (by positivity) VV _
    have v4 : (V:ℝ)^4≤(t^128)^4 := pow_le_pow_left₀ (by positivity) VV _
    have a : (V:ℝ)^2*16*p≤t^769 := by
      rw [scale]
      calc
        _ ≤ ((t^128)^2*t)*t^512 := by gcongr; linarith
        _ = _ := by ring
    have b : (V:ℝ)^4*C*𝒦         p≤t^769 := by
      rw [sqrt]
      calc
        _ ≤ ((t^128)^4*t)*t^256 := by gcongr
        _ = _ := by ring
    have s3 : (V:ℝ)^2*16*p+(V:ℝ)^4*C*𝒦         p≤t^770 := by
      calc
        _ ≤ t^769+t^769 := add_le_add a b
        _ = 2*t^769 := by ring
        _ ≤ t*t^769 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by ring
    have bot : t^440≤t⁻¹*(H:ℝ)*U*V := by
      calc
        _ = t^250*t^63*t^127 := by ring
        _ ≤ (t⁻¹*(H:ℝ)*U)*V := by gcongr
    calc
      _ ≤ t^632*t^325*t^770 := by gcongr
      _ = t^1727 := by ring
      _ ≤ t^1760 := rise (by decide)
      _ = (t^440)^4 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) bot _
end OMA.E1140

/- Reduction of the discriminant 8p character to a translate of the Legendre character
on each odd residue class modulo 8. The reciprocity calculation follows plby/lean-proofs,
Erdos1140Analytic, commit 8822f7ddef30fadbd92e1c6ab4ed897af356af5e (Apache-2.0). -/
namespace OMA.E1140

theorem odd_progression {p a : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (χ : DirichletCharacter ℂ (8*p))
    (attached : ∀ n : ℕ, χ n = ((if n.Coprime (8*p) then jacobiSym ((2*p:ℕ):ℤ) n else 0 : ℤ):ℂ))
    (ha : Odd a) (ha8 : a < 8) :
    ∃ (w : ℂ) (t : ℕ), ‖w‖ ≤ 1 ∧ ∀ i : ℕ,
      χ (8*i+a : ℕ) = w * ((quadraticChar (ZMod p) ((t+i:ℕ):ZMod p) : ℤ):ℂ) := by
  have hp : p.Prime := Fact.out
  let d : ℤ := jacobiSym 2 a * (-1)^(p/2*(a/2))
  have raw (i : ℕ) : χ (8*i+a:ℕ) =
      (d : ℂ) * ((quadraticChar (ZMod p) ((8*i+a:ℕ) : ZMod p) : ℤ):ℂ) := by
    let k := 8*i+a
    have ko : Odd k := Even.add_odd (by exact ⟨4*i,by ring⟩) ha
    have km : k%8=a := by dsimp [k]; omega
    have cp8 : k.Coprime 8 := by
      rw [show 8=2^3 by decide,Nat.coprime_pow_right_iff (by decide : 0<3)]
      exact 𝔏.mpr                     ko
    change χ (k:ℕ)=_
    rw [attached]
    by_cases c : k.Coprime (8*p)
    · rw [if_pos c]
      have j2 : jacobiSym 2 k = jacobiSym 2 a := by
        calc
          _ = jacobiSym 2 (k%(4*2)) := jacobiSym.mod_right' 2 ko
          _ = _ := by norm_num [km]
      have half : k/2=4*i+a/2 := by dsimp [k]; omega
      have sign : (-1:ℤ)^(p/2*(k/2))=(-1:ℤ)^(p/2*(a/2)) := by
        rw [half,Nat.mul_add,pow_add]
        have e : Even (p/2*(4*i)) := ⟨p/2*(2*i),by ring⟩
        rw [e.neg_one_pow,one_mul]
      have qr := jacobiSym.quadratic_reciprocity (a:=p) (b:=k) (hp.odd_of_ne_two hp2) ko
      have leg : jacobiSym (k:ℤ) p = quadraticChar (ZMod p) (k:ZMod p) := by
        rw [← jacobiSym.legendreSym.to_jacobiSym]; simp [legendreSym]
      change ((jacobiSym ((2*p:ℕ):ℤ) k:ℤ):ℂ) = (d:ℂ)*((quadraticChar (ZMod p) (k:ZMod p):ℤ):ℂ)
      rw [show ((2*p:ℕ):ℤ)=2*(p:ℤ) by norm_num,jacobiSym.mul_left,j2,qr,sign,leg]
      dsimp [d]
      push_cast
      ring
    · rw [if_neg c]
      have div : p ∣ k := by
        by_contra nd
        exact c (𝓧.mpr                         ⟨cp8,(hp.coprime_iff_not_dvd.mpr nd).symm⟩)
      have kz : (k:ZMod p)=0 := (Ŗ                        k p).mpr div
      change ((0:ℤ):ℂ) = (d:ℂ)*((quadraticChar (ZMod p) (k:ZMod p):ℤ):ℂ)
      simp [kz]
  have cop8 : Nat.Coprime 8 p := by
    rw [show 8=2^3 by decide,Nat.coprime_pow_left_iff (by decide : 0<3)]
    exact (𝔏.mpr                     (hp.odd_of_ne_two hp2)).symm
  have eight : (8 : ZMod p) ≠ 0 := (𝔸                       8 p |>.mpr cop8).ne_zero
  let t := ((8:ZMod p)⁻¹*a).val
  let u : ℤ := quadraticChar (ZMod p) 8
  refine ⟨(d:ℂ)*(u:ℂ),t,?_,?_⟩
  · have hd : ‖(d:ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy 2 a with h|h|h <;> simp [d,h,norm_pow]
    have hu : ‖(u:ℂ)‖ ≤ 1 := by
      rcases quadraticChar_isQuadratic (ZMod p) 8 with h|h|h <;> simp [u,h]
    rw [norm_mul]
    exact (mul_le_mul hd hu (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro i
    have shift : ((8*i+a:ℕ):ZMod p) = 8*((t+i:ℕ):ZMod p) := by
      simp only [𝓓           ,𝓃           ,𝓻             ,t,𝓮                    ]
      rw [mul_add,←mul_assoc,mul_inv_cancel₀ eight,one_mul,add_comm]
    rw [raw,shift,map_mul,Int.cast_mul]
    simp [u,mul_assoc]

end OMA.E1140

/- Completion of a prefix by consecutive blocks of a single fixed length. -/
namespace OMA.E1140

theorem prefix_of_equal_blocks {E : Type*} [SeminormedAddCommGroup E] (f : ℕ → E)
    {L : ℕ} (hL : 0 < L) {δ : ℝ} (hδ : 0 ≤ δ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (block : ∀ k : ℕ, ‖∑ i ∈ 𝒢            L, f (k*L+i+1)‖ ≤ δ*(L:ℝ))
    (m : ℕ) : ‖∑ i ∈ 𝒢            m, f (i+1)‖ ≤ δ*(m:ℝ)+(L:ℝ) := by
  have blocks (k : ℕ) : ‖∑ i ∈ 𝒢            (k*L), f (i+1)‖ ≤ δ*((k*L:ℕ):ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,𝓛                   ,𝓓           ,mul_add]
      exact (norm_add_le _ _).trans (add_le_add ih (block k))
  let k := m/L
  let r := m%L
  have eqm : k*L+r=m := Nat.div_add_mod' _ _
  have rl : r≤L := (𝕨          _ hL).le
  have tail : ‖∑ i ∈ 𝒢            r, f (k*L+i+1)‖ ≤ (r:ℝ) := by
    calc
      _ ≤ ∑ i ∈ 𝒢            r, ‖f (k*L+i+1)‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ 𝒢            r, (1:ℝ) := 𝒰                 fun i _ => hf _
      _ = _ := by simp
  rw [←eqm,𝓛                   ]
  exact (norm_add_le _ _).trans (add_le_add ((blocks k).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast 𝕻                (k*L) r) hδ))
    (tail.trans (by exact_mod_cast rl)))

/-- Separate an interval into its eight residue classes. -/
theorem by_eight {E : Type*} [AddCommMonoid E] (f : ℕ → E) (H : ℕ) :
    (∑ k ∈ 𝒢            (8*H), f k) =
        ∑ a ∈ 𝒢            8, ∑ i ∈ 𝒢            H, f (8*i+a) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Nat.mul_succ,𝓛                   ,ih]
    simp_rw [ě                     (n:=H)]
    rw [𝒿                     ]

end OMA.E1140

/- Lifting uniform Legendre block cancellation to the character of discriminant 8p. -/
namespace OMA.E1140
open Pollack17.Burgess

theorem attached_of_prime_block {p H : ℕ} [Fact p.Prime] (hp2 : p≠2) (hH : 0<H)
    {δ : ℝ} (hd : 0≤δ) (χ : DirichletCharacter ℂ (8*p))
    (attached : ∀ n : ℕ, χ n = ((if n.Coprime (8*p) then jacobiSym ((2*p:ℕ):ℤ) n else 0 : ℤ):ℂ))
    (prime : ∀ M : ℕ, |∑ j ∈ 𝒢            H, qchar ((M+j:ℕ):ZMod p)| ≤ δ*H)
    (m : ℕ) : ‖∑ j ∈ 𝒢            m, χ (j+1:ℕ)‖ ≤ δ*m+8*(H:ℝ) := by
  have residue (k a : ℕ) (ha : a<8) :
      ‖∑ i ∈ 𝒢            H, χ (k*(8*H)+(8*i+a)+1:ℕ)‖ ≤ δ*(H:ℝ) := by
    by_cases odd : Odd (a+1)
    · have aa : a+1<8 := by rcases odd with ⟨v,hv⟩; omega
      obtain ⟨w,t,hw,tw⟩ := odd_progression hp2 χ attached odd aa
      have eq : (∑ i ∈ 𝒢            H, χ (k*(8*H)+(8*i+a)+1:ℕ)) =
          w*((∑ i ∈ 𝒢            H, qchar ((t+k*H+i:ℕ):ZMod p)):ℝ) := by
        rw [𝕓                 ,𝒵             ]
        apply 𝒥                rfl
        intro i _
        rw [show k*(8*H)+(8*i+a)+1=8*(k*H+i)+(a+1) by ring, tw, ←Nat.add_assoc]
        simp only [qchar,đ                     ]
      rw [eq,norm_mul,𝕚                ,𝒻               ]
      exact (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans (by simpa using prime (t+k*H))
    · have ev : Even (a+1) := Nat.not_odd_iff_even.mp odd
      have ez (i : ℕ) : χ (k*(8*H)+(8*i+a)+1:ℕ)=0 := by
        let n := k*(8*H)+(8*i+a)+1
        have e : Even n := by obtain ⟨v,hv⟩ := ev; exact ⟨k*(4*H)+4*i+v,by dsimp [n]; ring_nf at hv ⊢; omega⟩
        have notcop : ¬ n.Coprime (8*p) := by
          intro h
          have ho := 𝔏.mp                     (h.coprime_dvd_right
            (show 2∣8*p by exact ⟨4*p,by ring⟩))
          exact (Nat.not_even_iff_odd.mpr ho) e
        simpa only [if_neg notcop,Int.cast_zero] using attached n
      simp only [ez,𝔹                    ,norm_zero]
      positivity
  have blocks (k : ℕ) : ‖∑ i ∈ 𝒢            (8*H), χ (k*(8*H)+i+1:ℕ)‖ ≤ δ*((8*H:ℕ):ℝ) := by
    rw [by_eight (fun i => χ (k*(8*H)+i+1:ℕ)) H]
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ 𝒢            8, δ*(H:ℝ) := 𝒰                 (fun a ha => residue k a (𝒾.mp                ha))
      _ = _ := by simp; ring
  simpa using prefix_of_equal_blocks (fun n : ℕ => χ n) (𝓼           (by decide) hH) hd
    (fun n => χ.norm_le_one n) blocks m

end OMA.E1140

/- Power-saving prefix estimate for quadratic characters of discriminant 8p. -/
open Filter
namespace OMA.E1140

theorem attached_prefixes :
    ∀ᶠ p : ℕ in atTop, ∀ (_hp : p.Prime) [NeZero (8*p)] (χ : DirichletCharacter ℂ (8*p)),
    (∀ n : ℕ, χ n = ((if n.Coprime (8*p) then jacobiSym ((2*p:ℕ):ℤ) n else 0 : ℤ):ℂ)) →
    ∀ m : ℕ, ‖∑ i ∈ 𝒢            m, χ (i+1:ℕ)‖ ≤
      8*(p:ℝ)^(-(1/512:ℝ))*m + 48*(p:ℝ)^(63/128:ℝ) := by
  let C : ℝ := 256*(Pollack17.Stepanov.simpleRootConstant 4 : ℝ)
  have go := (tendsto_rpow_atTop (show 0<(1/512:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [go.eventually_ge_atTop (max 128 C),eventually_ge_atTop 3] with p grow p3
  intro hp _ χ att m
  let : Fact p.Prime := ⟨hp⟩
  let t := (p:ℝ)^(1/512:ℝ)
  change max 128 C ≤ t at grow
  have hp0 : (0:ℝ)≤p := 𝒷               _
  have growpow (n : ℕ) : t^n = (p:ℝ)^((1/512:ℝ)*n) :=
    (Real.rpow_mul_natCast hp0 _ n).symm
  have s : (p:ℝ)=t^512 := by rw [growpow]; norm_num
  have h252 : t^252 = (p:ℝ)^(63/128:ℝ) := by rw [growpow]; norm_num
  have neg : t⁻¹ = (p:ℝ)^(-(1/512:ℝ)) := (Real.rpow_neg hp0 _).symm
  obtain ⟨H,U,V,hH,hU,hV,hUp,_hVp,small,fits,HH,boundary,budget⟩ :=
    scale_budget ((le_max_left _ _).trans grow) (show 0≤C by dsimp [C];positivity)
      ((le_max_right _ _).trans grow) p s
  have td : 0≤t⁻¹ := inv_nonneg.mpr (𝔤                hp0 _)
  have blocks := public_moment_block hH hU hV hUp small fits td boundary budget
  have hprefix := attached_of_prime_block (by omega : p≠2) hH
    (mul_nonneg (by norm_num : (0:ℝ)≤2) td) χ att blocks m
  calc
    _ ≤ (2*t⁻¹)*(m:ℝ)+8*(H:ℝ) := hprefix
    _ ≤ (8*t⁻¹)*(m:ℝ)+48*t^252 := by gcongr <;> norm_num
    _ = _ := by rw [neg,h252]

end OMA.E1140

/-
Siegel's lower bound for quadratic L-values in Pollack's Theorem 1.3.
Adapted from the Pollack17 development imported by Boris Alexeev in plby/lean-proofs,
whose enclosing formalization credits GPT-5.4 Pro and Yuta Oriike,
commit 8822f7ddef30fadbd92e1c6ab4ed897af356af5e, and the BoundedGaps
contributors, frenzymath/FormalPantheon (Apache License 2.0), commit ffbb65c21afc8a36ace67720f1b0df1c63d26bd1.
-/

/- ## Primitive Gauss sums on `ZMod`

Source module `BoundedGaps.BombieriVinogradov.Analytic.PrimitiveGaussSum`. -/

noncomputable section

namespace BoundedGaps.Maynard

open scoped BigOperators

open AddChar Finset

private theorem PrimitiveGaussSum_sum_star_mul_dft {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ k : ZMod q, star (𝕽        f k) * 𝕽        f k) =
      (q : ℂ) * ∑ j : ZMod q, star (f j) * f j := by
  classical
  have hstar (x : ZMod q) :
      star (𝒞               x) = 𝒞               (-x) := by
    simpa only [𝕞               ] using
      (AddChar.map_neg_eq_conj 𝒞               x).symm
  simp only [𝕾             , smul_eq_mul, star_sum, star_mul]
  simp_rw [hstar]
  simp only [neg_neg]
  simp_rw [𝓫             , 𝒵             ]
  rw [𝒸              ]
  apply 𝒥                rfl
  intro j _
  rw [𝒸              ]
  have hsummand (i k : ZMod q) :
      star (f j) * 𝒞               (j * k) *
          (𝒞               (-(i * k)) * f i) =
        (star (f j) * f i) * 𝒞               (k * (j - i)) := by
    calc
      _ = (star (f j) * f i) *
          (𝒞               (j * k) * 𝒞               (-(i * k))) := by ring
      _ = (star (f j) * f i) *
          𝒞               (j * k + -(i * k)) := by rw [map_add_eq_mul]
      _ = _ := by
        rw [show j * k + -(i * k) = k * (j - i) by ring]
  simp_rw [hsummand, ← 𝒵             ]
  simp_rw [AddChar.sum_mulShift (ψ := 𝒞              ) _
    (ŗ                           q)]
  simp only [sub_eq_zero, 𝖊        , Nat.cast_ite, 𝔀            ,
    mul_ite, mul_zero]
  simp [eq_comm]
  ring

theorem sum_norm_sq_dft {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ k : ZMod q, ‖𝕽        f k‖ ^ 2) =
      (q : ℝ) * ∑ j : ZMod q, ‖f j‖ ^ 2 := by
  have h := PrimitiveGaussSum_sum_star_mul_dft f
  rw [𝕞               ] at h
  simp_rw [← ę                              ,
    Ę                        ] at h
  exact_mod_cast h

theorem sum_norm_sq_dirichletCharacter {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    (∑ j : ZMod q, ‖χ j‖ ^ 2) = (𝓩           q : ℝ) := by
  classical
  calc
    (∑ j : ZMod q, ‖χ j‖ ^ 2) =
        ∑ j : ZMod q, if IsUnit j then 1 else 0 := by
      apply 𝒥                rfl
      intro j _
      by_cases hj : IsUnit j
      · have hnorm : ‖χ j‖ = 1 := by
          rw [← hj.unit_spec]
          exact χ.unit_norm_eq_one hj.unit
        simp [hj, hnorm]
      · simp [hj, χ.map_nonunit hj]
    _ = (((𝒲           : Finset (ZMod q)).filter IsUnit).card : ℝ) := by
      simp
    _ = ((𝓇            (ZMod q)ˣ : ℕ) : ℝ) := by
      congr 1
      calc
        ((𝒲           : Finset (ZMod q)).filter IsUnit).card =
            (𝒲.map           ⟨((↑) : (ZMod q)ˣ → ZMod q),
              Units.val_injective⟩).card := by
          congr 1
          ext j
          simp [IsUnit]
        _ = 𝓇            (ZMod q)ˣ := by simp
    _ = (𝓩           q : ℝ) := by rw [ř                         ]

theorem norm_gaussSum_stdAddChar_of_isPrimitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ‖gaussSum χ 𝒞‖               = 𝒦         q := by
  have hmassNeg :
      (∑ k : ZMod q, ‖χ⁻¹ (-k)‖ ^ 2) = (𝓩           q : ℝ) := by
    calc
      _ = ∑ k : ZMod q, ‖χ⁻¹ k‖ ^ 2 :=
        Equiv.sum_comp (Equiv.neg (ZMod q)) (fun k ↦ ‖χ⁻¹ k‖ ^ 2)
      _ = (𝓩           q : ℝ) := sum_norm_sq_dirichletCharacter χ⁻¹
  have hparseval := sum_norm_sq_dft (f := fun j ↦ χ j)
  simp_rw [hχ.fourierTransform_eq_inv_mul_gaussSum, norm_mul, mul_pow] at hparseval
  rw [← 𝓫             , hmassNeg,
    sum_norm_sq_dirichletCharacter χ] at hparseval
  have htotient : (𝓩           q : ℝ) ≠ 0 := by
    exact_mod_cast (𝓈            (Nat.totient_pos.mpr
      (𝓂                  (NeZero.ne q))))
  have hsquare : ‖gaussSum χ 𝒞‖               ^ 2 = (q : ℝ) := by
    apply mul_left_cancel₀ htotient
    calc
      (𝓩           q : ℝ) * ‖gaussSum χ 𝒞‖               ^ 2 =
          (q : ℝ) * 𝓩           q := hparseval
      _ = (𝓩           q : ℝ) * q := by ring
  nlinarith [𝔗            (𝒷               q),
    norm_nonneg (gaussSum χ 𝒞              ), 𝓣                (q : ℝ)]

theorem primitive_fourier_expansion {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (n : ZMod q) :
    (∑ a : ZMod q, χ⁻¹ a * 𝒞               (a * n)) =
      χ n * gaussSum χ⁻¹ 𝒞               := by
  have hχinv : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hχ
  have hfourier := hχinv.fourierTransform_eq_inv_mul_gaussSum (-n)
  simpa only [𝕾             , smul_eq_mul, mul_neg, neg_neg, inv_inv,
    mul_comm] using hfourier

theorem primitive_fourier_expansion_div {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (n : ZMod q) :
    χ n = (∑ a : ZMod q, χ⁻¹ a * 𝒞               (a * n)) /
      gaussSum χ⁻¹ 𝒞               := by
  have hχinv : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hχ
  have hnorm := norm_gaussSum_stdAddChar_of_isPrimitive χ⁻¹ hχinv
  have hgauss : gaussSum χ⁻¹ 𝒞               ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnorm
    have hqpos : (0 : ℝ) < q := by
      exact_mod_cast 𝓂                  (NeZero.ne q)
    nlinarith [𝔒.2             hqpos]
  rw [primitive_fourier_expansion χ hχ n,
    mul_div_cancel_right₀ _ hgauss]

end BoundedGaps.Maynard

end


/- ## Abel continuation for nonprincipal Dirichlet L-functions

Source module `BoundedGaps.BombieriVinogradov.Analytic.DirichletLFunctionAbelContinuation`. -/

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set

open scoped BigOperators Real Topology

namespace BoundedGaps.Maynard

private noncomputable def DirichletLFunctionAbelContinuation_characterPrefixTail
    {q : ℕ} (chi : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
  (Ioi (1 : ℝ)).indicator
    (fun u ↦ ∑ k ∈ 𝒜          1 ⌊u⌋₊, chi (k : ZMod q)) y

private lemma DirichletLFunctionAbelContinuation_measurable_characterPrefixTail
    {q : ℕ} (chi : DirichletCharacter ℂ q) :
    Measurable (DirichletLFunctionAbelContinuation_characterPrefixTail chi) := by
  apply Measurable.indicator _ measurableSet_Ioi
  exact
    (measurable_of_countable
      (fun n : ℕ ↦ ∑ k ∈ 𝒜          1 n, chi (k : ZMod q))).comp
      Nat.measurable_floor

private lemma DirichletLFunctionAbelContinuation_norm_characterPrefixTail_le
    {q : ℕ} (chi : DirichletCharacter ℂ q) (C : ℝ) (hC : 0 ≤ C)
    (hprefix : ∀ n : ℕ,
      ‖∑ k ∈ 𝒜          1 n, chi (k : ZMod q)‖ ≤ C)
    (y : ℝ) :
    ‖DirichletLFunctionAbelContinuation_characterPrefixTail chi y‖ ≤ C := by
  by_cases hy : y ∈ Ioi (1 : ℝ)
  · rw [DirichletLFunctionAbelContinuation_characterPrefixTail, indicator_of_mem hy]
    exact hprefix ⌊y⌋₊
  · rw [DirichletLFunctionAbelContinuation_characterPrefixTail, indicator_of_notMem hy, norm_zero]
    exact hC

private lemma DirichletLFunctionAbelContinuation_locallyIntegrable_characterPrefixTail
    {q : ℕ} (chi : DirichletCharacter ℂ q) (C : ℝ) (hC : 0 ≤ C)
    (hprefix : ∀ n : ℕ,
      ‖∑ k ∈ 𝒜          1 n, chi (k : ZMod q)‖ ≤ C) :
    LocallyIntegrableOn (DirichletLFunctionAbelContinuation_characterPrefixTail chi) (Ioi 0) := by
  have hnormScale : ‖((C : ℝ) : ℂ)‖ = C := by
    rw [norm_real, 𝒻               , abs_of_nonneg hC]
  refine ((locallyIntegrable_const ((C : ℝ) : ℂ)).locallyIntegrableOn
      (Ioi 0)).mono
      (DirichletLFunctionAbelContinuation_measurable_characterPrefixTail chi).aestronglyMeasurable ?_
  filter_upwards with y
  rw [hnormScale]
  exact DirichletLFunctionAbelContinuation_norm_characterPrefixTail_le chi C hC hprefix y

private lemma DirichletLFunctionAbelContinuation_characterPrefixTail_isBigO_atTop
    {q : ℕ} (chi : DirichletCharacter ℂ q) (C : ℝ) (hC : 0 ≤ C)
    (hprefix : ∀ n : ℕ,
      ‖∑ k ∈ 𝒜          1 n, chi (k : ZMod q)‖ ≤ C) :
    DirichletLFunctionAbelContinuation_characterPrefixTail chi =O[atTop] (fun y : ℝ ↦ y ^ (-(0 : ℝ))) := by
  refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun y ↦ ?_⟩
  simpa using DirichletLFunctionAbelContinuation_norm_characterPrefixTail_le chi C hC hprefix y

private lemma DirichletLFunctionAbelContinuation_characterPrefixTail_isBigO_nhdsGT_zero
    {q : ℕ} (chi : DirichletCharacter ℂ q) (b : ℝ) :
    DirichletLFunctionAbelContinuation_characterPrefixTail chi =O[𝓝[>] 0] (fun y : ℝ ↦ y ^ (-b)) := by
  have hlt : ∀ᶠ y : ℝ in 𝓝[>] 0, y < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [hlt] with y hy
  simp [DirichletLFunctionAbelContinuation_characterPrefixTail, not_lt.mpr hy.le]

private lemma DirichletLFunctionAbelContinuation_differentiableAt_characterPrefixMellin_neg
    {q : ℕ} (chi : DirichletCharacter ℂ q) (C : ℝ) (hC : 0 ≤ C)
    (hprefix : ∀ n : ℕ,
      ‖∑ k ∈ 𝒜          1 n, chi (k : ZMod q)‖ ≤ C)
    {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun w ↦ mellin (DirichletLFunctionAbelContinuation_characterPrefixTail chi) (-w)) s := by
  have hm : DifferentiableAt ℂ (mellin (DirichletLFunctionAbelContinuation_characterPrefixTail chi)) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow
      (a := 0) (b := (-s).re - 1)
      (DirichletLFunctionAbelContinuation_locallyIntegrable_characterPrefixTail chi C hC hprefix)
      (DirichletLFunctionAbelContinuation_characterPrefixTail_isBigO_atTop chi C hC hprefix) ?_
      (DirichletLFunctionAbelContinuation_characterPrefixTail_isBigO_nhdsGT_zero chi ((-s).re - 1)) ?_
    · simpa using (neg_lt_zero.mpr hs)
    · linarith
  exact hm.comp s differentiableAt_id.neg

private lemma DirichletLFunctionAbelContinuation_characterPrefixMellin_neg_eq_integral
    {q : ℕ} (chi : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (DirichletLFunctionAbelContinuation_characterPrefixTail chi) (-s) =
      ∫ y in Ioi (1 : ℝ),
        (∑ k ∈ 𝒜          1 ⌊y⌋₊, chi (k : ZMod q)) *
          (y : ℂ) ^ (-(s + 1)) := by
  rw [mellin]
  simp only [smul_eq_mul]
  calc
    (∫ y : ℝ in Ioi 0,
        (y : ℂ) ^ (-s - 1) * DirichletLFunctionAbelContinuation_characterPrefixTail chi y) =
        ∫ y : ℝ in Ioi 0, (Ioi (1 : ℝ)).indicator
          (fun u ↦ (u : ℂ) ^ (-s - 1) *
            ∑ k ∈ 𝒜          1 ⌊u⌋₊, chi (k : ZMod q)) y := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      by_cases hy : y ∈ Ioi (1 : ℝ)
      · simp [DirichletLFunctionAbelContinuation_characterPrefixTail, hy]
      · simp [DirichletLFunctionAbelContinuation_characterPrefixTail, hy]
    _ = ∫ y : ℝ in Ioi 0 ∩ Ioi 1,
        (y : ℂ) ^ (-s - 1) *
          (∑ k ∈ 𝒜          1 ⌊y⌋₊, chi (k : ZMod q)) := by
      rw [setIntegral_indicator measurableSet_Ioi]
    _ = ∫ y : ℝ in Ioi 1,
        (y : ℂ) ^ (-s - 1) *
          (∑ k ∈ 𝒜          1 ⌊y⌋₊, chi (k : ZMod q)) := by
      rw [Ioi_inter_Ioi, max_eq_right zero_le_one]
    _ = ∫ y : ℝ in Ioi 1,
        (∑ k ∈ 𝒜          1 ⌊y⌋₊, chi (k : ZMod q)) *
          (y : ℂ) ^ (-(s + 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]

private lemma DirichletLFunctionAbelContinuation_characterPartialSums_isBigO_atTop
    {q : ℕ} (chi : DirichletCharacter ℂ q) (C : ℝ)
    (hprefix : ∀ n : ℕ,
      ‖∑ k ∈ 𝒜          1 n, chi (k : ZMod q)‖ ≤ C) :
    (fun n : ℕ ↦ ∑ k ∈ 𝒜          1 n, chi (k : ZMod q)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ)) := by
  refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun n ↦ ?_⟩
  simpa using hprefix n

private lemma DirichletLFunctionAbelContinuation_LFunction_eq_characterPrefixMellin_of_one_lt_re
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (C : ℝ)
    (hprefix : ∀ n : ℕ,
      ‖∑ k ∈ 𝒜          1 n, chi (k : ZMod q)‖ ≤ C)
    {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction chi s =
      s * mellin (DirichletLFunctionAbelContinuation_characterPrefixTail chi) (-s) := by
  calc
    DirichletCharacter.LFunction chi s = LSeries (chi ·) s :=
      DirichletCharacter.LFunction_eq_LSeries chi hs
    _ = s * ∫ y in Ioi (1 : ℝ),
        (∑ k ∈ 𝒜          1 ⌊y⌋₊, chi (k : ZMod q)) *
          (y : ℂ) ^ (-(s + 1)) :=
      LSeries_eq_mul_integral (chi ·) (r := 0) le_rfl (zero_lt_one.trans hs)
        (DirichletCharacter.LSeriesSummable_of_one_lt_re chi hs)
        (DirichletLFunctionAbelContinuation_characterPartialSums_isBigO_atTop chi C hprefix)
    _ = s * mellin (DirichletLFunctionAbelContinuation_characterPrefixTail chi) (-s) := by
      rw [DirichletLFunctionAbelContinuation_characterPrefixMellin_neg_eq_integral]

theorem LFunction_eq_abelIntegral_of_prefixBound
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    (C : ℝ)
    (hprefix : ∀ n : ℕ,
      ‖∑ k ∈ 𝒜          1 n, chi (k : ZMod q)‖ ≤ C)
    (s : ℂ) (hs : 0 < s.re) :
    DirichletCharacter.LFunction chi s =
      s * ∫ y in Set.Ioi (1 : ℝ),
        (∑ k ∈ 𝒜          1 ⌊y⌋₊, chi (k : ZMod q)) *
          (y : ℂ) ^ (-(s + 1)) := by
  have hC : 0 ≤ C := by
    simpa using hprefix 0
  let U : Set ℂ := {w | 0 < w.re}
  have hUOpen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUPre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hLeft :
      AnalyticOnNhd ℂ (DirichletCharacter.LFunction chi) U :=
    (DirichletCharacter.differentiable_LFunction hchi).differentiableOn.analyticOnNhd hUOpen
  have hRight : AnalyticOnNhd ℂ
      (fun w ↦ w * mellin (DirichletLFunctionAbelContinuation_characterPrefixTail chi) (-w)) U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hUOpen
    exact (differentiableAt_id.mul
      (DirichletLFunctionAbelContinuation_differentiableAt_characterPrefixMellin_neg chi C hC hprefix hw)).differentiableWithinAt
  have hEq : EqOn (DirichletCharacter.LFunction chi)
      (fun w ↦ w * mellin (DirichletLFunctionAbelContinuation_characterPrefixTail chi) (-w)) U := by
    refine hLeft.eqOn_of_preconnected_of_eventuallyEq hRight hUPre
      (show (2 : ℂ) ∈ U by simp [U]) ?_
    refine eventually_of_mem
      ((isOpen_lt continuous_const continuous_re).mem_nhds
        (show 1 < (2 : ℂ).re by norm_num)) ?_
    intro w hw
    exact DirichletLFunctionAbelContinuation_LFunction_eq_characterPrefixMellin_of_one_lt_re chi C hprefix hw
  rw [hEq hs]
  change s * mellin (DirichletLFunctionAbelContinuation_characterPrefixTail chi) (-s) = _
  rw [DirichletLFunctionAbelContinuation_characterPrefixMellin_neg_eq_integral]

end BoundedGaps.Maynard

end


/- ## Standard additive characters on translated integer intervals

Source module `BoundedGaps.BombieriVinogradov.Analytic.StandardAddCharInterval`. -/

noncomputable section

namespace BoundedGaps.Maynard

open scoped BigOperators

open AddChar Finset

private theorem StandardAddCharInterval_sum_Ioc_int_eq_sum_range_add_succ
    {A : Type*} [AddCommMonoid A] (f : ℤ → A) (M : ℤ) (N : ℕ) :
    (∑ m ∈ 𝒱          M (M + (N : ℤ)), f m) =
      ∑ n ∈ 𝒢            N, f (M + (n + 1 : ℕ)) := by
  rw [Int.Ioc_eq_finset_map, 𝕰             ]
  simp only [Function.Embedding.trans_apply, 𝕆                      ,
    addLeftEmbedding_apply]
  congr 1
  · simp
  · funext n
    congr 1
    push_cast
    ring

private theorem StandardAddCharInterval_stdAddChar_mul_int_add_succ {q : ℕ} [NeZero q]
    (a : ZMod q) (M : ℤ) (n : ℕ) :
    𝒞               (a * ((M + ((n + 1 : ℕ) : ℤ) : ℤ) : ZMod q)) =
      𝒞               (a * ((M + 1 : ℤ) : ZMod q)) *
        𝒞               a ^ n := by
  rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  simp only [nsmul_eq_mul]
  ring

private theorem StandardAddCharInterval_stdAddChar_ne_one_of_ne_zero
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    𝒞               a ≠ 1 := by
  intro h
  apply ha
  apply Ř                        
  simpa only [AddChar.map_zero_eq_one] using h

private theorem StandardAddCharInterval_norm_stdAddChar_sub_one_eq_two_mul_abs_sin
    {q : ℕ} [NeZero q] (a : ZMod q) :
    ‖𝒞               a - 1‖ =
      2 * |𝓌        (Real.pi * (a.val : ℝ) / (q : ℝ))| := by
  rw [← 𝓮                     a]
  rw [show (a.val : ZMod q) = ((a.val : ℤ) : ZMod q) by simp,
    œ                  ]
  simp only [𝔅               ]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (q : ℂ) =
      Complex.I * ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) by
        push_cast
        ring]
  rw [Ė                                    ]
  simp only [show (2 * Real.pi * (a.val : ℝ) / (q : ℝ)) / 2 =
    Real.pi * (a.val : ℝ) / (q : ℝ) by ring]
  rw [𝒻               , abs_mul]
  norm_num

theorem sum_stdAddChar_Ioc_eq_geometric
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0)
    (M : ℤ) (N : ℕ) :
    (∑ n ∈ 𝒱          M (M + (N : ℤ)),
      𝒞               (a * (n : ZMod q))) =
      𝒞               (a * ((M + 1 : ℤ) : ZMod q)) *
        ((1 - 𝒞               (a * (N : ZMod q))) /
          (1 - 𝒞               a)) := by
  rw [StandardAddCharInterval_sum_Ioc_int_eq_sum_range_add_succ]
  simp_rw [StandardAddCharInterval_stdAddChar_mul_int_add_succ]
  rw [← 𝒵             , geom_sum_eq (StandardAddCharInterval_stdAddChar_ne_one_of_ne_zero ha)]
  have hpow : 𝒞               (a * (N : ZMod q)) =
      𝒞               a ^ N := by
    rw [show a * (N : ZMod q) = N • a by ring,
      AddChar.map_nsmul_eq_pow]
  rw [hpow]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv,
    show 𝒞               a - 1 = -(1 - 𝒞               a) by ring,
    inv_neg]
  ring

theorem norm_sum_stdAddChar_Ioc_le_inv_sin
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ 𝒱          M (M + (N : ℤ)),
      𝒞               (a * (n : ZMod q))‖ ≤
      (𝓌        (Real.pi * (a.val : ℝ) / (q : ℝ)))⁻¹ := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast 𝓂                  (NeZero.ne q)
  have havalpos : (0 : ℝ) < a.val := by
    exact_mod_cast 𝓂                  ((𝔣                a).mpr ha)
  have hanglepos : 0 < Real.pi * (a.val : ℝ) / (q : ℝ) :=
    div_pos (mul_pos 𝕔           havalpos) hqpos
  have hanglelt : Real.pi * (a.val : ℝ) / (q : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hqpos]
    have havallt : (a.val : ℝ) < q := by exact_mod_cast a.val_lt
    nlinarith [𝕔          ]
  have hsin : 0 < 𝓌        (Real.pi * (a.val : ℝ) / (q : ℝ)) :=
    ş                            hanglepos hanglelt
  have hnum : ‖1 - 𝒞               (a * (N : ZMod q))‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖𝒞               (a * (N : ZMod q))‖ :=
        norm_sub_le _ _
      _ = 2 := by rw [AddChar.norm_apply]; norm_num
  have hdenom : ‖1 - 𝒞               a‖ =
      2 * 𝓌        (Real.pi * (a.val : ℝ) / (q : ℝ)) := by
    rw [show (1 : ℂ) - 𝒞               a =
      -(𝒞               a - 1) by ring, norm_neg,
      StandardAddCharInterval_norm_stdAddChar_sub_one_eq_two_mul_abs_sin,
      abs_of_pos hsin]
  rw [sum_stdAddChar_Ioc_eq_geometric ha, norm_mul,
    AddChar.norm_apply, one_mul, norm_div, hdenom]
  calc
    ‖1 - 𝒞               (a * (N : ZMod q))‖ /
        (2 * 𝓌        (Real.pi * (a.val : ℝ) / (q : ℝ))) ≤
        2 / (2 * 𝓌        (Real.pi * (a.val : ℝ) / (q : ℝ))) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = (𝓌        (Real.pi * (a.val : ℝ) / (q : ℝ)))⁻¹ := by
      field_simp

end BoundedGaps.Maynard

end


/- ## Primitive character sums on translated integer intervals

Source module `BoundedGaps.BombieriVinogradov.Analytic.PrimitiveCharacterInterval`. -/

noncomputable section

namespace BoundedGaps.Maynard

open scoped BigOperators

open AddChar Finset

private theorem PrimitiveCharacterInterval_sum_zmod_erase_zero_eq_sum_Ico_val
    {q : ℕ} [NeZero q]
    {A : Type*} [AddCommMonoid A] (f : ZMod q → A) :
    (∑ a ∈ 𝒲.erase           (0 : ZMod q), f a) =
      ∑ a ∈ 𝒳          1 q, f (a : ZMod q) := by
  classical
  apply ğ               (fun a : ZMod q => a.val)
  · intro a ha
    have ha0 : a ≠ 0 := (𝓜.mp                ha).1
    exact 𝓉.mpr              ⟨ő.mpr            ha0, a.val_lt⟩
  · exact (Œ                  q).injOn
  · intro b hb
    have hbmem := 𝓉.mp              hb
    refine ⟨(b : ZMod q), ?_, ?_⟩
    · apply 𝓜.mpr               
      refine ⟨?_, 𝓆               _⟩
      apply (𝔣                _).mp
      rw [𝓳                   hbmem.2]
      exact 𝓈            hbmem.1
    · exact 𝓳                   hbmem.2
  · intro a ha
    rw [𝓮                    ]

theorem sum_dirichletCharacter_Ioc_eq_fourier
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi.IsPrimitive) (M : ℤ) (N : ℕ) :
    (∑ n ∈ 𝒱          M (M + (N : ℤ)), chi (n : ZMod q)) =
      (∑ a : ZMod q, chi⁻¹ a *
        ∑ n ∈ 𝒱          M (M + (N : ℤ)),
          𝒞               (a * (n : ZMod q))) /
        gaussSum chi⁻¹ 𝒞               := by
  classical
  have hpoint (n : ℤ) :
      chi (n : ZMod q) =
        (∑ a : ZMod q,
          chi⁻¹ a * 𝒞               (a * (n : ZMod q))) /
          gaussSum chi⁻¹ 𝒞               := by
    exact primitive_fourier_expansion_div chi hchi (n : ZMod q)
  calc
    (∑ n ∈ 𝒱          M (M + (N : ℤ)), chi (n : ZMod q)) =
        ∑ n ∈ 𝒱          M (M + (N : ℤ)),
          ((∑ a : ZMod q,
            chi⁻¹ a * 𝒞               (a * (n : ZMod q))) /
            gaussSum chi⁻¹ 𝒞              ) := by
      apply 𝒥                rfl
      intro n hn
      exact hpoint n
    _ = (∑ n ∈ 𝒱          M (M + (N : ℤ)),
          ∑ a : ZMod q,
            chi⁻¹ a * 𝒞               (a * (n : ZMod q))) /
          gaussSum chi⁻¹ 𝒞               := by
      rw [𝔈             ]
    _ = (∑ a : ZMod q, ∑ n ∈ 𝒱          M (M + (N : ℤ)),
          chi⁻¹ a * 𝒞               (a * (n : ZMod q))) /
          gaussSum chi⁻¹ 𝒞               := by
      congr 1
      rw [𝒸              ]
    _ = (∑ a : ZMod q, chi⁻¹ a *
          ∑ n ∈ 𝒱          M (M + (N : ℤ)),
            𝒞               (a * (n : ZMod q))) /
          gaussSum chi⁻¹ 𝒞               := by
      congr 1
      apply 𝒥                rfl
      intro a ha
      rw [← 𝒵             ]

theorem sum_dirichletCharacter_Ioc_eq_fourier_erase_zero
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (M : ℤ) (N : ℕ) :
    (∑ n ∈ 𝒱          M (M + (N : ℤ)), chi (n : ZMod q)) =
      (∑ a ∈ 𝒲.erase           (0 : ZMod q), chi⁻¹ a *
        ∑ n ∈ 𝒱          M (M + (N : ℤ)),
          𝒞               (a * (n : ZMod q))) /
        gaussSum chi⁻¹ 𝒞               := by
  classical
  have hzero : chi⁻¹ (0 : ZMod q) = 0 :=
    DirichletCharacter.map_zero' chi⁻¹ (𝓈            hq)
  calc
    (∑ n ∈ 𝒱          M (M + (N : ℤ)), chi (n : ZMod q)) =
        (∑ a : ZMod q, chi⁻¹ a *
          ∑ n ∈ 𝒱          M (M + (N : ℤ)),
            𝒞               (a * (n : ZMod q))) /
          gaussSum chi⁻¹ 𝒞               :=
      sum_dirichletCharacter_Ioc_eq_fourier chi hchi M N
    _ = (∑ a ∈ 𝒲.erase           (0 : ZMod q), chi⁻¹ a *
          ∑ n ∈ 𝒱          M (M + (N : ℤ)),
            𝒞               (a * (n : ZMod q))) /
          gaussSum chi⁻¹ 𝒞               := by
      congr 1
      rw [← Ħ                    _ _ (𝓆               (0 : ZMod q))]
      simp [hzero]

theorem sum_dirichletCharacter_Ioc_eq_nat_fourier
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (M : ℤ) (N : ℕ) :
    (∑ n ∈ 𝒱          M (M + (N : ℤ)), chi (n : ZMod q)) =
      (∑ a ∈ 𝒳          1 q, chi⁻¹ (a : ZMod q) *
        ∑ n ∈ 𝒱          M (M + (N : ℤ)),
          𝒞               ((a : ZMod q) * (n : ZMod q))) /
        gaussSum chi⁻¹ 𝒞               := by
  classical
  calc
    (∑ n ∈ 𝒱          M (M + (N : ℤ)), chi (n : ZMod q)) =
        (∑ a ∈ 𝒲.erase           (0 : ZMod q), chi⁻¹ a *
          ∑ n ∈ 𝒱          M (M + (N : ℤ)),
            𝒞               (a * (n : ZMod q))) /
          gaussSum chi⁻¹ 𝒞               :=
      sum_dirichletCharacter_Ioc_eq_fourier_erase_zero hq chi hchi M N
    _ = (∑ a ∈ 𝒳          1 q, chi⁻¹ (a : ZMod q) *
          ∑ n ∈ 𝒱          M (M + (N : ℤ)),
            𝒞               ((a : ZMod q) * (n : ZMod q))) /
          gaussSum chi⁻¹ 𝒞               := by
      congr 1
      exact PrimitiveCharacterInterval_sum_zmod_erase_zero_eq_sum_Ico_val
        (f := fun a : ZMod q => chi⁻¹ a *
          ∑ n ∈ 𝒱          M (M + (N : ℤ)),
            𝒞               (a * (n : ZMod q)))

theorem norm_sum_dirichletCharacter_Ioc_le_reciprocalSineSum
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ 𝒱          M (M + (N : ℤ)), chi (n : ZMod q)‖ ≤
      (∑ a ∈ 𝒳          1 q,
        (𝓌        (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) /
        𝒦         q := by
  classical
  have hchiInv : chi⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hchi
  have hgaussNorm : ‖gaussSum chi⁻¹ 𝒞‖               = 𝒦         q :=
    norm_gaussSum_stdAddChar_of_isPrimitive chi⁻¹ hchiInv
  have hnumerator :
      ‖∑ a ∈ 𝒳          1 q, chi⁻¹ (a : ZMod q) *
        ∑ n ∈ 𝒱          M (M + (N : ℤ)),
          𝒞               ((a : ZMod q) * (n : ZMod q))‖ ≤
        ∑ a ∈ 𝒳          1 q,
          (𝓌        (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := by
    calc
      _ ≤ ∑ a ∈ 𝒳          1 q,
          ‖chi⁻¹ (a : ZMod q) *
            ∑ n ∈ 𝒱          M (M + (N : ℤ)),
              𝒞               ((a : ZMod q) * (n : ZMod q))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ a ∈ 𝒳          1 q,
          (𝓌        (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := by
        apply 𝒰                
        intro a ha
        have haIco := 𝓉.mp              ha
        have ha0 : (a : ZMod q) ≠ 0 := by
          apply (𝔣                (a : ZMod q)).mp
          rw [𝓳                   haIco.2]
          exact 𝓈            haIco.1
        have hinterval := norm_sum_stdAddChar_Ioc_le_inv_sin
          (q := q) (a := (a : ZMod q)) ha0 M N
        rw [𝓳                   haIco.2] at hinterval
        calc
          ‖chi⁻¹ (a : ZMod q) *
              ∑ n ∈ 𝒱          M (M + (N : ℤ)),
                𝒞               ((a : ZMod q) * (n : ZMod q))‖ =
              ‖chi⁻¹ (a : ZMod q)‖ *
                ‖∑ n ∈ 𝒱          M (M + (N : ℤ)),
                  𝒞               ((a : ZMod q) * (n : ZMod q))‖ :=
            norm_mul _ _
          _ ≤ 1 * (𝓌       
                (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ :=
            mul_le_mul (DirichletCharacter.norm_le_one chi⁻¹ (a : ZMod q))
              hinterval (norm_nonneg _) zero_le_one
          _ = (𝓌        (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := one_mul _
  rw [sum_dirichletCharacter_Ioc_eq_nat_fourier hq chi hchi M N,
    norm_div, hgaussNorm]
  exact div_le_div_of_nonneg_right hnumerator (𝓣                q)

end BoundedGaps.Maynard

end


/- ## The sharp reciprocal-sine aggregate

Source module `BoundedGaps.BombieriVinogradov.Analytic.ReciprocalSineAggregate`. -/

noncomputable section

namespace BoundedGaps.Maynard

open scoped BigOperators

open Finset

private theorem ReciprocalSineAggregate_harmonic_cast_le_log_two_mul_add_one (n : ℕ) :
    (harmonic n : ℝ) ≤ 𝒩        (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [harmonic_succ]
      simp only [𝖇           , 𝓸           , 𝔂               , 𝔷            ]
      have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
      have hlog := Real.le_log_one_add_of_nonneg
        (show (0 : ℝ) ≤ 2 / (2 * (n : ℝ) + 1) by positivity)
      have hincrement :
          ((n : ℝ) + 1)⁻¹ ≤
            𝒩        (2 * ((n : ℝ) + 1) + 1) -
              𝒩        (2 * (n : ℝ) + 1) := by
        rw [← 𝕃            (by positivity) hden.ne']
        convert hlog using 1 <;> field_simp <;> ring_nf
      linarith

private theorem ReciprocalSineAggregate_harmonic_cast_lt_log_two_mul_add_one {n : ℕ} (hn : 0 < n) :
    (harmonic n : ℝ) < 𝒩        (2 * (n : ℝ) + 1) := by
  obtain ⟨n, rfl⟩ := 𝔩                             (𝓈            hn)
  rw [harmonic_succ]
  simp only [𝖇           , 𝓸           , 𝔂               , 𝔷            ]
  have hbase := ReciprocalSineAggregate_harmonic_cast_le_log_two_mul_add_one n
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hlog := 𝔭                         
    (show (0 : ℝ) < 2 / (2 * (n : ℝ) + 1) by positivity)
  have hincrement :
      ((n : ℝ) + 1)⁻¹ <
        𝒩        (2 * ((n : ℝ) + 1) + 1) -
          𝒩        (2 * (n : ℝ) + 1) := by
    rw [← 𝕃            (by positivity) hden.ne']
    convert hlog using 1 <;> field_simp <;> ring_nf
  linarith

private theorem ReciprocalSineAggregate_harmonic_cast_pred_add_inv_two_mul_lt_log_two_mul
    {m : ℕ} (hm : 0 < m) :
    (harmonic (m - 1) : ℝ) + (((2 * m : ℕ) : ℝ))⁻¹ <
      𝒩        (((2 * m : ℕ) : ℝ)) := by
  obtain ⟨m, rfl⟩ := 𝔩                             (𝓈            hm)
  simp only [Nat.succ_sub_one, 𝓃           , 𝓻             , 𝔷            ]
  have hbase := ReciprocalSineAggregate_harmonic_cast_le_log_two_mul_add_one m
  have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hx : (0 : ℝ) < (2 * (m : ℝ) + 1)⁻¹ := by positivity
  have hlog := 𝔭                          hx
  have hincrement :
      (2 * ((m : ℝ) + 1))⁻¹ <
        𝒩        (2 * ((m : ℝ) + 1)) -
          𝒩        (2 * (m : ℝ) + 1) := by
    rw [← 𝕃            (by positivity) hden.ne']
    calc
      (2 * ((m : ℝ) + 1))⁻¹ <
          2 * (2 * (m : ℝ) + 1)⁻¹ /
            ((2 * (m : ℝ) + 1)⁻¹ + 2) := by
        field_simp
        linarith
      _ < 𝒩        (1 + (2 * (m : ℝ) + 1)⁻¹) := hlog
      _ = 𝒩        (2 * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) := by
        congr 1
        field_simp
        ring
  linarith

private noncomputable def ReciprocalSineAggregate_reciprocalSineTerm (q a : ℕ) : ℝ :=
  (𝓌        (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹

private theorem ReciprocalSineAggregate_reciprocalSineTerm_le_div {q a : ℕ} (hq : 0 < q)
    (ha : 0 < a) (haq : 2 * a ≤ q) :
    ReciprocalSineAggregate_reciprocalSineTerm q a ≤ (q : ℝ) / (2 * (a : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hangle0 : 0 ≤ Real.pi * (a : ℝ) / (q : ℝ) := by positivity
  have hanglehalf : Real.pi * (a : ℝ) / (q : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hqR zero_lt_two]
    have haqR : (2 : ℝ) * (a : ℝ) ≤ q := by exact_mod_cast haq
    nlinarith [𝕔          ]
  have hjordan := Real.mul_le_sin hangle0 hanglehalf
  have hbase : 0 < 2 / Real.pi *
      (Real.pi * (a : ℝ) / (q : ℝ)) := by positivity
  have hinv := inv_anti₀ hbase hjordan
  calc
    ReciprocalSineAggregate_reciprocalSineTerm q a =
        (𝓌        (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := rfl
    _ ≤ (2 / Real.pi * (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := hinv
    _ = (q : ℝ) / (2 * (a : ℝ)) := by field_simp

private theorem ReciprocalSineAggregate_reciprocalSineTerm_sub {q a : ℕ} (hq : 0 < q) (ha : a ≤ q) :
    ReciprocalSineAggregate_reciprocalSineTerm q (q - a) = ReciprocalSineAggregate_reciprocalSineTerm q a := by
  rw [ReciprocalSineAggregate_reciprocalSineTerm, ReciprocalSineAggregate_reciprocalSineTerm, 𝕐            ha]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (𝓈            hq)
  rw [show Real.pi * ((q : ℝ) - (a : ℝ)) / (q : ℝ) =
      Real.pi - Real.pi * (a : ℝ) / (q : ℝ) by field_simp,
    Š              ]

private theorem ReciprocalSineAggregate_reciprocalSineTerm_two_mul_self {m : ℕ} (hm : 0 < m) :
    ReciprocalSineAggregate_reciprocalSineTerm (2 * m) m = 1 := by
  rw [ReciprocalSineAggregate_reciprocalSineTerm]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (𝓈            hm)
  rw [show Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ) = Real.pi / 2 by
      push_cast
      field_simp,
    š                  , inv_one]

private theorem ReciprocalSineAggregate_sum_Ico_inv_eq_harmonic (n : ℕ) :
    (∑ a ∈ 𝒳          1 (n + 1), ((a : ℝ))⁻¹) = (harmonic n : ℝ) := by
  rw [𝔖                              ]
  simp only [harmonic_eq_sum_Icc, 𝔜           , 𝓸           , 𝔂               ]

private theorem ReciprocalSineAggregate_sum_reciprocalSine_Ico_le_half_mul_harmonic
    {q m : ℕ} (hq : 0 < q) (hmq : 2 * m ≤ q) :
    (∑ a ∈ 𝒳          1 (m + 1), ReciprocalSineAggregate_reciprocalSineTerm q a) ≤
      (q : ℝ) / 2 * (harmonic m : ℝ) := by
  calc
    (∑ a ∈ 𝒳          1 (m + 1), ReciprocalSineAggregate_reciprocalSineTerm q a) ≤
        ∑ a ∈ 𝒳          1 (m + 1), (q : ℝ) / (2 * (a : ℝ)) := by
      apply 𝒰                
      intro a ha
      exact ReciprocalSineAggregate_reciprocalSineTerm_le_div hq (𝓉.mp              ha).1
        ((𝓵                   2
          (𝕯                 (𝓉.mp              ha).2)).trans hmq)
    _ = (q : ℝ) / 2 *
        ∑ a ∈ 𝒳          1 (m + 1), ((a : ℝ))⁻¹ := by
      rw [𝒵             ]
      apply 𝒥                rfl
      intro a ha
      field_simp
    _ = (q : ℝ) / 2 * (harmonic m : ℝ) := by
      rw [ReciprocalSineAggregate_sum_Ico_inv_eq_harmonic]

private theorem ReciprocalSineAggregate_sum_reciprocalSine_odd_eq_two_mul (m : ℕ) :
    (∑ a ∈ 𝒳          1 (2 * m + 1), ReciprocalSineAggregate_reciprocalSineTerm (2 * m + 1) a) =
      2 * ∑ a ∈ 𝒳          1 (m + 1), ReciprocalSineAggregate_reciprocalSineTerm (2 * m + 1) a := by
  have hq : 0 < 2 * m + 1 := by omega
  have hreflect := 𝔶                     
    (ReciprocalSineAggregate_reciprocalSineTerm (2 * m + 1)) 1
    (m := m + 1) (n := 2 * m + 1) (by omega)
  have hb1 : 2 * m + 1 + 1 - (m + 1) = m + 1 := by omega
  have hb2 : 2 * m + 1 + 1 - 1 = 2 * m + 1 := by omega
  rw [hb1, hb2] at hreflect
  have hupper :
      (∑ a ∈ 𝒳          (m + 1) (2 * m + 1),
        ReciprocalSineAggregate_reciprocalSineTerm (2 * m + 1) a) =
        ∑ a ∈ 𝒳          1 (m + 1), ReciprocalSineAggregate_reciprocalSineTerm (2 * m + 1) a := by
    rw [← hreflect]
    apply 𝒥                rfl
    intro a ha
    apply ReciprocalSineAggregate_reciprocalSineTerm_sub hq
    exact (𝕯                 (𝓉.mp              ha).2).trans (by omega)
  calc
    (∑ a ∈ 𝒳          1 (2 * m + 1), ReciprocalSineAggregate_reciprocalSineTerm (2 * m + 1) a) =
        (∑ a ∈ 𝒳          1 (m + 1), ReciprocalSineAggregate_reciprocalSineTerm (2 * m + 1) a) +
          ∑ a ∈ 𝒳          (m + 1) (2 * m + 1),
            ReciprocalSineAggregate_reciprocalSineTerm (2 * m + 1) a := by
      rw [𝓷                          (ReciprocalSineAggregate_reciprocalSineTerm (2 * m + 1))
        (by omega) (by omega)]
    _ = 2 * ∑ a ∈ 𝒳          1 (m + 1),
        ReciprocalSineAggregate_reciprocalSineTerm (2 * m + 1) a := by rw [hupper]; ring

private theorem ReciprocalSineAggregate_sum_reciprocalSine_even_eq_two_mul_add_one
    {m : ℕ} (hm : 0 < m) :
    (∑ a ∈ 𝒳          1 (2 * m), ReciprocalSineAggregate_reciprocalSineTerm (2 * m) a) =
      2 * (∑ a ∈ 𝒳          1 m, ReciprocalSineAggregate_reciprocalSineTerm (2 * m) a) + 1 := by
  have hq : 0 < 2 * m := 𝓼           two_pos hm
  have hreflect := 𝔶                     
    (ReciprocalSineAggregate_reciprocalSineTerm (2 * m)) 1
    (m := m) (n := 2 * m) (by omega)
  have hb1 : 2 * m + 1 - m = m + 1 := by omega
  have hb2 : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hb1, hb2] at hreflect
  have hupper :
      (∑ a ∈ 𝒳          (m + 1) (2 * m), ReciprocalSineAggregate_reciprocalSineTerm (2 * m) a) =
        ∑ a ∈ 𝒳          1 m, ReciprocalSineAggregate_reciprocalSineTerm (2 * m) a := by
    rw [← hreflect]
    apply 𝒥                rfl
    intro a ha
    apply ReciprocalSineAggregate_reciprocalSineTerm_sub hq
    exact (Nat.le_of_lt (𝓉.mp              ha).2).trans (by omega)
  have hrest :
      (∑ a ∈ 𝒳          m (2 * m), ReciprocalSineAggregate_reciprocalSineTerm (2 * m) a) =
        ReciprocalSineAggregate_reciprocalSineTerm (2 * m) m +
          ∑ a ∈ 𝒳          (m + 1) (2 * m), ReciprocalSineAggregate_reciprocalSineTerm (2 * m) a := by
    calc
      _ = (∑ a ∈ 𝒳          m (m + 1), ReciprocalSineAggregate_reciprocalSineTerm (2 * m) a) +
          ∑ a ∈ 𝒳          (m + 1) (2 * m), ReciprocalSineAggregate_reciprocalSineTerm (2 * m) a := by
        rw [𝓷                          (ReciprocalSineAggregate_reciprocalSineTerm (2 * m))
          (by omega) (by omega)]
      _ = _ := by simp
  calc
    (∑ a ∈ 𝒳          1 (2 * m), ReciprocalSineAggregate_reciprocalSineTerm (2 * m) a) =
        (∑ a ∈ 𝒳          1 m, ReciprocalSineAggregate_reciprocalSineTerm (2 * m) a) +
          ∑ a ∈ 𝒳          m (2 * m), ReciprocalSineAggregate_reciprocalSineTerm (2 * m) a := by
      rw [𝓷                          (ReciprocalSineAggregate_reciprocalSineTerm (2 * m))
        (by omega) (by omega)]
    _ = 2 * (∑ a ∈ 𝒳          1 m, ReciprocalSineAggregate_reciprocalSineTerm (2 * m) a) + 1 := by
      rw [hrest, hupper, ReciprocalSineAggregate_reciprocalSineTerm_two_mul_self hm]
      ring

theorem sum_reciprocalSine_Ico_lt_mul_log {q : ℕ} (hq : 1 < q) :
    (∑ a ∈ 𝒳          1 q,
      (𝓌        (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) <
      (q : ℝ) * 𝒩        (q : ℝ) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' q
  · have hm : 0 < m := by omega
    change (∑ a ∈ 𝒳          1 (2 * m), ReciprocalSineAggregate_reciprocalSineTerm (2 * m) a) < _
    rw [ReciprocalSineAggregate_sum_reciprocalSine_even_eq_two_mul_add_one hm]
    have hhalf := ReciprocalSineAggregate_sum_reciprocalSine_Ico_le_half_mul_harmonic
      (q := 2 * m) (m := m - 1) (by omega) (by omega)
    have htop : m - 1 + 1 = m := 𝕩                  hm
    rw [htop] at hhalf
    have hlog := ReciprocalSineAggregate_harmonic_cast_pred_add_inv_two_mul_lt_log_two_mul hm
    calc
      2 * (∑ a ∈ 𝒳          1 m, ReciprocalSineAggregate_reciprocalSineTerm (2 * m) a) + 1 ≤
          2 * (((2 * m : ℕ) : ℝ) / 2 * (harmonic (m - 1) : ℝ)) + 1 :=
        by
          simpa only [add_comm] using add_le_add_right
            (mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ 2 by norm_num)) 1
      _ = ((2 * m : ℕ) : ℝ) *
          ((harmonic (m - 1) : ℝ) + (((2 * m : ℕ) : ℝ))⁻¹) := by
        have htwoM : (((2 * m : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp
      _ < ((2 * m : ℕ) : ℝ) * 𝒩        (((2 * m : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_left hlog (by positivity)
  · have hm : 0 < m := by omega
    change (∑ a ∈ 𝒳          1 (2 * m + 1),
      ReciprocalSineAggregate_reciprocalSineTerm (2 * m + 1) a) < _
    rw [ReciprocalSineAggregate_sum_reciprocalSine_odd_eq_two_mul]
    have hhalf := ReciprocalSineAggregate_sum_reciprocalSine_Ico_le_half_mul_harmonic
      (q := 2 * m + 1) (m := m) (by omega) (by omega)
    have hlog := ReciprocalSineAggregate_harmonic_cast_lt_log_two_mul_add_one hm
    calc
      2 * (∑ a ∈ 𝒳          1 (m + 1), ReciprocalSineAggregate_reciprocalSineTerm (2 * m + 1) a) ≤
          2 * (((2 * m + 1 : ℕ) : ℝ) / 2 * (harmonic m : ℝ)) :=
        mul_le_mul_of_nonneg_left hhalf (by norm_num)
      _ = ((2 * m + 1 : ℕ) : ℝ) * (harmonic m : ℝ) := by ring
      _ < ((2 * m + 1 : ℕ) : ℝ) * 𝒩        (((2 * m + 1 : ℕ) : ℝ)) := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        simpa only [𝓓           , 𝓃           , 𝓻             , 𝓹           ] using hlog

end BoundedGaps.Maynard

end


/- ## Primitive Polya--Vinogradov interval bound

Source module `BoundedGaps.BombieriVinogradov.Analytic.PrimitivePolyaVinogradov`. -/

noncomputable section

namespace BoundedGaps.Maynard

open scoped BigOperators

theorem norm_sum_dirichletCharacter_Ioc_lt_sqrt_mul_log
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ 𝒱          M (M + (N : ℤ)), chi (n : ZMod q)‖ <
      𝒦         (q : ℝ) * 𝒩        (q : ℝ) := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast 𝕭                 hq
  have hsqrt : 0 < 𝒦         (q : ℝ) := 𝔒.2             hqpos
  calc
    ‖∑ n ∈ 𝒱          M (M + (N : ℤ)), chi (n : ZMod q)‖ ≤
        (∑ a ∈ 𝒳          1 q,
          (𝓌        (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) /
          𝒦         q :=
      norm_sum_dirichletCharacter_Ioc_le_reciprocalSineSum hq chi hchi M N
    _ < ((q : ℝ) * 𝒩        (q : ℝ)) / 𝒦         q :=
      div_lt_div_of_pos_right (sum_reciprocalSine_Ico_lt_mul_log hq) hsqrt
    _ = 𝒦         (q : ℝ) * 𝒩        (q : ℝ) := by
      apply (div_eq_iff hsqrt.ne').2
      calc
        (q : ℝ) * 𝒩        (q : ℝ) =
            (𝒦         (q : ℝ)) ^ 2 * 𝒩        (q : ℝ) := by
          rw [𝔗            hqpos.le]
        _ = (𝒦         (q : ℝ) * 𝒩        (q : ℝ)) *
            𝒦         (q : ℝ) := by ring

end BoundedGaps.Maynard

end


/- ## Vaughan's second-term finite reduction

Source module `BoundedGaps.BombieriVinogradov.Analytic.VaughanSecondTermReduction`. -/

noncomputable section

namespace BoundedGaps.Maynard

open scoped BigOperators

noncomputable def dirichletCharacterIntervalSum
    (a b q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ h ∈ 𝒜          a b, χ h

end BoundedGaps.Maynard

end


/- ## Polya--Vinogradov bound for Vaughan's second term

Source module `BoundedGaps.BombieriVinogradov.Analytic.VaughanSecondTermPolyaVinogradov`. -/

noncomputable section

namespace BoundedGaps.Maynard

open scoped BigOperators

theorem norm_dirichletCharacterIntervalSum_lt_sqrt_mul_log
    {q : ℕ} (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (a b : ℕ) :
    ‖dirichletCharacterIntervalSum a b q chi‖ <
      𝒦         (q : ℝ) * 𝒩        (q : ℝ) := by
  let : NeZero q := ⟨Nat.ne_zero_of_lt hq⟩
  have hboundPos :
      0 < 𝒦         (q : ℝ) * 𝒩        (q : ℝ) := by
    exact mul_pos (𝔒.2             (by exact_mod_cast 𝕭                 hq))
      (𝕂            (by exact_mod_cast hq))
  by_cases hab : a ≤ b
  · have hendpoint :
        (a : ℤ) - 1 + (((b - a) + 1 : ℕ) : ℤ) = (b : ℤ) := by
      rw [𝓓           , 𝕐            hab]
      push_cast
      ring
    have hfinset :
        (𝒜          a b).map (Nat.castEmbedding : ℕ ↪ ℤ) =
          𝒱          ((a : ℤ) - 1) (b : ℤ) := by
      ext n
      simp only [Ŀ             , 𝕆                      , 𝒬             ,
        𝓁             ]
      constructor
      · rintro ⟨m, hm, rfl⟩
        constructor <;> omega
      · intro hn
        have hnnonneg : 0 ≤ n := by
          have : (a : ℤ) ≤ n := by omega
          exact (Int.natCast_nonneg a).trans this
        lift n to ℕ using hnnonneg with m
        refine ⟨m, ?_, rfl⟩
        constructor <;> omega
    rw [dirichletCharacterIntervalSum]
    calc
      ‖∑ n ∈ 𝒜          a b, chi n‖ =
          ‖∑ n ∈ 𝒱          ((a : ℤ) - 1) (b : ℤ),
            chi (n : ZMod q)‖ := by
        rw [← hfinset, 𝕰             ]
        simp
      _ = ‖∑ n ∈ 𝒱          ((a : ℤ) - 1)
            ((a : ℤ) - 1 + (((b - a) + 1 : ℕ) : ℤ)),
            chi (n : ZMod q)‖ := by rw [hendpoint]
      _ < 𝒦         (q : ℝ) * 𝒩        (q : ℝ) :=
        norm_sum_dirichletCharacter_Ioc_lt_sqrt_mul_log hq chi hchi
          ((a : ℤ) - 1) ((b - a) + 1)
  · rw [dirichletCharacterIntervalSum, Ő                   (by omega),
      𝕤               , norm_zero]
    exact hboundPos

end BoundedGaps.Maynard

end


/- ## Polya--Vinogradov for imprimitive prefixes

Source module `BoundedGaps.BombieriVinogradov.Analytic.ImprimitivePolyaVinogradovPrefix`. -/

noncomputable section

namespace BoundedGaps.Maynard

open scoped ArithmeticFunction.Moebius BigOperators

private theorem ImprimitivePolyaVinogradovPrefix_card_divisors_le_two_mul_sqrt
    {n : ℕ} (hn : 0 < n) :
    n.divisors.card ≤ 2 * 𝒴        n := by
  classical
  let small := n.divisors.filter fun d ↦ d ≤ 𝒴        n
  let large := n.divisors.filter fun d ↦ ¬d ≤ 𝒴        n
  have hsmall : small.card ≤ (𝒜          1 (𝒴        n)).card := by
    apply 𝓲                  
    intro d hd
    simp only [small, 𝒯                ] at hd
    exact 𝒬.mpr              ⟨𝓐                       hd.1, hd.2⟩
  have hlarge : large.card ≤ (𝒜          1 (𝒴        n)).card := by
    refine ņ                            (fun d ↦ n / d) ?_ ?_
    · intro d hd
      simp only [large, 𝕱             , 𝒯                ] at hd
      have hdDvd : d ∣ n := (𝓰.mp                hd.1).1
      have hdPos : 0 < d := 𝓐                       hd.1
      have hquotPos : 0 < n / d :=
        𝓪           (𝓘             hn hdDvd) hdPos
      have hfactor : n = d * (n / d) := (𝒹                   hdDvd).symm
      exact 𝒬.mpr             
        ⟨hquotPos, (Nat.le_sqrt_of_eq_mul hfactor).resolve_left hd.2⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [large, 𝕱             , 𝒯                ] at hd₁ hd₂
      have hd₁Dvd : d₁ ∣ n := (𝓰.mp                hd₁.1).1
      have hd₂Dvd : d₂ ∣ n := (𝓰.mp                hd₂.1).1
      have hquotPos : 0 < n / d₁ :=
        𝓪           (𝓘             hn hd₁Dvd)
          (𝓐                       hd₁.1)
      change n / d₁ = n / d₂ at heq
      apply Nat.mul_right_cancel hquotPos
      calc
        d₁ * (n / d₁) = n := 𝒹                   hd₁Dvd
        _ = d₂ * (n / d₂) := (𝒹                   hd₂Dvd).symm
        _ = d₂ * (n / d₁) := by rw [heq]
  have hsmall' : small.card ≤ 𝒴        n := by
    calc
      small.card ≤ (𝒜          1 (𝒴        n)).card := hsmall
      _ = 𝒴        n := by rw [𝔞           ]; omega
  have hlarge' : large.card ≤ 𝒴        n := by
    calc
      large.card ≤ (𝒜          1 (𝒴        n)).card := hlarge
      _ = 𝒴        n := by rw [𝔞           ]; omega
  have hpartition : small.card + large.card = n.divisors.card := by
    simpa [small, large] using
      (Ŋ                                      (s := n.divisors)
        (fun d ↦ d ≤ 𝒴        n))
  omega

private theorem ImprimitivePolyaVinogradovPrefix_divisors_gcd_eq_filter
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    (n.gcd r).divisors = r.divisors.filter (fun a ↦ a ∣ n) := by
  ext a
  have hgcd : 0 < n.gcd r := 𝓑                       r hn
  simp only [𝒯                , 𝓰               ]
  constructor
  · rintro ⟨ha, _⟩
    exact ⟨⟨ha.trans (𝓾                 n r), hr.ne'⟩,
      ha.trans (𝔃                n r)⟩
  · rintro ⟨⟨har, _⟩, han⟩
    exact ⟨Nat.dvd_gcd han har, hgcd.ne'⟩

private theorem ImprimitivePolyaVinogradovPrefix_sum_moebius_divisors_eq_coprimeIndicator
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    (∑ a ∈ r.divisors,
      if a ∣ n then
        ((𝒪                          a : ℤ) : ℂ)
      else 0) =
      if n.Coprime r then 1 else 0 := by
  have hgcd : 0 < n.gcd r := 𝓑                       r hn
  calc
    (∑ a ∈ r.divisors,
        if a ∣ n then ((𝒪                          a : ℤ) : ℂ) else 0) =
        ∑ a ∈ r.divisors.filter (fun a ↦ a ∣ n),
          ((𝒪                          a : ℤ) : ℂ) := by
      rw [𝓅                ]
    _ = ∑ a ∈ (n.gcd r).divisors,
          ((𝒪                          a : ℤ) : ℂ) := by
      rw [ImprimitivePolyaVinogradovPrefix_divisors_gcd_eq_filter hn hr]
    _ = ∑ a ∈ (n.gcd r).divisors,
          (𝒪                          : ArithmeticFunction ℂ) a := by
      simp
    _ = (((𝒪                          : ArithmeticFunction ℂ) *
          (𝕳                       : ArithmeticFunction ℂ)) (n.gcd r)) := by
      rw [𝕶                                    ]
    _ = (1 : ArithmeticFunction ℂ) (n.gcd r) := by
      rw [𝕷                                          ]
    _ = if n.Coprime r then 1 else 0 := by
      by_cases hcop : n.Coprime r <;> simp [hcop]

private theorem ImprimitivePolyaVinogradovPrefix_character_eq_primitive_mul_coprimeIndicator
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (n : ℕ) :
    chi n = chi.primitiveCharacter n *
      (if n.Coprime (q / chi.conductor) then 1 else 0) := by
  have hdvd : chi.conductor ∣ q := chi.conductor_dvd_level
  have hfactor : chi.conductor * (q / chi.conductor) = q :=
    𝒹                   hdvd
  by_cases hnr : n.Coprime (q / chi.conductor)
  · rw [if_pos hnr, mul_one]
    by_cases hnd : n.Coprime chi.conductor
    · have hnq : n.Coprime q := by
        rw [← hfactor, 𝓧                        ]
        exact ⟨hnd, hnr⟩
      simpa only [𝔅               ] using
        (chi.primitiveCharacter_apply_of_isCoprime
          (𝓦.mpr                         hnq)).symm
    · have hnq : ¬n.Coprime q := by
        rw [← hfactor, 𝓧                        ]
        exact fun h ↦ hnd h.1
      have hchiZero : chi (n : ℤ) = 0 :=
        (DirichletCharacter.apply_eq_zero_iff chi (n : ℤ)).2
          (fun h ↦ hnq (𝓦.mp                         h))
      have hpsiZero : chi.primitiveCharacter (n : ℤ) = 0 :=
        (DirichletCharacter.apply_eq_zero_iff chi.primitiveCharacter (n : ℤ)).2
          (fun h ↦ hnd (𝓦.mp                         h))
      simpa only [𝔅               ] using hchiZero.trans hpsiZero.symm
  · rw [if_neg hnr, mul_zero]
    have hnq : ¬n.Coprime q := by
      rw [← hfactor, 𝓧                        ]
      exact fun h ↦ hnr h.2
    simpa only [𝔅               ] using
      (DirichletCharacter.apply_eq_zero_iff chi (n : ℤ)).2
        (fun h ↦ hnq (𝓦.mp                         h))

private theorem ImprimitivePolyaVinogradovPrefix_sum_multiples_character
    {d a Y : ℕ} (ha : 0 < a) (psi : DirichletCharacter ℂ d) :
    (∑ n ∈ (𝒜          1 Y).filter (fun n ↦ a ∣ n), psi n) =
      ∑ m ∈ 𝒜          1 (Y / a), psi (a * m) := by
  classical
  refine Ī              
    (fun n _ ↦ n / a) (fun m _ ↦ a * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [𝒯                , 𝒬             ] at hn
    have hnPos : 0 < n := zero_lt_one.trans_le hn.1.1
    exact 𝒬.mpr             
      ⟨𝓪           (𝓘             hnPos hn.2) ha,
        𝔑                    hn.1.2⟩
  · intro m hm
    simp only [𝒬             ] at hm
    exact 𝒯.mpr                
      ⟨𝒬.mpr              ⟨𝓼           ha hm.1,
        by simpa [𝓭           ] using (𝓙                     ha).mp hm.2⟩,
        𝔟                 a m⟩
  · intro n hn
    simp only [𝒯                ] at hn
    exact 𝒹                   hn.2
  · intro m hm
    exact 𝕄                       m ha
  · intro n hn
    simp only [𝒯                ] at hn
    congr 1
    simpa only [𝓃           ] using
      congrArg (fun k : ℕ ↦ (k : ZMod d))
        (𝒹                   hn.2).symm

private theorem ImprimitivePolyaVinogradovPrefix_imprimitivePrefix_eq_divisorSum
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (Y : ℕ) :
    dirichletCharacterIntervalSum 1 Y q chi =
      ∑ a ∈ (q / chi.conductor).divisors,
        (((𝒪                          a : ℤ) : ℂ) *
            chi.primitiveCharacter a) *
          dirichletCharacterIntervalSum 1 (Y / a) chi.conductor
            chi.primitiveCharacter := by
  classical
  have hdPos : 0 < chi.conductor := 𝓂                  chi.conductor_ne_zero
  have hrPos : 0 < q / chi.conductor :=
    𝓪          
      (𝓘             (NeZero.pos q) chi.conductor_dvd_level) hdPos
  rw [dirichletCharacterIntervalSum]
  calc
    (∑ n ∈ 𝒜          1 Y, chi n) =
        ∑ n ∈ 𝒜          1 Y,
          chi.primitiveCharacter n *
            (if n.Coprime (q / chi.conductor) then 1 else 0) := by
      apply 𝒥                rfl
      intro n hn
      exact ImprimitivePolyaVinogradovPrefix_character_eq_primitive_mul_coprimeIndicator chi n
    _ = ∑ n ∈ 𝒜          1 Y,
          chi.primitiveCharacter n *
            (∑ a ∈ (q / chi.conductor).divisors,
              if a ∣ n then
                ((𝒪                          a : ℤ) : ℂ)
              else 0) := by
      apply 𝒥                rfl
      intro n hn
      rw [ImprimitivePolyaVinogradovPrefix_sum_moebius_divisors_eq_coprimeIndicator
        (zero_lt_one.trans_le (𝒬.mp              hn).1) hrPos]
    _ = ∑ a ∈ (q / chi.conductor).divisors,
          ∑ n ∈ 𝒜          1 Y,
            chi.primitiveCharacter n *
              (if a ∣ n then
                ((𝒪                          a : ℤ) : ℂ)
              else 0) := by
      simp_rw [𝒵             ]
      rw [𝒸              ]
    _ = ∑ a ∈ (q / chi.conductor).divisors,
        (((𝒪                          a : ℤ) : ℂ) *
            chi.primitiveCharacter a) *
          dirichletCharacterIntervalSum 1 (Y / a) chi.conductor
            chi.primitiveCharacter := by
      apply 𝒥                rfl
      intro a ha
      have haPos : 0 < a := 𝓐                       ha
      calc
        (∑ n ∈ 𝒜          1 Y,
            chi.primitiveCharacter n *
              (if a ∣ n then
                ((𝒪                          a : ℤ) : ℂ)
              else 0)) =
            ∑ n ∈ (𝒜          1 Y).filter (fun n ↦ a ∣ n),
              chi.primitiveCharacter n *
                ((𝒪                          a : ℤ) : ℂ) := by
          rw [𝓅                ]
          apply 𝒥                rfl
          intro n hn
          by_cases han : a ∣ n <;> simp [han]
        _ = ∑ m ∈ 𝒜          1 (Y / a),
              chi.primitiveCharacter (a * m) *
                ((𝒪                          a : ℤ) : ℂ) := by
          rw [← 𝓫             , ImprimitivePolyaVinogradovPrefix_sum_multiples_character haPos,
            𝓫             ]
        _ = (((𝒪                          a : ℤ) : ℂ) *
              chi.primitiveCharacter a) *
            (∑ m ∈ 𝒜          1 (Y / a),
              chi.primitiveCharacter m) := by
          rw [𝒵             ]
          apply 𝒥                rfl
          intro m hm
          rw [map_mul]
          ring
        _ = (((𝒪                          a : ℤ) : ℂ) *
              chi.primitiveCharacter a) *
            dirichletCharacterIntervalSum 1 (Y / a) chi.conductor
              chi.primitiveCharacter := by
          rw [dirichletCharacterIntervalSum]

theorem norm_dirichletCharacterPrefixSum_le_two_mul_sqrt_mul_log
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1) (Y : ℕ) :
    ‖dirichletCharacterIntervalSum 1 Y q chi‖ ≤
      2 * 𝒦         (q : ℝ) * 𝒩        (q : ℝ) := by
  let d := chi.conductor
  let r := q / d
  have hdPos : 0 < d := 𝓂                  chi.conductor_ne_zero
  have hdDvd : d ∣ q := chi.conductor_dvd_level
  have hfactor : d * r = q := 𝒹                   hdDvd
  have hrPos : 0 < r :=
    𝓪           (𝓘             (NeZero.pos q) hdDvd) hdPos
  have hdNeOne : d ≠ 1 := by
    intro hd
    exact hchi (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hd)
  have hd : 1 < d := by omega
  have hdLeq : d ≤ q := 𝓘             (NeZero.pos q) hdDvd
  let : NeZero d := ⟨hdPos.ne'⟩
  have hscalePos :
      0 < 𝒦         (d : ℝ) * 𝒩        (d : ℝ) :=
    mul_pos (𝔒.2             (by exact_mod_cast hdPos))
      (𝕂            (by exact_mod_cast hd))
  have hcard : r.divisors.card ≤ 2 * 𝒴        r :=
    ImprimitivePolyaVinogradovPrefix_card_divisors_le_two_mul_sqrt hrPos
  have hcardReal :
      (r.divisors.card : ℝ) ≤ 2 * 𝒦         (r : ℝ) := by
    calc
      (r.divisors.card : ℝ) ≤ ((2 * 𝒴        r : ℕ) : ℝ) := by
        exact_mod_cast hcard
      _ = 2 * (𝒴        r : ℝ) := by norm_num
      _ ≤ 2 * 𝒦         (r : ℝ) := by
        gcongr
        exact Real.nat_sqrt_le_real_sqrt
  have hsqrt :
      𝒦         (d : ℝ) * 𝒦         (r : ℝ) = 𝒦         (q : ℝ) := by
    calc
      𝒦         (d : ℝ) * 𝒦         (r : ℝ) =
          𝒦         ((d : ℝ) * (r : ℝ)) :=
        (𝖃             (by positivity) _).symm
      _ = 𝒦         (q : ℝ) := by rw [← 𝓃           , hfactor]
  have hlog : 𝒩        (d : ℝ) ≤ 𝒩        (q : ℝ) :=
    𝓨               (by exact_mod_cast hdPos) (by exact_mod_cast hdLeq)
  rw [ImprimitivePolyaVinogradovPrefix_imprimitivePrefix_eq_divisorSum chi Y]
  calc
    ‖∑ a ∈ r.divisors,
        (((𝒪                          a : ℤ) : ℂ) *
            chi.primitiveCharacter a) *
          dirichletCharacterIntervalSum 1 (Y / a) d
            chi.primitiveCharacter‖ ≤
        ∑ a ∈ r.divisors,
          ‖(((𝒪                          a : ℤ) : ℂ) *
              chi.primitiveCharacter a) *
            dirichletCharacterIntervalSum 1 (Y / a) d
              chi.primitiveCharacter‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ r.divisors,
        𝒦         (d : ℝ) * 𝒩        (d : ℝ) := by
      apply 𝒰                
      intro a ha
      have hmu : ‖((𝒪                          a : ℤ) : ℂ)‖ ≤ 1 := by
        rcases 𝕴                                a with hzero | hone | hneg
        · simp [hzero]
        · simp [hone]
        · simp [hneg]
      have hcoeff :
          ‖((𝒪                          a : ℤ) : ℂ) *
              chi.primitiveCharacter a‖ ≤ 1 := by
        rw [norm_mul]
        calc
          ‖((𝒪                          a : ℤ) : ℂ)‖ *
              ‖chi.primitiveCharacter a‖ ≤ 1 * 1 :=
            mul_le_mul hmu (chi.primitiveCharacter.norm_le_one a)
              (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      rw [norm_mul]
      calc
        ‖((𝒪                          a : ℤ) : ℂ) *
              chi.primitiveCharacter a‖ *
            ‖dirichletCharacterIntervalSum 1 (Y / a) d
              chi.primitiveCharacter‖ ≤
            1 * ‖dirichletCharacterIntervalSum 1 (Y / a) d
              chi.primitiveCharacter‖ :=
          mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
        _ ≤ 𝒦         (d : ℝ) * 𝒩        (d : ℝ) := by
          simpa using
            (norm_dirichletCharacterIntervalSum_lt_sqrt_mul_log
              hd chi.primitiveCharacter chi.primitiveCharacter_isPrimitive
              1 (Y / a)).le
    _ = (r.divisors.card : ℝ) *
        (𝒦         (d : ℝ) * 𝒩        (d : ℝ)) := by simp
    _ ≤ (2 * 𝒦         (r : ℝ)) *
        (𝒦         (d : ℝ) * 𝒩        (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hcardReal hscalePos.le
    _ = 2 * 𝒦         (q : ℝ) * 𝒩        (d : ℝ) := by
      calc
        (2 * 𝒦         (r : ℝ)) *
            (𝒦         (d : ℝ) * 𝒩        (d : ℝ)) =
            2 * (𝒦         (d : ℝ) * 𝒦         (r : ℝ)) *
              𝒩        (d : ℝ) := by ring
        _ = 2 * 𝒦         (q : ℝ) * 𝒩        (d : ℝ) := by rw [hsqrt]
    _ ≤ 2 * 𝒦         (q : ℝ) * 𝒩        (q : ℝ) := by
      gcongr

end BoundedGaps.Maynard

end


/- ## Partial summation for nonprincipal character prefixes

Source module `BoundedGaps.BombieriVinogradov.Analytic.CharacterPartialSummation`. -/

noncomputable section

open MeasureTheory Set

open scoped BigOperators

namespace BoundedGaps.Maynard

private noncomputable def CharacterPartialSummation_characterCumulative
    {q : ℕ} (chi : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ 𝒜          0 ⌊t⌋₊, chi (n : ZMod q)

private lemma CharacterPartialSummation_characterCumulative_eq_interval
    {q : ℕ} (hq : 1 < q) (chi : DirichletCharacter ℂ q) (t : ℝ) :
    CharacterPartialSummation_characterCumulative chi t =
      dirichletCharacterIntervalSum 1 ⌊t⌋₊ q chi := by
  rw [CharacterPartialSummation_characterCumulative, dirichletCharacterIntervalSum,
    𝓬                      (𝓱           ⌊t⌋₊), 𝔇              ]
  have hzero : chi ((0 : ℕ) : ZMod q) = 0 := by
    simpa only [𝔀            ] using chi.map_zero' (𝓈            hq)
  rw [hzero, zero_add, ← 𝓏                              0 ⌊t⌋₊]
  norm_num

private lemma CharacterPartialSummation_norm_characterCumulative_le
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1) (t : ℝ) :
    ‖CharacterPartialSummation_characterCumulative chi t‖ ≤
      2 * 𝒦         (q : ℝ) * 𝒩        (q : ℝ) := by
  rw [CharacterPartialSummation_characterCumulative_eq_interval hq]
  exact norm_dirichletCharacterPrefixSum_le_two_mul_sqrt_mul_log
    hq chi hchi ⌊t⌋₊

private lemma CharacterPartialSummation_characterScale_nonneg {q : ℕ} (hq : 1 < q) :
    0 ≤ 2 * 𝒦         (q : ℝ) * 𝒩        (q : ℝ) := by
  exact mul_nonneg
    (mul_nonneg (by positivity) (𝓣                _))
    (𝕂            (by exact_mod_cast hq)).le

private lemma CharacterPartialSummation_hasDerivAt_complexOfReal_inv {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ ((u : ℂ)⁻¹))
      (-((t : ℂ) ^ 2)⁻¹) t := by
  have hcomplex : HasDerivAt (fun z : ℂ ↦ z⁻¹)
      (-((t : ℂ) ^ 2)⁻¹) (t : ℂ) :=
    hasDerivAt_inv (by exact_mod_cast ht)
  exact hcomplex.comp_ofReal

private lemma CharacterPartialSummation_integrableOn_deriv_complexOfReal_inv
    {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (deriv (fun u : ℝ ↦ ((u : ℂ)⁻¹))) (Icc a b) := by
  let g : ℝ → ℂ := fun t ↦ -((t : ℂ) ^ 2)⁻¹
  have hgContinuous : ContinuousOn g (Icc a b) := by
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀
    · exact Ě.continuousOn.pow                         2
    · intro t ht
      exact pow_ne_zero 2 (by exact_mod_cast (ha.trans_le ht.1).ne')
  apply hgContinuous.integrableOn_Icc.congr_fun _ measurableSet_Icc
  intro t ht
  exact (CharacterPartialSummation_hasDerivAt_complexOfReal_inv (ha.trans_le ht.1).ne').deriv.symm

private lemma CharacterPartialSummation_integral_Ioc_inv_sq
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t : ℝ in Ioc a b, (t ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
  have hdiff : ∀ t ∈ Set.uIcc a b,
      DifferentiableAt ℝ (fun u : ℝ ↦ u⁻¹) t := by
    intro t ht
    apply differentiableAt_inv
    have ht' : t ∈ Icc a b := by
      simpa [𝖂              hab] using ht
    exact (ha.trans_le ht'.1).ne'
  have hint : IntervalIntegrable
      (deriv (fun u : ℝ ↦ u⁻¹)) volume a b := by
    rw [show deriv (fun u : ℝ ↦ u⁻¹) = fun u ↦ -(u ^ 2)⁻¹ by
      funext u
      exact deriv_inv]
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀
    · exact continuousOn_id.pow 2
    · intro t ht
      have ht' : t ∈ Icc a b := by
        simpa [𝖂              hab] using ht
      exact pow_ne_zero 2 (ha.trans_le ht'.1).ne'
  have hfund := intervalIntegral.integral_deriv_eq_sub hdiff hint
  rw [intervalIntegral.integral_of_le hab] at hfund
  rw [show deriv (fun u : ℝ ↦ u⁻¹) = fun u ↦ -(u ^ 2)⁻¹ by
    funext u
    exact deriv_inv] at hfund
  rw [integral_neg] at hfund
  linarith

private lemma CharacterPartialSummation_integral_const_Ioc (C a b : ℝ) (hab : a ≤ b) :
    (∫ _t : ℝ in Ioc a b, C) = C * (b - a) := by
  rw [setIntegral_const, Measure.real_def, Ś              ,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  simp only [smul_eq_mul]
  ring

theorem norm_dirichletCharacterReciprocalIntervalSum_le
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    (x y : ℕ) (hx : 0 < x) :
    ‖∑ n ∈ 𝒱          x y,
      chi (n : ZMod q) / (n : ℂ)‖ ≤
      4 * 𝒦         (q : ℝ) * 𝒩        (q : ℝ) / (x : ℝ) := by
  by_cases hxy : x ≤ y
  · have hxReal : 0 < (x : ℝ) := by exact_mod_cast hx
    have hxyReal : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
    have hyReal : 0 < (y : ℝ) := hxReal.trans_le hxyReal
    let C : ℝ := 2 * 𝒦         (q : ℝ) * 𝒩        (q : ℝ)
    have hfDiff : ∀ t ∈ Icc (x : ℝ) y,
        DifferentiableAt ℝ (fun u : ℝ ↦ ((u : ℂ)⁻¹)) t := by
      intro t ht
      exact (CharacterPartialSummation_hasDerivAt_complexOfReal_inv
        (hxReal.trans_le ht.1).ne').differentiableAt
    have hfInt : IntegrableOn
        (deriv (fun u : ℝ ↦ ((u : ℂ)⁻¹))) (Icc (x : ℝ) y) :=
      CharacterPartialSummation_integrableOn_deriv_complexOfReal_inv hxReal
    have habel := sum_mul_eq_sub_sub_integral_mul'
      (f := fun t : ℝ ↦ ((t : ℂ)⁻¹))
      (c := fun n : ℕ ↦ chi (n : ZMod q)) hxy hfDiff hfInt
    have hrepresentation :
        (∑ n ∈ 𝒱          x y,
          chi (n : ZMod q) / (n : ℂ)) =
          ((y : ℂ)⁻¹ * CharacterPartialSummation_characterCumulative chi (y : ℝ) -
            (x : ℂ)⁻¹ * CharacterPartialSummation_characterCumulative chi (x : ℝ)) -
            ∫ t in Ioc (x : ℝ) y,
              deriv (fun u : ℝ ↦ ((u : ℂ)⁻¹)) t *
                CharacterPartialSummation_characterCumulative chi t := by
      simpa [CharacterPartialSummation_characterCumulative, div_eq_mul_inv, mul_comm] using habel
    have hActual : IntegrableOn
        (fun t : ℝ ↦ deriv (fun u : ℝ ↦ ((u : ℂ)⁻¹)) t *
          CharacterPartialSummation_characterCumulative chi t) (Ioc (x : ℝ) y) := by
      apply (integrableOn_mul_sum_Icc
        (fun n : ℕ ↦ chi (n : ZMod q)) hxReal.le hfInt).mono_set
      exact Ioc_subset_Icc_self
    have hReciprocalContinuous : ContinuousOn
        (fun t : ℝ ↦ (t ^ 2)⁻¹) (Icc (x : ℝ) y) := by
      apply ContinuousOn.inv₀
      · exact continuousOn_id.pow 2
      · intro t ht
        exact pow_ne_zero 2 (hxReal.trans_le ht.1).ne'
    have hMajorant : IntegrableOn
        (fun t : ℝ ↦ C * (t ^ 2)⁻¹) (Ioc (x : ℝ) y) :=
      (continuousOn_const.mul hReciprocalContinuous).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hPoint : ∀ t ∈ Ioc (x : ℝ) y,
        ‖deriv (fun u : ℝ ↦ ((u : ℂ)⁻¹)) t *
            CharacterPartialSummation_characterCumulative chi t‖ ≤ C * (t ^ 2)⁻¹ := by
      intro t ht
      have htPos : 0 < t := hxReal.trans ht.1
      rw [(CharacterPartialSummation_hasDerivAt_complexOfReal_inv htPos.ne').deriv, norm_mul]
      have hderivNorm : ‖-((t : ℂ) ^ 2)⁻¹‖ = (t ^ 2)⁻¹ := by
        rw [norm_neg, norm_inv, norm_pow, 𝕚                ,
          𝒻               , abs_of_pos htPos]
      rw [hderivNorm]
      calc
        (t ^ 2)⁻¹ * ‖CharacterPartialSummation_characterCumulative chi t‖ =
            ‖CharacterPartialSummation_characterCumulative chi t‖ * (t ^ 2)⁻¹ := mul_comm _ _
        _ ≤ C * (t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right
          (by simpa [C] using
            CharacterPartialSummation_norm_characterCumulative_le hq chi hchi t)
          (inv_nonneg.mpr (sq_nonneg t))
    have hIntegral :
        ‖∫ t in Ioc (x : ℝ) y,
            deriv (fun u : ℝ ↦ ((u : ℂ)⁻¹)) t *
              CharacterPartialSummation_characterCumulative chi t‖ ≤
          C * ((x : ℝ)⁻¹ - (y : ℝ)⁻¹) := by
      calc
        ‖∫ t in Ioc (x : ℝ) y,
            deriv (fun u : ℝ ↦ ((u : ℂ)⁻¹)) t *
              CharacterPartialSummation_characterCumulative chi t‖ ≤
            ∫ t in Ioc (x : ℝ) y,
              ‖deriv (fun u : ℝ ↦ ((u : ℂ)⁻¹)) t *
                CharacterPartialSummation_characterCumulative chi t‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioc (x : ℝ) y, C * (t ^ 2)⁻¹ := by
          apply setIntegral_mono_ae_restrict hActual.norm hMajorant
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hPoint t ht
        _ = C * ((x : ℝ)⁻¹ - (y : ℝ)⁻¹) := by
          rw [integral_const_mul, CharacterPartialSummation_integral_Ioc_inv_sq hxReal hxyReal]
    have hUpper :
        ‖(y : ℂ)⁻¹ * CharacterPartialSummation_characterCumulative chi (y : ℝ)‖ ≤
          C * (y : ℝ)⁻¹ := by
      rw [norm_mul, norm_inv, 𝓚                   ]
      calc
        (y : ℝ)⁻¹ * ‖CharacterPartialSummation_characterCumulative chi (y : ℝ)‖ ≤
            (y : ℝ)⁻¹ * C := mul_le_mul_of_nonneg_left
          (by simpa [C] using
            CharacterPartialSummation_norm_characterCumulative_le hq chi hchi (y : ℝ))
          (inv_nonneg.mpr hyReal.le)
        _ = C * (y : ℝ)⁻¹ := mul_comm _ _
    have hLower :
        ‖(x : ℂ)⁻¹ * CharacterPartialSummation_characterCumulative chi (x : ℝ)‖ ≤
          C * (x : ℝ)⁻¹ := by
      rw [norm_mul, norm_inv, 𝓚                   ]
      calc
        (x : ℝ)⁻¹ * ‖CharacterPartialSummation_characterCumulative chi (x : ℝ)‖ ≤
            (x : ℝ)⁻¹ * C := mul_le_mul_of_nonneg_left
          (by simpa [C] using
            CharacterPartialSummation_norm_characterCumulative_le hq chi hchi (x : ℝ))
          (inv_nonneg.mpr hxReal.le)
        _ = C * (x : ℝ)⁻¹ := mul_comm _ _
    rw [hrepresentation]
    calc
      ‖((y : ℂ)⁻¹ * CharacterPartialSummation_characterCumulative chi (y : ℝ) -
          (x : ℂ)⁻¹ * CharacterPartialSummation_characterCumulative chi (x : ℝ)) -
          ∫ t in Ioc (x : ℝ) y,
            deriv (fun u : ℝ ↦ ((u : ℂ)⁻¹)) t *
              CharacterPartialSummation_characterCumulative chi t‖ ≤
          (‖(y : ℂ)⁻¹ * CharacterPartialSummation_characterCumulative chi (y : ℝ)‖ +
            ‖(x : ℂ)⁻¹ * CharacterPartialSummation_characterCumulative chi (x : ℝ)‖) +
            ‖∫ t in Ioc (x : ℝ) y,
              deriv (fun u : ℝ ↦ ((u : ℂ)⁻¹)) t *
                CharacterPartialSummation_characterCumulative chi t‖ := by
        exact (norm_sub_le _ _).trans
          (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (C * (y : ℝ)⁻¹ + C * (x : ℝ)⁻¹) +
          C * ((x : ℝ)⁻¹ - (y : ℝ)⁻¹) :=
        add_le_add (add_le_add hUpper hLower) hIntegral
      _ = 4 * 𝒦         (q : ℝ) * 𝒩        (q : ℝ) / (x : ℝ) := by
        dsimp [C]
        ring
  · have hyx : y ≤ x := Nat.le_of_not_ge hxy
    rw [Ŏ                         hyx, 𝕤               , norm_zero]
    have hNumerator :
        0 ≤ 4 * 𝒦         (q : ℝ) * 𝒩        (q : ℝ) := by
      nlinarith [CharacterPartialSummation_characterScale_nonneg hq]
    exact div_nonneg hNumerator (by positivity)

theorem norm_dirichletCharacterWeightedPrefixSum_le
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    (y : ℕ) :
    ‖∑ n ∈ 𝒜          1 y,
      (n : ℂ) * chi (n : ZMod q)‖ ≤
      4 * (y : ℝ) * 𝒦         (q : ℝ) * 𝒩        (q : ℝ) := by
  by_cases hy : y = 0
  · subst y
    simp
  · have hyPos : 0 < y := 𝓂                  hy
    have hyOne : 1 ≤ y := hyPos
    have hyReal : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hyOne
    let C : ℝ := 2 * 𝒦         (q : ℝ) * 𝒩        (q : ℝ)
    have hcastDeriv (t : ℝ) :
        HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := by
      simpa using (hasDerivAt_id (𝕜 := ℂ) (x := (t : ℂ))).comp_ofReal
    have hfDiff : ∀ t ∈ Icc (1 : ℝ) y,
        DifferentiableAt ℝ (fun u : ℝ ↦ (u : ℂ)) t := by
      intro t _
      exact (hcastDeriv t).differentiableAt
    have hfInt : IntegrableOn
        (deriv (fun u : ℝ ↦ (u : ℂ))) (Icc (1 : ℝ) y) := by
      apply (continuousOn_const : ContinuousOn
        (fun _t : ℝ ↦ (1 : ℂ)) (Icc (1 : ℝ) y)).integrableOn_Icc.congr_fun
        _ measurableSet_Icc
      intro t _
      exact (hcastDeriv t).deriv.symm
    have habel := sum_mul_eq_sub_integral_mul₀'
      (f := fun t : ℝ ↦ (t : ℂ))
      (c := fun n : ℕ ↦ chi (n : ZMod q))
      (by simpa only [𝔀            ] using
        chi.map_zero' (𝓈            hq)) y hfDiff hfInt
    have hleft :
        (∑ n ∈ 𝒜          0 y,
          (n : ℂ) * chi (n : ZMod q)) =
          ∑ n ∈ 𝒜          1 y,
            (n : ℂ) * chi (n : ZMod q) := by
      rw [𝓬                      (𝓱           y), 𝔇              ]
      simp only [𝔀            , zero_mul, zero_add]
      rw [← 𝓏                              0 y]
      norm_num
    have hrepresentation :
        (∑ n ∈ 𝒜          1 y,
          (n : ℂ) * chi (n : ZMod q)) =
          (y : ℂ) * CharacterPartialSummation_characterCumulative chi (y : ℝ) -
            ∫ t in Ioc (1 : ℝ) y,
              deriv (fun u : ℝ ↦ (u : ℂ)) t *
                CharacterPartialSummation_characterCumulative chi t := by
      rw [← hleft]
      simpa [CharacterPartialSummation_characterCumulative] using habel
    have hActual : IntegrableOn
        (fun t : ℝ ↦ deriv (fun u : ℝ ↦ (u : ℂ)) t *
          CharacterPartialSummation_characterCumulative chi t) (Ioc (1 : ℝ) y) := by
      apply (integrableOn_mul_sum_Icc
        (fun n : ℕ ↦ chi (n : ZMod q)) zero_le_one hfInt).mono_set
      exact Ioc_subset_Icc_self
    have hMajorant : IntegrableOn
        (fun _t : ℝ ↦ C) (Ioc (1 : ℝ) y) :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hPoint : ∀ t ∈ Ioc (1 : ℝ) y,
        ‖deriv (fun u : ℝ ↦ (u : ℂ)) t *
            CharacterPartialSummation_characterCumulative chi t‖ ≤ C := by
      intro t _
      rw [(hcastDeriv t).deriv, one_mul]
      simpa [C] using CharacterPartialSummation_norm_characterCumulative_le hq chi hchi t
    have hIntegral :
        ‖∫ t in Ioc (1 : ℝ) y,
            deriv (fun u : ℝ ↦ (u : ℂ)) t *
              CharacterPartialSummation_characterCumulative chi t‖ ≤
          C * ((y : ℝ) - 1) := by
      calc
        ‖∫ t in Ioc (1 : ℝ) y,
            deriv (fun u : ℝ ↦ (u : ℂ)) t *
              CharacterPartialSummation_characterCumulative chi t‖ ≤
            ∫ t in Ioc (1 : ℝ) y,
              ‖deriv (fun u : ℝ ↦ (u : ℂ)) t *
                CharacterPartialSummation_characterCumulative chi t‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ _t in Ioc (1 : ℝ) y, C := by
          apply setIntegral_mono_ae_restrict hActual.norm hMajorant
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hPoint t ht
        _ = C * ((y : ℝ) - 1) := CharacterPartialSummation_integral_const_Ioc C 1 y hyReal
    have hEndpoint :
        ‖(y : ℂ) * CharacterPartialSummation_characterCumulative chi (y : ℝ)‖ ≤
          (y : ℝ) * C := by
      rw [norm_mul, 𝓚                   ]
      exact mul_le_mul_of_nonneg_left
        (by simpa [C] using
          CharacterPartialSummation_norm_characterCumulative_le hq chi hchi (y : ℝ))
        (by positivity)
    rw [hrepresentation]
    calc
      ‖(y : ℂ) * CharacterPartialSummation_characterCumulative chi (y : ℝ) -
          ∫ t in Ioc (1 : ℝ) y,
            deriv (fun u : ℝ ↦ (u : ℂ)) t *
              CharacterPartialSummation_characterCumulative chi t‖ ≤
          ‖(y : ℂ) * CharacterPartialSummation_characterCumulative chi (y : ℝ)‖ +
            ‖∫ t in Ioc (1 : ℝ) y,
              deriv (fun u : ℝ ↦ (u : ℂ)) t *
                CharacterPartialSummation_characterCumulative chi t‖ := norm_sub_le _ _
      _ ≤ (y : ℝ) * C + C * ((y : ℝ) - 1) :=
        add_le_add hEndpoint hIntegral
      _ ≤ 4 * (y : ℝ) * 𝒦         (q : ℝ) * 𝒩        (q : ℝ) := by
        dsimp [C]
        have hscale := CharacterPartialSummation_characterScale_nonneg hq
        nlinarith

end BoundedGaps.Maynard

end


/- ## Abel continuation and the ordered value at one

Source module `BoundedGaps.BombieriVinogradov.Analytic.NonprincipalLFunctionAbel`. -/

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set

open scoped BigOperators Real Topology

namespace BoundedGaps.Maynard

theorem LFunction_eq_abelIntegral_of_ne_one
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    (s : ℂ) (hs : 0 < s.re) :
    DirichletCharacter.LFunction chi s =
      s * ∫ y in Set.Ioi (1 : ℝ),
        dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
          (y : ℂ) ^ (-(s + 1)) := by
  simpa [dirichletCharacterIntervalSum] using
    LFunction_eq_abelIntegral_of_prefixBound chi hchi
      (2 * 𝒦         (q : ℝ) * 𝒩        (q : ℝ))
      (fun n ↦ by
        simpa [dirichletCharacterIntervalSum] using
          norm_dirichletCharacterPrefixSum_le_two_mul_sqrt_mul_log
            hq chi hchi n)
      s hs

private theorem NonprincipalLFunctionAbel_tendsto_reciprocalPrefix_of_abelIntegral
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (C : ℝ)
    (hprefix : ∀ n : ℕ,
      ‖dirichletCharacterIntervalSum 1 n q chi‖ ≤ C)
    (habel : DirichletCharacter.LFunction chi (1 : ℂ) =
      (1 : ℂ) * ∫ y in Ioi (1 : ℝ),
        dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
          (y : ℂ) ^ (-((1 : ℂ) + 1))) :
    Tendsto (fun x : ℕ ↦ ∑ n ∈ 𝒜          1 x,
      chi (n : ZMod q) / (n : ℂ)) atTop
      (𝓝 (DirichletCharacter.LFunction chi (1 : ℂ))) := by
  let c : ℕ → ℂ := fun n ↦ chi (n : ZMod q)
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-(1 : ℂ))
  have hc0 : c 0 = 0 := by
    simpa [c] using chi.map_zero' (𝓈            hq)
  have hCumulative (n : ℕ) :
      ∑ k ∈ 𝒜          0 n, c k =
        dirichletCharacterIntervalSum 1 n q chi := by
    rw [𝓬                      (𝓱           n), 𝔇              , hc0,
      zero_add, ← 𝓏                              0 n]
    norm_num [c, dirichletCharacterIntervalSum]
  have hfDiff : ∀ t ∈ Ici (1 : ℝ), DifferentiableAt ℝ f t := by
    intro t ht
    exact differentiableAt_id.ofReal_cpow_const
      (zero_lt_one.trans_le ht).ne' (by norm_num)
  have hfInt : LocallyIntegrableOn (deriv f) (Ici (1 : ℝ)) := by
    exact (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one
        (by norm_num))).locallyIntegrableOn
  have hEndpoint : Tendsto
      (fun n : ℕ ↦ f n * ∑ k ∈ 𝒜          0 n, c k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g := fun n : ℕ ↦ C / (n : ℝ))
    · exact Eventually.of_forall fun n ↦ norm_nonneg _
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [hCumulative, norm_mul]
      have hfn : ‖f n‖ = (n : ℝ)⁻¹ := by
        change ‖(n : ℂ) ^ (-(1 : ℂ))‖ = (n : ℝ)⁻¹
        rw [𝕀                   , norm_inv, 𝓚                   ]
      rw [hfn]
      calc
        (n : ℝ)⁻¹ *
            ‖dirichletCharacterIntervalSum 1 n q chi‖ ≤
            (n : ℝ)⁻¹ * C :=
          mul_le_mul_of_nonneg_left (hprefix n)
            (inv_nonneg.mpr (by positivity))
        _ = C / (n : ℝ) := by ring
    · simpa [div_eq_mul_inv] using
        ((tendsto_const_nhds (x := C)).mul
          (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hDom :
      (fun t ↦ deriv f t * ∑ k ∈ 𝒜          0 ⌊t⌋₊, c k) =O[atTop]
        (fun t : ℝ ↦ t ^ (-2 : ℝ)) := by
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with t ht
    rw [norm_mul, hCumulative]
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hderiv : ‖deriv f t‖ = t ^ (-2 : ℝ) := by
      rw [show deriv f t =
          deriv (fun u : ℝ ↦ (u : ℂ) ^ (-(1 : ℂ))) t by rfl,
        deriv_ofReal_cpow_const ht0.ne' (by norm_num), norm_mul,
        norm_neg, norm_one, one_mul,
        ė                                   ht0]
      norm_num
    rw [hderiv]
    have hgNonneg : 0 ≤ t ^ (-2 : ℝ) := 𝔤                ht0.le _
    calc
      t ^ (-2 : ℝ) *
          ‖dirichletCharacterIntervalSum 1 ⌊t⌋₊ q chi‖ ≤
          t ^ (-2 : ℝ) * C :=
        mul_le_mul_of_nonneg_left (hprefix _) hgNonneg
      _ = C * ‖t ^ (-2 : ℝ)‖ := by
        rw [𝒻               , abs_of_nonneg hgNonneg]
        ring
  have hconv := tendsto_sum_mul_atTop_nhds_one_sub_integral₀
    (f := f) (l := 0) c hc0 hfDiff hfInt hEndpoint hDom
      (integrableAtFilter_rpow_atTop_iff.mpr (by norm_num))
  have hleft (n : ℕ) :
      (∑ k ∈ 𝒜          0 n, f k * c k) =
        ∑ k ∈ 𝒜          1 n,
          chi (k : ZMod q) / (k : ℂ) := by
    rw [𝓬                      (𝓱           n), 𝔇              , hc0,
      mul_zero, zero_add, ← 𝓏                              0 n]
    norm_num [f, c, 𝕀                   , div_eq_mul_inv, mul_comm]
  have hright :
      0 - ∫ t in Ioi (1 : ℝ),
          deriv f t * ∑ k ∈ 𝒜          0 ⌊t⌋₊, c k =
        DirichletCharacter.LFunction chi (1 : ℂ) := by
    rw [habel, one_mul, zero_sub, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change -(deriv f t * ∑ k ∈ 𝒜          0 ⌊t⌋₊, c k) = _
    rw [show deriv f t =
        deriv (fun u : ℝ ↦ (u : ℂ) ^ (-(1 : ℂ))) t by rfl,
      deriv_ofReal_cpow_const (zero_lt_one.trans ht).ne' (by norm_num),
      hCumulative]
    ring_nf
  rw [← hright]
  exact hconv.congr' (Eventually.of_forall hleft)

theorem tendsto_dirichletCharacterReciprocalPrefix_atTop
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1) :
    Tendsto
      (fun x : ℕ ↦ ∑ n ∈ 𝒜          1 x,
        chi (n : ZMod q) / (n : ℂ))
      atTop (𝓝 (DirichletCharacter.LFunction chi (1 : ℂ))) := by
  let C : ℝ := 2 * 𝒦         (q : ℝ) * 𝒩        (q : ℝ)
  apply NonprincipalLFunctionAbel_tendsto_reciprocalPrefix_of_abelIntegral hq chi C
  · intro n
    simpa [C] using
      norm_dirichletCharacterPrefixSum_le_two_mul_sqrt_mul_log
        hq chi hchi n
  · exact LFunction_eq_abelIntegral_of_ne_one
      hq chi hchi (1 : ℂ) (by norm_num)

theorem norm_LFunction_one_sub_dirichletCharacterReciprocalPrefix_le
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    (x : ℕ) (hx : 0 < x) :
    ‖DirichletCharacter.LFunction chi (1 : ℂ) -
        ∑ n ∈ 𝒜          1 x,
          chi (n : ZMod q) / (n : ℂ)‖ ≤
      4 * 𝒦         (q : ℝ) * 𝒩        (q : ℝ) / (x : ℝ) := by
  let P : ℕ → ℂ := fun y ↦ ∑ n ∈ 𝒜          1 y,
    chi (n : ZMod q) / (n : ℂ)
  have htail {y : ℕ} (hxy : x ≤ y) :
      P y - P x = ∑ n ∈ 𝒱          x y,
        chi (n : ZMod q) / (n : ℂ) := by
    have hunion : 𝒜          1 x ∪ 𝒱          x y =
        𝒜          1 y := by
      ext n
      simp only [𝕦               , 𝒬             , 𝓁             ]
      constructor
      · rintro (hn | hn) <;> omega
      · intro hn
        by_cases hnx : n ≤ x
        · exact Or.inl ⟨hn.1, hnx⟩
        · exact Or.inr ⟨lt_of_not_ge hnx, hn.2⟩
    have hdis : Disjoint (𝒜          1 x) (𝒱          x y) := by
      rw [𝕌                   ]
      intro n hncc hnoc
      simp only [𝒬             ] at hncc
      simp only [𝓁             ] at hnoc
      omega
    change (∑ n ∈ 𝒜          1 y,
        chi (n : ZMod q) / (n : ℂ)) -
      (∑ n ∈ 𝒜          1 x,
        chi (n : ZMod q) / (n : ℂ)) = _
    rw [← hunion, 𝕣                hdis]
    ring
  have hconv :=
    tendsto_dirichletCharacterReciprocalPrefix_atTop hq chi hchi
  have hlim : Tendsto (fun y ↦ ‖P y - P x‖) atTop
      (𝓝 ‖DirichletCharacter.LFunction chi (1 : ℂ) - P x‖) := by
    exact (hconv.sub_const (P x)).norm
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop x] with y hxy
  rw [htail hxy]
  exact norm_dirichletCharacterReciprocalIntervalSum_le
    hq chi hchi x y hx

end BoundedGaps.Maynard

end

namespace OMA.E1140

/-- The error in the triangular sum is a periodic quadratic in the fractional part. -/
noncomputable def periodic (u : ℝ) := 𝓥         u * (1-𝓥         u)

theorem periodic_nonneg (u : ℝ) : 0 ≤ periodic u :=
  mul_nonneg (𝔦                _) (sub_nonneg.mpr (𝔄                _).le)

theorem periodic_le (u : ℝ) : periodic u ≤ 1 := by
  have hu := 𝔄                u
  unfold periodic
  nlinarith [sq_nonneg (𝓥         u)]

private theorem periodic_lipschitz_le {u v : ℝ} (h : u ≤ v) :
    |periodic v-periodic u| ≤ v-u := by
  have up := 𝔦                u
  have vp := 𝔦                v
  have uq := 𝔄                u
  have vq := 𝔄                v
  have uf := 𝕢                   u
  have vf := 𝕢                   v
  have hf := Int.floor_mono h
  by_cases he : ⌊u⌋ = ⌊v⌋
  · rw [he] at uf
    have hd : 𝓥         v-𝓥         u = v-u := by linarith
    have hmul : periodic v-periodic u =
        (v-u)*(1-𝓥         v-𝓥         u) := by
      rw [← hd]
      unfold periodic
      ring
    rw [hmul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h)]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (sub_nonneg.mpr h)).trans_eq (mul_one _)
  · have hcross : (⌊u⌋ : ℝ)+1 ≤ (⌊v⌋ : ℝ) := by exact_mod_cast (show ⌊u⌋+1 ≤ ⌊v⌋ by omega)
    have lu := periodic_nonneg u
    have lv := periodic_nonneg v
    have eu : periodic u ≤ 1-𝓥         u := by
      unfold periodic
      nlinarith [sq_nonneg (1-𝓥         u)]
    have ev : periodic v ≤ 𝓥         v := by
      unfold periodic
      nlinarith [sq_nonneg (𝓥         v)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem periodic_lipschitz (u v : ℝ) : |periodic v-periodic u| ≤ |v-u| := by
  rcases le_total u v with h | h
  · simpa [abs_of_nonneg (sub_nonneg.mpr h)] using periodic_lipschitz_le h
  · rw [abs_sub_comm (periodic v),abs_sub_comm v,abs_of_nonneg (sub_nonneg.mpr h)]
    exact periodic_lipschitz_le h

/-- The discrepancy between a linearly smoothed divisor sum and its continuous main term. -/
noncomputable def correction (X t : ℝ) := -1/2 + t/(2*X)*periodic (X/t)

theorem triangular_identity (X t : ℝ) (hX : 0 < X) (ht : 0 < t) :
    let k : ℝ := ⌊X/t⌋
    k-t/X*(k*(k+1)/2) = X/(2*t)+correction X t := by
  dsimp [correction, periodic]
  rw [← Int.self_sub_floor]
  field_simp
  ring

theorem correction_step {X t : ℝ} (hX : 0 < X) (ht : 0 < t) :
    |correction X (t+1)-correction X t| ≤ 1/(2*X)+1/(2*t) := by
  have htp : 0 < t+1 := by linarith
  have hd : X/t-X/(t+1) = X/(t*(t+1)) := by field_simp; ring
  have hdpos : 0 ≤ X/t-X/(t+1) := by rw [hd]; positivity
  have hper : |periodic (X/(t+1))-periodic (X/t)| ≤ X/(t*(t+1)) := by
    rw [←hd, ←abs_of_nonneg hdpos, abs_sub_comm (X/t)]
    exact periodic_lipschitz _ _
  have heq : correction X (t+1)-correction X t =
      1/(2*X)*periodic (X/t)+(t+1)/(2*X)*(periodic (X/(t+1))-periodic (X/t)) := by
    unfold correction
    ring
  rw [heq]
  apply (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (periodic_nonneg _), abs_of_nonneg (by positivity : 0 ≤ 1/(2*X))]
    exact (mul_le_mul_of_nonneg_left (periodic_le _) (by positivity)).trans_eq (mul_one _)
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t+1)/(2*X))]
    apply (mul_le_mul_of_nonneg_left hper (by positivity)).trans_eq
    field_simp

end OMA.E1140

namespace OMA.E1140
open Finset

/-- The triangular correction itself is bounded on the full divisor interval. -/
theorem correction_abs {X t : ℝ} (ht : 0 < t) (htX : t ≤ X) :
    |correction X t| ≤ 1/2 := by
  have hX := ht.trans_le htX
  have hr : t/(2*X) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hp := mul_nonneg (by positivity : 0 ≤ t/(2*X)) (periodic_nonneg (X/t))
  have hq := mul_le_mul_of_nonneg_left (periodic_le (X/t)) (by positivity : 0 ≤ t/(2*X))
  unfold correction
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Summing a character against the triangular correction costs at most a logarithm of the interval length. -/
theorem correction_sum {X : ℕ} (hX : 0 < X) (g : ℕ → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ m ≤ X, ‖∑ i ∈ range m, g i‖ ≤ B) :
    ‖∑ i ∈ range X, (correction X (i+1) : ℝ) • g i‖ ≤
      (2+𝒩        X)*B := by
  let G : ℕ → ℂ := fun m => ∑ i ∈ range m, g i
  let f : ℕ → ℝ := fun i => correction X ((i:ℝ)+1)
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have hend : f (X-1) = correction X X := by
    unfold f
    congr 1
    norm_cast
    omega
  have hf0 : ‖f (X-1) • G X‖ ≤ 1/2*B := by
    rw [norm_smul,𝒻               ,hend]
    exact mul_le_mul (correction_abs hx le_rfl) (hb _ le_rfl) (norm_nonneg _) (by norm_num)
  have hstep (i : ℕ) (hi : i < X-1) :
      ‖(f (i+1)-f i) • G (i+1)‖ ≤ (1/(2*(X:ℝ)) + 1/(2*((i:ℝ)+1)))*B := by
    rw [norm_smul,𝒻               ]
    apply mul_le_mul _ (hb _ (by omega)) (norm_nonneg _) (by positivity)
    simpa [f, 𝓓           , 𝓹           ] using correction_step hx (show 0 < (i:ℝ)+1 by positivity)
  have hsum : ∑ i ∈ range X, (1/(2*(X:ℝ)) + 1/(2*((i:ℝ)+1)))*B =
      (1/2+(harmonic X:ℝ)/2)*B := by
    rw [← 𝓫             , 𝒿                     ]
    congr 1
    have hreal : ∑ i ∈ range X, 1/(2*((i:ℝ)+1)) = (harmonic X : ℝ)/2 := by
      simp only [harmonic, 𝔜           , 𝓸           , 𝓓           , 𝓹           ]
      rw [𝔈             ]
      apply 𝒥                rfl
      intro i _
      push_cast
      rw [one_div, mul_inv_rev]
      ring
    rw [hreal,𝔘               ,𝔔                ,nsmul_eq_mul]
    field_simp
  have bound : (∑ i ∈ range (X-1), ‖(f (i+1)-f i) • G (i+1)‖) ≤ (1/2+(harmonic X:ℝ)/2)*B := by
    calc
      ∑ i ∈ range (X-1), ‖(f (i+1)-f i) • G (i+1)‖ ≤
          ∑ i ∈ range (X-1), (1/(2*(X:ℝ))+1/(2*((i:ℝ)+1)))*B :=
        𝒰                 (fun i hi => hstep i (𝒾.mp                hi))
      _ ≤ ∑ i ∈ range X, (1/(2*(X:ℝ))+1/(2*((i:ℝ)+1)))*B :=
        𝔐                                     (ı                 (by omega)) (by intros; positivity)
      _ = (1/2+(harmonic X:ℝ)/2)*B := hsum
  change ‖∑ i ∈ range X, f i • g i‖ ≤ _
  rw [ĝ                        ]
  apply (norm_sub_le _ _).trans
  apply (add_le_add hf0 ((norm_sum_le _ _).trans bound)).trans
  have hh := harmonic_le_one_add_log X
  have hl := 𝓔               (show (1:ℝ) ≤ X by exact_mod_cast hX)
  calc
      1/2*B + (1/2+(harmonic X:ℝ)/2)*B = (1+(harmonic X:ℝ)/2)*B := by ring
      _ ≤ (2+𝒩        X)*B := mul_le_mul_of_nonneg_right (by linarith) hB

end OMA.E1140

/- Finite divisor-pair reindexing adapted from the FormalPantheon BoundedGaps library,
commit ffbb65c21afc8a36ace67720f1b0df1c63d26bd1 (PositiveDivisorPairReindex and
QuadraticZetaDirectEulerRemainder). The smoothed identity here uses the periodic quadratic
correction to the triangular sum. -/
namespace OMA.E1140
open scoped BigOperators
noncomputable section
def positiveFactorPairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  (𝒱          0 Q ×ˢ 𝒱          0 Q).filter
    (fun p ↦ p.1 * p.2 ≤ Q)

/-- Reindex positive products and their divisor antidiagonals by ordered
positive factor pairs. -/
theorem sum_divisorsAntidiagonal_up_to_eq_sum_positiveFactorPairs
    {Q : ℕ} {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) :
    (∑ q ∈ 𝒱          0 Q,
      ∑ p ∈ q.divisorsAntidiagonal, f p.1 p.2) =
      ∑ p ∈ positiveFactorPairs Q, f p.1 p.2 := by
  let T : Finset ℕ := 𝒱          0 Q
  let g : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2
  have hmaps : ∀ p ∈ positiveFactorPairs Q, g p ∈ T := by
    intro p hp
    rcases 𝒯.mp                 hp with ⟨hp, hprod⟩
    rcases 𝒶.mp                  hp with ⟨hp₁, hp₂⟩
    rw [𝓁             ] at hp₁ hp₂
    exact 𝓁.mpr              ⟨𝓼           hp₁.1 hp₂.1, hprod⟩
  have hfiber := Ĥ                              
    (s := positiveFactorPairs Q) (t := T) hmaps
    (fun p ↦ f p.1 p.2)
  rw [← hfiber]
  apply 𝒥                rfl
  intro q hq
  rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (N := Q)]
  · apply 𝒥               
    · ext p
      simp only [positiveFactorPairs, g, 𝒯                ]
      constructor
      · rintro ⟨hp, hprod⟩
        exact ⟨⟨hp, hprod.le.trans (𝓁.mp              hq).2⟩, hprod⟩
      · rintro ⟨⟨hp, _⟩, hprod⟩
        exact ⟨hp, hprod⟩
    · intro p _
      rfl
  · exact (𝓁.mp              hq).1.ne'
  · exact (𝓁.mp              hq).2

/-- Reindex a positive modulus and one of its divisors by the divisor and its
positive complementary factor. -/
theorem sum_divisors_up_to_eq_sum_positiveFactorPairs
    {Q : ℕ} {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) :
    (∑ q ∈ 𝒱          0 Q,
      ∑ d ∈ q.divisors, f q d) =
      ∑ p ∈ positiveFactorPairs Q,
        f (p.1 * p.2) p.1 := by
  calc
    (∑ q ∈ 𝒱          0 Q, ∑ d ∈ q.divisors, f q d) =
        ∑ q ∈ 𝒱          0 Q,
          ∑ p ∈ q.divisorsAntidiagonal,
            f (p.1 * p.2) p.1 := by
      apply 𝒥                rfl
      intro q hq
      rw [← Nat.sum_divisorsAntidiagonal
        (f := fun d _k ↦ f q d)]
      apply 𝒥                rfl
      intro p hp
      rw [Nat.mem_divisorsAntidiagonal] at hp
      rw [hp.1]
    _ = _ :=
      sum_divisorsAntidiagonal_up_to_eq_sum_positiveFactorPairs
        (fun d k ↦ f (d * k) d)

private theorem mem_positiveFactorPairs_quadratic
    {X : ℕ} (p : ℕ × ℕ) :
    p ∈ positiveFactorPairs X ↔
      p.1 ∈ 𝒜          1 X ∧ p.2 ∈ 𝒜          1 (X / p.1) := by
  constructor
  · intro hp
    rcases 𝒯.mp                 hp with ⟨hp, hprod⟩
    rcases 𝒶.mp                  hp with ⟨hp₁, hp₂⟩
    rw [𝓁             ] at hp₁ hp₂
    exact ⟨𝒬.mpr              ⟨hp₁.1, hp₁.2⟩,
      𝒬.mpr              ⟨hp₂.1,
        (𝓙                     hp₁.1).mpr (by
          simpa only [𝓭           ] using hprod)⟩⟩
  · rintro ⟨hm, hk⟩
    rw [𝒬             ] at hm hk
    have hprod : p.1 * p.2 ≤ X := by
      simpa only [𝓭           ] using
        (𝓙                     hm.1).mp hk.2
    exact 𝒯.mpr                
      ⟨𝒶.mpr                 
        ⟨𝓁.mpr              hm,
          𝓁.mpr             
            ⟨hk.1, hk.2.trans (𝔫               X p.1)⟩⟩,
        hprod⟩

private theorem sum_divisors_cutoff_eq_nested_quadratic
    {X : ℕ} (f : ℕ → ℕ → ℂ) :
    (∑ n ∈ 𝒜          1 X, ∑ d ∈ n.divisors, f n d) =
      ∑ a ∈ 𝒜          1 X, ∑ b ∈ 𝒜          1 (X / a), f (a * b) a := by
  calc
    (∑ n ∈ 𝒜          1 X, ∑ d ∈ n.divisors, f n d) =
        ∑ n ∈ 𝒱          0 X, ∑ d ∈ n.divisors, f n d := by
      rw [show 𝒜          1 X = 𝒱          0 X by
        simpa using ŏ                           0 X]
    _ = ∑ p ∈ positiveFactorPairs X, f (p.1 * p.2) p.1 :=
      sum_divisors_up_to_eq_sum_positiveFactorPairs f
    _ = ∑ a ∈ 𝒜          1 X, ∑ b ∈ 𝒜          1 (X / a),
          f (a * b) a := by
      exact ģ                          (f := fun a b ↦ f (a * b) a)
        (positiveFactorPairs X) (𝒜          1 X)
        (fun a ↦ 𝒜          1 (X / a))
        mem_positiveFactorPairs_quadratic

theorem zetaMul_cutoff_eq_nested_quadratic
    {q X : ℕ} (chi : DirichletCharacter ℂ q) (w : ℕ → ℂ) :
    (∑ n ∈ 𝒜          1 X, chi.zetaMul n * w n) =
      ∑ a ∈ 𝒜          1 X, ∑ b ∈ 𝒜          1 (X / a),
        chi (a : ZMod q) * w (a * b) := by
  have hz : (∑ n ∈ 𝒜          1 X, chi.zetaMul n * w n) =
      ∑ n ∈ 𝒜          1 X,
        (∑ d ∈ n.divisors, chi (d : ZMod q)) * w n := by
    apply 𝒥                rfl
    intro n hn
    congr 1
    rw [DirichletCharacter.zetaMul,
      𝕵                                    ]
    apply 𝒥                rfl
    intro d hd
    simp only [toArithmeticFunction, 𝕸                        ,
      if_neg (𝓐                       hd).ne']
  rw [hz]
  simp_rw [𝓫             ]
  rw [sum_divisors_cutoff_eq_nested_quadratic]


end
end OMA.E1140

namespace OMA.E1140
open Finset

private theorem triangular_sum (k : ℕ) (a X : ℝ) :
    ∑ j ∈ Icc 1 k, (1-a*j/X) = (k:ℝ)-a/X*((k:ℝ)*((k:ℝ)+1)/2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k+1),ih]
    push_cast
    ring

theorem divisor_weight {a X : ℕ} (hX : 0 < X) (ha : 0 < a) :
    ∑ j ∈ Icc 1 (X/a), (1-(a:ℝ)*j/X) = (X:ℝ)/(2*a)+correction X a := by
  rw [triangular_sum]
  have hi := triangular_identity (X:ℝ) (a:ℝ) (by positivity) (by positivity)
  have hfloor : ((X/a:ℕ):ℝ) = ((⌊(X:ℝ)/a⌋:ℤ):ℝ) := by
    rw [← Nat.floor_div_eq_div (K:=ℝ)]
    exact natCast_floor_eq_intCast_floor (by positivity)
  simpa only [←hfloor] using hi

theorem smooth_discrete {q X : ℕ} (χ : DirichletCharacter ℂ q) (hX : 0 < X) :
    (∑ n ∈ Icc 1 X, χ.zetaMul n * ((1-(n:ℝ)/X : ℝ):ℂ)) =
      ((X:ℂ)/2)*(∑ d ∈ Icc 1 X, χ (d:ZMod q)/(d:ℂ)) +
        ∑ d ∈ Icc 1 X, (correction X d) • χ (d:ZMod q) := by
  rw [zetaMul_cutoff_eq_nested_quadratic, 𝒵             , ← 𝒿                     ]
  apply 𝒥                rfl
  intro d hd
  rw [← 𝒵             ]
  have ht := congrArg Ĕ              (divisor_weight hX (𝒬.mp              hd).1)
  simp only [𝕓                 ,ē                 ] at ht
  simp only [𝓃           ]
  rw [ht,𝕙                ]
  simp only [Ē                 ,Đ                 ,ď                     ,Ď                   ]
  ring

end OMA.E1140

namespace OMA.E1140
open Finset

/-- A linear upper bound for character partial sums controls the reciprocal tail. -/
theorem reciprocal_range {X Y : ℕ} (hx : 0 < X) (hxy : X < Y) (g : ℕ → ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : ∀ m ≤ Y, ‖∑ i ∈ range m, g i‖ ≤ a*m+b) :
    ‖∑ i ∈ Ico X Y, (1/((i:ℝ)+1)) • g i‖ ≤
      a*(3+𝒩        Y)+3*b/X := by
  let f : ℕ → ℝ := fun i => 1/((i:ℝ)+1)
  let G : ℕ → ℂ := fun m => ∑ i ∈ range m, g i
  have xx : (0:ℝ) < X := by exact_mod_cast hx
  have yy : (X:ℝ) ≤ Y := by exact_mod_cast hxy.le
  have hh : (0:ℝ) < Y := xx.trans_le yy
  have pos (i : ℕ) : 0 < f i := by dsimp [f]; positivity
  have hend : f (Y-1)=1/(Y:ℝ) := by
    unfold f
    congr 1
    norm_cast
    omega
  have last : ‖f (Y-1) • G Y‖ ≤ a+b/X := by
    rw [norm_smul,𝒻               ,hend,abs_of_nonneg (by positivity : 0 ≤ 1/(Y:ℝ))]
    calc
      (1/(Y:ℝ))*‖G Y‖ ≤ (1/(Y:ℝ))*(a*Y+b) := mul_le_mul_of_nonneg_left (hp _ le_rfl) (by positivity)
      _ = a+b/Y := by field_simp
      _ ≤ a+b/X := add_le_add_right (div_le_div_of_nonneg_left hb xx yy) _
  have first : ‖f X • G X‖ ≤ a+b/X := by
    rw [norm_smul,𝒻               ,abs_of_nonneg (pos X).le]
    calc
      f X*‖G X‖ ≤ (1/(X:ℝ))*(a*X+b) := by
        apply mul_le_mul _ (hp _ hxy.le) (norm_nonneg _) (by positivity)
        exact one_div_le_one_div_of_le xx (by linarith : (X:ℝ) ≤ X+1)
      _ = a+b/X := by field_simp
  have diff (i : ℕ) : f i - f (i+1) = 1/(((i:ℝ)+1)*((i:ℝ)+2)) := by
    dsimp [f]
    push_cast
    field_simp
    ring
  have each (i : ℕ) (hi : i ∈ Ico X (Y-1)) :
      ‖(f (i+1)-f i) • G (i+1)‖ ≤ a*f i+b*(f i-f (i+1)) := by
    have hpos : 0 ≤ f i-f (i+1) := by rw [diff]; positivity
    rw [norm_smul, 𝒻               , abs_sub_comm, abs_of_nonneg hpos]
    apply (mul_le_mul_of_nonneg_left (hp (i+1) (by have := (𝓉.mp              hi).2; omega)) hpos).trans
    rw [mul_add]
    apply add_le_add _ (le_of_eq (mul_comm _ _))
    rw [diff]
    dsimp [f]
    push_cast
    have h1 : 0 < (i:ℝ)+1 := by positivity
    have h2 : 0 < (i:ℝ)+2 := by positivity
    calc
      1/(((i:ℝ)+1)*(i+2))*(a*(i+1)) = a*(1/(i+2)) := by field_simp
      _ ≤ a*(1/(i+1)) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le h1 (by linarith)) ha
  have hdiff : ∑ i ∈ Ico X (Y-1), (f i-f (i+1)) ≤ 1/(X:ℝ) := by
    rw [𝔾                     _ (by omega)]
    simp only [Ĝ                    ]
    have hhf : f X ≤ 1/(X:ℝ) := one_div_le_one_div_of_le xx (by linarith)
    linarith [(pos (Y-1))]
  have hH : ∑ i ∈ Ico X (Y-1), f i ≤ 1+𝒩        Y := by
    apply (𝔐                                     (t := 𝒢            Y) ?_ (fun i _ _ => (pos i).le)).trans
    · simpa [f,harmonic,𝔜           ,𝓸           ,one_div] using harmonic_le_one_add_log Y
    · intro i hi
      exact 𝒾.mpr                (by have := (𝓉.mp              hi).2; omega)
  have hsum : (∑ i ∈ Ico X (Y-1), ‖(f (i+1)-f i) • G (i+1)‖) ≤
      a*(1+𝒩        Y)+b*(1/(X:ℝ)) := by
    apply (𝒰                 each).trans
    rw [𝒿                     , ←𝒵             , ←𝒵             ]
    exact add_le_add (mul_le_mul_of_nonneg_left hH ha) (mul_le_mul_of_nonneg_left hdiff hb)
  change ‖∑ i ∈ Ico X Y, f i • g i‖ ≤ _
  rw [ĭ                       _ _ hxy]
  apply (norm_sub_le _ _).trans
  calc
    _ ≤ (a+b/X+(a+b/X))+(a*(1+𝒩        Y)+b*(1/(X:ℝ))) :=
      add_le_add ((norm_sub_le _ _).trans (add_le_add last first)) ((norm_sum_le _ _).trans hsum)
    _ = _ := by ring
end OMA.E1140

namespace OMA.E1140
open Finset
private theorem sum_one_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ d ∈ Icc 1 n, f d) = ∑ i ∈ range n, f (i+1) := by
  rw [Ĳ                  , Į                   f 0 n (c:=1)]
  simp only [Nat.zero_add,𝔖                              ]

/-- Character cancellation up to Y and a reciprocal tail at Y suffice for the smoothed estimate at X. -/
theorem smooth_from_prefix {q X Y : ℕ} (χ : DirichletCharacter ℂ q) (hx : 0 < X)
    (hxy : X < Y) {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (L : ℂ)
    (hprefix : ∀ m ≤ Y, ‖∑ i ∈ range m, χ ((i+1:ℕ):ZMod q)‖ ≤ a*m+b)
    (tail : ‖(∑ d ∈ Icc 1 Y, χ (d:ZMod q)/(d:ℂ))-L‖ ≤ δ) :
    ‖(∑ n ∈ Icc 1 X, χ.zetaMul n * ((1-(n:ℝ)/X : ℝ):ℂ)) - ((X:ℂ)/2)*L‖ ≤
      (2+𝒩        X)*(a*X+b) + ((X:ℝ)/2)*(a*(3+𝒩        Y)+3*b/X+δ) := by
  let g := fun i : ℕ => χ ((i+1:ℕ):ZMod q)
  let f := fun i : ℕ => (1/((i:ℝ)+1)) • g i
  let R := fun n : ℕ => ∑ d ∈ Icc 1 n, χ (d:ZMod q)/(d:ℂ)
  have hR (n : ℕ) : R n = ∑ i ∈ range n, f i := by
    dsimp only [R]
    rw [sum_one_shift]
    apply 𝒥                rfl
    intro i _
    dsimp only [f,g]
    rw [𝕙                ]
    push_cast
    ring
  have hkernel : ‖∑ d ∈ Icc 1 X, (correction X d) • χ (d:ZMod q)‖ ≤
      (2+𝒩        X)*(a*X+b) := by
    rw [sum_one_shift]
    simpa only [𝓓           , 𝓹           , g] using correction_sum hx g (by positivity : 0 ≤ a*(X:ℝ)+b)
      (by
        intro m hm
        apply (hprefix m (hm.trans hxy.le)).trans
        exact add_le_add_left (mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ (X:ℝ) by exact_mod_cast hm) ha) b)
  have hrec : ‖R X - R Y‖ ≤ a*(3+𝒩        Y)+3*b/X := by
    rw [norm_sub_rev,hR,hR,← 𝔾                     _ hxy.le]
    exact reciprocal_range hx hxy g ha hb hprefix
  have ht : ‖R X-L‖ ≤ a*(3+𝒩        Y)+3*b/X+δ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (R Y) _).trans (add_le_add hrec tail)
  rw [smooth_discrete χ hx]
  change ‖((X:ℂ)/2)*R X+_ - ((X:ℂ)/2)*L‖ ≤ _
  rw [show ∀ c : ℂ, ((X:ℂ)/2)*R X+c-((X:ℂ)/2)*L = c+((X:ℂ)/2)*(R X-L) by intro c; ring]
  apply (norm_add_le _ _).trans (add_le_add hkernel ?_)
  rw [norm_mul, norm_div,𝓚                   ,ĕ                 ]
  exact mul_le_mul_of_nonneg_left ht (by positivity)
end OMA.E1140

namespace OMA.E1140
open Filter
private theorem eventually_log_plus_three : ∀ᶠ p : ℕ in atTop,
    3+𝒩        p ≤ (p:ℝ)^(1/4096:ℝ) := by
  have e : (0:ℝ)<1/4096 := by norm_num
  have h := (isLittleO_log_rpow_atTop e).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  have large := ((tendsto_rpow_atTop e).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 6)
  filter_upwards [h.bound (show (0:ℝ)<1/2 by norm_num),large,eventually_ge_atTop 1] with p small hp hp1
  have pp : 0 ≤ (p:ℝ)^(1/4096:ℝ) := by positivity
  have pl := 𝓔               (show (1:ℝ)≤p by exact_mod_cast hp1)
  simp only [𝔉                  ,𝒻               ,abs_of_nonneg pp,abs_of_nonneg pl] at small
  change 6 ≤ (p:ℝ)^(1/4096:ℝ) at hp
  linarith

theorem prefix_error_window : ∀ᶠ p : ℕ in atTop,
    let X := 𝒴        p / 4
    let a := 8*(p:ℝ)^(-(1/512:ℝ))
    let b := 48*(p:ℝ)^(63/128:ℝ)
    let δ := (p:ℝ)^(-(1/4:ℝ))
    (2+𝒩        X)*(a*X+b) + ((X:ℝ)/2)*(a*(3+𝒩        (p-1:ℕ))+3*b/X+δ)
    ≤ 400*(p:ℝ)^(2041/4096:ℝ) := by
  filter_upwards [eventually_log_plus_three,eventually_pollackCutoff_bounds,eventually_ge_atTop 3] with p logs cut p3
  let X := 𝒴        p / 4
  let P : ℝ := p
  let K := P^(2040/4096:ℝ)
  let S := P^(1/4096:ℝ)
  let a := 8*P^(-(1/512:ℝ))
  let b := 48*P^(63/128:ℝ)
  let δ := P^(-(1/4:ℝ))
  have pp : 0<P := by dsimp [P]; positivity
  have p1 : 1≤P := by dsimp [P]; exact_mod_cast (show 1≤p by omega)
  have x1 : 1≤X := cut.1
  have xx : (0:ℝ)<X := by exact_mod_cast x1
  have xa : (X:ℝ)≤P^(1/2:ℝ) := cut.2.2.2.2
  have xlep : X≤p := by change 𝒴        p / 4 ≤ p; exact (𝔫               _ _).trans (𝕹                _)
  have LX : 2+𝒩        X ≤ S := by
    have hl := 𝓨               xx (show (X:ℝ)≤p by exact_mod_cast xlep)
    dsimp [S,P]
    linarith
  have LY : 3+𝒩        (p-1:ℕ) ≤ S := by
    have yy : (0:ℝ)<(p-1:ℕ) := by exact_mod_cast (show 0<p-1 by omega)
    have hl := 𝓨               yy (show ((p-1:ℕ):ℝ)≤p by exact_mod_cast 𝕧          p 1)
    dsimp [S,P]
    linarith
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have b0 : 0 ≤ b := by dsimp [b]; positivity
  have d0 : 0 ≤ δ := by dsimp [δ]; positivity
  have K0 : 0 ≤ K := by dsimp [K]; positivity
  have S1 : 1 ≤ S := Real.one_le_rpow p1 (by norm_num)
  have S0 : 0 ≤ S := by linarith
  have ax : a*X≤8*K := by
    apply (mul_le_mul_of_nonneg_left xa a0).trans_eq
    dsimp [a,K]
    rw [mul_assoc, ←𝓽             pp]
    congr 2
    norm_num
  have bb : b≤48*K := mul_le_mul_of_nonneg_left (𝔙                                p1 (by norm_num)) (by norm_num)
  have xδ : (X:ℝ)*δ ≤ K := by
    apply (mul_le_mul_of_nonneg_right xa d0).trans
    dsimp [δ,K]
    rw [←𝓽             pp]
    exact 𝔙                                p1 (by norm_num)
  have KS : K*S = P^(2041/4096:ℝ) := by
    dsimp [K,S]
    rw [← 𝓽             pp]
    congr 1
    norm_num
  have kE : K ≤ K*S := by simpa using mul_le_mul_of_nonneg_left S1 K0
  change (2+𝒩        X)*(a*X+b)+((X:ℝ)/2)*(a*(3+𝒩        (p-1:ℕ))+3*b/X+δ) ≤ 400*P^(2041/4096:ℝ)
  rw [←KS]
  have h₀ : (2+𝒩        X)*(a*X+b) ≤ S*(56*K) := by
    exact mul_le_mul LX (by linarith) (by positivity) S0
  have h₁ : a*X*(3+𝒩        (p-1:ℕ)) ≤ 8*K*S :=
    (mul_le_mul_of_nonneg_left LY (by positivity)).trans (mul_le_mul_of_nonneg_right ax S0)
  have id : ((X:ℝ)/2)*(a*(3+𝒩        (p-1:ℕ))+3*b/X+δ) =
      (a*X*(3+𝒩        (p-1:ℕ))+3*b+X*δ)/2 := by field_simp
  rw [id]
  nlinarith

end OMA.E1140

open Filter
namespace OMA.E1140

theorem reciprocal_tail_window : ∀ᶠ p : ℕ in atTop,
    4 * 𝒦         ((8*p:ℕ):ℝ) * 𝒩        ((8*p:ℕ):ℝ) / ((p-1:ℕ):ℝ) ≤
      (p:ℝ)^(-(1/4:ℝ)) := by
  have e : (0:ℝ)<1/4 := by norm_num
  have h := (isLittleO_log_rpow_atTop e).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.bound (show (0:ℝ)<1/48 by norm_num),eventually_ge_atTop 8] with p small p8
  have p8' : (8:ℝ) ≤ p := by exact_mod_cast p8
  have pp : (0:ℝ)<p := by linarith
  have pl := 𝓔               (show (1:ℝ)≤p by linarith)
  have pow0 := 𝔤                pp.le (1/4:ℝ)
  simp only [𝔉                  ,𝒻               ,abs_of_nonneg pow0,abs_of_nonneg pl] at small
  have logbound : 𝒩        (8*(p:ℝ)) ≤ 2*𝒩        p := by
    rw [Real.log_mul (by norm_num) (ne_of_gt pp)]
    linarith [𝓨               (by norm_num : (0:ℝ)<8) p8']
  have sqrtbound : 𝒦         (8*(p:ℝ)) ≤ 3 * 𝒦         p := by
    rw [𝖃             (by norm_num : (0:ℝ)≤8)]
    exact mul_le_mul_of_nonneg_right (by norm_num [ŝ               ]) (by positivity)
  have log0 : 0 ≤ 𝒩        (8*(p:ℝ)) := 𝓔               (by linarith)
  push_cast [𝕐            (show 1≤p by omega)] 
  apply (div_le_iff₀ (by linarith : (0:ℝ)<p-1)).mpr
  have scale : 𝒦         p * (p:ℝ)^(1/4:ℝ) = (p:ℝ)^(-(1/4:ℝ)) * (p:ℝ) := by
    rw [Ş                ,←𝓽             pp]
    conv_rhs => rhs; rw [← Real.rpow_one (p:ℝ)]
    rw [←𝓽             pp]
    norm_num
  have envelope := mul_le_mul sqrtbound logbound log0 (by positivity : 0≤3*𝒦         p)
  have absorb := mul_le_mul_of_nonneg_left small (𝓣                (p:ℝ))
  have hpwr : 0 ≤ (p:ℝ)^(-(1/4:ℝ)) := by positivity
  nlinarith [mul_nonneg hpwr (show 0≤(p:ℝ)-2 by linarith)]

end OMA.E1140

open Filter
namespace OMA.E1140

theorem complete_smoothed : OMA.R_Erdos1140_erdos_1140_R2.H2 := by
  filter_upwards [attached_prefixes, prefix_error_window, reciprocal_tail_window,
    eventually_pollackCutoff_bounds, eventually_ge_atTop 8] with p prefixes window tails cut p8
  intro hp _ χ attached
  let X := 𝒴        p / 4
  let Y := p-1
  obtain ⟨χ₀,nontriv,_,att₀⟩ := exists_attached hp (by omega)
  have eq : χ = χ₀ := by
    apply DFunLike.ext
    intro z
    simpa only [𝓮                    ] using (attached z.val).trans (att₀ z.val).symm
  have hn : χ ≠ 1 := fun h => nontriv (eq.symm.trans h)
  have reciprocalBound := BoundedGaps.Maynard.norm_LFunction_one_sub_dirichletCharacterReciprocalPrefix_le
    (by omega : 1<8*p) χ hn Y (by dsimp [Y]; omega)
  rw [norm_sub_rev] at reciprocalBound
  have xx : 0<X := cut.1
  have xy : X<Y := by
    have hc : X+1<p := cut.2.1
    dsimp [Y]
    omega
  exact (smooth_from_prefix χ xx xy (by positivity : 0≤8*(p:ℝ)^(-(1/512:ℝ)))
    (by positivity : 0≤48*(p:ℝ)^(63/128:ℝ)) (χ.LFunction 1)
    (fun m _ => prefixes hp χ attached m) (reciprocalBound.trans tails)).trans window

end OMA.E1140

theorem OMA.solution : OMA.R_Erdos1140_erdos_1140_R2.H2 := by
  exact OMA.E1140.complete_smoothed
