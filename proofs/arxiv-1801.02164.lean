import OMAStatements.S_arxiv_1801_02164
open Complex renaming exp → 𝒩,norm_exp_ofReal_mul_I → 𝓖,conj_ofReal → 𝓘,ofReal_re → 𝓹,reCLM_apply → 𝔑,ofReal_one → 𝔛,ofReal_neg → 𝔜,real_smul → 𝔟,ofReal_im → 𝔡,norm_real → 𝔢,mul_im → 𝔫,reCLM → 𝔯,I_re → 𝔴,I_im → 𝔵,re → 𝕜,ofReal_zero → 𝕝,ofReal_natCast → 𝕟,ofReal_add → 𝕠,ofRealCLM → 𝕡,norm_I → 𝕢,intCast_im → 𝕣,im → 𝕤,exp_zero → 𝕥,exp_neg → 𝕦,exp_int_mul_two_pi_mul_I → 𝕧,exp_eq_one_iff → 𝕨,exp_conj → 𝕩,exp_add → 𝕪,conj_mul' → 𝕫,conj_I → 𝕬
open ENNReal renaming ofReal → 𝒜,ofReal_mul → 𝓃,ofReal_natCast → 𝓅,ofReal_sum_of_nonneg → 𝓆,continuous_ofReal → 𝓣,ofReal_le_ofReal → 𝓦,tsum_le_tsum → 𝓯,tsum_add → 𝓽,summable → 𝓾,ofReal_tsum_of_nonneg → 𝓿,ofReal_ne_zero_iff → 𝔂,tsum_mul_left → 𝔊,toReal_one → 𝔘,ofReal_pow → 𝔙,ofReal_add → 𝔚,tsum_sigma → 𝕐,tsum_prod → 𝕒,tsum_mul_right → 𝕓,tsum_le_of_sum_range_le → 𝕔,toReal_natCast → 𝕕,one_lt_top → 𝕖,ofReal_prod_of_nonneg → 𝕗,ofReal_one → 𝕘,ofReal_lt_top → 𝕙,ofReal_le_ofReal_iff → 𝕚,natCast_lt_top → 𝕛
open Filter renaming atTop → 𝓺,Tendsto → 𝔄,eventually_atTop → 𝖊
open Filter.Eventually renaming of_forall → 𝒞
open Finset renaming sum_congr → 𝒢,mem_filter → 𝒥,mem_univ → 𝒦,univ → 𝒪,sum_add_distrib → 𝒯,Ico → 𝒲,mem_product → 𝒳,mem_image → 𝒵,sum_sub_distrib → 𝒶,card_image_of_injOn → 𝒷,sum_le_sum → 𝒹,sum_insert → 𝓉,sum_const → 𝓌,card_fin → 𝓑,prod_const → 𝓓,prod_congr → 𝓔,prod_eq_zero → 𝓙,range → 𝓚,Icc → 𝓛,sum_mul → 𝓜,mul_sum → 𝓠,card_univ → 𝓫,prod_ne_zero_iff → 𝓬,card_pos → 𝓭,sum_eq_single → 𝓲,disjoint_left → 𝓳,prod_nonneg → 𝓷,mem_biUnion → 𝓸,sum_comm → 𝔁,mem_Ico → 𝔃,mem_insert_of_mem → 𝔇,prod_mul_distrib → 𝔈,mem_insert_self → 𝔉,sum_const_zero → 𝔎,prod_le_prod' → 𝔐,sum_coe_sort → 𝔓,induction_on → 𝔔,card_product → 𝔖,card_biUnion → 𝔗,card_bij → 𝔪,mem_coe → 𝔭,mem_Icc → 𝔮,sum_singleton → 𝕭,sum_range_succ → 𝕮,sum_product' → 𝕯,sum_product → 𝕰,sum_nonneg → 𝕱,sum_mul_sum → 𝕲,sum_lt_sum_of_nonempty → 𝕳,sum_image → 𝕴,sum_eq_zero_iff_of_nonneg → 𝕵,sum_eq_zero → 𝕶,sum_div → 𝕷,sum_bij → 𝕸,sum_biUnion → 𝕹,sum_attach → 𝕺,sum_apply → 𝕻,single_le_sum → 𝕼,prod_pow → 𝕽,prod_le_one' → 𝕾,prod_le_one → 𝕿,mul_prod_erase → 𝖀,mem_singleton → 𝖁,mem_erase → 𝖂,measurableSet_biUnion → 𝖃,lt_inf'_iff → 𝖄,inf'_le → 𝖅,exists_subset_card_eq → 𝖆,eq_singleton_iff_unique_mem → 𝖇,card_le_card → 𝖈,card_erase_of_mem → 𝖉
open Fintype renaming card → 𝒴,card_coe → 𝒽,card_pi → 𝒿,bijective_iff_injective_and_card → 𝓇,card_prod → 𝓒,card_fin → 𝓧,prod_sum → 𝓼,sum_prod_type' → 𝕃,piFinset → 𝕄,mem_piFinset → 𝕆,linearIndependent_iff → 𝕊,card_piFinset → 𝕌,card_of_bijective → 𝕍,card_le_of_injective → 𝕎,card_congr → 𝕏
open Function renaming mem_support → 𝓀,Bijective → 𝓂,onFun → 𝓊,Injective → 𝓐
open Int renaming add_mul_emod_self_left → 𝒱,emod_eq_of_lt → 𝒻,lt_floor_add_one → 𝓍,floor_le → 𝓢,modEq_iff_dvd → 𝓪,abs_lt_one_iff → 𝓻,mul_le_mul_of_nonneg_left → 𝔅,ModEq → 𝔏,card_Ico → 𝔒,fract → 𝔱,cast_natCast → 𝔳,cast_zero → 𝔹
open MeasureTheory.L2 renaming inner_def → 𝒸
open Nat renaming cast_ne_zero → 𝒰,cast_pos → 𝓁,cast_nonneg → 𝓈,mod_eq_of_lt → 𝓎,mul_pos → 𝔣,sub_add_cancel → 𝔦,pos_of_ne_zero → 𝔧,cast_injective → 𝔨,add_sub_cancel → 𝔩,succ_pos → 𝔾
open Real renaming norm_of_nonneg → 𝓏,volume_Ico → 𝓮,volume_pi_Ico → 𝔥,sq_sqrt → 𝔸,sqrt_pos → 𝖍,sqrt → 𝖎,pi_pos → 𝖏,pi_nonneg → 𝖐,pi_gt_three → 𝖑,norm_eq_abs → 𝖒,dist_eq → 𝖓
open Set renaming mem_Ico → 𝓨,mem_inter_iff → 𝓩,mem_biUnion → 𝓰,univ → 𝓴,mem_iUnion → 𝓶,disjoint_left → 𝔀,indicator → 𝔍,inter_eq_left → 𝔬,InjOn → 𝔰,mem_univ_pi → 𝔷
open Set.Finite renaming mem_toFinset → 𝓥
open ZMod renaming intCast_eq_intCast_iff_dvd_sub → 𝒾,intCast_eq_intCast_iff → 𝓋,val_natCast → 𝓗,natCast_zmod_val → 𝓱,card → 𝓵,val_lt → 𝔞,val_injective → 𝔤,val → 𝔶,natCast_eq_natCast_iff → 𝖋,intCast_zmod_eq_zero_iff_dvd → 𝖌


/-!
# Counterexample to the product conjecture for spectral sets

Following G. Somlai, we construct measurable unions of unit cubes `A, B ⊂ ℝ^6` of positive
finite Lebesgue measure such that `A × B` is spectral while `A` is not spectral.
-/

namespace OMA.S_arxiv_1801_02164.Disproof

open MeasureTheory

/-! ## Section 1: Basic exponential and cube-integral helpers -/

/-- Normalized complex exponential `exp(2π i t)`. -/
noncomputable def cexp (t : ℝ) : ℂ :=
  𝒩           (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma cexp_zero : cexp 0 = 1 := by
  simp [cexp]

lemma cexp_add (s t : ℝ) : cexp (s + t) = cexp s * cexp t := by
  simp only [cexp, mul_add, 𝕠                 , add_mul, 𝕪              ]

lemma cexp_neg (t : ℝ) : cexp (-t) = (cexp t)⁻¹ := by
  simp only [cexp, mul_neg, 𝔜                 , neg_mul, 𝕦              ]

lemma cexp_sub (s t : ℝ) : cexp (s - t) = cexp s * cexp (-t) := by
  rw [sub_eq_add_neg, cexp_add]

lemma conj_cexp (t : ℝ) : starRingEnd ℂ (cexp t) = cexp (-t) := by
  simp only [cexp]
  rw [← 𝕩               ]
  congr 1
  simp only [map_mul, 𝕬             , 𝓘                  ]
  push_cast
  ring

lemma norm_cexp (t : ℝ) : ‖cexp t‖ = 1 := by
  simpa [cexp] using 𝓖                             (2 * Real.pi * t)

lemma cexp_int (n : ℤ) : cexp (n : ℝ) = 1 := by
  simp only [cexp]
  rw [show (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      (n : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
  exact 𝕧                                n

lemma cexp_nat (n : ℕ) : cexp (n : ℝ) = 1 := by
  simpa using cexp_int (n : ℤ)

lemma cexp_add_int (t : ℝ) (n : ℤ) : cexp (t + n) = cexp t := by
  rw [cexp_add, cexp_int, mul_one]

lemma cexp_nat_mul (k : ℕ) (t : ℝ) : cexp ((k : ℝ) * t) = (cexp t) ^ k := by
  induction k with
  | zero => simp [cexp_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, cexp_add, ih, pow_succ]

lemma cexp_eq_one_iff {t : ℝ} : cexp t = 1 ↔ ∃ n : ℤ, t = n := by
  constructor
  · intro h
    simp only [cexp] at h
    rw [𝕨                     ] at h
    rcases h with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hre := congrArg (fun z : ℂ => z.im) hn
    simp only [𝔫             , 𝓹                , 𝔡                , 𝔴           , 𝔵           ,
      mul_one, mul_zero, add_zero, zero_mul, 𝕣                 ] at hre
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have hre' : 2 * Real.pi * t = 2 * Real.pi * (n : ℝ) := by
      have : (n : ℂ) * (2 * ↑Real.pi * Complex.I) = ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this] at hn
      have h1 := congrArg 𝕤          hn
      simp only [𝔫             , 𝓹                , 𝔡                , 𝔴           , 𝔵           ,
        mul_one, mul_zero, add_zero] at h1
      exact h1
    exact mul_left_cancel₀ hpi hre'
  · rintro ⟨n, rfl⟩
    exact cexp_int n

lemma continuous_cexp : Continuous cexp := by
  unfold cexp
  fun_prop

lemma finite_geom_sum {N : ℕ} (hN : 0 < N) (a : ℤ) :
    ∑ k : Fin N, cexp ((a : ℝ) * (k : ℝ) / (N : ℝ)) =
      if (N : ℤ) ∣ a then (N : ℂ) else 0 := by
  have hsum : ∑ k : Fin N, cexp ((a : ℝ) * (k : ℝ) / (N : ℝ)) =
      ∑ k ∈ 𝓚            N, (cexp ((a : ℝ) / (N : ℝ))) ^ k := by
    have h1 : (∑ k : Fin N, cexp ((a : ℝ) * ((k : ℕ) : ℝ) / (N : ℝ))) =
        ∑ k ∈ 𝓚            N, cexp ((a : ℝ) * ((k : ℕ) : ℝ) / (N : ℝ)) :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ => cexp ((a : ℝ) * (k : ℝ) / (N : ℝ))) _
    rw [h1]
    refine 𝒢                rfl fun k _ => ?_
    rw [← cexp_nat_mul]
    congr 1
    ring
  rw [hsum]
  by_cases hdiv : (N : ℤ) ∣ a
  · rw [if_pos hdiv]
    rcases hdiv with ⟨q, hq⟩
    have h1 : cexp ((a : ℝ) / (N : ℝ)) = 1 := by
      have hN0 : (N : ℝ) ≠ 0 := 𝒰.mpr                hN.ne'
      have hqR : (a : ℝ) / (N : ℝ) = (q : ℝ) := by
        have hq' : (a : ℝ) = (N : ℝ) * (q : ℝ) := by exact_mod_cast hq
        rw [hq', mul_div_cancel_left₀ _ hN0]
      rw [hqR, cexp_int]
    simp [h1]
  · rw [if_neg hdiv]
    have hne : cexp ((a : ℝ) / (N : ℝ)) ≠ 1 := by
      intro h1
      rw [cexp_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      apply hdiv
      refine ⟨q, ?_⟩
      have hN0 : (N : ℝ) ≠ 0 := 𝒰.mpr                hN.ne'
      have hq' : (a : ℝ) = (N : ℝ) * (q : ℝ) := by
        rw [← hq]
        field_simp [hN0]
      exact_mod_cast hq'
    rw [geom_sum_eq hne]
    have hpow : (cexp ((a : ℝ) / (N : ℝ))) ^ N = 1 := by
      rw [← cexp_nat_mul]
      have hN0 : (N : ℝ) ≠ 0 := 𝒰.mpr                hN.ne'
      rw [show (N : ℝ) * ((a : ℝ) / (N : ℝ)) = (a : ℝ) by field_simp [hN0]]
      exact cexp_int a
    simp [hpow]

/-! ### Unit cubes and integer cube unions -/

/-- The half-open unit cube `[0, 1)^d` in `Fin d → ℝ`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  𝓴.pi        (fun _ => Set.Ico (0 : ℝ) 1)

/-- The shifted unit cube `a + [0, 1)^d` for `a : Fin d → ℤ`. -/
def intCube {d : ℕ} (a : Fin d → ℤ) : Set (Fin d → ℝ) :=
  𝓴.pi        (fun j => Set.Ico (a j : ℝ) ((a j : ℝ) + 1))

/-- Finite union of integer unit cubes `X + [0, 1)^d`. -/
def cubeUnion {d : ℕ} (X : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  ⋃ a ∈ X, intCube a

lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

lemma measurableSet_intCube {d : ℕ} (a : Fin d → ℤ) : MeasurableSet (intCube a) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

lemma measurableSet_cubeUnion {d : ℕ} (X : Finset (Fin d → ℤ)) : MeasurableSet (cubeUnion X) :=
  𝖃                            X (fun a _ => measurableSet_intCube a)

lemma mem_intCube_iff {d : ℕ} {a : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ intCube a ↔ ∀ j, (a j : ℝ) ≤ x j ∧ x j < (a j : ℝ) + 1 := by
  simp [intCube]

lemma intCube_zero (d : ℕ) : intCube (0 : Fin d → ℤ) = unitCube d := by
  ext x
  simp [intCube, unitCube]

lemma disjoint_intCube {d : ℕ} {a b : Fin d → ℤ} (hab : a ≠ b) :
    Disjoint (intCube a) (intCube b) := by
  rw [𝔀                ]
  intro x hxa hxb
  apply hab
  ext j
  have ha := (mem_intCube_iff.mp hxa) j
  have hb := (mem_intCube_iff.mp hxb) j
  have h1 : a j < b j + 1 := by
    exact_mod_cast (ha.1.trans_lt hb.2)
  have h2 : b j < a j + 1 := by
    exact_mod_cast (hb.1.trans_lt ha.2)
  omega

lemma volume_intCube {d : ℕ} (a : Fin d → ℤ) : volume (intCube a) = 1 := by
  simp [intCube, 𝔥                 ]

lemma volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  rw [← intCube_zero]
  exact volume_intCube 0

lemma volume_cubeUnion {d : ℕ} (X : Finset (Fin d → ℤ)) :
    volume (cubeUnion X) = (X.card : ENNReal) := by
  unfold cubeUnion
  rw [measure_biUnion_finset]
  · simp [volume_intCube]
  · intro a _ b _ hab
    exact disjoint_intCube hab
  · intro a _
    exact measurableSet_intCube a

lemma volume_cubeUnion_pos {d : ℕ} {X : Finset (Fin d → ℤ)} (hX : X.Nonempty) :
    0 < volume (cubeUnion X) := by
  rw [volume_cubeUnion]
  exact 𝓁.mpr            hX.card_pos

lemma volume_cubeUnion_lt_top {d : ℕ} (X : Finset (Fin d → ℤ)) :
    volume (cubeUnion X) < ⊤ := by
  rw [volume_cubeUnion]
  exact 𝕛                      X.card

lemma intCube_eq_image_add {d : ℕ} (a : Fin d → ℤ) :
    intCube a = (fun u j => (a j : ℝ) + u j) '' unitCube d := by
  ext x
  constructor
  · intro hx
    refine ⟨fun j => x j - (a j : ℝ), ?_, ?_⟩
    · simp only [unitCube, 𝔷              , 𝓨          ]
      intro j
      have hj := (mem_intCube_iff.mp hx) j
      exact ⟨sub_nonneg.mpr hj.1, sub_lt_iff_lt_add'.mpr (by linarith [hj.2])⟩
    · ext j; ring
  · rintro ⟨u, hu, rfl⟩
    rw [mem_intCube_iff]
    intro j
    simp only [unitCube, 𝔷              , 𝓨          ] at hu
    have hj := hu j
    exact ⟨le_add_of_nonneg_right hj.1, by linarith [hj.2]⟩

lemma setIntegral_intCube {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Fin d → ℤ) (f : (Fin d → ℝ) → E) :
    ∫ x in intCube a, f x = ∫ u in unitCube d, f (fun j => (a j : ℝ) + u j) := by
  have hmp : MeasurePreserving (fun u : Fin d → ℝ => (fun j => (a j : ℝ) + u j)) volume volume :=
    measurePreserving_add_left volume (fun j => (a j : ℝ))
  have himg : (fun u : Fin d → ℝ => (fun j => (a j : ℝ) + u j)) '' unitCube d = intCube a :=
    (intCube_eq_image_add a).symm
  rw [← himg]
  exact hmp.setIntegral_image_emb (measurableEmbedding_addLeft _) f (unitCube d)

lemma setIntegral_cubeUnion {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Finset (Fin d → ℤ)) (f : (Fin d → ℝ) → E)
    (hf : ∀ a ∈ X, IntegrableOn f (intCube a) volume) :
    ∫ x in cubeUnion X, f x =
      ∑ a ∈ X, ∫ u in unitCube d, f (fun j => (a j : ℝ) + u j) := by
  unfold cubeUnion
  rw [integral_biUnion_finset X (fun a _ => measurableSet_intCube a)
    (fun a _ b _ hab => disjoint_intCube hab) hf]
  refine 𝒢                rfl fun a _ => setIntegral_intCube a f

/-! ### 1D sinc integral and multi-D cube factorization -/

/-- The 1D Fourier transform of `[0, 1)`: `∫ u in [0, 1), exp(2π i t u)`. -/
noncomputable def I1 (t : ℝ) : ℂ :=
  ∫ u in Set.Ico (0 : ℝ) 1, cexp (t * u)

lemma I1_zero : I1 0 = 1 := by
  simp [I1, cexp_zero]

lemma I1_eq_div {t : ℝ} (ht : t ≠ 0) :
    I1 t = (cexp t - 1) / (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  unfold I1
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let c : ℂ := ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    simp [c, ht, Real.pi_ne_zero]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => 𝒩           (c * (u : ℂ)) / c) (cexp (t * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := 𝕡.hasDerivAt                
    have h2 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c u := by
      simpa using h1.const_mul c
    have h3 : HasDerivAt (fun u : ℝ => 𝒩           (c * (u : ℂ))) (𝒩           (c * (u : ℂ)) * c) u :=
      h2.cexp
    have h4 : HasDerivAt (fun u : ℝ => 𝒩           (c * (u : ℂ)) / c)
        ((𝒩           (c * (u : ℂ)) * c) / c) u := h3.div_const c
    rw [mul_div_cancel_right₀ _ hc] at h4
    convert h4 using 2
    simp only [cexp, c]
    push_cast
    ring
  have hint : IntervalIntegrable (fun u : ℝ => cexp (t * u)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_cexp.comp (continuous_const.mul continuous_id')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [𝔛                 , mul_one, 𝕝                  , mul_zero, 𝕥               ]
  rw [sub_div]
  rfl

lemma I1_ne_zero_of_abs_lt_one {t : ℝ} (ht : |t| < 1) : I1 t ≠ 0 := by
  by_cases ht0 : t = 0
  · subst ht0; rw [I1_zero]; exact one_ne_zero
  · rw [I1_eq_div ht0]
    have hc : (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      simp [ht0, Real.pi_ne_zero]
    refine div_ne_zero ?_ hc
    intro hsub
    have h1 : cexp t = 1 := sub_eq_zero.mp hsub
    rw [cexp_eq_one_iff] at h1
    rcases h1 with ⟨n, rfl⟩
    have hn : |n| < 1 := by exact_mod_cast ht
    have : n = 0 := 𝓻.mp                  hn
    exact ht0 (by exact_mod_cast this)

lemma I1_int_ne_zero {n : ℤ} (hn : n ≠ 0) : I1 (n : ℝ) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  rw [I1_eq_div hnR, cexp_int, sub_self, zero_div]

lemma norm_I1_le_one (t : ℝ) : ‖I1 t‖ ≤ 1 := by
  unfold I1
  have h1 : ‖∫ u in Set.Ico (0 : ℝ) 1, cexp (t * u)‖ ≤
      ∫ u in Set.Ico (0 : ℝ) 1, ‖cexp (t * u)‖ := norm_integral_le_integral_norm _
  have h2 : ∫ u in Set.Ico (0 : ℝ) 1, ‖cexp (t * u)‖ = 1 := by
    simp [norm_cexp]
  linarith

lemma norm_I1_le_div {t : ℝ} (ht : t ≠ 0) : ‖I1 t‖ ≤ 1 / (Real.pi * |t|) := by
  rw [I1_eq_div ht, norm_div]
  have hnum : ‖cexp t - 1‖ ≤ 2 := by
    calc ‖cexp t - 1‖ ≤ ‖cexp t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_cexp]
  have hden : ‖(((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)‖ = 2 * Real.pi * |t| := by
    rw [norm_mul, 𝔢                , 𝕢             , mul_one, 𝖒               , abs_mul, abs_mul]
    simp [𝖐             ]
  rw [hden]
  have hpos : 0 < 2 * Real.pi * |t| := by positivity [abs_pos.mpr ht, 𝖏          ]
  calc ‖cexp t - 1‖ / (2 * Real.pi * |t|) ≤ 2 / (2 * Real.pi * |t|) := by gcongr
    _ = 1 / (Real.pi * |t|) := by ring

lemma norm_I1_le_inv {t : ℝ} (ht : t ≠ 0) : ‖I1 t‖ ≤ 1 / |t| := by
  calc ‖I1 t‖ ≤ 1 / (Real.pi * |t|) := norm_I1_le_div ht
    _ ≤ 1 / |t| := by
      have h1 : (1 : ℝ) ≤ Real.pi := by linarith [𝖑               ]
      have htpos : 0 < |t| := abs_pos.mpr ht
      gcongr
      simpa using mul_le_mul_of_nonneg_right h1 htpos.le

lemma continuous_I1 : Continuous I1 := by
  have h_eq : I1 = fun t => ∫ u in (0 : ℝ)..1, cexp (t * u) := by
    ext t
    unfold I1
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, intervalIntegral.integral_of_le (by norm_num)]
  rw [h_eq]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact continuous_cexp.comp (continuous_fst.mul continuous_snd)

lemma cexp_dot_eq_prod (d : ℕ) (ξ u : Fin d → ℝ) :
    cexp (dot ξ u) = ∏ j : Fin d, cexp (ξ j * u j) := by
  unfold dot
  induction d with
  | zero => simp [cexp_zero]
  | succ d ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, cexp_add, ih]

lemma setIntegral_unitCube_cexp (d : ℕ) (ξ : Fin d → ℝ) :
    ∫ u in unitCube d, cexp (dot ξ u) = ∏ j : Fin d, I1 (ξ j) := by
  unfold unitCube
  have hmp : (Measure.pi fun _ : Fin d => (volume : Measure ℝ)).restrict
      (𝓴.pi        fun _ => Set.Ico (0 : ℝ) 1) =
      Measure.pi fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) :=
    Measure.restrict_pi_pi _ _
  change ∫ u : Fin d → ℝ, cexp (dot ξ u) ∂((volume : Measure (Fin d → ℝ)).restrict _) = _
  have hvol : (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ : Fin d => volume := rfl
  rw [hvol, hmp]
  simp_rw [cexp_dot_eq_prod]
  exact integral_fintype_prod_eq_prod (fun j x => cexp (ξ j * x))

lemma integrableOn_cexp_cube {d : ℕ} (ξ : Fin d → ℝ) (a : Fin d → ℤ) :
    IntegrableOn (fun x => cexp (dot ξ x)) (intCube a) volume := by
  refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const (by simp [volume_intCube])) ?_ ?_
  · exact (continuous_cexp.comp (continuous_finsetSum 𝒪           fun j _ =>
      continuous_const.mul (continuous_apply j))).aestronglyMeasurable
  · filter_upwards with x
    simp [norm_cexp]

lemma setIntegral_cubeUnion_cexp {d : ℕ} (X : Finset (Fin d → ℤ)) (ξ : Fin d → ℝ) :
    ∫ x in cubeUnion X, cexp (dot ξ x) =
      (∑ a ∈ X, cexp (dot ξ (fun j => (a j : ℝ)))) * ∏ j : Fin d, I1 (ξ j) := by
  rw [setIntegral_cubeUnion X _ (fun a _ => integrableOn_cexp_cube ξ a)]
  have hterm : ∀ a ∈ X,
      ∫ u in unitCube d, cexp (dot ξ (fun j => (a j : ℝ) + u j)) =
        cexp (dot ξ (fun j => (a j : ℝ))) * ∏ j : Fin d, I1 (ξ j) := by
    intro a _
    have hdot : ∀ u : Fin d → ℝ,
        cexp (dot ξ (fun j => (a j : ℝ) + u j)) =
          cexp (dot ξ (fun j => (a j : ℝ))) * cexp (dot ξ u) := by
      intro u
      rw [← cexp_add]
      congr 1
      simp only [dot, mul_add, 𝒯                     ]
    simp_rw [hdot, integral_const_mul, setIntegral_unitCube_cexp]
  rw [𝒢                rfl hterm, ← 𝓜             ]

/-! ## Section 2: Multi-dimensional Fourier completeness on `[0, 1)^d` -/

lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → ℝ} (h1 : Integrable h μ)
    (h2 : Integrable (fun x => h x ^ 2) μ) :
    (∫ x, h x ∂μ) ^ 2 ≤ ∫ x, h x ^ 2 ∂μ := by
  set c : ℝ := ∫ x, h x ∂μ
  have h2c : Integrable (fun x => 2 * c * h x) μ := h1.const_mul (2 * c)
  have hsub : Integrable (fun x => h x ^ 2 - 2 * c * h x) μ := h2.sub h2c
  have hc : Integrable (fun _ : α => c ^ 2) μ := integrable_const _
  have hnonneg : 0 ≤ ∫ x, ((h x ^ 2 - 2 * c * h x) + c ^ 2) ∂μ := by
    refine integral_nonneg fun x => ?_
    have : h x ^ 2 - 2 * c * h x + c ^ 2 = (h x - c) ^ 2 := by ring
    rw [this]
    exact sq_nonneg _
  rw [integral_add hsub hc, integral_sub h2 h2c, integral_const_mul, integral_const] at hnonneg
  simp only [Measure.real_def, measure_univ, 𝔘                 , one_smul] at hnonneg
  change 0 ≤ (∫ x, h x ^ 2 ∂μ) - 2 * c * c + c ^ 2 at hnonneg
  linarith

lemma fourier_complete_1d (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1)))
    (h0 : ∀ n : ℤ, ∫ x in Set.Ico (0 : ℝ) 1, f x * cexp (-(n : ℝ) * x) = 0) :
    f =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have hhaar : (AddCircle.haarAddCircle (T := (1 : ℝ))) = volume := by
    have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
    simpa using h.symm
  have hf_ioc : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))) := by
    simpa [zero_add, Measure.restrict_congr_set Ico_ae_eq_Ioc] using hf
  let emb : MeasurableEmbedding (Subtype.val : ↑(Set.Ioc (0 : ℝ) (0 + 1)) → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioc
  have hmap_sub : Measure.map (Subtype.val : ↑(Set.Ioc (0 : ℝ) (0 + 1)) → ℝ)
      (Measure.comap Subtype.val volume) = volume.restrict (Set.Ioc (0 : ℝ) (0 + 1)) := by
    rw [emb.map_comap, Subtype.range_coe]
  have hmp_sub : MeasurePreserving (Subtype.val : ↑(Set.Ioc (0 : ℝ) (0 + 1)) → ℝ)
      (Measure.comap Subtype.val volume) (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))) :=
    ⟨measurable_subtype_coe, hmap_sub⟩
  let g : AddCircle (1 : ℝ) → ℂ := fun y => f ((AddCircle.equivIoc (1 : ℝ) 0 y).1)
  have hmp_eq := AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := (0 : ℝ))
  have hg_mem : MemLp g 2 AddCircle.haarAddCircle := by
    rw [hhaar]
    exact (hf_ioc.comp_measurePreserving hmp_sub).comp_measurePreserving hmp_eq
  let gLp : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) := hg_mem.toLp g
  have hcoe : (gLp : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle] g := hg_mem.coeFn_toLp
  have hlift : ∀ x ∈ Set.Ioc (0 : ℝ) (0 + 1), g (x : AddCircle (1 : ℝ)) = f x := by
    intro x hx
    simp only [g]
    have hx' : ((AddCircle.equivIoc (1 : ℝ) 0 (x : AddCircle (1 : ℝ))).1) = x :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ioc (a := (0 : ℝ))
        (AddCircle.equivIoc (1 : ℝ) 0 (x : AddCircle (1 : ℝ))).2 hx).mp
        AddCircle.coe_equivIoc
    rw [hx']
  have hrepr : ∀ n : ℤ, (@fourierBasis (1 : ℝ) _).repr gLp n = 0 := by
    intro n
    rw [fourierBasis_repr]
    have hc1 : fourierCoeff (gLp : AddCircle (1 : ℝ) → ℂ) n = fourierCoeff g n :=
      congrFun (fourierCoeff_congr_ae hcoe) n
    rw [hc1, fourierCoeff_eq_intervalIntegral g n 0]
    simp only [one_div, inv_one, one_smul, zero_add]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h_eq : Set.EqOn (fun x : ℝ => (@fourier (1 : ℝ) (-n)) ↑x • g ↑x)
        (fun x : ℝ => f x * cexp (-(n : ℝ) * x)) (Set.Ioc (0 : ℝ) 1) := by
      intro x hx
      dsimp only
      rw [hlift x (by simpa using hx), smul_eq_mul, fourier_coe_apply]
      rw [mul_comm]
      congr 1
      simp only [cexp]
      congr 1
      push_cast
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc h_eq]
    rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact h0 n
  have hgLp0 : gLp = 0 := by
    apply (@fourierBasis (1 : ℝ) _).repr.injective
    ext n
    simpa using hrepr n
  have hg0 : g =ᵐ[volume] 0 := by
    have h1 : (gLp : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle] (0 : AddCircle (1 : ℝ) → ℂ) := by
      rw [hgLp0]
      exact Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle
    have hg0_haar : g =ᵐ[AddCircle.haarAddCircle] 0 := hcoe.symm.trans h1
    rwa [← hhaar]
  have hmk := AddCircle.measurePreserving_mk (1 : ℝ) 0
  have hcomp : (fun x : ℝ => g ↑x) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))] 0 :=
    hmk.quasiMeasurePreserving.ae_eq_comp hg0
  have h_ae_ioc : f =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hcomp] with x hx hgx
    simpa [hlift x hx] using hgx
  simpa [zero_add, Measure.restrict_congr_set Ico_ae_eq_Ioc] using h_ae_ioc

lemma fourier_complete_unitCube : ∀ (k : ℕ) (f : (Fin k → ℝ) → ℂ),
    MemLp f 2 (volume.restrict (unitCube k)) →
    (∀ m : Fin k → ℤ, ∫ u in unitCube k, f u * cexp (-dot (fun j => (m j : ℝ)) u) = 0) →
    f =ᵐ[volume.restrict (unitCube k)] 0 := by
  intro k
  induction k with
  | zero =>
    intro f _ h0
    have h0' := h0 0
    have hcexp : (fun u : Fin 0 → ℝ => f u * cexp (-dot (fun j => ((0 : Fin 0 → ℤ) j : ℝ)) u)) =
        fun u => f u := by
      ext u
      simp [dot, cexp_zero]
    rw [hcexp] at h0'
    have hconst : ∀ u : Fin 0 → ℝ, f u = f 0 := fun u => congrArg f (Subsingleton.elim u 0)
    have hf0 : f 0 = 0 := by
      have hint : ∫ u in unitCube 0, f u = f 0 := by
        simp_rw [hconst]
        rw [integral_const]
        simp [Measure.real_def, volume_unitCube]
      rw [hint] at h0'
      exact h0'
    filter_upwards with u
    rw [hconst u, hf0]
    rfl
  | succ k ih =>
    intro f hf h0
    let μ1 : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
    let μk : Measure (Fin k → ℝ) := volume.restrict (unitCube k)
    have : IsProbabilityMeasure μ1 := ⟨by simp [μ1]⟩
    have : IsProbabilityMeasure μk := ⟨by simp [μk, volume_unitCube]⟩
    let e : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmp_e : MeasurePreserving e (volume.restrict (unitCube (k + 1))) (μ1.prod μk) := by
      have h1 : (volume.restrict (unitCube (k + 1))) =
          Measure.pi (fun _ : Fin (k + 1) => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
        unfold unitCube
        exact Measure.restrict_pi_pi _ _
      have h2 : μk = Measure.pi (fun _ : Fin k => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
        unfold μk unitCube
        exact Measure.restrict_pi_pi _ _
      rw [h1, h2]
      exact measurePreserving_piFinSuccAbove
        (fun _ : Fin (k + 1) => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) 0
    have hmp_symm : MeasurePreserving e.symm (μ1.prod μk) (volume.restrict (unitCube (k + 1))) :=
      hmp_e.symm e
    let F0 : ℝ × (Fin k → ℝ) → ℂ := f ∘ e.symm
    have hF0_mem : MemLp F0 2 (μ1.prod μk) := hf.comp_measurePreserving hmp_symm
    let F : ℝ × (Fin k → ℝ) → ℂ := hF0_mem.aestronglyMeasurable.mk F0
    have hF_sm : StronglyMeasurable F := hF0_mem.aestronglyMeasurable.stronglyMeasurable_mk
    have hF0_ae : F0 =ᵐ[μ1.prod μk] F := hF0_mem.aestronglyMeasurable.ae_eq_mk
    have hF_mem : MemLp F 2 (μ1.prod μk) := hF0_mem.ae_eq hF0_ae
    have hF_int : Integrable F (μ1.prod μk) := hF_mem.integrable (by norm_num)
    have hF_sq : Integrable (fun p => ‖F p‖ ^ 2) (μ1.prod μk) :=
      (memLp_two_iff_integrable_sq_norm hF_sm.aestronglyMeasurable).mp hF_mem
    have h_zero_int : ∀ (n : ℤ) (m' : Fin k → ℤ),
        ∫ p : ℝ × (Fin k → ℝ),
          F p * cexp (-(n : ℝ) * p.1) * cexp (-dot (fun j => (m' j : ℝ)) p.2) ∂(μ1.prod μk) = 0 := by
      intro n m'
      let m : Fin (k + 1) → ℤ := Fin.cons n m'
      have he_eq : ∀ p : ℝ × (Fin k → ℝ),
          cexp (-(n : ℝ) * p.1) * cexp (-dot (fun j => (m' j : ℝ)) p.2) =
            cexp (-dot (fun j => (m j : ℝ)) (e.symm p)) := by
        intro p
        rw [← cexp_add]
        congr 1
        have hcons : e.symm p = Fin.cons p.1 p.2 := by
          ext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
        rw [hcons]
        simp only [dot, m, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        ring
      have h_ae_eq : (fun p => F p * cexp (-(n : ℝ) * p.1) * cexp (-dot (fun j => (m' j : ℝ)) p.2)) =ᵐ[μ1.prod μk]
          (fun p => f (e.symm p) * cexp (-dot (fun j => (m j : ℝ)) (e.symm p))) := by
        filter_upwards [hF0_ae] with p hp
        dsimp only [F0] at hp ⊢
        rw [mul_assoc, he_eq, ← hp]
        rfl
      rw [integral_congr_ae h_ae_eq]
      rw [hmp_symm.integral_comp' (fun u => f u * cexp (-dot (fun j => (m j : ℝ)) u))]
      exact h0 m
    have h_slice_mem : ∀ᵐ x ∂μ1, MemLp (fun y => F (x, y)) 2 μk := by
      filter_upwards [hF_sq.prod_right_ae] with x hx
      refine (memLp_two_iff_integrable_sq_norm ?_).mpr hx
      exact (hF_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    have h_outer_ae : ∀ (m' : Fin k → ℤ),
        (fun x : ℝ => ∫ y : Fin k → ℝ, F (x, y) * cexp (-dot (fun j => (m' j : ℝ)) y) ∂μk) =ᵐ[μ1] 0 := by
      intro m'
      let g : ℝ → ℂ := fun x => ∫ y : Fin k → ℝ, F (x, y) * cexp (-dot (fun j => (m' j : ℝ)) y) ∂μk
      have hg_sm : AEStronglyMeasurable g μ1 := by
        refine AEStronglyMeasurable.integral_prod_right'
          (f := fun p : ℝ × (Fin k → ℝ) => F p * cexp (-dot (fun j => (m' j : ℝ)) p.2)) ?_
        refine hF_sm.aestronglyMeasurable.mul ?_
        exact (continuous_cexp.comp (continuous_neg.comp (continuous_finsetSum 𝒪           fun j _ =>
          continuous_const.mul ((continuous_apply j).comp continuous_snd)))).aestronglyMeasurable
      have hg_mem : MemLp g 2 μ1 := by
        refine (memLp_two_iff_integrable_sq_norm hg_sm).mpr ?_
        have hdom : Integrable (fun x => ∫ y : Fin k → ℝ, ‖F (x, y)‖ ^ 2 ∂μk) μ1 :=
          hF_sq.integral_prod_left
        refine Integrable.mono' hdom (hg_sm.norm.pow 2) ?_
        filter_upwards [h_slice_mem] with x hx
        rw [𝓏                   (sq_nonneg _)]
        have h1 : ‖g x‖ ≤ ∫ y : Fin k → ℝ, ‖F (x, y)‖ ∂μk := by
          calc ‖g x‖ ≤ ∫ y : Fin k → ℝ, ‖F (x, y) * cexp (-dot (fun j => (m' j : ℝ)) y)‖ ∂μk :=
                norm_integral_le_integral_norm _
            _ = ∫ y : Fin k → ℝ, ‖F (x, y)‖ ∂μk := by
                refine integral_congr_ae (𝒞                           fun y => ?_)
                dsimp only
                rw [norm_mul, norm_cexp, mul_one]
        have h2 : (∫ y : Fin k → ℝ, ‖F (x, y)‖ ∂μk) ^ 2 ≤ ∫ y : Fin k → ℝ, ‖F (x, y)‖ ^ 2 ∂μk := by
          refine sq_integral_le_integral_sq ?_ ?_
          · exact (hx.integrable (by norm_num)).norm
          · exact (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx
        calc ‖g x‖ ^ 2 ≤ (∫ y : Fin k → ℝ, ‖F (x, y)‖ ∂μk) ^ 2 := by
              exact pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ ∫ y : Fin k → ℝ, ‖F (x, y)‖ ^ 2 ∂μk := h2
      refine fourier_complete_1d g hg_mem fun n => ?_
      have hint_prod : Integrable (fun p : ℝ × (Fin k → ℝ) =>
          F p * cexp (-dot (fun j => (m' j : ℝ)) p.2) * cexp (-(n : ℝ) * p.1)) (μ1.prod μk) := by
        have hint0 : Integrable (fun p : ℝ × (Fin k → ℝ) =>
            (cexp (-dot (fun j => (m' j : ℝ)) p.2) * cexp (-(n : ℝ) * p.1)) * F p) (μ1.prod μk) := by
          refine hF_int.bdd_mul (c := 1) ?_ (𝒞                           fun p => ?_)
          · exact ((continuous_cexp.comp (continuous_neg.comp (continuous_finsetSum 𝒪           fun j _ =>
              continuous_const.mul ((continuous_apply j).comp continuous_snd)))).mul
              (continuous_cexp.comp (continuous_const.mul continuous_fst))).aestronglyMeasurable
          · rw [norm_mul, norm_cexp, norm_cexp, mul_one]
        exact hint0.congr (𝒞                           fun p => by ring)
      have hfub := integral_prod (fun p : ℝ × (Fin k → ℝ) =>
        F p * cexp (-dot (fun j => (m' j : ℝ)) p.2) * cexp (-(n : ℝ) * p.1)) hint_prod
      have h_eq1 : ∫ x : ℝ, g x * cexp (-(n : ℝ) * x) ∂μ1 =
          ∫ x : ℝ, ∫ y : Fin k → ℝ, F (x, y) * cexp (-dot (fun j => (m' j : ℝ)) y) * cexp (-(n : ℝ) * x) ∂μk ∂μ1 := by
        refine integral_congr_ae (𝒞                           fun x => ?_)
        simp only [g, ← integral_mul_const]
      rw [h_eq1, ← hfub]
      have h_eq2 : ∫ p : ℝ × (Fin k → ℝ),
          F p * cexp (-dot (fun j => (m' j : ℝ)) p.2) * cexp (-(n : ℝ) * p.1) ∂(μ1.prod μk) =
          ∫ p : ℝ × (Fin k → ℝ),
            F p * cexp (-(n : ℝ) * p.1) * cexp (-dot (fun j => (m' j : ℝ)) p.2) ∂(μ1.prod μk) := by
        refine integral_congr_ae (𝒞                           fun p => ?_)
        ring
      rw [h_eq2]
      exact h_zero_int n m'
    have h_all_m' : ∀ᵐ x ∂μ1, ∀ m' : Fin k → ℤ,
        ∫ y : Fin k → ℝ, F (x, y) * cexp (-dot (fun j => (m' j : ℝ)) y) ∂μk = 0 :=
      ae_all_iff.mpr h_outer_ae
    have h_ae_ae : ∀ᵐ x ∂μ1, ∀ᵐ y ∂μk, F (x, y) = 0 := by
      filter_upwards [h_slice_mem, h_all_m'] with x hxm hx0
      exact ih (fun y => F (x, y)) hxm hx0
    have hF_zero : F =ᵐ[μ1.prod μk] 0 := by
      have hm : MeasurableSet {p : ℝ × (Fin k → ℝ) | F p = 0} :=
        measurableSet_eq_fun hF_sm.measurable measurable_const
      exact (Measure.ae_prod_iff_ae_ae hm).mpr h_ae_ae
    have hF0_zero : F0 =ᵐ[μ1.prod μk] 0 := hF0_ae.trans hF_zero
    have hf_zero := hmp_e.quasiMeasurePreserving.ae_eq_comp hF0_zero
    filter_upwards [hf_zero] with u hu
    change f (e.symm (e u)) = 0 at hu
    rw [e.symm_apply_apply] at hu
    exact hu

lemma fourier_complete_prod_unitCube (d : ℕ) (H : (Fin d → ℝ) × (Fin d → ℝ) → ℂ)
    (hH : MemLp H 2 ((volume.restrict (unitCube d)).prod (volume.restrict (unitCube d))))
    (h0 : ∀ m n : Fin d → ℤ,
      ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        H p * cexp (-(dot (fun j => (m j : ℝ)) p.1 + dot (fun j => (n j : ℝ)) p.2))
        ∂((volume.restrict (unitCube d)).prod (volume.restrict (unitCube d))) = 0) :
    H =ᵐ[(volume.restrict (unitCube d)).prod (volume.restrict (unitCube d))] 0 := by
  let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, volume_unitCube]⟩
  let G : (Fin d → ℝ) × (Fin d → ℝ) → ℂ := hH.aestronglyMeasurable.mk H
  have hG_sm : StronglyMeasurable G := hH.aestronglyMeasurable.stronglyMeasurable_mk
  have hHG : H =ᵐ[μ.prod μ] G := hH.aestronglyMeasurable.ae_eq_mk
  have hG_mem : MemLp G 2 (μ.prod μ) := hH.ae_eq hHG
  have hG_int : Integrable G (μ.prod μ) := hG_mem.integrable (by norm_num)
  have hG_sq : Integrable (fun p => ‖G p‖ ^ 2) (μ.prod μ) :=
    (memLp_two_iff_integrable_sq_norm hG_sm.aestronglyMeasurable).mp hG_mem
  have h_slice_mem : ∀ᵐ u ∂μ, MemLp (fun v => G (u, v)) 2 μ := by
    filter_upwards [hG_sq.prod_right_ae] with u hu
    refine (memLp_two_iff_integrable_sq_norm ?_).mpr hu
    exact (hG_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have h_outer_ae : ∀ n : Fin d → ℤ,
      (fun u : Fin d → ℝ => ∫ v : Fin d → ℝ, G (u, v) * cexp (-dot (fun j => (n j : ℝ)) v) ∂μ) =ᵐ[μ] 0 := by
    intro n
    let g : (Fin d → ℝ) → ℂ := fun u => ∫ v : Fin d → ℝ, G (u, v) * cexp (-dot (fun j => (n j : ℝ)) v) ∂μ
    have hg_sm : AEStronglyMeasurable g μ := by
      refine AEStronglyMeasurable.integral_prod_right'
        (f := fun p : (Fin d → ℝ) × (Fin d → ℝ) => G p * cexp (-dot (fun j => (n j : ℝ)) p.2)) ?_
      refine hG_sm.aestronglyMeasurable.mul ?_
      exact (continuous_cexp.comp (continuous_neg.comp (continuous_finsetSum 𝒪           fun j _ =>
        continuous_const.mul ((continuous_apply j).comp continuous_snd)))).aestronglyMeasurable
    have hg_mem : MemLp g 2 μ := by
      refine (memLp_two_iff_integrable_sq_norm hg_sm).mpr ?_
      have hdom : Integrable (fun u => ∫ v : Fin d → ℝ, ‖G (u, v)‖ ^ 2 ∂μ) μ :=
        hG_sq.integral_prod_left
      refine Integrable.mono' hdom (hg_sm.norm.pow 2) ?_
      filter_upwards [h_slice_mem] with u hu
      rw [𝓏                   (sq_nonneg _)]
      have h1 : ‖g u‖ ≤ ∫ v : Fin d → ℝ, ‖G (u, v)‖ ∂μ := by
        calc ‖g u‖ ≤ ∫ v : Fin d → ℝ, ‖G (u, v) * cexp (-dot (fun j => (n j : ℝ)) v)‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ = ∫ v : Fin d → ℝ, ‖G (u, v)‖ ∂μ := by
              refine integral_congr_ae (𝒞                           fun v => ?_)
              dsimp only
              rw [norm_mul, norm_cexp, mul_one]
      have h2 : (∫ v : Fin d → ℝ, ‖G (u, v)‖ ∂μ) ^ 2 ≤ ∫ v : Fin d → ℝ, ‖G (u, v)‖ ^ 2 ∂μ := by
        refine sq_integral_le_integral_sq ?_ ?_
        · exact (hu.integrable (by norm_num)).norm
        · exact (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
      calc ‖g u‖ ^ 2 ≤ (∫ v : Fin d → ℝ, ‖G (u, v)‖ ∂μ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ ∫ v : Fin d → ℝ, ‖G (u, v)‖ ^ 2 ∂μ := h2
    refine fourier_complete_unitCube d g hg_mem fun m => ?_
    have hint_prod : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        G p * cexp (-dot (fun j => (n j : ℝ)) p.2) * cexp (-dot (fun j => (m j : ℝ)) p.1)) (μ.prod μ) := by
      have hint0 : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
          (cexp (-dot (fun j => (n j : ℝ)) p.2) * cexp (-dot (fun j => (m j : ℝ)) p.1)) * G p) (μ.prod μ) := by
        refine hG_int.bdd_mul (c := 1) ?_ (𝒞                           fun p => ?_)
        · exact ((continuous_cexp.comp (continuous_neg.comp (continuous_finsetSum 𝒪           fun j _ =>
            continuous_const.mul ((continuous_apply j).comp continuous_snd)))).mul
            (continuous_cexp.comp (continuous_neg.comp (continuous_finsetSum 𝒪           fun j _ =>
            continuous_const.mul ((continuous_apply j).comp continuous_fst))))).aestronglyMeasurable
        · rw [norm_mul, norm_cexp, norm_cexp, mul_one]
      exact hint0.congr (𝒞                           fun p => by ring)
    have hfub := integral_prod (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      G p * cexp (-dot (fun j => (n j : ℝ)) p.2) * cexp (-dot (fun j => (m j : ℝ)) p.1)) hint_prod
    have h_eq1 : ∫ u : Fin d → ℝ, g u * cexp (-dot (fun j => (m j : ℝ)) u) ∂μ =
        ∫ u : Fin d → ℝ, ∫ v : Fin d → ℝ,
          G (u, v) * cexp (-dot (fun j => (n j : ℝ)) v) * cexp (-dot (fun j => (m j : ℝ)) u) ∂μ ∂μ := by
      refine integral_congr_ae (𝒞                           fun u => ?_)
      simp only [g, ← integral_mul_const]
    rw [h_eq1, ← hfub]
    have h_ae : (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        G p * cexp (-dot (fun j => (n j : ℝ)) p.2) * cexp (-dot (fun j => (m j : ℝ)) p.1)) =ᵐ[μ.prod μ]
        (fun p => H p * cexp (-(dot (fun j => (m j : ℝ)) p.1 + dot (fun j => (n j : ℝ)) p.2))) := by
      filter_upwards [hHG] with p hp
      rw [← hp, mul_assoc, ← cexp_add]
      congr 2
      ring
    rw [integral_congr_ae h_ae]
    exact h0 m n
  have h_all_n : ∀ᵐ u ∂μ, ∀ n : Fin d → ℤ,
      ∫ v : Fin d → ℝ, G (u, v) * cexp (-dot (fun j => (n j : ℝ)) v) ∂μ = 0 :=
    ae_all_iff.mpr h_outer_ae
  have h_ae_ae : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, G (u, v) = 0 := by
    filter_upwards [h_slice_mem, h_all_n] with u hum hu0
    exact fourier_complete_unitCube d (fun v => G (u, v)) hum hu0
  have hG_zero : G =ᵐ[μ.prod μ] 0 := by
    have hm : MeasurableSet {p : (Fin d → ℝ) × (Fin d → ℝ) | G p = 0} :=
      measurableSet_eq_fun hG_sm.measurable measurable_const
    exact (Measure.ae_prod_iff_ae_ae hm).mpr h_ae_ae
  exact hHG.trans hG_zero

/-! ## Section 3: Somlai product spectrality theorem -/

lemma cexp_sum_eq_prod {d : ℕ} (f : Fin d → ℝ) :
    cexp (∑ j : Fin d, f j) = ∏ j : Fin d, cexp (f j) := by
  induction d with
  | zero => simp [cexp_zero]
  | succ d ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, cexp_add, ih]

lemma memLp_finsetSum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {s : Finset ι} {f : ι → α → E} {p : ENNReal}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using 𝔔                   with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [𝓉                 ha]
    rw [h1]
    exact (hf a (𝔉                      a s)).add
      (ih fun i hi => hf i (𝔇                        hi))

lemma integrable_finsetSum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using 𝔔                   with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [𝓉                 ha]
    rw [h1]
    exact (hf a (𝔉                      a s)).add
      (ih fun i hi => hf i (𝔇                        hi))

lemma cexp_dot_int_eq_mod {d : ℕ} (L : Fin d → ℕ) (hL : ∀ j, 0 < L j)
    (r₁ r₂ : ∀ j, Fin (L j)) (m₁ m₂ a : Fin d → ℤ) :
    cexp (dot (fun j => ((r₁ j : ℝ) / (L j : ℝ) + (m₁ j : ℝ)) -
      ((r₂ j : ℝ) / (L j : ℝ) + (m₂ j : ℝ))) (fun j => (a j : ℝ))) =
      ∏ j : Fin d, cexp ((((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * (((a j : ZMod (L j)).val : ℤ) : ℝ) / (L j : ℝ)) := by
  have h1 : dot (fun j => ((r₁ j : ℝ) / (L j : ℝ) + (m₁ j : ℝ)) -
      ((r₂ j : ℝ) / (L j : ℝ) + (m₂ j : ℝ))) (fun j => (a j : ℝ)) =
      ∑ j : Fin d, (((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * (a j : ℝ) / (L j : ℝ) +
        ((∑ j : Fin d, (m₁ j - m₂ j) * a j : ℤ) : ℝ) := by
    simp only [dot]
    push_cast
    rw [← 𝒯                     ]
    refine 𝒢                rfl fun j _ => ?_
    ring
  rw [h1, cexp_add_int, cexp_sum_eq_prod]
  refine 𝓔                 rfl fun j _ => ?_
  have : NeZero (L j) := ⟨(hL j).ne'⟩
  have hmod : ((a j : ZMod (L j)).val : ℤ) ≡ a j [ZMOD (L j : ℤ)] := by
    rw [𝔏        ]
    have hzv := 𝓱                     (a j : ZMod (L j))
    exact (𝓋                           _ _ _).mp (by simp)
  rcases 𝓪.mp                 hmod.symm with ⟨q, hq⟩
  have hq' : a j = ((a j : ZMod (L j)).val : ℤ) + (L j : ℤ) * (-q) := by linarith
  have hL0 : (L j : ℝ) ≠ 0 := 𝒰.mpr                (hL j).ne'
  have hstep : (((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * (a j : ℝ) / (L j : ℝ) =
      (((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * (((a j : ZMod (L j)).val : ℤ) : ℝ) / (L j : ℝ) +
        ((((r₁ j : ℤ) - (r₂ j : ℤ)) * (-q) : ℤ) : ℝ) := by
    have haR : (a j : ℝ) = (((a j : ZMod (L j)).val : ℤ) : ℝ) + (L j : ℝ) * ((-q : ℤ) : ℝ) := by
      exact_mod_cast hq'
    rw [haR]
    push_cast
    field_simp [hL0]
  rw [hstep, cexp_add_int]

lemma int_eq_zero_of_dvd_of_abs_lt {d a : ℤ} (hd : d ∣ a) (ha : |a| < d) : a = 0 := by
  rcases hd with ⟨q, rfl⟩
  have h1 : -d < d * q ∧ d * q < d := abs_lt.mp ha
  have hq : q = 0 := by
    by_contra hq0
    rcases Int.lt_or_lt_of_ne hq0 with hneg | hpos
    · have : d * q ≤ d * (-1) := 𝔅                             (by omega) (by linarith)
      linarith
    · have : d * 1 ≤ d * q := 𝔅                             (by omega) (by linarith)
      linarith
  simp [hq]

lemma sum_zmod_cexp {N : ℕ} [NeZero N] (a : ℤ) :
    ∑ z : ZMod N, cexp ((a : ℝ) * ((z.val : ℤ) : ℝ) / (N : ℝ)) =
      if (N : ℤ) ∣ a then (N : ℂ) else 0 := by
  have hN : 0 < N := 𝔧                  (NeZero.ne N)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  subst hm
  have h1 : (∑ z : ZMod (m + 1), cexp ((a : ℝ) * ((z.val : ℤ) : ℝ) / ((m + 1 : ℕ) : ℝ))) =
      ∑ k : Fin (m + 1), cexp ((a : ℝ) * (k : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    refine 𝒢                rfl fun k _ => ?_
    congr 2
  rw [h1]
  exact finite_geom_sum (𝔾            m) a

theorem isSpectral_prod_of_tiling {d : ℕ} (L : Fin d → ℕ) (hL : ∀ j, 0 < L j)
    (A1 B1 : Finset (Fin d → ℤ))
    (htile : 𝓂                  (fun p : A1 × B1 => fun j : Fin d => ((p.1.1 j + p.2.1 j : ℤ) : ZMod (L j)))) :
    IsSpectral (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
      (fun l x => dot l.1 x.1 + dot l.2 x.2) (cubeUnion A1 ×ˢ cubeUnion B1) := by
  have : ∀ j, NeZero (L j) := fun j => ⟨(hL j).ne'⟩
  let freq (r : ∀ j, Fin (L j)) (m : Fin d → ℤ) : Fin d → ℝ :=
    fun j => (r j : ℝ) / (L j : ℝ) + (m j : ℝ)
  let Λ : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
    { l | ∃ (r : ∀ j, Fin (L j)) (m n : Fin d → ℤ), l = (freq r m, freq r n) }
  refine ⟨Λ, ?_, ?_⟩
  · -- Pairwise orthogonality
    rintro l₁ ⟨r₁, m₁, n₁, rfl⟩ l₂ ⟨r₂, m₂, n₂, rfl⟩ hne
    have hint_eq : (fun x : (Fin d → ℝ) × (Fin d → ℝ) =>
        𝒩           (((2 * Real.pi * ((dot (freq r₁ m₁) x.1 + dot (freq r₁ n₁) x.2) -
          (dot (freq r₂ m₂) x.1 + dot (freq r₂ n₂) x.2)) : ℝ) : ℂ) * Complex.I)) =
        fun x => cexp (dot (freq r₁ m₁ - freq r₂ m₂) x.1) *
          cexp (dot (freq r₁ n₁ - freq r₂ n₂) x.2) := by
      ext x
      change cexp _ = _
      rw [← cexp_add]
      congr 1
      simp only [dot, Pi.sub_apply]
      simp_rw [sub_mul, 𝒶                     ]
      ring
    rw [hint_eq, Measure.volume_eq_prod (Fin d → ℝ) (Fin d → ℝ),
      setIntegral_prod_mul (fun x : Fin d → ℝ => cexp (dot (freq r₁ m₁ - freq r₂ m₂) x))
        (fun y : Fin d → ℝ => cexp (dot (freq r₁ n₁ - freq r₂ n₂) y)) (cubeUnion A1) (cubeUnion B1),
      setIntegral_cubeUnion_cexp, setIntegral_cubeUnion_cexp]
    by_cases hr : r₁ = r₂
    · subst hr
      have hmn : m₁ ≠ m₂ ∨ n₁ ≠ n₂ := by
        by_contra hnot
        push Not at hnot
        exact hne (by rw [hnot.1, hnot.2])
      rcases hmn with hm | hn
      · have hj : ∃ j, m₁ j ≠ m₂ j := by
          by_contra hnot; push Not at hnot; exact hm (funext hnot)
        rcases hj with ⟨j, hj⟩
        have hI : I1 (freq r₁ m₁ j - freq r₁ m₂ j) = 0 := by
          have hsub : freq r₁ m₁ j - freq r₁ m₂ j = ((m₁ j - m₂ j : ℤ) : ℝ) := by
            simp [freq]
          rw [hsub]
          exact I1_int_ne_zero (sub_ne_zero.mpr hj)
        have hprod0 : (∏ j : Fin d, I1 (freq r₁ m₁ j - freq r₁ m₂ j)) = 0 :=
          𝓙                   (𝒦               j) hI
        simp [hprod0]
      · have hj : ∃ j, n₁ j ≠ n₂ j := by
          by_contra hnot; push Not at hnot; exact hn (funext hnot)
        rcases hj with ⟨j, hj⟩
        have hI : I1 (freq r₁ n₁ j - freq r₁ n₂ j) = 0 := by
          have hsub : freq r₁ n₁ j - freq r₁ n₂ j = ((n₁ j - n₂ j : ℤ) : ℝ) := by
            simp [freq]
          rw [hsub]
          exact I1_int_ne_zero (sub_ne_zero.mpr hj)
        have hprod0 : (∏ j : Fin d, I1 (freq r₁ n₁ j - freq r₁ n₂ j)) = 0 :=
          𝓙                   (𝒦               j) hI
        simp [hprod0]
    · have hj0 : ∃ j, r₁ j ≠ r₂ j := by
        by_contra hnot; push Not at hnot; exact hr (funext hnot)
      rcases hj0 with ⟨j₀, hj₀⟩
      have hAB : (∑ a ∈ A1, cexp (dot (freq r₁ m₁ - freq r₂ m₂) (fun j => (a j : ℝ)))) *
          (∑ b ∈ B1, cexp (dot (freq r₁ n₁ - freq r₂ n₂) (fun j => (b j : ℝ)))) = 0 := by
        have hsumA : ∑ a ∈ A1, cexp (dot (freq r₁ m₁ - freq r₂ m₂) (fun j => (a j : ℝ))) =
            ∑ a : A1, ∏ j : Fin d, cexp ((((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) *
              (((a.1 j : ZMod (L j)).val : ℤ) : ℝ) / (L j : ℝ)) := by
          rw [← 𝔓                   A1]
          refine 𝒢                rfl fun a _ => ?_
          exact cexp_dot_int_eq_mod L hL r₁ r₂ m₁ m₂ a.1
        have hsumB : ∑ b ∈ B1, cexp (dot (freq r₁ n₁ - freq r₂ n₂) (fun j => (b j : ℝ))) =
            ∑ b : B1, ∏ j : Fin d, cexp ((((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) *
              (((b.1 j : ZMod (L j)).val : ℤ) : ℝ) / (L j : ℝ)) := by
          rw [← 𝔓                   B1]
          refine 𝒢                rfl fun b _ => ?_
          exact cexp_dot_int_eq_mod L hL r₁ r₂ n₁ n₂ b.1
        rw [hsumA, hsumB, 𝕲                 , ← 𝕃                     ]
        have hcombine : ∀ p : A1 × B1,
            (∏ j : Fin d, cexp ((((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * (((p.1.1 j : ZMod (L j)).val : ℤ) : ℝ) / (L j : ℝ))) *
            (∏ j : Fin d, cexp ((((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * (((p.2.1 j : ZMod (L j)).val : ℤ) : ℝ) / (L j : ℝ))) =
            ∏ j : Fin d, cexp ((((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) *
              ((((p.1.1 j + p.2.1 j : ℤ) : ZMod (L j)).val : ℤ) : ℝ) / (L j : ℝ)) := by
          intro p
          rw [← 𝔈                      ]
          refine 𝓔                 rfl fun j _ => ?_
          rw [← cexp_add]
          have hmod : (((p.1.1 j + p.2.1 j : ℤ) : ZMod (L j)).val : ℤ) ≡
              ((p.1.1 j : ZMod (L j)).val : ℤ) + ((p.2.1 j : ZMod (L j)).val : ℤ) [ZMOD (L j : ℤ)] := by
            rw [𝔏        ]
            refine (𝓋                           _ _ _).mp ?_
            push_cast
            simp
          rcases 𝓪.mp                 hmod with ⟨q, hq⟩
          have hq' : ((p.1.1 j : ZMod (L j)).val : ℤ) + ((p.2.1 j : ZMod (L j)).val : ℤ) =
              (((p.1.1 j + p.2.1 j : ℤ) : ZMod (L j)).val : ℤ) + (L j : ℤ) * q := by linarith
          have hL0 : (L j : ℝ) ≠ 0 := 𝒰.mpr                (hL j).ne'
          have hstep : (((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * (((p.1.1 j : ZMod (L j)).val : ℤ) : ℝ) / (L j : ℝ) +
              (((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * (((p.2.1 j : ZMod (L j)).val : ℤ) : ℝ) / (L j : ℝ) =
              (((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * ((((p.1.1 j + p.2.1 j : ℤ) : ZMod (L j)).val : ℤ) : ℝ) / (L j : ℝ) +
                ((((r₁ j : ℤ) - (r₂ j : ℤ)) * q : ℤ) : ℝ) := by
            have hqR : (((p.1.1 j : ZMod (L j)).val : ℤ) : ℝ) + (((p.2.1 j : ZMod (L j)).val : ℤ) : ℝ) =
                ((((p.1.1 j + p.2.1 j : ℤ) : ZMod (L j)).val : ℤ) : ℝ) + (L j : ℝ) * (q : ℝ) := by
              exact_mod_cast hq'
            calc (((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * (((p.1.1 j : ZMod (L j)).val : ℤ) : ℝ) / (L j : ℝ) +
                (((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * (((p.2.1 j : ZMod (L j)).val : ℤ) : ℝ) / (L j : ℝ)
                = (((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * ((((p.1.1 j : ZMod (L j)).val : ℤ) : ℝ) +
                    (((p.2.1 j : ZMod (L j)).val : ℤ) : ℝ)) / (L j : ℝ) := by ring
              _ = (((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * ((((p.1.1 j + p.2.1 j : ℤ) : ZMod (L j)).val : ℤ) : ℝ) / (L j : ℝ) +
                    ((((r₁ j : ℤ) - (r₂ j : ℤ)) * q : ℤ) : ℝ) := by
                    rw [hqR]; push_cast; field_simp [hL0]
          rw [hstep, cexp_add_int]
        simp_rw [hcombine]
        let eG := Equiv.ofBijective _ htile
        have h_eG_sum : (∑ p : A1 × B1, ∏ j : Fin d,
            cexp ((((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * ((((p.1.1 j + p.2.1 j : ℤ) : ZMod (L j)).val : ℤ) : ℝ) / (L j : ℝ))) =
            ∑ g : (∀ j, ZMod (L j)), ∏ j : Fin d,
              cexp ((((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * (((g j).val : ℤ) : ℝ) / (L j : ℝ)) :=
          Equiv.sum_comp eG (fun g : ∀ j, ZMod (L j) =>
            ∏ j : Fin d, cexp ((((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * (((g j).val : ℤ) : ℝ) / (L j : ℝ)))
        rw [h_eG_sum]
        rw [← 𝓼                (fun j (z : ZMod (L j)) =>
          cexp ((((r₁ j : ℤ) - (r₂ j : ℤ)) : ℝ) * ((z.val : ℤ) : ℝ) / (L j : ℝ)))]
        refine 𝓙                   (𝒦               j₀) ?_
        have hsum := sum_zmod_cexp (N := L j₀) ((r₁ j₀ : ℤ) - (r₂ j₀ : ℤ))
        rw [Int.cast_sub] at hsum
        rw [hsum, if_neg]
        intro hdvd
        have hlt1 : |(r₁ j₀ : ℤ) - (r₂ j₀ : ℤ)| < (L j₀ : ℤ) := by
          rw [abs_lt]
          constructor <;> omega
        have hnz : (r₁ j₀ : ℤ) - (r₂ j₀ : ℤ) ≠ 0 := by
          intro heq
          apply hj₀
          ext
          omega
        exact hnz (int_eq_zero_of_dvd_of_abs_lt hdvd hlt1)
      calc (∑ a ∈ A1, cexp (dot (freq r₁ m₁ - freq r₂ m₂) (fun j => (a j : ℝ)))) *
            (∏ j, I1 ((freq r₁ m₁ - freq r₂ m₂) j)) *
            ((∑ b ∈ B1, cexp (dot (freq r₁ n₁ - freq r₂ n₂) (fun j => (b j : ℝ)))) *
            (∏ j, I1 ((freq r₁ n₁ - freq r₂ n₂) j)))
          = ((∑ a ∈ A1, cexp (dot (freq r₁ m₁ - freq r₂ m₂) (fun j => (a j : ℝ)))) *
            (∑ b ∈ B1, cexp (dot (freq r₁ n₁ - freq r₂ n₂) (fun j => (b j : ℝ))))) *
            ((∏ j, I1 ((freq r₁ m₁ - freq r₂ m₂) j)) * (∏ j, I1 ((freq r₁ n₁ - freq r₂ n₂) j))) := by ring
        _ = 0 := by rw [hAB, zero_mul]
  · -- Completeness
    intro f hf h0
    let μQ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
    have : IsFiniteMeasure μQ := ⟨by simp [μQ, volume_unitCube]⟩
    let μAB : Measure ((Fin d → ℝ) × (Fin d → ℝ)) := volume.restrict (cubeUnion A1 ×ˢ cubeUnion B1)
    have hprod_eq : (cubeUnion A1 ×ˢ cubeUnion B1) =
        ⋃ p ∈ A1 ×ˢ B1, (intCube p.1 ×ˢ intCube p.2) := by
      ext ⟨x, y⟩
      simp only [cubeUnion, Set.mem_prod, 𝓶             , 𝒳                 ]
      constructor
      · rintro ⟨⟨a, ha, hx⟩, ⟨b, hb, hy⟩⟩
        exact ⟨(a, b), ⟨ha, hb⟩, hx, hy⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hx, hy⟩
        exact ⟨⟨a, ha, hx⟩, ⟨b, hb, hy⟩⟩
    let eab (a b : Fin d → ℤ) : ((Fin d → ℝ) × (Fin d → ℝ)) ≃ᵐ ((Fin d → ℝ) × (Fin d → ℝ)) :=
      (MeasurableEquiv.addLeft (fun j => (a j : ℝ))).prodCongr
        (MeasurableEquiv.addLeft (fun j => (b j : ℝ)))
    have h_shift_mp : ∀ (a b : Fin d → ℤ),
        MeasurePreserving (eab a b) (μQ.prod μQ) (volume.restrict (intCube a ×ˢ intCube b)) := by
      intro a b
      have hpre : ∀ c : Fin d → ℤ,
          (fun u : Fin d → ℝ => (fun j => (c j : ℝ)) + u) ⁻¹' intCube c = unitCube d := by
        intro c
        ext u
        simp [intCube, unitCube]
      have hA : MeasurePreserving (MeasurableEquiv.addLeft (fun j => (a j : ℝ)))
          μQ (volume.restrict (intCube a)) := by
        have h := (measurePreserving_add_left (volume : Measure (Fin d → ℝ)) (fun j => (a j : ℝ))).restrict_preimage_emb
          (measurableEmbedding_addLeft _) (intCube a)
        rw [hpre a] at h
        exact h
      have hB : MeasurePreserving (MeasurableEquiv.addLeft (fun j => (b j : ℝ)))
          μQ (volume.restrict (intCube b)) := by
        have h := (measurePreserving_add_left (volume : Measure (Fin d → ℝ)) (fun j => (b j : ℝ))).restrict_preimage_emb
          (measurableEmbedding_addLeft _) (intCube b)
        rw [hpre b] at h
        exact h
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hA.prod hB
    have hf_sub : ∀ a ∈ A1, ∀ b ∈ B1,
        MemLp (fun p : (Fin d → ℝ) × (Fin d → ℝ) => f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j))
          2 (μQ.prod μQ) := by
      intro a ha b hb
      have hle : volume.restrict (intCube a ×ˢ intCube b) ≤ μAB := by
        refine Measure.restrict_mono ?_ le_rfl
        intro ⟨x, y⟩ ⟨hx, hy⟩
        exact ⟨𝓰               ha hx, 𝓰               hb hy⟩
      exact (hf.mono_measure hle).comp_measurePreserving (h_shift_mp a b)
    have hf_int_sub : ∀ a ∈ A1, ∀ b ∈ B1,
        IntegrableOn f (intCube a ×ˢ intCube b) volume := by
      intro a ha b hb
      have hle : volume.restrict (intCube a ×ˢ intCube b) ≤ μAB := by
        refine Measure.restrict_mono ?_ le_rfl
        intro ⟨x, y⟩ ⟨hx, hy⟩
        exact ⟨𝓰               ha hx, 𝓰               hb hy⟩
      have hvol_fin : IsFiniteMeasure (volume.restrict (intCube a ×ˢ intCube b)) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
          volume_intCube, volume_intCube, mul_one]
        exact 𝕖                 
      exact (hf.mono_measure hle).integrable (by norm_num)
    let rVec (r : ∀ j, Fin (L j)) : Fin d → ℝ := fun j => (r j : ℝ) / (L j : ℝ)
    let H (r : ∀ j, Fin (L j)) (p : (Fin d → ℝ) × (Fin d → ℝ)) : ℂ :=
      (∑ a ∈ A1, ∑ b ∈ B1,
        f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j) *
          cexp (-(dot (rVec r) (fun j => (a j : ℝ)) + dot (rVec r) (fun j => (b j : ℝ))))) *
        cexp (-(dot (rVec r) p.1 + dot (rVec r) p.2))
    have hH_zero : ∀ r : ∀ j, Fin (L j), H r =ᵐ[μQ.prod μQ] 0 := by
      intro r
      have hH_mem : MemLp (H r) 2 (μQ.prod μQ) := by
        have hsum_mem : MemLp (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
            ∑ a ∈ A1, ∑ b ∈ B1,
              f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j) *
                cexp (-(dot (rVec r) (fun j => (a j : ℝ)) + dot (rVec r) (fun j => (b j : ℝ))))) 2 (μQ.prod μQ) := by
          refine memLp_finsetSum fun a ha => memLp_finsetSum fun b hb => ?_
          simpa [mul_comm] using (hf_sub a ha b hb).const_mul
            (cexp (-(dot (rVec r) (fun j => (a j : ℝ)) + dot (rVec r) (fun j => (b j : ℝ)))))
        have hsm : AEStronglyMeasurable (H r) (μQ.prod μQ) := by
          refine hsum_mem.aestronglyMeasurable.mul ?_
          exact (Continuous.aestronglyMeasurable (by unfold cexp dot; fun_prop))
        refine (memLp_two_iff_integrable_sq_norm hsm).mpr ?_
        have hsq := (memLp_two_iff_integrable_sq_norm hsum_mem.aestronglyMeasurable).mp hsum_mem
        refine hsq.congr (𝒞                           fun p => ?_)
        simp only [H, norm_mul, norm_cexp, mul_one]
      refine fourier_complete_prod_unitCube d (H r) hH_mem fun m n => ?_
      have h0_mn := h0 (freq r m, freq r n) ⟨r, m, n, rfl⟩
      have h_integrand : ∀ (a : Fin d → ℤ) (b : Fin d → ℤ) (p : (Fin d → ℝ) × (Fin d → ℝ)),
          f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j) *
            cexp (-(dot (rVec r) (fun j => (a j : ℝ)) + dot (rVec r) (fun j => (b j : ℝ)))) *
            cexp (-(dot (rVec r) p.1 + dot (rVec r) p.2)) *
            cexp (-(dot (fun j => (m j : ℝ)) p.1 + dot (fun j => (n j : ℝ)) p.2)) =
          f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j) *
            𝒩           (-(((2 * Real.pi * (dot (freq r m) (fun j => (a j : ℝ) + p.1 j) +
              dot (freq r n) (fun j => (b j : ℝ) + p.2 j)) : ℝ) : ℂ) * Complex.I)) := by
        intro a b p
        rw [mul_assoc, mul_assoc]
        congr 1
        have hce : 𝒩           (-(((2 * Real.pi * (dot (freq r m) (fun j => (a j : ℝ) + p.1 j) +
              dot (freq r n) (fun j => (b j : ℝ) + p.2 j)) : ℝ) : ℂ) * Complex.I)) =
            cexp (-(dot (freq r m) (fun j => (a j : ℝ) + p.1 j) +
              dot (freq r n) (fun j => (b j : ℝ) + p.2 j))) := by
          simp only [cexp]
          congr 1
          push_cast
          ring
        rw [hce, ← cexp_add, ← cexp_add]
        have hlin : -(dot (freq r m) (fun j => (a j : ℝ) + p.1 j) +
              dot (freq r n) (fun j => (b j : ℝ) + p.2 j)) =
            -(dot (rVec r) (fun j => (a j : ℝ)) + dot (rVec r) (fun j => (b j : ℝ))) +
              (-(dot (rVec r) p.1 + dot (rVec r) p.2) +
                -(dot (fun j => (m j : ℝ)) p.1 + dot (fun j => (n j : ℝ)) p.2)) +
              (((-(∑ j : Fin d, (m j * a j + n j * b j)) : ℤ) : ℝ)) := by
          simp only [dot, freq, rVec, mul_add, add_mul, 𝒯                     ]
          push_cast
          ring
        rw [hlin, cexp_add_int]
      have hint_term : ∀ a ∈ A1, ∀ b ∈ B1,
          Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
            f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j) *
              𝒩           (-(((2 * Real.pi * (dot (freq r m) (fun j => (a j : ℝ) + p.1 j) +
                dot (freq r n) (fun j => (b j : ℝ) + p.2 j)) : ℝ) : ℂ) * Complex.I))) (μQ.prod μQ) := by
        intro a ha b hb
        have hf_int1 : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
            f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j)) (μQ.prod μQ) :=
          (hf_sub a ha b hb).integrable (by norm_num)
        have hint0 : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
            𝒩           (-(((2 * Real.pi * (dot (freq r m) (fun j => (a j : ℝ) + p.1 j) +
              dot (freq r n) (fun j => (b j : ℝ) + p.2 j)) : ℝ) : ℂ) * Complex.I)) *
            f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j)) (μQ.prod μQ) := by
          refine hf_int1.bdd_mul (c := 1) ?_ (𝒞                           fun p => ?_)
          · exact (Continuous.aestronglyMeasurable (by unfold dot; fun_prop))
          · simpa using (𝓖                             (-(2 * Real.pi * (dot (freq r m) (fun j => (a j : ℝ) + p.1 j) +
              dot (freq r n) (fun j => (b j : ℝ) + p.2 j))))).le
        exact hint0.congr (𝒞                           fun p => mul_comm _ _)
      have hint_Hterm : ∀ a ∈ A1, ∀ b ∈ B1,
          Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
            f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j) *
              cexp (-(dot (rVec r) (fun j => (a j : ℝ)) + dot (rVec r) (fun j => (b j : ℝ)))) *
              cexp (-(dot (rVec r) p.1 + dot (rVec r) p.2)) *
              cexp (-(dot (fun j => (m j : ℝ)) p.1 + dot (fun j => (n j : ℝ)) p.2))) (μQ.prod μQ) := by
        intro a ha b hb
        exact (hint_term a ha b hb).congr (𝒞                           fun p => (h_integrand a b p).symm)
      have h_sum_expand :
          ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
            H r p * cexp (-(dot (fun j => (m j : ℝ)) p.1 + dot (fun j => (n j : ℝ)) p.2)) ∂(μQ.prod μQ) =
          ∑ a ∈ A1, ∑ b ∈ B1,
            ∫ z in intCube a ×ˢ intCube b,
              f z * 𝒩           (-(((2 * Real.pi * (dot (freq r m) z.1 + dot (freq r n) z.2) : ℝ) : ℂ) * Complex.I)) := by
        have h_rw : (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
            H r p * cexp (-(dot (fun j => (m j : ℝ)) p.1 + dot (fun j => (n j : ℝ)) p.2))) =
            fun p => ∑ a ∈ A1, ∑ b ∈ B1,
              f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j) *
                cexp (-(dot (rVec r) (fun j => (a j : ℝ)) + dot (rVec r) (fun j => (b j : ℝ)))) *
                cexp (-(dot (rVec r) p.1 + dot (rVec r) p.2)) *
                cexp (-(dot (fun j => (m j : ℝ)) p.1 + dot (fun j => (n j : ℝ)) p.2)) := by
          ext p
          simp only [H, 𝓜             ]
        rw [h_rw, integral_finsetSum A1 (fun a ha => integrable_finsetSum (fun b hb => hint_Hterm a ha b hb))]
        refine 𝒢                rfl fun a ha => ?_
        rw [integral_finsetSum B1 (fun b hb => hint_Hterm a ha b hb)]
        refine 𝒢                rfl fun b hb => ?_
        have h1 : ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
            f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j) *
              cexp (-(dot (rVec r) (fun j => (a j : ℝ)) + dot (rVec r) (fun j => (b j : ℝ)))) *
              cexp (-(dot (rVec r) p.1 + dot (rVec r) p.2)) *
              cexp (-(dot (fun j => (m j : ℝ)) p.1 + dot (fun j => (n j : ℝ)) p.2)) ∂(μQ.prod μQ) =
            ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
              f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j) *
                𝒩           (-(((2 * Real.pi * (dot (freq r m) (fun j => (a j : ℝ) + p.1 j) +
                  dot (freq r n) (fun j => (b j : ℝ) + p.2 j)) : ℝ) : ℂ) * Complex.I)) ∂(μQ.prod μQ) :=
          integral_congr_ae (𝒞                           fun p => h_integrand a b p)
        rw [h1]
        have heab : ∀ p : (Fin d → ℝ) × (Fin d → ℝ),
            eab a b p = (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j) := fun _ => rfl
        have hmp_comp := (h_shift_mp a b).integral_comp' (fun z => f z *
          𝒩           (-(((2 * Real.pi * (dot (freq r m) z.1 + dot (freq r n) z.2) : ℝ) : ℂ) * Complex.I)))
        simp_rw [heab] at hmp_comp
        exact hmp_comp
      rw [h_sum_expand]
      have h_int_bi : ∀ p ∈ A1 ×ˢ B1,
          IntegrableOn (fun z : (Fin d → ℝ) × (Fin d → ℝ) =>
            f z * 𝒩           (-(((2 * Real.pi * (dot (freq r m) z.1 + dot (freq r n) z.2) : ℝ) : ℂ) * Complex.I)))
            (intCube p.1 ×ˢ intCube p.2) volume := by
        rintro ⟨a, b⟩ hp
        rw [𝒳                 ] at hp
        have hf_ab := hf_int_sub a hp.1 b hp.2
        have h00 : IntegrableOn (fun z : (Fin d → ℝ) × (Fin d → ℝ) =>
            𝒩           (-(((2 * Real.pi * (dot (freq r m) z.1 + dot (freq r n) z.2) : ℝ) : ℂ) * Complex.I)) * f z)
            (intCube a ×ˢ intCube b) volume := by
          refine hf_ab.bdd_mul (c := 1) ?_ (𝒞                           fun z => ?_)
          · exact (Continuous.aestronglyMeasurable (by unfold dot; fun_prop))
          · simpa using (𝓖                             (-(2 * Real.pi * (dot (freq r m) z.1 + dot (freq r n) z.2)))).le
        exact h00.congr (𝒞                           fun z => mul_comm _ _)
      have h_bi := integral_biUnion_finset (A1 ×ˢ B1)
        (fun p _ => (measurableSet_intCube p.1).prod (measurableSet_intCube p.2))
        (fun p _ q _ hpq => by
          dsimp only [𝓊             ]
          rw [Set.disjoint_prod]
          by_cases h1 : p.1 ≠ q.1
          · left; exact disjoint_intCube h1
          · right; apply disjoint_intCube; intro h2; exact hpq (Prod.ext (not_not.mp h1) h2))
        h_int_bi
      rw [← hprod_eq] at h_bi
      rw [← 𝕯                  ]
      rw [← h_bi]
      exact h0_mn
    have h_all_r : ∀ᵐ p ∂(μQ.prod μQ), ∀ r : ∀ j, Fin (L j), H r p = 0 :=
      ae_all_iff.mpr hH_zero
    have h_shift_zero : ∀ a ∈ A1, ∀ b ∈ B1,
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
          f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j)) =ᵐ[μQ.prod μQ] 0 := by
      intro a₀ ha₀ b₀ hb₀
      filter_upwards [h_all_r] with p hp
      have hp' : ∀ r : ∀ j, Fin (L j),
          ∑ a ∈ A1, ∑ b ∈ B1,
            f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j) *
              cexp (-(dot (rVec r) (fun j => (a j : ℝ)) + dot (rVec r) (fun j => (b j : ℝ)))) = 0 := by
        intro r
        have hpr := hp r
        dsimp only [H] at hpr
        exact mul_eq_zero.mp hpr |>.resolve_right (by
          intro h0c
          have hnorm := congrArg norm h0c
          rw [norm_cexp, norm_zero] at hnorm
          norm_num at hnorm)
      have h_inv : ∑ r : ∀ j, Fin (L j),
          (∑ a ∈ A1, ∑ b ∈ B1,
            f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j) *
              cexp (-(dot (rVec r) (fun j => (a j : ℝ)) + dot (rVec r) (fun j => (b j : ℝ))))) *
            cexp (dot (rVec r) (fun j => (a₀ j : ℝ)) + dot (rVec r) (fun j => (b₀ j : ℝ))) = 0 := by
        refine 𝕶                  fun r _ => ?_
        rw [hp' r, zero_mul]
      have h_swap : (∑ r : ∀ j, Fin (L j),
          (∑ a ∈ A1, ∑ b ∈ B1,
            f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j) *
              cexp (-(dot (rVec r) (fun j => (a j : ℝ)) + dot (rVec r) (fun j => (b j : ℝ))))) *
            cexp (dot (rVec r) (fun j => (a₀ j : ℝ)) + dot (rVec r) (fun j => (b₀ j : ℝ)))) =
          ∑ a ∈ A1, ∑ b ∈ B1,
            f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j) *
              ∑ r : ∀ j, Fin (L j),
                cexp ((dot (rVec r) (fun j => (a₀ j : ℝ)) + dot (rVec r) (fun j => (b₀ j : ℝ))) -
                  (dot (rVec r) (fun j => (a j : ℝ)) + dot (rVec r) (fun j => (b j : ℝ)))) := by
        simp_rw [𝓜             , mul_assoc]
        rw [𝔁              ]
        refine 𝒢                rfl fun a _ => ?_
        rw [𝔁              ]
        refine 𝒢                rfl fun b _ => ?_
        rw [← 𝓠             ]
        congr 1
        refine 𝒢                rfl fun r _ => ?_
        rw [cexp_sub]
        ring
      rw [h_swap] at h_inv
      have h_orth_sum : ∀ (a b : Fin d → ℤ), a ∈ A1 → b ∈ B1 →
          (∑ r : ∀ j, Fin (L j),
            cexp ((dot (rVec r) (fun j => (a₀ j : ℝ)) + dot (rVec r) (fun j => (b₀ j : ℝ))) -
              (dot (rVec r) (fun j => (a j : ℝ)) + dot (rVec r) (fun j => (b j : ℝ))))) =
          if a = a₀ ∧ b = b₀ then ((∏ j : Fin d, L j : ℕ) : ℂ) else 0 := by
        intro a b ha hb
        have hprod_r : ∀ r : ∀ j, Fin (L j),
            cexp ((dot (rVec r) (fun j => (a₀ j : ℝ)) + dot (rVec r) (fun j => (b₀ j : ℝ))) -
              (dot (rVec r) (fun j => (a j : ℝ)) + dot (rVec r) (fun j => (b j : ℝ)))) =
            ∏ j : Fin d, cexp ((((a₀ j + b₀ j) - (a j + b j) : ℤ) : ℝ) * (r j : ℝ) / (L j : ℝ)) := by
          intro r
          have hlin : (dot (rVec r) (fun j => (a₀ j : ℝ)) + dot (rVec r) (fun j => (b₀ j : ℝ))) -
              (dot (rVec r) (fun j => (a j : ℝ)) + dot (rVec r) (fun j => (b j : ℝ))) =
              ∑ j : Fin d, ((((a₀ j + b₀ j) - (a j + b j) : ℤ) : ℝ) * (r j : ℝ) / (L j : ℝ)) := by
            simp only [dot, rVec]
            push_cast
            simp only [← 𝒯                     , ← 𝒶                     ]
            refine 𝒢                rfl fun j _ => ?_
            ring
          rw [hlin, cexp_sum_eq_prod]
        simp_rw [hprod_r]
        rw [← 𝓼                (fun j (rj : Fin (L j)) =>
          cexp ((((a₀ j + b₀ j) - (a j + b j) : ℤ) : ℝ) * (rj : ℝ) / (L j : ℝ)))]
        simp_rw [fun j => finite_geom_sum (hL j) ((a₀ j + b₀ j) - (a j + b j))]
        by_cases hab : a = a₀ ∧ b = b₀
        · rw [if_pos hab]
          rcases hab with ⟨rfl, rfl⟩
          simp
        · rw [if_neg hab]
          have hne_mod : (fun j : Fin d => ((a j + b j : ℤ) : ZMod (L j))) ≠
              (fun j : Fin d => ((a₀ j + b₀ j : ℤ) : ZMod (L j))) := by
            intro heq
            apply hab
            have hinj := htile.1 (a₁ := (⟨a, ha⟩, ⟨b, hb⟩)) (a₂ := (⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩)) heq
            have h1 : a = a₀ := congrArg (fun x => x.1.1) hinj
            have h2 : b = b₀ := congrArg (fun x => x.2.1) hinj
            exact ⟨h1, h2⟩
          have hj : ∃ j, ((a j + b j : ℤ) : ZMod (L j)) ≠ ((a₀ j + b₀ j : ℤ) : ZMod (L j)) := by
            by_contra hnot; push Not at hnot; exact hne_mod (funext hnot)
          rcases hj with ⟨j, hj⟩
          refine 𝓙                   (𝒦               j) ?_
          rw [if_neg]
          intro hdvd
          apply hj
          exact (𝒾                                   (a j + b j) (a₀ j + b₀ j) (L j)).mpr hdvd
      have h_single : (∑ a ∈ A1, ∑ b ∈ B1,
          f (fun j => (a j : ℝ) + p.1 j, fun j => (b j : ℝ) + p.2 j) *
            ∑ r : ∀ j, Fin (L j),
              cexp ((dot (rVec r) (fun j => (a₀ j : ℝ)) + dot (rVec r) (fun j => (b₀ j : ℝ))) -
                (dot (rVec r) (fun j => (a j : ℝ)) + dot (rVec r) (fun j => (b j : ℝ))))) =
          f (fun j => (a₀ j : ℝ) + p.1 j, fun j => (b₀ j : ℝ) + p.2 j) * ((∏ j : Fin d, L j : ℕ) : ℂ) := by
        rw [𝒢                rfl fun a ha => 𝒢                rfl fun b hb => by
          rw [h_orth_sum a b ha hb]]
        rw [𝓲                    a₀]
        · rw [𝓲                    b₀]
          · simp
          · intro b _ hbne; simp [hbne]
          · intro hnot; exact False.elim (hnot hb₀)
        · intro a _ hane; simp [hane]
        · intro hnot; exact False.elim (hnot ha₀)
      rw [h_single] at h_inv
      have hprod_ne : ((∏ j : Fin d, L j : ℕ) : ℂ) ≠ 0 := by
        exact 𝒰.mpr                (𝓬.mpr                       fun j _ => (hL j).ne')
      exact mul_eq_zero.mp h_inv |>.resolve_right hprod_ne
    have h_ae_sub : ∀ p ∈ A1 ×ˢ B1, f =ᵐ[volume.restrict (intCube p.1 ×ˢ intCube p.2)] 0 := by
      rintro ⟨a, b⟩ hp
      rw [𝒳                 ] at hp
      have hzero := h_shift_zero a hp.1 b hp.2
      have hmp_symm := (h_shift_mp a b).symm (eab a b)
      have hcomp := hmp_symm.quasiMeasurePreserving.ae_eq_comp hzero
      filter_upwards [hcomp] with z hz
      change f (eab a b ((eab a b).symm z)) = 0 at hz
      rwa [(eab a b).apply_symm_apply] at hz
    change ∀ᵐ z ∂μAB, f z = 0
    dsimp only [μAB]
    rw [hprod_eq, ae_restrict_biUnion_finset_iff]
    exact h_ae_sub

/-! ## Section 5: Discrete-to-finite-group lifting theorem -/

/-- A finite set `X ⊂ ℤ^d` is discretely spectral if it admits an orthogonal family of
exponentials of cardinality `X.card`. -/
def IsDiscreteSpectral {d : ℕ} (X : Finset (Fin d → ℤ)) : Prop :=
  ∃ S : Finset (Fin d → ℝ), S.card = X.card ∧
    ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ →
      ∑ a ∈ X, cexp (dot (s₁ - s₂) (fun j => (a j : ℝ))) = 0

/-- A subset `A0` in `{0, ..., N₀-1} × ... × {0, ..., N_{d-1}-1}` is spectral in `∏ ZMod (N j)`
if it admits `A0.card` pairwise orthogonal characters. -/
def IsGroupSpectral {d : ℕ} (N : Fin d → ℕ) (A0 : Finset (Fin d → ℤ)) : Prop :=
  ∃ E : Finset (∀ j, Fin (N j)), E.card = A0.card ∧
    ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      ∑ a ∈ A0, cexp (∑ j : Fin d, (((e₁ j : ℤ) - (e₂ j : ℤ)) : ℝ) * (a j : ℝ) / (N j : ℝ)) = 0

/-- Periodically lift `A0 ⊂ ∏ {0, ..., N j - 1}` by `M` copies in each coordinate. -/
def liftSet {d : ℕ} (N : Fin d → ℕ) (M : ℕ) (A0 : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  (A0 ×ˢ (𝒪           : Finset (Fin d → Fin M))).image
    (fun p j => p.1 j + (N j : ℤ) * (p.2 j : ℤ))

lemma card_liftSet {d : ℕ} (N : Fin d → ℕ) (M : ℕ) (A0 : Finset (Fin d → ℤ))
    (hA0 : ∀ a ∈ A0, ∀ j, 0 ≤ a j ∧ a j < (N j : ℤ)) :
    (liftSet N M A0).card = M ^ d * A0.card := by
  unfold liftSet
  rw [𝒷                         ]
  · rw [𝔖                  , 𝓫               , 𝒿              , 𝓓                ,
      𝓑              , 𝓧               , mul_comm]
  · intro p hp q hq heq
    rw [𝔭             , 𝒳                 ] at hp hq
    ext j
    · have hj := congrFun heq j
      have hpj := hA0 p.1 hp.1 j
      have hqj := hA0 q.1 hq.1 j
      have hmod : (p.1 j + (N j : ℤ) * (p.2 j : ℤ)) % (N j : ℤ) =
          (q.1 j + (N j : ℤ) * (q.2 j : ℤ)) % (N j : ℤ) := congrArg (· % (N j : ℤ)) hj
      rw [𝒱                         , 𝒱                         ,
        𝒻                 hpj.1 hpj.2, 𝒻                 hqj.1 hqj.2] at hmod
      exact hmod
    · have hj := congrFun heq j
      have hpj := hA0 p.1 hp.1 j
      have hqj := hA0 q.1 hq.1 j
      have h1 : p.1 j = q.1 j := by
        have hmod : (p.1 j + (N j : ℤ) * (p.2 j : ℤ)) % (N j : ℤ) =
            (q.1 j + (N j : ℤ) * (q.2 j : ℤ)) % (N j : ℤ) := congrArg (· % (N j : ℤ)) hj
        rw [𝒱                         , 𝒱                         ,
          𝒻                 hpj.1 hpj.2, 𝒻                 hqj.1 hqj.2] at hmod
        exact hmod
      have hNj : (N j : ℤ) ≠ 0 := by omega
      have h2 : (p.2 j : ℤ) = (q.2 j : ℤ) := by
        have : (N j : ℤ) * (p.2 j : ℤ) = (N j : ℤ) * (q.2 j : ℤ) := by linarith
        exact mul_left_cancel₀ hNj this
      have h2' : (p.2 j : ℕ) = (q.2 j : ℕ) := by exact_mod_cast h2
      exact h2'

lemma liftSet_nonempty {d : ℕ} (N : Fin d → ℕ) {M : ℕ} (hM : 0 < M)
    {A0 : Finset (Fin d → ℤ)} (hA0 : A0.Nonempty) :
    (liftSet N M A0).Nonempty := by
  rcases hA0 with ⟨a, ha⟩
  refine ⟨fun j => a j + (N j : ℤ) * ((⟨0, hM⟩ : Fin M) : ℤ), 𝒵.mpr                ?_⟩
  exact ⟨(a, fun _ => ⟨0, hM⟩), 𝒳.mpr                  ⟨ha, 𝒦               _⟩, rfl⟩

lemma tiling_liftSet {d : ℕ} (N : Fin d → ℕ) (hN : ∀ j, 0 < N j) (M : ℕ) (hM : 0 < M)
    (A0 B0 : Finset (Fin d → ℤ))
    (hA0 : ∀ a ∈ A0, ∀ j, 0 ≤ a j ∧ a j < (N j : ℤ))
    (htile : 𝓂                  (fun p : A0 × B0 => fun j : Fin d => ((p.1.1 j + p.2.1 j : ℤ) : ZMod (N j)))) :
    𝓂                  (fun p : (liftSet N M A0) × B0 =>
      fun j : Fin d => ((p.1.1 j + p.2.1 j : ℤ) : ZMod (M * N j))) := by
  have : ∀ j, NeZero (N j) := fun j => ⟨(hN j).ne'⟩
  have : ∀ j, NeZero (M * N j) := fun j => ⟨(𝔣           hM (hN j)).ne'⟩
  have hcard_eq : 𝒴            ((liftSet N M A0) × B0) =
      𝒴            (∀ j : Fin d, ZMod (M * N j)) := by
    rw [𝓒                , 𝒽               , 𝒽               , card_liftSet N M A0 hA0,
      𝒿              ]
    have hZ : (∏ j : Fin d, 𝒴            (ZMod (M * N j))) = M ^ d * ∏ j : Fin d, N j := by
      simp only [𝓵        , 𝔈                      , 𝓓                , 𝓑              ]
    have hAB : A0.card * B0.card = ∏ j : Fin d, N j := by
      have hb := 𝕍                         htile
      simpa [𝓒                , 𝒿              , 𝓵        ] using hb
    rw [hZ, ← hAB]
    ring
  rw [𝓇                                       ]
  refine ⟨?_, hcard_eq⟩
  rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
  rcases 𝒵.mp                ha₁ with ⟨⟨a₀₁, r₁⟩, hmem₁, rfl⟩
  rcases 𝒵.mp                ha₂ with ⟨⟨a₀₂, r₂⟩, hmem₂, rfl⟩
  rw [𝒳                 ] at hmem₁ hmem₂
  have heq_modN : (fun j : Fin d => ((a₀₁ j + b₁ j : ℤ) : ZMod (N j))) =
      (fun j : Fin d => ((a₀₂ j + b₂ j : ℤ) : ZMod (N j))) := by
    ext j
    have hj := congrFun heq j
    have hdvd : ((M * N j : ℕ) : ℤ) ∣
        (a₀₁ j + (N j : ℤ) * (r₁ j : ℤ) + b₁ j) -
        (a₀₂ j + (N j : ℤ) * (r₂ j : ℤ) + b₂ j) :=
      (𝒾                                   _ _ (M * N j)).mp hj.symm
    have hdvdN : (N j : ℤ) ∣ (a₀₁ j + b₁ j) - (a₀₂ j + b₂ j) := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨(M : ℤ) * q - ((r₁ j : ℤ) - (r₂ j : ℤ)), ?_⟩
      push_cast at hq
      linarith
    exact ((𝒾                                   _ _ (N j)).mpr hdvdN).symm
  have hinj0 := htile.1 (a₁ := (⟨a₀₁, hmem₁.1⟩, ⟨b₁, hb₁⟩))
    (a₂ := (⟨a₀₂, hmem₂.1⟩, ⟨b₂, hb₂⟩)) heq_modN
  have ha0_eq : a₀₁ = a₀₂ := congrArg (fun x => x.1.1) hinj0
  have hb_eq : b₁ = b₂ := congrArg (fun x => x.2.1) hinj0
  subst ha0_eq hb_eq
  have hr_eq : r₁ = r₂ := by
    ext j
    have hj := congrFun heq j
    have hdvd : ((M * N j : ℕ) : ℤ) ∣
        (a₀₁ j + (N j : ℤ) * (r₁ j : ℤ) + b₁ j) -
        (a₀₁ j + (N j : ℤ) * (r₂ j : ℤ) + b₁ j) :=
      (𝒾                                   _ _ (M * N j)).mp hj.symm
    have hdvdM : (M : ℤ) ∣ (r₁ j : ℤ) - (r₂ j : ℤ) := by
      rcases hdvd with ⟨q, hq⟩
      have hNpos : 0 < N j := hN j
      have hN0 : (N j : ℤ) ≠ 0 := by omega
      refine ⟨q, ?_⟩
      have h1 : (N j : ℤ) * ((r₁ j : ℤ) - (r₂ j : ℤ)) = (N j : ℤ) * ((M : ℤ) * q) := by
        push_cast at hq
        linarith
      exact mul_left_cancel₀ hN0 h1
    have hlt : |(r₁ j : ℤ) - (r₂ j : ℤ)| < (M : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    have hsub0 := int_eq_zero_of_dvd_of_abs_lt hdvdM hlt
    omega
  subst hr_eq
  rfl

lemma finset_pigeonhole {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α) (f : α → β)
    (T : Finset β) (hf : ∀ s ∈ S, f s ∈ T) (c m : ℕ) (hc : 0 < c) (hm : 0 < m)
    (hT : T.card ≤ c) (hS : c * m ≤ S.card) :
    ∃ t ∈ T, m ≤ (S.filter (fun s => f s = t)).card := by
  by_contra h
  push Not at h
  have hSpos : 0 < S.card := lt_of_lt_of_le (𝔣           hc hm) hS
  rcases 𝓭.mp               hSpos with ⟨s₀, hs₀⟩
  have hTe : T.Nonempty := ⟨f s₀, hf s₀ hs₀⟩
  have hle : S.card ≤ ∑ t ∈ T, (S.filter (fun s => f s = t)).card := by
    rw [← 𝔗                  ]
    · refine 𝖈                   fun s hs => ?_
      exact 𝓸.mpr                  ⟨f s, hf s hs, 𝒥.mpr                 ⟨hs, rfl⟩⟩
    · intro t₁ _ t₂ _ hne
      dsimp only [𝓊             ]
      rw [𝓳                   ]
      intro s hs₁ hs₂
      simp only [𝒥                ] at hs₁ hs₂
      exact hne (hs₁.2.symm.trans hs₂.2)
  have hlt : ∑ t ∈ T, (S.filter (fun s => f s = t)).card < T.card * m := by
    rw [← smul_eq_mul, ← 𝓌               ]
    exact 𝕳                             hTe fun t ht => h t ht
  have : T.card * m ≤ c * m := Nat.mul_le_mul_right m hT
  omega

theorem exists_not_isDiscreteSpectral_liftSet {d : ℕ} (N : Fin d → ℕ) (hN : ∀ j, 0 < N j)
    (A0 : Finset (Fin d → ℤ)) (hA0_ne : A0.Nonempty)
    (hA0_bnd : ∀ a ∈ A0, ∀ j, 0 ≤ a j ∧ a j < (N j : ℤ))
    (hns : ¬ IsGroupSpectral N A0) :
    ∃ M : ℕ, 0 < M ∧ ¬ IsDiscreteSpectral (liftSet N M A0) := by
  let Φ (ξ : Fin d → ℝ) : ℂ := ∑ a ∈ A0, cexp (dot ξ (fun j => (a j : ℝ)))
  have hΦ_cont : Continuous Φ := by
    unfold Φ dot
    exact continuous_finsetSum A0 fun a _ =>
      continuous_cexp.comp (continuous_finsetSum 𝒪           fun j _ =>
        (continuous_apply j).mul (continuous_const (y := (a j : ℝ))))
  let γ (q₁ q₂ : ∀ j, Fin (N j)) : Fin d → ℝ :=
    fun j => (((q₁ j : ℤ) - (q₂ j : ℤ)) : ℝ) / (N j : ℝ)
  let pairs : Finset ((∀ j, Fin (N j)) × (∀ j, Fin (N j))) :=
    𝒪.filter           (fun p => Φ (γ p.1 p.2) ≠ 0)
  have h_delta : ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ pairs, ∀ ξ : Fin d → ℝ, (∀ j, |ξ j - γ p.1 p.2 j| < δ) → Φ ξ ≠ 0 := by
    have h_each : ∀ p : (∀ j, Fin (N j)) × (∀ j, Fin (N j)), ∃ δ : ℝ, 0 < δ ∧
        (p ∈ pairs → ∀ ξ : Fin d → ℝ, dist ξ (γ p.1 p.2) < δ → Φ ξ ≠ 0) := by
      intro p
      by_cases hp : p ∈ pairs
      · have hne : Φ (γ p.1 p.2) ≠ 0 := (𝒥.mp                 hp).2
        have hopen : IsOpen {ξ : Fin d → ℝ | Φ ξ ≠ 0} :=
          isOpen_ne.preimage hΦ_cont
        rcases Metric.isOpen_iff.mp hopen (γ p.1 p.2) hne with ⟨δ, hδ, hball⟩
        exact ⟨δ, hδ, fun _ ξ hdist => hball hdist⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hp h)⟩
    choose δf hδf_pos hδf_ball using h_each
    by_cases hp_ne : pairs.Nonempty
    · let δ := pairs.inf' hp_ne δf
      have hδ_pos : 0 < δ := (𝖄                  hp_ne).mpr fun p _ => hδf_pos p
      refine ⟨δ, hδ_pos, fun p hp ξ hξ => ?_⟩
      apply hδf_ball p hp ξ
      have hle : δ ≤ δf p := 𝖅              δf hp
      have hdist : dist ξ (γ p.1 p.2) < δ := by
        rw [dist_pi_lt_iff hδ_pos]
        intro j
        simpa [𝖓           ] using hξ j
      exact lt_of_lt_of_le hdist hle
    · refine ⟨1, zero_lt_one, fun p hp => False.elim (hp_ne ⟨p, hp⟩)⟩
  rcases h_delta with ⟨δ, hδ_pos, hδ_prop⟩
  rcases exists_nat_one_div_lt hδ_pos with ⟨M0, hM0⟩
  let M : ℕ := M0 + 1
  have hM_pos : 0 < M := 𝔾            M0
  have hM_lt : (1 : ℝ) / (M : ℝ) < δ := by simpa [M] using hM0
  refine ⟨M, hM_pos, ?_⟩
  rintro ⟨S, hS_card, hS_orth⟩
  have hS_fract : ∃ S' : Finset (Fin d → ℝ), S'.card = M ^ d * A0.card ∧
      (∀ s ∈ S', ∀ j, 0 ≤ s j ∧ s j < 1) ∧
      (∀ s₁ ∈ S', ∀ s₂ ∈ S', s₁ ≠ s₂ →
        ∑ a ∈ liftSet N M A0, cexp (dot (s₁ - s₂) (fun j => (a j : ℝ))) = 0) := by
    let fractVec (s : Fin d → ℝ) : Fin d → ℝ := fun j => 𝔱         (s j)
    refine ⟨S.image fractVec, ?_, ?_, ?_⟩
    · rw [𝒷                         ]
      · rw [hS_card, card_liftSet N M A0 hA0_bnd]
      · intro s₁ hs₁ s₂ hs₂ heq
        by_contra hne
        have hzero := hS_orth s₁ hs₁ s₂ hs₂ hne
        have hint : ∀ j, ∃ m : ℤ, s₁ j - s₂ j = (m : ℝ) := by
          intro j
          have hj := congrFun heq j
          simp only [fractVec, 𝔱        ] at hj
          refine ⟨⌊s₁ j⌋ - ⌊s₂ j⌋, ?_⟩
          push_cast
          linarith
        choose m hm using hint
        have hsum1 : ∑ a ∈ liftSet N M A0, cexp (dot (s₁ - s₂) (fun j => (a j : ℝ))) =
            ((liftSet N M A0).card : ℂ) := by
          trans ∑ _a ∈ liftSet N M A0, (1 : ℂ)
          · refine 𝒢                rfl fun a _ => ?_
            have hdot : dot (s₁ - s₂) (fun j => (a j : ℝ)) =
                ((∑ j : Fin d, m j * a j : ℤ) : ℝ) := by
              simp only [dot, Pi.sub_apply]
              push_cast
              refine 𝒢                rfl fun j _ => ?_
              rw [hm j]
            rw [hdot, cexp_int]
          · simp
        rw [hsum1] at hzero
        have hpos : 0 < (liftSet N M A0).card := (liftSet_nonempty N hM_pos hA0_ne).card_pos
        exact (𝒰.mpr                hpos.ne') hzero
    · intro s hs j
      rcases 𝒵.mp                hs with ⟨s₀, _, rfl⟩
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · intro s₁ hs₁ s₂ hs₂ hne
      rcases 𝒵.mp                hs₁ with ⟨t₁, ht₁, rfl⟩
      rcases 𝒵.mp                hs₂ with ⟨t₂, ht₂, rfl⟩
      have htne : t₁ ≠ t₂ := fun h => hne (congrArg fractVec h)
      have hzero := hS_orth t₁ ht₁ t₂ ht₂ htne
      have h_eq : ∑ a ∈ liftSet N M A0, cexp (dot (fractVec t₁ - fractVec t₂) (fun j => (a j : ℝ))) =
          ∑ a ∈ liftSet N M A0, cexp (dot (t₁ - t₂) (fun j => (a j : ℝ))) := by
        refine 𝒢                rfl fun a _ => ?_
        have hdiff : dot (fractVec t₁ - fractVec t₂) (fun j => (a j : ℝ)) =
            dot (t₁ - t₂) (fun j => (a j : ℝ)) +
              ((∑ j : Fin d, (⌊t₂ j⌋ - ⌊t₁ j⌋) * a j : ℤ) : ℝ) := by
          simp only [dot, Pi.sub_apply, fractVec, 𝔱        ]
          push_cast
          rw [← 𝒯                     ]
          refine 𝒢                rfl fun j _ => ?_
          ring
        rw [hdiff, cexp_add_int]
      rw [h_eq, hzero]
  rcases hS_fract with ⟨S', hS'_card, hS'_bnd, hS'_orth⟩
  let qf (s : Fin d → ℝ) (j : Fin d) : Fin (N j) :=
    ⟨Nat.min (⌊(M * N j : ℝ) * s j⌋.toNat / M) (N j - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (hN j) zero_lt_one)⟩
  let rf (s : Fin d → ℝ) (j : Fin d) : Fin M :=
    ⟨⌊(M * N j : ℝ) * s j⌋.toNat % M, Nat.mod_lt _ hM_pos⟩
  have h_decomp : ∀ s ∈ S', ∀ j : Fin d,
      ∃ u : ℝ, 0 ≤ u ∧ u < 1 / ((M : ℝ) * (N j : ℝ)) ∧
        s j = ((qf s j : ℕ) : ℝ) / (N j : ℝ) +
          ((rf s j : ℕ) : ℝ) / ((M : ℝ) * (N j : ℝ)) + u := by
    intro s hs j
    have hsj := hS'_bnd s hs j
    have hMN_pos : (0 : ℝ) < (M : ℝ) * (N j : ℝ) := by
      exact mul_pos (𝓁.mpr            hM_pos) (𝓁.mpr            (hN j))
    let k : ℕ := ⌊(M * N j : ℝ) * s j⌋.toNat
    have hk_nonneg : (0 : ℤ) ≤ ⌊(M * N j : ℝ) * s j⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hMN_pos.le hsj.1)
    have hk_cast : (k : ℝ) = (⌊(M * N j : ℝ) * s j⌋ : ℝ) := by
      dsimp [k]
      exact_mod_cast Int.toNat_of_nonneg hk_nonneg
    have hk_lt : k < M * N j := by
      have h1 : (k : ℝ) < ((M * N j : ℕ) : ℝ) := by
        rw [hk_cast]
        have hfl := 𝓢            ((M * N j : ℝ) * s j)
        have hmul : (M * N j : ℝ) * s j < (M * N j : ℝ) * 1 :=
          mul_lt_mul_of_pos_left hsj.2 hMN_pos
        push_cast
        linarith
      exact_mod_cast h1
    have hq_lt : k / M < N j := (Nat.div_lt_iff_lt_mul hM_pos).mpr (by simpa [mul_comm] using hk_lt)
    have hqf_eq : (qf s j : ℕ) = k / M := by
      simp only [qf, k]
      exact Nat.min_eq_left (Nat.le_pred_of_lt hq_lt)
    have hrf_eq : (rf s j : ℕ) = k % M := rfl
    have hk_eq : k = (k / M) * M + k % M := (Nat.div_add_mod' k M).symm
    refine ⟨s j - (k : ℝ) / ((M : ℝ) * (N j : ℝ)), ?_, ?_, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ hMN_pos, mul_comm (s j)]
      rw [hk_cast]
      exact 𝓢            _
    · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hMN_pos]
      rw [hk_cast, mul_comm (s j), add_comm 1]
      exact 𝓍                    _
    · rw [hqf_eq, hrf_eq]
      have hkR : (k : ℝ) = ((k / M : ℕ) : ℝ) * (M : ℝ) + ((k % M : ℕ) : ℝ) := by
        exact_mod_cast hk_eq
      have hM0 : (M : ℝ) ≠ 0 := 𝒰.mpr                hM_pos.ne'
      have hN0 : (N j : ℝ) ≠ 0 := 𝒰.mpr                (hN j).ne'
      have : (k : ℝ) / ((M : ℝ) * (N j : ℝ)) =
          ((k / M : ℕ) : ℝ) / (N j : ℝ) + ((k % M : ℕ) : ℝ) / ((M : ℝ) * (N j : ℝ)) := by
        rw [hkR]
        field_simp [hM0, hN0]
      linarith
  have h_pig := finset_pigeonhole S' rf (𝒪           : Finset (Fin d → Fin M))
    (fun _ _ => 𝒦               _) (M ^ d) A0.card (pow_pos hM_pos d) hA0_ne.card_pos
    (by simp [𝒿              ]) (by rw [hS'_card])
  rcases h_pig with ⟨r₀, _, hr₀_card⟩
  let S_star : Finset (Fin d → ℝ) := S'.filter (fun s => rf s = r₀)
  have h_lift_inj : 𝔰         (fun p : (Fin d → ℤ) × (Fin d → Fin M) =>
      fun j => p.1 j + (N j : ℤ) * (p.2 j : ℤ)) ↑(A0 ×ˢ (𝒪           : Finset (Fin d → Fin M))) := by
    intro p hp q hq heq
    rw [𝔭             , 𝒳                 ] at hp hq
    ext j
    · have hj := congrFun heq j
      have hpj := hA0_bnd p.1 hp.1 j
      have hqj := hA0_bnd q.1 hq.1 j
      have hmod : (p.1 j + (N j : ℤ) * (p.2 j : ℤ)) % (N j : ℤ) =
          (q.1 j + (N j : ℤ) * (q.2 j : ℤ)) % (N j : ℤ) := congrArg (· % (N j : ℤ)) hj
      rw [𝒱                         , 𝒱                         ,
        𝒻                 hpj.1 hpj.2, 𝒻                 hqj.1 hqj.2] at hmod
      exact hmod
    · have hj := congrFun heq j
      have hpj := hA0_bnd p.1 hp.1 j
      have hqj := hA0_bnd q.1 hq.1 j
      have h1 : p.1 j = q.1 j := by
        have hmod : (p.1 j + (N j : ℤ) * (p.2 j : ℤ)) % (N j : ℤ) =
            (q.1 j + (N j : ℤ) * (q.2 j : ℤ)) % (N j : ℤ) := congrArg (· % (N j : ℤ)) hj
        rw [𝒱                         , 𝒱                         ,
          𝒻                 hpj.1 hpj.2, 𝒻                 hqj.1 hqj.2] at hmod
        exact hmod
      have hNj : (N j : ℤ) ≠ 0 := by omega
      have h2 : (p.2 j : ℤ) = (q.2 j : ℤ) := by
        have : (N j : ℤ) * (p.2 j : ℤ) = (N j : ℤ) * (q.2 j : ℤ) := by linarith
        exact mul_left_cancel₀ hNj this
      have h2' : (p.2 j : ℕ) = (q.2 j : ℕ) := by exact_mod_cast h2
      exact h2'
  have h_pair_orth : ∀ s₁ ∈ S_star, ∀ s₂ ∈ S_star, s₁ ≠ s₂ →
      Φ (γ (qf s₁) (qf s₂)) = 0 := by
    intro s₁ hs₁ s₂ hs₂ hne
    have hs₁' := 𝒥.mp                 hs₁
    have hs₂' := 𝒥.mp                 hs₂
    choose u₁ hu₁_nonneg hu₁_lt hu₁_eq using h_decomp s₁ hs₁'.1
    choose u₂ hu₂_nonneg hu₂_lt hu₂_eq using h_decomp s₂ hs₂'.1
    have h_orth := hS'_orth s₁ hs₁'.1 s₂ hs₂'.1 hne
    have h_factor : ∑ a ∈ liftSet N M A0, cexp (dot (s₁ - s₂) (fun j => (a j : ℝ))) =
        Φ (s₁ - s₂) * ∏ j : Fin d, ∑ rj : Fin M, cexp ((N j : ℝ) * (s₁ j - s₂ j) * (rj : ℝ)) := by
      unfold liftSet
      rw [𝕴                h_lift_inj, 𝕰                 ]
      have h_inner : ∀ a ∈ A0,
          (∑ x : Fin d → Fin M,
            cexp (dot (s₁ - s₂) (fun j => ((a j + (N j : ℤ) * (x j : ℤ) : ℤ) : ℝ)))) =
          cexp (dot (s₁ - s₂) (fun j => (a j : ℝ))) *
            ∏ j : Fin d, ∑ rj : Fin M, cexp ((N j : ℝ) * (s₁ j - s₂ j) * (rj : ℝ)) := by
        intro a _
        have hsplit : ∀ x : Fin d → Fin M,
            cexp (dot (s₁ - s₂) (fun j => ((a j + (N j : ℤ) * (x j : ℤ) : ℤ) : ℝ))) =
            cexp (dot (s₁ - s₂) (fun j => (a j : ℝ))) *
              ∏ j : Fin d, cexp ((N j : ℝ) * (s₁ j - s₂ j) * (x j : ℝ)) := by
          intro x
          rw [← cexp_sum_eq_prod, ← cexp_add]
          congr 1
          simp only [dot, Pi.sub_apply]
          push_cast
          rw [← 𝒯                     ]
          refine 𝒢                rfl fun j _ => ?_
          ring
        simp_rw [hsplit, ← 𝓠             ]
        congr 1
        exact (𝓼                (fun j (rj : Fin M) =>
          cexp ((N j : ℝ) * (s₁ j - s₂ j) * (rj : ℝ)))).symm
      have h_all : (∑ a ∈ A0, ∑ y : Fin d → Fin M,
          cexp (dot (s₁ - s₂) (fun j => ((a j + (N j : ℤ) * (y j : ℤ) : ℤ) : ℝ)))) =
          ∑ a ∈ A0, cexp (dot (s₁ - s₂) (fun j => (a j : ℝ))) *
            ∏ j : Fin d, ∑ rj : Fin M, cexp ((N j : ℝ) * (s₁ j - s₂ j) * (rj : ℝ)) :=
        𝒢                rfl h_inner
      rw [h_all, ← 𝓜             ]
    rw [h_factor] at h_orth
    have h_geom_ne : (∏ j : Fin d, ∑ rj : Fin M, cexp ((N j : ℝ) * (s₁ j - s₂ j) * (rj : ℝ))) ≠ 0 := by
      rw [𝓬                      ]
      intro j _
      let t : ℝ := (N j : ℝ) * (u₁ j - u₂ j)
      have h_eq_t : ∀ rj : Fin M,
          cexp ((N j : ℝ) * (s₁ j - s₂ j) * (rj : ℝ)) = (cexp t) ^ (rj : ℕ) := by
        intro rj
        rw [← cexp_nat_mul]
        have hrf_eq : rf s₁ j = rf s₂ j := congrFun (hs₁'.2.trans hs₂'.2.symm) j
        have hN0 : (N j : ℝ) ≠ 0 := 𝒰.mpr                (hN j).ne'
        have harg : (N j : ℝ) * (s₁ j - s₂ j) * (rj : ℝ) = (rj : ℝ) * t +
            ((((qf s₁ j : ℤ) - (qf s₂ j : ℤ)) * (rj : ℤ) : ℤ) : ℝ) := by
          rw [hu₁_eq j, hu₂_eq j, hrf_eq]
          simp only [t]
          push_cast
          field_simp [hN0]
          ring
        rw [harg, cexp_add_int]
      simp_rw [h_eq_t, Fin.sum_univ_eq_sum_range (fun k : ℕ => (cexp t) ^ k)]
      have ht_bnd : |t| < 1 / (M : ℝ) := by
        have hNpos : (0 : ℝ) < (N j : ℝ) := 𝓁.mpr            (hN j)
        have hMpos : (0 : ℝ) < (M : ℝ) := 𝓁.mpr            hM_pos
        have hdiff : |u₁ j - u₂ j| < 1 / ((M : ℝ) * (N j : ℝ)) := by
          rw [abs_lt]
          constructor <;> linarith [hu₁_nonneg j, hu₁_lt j, hu₂_nonneg j, hu₂_lt j]
        calc |t| = (N j : ℝ) * |u₁ j - u₂ j| := by rw [abs_mul, abs_of_pos hNpos]
          _ < (N j : ℝ) * (1 / ((M : ℝ) * (N j : ℝ))) := mul_lt_mul_of_pos_left hdiff hNpos
          _ = 1 / (M : ℝ) := by field_simp [hNpos.ne']
      by_cases ht0 : t = 0
      · rw [ht0, cexp_zero]
        simp [hM_pos.ne']
      · have ht_lt1 : |t| < 1 := by
          have hM1 : (1 : ℝ) / (M : ℝ) ≤ 1 := by
            rw [div_le_one (𝓁.mpr            hM_pos)]
            exact_mod_cast hM_pos
          exact ht_bnd.trans_le hM1
        have hcexp_ne1 : cexp t ≠ 1 := by
          intro h1
          rw [cexp_eq_one_iff] at h1
          rcases h1 with ⟨n, hn_eq⟩
          have hn_real : |(n : ℝ)| < 1 := by rwa [← hn_eq]
          have hn : |n| < 1 := by exact_mod_cast hn_real
          have hn0 : n = 0 := 𝓻.mp                  hn
          rw [hn0, 𝔹            ] at hn_eq
          exact ht0 hn_eq
        rw [geom_sum_eq hcexp_ne1]
        refine div_ne_zero ?_ (sub_ne_zero.mpr hcexp_ne1)
        intro hpow
        have h1 : (cexp t) ^ M = 1 := sub_eq_zero.mp hpow
        rw [← cexp_nat_mul, cexp_eq_one_iff] at h1
        rcases h1 with ⟨n, hn⟩
        have hn_lt : |(M : ℝ) * t| < 1 := by
          have hMpos : (0 : ℝ) < (M : ℝ) := 𝓁.mpr            hM_pos
          rw [abs_mul, abs_of_pos hMpos]
          calc (M : ℝ) * |t| < (M : ℝ) * (1 / (M : ℝ)) := mul_lt_mul_of_pos_left ht_bnd hMpos
            _ = 1 := mul_one_div_cancel hMpos.ne'
        rw [hn] at hn_lt
        have hn0 : n = 0 := 𝓻.mp                  (by exact_mod_cast hn_lt)
        rw [hn0, 𝔹            ] at hn
        exact ht0 ((mul_eq_zero.mp hn).resolve_left (𝒰.mpr                hM_pos.ne'))
    have hPhi0 : Φ (s₁ - s₂) = 0 := (mul_eq_zero.mp h_orth).resolve_right h_geom_ne
    by_contra hp_mem
    have hp_pairs : (qf s₁, qf s₂) ∈ pairs := 𝒥.mpr                 ⟨𝒦               _, hp_mem⟩
    refine hδ_prop (qf s₁, qf s₂) hp_pairs (s₁ - s₂) ?_ hPhi0
    intro j
    have hrf_eq : rf s₁ j = rf s₂ j := congrFun (hs₁'.2.trans hs₂'.2.symm) j
    have hdiff : (s₁ - s₂) j - γ (qf s₁) (qf s₂) j = u₁ j - u₂ j := by
      simp only [Pi.sub_apply, γ]
      rw [hu₁_eq j, hu₂_eq j, hrf_eq]
      push_cast
      ring
    rw [hdiff]
    have hN1 : (1 : ℝ) ≤ (N j : ℝ) := by exact_mod_cast hN j
    have hMpos : (0 : ℝ) < (M : ℝ) := 𝓁.mpr            hM_pos
    have hMNpos : (0 : ℝ) < (M : ℝ) * (N j : ℝ) := mul_pos hMpos (by linarith)
    have hu_abs : |u₁ j - u₂ j| < 1 / ((M : ℝ) * (N j : ℝ)) := by
      rw [abs_lt]
      constructor <;> linarith [hu₁_nonneg j, hu₁_lt j, hu₂_nonneg j, hu₂_lt j]
    have hdiv_le : 1 / ((M : ℝ) * (N j : ℝ)) ≤ 1 / (M : ℝ) := by
      gcongr
      simpa using mul_le_mul_of_nonneg_left hN1 hMpos.le
    exact hu_abs.trans_le (hdiv_le.trans_eq (by rfl)) |>.trans hM_lt
  have h_qf_inj : 𝔰         qf ↑S_star := by
    intro s₁ hs₁ s₂ hs₂ heq
    by_contra hne
    have h0 := h_pair_orth s₁ hs₁ s₂ hs₂ hne
    rw [heq] at h0
    have hγ0 : γ (qf s₂) (qf s₂) = 0 := by
      ext j; simp [γ]
    rw [hγ0] at h0
    have hcard0 : Φ 0 = (A0.card : ℂ) := by
      simp [Φ, dot, cexp_zero]
    rw [hcard0] at h0
    exact (𝒰.mpr                hA0_ne.card_pos.ne') h0
  have h_img_card : A0.card ≤ (S_star.image qf).card := by
    rw [𝒷                          h_qf_inj]
    exact hr₀_card
  rcases 𝖆                            h_img_card with ⟨E, hE_sub, hE_card⟩
  apply hns
  refine ⟨E, hE_card, ?_⟩
  intro e₁ he₁ e₂ he₂ hne
  rcases 𝒵.mp                (hE_sub he₁) with ⟨s₁, hs₁, rfl⟩
  rcases 𝒵.mp                (hE_sub he₂) with ⟨s₂, hs₂, rfl⟩
  have hsne : s₁ ≠ s₂ := fun h => hne (congrArg qf h)
  have h0 := h_pair_orth s₁ hs₁ s₂ hs₂ hsne
  simp only [Φ, γ, dot] at h0
  rw [← h0]
  refine 𝒢                rfl fun a _ => congrArg cexp ?_
  refine 𝒢                rfl fun j _ => by ring

/-! ## Section 6: Explicit non-spectral tile in `(ZMod 6)^5 × ZMod 15` -/

/-- Moduli vector `(6, 6, 6, 6, 6, 15)` in `ℝ^6`. -/
def N6 : Fin 6 → ℕ := ![6, 6, 6, 6, 6, 15]

lemma N6_pos : ∀ j : Fin 6, 0 < N6 j := by
  decide

/-- The 6-element tile `T = {0, e₀, e₁, e₂, e₃, e₄}` in `(ZMod 6)^5`. -/
def tVec : Fin 6 → Fin 5 → ZMod 6 :=
  ![ ![0, 0, 0, 0, 0],
     ![1, 0, 0, 0, 0],
     ![0, 1, 0, 0, 0],
     ![0, 0, 1, 0, 0],
     ![0, 0, 0, 1, 0],
     ![0, 0, 0, 0, 1] ]

/-- The 6-element Hadamard-like subset `K` in `(ZMod 6)^5` with differences in `2 * {0, 1, 2}^5`. -/
def kVec : Fin 6 → Fin 5 → ZMod 6 :=
  ![ ![0, 0, 0, 0, 0],
     ![0, 2, 2, 4, 4],
     ![2, 0, 4, 4, 2],
     ![2, 4, 0, 2, 4],
     ![4, 4, 2, 0, 2],
     ![4, 2, 4, 2, 0] ]

/-- The 15 permutations of `(1, 2, 3, 4, 5)` in `(ZMod 6)^5`. -/
def zVec : Fin 15 → Fin 5 → ZMod 6 :=
  ![ ![3, 1, 4, 2, 5],
     ![3, 1, 2, 4, 5],
     ![3, 1, 2, 5, 4],
     ![1, 3, 4, 2, 5],
     ![1, 3, 2, 4, 5],
     ![1, 3, 2, 5, 4],
     ![1, 4, 3, 2, 5],
     ![1, 4, 2, 3, 5],
     ![1, 4, 2, 5, 3],
     ![1, 2, 3, 4, 5],
     ![1, 2, 3, 5, 4],
     ![1, 2, 4, 3, 5],
     ![1, 2, 4, 5, 3],
     ![1, 2, 5, 3, 4],
     ![1, 2, 5, 4, 3] ]

lemma tVec_inj : 𝓐                  tVec := by decide
lemma kVec_inj : 𝓐                  kVec := by decide

lemma zVec_dot_tVec_bij :
    ∀ r : Fin 15, 𝓂                  (fun i : Fin 6 => ∑ j : Fin 5, zVec r j * tVec i j) := by
  decide

lemma kVec_diff_in_zVec :
    ∀ p q : Fin 6, p ≠ q → ∃ r : Fin 15, ∃ c : ZMod 6,
      ∀ j : Fin 5, kVec p j - kVec q j = c * zVec r j := by
  decide

lemma kVec_even : ∀ p : Fin 6, ∀ j : Fin 5, ∃ y : ZMod 6, kVec p j = 2 * y := by
  decide

/-- Linear functional `x ↦ ∑ j, zVec r j * x j` on `(ZMod 6)^5`. -/
def phiR (r : Fin 15) : (Fin 5 → ZMod 6) →+ ZMod 6 where
  toFun x := ∑ j : Fin 5, zVec r j * x j
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, 𝒯                     ]

/-- Subgroup `R r = ker(phiR r)` in `(ZMod 6)^5`. -/
def subR (r : Fin 15) : AddSubgroup (Fin 5 → ZMod 6) :=
  (phiR r).ker

instance (r : Fin 15) : DecidablePred (· ∈ subR r) :=
  fun x => inferInstanceAs (Decidable (phiR r x = 0))

instance (r : Fin 15) : Fintype (subR r) :=
  Subtype.fintype (fun x => phiR r x = 0)

lemma equiv_subR_prod_fin6 (r : Fin 15) :
    Nonempty ((subR r) × Fin 6 ≃ (Fin 5 → ZMod 6)) := by
  let e : Fin 6 ≃ ZMod 6 := Equiv.ofBijective _ (zVec_dot_tVec_bij r)
  refine ⟨⟨fun p => p.1.1 + tVec p.2,
    fun x => (⟨x - tVec (e.symm (phiR r x)), ?_⟩, e.symm (phiR r x)), ?_, ?_⟩⟩
  · change phiR r (x - tVec (e.symm (phiR r x))) = 0
    rw [map_sub]
    have he : phiR r (tVec (e.symm (phiR r x))) = phiR r x := by
      change e (e.symm (phiR r x)) = phiR r x
      exact e.apply_symm_apply _
    rw [he, sub_self]
  · rintro ⟨⟨y, hy⟩, i⟩
    have hy0 : phiR r y = 0 := hy
    have hphi : phiR r (y + tVec i) = e i := by
      rw [map_add, hy0, zero_add]
      rfl
    have hi : e.symm (phiR r (y + tVec i)) = i := by
      rw [hphi, e.symm_apply_apply]
    exact Prod.ext (Subtype.ext (by dsimp only; rw [hi, add_sub_cancel_right])) hi
  · intro x
    simp

lemma card_subR (r : Fin 15) : 𝒴            (subR r) = 1296 := by
  obtain ⟨e⟩ := equiv_subR_prod_fin6 r
  have hcard := 𝕏                  e
  rw [𝓒                , 𝓧               ] at hcard
  have h5 : 𝒴            (Fin 5 → ZMod 6) = 7776 := by
    simp [𝒿              , 𝓵        ]
  rw [h5] at hcard
  omega

/-- Character pairing on `(ZMod 6)^5`. -/
noncomputable def chi5 (ξ x : Fin 5 → ZMod 6) : ℂ :=
  cexp (∑ j : Fin 5, ((ξ j).val : ℝ) * ((x j).val : ℝ) / 6)

lemma chi5_add (ξ x y : Fin 5 → ZMod 6) :
    chi5 ξ (x + y) = chi5 ξ x * chi5 ξ y := by
  unfold chi5
  rw [← cexp_add]
  have hmod : ∀ j : Fin 5, ∃ q : ℤ,
      (((x + y) j).val : ℤ) = ((x j).val : ℤ) + ((y j).val : ℤ) + 6 * q := by
    intro j
    have hm : (((x + y) j).val : ℤ) ≡ ((x j).val : ℤ) + ((y j).val : ℤ) [ZMOD 6] := by
      rw [𝔏        ]
      refine (𝓋                           _ _ 6).mp ?_
      push_cast
      simp
    exact 𝓪.mp                 hm.symm |> fun ⟨q, hq⟩ => ⟨q, by linarith⟩
  choose q hq using hmod
  have hlin : (∑ j : Fin 5, ((ξ j).val : ℝ) * (((x + y) j).val : ℝ) / 6) =
      (∑ j : Fin 5, ((ξ j).val : ℝ) * ((x j).val : ℝ) / 6) +
        (∑ j : Fin 5, ((ξ j).val : ℝ) * ((y j).val : ℝ) / 6) +
        ((∑ j : Fin 5, ((ξ j).val : ℤ) * q j : ℤ) : ℝ) := by
    rw [← 𝒯                     ]
    push_cast
    rw [← 𝒯                     ]
    refine 𝒢                rfl fun j _ => ?_
    have hqR : (((x + y) j).val : ℝ) = ((x j).val : ℝ) + ((y j).val : ℝ) + 6 * (q j : ℝ) := by
      exact_mod_cast hq j
    rw [hqR]
    ring
  rw [hlin, cexp_add_int]

lemma chi5_eq_one_of_mul_zVec (r : Fin 15) (c : ZMod 6) (ξ : Fin 5 → ZMod 6)
    (hξ : ∀ j : Fin 5, ξ j = c * zVec r j) {x : Fin 5 → ZMod 6} (hx : x ∈ subR r) :
    chi5 ξ x = 1 := by
  unfold chi5
  rw [cexp_eq_one_iff]
  have hsum0 : (∑ j : Fin 5, ξ j * x j) = 0 := by
    simp_rw [hξ, mul_assoc, ← 𝓠             ]
    have hx0 : phiR r x = 0 := hx
    change c * phiR r x = 0
    rw [hx0, mul_zero]
  have hdvd : ((6 : ℕ) : ℤ) ∣ ∑ j : Fin 5, ((ξ j).val : ℤ) * ((x j).val : ℤ) := by
    rw [← 𝖌                                ]
    push_cast
    simpa using hsum0
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hqR : (∑ j : Fin 5, ((ξ j).val : ℝ) * ((x j).val : ℝ)) = 6 * (q : ℝ) := by
    exact_mod_cast hq
  rw [← 𝕷             , hqR]
  ring

lemma sum_chi5_subR (r : Fin 15) (ξ : Fin 5 → ZMod 6) :
    (∑ x : subR r, chi5 ξ x.1) = 1296 ∨ (∑ x : subR r, chi5 ξ x.1) = 0 := by
  by_cases hall : ∀ x : subR r, chi5 ξ x.1 = 1
  · left
    simp_rw [hall]
    simp [card_subR r]
  · right
    push Not at hall
    rcases hall with ⟨x₀, hx₀⟩
    have hshift : (∑ x : subR r, chi5 ξ (x₀ + x).1) = ∑ x : subR r, chi5 ξ x.1 :=
      Equiv.sum_comp (Equiv.addLeft x₀) (fun x : subR r => chi5 ξ x.1)
    have hmul : (∑ x : subR r, chi5 ξ (x₀ + x).1) = chi5 ξ x₀.1 * ∑ x : subR r, chi5 ξ x.1 := by
      simp_rw [AddSubgroup.coe_add, chi5_add, ← 𝓠             ]
    have hdiff : (chi5 ξ x₀.1 - 1) * ∑ x : subR r, chi5 ξ x.1 = 0 := by
      rw [sub_mul, one_mul, ← hmul, hshift, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hx₀)

/-- Map `(x, r) ∈ (ZMod 6)^5 × Fin 15` into `Fin 6 → ℤ`. -/
def toZ6 (x : Fin 5 → ZMod 6) (r : Fin 15) : Fin 6 → ℤ :=
  Fin.snoc (fun j => ((x j).val : ℤ)) (r.1 : ℤ)

/-- Underlying set of the explicit non-spectral tile `A0`. -/
def A0_set : Set (Fin 6 → ℤ) :=
  {a | ∃ x : Fin 5 → ZMod 6, ∃ r : Fin 15, x ∈ subR r ∧ toZ6 x r = a}

lemma A0_set_finite : A0_set.Finite :=
  ((Set.finite_univ : (𝓴        : Set ((Fin 5 → ZMod 6) × Fin 15)).Finite).image
    (fun p => toZ6 p.1 p.2)).subset (by
      rintro a ⟨x, r, _, rfl⟩
      exact ⟨(x, r), trivial, rfl⟩)

/-- Explicit non-spectral tile `A0` in `∏ j, {0, ..., N6 j - 1}`. -/
noncomputable def A0 : Finset (Fin 6 → ℤ) := A0_set_finite.toFinset

/-- Explicit tiling complement `B0` of size `6`. -/
def B0 : Finset (Fin 6 → ℤ) :=
  (𝒪           : Finset (Fin 6)).image (fun i => toZ6 (tVec i) ⟨0, by decide⟩)

lemma mem_A0_iff {a : Fin 6 → ℤ} :
    a ∈ A0 ↔ ∃ x : Fin 5 → ZMod 6, ∃ r : Fin 15, x ∈ subR r ∧ toZ6 x r = a :=
  A0_set_finite.mem_toFinset

lemma toZ6_inj : 𝓐                  (fun p : (Fin 5 → ZMod 6) × Fin 15 => toZ6 p.1 p.2) := by
  rintro ⟨x₁, r₁⟩ ⟨x₂, r₂⟩ heq
  have hx : x₁ = x₂ := by
    ext j
    have hj := congrFun heq (Fin.castSucc j)
    simp only [toZ6, Fin.snoc_castSucc] at hj
    have hval : (x₁ j).val = (x₂ j).val := by exact_mod_cast hj
    exact 𝔤                  6 hval
  have hr : r₁ = r₂ := by
    have hj := congrFun heq (Fin.last 5)
    simp only [toZ6, Fin.snoc_last] at hj
    exact Fin.ext (by exact_mod_cast hj)
  rw [hx, hr]

lemma A0_bnd : ∀ a ∈ A0, ∀ j : Fin 6, 0 ≤ a j ∧ a j < (N6 j : ℤ) := by
  intro a ha j
  rcases mem_A0_iff.mp ha with ⟨x, r, _, rfl⟩
  cases j using Fin.lastCases with
  | last =>
    have hN5 : N6 (Fin.last 5) = 15 := rfl
    simp only [toZ6, Fin.snoc_last]
    rw [hN5]
    omega
  | cast j' =>
    simp only [toZ6, Fin.snoc_castSucc]
    have hval : (x j').val < 6 := 𝔞           (x j')
    have hN6j : N6 (Fin.castSucc j') = 6 := by
      fin_cases j' <;> rfl
    rw [hN6j]
    omega

lemma A0_card : A0.card = 15 * 1296 := by
  classical
  have hbij : A0.card = ∑ r : Fin 15, 𝒴            (subR r) := by
    have hsum : A0.card = ∑ r : Fin 15, (A0.filter (fun a => a (Fin.last 5) = (r.1 : ℤ))).card := by
      rw [← 𝔗                  ]
      · congr 1
        ext a
        simp only [𝓸                 , 𝒦              , 𝒥                , true_and]
        constructor
        · intro ha
          rcases mem_A0_iff.mp ha with ⟨x, r, hx, rfl⟩
          exact ⟨r, mem_A0_iff.mpr ⟨x, r, hx, rfl⟩, by simp only [toZ6]; exact Fin.snoc_last _ _⟩
        · rintro ⟨r, ha, _⟩
          exact ha
      · intro r₁ _ r₂ _ hne
        dsimp only [𝓊             ]
        rw [𝓳                   ]
        intro a ha₁ ha₂
        simp only [𝒥                ] at ha₁ ha₂
        have : (r₁.1 : ℤ) = (r₂.1 : ℤ) := ha₁.2.symm.trans ha₂.2
        exact hne (Fin.ext (by exact_mod_cast this))
    rw [hsum]
    refine 𝒢                rfl fun r _ => ?_
    refine 𝔪               (fun x _ => toZ6 x.1 r) ?_ ?_ ?_ |>.symm
    · intro x _
      simp only [𝒥                , mem_A0_iff, toZ6, Fin.snoc_last]
      exact ⟨⟨x.1, r, x.2, rfl⟩, trivial⟩
    · intro x₁ _ x₂ _ heq
      exact Subtype.ext (congrArg Prod.fst (toZ6_inj (a₁ := (x₁.1, r)) (a₂ := (x₂.1, r)) heq))
    · intro a ha
      simp only [𝒥                , mem_A0_iff] at ha
      rcases ha.1 with ⟨x, r', hx, rfl⟩
      have hr' : r' = r := Fin.ext (by
        have hlast := ha.2
        simp only [toZ6, Fin.snoc_last] at hlast
        exact_mod_cast hlast)
      subst hr'
      exact ⟨⟨x, hx⟩, 𝒦               _, rfl⟩
  rw [hbij]
  simp_rw [card_subR]
  simp

lemma A0_nonempty : A0.Nonempty := by
  rw [← 𝓭              , A0_card]
  omega

lemma B0_card : B0.card = 6 := by
  unfold B0
  rw [𝒷                         ]
  · simp
  · intro i _ j _ hij
    have hp := toZ6_inj (a₁ := (tVec i, ⟨0, by decide⟩)) (a₂ := (tVec j, ⟨0, by decide⟩)) hij
    exact tVec_inj (congrArg Prod.fst hp)

lemma B0_tiling : 𝓂                  (fun p : A0 × B0 =>
    fun j : Fin 6 => ((p.1.1 j + p.2.1 j : ℤ) : ZMod (N6 j))) := by
  have : ∀ j : Fin 6, NeZero (N6 j) := fun j => ⟨(N6_pos j).ne'⟩
  have hcard_eq : 𝒴            (A0 × B0) = 𝒴            (∀ j : Fin 6, ZMod (N6 j)) := by
    rw [𝓒                , 𝒽               , 𝒽               , A0_card, B0_card, 𝒿              ]
    have hprod : (∏ j : Fin 6, 𝒴            (ZMod (N6 j))) = 15 * 1296 * 6 := by
      have h1 : (∏ j : Fin 6, 𝒴            (ZMod (N6 j))) = ∏ j : Fin 6, N6 j :=
        𝓔                 rfl fun j _ => 𝓵         _
      rw [h1]
      decide
    rw [hprod]
  rw [𝓇                                       ]
  refine ⟨?_, hcard_eq⟩
  rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
  rcases mem_A0_iff.mp ha₁ with ⟨x₁, r₁, hx₁, rfl⟩
  rcases mem_A0_iff.mp ha₂ with ⟨x₂, r₂, hx₂, rfl⟩
  have hb₁' : ∃ i₁ : Fin 6, toZ6 (tVec i₁) ⟨0, by decide⟩ = b₁ := by simpa [B0] using hb₁
  rcases hb₁' with ⟨i₁, rfl⟩
  have hb₂' : ∃ i₂ : Fin 6, toZ6 (tVec i₂) ⟨0, by decide⟩ = b₂ := by simpa [B0] using hb₂
  rcases hb₂' with ⟨i₂, rfl⟩
  change phiR r₁ x₁ = 0 at hx₁
  change phiR r₂ x₂ = 0 at hx₂
  have hr_eq : r₁ = r₂ := by
    have hj := congrFun heq (Fin.last 5)
    dsimp only at hj
    have hN5 : N6 (Fin.last 5) = 15 := rfl
    rw [hN5] at hj
    simp only [toZ6, Fin.snoc_last] at hj
    have hj' : ((r₁.1 : ℤ) : ZMod 15) = ((r₂.1 : ℤ) : ZMod 15) := by simpa using hj
    have hval1 : (r₁.1 : ZMod 15).val = r₁.1 := by
      simp [𝓗               , 𝓎                r₁.2]
    have hval2 : (r₂.1 : ZMod 15).val = r₂.1 := by
      simp [𝓗               , 𝓎                r₂.2]
    have := congrArg 𝔶        hj'
    simp only [𝔳               ] at this
    rw [hval1, hval2] at this
    exact Fin.ext this
  subst hr_eq
  have hx_sum : x₁ + tVec i₁ = x₂ + tVec i₂ := by
    ext j'
    have hj := congrFun heq (Fin.castSucc j')
    dsimp only at hj
    have hN6j : N6 (Fin.castSucc j') = 6 := by fin_cases j' <;> rfl
    rw [hN6j] at hj
    simp only [toZ6, Fin.snoc_castSucc, Int.cast_add, 𝔳               , 𝓱                    ] at hj
    exact hj
  have hphi : phiR r₁ (tVec i₁) = phiR r₁ (tVec i₂) := by
    have := congrArg (phiR r₁) hx_sum
    rw [map_add, map_add, hx₁, hx₂, zero_add, zero_add] at this
    exact this
  have hi_eq : i₁ = i₂ := (zVec_dot_tVec_bij r₁).1 hphi
  subst hi_eq
  have hx_eq : x₁ = x₂ := add_right_cancel hx_sum
  subst hx_eq
  rfl

lemma A0_sum_eq_sum_subR (e₁ e₂ : ∀ j : Fin 6, Fin (N6 j))
    (h5 : e₁ (Fin.last 5) = e₂ (Fin.last 5)) :
    (∑ a ∈ A0, cexp (∑ j : Fin 6, (((e₁ j : ℤ) - (e₂ j : ℤ)) : ℝ) * (a j : ℝ) / (N6 j : ℝ))) =
      ∑ r' : Fin 15, ∑ x : subR r',
        chi5 (fun j => ((e₁ (Fin.castSucc j)).1 : ZMod 6) - ((e₂ (Fin.castSucc j)).1 : ZMod 6)) x.1 := by
  classical
  let proj5 (e : ∀ j : Fin 6, Fin (N6 j)) : Fin 5 → ZMod 6 :=
    fun j => ((e (Fin.castSucc j)).1 : ZMod 6)
  have hpart : (∑ a ∈ A0, cexp (∑ j : Fin 6, (((e₁ j : ℤ) - (e₂ j : ℤ)) : ℝ) * (a j : ℝ) / (N6 j : ℝ))) =
      ∑ r' : Fin 15, ∑ a ∈ A0.filter (fun a => a (Fin.last 5) = (r'.1 : ℤ)),
        cexp (∑ j : Fin 6, (((e₁ j : ℤ) - (e₂ j : ℤ)) : ℝ) * (a j : ℝ) / (N6 j : ℝ)) := by
    rw [← 𝕹                 ]
    · congr 1
      ext a
      simp only [𝓸                 , 𝒦              , 𝒥                , true_and]
      constructor
      · intro ha
        rcases mem_A0_iff.mp ha with ⟨x, r', hx, rfl⟩
        exact ⟨r', mem_A0_iff.mpr ⟨x, r', hx, rfl⟩, by simp only [toZ6]; exact Fin.snoc_last _ _⟩
      · rintro ⟨r', ha, _⟩
        exact ha
    · intro r₁ _ r₂ _ hne'
      dsimp only [𝓊             ]
      rw [𝓳                   ]
      intro a ha₁ ha₂
      simp only [𝒥                ] at ha₁ ha₂
      have : (r₁.1 : ℤ) = (r₂.1 : ℤ) := ha₁.2.symm.trans ha₂.2
      exact hne' (Fin.ext (by exact_mod_cast this))
  rw [hpart]
  refine 𝒢                rfl fun r' _ => ?_
  refine 𝕸              (fun x _ => toZ6 x.1 r') ?_ ?_ ?_ ?_ |>.symm
  · intro x _
    simp only [𝒥                , mem_A0_iff, toZ6, Fin.snoc_last]
    exact ⟨⟨x.1, r', x.2, rfl⟩, trivial⟩
  · intro x₁ _ x₂ _ heq
    exact Subtype.ext (congrArg Prod.fst (toZ6_inj (a₁ := (x₁.1, r')) (a₂ := (x₂.1, r')) heq))
  · intro a ha
    simp only [𝒥                , mem_A0_iff] at ha
    rcases ha.1 with ⟨x, r'', hx, rfl⟩
    have hr'' : r'' = r' := Fin.ext (by
      have hlast := ha.2
      simp only [toZ6, Fin.snoc_last] at hlast
      exact_mod_cast hlast)
    subst hr''
    exact ⟨⟨x, hx⟩, 𝒦               _, rfl⟩
  · intro x _
    rw [Fin.sum_univ_castSucc]
    simp only [toZ6, Fin.snoc_last, Fin.snoc_castSucc]
    rw [h5, sub_self]
    simp only [zero_mul, zero_div, add_zero]
    have h_each : ∀ j' : Fin 5, ∃ q : ℤ,
        ((e₁ (Fin.castSucc j') : ℤ) - (e₂ (Fin.castSucc j') : ℤ)) =
          (((proj5 e₁ - proj5 e₂) j').val : ℤ) + 6 * q := by
      intro j'
      have hmod : ((e₁ (Fin.castSucc j') : ℤ) - (e₂ (Fin.castSucc j') : ℤ)) ≡
          (((proj5 e₁ - proj5 e₂) j').val : ℤ) [ZMOD 6] := by
        rw [𝔏        ]
        refine (𝓋                           _ _ 6).mp ?_
        simp [proj5]
      exact 𝓪.mp                 hmod.symm |> fun ⟨q, hq⟩ => ⟨q, by linarith⟩
    choose q hq using h_each
    have hN6j : ∀ j' : Fin 5, (N6 (Fin.castSucc j') : ℝ) = 6 := fun j' => by
      fin_cases j' <;> rfl
    have hlin : (∑ j' : Fin 5, (((e₁ (Fin.castSucc j') : ℤ) - (e₂ (Fin.castSucc j') : ℤ)) : ℝ) *
          (((x.1 j').val : ℤ) : ℝ) / (N6 (Fin.castSucc j') : ℝ)) =
        ∑ j' : Fin 5, ((((proj5 e₁ - proj5 e₂) j').val : ℤ) : ℝ) * ((x.1 j').val : ℝ) / 6 +
          ((∑ j' : Fin 5, q j' * ((x.1 j').val : ℤ) : ℤ) : ℝ) := by
      push_cast
      rw [← 𝒯                     ]
      refine 𝒢                rfl fun j' _ => ?_
      rw [hN6j j']
      have hqR : (((e₁ (Fin.castSucc j') : ℕ) : ℝ) - ((e₂ (Fin.castSucc j') : ℕ) : ℝ)) =
          ((((proj5 e₁ - proj5 e₂) j').val : ℕ) : ℝ) + 6 * (q j' : ℝ) := by
        exact_mod_cast hq j'
      rw [hqR]
      ring
    rw [hlin, cexp_add_int]
    rfl

lemma card_FP_even :
    (𝒪.filter           (fun x : Fin 5 → ZMod 6 => ∀ j : Fin 5, ∃ y : ZMod 6, x j = 2 * y)).card = 243 := by
  let FP : Finset (Fin 5 → ZMod 6) :=
    𝒪.filter           (fun x : Fin 5 → ZMod 6 => ∀ j : Fin 5, ∃ y : ZMod 6, x j = 2 * y)
  let emb3 : (Fin 5 → ZMod 3) → (Fin 5 → ZMod 6) := fun z j => 2 * ((z j).val : ZMod 6)
  have hemb_inj : 𝓐                  emb3 := by
    intro z₁ z₂ heq
    ext j
    have hj := congrFun heq j
    have hval := congrArg 𝔶        hj
    have hz₁ : (z₁ j).val < 3 := 𝔞           _
    have hz₂ : (z₂ j).val < 3 := 𝔞           _
    have h1 : 2 * (z₁ j).val < 6 := by omega
    have h2 : 2 * (z₂ j).val < 6 := by omega
    have hcast : ∀ n : ℕ, (2 * (n : ZMod 6)).val = (2 * n) % 6 := by
      intro n
      rw [show (2 : ZMod 6) * (n : ZMod 6) = ((2 * n : ℕ) : ZMod 6) by push_cast; rfl]
      exact 𝓗                6 (2 * n)
    simp only [emb3] at hval
    rw [hcast, hcast, 𝓎                h1, 𝓎                h2] at hval
    have : (z₁ j).val = (z₂ j).val := by omega
    exact 𝔤                  3 this
  have hFP_eq : FP = (𝒪           : Finset (Fin 5 → ZMod 3)).image emb3 := by
    ext x
    simp only [FP, 𝒥                , 𝒦              , true_and, 𝒵               ]
    constructor
    · intro hx
      choose y hy using hx
      refine ⟨fun j => ((y j).val : ZMod 3), ?_⟩
      ext j
      have hyj : (2 : ZMod 6) * (((y j).val : ZMod 3).val : ZMod 6) = 2 * y j := by
        have hval : ((y j).val : ZMod 3).val = (y j).val % 3 := 𝓗                3 (y j).val
        rw [hval]
        have hmod : (2 : ZMod 6) * ((y j).val % 3 : ℕ) = (2 : ZMod 6) * ((y j).val : ℕ) := by
          rw [show (2 : ZMod 6) * ((y j).val % 3 : ℕ) = ((2 * ((y j).val % 3) : ℕ) : ZMod 6) by
            push_cast; rfl]
          rw [show (2 : ZMod 6) * ((y j).val : ℕ) = ((2 * (y j).val : ℕ) : ZMod 6) by
            push_cast; rfl]
          rw [𝖋                          ]
          rw [Nat.ModEq]
          have hdiv := Nat.div_add_mod (y j).val 3
          omega
        simpa [𝓱                    ] using hmod
      dsimp only [emb3]
      rw [hyj, ← hy j]
    · rintro ⟨z, _, rfl⟩ j
      exact ⟨((z j).val : ZMod 6), rfl⟩
  change FP.card = 243
  rw [hFP_eq, 𝒷                          hemb_inj.injOn, 𝓫               , 𝒿              ]
  simp [𝓵        ]

theorem not_isGroupSpectral_A0 : ¬ IsGroupSpectral N6 A0 := by
  rintro ⟨E, hE_card, hE_orth⟩
  rw [A0_card] at hE_card
  let coord5 (e : ∀ j : Fin 6, Fin (N6 j)) : Fin 15 := e (Fin.last 5)
  have h_pig := finset_pigeonhole E coord5 (𝒪           : Finset (Fin 15))
    (fun _ _ => 𝒦               _) 15 1296 (by omega) (by omega)
    (by simp) (by omega)
  rcases h_pig with ⟨r₀, _, hr₀⟩
  let E_sub := E.filter (fun e => coord5 e = r₀)
  let proj5 (e : ∀ j : Fin 6, Fin (N6 j)) : Fin 5 → ZMod 6 :=
    fun j => ((e (Fin.castSucc j)).1 : ZMod 6)
  have hproj_inj : 𝔰         proj5 ↑E_sub := by
    intro e₁ he₁ e₂ he₂ heq
    have he₁' := 𝒥.mp                 he₁
    have he₂' := 𝒥.mp                 he₂
    ext j
    cases j using Fin.lastCases with
    | last =>
      have h5 : e₁ (Fin.last 5) = e₂ (Fin.last 5) := he₁'.2.trans he₂'.2.symm
      exact congrArg Fin.val h5
    | cast j' =>
      have hj := congrFun heq j'
      have hN6j : N6 (Fin.castSucc j') = 6 := by fin_cases j' <;> rfl
      have h1 : (e₁ (Fin.castSucc j')).1 < 6 := by rw [← hN6j]; exact (e₁ _).2
      have h2 : (e₂ (Fin.castSucc j')).1 < 6 := by rw [← hN6j]; exact (e₂ _).2
      have hval := congrArg 𝔶        hj
      simp only [proj5, 𝓗               , 𝓎                h1, 𝓎                h2] at hval
      exact hval
  let U : Finset (Fin 5 → ZMod 6) := E_sub.image proj5
  have hU_card : 1296 ≤ U.card := by
    rw [𝒷                          hproj_inj]
    exact hr₀
  have hU_orth : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ →
      ∀ r : Fin 15, ¬ ∃ c : ZMod 6, ∀ j : Fin 5, u₁ j - u₂ j = c * zVec r j := by
    intro u₁ hu₁ u₂ hu₂ hne r ⟨c, hc⟩
    rcases 𝒵.mp                hu₁ with ⟨e₁, he₁, rfl⟩
    rcases 𝒵.mp                hu₂ with ⟨e₂, he₂, rfl⟩
    have he₁' := 𝒥.mp                 he₁
    have he₂' := 𝒥.mp                 he₂
    have he_ne : e₁ ≠ e₂ := fun h => hne (congrArg proj5 h)
    have h0 := hE_orth e₁ he₁'.1 e₂ he₂'.1 he_ne
    have h5 : e₁ (Fin.last 5) = e₂ (Fin.last 5) := he₁'.2.trans he₂'.2.symm
    rw [A0_sum_eq_sum_subR e₁ e₂ h5] at h0
    have hre0 : ∑ r' : Fin 15, (∑ x : subR r', chi5 (proj5 e₁ - proj5 e₂) x.1).re = 0 := by
      have hsub : proj5 e₁ - proj5 e₂ =
          fun j => ((e₁ (Fin.castSucc j)).1 : ZMod 6) - ((e₂ (Fin.castSucc j)).1 : ZMod 6) := rfl
      rw [hsub]
      simpa using congrArg 𝕜          h0
    have hnonneg : ∀ r' : Fin 15, 0 ≤ (∑ x : subR r', chi5 (proj5 e₁ - proj5 e₂) x.1).re := by
      intro r'
      rcases sum_chi5_subR r' (proj5 e₁ - proj5 e₂) with hval | hval <;> simp [hval]
    have hall0 := (𝕵                                (fun r' _ => hnonneg r')).mp hre0
    have hr0_re := hall0 r (𝒦               r)
    have hr0_val : (∑ x : subR r, chi5 (proj5 e₁ - proj5 e₂) x.1) = 1296 := by
      have hall1 : ∀ x : subR r, chi5 (proj5 e₁ - proj5 e₂) x.1 = 1 :=
        fun x => chi5_eq_one_of_mul_zVec r c (proj5 e₁ - proj5 e₂) hc x.2
      simp_rw [hall1]
      simp [card_subR r]
    rw [hr0_val] at hr0_re
    norm_num at hr0_re
  have hinj : 𝓐                  (fun p : U × Fin 6 => p.1.1 + kVec p.2) := by
    rintro ⟨⟨u₁, hu₁⟩, p₁⟩ ⟨⟨u₂, hu₂⟩, p₂⟩ heq
    by_cases hu : u₁ = u₂
    · subst hu
      have hk := add_left_cancel heq
      have hp := kVec_inj hk
      subst hp
      rfl
    · have hp_ne : p₁ ≠ p₂ := by
        intro hp
        subst hp
        exact hu (add_right_cancel heq)
      rcases kVec_diff_in_zVec p₂ p₁ hp_ne.symm with ⟨r, c, hc⟩
      exfalso
      refine hU_orth u₁ hu₁ u₂ hu₂ hu r ⟨c, fun j => ?_⟩
      have h1 : u₁ j + kVec p₁ j = u₂ j + kVec p₂ j := congrFun heq j
      have h2 : u₁ j - u₂ j = kVec p₂ j - kVec p₁ j := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (kVec p₂ j), h1]
      rw [h2, hc j]
  have hcard_le : 𝒴            (U × Fin 6) ≤ 𝒴            (Fin 5 → ZMod 6) :=
    𝕎                            _ hinj
  have hU6 : 𝒴            (U × Fin 6) = 𝒴            (Fin 5 → ZMod 6) := by
    have h7776 : 𝒴            (Fin 5 → ZMod 6) = 7776 := by
      simp [𝒿              , 𝓵        ]
    rw [𝓒                , 𝒽               , 𝓧               ] at hcard_le ⊢
    omega
  have hbij : 𝓂                  (fun p : U × Fin 6 => p.1.1 + kVec p.2) :=
    (𝓇                                        _).mpr ⟨hinj, hU6⟩
  let UP := U.filter (fun u => ∀ j : Fin 5, ∃ y : ZMod 6, u j = 2 * y)
  let FP : Finset (Fin 5 → ZMod 6) :=
    𝒪.filter           (fun x : Fin 5 → ZMod 6 => ∀ j : Fin 5, ∃ y : ZMod 6, x j = 2 * y)
  have hP_card : FP.card = 243 := card_FP_even
  have hUP_card : UP.card * 6 = FP.card := by
    have hcard_prod : UP.card * 6 = (UP ×ˢ (𝒪           : Finset (Fin 6))).card := by
      rw [𝔖                  , 𝓫               , 𝓧               ]
    rw [hcard_prod]
    refine 𝔪               (fun p _ => p.1 + kVec p.2) ?_ ?_ ?_
    · rintro ⟨u, p⟩ hp
      rw [𝒳                 ] at hp
      have hu := (𝒥.mp                 hp.1).2
      simp only [FP, 𝒥                , 𝒦              , true_and]
      intro j
      rcases hu j with ⟨y₁, hy₁⟩
      rcases kVec_even p j with ⟨y₂, hy₂⟩
      have hu_j : u j = 2 * y₁ := hy₁
      exact ⟨y₁ + y₂, by simp only [Pi.add_apply, hu_j, hy₂, mul_add]⟩
    · rintro ⟨u₁, p₁⟩ hp₁ ⟨u₂, p₂⟩ hp₂ heq
      rw [𝒳                 ] at hp₁ hp₂
      have hu₁ := (𝒥.mp                 hp₁.1).1
      have hu₂ := (𝒥.mp                 hp₂.1).1
      have h := hinj (a₁ := (⟨u₁, hu₁⟩, p₁)) (a₂ := (⟨u₂, hu₂⟩, p₂)) heq
      exact Prod.ext (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2) h)
    · intro x hx
      simp only [FP, 𝒥                , 𝒦              , true_and] at hx
      rcases hbij.2 x with ⟨⟨⟨u, hu⟩, p⟩, rfl⟩
      refine ⟨(u, p), 𝒳.mpr                  ⟨𝒥.mpr                 ⟨hu, ?_⟩, 𝒦               p⟩, rfl⟩
      intro j
      rcases hx j with ⟨y₁, hy₁⟩
      rcases kVec_even p j with ⟨y₂, hy₂⟩
      refine ⟨y₁ - y₂, ?_⟩
      have hadd : u j + kVec p j = 2 * y₁ := hy₁
      rw [hy₂] at hadd
      calc u j = (u j + 2 * y₂) - 2 * y₂ := by ring
        _ = 2 * y₁ - 2 * y₂ := by rw [hadd]
        _ = 2 * (y₁ - y₂) := by ring
  rw [hP_card] at hUP_card
  omega

/-! ## Section 7: Continuous-to-discrete spectrality reduction on unions of unit cubes -/

section
open scoped ComplexInnerProductSpace

/-! ### 7A. Discrete orthogonality and unit-cube cardinality bound -/

lemma discrete_orth_of_abs_lt_one {d : ℕ} {X : Finset (Fin d → ℤ)} {Λ : Set (Fin d → ℝ)}
    (h_orth : ∀ l ∈ Λ, ∀ m ∈ Λ, l ≠ m →
      ∫ x in cubeUnion X, 𝒩           (((2 * Real.pi * (dot l x - dot m x) : ℝ) : ℂ) * Complex.I) = 0)
    {l m : Fin d → ℝ} (hl : l ∈ Λ) (hm : m ∈ Λ) (hne : l ≠ m)
    (hlt : ∀ j : Fin d, |l j - m j| < 1) :
    ∑ a ∈ X, cexp (dot (l - m) (fun j => (a j : ℝ))) = 0 := by
  have hint := h_orth l hl m hm hne
  have hfun : (fun x : Fin d → ℝ =>
      𝒩           (((2 * Real.pi * (dot l x - dot m x) : ℝ) : ℂ) * Complex.I)) =
      fun x => cexp (dot (l - m) x) := by
    ext x
    change cexp _ = cexp _
    congr 1
    simp only [dot, Pi.sub_apply, sub_mul, 𝒶                     ]
  rw [hfun, setIntegral_cubeUnion_cexp] at hint
  have hprod_ne : (∏ j : Fin d, I1 ((l - m) j)) ≠ 0 := by
    rw [𝓬                      ]
    intro j _
    exact I1_ne_zero_of_abs_lt_one (hlt j)
  exact (mul_eq_zero.mp hint).resolve_right hprod_ne

lemma card_le_of_discrete_orth {d : ℕ} {X : Finset (Fin d → ℤ)} (hX : X.Nonempty)
    {S : Finset (Fin d → ℝ)}
    (hS : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ →
      ∑ a ∈ X, cexp (dot (s₁ - s₂) (fun j => (a j : ℝ))) = 0) :
    S.card ≤ X.card := by
  let v : S → (X → ℂ) := fun s a => cexp (dot s.1 (fun j => (a.1 j : ℝ)))
  have hv : LinearIndependent ℂ v := by
    rw [𝕊                            ]
    intro c hc s₀
    have h0 : ∑ a : X, (∑ s : S, c s • v s) a * cexp (-dot s₀.1 (fun j => (a.1 j : ℝ))) = 0 := by
      simp only [hc, Pi.zero_apply, zero_mul, 𝔎                    ]
    have hswap : (∑ a : X, (∑ s : S, c s • v s) a * cexp (-dot s₀.1 (fun j => (a.1 j : ℝ)))) =
        ∑ s : S, c s * ∑ a ∈ X, cexp (dot (s.1 - s₀.1) (fun j => (a j : ℝ))) := by
      simp_rw [𝕻               , Pi.smul_apply, smul_eq_mul, 𝓜             ]
      rw [𝔁              ]
      refine 𝒢                rfl fun s _ => ?_
      have hterm : ∀ a : X, c s * v s a * cexp (-dot s₀.1 (fun j => (a.1 j : ℝ))) =
          c s * cexp (dot (s.1 - s₀.1) (fun j => (a.1 j : ℝ))) := by
        intro a
        rw [mul_assoc]
        congr 1
        dsimp only [v]
        rw [← cexp_add]
        congr 1
        simp only [dot, Pi.sub_apply, sub_mul, 𝒶                     ]
        ring
      simp_rw [hterm, ← 𝓠             ]
      congr 1
      exact 𝕺                 X (fun a => cexp (dot (s.1 - s₀.1) (fun j => (a j : ℝ))))
    rw [hswap] at h0
    have hsingle : (∑ s : S, c s * ∑ a ∈ X, cexp (dot (s.1 - s₀.1) (fun j => (a j : ℝ)))) =
        c s₀ * (X.card : ℂ) := by
      rw [𝓲                    s₀]
      · simp [sub_self, dot, cexp_zero]
      · intro s _ hsne
        have hne' : s.1 ≠ s₀.1 := fun h => hsne (Subtype.ext h)
        rw [hS s.1 s.2 s₀.1 s₀.2 hne', mul_zero]
      · intro hnot
        exact False.elim (hnot (𝒦               s₀))
    rw [hsingle] at h0
    exact (mul_eq_zero.mp h0).resolve_right (𝒰.mpr                hX.card_pos.ne')
  have hle := hv.fintype_card_le_finrank
  rw [Module.finrank_pi, 𝒽               , 𝒽               ] at hle
  exact hle

lemma finite_inter_intCube {d : ℕ} {X : Finset (Fin d → ℤ)} (hX : X.Nonempty)
    {Λ : Set (Fin d → ℝ)}
    (h_orth : ∀ l ∈ Λ, ∀ m ∈ Λ, l ≠ m →
      ∫ x in cubeUnion X, 𝒩           (((2 * Real.pi * (dot l x - dot m x) : ℝ) : ℂ) * Complex.I) = 0)
    (m : Fin d → ℤ) :
    (Λ ∩ intCube m).Finite ∧
      ∀ S : Finset (Fin d → ℝ), (↑S : Set (Fin d → ℝ)) ⊆ Λ ∩ intCube m → S.card ≤ X.card := by
  have hsub_le : ∀ S : Finset (Fin d → ℝ), (↑S : Set (Fin d → ℝ)) ⊆ Λ ∩ intCube m → S.card ≤ X.card := by
    intro S hS
    refine card_le_of_discrete_orth hX fun s₁ hs₁ s₂ hs₂ hne => ?_
    have h1 := hS hs₁
    have h2 := hS hs₂
    refine discrete_orth_of_abs_lt_one h_orth h1.1 h2.1 hne fun j => ?_
    have hm1 := (mem_intCube_iff.mp h1.2) j
    have hm2 := (mem_intCube_iff.mp h2.2) j
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨?_, hsub_le⟩
  by_contra hinf
  obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (X.card + 1)
  have hle := hsub_le S hSsub
  omega

lemma countable_of_finite_inter_intCube {d : ℕ} {Λ : Set (Fin d → ℝ)}
    (hfin : ∀ m : Fin d → ℤ, (Λ ∩ intCube m).Finite) :
    Λ.Countable := by
  have hunion : Λ = ⋃ m : Fin d → ℤ, Λ ∩ intCube m := by
    ext l
    simp only [𝓶             , 𝓩                ]
    constructor
    · intro hl
      refine ⟨fun j => ⌊l j⌋, hl, ?_⟩
      rw [mem_intCube_iff]
      intro j
      exact ⟨𝓢            (l j), 𝓍                    (l j)⟩
    · rintro ⟨_, hl, _⟩
      exact hl
  rw [hunion]
  exact Set.countable_iUnion fun m => (hfin m).countable

/-! ### 7B. Parseval identity on `cubeUnion X` -/

lemma parseval_cubeUnion {d : ℕ} {X : Finset (Fin d → ℤ)} (hX : X.Nonempty)
    {Λ : Set (Fin d → ℝ)}
    (h_orth : ∀ l ∈ Λ, ∀ m ∈ Λ, l ≠ m →
      ∫ x in cubeUnion X, 𝒩           (((2 * Real.pi * (dot l x - dot m x) : ℝ) : ℂ) * Complex.I) = 0)
    (h_comp : ∀ f : (Fin d → ℝ) → ℂ, MemLp f 2 ((volume : Measure (Fin d → ℝ)).restrict (cubeUnion X)) →
      (∀ l ∈ Λ, ∫ x in cubeUnion X, f x * 𝒩           (-(((2 * Real.pi * dot l x : ℝ) : ℂ) * Complex.I)) = 0) →
      f =ᵐ[(volume : Measure (Fin d → ℝ)).restrict (cubeUnion X)] 0)
    (ξ : Fin d → ℝ) :
    ∑' l : Λ, 𝒜              (∏ j : Fin d, ‖I1 (ξ j - l.1 j)‖ ^ 2) = 𝒜              (X.card : ℝ) := by
  let μ : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict (cubeUnion X)
  have : IsFiniteMeasure μ := ⟨by simp [μ, volume_cubeUnion]⟩
  let c_norm : ℝ := (𝖎         (X.card : ℝ))⁻¹
  have hc_pos : 0 < c_norm := inv_pos.mpr (𝖍.mpr             (𝓁.mpr            hX.card_pos))
  have hmem_exp : ∀ η : Fin d → ℝ,
      MemLp (fun x : Fin d → ℝ => (c_norm : ℂ) * cexp (dot η x)) 2 μ := by
    intro η
    refine MemLp.of_bound ?_ c_norm ?_
    · exact (continuous_const.mul (continuous_cexp.comp (continuous_finsetSum 𝒪           fun j _ =>
        continuous_const.mul (continuous_apply j)))).aestronglyMeasurable
    · filter_upwards with x
      simp [norm_cexp, abs_of_pos hc_pos]
  let v : Λ → Lp ℂ 2 μ := fun l => (hmem_exp l.1).toLp (fun x => (c_norm : ℂ) * cexp (dot l.1 x))
  have hv_inner : ∀ l₁ l₂ : Λ,
      ⟪v l₁, v l₂⟫ = ((c_norm ^ 2 : ℝ) : ℂ) * ∫ x in cubeUnion X, cexp (dot (l₂.1 - l₁.1) x) := by
    intro l₁ l₂
    rw [𝒸                         ]
    have hcoe1 := (hmem_exp l₁.1).coeFn_toLp
    have hcoe2 := (hmem_exp l₂.1).coeFn_toLp
    have hae : (fun x => ⟪(v l₁) x, (v l₂) x⟫) =ᵐ[μ]
        fun x => ((c_norm ^ 2 : ℝ) : ℂ) * cexp (dot (l₂.1 - l₁.1) x) := by
      filter_upwards [hcoe1, hcoe2] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, map_mul, 𝓘                  , conj_cexp]
      have hcexp : cexp (dot l₂.1 x) * cexp (-dot l₁.1 x) = cexp (dot (l₂.1 - l₁.1) x) := by
        rw [← cexp_add]
        congr 1
        simp only [dot, Pi.sub_apply, sub_mul, 𝒶                     ]
        ring
      push_cast
      calc (c_norm : ℂ) * cexp (dot l₂.1 x) * ((c_norm : ℂ) * cexp (-dot l₁.1 x))
          = ((c_norm : ℂ) ^ 2) * (cexp (dot l₂.1 x) * cexp (-dot l₁.1 x)) := by ring
        _ = ((c_norm : ℂ) ^ 2) * cexp (dot (l₂.1 - l₁.1) x) := by rw [hcexp]
    rw [integral_congr_ae hae, integral_const_mul]
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro l₁ l₂
    rw [hv_inner]
    by_cases h : l₁ = l₂
    · subst h
      rw [if_pos rfl]
      have h0 : ∫ x in cubeUnion X, cexp (dot (l₁.1 - l₁.1) x) = (X.card : ℂ) := by
        simp only [sub_self, dot, Pi.zero_apply, zero_mul, 𝔎                    , cexp_zero]
        rw [setIntegral_const, 𝔟                , mul_one, Measure.real, volume_cubeUnion,
          𝕕                     , 𝕟                     ]
      rw [h0]
      have hsq : c_norm ^ 2 * (X.card : ℝ) = 1 := by
        simp only [c_norm, inv_pow, 𝔸            (𝓈               X.card)]
        exact inv_mul_cancel₀ (𝒰.mpr                hX.card_pos.ne')
      exact_mod_cast hsq
    · rw [if_neg h]
      have hne : l₂.1 ≠ l₁.1 := fun heq => h (Subtype.ext heq.symm)
      have hint := h_orth l₂.1 l₂.2 l₁.1 l₁.2 hne
      have hfun : (fun x : Fin d → ℝ => cexp (dot (l₂.1 - l₁.1) x)) =
          fun x => 𝒩           (((2 * Real.pi * (dot l₂.1 x - dot l₁.1 x) : ℝ) : ℂ) * Complex.I) := by
        ext x
        change cexp _ = cexp _
        congr 1
        simp only [dot, Pi.sub_apply, sub_mul, 𝒶                     ]
      rw [hfun, hint, mul_zero]
  have hsp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro F hF
    have hF_orth : ∀ l ∈ Λ, ∫ x in cubeUnion X,
        F x * 𝒩           (-(((2 * Real.pi * dot l x : ℝ) : ℂ) * Complex.I)) = 0 := by
      intro l hl
      have h0 : ⟪v ⟨l, hl⟩, F⟫ = 0 := hF _ (Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩)
      rw [𝒸                         ] at h0
      have hae : (fun x => ⟪(v ⟨l, hl⟩) x, F x⟫) =ᵐ[μ]
          fun x => (c_norm : ℂ) * (F x * 𝒩           (-(((2 * Real.pi * dot l x : ℝ) : ℂ) * Complex.I))) := by
        filter_upwards [(hmem_exp l).coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, map_mul, 𝓘                  , conj_cexp]
        change F x * ((c_norm : ℂ) * cexp (-dot l x)) =
          (c_norm : ℂ) * (F x * 𝒩           (-(((2 * Real.pi * dot l x : ℝ) : ℂ) * Complex.I)))
        simp only [cexp, mul_neg, 𝔜                 , neg_mul]
        ring
      rw [integral_congr_ae hae, integral_const_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hc_pos.ne')
    have hF_zero := h_comp (⇑F) (Lp.memLp F) hF_orth
    exact Lp.ext (hF_zero.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)).symm)
  let b := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hsp
  rcases hX with ⟨a₀, ha₀⟩
  have hsub_a₀ : intCube a₀ ⊆ cubeUnion X := Set.subset_biUnion_of_mem ha₀
  let fξ : (Fin d → ℝ) → ℂ := 𝔍             (intCube a₀) (fun x => cexp (dot ξ x))
  have hfξ_mem : MemLp fξ 2 μ := by
    refine MemLp.of_bound ?_ 1 ?_
    · exact ((continuous_cexp.comp (continuous_finsetSum 𝒪           fun j _ =>
        continuous_const.mul (continuous_apply j))).aestronglyMeasurable.indicator
        (measurableSet_intCube a₀))
    · filter_upwards with x
      by_cases hx : x ∈ intCube a₀ <;> simp [fξ, hx, norm_cexp]
  let Fξ : Lp ℂ 2 μ := hfξ_mem.toLp fξ
  have hFξ_norm : ⟪Fξ, Fξ⟫ = 1 := by
    rw [𝒸                         ]
    have hae : (fun x => ⟪Fξ x, Fξ x⟫) =ᵐ[μ] 𝔍             (intCube a₀) (fun _ => (1 : ℂ)) := by
      filter_upwards [hfξ_mem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply]
      by_cases hx0 : x ∈ intCube a₀
      · simp [fξ, hx0, conj_cexp, ← cexp_add, cexp_zero]
      · simp [fξ, hx0]
    rw [integral_congr_ae hae, integral_indicator (measurableSet_intCube a₀)]
    change ∫ x in intCube a₀, (1 : ℂ) ∂((volume : Measure (Fin d → ℝ)).restrict (cubeUnion X)) = 1
    rw [setIntegral_const, 𝔟                , mul_one, Measure.real,
      Measure.restrict_apply (measurableSet_intCube a₀),
      𝔬.mpr                 hsub_a₀, volume_intCube, 𝔘                 , 𝔛                 ]
  have hb_inner : ∀ l : Λ,
      ⟪Fξ, b l⟫ * ⟪b l, Fξ⟫ =
        (((X.card : ℝ)⁻¹ * ∏ j : Fin d, ‖I1 (ξ j - l.1 j)‖ ^ 2 : ℝ) : ℂ) := by
    intro l
    have hbl : b l = v l := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hsp) l
    rw [hbl]
    have hvlF : ⟪v l, Fξ⟫ =
        (c_norm : ℂ) * cexp (dot (ξ - l.1) (fun j => (a₀ j : ℝ))) * ∏ j : Fin d, I1 (ξ j - l.1 j) := by
      rw [𝒸                         ]
      have hae : (fun x => ⟪(v l) x, Fξ x⟫) =ᵐ[μ]
          𝔍             (intCube a₀) (fun x => (c_norm : ℂ) * cexp (dot (ξ - l.1) x)) := by
        filter_upwards [(hmem_exp l.1).coeFn_toLp, hfξ_mem.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, map_mul, 𝓘                  , conj_cexp]
        by_cases hx0 : x ∈ intCube a₀
        · simp only [fξ, Set.indicator_of_mem hx0]
          have hcexp : cexp (dot ξ x) * cexp (-dot l.1 x) = cexp (dot (ξ - l.1) x) := by
            rw [← cexp_add]
            congr 1
            simp only [dot, Pi.sub_apply, sub_mul, 𝒶                     ]
            ring
          rw [← hcexp]
          ring
        · simp [fξ, hx0]
      rw [integral_congr_ae hae, integral_indicator (measurableSet_intCube a₀)]
      change ∫ x in intCube a₀, (c_norm : ℂ) * cexp (dot (ξ - l.1) x)
        ∂((volume : Measure (Fin d → ℝ)).restrict (cubeUnion X)) = _
      rw [Measure.restrict_restrict (measurableSet_intCube a₀), 𝔬.mpr                 hsub_a₀,
        integral_const_mul, setIntegral_intCube]
      have hshift : ∫ u in unitCube d, cexp (dot (ξ - l.1) (fun j => (a₀ j : ℝ) + u j)) =
          cexp (dot (ξ - l.1) (fun j => (a₀ j : ℝ))) * ∏ j : Fin d, I1 (ξ j - l.1 j) := by
        have hdot : ∀ u : Fin d → ℝ,
            cexp (dot (ξ - l.1) (fun j => (a₀ j : ℝ) + u j)) =
              cexp (dot (ξ - l.1) (fun j => (a₀ j : ℝ))) * cexp (dot (ξ - l.1) u) := by
          intro u
          rw [← cexp_add]
          congr 1
          simp only [dot, mul_add, 𝒯                     ]
        simp_rw [hdot, integral_const_mul, setIntegral_unitCube_cexp]
        rfl
      rw [hshift, mul_assoc]
    have hprod : ⟪Fξ, v l⟫ * ⟪v l, Fξ⟫ = ((‖⟪v l, Fξ⟫‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm Fξ (v l), 𝕫                ]
      push_cast
      rfl
    rw [hprod, hvlF, norm_mul, norm_mul, 𝔢                , 𝓏                   hc_pos.le,
      norm_cexp, mul_one, norm_prod, mul_pow]
    have hcsq : c_norm ^ 2 = (X.card : ℝ)⁻¹ := by
      simp only [c_norm, inv_pow, 𝔸            (𝓈               X.card)]
    rw [hcsq, 𝕽              ]
  have hsumC : HasSum (fun l : Λ => (((X.card : ℝ)⁻¹ * ∏ j : Fin d, ‖I1 (ξ j - l.1 j)‖ ^ 2 : ℝ) : ℂ)) 1 := by
    have hb := b.hasSum_inner_mul_inner Fξ Fξ
    rw [hFξ_norm] at hb
    simpa only [hb_inner] using hb
  have hsumR := (𝔯.hasSum             hsumC).mul_left (X.card : ℝ)
  have hcard_ne : (X.card : ℝ) ≠ 0 :=
    𝒰.mpr                (𝓭.mpr               ⟨a₀, ha₀⟩).ne'
  have hre_eq : ∀ l : Λ,
      (X.card : ℝ) * 𝔯             (((X.card : ℝ)⁻¹ * ∏ j : Fin d, ‖I1 (ξ j - l.1 j)‖ ^ 2 : ℝ) : ℂ) =
        ∏ j : Fin d, ‖I1 (ξ j - l.1 j)‖ ^ 2 := by
    intro l
    rw [𝔑                  , 𝓹                , mul_inv_cancel_left₀ hcard_ne]
  have hsumR' : HasSum (fun l : Λ => ∏ j : Fin d, ‖I1 (ξ j - l.1 j)‖ ^ 2) (X.card : ℝ) := by
    simp_rw [hre_eq] at hsumR
    simpa [𝔑                  ] using hsumR
  rw [← 𝓿                             (fun l => 𝓷                  fun _ _ => sq_nonneg _)
    hsumR'.summable, hsumR'.tsum_eq]

/-! ### 7C. 1D Lebesgue integral bounds for `‖I1‖ ^ 2` -/

lemma lintegral_norm_sq_I1_bessel (u : ℝ) :
    ∑' k : ℤ, 𝒜              (‖I1 (u + k)‖ ^ 2) ≤ 1 := by
  let μ1 : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)
  have : IsFiniteMeasure μ1 := ⟨by simp [μ1, 𝓮              ]⟩
  have hmem : ∀ η : ℝ, MemLp (fun x : ℝ => cexp (η * x)) 2 μ1 := by
    intro η
    refine MemLp.of_bound ((continuous_cexp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) 1 ?_
    filter_upwards with x
    simp [norm_cexp]
  let e : ℤ → Lp ℂ 2 μ1 := fun k => (hmem (-(k : ℝ))).toLp (fun x => cexp (-(k : ℝ) * x))
  let gu : Lp ℂ 2 μ1 := (hmem u).toLp (fun x => cexp (u * x))
  have he_inner : ∀ η₁ η₂ : ℝ,
      ⟪(hmem η₁).toLp (fun x => cexp (η₁ * x)), (hmem η₂).toLp (fun x => cexp (η₂ * x))⟫ =
        I1 (η₂ - η₁) := by
    intro η₁ η₂
    rw [𝒸                         ]
    have hae : (fun x => ⟪((hmem η₁).toLp (fun x => cexp (η₁ * x))) x,
          ((hmem η₂).toLp (fun x => cexp (η₂ * x))) x⟫) =ᵐ[μ1]
        fun x => cexp ((η₂ - η₁) * x) := by
      filter_upwards [(hmem η₁).coeFn_toLp, (hmem η₂).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_cexp, ← cexp_add]
      congr 1
      ring
    rw [integral_congr_ae hae]
    rfl
  have he_ortho : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    dsimp only [e]
    rw [he_inner]
    by_cases h : k₁ = k₂
    · subst h
      simp [I1_zero]
    · rw [if_neg h]
      have hne : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr h
      have harg : -(k₂ : ℝ) - -(k₁ : ℝ) = ((k₁ - k₂ : ℤ) : ℝ) := by push_cast; ring
      rw [harg]
      exact I1_int_ne_zero hne
  have hgu_norm : ‖gu‖ ^ 2 = 1 := by
    rw [← @inner_self_eq_norm_sq ℂ]
    dsimp only [gu]
    rw [he_inner, sub_self, I1_zero]
    simp
  have hbes := he_ortho.tsum_inner_products_le (x := gu)
  have hsumm := he_ortho.inner_products_summable (x := gu)
  have hterm : ∀ k : ℤ, ‖⟪e k, gu⟫‖ ^ 2 = ‖I1 (u + k)‖ ^ 2 := by
    intro k
    dsimp only [e, gu]
    rw [he_inner]
    congr 2
    ring
  simp_rw [hterm] at hbes hsumm
  rw [hgu_norm] at hbes
  rw [← 𝓿                             (fun _ => sq_nonneg _) hsumm]
  exact (𝓦                        hbes).trans_eq 𝕘                 

lemma lintegral_norm_sq_I1_le_one :
    ∫⁻ t : ℝ, 𝒜              (‖I1 t‖ ^ 2) ∂volume ≤ 1 := by
  have hpart : (𝓴        : Set ℝ) = ⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
    ext t
    simp only [Set.mem_univ, 𝓶             , 𝓨          , true_iff]
    exact ⟨⌊t⌋, 𝓢            t, 𝓍                    t⟩
  have hdisj : Pairwise (𝓊              Disjoint fun k : ℤ => Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
    intro k₁ k₂ hne
    rw [𝓊             , 𝔀                ]
    intro t ht1 ht2
    apply hne
    have h1 : k₁ < k₂ + 1 := by exact_mod_cast (ht1.1.trans_lt ht2.2)
    have h2 : k₂ < k₁ + 1 := by exact_mod_cast (ht2.1.trans_lt ht1.2)
    omega
  have hmeas : Continuous (fun t : ℝ => 𝒜              (‖I1 t‖ ^ 2)) :=
    𝓣.comp                         ((continuous_I1.norm).pow 2)
  calc ∫⁻ t : ℝ, 𝒜              (‖I1 t‖ ^ 2) ∂volume
      = ∫⁻ t in (𝓴        : Set ℝ), 𝒜              (‖I1 t‖ ^ 2) ∂volume := by
        rw [Measure.restrict_univ]
    _ = ∑' k : ℤ, ∫⁻ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), 𝒜              (‖I1 t‖ ^ 2) ∂volume := by
        rw [hpart, lintegral_iUnion (fun _ => measurableSet_Ico) hdisj]
    _ = ∑' k : ℤ, ∫⁻ u in Set.Ico (0 : ℝ) 1, 𝒜              (‖I1 (u + k)‖ ^ 2) ∂volume := by
        refine tsum_congr fun k => ?_
        have h_ind : ∀ u : ℝ,
            (Set.Ico (0 : ℝ) 1).indicator (fun t => 𝒜              (‖I1 (t + k)‖ ^ 2)) u =
              (Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator (fun t => 𝒜              (‖I1 t‖ ^ 2)) (u + k) := by
          intro u
          by_cases hu : u ∈ Set.Ico (0 : ℝ) 1
          · have huk : u + (k : ℝ) ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
              simp only [𝓨          ] at hu ⊢
              exact ⟨by linarith, by linarith⟩
            simp [hu, huk]
          · have huk : u + (k : ℝ) ∉ Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
              simp only [𝓨          ] at hu ⊢
              intro h; apply hu; exact ⟨by linarith, by linarith⟩
            simp [hu, huk]
        rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
        simp_rw [h_ind]
        exact (lintegral_add_right_eq_self
          (fun t => (Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator (fun s => 𝒜              (‖I1 s‖ ^ 2)) t)
          (k : ℝ)).symm
    _ = ∫⁻ u in Set.Ico (0 : ℝ) 1, ∑' k : ℤ, 𝒜              (‖I1 (u + k)‖ ^ 2) ∂volume := by
        exact (lintegral_tsum (fun k : ℤ => (𝓣.comp                        
          (((continuous_I1.comp (continuous_id.add continuous_const)).norm).pow 2)).aemeasurable)).symm
    _ ≤ ∫⁻ _ in Set.Ico (0 : ℝ) 1, (1 : ENNReal) ∂volume :=
        lintegral_mono fun u => lintegral_norm_sq_I1_bessel u
    _ = 1 := by simp [𝓮              ]

/-- 1D tail envelope for `‖I1‖ ^ 2` at integer offset `k`. -/
noncomputable def g1 (k : ℤ) : ℝ :=
  if |k| ≤ 1 then 1 else 1 / ((|k| - 1 : ℤ) : ℝ) ^ 2

/-- Sum of `g1` over offsets in `[-R, R)`. -/
noncomputable def G1 (R : ℕ) (m : ℤ) : ℝ :=
  ∑ j ∈ 𝒲          (-(R : ℤ)) (R : ℤ), g1 (m - j)

lemma g1_nonneg (k : ℤ) : 0 ≤ g1 k := by
  unfold g1
  split_ifs <;> positivity

lemma G1_nonneg (R : ℕ) (m : ℤ) : 0 ≤ G1 R m :=
  𝕱                 fun j _ => g1_nonneg (m - j)

lemma setLIntegral_norm_sq_I1_le_G1 (R : ℕ) (m : ℤ) (t0 : ℝ)
    (ht0 : (m : ℝ) ≤ t0 ∧ t0 < (m : ℝ) + 1) :
    ∫⁻ t in Set.Ico (-(R : ℝ)) (R : ℝ), 𝒜              (‖I1 (t - t0)‖ ^ 2) ∂volume ≤
      𝒜              (G1 R m) := by
  have hpart : Set.Ico (-(R : ℝ)) (R : ℝ) =
      ⋃ j ∈ 𝒲          (-(R : ℤ)) (R : ℤ), Set.Ico (j : ℝ) ((j : ℝ) + 1) := by
    ext t
    simp only [𝓨          , 𝓶             , 𝔃             , exists_prop]
    constructor
    · intro ⟨ht1, ht2⟩
      refine ⟨⌊t⌋, ⟨Int.le_floor.mpr (by push_cast; exact ht1), Int.floor_lt.mpr ht2⟩,
        𝓢            t, 𝓍                    t⟩
    · rintro ⟨j, ⟨hj1, hj2⟩, ht1, ht2⟩
      have hj1R : -(R : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hj2R : (j : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ (R : ℤ))
      exact ⟨hj1R.trans ht1, ht2.trans_le hj2R⟩
  have hdisj : Set.PairwiseDisjoint (↑(𝒲          (-(R : ℤ)) (R : ℤ)) : Set ℤ)
      (fun j => Set.Ico (j : ℝ) ((j : ℝ) + 1)) := by
    intro j₁ _ j₂ _ hne
    dsimp only [𝓊             ]
    rw [𝔀                ]
    intro t ht1 ht2
    apply hne
    have h1 : j₁ < j₂ + 1 := by exact_mod_cast (ht1.1.trans_lt ht2.2)
    have h2 : j₂ < j₁ + 1 := by exact_mod_cast (ht2.1.trans_lt ht1.2)
    omega
  rw [hpart, lintegral_biUnion_finset hdisj (fun _ _ => measurableSet_Ico)]
  have hterm : ∀ j ∈ 𝒲          (-(R : ℤ)) (R : ℤ),
      ∫⁻ t in Set.Ico (j : ℝ) ((j : ℝ) + 1), 𝒜              (‖I1 (t - t0)‖ ^ 2) ∂volume ≤
        𝒜              (g1 (m - j)) := by
    intro j _
    have hle_pt : ∀ t ∈ Set.Ico (j : ℝ) ((j : ℝ) + 1),
        𝒜              (‖I1 (t - t0)‖ ^ 2) ≤ 𝒜              (g1 (m - j)) := by
      intro t ht
      refine 𝓦                        ?_
      unfold g1
      split_ifs with habs
      · exact sq_le_one_iff₀ (norm_nonneg _) |>.mpr (norm_I1_le_one _)
      · have h2 : 2 ≤ |m - j| := by omega
        have hpos_den : (1 : ℝ) ≤ ((|m - j| - 1 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : (1 : ℤ) ≤ |m - j| - 1)
        have hdist_ge : ((|m - j| - 1 : ℤ) : ℝ) ≤ |t - t0| := by
          rcases le_or_gt j m with hjm | hmj
          · have habs_eq : |m - j| = m - j := abs_of_nonneg (by omega)
            rw [habs_eq]
            have h1 : (t0 - t : ℝ) ≤ |t - t0| := by rw [abs_sub_comm]; exact le_abs_self _
            have h2R : (((m - j - 1 : ℤ) : ℝ)) ≤ t0 - t := by
              push_cast
              linarith [ht0.1, ht.2]
            exact h2R.trans h1
          · have habs_eq : |m - j| = j - m := by rw [abs_sub_comm]; exact abs_of_nonneg (by omega)
            rw [habs_eq]
            have h1 : (t - t0 : ℝ) ≤ |t - t0| := le_abs_self _
            have h2R : (((j - m - 1 : ℤ) : ℝ)) ≤ t - t0 := by
              push_cast
              linarith [ht0.2, ht.1]
            exact h2R.trans h1
        have hne0 : t - t0 ≠ 0 := by
          intro heq
          rw [heq, abs_zero] at hdist_ge
          linarith
        have hnorm : ‖I1 (t - t0)‖ ≤ 1 / ((|m - j| - 1 : ℤ) : ℝ) := by
          refine (norm_I1_le_inv hne0).trans ?_
          exact one_div_le_one_div_of_le (by linarith) hdist_ge
        have hsq := sq_le_sq' (by linarith [norm_nonneg (I1 (t - t0)), hnorm]) hnorm
        simpa [one_div, inv_pow] using hsq
    calc ∫⁻ t in Set.Ico (j : ℝ) ((j : ℝ) + 1), 𝒜              (‖I1 (t - t0)‖ ^ 2) ∂volume
        ≤ ∫⁻ _ in Set.Ico (j : ℝ) ((j : ℝ) + 1), 𝒜              (g1 (m - j)) ∂volume :=
          setLIntegral_mono' measurableSet_Ico hle_pt
      _ = 𝒜              (g1 (m - j)) := by
          simp [𝓮              ]
  calc ∑ j ∈ 𝒲          (-(R : ℤ)) (R : ℤ),
        ∫⁻ t in Set.Ico (j : ℝ) ((j : ℝ) + 1), 𝒜              (‖I1 (t - t0)‖ ^ 2) ∂volume
      ≤ ∑ j ∈ 𝒲          (-(R : ℤ)) (R : ℤ), 𝒜              (g1 (m - j)) :=
        𝒹                 hterm
    _ = 𝒜              (G1 R m) :=
        (𝓆                            fun j _ => g1_nonneg (m - j)).symm

lemma tsum_inv_sq_tail (K : ℕ) (hK : 2 ≤ K) :
    ∑' n : ℕ, (if K ≤ n then 𝒜              (1 / (n : ℝ) ^ 2) else 0) ≤
      𝒜              (1 / ((K - 1 : ℕ) : ℝ)) := by
  refine 𝕔                               fun N => ?_
  have hreal : ∀ M : ℕ,
      ∑ n ∈ 𝓚            M, (if K ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) ≤
        if M ≤ K then 0 else 1 / ((K - 1 : ℕ) : ℝ) - 1 / ((M - 1 : ℕ) : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [𝕮                    ]
      by_cases hMK : M + 1 ≤ K
      · have hlt : ¬ K ≤ M := by omega
        rw [if_pos hMK, if_neg hlt]
        rw [if_pos (by omega : M ≤ K)] at ih
        linarith
      · rw [if_neg hMK]
        have hKm : K ≤ M := by omega
        rw [if_pos hKm]
        have hstep : (1 : ℝ) / (M : ℝ) ^ 2 ≤ 1 / ((M - 1 : ℕ) : ℝ) - 1 / (M : ℝ) := by
          have hM2 : 2 ≤ M := by omega
          have hM1 : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
          have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
          have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            have : (M - 1) + 1 = M := by omega
            have h' : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast this
            linarith
          rw [hcast]
          have hsub : 1 / ((M : ℝ) - 1) - 1 / (M : ℝ) = 1 / (((M : ℝ) - 1) * (M : ℝ)) := by
            field_simp [show (M : ℝ) - 1 ≠ 0 by linarith, hM0.ne']
            ring
          rw [hsub, div_le_div_iff₀ (sq_pos_of_pos hM0)
            (mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < M))) hM0)]
          nlinarith
        by_cases hMK' : M ≤ K
        · have hEq : M = K := by omega
          subst hEq
          rw [if_pos le_rfl] at ih
          simp only [𝔩                 ]
          linarith
        · rw [if_neg hMK'] at ih
          simp only [𝔩                 ]
          linarith
  have hN := hreal N
  have hN' : ∑ n ∈ 𝓚            N, (if K ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) ≤
      1 / ((K - 1 : ℕ) : ℝ) := by
    refine hN.trans ?_
    split_ifs
    · positivity
    · have : 0 ≤ (1 : ℝ) / ((N - 1 : ℕ) : ℝ) := by positivity
      linarith
  have hsum_eq : ∑ n ∈ 𝓚            N, (if K ≤ n then 𝒜              (1 / (n : ℝ) ^ 2) else 0) =
      𝒜              (∑ n ∈ 𝓚            N, (if K ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0)) := by
    rw [𝓆                            (fun n _ => by split_ifs <;> positivity)]
    refine 𝒢                rfl fun n _ => ?_
    split_ifs <;> simp
  rw [hsum_eq]
  exact 𝓦                        hN'

lemma tsum_g1_tail_le (K : ℕ) (hK : 2 ≤ K) :
    ∑' k : ℤ, (if |k| ≤ (K : ℤ) then (0 : ENNReal) else 𝒜              (g1 k)) ≤
      𝒜              (2 / ((K - 1 : ℕ) : ℝ)) := by
  have hsplit : (∑' k : ℤ, (if |k| ≤ (K : ℤ) then (0 : ENNReal) else 𝒜              (g1 k))) =
      (∑' n : ℕ, (if K ≤ n then 𝒜              (1 / (n : ℝ) ^ 2) else 0)) +
      (∑' n : ℕ, (if K ≤ n then 𝒜              (1 / (n : ℝ) ^ 2) else 0)) := by
    have hpos : (∑' n : ℕ, (if K ≤ n then 𝒜              (1 / (n : ℝ) ^ 2) else 0)) =
        ∑' k : ℤ, (if (K : ℤ) < k then 𝒜              (g1 k) else 0) := by
      refine (tsum_eq_tsum_of_ne_zero_bij
        (f := fun k : ℤ => if (K : ℤ) < k then 𝒜              (g1 k) else 0)
        (g := fun n : ℕ => if K ≤ n then 𝒜              (1 / (n : ℝ) ^ 2) else 0)
        (fun n => (n.1 : ℤ) + 1) ?_ ?_ ?_).symm
      · intro a b hab
        exact Subtype.ext (𝔨                  (add_right_cancel hab))
      · intro k hk
        simp only [𝓀                   , ne_eq, ite_eq_right_iff, not_forall] at hk
        have hk_gt : (K : ℤ) < k := hk.1
        refine ⟨⟨(k - 1).toNat, ?_⟩, ?_⟩
        · have hk_le : K ≤ (k - 1).toNat := by omega
          have hkpos : (0 : ℝ) < ((k - 1).toNat : ℝ) := by exact_mod_cast (by omega : 0 < (k - 1).toNat)
          simp only [𝓀                   , ne_eq, if_pos hk_le, 𝔂                         ]
          exact div_pos one_pos (sq_pos_of_pos hkpos)
        · dsimp only; omega
      · rintro ⟨n, hn⟩
        simp only [𝓀                   , ne_eq, ite_eq_right_iff, not_forall] at hn
        have hnK : K ≤ n := hn.1
        have h1 : (K : ℤ) < (n : ℤ) + 1 := by omega
        have habs_nn : |(n : ℤ) + 1| = (n : ℤ) + 1 := abs_of_nonneg (by omega)
        have h2 : ¬ |(n : ℤ) + 1| ≤ 1 := by rw [habs_nn]; omega
        rw [if_pos h1, if_pos hnK]
        unfold g1
        rw [if_neg h2, habs_nn]
        simp only [add_sub_cancel_right]
        push_cast
        rfl
    have hneg : (∑' n : ℕ, (if K ≤ n then 𝒜              (1 / (n : ℝ) ^ 2) else 0)) =
        ∑' k : ℤ, (if k < -(K : ℤ) then 𝒜              (g1 k) else 0) := by
      refine (tsum_eq_tsum_of_ne_zero_bij
        (f := fun k : ℤ => if k < -(K : ℤ) then 𝒜              (g1 k) else 0)
        (g := fun n : ℕ => if K ≤ n then 𝒜              (1 / (n : ℝ) ^ 2) else 0)
        (fun n => -((n.1 : ℤ) + 1)) ?_ ?_ ?_).symm
      · intro a b hab
        exact Subtype.ext (𝔨                  (add_right_cancel (neg_inj.mp hab)))
      · intro k hk
        simp only [𝓀                   , ne_eq, ite_eq_right_iff, not_forall] at hk
        have hk_lt : k < -(K : ℤ) := hk.1
        refine ⟨⟨(-k - 1).toNat, ?_⟩, ?_⟩
        · have hk_le : K ≤ (-k - 1).toNat := by omega
          have hkpos : (0 : ℝ) < ((-k - 1).toNat : ℝ) := by exact_mod_cast (by omega : 0 < (-k - 1).toNat)
          simp only [𝓀                   , ne_eq, if_pos hk_le, 𝔂                         ]
          exact div_pos one_pos (sq_pos_of_pos hkpos)
        · dsimp only; omega
      · rintro ⟨n, hn⟩
        simp only [𝓀                   , ne_eq, ite_eq_right_iff, not_forall] at hn
        have hnK : K ≤ n := hn.1
        have h1 : -((n : ℤ) + 1) < -(K : ℤ) := by omega
        have habs_nn : |-((n : ℤ) + 1)| = (n : ℤ) + 1 := by
          rw [abs_neg]; exact abs_of_nonneg (by omega)
        have h2 : ¬ |-((n : ℤ) + 1)| ≤ 1 := by rw [habs_nn]; omega
        rw [if_pos h1, if_pos hnK]
        unfold g1
        rw [if_neg h2, habs_nn]
        simp only [add_sub_cancel_right]
        push_cast
        rfl
    calc (∑' k : ℤ, if |k| ≤ (K : ℤ) then (0 : ENNReal) else 𝒜              (g1 k))
        = ∑' k : ℤ, ((if (K : ℤ) < k then 𝒜              (g1 k) else 0) +
            (if k < -(K : ℤ) then 𝒜              (g1 k) else 0)) := by
          refine tsum_congr fun k => ?_
          by_cases hk : |k| ≤ (K : ℤ)
          · have h1 : ¬ (K : ℤ) < k := by rcases abs_cases k <;> omega
            have h2 : ¬ k < -(K : ℤ) := by rcases abs_cases k <;> omega
            simp [hk, h1, h2]
          · rw [if_neg hk]
            rcases lt_or_gt_of_ne (by rcases abs_cases k <;> omega : k ≠ 0) with hkneg | hkpos
            · have h1 : ¬ (K : ℤ) < k := by omega
              have h2 : k < -(K : ℤ) := by rw [abs_of_neg hkneg] at hk; omega
              simp [h1, h2]
            · have h1 : (K : ℤ) < k := by rw [abs_of_pos hkpos] at hk; omega
              have h2 : ¬ k < -(K : ℤ) := by omega
              simp [h1, h2]
      _ = (∑' k : ℤ, if (K : ℤ) < k then 𝒜              (g1 k) else 0) +
            (∑' k : ℤ, if k < -(K : ℤ) then 𝒜              (g1 k) else 0) :=
          𝓽               
      _ = (∑' n : ℕ, if K ≤ n then 𝒜              (1 / (n : ℝ) ^ 2) else 0) +
            (∑' n : ℕ, if K ≤ n then 𝒜              (1 / (n : ℝ) ^ 2) else 0) :=
          congrArg₂ (· + ·) hpos.symm hneg.symm
  rw [hsplit]
  have h1 := tsum_inv_sq_tail K hK
  calc (∑' n : ℕ, if K ≤ n then 𝒜              (1 / (n : ℝ) ^ 2) else 0) +
        (∑' n : ℕ, if K ≤ n then 𝒜              (1 / (n : ℝ) ^ 2) else 0)
      ≤ 𝒜              (1 / ((K - 1 : ℕ) : ℝ)) + 𝒜              (1 / ((K - 1 : ℕ) : ℝ)) :=
        add_le_add h1 h1
    _ = 𝒜              (2 / ((K - 1 : ℕ) : ℝ)) := by
        rw [← 𝔚                  (by positivity) (by positivity)]
        congr 1
        ring

lemma tsum_g1_le :
    ∑' k : ℤ, 𝒜              (g1 k) ≤ 7 := by
  have htail := tsum_g1_tail_le 2 (by omega)
  have h2 : (2 : ℝ) / ((2 - 1 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2] at htail
  have hsplit : (∑' k : ℤ, 𝒜              (g1 k)) =
      (∑ k ∈ 𝓛          (-2 : ℤ) 2, 𝒜              (g1 k)) +
        ∑' k : ℤ, (if |k| ≤ (2 : ℤ) then (0 : ENNReal) else 𝒜              (g1 k)) := by
    have hadd : ∀ k : ℤ, 𝒜              (g1 k) =
        (if k ∈ 𝓛          (-2 : ℤ) 2 then 𝒜              (g1 k) else 0) +
          (if |k| ≤ (2 : ℤ) then 0 else 𝒜              (g1 k)) := by
      intro k
      by_cases hk : |k| ≤ (2 : ℤ)
      · have hk' : k ∈ 𝓛          (-2 : ℤ) 2 := 𝔮.mpr              (abs_le.mp hk)
        simp [hk, hk']
      · have hk' : k ∉ 𝓛          (-2 : ℤ) 2 := by
          rw [𝔮             , ← abs_le]
          exact hk
        simp [hk, hk']
    rw [tsum_congr hadd, 𝓽               ]
    congr 1
    rw [tsum_eq_sum (s := 𝓛          (-2 : ℤ) 2)]
    · exact 𝒢                rfl fun k hk => if_pos hk
    · intro k hk; exact if_neg hk
  have hfin : ∑ k ∈ 𝓛          (-2 : ℤ) 2, 𝒜              (g1 k) = 5 := by
    have hIcc : 𝓛          (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} := by decide
    rw [hIcc]
    rw [𝓉                 (by decide), 𝓉                 (by decide),
      𝓉                 (by decide), 𝓉                 (by decide), 𝕭                   ]
    norm_num [g1]
  rw [hsplit, hfin]
  calc (5 : ENNReal) + ∑' k : ℤ, (if |k| ≤ (2 : ℤ) then 0 else 𝒜              (g1 k))
      ≤ 5 + 𝒜              2 := add_le_add_right htail 5
    _ = 7 := by norm_num

lemma tsum_G1_le (R : ℕ) :
    ∑' m : ℤ, 𝒜              (G1 R m) ≤ 𝒜              (14 * (R : ℝ)) := by
  have h_eq : ∀ m : ℤ, 𝒜              (G1 R m) =
      ∑ j ∈ 𝒲          (-(R : ℤ)) (R : ℤ), 𝒜              (g1 (m - j)) :=
    fun m => 𝓆                            fun j _ => g1_nonneg (m - j)
  simp_rw [h_eq]
  rw [Summable.tsum_finsetSum (fun _ _ => 𝓾               )]
  have hterm : ∀ j ∈ 𝒲          (-(R : ℤ)) (R : ℤ),
      ∑' m : ℤ, 𝒜              (g1 (m - j)) ≤ 7 := by
    intro j _
    have heq : (∑' m : ℤ, 𝒜              (g1 (m - j))) = ∑' k : ℤ, 𝒜              (g1 k) :=
      (Equiv.subRight j).tsum_eq (fun k : ℤ => 𝒜              (g1 k))
    rw [heq]
    exact tsum_g1_le
  calc ∑ j ∈ 𝒲          (-(R : ℤ)) (R : ℤ), ∑' m : ℤ, 𝒜              (g1 (m - j))
      ≤ ∑ _j ∈ 𝒲          (-(R : ℤ)) (R : ℤ), (7 : ENNReal) := 𝒹                 hterm
    _ = ((𝒲          (-(R : ℤ)) (R : ℤ)).card : ENNReal) * 7 := by
        rw [𝓌               , nsmul_eq_mul]
    _ = 𝒜              (14 * (R : ℝ)) := by
        have hcard : (𝒲          (-(R : ℤ)) (R : ℤ)).card = 2 * R := by
          rw [𝔒           ]
          omega
        rw [hcard]
        norm_cast
        ring

lemma tsum_G1_outer_le (R K : ℕ) (hK : 2 ≤ K) :
    ∑' m : ℤ, (if -(R + K : ℤ) ≤ m ∧ m < (R + K : ℤ) then (0 : ENNReal) else 𝒜              (G1 R m)) ≤
      𝒜              (4 * (R : ℝ) / ((K - 1 : ℕ) : ℝ)) := by
  have hle : ∀ m : ℤ,
      (if -(R + K : ℤ) ≤ m ∧ m < (R + K : ℤ) then (0 : ENNReal) else 𝒜              (G1 R m)) ≤
        ∑ j ∈ 𝒲          (-(R : ℤ)) (R : ℤ),
          (if |m - j| ≤ (K : ℤ) then (0 : ENNReal) else 𝒜              (g1 (m - j))) := by
    intro m
    by_cases hm : -(R + K : ℤ) ≤ m ∧ m < (R + K : ℤ)
    · rw [if_pos hm]
      exact bot_le
    · rw [if_neg hm]
      unfold G1
      rw [𝓆                            fun j _ => g1_nonneg (m - j)]
      refine 𝒹                 fun j hj => ?_
      rw [𝔃             ] at hj
      have hgt : ¬ |m - j| ≤ (K : ℤ) := by rcases abs_cases (m - j) <;> omega
      rw [if_neg hgt]
  calc ∑' m : ℤ, (if -(R + K : ℤ) ≤ m ∧ m < (R + K : ℤ) then (0 : ENNReal) else 𝒜              (G1 R m))
      ≤ ∑' m : ℤ, ∑ j ∈ 𝒲          (-(R : ℤ)) (R : ℤ),
          (if |m - j| ≤ (K : ℤ) then (0 : ENNReal) else 𝒜              (g1 (m - j))) :=
        𝓯                    hle
    _ = ∑ j ∈ 𝒲          (-(R : ℤ)) (R : ℤ),
          ∑' m : ℤ, (if |m - j| ≤ (K : ℤ) then (0 : ENNReal) else 𝒜              (g1 (m - j))) :=
        Summable.tsum_finsetSum (fun _ _ => 𝓾               )
    _ ≤ ∑ _j ∈ 𝒲          (-(R : ℤ)) (R : ℤ), 𝒜              (2 / ((K - 1 : ℕ) : ℝ)) := by
        refine 𝒹                 fun j _ => ?_
        have heq : (∑' m : ℤ, if |m - j| ≤ (K : ℤ) then (0 : ENNReal) else 𝒜              (g1 (m - j))) =
            ∑' k : ℤ, if |k| ≤ (K : ℤ) then (0 : ENNReal) else 𝒜              (g1 k) :=
          (Equiv.subRight j).tsum_eq (fun k : ℤ => if |k| ≤ (K : ℤ) then (0 : ENNReal) else 𝒜              (g1 k))
        rw [heq]
        exact tsum_g1_tail_le K hK
    _ = 𝒜              (4 * (R : ℝ) / ((K - 1 : ℕ) : ℝ)) := by
        have hcard : (𝒲          (-(R : ℤ)) (R : ℤ)).card = 2 * R := by
          rw [𝔒           ]; omega
        rw [𝓌               , hcard, nsmul_eq_mul, ← 𝓅                     ,
          ← 𝓃                  (𝓈               _)]
        congr 1
        push_cast
        ring

end

/-! ### 7D. Product factoring, box integration, and continuous-to-discrete reduction -/

lemma ennreal_tsum_pi_prod : ∀ (d : ℕ) (F : Fin d → ℤ → ENNReal),
    ∑' m : Fin d → ℤ, ∏ j : Fin d, F j (m j) = ∏ j : Fin d, ∑' k : ℤ, F j k
  | 0, _ => by simp
  | d + 1, F => by
    let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
    rw [← e.tsum_eq (fun m => ∏ j : Fin (d + 1), F j (m j))]
    have hprod : (fun p : ℤ × (Fin d → ℤ) => ∏ j : Fin (d + 1), F j (e p j)) =
        fun p => F 0 p.1 * ∏ j : Fin d, F j.succ (p.2 j) := by
      ext p
      rw [Fin.prod_univ_succ]
      simp [e]
    have hts : (∑' p : ℤ × (Fin d → ℤ), F 0 p.1 * ∏ j : Fin d, F j.succ (p.2 j)) =
        ∑' a : ℤ, ∑' b : Fin d → ℤ, F 0 a * ∏ j : Fin d, F j.succ (b j) :=
      𝕒                 (f := fun a (b : Fin d → ℤ) => F 0 a * ∏ j : Fin d, F j.succ (b j))
    rw [hprod, hts]
    simp_rw [𝔊                    , 𝕓                     ,
      ennreal_tsum_pi_prod d (fun j => F j.succ)]
    rw [Fin.prod_univ_succ]

/-- Centered cube `[-R, R)^d` in `ℝ^d`. -/
def boxReal (d R : ℕ) : Set (Fin d → ℝ) :=
  𝓴.pi        (fun _ : Fin d => Set.Ico (-(R : ℝ)) (R : ℝ))

/-- Centered integer box `[-R, R)^d ∩ ℤ^d`. -/
noncomputable def boxInt (d R : ℕ) : Finset (Fin d → ℤ) :=
  𝕄                (fun _ : Fin d => 𝒲          (-(R : ℤ)) (R : ℤ))

lemma card_boxInt (d R : ℕ) : (boxInt d R).card = (2 * R) ^ d := by
  unfold boxInt
  rw [𝕌                    , 𝓓                , 𝓑              , 𝔒           ]
  congr 1
  omega

lemma volume_boxReal (d R : ℕ) :
    volume (boxReal d R) = 𝒜              ((2 * (R : ℝ)) ^ d) := by
  unfold boxReal
  rw [𝔥                 ]
  simp only [sub_neg_eq_add, ← two_mul, 𝓓                , 𝓑              ]
  rw [← 𝔙                  (by positivity)]

lemma setLIntegral_box_prod_I1 {d : ℕ} (R : ℕ) (l : Fin d → ℝ) :
    ∫⁻ ξ in boxReal d R, 𝒜              (∏ j : Fin d, ‖I1 (ξ j - l j)‖ ^ 2) ∂volume =
      ∏ j : Fin d, ∫⁻ t in Set.Ico (-(R : ℝ)) (R : ℝ),
        𝒜              (‖I1 (t - l j)‖ ^ 2) ∂volume := by
  let μR : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict (boxReal d R)
  have hfin : IsFiniteMeasure μR := ⟨by
    rw [Measure.restrict_apply_univ, volume_boxReal]
    exact 𝕙                    ⟩
  let f : (Fin d → ℝ) → ℝ := fun ξ => ∏ j : Fin d, ‖I1 (ξ j - l j)‖ ^ 2
  have hf_cont : Continuous f := by
    refine continuous_finsetProd 𝒪           fun j _ => ?_
    exact ((continuous_I1.comp ((continuous_apply j).sub continuous_const)).norm).pow 2
  have hf_int : Integrable f μR := by
    refine Integrable.of_bound hf_cont.aestronglyMeasurable 1 (𝒞                           fun ξ => ?_)
    have hnn : 0 ≤ f ξ := 𝓷                  fun _ _ => sq_nonneg _
    rw [𝓏                   hnn]
    exact 𝕿                  (fun j _ => sq_nonneg _) fun j _ =>
      (sq_le_one_iff₀ (norm_nonneg _)).mpr (norm_I1_le_one _)
  have h1 : ∫⁻ ξ in boxReal d R, 𝒜              (f ξ) ∂volume =
      𝒜              (∫ ξ in boxReal d R, f ξ ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int
      (𝒞                           fun ξ => 𝓷                  fun _ _ => sq_nonneg _)).symm
  have hmp : (Measure.pi fun _ : Fin d => (volume : Measure ℝ)).restrict (boxReal d R) =
      Measure.pi fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ico (-(R : ℝ)) (R : ℝ)) :=
    Measure.restrict_pi_pi _ _
  have hvol : (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ : Fin d => volume := rfl
  have h2 : ∫ ξ in boxReal d R, f ξ ∂volume =
      ∏ j : Fin d, ∫ t in Set.Ico (-(R : ℝ)) (R : ℝ), ‖I1 (t - l j)‖ ^ 2 ∂volume := by
    rw [hvol, hmp]
    exact integral_fintype_prod_eq_prod (fun j t => ‖I1 (t - l j)‖ ^ 2)
  have h3 : 𝒜              (∏ j : Fin d, ∫ t in Set.Ico (-(R : ℝ)) (R : ℝ), ‖I1 (t - l j)‖ ^ 2 ∂volume) =
      ∏ j : Fin d, 𝒜              (∫ t in Set.Ico (-(R : ℝ)) (R : ℝ), ‖I1 (t - l j)‖ ^ 2 ∂volume) :=
    𝕗                             fun j _ => integral_nonneg fun _ => sq_nonneg _
  have h4 : ∀ j : Fin d,
      𝒜              (∫ t in Set.Ico (-(R : ℝ)) (R : ℝ), ‖I1 (t - l j)‖ ^ 2 ∂volume) =
        ∫⁻ t in Set.Ico (-(R : ℝ)) (R : ℝ), 𝒜              (‖I1 (t - l j)‖ ^ 2) ∂volume := by
    intro j
    let μ1 : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico (-(R : ℝ)) (R : ℝ))
    have : IsFiniteMeasure μ1 := ⟨by simp [μ1, 𝓮              ]⟩
    have hj_int : Integrable (fun t : ℝ => ‖I1 (t - l j)‖ ^ 2) μ1 := by
      refine Integrable.of_bound
        (((continuous_I1.comp (continuous_id.sub continuous_const)).norm).pow 2).aestronglyMeasurable
        1 (𝒞                           fun t => ?_)
      rw [𝓏                   (sq_nonneg _)]
      exact (sq_le_one_iff₀ (norm_nonneg _)).mpr (norm_I1_le_one _)
    exact ofReal_integral_eq_lintegral_ofReal hj_int (𝒞                           fun _ => sq_nonneg _)
  rw [h1, h2, h3]
  exact 𝓔                 rfl fun j _ => h4 j

lemma inner_box_term_le_one {d : ℕ} (R : ℕ) (l : Fin d → ℝ) :
    (∏ j : Fin d, ∫⁻ t in Set.Ico (-(R : ℝ)) (R : ℝ),
      𝒜              (‖I1 (t - l j)‖ ^ 2) ∂volume) ≤ 1 := by
  refine 𝕾                   fun j _ => ?_
  calc ∫⁻ t in Set.Ico (-(R : ℝ)) (R : ℝ), 𝒜              (‖I1 (t - l j)‖ ^ 2) ∂volume
      ≤ ∫⁻ t : ℝ, 𝒜              (‖I1 (t - l j)‖ ^ 2) ∂volume :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ t : ℝ, 𝒜              (‖I1 t‖ ^ 2) ∂volume :=
        lintegral_sub_right_eq_self (fun t => 𝒜              (‖I1 t‖ ^ 2)) (l j)
    _ ≤ 1 := lintegral_norm_sq_I1_le_one

lemma outer_box_sum_bound {d : ℕ} (_hd : 1 ≤ d) (R K : ℕ) (hK : 2 ≤ K) :
    ∑' m : Fin d → ℤ, (if m ∈ boxInt d (R + K) then (0 : ENNReal) else ∏ j : Fin d, 𝒜              (G1 R (m j))) ≤
      𝒜              ((d : ℝ) * (4 * (R : ℝ) / ((K - 1 : ℕ) : ℝ)) * (14 * (R : ℝ)) ^ (d - 1)) := by
  let f_out : ℤ → ENNReal := fun z =>
    if -(R + K : ℤ) ≤ z ∧ z < (R + K : ℤ) then 0 else 𝒜              (G1 R z)
  let F : Fin d → Fin d → ℤ → ENNReal := fun j₀ j z =>
    if j = j₀ then f_out z else 𝒜              (G1 R z)
  have hle_pt : ∀ m : Fin d → ℤ,
      (if m ∈ boxInt d (R + K) then (0 : ENNReal) else ∏ j : Fin d, 𝒜              (G1 R (m j))) ≤
        ∑ j₀ : Fin d, ∏ j : Fin d, F j₀ j (m j) := by
    intro m
    by_cases hm : m ∈ boxInt d (R + K)
    · rw [if_pos hm]; exact bot_le
    · rw [if_neg hm]
      have hm' : ¬ ∀ j : Fin d, m j ∈ 𝒲          (-(R + K : ℤ)) (R + K : ℤ) := by
        intro hmem
        apply hm
        unfold boxInt
        exact 𝕆.mpr                    hmem
      push Not at hm'
      rcases hm' with ⟨j₀, hj₀⟩
      rw [𝔃             ] at hj₀
      have hterm : (∏ j : Fin d, 𝒜              (G1 R (m j))) = ∏ j : Fin d, F j₀ j (m j) := by
        refine 𝓔                 rfl fun j _ => ?_
        dsimp only [F]
        split_ifs with hjj
        · subst hjj
          change 𝒜              (G1 R (m j)) = f_out (m j)
          exact (if_neg hj₀).symm
        · rfl
      rw [hterm]
      exact 𝕼                    (f := fun j₁ : Fin d => ∏ j : Fin d, F j₁ j (m j))
        (fun _ _ => by simp) (𝒦               j₀)
  calc ∑' m : Fin d → ℤ,
        (if m ∈ boxInt d (R + K) then (0 : ENNReal) else ∏ j : Fin d, 𝒜              (G1 R (m j)))
      ≤ ∑' m : Fin d → ℤ, ∑ j₀ : Fin d, ∏ j : Fin d, F j₀ j (m j) :=
        𝓯                    hle_pt
    _ = ∑ j₀ : Fin d, ∑' m : Fin d → ℤ, ∏ j : Fin d, F j₀ j (m j) :=
        Summable.tsum_finsetSum (fun _ _ => 𝓾               )
    _ = ∑ j₀ : Fin d, ∏ j : Fin d, ∑' z : ℤ, F j₀ j z := by
        refine 𝒢                rfl fun j₀ _ => ennreal_tsum_pi_prod d (F j₀)
    _ ≤ ∑ _j₀ : Fin d, 𝒜              (4 * (R : ℝ) / ((K - 1 : ℕ) : ℝ)) *
          𝒜              (14 * (R : ℝ)) ^ (d - 1) := by
        refine 𝒹                 fun j₀ _ => ?_
        rw [← 𝖀                     𝒪           (fun j => ∑' z : ℤ, F j₀ j z) (𝒦               j₀)]
        refine mul_le_mul' ?_ ?_
        · simpa [F, f_out] using tsum_G1_outer_le R K hK
        · calc ∏ j ∈ 𝒪.erase           j₀, ∑' z : ℤ, F j₀ j z
              ≤ ∏ _j ∈ 𝒪.erase           j₀, 𝒜              (14 * (R : ℝ)) := by
                refine 𝔐                    fun j hj => ?_
                have hne : j ≠ j₀ := (𝖂.mp                hj).1
                simpa [F, hne] using tsum_G1_le R
            _ = 𝒜              (14 * (R : ℝ)) ^ (d - 1) := by
                rw [𝓓                , 𝖉                        (𝒦               j₀), 𝓑              ]
    _ = 𝒜              ((d : ℝ) * (4 * (R : ℝ) / ((K - 1 : ℕ) : ℝ)) * (14 * (R : ℝ)) ^ (d - 1)) := by
        rw [𝓌               , 𝓑              , nsmul_eq_mul, ← 𝓅                     ,
          ← 𝔙                  (by positivity),
          ← 𝓃                  (by positivity),
          ← 𝓃                  (𝓈               _)]
        congr 1
        ring

theorem isDiscreteSpectral_of_isSpectral_cubeUnion {d : ℕ} (X : Finset (Fin d → ℤ))
    (hX : X.Nonempty)
    (hspec : IsSpectral (volume : Measure (Fin d → ℝ)) dot (cubeUnion X)) :
    IsDiscreteSpectral X := by
  by_cases hd0 : d = 0
  · subst hd0
    rcases hX with ⟨a₀, ha₀⟩
    have hX1 : X = {a₀} := 𝖇.mpr                                 
      ⟨ha₀, fun a _ => Subsingleton.elim a a₀⟩
    refine ⟨{0}, by simp [hX1], fun s₁ hs₁ s₂ hs₂ hne => ?_⟩
    simp only [𝖁                   ] at hs₁ hs₂
    exact False.elim (hne (hs₁.trans hs₂.symm))
  have hd1 : 1 ≤ d := 𝔧                  hd0
  by_contra hnot_ds
  rcases hspec with ⟨Λ, h_orth, h_comp⟩
  have h_orth' : ∀ l ∈ Λ, ∀ m ∈ Λ, l ≠ m →
      ∫ x in cubeUnion X, 𝒩           (((2 * Real.pi * (dot l x - dot m x) : ℝ) : ℂ) * Complex.I) = 0 := by
    intro l hl m hm hne
    simpa using h_orth l hl m hm hne
  have h_comp' : ∀ f : (Fin d → ℝ) → ℂ,
      MemLp f 2 ((volume : Measure (Fin d → ℝ)).restrict (cubeUnion X)) →
      (∀ l ∈ Λ, ∫ x in cubeUnion X, f x * 𝒩           (-(((2 * Real.pi * dot l x : ℝ) : ℂ) * Complex.I)) = 0) →
      f =ᵐ[(volume : Measure (Fin d → ℝ)).restrict (cubeUnion X)] 0 := by
    intro f hf h0
    exact h_comp f hf h0
  have hfin : ∀ m : Fin d → ℤ, (Λ ∩ intCube m).Finite ∧
      ∀ S : Finset (Fin d → ℝ), (↑S : Set (Fin d → ℝ)) ⊆ Λ ∩ intCube m → S.card ≤ X.card :=
    fun m => finite_inter_intCube hX h_orth' m
  have hcount : Countable Λ := countable_of_finite_inter_intCube (fun m => (hfin m).1)
  let Λ_cube (m : Fin d → ℤ) : Finset (Fin d → ℝ) := (hfin m).1.toFinset
  have hcard_lt : ∀ m : Fin d → ℤ, (Λ_cube m).card ≤ X.card - 1 := by
    intro m
    have hle : (Λ_cube m).card ≤ X.card := (hfin m).2 (Λ_cube m) (by simp [Λ_cube])
    have hne : (Λ_cube m).card ≠ X.card := by
      intro heq
      apply hnot_ds
      refine ⟨Λ_cube m, heq, fun s₁ hs₁ s₂ hs₂ hne' => ?_⟩
      have hs1' : s₁ ∈ Λ ∩ intCube m := by simpa [Λ_cube] using hs₁
      have hs2' : s₂ ∈ Λ ∩ intCube m := by simpa [Λ_cube] using hs₂
      refine discrete_orth_of_abs_lt_one h_orth' hs1'.1 hs2'.1 hne' fun j => ?_
      have hm1 := (mem_intCube_iff.mp hs1'.2) j
      have hm2 := (mem_intCube_iff.mp hs2'.2) j
      rw [abs_lt]
      constructor <;> linarith
    omega
  let K : ℕ := 4 * X.card * d * 7 ^ (d - 1) + 2
  have hK2 : 2 ≤ K := by omega
  have htend : 𝔄             
      (fun R : ℕ => ((X.card - 1 : ℕ) : ℝ) * (1 + (K : ℝ) / (R : ℝ)) ^ d)
      𝓺            (nhds ((X.card - 1 : ℕ) : ℝ)) := by
    have hdiv : 𝔄              (fun R : ℕ => (K : ℝ) / (R : ℝ)) 𝓺            (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hpow : 𝔄              (fun R : ℕ => (1 + (K : ℝ) / (R : ℝ)) ^ d) 𝓺            (nhds ((1 + 0) ^ d)) :=
      (tendsto_const_nhds.add hdiv).pow d
    simpa using tendsto_const_nhds.mul hpow
  have hlt_ev : ∃ R₀ : ℕ, ∀ R ≥ R₀,
      ((X.card - 1 : ℕ) : ℝ) * (1 + (K : ℝ) / (R : ℝ)) ^ d < ((X.card - 1 : ℕ) : ℝ) + 1 / 2 := by
    have hmem : ∀ᶠ R : ℕ in 𝓺           ,
        ((X.card - 1 : ℕ) : ℝ) * (1 + (K : ℝ) / (R : ℝ)) ^ d < ((X.card - 1 : ℕ) : ℝ) + 1 / 2 :=
      (tendsto_order.mp htend).2 _ (by linarith)
    exact 𝖊.mp                       hmem
  rcases hlt_ev with ⟨R₀, hR₀⟩
  let R : ℕ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hR_real : (0 : ℝ) < (R : ℝ) := 𝓁.mpr            hR_pos
  have hR_ge : R₀ ≤ R := le_max_left _ _
  have hR_bound : ((X.card - 1 : ℕ) : ℝ) * (1 + (K : ℝ) / (R : ℝ)) ^ d <
      ((X.card - 1 : ℕ) : ℝ) + 1 / 2 := hR₀ R hR_ge
  let eΛ : (Σ m : Fin d → ℤ, Λ_cube m) ≃ Λ :=
    { toFun := fun p => ⟨p.2.1, by
        have h := p.2.2
        simp only [Λ_cube, 𝓥                      , 𝓩                ] at h
        exact h.1⟩
      invFun := fun l =>
        ⟨fun j => ⌊l.1 j⌋, ⟨l.1, by
          simp only [Λ_cube, 𝓥                      , 𝓩                , mem_intCube_iff]
          exact ⟨l.2, fun j => ⟨𝓢            _, 𝓍                    _⟩⟩⟩⟩
      left_inv := by
        rintro ⟨m, ⟨s, hs⟩⟩
        have hs' : s ∈ Λ ∩ intCube m := by simpa [Λ_cube] using hs
        have hm_eq : (fun j => ⌊s j⌋) = m := by
          ext j
          have hj := (mem_intCube_iff.mp hs'.2) j
          exact Int.floor_eq_iff.mpr hj
        exact Sigma.ext hm_eq ((Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [hm_eq])).mpr rfl)
      right_inv := fun l => rfl }
  let termL (l : Fin d → ℝ) : ENNReal :=
    ∏ j : Fin d, ∫⁻ t in Set.Ico (-(R : ℝ)) (R : ℝ), 𝒜              (‖I1 (t - l j)‖ ^ 2) ∂volume
  have h_lhs : 𝒜              ((X.card : ℝ) * (2 * (R : ℝ)) ^ d) =
      ∑' m : Fin d → ℤ, ∑ s : Λ_cube m, termL s.1 := by
    calc 𝒜              ((X.card : ℝ) * (2 * (R : ℝ)) ^ d)
        = 𝒜              (X.card : ℝ) * volume (boxReal d R) := by
          rw [volume_boxReal, 𝓃                  (𝓈               _)]
      _ = ∫⁻ _ in boxReal d R, 𝒜              (X.card : ℝ) ∂volume := by
          rw [setLIntegral_const]
      _ = ∫⁻ ξ in boxReal d R, ∑' l : Λ, 𝒜              (∏ j : Fin d, ‖I1 (ξ j - l.1 j)‖ ^ 2) ∂volume := by
          refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ico) ?_
          intro ξ _
          exact (parseval_cubeUnion hX h_orth' h_comp' ξ).symm
      _ = ∑' l : Λ, ∫⁻ ξ in boxReal d R, 𝒜              (∏ j : Fin d, ‖I1 (ξ j - l.1 j)‖ ^ 2) ∂volume := by
          refine lintegral_tsum fun l => (𝓣.comp                         ?_).aemeasurable
          refine continuous_finsetProd 𝒪           fun j _ => ?_
          exact ((continuous_I1.comp ((continuous_apply j).sub continuous_const)).norm).pow 2
      _ = ∑' l : Λ, termL l.1 := tsum_congr fun l => setLIntegral_box_prod_I1 R l.1
      _ = ∑' p : (Σ m : Fin d → ℤ, Λ_cube m), termL p.2.1 := (eΛ.tsum_eq (fun l => termL l.1)).symm
      _ = ∑' m : Fin d → ℤ, ∑ s : Λ_cube m, termL s.1 := by
          rw [𝕐                  (fun m (s : Λ_cube m) => termL s.1)]
          refine tsum_congr fun m => tsum_fintype _
  have h_split : (∑' m : Fin d → ℤ, ∑ s : Λ_cube m, termL s.1) =
      (∑' m : Fin d → ℤ, if m ∈ boxInt d (R + K) then ∑ s : Λ_cube m, termL s.1 else 0) +
        (∑' m : Fin d → ℤ, if m ∈ boxInt d (R + K) then 0 else ∑ s : Λ_cube m, termL s.1) := by
    rw [← 𝓽               ]
    refine tsum_congr fun m => ?_
    by_cases hm : m ∈ boxInt d (R + K) <;> simp [hm]
  have h_inner : (∑' m : Fin d → ℤ, if m ∈ boxInt d (R + K) then ∑ s : Λ_cube m, termL s.1 else 0) ≤
      𝒜              (((X.card - 1 : ℕ) : ℝ) * (2 * ((R + K : ℕ) : ℝ)) ^ d) := by
    have hfin_sum : (∑' m : Fin d → ℤ, if m ∈ boxInt d (R + K) then ∑ s : Λ_cube m, termL s.1 else 0) =
        ∑ m ∈ boxInt d (R + K), ∑ s : Λ_cube m, termL s.1 := by
      rw [tsum_eq_sum (s := boxInt d (R + K))]
      · exact 𝒢                rfl fun m hm => if_pos hm
      · intro m hm; exact if_neg hm
    rw [hfin_sum]
    have h_each : ∀ m ∈ boxInt d (R + K), ∑ s : Λ_cube m, termL s.1 ≤ ((X.card - 1 : ℕ) : ENNReal) := by
      intro m _
      calc ∑ s : Λ_cube m, termL s.1
          ≤ ∑ _s : Λ_cube m, (1 : ENNReal) := 𝒹                 fun s _ => inner_box_term_le_one R s.1
        _ = ((Λ_cube m).card : ENNReal) := by simp
        _ ≤ ((X.card - 1 : ℕ) : ENNReal) := Nat.cast_le.mpr (hcard_lt m)
    calc ∑ m ∈ boxInt d (R + K), ∑ s : Λ_cube m, termL s.1
        ≤ ∑ _m ∈ boxInt d (R + K), ((X.card - 1 : ℕ) : ENNReal) := 𝒹                 h_each
      _ = ((boxInt d (R + K)).card : ENNReal) * ((X.card - 1 : ℕ) : ENNReal) := by
          rw [𝓌               , nsmul_eq_mul]
      _ = 𝒜              (((X.card - 1 : ℕ) : ℝ) * (2 * ((R + K : ℕ) : ℝ)) ^ d) := by
          rw [card_boxInt, ← 𝓅                     , ← 𝓅                     ,
            ← 𝓃                  (𝓈               _)]
          congr 1
          push_cast
          ring
  have h_outer : (∑' m : Fin d → ℤ, if m ∈ boxInt d (R + K) then 0 else ∑ s : Λ_cube m, termL s.1) ≤
      𝒜              ((X.card : ℝ) * (d : ℝ) * (4 * (R : ℝ) / ((K - 1 : ℕ) : ℝ)) * (14 * (R : ℝ)) ^ (d - 1)) := by
    have h_each : ∀ m : Fin d → ℤ,
        (if m ∈ boxInt d (R + K) then (0 : ENNReal) else ∑ s : Λ_cube m, termL s.1) ≤
          (X.card : ENNReal) * (if m ∈ boxInt d (R + K) then 0 else ∏ j : Fin d, 𝒜              (G1 R (m j))) := by
      intro m
      by_cases hm : m ∈ boxInt d (R + K)
      · simp [hm]
      · simp only [if_neg hm]
        have hs_le : ∀ s : Λ_cube m, termL s.1 ≤ ∏ j : Fin d, 𝒜              (G1 R (m j)) := by
          intro s
          refine 𝔐                    fun j _ => ?_
          have hs_mem : s.1 ∈ intCube m := by
            have h := s.2
            simp only [Λ_cube, 𝓥                      , 𝓩                ] at h
            exact h.2
          exact setLIntegral_norm_sq_I1_le_G1 R (m j) (s.1 j) ((mem_intCube_iff.mp hs_mem) j)
        calc ∑ s : Λ_cube m, termL s.1
            ≤ ∑ _s : Λ_cube m, ∏ j : Fin d, 𝒜              (G1 R (m j)) := 𝒹                 fun s _ => hs_le s
          _ = ((Λ_cube m).card : ENNReal) * ∏ j : Fin d, 𝒜              (G1 R (m j)) := by
              rw [𝓌               , 𝓫               , 𝒽               , nsmul_eq_mul]
          _ ≤ (X.card : ENNReal) * ∏ j : Fin d, 𝒜              (G1 R (m j)) := by
              gcongr
              exact (hfin m).2 (Λ_cube m) (by simp [Λ_cube])
    calc (∑' m : Fin d → ℤ, if m ∈ boxInt d (R + K) then 0 else ∑ s : Λ_cube m, termL s.1)
        ≤ ∑' m : Fin d → ℤ, (X.card : ENNReal) *
            (if m ∈ boxInt d (R + K) then 0 else ∏ j : Fin d, 𝒜              (G1 R (m j))) :=
          𝓯                    h_each
      _ = (X.card : ENNReal) * ∑' m : Fin d → ℤ,
            (if m ∈ boxInt d (R + K) then 0 else ∏ j : Fin d, 𝒜              (G1 R (m j))) :=
          𝔊                    
      _ ≤ (X.card : ENNReal) *
            𝒜              ((d : ℝ) * (4 * (R : ℝ) / ((K - 1 : ℕ) : ℝ)) * (14 * (R : ℝ)) ^ (d - 1)) := by
          gcongr
          exact outer_box_sum_bound hd1 R K hK2
      _ = 𝒜              ((X.card : ℝ) * (d : ℝ) * (4 * (R : ℝ) / ((K - 1 : ℕ) : ℝ)) * (14 * (R : ℝ)) ^ (d - 1)) := by
          rw [← 𝓅                     , ← 𝓃                  (𝓈               _)]
          congr 1
          ring
  have h_enn : 𝒜              ((X.card : ℝ) * (2 * (R : ℝ)) ^ d) ≤
      𝒜              (((X.card - 1 : ℕ) : ℝ) * (2 * ((R + K : ℕ) : ℝ)) ^ d +
        (X.card : ℝ) * (d : ℝ) * (4 * (R : ℝ) / ((K - 1 : ℕ) : ℝ)) * (14 * (R : ℝ)) ^ (d - 1)) := by
    rw [h_lhs, h_split, 𝔚                  (by positivity) (by positivity)]
    exact add_le_add h_inner h_outer
  have h_real : (X.card : ℝ) * (2 * (R : ℝ)) ^ d ≤
      ((X.card - 1 : ℕ) : ℝ) * (2 * ((R + K : ℕ) : ℝ)) ^ d +
        (X.card : ℝ) * (d : ℝ) * (4 * (R : ℝ) / ((K - 1 : ℕ) : ℝ)) * (14 * (R : ℝ)) ^ (d - 1) :=
    (𝕚                            (by positivity)).mp h_enn
  have h2R_pos : (0 : ℝ) < (2 * (R : ℝ)) ^ d := by positivity
  have h_div : (X.card : ℝ) ≤
      ((X.card - 1 : ℕ) : ℝ) * (1 + (K : ℝ) / (R : ℝ)) ^ d +
        (X.card : ℝ) * (d : ℝ) * 2 * (7 : ℝ) ^ (d - 1) / ((K - 1 : ℕ) : ℝ) := by
    have h1 : (2 * ((R + K : ℕ) : ℝ)) ^ d / (2 * (R : ℝ)) ^ d = (1 + (K : ℝ) / (R : ℝ)) ^ d := by
      rw [← div_pow]
      congr 1
      push_cast
      field_simp [hR_real.ne']
    have h2 : (4 * (R : ℝ) / ((K - 1 : ℕ) : ℝ)) * (14 * (R : ℝ)) ^ (d - 1) / (2 * (R : ℝ)) ^ d =
        2 * (7 : ℝ) ^ (d - 1) / ((K - 1 : ℕ) : ℝ) := by
      have hd_eq : d = (d - 1) + 1 := (𝔦                  hd1).symm
      conv_rhs => skip
      have hpow_d : (2 * (R : ℝ)) ^ d = (2 * (R : ℝ)) ^ (d - 1) * (2 * (R : ℝ)) := by
        conv_lhs => rw [hd_eq, pow_succ]
      have hpow_14 : (14 * (R : ℝ)) ^ (d - 1) = (7 : ℝ) ^ (d - 1) * (2 * (R : ℝ)) ^ (d - 1) := by
        rw [← mul_pow]
        congr 1; ring
      rw [hpow_d, hpow_14]
      have h2R1_ne : (2 * (R : ℝ)) ^ (d - 1) ≠ 0 := by positivity
      have hKm1_ne : ((K - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : K - 1 ≠ 0)
      field_simp [h2R1_ne, hR_real.ne', hKm1_ne]
      ring
    calc (X.card : ℝ)
        = ((X.card : ℝ) * (2 * (R : ℝ)) ^ d) / (2 * (R : ℝ)) ^ d := by
          rw [mul_div_cancel_right₀ _ h2R_pos.ne']
      _ ≤ (((X.card - 1 : ℕ) : ℝ) * (2 * ((R + K : ℕ) : ℝ)) ^ d +
            (X.card : ℝ) * (d : ℝ) * (4 * (R : ℝ) / ((K - 1 : ℕ) : ℝ)) * (14 * (R : ℝ)) ^ (d - 1)) /
            (2 * (R : ℝ)) ^ d :=
          div_le_div_of_nonneg_right h_real h2R_pos.le
      _ = ((X.card - 1 : ℕ) : ℝ) * ((2 * ((R + K : ℕ) : ℝ)) ^ d / (2 * (R : ℝ)) ^ d) +
            (X.card : ℝ) * (d : ℝ) *
              ((4 * (R : ℝ) / ((K - 1 : ℕ) : ℝ)) * (14 * (R : ℝ)) ^ (d - 1) / (2 * (R : ℝ)) ^ d) := by
          ring
      _ = ((X.card - 1 : ℕ) : ℝ) * (1 + (K : ℝ) / (R : ℝ)) ^ d +
            (X.card : ℝ) * (d : ℝ) * 2 * (7 : ℝ) ^ (d - 1) / ((K - 1 : ℕ) : ℝ) := by
          rw [h1, h2]
          ring
  have hK_bound : (X.card : ℝ) * (d : ℝ) * 2 * (7 : ℝ) ^ (d - 1) / ((K - 1 : ℕ) : ℝ) < 1 / 2 := by
    have hKm1 : ((K - 1 : ℕ) : ℝ) = 4 * (X.card : ℝ) * (d : ℝ) * (7 : ℝ) ^ (d - 1) + 1 := by
      have : K - 1 = 4 * X.card * d * 7 ^ (d - 1) + 1 := by omega
      exact_mod_cast this
    have hKm1_pos : 0 < ((K - 1 : ℕ) : ℝ) := by rw [hKm1]; positivity
    rw [div_lt_div_iff₀ hKm1_pos (by norm_num : (0 : ℝ) < 2), hKm1]
    have hnn : 0 ≤ (X.card : ℝ) * (d : ℝ) * (7 : ℝ) ^ (d - 1) := by positivity
    linarith
  have hX_eq : ((X.card - 1 : ℕ) : ℝ) + 1 = (X.card : ℝ) := by
    exact_mod_cast (𝔦                  hX.card_pos)
  linarith

end OMA.S_arxiv_1801_02164.Disproof

/-- Counterexample to the product conjecture for spectral sets (`d = e = 6`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_02164.main) := by
  intro hmain
  obtain ⟨M, hM_pos, h_not_ds⟩ :=
    OMA.S_arxiv_1801_02164.Disproof.exists_not_isDiscreteSpectral_liftSet
      OMA.S_arxiv_1801_02164.Disproof.N6 OMA.S_arxiv_1801_02164.Disproof.N6_pos
      OMA.S_arxiv_1801_02164.Disproof.A0 OMA.S_arxiv_1801_02164.Disproof.A0_nonempty
      OMA.S_arxiv_1801_02164.Disproof.A0_bnd OMA.S_arxiv_1801_02164.Disproof.not_isGroupSpectral_A0
  let A_set : Set (Fin 6 → ℝ) :=
    OMA.S_arxiv_1801_02164.Disproof.cubeUnion
      (OMA.S_arxiv_1801_02164.Disproof.liftSet
        OMA.S_arxiv_1801_02164.Disproof.N6 M OMA.S_arxiv_1801_02164.Disproof.A0)
  let B_set : Set (Fin 6 → ℝ) :=
    OMA.S_arxiv_1801_02164.Disproof.cubeUnion OMA.S_arxiv_1801_02164.Disproof.B0
  have hA_ne : (OMA.S_arxiv_1801_02164.Disproof.liftSet
      OMA.S_arxiv_1801_02164.Disproof.N6 M OMA.S_arxiv_1801_02164.Disproof.A0).Nonempty :=
    OMA.S_arxiv_1801_02164.Disproof.liftSet_nonempty
      OMA.S_arxiv_1801_02164.Disproof.N6 hM_pos OMA.S_arxiv_1801_02164.Disproof.A0_nonempty
  have hB_ne : OMA.S_arxiv_1801_02164.Disproof.B0.Nonempty :=
    𝓭.mp               (by rw [OMA.S_arxiv_1801_02164.Disproof.B0_card]; omega)
  have h_prod_spec :
      OMA.S_arxiv_1801_02164.IsSpectral (MeasureTheory.volume : MeasureTheory.Measure ((Fin 6 → ℝ) × (Fin 6 → ℝ)))
        (fun l x => OMA.S_arxiv_1801_02164.dot l.1 x.1 + OMA.S_arxiv_1801_02164.dot l.2 x.2)
        (A_set ×ˢ B_set) :=
    OMA.S_arxiv_1801_02164.Disproof.isSpectral_prod_of_tiling
      (fun j => M * OMA.S_arxiv_1801_02164.Disproof.N6 j)
      (fun j => 𝔣           hM_pos (OMA.S_arxiv_1801_02164.Disproof.N6_pos j))
      (OMA.S_arxiv_1801_02164.Disproof.liftSet
        OMA.S_arxiv_1801_02164.Disproof.N6 M OMA.S_arxiv_1801_02164.Disproof.A0)
      OMA.S_arxiv_1801_02164.Disproof.B0
      (OMA.S_arxiv_1801_02164.Disproof.tiling_liftSet
        OMA.S_arxiv_1801_02164.Disproof.N6 OMA.S_arxiv_1801_02164.Disproof.N6_pos M hM_pos
        OMA.S_arxiv_1801_02164.Disproof.A0 OMA.S_arxiv_1801_02164.Disproof.B0
        OMA.S_arxiv_1801_02164.Disproof.A0_bnd OMA.S_arxiv_1801_02164.Disproof.B0_tiling)
  have hA_spec := ((hmain 6 6 A_set B_set
    (OMA.S_arxiv_1801_02164.Disproof.measurableSet_cubeUnion _)
    (OMA.S_arxiv_1801_02164.Disproof.measurableSet_cubeUnion _)
    (OMA.S_arxiv_1801_02164.Disproof.volume_cubeUnion_pos hA_ne)
    (OMA.S_arxiv_1801_02164.Disproof.volume_cubeUnion_lt_top _)
    (OMA.S_arxiv_1801_02164.Disproof.volume_cubeUnion_pos hB_ne)
    (OMA.S_arxiv_1801_02164.Disproof.volume_cubeUnion_lt_top _)).mp h_prod_spec).1
  exact h_not_ds (OMA.S_arxiv_1801_02164.Disproof.isDiscreteSpectral_of_isSpectral_cubeUnion _ hA_ne hA_spec)
