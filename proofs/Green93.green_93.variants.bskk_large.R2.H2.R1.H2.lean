import OMAReductions.R_Green93_green_93_variants_bskk_large_R2_H2_R1
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.FieldTheory.Finite.Extension
open Complex renaming norm_natCast → 𝔖,ofReal_natCast → 𝔸,I → 𝕏,normSq_apply → 𝕲,sq_norm → 𝖊,normSq → 𝖔,ofReal_ne_zero → ą,exp → Ď,exp_nat_mul → ė,ofReal_sum → Ğ,ofReal_div → ğ,ofReal_add → Ġ,norm_real → ġ,exp_sum → ĩ
open Filter renaming eventually_ge_atTop → 𝓥,atTop → 𝓺,Tendsto → 𝕵
open Finset renaming mem_filter → 𝒜,sum_congr → 𝒠,mem_univ → 𝒡,univ → 𝒤,sum_le_sum → 𝒥,range → 𝒦,mem_powerset → 𝒧,mul_sum → 𝒪,sum_le_sum_of_subset_of_nonneg → 𝒭,prod_congr → 𝒰,mem_product → 𝒱,mem_image → 𝒳,Icc → 𝒵,sum_eq_single → 𝒶,mem_range → 𝒸,sum_const → 𝒼,sum_nonneg → 𝒿,mem_Icc → 𝓂,prod_le_prod → 𝓃,prod_nonneg → 𝓄,card_univ → 𝓅,sum_add_distrib → 𝓇,mem_insert → 𝓎,Ico → 𝓏,prod_const → 𝓑,disjoint_left → 𝓖,mem_erase → 𝓗,mem_Ico → 𝓙,mem_powersetCard → 𝓛,mem_sigma → 𝓜,mem_biUnion → 𝓠,card_erase_of_mem → 𝓡,card_le_card → 𝓣,filter_subset → 𝓦,sum_eq_zero → 𝓧,prod_insert → 𝓨,dvd_prod_of_mem → 𝓩,mem_sdiff → 𝓭,prod_mul_distrib → 𝓰,sum_bij → 𝓱,mem_singleton → 𝓲,sum_comm → 𝓳,card_image_of_injective → 𝓵,sum_biUnion → 𝓽,sum_image → 𝓾,prod_ne_zero_iff → 𝓿,prod_inv_distrib → 𝔀,sum_insert → 𝔁,sum_product' → 𝔄,prod_filter_mul_prod_filter_not → 𝔇,prod_div_distrib → 𝔎,prod_cons → 𝔒,sum_div → 𝔔,prod_eq_multiset_prod → 𝔞,prod_const_one → 𝔟,sum_filter → 𝔢,prod_univ_sum → 𝔥,prod_coe_sort → 𝔦,filter_eq_empty_iff → 𝔧,notMem_empty → 𝔫,prod_bij → 𝔭,mem_image_of_mem → 𝔱,sum_fiberwise_of_maps_to → 𝔺,cons_induction → 𝔿,Ioc → 𝕀,mem_pi → 𝕁,prod_pos → 𝕉,card_le_card_of_injOn → 𝕌,card_insert_of_notMem → 𝕍,sum_mul → 𝕓,prod_eq_one → 𝕕,prod_pow_eq_pow_sum → 𝕗,card_range → 𝕞,mem_insert_of_mem → 𝕠,sum_sigma → 𝕣,sum_boole → 𝕤,mem_union → 𝕥,mem_insert_self → 𝕩,prod_ite → 𝕪,card_bij → 𝕫,sum_range_succ → 𝕭,mul_prod_erase → 𝕮,disjoint_sdiff → 𝕯,add_sum_erase → 𝕶,card_filter_add_card_filter_not → 𝕷,prod_eq_zero → 𝕺,induction_on → 𝕻,subset_univ → 𝕽,prod_le_one → 𝕾,prod_attach → 𝕿,subset_iff → 𝖁,sum_empty → 𝖆,prod_sum → 𝖌,card_pos → 𝖍,sum_range_add_sum_Ico → 𝖑,nonempty_iff_ne_empty → 𝖒,mem_coe → 𝖖,prod_dvd_of_coprime → 𝖚,subset_union_left → ā,filter_singleton → Ą,mem_cons_of_mem → Ċ,sum_const_zero → ď,sum_range_one → Ĕ,card_union_le → ĕ,card_powerset → Ė,insert_erase → Ĝ,erase_subset → ĝ,sup_lt_iff → Ĥ,sum_sigma' → ĥ,prod_sdiff → Ħ,prod_pow → ī,mem_Ioc → Ĳ,dvd_sum → ĳ,le_sup → ķ
open Finset.HasAntidiagonal renaming mem_antidiagonal → 𝕇
open Finset.Subset renaming rfl → 𝕱,trans → Ń
open Fintype renaming piFinset → 𝒢,mem_piFinset → 𝒣,card_fin → 𝓈,card_piFinset → 𝓸,card_pi → Ĩ
open Function renaming update → 𝓫,Injective → 𝔓
open Int renaming castRingHom → 𝒬,ofNat_dvd → 𝕈,cast_natCast → Ķ
open Multiset renaming count_replicate → 𝒴,mem_toFinset → 𝒹,replicate → 𝒽,mem_filter → 𝓔,count_sum' → 𝓶,le_iff_count → 𝓷,prod_sum → 𝔈,eq_of_mem_replicate → 𝔊,count_filter_of_pos → 𝔋,count_eq_zero → 𝔏,mem_of_mem_filter → 𝔣,mem_sum → 𝔤,prod_add → 𝔴,count_ne_zero → 𝔵,mem_add → 𝔹,prod_dvd_prod_of_le → 𝕃,filter_add → 𝕆,count → 𝕐,prod_zero → 𝕑,toFinset_card_le → 𝕖,map_id' → 𝕟,filter_eq_nil → 𝕦,toFinset_add → 𝕨,count_replicate_self → 𝖄,filter_eq_self → 𝖞,count_add → ē
open Nat renaming cast_nonneg → 𝒨,cast_pos → 𝒾,one_le_iff_ne_zero → 𝓁,ceil_lt_add_one → 𝓮,lt_succ_iff → 𝓴,le_ceil → 𝔘,mul_le_mul_right → 𝔙,lt_floor_add_one → 𝔚,cast_zero → 𝔛,floor_le → 𝔬,mul_le_mul_left → 𝔮,div_le_self → 𝔲,pos_of_ne_zero → 𝔷,cast_mul → 𝔾,mod_eq_of_lt → 𝕄,cast_ne_zero → 𝕅,div_le_div_right → 𝕎,div_mul_le_self → 𝕔,cast_sub → 𝕘,cast_pow → 𝕙,cast_ofNat → 𝕝,zero_le → 𝕢,cast_prod → 𝕧,cast_add → 𝕰,mod_add_div → 𝕳,div_add_mod → 𝕴,pow_log_le_self → 𝖀,div_mul_cancel → 𝖂,add_sub_cancel → 𝖃,le_floor → 𝖉,div_eq_of_lt → 𝖓,Coprime → 𝖕,mul_add_div → 𝖛,mod_lt → Ă,floor_mono → ă,le_of_dvd → Č,ceil_mono → č,succ_pos → Ę,cast_one → ę,card_Icc → Ě,eq_zero_of_le_zero → ě,div_pos → Ģ,cast_le → ģ,pos_iff_ne_zero → ħ,sub_add_cancel → Ī,succ_le_of_lt → ı,cast_eq_zero → ĵ,mul_le_mul → ļ,mul_div_le → Ľ,cast_sum → ł
open Polynomial renaming natDegree_mul → 𝒲,natDegree_le_of_dvd → 𝒷,modByMonic_add_div → 𝓆,mul_coeff_zero → 𝓊,leadingCoeff_mul → 𝓍,modByMonic_eq_zero_iff_dvd → 𝓐,degree_eq_natDegree → 𝓢,eq_one_of_monic_natDegree_zero → 𝓪,leadingCoeff_ne_zero → 𝓯,natDegree_prod → 𝔅,isUnit_iff_degree_eq_zero → 𝔌,eq_of_monic_of_associated → 𝔍,natDegree_X_pow → 𝔑,natDegree → 𝔕,degree_X_pow → 𝔗,coeff_eq_zero_of_natDegree_lt → 𝔜,finsetSum_coeff → 𝔡,natDegree_pow → 𝔨,monic_X → 𝔪,coeff_X_pow → 𝔯,coeff_C_mul → 𝔰,degree_modByMonic_lt → 𝔶,natDegree_sub_le → 𝕂,map_pow → 𝕊,add_modByMonic → 𝕒,natDegree_add_eq_left_of_degree_lt → 𝕚,map_X → 𝕜,natDegree_lt_natDegree → 𝕸,modByMonic_eq_self_iff → 𝕹,zero_divByMonic → 𝖇,modByMonic_one → 𝖋,degree_sum_le → 𝖎,degree_ne_bot → 𝖏,degree_mul_le → 𝖐,natDegree_X → 𝖗,degree_zero → 𝖘,degree_C_le → 𝖙,degree_mul → 𝖜,coeff_zero → 𝖝,coeff_add → 𝖟,X_dvd_iff → Ā,map_sum → ć,map_mul → Ĉ,map_add → ĉ,map_C → Ē,smul_modByMonic → Ņ,smul_eq_C_mul → ņ,not_isUnit_X → Ň,normalize_eq_self_iff_monic → ň
open Real renaming log → 𝒝,exp → 𝒞,rpow_nonneg → 𝒩,exp_nat_mul → 𝒯,exp_pos → 𝒺,rpow_le_rpow_of_exponent_le → 𝒻,log_le_log → 𝓀,exp_log → 𝓉,exp_le_exp → 𝓋,rpow_pos_of_pos → 𝓌,exp_add → 𝓒,rpow_add → 𝓓,rpow_natCast → 𝓘,log_le_sub_one_of_pos → 𝓚,exp_one_lt_d9 → 𝓬,rpow_le_rpow → 𝓹,rpow_mul → 𝓻,log_nonneg → 𝓼,rpow_one → 𝔂,rpow_neg → 𝔃,mul_rpow → 𝔆,rpow_def_of_pos → 𝔉,add_one_le_exp → 𝔐,log_pos → 𝔝,log_exp → 𝔩,log_two_lt_d9 → 𝔳,exp_one_gt_d9 → 𝕛,exp_sum → 𝕬,rpow_neg_one → 𝖅,log_inv → Đ,sqrt → ĭ,norm_eq_abs → İ,rpow_sub → ĺ,exp_zero → Ļ,log_pow → Ŀ,log_div → ŀ,exp_neg → Ł
open Set renaming InjOn → 𝕼,mem_univ → 𝖈,finite_range → Ĵ
open ZMod renaming val_lt → 𝕡,natCast_eq_zero_iff → Ć,val_natCast_of_lt → đ,card → Ĭ,val_natCast → Į,val_eq_zero → į,val → ĸ,val_zero → Ĺ,val_add → ľ


/-! Proof of `Green93.green_93.variants.bskk_large.R2.H2.R1.H2`. -/

open scoped BigOperators Classical
open Polynomial

namespace BSKKH2

def p4 : Fin 4 → ℕ := ![2, 3, 5, 7]

lemma p4_prime (i : Fin 4) : (p4 i).Prime := by
  fin_cases i <;> decide

instance instFactP4Prime (i : Fin 4) : Fact (p4 i).Prime := ⟨p4_prime i⟩

lemma p4_pos (i : Fin 4) : 0 < p4 i := (p4_prime i).pos

lemma prod_p4 : (∏ i : Fin 4, p4 i) = 210 := by decide

lemma p4_dvd_210 (i : Fin 4) : p4 i ∣ 210 := by
  fin_cases i <;> decide

lemma p4_coprime {i j : Fin 4} (hij : i ≠ j) : 𝖕 (p4 i) (p4 j) := by
  fin_cases i <;> fin_cases j <;> simp_all [p4] <;> decide

noncomputable def e (x : ℝ) : ℂ := Ď (2 * Real.pi * 𝕏 * (x : ℂ))

lemma e_zero : e 0 = 1 := by
  simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Ġ, mul_add, Complex.exp_add]

lemma e_nat_mul (k : ℕ) (x : ℝ) : e (k * x) = (e x) ^ k := by
  simp only [e, Complex.ofReal_mul, 𝔸, ← ė]
  congr 1; ring

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  have h : 2 * Real.pi * 𝕏 * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * 𝕏) := by
    push_cast; ring
  simp only [e, h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  rw [e_add, e_int, mul_one]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  have h : 2 * Real.pi * 𝕏 * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * 𝕏 := by
    push_cast; ring
  rw [e, h, Complex.norm_exp_ofReal_mul_I]

lemma e_eq_one_iff (x : ℝ) : e x = 1 ↔ ∃ k : ℤ, x = k := by
  rw [e, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * 𝕏 : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (x : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      rw [hn]; ring
    exact_mod_cast h1
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast; ring

lemma phase_pow_eq_e {Q R l k : ℕ} (hQR : Q * R = 210) :
    Ď (𝕏 * ((Real.pi / 105 : ℝ) : ℂ)) ^ (k * R + l * Q) =
      e ((k : ℝ) / Q + (l : ℝ) / R) := by
  have hQ : (Q : ℝ) ≠ 0 := by
    intro h; rw [ĵ] at h; rw [h, zero_mul] at hQR; omega
  have hR : (R : ℝ) ≠ 0 := by
    intro h; rw [ĵ] at h; rw [h, mul_zero] at hQR; omega
  have hQR' : (Q : ℂ) * (R : ℂ) = 210 := by exact_mod_cast hQR
  have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  rw [← ė, e]
  congr 1
  have hfracC : (((k * R + l * Q : ℕ) : ℂ) / 210) = ((k : ℂ) / Q + (l : ℂ) / R) := by
    push_cast
    rw [← hQR']
    field_simp
  simp only [Ġ, ğ, 𝔸, Complex.ofReal_ofNat]
  rw [← hfracC]
  push_cast
  ring

noncomputable def muHat (M : ℕ) (x : ℝ) : ℂ :=
  (∑ j ∈ 𝒦 (M + 1), e ((j : ℝ) * x)) / ((M + 1 : ℕ) : ℂ)

lemma muHat_add_int (M : ℕ) (x : ℝ) (k : ℤ) : muHat M (x + k) = muHat M x := by
  simp only [muHat]
  congr 1
  apply 𝒠 rfl
  intro j _
  have h : (j : ℝ) * (x + (k : ℝ)) = (j : ℝ) * x + ((j : ℤ) * k : ℤ) := by push_cast; ring
  rw [h, e_add_int]

lemma norm_muHat_le_one (M : ℕ) (x : ℝ) : ‖muHat M x‖ ≤ 1 := by
  rw [muHat, norm_div]
  have hpos : (0 : ℝ) < ‖((M + 1 : ℕ) : ℂ)‖ := by rw [𝔖]; positivity
  rw [div_le_one hpos]
  calc ‖∑ j ∈ 𝒦 (M + 1), e ((j : ℝ) * x)‖
      ≤ ∑ j ∈ 𝒦 (M + 1), ‖e ((j : ℝ) * x)‖ := norm_sum_le _ _
    _ = ∑ _j ∈ 𝒦 (M + 1), (1 : ℝ) := 𝒠 rfl (fun j _ => norm_e _)
    _ = ((M + 1 : ℕ) : ℝ) := by simp
    _ = ‖((M + 1 : ℕ) : ℂ)‖ := (𝔖 (M + 1)).symm

lemma norm_muHat_lt_one_of_not_int {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : ¬ ∃ k : ℤ, x = k) :
    ‖muHat M x‖ < 1 := by
  have he_ne : e x ≠ 1 := fun h => hx ((e_eq_one_iff x).mp h)
  have hpair_lt : ‖1 + e x‖ < 2 := by
    have hre_lt : (e x).re < 1 := by
      have hle : (e x).re ≤ 1 := by
        calc (e x).re ≤ ‖e x‖ := Complex.re_le_norm (e x)
          _ = 1 := norm_e x
      refine lt_of_le_of_ne hle ?_
      intro hre
      apply he_ne
      have hsq : (e x).re ^ 2 + (e x).im ^ 2 = 1 := by
        have h1 : 𝖔 (e x) = 1 := by
          rw [← 𝖊, norm_e]; norm_num
        simpa [𝕲, sq] using h1
      have him : (e x).im = 0 := by nlinarith
      exact Complex.ext hre him
    have hnsq : ‖1 + e x‖ ^ 2 < 4 := by
      have h1 : ‖1 + e x‖ ^ 2 = 𝖔 (1 + e x) := 𝖊 _
      have h2 : 𝖔 (e x) = 1 := by rw [← 𝖊, norm_e]; norm_num
      rw [h1, 𝕲]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      have h3 : (e x).re * (e x).re + (e x).im * (e x).im = 1 := by simpa [𝕲] using h2
      nlinarith
    nlinarith [norm_nonneg (1 + e x)]
  rw [muHat, norm_div]
  have hpos : (0 : ℝ) < ‖((M + 1 : ℕ) : ℂ)‖ := by rw [𝔖]; positivity
  rw [div_lt_one hpos]
  have hsplit : ∑ j ∈ 𝒦 (M + 1), e ((j : ℝ) * x) =
      (1 + e x) + ∑ j ∈ 𝓏 2 (M + 1), e ((j : ℝ) * x) := by
    have h2 : 2 ≤ M + 1 := by omega
    rw [← 𝖑 _ h2]
    simp [𝕭, e_zero]
  calc ‖∑ j ∈ 𝒦 (M + 1), e ((j : ℝ) * x)‖
      = ‖(1 + e x) + ∑ j ∈ 𝓏 2 (M + 1), e ((j : ℝ) * x)‖ := by rw [hsplit]
    _ ≤ ‖1 + e x‖ + ‖∑ j ∈ 𝓏 2 (M + 1), e ((j : ℝ) * x)‖ := norm_add_le _ _
    _ ≤ ‖1 + e x‖ + ∑ j ∈ 𝓏 2 (M + 1), ‖e ((j : ℝ) * x)‖ :=
        add_le_add le_rfl (norm_sum_le _ _)
    _ = ‖1 + e x‖ + ((M + 1 - 2 : ℕ) : ℝ) := by
        congr 1
        calc ∑ j ∈ 𝓏 2 (M + 1), ‖e ((j : ℝ) * x)‖
            = ∑ _j ∈ 𝓏 2 (M + 1), (1 : ℝ) := 𝒠 rfl (fun j _ => norm_e _)
          _ = ((M + 1 - 2 : ℕ) : ℝ) := by simp
    _ < 2 + ((M + 1 - 2 : ℕ) : ℝ) := by linarith
    _ = ((M + 1 : ℕ) : ℝ) := by
        have : (M + 1 - 2 : ℕ) + 2 = M + 1 := by omega
        have : ((M + 1 - 2 : ℕ) : ℝ) + 2 = ((M + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
    _ = ‖((M + 1 : ℕ) : ℂ)‖ := (𝔖 (M + 1)).symm

noncomputable def resDiv {p : ℕ} [Fact p.Prime] (A D : (ZMod p)[X]) : ZMod p :=
  if D.natDegree = 0 then 0 else (A %ₘ D).coeff (D.natDegree - 1)

lemma resDiv_zero_left {p : ℕ} [Fact p.Prime] (D : (ZMod p)[X]) : resDiv 0 D = 0 := by
  simp [resDiv]

lemma resDiv_add {p : ℕ} [Fact p.Prime] (A B D : (ZMod p)[X]) (_hD : D.Monic) :
    resDiv (A + B) D = resDiv A D + resDiv B D := by
  unfold resDiv
  split_ifs
  · simp
  · rw [𝕒, 𝖟]

lemma resDiv_C_mul {p : ℕ} [Fact p.Prime] (c : ZMod p) (A D : (ZMod p)[X]) :
    resDiv (C c * A) D = c * resDiv A D := by
  unfold resDiv
  split_ifs
  · simp
  · rw [← ņ, Ņ, Polynomial.coeff_smul, smul_eq_mul]

lemma resDiv_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (S : Finset ι) (f : ι → (ZMod p)[X])
    (D : (ZMod p)[X]) (hD : D.Monic) :
    resDiv (∑ i ∈ S, f i) D = ∑ i ∈ S, resDiv (f i) D := by
  induction S using 𝕻 with
  | empty => simp [resDiv_zero_left]
  | insert a s ha ih =>
    rw [𝔁 ha, resDiv_add _ _ _ hD, ih, 𝔁 ha]

lemma resDiv_eq_zero_of_dvd {p : ℕ} [Fact p.Prime] {A D : (ZMod p)[X]} (hD : D.Monic) (hdvd : D ∣ A) :
    resDiv A D = 0 := by
  unfold resDiv
  split_ifs
  · rfl
  · rw [(𝓐 hD).mpr hdvd, 𝖝]

lemma resDiv_mul_cancel_left {p : ℕ} [Fact p.Prime] {K A H : (ZMod p)[X]}
    (hK : K.Monic) (hH : H.Monic) :
    resDiv (K * A) (K * H) = resDiv A H := by
  have hKH : (K * H).Monic := hK.mul hH
  have hdegKH : (K * H).natDegree = K.natDegree + H.natDegree := 𝒲 hK.ne_zero hH.ne_zero
  set Q := A /ₘ H
  set R := A %ₘ H
  have hdiv : R + H * Q = A := 𝓆 A H
  have hmod : (K * A) %ₘ (K * H) = K * R := by
    have heq : K * A = K * R + (K * H) * Q := by rw [← hdiv]; ring
    have hzero_mod : ((K * H) * Q) %ₘ (K * H) = 0 :=
      (𝓐 hKH).mpr (dvd_mul_right _ _)
    rw [heq, 𝕒, hzero_mod, add_zero]
    rw [𝕹 hKH]
    by_cases hR0 : R = 0
    · rw [hR0, mul_zero, 𝖘]
      exact bot_lt_iff_ne_bot.mpr (𝖏.mpr hKH.ne_zero)
    · have hRlt : R.degree < H.degree := 𝔶 A hH
      rw [𝖜, 𝖜]
      exact WithBot.add_lt_add_left (𝖏.mpr hK.ne_zero) hRlt
  by_cases hH0 : H.natDegree = 0
  · have hH1 : H = 1 := 𝓪 hH hH0
    have hR0 : R = 0 := by
      rw [show R = A %ₘ H from rfl, hH1, 𝖋]
    simp only [resDiv, hH0, ↓reduceIte, hmod, hR0, mul_zero, 𝖝, ite_self]
  · have hKH0 : K.natDegree + H.natDegree ≠ 0 := by omega
    simp only [resDiv, hH0, hdegKH, hKH0, ↓reduceIte, hmod]
    have hsub : K.natDegree + H.natDegree - 1 = K.natDegree + (H.natDegree - 1) := by omega
    rw [hsub, Polynomial.coeff_mul]
    have hRdeg : ∀ j, H.natDegree - 1 < j → R.coeff j = 0 := by
      intro j hj
      by_cases hR0 : R = 0
      · simp [hR0]
      · apply 𝔜
        have hlt : R.natDegree < H.natDegree := Polynomial.natDegree_modByMonic_lt A hH (by
          intro h1; rw [h1, Polynomial.natDegree_one] at hH0; exact hH0 rfl)
        omega
    rw [𝒶 (K.natDegree, H.natDegree - 1)]
    · rw [hK.coeff_natDegree, one_mul]
    · intro ⟨a, b⟩ hab hne
      rw [𝕇] at hab
      by_cases ha : K.natDegree < a
      · rw [𝔜 ha, zero_mul]
      · have hb : H.natDegree - 1 < b := by
          have : a ≠ K.natDegree ∨ b ≠ H.natDegree - 1 := by
            by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
          omega
        rw [hRdeg b hb, mul_zero]
    · intro hnot
      exfalso
      exact hnot (𝕇.mpr rfl)

lemma resDiv_X_pow_eq_zero_iff_dvd {p : ℕ} [Fact p.Prime] {A D : (ZMod p)[X]} (hD : D.Monic) :
    (∀ j < D.natDegree, resDiv (X ^ j * A) D = 0) ↔ D ∣ A := by
  constructor
  · intro h
    rw [← 𝓐 hD]
    by_contra hR0
    set R := A %ₘ D
    have hRlt : R.natDegree < D.natDegree := by
      have hdeg := 𝔶 A hD
      exact 𝕸 hR0 hdeg
    have hD0 : D.natDegree ≠ 0 := by omega
    let j := D.natDegree - 1 - R.natDegree
    have hj : j < D.natDegree := by omega
    have h0 := h j hj
    have hmod_eq : (X ^ j * A) %ₘ D = X ^ j * R := by
      have hdiv : R + D * (A /ₘ D) = A := 𝓆 A D
      have h1 : (X ^ j * A) %ₘ D = (X ^ j * R) %ₘ D := by
        have heq : X ^ j * A = X ^ j * R + D * (X ^ j * (A /ₘ D)) := by
          calc X ^ j * A = X ^ j * (R + D * (A /ₘ D)) := by rw [hdiv]
            _ = X ^ j * R + D * (X ^ j * (A /ₘ D)) := by ring
        have hzero : (D * (X ^ j * (A /ₘ D))) %ₘ D = 0 :=
          (𝓐 hD).mpr (dvd_mul_right _ _)
        rw [heq, 𝕒, hzero, add_zero]
      rw [h1, 𝕹 hD]
      have hdeg_le : (X ^ j * R).natDegree = D.natDegree - 1 := by
        rw [𝒲 (pow_ne_zero j 𝔪.ne_zero) hR0, 𝔑]
        omega
      rw [𝓢 (mul_ne_zero (pow_ne_zero j 𝔪.ne_zero) hR0), 𝓢 hD.ne_zero, hdeg_le]
      exact WithBot.coe_lt_coe.mpr (Nat.sub_lt (𝔷 hD0) zero_lt_one)
    simp only [resDiv, hD0, ↓reduceIte, hmod_eq] at h0
    have hcoeff : (X ^ j * R).coeff (D.natDegree - 1) = R.leadingCoeff := by
      have h1 : D.natDegree - 1 = R.natDegree + j := by omega
      rw [h1, Polynomial.coeff_X_pow_mul]
      rfl
    rw [hcoeff] at h0
    exact 𝓯.mpr hR0 h0
  · intro hdvd j _
    exact resDiv_eq_zero_of_dvd hD (dvd_mul_of_dvd_right hdvd _)

noncomputable def PolyLt (p d : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] :=
  (𝒤 : Finset (Fin d → Fin p)).image fun c =>
    ∑ j : Fin d, C ((c j : ℕ) : ZMod p) * X ^ (j : ℕ)

noncomputable def MonicP (p d : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] :=
  (PolyLt p d).image fun r => X ^ d + r

lemma mem_PolyLt_iff {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ PolyLt p d ↔ (f = 0 ∨ f.natDegree < d) ∧ (d = 0 → f = 0) := by
  constructor
  · intro hf
    rcases 𝒳.mp hf with ⟨c, _, rfl⟩
    constructor
    · by_cases hd : d = 0
      · subst hd; left; simp
      · right
        have hle : (∑ j : Fin d, C ((c j : ℕ) : ZMod p) * X ^ (j : ℕ)).natDegree ≤ d - 1 :=
          Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => by
            have := Polynomial.natDegree_C_mul_X_pow_le ((c j : ℕ) : ZMod p) (j : ℕ)
            omega)
        omega
    · intro hd; subst hd; simp
  · rintro ⟨hdeg, h0⟩
    refine 𝒳.mpr ⟨fun j : Fin d => ⟨(f.coeff j.1).val, 𝕡 _⟩, 𝒡 _, ?_⟩
    ext k
    simp only [𝔡, 𝔰, 𝔯, mul_ite, mul_one, mul_zero]
    by_cases hk : k < d
    · rw [𝒶 (⟨k, hk⟩ : Fin d)]
      · simp
      · intro j _ hj; simp [show k ≠ j.1 from fun h => hj (Fin.ext h.symm)]
      · intro h; exact absurd (𝒡 _) h
    · rw [𝓧 (fun j _ => by simp [show k ≠ j.1 by omega])]
      rcases hdeg with rfl | hlt
      · simp
      · exact (𝔜 (by omega)).symm

lemma card_PolyLt {p d : ℕ} [Fact p.Prime] : (PolyLt p d).card = p ^ d := by
  rw [PolyLt, 𝓵]
  · simp
  · intro c₁ c₂ h
    ext j
    have hcoeff := congr_arg (fun f => f.coeff j.1) h
    simp only [𝔡, 𝔰, 𝔯, mul_ite, mul_one, mul_zero] at hcoeff
    rw [𝒶 j, 𝒶 j] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      have hval := congr_arg ĸ hcoeff
      simp only [Į, 𝕄 (c₁ j).2, 𝕄 (c₂ j).2] at hval
      exact hval
    · intro i _ hi; simp [show j.1 ≠ i.1 from fun h => hi (Fin.ext h.symm)]
    · intro h'; exact absurd (𝒡 j) h'
    · intro i _ hi; simp [show j.1 ≠ i.1 from fun h => hi (Fin.ext h.symm)]
    · intro h'; exact absurd (𝒡 j) h'

lemma PolyLt_add_mem {p d : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]}
    (hf : f ∈ PolyLt p d) (hg : g ∈ PolyLt p d) : f + g ∈ PolyLt p d := by
  rw [mem_PolyLt_iff] at hf hg ⊢
  constructor
  · by_cases hd : d = 0
    · left; rw [hf.2 hd, hg.2 hd, add_zero]
    · right
      have hf' : f.natDegree < d := by rcases hf.1 with rfl | h; simp; omega; exact h
      have hg' : g.natDegree < d := by rcases hg.1 with rfl | h; simp; omega; exact h
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le f g) (max_lt hf' hg')
  · intro hd; rw [hf.2 hd, hg.2 hd, add_zero]

lemma modByMonic_mem_PolyLt {p : ℕ} [Fact p.Prime] (A D : (ZMod p)[X]) (hD : D.Monic) :
    A %ₘ D ∈ PolyLt p D.natDegree := by
  rw [mem_PolyLt_iff]
  constructor
  · by_cases h0 : A %ₘ D = 0
    · exact Or.inl h0
    · right
      exact 𝕸 h0 (𝔶 A hD)
  · intro hd
    have hD1 : D = 1 := 𝓪 hD hd
    rw [hD1, 𝖋]

lemma sum_e_resDiv_eq_ite {p : ℕ} [Fact p.Prime] {A D : (ZMod p)[X]} (hD : D.Monic) :
    (∑ B ∈ PolyLt p D.natDegree, e (((resDiv (A * B) D).val : ℝ) / (p : ℝ))) =
      if D ∣ A then ((p ^ D.natDegree : ℕ) : ℂ) else 0 := by
  have hp_pos : (0 : ℝ) < p := 𝒾.mpr (Fact.out : p.Prime).pos
  split_ifs with hdvd
  · calc ∑ B ∈ PolyLt p D.natDegree, e (((resDiv (A * B) D).val : ℝ) / (p : ℝ))
        = ∑ _B ∈ PolyLt p D.natDegree, (1 : ℂ) := by
          apply 𝒠 rfl
          intro B _
          rw [resDiv_eq_zero_of_dvd hD (dvd_mul_of_dvd_left hdvd B), Ĺ, 𝔛, zero_div, e_zero]
      _ = ((p ^ D.natDegree : ℕ) : ℂ) := by simp [card_PolyLt]
  · have hex : ∃ j < D.natDegree, resDiv (X ^ j * A) D ≠ 0 := by
      by_contra hall; push Not at hall
      exact hdvd ((resDiv_X_pow_eq_zero_iff_dvd hD).mp hall)
    obtain ⟨j, hj, hne⟩ := hex
    let B₀ : (ZMod p)[X] := X ^ j
    have hB₀_mem : B₀ ∈ PolyLt p D.natDegree := by
      rw [mem_PolyLt_iff]
      refine ⟨Or.inr (by simp [B₀, hj]), fun hd => by omega⟩
    have hres_ne : resDiv (A * B₀) D ≠ 0 := by rwa [mul_comm]
    have he_ne : e (((resDiv (A * B₀) D).val : ℝ) / (p : ℝ)) ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := (e_eq_one_iff _).mp h1
      have hval_pos : 0 < (resDiv (A * B₀) D).val := 𝔷 (fun h => hres_ne ((į _).mp h))
      have hval_lt : (resDiv (A * B₀) D).val < p := 𝕡 _
      have h2 : ((resDiv (A * B₀) D).val : ℝ) = (k : ℝ) * (p : ℝ) := by
        have := (div_eq_iff hp_pos.ne').mp hk; linarith
      have h3 : ((resDiv (A * B₀) D).val : ℤ) = k * (p : ℤ) := by exact_mod_cast h2
      have h4 : (p : ℤ) ∣ ((resDiv (A * B₀) D).val : ℤ) := ⟨k, by linarith⟩
      have h5 : p ∣ (resDiv (A * B₀) D).val := 𝕈.mp h4
      exact absurd (Č hval_pos h5) (not_le.mpr hval_lt)
    set S := ∑ B ∈ PolyLt p D.natDegree, e (((resDiv (A * B) D).val : ℝ) / (p : ℝ))
    have hshift : e (((resDiv (A * B₀) D).val : ℝ) / (p : ℝ)) * S = S := by
      rw [𝒪]
      refine 𝓱 (fun B _ => B + B₀) ?_ ?_ ?_ ?_
      · intro B hB; exact PolyLt_add_mem hB hB₀_mem
      · intro B₁ _ B₂ _ h; exact add_right_cancel h
      · intro B hB
        refine ⟨B - B₀, ?_, sub_add_cancel B B₀⟩
        have hneg : -B₀ ∈ PolyLt p D.natDegree := by
          rw [mem_PolyLt_iff] at hB₀_mem ⊢
          refine ⟨?_, fun hd => by rw [hB₀_mem.2 hd, neg_zero]⟩
          rcases hB₀_mem.1 with h0 | hlt
          · left; simp [h0]
          · right; rwa [Polynomial.natDegree_neg]
        simpa [sub_eq_add_neg] using PolyLt_add_mem hB hneg
      · intro B _
        rw [mul_add, resDiv_add _ _ _ hD, mul_comm (e _), ← e_add]
        have hval : (((resDiv (A * B) D + resDiv (A * B₀) D).val : ℝ) / (p : ℝ)) =
            ((resDiv (A * B) D).val : ℝ) / (p : ℝ) + ((resDiv (A * B₀) D).val : ℝ) / (p : ℝ) -
            ((((resDiv (A * B) D).val + (resDiv (A * B₀) D).val) / p : ℕ) : ℝ) := by
          have h1 : (resDiv (A * B) D + resDiv (A * B₀) D).val =
              ((resDiv (A * B) D).val + (resDiv (A * B₀) D).val) % p := ľ _ _
          have h2 : ((resDiv (A * B) D).val + (resDiv (A * B₀) D).val) =
              ((resDiv (A * B) D).val + (resDiv (A * B₀) D).val) % p +
              p * (((resDiv (A * B) D).val + (resDiv (A * B₀) D).val) / p) := (𝕳 _ _).symm
          have h3 : ((resDiv (A * B) D).val : ℝ) + ((resDiv (A * B₀) D).val : ℝ) =
              ((resDiv (A * B) D + resDiv (A * B₀) D).val : ℝ) +
              (p : ℝ) * ((((resDiv (A * B) D).val + (resDiv (A * B₀) D).val) / p : ℕ) : ℝ) := by
            rw [h1]; exact_mod_cast h2
          field_simp; linarith
        rw [hval, sub_eq_add_neg]
        let q : ℕ := ((resDiv (A * B) D).val + (resDiv (A * B₀) D).val) / p
        have hneg_int : -(q : ℝ) = ((-(q : ℤ) : ℤ) : ℝ) := by simp
        rw [hneg_int, e_add_int]
    have hzero : (e (((resDiv (A * B₀) D).val : ℝ) / (p : ℝ)) - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr he_ne)

noncomputable def psi4 (v : (i : Fin 4) → ZMod (p4 i)) : ℝ :=
  ∑ i : Fin 4, ((v i).val : ℝ) / (p4 i : ℝ)

lemma e_psi4_add (v w : (i : Fin 4) → ZMod (p4 i)) :
    e (psi4 (fun i => v i + w i)) = e (psi4 v) * e (psi4 w) := by
  simp only [psi4]
  have hprod : ∀ u : (i : Fin 4) → ZMod (p4 i),
      e (∑ i : Fin 4, ((u i).val : ℝ) / (p4 i : ℝ)) = ∏ i : Fin 4, e (((u i).val : ℝ) / (p4 i : ℝ)) := by
    intro u
    rw [e, Ğ, 𝒪, ĩ]
    rfl
  rw [hprod, hprod, hprod, ← 𝓰]
  apply 𝒰 rfl
  intro i _
  rw [← e_add]
  have hp_pos : (0 : ℝ) < p4 i := 𝒾.mpr (p4_pos i)
  have hval : (((v i + w i).val : ℝ) / (p4 i : ℝ)) =
      ((v i).val : ℝ) / (p4 i : ℝ) + ((w i).val : ℝ) / (p4 i : ℝ) -
      ((((v i).val + (w i).val) / p4 i : ℕ) : ℝ) := by
    have h1 : (v i + w i).val = ((v i).val + (w i).val) % p4 i := ľ _ _
    have h2 : (v i).val + (w i).val = ((v i).val + (w i).val) % p4 i + p4 i * (((v i).val + (w i).val) / p4 i) :=
      (𝕳 _ _).symm
    have h3 : ((v i).val : ℝ) + ((w i).val : ℝ) =
        ((v i + w i).val : ℝ) + (p4 i : ℝ) * ((((v i).val + (w i).val) / p4 i : ℕ) : ℝ) := by
      rw [h1]; exact_mod_cast h2
    field_simp; linarith
  rw [hval, sub_eq_add_neg]
  let q : ℕ := ((v i).val + (w i).val) / p4 i
  have hneg : -(q : ℝ) = ((-(q : ℤ) : ℤ) : ℝ) := by simp
  rw [hneg, e_add_int]

lemma e_psi4_sum {ι : Type*} (S : Finset ι) (f : ι → (i : Fin 4) → ZMod (p4 i)) :
    e (psi4 (fun i => ∑ a ∈ S, f a i)) = ∏ a ∈ S, e (psi4 (f a)) := by
  induction S using 𝕻 with
  | empty => simp [psi4, e_zero]
  | insert a s ha ih =>
    simp_rw [𝔁 ha]
    rw [e_psi4_add, ih, 𝓨 ha]

lemma e_psi4_nat_mul (k : ℕ) (v : (i : Fin 4) → ZMod (p4 i)) :
    e (psi4 (fun i => (k : ZMod (p4 i)) * v i)) = e ((k : ℝ) * psi4 v) := by
  induction k with
  | zero => simp [psi4, e_zero]
  | succ m ih =>
    have h1 : (fun i : Fin 4 => (((m + 1 : ℕ) : ZMod (p4 i)) * v i)) =
        fun i => ((m : ZMod (p4 i)) * v i) + v i := by
      ext i; push_cast; ring
    rw [h1, e_psi4_add, ih]
    have h2 : ((m + 1 : ℕ) : ℝ) * psi4 v = (m : ℝ) * psi4 v + psi4 v := by push_cast; ring
    rw [h2, e_add]

noncomputable def sigma4 (M n : ℕ) (G H : (i : Fin 4) → (ZMod (p4 i))[X]) : ℝ :=
  ∏ j ∈ 𝒦 (n - 1), ‖muHat M (psi4 (fun i => resDiv (X ^ (j + 1) * G i) (H i)))‖

lemma sigma4_nonneg (M n : ℕ) (G H : (i : Fin 4) → (ZMod (p4 i))[X]) :
    0 ≤ sigma4 M n G H := 𝓄 (fun _ _ => norm_nonneg _)

lemma sigma4_mul_cancel_left (M n : ℕ) {K G H : (i : Fin 4) → (ZMod (p4 i))[X]}
    (hK : ∀ i, (K i).Monic) (hH : ∀ i, (H i).Monic) :
    sigma4 M n (fun i => K i * G i) (fun i => K i * H i) = sigma4 M n G H := by
  simp only [sigma4]
  apply 𝒰 rfl
  intro j _
  congr 3
  ext i
  rw [← mul_assoc, mul_comm (X ^ (j + 1)) (K i), mul_assoc, resDiv_mul_cancel_left (hK i) (hH i)]

noncomputable def sampleSpace (M n : ℕ) : Finset (Fin n → Fin (M + 1)) :=
  𝒤.filter fun a => (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0

lemma coeff_zero_monicPoly {M n : ℕ} (hn : 1 ≤ n) (a : Fin n → Fin (M + 1)) :
    (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 = (a ⟨0, hn⟩ : ℕ) := by
  unfold Green93.monicPoly
  simp only [𝖟, 𝔯, show (0 : ℕ) ≠ n by omega, ↓reduceIte, 𝔡, 𝔰, mul_ite, mul_one, mul_zero, zero_add]
  rw [𝒶 (⟨0, hn⟩ : Fin n)]
  · simp
  · intro j _ hj
    have : (0 : ℕ) ≠ j.1 := fun h => hj (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (𝒡 _) h

lemma sampleSpace_mem_iff {M n : ℕ} (hn : 1 ≤ n) (a : Fin n → Fin (M + 1)) :
    a ∈ sampleSpace M n ↔ (a ⟨0, hn⟩ : ℕ) ≠ 0 := by
  simp [sampleSpace, coeff_zero_monicPoly hn]

lemma sum_sampleSpace_prod {M n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin (M + 1) → ℂ) :
    ∑ a ∈ sampleSpace M n, ∏ j : Fin n, f j (a j) =
      (∑ y ∈ 𝒤.filter (fun y : Fin (M + 1) => (y : ℕ) ≠ 0), f ⟨0, hn⟩ y) *
        ∏ j ∈ 𝒤.erase (⟨0, hn⟩ : Fin n), ∑ y : Fin (M + 1), f j y := by
  let S : Fin n → Finset (Fin (M + 1)) := fun j =>
    if j = ⟨0, hn⟩ then 𝒤.filter (fun y : Fin (M + 1) => (y : ℕ) ≠ 0) else 𝒤
  have hsp : sampleSpace M n = 𝒢 S := by
    ext a
    simp only [sampleSpace_mem_iff hn, 𝒣, S]
    constructor
    · intro h j
      split_ifs with hj
      · subst hj; simpa using h
      · exact 𝒡 _
    · intro h
      have h0 := h ⟨0, hn⟩
      simp only [↓reduceIte, 𝒜, 𝒡, true_and] at h0
      exact h0
  have hprod : ∑ a ∈ 𝒢 S, ∏ j : Fin n, f j (a j) = ∏ j : Fin n, ∑ y ∈ S j, f j y := by
    rw [𝖌]
    refine (𝓱 (fun p _ j => p j (𝒡 j)) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [𝒣]
      intro j
      exact (𝕁.mp hp) j (𝒡 j)
    · intro p₁ _ p₂ _ h
      funext j hj
      exact congr_fun h j
    · intro a ha
      refine ⟨fun j _ => a j, 𝕁.mpr (fun j _ => 𝒣.mp ha j), rfl⟩
    · intro p _
      exact 𝕿 𝒤 (fun j => f j (p j (𝒡 j)))
  rw [hsp, hprod, ← 𝕮 𝒤 _ (𝒡 (⟨0, hn⟩ : Fin n))]
  simp only [S, ↓reduceIte]
  congr 1
  apply 𝒰 rfl
  intro j hj
  have hne : j ≠ ⟨0, hn⟩ := (𝓗.mp hj).1
  simp [hne]

lemma card_filter_fin_ne_zero (M : ℕ) :
    (𝒤.filter (fun y : Fin (M + 1) => (y : ℕ) ≠ 0)).card = M := by
  have h : 𝒤.filter (fun y : Fin (M + 1) => (y : ℕ) ≠ 0) =
      𝒤.erase (0 : Fin (M + 1)) := by
    ext y; simp only [𝒜, 𝒡, true_and, 𝓗, ne_eq, Fin.ext_iff, Fin.val_zero, and_true]
  rw [h, 𝓡 (𝒡 _), 𝓅, 𝓈]
  omega

lemma sum_fin_e_div_eq_muHat (M : ℕ) (x : ℝ) :
    (∑ y : Fin (M + 1), e (((y : ℕ) : ℝ) * x)) / ((M + 1 : ℕ) : ℂ) = muHat M x := by
  unfold muHat
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun y : ℕ => e ((y : ℝ) * x)) (M + 1)

lemma norm_expectation_e_psi4_le_sigma4 {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    (B D : (i : Fin 4) → (ZMod (p4 i))[X]) (hD : ∀ i, (D i).Monic) :
    ‖(∑ a ∈ sampleSpace M n,
        e (psi4 (fun i => resDiv ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) * B i) (D i)))) /
      ((M * (M + 1) ^ (n - 1) : ℕ) : ℂ)‖ ≤ sigma4 M n B D := by
  have hterm : ∀ a : Fin n → Fin (M + 1),
      e (psi4 (fun i => resDiv ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) * B i) (D i))) =
      e (psi4 (fun i => resDiv (X ^ n * B i) (D i))) *
        ∏ j : Fin n, e (((a j : ℕ) : ℝ) * psi4 (fun i => resDiv (X ^ (j : ℕ) * B i) (D i))) := by
    intro a
    have hmap : ∀ i : Fin 4,
        (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) * B i =
        X ^ n * B i + ∑ j : Fin n, C (((a j : ℕ) : ZMod (p4 i))) * (X ^ (j : ℕ) * B i) := by
      intro i
      unfold Green93.monicPoly
      rw [ĉ, 𝕊, 𝕜, ć, add_mul, 𝕓]
      congr 1
      apply 𝒠 rfl
      intro j _
      rw [Ĉ, Ē, 𝕊, 𝕜]
      simp [mul_assoc]
    have hres : (fun i : Fin 4 =>
        resDiv ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) * B i) (D i)) =
        fun i => resDiv (X ^ n * B i) (D i) + ∑ j : Fin n, ((a j : ℕ) : ZMod (p4 i)) * resDiv (X ^ (j : ℕ) * B i) (D i) := by
      ext i
      rw [hmap i, resDiv_add _ _ _ (hD i), resDiv_sum _ _ _ (hD i)]
      congr 1
      apply 𝒠 rfl
      intro j _
      exact resDiv_C_mul _ _ _
    rw [hres, e_psi4_add, e_psi4_sum]
    congr 1
    apply 𝒰 rfl
    intro j _
    exact e_psi4_nat_mul (a j : ℕ) _
  simp_rw [hterm]
  rw [← 𝒪]
  have hsp_sum := sum_sampleSpace_prod (M := M) hn (fun j y => e (((y : ℕ) : ℝ) * psi4 (fun i => resDiv (X ^ (j : ℕ) * B i) (D i))))
  dsimp only at hsp_sum
  rw [hsp_sum]
  have hden : ((M * (M + 1) ^ (n - 1) : ℕ) : ℂ) =
      ((M : ℕ) : ℂ) * ∏ _j ∈ 𝒤.erase (⟨0, hn⟩ : Fin n), ((M + 1 : ℕ) : ℂ) := by
    rw [𝓑, 𝓡 (𝒡 _), 𝓅, 𝓈]
    push_cast; rfl
  rw [hden, mul_div_assoc, norm_mul, norm_e, one_mul, mul_div_mul_comm, norm_mul, ← 𝔎, norm_prod]
  have h0_le : ‖(∑ y ∈ 𝒤.filter (fun y : Fin (M + 1) => (y : ℕ) ≠ 0),
      e (((y : ℕ) : ℝ) * psi4 (fun i => resDiv (X ^ (0 : ℕ) * B i) (D i)))) / ((M : ℕ) : ℂ)‖ ≤ 1 := by
    rw [norm_div]
    have hMpos : (0 : ℝ) < ‖((M : ℕ) : ℂ)‖ := by simp; positivity
    rw [div_le_one hMpos]
    calc ‖∑ y ∈ 𝒤.filter (fun y : Fin (M + 1) => (y : ℕ) ≠ 0),
            e (((y : ℕ) : ℝ) * psi4 (fun i => resDiv (X ^ (0 : ℕ) * B i) (D i)))‖
        ≤ ∑ y ∈ 𝒤.filter (fun y : Fin (M + 1) => (y : ℕ) ≠ 0),
            ‖e (((y : ℕ) : ℝ) * psi4 (fun i => resDiv (X ^ (0 : ℕ) * B i) (D i)))‖ := norm_sum_le _ _
      _ = ∑ _y ∈ 𝒤.filter (fun y : Fin (M + 1) => (y : ℕ) ≠ 0), (1 : ℝ) := 𝒠 rfl (fun _ _ => norm_e _)
      _ = ((M : ℕ) : ℝ) := by rw [𝒼, card_filter_fin_ne_zero]; simp
      _ = ‖((M : ℕ) : ℂ)‖ := (𝔖 M).symm
  have hprod_eq : (∏ j ∈ 𝒤.erase (⟨0, hn⟩ : Fin n),
      ‖(∑ y : Fin (M + 1), e (((y : ℕ) : ℝ) * psi4 (fun i => resDiv (X ^ (j : ℕ) * B i) (D i)))) / ((M + 1 : ℕ) : ℂ)‖) =
      sigma4 M n B D := by
    unfold sigma4
    refine 𝔭 (fun j hj => (j : ℕ) - 1) ?_ ?_ ?_ ?_
    · intro j hj
      have hne : (j : ℕ) ≠ 0 := fun h => (𝓗.mp hj).1 (Fin.ext h)
      rw [𝒸]; omega
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 : (j₁ : ℕ) ≠ 0 := fun h0 => (𝓗.mp hj₁).1 (Fin.ext h0)
      have h2 : (j₂ : ℕ) ≠ 0 := fun h0 => (𝓗.mp hj₂).1 (Fin.ext h0)
      exact Fin.ext (by omega)
    · intro k hk
      rw [𝒸] at hk
      refine ⟨⟨k + 1, by omega⟩, 𝓗.mpr ⟨by intro h; simp [Fin.ext_iff] at h, 𝒡 _⟩, rfl⟩
    · intro j hj
      have hne : (j : ℕ) ≠ 0 := fun h => (𝓗.mp hj).1 (Fin.ext h)
      have hsucc : (j : ℕ) - 1 + 1 = (j : ℕ) := by omega
      rw [hsucc, sum_fin_e_div_eq_muHat]
  rw [hprod_eq]
  calc _ ≤ 1 * sigma4 M n B D := mul_le_mul_of_nonneg_right h0_le (sigma4_nonneg M n B D)
    _ = sigma4 M n B D := one_mul _

lemma abs_prob_sub_inv_norm_le_sum_sigma4 {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    (d : Fin 4 → ℕ) (D C : (i : Fin 4) → (ZMod (p4 i))[X])
    (hDm : ∀ i, (D i).Monic) (hDdeg : ∀ i, (D i).natDegree = d i) :
    |((((sampleSpace M n).filter fun a =>
        ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i).card : ℝ) /
        ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ)) -
      1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (d i))| ≤
    (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (d i))) *
      ∑ B ∈ (𝒢 (fun i : Fin 4 => PolyLt (p4 i) (d i))).filter (fun B => ∃ i, B i ≠ 0),
        sigma4 M n B D := by
  let Bset : Finset ((i : Fin 4) → (ZMod (p4 i))[X]) := 𝒢 (fun i => PolyLt (p4 i) (d i))
  let N_tot : ℕ := M * (M + 1) ^ (n - 1)
  have hN_pos : (0 : ℝ) < (N_tot : ℝ) := by positivity
  let normD : ℝ := ∏ i : Fin 4, ((p4 i : ℝ) ^ (d i))
  have hnormD_pos : 0 < normD := 𝕉 (fun i _ => pow_pos (𝒾.mpr (p4_pos i)) _)
  have hind : ∀ a : Fin n → Fin (M + 1),
      (if ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i
       then (1 : ℂ) else 0) =
      (1 / (normD : ℂ)) * ∑ B ∈ Bset,
        e (psi4 (fun i => resDiv (((Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i) * B i) (D i))) := by
    intro a
    have hprod_sum : ∑ B ∈ Bset,
        e (psi4 (fun i => resDiv (((Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i) * B i) (D i))) =
        ∏ i : Fin 4, ∑ Bi ∈ PolyLt (p4 i) (d i),
          e (((resDiv (((Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i) * Bi) (D i)).val : ℝ) / (p4 i : ℝ)) := by
      have he_prod : ∀ B : (i : Fin 4) → (ZMod (p4 i))[X],
          e (psi4 (fun i => resDiv (((Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i) * B i) (D i))) =
          ∏ i : Fin 4, e (((resDiv (((Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i) * B i) (D i)).val : ℝ) / (p4 i : ℝ)) := by
        intro B
        simp only [psi4, e, Ğ, 𝒪, ĩ]
      simp_rw [he_prod]
      rw [𝖌]
      refine (𝓱 (fun p _ i => p i (𝒡 i)) ?_ ?_ ?_ ?_).symm
      · intro p hp; rw [𝒣]; intro i; exact (𝕁.mp hp) i (𝒡 i)
      · intro p₁ _ p₂ _ h; funext i hi; exact congr_fun h i
      · intro B hB; refine ⟨fun i _ => B i, 𝕁.mpr (fun i _ => 𝒣.mp hB i), rfl⟩
      · intro p _
        exact 𝕿 𝒤 (fun i => e (((resDiv (((Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i) * p i (𝒡 i)) (D i)).val : ℝ) / (p4 i : ℝ)))
    rw [hprod_sum]
    have hfac : ∀ i : Fin 4,
        (∑ Bi ∈ PolyLt (p4 i) (d i),
          e (((resDiv (((Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i) * Bi) (D i)).val : ℝ) / (p4 i : ℝ))) =
        if D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i
        then ((p4 i ^ d i : ℕ) : ℂ) else 0 := by
      intro i
      rw [← hDdeg i]
      exact sum_e_resDiv_eq_ite (hDm i)
    simp_rw [hfac]
    split_ifs with hall
    · have hprod_eq : (∏ i : Fin 4, if D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i
          then ((p4 i ^ d i : ℕ) : ℂ) else 0) = (normD : ℂ) := by
        simp only [hall, ↓reduceIte, normD, Complex.ofReal_prod, Complex.ofReal_pow, 𝔸, 𝕙]
      rw [hprod_eq, one_div_mul_cancel (ą.mpr hnormD_pos.ne')]
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      rw [𝕺 (𝒡 i₀) (by simp [hi₀]), mul_zero]
  have havg : ((((sampleSpace M n).filter fun a =>
      ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i).card : ℂ) / (N_tot : ℂ)) =
      (1 / (normD : ℂ)) * ∑ B ∈ Bset,
        (e (psi4 (fun i => -resDiv (C i * B i) (D i))) *
          ((∑ a ∈ sampleSpace M n,
            e (psi4 (fun i => resDiv ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) * B i) (D i)))) / (N_tot : ℂ))) := by
    have hcard_eq : ((((sampleSpace M n).filter fun a =>
        ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i).card : ℂ)) =
        ∑ a ∈ sampleSpace M n,
          (if ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i
           then (1 : ℂ) else 0) := by
      rw [Finset.sum_ite, 𝒼, ď, add_zero, nsmul_eq_mul, mul_one]
    rw [hcard_eq]
    simp_rw [hind]
    rw [← 𝒪, 𝓳, mul_div_assoc, 𝔔]
    congr 1
    apply 𝒠 rfl
    intro B _
    rw [← mul_div_assoc, 𝒪]
    congr 1
    apply 𝒠 rfl
    intro a _
    have hsub_res : (fun i : Fin 4 =>
        resDiv (((Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i) * B i) (D i)) =
        fun i => (-resDiv (C i * B i) (D i)) +
          resDiv ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) * B i) (D i) := by
      ext i
      rw [sub_mul, sub_eq_add_neg, resDiv_add _ _ _ (hDm i), add_comm]
      congr 1
      have hneg : -(C i * B i) = Polynomial.C (-1 : ZMod (p4 i)) * (C i * B i) := by simp
      rw [hneg, resDiv_C_mul]; ring
    rw [hsub_res, e_psi4_add]
  have hcard_sp : (sampleSpace M n).card = N_tot := by
    have h1 := sum_sampleSpace_prod (M := M) hn (fun _ _ => (1 : ℂ))
    simp only [𝔟, 𝒼, nsmul_eq_mul, mul_one,
      card_filter_fin_ne_zero, 𝓅, 𝓈, 𝓑, 𝓡 (𝒡 _)] at h1
    have h2 : ((sampleSpace M n).card : ℂ) = ((M * (M + 1) ^ (n - 1) : ℕ) : ℂ) := by
      simpa [𝔾, 𝕙] using h1
    exact_mod_cast h2
  let Bzero : (i : Fin 4) → (ZMod (p4 i))[X] := fun _ => 0
  have hBzero_mem : Bzero ∈ Bset := by
    rw [𝒣]
    intro i; rw [mem_PolyLt_iff]; exact ⟨Or.inl rfl, fun _ => rfl⟩
  have hBzero_term :
      e (psi4 (fun i => -resDiv (C i * Bzero i) (D i))) *
        ((∑ a ∈ sampleSpace M n,
          e (psi4 (fun i => resDiv ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) * Bzero i) (D i)))) / (N_tot : ℂ)) = 1 := by
    simp only [Bzero, mul_zero, resDiv_zero_left, neg_zero, psi4, Ĺ, 𝔛,
      zero_div, ď, e_zero, one_mul, 𝒼, nsmul_eq_mul, mul_one, hcard_sp]
    exact div_self (ą.mpr hN_pos.ne')
  have hBset_erase : Bset.erase Bzero = Bset.filter (fun B => ∃ i, B i ≠ 0) := by
    ext B
    simp only [𝓗, 𝒜, Bzero]
    constructor
    · rintro ⟨hne, hmem⟩
      refine ⟨hmem, ?_⟩
      by_contra hall; push Not at hall
      exact hne (funext hall)
    · rintro ⟨hmem, ⟨i, hi⟩⟩
      exact ⟨fun h => hi (congr_fun h i), hmem⟩
  have hdiffC : ((((sampleSpace M n).filter fun a =>
      ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i).card : ℂ) / (N_tot : ℂ)) -
      (1 / (normD : ℂ)) =
      (1 / (normD : ℂ)) * ∑ B ∈ Bset.filter (fun B => ∃ i, B i ≠ 0),
        (e (psi4 (fun i => -resDiv (C i * B i) (D i))) *
          ((∑ a ∈ sampleSpace M n,
            e (psi4 (fun i => resDiv ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) * B i) (D i)))) / (N_tot : ℂ))) := by
    rw [havg, ← 𝕶 _ _ hBzero_mem, hBzero_term, hBset_erase]
    ring
  have hnorm_lhs : ‖((((sampleSpace M n).filter fun a =>
      ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i).card : ℂ) / (N_tot : ℂ)) -
      (1 / (normD : ℂ))‖ =
      |((((sampleSpace M n).filter fun a =>
        ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i).card : ℝ) / (N_tot : ℝ)) -
        1 / normD| := by
    have hcast : ((((sampleSpace M n).filter fun a =>
        ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i).card : ℂ) / (N_tot : ℂ)) -
        (1 / (normD : ℂ)) =
        ((((((sampleSpace M n).filter fun a =>
          ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) - C i).card : ℝ) / (N_tot : ℝ)) -
          1 / normD : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sub, ğ, 𝔸, Complex.ofReal_one]
    rw [hcast, ġ, İ]
  rw [← hnorm_lhs, hdiffC, norm_mul, norm_div, norm_one, ġ, İ, abs_of_pos hnormD_pos]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ‖∑ B ∈ Bset.filter (fun B => ∃ i, B i ≠ 0), _‖
      ≤ ∑ B ∈ Bset.filter (fun B => ∃ i, B i ≠ 0),
          ‖e (psi4 (fun i => -resDiv (C i * B i) (D i))) *
            ((∑ a ∈ sampleSpace M n,
              e (psi4 (fun i => resDiv ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) * B i) (D i)))) / (N_tot : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ B ∈ Bset.filter (fun B => ∃ i, B i ≠ 0), sigma4 M n B D := by
        apply 𝒥
        intro B _
        rw [norm_mul, norm_e, one_mul]
        exact norm_expectation_e_psi4_le_sigma4 hM hn B D hDm

noncomputable def MonicP0 (p d : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] :=
  (MonicP p d).filter (fun D => D.coeff 0 ≠ 0)

noncomputable def CoprimeLt (p : ℕ) [Fact p.Prime] (H : (ZMod p)[X]) : Finset (ZMod p)[X] :=
  (PolyLt p H.natDegree).filter (fun G => IsCoprime G H)

lemma mem_MonicP_iff {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ MonicP p d ↔ f.Monic ∧ f.natDegree = d := by
  constructor
  · intro hf
    rcases 𝒳.mp hf with ⟨r, hr, rfl⟩
    rw [mem_PolyLt_iff] at hr
    have hdeg : r.degree < (d : WithBot ℕ) := by
      by_cases hr0 : r = 0
      · rw [hr0, 𝖘]; exact WithBot.bot_lt_coe d
      · rcases hr.1 with h0 | hlt
        · exact absurd h0 hr0
        · rw [𝓢 hr0]
          exact WithBot.coe_lt_coe.mpr hlt
    have hdegX : r.degree < (X ^ d : (ZMod p)[X]).degree := by
      rwa [𝔗]
    constructor
    · exact Polynomial.monic_X_pow_add hdeg
    · rw [𝕚 hdegX, 𝔑]
  · rintro ⟨hm, hdeg⟩
    refine 𝒳.mpr ⟨f - X ^ d, ?_, add_sub_cancel _ _⟩
    rw [mem_PolyLt_iff]
    constructor
    · by_cases h0 : f - X ^ d = 0
      · exact Or.inl h0
      · right
        have hlt : (f - X ^ d).natDegree < d := by
          apply lt_of_le_of_ne
          · exact le_trans (𝕂 f (X ^ d)) (by simp [hdeg])
          · intro heq
            have hlc := 𝓯.mpr h0
            rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub, ← hdeg, hm.coeff_natDegree,
              hdeg, Polynomial.coeff_X_pow_self, sub_self] at hlc
            exact hlc rfl
        exact hlt
    · intro hd
      subst hd
      have hf1 : f = 1 := 𝓪 hm hdeg
      simp [hf1]

lemma card_MonicP {p d : ℕ} [Fact p.Prime] : (MonicP p d).card = p ^ d := by
  rw [MonicP, 𝓵 _ (add_right_injective _), card_PolyLt]

noncomputable def monicGcd {p : ℕ} [Fact p.Prime] (B D : (ZMod p)[X]) : (ZMod p)[X] :=
  C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcd B D

lemma monicGcd_monic {p : ℕ} [Fact p.Prime] (B : (ZMod p)[X]) {D : (ZMod p)[X]} (hD : D.Monic) :
    (monicGcd B D).Monic := by
  have hg_ne : EuclideanDomain.gcd B D ≠ 0 := by
    intro h0
    have hdvd : EuclideanDomain.gcd B D ∣ D := EuclideanDomain.gcd_dvd_right B D
    rw [h0, zero_dvd_iff] at hdvd
    exact hD.ne_zero hdvd
  have hlc_ne : (EuclideanDomain.gcd B D).leadingCoeff ≠ 0 := 𝓯.mpr hg_ne
  unfold monicGcd
  rw [Polynomial.Monic, 𝓍, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc_ne]

lemma monicGcd_dvd_left {p : ℕ} [Fact p.Prime] (B D : (ZMod p)[X]) : monicGcd B D ∣ B := by
  have h1 : EuclideanDomain.gcd B D ∣ B := EuclideanDomain.gcd_dvd_left B D
  rcases h1 with ⟨q, hq⟩
  by_cases hg0 : EuclideanDomain.gcd B D = 0
  · simp [monicGcd, hg0] at hq ⊢; exact hq
  · have hlc : (EuclideanDomain.gcd B D).leadingCoeff ≠ 0 := 𝓯.mpr hg0
    refine ⟨C (EuclideanDomain.gcd B D).leadingCoeff * q, ?_⟩
    unfold monicGcd
    calc B = EuclideanDomain.gcd B D * q := hq
      _ = (C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcd B D) *
            (C (EuclideanDomain.gcd B D).leadingCoeff * q) := by
          rw [← mul_assoc, mul_assoc (C _), mul_comm (EuclideanDomain.gcd B D) (C _), ← mul_assoc, ← map_mul,
            inv_mul_cancel₀ hlc, map_one, one_mul]

lemma monicGcd_dvd_right {p : ℕ} [Fact p.Prime] (B D : (ZMod p)[X]) : monicGcd B D ∣ D := by
  have h1 : EuclideanDomain.gcd B D ∣ D := EuclideanDomain.gcd_dvd_right B D
  rcases h1 with ⟨q, hq⟩
  by_cases hg0 : EuclideanDomain.gcd B D = 0
  · simp [monicGcd, hg0] at hq ⊢; exact hq
  · have hlc : (EuclideanDomain.gcd B D).leadingCoeff ≠ 0 := 𝓯.mpr hg0
    refine ⟨C (EuclideanDomain.gcd B D).leadingCoeff * q, ?_⟩
    unfold monicGcd
    calc D = EuclideanDomain.gcd B D * q := hq
      _ = (C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcd B D) *
            (C (EuclideanDomain.gcd B D).leadingCoeff * q) := by
          rw [← mul_assoc, mul_assoc (C _), mul_comm (EuclideanDomain.gcd B D) (C _), ← mul_assoc, ← map_mul,
            inv_mul_cancel₀ hlc, map_one, one_mul]

lemma isCoprime_div_monicGcd {p : ℕ} [Fact p.Prime] (B : (ZMod p)[X]) {D : (ZMod p)[X]} (hD : D.Monic) :
    IsCoprime (B /ₘ monicGcd B D) (D /ₘ monicGcd B D) := by
  set K := monicGcd B D
  have hKm : K.Monic := monicGcd_monic B hD
  have hKB : K * (B /ₘ K) = B := by
    have hmod : B %ₘ K = 0 := (𝓐 hKm).mpr (monicGcd_dvd_left B D)
    have h := 𝓆 B K
    rwa [hmod, zero_add] at h
  have hKD : K * (D /ₘ K) = D := by
    have hmod : D %ₘ K = 0 := (𝓐 hKm).mpr (monicGcd_dvd_right B D)
    have h := 𝓆 D K
    rwa [hmod, zero_add] at h
  have hg_ne : EuclideanDomain.gcd B D ≠ 0 := by
    intro h0; have := EuclideanDomain.gcd_dvd_right B D; rw [h0, zero_dvd_iff] at this; exact hD.ne_zero this
  have hlc : (EuclideanDomain.gcd B D).leadingCoeff ≠ 0 := 𝓯.mpr hg_ne
  have hbez := EuclideanDomain.gcd_eq_gcd_ab B D
  refine ⟨C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcdA B D,
    C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcdB B D, ?_⟩
  apply mul_left_cancel₀ hKm.ne_zero
  rw [mul_one, mul_add]
  have h1 : K * (C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcdA B D * (B /ₘ K)) =
      C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * (B * EuclideanDomain.gcdA B D) := by
    calc K * (C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcdA B D * (B /ₘ K))
        = C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * ((K * (B /ₘ K)) * EuclideanDomain.gcdA B D) := by ring
      _ = C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * (B * EuclideanDomain.gcdA B D) := by rw [hKB]
  have h2 : K * (C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcdB B D * (D /ₘ K)) =
      C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * (D * EuclideanDomain.gcdB B D) := by
    calc K * (C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcdB B D * (D /ₘ K))
        = C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * ((K * (D /ₘ K)) * EuclideanDomain.gcdB B D) := by ring
      _ = C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * (D * EuclideanDomain.gcdB B D) := by rw [hKD]
  rw [h1, h2, ← mul_add, ← hbez]
  rfl

noncomputable def delta4 (M n : ℕ) (ℓ : Fin 4 → ℕ) : ℝ :=
  (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) *
    ∑ H ∈ 𝒢 (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
      ∑ G ∈ 𝒢 (fun i : Fin 4 => CoprimeLt (p4 i) (H i)),
        sigma4 M n G H

lemma mul_divByMonic_eq_of_dvd {p : ℕ} [Fact p.Prime] {K A : (ZMod p)[X]}
    (hK : K.Monic) (hdvd : K ∣ A) : K * (A /ₘ K) = A := by
  have hmod : A %ₘ K = 0 := (𝓐 hK).mpr hdvd
  have h := 𝓆 A K
  rwa [hmod, zero_add] at h

private lemma deltaP4_step1 {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (m : ℕ) :
    (∑ d : Fin 4 → Fin (m + 1), ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
      let D : (i : Fin 4) → (ZMod (p4 i))[X] := fun i =>
        (X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
          ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * (X : (ZMod (p4 i))[X]) ^ (j : ℕ)
      if ∀ i, (D i).coeff 0 ≠ 0 then
        ⨆ e : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
          |(((𝒤 : Finset (Fin n → Fin (M + 1))).filter fun a =>
              (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
              ∀ i, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) -
                ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
              ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
            1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
      else 0) ≤
    ∑ d ∈ 𝒢 (fun _ : Fin 4 => 𝒦 (m + 1)),
      (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (d i))) *
        ∑ D ∈ 𝒢 (fun i : Fin 4 => MonicP0 (p4 i) (d i)),
          ∑ B ∈ (𝒢 (fun i : Fin 4 => PolyLt (p4 i) (d i))).filter (fun B => ∃ i, B i ≠ 0),
            sigma4 M n B D := by
  have hbij_d : ∀ f : (Fin 4 → ℕ) → ℝ,
      (∑ d : Fin 4 → Fin (m + 1), f (fun i => (d i : ℕ))) =
      ∑ d ∈ 𝒢 (fun _ : Fin 4 => 𝒦 (m + 1)), f d := by
    intro f
    refine 𝓱 (fun d _ i => (d i : ℕ)) ?_ ?_ ?_ ?_
    · intro d _; rw [𝒣]; intro i; exact 𝒸.mpr (d i).2
    · intro d₁ _ d₂ _ h; ext i; exact congr_fun h i
    · intro d hd
      refine ⟨fun i => ⟨d i, 𝒸.mp (𝒣.mp hd i)⟩, 𝒡 _, rfl⟩
    · intro d _; rfl
  rw [← hbij_d]
  apply 𝒥
  intro d _
  have hinner : ∀ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
      let D : (i : Fin 4) → (ZMod (p4 i))[X] := fun i =>
        (X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
          ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * (X : (ZMod (p4 i))[X]) ^ (j : ℕ)
      (if ∀ i, (D i).coeff 0 ≠ 0 then
        ⨆ e : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
          |(((𝒤 : Finset (Fin n → Fin (M + 1))).filter fun a =>
              (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
              ∀ i, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) -
                ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
              ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
            1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
      else 0) ≤
      if ∀ i, (D i).coeff 0 ≠ 0 then
        (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (d i : ℕ))) *
          ∑ B ∈ (𝒢 (fun i : Fin 4 => PolyLt (p4 i) (d i : ℕ))).filter (fun B => ∃ i, B i ≠ 0),
            sigma4 M n B D
      else 0 := by
    intro c
    dsimp only
    split_ifs with hc0
    · apply ciSup_le
      intro e
      have hD_mem : ∀ i : Fin 4,
          ((X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
            ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)) ∈ MonicP (p4 i) (d i : ℕ) := by
        intro i
        refine 𝒳.mpr ⟨_, 𝒳.mpr ⟨c i, 𝒡 _, rfl⟩, rfl⟩
      have hDm : ∀ i, ((X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
          ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).Monic :=
        fun i => (mem_MonicP_iff.mp (hD_mem i)).1
      have hDdeg : ∀ i, ((X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
          ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).natDegree = (d i : ℕ) :=
        fun i => (mem_MonicP_iff.mp (hD_mem i)).2
      have hfilt : (𝒤.filter fun a : Fin n → Fin (M + 1) =>
          (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∀ i : Fin 4, ((X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
              ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)) ∣
            (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) -
              ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)) =
          (sampleSpace M n).filter fun a =>
            ∀ i : Fin 4, ((X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
              ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)) ∣
            (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) -
              ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ) := by
        ext a; simp [sampleSpace]
      rw [hfilt]
      exact abs_prob_sub_inv_norm_le_sum_sigma4 hM hn (fun i => (d i : ℕ)) _ _ hDm hDdeg
    · exact le_rfl
  calc _ ≤ ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
            let D : (i : Fin 4) → (ZMod (p4 i))[X] := fun i =>
              (X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
                ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * (X : (ZMod (p4 i))[X]) ^ (j : ℕ)
            if ∀ i, (D i).coeff 0 ≠ 0 then
              (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (d i : ℕ))) *
                ∑ B ∈ (𝒢 (fun i : Fin 4 => PolyLt (p4 i) (d i : ℕ))).filter (fun B => ∃ i, B i ≠ 0),
                  sigma4 M n B D
            else 0 := 𝒥 (fun c _ => hinner c)
    _ = (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (d i : ℕ))) *
          ∑ D ∈ 𝒢 (fun i : Fin 4 => MonicP0 (p4 i) (d i : ℕ)),
            ∑ B ∈ (𝒢 (fun i : Fin 4 => PolyLt (p4 i) (d i : ℕ))).filter (fun B => ∃ i, B i ≠ 0),
              sigma4 M n B D := by
        rw [𝒪, ← 𝔢]
        refine 𝓱 (fun c _ i =>
            (X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
              ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)) ?_ ?_ ?_ ?_
        · intro c hc
          rw [𝒜] at hc
          rw [𝒣]
          intro i
          rw [MonicP0, 𝒜]
          exact ⟨𝒳.mpr ⟨_, 𝒳.mpr ⟨c i, 𝒡 _, rfl⟩, rfl⟩, hc.2 i⟩
        · intro c₁ _ c₂ _ h
          ext i j
          have hi := congr_fun h i
          have hsub := add_left_cancel hi
          have hcoeff := congr_arg (fun f => f.coeff j.1) hsub
          simp only [𝔡, 𝔰, 𝔯, mul_ite, mul_one, mul_zero] at hcoeff
          rw [𝒶 j, 𝒶 j] at hcoeff
          · simp only [↓reduceIte] at hcoeff
            have hval := congr_arg ĸ hcoeff
            simp only [Į, 𝕄 (c₁ i j).2, 𝕄 (c₂ i j).2] at hval
            exact hval
          · intro k _ hk; simp [show j.1 ≠ k.1 from fun h' => hk (Fin.ext h'.symm)]
          · intro h'; exact absurd (𝒡 j) h'
          · intro k _ hk; simp [show j.1 ≠ k.1 from fun h' => hk (Fin.ext h'.symm)]
          · intro h'; exact absurd (𝒡 j) h'
        · intro D hD
          rw [𝒣] at hD
          have hex : ∀ i : Fin 4, ∃ ci : Fin (d i : ℕ) → Fin (p4 i),
              (X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
                ∑ j : Fin (d i : ℕ), C ((ci j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ) = D i := by
            intro i
            have hm := (𝒜.mp (hD i)).1
            rcases 𝒳.mp hm with ⟨r, hr, hreq⟩
            rcases 𝒳.mp hr with ⟨ci, _, rfl⟩
            exact ⟨ci, hreq⟩
          choose c hc using hex
          refine ⟨c, 𝒜.mpr ⟨𝒡 _, fun i => ?_⟩, funext hc⟩
          dsimp only
          rw [hc i]
          exact (𝒜.mp (hD i)).2
        · intro c _; rfl

private noncomputable def AllKSet (m : ℕ) : Finset ((i : Fin 4) → (ZMod (p4 i))[X]) := 𝒢 (fun i : Fin 4 => (𝒦 (m + 1)).biUnion (fun k => MonicP (p4 i) k))

private noncomputable def AllHSet (m : ℕ) : Finset ((i : Fin 4) → (ZMod (p4 i))[X]) :=
  (𝒢 (fun i : Fin 4 => (𝒦 (m + 1)).biUnion (fun ℓ => MonicP0 (p4 i) ℓ))).filter
    (fun H => ∃ i, 1 ≤ (H i).natDegree)

private noncomputable def LHSSet (m : ℕ) :
    Finset (((i : Fin 4) → (ZMod (p4 i))[X]) × ((i : Fin 4) → (ZMod (p4 i))[X])) :=
  ((𝒢 (fun i : Fin 4 => (𝒦 (m + 1)).biUnion (fun d => MonicP0 (p4 i) d))).sigma
    (fun D => (𝒢 (fun i : Fin 4 => PolyLt (p4 i) (D i).natDegree)).filter (fun B => ∃ i, B i ≠ 0))).image
    (fun p => (p.1, p.2))

private noncomputable def RHSSet (m : ℕ) :
    Finset (((i : Fin 4) → (ZMod (p4 i))[X]) × ((i : Fin 4) → (ZMod (p4 i))[X]) × ((i : Fin 4) → (ZMod (p4 i))[X])) :=
  AllKSet m ×ˢ ((AllHSet m).sigma (fun H => 𝒢 (fun i => CoprimeLt (p4 i) (H i)))).image (fun p => (p.1, p.2))

private lemma deltaP4_LHS_eq (M n m : ℕ) :
    (∑ d ∈ 𝒢 (fun _ : Fin 4 => 𝒦 (m + 1)),
      (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (d i))) *
        ∑ D ∈ 𝒢 (fun i : Fin 4 => MonicP0 (p4 i) (d i)),
          ∑ B ∈ (𝒢 (fun i : Fin 4 => PolyLt (p4 i) (d i))).filter (fun B => ∃ i, B i ≠ 0),
            sigma4 M n B D) =
    ∑ p ∈ LHSSet m, (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (p.1 i).natDegree)) * sigma4 M n p.2 p.1 := by
  unfold LHSSet
  rw [𝓾 (by intro a _ b _ h; exact Sigma.ext (congr_arg Prod.fst h) (heq_of_eq (congr_arg Prod.snd h))), 𝕣]
  have hpart : 𝒢 (fun i : Fin 4 => (𝒦 (m + 1)).biUnion (fun d => MonicP0 (p4 i) d)) =
      (𝒢 (fun _ : Fin 4 => 𝒦 (m + 1))).biUnion
        (fun d => 𝒢 (fun i : Fin 4 => MonicP0 (p4 i) (d i))) := by
    ext D
    simp only [𝒣, 𝓠]
    constructor
    · intro h
      refine ⟨fun i => (D i).natDegree, ?_, ?_⟩
      · intro i
        dsimp only
        obtain ⟨d, hd, hDd⟩ := h i
        have hdeg := (mem_MonicP_iff.mp (𝒜.mp hDd).1).2
        rw [hdeg]; exact hd
      · intro i
        dsimp only
        obtain ⟨d, _, hDd⟩ := h i
        have hdeg := (mem_MonicP_iff.mp (𝒜.mp hDd).1).2
        rw [hdeg]; exact hDd
    · rintro ⟨d, hd, hDd⟩ i
      exact ⟨d i, hd i, hDd i⟩
  rw [hpart, 𝓽]
  · apply 𝒠 rfl
    intro d _
    rw [𝒪]
    apply 𝒠 rfl
    intro D hD
    have hDdeg : ∀ i, (D i).natDegree = d i := fun i =>
      (mem_MonicP_iff.mp (𝒜.mp (𝒣.mp hD i)).1).2
    rw [𝒪]
    simp_rw [hDdeg]
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [𝓖]
    intro D hD₁ hD₂
    apply hne; ext i
    have h1 := (mem_MonicP_iff.mp (𝒜.mp (𝒣.mp hD₁ i)).1).2
    have h2 := (mem_MonicP_iff.mp (𝒜.mp (𝒣.mp hD₂ i)).1).2
    exact h1.symm.trans h2

private lemma deltaP4_RHS_eq (M n m : ℕ) :
    ((m + 1 : ℝ) ^ 4) *
      ∑ ℓ ∈ (𝒢 (fun _ : Fin 4 => 𝒦 (m + 1))).filter (fun ℓ => ∃ i, 1 ≤ ℓ i),
        delta4 M n ℓ =
    ∑ t ∈ RHSSet m,
      (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (t.1 i).natDegree)) *
        ((1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (t.2.1 i).natDegree)) * sigma4 M n t.2.2 t.2.1) := by
  unfold RHSSet
  rw [Finset.sum_product]
  have hKsum : ∑ K ∈ AllKSet m, (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (K i).natDegree)) = ((m + 1 : ℝ) ^ 4) := by
    have hprod : ∑ K ∈ AllKSet m, (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (K i).natDegree)) =
        ∏ i : Fin 4, ∑ Ki ∈ (𝒦 (m + 1)).biUnion (fun k => MonicP (p4 i) k),
          (1 / ((p4 i : ℝ) ^ Ki.natDegree)) := by
      have h1 : ∀ K : (i : Fin 4) → (ZMod (p4 i))[X],
          (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (K i).natDegree)) =
          ∏ i : Fin 4, (1 / ((p4 i : ℝ) ^ (K i).natDegree)) := fun K => by
        rw [one_div, ← 𝔀]; simp only [one_div]
      simp_rw [h1]
      rw [𝖌]
      refine (𝓱 (fun p _ i => p i (𝒡 i)) ?_ ?_ ?_ ?_).symm
      · intro p hp; rw [AllKSet, 𝒣]; intro i; exact (𝕁.mp hp) i (𝒡 i)
      · intro p₁ _ p₂ _ h; funext i hi; exact congr_fun h i
      · intro K hK; refine ⟨fun i _ => K i, 𝕁.mpr (fun i _ => 𝒣.mp hK i), rfl⟩
      · intro p _
        exact 𝕿 𝒤 (fun i => (1 / ((p4 i : ℝ) ^ (p i (𝒡 i)).natDegree)))
    rw [hprod]
    have hsingle : ∀ i : Fin 4,
        (∑ Ki ∈ (𝒦 (m + 1)).biUnion (fun k => MonicP (p4 i) k), (1 / ((p4 i : ℝ) ^ Ki.natDegree))) = (m + 1 : ℝ) := by
      intro i
      rw [𝓽]
      · calc ∑ k ∈ 𝒦 (m + 1), ∑ Ki ∈ MonicP (p4 i) k, (1 / ((p4 i : ℝ) ^ Ki.natDegree))
            = ∑ k ∈ 𝒦 (m + 1), ∑ _Ki ∈ MonicP (p4 i) k, (1 / ((p4 i : ℝ) ^ k)) := by
              apply 𝒠 rfl; intro k _
              apply 𝒠 rfl; intro Ki hKi
              rw [(mem_MonicP_iff.mp hKi).2]
          _ = ∑ k ∈ 𝒦 (m + 1), (1 : ℝ) := by
              apply 𝒠 rfl; intro k _
              have hpne : ((p4 i : ℝ) ^ k) ≠ 0 := pow_ne_zero k (𝕅.mpr (p4_pos i).ne')
              rw [𝒼, card_MonicP, nsmul_eq_mul, 𝕙, mul_one_div_cancel hpne]
          _ = (m + 1 : ℝ) := by simp
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [𝓖]
        intro f hf₁ hf₂
        exact hne ((mem_MonicP_iff.mp hf₁).2.symm.trans (mem_MonicP_iff.mp hf₂).2)
    simp only [hsingle, 𝓑, 𝓅, 𝓈]
  have hHGsum : ∑ p ∈ ((AllHSet m).sigma (fun H => 𝒢 (fun i => CoprimeLt (p4 i) (H i)))).image (fun p => (p.1, p.2)),
        ((1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (p.1 i).natDegree)) * sigma4 M n p.2 p.1) =
      ∑ ℓ ∈ (𝒢 (fun _ : Fin 4 => 𝒦 (m + 1))).filter (fun ℓ => ∃ i, 1 ≤ ℓ i),
        delta4 M n ℓ := by
    rw [𝓾 (by intro a _ b _ h; exact Sigma.ext (congr_arg Prod.fst h) (heq_of_eq (congr_arg Prod.snd h))), 𝕣]
    have hpartH : AllHSet m =
        ((𝒢 (fun _ : Fin 4 => 𝒦 (m + 1))).filter (fun ℓ => ∃ i, 1 ≤ ℓ i)).biUnion
          (fun ℓ => 𝒢 (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i))) := by
      ext H
      simp only [AllHSet, 𝒜, 𝒣, 𝓠]
      constructor
      · rintro ⟨hH, hpos⟩
        refine ⟨fun i => (H i).natDegree, ⟨?_, hpos⟩, ?_⟩
        · intro i; dsimp only; obtain ⟨ℓ, hℓ, hHℓ⟩ := hH i; rw [(mem_MonicP_iff.mp (𝒜.mp hHℓ).1).2]; exact hℓ
        · intro i; dsimp only; obtain ⟨ℓ, _, hHℓ⟩ := hH i; rw [(mem_MonicP_iff.mp (𝒜.mp hHℓ).1).2]; exact hHℓ
      · rintro ⟨ℓ, ⟨hℓ, hpos⟩, hHℓ⟩
        refine ⟨fun i => ⟨ℓ i, hℓ i, hHℓ i⟩, ?_⟩
        obtain ⟨i, hi⟩ := hpos
        exact ⟨i, by rw [(mem_MonicP_iff.mp (𝒜.mp (hHℓ i)).1).2]; exact hi⟩
    rw [hpartH, 𝓽]
    · apply 𝒠 rfl
      intro ℓ _
      unfold delta4
      rw [𝒪]
      apply 𝒠 rfl
      intro H hH
      have hHdeg : ∀ i, (H i).natDegree = ℓ i := fun i =>
        (mem_MonicP_iff.mp (𝒜.mp (𝒣.mp hH i)).1).2
      rw [𝒪]
      simp_rw [hHdeg]
    · intro ℓ₁ _ ℓ₂ _ hne
      change Disjoint _ _
      rw [𝓖]
      intro H hH₁ hH₂
      apply hne; ext i
      have h1 := (mem_MonicP_iff.mp (𝒜.mp (𝒣.mp hH₁ i)).1).2
      have h2 := (mem_MonicP_iff.mp (𝒜.mp (𝒣.mp hH₂ i)).1).2
      exact h1.symm.trans h2
  simp_rw [← 𝒪]
  rw [hHGsum, ← 𝕓, hKsum]

private noncomputable def factorPhi
    (p : (((i : Fin 4) → (ZMod (p4 i))[X]) × ((i : Fin 4) → (ZMod (p4 i))[X]))) :
    (((i : Fin 4) → (ZMod (p4 i))[X]) × ((i : Fin 4) → (ZMod (p4 i))[X]) × ((i : Fin 4) → (ZMod (p4 i))[X])) :=
  (fun i => monicGcd (p.2 i) (p.1 i),
   fun i => p.1 i /ₘ monicGcd (p.2 i) (p.1 i),
   fun i => p.2 i /ₘ monicGcd (p.2 i) (p.1 i))

private lemma factorPhi_mem (m : ℕ) : ∀ p ∈ LHSSet m, factorPhi p ∈ RHSSet m := by
  intro p hp
  rcases 𝒳.mp hp with ⟨⟨D, B⟩, hDB, rfl⟩
  dsimp only at *
  rw [𝓜] at hDB
  obtain ⟨hD, hB⟩ := hDB
  rw [𝒣] at hD
  rw [𝒜, 𝒣] at hB
  obtain ⟨hB_lt, ⟨i₀, hi₀⟩⟩ := hB
  have hD_info : ∀ i, (D i).Monic ∧ (D i).natDegree ≤ m ∧ (D i).coeff 0 ≠ 0 := by
    intro i
    obtain ⟨d, hd, hDd⟩ := 𝓠.mp (hD i)
    rw [MonicP0, 𝒜] at hDd
    have hm := mem_MonicP_iff.mp hDd.1
    exact ⟨hm.1, by rw [hm.2]; exact 𝓴.mp (𝒸.mp hd), hDd.2⟩
  have hK_m : ∀ i, (monicGcd (B i) (D i)).Monic := fun i => monicGcd_monic (B i) (hD_info i).1
  have hKH : ∀ i, monicGcd (B i) (D i) * (D i /ₘ monicGcd (B i) (D i)) = D i :=
    fun i => mul_divByMonic_eq_of_dvd (hK_m i) (monicGcd_dvd_right (B i) (D i))
  have hKG : ∀ i, monicGcd (B i) (D i) * (B i /ₘ monicGcd (B i) (D i)) = B i :=
    fun i => mul_divByMonic_eq_of_dvd (hK_m i) (monicGcd_dvd_left (B i) (D i))
  have hH_m : ∀ i, (D i /ₘ monicGcd (B i) (D i)).Monic := by
    intro i
    have hlc := (hD_info i).1.leadingCoeff
    rw [← hKH i, 𝓍, (hK_m i).leadingCoeff, one_mul] at hlc
    exact hlc
  have hdeg_add : ∀ i, (monicGcd (B i) (D i)).natDegree + (D i /ₘ monicGcd (B i) (D i)).natDegree = (D i).natDegree := by
    intro i
    rw [← 𝒲 (hK_m i).ne_zero (hH_m i).ne_zero, hKH i]
  rw [RHSSet, 𝒱]
  refine ⟨?_, ?_⟩
  · rw [AllKSet, 𝒣]
    intro i
    rw [𝓠]
    refine ⟨(monicGcd (B i) (D i)).natDegree, 𝒸.mpr (by have := hdeg_add i; have := (hD_info i).2.1; omega), ?_⟩
    exact mem_MonicP_iff.mpr ⟨hK_m i, rfl⟩
  · refine 𝒳.mpr ⟨⟨fun i => D i /ₘ monicGcd (B i) (D i), fun i => B i /ₘ monicGcd (B i) (D i)⟩, ?_, rfl⟩
    rw [𝓜]
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [AllHSet, 𝒜, 𝒣]
      refine ⟨fun i => ?_, ?_⟩
      · rw [𝓠]
        refine ⟨(D i /ₘ monicGcd (B i) (D i)).natDegree,
          𝒸.mpr (by have := hdeg_add i; have := (hD_info i).2.1; omega), ?_⟩
        rw [MonicP0, 𝒜]
        refine ⟨mem_MonicP_iff.mpr ⟨hH_m i, rfl⟩, ?_⟩
        intro hc0
        apply (hD_info i).2.2
        rw [← hKH i, 𝓊, hc0, mul_zero]
      · refine ⟨i₀, ?_⟩
        by_contra h0; push Not at h0
        have hdeg0 : (D i₀ /ₘ monicGcd (B i₀) (D i₀)).natDegree = 0 := by omega
        have hH1 : D i₀ /ₘ monicGcd (B i₀) (D i₀) = 1 := 𝓪 (hH_m i₀) hdeg0
        have hKD : monicGcd (B i₀) (D i₀) = D i₀ := by simpa [hH1] using hKH i₀
        have hDdvdB : D i₀ ∣ B i₀ := hKD ▸ monicGcd_dvd_left (B i₀) (D i₀)
        have hBlt : (B i₀).natDegree < (D i₀).natDegree := (mem_PolyLt_iff.mp (hB_lt i₀)).1.resolve_left hi₀
        have hDleB : (D i₀).natDegree ≤ (B i₀).natDegree := 𝒷 hDdvdB hi₀
        omega
    · rw [𝒣]
      intro i
      rw [CoprimeLt, 𝒜]
      refine ⟨?_, isCoprime_div_monicGcd (B i) (hD_info i).1⟩
      rw [mem_PolyLt_iff]
      have hBi := mem_PolyLt_iff.mp (hB_lt i)
      constructor
      · by_cases hG0 : B i /ₘ monicGcd (B i) (D i) = 0
        · exact Or.inl hG0
        · right
          have hBne : B i ≠ 0 := by intro h0; apply hG0; rw [h0, 𝖇]
          have hBlt : (B i).natDegree < (D i).natDegree := hBi.1.resolve_left hBne
          have hdegB : (monicGcd (B i) (D i)).natDegree + (B i /ₘ monicGcd (B i) (D i)).natDegree = (B i).natDegree := by
            rw [← 𝒲 (hK_m i).ne_zero hG0, hKG i]
          have hdegD := hdeg_add i
          omega
      · intro hH0
        have hH1 : D i /ₘ monicGcd (B i) (D i) = 1 := 𝓪 (hH_m i) hH0
        have hKD : monicGcd (B i) (D i) = D i := by simpa [hH1] using hKH i
        have hDdvdB : D i ∣ B i := hKD ▸ monicGcd_dvd_left (B i) (D i)
        by_cases hB0 : B i = 0
        · rw [hB0, 𝖇]
        · exfalso
          have hBlt : (B i).natDegree < (D i).natDegree := hBi.1.resolve_left hB0
          have hDleB : (D i).natDegree ≤ (B i).natDegree := 𝒷 hDdvdB hB0
          omega
private lemma factorPhi_inj (m : ℕ) : 𝕼 factorPhi (LHSSet m) := by
  intro p₁ hp₁ p₂ hp₂ hEq
  have hrec : ∀ p ∈ LHSSet m, ∀ i, (factorPhi p).1 i * (factorPhi p).2.1 i = p.1 i ∧ (factorPhi p).1 i * (factorPhi p).2.2 i = p.2 i := by
    intro p hp i
    rcases 𝒳.mp hp with ⟨⟨D, B⟩, hDB, rfl⟩
    rw [𝓜, 𝒣] at hDB
    obtain ⟨d, _, hDd⟩ := 𝓠.mp (hDB.1 i)
    have hDm := (mem_MonicP_iff.mp (𝒜.mp hDd).1).1
    have hKm := monicGcd_monic (B i) hDm
    exact ⟨mul_divByMonic_eq_of_dvd hKm (monicGcd_dvd_right (B i) (D i)),
           mul_divByMonic_eq_of_dvd hKm (monicGcd_dvd_left (B i) (D i))⟩
  ext i
  · rw [← (hrec p₁ hp₁ i).1, ← (hrec p₂ hp₂ i).1, hEq]
  · rw [← (hrec p₁ hp₁ i).2, ← (hrec p₂ hp₂ i).2, hEq]
private lemma factorPhi_val (M n m : ℕ) : ∀ p ∈ LHSSet m,
  (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (p.1 i).natDegree)) * sigma4 M n p.2 p.1 =
  (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ ((factorPhi p).1 i).natDegree)) *
    ((1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ ((factorPhi p).2.1 i).natDegree)) * sigma4 M n (factorPhi p).2.2 (factorPhi p).2.1) := by
  intro p hp
  rcases 𝒳.mp hp with ⟨⟨D, B⟩, hDB, rfl⟩
  rw [𝓜, 𝒣] at hDB
  have hDm : ∀ i, (D i).Monic := fun i => by
    obtain ⟨d, _, hDd⟩ := 𝓠.mp (hDB.1 i)
    exact (mem_MonicP_iff.mp (𝒜.mp hDd).1).1
  have hKm : ∀ i, (monicGcd (B i) (D i)).Monic := fun i => monicGcd_monic (B i) (hDm i)
  have hKH : ∀ i, monicGcd (B i) (D i) * (D i /ₘ monicGcd (B i) (D i)) = D i :=
    fun i => mul_divByMonic_eq_of_dvd (hKm i) (monicGcd_dvd_right (B i) (D i))
  have hKG : ∀ i, monicGcd (B i) (D i) * (B i /ₘ monicGcd (B i) (D i)) = B i :=
    fun i => mul_divByMonic_eq_of_dvd (hKm i) (monicGcd_dvd_left (B i) (D i))
  have hHm : ∀ i, (D i /ₘ monicGcd (B i) (D i)).Monic := fun i => by
    have hlc := (hDm i).leadingCoeff
    rw [← hKH i, 𝓍, (hKm i).leadingCoeff, one_mul] at hlc
    exact hlc
  have hsig : sigma4 M n B D = sigma4 M n (fun i => B i /ₘ monicGcd (B i) (D i)) (fun i => D i /ₘ monicGcd (B i) (D i)) := by
    have h := sigma4_mul_cancel_left M n (K := fun i => monicGcd (B i) (D i))
      (G := fun i => B i /ₘ monicGcd (B i) (D i)) (H := fun i => D i /ₘ monicGcd (B i) (D i)) hKm hHm
    have h1 : (fun i => monicGcd (B i) (D i) * (B i /ₘ monicGcd (B i) (D i))) = B := funext hKG
    have h2 : (fun i => monicGcd (B i) (D i) * (D i /ₘ monicGcd (B i) (D i))) = D := funext hKH
    rwa [h1, h2] at h
  have hnorm : (∏ i : Fin 4, ((p4 i : ℝ) ^ (D i).natDegree)) =
      (∏ i : Fin 4, ((p4 i : ℝ) ^ (monicGcd (B i) (D i)).natDegree)) *
      (∏ i : Fin 4, ((p4 i : ℝ) ^ (D i /ₘ monicGcd (B i) (D i)).natDegree)) := by
    rw [← 𝓰]
    apply 𝒰 rfl
    intro i _
    rw [← pow_add, ← 𝒲 (hKm i).ne_zero (hHm i).ne_zero, hKH i]
  simp only [factorPhi]
  rw [hsig, hnorm, ← one_div_mul_one_div, mul_assoc]

lemma deltaP4_le_sum_delta4 {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (m : ℕ) :
    (∑ d : Fin 4 → Fin (m + 1), ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
      let D : (i : Fin 4) → (ZMod (p4 i))[X] := fun i =>
        (X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
          ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * (X : (ZMod (p4 i))[X]) ^ (j : ℕ)
      if ∀ i, (D i).coeff 0 ≠ 0 then
        ⨆ e : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
          |(((𝒤 : Finset (Fin n → Fin (M + 1))).filter fun a =>
              (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
              ∀ i, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) -
                ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
              ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
            1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
      else 0) ≤
    ((m + 1 : ℝ) ^ 4) *
      ∑ ℓ ∈ (𝒢 (fun _ : Fin 4 => 𝒦 (m + 1))).filter (fun ℓ => ∃ i, 1 ≤ ℓ i),
        delta4 M n ℓ := by
  refine (deltaP4_step1 hM hn m).trans ?_
  rw [deltaP4_LHS_eq M n m, deltaP4_RHS_eq M n m]
  let g : (((i : Fin 4) → (ZMod (p4 i))[X]) × ((i : Fin 4) → (ZMod (p4 i))[X]) × ((i : Fin 4) → (ZMod (p4 i))[X])) → ℝ :=
    fun t => (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (t.1 i).natDegree)) *
      ((1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (t.2.1 i).natDegree)) * sigma4 M n t.2.2 t.2.1)
  have h1 : ∑ p ∈ LHSSet m, (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (p.1 i).natDegree)) * sigma4 M n p.2 p.1 =
      ∑ p ∈ LHSSet m, g (factorPhi p) := 𝒠 rfl (factorPhi_val M n m)
  have h2 : ∑ p ∈ LHSSet m, g (factorPhi p) = ∑ t ∈ (LHSSet m).image factorPhi, g t :=
    (𝓾 (f := g) (factorPhi_inj m)).symm
  have h3 : ∑ t ∈ (LHSSet m).image factorPhi, g t ≤ ∑ t ∈ RHSSet m, g t := 𝒭 (Finset.image_subset_iff.mpr (factorPhi_mem m))
      (fun t _ _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (sigma4_nonneg M n _ _)))
  exact h1.trans_le (h2.trans_le h3)

lemma isCoprime_X_of_coeff_zero_ne_zero {p : ℕ} [Fact p.Prime] {H : (ZMod p)[X]}
    (h0 : H.coeff 0 ≠ 0) : IsCoprime (X : (ZMod p)[X]) H := by
  have hdiv : H = C (H.coeff 0) + X * (H /ₘ X) := by
    have h1 := 𝓆 H X
    have hmod : H %ₘ X = C (H.coeff 0) := by
      rw [Polynomial.modByMonic_X, ← Polynomial.coeff_zero_eq_eval_zero]
    rw [hmod] at h1
    exact h1.symm
  refine ⟨-(C (H.coeff 0)⁻¹ * (H /ₘ X)), C (H.coeff 0)⁻¹, ?_⟩
  calc -(C (H.coeff 0)⁻¹ * (H /ₘ X)) * X + C (H.coeff 0)⁻¹ * H
      = -(C (H.coeff 0)⁻¹ * (H /ₘ X)) * X + C (H.coeff 0)⁻¹ * (C (H.coeff 0) + X * (H /ₘ X)) := by
          congr 2
    _ = C (H.coeff 0)⁻¹ * C (H.coeff 0) := by ring
    _ = C ((H.coeff 0)⁻¹ * H.coeff 0) := (map_mul C _ _).symm
    _ = 1 := by rw [inv_mul_cancel₀ h0, map_one]

lemma coprime_X_pow_mul_not_dvd {p : ℕ} [Fact p.Prime] {H G : (ZMod p)[X]}
    (hH0 : H.coeff 0 ≠ 0) (hHdeg : 1 ≤ H.natDegree) (hcop : IsCoprime G H) (t : ℕ) :
    ¬ (H ∣ X ^ t * G) := by
  have hXcop : IsCoprime (X ^ t : (ZMod p)[X]) H := (isCoprime_X_of_coeff_zero_ne_zero hH0).pow_left
  have hcop' : IsCoprime (X ^ t * G) H := hXcop.mul_left hcop
  intro hdvd
  have hunit : IsUnit H := hcop'.isUnit_of_dvd' hdvd (dvd_refl H)
  have hdeg0 : H.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  omega

lemma psi4_eq_int_div_210 (v : (i : Fin 4) → ZMod (p4 i)) :
    ∃ k : ℤ, psi4 v = (k : ℝ) / 210 ∧ ((210 : ℤ) ∣ k ↔ ∀ i, v i = 0) := by
  let k : ℤ := ∑ i : Fin 4, ((210 / p4 i : ℕ) : ℤ) * ((v i).val : ℤ)
  refine ⟨k, ?_, ?_⟩
  · unfold psi4
    have hdiv : ∀ i : Fin 4, (((210 / p4 i : ℕ) : ℤ) : ℝ) * ((v i).val : ℝ) / 210 = ((v i).val : ℝ) / (p4 i : ℝ) := by
      intro i
      have hmul : (210 / p4 i) * p4 i = 210 := 𝖂 (p4_dvd_210 i)
      have hmulR : ((210 / p4 i : ℕ) : ℝ) * (p4 i : ℝ) = 210 := by exact_mod_cast hmul
      have hqne : ((210 / p4 i : ℕ) : ℝ) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hmulR; norm_num at hmulR
      simp only [Ķ]
      rw [← hmulR, mul_div_mul_left _ _ hqne]
    calc ∑ i : Fin 4, ((v i).val : ℝ) / (p4 i : ℝ)
        = ∑ i : Fin 4, (((210 / p4 i : ℕ) : ℤ) : ℝ) * ((v i).val : ℝ) / 210 := 𝒠 rfl (fun i _ => (hdiv i).symm)
      _ = (∑ i : Fin 4, (((210 / p4 i : ℕ) : ℤ) : ℝ) * ((v i).val : ℝ)) / 210 := (𝔔 _ _ _).symm
      _ = (k : ℝ) / 210 := by simp [k]
  · constructor
    · intro h210 i
      have hpi_dvd_k : (p4 i : ℤ) ∣ k := dvd_trans (𝕈.mpr (p4_dvd_210 i)) h210
      have hother : ∀ j : Fin 4, j ≠ i → (p4 i : ℤ) ∣ ((210 / p4 j : ℕ) : ℤ) * ((v j).val : ℤ) := by
        intro j hji
        apply dvd_mul_of_dvd_left
        apply 𝕈.mpr
        have h1 : p4 i ∣ 210 / p4 j := by
          fin_cases i <;> fin_cases j <;> simp_all [p4]
        exact h1
      have hsum_erase : (p4 i : ℤ) ∣ ∑ j ∈ 𝒤.erase i, ((210 / p4 j : ℕ) : ℤ) * ((v j).val : ℤ) := ĳ (fun j hj => hother j (𝓗.mp hj).1)
      have hsplit : k = ((210 / p4 i : ℕ) : ℤ) * ((v i).val : ℤ) +
          ∑ j ∈ 𝒤.erase i, ((210 / p4 j : ℕ) : ℤ) * ((v j).val : ℤ) :=
        (𝕶 _ _ (𝒡 i)).symm
      have hterm : (p4 i : ℤ) ∣ ((210 / p4 i : ℕ) : ℤ) * ((v i).val : ℤ) := by
        have := dvd_sub hpi_dvd_k hsum_erase
        rwa [hsplit, add_sub_cancel_right] at this
      have htermN : p4 i ∣ (210 / p4 i) * (v i).val := by
        exact 𝕈.mp (by simpa using hterm)
      have hcop : 𝖕 (p4 i) (210 / p4 i) := by fin_cases i <;> decide
      have hdvd_val : p4 i ∣ (v i).val := hcop.dvd_of_dvd_mul_left htermN
      have hval0 : (v i).val = 0 := by
        by_contra hne
        have hle := Č (𝔷 hne) hdvd_val
        exact absurd hle (not_le.mpr (𝕡 (v i)))
      exact (į (v i)).mp hval0
    · intro hall
      have hk0 : k = 0 := by
        simp only [k]
        apply 𝓧
        intro i _
        simp [hall i]
      rw [hk0]; exact dvd_zero _

lemma sigma4_le_beta_pow {M n L : ℕ} {β : ℝ} (_hβ0 : 0 ≤ β)
    (hβ : ∀ k : ℤ, ¬((210 : ℤ) ∣ k) → ‖muHat M ((k : ℝ) / 210)‖ ≤ β)
    {ℓ : Fin 4 → ℕ} (hL_ge : ∀ i, ℓ i ≤ L) (hL_pos : 1 ≤ L)
    {i₀ : Fin 4} (hi₀ : 1 ≤ ℓ i₀)
    {H G : (i : Fin 4) → (ZMod (p4 i))[X]}
    (hH : ∀ i, H i ∈ MonicP0 (p4 i) (ℓ i))
    (hG : ∀ i, G i ∈ CoprimeLt (p4 i) (H i)) :
    sigma4 M n G H ≤ β ^ ((n - 1) / L) := by
  have hHm : (H i₀).Monic := (mem_MonicP_iff.mp (𝒜.mp (hH i₀)).1).1
  have hHdeg : (H i₀).natDegree = ℓ i₀ := (mem_MonicP_iff.mp (𝒜.mp (hH i₀)).1).2
  have hH0 : (H i₀).coeff 0 ≠ 0 := (𝒜.mp (hH i₀)).2
  have hGcop : IsCoprime (G i₀) (H i₀) := (𝒜.mp (hG i₀)).2
  have hex : ∀ b : ℕ, ∃ r < L, resDiv (X ^ (b * L + r + 1) * G i₀) (H i₀) ≠ 0 := by
    intro b
    have hndvd : ¬ (H i₀ ∣ X ^ (b * L + 1) * G i₀) :=
      coprime_X_pow_mul_not_dvd hH0 (by omega) hGcop (b * L + 1)
    have hnotall : ¬ (∀ r < (H i₀).natDegree, resDiv (X ^ r * (X ^ (b * L + 1) * G i₀)) (H i₀) = 0) :=
      fun hall => hndvd ((resDiv_X_pow_eq_zero_iff_dvd hHm).mp hall)
    push Not at hnotall
    obtain ⟨r, hr, hne⟩ := hnotall
    refine ⟨r, by have := hL_ge i₀; omega, ?_⟩
    have hexp : X ^ (b * L + r + 1) * G i₀ = X ^ r * (X ^ (b * L + 1) * G i₀) := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    rwa [hexp]
  choose r hr_lt hr_ne using hex
  let idx : ℕ → ℕ := fun b => b * L + r b
  let S : Finset ℕ := (𝒦 ((n - 1) / L)).image idx
  have hS_sub : S ⊆ 𝒦 (n - 1) := by
    intro j hj
    rcases 𝒳.mp hj with ⟨b, hb, rfl⟩
    rw [𝒸] at hb ⊢
    have h1 : (b + 1) * L ≤ ((n - 1) / L) * L := 𝔙 L (ı hb)
    have h2 : ((n - 1) / L) * L ≤ n - 1 := 𝕔 (n - 1) L
    have h3 : r b < L := hr_lt b
    simp only [idx]
    nlinarith
  have hidx_inj : 𝕼 idx (𝒦 ((n - 1) / L)) := by
    intro b₁ _ b₂ _ h
    simp only [idx] at h
    have h1 := hr_lt b₁
    have h2 := hr_lt b₂
    have hdiv1 : (b₁ * L + r b₁) / L = b₁ := by
      rw [mul_comm b₁ L, 𝖛 (by omega), 𝖓 h1, add_zero]
    have hdiv2 : (b₂ * L + r b₂) / L = b₂ := by
      rw [mul_comm b₂ L, 𝖛 (by omega), 𝖓 h2, add_zero]
    rw [← hdiv1, h, hdiv2]
  have hS_card : S.card = (n - 1) / L := by
    rw [Finset.card_image_of_injOn hidx_inj, 𝕞]
  have hS_le : ∀ j ∈ S, ‖muHat M (psi4 (fun i => resDiv (X ^ (j + 1) * G i) (H i)))‖ ≤ β := by
    intro j hj
    rcases 𝒳.mp hj with ⟨b, _, rfl⟩
    obtain ⟨k, hk_eq, hk_dvd⟩ := psi4_eq_int_div_210 (fun i => resDiv (X ^ (idx b + 1) * G i) (H i))
    rw [hk_eq]
    apply hβ k
    intro hdvd
    exact hr_ne b (hk_dvd.mp hdvd i₀)
  unfold sigma4
  rw [← Ħ hS_sub]
  have hrest : ∏ j ∈ 𝒦 (n - 1) \ S, ‖muHat M (psi4 (fun i => resDiv (X ^ (j + 1) * G i) (H i)))‖ ≤ 1 := 𝕾 (fun _ _ => norm_nonneg _) (fun _ _ => norm_muHat_le_one M _)
  have hSprod : ∏ j ∈ S, ‖muHat M (psi4 (fun i => resDiv (X ^ (j + 1) * G i) (H i)))‖ ≤ β ^ ((n - 1) / L) := by
    calc ∏ j ∈ S, ‖muHat M (psi4 (fun i => resDiv (X ^ (j + 1) * G i) (H i)))‖
        ≤ ∏ _j ∈ S, β := 𝓃 (fun _ _ => norm_nonneg _) hS_le
      _ = β ^ S.card := 𝓑 β
      _ = β ^ ((n - 1) / L) := by rw [hS_card]
  calc (∏ j ∈ 𝒦 (n - 1) \ S, ‖muHat M (psi4 (fun i => resDiv (X ^ (j + 1) * G i) (H i)))‖) *
        (∏ j ∈ S, ‖muHat M (psi4 (fun i => resDiv (X ^ (j + 1) * G i) (H i)))‖)
      ≤ 1 * β ^ ((n - 1) / L) :=
        mul_le_mul hrest hSprod (𝓄 (fun _ _ => norm_nonneg _)) zero_le_one
    _ = β ^ ((n - 1) / L) := one_mul _

lemma delta4_le_small_L {M n L : ℕ} {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ k : ℤ, ¬((210 : ℤ) ∣ k) → ‖muHat M ((k : ℝ) / 210)‖ ≤ β)
    {ℓ : Fin 4 → ℕ} (hL_ge : ∀ i, ℓ i ≤ L) (hL_pos : 1 ≤ L) (hℓ_pos : ∃ i, 1 ≤ ℓ i) :
    delta4 M n ℓ ≤ (210 : ℝ) ^ L * β ^ ((n - 1) / L) := by
  obtain ⟨i₀, hi₀⟩ := hℓ_pos
  unfold delta4
  have hinner : ∀ H ∈ 𝒢 (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
      ∑ G ∈ 𝒢 (fun i : Fin 4 => CoprimeLt (p4 i) (H i)), sigma4 M n G H ≤
        (∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) * β ^ ((n - 1) / L) := by
    intro H hH
    have hH' := 𝒣.mp hH
    calc ∑ G ∈ 𝒢 (fun i : Fin 4 => CoprimeLt (p4 i) (H i)), sigma4 M n G H
        ≤ ∑ _G ∈ 𝒢 (fun i : Fin 4 => CoprimeLt (p4 i) (H i)), β ^ ((n - 1) / L) := 𝒥 (fun G hG => sigma4_le_beta_pow hβ0 hβ hL_ge hL_pos hi₀ hH' (𝒣.mp hG))
      _ = ((𝒢 (fun i : Fin 4 => CoprimeLt (p4 i) (H i))).card : ℝ) * β ^ ((n - 1) / L) := by
          rw [𝒼, nsmul_eq_mul]
      _ ≤ (∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) * β ^ ((n - 1) / L) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hβ0 _)
          rw [𝓸, 𝕧]
          apply 𝓃 (fun _ _ => 𝒨 _)
          intro i _
          have hsub : CoprimeLt (p4 i) (H i) ⊆ PolyLt (p4 i) (H i).natDegree := 𝓦 _ _
          have hdeg : (H i).natDegree = ℓ i := (mem_MonicP_iff.mp (𝒜.mp (hH' i)).1).2
          have hcard : (CoprimeLt (p4 i) (H i)).card ≤ p4 i ^ ℓ i := by
            calc (CoprimeLt (p4 i) (H i)).card ≤ (PolyLt (p4 i) (H i).natDegree).card := 𝓣 hsub
              _ = p4 i ^ (H i).natDegree := card_PolyLt
              _ = p4 i ^ ℓ i := by rw [hdeg]
          exact_mod_cast hcard
  have hHcard : ((𝒢 (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i))).card : ℝ) ≤
      ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i)) := by
    rw [𝓸, 𝕧]
    apply 𝓃 (fun _ _ => 𝒨 _)
    intro i _
    have hcard : (MonicP0 (p4 i) (ℓ i)).card ≤ p4 i ^ ℓ i := by
      calc (MonicP0 (p4 i) (ℓ i)).card ≤ (MonicP (p4 i) (ℓ i)).card := 𝓣 (𝓦 _ _)
        _ = p4 i ^ ℓ i := card_MonicP
    exact_mod_cast hcard
  have hnorm_pos : (0 : ℝ) < ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i)) := 𝕉 (fun i _ => pow_pos (𝒾.mpr (p4_pos i)) _)
  have hprod_le_210 : (∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) ≤ (210 : ℝ) ^ L := by
    calc ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))
        ≤ ∏ i : Fin 4, ((p4 i : ℝ) ^ L) := 𝓃 (fun i _ => by positivity)
            (fun i _ => pow_le_pow_right₀ (by exact_mod_cast (p4_prime i).one_le) (hL_ge i))
      _ = (∏ i : Fin 4, (p4 i : ℝ)) ^ L := ī _ _ _
      _ = (210 : ℝ) ^ L := by
          congr 1
          have : (∏ i : Fin 4, p4 i : ℕ) = 210 := prod_p4
          exact_mod_cast this
  calc (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) *
        ∑ H ∈ 𝒢 (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
          ∑ G ∈ 𝒢 (fun i : Fin 4 => CoprimeLt (p4 i) (H i)), sigma4 M n G H
      ≤ (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) *
        ∑ _H ∈ 𝒢 (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
          ((∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) * β ^ ((n - 1) / L)) :=
        mul_le_mul_of_nonneg_left (𝒥 hinner) (by positivity)
    _ = ((𝒢 (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i))).card : ℝ) * β ^ ((n - 1) / L) := by
        rw [𝒼, nsmul_eq_mul]
        field_simp [hnorm_pos.ne']
    _ ≤ (∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) * β ^ ((n - 1) / L) :=
        mul_le_mul_of_nonneg_right hHcard (pow_nonneg hβ0 _)
    _ ≤ (210 : ℝ) ^ L * β ^ ((n - 1) / L) :=
        mul_le_mul_of_nonneg_right hprod_le_210 (pow_nonneg hβ0 _)

lemma large_sieve_single_prime {p : ℕ} [Fact p.Prime] {ℓ m : ℕ} (hm : m ≤ 2 * ℓ)
    (f : Fin m → ZMod p → ℝ) (hf : ∀ j ξ, 0 ≤ f j ξ) :
    ∑ H ∈ MonicP p ℓ, ∑ G ∈ CoprimeLt p H, ∏ j : Fin m, f j (resDiv (X ^ (j : ℕ) * G) H) ≤
      (p : ℝ) ^ (2 * ℓ - m) * ∏ j : Fin m, ∑ ξ : ZMod p, f j ξ := by
  let S : Finset ((H : (ZMod p)[X]) × (ZMod p)[X]) := (MonicP p ℓ).sigma (fun H => CoprimeLt p H)
  let Φ : ((H : (ZMod p)[X]) × (ZMod p)[X]) → (Fin (2 * ℓ) → ZMod p) :=
    fun x j => resDiv (X ^ (j : ℕ) * x.2) x.1
  have hΦ_inj : 𝕼 Φ S := by
    rintro ⟨H₁, G₁⟩ h1 ⟨H₂, G₂⟩ h2 hEq
    rw [𝖖, 𝓜] at h1 h2
    dsimp only at h1 h2
    obtain ⟨hH₁m, hH₁d⟩ := mem_MonicP_iff.mp h1.1
    obtain ⟨hH₂m, hH₂d⟩ := mem_MonicP_iff.mp h2.1
    have hG₁_lt := mem_PolyLt_iff.mp (𝒜.mp h1.2).1
    have hG₁_cop := (𝒜.mp h1.2).2
    have hG₂_lt := mem_PolyLt_iff.mp (𝒜.mp h2.2).1
    have hG₂_cop := (𝒜.mp h2.2).2
    have hdeg12 : (H₁ * H₂).natDegree = 2 * ℓ := by
      rw [𝒲 hH₁m.ne_zero hH₂m.ne_zero, hH₁d, hH₂d]; omega
    have hres_zero : ∀ j < (H₁ * H₂).natDegree, resDiv (X ^ j * (G₁ * H₂ - G₂ * H₁)) (H₁ * H₂) = 0 := by
      intro j hj
      have hj' : j < 2 * ℓ := by omega
      have hΦj : resDiv (X ^ j * G₁) H₁ = resDiv (X ^ j * G₂) H₂ := congr_fun hEq ⟨j, hj'⟩
      have hsplit : X ^ j * (G₁ * H₂ - G₂ * H₁) = H₂ * (X ^ j * G₁) + C (-1 : ZMod p) * (H₁ * (X ^ j * G₂)) := by
        simp only [map_neg, map_one]; ring
      rw [hsplit, resDiv_add _ _ _ (hH₁m.mul hH₂m), resDiv_C_mul]
      have h1_res : resDiv (H₂ * (X ^ j * G₁)) (H₁ * H₂) = resDiv (X ^ j * G₁) H₁ := by
        rw [mul_comm H₁ H₂]; exact resDiv_mul_cancel_left hH₂m hH₁m
      have h2_res : resDiv (H₁ * (X ^ j * G₂)) (H₁ * H₂) = resDiv (X ^ j * G₂) H₂ :=
        resDiv_mul_cancel_left hH₁m hH₂m
      rw [h1_res, h2_res, hΦj]; ring
    have hdvd : H₁ * H₂ ∣ G₁ * H₂ - G₂ * H₁ :=
      (resDiv_X_pow_eq_zero_iff_dvd (hH₁m.mul hH₂m)).mp hres_zero
    have hdiff0 : G₁ * H₂ - G₂ * H₁ = 0 := by
      by_contra hne
      have hle : (H₁ * H₂).natDegree ≤ (G₁ * H₂ - G₂ * H₁).natDegree := 𝒷 hdvd hne
      have hlt : (G₁ * H₂ - G₂ * H₁).natDegree < 2 * ℓ := by
        by_cases hℓ0 : ℓ = 0
        · exfalso
          have hG10 : G₁ = 0 := hG₁_lt.2 (by omega)
          have hG20 : G₂ = 0 := hG₂_lt.2 (by omega)
          exact hne (by simp [hG10, hG20])
        · have h1lt : (G₁ * H₂).natDegree < 2 * ℓ := by
            by_cases h0 : G₁ = 0
            · simp [h0]; omega
            · rw [𝒲 h0 hH₂m.ne_zero, hH₂d]
              have := hG₁_lt.1.resolve_left h0; omega
          have h2lt : (G₂ * H₁).natDegree < 2 * ℓ := by
            by_cases h0 : G₂ = 0
            · simp [h0]; omega
            · rw [𝒲 h0 hH₁m.ne_zero, hH₁d]
              have := hG₂_lt.1.resolve_left h0; omega
          exact lt_of_le_of_lt (𝕂 _ _) (max_lt h1lt h2lt)
      omega
    have heq_mul : G₁ * H₂ = G₂ * H₁ := sub_eq_zero.mp hdiff0
    have hH1_dvd_H2 : H₁ ∣ H₂ := by
      have : H₁ ∣ G₁ * H₂ := ⟨G₂, by rw [heq_mul, mul_comm]⟩
      exact hG₁_cop.symm.dvd_of_dvd_mul_left this
    have hH2_dvd_H1 : H₂ ∣ H₁ := by
      have : H₂ ∣ G₂ * H₁ := ⟨G₁, by rw [← heq_mul, mul_comm]⟩
      exact hG₂_cop.symm.dvd_of_dvd_mul_left this
    have hH_eq : H₁ = H₂ := 𝔍 hH₁m hH₂m (associated_of_dvd_dvd hH1_dvd_H2 hH2_dvd_H1)
    subst hH_eq
    have hG_eq : G₁ = G₂ := mul_right_cancel₀ hH₁m.ne_zero heq_mul
    subst hG_eq
    rfl
  let F : (Fin (2 * ℓ) → ZMod p) → ℝ := fun v => ∏ j : Fin m, f j (v ⟨j.1, by omega⟩)
  have hF_nn : ∀ v, 0 ≤ F v := fun v => 𝓄 (fun j _ => hf j _)
  have hsum_S : ∑ H ∈ MonicP p ℓ, ∑ G ∈ CoprimeLt p H, ∏ j : Fin m, f j (resDiv (X ^ (j : ℕ) * G) H) =
      ∑ x ∈ S, F (Φ x) :=
    (𝕣 (MonicP p ℓ) (fun H => CoprimeLt p H) (fun x => F (Φ x))).symm
  have hsum_univ : ∑ v : Fin (2 * ℓ) → ZMod p, F v =
      (p : ℝ) ^ (2 * ℓ - m) * ∏ j : Fin m, ∑ ξ : ZMod p, f j ξ := by
    let g : Fin (2 * ℓ) → ZMod p → ℝ := fun k ξ => if hk : k.1 < m then f ⟨k.1, hk⟩ ξ else 1
    have hFg : ∀ v : Fin (2 * ℓ) → ZMod p, F v = ∏ k : Fin (2 * ℓ), g k (v k) := by
      intro v
      have hsplit : (∏ k : Fin (2 * ℓ), g k (v k)) =
          (∏ k ∈ 𝒤.filter (fun k : Fin (2 * ℓ) => k.1 < m), g k (v k)) *
          (∏ k ∈ 𝒤.filter (fun k : Fin (2 * ℓ) => ¬ k.1 < m), g k (v k)) :=
        (𝔇 𝒤 (fun k : Fin (2 * ℓ) => k.1 < m) _).symm
      rw [hsplit]
      have htail : (∏ k ∈ 𝒤.filter (fun k : Fin (2 * ℓ) => ¬ k.1 < m), g k (v k)) = 1 := by
        apply 𝕕
        intro k hk
        have hnk : ¬ k.1 < m := (𝒜.mp hk).2
        simp [g, hnk]
      rw [htail, mul_one]
      symm
      refine 𝔭 (fun k hk => ⟨k.1, (𝒜.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro k _; exact 𝒡 _
      · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, 𝒜.mpr ⟨𝒡 _, j.2⟩, rfl⟩
      · intro k hk; simp [g, (𝒜.mp hk).2]
    simp_rw [hFg]
    rw [← Fintype.prod_sum]
    have hsplit2 : (∏ k : Fin (2 * ℓ), ∑ ξ : ZMod p, g k ξ) =
        (∏ k ∈ 𝒤.filter (fun k : Fin (2 * ℓ) => k.1 < m), ∑ ξ : ZMod p, g k ξ) *
        (∏ k ∈ 𝒤.filter (fun k : Fin (2 * ℓ) => ¬ k.1 < m), ∑ ξ : ZMod p, g k ξ) :=
      (𝔇 𝒤 (fun k : Fin (2 * ℓ) => k.1 < m) _).symm
    rw [hsplit2, mul_comm]
    congr 1
    · have hcard_not : (𝒤.filter (fun k : Fin (2 * ℓ) => ¬ k.1 < m)).card = 2 * ℓ - m := by
        have hcard_lt : (𝒤.filter (fun k : Fin (2 * ℓ) => k.1 < m)).card = m := by
          have hbij : (𝒤.filter (fun k : Fin (2 * ℓ) => k.1 < m)).card = (𝒤 : Finset (Fin m)).card := by
            refine 𝕫 (fun k hk => ⟨k.1, (𝒜.mp hk).2⟩) ?_ ?_ ?_
            · intro _ _; exact 𝒡 _
            · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
            · intro j _; exact ⟨⟨j.1, by omega⟩, 𝒜.mpr ⟨𝒡 _, j.2⟩, rfl⟩
          simpa using hbij
        have htot := 𝕷 (s := (𝒤 : Finset (Fin (2 * ℓ))))
          (p := fun k : Fin (2 * ℓ) => k.1 < m)
        simp only [𝓅, 𝓈, hcard_lt] at htot
        omega
      calc ∏ k ∈ 𝒤.filter (fun k : Fin (2 * ℓ) => ¬ k.1 < m), ∑ ξ : ZMod p, g k ξ
          = ∏ _k ∈ 𝒤.filter (fun k : Fin (2 * ℓ) => ¬ k.1 < m), (p : ℝ) := by
            apply 𝒰 rfl
            intro k hk
            simp [g, (𝒜.mp hk).2, Ĭ]
        _ = (p : ℝ) ^ (2 * ℓ - m) := by rw [𝓑, hcard_not]
    · refine 𝔭 (fun k hk => ⟨k.1, (𝒜.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact 𝒡 _
      · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, 𝒜.mpr ⟨𝒡 _, j.2⟩, rfl⟩
      · intro k hk; simp [g, (𝒜.mp hk).2]
  calc ∑ H ∈ MonicP p ℓ, ∑ G ∈ CoprimeLt p H, ∏ j : Fin m, f j (resDiv (X ^ (j : ℕ) * G) H)
      = ∑ x ∈ S, F (Φ x) := hsum_S
    _ = ∑ v ∈ S.image Φ, F v := (𝓾 (f := F) hΦ_inj).symm
    _ ≤ ∑ v : Fin (2 * ℓ) → ZMod p, F v := 𝒭 (𝕽 _) (fun v _ _ => hF_nn v)
    _ = (p : ℝ) ^ (2 * ℓ - m) * ∏ j : Fin m, ∑ ξ : ZMod p, f j ξ := hsum_univ

lemma sum_muHat_pow_s_over_subset {M s : ℕ} {γ α : ℝ}
    (hα : ∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
      ∑ k ∈ 𝒦 Q, ‖muHat M ((k : ℝ) / Q + (l : ℝ) / R)‖ ^ s ≤ α * (Q : ℝ) ^ (1 - γ))
    (I : Finset (Fin 4)) (hI : I.Nonempty) (w : (i : Fin 4) → ZMod (p4 i)) :
    ∑ u : (i : I) → ZMod (p4 i.1),
      ‖muHat M (psi4 (fun i => if hi : i ∈ I then u ⟨i, hi⟩ else w i))‖ ^ s ≤
      α * ((∏ i ∈ I, p4 i : ℕ) : ℝ) ^ (1 - γ) := by
  let Q : ℕ := ∏ i ∈ I, p4 i
  let R : ℕ := ∏ i ∈ Iᶜ, p4 i
  have hQR : Q * R = 210 := by
    rw [show Q * R = (∏ i ∈ I, p4 i) * (∏ i ∈ Iᶜ, p4 i) from rfl, Finset.prod_mul_prod_compl]
    exact prod_p4
  have hQ_pos : 0 < Q := 𝕉 (fun i _ => p4_pos i)
  have hR_pos : 0 < R := 𝕉 (fun i _ => p4_pos i)
  have hQ_gt1 : 1 < Q := by
    obtain ⟨i₀, hi₀⟩ := hI
    have hdvd : p4 i₀ ∣ Q := 𝓩 p4 hi₀
    have hle : p4 i₀ ≤ Q := Č hQ_pos hdvd
    have h2 : 2 ≤ p4 i₀ := (p4_prime i₀).two_le
    omega
  let l : ℕ := (∑ i ∈ Iᶜ, (R / p4 i) * (w i).val) % R
  have hl : l < R := Ă _ hR_pos
  let K : ((i : I) → ZMod (p4 i.1)) → ℕ := fun u => (∑ i : I, (Q / p4 i.1) * (u i).val) % Q
  have hK_lt : ∀ u, K u < Q := fun u => Ă _ hQ_pos
  have hK_inj : 𝔓 K := by
    intro u₁ u₂ hEq
    have hQ_dvd : (Q : ℤ) ∣ ∑ i : I, ((Q / p4 i.1 : ℕ) : ℤ) * (((u₁ i).val : ℤ) - ((u₂ i).val : ℤ)) := by
      have h1 : (∑ i : I, (Q / p4 i.1) * (u₁ i).val) % Q = (∑ i : I, (Q / p4 i.1) * (u₂ i).val) % Q := hEq
      have h2 : ((∑ i : I, (Q / p4 i.1) * (u₁ i).val : ℕ) : ℤ) % (Q : ℤ) =
          ((∑ i : I, (Q / p4 i.1) * (u₂ i).val : ℕ) : ℤ) % (Q : ℤ) := by exact_mod_cast h1
      have h3 : (Q : ℤ) ∣ ((∑ i : I, (Q / p4 i.1) * (u₁ i).val : ℕ) : ℤ) -
          ((∑ i : I, (Q / p4 i.1) * (u₂ i).val : ℕ) : ℤ) :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h2)
      convert h3 using 1
      push_cast
      rw [← Finset.sum_sub_distrib]
      apply 𝒠 rfl
      intro i _; ring
    ext ⟨i₀, hi₀⟩
    have hp_dvd_Q : p4 i₀ ∣ Q := 𝓩 p4 hi₀
    have hp_dvd_sum : (p4 i₀ : ℤ) ∣ ∑ i : I, ((Q / p4 i.1 : ℕ) : ℤ) * (((u₁ i).val : ℤ) - ((u₂ i).val : ℤ)) :=
      dvd_trans (𝕈.mpr hp_dvd_Q) hQ_dvd
    have hother : ∀ i : I, i ≠ ⟨i₀, hi₀⟩ → (p4 i₀ : ℤ) ∣ ((Q / p4 i.1 : ℕ) : ℤ) * (((u₁ i).val : ℤ) - ((u₂ i).val : ℤ)) := by
      intro i hi
      apply dvd_mul_of_dvd_left
      apply 𝕈.mpr
      have hne : i₀ ≠ i.1 := fun h => hi (Subtype.ext h.symm)
      have hmul_dvd : p4 i₀ * p4 i.1 ∣ Q := by
        have hmem : i₀ ∈ I.erase i.1 := 𝓗.mpr ⟨hne, hi₀⟩
        have hprod : p4 i.1 * (∏ j ∈ I.erase i.1, p4 j) = Q := 𝕮 I p4 i.2
        rw [← hprod, mul_comm (p4 i₀)]
        exact mul_dvd_mul_left (p4 i.1) (𝓩 p4 hmem)
      exact (Nat.dvd_div_iff_mul_dvd (𝓩 p4 i.2)).mpr (by rwa [mul_comm])
    have hsum_er : (p4 i₀ : ℤ) ∣ ∑ i ∈ 𝒤.erase (⟨i₀, hi₀⟩ : I),
        ((Q / p4 i.1 : ℕ) : ℤ) * (((u₁ i).val : ℤ) - ((u₂ i).val : ℤ)) := ĳ (fun i hi => hother i (𝓗.mp hi).1)
    have hterm : (p4 i₀ : ℤ) ∣ ((Q / p4 i₀ : ℕ) : ℤ) * (((u₁ ⟨i₀, hi₀⟩).val : ℤ) - ((u₂ ⟨i₀, hi₀⟩).val : ℤ)) := by
      have hsplit := 𝕶 𝒤
        (fun i : I => ((Q / p4 i.1 : ℕ) : ℤ) * (((u₁ i).val : ℤ) - ((u₂ i).val : ℤ))) (𝒡 (⟨i₀, hi₀⟩ : I))
      have := dvd_sub hp_dvd_sum hsum_er
      rwa [← hsplit, add_sub_cancel_right] at this
    have hcop : 𝖕 (p4 i₀) (Q / p4 i₀) := by
      have hprod : Q / p4 i₀ = ∏ j ∈ I.erase i₀, p4 j := by
        have h1 := 𝕮 I p4 hi₀
        exact Nat.div_eq_of_eq_mul_left (p4_pos i₀) (by rw [mul_comm]; exact h1.symm)
      rw [hprod]
      exact 𝖕.prod_right (fun j hj => p4_coprime (𝓗.mp hj).1.symm)
    have hcopZ : IsCoprime (p4 i₀ : ℤ) ((Q / p4 i₀ : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hdvd_diff : (p4 i₀ : ℤ) ∣ ((u₁ ⟨i₀, hi₀⟩).val : ℤ) - ((u₂ ⟨i₀, hi₀⟩).val : ℤ) :=
      hcopZ.dvd_of_dvd_mul_left hterm
    have hlt1 : (u₁ ⟨i₀, hi₀⟩).val < p4 i₀ := 𝕡 _
    have hlt2 : (u₂ ⟨i₀, hi₀⟩).val < p4 i₀ := 𝕡 _
    obtain ⟨q, hq⟩ := hdvd_diff
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    have hval_eq : (u₁ ⟨i₀, hi₀⟩).val = (u₂ ⟨i₀, hi₀⟩).val := by omega
    exact (ZMod.val_injective (p4 i₀) hval_eq)
  have hphase : ∀ u : (i : I) → ZMod (p4 i.1),
      muHat M (psi4 (fun i => if hi : i ∈ I then u ⟨i, hi⟩ else w i)) =
        muHat M ((K u : ℝ) / Q + (l : ℝ) / R) := by
    intro u
    have hsplit_psi : psi4 (fun i => if hi : i ∈ I then u ⟨i, hi⟩ else w i) =
        (∑ i : I, ((u i).val : ℝ) / (p4 i.1 : ℝ)) + (∑ i ∈ Iᶜ, ((w i).val : ℝ) / (p4 i : ℝ)) := by
      unfold psi4
      rw [← Finset.sum_add_sum_compl I]
      congr 1
      · rw [← Finset.sum_coe_sort I]
        apply 𝒠 rfl
        intro i _; simp [i.2]
      · apply 𝒠 rfl
        intro i hi
        have hni : i ∉ I := Finset.mem_compl.mp hi
        simp [hni]
    have hQ_part : (∑ i : I, ((u i).val : ℝ) / (p4 i.1 : ℝ)) =
        (K u : ℝ) / Q + (((∑ i : I, (Q / p4 i.1) * (u i).val) / Q : ℕ) : ℝ) := by
      have h1 : ∀ i : I, ((u i).val : ℝ) / (p4 i.1 : ℝ) = ((Q / p4 i.1 : ℕ) : ℝ) * ((u i).val : ℝ) / (Q : ℝ) := by
        intro i
        have hmul : (Q / p4 i.1) * p4 i.1 = Q := 𝖂 (𝓩 p4 i.2)
        have hmulR : ((Q / p4 i.1 : ℕ) : ℝ) * (p4 i.1 : ℝ) = (Q : ℝ) := by exact_mod_cast hmul
        have hqne : ((Q / p4 i.1 : ℕ) : ℝ) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hmulR; exact (𝕅.mpr hQ_pos.ne') hmulR.symm
        rw [← hmulR, mul_div_mul_left _ _ hqne]
      simp_rw [h1]
      rw [← 𝔔]
      set S_u := ∑ i : I, (Q / p4 i.1) * (u i).val
      have hmod : S_u = K u + Q * (S_u / Q) := (𝕳 S_u Q).symm
      have hmodR : (S_u : ℝ) = (K u : ℝ) + (Q : ℝ) * ((S_u / Q : ℕ) : ℝ) := by exact_mod_cast hmod
      have hS_cast : (∑ i : I, ((Q / p4 i.1 : ℕ) : ℝ) * ((u i).val : ℝ)) = (S_u : ℝ) := by
        simp [S_u]
      have hQne : (Q : ℝ) ≠ 0 := 𝕅.mpr hQ_pos.ne'
      rw [hS_cast, hmodR]; field_simp
    have hR_part : (∑ i ∈ Iᶜ, ((w i).val : ℝ) / (p4 i : ℝ)) =
        (l : ℝ) / R + (((∑ i ∈ Iᶜ, (R / p4 i) * (w i).val) / R : ℕ) : ℝ) := by
      have h1 : ∀ i ∈ Iᶜ, ((w i).val : ℝ) / (p4 i : ℝ) = ((R / p4 i : ℕ) : ℝ) * ((w i).val : ℝ) / (R : ℝ) := by
        intro i hi
        have hmul : (R / p4 i) * p4 i = R := 𝖂 (𝓩 p4 hi)
        have hmulR : ((R / p4 i : ℕ) : ℝ) * (p4 i : ℝ) = (R : ℝ) := by exact_mod_cast hmul
        have hrne : ((R / p4 i : ℕ) : ℝ) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hmulR; exact (𝕅.mpr hR_pos.ne') hmulR.symm
        rw [← hmulR, mul_div_mul_left _ _ hrne]
      rw [𝒠 rfl h1, ← 𝔔]
      set S_w := ∑ i ∈ Iᶜ, (R / p4 i) * (w i).val
      have hmod : S_w = l + R * (S_w / R) := (𝕳 S_w R).symm
      have hmodR : (S_w : ℝ) = (l : ℝ) + (R : ℝ) * ((S_w / R : ℕ) : ℝ) := by exact_mod_cast hmod
      have hS_cast : (∑ i ∈ Iᶜ, ((R / p4 i : ℕ) : ℝ) * ((w i).val : ℝ)) = (S_w : ℝ) := by
        simp [S_w]
      have hRne : (R : ℝ) ≠ 0 := 𝕅.mpr hR_pos.ne'
      rw [hS_cast, hmodR]; field_simp
    rw [hsplit_psi, hQ_part, hR_part]
    let qint : ℤ := (((∑ i : I, (Q / p4 i.1) * (u i).val) / Q : ℕ) : ℤ) +
      (((∑ i ∈ Iᶜ, (R / p4 i) * (w i).val) / R : ℕ) : ℤ)
    have hshift : (K u : ℝ) / Q + (((∑ i : I, (Q / p4 i.1) * (u i).val) / Q : ℕ) : ℝ) +
        ((l : ℝ) / R + (((∑ i ∈ Iᶜ, (R / p4 i) * (w i).val) / R : ℕ) : ℝ)) =
        ((K u : ℝ) / Q + (l : ℝ) / R) + (qint : ℝ) := by
      simp only [qint, Int.cast_add, Ķ]; ring
    rw [hshift, muHat_add_int]
  have hsum_eq : ∑ u : (i : I) → ZMod (p4 i.1),
      ‖muHat M (psi4 (fun i => if hi : i ∈ I then u ⟨i, hi⟩ else w i))‖ ^ s =
      ∑ k ∈ 𝒦 Q, ‖muHat M ((k : ℝ) / Q + (l : ℝ) / R)‖ ^ s := by
    simp_rw [hphase]
    have hcard_u : (𝒤 : Finset ((i : I) → ZMod (p4 i.1))).card = Q := by
      rw [𝓅, Ĩ]
      simp only [Ĭ, Q]
      exact 𝔦 I p4
    have hbij : 𝒤.image K = 𝒦 Q := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        rcases 𝒳.mp hk with ⟨u, _, rfl⟩
        exact 𝒸.mpr (hK_lt u)
      · rw [𝓵 _ hK_inj, hcard_u, 𝕞]
    rw [← hbij, 𝓾 (fun u₁ _ u₂ _ h => hK_inj h)]
  rw [hsum_eq]
  exact hα Q R l hQR hQ_gt1 hl

lemma coprimeLt_mul_X_pow_bij {p : ℕ} [Fact p.Prime] {H : (ZMod p)[X]}
    (hHm : H.Monic) (hH0 : H.coeff 0 ≠ 0) (k : ℕ) :
    Set.BijOn (fun G => (X ^ k * G) %ₘ H) (CoprimeLt p H) (CoprimeLt p H) := by
  have hXcop : IsCoprime (X ^ k : (ZMod p)[X]) H := (isCoprime_X_of_coeff_zero_ne_zero hH0).pow_left
  have hmaps : Set.MapsTo (fun G => (X ^ k * G) %ₘ H) (CoprimeLt p H) (CoprimeLt p H) := by
    intro G hG
    rw [𝖖, CoprimeLt, 𝒜] at hG ⊢
    refine ⟨modByMonic_mem_PolyLt (X ^ k * G) H hHm, ?_⟩
    have hcop_mul : IsCoprime (X ^ k * G) H := hXcop.mul_left hG.2
    have hdiv : (X ^ k * G) %ₘ H + H * ((X ^ k * G) /ₘ H) = X ^ k * G := 𝓆 _ _
    rcases hcop_mul with ⟨a, b, hab⟩
    refine ⟨a, b + a * ((X ^ k * G) /ₘ H), ?_⟩
    calc a * ((X ^ k * G) %ₘ H) + (b + a * ((X ^ k * G) /ₘ H)) * H
        = a * ((X ^ k * G) %ₘ H + H * ((X ^ k * G) /ₘ H)) + b * H := by ring
      _ = a * (X ^ k * G) + b * H := by rw [hdiv]
      _ = 1 := hab
  have hinj : 𝕼 (fun G => (X ^ k * G) %ₘ H) (CoprimeLt p H) := by
    intro G₁ hG₁ G₂ hG₂ hEq
    rw [𝖖, CoprimeLt, 𝒜] at hG₁ hG₂
    have hdiv1 : (X ^ k * G₁) %ₘ H + H * ((X ^ k * G₁) /ₘ H) = X ^ k * G₁ := 𝓆 _ _
    have hdiv2 : (X ^ k * G₂) %ₘ H + H * ((X ^ k * G₂) /ₘ H) = X ^ k * G₂ := 𝓆 _ _
    have hdvd_mul : H ∣ X ^ k * (G₁ - G₂) := by
      refine ⟨(X ^ k * G₁) /ₘ H - (X ^ k * G₂) /ₘ H, ?_⟩
      calc X ^ k * (G₁ - G₂) = X ^ k * G₁ - X ^ k * G₂ := by ring
        _ = ((X ^ k * G₁) %ₘ H + H * ((X ^ k * G₁) /ₘ H)) -
            ((X ^ k * G₂) %ₘ H + H * ((X ^ k * G₂) /ₘ H)) := by rw [hdiv1, hdiv2]
        _ = H * ((X ^ k * G₁) /ₘ H - (X ^ k * G₂) /ₘ H) := by dsimp only at hEq; rw [hEq]; ring
    have hdvd : H ∣ G₁ - G₂ := hXcop.symm.dvd_of_dvd_mul_left hdvd_mul
    have hlt1 := mem_PolyLt_iff.mp hG₁.1
    have hlt2 := mem_PolyLt_iff.mp hG₂.1
    have hdiff0 : G₁ - G₂ = 0 := by
      by_contra hne
      have hle : H.natDegree ≤ (G₁ - G₂).natDegree := 𝒷 hdvd hne
      by_cases hHdeg0 : H.natDegree = 0
      · exact hne (by rw [hlt1.2 hHdeg0, hlt2.2 hHdeg0, sub_self])
      · have h1 : G₁.natDegree < H.natDegree := by
          rcases hlt1.1 with rfl | h; simp; omega; exact h
        have h2 : G₂.natDegree < H.natDegree := by
          rcases hlt2.1 with rfl | h; simp; omega; exact h
        have hlt : (G₁ - G₂).natDegree < H.natDegree :=
          lt_of_le_of_lt (𝕂 G₁ G₂) (max_lt h1 h2)
        omega
    exact sub_eq_zero.mp hdiff0
  exact ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le (fun G => (X ^ k * G) %ₘ H) hmaps hinj le_rfl⟩

lemma resDiv_X_pow_modByMonic {p : ℕ} [Fact p.Prime] {A H : (ZMod p)[X]} (hH : H.Monic) (j : ℕ) :
    resDiv (X ^ j * (A %ₘ H)) H = resDiv (X ^ j * A) H := by
  have hdiv : A %ₘ H + H * (A /ₘ H) = A := 𝓆 A H
  have heq : X ^ j * A = X ^ j * (A %ₘ H) + H * (X ^ j * (A /ₘ H)) := by
    calc X ^ j * A = X ^ j * (A %ₘ H + H * (A /ₘ H)) := by rw [hdiv]
      _ = X ^ j * (A %ₘ H) + H * (X ^ j * (A /ₘ H)) := by ring
  rw [heq, resDiv_add _ _ _ hH, resDiv_eq_zero_of_dvd hH (dvd_mul_right _ _), add_zero]

private lemma sigma4_le_amgm {M n s : ℕ} (hs : 1 ≤ s) (H G : (i : Fin 4) → (ZMod (p4 i))[X]) :
    let m := (n - 1) / s
    sigma4 M n G H ≤ (1 / (s : ℝ)) * ∑ t : Fin s,
      ∏ j : Fin m, ‖muHat M (psi4 (fun i => resDiv ((X : (ZMod (p4 i))[X]) ^ (t.1 * m + j.1 + 1) * G i) (H i)))‖ ^ s := by
  intro m
  have hs_pos : (0 : ℝ) < (s : ℝ) := 𝒾.mpr (by omega)
  let a : ℕ → ℝ := fun r => ‖muHat M (psi4 (fun i => resDiv ((X : (ZMod (p4 i))[X]) ^ (r + 1) * G i) (H i)))‖
  have ha0 : ∀ r, 0 ≤ a r := fun r => norm_nonneg _
  have ha1 : ∀ r, a r ≤ 1 := fun r => norm_muHat_le_one M _
  have hsm : s * m ≤ n - 1 := by
    rw [mul_comm]; exact 𝕔 (n - 1) s
  have htrunc : sigma4 M n G H ≤ ∏ r ∈ 𝒦 (s * m), a r := by
    unfold sigma4
    rw [← Ħ (Finset.range_mono hsm)]
    have hrest : ∏ r ∈ 𝒦 (n - 1) \ 𝒦 (s * m), a r ≤ 1 := 𝕾 (fun r _ => ha0 r) (fun r _ => ha1 r)
    calc (∏ r ∈ 𝒦 (n - 1) \ 𝒦 (s * m), a r) * (∏ r ∈ 𝒦 (s * m), a r)
        ≤ 1 * (∏ r ∈ 𝒦 (s * m), a r) :=
          mul_le_mul_of_nonneg_right hrest (𝓄 (fun r _ => ha0 r))
      _ = ∏ r ∈ 𝒦 (s * m), a r := one_mul _
  have hfac : ∏ r ∈ 𝒦 (s * m), a r = ∏ t : Fin s, ∏ j : Fin m, a (t.1 * m + j.1) := by
    rw [← Fintype.prod_prod_type']
    refine 𝔭 (fun r hr => (⟨r / m, by
      rw [𝒸] at hr
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hr)⟩, ⟨r % m, Ă r (by
        rw [𝒸] at hr
        exact 𝔷 (fun hm0 => by rw [hm0, mul_zero] at hr; exact Nat.not_lt_zero r hr))⟩)) ?_ ?_ ?_ ?_
    · intro _ _; exact 𝒡 _
    · intro r₁ _ r₂ _ h
      have hdiv : r₁ / m = r₂ / m := congr_arg (fun x => x.1.1) h
      have hmod : r₁ % m = r₂ % m := congr_arg (fun x => x.2.1) h
      rw [← 𝕴 r₁ m, ← 𝕴 r₂ m, hdiv, hmod]
    · intro ⟨t, j⟩ _
      have hm_pos : 0 < m := Nat.lt_of_le_of_lt (𝕢 j.1) j.2
      refine ⟨t.1 * m + j.1, 𝒸.mpr ?_, ?_⟩
      · have ht := t.2; have hj := j.2
        have : (t.1 + 1) * m ≤ s * m := 𝔙 m (ı ht)
        nlinarith
      · ext
        · dsimp only
          rw [mul_comm t.1 m, 𝖛 hm_pos, 𝖓 j.2, add_zero]
        · dsimp only
          rw [mul_comm t.1 m, Nat.mul_add_mod, 𝕄 j.2]
    · intro r _
      dsimp only
      rw [mul_comm (r / m) m, 𝕴]
  let y : Fin s → ℝ := fun t => ∏ j : Fin m, a (t.1 * m + j.1)
  have hy0 : ∀ t : Fin s, 0 ≤ y t := fun t => 𝓄 (fun j _ => ha0 _)
  have hamgm : ∏ t : Fin s, y t ≤ (1 / (s : ℝ)) * ∑ t : Fin s, (y t) ^ s := by
    have hw_sum : ∑ _t : Fin s, (1 / (s : ℝ)) = 1 := by
      rw [𝒼, 𝓅, 𝓈, nsmul_eq_mul, mul_one_div_cancel hs_pos.ne']
    have hgm := Real.geom_mean_le_arith_mean_weighted 𝒤 (fun _ : Fin s => (1 / (s : ℝ)))
      (fun t => (y t) ^ s) (fun _ _ => by positivity) hw_sum (fun t _ => pow_nonneg (hy0 t) s)
    have hlhs : ∏ t : Fin s, ((y t) ^ s) ^ (1 / (s : ℝ)) = ∏ t : Fin s, y t := by
      apply 𝒰 rfl
      intro t _
      rw [← 𝓘, ← 𝓻 (hy0 t), mul_one_div_cancel hs_pos.ne', 𝔂]
    rw [hlhs, ← 𝒪] at hgm
    exact hgm
  refine htrunc.trans (hfac.trans_le (hamgm.trans_eq ?_))
  congr 1
  apply 𝒠 rfl
  intro t _
  exact (ī _ _ _).symm

lemma delta4_le_amgm {M n s : ℕ} (hs : 1 ≤ s) (ℓ : Fin 4 → ℕ) :
    let m := (n - 1) / s
    delta4 M n ℓ ≤
      (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) *
        ∑ H ∈ 𝒢 (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
          ∑ G ∈ 𝒢 (fun i : Fin 4 => CoprimeLt (p4 i) (H i)),
            ∏ j : Fin m, ‖muHat M (psi4 (fun i => resDiv ((X : (ZMod (p4 i))[X]) ^ (j : ℕ) * G i) (H i)))‖ ^ s := by
  intro m
  have hs_pos : (0 : ℝ) < (s : ℝ) := 𝒾.mpr (by omega)
  unfold delta4
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply 𝒥
  intro H hH
  have hH' := 𝒣.mp hH
  have hHm : ∀ i, (H i).Monic := fun i => (mem_MonicP_iff.mp (𝒜.mp (hH' i)).1).1
  have hH0 : ∀ i, (H i).coeff 0 ≠ 0 := fun i => (𝒜.mp (hH' i)).2
  let Gset := 𝒢 (fun i : Fin 4 => CoprimeLt (p4 i) (H i))
  let term : ((i : Fin 4) → (ZMod (p4 i))[X]) → Fin s → ℝ := fun G t =>
    ∏ j : Fin m, ‖muHat M (psi4 (fun i => resDiv ((X : (ZMod (p4 i))[X]) ^ (t.1 * m + j.1 + 1) * G i) (H i)))‖ ^ s
  let term0 : ((i : Fin 4) → (ZMod (p4 i))[X]) → ℝ := fun G =>
    ∏ j : Fin m, ‖muHat M (psi4 (fun i => resDiv ((X : (ZMod (p4 i))[X]) ^ (j : ℕ) * G i) (H i)))‖ ^ s
  have hshift_eq : ∀ t : Fin s, ∑ G ∈ Gset, term G t = ∑ G ∈ Gset, term0 G := by
    intro t
    have hbij := fun i => coprimeLt_mul_X_pow_bij (hHm i) (hH0 i) (t.1 * m + 1)
    refine 𝓱 (fun G _ i => (X ^ (t.1 * m + 1) * G i) %ₘ (H i)) ?_ ?_ ?_ ?_
    · intro G hG
      rw [𝒣] at hG ⊢
      intro i
      exact (hbij i).mapsTo (hG i)
    · intro G₁ hG₁ G₂ hG₂ hEq
      rw [𝒣] at hG₁ hG₂
      exact funext (fun i => (hbij i).injOn (hG₁ i) (hG₂ i) (congr_fun hEq i))
    · intro G' hG'
      rw [𝒣] at hG'
      have hex : ∀ i, ∃ Gi ∈ CoprimeLt (p4 i) (H i), (X ^ (t.1 * m + 1) * Gi) %ₘ (H i) = G' i :=
        fun i => (hbij i).surjOn (hG' i)
      choose G hGmem hGeq using hex
      exact ⟨G, 𝒣.mpr hGmem, funext hGeq⟩
    · intro G _
      apply 𝒰 rfl
      intro j _
      have hres : (fun i : Fin 4 => resDiv ((X : (ZMod (p4 i))[X]) ^ (t.1 * m + j.1 + 1) * G i) (H i)) =
          fun i => resDiv ((X : (ZMod (p4 i))[X]) ^ (j : ℕ) * ((X ^ (t.1 * m + 1) * G i) %ₘ (H i))) (H i) := by
        ext i
        rw [resDiv_X_pow_modByMonic (hHm i) j.1, ← mul_assoc, ← pow_add]
        have hexp : t.1 * m + j.1 + 1 = j.1 + (t.1 * m + 1) := by omega
        rw [hexp]
      rw [hres]
  calc ∑ G ∈ Gset, sigma4 M n G H
      ≤ ∑ G ∈ Gset, ((1 / (s : ℝ)) * ∑ t : Fin s, term G t) := 𝒥 (fun G _ => sigma4_le_amgm hs H G)
    _ = (1 / (s : ℝ)) * ∑ G ∈ Gset, ∑ t : Fin s, term G t := (𝒪 Gset _ _).symm
    _ = (1 / (s : ℝ)) * ∑ t : Fin s, ∑ G ∈ Gset, term G t := congrArg ((1 / (s : ℝ)) * ·) (𝓳 (f := term))
    _ = (1 / (s : ℝ)) * ∑ _t : Fin s, ∑ G ∈ Gset, term0 G :=
        congrArg ((1 / (s : ℝ)) * ·) (𝒠 rfl (fun t _ => hshift_eq t))
    _ = ∑ G ∈ Gset, term0 G := by
        rw [𝒼, 𝓅, 𝓈, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel hs_pos.ne', one_mul]

noncomputable def partialMuSum (M s : ℕ) (I : Finset (Fin 4)) (w : (i : Fin 4) → ZMod (p4 i)) : ℝ :=
  ∑ u : (i : I) → ZMod (p4 i.1), ‖muHat M (psi4 (fun i => if hi : i ∈ I then u ⟨i, hi⟩ else w i))‖ ^ s

lemma partialMuSum_nonneg (M s : ℕ) (I : Finset (Fin 4)) (w : (i : Fin 4) → ZMod (p4 i)) :
    0 ≤ partialMuSum M s I w := 𝒿 (fun _ _ => pow_nonneg (norm_nonneg _) s)

lemma partialMuSum_empty (M s : ℕ) (w : (i : Fin 4) → ZMod (p4 i)) :
    partialMuSum M s ∅ w = ‖muHat M (psi4 w)‖ ^ s := by
  unfold partialMuSum
  rw [𝒶 (fun i : (∅ : Finset (Fin 4)) => absurd i.2 (𝔫 i.1))]
  · congr 3
  · intro u _ hu; exfalso; apply hu; ext ⟨i, hi⟩; exact absurd hi (𝔫 i)
  · intro h; exact absurd (𝒡 _) h

lemma partialMuSum_insert {M s : ℕ} {I : Finset (Fin 4)} {i₀ : Fin 4} (hi₀ : i₀ ∉ I)
    (w : (i : Fin 4) → ZMod (p4 i)) :
    ∑ ξ : ZMod (p4 i₀), partialMuSum M s I (𝓫 w i₀ ξ) =
      partialMuSum M s (insert i₀ I) w := by
  unfold partialMuSum
  rw [← 𝔄]
  refine 𝓱 (fun (p : ZMod (p4 i₀) × ((i : I) → ZMod (p4 i.1))) _ (k : ↥(insert i₀ I)) =>
      if h : k.1 = i₀ then h.symm ▸ p.1 else p.2 ⟨k.1, (𝓎.mp k.2).resolve_left h⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact 𝒡 _
  · rintro ⟨ξ₁, u₁⟩ _ ⟨ξ₂, u₂⟩ _ hEq
    have hξ : ξ₁ = ξ₂ := by
      have h := congr_fun hEq ⟨i₀, 𝕩 i₀ I⟩
      simpa using h
    have hu : u₁ = u₂ := by
      ext ⟨i, hi⟩
      have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
      have h := congr_fun hEq ⟨i, 𝕠 hi⟩
      simpa [hne] using h
    exact Prod.ext hξ hu
  · intro u _
    refine ⟨(u ⟨i₀, 𝕩 i₀ I⟩, fun k => u ⟨k.1, 𝕠 k.2⟩), 𝒡 _, ?_⟩
    ext ⟨k, hk⟩
    by_cases h : k = i₀
    · subst h; simp
    · simp [h]
  · rintro ⟨ξ, u⟩ _
    have harg : (fun i : Fin 4 => if hi : i ∈ I then u ⟨i, hi⟩ else 𝓫 w i₀ ξ i) =
        fun i : Fin 4 => if hi : i ∈ insert i₀ I then
          (if h : i = i₀ then h.symm ▸ ξ else u ⟨i, (𝓎.mp hi).resolve_left h⟩)
        else w i := by
      ext i
      by_cases hi : i ∈ I
      · have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
        simp [hi, 𝕠 hi, hne]
      · by_cases h : i = i₀
        · subst h; simp [hi]
        · simp [hi, h, 𝓫]
    simp only [harg]

lemma large_sieve_iter_step {M s : ℕ} {γ α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
      ∑ k ∈ 𝒦 Q, ‖muHat M ((k : ℝ) / Q + (l : ℝ) / R)‖ ^ s ≤ α * (Q : ℝ) ^ (1 - γ))
    {I : Finset (Fin 4)} {i₀ : Fin 4} (hi₀ : i₀ ∉ I)
    {ℓ₀ m_cur m_next : ℕ} (hm_le : m_cur ≤ 2 * ℓ₀) (hmn : m_next ≤ m_cur)
    (w : Fin m_cur → (i : Fin 4) → ZMod (p4 i)) :
    ∑ H₀ ∈ MonicP0 (p4 i₀) ℓ₀, ∑ G₀ ∈ CoprimeLt (p4 i₀) H₀,
      ∏ j : Fin m_cur, partialMuSum M s I (𝓫 (w j) i₀ (resDiv (X ^ (j : ℕ) * G₀) H₀)) ≤
      (p4 i₀ : ℝ) ^ (2 * ℓ₀ - m_cur) *
        (α * ((∏ i ∈ insert i₀ I, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (m_cur - m_next) *
        ∏ j : Fin m_next, partialMuSum M s (insert i₀ I) (w ⟨j.1, by omega⟩) := by
  let I' := insert i₀ I
  have hI'_ne : I'.Nonempty := ⟨i₀, 𝕩 i₀ I⟩
  have hsub : MonicP0 (p4 i₀) ℓ₀ ⊆ MonicP (p4 i₀) ℓ₀ := 𝓦 _ _
  have hstep1 :
      ∑ H₀ ∈ MonicP0 (p4 i₀) ℓ₀, ∑ G₀ ∈ CoprimeLt (p4 i₀) H₀,
        ∏ j : Fin m_cur, partialMuSum M s I (𝓫 (w j) i₀ (resDiv (X ^ (j : ℕ) * G₀) H₀)) ≤
      (p4 i₀ : ℝ) ^ (2 * ℓ₀ - m_cur) *
        ∏ j : Fin m_cur, partialMuSum M s I' (w j) := by
    calc ∑ H₀ ∈ MonicP0 (p4 i₀) ℓ₀, ∑ G₀ ∈ CoprimeLt (p4 i₀) H₀,
            ∏ j : Fin m_cur, partialMuSum M s I (𝓫 (w j) i₀ (resDiv (X ^ (j : ℕ) * G₀) H₀))
        ≤ ∑ H₀ ∈ MonicP (p4 i₀) ℓ₀, ∑ G₀ ∈ CoprimeLt (p4 i₀) H₀,
            ∏ j : Fin m_cur, partialMuSum M s I (𝓫 (w j) i₀ (resDiv (X ^ (j : ℕ) * G₀) H₀)) := 𝒭 hsub (fun _ _ _ => 𝒿 (fun _ _ => 𝓄 (fun _ _ => partialMuSum_nonneg M s I _)))
      _ ≤ (p4 i₀ : ℝ) ^ (2 * ℓ₀ - m_cur) *
            ∏ j : Fin m_cur, ∑ ξ : ZMod (p4 i₀), partialMuSum M s I (𝓫 (w j) i₀ ξ) :=
          large_sieve_single_prime hm_le (fun j ξ => partialMuSum M s I (𝓫 (w j) i₀ ξ))
            (fun j ξ => partialMuSum_nonneg M s I _)
      _ = (p4 i₀ : ℝ) ^ (2 * ℓ₀ - m_cur) * ∏ j : Fin m_cur, partialMuSum M s I' (w j) := by
          congr 1; exact 𝒰 rfl (fun j _ => partialMuSum_insert hi₀ (w j))
  refine hstep1.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← 𝔇 𝒤 (fun j : Fin m_cur => j.1 < m_next)]
  rw [mul_comm]
  apply mul_le_mul
  · -- Tail: m_next ≤ j < m_cur
    have hcard_tail : (𝒤.filter (fun j : Fin m_cur => ¬ j.1 < m_next)).card = m_cur - m_next := by
      have hcard_lt : (𝒤.filter (fun j : Fin m_cur => j.1 < m_next)).card = m_next := by
        have hbij : (𝒤.filter (fun j : Fin m_cur => j.1 < m_next)).card = (𝒤 : Finset (Fin m_next)).card := by
          refine 𝕫 (fun j hj => ⟨j.1, (𝒜.mp hj).2⟩) ?_ ?_ ?_
          · intro _ _; exact 𝒡 _
          · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
          · intro k _; exact ⟨⟨k.1, by omega⟩, 𝒜.mpr ⟨𝒡 _, k.2⟩, rfl⟩
        simpa using hbij
      have htot := 𝕷 (s := (𝒤 : Finset (Fin m_cur)))
        (p := fun j : Fin m_cur => j.1 < m_next)
      simp only [𝓅, 𝓈, hcard_lt] at htot
      omega
    calc ∏ j ∈ 𝒤.filter (fun j : Fin m_cur => ¬ j.1 < m_next), partialMuSum M s I' (w j)
        ≤ ∏ _j ∈ 𝒤.filter (fun j : Fin m_cur => ¬ j.1 < m_next),
            (α * ((∏ i ∈ I', p4 i : ℕ) : ℝ) ^ (1 - γ)) := 𝓃 (fun j _ => partialMuSum_nonneg M s I' (w j))
            (fun j _ => sum_muHat_pow_s_over_subset hα I' hI'_ne (w j))
      _ = (α * ((∏ i ∈ I', p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (m_cur - m_next) := by
          rw [𝓑, hcard_tail]
  · -- Head: j < m_next
    apply le_of_eq
    refine 𝔭 (fun j hj => ⟨j.1, (𝒜.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact 𝒡 _
    · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
    · intro k _; exact ⟨⟨k.1, by omega⟩, 𝒜.mpr ⟨𝒡 _, k.2⟩, rfl⟩
    · intro j _; rfl
  · exact 𝓄 (fun j _ => partialMuSum_nonneg M s I' _)
  · exact pow_nonneg (mul_nonneg hα0 (𝒩 (𝒨 _) _)) _

private lemma delta4_large_sieve_combine {L m : ℕ} {γ α : ℝ}
    (hγ : (1 : ℝ) / 2 ≤ γ) (hα0 : 0 ≤ α)
    (ℓ : Fin 4 → ℕ) (hL_ge : ∀ i, ℓ i ≤ L)
    (σ : Equiv.Perm (Fin 4)) (hℓ3_eq : ℓ (σ 3) = L)
    (M0 M1 M2 M3 : ℕ)
    (hM0 : M0 = min (2 * ℓ (σ 0)) m) (hM1 : M1 = min (2 * ℓ (σ 1)) m)
    (hM2 : M2 = min (2 * ℓ (σ 2)) m) (hM3 : M3 = min (2 * ℓ (σ 3)) m)
    (hM01 : M0 ≤ M1) (hM12 : M1 ≤ M2) (hM23 : M2 ≤ M3)
    (I3 I2 I1 I0 : Finset (Fin 4))
    (hI3 : I3 = {σ 3}) (hI2 : I2 = insert (σ 2) I3) (hI1 : I1 = insert (σ 1) I2)
    (hI0 : I0 = insert (σ 0) I1) (hI0_univ : I0 = 𝒤)
    (hi2_not : σ 2 ∉ I3) (hi1_not : σ 1 ∉ I2) (hi0_not : σ 0 ∉ I1) :
    (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) *
      (((p4 (σ 3) : ℝ) ^ (2 * ℓ (σ 3) - M3) * (α * ((∏ i ∈ I3, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M3 - M2)) *
       ((p4 (σ 2) : ℝ) ^ (2 * ℓ (σ 2) - M2) * (α * ((∏ i ∈ I2, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M2 - M1)) *
       ((p4 (σ 1) : ℝ) ^ (2 * ℓ (σ 1) - M1) * (α * ((∏ i ∈ I1, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M1 - M0)) *
       ((p4 (σ 0) : ℝ) ^ (2 * ℓ (σ 0) - M0) * (α * ((∏ i ∈ I0, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ M0)) ≤
      (210 : ℝ) ^ (max (0 : ℝ) ((L : ℝ) - γ * (m : ℝ))) * α ^ (min (2 * L) m) := by
  let E : ℝ := max (0 : ℝ) ((L : ℝ) - γ * (m : ℝ))
  have hM3_eq : M3 = min (2 * L) m := by rw [hM3, hℓ3_eq]
  have hprime_exp : ∀ (r : Fin 4) (Mr : ℕ), Mr = min (2 * ℓ (σ r)) m →
      ((p4 (σ r) : ℝ) ^ (2 * ℓ (σ r) - Mr) * ((p4 (σ r) : ℝ) ^ (1 - γ)) ^ Mr) / ((p4 (σ r) : ℝ) ^ (ℓ (σ r))) ≤
        (p4 (σ r) : ℝ) ^ E := by
    intro r Mr hMr
    have hp_pos : (0 : ℝ) < (p4 (σ r) : ℝ) := 𝒾.mpr (p4_pos (σ r))
    have hp_ge1 : (1 : ℝ) ≤ (p4 (σ r) : ℝ) := by exact_mod_cast (p4_prime (σ r)).one_le
    have hMr_le : Mr ≤ 2 * ℓ (σ r) := by rw [hMr]; exact min_le_left _ _
    have hlhs : ((p4 (σ r) : ℝ) ^ (2 * ℓ (σ r) - Mr) * ((p4 (σ r) : ℝ) ^ (1 - γ)) ^ Mr) / ((p4 (σ r) : ℝ) ^ (ℓ (σ r))) =
        (p4 (σ r) : ℝ) ^ ((ℓ (σ r) : ℝ) - γ * (Mr : ℝ)) := by
      rw [← 𝓘 _ (2 * ℓ (σ r) - Mr), ← 𝓘 _ (ℓ (σ r)),
        ← 𝓘 _ Mr, ← 𝓻 hp_pos.le, ← 𝓓 hp_pos,
        ← ĺ hp_pos]
      congr 1
      have hsub : ((2 * ℓ (σ r) - Mr : ℕ) : ℝ) = 2 * (ℓ (σ r) : ℝ) - (Mr : ℝ) := by
        rw [𝕘 hMr_le, 𝔾, 𝕝]
      rw [hsub]; ring
    rw [hlhs]
    apply 𝒻 hp_ge1
    have hL_r : (ℓ (σ r) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge (σ r)
    by_cases hcase : 2 * ℓ (σ r) ≤ m
    · have hMr_eq : Mr = 2 * ℓ (σ r) := by rw [hMr, min_eq_left hcase]
      rw [hMr_eq, 𝔾, 𝕝]
      have : (ℓ (σ r) : ℝ) - γ * (2 * (ℓ (σ r) : ℝ)) ≤ 0 := by nlinarith
      exact le_trans this (le_max_left _ _)
    · have hMr_eq : Mr = m := by rw [hMr, min_eq_right (by omega)]
      rw [hMr_eq]
      exact le_trans (by linarith) (le_max_right _ _)
  have hprod_I3 : ((∏ i ∈ I3, p4 i : ℕ) : ℝ) = (p4 (σ 3) : ℝ) := by simp [hI3]
  have hprod_I2 : ((∏ i ∈ I2, p4 i : ℕ) : ℝ) = (p4 (σ 2) : ℝ) * (p4 (σ 3) : ℝ) := by
    rw [hI2, 𝓨 hi2_not]; simp [hI3]
  have hprod_I1 : ((∏ i ∈ I1, p4 i : ℕ) : ℝ) = (p4 (σ 1) : ℝ) * (p4 (σ 2) : ℝ) * (p4 (σ 3) : ℝ) := by
    rw [hI1, 𝓨 hi1_not, hI2, 𝓨 hi2_not]; simp [hI3, mul_assoc]
  have hprod_I0 : ((∏ i ∈ I0, p4 i : ℕ) : ℝ) = (p4 (σ 0) : ℝ) * (p4 (σ 1) : ℝ) * (p4 (σ 2) : ℝ) * (p4 (σ 3) : ℝ) := by
    rw [hI0, 𝓨 hi0_not, hI1, 𝓨 hi1_not, hI2, 𝓨 hi2_not]; simp [hI3, mul_assoc]
  have hprod_ℓ : (∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) =
      (p4 (σ 0) : ℝ) ^ (ℓ (σ 0)) * (p4 (σ 1) : ℝ) ^ (ℓ (σ 1)) * (p4 (σ 2) : ℝ) ^ (ℓ (σ 2)) * (p4 (σ 3) : ℝ) ^ (ℓ (σ 3)) := by
    rw [← hI0_univ, hI0, 𝓨 hi0_not, hI1, 𝓨 hi1_not, hI2, 𝓨 hi2_not,
      hI3, Finset.prod_singleton]
    ring
  have hα_pow : α ^ (M3 - M2) * α ^ (M2 - M1) * α ^ (M1 - M0) * α ^ M0 = α ^ (min (2 * L) m) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← hM3_eq]
    congr 1; omega
  have hpow_p3 : ((p4 (σ 3) : ℝ) ^ (1 - γ)) ^ (M3 - M2) * ((p4 (σ 3) : ℝ) ^ (1 - γ)) ^ (M2 - M1) *
      ((p4 (σ 3) : ℝ) ^ (1 - γ)) ^ (M1 - M0) * ((p4 (σ 3) : ℝ) ^ (1 - γ)) ^ M0 = ((p4 (σ 3) : ℝ) ^ (1 - γ)) ^ M3 := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hpow_p2 : ((p4 (σ 2) : ℝ) ^ (1 - γ)) ^ (M2 - M1) * ((p4 (σ 2) : ℝ) ^ (1 - γ)) ^ (M1 - M0) *
      ((p4 (σ 2) : ℝ) ^ (1 - γ)) ^ M0 = ((p4 (σ 2) : ℝ) ^ (1 - γ)) ^ M2 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hpow_p1 : ((p4 (σ 1) : ℝ) ^ (1 - γ)) ^ (M1 - M0) * ((p4 (σ 1) : ℝ) ^ (1 - γ)) ^ M0 = ((p4 (σ 1) : ℝ) ^ (1 - γ)) ^ M1 := by
    rw [← pow_add]; congr 1; omega
  have hrew : (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) *
      (((p4 (σ 3) : ℝ) ^ (2 * ℓ (σ 3) - M3) * (α * ((∏ i ∈ I3, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M3 - M2)) *
       ((p4 (σ 2) : ℝ) ^ (2 * ℓ (σ 2) - M2) * (α * ((∏ i ∈ I2, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M2 - M1)) *
       ((p4 (σ 1) : ℝ) ^ (2 * ℓ (σ 1) - M1) * (α * ((∏ i ∈ I1, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M1 - M0)) *
       ((p4 (σ 0) : ℝ) ^ (2 * ℓ (σ 0) - M0) * (α * ((∏ i ∈ I0, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ M0)) =
      (((p4 (σ 0) : ℝ) ^ (2 * ℓ (σ 0) - M0) * ((p4 (σ 0) : ℝ) ^ (1 - γ)) ^ M0) / ((p4 (σ 0) : ℝ) ^ (ℓ (σ 0)))) *
      (((p4 (σ 1) : ℝ) ^ (2 * ℓ (σ 1) - M1) * ((p4 (σ 1) : ℝ) ^ (1 - γ)) ^ M1) / ((p4 (σ 1) : ℝ) ^ (ℓ (σ 1)))) *
      (((p4 (σ 2) : ℝ) ^ (2 * ℓ (σ 2) - M2) * ((p4 (σ 2) : ℝ) ^ (1 - γ)) ^ M2) / ((p4 (σ 2) : ℝ) ^ (ℓ (σ 2)))) *
      (((p4 (σ 3) : ℝ) ^ (2 * ℓ (σ 3) - M3) * ((p4 (σ 3) : ℝ) ^ (1 - γ)) ^ M3) / ((p4 (σ 3) : ℝ) ^ (ℓ (σ 3)))) *
      α ^ (min (2 * L) m) := by
    simp only [hprod_I3, hprod_I2, hprod_I1, hprod_I0, hprod_ℓ]
    rw [𝔆 (𝒨 _) (𝒨 _), 𝔆 (mul_nonneg (𝒨 _) (𝒨 _)) (𝒨 _), 𝔆 (𝒨 _) (𝒨 _), 𝔆 (mul_nonneg (mul_nonneg (𝒨 _) (𝒨 _)) (𝒨 _)) (𝒨 _), 𝔆 (mul_nonneg (𝒨 _) (𝒨 _)) (𝒨 _), 𝔆 (𝒨 _) (𝒨 _)]
    simp only [mul_pow]
    rw [← hα_pow, ← hpow_p3, ← hpow_p2, ← hpow_p1]
    ring
  rw [hrew]
  have h210E : (p4 (σ 0) : ℝ) ^ E * (p4 (σ 1) : ℝ) ^ E * (p4 (σ 2) : ℝ) ^ E * (p4 (σ 3) : ℝ) ^ E = (210 : ℝ) ^ E := by
    rw [← 𝔆 (𝒨 _) (𝒨 _),
      ← 𝔆 (mul_nonneg (𝒨 _) (𝒨 _)) (𝒨 _),
      ← 𝔆 (mul_nonneg (mul_nonneg (𝒨 _) (𝒨 _)) (𝒨 _)) (𝒨 _)]
    congr 1
    have : (p4 (σ 0) : ℝ) * (p4 (σ 1) : ℝ) * (p4 (σ 2) : ℝ) * (p4 (σ 3) : ℝ) = ((∏ i ∈ I0, p4 i : ℕ) : ℝ) := hprod_I0.symm
    rw [this, hI0_univ, prod_p4]; norm_num
  rw [← h210E]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hα0 _)
  have hp0 := hprime_exp 0 M0 hM0
  have hp1 := hprime_exp 1 M1 hM1
  have hp2 := hprime_exp 2 M2 hM2
  have hp3 := hprime_exp 3 M3 hM3
  have hnn0 : 0 ≤ ((p4 (σ 0) : ℝ) ^ (2 * ℓ (σ 0) - M0) * ((p4 (σ 0) : ℝ) ^ (1 - γ)) ^ M0) / ((p4 (σ 0) : ℝ) ^ (ℓ (σ 0))) := by positivity
  have hnn1 : 0 ≤ ((p4 (σ 1) : ℝ) ^ (2 * ℓ (σ 1) - M1) * ((p4 (σ 1) : ℝ) ^ (1 - γ)) ^ M1) / ((p4 (σ 1) : ℝ) ^ (ℓ (σ 1))) := by positivity
  have hnn2 : 0 ≤ ((p4 (σ 2) : ℝ) ^ (2 * ℓ (σ 2) - M2) * ((p4 (σ 2) : ℝ) ^ (1 - γ)) ^ M2) / ((p4 (σ 2) : ℝ) ^ (ℓ (σ 2))) := by positivity
  have hnn3 : 0 ≤ ((p4 (σ 3) : ℝ) ^ (2 * ℓ (σ 3) - M3) * ((p4 (σ 3) : ℝ) ^ (1 - γ)) ^ M3) / ((p4 (σ 3) : ℝ) ^ (ℓ (σ 3))) := by positivity
  exact mul_le_mul (mul_le_mul (mul_le_mul hp0 hp1 hnn1 (𝒩 (𝒨 _) _))
    hp2 hnn2 (mul_nonneg (𝒩 (𝒨 _) _) (𝒩 (𝒨 _) _)))
    hp3 hnn3 (mul_nonneg (mul_nonneg (𝒩 (𝒨 _) _) (𝒩 (𝒨 _) _))
      (𝒩 (𝒨 _) _))

lemma delta4_le_large_sieve {M n s L : ℕ} {γ α : ℝ}
    (hs : 1 ≤ s) (hγ : (1 : ℝ) / 2 ≤ γ) (hα0 : 0 ≤ α)
    (hα : ∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
      ∑ k ∈ 𝒦 Q, ‖muHat M ((k : ℝ) / Q + (l : ℝ) / R)‖ ^ s ≤ α * (Q : ℝ) ^ (1 - γ))
    {ℓ : Fin 4 → ℕ} (hL_ge : ∀ i, ℓ i ≤ L) (hL_eq : ∃ i, ℓ i = L) :
    let m := (n - 1) / s
    delta4 M n ℓ ≤ (210 : ℝ) ^ (max (0 : ℝ) ((L : ℝ) - γ * (m : ℝ))) * α ^ (min (2 * L) m) := by
  intro m
  let σ : Equiv.Perm (Fin 4) := Tuple.sort ℓ
  have hmono : Monotone (ℓ ∘ σ) := Tuple.monotone_sort ℓ
  let i0 : Fin 4 := σ 0
  let i1 : Fin 4 := σ 1
  let i2 : Fin 4 := σ 2
  let i3 : Fin 4 := σ 3
  have hℓ01 : ℓ i0 ≤ ℓ i1 := hmono (by decide : (0 : Fin 4) ≤ 1)
  have hℓ12 : ℓ i1 ≤ ℓ i2 := hmono (by decide : (1 : Fin 4) ≤ 2)
  have hℓ23 : ℓ i2 ≤ ℓ i3 := hmono (by decide : (2 : Fin 4) ≤ 3)
  have hℓ3_eq : ℓ i3 = L := by
    obtain ⟨i, hi⟩ := hL_eq
    have hle1 : ℓ i3 ≤ L := hL_ge i3
    have hle2 : L ≤ ℓ i3 := by
      have : σ.symm i ≤ 3 := Fin.le_last _
      have := hmono this
      simpa [i3, Function.comp, hi] using this
    omega
  let M0 : ℕ := min (2 * ℓ i0) m
  let M1 : ℕ := min (2 * ℓ i1) m
  let M2 : ℕ := min (2 * ℓ i2) m
  let M3 : ℕ := min (2 * ℓ i3) m
  have hM01 : M0 ≤ M1 := min_le_min (by omega) le_rfl
  have hM12 : M1 ≤ M2 := min_le_min (by omega) le_rfl
  have hM23 : M2 ≤ M3 := min_le_min (by omega) le_rfl
  have hM3m : M3 ≤ m := min_le_right _ _
  have hM3_eq : M3 = min (2 * L) m := by simp [M3, hℓ3_eq]
  have hne01 : i0 ≠ i1 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne02 : i0 ≠ i2 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne03 : i0 ≠ i3 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne12 : i1 ≠ i2 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne13 : i1 ≠ i3 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne23 : i2 ≠ i3 := fun h => by have := σ.injective h; exact absurd this (by decide)
  let I3 : Finset (Fin 4) := {i3}
  let I2 : Finset (Fin 4) := insert i2 I3
  let I1 : Finset (Fin 4) := insert i1 I2
  let I0 : Finset (Fin 4) := insert i0 I1
  have hi3_not : i3 ∉ (∅ : Finset (Fin 4)) := 𝔫 i3
  have hi2_not : i2 ∉ I3 := by simp [I3, hne23]
  have hi1_not : i1 ∉ I2 := by simp [I2, I3, hne12, hne13]
  have hi0_not : i0 ∉ I1 := by simp [I1, I2, I3, hne01, hne02, hne03]
  have hI0_univ : I0 = 𝒤 := by
    apply Finset.eq_univ_of_card
    have h1 : I3.card = 1 := Finset.card_singleton i3
    have h2 : I2.card = 2 := by rw [𝕍 hi2_not, h1]
    have h3 : I1.card = 3 := by rw [𝕍 hi1_not, h2]
    rw [𝕍 hi0_not, h3]; rfl
  refine (delta4_le_amgm hs ℓ).trans ?_
  let F : ((i : Fin 4) → (ZMod (p4 i))[X]) → ((i : Fin 4) → (ZMod (p4 i))[X]) → ℝ :=
    fun H G => ∏ j : Fin M3, ‖muHat M (psi4 (fun i => resDiv (X ^ (j : ℕ) * G i) (H i)))‖ ^ s
  have htrunc :
      ∑ H ∈ 𝒢 (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
        ∑ G ∈ 𝒢 (fun i : Fin 4 => CoprimeLt (p4 i) (H i)),
          ∏ j : Fin m, ‖muHat M (psi4 (fun i => resDiv (X ^ (j : ℕ) * G i) (H i)))‖ ^ s ≤
      ∑ H ∈ 𝒢 (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
        ∑ G ∈ 𝒢 (fun i : Fin 4 => CoprimeLt (p4 i) (H i)), F H G := by
    apply 𝒥; intro H _
    apply 𝒥; intro G _
    rw [← 𝔇 𝒤 (fun j : Fin m => j.1 < M3)]
    have htail : ∏ j ∈ 𝒤.filter (fun j : Fin m => ¬ j.1 < M3),
        ‖muHat M (psi4 (fun i => resDiv (X ^ (j : ℕ) * G i) (H i)))‖ ^ s ≤ 1 := 𝕾 (fun _ _ => pow_nonneg (norm_nonneg _) s)
        (fun _ _ => pow_le_one₀ (norm_nonneg _) (norm_muHat_le_one M _))
    have hhead : ∏ j ∈ 𝒤.filter (fun j : Fin m => j.1 < M3),
        ‖muHat M (psi4 (fun i => resDiv (X ^ (j : ℕ) * G i) (H i)))‖ ^ s = F H G := by
      refine 𝔭 (fun j hj => ⟨j.1, (𝒜.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact 𝒡 _
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
      · intro k _; exact ⟨⟨k.1, by omega⟩, 𝒜.mpr ⟨𝒡 _, k.2⟩, rfl⟩
      · intro j _; rfl
    calc (∏ j ∈ 𝒤.filter (fun j : Fin m => j.1 < M3), _) *
          (∏ j ∈ 𝒤.filter (fun j : Fin m => ¬ j.1 < M3), _)
        ≤ F H G * 1 := by
          rw [hhead]
          exact mul_le_mul_of_nonneg_left htail (𝓄 (fun _ _ => pow_nonneg (norm_nonneg _) s))
      _ = F H G := mul_one _
  let mk4 {α : Fin 4 → Type} (x0 : α i0) (x1 : α i1) (x2 : α i2) (x3 : α i3) : (i : Fin 4) → α i :=
    fun i =>
      if h0 : i = i0 then h0.symm ▸ x0
      else if h1 : i = i1 then h1.symm ▸ x1
      else if h2 : i = i2 then h2.symm ▸ x2
      else (show i3 = i by
        have hmem : i ∈ I0 := by rw [hI0_univ]; exact 𝒡 i
        simp only [I0, I1, I2, I3, 𝓎, 𝓲] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · contradiction
        · contradiction
        · contradiction
        · rfl) ▸ x3
  have hmk4_0 : ∀ {α : Fin 4 → Type} (x0 : α i0) (x1 : α i1) (x2 : α i2) (x3 : α i3),
      mk4 x0 x1 x2 x3 i0 = x0 := fun _ _ _ _ => by simp [mk4]
  have hmk4_1 : ∀ {α : Fin 4 → Type} (x0 : α i0) (x1 : α i1) (x2 : α i2) (x3 : α i3),
      mk4 x0 x1 x2 x3 i1 = x1 := fun _ _ _ _ => by simp [mk4, hne01.symm]
  have hmk4_2 : ∀ {α : Fin 4 → Type} (x0 : α i0) (x1 : α i1) (x2 : α i2) (x3 : α i3),
      mk4 x0 x1 x2 x3 i2 = x2 := fun _ _ _ _ => by simp [mk4, hne02.symm, hne12.symm]
  have hmk4_3 : ∀ {α : Fin 4 → Type} (x0 : α i0) (x1 : α i1) (x2 : α i2) (x3 : α i3),
      mk4 x0 x1 x2 x3 i3 = x3 := fun _ _ _ _ => by simp [mk4, hne03.symm, hne13.symm, hne23.symm]
  have hpi4_sum : ∀ {α : Fin 4 → Type} (S : ∀ i, Finset (α i)) (g : ((i : Fin 4) → α i) → ℝ),
      ∑ x ∈ 𝒢 S, g x =
        ∑ x0 ∈ S i0, ∑ x1 ∈ S i1, ∑ x2 ∈ S i2, ∑ x3 ∈ S i3, g (mk4 x0 x1 x2 x3) := by
    intro α S g
    rw [← 𝔄, ← 𝔄, ← 𝔄]
    refine 𝓱 (fun x _ => (((x i0, x i1), x i2), x i3)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [𝒣] at hx
      simp [𝒱, hx i0, hx i1, hx i2, hx i3]
    · intro x₁ _ x₂ _ hEq
      ext i
      have hmem : i ∈ I0 := by rw [hI0_univ]; exact 𝒡 i
      simp only [I0, I1, I2, I3, 𝓎, 𝓲] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact congr_arg (fun t => t.1.1.1) hEq
      · exact congr_arg (fun t => t.1.1.2) hEq
      · exact congr_arg (fun t => t.1.2) hEq
      · exact congr_arg (fun t => t.2) hEq
    · rintro ⟨⟨⟨x0, x1⟩, x2⟩, x3⟩ hmem
      simp only [𝒱] at hmem
      refine ⟨mk4 x0 x1 x2 x3, ?_, ?_⟩
      · rw [𝒣]
        intro i
        have hi : i ∈ I0 := by rw [hI0_univ]; exact 𝒡 i
        simp only [I0, I1, I2, I3, 𝓎, 𝓲] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · rw [hmk4_0]; exact hmem.1.1.1
        · rw [hmk4_1]; exact hmem.1.1.2
        · rw [hmk4_2]; exact hmem.1.2
        · rw [hmk4_3]; exact hmem.2
      · simp [hmk4_0, hmk4_1, hmk4_2, hmk4_3]
    · intro x _
      congr 1
      ext i
      have hi : i ∈ I0 := by rw [hI0_univ]; exact 𝒡 i
      simp only [I0, I1, I2, I3, 𝓎, 𝓲] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact (hmk4_0 _ _ _ _).symm
      · exact (hmk4_1 _ _ _ _).symm
      · exact (hmk4_2 _ _ _ _).symm
      · exact (hmk4_3 _ _ _ _).symm
  have hnest :
      ∑ H ∈ 𝒢 (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
        ∑ G ∈ 𝒢 (fun i : Fin 4 => CoprimeLt (p4 i) (H i)), F H G =
      ∑ H0 ∈ MonicP0 (p4 i0) (ℓ i0), ∑ G0 ∈ CoprimeLt (p4 i0) H0,
      ∑ H1 ∈ MonicP0 (p4 i1) (ℓ i1), ∑ G1 ∈ CoprimeLt (p4 i1) H1,
      ∑ H2 ∈ MonicP0 (p4 i2) (ℓ i2), ∑ G2 ∈ CoprimeLt (p4 i2) H2,
      ∑ H3 ∈ MonicP0 (p4 i3) (ℓ i3), ∑ G3 ∈ CoprimeLt (p4 i3) H3,
        F (mk4 H0 H1 H2 H3) (mk4 G0 G1 G2 G3) := by
    rw [hpi4_sum]
    apply 𝒠 rfl; intro H0 _
    simp_rw [hpi4_sum, hmk4_0, hmk4_1, hmk4_2, hmk4_3]
    simp_rw [𝓳 (s := MonicP0 (p4 i3) (ℓ i3)) (t := CoprimeLt (p4 i0) H0)]
    simp_rw [𝓳 (s := MonicP0 (p4 i2) (ℓ i2)) (t := CoprimeLt (p4 i0) H0)]
    rw [𝓳 (s := MonicP0 (p4 i1) (ℓ i1)) (t := CoprimeLt (p4 i0) H0)]
    apply 𝒠 rfl; intro G0 _
    apply 𝒠 rfl; intro H1 _
    simp_rw [𝓳 (s := MonicP0 (p4 i3) (ℓ i3)) (t := CoprimeLt (p4 i1) H1)]
    rw [𝓳 (s := MonicP0 (p4 i2) (ℓ i2)) (t := CoprimeLt (p4 i1) H1)]
    apply 𝒠 rfl; intro G1 _
    apply 𝒠 rfl; intro H2 _
    rw [𝓳 (s := MonicP0 (p4 i3) (ℓ i3)) (t := CoprimeLt (p4 i2) H2)]
  let C3 : ℝ := (p4 i3 : ℝ) ^ (2 * ℓ i3 - M3) * (α * ((∏ i ∈ I3, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M3 - M2)
  let C2 : ℝ := (p4 i2 : ℝ) ^ (2 * ℓ i2 - M2) * (α * ((∏ i ∈ I2, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M2 - M1)
  let C1 : ℝ := (p4 i1 : ℝ) ^ (2 * ℓ i1 - M1) * (α * ((∏ i ∈ I1, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M1 - M0)
  let C0 : ℝ := (p4 i0 : ℝ) ^ (2 * ℓ i0 - M0) * (α * ((∏ i ∈ I0, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ M0
  have hC3_nn : 0 ≤ C3 := mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hα0 (𝒩 (𝒨 _) _)) _)
  have hC2_nn : 0 ≤ C2 := mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hα0 (𝒩 (𝒨 _) _)) _)
  have hC1_nn : 0 ≤ C1 := mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hα0 (𝒩 (𝒨 _) _)) _)
  have hC0_nn : 0 ≤ C0 := mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hα0 (𝒩 (𝒨 _) _)) _)
  have hiter :
      (∑ H0 ∈ MonicP0 (p4 i0) (ℓ i0), ∑ G0 ∈ CoprimeLt (p4 i0) H0,
       ∑ H1 ∈ MonicP0 (p4 i1) (ℓ i1), ∑ G1 ∈ CoprimeLt (p4 i1) H1,
       ∑ H2 ∈ MonicP0 (p4 i2) (ℓ i2), ∑ G2 ∈ CoprimeLt (p4 i2) H2,
       ∑ H3 ∈ MonicP0 (p4 i3) (ℓ i3), ∑ G3 ∈ CoprimeLt (p4 i3) H3,
         F (mk4 H0 H1 H2 H3) (mk4 G0 G1 G2 G3)) ≤ C3 * C2 * C1 * C0 := by
    have hs3 : ∀ H0 G0 H1 G1 H2 G2,
        ∑ H3 ∈ MonicP0 (p4 i3) (ℓ i3), ∑ G3 ∈ CoprimeLt (p4 i3) H3,
          F (mk4 H0 H1 H2 H3) (mk4 G0 G1 G2 G3) ≤
        C3 * ∏ j : Fin M2, partialMuSum M s I3 (mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) (resDiv (X ^ j.1 * G2) H2) 0) := by
      intro H0 G0 H1 G1 H2 G2
      let w : Fin M3 → (i : Fin 4) → ZMod (p4 i) := fun j =>
        mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) (resDiv (X ^ j.1 * G2) H2) 0
      have hEqF : ∀ H3 G3, F (mk4 H0 H1 H2 H3) (mk4 G0 G1 G2 G3) =
          ∏ j : Fin M3, partialMuSum M s ∅ (𝓫 (w j) i3 (resDiv (X ^ j.1 * G3) H3)) := by
        intro H3 G3
        apply 𝒰 rfl; intro j _
        rw [partialMuSum_empty]
        congr 4; ext i
        have hi : i ∈ I0 := by rw [hI0_univ]; exact 𝒡 i
        simp only [I0, I1, I2, I3, 𝓎, 𝓲] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · simp [w, hmk4_0, hne03]
        · simp [w, hmk4_1, hne13]
        · simp [w, hmk4_2, hne23]
        · simp [w, hmk4_3]
      simp_rw [hEqF]
      exact large_sieve_iter_step hα0 hα hi3_not (min_le_left _ _) hM23 w
    have hs2 : ∀ H0 G0 H1 G1,
        ∑ H2 ∈ MonicP0 (p4 i2) (ℓ i2), ∑ G2 ∈ CoprimeLt (p4 i2) H2,
          ∏ j : Fin M2, partialMuSum M s I3 (mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) (resDiv (X ^ j.1 * G2) H2) 0) ≤
        C2 * ∏ j : Fin M1, partialMuSum M s I2 (mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) 0 0) := by
      intro H0 G0 H1 G1
      let w : Fin M2 → (i : Fin 4) → ZMod (p4 i) := fun j =>
        mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) 0 0
      have hEq : ∀ H2 G2,
          (∏ j : Fin M2, partialMuSum M s I3 (mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) (resDiv (X ^ j.1 * G2) H2) 0)) =
          ∏ j : Fin M2, partialMuSum M s I3 (𝓫 (w j) i2 (resDiv (X ^ j.1 * G2) H2)) := by
        intro H2 G2
        apply 𝒰 rfl; intro j _
        congr 1; ext i
        have hi : i ∈ I0 := by rw [hI0_univ]; exact 𝒡 i
        simp only [I0, I1, I2, I3, 𝓎, 𝓲] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · simp [w, hmk4_0, hne02]
        · simp [w, hmk4_1, hne12]
        · simp [w, hmk4_2]
        · simp [w, hmk4_3, hne23.symm]
      simp_rw [hEq]
      exact large_sieve_iter_step hα0 hα hi2_not (min_le_left _ _) hM12 w
    have hs1 : ∀ H0 G0,
        ∑ H1 ∈ MonicP0 (p4 i1) (ℓ i1), ∑ G1 ∈ CoprimeLt (p4 i1) H1,
          ∏ j : Fin M1, partialMuSum M s I2 (mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) 0 0) ≤
        C1 * ∏ j : Fin M0, partialMuSum M s I1 (mk4 (resDiv (X ^ j.1 * G0) H0) 0 0 0) := by
      intro H0 G0
      let w : Fin M1 → (i : Fin 4) → ZMod (p4 i) := fun j =>
        mk4 (resDiv (X ^ j.1 * G0) H0) 0 0 0
      have hEq : ∀ H1 G1,
          (∏ j : Fin M1, partialMuSum M s I2 (mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) 0 0)) =
          ∏ j : Fin M1, partialMuSum M s I2 (𝓫 (w j) i1 (resDiv (X ^ j.1 * G1) H1)) := by
        intro H1 G1
        apply 𝒰 rfl; intro j _
        congr 1; ext i
        have hi : i ∈ I0 := by rw [hI0_univ]; exact 𝒡 i
        simp only [I0, I1, I2, I3, 𝓎, 𝓲] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · simp [w, hmk4_0, hne01]
        · simp [w, hmk4_1]
        · simp [w, hmk4_2, hne12.symm]
        · simp [w, hmk4_3, hne13.symm]
      simp_rw [hEq]
      exact large_sieve_iter_step hα0 hα hi1_not (min_le_left _ _) hM01 w
    have hs0 :
        ∑ H0 ∈ MonicP0 (p4 i0) (ℓ i0), ∑ G0 ∈ CoprimeLt (p4 i0) H0,
          ∏ j : Fin M0, partialMuSum M s I1 (mk4 (resDiv (X ^ j.1 * G0) H0) 0 0 0) ≤ C0 := by
      let w : Fin M0 → (i : Fin 4) → ZMod (p4 i) := fun _ => mk4 0 0 0 0
      have hEq : ∀ H0 G0,
          (∏ j : Fin M0, partialMuSum M s I1 (mk4 (resDiv (X ^ j.1 * G0) H0) 0 0 0)) =
          ∏ j : Fin M0, partialMuSum M s I1 (𝓫 (w j) i0 (resDiv (X ^ j.1 * G0) H0)) := by
        intro H0 G0
        apply 𝒰 rfl; intro j _
        congr 1; ext i
        have hi : i ∈ I0 := by rw [hI0_univ]; exact 𝒡 i
        simp only [I0, I1, I2, I3, 𝓎, 𝓲] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · simp [w, hmk4_0]
        · simp [w, hmk4_1, hne01.symm]
        · simp [w, hmk4_2, hne02.symm]
        · simp [w, hmk4_3, hne03.symm]
      simp_rw [hEq]
      have h := large_sieve_iter_step hα0 hα hi0_not (min_le_left _ _) (𝕢 M0) w
      simpa [C0] using h
    calc ∑ H0 ∈ MonicP0 (p4 i0) (ℓ i0), ∑ G0 ∈ CoprimeLt (p4 i0) H0,
         ∑ H1 ∈ MonicP0 (p4 i1) (ℓ i1), ∑ G1 ∈ CoprimeLt (p4 i1) H1,
         ∑ H2 ∈ MonicP0 (p4 i2) (ℓ i2), ∑ G2 ∈ CoprimeLt (p4 i2) H2,
         ∑ H3 ∈ MonicP0 (p4 i3) (ℓ i3), ∑ G3 ∈ CoprimeLt (p4 i3) H3,
           F (mk4 H0 H1 H2 H3) (mk4 G0 G1 G2 G3)
        ≤ C3 * ∑ H0 ∈ MonicP0 (p4 i0) (ℓ i0), ∑ G0 ∈ CoprimeLt (p4 i0) H0,
          ∑ H1 ∈ MonicP0 (p4 i1) (ℓ i1), ∑ G1 ∈ CoprimeLt (p4 i1) H1,
          ∑ H2 ∈ MonicP0 (p4 i2) (ℓ i2), ∑ G2 ∈ CoprimeLt (p4 i2) H2,
            ∏ j : Fin M2, partialMuSum M s I3 (mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) (resDiv (X ^ j.1 * G2) H2) 0) := by
          simp_rw [𝒪]
          exact 𝒥 (fun H0 _ => 𝒥 (fun G0 _ => 𝒥 (fun H1 _ => 𝒥 (fun G1 _ => 𝒥 (fun H2 _ => 𝒥 (fun G2 _ => hs3 H0 G0 H1 G1 H2 G2))))))
      _ ≤ C3 * (C2 * ∑ H0 ∈ MonicP0 (p4 i0) (ℓ i0), ∑ G0 ∈ CoprimeLt (p4 i0) H0,
          ∑ H1 ∈ MonicP0 (p4 i1) (ℓ i1), ∑ G1 ∈ CoprimeLt (p4 i1) H1,
            ∏ j : Fin M1, partialMuSum M s I2 (mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) 0 0)) := by
          apply mul_le_mul_of_nonneg_left _ hC3_nn
          simp_rw [𝒪]
          exact 𝒥 (fun H0 _ => 𝒥 (fun G0 _ => 𝒥 (fun H1 _ => 𝒥 (fun G1 _ => hs2 H0 G0 H1 G1))))
      _ ≤ C3 * (C2 * (C1 * ∑ H0 ∈ MonicP0 (p4 i0) (ℓ i0), ∑ G0 ∈ CoprimeLt (p4 i0) H0,
            ∏ j : Fin M0, partialMuSum M s I1 (mk4 (resDiv (X ^ j.1 * G0) H0) 0 0 0))) := by
          apply mul_le_mul_of_nonneg_left _ hC3_nn
          apply mul_le_mul_of_nonneg_left _ hC2_nn
          simp_rw [𝒪]
          exact 𝒥 (fun H0 _ => 𝒥 (fun G0 _ => hs1 H0 G0))
      _ ≤ C3 * (C2 * (C1 * C0)) := by
          apply mul_le_mul_of_nonneg_left _ hC3_nn
          apply mul_le_mul_of_nonneg_left _ hC2_nn
          exact mul_le_mul_of_nonneg_left hs0 hC1_nn
      _ = C3 * C2 * C1 * C0 := by ring
  have hfinal : (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) * (C3 * C2 * C1 * C0) ≤
      (210 : ℝ) ^ (max (0 : ℝ) ((L : ℝ) - γ * (m : ℝ))) * α ^ (min (2 * L) m) :=
    delta4_large_sieve_combine hγ hα0 ℓ hL_ge σ hℓ3_eq M0 M1 M2 M3 rfl rfl rfl rfl hM01 hM12 hM23
      I3 I2 I1 I0 rfl rfl rfl rfl hI0_univ hi2_not hi1_not hi0_not
  calc (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) *
        ∑ H ∈ 𝒢 (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
          ∑ G ∈ 𝒢 (fun i : Fin 4 => CoprimeLt (p4 i) (H i)),
            ∏ j : Fin m, ‖muHat M (psi4 (fun i => resDiv ((X : (ZMod (p4 i))[X]) ^ (j : ℕ) * G i) (H i)))‖ ^ s
      ≤ (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) * (C3 * C2 * C1 * C0) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact htrunc.trans (hnest.trans_le hiter)
    _ ≤ (210 : ℝ) ^ (max (0 : ℝ) ((L : ℝ) - γ * (m : ℝ))) * α ^ (min (2 * L) m) := hfinal

private lemma rpow_ge_of_ge {r K x : ℝ} (hr : 0 < r) (hx : max 1 ((max 1 K) ^ (1 / r)) ≤ x) :
    K ≤ x ^ r := by
  have hK1 : 1 ≤ max 1 K := le_max_left 1 K
  have hK0 : 0 ≤ max 1 K := by linarith
  have hpow_le : (max 1 K) ^ (1 / r) ≤ x := le_trans (le_max_right _ _) hx
  have h1 : max 1 K ≤ x ^ r := by
    calc max 1 K = (max 1 K) ^ (1 : ℝ) := (𝔂 _).symm
      _ = (max 1 K) ^ ((1 / r) * r) := by rw [one_div_mul_cancel hr.ne']
      _ = ((max 1 K) ^ (1 / r)) ^ r := 𝓻 hK0 (1 / r) r
      _ ≤ x ^ r := 𝓹 (𝒩 hK0 _) hpow_le hr.le
  exact le_trans (le_max_right 1 K) h1

private lemma eventually_rpow_log_le_rpow {a b A B C D : ℝ}
    (_ha : 0 < a) (hab : a < b) (hB : 0 < B) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      A * (n : ℝ) ^ a + C * 𝒝 (n : ℝ) + D ≤ B * (n : ℝ) ^ b := by
  have hb : 0 < b := lt_trans _ha hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hb2 : 0 < b / 2 := by linarith
  let X1 : ℝ := max 1 ((max 1 (3 * |A| / B)) ^ (1 / (b - a)))
  let X2 : ℝ := max 1 ((max 1 (3 * (|C| * (2 / b)) / B)) ^ (1 / (b / 2)))
  let X3 : ℝ := max 1 ((max 1 (3 * D / B)) ^ (1 / b))
  refine ⟨⌈max (max X1 X2) X3⌉₊ + 1, fun n hn => ?_⟩
  have hnx : max (max X1 X2) X3 ≤ (n : ℝ) := by
    have h1 : (⌈max (max X1 X2) X3⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show ⌈max (max X1 X2) X3⌉₊ ≤ n by omega)
    exact le_trans (𝔘 _) h1
  have hX1 : X1 ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnx
  have hX2 : X2 ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnx
  have hX3 : X3 ≤ (n : ℝ) := le_trans (le_max_right _ _) hnx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hX1
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hterm1 : A * (n : ℝ) ^ a ≤ (B / 3) * (n : ℝ) ^ b := by
    have hr := rpow_ge_of_ge hba hX1
    have hA : |A| ≤ (B / 3) * (n : ℝ) ^ (b - a) := by
      have hmul := mul_le_mul_of_nonneg_left hr (show 0 ≤ B / 3 by linarith)
      have hsimp : (B / 3) * (3 * |A| / B) = |A| := by field_simp [hB.ne']
      linarith
    calc A * (n : ℝ) ^ a ≤ |A| * (n : ℝ) ^ a :=
          mul_le_mul_of_nonneg_right (le_abs_self A) (𝒩 hn0.le _)
      _ ≤ ((B / 3) * (n : ℝ) ^ (b - a)) * (n : ℝ) ^ a :=
          mul_le_mul_of_nonneg_right hA (𝒩 hn0.le _)
      _ = (B / 3) * ((n : ℝ) ^ (b - a) * (n : ℝ) ^ a) := mul_assoc _ _ _
      _ = (B / 3) * (n : ℝ) ^ b := by
          rw [← 𝓓 hn0, sub_add_cancel]
  have hterm2 : C * 𝒝 (n : ℝ) ≤ (B / 3) * (n : ℝ) ^ b := by
    have hlog_nn : 0 ≤ 𝒝 (n : ℝ) := 𝓼 hn1
    have hlog_le : 𝒝 (n : ℝ) ≤ (2 / b) * (n : ℝ) ^ (b / 2) := by
      have h1 : 𝒝 ((n : ℝ) ^ (b / 2)) ≤ (n : ℝ) ^ (b / 2) - 1 := 𝓚 (𝓌 hn0 _)
      rw [Real.log_rpow hn0] at h1
      have h2 : (b / 2) * 𝒝 (n : ℝ) ≤ (n : ℝ) ^ (b / 2) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / b by positivity)
      have hsimp : (2 / b) * ((b / 2) * 𝒝 (n : ℝ)) = 𝒝 (n : ℝ) := by
        field_simp [hb.ne']
      linarith
    have hr := rpow_ge_of_ge hb2 hX2
    have hC : |C| * (2 / b) ≤ (B / 3) * (n : ℝ) ^ (b / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hr (show 0 ≤ B / 3 by linarith)
      have hsimp : (B / 3) * (3 * (|C| * (2 / b)) / B) = |C| * (2 / b) := by
        field_simp [hB.ne']
      linarith
    calc C * 𝒝 (n : ℝ) ≤ |C| * 𝒝 (n : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hlog_nn
      _ ≤ |C| * ((2 / b) * (n : ℝ) ^ (b / 2)) :=
          mul_le_mul_of_nonneg_left hlog_le (abs_nonneg C)
      _ = (|C| * (2 / b)) * (n : ℝ) ^ (b / 2) := (mul_assoc _ _ _).symm
      _ ≤ ((B / 3) * (n : ℝ) ^ (b / 2)) * (n : ℝ) ^ (b / 2) :=
          mul_le_mul_of_nonneg_right hC (𝒩 hn0.le _)
      _ = (B / 3) * ((n : ℝ) ^ (b / 2) * (n : ℝ) ^ (b / 2)) := mul_assoc _ _ _
      _ = (B / 3) * (n : ℝ) ^ b := by
          rw [← 𝓓 hn0]; congr 2; ring
  have hterm3 : D ≤ (B / 3) * (n : ℝ) ^ b := by
    have hr := rpow_ge_of_ge hb hX3
    have hmul := mul_le_mul_of_nonneg_left hr (show 0 ≤ B / 3 by linarith)
    have hsimp : (B / 3) * (3 * D / B) = D := by field_simp [hB.ne']
    linarith
  linarith

private lemma nat_div_ge_sub_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 ≤ ((a / b : ℕ) : ℝ) := by
  have h1 : a < (a / b + 1) * b := by
    have := 𝕴 a b
    have := Ă a hb
    nlinarith
  have h2 : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast h1
  have hb_pos : (0 : ℝ) < (b : ℝ) := 𝒾.mpr hb
  rw [sub_le_iff_le_add, div_le_iff₀ hb_pos]
  linarith

lemma exists_beta_lt_one_uniform :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ M : ℕ, 1 ≤ M → ∀ k : ℤ, ¬((210 : ℤ) ∣ k) → ‖muHat M ((k : ℝ) / 210)‖ ≤ β := by
  obtain ⟨S, hS_eq⟩ : ∃ S : Finset ℕ, S = 𝓏 1 210 := ⟨_, rfl⟩
  have hS : S.Nonempty := ⟨1, by simp [hS_eq]⟩
  let δ : ℝ := S.inf' hS (fun r => ‖e ((r : ℝ) / 210) - 1‖)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro r hr
    rw [hS_eq, 𝓙] at hr
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    rw [e_eq_one_iff] at heq
    obtain ⟨q, hq⟩ := heq
    have h1 : (r : ℝ) = (q : ℝ) * 210 := by linarith
    have h2 : (r : ℤ) = q * 210 := by exact_mod_cast h1
    omega
  let M₀ : ℕ := ⌈4 / δ⌉₊ + 1
  have hM₀_gt1 : 1 < M₀ := by
    have h1 : 1 ≤ ⌈4 / δ⌉₊ := 𝓁.mpr (fun h => by
      have hle : 4 / δ ≤ (⌈4 / δ⌉₊ : ℝ) := 𝔘 _
      rw [h, 𝔛] at hle
      have : (0 : ℝ) < 4 / δ := by positivity
      linarith)
    omega
  let P : Finset (ℕ × ℕ) := 𝓏 1 M₀ ×ˢ S
  have hP : P.Nonempty := ⟨(1, 1), 𝒱.mpr ⟨by simp [𝓙]; omega, by simp [hS_eq]⟩⟩
  let β : ℝ := max (1 / 2) (P.sup' hP (fun q => ‖muHat q.1 ((q.2 : ℝ) / 210)‖))
  refine ⟨β, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_, ?_⟩
  · apply max_lt (by norm_num)
    rw [Finset.sup'_lt_iff]
    intro q hq
    rw [𝒱, 𝓙, hS_eq, 𝓙] at hq
    apply norm_muHat_lt_one_of_not_int hq.1.1
    rintro ⟨m, hm⟩
    have h1 : (q.2 : ℝ) = (m : ℝ) * 210 := by linarith
    have h2 : (q.2 : ℤ) = m * 210 := by exact_mod_cast h1
    omega
  · intro M hM k hk
    let r : ℕ := (k % 210).toNat
    have hmod_nn : 0 ≤ k % 210 := Int.emod_nonneg k (by norm_num)
    have hmod_lt : k % 210 < 210 := Int.emod_lt_of_pos k (by norm_num)
    have hmod_ne : k % 210 ≠ 0 := fun h => hk (Int.dvd_iff_emod_eq_zero.mpr h)
    have hr_mem : r ∈ S := by rw [hS_eq, 𝓙]; omega
    have hdiv : (k : ℝ) / 210 = (r : ℝ) / 210 + ((k / 210 : ℤ) : ℝ) := by
      have h1 : (k : ℤ) = (r : ℤ) + (k / 210) * 210 := by
        have h2 : (r : ℤ) = k % 210 := Int.toNat_of_nonneg hmod_nn
        rw [h2]; linarith [Int.emod_add_mul_ediv k 210]
      have h2 : (k : ℝ) = (r : ℝ) + ((k / 210 : ℤ) : ℝ) * 210 := by exact_mod_cast h1
      linarith
    rw [hdiv, muHat_add_int]
    by_cases hlt : M < M₀
    · have hmem : (M, r) ∈ P := 𝒱.mpr ⟨𝓙.mpr ⟨hM, hlt⟩, hr_mem⟩
      exact le_trans (Finset.le_sup' (fun q : ℕ × ℕ => ‖muHat q.1 ((q.2 : ℝ) / 210)‖) hmem) (le_max_right _ _)
    · push Not at hlt
      refine le_trans ?_ (le_max_left _ _)
      unfold muHat
      rw [norm_div, 𝔖]
      let z : ℂ := e ((r : ℝ) / 210)
      have hgeom : (∑ j ∈ 𝒦 (M + 1), z ^ j) * (z - 1) = z ^ (M + 1) - 1 :=
        geom_sum_mul z (M + 1)
      have hsum_eq : (∑ j ∈ 𝒦 (M + 1), e ((j : ℝ) * ((r : ℝ) / 210))) =
          ∑ j ∈ 𝒦 (M + 1), z ^ j := 𝒠 rfl (fun j _ => e_nat_mul j _)
      rw [hsum_eq]
      have hnorm_mul : ‖∑ j ∈ 𝒦 (M + 1), z ^ j‖ * ‖z - 1‖ ≤ 2 := by
        rw [← norm_mul, hgeom]
        calc ‖z ^ (M + 1) - 1‖ ≤ ‖z ^ (M + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_pow, norm_e, one_pow, norm_one]
          _ = 2 := by norm_num
      have hδ_le : δ ≤ ‖z - 1‖ := by
        dsimp only [δ, z]
        exact Finset.inf'_le (s := S) (f := fun r => ‖e ((r : ℝ) / 210) - 1‖) hr_mem
      have hsum_le : ‖∑ j ∈ 𝒦 (M + 1), z ^ j‖ ≤ 2 / δ := by
        rw [le_div_iff₀ hδ_pos]
        exact le_trans (mul_le_mul_of_nonneg_left hδ_le (norm_nonneg _)) hnorm_mul
      have hM_ge : 4 / δ ≤ ((M + 1 : ℕ) : ℝ) := by
        have h1 : 4 / δ ≤ (⌈4 / δ⌉₊ : ℝ) := 𝔘 _
        have h2 : (⌈4 / δ⌉₊ : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (show ⌈4 / δ⌉₊ ≤ M + 1 by omega)
        linarith
      rw [div_le_iff₀ (by positivity)]
      have hmul : (1 / 2 : ℝ) * (4 / δ) ≤ (1 / 2 : ℝ) * ((M + 1 : ℕ) : ℝ) := by linarith
      have h2eq : (1 / 2 : ℝ) * (4 / δ) = 2 / δ := by ring
      linarith

theorem deltaP4_uniform_bound :
    ∃ N₀ : ℕ, ∀ M n : ℕ, 1 ≤ M → N₀ ≤ n →
      (∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
        (∑ k ∈ 𝒦 Q, ‖(∑ j ∈ 𝒦 (M + 1),
          (Ď (𝕏 * ((Real.pi / 105 : ℝ) : ℂ)) ^ (k * R + l * Q)) ^ j) /
            ((M + 1 : ℕ) : ℂ)‖) / ĭ Q ≤ 1 - (n : ℝ) ^ (-(1 / 10 : ℝ))) →
      let m : ℕ := ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
      (∑ d : Fin 4 → Fin (m + 1), ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
        let D : (i : Fin 4) → (ZMod (p4 i))[X] := fun i =>
          (X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
            ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * (X : (ZMod (p4 i))[X]) ^ (j : ℕ)
        if ∀ i, (D i).coeff 0 ≠ 0 then
          ⨆ e : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
            |(((𝒤 : Finset (Fin n → Fin (M + 1))).filter fun a =>
                (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
                ∀ i, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) -
                  ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
                ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
              1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
        else 0) ≤ (n : ℝ) ^ (-30 : ℝ) := by
  obtain ⟨β, hβ_pos, hβ_lt1, hβ_unif⟩ := exists_beta_lt_one_uniform
  let cβ : ℝ := -𝒝 β
  let C210 : ℝ := 𝒝 210
  have hcβ : 0 < cβ := neg_pos.mpr (Real.log_neg hβ_pos hβ_lt1)
  have hC210 : 0 < C210 := 𝔝 (by norm_num)
  obtain ⟨n₁, hn₁⟩ := eventually_rpow_log_le_rpow
    (a := (1 : ℝ) / 3) (b := (2 : ℝ) / 3) (A := C210) (B := cβ) (C := 40) (D := 2 * cβ)
    (by norm_num) (by norm_num) hcβ
  obtain ⟨n₂, hn₂⟩ := eventually_rpow_log_le_rpow
    (a := (1 : ℝ) / 10) (b := (7 : ℝ) / 30) (A := 0) (B := 1) (C := 40) (D := 0)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₃, hn₃⟩ := eventually_rpow_log_le_rpow
    (a := (88 : ℝ) / 100) (b := (9 : ℝ) / 10) (A := C210) (B := 1) (C := 40) (D := C210 + 1)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max 81 (max n₁ (max n₂ n₃)), fun M n hM hn hF => ?_⟩
  have hn81 : 81 ≤ n := le_trans (le_max_left _ _) hn
  have hnn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnn2 : n₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hnn3 : n₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hβ := hβ_unif M hM
  let α : ℝ := 1 - (n : ℝ) ^ (-(1 / 10 : ℝ))
  have hn_m10_lt1 : (n : ℝ) ^ (-(1 / 10 : ℝ)) < 1 := by
    rw [𝔃 hn_pos.le]
    have hgt1 : (1 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 10) :=
      Real.one_lt_rpow (by exact_mod_cast (show 1 < n by omega)) (by norm_num)
    exact inv_lt_one_of_one_lt₀ hgt1
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt1 : α < 1 := by
    dsimp only [α]
    have : 0 < (n : ℝ) ^ (-(1 / 10 : ℝ)) := 𝓌 hn_pos _
    linarith
  let cα : ℝ := -𝒝 α
  have hcα_ge : (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ cα := by
    have hlog := 𝓚 hα_pos
    dsimp only [cα, α] at hlog ⊢; linarith
  have hcα_pos : 0 < cα := lt_of_lt_of_le (𝓌 hn_pos _) hcα_ge
  have hα : ∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
      ∑ k ∈ 𝒦 Q, ‖muHat M ((k : ℝ) / Q + (l : ℝ) / R)‖ ^ 1 ≤
        α * (Q : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
    intro Q R l hQR hQ hl
    have hQpos : (0 : ℝ) < (Q : ℝ) := 𝒾.mpr (by omega)
    have hsqrt_pos : 0 < ĭ (Q : ℝ) := Real.sqrt_pos.mpr hQpos
    have h := hF Q R l hQR hQ hl
    rw [div_le_iff₀ hsqrt_pos] at h
    have hsqrt_eq : ĭ (Q : ℝ) = (Q : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]; norm_num
    rw [hsqrt_eq] at h
    refine le_trans ?_ h
    apply le_of_eq
    apply 𝒠 rfl
    intro k _
    rw [pow_one]
    congr 1
    simp only [muHat]
    apply congrArg (· / ((M + 1 : ℕ) : ℂ))
    apply 𝒠 rfl
    intro j _
    rw [phase_pow_eq_e hQR, ← e_nat_mul]
  dsimp only
  set m_deg : ℕ := ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ ((88 : ℝ) / 100)⌋₊
  let m_blk : ℕ := (n - 1) / 1
  have hmblk_eq : m_blk = n - 1 := Nat.div_one _
  let L₀ : ℕ := ⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  have hstep1 := deltaP4_le_sum_delta4 hM hn1 m_deg
  have hdelta_unif : ∀ ℓ ∈ (𝒢 (fun _ : Fin 4 => 𝒦 (m_deg + 1))).filter
      (fun ℓ => ∃ i, 1 ≤ ℓ i), delta4 M n ℓ ≤ (n : ℝ) ^ (-40 : ℝ) := by
    intro ℓ hℓ
    rw [𝒜, 𝒣] at hℓ
    obtain ⟨hℓ_lt, hℓ_pos⟩ := hℓ
    let L : ℕ := max (ℓ 0) (max (ℓ 1) (max (ℓ 2) (ℓ 3)))
    have hL_ge : ∀ i : Fin 4, ℓ i ≤ L := by
      intro i; fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hL_eq : ∃ i : Fin 4, ℓ i = L := by
      rcases le_total (ℓ 2) (ℓ 3) with h23 | h32
      · have hmax23 : max (ℓ 2) (ℓ 3) = ℓ 3 := max_eq_right h23
        rcases le_total (ℓ 1) (ℓ 3) with h13 | h31
        · have hmax123 : max (ℓ 1) (max (ℓ 2) (ℓ 3)) = ℓ 3 := by rw [hmax23, max_eq_right h13]
          rcases le_total (ℓ 0) (ℓ 3) with h03 | h30
          · exact ⟨3, by simp [L, hmax123, max_eq_right h03]⟩
          · exact ⟨0, by simp [L, hmax123, max_eq_left h30]⟩
        · have hmax123 : max (ℓ 1) (max (ℓ 2) (ℓ 3)) = ℓ 1 := by rw [hmax23, max_eq_left h31]
          rcases le_total (ℓ 0) (ℓ 1) with h01 | h10
          · exact ⟨1, by simp [L, hmax123, max_eq_right h01]⟩
          · exact ⟨0, by simp [L, hmax123, max_eq_left h10]⟩
      · have hmax23 : max (ℓ 2) (ℓ 3) = ℓ 2 := max_eq_left h32
        rcases le_total (ℓ 1) (ℓ 2) with h12 | h21
        · have hmax123 : max (ℓ 1) (max (ℓ 2) (ℓ 3)) = ℓ 2 := by rw [hmax23, max_eq_right h12]
          rcases le_total (ℓ 0) (ℓ 2) with h02 | h20
          · exact ⟨2, by simp [L, hmax123, max_eq_right h02]⟩
          · exact ⟨0, by simp [L, hmax123, max_eq_left h20]⟩
        · have hmax123 : max (ℓ 1) (max (ℓ 2) (ℓ 3)) = ℓ 1 := by rw [hmax23, max_eq_left h21]
          rcases le_total (ℓ 0) (ℓ 1) with h01 | h10
          · exact ⟨1, by simp [L, hmax123, max_eq_right h01]⟩
          · exact ⟨0, by simp [L, hmax123, max_eq_left h10]⟩
    have hL_pos : 1 ≤ L := by
      obtain ⟨i, hi⟩ := hℓ_pos; exact le_trans hi (hL_ge i)
    have hL_le_mdeg : L ≤ m_deg := by
      obtain ⟨i, hi⟩ := hL_eq; have := 𝒸.mp (hℓ_lt i); omega
    have htarget : (n : ℝ) ^ (-40 : ℝ) = 𝒞 (-40 * 𝒝 (n : ℝ)) := by
      rw [𝔉 hn_pos]; ring_nf
    rw [htarget]
    by_cases hR1 : L ≤ L₀
    · -- Regime 1: 1 ≤ L ≤ L₀
      have hbd := delta4_le_small_L (n := n) hβ_pos.le hβ hL_ge hL_pos hℓ_pos
      have hpow210 : (210 : ℝ) ^ L = 𝒞 ((L : ℝ) * C210) := by
        rw [← 𝓉 (by norm_num : (0 : ℝ) < 210), ← 𝒯]
      have hpowβ : β ^ ((n - 1) / L) = 𝒞 (-((((n - 1) / L : ℕ) : ℝ) * cβ)) := by
        rw [← 𝓉 hβ_pos, ← 𝒯]
        congr 1; simp only [cβ]; ring
      refine hbd.trans ?_
      rw [hpow210, hpowβ, ← 𝓒]
      apply 𝓋.mpr
      have hL_le_r : (L : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
        have h1 : (L : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hR1
        exact le_trans h1 (𝔬 (𝒩 hn_pos.le _))
      have hdiv_ge : (n : ℝ) ^ ((2 : ℝ) / 3) - 2 ≤ (((n - 1) / L : ℕ) : ℝ) := by
        have h1 : ((n - 1 : ℕ) : ℝ) / (L : ℝ) - 1 ≤ (((n - 1) / L : ℕ) : ℝ) :=
          nat_div_ge_sub_one (n - 1) L (by omega)
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [𝕘 hn1]
        rw [hcast] at h1
        have hL_pos_r : (0 : ℝ) < (L : ℝ) := 𝒾.mpr (by omega)
        have hnr13_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) := 𝓌 hn_pos _
        have h2 : ((n : ℝ) - 1) / (n : ℝ) ^ ((1 : ℝ) / 3) ≤ ((n : ℝ) - 1) / (L : ℝ) :=
          div_le_div_of_nonneg_left (by linarith) hL_pos_r hL_le_r
        have h3 : (n : ℝ) ^ ((2 : ℝ) / 3) - 1 ≤ ((n : ℝ) - 1) / (n : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [le_div_iff₀ hnr13_pos]
          have hmul : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
            rw [← 𝓓 hn_pos]; norm_num
          have h1le : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hn_ge1 (by norm_num)
          nlinarith
        linarith
      have hasymp := hn₁ n hnn1
      have hmul1 : (L : ℝ) * C210 ≤ C210 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [mul_comm C210]; exact mul_le_mul_of_nonneg_right hL_le_r hC210.le
      have hmul2 : cβ * (n : ℝ) ^ ((2 : ℝ) / 3) - 2 * cβ ≤ (((n - 1) / L : ℕ) : ℝ) * cβ := by
        have h := mul_le_mul_of_nonneg_right hdiv_ge hcβ.le
        linarith [show ((n : ℝ) ^ ((2 : ℝ) / 3) - 2) * cβ = cβ * (n : ℝ) ^ ((2 : ℝ) / 3) - 2 * cβ by ring]
      linarith
    · push Not at hR1
      have hL_gt_r : (n : ℝ) ^ ((1 : ℝ) / 3) < (L : ℝ) := by
        have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) < (L₀ : ℝ) + 1 := 𝔚 _
        have h2 : (L₀ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hR1
        linarith
      have hls := delta4_le_large_sieve (n := n) (s := 1) (γ := (1 : ℝ) / 2)
        (le_refl 1) (le_refl _) hα_pos.le hα hL_ge hL_eq
      dsimp only at hls
      by_cases hR2 : (L : ℝ) ≤ ((1 : ℝ) / 2) * (m_blk : ℝ)
      · -- Regime 2: L₀ < L ≤ (1/2) * (n - 1)
        have hmax0 : max (0 : ℝ) ((L : ℝ) - ((1 : ℝ) / 2) * (m_blk : ℝ)) = 0 := max_eq_left (by linarith)
        have hL_le_mblk : L ≤ m_blk := by
          have : (L : ℝ) ≤ (m_blk : ℝ) := by linarith
          exact_mod_cast this
        have hmin_ge : L ≤ min (2 * L) m_blk := le_min (by omega) hL_le_mblk
        have hα_le : α ^ (min (2 * L) m_blk) ≤ α ^ L :=
          pow_le_pow_of_le_one hα_pos.le hα_lt1.le hmin_ge
        refine hls.trans ?_
        rw [hmax0, Real.rpow_zero, one_mul]
        refine hα_le.trans ?_
        have hpowα : α ^ L = 𝒞 (-((L : ℝ) * cα)) := by
          rw [← 𝓉 hα_pos, ← 𝒯]
          congr 1; simp only [cα]; ring
        rw [hpowα]
        apply 𝓋.mpr
        have hmul : (n : ℝ) ^ ((7 : ℝ) / 30) ≤ (L : ℝ) * cα := by
          calc (n : ℝ) ^ ((7 : ℝ) / 30)
              = (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
                rw [← 𝓓 hn_pos]; norm_num
            _ ≤ (L : ℝ) * cα :=
                mul_le_mul hL_gt_r.le hcα_ge (𝒩 hn_pos.le _) (𝒨 _)
        have hasymp := hn₂ n hnn2
        linarith
      · -- Regime 3: (1/2) * (n - 1) < L ≤ m_deg
        push Not at hR2
        have hmax_pos : max (0 : ℝ) ((L : ℝ) - ((1 : ℝ) / 2) * (m_blk : ℝ)) =
            (L : ℝ) - ((1 : ℝ) / 2) * (m_blk : ℝ) := max_eq_right (by linarith)
        have hmblk_le_2L : m_blk ≤ 2 * L := by
          have : (m_blk : ℝ) ≤ ((2 * L : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hmin_eq : min (2 * L) m_blk = m_blk := min_eq_right hmblk_le_2L
        refine hls.trans ?_
        rw [hmax_pos, hmin_eq]
        have hpow210 : (210 : ℝ) ^ ((L : ℝ) - ((1 : ℝ) / 2) * (m_blk : ℝ)) = 𝒞 (((L : ℝ) - ((1 : ℝ) / 2) * (m_blk : ℝ)) * C210) := by
          rw [𝔉 (by norm_num : (0 : ℝ) < 210)]
          congr 1; simp only [C210]; ring
        have hpowα : α ^ m_blk = 𝒞 (-((m_blk : ℝ) * cα)) := by
          rw [← 𝓉 hα_pos, ← 𝒯]
          congr 1; simp only [cα]; ring
        rw [hpow210, hpowα, ← 𝓒]
        apply 𝓋.mpr
        have hmblk_cast : (m_blk : ℝ) = (n : ℝ) - 1 := by rw [hmblk_eq]; simp [𝕘 hn1]
        have hL_le_r : (L : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ ((88 : ℝ) / 100) := by
          have h1 : (L : ℝ) ≤ (m_deg : ℝ) := by exact_mod_cast hL_le_mdeg
          exact le_trans h1 (𝔬 (by positivity))
        have hdiff_le : (L : ℝ) - ((1 : ℝ) / 2) * (m_blk : ℝ) ≤ (n : ℝ) ^ ((88 : ℝ) / 100) + 1 := by
          rw [hmblk_cast]; linarith
        have hmul1 : ((L : ℝ) - ((1 : ℝ) / 2) * (m_blk : ℝ)) * C210 ≤
            C210 * (n : ℝ) ^ ((88 : ℝ) / 100) + C210 := by
          have h := mul_le_mul_of_nonneg_right hdiff_le hC210.le
          linarith [show ((n : ℝ) ^ ((88 : ℝ) / 100) + 1) * C210 =
            C210 * (n : ℝ) ^ ((88 : ℝ) / 100) + C210 by ring]
        have hmul2 : (n : ℝ) ^ ((9 : ℝ) / 10) - 1 ≤ (m_blk : ℝ) * cα := by
          have h1 : ((n : ℝ) - 1) * (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ (m_blk : ℝ) * cα := by
            rw [hmblk_cast]
            exact mul_le_mul_of_nonneg_left hcα_ge (by linarith)
          have h2 : (n : ℝ) * (n : ℝ) ^ (-(1 / 10 : ℝ)) = (n : ℝ) ^ ((9 : ℝ) / 10) := by
            calc (n : ℝ) * (n : ℝ) ^ (-(1 / 10 : ℝ))
                = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 10 : ℝ)) := by rw [𝔂]
              _ = (n : ℝ) ^ ((9 : ℝ) / 10) := by rw [← 𝓓 hn_pos]; norm_num
          have h3 : ((n : ℝ) - 1) * (n : ℝ) ^ (-(1 / 10 : ℝ)) =
              (n : ℝ) ^ ((9 : ℝ) / 10) - (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
            rw [sub_mul, one_mul, h2]
          linarith
        have hasymp := hn₃ n hnn3
        linarith
  refine hstep1.trans ?_
  have hsum_le : ∑ ℓ ∈ (𝒢 (fun _ : Fin 4 => 𝒦 (m_deg + 1))).filter
      (fun ℓ => ∃ i, 1 ≤ ℓ i), delta4 M n ℓ ≤
      ((m_deg + 1 : ℝ) ^ 4) * (n : ℝ) ^ (-40 : ℝ) := by
    calc ∑ ℓ ∈ (𝒢 (fun _ : Fin 4 => 𝒦 (m_deg + 1))).filter
          (fun ℓ => ∃ i, 1 ≤ ℓ i), delta4 M n ℓ
        ≤ ∑ _ℓ ∈ (𝒢 (fun _ : Fin 4 => 𝒦 (m_deg + 1))).filter
          (fun ℓ => ∃ i, 1 ≤ ℓ i), (n : ℝ) ^ (-40 : ℝ) := 𝒥 hdelta_unif
      _ = (((𝒢 (fun _ : Fin 4 => 𝒦 (m_deg + 1))).filter
            (fun ℓ => ∃ i, 1 ≤ ℓ i)).card : ℝ) * (n : ℝ) ^ (-40 : ℝ) := by
          rw [𝒼, nsmul_eq_mul]
      _ ≤ ((m_deg + 1 : ℝ) ^ 4) * (n : ℝ) ^ (-40 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (𝒩 hn_pos.le _)
          have hcard : ((𝒢 (fun _ : Fin 4 => 𝒦 (m_deg + 1))).filter
              (fun ℓ => ∃ i, 1 ≤ ℓ i)).card ≤ (m_deg + 1) ^ 4 := by
            calc ((𝒢 (fun _ : Fin 4 => 𝒦 (m_deg + 1))).filter _).card
                ≤ (𝒢 (fun _ : Fin 4 => 𝒦 (m_deg + 1))).card :=
                  Finset.card_filter_le _ _
              _ = (m_deg + 1) ^ 4 := by
                  rw [𝓸]; simp [𝕞]
          exact_mod_cast hcard
  have hmdeg_le : (m_deg + 1 : ℝ) ≤ 3 * (n : ℝ) := by
    have h1 : (m_deg : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ ((88 : ℝ) / 100) := 𝔬 (by positivity)
    have h3 : (n : ℝ) ^ ((88 : ℝ) / 100) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ ((88 : ℝ) / 100) ≤ (n : ℝ) ^ (1 : ℝ) := 𝒻 hn_ge1 (by norm_num)
        _ = (n : ℝ) := 𝔂 _
    linarith
  calc ((m_deg + 1 : ℝ) ^ 4) *
        ∑ ℓ ∈ (𝒢 (fun _ : Fin 4 => 𝒦 (m_deg + 1))).filter
          (fun ℓ => ∃ i, 1 ≤ ℓ i), delta4 M n ℓ
      ≤ ((m_deg + 1 : ℝ) ^ 4) * (((m_deg + 1 : ℝ) ^ 4) * (n : ℝ) ^ (-40 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((m_deg + 1 : ℝ) ^ 8) * (n : ℝ) ^ (-40 : ℝ) := by ring
    _ ≤ ((3 * (n : ℝ)) ^ 8) * (n : ℝ) ^ (-40 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (𝒩 hn_pos.le _)
        exact pow_le_pow_left₀ (by positivity) hmdeg_le 8
    _ = 6561 * ((n : ℝ) ^ (8 : ℝ) * (n : ℝ) ^ (-40 : ℝ)) := by
        rw [mul_pow, show (3 : ℝ) ^ 8 = 6561 by norm_num,
          show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, 𝓘]
        ring
    _ = 6561 * (n : ℝ) ^ (-32 : ℝ) := by
        rw [← 𝓓 hn_pos]; norm_num
    _ ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-32 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (𝒩 hn_pos.le _)
        have hn81_r : (81 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn81
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, 𝓘]
        nlinarith
    _ = (n : ℝ) ^ (-30 : ℝ) := by
        rw [← 𝓓 hn_pos]; norm_num

end BSKKH2

open scoped BigOperators Classical
open Polynomial

namespace BSKK

noncomputable def polyOf (p d : ℕ) (c : Fin d → Fin p) : (ZMod p)[X] :=
  X ^ d + ∑ j : Fin d, C ((c j : ℕ) : ZMod p) * X ^ (j : ℕ)

lemma polyOf_coeff_lt {p d : ℕ} (c : Fin d → Fin p) {k : ℕ} (hk : k < d) :
    (polyOf p d c).coeff k = ((c ⟨k, hk⟩ : ℕ) : ZMod p) := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, if_neg (ne_of_lt hk), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [𝒶 ⟨k, hk⟩]
  · simp
  · intro b _ hb
    have : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (𝒡 _) h

lemma polyOf_coeff_eq {p d : ℕ} (c : Fin d → Fin p) :
    (polyOf p d c).coeff d = 1 := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, if_pos rfl, finsetSum_coeff]
  have h0 : ∑ x : Fin d, (C ((c x : ℕ) : ZMod p) * X ^ (x : ℕ)).coeff d = 0 := by
    apply 𝓧
    intro x _
    rw [coeff_C_mul, coeff_X_pow, if_neg (ne_of_gt x.isLt), mul_zero]
  rw [h0, add_zero]

lemma polyOf_coeff_gt {p d : ℕ} (c : Fin d → Fin p) {k : ℕ} (hk : d < k) :
    (polyOf p d c).coeff k = 0 := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, if_neg (ne_of_gt hk), zero_add, finsetSum_coeff]
  apply 𝓧
  intro x _
  rw [coeff_C_mul, coeff_X_pow, if_neg (ne_of_gt (lt_trans x.isLt hk)), mul_zero]

lemma polyOf_natDegree {p d : ℕ} [NeZero p] [Nontrivial (ZMod p)] (c : Fin d → Fin p) :
    (polyOf p d c).natDegree = d := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk; exact polyOf_coeff_gt c hk
  · apply le_natDegree_of_ne_zero
    rw [polyOf_coeff_eq]; exact one_ne_zero

lemma polyOf_monic {p d : ℕ} [NeZero p] [Nontrivial (ZMod p)] (c : Fin d → Fin p) :
    (polyOf p d c).Monic := by
  rw [Monic, leadingCoeff, polyOf_natDegree, polyOf_coeff_eq]

lemma polyOf_injective {p d : ℕ} [NeZero p] : 𝔓 (polyOf p d) := by
  intro c₁ c₂ h
  funext k
  have hk := congr_arg (fun f => f.coeff (k : ℕ)) h
  rw [polyOf_coeff_lt c₁ k.isLt, polyOf_coeff_lt c₂ k.isLt] at hk
  have hv : ((c₁ k : ℕ) : ZMod p).val = ((c₂ k : ℕ) : ZMod p).val := congr_arg ĸ hk
  rw [đ (c₁ k).isLt, đ (c₂ k).isLt] at hv
  exact Fin.ext hv

lemma exists_polyOf {p d : ℕ} [NeZero p] (f : (ZMod p)[X]) (hf : f.Monic) (hd : f.natDegree = d) :
    ∃ c : Fin d → Fin p, polyOf p d c = f := by
  refine ⟨fun j => ⟨(f.coeff (j : ℕ)).val, 𝕡 _⟩, ?_⟩
  ext k
  by_cases hlt : k < d
  · rw [polyOf_coeff_lt _ hlt]; simp
  · by_cases heq : k = d
    · subst heq
      rw [polyOf_coeff_eq, ← hd, ← leadingCoeff, hf.leadingCoeff]
    · have hgt : d < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      rw [polyOf_coeff_gt _ hgt]
      exact (coeff_eq_zero_of_natDegree_lt (hd ▸ hgt)).symm

noncomputable def MonicPoly (p d : ℕ) : Finset (ZMod p)[X] :=
  𝒤.image (polyOf p d)

lemma mem_MonicPoly {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ MonicPoly p d ↔ f.Monic ∧ f.natDegree = d := by
  constructor
  · rintro hf
    rcases 𝒳.mp hf with ⟨c, _, rfl⟩
    exact ⟨polyOf_monic c, polyOf_natDegree c⟩
  · rintro ⟨hm, hd⟩
    rcases exists_polyOf f hm hd with ⟨c, rfl⟩
    exact 𝔱 _ (𝒡 c)

lemma card_MonicPoly (p d : ℕ) [NeZero p] : (MonicPoly p d).card = p ^ d := by
  rw [MonicPoly, 𝓵 _ polyOf_injective]
  simp [Ĩ]

noncomputable def MonicPolyLe (p m : ℕ) : Finset (ZMod p)[X] :=
  (𝒦 (m + 1)).biUnion (MonicPoly p)

lemma mem_MonicPolyLe {p m : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ MonicPolyLe p m ↔ f.Monic ∧ f.natDegree ≤ m := by
  simp only [MonicPolyLe, 𝓠, 𝒸, mem_MonicPoly]
  constructor
  · rintro ⟨d, hd, hm, rfl⟩; exact ⟨hm, 𝓴.mp hd⟩
  · rintro ⟨hm, hle⟩; exact ⟨f.natDegree, 𝓴.mpr hle, hm, rfl⟩

noncomputable def normP (p : ℕ) (f : (ZMod p)[X]) : ℝ := (p : ℝ) ^ f.natDegree

lemma normP_pos {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : 0 < normP p f :=
  pow_pos (𝒾.mpr (Fact.out : p.Prime).pos) _

lemma normP_nonneg {p : ℕ} (f : (ZMod p)[X]) : 0 ≤ normP p f := by
  unfold normP; positivity

lemma normP_one {p : ℕ} : normP p 1 = 1 := by
  simp [normP]

lemma normP_mul {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    normP p (f * g) = normP p f * normP p g := by
  simp only [normP, natDegree_mul hf hg, pow_add]

lemma normP_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → (ZMod p)[X])
    (hf : ∀ i ∈ s, f i ≠ 0) :
    normP p (∏ i ∈ s, f i) = ∏ i ∈ s, normP p (f i) := by
  induction s using 𝔿 with
  | empty => simp [normP_one]
  | cons a s ha ih =>
    rw [𝔒, 𝔒, normP_mul (hf a (Finset.mem_cons_self a s))]
    · rw [ih (fun i hi => hf i (Ċ hi))]
    · exact 𝓿.mpr (fun i hi => hf i (Ċ hi))

lemma two_le_normP_of_pos_deg {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (hd : 1 ≤ f.natDegree) :
    (2 : ℝ) ≤ normP p f := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
    _ ≤ (p : ℝ) ^ 1 := by gcongr
    _ ≤ (p : ℝ) ^ f.natDegree := pow_le_pow_right₀ (by linarith) hd

noncomputable def IrredPoly (p d : ℕ) : Finset (ZMod p)[X] :=
  (MonicPoly p d).filter Irreducible

noncomputable def IrredLeAll (p m : ℕ) : Finset (ZMod p)[X] :=
  (𝒵 1 m).biUnion (IrredPoly p)

noncomputable def IrredLe (p m : ℕ) : Finset (ZMod p)[X] :=
  (IrredLeAll p m).filter (fun f => f.coeff 0 ≠ 0)

lemma mem_IrredPoly {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ IrredPoly p d ↔ f.Monic ∧ f.natDegree = d ∧ Irreducible f := by
  simp [IrredPoly, mem_MonicPoly, and_assoc]

lemma mem_IrredLeAll {p m : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ IrredLeAll p m ↔ f.Monic ∧ 1 ≤ f.natDegree ∧ f.natDegree ≤ m ∧ Irreducible f := by
  simp only [IrredLeAll, 𝓠, 𝓂, mem_IrredPoly]
  constructor
  · rintro ⟨d, ⟨h1, h2⟩, hm, rfl, hi⟩; exact ⟨hm, h1, h2, hi⟩
  · rintro ⟨hm, h1, h2, hi⟩; exact ⟨f.natDegree, ⟨h1, h2⟩, hm, rfl, hi⟩

lemma mem_IrredLe {p m : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ IrredLe p m ↔ f.Monic ∧ 1 ≤ f.natDegree ∧ f.natDegree ≤ m ∧ Irreducible f ∧ f.coeff 0 ≠ 0 := by
  simp [IrredLe, mem_IrredLeAll, and_assoc]

lemma irred_ne_X_iff_coeff_zero_ne {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hm : f.Monic) (hi : Irreducible f) : f ≠ X ↔ f.coeff 0 ≠ 0 := by
  constructor
  · intro hne h0
    have hdvd : X ∣ f := Ā.mpr h0
    have hassoc : Associated f X := (hi.dvd_iff.mp hdvd).resolve_left Ň
    exact hne (𝔍 hm monic_X hassoc)
  · intro h0 hEq
    subst hEq; simp at h0

lemma card_IrredPoly_mul_le (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    d * (IrredPoly p d).card ≤ p ^ d := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hne : (X ^ p ^ d - X : (ZMod p)[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) (ħ.mp hd) hp
  have hdvd_each : ∀ f ∈ IrredPoly p d, f ∣ (X ^ p ^ d - X : (ZMod p)[X]) := by
    intro f hf
    rcases mem_IrredPoly.mp hf with ⟨_, hdeg, hi⟩
    have h1 := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)
    have hcard : Nat.card (ZMod p) = p := by simp [Ĭ]
    rw [hcard] at h1
    exact h1.mp (hdeg ▸ dvd_refl d)
  have hcop : Set.Pairwise (IrredPoly p d : Set (ZMod p)[X]) IsCoprime := by
    intro f hf g hg hne'
    rcases mem_IrredPoly.mp hf with ⟨hmf, _, hif⟩
    rcases mem_IrredPoly.mp hg with ⟨hmg, _, hig⟩
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hif).coprime_iff_not_dvd.mpr fun hdvd =>
      hne' (𝔍 hmf hmg
        ((hig.dvd_iff.mp hdvd).resolve_left hif.not_isUnit).symm)
  have hprod_dvd : (∏ f ∈ IrredPoly p d, f) ∣ (X ^ p ^ d - X : (ZMod p)[X]) := 𝖚 hcop hdvd_each
  have hdeg_le := 𝒷 hprod_dvd hne
  have hdeg_rhs : (X ^ p ^ d - X : (ZMod p)[X]).natDegree = p ^ d :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq (ZMod p) (ħ.mp hd) hp
  have hdeg_lhs : (∏ f ∈ IrredPoly p d, f).natDegree = d * (IrredPoly p d).card := by
    rw [𝔅 _ _ (fun f hf => (mem_IrredPoly.mp hf).1.ne_zero)]
    calc ∑ f ∈ IrredPoly p d, f.natDegree
        = ∑ _f ∈ IrredPoly p d, d := 𝒠 rfl (fun f hf => (mem_IrredPoly.mp hf).2.1)
      _ = (IrredPoly p d).card * d := by simp
      _ = d * (IrredPoly p d).card := mul_comm _ _
  omega

lemma card_IrredPoly_le (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    ((IrredPoly p d).card : ℝ) ≤ (p : ℝ) ^ d / (d : ℝ) := by
  have hdpos : (0 : ℝ) < d := 𝒾.mpr hd
  rw [le_div_iff₀ hdpos, mul_comm]
  exact_mod_cast card_IrredPoly_mul_le p d hd

lemma sum_inv_normP_IrredPoly_le (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    ∑ I ∈ IrredPoly p d, 1 / normP p I ≤ 1 / (d : ℝ) := by
  have h1 : ∑ I ∈ IrredPoly p d, 1 / normP p I = ((IrredPoly p d).card : ℝ) / (p : ℝ) ^ d := by
    rw [div_eq_mul_inv, ← nsmul_eq_mul, ← 𝒼]
    apply 𝒠 rfl
    intro I hI
    rw [one_div, normP, (mem_IrredPoly.mp hI).2.1]
  rw [h1]
  have hpd : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (𝒾.mpr (Fact.out : p.Prime).pos) d
  rw [div_le_iff₀ hpd, one_div_mul_eq_div]
  exact card_IrredPoly_le p d hd

lemma harmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ 𝒵 1 m, (1 : ℝ) / d ≤ 1 + 𝒝 m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := 𝓁.mpr hk
      have hsplit : 𝒵 1 (k + 1) = insert (k + 1) (𝒵 1 k) := by
        ext x; simp only [𝓂, 𝓎]; omega
      rw [hsplit, 𝔁 (by simp)]
      have hih := ih hk1
      have hkpos : (0 : ℝ) < k := 𝒾.mpr hk1
      have hk1pos : (0 : ℝ) < (k + 1 : ℕ) := 𝒾.mpr (Ę k)
      have hlog : (1 : ℝ) / (k + 1 : ℕ) ≤ 𝒝 (k + 1 : ℕ) - 𝒝 k := by
        rw [← ŀ hk1pos.ne' hkpos.ne']
        have hstep : (1 : ℝ) - (k : ℝ) / (k + 1 : ℕ) = 1 / (k + 1 : ℕ) := by
          push_cast; field_simp; ring
        have hle := 𝓚 (div_pos hkpos hk1pos)
        have hneg : -𝒝 ((k : ℝ) / (k + 1 : ℕ)) = 𝒝 ((k + 1 : ℕ) / (k : ℝ)) := by
          rw [← Đ, inv_div]
        linarith
      linarith

lemma sum_inv_normP_IrredLe_le (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    ∑ I ∈ IrredLe p m, 1 / normP p I ≤ 1 + 𝒝 m := by
  have hsub : IrredLe p m ⊆ IrredLeAll p m := 𝓦 _ _
  calc ∑ I ∈ IrredLe p m, 1 / normP p I
      ≤ ∑ I ∈ IrredLeAll p m, 1 / normP p I := 𝒭 hsub (fun I _ _ => div_nonneg zero_le_one (normP_nonneg I))
    _ = ∑ d ∈ 𝒵 1 m, ∑ I ∈ IrredPoly p d, 1 / normP p I := by
        rw [IrredLeAll, 𝓽]
        intro d₁ _ d₂ _ hne
        change Disjoint (IrredPoly p d₁) (IrredPoly p d₂)
        rw [𝓖]
        intro f hf₁ hf₂
        exact hne ((mem_IrredPoly.mp hf₁).2.1.symm.trans (mem_IrredPoly.mp hf₂).2.1)
    _ ≤ ∑ d ∈ 𝒵 1 m, (1 : ℝ) / d := 𝒥 (fun d hd => sum_inv_normP_IrredPoly_le p d (𝓂.mp hd).1)
    _ ≤ 1 + 𝒝 m := harmonic_le_one_add_log m hm

lemma sum_inv_normP_sq_IrredLe_le (p m : ℕ) [Fact p.Prime] :
    ∑ I ∈ IrredLe p m, 1 / (normP p I) ^ 2 ≤ 1 := by
  have hsub : IrredLe p m ⊆ IrredLeAll p m := 𝓦 _ _
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  calc ∑ I ∈ IrredLe p m, 1 / (normP p I) ^ 2
      ≤ ∑ I ∈ IrredLeAll p m, 1 / (normP p I) ^ 2 := 𝒭 hsub (fun I _ _ => by positivity)
    _ = ∑ d ∈ 𝒵 1 m, ∑ I ∈ IrredPoly p d, 1 / (normP p I) ^ 2 := by
        rw [IrredLeAll, 𝓽]
        intro d₁ _ d₂ _ hne
        change Disjoint (IrredPoly p d₁) (IrredPoly p d₂)
        rw [𝓖]
        intro f hf₁ hf₂
        exact hne ((mem_IrredPoly.mp hf₁).2.1.symm.trans (mem_IrredPoly.mp hf₂).2.1)
    _ ≤ ∑ d ∈ 𝒵 1 m, (1 / 2 : ℝ) ^ d := by
        apply 𝒥
        intro d hd
        have hd1 : 1 ≤ d := (𝓂.mp hd).1
        have hpd : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (by linarith) d
        have h1 : ∑ I ∈ IrredPoly p d, 1 / (normP p I) ^ 2 =
            ((IrredPoly p d).card : ℝ) / ((p : ℝ) ^ d) ^ 2 := by
          rw [div_eq_mul_inv, ← nsmul_eq_mul, ← 𝒼]
          apply 𝒠 rfl
          intro I hI
          rw [one_div, normP, (mem_IrredPoly.mp hI).2.1]
        rw [h1]
        have hc := card_IrredPoly_le p d hd1
        have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        calc ((IrredPoly p d).card : ℝ) / ((p : ℝ) ^ d) ^ 2
            ≤ ((p : ℝ) ^ d / (d : ℝ)) / ((p : ℝ) ^ d) ^ 2 := by gcongr
          _ = 1 / ((d : ℝ) * (p : ℝ) ^ d) := by field_simp
          _ ≤ 1 / (1 * (2 : ℝ) ^ d) := by gcongr
          _ = (1 / 2 : ℝ) ^ d := by rw [one_mul, one_div_pow]
    _ ≤ 1 := by
        have hgeom : ∀ k : ℕ, ∑ d ∈ 𝒵 1 k, (1 / 2 : ℝ) ^ d = 1 - (1 / 2 : ℝ) ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hsp : 𝒵 1 (k + 1) = insert (k + 1) (𝒵 1 k) := by
              ext x; simp only [𝓂, 𝓎]; omega
            rw [hsp, 𝔁 (by simp), ih]
            ring
        rw [hgeom m]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]

lemma monic_of_mem_normalizedFactors {p : ℕ} [Fact p.Prime] {f I : (ZMod p)[X]}
    (hI : I ∈ UniqueFactorizationMonoid.normalizedFactors f) : I.Monic := by
  have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor I hI
  have hne := (UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI).ne_zero
  exact (ň hne).mp hnorm

lemma normalizedFactors_prod_of_monic {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (hf : f.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors f).prod = f := by
  rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]

noncomputable def omegaP {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card

noncomputable def tauP {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : ℕ :=
  ∏ I ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
    ((UniqueFactorizationMonoid.normalizedFactors f).count I + 1)

noncomputable def smoothPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) : (ZMod p)[X] :=
  ((UniqueFactorizationMonoid.normalizedFactors f).filter
    (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)).prod

noncomputable def roughPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) : (ZMod p)[X] :=
  ((UniqueFactorizationMonoid.normalizedFactors f).filter
    (fun I => ¬(I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m))).prod

def IsSmooth {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) : Prop :=
  f.Monic ∧ ∀ I ∈ UniqueFactorizationMonoid.normalizedFactors f, I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m

def IsRough {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) : Prop :=
  f.Monic ∧ ∀ I ∈ UniqueFactorizationMonoid.normalizedFactors f, ¬(I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)

lemma smoothPart_monic {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    (smoothPart m f).Monic := by
  unfold smoothPart
  have h := monic_multiset_prod_of_monic
    ((UniqueFactorizationMonoid.normalizedFactors f).filter (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m))
    id (fun I hI => monic_of_mem_normalizedFactors (𝔣 hI))
  simpa using h

lemma roughPart_monic {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    (roughPart m f).Monic := by
  unfold roughPart
  have h := monic_multiset_prod_of_monic
    ((UniqueFactorizationMonoid.normalizedFactors f).filter (fun I => ¬(I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)))
    id (fun I hI => monic_of_mem_normalizedFactors (𝔣 hI))
  simpa using h

lemma smoothPart_mul_roughPart {p : ℕ} [Fact p.Prime] (m : ℕ) {f : (ZMod p)[X]} (hf : f.Monic) :
    smoothPart m f * roughPart m f = f := by
  unfold smoothPart roughPart
  rw [← 𝔴, Multiset.filter_add_not, normalizedFactors_prod_of_monic hf]

lemma normalizedFactors_of_monic_prod {p : ℕ} [Fact p.Prime] (s : Multiset (ZMod p)[X])
    (hs : ∀ I ∈ s, I.Monic ∧ Irreducible I) :
    UniqueFactorizationMonoid.normalizedFactors s.prod = s := by
  rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq s (fun I hI => (hs I hI).2)]
  conv_rhs => rw [← Multiset.map_id s]
  exact Multiset.map_congr rfl (fun I hI => (hs I hI).1.normalize_eq_self)

lemma normalizedFactors_smoothPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    UniqueFactorizationMonoid.normalizedFactors (smoothPart m f) =
      (UniqueFactorizationMonoid.normalizedFactors f).filter
        (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m) := by
  apply normalizedFactors_of_monic_prod
  intro I hI
  have hI' := 𝔣 hI
  exact ⟨monic_of_mem_normalizedFactors hI',
    UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI'⟩

lemma normalizedFactors_roughPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    UniqueFactorizationMonoid.normalizedFactors (roughPart m f) =
      (UniqueFactorizationMonoid.normalizedFactors f).filter
        (fun I => ¬(I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)) := by
  apply normalizedFactors_of_monic_prod
  intro I hI
  have hI' := 𝔣 hI
  exact ⟨monic_of_mem_normalizedFactors hI',
    UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI'⟩

lemma isSmooth_smoothPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    IsSmooth m (smoothPart m f) := by
  refine ⟨smoothPart_monic m f, fun I hI => ?_⟩
  rw [normalizedFactors_smoothPart] at hI
  exact (𝓔.mp hI).2

lemma isRough_roughPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    IsRough m (roughPart m f) := by
  refine ⟨roughPart_monic m f, fun I hI => ?_⟩
  rw [normalizedFactors_roughPart] at hI
  exact (𝓔.mp hI).2

lemma coeff_zero_ne_of_isSmooth {p : ℕ} [Fact p.Prime] {m : ℕ} {f : (ZMod p)[X]}
    (hf : IsSmooth m f) : f.coeff 0 ≠ 0 := by
  rw [← normalizedFactors_prod_of_monic hf.1]
  have hprod : ((UniqueFactorizationMonoid.normalizedFactors f).prod).coeff 0 =
      ((UniqueFactorizationMonoid.normalizedFactors f).map (fun I => I.coeff 0)).prod := by
    induction (UniqueFactorizationMonoid.normalizedFactors f) using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [𝓊, ih]
  rw [hprod]
  exact Multiset.prod_ne_zero (fun h0 => by
    rcases Multiset.mem_map.mp h0 with ⟨I, hI, hI0⟩
    exact (hf.2 I hI).1 hI0)

lemma isRough_iff_not_dvd_IrredLe {p : ℕ} [Fact p.Prime] {m : ℕ} {f : (ZMod p)[X]} (hf : f.Monic) :
    IsRough m f ↔ ∀ I ∈ IrredLe p m, ¬ (I ∣ f) := by
  constructor
  · intro hr I hI hdvd
    rcases mem_IrredLe.mp hI with ⟨hmI, _, hle, hiI, hc0⟩
    have hmem : I ∈ UniqueFactorizationMonoid.normalizedFactors f := by
      have hnorm : normalize I = I := hmI.normalize_eq_self
      rw [← hnorm]
      have hle' := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        hiI.ne_zero hf.ne_zero).mp hdvd
      have hself : normalize I ∈ UniqueFactorizationMonoid.normalizedFactors I := by
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hiI]; simp
      exact Multiset.mem_of_le hle' hself
    exact hr.2 I hmem ⟨hc0, hle⟩
  · intro hnot
    refine ⟨hf, fun I hI ⟨hc0, hle⟩ => ?_⟩
    have hmI := monic_of_mem_normalizedFactors hI
    have hiI := UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI
    have hd1 : 1 ≤ I.natDegree := 𝓁.mpr fun h0 => by
      have hunit : IsUnit I := by
        rw [𝔌]
        exact (𝓢 hiI.ne_zero).trans (by simp [h0])
      exact hiI.not_isUnit hunit
    exact hnot I (mem_IrredLe.mpr ⟨hmI, hd1, hle, hiI, hc0⟩)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hI)

lemma normalizedFactors_mul_of_monic {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) :
    UniqueFactorizationMonoid.normalizedFactors (f * g) =
      UniqueFactorizationMonoid.normalizedFactors f +
      UniqueFactorizationMonoid.normalizedFactors g :=
  UniqueFactorizationMonoid.normalizedFactors_mul hf.ne_zero hg.ne_zero

lemma smoothPart_eq_self_of_isSmooth {p : ℕ} [Fact p.Prime] {m : ℕ} {f : (ZMod p)[X]}
    (hf : IsSmooth m f) : smoothPart m f = f := by
  unfold smoothPart
  rw [𝖞.mpr hf.2, normalizedFactors_prod_of_monic hf.1]

lemma roughPart_eq_self_of_isRough {p : ℕ} [Fact p.Prime] {m : ℕ} {f : (ZMod p)[X]}
    (hf : IsRough m f) : roughPart m f = f := by
  unfold roughPart
  rw [𝖞.mpr hf.2, normalizedFactors_prod_of_monic hf.1]

lemma smoothPart_dvd_smoothPart {p : ℕ} [Fact p.Prime] {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (f : (ZMod p)[X]) : smoothPart m₁ f ∣ smoothPart m₂ f := by
  unfold smoothPart
  apply 𝕃
  rw [𝓷]
  intro I
  by_cases h1 : I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m₁
  · have h2 : I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m₂ := ⟨h1.1, le_trans h1.2 hm⟩
    simp [h1, h2]
  · simp [h1]

lemma omegaP_mul_le {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]} (hf : f.Monic) (hg : g.Monic) :
    omegaP (f * g) ≤ omegaP f + omegaP g := by
  unfold omegaP
  rw [normalizedFactors_mul_of_monic hf hg, 𝕨]
  exact ĕ _ _

noncomputable def monicDivisors {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : Finset (ZMod p)[X] :=
  (MonicPolyLe p f.natDegree).filter (fun d => d ∣ f)

lemma mem_monicDivisors {p : ℕ} [Fact p.Prime] {f d : (ZMod p)[X]} (hf : f.Monic) :
    d ∈ monicDivisors f ↔ d.Monic ∧ d ∣ f := by
  simp only [monicDivisors, 𝒜, mem_MonicPolyLe]
  constructor
  · rintro ⟨⟨hm, _⟩, hdvd⟩; exact ⟨hm, hdvd⟩
  · rintro ⟨hm, hdvd⟩; exact ⟨⟨hm, 𝒷 hdvd hf.ne_zero⟩, hdvd⟩

lemma card_monicDivisors_eq_tauP {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (hf : f.Monic) :
    (monicDivisors f).card = tauP f := by
  set sf := UniqueFactorizationMonoid.normalizedFactors f
  set S := sf.toFinset
  let box : Finset ((I : S) → ℕ) := 𝒢 (fun I : S => 𝒦 (sf.count I.1 + 1))
  have hcard_box : box.card = tauP f := by
    rw [𝓸]
    simp only [𝕞, tauP]
    exact 𝔦 S (fun I => sf.count I + 1)
  have hnf_exp : ∀ e : (I : S) → ℕ,
      UniqueFactorizationMonoid.normalizedFactors (∏ I : S, I.1 ^ (e I)) =
        ∑ I : S, 𝒽 (e I) I.1 := by
    intro e
    have h1 : ∏ I : S, I.1 ^ (e I) = (∑ I : S, 𝒽 (e I) I.1).prod := by
      rw [𝔈]; exact 𝒰 rfl (fun I _ => by simp)
    rw [h1]
    apply normalizedFactors_of_monic_prod
    intro J hJ
    rcases 𝔤.mp hJ with ⟨I, _, hJI⟩
    rw [𝔊 hJI]
    have hI := 𝒹.mp I.2
    exact ⟨monic_of_mem_normalizedFactors hI,
      UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hI⟩
  rw [← hcard_box]
  symm
  refine 𝕫 (fun (e : (I : S) → ℕ) _ => ∏ I : S, I.1 ^ (e I)) ?_ ?_ ?_
  · intro e he
    rw [mem_monicDivisors hf]
    have hmon : (∏ I : S, I.1 ^ (e I)).Monic :=
      monic_prod_of_monic _ _ (fun I _ => (monic_of_mem_normalizedFactors (𝒹.mp I.2)).pow _)
    refine ⟨hmon, ?_⟩
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hmon.ne_zero hf.ne_zero]
    rw [hnf_exp e, 𝓷]
    intro J
    rw [𝓶]
    by_cases hJ : J ∈ S
    · rw [𝒶 ⟨J, hJ⟩]
      · simp only [𝖄]
        have := (𝒣.mp he) ⟨J, hJ⟩
        exact 𝓴.mp (𝒸.mp this)
      · intro I _ hne
        rw [𝒴, if_neg (fun h => hne (Subtype.ext h))]
      · intro h; exact absurd (𝒡 _) h
    · have h0 : ∑ I : S, 𝕐 J (𝒽 (e I) I.1) = 0 := by
        apply 𝓧
        intro I _
        rw [𝒴, if_neg (fun (h : I.1 = J) => hJ (h ▸ I.2))]
      rw [h0]; exact 𝕢 _
  · intro e₁ _ e₂ _ hEq
    have hms := congr_arg UniqueFactorizationMonoid.normalizedFactors hEq
    rw [hnf_exp e₁, hnf_exp e₂] at hms
    funext I
    have hc := congr_arg (𝕐 I.1) hms
    simp only [𝓶] at hc
    rw [𝒶 I (fun J _ hne => by rw [𝒴, if_neg (fun h => hne (Subtype.ext h))]) (fun h => absurd (𝒡 _) h), 𝒶 I (fun J _ hne => by rw [𝒴, if_neg (fun h => hne (Subtype.ext h))]) (fun h => absurd (𝒡 _) h)] at hc
    simpa using hc
  · intro d hd
    rcases (mem_monicDivisors hf).mp hd with ⟨hmd, hdvd⟩
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hmd.ne_zero hf.ne_zero).mp hdvd
    refine ⟨fun I => (UniqueFactorizationMonoid.normalizedFactors d).count I.1, ?_, ?_⟩
    · rw [𝒣]
      intro I
      exact 𝒸.mpr (𝓴.mpr (𝓷.mp hle I.1))
    · have h1 : ∏ I : S, I.1 ^ ((UniqueFactorizationMonoid.normalizedFactors d).count I.1) =
          (∑ I : S, 𝒽 ((UniqueFactorizationMonoid.normalizedFactors d).count I.1) I.1).prod := by
        rw [𝔈]; exact 𝒰 rfl (fun I _ => by simp)
      rw [h1]
      have hms : ∑ I : S, 𝒽 ((UniqueFactorizationMonoid.normalizedFactors d).count I.1) I.1 =
          UniqueFactorizationMonoid.normalizedFactors d := by
        ext J
        rw [𝓶]
        by_cases hJ : J ∈ S
        · rw [𝒶 ⟨J, hJ⟩]
          · simp
          · intro I _ hne
            rw [𝒴, if_neg (fun h => hne (Subtype.ext h))]
          · intro h; exact absurd (𝒡 _) h
        · have h0 : (UniqueFactorizationMonoid.normalizedFactors d).count J = 0 := ě ((𝓷.mp hle J).trans
              (le_of_eq (𝔏.mpr (by simpa [S] using hJ))))
          rw [h0]
          apply 𝓧
          intro I _
          rw [𝒴, if_neg (fun (h : I.1 = J) => hJ (h ▸ I.2))]
      rw [hms, normalizedFactors_prod_of_monic hmd]

def p4 : Fin 4 → ℕ := ![2, 3, 5, 7]

instance p4_prime (i : Fin 4) : Fact (p4 i).Prime := by
  fin_cases i <;> exact ⟨by decide⟩

noncomputable def sampleSpace (M n : ℕ) : Finset (Fin n → Fin (M + 1)) :=
  𝒤.filter fun a => (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0

lemma monicPoly_coeff_zero {M n : ℕ} (hn : 1 ≤ n) (a : Fin n → Fin (M + 1)) :
    (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 = ((a ⟨0, hn⟩ : ℕ) : ℤ) := by
  unfold Green93.monicPoly
  rw [coeff_add, coeff_X_pow, if_neg (Nat.ne_of_lt hn), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [𝒶 ⟨0, hn⟩]
  · simp
  · intro b _ hb
    have : (0 : ℕ) ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (𝒡 _) h

lemma card_sampleSpace {M n : ℕ} (hn : 1 ≤ n) :
    (sampleSpace M n).card = M * (M + 1) ^ (n - 1) := by
  have h1 : sampleSpace M n =
      𝒤.filter (fun a : Fin n → Fin (M + 1) => (a ⟨0, hn⟩ : ℕ) ≠ 0) := by
    ext a
    simp [sampleSpace, monicPoly_coeff_zero hn]
  rw [h1]
  have hpi : (𝒤.filter (fun a : Fin n → Fin (M + 1) => (a ⟨0, hn⟩ : ℕ) ≠ 0)) = 𝒢 (fun j : Fin n =>
        if j = ⟨0, hn⟩ then 𝒤.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0)
        else 𝒤) := by
    ext a
    simp only [𝒜, 𝒡, true_and, 𝒣]
    constructor
    · intro ha j
      split_ifs with hj
      · subst hj; exact 𝒜.mpr ⟨𝒡 _, ha⟩
      · exact 𝒡 _
    · intro h
      have h0 := h ⟨0, hn⟩
      rw [if_pos rfl] at h0
      exact (𝒜.mp h0).2
  rw [hpi, 𝓸]
  have hrewrite : (∏ j : Fin n,
      (if j = ⟨0, hn⟩ then 𝒤.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0) else 𝒤).card) =
      ∏ j : Fin n,
        if j = ⟨0, hn⟩ then (𝒤.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0)).card
        else (𝒤 : Finset (Fin (M + 1))).card := by
    apply 𝒰 rfl; intro j _; split_ifs <;> rfl
  rw [hrewrite, 𝕪, 𝓑, 𝓑]
  have hcard_eq : (𝒤.filter (fun x : Fin n => x = ⟨0, hn⟩)).card = 1 := by
    have : 𝒤.filter (fun x : Fin n => x = ⟨0, hn⟩) = {⟨0, hn⟩} := by ext x; simp only [𝒜, 𝒡, true_and, 𝓲]
    rw [this]; simp
  rw [hcard_eq, pow_one, 𝓅, 𝓈]
  have hcard0 : (𝒤.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0)).card = M := by
    have : (𝒤.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0)) =
        𝒤.erase (0 : Fin (M + 1)) := by
      ext x; simp only [𝒜, 𝒡, true_and, 𝓗, and_true, ne_eq, Fin.ext_iff, Fin.val_zero]
    rw [this, 𝓡 (𝒡 _), 𝓅, 𝓈]
    omega
  have hcard1 : (𝒤.filter (fun x : Fin n => x ≠ ⟨0, hn⟩)).card = n - 1 := by
    have : (𝒤.filter (fun x : Fin n => x ≠ ⟨0, hn⟩)) =
        𝒤.erase ⟨0, hn⟩ := by
      ext x; simp
    rw [this, 𝓡 (𝒡 _), 𝓅, 𝓈]
  rw [hcard0, hcard1]

noncomputable def prob (M n : ℕ) (P : (Fin n → Fin (M + 1)) → Prop) : ℝ :=
  (((sampleSpace M n).filter P).card : ℝ) / ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ)

lemma prob_mono (M n : ℕ) {P Q : (Fin n → Fin (M + 1)) → Prop}
    (h : ∀ a ∈ sampleSpace M n, P a → Q a) : prob M n P ≤ prob M n Q := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (𝒨 _)
  exact_mod_cast 𝓣 (fun a ha =>
    𝒜.mpr ⟨(𝒜.mp ha).1, h a (𝒜.mp ha).1 (𝒜.mp ha).2⟩)

lemma prob_union_le (M n : ℕ) (P Q : (Fin n → Fin (M + 1)) → Prop) :
    prob M n (fun a => P a ∨ Q a) ≤ prob M n P + prob M n Q := by
  unfold prob
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (𝒨 _)
  rw [← 𝕰]
  apply (ģ (α := ℝ)).mpr
  refine (𝓣 ?_).trans (ĕ _ _)
  intro a ha
  simp only [𝒜, 𝕥] at ha ⊢
  rcases ha.2 with hp | hq
  · left; exact ⟨ha.1, hp⟩
  · right; exact ⟨ha.1, hq⟩

lemma prob_bUnion_le {ι : Type*} (M n : ℕ) (s : Finset ι)
    (P : ι → (Fin n → Fin (M + 1)) → Prop) :
    prob M n (fun a => ∃ i ∈ s, P i a) ≤ ∑ i ∈ s, prob M n (P i) := by
  unfold prob
  rw [← 𝔔]
  apply div_le_div_of_nonneg_right _ (𝒨 _)
  rw [← ł]
  apply (ģ (α := ℝ)).mpr
  refine (𝓣 ?_).trans Finset.card_biUnion_le
  intro a ha
  simp only [𝒜, 𝓠] at ha ⊢
  rcases ha.2 with ⟨i, hi, hP⟩
  exact ⟨i, hi, ha.1, hP⟩

noncomputable def A_mod (p : ℕ) {M n : ℕ} (a : Fin n → Fin (M + 1)) : (ZMod p)[X] :=
  (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod p))

lemma monicPoly_monic {M n : ℕ} (a : Fin n → Fin (M + 1)) :
    (Green93.monicPoly fun j => (a j : ℕ)).Monic := by
  unfold Green93.monicPoly
  have hdeg : (∑ j : Fin n, C ((a j : ℕ) : ℤ) * X ^ (j : ℕ)).degree < (X ^ n : ℤ[X]).degree := by
    rw [𝔗]
    apply lt_of_le_of_lt (𝖎 _ _)
    exact (Ĥ (WithBot.bot_lt_coe n)).mpr fun j _ =>
      calc (C ((a j : ℕ) : ℤ) * X ^ (j : ℕ)).degree
          ≤ (C ((a j : ℕ) : ℤ)).degree + (X ^ (j : ℕ)).degree := 𝖐 _ _
        _ ≤ 0 + (j : ℕ) := by
            gcongr
            · exact 𝖙
            · rw [𝔗]
        _ = (j : ℕ) := zero_add _
        _ < n := WithBot.coe_lt_coe.mpr j.isLt
  exact (monic_X_pow n).add_of_left hdeg

lemma A_mod_monic (p : ℕ) [Fact p.Prime] {M n : ℕ} (a : Fin n → Fin (M + 1)) :
    (A_mod p a).Monic :=
  (monicPoly_monic a).map (𝒬 (ZMod p))

lemma A_mod_coeff_lt (p : ℕ) {M n : ℕ} (a : Fin n → Fin (M + 1)) {k : ℕ} (hk : k < n) :
    (A_mod p a).coeff k = ((a ⟨k, hk⟩ : ℕ) : ZMod p) := by
  unfold A_mod Green93.monicPoly
  rw [Polynomial.coeff_map, coeff_add, coeff_X_pow, if_neg (ne_of_lt hk), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [𝒶 ⟨k, hk⟩]
  · simp
  · intro b _ hb
    have : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (𝒡 _) h

lemma A_mod_natDegree (p : ℕ) [Fact p.Prime] {M n : ℕ} (a : Fin n → Fin (M + 1)) :
    (A_mod p a).natDegree = n := by
  rw [A_mod, (monicPoly_monic a).natDegree_map]
  unfold Green93.monicPoly
  have hdeg : (∑ j : Fin n, C ((a j : ℕ) : ℤ) * X ^ (j : ℕ)).degree < (X ^ n : ℤ[X]).degree := by
    rw [𝔗]
    apply lt_of_le_of_lt (𝖎 _ _)
    exact (Ĥ (WithBot.bot_lt_coe n)).mpr fun j _ =>
      calc (C ((a j : ℕ) : ℤ) * X ^ (j : ℕ)).degree
          ≤ (C ((a j : ℕ) : ℤ)).degree + (X ^ (j : ℕ)).degree := 𝖐 _ _
        _ ≤ 0 + (j : ℕ) := by
            gcongr
            · exact 𝖙
            · rw [𝔗]
        _ = (j : ℕ) := zero_add _
        _ < n := WithBot.coe_lt_coe.mpr j.isLt
  rw [𝕚 hdeg, 𝔑]

lemma prob_X_pow_dvd_le {M n p ν : ℕ} [Fact p.Prime] (hM : 1 ≤ M) (hn : 1 ≤ n) (hν : 1 ≤ ν) :
    prob M n (fun a => (X : (ZMod p)[X]) ^ ν ∣ A_mod p a) ≤ (2 / 3 : ℝ) ^ (ν - 1) := by
  by_cases hνn : n < ν
  · have hemp : (sampleSpace M n).filter (fun a => (X : (ZMod p)[X]) ^ ν ∣ A_mod p a) = ∅ := by
      rw [𝔧]
      intro a _ hdvd
      have hle := 𝒷 hdvd (A_mod_monic p a).ne_zero
      rw [𝔑, A_mod_natDegree] at hle
      omega
    unfold prob
    rw [hemp, Finset.card_empty, 𝔛, zero_div]
    positivity
  · have hνn' : ν ≤ n := not_lt.mp hνn
    have hdiv_iff : ∀ a : Fin n → Fin (M + 1),
        ((X : (ZMod p)[X]) ^ ν ∣ A_mod p a) ↔ ∀ j : Fin n, (j : ℕ) < ν → p ∣ (a j : ℕ) := by
      intro a
      rw [Polynomial.X_pow_dvd_iff]
      constructor
      · intro h j hj
        have h0 := h (j : ℕ) hj
        rw [A_mod_coeff_lt p a j.isLt] at h0
        exact (Ć (a j : ℕ) p).mp h0
      · intro h k hk
        have hkn : k < n := lt_of_lt_of_le hk hνn'
        rw [A_mod_coeff_lt p a hkn]
        exact (Ć _ p).mpr (h ⟨k, hkn⟩ hk)
    have hfilt : (sampleSpace M n).filter (fun a => (X : (ZMod p)[X]) ^ ν ∣ A_mod p a) = 𝒢 (fun j : Fin n =>
          if (j : ℕ) = 0 then 𝒤.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0 ∧ p ∣ (x : ℕ))
          else if (j : ℕ) < ν then 𝒤.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))
          else 𝒤) := by
      ext a
      simp only [𝒜, sampleSpace, 𝒡, true_and,
        monicPoly_coeff_zero hn, hdiv_iff, 𝒣]
      constructor
      · rintro ⟨ha0, hdiv⟩ j
        have ha0' : (a ⟨0, hn⟩ : ℕ) ≠ 0 := by exact_mod_cast ha0
        split_ifs with hj0 hjν
        · have hj' : j = ⟨0, hn⟩ := Fin.ext hj0
          subst hj'
          exact 𝒜.mpr ⟨𝒡 _, ha0', hdiv ⟨0, hn⟩ (by omega)⟩
        · exact 𝒜.mpr ⟨𝒡 _, hdiv j hjν⟩
        · exact 𝒡 _
      · intro h
        refine ⟨?_, ?_⟩
        · have h0 := h ⟨0, hn⟩
          rw [if_pos rfl] at h0
          exact_mod_cast (𝒜.mp h0).2.1
        · intro j hj
          have hj_mem := h j
          by_cases hj0 : (j : ℕ) = 0
          · rw [if_pos hj0] at hj_mem
            exact (𝒜.mp hj_mem).2.2
          · rw [if_neg hj0, if_pos hj] at hj_mem
            exact (𝒜.mp hj_mem).2
    have hcard_mult : (𝒤.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).card ≤
        M / p + 1 := by
      have hmap : (𝒤.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).card ≤
          ((𝒦 (M / p + 1)).image (fun k => k * p)).card := by
        have hsub : (𝒤.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).image (fun x : Fin (M + 1) => (x : ℕ)) ⊆
            (𝒦 (M / p + 1)).image (fun k => k * p) := by
          intro y hy
          rcases 𝒳.mp hy with ⟨x, hx, rfl⟩
          rcases (𝒜.mp hx).2 with ⟨k, hk⟩
          refine 𝒳.mpr ⟨k, 𝒸.mpr ?_, by rw [mul_comm]; exact hk.symm⟩
          have hp0 : 0 < p := (Fact.out : p.Prime).pos
          have hxle : (x : ℕ) ≤ M := 𝓴.mp x.isLt
          have hkp : k * p ≤ M := by rw [mul_comm]; linarith
          exact 𝓴.mpr ((Nat.le_div_iff_mul_le hp0).mpr hkp)
        calc (𝒤.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).card
            = ((𝒤.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).image (fun x : Fin (M + 1) => (x : ℕ))).card :=
              (𝓵 _ Fin.val_injective).symm
          _ ≤ ((𝒦 (M / p + 1)).image (fun k => k * p)).card := 𝓣 hsub
      exact hmap.trans (Finset.card_image_le.trans (by simp))
    have hratio : ((M / p + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 2 / 3 := by
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hdiv2 : M / p ≤ M / 2 := Nat.div_le_div_left hp2 (by norm_num)
      have h3 : (M / p + 1) * 3 ≤ 2 * (M + 1) := by omega
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast h3
    have hcard0_le : (𝒤.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0 ∧ p ∣ (x : ℕ))).card ≤ M := by
      have hsub : 𝒤.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0 ∧ p ∣ (x : ℕ)) ⊆
          𝒤.erase (0 : Fin (M + 1)) := by
        intro x hx
        simp only [𝒜, 𝓗, 𝒡, and_true] at hx ⊢
        intro h0; exact hx.2.1 (by simp [h0])
      calc _ ≤ (𝒤.erase (0 : Fin (M + 1))).card := 𝓣 hsub
        _ = M := by rw [𝓡 (𝒡 _), 𝓅, 𝓈]; omega
    unfold prob
    rw [hfilt, 𝓸]
    have hden : ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) =
        ∏ j : Fin n, if (j : ℕ) = 0 then (M : ℝ) else ((M + 1 : ℕ) : ℝ) := by
      rw [𝕪]
      have hc0 : (𝒤.filter (fun j : Fin n => (j : ℕ) = 0)).card = 1 := by
        have : 𝒤.filter (fun j : Fin n => (j : ℕ) = 0) = {⟨0, hn⟩} := by
          ext j; simp [Fin.ext_iff]
        rw [this]; simp
      have hc1 : (𝒤.filter (fun j : Fin n => ¬(j : ℕ) = 0)).card = n - 1 := by
        have : 𝒤.filter (fun j : Fin n => ¬(j : ℕ) = 0) = 𝒤.erase ⟨0, hn⟩ := by
          ext j; simp [Fin.ext_iff]
        rw [this, 𝓡 (𝒡 _), 𝓅, 𝓈]
      simp [𝓑, hc0, hc1]
    rw [𝕧, hden, ← 𝔎]
    have hbound : ∏ j : Fin n,
        (((if (j : ℕ) = 0 then 𝒤.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0 ∧ p ∣ (x : ℕ))
          else if (j : ℕ) < ν then 𝒤.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))
          else 𝒤).card : ℝ) /
          (if (j : ℕ) = 0 then (M : ℝ) else ((M + 1 : ℕ) : ℝ))) ≤
        ∏ j : Fin n, if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) < ν then (2 / 3 : ℝ) else 1 := by
      apply 𝓃
      · intro j _; positivity
      · intro j _
        split_ifs with hj0 hjν
        · rw [div_le_one (by positivity)]; exact_mod_cast hcard0_le
        · calc ((𝒤.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).card : ℝ) / ((M + 1 : ℕ) : ℝ)
              ≤ ((M / p + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by gcongr
            _ ≤ 2 / 3 := hratio
        · rw [𝓅, 𝓈, div_self (by positivity)]
    refine hbound.trans (le_of_eq ?_)
    have hcount : (𝒤.filter (fun j : Fin n => (j : ℕ) ≠ 0 ∧ (j : ℕ) < ν)).card = ν - 1 := by
      have himg : 𝒤.filter (fun j : Fin n => (j : ℕ) ≠ 0 ∧ (j : ℕ) < ν) =
          (𝓏 1 ν).attach.image (fun k => ⟨k.1, lt_of_lt_of_le (𝓙.mp k.2).2 hνn'⟩) := by
        ext j
        simp only [𝒜, 𝒡, true_and, 𝒳, Finset.mem_attach]
        constructor
        · rintro ⟨h0, hlt⟩
          exact ⟨⟨j.1, 𝓙.mpr ⟨𝓁.mpr h0, hlt⟩⟩, rfl⟩
        · rintro ⟨⟨k, hk⟩, hEq⟩
          have hjk : (j : ℕ) = k := congr_arg Fin.val hEq.symm
          rw [hjk]
          rcases 𝓙.mp hk with ⟨h1, h2⟩
          exact ⟨by omega, h2⟩
      rw [himg, 𝓵]
      · simp
      · intro a b hab
        exact Subtype.ext (congr_arg Fin.val hab)
    calc ∏ j : Fin n, (if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) < ν then (2 / 3 : ℝ) else 1)
        = ∏ j : Fin n, (if (j : ℕ) ≠ 0 ∧ (j : ℕ) < ν then (2 / 3 : ℝ) else 1) := by
          apply 𝒰 rfl
          intro j _; split_ifs <;> simp_all
      _ = (2 / 3 : ℝ) ^ (ν - 1) := by
          rw [𝕪, 𝔟, mul_one, 𝓑, hcount]

noncomputable def deltaP4Term (M n m : ℕ) (d : Fin 4 → Fin (m + 1))
    (c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)) : ℝ :=
  let D : (i : Fin 4) → (ZMod (p4 i))[X] := fun i => polyOf (p4 i) (d i : ℕ) (c i)
  if ∀ i, (D i).coeff 0 ≠ 0 then
    ⨆ e : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
      |(((𝒤 : Finset (Fin n → Fin (M + 1))).filter fun a =>
          (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∀ i, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) -
            ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
          ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
        1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
  else 0

noncomputable def deltaP4 (M n m : ℕ) : ℝ :=
  ∑ d : Fin 4 → Fin (m + 1), ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i), deltaP4Term M n m d c

lemma deltaP4Term_nonneg (M n m : ℕ) (d : Fin 4 → Fin (m + 1))
    (c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)) : 0 ≤ deltaP4Term M n m d c := by
  unfold deltaP4Term
  dsimp only
  split_ifs
  · let f : ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)) → ℝ := fun e =>
      |(((𝒤 : Finset (Fin n → Fin (M + 1))).filter fun a =>
          (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∀ i, polyOf (p4 i) (d i : ℕ) (c i) ∣
            (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) -
            ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
          ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
        1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
    let e0 : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i) := fun i _ => ⟨0, (p4_prime i).out.pos⟩
    exact le_trans (abs_nonneg _) (le_ciSup (f := f) (Ĵ f).bddAbove e0)
  · exact le_rfl

lemma sum_abs_prob_sub_inv_norm_le_deltaP4 (M n m : ℕ)
    (S : Finset ((i : Fin 4) → (ZMod (p4 i))[X]))
    (hS : ∀ D ∈ S, ∀ i, (D i).Monic ∧ (D i).natDegree ≤ m ∧ (D i).coeff 0 ≠ 0) :
    ∑ D ∈ S, |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| ≤
      deltaP4 M n m := by
  let toTuple : ((d : Fin 4 → Fin (m + 1)) × ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i))) →
      ((i : Fin 4) → (ZMod (p4 i))[X]) :=
    fun ⟨d, c⟩ i => polyOf (p4 i) (d i : ℕ) (c i)
  have hinj : 𝔓 toTuple := by
    rintro ⟨d₁, c₁⟩ ⟨d₂, c₂⟩ h
    have hd : d₁ = d₂ := by
      funext i
      have hi := congr_fun h i
      have hdeg := congr_arg 𝔕 hi
      dsimp only [toTuple] at hdeg
      rw [polyOf_natDegree, polyOf_natDegree] at hdeg
      exact Fin.ext hdeg
    subst hd
    congr 1
    funext i
    exact polyOf_injective (congr_fun h i)
  have hsurj : ∀ D ∈ S, ∃ x, toTuple x = D := by
    intro D hD
    let d : Fin 4 → Fin (m + 1) := fun i => ⟨(D i).natDegree, 𝓴.mpr (hS D hD i).2.1⟩
    have hc : ∀ i, ∃ ci : Fin (d i : ℕ) → Fin (p4 i), polyOf (p4 i) (d i : ℕ) ci = D i :=
      fun i => exists_polyOf (D i) (hS D hD i).1 rfl
    choose c hc using hc
    exact ⟨⟨d, c⟩, funext hc⟩
  let T : Finset ((d : Fin 4 → Fin (m + 1)) × ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i))) :=
    𝒤.filter (fun x => toTuple x ∈ S)
  have hbij : ∑ D ∈ S, |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| =
      ∑ x ∈ T, |prob M n (fun a => ∀ i, toTuple x i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toTuple x i)| := by
    symm
    apply 𝓱 (fun x _ => toTuple x)
    · intro x hx; exact (𝒜.mp hx).2
    · intro x₁ _ x₂ _ h; exact hinj h
    · intro D hD
      rcases hsurj D hD with ⟨x, rfl⟩
      exact ⟨x, 𝒜.mpr ⟨𝒡 _, hD⟩, rfl⟩
    · intro _ _; rfl
  rw [hbij]
  have hle_each : ∀ x ∈ T,
      |prob M n (fun a => ∀ i, toTuple x i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toTuple x i)| ≤
        deltaP4Term M n m x.1 x.2 := by
    rintro ⟨d, c⟩ hx
    have hD := hS _ (𝒜.mp hx).2
    unfold deltaP4Term
    dsimp only
    rw [if_pos (fun i => (hD i).2.2)]
    let e0 : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i) := fun i _ => ⟨0, (p4_prime i).out.pos⟩
    have hprob_eq : prob M n (fun a => ∀ i, toTuple ⟨d, c⟩ i ∣ A_mod (p4 i) a) =
        (((𝒤 : Finset (Fin n → Fin (M + 1))).filter fun a =>
            (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
            ∀ i, polyOf (p4 i) (d i : ℕ) (c i) ∣
              (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) -
              ∑ j : Fin (d i : ℕ), C ((e0 i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
          ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
      unfold prob sampleSpace A_mod
      congr 3
      ext a
      simp only [𝒜, 𝒡, true_and, toTuple, e0]
      simp
    have hnorm_eq : ∏ i, normP (p4 i) (toTuple ⟨d, c⟩ i) = ∏ i, ((p4 i : ℝ) ^ (d i : ℕ)) := by
      apply 𝒰 rfl
      intro i _
      dsimp only [toTuple]
      rw [normP, polyOf_natDegree]
    rw [hprob_eq, hnorm_eq]
    let f : ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)) → ℝ := fun e =>
      |(((𝒤 : Finset (Fin n → Fin (M + 1))).filter fun a =>
          (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∀ i, polyOf (p4 i) (d i : ℕ) (c i) ∣
            (Green93.monicPoly fun j => (a j : ℕ)).map (𝒬 (ZMod (p4 i))) -
            ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
          ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
        1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
    exact le_ciSup (f := f) (Ĵ f).bddAbove e0
  calc ∑ x ∈ T, |prob M n (fun a => ∀ i, toTuple x i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toTuple x i)|
      ≤ ∑ x ∈ T, deltaP4Term M n m x.1 x.2 := 𝒥 hle_each
    _ ≤ ∑ x : (d : Fin 4 → Fin (m + 1)) × ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)),
          deltaP4Term M n m x.1 x.2 := 𝒭 (𝕽 _) (fun x _ _ => deltaP4Term_nonneg M n m x.1 x.2)
    _ = deltaP4 M n m := by
        rw [Fintype.sum_sigma, deltaP4]

lemma sum_abs_prob_sub_inv_norm_single_le_deltaP4 (M n m : ℕ) (i₀ : Fin 4)
    (S : Finset (ZMod (p4 i₀))[X])
    (hS : ∀ D ∈ S, D.Monic ∧ D.natDegree ≤ m ∧ D.coeff 0 ≠ 0) :
    ∑ D ∈ S, |prob M n (fun a => D ∣ A_mod (p4 i₀) a) - 1 / normP (p4 i₀) D| ≤ deltaP4 M n m := by
  let embed : (ZMod (p4 i₀))[X] → ((i : Fin 4) → (ZMod (p4 i))[X]) :=
    fun D i => if h : i = i₀ then h ▸ D else 1
  have hinj : 𝔓 embed := by
    intro D₁ D₂ h
    have hi := congr_fun h i₀
    simpa [embed] using hi
  have hS' : ∀ E ∈ S.image embed, ∀ i, (E i).Monic ∧ (E i).natDegree ≤ m ∧ (E i).coeff 0 ≠ 0 := by
    intro E hE i
    rcases 𝒳.mp hE with ⟨D, hD, rfl⟩
    dsimp only [embed]
    split_ifs with h
    · subst h; exact hS D hD
    · exact ⟨monic_one, by simp, by simp⟩
  have hbound := sum_abs_prob_sub_inv_norm_le_deltaP4 M n m (S.image embed) hS'
  rw [𝓾 (fun x _ y _ h => hinj h)] at hbound
  refine le_trans (le_of_eq ?_) hbound
  apply 𝒠 rfl
  intro D _
  have h1 : prob M n (fun a => D ∣ A_mod (p4 i₀) a) =
      prob M n (fun a => ∀ i, embed D i ∣ A_mod (p4 i) a) := by
    unfold prob
    congr 3
    ext a
    simp only [𝒜]
    constructor
    · rintro ⟨ha, hd⟩
      refine ⟨ha, fun i => ?_⟩
      dsimp only [embed]
      split_ifs with h
      · subst h; exact hd
      · exact one_dvd _
    · rintro ⟨ha, hall⟩
      refine ⟨ha, ?_⟩
      have := hall i₀
      simpa [embed] using this
  have h2 : normP (p4 i₀) D = ∏ i, normP (p4 i) (embed D i) := by
    symm
    rw [Finset.prod_eq_single i₀]
    · simp [embed]
    · intro i _ hne
      simp [embed, hne, normP_one]
    · intro h; exact absurd (𝒡 _) h
  rw [h1, h2]

lemma deltaP4_mono (M n : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    deltaP4 M n m₁ ≤ deltaP4 M n m₂ := by
  unfold deltaP4
  let emb : (Fin 4 → Fin (m₁ + 1)) → (Fin 4 → Fin (m₂ + 1)) :=
    fun d i => ⟨(d i : ℕ), lt_of_lt_of_le (d i).isLt (Nat.add_le_add_right hm 1)⟩
  have hinj : 𝔓 emb := by
    intro d₁ d₂ h
    funext i
    have hi : (emb d₁ i : ℕ) = (emb d₂ i : ℕ) := congr_arg Fin.val (congr_fun h i)
    exact Fin.ext hi
  have hterm_eq : ∀ d : Fin 4 → Fin (m₁ + 1),
      ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i), deltaP4Term M n m₁ d c =
      ∑ c : (i : Fin 4) → Fin (emb d i : ℕ) → Fin (p4 i), deltaP4Term M n m₂ (emb d) c := by
    intro d; rfl
  have h1 : ∑ d : Fin 4 → Fin (m₁ + 1),
      ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i), deltaP4Term M n m₁ d c =
      ∑ d ∈ 𝒤.image emb,
        ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i), deltaP4Term M n m₂ d c := by
    rw [𝓾 (fun x _ y _ h => hinj h)]
    exact 𝒠 rfl (fun d _ => hterm_eq d)
  rw [h1]
  exact 𝒭 (𝕽 _)
    (fun d _ _ => 𝒿 (fun c _ => deltaP4Term_nonneg M n m₂ d c))

lemma alt_sum_choose {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∑ j ∈ 𝒦 (k + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) =
      (-1 : ℝ) ^ k * ((m - 1).choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [𝕭, ih]
    have hpascal : (m.choose (k + 1) : ℝ) = ((m - 1).choose k : ℝ) + ((m - 1).choose (k + 1) : ℝ) := by
      have hm' : m = (m - 1) + 1 := (Ī hm).symm
      conv_lhs => rw [hm']
      exact_mod_cast Nat.choose_succ_succ (m - 1) k
    rw [hpascal]
    ring

lemma sum_powerset_filter_le {α : Type*} (T : Finset α) (k : ℕ) :
    ∑ S ∈ T.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card =
      ∑ j ∈ 𝒦 (k + 1), (-1 : ℝ) ^ j * (T.card.choose j : ℝ) := by
  have hpart : T.powerset.filter (fun S => S.card ≤ k) =
      (𝒦 (k + 1)).biUnion (fun j => T.powersetCard j) := by
    ext S
    simp only [𝒜, 𝒧, 𝓠, 𝒸, 𝓛]
    constructor
    · rintro ⟨hsub, hle⟩; exact ⟨S.card, 𝓴.mpr hle, hsub, rfl⟩
    · rintro ⟨j, hj, hsub, rfl⟩; exact ⟨hsub, 𝓴.mp hj⟩
  rw [hpart, 𝓽]
  · apply 𝒠 rfl
    intro j _
    calc ∑ S ∈ T.powersetCard j, (-1 : ℝ) ^ S.card
        = ∑ _S ∈ T.powersetCard j, (-1 : ℝ) ^ j := 𝒠 rfl (fun S hS => by rw [(𝓛.mp hS).2])
      _ = ((T.powersetCard j).card : ℝ) * (-1 : ℝ) ^ j := by simp
      _ = (-1 : ℝ) ^ j * (T.card.choose j : ℝ) := by rw [Finset.card_powersetCard, mul_comm]
  · intro j₁ _ j₂ _ hne
    change Disjoint (T.powersetCard j₁) (T.powersetCard j₂)
    rw [𝓖]
    intro S h1 h2
    exact hne ((𝓛.mp h1).2.symm.trans (𝓛.mp h2).2)

lemma bonferroni_upper {α : Type*} [DecidableEq α] (T : Finset α) (v : ℕ) :
    (if T = ∅ then (1 : ℝ) else 0) ≤
      ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card := by
  by_cases hT : T = ∅
  · subst hT; simp [Ą]
  · rw [if_neg hT, sum_powerset_filter_le, alt_sum_choose (𝖍.mpr (𝖒.mpr hT))]
    have h1 : (-1 : ℝ) ^ (2 * v) = 1 := by rw [pow_mul]; norm_num
    rw [h1, one_mul]
    exact 𝒨 _

lemma bonferroni_lower {α : Type*} [DecidableEq α] (T : Finset α) (v : ℕ) :
    ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * v + 1), (-1 : ℝ) ^ S.card ≤
      (if T = ∅ then (1 : ℝ) else 0) := by
  by_cases hT : T = ∅
  · subst hT; simp [Ą]
  · rw [if_neg hT, sum_powerset_filter_le, alt_sum_choose (𝖍.mpr (𝖒.mpr hT))]
    have h1 : (-1 : ℝ) ^ (2 * v + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [h1, neg_one_mul]
    linarith [𝒨 (α := ℝ) ((T.card - 1).choose (2 * v + 1))]

lemma sum_powersetCard_prod_le {α : Type*} (I : Finset α) (x : α → ℝ) (hx : ∀ i ∈ I, 0 ≤ x i) (k : ℕ) :
    ∑ S ∈ I.powersetCard k, ∏ i ∈ S, x i ≤ (∑ i ∈ I, x i) ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * ∑ S ∈ I.powersetCard (k + 1), ∏ i ∈ S, x i ≤
        (∑ S ∈ I.powersetCard k, ∏ i ∈ S, x i) * (∑ i ∈ I, x i) := by
      have hlhs : ((k + 1 : ℕ) : ℝ) * ∑ S ∈ I.powersetCard (k + 1), ∏ i ∈ S, x i =
          ∑ S ∈ I.powersetCard (k + 1), ∑ a ∈ S, ∏ i ∈ S, x i := by
        rw [𝒪]
        apply 𝒠 rfl
        intro S hS
        rw [𝒼, nsmul_eq_mul, (𝓛.mp hS).2]
      rw [hlhs]
      have hrewrite : ∑ S ∈ I.powersetCard (k + 1), ∑ a ∈ S, ∏ i ∈ S, x i =
          ∑ S ∈ I.powersetCard (k + 1), ∑ a ∈ S, (∏ i ∈ S.erase a, x i) * x a := by
        apply 𝒠 rfl; intro S _
        apply 𝒠 rfl; intro a ha
        rw [Finset.prod_erase_mul S x ha]
      rw [hrewrite, 𝕓]
      have hrhs : ∑ S' ∈ I.powersetCard k, (∏ i ∈ S', x i) * ∑ a ∈ I, x a =
          ∑ S' ∈ I.powersetCard k, ∑ a ∈ I, (∏ i ∈ S', x i) * x a := by
        apply 𝒠 rfl; intro S' _; rw [𝒪]
      rw [hrhs]
      have hlhs_sig : ∑ S ∈ I.powersetCard (k + 1), ∑ a ∈ S, (∏ i ∈ S.erase a, x i) * x a =
          ∑ p ∈ (I.powersetCard (k + 1)).sigma (fun S => S), (∏ i ∈ p.1.erase p.2, x i) * x p.2 := ĥ (I.powersetCard (k + 1)) (fun S => S) (fun S a => (∏ i ∈ S.erase a, x i) * x a)
      have hrhs_sig : ∑ S' ∈ I.powersetCard k, ∑ a ∈ I, (∏ i ∈ S', x i) * x a =
          ∑ q ∈ (I.powersetCard k).sigma (fun _ => I), (∏ i ∈ q.1, x i) * x q.2 := ĥ (I.powersetCard k) (fun _ => I) (fun S' a => (∏ i ∈ S', x i) * x a)
      rw [hlhs_sig, hrhs_sig]
      let f : ((S : Finset α) × α) → ((S' : Finset α) × α) := fun p => ⟨p.1.erase p.2, p.2⟩
      have hinj : ∀ p₁ ∈ (I.powersetCard (k + 1)).sigma (fun S => S),
          ∀ p₂ ∈ (I.powersetCard (k + 1)).sigma (fun S => S), f p₁ = f p₂ → p₁ = p₂ := by
        rintro ⟨S₁, a₁⟩ h1 ⟨S₂, a₂⟩ h2 hEq
        simp only [𝓜] at h1 h2
        have ha : a₁ = a₂ := congr_arg Sigma.snd hEq
        subst ha
        have hS : S₁.erase a₁ = S₂.erase a₁ := congr_arg Sigma.fst hEq
        have hS' : S₁ = S₂ := by
          rw [← Ĝ h1.2, ← Ĝ h2.2, hS]
        subst hS'; rfl
      have hmaps : ∀ p ∈ (I.powersetCard (k + 1)).sigma (fun S => S),
          f p ∈ (I.powersetCard k).sigma (fun _ => I) := by
        rintro ⟨S, a⟩ hp
        simp only [𝓜, 𝓛] at hp ⊢
        refine ⟨⟨Ń (ĝ a S) hp.1.1, ?_⟩, hp.1.1 hp.2⟩
        rw [𝓡 hp.2, hp.1.2]; omega
      calc ∑ p ∈ (I.powersetCard (k + 1)).sigma (fun S => S), (∏ i ∈ p.1.erase p.2, x i) * x p.2
          = ∑ q ∈ ((I.powersetCard (k + 1)).sigma (fun S => S)).image f,
              (∏ i ∈ q.1, x i) * x q.2 := by
            rw [𝓾 hinj]
        _ ≤ ∑ q ∈ (I.powersetCard k).sigma (fun _ => I), (∏ i ∈ q.1, x i) * x q.2 := by
            apply 𝒭
            · intro q hq
              rcases 𝒳.mp hq with ⟨p, hp, rfl⟩
              exact hmaps p hp
            · rintro ⟨S', a⟩ hq _
              simp only [𝓜, 𝓛] at hq
              exact mul_nonneg (𝓄 (fun i hi => hx i (hq.1.1 hi))) (hx a hq.2)
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    rw [hfac, le_div_iff₀ (by positivity)]
    calc (∑ S ∈ I.powersetCard (k + 1), ∏ i ∈ S, x i) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
        = (((k + 1 : ℕ) : ℝ) * ∑ S ∈ I.powersetCard (k + 1), ∏ i ∈ S, x i) * (k.factorial : ℝ) := by ring
      _ ≤ ((∑ S ∈ I.powersetCard k, ∏ i ∈ S, x i) * (∑ i ∈ I, x i)) * (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ ≤ (((∑ i ∈ I, x i) ^ k / (k.factorial : ℝ)) * (∑ i ∈ I, x i)) * (k.factorial : ℝ) := by
          have hsum_nn : 0 ≤ ∑ i ∈ I, x i := 𝒿 hx
          have := mul_le_mul_of_nonneg_right ih hsum_nn
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (∑ i ∈ I, x i) ^ (k + 1) := by
          have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
          rw [pow_succ]; field_simp

lemma pow_div_factorial_le_exp_div (k : ℕ) :
    ((k : ℝ) / 𝒞 1) ^ k ≤ (k.factorial : ℝ) := by
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ 𝒞 (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (𝒨 k) (k + 1)
    have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ 𝒦 (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (𝒸.mpr (Nat.lt_succ_self k))
    exact hterm.trans hsum
  rw [div_pow, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hexp
  have he : 𝒞 1 ^ k = 𝒞 (k : ℝ) := by
    rw [← 𝒯, mul_one]
  rw [he, mul_comm]
  exact hexp

lemma rpow_exp_div_four_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (𝒞 1 / 4) ^ (4 * x) ≤ 1 - x := by
  have he_lt : 𝒞 1 < 2.72 := lt_trans 𝓬 (by norm_num)
  have hbase_pos : 0 < 𝒞 1 / 4 := by positivity
  have hsq : (𝒞 1 / 4) ^ 2 ≤ 1 / 2 := by nlinarith [𝒺 1]
  have hrew : (𝒞 1 / 4) ^ (4 * x) = ((𝒞 1 / 4) ^ 2) ^ (2 * x) := by
    rw [← 𝓘, ← 𝓻 hbase_pos.le]; congr 1; push_cast; ring
  rw [hrew]
  have h1 : ((𝒞 1 / 4) ^ 2) ^ (2 * x) ≤ (1 / 2 : ℝ) ^ (2 * x) := 𝓹 (by positivity) hsq (by linarith)
  have h2 : (1 / 2 : ℝ) ^ (2 * x) ≤ 1 - x := by
    have hconv_exp := convexOn_exp.2 (𝖈 (0 : ℝ)) (𝖈 (𝒝 (1 / 2)))
      (show 0 ≤ 1 - 2 * x by linarith) (show 0 ≤ 2 * x by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Ļ, mul_one, 𝓉 (by norm_num : (0 : ℝ) < 1 / 2)] at hconv_exp
    have hr : (1 / 2 : ℝ) ^ (2 * x) = 𝒞 (2 * x * 𝒝 (1 / 2)) := by
      rw [𝔉 (by norm_num), mul_comm]
    rw [hr]
    linarith
  exact h1.trans h2

lemma brun_main_term_bounds {α : Type*} (I : Finset α) (x : α → ℝ)
    (hx0 : ∀ i ∈ I, 0 ≤ x i) (hx1 : ∀ i ∈ I, x i ≤ 1 / 2)
    (v : ℕ) (hv : 4 * ∑ i ∈ I, x i ≤ (2 * v + 1 : ℝ)) :
    0 ≤ ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i ∧
    ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i ≤
      2 * ∏ i ∈ I, (1 - x i) := by
  let w : Finset α → ℝ := fun T => (∏ i ∈ T, x i) * (∏ i ∈ I \ T, (1 - x i))
  have hw_nn : ∀ T ∈ I.powerset, 0 ≤ w T := by
    intro T hT
    apply mul_nonneg
    · exact 𝓄 (fun i hi => hx0 i (𝒧.mp hT hi))
    · exact 𝓄 (fun i hi => by linarith [hx1 i (𝓭.mp hi).1])
  have hexp_subset : ∀ S ∈ I.powerset,
      ∑ T ∈ I.powerset.filter (fun T => S ⊆ T), w T = ∏ i ∈ S, x i := by
    intro S hS
    have hSI : S ⊆ I := 𝒧.mp hS
    have hbij : ∑ T ∈ I.powerset.filter (fun T => S ⊆ T), w T =
        ∑ U ∈ (I \ S).powerset, (∏ i ∈ S, x i) * ((∏ i ∈ U, x i) * (∏ i ∈ (I \ S) \ U, (1 - x i))) := by
      symm
      apply 𝓱 (fun U _ => S ∪ U)
      · intro U hU
        rw [𝒜, 𝒧]
        exact ⟨Finset.union_subset hSI ((𝒧.mp hU).trans Finset.sdiff_subset), ā⟩
      · intro U₁ hU₁ U₂ hU₂ hEq
        have hd1 : Disjoint S U₁ := 𝕯.mono_right (𝒧.mp hU₁)
        have hd2 : Disjoint S U₂ := 𝕯.mono_right (𝒧.mp hU₂)
        ext a
        have hmem := Finset.ext_iff.mp hEq a
        simp only [𝕥] at hmem
        constructor
        · intro ha
          have haS : a ∉ S := fun h => 𝓖.mp hd1 h ha
          exact (hmem.mp (Or.inr ha)).resolve_left haS
        · intro ha
          have haS : a ∉ S := fun h => 𝓖.mp hd2 h ha
          exact (hmem.mpr (Or.inr ha)).resolve_left haS
      · intro T hT
        rw [𝒜, 𝒧] at hT
        refine ⟨T \ S, 𝒧.mpr (Finset.sdiff_subset_sdiff hT.1 le_rfl), ?_⟩
        exact Finset.union_sdiff_of_subset hT.2
      · intro U hU
        have hUI : U ⊆ I \ S := 𝒧.mp hU
        have hdisj : Disjoint S U := 𝕯.mono_right hUI
        have hsdiff : I \ (S ∪ U) = (I \ S) \ U := by
          ext a; simp only [𝓭, 𝕥]; tauto
        dsimp only [w]
        rw [Finset.prod_union hdisj, hsdiff, mul_assoc]
    rw [hbij, ← 𝒪]
    have hprod_one : ∑ U ∈ (I \ S).powerset, (∏ i ∈ U, x i) * (∏ i ∈ (I \ S) \ U, (1 - x i)) = 1 := by
      have := Finset.prod_add (fun i => x i) (fun i => 1 - x i) (I \ S)
      simp only [add_sub_cancel, 𝔟] at this
      exact this.symm
    rw [hprod_one, mul_one]
  have hswap : ∀ k : ℕ,
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i =
      ∑ T ∈ I.powerset, w T * ∑ S ∈ T.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card := by
    intro k
    calc ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i
        = ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k),
            ∑ T ∈ I.powerset.filter (fun T => S ⊆ T), w T * (-1 : ℝ) ^ S.card := by
          apply 𝒠 rfl
          intro S hS
          rw [← 𝕓, hexp_subset S (𝒜.mp hS).1, mul_comm]
      _ = ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k),
            ∑ T ∈ I.powerset, if S ⊆ T then w T * (-1 : ℝ) ^ S.card else 0 := by
          apply 𝒠 rfl
          intro S _; rw [𝔢]
      _ = ∑ T ∈ I.powerset, ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k),
            if S ⊆ T then w T * (-1 : ℝ) ^ S.card else 0 := 𝓳
      _ = ∑ T ∈ I.powerset, w T * ∑ S ∈ T.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card := by
          apply 𝒠 rfl
          intro T hT
          rw [𝒪, ← 𝔢]
          apply 𝒠 _ (fun _ _ => rfl)
          ext S
          simp only [𝒜, 𝒧]
          constructor
          · rintro ⟨⟨_, hcard⟩, hST⟩; exact ⟨hST, hcard⟩
          · rintro ⟨hST, hcard⟩; exact ⟨⟨hST.trans (𝒧.mp hT), hcard⟩, hST⟩
  have hprod_eq : ∑ T ∈ I.powerset, w T * (if T = ∅ then (1 : ℝ) else 0) = ∏ i ∈ I, (1 - x i) := by
    rw [𝒶 ∅]
    · simp [w]
    · intro T _ hne; simp [hne]
    · intro h; exact absurd (Finset.empty_mem_powerset I) h
  have hge_prod : ∏ i ∈ I, (1 - x i) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i := by
    rw [← hprod_eq, hswap (2 * v)]
    exact 𝒥 (fun T hT => mul_le_mul_of_nonneg_left (bonferroni_upper T v) (hw_nn T hT))
  have hle_prod_odd :
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v + 1), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i ≤
      ∏ i ∈ I, (1 - x i) := by
    rw [← hprod_eq, hswap (2 * v + 1)]
    exact 𝒥 (fun T hT => mul_le_mul_of_nonneg_left (bonferroni_lower T v) (hw_nn T hT))
  have hdiff :
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i -
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v + 1), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i =
      ∑ S ∈ I.powersetCard (2 * v + 1), ∏ i ∈ S, x i := by
    have hsplit : I.powerset.filter (fun S => S.card ≤ 2 * v + 1) =
        I.powerset.filter (fun S => S.card ≤ 2 * v) ∪ I.powersetCard (2 * v + 1) := by
      ext S
      simp only [𝒜, 𝒧, 𝕥, 𝓛]
      constructor
      · rintro ⟨hSI, hle⟩
        by_cases h2v : S.card ≤ 2 * v
        · exact Or.inl ⟨hSI, h2v⟩
        · exact Or.inr ⟨hSI, by omega⟩
      · rintro (⟨hSI, hle⟩ | ⟨hSI, heq⟩)
        · exact ⟨hSI, by omega⟩
        · exact ⟨hSI, by omega⟩
    have hdisj : Disjoint (I.powerset.filter (fun S => S.card ≤ 2 * v)) (I.powersetCard (2 * v + 1)) := by
      rw [𝓖]
      intro S h1 h2
      have := (𝒜.mp h1).2
      have := (𝓛.mp h2).2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hodd : ∑ S ∈ I.powersetCard (2 * v + 1), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i =
        -(∑ S ∈ I.powersetCard (2 * v + 1), ∏ i ∈ S, x i) := by
      rw [← Finset.sum_neg_distrib]
      apply 𝒠 rfl
      intro S hS
      rw [(𝓛.mp hS).2, pow_succ, pow_mul]
      norm_num
    rw [hodd]; ring
  have hrem : ∑ S ∈ I.powersetCard (2 * v + 1), ∏ i ∈ S, x i ≤ ∏ i ∈ I, (1 - x i) := by
    set k := 2 * v + 1
    have hk_pos : (0 : ℝ) < k := by positivity
    have hS_nn : 0 ≤ ∑ i ∈ I, x i := 𝒿 hx0
    have h1 := sum_powersetCard_prod_le I x hx0 k
    have h2 : (∑ i ∈ I, x i) ^ k / (k.factorial : ℝ) ≤ (𝒞 1 / 4) ^ k := by
      have hfac := pow_div_factorial_le_exp_div k
      calc (∑ i ∈ I, x i) ^ k / (k.factorial : ℝ)
          ≤ (∑ i ∈ I, x i) ^ k / ((k : ℝ) / 𝒞 1) ^ k := by
            apply div_le_div_of_nonneg_left (pow_nonneg hS_nn k) (by positivity) hfac
        _ = (𝒞 1 * (∑ i ∈ I, x i) / (k : ℝ)) ^ k := by
            rw [← div_pow]; congr 1; field_simp
        _ ≤ (𝒞 1 / 4) ^ k := by
            apply pow_le_pow_left₀ (by positivity)
            rw [div_le_div_iff₀ hk_pos (by norm_num)]
            have : 4 * ∑ i ∈ I, x i ≤ (k : ℝ) := by exact_mod_cast hv
            nlinarith [𝒺 1]
    have h3 : (𝒞 1 / 4) ^ k ≤ ∏ i ∈ I, (1 - x i) := by
      have hbase_le : 𝒞 1 / 4 ≤ 1 := by
        linarith [𝓬]
      have hbase_pos : 0 < 𝒞 1 / 4 := by positivity
      calc (𝒞 1 / 4) ^ k
          = (𝒞 1 / 4) ^ (k : ℝ) := (𝓘 _ k).symm
        _ ≤ (𝒞 1 / 4) ^ (4 * ∑ i ∈ I, x i) :=
            Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le (by exact_mod_cast hv)
        _ = (𝒞 1 / 4) ^ (∑ i ∈ I, 4 * x i) := by rw [𝒪]
        _ = ∏ i ∈ I, (𝒞 1 / 4) ^ (4 * x i) := Real.rpow_sum_of_pos hbase_pos _ _
        _ ≤ ∏ i ∈ I, (1 - x i) := 𝓃 (fun i _ => 𝒩 hbase_pos.le _)
              (fun i hi => rpow_exp_div_four_le_one_sub (hx0 i hi) (hx1 i hi))
    exact h1.trans (h2.trans h3)
  refine ⟨le_trans (𝓄 (fun i hi => by linarith [hx1 i hi])) hge_prod, ?_⟩
  linarith

lemma prod_irred_dvd_iff {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)[X]}
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f) {Q : (ZMod p)[X]} :
    (∏ f ∈ S, f) ∣ Q ↔ ∀ f ∈ S, f ∣ Q := by
  constructor
  · intro h f hf
    exact (𝓩 _ hf).trans h
  · intro h
    apply 𝖚 _ h
    intro f hf g hg hne
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hS f hf).2).coprime_iff_not_dvd.mpr fun hdvd =>
      hne (𝔍 (hS f hf).1 (hS g hg).1
        (((hS g hg).2.dvd_iff.mp hdvd).resolve_left (hS f hf).2.not_isUnit).symm)

lemma brun_sieve_single {M n p m v : ℕ} [Fact p.Prime] (hM : 1 ≤ M) (_hn : 1 ≤ n)
    {B : (ZMod p)[X]} (hB : B.Monic) (I : Finset (ZMod p)[X]) (hI : I ⊆ IrredLe p m)
    (hv : 4 * ∑ f ∈ I, 1 / normP p f ≤ (2 * v + 1 : ℝ)) :
    prob M n (fun a => B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a)) ≤
      (2 / normP p B) * (∏ f ∈ I, (1 - 1 / normP p f)) +
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)| := by
  have hI_irred : ∀ f ∈ I, f.Monic ∧ Irreducible f := fun f hf =>
    ⟨(mem_IrredLe.mp (hI hf)).1, (mem_IrredLe.mp (hI hf)).2.2.2.1⟩
  have hI_x0 : ∀ f ∈ I, 0 ≤ 1 / normP p f := fun f _ => div_nonneg zero_le_one (normP_nonneg f)
  have hI_x1 : ∀ f ∈ I, 1 / normP p f ≤ 1 / 2 := fun f hf => by
    have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp (hI hf)).2.1
    rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
  have hden_pos : (0 : ℝ) < ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by positivity
  have hpt : ∀ a ∈ sampleSpace M n,
      (if B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a) then (1 : ℝ) else 0) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) := by
    intro a _
    by_cases hBA : B ∣ A_mod p a
    · rcases hBA with ⟨Q, hQ⟩
      let T := I.filter (fun f => f ∣ Q)
      have hiff_empty : (B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a)) ↔ T = ∅ := by
        simp only [T, 𝔧, hQ, mul_dvd_mul_iff_left hB.ne_zero, dvd_mul_right, true_and]
      have hiff_S : ∀ S ∈ I.powerset, (B * (∏ f ∈ S, f) ∣ A_mod p a) ↔ S ⊆ T := by
        intro S hS
        rw [hQ, mul_dvd_mul_iff_left hB.ne_zero,
          prod_irred_dvd_iff (fun f hf => hI_irred f (𝒧.mp hS hf))]
        simp only [T, 𝖁, 𝒜]
        exact ⟨fun h f hf => ⟨𝒧.mp hS hf, h f hf⟩, fun h f hf => (h hf).2⟩
      have hlhs : (if B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a) then (1 : ℝ) else 0) =
          (if T = ∅ then (1 : ℝ) else 0) := if_congr hiff_empty rfl rfl
      rw [hlhs]
      have hrhs : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
            (-1 : ℝ) ^ S.card * (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) =
          ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card := by
        have h1 : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
              (-1 : ℝ) ^ S.card * (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) =
            ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
              if S ⊆ T then (-1 : ℝ) ^ S.card else 0 := by
          apply 𝒠 rfl
          intro S hS
          rw [if_congr (hiff_S S (𝒜.mp hS).1) rfl rfl]
          split_ifs <;> ring
        rw [h1, ← 𝔢]
        apply 𝒠 _ (fun _ _ => rfl)
        ext S
        simp only [𝒜, 𝒧]
        constructor
        · rintro ⟨⟨_, hcard⟩, hST⟩; exact ⟨hST, hcard⟩
        · rintro ⟨hST, hcard⟩; exact ⟨⟨hST.trans (𝓦 _ _), hcard⟩, hST⟩
      rw [hrhs]
      exact bonferroni_upper T v
    · have hnot : ∀ S, ¬ (B * (∏ f ∈ S, f) ∣ A_mod p a) := fun S h => hBA ((dvd_mul_right B _).trans h)
      simp [hBA, hnot]
  have hprob_sum : ∀ Q : (Fin n → Fin (M + 1)) → Prop,
      prob M n Q = (∑ a ∈ sampleSpace M n, if Q a then (1 : ℝ) else 0) / ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
    intro Q
    unfold prob
    rw [𝕤]
  have havg : prob M n (fun a => B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a)) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) := by
    rw [hprob_sum]
    have hsum_le := 𝒥 hpt
    have hswap_sum : ∑ a ∈ sampleSpace M n, ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
          (-1 : ℝ) ^ S.card * (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) =
        ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
          (-1 : ℝ) ^ S.card * ∑ a ∈ sampleSpace M n, (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) := by
      rw [𝓳]
      apply 𝒠 rfl
      intro S _; rw [𝒪]
    calc _ ≤ (∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
              (-1 : ℝ) ^ S.card * ∑ a ∈ sampleSpace M n, (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0)) /
              ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
            rw [← hswap_sum]
            apply div_le_div_of_nonneg_right _ hden_pos.le
            convert hsum_le
      _ = _ := by
            rw [𝔔]
            apply 𝒠 rfl
            intro S _; rw [mul_div_assoc, ← hprob_sum]
  have hsplit : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) ≤
      (1 / normP p B) * (∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * ∏ f ∈ S, (1 / normP p f)) +
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)| := by
    rw [𝒪, ← 𝓇]
    apply 𝒥
    intro S hS
    have hnorm : 1 / normP p (B * ∏ f ∈ S, f) = (1 / normP p B) * ∏ f ∈ S, (1 / normP p f) := by
      have hprod_ne : (∏ f ∈ S, f) ≠ 0 := 𝓿.mpr (fun f hf =>
        (hI_irred f (𝒧.mp (𝒜.mp hS).1 hf)).1.ne_zero)
      rw [normP_mul hB.ne_zero hprod_ne,
        normP_prod S (fun f => f) (fun f hf => (hI_irred f (𝒧.mp (𝒜.mp hS).1 hf)).1.ne_zero)]
      simp only [one_div, mul_inv, 𝔀]
    have htri : (-1 : ℝ) ^ S.card * prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) -
        (-1 : ℝ) ^ S.card * (1 / normP p (B * ∏ f ∈ S, f)) ≤
        |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)| := by
      calc _ = (-1 : ℝ) ^ S.card * (prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)) := by ring
        _ ≤ |(-1 : ℝ) ^ S.card * (prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f))| := le_abs_self _
        _ = _ := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hrew_prod : (1 / normP p B) * ((-1 : ℝ) ^ S.card * ∏ f ∈ S, (1 / normP p f)) =
        (-1 : ℝ) ^ S.card * (1 / normP p B * ∏ f ∈ S, (1 / normP p f)) := by ring
    rw [hrew_prod, hnorm]
    rw [hnorm] at htri
    linarith
  have hmain := (brun_main_term_bounds I (fun f => 1 / normP p f) hI_x0 hI_x1 v hv).2
  have hmain_mul : (1 / normP p B) * (∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * ∏ f ∈ S, (1 / normP p f)) ≤
      (2 / normP p B) * ∏ f ∈ I, (1 - 1 / normP p f) := by
    have h1 := mul_le_mul_of_nonneg_left hmain (div_nonneg zero_le_one (normP_nonneg B))
    have h2 : (1 / normP p B) * (2 * ∏ f ∈ I, (1 - 1 / normP p f)) =
        (2 / normP p B) * ∏ f ∈ I, (1 - 1 / normP p f) := by ring
    linarith
  linarith

lemma brun_sieve_p4 {M n m v : ℕ} (hM : 1 ≤ M) (_hn : 1 ≤ n)
    {B : (i : Fin 4) → (ZMod (p4 i))[X]} (hB : ∀ i, (B i).Monic)
    (I : (i : Fin 4) → Finset (ZMod (p4 i))[X]) (hI : ∀ i, I i ⊆ IrredLe (p4 i) m)
    (hv : ∀ i, 4 * ∑ f ∈ I i, 1 / normP (p4 i) f ≤ (2 * v + 1 : ℝ)) :
    prob M n (fun a => ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)) ≤
      (16 / ∏ i, normP (p4 i) (B i)) * (∏ i, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f)) +
      ∑ S ∈ 𝒢 (fun i : Fin 4 => (I i).powerset.filter (fun s => s.card ≤ 2 * v)),
        |prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
          1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f)| := by
  let Pset : Finset ((i : Fin 4) → Finset (ZMod (p4 i))[X]) := 𝒢 (fun i : Fin 4 => (I i).powerset.filter (fun s => s.card ≤ 2 * v))
  have hden_pos : (0 : ℝ) < ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by positivity
  have hpt : ∀ a ∈ sampleSpace M n,
      (if ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0) ≤
      ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
        (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := by
    intro a _
    have hprod_ind :
        (if ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0) =
        ∏ i : Fin 4, (if B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0) := by
      by_cases h : ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)
      · rw [if_pos h]; symm; exact 𝕕 (fun i _ => if_pos (h i))
      · rw [if_neg h]
        have ⟨i, hi⟩ : ∃ i, ¬ (B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)) :=
          not_forall.mp h
        symm; exact 𝕺 (𝒡 i) (if_neg hi)
    have hprod_each : ∀ i : Fin 4,
        (if B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0) ≤
        ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
          (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := by
      intro i
      by_cases hBA : B i ∣ A_mod (p4 i) a
      · rcases hBA with ⟨Q, hQ⟩
        let T := (I i).filter (fun f => f ∣ Q)
        have hiff_empty : (B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)) ↔ T = ∅ := by
          simp only [T, 𝔧, hQ, mul_dvd_mul_iff_left (hB i).ne_zero, dvd_mul_right, true_and]
        have hI_irred : ∀ f ∈ I i, f.Monic ∧ Irreducible f := fun f hf =>
          ⟨(mem_IrredLe.mp (hI i hf)).1, (mem_IrredLe.mp (hI i hf)).2.2.2.1⟩
        have hiff_S : ∀ s ∈ (I i).powerset, (B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a) ↔ s ⊆ T := by
          intro s hs
          rw [hQ, mul_dvd_mul_iff_left (hB i).ne_zero,
            prod_irred_dvd_iff (fun f hf => hI_irred f (𝒧.mp hs hf))]
          simp only [T, 𝖁, 𝒜]
          exact ⟨fun h f hf => ⟨𝒧.mp hs hf, h f hf⟩, fun h f hf => (h hf).2⟩
        rw [if_congr hiff_empty rfl rfl]
        have hrhs : ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
              (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) =
            ∑ s ∈ T.powerset.filter (fun s => s.card ≤ 2 * v), (-1 : ℝ) ^ s.card := by
          have h1 : ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
                (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) =
              ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
                if s ⊆ T then (-1 : ℝ) ^ s.card else 0 := by
            apply 𝒠 rfl
            intro s hs
            rw [if_congr (hiff_S s (𝒜.mp hs).1) rfl rfl]
            split_ifs <;> ring
          rw [h1, ← 𝔢]
          apply 𝒠 _ (fun _ _ => rfl)
          ext s; simp only [𝒜, 𝒧]
          constructor
          · rintro ⟨⟨_, hcard⟩, hST⟩; exact ⟨hST, hcard⟩
          · rintro ⟨hST, hcard⟩; exact ⟨⟨hST.trans (𝓦 _ _), hcard⟩, hST⟩
        rw [hrhs]
        exact bonferroni_upper T v
      · have hnot : ∀ s, ¬ (B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a) := fun s h => hBA ((dvd_mul_right (B i) _).trans h)
        simp [hBA, hnot]
    rw [hprod_ind]
    calc ∏ i : Fin 4, (if B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0)
        ≤ ∏ i : Fin 4, ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
            (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := 𝓃 (fun i _ => by split_ifs <;> norm_num) (fun i _ => hprod_each i)
      _ = ∑ S ∈ Pset, ∏ i : Fin 4,
            ((-1 : ℝ) ^ (S i).card * (if B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0)) := 𝔥 (fun i => (I i).powerset.filter (fun s => s.card ≤ 2 * v))
            (fun i s => (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0))
      _ = ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
            (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := by
          apply 𝒠 rfl
          intro S _
          rw [𝓰]
          congr 1
          by_cases h : ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a
          · rw [if_pos h]; exact 𝕕 (fun i _ => if_pos (h i))
          · rw [if_neg h]
            rcases not_forall.mp h with ⟨i, hi⟩
            exact 𝕺 (𝒡 i) (if_neg hi)
  have hprob_sum : ∀ Q : (Fin n → Fin (M + 1)) → Prop,
      prob M n Q = (∑ a ∈ sampleSpace M n, if Q a then (1 : ℝ) else 0) / ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
    intro Q; unfold prob; rw [𝕤]
  have havg : prob M n (fun a => ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)) ≤
      ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
        prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) := by
    rw [hprob_sum]
    have hsum_le := 𝒥 hpt
    have hswap : ∑ a ∈ sampleSpace M n, ∑ S ∈ Pset,
          (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) * (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) =
        ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
          ∑ a ∈ sampleSpace M n, (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := by
      rw [𝓳]; exact 𝒠 rfl (fun S _ => (𝒪 _ _ _).symm)
    calc _ ≤ (∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
              ∑ a ∈ sampleSpace M n, (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0)) /
              ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
            rw [← hswap]; apply div_le_div_of_nonneg_right _ hden_pos.le; convert hsum_le
      _ = _ := by
            rw [𝔔]
            exact 𝒠 rfl (fun S _ => by
              rw [mul_div_assoc, hprob_sum]
              congr 2
              apply 𝒠 rfl; intro a _; split_ifs <;> rfl)
  have hsplit : ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
        prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) ≤
      (1 / ∏ i, normP (p4 i) (B i)) *
        (∏ i : Fin 4, ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
          (-1 : ℝ) ^ s.card * ∏ f ∈ s, (1 / normP (p4 i) f)) +
      ∑ S ∈ Pset, |prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
        1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f)| := by
    rw [𝔥 (fun i => (I i).powerset.filter (fun s => s.card ≤ 2 * v))
        (fun i s => (-1 : ℝ) ^ s.card * ∏ f ∈ s, (1 / normP (p4 i) f)), 𝒪, ← 𝓇]
    apply 𝒥
    intro S hS
    have hnorm : 1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f) =
        (1 / ∏ i, normP (p4 i) (B i)) * ∏ i, ∏ f ∈ S i, (1 / normP (p4 i) f) := by
      have hfactor : ∀ i : Fin 4,
          normP (p4 i) (B i * ∏ f ∈ S i, f) = normP (p4 i) (B i) * ∏ f ∈ S i, normP (p4 i) f := by
        intro i
        have hSi : S i ⊆ I i := 𝒧.mp (𝒜.mp ((𝒣.mp hS) i)).1
        have hne : ∀ f ∈ S i, f ≠ 0 := fun f hf => (mem_IrredLe.mp (hI i (hSi hf))).1.ne_zero
        rw [normP_mul (hB i).ne_zero (𝓿.mpr hne), normP_prod (S i) (fun f => f) hne]
      simp only [hfactor, 𝓰, one_div, mul_inv, 𝔀]
    have hsign : |∏ i : Fin 4, (-1 : ℝ) ^ (S i).card| = 1 := by
      rw [Finset.abs_prod]
      exact 𝕕 (fun i _ => by rw [abs_pow, abs_neg, abs_one, one_pow])
    have htri : (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
          (prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
            1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f)) ≤
        |prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
          1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f)| := by
      calc _ ≤ |(∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
              (prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
                1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f))| := le_abs_self _
        _ = _ := by rw [abs_mul, hsign, one_mul]
    rw [𝓰]
    have hrew : (1 / ∏ i, normP (p4 i) (B i)) * ((∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
          ∏ i : Fin 4, ∏ f ∈ S i, (1 / normP (p4 i) f)) =
        (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
          ((1 / ∏ i, normP (p4 i) (B i)) * ∏ i : Fin 4, ∏ f ∈ S i, (1 / normP (p4 i) f)) := by ring
    rw [hrew, ← hnorm]
    linarith
  have hmain_prod : ∏ i : Fin 4, ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
        (-1 : ℝ) ^ s.card * ∏ f ∈ s, (1 / normP (p4 i) f) ≤
      16 * ∏ i : Fin 4, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f) := by
    have h16 : (16 : ℝ) = ∏ _i : Fin 4, (2 : ℝ) := by norm_num
    rw [h16, ← 𝓰]
    apply 𝓃
    · intro i _
      exact (brun_main_term_bounds (I i) (fun f => 1 / normP (p4 i) f)
        (fun f _ => div_nonneg zero_le_one (normP_nonneg f))
        (fun f hf => by
          have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp (hI i hf)).2.1
          rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith)
        v (hv i)).1
    · intro i _
      exact (brun_main_term_bounds (I i) (fun f => 1 / normP (p4 i) f)
        (fun f _ => div_nonneg zero_le_one (normP_nonneg f))
        (fun f hf => by
          have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp (hI i hf)).2.1
          rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith)
        v (hv i)).2
  have hmain_mul : (1 / ∏ i, normP (p4 i) (B i)) *
        (∏ i : Fin 4, ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
          (-1 : ℝ) ^ s.card * ∏ f ∈ s, (1 / normP (p4 i) f)) ≤
      (16 / ∏ i, normP (p4 i) (B i)) * ∏ i, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f) := by
    have hnn : 0 ≤ 1 / ∏ i, normP (p4 i) (B i) :=
      div_nonneg zero_le_one (𝓄 (fun i _ => normP_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left hmain_prod hnn
    have h2 : (1 / ∏ i, normP (p4 i) (B i)) * (16 * ∏ i : Fin 4, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f)) =
        (16 / ∏ i, normP (p4 i) (B i)) * ∏ i, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f) := by ring
    linarith
  linarith

lemma card_MonicPoly_dvd {p j : ℕ} [Fact p.Prime] {G : (ZMod p)[X]} (hG : G.Monic) (hdeg : G.natDegree ≤ j) :
    ((MonicPoly p j).filter (fun F => G ∣ F)).card = p ^ (j - G.natDegree) := by
  rw [← card_MonicPoly p (j - G.natDegree)]
  symm
  refine 𝕫 (fun Q _ => G * Q) ?_ ?_ ?_
  · intro Q hQ
    rcases mem_MonicPoly.mp hQ with ⟨hQm, hQd⟩
    rw [𝒜, mem_MonicPoly]
    refine ⟨⟨hG.mul hQm, ?_⟩, dvd_mul_right G Q⟩
    rw [𝒲 hG.ne_zero hQm.ne_zero, hQd]
    omega
  · intro Q₁ _ Q₂ _ hEq
    exact mul_left_cancel₀ hG.ne_zero hEq
  · intro F hF
    rw [𝒜, mem_MonicPoly] at hF
    rcases hF with ⟨⟨hFm, hFd⟩, ⟨Q, rfl⟩⟩
    have hQne : Q ≠ 0 := right_ne_zero_of_mul hFm.ne_zero
    have hQm : Q.Monic := by
      have hlc := hFm.leadingCoeff
      rw [𝓍, hG.leadingCoeff, one_mul] at hlc
      exact hlc
    have hQd : Q.natDegree = j - G.natDegree := by
      rw [𝒲 hG.ne_zero hQne] at hFd
      omega
    exact ⟨Q, mem_MonicPoly.mpr ⟨hQm, hQd⟩, rfl⟩

lemma card_rough_MonicPoly_le {p j m v : ℕ} [Fact p.Prime]
    (hv : 4 * ∑ f ∈ IrredLe p m, 1 / normP p f ≤ (2 * v + 1 : ℝ))
    (hj : 2 * v * m ≤ j) :
    (((MonicPoly p j).filter (IsRough m)).card : ℝ) / (p : ℝ) ^ j ≤
      2 * ∏ f ∈ IrredLe p m, (1 - 1 / normP p f) := by
  set I := IrredLe p m
  have hI_irred : ∀ f ∈ I, f.Monic ∧ Irreducible f := fun f hf =>
    ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1⟩
  have hI_x0 : ∀ f ∈ I, 0 ≤ 1 / normP p f := fun f _ => div_nonneg zero_le_one (normP_nonneg f)
  have hI_x1 : ∀ f ∈ I, 1 / normP p f ≤ 1 / 2 := fun f hf => by
    have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
    rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
  have hpj_pos : (0 : ℝ) < (p : ℝ) ^ j := pow_pos (𝒾.mpr (Fact.out : p.Prime).pos) j
  have hpt : ∀ F ∈ MonicPoly p j,
      (if IsRough m F then (1 : ℝ) else 0) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (if (∏ f ∈ S, f) ∣ F then (1 : ℝ) else 0) := by
    intro F hF
    have hFm : F.Monic := (mem_MonicPoly.mp hF).1
    let T := I.filter (fun f => f ∣ F)
    have hiff_empty : IsRough m F ↔ T = ∅ := by
      rw [isRough_iff_not_dvd_IrredLe hFm]
      simp only [T, 𝔧]; rfl
    have hiff_S : ∀ S ∈ I.powerset, ((∏ f ∈ S, f) ∣ F) ↔ S ⊆ T := by
      intro S hS
      rw [prod_irred_dvd_iff (fun f hf => hI_irred f (𝒧.mp hS hf))]
      simp only [T, 𝖁, 𝒜]
      exact ⟨fun h f hf => ⟨𝒧.mp hS hf, h f hf⟩, fun h f hf => (h hf).2⟩
    rw [if_congr hiff_empty rfl rfl]
    have hrhs : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
          (-1 : ℝ) ^ S.card * (if (∏ f ∈ S, f) ∣ F then (1 : ℝ) else 0) =
        ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card := by
      have h1 : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
            (-1 : ℝ) ^ S.card * (if (∏ f ∈ S, f) ∣ F then (1 : ℝ) else 0) =
          ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
            if S ⊆ T then (-1 : ℝ) ^ S.card else 0 := by
        apply 𝒠 rfl
        intro S hS
        rw [if_congr (hiff_S S (𝒜.mp hS).1) rfl rfl]
        split_ifs <;> ring
      rw [h1, ← 𝔢]
      apply 𝒠 _ (fun _ _ => rfl)
      ext S; simp only [𝒜, 𝒧]
      constructor
      · rintro ⟨⟨_, hcard⟩, hST⟩; exact ⟨hST, hcard⟩
      · rintro ⟨hST, hcard⟩; exact ⟨⟨hST.trans (𝓦 _ _), hcard⟩, hST⟩
    rw [hrhs]
    exact bonferroni_upper T v
  have hsum_le := 𝒥 hpt
  rw [𝕤] at hsum_le
  have hswap : ∑ F ∈ MonicPoly p j, ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (if (∏ f ∈ S, f) ∣ F then (1 : ℝ) else 0) =
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (((MonicPoly p j).filter (fun F => (∏ f ∈ S, f) ∣ F)).card : ℝ) := by
    rw [𝓳]
    apply 𝒠 rfl
    intro S _; rw [← 𝒪, 𝕤]
  rw [hswap] at hsum_le
  have hdiv := div_le_div_of_nonneg_right hsum_le hpj_pos.le
  rw [𝔔] at hdiv
  have heq_main : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (((MonicPoly p j).filter (fun F => (∏ f ∈ S, f) ∣ F)).card : ℝ) / (p : ℝ) ^ j =
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ f ∈ S, (1 / normP p f) := by
    apply 𝒠 rfl
    intro S hS
    rcases 𝒜.mp hS with ⟨hSI, hScard⟩
    have hSI' : S ⊆ I := 𝒧.mp hSI
    have hmon : (∏ f ∈ S, f).Monic := monic_prod_of_monic _ _ (fun f hf => (hI_irred f (hSI' hf)).1)
    have hdeg_le : (∏ f ∈ S, f).natDegree ≤ j := by
      rw [𝔅 _ _ (fun f hf => (hI_irred f (hSI' hf)).1.ne_zero)]
      calc ∑ f ∈ S, f.natDegree
          ≤ ∑ _f ∈ S, m := 𝒥 (fun f hf => (mem_IrredLe.mp (hSI' hf)).2.2.1)
        _ = S.card * m := by simp
        _ ≤ 2 * v * m := 𝔙 m hScard
        _ ≤ j := hj
    rw [card_MonicPoly_dvd hmon hdeg_le, mul_div_assoc]
    congr 1
    have hp_pos : (0 : ℝ) < p := 𝒾.mpr (Fact.out : p.Prime).pos
    have hpow : ((p ^ (j - (∏ f ∈ S, f).natDegree) : ℕ) : ℝ) / (p : ℝ) ^ j =
        1 / normP p (∏ f ∈ S, f) := by
      rw [𝕙, normP, div_eq_div_iff hpj_pos.ne' (pow_pos hp_pos _).ne', one_mul, ← pow_add, Ī hdeg_le]
    rw [hpow, normP_prod S (fun f => f) (fun f hf => (hI_irred f (hSI' hf)).1.ne_zero)]
    simp only [one_div, 𝔀]
  rw [heq_main] at hdiv
  exact hdiv.trans (brun_main_term_bounds I (fun f => 1 / normP p f) hI_x0 hI_x1 v hv).2

lemma sum_inv_normP_le_euler_prod {p : ℕ} [Fact p.Prime] (I : Finset (ZMod p)[X])
    (hI : ∀ f ∈ I, f.Monic ∧ Irreducible f ∧ 1 ≤ f.natDegree)
    (S : Finset (ZMod p)[X])
    (hS : ∀ B ∈ S, B.Monic ∧ ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors B, f ∈ I) :
    ∑ B ∈ S, 1 / normP p B ≤ (∏ f ∈ I, (1 - 1 / normP p f))⁻¹ := by
  let N := S.sup 𝔕
  have hgeom : ∀ f ∈ I,
      ∑ k ∈ 𝒦 (N + 1), (1 / normP p f) ^ k ≤ (1 - 1 / normP p f)⁻¹ := by
    intro f hf
    have hx0 : 0 ≤ 1 / normP p f := div_nonneg zero_le_one (normP_nonneg f)
    have hx1 : 1 / normP p f < 1 := by
      have h2 := two_le_normP_of_pos_deg (hI f hf).2.2
      rw [div_lt_one (normP_pos f)]; linarith
    rw [geom_sum_eq hx1.ne, inv_eq_one_div]
    have hsub_pos : 0 < 1 - 1 / normP p f := by linarith
    have hpow_nn : 0 ≤ (1 / normP p f) ^ (N + 1) := pow_nonneg hx0 _
    have hrew : ((1 / normP p f) ^ (N + 1) - 1) / (1 / normP p f - 1) =
        (1 - (1 / normP p f) ^ (N + 1)) / (1 - 1 / normP p f) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) hsub_pos.le
  have hprod_le : ∏ f ∈ I, ∑ k ∈ 𝒦 (N + 1), (1 / normP p f) ^ k ≤
      (∏ f ∈ I, (1 - 1 / normP p f))⁻¹ := by
    rw [← 𝔀]
    exact 𝓃 (fun f _ => 𝒿 (fun k _ => pow_nonneg (div_nonneg zero_le_one (normP_nonneg f)) k)) hgeom
  refine le_trans ?_ hprod_le
  rw [← 𝔦 I, 𝔥 (fun _ : I => 𝒦 (N + 1)) (fun f k => (1 / normP p f.1) ^ k)]
  let box : Finset ((f : I) → ℕ) := 𝒢 (fun _ : I => 𝒦 (N + 1))
  let toPoly : ((f : I) → ℕ) → (ZMod p)[X] := fun e => ∏ f : I, f.1 ^ (e f)
  have hnf_exp : ∀ e : (f : I) → ℕ,
      UniqueFactorizationMonoid.normalizedFactors (toPoly e) =
        ∑ f : I, 𝒽 (e f) f.1 := by
    intro e
    have h1 : toPoly e = (∑ f : I, 𝒽 (e f) f.1).prod := by
      rw [𝔈]; exact 𝒰 rfl (fun f _ => by simp)
    rw [h1]
    apply normalizedFactors_of_monic_prod
    intro J hJ
    rcases 𝔤.mp hJ with ⟨f, _, hJf⟩
    rw [𝔊 hJf]
    exact ⟨(hI f.1 f.2).1, (hI f.1 f.2).2.1⟩
  have hinj : 𝔓 toPoly := by
    intro e₁ e₂ hEq
    have hms := congr_arg UniqueFactorizationMonoid.normalizedFactors hEq
    rw [hnf_exp e₁, hnf_exp e₂] at hms
    funext f
    have hc := congr_arg (𝕐 f.1) hms
    simp only [𝓶] at hc
    rw [𝒶 f (fun g _ hne => by rw [𝒴, if_neg (fun h => hne (Subtype.ext h))]) (fun h => absurd (𝒡 _) h), 𝒶 f (fun g _ hne => by rw [𝒴, if_neg (fun h => hne (Subtype.ext h))]) (fun h => absurd (𝒡 _) h)] at hc
    simpa using hc
  have hterm : ∀ e : (f : I) → ℕ, ∏ f : I, (1 / normP p f.1) ^ (e f) = 1 / normP p (toPoly e) := by
    intro e
    dsimp only [toPoly]
    rw [normP_prod 𝒤 (fun f : I => f.1 ^ (e f)) (fun f _ => pow_ne_zero _ (hI f.1 f.2).1.ne_zero)]
    simp only [one_div, 𝔀, normP, 𝔨, inv_pow]
    congr 1
    apply 𝒰 rfl
    intro f _
    rw [← pow_mul, mul_comm]
  have hsub : S ⊆ box.image toPoly := by
    intro B hB
    rcases hS B hB with ⟨hBm, hBfac⟩
    let e : (f : I) → ℕ := fun f => (UniqueFactorizationMonoid.normalizedFactors B).count f.1
    refine 𝒳.mpr ⟨e, ?_, ?_⟩
    · rw [𝒣]
      intro f
      rw [𝒸, 𝓴]
      have hcnt_le : e f ≤ B.natDegree := by
        have hpow_dvd : f.1 ^ (e f) ∣ B := by
          rw [← normalizedFactors_prod_of_monic hBm]
          have hrep : 𝒽 (e f) f.1 ≤ UniqueFactorizationMonoid.normalizedFactors B :=
            𝓷.mpr (fun J => by
              by_cases hJ : J = f.1
              · subst hJ; simp [e]
              · rw [𝒴, if_neg (Ne.symm hJ)]; exact 𝕢 _)
          simpa using 𝕃 hrep
        have hdeg := 𝒷 hpow_dvd hBm.ne_zero
        rw [𝔨] at hdeg
        have hfd1 := (hI f.1 f.2).2.2
        nlinarith
      exact hcnt_le.trans (ķ (f := 𝔕) hB)
    · have h1 : toPoly e = (∑ f : I, 𝒽 (e f) f.1).prod := by
        rw [𝔈]; exact 𝒰 rfl (fun f _ => by simp)
      rw [h1]
      have hms : ∑ f : I, 𝒽 (e f) f.1 = UniqueFactorizationMonoid.normalizedFactors B := by
        ext J
        rw [𝓶]
        by_cases hJ : J ∈ I
        · rw [𝒶 ⟨J, hJ⟩]
          · simp [e]
          · intro f _ hne
            rw [𝒴, if_neg (fun h => hne (Subtype.ext h))]
          · intro h; exact absurd (𝒡 _) h
        · have h0 : (UniqueFactorizationMonoid.normalizedFactors B).count J = 0 :=
            𝔏.mpr (fun hmem => hJ (hBfac J hmem))
          rw [h0]
          apply 𝓧
          intro f _
          rw [𝒴, if_neg (fun (h : f.1 = J) => hJ (h ▸ f.2))]
      rw [hms, normalizedFactors_prod_of_monic hBm]
  calc ∑ B ∈ S, 1 / normP p B
      ≤ ∑ B ∈ box.image toPoly, 1 / normP p B := 𝒭 hsub (fun B _ _ => div_nonneg zero_le_one (normP_nonneg B))
    _ = ∑ e ∈ box, 1 / normP p (toPoly e) := 𝓾 (fun e₁ _ e₂ _ h => hinj h)
    _ = ∑ e ∈ box, ∏ f : I, (1 / normP p f.1) ^ (e f) := 𝒠 rfl (fun e _ => (hterm e).symm)

lemma prod_one_sub_inv_normP_le (p m : ℕ) [Fact p.Prime] :
    ∏ I ∈ IrredLe p m, (1 - 1 / normP p I) ≤ 2 / (m + 1 : ℝ) := by
  have hI_all : ∀ f ∈ IrredLeAll p m, f.Monic ∧ Irreducible f ∧ 1 ≤ f.natDegree := fun f hf =>
    ⟨(mem_IrredLeAll.mp hf).1, (mem_IrredLeAll.mp hf).2.2.2, (mem_IrredLeAll.mp hf).2.1⟩
  have hS_monic : ∀ B ∈ MonicPolyLe p m, B.Monic ∧
      ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors B, f ∈ IrredLeAll p m := by
    intro B hB
    rcases mem_MonicPolyLe.mp hB with ⟨hBm, hBdeg⟩
    refine ⟨hBm, fun f hf => mem_IrredLeAll.mpr ?_⟩
    have hfm := monic_of_mem_normalizedFactors hf
    have hfi := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf
    have hfd1 : 1 ≤ f.natDegree := 𝓁.mpr fun h0 => by
      have hunit : IsUnit f := by
        rw [𝔌]
        exact (𝓢 hfi.ne_zero).trans (by simp [h0])
      exact hfi.not_isUnit hunit
    have hfd_le : f.natDegree ≤ m :=
      (𝒷 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hf) hBm.ne_zero).trans hBdeg
    exact ⟨hfm, hfd1, hfd_le, hfi⟩
  have heuler := sum_inv_normP_le_euler_prod (IrredLeAll p m) hI_all (MonicPolyLe p m) hS_monic
  have hsum_monic : ∑ B ∈ MonicPolyLe p m, 1 / normP p B = (m + 1 : ℝ) := by
    rw [MonicPolyLe, 𝓽]
    · calc ∑ d ∈ 𝒦 (m + 1), ∑ B ∈ MonicPoly p d, 1 / normP p B
          = ∑ d ∈ 𝒦 (m + 1), (1 : ℝ) := by
            apply 𝒠 rfl
            intro d _
            have h1 : ∑ B ∈ MonicPoly p d, 1 / normP p B = ((MonicPoly p d).card : ℝ) / (p : ℝ) ^ d := by
              rw [div_eq_mul_inv, ← nsmul_eq_mul, ← 𝒼]
              exact 𝒠 rfl (fun B hB => by rw [one_div, normP, (mem_MonicPoly.mp hB).2])
            rw [h1, card_MonicPoly, 𝕙, div_self (pow_ne_zero d (𝒾.mpr (Fact.out : p.Prime).pos).ne')]
        _ = (m + 1 : ℝ) := by simp
    · intro d₁ _ d₂ _ hne
      change Disjoint (MonicPoly p d₁) (MonicPoly p d₂)
      rw [𝓖]
      intro f h1 h2
      exact hne ((mem_MonicPoly.mp h1).2.symm.trans (mem_MonicPoly.mp h2).2)
  rw [hsum_monic] at heuler
  have hprod_all_pos : 0 < ∏ I ∈ IrredLeAll p m, (1 - 1 / normP p I) := by
    apply 𝕉
    intro I hI
    have h2 := two_le_normP_of_pos_deg (mem_IrredLeAll.mp hI).2.1
    have : 1 / normP p I ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos I) (by norm_num)]; linarith
    linarith
  have hinv_all : ∏ I ∈ IrredLeAll p m, (1 - 1 / normP p I) ≤ 1 / (m + 1 : ℝ) := by
    rw [one_div, ← inv_inv (∏ I ∈ IrredLeAll p m, (1 - 1 / normP p I))]
    exact inv_anti₀ (show (0 : ℝ) < (m : ℝ) + 1 by positivity) heuler
  by_cases hm : m = 0
  · subst hm
    have : IrredLe p 0 = ∅ := by
      ext f; simp only [mem_IrredLe, 𝔫, iff_false]; omega
    rw [this]; norm_num
  · have hX_mem : (X : (ZMod p)[X]) ∈ IrredLeAll p m := by
      rw [mem_IrredLeAll]
      exact ⟨monic_X, by simp, by rw [𝖗]; exact 𝓁.mpr hm, irreducible_X⟩
    have hX_not : (X : (ZMod p)[X]) ∉ IrredLe p m := by
      rw [mem_IrredLe]; simp
    have hins : IrredLeAll p m = insert (X : (ZMod p)[X]) (IrredLe p m) := by
      ext f
      simp only [𝓎, mem_IrredLe]
      constructor
      · intro hf
        by_cases hc0 : f.coeff 0 = 0
        · left
          rcases mem_IrredLeAll.mp hf with ⟨hfm, _, _, hfi⟩
          by_contra hne
          exact (irred_ne_X_iff_coeff_zero_ne hfm hfi).mp hne hc0
        · right
          rcases mem_IrredLeAll.mp hf with ⟨hfm, h1, h2, hfi⟩
          exact ⟨hfm, h1, h2, hfi, hc0⟩
      · rintro (rfl | ⟨hfm, h1, h2, hfi, _⟩)
        · exact hX_mem
        · exact mem_IrredLeAll.mpr ⟨hfm, h1, h2, hfi⟩
    rw [hins, 𝓨 hX_not] at hinv_all
    have hX_factor : (1 / 2 : ℝ) ≤ 1 - 1 / normP p (X : (ZMod p)[X]) := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hnormX : normP p (X : (ZMod p)[X]) = p := by simp [normP]
      rw [hnormX]
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hprod_nn : 0 ≤ ∏ I ∈ IrredLe p m, (1 - 1 / normP p I) := by
      apply 𝓄
      intro I hI
      have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hI).2.1
      have : 1 / normP p I ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos I) (by norm_num)]; linarith
      linarith
    have hmul : (1 / 2 : ℝ) * ∏ I ∈ IrredLe p m, (1 - 1 / normP p I) ≤ 1 / (m + 1 : ℝ) :=
      (mul_le_mul_of_nonneg_right hX_factor hprod_nn).trans hinv_all
    have h2 : 2 / (m + 1 : ℝ) = 2 * (1 / (m + 1 : ℝ)) := by ring
    linarith

lemma sum_weighted_smooth_le_euler_prod {p : ℕ} [Fact p.Prime] (I : Finset (ZMod p)[X])
    (hI : ∀ f ∈ I, f.Monic ∧ Irreducible f ∧ 1 ≤ f.natDegree)
    (S : Finset (ZMod p)[X])
    (hS : ∀ B ∈ S, B.Monic ∧ ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors B, f ∈ I)
    (w_pp : (ZMod p)[X] → ℕ → ℝ)
    (_hw0 : ∀ f ∈ I, w_pp f 0 = 1)
    (hw_nn : ∀ f ∈ I, ∀ k : ℕ, 0 ≤ w_pp f k)
    (U : (ZMod p)[X] → ℝ)
    (hU : ∀ f ∈ I, ∀ N : ℕ, ∑ k ∈ 𝒦 (N + 1), w_pp f k ≤ U f) :
    ∑ B ∈ S, ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) ≤
      ∏ f ∈ I, U f := by
  let N := S.sup 𝔕
  have hprod_le : ∏ f ∈ I, ∑ k ∈ 𝒦 (N + 1), w_pp f k ≤ ∏ f ∈ I, U f := 𝓃
      (fun f hf => 𝒿 (fun k _ => hw_nn f hf k))
      (fun f hf => hU f hf N)
  refine le_trans ?_ hprod_le
  rw [← 𝔦 I, 𝔥 (fun _ : I => 𝒦 (N + 1)) (fun f k => w_pp f.1 k)]
  let box : Finset ((f : I) → ℕ) := 𝒢 (fun _ : I => 𝒦 (N + 1))
  let toPoly : ((f : I) → ℕ) → (ZMod p)[X] := fun e => ∏ f : I, f.1 ^ (e f)
  have hnf_exp : ∀ e : (f : I) → ℕ,
      UniqueFactorizationMonoid.normalizedFactors (toPoly e) =
        ∑ f : I, 𝒽 (e f) f.1 := by
    intro e
    have h1 : toPoly e = (∑ f : I, 𝒽 (e f) f.1).prod := by
      rw [𝔈]; exact 𝒰 rfl (fun f _ => by simp)
    rw [h1]
    apply normalizedFactors_of_monic_prod
    intro J hJ
    rcases 𝔤.mp hJ with ⟨f, _, hJf⟩
    rw [𝔊 hJf]
    exact ⟨(hI f.1 f.2).1, (hI f.1 f.2).2.1⟩
  have hcnt_exp : ∀ (e : (f : I) → ℕ) (f : I),
      (UniqueFactorizationMonoid.normalizedFactors (toPoly e)).count f.1 = e f := by
    intro e f
    rw [hnf_exp e, 𝓶]
    rw [𝒶 f]
    · simp
    · intro g _ hne
      rw [𝒴, if_neg (fun h => hne (Subtype.ext h))]
    · intro h; exact absurd (𝒡 _) h
  have hinj : 𝔓 toPoly := by
    intro e₁ e₂ hEq
    funext f
    have := congr_arg (fun g => (UniqueFactorizationMonoid.normalizedFactors g).count f.1) hEq
    rwa [hcnt_exp e₁ f, hcnt_exp e₂ f] at this
  have hsub : S ⊆ box.image toPoly := by
    intro B hB
    rcases hS B hB with ⟨hBm, hBfac⟩
    let e : (f : I) → ℕ := fun f => (UniqueFactorizationMonoid.normalizedFactors B).count f.1
    refine 𝒳.mpr ⟨e, ?_, ?_⟩
    · rw [𝒣]
      intro f
      rw [𝒸, 𝓴]
      have hcnt_le : e f ≤ B.natDegree := by
        have hpow_dvd : f.1 ^ (e f) ∣ B := by
          rw [← normalizedFactors_prod_of_monic hBm]
          have hrep : 𝒽 (e f) f.1 ≤ UniqueFactorizationMonoid.normalizedFactors B :=
            𝓷.mpr (fun J => by
              by_cases hJ : J = f.1
              · subst hJ; simp [e]
              · rw [𝒴, if_neg (Ne.symm hJ)]; exact 𝕢 _)
          simpa using 𝕃 hrep
        have hdeg := 𝒷 hpow_dvd hBm.ne_zero
        rw [𝔨] at hdeg
        have hfd1 := (hI f.1 f.2).2.2
        nlinarith
      exact hcnt_le.trans (ķ (f := 𝔕) hB)
    · have h1 : toPoly e = (∑ f : I, 𝒽 (e f) f.1).prod := by
        rw [𝔈]; exact 𝒰 rfl (fun f _ => by simp)
      rw [h1]
      have hms : ∑ f : I, 𝒽 (e f) f.1 = UniqueFactorizationMonoid.normalizedFactors B := by
        ext J
        rw [𝓶]
        by_cases hJ : J ∈ I
        · rw [𝒶 ⟨J, hJ⟩]
          · simp [e]
          · intro f _ hne
            rw [𝒴, if_neg (fun h => hne (Subtype.ext h))]
          · intro h; exact absurd (𝒡 _) h
        · have h0 : (UniqueFactorizationMonoid.normalizedFactors B).count J = 0 :=
            𝔏.mpr (fun hmem => hJ (hBfac J hmem))
          rw [h0]
          apply 𝓧
          intro f _
          rw [𝒴, if_neg (fun (h : f.1 = J) => hJ (h ▸ f.2))]
      rw [hms, normalizedFactors_prod_of_monic hBm]
  have hwt_nn : ∀ B : (ZMod p)[X],
      0 ≤ ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) := fun B => 𝓄 (fun f hf => hw_nn f hf _)
  calc ∑ B ∈ S, ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f)
      ≤ ∑ B ∈ box.image toPoly, ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) := 𝒭 hsub (fun B _ _ => hwt_nn B)
    _ = ∑ e ∈ box, ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors (toPoly e)).count f) := 𝓾 (fun e₁ _ e₂ _ h => hinj h)
    _ = ∑ e ∈ box, ∏ f : I, w_pp f.1 (e f) := by
        apply 𝒠 rfl
        intro e _
        rw [← 𝔦 I]
        exact 𝒰 rfl (fun f _ => by rw [hcnt_exp e f])

lemma mem_IrredLe_of_isSmooth {p m : ℕ} [Fact p.Prime] {B f : (ZMod p)[X]}
    (hB : IsSmooth m B) (hf : f ∈ UniqueFactorizationMonoid.normalizedFactors B) :
    f ∈ IrredLe p m := by
  have hfm := monic_of_mem_normalizedFactors hf
  have hfi := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf
  have hfd1 : 1 ≤ f.natDegree := 𝓁.mpr fun h0 => by
    have hunit : IsUnit f := by
      rw [𝔌]
      exact (𝓢 hfi.ne_zero).trans (by simp [h0])
    exact hfi.not_isUnit hunit
  exact mem_IrredLe.mpr ⟨hfm, hfd1, (hB.2 f hf).2, hfi, (hB.2 f hf).1⟩

lemma natDegree_eq_sum_count_of_isSmooth {p m : ℕ} [Fact p.Prime] {B : (ZMod p)[X]}
    (hB : IsSmooth m B) :
    B.natDegree = ∑ f ∈ IrredLe p m,
      (UniqueFactorizationMonoid.normalizedFactors B).count f * f.natDegree := by
  have hprod : B = ∏ f ∈ IrredLe p m, f ^ ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
    conv_lhs => rw [← normalizedFactors_prod_of_monic hB.1]
    have h1 : ∏ f ∈ IrredLe p m, f ^ ((UniqueFactorizationMonoid.normalizedFactors B).count f) =
        (∑ f ∈ IrredLe p m, 𝒽 ((UniqueFactorizationMonoid.normalizedFactors B).count f) f).prod := by
      rw [𝔈]; exact 𝒰 rfl (fun f _ => by simp)
    rw [h1]
    congr 1
    ext J
    rw [𝓶]
    by_cases hJ : J ∈ IrredLe p m
    · rw [𝒶 J]
      · simp
      · intro f _ hne; rw [𝒴, if_neg hne]
      · intro h; exact absurd hJ h
    · have h0 : (UniqueFactorizationMonoid.normalizedFactors B).count J = 0 :=
        𝔏.mpr (fun hmem => hJ (mem_IrredLe_of_isSmooth hB hmem))
      rw [h0]
      symm
      apply 𝓧
      intro f hf
      rw [𝒴, if_neg (fun (h : f = J) => hJ (h ▸ hf))]
  conv_lhs => rw [hprod]
  rw [𝔅 _ _ (fun f hf => pow_ne_zero _ (mem_IrredLe.mp hf).1.ne_zero)]
  apply 𝒠 rfl
  intro f _
  rw [𝔨]

lemma exists_smooth_divisor_near {p m K : ℕ} [Fact p.Prime] {S : (ZMod p)[X]}
    (hS : IsSmooth m S) (hdeg : K < S.natDegree) :
    ∃ D : (ZMod p)[X], IsSmooth m D ∧ D ∣ S ∧ K < D.natDegree + m ∧ D.natDegree ≤ K := by
  let cands := (monicDivisors S).filter (fun D => D.natDegree ≤ K)
  have h1_mem : (1 : (ZMod p)[X]) ∈ cands := by
    rw [𝒜, mem_monicDivisors hS.1]
    exact ⟨⟨monic_one, one_dvd S⟩, by simp⟩
  have hne : cands.Nonempty := ⟨1, h1_mem⟩
  obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image cands 𝔕 hne
  rcases 𝒜.mp hDmem with ⟨hDdiv, hDle⟩
  rcases (mem_monicDivisors hS.1).mp hDdiv with ⟨hDm, ⟨Q, hQ⟩⟩
  have hQne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hS.1.ne_zero)
  have hQm : Q.Monic := by
    have hlc := hS.1.leadingCoeff
    rw [hQ, 𝓍, hDm.leadingCoeff, one_mul] at hlc
    exact hlc
  have hQdeg_pos : 0 < Q.natDegree := by
    have hSdeg : S.natDegree = D.natDegree + Q.natDegree := by
      rw [hQ, 𝒲 hDm.ne_zero hQne]
    omega
  have hQ_nf_ne : UniqueFactorizationMonoid.normalizedFactors Q ≠ 0 := by
    intro h0
    have hQ1 : Q = 1 := by
      have := normalizedFactors_prod_of_monic hQm
      rw [h0, 𝕑] at this
      exact this.symm
    rw [hQ1] at hQdeg_pos; simp at hQdeg_pos
  obtain ⟨I, hI⟩ := Multiset.exists_mem_of_ne_zero hQ_nf_ne
  have hI_S : I ∈ UniqueFactorizationMonoid.normalizedFactors S := by
    rw [hQ, normalizedFactors_mul_of_monic hDm hQm]
    exact 𝔹.mpr (Or.inr hI)
  have hIm := monic_of_mem_normalizedFactors hI
  have hIdeg_le : I.natDegree ≤ m := (hS.2 I hI_S).2
  have hID_dvd : D * I ∣ S := by
    rw [hQ]
    exact mul_dvd_mul_left D (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hI)
  have hID_gt : K < (D * I).natDegree := by
    by_contra hle
    push Not at hle
    have hID_mem : D * I ∈ cands := by
      rw [𝒜, mem_monicDivisors hS.1]
      exact ⟨⟨hDm.mul hIm, hID_dvd⟩, hle⟩
    have hmax := hDmax (D * I) hID_mem
    rw [𝒲 hDm.ne_zero hIm.ne_zero] at hmax
    have hIdeg_pos : 1 ≤ I.natDegree := (mem_IrredLe.mp (mem_IrredLe_of_isSmooth hS hI_S)).2.1
    omega
  have hD_smooth : IsSmooth m D := by
    refine ⟨hDm, fun f hf => hS.2 f ?_⟩
    rw [hQ, normalizedFactors_mul_of_monic hDm hQm]
    exact 𝔹.mpr (Or.inl hf)
  rw [𝒲 hDm.ne_zero hIm.ne_zero] at hID_gt
  exact ⟨D, hD_smooth, ⟨Q, hQ⟩, by omega, hDle⟩

lemma prob_deg_smoothPart_gt_le {M n m : ℕ} (i₀ : Fin 4) {C u : ℝ}
    (hC : 1 ≤ C) (hmC : 4 * C ≤ (m : ℝ)) (hu : 2 ≤ u) :
    prob M n (fun a => u * (m : ℝ) < ((smoothPart m (A_mod (p4 i₀) a)).natDegree : ℝ)) ≤ 𝒞 (𝒞 C + C + 23) * (m : ℝ) * 𝒞 (-C * u) +
        deltaP4 M n ⌊u * (m : ℝ)⌋₊ := by
  set p := p4 i₀
  set K := ⌊u * (m : ℝ)⌋₊
  have hm_pos : 1 ≤ m := by
    have : (4 : ℝ) ≤ m := by linarith
    exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hm_rpos : (0 : ℝ) < m := 𝒾.mpr hm_pos
  set S := (MonicPolyLe p K).filter (fun D => IsSmooth m D ∧ (u - 1) * (m : ℝ) < (D.natDegree : ℝ))
  have hsub_ev : ∀ a ∈ sampleSpace M n,
      u * (m : ℝ) < ((smoothPart m (A_mod p a)).natDegree : ℝ) →
      ∃ D ∈ S, D ∣ A_mod p a := by
    intro a _ hgt
    have hKlt : K < (smoothPart m (A_mod p a)).natDegree := by
      have hKle : (K : ℝ) ≤ u * (m : ℝ) := 𝔬 (by positivity)
      exact_mod_cast lt_of_le_of_lt hKle hgt
    obtain ⟨D, hDs, hDdvd, hDnear, hDle⟩ :=
      exists_smooth_divisor_near (isSmooth_smoothPart m (A_mod p a)) hKlt
    have hD_dvd_A : D ∣ A_mod p a := by
      calc D ∣ smoothPart m (A_mod p a) := hDdvd
        _ ∣ A_mod p a := by
            have hmul := smoothPart_mul_roughPart m (A_mod_monic p a)
            exact ⟨roughPart m (A_mod p a), hmul.symm⟩
    have hDgt : (u - 1) * (m : ℝ) < (D.natDegree : ℝ) := by
      have h1 : u * (m : ℝ) < (K : ℝ) + 1 := 𝔚 _
      have h2 : (K : ℝ) + 1 ≤ (D.natDegree : ℝ) + (m : ℝ) := by exact_mod_cast hDnear
      linarith
    exact ⟨D, 𝒜.mpr ⟨mem_MonicPolyLe.mpr ⟨hDs.1, hDle⟩, hDs, hDgt⟩, hD_dvd_A⟩
  have hunion : prob M n (fun a => u * (m : ℝ) < ((smoothPart m (A_mod p a)).natDegree : ℝ)) ≤
      ∑ D ∈ S, prob M n (fun a => D ∣ A_mod p a) :=
    (prob_mono M n hsub_ev).trans (prob_bUnion_le M n S (fun D a => D ∣ A_mod p a))
  have herr_split : ∑ D ∈ S, prob M n (fun a => D ∣ A_mod p a) ≤
      (∑ D ∈ S, 1 / normP p D) + deltaP4 M n K := by
    have htri : ∑ D ∈ S, prob M n (fun a => D ∣ A_mod p a) ≤
        (∑ D ∈ S, 1 / normP p D) +
        ∑ D ∈ S, |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := by
      rw [← 𝓇]
      apply 𝒥
      intro D _
      linarith [le_abs_self (prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D)]
    have hS_ok : ∀ D ∈ S, D.Monic ∧ D.natDegree ≤ K ∧ D.coeff 0 ≠ 0 := by
      intro D hD
      rcases 𝒜.mp hD with ⟨hDM, hDs, _⟩
      exact ⟨hDs.1, (mem_MonicPolyLe.mp hDM).2, coeff_zero_ne_of_isSmooth hDs⟩
    linarith [sum_abs_prob_sub_inv_norm_single_le_deltaP4 M n K i₀ S hS_ok]
  have hrankin : ∑ D ∈ S, 1 / normP p D ≤ 𝒞 (-C * (u - 1)) * ∑ D ∈ S, 𝒞 (C * (D.natDegree : ℝ) / (m : ℝ)) / normP p D := by
    rw [𝒪]
    apply 𝒥
    intro D hD
    have hDgt : (u - 1) * (m : ℝ) < (D.natDegree : ℝ) := (𝒜.mp hD).2.2
    have hexp_ge : 1 ≤ 𝒞 (-C * (u - 1)) * 𝒞 (C * (D.natDegree : ℝ) / (m : ℝ)) := by
      rw [← 𝓒, Real.one_le_exp_iff]
      have hdiv : u - 1 < (D.natDegree : ℝ) / (m : ℝ) := (lt_div_iff₀ hm_rpos).mpr hDgt
      have hmul_div : C * (D.natDegree : ℝ) / (m : ℝ) = C * ((D.natDegree : ℝ) / (m : ℝ)) := mul_div_assoc _ _ _
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (div_nonneg zero_le_one (normP_nonneg D))
    have hrew : 𝒞 (-C * (u - 1)) * 𝒞 (C * (D.natDegree : ℝ) / (m : ℝ)) * (1 / normP p D) = 𝒞 (-C * (u - 1)) * (𝒞 (C * (D.natDegree : ℝ) / (m : ℝ)) / normP p D) := by ring
    linarith
  let w_pp : (ZMod p)[X] → ℕ → ℝ := fun f k =>
    (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ k
  have hratio_lt : ∀ f ∈ IrredLe p m, 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f ≤ (3 / 4 : ℝ) := by
    intro f hf
    have hd1 : 1 ≤ f.natDegree := (mem_IrredLe.mp hf).2.1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hbase : 𝒞 (C / (m : ℝ)) / (p : ℝ) ≤ 3 / 4 := by
      have hcm : C / (m : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hm_rpos]; linarith
      have hexp14 : 𝒞 (C / (m : ℝ)) ≤ 𝒞 (1 / 4 : ℝ) := 𝓋.mpr hcm
      have hexp_lt : 𝒞 (1 / 4 : ℝ) ≤ 3 / 2 := by
        have h4 : (𝒞 (1 / 4 : ℝ)) ^ 4 = 𝒞 1 := by
          rw [← 𝒯]; norm_num
        have he3 : 𝒞 1 < 3 := lt_trans 𝓬 (by norm_num)
        nlinarith [𝒺 (1 / 4 : ℝ), sq_nonneg ((𝒞 (1 / 4 : ℝ)) ^ 2 - 9 / 4)]
      calc 𝒞 (C / (m : ℝ)) / (p : ℝ)
          ≤ (3 / 2) / 2 := div_le_div₀ (by norm_num) (hexp14.trans hexp_lt) (by norm_num) hp2
        _ = 3 / 4 := by norm_num
    have hpow_eq : 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f =
        (𝒞 (C / (m : ℝ)) / (p : ℝ)) ^ f.natDegree := by
      rw [div_pow, ← 𝒯, normP]; congr 2; ring
    rw [hpow_eq]
    calc (𝒞 (C / (m : ℝ)) / (p : ℝ)) ^ f.natDegree
        ≤ (3 / 4 : ℝ) ^ f.natDegree := pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ (3 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd1
      _ = 3 / 4 := pow_one _
  let U : (ZMod p)[X] → ℝ := fun f => (1 - 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f)⁻¹
  have heuler := sum_weighted_smooth_le_euler_prod (IrredLe p m)
    (fun f hf => ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1, (mem_IrredLe.mp hf).2.1⟩)
    S (fun D hD => ⟨(𝒜.mp hD).2.1.1, fun f hf => mem_IrredLe_of_isSmooth (𝒜.mp hD).2.1 hf⟩)
    w_pp (fun _ _ => pow_zero _) (fun f _ k => pow_nonneg (div_nonneg (𝒺 _).le (normP_nonneg f)) k)
    U (fun f hf N => by
      have hx1 : 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f < 1 :=
        lt_of_le_of_lt (hratio_lt f hf) (by norm_num)
      dsimp only [w_pp, U]
      rw [geom_sum_eq hx1.ne, inv_eq_one_div]
      have hsub_pos : 0 < 1 - 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f := by linarith
      have hrew : ((𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ (N + 1) - 1) /
          (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f - 1) =
          (1 - (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ (N + 1)) /
          (1 - 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hrew]
      have hpow_nn : 0 ≤ (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ (N + 1) :=
        pow_nonneg (div_nonneg (𝒺 _).le (normP_nonneg f)) (N + 1)
      exact div_le_div_of_nonneg_right (by linarith) hsub_pos.le)
  have hwt_eq : ∑ D ∈ S, 𝒞 (C * (D.natDegree : ℝ) / (m : ℝ)) / normP p D =
      ∑ D ∈ S, ∏ f ∈ IrredLe p m, w_pp f ((UniqueFactorizationMonoid.normalizedFactors D).count f) := by
    apply 𝒠 rfl
    intro D hD
    have hDs : IsSmooth m D := (𝒜.mp hD).2.1
    have hdeg_eq := natDegree_eq_sum_count_of_isSmooth hDs
    have hnum : 𝒞 (C * (D.natDegree : ℝ) / (m : ℝ)) =
        ∏ f ∈ IrredLe p m, (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ))) ^
          ((UniqueFactorizationMonoid.normalizedFactors D).count f) := by
      rw [hdeg_eq, ł, 𝒪, 𝔔, 𝕬]
      apply 𝒰 rfl
      intro f _
      rw [← 𝒯]; congr 1; push_cast; ring
    have hden : normP p D =
        ∏ f ∈ IrredLe p m, (normP p f) ^ ((UniqueFactorizationMonoid.normalizedFactors D).count f) := by
      rw [normP, hdeg_eq, ← 𝕗]
      apply 𝒰 rfl
      intro f _
      rw [normP, ← pow_mul, mul_comm]
    rw [hnum, hden, ← 𝔎]
    exact 𝒰 rfl (fun f _ => (div_pow _ _ _).symm)
  have hU_bound : ∏ f ∈ IrredLe p m, U f ≤ 𝒞 (𝒞 C + 23) * (m : ℝ) := by
    have hU_exp : ∀ f ∈ IrredLe p m,
        U f ≤ 𝒞 (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f +
          4 * (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2) := by
      intro f hf
      set x := 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f
      have hx0 : 0 ≤ x := div_nonneg (𝒺 _).le (normP_nonneg f)
      have hx34 : x ≤ 3 / 4 := hratio_lt f hf
      have h1x : 0 < 1 - x := by linarith
      have hinv : U f = 1 / (1 - x) := by simp [U, x, one_div]
      rw [hinv, ← 𝓉 (div_pos one_pos h1x)]
      apply 𝓋.mpr
      have hlog : 𝒝 (1 / (1 - x)) ≤ 1 / (1 - x) - 1 := 𝓚 (div_pos one_pos h1x)
      have halg : 1 / (1 - x) - 1 ≤ x + 4 * x ^ 2 := by
        have h1 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
        rw [h1, div_le_iff₀ h1x]
        nlinarith
      linarith
    have hprod_exp : ∏ f ∈ IrredLe p m, U f ≤ 𝒞 (∑ f ∈ IrredLe p m, 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f +
          4 * ∑ f ∈ IrredLe p m, (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2) := by
      calc ∏ f ∈ IrredLe p m, U f
          ≤ ∏ f ∈ IrredLe p m, 𝒞 (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f +
              4 * (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2) := 𝓃 (fun f hf => inv_nonneg.mpr (by linarith [hratio_lt f hf])) hU_exp
        _ = 𝒞 (∑ f ∈ IrredLe p m, (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f +
              4 * (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2)) := (𝕬 _ _).symm
        _ = _ := by rw [𝓇, 𝒪]
    have hsum1 : ∑ f ∈ IrredLe p m, 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f ≤ 𝒝 m + 𝒞 C := by
      have hsub : IrredLe p m ⊆ IrredLeAll p m := 𝓦 _ _
      calc ∑ f ∈ IrredLe p m, 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f
          ≤ ∑ f ∈ IrredLeAll p m, 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f := 𝒭 hsub (fun f _ _ => div_nonneg (𝒺 _).le (normP_nonneg f))
        _ = ∑ d ∈ 𝒵 1 m, ∑ f ∈ IrredPoly p d, 𝒞 (C * (d : ℝ) / (m : ℝ)) / normP p f := by
            rw [IrredLeAll, 𝓽]
            · apply 𝒠 rfl; intro d _
              exact 𝒠 rfl (fun f hf => by rw [(mem_IrredPoly.mp hf).2.1])
            · intro d₁ _ d₂ _ hne
              change Disjoint (IrredPoly p d₁) (IrredPoly p d₂)
              rw [𝓖]
              intro f h1 h2; exact hne ((mem_IrredPoly.mp h1).2.1.symm.trans (mem_IrredPoly.mp h2).2.1)
        _ ≤ ∑ d ∈ 𝒵 1 m, 𝒞 (C * (d : ℝ) / (m : ℝ)) / (d : ℝ) := by
            apply 𝒥; intro d hd
            have h1 : ∑ f ∈ IrredPoly p d, 𝒞 (C * (d : ℝ) / (m : ℝ)) / normP p f = 𝒞 (C * (d : ℝ) / (m : ℝ)) * ∑ f ∈ IrredPoly p d, 1 / normP p f := by
              rw [𝒪]; exact 𝒠 rfl (fun f _ => by ring)
            rw [h1]
            have hmul := mul_le_mul_of_nonneg_left (sum_inv_normP_IrredPoly_le p d (𝓂.mp hd).1)
              (𝒺 (C * (d : ℝ) / (m : ℝ))).le
            rwa [mul_one_div] at hmul
        _ ≤ ∑ d ∈ 𝒵 1 m, ((1 : ℝ) / (d : ℝ) + (𝒞 C - 1) / (m : ℝ)) := by
            apply 𝒥; intro d hd
            have hd1 : 1 ≤ d := (𝓂.mp hd).1
            have hdm : d ≤ m := (𝓂.mp hd).2
            have hd_pos : (0 : ℝ) < d := 𝒾.mpr hd1
            have ht0 : 0 ≤ (d : ℝ) / (m : ℝ) := by positivity
            have ht1 : (d : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_rpos).mpr (by exact_mod_cast hdm)
            have hconv := convexOn_exp.2 (𝖈 (0 : ℝ)) (𝖈 C)
              (show 0 ≤ 1 - (d : ℝ) / (m : ℝ) by linarith) ht0 (by ring)
            simp only [smul_eq_mul, mul_zero, zero_add, Ļ, mul_one] at hconv
            have harg : (d : ℝ) / (m : ℝ) * C = C * (d : ℝ) / (m : ℝ) := by ring
            rw [harg] at hconv
            have hdiv := div_le_div_of_nonneg_right hconv hd_pos.le
            have hrhs_eq : (1 - (d : ℝ) / (m : ℝ) + (d : ℝ) / (m : ℝ) * 𝒞 C) / (d : ℝ) =
                1 / (d : ℝ) + (𝒞 C - 1) / (m : ℝ) := by field_simp; ring
            linarith
        _ = (∑ d ∈ 𝒵 1 m, (1 : ℝ) / (d : ℝ)) + (𝒞 C - 1) := by
            rw [𝓇, 𝒼, Ě, 𝖃, nsmul_eq_mul]
            field_simp
        _ ≤ (1 + 𝒝 m) + (𝒞 C - 1) := by linarith [harmonic_le_one_add_log m hm_pos]
        _ = 𝒝 m + 𝒞 C := by ring
    have hsum2 : 4 * ∑ f ∈ IrredLe p m, (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2 ≤ 23 := by
      have hsub : IrredLe p m ⊆ IrredLeAll p m := 𝓦 _ _
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hbase2 : 𝒞 (2 * C / (m : ℝ)) / (p : ℝ) ≤ 17 / 20 := by
        have hcm : 2 * C / (m : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hm_rpos]; linarith
        have hexp12 : 𝒞 (2 * C / (m : ℝ)) ≤ 𝒞 (1 / 2 : ℝ) := 𝓋.mpr hcm
        have hexp_lt : 𝒞 (1 / 2 : ℝ) ≤ 17 / 10 := by
          have h2 : (𝒞 (1 / 2 : ℝ)) ^ 2 = 𝒞 1 := by rw [← 𝒯]; norm_num
          have he : 𝒞 1 < 2.72 := lt_trans 𝓬 (by norm_num)
          nlinarith [𝒺 (1 / 2 : ℝ)]
        calc 𝒞 (2 * C / (m : ℝ)) / (p : ℝ)
            ≤ (17 / 10) / 2 := div_le_div₀ (by norm_num) (hexp12.trans hexp_lt) (by norm_num) hp2
          _ = 17 / 20 := by norm_num
      have hsum_le : ∑ f ∈ IrredLe p m, (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2 ≤
          ∑ d ∈ 𝒵 1 m, (17 / 20 : ℝ) ^ d := by
        calc ∑ f ∈ IrredLe p m, (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2
            ≤ ∑ f ∈ IrredLeAll p m, (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2 := 𝒭 hsub (fun f _ _ => sq_nonneg _)
          _ = ∑ d ∈ 𝒵 1 m, ∑ f ∈ IrredPoly p d, (𝒞 (C * (d : ℝ) / (m : ℝ)) / normP p f) ^ 2 := by
              rw [IrredLeAll, 𝓽]
              · apply 𝒠 rfl; intro d _
                exact 𝒠 rfl (fun f hf => by rw [(mem_IrredPoly.mp hf).2.1])
              · intro d₁ _ d₂ _ hne
                change Disjoint (IrredPoly p d₁) (IrredPoly p d₂)
                rw [𝓖]
                intro f h1 h2; exact hne ((mem_IrredPoly.mp h1).2.1.symm.trans (mem_IrredPoly.mp h2).2.1)
          _ ≤ ∑ d ∈ 𝒵 1 m, (17 / 20 : ℝ) ^ d := by
              apply 𝒥; intro d hd
              have hd1 : 1 ≤ d := (𝓂.mp hd).1
              have hpd : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (by linarith) d
              have h1 : ∑ f ∈ IrredPoly p d, (𝒞 (C * (d : ℝ) / (m : ℝ)) / normP p f) ^ 2 =
                  ((IrredPoly p d).card : ℝ) * ((𝒞 (C * (d : ℝ) / (m : ℝ))) ^ 2 / ((p : ℝ) ^ d) ^ 2) := by
                rw [← nsmul_eq_mul, ← 𝒼]
                apply 𝒠 rfl; intro f hf
                rw [div_pow, normP, (mem_IrredPoly.mp hf).2.1]
              rw [h1]
              have hc := card_IrredPoly_le p d hd1
              have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
              have hpow2 : (𝒞 (C * (d : ℝ) / (m : ℝ))) ^ 2 / (p : ℝ) ^ d =
                  (𝒞 (2 * C / (m : ℝ)) / (p : ℝ)) ^ d := by
                rw [div_pow, ← 𝒯, ← 𝒯]; congr 2; push_cast; ring
              calc ((IrredPoly p d).card : ℝ) * ((𝒞 (C * (d : ℝ) / (m : ℝ))) ^ 2 / ((p : ℝ) ^ d) ^ 2)
                  ≤ ((p : ℝ) ^ d / (d : ℝ)) * ((𝒞 (C * (d : ℝ) / (m : ℝ))) ^ 2 / ((p : ℝ) ^ d) ^ 2) := by gcongr
                _ = ((𝒞 (C * (d : ℝ) / (m : ℝ))) ^ 2 / (p : ℝ) ^ d) / (d : ℝ) := by field_simp
                _ ≤ ((𝒞 (C * (d : ℝ) / (m : ℝ))) ^ 2 / (p : ℝ) ^ d) / 1 := by gcongr
                _ = (𝒞 (2 * C / (m : ℝ)) / (p : ℝ)) ^ d := by rw [div_one, hpow2]
                _ ≤ (17 / 20 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hbase2 d
      have hgeom : ∑ d ∈ 𝒵 1 m, (17 / 20 : ℝ) ^ d ≤ 17 / 3 := by
        have hstep : ∀ k : ℕ, ∑ d ∈ 𝒵 1 k, (17 / 20 : ℝ) ^ d =
            (17 / 3 : ℝ) * (1 - (17 / 20 : ℝ) ^ k) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hsp : 𝒵 1 (k + 1) = insert (k + 1) (𝒵 1 k) := by
              ext x; simp only [𝓂, 𝓎]; omega
            rw [hsp, 𝔁 (by simp), ih]; ring
        rw [hstep m]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 20) m]
      linarith
    calc ∏ f ∈ IrredLe p m, U f
        ≤ 𝒞 (𝒝 m + 𝒞 C + 23) :=
          hprod_exp.trans (𝓋.mpr (by linarith))
      _ = 𝒞 (𝒞 C + 23) * 𝒞 (𝒝 m) := by rw [← 𝓒]; congr 1; ring
      _ = 𝒞 (𝒞 C + 23) * (m : ℝ) := by rw [𝓉 hm_rpos]
  have hmain : ∑ D ∈ S, 1 / normP p D ≤ 𝒞 (𝒞 C + C + 23) * (m : ℝ) * 𝒞 (-C * u) := by
    calc ∑ D ∈ S, 1 / normP p D
        ≤ 𝒞 (-C * (u - 1)) * (𝒞 (𝒞 C + 23) * (m : ℝ)) := by
          rw [hwt_eq] at hrankin
          exact hrankin.trans (mul_le_mul_of_nonneg_left (heuler.trans hU_bound) (𝒺 _).le)
      _ = 𝒞 (𝒞 C + C + 23) * (m : ℝ) * 𝒞 (-C * u) := by
          calc 𝒞 (-C * (u - 1)) * (𝒞 (𝒞 C + 23) * (m : ℝ))
              = (𝒞 (-C * (u - 1)) * 𝒞 (𝒞 C + 23)) * (m : ℝ) := by ring
            _ = (𝒞 (𝒞 C + C + 23) * 𝒞 (-C * u)) * (m : ℝ) := by
                congr 1; rw [← 𝓒, ← 𝓒]; congr 1; ring
            _ = 𝒞 (𝒞 C + C + 23) * (m : ℝ) * 𝒞 (-C * u) := by ring
  linarith

lemma mem_normalizedFactors_of_monic_dvd {p : ℕ} [Fact p.Prime] {f D : (ZMod p)[X]}
    (hfm : f.Monic) (hfi : Irreducible f) (hDm : D.Monic) (hdvd : f ∣ D) :
    f ∈ UniqueFactorizationMonoid.normalizedFactors D := by
  rcases hdvd with ⟨Q, hQ⟩
  have hQm : Q.Monic := by
    have hlc := hDm.leadingCoeff
    rw [hQ, 𝓍, hfm.leadingCoeff, one_mul] at hlc
    exact hlc
  rw [hQ, normalizedFactors_mul_of_monic hfm hQm,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hfi, hfm.normalize_eq_self]
  exact 𝔹.mpr (Or.inl (Multiset.mem_singleton_self f))

lemma card_factorizations_squarefree_le {p : ℕ} [Fact p.Prime] (D : (ZMod p)[X]) (hD : D.Monic)
    (T : Finset ((ZMod p)[X] × Finset (ZMod p)[X]))
    (hT : ∀ x ∈ T, x.1.Monic ∧ (∀ f ∈ x.2, f.Monic ∧ Irreducible f) ∧ x.1 * (∏ f ∈ x.2, f) = D) :
    T.card ≤ 2 ^ omegaP D := by
  let S := (UniqueFactorizationMonoid.normalizedFactors D).toFinset
  have hmaps : ∀ x ∈ T, x.2 ∈ S.powerset := by
    intro x hx
    rcases hT x hx with ⟨hBm, hIr, hEq⟩
    rw [𝒧]
    intro f hf
    rw [𝒹]
    have hdvd : f ∣ D := by
      rw [← hEq]
      exact (𝓩 (fun g => g) hf).trans (dvd_mul_left _ _)
    exact mem_normalizedFactors_of_monic_dvd (hIr f hf).1 (hIr f hf).2 hD hdvd
  have hinj : ∀ x₁ ∈ T, ∀ x₂ ∈ T, x₁.2 = x₂.2 → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hEq2
    rcases hT x₁ hx₁ with ⟨_, hIr1, hEq1⟩
    rcases hT x₂ hx₂ with ⟨_, _, hEq2'⟩
    have hne : (∏ f ∈ x₁.2, f) ≠ 0 := 𝓿.mpr (fun f hf => (hIr1 f hf).1.ne_zero)
    have hB : x₁.1 = x₂.1 := mul_right_cancel₀ hne (hEq1.trans (hEq2 ▸ hEq2').symm)
    exact Prod.ext hB hEq2
  calc T.card ≤ S.powerset.card := 𝕌 Prod.snd hmaps (fun x₁ hx₁ x₂ hx₂ h => hinj x₁ hx₁ x₂ hx₂ h)
    _ = 2 ^ omegaP D := by rw [Ė, omegaP]

lemma omega_rem_le {M n m K_deg K_tot : ℕ} (i₀ : Fin 4)
    (hm : 200 ≤ m)
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    let p := p4 i₀
    let K := ⌈3 * (1 + 𝒝 m)⌉₊
    let cands (j : ℕ) : Finset ((ZMod p)[X] × (ZMod p)[X]) :=
      ((MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1)).product
        ((IrredPoly p j).filter (fun J => J.coeff 0 ≠ 0))
      |>.filter (fun BJ => (BJ.1 * BJ.2).natDegree ≤ K_deg)
    let v (j : ℕ) : ℕ := ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 ((j - 1) / 24) : ℕ) : ℝ)⌉₊
    ∑ j ∈ 𝒵 1 m, ∑ BJ ∈ cands j,
        ∑ S ∈ (IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j),
          |prob M n (fun a => BJ.1 * BJ.2 * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (BJ.1 * BJ.2 * ∏ f ∈ S, f)| ≤
      ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
  intro p K cands v
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := 𝒾.mpr hm_pos
  have hlogm_ge : (5 : ℝ) ≤ 𝒝 m := by
    have h200 : 𝒞 5 ≤ (m : ℝ) := by
      have he : 𝒞 1 < 2.72 := lt_trans 𝓬 (by norm_num)
      have h5 : 𝒞 5 = (𝒞 1) ^ 5 := by rw [← 𝒯]; norm_num
      have hlt : (2.72 : ℝ) ^ 5 < 200 := by norm_num
      have hpow : (𝒞 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (𝒺 1).le (by norm_num)
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (5 : ℝ) = 𝒝 (𝒞 5) := (𝔩 5).symm
      _ ≤ 𝒝 m := 𝓀 (𝒺 5) h200
  have hK_ge1 : 1 ≤ K := 𝓁.mpr fun h => by
    have hle : 3 * (1 + 𝒝 m) ≤ (K : ℝ) := 𝔘 _
    rw [h, 𝔛] at hle; linarith
  have hRem_j : ∀ j ∈ 𝒵 1 m,
      ∑ BJ ∈ cands j, ∑ S ∈ (IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j),
        |prob M n (fun a => BJ.1 * BJ.2 * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (BJ.1 * BJ.2 * ∏ f ∈ S, f)| ≤
      ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := by
    intro j hj
    have hjm : j ≤ m := (𝓂.mp hj).2
    let Pj := (cands j).product ((IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j))
    let toD : ((ZMod p)[X] × (ZMod p)[X]) × Finset (ZMod p)[X] → (ZMod p)[X] :=
      fun x => x.1.1 * x.1.2 * ∏ f ∈ x.2, f
    rw [← 𝔄]
    have hfiber' : ∑ x ∈ Pj, |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)| =
        ∑ D ∈ Pj.image toD, ((Pj.filter (fun x => toD x = D)).card : ℝ) *
          |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := by
      rw [← 𝔺 (g := toD) (fun x hx => 𝔱 toD hx)]
      apply 𝒠 rfl; intro D _
      calc ∑ x ∈ Pj.filter (fun x => toD x = D), |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)|
          = ∑ _x ∈ Pj.filter (fun x => toD x = D), |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := 𝒠 rfl (fun x hx => by rw [(𝒜.mp hx).2])
        _ = _ := by rw [𝒼, nsmul_eq_mul]
    change ∑ x ∈ Pj, |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)| ≤ _
    rw [hfiber']
    have hcard_fiber : ∀ D ∈ Pj.image toD, ((Pj.filter (fun x => toD x = D)).card : ℝ) ≤ (2 * m : ℝ) ^ 7 := by
      intro D hD
      rcases 𝒳.mp hD with ⟨x0, hx0, rfl⟩
      have hx0_p := 𝒱.mp hx0
      have hx0_BJ := 𝒱.mp (𝒜.mp hx0_p.1).1
      have hB0_m : x0.1.1.Monic := (𝒜.mp hx0_BJ.1).2.1.1
      have hB0_om : omegaP x0.1.1 = K - 1 := (𝒜.mp hx0_BJ.1).2.2
      have hJ0_m : x0.1.2.Monic := (mem_IrredPoly.mp (𝒜.mp hx0_BJ.2).1).1
      have hJ0_i : Irreducible x0.1.2 := (mem_IrredPoly.mp (𝒜.mp hx0_BJ.2).1).2.2
      have hS0_p := 𝒜.mp hx0_p.2
      have hS0_ir : ∀ f ∈ x0.2, f.Monic ∧ Irreducible f := fun f hf =>
        ⟨(mem_IrredLe.mp (𝒧.mp hS0_p.1 hf)).1,
         (mem_IrredLe.mp (𝒧.mp hS0_p.1 hf)).2.2.2.1⟩
      have hG0_m : (∏ f ∈ x0.2, f).Monic := monic_prod_of_monic _ _ (fun f hf => (hS0_ir f hf).1)
      have hD_m : (toD x0).Monic := (hB0_m.mul hJ0_m).mul hG0_m
      have hom_J0 : omegaP x0.1.2 = 1 := by
        unfold omegaP
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hJ0_i, hJ0_m.normalize_eq_self]
        simp
      have hom_G0 : omegaP (∏ f ∈ x0.2, f) ≤ x0.2.card := by
        unfold omegaP
        have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ f ∈ x0.2, f) = x0.2.val := by
          rw [𝔞, 𝕟]
          exact normalizedFactors_of_monic_prod x0.2.val (fun f hf => hS0_ir f hf)
        rw [hnf]
        exact 𝕖 x0.2.val
      have hom_D_le : omegaP (toD x0) ≤ K + 2 * v j := by
        change omegaP (x0.1.1 * x0.1.2 * ∏ f ∈ x0.2, f) ≤ K + 2 * v j
        have h1 := omegaP_mul_le (hB0_m.mul hJ0_m) hG0_m
        have h2 := omegaP_mul_le hB0_m hJ0_m
        omega
      have hfib_le : (Pj.filter (fun x => toD x = toD x0)).card ≤ omegaP (toD x0) * 2 ^ omegaP (toD x0) := by
        let nfD := (UniqueFactorizationMonoid.normalizedFactors (toD x0)).toFinset
        let mapJS : (((ZMod p)[X] × (ZMod p)[X]) × Finset (ZMod p)[X]) → (ZMod p)[X] × Finset (ZMod p)[X] :=
          fun x => (x.1.2, x.2)
        have hinj : 𝕼 mapJS (Pj.filter (fun x => toD x = toD x0)) := by
          intro x₁ hx₁ x₂ hx₂ hEq
          have h1 := (𝒜.mp hx₁).1
          have h2 := (𝒜.mp hx₂).1
          have heq1 := (𝒜.mp hx₁).2
          have heq2 := (𝒜.mp hx₂).2
          change (x₁.1.2, x₁.2) = (x₂.1.2, x₂.2) at hEq
          rcases Prod.mk.inj hEq with ⟨hJeq, hSeq⟩
          have hJ1m : x₁.1.2.Monic := (mem_IrredPoly.mp (𝒜.mp (𝒱.mp (𝒜.mp (𝒱.mp h1).1).1).2).1).1
          have hG1m : (∏ f ∈ x₁.2, f).Monic := monic_prod_of_monic _ _ (fun f hf =>
            (mem_IrredLe.mp (𝒧.mp (𝒜.mp (𝒱.mp h1).2).1 hf)).1)
          have hne : (x₁.1.2 * ∏ f ∈ x₁.2, f) ≠ 0 := (hJ1m.mul hG1m).ne_zero
          have hBeq : x₁.1.1 = x₂.1.1 := mul_right_cancel₀ hne (by
            calc x₁.1.1 * (x₁.1.2 * ∏ f ∈ x₁.2, f) = toD x₁ := (mul_assoc _ _ _).symm
              _ = toD x₂ := heq1.trans heq2.symm
              _ = x₂.1.1 * (x₁.1.2 * ∏ f ∈ x₁.2, f) := by change x₂.1.1 * x₂.1.2 * ∏ f ∈ x₂.2, f = _; rw [← hJeq, ← hSeq]; exact mul_assoc _ _ _)
          exact Prod.ext (Prod.ext hBeq hJeq) hSeq
        have hmaps : ∀ x ∈ Pj.filter (fun x => toD x = toD x0), mapJS x ∈ nfD.product nfD.powerset := by
          intro x hx
          rcases 𝒜.mp hx with ⟨hxP, hxEq⟩
          have hxp := 𝒱.mp hxP
          have hxBJ := 𝒱.mp (𝒜.mp hxp.1).1
          have hJm : x.1.2.Monic := (mem_IrredPoly.mp (𝒜.mp hxBJ.2).1).1
          have hJi : Irreducible x.1.2 := (mem_IrredPoly.mp (𝒜.mp hxBJ.2).1).2.2
          refine 𝒱.mpr ⟨?_, ?_⟩
          · rw [𝒹]
            have hdvd : x.1.2 ∣ toD x0 := by rw [← hxEq]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
            exact mem_normalizedFactors_of_monic_dvd hJm hJi hD_m hdvd
          · rw [𝒧]
            intro f hf
            rw [𝒹]
            have hfm := (mem_IrredLe.mp (𝒧.mp (𝒜.mp hxp.2).1 hf)).1
            have hfi := (mem_IrredLe.mp (𝒧.mp (𝒜.mp hxp.2).1 hf)).2.2.2.1
            have hdvd : f ∣ toD x0 := by rw [← hxEq]; exact (𝓩 (fun g => g) hf).trans (dvd_mul_left _ _)
            exact mem_normalizedFactors_of_monic_dvd hfm hfi hD_m hdvd
        calc (Pj.filter (fun x => toD x = toD x0)).card
            ≤ (nfD.product nfD.powerset).card := 𝕌 mapJS hmaps hinj
          _ = omegaP (toD x0) * 2 ^ omegaP (toD x0) := by change (nfD ×ˢ nfD.powerset).card = _; rw [Finset.card_product, Ė, omegaP]
      have hom_real : (omegaP (toD x0) : ℝ) ≤ 7 * 𝒝 m + 9 := by
        have hK_lt : (K : ℝ) < 3 * (1 + 𝒝 m) + 1 := 𝓮 (by linarith)
        have hlog_max_nn : 0 ≤ 𝒝 ((max 11 ((j - 1) / 24) : ℕ) : ℝ) := 𝓼 (by exact_mod_cast (le_max_left 11 ((j - 1) / 24) |> le_trans (by omega : 1 ≤ 11)))
        have hv_lt : (v j : ℝ) < 3 / 2 + 2 * 𝒝 ((max 11 ((j - 1) / 24) : ℕ) : ℝ) + 1 := 𝓮 (by linarith)
        have hlog_max : 𝒝 ((max 11 ((j - 1) / 24) : ℕ) : ℝ) ≤ 𝒝 m := 𝓀 (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) (by exact_mod_cast (max_le (by omega) (by omega) : max 11 ((j - 1) / 24) ≤ m))
        have hom_le' : (omegaP (toD x0) : ℝ) ≤ (K : ℝ) + 2 * (v j : ℝ) := by exact_mod_cast hom_D_le
        linarith
      have h2pow : (2 : ℝ) ^ omegaP (toD x0) ≤ 2 ^ 9 * (m : ℝ) ^ 5 := by
        have hlog2 : 𝒝 2 < 0.7 := lt_trans 𝔳 (by norm_num)
        have hrew : (2 : ℝ) ^ omegaP (toD x0) = 𝒞 ((omegaP (toD x0) : ℝ) * 𝒝 2) := by
          rw [𝒯, 𝓉 (by norm_num)]
        have hrhs : (2 : ℝ) ^ 9 * (m : ℝ) ^ 5 = 𝒞 (9 * 𝒝 2 + 5 * 𝒝 m) := by
          rw [𝓒, show (9 : ℝ) * 𝒝 2 = ((9 : ℕ) : ℝ) * 𝒝 2 by norm_num,
            show (5 : ℝ) * 𝒝 m = ((5 : ℕ) : ℝ) * 𝒝 m by norm_num, 𝒯, 𝒯, 𝓉 (by norm_num), 𝓉 hm_rpos]
        rw [hrew, hrhs]
        apply 𝓋.mpr
        nlinarith [𝔝 (by norm_num : (1 : ℝ) < 2)]
      have hom_le_m : (omegaP (toD x0) : ℝ) ≤ (m : ℝ) / 2 := by
        have hlog_ub : 𝒝 m ≤ 6 + (m : ℝ) / 200 := by
          have h1 : 𝒝 ((m : ℝ) / 200) ≤ (m : ℝ) / 200 - 1 := 𝓚 (by positivity)
          rw [ŀ hm_rpos.ne' (by norm_num)] at h1
          have h200 : 𝒝 200 ≤ 6 := by
            have hlt : (200 : ℝ) ≤ 𝒞 6 := by
              have hgt : (2.71 : ℝ) < 𝒞 1 := lt_trans (by norm_num) 𝕛
              have h6 : 𝒞 6 = (𝒞 1) ^ 6 := by rw [← 𝒯]; norm_num
              have hpow : (2.71 : ℝ) ^ 6 < (𝒞 1) ^ 6 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
              have hnum : (200 : ℝ) < (2.71 : ℝ) ^ 6 := by norm_num
              linarith
            calc 𝒝 200 ≤ 𝒝 (𝒞 6) := 𝓀 (by norm_num) hlt
              _ = 6 := 𝔩 6
          linarith
        have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hfib_r : ((Pj.filter (fun x => toD x = toD x0)).card : ℝ) ≤
          (omegaP (toD x0) : ℝ) * (2 : ℝ) ^ omegaP (toD x0) := by exact_mod_cast hfib_le
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      calc ((Pj.filter (fun x => toD x = toD x0)).card : ℝ)
          ≤ (omegaP (toD x0) : ℝ) * (2 : ℝ) ^ omegaP (toD x0) := hfib_r
        _ ≤ ((m : ℝ) / 2) * (2 ^ 9 * (m : ℝ) ^ 5) :=
            mul_le_mul hom_le_m h2pow (by positivity) (by positivity)
        _ = 256 * (m : ℝ) ^ 6 := by ring
        _ ≤ (128 * (m : ℝ)) * (m : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hm_rpos.le 6)
        _ = (2 * m : ℝ) ^ 7 := by ring
    have hImg_ok : ∀ D ∈ Pj.image toD, D.Monic ∧ D.natDegree ≤ K_tot ∧ D.coeff 0 ≠ 0 := by
      intro D hD
      rcases 𝒳.mp hD with ⟨x, hx, rfl⟩
      have hxp := 𝒱.mp hx
      have hxBJ := 𝒱.mp (𝒜.mp hxp.1).1
      have hB_s : IsSmooth j x.1.1 := (𝒜.mp hxBJ.1).2.1
      have hJ_m : x.1.2.Monic := (mem_IrredPoly.mp (𝒜.mp hxBJ.2).1).1
      have hJ_c0 : x.1.2.coeff 0 ≠ 0 := (𝒜.mp hxBJ.2).2
      have hBJ_deg : (x.1.1 * x.1.2).natDegree ≤ K_deg := (𝒜.mp hxp.1).2
      have hS_p := 𝒜.mp hxp.2
      have hS_sub : x.2 ⊆ IrredLe p ((j - 1) / 24) := 𝒧.mp hS_p.1
      have hG_m : (∏ f ∈ x.2, f).Monic := monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hS_sub hf)).1)
      have hG_c0 : (∏ f ∈ x.2, f).coeff 0 ≠ 0 := by
        have hprod_c0 : (∏ f ∈ x.2, f).coeff 0 = ∏ f ∈ x.2, f.coeff 0 := by
          induction x.2 using 𝔿 with
          | empty => simp
          | cons a s ha ih => rw [𝔒, 𝔒, 𝓊, ih]
        rw [hprod_c0]
        exact 𝓿.mpr (fun f hf => (mem_IrredLe.mp (hS_sub hf)).2.2.2.2)
      have hG_deg : (∏ f ∈ x.2, f).natDegree ≤ 2 * v j * ((j - 1) / 24) := by
        rw [𝔅 _ _ (fun f hf => (mem_IrredLe.mp (hS_sub hf)).1.ne_zero)]
        calc ∑ f ∈ x.2, f.natDegree
            ≤ ∑ _f ∈ x.2, ((j - 1) / 24) := 𝒥 (fun f hf => (mem_IrredLe.mp (hS_sub hf)).2.2.1)
          _ = x.2.card * ((j - 1) / 24) := by simp
          _ ≤ 2 * v j * ((j - 1) / 24) := 𝔙 _ hS_p.2
      have hv_le : v j ≤ ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ := by
        apply č
        have h1 : max 11 ((j - 1) / 24) ≤ max 11 (m / 24) := max_le_max le_rfl (𝕎 (by omega))
        have hlog : 𝒝 ((max 11 ((j - 1) / 24) : ℕ) : ℝ) ≤ 𝒝 ((max 11 (m / 24) : ℕ) : ℝ) := 𝓀 (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) (by exact_mod_cast h1)
        linarith
      refine ⟨(hB_s.1.mul hJ_m).mul hG_m, ?_, ?_⟩
      · rw [𝒲 (hB_s.1.mul hJ_m).ne_zero hG_m.ne_zero]
        have hdiv_le : (j - 1) / 24 ≤ m / 24 := 𝕎 (by omega)
        have hmul_le : 2 * v j * ((j - 1) / 24) ≤ 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) := ļ (𝔮 2 hv_le) hdiv_le
        omega
      · rw [𝓊, 𝓊]
        exact mul_ne_zero (mul_ne_zero (coeff_zero_ne_of_isSmooth hB_s) hJ_c0) hG_c0
    calc ∑ D ∈ Pj.image toD, ((Pj.filter (fun x => toD x = D)).card : ℝ) *
            |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D|
        ≤ ∑ D ∈ Pj.image toD, ((2 * m : ℝ) ^ 7) * |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := 𝒥 (fun D hD => mul_le_mul_of_nonneg_right (hcard_fiber D hD) (abs_nonneg _))
      _ = ((2 * m : ℝ) ^ 7) * ∑ D ∈ Pj.image toD, |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| :=
          (𝒪 _ _ _).symm
      _ ≤ ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot :=
          mul_le_mul_of_nonneg_left (sum_abs_prob_sub_inv_norm_single_le_deltaP4 M n K_tot i₀ (Pj.image toD) hImg_ok) (by positivity)
  calc ∑ j ∈ 𝒵 1 m, ∑ BJ ∈ cands j,
          ∑ S ∈ (IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j),
            |prob M n (fun a => BJ.1 * BJ.2 * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (BJ.1 * BJ.2 * ∏ f ∈ S, f)|
      ≤ ∑ _j ∈ 𝒵 1 m, ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := 𝒥 hRem_j
    _ = (m : ℝ) * (((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot) := by
        rw [𝒼, Ě, 𝖃, nsmul_eq_mul]
    _ ≤ ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
        have hnn : 0 ≤ deltaP4 M n K_tot := 𝒿 (fun d _ => 𝒿 (fun c _ => deltaP4Term_nonneg M n K_tot d c))
        have hpow : (m : ℝ) * (2 * m : ℝ) ^ 7 ≤ (2 * m : ℝ) ^ 8 := by
          have : (2 * m : ℝ) ^ 8 = (2 * m : ℝ) * (2 * m : ℝ) ^ 7 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        calc (m : ℝ) * (((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot)
            = ((m : ℝ) * (2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := by ring
          _ ≤ ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := mul_le_mul_of_nonneg_right hpow hnn

lemma prob_omega_smoothPart_ge_three_le {M n m K_deg K_tot : ℕ} (i₀ : Fin 4)
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm : 200 ≤ m)
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    prob M n (fun a => (smoothPart m (A_mod (p4 i₀) a)).natDegree ≤ K_deg ∧
        ⌈3 * (1 + 𝒝 m)⌉₊ ≤ omegaP (smoothPart m (A_mod (p4 i₀) a))) ≤ 𝒞 20 / (m : ℝ) + ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
  set p := p4 i₀
  set K := ⌈3 * (1 + 𝒝 m)⌉₊
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := 𝒾.mpr hm_pos
  have hlogm_ge : (5 : ℝ) ≤ 𝒝 m := by
    have h200 : 𝒞 5 ≤ (m : ℝ) := by
      have he : 𝒞 1 < 2.72 := lt_trans 𝓬 (by norm_num)
      have h5 : 𝒞 5 = (𝒞 1) ^ 5 := by rw [← 𝒯]; norm_num
      have hlt : (2.72 : ℝ) ^ 5 < 200 := by norm_num
      have hpow : (𝒞 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (𝒺 1).le (by norm_num)
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (5 : ℝ) = 𝒝 (𝒞 5) := (𝔩 5).symm
      _ ≤ 𝒝 m := 𝓀 (𝒺 5) h200
  have hK_ge1 : 1 ≤ K := 𝓁.mpr fun h => by
    have hle : 3 * (1 + 𝒝 m) ≤ (K : ℝ) := 𝔘 _
    rw [h, 𝔛] at hle; linarith
  let cands (j : ℕ) : Finset ((ZMod p)[X] × (ZMod p)[X]) :=
    ((MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1)).product
      ((IrredPoly p j).filter (fun J => J.coeff 0 ≠ 0))
    |>.filter (fun BJ => (BJ.1 * BJ.2).natDegree ≤ K_deg)
  have hcover : ∀ a ∈ sampleSpace M n,
      ((smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧ K ≤ omegaP (smoothPart m (A_mod p a))) →
      ∃ j ∈ 𝒵 1 m, ∃ BJ ∈ cands j,
        BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a) := by
    intro a _ ⟨hdeg_le, hom_ge⟩
    let A := A_mod p a
    have hAm : A.Monic := A_mod_monic p a
    let js := (𝒵 1 m).filter (fun j => K ≤ omegaP (smoothPart j A))
    have hjs_ne : js.Nonempty := ⟨m, 𝒜.mpr ⟨𝓂.mpr ⟨hm_pos, le_rfl⟩, hom_ge⟩⟩
    let j := js.min' hjs_ne
    have hj_mem : j ∈ js := Finset.min'_mem js hjs_ne
    have hj_Icc : j ∈ 𝒵 1 m := (𝒜.mp hj_mem).1
    have hj1 : 1 ≤ j := (𝓂.mp hj_Icc).1
    have hjm : j ≤ m := (𝓂.mp hj_Icc).2
    have hj_om : K ≤ omegaP (smoothPart j A) := (𝒜.mp hj_mem).2
    have hprev_lt : omegaP (smoothPart (j - 1) A) < K := by
      by_cases hj1' : j = 1
      · rw [hj1', Nat.sub_self]
        have h0 : smoothPart 0 A = 1 := by
          unfold smoothPart
          have hemp : (UniqueFactorizationMonoid.normalizedFactors A).filter
              (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ 0) = 0 := by
            rw [𝕦]
            intro I hI ⟨_, hle0⟩
            have hIi := UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI
            have hunit : IsUnit I := by
              rw [𝔌]
              exact (𝓢 hIi.ne_zero).trans (by simp [ě hle0])
            exact hIi.not_isUnit hunit
          rw [hemp, 𝕑]
        have : omegaP (smoothPart 0 A) = 0 := by rw [h0, omegaP, UniqueFactorizationMonoid.normalizedFactors_one]; simp
        omega
      · have hj1_mem : j - 1 ∈ 𝒵 1 m := 𝓂.mpr ⟨by omega, by omega⟩
        by_contra hge
        push Not at hge
        have hmin := Finset.min'_le js (j - 1) (𝒜.mpr ⟨hj1_mem, hge⟩)
        omega
    set S_prev := (UniqueFactorizationMonoid.normalizedFactors (smoothPart (j - 1) A)).toFinset
    set S_cur := (UniqueFactorizationMonoid.normalizedFactors (smoothPart j A)).toFinset
    set F_j := S_cur \ S_prev
    have hsub_S : S_prev ⊆ S_cur := by
      intro f hf
      rw [𝒹, normalizedFactors_smoothPart, 𝓔] at hf ⊢
      exact ⟨hf.1, hf.2.1, by omega⟩
    have hprev_card : S_prev.card < K := hprev_lt
    have hcur_card : K ≤ S_cur.card := hj_om
    have hcard_Fj : K - S_prev.card ≤ F_j.card := by
      have hsd : F_j.card = S_cur.card - S_prev.card := Finset.card_sdiff_of_subset hsub_S
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_Fj
    have hTne : T.Nonempty := 𝖍.mp (by omega)
    obtain ⟨J, hJT⟩ := hTne
    let T' := T.erase J
    let nfA := UniqueFactorizationMonoid.normalizedFactors A
    let B := smoothPart (j - 1) A * ∏ f ∈ T', f ^ (nfA.count f)
    have hJ_in_Fj : J ∈ F_j := hTsub hJT
    have hJ_cur : J ∈ S_cur := (𝓭.mp hJ_in_Fj).1
    have hJ_not_prev : J ∉ S_prev := (𝓭.mp hJ_in_Fj).2
    have hJ_nf : J ∈ nfA ∧ J.coeff 0 ≠ 0 ∧ J.natDegree ≤ j := by
      rw [𝒹, normalizedFactors_smoothPart, 𝓔] at hJ_cur
      exact ⟨hJ_cur.1, hJ_cur.2.1, hJ_cur.2.2⟩
    have hJ_deg : J.natDegree = j := by
      by_contra hne
      have hle : J.natDegree ≤ j - 1 := by omega
      apply hJ_not_prev
      rw [𝒹, normalizedFactors_smoothPart, 𝓔]
      exact ⟨hJ_nf.1, hJ_nf.2.1, hle⟩
    have hJ_mem_irred : J ∈ (IrredPoly p j).filter (fun J => J.coeff 0 ≠ 0) := by
      rw [𝒜, mem_IrredPoly]
      exact ⟨⟨monic_of_mem_normalizedFactors hJ_nf.1, hJ_deg,
        UniqueFactorizationMonoid.irreducible_of_normalized_factor J hJ_nf.1⟩, hJ_nf.2.1⟩
    have hT'_sub_Fj : T' ⊆ F_j := (ĝ J T).trans hTsub
    have hB_monic : B.Monic :=
      (smoothPart_monic (j - 1) A).mul (monic_prod_of_monic _ _ (fun f hf => by
        have hfc := (𝓭.mp (hT'_sub_Fj hf)).1
        rw [𝒹, normalizedFactors_smoothPart, 𝓔] at hfc
        exact (monic_of_mem_normalizedFactors hfc.1).pow _))
    have hnf_prod_T' : UniqueFactorizationMonoid.normalizedFactors (∏ f ∈ T', f ^ (nfA.count f)) =
        ∑ f ∈ T', 𝒽 (nfA.count f) f := by
      have h1 : ∏ f ∈ T', f ^ (nfA.count f) = (∑ f ∈ T', 𝒽 (nfA.count f) f).prod := by
        rw [𝔈]; exact 𝒰 rfl (fun f _ => by simp)
      rw [h1]
      apply normalizedFactors_of_monic_prod
      intro I hI
      rcases 𝔤.mp hI with ⟨f, hf, hIf⟩
      rw [𝔊 hIf]
      have hfc := (𝓭.mp (hT'_sub_Fj hf)).1
      rw [𝒹, normalizedFactors_smoothPart, 𝓔] at hfc
      exact ⟨monic_of_mem_normalizedFactors hfc.1, UniqueFactorizationMonoid.irreducible_of_normalized_factor f hfc.1⟩
    have hB_nf : UniqueFactorizationMonoid.normalizedFactors B =
        UniqueFactorizationMonoid.normalizedFactors (smoothPart (j - 1) A) +
        ∑ f ∈ T', 𝒽 (nfA.count f) f := by
      rw [normalizedFactors_mul_of_monic (smoothPart_monic (j - 1) A)
        (monic_prod_of_monic _ _ (fun f hf => by
          have hfc := (𝓭.mp (hT'_sub_Fj hf)).1
          rw [𝒹, normalizedFactors_smoothPart, 𝓔] at hfc
          exact (monic_of_mem_normalizedFactors hfc.1).pow _)), hnf_prod_T']
    have hB_smooth : IsSmooth j B := by
      refine ⟨hB_monic, fun I hI => ?_⟩
      rw [hB_nf, 𝔹] at hI
      rcases hI with hI1 | hI2
      · rw [normalizedFactors_smoothPart, 𝓔] at hI1
        exact ⟨hI1.2.1, by omega⟩
      · rcases 𝔤.mp hI2 with ⟨f, hf, hIf⟩
        rw [𝔊 hIf]
        have hfc := (𝓭.mp (hT'_sub_Fj hf)).1
        rw [𝒹, normalizedFactors_smoothPart, 𝓔] at hfc
        exact hfc.2
    have hB_om : omegaP B = K - 1 := by
      unfold omegaP
      rw [hB_nf, 𝕨]
      have htoF : (∑ f ∈ T', 𝒽 (nfA.count f) f).toFinset = T' := by
        ext f
        simp only [𝒹, 𝔤, Multiset.mem_replicate]
        constructor
        · rintro ⟨g, hg, _, rfl⟩; exact hg
        · intro hf
          have hfc := (𝓭.mp (hT'_sub_Fj hf)).1
          rw [𝒹, normalizedFactors_smoothPart, 𝓔] at hfc
          exact ⟨f, hf, 𝔵.mpr hfc.1, rfl⟩
      rw [htoF, Finset.card_union_of_disjoint]
      · rw [𝓡 hJT, hTcard]
        have : S_prev.card = (UniqueFactorizationMonoid.normalizedFactors (smoothPart (j - 1) A)).toFinset.card := rfl
        omega
      · rw [Finset.disjoint_right]
        intro f hf; exact (𝓭.mp (hT'_sub_Fj hf)).2
    have hBJ_dvd_smoothj : B * J ∣ smoothPart j A := by
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (hB_monic.mul (mem_IrredPoly.mp (𝒜.mp hJ_mem_irred).1).1).ne_zero
        (smoothPart_monic j A).ne_zero]
      rw [normalizedFactors_mul_of_monic hB_monic (mem_IrredPoly.mp (𝒜.mp hJ_mem_irred).1).1,
        hB_nf, UniqueFactorizationMonoid.normalizedFactors_irreducible
          (mem_IrredPoly.mp (𝒜.mp hJ_mem_irred).1).2.2,
        (mem_IrredPoly.mp (𝒜.mp hJ_mem_irred).1).1.normalize_eq_self, 𝓷]
      intro f
      simp only [ē, 𝓶, Multiset.count_singleton, normalizedFactors_smoothPart]
      by_cases hf_prev : f ∈ S_prev
      · have hf_notT' : f ∉ T' := fun h => (𝓭.mp (hT'_sub_Fj h)).2 hf_prev
        have hf_neJ : f ≠ J := fun h => hJ_not_prev (h ▸ hf_prev)
        have hsum0 : ∑ g ∈ T', 𝕐 f (𝒽 (nfA.count g) g) = 0 := 𝓧 (fun g hg => by rw [𝒴, if_neg (fun (h : g = f) => hf_notT' (h ▸ hg))])
        rw [hsum0, if_neg hf_neJ, add_zero, add_zero]
        rw [𝒹, normalizedFactors_smoothPart, 𝓔] at hf_prev
        rw [𝔋 ⟨hf_prev.2.1, hf_prev.2.2⟩, 𝔋 ⟨hf_prev.2.1, by omega⟩]
      · have hprev0 : (Multiset.filter (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ j - 1)
            (UniqueFactorizationMonoid.normalizedFactors A)).count f = 0 :=
          𝔏.mpr (fun hmem => hf_prev (𝒹.mpr (by rw [normalizedFactors_smoothPart]; exact hmem)))
        rw [hprev0, zero_add]
        by_cases hfT' : f ∈ T'
        · have hf_neJ : f ≠ J := (𝓗.mp hfT').1
          rw [𝒶 f (fun g _ hne => by rw [𝒴, if_neg hne])
            (fun h => absurd hfT' h), 𝖄, if_neg hf_neJ, add_zero]
          have hfc := (𝓭.mp (hT'_sub_Fj hfT')).1
          rw [𝒹, normalizedFactors_smoothPart, 𝓔] at hfc
          rw [𝔋 ⟨hfc.2.1, hfc.2.2⟩]
        · have hsum0 : ∑ g ∈ T', 𝕐 f (𝒽 (nfA.count g) g) = 0 := 𝓧 (fun g hg => by rw [𝒴, if_neg (fun (h : g = f) => hfT' (h ▸ hg))])
          rw [hsum0, zero_add]
          by_cases hfJ : f = J
          · subst hfJ
            rw [if_pos rfl, 𝔋 ⟨hJ_nf.2.1, hJ_nf.2.2⟩]
            exact 𝓁.mpr (𝔵.mpr hJ_nf.1)
          · rw [if_neg hfJ]; exact 𝕢 _
    have hBJ_dvd_smoothm : B * J ∣ smoothPart m A :=
      hBJ_dvd_smoothj.trans (smoothPart_dvd_smoothPart hjm A)
    have hBJ_deg : (B * J).natDegree ≤ K_deg :=
      (𝒷 hBJ_dvd_smoothm (smoothPart_monic m A).ne_zero).trans hdeg_le
    have hB_deg : B.natDegree ≤ K_deg :=
      (𝒷 (dvd_mul_right B J) (hB_monic.mul (mem_IrredPoly.mp (𝒜.mp hJ_mem_irred).1).1).ne_zero).trans hBJ_deg
    have hBJ_dvd_A : B * J ∣ A := by
      calc B * J ∣ smoothPart m A := hBJ_dvd_smoothm
        _ ∣ A := ⟨roughPart m A, (smoothPart_mul_roughPart m hAm).symm⟩
    have hnot_dvd : ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (B * J * f ∣ A) := by
      intro f hf hdvd
      have hf_deg_lt : f.natDegree ≤ j - 1 := (mem_IrredLe.mp hf).2.2.1.trans (𝔲 _ _)
      have hfc0 : f.coeff 0 ≠ 0 := (mem_IrredLe.mp hf).2.2.2.2
      have hfm : f.Monic := (mem_IrredLe.mp hf).1
      have hfi : Irreducible f := (mem_IrredLe.mp hf).2.2.2.1
      have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        ((hB_monic.mul (mem_IrredPoly.mp (𝒜.mp hJ_mem_irred).1).1).mul hfm).ne_zero hAm.ne_zero).mp hdvd
      have hcnt := 𝓷.mp hle f
      rw [normalizedFactors_mul_of_monic (hB_monic.mul (mem_IrredPoly.mp (𝒜.mp hJ_mem_irred).1).1) hfm,
        normalizedFactors_mul_of_monic hB_monic (mem_IrredPoly.mp (𝒜.mp hJ_mem_irred).1).1,
        hB_nf, UniqueFactorizationMonoid.normalizedFactors_irreducible hfi, hfm.normalize_eq_self] at hcnt
      simp only [ē, Multiset.count_singleton_self, normalizedFactors_smoothPart] at hcnt
      rw [𝔋 ⟨hfc0, hf_deg_lt⟩] at hcnt
      omega
    exact ⟨j, hj_Icc, (B, J),
      𝒜.mpr ⟨𝒱.mpr ⟨𝒜.mpr ⟨mem_MonicPolyLe.mpr ⟨hB_monic, hB_deg⟩, hB_smooth, hB_om⟩, hJ_mem_irred⟩, hBJ_deg⟩,
      hBJ_dvd_A, hnot_dvd⟩
  let v (j : ℕ) : ℕ := ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 ((j - 1) / 24) : ℕ) : ℝ)⌉₊
  have hv_ok : ∀ j : ℕ, 4 * ∑ f ∈ IrredLe p ((j - 1) / 24), 1 / normP p f ≤ (2 * v j + 1 : ℝ) := by
    intro j
    by_cases hj : (j - 1) / 24 = 0
    · have hemp : IrredLe p ((j - 1) / 24) = ∅ := by
        rw [hj]; ext f; simp only [mem_IrredLe, 𝔫, iff_false]; omega
      rw [hemp, 𝖆, mul_zero]; positivity
    · have hsum := sum_inv_normP_IrredLe_le p ((j - 1) / 24) (𝓁.mpr hj)
      have hlog_le : 𝒝 (((j - 1) / 24 : ℕ) : ℝ) ≤ 𝒝 (max (11 : ℝ) (((j - 1) / 24 : ℕ) : ℝ)) := 𝓀 (𝒾.mpr (𝓁.mpr hj)) (le_max_right _ _)
      have hv_ge : (3 : ℝ) / 2 + 2 * 𝒝 ((max 11 ((j - 1) / 24) : ℕ) : ℝ) ≤ (v j : ℝ) := 𝔘 _
      have hcast : max (11 : ℝ) (((j - 1) / 24 : ℕ) : ℝ) = ((max 11 ((j - 1) / 24) : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hcast] at hlog_le
      linarith
  have hstep1 : prob M n (fun a => (smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧ K ≤ omegaP (smoothPart m (A_mod p a))) ≤
      ∑ j ∈ 𝒵 1 m, ∑ BJ ∈ cands j,
        prob M n (fun a => BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a)) := by
    calc _ ≤ prob M n (fun a => ∃ j ∈ 𝒵 1 m, ∃ BJ ∈ cands j,
              BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a)) :=
            prob_mono M n hcover
      _ ≤ ∑ j ∈ 𝒵 1 m, prob M n (fun a => ∃ BJ ∈ cands j,
              BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a)) :=
            prob_bUnion_le M n _ _
      _ ≤ _ := 𝒥 (fun j _ => prob_bUnion_le M n (cands j) _)
  have hsieve_all : ∑ j ∈ 𝒵 1 m, ∑ BJ ∈ cands j,
        prob M n (fun a => BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a)) ≤
      (∑ j ∈ 𝒵 1 m, ∑ BJ ∈ cands j,
        (2 / normP p (BJ.1 * BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f)) +
      (∑ j ∈ 𝒵 1 m, ∑ BJ ∈ cands j,
        ∑ S ∈ (IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j),
          |prob M n (fun a => BJ.1 * BJ.2 * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (BJ.1 * BJ.2 * ∏ f ∈ S, f)|) := by
    rw [← 𝓇]
    apply 𝒥; intro j _
    rw [← 𝓇]
    apply 𝒥; intro BJ hBJ
    have hBJm : (BJ.1 * BJ.2).Monic := by
      have hp := 𝒱.mp (𝒜.mp hBJ).1
      exact (𝒜.mp hp.1).2.1.1.mul (mem_IrredPoly.mp (𝒜.mp hp.2).1).1
    exact brun_sieve_single hM hn hBJm (IrredLe p ((j - 1) / 24)) 𝕱 (hv_ok j)
  have hMain : ∑ j ∈ 𝒵 1 m, ∑ BJ ∈ cands j,
        (2 / normP p (BJ.1 * BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f) ≤ 𝒞 20 / (m : ℝ) := by
    have hprod_j : ∀ j ∈ 𝒵 1 m,
        ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f) ≤ 48 / (j : ℝ) := by
      intro j hj
      have hj1 : 1 ≤ j := (𝓂.mp hj).1
      have h1 := prod_one_sub_inv_normP_le p ((j - 1) / 24)
      have h2 : (j : ℝ) ≤ 24 * (((j - 1) / 24 : ℕ) + 1 : ℝ) := by
        have : j ≤ 24 * ((j - 1) / 24 + 1) := by omega
        exact_mod_cast this
      have hjpos : (0 : ℝ) < j := 𝒾.mpr hj1
      have hdpos : (0 : ℝ) < (((j - 1) / 24 : ℕ) + 1 : ℝ) := by positivity
      calc _ ≤ 2 / (((j - 1) / 24 : ℕ) + 1 : ℝ) := h1
        _ ≤ 48 / (j : ℝ) := by rw [div_le_div_iff₀ hdpos hjpos]; linarith
    have hsumB_j : ∀ j ∈ 𝒵 1 m,
        ∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B ≤ 𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 3 * 𝒝 j + 11) := by
      intro j hj
      have hj1 : 1 ≤ j := (𝓂.mp hj).1
      set SB := (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1)
      have hrank : ∑ B ∈ SB, 1 / normP p B ≤
          (3 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) * ∑ B ∈ SB, (3 : ℝ) ^ omegaP B / normP p B := by
        rw [𝒪]
        apply 𝒥; intro B hB
        have hom : omegaP B = K - 1 := (𝒜.mp hB).2.2
        rw [hom, zpow_neg, zpow_natCast]
        have h3ne : ((3 : ℝ) ^ (K - 1)) ≠ 0 := by positivity
        field_simp; rfl
      let w_pp : (ZMod p)[X] → ℕ → ℝ := fun f k => if k = 0 then 1 else 3 / (normP p f) ^ k
      let U : (ZMod p)[X] → ℝ := fun f => 1 + 3 / normP p f + 6 / (normP p f) ^ 2
      have heul := sum_weighted_smooth_le_euler_prod (IrredLe p j)
        (fun f hf => ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1, (mem_IrredLe.mp hf).2.1⟩)
        SB (fun B hB => ⟨(𝒜.mp hB).2.1.1, fun f hf => mem_IrredLe_of_isSmooth (𝒜.mp hB).2.1 hf⟩)
        w_pp (fun _ _ => by simp [w_pp])
        (fun f _ k => by dsimp only [w_pp]; split_ifs <;> [norm_num; exact div_nonneg (by norm_num) (pow_nonneg (normP_nonneg f) k)])
        U (fun f hf N => by
          have h2 : (2 : ℝ) ≤ normP p f := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
          have hx0 : 0 ≤ 1 / normP p f := div_nonneg zero_le_one (normP_nonneg f)
          have hx1 : 1 / normP p f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
          have hsplit : ∑ k ∈ 𝒦 (N + 1), w_pp f k =
              1 + 3 * ∑ k ∈ 𝓏 1 (N + 1), (1 / normP p f) ^ k := by
            rw [Finset.sum_range_succ']
            simp only [w_pp, ↓reduceIte, add_comm (1 : ℝ)]
            congr 1
            rw [𝒪]
            refine 𝓱 (fun k _ => k + 1) ?_ ?_ ?_ ?_
            · intro k hk; rw [𝓙]; rw [𝒸] at hk; omega
            · intro a _ b _ h; omega
            · intro b hb; rw [𝓙] at hb; exact ⟨b - 1, 𝒸.mpr (by omega), by omega⟩
            · intro k _; simp [div_eq_mul_inv]
          rw [hsplit]
          have hgeom : ∑ k ∈ 𝓏 1 (N + 1), (1 / normP p f) ^ k ≤
              1 / normP p f + 2 * (1 / normP p f) ^ 2 := by
            have h1 : ∑ k ∈ 𝓏 1 (N + 1), (1 / normP p f) ^ k =
                (∑ k ∈ 𝒦 (N + 1), (1 / normP p f) ^ k) - 1 := by
              rw [Finset.sum_range_eq_add_Ico _ (Ę N)]; simp
            rw [h1, geom_sum_eq (by linarith)]
            have hsub : 0 < 1 - 1 / normP p f := by linarith
            have hrew : ((1 / normP p f) ^ (N + 1) - 1) / (1 / normP p f - 1) - 1 =
                ((1 / normP p f) - (1 / normP p f) ^ (N + 1)) / (1 - 1 / normP p f) := by
              set x := 1 / normP p f
              have hne1 : x - 1 ≠ 0 := by linarith
              have hne2 : 1 - x ≠ 0 := by linarith
              field_simp; ring
            rw [hrew, div_le_iff₀ hsub]
            have hpow_nn : 0 ≤ (1 / normP p f) ^ (N + 1) := pow_nonneg hx0 _
            nlinarith
          have hsq : (1 / normP p f) ^ 2 = 1 / (normP p f) ^ 2 := by simp
          dsimp only [U]
          have hmul3 : 3 * (1 / normP p f + 2 * (1 / normP p f) ^ 2) = 3 / normP p f + 6 / (normP p f) ^ 2 := by rw [hsq]; ring
          linarith)
      have hwt_eq : ∑ B ∈ SB, (3 : ℝ) ^ omegaP B / normP p B =
          ∑ B ∈ SB, ∏ f ∈ IrredLe p j, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
        apply 𝒠 rfl; intro B hB
        have hBs : IsSmooth j B := (𝒜.mp hB).2.1
        have hnum : (3 : ℝ) ^ omegaP B =
            ∏ f ∈ IrredLe p j, if (UniqueFactorizationMonoid.normalizedFactors B).count f = 0 then (1 : ℝ) else 3 := by
          rw [𝕪, 𝔟, one_mul, 𝓑]
          congr 1
          unfold omegaP
          congr 1
          ext f
          simp only [𝒜, 𝒹]
          constructor
          · intro hf; exact ⟨mem_IrredLe_of_isSmooth hBs hf, 𝔵.mpr hf⟩
          · rintro ⟨_, hne⟩; exact 𝔵.mp hne
        have hden : normP p B =
            ∏ f ∈ IrredLe p j, (normP p f) ^ ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
          rw [normP, natDegree_eq_sum_count_of_isSmooth hBs, ← 𝕗]
          exact 𝒰 rfl (fun f _ => by rw [normP, ← pow_mul, mul_comm])
        rw [hnum, hden, ← 𝔎]
        apply 𝒰 rfl; intro f _
        dsimp only [w_pp]
        split_ifs with h0
        · simp [h0]
        · rfl
      have hU_le : ∏ f ∈ IrredLe p j, U f ≤ 𝒞 (3 * (1 + 𝒝 j) + 6) := by
        calc ∏ f ∈ IrredLe p j, U f
            ≤ ∏ f ∈ IrredLe p j, 𝒞 (3 / normP p f + 6 / (normP p f) ^ 2) := 𝓃 (fun f _ => by
                dsimp only [U]
                have h1 : 0 ≤ 3 / normP p f := div_nonneg (by norm_num) (normP_nonneg f)
                have h2 : 0 ≤ 6 / (normP p f) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
                linarith)
                (fun f _ => by dsimp only [U]; linarith [𝔐 (3 / normP p f + 6 / (normP p f) ^ 2)])
          _ = 𝒞 (3 * ∑ f ∈ IrredLe p j, 1 / normP p f + 6 * ∑ f ∈ IrredLe p j, 1 / (normP p f) ^ 2) := by
              rw [← 𝕬, 𝒪, 𝒪, ← 𝓇]
              congr 1; apply 𝒠 rfl; intro f _; ring
          _ ≤ 𝒞 (3 * (1 + 𝒝 j) + 6) := by
              apply 𝓋.mpr
              linarith [sum_inv_normP_IrredLe_le p j hj1, sum_inv_normP_sq_IrredLe_le p j]
      have h3pow : (3 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) ≤ 𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 2) := by
        have hKge : 3 * (1 + 𝒝 m) - 1 ≤ ((K - 1 : ℕ) : ℝ) := by
          have h1 : 3 * (1 + 𝒝 m) ≤ (K : ℝ) := 𝔘 _
          rw [𝕘 hK_ge1, ę]; linarith
        have hrew : (3 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) = 𝒞 (-((K - 1 : ℕ) : ℝ) * 𝒝 3) := by
          rw [zpow_neg, zpow_natCast, neg_mul, Ł, 𝒯, 𝓉 (by norm_num)]
        rw [hrew]
        apply 𝓋.mpr
        have hlog3 : 𝒝 3 ≤ 2 := by
          have : (3 : ℝ) ≤ 𝒞 2 := by
            have h1 := 𝔐 (2 : ℝ); linarith
          calc 𝒝 3 ≤ 𝒝 (𝒞 2) := 𝓀 (by norm_num) this
            _ = 2 := 𝔩 2
        have hlog3_pos : 0 < 𝒝 3 := 𝔝 (by norm_num)
        nlinarith
      calc ∑ B ∈ SB, 1 / normP p B
          ≤ (3 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) * 𝒞 (3 * (1 + 𝒝 j) + 6) := by
            rw [hwt_eq] at hrank
            exact hrank.trans (mul_le_mul_of_nonneg_left (heul.trans hU_le) (by positivity))
        _ ≤ 𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 2) * 𝒞 (3 * (1 + 𝒝 j) + 6) :=
            mul_le_mul_of_nonneg_right h3pow (𝒺 _).le
        _ = 𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 3 * 𝒝 j + 11) := by
            rw [← 𝓒]; congr 1; ring
    have hlog3_gt : (1.09 : ℝ) < 𝒝 3 := by
      have he : 𝒞 1 < 2.72 := lt_trans 𝓬 (by norm_num)
      have h12 : 𝒞 12 < (3 : ℝ) ^ 11 := by
        have hpow : 𝒞 12 = (𝒞 1) ^ 12 := by rw [← 𝒯]; norm_num
        have hlt : (𝒞 1) ^ 12 < (2.72 : ℝ) ^ 12 := pow_lt_pow_left₀ he (𝒺 1).le (by norm_num)
        have hnum : (2.72 : ℝ) ^ 12 < (3 : ℝ) ^ 11 := by norm_num
        linarith
      have hlog := Real.log_lt_log (𝒺 12) h12
      rw [𝔩, Ŀ] at hlog
      push_cast at hlog; linarith
    calc ∑ j ∈ 𝒵 1 m, ∑ BJ ∈ cands j,
            (2 / normP p (BJ.1 * BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f)
        ≤ ∑ j ∈ 𝒵 1 m, (96 / (j : ℝ)) *
            ((∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B) *
             (∑ J ∈ IrredPoly p j, 1 / normP p J)) := by
          apply 𝒥; intro j hj
          have hsub_cands : cands j ⊆
              ((MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1)).product (IrredPoly p j) := by
            intro BJ hBJ
            have hp := 𝒱.mp (𝒜.mp hBJ).1
            exact 𝒱.mpr ⟨hp.1, (𝒜.mp hp.2).1⟩
          have h1 : ∑ BJ ∈ cands j, (2 / normP p (BJ.1 * BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f) ≤
              (96 / (j : ℝ)) * ∑ BJ ∈ cands j, (1 / normP p BJ.1) * (1 / normP p BJ.2) := by
            rw [𝒪]
            apply 𝒥; intro BJ hBJ
            have hp := 𝒱.mp (𝒜.mp hBJ).1
            have hBne : BJ.1 ≠ 0 := (𝒜.mp hp.1).2.1.1.ne_zero
            have hJne : BJ.2 ≠ 0 := (mem_IrredPoly.mp (𝒜.mp hp.2).1).1.ne_zero
            rw [normP_mul hBne hJne]
            have hprod_le := hprod_j j hj
            have hrew : (2 / (normP p BJ.1 * normP p BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f) =
                (2 * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f)) * ((1 / normP p BJ.1) * (1 / normP p BJ.2)) := by ring
            rw [hrew]
            have h248 : 2 * (48 / (j : ℝ)) = 96 / (j : ℝ) := by ring
            exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (div_nonneg zero_le_one (normP_nonneg _)) (div_nonneg zero_le_one (normP_nonneg _)))
          have h2 : ∑ BJ ∈ cands j, (1 / normP p BJ.1) * (1 / normP p BJ.2) ≤
              (∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B) *
              (∑ J ∈ IrredPoly p j, 1 / normP p J) := by
            rw [Finset.sum_mul_sum, ← 𝔄]
            exact 𝒭 hsub_cands
              (fun BJ _ _ => mul_nonneg (div_nonneg zero_le_one (normP_nonneg _)) (div_nonneg zero_le_one (normP_nonneg _)))
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ ∑ j ∈ 𝒵 1 m, (96 / ((j : ℝ) ^ 2)) * 𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 3 * 𝒝 j + 11) := by
          apply 𝒥; intro j hj
          have hJ_le := sum_inv_normP_IrredPoly_le p j (𝓂.mp hj).1
          have hB_le := hsumB_j j hj
          have hB_nn : 0 ≤ ∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B := 𝒿 (fun B _ => div_nonneg zero_le_one (normP_nonneg B))
          have hJ_nn : 0 ≤ ∑ J ∈ IrredPoly p j, 1 / normP p J := 𝒿 (fun J _ => div_nonneg zero_le_one (normP_nonneg J))
          have hmul : (∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B) *
              (∑ J ∈ IrredPoly p j, 1 / normP p J) ≤ 𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 3 * 𝒝 j + 11) * (1 / (j : ℝ)) :=
            mul_le_mul hB_le hJ_le hJ_nn (𝒺 _).le
          have hrew : (96 / (j : ℝ)) * (𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 3 * 𝒝 j + 11) * (1 / (j : ℝ))) =
              (96 / ((j : ℝ) ^ 2)) * 𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 3 * 𝒝 j + 11) := by ring
          linarith [mul_le_mul_of_nonneg_left hmul (show 0 ≤ 96 / (j : ℝ) by positivity)]
      _ ≤ ∑ j ∈ 𝒵 1 m, (96 * (m : ℝ)) * 𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 11) := by
          apply 𝒥; intro j hj
          have hj1 : 1 ≤ j := (𝓂.mp hj).1
          have hjm : j ≤ m := (𝓂.mp hj).2
          have hjpos : (0 : ℝ) < j := 𝒾.mpr hj1
          have hexp_j : 𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 3 * 𝒝 j + 11) =
              ((j : ℝ) ^ 3) * 𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 11) := by
            have h1 : 𝒞 (3 * 𝒝 j) = (j : ℝ) ^ 3 := by
              rw [show (3 : ℝ) * 𝒝 j = ((3 : ℕ) : ℝ) * 𝒝 j by norm_num, 𝒯, 𝓉 hjpos]
            rw [← h1, ← 𝓒]; congr 1; ring
          rw [hexp_j]
          have hsimp : (96 / (j : ℝ) ^ 2) * ((j : ℝ) ^ 3 * 𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 11)) =
              (96 * (j : ℝ)) * 𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 11) := by field_simp
          rw [hsimp]
          have hjm_r : (j : ℝ) ≤ m := by exact_mod_cast hjm
          exact mul_le_mul_of_nonneg_right (by linarith) (𝒺 _).le
      _ = (96 * (m : ℝ) ^ 2) * 𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 11) := by
          rw [𝒼, Ě, 𝖃, nsmul_eq_mul]; ring
      _ ≤ 𝒞 20 / (m : ℝ) := by
          rw [le_div_iff₀ hm_rpos]
          have hm3 : (m : ℝ) ^ 3 = 𝒞 (3 * 𝒝 m) := by
            rw [show (3 : ℝ) * 𝒝 m = ((3 : ℕ) : ℝ) * 𝒝 m by norm_num, 𝒯, 𝓉 hm_rpos]
          have h96 : (96 : ℝ) ≤ 𝒞 5 := by
            have h2 := 𝔐 (1 : ℝ)
            have h5 : 𝒞 5 = (𝒞 1) ^ 5 := by rw [← 𝒯]; norm_num
            have hgt : (2.71 : ℝ) < 𝒞 1 := lt_trans (by norm_num) 𝕛
            have hpow : (2.71 : ℝ) ^ 5 < (𝒞 1) ^ 5 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
            have hnum : (96 : ℝ) < (2.71 : ℝ) ^ 5 := by norm_num
            linarith
          calc 96 * (m : ℝ) ^ 2 * 𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 11) * (m : ℝ)
              = 96 * ((m : ℝ) ^ 3 * 𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 11)) := by ring
            _ ≤ 𝒞 5 * (𝒞 (3 * 𝒝 m) * 𝒞 (-(3 * 𝒝 3) * (1 + 𝒝 m) + 11)) := by
                rw [← hm3]; exact mul_le_mul_of_nonneg_right h96 (by positivity)
            _ = 𝒞 (5 + 3 * 𝒝 m - 3 * 𝒝 3 * (1 + 𝒝 m) + 11) := by
                rw [← 𝓒, ← 𝓒]; congr 1; ring
            _ ≤ 𝒞 20 := 𝓋.mpr (by nlinarith)
  have hRem := omega_rem_le (M := M) (n := n) (m := m) (K_deg := K_deg) (K_tot := K_tot) i₀ hm hK
  linarith

lemma sum_succ_mul_pow_telescope (x : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    (1 - x) * (∑ k ∈ 𝓏 2 (N + 1), ((k + 1 : ℕ) : ℝ) * x ^ k) + ((N + 1 : ℕ) : ℝ) * x ^ (N + 1) =
      3 * x ^ 2 + ∑ k ∈ 𝓏 3 (N + 1), x ^ k := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h2 : 𝓏 2 3 = {2} := by ext k; simp
    have h3 : 𝓏 3 3 = ∅ := by simp
    rw [h2, h3]; simp only [Finset.sum_singleton, 𝖆, add_zero]; ring
  | succ k hk ih =>
    have hsp2 : 𝓏 2 (k + 1 + 1) = insert (k + 1) (𝓏 2 (k + 1)) := by
      ext j; simp only [𝓙, 𝓎]; omega
    have hsp3 : 𝓏 3 (k + 1 + 1) = insert (k + 1) (𝓏 3 (k + 1)) := by
      ext j; simp only [𝓙, 𝓎]; omega
    rw [hsp2, 𝔁 (by simp), hsp3, 𝔁 (by simp)]
    have hpow : x ^ (k + 1 + 1) = x * x ^ (k + 1) := by rw [pow_succ']
    rw [hpow]; push_cast at ih ⊢; linarith

lemma sum_succ_mul_pow_tail_le' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ 𝓏 2 (N + 1), ((k + 1 : ℕ) : ℝ) * x ^ k ≤ 8 * x ^ 2 := by
  by_cases hN : N < 2
  · have hemp : 𝓏 2 (N + 1) = ∅ := by ext k; simp; omega
    rw [hemp, 𝖆]; positivity
  · have hN2 : 2 ≤ N := not_lt.mp hN
    have htel := sum_succ_mul_pow_telescope x hN2
    have htail_geom : ∑ k ∈ 𝓏 3 (N + 1), x ^ k ≤ x ^ 2 := by
      have hsub : ∑ k ∈ 𝓏 3 (N + 1), x ^ k =
          x ^ 3 * ∑ j ∈ 𝒦 (N - 2), x ^ j := by
        rw [𝒪]
        refine 𝓱 (fun k _ => k - 3) ?_ ?_ ?_ ?_
        · intro k hk; rw [𝓙] at hk; exact 𝒸.mpr (by omega)
        · intro a ha b hb h; rw [𝓙] at ha hb; omega
        · intro j hj; rw [𝒸] at hj; exact ⟨j + 3, 𝓙.mpr (by omega), by omega⟩
        · intro k hk; rw [𝓙] at hk; rw [← pow_add, show 3 + (k - 3) = k by omega]
      rw [hsub]
      have hgeom : ∑ j ∈ 𝒦 (N - 2), x ^ j ≤ 2 := by
        rw [geom_sum_eq (by linarith)]
        have hrew : (x ^ (N - 2) - 1) / (x - 1) = (1 - x ^ (N - 2)) / (1 - x) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
        rw [hrew, div_le_iff₀ (by linarith)]
        have hpow_nn : 0 ≤ x ^ (N - 2) := pow_nonneg hx0 _
        nlinarith
      calc x ^ 3 * ∑ j ∈ 𝒦 (N - 2), x ^ j
          ≤ x ^ 3 * 2 := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hx0 3)
        _ = (2 * x) * x ^ 2 := by ring
        _ ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
        _ = x ^ 2 := one_mul _
    have h1x : (1 / 2 : ℝ) ≤ 1 - x := by linarith
    have hrem_nn : 0 ≤ ((N + 1 : ℕ) : ℝ) * x ^ (N + 1) := by positivity
    nlinarith

lemma prob_tau_smoothPart_gt_le {M n m K_deg K_tot : ℕ} (i₀ : Fin 4)
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm : 200 ≤ m)
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    prob M n (fun a =>
        (smoothPart m (A_mod (p4 i₀) a)).natDegree ≤ K_deg ∧
        omegaP (smoothPart m (A_mod (p4 i₀) a)) < ⌈3 * (1 + 𝒝 m)⌉₊ ∧
        (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2) < (tauP (smoothPart m (A_mod (p4 i₀) a)) : ℝ)) ≤ 𝒞 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := by
  set p := p4 i₀
  set K := ⌈3 * (1 + 𝒝 m)⌉₊
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := 𝒾.mpr hm_pos
  have hlogm_ge : (5 : ℝ) ≤ 𝒝 m := by
    have h200 : 𝒞 5 ≤ (m : ℝ) := by
      have he : 𝒞 1 < 2.72 := lt_trans 𝓬 (by norm_num)
      have h5 : 𝒞 5 = (𝒞 1) ^ 5 := by rw [← 𝒯]; norm_num
      have hlt : (2.72 : ℝ) ^ 5 < 200 := by norm_num
      have hpow : (𝒞 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (𝒺 1).le (by norm_num)
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (5 : ℝ) = 𝒝 (𝒞 5) := (𝔩 5).symm
      _ ≤ 𝒝 m := 𝓀 (𝒺 5) h200
  let SB := (MonicPolyLe p K_deg).filter (fun B =>
    IsSmooth m B ∧ omegaP B < K ∧ (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2) < (tauP B : ℝ))
  let v : ℕ := ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊
  have hv_ok : 4 * ∑ f ∈ IrredLe p (m / 24), 1 / normP p f ≤ (2 * v + 1 : ℝ) := by
    have hm24 : 1 ≤ m / 24 := by omega
    have hsum := sum_inv_normP_IrredLe_le p (m / 24) hm24
    have hlog_le : 𝒝 ((m / 24 : ℕ) : ℝ) ≤ 𝒝 (max (11 : ℝ) ((m / 24 : ℕ) : ℝ)) := 𝓀 (𝒾.mpr hm24) (le_max_right _ _)
    have hv_ge : (3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m / 24) : ℕ) : ℝ) ≤ (v : ℝ) := 𝔘 _
    have hcast : max (11 : ℝ) ((m / 24 : ℕ) : ℝ) = ((max 11 (m / 24) : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast] at hlog_le
    linarith
  have hcover : ∀ a ∈ sampleSpace M n,
      ((smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧ omegaP (smoothPart m (A_mod p a)) < K ∧
        (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2) < (tauP (smoothPart m (A_mod p a)) : ℝ)) →
      ∃ B ∈ SB, B ∣ A_mod p a ∧ ∀ f ∈ IrredLe p (m / 24), ¬ (B * f ∣ A_mod p a) := by
    intro a _ ⟨hdeg, hom, htau⟩
    let A := A_mod p a
    have hAm := A_mod_monic p a
    refine ⟨smoothPart m A, 𝒜.mpr ⟨mem_MonicPolyLe.mpr ⟨smoothPart_monic m A, hdeg⟩,
      isSmooth_smoothPart m A, hom, htau⟩, ?_, ?_⟩
    · exact ⟨roughPart m A, (smoothPart_mul_roughPart m hAm).symm⟩
    · intro f hf hdvd
      rw [← smoothPart_mul_roughPart m hAm, mul_dvd_mul_iff_left (smoothPart_monic m A).ne_zero] at hdvd
      have hf_m : f ∈ IrredLe p m := by
        rcases mem_IrredLe.mp hf with ⟨h1, h2, h3, h4, h5⟩
        exact mem_IrredLe.mpr ⟨h1, h2, h3.trans (𝔲 m 24), h4, h5⟩
      exact (isRough_iff_not_dvd_IrredLe (roughPart_monic m A)).mp (isRough_roughPart m A) f hf_m hdvd
  have hstep1 : prob M n (fun a =>
        (smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧ omegaP (smoothPart m (A_mod p a)) < K ∧
        (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2) < (tauP (smoothPart m (A_mod p a)) : ℝ)) ≤
      (∑ B ∈ SB, (2 / normP p B) * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)) +
      (∑ B ∈ SB, ∑ S ∈ (IrredLe p (m / 24)).powerset.filter (fun S => S.card ≤ 2 * v),
          |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)|) := by
    rw [← 𝓇]
    calc _ ≤ ∑ B ∈ SB, prob M n (fun a => B ∣ A_mod p a ∧ ∀ f ∈ IrredLe p (m / 24), ¬ (B * f ∣ A_mod p a)) :=
            (prob_mono M n hcover).trans (prob_bUnion_le M n SB _)
      _ ≤ _ := 𝒥 (fun B hB =>
            brun_sieve_single hM hn (𝒜.mp hB).2.1.1 (IrredLe p (m / 24)) 𝕱 hv_ok)
  have hMain : ∑ B ∈ SB, (2 / normP p B) * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) ≤ 𝒞 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
    set t : ℝ := 401 / 400
    set s : ℝ := 𝒝 t
    set α : ℝ := s / 𝒝 2
    have hlog2_pos : 0 < 𝒝 2 := 𝔝 (by norm_num)
    have hs_pos : 0 < s := 𝔝 (by norm_num)
    have hs_ge : (1 / 401 : ℝ) ≤ s := by
      have h1 := 𝓚 (show (0 : ℝ) < 400 / 401 by norm_num)
      have hneg : -𝒝 (400 / 401 : ℝ) = 𝒝 (401 / 400 : ℝ) := by rw [← Đ, inv_div]
      linarith
    have hα_pos : 0 < α := div_pos hs_pos hlog2_pos
    have hα_le1 : α ≤ 1 := by
      rw [div_le_one hlog2_pos]
      exact 𝓀 (by norm_num) (by norm_num)
    have hprod_le : ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) ≤ 48 / (m : ℝ) := by
      have h1 := prod_one_sub_inv_normP_le p (m / 24)
      have h2 : (m : ℝ) ≤ 24 * ((m / 24 : ℕ) + 1 : ℝ) := by
        have : m ≤ 24 * (m / 24 + 1) := by omega
        exact_mod_cast this
      calc _ ≤ 2 / ((m / 24 : ℕ) + 1 : ℝ) := h1
        _ ≤ 48 / (m : ℝ) := by rw [div_le_div_iff₀ (by positivity) hm_rpos]; linarith
    have hrank : ∑ B ∈ SB, 1 / normP p B ≤
        (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * ∑ B ∈ SB, ((tauP B : ℝ) ^ α) / normP p B := by
      rw [𝒪]
      apply 𝒥; intro B hB
      have htau := (𝒜.mp hB).2.2.2
      have hpow : (m : ℝ) ^ ((201 / 200 : ℝ) * s) ≤ (tauP B : ℝ) ^ α := by
        have h1 : (m : ℝ) ^ ((201 / 200 : ℝ) * s) = ((m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2)) ^ α := by
          rw [← 𝓻 hm_rpos.le]; congr 1; simp only [α]; field_simp
        rw [h1]
        exact 𝓹 (𝒩 hm_rpos.le _) htau.le hα_pos.le
      have hge1 : 1 ≤ (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * (tauP B : ℝ) ^ α := by
        rw [𝔃 hm_rpos.le, ← div_eq_inv_mul, one_le_div (𝓌 hm_rpos _)]
        exact hpow
      have hmul := mul_le_mul_of_nonneg_right hge1 (div_nonneg zero_le_one (normP_nonneg B))
      have hrew : (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * (tauP B : ℝ) ^ α * (1 / normP p B) =
          (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * ((tauP B : ℝ) ^ α / normP p B) := by ring
      linarith
    let w_pp : (ZMod p)[X] → ℕ → ℝ := fun f k => ((k + 1 : ℕ) : ℝ) ^ α / (normP p f) ^ k
    let U : (ZMod p)[X] → ℝ := fun f => 1 + t / normP p f + 8 / (normP p f) ^ 2
    have heul := sum_weighted_smooth_le_euler_prod (IrredLe p m)
      (fun f hf => ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1, (mem_IrredLe.mp hf).2.1⟩)
      SB (fun B hB => ⟨(𝒜.mp hB).2.1.1, fun f hf => mem_IrredLe_of_isSmooth (𝒜.mp hB).2.1 hf⟩)
      w_pp (fun _ _ => by simp [w_pp])
      (fun f _ k => div_nonneg (𝒩 (by positivity) α) (pow_nonneg (normP_nonneg f) k))
      U (fun f hf N => by
        have h2 : (2 : ℝ) ≤ normP p f := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
        have hx0 : 0 ≤ 1 / normP p f := div_nonneg zero_le_one (normP_nonneg f)
        have hx1 : 1 / normP p f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
        have h2pow : ((2 : ℕ) : ℝ) ^ α = t := by
          rw [𝕝, 𝔉 (by norm_num)]
          have : 𝒝 2 * α = s := by simp only [α]; field_simp
          rw [this, 𝓉 (by norm_num)]
        by_cases hN0 : N = 0
        · subst hN0
          simp only [Ĕ, w_pp, U, zero_add, ę, Real.one_rpow, pow_zero, div_one]
          have h1 : 0 ≤ t / normP p f := div_nonneg (by positivity) (normP_nonneg f)
          have h2' : 0 ≤ 8 / (normP p f) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
          linarith
        · have hN1 : 1 ≤ N := 𝓁.mpr hN0
          have hsp : ∑ k ∈ 𝒦 (N + 1), w_pp f k =
              w_pp f 0 + w_pp f 1 + ∑ k ∈ 𝓏 2 (N + 1), w_pp f k := by
            rw [← 𝖑 (w_pp f) (by omega : 2 ≤ N + 1)]
            rw [𝕭, Ĕ]
          rw [hsp]
          have hw0 : w_pp f 0 = 1 := by simp [w_pp]
          have hw1 : w_pp f 1 = t / normP p f := by
            dsimp only [w_pp]; rw [pow_one]; norm_num; rw [show (2 : ℝ) ^ α = t by exact_mod_cast h2pow]
          have htail_le : ∑ k ∈ 𝓏 2 (N + 1), w_pp f k ≤ 8 / (normP p f) ^ 2 := by
            calc ∑ k ∈ 𝓏 2 (N + 1), w_pp f k
                ≤ ∑ k ∈ 𝓏 2 (N + 1), ((k + 1 : ℕ) : ℝ) * (1 / normP p f) ^ k := by
                  apply 𝒥; intro k _
                  dsimp only [w_pp]
                  rw [one_div_pow, div_eq_mul_inv, div_eq_mul_inv, one_mul]
                  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (pow_nonneg (normP_nonneg f) k))
                  have hge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Ę k
                  calc ((k + 1 : ℕ) : ℝ) ^ α ≤ ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ) := 𝒻 hge1 hα_le1
                    _ = ((k + 1 : ℕ) : ℝ) := 𝔂 _
              _ ≤ 8 * (1 / normP p f) ^ 2 := sum_succ_mul_pow_tail_le' hx0 hx1 N
              _ = 8 / (normP p f) ^ 2 := by ring
          dsimp only [U]
          linarith)
    have hwt_eq : ∑ B ∈ SB, ((tauP B : ℝ) ^ α) / normP p B =
        ∑ B ∈ SB, ∏ f ∈ IrredLe p m, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
      apply 𝒠 rfl; intro B hB
      have hBs : IsSmooth m B := (𝒜.mp hB).2.1
      have htau_prod : (tauP B : ℝ) = ∏ f ∈ IrredLe p m, (((UniqueFactorizationMonoid.normalizedFactors B).count f + 1 : ℕ) : ℝ) := by
        unfold tauP
        rw [𝕧]
        apply Finset.prod_subset
        · intro f hf; exact mem_IrredLe_of_isSmooth hBs (𝒹.mp hf)
        · intro f _ hf
          simp [𝔏.mpr (mt 𝒹.mpr hf)]
      have hnum : (tauP B : ℝ) ^ α =
          ∏ f ∈ IrredLe p m, (((UniqueFactorizationMonoid.normalizedFactors B).count f + 1 : ℕ) : ℝ) ^ α := by
        rw [htau_prod, Real.finsetProd_rpow _ _ (fun f _ => by positivity)]
      have hden : normP p B =
          ∏ f ∈ IrredLe p m, (normP p f) ^ ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
        rw [normP, natDegree_eq_sum_count_of_isSmooth hBs, ← 𝕗]
        exact 𝒰 rfl (fun f _ => by rw [normP, ← pow_mul, mul_comm])
      rw [hnum, hden, ← 𝔎]
    have hU_le : ∏ f ∈ IrredLe p m, U f ≤ 𝒞 (t + 8) * (m : ℝ) ^ t := by
      calc ∏ f ∈ IrredLe p m, U f
          ≤ ∏ f ∈ IrredLe p m, 𝒞 (t / normP p f + 8 / (normP p f) ^ 2) := 𝓃 (fun f _ => by
              dsimp only [U]
              have h1 : 0 ≤ t / normP p f := div_nonneg (by positivity) (normP_nonneg f)
              have h2 : 0 ≤ 8 / (normP p f) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
              linarith)
              (fun f _ => by dsimp only [U]; linarith [𝔐 (t / normP p f + 8 / (normP p f) ^ 2)])
        _ = 𝒞 (t * ∑ f ∈ IrredLe p m, 1 / normP p f + 8 * ∑ f ∈ IrredLe p m, 1 / (normP p f) ^ 2) := by
            rw [← 𝕬, 𝒪, 𝒪, ← 𝓇]
            congr 1; apply 𝒠 rfl; intro f _; ring
        _ ≤ 𝒞 (t * (1 + 𝒝 m) + 8) := by
            apply 𝓋.mpr
            have h1 := sum_inv_normP_IrredLe_le p m hm_pos
            have h2 := sum_inv_normP_sq_IrredLe_le p m
            have htpos : (0 : ℝ) < t := by positivity
            nlinarith
        _ = 𝒞 (t + 8) * (m : ℝ) ^ t := by
            rw [𝔉 hm_rpos, ← 𝓒]; congr 1; ring
    have h96 : (96 : ℝ) ≤ 𝒞 5 := by
      have h5 : 𝒞 5 = (𝒞 1) ^ 5 := by rw [← 𝒯]; norm_num
      have hgt : (2.71 : ℝ) < 𝒞 1 := lt_trans (by norm_num) 𝕛
      have hpow : (2.71 : ℝ) ^ 5 < (𝒞 1) ^ 5 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      have hnum : (96 : ℝ) < (2.71 : ℝ) ^ 5 := by norm_num
      linarith
    calc ∑ B ∈ SB, (2 / normP p B) * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)
        ≤ (96 / (m : ℝ)) * ∑ B ∈ SB, 1 / normP p B := by
          rw [𝒪]
          apply 𝒥; intro B _
          have hrew : (2 / normP p B) * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) =
              (2 * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)) * (1 / normP p B) := by ring
          rw [hrew]
          have h248 : 2 * (48 / (m : ℝ)) = 96 / (m : ℝ) := by ring
          exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg zero_le_one (normP_nonneg B))
      _ ≤ (96 / (m : ℝ)) * ((m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * (𝒞 (t + 8) * (m : ℝ) ^ t)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hwt_eq] at hrank
          exact hrank.trans (mul_le_mul_of_nonneg_left (heul.trans hU_le) (𝒩 hm_rpos.le _))
      _ = (96 * 𝒞 (t + 8)) * (m : ℝ) ^ (t - 1 - (201 / 200 : ℝ) * s) := by
          have hm1 : (m : ℝ) ^ (-1 : ℝ) = 1 / (m : ℝ) := by rw [𝖅, one_div]
          have hrpow : (m : ℝ) ^ (t - 1 - (201 / 200 : ℝ) * s) =
              (1 / (m : ℝ)) * (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * (m : ℝ) ^ t := by
            rw [← hm1, ← 𝓓 hm_rpos, ← 𝓓 hm_rpos]; congr 1; ring
          rw [hrpow]; ring
      _ ≤ 𝒞 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
          have hconst : 96 * 𝒞 (t + 8) ≤ 𝒞 15 := by
            calc 96 * 𝒞 (t + 8) ≤ 𝒞 5 * 𝒞 (t + 8) :=
                  mul_le_mul_of_nonneg_right h96 (𝒺 _).le
              _ = 𝒞 (5 + t + 8) := by rw [← 𝓒]; congr 1; ring
              _ ≤ 𝒞 15 := 𝓋.mpr (by norm_num [t])
          have hexp : t - 1 - (201 / 200 : ℝ) * s ≤ -(1 / 160400 : ℝ) := by
            norm_num [t]; linarith
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
          exact mul_le_mul hconst (𝒻 hm1 hexp)
            (𝒩 hm_rpos.le _) (𝒺 _).le
  have hRem : ∑ B ∈ SB, ∑ S ∈ (IrredLe p (m / 24)).powerset.filter (fun S => S.card ≤ 2 * v),
        |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)| ≤
      ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := by
    let P := SB.product ((IrredLe p (m / 24)).powerset.filter (fun S => S.card ≤ 2 * v))
    let toD : (ZMod p)[X] × Finset (ZMod p)[X] → (ZMod p)[X] := fun x => x.1 * ∏ f ∈ x.2, f
    rw [← 𝔄]
    have hfiber : ∑ x ∈ P, |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)| =
        ∑ D ∈ P.image toD, ((P.filter (fun x => toD x = D)).card : ℝ) *
          |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := by
      rw [← 𝔺 (g := toD) (fun x hx => 𝔱 toD hx)]
      apply 𝒠 rfl; intro D _
      calc ∑ x ∈ P.filter (fun x => toD x = D), |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)|
          = ∑ _x ∈ P.filter (fun x => toD x = D), |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := 𝒠 rfl (fun x hx => by rw [(𝒜.mp hx).2])
        _ = _ := by rw [𝒼, nsmul_eq_mul]
    change ∑ x ∈ P, |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)| ≤ _
    rw [hfiber]
    have hcard_fiber : ∀ D ∈ P.image toD, ((P.filter (fun x => toD x = D)).card : ℝ) ≤ (2 * m : ℝ) ^ 7 := by
      intro D hD
      rcases 𝒳.mp hD with ⟨x0, hx0, rfl⟩
      have hx0p := 𝒱.mp hx0
      have hB0m : x0.1.Monic := (𝒜.mp hx0p.1).2.1.1
      have hB0om : omegaP x0.1 < K := (𝒜.mp hx0p.1).2.2.1
      have hS0p := 𝒜.mp hx0p.2
      have hS0ir : ∀ f ∈ x0.2, f.Monic ∧ Irreducible f := fun f hf =>
        ⟨(mem_IrredLe.mp (𝒧.mp hS0p.1 hf)).1,
         (mem_IrredLe.mp (𝒧.mp hS0p.1 hf)).2.2.2.1⟩
      have hG0m : (∏ f ∈ x0.2, f).Monic := monic_prod_of_monic _ _ (fun f hf => (hS0ir f hf).1)
      have hDm : (toD x0).Monic := hB0m.mul hG0m
      have hfib_le : (P.filter (fun x => toD x = toD x0)).card ≤ 2 ^ omegaP (toD x0) := by
        apply card_factorizations_squarefree_le (toD x0) hDm
        intro x hx
        rcases 𝒜.mp hx with ⟨hxP, hxEq⟩
        have hxp := 𝒱.mp hxP
        exact ⟨(𝒜.mp hxp.1).2.1.1,
          fun f hf => ⟨(mem_IrredLe.mp (𝒧.mp (𝒜.mp hxp.2).1 hf)).1,
                       (mem_IrredLe.mp (𝒧.mp (𝒜.mp hxp.2).1 hf)).2.2.2.1⟩,
          hxEq⟩
      have hom_G0 : omegaP (∏ f ∈ x0.2, f) ≤ x0.2.card := by
        unfold omegaP
        have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ f ∈ x0.2, f) = x0.2.val := by
          rw [𝔞, 𝕟]
          exact normalizedFactors_of_monic_prod x0.2.val (fun f hf => hS0ir f hf)
        rw [hnf]
        exact 𝕖 x0.2.val
      have hom_D_le : omegaP (toD x0) ≤ K + 2 * v := by
        change omegaP (x0.1 * ∏ f ∈ x0.2, f) ≤ K + 2 * v
        have h1 := omegaP_mul_le hB0m hG0m
        omega
      have hom_real : (omegaP (toD x0) : ℝ) ≤ 7 * 𝒝 m + 9 := by
        have hK_lt : (K : ℝ) < 3 * (1 + 𝒝 m) + 1 := 𝓮 (by linarith)
        have hlog_max_nn : 0 ≤ 𝒝 ((max 11 (m / 24) : ℕ) : ℝ) := 𝓼 (by exact_mod_cast (le_max_left 11 (m / 24) |> le_trans (by omega : 1 ≤ 11)))
        have hv_lt : (v : ℝ) < 3 / 2 + 2 * 𝒝 ((max 11 (m / 24) : ℕ) : ℝ) + 1 := 𝓮 (by linarith)
        have hlog_max : 𝒝 ((max 11 (m / 24) : ℕ) : ℝ) ≤ 𝒝 m := 𝓀 (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) (by exact_mod_cast (max_le (by omega) (by omega) : max 11 (m / 24) ≤ m))
        have hom_le' : (omegaP (toD x0) : ℝ) ≤ (K : ℝ) + 2 * (v : ℝ) := by exact_mod_cast hom_D_le
        linarith
      have h2pow : (2 : ℝ) ^ omegaP (toD x0) ≤ 2 ^ 9 * (m : ℝ) ^ 5 := by
        have hlog2 : 𝒝 2 < 0.7 := lt_trans 𝔳 (by norm_num)
        have hrew : (2 : ℝ) ^ omegaP (toD x0) = 𝒞 ((omegaP (toD x0) : ℝ) * 𝒝 2) := by
          rw [𝒯, 𝓉 (by norm_num)]
        have hrhs : (2 : ℝ) ^ 9 * (m : ℝ) ^ 5 = 𝒞 (9 * 𝒝 2 + 5 * 𝒝 m) := by
          rw [𝓒, show (9 : ℝ) * 𝒝 2 = ((9 : ℕ) : ℝ) * 𝒝 2 by norm_num,
            show (5 : ℝ) * 𝒝 m = ((5 : ℕ) : ℝ) * 𝒝 m by norm_num, 𝒯, 𝒯, 𝓉 (by norm_num), 𝓉 hm_rpos]
        rw [hrew, hrhs]
        apply 𝓋.mpr
        nlinarith [𝔝 (by norm_num : (1 : ℝ) < 2)]
      have hfib_r : ((P.filter (fun x => toD x = toD x0)).card : ℝ) ≤ (2 : ℝ) ^ omegaP (toD x0) := by
        exact_mod_cast hfib_le
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      calc ((P.filter (fun x => toD x = toD x0)).card : ℝ)
          ≤ 2 ^ 9 * (m : ℝ) ^ 5 := hfib_r.trans h2pow
        _ ≤ 128 * (m : ℝ) ^ 7 := by
            have hcoef : (2 : ℝ) ^ 9 ≤ 128 * (m : ℝ) ^ 2 := by nlinarith
            nlinarith [pow_pos hm_rpos 5]
        _ = (2 * m : ℝ) ^ 7 := by ring
    have hImg_ok : ∀ D ∈ P.image toD, D.Monic ∧ D.natDegree ≤ K_tot ∧ D.coeff 0 ≠ 0 := by
      intro D hD
      rcases 𝒳.mp hD with ⟨x, hx, rfl⟩
      have hxp := 𝒱.mp hx
      have hB_m : x.1 ∈ MonicPolyLe p K_deg := (𝒜.mp hxp.1).1
      have hB_s : IsSmooth m x.1 := (𝒜.mp hxp.1).2.1
      have hS_p := 𝒜.mp hxp.2
      have hS_sub : x.2 ⊆ IrredLe p (m / 24) := 𝒧.mp hS_p.1
      have hG_m : (∏ f ∈ x.2, f).Monic := monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hS_sub hf)).1)
      have hG_c0 : (∏ f ∈ x.2, f).coeff 0 ≠ 0 := by
        have hprod_c0 : (∏ f ∈ x.2, f).coeff 0 = ∏ f ∈ x.2, f.coeff 0 := by
          induction x.2 using 𝔿 with
          | empty => simp
          | cons a s ha ih => rw [𝔒, 𝔒, 𝓊, ih]
        rw [hprod_c0]
        exact 𝓿.mpr (fun f hf => (mem_IrredLe.mp (hS_sub hf)).2.2.2.2)
      have hG_deg : (∏ f ∈ x.2, f).natDegree ≤ 2 * v * (m / 24) := by
        rw [𝔅 _ _ (fun f hf => (mem_IrredLe.mp (hS_sub hf)).1.ne_zero)]
        calc ∑ f ∈ x.2, f.natDegree
            ≤ ∑ _f ∈ x.2, (m / 24) := 𝒥 (fun f hf => (mem_IrredLe.mp (hS_sub hf)).2.2.1)
          _ = x.2.card * (m / 24) := by simp
          _ ≤ 2 * v * (m / 24) := 𝔙 _ hS_p.2
      refine ⟨hB_s.1.mul hG_m, ?_, ?_⟩
      · rw [𝒲 hB_s.1.ne_zero hG_m.ne_zero]
        have hBdeg := (mem_MonicPolyLe.mp hB_m).2
        dsimp only [v] at hG_deg
        omega
      · rw [𝓊]
        exact mul_ne_zero (coeff_zero_ne_of_isSmooth hB_s) hG_c0
    calc ∑ D ∈ P.image toD, ((P.filter (fun x => toD x = D)).card : ℝ) *
            |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D|
        ≤ ∑ D ∈ P.image toD, ((2 * m : ℝ) ^ 7) * |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := 𝒥 (fun D hD => mul_le_mul_of_nonneg_right (hcard_fiber D hD) (abs_nonneg _))
      _ = ((2 * m : ℝ) ^ 7) * ∑ D ∈ P.image toD, |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| :=
          (𝒪 _ _ _).symm
      _ ≤ ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot :=
          mul_le_mul_of_nonneg_left (sum_abs_prob_sub_inv_norm_single_le_deltaP4 M n K_tot i₀ (P.image toD) hImg_ok) (by positivity)
  linarith

lemma omegaP_le_of_monic_dvd {p : ℕ} [Fact p.Prime] {B C : (ZMod p)[X]}
    (hBm : B.Monic) (hCm : C.Monic) (hdvd : B ∣ C) : omegaP B ≤ omegaP C := by
  rcases hdvd with ⟨Q, hQ⟩
  have hQm : Q.Monic := by
    have hlc := hCm.leadingCoeff
    rw [hQ, 𝓍, hBm.leadingCoeff, one_mul] at hlc
    exact hlc
  unfold omegaP
  rw [hQ, normalizedFactors_mul_of_monic hBm hQm, 𝕨]
  exact 𝓣 ā

lemma tauP_le_of_monic_dvd {p : ℕ} [Fact p.Prime] {B C : (ZMod p)[X]}
    (hBm : B.Monic) (hCm : C.Monic) (hdvd : B ∣ C) : tauP B ≤ tauP C := by
  rw [← card_monicDivisors_eq_tauP hBm, ← card_monicDivisors_eq_tauP hCm]
  apply 𝓣
  intro D hD
  rw [mem_monicDivisors hBm] at hD
  rw [mem_monicDivisors hCm]
  exact ⟨hD.1, hD.2.trans hdvd⟩

def GoodAnatomy {M n : ℕ} (m_min m_max : ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
  ∀ i : Fin 4, ∀ m : ℕ, m_min ≤ m → m ≤ m_max →
    (((smoothPart m (A_mod (p4 i) a)).natDegree : ℝ) ≤ 8 * (m : ℝ) * 𝒝 (2 * (m : ℝ))) ∧
    (omegaP (smoothPart m (A_mod (p4 i) a)) < ⌈3 * (1 + 𝒝 (2 * (m : ℝ)))⌉₊) ∧
    ((tauP (smoothPart m (A_mod (p4 i) a)) : ℝ) ≤ 2 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2))

lemma prob_bad_checkpoint_le {M n m K_deg K_tot : ℕ} (i₀ : Fin 4)
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm : 200 ≤ m)
    (hdeg_le : 4 * 𝒝 m * (m : ℝ) ≤ (K_deg : ℝ))
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    prob M n (fun a => ¬ (
        (((smoothPart m (A_mod (p4 i₀) a)).natDegree : ℝ) ≤ 4 * 𝒝 m * (m : ℝ)) ∧
        (omegaP (smoothPart m (A_mod (p4 i₀) a)) < ⌈3 * (1 + 𝒝 m)⌉₊) ∧
        ((tauP (smoothPart m (A_mod (p4 i₀) a)) : ℝ) ≤ (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2)))) ≤ 𝒞 28 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
  set p := p4 i₀
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := 𝒾.mpr hm_pos
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  have hlogm_ge : (5 : ℝ) ≤ 𝒝 m := by
    have h200 : 𝒞 5 ≤ (m : ℝ) := by
      have he : 𝒞 1 < 2.72 := lt_trans 𝓬 (by norm_num)
      have h5 : 𝒞 5 = (𝒞 1) ^ 5 := by rw [← 𝒯]; norm_num
      have hlt : (2.72 : ℝ) ^ 5 < 200 := by norm_num
      have hpow : (𝒞 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (𝒺 1).le (by norm_num)
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (5 : ℝ) = 𝒝 (𝒞 5) := (𝔩 5).symm
      _ ≤ 𝒝 m := 𝓀 (𝒺 5) h200
  let E1 (a : Fin n → Fin (M + 1)) : Prop :=
    4 * 𝒝 m * (m : ℝ) < ((smoothPart m (A_mod p a)).natDegree : ℝ)
  let E2 (a : Fin n → Fin (M + 1)) : Prop :=
    (smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧
      ⌈3 * (1 + 𝒝 m)⌉₊ ≤ omegaP (smoothPart m (A_mod p a))
  let E3 (a : Fin n → Fin (M + 1)) : Prop :=
    (smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧
      omegaP (smoothPart m (A_mod p a)) < ⌈3 * (1 + 𝒝 m)⌉₊ ∧
      (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2) < (tauP (smoothPart m (A_mod p a)) : ℝ)
  have hcov : ∀ a ∈ sampleSpace M n,
      ¬ ((((smoothPart m (A_mod p a)).natDegree : ℝ) ≤ 4 * 𝒝 m * (m : ℝ)) ∧
         (omegaP (smoothPart m (A_mod p a)) < ⌈3 * (1 + 𝒝 m)⌉₊) ∧
         ((tauP (smoothPart m (A_mod p a)) : ℝ) ≤ (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2))) →
      E1 a ∨ E2 a ∨ E3 a := by
    intro a _ hnot
    by_cases h1 : 4 * 𝒝 m * (m : ℝ) < ((smoothPart m (A_mod p a)).natDegree : ℝ)
    · exact Or.inl h1
    · push Not at h1
      have hdegK : (smoothPart m (A_mod p a)).natDegree ≤ K_deg := by
        exact_mod_cast h1.trans hdeg_le
      by_cases h2 : ⌈3 * (1 + 𝒝 m)⌉₊ ≤ omegaP (smoothPart m (A_mod p a))
      · exact Or.inr (Or.inl ⟨hdegK, h2⟩)
      · push Not at h2
        have h3 : (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2) < (tauP (smoothPart m (A_mod p a)) : ℝ) := by
          by_contra hle; push Not at hle; exact hnot ⟨h1, h2, hle⟩
        exact Or.inr (Or.inr ⟨hdegK, h2, h3⟩)
  have hsplit : prob M n (fun a => ¬ (
        (((smoothPart m (A_mod p a)).natDegree : ℝ) ≤ 4 * 𝒝 m * (m : ℝ)) ∧
        (omegaP (smoothPart m (A_mod p a)) < ⌈3 * (1 + 𝒝 m)⌉₊) ∧
        ((tauP (smoothPart m (A_mod p a)) : ℝ) ≤ (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2)))) ≤
      prob M n E1 + prob M n E2 + prob M n E3 := by
    calc _ ≤ prob M n (fun a => E1 a ∨ (E2 a ∨ E3 a)) := prob_mono M n hcov
      _ ≤ prob M n E1 + prob M n (fun a => E2 a ∨ E3 a) := prob_union_le M n E1 (fun a => E2 a ∨ E3 a)
      _ ≤ prob M n E1 + (prob M n E2 + prob M n E3) := add_le_add le_rfl (prob_union_le M n E2 E3)
      _ = prob M n E1 + prob M n E2 + prob M n E3 := by ring
  have hE1 : prob M n E1 ≤ 𝒞 27 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + deltaP4 M n K_tot := by
    have h91 := prob_deg_smoothPart_gt_le (M := M) (n := n) (m := m) i₀
      (C := 1) (u := 4 * 𝒝 m) le_rfl (by have h200 : (200 : ℝ) ≤ m := ģ.mpr hm; linarith) (by linarith)
    have hKfloor : ⌊4 * 𝒝 m * (m : ℝ)⌋₊ ≤ K_tot := by
      have h1 : ⌊4 * 𝒝 m * (m : ℝ)⌋₊ ≤ K_deg := Nat.floor_le_of_le hdeg_le
      omega
    have hdel : deltaP4 M n ⌊4 * 𝒝 m * (m : ℝ)⌋₊ ≤ deltaP4 M n K_tot := deltaP4_mono M n hKfloor
    have hmain1 : 𝒞 (𝒞 1 + 1 + 23) * (m : ℝ) * 𝒞 (-1 * (4 * 𝒝 m)) ≤ 𝒞 27 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
      have hexp_c : 𝒞 (𝒞 1 + 1 + 23) ≤ 𝒞 27 := by
        apply 𝓋.mpr
        have he : 𝒞 1 < 3 := lt_trans 𝓬 (by norm_num)
        linarith
      have hmpow : (m : ℝ) * 𝒞 (-1 * (4 * 𝒝 m)) = (m : ℝ) ^ (-3 : ℝ) := by
        calc (m : ℝ) * 𝒞 (-1 * (4 * 𝒝 m))
            = 𝒞 (𝒝 m) * 𝒞 (-1 * (4 * 𝒝 m)) := by rw [𝓉 hm_rpos]
          _ = 𝒞 (𝒝 m * -3) := by rw [← 𝓒]; congr 1; ring
          _ = (m : ℝ) ^ (-3 : ℝ) := (𝔉 hm_rpos _).symm
      have hrpow_le : (m : ℝ) ^ (-3 : ℝ) ≤ (m : ℝ) ^ (-(1 / 160400 : ℝ)) := 𝒻 hm_ge1 (by norm_num)
      calc 𝒞 (𝒞 1 + 1 + 23) * (m : ℝ) * 𝒞 (-1 * (4 * 𝒝 m))
          = 𝒞 (𝒞 1 + 1 + 23) * ((m : ℝ) * 𝒞 (-1 * (4 * 𝒝 m))) := by ring
        _ = 𝒞 (𝒞 1 + 1 + 23) * (m : ℝ) ^ (-3 : ℝ) := by rw [hmpow]
        _ ≤ 𝒞 27 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) :=
            mul_le_mul hexp_c hrpow_le (𝒩 hm_rpos.le _) (𝒺 _).le
    linarith
  have hE2 : prob M n E2 ≤ 𝒞 20 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
    have h92 := prob_omega_smoothPart_ge_three_le (M := M) (n := n) (m := m) (K_deg := K_deg) (K_tot := K_tot)
      i₀ hM hn hm hK
    have hm_inv : 1 / (m : ℝ) ≤ (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
      rw [one_div, ← 𝖅]
      exact 𝒻 hm_ge1 (by norm_num)
    have hmain2 : 𝒞 20 / (m : ℝ) ≤ 𝒞 20 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hm_inv (𝒺 _).le
    linarith
  have hE3 : prob M n E3 ≤ 𝒞 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot :=
    prob_tau_smoothPart_gt_le i₀ hM hn hm hK
  have hconst_sum' : 𝒞 27 + 𝒞 20 + 𝒞 15 ≤ 𝒞 28 := by
    have h2 : (2 : ℝ) ≤ 𝒞 1 := by linarith [𝔐 (1 : ℝ)]
    have h20 : 𝒞 20 ≤ (1 / 2 : ℝ) * 𝒞 27 := by
      have h7 : (2 : ℝ) ≤ 𝒞 7 := by linarith [𝔐 (7 : ℝ)]
      have hmul : 𝒞 20 * 𝒞 7 = 𝒞 27 := by rw [← 𝓒]; norm_num
      nlinarith [𝒺 20]
    have h15 : 𝒞 15 ≤ (1 / 2 : ℝ) * 𝒞 27 := by
      have h12 : (2 : ℝ) ≤ 𝒞 12 := by linarith [𝔐 (12 : ℝ)]
      have hmul : 𝒞 15 * 𝒞 12 = 𝒞 27 := by rw [← 𝓒]; norm_num
      nlinarith [𝒺 15]
    have h28 : 2 * 𝒞 27 ≤ 𝒞 28 := by
      have hmul : 𝒞 1 * 𝒞 27 = 𝒞 28 := by rw [← 𝓒]; norm_num
      nlinarith [𝒺 27]
    linarith
  have hdel_nn : 0 ≤ deltaP4 M n K_tot := 𝒿 (fun d _ => 𝒿 (fun c _ => deltaP4Term_nonneg M n K_tot d c))
  have h2m_ge1 : (1 : ℝ) ≤ 2 * m := by linarith
  have hpow1 : (1 : ℝ) ≤ (2 * m : ℝ) ^ 8 := one_le_pow₀ h2m_ge1
  have hpow7 : ((2 * m : ℝ) ^ 7) ≤ (2 * m : ℝ) ^ 8 := by
    calc (2 * m : ℝ) ^ 7 = (2 * m : ℝ) ^ 7 * 1 := (mul_one _).symm
      _ ≤ (2 * m : ℝ) ^ 7 * (2 * m : ℝ) := mul_le_mul_of_nonneg_left h2m_ge1 (by positivity)
      _ = (2 * m : ℝ) ^ 8 := by ring
  have hdel_comb : deltaP4 M n K_tot + ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot + ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot ≤
      3 * ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
    nlinarith
  have hmain_comb : 𝒞 27 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + 𝒞 20 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + 𝒞 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) ≤ 𝒞 28 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hconst_sum' (𝒩 hm_rpos.le (-(1 / 160400 : ℝ)))
    linarith
  linarith

lemma prob_bad_anatomy_le {M n m_min m_max K_deg K_tot : ℕ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm_min : 200 ≤ m_min) (hm_le : m_min ≤ m_max)
    (hdeg_le : 4 * 𝒝 (2 * (m_max : ℝ)) * (2 * (m_max : ℝ)) ≤ (K_deg : ℝ))
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) ≤ K_tot) :
    prob M n (fun a => ¬ GoodAnatomy (M := M) (n := n) m_min m_max a) ≤
      4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) *
        (𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) +
         3 * ((4 * m_max : ℝ) ^ 8) * deltaP4 M n K_tot) := by
  set J := Nat.log 2 (m_max / m_min) + 2
  let cp (j : ℕ) : ℕ := m_min * 2 ^ j
  have hm_min_pos : 0 < m_min := by omega
  have hcp_bounds : ∀ j ∈ 𝒦 J, m_min ≤ cp j ∧ cp j ≤ 2 * m_max := by
    intro j hj
    rw [𝒸] at hj
    constructor
    · exact Nat.le_mul_of_pos_right m_min (by positivity)
    · by_cases hj0 : j = 0
      · subst hj0; simp [cp]; omega
      · have hle : j - 1 ≤ Nat.log 2 (m_max / m_min) := by omega
        have hpow : 2 ^ (j - 1) ≤ m_max / m_min :=
          (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle).trans
            (𝖀 2 (Ģ hm_le hm_min_pos).ne')
        have hmul : m_min * 2 ^ (j - 1) ≤ m_max := by
          calc m_min * 2 ^ (j - 1) ≤ m_min * (m_max / m_min) := 𝔮 _ hpow
            _ ≤ m_max := Ľ m_max m_min
        have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm]
        dsimp only [cp]; rw [h2j, ← mul_assoc, mul_comm m_min 2, mul_assoc]; omega
  have hcover : ∀ a ∈ sampleSpace M n, ¬ GoodAnatomy (M := M) (n := n) m_min m_max a →
      ∃ i : Fin 4, ∃ j ∈ 𝒦 J, ¬ (
        (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * 𝒝 (cp j) * (cp j : ℝ)) ∧
        (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + 𝒝 (cp j))⌉₊) ∧
        ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2))) := by
    intro a _ hnot
    by_contra hall
    push Not at hall
    apply hnot
    intro i m hm1 hm2
    let j := Nat.log 2 (m / m_min) + 1
    have hj_mem : j ∈ 𝒦 J := by
      rw [𝒸]
      have hdiv : m / m_min ≤ m_max / m_min := 𝕎 hm2
      have hlog : Nat.log 2 (m / m_min) ≤ Nat.log 2 (m_max / m_min) := Nat.log_mono_right hdiv
      omega
    have hm_le_cp : m ≤ cp j := by
      have hlt : m / m_min < 2 ^ j := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m / m_min)
      have h1 : m < m_min * (m / m_min + 1) := by
        have := Nat.lt_div_mul_add (a := m) hm_min_pos
        linarith [Nat.mul_comm (m / m_min) m_min]
      have h2 : m_min * (m / m_min + 1) ≤ m_min * 2 ^ j := 𝔮 _ hlt
      dsimp only [cp]; omega
    have hcp_le_2m : cp j ≤ 2 * m := by
      have hpow : 2 ^ (Nat.log 2 (m / m_min)) ≤ m / m_min := 𝖀 2 (Ģ hm1 hm_min_pos).ne'
      have hmul : m_min * 2 ^ (Nat.log 2 (m / m_min)) ≤ m :=
        (𝔮 _ hpow).trans (Ľ m m_min)
      dsimp only [cp, j]; rw [pow_succ, mul_comm _ 2, ← mul_assoc, mul_comm m_min 2, mul_assoc]; omega
    obtain ⟨hdeg_j, hom_j, htau_j⟩ := hall i j hj_mem
    have hdvd : smoothPart m (A_mod (p4 i) a) ∣ smoothPart (cp j) (A_mod (p4 i) a) :=
      smoothPart_dvd_smoothPart hm_le_cp _
    have hsm_m := smoothPart_monic m (A_mod (p4 i) a)
    have hsm_j := smoothPart_monic (cp j) (A_mod (p4 i) a)
    have hcp_pos : (0 : ℝ) < (cp j : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm_min_pos (hcp_bounds j hj_mem).1)
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm_min_pos hm1)
    have hcp_le_2m_r : (cp j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hcp_le_2m
    have hlog_le : 𝒝 (cp j : ℝ) ≤ 𝒝 (2 * (m : ℝ)) := 𝓀 hcp_pos hcp_le_2m_r
    have hlog_nn : 0 ≤ 𝒝 (cp j : ℝ) := 𝓼 (by exact_mod_cast (le_trans (by omega : 1 ≤ 200) (le_trans hm_min (hcp_bounds j hj_mem).1)))
    refine ⟨?_, ?_, ?_⟩
    · have h1 : ((smoothPart m (A_mod (p4 i) a)).natDegree : ℝ) ≤ ((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) := by
        exact_mod_cast 𝒷 hdvd hsm_j.ne_zero
      calc ((smoothPart m (A_mod (p4 i) a)).natDegree : ℝ)
          ≤ 4 * 𝒝 (cp j : ℝ) * (cp j : ℝ) := h1.trans hdeg_j
        _ ≤ 4 * 𝒝 (2 * (m : ℝ)) * (2 * (m : ℝ)) := by
            have hmul := mul_le_mul hlog_le hcp_le_2m_r hcp_pos.le (hlog_nn.trans hlog_le)
            linarith
        _ = 8 * (m : ℝ) * 𝒝 (2 * (m : ℝ)) := by ring
    · have h1 : omegaP (smoothPart m (A_mod (p4 i) a)) ≤ omegaP (smoothPart (cp j) (A_mod (p4 i) a)) :=
        omegaP_le_of_monic_dvd hsm_m hsm_j hdvd
      have hceil : ⌈3 * (1 + 𝒝 (cp j : ℝ))⌉₊ ≤ ⌈3 * (1 + 𝒝 (2 * (m : ℝ)))⌉₊ := č (by linarith)
      omega
    · have h1 : (tauP (smoothPart m (A_mod (p4 i) a)) : ℝ) ≤ (tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) := by
        exact_mod_cast tauP_le_of_monic_dvd hsm_m hsm_j hdvd
      have hexp_pos : (0 : ℝ) ≤ (201 / 200 : ℝ) * 𝒝 2 := by
        have := 𝔝 (by norm_num : (1 : ℝ) < 2); positivity
      have hexp_le1 : (201 / 200 : ℝ) * 𝒝 2 ≤ 1 := by
        have hlog2 := 𝔳
        linarith
      have h2pow : (2 : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2) ≤ 2 := by
        calc (2 : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2) ≤ (2 : ℝ) ^ (1 : ℝ) := 𝒻 (by norm_num) hexp_le1
          _ = 2 := 𝔂 2
      calc (tauP (smoothPart m (A_mod (p4 i) a)) : ℝ)
          ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2) := h1.trans htau_j
        _ ≤ (2 * (m : ℝ)) ^ ((201 / 200 : ℝ) * 𝒝 2) := 𝓹 hcp_pos.le hcp_le_2m_r hexp_pos
        _ = (2 : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2) * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2) := 𝔆 (by norm_num) hm_rpos.le
        _ ≤ 2 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2) :=
            mul_le_mul_of_nonneg_right h2pow (𝒩 hm_rpos.le _)
  have hunion : prob M n (fun a => ¬ GoodAnatomy (M := M) (n := n) m_min m_max a) ≤
      ∑ i : Fin 4, ∑ j ∈ 𝒦 J, prob M n (fun a => ¬ (
        (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * 𝒝 (cp j) * (cp j : ℝ)) ∧
        (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + 𝒝 (cp j))⌉₊) ∧
        ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2)))) := by
    calc _ ≤ prob M n (fun a => ∃ i ∈ (𝒤 : Finset (Fin 4)), ∃ j ∈ 𝒦 J, ¬ (
              (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * 𝒝 (cp j) * (cp j : ℝ)) ∧
              (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + 𝒝 (cp j))⌉₊) ∧
              ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2)))) :=
            prob_mono M n (fun a ha h => by obtain ⟨i, j, hj, hbad⟩ := hcover a ha h; exact ⟨i, 𝒡 i, j, hj, hbad⟩)
      _ ≤ ∑ i : Fin 4, prob M n (fun a => ∃ j ∈ 𝒦 J, ¬ (
              (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * 𝒝 (cp j) * (cp j : ℝ)) ∧
              (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + 𝒝 (cp j))⌉₊) ∧
              ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2)))) :=
            prob_bUnion_le M n 𝒤 _
      _ ≤ _ := 𝒥 (fun i _ => prob_bUnion_le M n (𝒦 J) _)
  have hterm : ∀ i : Fin 4, ∀ j ∈ 𝒦 J,
      prob M n (fun a => ¬ (
        (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * 𝒝 (cp j) * (cp j : ℝ)) ∧
        (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + 𝒝 (cp j))⌉₊) ∧
        ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2)))) ≤ 𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * m_max : ℝ) ^ 8) * deltaP4 M n K_tot := by
    intro i j hj
    obtain ⟨hcp_ge, hcp_le⟩ := hcp_bounds j hj
    have hcp_200 : 200 ≤ cp j := le_trans hm_min hcp_ge
    have hcp_pos : (0 : ℝ) < (cp j : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 200) hcp_200)
    have hcp_le_r : (cp j : ℝ) ≤ 2 * (m_max : ℝ) := by exact_mod_cast hcp_le
    have hdeg_j : 4 * 𝒝 (cp j : ℝ) * (cp j : ℝ) ≤ (K_deg : ℝ) := by
      have hlog_le : 𝒝 (cp j : ℝ) ≤ 𝒝 (2 * (m_max : ℝ)) := 𝓀 hcp_pos hcp_le_r
      have hlog_nn : 0 ≤ 𝒝 (cp j : ℝ) := 𝓼 (by exact_mod_cast (le_trans (by omega : 1 ≤ 200) hcp_200))
      have hmul := mul_le_mul hlog_le hcp_le_r hcp_pos.le (hlog_nn.trans hlog_le)
      linarith
    have hK_j : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (cp j / 24) : ℕ) : ℝ)⌉₊ * (cp j / 24) ≤ K_tot := by
      have hdiv : cp j / 24 ≤ 2 * m_max / 24 := 𝕎 hcp_le
      have hmax : max 11 (cp j / 24) ≤ max 11 (2 * m_max / 24) := max_le_max le_rfl hdiv
      have hceil : ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (cp j / 24) : ℕ) : ℝ)⌉₊ ≤
          ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ := by
        apply č
        have hlog : 𝒝 ((max 11 (cp j / 24) : ℕ) : ℝ) ≤ 𝒝 ((max 11 (2 * m_max / 24) : ℕ) : ℝ) := 𝓀 (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _)))
            (by exact_mod_cast hmax)
        linarith
      have hmul : 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (cp j / 24) : ℕ) : ℝ)⌉₊ * (cp j / 24) ≤
          2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) := ļ (𝔮 2 hceil) hdiv
      omega
    have hcp := prob_bad_checkpoint_le (M := M) (n := n) (m := cp j) (K_deg := K_deg) (K_tot := K_tot)
      i hM hn hcp_200 hdeg_j hK_j
    have hrpow_le : (cp j : ℝ) ^ (-(1 / 160400 : ℝ)) ≤ (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) := by
      rw [𝔃 hcp_pos.le, 𝔃 (by exact_mod_cast hm_min_pos.le)]
      apply inv_anti₀ (𝓌 (by exact_mod_cast hm_min_pos) _)
      exact 𝓹 (by exact_mod_cast hm_min_pos.le) (by exact_mod_cast hcp_ge) (by norm_num)
    have hpow8 : ((2 * (cp j : ℝ)) ^ 8) ≤ (4 * (m_max : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 8
    have hdel_nn : 0 ≤ deltaP4 M n K_tot := 𝒿 (fun d _ => 𝒿 (fun c _ => deltaP4Term_nonneg M n K_tot d c))
    calc _ ≤ 𝒞 28 * (cp j : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((2 * (cp j : ℝ)) ^ 8) * deltaP4 M n K_tot := hcp
      _ ≤ 𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * (m_max : ℝ)) ^ 8) * deltaP4 M n K_tot := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hrpow_le (𝒺 _).le
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow8 (by norm_num)) hdel_nn
  calc prob M n (fun a => ¬ GoodAnatomy (M := M) (n := n) m_min m_max a)
      ≤ ∑ i : Fin 4, ∑ j ∈ 𝒦 J,
          (𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * m_max : ℝ) ^ 8) * deltaP4 M n K_tot) :=
        hunion.trans (𝒥 (fun i _ => 𝒥 (hterm i)))
    _ = 4 * (J : ℝ) * (𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * m_max : ℝ) ^ 8) * deltaP4 M n K_tot) := by
        simp [𝒼, nsmul_eq_mul]; ring

lemma smoothPart_dvd_of_monic_dvd {p m : ℕ} [Fact p.Prime] {E A : (ZMod p)[X]}
    (hEm : E.Monic) (hAm : A.Monic) (hdvd : E ∣ A) :
    smoothPart m E ∣ smoothPart m A := by
  rcases hdvd with ⟨Q, hQ⟩
  have hQm : Q.Monic := by
    have hlc := hAm.leadingCoeff
    rw [hQ, 𝓍, hEm.leadingCoeff, one_mul] at hlc
    exact hlc
  unfold smoothPart
  rw [hQ, normalizedFactors_mul_of_monic hEm hQm, 𝕆, 𝔴]
  exact dvd_mul_right _ _

lemma roughPart_dvd_of_monic_dvd {p m : ℕ} [Fact p.Prime] {E A : (ZMod p)[X]}
    (hEm : E.Monic) (hAm : A.Monic) (hdvd : E ∣ A) :
    roughPart m E ∣ roughPart m A := by
  rcases hdvd with ⟨Q, hQ⟩
  have hQm : Q.Monic := by
    have hlc := hAm.leadingCoeff
    rw [hQ, 𝓍, hEm.leadingCoeff, one_mul] at hlc
    exact hlc
  unfold roughPart
  rw [hQ, normalizedFactors_mul_of_monic hEm hQm, 𝕆, 𝔴]
  exact dvd_mul_right _ _

lemma smoothPart_mul_of_isSmooth_isRough {p m : ℕ} [Fact p.Prime] {B E : (ZMod p)[X]}
    (hB : IsSmooth m B) (hE : IsRough m E) :
    smoothPart m (B * E) = B ∧ roughPart m (B * E) = E := by
  have hsm : smoothPart m (B * E) = smoothPart m B * smoothPart m E := by
    unfold smoothPart
    rw [normalizedFactors_mul_of_monic hB.1 hE.1, 𝕆, 𝔴]
  have hr : roughPart m (B * E) = roughPart m B * roughPart m E := by
    unfold roughPart
    rw [normalizedFactors_mul_of_monic hB.1 hE.1, 𝕆, 𝔴]
  have hsmE : smoothPart m E = 1 := by
    unfold smoothPart
    have h0 : (UniqueFactorizationMonoid.normalizedFactors E).filter
        (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m) = 0 :=
      𝕦.mpr (fun I hI h => hE.2 I hI h)
    rw [h0, 𝕑]
  have hrB : roughPart m B = 1 := by
    unfold roughPart
    have h0 : (UniqueFactorizationMonoid.normalizedFactors B).filter
        (fun I => ¬ (I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)) = 0 :=
      𝕦.mpr (fun I hI hnot => hnot (hB.2 I hI))
    rw [h0, 𝕑]
  rw [hsm, smoothPart_eq_self_of_isSmooth hB, hsmE, mul_one,
      hr, hrB, one_mul, roughPart_eq_self_of_isRough hE]
  exact ⟨rfl, rfl⟩

lemma isRough_mono {p m₁ m₂ : ℕ} [Fact p.Prime] {E : (ZMod p)[X]}
    (hm : m₁ ≤ m₂) (hE : IsRough m₂ E) : IsRough m₁ E :=
  ⟨hE.1, fun I hI ⟨hc0, hdeg⟩ => hE.2 I hI ⟨hc0, hdeg.trans hm⟩⟩

lemma coeff_zero_ne_of_monic_dvd {p : ℕ} [Fact p.Prime] {E D : (ZMod p)[X]}
    (hD0 : D.coeff 0 ≠ 0) (hdvd : E ∣ D) : E.coeff 0 ≠ 0 := by
  rcases hdvd with ⟨Q, hQ⟩
  intro hE0
  apply hD0
  rw [hQ, 𝓊, hE0, zero_mul]

lemma sum_inv_normP_smooth_le {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (S : Finset (ZMod p)[X]) (hS : ∀ B ∈ S, IsSmooth m B) :
    ∑ B ∈ S, 1 / normP p B ≤ 𝒞 3 * (m : ℝ) := by
  have heul := sum_inv_normP_le_euler_prod (IrredLe p m)
    (fun f hf => ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1, (mem_IrredLe.mp hf).2.1⟩)
    S (fun B hB => ⟨(hS B hB).1, fun f hf => mem_IrredLe_of_isSmooth (hS B hB) hf⟩)
  have hm_rpos : (0 : ℝ) < m := 𝒾.mpr hm
  have hprod_inv : (∏ f ∈ IrredLe p m, (1 - 1 / normP p f))⁻¹ ≤ 𝒞 3 * (m : ℝ) := by
    rw [← 𝔀]
    have hpt : ∀ f ∈ IrredLe p m, (1 - 1 / normP p f)⁻¹ ≤ 𝒞 (1 / normP p f + 2 / (normP p f) ^ 2) := by
      intro f hf
      set x := 1 / normP p f
      have h2 : (2 : ℝ) ≤ normP p f := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
      have hx0 : 0 ≤ x := div_nonneg zero_le_one (normP_nonneg f)
      have hx1 : x ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
      have h1x : 0 < 1 - x := by linarith
      rw [← 𝓉 (inv_pos.mpr h1x)]
      apply 𝓋.mpr
      have hlog : 𝒝 (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := 𝓚 (inv_pos.mpr h1x)
      have halg : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
        rw [inv_eq_one_div]
        have h1 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
        rw [h1, div_le_iff₀ h1x]
        nlinarith
      have hsq : 2 * x ^ 2 = 2 / (normP p f) ^ 2 := by simp [x]; ring
      linarith
    calc ∏ f ∈ IrredLe p m, (1 - 1 / normP p f)⁻¹
        ≤ ∏ f ∈ IrredLe p m, 𝒞 (1 / normP p f + 2 / (normP p f) ^ 2) := 𝓃 (fun f hf => inv_nonneg.mpr (by
            have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
            have : 1 / normP p f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
            linarith)) hpt
      _ = 𝒞 (∑ f ∈ IrredLe p m, 1 / normP p f + 2 * ∑ f ∈ IrredLe p m, 1 / (normP p f) ^ 2) := by
          rw [← 𝕬, 𝒪, ← 𝓇]
          congr 1; apply 𝒠 rfl; intro f _; ring
      _ ≤ 𝒞 ((1 + 𝒝 m) + 2) := by
          apply 𝓋.mpr
          linarith [sum_inv_normP_IrredLe_le p m hm, sum_inv_normP_sq_IrredLe_le p m]
      _ = 𝒞 3 * 𝒞 (𝒝 m) := by rw [← 𝓒]; congr 1; ring
      _ = 𝒞 3 * (m : ℝ) := by rw [𝓉 hm_rpos]
  exact heul.trans hprod_inv

lemma single_prime_divisor_main_le {p m K_deg k_i v : ℕ} [Fact p.Prime]
    (hm : 200 ≤ m)
    (hv : 4 * ∑ f ∈ IrredLe p (m / 24), 1 / normP p f ≤ (2 * v + 1 : ℝ))
    (hdeg_room : K_deg + 2 * v * (m / 24) ≤ k_i)
    (SB : Finset (ZMod p)[X])
    (hSB : ∀ B ∈ SB, IsSmooth m B ∧ B.natDegree ≤ K_deg ∧
      (tauP B : ℝ) ≤ 2 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2))
    (SE : (ZMod p)[X] → Finset (ZMod p)[X])
    (hSE : ∀ B ∈ SB, ∀ E ∈ SE B, IsRough m E ∧
      ∃ E' ∈ monicDivisors B, E'.natDegree + E.natDegree = k_i) :
    (2 * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)) *
      (∑ x ∈ SB.sigma SE, 1 / normP p (x.1 * x.2)) ≤ 𝒞 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1) := by
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := 𝒾.mpr hm_pos
  have hprod_le : ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) ≤ 48 / (m : ℝ) := by
    have h1 := prod_one_sub_inv_normP_le p (m / 24)
    have h2 : (m : ℝ) ≤ 24 * ((m / 24 : ℕ) + 1 : ℝ) := by
      have : m ≤ 24 * (m / 24 + 1) := by omega
      exact_mod_cast this
    calc _ ≤ 2 / ((m / 24 : ℕ) + 1 : ℝ) := h1
      _ ≤ 48 / (m : ℝ) := by rw [div_le_div_iff₀ (by positivity) hm_rpos]; linarith
  have hprod_nn : 0 ≤ ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) := 𝓄 (fun f hf => by
      have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
      have : 1 / normP p f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
      linarith)
  have hsumE : ∀ B ∈ SB, ∑ E ∈ SE B, 1 / normP p E ≤
      192 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1) := by
    intro B hB
    have hB_s := (hSB B hB).1
    have hB_deg := (hSB B hB).2.1
    have hB_tau := (hSB B hB).2.2
    let U := (monicDivisors B).biUnion (fun E' => (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)))
    have hsub : SE B ⊆ U := by
      intro E hE
      obtain ⟨hEr, E', hE'div, hdeg_eq⟩ := hSE B hB E hE
      refine 𝓠.mpr ⟨E', hE'div, 𝒜.mpr ⟨?_, isRough_mono (𝔲 m 24) hEr⟩⟩
      exact mem_MonicPoly.mpr ⟨hEr.1, by omega⟩
    have hsumU : ∑ E ∈ SE B, 1 / normP p E ≤
        ∑ E' ∈ monicDivisors B, ∑ E ∈ (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)), 1 / normP p E := by
      refine (𝒭 hsub (fun E _ _ => div_nonneg zero_le_one (normP_nonneg E))).trans ?_
      have hbi : ∀ s : Finset (ZMod p)[X], ∑ E ∈ s.biUnion (fun E' => (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24))), 1 / normP p E ≤
          ∑ E' ∈ s, ∑ E ∈ (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)), 1 / normP p E := by
        intro s; induction s using 𝕻 with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, 𝔁 ha]
          set A1 := (MonicPoly p (k_i - a.natDegree)).filter (IsRough (m / 24))
          set A2 := s.biUnion (fun E' => (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)))
          have hui := Finset.sum_union_inter (s₁ := A1) (s₂ := A2) (f := fun E => 1 / normP p E)
          have hnn : 0 ≤ ∑ E ∈ A1 ∩ A2, 1 / normP p E := 𝒿 (fun E _ => div_nonneg zero_le_one (normP_nonneg E))
          linarith
      exact hbi (monicDivisors B)
    have hinner : ∀ E' ∈ monicDivisors B,
        ∑ E ∈ (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)), 1 / normP p E ≤ 96 / (m : ℝ) := by
      intro E' hE'
      have hE'deg : E'.natDegree ≤ K_deg :=
        (𝒷 ((mem_monicDivisors hB_s.1).mp hE').2 hB_s.1.ne_zero).trans hB_deg
      set j := k_i - E'.natDegree
      have hj_ge : 2 * v * (m / 24) ≤ j := by omega
      have hsum_eq : ∑ E ∈ (MonicPoly p j).filter (IsRough (m / 24)), 1 / normP p E =
          (((MonicPoly p j).filter (IsRough (m / 24))).card : ℝ) / (p : ℝ) ^ j := by
        have hconst : ∑ E ∈ (MonicPoly p j).filter (IsRough (m / 24)), 1 / normP p E =
            ∑ _E ∈ (MonicPoly p j).filter (IsRough (m / 24)), (1 / (p : ℝ) ^ j) := 𝒠 rfl (fun E hE => by
            rw [normP, (mem_MonicPoly.mp (𝒜.mp hE).1).2])
        rw [hconst, 𝒼, nsmul_eq_mul, mul_one_div]
      rw [hsum_eq]
      have hcr := card_rough_MonicPoly_le hv hj_ge
      have h248 : 2 * (48 / (m : ℝ)) = 96 / (m : ℝ) := by ring
      linarith
    calc ∑ E ∈ SE B, 1 / normP p E
        ≤ ∑ _E' ∈ monicDivisors B, (96 / (m : ℝ)) := hsumU.trans (𝒥 hinner)
      _ = ((monicDivisors B).card : ℝ) * (96 / (m : ℝ)) := by rw [𝒼, nsmul_eq_mul]
      _ = (tauP B : ℝ) * (96 / (m : ℝ)) := by rw [card_monicDivisors_eq_tauP hB_s.1]
      _ ≤ (2 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2)) * (96 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hB_tau (by positivity)
      _ = 192 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1) := by
          rw [ĺ hm_rpos, 𝔂]; ring
  have hsig : ∑ x ∈ SB.sigma SE, 1 / normP p (x.1 * x.2) ≤
      (𝒞 3 * (m : ℝ)) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1)) := by
    rw [𝕣]
    have hsplit : ∑ B ∈ SB, ∑ E ∈ SE B, 1 / normP p (B * E) =
        ∑ B ∈ SB, (1 / normP p B) * ∑ E ∈ SE B, 1 / normP p E := by
      apply 𝒠 rfl; intro B hB
      rw [𝒪]
      apply 𝒠 rfl; intro E hE
      rw [normP_mul (hSB B hB).1.1.ne_zero (hSE B hB E hE).1.1.ne_zero, one_div_mul_one_div]
    rw [hsplit]
    calc ∑ B ∈ SB, (1 / normP p B) * ∑ E ∈ SE B, 1 / normP p E
        ≤ ∑ B ∈ SB, (1 / normP p B) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1)) := 𝒥 (fun B hB => mul_le_mul_of_nonneg_left (hsumE B hB) (div_nonneg zero_le_one (normP_nonneg B)))
      _ = (∑ B ∈ SB, 1 / normP p B) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1)) :=
          (𝕓 _ _ _).symm
      _ ≤ (𝒞 3 * (m : ℝ)) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1)) :=
          mul_le_mul_of_nonneg_right (sum_inv_normP_smooth_le hm_pos SB (fun B hB => (hSB B hB).1)) (by positivity)
  have hconst : (96 : ℝ) * 192 * 𝒞 3 ≤ 𝒞 13 := by
    have hgt : (2.71 : ℝ) < 𝒞 1 := lt_trans (by norm_num) 𝕛
    have h10 : 𝒞 10 = (𝒞 1) ^ 10 := by rw [← 𝒯]; norm_num
    have hpow : (2.71 : ℝ) ^ 10 < (𝒞 1) ^ 10 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    have hnum : (96 : ℝ) * 192 < (2.71 : ℝ) ^ 10 := by norm_num
    have h13 : 𝒞 10 * 𝒞 3 = 𝒞 13 := by rw [← 𝓒]; norm_num
    nlinarith [𝒺 3]
  have h248 : 2 * (48 / (m : ℝ)) = 96 / (m : ℝ) := by ring
  calc (2 * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)) * (∑ x ∈ SB.sigma SE, 1 / normP p (x.1 * x.2))
      ≤ (96 / (m : ℝ)) * ((𝒞 3 * (m : ℝ)) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1))) :=
        mul_le_mul (by linarith) hsig (𝒿 (fun _ _ => div_nonneg zero_le_one (normP_nonneg _))) (by positivity)
    _ = ((96 : ℝ) * 192 * 𝒞 3) * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1) := by
        field_simp
    _ ≤ 𝒞 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1) :=
        mul_le_mul_of_nonneg_right hconst (𝒩 hm_rpos.le _)

lemma prob_good_divisor_deg_tuple_le {M n m_min m_max m k K_tot : ℕ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm200 : 200 ≤ m) (hm_lo : m_min ≤ m) (hm_hi : m ≤ m_max)
    (k_tup : Fin 4 → ℕ)
    (hk_lo : ∀ i, ⌊8 * (m : ℝ) * 𝒝 (2 * (m : ℝ))⌋₊ +
      2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ k_tup i)
    (hk_hi : ∀ i, k_tup i ≤ k)
    (hK_tot : k + ⌊8 * (m : ℝ) * 𝒝 (2 * (m : ℝ))⌋₊ +
      2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    prob M n (fun a => GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = k_tup i ∧ E ∣ A_mod (p4 i) a) ≤
      (𝒞 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1)) ^ 4 +
      ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4 * deltaP4 M n K_tot := by
  set K_deg := ⌊8 * (m : ℝ) * 𝒝 (2 * (m : ℝ))⌋₊
  set v := ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := 𝒾.mpr hm_pos
  have hv_ok : ∀ i : Fin 4, 4 * ∑ f ∈ IrredLe (p4 i) (m / 24), 1 / normP (p4 i) f ≤ (2 * v + 1 : ℝ) := by
    intro i
    have hm24 : 1 ≤ m / 24 := by omega
    have hsum := sum_inv_normP_IrredLe_le (p4 i) (m / 24) hm24
    have hlog_le : 𝒝 ((m / 24 : ℕ) : ℝ) ≤ 𝒝 ((max 11 (m / 24) : ℕ) : ℝ) := 𝓀 (𝒾.mpr hm24) (by exact_mod_cast le_max_right 11 (m / 24))
    have hv_ge : (3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m / 24) : ℕ) : ℝ) ≤ (v : ℝ) := 𝔘 _
    linarith
  let SB (i : Fin 4) : Finset (ZMod (p4 i))[X] :=
    (MonicPolyLe (p4 i) K_deg).filter (fun B =>
      IsSmooth m B ∧
      omegaP B < ⌈3 * (1 + 𝒝 (2 * (m : ℝ)))⌉₊ ∧
      (tauP B : ℝ) ≤ 2 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2))
  let SE (i : Fin 4) (B : (ZMod (p4 i))[X]) : Finset (ZMod (p4 i))[X] :=
    (MonicPolyLe (p4 i) (k_tup i)).filter (fun E =>
      IsRough m E ∧ E.coeff 0 ≠ 0 ∧ ∃ E' ∈ monicDivisors B, E'.natDegree + E.natDegree = k_tup i)
  let C_i (i : Fin 4) : Finset (Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X]) := (SB i).sigma (SE i)
  let C : Finset ((i : Fin 4) → Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X]) := 𝒢 C_i
  have hcover : ∀ a ∈ sampleSpace M n,
      (GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = k_tup i ∧ E ∣ A_mod (p4 i) a) →
      ∃ x ∈ C, ∀ i : Fin 4, (x i).1 * (x i).2 ∣ A_mod (p4 i) a ∧
        ∀ f ∈ IrredLe (p4 i) (m / 24), ¬ ((x i).1 * (x i).2 * f ∣ A_mod (p4 i) a) := by
    intro a _ ⟨hgood, hex⟩
    choose E hEm hEc0 hEdeg hEdvd using hex
    let x : (i : Fin 4) → Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X] :=
      fun i => ⟨smoothPart m (A_mod (p4 i) a), roughPart m (E i)⟩
    refine ⟨x, 𝒣.mpr (fun i => ?_), fun i => ?_⟩
    · obtain ⟨hdeg_a, hom_a, htau_a⟩ := hgood i m hm_lo hm_hi
      have hB_deg : (smoothPart m (A_mod (p4 i) a)).natDegree ≤ K_deg := 𝖉 hdeg_a
      have hB_mem : smoothPart m (A_mod (p4 i) a) ∈ SB i :=
        𝒜.mpr ⟨mem_MonicPolyLe.mpr ⟨smoothPart_monic m _, hB_deg⟩,
          isSmooth_smoothPart m _, hom_a, htau_a⟩
      have hE_split := smoothPart_mul_roughPart m (hEm i)
      have hE'_dvd : smoothPart m (E i) ∣ smoothPart m (A_mod (p4 i) a) :=
        smoothPart_dvd_of_monic_dvd (hEm i) (A_mod_monic (p4 i) a) (hEdvd i)
      have hE'_mem : smoothPart m (E i) ∈ monicDivisors (smoothPart m (A_mod (p4 i) a)) :=
        (mem_monicDivisors (smoothPart_monic m _)).mpr ⟨smoothPart_monic m _, hE'_dvd⟩
      have hdeg_add : (smoothPart m (E i)).natDegree + (roughPart m (E i)).natDegree = k_tup i := by
        rw [← 𝒲 (smoothPart_monic m _).ne_zero (roughPart_monic m _).ne_zero,
          hE_split, hEdeg i]
      have hE''_c0 : (roughPart m (E i)).coeff 0 ≠ 0 :=
        coeff_zero_ne_of_monic_dvd (hEc0 i) ⟨smoothPart m (E i), by rw [mul_comm, hE_split]⟩
      have hE''_mem : roughPart m (E i) ∈ SE i (smoothPart m (A_mod (p4 i) a)) :=
        𝒜.mpr ⟨mem_MonicPolyLe.mpr ⟨roughPart_monic m _, by omega⟩,
          isRough_roughPart m _, hE''_c0, smoothPart m (E i), hE'_mem, hdeg_add⟩
      exact 𝓜.mpr ⟨hB_mem, hE''_mem⟩
    · have hAm := A_mod_monic (p4 i) a
      have hA_split := smoothPart_mul_roughPart m hAm
      have hE''_dvd_r : roughPart m (E i) ∣ roughPart m (A_mod (p4 i) a) :=
        roughPart_dvd_of_monic_dvd (hEm i) hAm (hEdvd i)
      constructor
      · rw [← hA_split]
        exact mul_dvd_mul_left _ hE''_dvd_r
      · intro f hf hdvd
        rw [← hA_split, mul_assoc, mul_dvd_mul_iff_left (smoothPart_monic m _).ne_zero] at hdvd
        have hf_dvd : f ∣ roughPart m (A_mod (p4 i) a) := (dvd_mul_left _ _).trans hdvd
        have hf_m : f ∈ IrredLe (p4 i) m := by
          rcases mem_IrredLe.mp hf with ⟨h1, h2, h3, h4, h5⟩
          exact mem_IrredLe.mpr ⟨h1, h2, h3.trans (𝔲 m 24), h4, h5⟩
        exact (isRough_iff_not_dvd_IrredLe (roughPart_monic m _)).mp (isRough_roughPart m _) f hf_m hf_dvd
  let Pset : Finset ((i : Fin 4) → Finset (ZMod (p4 i))[X]) := 𝒢 (fun i : Fin 4 => (IrredLe (p4 i) (m / 24)).powerset.filter (fun s => s.card ≤ 2 * v))
  have hsieve : prob M n (fun a => GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = k_tup i ∧ E ∣ A_mod (p4 i) a) ≤
      (∑ x ∈ C, (16 / ∏ i, normP (p4 i) ((x i).1 * (x i).2)) *
        (∏ i, ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f))) +
      (∑ x ∈ C, ∑ S ∈ Pset,
        |prob M n (fun a => ∀ i, (x i).1 * (x i).2 * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
          1 / ∏ i, normP (p4 i) ((x i).1 * (x i).2 * ∏ f ∈ S i, f)|) := by
    rw [← 𝓇]
    calc _ ≤ ∑ x ∈ C, prob M n (fun a => ∀ i : Fin 4, (x i).1 * (x i).2 ∣ A_mod (p4 i) a ∧
              ∀ f ∈ IrredLe (p4 i) (m / 24), ¬ ((x i).1 * (x i).2 * f ∣ A_mod (p4 i) a)) :=
            (prob_mono M n hcover).trans (prob_bUnion_le M n C _)
      _ ≤ _ := 𝒥 (fun x hx => by
            have hBm : ∀ i : Fin 4, ((x i).1 * (x i).2).Monic := fun i => by
              have hxi := 𝓜.mp (𝒣.mp hx i)
              exact (𝒜.mp hxi.1).2.1.1.mul (𝒜.mp hxi.2).2.1.1
            exact brun_sieve_p4 hM hn hBm (fun i => IrredLe (p4 i) (m / 24)) (fun _ => 𝕱) hv_ok)
  have hMain : ∑ x ∈ C, (16 / ∏ i, normP (p4 i) ((x i).1 * (x i).2)) *
        (∏ i, ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) ≤
      (𝒞 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1)) ^ 4 := by
    have hfactor : ∑ x ∈ C, (16 / ∏ i, normP (p4 i) ((x i).1 * (x i).2)) *
          (∏ i, ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) =
        ∏ i : Fin 4, ((2 * ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) *
          ∑ y ∈ C_i i, 1 / normP (p4 i) (y.1 * y.2)) := by
      rw [𝓰, 𝓰, 𝓑, 𝓅, 𝓈]
      rw [𝔥 C_i (fun i y => 1 / normP (p4 i) (y.1 * y.2))]
      have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
      rw [h16, 𝒪]
      apply 𝒠 rfl; intro x _
      rw [𝔎, 𝔟]
      ring
    rw [hfactor]
    have hsingle : ∀ i : Fin 4,
        (2 * ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) *
          (∑ y ∈ C_i i, 1 / normP (p4 i) (y.1 * y.2)) ≤ 𝒞 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1) := by
      intro i
      exact single_prime_divisor_main_le hm200 (hv_ok i) (hk_lo i) (SB i)
        (fun B hB => ⟨(𝒜.mp hB).2.1, (mem_MonicPolyLe.mp (𝒜.mp hB).1).2,
          (𝒜.mp hB).2.2.2⟩)
        (SE i) (fun B _ E hE => ⟨(𝒜.mp hE).2.1, (𝒜.mp hE).2.2.2⟩)
    calc ∏ i : Fin 4, ((2 * ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) *
            ∑ y ∈ C_i i, 1 / normP (p4 i) (y.1 * y.2))
        ≤ ∏ _i : Fin 4, (𝒞 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1)) := 𝓃 (fun i _ => mul_nonneg
            (mul_nonneg (by norm_num) (𝓄 (fun f hf => by
              have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
              have : 1 / normP (p4 i) f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
              linarith)))
            (𝒿 (fun _ _ => div_nonneg zero_le_one (normP_nonneg _))))
            (fun i _ => hsingle i)
      _ = (𝒞 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1)) ^ 4 := by
          rw [𝓑, 𝓅, 𝓈]
  have hRem : ∑ x ∈ C, ∑ S ∈ Pset,
        |prob M n (fun a => ∀ i, (x i).1 * (x i).2 * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
          1 / ∏ i, normP (p4 i) ((x i).1 * (x i).2 * ∏ f ∈ S i, f)| ≤
      ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4 * deltaP4 M n K_tot := by
    let P := C ×ˢ Pset
    let toD : (((i : Fin 4) → Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X]) ×
        ((i : Fin 4) → Finset (ZMod (p4 i))[X])) → ((i : Fin 4) → (ZMod (p4 i))[X]) :=
      fun z i => (z.1 i).1 * (z.1 i).2 * ∏ f ∈ z.2 i, f
    rw [← 𝔄]
    have hfiber : ∑ z ∈ P, |prob M n (fun a => ∀ i, toD z i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toD z i)| =
        ∑ D ∈ P.image toD, ((P.filter (fun z => toD z = D)).card : ℝ) *
          |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| := by
      rw [← 𝔺 (g := toD) (fun z hz => 𝔱 toD hz)]
      apply 𝒠 rfl; intro D _
      calc ∑ z ∈ P.filter (fun z => toD z = D),
              |prob M n (fun a => ∀ i, toD z i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toD z i)|
          = ∑ _z ∈ P.filter (fun z => toD z = D),
              |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| := 𝒠 rfl (fun z hz => by rw [(𝒜.mp hz).2])
        _ = _ := by rw [𝒼, nsmul_eq_mul]
    change ∑ z ∈ P, |prob M n (fun a => ∀ i, toD z i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toD z i)| ≤ _
    rw [hfiber]
    have hcard_fiber : ∀ D ∈ P.image toD,
        ((P.filter (fun z => toD z = D)).card : ℝ) ≤ ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4 := by
      intro D hD
      rcases 𝒳.mp hD with ⟨z0, hz0, rfl⟩
      let fib_i (i : Fin 4) : Finset ((ZMod (p4 i))[X] × Finset (ZMod (p4 i))[X]) :=
        ((SB i) ×ˢ ((IrredLe (p4 i) (m / 24)).powerset.filter (fun s => s.card ≤ 2 * v))).filter
          (fun bs => bs.1 * (∏ f ∈ bs.2, f) = smoothPart m (toD z0 i))
      let proj : (((i : Fin 4) → Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X]) ×
          ((i : Fin 4) → Finset (ZMod (p4 i))[X])) →
          ((i : Fin 4) → (ZMod (p4 i))[X] × Finset (ZMod (p4 i))[X]) :=
        fun z i => ((z.1 i).1, z.2 i)
      have hsmooth_eq : ∀ z ∈ P, ∀ i : Fin 4,
          smoothPart m (toD z i) = (z.1 i).1 * ∏ f ∈ z.2 i, f ∧
          roughPart m (toD z i) = (z.1 i).2 := by
        intro z hz i
        have hzp := 𝒱.mp hz
        have hxi := 𝓜.mp (𝒣.mp hzp.1 i)
        have hBs : IsSmooth m (z.1 i).1 := (𝒜.mp hxi.1).2.1
        have hEr : IsRough m (z.1 i).2 := (𝒜.mp hxi.2).2.1
        have hSsub : z.2 i ⊆ IrredLe (p4 i) (m / 24) :=
          𝒧.mp (𝒜.mp (𝒣.mp hzp.2 i)).1
        have hGs : IsSmooth m (∏ f ∈ z.2 i, f) := by
          have hGm : (∏ f ∈ z.2 i, f).Monic :=
            monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hSsub hf)).1)
          refine ⟨hGm, fun f hf => ?_⟩
          have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ g ∈ z.2 i, g) = (z.2 i).val := by
            rw [𝔞, 𝕟]
            exact normalizedFactors_of_monic_prod _ (fun g hg =>
              ⟨(mem_IrredLe.mp (hSsub hg)).1, (mem_IrredLe.mp (hSsub hg)).2.2.2.1⟩)
          rw [hnf] at hf
          exact ⟨(mem_IrredLe.mp (hSsub hf)).2.2.2.2, (mem_IrredLe.mp (hSsub hf)).2.2.1.trans (𝔲 m 24)⟩
        have hBGs : IsSmooth m ((z.1 i).1 * ∏ f ∈ z.2 i, f) := by
          refine ⟨hBs.1.mul hGs.1, fun f hf => ?_⟩
          rw [normalizedFactors_mul_of_monic hBs.1 hGs.1, 𝔹] at hf
          rcases hf with h1 | h2
          · exact hBs.2 f h1
          · exact hGs.2 f h2
        have hrew : toD z i = ((z.1 i).1 * ∏ f ∈ z.2 i, f) * (z.1 i).2 := by
          dsimp only [toD]; ring
        rw [hrew]
        exact smoothPart_mul_of_isSmooth_isRough hBGs hEr
      have hmaps : ∀ z ∈ P.filter (fun z => toD z = toD z0), proj z ∈ 𝒢 fib_i := by
        intro z hz
        rcases 𝒜.mp hz with ⟨hzP, hzEq⟩
        rw [𝒣]
        intro i
        have hzp := 𝒱.mp hzP
        have hxi := 𝓜.mp (𝒣.mp hzp.1 i)
        refine 𝒜.mpr ⟨𝒱.mpr ⟨hxi.1, 𝒣.mp hzp.2 i⟩, ?_⟩
        have h1 := (hsmooth_eq z hzP i).1
        rw [hzEq] at h1
        exact h1.symm
      have hinj : 𝕼 proj (P.filter (fun z => toD z = toD z0)) := by
        intro z₁ hz₁ z₂ hz₂ hEq
        rcases 𝒜.mp hz₁ with ⟨hz₁P, hz₁Eq⟩
        rcases 𝒜.mp hz₂ with ⟨hz₂P, hz₂Eq⟩
        have h1 : ∀ i, (z₁.1 i).1 = (z₂.1 i).1 := fun i => congr_arg Prod.fst (congr_fun hEq i)
        have hS : z₁.2 = z₂.2 := funext (fun i => congr_arg Prod.snd (congr_fun hEq i))
        have h2 : ∀ i, (z₁.1 i).2 = (z₂.1 i).2 := fun i => by
          have hr1 := (hsmooth_eq z₁ hz₁P i).2
          have hr2 := (hsmooth_eq z₂ hz₂P i).2
          rw [hz₁Eq] at hr1; rw [hz₂Eq] at hr2
          exact hr1.symm.trans hr2
        refine Prod.ext (funext (fun i => ?_)) hS
        exact Sigma.ext (h1 i) (heq_of_eq (h2 i))
      have hcard_le : (P.filter (fun z => toD z = toD z0)).card ≤ ∏ i : Fin 4, (fib_i i).card := by
        calc (P.filter (fun z => toD z = toD z0)).card
            ≤ (𝒢 fib_i).card := 𝕌 proj hmaps hinj
          _ = ∏ i : Fin 4, (fib_i i).card := 𝓸 fib_i
      have hfib_i_le : ∀ i : Fin 4, ((fib_i i).card : ℝ) ≤ (2 ^ 12 : ℝ) * (m : ℝ) ^ 5 := by
        intro i
        have hcard2 : (fib_i i).card ≤ 2 ^ omegaP (smoothPart m (toD z0 i)) := by
          apply card_factorizations_squarefree_le _ (smoothPart_monic m _)
          intro bs hbs
          rcases 𝒜.mp hbs with ⟨hbsp, hbeq⟩
          have hbp := 𝒱.mp hbsp
          have hSsub := 𝒧.mp (𝒜.mp hbp.2).1
          exact ⟨(𝒜.mp hbp.1).2.1.1,
            fun f hf => ⟨(mem_IrredLe.mp (hSsub hf)).1, (mem_IrredLe.mp (hSsub hf)).2.2.2.1⟩,
            hbeq⟩
        have hz0p := 𝒱.mp hz0
        have hx0i := 𝓜.mp (𝒣.mp hz0p.1 i)
        have hB0m : (z0.1 i).1.Monic := (𝒜.mp hx0i.1).2.1.1
        have hB0om : omegaP (z0.1 i).1 < ⌈3 * (1 + 𝒝 (2 * (m : ℝ)))⌉₊ := (𝒜.mp hx0i.1).2.2.1
        have hS0p := 𝒜.mp (𝒣.mp hz0p.2 i)
        have hS0sub := 𝒧.mp hS0p.1
        have hG0m : (∏ f ∈ z0.2 i, f).Monic :=
          monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hS0sub hf)).1)
        have hom_G0 : omegaP (∏ f ∈ z0.2 i, f) ≤ (z0.2 i).card := by
          unfold omegaP
          have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ f ∈ z0.2 i, f) = (z0.2 i).val := by
            rw [𝔞, 𝕟]
            exact normalizedFactors_of_monic_prod _ (fun f hf =>
              ⟨(mem_IrredLe.mp (hS0sub hf)).1, (mem_IrredLe.mp (hS0sub hf)).2.2.2.1⟩)
          rw [hnf]; exact 𝕖 _
        have hom_le : omegaP (smoothPart m (toD z0 i)) ≤
            ⌈3 * (1 + 𝒝 (2 * (m : ℝ)))⌉₊ + 2 * v := by
          rw [(hsmooth_eq z0 hz0 i).1]
          have h1 := omegaP_mul_le hB0m hG0m
          omega
        have hlogm_nn : 0 ≤ 𝒝 m := 𝓼 (by exact_mod_cast hm_pos)
        have hlog2 : 𝒝 2 < 0.7 := lt_trans 𝔳 (by norm_num)
        have hlog2m : 𝒝 (2 * (m : ℝ)) = 𝒝 2 + 𝒝 m :=
          Real.log_mul (by norm_num) hm_rpos.ne'
        have hlog_max_nn : 0 ≤ 𝒝 ((max 11 (m / 24) : ℕ) : ℝ) := 𝓼 (by exact_mod_cast (le_trans (by omega : 1 ≤ 11) (le_max_left 11 (m / 24))))
        have hlog_max : 𝒝 ((max 11 (m / 24) : ℕ) : ℝ) ≤ 𝒝 m := 𝓀 (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _)))
            (by exact_mod_cast (max_le (by omega) (by omega) : max 11 (m / 24) ≤ m))
        have hK_lt : (⌈3 * (1 + 𝒝 (2 * (m : ℝ)))⌉₊ : ℝ) < 3 * (1 + 𝒝 (2 * (m : ℝ))) + 1 := 𝓮 (by linarith [𝔝 (by norm_num : (1 : ℝ) < 2)])
        have hv_lt : (v : ℝ) < 3 / 2 + 2 * 𝒝 ((max 11 (m / 24) : ℕ) : ℝ) + 1 := 𝓮 (by linarith)
        have hom_real : (omegaP (smoothPart m (toD z0 i)) : ℝ) ≤ 7 * 𝒝 m + 12 := by
          have h1 : (omegaP (smoothPart m (toD z0 i)) : ℝ) ≤
              (⌈3 * (1 + 𝒝 (2 * (m : ℝ)))⌉₊ : ℝ) + 2 * (v : ℝ) := by exact_mod_cast hom_le
          linarith
        have h2pow : (2 : ℝ) ^ omegaP (smoothPart m (toD z0 i)) ≤ (2 ^ 12 : ℝ) * (m : ℝ) ^ 5 := by
          have hrew : (2 : ℝ) ^ omegaP (smoothPart m (toD z0 i)) = 𝒞 ((omegaP (smoothPart m (toD z0 i)) : ℝ) * 𝒝 2) := by
            rw [𝒯, 𝓉 (by norm_num)]
          have hrhs : (2 ^ 12 : ℝ) * (m : ℝ) ^ 5 = 𝒞 (12 * 𝒝 2 + 5 * 𝒝 m) := by
            rw [𝓒, show (12 : ℝ) * 𝒝 2 = ((12 : ℕ) : ℝ) * 𝒝 2 by norm_num,
              show (5 : ℝ) * 𝒝 m = ((5 : ℕ) : ℝ) * 𝒝 m by norm_num, 𝒯, 𝒯, 𝓉 (by norm_num), 𝓉 hm_rpos]
          rw [hrew, hrhs]
          apply 𝓋.mpr
          nlinarith [𝔝 (by norm_num : (1 : ℝ) < 2)]
        have hcr : ((fib_i i).card : ℝ) ≤ (2 : ℝ) ^ omegaP (smoothPart m (toD z0 i)) := by exact_mod_cast hcard2
        exact hcr.trans h2pow
      calc ((P.filter (fun z => toD z = toD z0)).card : ℝ)
          ≤ ∏ i : Fin 4, ((fib_i i).card : ℝ) := by
            have h1 : ((P.filter (fun z => toD z = toD z0)).card : ℝ) ≤ ((∏ i : Fin 4, (fib_i i).card : ℕ) : ℝ) := by
              exact_mod_cast hcard_le
            rwa [𝕧] at h1
        _ ≤ ∏ _i : Fin 4, ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) := 𝓃 (fun i _ => 𝒨 _) (fun i _ => hfib_i_le i)
        _ = ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4 := by
            rw [𝓑, 𝓅, 𝓈]
    have hImg_ok : ∀ D ∈ P.image toD, ∀ i : Fin 4, (D i).Monic ∧ (D i).natDegree ≤ K_tot ∧ (D i).coeff 0 ≠ 0 := by
      intro D hD i
      rcases 𝒳.mp hD with ⟨z, hz, rfl⟩
      have hzp := 𝒱.mp hz
      have hxi := 𝓜.mp (𝒣.mp hzp.1 i)
      have hB_s : IsSmooth m (z.1 i).1 := (𝒜.mp hxi.1).2.1
      have hB_deg : (z.1 i).1.natDegree ≤ K_deg := (mem_MonicPolyLe.mp (𝒜.mp hxi.1).1).2
      have hE_r : IsRough m (z.1 i).2 := (𝒜.mp hxi.2).2.1
      have hE_c0 : (z.1 i).2.coeff 0 ≠ 0 := (𝒜.mp hxi.2).2.2.1
      have hE_deg : (z.1 i).2.natDegree ≤ k_tup i := (mem_MonicPolyLe.mp (𝒜.mp hxi.2).1).2
      have hSp := 𝒜.mp (𝒣.mp hzp.2 i)
      have hSsub := 𝒧.mp hSp.1
      have hGm : (∏ f ∈ z.2 i, f).Monic := monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hSsub hf)).1)
      have hGc0 : (∏ f ∈ z.2 i, f).coeff 0 ≠ 0 := by
        have hprod_c0 : (∏ f ∈ z.2 i, f).coeff 0 = ∏ f ∈ z.2 i, f.coeff 0 := by
          induction (z.2 i) using 𝔿 with
          | empty => simp
          | cons a s ha ih => rw [𝔒, 𝔒, 𝓊, ih]
        rw [hprod_c0]
        exact 𝓿.mpr (fun f hf => (mem_IrredLe.mp (hSsub hf)).2.2.2.2)
      have hGdeg : (∏ f ∈ z.2 i, f).natDegree ≤ 2 * v * (m / 24) := by
        rw [𝔅 _ _ (fun f hf => (mem_IrredLe.mp (hSsub hf)).1.ne_zero)]
        calc ∑ f ∈ z.2 i, f.natDegree
            ≤ ∑ _f ∈ z.2 i, (m / 24) := 𝒥 (fun f hf => (mem_IrredLe.mp (hSsub hf)).2.2.1)
          _ = (z.2 i).card * (m / 24) := by simp
          _ ≤ 2 * v * (m / 24) := 𝔙 _ hSp.2
      refine ⟨(hB_s.1.mul hE_r.1).mul hGm, ?_, ?_⟩
      · dsimp only [toD]
        rw [𝒲 (hB_s.1.mul hE_r.1).ne_zero hGm.ne_zero, 𝒲 hB_s.1.ne_zero hE_r.1.ne_zero]
        have := hk_hi i
        omega
      · dsimp only [toD]
        rw [𝓊, 𝓊]
        exact mul_ne_zero (mul_ne_zero (coeff_zero_ne_of_isSmooth hB_s) hE_c0) hGc0
    calc ∑ D ∈ P.image toD, ((P.filter (fun z => toD z = D)).card : ℝ) *
            |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)|
        ≤ ∑ D ∈ P.image toD, (((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4) *
            |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| := 𝒥 (fun D hD => mul_le_mul_of_nonneg_right (hcard_fiber D hD) (abs_nonneg _))
      _ = (((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4) *
            ∑ D ∈ P.image toD, |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| :=
          (𝒪 _ _ _).symm
      _ ≤ (((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4) * deltaP4 M n K_tot :=
          mul_le_mul_of_nonneg_left (sum_abs_prob_sub_inv_norm_le_deltaP4 M n K_tot (P.image toD) hImg_ok) (by positivity)
  linarith

lemma exists_X_pow_mul_coeff_zero_ne {p : ℕ} [Fact p.Prime] (g : (ZMod p)[X]) (hg : g.Monic) :
    ∃ (r : ℕ) (E : (ZMod p)[X]), E.Monic ∧ E.coeff 0 ≠ 0 ∧ g = X ^ r * E := by
  induction hd : g.natDegree using Nat.strong_induction_on generalizing g with
  | h d ih =>
    by_cases h0 : g.coeff 0 = 0
    · have hXdvd : (X : (ZMod p)[X]) ∣ g := Ā.mpr h0
      rcases hXdvd with ⟨q, hq⟩
      have hqm : q.Monic := by
        have hlc := hg.leadingCoeff
        rw [hq, 𝓍, 𝔪.leadingCoeff, one_mul] at hlc
        exact hlc
      have hqdeg : q.natDegree < d := by
        have h1 : g.natDegree = 1 + q.natDegree := by
          rw [hq, 𝒲 𝔪.ne_zero hqm.ne_zero, 𝖗]
        omega
      obtain ⟨r, E, hEm, hEc0, hqeq⟩ := ih q.natDegree hqdeg q hqm rfl
      refine ⟨r + 1, E, hEm, hEc0, ?_⟩
      rw [hq, hqeq, pow_succ', mul_assoc]
    · exact ⟨0, g, hg, h0, by simp⟩

lemma eventually_log_le_rpow {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ n : ℕ in 𝓺, A * 𝒝 (n : ℝ) ≤ (n : ℝ) ^ ε := by
  have h0 : 𝕵 (fun x : ℝ => 𝒝 x / x ^ ε) 𝓺 (nhds 0) :=
    (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  have hnat : 𝕵 (fun n : ℕ => 𝒝 (n : ℝ) / (n : ℝ) ^ ε) 𝓺 (nhds 0) :=
    h0.comp tendsto_natCast_atTop_atTop
  have hmul : 𝕵 (fun n : ℕ => A * (𝒝 (n : ℝ) / (n : ℝ) ^ ε)) 𝓺 (nhds 0) := by
    simpa using hnat.const_mul A
  filter_upwards [hmul.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)), 𝓥 (1 : ℕ)] with n hn hn1
  have hn_pos : (0 : ℝ) < n := 𝒾.mpr hn1
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ε := 𝓌 hn_pos ε
  have h1 : A * 𝒝 (n : ℝ) / (n : ℝ) ^ ε < 1 := by
    rwa [← mul_div_assoc] at hn
  exact ((div_lt_one hpow_pos).mp h1).le

lemma eventually_rpow_le_rpow {a b : ℝ} (hab : a < b) (A : ℝ) :
    ∀ᶠ n : ℕ in 𝓺, A * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have hpos : 0 < b - a := by linarith
  have h0 : 𝕵 (fun n : ℕ => A * (n : ℝ) ^ (-(b - a))) 𝓺 (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop
    simpa using h.const_mul A
  filter_upwards [h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)), 𝓥 (1 : ℕ)] with n hn hn1
  have hn_pos : (0 : ℝ) < n := 𝒾.mpr hn1
  have hb_pos : (0 : ℝ) < (n : ℝ) ^ b := 𝓌 hn_pos b
  have hrew : A * (n : ℝ) ^ a = (A * (n : ℝ) ^ (-(b - a))) * (n : ℝ) ^ b := by
    rw [mul_assoc, ← 𝓓 hn_pos]; congr 2; ring
  rw [hrew]
  calc (A * (n : ℝ) ^ (-(b - a))) * (n : ℝ) ^ b ≤ 1 * (n : ℝ) ^ b :=
        mul_le_mul_of_nonneg_right hn.le hb_pos.le
    _ = (n : ℝ) ^ b := one_mul _

lemma eventually_const_le_rpow {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ n : ℕ in 𝓺, A ≤ (n : ℝ) ^ ε := by
  filter_upwards [eventually_rpow_le_rpow (a := 0) (b := ε) hε A, 𝓥 (1 : ℕ)] with n hn _
  simpa using hn

lemma eventually_log_ge_five : ∀ᶠ n : ℕ in 𝓺, (5 : ℝ) ≤ 𝒝 n := by
  filter_upwards [𝓥 (200 : ℕ)] with n hn
  have he : 𝒞 1 < 2.72 := lt_trans 𝓬 (by norm_num)
  have h5 : 𝒞 5 = (𝒞 1) ^ 5 := by rw [← 𝒯]; norm_num
  have hpow : (𝒞 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (𝒺 1).le (by norm_num)
  have hnum : (2.72 : ℝ) ^ 5 < 200 := by norm_num
  have h200 : 𝒞 5 ≤ (n : ℝ) := by
    have : (200 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc (5 : ℝ) = 𝒝 (𝒞 5) := (𝔩 5).symm
    _ ≤ 𝒝 n := 𝓀 (𝒺 5) h200

end BSKK

open scoped BigOperators Classical
open Polynomial

namespace BSKKLarge

open BSKK

lemma eventually_large_params (N₀ : ℕ) :
    ∀ᶠ n : ℕ in 𝓺,
      let K_tot := ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
      let m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
      let m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * 𝒝 n)⌋₊
      let K_deg_cp := ⌊(1 / 2 : ℝ) * (n : ℝ) / 2⌋₊
      let ν := ⌈10 * 𝒝 n⌉₊
      N₀ ≤ n ∧ 100 ≤ n ∧ (5 : ℝ) ≤ 𝒝 n ∧
      200 ≤ m_min ∧ m_min ≤ m_max ∧ (m_max : ℝ) ≤ (n : ℝ) / 2 ∧
      4 * 𝒝 (2 * (m_max : ℝ)) * (2 * (m_max : ℝ)) ≤ (K_deg_cp : ℝ) ∧
      K_deg_cp + 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) ≤ K_tot ∧
      (n : ℝ) ^ (1 / 20 : ℝ) + 1 ≤ (n : ℝ) ^ (88 / 1000 : ℝ) / (20 * 𝒝 n) ∧
      (n : ℝ) ^ (88 / 100 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ∧
      (ν : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) := by
  have h1 := 𝓥 (max N₀ 200)
  have h2 := eventually_const_le_rpow (ε := 1 / 20) (by norm_num) 201
  have h3 := eventually_log_le_rpow (ε := 1 / 100) (by norm_num) 1
  have h4 := eventually_rpow_le_rpow (a := 1 / 20) (b := 99 / 100) (by norm_num) 80
  have h5 := eventually_const_le_rpow (ε := 1) (by norm_num) 20
  have h6 := eventually_rpow_le_rpow (a := 1 / 20) (b := 78 / 1000) (by norm_num) 40
  have h7 := eventually_rpow_le_rpow (a := 88 / 100) (b := 1) (by norm_num) 2
  have h9 := eventually_rpow_le_rpow (a := 1 / 100) (b := 1 / 10) (by norm_num) 22
  filter_upwards [h1, eventually_log_ge_five, h2, h3, h4, h5, h6, h7, h9]
    with n hn hlog5 h201 hlog_100 hm_comp h20 h40 h88 h22
  set K_tot := ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
  set m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
  set m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * 𝒝 n)⌋₊
  set K_deg_cp := ⌊(1 / 2 : ℝ) * (n : ℝ) / 2⌋₊
  set ν := ⌈10 * 𝒝 n⌉₊
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn200 : 200 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : (0 : ℝ) < 𝒝 n := by linarith
  have hlog_le_100 : 𝒝 n ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by linarith
  have hm_min_200 : 200 ≤ m_min := 𝖉 (by linarith)
  have hm_max_le_real : (m_max : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) / (20 * 𝒝 n) := 𝔬 (by positivity)
  have hm_max_le_half : (m_max : ℝ) ≤ (n : ℝ) / 2 := by
    calc (m_max : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) / (20 * 𝒝 n) := hm_max_le_real
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) / 1 := div_le_div₀ (by positivity) le_rfl one_pos (by linarith)
      _ = (n : ℝ) / 2 := by ring
  have hm_min_le_max : m_min ≤ m_max := by
    apply ă
    have h1 : 20 * 𝒝 n ≤ 20 * (n : ℝ) ^ (1 / 100 : ℝ) := by linarith
    have h2 : (n : ℝ) ^ (1 / 20 : ℝ) * (20 * 𝒝 n) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
      calc (n : ℝ) ^ (1 / 20 : ℝ) * (20 * 𝒝 n)
          ≤ (n : ℝ) ^ (1 / 20 : ℝ) * (20 * (n : ℝ) ^ (1 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (𝒩 hn_pos.le _)
        _ = 20 * ((n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) := by ring
        _ ≤ (1 / 4 : ℝ) * ((n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) := by
            have hnn : 0 ≤ (n : ℝ) ^ (1 / 100 : ℝ) := 𝒩 hn_pos.le _
            nlinarith
        _ = (1 / 4 : ℝ) * (n : ℝ) := by rw [← 𝓓 hn_pos]; norm_num
        _ ≤ (1 / 2 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) hn_pos.le
    exact (le_div_iff₀ (by positivity)).mpr h2
  have hdeg_cp : 4 * 𝒝 (2 * (m_max : ℝ)) * (2 * (m_max : ℝ)) ≤ (K_deg_cp : ℝ) := by
    have hm_max_pos : (0 : ℝ) < m_max := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 200) (hm_min_200.trans hm_min_le_max))
    have hlog_le : 𝒝 (2 * (m_max : ℝ)) ≤ 𝒝 n := 𝓀 (by positivity) (by linarith)
    have h2m_le : 2 * (m_max : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) / (10 * 𝒝 n) := by
      calc 2 * (m_max : ℝ) ≤ 2 * ((1 / 2 : ℝ) * (n : ℝ) / (20 * 𝒝 n)) := by linarith
        _ = (1 / 2 : ℝ) * (n : ℝ) / (10 * 𝒝 n) := by ring
    have hprod : 4 * 𝒝 (2 * (m_max : ℝ)) * (2 * (m_max : ℝ)) ≤ (1 / 5 : ℝ) * (n : ℝ) := by
      calc 4 * 𝒝 (2 * (m_max : ℝ)) * (2 * (m_max : ℝ))
          ≤ 4 * 𝒝 n * ((1 / 2 : ℝ) * (n : ℝ) / (10 * 𝒝 n)) := by
            have hnn : 0 ≤ 𝒝 (2 * (m_max : ℝ)) := 𝓼 (by
              have : (200 : ℝ) ≤ m_max := by exact_mod_cast (hm_min_200.trans hm_min_le_max)
              linarith)
            have hmul := mul_le_mul hlog_le h2m_le (by positivity) hlog_pos.le
            linarith
        _ = (1 / 5 : ℝ) * (n : ℝ) := by field_simp; norm_num
    have hK_gt : (1 / 2 : ℝ) * (n : ℝ) / 2 - 1 < (K_deg_cp : ℝ) := by linarith [𝔚 ((1 / 2 : ℝ) * (n : ℝ) / 2)]
    rw [𝔂] at h20
    linarith
  have hK_cp : K_deg_cp + 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) ≤ K_tot := by
    have hceil_le : (⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ : ℝ) ≤ 4 * 𝒝 n := by
      have hmax_le_n : ((max 11 (2 * m_max / 24) : ℕ) : ℝ) ≤ n := by
        have : max 11 (2 * m_max / 24) ≤ n := max_le (by omega) (by
          have h2m : 2 * m_max ≤ n := by exact_mod_cast (show (2 * m_max : ℝ) ≤ n by linarith)
          omega)
        exact_mod_cast this
      have hlog_max : 𝒝 ((max 11 (2 * m_max / 24) : ℕ) : ℝ) ≤ 𝒝 n := 𝓀 (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) hmax_le_n
      have hlog_max_nn : 0 ≤ 𝒝 ((max 11 (2 * m_max / 24) : ℕ) : ℝ) := 𝓼 (by exact_mod_cast (le_trans (by omega : 1 ≤ 11) (le_max_left 11 _)))
      have hlt := 𝓮 (show 0 ≤ (3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (2 * m_max / 24) : ℕ) : ℝ) by linarith)
      linarith
    have hdiv_le : ((2 * m_max / 24 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) / (240 * 𝒝 n) := by
      have h1 : ((2 * m_max / 24 : ℕ) : ℝ) ≤ (2 * (m_max : ℝ)) / 24 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast 𝕔 (2 * m_max) 24
      calc ((2 * m_max / 24 : ℕ) : ℝ) ≤ (2 * (m_max : ℝ)) / 24 := h1
        _ ≤ (2 * ((1 / 2 : ℝ) * (n : ℝ) / (20 * 𝒝 n))) / 24 := by linarith
        _ = (1 / 2 : ℝ) * (n : ℝ) / (240 * 𝒝 n) := by ring
    have hterm2 : ((2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) : ℕ) : ℝ) ≤
        (1 / 60 : ℝ) * (n : ℝ) := by
      have hmul := mul_le_mul hceil_le hdiv_le (𝒨 _) (by positivity)
      have hrew : 4 * 𝒝 n * ((1 / 2 : ℝ) * (n : ℝ) / (240 * 𝒝 n)) = (1 / 120 : ℝ) * (n : ℝ) := by
        field_simp; norm_num
      rw [𝔾, 𝔾, 𝕝]
      linarith
    have hK_deg_le : (K_deg_cp : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
      have := 𝔬 (show 0 ≤ (1 / 2 : ℝ) * (n : ℝ) / 2 by positivity)
      linarith
    apply 𝖉
    rw [𝕰]
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) := 𝒩 hn_pos.le _
    have hcoeff : (1 / 4 : ℝ) * (n : ℝ) + (1 / 60 : ℝ) * (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
      have hsub : (1 / 4 : ℝ) * (n : ℝ) + (1 / 60 : ℝ) * (n : ℝ) = (4 / 15 : ℝ) * (n : ℝ) := by ring
      rw [hsub]
      exact mul_le_mul_of_nonneg_right (by norm_num) hn_pos.le
    exact (add_le_add hK_deg_le hterm2).trans (hcoeff.trans (le_add_of_nonneg_right hnn))
  have hm_min_vs_k : (n : ℝ) ^ (1 / 20 : ℝ) + 1 ≤ (n : ℝ) ^ (88 / 1000 : ℝ) / (20 * 𝒝 n) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (n : ℝ) ^ (1 / 20 : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 20 : ℝ) := by linarith
    calc ((n : ℝ) ^ (1 / 20 : ℝ) + 1) * (20 * 𝒝 n)
        ≤ (2 * (n : ℝ) ^ (1 / 20 : ℝ)) * (20 * (n : ℝ) ^ (1 / 100 : ℝ)) :=
          mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      _ = (40 * (n : ℝ) ^ (1 / 20 : ℝ)) * (n : ℝ) ^ (1 / 100 : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (78 / 1000 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right h40 (𝒩 hn_pos.le _)
      _ = (n : ℝ) ^ (88 / 1000 : ℝ) := by rw [← 𝓓 hn_pos]; norm_num
  have h88_le : (n : ℝ) ^ (88 / 100 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
    rw [𝔂] at h88; linarith
  have hnu_lt_11 : (ν : ℝ) ≤ 11 * 𝒝 n := by
    have hlt := 𝓮 (show 0 ≤ 10 * 𝒝 n by positivity)
    linarith
  have hnu_room : (ν : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) := by linarith
  exact ⟨hn0, by omega, hlog5, hm_min_200, hm_min_le_max, hm_max_le_half, hdeg_cp, hK_cp,
    hm_min_vs_k, h88_le, hnu_room⟩

lemma eventually_large_err1 :
    ∀ᶠ n : ℕ in 𝓺,
      4 * (2 / 3 : ℝ) ^ (⌈10 * 𝒝 n⌉₊ - 1) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
  have h1 := 𝓥 (200 : ℕ)
  have h11 := eventually_rpow_le_rpow (a := -(3 : ℝ)) (b := -(1 / 10000000 : ℝ)) (by norm_num) 24
  filter_upwards [h1, eventually_log_ge_five, h11] with n hn hlog5 hnu_ev
  set ν := ⌈10 * 𝒝 n⌉₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnu_ge : 10 * 𝒝 n - 1 ≤ ((ν - 1 : ℕ) : ℝ) := by
    have h1' : 10 * 𝒝 n ≤ (ν : ℝ) := 𝔘 _
    have hν1 : 1 ≤ ν := 𝓁.mpr (fun h => by rw [h, 𝔛] at h1'; linarith)
    rw [𝕘 hν1, ę]; linarith
  have hlog32 : (1 / 3 : ℝ) ≤ 𝒝 (3 / 2 : ℝ) := by
    have h1' := 𝓚 (show (0 : ℝ) < 2 / 3 by norm_num)
    have hneg : -𝒝 (2 / 3 : ℝ) = 𝒝 (3 / 2 : ℝ) := by rw [← Đ, inv_div]
    linarith
  have hpow_le : (2 / 3 : ℝ) ^ (ν - 1) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ (-3 : ℝ) := by
    have hrew : (2 / 3 : ℝ) ^ (ν - 1) = 𝒞 (-((ν - 1 : ℕ) : ℝ) * 𝒝 (3 / 2 : ℝ)) := by
      rw [neg_mul, Ł, 𝒯, 𝓉 (by norm_num), ← inv_pow, inv_div]
    have hrhs : (3 / 2 : ℝ) * (n : ℝ) ^ (-3 : ℝ) = 𝒞 (𝒝 (3 / 2 : ℝ) - 3 * 𝒝 n) := by
      rw [𝔉 hn_pos]
      conv_lhs => rw [← 𝓉 (by norm_num : (0 : ℝ) < 3 / 2)]
      rw [← 𝓒]; congr 1; ring
    rw [hrew, hrhs]
    apply 𝓋.mpr
    nlinarith
  linarith

lemma eventually_large_err2 :
    ∀ᶠ n : ℕ in 𝓺,
      let m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
      let m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * 𝒝 n)⌋₊
      4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) *
        (𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) +
         3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
  have hp := eventually_large_params 0
  have h2 := eventually_const_le_rpow (ε := 1 / 20) (by norm_num) 201
  have h12 := eventually_rpow_le_rpow (a := -(1 / 3208000 : ℝ) + 1 / 100000000) (b := -(1 / 10000000 : ℝ)) (by norm_num) (300 * 𝒞 28)
  have h13 := eventually_rpow_le_rpow (a := -(21 : ℝ)) (b := -(1 / 10000000 : ℝ)) (by norm_num) (400 * (4 : ℝ) ^ 8)
  have h14 := eventually_log_le_rpow (ε := 1 / 100000000) (by norm_num) 1
  filter_upwards [hp, h2, h12, h13, h14] with n hpn h201 hcp1_ev hcp2_ev hlog_tiny
  obtain ⟨_, hn100, hlog5, hm_min_200, hm_min_le_max, hm_max_le_half, _, _, _, _, _⟩ := hpn
  set m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
  set m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * 𝒝 n)⌋₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm_min_ge_half : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) ≤ (m_min : ℝ) := by
    have h1 : (n : ℝ) ^ (1 / 20 : ℝ) - 1 < (m_min : ℝ) := by linarith [𝔚 ((n : ℝ) ^ (1 / 20 : ℝ))]
    linarith
  have hJ_le : ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) ≤ 4 * 𝒝 n := by
    have h2pow : (2 : ℝ) ^ Nat.log 2 (m_max / m_min) ≤ (n : ℝ) := by
      have h1 : 2 ^ Nat.log 2 (m_max / m_min) ≤ m_max / m_min := 𝖀 2 (Ģ hm_min_le_max (by omega)).ne'
      have h2 : m_max / m_min ≤ m_max := 𝔲 _ _
      have h3 : (m_max : ℝ) ≤ n := by linarith
      have h4 : ((2 ^ Nat.log 2 (m_max / m_min) : ℕ) : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast h1.trans h2
      push_cast at h4; linarith
    have hlog_nat : (Nat.log 2 (m_max / m_min) : ℝ) * 𝒝 2 ≤ 𝒝 n := by
      have := 𝓀 (by positivity) h2pow
      rwa [Ŀ] at this
    have hlog2_ge : (1 / 2 : ℝ) ≤ 𝒝 2 := by linarith [Real.log_two_gt_d9]
    push_cast; nlinarith
  have h4J_le : 4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) ≤ 16 * 𝒝 n := by linarith
  have hm_min_rpow : (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) ≤ 2 * (n : ℝ) ^ (-(1 / 3208000 : ℝ)) := by
    have h1 : (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ)) ^ (-(1 / 160400 : ℝ)) := by
      rw [𝔃 (𝒨 _), 𝔃 (by positivity)]
      apply inv_anti₀ (𝓌 (by positivity) _)
      exact 𝓹 (by positivity) hm_min_ge_half (by norm_num)
    have h2 : ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ)) ^ (-(1 / 160400 : ℝ)) =
        (2 : ℝ) ^ (1 / 160400 : ℝ) * (n : ℝ) ^ (-(1 / 3208000 : ℝ)) := by
      rw [𝔆 (by norm_num) (𝒩 hn_pos.le _),
        ← 𝓻 hn_pos.le, one_div, Real.inv_rpow (by norm_num), 𝔃 (by norm_num), inv_inv]
      norm_num
    have h2le : (2 : ℝ) ^ (1 / 160400 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 160400 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := 𝒻 (by norm_num) (by norm_num)
        _ = 2 := 𝔂 2
    calc (m_min : ℝ) ^ (-(1 / 160400 : ℝ))
        ≤ (2 : ℝ) ^ (1 / 160400 : ℝ) * (n : ℝ) ^ (-(1 / 3208000 : ℝ)) := h2 ▸ h1
      _ ≤ 2 * (n : ℝ) ^ (-(1 / 3208000 : ℝ)) := mul_le_mul_of_nonneg_right h2le (𝒩 hn_pos.le _)
  have hterm_a : 16 * 𝒝 n * (𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ))) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
    have hlog_t : 𝒝 n ≤ (n : ℝ) ^ (1 / 100000000 : ℝ) := by linarith
    calc 16 * 𝒝 n * (𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)))
        ≤ 16 * (n : ℝ) ^ (1 / 100000000 : ℝ) * (𝒞 28 * (2 * (n : ℝ) ^ (-(1 / 3208000 : ℝ)))) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hm_min_rpow (𝒺 _).le) (by positivity) (by positivity)
      _ = 32 * 𝒞 28 * (n : ℝ) ^ (-(1 / 3208000 : ℝ) + 1 / 100000000) := by
          rw [𝓓 hn_pos]; ring
      _ ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
          have hnn : 0 ≤ 𝒞 28 * (n : ℝ) ^ (-(1 / 3208000 : ℝ) + 1 / 100000000) := by positivity
          linarith
  have hterm_b : 16 * 𝒝 n * (3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
    have h4m_le : (4 * (m_max : ℝ)) ^ 8 ≤ (4 : ℝ) ^ 8 * (n : ℝ) ^ 8 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 8
    have hlog_le_n : 𝒝 n ≤ (n : ℝ) := by linarith [𝓚 hn_pos]
    calc 16 * 𝒝 n * (3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ))
        ≤ 16 * (n : ℝ) * (3 * ((4 : ℝ) ^ 8 * (n : ℝ) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4m_le (by norm_num)) (𝒩 hn_pos.le _)) (by positivity) (by positivity)
      _ = 48 * (4 : ℝ) ^ 8 * (n : ℝ) ^ (-21 : ℝ) := by
          have h9 : (n : ℝ) * (n : ℝ) ^ 8 * (n : ℝ) ^ (-30 : ℝ) = (n : ℝ) ^ (-21 : ℝ) := by
            rw [show (n : ℝ) * (n : ℝ) ^ 8 = (n : ℝ) ^ (9 : ℝ) by rw [← pow_succ', ← 𝓘]; norm_num,
              ← 𝓓 hn_pos]; norm_num
          linarith [show 16 * (n : ℝ) * (3 * ((4 : ℝ) ^ 8 * (n : ℝ) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) =
            48 * (4 : ℝ) ^ 8 * ((n : ℝ) * (n : ℝ) ^ 8 * (n : ℝ) ^ (-30 : ℝ)) by ring]
      _ ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
          have hnn : 0 ≤ (4 : ℝ) ^ 8 * (n : ℝ) ^ (-21 : ℝ) := by positivity
          linarith
  have hcomb := mul_le_mul_of_nonneg_right h4J_le (show 0 ≤ 𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) +
    3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ) by positivity)
  linarith

lemma eventually_large_err3 :
    ∀ᶠ n : ℕ in 𝓺, 𝒞 52 * ((11 * 𝒝 n) ^ 4) * (40 * 𝒝 n) ^ 2 * (2 * 𝒝 n) * (n : ℝ) ^ (-(6 / 1000 : ℝ)) ≤
        (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
  have h1 := 𝓥 (200 : ℕ)
  have h16 := eventually_log_le_rpow (ε := 1 / 10000) (by norm_num) 1
  have h17 := eventually_rpow_le_rpow (a := -(6 / 1000 : ℝ) + 7 / 10000) (b := -(1 / 10000000 : ℝ)) (by norm_num)
    (4 * 𝒞 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2)
  filter_upwards [h1, eventually_log_ge_five, h16, h17] with n hn hlog5 hlog_10000 hmain_ev
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : (0 : ℝ) < 𝒝 n := by linarith
  have hlog7 : (𝒝 n) ^ 7 ≤ (n : ℝ) ^ (7 / 10000 : ℝ) := by
    calc (𝒝 n) ^ 7 ≤ ((n : ℝ) ^ (1 / 10000 : ℝ)) ^ 7 := pow_le_pow_left₀ hlog_pos.le (by linarith) 7
      _ = (n : ℝ) ^ (7 / 10000 : ℝ) := by rw [← 𝓘, ← 𝓻 hn_pos.le]; norm_num
  have hrew : 𝒞 52 * ((11 * 𝒝 n) ^ 4) * (40 * 𝒝 n) ^ 2 * (2 * 𝒝 n) * (n : ℝ) ^ (-(6 / 1000 : ℝ)) =
      (𝒞 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2) * ((𝒝 n) ^ 7 * (n : ℝ) ^ (-(6 / 1000 : ℝ))) := by ring
  rw [hrew]
  calc (𝒞 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2) * ((𝒝 n) ^ 7 * (n : ℝ) ^ (-(6 / 1000 : ℝ)))
      ≤ (𝒞 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2) * ((n : ℝ) ^ (7 / 10000 : ℝ) * (n : ℝ) ^ (-(6 / 1000 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog7 (𝒩 hn_pos.le _)) (by positivity)
    _ = (𝒞 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2) * (n : ℝ) ^ (-(6 / 1000 : ℝ) + 7 / 10000) := by
        rw [← 𝓓 hn_pos]; congr 2; ring
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by linarith

lemma eventually_large_err4 :
    ∀ᶠ n : ℕ in 𝓺,
      (n : ℝ) * ((11 * 𝒝 n) ^ 4) * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) ≤
        (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
  have h1 := 𝓥 (200 : ℕ)
  have h3 := eventually_log_le_rpow (ε := 1 / 100) (by norm_num) 1
  have h18 := eventually_rpow_le_rpow (a := -(11 : ℝ)) (b := -(1 / 10000000 : ℝ)) (by norm_num)
    (4 * (11 : ℝ) ^ 4 * ((2 ^ 12 : ℝ) ^ 4))
  filter_upwards [h1, eventually_log_ge_five, h3, h18] with n hn hlog5 hlog_100 hrem_ev
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : (0 : ℝ) < 𝒝 n := by linarith
  have hlog_le_100 : 𝒝 n ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by linarith
  have hlog4 : (𝒝 n) ^ 4 ≤ (n : ℝ) ^ (4 / 100 : ℝ) := by
    calc (𝒝 n) ^ 4 ≤ ((n : ℝ) ^ (1 / 100 : ℝ)) ^ 4 := pow_le_pow_left₀ hlog_pos.le hlog_le_100 4
      _ = (n : ℝ) ^ (4 / 100 : ℝ) := by rw [← 𝓘, ← 𝓻 hn_pos.le]; norm_num
  have hpow20 : (((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4 = (n : ℝ) ^ (88 / 5 : ℝ) := by
    rw [← pow_mul, ← 𝓘, ← 𝓻 hn_pos.le]; norm_num
  have hrew : (n : ℝ) * ((11 * 𝒝 n) ^ 4) * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) =
      ((11 : ℝ) ^ 4 * (2 ^ 12 : ℝ) ^ 4) * ((𝒝 n) ^ 4 * ((n : ℝ) * (((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4 * (n : ℝ) ^ (-30 : ℝ))) := by ring
  rw [hrew, hpow20]
  have hprod : (n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ)) ≤ (n : ℝ) ^ (-11 : ℝ) := by
    have h1' : (n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ)) =
        (n : ℝ) ^ (4 / 100 + 1 + 88 / 5 - 30 : ℝ) := by
      calc (n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ))
          = (n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ)) := by
            rw [𝔂]
        _ = (n : ℝ) ^ (4 / 100 + 1 + 88 / 5 - 30 : ℝ) := by
            rw [← 𝓓 hn_pos, ← 𝓓 hn_pos, ← 𝓓 hn_pos]; congr 1; ring
    rw [h1']
    exact 𝒻 hn_ge1 (by norm_num)
  calc ((11 : ℝ) ^ 4 * (2 ^ 12 : ℝ) ^ 4) * ((𝒝 n) ^ 4 * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ)))
      ≤ ((11 : ℝ) ^ 4 * (2 ^ 12 : ℝ) ^ 4) * ((n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog4 (by positivity)) (by positivity)
    _ ≤ ((11 : ℝ) ^ 4 * (2 ^ 12 : ℝ) ^ 4) * (n : ℝ) ^ (-11 : ℝ) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by linarith

lemma prob_div_termC_per_kt_large {M n m_min m_max m_k k K_tot : ℕ}
    (hM : 1 ≤ M) (hn1 : 1 ≤ n) (hlog5 : (5 : ℝ) ≤ 𝒝 n)
    (hk_gt_ten : (n : ℝ) ^ (1 / 10 : ℝ) < (k : ℝ))
    (hmk_200 : 200 ≤ m_k) (hmk_lo : m_min ≤ m_k) (hmk_hi : m_k ≤ m_max)
    (hmk_le_real : (m_k : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒝 n))
    (hmk_ge_half : (k : ℝ) ^ (88 / 100 : ℝ) / (40 * 𝒝 n) ≤ (m_k : ℝ))
    (hk88_le : (k : ℝ) ^ (88 / 100 : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ))
    (hK_tot_k : k + ⌊8 * (m_k : ℝ) * 𝒝 (2 * (m_k : ℝ))⌋₊ +
        2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) ≤ K_tot)
    (hΔ_n : deltaP4 M n K_tot ≤ (n : ℝ) ^ (-30 : ℝ))
    (kt : Fin 4 → ℕ)
    (hk_lo_kt : ∀ i : Fin 4, ⌊8 * (m_k : ℝ) * 𝒝 (2 * (m_k : ℝ))⌋₊ +
        2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) ≤ kt i)
    (hk_hi_kt : ∀ i : Fin 4, kt i ≤ k) :
    prob M n (fun a => GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a) ≤ 𝒞 52 * (40 * 𝒝 n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) +
      (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog_pos : (0 : ℝ) < 𝒝 n := by linarith
  have hk_pos : (0 : ℝ) < k := lt_trans (𝓌 hn_pos _) hk_gt_ten
  have hk_ge1 : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := by exact_mod_cast (𝔷 (fun h => by rw [h, 𝔛] at hk_pos; exact lt_irrefl 0 hk_pos))
    exact_mod_cast this
  have hmk_rpos : (0 : ℝ) < m_k := by exact_mod_cast (show 0 < m_k by omega)
  have hmk_ge1 : (1 : ℝ) ≤ m_k := by exact_mod_cast (show 1 ≤ m_k by omega)
  have h94 := prob_good_divisor_deg_tuple_le (M := M) (n := n) (m_min := m_min) (m_max := m_max)
    (m := m_k) (k := k) (K_tot := K_tot) hM hn1 hmk_200 hmk_lo hmk_hi kt hk_lo_kt hk_hi_kt hK_tot_k
  have hm_term : (𝒞 13 * (m_k : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1)) ^ 4 ≤ 𝒞 52 * (40 * 𝒝 n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) := by
    have hexp_le : 4 * ((201 / 200 : ℝ) * 𝒝 2 - 1) ≤ -(121 / 100 : ℝ) := by
      have hlog2 := 𝔳; linarith
    have hpow4 : (𝒞 13 * (m_k : ℝ) ^ ((201 / 200 : ℝ) * 𝒝 2 - 1)) ^ 4 = 𝒞 52 * (m_k : ℝ) ^ (4 * ((201 / 200 : ℝ) * 𝒝 2 - 1)) := by
      rw [mul_pow, ← 𝒯, ← 𝓘, ← 𝓻 hmk_rpos.le]
      congr 1 <;> [congr 1; congr 1] <;> ring
    rw [hpow4]
    have hm121 : (m_k : ℝ) ^ (4 * ((201 / 200 : ℝ) * 𝒝 2 - 1)) ≤ (m_k : ℝ) ^ (-(121 / 100 : ℝ)) := 𝒻 hmk_ge1 hexp_le
    have hm_lb : (m_k : ℝ) ^ (-(121 / 100 : ℝ)) ≤
        (40 * 𝒝 n) ^ (121 / 100 : ℝ) * (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ)) := by
      have h1 : (m_k : ℝ) ^ (-(121 / 100 : ℝ)) ≤
          ((k : ℝ) ^ (88 / 100 : ℝ) / (40 * 𝒝 n)) ^ (-(121 / 100 : ℝ)) := by
        rw [𝔃 hmk_rpos.le, 𝔃 (by positivity)]
        apply inv_anti₀ (𝓌 (by positivity) _)
        exact 𝓹 (by positivity) hmk_ge_half (by norm_num)
      have h2 : ((k : ℝ) ^ (88 / 100 : ℝ) / (40 * 𝒝 n)) ^ (-(121 / 100 : ℝ)) =
          (40 * 𝒝 n) ^ (121 / 100 : ℝ) * (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ)) := by
        rw [Real.div_rpow (𝒩 hk_pos.le _) (by positivity),
          ← 𝓻 hk_pos.le, 𝔃 (by positivity), div_inv_eq_mul, mul_comm]
        congr 2; ring
      exact h2 ▸ h1
    have h40_le : (40 * 𝒝 n) ^ (121 / 100 : ℝ) ≤ (40 * 𝒝 n) ^ 2 := by
      rw [← 𝓘]
      exact 𝒻 (by linarith) (by norm_num)
    have hk_pow_le : (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) := by
      have h1 : (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ)) ≤ (k : ℝ) ^ (-(106 / 100 : ℝ)) := 𝒻 hk_ge1 (by norm_num)
      have h2 : (k : ℝ) ^ (-(106 / 100 : ℝ)) = (k : ℝ) ^ (-(6 / 100 : ℝ)) * (1 / (k : ℝ)) := by
        rw [one_div, ← 𝖅, ← 𝓓 hk_pos]; norm_num
      have h3 : (k : ℝ) ^ (-(6 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(6 / 1000 : ℝ)) := by
        have h4 : ((n : ℝ) ^ (1 / 10 : ℝ)) ^ (-(6 / 100 : ℝ)) = (n : ℝ) ^ (-(6 / 1000 : ℝ)) := by
          rw [← 𝓻 hn_pos.le]; norm_num
        rw [← h4, 𝔃 hk_pos.le, 𝔃 (𝒩 hn_pos.le _)]
        apply inv_anti₀ (𝓌 (𝓌 hn_pos _) _)
        exact 𝓹 (𝒩 hn_pos.le _) hk_gt_ten.le (by norm_num)
      calc _ ≤ (k : ℝ) ^ (-(6 / 100 : ℝ)) * (1 / (k : ℝ)) := h2 ▸ h1
        _ ≤ (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right h3 (by positivity)
    calc 𝒞 52 * (m_k : ℝ) ^ (4 * ((201 / 200 : ℝ) * 𝒝 2 - 1))
        ≤ 𝒞 52 * ((40 * 𝒝 n) ^ (121 / 100 : ℝ) * (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hm121.trans hm_lb) (𝒺 _).le
      _ ≤ 𝒞 52 * ((40 * 𝒝 n) ^ 2 * ((n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h40_le hk_pow_le (𝒩 hk_pos.le _) (by positivity)) (𝒺 _).le
      _ = 𝒞 52 * (40 * 𝒝 n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) := by ring
  have hrem_term : (((2 ^ 12 : ℝ) * (m_k : ℝ) ^ 5) ^ 4) * deltaP4 M n K_tot ≤
      (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by
    have hmk_le_n88 : (m_k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) := by
      calc (m_k : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒝 n) := hmk_le_real
        _ ≤ (k : ℝ) ^ (88 / 100 : ℝ) / 1 := div_le_div_of_nonneg_left (𝒩 hk_pos.le _) one_pos (by linarith)
        _ = (k : ℝ) ^ (88 / 100 : ℝ) := div_one _
        _ ≤ (n : ℝ) ^ (88 / 100 : ℝ) := hk88_le
    have hpow_le : (((2 ^ 12 : ℝ) * (m_k : ℝ) ^ 5) ^ 4) ≤ (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmk_rpos.le hmk_le_n88 5) (by positivity)) 4
    have hdel_nn : 0 ≤ deltaP4 M n K_tot := 𝒿 (fun d _ => 𝒿 (fun c _ => deltaP4Term_nonneg M n K_tot d c))
    exact mul_le_mul hpow_le hΔ_n hdel_nn (by positivity)
  linarith

lemma prob_div_termC_per_k_large {M n : ℕ} (hM : 1 ≤ M) (hn100 : 100 ≤ n)
    (hlog5 : (5 : ℝ) ≤ 𝒝 n)
    (hm_min_200 : 200 ≤ ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊)
    (hm_max_le_half : (⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * 𝒝 n)⌋₊ : ℝ) ≤ (n : ℝ) / 2)
    (hm_min_vs_k : (n : ℝ) ^ (1 / 20 : ℝ) + 1 ≤ (n : ℝ) ^ (88 / 1000 : ℝ) / (20 * 𝒝 n))
    (h88_le : (n : ℝ) ^ (88 / 100 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ))
    (hnu_room : (⌈10 * 𝒝 n⌉₊ : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ))
    (hΔ_n : deltaP4 M n ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊ ≤ (n : ℝ) ^ (-30 : ℝ))
    {k : ℕ} (hk : k ∈ 𝒵 (⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ + 1) (n / 2)) :
    let m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
    let m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * 𝒝 n)⌋₊
    let ν := ⌈10 * 𝒝 n⌉₊
    let ktups : Finset (Fin 4 → ℕ) := 𝒢 (fun _ : Fin 4 => 𝕀 (k - ν) k)
    let E_C_term (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
      GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
    ∑ kt ∈ ktups, prob M n (E_C_term kt) ≤
      (11 * 𝒝 n) ^ 4 * (𝒞 52 * (40 * 𝒝 n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ))) +
      (11 * 𝒝 n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by
  dsimp only
  set K_tot := ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
  set m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
  set m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * 𝒝 n)⌋₊
  set ν := ⌈10 * 𝒝 n⌉₊
  let ktups : Finset (Fin 4 → ℕ) := 𝒢 (fun _ : Fin 4 => 𝕀 (k - ν) k)
  let E_C_term (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
    GoodAnatomy (M := M) (n := n) m_min m_max a ∧
      ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog_pos : (0 : ℝ) < 𝒝 n := by linarith
  rw [𝓂] at hk
  have hk_gt_ten : (n : ℝ) ^ (1 / 10 : ℝ) < (k : ℝ) := by
    have h1 : (n : ℝ) ^ (1 / 10 : ℝ) < (⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ : ℝ) + 1 := 𝔚 _
    have h2 : (⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk.1
    linarith
  have hk_pos : (0 : ℝ) < k := lt_trans (𝓌 hn_pos _) hk_gt_ten
  have hk_le_half : (k : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
    have h1 : 2 * k ≤ n := by omega
    have h2 : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by linarith
  set m_k := ⌊(k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒝 n)⌋₊
  have hk88_ge : (n : ℝ) ^ (88 / 1000 : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) := by
    calc (n : ℝ) ^ (88 / 1000 : ℝ) = ((n : ℝ) ^ (1 / 10 : ℝ)) ^ (88 / 100 : ℝ) := by
          rw [← 𝓻 hn_pos.le]; norm_num
      _ ≤ (k : ℝ) ^ (88 / 100 : ℝ) := 𝓹 (𝒩 hn_pos.le _) hk_gt_ten.le (by norm_num)
  have hk88_le : (k : ℝ) ^ (88 / 100 : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) := 𝓹 hk_pos.le hk_le_n (by norm_num)
  have hmk_lo : m_min ≤ m_k := by
    apply ă
    have h1 : (n : ℝ) ^ (88 / 1000 : ℝ) / (20 * 𝒝 n) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒝 n) :=
      div_le_div_of_nonneg_right hk88_ge (by positivity)
    linarith
  have hmk_hi : m_k ≤ m_max := by
    apply ă
    exact div_le_div_of_nonneg_right (hk88_le.trans h88_le) (by positivity)
  have hmk_200 : 200 ≤ m_k := le_trans hm_min_200 hmk_lo
  have hmk_le_real : (m_k : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒝 n) := 𝔬 (by positivity)
  have hmk_ge_half : (k : ℝ) ^ (88 / 100 : ℝ) / (40 * 𝒝 n) ≤ (m_k : ℝ) := by
    have hlt : (k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒝 n) < (m_k : ℝ) + 1 := 𝔚 ((k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒝 n))
    have hhalf : (k : ℝ) ^ (88 / 100 : ℝ) / (40 * 𝒝 n) =
        (1 / 2 : ℝ) * ((k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒝 n)) := by ring
    have h200 : (200 : ℝ) ≤ m_k := by exact_mod_cast hmk_200
    linarith
  have hdeg_sieve_le : (⌊8 * (m_k : ℝ) * 𝒝 (2 * (m_k : ℝ))⌋₊ : ℝ) +
      ((2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by
    have h2mk_le_n : 2 * (m_k : ℝ) ≤ n := by
      have : (m_k : ℝ) ≤ m_max := by exact_mod_cast hmk_hi
      linarith
    have hlog_2mk : 𝒝 (2 * (m_k : ℝ)) ≤ 𝒝 n := 𝓀 (by positivity) h2mk_le_n
    have h1 : (⌊8 * (m_k : ℝ) * 𝒝 (2 * (m_k : ℝ))⌋₊ : ℝ) ≤ (2 / 5 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by
      have h200' : (200 : ℝ) ≤ m_k := by exact_mod_cast hmk_200
      have hlog_nn : 0 ≤ 𝒝 (2 * (m_k : ℝ)) := 𝓼 (by linarith)
      calc (⌊8 * (m_k : ℝ) * 𝒝 (2 * (m_k : ℝ))⌋₊ : ℝ)
          ≤ 8 * (m_k : ℝ) * 𝒝 (2 * (m_k : ℝ)) := 𝔬 (by positivity)
        _ ≤ 8 * ((k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒝 n)) * 𝒝 n := by
            have hmul := mul_le_mul hmk_le_real hlog_2mk hlog_nn (by positivity)
            linarith
        _ = (2 / 5 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by field_simp; norm_num
    have h2 : ((2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) : ℕ) : ℝ) ≤
        (1 / 10 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by
      have hceil_le : (⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ : ℝ) ≤ 4 * 𝒝 n := by
        have hmax_le_n : ((max 11 (m_k / 24) : ℕ) : ℝ) ≤ n := by
          have : max 11 (m_k / 24) ≤ n := max_le (by omega) (by
            have : m_k ≤ n := by exact_mod_cast (show (m_k : ℝ) ≤ n by linarith)
            omega)
          exact_mod_cast this
        have hlog_max : 𝒝 ((max 11 (m_k / 24) : ℕ) : ℝ) ≤ 𝒝 n := 𝓀 (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) hmax_le_n
        have hlog_max_nn : 0 ≤ 𝒝 ((max 11 (m_k / 24) : ℕ) : ℝ) := 𝓼 (by exact_mod_cast (le_trans (by omega : 1 ≤ 11) (le_max_left 11 _)))
        have hlt := 𝓮 (show 0 ≤ (3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m_k / 24) : ℕ) : ℝ) by linarith)
        linarith
      have hdiv_le : ((m_k / 24 : ℕ) : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (480 * 𝒝 n) := by
        have h1' : ((m_k / 24 : ℕ) : ℝ) ≤ (m_k : ℝ) / 24 := by
          rw [le_div_iff₀ (by norm_num)]; exact_mod_cast 𝕔 m_k 24
        calc ((m_k / 24 : ℕ) : ℝ) ≤ (m_k : ℝ) / 24 := h1'
          _ ≤ ((k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒝 n)) / 24 := by linarith
          _ = (k : ℝ) ^ (88 / 100 : ℝ) / (480 * 𝒝 n) := by ring
      have hmul := mul_le_mul hceil_le hdiv_le (𝒨 _) (by positivity)
      have hrew : 4 * 𝒝 n * ((k : ℝ) ^ (88 / 100 : ℝ) / (480 * 𝒝 n)) = (1 / 120 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by
        field_simp; norm_num
      have hk88_nn : 0 ≤ (k : ℝ) ^ (88 / 100 : ℝ) := 𝒩 hk_pos.le _
      rw [𝔾, 𝔾, 𝕝]
      linarith
    linarith
  have hK_tot_k : k + ⌊8 * (m_k : ℝ) * 𝒝 (2 * (m_k : ℝ))⌋₊ +
      2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) ≤ K_tot := by
    apply 𝖉
    rw [𝕰, 𝕰]
    linarith
  have hper_kt : ∀ kt ∈ ktups, prob M n (E_C_term kt) ≤ 𝒞 52 * (40 * 𝒝 n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) +
      (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by
    intro kt hkt
    have hkt_mem : ∀ i : Fin 4, k - ν < kt i ∧ kt i ≤ k := fun i =>
      Ĳ.mp (𝒣.mp hkt i)
    have hk_lo_kt : ∀ i : Fin 4, ⌊8 * (m_k : ℝ) * 𝒝 (2 * (m_k : ℝ))⌋₊ +
        2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) ≤ kt i := by
      intro i
      have h1 : (k : ℝ) - (ν : ℝ) ≤ (kt i : ℝ) := by
        have := (hkt_mem i).1
        by_cases hknu : ν ≤ k
        · have : k - ν ≤ kt i := by omega
          have hcast : ((k - ν : ℕ) : ℝ) ≤ (kt i : ℝ) := by exact_mod_cast this
          rwa [𝕘 hknu] at hcast
        · have : (k : ℝ) < (ν : ℝ) := by exact_mod_cast (show k < ν by omega)
          have : (0 : ℝ) ≤ (kt i : ℝ) := 𝒨 _
          linarith
      have h2 : (1 / 2 : ℝ) * (k : ℝ) ≤ (k : ℝ) - (ν : ℝ) := by linarith
      have hk_ge1 : (1 : ℝ) ≤ k := by
        have : 1 ≤ k := by
          have := hk.1
          omega
        exact_mod_cast this
      have hk88_le_k : (k : ℝ) ^ (88 / 100 : ℝ) ≤ (k : ℝ) := by
        calc (k : ℝ) ^ (88 / 100 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) := 𝒻 hk_ge1 (by norm_num)
          _ = (k : ℝ) := 𝔂 _
      exact_mod_cast (show ((⌊8 * (m_k : ℝ) * 𝒝 (2 * (m_k : ℝ))⌋₊ +
          2 * ⌈(3 : ℝ) / 2 + 2 * 𝒝 ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) : ℕ) : ℝ) ≤ (kt i : ℝ) by
        rw [𝕰]; linarith)
    exact prob_div_termC_per_kt_large hM hn1 hlog5 hk_gt_ten hmk_200 hmk_lo hmk_hi
      hmk_le_real hmk_ge_half hk88_le hK_tot_k hΔ_n kt hk_lo_kt (fun i => (hkt_mem i).2)
  have hkt_card : (ktups.card : ℝ) ≤ (11 * 𝒝 n) ^ 4 := by
    have hcard_eq : ktups.card = (𝕀 (k - ν) k).card ^ 4 := by
      simp only [ktups, 𝓸, 𝓑, 𝓅, 𝓈]
    have hioc : (𝕀 (k - ν) k).card ≤ ν := by rw [Nat.card_Ioc]; omega
    have hnu_le : (ν : ℝ) ≤ 11 * 𝒝 n := by
      have := 𝓮 (show 0 ≤ 10 * 𝒝 n by positivity)
      linarith
    have h1 : ((𝕀 (k - ν) k).card : ℝ) ≤ 11 * 𝒝 n := le_trans (by exact_mod_cast hioc) hnu_le
    rw [hcard_eq, 𝕙]
    exact pow_le_pow_left₀ (𝒨 _) h1 4
  calc ∑ kt ∈ ktups, prob M n (E_C_term kt)
      ≤ ∑ _kt ∈ ktups, (𝒞 52 * (40 * 𝒝 n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) +
          (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) := 𝒥 hper_kt
    _ = (ktups.card : ℝ) * (𝒞 52 * (40 * 𝒝 n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) +
          (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) := by
        rw [𝒼, nsmul_eq_mul]
    _ ≤ (11 * 𝒝 n) ^ 4 * (𝒞 52 * (40 * 𝒝 n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) +
          (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) :=
        mul_le_mul_of_nonneg_right hkt_card (by positivity)
    _ = _ := by ring

lemma prob_div_termC_le_large {M n : ℕ} (hM : 1 ≤ M) (hn100 : 100 ≤ n)
    (hlog5 : (5 : ℝ) ≤ 𝒝 n)
    (hm_min_200 : 200 ≤ ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊)
    (hm_max_le_half : (⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * 𝒝 n)⌋₊ : ℝ) ≤ (n : ℝ) / 2)
    (hm_min_vs_k : (n : ℝ) ^ (1 / 20 : ℝ) + 1 ≤ (n : ℝ) ^ (88 / 1000 : ℝ) / (20 * 𝒝 n))
    (h88_le : (n : ℝ) ^ (88 / 100 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ))
    (hnu_room : (⌈10 * 𝒝 n⌉₊ : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ))
    (hΔ_n : deltaP4 M n ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊ ≤ (n : ℝ) ^ (-30 : ℝ))
    (herr3 : 𝒞 52 * ((11 * 𝒝 n) ^ 4) * (40 * 𝒝 n) ^ 2 * (2 * 𝒝 n) * (n : ℝ) ^ (-(6 / 1000 : ℝ)) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)))
    (herr4 : (n : ℝ) * ((11 * 𝒝 n) ^ 4) * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ))) :
    let m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
    let m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * 𝒝 n)⌋₊
    let ν := ⌈10 * 𝒝 n⌉₊
    let ks := 𝒵 (⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ + 1) (n / 2)
    let ktups (k : ℕ) : Finset (Fin 4 → ℕ) := 𝒢 (fun _ : Fin 4 => 𝕀 (k - ν) k)
    let E_C_term (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
      GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
    ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term kt) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
  dsimp only
  set m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
  set m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * 𝒝 n)⌋₊
  set ν := ⌈10 * 𝒝 n⌉₊
  set ks := 𝒵 (⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ + 1) (n / 2)
  let ktups (k : ℕ) : Finset (Fin 4 → ℕ) := 𝒢 (fun _ : Fin 4 => 𝕀 (k - ν) k)
  let E_C_term (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
    GoodAnatomy (M := M) (n := n) m_min m_max a ∧
      ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
  have hsum_k : ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term kt) ≤
      ∑ k ∈ ks, ((11 * 𝒝 n) ^ 4 * (𝒞 52 * (40 * 𝒝 n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ))) +
        (11 * 𝒝 n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) := 𝒥 (fun k hk => prob_div_termC_per_k_large hM hn100 hlog5 hm_min_200 hm_max_le_half
      hm_min_vs_k h88_le hnu_room hΔ_n hk)
  rw [𝓇] at hsum_k
  have hharm : ∑ k ∈ ks, (1 / (k : ℝ)) ≤ 2 * 𝒝 n := by
    have hsub : ks ⊆ 𝒵 1 n := by
      intro k hk
      rw [𝓂] at hk ⊢
      omega
    have h1 : ∑ k ∈ ks, (1 / (k : ℝ)) ≤ ∑ k ∈ 𝒵 1 n, (1 / (k : ℝ)) := 𝒭 hsub (fun _ _ _ => by positivity)
    have h2 : ∑ k ∈ 𝒵 1 n, (1 / (k : ℝ)) ≤ 1 + 𝒝 n :=
      BSKK.harmonic_le_one_add_log n (by omega)
    linarith
  have hpart1 : ∑ k ∈ ks, (11 * 𝒝 n) ^ 4 * (𝒞 52 * (40 * 𝒝 n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ))) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
    have hfactor : ∑ k ∈ ks, (11 * 𝒝 n) ^ 4 * (𝒞 52 * (40 * 𝒝 n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ))) =
        (𝒞 52 * ((11 * 𝒝 n) ^ 4) * (40 * 𝒝 n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ))) * ∑ k ∈ ks, (1 / (k : ℝ)) := by
      rw [𝒪]; apply 𝒠 rfl; intro k _; ring
    rw [hfactor]
    calc _ ≤ (𝒞 52 * ((11 * 𝒝 n) ^ 4) * (40 * 𝒝 n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ))) * (2 * 𝒝 n) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = 𝒞 52 * ((11 * 𝒝 n) ^ 4) * (40 * 𝒝 n) ^ 2 * (2 * 𝒝 n) * (n : ℝ) ^ (-(6 / 1000 : ℝ)) := by ring
      _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := herr3
  have hpart2 : ∑ _k ∈ ks, (11 * 𝒝 n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
    rw [𝒼, nsmul_eq_mul]
    have hks_le : (ks.card : ℝ) ≤ (n : ℝ) := by
      have : ks.card ≤ n := by
        have hsub : ks ⊆ 𝒵 1 n := by
          intro k hk; rw [𝓂] at hk ⊢; omega
        exact (𝓣 hsub).trans (by simp)
      exact_mod_cast this
    calc (ks.card : ℝ) * ((11 * 𝒝 n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ))
        ≤ (n : ℝ) * ((11 * 𝒝 n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) :=
          mul_le_mul_of_nonneg_right hks_le (by positivity)
      _ = (n : ℝ) * ((11 * 𝒝 n) ^ 4) * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by ring
      _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := herr4
  linarith

theorem bskk_large_R2_H2_R1_H2 :
    OMA.R_Green93_green_93_variants_bskk_large_R2_H2_R1.H2 := by
  obtain ⟨N₀, hN₀⟩ := BSKKH2.deltaP4_uniform_bound
  have hhalf : ∀ᶠ n : ℕ in 𝓺,
      (n : ℝ) ^ (-(1 / 10000000 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20000000 : ℝ)) / 2 := by
    have h := eventually_rpow_le_rpow (a := -(1 / 10000000 : ℝ)) (b := -(1 / 20000000 : ℝ)) (by norm_num) 2
    filter_upwards [h] with n hn
    linarith
  have hall := (eventually_large_params N₀).and
    (eventually_large_err1.and (eventually_large_err2.and (eventually_large_err3.and (eventually_large_err4.and hhalf))))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N₁, hN₁⟩ := hall
  refine ⟨1 / 20000000, by norm_num, N₁, fun M n hM hn _hlogM hF => ?_⟩
  obtain ⟨⟨hn0, hn100, hlog5, hm_min_200, hm_min_le_max, hm_max_le_half, hdeg_cp, hK_cp,
      hm_min_vs_k, h88_le, hnu_room⟩,
      herr1, herr2, herr3, herr4, hhalf_n⟩ := hN₁ n hn
  have hn1 : 1 ≤ n := by omega
  have hΔ_n : deltaP4 M n ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊ ≤ (n : ℝ) ^ (-30 : ℝ) :=
    hN₀ M n hM hn0 hF
  set K_tot := ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
  set m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
  set m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * 𝒝 n)⌋₊
  set K_deg_cp := ⌊(1 / 2 : ℝ) * (n : ℝ) / 2⌋₊
  set ν := ⌈10 * 𝒝 n⌉₊
  let c : ℝ := 1 / 10000000
  let E_div (a : Fin n → Fin (M + 1)) : Prop :=
    ∃ d : ℕ, (n : ℝ) ^ (1 / 10 : ℝ) < (d : ℝ) ∧ 2 * d ≤ n ∧
      ∀ i : Fin 4, ∃ g : (ZMod (p4 i))[X], g.Monic ∧ g.natDegree = d ∧ g ∣ A_mod (p4 i) a
  let E_A (a : Fin n → Fin (M + 1)) : Prop := ∃ i : Fin 4, (X : (ZMod (p4 i))[X]) ^ ν ∣ A_mod (p4 i) a
  let E_B (a : Fin n → Fin (M + 1)) : Prop := ¬ GoodAnatomy (M := M) (n := n) m_min m_max a
  let ks := 𝒵 (⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ + 1) (n / 2)
  let ktups (k : ℕ) : Finset (Fin 4 → ℕ) := 𝒢 (fun _ : Fin 4 => 𝕀 (k - ν) k)
  let E_C_term (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
    GoodAnatomy (M := M) (n := n) m_min m_max a ∧
      ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
  have hsplit : prob M n E_div ≤
      prob M n E_A + prob M n E_B + ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term kt) := by
    have hcov : ∀ a ∈ sampleSpace M n, E_div a →
        E_A a ∨ E_B a ∨ ∃ k ∈ ks, ∃ kt ∈ ktups k, E_C_term kt a := by
      intro a _ ⟨k, hlo, hhi, hdiv4⟩
      by_cases hA : E_A a
      · exact Or.inl hA
      · by_cases hB : E_B a
        · exact Or.inr (Or.inl hB)
        · right; right
          have hgood : GoodAnatomy (M := M) (n := n) m_min m_max a := not_not.mp hB
          have hk_mem : k ∈ ks := by
            rw [𝓂]
            refine ⟨?_, by omega⟩
            have : ⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ < k := (Nat.floor_lt (by positivity)).mpr hlo
            omega
          have hnu_le_k : ν ≤ k := by
            have hle_r : (ν : ℝ) ≤ (k : ℝ) := by linarith
            exact_mod_cast hle_r
          have hexE : ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X],
              E.Monic ∧ E.coeff 0 ≠ 0 ∧ k - ν < E.natDegree ∧ E.natDegree ≤ k ∧ E ∣ A_mod (p4 i) a := by
            intro i
            obtain ⟨gp, hgpm, hgp_deg, hgp_dvd⟩ := hdiv4 i
            obtain ⟨r, E, hEm, hEc0, hgeq⟩ := exists_X_pow_mul_coeff_zero_ne gp hgpm
            have hr_lt : r < ν := by
              by_contra hge; push Not at hge
              apply hA
              refine ⟨i, ?_⟩
              calc (X : (ZMod (p4 i))[X]) ^ ν ∣ X ^ r := pow_dvd_pow X hge
                _ ∣ gp := ⟨E, hgeq⟩
                _ ∣ A_mod (p4 i) a := hgp_dvd
            have hdeg_add : r + E.natDegree = k := by
              rw [← hgp_deg, hgeq, 𝒲 (pow_ne_zero r 𝔪.ne_zero) hEm.ne_zero, 𝔑]
            have hE_dvd : E ∣ A_mod (p4 i) a := dvd_trans ⟨X ^ r, by rw [mul_comm, hgeq]⟩ hgp_dvd
            exact ⟨E, hEm, hEc0, by omega, by omega, hE_dvd⟩
          choose E hEm hEc0 hElo hEhi hEdvd using hexE
          refine ⟨k, hk_mem, fun i => (E i).natDegree, ?_, hgood, fun i => ⟨E i, hEm i, hEc0 i, rfl, hEdvd i⟩⟩
          rw [𝒣]
          intro i
          exact Ĳ.mpr ⟨hElo i, hEhi i⟩
    calc prob M n E_div
        ≤ prob M n (fun a => E_A a ∨ (E_B a ∨ ∃ k ∈ ks, ∃ kt ∈ ktups k, E_C_term kt a)) := prob_mono M n hcov
      _ ≤ prob M n E_A + prob M n (fun a => E_B a ∨ ∃ k ∈ ks, ∃ kt ∈ ktups k, E_C_term kt a) :=
          prob_union_le M n E_A _
      _ ≤ prob M n E_A + (prob M n E_B + prob M n (fun a => ∃ k ∈ ks, ∃ kt ∈ ktups k, E_C_term kt a)) :=
          add_le_add le_rfl (prob_union_le M n E_B _)
      _ ≤ prob M n E_A + (prob M n E_B + ∑ k ∈ ks, prob M n (fun a => ∃ kt ∈ ktups k, E_C_term kt a)) :=
          add_le_add le_rfl (add_le_add le_rfl (prob_bUnion_le M n ks _))
      _ ≤ prob M n E_A + (prob M n E_B + ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term kt)) :=
          add_le_add le_rfl (add_le_add le_rfl (𝒥 (fun k _ => prob_bUnion_le M n (ktups k) _)))
      _ = _ := by ring
  have hprobA : prob M n E_A ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-c) := by
    have h1 : prob M n E_A ≤ ∑ i : Fin 4, prob M n (fun a => (X : (ZMod (p4 i))[X]) ^ ν ∣ A_mod (p4 i) a) := by
      have hsub : ∀ a ∈ sampleSpace M n, E_A a → ∃ i ∈ (𝒤 : Finset (Fin 4)), (X : (ZMod (p4 i))[X]) ^ ν ∣ A_mod (p4 i) a :=
        fun a _ ⟨i, hi⟩ => ⟨i, 𝒡 i, hi⟩
      exact (prob_mono M n hsub).trans (prob_bUnion_le M n 𝒤 _)
    have hnu1 : 1 ≤ ν := 𝓁.mpr (fun h => by
      have h1 : 10 * 𝒝 n ≤ (ν : ℝ) := 𝔘 _
      rw [h, 𝔛] at h1; linarith)
    have h2 : ∑ i : Fin 4, prob M n (fun a => (X : (ZMod (p4 i))[X]) ^ ν ∣ A_mod (p4 i) a) ≤
        4 * (2 / 3 : ℝ) ^ (ν - 1) := by
      calc _ ≤ ∑ _i : Fin 4, (2 / 3 : ℝ) ^ (ν - 1) := 𝒥 (fun i _ => prob_X_pow_dvd_le (p := p4 i) hM hn1 hnu1)
        _ = 4 * (2 / 3 : ℝ) ^ (ν - 1) := by simp
    linarith
  have hprobB : prob M n E_B ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-c) := by
    have h1 := prob_bad_anatomy_le (M := M) (n := n) (m_min := m_min) (m_max := m_max)
      (K_deg := K_deg_cp) (K_tot := K_tot) hM hn1 hm_min_200 hm_min_le_max hdeg_cp hK_cp
    have h2 : 4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) *
        (𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * (m_max : ℝ)) ^ 8) * deltaP4 M n K_tot) ≤
        4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) *
        (𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left hΔ_n (by positivity)
    exact (h1.trans h2).trans herr2
  have hprobC : ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term kt) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-c) :=
    prob_div_termC_le_large hM hn100 hlog5 hm_min_200 hm_max_le_half hm_min_vs_k h88_le
      hnu_room hΔ_n herr3 herr4
  have hprob_total : prob M n E_div ≤ (n : ℝ) ^ (-(1 / 20000000 : ℝ)) / 2 := by
    have h1 : prob M n E_div ≤ (n : ℝ) ^ (-c) := by linarith
    exact h1.trans hhalf_n
  dsimp only
  let D : Fin n → Finset (Fin (M + 1)) := fun i => 𝒤.filter fun x : Fin (M + 1) => i.val = 0 → x.val ≠ 0
  let w : (Fin n → ZMod 210) → ℕ := fun b => ∏ i, ((D i).filter fun x => (x.val : ZMod 210) = b i).card
  let S := 𝒤.filter fun b : Fin n → ZMod 210 => ∃ d : ℕ,
    (n : ℝ) ^ (1 / 10 : ℝ) < d ∧ 2 * d ≤ n ∧
    ∀ p : ℕ, p.Prime → ∀ hp : p ∣ 210, ∃ g : (ZMod p)[X],
      g.Monic ∧ g.natDegree = d ∧ g ∣ X ^ n +
        ∑ i : Fin n, C (ZMod.castHom hp (ZMod p) (b i)) * X ^ (i : ℕ)
  have hpi_eq : 𝒢 D = sampleSpace M n := by
    ext a
    simp only [𝒣, D, 𝒜, 𝒡, true_and, sampleSpace]
    rw [monicPoly_coeff_zero hn1 a]
    constructor
    · intro h
      have h0 := h ⟨0, hn1⟩ rfl
      exact_mod_cast h0
    · intro h i hi
      have hi0 : i = ⟨0, hn1⟩ := Fin.ext hi
      rw [hi0]
      exact_mod_cast h
  have hsum_S : ∑ b ∈ S, w b = ((sampleSpace M n).filter fun a => (fun i => ((a i).val : ZMod 210)) ∈ S).card := by
    have hcr := OMA.R_Green93_green_93_variants_bskk_large_R2_H2_R1.count_residues D (fun x => (x.val : ZMod 210)) S
    rw [← hpi_eq]
    dsimp only [w]
    convert hcr.symm
  have hsum_all : ∑ b : Fin n → ZMod 210, w b = M * (M + 1) ^ (n - 1) := by
    have h1 := OMA.R_Green93_green_93_variants_bskk_large_R2_H2_R1.count_residues D (fun x => (x.val : ZMod 210)) 𝒤
    simp only [𝒡, Finset.filter_true] at h1
    have h1' : ∑ b : Fin n → ZMod 210, w b = (𝒢 D).card := by
      dsimp only [w]
      convert h1.symm
    rw [h1', hpi_eq, card_sampleSpace hn1]
  have hcard_le : ((sampleSpace M n).filter fun a => (fun i => ((a i).val : ZMod 210)) ∈ S).card ≤
      ((sampleSpace M n).filter E_div).card := by
    apply 𝓣
    intro a ha
    rw [𝒜] at ha ⊢
    refine ⟨ha.1, ?_⟩
    have hS_mem := ha.2
    simp only [S, 𝒜, 𝒡, true_and] at hS_mem
    obtain ⟨d, hd_lo, hd_hi, hdiv⟩ := hS_mem
    refine ⟨d, hd_lo, hd_hi, fun i => ?_⟩
    have hp_prime : (p4 i).Prime := (p4_prime i).out
    have hp_dvd : p4 i ∣ 210 := BSKKH2.p4_dvd_210 i
    obtain ⟨g, hgm, hgd, hgdvd⟩ := hdiv (p4 i) hp_prime hp_dvd
    refine ⟨g, hgm, hgd, ?_⟩
    convert hgdvd using 1
    unfold A_mod Green93.monicPoly
    rw [ĉ, 𝕊, 𝕜, ć]
    congr 1
    apply 𝒠 rfl
    intro j _
    rw [Ĉ, Ē, 𝕊, 𝕜]
    simp only [map_natCast]
  rw [hsum_S, hsum_all]
  have hden_pos : (0 : ℝ) < ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by positivity
  unfold prob at hprob_total
  have hprob_mul := (div_le_iff₀ hden_pos).mp hprob_total
  have hcard_r : ((((sampleSpace M n).filter fun a => (fun i => ((a i).val : ZMod 210)) ∈ S).card : ℕ) : ℝ) ≤
      ((((sampleSpace M n).filter E_div).card : ℕ) : ℝ) := by exact_mod_cast hcard_le
  exact hcard_r.trans hprob_mul

end BSKKLarge

theorem OMA.solution : OMA.R_Green93_green_93_variants_bskk_large_R2_H2_R1.H2 :=
  BSKKLarge.bskk_large_R2_H2_R1_H2
