import OMAReductions.R_Green93_green_93_variants_bskk_small_R1_H2_R1
import Mathlib.FieldTheory.Finite.Extension
open Filter renaming eventually_ge_atTop → 𝓉,atTop → 𝓠,Tendsto → 𝕁,eventually_atTop → Į
open Finset renaming mem_filter → 𝒝,sum_congr → 𝒠,mem_powerset → 𝒡,sum_le_sum → 𝒢,univ → 𝒣,mem_univ → 𝒤,Icc → 𝒨,sum_le_sum_of_subset_of_nonneg → 𝒩,mul_sum → 𝒪,mem_product → 𝒬,range → 𝒱,mem_Icc → 𝒵,prod_congr → 𝒶,sum_add_distrib → 𝒷,sum_nonneg → 𝒺,sum_eq_single → 𝒻,sum_const → 𝓀,mem_powersetCard → 𝓄,prod_le_prod → 𝓆,mem_range → 𝓇,mem_image → 𝓈,mem_sdiff → 𝓍,Ico → 𝓐,disjoint_left → 𝓒,sum_eq_zero → 𝓘,prod_nonneg → 𝓙,prod_ne_zero_iff → 𝓛,prod_mul_distrib → 𝓜,mem_Ico → 𝓡,card_le_card → 𝓥,mem_sigma → 𝓪,card_univ → 𝓫,card_erase_of_mem → 𝓬,filter_subset → 𝓮,prod_const → 𝓳,prod_inv_distrib → 𝓴,prod_cons → 𝓶,prod_div_distrib → 𝓻,sum_biUnion → 𝓽,prod_eq_multiset_prod → 𝓾,sum_insert → 𝔂,mem_insert → 𝔃,prod_univ_sum → 𝔆,filter_eq_empty_iff → 𝔇,mem_biUnion → 𝔏,mem_image_of_mem → 𝔐,sum_filter → 𝔕,sum_fiberwise_of_maps_to → 𝔘,prod_const_one → 𝔚,cons_induction → 𝔛,sum_image → 𝔜,card_image_of_injective → 𝔝,prod_coe_sort → 𝔞,card_le_card_of_injOn → 𝔣,sum_product' → 𝔧,sum_div → 𝔪,prod_pow_eq_pow_sum → 𝔬,subset_union_left → 𝔯,sum_boole → 𝔰,mem_union → 𝔱,Ioc → 𝔳,dvd_prod_of_mem → 𝔴,sum_comm → 𝔵,prod_ite → 𝔶,disjoint_sdiff → 𝔸,sum_bij → 𝕀,prod_le_prod' → 𝕃,prod_subset → 𝕅,prod_eq_one → 𝕆,subset_iff → 𝕈,sum_empty → 𝕎,mem_erase → 𝕏,card_pos → 𝕔,nonempty_iff_ne_empty → 𝕗,sum_mul → 𝕙,prod_dvd_of_coprime → 𝕜,filter_singleton → 𝕡,sum_neg_distrib → 𝕣,mem_cons_of_mem → 𝕤,sum_range_succ → 𝕧,sum_range_one → 𝕫,card_union_le → 𝕬,card_powerset → 𝕭,prod_eq_zero → 𝕱,notMem_empty → 𝕲,insert_erase → 𝕳,erase_subset → 𝕴,subset_univ → 𝕵,sup_lt_iff → 𝕹,sum_sigma' → 𝕺,prod_pos → 𝕿,card_bij → 𝖀,mem_Ioc → 𝖁,le_sup → 𝖃,union_subset → Ă,union_sdiff_of_subset → ă,sum_union_inter → Ą,sum_union → ą,sum_singleton → Ć,sum_sigma → ć,sum_range_succ' → Ĉ,sum_range_eq_add_Ico → ĉ,sum_range_add_sum_Ico → Ċ,sum_mul_sum → ċ,subset_union_right → Č,single_le_sum → č,sdiff_subset_sdiff → Ď,sdiff_subset → ď,prod_union → Đ,prod_le_prod_of_subset_of_one_le' → đ,prod_insert → Ē,prod_erase_mul → ē,prod_eq_single → Ĕ,prod_add → ĕ,one_le_prod' → Ė,min'_mem → ė,min'_le → Ę,mem_singleton → ę,mem_cons_self → Ě,mem_coe → ě,mem_attach → Ĝ,induction_on → ĝ,ext_iff → Ğ,exists_subset_card_eq → ğ,exists_max_image → Ġ,empty_mem_powerset → ġ,disjoint_right → Ģ,card_union_of_disjoint → ģ,card_sdiff_of_subset → Ĥ,card_range → ĥ,card_product → Ħ,card_powersetCard → ħ,card_image_le → Ĩ,card_filter_le → ĩ,card_empty → Ī,card_biUnion_le → ī,biUnion_insert → Ĭ,abs_prod → ĭ
open Finset.Subset renaming rfl → 𝔿,trans → 𝖌
open Fintype renaming mem_piFinset → 𝒯,piFinset → 𝒾,card_fin → 𝓩,card_piFinset → 𝓿,sum_sigma → Ā,card_pi → ā
open Function renaming Injective → 𝓼
open Int renaming castRingHom → 𝔁
open Multiset renaming count_replicate → 𝒥,mem_toFinset → 𝒧,replicate → 𝒰,mem_filter → 𝓁,le_iff_count → 𝓎,count_eq_zero → 𝓓,count_sum' → 𝓖,prod_sum → 𝓯,eq_of_mem_replicate → 𝓰,count_filter_of_pos → 𝓱,prod_add → 𝓸,filter_add → 𝓺,mem_of_mem_filter → 𝔄,mem_sum → 𝔅,count_ne_zero → 𝔓,toFinset_add → 𝔖,mem_add → 𝔗,prod_dvd_prod_of_le → 𝔟,count → 𝔨,prod_zero → 𝔩,toFinset_card_le → 𝔫,map_id' → 𝔮,filter_eq_nil → 𝔲,count_add → 𝕄,count_replicate_self → 𝕊,filter_eq_self → 𝕝,mem_of_le → 𝕪,prod_ne_zero → 𝖔,mem_singleton_self → 𝖕,mem_replicate → 𝖖,mem_map → 𝖗,map_id → 𝖘,map_congr → 𝖙,induction_on → 𝖚,filter_add_not → 𝖛,filter → 𝖜,exists_mem_of_ne_zero → 𝖝,count_singleton_self → 𝖞,count_singleton → 𝖟
open Nat renaming one_le_iff_ne_zero → 𝒸,cast_pos → 𝒽,ceil_lt_add_one → 𝓑,cast_nonneg → 𝓔,lt_succ_iff → 𝓚,mul_le_mul_left → 𝔎,div_le_self → 𝔑,le_ceil → 𝔔,floor_le → 𝔙,cast_zero → 𝔡,mul_le_mul_right → 𝔤,lt_floor_add_one → 𝔥,div_le_div_right → 𝔦,succ_pos → 𝔹,le_floor → 𝔺,cast_add → 𝔾,pow_log_le_self → 𝕇,add_sub_cancel → 𝕉,sqrt → 𝕐,cast_mul → 𝕒,card_Icc → 𝕓,zero_le → 𝕘,floor_mono → 𝕟,cast_ofNat → 𝕠,ceil_mono → 𝕥,cast_prod → 𝕦,cast_sub → 𝕮,cast_one → 𝕯,eq_zero_of_le_zero → 𝕰,div_pos → 𝕶,cast_le → 𝕷,add_le_add_right → 𝕸,pos_iff_ne_zero → 𝕻,div_mul_le_self → 𝕼,sub_add_cancel → 𝕾,mul_le_mul → 𝖆,mul_div_le → 𝖇,cast_sum → 𝖊,cast_pow → 𝖋
open Polynomial renaming natDegree_le_of_dvd → 𝒹,natDegree_mul → 𝒼,mul_coeff_zero → 𝒿,leadingCoeff_mul → 𝓏,natDegree_prod → 𝓦,isUnit_iff_degree_eq_zero → 𝓲,natDegree → 𝓷,degree_eq_natDegree → 𝓹,eq_of_monic_of_associated → 𝔈,natDegree_pow → 𝔊,degree_X_pow → 𝔍,natDegree_X_pow → 𝔢,monic_X → 𝕂,degree_sum_le → 𝕕,degree_mul_le → 𝕖,natDegree_X → 𝕚,degree_C_le → 𝕛,X_dvd_iff → 𝕞,not_isUnit_X → 𝖎,normalize_eq_self_iff_monic → 𝖏,natDegree_add_eq_left_of_degree_lt → 𝖐,map_dvd → 𝖑,coeff_map → 𝖒,X_pow_dvd_iff → 𝖓
open Real renaming log → 𝒜,exp → 𝒞,exp_nat_mul → 𝒦,exp_pos → 𝒭,rpow_nonneg → 𝒲,rpow_le_rpow_of_exponent_le → 𝒳,log_le_log → 𝒴,exp_log → 𝓂,exp_le_exp → 𝓃,exp_add → 𝓅,log_le_sub_one_of_pos → 𝓊,rpow_pos_of_pos → 𝓋,exp_one_lt_d9 → 𝓌,rpow_natCast → 𝓗,rpow_mul → 𝓢,rpow_add → 𝓣,rpow_le_rpow → 𝓧,log_nonneg → 𝓨,rpow_neg → 𝓭,add_one_le_exp → 𝓵,rpow_one → 𝔀,rpow_def_of_pos → 𝔉,log_pos → 𝔋,log_exp → 𝔌,log_two_lt_d9 → 𝔒,exp_one_gt_d9 → 𝔭,exp_sum → 𝔷,log_div → 𝕌,rpow_neg_one → 𝕍,log_inv → 𝕨,rpow_lt_rpow → 𝕽,mul_rpow → 𝖄,exp_zero → 𝖅,log_pow → 𝖈,exp_neg → 𝖉,sum_le_exp_of_nonneg → Ĳ,rpow_sum_of_pos → ĳ,rpow_sub → Ĵ,rpow_le_rpow_of_exponent_ge → ĵ,one_rpow → Ķ,one_le_exp_iff → ķ,log_two_gt_d9 → ĸ,log_prod → Ĺ,log_one → ĺ,log_mul → Ļ,log_lt_log → ļ,inv_rpow → Ľ,finsetProd_rpow → ľ,div_rpow → Ŀ
open Set renaming mem_univ → 𝕑,finite_range → 𝖂,InjOn → 𝖍
open ZMod renaming natCast_eq_zero_iff → 𝕢,val_natCast_of_lt → 𝕩,val_lt → į,val → İ,card → ı


/-!
Proof of `OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H3`:
BSKK23 Proposition 2.2 restricted to divisors of degree in `(√n, θn]`
for monic integer polynomials with uniform coefficients in `{0, …, M}` and `a₀ ≠ 0`,
using the four-prime finite-field reduction modulo `{2, 3, 5, 7}`.
-/

open scoped BigOperators Classical
open Polynomial

namespace BSKK


/-
# Section 1: Polynomial Basics over `ZMod p`, Proposition 8.1, Smooth/Rough Decomposition, and `Δ_𝒫`
-/



/- Section 1.1: Monic Polynomials over `ZMod p` -/

noncomputable def polyOf (p d : ℕ) (c : Fin d → Fin p) : (ZMod p)[X] :=
  X ^ d + ∑ j : Fin d, C ((c j : ℕ) : ZMod p) * X ^ (j : ℕ)

lemma polyOf_coeff_lt {p d : ℕ} (c : Fin d → Fin p) {k : ℕ} (hk : k < d) :
    (polyOf p d c).coeff k = ((c ⟨k, hk⟩ : ℕ) : ZMod p) := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, if_neg (ne_of_lt hk), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [𝒻 ⟨k, hk⟩]
  · simp
  · intro b _ hb
    have : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (𝒤 _) h

lemma polyOf_coeff_eq {p d : ℕ} (c : Fin d → Fin p) :
    (polyOf p d c).coeff d = 1 := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, if_pos rfl, finsetSum_coeff]
  have h0 : ∑ x : Fin d, (C ((c x : ℕ) : ZMod p) * X ^ (x : ℕ)).coeff d = 0 := by
    apply 𝓘
    intro x _
    rw [coeff_C_mul, coeff_X_pow, if_neg (ne_of_gt x.isLt), mul_zero]
  rw [h0, add_zero]

lemma polyOf_coeff_gt {p d : ℕ} (c : Fin d → Fin p) {k : ℕ} (hk : d < k) :
    (polyOf p d c).coeff k = 0 := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, if_neg (ne_of_gt hk), zero_add, finsetSum_coeff]
  apply 𝓘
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

lemma polyOf_injective {p d : ℕ} [NeZero p] : 𝓼 (polyOf p d) := by
  intro c₁ c₂ h
  funext k
  have hk := congr_arg (fun f => f.coeff (k : ℕ)) h
  rw [polyOf_coeff_lt c₁ k.isLt, polyOf_coeff_lt c₂ k.isLt] at hk
  have hv : ((c₁ k : ℕ) : ZMod p).val = ((c₂ k : ℕ) : ZMod p).val := congr_arg İ hk
  rw [𝕩 (c₁ k).isLt, 𝕩 (c₂ k).isLt] at hv
  exact Fin.ext hv

lemma exists_polyOf {p d : ℕ} [NeZero p] (f : (ZMod p)[X]) (hf : f.Monic) (hd : f.natDegree = d) :
    ∃ c : Fin d → Fin p, polyOf p d c = f := by
  refine ⟨fun j => ⟨(f.coeff (j : ℕ)).val, į _⟩, ?_⟩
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
  𝒣.image (polyOf p d)

lemma mem_MonicPoly {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ MonicPoly p d ↔ f.Monic ∧ f.natDegree = d := by
  constructor
  · rintro hf
    rcases 𝓈.mp hf with ⟨c, _, rfl⟩
    exact ⟨polyOf_monic c, polyOf_natDegree c⟩
  · rintro ⟨hm, hd⟩
    rcases exists_polyOf f hm hd with ⟨c, rfl⟩
    exact 𝔐 _ (𝒤 c)

lemma card_MonicPoly (p d : ℕ) [NeZero p] : (MonicPoly p d).card = p ^ d := by
  rw [MonicPoly, 𝔝 _ polyOf_injective]
  simp [ā]

noncomputable def MonicPolyLe (p m : ℕ) : Finset (ZMod p)[X] :=
  (𝒱 (m + 1)).biUnion (MonicPoly p)

lemma mem_MonicPolyLe {p m : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ MonicPolyLe p m ↔ f.Monic ∧ f.natDegree ≤ m := by
  simp only [MonicPolyLe, 𝔏, 𝓇, mem_MonicPoly]
  constructor
  · rintro ⟨d, hd, hm, rfl⟩; exact ⟨hm, 𝓚.mp hd⟩
  · rintro ⟨hm, hle⟩; exact ⟨f.natDegree, 𝓚.mpr hle, hm, rfl⟩

/- Section 1.2: Norm `‖f‖_p = p^(deg f)` -/

noncomputable def normP (p : ℕ) (f : (ZMod p)[X]) : ℝ := (p : ℝ) ^ f.natDegree

lemma normP_pos {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : 0 < normP p f :=
  pow_pos (𝒽.mpr (Fact.out : p.Prime).pos) _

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
  induction s using 𝔛 with
  | empty => simp [normP_one]
  | cons a s ha ih =>
    rw [𝓶, 𝓶, normP_mul (hf a (Ě a s))]
    · rw [ih (fun i hi => hf i (𝕤 hi))]
    · exact 𝓛.mpr (fun i hi => hf i (𝕤 hi))

lemma two_le_normP_of_pos_deg {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (hd : 1 ≤ f.natDegree) :
    (2 : ℝ) ≤ normP p f := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
    _ ≤ (p : ℝ) ^ 1 := by gcongr
    _ ≤ (p : ℝ) ^ f.natDegree := pow_le_pow_right₀ (by linarith) hd

/- Section 1.3: Irreducible Monic Polynomials & Proposition 8.1 -/

noncomputable def IrredPoly (p d : ℕ) : Finset (ZMod p)[X] :=
  (MonicPoly p d).filter Irreducible

noncomputable def IrredLeAll (p m : ℕ) : Finset (ZMod p)[X] :=
  (𝒨 1 m).biUnion (IrredPoly p)

noncomputable def IrredLe (p m : ℕ) : Finset (ZMod p)[X] :=
  (IrredLeAll p m).filter (fun f => f.coeff 0 ≠ 0)

lemma mem_IrredPoly {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ IrredPoly p d ↔ f.Monic ∧ f.natDegree = d ∧ Irreducible f := by
  simp [IrredPoly, mem_MonicPoly, and_assoc]

lemma mem_IrredLeAll {p m : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ IrredLeAll p m ↔ f.Monic ∧ 1 ≤ f.natDegree ∧ f.natDegree ≤ m ∧ Irreducible f := by
  simp only [IrredLeAll, 𝔏, 𝒵, mem_IrredPoly]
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
    have hdvd : X ∣ f := 𝕞.mpr h0
    have hassoc : Associated f X := (hi.dvd_iff.mp hdvd).resolve_left 𝖎
    exact hne (𝔈 hm monic_X hassoc)
  · intro h0 hEq
    subst hEq; simp at h0

/-- Proposition 8.1 (upper bound): `π_p(d) ≤ p^d / d` for `d ≥ 1`. -/
lemma card_IrredPoly_mul_le (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    d * (IrredPoly p d).card ≤ p ^ d := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hne : (X ^ p ^ d - X : (ZMod p)[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) (𝕻.mp hd) hp
  have hdvd_each : ∀ f ∈ IrredPoly p d, f ∣ (X ^ p ^ d - X : (ZMod p)[X]) := by
    intro f hf
    rcases mem_IrredPoly.mp hf with ⟨_, hdeg, hi⟩
    have h1 := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)
    have hcard : Nat.card (ZMod p) = p := by simp [ı]
    rw [hcard] at h1
    exact h1.mp (hdeg ▸ dvd_refl d)
  have hcop : Set.Pairwise (IrredPoly p d : Set (ZMod p)[X]) IsCoprime := by
    intro f hf g hg hne'
    rcases mem_IrredPoly.mp hf with ⟨hmf, _, hif⟩
    rcases mem_IrredPoly.mp hg with ⟨hmg, _, hig⟩
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hif).coprime_iff_not_dvd.mpr fun hdvd =>
      hne' (𝔈 hmf hmg
        ((hig.dvd_iff.mp hdvd).resolve_left hif.not_isUnit).symm)
  have hprod_dvd : (∏ f ∈ IrredPoly p d, f) ∣ (X ^ p ^ d - X : (ZMod p)[X]) := 𝕜 hcop hdvd_each
  have hdeg_le := 𝒹 hprod_dvd hne
  have hdeg_rhs : (X ^ p ^ d - X : (ZMod p)[X]).natDegree = p ^ d :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq (ZMod p) (𝕻.mp hd) hp
  have hdeg_lhs : (∏ f ∈ IrredPoly p d, f).natDegree = d * (IrredPoly p d).card := by
    rw [𝓦 _ _ (fun f hf => (mem_IrredPoly.mp hf).1.ne_zero)]
    calc ∑ f ∈ IrredPoly p d, f.natDegree
        = ∑ _f ∈ IrredPoly p d, d := 𝒠 rfl (fun f hf => (mem_IrredPoly.mp hf).2.1)
      _ = (IrredPoly p d).card * d := by simp
      _ = d * (IrredPoly p d).card := mul_comm _ _
  omega

lemma card_IrredPoly_le (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    ((IrredPoly p d).card : ℝ) ≤ (p : ℝ) ^ d / (d : ℝ) := by
  have hdpos : (0 : ℝ) < d := 𝒽.mpr hd
  rw [le_div_iff₀ hdpos, mul_comm]
  exact_mod_cast card_IrredPoly_mul_le p d hd

lemma sum_inv_normP_IrredPoly_le (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    ∑ I ∈ IrredPoly p d, 1 / normP p I ≤ 1 / (d : ℝ) := by
  have h1 : ∑ I ∈ IrredPoly p d, 1 / normP p I = ((IrredPoly p d).card : ℝ) / (p : ℝ) ^ d := by
    rw [div_eq_mul_inv, ← nsmul_eq_mul, ← 𝓀]
    apply 𝒠 rfl
    intro I hI
    rw [one_div, normP, (mem_IrredPoly.mp hI).2.1]
  rw [h1]
  have hpd : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (𝒽.mpr (Fact.out : p.Prime).pos) d
  rw [div_le_iff₀ hpd, one_div_mul_eq_div]
  exact card_IrredPoly_le p d hd

lemma harmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ 𝒨 1 m, (1 : ℝ) / d ≤ 1 + 𝒜 m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := 𝒸.mpr hk
      have hsplit : 𝒨 1 (k + 1) = insert (k + 1) (𝒨 1 k) := by
        ext x; simp only [𝒵, 𝔃]; omega
      rw [hsplit, 𝔂 (by simp)]
      have hih := ih hk1
      have hkpos : (0 : ℝ) < k := 𝒽.mpr hk1
      have hk1pos : (0 : ℝ) < (k + 1 : ℕ) := 𝒽.mpr (𝔹 k)
      have hlog : (1 : ℝ) / (k + 1 : ℕ) ≤ 𝒜 (k + 1 : ℕ) - 𝒜 k := by
        rw [← 𝕌 hk1pos.ne' hkpos.ne']
        have hstep : (1 : ℝ) - (k : ℝ) / (k + 1 : ℕ) = 1 / (k + 1 : ℕ) := by
          push_cast; field_simp; ring
        have hle := 𝓊 (div_pos hkpos hk1pos)
        have hneg : -𝒜 ((k : ℝ) / (k + 1 : ℕ)) = 𝒜 ((k + 1 : ℕ) / (k : ℝ)) := by
          rw [← 𝕨, inv_div]
        linarith
      linarith

lemma sum_inv_normP_IrredLe_le (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    ∑ I ∈ IrredLe p m, 1 / normP p I ≤ 1 + 𝒜 m := by
  have hsub : IrredLe p m ⊆ IrredLeAll p m := 𝓮 _ _
  calc ∑ I ∈ IrredLe p m, 1 / normP p I
      ≤ ∑ I ∈ IrredLeAll p m, 1 / normP p I := 𝒩 hsub (fun I _ _ => div_nonneg zero_le_one (normP_nonneg I))
    _ = ∑ d ∈ 𝒨 1 m, ∑ I ∈ IrredPoly p d, 1 / normP p I := by
        rw [IrredLeAll, 𝓽]
        intro d₁ _ d₂ _ hne
        change Disjoint (IrredPoly p d₁) (IrredPoly p d₂)
        rw [𝓒]
        intro f hf₁ hf₂
        exact hne ((mem_IrredPoly.mp hf₁).2.1.symm.trans (mem_IrredPoly.mp hf₂).2.1)
    _ ≤ ∑ d ∈ 𝒨 1 m, (1 : ℝ) / d := 𝒢 (fun d hd => sum_inv_normP_IrredPoly_le p d (𝒵.mp hd).1)
    _ ≤ 1 + 𝒜 m := harmonic_le_one_add_log m hm

lemma sum_inv_normP_sq_IrredLe_le (p m : ℕ) [Fact p.Prime] :
    ∑ I ∈ IrredLe p m, 1 / (normP p I) ^ 2 ≤ 1 := by
  have hsub : IrredLe p m ⊆ IrredLeAll p m := 𝓮 _ _
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  calc ∑ I ∈ IrredLe p m, 1 / (normP p I) ^ 2
      ≤ ∑ I ∈ IrredLeAll p m, 1 / (normP p I) ^ 2 := 𝒩 hsub (fun I _ _ => by positivity)
    _ = ∑ d ∈ 𝒨 1 m, ∑ I ∈ IrredPoly p d, 1 / (normP p I) ^ 2 := by
        rw [IrredLeAll, 𝓽]
        intro d₁ _ d₂ _ hne
        change Disjoint (IrredPoly p d₁) (IrredPoly p d₂)
        rw [𝓒]
        intro f hf₁ hf₂
        exact hne ((mem_IrredPoly.mp hf₁).2.1.symm.trans (mem_IrredPoly.mp hf₂).2.1)
    _ ≤ ∑ d ∈ 𝒨 1 m, (1 / 2 : ℝ) ^ d := by
        apply 𝒢
        intro d hd
        have hd1 : 1 ≤ d := (𝒵.mp hd).1
        have hpd : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (by linarith) d
        have h1 : ∑ I ∈ IrredPoly p d, 1 / (normP p I) ^ 2 =
            ((IrredPoly p d).card : ℝ) / ((p : ℝ) ^ d) ^ 2 := by
          rw [div_eq_mul_inv, ← nsmul_eq_mul, ← 𝓀]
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
        have hgeom : ∀ k : ℕ, ∑ d ∈ 𝒨 1 k, (1 / 2 : ℝ) ^ d = 1 - (1 / 2 : ℝ) ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hsp : 𝒨 1 (k + 1) = insert (k + 1) (𝒨 1 k) := by
              ext x; simp only [𝒵, 𝔃]; omega
            rw [hsp, 𝔂 (by simp), ih]
            ring
        rw [hgeom m]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]

/- Section 1.4: Unique Factorization, `ω`, `τ`, Smooth and Rough Parts -/

lemma monic_of_mem_normalizedFactors {p : ℕ} [Fact p.Prime] {f I : (ZMod p)[X]}
    (hI : I ∈ UniqueFactorizationMonoid.normalizedFactors f) : I.Monic := by
  have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor I hI
  have hne := (UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI).ne_zero
  exact (𝖏 hne).mp hnorm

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
    id (fun I hI => monic_of_mem_normalizedFactors (𝔄 hI))
  simpa using h

lemma roughPart_monic {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    (roughPart m f).Monic := by
  unfold roughPart
  have h := monic_multiset_prod_of_monic
    ((UniqueFactorizationMonoid.normalizedFactors f).filter (fun I => ¬(I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)))
    id (fun I hI => monic_of_mem_normalizedFactors (𝔄 hI))
  simpa using h

lemma smoothPart_mul_roughPart {p : ℕ} [Fact p.Prime] (m : ℕ) {f : (ZMod p)[X]} (hf : f.Monic) :
    smoothPart m f * roughPart m f = f := by
  unfold smoothPart roughPart
  rw [← 𝓸, 𝖛, normalizedFactors_prod_of_monic hf]

lemma normalizedFactors_of_monic_prod {p : ℕ} [Fact p.Prime] (s : Multiset (ZMod p)[X])
    (hs : ∀ I ∈ s, I.Monic ∧ Irreducible I) :
    UniqueFactorizationMonoid.normalizedFactors s.prod = s := by
  rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq s (fun I hI => (hs I hI).2)]
  conv_rhs => rw [← 𝖘 s]
  exact 𝖙 rfl (fun I hI => (hs I hI).1.normalize_eq_self)

lemma normalizedFactors_smoothPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    UniqueFactorizationMonoid.normalizedFactors (smoothPart m f) =
      (UniqueFactorizationMonoid.normalizedFactors f).filter
        (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m) := by
  apply normalizedFactors_of_monic_prod
  intro I hI
  have hI' := 𝔄 hI
  exact ⟨monic_of_mem_normalizedFactors hI',
    UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI'⟩

lemma normalizedFactors_roughPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    UniqueFactorizationMonoid.normalizedFactors (roughPart m f) =
      (UniqueFactorizationMonoid.normalizedFactors f).filter
        (fun I => ¬(I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)) := by
  apply normalizedFactors_of_monic_prod
  intro I hI
  have hI' := 𝔄 hI
  exact ⟨monic_of_mem_normalizedFactors hI',
    UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI'⟩

lemma isSmooth_smoothPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    IsSmooth m (smoothPart m f) := by
  refine ⟨smoothPart_monic m f, fun I hI => ?_⟩
  rw [normalizedFactors_smoothPart] at hI
  exact (𝓁.mp hI).2

lemma isRough_roughPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    IsRough m (roughPart m f) := by
  refine ⟨roughPart_monic m f, fun I hI => ?_⟩
  rw [normalizedFactors_roughPart] at hI
  exact (𝓁.mp hI).2

lemma coeff_zero_ne_of_isSmooth {p : ℕ} [Fact p.Prime] {m : ℕ} {f : (ZMod p)[X]}
    (hf : IsSmooth m f) : f.coeff 0 ≠ 0 := by
  rw [← normalizedFactors_prod_of_monic hf.1]
  have hprod : ((UniqueFactorizationMonoid.normalizedFactors f).prod).coeff 0 =
      ((UniqueFactorizationMonoid.normalizedFactors f).map (fun I => I.coeff 0)).prod := by
    induction (UniqueFactorizationMonoid.normalizedFactors f) using 𝖚 with
    | empty => simp
    | cons a s ih => simp [𝒿, ih]
  rw [hprod]
  exact 𝖔 (fun h0 => by
    rcases 𝖗.mp h0 with ⟨I, hI, hI0⟩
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
      exact 𝕪 hle' hself
    exact hr.2 I hmem ⟨hc0, hle⟩
  · intro hnot
    refine ⟨hf, fun I hI ⟨hc0, hle⟩ => ?_⟩
    have hmI := monic_of_mem_normalizedFactors hI
    have hiI := UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI
    have hd1 : 1 ≤ I.natDegree := 𝒸.mpr fun h0 => by
      have hunit : IsUnit I := by
        rw [𝓲]
        exact (𝓹 hiI.ne_zero).trans (by simp [h0])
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
  rw [𝕝.mpr hf.2, normalizedFactors_prod_of_monic hf.1]

lemma roughPart_eq_self_of_isRough {p : ℕ} [Fact p.Prime] {m : ℕ} {f : (ZMod p)[X]}
    (hf : IsRough m f) : roughPart m f = f := by
  unfold roughPart
  rw [𝕝.mpr hf.2, normalizedFactors_prod_of_monic hf.1]

lemma smoothPart_mul {p : ℕ} [Fact p.Prime] (m : ℕ) {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) :
    smoothPart m (f * g) = smoothPart m f * smoothPart m g := by
  unfold smoothPart
  rw [normalizedFactors_mul_of_monic hf hg, 𝓺, 𝓸]

lemma roughPart_mul {p : ℕ} [Fact p.Prime] (m : ℕ) {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) :
    roughPart m (f * g) = roughPart m f * roughPart m g := by
  unfold roughPart
  rw [normalizedFactors_mul_of_monic hf hg, 𝓺, 𝓸]

lemma smoothPart_dvd_smoothPart {p : ℕ} [Fact p.Prime] {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (f : (ZMod p)[X]) : smoothPart m₁ f ∣ smoothPart m₂ f := by
  unfold smoothPart
  apply 𝔟
  rw [𝓎]
  intro I
  by_cases h1 : I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m₁
  · have h2 : I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m₂ := ⟨h1.1, le_trans h1.2 hm⟩
    simp [h1, h2]
  · simp [h1]

lemma omegaP_mul_le {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]} (hf : f.Monic) (hg : g.Monic) :
    omegaP (f * g) ≤ omegaP f + omegaP g := by
  unfold omegaP
  rw [normalizedFactors_mul_of_monic hf hg, 𝔖]
  exact 𝕬 _ _

lemma tauP_pos {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : 1 ≤ tauP f := by
  unfold tauP
  exact Ė (fun _ _ => 𝔹 _)

lemma tauP_mul_le {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]} (hf : f.Monic) (hg : g.Monic) :
    tauP (f * g) ≤ tauP f * tauP g := by
  unfold tauP
  rw [normalizedFactors_mul_of_monic hf hg, 𝔖]
  set sf := UniqueFactorizationMonoid.normalizedFactors f
  set sg := UniqueFactorizationMonoid.normalizedFactors g
  have h1 : ∀ I ∈ sf.toFinset ∪ sg.toFinset,
      (sf + sg).count I + 1 ≤ (sf.count I + 1) * (sg.count I + 1) := by
    intro I _
    rw [𝕄]
    nlinarith
  calc ∏ I ∈ sf.toFinset ∪ sg.toFinset, ((sf + sg).count I + 1)
      ≤ ∏ I ∈ sf.toFinset ∪ sg.toFinset, ((sf.count I + 1) * (sg.count I + 1)) := 𝕃 h1
    _ = (∏ I ∈ sf.toFinset ∪ sg.toFinset, (sf.count I + 1)) *
        (∏ I ∈ sf.toFinset ∪ sg.toFinset, (sg.count I + 1)) := 𝓜
    _ = (∏ I ∈ sf.toFinset, (sf.count I + 1)) * (∏ I ∈ sg.toFinset, (sg.count I + 1)) := by
        congr 1
        · symm
          apply 𝕅 𝔯
          intro I _ hI
          simp [𝓓.mpr (by simpa using hI)]
        · symm
          apply 𝕅 Č
          intro I _ hI
          simp [𝓓.mpr (by simpa using hI)]

lemma tauP_le_of_dvd {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) (hdvd : f ∣ g) : tauP f ≤ tauP g := by
  have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    hf.ne_zero hg.ne_zero).mp hdvd
  unfold tauP
  have hsub : (UniqueFactorizationMonoid.normalizedFactors f).toFinset ⊆
      (UniqueFactorizationMonoid.normalizedFactors g).toFinset := by
    intro I hI
    exact 𝒧.mpr (𝕪 hle (𝒧.mp hI))
  calc ∏ I ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
        ((UniqueFactorizationMonoid.normalizedFactors f).count I + 1)
      ≤ ∏ I ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
        ((UniqueFactorizationMonoid.normalizedFactors g).count I + 1) := 𝕃 (fun I _ => 𝕸 (𝓎.mp hle I) 1)
    _ ≤ ∏ I ∈ (UniqueFactorizationMonoid.normalizedFactors g).toFinset,
        ((UniqueFactorizationMonoid.normalizedFactors g).count I + 1) := đ hsub (fun _ _ _ => 𝔹 _)

noncomputable def monicDivisors {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : Finset (ZMod p)[X] :=
  (MonicPolyLe p f.natDegree).filter (fun d => d ∣ f)

lemma mem_monicDivisors {p : ℕ} [Fact p.Prime] {f d : (ZMod p)[X]} (hf : f.Monic) :
    d ∈ monicDivisors f ↔ d.Monic ∧ d ∣ f := by
  simp only [monicDivisors, 𝒝, mem_MonicPolyLe]
  constructor
  · rintro ⟨⟨hm, _⟩, hdvd⟩; exact ⟨hm, hdvd⟩
  · rintro ⟨hm, hdvd⟩; exact ⟨⟨hm, 𝒹 hdvd hf.ne_zero⟩, hdvd⟩

lemma card_monicDivisors_eq_tauP {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (hf : f.Monic) :
    (monicDivisors f).card = tauP f := by
  set sf := UniqueFactorizationMonoid.normalizedFactors f
  set S := sf.toFinset
  let box : Finset ((I : S) → ℕ) := 𝒾 (fun I : S => 𝒱 (sf.count I.1 + 1))
  have hcard_box : box.card = tauP f := by
    rw [𝓿]
    simp only [ĥ, tauP]
    exact 𝔞 S (fun I => sf.count I + 1)
  have hnf_exp : ∀ e : (I : S) → ℕ,
      UniqueFactorizationMonoid.normalizedFactors (∏ I : S, I.1 ^ (e I)) =
        ∑ I : S, 𝒰 (e I) I.1 := by
    intro e
    have h1 : ∏ I : S, I.1 ^ (e I) = (∑ I : S, 𝒰 (e I) I.1).prod := by
      rw [𝓯]; exact 𝒶 rfl (fun I _ => by simp)
    rw [h1]
    apply normalizedFactors_of_monic_prod
    intro J hJ
    rcases 𝔅.mp hJ with ⟨I, _, hJI⟩
    rw [𝓰 hJI]
    have hI := 𝒧.mp I.2
    exact ⟨monic_of_mem_normalizedFactors hI,
      UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hI⟩
  rw [← hcard_box]
  symm
  refine 𝖀 (fun (e : (I : S) → ℕ) _ => ∏ I : S, I.1 ^ (e I)) ?_ ?_ ?_
  · intro e he
    rw [mem_monicDivisors hf]
    have hmon : (∏ I : S, I.1 ^ (e I)).Monic :=
      monic_prod_of_monic _ _ (fun I _ => (monic_of_mem_normalizedFactors (𝒧.mp I.2)).pow _)
    refine ⟨hmon, ?_⟩
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hmon.ne_zero hf.ne_zero]
    rw [hnf_exp e, 𝓎]
    intro J
    rw [𝓖]
    by_cases hJ : J ∈ S
    · rw [𝒻 ⟨J, hJ⟩]
      · simp only [𝕊]
        have := (𝒯.mp he) ⟨J, hJ⟩
        exact 𝓚.mp (𝓇.mp this)
      · intro I _ hne
        rw [𝒥, if_neg (fun h => hne (Subtype.ext h))]
      · intro h; exact absurd (𝒤 _) h
    · have h0 : ∑ I : S, 𝔨 J (𝒰 (e I) I.1) = 0 := by
        apply 𝓘
        intro I _
        rw [𝒥, if_neg (fun (h : I.1 = J) => hJ (h ▸ I.2))]
      rw [h0]; exact 𝕘 _
  · intro e₁ _ e₂ _ hEq
    have hms := congr_arg UniqueFactorizationMonoid.normalizedFactors hEq
    rw [hnf_exp e₁, hnf_exp e₂] at hms
    funext I
    have hc := congr_arg (𝔨 I.1) hms
    simp only [𝓖] at hc
    rw [𝒻 I (fun J _ hne => by rw [𝒥, if_neg (fun h => hne (Subtype.ext h))]) (fun h => absurd (𝒤 _) h), 𝒻 I (fun J _ hne => by rw [𝒥, if_neg (fun h => hne (Subtype.ext h))]) (fun h => absurd (𝒤 _) h)] at hc
    simpa using hc
  · intro d hd
    rcases (mem_monicDivisors hf).mp hd with ⟨hmd, hdvd⟩
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hmd.ne_zero hf.ne_zero).mp hdvd
    refine ⟨fun I => (UniqueFactorizationMonoid.normalizedFactors d).count I.1, ?_, ?_⟩
    · rw [𝒯]
      intro I
      exact 𝓇.mpr (𝓚.mpr (𝓎.mp hle I.1))
    · have h1 : ∏ I : S, I.1 ^ ((UniqueFactorizationMonoid.normalizedFactors d).count I.1) =
          (∑ I : S, 𝒰 ((UniqueFactorizationMonoid.normalizedFactors d).count I.1) I.1).prod := by
        rw [𝓯]; exact 𝒶 rfl (fun I _ => by simp)
      rw [h1]
      have hms : ∑ I : S, 𝒰 ((UniqueFactorizationMonoid.normalizedFactors d).count I.1) I.1 =
          UniqueFactorizationMonoid.normalizedFactors d := by
        ext J
        rw [𝓖]
        by_cases hJ : J ∈ S
        · rw [𝒻 ⟨J, hJ⟩]
          · simp
          · intro I _ hne
            rw [𝒥, if_neg (fun h => hne (Subtype.ext h))]
          · intro h; exact absurd (𝒤 _) h
        · have h0 : (UniqueFactorizationMonoid.normalizedFactors d).count J = 0 := 𝕰 ((𝓎.mp hle J).trans
              (le_of_eq (𝓓.mpr (by simpa [S] using hJ))))
          rw [h0]
          apply 𝓘
          intro I _
          rw [𝒥, if_neg (fun (h : I.1 = J) => hJ (h ▸ I.2))]
      rw [hms, normalizedFactors_prod_of_monic hmd]

/- Section 1.5: Sample Space, `Δ_𝒫` Projections, and `X^ν ∣ A_p` Bound -/

def p4 : Fin 4 → ℕ := ![2, 3, 5, 7]

instance p4_prime (i : Fin 4) : Fact (p4 i).Prime := by
  fin_cases i <;> exact ⟨by decide⟩

noncomputable def sampleSpace (M n : ℕ) : Finset (Fin n → Fin (M + 1)) :=
  𝒣.filter fun a => (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0

lemma monicPoly_coeff_zero {M n : ℕ} (hn : 1 ≤ n) (a : Fin n → Fin (M + 1)) :
    (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 = ((a ⟨0, hn⟩ : ℕ) : ℤ) := by
  unfold Green93.monicPoly
  rw [coeff_add, coeff_X_pow, if_neg (Nat.ne_of_lt hn), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [𝒻 ⟨0, hn⟩]
  · simp
  · intro b _ hb
    have : (0 : ℕ) ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (𝒤 _) h

lemma card_sampleSpace {M n : ℕ} (hn : 1 ≤ n) :
    (sampleSpace M n).card = M * (M + 1) ^ (n - 1) := by
  have h1 : sampleSpace M n =
      𝒣.filter (fun a : Fin n → Fin (M + 1) => (a ⟨0, hn⟩ : ℕ) ≠ 0) := by
    ext a
    simp [sampleSpace, monicPoly_coeff_zero hn]
  rw [h1]
  have hpi : (𝒣.filter (fun a : Fin n → Fin (M + 1) => (a ⟨0, hn⟩ : ℕ) ≠ 0)) = 𝒾 (fun j : Fin n =>
        if j = ⟨0, hn⟩ then 𝒣.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0)
        else 𝒣) := by
    ext a
    simp only [𝒝, 𝒤, true_and, 𝒯]
    constructor
    · intro ha j
      split_ifs with hj
      · subst hj; exact 𝒝.mpr ⟨𝒤 _, ha⟩
      · exact 𝒤 _
    · intro h
      have h0 := h ⟨0, hn⟩
      rw [if_pos rfl] at h0
      exact (𝒝.mp h0).2
  rw [hpi, 𝓿]
  have hrewrite : (∏ j : Fin n,
      (if j = ⟨0, hn⟩ then 𝒣.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0) else 𝒣).card) =
      ∏ j : Fin n,
        if j = ⟨0, hn⟩ then (𝒣.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0)).card
        else (𝒣 : Finset (Fin (M + 1))).card := by
    apply 𝒶 rfl; intro j _; split_ifs <;> rfl
  rw [hrewrite, 𝔶, 𝓳, 𝓳]
  have hcard_eq : (𝒣.filter (fun x : Fin n => x = ⟨0, hn⟩)).card = 1 := by
    have : 𝒣.filter (fun x : Fin n => x = ⟨0, hn⟩) = {⟨0, hn⟩} := by ext x; simp only [𝒝, 𝒤, true_and, ę]
    rw [this]; simp
  rw [hcard_eq, pow_one, 𝓫, 𝓩]
  have hcard0 : (𝒣.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0)).card = M := by
    have : (𝒣.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0)) =
        𝒣.erase (0 : Fin (M + 1)) := by
      ext x; simp only [𝒝, 𝒤, true_and, 𝕏, and_true, ne_eq, Fin.ext_iff, Fin.val_zero]
    rw [this, 𝓬 (𝒤 _), 𝓫, 𝓩]
    omega
  have hcard1 : (𝒣.filter (fun x : Fin n => x ≠ ⟨0, hn⟩)).card = n - 1 := by
    have : (𝒣.filter (fun x : Fin n => x ≠ ⟨0, hn⟩)) =
        𝒣.erase ⟨0, hn⟩ := by
      ext x; simp
    rw [this, 𝓬 (𝒤 _), 𝓫, 𝓩]
  rw [hcard0, hcard1]

noncomputable def prob (M n : ℕ) (P : (Fin n → Fin (M + 1)) → Prop) : ℝ :=
  (((sampleSpace M n).filter P).card : ℝ) / ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ)

lemma prob_nonneg (M n : ℕ) (P : (Fin n → Fin (M + 1)) → Prop) : 0 ≤ prob M n P := by
  unfold prob; positivity

lemma prob_le_one {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (P : (Fin n → Fin (M + 1)) → Prop) :
    prob M n P ≤ 1 := by
  unfold prob
  have hpos : (0 : ℝ) < (M * (M + 1) ^ (n - 1) : ℕ) := by positivity
  rw [div_le_one hpos]
  rw [← card_sampleSpace hn]
  exact_mod_cast ĩ _ _

lemma prob_mono (M n : ℕ) {P Q : (Fin n → Fin (M + 1)) → Prop}
    (h : ∀ a ∈ sampleSpace M n, P a → Q a) : prob M n P ≤ prob M n Q := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (𝓔 _)
  exact_mod_cast 𝓥 (fun a ha =>
    𝒝.mpr ⟨(𝒝.mp ha).1, h a (𝒝.mp ha).1 (𝒝.mp ha).2⟩)

lemma prob_union_le (M n : ℕ) (P Q : (Fin n → Fin (M + 1)) → Prop) :
    prob M n (fun a => P a ∨ Q a) ≤ prob M n P + prob M n Q := by
  unfold prob
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (𝓔 _)
  rw [← 𝔾]
  apply (𝕷 (α := ℝ)).mpr
  refine (𝓥 ?_).trans (𝕬 _ _)
  intro a ha
  simp only [𝒝, 𝔱] at ha ⊢
  rcases ha.2 with hp | hq
  · left; exact ⟨ha.1, hp⟩
  · right; exact ⟨ha.1, hq⟩

lemma prob_bUnion_le {ι : Type*} (M n : ℕ) (s : Finset ι)
    (P : ι → (Fin n → Fin (M + 1)) → Prop) :
    prob M n (fun a => ∃ i ∈ s, P i a) ≤ ∑ i ∈ s, prob M n (P i) := by
  unfold prob
  rw [← 𝔪]
  apply div_le_div_of_nonneg_right _ (𝓔 _)
  rw [← 𝖊]
  apply (𝕷 (α := ℝ)).mpr
  refine (𝓥 ?_).trans ī
  intro a ha
  simp only [𝒝, 𝔏] at ha ⊢
  rcases ha.2 with ⟨i, hi, hP⟩
  exact ⟨i, hi, ha.1, hP⟩

noncomputable def A_mod (p : ℕ) {M n : ℕ} (a : Fin n → Fin (M + 1)) : (ZMod p)[X] :=
  (Green93.monicPoly fun j => (a j : ℕ)).map (𝔁 (ZMod p))

lemma monicPoly_monic {M n : ℕ} (a : Fin n → Fin (M + 1)) :
    (Green93.monicPoly fun j => (a j : ℕ)).Monic := by
  unfold Green93.monicPoly
  have hdeg : (∑ j : Fin n, C ((a j : ℕ) : ℤ) * X ^ (j : ℕ)).degree < (X ^ n : ℤ[X]).degree := by
    rw [𝔍]
    apply lt_of_le_of_lt (𝕕 _ _)
    exact (𝕹 (WithBot.bot_lt_coe n)).mpr fun j _ =>
      calc (C ((a j : ℕ) : ℤ) * X ^ (j : ℕ)).degree
          ≤ (C ((a j : ℕ) : ℤ)).degree + (X ^ (j : ℕ)).degree := 𝕖 _ _
        _ ≤ 0 + (j : ℕ) := by
            gcongr
            · exact 𝕛
            · rw [𝔍]
        _ = (j : ℕ) := zero_add _
        _ < n := WithBot.coe_lt_coe.mpr j.isLt
  exact (monic_X_pow n).add_of_left hdeg

lemma A_mod_monic (p : ℕ) [Fact p.Prime] {M n : ℕ} (a : Fin n → Fin (M + 1)) :
    (A_mod p a).Monic :=
  (monicPoly_monic a).map (𝔁 (ZMod p))

lemma A_mod_coeff_lt (p : ℕ) {M n : ℕ} (a : Fin n → Fin (M + 1)) {k : ℕ} (hk : k < n) :
    (A_mod p a).coeff k = ((a ⟨k, hk⟩ : ℕ) : ZMod p) := by
  unfold A_mod Green93.monicPoly
  rw [𝖒, coeff_add, coeff_X_pow, if_neg (ne_of_lt hk), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [𝒻 ⟨k, hk⟩]
  · simp
  · intro b _ hb
    have : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (𝒤 _) h

lemma A_mod_natDegree (p : ℕ) [Fact p.Prime] {M n : ℕ} (a : Fin n → Fin (M + 1)) :
    (A_mod p a).natDegree = n := by
  rw [A_mod, (monicPoly_monic a).natDegree_map]
  unfold Green93.monicPoly
  have hdeg : (∑ j : Fin n, C ((a j : ℕ) : ℤ) * X ^ (j : ℕ)).degree < (X ^ n : ℤ[X]).degree := by
    rw [𝔍]
    apply lt_of_le_of_lt (𝕕 _ _)
    exact (𝕹 (WithBot.bot_lt_coe n)).mpr fun j _ =>
      calc (C ((a j : ℕ) : ℤ) * X ^ (j : ℕ)).degree
          ≤ (C ((a j : ℕ) : ℤ)).degree + (X ^ (j : ℕ)).degree := 𝕖 _ _
        _ ≤ 0 + (j : ℕ) := by
            gcongr
            · exact 𝕛
            · rw [𝔍]
        _ = (j : ℕ) := zero_add _
        _ < n := WithBot.coe_lt_coe.mpr j.isLt
  rw [𝖐 hdeg, 𝔢]

/-- `P(X^ν ∣ A_p) ≤ (2/3)^(ν - 1)` for `p ≥ 2`, `M ≥ 1`, `ν ≥ 1`. -/
lemma prob_X_pow_dvd_le {M n p ν : ℕ} [Fact p.Prime] (hM : 1 ≤ M) (hn : 1 ≤ n) (hν : 1 ≤ ν) :
    prob M n (fun a => (X : (ZMod p)[X]) ^ ν ∣ A_mod p a) ≤ (2 / 3 : ℝ) ^ (ν - 1) := by
  by_cases hνn : n < ν
  · have hemp : (sampleSpace M n).filter (fun a => (X : (ZMod p)[X]) ^ ν ∣ A_mod p a) = ∅ := by
      rw [𝔇]
      intro a _ hdvd
      have hle := 𝒹 hdvd (A_mod_monic p a).ne_zero
      rw [𝔢, A_mod_natDegree] at hle
      omega
    unfold prob
    rw [hemp, Ī, 𝔡, zero_div]
    positivity
  · have hνn' : ν ≤ n := not_lt.mp hνn
    have hdiv_iff : ∀ a : Fin n → Fin (M + 1),
        ((X : (ZMod p)[X]) ^ ν ∣ A_mod p a) ↔ ∀ j : Fin n, (j : ℕ) < ν → p ∣ (a j : ℕ) := by
      intro a
      rw [𝖓]
      constructor
      · intro h j hj
        have h0 := h (j : ℕ) hj
        rw [A_mod_coeff_lt p a j.isLt] at h0
        exact (𝕢 (a j : ℕ) p).mp h0
      · intro h k hk
        have hkn : k < n := lt_of_lt_of_le hk hνn'
        rw [A_mod_coeff_lt p a hkn]
        exact (𝕢 _ p).mpr (h ⟨k, hkn⟩ hk)
    have hfilt : (sampleSpace M n).filter (fun a => (X : (ZMod p)[X]) ^ ν ∣ A_mod p a) = 𝒾 (fun j : Fin n =>
          if (j : ℕ) = 0 then 𝒣.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0 ∧ p ∣ (x : ℕ))
          else if (j : ℕ) < ν then 𝒣.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))
          else 𝒣) := by
      ext a
      simp only [𝒝, sampleSpace, 𝒤, true_and,
        monicPoly_coeff_zero hn, hdiv_iff, 𝒯]
      constructor
      · rintro ⟨ha0, hdiv⟩ j
        have ha0' : (a ⟨0, hn⟩ : ℕ) ≠ 0 := by exact_mod_cast ha0
        split_ifs with hj0 hjν
        · have hj' : j = ⟨0, hn⟩ := Fin.ext hj0
          subst hj'
          exact 𝒝.mpr ⟨𝒤 _, ha0', hdiv ⟨0, hn⟩ (by omega)⟩
        · exact 𝒝.mpr ⟨𝒤 _, hdiv j hjν⟩
        · exact 𝒤 _
      · intro h
        refine ⟨?_, ?_⟩
        · have h0 := h ⟨0, hn⟩
          rw [if_pos rfl] at h0
          exact_mod_cast (𝒝.mp h0).2.1
        · intro j hj
          have hj_mem := h j
          by_cases hj0 : (j : ℕ) = 0
          · rw [if_pos hj0] at hj_mem
            exact (𝒝.mp hj_mem).2.2
          · rw [if_neg hj0, if_pos hj] at hj_mem
            exact (𝒝.mp hj_mem).2
    have hcard_mult : (𝒣.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).card ≤
        M / p + 1 := by
      have hmap : (𝒣.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).card ≤
          ((𝒱 (M / p + 1)).image (fun k => k * p)).card := by
        have hsub : (𝒣.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).image (fun x : Fin (M + 1) => (x : ℕ)) ⊆
            (𝒱 (M / p + 1)).image (fun k => k * p) := by
          intro y hy
          rcases 𝓈.mp hy with ⟨x, hx, rfl⟩
          rcases (𝒝.mp hx).2 with ⟨k, hk⟩
          refine 𝓈.mpr ⟨k, 𝓇.mpr ?_, by rw [mul_comm]; exact hk.symm⟩
          have hp0 : 0 < p := (Fact.out : p.Prime).pos
          have hxle : (x : ℕ) ≤ M := 𝓚.mp x.isLt
          have hkp : k * p ≤ M := by rw [mul_comm]; linarith
          exact 𝓚.mpr ((Nat.le_div_iff_mul_le hp0).mpr hkp)
        calc (𝒣.filter (fun x           : Fin (M + 1) => p ∣ (x : ℕ))).card
            = ((𝒣.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).image (fun x : Fin (M + 1) => (x : ℕ))).card :=
              (𝔝 _ Fin.val_injective).symm
          _ ≤ ((𝒱 (M / p + 1)).image (fun k => k * p)).card := 𝓥 hsub
      exact hmap.trans (Ĩ.trans (by simp))
    have hratio : ((M / p + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 2 / 3 := by
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hdiv2 : M / p ≤ M / 2 := Nat.div_le_div_left hp2 (by norm_num)
      have h3 : (M / p + 1) * 3 ≤ 2 * (M + 1) := by omega
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast h3
    have hcard0_le : (𝒣.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0 ∧ p ∣ (x : ℕ))).card ≤ M := by
      have hsub : 𝒣.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0 ∧ p ∣ (x : ℕ)) ⊆
          𝒣.erase (0 : Fin (M + 1)) := by
        intro x hx
        simp only [𝒝, 𝕏, 𝒤, and_true] at hx ⊢
        intro h0; exact hx.2.1 (by simp [h0])
      calc _ ≤ (𝒣.erase (0 : Fin (M + 1))).card := 𝓥 hsub
        _ = M := by rw [𝓬 (𝒤 _), 𝓫, 𝓩]; omega
    unfold prob
    rw [hfilt, 𝓿]
    have hden : ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) =
        ∏ j : Fin n, if (j : ℕ) = 0 then (M : ℝ) else ((M + 1 : ℕ) : ℝ) := by
      rw [𝔶]
      have hc0 : (𝒣.filter (fun j : Fin n => (j : ℕ) = 0)).card = 1 := by
        have : 𝒣.filter (fun j : Fin n => (j : ℕ) = 0) = {⟨0, hn⟩} := by
          ext j; simp [Fin.ext_iff]
        rw [this]; simp
      have hc1 : (𝒣.filter (fun j : Fin n => ¬(j : ℕ) = 0)).card = n - 1 := by
        have : 𝒣.filter (fun j : Fin n => ¬(j : ℕ) = 0) = 𝒣.erase ⟨0, hn⟩ := by
          ext j; simp [Fin.ext_iff]
        rw [this, 𝓬 (𝒤 _), 𝓫, 𝓩]
      simp [𝓳, hc0, hc1]
    rw [𝕦, hden, ← 𝓻]
    have hbound : ∏ j : Fin n,
        (((if (j : ℕ) = 0 then 𝒣.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0 ∧ p ∣ (x : ℕ))
          else if (j : ℕ) < ν then 𝒣.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))
          else 𝒣).card : ℝ) /
          (if (j : ℕ) = 0 then (M : ℝ) else ((M + 1 : ℕ) : ℝ))) ≤
        ∏ j : Fin n, if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) < ν then (2 / 3 : ℝ) else 1 := by
      apply 𝓆
      · intro j _; positivity
      · intro j _
        split_ifs with hj0 hjν
        · rw [div_le_one (by positivity)]; exact_mod_cast hcard0_le
        · calc ((𝒣.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).card : ℝ) / ((M + 1 : ℕ) : ℝ)
              ≤ ((M / p + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by gcongr
            _ ≤ 2 / 3 := hratio
        · rw [𝓫, 𝓩, div_self (by positivity)]
    refine hbound.trans (le_of_eq ?_)
    have hcount : (𝒣.filter (fun j : Fin n => (j : ℕ) ≠ 0 ∧ (j : ℕ) < ν)).card = ν - 1 := by
      have himg : 𝒣.filter (fun j : Fin n => (j : ℕ) ≠ 0 ∧ (j : ℕ) < ν) =
          (𝓐 1 ν).attach.image (fun k => ⟨k.1, lt_of_lt_of_le (𝓡.mp k.2).2 hνn'⟩) := by
        ext j
        simp only [𝒝, 𝒤, true_and, 𝓈, Ĝ]
        constructor
        · rintro ⟨h0, hlt⟩
          exact ⟨⟨j.1, 𝓡.mpr ⟨𝒸.mpr h0, hlt⟩⟩, rfl⟩
        · rintro ⟨⟨k, hk⟩, hEq⟩
          have hjk : (j : ℕ) = k := congr_arg Fin.val hEq.symm
          rw [hjk]
          rcases 𝓡.mp hk with ⟨h1, h2⟩
          exact ⟨by omega, h2⟩
      rw [himg, 𝔝]
      · simp
      · intro a b hab
        exact Subtype.ext (congr_arg Fin.val hab)
    calc ∏ j : Fin n, (if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) < ν then (2 / 3 : ℝ) else 1)
        = ∏ j : Fin n, (if (j : ℕ) ≠ 0 ∧ (j : ℕ) < ν then (2 / 3 : ℝ) else 1) := by
          apply 𝒶 rfl
          intro j _; split_ifs <;> simp_all
      _ = (2 / 3 : ℝ) ^ (ν - 1) := by
          rw [𝔶, 𝔚, mul_one, 𝓳, hcount]

/- Section 1.6: Equidistribution Error `Δ_𝒫` and Projections -/

noncomputable def deltaP4Term (M n m : ℕ) (d : Fin 4 → Fin (m + 1))
    (c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)) : ℝ :=
  let D : (i : Fin 4) → (ZMod (p4 i))[X] := fun i => polyOf (p4 i) (d i : ℕ) (c i)
  if ∀ i, (D i).coeff 0 ≠ 0 then
    ⨆ e : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
      |(((𝒣 : Finset (Fin n → Fin (M + 1))).filter fun a =>
          (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∀ i, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (𝔁 (ZMod (p4 i))) -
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
      |(((𝒣 : Finset (Fin n → Fin (M + 1))).filter fun a =>
          (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∀ i, polyOf (p4 i) (d i : ℕ) (c i) ∣
            (Green93.monicPoly fun j => (a j : ℕ)).map (𝔁 (ZMod (p4 i))) -
            ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
          ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
        1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
    let e0 : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i) := fun i _ => ⟨0, (p4_prime i).out.pos⟩
    exact le_trans (abs_nonneg _) (le_ciSup (f := f) (𝖂 f).bddAbove e0)
  · exact le_rfl

/-- For any finite set `S` of 4-tuples of monic polynomials of degree `≤ m` with nonzero constant
term, the sum of `|P(∀ i, D i ∣ A_i) - 1/∏ ‖D i‖|` over `D ∈ S` is bounded by `deltaP4 M n m`. -/
lemma sum_abs_prob_sub_inv_norm_le_deltaP4 (M n m : ℕ)
    (S : Finset ((i : Fin 4) → (ZMod (p4 i))[X]))
    (hS : ∀ D ∈ S, ∀ i, (D i).Monic ∧ (D i).natDegree ≤ m ∧ (D i).coeff 0 ≠ 0) :
    ∑ D ∈ S, |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| ≤
      deltaP4 M n m := by
  let toTuple : ((d : Fin 4 → Fin (m + 1)) × ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i))) →
      ((i : Fin 4) → (ZMod (p4 i))[X]) :=
    fun ⟨d, c⟩ i => polyOf (p4 i) (d i : ℕ) (c i)
  have hinj : 𝓼 toTuple := by
    rintro ⟨d₁, c₁⟩ ⟨d₂, c₂⟩ h
    have hd : d₁ = d₂ := by
      funext i
      have hi := congr_fun h i
      have hdeg := congr_arg 𝓷 hi
      dsimp only [toTuple] at hdeg
      rw [polyOf_natDegree, polyOf_natDegree] at hdeg
      exact Fin.ext hdeg
    subst hd
    congr 1
    funext i
    exact polyOf_injective (congr_fun h i)
  have hsurj : ∀ D ∈ S, ∃ x, toTuple x = D := by
    intro D hD
    let d : Fin 4 → Fin (m + 1) := fun i => ⟨(D i).natDegree, 𝓚.mpr (hS D hD i).2.1⟩
    have hc : ∀ i, ∃ ci : Fin (d i : ℕ) → Fin (p4 i), polyOf (p4 i) (d i : ℕ) ci = D i :=
      fun i => exists_polyOf (D i) (hS D hD i).1 rfl
    choose c hc using hc
    exact ⟨⟨d, c⟩, funext hc⟩
  let T : Finset ((d : Fin 4 → Fin (m + 1)) × ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i))) :=
    𝒣.filter (fun x => toTuple x ∈ S)
  have hbij : ∑ D ∈ S, |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| =
      ∑ x ∈ T, |prob M n (fun a => ∀ i, toTuple x i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toTuple x i)| := by
    symm
    apply 𝕀 (fun x _ => toTuple x)
    · intro x hx; exact (𝒝.mp hx).2
    · intro x₁ _ x₂ _ h; exact hinj h
    · intro D hD
      rcases hsurj D hD with ⟨x, rfl⟩
      exact ⟨x, 𝒝.mpr ⟨𝒤 _, hD⟩, rfl⟩
    · intro _ _; rfl
  rw [hbij]
  have hle_each : ∀ x ∈ T,
      |prob M n (fun a => ∀ i, toTuple x i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toTuple x i)| ≤
        deltaP4Term M n m x.1 x.2 := by
    rintro ⟨d, c⟩ hx
    have hD := hS _ (𝒝.mp hx).2
    unfold deltaP4Term
    dsimp only
    rw [if_pos (fun i => (hD i).2.2)]
    let e0 : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i) := fun i _ => ⟨0, (p4_prime i).out.pos⟩
    have hprob_eq : prob M n (fun a => ∀ i, toTuple ⟨d, c⟩ i ∣ A_mod (p4 i) a) =
        (((𝒣 : Finset (Fin n → Fin (M + 1))).filter fun a =>
            (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
            ∀ i, polyOf (p4 i) (d i : ℕ) (c i) ∣
              (Green93.monicPoly fun j => (a j : ℕ)).map (𝔁 (ZMod (p4 i))) -
              ∑ j : Fin (d i : ℕ), C ((e0 i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
          ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
      unfold prob sampleSpace A_mod
      congr 3
      ext a
      simp only [𝒝, 𝒤, true_and, toTuple, e0]
      simp
    have hnorm_eq : ∏ i, normP (p4 i) (toTuple ⟨d, c⟩ i) = ∏ i, ((p4 i : ℝ) ^ (d i : ℕ)) := by
      apply 𝒶 rfl
      intro i _
      dsimp only [toTuple]
      rw [normP, polyOf_natDegree]
    rw [hprob_eq, hnorm_eq]
    let f : ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)) → ℝ := fun e =>
      |(((𝒣 : Finset (Fin n → Fin (M + 1))).filter fun a =>
          (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∀ i, polyOf (p4 i) (d i : ℕ) (c i) ∣
            (Green93.monicPoly fun j => (a j : ℕ)).map (𝔁 (ZMod (p4 i))) -
            ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
          ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
        1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
    exact le_ciSup (f := f) (𝖂 f).bddAbove e0
  calc ∑ x ∈ T, |prob M n (fun a => ∀ i, toTuple x i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toTuple x i)|
      ≤ ∑ x ∈ T, deltaP4Term M n m x.1 x.2 := 𝒢 hle_each
    _ ≤ ∑ x : (d : Fin 4 → Fin (m + 1)) × ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)),
          deltaP4Term M n m x.1 x.2 := 𝒩 (𝕵 _) (fun x _ _ => deltaP4Term_nonneg M n m x.1 x.2)
    _ = deltaP4 M n m := by
        rw [Ā, deltaP4]

/-- Single-prime projection of `Δ_𝒫`: summing over monic `D ∈ (ZMod (p4 i))[X]` of degree `≤ m`
with `coeff 0 ≠ 0`. -/
lemma sum_abs_prob_sub_inv_norm_single_le_deltaP4 (M n m : ℕ) (i₀ : Fin 4)
    (S : Finset (ZMod (p4 i₀))[X])
    (hS : ∀ D ∈ S, D.Monic ∧ D.natDegree ≤ m ∧ D.coeff 0 ≠ 0) :
    ∑ D ∈ S, |prob M n (fun a => D ∣ A_mod (p4 i₀) a) - 1 / normP (p4 i₀) D| ≤ deltaP4 M n m := by
  let embed : (ZMod (p4 i₀))[X] → ((i : Fin 4) → (ZMod (p4 i))[X]) :=
    fun D i => if h : i = i₀ then h ▸ D else 1
  have hinj : 𝓼 embed := by
    intro D₁ D₂ h
    have hi := congr_fun h i₀
    simpa [embed] using hi
  have hS' : ∀ E ∈ S.image embed, ∀ i, (E i).Monic ∧ (E i).natDegree ≤ m ∧ (E i).coeff 0 ≠ 0 := by
    intro E hE i
    rcases 𝓈.mp hE with ⟨D, hD, rfl⟩
    dsimp only [embed]
    split_ifs with h
    · subst h; exact hS D hD
    · exact ⟨monic_one, by simp, by simp⟩
  have hbound := sum_abs_prob_sub_inv_norm_le_deltaP4 M n m (S.image embed) hS'
  rw [𝔜 (fun x _ y _ h => hinj h)] at hbound
  refine le_trans (le_of_eq ?_) hbound
  apply 𝒠 rfl
  intro D _
  have h1 : prob M n (fun a => D ∣ A_mod (p4 i₀) a) =
      prob M n (fun a => ∀ i, embed D i ∣ A_mod (p4 i) a) := by
    unfold prob
    congr 3
    ext a
    simp only [𝒝]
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
    rw [Ĕ i₀]
    · simp [embed]
    · intro i _ hne
      simp [embed, hne, normP_one]
    · intro h; exact absurd (𝒤 _) h
  rw [h1, h2]

lemma deltaP4_mono (M n : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    deltaP4 M n m₁ ≤ deltaP4 M n m₂ := by
  unfold deltaP4
  let emb : (Fin 4 → Fin (m₁ + 1)) → (Fin 4 → Fin (m₂ + 1)) :=
    fun d i => ⟨(d i : ℕ), lt_of_lt_of_le (d i).isLt (𝕸 hm 1)⟩
  have hinj : 𝓼 emb := by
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
      ∑ d ∈ 𝒣.image emb,
        ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i), deltaP4Term M n m₂ d c := by
    rw [𝔜 (fun x _ y _ h => hinj h)]
    exact 𝒠 rfl (fun d _ => hterm_eq d)
  rw [h1]
  exact 𝒩 (𝕵 _)
    (fun d _ _ => 𝒺 (fun c _ => deltaP4Term_nonneg M n m₂ d c))



/-
# Section 2: Finite Bonferroni Inequality, Brun's Pure Sieve (Lemma 8.2), and Lemma 8.3
-/



/- Section 2.1: Combinatorial Bonferroni & Abstract Brun's Pure Sieve -/

lemma alt_sum_choose {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∑ j ∈ 𝒱 (k + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) =
      (-1 : ℝ) ^ k * ((m - 1).choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [𝕧, ih]
    have hpascal : (m.choose (k + 1) : ℝ) = ((m - 1).choose k : ℝ) + ((m - 1).choose (k + 1) : ℝ) := by
      have hm' : m = (m - 1) + 1 := (𝕾 hm).symm
      conv_lhs => rw [hm']
      exact_mod_cast Nat.choose_succ_succ (m - 1) k
    rw [hpascal]
    ring

lemma sum_powerset_filter_le {α : Type*} (T : Finset α) (k : ℕ) :
    ∑ S ∈ T.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card =
      ∑ j ∈ 𝒱 (k + 1), (-1 : ℝ) ^ j * (T.card.choose j : ℝ) := by
  have hpart : T.powerset.filter (fun S => S.card ≤ k) =
      (𝒱 (k + 1)).biUnion (fun j => T.powersetCard j) := by
    ext S
    simp only [𝒝, 𝒡, 𝔏, 𝓇, 𝓄]
    constructor
    · rintro ⟨hsub, hle⟩; exact ⟨S.card, 𝓚.mpr hle, hsub, rfl⟩
    · rintro ⟨j, hj, hsub, rfl⟩; exact ⟨hsub, 𝓚.mp hj⟩
  rw [hpart, 𝓽]
  · apply 𝒠 rfl
    intro j _
    calc ∑ S ∈ T.powersetCard j, (-1 : ℝ) ^ S.card
        = ∑ _S ∈ T.powersetCard j, (-1 : ℝ) ^ j := 𝒠 rfl (fun S hS => by rw [(𝓄.mp hS).2])
      _ = ((T.powersetCard j).card : ℝ) * (-1 : ℝ) ^ j := by simp
      _ = (-1 : ℝ) ^ j * (T.card.choose j : ℝ) := by rw [ħ, mul_comm]
  · intro j₁ _ j₂ _ hne
    change Disjoint (T.powersetCard j₁) (T.powersetCard j₂)
    rw [𝓒]
    intro S h1 h2
    exact hne ((𝓄.mp h1).2.symm.trans (𝓄.mp h2).2)

lemma bonferroni_upper {α : Type*} [DecidableEq α] (T : Finset α) (v : ℕ) :
    (if T = ∅ then (1 : ℝ) else 0) ≤
      ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card := by
  by_cases hT : T = ∅
  · subst hT; simp [𝕡]
  · rw [if_neg hT, sum_powerset_filter_le, alt_sum_choose (𝕔.mpr (𝕗.mpr hT))]
    have h1 : (-1 : ℝ) ^ (2 * v) = 1 := by rw [pow_mul]; norm_num
    rw [h1, one_mul]
    exact 𝓔 _

lemma bonferroni_lower {α : Type*} [DecidableEq α] (T : Finset α) (v : ℕ) :
    ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * v + 1), (-1 : ℝ) ^ S.card ≤
      (if T = ∅ then (1 : ℝ) else 0) := by
  by_cases hT : T = ∅
  · subst hT; simp [𝕡]
  · rw [if_neg hT, sum_powerset_filter_le, alt_sum_choose (𝕔.mpr (𝕗.mpr hT))]
    have h1 : (-1 : ℝ) ^ (2 * v + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [h1, neg_one_mul]
    linarith [𝓔 (α := ℝ) ((T.card - 1).choose (2 * v + 1))]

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
        rw [𝓀, nsmul_eq_mul, (𝓄.mp hS).2]
      rw [hlhs]
      have hrewrite : ∑ S ∈ I.powersetCard (k + 1), ∑ a ∈ S, ∏ i ∈ S, x i =
          ∑ S ∈ I.powersetCard (k + 1), ∑ a ∈ S, (∏ i ∈ S.erase a, x i) * x a := by
        apply 𝒠 rfl; intro S _
        apply 𝒠 rfl; intro a ha
        rw [ē S x ha]
      rw [hrewrite, 𝕙]
      have hrhs : ∑ S' ∈ I.powersetCard k, (∏ i ∈ S', x i) * ∑ a ∈ I, x a =
          ∑ S' ∈ I.powersetCard k, ∑ a ∈ I, (∏ i ∈ S', x i) * x a := by
        apply 𝒠 rfl; intro S' _; rw [𝒪]
      rw [hrhs]
      have hlhs_sig : ∑ S ∈ I.powersetCard (k + 1), ∑ a ∈ S, (∏ i ∈ S.erase a, x i) * x a =
          ∑ p ∈ (I.powersetCard (k + 1)).sigma (fun S => S), (∏ i ∈ p.1.erase p.2, x i) * x p.2 := 𝕺 (I.powersetCard (k + 1)) (fun S => S) (fun S a => (∏ i ∈ S.erase a, x i) * x a)
      have hrhs_sig : ∑ S' ∈ I.powersetCard k, ∑ a ∈ I, (∏ i ∈ S', x i) * x a =
          ∑ q ∈ (I.powersetCard k).sigma (fun _ => I), (∏ i ∈ q.1, x i) * x q.2 := 𝕺 (I.powersetCard k) (fun _ => I) (fun S' a => (∏ i ∈ S', x i) * x a)
      rw [hlhs_sig, hrhs_sig]
      let f : ((S : Finset α) × α) → ((S' : Finset α) × α) := fun p => ⟨p.1.erase p.2, p.2⟩
      have hinj : ∀ p₁ ∈ (I.powersetCard (k + 1)).sigma (fun S => S),
          ∀ p₂ ∈ (I.powersetCard (k + 1)).sigma (fun S => S), f p₁ = f p₂ → p₁ = p₂ := by
        rintro ⟨S₁, a₁⟩ h1 ⟨S₂, a₂⟩ h2 hEq
        simp only [𝓪] at h1 h2
        have ha : a₁ = a₂ := congr_arg Sigma.snd hEq
        subst ha
        have hS : S₁.erase a₁ = S₂.erase a₁ := congr_arg Sigma.fst hEq
        have hS' : S₁ = S₂ := by
          rw [← 𝕳 h1.2, ← 𝕳 h2.2, hS]
        subst hS'; rfl
      have hmaps : ∀ p ∈ (I.powersetCard (k + 1)).sigma (fun S => S),
          f p ∈ (I.powersetCard k).sigma (fun _ => I) := by
        rintro ⟨S, a⟩ hp
        simp only [𝓪, 𝓄] at hp ⊢
        refine ⟨⟨𝖌 (𝕴 a S) hp.1.1, ?_⟩, hp.1.1 hp.2⟩
        rw [𝓬 hp.2, hp.1.2]; omega
      calc ∑ p ∈ (I.powersetCard (k + 1)).sigma (fun S => S), (∏ i ∈ p.1.erase p.2, x i) * x p.2
          = ∑ q ∈ ((I.powersetCard (k + 1)).sigma (fun S => S)).image f,
              (∏ i ∈ q.1, x i) * x q.2 := by
            rw [𝔜 hinj]
        _ ≤ ∑ q ∈ (I.powersetCard k).sigma (fun _ => I), (∏ i ∈ q.1, x i) * x q.2 := by
            apply 𝒩
            · intro q hq
              rcases 𝓈.mp hq with ⟨p, hp, rfl⟩
              exact hmaps p hp
            · rintro ⟨S', a⟩ hq _
              simp only [𝓪, 𝓄] at hq
              exact mul_nonneg (𝓙 (fun i hi => hx i (hq.1.1 hi))) (hx a hq.2)
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    rw [hfac, le_div_iff₀ (by positivity)]
    calc (∑ S ∈ I.powersetCard (k + 1), ∏ i ∈ S, x i) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
        = (((k + 1 : ℕ) : ℝ) * ∑ S ∈ I.powersetCard (k + 1), ∏ i ∈ S, x i) * (k.factorial : ℝ) := by ring
      _ ≤ ((∑ S ∈ I.powersetCard k, ∏ i ∈ S, x i) * (∑ i ∈ I, x i)) * (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ ≤ (((∑ i ∈ I, x i) ^ k / (k.factorial : ℝ)) * (∑ i ∈ I, x i)) * (k.factorial : ℝ) := by
          have hsum_nn : 0 ≤ ∑ i ∈ I, x i := 𝒺 hx
          have := mul_le_mul_of_nonneg_right ih hsum_nn
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (∑ i ∈ I, x i) ^ (k + 1) := by
          have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
          rw [pow_succ]; field_simp

lemma pow_div_factorial_le_exp_div (k : ℕ) :
    ((k : ℝ) / 𝒞 1) ^ k ≤ (k.factorial : ℝ) := by
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ 𝒞 (k : ℝ) := by
    have hsum := Ĳ (𝓔 k) (k + 1)
    have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ 𝒱 (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) := č (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (𝓇.mpr (Nat.lt_succ_self k))
    exact hterm.trans hsum
  rw [div_pow, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hexp
  have he : 𝒞 1 ^ k = 𝒞 (k : ℝ) := by
    rw [← 𝒦, mul_one]
  rw [he, mul_comm]
  exact hexp

lemma rpow_exp_div_four_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (𝒞 1 / 4) ^ (4 * x) ≤ 1 - x := by
  have he_lt : 𝒞 1 < 2.72 := lt_trans 𝓌 (by norm_num)
  have hbase_pos : 0 < 𝒞 1 / 4 := by positivity
  have hsq : (𝒞 1 / 4) ^ 2 ≤ 1 / 2 := by nlinarith [𝒭 1]
  have hrew : (𝒞 1 / 4) ^ (4 * x) = ((𝒞 1 / 4) ^ 2) ^ (2 * x) := by
    rw [← 𝓗, ← 𝓢 hbase_pos.le]; congr 1; push_cast; ring
  rw [hrew]
  have h1 : ((𝒞 1 / 4) ^ 2) ^ (2 * x) ≤ (1 / 2 : ℝ) ^ (2 * x) := 𝓧 (by positivity) hsq (by linarith)
  have h2 : (1 / 2 : ℝ) ^ (2 * x) ≤ 1 - x := by
    have hconv_exp := convexOn_exp.2 (𝕑 (0 : ℝ)) (𝕑 (𝒜 (1 / 2)))
      (show 0 ≤ 1 - 2 * x by linarith) (show 0 ≤ 2 * x by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, 𝖅, mul_one, 𝓂 (by norm_num : (0 : ℝ) < 1 / 2)] at hconv_exp
    have hr : (1 / 2 : ℝ) ^ (2 * x) = 𝒞 (2 * x * 𝒜 (1 / 2)) := by
      rw [𝔉 (by norm_num), mul_comm]
    rw [hr]
    linarith
  exact h1.trans h2

/-- Abstract Brun's pure sieve main-term bounds:
if `0 ≤ x i ≤ 1/2` and `4 * ∑ i ∈ I, x i ≤ 2*v + 1`, then
`0 ≤ ∑_{|S| ≤ 2v} (-1)^|S| ∏_{i ∈ S} x_i ≤ 2 ∏_{i ∈ I} (1 - x_i)`. -/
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
    · exact 𝓙 (fun i hi => hx0 i (𝒡.mp hT hi))
    · exact 𝓙 (fun i hi => by linarith [hx1 i (𝓍.mp hi).1])
  -- Key expectation identity: for any S ⊆ I, ∑_{T ⊆ I, S ⊆ T} w(T) = ∏_{i ∈ S} x_i
  have hexp_subset : ∀ S ∈ I.powerset,
      ∑ T ∈ I.powerset.filter (fun T => S ⊆ T), w T = ∏ i ∈ S, x i := by
    intro S hS
    have hSI : S ⊆ I := 𝒡.mp hS
    have hbij : ∑ T ∈ I.powerset.filter (fun T => S ⊆ T), w T =
        ∑ U ∈ (I \ S).powerset, (∏ i ∈ S, x i) * ((∏ i ∈ U, x i) * (∏ i ∈ (I \ S) \ U, (1 - x i))) := by
      symm
      apply 𝕀 (fun U _ => S ∪ U)
      · intro U hU
        rw [𝒝, 𝒡]
        exact ⟨Ă hSI ((𝒡.mp hU).trans ď), 𝔯⟩
      · intro U₁ hU₁ U₂ hU₂ hEq
        have hd1 : Disjoint S U₁ := 𝔸.mono_right (𝒡.mp hU₁)
        have hd2 : Disjoint S U₂ := 𝔸.mono_right (𝒡.mp hU₂)
        ext a
        have hmem := Ğ.mp hEq a
        simp only [𝔱] at hmem
        constructor
        · intro ha
          have haS : a ∉ S := fun h => 𝓒.mp hd1 h ha
          exact (hmem.mp (Or.inr ha)).resolve_left haS
        · intro ha
          have haS : a ∉ S := fun h => 𝓒.mp hd2 h ha
          exact (hmem.mpr (Or.inr ha)).resolve_left haS
      · intro T hT
        rw [𝒝, 𝒡] at hT
        refine ⟨T \ S, 𝒡.mpr (Ď hT.1 le_rfl), ?_⟩
        exact ă hT.2
      · intro U hU
        have hUI : U ⊆ I \ S := 𝒡.mp hU
        have hdisj : Disjoint S U := 𝔸.mono_right hUI
        have hsdiff : I \ (S ∪ U) = (I \ S) \ U := by
          ext a; simp only [𝓍, 𝔱]; tauto
        dsimp only [w]
        rw [Đ hdisj, hsdiff, mul_assoc]
    rw [hbij, ← 𝒪]
    have hprod_one : ∑ U ∈ (I \ S).powerset, (∏ i ∈ U, x i) * (∏ i ∈ (I \ S) \ U, (1 - x i)) = 1 := by
      have := ĕ (fun i => x i) (fun i => 1 - x i) (I \ S)
      simp only [add_sub_cancel, 𝔚] at this
      exact this.symm
    rw [hprod_one, mul_one]
  -- Swap sum identity: for any k, ∑_{|S| ≤ k} (-1)^|S| ∏_{i ∈ S} x_i = ∑_{T ⊆ I} w(T) * ∑_{S ⊆ T, |S| ≤ k} (-1)^|S|
  have hswap : ∀ k : ℕ,
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i =
      ∑ T ∈ I.powerset, w T * ∑ S ∈ T.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card := by
    intro k
    calc ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i
        = ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k),
            ∑ T ∈ I.powerset.filter (fun T => S ⊆ T), w T * (-1 : ℝ) ^ S.card := by
          apply 𝒠 rfl
          intro S hS
          rw [← 𝕙, hexp_subset S (𝒝.mp hS).1, mul_comm]
      _ = ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k),
            ∑ T ∈ I.powerset, if S ⊆ T then w T * (-1 : ℝ) ^ S.card else 0 := by
          apply 𝒠 rfl
          intro S _; rw [𝔕]
      _ = ∑ T ∈ I.powerset, ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k),
            if S ⊆ T then w T * (-1 : ℝ) ^ S.card else 0 := 𝔵
      _ = ∑ T ∈ I.powerset, w T * ∑ S ∈ T.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card := by
          apply 𝒠 rfl
          intro T hT
          rw [𝒪, ← 𝔕]
          apply 𝒠 _ (fun _ _ => rfl)
          ext S
          simp only [𝒝, 𝒡]
          constructor
          · rintro ⟨⟨_, hcard⟩, hST⟩; exact ⟨hST, hcard⟩
          · rintro ⟨hST, hcard⟩; exact ⟨⟨hST.trans (𝒡.mp hT), hcard⟩, hST⟩
  have hprod_eq : ∑ T ∈ I.powerset, w T * (if T = ∅ then (1 : ℝ) else 0) = ∏ i ∈ I, (1 - x i) := by
    rw [𝒻 ∅]
    · simp [w]
    · intro T _ hne; simp [hne]
    · intro h; exact absurd (ġ I) h
  -- Lower bound: ≥ ∏ (1 - x_i) ≥ 0
  have hge_prod : ∏ i ∈ I, (1 - x i) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i := by
    rw [← hprod_eq, hswap (2 * v)]
    exact 𝒢 (fun T hT => mul_le_mul_of_nonneg_left (bonferroni_upper T v) (hw_nn T hT))
  have hle_prod_odd :
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v + 1), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i ≤
      ∏ i ∈ I, (1 - x i) := by
    rw [← hprod_eq, hswap (2 * v + 1)]
    exact 𝒢 (fun T hT => mul_le_mul_of_nonneg_left (bonferroni_lower T v) (hw_nn T hT))
  -- Difference between 2v and 2v+1 is ∑_{|S| = 2v+1} ∏ x_i
  have hdiff :
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i -
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v + 1), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i =
      ∑ S ∈ I.powersetCard (2 * v + 1), ∏ i ∈ S, x i := by
    have hsplit : I.powerset.filter (fun S => S.card ≤ 2 * v + 1) =
        I.powerset.filter (fun S => S.card ≤ 2 * v) ∪ I.powersetCard (2 * v + 1) := by
      ext S
      simp only [𝒝, 𝒡, 𝔱, 𝓄]
      constructor
      · rintro ⟨hSI, hle⟩
        by_cases h2v : S.card ≤ 2 * v
        · exact Or.inl ⟨hSI, h2v⟩
        · exact Or.inr ⟨hSI, by omega⟩
      · rintro (⟨hSI, hle⟩ | ⟨hSI, heq⟩)
        · exact ⟨hSI, by omega⟩
        · exact ⟨hSI, by omega⟩
    have hdisj : Disjoint (I.powerset.filter (fun S => S.card ≤ 2 * v)) (I.powersetCard (2 * v + 1)) := by
      rw [𝓒]
      intro S h1 h2
      have := (𝒝.mp h1).2
      have := (𝓄.mp h2).2
      omega
    rw [hsplit, ą hdisj]
    have hodd : ∑ S ∈ I.powersetCard (2 * v + 1), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i =
        -(∑ S ∈ I.powersetCard (2 * v + 1), ∏ i ∈ S, x i) := by
      rw [← 𝕣]
      apply 𝒠 rfl
      intro S hS
      rw [(𝓄.mp hS).2, pow_succ, pow_mul]
      norm_num
    rw [hodd]; ring
  -- Bound the (2v+1) term by ∏ (1 - x_i)
  have hrem : ∑ S ∈ I.powersetCard (2 * v + 1), ∏ i ∈ S, x i ≤ ∏ i ∈ I, (1 - x i) := by
    set k := 2 * v + 1
    have hk_pos : (0 : ℝ) < k := by positivity
    have hS_nn : 0 ≤ ∑ i ∈ I, x i := 𝒺 hx0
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
            nlinarith [𝒭 1]
    have h3 : (𝒞 1 / 4) ^ k ≤ ∏ i ∈ I, (1 - x i) := by
      have hbase_le : 𝒞 1 / 4 ≤ 1 := by
        linarith [𝓌]
      have hbase_pos : 0 < 𝒞 1 / 4 := by positivity
      calc (𝒞 1 / 4) ^ k
          = (𝒞 1 / 4) ^ (k        : ℝ) := (𝓗 _ k).symm
        _ ≤ (𝒞 1 / 4) ^ (4 * ∑ i ∈ I, x i) := ĵ hbase_pos hbase_le (by exact_mod_cast hv)
        _ = (𝒞 1 / 4) ^ (∑ i ∈ I, 4 * x i) := by rw [𝒪]
        _ = ∏ i ∈ I, (𝒞 1 / 4) ^ (4 * x i) := ĳ hbase_pos _ _
        _ ≤ ∏ i ∈ I, (1 - x i) := 𝓆 (fun i _ => 𝒲 hbase_pos.le _)
              (fun i hi => rpow_exp_div_four_le_one_sub (hx0 i hi) (hx1 i hi))
    exact h1.trans (h2.trans h3)
  refine ⟨le_trans (𝓙 (fun i hi => by linarith [hx1 i hi])) hge_prod, ?_⟩
  linarith

/- Section 2.2: Polynomial Brun's Pure Sieve (Lemma 8.2) -/

/-- Helper: for a set `S` of distinct monic irreducibles, `∏ f ∈ S, f` divides `Q` iff every `f ∈ S`
divides `Q`. -/
lemma prod_irred_dvd_iff {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)[X]}
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f) {Q : (ZMod p)[X]} :
    (∏ f ∈ S, f) ∣ Q ↔ ∀ f ∈ S, f ∣ Q := by
  constructor
  · intro h f hf
    exact (𝔴 _ hf).trans h
  · intro h
    apply 𝕜 _ h
    intro f hf g hg hne
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hS f hf).2).coprime_iff_not_dvd.mpr fun hdvd =>
      hne (𝔈 (hS f hf).1 (hS g hg).1
        (((hS g hg).2.dvd_iff.mp hdvd).resolve_left (hS f hf).2.not_isUnit).symm)

/-- Lemma 8.2 (single-prime version) for `prob M n`. -/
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
  -- Pointwise Bonferroni for each a ∈ sampleSpace M n
  have hpt : ∀ a ∈ sampleSpace M n,
      (if B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a) then (1 : ℝ) else 0) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) := by
    intro a _
    by_cases hBA : B ∣ A_mod p a
    · rcases hBA with ⟨Q, hQ⟩
      let T := I.filter (fun f => f ∣ Q)
      have hiff_empty : (B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a)) ↔ T = ∅ := by
        simp only [T, 𝔇, hQ, mul_dvd_mul_iff_left hB.ne_zero, dvd_mul_right, true_and]
      have hiff_S : ∀ S ∈ I.powerset, (B * (∏ f ∈ S, f) ∣ A_mod p a) ↔ S ⊆ T := by
        intro S hS
        rw [hQ, mul_dvd_mul_iff_left hB.ne_zero,
          prod_irred_dvd_iff (fun f hf => hI_irred f (𝒡.mp hS hf))]
        simp only [T, 𝕈, 𝒝]
        exact ⟨fun h f hf => ⟨𝒡.mp hS hf, h f hf⟩, fun h f hf => (h hf).2⟩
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
          rw [if_congr (hiff_S S (𝒝.mp hS).1) rfl rfl]
          split_ifs <;> ring
        rw [h1, ← 𝔕]
        apply 𝒠 _ (fun _ _ => rfl)
        ext S
        simp only [𝒝, 𝒡]
        constructor
        · rintro ⟨⟨_, hcard⟩, hST⟩; exact ⟨hST, hcard⟩
        · rintro ⟨hST, hcard⟩; exact ⟨⟨hST.trans (𝓮 _ _), hcard⟩, hST⟩
      rw [hrhs]
      exact bonferroni_upper T v
    · have hnot : ∀ S, ¬ (B * (∏ f ∈ S, f) ∣ A_mod p a) := fun S h => hBA ((dvd_mul_right B _).trans h)
      simp [hBA, hnot]
  -- Sum over sampleSpace M n and divide by denominator
  have hprob_sum : ∀ Q : (Fin n → Fin (M + 1)) → Prop,
      prob M n Q = (∑ a ∈ sampleSpace M n, if Q a then (1 : ℝ) else 0) / ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
    intro Q
    unfold prob
    rw [𝔰]
  have havg : prob M n (fun a => B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a)) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) := by
    rw [hprob_sum]
    have hsum_le := 𝒢 hpt
    have hswap_sum : ∑ a ∈ sampleSpace M n, ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
          (-1 : ℝ) ^ S.card * (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) =
        ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
          (-1 : ℝ) ^ S.card * ∑ a ∈ sampleSpace M n, (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) := by
      rw [𝔵]
      apply 𝒠 rfl
      intro S _; rw [𝒪]
    calc _ ≤ (∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
              (-1 : ℝ) ^ S.card * ∑ a ∈ sampleSpace M n, (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0)) /
              ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
            rw [← hswap_sum]
            apply div_le_div_of_nonneg_right _ hden_pos.le
            convert hsum_le
      _ = _ := by
            rw [𝔪]
            apply 𝒠 rfl
            intro S _; rw [mul_div_assoc, ← hprob_sum]
  -- Split into main term + error term
  have hsplit : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) ≤
      (1 / normP p B) * (∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * ∏ f ∈ S, (1 / normP p f)) +
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)| := by
    rw [𝒪, ← 𝒷]
    apply 𝒢
    intro S hS
    have hnorm : 1 / normP p (B * ∏ f ∈ S, f) = (1 / normP p B) * ∏ f ∈ S, (1 / normP p f) := by
      have hprod_ne : (∏ f ∈ S, f) ≠ 0 := 𝓛.mpr (fun f hf =>
        (hI_irred f (𝒡.mp (𝒝.mp hS).1 hf)).1.ne_zero)
      rw [normP_mul hB.ne_zero hprod_ne,
        normP_prod S (fun f => f) (fun f hf => (hI_irred f (𝒡.mp (𝒝.mp hS).1 hf)).1.ne_zero)]
      simp only [one_div, mul_inv, 𝓴]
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

/-- Lemma 8.2 (4-prime version) for `prob M n`. -/
lemma brun_sieve_p4 {M n m v : ℕ} (hM : 1 ≤ M) (_hn : 1 ≤ n)
    {B : (i : Fin 4) → (ZMod (p4 i))[X]} (hB : ∀ i, (B i).Monic)
    (I : (i : Fin 4) → Finset (ZMod (p4 i))[X]) (hI : ∀ i, I i ⊆ IrredLe (p4 i) m)
    (hv : ∀ i, 4 * ∑ f ∈ I i, 1 / normP (p4 i) f ≤ (2 * v + 1 : ℝ)) :
    prob M n (fun a => ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)) ≤
      (16 / ∏ i, normP (p4 i) (B i)) * (∏ i, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f)) +
      ∑ S ∈ 𝒾 (fun i : Fin 4 => (I i).powerset.filter (fun s => s.card ≤ 2 * v)),
        |prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
          1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f)| := by
  let Pset : Finset ((i : Fin 4) → Finset (ZMod (p4 i))[X]) := 𝒾 (fun i : Fin 4 => (I i).powerset.filter (fun s => s.card ≤ 2 * v))
  have hden_pos : (0 : ℝ) < ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by positivity
  -- Pointwise Bonferroni across all 4 primes
  have hpt : ∀ a ∈ sampleSpace M n,
      (if ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0) ≤
      ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
        (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := by
    intro a _
    have hprod_ind :
        (if ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0) =
        ∏ i : Fin 4, (if B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0) := by
      by_cases h : ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)
      · rw [if_pos h]; symm; exact 𝕆 (fun i _ => if_pos (h i))
      · rw [if_neg h]
        have ⟨i, hi⟩ : ∃ i, ¬ (B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)) :=
          not_forall.mp h
        symm; exact 𝕱 (𝒤 i) (if_neg hi)
    have hprod_each : ∀ i : Fin 4,
        (if B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0) ≤
        ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
          (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := by
      intro i
      by_cases hBA : B i ∣ A_mod (p4 i) a
      · rcases hBA with ⟨Q, hQ⟩
        let T := (I i).filter (fun f => f ∣ Q)
        have hiff_empty : (B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)) ↔ T = ∅ := by
          simp only [T, 𝔇, hQ, mul_dvd_mul_iff_left (hB i).ne_zero, dvd_mul_right, true_and]
        have hI_irred : ∀ f ∈ I i, f.Monic ∧ Irreducible f := fun f hf =>
          ⟨(mem_IrredLe.mp (hI i hf)).1, (mem_IrredLe.mp (hI i hf)).2.2.2.1⟩
        have hiff_S : ∀ s ∈ (I i).powerset, (B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a) ↔ s ⊆ T := by
          intro s hs
          rw [hQ, mul_dvd_mul_iff_left (hB i).ne_zero,
            prod_irred_dvd_iff (fun f hf => hI_irred f (𝒡.mp hs hf))]
          simp only [T, 𝕈, 𝒝]
          exact ⟨fun h f hf => ⟨𝒡.mp hs hf, h f hf⟩, fun h f hf => (h hf).2⟩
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
            rw [if_congr (hiff_S s (𝒝.mp hs).1) rfl rfl]
            split_ifs <;> ring
          rw [h1, ← 𝔕]
          apply 𝒠 _ (fun _ _ => rfl)
          ext s; simp only [𝒝, 𝒡]
          constructor
          · rintro ⟨⟨_, hcard⟩, hST⟩; exact ⟨hST, hcard⟩
          · rintro ⟨hST, hcard⟩; exact ⟨⟨hST.trans (𝓮 _ _), hcard⟩, hST⟩
        rw [hrhs]
        exact bonferroni_upper T v
      · have hnot : ∀ s, ¬ (B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a) := fun s h => hBA ((dvd_mul_right (B i) _).trans h)
        simp [hBA, hnot]
    rw [hprod_ind]
    calc ∏ i : Fin 4, (if B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0)
        ≤ ∏ i : Fin 4, ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
            (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := 𝓆 (fun i _ => by split_ifs <;> norm_num) (fun i _ => hprod_each i)
      _ = ∑ S ∈ Pset, ∏ i : Fin 4,
            ((-1 : ℝ) ^ (S i).card * (if B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0)) := 𝔆 (fun i => (I i).powerset.filter (fun s => s.card ≤ 2 * v))
            (fun i s => (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0))
      _ = ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
            (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := by
          apply 𝒠 rfl
          intro S _
          rw [𝓜]
          congr 1
          by_cases h : ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a
          · rw [if_pos h]; exact 𝕆 (fun i _ => if_pos (h i))
          · rw [if_neg h]
            rcases not_forall.mp h with ⟨i, hi⟩
            exact 𝕱 (𝒤 i) (if_neg hi)
  have hprob_sum : ∀ Q : (Fin n → Fin (M + 1)) → Prop,
      prob M n Q = (∑ a ∈ sampleSpace M n, if Q a then (1 : ℝ) else 0) / ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
    intro Q; unfold prob; rw [𝔰]
  have havg : prob M n (fun a => ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)) ≤
      ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
        prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) := by
    rw [hprob_sum]
    have hsum_le := 𝒢 hpt
    have hswap : ∑ a ∈ sampleSpace M n, ∑ S ∈ Pset,
          (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) * (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) =
        ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
          ∑ a ∈ sampleSpace M n, (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := by
      rw [𝔵]; exact 𝒠 rfl (fun S _ => (𝒪 _ _ _).symm)
    calc _ ≤ (∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
              ∑ a ∈ sampleSpace M n, (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0)) /
              ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
            rw [← hswap]; apply div_le_div_of_nonneg_right _ hden_pos.le; convert hsum_le
      _ = _ := by
            rw [𝔪]
            exact 𝒠 rfl (fun S _ => by
              rw [mul_div_assoc, hprob_sum]
              congr 2
              apply 𝒠 rfl; intro a _; split_ifs <;> rfl)
  -- Split into main term + error term
  have hsplit : ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
        prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) ≤
      (1 / ∏ i, normP (p4 i) (B i)) *
        (∏ i : Fin 4, ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
          (-1 : ℝ) ^ s.card * ∏ f ∈ s, (1 / normP (p4 i) f)) +
      ∑ S ∈ Pset, |prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
        1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f)| := by
    rw [𝔆 (fun i => (I i).powerset.filter (fun s => s.card ≤ 2 * v))
        (fun i s => (-1 : ℝ) ^ s.card * ∏ f ∈ s, (1 / normP (p4 i) f)), 𝒪, ← 𝒷]
    apply 𝒢
    intro S hS
    have hnorm : 1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f) =
        (1 / ∏ i, normP (p4 i) (B i)) * ∏ i, ∏ f ∈ S i, (1 / normP (p4 i) f) := by
      have hfactor : ∀ i : Fin 4,
          normP (p4 i) (B i * ∏ f ∈ S i, f) = normP (p4 i) (B i) * ∏ f ∈ S i, normP (p4 i) f := by
        intro i
        have hSi : S i ⊆ I i := 𝒡.mp (𝒝.mp ((𝒯.mp hS) i)).1
        have hne : ∀ f ∈ S i, f ≠ 0 := fun f hf => (mem_IrredLe.mp (hI i (hSi hf))).1.ne_zero
        rw [normP_mul (hB i).ne_zero (𝓛.mpr hne), normP_prod (S i) (fun f => f) hne]
      simp only [hfactor, 𝓜, one_div, mul_inv, 𝓴]
    have hsign : |∏ i : Fin 4, (-1 : ℝ) ^ (S i).card| = 1 := by
      rw [ĭ]
      exact 𝕆 (fun i _ => by rw [abs_pow, abs_neg, abs_one, one_pow])
    have htri : (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
          (prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
            1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f)) ≤
        |prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
          1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f)| := by
      calc _ ≤ |(∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
              (prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
                1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f))| := le_abs_self _
        _ = _ := by rw [abs_mul, hsign, one_mul]
    rw [𝓜]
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
    rw [h16, ← 𝓜]
    apply 𝓆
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
      div_nonneg zero_le_one (𝓙 (fun i _ => normP_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left hmain_prod hnn
    have h2 : (1 / ∏ i, normP (p4 i) (B i)) * (16 * ∏ i : Fin 4, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f)) =
        (16 / ∏ i, normP (p4 i) (B i)) * ∏ i, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f) := by ring
    linarith
  linarith

/-- Uniform-over-`MonicPoly p j` count of multiples of a monic polynomial `G` of degree `≤ j`:
exactly `p ^ (j - G.natDegree)`. -/
lemma card_MonicPoly_dvd {p j : ℕ} [Fact p.Prime] {G : (ZMod p)[X]} (hG : G.Monic) (hdeg : G.natDegree ≤ j) :
    ((MonicPoly p j).filter (fun F => G ∣ F)).card = p ^ (j - G.natDegree) := by
  rw [← card_MonicPoly p (j - G.natDegree)]
  symm
  refine 𝖀 (fun Q _ => G * Q) ?_ ?_ ?_
  · intro Q hQ
    rcases mem_MonicPoly.mp hQ with ⟨hQm, hQd⟩
    rw [𝒝, mem_MonicPoly]
    refine ⟨⟨hG.mul hQm, ?_⟩, dvd_mul_right G Q⟩
    rw [𝒼 hG.ne_zero hQm.ne_zero, hQd]
    omega
  · intro Q₁ _ Q₂ _ hEq
    exact mul_left_cancel₀ hG.ne_zero hEq
  · intro F hF
    rw [𝒝, mem_MonicPoly] at hF
    rcases hF with ⟨⟨hFm, hFd⟩, ⟨Q, rfl⟩⟩
    have hQne : Q ≠ 0 := right_ne_zero_of_mul hFm.ne_zero
    have hQm : Q.Monic := by
      have hlc := hFm.leadingCoeff
      rw [𝓏, hG.leadingCoeff, one_mul] at hlc
      exact hlc
    have hQd : Q.natDegree = j - G.natDegree := by
      rw [𝒼 hG.ne_zero hQne] at hFd
      omega
    exact ⟨Q, mem_MonicPoly.mpr ⟨hQm, hQd⟩, rfl⟩

/-- Lemma 8.2 applied to uniform `MonicPoly p j`: when `2 * v * m ≤ j`, the error term vanishes! -/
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
  have hpj_pos : (0 : ℝ) < (p : ℝ) ^ j := pow_pos (𝒽.mpr (Fact.out : p.Prime).pos) j
  have hpt : ∀ F ∈ MonicPoly p j,
      (if IsRough m F then (1 : ℝ) else 0) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (if (∏ f ∈ S, f) ∣ F then (1 : ℝ) else 0) := by
    intro F hF
    have hFm : F.Monic := (mem_MonicPoly.mp hF).1
    let T := I.filter (fun f => f ∣ F)
    have hiff_empty : IsRough m F ↔ T = ∅ := by
      rw [isRough_iff_not_dvd_IrredLe hFm]
      simp only [T, 𝔇]; rfl
    have hiff_S : ∀ S ∈ I.powerset, ((∏ f ∈ S, f) ∣ F) ↔ S ⊆ T := by
      intro S hS
      rw [prod_irred_dvd_iff (fun f hf => hI_irred f (𝒡.mp hS hf))]
      simp only [T, 𝕈, 𝒝]
      exact ⟨fun h f hf => ⟨𝒡.mp hS hf, h f hf⟩, fun h f hf => (h hf).2⟩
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
        rw [if_congr (hiff_S S (𝒝.mp hS).1) rfl rfl]
        split_ifs <;> ring
      rw [h1, ← 𝔕]
      apply 𝒠 _ (fun _ _ => rfl)
      ext S; simp only [𝒝, 𝒡]
      constructor
      · rintro ⟨⟨_, hcard⟩, hST⟩; exact ⟨hST, hcard⟩
      · rintro ⟨hST, hcard⟩; exact ⟨⟨hST.trans (𝓮 _ _), hcard⟩, hST⟩
    rw [hrhs]
    exact bonferroni_upper T v
  have hsum_le := 𝒢 hpt
  rw [𝔰] at hsum_le
  have hswap : ∑ F ∈ MonicPoly p j, ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (if (∏ f ∈ S, f) ∣ F then (1 : ℝ) else 0) =
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (((MonicPoly p j).filter (fun F => (∏ f ∈ S, f) ∣ F)).card : ℝ) := by
    rw [𝔵]
    apply 𝒠 rfl
    intro S _; rw [← 𝒪, 𝔰]
  rw [hswap] at hsum_le
  have hdiv := div_le_div_of_nonneg_right hsum_le hpj_pos.le
  rw [𝔪] at hdiv
  have heq_main : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (((MonicPoly p j).filter (fun F => (∏ f ∈ S, f) ∣ F)).card : ℝ) / (p : ℝ) ^ j =
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ f ∈ S, (1 / normP p f) := by
    apply 𝒠 rfl
    intro S hS
    rcases 𝒝.mp hS with ⟨hSI, hScard⟩
    have hSI' : S ⊆ I := 𝒡.mp hSI
    have hmon : (∏ f ∈ S, f).Monic := monic_prod_of_monic _ _ (fun f hf => (hI_irred f (hSI' hf)).1)
    have hdeg_le : (∏ f ∈ S, f).natDegree ≤ j := by
      rw [𝓦 _ _ (fun f hf => (hI_irred f (hSI' hf)).1.ne_zero)]
      calc ∑ f ∈ S, f.natDegree
          ≤ ∑ _f ∈ S, m := 𝒢 (fun f hf => (mem_IrredLe.mp (hSI' hf)).2.2.1)
        _ = S.card * m := by simp
        _ ≤ 2 * v * m := 𝔤 m hScard
        _ ≤ j := hj
    rw [card_MonicPoly_dvd hmon hdeg_le, mul_div_assoc]
    congr 1
    have hp_pos : (0 : ℝ) < p := 𝒽.mpr (Fact.out : p.Prime).pos
    have hpow : ((p ^ (j - (∏ f ∈ S, f).natDegree) : ℕ) : ℝ) / (p : ℝ) ^ j =
        1 / normP p (∏ f ∈ S, f) := by
      rw [𝖋, normP, div_eq_div_iff hpj_pos.ne' (pow_pos hp_pos _).ne', one_mul, ← pow_add, 𝕾 hdeg_le]
    rw [hpow, normP_prod S (fun f => f) (fun f hf => (hI_irred f (hSI' hf)).1.ne_zero)]
    simp only [one_div, 𝓴]
  rw [heq_main] at hdiv
  exact hdiv.trans (brun_main_term_bounds I (fun f => 1 / normP p f) hI_x0 hI_x1 v hv).2

/- Section 2.3: Finite Euler Products & Lemma 8.3 -/

/-- For any finite set `I` of distinct monic irreducibles and any `N`, the finite Euler product
`∏ f ∈ I, (1 - 1 / normP p f)⁻¹` dominates `∑ B ∈ S, 1 / normP p B` for any finite set `S` of
monic polynomials whose irreducible factors all lie in `I`. -/
lemma sum_inv_normP_le_euler_prod {p : ℕ} [Fact p.Prime] (I : Finset (ZMod p)[X])
    (hI : ∀ f ∈ I, f.Monic ∧ Irreducible f ∧ 1 ≤ f.natDegree)
    (S : Finset (ZMod p)[X])
    (hS : ∀ B ∈ S, B.Monic ∧ ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors B, f ∈ I) :
    ∑ B ∈ S, 1 / normP p B ≤ (∏ f ∈ I, (1 - 1 / normP p f))⁻¹ := by
  let N := S.sup 𝓷
  have hgeom : ∀ f ∈ I,
      ∑ k ∈ 𝒱 (N + 1), (1 / normP p f) ^ k ≤ (1 - 1 / normP p f)⁻¹ := by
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
  have hprod_le : ∏ f ∈ I, ∑ k ∈ 𝒱 (N + 1), (1 / normP p f) ^ k ≤
      (∏ f ∈ I, (1 - 1 / normP p f))⁻¹ := by
    rw [← 𝓴]
    exact 𝓆 (fun f _ => 𝒺 (fun k _ => pow_nonneg (div_nonneg zero_le_one (normP_nonneg f)) k)) hgeom
  refine le_trans ?_ hprod_le
  -- Expand the product as a sum over exponent tuples `e : I → range (N + 1)`
  rw [← 𝔞 I, 𝔆 (fun _ : I => 𝒱 (N + 1)) (fun f k => (1 / normP p f.1) ^ k)]
  let box : Finset ((f : I) → ℕ) := 𝒾 (fun _ : I => 𝒱 (N + 1))
  let toPoly : ((f : I) → ℕ) → (ZMod p)[X] := fun e => ∏ f : I, f.1 ^ (e f)
  have hnf_exp : ∀ e : (f : I) → ℕ,
      UniqueFactorizationMonoid.normalizedFactors (toPoly e) =
        ∑ f : I, 𝒰 (e f) f.1 := by
    intro e
    have h1 : toPoly e = (∑ f : I, 𝒰 (e f) f.1).prod := by
      rw [𝓯]; exact 𝒶 rfl (fun f _ => by simp)
    rw [h1]
    apply normalizedFactors_of_monic_prod
    intro J hJ
    rcases 𝔅.mp hJ with ⟨f, _, hJf⟩
    rw [𝓰 hJf]
    exact ⟨(hI f.1 f.2).1, (hI f.1 f.2).2.1⟩
  have hinj : 𝓼 toPoly := by
    intro e₁ e₂ hEq
    have hms := congr_arg UniqueFactorizationMonoid.normalizedFactors hEq
    rw [hnf_exp e₁, hnf_exp e₂] at hms
    funext f
    have hc := congr_arg (𝔨 f.1) hms
    simp only [𝓖] at hc
    rw [𝒻 f (fun g _ hne => by rw [𝒥, if_neg (fun h => hne (Subtype.ext h))]) (fun h => absurd (𝒤 _) h), 𝒻 f (fun g _ hne => by rw [𝒥, if_neg (fun h => hne (Subtype.ext h))]) (fun h => absurd (𝒤 _) h)] at hc
    simpa using hc
  have hterm : ∀ e : (f : I) → ℕ, ∏ f : I, (1 / normP p f.1) ^ (e f) = 1 / normP p (toPoly e) := by
    intro e
    dsimp only [toPoly]
    rw [normP_prod 𝒣 (fun f : I => f.1 ^ (e f)) (fun f _ => pow_ne_zero _ (hI f.1 f.2).1.ne_zero)]
    simp only [one_div, 𝓴, normP, 𝔊, inv_pow]
    congr 1
    apply 𝒶 rfl
    intro f _
    rw [← pow_mul, mul_comm]
  have hsub : S ⊆ box.image toPoly := by
    intro B hB
    rcases hS B hB with ⟨hBm, hBfac⟩
    let e : (f : I) → ℕ := fun f => (UniqueFactorizationMonoid.normalizedFactors B).count f.1
    refine 𝓈.mpr ⟨e, ?_, ?_⟩
    · rw [𝒯]
      intro f
      rw [𝓇, 𝓚]
      -- count f.1 ≤ deg B ≤ N
      have hcnt_le : e f ≤ B.natDegree := by
        have hpow_dvd : f.1 ^ (e f) ∣ B := by
          rw [← normalizedFactors_prod_of_monic hBm]
          have hrep : 𝒰 (e f) f.1 ≤ UniqueFactorizationMonoid.normalizedFactors B :=
            𝓎.mpr (fun J => by
              by_cases hJ : J = f.1
              · subst hJ; simp [e]
              · rw [𝒥, if_neg (Ne.symm hJ)]; exact 𝕘 _)
          simpa using 𝔟 hrep
        have hdeg := 𝒹 hpow_dvd hBm.ne_zero
        rw [𝔊] at hdeg
        have hfd1 := (hI f.1 f.2).2.2
        nlinarith
      exact hcnt_le.trans (𝖃 (f := 𝓷) hB)
    · have h1 : toPoly e = (∑ f : I, 𝒰 (e f) f.1).prod := by
        rw [𝓯]; exact 𝒶 rfl (fun f _ => by simp)
      rw [h1]
      have hms : ∑ f : I, 𝒰 (e f) f.1 = UniqueFactorizationMonoid.normalizedFactors B := by
        ext J
        rw [𝓖]
        by_cases hJ : J ∈ I
        · rw [𝒻 ⟨J, hJ⟩]
          · simp [e]
          · intro f _ hne
            rw [𝒥, if_neg (fun h => hne (Subtype.ext h))]
          · intro h; exact absurd (𝒤 _) h
        · have h0 : (UniqueFactorizationMonoid.normalizedFactors B).count J = 0 :=
            𝓓.mpr (fun hmem => hJ (hBfac J hmem))
          rw [h0]
          apply 𝓘
          intro f _
          rw [𝒥, if_neg (fun (h : f.1 = J) => hJ (h ▸ f.2))]
      rw [hms, normalizedFactors_prod_of_monic hBm]
  calc ∑ B ∈ S, 1 / normP p B
      ≤ ∑ B ∈ box.image toPoly, 1 / normP p B := 𝒩 hsub (fun B _ _ => div_nonneg zero_le_one (normP_nonneg B))
    _ = ∑ e ∈ box, 1 / normP p (toPoly e) := 𝔜 (fun e₁ _ e₂ _ h => hinj h)
    _ = ∑ e ∈ box, ∏ f : I, (1 / normP p f.1) ^ (e f) := 𝒠 rfl (fun e _ => (hterm e).symm)

/-- Lemma 8.3: `∏_{I ∈ IrredLe p m} (1 - 1 / ‖I‖_p) ≤ 2 / (m + 1)`. -/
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
    have hfd1 : 1 ≤ f.natDegree := 𝒸.mpr fun h0 => by
      have hunit : IsUnit f := by
        rw [𝓲]
        exact (𝓹 hfi.ne_zero).trans (by simp [h0])
      exact hfi.not_isUnit hunit
    have hfd_le : f.natDegree ≤ m :=
      (𝒹 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hf) hBm.ne_zero).trans hBdeg
    exact ⟨hfm, hfd1, hfd_le, hfi⟩
  have heuler := sum_inv_normP_le_euler_prod (IrredLeAll p m) hI_all (MonicPolyLe p m) hS_monic
  have hsum_monic : ∑ B ∈ MonicPolyLe p m, 1 / normP p B = (m + 1 : ℝ) := by
    rw [MonicPolyLe, 𝓽]
    · calc ∑ d ∈ 𝒱 (m + 1), ∑ B ∈ MonicPoly p d, 1 / normP p B
          = ∑ d ∈ 𝒱 (m + 1), (1 : ℝ) := by
            apply 𝒠 rfl
            intro d _
            have h1 : ∑ B ∈ MonicPoly p d, 1 / normP p B = ((MonicPoly p d).card : ℝ) / (p : ℝ) ^ d := by
              rw [div_eq_mul_inv, ← nsmul_eq_mul, ← 𝓀]
              exact 𝒠 rfl (fun B hB => by rw [one_div, normP, (mem_MonicPoly.mp hB).2])
            rw [h1, card_MonicPoly, 𝖋, div_self (pow_ne_zero d (𝒽.mpr (Fact.out : p.Prime).pos).ne')]
        _ = (m + 1 : ℝ) := by simp
    · intro d₁ _ d₂ _ hne
      change Disjoint (MonicPoly p d₁) (MonicPoly p d₂)
      rw [𝓒]
      intro f h1 h2
      exact hne ((mem_MonicPoly.mp h1).2.symm.trans (mem_MonicPoly.mp h2).2)
  rw [hsum_monic] at heuler
  have hprod_all_pos : 0 < ∏ I ∈ IrredLeAll p m, (1 - 1 / normP p I) := by
    apply 𝕿
    intro I hI
    have h2 := two_le_normP_of_pos_deg (mem_IrredLeAll.mp hI).2.1
    have : 1 / normP p I ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos I) (by norm_num)]; linarith
    linarith
  have hinv_all : ∏ I ∈ IrredLeAll p m, (1 - 1 / normP p I) ≤ 1 / (m + 1 : ℝ) := by
    rw [one_div, ← inv_inv (∏ I ∈ IrredLeAll p m, (1 - 1 / normP p I))]
    exact inv_anti₀ (show (0 : ℝ) < (m : ℝ) + 1 by positivity) heuler
  -- Relate IrredLeAll p m and IrredLe p m (they differ only by X when m ≥ 1)
  by_cases hm : m = 0
  · subst hm
    have : IrredLe p 0 = ∅ := by
      ext f; simp only [mem_IrredLe, 𝕲, iff_false]; omega
    rw [this]; norm_num
  · have hX_mem : (X : (ZMod p)[X]) ∈ IrredLeAll p m := by
      rw [mem_IrredLeAll]
      exact ⟨monic_X, by simp, by rw [𝕚]; exact 𝒸.mpr hm, irreducible_X⟩
    have hX_not : (X : (ZMod p)[X]) ∉ IrredLe p m := by
      rw [mem_IrredLe]; simp
    have hins : IrredLeAll p m = insert (X : (ZMod p)[X]) (IrredLe p m) := by
      ext f
      simp only [𝔃, mem_IrredLe]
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
    rw [hins, Ē hX_not] at hinv_all
    have hX_factor : (1 / 2 : ℝ) ≤ 1 - 1 / normP p (X : (ZMod p)[X]) := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hnormX : normP p (X : (ZMod p)[X]) = p := by simp [normP]
      rw [hnormX]
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hprod_nn : 0 ≤ ∏ I ∈ IrredLe p m, (1 - 1 / normP p I) := by
      apply 𝓙
      intro I hI
      have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hI).2.1
      have : 1 / normP p I ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos I) (by norm_num)]; linarith
      linarith
    have hmul : (1 / 2 : ℝ) * ∏ I ∈ IrredLe p m, (1 - 1 / normP p I) ≤ 1 / (m + 1 : ℝ) :=
      (mul_le_mul_of_nonneg_right hX_factor hprod_nn).trans hinv_all
    have h2 : 2 / (m + 1 : ℝ) = 2 * (1 / (m + 1 : ℝ)) := by ring
    linarith

/-- Lower bound on `L(m) = ∑_{I ∈ IrredLe p m} 1 / ‖I‖_p` derived directly from Lemma 8.3! -/
lemma log_sub_le_sum_inv_normP_IrredLe (p m : ℕ) [Fact p.Prime] :
    𝒜 (m + 1 : ℝ) - 𝒜 2 - 2 ≤ ∑ I ∈ IrredLe p m, 1 / normP p I := by
  have hprod := prod_one_sub_inv_normP_le p m
  have hprod_pos : 0 < ∏ I ∈ IrredLe p m, (1 - 1 / normP p I) := by
    apply 𝕿
    intro I hI
    have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hI).2.1
    have : 1 / normP p I ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos I) (by norm_num)]; linarith
    linarith
  have hlog_le := 𝒴 hprod_pos hprod
  rw [Ĺ (fun I hI => by
        have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hI).2.1
        have : 1 / normP p I ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos I) (by norm_num)]; linarith
        linarith), 𝕌 (by norm_num) (by positivity)] at hlog_le
  -- For each x ∈ [0, 1/2], -log(1 - x) ≤ x + 2 x^2 (in fact x / (1 - x) ≤ x + 2 x^2)
  have hneg_log : ∀ I ∈ IrredLe p m,
      -𝒜 (1 - 1 / normP p I) ≤ 1 / normP p I + 2 * (1 / (normP p I) ^ 2) := by
    intro I hI
    set x := 1 / normP p I
    have hx0 : 0 ≤ x := div_nonneg zero_le_one (normP_nonneg I)
    have hx1 : x ≤ 1 / 2 := by
      have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hI).2.1
      rw [div_le_div_iff₀ (normP_pos I) (by norm_num)]; linarith
    have h1x : 0 < 1 - x := by linarith
    have hlog1 : -𝒜 (1 - x) = 𝒜 (1 / (1 - x)) := by
      rw [𝕌 one_ne_zero h1x.ne', ĺ, zero_sub]
    have hlog2 : 𝒜 (1 / (1 - x)) ≤ 1 / (1 - x) - 1 := 𝓊 (div_pos one_pos h1x)
    have halg : 1 / (1 - x) - 1 ≤ x + 2 * x ^ 2 := by
      have h1 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
      rw [h1, div_le_iff₀ h1x]
      nlinarith
    have hxsq : x ^ 2 = 1 / (normP p I) ^ 2 := by simp [x]
    linarith
  have hsum_neg : -(∑ I ∈ IrredLe p m, 𝒜 (1 - 1 / normP p I)) ≤
      (∑ I ∈ IrredLe p m, 1 / normP p I) + 2 * (∑ I ∈ IrredLe p m, 1 / (normP p I) ^ 2) := by
    rw [← 𝕣, 𝒪, ← 𝒷]
    exact 𝒢 hneg_log
  have hsq := sum_inv_normP_sq_IrredLe_le p m
  linarith



/-
# Section 3: Weighted Euler Products, Lemma 9.1, Lemma 9.2(b) (`ω` and `τ`), and Lemma 9.3
-/



/- Section 3.1: General Weighted Finite Euler Product Engine -/

lemma sum_weighted_smooth_le_euler_prod {p : ℕ} [Fact p.Prime] (I : Finset (ZMod p)[X])
    (hI : ∀ f ∈ I, f.Monic ∧ Irreducible f ∧ 1 ≤ f.natDegree)
    (S : Finset (ZMod p)[X])
    (hS : ∀ B ∈ S, B.Monic ∧ ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors B, f ∈ I)
    (w_pp : (ZMod p)[X] → ℕ → ℝ)
    (_hw0 : ∀ f ∈ I, w_pp f 0 = 1)
    (hw_nn : ∀ f ∈ I, ∀ k : ℕ, 0 ≤ w_pp f k)
    (U : (ZMod p)[X] → ℝ)
    (hU : ∀ f ∈ I, ∀ N : ℕ, ∑ k ∈ 𝒱 (N + 1), w_pp f k ≤ U f) :
    ∑ B ∈ S, ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) ≤
      ∏ f ∈ I, U f := by
  let N := S.sup 𝓷
  have hprod_le : ∏ f ∈ I, ∑ k ∈ 𝒱 (N + 1), w_pp f k ≤ ∏ f ∈ I, U f := 𝓆
      (fun f hf => 𝒺 (fun k _ => hw_nn f hf k))
      (fun f hf => hU f hf N)
  refine le_trans ?_ hprod_le
  rw [← 𝔞 I, 𝔆 (fun _ : I => 𝒱 (N + 1)) (fun f k => w_pp f.1 k)]
  let box : Finset ((f : I) → ℕ) := 𝒾 (fun _ : I => 𝒱 (N + 1))
  let toPoly : ((f : I) → ℕ) → (ZMod p)[X] := fun e => ∏ f : I, f.1 ^ (e f)
  have hnf_exp : ∀ e : (f : I) → ℕ,
      UniqueFactorizationMonoid.normalizedFactors (toPoly e) =
        ∑ f : I, 𝒰 (e f) f.1 := by
    intro e
    have h1 : toPoly e = (∑ f : I, 𝒰 (e f) f.1).prod := by
      rw [𝓯]; exact 𝒶 rfl (fun f _ => by simp)
    rw [h1]
    apply normalizedFactors_of_monic_prod
    intro J hJ
    rcases 𝔅.mp hJ with ⟨f, _, hJf⟩
    rw [𝓰 hJf]
    exact ⟨(hI f.1 f.2).1, (hI f.1 f.2).2.1⟩
  have hcnt_exp : ∀ (e : (f : I) → ℕ) (f : I),
      (UniqueFactorizationMonoid.normalizedFactors (toPoly e)).count f.1 = e f := by
    intro e f
    rw [hnf_exp e, 𝓖]
    rw [𝒻 f]
    · simp
    · intro g _ hne
      rw [𝒥, if_neg (fun h => hne (Subtype.ext h))]
    · intro h; exact absurd (𝒤 _) h
  have hinj : 𝓼 toPoly := by
    intro e₁ e₂ hEq
    funext f
    have := congr_arg (fun g => (UniqueFactorizationMonoid.normalizedFactors g).count f.1) hEq
    rwa [hcnt_exp e₁ f, hcnt_exp e₂ f] at this
  have hsub : S ⊆ box.image toPoly := by
    intro B hB
    rcases hS B hB with ⟨hBm, hBfac⟩
    let e : (f : I) → ℕ := fun f => (UniqueFactorizationMonoid.normalizedFactors B).count f.1
    refine 𝓈.mpr ⟨e, ?_, ?_⟩
    · rw [𝒯]
      intro f
      rw [𝓇, 𝓚]
      have hcnt_le : e f ≤ B.natDegree := by
        have hpow_dvd : f.1 ^ (e f) ∣ B := by
          rw [← normalizedFactors_prod_of_monic hBm]
          have hrep : 𝒰 (e f) f.1 ≤ UniqueFactorizationMonoid.normalizedFactors B :=
            𝓎.mpr (fun J => by
              by_cases hJ : J = f.1
              · subst hJ; simp [e]
              · rw [𝒥, if_neg (Ne.symm hJ)]; exact 𝕘 _)
          simpa using 𝔟 hrep
        have hdeg := 𝒹 hpow_dvd hBm.ne_zero
        rw [𝔊] at hdeg
        have hfd1 := (hI f.1 f.2).2.2
        nlinarith
      exact hcnt_le.trans (𝖃 (f := 𝓷) hB)
    · have h1 : toPoly e = (∑ f : I, 𝒰 (e f) f.1).prod := by
        rw [𝓯]; exact 𝒶 rfl (fun f _ => by simp)
      rw [h1]
      have hms : ∑ f : I, 𝒰 (e f) f.1 = UniqueFactorizationMonoid.normalizedFactors B := by
        ext J
        rw [𝓖]
        by_cases hJ : J ∈ I
        · rw [𝒻 ⟨J, hJ⟩]
          · simp [e]
          · intro f _ hne
            rw [𝒥, if_neg (fun h => hne (Subtype.ext h))]
          · intro h; exact absurd (𝒤 _) h
        · have h0 : (UniqueFactorizationMonoid.normalizedFactors B).count J = 0 :=
            𝓓.mpr (fun hmem => hJ (hBfac J hmem))
          rw [h0]
          apply 𝓘
          intro f _
          rw [𝒥, if_neg (fun (h : f.1 = J) => hJ (h ▸ f.2))]
      rw [hms, normalizedFactors_prod_of_monic hBm]
  have hwt_nn : ∀ B : (ZMod p)[X],
      0 ≤ ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) := fun B => 𝓙 (fun f hf => hw_nn f hf _)
  calc ∑ B ∈ S, ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f)
      ≤ ∑ B ∈ box.image toPoly, ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) := 𝒩 hsub (fun B _ _ => hwt_nn B)
    _ = ∑ e ∈ box, ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors (toPoly e)).count f) := 𝔜 (fun e₁ _ e₂ _ h => hinj h)
    _ = ∑ e ∈ box, ∏ f : I, w_pp f.1 (e f) := by
        apply 𝒠 rfl
        intro e _
        rw [← 𝔞 I]
        exact 𝒶 rfl (fun f _ => by rw [hcnt_exp e f])

lemma mem_IrredLe_of_isSmooth {p m : ℕ} [Fact p.Prime] {B f : (ZMod p)[X]}
    (hB : IsSmooth m B) (hf : f ∈ UniqueFactorizationMonoid.normalizedFactors B) :
    f ∈ IrredLe p m := by
  have hfm := monic_of_mem_normalizedFactors hf
  have hfi := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf
  have hfd1 : 1 ≤ f.natDegree := 𝒸.mpr fun h0 => by
    have hunit : IsUnit f := by
      rw [𝓲]
      exact (𝓹 hfi.ne_zero).trans (by simp [h0])
    exact hfi.not_isUnit hunit
  exact mem_IrredLe.mpr ⟨hfm, hfd1, (hB.2 f hf).2, hfi, (hB.2 f hf).1⟩

lemma natDegree_eq_sum_count_of_isSmooth {p m : ℕ} [Fact p.Prime] {B : (ZMod p)[X]}
    (hB : IsSmooth m B) :
    B.natDegree = ∑ f ∈ IrredLe p m,
      (UniqueFactorizationMonoid.normalizedFactors B).count f * f.natDegree := by
  have hprod : B = ∏ f ∈ IrredLe p m, f ^ ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
    conv_lhs => rw [← normalizedFactors_prod_of_monic hB.1]
    have h1 : ∏ f ∈ IrredLe p m, f ^ ((UniqueFactorizationMonoid.normalizedFactors B).count f) =
        (∑ f ∈ IrredLe p m, 𝒰 ((UniqueFactorizationMonoid.normalizedFactors B).count f) f).prod := by
      rw [𝓯]; exact 𝒶 rfl (fun f _ => by simp)
    rw [h1]
    congr 1
    ext J
    rw [𝓖]
    by_cases hJ : J ∈ IrredLe p m
    · rw [𝒻 J]
      · simp
      · intro f _ hne; rw [𝒥, if_neg hne]
      · intro h; exact absurd hJ h
    · have h0 : (UniqueFactorizationMonoid.normalizedFactors B).count J = 0 :=
        𝓓.mpr (fun hmem => hJ (mem_IrredLe_of_isSmooth hB hmem))
      rw [h0]
      symm
      apply 𝓘
      intro f hf
      rw [𝒥, if_neg (fun (h : f = J) => hJ (h ▸ hf))]
  conv_lhs => rw [hprod]
  rw [𝓦 _ _ (fun f hf => pow_ne_zero _ (mem_IrredLe.mp hf).1.ne_zero)]
  apply 𝒠 rfl
  intro f _
  rw [𝔊]

/- Section 3.2: Lemma 9.1 (Smooth-Part Degree Tail) -/

/-- If `deg(S) > K` for an `m`-smooth monic `S`, there exists an `m`-smooth monic divisor `D ∣ S`
with `K < D.natDegree + m` and `D.natDegree ≤ K`. -/
lemma exists_smooth_divisor_near {p m K : ℕ} [Fact p.Prime] {S : (ZMod p)[X]}
    (hS : IsSmooth m S) (hdeg : K < S.natDegree) :
    ∃ D : (ZMod p)[X], IsSmooth m D ∧ D ∣ S ∧ K < D.natDegree + m ∧ D.natDegree ≤ K := by
  let cands := (monicDivisors S).filter (fun D => D.natDegree ≤ K)
  have h1_mem : (1 : (ZMod p)[X]) ∈ cands := by
    rw [𝒝, mem_monicDivisors hS.1]
    exact ⟨⟨monic_one, one_dvd S⟩, by simp⟩
  have hne : cands.Nonempty := ⟨1, h1_mem⟩
  obtain ⟨D, hDmem, hDmax⟩ := Ġ cands 𝓷 hne
  rcases 𝒝.mp hDmem with ⟨hDdiv, hDle⟩
  rcases (mem_monicDivisors hS.1).mp hDdiv with ⟨hDm, ⟨Q, hQ⟩⟩
  have hQne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hS.1.ne_zero)
  have hQm : Q.Monic := by
    have hlc := hS.1.leadingCoeff
    rw [hQ, 𝓏, hDm.leadingCoeff, one_mul] at hlc
    exact hlc
  have hQdeg_pos : 0 < Q.natDegree := by
    have hSdeg : S.natDegree = D.natDegree + Q.natDegree := by
      rw [hQ, 𝒼 hDm.ne_zero hQne]
    omega
  have hQ_nf_ne : UniqueFactorizationMonoid.normalizedFactors Q ≠ 0 := by
    intro h0
    have hQ1 : Q = 1 := by
      have := normalizedFactors_prod_of_monic hQm
      rw [h0, 𝔩] at this
      exact this.symm
    rw [hQ1] at hQdeg_pos; simp at hQdeg_pos
  obtain ⟨I, hI⟩ := 𝖝 hQ_nf_ne
  have hI_S : I ∈ UniqueFactorizationMonoid.normalizedFactors S := by
    rw [hQ, normalizedFactors_mul_of_monic hDm hQm]
    exact 𝔗.mpr (Or.inr hI)
  have hIm := monic_of_mem_normalizedFactors hI
  have hIdeg_le : I.natDegree ≤ m := (hS.2 I hI_S).2
  have hID_dvd : D * I ∣ S := by
    rw [hQ]
    exact mul_dvd_mul_left D (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hI)
  have hID_gt : K < (D * I).natDegree := by
    by_contra hle
    push Not at hle
    have hID_mem : D * I ∈ cands := by
      rw [𝒝, mem_monicDivisors hS.1]
      exact ⟨⟨hDm.mul hIm, hID_dvd⟩, hle⟩
    have hmax := hDmax (D * I) hID_mem
    rw [𝒼 hDm.ne_zero hIm.ne_zero] at hmax
    have hIdeg_pos : 1 ≤ I.natDegree := (mem_IrredLe.mp (mem_IrredLe_of_isSmooth hS hI_S)).2.1
    omega
  have hD_smooth : IsSmooth m D := by
    refine ⟨hDm, fun f hf => hS.2 f ?_⟩
    rw [hQ, normalizedFactors_mul_of_monic hDm hQm]
    exact 𝔗.mpr (Or.inl hf)
  rw [𝒼 hDm.ne_zero hIm.ne_zero] at hID_gt
  exact ⟨D, hD_smooth, ⟨Q, hQ⟩, by omega, hDle⟩

/-- Lemma 9.1: For `C ≥ 1`, `4 C ≤ m`, `u ≥ 2`,
`P(deg(smoothPart m A_p) > u * m) ≤ exp(e^C + C + 23) * m * exp(-C * u) + deltaP4 M n ⌊u * m⌋₊`. -/
lemma prob_deg_smoothPart_gt_le {M n m : ℕ} (i₀ : Fin 4) {C u : ℝ}
    (hC : 1 ≤ C) (hmC : 4 * C ≤ (m : ℝ)) (hu : 2 ≤ u) :
    prob M n (fun a => u * (m : ℝ) < ((smoothPart m (A_mod (p4 i₀) a)).natDegree : ℝ)) ≤ 𝒞 (𝒞 C + C + 23) * (m : ℝ) * 𝒞 (-C * u) +
        deltaP4 M n ⌊u * (m : ℝ)⌋₊ := by
  set p := p4 i₀
  set K := ⌊u * (m : ℝ)⌋₊
  have hm_pos : 1 ≤ m := by
    have : (4 : ℝ) ≤ m := by linarith
    exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hm_rpos : (0 : ℝ) < m := 𝒽.mpr hm_pos
  set S := (MonicPolyLe p K).filter (fun D => IsSmooth m D ∧ (u - 1) * (m : ℝ) < (D.natDegree : ℝ))
  -- Step 1: Union bound over D ∈ S
  have hsub_ev : ∀ a ∈ sampleSpace M n,
      u * (m : ℝ) < ((smoothPart m (A_mod p a)).natDegree : ℝ) →
      ∃ D ∈ S, D ∣ A_mod p a := by
    intro a _ hgt
    have hKlt : K < (smoothPart m (A_mod p a)).natDegree := by
      have hKle : (K : ℝ) ≤ u * (m : ℝ) := 𝔙 (by positivity)
      exact_mod_cast lt_of_le_of_lt hKle hgt
    obtain ⟨D, hDs, hDdvd, hDnear, hDle⟩ :=
      exists_smooth_divisor_near (isSmooth_smoothPart m (A_mod p a)) hKlt
    have hD_dvd_A : D ∣ A_mod p a := by
      calc D ∣ smoothPart m (A_mod p a) := hDdvd
        _ ∣ A_mod p a := by
            have hmul := smoothPart_mul_roughPart m (A_mod_monic p a)
            exact ⟨roughPart m (A_mod p a), hmul.symm⟩
    have hDgt : (u - 1) * (m : ℝ) < (D.natDegree : ℝ) := by
      have h1 : u * (m : ℝ) < (K : ℝ) + 1 := 𝔥 _
      have h2 : (K : ℝ) + 1 ≤ (D.natDegree : ℝ) + (m : ℝ) := by exact_mod_cast hDnear
      linarith
    exact ⟨D, 𝒝.mpr ⟨mem_MonicPolyLe.mpr ⟨hDs.1, hDle⟩, hDs, hDgt⟩, hD_dvd_A⟩
  have hunion : prob M n (fun a => u * (m : ℝ) < ((smoothPart m (A_mod p a)).natDegree : ℝ)) ≤
      ∑ D ∈ S, prob M n (fun a => D ∣ A_mod p a) :=
    (prob_mono M n hsub_ev).trans (prob_bUnion_le M n S (fun D a => D ∣ A_mod p a))
  -- Step 2: Replace prob(D ∣ A) by 1/normP p D + error ≤ deltaP4
  have herr_split : ∑ D ∈ S, prob M n (fun a => D ∣ A_mod p a) ≤
      (∑ D ∈ S, 1 / normP p D) + deltaP4 M n K := by
    have htri : ∑ D ∈ S, prob M n (fun a => D ∣ A_mod p a) ≤
        (∑ D ∈ S, 1 / normP p D) +
        ∑ D ∈ S, |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := by
      rw [← 𝒷]
      apply 𝒢
      intro D _
      linarith [le_abs_self (prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D)]
    have hS_ok : ∀ D ∈ S, D.Monic ∧ D.natDegree ≤ K ∧ D.coeff 0 ≠ 0 := by
      intro D hD
      rcases 𝒝.mp hD with ⟨hDM, hDs, _⟩
      exact ⟨hDs.1, (mem_MonicPolyLe.mp hDM).2, coeff_zero_ne_of_isSmooth hDs⟩
    linarith [sum_abs_prob_sub_inv_norm_single_le_deltaP4 M n K i₀ S hS_ok]
  -- Step 3: Rankin's trick on ∑ D ∈ S, 1 / normP p D
  have hrankin : ∑ D ∈ S, 1 / normP p D ≤ 𝒞 (-C * (u - 1)) * ∑ D ∈ S, 𝒞 (C * (D.natDegree : ℝ) / (m : ℝ)) / normP p D := by
    rw [𝒪]
    apply 𝒢
    intro D hD
    have hDgt : (u - 1) * (m : ℝ) < (D.natDegree : ℝ) := (𝒝.mp hD).2.2
    have hexp_ge : 1 ≤ 𝒞 (-C * (u - 1)) * 𝒞 (C * (D.natDegree : ℝ) / (m : ℝ)) := by
      rw [← 𝓅, ķ]
      have hdiv : u - 1 < (D.natDegree : ℝ) / (m : ℝ) := (lt_div_iff₀ hm_rpos).mpr hDgt
      have hmul_div : C * (D.natDegree : ℝ) / (m : ℝ) = C * ((D.natDegree : ℝ) / (m : ℝ)) := mul_div_assoc _ _ _
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (div_nonneg zero_le_one (normP_nonneg D))
    have hrew : 𝒞 (-C * (u - 1)) * 𝒞 (C * (D.natDegree : ℝ) / (m : ℝ)) * (1 / normP p D) = 𝒞 (-C * (u - 1)) * (𝒞 (C * (D.natDegree : ℝ) / (m : ℝ)) / normP p D) := by ring
    linarith
  -- Step 4: Euler product via sum_weighted_smooth_le_euler_prod
  let w_pp : (ZMod p)[X] → ℕ → ℝ := fun f k =>
    (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ k
  have hratio_lt : ∀ f ∈ IrredLe p m, 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f ≤ (3 / 4 : ℝ) := by
    intro f hf
    have hd1 : 1 ≤ f.natDegree := (mem_IrredLe.mp hf).2.1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hbase : 𝒞 (C / (m : ℝ)) / (p : ℝ) ≤ 3 / 4 := by
      have hcm : C / (m : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hm_rpos]; linarith
      have hexp14 : 𝒞 (C / (m : ℝ)) ≤ 𝒞 (1 / 4 : ℝ) := 𝓃.mpr hcm
      -- e^(1/4) < 3/2 since e < 3 < (3/2)^4 = 81/16 = 5.0625
      have hexp_lt : 𝒞 (1 / 4 : ℝ) ≤ 3 / 2 := by
        have h4 : (𝒞 (1 / 4 : ℝ)) ^ 4 = 𝒞 1 := by
          rw [← 𝒦]; norm_num
        have he3 : 𝒞 1 < 3 := lt_trans 𝓌 (by norm_num)
        nlinarith [𝒭 (1 / 4 : ℝ), sq_nonneg ((𝒞 (1 / 4 : ℝ)) ^ 2 - 9 / 4)]
      calc 𝒞 (C / (m : ℝ)) / (p : ℝ)
          ≤ (3 / 2) / 2 := div_le_div₀ (by norm_num) (hexp14.trans hexp_lt) (by norm_num) hp2
        _ = 3 / 4 := by norm_num
    have hpow_eq : 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f =
        (𝒞 (C / (m        : ℝ)) / (p : ℝ)) ^ f.natDegree := by
      rw [div_pow, ← 𝒦, normP]; congr 2; ring
    rw [hpow_eq]
    calc (𝒞 (C / (m : ℝ)) / (p : ℝ)) ^ f.natDegree
        ≤ (3 / 4 : ℝ) ^ f.natDegree := pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ (3 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd1
      _ = 3 / 4 := pow_one _
  let U : (ZMod p)[X] → ℝ := fun f => (1 - 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f)⁻¹
  have heuler := sum_weighted_smooth_le_euler_prod (IrredLe p m)
    (fun f hf => ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1, (mem_IrredLe.mp hf).2.1⟩)
    S (fun D hD => ⟨(𝒝.mp hD).2.1.1, fun f hf => mem_IrredLe_of_isSmooth (𝒝.mp hD).2.1 hf⟩)
    w_pp (fun _ _ => pow_zero _) (fun f _ k => pow_nonneg (div_nonneg (𝒭 _).le (normP_nonneg f)) k)
    U (fun f hf N => by
      have hx1 : 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f < 1 :=
        lt_of_le_of_lt (hratio_lt f hf) (by norm_num)
      dsimp only [w_pp, U]
      rw [geom_sum_eq hx1.ne, inv_eq_one_div]
      have hsub_pos : 0 < 1 - 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f := by linarith
      have hrew : ((𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ (N + 1) - 1) /
          (𝒞 (C * (f.natDegree        : ℝ) / (m : ℝ)) / normP p f - 1) =
          (1 - (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ (N + 1)) /
          (1 - 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hrew]
      have hpow_nn : 0 ≤ (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ (N + 1) :=
        pow_nonneg (div_nonneg (𝒭 _).le (normP_nonneg f)) (N + 1)
      exact div_le_div_of_nonneg_right (by linarith) hsub_pos.le)
  have hwt_eq : ∑ D ∈ S, 𝒞 (C * (D.natDegree : ℝ) / (m : ℝ)) / normP p D =
      ∑ D ∈ S, ∏ f ∈ IrredLe p m, w_pp f ((UniqueFactorizationMonoid.normalizedFactors D).count f) := by
    apply 𝒠 rfl
    intro D hD
    have hDs : IsSmooth m D := (𝒝.mp hD).2.1
    have hdeg_eq := natDegree_eq_sum_count_of_isSmooth hDs
    have hnum : 𝒞 (C * (D.natDegree : ℝ) / (m : ℝ)) =
        ∏ f ∈ IrredLe p m, (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ))) ^
          ((UniqueFactorizationMonoid.normalizedFactors D).count f) := by
      rw [hdeg_eq, 𝖊, 𝒪, 𝔪, 𝔷]
      apply 𝒶 rfl
      intro f _
      rw [← 𝒦]; congr 1; push_cast; ring
    have hden : normP p D =
        ∏ f ∈ IrredLe p m, (normP p f) ^ ((UniqueFactorizationMonoid.normalizedFactors D).count f) := by
      rw [normP, hdeg_eq, ← 𝔬]
      apply 𝒶 rfl
      intro f _
      rw [normP, ← pow_mul, mul_comm]
    rw [hnum, hden, ← 𝓻]
    exact 𝒶 rfl (fun f _ => (div_pow _ _ _).symm)
  -- Step 5: Bound ∏ f ∈ IrredLe p m, U f ≤ exp(log m + e^C + 23) = m * exp(e^C + 23)
  have hU_bound : ∏ f ∈ IrredLe p m, U f ≤ 𝒞 (𝒞 C + 23) * (m : ℝ) := by
    have hU_exp : ∀ f ∈ IrredLe p m,
        U f ≤ 𝒞 (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f +
          4 * (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2) := by
      intro f hf
      set x := 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f
      have hx0 : 0 ≤ x := div_nonneg (𝒭 _).le (normP_nonneg f)
      have hx34 : x ≤ 3 / 4 := hratio_lt f hf
      have h1x : 0 < 1 - x := by linarith
      have hinv : U f = 1 / (1 - x) := by simp [U, x, one_div]
      rw [hinv, ← 𝓂 (div_pos one_pos h1x)]
      apply 𝓃.mpr
      have hlog : 𝒜 (1 / (1 - x)) ≤ 1 / (1 - x) - 1 := 𝓊 (div_pos one_pos h1x)
      have halg : 1 / (1 - x) - 1 ≤ x + 4 * x ^ 2 := by
        have h1 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
        rw [h1, div_le_iff₀ h1x]
        nlinarith
      linarith
    have hprod_exp : ∏ f ∈ IrredLe p m, U f ≤ 𝒞 (∑ f ∈ IrredLe p m, 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f +
          4 * ∑ f ∈ IrredLe p m, (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2) := by
      calc ∏ f ∈ IrredLe p m, U f
          ≤ ∏ f ∈ IrredLe p m, 𝒞 (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f +
              4 * (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2) := 𝓆 (fun f hf => inv_nonneg.mpr (by linarith [hratio_lt f hf])) hU_exp
        _ = 𝒞 (∑ f ∈ IrredLe p m, (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f +
              4 * (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2)) := (𝔷 _ _).symm
        _ = _ := by rw [𝒷, 𝒪]
    -- First sum: ≤ log m + e^C
    have hsum1 : ∑ f ∈ IrredLe p m, 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f ≤ 𝒜 m + 𝒞 C := by
      have hsub : IrredLe p m ⊆ IrredLeAll p m := 𝓮 _ _
      calc ∑ f ∈ IrredLe p m, 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f
          ≤ ∑ f ∈ IrredLeAll p m, 𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f := 𝒩 hsub (fun f _ _ => div_nonneg (𝒭 _).le (normP_nonneg f))
        _ = ∑ d ∈ 𝒨 1 m, ∑ f ∈ IrredPoly p d, 𝒞 (C * (d : ℝ) / (m : ℝ)) / normP p f := by
            rw [IrredLeAll, 𝓽]
            · apply 𝒠 rfl; intro d _
              exact 𝒠 rfl (fun f hf => by rw [(mem_IrredPoly.mp hf).2.1])
            · intro d₁ _ d₂ _ hne
              change Disjoint (IrredPoly p d₁) (IrredPoly p d₂)
              rw [𝓒]
              intro f h1 h2; exact hne ((mem_IrredPoly.mp h1).2.1.symm.trans (mem_IrredPoly.mp h2).2.1)
        _ ≤ ∑ d ∈ 𝒨 1 m, 𝒞 (C * (d : ℝ) / (m : ℝ)) / (d : ℝ) := by
            apply 𝒢; intro d hd
            have h1 : ∑ f ∈ IrredPoly p d, 𝒞 (C * (d : ℝ) / (m : ℝ)) / normP p f = 𝒞 (C * (d : ℝ) / (m : ℝ)) * ∑ f ∈ IrredPoly p d, 1 / normP p f := by
              rw [𝒪]; exact 𝒠 rfl (fun f _ => by ring)
            rw [h1]
            have hmul := mul_le_mul_of_nonneg_left (sum_inv_normP_IrredPoly_le p d (𝒵.mp hd).1)
              (𝒭 (C * (d : ℝ) / (m : ℝ))).le
            rwa [mul_one_div] at hmul
        _ ≤ ∑ d ∈ 𝒨 1 m, ((1 : ℝ) / (d : ℝ) + (𝒞 C - 1) / (m : ℝ)) := by
            apply 𝒢; intro d hd
            have hd1 : 1 ≤ d := (𝒵.mp hd).1
            have hdm : d ≤ m := (𝒵.mp hd).2
            have hd_pos : (0 : ℝ) < d := 𝒽.mpr hd1
            have ht0 : 0 ≤ (d : ℝ) / (m : ℝ) := by positivity
            have ht1 : (d : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_rpos).mpr (by exact_mod_cast hdm)
            -- By convexity of exp on [0, C]: exp(C * t) ≤ (1 - t) * 1 + t * exp(C) = 1 + (exp C - 1) * t
            have hconv := convexOn_exp.2 (𝕑 (0 : ℝ)) (𝕑 C)
              (show 0 ≤ 1 - (d : ℝ) / (m : ℝ) by linarith) ht0 (by ring)
            simp only [smul_eq_mul, mul_zero, zero_add, 𝖅, mul_one] at hconv
            have harg : (d : ℝ) / (m : ℝ) * C = C * (d : ℝ) / (m : ℝ) := by ring
            rw [harg] at hconv
            have hdiv := div_le_div_of_nonneg_right hconv hd_pos.le
            have hrhs_eq : (1 - (d : ℝ) / (m : ℝ) + (d : ℝ) / (m : ℝ) * 𝒞 C) / (d : ℝ) =
                1 / (d : ℝ) + (𝒞 C - 1) / (m : ℝ) := by field_simp; ring
            linarith
        _ = (∑ d ∈ 𝒨 1 m, (1          : ℝ) / (d : ℝ)) + (𝒞 C - 1) := by
            rw [𝒷, 𝓀, 𝕓, 𝕉, nsmul_eq_mul]
            field_simp
        _ ≤ (1 + 𝒜 m) + (𝒞 C - 1) := by linarith [harmonic_le_one_add_log m hm_pos]
        _ = 𝒜 m + 𝒞 C := by ring
    -- Second sum: 4 * ∑ (exp(Cd/m) / normP)^2 ≤ 23
    have hsum2 : 4 * ∑ f ∈ IrredLe p m, (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2 ≤ 23 := by
      have hsub : IrredLe p m ⊆ IrredLeAll p m := 𝓮 _ _
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hbase2 : 𝒞 (2 * C / (m : ℝ)) / (p : ℝ) ≤ 17 / 20 := by
        have hcm : 2 * C / (m : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hm_rpos]; linarith
        have hexp12 : 𝒞 (2 * C / (m : ℝ)) ≤ 𝒞 (1 / 2 : ℝ) := 𝓃.mpr hcm
        -- e^(1/2) ≤ 17/10 since (17/10)^2 = 2.89 > 2.72 > e
        have hexp_lt : 𝒞 (1 / 2 : ℝ) ≤ 17 / 10 := by
          have h2 : (𝒞 (1 / 2 : ℝ)) ^ 2 = 𝒞 1 := by rw [← 𝒦]; norm_num
          have he : 𝒞 1 < 2.72 := lt_trans 𝓌 (by norm_num)
          nlinarith [𝒭 (1 / 2            : ℝ)]
        calc 𝒞 (2 * C / (m : ℝ)) / (p : ℝ)
            ≤ (17 / 10) / 2 := div_le_div₀ (by norm_num) (hexp12.trans hexp_lt) (by norm_num) hp2
          _ = 17 / 20 := by norm_num
      have hsum_le : ∑ f ∈ IrredLe p m, (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2 ≤
          ∑ d ∈ 𝒨 1 m, (17 / 20          : ℝ) ^ d := by
        calc ∑ f ∈ IrredLe p m, (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2
            ≤ ∑ f ∈ IrredLeAll p m, (𝒞 (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2 := 𝒩 hsub (fun f _ _ => sq_nonneg _)
          _ = ∑ d ∈ 𝒨 1 m, ∑ f ∈ IrredPoly p d, (𝒞 (C * (d : ℝ) / (m : ℝ)) / normP p f) ^ 2 := by
              rw [IrredLeAll, 𝓽]
              · apply 𝒠 rfl; intro d _
                exact 𝒠 rfl (fun f hf => by rw [(mem_IrredPoly.mp hf).2.1])
              · intro d₁ _ d₂ _ hne
                change Disjoint (IrredPoly p d₁) (IrredPoly p d₂)
                rw [𝓒]
                intro f h1 h2; exact hne ((mem_IrredPoly.mp h1).2.1.symm.trans (mem_IrredPoly.mp h2).2.1)
          _ ≤ ∑ d ∈ 𝒨 1 m, (17 / 20 : ℝ) ^ d := by
              apply 𝒢; intro d hd
              have hd1 : 1 ≤ d := (𝒵.mp hd).1
              have hpd : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (by linarith) d
              have h1 : ∑ f ∈ IrredPoly p d, (𝒞 (C * (d : ℝ) / (m : ℝ)) / normP p f) ^ 2 =
                  ((IrredPoly p d).card : ℝ) * ((𝒞 (C * (d : ℝ) / (m : ℝ))) ^ 2 / ((p : ℝ) ^ d) ^ 2) := by
                rw [← nsmul_eq_mul, ← 𝓀]
                apply 𝒠 rfl; intro f hf
                rw [div_pow, normP, (mem_IrredPoly.mp hf).2.1]
              rw [h1]
              have hc := card_IrredPoly_le p d hd1
              have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
              have hpow2 : (𝒞 (C * (d : ℝ) / (m : ℝ))) ^ 2 / (p : ℝ) ^ d =
                  (𝒞 (2 * C / (m        : ℝ)) / (p : ℝ)) ^ d := by
                rw [div_pow, ← 𝒦, ← 𝒦]; congr 2; push_cast; ring
              calc ((IrredPoly p d).card : ℝ) * ((𝒞 (C * (d : ℝ) / (m : ℝ))) ^ 2 / ((p : ℝ) ^ d) ^ 2)
                  ≤ ((p : ℝ) ^ d / (d : ℝ)) * ((𝒞 (C * (d : ℝ) / (m : ℝ))) ^ 2 / ((p : ℝ) ^ d) ^ 2) := by gcongr
                _ = ((𝒞 (C * (d        : ℝ) / (m : ℝ))) ^ 2 / (p : ℝ) ^ d) / (d : ℝ) := by field_simp
                _ ≤ ((𝒞 (C * (d        : ℝ) / (m : ℝ))) ^ 2 / (p : ℝ) ^ d) / 1 := by gcongr
                _ = (𝒞 (2 * C / (m        : ℝ)) / (p : ℝ)) ^ d := by rw [div_one, hpow2]
                _ ≤ (17 / 20 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hbase2 d
      have hgeom : ∑ d ∈ 𝒨 1 m, (17 / 20 : ℝ) ^ d ≤ 17 / 3 := by
        have hstep : ∀ k : ℕ, ∑ d ∈ 𝒨 1 k, (17 / 20 : ℝ) ^ d =
            (17 / 3 : ℝ) * (1 - (17 / 20 : ℝ) ^ k) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hsp : 𝒨 1 (k + 1) = insert (k + 1) (𝒨 1 k) := by
              ext x; simp only [𝒵, 𝔃]; omega
            rw [hsp, 𝔂 (by simp), ih]; ring
        rw [hstep m]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 20) m]
      linarith
    calc ∏ f ∈ IrredLe p m, U f
        ≤ 𝒞 (𝒜 m + 𝒞 C + 23) :=
          hprod_exp.trans (𝓃.mpr (by linarith))
      _ = 𝒞 (𝒞 C + 23) * 𝒞 (𝒜 m) := by rw [← 𝓅]; congr 1; ring
      _ = 𝒞 (𝒞 C + 23) * (m               : ℝ) := by rw [𝓂 hm_rpos]
  -- Combine all steps
  have hmain : ∑ D ∈ S, 1 / normP p D ≤ 𝒞 (𝒞 C + C + 23) * (m : ℝ) * 𝒞 (-C * u) := by
    calc ∑ D ∈ S, 1 / normP p D
        ≤ 𝒞 (-C * (u - 1)) * (𝒞 (𝒞 C + 23) * (m : ℝ)) := by
          rw [hwt_eq] at hrankin
          exact hrankin.trans (mul_le_mul_of_nonneg_left (heuler.trans hU_bound) (𝒭 _).le)
      _ = 𝒞 (𝒞 C + C + 23) * (m : ℝ) * 𝒞 (-C * u) := by
          calc 𝒞 (-C * (u - 1)) * (𝒞 (𝒞 C + 23) * (m : ℝ))
              = (𝒞 (-C * (u - 1)) * 𝒞 (𝒞 C + 23)) * (m : ℝ) := by ring
            _ = (𝒞 (𝒞 C + C + 23) * 𝒞 (-C * u)) * (m                      : ℝ) := by
                congr 1; rw [← 𝓅, ← 𝓅]; congr 1; ring
            _ = 𝒞 (𝒞 C + C + 23) * (m : ℝ) * 𝒞 (-C * u) := by ring
  linarith

/- Section 3.3: Lemma 9.2(b) for `ω` (`t = 3`) -/

lemma mem_normalizedFactors_of_monic_dvd {p : ℕ} [Fact p.Prime] {f D : (ZMod p)[X]}
    (hfm : f.Monic) (hfi : Irreducible f) (hDm : D.Monic) (hdvd : f ∣ D) :
    f ∈ UniqueFactorizationMonoid.normalizedFactors D := by
  rcases hdvd with ⟨Q, hQ⟩
  have hQm : Q.Monic := by
    have hlc := hDm.leadingCoeff
    rw [hQ, 𝓏, hfm.leadingCoeff, one_mul] at hlc
    exact hlc
  rw [hQ, normalizedFactors_mul_of_monic hfm hQm,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hfi, hfm.normalize_eq_self]
  exact 𝔗.mpr (Or.inl (𝖕 f))

/-- Helper: counting representations `D = B * G` where `G` is a squarefree product of `≤ 2v`
irreducibles and `B` is monic: for a fixed `D`, at most `2 ^ (omegaP D)` pairs `(B, G)`. -/
lemma card_factorizations_squarefree_le {p : ℕ} [Fact p.Prime] (D : (ZMod p)[X]) (hD : D.Monic)
    (T : Finset ((ZMod p)[X] × Finset (ZMod p)[X]))
    (hT : ∀ x ∈ T, x.1.Monic ∧ (∀ f ∈ x.2, f.Monic ∧ Irreducible f) ∧ x.1 * (∏ f ∈ x.2, f) = D) :
    T.card ≤ 2 ^ omegaP D := by
  let S := (UniqueFactorizationMonoid.normalizedFactors D).toFinset
  have hmaps : ∀ x ∈ T, x.2 ∈ S.powerset := by
    intro x hx
    rcases hT x hx with ⟨hBm, hIr, hEq⟩
    rw [𝒡]
    intro f hf
    rw [𝒧]
    have hdvd : f ∣ D := by
      rw [← hEq]
      exact (𝔴 (fun g => g) hf).trans (dvd_mul_left _ _)
    exact mem_normalizedFactors_of_monic_dvd (hIr f hf).1 (hIr f hf).2 hD hdvd
  have hinj : ∀ x₁ ∈ T, ∀ x₂ ∈ T, x₁.2 = x₂.2 → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hEq2
    rcases hT x₁ hx₁ with ⟨_, hIr1, hEq1⟩
    rcases hT x₂ hx₂ with ⟨_, _, hEq2'⟩
    have hne : (∏ f ∈ x₁.2, f) ≠ 0 := 𝓛.mpr (fun f hf => (hIr1 f hf).1.ne_zero)
    have hB : x₁.1 = x₂.1 := mul_right_cancel₀ hne (hEq1.trans (hEq2 ▸ hEq2').symm)
    exact Prod.ext hB hEq2
  calc T.card ≤ S.powerset.card := 𝔣 Prod.snd hmaps (fun x₁ hx₁ x₂ hx₂ h => hinj x₁ hx₁ x₂ hx₂ h)
    _ = 2 ^ omegaP D := by rw [𝕭, omegaP]

/-- Helper for Lemma 9.2(b) (`ω`): remainder term bound. -/
lemma omega_rem_le {M n m K_deg K_tot : ℕ} (i₀ : Fin 4)
    (hm : 200 ≤ m)
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    let p := p4 i₀
    let K := ⌈3 * (1 + 𝒜 m)⌉₊
    let cands (j : ℕ) : Finset ((ZMod p)[X] × (ZMod p)[X]) :=
      ((MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1)).product
        ((IrredPoly p j).filter (fun J => J.coeff 0 ≠ 0))
      |>.filter (fun BJ => (BJ.1 * BJ.2).natDegree ≤ K_deg)
    let v (j : ℕ) : ℕ := ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 ((j - 1) / 24) : ℕ) : ℝ)⌉₊
    ∑ j ∈ 𝒨 1 m, ∑ BJ ∈ cands j,
        ∑ S ∈ (IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j),
          |prob M n (fun a => BJ.1 * BJ.2 * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (BJ.1 * BJ.2 * ∏ f ∈ S, f)| ≤
      ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
  intro p K cands v
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := 𝒽.mpr hm_pos
  have hlogm_ge : (5 : ℝ) ≤ 𝒜 m := by
    have h200 : 𝒞 5 ≤ (m : ℝ) := by
      have he : 𝒞 1 < 2.72 := lt_trans 𝓌 (by norm_num)
      have h5 : 𝒞 5 = (𝒞 1) ^ 5 := by rw [← 𝒦]; norm_num
      have hlt : (2.72 : ℝ) ^ 5 < 200 := by norm_num
      have hpow : (𝒞 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (𝒭 1).le (by norm_num)
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (5 : ℝ) = 𝒜 (𝒞 5) := (𝔌 5).symm
      _ ≤ 𝒜 m := 𝒴 (𝒭 5) h200
  have hK_ge1 : 1 ≤ K := 𝒸.mpr fun h => by
    have hle : 3 * (1 + 𝒜 m) ≤ (K : ℝ) := 𝔔 _
    rw [h, 𝔡] at hle; linarith
  -- For each fixed j ∈ Icc 1 m, group by D = BJ.1 * BJ.2 * ∏ f ∈ S, f
  have hRem_j : ∀ j ∈ 𝒨 1 m,
      ∑ BJ ∈ cands j, ∑ S ∈ (IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j),
        |prob M n (fun a => BJ.1 * BJ.2 * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (BJ.1 * BJ.2 * ∏ f ∈ S, f)| ≤
      ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := by
    intro j hj
    have hjm : j ≤ m := (𝒵.mp hj).2
    let Pj := (cands j).product ((IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j))
    let toD : ((ZMod p)[X] × (ZMod p)[X]) × Finset (ZMod p)[X] → (ZMod p)[X] :=
      fun x => x.1.1 * x.1.2 * ∏ f ∈ x.2, f
    rw [← 𝔧]
    -- Group Pj by fibers of toD
    have hfiber' : ∑ x ∈ Pj, |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)| =
        ∑ D ∈ Pj.image toD, ((Pj.filter (fun x => toD x = D)).card : ℝ) *
          |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := by
      rw [← 𝔘 (g := toD) (fun x hx => 𝔐 toD hx)]
      apply 𝒠 rfl; intro D _
      calc ∑ x ∈ Pj.filter (fun x => toD x = D), |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)|
          = ∑ _x ∈ Pj.filter (fun x => toD x = D), |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := 𝒠 rfl (fun x hx => by rw [(𝒝.mp hx).2])
        _ = _ := by rw [𝓀, nsmul_eq_mul]
    change ∑ x ∈ Pj, |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)| ≤ _
    rw [hfiber']
    -- Bound fiber size: for any D ∈ Pj.image toD, fiber.card ≤ omegaP D * 2^(omegaP D) ≤ (2 * m)^7
    have hcard_fiber : ∀ D ∈ Pj.image toD, ((Pj.filter (fun x => toD x = D)).card : ℝ) ≤ (2 * m : ℝ) ^ 7 := by
      intro D hD
      rcases 𝓈.mp hD with ⟨x0, hx0, rfl⟩
      -- Bound omegaP (toD x0) ≤ K + 2 * v j
      have hx0_p := 𝒬.mp hx0
      have hx0_BJ := 𝒬.mp (𝒝.mp hx0_p.1).1
      have hB0_m : x0.1.1.Monic := (𝒝.mp hx0_BJ.1).2.1.1
      have hB0_om : omegaP x0.1.1 = K - 1 := (𝒝.mp hx0_BJ.1).2.2
      have hJ0_m : x0.1.2.Monic := (mem_IrredPoly.mp (𝒝.mp hx0_BJ.2).1).1
      have hJ0_i : Irreducible x0.1.2 := (mem_IrredPoly.mp (𝒝.mp hx0_BJ.2).1).2.2
      have hS0_p := 𝒝.mp hx0_p.2
      have hS0_ir : ∀ f ∈ x0.2, f.Monic ∧ Irreducible f := fun f hf =>
        ⟨(mem_IrredLe.mp (𝒡.mp hS0_p.1 hf)).1,
         (mem_IrredLe.mp (𝒡.mp hS0_p.1 hf)).2.2.2.1⟩
      have hG0_m : (∏ f ∈ x0.2, f).Monic := monic_prod_of_monic _ _ (fun f hf => (hS0_ir f hf).1)
      have hD_m : (toD x0).Monic := (hB0_m.mul hJ0_m).mul hG0_m
      have hom_J0 : omegaP x0.1.2 = 1 := by
        unfold omegaP
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hJ0_i, hJ0_m.normalize_eq_self]
        simp
      have hom_G0 : omegaP (∏ f ∈ x0.2, f) ≤ x0.2.card := by
        unfold omegaP
        have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ f ∈ x0.2, f) = x0.2.val := by
          rw [𝓾, 𝔮]
          exact normalizedFactors_of_monic_prod x0.2.val (fun f hf => hS0_ir f hf)
        rw [hnf]
        exact 𝔫 x0.2.val
      have hom_D_le : omegaP (toD x0) ≤ K + 2 * v j := by
        change omegaP (x0.1.1 * x0.1.2 * ∏ f ∈ x0.2, f) ≤ K + 2 * v j
        have h1 := omegaP_mul_le (hB0_m.mul hJ0_m) hG0_m
        have h2 := omegaP_mul_le hB0_m hJ0_m
        omega
      -- Count fiber elements by choosing J ∈ nf(D).toFinset and S ⊆ nf(D).toFinset
      have hfib_le : (Pj.filter (fun x => toD x = toD x0)).card ≤ omegaP (toD x0) * 2 ^ omegaP (toD x0) := by
        let nfD := (UniqueFactorizationMonoid.normalizedFactors (toD x0)).toFinset
        let mapJS : (((ZMod p)[X] × (ZMod p)[X]) × Finset (ZMod p)[X]) → (ZMod p)[X] × Finset (ZMod p)[X] :=
          fun x => (x.1.2, x.2)
        have hinj : 𝖍 mapJS (Pj.filter (fun x => toD x = toD x0)) := by
          intro x₁ hx₁ x₂ hx₂ hEq
          have h1 := (𝒝.mp hx₁).1
          have h2 := (𝒝.mp hx₂).1
          have heq1 := (𝒝.mp hx₁).2
          have heq2 := (𝒝.mp hx₂).2
          change (x₁.1.2, x₁.2) = (x₂.1.2, x₂.2) at hEq
          rcases Prod.mk.inj hEq with ⟨hJeq, hSeq⟩
          have hJ1m : x₁.1.2.Monic := (mem_IrredPoly.mp (𝒝.mp (𝒬.mp (𝒝.mp (𝒬.mp h1).1).1).2).1).1
          have hG1m : (∏ f ∈ x₁.2, f).Monic := monic_prod_of_monic _ _ (fun f hf =>
            (mem_IrredLe.mp (𝒡.mp (𝒝.mp (𝒬.mp h1).2).1 hf)).1)
          have hne : (x₁.1.2 * ∏ f ∈ x₁.2, f) ≠ 0 := (hJ1m.mul hG1m).ne_zero
          have hBeq : x₁.1.1 = x₂.1.1 := mul_right_cancel₀ hne (by
            calc x₁.1.1 * (x₁.1.2 * ∏ f ∈ x₁.2, f) = toD x₁ := (mul_assoc _ _ _).symm
              _ = toD x₂ := heq1.trans heq2.symm
              _ = x₂.1.1 * (x₁.1.2 * ∏ f ∈ x₁.2, f) := by change x₂.1.1 * x₂.1.2 * ∏ f ∈ x₂.2, f = _; rw [← hJeq, ← hSeq]; exact mul_assoc _ _ _)
          exact Prod.ext (Prod.ext hBeq hJeq) hSeq
        have hmaps : ∀ x ∈ Pj.filter (fun x => toD x = toD x0), mapJS x ∈ nfD.product nfD.powerset := by
          intro x hx
          rcases 𝒝.mp hx with ⟨hxP, hxEq⟩
          have hxp := 𝒬.mp hxP
          have hxBJ := 𝒬.mp (𝒝.mp hxp.1).1
          have hJm : x.1.2.Monic := (mem_IrredPoly.mp (𝒝.mp hxBJ.2).1).1
          have hJi : Irreducible x.1.2 := (mem_IrredPoly.mp (𝒝.mp hxBJ.2).1).2.2
          refine 𝒬.mpr ⟨?_, ?_⟩
          · rw [𝒧]
            have hdvd : x.1.2 ∣ toD x0 := by rw [← hxEq]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
            exact mem_normalizedFactors_of_monic_dvd hJm hJi hD_m hdvd
          · rw [𝒡]
            intro f hf
            rw [𝒧]
            have hfm := (mem_IrredLe.mp (𝒡.mp (𝒝.mp hxp.2).1 hf)).1
            have hfi := (mem_IrredLe.mp (𝒡.mp (𝒝.mp hxp.2).1 hf)).2.2.2.1
            have hdvd : f ∣ toD x0 := by rw [← hxEq]; exact (𝔴 (fun g => g) hf).trans (dvd_mul_left _ _)
            exact mem_normalizedFactors_of_monic_dvd hfm hfi hD_m hdvd
        calc (Pj.filter (fun x => toD x = toD x0)).card
            ≤ (nfD.product nfD.powerset).card := 𝔣 mapJS hmaps hinj
          _ = omegaP (toD x0) * 2 ^ omegaP (toD x0) := by change (nfD ×ˢ nfD.powerset).card = _; rw [Ħ, 𝕭, omegaP]
      -- Bound omegaP(D) * 2^(omegaP D) ≤ (2 * m)^7 using omegaP D ≤ K + 2*v j ≤ 7 * log m + 10
      have hom_real : (omegaP (toD x0) : ℝ) ≤ 7 * 𝒜 m + 9 := by
        have hK_lt : (K : ℝ) < 3 * (1 + 𝒜 m) + 1 := 𝓑 (by linarith)
        have hlog_max_nn : 0 ≤ 𝒜 ((max 11 ((j - 1) / 24) : ℕ) : ℝ) := 𝓨 (by exact_mod_cast (le_max_left 11 ((j - 1) / 24) |> le_trans (by omega : 1 ≤ 11)))
        have hv_lt : (v j : ℝ) < 3 / 2 + 2 * 𝒜 ((max 11 ((j - 1) / 24) : ℕ) : ℝ) + 1 := 𝓑 (by linarith)
        have hlog_max : 𝒜 ((max 11 ((j - 1) / 24) : ℕ) : ℝ) ≤ 𝒜 m := 𝒴 (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) (by exact_mod_cast (max_le (by omega) (by omega) : max 11 ((j - 1) / 24) ≤ m))
        have hom_le' : (omegaP (toD x0) : ℝ) ≤ (K : ℝ) + 2 * (v j : ℝ) := by exact_mod_cast hom_D_le
        linarith
      -- Now (omegaP D) * 2^(omegaP D) ≤ (2 * omegaP D) * 2^(omegaP D)? Even simpler: x * 2^x ≤ 3^x ≤ (2 * m)^7?
      -- Actually x ≤ 2^x for all x ≥ 0! So x * 2^x ≤ 4^x? No, 4^(7 log m) = m^(14 log 2) > m^9!
      -- Use x ≤ e^(x/10) * 10! No: omegaP D ≤ 7 log m + 9 ≤ 9 log m (since log m ≥ 5)!
      -- And 9 log m ≤ m (since log m < m/9 for m ≥ 200)!
      -- And 2^(7 log m + 9) = 512 * m^(7 log 2) ≤ 512 * m^5 ≤ 2^7 * m^6 (since 512 / 128 = 4 ≤ m)!
      have h2pow : (2 : ℝ) ^ omegaP (toD x0) ≤ 2 ^ 9 * (m : ℝ) ^ 5 := by
        have hlog2 : 𝒜 2 < 0.7 := lt_trans 𝔒 (by norm_num)
        have hrew : (2 : ℝ) ^ omegaP (toD x0) = 𝒞 ((omegaP (toD x0) : ℝ) * 𝒜 2) := by
          rw [𝒦, 𝓂 (by norm_num)]
        have hrhs : (2 : ℝ) ^ 9 * (m : ℝ) ^ 5 = 𝒞 (9 * 𝒜 2 + 5 * 𝒜 m) := by
          rw [𝓅, show (9 : ℝ) * 𝒜 2 = ((9 : ℕ) : ℝ) * 𝒜 2 by norm_num,
            show (5 : ℝ) * 𝒜 m = ((5 : ℕ) : ℝ) * 𝒜 m by norm_num, 𝒦, 𝒦, 𝓂 (by norm_num), 𝓂 hm_rpos]
        rw [hrew, hrhs]
        apply 𝓃.mpr
        nlinarith [𝔋 (by norm_num : (1 : ℝ) < 2)]
      have hom_le_m : (omegaP (toD x0) : ℝ) ≤ (m : ℝ) / 2 := by
        -- 7 log m + 9 ≤ m / 4 for m ≥ 200: since log m ≤ m / 32? Wait: log(m/200) ≤ m/200 - 1, log 200 < 6, so log m < 6 + m/200!
        have hlog_ub : 𝒜 m ≤ 6 + (m : ℝ) / 200 := by
          have h1 : 𝒜 ((m : ℝ) / 200) ≤ (m : ℝ) / 200 - 1 := 𝓊 (by positivity)
          rw [𝕌 hm_rpos.ne' (by norm_num)] at h1
          have h200 : 𝒜 200 ≤ 6 := by
            have hlt : (200 : ℝ) ≤ 𝒞 6 := by
              have hgt : (2.71 : ℝ) < 𝒞 1 := lt_trans (by norm_num) 𝔭
              have h6 : 𝒞 6 = (𝒞 1) ^ 6 := by rw [← 𝒦]; norm_num
              have hpow : (2.71 : ℝ) ^ 6 < (𝒞 1) ^ 6 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
              have hnum : (200 : ℝ) < (2.71 : ℝ) ^ 6 := by norm_num
              linarith
            calc 𝒜 200 ≤ 𝒜 (𝒞 6) := 𝒴 (by norm_num) hlt
              _ = 6 := 𝔌 6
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
    -- Verify all D ∈ Pj.image toD are monic of degree ≤ K_tot with coeff 0 ≠ 0
    have hImg_ok : ∀ D ∈ Pj.image toD, D.Monic ∧ D.natDegree ≤ K_tot ∧ D.coeff 0 ≠ 0 := by
      intro D hD
      rcases 𝓈.mp hD with ⟨x, hx, rfl⟩
      have hxp := 𝒬.mp hx
      have hxBJ := 𝒬.mp (𝒝.mp hxp.1).1
      have hB_s : IsSmooth j x.1.1 := (𝒝.mp hxBJ.1).2.1
      have hJ_m : x.1.2.Monic := (mem_IrredPoly.mp (𝒝.mp hxBJ.2).1).1
      have hJ_c0 : x.1.2.coeff 0 ≠ 0 := (𝒝.mp hxBJ.2).2
      have hBJ_deg : (x.1.1 * x.1.2).natDegree ≤ K_deg := (𝒝.mp hxp.1).2
      have hS_p := 𝒝.mp hxp.2
      have hS_sub : x.2 ⊆ IrredLe p ((j - 1) / 24) := 𝒡.mp hS_p.1
      have hG_m : (∏ f ∈ x.2, f).Monic := monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hS_sub hf)).1)
      have hG_c0 : (∏ f ∈ x.2, f).coeff 0 ≠ 0 := by
        have hprod_c0 : (∏ f ∈ x.2, f).coeff 0 = ∏ f ∈ x.2, f.coeff 0 := by
          induction x.2 using 𝔛 with
          | empty => simp
          | cons a s ha ih => rw [𝓶, 𝓶, 𝒿, ih]
        rw [hprod_c0]
        exact 𝓛.mpr (fun f hf => (mem_IrredLe.mp (hS_sub hf)).2.2.2.2)
      have hG_deg : (∏ f ∈ x.2, f).natDegree ≤ 2 * v j * ((j - 1) / 24) := by
        rw [𝓦 _ _ (fun f hf => (mem_IrredLe.mp (hS_sub hf)).1.ne_zero)]
        calc ∑ f ∈ x.2, f.natDegree
            ≤ ∑ _f ∈ x.2, ((j - 1) / 24) := 𝒢 (fun f hf => (mem_IrredLe.mp (hS_sub hf)).2.2.1)
          _ = x.2.card * ((j - 1) / 24) := by simp
          _ ≤ 2 * v j * ((j - 1) / 24) := 𝔤 _ hS_p.2
      have hv_le : v j ≤ ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ := by
        apply 𝕥
        have h1 : max 11 ((j - 1) / 24) ≤ max 11 (m / 24) := max_le_max le_rfl (𝔦 (by omega))
        have hlog : 𝒜 ((max 11 ((j - 1) / 24) : ℕ) : ℝ) ≤ 𝒜 ((max 11 (m / 24) : ℕ) : ℝ) := 𝒴 (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) (by exact_mod_cast h1)
        linarith
      refine ⟨(hB_s.1.mul hJ_m).mul hG_m, ?_, ?_⟩
      · rw [𝒼 (hB_s.1.mul hJ_m).ne_zero hG_m.ne_zero]
        have hdiv_le : (j - 1) / 24 ≤ m / 24 := 𝔦 (by omega)
        have hmul_le : 2 * v j * ((j - 1) / 24) ≤ 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) := 𝖆 (𝔎 2 hv_le) hdiv_le
        omega
      · rw [𝒿, 𝒿]
        exact mul_ne_zero (mul_ne_zero (coeff_zero_ne_of_isSmooth hB_s) hJ_c0) hG_c0
    calc ∑ D ∈ Pj.image toD, ((Pj.filter (fun x => toD x = D)).card : ℝ) *
            |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D|
        ≤ ∑ D ∈ Pj.image toD, ((2 * m : ℝ) ^ 7) * |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := 𝒢 (fun D hD => mul_le_mul_of_nonneg_right (hcard_fiber D hD) (abs_nonneg _))
      _ = ((2 * m : ℝ) ^ 7) * ∑ D ∈ Pj.image toD, |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| :=
          (𝒪 _ _ _).symm
      _ ≤ ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot :=
          mul_le_mul_of_nonneg_left (sum_abs_prob_sub_inv_norm_single_le_deltaP4 M n K_tot i₀ (Pj.image toD) hImg_ok) (by positivity)
  calc ∑ j ∈ 𝒨 1 m, ∑ BJ ∈ cands j,
          ∑ S ∈ (IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j),
            |prob M n (fun a => BJ.1 * BJ.2 * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (BJ.1 * BJ.2 * ∏ f ∈ S, f)|
      ≤ ∑ _j ∈ 𝒨 1 m, ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := 𝒢 hRem_j
    _ = (m : ℝ) * (((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot) := by
        rw [𝓀, 𝕓, 𝕉, nsmul_eq_mul]
    _ ≤ ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
        have hnn : 0 ≤ deltaP4 M n K_tot := 𝒺 (fun d _ => 𝒺 (fun c _ => deltaP4Term_nonneg M n K_tot d c))
        have hpow : (m : ℝ) * (2 * m : ℝ) ^ 7 ≤ (2 * m : ℝ) ^ 8 := by
          have : (2 * m : ℝ) ^ 8 = (2 * m : ℝ) * (2 * m : ℝ) ^ 7 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        calc (m : ℝ) * (((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot)
            = ((m : ℝ) * (2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := by ring
          _ ≤ ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := mul_le_mul_of_nonneg_right hpow hnn

/-- Lemma 9.2(b) for `f = ω` with `t = 3`:
for `m ≥ 200` and `m * log m ≤ θ * n / 40`,
`P(deg(smoothPart m A) ≤ ⌊θ n / 2⌋₊ ∧ ω(smoothPart m A) ≥ ⌈3 (1 + log m)⌉₊) ≤ C * m^(-1) + (2 * m)^8 * deltaP4 M n ⌊θ n⌋₊`. -/
lemma prob_omega_smoothPart_ge_three_le {M n m K_deg K_tot : ℕ} (i₀ : Fin 4)
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm : 200 ≤ m)
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    prob M n (fun a => (smoothPart m (A_mod (p4 i₀) a)).natDegree ≤ K_deg ∧
        ⌈3 * (1 + 𝒜 m)⌉₊ ≤ omegaP (smoothPart m (A_mod (p4 i₀) a))) ≤ 𝒞 20 / (m : ℝ) + ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
  set p := p4 i₀
  set K := ⌈3 * (1 + 𝒜 m)⌉₊
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := 𝒽.mpr hm_pos
  have hlogm_ge : (5 : ℝ) ≤ 𝒜 m := by
    have h200 : 𝒞 5 ≤ (m : ℝ) := by
      have he : 𝒞 1 < 2.72 := lt_trans 𝓌 (by norm_num)
      have h5 : 𝒞 5 = (𝒞 1) ^ 5 := by rw [← 𝒦]; norm_num
      have hlt : (2.72 : ℝ) ^ 5 < 200 := by norm_num
      have hpow : (𝒞 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (𝒭 1).le (by norm_num)
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (5 : ℝ) = 𝒜 (𝒞 5) := (𝔌 5).symm
      _ ≤ 𝒜 m := 𝒴 (𝒭 5) h200
  have hK_ge1 : 1 ≤ K := 𝒸.mpr fun h => by
    have hle : 3 * (1 + 𝒜 m) ≤ (K : ℝ) := 𝔔 _
    rw [h, 𝔡] at hle; linarith
  -- For each j ∈ Icc 1 m, define candidate pairs (B, J)
  let cands (j : ℕ) : Finset ((ZMod p)[X] × (ZMod p)[X]) :=
    ((MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1)).product
      ((IrredPoly p j).filter (fun J => J.coeff 0 ≠ 0))
    |>.filter (fun BJ => (BJ.1 * BJ.2).natDegree ≤ K_deg)
  -- Step 1: Any good `a` hits some j ∈ Icc 1 m and (B, J) ∈ cands j with B*J ∣ A and A/(B*J) ((j-1)/24)-rough
  have hcover : ∀ a ∈ sampleSpace M n,
      ((smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧ K ≤ omegaP (smoothPart m (A_mod p a))) →
      ∃ j ∈ 𝒨 1 m, ∃ BJ ∈ cands j,
        BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a) := by
    intro a _ ⟨hdeg_le, hom_ge⟩
    let A := A_mod p a
    have hAm : A.Monic := A_mod_monic p a
    -- Pick smallest j ∈ Icc 1 m with K ≤ omegaP (smoothPart j A)
    let js := (𝒨 1 m).filter (fun j => K ≤ omegaP (smoothPart j A))
    have hjs_ne : js.Nonempty := ⟨m, 𝒝.mpr ⟨𝒵.mpr ⟨hm_pos, le_rfl⟩, hom_ge⟩⟩
    let j := js.min' hjs_ne
    have hj_mem : j ∈ js := ė js hjs_ne
    have hj_Icc : j ∈ 𝒨 1 m := (𝒝.mp hj_mem).1
    have hj1 : 1 ≤ j := (𝒵.mp hj_Icc).1
    have hjm : j ≤ m := (𝒵.mp hj_Icc).2
    have hj_om : K ≤ omegaP (smoothPart j A) := (𝒝.mp hj_mem).2
    have hprev_lt : omegaP (smoothPart (j - 1) A) < K := by
      by_cases hj1' : j = 1
      · rw [hj1', Nat.sub_self]
        have h0 : smoothPart 0 A = 1 := by
          unfold smoothPart
          have hemp : (UniqueFactorizationMonoid.normalizedFactors A).filter
              (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ 0) = 0 := by
            rw [𝔲]
            intro I hI ⟨_, hle0⟩
            have hIi := UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI
            have hunit : IsUnit I := by
              rw [𝓲]
              exact (𝓹 hIi.ne_zero).trans (by simp [𝕰 hle0])
            exact hIi.not_isUnit hunit
          rw [hemp, 𝔩]
        have : omegaP (smoothPart 0 A) = 0 := by rw [h0, omegaP, UniqueFactorizationMonoid.normalizedFactors_one]; simp
        omega
      · have hj1_mem : j - 1 ∈ 𝒨 1 m := 𝒵.mpr ⟨by omega, by omega⟩
        by_contra hge
        push Not at hge
        have hmin := Ę js (j - 1) (𝒝.mpr ⟨hj1_mem, hge⟩)
        omega
    -- Partition factors of smoothPart j A into degree ≤ j - 1 and degree = j
    set S_prev := (UniqueFactorizationMonoid.normalizedFactors (smoothPart (j - 1) A)).toFinset
    set S_cur := (UniqueFactorizationMonoid.normalizedFactors (smoothPart j A)).toFinset
    set F_j := S_cur \ S_prev
    have hsub_S : S_prev ⊆ S_cur := by
      intro f hf
      rw [𝒧, normalizedFactors_smoothPart, 𝓁] at hf ⊢
      exact ⟨hf.1, hf.2.1, by omega⟩
    have hprev_card : S_prev.card < K := hprev_lt
    have hcur_card : K ≤ S_cur.card := hj_om
    have hcard_Fj : K - S_prev.card ≤ F_j.card := by
      have hsd : F_j.card = S_cur.card - S_prev.card := Ĥ hsub_S
      omega
    obtain ⟨T, hTsub, hTcard⟩ := ğ hcard_Fj
    have hTne : T.Nonempty := 𝕔.mp (by omega)
    obtain ⟨J, hJT⟩ := hTne
    let T' := T.erase J
    let nfA := UniqueFactorizationMonoid.normalizedFactors A
    let B := smoothPart (j - 1) A * ∏ f ∈ T', f ^ (nfA.count f)
    -- Verify properties of B and J
    have hJ_in_Fj : J ∈ F_j := hTsub hJT
    have hJ_cur : J ∈ S_cur := (𝓍.mp hJ_in_Fj).1
    have hJ_not_prev : J ∉ S_prev := (𝓍.mp hJ_in_Fj).2
    have hJ_nf : J ∈ nfA ∧ J.coeff 0 ≠ 0 ∧ J.natDegree ≤ j := by
      rw [𝒧, normalizedFactors_smoothPart, 𝓁] at hJ_cur
      exact ⟨hJ_cur.1, hJ_cur.2.1, hJ_cur.2.2⟩
    have hJ_deg : J.natDegree = j := by
      by_contra hne
      have hle : J.natDegree ≤ j - 1 := by omega
      apply hJ_not_prev
      rw [𝒧, normalizedFactors_smoothPart, 𝓁]
      exact ⟨hJ_nf.1, hJ_nf.2.1, hle⟩
    have hJ_mem_irred : J ∈ (IrredPoly p j).filter (fun J => J.coeff 0 ≠ 0) := by
      rw [𝒝, mem_IrredPoly]
      exact ⟨⟨monic_of_mem_normalizedFactors hJ_nf.1, hJ_deg,
        UniqueFactorizationMonoid.irreducible_of_normalized_factor J hJ_nf.1⟩, hJ_nf.2.1⟩
    have hT'_sub_Fj : T' ⊆ F_j := (𝕴 J T).trans hTsub
    have hB_monic : B.Monic :=
      (smoothPart_monic (j - 1) A).mul (monic_prod_of_monic _ _ (fun f hf => by
        have hfc := (𝓍.mp (hT'_sub_Fj hf)).1
        rw [𝒧, normalizedFactors_smoothPart, 𝓁] at hfc
        exact (monic_of_mem_normalizedFactors hfc.1).pow _))
    have hnf_prod_T' : UniqueFactorizationMonoid.normalizedFactors (∏ f ∈ T', f ^ (nfA.count f)) =
        ∑ f ∈ T', 𝒰 (nfA.count f) f := by
      have h1 : ∏ f ∈ T', f ^ (nfA.count f) = (∑ f ∈ T', 𝒰 (nfA.count f) f).prod := by
        rw [𝓯]; exact 𝒶 rfl (fun f _ => by simp)
      rw [h1]
      apply normalizedFactors_of_monic_prod
      intro I hI
      rcases 𝔅.mp hI with ⟨f, hf, hIf⟩
      rw [𝓰 hIf]
      have hfc := (𝓍.mp (hT'_sub_Fj hf)).1
      rw [𝒧, normalizedFactors_smoothPart, 𝓁] at hfc
      exact ⟨monic_of_mem_normalizedFactors hfc.1, UniqueFactorizationMonoid.irreducible_of_normalized_factor f hfc.1⟩
    have hB_nf : UniqueFactorizationMonoid.normalizedFactors B =
        UniqueFactorizationMonoid.normalizedFactors (smoothPart (j - 1) A) +
        ∑ f ∈ T', 𝒰 (nfA.count f) f := by
      rw [normalizedFactors_mul_of_monic (smoothPart_monic (j - 1) A)
        (monic_prod_of_monic _ _ (fun f hf => by
          have hfc := (𝓍.mp (hT'_sub_Fj hf)).1
          rw [𝒧, normalizedFactors_smoothPart, 𝓁] at hfc
          exact (monic_of_mem_normalizedFactors hfc.1).pow _)), hnf_prod_T']
    have hB_smooth : IsSmooth j B := by
      refine ⟨hB_monic, fun I hI => ?_⟩
      rw [hB_nf, 𝔗] at hI
      rcases hI with hI1 | hI2
      · rw [normalizedFactors_smoothPart, 𝓁] at hI1
        exact ⟨hI1.2.1, by omega⟩
      · rcases 𝔅.mp hI2 with ⟨f, hf, hIf⟩
        rw [𝓰 hIf]
        have hfc := (𝓍.mp (hT'_sub_Fj hf)).1
        rw [𝒧, normalizedFactors_smoothPart, 𝓁] at hfc
        exact hfc.2
    have hB_om : omegaP B = K - 1 := by
      unfold omegaP
      rw [hB_nf, 𝔖]
      have htoF : (∑ f ∈ T', 𝒰 (nfA.count f) f).toFinset = T' := by
        ext f
        simp only [𝒧, 𝔅, 𝖖]
        constructor
        · rintro ⟨g, hg, _, rfl⟩; exact hg
        · intro hf
          have hfc := (𝓍.mp (hT'_sub_Fj hf)).1
          rw [𝒧, normalizedFactors_smoothPart, 𝓁] at hfc
          exact ⟨f, hf, 𝔓.mpr hfc.1, rfl⟩
      rw [htoF, ģ]
      · rw [𝓬 hJT, hTcard]
        have : S_prev.card = (UniqueFactorizationMonoid.normalizedFactors (smoothPart (j - 1) A)).toFinset.card := rfl
        omega
      · rw [Ģ]
        intro f hf; exact (𝓍.mp (hT'_sub_Fj hf)).2
    have hBJ_dvd_smoothj : B * J ∣ smoothPart j A := by
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (hB_monic.mul (mem_IrredPoly.mp (𝒝.mp hJ_mem_irred).1).1).ne_zero
        (smoothPart_monic j A).ne_zero]
      rw [normalizedFactors_mul_of_monic hB_monic (mem_IrredPoly.mp (𝒝.mp hJ_mem_irred).1).1,
        hB_nf, UniqueFactorizationMonoid.normalizedFactors_irreducible
          (mem_IrredPoly.mp (𝒝.mp hJ_mem_irred).1).2.2,
        (mem_IrredPoly.mp (𝒝.mp hJ_mem_irred).1).1.normalize_eq_self, 𝓎]
      intro f
      simp only [𝕄, 𝓖, 𝖟, normalizedFactors_smoothPart]
      by_cases hf_prev : f ∈ S_prev
      · have hf_notT' : f ∉ T' := fun h => (𝓍.mp (hT'_sub_Fj h)).2 hf_prev
        have hf_neJ : f ≠ J := fun h => hJ_not_prev (h ▸ hf_prev)
        have hsum0 : ∑ g ∈ T', 𝔨 f (𝒰 (nfA.count g) g) = 0 := 𝓘 (fun g hg => by rw [𝒥, if_neg (fun (h : g = f) => hf_notT' (h ▸ hg))])
        rw [hsum0, if_neg hf_neJ, add_zero, add_zero]
        rw [𝒧, normalizedFactors_smoothPart, 𝓁] at hf_prev
        rw [𝓱 ⟨hf_prev.2.1, hf_prev.2.2⟩, 𝓱 ⟨hf_prev.2.1, by omega⟩]
      · have hprev0 : (𝖜 (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ j - 1)
            (UniqueFactorizationMonoid.normalizedFactors A)).count f = 0 :=
          𝓓.mpr (fun hmem => hf_prev (𝒧.mpr (by rw [normalizedFactors_smoothPart]; exact hmem)))
        rw [hprev0, zero_add]
        by_cases hfT' : f ∈ T'
        · have hf_neJ : f ≠ J := (𝕏.mp hfT').1
          rw [𝒻 f (fun g _ hne => by rw [𝒥, if_neg hne])
            (fun h => absurd hfT' h), 𝕊, if_neg hf_neJ, add_zero]
          have hfc := (𝓍.mp (hT'_sub_Fj hfT')).1
          rw [𝒧, normalizedFactors_smoothPart, 𝓁] at hfc
          rw [𝓱 ⟨hfc.2.1, hfc.2.2⟩]
        · have hsum0 : ∑ g ∈ T', 𝔨 f (𝒰 (nfA.count g) g) = 0 := 𝓘 (fun g hg => by rw [𝒥, if_neg (fun (h : g = f) => hfT' (h ▸ hg))])
          rw [hsum0, zero_add]
          by_cases hfJ : f = J
          · subst hfJ
            rw [if_pos rfl, 𝓱 ⟨hJ_nf.2.1, hJ_nf.2.2⟩]
            exact 𝒸.mpr (𝔓.mpr hJ_nf.1)
          · rw [if_neg hfJ]; exact 𝕘 _
    have hBJ_dvd_smoothm : B * J ∣ smoothPart m A :=
      hBJ_dvd_smoothj.trans (smoothPart_dvd_smoothPart hjm A)
    have hBJ_deg : (B * J).natDegree ≤ K_deg :=
      (𝒹 hBJ_dvd_smoothm (smoothPart_monic m A).ne_zero).trans hdeg_le
    have hB_deg : B.natDegree ≤ K_deg :=
      (𝒹 (dvd_mul_right B J) (hB_monic.mul (mem_IrredPoly.mp (𝒝.mp hJ_mem_irred).1).1).ne_zero).trans hBJ_deg
    have hBJ_dvd_A : B * J ∣ A := by
      calc B * J ∣ smoothPart m A := hBJ_dvd_smoothm
        _ ∣ A := ⟨roughPart m A, (smoothPart_mul_roughPart m hAm).symm⟩
    have hnot_dvd : ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (B * J * f ∣ A) := by
      intro f hf hdvd
      have hf_deg_lt : f.natDegree ≤ j - 1 := (mem_IrredLe.mp hf).2.2.1.trans (𝔑 _ _)
      have hfc0 : f.coeff 0 ≠ 0 := (mem_IrredLe.mp hf).2.2.2.2
      have hfm : f.Monic := (mem_IrredLe.mp hf).1
      have hfi : Irreducible f := (mem_IrredLe.mp hf).2.2.2.1
      -- Count of f in B * J * f is (count of f in smoothPart (j-1) A) + 1 = nfA.count f + 1 > nfA.count f!
      have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        ((hB_monic.mul (mem_IrredPoly.mp (𝒝.mp hJ_mem_irred).1).1).mul hfm).ne_zero hAm.ne_zero).mp hdvd
      have hcnt := 𝓎.mp hle f
      rw [normalizedFactors_mul_of_monic (hB_monic.mul (mem_IrredPoly.mp (𝒝.mp hJ_mem_irred).1).1) hfm,
        normalizedFactors_mul_of_monic hB_monic (mem_IrredPoly.mp (𝒝.mp hJ_mem_irred).1).1,
        hB_nf, UniqueFactorizationMonoid.normalizedFactors_irreducible hfi, hfm.normalize_eq_self] at hcnt
      simp only [𝕄, 𝖞, normalizedFactors_smoothPart] at hcnt
      rw [𝓱 ⟨hfc0, hf_deg_lt⟩] at hcnt
      omega
    exact ⟨j, hj_Icc, (B, J),
      𝒝.mpr ⟨𝒬.mpr ⟨𝒝.mpr ⟨mem_MonicPolyLe.mpr ⟨hB_monic, hB_deg⟩, hB_smooth, hB_om⟩, hJ_mem_irred⟩, hBJ_deg⟩,
      hBJ_dvd_A, hnot_dvd⟩
  -- Step 2: Union bound over j ∈ Icc 1 m and (B, J) ∈ cands j, then apply brun_sieve_single!
  let v (j : ℕ) : ℕ := ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 ((j - 1) / 24) : ℕ) : ℝ)⌉₊
  have hv_ok : ∀ j : ℕ, 4 * ∑ f ∈ IrredLe p ((j - 1) / 24), 1 / normP p f ≤ (2 * v j + 1 : ℝ) := by
    intro j
    by_cases hj : (j - 1) / 24 = 0
    · have hemp : IrredLe p ((j - 1) / 24) = ∅ := by
        rw [hj]; ext f; simp only [mem_IrredLe, 𝕲, iff_false]; omega
      rw [hemp, 𝕎, mul_zero]; positivity
    · have hsum := sum_inv_normP_IrredLe_le p ((j - 1) / 24) (𝒸.mpr hj)
      have hlog_le : 𝒜 (((j - 1) / 24 : ℕ) : ℝ) ≤ 𝒜 (max (11 : ℝ) (((j - 1) / 24 : ℕ) : ℝ)) := 𝒴 (𝒽.mpr (𝒸.mpr hj)) (le_max_right _ _)
      have hv_ge : (3 : ℝ) / 2 + 2 * 𝒜 ((max 11 ((j - 1) / 24) : ℕ) : ℝ) ≤ (v j : ℝ) := 𝔔 _
      have hcast : max (11 : ℝ) (((j - 1) / 24 : ℕ) : ℝ) = ((max 11 ((j - 1) / 24) : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hcast] at hlog_le
      linarith
  have hstep1 : prob M n (fun a => (smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧ K ≤ omegaP (smoothPart m (A_mod p a))) ≤
      ∑ j ∈ 𝒨 1 m, ∑ BJ ∈ cands j,
        prob M n (fun a => BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a)) := by
    calc _ ≤ prob M n (fun a => ∃ j ∈ 𝒨 1 m, ∃ BJ ∈ cands j,
              BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a)) :=
            prob_mono M n hcover
      _ ≤ ∑ j ∈ 𝒨 1 m, prob M n (fun a => ∃ BJ ∈ cands j,
              BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a)) :=
            prob_bUnion_le M n _ _
      _ ≤ _ := 𝒢 (fun j _ => prob_bUnion_le M n (cands j) _)
  -- Apply brun_sieve_single to each term
  have hsieve_all : ∑ j ∈ 𝒨 1 m, ∑ BJ ∈ cands j,
        prob M n (fun a => BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a)) ≤
      (∑ j ∈ 𝒨 1 m, ∑ BJ ∈ cands j,
        (2 / normP p (BJ.1 * BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f)) +
      (∑ j ∈ 𝒨 1 m, ∑ BJ ∈ cands j,
        ∑ S ∈ (IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j),
          |prob M n (fun a => BJ.1 * BJ.2 * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (BJ.1 * BJ.2 * ∏ f ∈ S, f)|) := by
    rw [← 𝒷]
    apply 𝒢; intro j _
    rw [← 𝒷]
    apply 𝒢; intro BJ hBJ
    have hBJm : (BJ.1 * BJ.2).Monic := by
      have hp := 𝒬.mp (𝒝.mp hBJ).1
      exact (𝒝.mp hp.1).2.1.1.mul (mem_IrredPoly.mp (𝒝.mp hp.2).1).1
    exact brun_sieve_single hM hn hBJm (IrredLe p ((j - 1) / 24)) 𝔿 (hv_ok j)
  -- Step 3: Bound Main Term ≤ exp 20 / m
  have hMain : ∑ j ∈ 𝒨 1 m, ∑ BJ ∈ cands j,
        (2 / normP p (BJ.1 * BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f) ≤ 𝒞 20 / (m : ℝ) := by
    -- For each j, ∏_{IrredLe p ((j-1)/24)} (1 - 1/normP) ≤ 2 / ((j-1)/24 + 1) ≤ 48 / j
    have hprod_j : ∀ j ∈ 𝒨 1 m,
        ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f) ≤ 48 / (j : ℝ) := by
      intro j hj
      have hj1 : 1 ≤ j := (𝒵.mp hj).1
      have h1 := prod_one_sub_inv_normP_le p ((j - 1) / 24)
      have h2 : (j : ℝ) ≤ 24 * (((j - 1) / 24 : ℕ) + 1 : ℝ) := by
        have : j ≤ 24 * ((j - 1) / 24 + 1) := by omega
        exact_mod_cast this
      have hjpos : (0 : ℝ) < j := 𝒽.mpr hj1
      have hdpos : (0 : ℝ) < (((j - 1) / 24 : ℕ) + 1 : ℝ) := by positivity
      calc _ ≤ 2 / (((j - 1) / 24 : ℕ) + 1 : ℝ) := h1
        _ ≤ 48 / (j : ℝ) := by rw [div_le_div_iff₀ hdpos hjpos]; linarith
    -- For each j, ∑_{B j-smooth, ω(B) = K-1} 1/normP B ≤ 3^{-(K-1)} * exp(3 (1 + log j) + 6)
    have hsumB_j : ∀ j ∈ 𝒨 1 m,
        ∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B ≤ 𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 3 * 𝒜 j + 11) := by
      intro j hj
      have hj1 : 1 ≤ j := (𝒵.mp hj).1
      set SB := (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1)
      have hrank : ∑ B ∈ SB, 1 / normP p B ≤
          (3 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) * ∑ B ∈ SB, (3 : ℝ) ^ omegaP B / normP p B := by
        rw [𝒪]
        apply 𝒢; intro B hB
        have hom : omegaP B = K - 1 := (𝒝.mp hB).2.2
        rw [hom, zpow_neg, zpow_natCast]
        have h3ne : ((3 : ℝ) ^ (K - 1)) ≠ 0 := by positivity
        field_simp; rfl
      -- Weighted Euler product with w_pp f 0 = 1, w_pp f k = 3 / (normP p f)^k for k ≥ 1
      let w_pp : (ZMod p)[X] → ℕ → ℝ := fun f k => if k = 0 then 1 else 3 / (normP p f) ^ k
      let U : (ZMod p)[X] → ℝ := fun f => 1 + 3 / normP p f + 6 / (normP p f) ^ 2
      have heul := sum_weighted_smooth_le_euler_prod (IrredLe p j)
        (fun f hf => ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1, (mem_IrredLe.mp hf).2.1⟩)
        SB (fun B hB => ⟨(𝒝.mp hB).2.1.1, fun f hf => mem_IrredLe_of_isSmooth (𝒝.mp hB).2.1 hf⟩)
        w_pp (fun _ _ => by simp [w_pp])
        (fun f _ k => by dsimp only [w_pp]; split_ifs <;> [norm_num; exact div_nonneg (by norm_num) (pow_nonneg (normP_nonneg f) k)])
        U (fun f hf N => by
          have h2 : (2 : ℝ) ≤ normP p f := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
          have hx0 : 0 ≤ 1 / normP p f := div_nonneg zero_le_one (normP_nonneg f)
          have hx1 : 1 / normP p f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
          have hsplit : ∑ k ∈ 𝒱 (N + 1), w_pp f k =
              1 + 3 * ∑ k ∈ 𝓐 1 (N + 1), (1 / normP p f) ^ k := by
            rw [Ĉ]
            simp only [w_pp, ↓reduceIte, add_comm (1 : ℝ)]
            congr 1
            rw [𝒪]
            refine 𝕀 (fun k _ => k + 1) ?_ ?_ ?_ ?_
            · intro k hk; rw [𝓡]; rw [𝓇] at hk; omega
            · intro a _ b _ h; omega
            · intro b hb; rw [𝓡] at hb; exact ⟨b - 1, 𝓇.mpr (by omega), by omega⟩
            · intro k _; simp [div_eq_mul_inv]
          rw [hsplit]
          -- ∑_{k=1}^N x^k ≤ x / (1 - x) ≤ x + 2 x^2 (since x ≤ 1/2)
          have hgeom : ∑ k ∈ 𝓐 1 (N + 1), (1 / normP p f) ^ k ≤
              1 / normP p f + 2 * (1 / normP p f) ^ 2 := by
            have h1 : ∑ k ∈ 𝓐 1 (N + 1), (1 / normP p f) ^ k =
                (∑ k ∈ 𝒱 (N + 1), (1 / normP p f) ^ k) - 1 := by
              rw [ĉ _ (𝔹 N)]; simp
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
        have hBs : IsSmooth j B := (𝒝.mp hB).2.1
        have hnum : (3 : ℝ) ^ omegaP B =
            ∏ f ∈ IrredLe p j, if (UniqueFactorizationMonoid.normalizedFactors B).count f = 0 then (1 : ℝ) else 3 := by
          rw [𝔶, 𝔚, one_mul, 𝓳]
          congr 1
          unfold omegaP
          congr 1
          ext f
          simp only [𝒝, 𝒧]
          constructor
          · intro hf; exact ⟨mem_IrredLe_of_isSmooth hBs hf, 𝔓.mpr hf⟩
          · rintro ⟨_, hne⟩; exact 𝔓.mp hne
        have hden : normP p B =
            ∏ f ∈ IrredLe p j, (normP p f) ^ ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
          rw [normP, natDegree_eq_sum_count_of_isSmooth hBs, ← 𝔬]
          exact 𝒶 rfl (fun f _ => by rw [normP, ← pow_mul, mul_comm])
        rw [hnum, hden, ← 𝓻]
        apply 𝒶 rfl; intro f _
        dsimp only [w_pp]
        split_ifs with h0
        · simp [h0]
        · rfl
      have hU_le : ∏ f ∈ IrredLe p j, U f ≤ 𝒞 (3 * (1 + 𝒜 j) + 6) := by
        calc ∏ f ∈ IrredLe p j, U f
            ≤ ∏ f ∈ IrredLe p j, 𝒞 (3 / normP p f + 6 / (normP p f) ^ 2) := 𝓆 (fun f _ => by
                dsimp only [U]
                have h1 : 0 ≤ 3 / normP p f := div_nonneg (by norm_num) (normP_nonneg f)
                have h2 : 0 ≤ 6 / (normP p f) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
                linarith)
                (fun f _ => by dsimp only [U]; linarith [𝓵 (3 / normP p f + 6 / (normP p f) ^ 2)])
          _ = 𝒞 (3 * ∑ f ∈ IrredLe p j, 1 / normP p f + 6 * ∑ f ∈ IrredLe p j, 1 / (normP p f) ^ 2) := by
              rw [← 𝔷, 𝒪, 𝒪, ← 𝒷]
              congr 1; apply 𝒠 rfl; intro f _; ring
          _ ≤ 𝒞 (3 * (1 + 𝒜 j) + 6) := by
              apply 𝓃.mpr
              linarith [sum_inv_normP_IrredLe_le p j hj1, sum_inv_normP_sq_IrredLe_le p j]
      have h3pow : (3 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) ≤ 𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 2) := by
        have hKge : 3 * (1 + 𝒜 m) - 1 ≤ ((K - 1 : ℕ) : ℝ) := by
          have h1 : 3 * (1 + 𝒜 m) ≤ (K : ℝ) := 𝔔 _
          rw [𝕮 hK_ge1, 𝕯]; linarith
        have hrew : (3 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) = 𝒞 (-((K - 1 : ℕ) : ℝ) * 𝒜 3) := by
          rw [zpow_neg, zpow_natCast, neg_mul, 𝖉, 𝒦, 𝓂 (by norm_num)]
        rw [hrew]
        apply 𝓃.mpr
        have hlog3 : 𝒜 3 ≤ 2 := by
          have : (3 : ℝ) ≤ 𝒞 2 := by
            have h1 := 𝓵 (2 : ℝ); linarith
          calc 𝒜 3 ≤ 𝒜 (𝒞 2) := 𝒴 (by norm_num) this
            _ = 2 := 𝔌 2
        have hlog3_pos : 0 < 𝒜 3 := 𝔋 (by norm_num)
        nlinarith
      calc ∑ B ∈ SB, 1 / normP p B
          ≤ (3 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) * 𝒞 (3 * (1 + 𝒜 j) + 6) := by
            rw [hwt_eq] at hrank
            exact hrank.trans (mul_le_mul_of_nonneg_left (heul.trans hU_le) (by positivity))
        _ ≤ 𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 2) * 𝒞 (3 * (1 + 𝒜 j) + 6) :=
            mul_le_mul_of_nonneg_right h3pow (𝒭 _).le
        _ = 𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 3 * 𝒜 j + 11) := by
            rw [← 𝓅]; congr 1; ring
    -- Sum over j ∈ Icc 1 m
    have hlog3_gt : (1.09 : ℝ) < 𝒜 3 := by
      -- e^(1.09) < 3? Use 3 > (1 + 1.09 + 1.09^2/2 + ...)? Simpler: e < 2.72 → e^(11/10) = e * e^(1/10) < 2.72 * 1.11?
      -- Even simpler: 3^10 = 59049 > 2.72^10? Actually (2.72)^10 = 22079 < 59049! Wait: e^10 < 2.72^10 = 22079.8 < 59049 = 3^10, so log 3 > 1!
      -- Even better: 3^11 = 177147 > 2.72^12 = 163355!! So 12 * log e < 11 * log 3 → log 3 > 12/11 = 1.0909!
      have he : 𝒞 1 < 2.72 := lt_trans 𝓌 (by norm_num)
      have h12 : 𝒞 12 < (3 : ℝ) ^ 11 := by
        have hpow : 𝒞 12 = (𝒞 1) ^ 12 := by rw [← 𝒦]; norm_num
        have hlt : (𝒞 1) ^ 12 < (2.72 : ℝ) ^ 12 := pow_lt_pow_left₀ he (𝒭 1).le (by norm_num)
        have hnum : (2.72 : ℝ) ^ 12 < (3 : ℝ) ^ 11 := by norm_num
        linarith
      have hlog := ļ (𝒭 12) h12
      rw [𝔌, 𝖈] at hlog
      push_cast at hlog; linarith
    calc ∑ j ∈ 𝒨 1 m, ∑ BJ ∈ cands j,
            (2 / normP p (BJ.1 * BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f)
        ≤ ∑ j ∈ 𝒨 1 m, (96 / (j : ℝ)) *
            ((∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B) *
             (∑ J ∈ IrredPoly p j, 1 / normP p J)) := by
          apply 𝒢; intro j hj
          have hsub_cands : cands j ⊆
              ((MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1)).product (IrredPoly p j) := by
            intro BJ hBJ
            have hp := 𝒬.mp (𝒝.mp hBJ).1
            exact 𝒬.mpr ⟨hp.1, (𝒝.mp hp.2).1⟩
          have h1 : ∑ BJ ∈ cands j, (2 / normP p (BJ.1 * BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f) ≤
              (96 / (j : ℝ)) * ∑ BJ ∈ cands j, (1 / normP p BJ.1) * (1 / normP p BJ.2) := by
            rw [𝒪]
            apply 𝒢; intro BJ hBJ
            have hp := 𝒬.mp (𝒝.mp hBJ).1
            have hBne : BJ.1 ≠ 0 := (𝒝.mp hp.1).2.1.1.ne_zero
            have hJne : BJ.2 ≠ 0 := (mem_IrredPoly.mp (𝒝.mp hp.2).1).1.ne_zero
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
            rw [ċ, ← 𝔧]
            exact 𝒩 hsub_cands
              (fun BJ _ _ => mul_nonneg (div_nonneg zero_le_one (normP_nonneg _)) (div_nonneg zero_le_one (normP_nonneg _)))
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ ∑ j ∈ 𝒨 1 m, (96 / ((j : ℝ) ^ 2)) * 𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 3 * 𝒜 j + 11) := by
          apply 𝒢; intro j hj
          have hJ_le := sum_inv_normP_IrredPoly_le p j (𝒵.mp hj).1
          have hB_le := hsumB_j j hj
          have hB_nn : 0 ≤ ∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B := 𝒺 (fun B _ => div_nonneg zero_le_one (normP_nonneg B))
          have hJ_nn : 0 ≤ ∑ J ∈ IrredPoly p j, 1 / normP p J := 𝒺 (fun J _ => div_nonneg zero_le_one (normP_nonneg J))
          have hmul : (∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B) *
              (∑ J ∈ IrredPoly p j, 1 / normP p J) ≤ 𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 3 * 𝒜 j + 11) * (1 / (j : ℝ)) :=
            mul_le_mul hB_le hJ_le hJ_nn (𝒭 _).le
          have hrew : (96 / (j : ℝ)) * (𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 3 * 𝒜 j + 11) * (1 / (j : ℝ))) =
              (96 / ((j : ℝ) ^ 2)) * 𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 3 * 𝒜 j + 11) := by ring
          linarith [mul_le_mul_of_nonneg_left hmul (show 0 ≤ 96 / (j : ℝ) by positivity)]
      _ ≤ ∑ j ∈ 𝒨 1 m, (96 * (m          : ℝ)) * 𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 11) := by
          apply 𝒢; intro j hj
          have hj1 : 1 ≤ j := (𝒵.mp hj).1
          have hjm : j ≤ m := (𝒵.mp hj).2
          have hjpos : (0 : ℝ) < j := 𝒽.mpr hj1
          have hexp_j : 𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 3 * 𝒜 j + 11) =
              ((j : ℝ) ^ 3) * 𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 11) := by
            have h1 : 𝒞 (3 * 𝒜 j) = (j : ℝ) ^ 3 := by
              rw [show (3 : ℝ) * 𝒜 j = ((3 : ℕ) : ℝ) * 𝒜 j by norm_num, 𝒦, 𝓂 hjpos]
            rw [← h1, ← 𝓅]; congr 1; ring
          rw [hexp_j]
          have hsimp : (96 / (j : ℝ) ^ 2) * ((j : ℝ) ^ 3 * 𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 11)) =
              (96 * (j : ℝ)) * 𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 11) := by field_simp
          rw [hsimp]
          have hjm_r : (j : ℝ) ≤ m := by exact_mod_cast hjm
          exact mul_le_mul_of_nonneg_right (by linarith) (𝒭 _).le
      _ = (96 * (m : ℝ) ^ 2) * 𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 11) := by
          rw [𝓀, 𝕓, 𝕉, nsmul_eq_mul]; ring
      _ ≤ 𝒞 20 / (m : ℝ) := by
          -- 96 * m^3 * exp(-(3 log 3)(1 + log m) + 11) ≤ exp 20 since 3 log 3 > 3.27 > 3 and 96 < exp 5!
          rw [le_div_iff₀ hm_rpos]
          have hm3 : (m : ℝ) ^ 3 = 𝒞 (3 * 𝒜 m) := by
            rw [show (3 : ℝ) * 𝒜 m = ((3 : ℕ) : ℝ) * 𝒜 m by norm_num, 𝒦, 𝓂 hm_rpos]
          have h96 : (96 : ℝ) ≤ 𝒞 5 := by
            have h2 := 𝓵 (1                   : ℝ)
            have h5 : 𝒞 5 = (𝒞 1) ^ 5 := by rw [← 𝒦]; norm_num
            -- e > 2.71 → 2.71^5 > 146 > 96
            have hgt : (2.71 : ℝ) < 𝒞 1 := lt_trans (by norm_num) 𝔭
            have hpow : (2.71 : ℝ) ^ 5 < (𝒞 1) ^ 5 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
            have hnum : (96 : ℝ) < (2.71 : ℝ) ^ 5 := by norm_num
            linarith
          calc 96 * (m : ℝ) ^ 2 * 𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 11) * (m : ℝ)
              = 96 * ((m : ℝ) ^ 3 * 𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 11)) := by ring
            _ ≤ 𝒞 5 * (𝒞 (3 * 𝒜 m) * 𝒞 (-(3 * 𝒜 3) * (1 + 𝒜 m) + 11)) := by
                rw [← hm3]; exact mul_le_mul_of_nonneg_right h96 (by positivity)
            _ = 𝒞 (5 + 3 * 𝒜 m - 3 * 𝒜 3 * (1 + 𝒜 m) + 11) := by
                rw [← 𝓅, ← 𝓅]; congr 1; ring
            _ ≤ 𝒞 20 := 𝓃.mpr (by nlinarith)
  -- Step 4: Bound Remainder Term ≤ (2 * m)^8 * deltaP4 M n K_tot
  have hRem := omega_rem_le (M := M) (n := n) (m := m) (K_deg := K_deg) (K_tot := K_tot) i₀ hm hK
  linarith

/- Section 3.4: Lemma 9.2(b) for `τ` (`tauP > m^((201/200) * log 2)`) -/

/-- Exact telescoping identity for `N ≥ 2`:
`(1 - x) * ∑_{k=2}^N (k + 1) x^k + (N + 1) x^(N + 1) = 3 x^2 + ∑_{k=3}^N x^k`. -/
lemma sum_succ_mul_pow_telescope (x : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    (1 - x) * (∑ k ∈ 𝓐 2 (N + 1), ((k + 1 : ℕ) : ℝ) * x ^ k) + ((N + 1 : ℕ) : ℝ) * x ^ (N + 1) =
      3 * x ^ 2 + ∑ k ∈ 𝓐 3 (N + 1), x ^ k := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h2 : 𝓐 2 3 = {2} := by ext k; simp
    have h3 : 𝓐 3 3 = ∅ := by simp
    rw [h2, h3]; simp only [Ć, 𝕎, add_zero]; ring
  | succ k hk ih =>
    have hsp2 : 𝓐 2 (k + 1 + 1) = insert (k + 1) (𝓐 2 (k + 1)) := by
      ext j; simp only [𝓡, 𝔃]; omega
    have hsp3 : 𝓐 3 (k + 1 + 1) = insert (k + 1) (𝓐 3 (k + 1)) := by
      ext j; simp only [𝓡, 𝔃]; omega
    rw [hsp2, 𝔂 (by simp), hsp3, 𝔂 (by simp)]
    have hpow : x ^ (k + 1 + 1) = x * x ^ (k + 1) := by rw [pow_succ']
    rw [hpow]; push_cast at ih ⊢; linarith

lemma sum_succ_mul_pow_tail_le' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ 𝓐 2 (N + 1), ((k + 1 : ℕ) : ℝ) * x ^ k ≤ 8 * x ^ 2 := by
  by_cases hN : N < 2
  · have hemp : 𝓐 2 (N + 1) = ∅ := by ext k; simp; omega
    rw [hemp, 𝕎]; positivity
  · have hN2 : 2 ≤ N := not_lt.mp hN
    have htel := sum_succ_mul_pow_telescope x hN2
    have htail_geom : ∑ k ∈ 𝓐 3 (N + 1), x ^ k ≤ x ^ 2 := by
      have hsub : ∑ k ∈ 𝓐 3 (N + 1), x ^ k =
          x ^ 3 * ∑ j ∈ 𝒱 (N - 2), x ^ j := by
        rw [𝒪]
        refine 𝕀 (fun k _ => k - 3) ?_ ?_ ?_ ?_
        · intro k hk; rw [𝓡] at hk; exact 𝓇.mpr (by omega)
        · intro a ha b hb h; rw [𝓡] at ha hb; omega
        · intro j hj; rw [𝓇] at hj; exact ⟨j + 3, 𝓡.mpr (by omega), by omega⟩
        · intro k hk; rw [𝓡] at hk; rw [← pow_add, show 3 + (k - 3) = k by omega]
      rw [hsub]
      have hgeom : ∑ j ∈ 𝒱 (N - 2), x ^ j ≤ 2 := by
        rw [geom_sum_eq (by linarith)]
        have hrew : (x ^ (N - 2) - 1) / (x - 1) = (1 - x ^ (N - 2)) / (1 - x) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
        rw [hrew, div_le_iff₀ (by linarith)]
        have hpow_nn : 0 ≤ x ^ (N - 2) := pow_nonneg hx0 _
        nlinarith
      calc x ^ 3 * ∑ j ∈ 𝒱 (N - 2), x ^ j
          ≤ x ^ 3 * 2 := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hx0 3)
        _ = (2 * x) * x ^ 2 := by ring
        _ ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
        _ = x ^ 2 := one_mul _
    have h1x : (1 / 2 : ℝ) ≤ 1 - x := by linarith
    have hrem_nn : 0 ≤ ((N + 1 : ℕ) : ℝ) * x ^ (N + 1) := by positivity
    nlinarith

/-- Lemma 9.2(b) for `τ`:
for `m ≥ 200` and `K_deg + 2 * ⌈3/2 + 2 log(max 11 (m/24))⌉₊ * (m/24) ≤ K_tot`,
`P(deg(smoothPart m A) ≤ K_deg ∧ ω(smoothPart m A) < ⌈3(1+log m)⌉₊ ∧ tauP(smoothPart m A) > m^((201/200)*log 2))`
`≤ Real.exp 15 * m^(-1/160400) + (2 * m)^7 * deltaP4 M n K_tot`. -/
lemma prob_tau_smoothPart_gt_le {M n m K_deg K_tot : ℕ} (i₀ : Fin 4)
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm : 200 ≤ m)
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    prob M n (fun a =>
        (smoothPart m (A_mod (p4 i₀) a)).natDegree ≤ K_deg ∧
        omegaP (smoothPart m (A_mod (p4 i₀) a)) < ⌈3 * (1 + 𝒜 m)⌉₊ ∧
        (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2) < (tauP (smoothPart m (A_mod (p4 i₀) a)) : ℝ)) ≤ 𝒞 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := by
  set p := p4 i₀
  set K := ⌈3 * (1 + 𝒜 m)⌉₊
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := 𝒽.mpr hm_pos
  have hlogm_ge : (5 : ℝ) ≤ 𝒜 m := by
    have h200 : 𝒞 5 ≤ (m : ℝ) := by
      have he : 𝒞 1 < 2.72 := lt_trans 𝓌 (by norm_num)
      have h5 : 𝒞 5 = (𝒞 1) ^ 5 := by rw [← 𝒦]; norm_num
      have hlt : (2.72 : ℝ) ^ 5 < 200 := by norm_num
      have hpow : (𝒞 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (𝒭 1).le (by norm_num)
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (5 : ℝ) = 𝒜 (𝒞 5) := (𝔌 5).symm
      _ ≤ 𝒜 m := 𝒴 (𝒭 5) h200
  let SB := (MonicPolyLe p K_deg).filter (fun B =>
    IsSmooth m B ∧ omegaP B < K ∧ (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2) < (tauP B : ℝ))
  let v : ℕ := ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊
  have hv_ok : 4 * ∑ f ∈ IrredLe p (m / 24), 1 / normP p f ≤ (2 * v + 1 : ℝ) := by
    have hm24 : 1 ≤ m / 24 := by omega
    have hsum := sum_inv_normP_IrredLe_le p (m / 24) hm24
    have hlog_le : 𝒜 ((m / 24 : ℕ) : ℝ) ≤ 𝒜 (max (11 : ℝ) ((m / 24 : ℕ) : ℝ)) := 𝒴 (𝒽.mpr hm24) (le_max_right _ _)
    have hv_ge : (3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m / 24) : ℕ) : ℝ) ≤ (v : ℝ) := 𝔔 _
    have hcast : max (11 : ℝ) ((m / 24 : ℕ) : ℝ) = ((max 11 (m / 24) : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast] at hlog_le
    linarith
  have hcover : ∀ a ∈ sampleSpace M n,
      ((smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧ omegaP (smoothPart m (A_mod p a)) < K ∧
        (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2) < (tauP (smoothPart m (A_mod p a)) : ℝ)) →
      ∃ B ∈ SB, B ∣ A_mod p a ∧ ∀ f ∈ IrredLe p (m / 24), ¬ (B * f ∣ A_mod p a) := by
    intro a _ ⟨hdeg, hom, htau⟩
    let A := A_mod p a
    have hAm := A_mod_monic p a
    refine ⟨smoothPart m A, 𝒝.mpr ⟨mem_MonicPolyLe.mpr ⟨smoothPart_monic m A, hdeg⟩,
      isSmooth_smoothPart m A, hom, htau⟩, ?_, ?_⟩
    · exact ⟨roughPart m A, (smoothPart_mul_roughPart m hAm).symm⟩
    · intro f hf hdvd
      rw [← smoothPart_mul_roughPart m hAm, mul_dvd_mul_iff_left (smoothPart_monic m A).ne_zero] at hdvd
      have hf_m : f ∈ IrredLe p m := by
        rcases mem_IrredLe.mp hf with ⟨h1, h2, h3, h4, h5⟩
        exact mem_IrredLe.mpr ⟨h1, h2, h3.trans (𝔑 m 24), h4, h5⟩
      exact (isRough_iff_not_dvd_IrredLe (roughPart_monic m A)).mp (isRough_roughPart m A) f hf_m hdvd
  have hstep1 : prob M n (fun a =>
        (smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧ omegaP (smoothPart m (A_mod p a)) < K ∧
        (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2) < (tauP (smoothPart m (A_mod p a)) : ℝ)) ≤
      (∑ B ∈ SB, (2 / normP p B) * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)) +
      (∑ B ∈ SB, ∑ S ∈ (IrredLe p (m / 24)).powerset.filter (fun S => S.card ≤ 2 * v),
          |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)|) := by
    rw [← 𝒷]
    calc _ ≤ ∑ B ∈ SB, prob M n (fun a => B ∣ A_mod p a ∧ ∀ f ∈ IrredLe p (m / 24), ¬ (B * f ∣ A_mod p a)) :=
            (prob_mono M n hcover).trans (prob_bUnion_le M n SB _)
      _ ≤ _ := 𝒢 (fun B hB =>
            brun_sieve_single hM hn (𝒝.mp hB).2.1.1 (IrredLe p (m / 24)) 𝔿 hv_ok)
  -- Step 2: Main term bound via Rankin's trick with t = 401/400
  have hMain : ∑ B ∈ SB, (2 / normP p B) * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) ≤ 𝒞 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
    set t : ℝ := 401 / 400
    set s : ℝ := 𝒜 t
    set α : ℝ := s / 𝒜 2
    have hlog2_pos : 0 < 𝒜 2 := 𝔋 (by norm_num)
    have hs_pos : 0 < s := 𝔋 (by norm_num)
    have hs_ge : (1 / 401 : ℝ) ≤ s := by
      have h1 := 𝓊 (show (0 : ℝ) < 400 / 401 by norm_num)
      have hneg : -𝒜 (400 / 401 : ℝ) = 𝒜 (401 / 400 : ℝ) := by rw [← 𝕨, inv_div]
      linarith
    have hα_pos : 0 < α := div_pos hs_pos hlog2_pos
    have hα_le1 : α ≤ 1 := by
      rw [div_le_one hlog2_pos]
      exact 𝒴 (by norm_num) (by norm_num)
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
      apply 𝒢; intro B hB
      have htau := (𝒝.mp hB).2.2.2
      have hpow : (m : ℝ) ^ ((201 / 200 : ℝ) * s) ≤ (tauP B : ℝ) ^ α := by
        have h1 : (m : ℝ) ^ ((201 / 200 : ℝ) * s) = ((m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2)) ^ α := by
          rw [← 𝓢 hm_rpos.le]; congr 1; simp only [α]; field_simp
        rw [h1]
        exact 𝓧 (𝒲 hm_rpos.le _) htau.le hα_pos.le
      have hge1 : 1 ≤ (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * (tauP B : ℝ) ^ α := by
        rw [𝓭 hm_rpos.le, ← div_eq_inv_mul, one_le_div (𝓋 hm_rpos _)]
        exact hpow
      have hmul := mul_le_mul_of_nonneg_right hge1 (div_nonneg zero_le_one (normP_nonneg B))
      have hrew : (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * (tauP B : ℝ) ^ α * (1 / normP p B) =
          (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * ((tauP B : ℝ) ^ α / normP p B) := by ring
      linarith
    let w_pp : (ZMod p)[X] → ℕ → ℝ := fun f k => ((k + 1 : ℕ) : ℝ) ^ α / (normP p f) ^ k
    let U : (ZMod p)[X] → ℝ := fun f => 1 + t / normP p f + 8 / (normP p f) ^ 2
    have heul := sum_weighted_smooth_le_euler_prod (IrredLe p m)
      (fun f hf => ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1, (mem_IrredLe.mp hf).2.1⟩)
      SB (fun B hB => ⟨(𝒝.mp hB).2.1.1, fun f hf => mem_IrredLe_of_isSmooth (𝒝.mp hB).2.1 hf⟩)
      w_pp (fun _ _ => by simp [w_pp])
      (fun f _ k => div_nonneg (𝒲 (by positivity) α) (pow_nonneg (normP_nonneg f) k))
      U (fun f hf N => by
        have h2 : (2 : ℝ) ≤ normP p f := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
        have hx0 : 0 ≤ 1 / normP p f := div_nonneg zero_le_one (normP_nonneg f)
        have hx1 : 1 / normP p f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
        have h2pow : ((2 : ℕ) : ℝ) ^ α = t := by
          rw [𝕠, 𝔉 (by norm_num)]
          have : 𝒜 2 * α = s := by simp only [α]; field_simp
          rw [this, 𝓂 (by norm_num)]
        -- Split range (N + 1) into {0}, {1}, and Ico 2 (N + 1)
        by_cases hN0 : N = 0
        · subst hN0
          simp only [𝕫, w_pp, U, zero_add, 𝕯, Ķ, pow_zero, div_one]
          have h1 : 0 ≤ t / normP p f := div_nonneg (by positivity) (normP_nonneg f)
          have h2' : 0 ≤ 8 / (normP p f) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
          linarith
        · have hN1 : 1 ≤ N := 𝒸.mpr hN0
          have hsp : ∑ k ∈ 𝒱 (N + 1), w_pp f k =
              w_pp f 0 + w_pp f 1 + ∑ k ∈ 𝓐 2 (N + 1), w_pp f k := by
            rw [← Ċ (w_pp f) (by omega : 2 ≤ N + 1)]
            rw [𝕧, 𝕫]
          rw [hsp]
          have hw0 : w_pp f 0 = 1 := by simp [w_pp]
          have hw1 : w_pp f 1 = t / normP p f := by
            dsimp only [w_pp]; rw [pow_one]; norm_num; rw [show (2 : ℝ) ^ α = t by exact_mod_cast h2pow]
          have htail_le : ∑ k ∈ 𝓐 2 (N + 1), w_pp f k ≤ 8 / (normP p f) ^ 2 := by
            calc ∑ k ∈ 𝓐 2 (N + 1), w_pp f k
                ≤ ∑ k ∈ 𝓐 2 (N + 1), ((k + 1 : ℕ) : ℝ) * (1 / normP p f) ^ k := by
                  apply 𝒢; intro k _
                  dsimp only [w_pp]
                  rw [one_div_pow, div_eq_mul_inv, div_eq_mul_inv, one_mul]
                  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (pow_nonneg (normP_nonneg f) k))
                  have hge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast 𝔹 k
                  calc ((k + 1 : ℕ) : ℝ) ^ α ≤ ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ) := 𝒳 hge1 hα_le1
                    _ = ((k + 1 : ℕ) : ℝ) := 𝔀 _
              _ ≤ 8 * (1 / normP p f) ^ 2 := sum_succ_mul_pow_tail_le' hx0 hx1 N
              _ = 8 / (normP p f) ^ 2 := by ring
          dsimp only [U]
          linarith)
    have hwt_eq : ∑ B ∈ SB, ((tauP B : ℝ) ^ α) / normP p B =
        ∑ B ∈ SB, ∏ f ∈ IrredLe p m, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
      apply 𝒠 rfl; intro B hB
      have hBs : IsSmooth m B := (𝒝.mp hB).2.1
      have htau_prod : (tauP B : ℝ) = ∏ f ∈ IrredLe p m, (((UniqueFactorizationMonoid.normalizedFactors B).count f + 1 : ℕ) : ℝ) := by
        unfold tauP
        rw [𝕦]
        apply 𝕅
        · intro f hf; exact mem_IrredLe_of_isSmooth hBs (𝒧.mp hf)
        · intro f _ hf
          simp [𝓓.mpr (mt 𝒧.mpr hf)]
      have hnum : (tauP B : ℝ) ^ α =
          ∏ f ∈ IrredLe p m, (((UniqueFactorizationMonoid.normalizedFactors B).count f + 1 : ℕ) : ℝ) ^ α := by
        rw [htau_prod, ľ _ _ (fun f _ => by positivity)]
      have hden : normP p B =
          ∏ f ∈ IrredLe p m, (normP p f) ^ ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
        rw [normP, natDegree_eq_sum_count_of_isSmooth hBs, ← 𝔬]
        exact 𝒶 rfl (fun f _ => by rw [normP, ← pow_mul, mul_comm])
      rw [hnum, hden, ← 𝓻]
    have hU_le : ∏ f ∈ IrredLe p m, U f ≤ 𝒞 (t + 8) * (m : ℝ) ^ t := by
      calc ∏ f ∈ IrredLe p m, U f
          ≤ ∏ f ∈ IrredLe p m, 𝒞 (t / normP p f + 8 / (normP p f) ^ 2) := 𝓆 (fun f _ => by
              dsimp only [U]
              have h1 : 0 ≤ t / normP p f := div_nonneg (by positivity) (normP_nonneg f)
              have h2 : 0 ≤ 8 / (normP p f) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
              linarith)
              (fun f _ => by dsimp only [U]; linarith [𝓵 (t / normP p f + 8 / (normP p f) ^ 2)])
        _ = 𝒞 (t * ∑ f ∈ IrredLe p m, 1 / normP p f + 8 * ∑ f ∈ IrredLe p m, 1 / (normP p f) ^ 2) := by
            rw [← 𝔷, 𝒪, 𝒪, ← 𝒷]
            congr 1; apply 𝒠 rfl; intro f _; ring
        _ ≤ 𝒞 (t * (1 + 𝒜 m) + 8) := by
            apply 𝓃.mpr
            have h1 := sum_inv_normP_IrredLe_le p m hm_pos
            have h2 := sum_inv_normP_sq_IrredLe_le p m
            have htpos : (0 : ℝ) < t := by positivity
            nlinarith
        _ = 𝒞 (t + 8) * (m        : ℝ) ^ t := by
            rw [𝔉 hm_rpos, ← 𝓅]; congr 1; ring
    have h96 : (96 : ℝ) ≤ 𝒞 5 := by
      have h5 : 𝒞 5 = (𝒞 1) ^ 5 := by rw [← 𝒦]; norm_num
      have hgt : (2.71 : ℝ) < 𝒞 1 := lt_trans (by norm_num) 𝔭
      have hpow : (2.71 : ℝ) ^ 5 < (𝒞 1) ^ 5 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      have hnum : (96 : ℝ) < (2.71 : ℝ) ^ 5 := by norm_num
      linarith
    calc ∑ B ∈ SB, (2 / normP p B) * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)
        ≤ (96 / (m : ℝ)) * ∑ B ∈ SB, 1 / normP p B := by
          rw [𝒪]
          apply 𝒢; intro B _
          have hrew : (2 / normP p B) * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) =
              (2 * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)) * (1 / normP p B) := by ring
          rw [hrew]
          have h248 : 2 * (48 / (m : ℝ)) = 96 / (m : ℝ) := by ring
          exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg zero_le_one (normP_nonneg B))
      _ ≤ (96 / (m : ℝ)) * ((m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * (𝒞 (t + 8) * (m : ℝ) ^ t)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hwt_eq] at hrank
          exact hrank.trans (mul_le_mul_of_nonneg_left (heul.trans hU_le) (𝒲 hm_rpos.le _))
      _ = (96 * 𝒞 (t + 8)) * (m : ℝ) ^ (t - 1 - (201 / 200 : ℝ) * s) := by
          have hm1 : (m : ℝ) ^ (-1 : ℝ) = 1 / (m : ℝ) := by rw [𝕍, one_div]
          have hrpow : (m : ℝ) ^ (t - 1 - (201 / 200 : ℝ) * s) =
              (1 / (m : ℝ)) * (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * (m : ℝ) ^ t := by
            rw [← hm1, ← 𝓣 hm_rpos, ← 𝓣 hm_rpos]; congr 1; ring
          rw [hrpow]; ring
      _ ≤ 𝒞 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
          have hconst : 96 * 𝒞 (t + 8) ≤ 𝒞 15 := by
            calc 96 * 𝒞 (t + 8) ≤ 𝒞 5 * 𝒞 (t + 8) :=
                  mul_le_mul_of_nonneg_right h96 (𝒭 _).le
              _ = 𝒞 (5 + t + 8) := by rw [← 𝓅]; congr 1; ring
              _ ≤ 𝒞 15 := 𝓃.mpr (by norm_num [t])
          have hexp : t - 1 - (201 / 200 : ℝ) * s ≤ -(1 / 160400 : ℝ) := by
            norm_num [t]; linarith
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
          exact mul_le_mul hconst (𝒳 hm1 hexp)
            (𝒲 hm_rpos.le _) (𝒭 _).le
  -- Step 3: Remainder term ≤ (2 * m)^7 * deltaP4 M n K_tot
  have hRem : ∑ B ∈ SB, ∑ S ∈ (IrredLe p (m / 24)).powerset.filter (fun S => S.card ≤ 2 * v),
        |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)| ≤
      ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := by
    let P := SB.product ((IrredLe p (m / 24)).powerset.filter (fun S => S.card ≤ 2 * v))
    let toD : (ZMod p)[X] × Finset (ZMod p)[X] → (ZMod p)[X] := fun x => x.1 * ∏ f ∈ x.2, f
    rw [← 𝔧]
    have hfiber : ∑ x ∈ P, |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)| =
        ∑ D ∈ P.image toD, ((P.filter (fun x => toD x = D)).card : ℝ) *
          |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := by
      rw [← 𝔘 (g := toD) (fun x hx => 𝔐 toD hx)]
      apply 𝒠 rfl; intro D _
      calc ∑ x ∈ P.filter (fun x => toD x = D), |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)|
          = ∑ _x ∈ P.filter (fun x => toD x = D), |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := 𝒠 rfl (fun x hx => by rw [(𝒝.mp hx).2])
        _ = _ := by rw [𝓀, nsmul_eq_mul]
    change ∑ x ∈ P, |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)| ≤ _
    rw [hfiber]
    have hcard_fiber : ∀ D ∈ P.image toD, ((P.filter (fun x => toD x = D)).card : ℝ) ≤ (2 * m : ℝ) ^ 7 := by
      intro D hD
      rcases 𝓈.mp hD with ⟨x0, hx0, rfl⟩
      have hx0p := 𝒬.mp hx0
      have hB0m : x0.1.Monic := (𝒝.mp hx0p.1).2.1.1
      have hB0om : omegaP x0.1 < K := (𝒝.mp hx0p.1).2.2.1
      have hS0p := 𝒝.mp hx0p.2
      have hS0ir : ∀ f ∈ x0.2, f.Monic ∧ Irreducible f := fun f hf =>
        ⟨(mem_IrredLe.mp (𝒡.mp hS0p.1 hf)).1,
         (mem_IrredLe.mp (𝒡.mp hS0p.1 hf)).2.2.2.1⟩
      have hG0m : (∏ f ∈ x0.2, f).Monic := monic_prod_of_monic _ _ (fun f hf => (hS0ir f hf).1)
      have hDm : (toD x0).Monic := hB0m.mul hG0m
      have hfib_le : (P.filter (fun x => toD x = toD x0)).card ≤ 2 ^ omegaP (toD x0) := by
        apply card_factorizations_squarefree_le (toD x0) hDm
        intro x hx
        rcases 𝒝.mp hx with ⟨hxP, hxEq⟩
        have hxp := 𝒬.mp hxP
        exact ⟨(𝒝.mp hxp.1).2.1.1,
          fun f hf => ⟨(mem_IrredLe.mp (𝒡.mp (𝒝.mp hxp.2).1 hf)).1,
                       (mem_IrredLe.mp (𝒡.mp (𝒝.mp hxp.2).1 hf)).2.2.2.1⟩,
          hxEq⟩
      have hom_G0 : omegaP (∏ f ∈ x0.2, f) ≤ x0.2.card := by
        unfold omegaP
        have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ f ∈ x0.2, f) = x0.2.val := by
          rw [𝓾, 𝔮]
          exact normalizedFactors_of_monic_prod x0.2.val (fun f hf => hS0ir f hf)
        rw [hnf]
        exact 𝔫 x0.2.val
      have hom_D_le : omegaP (toD x0) ≤ K + 2 * v := by
        change omegaP (x0.1 * ∏ f ∈ x0.2, f) ≤ K + 2 * v
        have h1 := omegaP_mul_le hB0m hG0m
        omega
      have hom_real : (omegaP (toD x0) : ℝ) ≤ 7 * 𝒜 m + 9 := by
        have hK_lt : (K : ℝ) < 3 * (1 + 𝒜 m) + 1 := 𝓑 (by linarith)
        have hlog_max_nn : 0 ≤ 𝒜 ((max 11 (m / 24) : ℕ) : ℝ) := 𝓨 (by exact_mod_cast (le_max_left 11 (m / 24) |> le_trans (by omega : 1 ≤ 11)))
        have hv_lt : (v : ℝ) < 3 / 2 + 2 * 𝒜 ((max 11 (m / 24) : ℕ) : ℝ) + 1 := 𝓑 (by linarith)
        have hlog_max : 𝒜 ((max 11 (m / 24) : ℕ) : ℝ) ≤ 𝒜 m := 𝒴 (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) (by exact_mod_cast (max_le (by omega) (by omega) : max 11 (m / 24) ≤ m))
        have hom_le' : (omegaP (toD x0) : ℝ) ≤ (K : ℝ) + 2 * (v : ℝ) := by exact_mod_cast hom_D_le
        linarith
      have h2pow : (2 : ℝ) ^ omegaP (toD x0) ≤ 2 ^ 9 * (m : ℝ) ^ 5 := by
        have hlog2 : 𝒜 2 < 0.7 := lt_trans 𝔒 (by norm_num)
        have hrew : (2 : ℝ) ^ omegaP (toD x0) = 𝒞 ((omegaP (toD x0) : ℝ) * 𝒜 2) := by
          rw [𝒦, 𝓂 (by norm_num)]
        have hrhs : (2 : ℝ) ^ 9 * (m : ℝ) ^ 5 = 𝒞 (9 * 𝒜 2 + 5 * 𝒜 m) := by
          rw [𝓅, show (9 : ℝ) * 𝒜 2 = ((9 : ℕ) : ℝ) * 𝒜 2 by norm_num,
            show (5 : ℝ) * 𝒜 m = ((5 : ℕ) : ℝ) * 𝒜 m by norm_num, 𝒦, 𝒦, 𝓂 (by norm_num), 𝓂 hm_rpos]
        rw [hrew, hrhs]
        apply 𝓃.mpr
        nlinarith [𝔋 (by norm_num : (1 : ℝ) < 2)]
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
      rcases 𝓈.mp hD with ⟨x, hx, rfl⟩
      have hxp := 𝒬.mp hx
      have hB_m : x.1 ∈ MonicPolyLe p K_deg := (𝒝.mp hxp.1).1
      have hB_s : IsSmooth m x.1 := (𝒝.mp hxp.1).2.1
      have hS_p := 𝒝.mp hxp.2
      have hS_sub : x.2 ⊆ IrredLe p (m / 24) := 𝒡.mp hS_p.1
      have hG_m : (∏ f ∈ x.2, f).Monic := monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hS_sub hf)).1)
      have hG_c0 : (∏ f ∈ x.2, f).coeff 0 ≠ 0 := by
        have hprod_c0 : (∏ f ∈ x.2, f).coeff 0 = ∏ f ∈ x.2, f.coeff 0 := by
          induction x.2 using 𝔛 with
          | empty => simp
          | cons a s ha ih => rw [𝓶, 𝓶, 𝒿, ih]
        rw [hprod_c0]
        exact 𝓛.mpr (fun f hf => (mem_IrredLe.mp (hS_sub hf)).2.2.2.2)
      have hG_deg : (∏ f ∈ x.2, f).natDegree ≤ 2 * v * (m / 24) := by
        rw [𝓦 _ _ (fun f hf => (mem_IrredLe.mp (hS_sub hf)).1.ne_zero)]
        calc ∑ f ∈ x.2, f.natDegree
            ≤ ∑ _f ∈ x.2, (m / 24) := 𝒢 (fun f hf => (mem_IrredLe.mp (hS_sub hf)).2.2.1)
          _ = x.2.card * (m / 24) := by simp
          _ ≤ 2 * v * (m / 24) := 𝔤 _ hS_p.2
      refine ⟨hB_s.1.mul hG_m, ?_, ?_⟩
      · rw [𝒼 hB_s.1.ne_zero hG_m.ne_zero]
        have hBdeg := (mem_MonicPolyLe.mp hB_m).2
        dsimp only [v] at hG_deg
        omega
      · rw [𝒿]
        exact mul_ne_zero (coeff_zero_ne_of_isSmooth hB_s) hG_c0
    calc ∑ D ∈ P.image toD, ((P.filter (fun x => toD x = D)).card : ℝ) *
            |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D|
        ≤ ∑ D ∈ P.image toD, ((2 * m : ℝ) ^ 7) * |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := 𝒢 (fun D hD => mul_le_mul_of_nonneg_right (hcard_fiber D hD) (abs_nonneg _))
      _ = ((2 * m : ℝ) ^ 7) * ∑ D ∈ P.image toD, |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| :=
          (𝒪 _ _ _).symm
      _ ≤ ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot :=
          mul_le_mul_of_nonneg_left (sum_abs_prob_sub_inv_norm_single_le_deltaP4 M n K_tot i₀ (P.image toD) hImg_ok) (by positivity)
  linarith



/-
# Section 3b: Dyadic Checkpoint Lemma (BSKK23 Lemma 9.3)
-/



lemma omegaP_le_of_monic_dvd {p : ℕ} [Fact p.Prime] {B C : (ZMod p)[X]}
    (hBm : B.Monic) (hCm : C.Monic) (hdvd : B ∣ C) : omegaP B ≤ omegaP C := by
  rcases hdvd with ⟨Q, hQ⟩
  have hQm : Q.Monic := by
    have hlc := hCm.leadingCoeff
    rw [hQ, 𝓏, hBm.leadingCoeff, one_mul] at hlc
    exact hlc
  unfold omegaP
  rw [hQ, normalizedFactors_mul_of_monic hBm hQm, 𝔖]
  exact 𝓥 𝔯

lemma tauP_le_of_monic_dvd {p : ℕ} [Fact p.Prime] {B C : (ZMod p)[X]}
    (hBm : B.Monic) (hCm : C.Monic) (hdvd : B ∣ C) : tauP B ≤ tauP C := by
  rw [← card_monicDivisors_eq_tauP hBm, ← card_monicDivisors_eq_tauP hCm]
  apply 𝓥
  intro D hD
  rw [mem_monicDivisors hBm] at hD
  rw [mem_monicDivisors hCm]
  exact ⟨hD.1, hD.2.trans hdvd⟩

/-- Simultaneous anatomy goodness event across all 4 primes `p ∈ {2, 3, 5, 7}` and all
smoothness cutoffs `m ∈ [m_min, m_max]`. -/
def GoodAnatomy {M n : ℕ} (m_min m_max : ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
  ∀ i : Fin 4, ∀ m : ℕ, m_min ≤ m → m ≤ m_max →
    (((smoothPart m (A_mod (p4 i) a)).natDegree : ℝ) ≤ 8 * (m : ℝ) * 𝒜 (2 * (m : ℝ))) ∧
    (omegaP (smoothPart m (A_mod (p4 i) a)) < ⌈3 * (1 + 𝒜 (2 * (m : ℝ)))⌉₊) ∧
    ((tauP (smoothPart m (A_mod (p4 i) a)) : ℝ) ≤ 2 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2))

/-- Single-checkpoint anatomy failure bound combining Lemma 9.1 and Lemma 9.2(b) (`ω` and `τ`). -/
lemma prob_bad_checkpoint_le {M n m K_deg K_tot : ℕ} (i₀ : Fin 4)
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm : 200 ≤ m)
    (hdeg_le : 4 * 𝒜 m * (m : ℝ) ≤ (K_deg : ℝ))
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    prob M n (fun a => ¬ (
        (((smoothPart m (A_mod (p4 i₀) a)).natDegree : ℝ) ≤ 4 * 𝒜 m * (m : ℝ)) ∧
        (omegaP (smoothPart m (A_mod (p4 i₀) a)) < ⌈3 * (1 + 𝒜 m)⌉₊) ∧
        ((tauP (smoothPart m (A_mod (p4 i₀) a)) : ℝ) ≤ (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2)))) ≤ 𝒞 28 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
  set p := p4 i₀
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := 𝒽.mpr hm_pos
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  have hlogm_ge : (5 : ℝ) ≤ 𝒜 m := by
    have h200 : 𝒞 5 ≤ (m : ℝ) := by
      have he : 𝒞 1 < 2.72 := lt_trans 𝓌 (by norm_num)
      have h5 : 𝒞 5 = (𝒞 1) ^ 5 := by rw [← 𝒦]; norm_num
      have hlt : (2.72 : ℝ) ^ 5 < 200 := by norm_num
      have hpow : (𝒞 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (𝒭 1).le (by norm_num)
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (5 : ℝ) = 𝒜 (𝒞 5) := (𝔌 5).symm
      _ ≤ 𝒜 m := 𝒴 (𝒭 5) h200
  -- Split failure into 3 disjoint-cascading events
  let E1 (a : Fin n → Fin (M + 1)) : Prop :=
    4 * 𝒜 m * (m : ℝ) < ((smoothPart m (A_mod p a)).natDegree : ℝ)
  let E2 (a : Fin n → Fin (M + 1)) : Prop :=
    (smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧
      ⌈3 * (1 + 𝒜 m)⌉₊ ≤ omegaP (smoothPart m (A_mod p a))
  let E3 (a : Fin n → Fin (M + 1)) : Prop :=
    (smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧
      omegaP (smoothPart m (A_mod p a)) < ⌈3 * (1 + 𝒜 m)⌉₊ ∧
      (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2) < (tauP (smoothPart m (A_mod p a)) : ℝ)
  have hcov : ∀ a ∈ sampleSpace M n,
      ¬ ((((smoothPart m (A_mod p a)).natDegree : ℝ) ≤ 4 * 𝒜 m * (m : ℝ)) ∧
         (omegaP (smoothPart m (A_mod p a)) < ⌈3 * (1 + 𝒜 m)⌉₊) ∧
         ((tauP (smoothPart m (A_mod p a)) : ℝ) ≤ (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2))) →
      E1 a ∨ E2 a ∨ E3 a := by
    intro a _ hnot
    by_cases h1 : 4 * 𝒜 m * (m : ℝ) < ((smoothPart m (A_mod p a)).natDegree : ℝ)
    · exact Or.inl h1
    · push Not at h1
      have hdegK : (smoothPart m (A_mod p a)).natDegree ≤ K_deg := by
        exact_mod_cast h1.trans hdeg_le
      by_cases h2 : ⌈3 * (1 + 𝒜 m)⌉₊ ≤ omegaP (smoothPart m (A_mod p a))
      · exact Or.inr (Or.inl ⟨hdegK, h2⟩)
      · push Not at h2
        have h3 : (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2) < (tauP (smoothPart m (A_mod p a)) : ℝ) := by
          by_contra hle; push Not at hle; exact hnot ⟨h1, h2, hle⟩
        exact Or.inr (Or.inr ⟨hdegK, h2, h3⟩)
  have hsplit : prob M n (fun a => ¬ (
        (((smoothPart m (A_mod p a)).natDegree : ℝ) ≤ 4 * 𝒜 m * (m : ℝ)) ∧
        (omegaP (smoothPart m (A_mod p a)) < ⌈3 * (1 + 𝒜 m)⌉₊) ∧
        ((tauP (smoothPart m (A_mod p a)) : ℝ) ≤ (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2)))) ≤
      prob M n E1 + prob M n E2 + prob M n E3 := by
    calc _ ≤ prob M n (fun a => E1 a ∨ (E2 a ∨ E3 a)) := prob_mono M n hcov
      _ ≤ prob M n E1 + prob M n (fun a => E2 a ∨ E3 a) := prob_union_le M n E1 (fun a => E2 a ∨ E3 a)
      _ ≤ prob M n E1 + (prob M n E2 + prob M n E3) := add_le_add le_rfl (prob_union_le M n E2 E3)
      _ = prob M n E1 + prob M n E2 + prob M n E3 := by ring
  -- Bound E1 via Lemma 9.1 with C = 1, u = 4 * log m
  have hE1 : prob M n E1 ≤ 𝒞 27 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + deltaP4 M n K_tot := by
    have h91 := prob_deg_smoothPart_gt_le (M := M) (n := n) (m := m) i₀
      (C := 1) (u := 4 * 𝒜 m) le_rfl (by have h200 : (200 : ℝ) ≤ m := 𝕷.mpr hm; linarith) (by linarith)
    have hKfloor : ⌊4 * 𝒜 m * (m : ℝ)⌋₊ ≤ K_tot := by
      have h1 : ⌊4 * 𝒜 m * (m : ℝ)⌋₊ ≤ K_deg := Nat.floor_le_of_le hdeg_le
      omega
    have hdel : deltaP4 M n ⌊4 * 𝒜 m * (m : ℝ)⌋₊ ≤ deltaP4 M n K_tot := deltaP4_mono M n hKfloor
    have hmain1 : 𝒞 (𝒞 1 + 1 + 23) * (m : ℝ) * 𝒞 (-1 * (4 * 𝒜 m)) ≤ 𝒞 27 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
      have hexp_c : 𝒞 (𝒞 1 + 1 + 23) ≤ 𝒞 27 := by
        apply 𝓃.mpr
        have he : 𝒞 1 < 3 := lt_trans 𝓌 (by norm_num)
        linarith
      have hmpow : (m : ℝ) * 𝒞 (-1 * (4 * 𝒜 m)) = (m : ℝ) ^ (-3 : ℝ) := by
        calc (m : ℝ) * 𝒞 (-1 * (4 * 𝒜 m))
            = 𝒞 (𝒜 m) * 𝒞 (-1 * (4 * 𝒜 m)) := by rw [𝓂 hm_rpos]
          _ = 𝒞 (𝒜 m * -3) := by rw [← 𝓅]; congr 1; ring
          _ = (m : ℝ) ^ (-3 : ℝ) := (𝔉 hm_rpos _).symm
      have hrpow_le : (m : ℝ) ^ (-3 : ℝ) ≤ (m : ℝ) ^ (-(1 / 160400 : ℝ)) := 𝒳 hm_ge1 (by norm_num)
      calc 𝒞 (𝒞 1 + 1 + 23) * (m : ℝ) * 𝒞 (-1 * (4 * 𝒜 m))
          = 𝒞 (𝒞 1 + 1 + 23) * ((m : ℝ) * 𝒞 (-1 * (4 * 𝒜 m))) := by ring
        _ = 𝒞 (𝒞 1 + 1 + 23) * (m               : ℝ) ^ (-3 : ℝ) := by rw [hmpow]
        _ ≤ 𝒞 27 * (m        : ℝ) ^ (-(1 / 160400 : ℝ)) :=
            mul_le_mul hexp_c hrpow_le (𝒲 hm_rpos.le _) (𝒭 _).le
    linarith
  -- Bound E2 via Lemma 9.2(b) for ω
  have hE2 : prob M n E2 ≤ 𝒞 20 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
    have h92 := prob_omega_smoothPart_ge_three_le (M := M) (n := n) (m := m) (K_deg := K_deg) (K_tot := K_tot)
      i₀ hM hn hm hK
    have hm_inv : 1 / (m : ℝ) ≤ (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
      rw [one_div, ← 𝕍]
      exact 𝒳 hm_ge1 (by norm_num)
    have hmain2 : 𝒞 20 / (m : ℝ) ≤ 𝒞 20 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hm_inv (𝒭 _).le
    linarith
  -- Bound E3 via Lemma 9.2(b) for τ
  have hE3 : prob M n E3 ≤ 𝒞 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot :=
    prob_tau_smoothPart_gt_le i₀ hM hn hm hK
  -- Clean bound for exp 27 + exp 20 + exp 15 ≤ exp 28:
  have hconst_sum' : 𝒞 27 + 𝒞 20 + 𝒞 15 ≤ 𝒞 28 := by
    have h2 : (2 : ℝ) ≤ 𝒞 1 := by linarith [𝓵 (1 : ℝ)]
    have h20 : 𝒞 20 ≤ (1 / 2 : ℝ) * 𝒞 27 := by
      have h7 : (2 : ℝ) ≤ 𝒞 7 := by linarith [𝓵 (7 : ℝ)]
      have hmul : 𝒞 20 * 𝒞 7 = 𝒞 27 := by rw [← 𝓅]; norm_num
      nlinarith [𝒭 20]
    have h15 : 𝒞 15 ≤ (1 / 2 : ℝ) * 𝒞 27 := by
      have h12 : (2 : ℝ) ≤ 𝒞 12 := by linarith [𝓵 (12 : ℝ)]
      have hmul : 𝒞 15 * 𝒞 12 = 𝒞 27 := by rw [← 𝓅]; norm_num
      nlinarith [𝒭 15]
    have h28 : 2 * 𝒞 27 ≤ 𝒞 28 := by
      have hmul : 𝒞 1 * 𝒞 27 = 𝒞 28 := by rw [← 𝓅]; norm_num
      nlinarith [𝒭 27]
    linarith
  have hdel_nn : 0 ≤ deltaP4 M n K_tot := 𝒺 (fun d _ => 𝒺 (fun c _ => deltaP4Term_nonneg M n K_tot d c))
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
    have h1 := mul_le_mul_of_nonneg_right hconst_sum' (𝒲 hm_rpos.le (-(1 / 160400 : ℝ)))
    linarith
  linarith

/-- Lemma 9.3: Dyadic checkpoint bound for `GoodAnatomy m_min m_max`. -/
lemma prob_bad_anatomy_le {M n m_min m_max K_deg K_tot : ℕ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm_min : 200 ≤ m_min) (hm_le : m_min ≤ m_max)
    (hdeg_le : 4 * 𝒜 (2 * (m_max : ℝ)) * (2 * (m_max : ℝ)) ≤ (K_deg : ℝ))
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) ≤ K_tot) :
    prob M n (fun a => ¬ GoodAnatomy (M := M) (n := n) m_min m_max a) ≤
      4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) *
        (𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) +
         3 * ((4 * m_max : ℝ) ^ 8) * deltaP4 M n K_tot) := by
  set J := Nat.log 2 (m_max / m_min) + 2
  let cp (j : ℕ) : ℕ := m_min * 2 ^ j
  have hm_min_pos : 0 < m_min := by omega
  have hcp_bounds : ∀ j ∈ 𝒱 J, m_min ≤ cp j ∧ cp j ≤ 2 * m_max := by
    intro j hj
    rw [𝓇] at hj
    constructor
    · exact Nat.le_mul_of_pos_right m_min (by positivity)
    · by_cases hj0 : j = 0
      · subst hj0; simp [cp]; omega
      · have hle : j - 1 ≤ Nat.log 2 (m_max / m_min) := by omega
        have hpow : 2 ^ (j - 1) ≤ m_max / m_min :=
          (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle).trans
            (𝕇 2 (𝕶 hm_le hm_min_pos).ne')
        have hmul : m_min * 2 ^ (j - 1) ≤ m_max := by
          calc m_min * 2 ^ (j - 1) ≤ m_min * (m_max / m_min) := 𝔎 _ hpow
            _ ≤ m_max := 𝖇 m_max m_min
        have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm]
        dsimp only [cp]; rw [h2j, ← mul_assoc, mul_comm m_min 2, mul_assoc]; omega
  -- If `¬ GoodAnatomy`, then some `(i, j)` fails its checkpoint
  have hcover : ∀ a ∈ sampleSpace M n, ¬ GoodAnatomy (M := M) (n := n) m_min m_max a →
      ∃ i : Fin 4, ∃ j ∈ 𝒱 J, ¬ (
        (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * 𝒜 (cp j) * (cp j : ℝ)) ∧
        (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + 𝒜 (cp j))⌉₊) ∧
        ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2))) := by
    intro a _ hnot
    by_contra hall
    push Not at hall
    apply hnot
    intro i m hm1 hm2
    let j := Nat.log 2 (m / m_min) + 1
    have hj_mem : j ∈ 𝒱 J := by
      rw [𝓇]
      have hdiv : m / m_min ≤ m_max / m_min := 𝔦 hm2
      have hlog : Nat.log 2 (m / m_min) ≤ Nat.log 2 (m_max / m_min) := Nat.log_mono_right hdiv
      omega
    have hm_le_cp : m ≤ cp j := by
      have hlt : m / m_min < 2 ^ j := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m / m_min)
      have h1 : m < m_min * (m / m_min + 1) := by
        have := Nat.lt_div_mul_add (a := m) hm_min_pos
        linarith [Nat.mul_comm (m / m_min) m_min]
      have h2 : m_min * (m / m_min + 1) ≤ m_min * 2 ^ j := 𝔎 _ hlt
      dsimp only [cp]; omega
    have hcp_le_2m : cp j ≤ 2 * m := by
      have hpow : 2 ^ (Nat.log 2 (m / m_min)) ≤ m / m_min := 𝕇 2 (𝕶 hm1 hm_min_pos).ne'
      have hmul : m_min * 2 ^ (Nat.log 2 (m / m_min)) ≤ m :=
        (𝔎 _ hpow).trans (𝖇 m m_min)
      dsimp only [cp, j]; rw [pow_succ, mul_comm _ 2, ← mul_assoc, mul_comm m_min 2, mul_assoc]; omega
    obtain ⟨hdeg_j, hom_j, htau_j⟩ := hall i j hj_mem
    have hdvd : smoothPart m (A_mod (p4 i) a) ∣ smoothPart (cp j) (A_mod (p4 i) a) :=
      smoothPart_dvd_smoothPart hm_le_cp _
    have hsm_m := smoothPart_monic m (A_mod (p4 i) a)
    have hsm_j := smoothPart_monic (cp j) (A_mod (p4 i) a)
    have hcp_pos : (0 : ℝ) < (cp j : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm_min_pos (hcp_bounds j hj_mem).1)
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm_min_pos hm1)
    have hcp_le_2m_r : (cp j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hcp_le_2m
    have hlog_le : 𝒜 (cp j : ℝ) ≤ 𝒜 (2 * (m : ℝ)) := 𝒴 hcp_pos hcp_le_2m_r
    have hlog_nn : 0 ≤ 𝒜 (cp j : ℝ) := 𝓨 (by exact_mod_cast (le_trans (by omega : 1 ≤ 200) (le_trans hm_min (hcp_bounds j hj_mem).1)))
    refine ⟨?_, ?_, ?_⟩
    · have h1 : ((smoothPart m (A_mod (p4 i) a)).natDegree : ℝ) ≤ ((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) := by
        exact_mod_cast 𝒹 hdvd hsm_j.ne_zero
      calc ((smoothPart m (A_mod (p4 i) a)).natDegree : ℝ)
          ≤ 4 * 𝒜 (cp j : ℝ) * (cp j : ℝ) := h1.trans hdeg_j
        _ ≤ 4 * 𝒜 (2 * (m : ℝ)) * (2 * (m : ℝ)) := by
            have hmul := mul_le_mul hlog_le hcp_le_2m_r hcp_pos.le (hlog_nn.trans hlog_le)
            linarith
        _ = 8 * (m : ℝ) * 𝒜 (2 * (m : ℝ)) := by ring
    · have h1 : omegaP (smoothPart m (A_mod (p4 i) a)) ≤ omegaP (smoothPart (cp j) (A_mod (p4 i) a)) :=
        omegaP_le_of_monic_dvd hsm_m hsm_j hdvd
      have hceil : ⌈3 * (1 + 𝒜 (cp j : ℝ))⌉₊ ≤ ⌈3 * (1 + 𝒜 (2 * (m : ℝ)))⌉₊ := 𝕥 (by linarith)
      omega
    · have h1 : (tauP (smoothPart m (A_mod (p4 i) a)) : ℝ) ≤ (tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) := by
        exact_mod_cast tauP_le_of_monic_dvd hsm_m hsm_j hdvd
      have hexp_pos : (0 : ℝ) ≤ (201 / 200 : ℝ) * 𝒜 2 := by
        have := 𝔋 (by norm_num : (1 : ℝ) < 2); positivity
      have hexp_le1 : (201 / 200 : ℝ) * 𝒜 2 ≤ 1 := by
        have hlog2 := 𝔒
        linarith
      have h2pow : (2 : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2) ≤ 2 := by
        calc (2 : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2) ≤ (2 : ℝ) ^ (1 : ℝ) := 𝒳 (by norm_num) hexp_le1
          _ = 2 := 𝔀 2
      calc (tauP (smoothPart m (A_mod (p4 i) a)) : ℝ)
          ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2) := h1.trans htau_j
        _ ≤ (2 * (m : ℝ)) ^ ((201 / 200 : ℝ) * 𝒜 2) := 𝓧 hcp_pos.le hcp_le_2m_r hexp_pos
        _ = (2 : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2) * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2) := 𝖄 (by norm_num) hm_rpos.le
        _ ≤ 2 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2) :=
            mul_le_mul_of_nonneg_right h2pow (𝒲 hm_rpos.le _)
  -- Union bound over i : Fin 4 and j ∈ Finset.range J
  have hunion : prob M n (fun a => ¬ GoodAnatomy (M := M) (n := n) m_min m_max a) ≤
      ∑ i : Fin 4, ∑ j ∈ 𝒱 J, prob M n (fun a => ¬ (
        (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * 𝒜 (cp j) * (cp j : ℝ)) ∧
        (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + 𝒜 (cp j))⌉₊) ∧
        ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2)))) := by
    calc _ ≤ prob M n (fun a => ∃ i ∈ (𝒣 : Finset (Fin 4)), ∃ j ∈ 𝒱 J, ¬ (
              (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * 𝒜 (cp j) * (cp j : ℝ)) ∧
              (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + 𝒜 (cp j))⌉₊) ∧
              ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2)))) :=
            prob_mono M n (fun a ha h => by obtain ⟨i, j, hj, hbad⟩ := hcover a ha h; exact ⟨i, 𝒤 i, j, hj, hbad⟩)
      _ ≤ ∑ i : Fin 4, prob M n (fun a => ∃ j ∈ 𝒱 J, ¬ (
              (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * 𝒜 (cp j) * (cp j : ℝ)) ∧
              (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + 𝒜 (cp j))⌉₊) ∧
              ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2)))) :=
            prob_bUnion_le M n 𝒣 _
      _ ≤ _ := 𝒢 (fun i _ => prob_bUnion_le M n (𝒱 J) _)
  -- Bound each (i, j) term using prob_bad_checkpoint_le
  have hterm : ∀ i : Fin 4, ∀ j ∈ 𝒱 J,
      prob M n (fun a => ¬ (
        (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * 𝒜 (cp j) * (cp j : ℝ)) ∧
        (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + 𝒜 (cp j))⌉₊) ∧
        ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2)))) ≤ 𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * m_max : ℝ) ^ 8) * deltaP4 M n K_tot := by
    intro i j hj
    obtain ⟨hcp_ge, hcp_le⟩ := hcp_bounds j hj
    have hcp_200 : 200 ≤ cp j := le_trans hm_min hcp_ge
    have hcp_pos : (0 : ℝ) < (cp j : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 200) hcp_200)
    have hcp_le_r : (cp j : ℝ) ≤ 2 * (m_max : ℝ) := by exact_mod_cast hcp_le
    have hdeg_j : 4 * 𝒜 (cp j : ℝ) * (cp j : ℝ) ≤ (K_deg : ℝ) := by
      have hlog_le : 𝒜 (cp j : ℝ) ≤ 𝒜 (2 * (m_max : ℝ)) := 𝒴 hcp_pos hcp_le_r
      have hlog_nn : 0 ≤ 𝒜 (cp j : ℝ) := 𝓨 (by exact_mod_cast (le_trans (by omega : 1 ≤ 200) hcp_200))
      have hmul := mul_le_mul hlog_le hcp_le_r hcp_pos.le (hlog_nn.trans hlog_le)
      linarith
    have hK_j : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (cp j / 24) : ℕ) : ℝ)⌉₊ * (cp j / 24) ≤ K_tot := by
      have hdiv : cp j / 24 ≤ 2 * m_max / 24 := 𝔦 hcp_le
      have hmax : max 11 (cp j / 24) ≤ max 11 (2 * m_max / 24) := max_le_max le_rfl hdiv
      have hceil : ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (cp j / 24) : ℕ) : ℝ)⌉₊ ≤
          ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ := by
        apply 𝕥
        have hlog : 𝒜 ((max 11 (cp j / 24) : ℕ) : ℝ) ≤ 𝒜 ((max 11 (2 * m_max / 24) : ℕ) : ℝ) := 𝒴 (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _)))
            (by exact_mod_cast hmax)
        linarith
      have hmul : 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (cp j / 24) : ℕ) : ℝ)⌉₊ * (cp j / 24) ≤
          2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) := 𝖆 (𝔎 2 hceil) hdiv
      omega
    have hcp := prob_bad_checkpoint_le (M := M) (n := n) (m := cp j) (K_deg := K_deg) (K_tot := K_tot)
      i hM hn hcp_200 hdeg_j hK_j
    have hrpow_le : (cp j : ℝ) ^ (-(1 / 160400 : ℝ)) ≤ (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) := by
      rw [𝓭 hcp_pos.le, 𝓭 (by exact_mod_cast hm_min_pos.le)]
      apply inv_anti₀ (𝓋 (by exact_mod_cast hm_min_pos) _)
      exact 𝓧 (by exact_mod_cast hm_min_pos.le) (by exact_mod_cast hcp_ge) (by norm_num)
    have hpow8 : ((2 * (cp j : ℝ)) ^ 8) ≤ (4 * (m_max : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 8
    have hdel_nn : 0 ≤ deltaP4 M n K_tot := 𝒺 (fun d _ => 𝒺 (fun c _ => deltaP4Term_nonneg M n K_tot d c))
    calc _ ≤ 𝒞 28 * (cp j : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((2 * (cp j : ℝ)) ^ 8) * deltaP4 M n K_tot := hcp
      _ ≤ 𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * (m_max : ℝ)) ^ 8) * deltaP4 M n K_tot := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hrpow_le (𝒭 _).le
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow8 (by norm_num)) hdel_nn
  calc prob M n (fun a => ¬ GoodAnatomy (M := M) (n := n) m_min m_max a)
      ≤ ∑ i : Fin 4, ∑ j ∈ 𝒱 J,
          (𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * m_max : ℝ) ^ 8) * deltaP4 M n K_tot) :=
        hunion.trans (𝒢 (fun i _ => 𝒢 (hterm i)))
    _ = 4 * (J : ℝ) * (𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * m_max : ℝ) ^ 8) * deltaP4 M n K_tot) := by
        simp [𝓀, nsmul_eq_mul]; ring



/-
# Section 4a: Fixed-Degree Divisor Bound (BSKK23 Lemma 9.4)
-/



/- ### Helper lemmas for `smoothPart` / `roughPart` factorization -/

lemma smoothPart_dvd_of_monic_dvd {p m : ℕ} [Fact p.Prime] {E A : (ZMod p)[X]}
    (hEm : E.Monic) (hAm : A.Monic) (hdvd : E ∣ A) :
    smoothPart m E ∣ smoothPart m A := by
  rcases hdvd with ⟨Q, hQ⟩
  have hQm : Q.Monic := by
    have hlc := hAm.leadingCoeff
    rw [hQ, 𝓏, hEm.leadingCoeff, one_mul] at hlc
    exact hlc
  unfold smoothPart
  rw [hQ, normalizedFactors_mul_of_monic hEm hQm, 𝓺, 𝓸]
  exact dvd_mul_right _ _

lemma roughPart_dvd_of_monic_dvd {p m : ℕ} [Fact p.Prime] {E A : (ZMod p)[X]}
    (hEm : E.Monic) (hAm : A.Monic) (hdvd : E ∣ A) :
    roughPart m E ∣ roughPart m A := by
  rcases hdvd with ⟨Q, hQ⟩
  have hQm : Q.Monic := by
    have hlc := hAm.leadingCoeff
    rw [hQ, 𝓏, hEm.leadingCoeff, one_mul] at hlc
    exact hlc
  unfold roughPart
  rw [hQ, normalizedFactors_mul_of_monic hEm hQm, 𝓺, 𝓸]
  exact dvd_mul_right _ _

lemma smoothPart_mul_of_isSmooth_isRough {p m : ℕ} [Fact p.Prime] {B E : (ZMod p)[X]}
    (hB : IsSmooth m B) (hE : IsRough m E) :
    smoothPart m (B * E) = B ∧ roughPart m (B * E) = E := by
  have hsm : smoothPart m (B * E) = smoothPart m B * smoothPart m E := by
    unfold smoothPart
    rw [normalizedFactors_mul_of_monic hB.1 hE.1, 𝓺, 𝓸]
  have hr : roughPart m (B * E) = roughPart m B * roughPart m E := by
    unfold roughPart
    rw [normalizedFactors_mul_of_monic hB.1 hE.1, 𝓺, 𝓸]
  have hsmE : smoothPart m E = 1 := by
    unfold smoothPart
    have h0 : (UniqueFactorizationMonoid.normalizedFactors E).filter
        (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m) = 0 :=
      𝔲.mpr (fun I hI h => hE.2 I hI h)
    rw [h0, 𝔩]
  have hrB : roughPart m B = 1 := by
    unfold roughPart
    have h0 : (UniqueFactorizationMonoid.normalizedFactors B).filter
        (fun I => ¬ (I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)) = 0 :=
      𝔲.mpr (fun I hI hnot => hnot (hB.2 I hI))
    rw [h0, 𝔩]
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
  rw [hQ, 𝒿, hE0, zero_mul]

/-- Bound `∑ B ∈ S, 1 / normP p B ≤ exp 3 * m` for any finset `S` of `m`-smooth monic polynomials. -/
lemma sum_inv_normP_smooth_le {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (S : Finset (ZMod p)[X]) (hS : ∀ B ∈ S, IsSmooth m B) :
    ∑ B ∈ S, 1 / normP p B ≤ 𝒞 3 * (m : ℝ) := by
  have heul := sum_inv_normP_le_euler_prod (IrredLe p m)
    (fun f hf => ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1, (mem_IrredLe.mp hf).2.1⟩)
    S (fun B hB => ⟨(hS B hB).1, fun f hf => mem_IrredLe_of_isSmooth (hS B hB) hf⟩)
  have hm_rpos : (0 : ℝ) < m := 𝒽.mpr hm
  have hprod_inv : (∏ f ∈ IrredLe p m, (1 - 1 / normP p f))⁻¹ ≤ 𝒞 3 * (m : ℝ) := by
    rw [← 𝓴]
    have hpt : ∀ f ∈ IrredLe p m, (1 - 1 / normP p f)⁻¹ ≤ 𝒞 (1 / normP p f + 2 / (normP p f) ^ 2) := by
      intro f hf
      set x := 1 / normP p f
      have h2 : (2 : ℝ) ≤ normP p f := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
      have hx0 : 0 ≤ x := div_nonneg zero_le_one (normP_nonneg f)
      have hx1 : x ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
      have h1x : 0 < 1 - x := by linarith
      rw [← 𝓂 (inv_pos.mpr h1x)]
      apply 𝓃.mpr
      have hlog : 𝒜 (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := 𝓊 (inv_pos.mpr h1x)
      have halg : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
        rw [inv_eq_one_div]
        have h1 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
        rw [h1, div_le_iff₀ h1x]
        nlinarith
      have hsq : 2 * x ^ 2 = 2 / (normP p f) ^ 2 := by simp [x]; ring
      linarith
    calc ∏ f ∈ IrredLe p m, (1 - 1 / normP p f)⁻¹
        ≤ ∏ f ∈ IrredLe p m, 𝒞 (1 / normP p f + 2 / (normP p f) ^ 2) := 𝓆 (fun f hf => inv_nonneg.mpr (by
            have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
            have : 1 / normP p f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
            linarith)) hpt
      _ = 𝒞 (∑ f ∈ IrredLe p m, 1 / normP p f + 2 * ∑ f ∈ IrredLe p m, 1 / (normP p f) ^ 2) := by
          rw [← 𝔷, 𝒪, ← 𝒷]
          congr 1; apply 𝒠 rfl; intro f _; ring
      _ ≤ 𝒞 ((1 + 𝒜 m) + 2) := by
          apply 𝓃.mpr
          linarith [sum_inv_normP_IrredLe_le p m hm, sum_inv_normP_sq_IrredLe_le p m]
      _ = 𝒞 3 * 𝒞 (𝒜 m) := by rw [← 𝓅]; congr 1; ring
      _ = 𝒞 3 * (m        : ℝ) := by rw [𝓂 hm_rpos]
  exact heul.trans hprod_inv

/- ### Single-prime main term bound for Lemma 9.4 -/

lemma single_prime_divisor_main_le {p m K_deg k_i v : ℕ} [Fact p.Prime]
    (hm : 200 ≤ m)
    (hv : 4 * ∑ f ∈ IrredLe p (m / 24), 1 / normP p f ≤ (2 * v + 1 : ℝ))
    (hdeg_room : K_deg + 2 * v * (m / 24) ≤ k_i)
    (SB : Finset (ZMod p)[X])
    (hSB : ∀ B ∈ SB, IsSmooth m B ∧ B.natDegree ≤ K_deg ∧
      (tauP B : ℝ) ≤ 2 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2))
    (SE : (ZMod p)[X] → Finset (ZMod p)[X])
    (hSE : ∀ B ∈ SB, ∀ E ∈ SE B, IsRough m E ∧
      ∃ E' ∈ monicDivisors B, E'.natDegree + E.natDegree = k_i) :
    (2 * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)) *
      (∑ x ∈ SB.sigma SE, 1 / normP p (x.1 * x.2)) ≤ 𝒞 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1) := by
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := 𝒽.mpr hm_pos
  have hprod_le : ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) ≤ 48 / (m : ℝ) := by
    have h1 := prod_one_sub_inv_normP_le p (m / 24)
    have h2 : (m : ℝ) ≤ 24 * ((m / 24 : ℕ) + 1 : ℝ) := by
      have : m ≤ 24 * (m / 24 + 1) := by omega
      exact_mod_cast this
    calc _ ≤ 2 / ((m / 24 : ℕ) + 1 : ℝ) := h1
      _ ≤ 48 / (m : ℝ) := by rw [div_le_div_iff₀ (by positivity) hm_rpos]; linarith
  have hprod_nn : 0 ≤ ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) := 𝓙 (fun f hf => by
      have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
      have : 1 / normP p f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
      linarith)
  -- For each B ∈ SB, bound ∑ E ∈ SE B, 1 / normP p E ≤ 192 * m^((201/200)*log 2 - 1)
  have hsumE : ∀ B ∈ SB, ∑ E ∈ SE B, 1 / normP p E ≤
      192 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1) := by
    intro B hB
    have hB_s := (hSB B hB).1
    have hB_deg := (hSB B hB).2.1
    have hB_tau := (hSB B hB).2.2
    let U := (monicDivisors B).biUnion (fun E' => (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)))
    have hsub : SE B ⊆ U := by
      intro E hE
      obtain ⟨hEr, E', hE'div, hdeg_eq⟩ := hSE B hB E hE
      refine 𝔏.mpr ⟨E', hE'div, 𝒝.mpr ⟨?_, isRough_mono (𝔑 m 24) hEr⟩⟩
      exact mem_MonicPoly.mpr ⟨hEr.1, by omega⟩
    have hsumU : ∑ E ∈ SE B, 1 / normP p E ≤
        ∑ E' ∈ monicDivisors B, ∑ E ∈ (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)), 1 / normP p E := by
      refine (𝒩 hsub (fun E _ _ => div_nonneg zero_le_one (normP_nonneg E))).trans ?_
      have hbi : ∀ s : Finset (ZMod p)[X], ∑ E ∈ s.biUnion (fun E' => (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24))), 1 / normP p E ≤
          ∑ E' ∈ s, ∑ E ∈ (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)), 1 / normP p E := by
        intro s; induction s using ĝ with
        | empty => simp
        | insert a s ha ih =>
          rw [Ĭ, 𝔂 ha]
          set A1 := (MonicPoly p (k_i - a.natDegree)).filter (IsRough (m / 24))
          set A2 := s.biUnion (fun E' => (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)))
          have hui := Ą (s₁ := A1) (s₂ := A2) (f := fun E => 1 / normP p E)
          have hnn : 0 ≤ ∑ E ∈ A1 ∩ A2, 1 / normP p E := 𝒺 (fun E _ => div_nonneg zero_le_one (normP_nonneg E))
          linarith
      exact hbi (monicDivisors B)
    have hinner : ∀ E' ∈ monicDivisors B,
        ∑ E ∈ (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)), 1 / normP p E ≤ 96 / (m : ℝ) := by
      intro E' hE'
      have hE'deg : E'.natDegree ≤ K_deg :=
        (𝒹 ((mem_monicDivisors hB_s.1).mp hE').2 hB_s.1.ne_zero).trans hB_deg
      set j := k_i - E'.natDegree
      have hj_ge : 2 * v * (m / 24) ≤ j := by omega
      have hsum_eq : ∑ E ∈ (MonicPoly p j).filter (IsRough (m / 24)), 1 / normP p E =
          (((MonicPoly p j).filter (IsRough (m / 24))).card : ℝ) / (p : ℝ) ^ j := by
        have hconst : ∑ E ∈ (MonicPoly p j).filter (IsRough (m / 24)), 1 / normP p E =
            ∑ _E ∈ (MonicPoly p j).filter (IsRough (m / 24)), (1 / (p : ℝ) ^ j) := 𝒠 rfl (fun E hE => by
            rw [normP, (mem_MonicPoly.mp (𝒝.mp hE).1).2])
        rw [hconst, 𝓀, nsmul_eq_mul, mul_one_div]
      rw [hsum_eq]
      have hcr := card_rough_MonicPoly_le hv hj_ge
      have h248 : 2 * (48 / (m : ℝ)) = 96 / (m : ℝ) := by ring
      linarith
    calc ∑ E ∈ SE B, 1 / normP p E
        ≤ ∑ _E' ∈ monicDivisors B, (96 / (m : ℝ)) := hsumU.trans (𝒢 hinner)
      _ = ((monicDivisors B).card : ℝ) * (96 / (m : ℝ)) := by rw [𝓀, nsmul_eq_mul]
      _ = (tauP B : ℝ) * (96 / (m : ℝ)) := by rw [card_monicDivisors_eq_tauP hB_s.1]
      _ ≤ (2 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2)) * (96 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hB_tau (by positivity)
      _ = 192 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1) := by
          rw [Ĵ hm_rpos, 𝔀]; ring
  -- Combine over B ∈ SB
  have hsig : ∑ x ∈ SB.sigma SE, 1 / normP p (x.1 * x.2) ≤
      (𝒞 3 * (m : ℝ)) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1)) := by
    rw [ć]
    have hsplit : ∑ B ∈ SB, ∑ E ∈ SE B, 1 / normP p (B * E) =
        ∑ B ∈ SB, (1 / normP p B) * ∑ E ∈ SE B, 1 / normP p E := by
      apply 𝒠 rfl; intro B hB
      rw [𝒪]
      apply 𝒠 rfl; intro E hE
      rw [normP_mul (hSB B hB).1.1.ne_zero (hSE B hB E hE).1.1.ne_zero, one_div_mul_one_div]
    rw [hsplit]
    calc ∑ B ∈ SB, (1 / normP p B) * ∑ E ∈ SE B, 1 / normP p E
        ≤ ∑ B ∈ SB, (1 / normP p B) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1)) := 𝒢 (fun B hB => mul_le_mul_of_nonneg_left (hsumE B hB) (div_nonneg zero_le_one (normP_nonneg B)))
      _ = (∑ B ∈ SB, 1 / normP p B) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1)) :=
          (𝕙 _ _ _).symm
      _ ≤ (𝒞 3 * (m : ℝ)) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1)) :=
          mul_le_mul_of_nonneg_right (sum_inv_normP_smooth_le hm_pos SB (fun B hB => (hSB B hB).1)) (by positivity)
  have hconst : (96 : ℝ) * 192 * 𝒞 3 ≤ 𝒞 13 := by
    have hgt : (2.71 : ℝ) < 𝒞 1 := lt_trans (by norm_num) 𝔭
    have h10 : 𝒞 10 = (𝒞 1) ^ 10 := by rw [← 𝒦]; norm_num
    have hpow : (2.71 : ℝ) ^ 10 < (𝒞 1) ^ 10 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    have hnum : (96 : ℝ) * 192 < (2.71 : ℝ) ^ 10 := by norm_num
    have h13 : 𝒞 10 * 𝒞 3 = 𝒞 13 := by rw [← 𝓅]; norm_num
    nlinarith [𝒭 3]
  have h248 : 2 * (48 / (m : ℝ)) = 96 / (m : ℝ) := by ring
  calc (2 * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)) * (∑ x ∈ SB.sigma SE, 1 / normP p (x.1 * x.2))
      ≤ (96 / (m : ℝ)) * ((𝒞 3 * (m : ℝ)) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1))) :=
        mul_le_mul (by linarith) hsig (𝒺 (fun _ _ => div_nonneg zero_le_one (normP_nonneg _))) (by positivity)
    _ = ((96 : ℝ) * 192 * 𝒞 3) * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1) := by
        field_simp
    _ ≤ 𝒞 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1) :=
        mul_le_mul_of_nonneg_right hconst (𝒲 hm_rpos.le _)

/- ### Lemma 9.4: Fixed-degree-tuple divisor probability bound under `GoodAnatomy` -/

lemma prob_good_divisor_deg_tuple_le {M n m_min m_max m k K_tot : ℕ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm200 : 200 ≤ m) (hm_lo : m_min ≤ m) (hm_hi : m ≤ m_max)
    (k_tup : Fin 4 → ℕ)
    (hk_lo : ∀ i, ⌊8 * (m : ℝ) * 𝒜 (2 * (m : ℝ))⌋₊ +
      2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ k_tup i)
    (hk_hi : ∀ i, k_tup i ≤ k)
    (hK_tot : k + ⌊8 * (m : ℝ) * 𝒜 (2 * (m : ℝ))⌋₊ +
      2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    prob M n (fun a => GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = k_tup i ∧ E ∣ A_mod (p4 i) a) ≤
      (𝒞 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1)) ^ 4 +
      ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4 * deltaP4 M n K_tot := by
  set K_deg := ⌊8 * (m : ℝ) * 𝒜 (2 * (m : ℝ))⌋₊
  set v := ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m / 24) : ℕ) : ℝ)⌉₊
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := 𝒽.mpr hm_pos
  have hv_ok : ∀ i : Fin 4, 4 * ∑ f ∈ IrredLe (p4 i) (m / 24), 1 / normP (p4 i) f ≤ (2 * v + 1 : ℝ) := by
    intro i
    have hm24 : 1 ≤ m / 24 := by omega
    have hsum := sum_inv_normP_IrredLe_le (p4 i) (m / 24) hm24
    have hlog_le : 𝒜 ((m / 24 : ℕ) : ℝ) ≤ 𝒜 ((max 11 (m / 24) : ℕ) : ℝ) := 𝒴 (𝒽.mpr hm24) (by exact_mod_cast le_max_right 11 (m / 24))
    have hv_ge : (3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m / 24) : ℕ) : ℝ) ≤ (v : ℝ) := 𝔔 _
    linarith
  -- Candidate sets per prime
  let SB (i : Fin 4) : Finset (ZMod (p4 i))[X] :=
    (MonicPolyLe (p4 i) K_deg).filter (fun B =>
      IsSmooth m B ∧
      omegaP B < ⌈3 * (1 + 𝒜 (2 * (m : ℝ)))⌉₊ ∧
      (tauP B : ℝ) ≤ 2 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2))
  let SE (i : Fin 4) (B : (ZMod (p4 i))[X]) : Finset (ZMod (p4 i))[X] :=
    (MonicPolyLe (p4 i) (k_tup i)).filter (fun E =>
      IsRough m E ∧ E.coeff 0 ≠ 0 ∧ ∃ E' ∈ monicDivisors B, E'.natDegree + E.natDegree = k_tup i)
  let C_i (i : Fin 4) : Finset (Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X]) := (SB i).sigma (SE i)
  let C : Finset ((i : Fin 4) → Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X]) := 𝒾 C_i
  -- Step 1: Any good `a` with divisors E_i of degrees k_tup i hits some x ∈ C
  have hcover : ∀ a ∈ sampleSpace M n,
      (GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = k_tup i ∧ E ∣ A_mod (p4 i) a) →
      ∃ x ∈ C, ∀ i : Fin 4, (x i).1 * (x i).2 ∣ A_mod (p4 i) a ∧
        ∀ f ∈ IrredLe (p4 i) (m / 24), ¬ ((x i).1 * (x i).2 * f ∣ A_mod (p4 i) a) := by
    intro a _ ⟨hgood, hex⟩
    choose E hEm hEc0 hEdeg hEdvd using hex
    let x : (i : Fin 4) → Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X] :=
      fun i => ⟨smoothPart m (A_mod (p4 i) a), roughPart m (E i)⟩
    refine ⟨x, 𝒯.mpr (fun i => ?_), fun i => ?_⟩
    · obtain ⟨hdeg_a, hom_a, htau_a⟩ := hgood i m hm_lo hm_hi
      have hB_deg : (smoothPart m (A_mod (p4 i) a)).natDegree ≤ K_deg := 𝔺 hdeg_a
      have hB_mem : smoothPart m (A_mod (p4 i) a) ∈ SB i :=
        𝒝.mpr ⟨mem_MonicPolyLe.mpr ⟨smoothPart_monic m _, hB_deg⟩,
          isSmooth_smoothPart m _, hom_a, htau_a⟩
      have hE_split := smoothPart_mul_roughPart m (hEm i)
      have hE'_dvd : smoothPart m (E i) ∣ smoothPart m (A_mod (p4 i) a) :=
        smoothPart_dvd_of_monic_dvd (hEm i) (A_mod_monic (p4 i) a) (hEdvd i)
      have hE'_mem : smoothPart m (E i) ∈ monicDivisors (smoothPart m (A_mod (p4 i) a)) :=
        (mem_monicDivisors (smoothPart_monic m _)).mpr ⟨smoothPart_monic m _, hE'_dvd⟩
      have hdeg_add : (smoothPart m (E i)).natDegree + (roughPart m (E i)).natDegree = k_tup i := by
        rw [← 𝒼 (smoothPart_monic m _).ne_zero (roughPart_monic m _).ne_zero,
          hE_split, hEdeg i]
      have hE''_c0 : (roughPart m (E i)).coeff 0 ≠ 0 :=
        coeff_zero_ne_of_monic_dvd (hEc0 i) ⟨smoothPart m (E i), by rw [mul_comm, hE_split]⟩
      have hE''_mem : roughPart m (E i) ∈ SE i (smoothPart m (A_mod (p4 i) a)) :=
        𝒝.mpr ⟨mem_MonicPolyLe.mpr ⟨roughPart_monic m _, by omega⟩,
          isRough_roughPart m _, hE''_c0, smoothPart m (E i), hE'_mem, hdeg_add⟩
      exact 𝓪.mpr ⟨hB_mem, hE''_mem⟩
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
          exact mem_IrredLe.mpr ⟨h1, h2, h3.trans (𝔑 m 24), h4, h5⟩
        exact (isRough_iff_not_dvd_IrredLe (roughPart_monic m _)).mp (isRough_roughPart m _) f hf_m hf_dvd
  -- Step 2: Union bound over x ∈ C and apply brun_sieve_p4
  let Pset : Finset ((i : Fin 4) → Finset (ZMod (p4 i))[X]) := 𝒾 (fun i : Fin 4 => (IrredLe (p4 i) (m / 24)).powerset.filter (fun s => s.card ≤ 2 * v))
  have hsieve : prob M n (fun a => GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = k_tup i ∧ E ∣ A_mod (p4 i) a) ≤
      (∑ x ∈ C, (16 / ∏ i, normP (p4 i) ((x i).1 * (x i).2)) *
        (∏ i, ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f))) +
      (∑ x ∈ C, ∑ S ∈ Pset,
        |prob M n (fun a => ∀ i, (x i).1 * (x i).2 * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
          1 / ∏ i, normP (p4 i) ((x i).1 * (x i).2 * ∏ f ∈ S i, f)|) := by
    rw [← 𝒷]
    calc _ ≤ ∑ x ∈ C, prob M n (fun a => ∀ i : Fin 4, (x i).1 * (x i).2 ∣ A_mod (p4 i) a ∧
              ∀ f ∈ IrredLe (p4 i) (m / 24), ¬ ((x i).1 * (x i).2 * f ∣ A_mod (p4 i) a)) :=
            (prob_mono M n hcover).trans (prob_bUnion_le M n C _)
      _ ≤ _ := 𝒢 (fun x hx => by
            have hBm : ∀ i : Fin 4, ((x i).1 * (x i).2).Monic := fun i => by
              have hxi := 𝓪.mp (𝒯.mp hx i)
              exact (𝒝.mp hxi.1).2.1.1.mul (𝒝.mp hxi.2).2.1.1
            exact brun_sieve_p4 hM hn hBm (fun i => IrredLe (p4 i) (m / 24)) (fun _ => 𝔿) hv_ok)
  -- Step 3: Main term bound via factorization across Fin 4 and single_prime_divisor_main_le
  have hMain : ∑ x ∈ C, (16 / ∏ i, normP (p4 i) ((x i).1 * (x i).2)) *
        (∏ i, ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) ≤
      (𝒞 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1)) ^ 4 := by
    have hfactor : ∑ x ∈ C, (16 / ∏ i, normP (p4 i) ((x i).1 * (x i).2)) *
          (∏ i, ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) =
        ∏ i : Fin 4, ((2 * ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) *
          ∑ y ∈ C_i i, 1 / normP (p4 i) (y.1 * y.2)) := by
      rw [𝓜, 𝓜, 𝓳, 𝓫, 𝓩]
      rw [𝔆 C_i (fun i y => 1 / normP (p4 i) (y.1 * y.2))]
      have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
      rw [h16, 𝒪]
      apply 𝒠 rfl; intro x _
      rw [𝓻, 𝔚]
      ring
    rw [hfactor]
    have hsingle : ∀ i : Fin 4,
        (2 * ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) *
          (∑ y ∈ C_i i, 1 / normP (p4 i) (y.1 * y.2)) ≤ 𝒞 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1) := by
      intro i
      exact single_prime_divisor_main_le hm200 (hv_ok i) (hk_lo i) (SB i)
        (fun B hB => ⟨(𝒝.mp hB).2.1, (mem_MonicPolyLe.mp (𝒝.mp hB).1).2,
          (𝒝.mp hB).2.2.2⟩)
        (SE i) (fun B _ E hE => ⟨(𝒝.mp hE).2.1, (𝒝.mp hE).2.2.2⟩)
    calc ∏ i : Fin 4, ((2 * ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) *
            ∑ y ∈ C_i i, 1 / normP (p4 i) (y.1 * y.2))
        ≤ ∏ _i : Fin 4, (𝒞 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1)) := 𝓆 (fun i _ => mul_nonneg
            (mul_nonneg (by norm_num) (𝓙 (fun f hf => by
              have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
              have : 1 / normP (p4 i) f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
              linarith)))
            (𝒺 (fun _ _ => div_nonneg zero_le_one (normP_nonneg _))))
            (fun i _ => hsingle i)
      _ = (𝒞 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1)) ^ 4 := by
          rw [𝓳, 𝓫, 𝓩]
  -- Step 4: Remainder term bound via fiberwise grouping and card_factorizations_squarefree_le
  have hRem : ∑ x ∈ C, ∑ S ∈ Pset,
        |prob M n (fun a => ∀ i, (x i).1 * (x i).2 * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
          1 / ∏ i, normP (p4 i) ((x i).1 * (x i).2 * ∏ f ∈ S i, f)| ≤
      ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4 * deltaP4 M n K_tot := by
    let P := C ×ˢ Pset
    let toD : (((i : Fin 4) → Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X]) ×
        ((i : Fin 4) → Finset (ZMod (p4 i))[X])) → ((i : Fin 4) → (ZMod (p4 i))[X]) :=
      fun z i => (z.1 i).1 * (z.1 i).2 * ∏ f ∈ z.2 i, f
    rw [← 𝔧]
    have hfiber : ∑ z ∈ P, |prob M n (fun a => ∀ i, toD z i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toD z i)| =
        ∑ D ∈ P.image toD, ((P.filter (fun z => toD z = D)).card : ℝ) *
          |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| := by
      rw [← 𝔘 (g := toD) (fun z hz => 𝔐 toD hz)]
      apply 𝒠 rfl; intro D _
      calc ∑ z ∈ P.filter (fun z => toD z = D),
              |prob M n (fun a => ∀ i, toD z i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toD z i)|
          = ∑ _z ∈ P.filter (fun z => toD z = D),
              |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| := 𝒠 rfl (fun z hz => by rw [(𝒝.mp hz).2])
        _ = _ := by rw [𝓀, nsmul_eq_mul]
    change ∑ z ∈ P, |prob M n (fun a => ∀ i, toD z i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toD z i)| ≤ _
    rw [hfiber]
    -- Bound fiber size for each D ∈ P.image toD
    have hcard_fiber : ∀ D ∈ P.image toD,
        ((P.filter (fun z => toD z = D)).card : ℝ) ≤ ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4 := by
      intro D hD
      rcases 𝓈.mp hD with ⟨z0, hz0, rfl⟩
      -- Project fiber to product of 4 single-prime fibers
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
        have hzp := 𝒬.mp hz
        have hxi := 𝓪.mp (𝒯.mp hzp.1 i)
        have hBs : IsSmooth m (z.1 i).1 := (𝒝.mp hxi.1).2.1
        have hEr : IsRough m (z.1 i).2 := (𝒝.mp hxi.2).2.1
        have hSsub : z.2 i ⊆ IrredLe (p4 i) (m / 24) :=
          𝒡.mp (𝒝.mp (𝒯.mp hzp.2 i)).1
        have hGs : IsSmooth m (∏ f ∈ z.2 i, f) := by
          have hGm : (∏ f ∈ z.2 i, f).Monic :=
            monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hSsub hf)).1)
          refine ⟨hGm, fun f hf => ?_⟩
          have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ g ∈ z.2 i, g) = (z.2 i).val := by
            rw [𝓾, 𝔮]
            exact normalizedFactors_of_monic_prod _ (fun g hg =>
              ⟨(mem_IrredLe.mp (hSsub hg)).1, (mem_IrredLe.mp (hSsub hg)).2.2.2.1⟩)
          rw [hnf] at hf
          exact ⟨(mem_IrredLe.mp (hSsub hf)).2.2.2.2, (mem_IrredLe.mp (hSsub hf)).2.2.1.trans (𝔑 m 24)⟩
        have hBGs : IsSmooth m ((z.1 i).1 * ∏ f ∈ z.2 i, f) := by
          refine ⟨hBs.1.mul hGs.1, fun f hf => ?_⟩
          rw [normalizedFactors_mul_of_monic hBs.1 hGs.1, 𝔗] at hf
          rcases hf with h1 | h2
          · exact hBs.2 f h1
          · exact hGs.2 f h2
        have hrew : toD z i = ((z.1 i).1 * ∏ f ∈ z.2 i, f) * (z.1 i).2 := by
          dsimp only [toD]; ring
        rw [hrew]
        exact smoothPart_mul_of_isSmooth_isRough hBGs hEr
      have hmaps : ∀ z ∈ P.filter (fun z => toD z = toD z0), proj z ∈ 𝒾 fib_i := by
        intro z hz
        rcases 𝒝.mp hz with ⟨hzP, hzEq⟩
        rw [𝒯]
        intro i
        have hzp := 𝒬.mp hzP
        have hxi := 𝓪.mp (𝒯.mp hzp.1 i)
        refine 𝒝.mpr ⟨𝒬.mpr ⟨hxi.1, 𝒯.mp hzp.2 i⟩, ?_⟩
        have h1 := (hsmooth_eq z hzP i).1
        rw [hzEq] at h1
        exact h1.symm
      have hinj : 𝖍 proj (P.filter (fun z => toD z = toD z0)) := by
        intro z₁ hz₁ z₂ hz₂ hEq
        rcases 𝒝.mp hz₁ with ⟨hz₁P, hz₁Eq⟩
        rcases 𝒝.mp hz₂ with ⟨hz₂P, hz₂Eq⟩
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
            ≤ (𝒾 fib_i).card := 𝔣 proj hmaps hinj
          _ = ∏ i : Fin 4, (fib_i i).card := 𝓿 fib_i
      -- Bound each (fib_i i).card ≤ 2^12 * m^5
      have hfib_i_le : ∀ i : Fin 4, ((fib_i i).card : ℝ) ≤ (2 ^ 12 : ℝ) * (m : ℝ) ^ 5 := by
        intro i
        have hcard2 : (fib_i i).card ≤ 2 ^ omegaP (smoothPart m (toD z0 i)) := by
          apply card_factorizations_squarefree_le _ (smoothPart_monic m _)
          intro bs hbs
          rcases 𝒝.mp hbs with ⟨hbsp, hbeq⟩
          have hbp := 𝒬.mp hbsp
          have hSsub := 𝒡.mp (𝒝.mp hbp.2).1
          exact ⟨(𝒝.mp hbp.1).2.1.1,
            fun f hf => ⟨(mem_IrredLe.mp (hSsub hf)).1, (mem_IrredLe.mp (hSsub hf)).2.2.2.1⟩,
            hbeq⟩
        -- Bound omegaP (smoothPart m (toD z0 i)) ≤ 7 * log m + 12
        have hz0p := 𝒬.mp hz0
        have hx0i := 𝓪.mp (𝒯.mp hz0p.1 i)
        have hB0m : (z0.1 i).1.Monic := (𝒝.mp hx0i.1).2.1.1
        have hB0om : omegaP (z0.1 i).1 < ⌈3 * (1 + 𝒜 (2 * (m : ℝ)))⌉₊ := (𝒝.mp hx0i.1).2.2.1
        have hS0p := 𝒝.mp (𝒯.mp hz0p.2 i)
        have hS0sub := 𝒡.mp hS0p.1
        have hG0m : (∏ f ∈ z0.2 i, f).Monic :=
          monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hS0sub hf)).1)
        have hom_G0 : omegaP (∏ f ∈ z0.2 i, f) ≤ (z0.2 i).card := by
          unfold omegaP
          have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ f ∈ z0.2 i, f) = (z0.2 i).val := by
            rw [𝓾, 𝔮]
            exact normalizedFactors_of_monic_prod _ (fun f hf =>
              ⟨(mem_IrredLe.mp (hS0sub hf)).1, (mem_IrredLe.mp (hS0sub hf)).2.2.2.1⟩)
          rw [hnf]; exact 𝔫 _
        have hom_le : omegaP (smoothPart m (toD z0 i)) ≤
            ⌈3 * (1 + 𝒜 (2 * (m : ℝ)))⌉₊ + 2 * v := by
          rw [(hsmooth_eq z0 hz0 i).1]
          have h1 := omegaP_mul_le hB0m hG0m
          omega
        have hlogm_nn : 0 ≤ 𝒜 m := 𝓨 (by exact_mod_cast hm_pos)
        have hlog2 : 𝒜 2 < 0.7 := lt_trans 𝔒 (by norm_num)
        have hlog2m : 𝒜 (2 * (m : ℝ)) = 𝒜 2 + 𝒜 m := Ļ (by norm_num) hm_rpos.ne'
        have hlog_max_nn : 0 ≤ 𝒜 ((max 11 (m / 24) : ℕ) : ℝ) := 𝓨 (by exact_mod_cast (le_trans (by omega : 1 ≤ 11) (le_max_left 11 (m / 24))))
        have hlog_max : 𝒜 ((max 11 (m / 24) : ℕ) : ℝ) ≤ 𝒜 m := 𝒴 (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _)))
            (by exact_mod_cast (max_le (by omega) (by omega) : max 11 (m / 24) ≤ m))
        have hK_lt : (⌈3 * (1 + 𝒜 (2 * (m : ℝ)))⌉₊ : ℝ) < 3 * (1 + 𝒜 (2 * (m : ℝ))) + 1 := 𝓑 (by linarith [𝔋 (by norm_num : (1 : ℝ) < 2)])
        have hv_lt : (v : ℝ) < 3 / 2 + 2 * 𝒜 ((max 11 (m / 24) : ℕ) : ℝ) + 1 := 𝓑 (by linarith)
        have hom_real : (omegaP (smoothPart m (toD z0 i)) : ℝ) ≤ 7 * 𝒜 m + 12 := by
          have h1 : (omegaP (smoothPart m (toD z0 i)) : ℝ) ≤
              (⌈3 * (1 + 𝒜 (2 * (m : ℝ)))⌉₊ : ℝ) + 2 * (v : ℝ) := by exact_mod_cast hom_le
          linarith
        have h2pow : (2 : ℝ) ^ omegaP (smoothPart m (toD z0 i)) ≤ (2 ^ 12 : ℝ) * (m : ℝ) ^ 5 := by
          have hrew : (2 : ℝ) ^ omegaP (smoothPart m (toD z0 i)) = 𝒞 ((omegaP (smoothPart m (toD z0 i)) : ℝ) * 𝒜 2) := by
            rw [𝒦, 𝓂 (by norm_num)]
          have hrhs : (2 ^ 12 : ℝ) * (m : ℝ) ^ 5 = 𝒞 (12 * 𝒜 2 + 5 * 𝒜 m) := by
            rw [𝓅, show (12 : ℝ) * 𝒜 2 = ((12 : ℕ) : ℝ) * 𝒜 2 by norm_num,
              show (5 : ℝ) * 𝒜 m = ((5 : ℕ) : ℝ) * 𝒜 m by norm_num, 𝒦, 𝒦, 𝓂 (by norm_num), 𝓂 hm_rpos]
          rw [hrew, hrhs]
          apply 𝓃.mpr
          nlinarith [𝔋 (by norm_num : (1 : ℝ) < 2)]
        have hcr : ((fib_i i).card : ℝ) ≤ (2 : ℝ) ^ omegaP (smoothPart m (toD z0 i)) := by exact_mod_cast hcard2
        exact hcr.trans h2pow
      calc ((P.filter (fun z => toD z = toD z0)).card : ℝ)
          ≤ ∏ i : Fin 4, ((fib_i i).card : ℝ) := by
            have h1 : ((P.filter (fun z => toD z = toD z0)).card : ℝ) ≤ ((∏ i : Fin 4, (fib_i i).card : ℕ) : ℝ) := by
              exact_mod_cast hcard_le
            rwa [𝕦] at h1
        _ ≤ ∏ _i : Fin 4, ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) := 𝓆 (fun i _ => 𝓔 _) (fun i _ => hfib_i_le i)
        _ = ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4 := by
            rw [𝓳, 𝓫, 𝓩]
    -- Verify all D ∈ P.image toD are valid for deltaP4 M n K_tot
    have hImg_ok : ∀ D ∈ P.image toD, ∀ i : Fin 4, (D i).Monic ∧ (D i).natDegree ≤ K_tot ∧ (D i).coeff 0 ≠ 0 := by
      intro D hD i
      rcases 𝓈.mp hD with ⟨z, hz, rfl⟩
      have hzp := 𝒬.mp hz
      have hxi := 𝓪.mp (𝒯.mp hzp.1 i)
      have hB_s : IsSmooth m (z.1 i).1 := (𝒝.mp hxi.1).2.1
      have hB_deg : (z.1 i).1.natDegree ≤ K_deg := (mem_MonicPolyLe.mp (𝒝.mp hxi.1).1).2
      have hE_r : IsRough m (z.1 i).2 := (𝒝.mp hxi.2).2.1
      have hE_c0 : (z.1 i).2.coeff 0 ≠ 0 := (𝒝.mp hxi.2).2.2.1
      have hE_deg : (z.1 i).2.natDegree ≤ k_tup i := (mem_MonicPolyLe.mp (𝒝.mp hxi.2).1).2
      have hSp := 𝒝.mp (𝒯.mp hzp.2 i)
      have hSsub := 𝒡.mp hSp.1
      have hGm : (∏ f ∈ z.2 i, f).Monic := monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hSsub hf)).1)
      have hGc0 : (∏ f ∈ z.2 i, f).coeff 0 ≠ 0 := by
        have hprod_c0 : (∏ f ∈ z.2 i, f).coeff 0 = ∏ f ∈ z.2 i, f.coeff 0 := by
          induction (z.2 i) using 𝔛 with
          | empty => simp
          | cons a s ha ih => rw [𝓶, 𝓶, 𝒿, ih]
        rw [hprod_c0]
        exact 𝓛.mpr (fun f hf => (mem_IrredLe.mp (hSsub hf)).2.2.2.2)
      have hGdeg : (∏ f ∈ z.2 i, f).natDegree ≤ 2 * v * (m / 24) := by
        rw [𝓦 _ _ (fun f hf => (mem_IrredLe.mp (hSsub hf)).1.ne_zero)]
        calc ∑ f ∈ z.2 i, f.natDegree
            ≤ ∑ _f ∈ z.2 i, (m / 24) := 𝒢 (fun f hf => (mem_IrredLe.mp (hSsub hf)).2.2.1)
          _ = (z.2 i).card * (m / 24) := by simp
          _ ≤ 2 * v * (m / 24) := 𝔤 _ hSp.2
      refine ⟨(hB_s.1.mul hE_r.1).mul hGm, ?_, ?_⟩
      · dsimp only [toD]
        rw [𝒼 (hB_s.1.mul hE_r.1).ne_zero hGm.ne_zero, 𝒼 hB_s.1.ne_zero hE_r.1.ne_zero]
        have := hk_hi i
        omega
      · dsimp only [toD]
        rw [𝒿, 𝒿]
        exact mul_ne_zero (mul_ne_zero (coeff_zero_ne_of_isSmooth hB_s) hE_c0) hGc0
    calc ∑ D ∈ P.image toD, ((P.filter (fun z => toD z = D)).card : ℝ) *
            |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)|
        ≤ ∑ D ∈ P.image toD, (((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4) *
            |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| := 𝒢 (fun D hD => mul_le_mul_of_nonneg_right (hcard_fiber D hD) (abs_nonneg _))
      _ = (((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4) *
            ∑ D ∈ P.image toD, |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| :=
          (𝒪 _ _ _).symm
      _ ≤ (((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4) * deltaP4 M n K_tot :=
          mul_le_mul_of_nonneg_left (sum_abs_prob_sub_inv_norm_le_deltaP4 M n K_tot (P.image toD) hImg_ok) (by positivity)
  linarith



/-
# Section 4b: Asymptotic Assembly and Proof of `H3`
-/



/- ### Polynomial `X`-stripping and asymptotic helpers -/

lemma exists_X_pow_mul_coeff_zero_ne {p : ℕ} [Fact p.Prime] (g : (ZMod p)[X]) (hg : g.Monic) :
    ∃ (r : ℕ) (E : (ZMod p)[X]), E.Monic ∧ E.coeff 0 ≠ 0 ∧ g = X ^ r * E := by
  induction hd : g.natDegree using Nat.strong_induction_on generalizing g with
  | h d ih =>
    by_cases h0 : g.coeff 0 = 0
    · have hXdvd : (X : (ZMod p)[X]) ∣ g := 𝕞.mpr h0
      rcases hXdvd with ⟨q, hq⟩
      have hqm : q.Monic := by
        have hlc := hg.leadingCoeff
        rw [hq, 𝓏, 𝕂.leadingCoeff, one_mul] at hlc
        exact hlc
      have hqdeg : q.natDegree < d := by
        have h1 : g.natDegree = 1 + q.natDegree := by
          rw [hq, 𝒼 𝕂.ne_zero hqm.ne_zero, 𝕚]
        omega
      obtain ⟨r, E, hEm, hEc0, hqeq⟩ := ih q.natDegree hqdeg q hqm rfl
      refine ⟨r + 1, E, hEm, hEc0, ?_⟩
      rw [hq, hqeq, pow_succ', mul_assoc]
    · exact ⟨0, g, hg, h0, by simp⟩

lemma eventually_log_le_rpow {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ n : ℕ in 𝓠, A * 𝒜 (n : ℝ) ≤ (n : ℝ) ^ ε := by
  have h0 : 𝕁 (fun x : ℝ => 𝒜 x / x ^ ε) 𝓠 (nhds 0) :=
    (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  have hnat : 𝕁 (fun n : ℕ => 𝒜 (n : ℝ) / (n : ℝ) ^ ε) 𝓠 (nhds 0) :=
    h0.comp tendsto_natCast_atTop_atTop
  have hmul : 𝕁 (fun n : ℕ => A * (𝒜 (n : ℝ) / (n : ℝ) ^ ε)) 𝓠 (nhds 0) := by
    simpa using hnat.const_mul A
  filter_upwards [hmul.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)), 𝓉 (1 : ℕ)] with n hn hn1
  have hn_pos : (0 : ℝ) < n := 𝒽.mpr hn1
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ε := 𝓋 hn_pos ε
  have h1 : A * 𝒜 (n : ℝ) / (n : ℝ) ^ ε < 1 := by
    rwa [← mul_div_assoc] at hn
  exact ((div_lt_one hpow_pos).mp h1).le

lemma eventually_rpow_le_rpow {a b : ℝ} (hab : a < b) (A : ℝ) :
    ∀ᶠ n : ℕ in 𝓠, A * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have hpos : 0 < b - a := by linarith
  have h0 : 𝕁 (fun n : ℕ => A * (n : ℝ) ^ (-(b - a))) 𝓠 (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop
    simpa using h.const_mul A
  filter_upwards [h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)), 𝓉 (1 : ℕ)] with n hn hn1
  have hn_pos : (0 : ℝ) < n := 𝒽.mpr hn1
  have hb_pos : (0 : ℝ) < (n : ℝ) ^ b := 𝓋 hn_pos b
  have hrew : A * (n : ℝ) ^ a = (A * (n : ℝ) ^ (-(b - a))) * (n : ℝ) ^ b := by
    rw [mul_assoc, ← 𝓣 hn_pos]; congr 2; ring
  rw [hrew]
  calc (A * (n : ℝ) ^ (-(b - a))) * (n : ℝ) ^ b ≤ 1 * (n : ℝ) ^ b :=
        mul_le_mul_of_nonneg_right hn.le hb_pos.le
    _ = (n : ℝ) ^ b := one_mul _

lemma eventually_const_le_rpow {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ n : ℕ in 𝓠, A ≤ (n : ℝ) ^ ε := by
  filter_upwards [eventually_rpow_le_rpow (a := 0) (b := ε) hε A, 𝓉 (1 : ℕ)] with n hn _
  simpa using hn

/- ### Asymptotic thresholds for `bskk_H3` -/

lemma eventually_log_ge_five : ∀ᶠ n : ℕ in 𝓠, (5 : ℝ) ≤ 𝒜 n := by
  filter_upwards [𝓉 (200 : ℕ)] with n hn
  have he : 𝒞 1 < 2.72 := lt_trans 𝓌 (by norm_num)
  have h5 : 𝒞 5 = (𝒞 1) ^ 5 := by rw [← 𝒦]; norm_num
  have hpow : (𝒞 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (𝒭 1).le (by norm_num)
  have hnum : (2.72 : ℝ) ^ 5 < 200 := by norm_num
  have h200 : 𝒞 5 ≤ (n : ℝ) := by
    have : (200 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc (5 : ℝ) = 𝒜 (𝒞 5) := (𝔌 5).symm
    _ ≤ 𝒜 n := 𝒴 (𝒭 5) h200

lemma eventually_bskk_params {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 2) (n₀ : ℕ) :
    ∀ᶠ n : ℕ in 𝓠,
      let K_tot := ⌊θ * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
      let m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
      let m_max := ⌊θ * (n : ℝ) / (20 * 𝒜 n)⌋₊
      let K_deg_cp := ⌊θ * (n : ℝ) / 2⌋₊
      let ν := ⌈10 * 𝒜 n⌉₊
      n₀ ≤ n ∧ 100 ≤ n ∧ (5 : ℝ) ≤ 𝒜 n ∧
      200 ≤ m_min ∧ m_min ≤ m_max ∧ (m_max : ℝ) ≤ (n : ℝ) / 2 ∧
      4 * 𝒜 (2 * (m_max : ℝ)) * (2 * (m_max : ℝ)) ≤ (K_deg_cp : ℝ) ∧
      K_deg_cp + 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) ≤ K_tot ∧
      (n : ℝ) ^ (1 / 5 : ℝ) + 1 ≤ (n : ℝ) ^ (44 / 100 : ℝ) / (20 * 𝒜 n) ∧
      (n : ℝ) ^ (88 / 100 : ℝ) ≤ θ * (n : ℝ) ∧
      (ν : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have h1 := 𝓉 (max n₀ 200)
  have h2 := eventually_const_le_rpow (ε := 1 / 5) (by norm_num) 201
  have h3 := eventually_log_le_rpow (ε := 1 / 100) (by norm_num) 1
  have h4 := eventually_rpow_le_rpow (a := 1 / 5) (b := 99 / 100) (by norm_num) (40 / θ)
  have h5 := eventually_const_le_rpow (ε := 1) (by norm_num) (10 / θ)
  have h6 := eventually_rpow_le_rpow (a := 1 / 5) (b := 43 / 100) (by norm_num) 40
  have h7 := eventually_rpow_le_rpow (a := 88 / 100) (b := 1) (by norm_num) (1 / θ)
  have h9 := eventually_rpow_le_rpow (a := 1 / 100) (b := 1 / 2) (by norm_num) 22
  filter_upwards [h1, eventually_log_ge_five, h2, h3, h4, h5, h6, h7, h9]
    with n hn hlog5 h201 hlog_100 hm_comp h10θ h40 h88θ h22
  set K_tot := ⌊θ * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
  set m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  set m_max := ⌊θ * (n : ℝ) / (20 * 𝒜 n)⌋₊
  set K_deg_cp := ⌊θ * (n : ℝ) / 2⌋₊
  set ν := ⌈10 * 𝒜 n⌉₊
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn200 : 200 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : (0 : ℝ) < 𝒜 n := by linarith
  have hlog_le_100 : 𝒜 n ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by linarith
  have hm_min_200 : 200 ≤ m_min := 𝔺 (by linarith)
  have hm_max_le_real : (m_max : ℝ) ≤ θ * (n : ℝ) / (20 * 𝒜 n) := 𝔙 (by positivity)
  have hm_max_le_half : (m_max : ℝ) ≤ (n : ℝ) / 2 := by
    calc (m_max : ℝ) ≤ θ * (n : ℝ) / (20 * 𝒜 n) := hm_max_le_real
      _ ≤ (1 / 2) * (n : ℝ) / 1 := div_le_div₀ (by positivity) (by nlinarith) one_pos (by linarith)
      _ = (n : ℝ) / 2 := by ring
  have hm_min_le_max : m_min ≤ m_max := by
    apply 𝕟
    have h1 : 20 * 𝒜 n ≤ 20 * (n : ℝ) ^ (1 / 100 : ℝ) := by linarith
    have h2 : (n : ℝ) ^ (1 / 5 : ℝ) * (20 * 𝒜 n) ≤ θ * (n : ℝ) := by
      calc (n : ℝ) ^ (1 / 5 : ℝ) * (20 * 𝒜 n)
          ≤ (n : ℝ) ^ (1 / 5 : ℝ) * (20 * (n : ℝ) ^ (1 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (𝒲 hn_pos.le _)
        _ = 20 * ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) := by ring
        _ ≤ (θ / 2) * ((n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) := by
            have hmul : (n : ℝ) ^ (1 / 5 : ℝ) ≤ (θ / 40) * (n : ℝ) ^ (99 / 100 : ℝ) := by
              have := mul_le_mul_of_nonneg_left hm_comp (show 0 ≤ θ / 40 by positivity)
              have hrew : (θ / 40) * ((40 / θ) * (n : ℝ) ^ (1 / 5 : ℝ)) = (n : ℝ) ^ (1 / 5 : ℝ) := by field_simp
              linarith
            have hnn : 0 ≤ (n : ℝ) ^ (1 / 100 : ℝ) := 𝒲 hn_pos.le _
            nlinarith
        _ = (θ / 2) * (n : ℝ) := by
            rw [← 𝓣 hn_pos]; norm_num
        _ ≤ θ * (n : ℝ) := by nlinarith
    exact (le_div_iff₀ (by positivity)).mpr h2
  have hdeg_cp : 4 * 𝒜 (2 * (m_max : ℝ)) * (2 * (m_max : ℝ)) ≤ (K_deg_cp : ℝ) := by
    have hm_max_pos : (0 : ℝ) < m_max := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 200) (hm_min_200.trans hm_min_le_max))
    have hlog_le : 𝒜 (2 * (m_max : ℝ)) ≤ 𝒜 n := 𝒴 (by positivity) (by linarith)
    have h2m_le : 2 * (m_max : ℝ) ≤ θ * (n : ℝ) / (10 * 𝒜 n) := by
      calc 2 * (m_max : ℝ) ≤ 2 * (θ * (n : ℝ) / (20 * 𝒜 n)) := by linarith
        _ = θ * (n : ℝ) / (10 * 𝒜 n) := by ring
    have hprod : 4 * 𝒜 (2 * (m_max : ℝ)) * (2 * (m_max : ℝ)) ≤ (4 / 10 : ℝ) * θ * (n : ℝ) := by
      calc 4 * 𝒜 (2 * (m_max        : ℝ)) * (2 * (m_max : ℝ))
          ≤ 4 * 𝒜 n * (θ * (n : ℝ) / (10 * 𝒜 n)) := by
            have hnn : 0 ≤ 𝒜 (2 * (m_max : ℝ)) := 𝓨 (by
              have : (200 : ℝ) ≤ m_max := by exact_mod_cast (hm_min_200.trans hm_min_le_max)
              linarith)
            have hmul := mul_le_mul hlog_le h2m_le (by positivity) hlog_pos.le
            linarith
        _ = (4 / 10 : ℝ) * θ * (n : ℝ) := by field_simp
    have hK_gt : θ * (n : ℝ) / 2 - 1 < (K_deg_cp : ℝ) := by linarith [𝔥 (θ * (n : ℝ) / 2)]
    have hθn10 : (10 : ℝ) ≤ θ * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left h10θ hθ_pos.le
      have hrew : θ * (10 / θ) = 10 := by field_simp
      rw [𝔀] at this; linarith
    linarith
  have hK_cp : K_deg_cp + 2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) ≤ K_tot := by
    have hceil_le : (⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ : ℝ) ≤ 4 * 𝒜 n := by
      have hmax_le_n : ((max 11 (2 * m_max / 24) : ℕ) : ℝ) ≤ n := by
        have : max 11 (2 * m_max / 24) ≤ n := max_le (by omega) (by
          have h2m : 2 * m_max ≤ n := by exact_mod_cast (show (2 * m_max : ℝ) ≤ n by linarith)
          omega)
        exact_mod_cast this
      have hlog_max : 𝒜 ((max 11 (2 * m_max / 24) : ℕ) : ℝ) ≤ 𝒜 n := 𝒴 (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) hmax_le_n
      have hlog_max_nn : 0 ≤ 𝒜 ((max 11 (2 * m_max / 24) : ℕ) : ℝ) := 𝓨 (by exact_mod_cast (le_trans (by omega : 1 ≤ 11) (le_max_left 11 _)))
      have hlt := 𝓑 (show 0 ≤ (3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (2 * m_max / 24) : ℕ) : ℝ) by linarith)
      linarith
    have hdiv_le : ((2 * m_max / 24 : ℕ) : ℝ) ≤ θ * (n : ℝ) / (240 * 𝒜 n) := by
      have h1 : ((2 * m_max / 24 : ℕ) : ℝ) ≤ (2 * (m_max : ℝ)) / 24 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast 𝕼 (2 * m_max) 24
      calc ((2 * m_max / 24 : ℕ) : ℝ) ≤ (2 * (m_max : ℝ)) / 24 := h1
        _ ≤ (2 * (θ * (n : ℝ) / (20 * 𝒜 n))) / 24 := by linarith
        _ = θ * (n : ℝ) / (240 * 𝒜 n) := by ring
    have hterm2 : ((2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) : ℕ) : ℝ) ≤
        (1 / 30 : ℝ) * θ * (n : ℝ) := by
      have hmul := mul_le_mul hceil_le hdiv_le (𝓔 _) (by positivity)
      have hrew : 4 * 𝒜 n * (θ * (n : ℝ) / (240 * 𝒜 n)) = (1 / 60 : ℝ) * θ * (n : ℝ) := by
        field_simp; norm_num
      rw [𝕒, 𝕒, 𝕠]
      linarith
    have hK_deg_le : (K_deg_cp : ℝ) ≤ θ * (n : ℝ) / 2 := 𝔙 (by positivity)
    apply 𝔺
    rw [𝔾]
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) := 𝒲 hn_pos.le _
    linarith
  have hm_min_vs_k : (n : ℝ) ^ (1 / 5 : ℝ) + 1 ≤ (n : ℝ) ^ (44 / 100 : ℝ) / (20 * 𝒜 n) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (n : ℝ) ^ (1 / 5 : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 5 : ℝ) := by linarith
    calc ((n : ℝ) ^ (1 / 5 : ℝ) + 1) * (20 * 𝒜 n)
        ≤ (2 * (n : ℝ) ^ (1 / 5 : ℝ)) * (20 * (n : ℝ) ^ (1 / 100 : ℝ)) :=
          mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      _ = (40 * (n : ℝ) ^ (1 / 5 : ℝ)) * (n : ℝ) ^ (1 / 100 : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (43 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right h40 (𝒲 hn_pos.le _)
      _ = (n : ℝ) ^ (44 / 100 : ℝ) := by rw [← 𝓣 hn_pos]; norm_num
  have h88_le_θn : (n : ℝ) ^ (88 / 100 : ℝ) ≤ θ * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left h88θ hθ_pos.le
    have hrew : θ * ((1 / θ) * (n : ℝ) ^ (88 / 100 : ℝ)) = (n : ℝ) ^ (88 / 100 : ℝ) := by field_simp
    rw [𝔀] at this; linarith
  have hnu_lt_11 : (ν : ℝ) ≤ 11 * 𝒜 n := by
    have hlt := 𝓑 (show 0 ≤ 10 * 𝒜 n by positivity)
    linarith
  have hnu_room : (ν : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by linarith
  exact ⟨hn0, by omega, hlog5, hm_min_200, hm_min_le_max, hm_max_le_half, hdeg_cp, hK_cp,
    hm_min_vs_k, h88_le_θn, hnu_room⟩

lemma eventually_bskk_err1 :
    ∀ᶠ n : ℕ in 𝓠,
      4 * (2 / 3 : ℝ) ^ (⌈10 * 𝒜 n⌉₊ - 1) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
  have h1 := 𝓉 (200 : ℕ)
  have h11 := eventually_rpow_le_rpow (a := -(3 : ℝ)) (b := -(1 / 1000000 : ℝ)) (by norm_num) 24
  filter_upwards [h1, eventually_log_ge_five, h11] with n hn hlog5 hnu_ev
  set ν := ⌈10 * 𝒜 n⌉₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnu_ge : 10 * 𝒜 n - 1 ≤ ((ν - 1 : ℕ) : ℝ) := by
    have h1' : 10 * 𝒜 n ≤ (ν : ℝ) := 𝔔 _
    have hν1 : 1 ≤ ν := 𝒸.mpr (fun h => by rw [h, 𝔡] at h1'; linarith)
    rw [𝕮 hν1, 𝕯]; linarith
  have hlog32 : (1 / 3 : ℝ) ≤ 𝒜 (3 / 2 : ℝ) := by
    have h1' := 𝓊 (show (0 : ℝ) < 2 / 3 by norm_num)
    have hneg : -𝒜 (2 / 3 : ℝ) = 𝒜 (3 / 2 : ℝ) := by rw [← 𝕨, inv_div]
    linarith
  have hpow_le : (2 / 3 : ℝ) ^ (ν - 1) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ (-3 : ℝ) := by
    have hrew : (2 / 3 : ℝ) ^ (ν - 1) = 𝒞 (-((ν - 1 : ℕ) : ℝ) * 𝒜 (3 / 2 : ℝ)) := by
      rw [neg_mul, 𝖉, 𝒦, 𝓂 (by norm_num), ← inv_pow, inv_div]
    have hrhs : (3 / 2 : ℝ) * (n : ℝ) ^ (-3 : ℝ) = 𝒞 (𝒜 (3 / 2 : ℝ) - 3 * 𝒜 n) := by
      rw [𝔉 hn_pos]
      conv_lhs => rw [← 𝓂 (by norm_num : (0 : ℝ) < 3 / 2)]
      rw [← 𝓅]; congr 1; ring
    rw [hrew, hrhs]
    apply 𝓃.mpr
    nlinarith
  linarith

lemma eventually_bskk_err2 {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 2) :
    ∀ᶠ n : ℕ in 𝓠,
      let m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
      let m_max := ⌊θ * (n : ℝ) / (20 * 𝒜 n)⌋₊
      4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) *
        (𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) +
         3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
  have hp := eventually_bskk_params hθ_pos hθ_le 0
  have h2 := eventually_const_le_rpow (ε := 1 / 5) (by norm_num) 201
  have h12 := eventually_rpow_le_rpow (a := -(1 / 802000 : ℝ) + 1 / 10000000) (b := -(1 / 1000000 : ℝ)) (by norm_num) (300 * 𝒞 28)
  have h13 := eventually_rpow_le_rpow (a := -(21 : ℝ)) (b := -(1 / 1000000 : ℝ)) (by norm_num) (400 * (4 : ℝ) ^ 8)
  have h14 := eventually_log_le_rpow (ε := 1 / 10000000) (by norm_num) 1
  filter_upwards [hp, h2, h12, h13, h14] with n hpn h201 hcp1_ev hcp2_ev hlog_tiny
  obtain ⟨_, hn100, hlog5, hm_min_200, hm_min_le_max, hm_max_le_half, _, _, _, _, _⟩ := hpn
  set m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  set m_max := ⌊θ * (n : ℝ) / (20 * 𝒜 n)⌋₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm_min_ge_half : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) ≤ (m_min : ℝ) := by
    have h1 : (n : ℝ) ^ (1 / 5 : ℝ) - 1 < (m_min : ℝ) := by linarith [𝔥 ((n : ℝ) ^ (1 / 5 : ℝ))]
    linarith
  have hJ_le : ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) ≤ 4 * 𝒜 n := by
    have h2pow : (2 : ℝ) ^ Nat.log 2 (m_max / m_min) ≤ (n : ℝ) := by
      have h1 : 2 ^ Nat.log 2 (m_max / m_min) ≤ m_max / m_min := 𝕇 2 (𝕶 hm_min_le_max (by omega)).ne'
      have h2 : m_max / m_min ≤ m_max := 𝔑 _ _
      have h3 : (m_max : ℝ) ≤ n := by linarith
      have h4 : ((2 ^ Nat.log 2 (m_max / m_min) : ℕ) : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast h1.trans h2
      push_cast at h4; linarith
    have hlog_nat : (Nat.log 2 (m_max / m_min) : ℝ) * 𝒜 2 ≤ 𝒜 n := by
      have := 𝒴 (by positivity) h2pow
      rwa [𝖈] at this
    have hlog2_ge : (1 / 2 : ℝ) ≤ 𝒜 2 := by linarith [ĸ]
    push_cast; nlinarith
  have h4J_le : 4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) ≤ 16 * 𝒜 n := by linarith
  have hm_min_rpow : (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) ≤ 2 * (n : ℝ) ^ (-(1 / 802000 : ℝ)) := by
    have h1 : (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)) ^ (-(1 / 160400 : ℝ)) := by
      rw [𝓭 (𝓔 _), 𝓭 (by positivity)]
      apply inv_anti₀ (𝓋 (by positivity) _)
      exact 𝓧 (by positivity) hm_min_ge_half (by norm_num)
    have h2 : ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)) ^ (-(1 / 160400 : ℝ)) =
        (2 : ℝ) ^ (1 / 160400 : ℝ) * (n : ℝ) ^ (-(1 / 802000 : ℝ)) := by
      rw [𝖄 (by norm_num) (𝒲 hn_pos.le _),
        ← 𝓢 hn_pos.le, one_div, Ľ (by norm_num), 𝓭 (by norm_num), inv_inv]
      norm_num
    have h2le : (2 : ℝ) ^ (1 / 160400 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 160400 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := 𝒳 (by norm_num) (by norm_num)
        _ = 2 := 𝔀 2
    calc (m_min : ℝ) ^ (-(1 / 160400 : ℝ))
        ≤ (2 : ℝ) ^ (1 / 160400 : ℝ) * (n : ℝ) ^ (-(1 / 802000 : ℝ)) := h2 ▸ h1
      _ ≤ 2 * (n : ℝ) ^ (-(1 / 802000 : ℝ)) := mul_le_mul_of_nonneg_right h2le (𝒲 hn_pos.le _)
  have hterm_a : 16 * 𝒜 n * (𝒞 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ))) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
    have hlog_t : 𝒜 n ≤ (n : ℝ) ^ (1 / 10000000 : ℝ) := by linarith
    calc 16 * 𝒜 n * (𝒞 28 * (m_min               : ℝ) ^ (-(1 / 160400 : ℝ)))
        ≤ 16 * (n : ℝ) ^ (1 / 10000000 : ℝ) * (𝒞 28 * (2 * (n : ℝ) ^ (-(1 / 802000 : ℝ)))) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hm_min_rpow (𝒭 _).le) (by positivity) (by positivity)
      _ = 32 * 𝒞 28 * (n : ℝ) ^ (-(1 / 802000 : ℝ) + 1 / 10000000) := by
          rw [𝓣 hn_pos]; ring
      _ ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
          have hnn : 0 ≤ 𝒞 28 * (n : ℝ) ^ (-(1 / 802000 : ℝ) + 1 / 10000000) := by positivity
          linarith
  have hterm_b : 16 * 𝒜 n * (3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
    have h4m_le : (4 * (m_max : ℝ)) ^ 8 ≤ (4 : ℝ) ^ 8 * (n : ℝ) ^ 8 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 8
    have hlog_le_n : 𝒜 n ≤ (n : ℝ) := by linarith [𝓊 hn_pos]
    calc 16 * 𝒜 n * (3 * ((4 * (m_max        : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ))
        ≤ 16 * (n : ℝ) * (3 * ((4 : ℝ) ^ 8 * (n : ℝ) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4m_le (by norm_num)) (𝒲 hn_pos.le _)) (by positivity) (by positivity)
      _ = 48 * (4 : ℝ) ^ 8 * (n : ℝ) ^ (-21 : ℝ) := by
          have h9 : (n : ℝ) * (n : ℝ) ^ 8 * (n : ℝ) ^ (-30 : ℝ) = (n : ℝ) ^ (-21 : ℝ) := by
            rw [show (n : ℝ) * (n : ℝ) ^ 8 = (n : ℝ) ^ (9 : ℝ) by rw [← pow_succ', ← 𝓗]; norm_num,
              ← 𝓣 hn_pos]; norm_num
          linarith [show 16 * (n : ℝ) * (3 * ((4 : ℝ) ^ 8 * (n : ℝ) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) =
            48 * (4 : ℝ) ^ 8 * ((n : ℝ) * (n : ℝ) ^ 8 * (n : ℝ) ^ (-30 : ℝ)) by ring]
      _ ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
          have hnn : 0 ≤ (4 : ℝ) ^ 8 * (n : ℝ) ^ (-21 : ℝ) := by positivity
          linarith
  have hcomb := mul_le_mul_of_nonneg_right h4J_le (show 0 ≤ 𝒞 28 * (m_min        : ℝ) ^ (-(1 / 160400 : ℝ)) +
    3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ) by positivity)
  linarith

lemma eventually_bskk_err3 :
    ∀ᶠ n : ℕ in 𝓠, 𝒞 52 * ((11 * 𝒜 n) ^ 4) * (40 * 𝒜 n) ^ 2 * (2 * 𝒜 n) * (n : ℝ) ^ (-(3 / 100 : ℝ)) ≤
        (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
  have h1 := 𝓉 (200 : ℕ)
  have h16 := eventually_log_le_rpow (ε := 1 / 1000) (by norm_num) 1
  have h17 := eventually_rpow_le_rpow (a := -(3 / 100 : ℝ) + 7 / 1000) (b := -(1 / 1000000 : ℝ)) (by norm_num)
    (4 * 𝒞 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2)
  filter_upwards [h1, eventually_log_ge_five, h16, h17] with n hn hlog5 hlog_1000 hmain_ev
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : (0 : ℝ) < 𝒜 n := by linarith
  have hlog7 : (𝒜 n) ^ 7 ≤ (n : ℝ) ^ (7 / 1000 : ℝ) := by
    calc (𝒜 n) ^ 7 ≤ ((n        : ℝ) ^ (1 / 1000 : ℝ)) ^ 7 := pow_le_pow_left₀ hlog_pos.le (by linarith) 7
      _ = (n : ℝ) ^ (7 / 1000 : ℝ) := by rw [← 𝓗, ← 𝓢 hn_pos.le]; norm_num
  have hrew : 𝒞 52 * ((11 * 𝒜 n) ^ 4) * (40 * 𝒜 n) ^ 2 * (2 * 𝒜 n) * (n : ℝ) ^ (-(3 / 100 : ℝ)) =
      (𝒞 52 * (11        : ℝ) ^ 4 * 40 ^ 2 * 2) * ((𝒜 n) ^ 7 * (n : ℝ) ^ (-(3 / 100 : ℝ))) := by ring
  rw [hrew]
  calc (𝒞 52 * (11        : ℝ) ^ 4 * 40 ^ 2 * 2) * ((𝒜 n) ^ 7 * (n : ℝ) ^ (-(3 / 100 : ℝ)))
      ≤ (𝒞 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2) * ((n : ℝ) ^ (7 / 1000 : ℝ) * (n : ℝ) ^ (-(3 / 100 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog7 (𝒲 hn_pos.le _)) (by positivity)
    _ = (𝒞 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2) * (n : ℝ) ^ (-(3 / 100 : ℝ) + 7 / 1000) := by
        rw [← 𝓣 hn_pos]; congr 2; ring
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by linarith

lemma eventually_bskk_err4 :
    ∀ᶠ n : ℕ in 𝓠,
      (n : ℝ) * ((11 * 𝒜 n) ^ 4) * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) ≤
        (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
  have h1 := 𝓉 (200 : ℕ)
  have h3 := eventually_log_le_rpow (ε := 1 / 100) (by norm_num) 1
  have h18 := eventually_rpow_le_rpow (a := -(11 : ℝ)) (b := -(1 / 1000000 : ℝ)) (by norm_num)
    (4 * (11 : ℝ) ^ 4 * ((2 ^ 12 : ℝ) ^ 4))
  filter_upwards [h1, eventually_log_ge_five, h3, h18] with n hn hlog5 hlog_100 hrem_ev
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : (0 : ℝ) < 𝒜 n := by linarith
  have hlog_le_100 : 𝒜 n ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by linarith
  have hlog4 : (𝒜 n) ^ 4 ≤ (n : ℝ) ^ (4 / 100 : ℝ) := by
    calc (𝒜 n) ^ 4 ≤ ((n        : ℝ) ^ (1 / 100 : ℝ)) ^ 4 := pow_le_pow_left₀ hlog_pos.le hlog_le_100 4
      _ = (n : ℝ) ^ (4 / 100 : ℝ) := by rw [← 𝓗, ← 𝓢 hn_pos.le]; norm_num
  have hpow20 : (((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4 = (n : ℝ) ^ (88 / 5 : ℝ) := by
    rw [← pow_mul, ← 𝓗, ← 𝓢 hn_pos.le]; norm_num
  have hrew : (n : ℝ) * ((11 * 𝒜 n) ^ 4) * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) =
      ((11 : ℝ) ^ 4 * (2 ^ 12 : ℝ) ^ 4) * ((𝒜 n) ^ 4 * ((n : ℝ) * (((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4 * (n : ℝ) ^ (-30 : ℝ))) := by ring
  rw [hrew, hpow20]
  have hprod : (n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ)) ≤ (n : ℝ) ^ (-11 : ℝ) := by
    have h1' : (n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ)) =
        (n : ℝ) ^ (4 / 100 + 1 + 88 / 5 - 30 : ℝ) := by
      calc (n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ))
          = (n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ)) := by
            rw [𝔀]
        _ = (n : ℝ) ^ (4 / 100 + 1 + 88 / 5 - 30 : ℝ) := by
            rw [← 𝓣 hn_pos, ← 𝓣 hn_pos, ← 𝓣 hn_pos]; congr 1; ring
    rw [h1']
    exact 𝒳 hn_ge1 (by norm_num)
  calc ((11 : ℝ) ^ 4 * (2 ^ 12 : ℝ) ^ 4) * ((𝒜 n) ^ 4 * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ)))
      ≤ ((11 : ℝ) ^ 4 * (2 ^ 12 : ℝ) ^ 4) * ((n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog4 (by positivity)) (by positivity)
    _ ≤ ((11 : ℝ) ^ 4 * (2 ^ 12 : ℝ) ^ 4) * (n : ℝ) ^ (-11 : ℝ) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by linarith

/- ### Main Term C helpers -/

lemma prob_div_termC_per_kt {M n m_min m_max m_k k K_tot : ℕ}
    (hM : 1 ≤ M) (hn1 : 1 ≤ n) (hlog5 : (5 : ℝ) ≤ 𝒜 n)
    (hk_gt_sqrt : (n : ℝ) ^ (1 / 2 : ℝ) < (k : ℝ))
    (hmk_200 : 200 ≤ m_k) (hmk_lo : m_min ≤ m_k) (hmk_hi : m_k ≤ m_max)
    (hmk_le_real : (m_k : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒜 n))
    (hmk_ge_half : (k : ℝ) ^ (88 / 100 : ℝ) / (40 * 𝒜 n) ≤ (m_k : ℝ))
    (hk88_le : (k : ℝ) ^ (88 / 100 : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ))
    (hK_tot_k : k + ⌊8 * (m_k : ℝ) * 𝒜 (2 * (m_k : ℝ))⌋₊ +
        2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) ≤ K_tot)
    (hΔ_n : deltaP4 M n K_tot ≤ (n : ℝ) ^ (-30 : ℝ))
    (kt : Fin 4 → ℕ)
    (hk_lo_kt : ∀ i : Fin 4, ⌊8 * (m_k : ℝ) * 𝒜 (2 * (m_k : ℝ))⌋₊ +
        2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) ≤ kt i)
    (hk_hi_kt : ∀ i : Fin 4, kt i ≤ k) :
    prob M n (fun a => GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a) ≤ 𝒞 52 * (40 * 𝒜 n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) +
      (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog_pos : (0 : ℝ) < 𝒜 n := by linarith
  have hk_pos : (0 : ℝ) < k := lt_trans (𝓋 hn_pos _) hk_gt_sqrt
  have hk_ge1 : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := by exact_mod_cast (Nat.pos_of_ne_zero (fun h => by rw [h, 𝔡] at hk_pos; exact lt_irrefl 0 hk_pos))
    exact_mod_cast this
  have hmk_rpos : (0 : ℝ) < m_k := by exact_mod_cast (show 0 < m_k by omega)
  have hmk_ge1 : (1 : ℝ) ≤ m_k := by exact_mod_cast (show 1 ≤ m_k by omega)
  have h94 := prob_good_divisor_deg_tuple_le (M := M) (n := n) (m_min := m_min) (m_max := m_max)
    (m := m_k) (k := k) (K_tot := K_tot) hM hn1 hmk_200 hmk_lo hmk_hi kt hk_lo_kt hk_hi_kt hK_tot_k
  have hm_term : (𝒞 13 * (m_k : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1)) ^ 4 ≤ 𝒞 52 * (40 * 𝒜 n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) := by
    have hexp_le : 4 * ((201 / 200 : ℝ) * 𝒜 2 - 1) ≤ -(121 / 100 : ℝ) := by
      have hlog2 := 𝔒; linarith
    have hpow4 : (𝒞 13 * (m_k : ℝ) ^ ((201 / 200 : ℝ) * 𝒜 2 - 1)) ^ 4 = 𝒞 52 * (m_k : ℝ) ^ (4 * ((201 / 200 : ℝ) * 𝒜 2 - 1)) := by
      rw [mul_pow, ← 𝒦, ← 𝓗, ← 𝓢 hmk_rpos.le]
      congr 1 <;> [congr 1; congr 1] <;> ring
    rw [hpow4]
    have hm121 : (m_k : ℝ) ^ (4 * ((201 / 200 : ℝ) * 𝒜 2 - 1)) ≤ (m_k : ℝ) ^ (-(121 / 100 : ℝ)) := 𝒳 hmk_ge1 hexp_le
    have hm_lb : (m_k : ℝ) ^ (-(121 / 100 : ℝ)) ≤
        (40 * 𝒜 n) ^ (121 / 100 : ℝ) * (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ)) := by
      have h1 : (m_k : ℝ) ^ (-(121 / 100 : ℝ)) ≤
          ((k : ℝ) ^ (88 / 100 : ℝ) / (40 * 𝒜 n)) ^ (-(121 / 100 : ℝ)) := by
        rw [𝓭 hmk_rpos.le, 𝓭 (by positivity)]
        apply inv_anti₀ (𝓋 (by positivity) _)
        exact 𝓧 (by positivity) hmk_ge_half (by norm_num)
      have h2 : ((k : ℝ) ^ (88 / 100 : ℝ) / (40 * 𝒜 n)) ^ (-(121 / 100 : ℝ)) =
          (40 * 𝒜 n) ^ (121 / 100 : ℝ) * (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ)) := by
        rw [Ŀ (𝒲 hk_pos.le _) (by positivity),
          ← 𝓢 hk_pos.le, 𝓭 (by positivity), div_inv_eq_mul, mul_comm]
        congr 2; ring
      exact h2 ▸ h1
    have h40_le : (40 * 𝒜 n) ^ (121 / 100 : ℝ) ≤ (40 * 𝒜 n) ^ 2 := by
      rw [← 𝓗]
      exact 𝒳 (by linarith) (by norm_num)
    have hk_pow_le : (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) := by
      have h1 : (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ)) ≤ (k : ℝ) ^ (-(106 / 100 : ℝ)) := 𝒳 hk_ge1 (by norm_num)
      have h2 : (k : ℝ) ^ (-(106 / 100 : ℝ)) = (k : ℝ) ^ (-(6 / 100 : ℝ)) * (1 / (k : ℝ)) := by
        rw [one_div, ← 𝕍, ← 𝓣 hk_pos]; norm_num
      have h3 : (k : ℝ) ^ (-(6 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 100 : ℝ)) := by
        have h4 : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (-(6 / 100 : ℝ)) = (n : ℝ) ^ (-(3 / 100 : ℝ)) := by
          rw [← 𝓢 hn_pos.le]; norm_num
        rw [← h4, 𝓭 hk_pos.le, 𝓭 (𝒲 hn_pos.le _)]
        apply inv_anti₀ (𝓋 (𝓋 hn_pos _) _)
        exact 𝓧 (𝒲 hn_pos.le _) hk_gt_sqrt.le (by norm_num)
      calc _ ≤ (k : ℝ) ^ (-(6 / 100 : ℝ)) * (1 / (k : ℝ)) := h2 ▸ h1
        _ ≤ (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right h3 (by positivity)
    calc 𝒞 52 * (m_k : ℝ) ^ (4 * ((201 / 200 : ℝ) * 𝒜 2 - 1))
        ≤ 𝒞 52 * ((40 * 𝒜 n) ^ (121 / 100 : ℝ) * (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hm121.trans hm_lb) (𝒭 _).le
      _ ≤ 𝒞 52 * ((40 * 𝒜 n) ^ 2 * ((n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h40_le hk_pow_le (𝒲 hk_pos.le _) (by positivity)) (𝒭 _).le
      _ = 𝒞 52 * (40 * 𝒜 n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) := by ring
  have hrem_term : (((2 ^ 12 : ℝ) * (m_k : ℝ) ^ 5) ^ 4) * deltaP4 M n K_tot ≤
      (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by
    have hmk_le_n88 : (m_k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) := by
      calc (m_k : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒜 n) := hmk_le_real
        _ ≤ (k : ℝ) ^ (88 / 100 : ℝ) / 1 := div_le_div_of_nonneg_left (𝒲 hk_pos.le _) one_pos (by linarith)
        _ = (k : ℝ) ^ (88 / 100 : ℝ) := div_one _
        _ ≤ (n : ℝ) ^ (88 / 100 : ℝ) := hk88_le
    have hpow_le : (((2 ^ 12 : ℝ) * (m_k : ℝ) ^ 5) ^ 4) ≤ (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmk_rpos.le hmk_le_n88 5) (by positivity)) 4
    have hdel_nn : 0 ≤ deltaP4 M n K_tot := 𝒺 (fun d _ => 𝒺 (fun c _ => deltaP4Term_nonneg M n K_tot d c))
    exact mul_le_mul hpow_le hΔ_n hdel_nn (by positivity)
  linarith

lemma prob_div_termC_per_k {M n : ℕ} {θ : ℝ} (hM : 1 ≤ M) (hn100 : 100 ≤ n)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 2)
    (hlog5 : (5 : ℝ) ≤ 𝒜 n)
    (hm_min_200 : 200 ≤ ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊)
    (hm_max_le_half : (⌊θ * (n : ℝ) / (20 * 𝒜 n)⌋₊ : ℝ) ≤ (n : ℝ) / 2)
    (hm_min_vs_k : (n : ℝ) ^ (1 / 5 : ℝ) + 1 ≤ (n : ℝ) ^ (44 / 100 : ℝ) / (20 * 𝒜 n))
    (h88_le_θn : (n : ℝ) ^ (88 / 100 : ℝ) ≤ θ * (n : ℝ))
    (hnu_room : (⌈10 * 𝒜 n⌉₊ : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))
    (hΔ_n : deltaP4 M n ⌊θ * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊ ≤ (n : ℝ) ^ (-30 : ℝ))
    {k : ℕ} (hk : k ∈ 𝒨 (𝕐 n + 1) ⌊θ * (n : ℝ)⌋₊) :
    let m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
    let m_max := ⌊θ * (n : ℝ) / (20 * 𝒜 n)⌋₊
    let ν := ⌈10 * 𝒜 n⌉₊
    let ktups : Finset (Fin 4 → ℕ) := 𝒾 (fun _ : Fin 4 => 𝔳 (k - ν) k)
    let E_C_term (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
      GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
    ∑ kt ∈ ktups, prob M n (E_C_term kt) ≤
      (11 * 𝒜 n) ^ 4 * (𝒞 52 * (40 * 𝒜 n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ))) +
      (11 * 𝒜 n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by
  dsimp only
  set K_tot := ⌊θ * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
  set m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  set m_max := ⌊θ * (n : ℝ) / (20 * 𝒜 n)⌋₊
  set ν := ⌈10 * 𝒜 n⌉₊
  let ktups : Finset (Fin 4 → ℕ) := 𝒾 (fun _ : Fin 4 => 𝔳 (k - ν) k)
  let E_C_term (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
    GoodAnatomy (M := M) (n := n) m_min m_max a ∧
      ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog_pos : (0 : ℝ) < 𝒜 n := by linarith
  rw [𝒵] at hk
  have hk_gt_sqrt : (n : ℝ) ^ (1 / 2 : ℝ) < (k : ℝ) := by
    have hsq : n < k ^ 2 := by
      have := Nat.lt_succ_sqrt n
      have hle : 𝕐 n + 1 ≤ k := hk.1
      nlinarith
    have hsq_r : (n : ℝ) < (k : ℝ) ^ 2 := by exact_mod_cast hsq
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    calc (n : ℝ) ^ (1 / 2 : ℝ) < ((k : ℝ) ^ 2) ^ (1 / 2 : ℝ) := 𝕽 hn_pos.le hsq_r (by norm_num)
      _ = (k : ℝ) := by rw [← 𝓗, ← 𝓢 hk_pos.le]; norm_num
  have hk_pos : (0 : ℝ) < k := lt_trans (𝓋 hn_pos _) hk_gt_sqrt
  have hk_le_θn : (k : ℝ) ≤ θ * (n : ℝ) := by
    have h1 : (k : ℝ) ≤ (⌊θ * (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast hk.2
    exact h1.trans (𝔙 (by positivity))
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by nlinarith
  set m_k := ⌊(k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒜 n)⌋₊
  have hk88_ge : (n : ℝ) ^ (44 / 100 : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) := by
    calc (n : ℝ) ^ (44 / 100 : ℝ) = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (88 / 100 : ℝ) := by
          rw [← 𝓢 hn_pos.le]; norm_num
      _ ≤ (k : ℝ) ^ (88 / 100 : ℝ) := 𝓧 (𝒲 hn_pos.le _) hk_gt_sqrt.le (by norm_num)
  have hk88_le : (k : ℝ) ^ (88 / 100 : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) := 𝓧 hk_pos.le hk_le_n (by norm_num)
  have hmk_lo : m_min ≤ m_k := by
    apply 𝕟
    have h1 : (n : ℝ) ^ (44 / 100 : ℝ) / (20 * 𝒜 n) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒜 n) :=
      div_le_div_of_nonneg_right hk88_ge (by positivity)
    linarith
  have hmk_hi : m_k ≤ m_max := by
    apply 𝕟
    exact div_le_div_of_nonneg_right (hk88_le.trans h88_le_θn) (by positivity)
  have hmk_200 : 200 ≤ m_k := le_trans hm_min_200 hmk_lo
  have hmk_le_real : (m_k : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒜 n) := 𝔙 (by positivity)
  have hmk_ge_half : (k : ℝ) ^ (88 / 100 : ℝ) / (40 * 𝒜 n) ≤ (m_k : ℝ) := by
    have hlt : (k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒜 n) < (m_k : ℝ) + 1 := 𝔥 ((k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒜 n))
    have hhalf : (k : ℝ) ^ (88 / 100 : ℝ) / (40 * 𝒜 n) =
        (1 / 2 : ℝ) * ((k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒜 n)) := by ring
    have h200 : (200 : ℝ) ≤ m_k := by exact_mod_cast hmk_200
    linarith
  have hdeg_sieve_le : (⌊8 * (m_k : ℝ) * 𝒜 (2 * (m_k : ℝ))⌋₊ : ℝ) +
      ((2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by
    have h2mk_le_n : 2 * (m_k : ℝ) ≤ n := by
      have : (m_k : ℝ) ≤ m_max := by exact_mod_cast hmk_hi
      linarith
    have hlog_2mk : 𝒜 (2 * (m_k : ℝ)) ≤ 𝒜 n := 𝒴 (by positivity) h2mk_le_n
    have h1 : (⌊8 * (m_k : ℝ) * 𝒜 (2 * (m_k : ℝ))⌋₊ : ℝ) ≤ (2 / 5 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by
      have h200' : (200 : ℝ) ≤ m_k := by exact_mod_cast hmk_200
      have hlog_nn : 0 ≤ 𝒜 (2 * (m_k : ℝ)) := 𝓨 (by linarith)
      calc (⌊8 * (m_k : ℝ) * 𝒜 (2 * (m_k : ℝ))⌋₊ : ℝ)
          ≤ 8 * (m_k : ℝ) * 𝒜 (2 * (m_k : ℝ)) := 𝔙 (by positivity)
        _ ≤ 8 * ((k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒜 n)) * 𝒜 n := by
            have hmul := mul_le_mul hmk_le_real hlog_2mk hlog_nn (by positivity)
            linarith
        _ = (2 / 5 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by field_simp; norm_num
    have h2 : ((2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) : ℕ) : ℝ) ≤
        (1 / 10 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by
      have hceil_le : (⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ : ℝ) ≤ 4 * 𝒜 n := by
        have hmax_le_n : ((max 11 (m_k / 24) : ℕ) : ℝ) ≤ n := by
          have : max 11 (m_k / 24) ≤ n := max_le (by omega) (by
            have : m_k ≤ n := by exact_mod_cast (show (m_k : ℝ) ≤ n by linarith)
            omega)
          exact_mod_cast this
        have hlog_max : 𝒜 ((max 11 (m_k / 24) : ℕ) : ℝ) ≤ 𝒜 n := 𝒴 (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) hmax_le_n
        have hlog_max_nn : 0 ≤ 𝒜 ((max 11 (m_k / 24) : ℕ) : ℝ) := 𝓨 (by exact_mod_cast (le_trans (by omega : 1 ≤ 11) (le_max_left 11 _)))
        have hlt := 𝓑 (show 0 ≤ (3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m_k / 24) : ℕ) : ℝ) by linarith)
        linarith
      have hdiv_le : ((m_k / 24 : ℕ) : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (480 * 𝒜 n) := by
        have h1' : ((m_k / 24 : ℕ) : ℝ) ≤ (m_k : ℝ) / 24 := by
          rw [le_div_iff₀ (by norm_num)]; exact_mod_cast 𝕼 m_k 24
        calc ((m_k / 24 : ℕ) : ℝ) ≤ (m_k : ℝ) / 24 := h1'
          _ ≤ ((k : ℝ) ^ (88 / 100 : ℝ) / (20 * 𝒜 n)) / 24 := by linarith
          _ = (k : ℝ) ^ (88 / 100 : ℝ) / (480 * 𝒜 n) := by ring
      have hmul := mul_le_mul hceil_le hdiv_le (𝓔 _) (by positivity)
      have hrew : 4 * 𝒜 n * ((k : ℝ) ^ (88 / 100 : ℝ) / (480 * 𝒜 n)) = (1 / 120 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by
        field_simp; norm_num
      have hk88_nn : 0 ≤ (k : ℝ) ^ (88 / 100 : ℝ) := 𝒲 hk_pos.le _
      rw [𝕒, 𝕒, 𝕠]
      linarith
    linarith
  have hK_tot_k : k + ⌊8 * (m_k : ℝ) * 𝒜 (2 * (m_k : ℝ))⌋₊ +
      2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) ≤ K_tot := by
    apply 𝔺
    rw [𝔾, 𝔾]
    linarith
  have hper_kt : ∀ kt ∈ ktups, prob M n (E_C_term kt) ≤ 𝒞 52 * (40 * 𝒜 n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) +
      (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by
    intro kt hkt
    have hkt_mem : ∀ i : Fin 4, k - ν < kt i ∧ kt i ≤ k := fun i =>
      𝖁.mp (𝒯.mp hkt i)
    have hk_lo_kt : ∀ i : Fin 4, ⌊8 * (m_k : ℝ) * 𝒜 (2 * (m_k : ℝ))⌋₊ +
        2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) ≤ kt i := by
      intro i
      have h1 : (k : ℝ) - (ν : ℝ) ≤ (kt i : ℝ) := by
        have := (hkt_mem i).1
        by_cases hknu : ν ≤ k
        · have : k - ν ≤ kt i := by omega
          have hcast : ((k - ν : ℕ) : ℝ) ≤ (kt i : ℝ) := by exact_mod_cast this
          rwa [𝕮 hknu] at hcast
        · have : (k : ℝ) - (ν : ℝ) ≤ 0 := by
            have : (k : ℝ) < (ν : ℝ) := by exact_mod_cast (not_le.mp hknu)
            linarith
          linarith [𝓔 (α := ℝ) (kt i)]
      have hk88_le_k : (k : ℝ) ^ (88 / 100 : ℝ) ≤ (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        calc (k : ℝ) ^ (88 / 100 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) := 𝒳 hk1 (by norm_num)
          _ = k := 𝔀 _
      exact_mod_cast (show ((⌊8 * (m_k : ℝ) * 𝒜 (2 * (m_k : ℝ))⌋₊ +
          2 * ⌈(3 : ℝ) / 2 + 2 * 𝒜 ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) : ℕ) : ℝ) ≤ (kt i : ℝ) by
        rw [𝔾]; linarith)
    exact prob_div_termC_per_kt hM hn1 hlog5 hk_gt_sqrt hmk_200 hmk_lo hmk_hi hmk_le_real
      hmk_ge_half hk88_le hK_tot_k hΔ_n kt hk_lo_kt (fun i => (hkt_mem i).2)
  have hcard_kt : (ktups.card : ℝ) ≤ (11 * 𝒜 n) ^ 4 := by
    have h1 : ktups.card ≤ ν ^ 4 := by
      rw [𝓿]
      calc ∏ _i : Fin 4, (𝔳 (k - ν) k).card
          ≤ ∏ _i : Fin 4, ν := 𝕃 (fun _ _ => by simp [Nat.card_Ioc]; omega)
        _ = ν ^ 4 := by simp
    have h2 : (ktups.card : ℝ) ≤ (ν : ℝ) ^ 4 := by exact_mod_cast h1
    have hnu_le : (ν : ℝ) ≤ 11 * 𝒜 n := by
      have := 𝓑 (show 0 ≤ 10 * 𝒜 n by positivity)
      linarith
    exact h2.trans (pow_le_pow_left₀ (𝓔 _) hnu_le 4)
  calc ∑ kt ∈ ktups, prob M n (E_C_term kt)
      ≤ ∑ _kt ∈ ktups,
          (𝒞 52 * (40 * 𝒜 n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) +
           (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) := 𝒢 hper_kt
    _ = (ktups.card : ℝ) *
          (𝒞 52 * (40 * 𝒜 n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) +
           (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) := by
        rw [𝓀, nsmul_eq_mul]
    _ ≤ (11 * 𝒜 n) ^ 4 *
          (𝒞 52 * (40 * 𝒜 n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) +
           (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_kt (by positivity)
    _ = _ := by ring

lemma prob_div_termC_le {M n : ℕ} {θ : ℝ} (hM : 1 ≤ M) (hn100 : 100 ≤ n)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 2)
    (hlog5 : (5 : ℝ) ≤ 𝒜 n)
    (hm_min_200 : 200 ≤ ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊)
    (hm_max_le_half : (⌊θ * (n : ℝ) / (20 * 𝒜 n)⌋₊ : ℝ) ≤ (n : ℝ) / 2)
    (hm_min_vs_k : (n : ℝ) ^ (1 / 5 : ℝ) + 1 ≤ (n : ℝ) ^ (44 / 100 : ℝ) / (20 * 𝒜 n))
    (h88_le_θn : (n : ℝ) ^ (88 / 100 : ℝ) ≤ θ * (n : ℝ))
    (hnu_room : (⌈10 * 𝒜 n⌉₊ : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))
    (hΔ_n : deltaP4 M n ⌊θ * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊ ≤ (n : ℝ) ^ (-30 : ℝ))
    (herr3 : 𝒞 52 * ((11 * 𝒜 n) ^ 4) * (40 * 𝒜 n) ^ 2 * (2 * 𝒜 n) * (n : ℝ) ^ (-(3 / 100 : ℝ)) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)))
    (herr4 : (n : ℝ) * ((11 * 𝒜 n) ^ 4) * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ))) :
    let m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
    let m_max := ⌊θ * (n : ℝ) / (20 * 𝒜 n)⌋₊
    let ν := ⌈10 * 𝒜 n⌉₊
    let ks := 𝒨 (𝕐 n + 1) ⌊θ * (n : ℝ)⌋₊
    let ktups (k : ℕ) : Finset (Fin 4 → ℕ) := 𝒾 (fun _ : Fin 4 => 𝔳 (k - ν) k)
    let E_C_term (_k : ℕ) (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
      GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
    ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term k kt) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
  dsimp only
  set m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  set m_max := ⌊θ * (n : ℝ) / (20 * 𝒜 n)⌋₊
  set ν := ⌈10 * 𝒜 n⌉₊
  set c : ℝ := 1 / 1000000
  let ks := 𝒨 (𝕐 n + 1) ⌊θ * (n : ℝ)⌋₊
  let ktups (k : ℕ) : Finset (Fin 4 → ℕ) := 𝒾 (fun _ : Fin 4 => 𝔳 (k - ν) k)
  let E_C_term (_k : ℕ) (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
    GoodAnatomy (M := M) (n := n) m_min m_max a ∧
      ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
  have hn1 : 1 ≤ n := by omega
  have hlog_pos : (0 : ℝ) < 𝒜 n := by linarith
  have hper_k : ∀ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term k kt) ≤
      (11 * 𝒜 n) ^ 4 * (𝒞 52 * (40 * 𝒜 n) ^ 2 * (n                      : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ))) +
      (11 * 𝒜 n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) :=
    fun k hk => prob_div_termC_per_k hM hn100 hθ_pos hθ_le hlog5 hm_min_200 hm_max_le_half
      hm_min_vs_k h88_le_θn hnu_room hΔ_n hk
  have hks_sub : ks ⊆ 𝒨 1 n := by
    intro k hk
    rw [𝒵] at hk ⊢
    refine ⟨by omega, ?_⟩
    have h1 : (⌊θ * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) := (𝔙 (by positivity)).trans (by nlinarith)
    exact le_trans hk.2 (by exact_mod_cast h1)
  have hharm : ∑ k ∈ ks, (1 / (k : ℝ)) ≤ 2 * 𝒜 n := by
    calc ∑ k ∈ ks, (1 / (k : ℝ))
        ≤ ∑ k ∈ 𝒨 1 n, (1 / (k : ℝ)) := 𝒩 hks_sub (fun k _ _ => by positivity)
      _ ≤ 1 + 𝒜 n := harmonic_le_one_add_log n hn1
      _ ≤ 2 * 𝒜 n := by linarith
  have hks_card : (ks.card : ℝ) ≤ n := by
    have h1 : ks.card ≤ (𝒨 1 n).card := 𝓥 hks_sub
    have h2 : (𝒨 1 n).card = n := by rw [𝕓]; omega
    exact_mod_cast (h2 ▸ h1)
  calc ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term k kt)
      ≤ ∑ k ∈ ks, ((11 * 𝒜 n) ^ 4 * (𝒞 52 * (40 * 𝒜 n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ))) +
          (11 * 𝒜 n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) := 𝒢 hper_k
    _ = ((11 * 𝒜 n) ^ 4 * (𝒞 52 * (40 * 𝒜 n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)))) * (∑ k ∈ ks, 1 / (k : ℝ)) +
        (ks.card : ℝ) * ((11 * 𝒜 n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) := by
        rw [𝒷, 𝓀, nsmul_eq_mul, 𝒪]
        congr 1; apply 𝒠 rfl; intro _ _; ring
    _ ≤ ((11 * 𝒜 n) ^ 4 * (𝒞 52 * (40 * 𝒜 n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)))) * (2 * 𝒜 n) +
        (n : ℝ) * ((11 * 𝒜 n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hharm (by positivity)
        · exact mul_le_mul_of_nonneg_right hks_card (by positivity)
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-c) + (1 / 4 : ℝ) * (n : ℝ) ^ (-c) := by
        apply add_le_add
        · linarith [show ((11 * 𝒜 n) ^ 4 * (𝒞 52 * (40 * 𝒜 n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)))) * (2 * 𝒜 n) = 𝒞 52 * ((11 * 𝒜 n) ^ 4) * (40 * 𝒜 n) ^ 2 * (2 * 𝒜 n) * (n : ℝ) ^ (-(3 / 100 : ℝ)) by ring]
        · linarith [herr4, show (n : ℝ) * ((11 * 𝒜 n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) =
            (n : ℝ) * ((11 * 𝒜 n) ^ 4) * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) by ring]
    _ = (1 / 2 : ℝ) * (n : ℝ) ^ (-c) := by ring

/- ### Main Theorem: `OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H3` -/

theorem bskk_H3 : OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H3 := by
  unfold OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H3
  intro M hM θ hθ_pos hθ_le hΔ_exists
  obtain ⟨n₀, hΔ⟩ := hΔ_exists
  set c : ℝ := 1 / 1000000
  refine ⟨1, c, one_pos, by positivity, ?_⟩
  have hev_all := ((eventually_bskk_params hθ_pos hθ_le n₀).and eventually_bskk_err1).and
    (((eventually_bskk_err2 hθ_pos hθ_le).and eventually_bskk_err3).and eventually_bskk_err4)
  obtain ⟨n₁, hn₁⟩ := Į.mp hev_all
  refine ⟨n₁, fun n hn => ?_⟩
  obtain ⟨⟨⟨hn0, hn100, hlog5, hm_min_200, hm_min_le_max, hm_max_le_half, hdeg_cp, hK_cp,
    hm_min_vs_k, h88_le_θn, hnu_room⟩, herr1⟩, ⟨⟨herr2, herr3⟩, herr4⟩⟩ := hn₁ n hn
  set K_tot := ⌊θ * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
  set m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  set m_max := ⌊θ * (n : ℝ) / (20 * 𝒜 n)⌋₊
  set K_deg_cp := ⌊θ * (n : ℝ) / 2⌋₊
  set ν := ⌈10 * 𝒜 n⌉₊
  have hn1 : 1 ≤ n := by omega
  have hΔ_n : deltaP4 M n K_tot ≤ (n : ℝ) ^ (-30 : ℝ) := hΔ n hn0
  let E_div (a : Fin n → Fin (M + 1)) : Prop :=
    ∃ g : ℤ[X], g.Monic ∧ n < g.natDegree ^ 2 ∧ (g.natDegree : ℝ) ≤ θ * (n : ℝ) ∧
      g ∣ Green93.monicPoly fun j => (a j : ℕ)
  let E_A (a : Fin n → Fin (M + 1)) : Prop := ∃ i : Fin 4, (X : (ZMod (p4 i))[X]) ^ ν ∣ A_mod (p4 i) a
  let E_B (a : Fin n → Fin (M + 1)) : Prop := ¬ GoodAnatomy (M := M) (n := n) m_min m_max a
  let ks := 𝒨 (𝕐 n + 1) ⌊θ * (n : ℝ)⌋₊
  let ktups (k : ℕ) : Finset (Fin 4 → ℕ) := 𝒾 (fun _ : Fin 4 => 𝔳 (k - ν) k)
  let E_C_term (_k : ℕ) (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
    GoodAnatomy (M := M) (n := n) m_min m_max a ∧
      ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
  have hsplit : prob M n E_div ≤
      prob M n E_A + prob M n E_B + ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term k kt) := by
    have hcov : ∀ a ∈ sampleSpace M n, E_div a →
        E_A a ∨ E_B a ∨ ∃ k ∈ ks, ∃ kt ∈ ktups k, E_C_term k kt a := by
      intro a _ ⟨g, hgm, hlo, hhi, hdvd⟩
      by_cases hA : E_A a
      · exact Or.inl hA
      · by_cases hB : E_B a
        · exact Or.inr (Or.inl hB)
        · right; right
          have hgood : GoodAnatomy (M := M) (n := n) m_min m_max a := not_not.mp hB
          set k := g.natDegree
          have hk_mem : k ∈ ks := by
            rw [𝒵]
            refine ⟨?_, 𝔺 hhi⟩
            by_contra hle; push Not at hle
            have hsq : k ^ 2 ≤ (𝕐 n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            have := Nat.sqrt_le n
            nlinarith
          have hnu_le_k : ν ≤ k := by
            have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
            have hk_pos : (0 : ℝ) < k := by
              have : 0 < k := by have := (𝒵.mp hk_mem).1; omega
              exact_mod_cast this
            have hsq_r : (n : ℝ) < (k : ℝ) ^ 2 := by exact_mod_cast hlo
            have hsqrt_lt : (n : ℝ) ^ (1 / 2 : ℝ) < (k : ℝ) := by
              calc (n : ℝ) ^ (1 / 2 : ℝ) < ((k : ℝ) ^ 2) ^ (1 / 2 : ℝ) := 𝕽 hn_pos.le hsq_r (by norm_num)
                _ = (k : ℝ) := by rw [← 𝓗, ← 𝓢 hk_pos.le]; norm_num
            have hle_r : (ν : ℝ) ≤ (k : ℝ) := by linarith
            exact_mod_cast hle_r
          have hexE : ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X],
              E.Monic ∧ E.coeff 0 ≠ 0 ∧ k - ν < E.natDegree ∧ E.natDegree ≤ k ∧ E ∣ A_mod (p4 i) a := by
            intro i
            let gp := g.map (𝔁 (ZMod (p4 i)))
            have hgpm : gp.Monic := hgm.map _
            have hgp_deg : gp.natDegree = k := hgm.natDegree_map _
            have hgp_dvd : gp ∣ A_mod (p4 i) a := 𝖑 _ hdvd
            obtain ⟨r, E, hEm, hEc0, hgeq⟩ := exists_X_pow_mul_coeff_zero_ne gp hgpm
            have hr_lt : r < ν := by
              by_contra hge; push Not at hge
              apply hA
              refine ⟨i, ?_⟩
              calc (X : (ZMod (p4 i))[X]) ^ ν ∣ X ^ r := pow_dvd_pow X hge
                _ ∣ gp := ⟨E, hgeq⟩
                _ ∣ A_mod (p4 i) a := hgp_dvd
            have hdeg_add : r + E.natDegree = k := by
              rw [← hgp_deg, hgeq, 𝒼 (pow_ne_zero r 𝕂.ne_zero) hEm.ne_zero, 𝔢]
            have hE_dvd : E ∣ A_mod (p4 i) a := dvd_trans ⟨X ^ r, by rw [mul_comm, hgeq]⟩ hgp_dvd
            exact ⟨E, hEm, hEc0, by omega, by omega, hE_dvd⟩
          choose E hEm hEc0 hElo hEhi hEdvd using hexE
          refine ⟨k, hk_mem, fun i => (E i).natDegree, ?_, hgood, fun i => ⟨E i, hEm i, hEc0 i, rfl, hEdvd i⟩⟩
          rw [𝒯]
          intro i
          exact 𝖁.mpr ⟨hElo i, hEhi i⟩
    calc prob M n E_div
        ≤ prob M n (fun a => E_A a ∨ (E_B a ∨ ∃ k ∈ ks, ∃ kt ∈ ktups k, E_C_term k kt a)) := prob_mono M n hcov
      _ ≤ prob M n E_A + prob M n (fun a => E_B a ∨ ∃ k ∈ ks, ∃ kt ∈ ktups k, E_C_term k kt a) :=
          prob_union_le M n E_A _
      _ ≤ prob M n E_A + (prob M n E_B + prob M n (fun a => ∃ k ∈ ks, ∃ kt ∈ ktups k, E_C_term k kt a)) :=
          add_le_add le_rfl (prob_union_le M n E_B _)
      _ ≤ prob M n E_A + (prob M n E_B + ∑ k ∈ ks, prob M n (fun a => ∃ kt ∈ ktups k, E_C_term k kt a)) :=
          add_le_add le_rfl (add_le_add le_rfl (prob_bUnion_le M n ks _))
      _ ≤ prob M n E_A + (prob M n E_B + ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term k kt)) :=
          add_le_add le_rfl (add_le_add le_rfl (𝒢 (fun k _ => prob_bUnion_le M n (ktups k) _)))
      _ = _ := by ring
  have hprobA : prob M n E_A ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-c) := by
    have h1 : prob M n E_A ≤ ∑ i : Fin 4, prob M n (fun a => (X : (ZMod (p4 i))[X]) ^ ν ∣ A_mod (p4 i) a) := by
      have hsub : ∀ a ∈ sampleSpace M n, E_A a → ∃ i ∈ (𝒣 : Finset (Fin 4)), (X : (ZMod (p4 i))[X]) ^ ν ∣ A_mod (p4 i) a :=
        fun a _ ⟨i, hi⟩ => ⟨i, 𝒤 i, hi⟩
      exact (prob_mono M n hsub).trans (prob_bUnion_le M n 𝒣 _)
    have hnu1 : 1 ≤ ν := 𝒸.mpr (fun h => by
      have h1 : 10 * 𝒜 n ≤ (ν : ℝ) := 𝔔 _
      rw [h, 𝔡] at h1; linarith)
    have h2 : ∑ i : Fin 4, prob M n (fun a => (X : (ZMod (p4 i))[X]) ^ ν ∣ A_mod (p4 i) a) ≤
        4 * (2 / 3 : ℝ) ^ (ν - 1) := by
      calc _ ≤ ∑ _i : Fin 4, (2 / 3 : ℝ) ^ (ν - 1) := 𝒢 (fun i _ => prob_X_pow_dvd_le (p := p4 i) hM hn1 hnu1)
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
  have hprobC : ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term k kt) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-c) :=
    prob_div_termC_le hM hn100 hθ_pos hθ_le hlog5 hm_min_200 hm_max_le_half hm_min_vs_k h88_le_θn
      hnu_room hΔ_n herr3 herr4
  have hprob_total : prob M n E_div ≤ 1 * (n : ℝ) ^ (-c) := by linarith
  have hset_eq : {a : Fin n → Fin (M + 1) |
      (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
      ∃ g : ℤ[X], g.Monic ∧ n < g.natDegree ^ 2 ∧ (g.natDegree : ℝ) ≤ θ * (n : ℝ) ∧
        g ∣ Green93.monicPoly fun j => (a j : ℕ)} =
      ↑((sampleSpace M n).filter E_div) := by
    ext a
    simp only [ě, 𝒝, sampleSpace, 𝒤, true_and, Set.mem_ofPred_eq, E_div]
  rw [hset_eq, Set.ncard_coe_finset]
  unfold prob at hprob_total
  have hden_pos : (0 : ℝ) < ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by positivity
  exact (div_le_iff₀ hden_pos).mp hprob_total


end BSKK

theorem OMA.solution : OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H3 :=
  BSKK.bskk_H3
