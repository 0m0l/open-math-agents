import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2
import Mathlib
open Algebra renaming IsIntegral → 𝓅,smul_def → 𝓏,algebraMap_eq_smul_one → 𝓐,FiniteType → 𝓮,adjoin → 𝔃,self_mem_adjoin_singleton → 𝔑,ofId → 𝕢,adjoin_singleton_eq_range_aeval → ĉ,adjoin_le → Ċ,adjoin_eq_top_of_intermediateField → ċ
open Algebra.IsIntegral renaming tower_top → 𝕛,isIntegral → 𝕝,finite → 𝕞
open Complex renaming mul_re → 𝒳,star_def → 𝒹,ofReal_ne_zero → 𝒺,sub_re → 𝒻,real_smul → 𝒾,analyticAt_iff_eventually_differentiableAt → 𝓆,continuous_re → 𝓉,re_sum → 𝓎,I → 𝓙,ext → 𝓡,ofReal_re → 𝓣,norm_exp → 𝓨,differentiable_exp → 𝓯,normSq_eq_norm_sq → 𝓲,exp → 𝓳,ofReal_im → 𝓴,norm_le_of_forall_mem_frontier_norm_le → 𝓵,zero_re → 𝓹,conj_im → 𝓺,one_re → 𝔁,add_re → 𝔂,re → 𝔊,im → 𝔋,reLm → 𝔒,conj_conj → 𝔓,add_conj → 𝔙,two_pi_I_ne_zero → 𝔤,ofReal_natCast → 𝔪,ofReal_pow → 𝔾,nonneg_iff → 𝔿,mul_conj → 𝕇,sub_im → 𝕐,normSq → 𝕑,neg_re → 𝕒,neg_im → 𝕓,div_im → 𝕔,re_ofReal_mul → 𝖍,re_ofNat → 𝖎,re_le_norm → 𝖏,reCLM → 𝖐,rank_real_complex → 𝖑,ofReal_sum → 𝖒,ofReal_prod → 𝖓,ofReal_one → 𝖔,ofReal_mul → 𝖕,ofReal_injective → 𝖖,norm_real → 𝖗,norm_eventually_eq_of_isLocalMax → 𝖘,normSq_nonneg → 𝖙,normSq_apply → 𝖚,mul_im → 𝖛,isCoveringMap_exp → 𝖜,inv_def → 𝖝,im_ofNat → 𝖞,exp_nat_mul → 𝖟,exp_eq_exp_iff_exists_int → Ā,div_ofReal_re → ā,differentiableOn_update_limUnder_of_bddAbove → Ă,conj_re → ă,abs_re_le_norm → Ą,I_re → ą,I_ne_zero → Ć,I_mul_im → ć,I_im → Ĉ
open Filter renaming eventually_all → 𝒭
open Filter.Eventually renaming of_forall → 𝒶
open Finite renaming of_injective → 𝔺
open Finset renaming univ → 𝒝,mem_univ → 𝒡,sum_congr → 𝒣,mem_filter → 𝒦,mul_sum → 𝒧,mem_image → 𝒩,sum_add_distrib → 𝒬,card_image_of_injective → 𝒱,prod_mul_distrib → 𝒲,sum_sub_distrib → 𝒴,prod_ne_zero_iff → 𝒽,sum_nonneg → 𝓂,mem_erase → 𝓄,sum_mul → 𝓈,sum_comm → 𝓊,sum_eq_zero_iff_of_nonneg → 𝓌,mem_image_of_mem → 𝓑,eq_of_subset_of_card_le → 𝓒,card_le_card → 𝓠,sum_eq_zero → 𝓢,mul_prod_erase → 𝓩,single_le_sum → 𝓪,prod_eq_zero → 𝓬,subset_univ → 𝓰,image_image → 𝓱,card_univ → 𝓷,mem_powersetCard → 𝓸,ne_of_mem_erase → 𝓼,image_singleton → 𝓽,card_filter_add_card_filter_not → 𝔆,prod_ite_mem → 𝔉,prod_insert → 𝔌,mem_product → 𝔍,card_filter → 𝔎,card_eq_one → 𝔏,sum_insert → 𝔔,sum_filter → 𝔕,prod_const → 𝔖,prod_congr → 𝔗,prod_boole → 𝔘,card_map → 𝔛,exists_subset_card_eq → 𝔜,le_sup → 𝔥,mem_of_mem_erase → 𝔩,sum_neg_distrib → 𝔭,sum_const_zero → 𝔳,mem_union_left → 𝔴,sum_eq_single → 𝔵,singleton_inj → 𝔶,mem_singleton → 𝔷,card_eq_zero → 𝔹,sum_ite_eq' → 𝕀,mem_biUnion → 𝕁,card_eq_two → 𝕂,sum_subset → 𝕄,prod_image → 𝕅,mem_insert → 𝕆,mem_range → 𝕌,mem_map → 𝕚,univ_product_univ → Ĩ,univ_inter → ĩ,sup_le → Ī,sum_subtype_eq_sum_filter → ī,sum_smul → Ĭ,sum_range_succ → ĭ,sum_product → Į,sum_le_sum → į,sum_ite_eq → İ,subtype_univ → ı,subset_singleton_iff → Ĳ,subset_iff_eq_of_card_le → ĳ,subset_empty → Ĵ,ssubset_iff_subset_ne → ĵ,range → Ķ,prod_erase_mul → ķ,prod_eq_zero_iff → ĸ,prod_const_one → Ĺ,piecewise → ĺ,pair_comm → Ļ,one_lt_card_iff → ļ,one_lt_card → Ľ,not_nonempty_iff_eq_empty → ľ,min'_mem → Ŀ,min'_le → ŀ,mem_union_right → Ł,mem_singleton_self → ł,mem_compl → Ń,induction_on → ń,image_univ_of_surjective → Ņ,image_subset_iff → ņ,image_sdiff → Ň,image_insert → ň,finite_toSet → ŉ
open Fintype renaming card → 𝒸,card_fin → 𝓶,equivFinOfCardEq → 𝔣,prod_equiv → 𝔸,card_coe → 𝕃,sum_sum_type → 𝖇,prod_sum_type → 𝖈,equivOfCardEq → 𝖉,card_perm → 𝖊,card_congr → 𝖋,bijective_iff_injective_and_card → 𝖌
open Function renaming Injective → 𝒞,update → 𝒷,comp_def → 𝓗,comp_apply → 𝓚,update_of_ne → 𝓥,Surjective → 𝓫,Bijective → 𝖆
open Int renaming mem_zmultiples_iff → 𝔄,cast_natCast → 𝕡,cast_mul → 𝕩
open Matrix renaming diagonal → 𝒢,star_eq_conjTranspose → 𝒤,mul_assoc → 𝒯,mul_apply → 𝒰,det → 𝒿,mul_diagonal → 𝓃,det_mul → 𝓇,reindexAlgEquiv → 𝓓,smul_apply → 𝓘,diagonal_mul → 𝓜,conjTranspose_permMatrix → 𝓧,updateRow_apply → 𝓻,diagonal_apply → 𝓿,isHermitian_mul_mul_conjTranspose → 𝔀,det_one → 𝔅,mul_nonsing_inv_cancel_left → 𝔐,conjTranspose_apply → 𝔟,exp_add_of_commute → 𝔢,charpoly_diagonal → 𝔦,submatrix_apply → 𝔬,permMatrix_one → 𝔰,permMatrix_mul → 𝔱,diagonalAlgHom → 𝔲,trace_sub → 𝕈,sum_apply → 𝕉,add_apply → 𝕊,reindex → 𝕗,mul_sub → 𝕘,add_mul → 𝕙,trace → 𝕣,zero_mul → Č,trace_mul_cycle' → č,trace_mul_conjTranspose_self_eq_zero_iff → Ď,sub_mul → ď,scalar_apply → Đ,row → đ,one_mul → Ē,one_apply_ne → ē,one_apply_eq → Ĕ,one_apply → ĕ,of → Ė,nonsing_inv_mul_cancel_right → ė,nonsing_inv_mul → Ę,mul_zero → ę,mul_one → Ě,mul_add → ě,mem_unitaryGroup_iff → Ĝ,isHermitian_mul_conjTranspose_self → ĝ,eval_charpoly → Ğ,det_transpose → ğ,det_smul → Ġ,det_reindexAlgEquiv → ġ,det_piecewise_one_eq_submatrix_det → Ģ,det_diagonal → ģ,det_conjTranspose → Ĥ,det_apply' → ĥ,conjTranspose_reindex → Ħ,charpoly_mul_comm → ħ
open Multiset renaming prod_cons → 𝖀,mem_cons_self → 𝖁,mem_cons_of_mem → 𝖂,map_cons → 𝖃,induction_on → 𝖄,card_cons → 𝖅
open MvPolynomial renaming aeval → 𝒜,zeroLocus → 𝒠,algHom_ext → 𝓀,X → 𝓔,aeval_X → 𝓖,continuous_eval → 𝓦,zeroLocus_anti_mono → 𝕬,mem_vanishingIdeal_singleton_iff → 𝕭,C_injective → 𝕮,C → 𝕯
open Nat renaming one_pos → 𝒨,exists_eq_succ_of_ne_zero → 𝔞,sub_add_cancel → 𝕏,add_assoc → 𝕧,zero_le → 𝕫
open Polynomial renaming evalRingHom → 𝒥,finite_setOfPred_isRoot → 𝒵,eval_map → 𝓁,aeval → 𝓍,map_mul → 𝓛,X → 𝔈,coe_evalRingHom → 𝔚,C → 𝔝,algHom_ext → 𝔡,map_add → 𝔫,eval_X → 𝔮,eval_C → 𝔯,map_injective → 𝕲,map_C → 𝕳,eval_sub → 𝕴,eval_prod → 𝕵,eval → 𝕶,continuous_aeval → 𝕷,cauchyBound → 𝕸,algebraMap_eq → 𝕹,aeval_def → 𝕺,aeval_X → 𝕻,X_ne_C → 𝕼,IsRoot → 𝕽
open Real renaming exp_le_exp → 𝓭,exp → 𝔇,exp_zero → 𝕤,dist_eq → 𝕦
open Set renaming range → 𝒪,disjoint_left → 𝒼,piecewise_eq_of_mem → 𝓾,Finite → 𝔧,range_comp → 𝔨,mem_ofPred_eq → 𝕖,finite_range → 𝕠,mem_range → 𝕥,toFinite → 𝕨


/-! The seven-contact deformation of an order-four support violation. -/

section
namespace DeterminantalSeven
open Matrix
open scoped BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n]
private def entryPairing (E : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] ℝ where
  toFun M := ∑ i, ∑ j, E i j * M i j
  map_add' M N := by simp [𝕊            , mul_add, 𝒬                  ]
  map_smul' c M := by
    simp only [RingHom.id_apply, 𝓘             , smul_eq_mul]
    simp_rw [← mul_assoc, mul_comm (E _ _) c, mul_assoc, ← 𝒧          ]
omit [Fintype n] in
private theorem permMatrix_entry (p : Equiv.Perm n) (i j : n) :
    p.permMatrix ℝ i j = if p i = j then 1 else 0 := by
  simp [Equiv.toPEquiv_apply]
private theorem entryPairing_permMatrix (E : Matrix n n ℝ) (p : Equiv.Perm n) :
    entryPairing E (p.permMatrix ℝ) = ∑ i, E i (p i) := by
  change (∑ i, ∑ j, E i j * p.permMatrix ℝ i j) = _
  apply 𝒣             rfl
  intro i _
  rw [𝔵                 (p i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp
theorem signed_entry_sum_nonneg (w : Equiv.Perm n → ℝ) (hw : ∑ p, w p = 1)
    (hsingle : ∀ i j, 0 ≤ ∑ p, w p * (if p i = j then 1 else 0))
    (E : Matrix n n ℝ) (hE : ∀ p : Equiv.Perm n, 0 ≤ ∑ i, E i (p i)) :
    0 ≤ ∑ p, w p * ∑ i, E i (p i) := by
  let M : Matrix n n ℝ := ∑ p, w p • p.permMatrix ℝ
  have hM (i j : n) : M i j = ∑ p, w p * p.permMatrix ℝ i j := by
    simp [M, 𝕉            , 𝓘             , smul_eq_mul]
  have hstoch : M ∈ doublyStochastic ℝ n := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => by simpa only [hM, permMatrix_entry] using hsingle i j, ?_, ?_⟩
    · intro i
      simp_rw [hM]
      rw [𝓊           ]
      simp_rw [← 𝒧          , sum_row_of_mem_doublyStochastic permMatrix_mem_doublyStochastic,
        mul_one, hw]
    · intro j
      simp_rw [hM]
      rw [𝓊           ]
      simp_rw [← 𝒧          , sum_col_of_mem_doublyStochastic permMatrix_mem_doublyStochastic,
        mul_one, hw]
  obtain ⟨μ, hμ, _, hrep⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hstoch
  have hpair (c : Equiv.Perm n → ℝ) :
      entryPairing E (∑ p, c p • p.permMatrix ℝ) = ∑ p, c p * ∑ i, E i (p i) := by
    simp only [map_sum, map_smul, smul_eq_mul, entryPairing_permMatrix]
  rw [← hpair w, ← show (∑ p, μ p • p.permMatrix ℝ) = (∑ p, w p • p.permMatrix ℝ) from hrep,
    hpair μ]
  exact 𝓂              fun p _ => mul_nonneg (hμ p) (hE p)
end DeterminantalSeven
end

section
namespace DeterminantalContacts
abbrev Label := Fin 24
abbrev Point := Fin 4
private def permutationTable : Vector (Vector Point 4) 24 := #v[
  #v[0, 1, 2, 3], #v[0, 1, 3, 2], #v[0, 2, 1, 3], #v[0, 2, 3, 1],
  #v[0, 3, 1, 2], #v[0, 3, 2, 1], #v[1, 0, 2, 3], #v[1, 0, 3, 2],
  #v[1, 2, 0, 3], #v[1, 2, 3, 0], #v[1, 3, 0, 2], #v[1, 3, 2, 0],
  #v[2, 0, 1, 3], #v[2, 0, 3, 1], #v[2, 1, 0, 3], #v[2, 1, 3, 0],
  #v[2, 3, 0, 1], #v[2, 3, 1, 0], #v[3, 0, 1, 2], #v[3, 0, 2, 1],
  #v[3, 1, 0, 2], #v[3, 1, 2, 0], #v[3, 2, 0, 1], #v[3, 2, 1, 0]
]
def permValue (p : Label) (i : Point) : Point :=
  (permutationTable.get p).get i
def inverseLabel (p : Label) : Label :=
  (#v[0, 1, 2, 4, 3, 5, 6, 7, 12, 18, 13, 19, 8, 10, 14, 20, 16, 22, 9, 11,
      15, 21, 17, 23] : Vector Label 24).get p
def lexRank (f : Point → Point) : Label :=
  let a := f 0
  let b := f 1
  let c := f 2
  Fin.ofNat 24 (6*a.val + 2*(b.val - (decide (a < b)).toNat) +
    (c.val - (decide (a < c)).toNat - (decide (b < c)).toNat))
theorem permValue_inverse_left (p : Label) (i : Point) :
    permValue (inverseLabel p) (permValue p i) = i := by
  revert p i
  decide
theorem permValue_inverse_right (p : Label) (i : Point) :
    permValue p (permValue (inverseLabel p) i) = i := by
  revert p i
  decide
theorem lexRank_permValue (p : Label) : lexRank (permValue p) = p := by
  revert p
  decide
def asPerm (p : Label) : Equiv.Perm Point where
  toFun := permValue p
  invFun := permValue (inverseLabel p)
  left_inv := permValue_inverse_left p
  right_inv := permValue_inverse_right p
theorem asPerm_injective : 𝒞               asPerm := by
  intro p q h
  have he : permValue p = permValue q := congrArg Equiv.toFun h
  simpa only [lexRank_permValue] using congrArg lexRank he
theorem asPerm_bijective : 𝖆               asPerm := by
  apply (𝖌                                     asPerm).mpr
  refine ⟨asPerm_injective, ?_⟩
  simp [𝖊             , Nat.factorial]
end DeterminantalContacts
end

section
namespace DeterminantalTerminal
def project {R : Type*} [CommRing R] (x : Fin 14 → R) (p : Fin 24) : R :=
  match p.val with
  | 0 => 2 * x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + 2 * x 9 + x 10 + x 11 + x 12 + x 13
  | 1 => x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + 2 * x 9 + x 10 + x 11 + x 12 + x 13
  | 2 => 2 * x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 + x 13
  | 3 => x 0 + x 2 + x 3 + x 4 + x 5 + x 7 + x 9 + x 10 + x 12 + x 13
  | 4 => x 0 + x 1 + x 2 + x 3 + x 4 + x 9 + x 10 + x 11 + x 12 + x 13
  | 5 => x 0 + x 2 + x 3 + x 4 + x 9 + x 10 + x 12 + x 13
  | 6 => x 0 + x 1 + x 2 + x 3 + x 5 + x 6 + x 7 + x 8 + 2 * x 9 + x 10 + x 11 + x 12 + x 13
  | 7 => x 0 + x 1 + x 2 + x 3 + x 5 + x 6 + x 7 + 2 * x 9 + x 10 + x 11 + x 12 + x 13
  | 8 => x 0 + x 1 + x 2 + x 3 + x 7 + x 8 + x 9 + x 11 + x 12 + x 13
  | 9 => x 2 + x 3 + x 7 + x 9 + x 13
  | 10 => x 0 + x 1 + x 2 + x 3 + x 9 + x 11 + x 12 + x 13
  | 11 => x 2 + x 3 + x 9 + x 13
  | 12 => x 0 + x 2 + x 5 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 + x 13
  | 13 => x 0 + x 2 + x 5 + x 7 + x 9 + x 10 + x 12 + x 13
  | 14 => x 0 + x 2 + x 7 + x 8 + x 9 + x 11 + x 12 + x 13
  | 15 => x 2 + x 7 + x 9 + x 13
  | 16 => x 0 + x 2 + x 12 + x 13
  | 17 => x 2 + x 13
  | 18 => x 9 + x 10 + x 11 + x 12 + x 13
  | 19 => x 9 + x 10 + x 12 + x 13
  | 20 => x 9 + x 11 + x 12 + x 13
  | 21 => x 9 + x 13
  | 22 => x 12 + x 13
  | _ => x 13
def lift {R : Type*} [CommRing R] (x : Fin 24 → R) (p : Fin 14) : R :=
  match p.val with
  | 0 => x 0 - x 1 - x 6 + x 7
  | 1 => -x 0 + x 1 + x 2 - x 3 + x 6 - x 7 - x 12 + x 13
  | 2 => -x 2 + x 4 + x 12 - x 18
  | 3 => -x 1 + x 3 + x 7 - x 13
  | 4 => x 1 - x 7
  | 5 => -x 0 + x 1 + x 2 - x 4 + x 6 - x 7 - x 8 + x 10
  | 6 => x 7 - x 10 - x 13 + x 16
  | 7 => -x 6 + x 7 + x 8 - x 10
  | 8 => x 6 - x 7
  | 9 => x 0 - x 2 - x 7 + x 10 + x 13 - x 16
  | 10 => -x 1 + x 4 + x 7 - x 10
  | 11 => -x 6 + x 7 + x 12 - x 13
  | 12 => -x 2 + x 3 + x 8 - x 9
  | _ => -x 0 + x 1 + 2 * x 2 - x 3 - x 4 + x 6 - x 7 - x 8 + x 9 - x 12 + x 16 + x 18
@[simp] theorem permValue_0_0 : DeterminantalContacts.permValue 0 0 = 0 := by decide
@[simp] theorem permValue_0_1 : DeterminantalContacts.permValue 0 1 = 1 := by decide
@[simp] theorem permValue_0_2 : DeterminantalContacts.permValue 0 2 = 2 := by decide
@[simp] theorem permValue_0_3 : DeterminantalContacts.permValue 0 3 = 3 := by decide
@[simp] theorem permValue_1_0 : DeterminantalContacts.permValue 1 0 = 0 := by decide
@[simp] theorem permValue_1_1 : DeterminantalContacts.permValue 1 1 = 1 := by decide
@[simp] theorem permValue_1_2 : DeterminantalContacts.permValue 1 2 = 3 := by decide
@[simp] theorem permValue_1_3 : DeterminantalContacts.permValue 1 3 = 2 := by decide
@[simp] theorem permValue_2_0 : DeterminantalContacts.permValue 2 0 = 0 := by decide
@[simp] theorem permValue_2_1 : DeterminantalContacts.permValue 2 1 = 2 := by decide
@[simp] theorem permValue_2_2 : DeterminantalContacts.permValue 2 2 = 1 := by decide
@[simp] theorem permValue_2_3 : DeterminantalContacts.permValue 2 3 = 3 := by decide
@[simp] theorem permValue_3_0 : DeterminantalContacts.permValue 3 0 = 0 := by decide
@[simp] theorem permValue_3_1 : DeterminantalContacts.permValue 3 1 = 2 := by decide
@[simp] theorem permValue_3_2 : DeterminantalContacts.permValue 3 2 = 3 := by decide
@[simp] theorem permValue_3_3 : DeterminantalContacts.permValue 3 3 = 1 := by decide
@[simp] theorem permValue_4_0 : DeterminantalContacts.permValue 4 0 = 0 := by decide
@[simp] theorem permValue_4_1 : DeterminantalContacts.permValue 4 1 = 3 := by decide
@[simp] theorem permValue_4_2 : DeterminantalContacts.permValue 4 2 = 1 := by decide
@[simp] theorem permValue_4_3 : DeterminantalContacts.permValue 4 3 = 2 := by decide
@[simp] theorem permValue_5_0 : DeterminantalContacts.permValue 5 0 = 0 := by decide
@[simp] theorem permValue_5_1 : DeterminantalContacts.permValue 5 1 = 3 := by decide
@[simp] theorem permValue_5_2 : DeterminantalContacts.permValue 5 2 = 2 := by decide
@[simp] theorem permValue_5_3 : DeterminantalContacts.permValue 5 3 = 1 := by decide
@[simp] theorem permValue_6_0 : DeterminantalContacts.permValue 6 0 = 1 := by decide
@[simp] theorem permValue_6_1 : DeterminantalContacts.permValue 6 1 = 0 := by decide
@[simp] theorem permValue_6_2 : DeterminantalContacts.permValue 6 2 = 2 := by decide
@[simp] theorem permValue_6_3 : DeterminantalContacts.permValue 6 3 = 3 := by decide
@[simp] theorem permValue_7_0 : DeterminantalContacts.permValue 7 0 = 1 := by decide
@[simp] theorem permValue_7_1 : DeterminantalContacts.permValue 7 1 = 0 := by decide
@[simp] theorem permValue_7_2 : DeterminantalContacts.permValue 7 2 = 3 := by decide
@[simp] theorem permValue_7_3 : DeterminantalContacts.permValue 7 3 = 2 := by decide
@[simp] theorem permValue_8_0 : DeterminantalContacts.permValue 8 0 = 1 := by decide
@[simp] theorem permValue_8_1 : DeterminantalContacts.permValue 8 1 = 2 := by decide
@[simp] theorem permValue_8_2 : DeterminantalContacts.permValue 8 2 = 0 := by decide
@[simp] theorem permValue_8_3 : DeterminantalContacts.permValue 8 3 = 3 := by decide
@[simp] theorem permValue_9_0 : DeterminantalContacts.permValue 9 0 = 1 := by decide
@[simp] theorem permValue_9_1 : DeterminantalContacts.permValue 9 1 = 2 := by decide
@[simp] theorem permValue_9_2 : DeterminantalContacts.permValue 9 2 = 3 := by decide
@[simp] theorem permValue_9_3 : DeterminantalContacts.permValue 9 3 = 0 := by decide
@[simp] theorem permValue_10_0 : DeterminantalContacts.permValue 10 0 = 1 := by decide
@[simp] theorem permValue_10_1 : DeterminantalContacts.permValue 10 1 = 3 := by decide
@[simp] theorem permValue_10_2 : DeterminantalContacts.permValue 10 2 = 0 := by decide
@[simp] theorem permValue_10_3 : DeterminantalContacts.permValue 10 3 = 2 := by decide
@[simp] theorem permValue_11_0 : DeterminantalContacts.permValue 11 0 = 1 := by decide
@[simp] theorem permValue_11_1 : DeterminantalContacts.permValue 11 1 = 3 := by decide
@[simp] theorem permValue_11_2 : DeterminantalContacts.permValue 11 2 = 2 := by decide
@[simp] theorem permValue_11_3 : DeterminantalContacts.permValue 11 3 = 0 := by decide
@[simp] theorem permValue_12_0 : DeterminantalContacts.permValue 12 0 = 2 := by decide
@[simp] theorem permValue_12_1 : DeterminantalContacts.permValue 12 1 = 0 := by decide
@[simp] theorem permValue_12_2 : DeterminantalContacts.permValue 12 2 = 1 := by decide
@[simp] theorem permValue_12_3 : DeterminantalContacts.permValue 12 3 = 3 := by decide
@[simp] theorem permValue_13_0 : DeterminantalContacts.permValue 13 0 = 2 := by decide
@[simp] theorem permValue_13_1 : DeterminantalContacts.permValue 13 1 = 0 := by decide
@[simp] theorem permValue_13_2 : DeterminantalContacts.permValue 13 2 = 3 := by decide
@[simp] theorem permValue_13_3 : DeterminantalContacts.permValue 13 3 = 1 := by decide
@[simp] theorem permValue_14_0 : DeterminantalContacts.permValue 14 0 = 2 := by decide
@[simp] theorem permValue_14_1 : DeterminantalContacts.permValue 14 1 = 1 := by decide
@[simp] theorem permValue_14_2 : DeterminantalContacts.permValue 14 2 = 0 := by decide
@[simp] theorem permValue_14_3 : DeterminantalContacts.permValue 14 3 = 3 := by decide
@[simp] theorem permValue_15_0 : DeterminantalContacts.permValue 15 0 = 2 := by decide
@[simp] theorem permValue_15_1 : DeterminantalContacts.permValue 15 1 = 1 := by decide
@[simp] theorem permValue_15_2 : DeterminantalContacts.permValue 15 2 = 3 := by decide
@[simp] theorem permValue_15_3 : DeterminantalContacts.permValue 15 3 = 0 := by decide
@[simp] theorem permValue_16_0 : DeterminantalContacts.permValue 16 0 = 2 := by decide
@[simp] theorem permValue_16_1 : DeterminantalContacts.permValue 16 1 = 3 := by decide
@[simp] theorem permValue_16_2 : DeterminantalContacts.permValue 16 2 = 0 := by decide
@[simp] theorem permValue_16_3 : DeterminantalContacts.permValue 16 3 = 1 := by decide
@[simp] theorem permValue_17_0 : DeterminantalContacts.permValue 17 0 = 2 := by decide
@[simp] theorem permValue_17_1 : DeterminantalContacts.permValue 17 1 = 3 := by decide
@[simp] theorem permValue_17_2 : DeterminantalContacts.permValue 17 2 = 1 := by decide
@[simp] theorem permValue_17_3 : DeterminantalContacts.permValue 17 3 = 0 := by decide
@[simp] theorem permValue_18_0 : DeterminantalContacts.permValue 18 0 = 3 := by decide
@[simp] theorem permValue_18_1 : DeterminantalContacts.permValue 18 1 = 0 := by decide
@[simp] theorem permValue_18_2 : DeterminantalContacts.permValue 18 2 = 1 := by decide
@[simp] theorem permValue_18_3 : DeterminantalContacts.permValue 18 3 = 2 := by decide
@[simp] theorem permValue_19_0 : DeterminantalContacts.permValue 19 0 = 3 := by decide
@[simp] theorem permValue_19_1 : DeterminantalContacts.permValue 19 1 = 0 := by decide
@[simp] theorem permValue_19_2 : DeterminantalContacts.permValue 19 2 = 2 := by decide
@[simp] theorem permValue_19_3 : DeterminantalContacts.permValue 19 3 = 1 := by decide
@[simp] theorem permValue_20_0 : DeterminantalContacts.permValue 20 0 = 3 := by decide
@[simp] theorem permValue_20_1 : DeterminantalContacts.permValue 20 1 = 1 := by decide
@[simp] theorem permValue_20_2 : DeterminantalContacts.permValue 20 2 = 0 := by decide
@[simp] theorem permValue_20_3 : DeterminantalContacts.permValue 20 3 = 2 := by decide
@[simp] theorem permValue_21_0 : DeterminantalContacts.permValue 21 0 = 3 := by decide
@[simp] theorem permValue_21_1 : DeterminantalContacts.permValue 21 1 = 1 := by decide
@[simp] theorem permValue_21_2 : DeterminantalContacts.permValue 21 2 = 2 := by decide
@[simp] theorem permValue_21_3 : DeterminantalContacts.permValue 21 3 = 0 := by decide
@[simp] theorem permValue_22_0 : DeterminantalContacts.permValue 22 0 = 3 := by decide
@[simp] theorem permValue_22_1 : DeterminantalContacts.permValue 22 1 = 2 := by decide
@[simp] theorem permValue_22_2 : DeterminantalContacts.permValue 22 2 = 0 := by decide
@[simp] theorem permValue_22_3 : DeterminantalContacts.permValue 22 3 = 1 := by decide
@[simp] theorem permValue_23_0 : DeterminantalContacts.permValue 23 0 = 3 := by decide
@[simp] theorem permValue_23_1 : DeterminantalContacts.permValue 23 1 = 2 := by decide
@[simp] theorem permValue_23_2 : DeterminantalContacts.permValue 23 2 = 1 := by decide
@[simp] theorem permValue_23_3 : DeterminantalContacts.permValue 23 3 = 0 := by decide
end DeterminantalTerminal
end

section
open scoped BigOperators
namespace DeterminantalMatching
def matchingCoordinates (z : Fin 8 → ℂ) : Fin 14 → ℂ := ![
  (z 0 - z 1) * (z 2 - z 3) * (z 4 - z 5) * (z 6 - z 7),
  (z 0 - z 1) * (z 2 - z 3) * (z 4 - z 7) * (z 5 - z 6),
  (z 0 - z 1) * (z 2 - z 5) * (z 3 - z 4) * (z 6 - z 7),
  (z 0 - z 1) * (z 2 - z 7) * (z 3 - z 4) * (z 5 - z 6),
  (z 0 - z 1) * (z 2 - z 7) * (z 3 - z 6) * (z 4 - z 5),
  (z 0 - z 3) * (z 1 - z 2) * (z 4 - z 5) * (z 6 - z 7),
  (z 0 - z 3) * (z 1 - z 2) * (z 4 - z 7) * (z 5 - z 6),
  (z 0 - z 5) * (z 1 - z 2) * (z 3 - z 4) * (z 6 - z 7),
  (z 0 - z 5) * (z 1 - z 4) * (z 2 - z 3) * (z 6 - z 7),
  (z 0 - z 7) * (z 1 - z 2) * (z 3 - z 4) * (z 5 - z 6),
  (z 0 - z 7) * (z 1 - z 2) * (z 3 - z 6) * (z 4 - z 5),
  (z 0 - z 7) * (z 1 - z 4) * (z 2 - z 3) * (z 5 - z 6),
  (z 0 - z 7) * (z 1 - z 6) * (z 2 - z 3) * (z 4 - z 5),
  (z 0 - z 7) * (z 1 - z 6) * (z 2 - z 5) * (z 3 - z 4)
]
def cubic (x : Fin 14 → ℂ) : ℂ :=
  - x 0 * x 0 * x 9 - x 0 * x 1 * x 9 - x 0 * x 2 * x 9 - x 0 * x 3 * x 9 - x 0 * x 5 * x 9 - x 0 * x 7 * x 9 - x 0 * x 9 * x 9 - x 1 * x 5 * x 9 - x 0 * x 3 * x 10 - x 0 * x 9 * x 10 + x 1 * x 2 * x 10 + x 1 * x 7 * x 10 - x 0 * x 7 * x 11 - x 0 * x 9 * x 11 + x 2 * x 5 * x 11 + x 3 * x 5 * x 11 - x 0 * x 9 * x 12 + x 1 * x 7 * x 12 - x 2 * x 6 * x 12 - x 2 * x 9 * x 12 + x 2 * x 10 * x 11 + x 3 * x 5 * x 12 + x 3 * x 7 * x 12 - x 3 * x 8 * x 10 - x 4 * x 7 * x 11 + x 4 * x 8 * x 9 + x 0 * x 6 * x 13 - x 1 * x 5 * x 13
def grad (x : Fin 14 → ℂ) : Fin 14 → ℂ := ![
  - 2 * (x 0 * x 9) - x 1 * x 9 - x 2 * x 9 - x 3 * x 9 - x 5 * x 9 - x 7 * x 9 - x 9 * x 9 - x 3 * x 10 - x 9 * x 10 - x 7 * x 11 - x 9 * x 11 - x 9 * x 12 + x 6 * x 13,
  - x 0 * x 9 - x 5 * x 9 + x 2 * x 10 + x 7 * x 10 + x 7 * x 12 - x 5 * x 13,
  - x 0 * x 9 + x 1 * x 10 + x 5 * x 11 - x 6 * x 12 - x 9 * x 12 + x 10 * x 11,
  - x 0 * x 9 - x 0 * x 10 + x 5 * x 11 + x 5 * x 12 + x 7 * x 12 - x 8 * x 10,
  - x 7 * x 11 + x 8 * x 9,
  - x 0 * x 9 - x 1 * x 9 + x 2 * x 11 + x 3 * x 11 + x 3 * x 12 - x 1 * x 13,
  - x 2 * x 12 + x 0 * x 13,
  - x 0 * x 9 + x 1 * x 10 - x 0 * x 11 + x 1 * x 12 + x 3 * x 12 - x 4 * x 11,
  - x 3 * x 10 + x 4 * x 9,
  - x 0 * x 0 - x 0 * x 1 - x 0 * x 2 - x 0 * x 3 - x 0 * x 5 - x 0 * x 7 - 2 * (x 0 * x 9) - x 1 * x 5 - x 0 * x 10 - x 0 * x 11 - x 0 * x 12 - x 2 * x 12 + x 4 * x 8,
  - x 0 * x 3 - x 0 * x 9 + x 1 * x 2 + x 1 * x 7 + x 2 * x 11 - x 3 * x 8,
  - x 0 * x 7 - x 0 * x 9 + x 2 * x 5 + x 3 * x 5 + x 2 * x 10 - x 4 * x 7,
  - x 0 * x 9 + x 1 * x 7 - x 2 * x 6 - x 2 * x 9 + x 3 * x 5 + x 3 * x 7,
  x 0 * x 6 - x 1 * x 5
]
def constantDirection : Fin 14 → ℂ := ![
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1
]
def constantHessian (x : Fin 14 → ℂ) : Fin 14 → ℂ := ![
  x 6,
  - x 5,
  0,
  0,
  0,
  - x 1,
  x 0,
  0,
  0,
  0,
  0,
  0,
  0,
  0
]
set_option maxHeartbeats 0 in
theorem grad_matchingCoordinates (z : Fin 8 → ℂ) :
    grad (matchingCoordinates z) = 0 := by
  funext i
  fin_cases i <;> simp [grad, matchingCoordinates] <;> ring
theorem grad_add_constant (x : Fin 14 → ℂ) (s : ℂ) :
    grad (x + s • constantDirection) = grad x + s • constantHessian x := by
  funext i
  fin_cases i <;> simp [grad, constantDirection, constantHessian, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] <;> ring
theorem grad_smul (x : Fin 14 → ℂ) (s : ℂ) :
    grad (s • x) = s^2 • grad x := by
  funext i
  fin_cases i <;> simp [grad, Pi.smul_apply, smul_eq_mul] <;> ring
theorem constantHessian_zero_iff (x : Fin 14 → ℂ) :
    constantHessian x = 0 ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 5 = 0 ∧ x 6 = 0 := by
  constructor
  · intro h
    have e₀ := congrFun h 6
    have e₁ := congrFun h 5
    have e₅ := congrFun h 1
    have e₆ := congrFun h 0
    simp [constantHessian] at e₀ e₁ e₅ e₆
    exact ⟨e₀, e₁, e₅, e₆⟩
  · rintro ⟨h₀, h₁, h₅, h₆⟩
    funext i
    fin_cases i <;> simp [constantHessian, h₀, h₁, h₅, h₆]
end DeterminantalMatching
end

section
namespace DeterminantalContacts
def matchingProduct (a b : Point → ℂ) (p : Label) : ℂ :=
  ∏ i, (a i + b (asPerm p i))
end DeterminantalContacts
end

section
open scoped BigOperators
namespace DeterminantalTerminal
variable {ι κ : Type*} [Fintype ι]
end DeterminantalTerminal
end

section
namespace DeterminantalTerminal
open DeterminantalContacts
theorem lift_project {R : Type*} [CommRing R] (x : Fin 14 → R) :
    lift (project x) = x := by
  funext i
  fin_cases i <;> simp [lift, project] <;> ring
theorem project_castReal (x : Fin 14 → ℂ) (p : Label) :
    (project x p).re = project (fun i => (x i).re) p := by
  fin_cases p <;> simp [project, 𝔂          , 𝒳          ]
def marks (a b : Point → ℂ) : Fin 8 → ℂ :=
  ![a 0, a 1, a 2, a 3, -b 0, -b 1, -b 2, -b 3]
set_option maxHeartbeats 0 in
theorem project_matchingCoordinates (a b : Point → ℂ) :
    project (DeterminantalMatching.matchingCoordinates (marks a b)) =
      matchingProduct a b := by
  funext p
  fin_cases p <;>
    simp [project, DeterminantalMatching.matchingCoordinates, marks, matchingProduct,
      Fin.prod_univ_succ, asPerm] <;> ring
end DeterminantalTerminal
end

section
namespace DeterminantalOrthogonal
open Matrix
open scoped ComplexConjugate
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
def minorSquare (U : unitary (Matrix n n ℂ)) (I J : Finset n) (e : I ≃ J) : ℝ :=
  ‖(U.val.submatrix Subtype.val (fun i => (e i).val)).det‖ ^ 2
private def signedWeight (U : unitary (Matrix n n ℂ)) (σ : Equiv.Perm n) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * U.val.conjTranspose.det
private theorem signedExpansion (U : unitary (Matrix n n ℂ)) (a b : n → ℂ)
    (S : Finset n) :
    let M : Matrix n n ℂ := fun i =>
      if i ∈ S then (diagonal a + U.val * diagonal b * U.val.conjTranspose) i
      else (1 : Matrix n n ℂ) i
    M.det = ∑ σ, signedWeight U σ * ∏ i ∈ S, (a i + b (σ i)) := by
  classical
  intro M
  let V := U.val
  let W := V.conjTranspose
  have hWV : W * V = 1 := by
    simpa only [W, V, ← 𝒤                        ] using
      Unitary.star_mul_self_of_mem U.prop
  have entries (i j : n) : (M * V) i j = (if i ∈ S then a i + b j else 1) * V i j := by
    have e : (diagonal a + V * diagonal b * W) * V = diagonal a * V + V * diagonal b := by
      rw [add_mul, 𝒯             (V * diagonal b), hWV, mul_one]
    by_cases hi : i ∈ S
    · calc
        (M * V) i j = ((diagonal a + V * diagonal b * W) * V) i j := by
          rw [𝒰            , 𝒰            ]
          simp only [M, hi, if_true, V, W]
        _ = _ := by rw [e]; simp [hi, 𝓜               , 𝓃               ]; ring
    · calc
        (M * V) i j = ((1 : Matrix n n ℂ) * V) i j := by
          rw [𝒰            , 𝒰            ]
          simp only [M, hi, if_false]
        _ = _ := by simp [hi]
  have hv := congrArg 𝒿       hWV
  simp only [det_mul, det_one] at hv
  calc
    M.det = (M * V).transpose.det * W.det := by
      rw [det_transpose, det_mul]
      linear_combination -M.det * hv
    _ = _ := by
      rw [det_apply', 𝓈          ]
      apply 𝒣             rfl
      intro σ _
      simp only [transpose_apply, entries, 𝒲                   ]
      rw [𝔉               ]
      simp only [signedWeight, V, W, ĩ               ]
      ring
private def blockMass (U : unitary (Matrix n n ℂ)) (I J : Finset n) : ℂ :=
  ∑ σ : Equiv.Perm n, if I.image σ = J then signedWeight U σ else 0
private theorem blockMass_eq_minorSquare (U : unitary (Matrix n n ℂ))
    (I J : Finset n) (e : I ≃ J) : blockMass U I J = (minorSquare U I J e : ℂ) := by
  classical
  let b (i : n) : ℂ := if i ∈ J then 1 else 0
  let G := U.val * diagonal b * U.val.conjTranspose
  let M : Matrix n n ℂ := fun i => if i ∈ I then G i else (1 : Matrix n n ℂ) i
  have hcard : I.card = J.card := by
    simpa only [𝕃            ] using 𝖋               e
  have hdet : M.det = blockMass U I J := by
    have hexp := signedExpansion U (fun _ => 0) b I
    dsimp at hexp
    simp only [diagonal_zero, zero_add] at hexp
    change M.det = _ at hexp
    rw [hexp, blockMass]
    apply 𝒣             rfl
    intro σ _
    have hall : (∀ i ∈ I, σ i ∈ J) ↔ I.image σ = J := by
      constructor
      · intro h
        apply 𝓒                          
        · exact ņ.mpr                      h
        · rw [𝒱                           I σ.injective, hcard]
      · intro h i hi
        rw [← h]
        exact 𝓑                    σ hi
    simp only [b, 𝔘             ]
    simp [hall]
  let V : Matrix I I ℂ := U.val.submatrix Subtype.val (fun i => (e i).val)
  have hGram : G.submatrix (fun i : I => i.val) (fun i : I => i.val) =
      V * V.conjTranspose := by
    ext i j
    simp only [G, 𝔬                  ]
    rw [𝒰            , 𝒰            ]
    simp only [V, 𝔬                  , 𝓃               , 𝔟                      , b, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [← 𝔕             , ← ī                              , ı                 ]
    exact (Equiv.sum_comp e (fun k : J => U.val i.val k.val * star (U.val j.val k.val))).symm
  have hcompress : M.det = (V * V.conjTranspose).det := by
    rw [← hGram]
    have hm : M = Ė        (I.piecewise G.row (1 : Matrix n n ℂ).row) := by
      ext i j
      by_cases hi : i ∈ I <;> simp [M, hi, ĺ              , đ        ]
    rw [hm, Ģ                                       ]
  rw [← hdet, hcompress, 𝓇          , Ĥ                      , 𝒹            , 𝕇            , 𝓲                     ]
  rfl
private theorem blockMass_eq_zero (U : unitary (Matrix n n ℂ))
    (I J : Finset n) (h : I.card ≠ J.card) : blockMass U I J = 0 := by
  rw [blockMass]
  apply 𝓢              
  intro σ _
  rw [if_neg]
  intro he
  apply h
  rw [← he, 𝒱                           I σ.injective]
theorem signed_block_nonneg (U : unitary (Matrix n n ℂ)) (I J : Finset n) :
    0 ≤ ∑ σ : Equiv.Perm n,
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re *
        (if I.image σ = J then 1 else 0) := by
  classical
  have h : 0 ≤ (blockMass U I J).re := by
    by_cases hc : I.card = J.card
    · let e : I ≃ J := 𝖉                  (by simpa only [𝕃            ] using hc)
      rw [blockMass_eq_minorSquare U I J e, 𝓣             ]
      exact sq_nonneg _
    · rw [blockMass_eq_zero U I J hc, 𝓹           ]
  rw [blockMass, 𝓎          ] at h
  convert h using 1
  apply 𝒣             rfl
  intro σ _
  by_cases hσ : I.image σ = J <;>
    simp only [hσ, if_true, if_false, mul_one, mul_zero, signedWeight, 𝒤                        , 𝓹           ]
end
end DeterminantalOrthogonal
end

section
namespace DeterminantalSeven
open DeterminantalContacts DeterminantalMatching DeterminantalTerminal Matrix
open scoped BigOperators
private def entryMatrix (x : Fin 14 → ℝ) : Matrix Point Point ℝ :=
  let c := x 13 - x 11 - x 7 - 2 * x 8
  !![x 10 + x 11 + x 12 + x 2 + x 3 + x 4 + x 7 + x 8 + x 9,
      x 11 + x 2 + x 3 + x 7 + x 8 + x 9, x 2 + x 7 + x 8, 0;
    x 10 + x 11 + x 12 + x 7 + x 8 + x 9, x 11 + x 7 + x 8 + x 9, x 7 + x 8, 0;
    x 11 + x 12 + x 8, x 11 + x 8, x 8, 0;
    c, c, c, c]
set_option maxHeartbeats 0 in
private theorem project_eq_entry_sum (x : Fin 14 → ℝ)
    (h0 : x 0 = 0) (h1 : x 1 = 0) (h5 : x 5 = 0) (h6 : x 6 = 0)
    (p : Label) : project x p = ∑ i, entryMatrix x i (asPerm p i) := by
  fin_cases p <;>
    simp [project, entryMatrix, h0, h1, h5, h6, Fin.sum_univ_four, asPerm] <;> ring
noncomputable def responseWeights (U : unitary (Matrix Point Point ℂ))
    (p : Equiv.Perm Point) : ℝ :=
  (((Equiv.Perm.sign p : ℤ) : ℂ) * (∏ i, U.val i (p i)) * (star U.val).det).re
private theorem entry_marginal_nonneg (U : unitary (Matrix Point Point ℂ)) (i j : Point) :
    0 ≤ ∑ p : Equiv.Perm Point, responseWeights U p * (if p i = j then 1 else 0) := by
  simpa only [responseWeights, 𝓽                  , 𝔶                ] using
    DeterminantalOrthogonal.signed_block_nonneg U {i} {j}
private theorem project_complex_smul (a : ℂ) (x : Fin 14 → ℂ) (p : Label) :
    project (fun i => a * x i) p = a * project x p := by
  fin_cases p <;> simp [project] <;> ring
theorem entry_profile_response_nonneg (U : unitary (Matrix Point Point ℂ))
    (x : Fin 14 → ℂ) (hx : constantHessian x = 0) (η : ℂ) (s : Label)
    (h : ∀ p : Label, 0 ≤ (η * (project x s - project x p)).re) :
    0 ≤ ∑ p : Label, responseWeights U (asPerm p) * (η * (project x s - project x p)).re := by
  let y : Fin 14 → ℝ := fun i => (η * x i).re
  obtain ⟨h₀, h₁, h₅, h₆⟩ := (constantHessian_zero_iff x).mp hx
  have hy (p : Label) : project y p = (η * project x p).re := by
    rw [← project_complex_smul, project_castReal]
  have hr (p : Label) : project y p = ∑ i, entryMatrix y i (asPerm p i) :=
    project_eq_entry_sum y (by simp [y, h₀]) (by simp [y, h₁]) (by simp [y, h₅]) (by simp [y, h₆]) p
  let E : Matrix Point Point ℝ := fun i j => (if i = 0 then project y s else 0) - entryMatrix y i j
  have hE (p : Label) : ∑ i, E i (asPerm p i) = (η * (project x s - project x p)).re := by
    simp only [E, 𝒴                  , 𝕀              , 𝒡           , if_true, ← hr p]
    rw [hy, hy, mul_sub, 𝒻          ]
  let e : Label ≃ Equiv.Perm Point := Equiv.ofBijective asPerm asPerm_bijective
  have hnonneg : ∀ p : Equiv.Perm Point, 0 ≤ ∑ i, E i (p i) := by
    intro p
    obtain ⟨q, rfl⟩ := asPerm_bijective.surjective p
    rw [hE]
    exact h q
  have hMass : (∑ p, responseWeights U p) = 1 :=
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  have hs := signed_entry_sum_nonneg (responseWeights U) hMass (entry_marginal_nonneg U) E hnonneg
  change 0 ≤ ∑ p : Label, responseWeights U (e p) * (η * (project x s - project x p)).re
  simpa only [← Equiv.sum_comp e, e, Equiv.ofBijective_apply, hE] using hs
end DeterminantalSeven
end

section
namespace DeterminantalSeven
open scoped BigOperators
theorem exists_maximal_normalized_witness {ι P : Type*} [Fintype ι] (g : P → ι → ℝ)
    (w : ι → ℝ) (r : ℝ) (x₀ : P)
    (h₀ : ∀ i, 0 ≤ g x₀ i) (hJ₀ : (∑ i, (w i - r) * g x₀ i) ≤ 0)
    (hL₀ : (∑ i, w i * g x₀ i) < 0) :
    ∃ x : P, (∀ i, 0 ≤ g x i) ∧ (∑ i, (w i - r) * g x i) ≤ 0 ∧
      (∑ i, w i * g x i) < 0 ∧
      ∀ y : P, (∀ i, 0 ≤ g y i) → (∀ i, g x i = 0 → g y i = 0) →
        (∃ j, g x j ≠ 0 ∧ g y j = 0) → (∑ i, (w i - r) * g y i) ≤ 0 →
        0 ≤ ∑ i, w i * g y i := by
  classical
  let contact (x : P) := (𝒝        : Finset ι).filter fun i => g x i = 0
  let L (x : P) := ∑ i, w i * g x i
  let J (x : P) := ∑ i, (w i - r) * g x i
  let W (x : P) := (∀ i, 0 ≤ g x i) ∧ J x ≤ 0 ∧ L x < 0
  let N := (Ķ           (𝒸         ι + 1)).filter fun k => ∃ x, W x ∧ (contact x).card = k
  have hcard (x : P) (hx : W x) : (contact x).card ∈ N := by
    refine 𝒦.mpr              ⟨𝕌.mpr             ?_, ⟨x, hx, rfl⟩⟩
    exact Nat.lt_succ_of_le (Finset.card_le_univ _)
  have hN : N.Nonempty := ⟨_, hcard x₀ ⟨h₀, hJ₀, hL₀⟩⟩
  let k := N.max' hN
  obtain ⟨x, hx, hxcard⟩ := (𝒦.mp              (N.max'_mem hN)).2
  refine ⟨x, hx.1, hx.2.1, hx.2.2, ?_⟩
  intro y hy hsame hnew hyJ
  by_contra! hyL
  have hle : (contact y).card ≤ k := N.le_max' _ (hcard y ⟨hy, hyJ, hyL⟩)
  have hsubst : contact x ⊆ contact y := by
    intro i hi
    exact 𝒦.mpr              ⟨𝒡            _, hsame i (𝒦.mp              hi).2⟩
  obtain ⟨i, hxi, hyi⟩ := hnew
  have hi₁ : i ∉ contact x := fun h => hxi (𝒦.mp              h).2
  have hi₂ : i ∈ contact y := 𝒦.mpr              ⟨𝒡            _, hyi⟩
  have hlt : (contact x).card < (contact y).card :=
    Finset.card_lt_card (ĵ.mpr                           ⟨hsubst, fun he => hi₁ (he ▸ hi₂)⟩)
  rw [hxcard] at hlt
  exact (not_lt_of_ge hle) hlt
theorem strict_normalized_of_more_contacts {ι : Type*} [Fintype ι]
    (g w : ι → ℝ) (r : ℝ) (hr : r < 0) (hs : 0 < ∑ i, g i)
    (h : (∑ i, (w i - r) * g i) ≤ 0 → 0 ≤ ∑ i, w i * g i) :
    0 < ∑ i, (w i - r) * g i := by
  by_contra! hn
  have hh := h hn
  simp only [sub_mul, 𝒴                  , ← 𝒧          ] at hn
  exact (not_lt_of_ge hh) ((sub_nonpos.mp hn).trans_lt (mul_neg_of_neg_of_pos hr hs))
end DeterminantalSeven
end

section
namespace DeterminantalMatching
open scoped Topology
private theorem continuous_grad : Continuous grad := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [grad] <;> fun_prop
private theorem continuous_constantHessian : Continuous constantHessian := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [constantHessian] <;> fun_prop
private theorem constantHessian_smul (s : ℂ) (x : Fin 14 → ℂ) :
    constantHessian (s • x) = s • constantHessian x := by
  funext i
  fin_cases i <;> simp [constantHessian, Pi.smul_apply, smul_eq_mul]
open Filter in
theorem constantHessian_zero_of_dominant_constant {α : Type*} {l : Filter α} [l.NeBot]
    (y : α → Fin 14 → ℂ) (s a b : α → ℂ) (x : Fin 14 → ℂ)
    (hgrad : ∀ᶠ z in l, grad (y z + s z • constantDirection) = 0)
    (hy : Tendsto (fun z => a z • y z) l (𝓝 x))
    (hs : Tendsto (fun z => b z * s z) l (𝓝 1))
    (horder : Tendsto (fun z => b z / a z) l (𝓝 0))
    (ha : ∀ᶠ z in l, a z ≠ 0) : constantHessian x = 0 := by
  have hzero : ∀ᶠ z in l,
      (b z / a z) • grad (a z • y z) + (b z * s z) • constantHessian (a z • y z) = 0 := by
    filter_upwards [hgrad, ha] with z hz hza
    rw [grad_add_constant] at hz
    rw [grad_smul, constantHessian_smul]
    have he : b z / a z * a z ^ 2 = a z * b z := by field_simp [hza]
    calc
      _ = (a z * b z) • (grad (y z) + s z • constantHessian (y z)) := by
        simp only [smul_add, ← mul_smul, he,
          show b z * s z * a z = (a z * b z) * s z by ring]
      _ = 0 := by rw [hz, smul_zero]
  have hg := (continuous_grad.continuousAt.tendsto.comp hy)
  have hH := (continuous_constantHessian.continuousAt.tendsto.comp hy)
  have ht := (horder.smul hg).add (hs.smul hH)
  have ht' : Tendsto (fun z => (b z / a z) • grad (a z • y z) +
      (b z * s z) • constantHessian (a z • y z)) l (𝓝 (constantHessian x)) := by
    simpa only [zero_smul, one_smul, zero_add, 𝓚               ] using ht
  have he : (fun z => (b z / a z) • grad (a z • y z) +
      (b z * s z) • constantHessian (a z • y z)) =ᶠ[l] (fun _ => 0) := hzero
  exact tendsto_nhds_unique ht' (tendsto_const_nhds.congr' he.symm)
end DeterminantalMatching
end

section
namespace DeterminantalSeven
open Filter Set
open scoped Topology
private theorem analyticAt_zero_factor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf0 : f 0 = 0) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), f z = z * g z := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_eventuallyEq_sum_add_pow_mul 1
  exact ⟨g, hg, hfg.mono fun z hz => by simpa [hf0, smul_eq_mul] using hz⟩
theorem exists_common_laurent_order {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ)
    (hm : ∀ i, MeromorphicAt (f i) 0) :
    ∃ (m : ℕ) (g : ι → ℂ → ℂ), (∀ i, AnalyticAt ℂ (g i) 0) ∧
      (∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ^ m * f i z = g i z) ∧
      (m = 0 ∨ ∃ i, g i 0 ≠ 0) := by
  classical
  let Good (m : ℕ) := ∀ i, ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ^ m * f i z = g z
  have hex : ∃ m, Good m := by
    choose k hk using hm
    let m := (𝒝        : Finset ι).sup k
    refine ⟨m, fun i => ⟨fun z => z ^ m * f i z, ?_, 𝒶                        (fun _ => rfl)⟩⟩
    have hki : k i ≤ m := 𝔥          (f := k) (𝒡            i)
    have ha : AnalyticAt ℂ (fun z : ℂ => z ^ k i * f i z) 0 := by
      simpa only [sub_zero, smul_eq_mul] using hk i
    have ha' : AnalyticAt ℂ (fun z : ℂ => z ^ (m - k i) * (z ^ k i * f i z)) 0 :=
      ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).pow (m - k i)).mul ha
    have he : (fun z : ℂ => z ^ (m - k i) * (z ^ k i * f i z)) = fun z => z ^ m * f i z := by
      funext z
      rw [← mul_assoc, ← pow_add, 𝕏               hki]
    rwa [he] at ha'
  let m := Nat.find hex
  choose g hga hge using (show Good m from Nat.find_spec hex)
  refine ⟨m, g, hga, hge, ?_⟩
  by_contra! h
  have hsm : ∃ k, m = k + 1 := 𝔞                          h.1
  obtain ⟨k, hk⟩ := hsm
  have hgood : Good k := by
    intro i
    obtain ⟨q, hq, he⟩ := analyticAt_zero_factor (hga i) (h.2 i)
    refine ⟨q, hq, ?_⟩
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, hge i, self_mem_nhdsWithin] with z hgz hfg hz
    have hz0 : z ≠ 0 := by simpa using hz
    apply mul_left_cancel₀ hz0
    rw [← mul_assoc, ← pow_succ', ← hk, hfg, hgz]
  exact (Nat.find_min hex (show k < m by omega)) hgood
theorem zero_laurent_coefficient_of_eventually_const (f g : ℂ → ℂ) {m : ℕ} (hm : 0 < m)
    (hg : ContinuousAt g 0) (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ^ m * f z = g z)
    (c : ℂ) (hc : f =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => c) : g 0 = 0 := by
  have ht : Tendsto (fun z : ℂ => z ^ m * c) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun z : ℂ => z ^ m * c) 0 := by fun_prop
    have ht' := hcont.tendsto.mono_left (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa only [zero_pow hm.ne', zero_mul] using ht'
  have hgf : g =ᶠ[𝓝[≠] (0 : ℂ)] fun z => z ^ m * c :=
    (he.and hc).mono fun z hz => hz.1.symm.trans (congrArg (z ^ m * ·) hz.2)
  exact tendsto_nhds_unique (hg.tendsto.mono_left nhdsWithin_le_nhds) (ht.congr' hgf.symm)
end DeterminantalSeven
end

section
open MvPolynomial
namespace DeterminantalCurveFiber
noncomputable section
abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℂ
def substitutePrefix {n : ℕ} (x : Fin n → ℂ) (k : ℕ) : Pol n →ₐ[ℂ] Pol n :=
  bind₁ (fun i => if i.val < k then C (x i) else X i)
def prefixIdeal {n : ℕ} (x : Fin n → ℂ) (k : ℕ) : Ideal (Pol n) :=
  RingHom.ker (substitutePrefix x k)
instance {n k : ℕ} {x : Fin n → ℂ} : (prefixIdeal x k).IsPrime :=
  RingHom.ker_isPrime (substitutePrefix x k)
lemma substitutePrefix_comp {n k l : ℕ} (x : Fin n → ℂ) (h : k ≤ l) :
    (substitutePrefix x l).comp (substitutePrefix x k) = substitutePrefix x l := by
  apply 𝓀                   
  intro i
  by_cases hi : i.val < k
  · have hi' := lt_of_lt_of_le hi h
    simp [substitutePrefix, hi, hi']
  · simp [substitutePrefix, hi]
lemma prefixIdeal_mono {n k l : ℕ} (x : Fin n → ℂ) (h : k ≤ l) :
    prefixIdeal x k ≤ prefixIdeal x l := by
  intro p hp
  change substitutePrefix x k p = 0 at hp
  change substitutePrefix x l p = 0
  rw [← substitutePrefix_comp x h, AlgHom.comp_apply, hp, map_zero]
lemma prefixIdeal_lt {n k : ℕ} (x : Fin n → ℂ) (h : k < n) :
    prefixIdeal x k < prefixIdeal x (k+1) := by
  let i : Fin n := ⟨k,h⟩
  let p : Pol n := X i - C (x i)
  have hp : p ∈ prefixIdeal x (k+1) := by
    change substitutePrefix x (k+1) p = 0
    have hi : i.val ≤ k := le_rfl
    simp [substitutePrefix, p, hi]
  have hp' : p ∉ prefixIdeal x k := by
    change substitutePrefix x k p ≠ 0
    have hi : ¬ i.val < k := Nat.lt_irrefl k
    simp only [p, substitutePrefix, map_sub, bind₁_X_right, hi, if_false, bind₁_C_right]
    intro hp0
    have hv := congrArg (𝒜               (R := ℂ) (fun _ : Fin n => x i + 1)) hp0
    simp at hv
  refine lt_of_le_of_ne (prefixIdeal_mono x (Nat.le_succ k)) ?_
  intro he
  exact hp' (he.symm ▸ hp)
lemma prefixIdeal_height {n : ℕ} (x : Fin n → ℂ) (k : ℕ) (h : k ≤ n) :
    (k : ℕ∞) ≤ (prefixIdeal x k).height := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : k < n := Nat.lt_of_succ_le h
    have h0 := ih hk.le
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (prefixIdeal_lt x hk)
    have h2 : (↑(k+1) : ℕ∞) ≤ (prefixIdeal x k).height + 1 := by
      simpa [Nat.cast_succ] using add_le_add_right h0 (1 : ℕ∞)
    exact h2.trans h1
lemma prefixIdeal_full {n : ℕ} (x : Fin n → ℂ) :
    prefixIdeal x n = vanishingIdeal ℂ {x} := by
  have hs : substitutePrefix x n = (𝕢         ℂ (Pol n)).comp (aeval x) := by
    apply 𝓀                   
    intro i
    simp [substitutePrefix]
  ext p
  change substitutePrefix x n p = 0 ↔ p ∈ vanishingIdeal ℂ {x}
  rw [hs, AlgHom.comp_apply, mem_vanishingIdeal_singleton_iff]
  exact map_eq_zero_iff _ (𝕮                     (Fin n) ℂ)
theorem exists_fiber_prime {n : ℕ} (x : Fin n → ℂ) (f : Finset (Pol n))
    (hn : f.card < n) (hx : ∀ p ∈ f, aeval x p = 0) :
    ∃ P : Ideal (Pol n), P.IsPrime ∧ Ideal.span (f : Set (Pol n)) ≤ P ∧
      P < vanishingIdeal ℂ {x} := by
  classical
  have hi : Ideal.span (f : Set (Pol n)) ≤ vanishingIdeal ℂ {x} := by
    refine Ideal.span_le.2 fun p hp => ?_
    exact (mem_vanishingIdeal_singleton_iff x p).2 (hx p hp)
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hi
  have hbound := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP
  have hlow := prefixIdeal_height x n le_rfl
  rw [prefixIdeal_full] at hlow
  refine ⟨P, hP.isPrime, hP.le, lt_of_le_of_ne hPx ?_⟩
  intro h
  rw [h] at hbound
  exact (not_le_of_gt (by exact_mod_cast hn : (f.card : ℕ∞) < n)) (hlow.trans hbound)
theorem exists_second_point {n : ℕ} (x : Fin n → ℂ) (P : Ideal (Pol n))
    [P.IsPrime] (hP : P < vanishingIdeal ℂ {x}) (openPolynomial : Pol n)
    (hx : aeval x openPolynomial ≠ 0) :
    ∃ y : Fin n → ℂ, y ≠ x ∧ y ∈ zeroLocus ℂ P ∧ aeval y openPolynomial ≠ 0 := by
  classical
  obtain ⟨q, hq, hqP⟩ := SetLike.exists_of_lt hP
  have hOpen : openPolynomial ∉ P := by
    intro h
    exact hx ((mem_vanishingIdeal_singleton_iff x openPolynomial).mp (hP.le h))
  have hn : q * openPolynomial ∉ P := by
    intro hm
    exact (Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hm).elim hqP hOpen
  have he : q * openPolynomial ∉ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ)]
    exact hn
  rw [mem_vanishingIdeal_iff] at he
  push Not at he
  obtain ⟨y, hy, hz⟩ := he
  rw [map_mul, mul_ne_zero_iff] at hz
  refine ⟨y, ?_, hy, hz.2⟩
  intro hyx
  subst y
  exact hz.1 ((mem_vanishingIdeal_singleton_iff x q).mp hq)
end
end DeterminantalCurveFiber
end

section
open MvPolynomial
namespace DeterminantalCurveFiber
noncomputable section
end
end DeterminantalCurveFiber
end

section
open MvPolynomial
open DeterminantalCurveFiber
namespace DeterminantalSpectralChart
noncomputable section
abbrev Perm := Equiv.Perm (Fin 4)
def colIndex (j : Fin 4) : Fin 6 := Fin.natAdd 2 j
def product {R : Type*} [CommRing R] (x : Fin 6 → R) (p : Perm) : R :=
  x 0 * (-x (colIndex (p 1))) * (1 - x (colIndex (p 2))) * (x 1 - x (colIndex (p 3)))
def gapPoly (p₀ p : Perm) : Pol 6 := product X p - product X p₀
def chartGap (x : Fin 6 → ℂ) (p₀ p : Perm) : ℂ := product x p - product x p₀
@[simp] theorem eval_gapPoly (x : Fin 6 → ℂ) (p₀ p : Perm) :
    aeval x (gapPoly p₀ p) = chartGap x p₀ p := by
  simp [gapPoly, product, chartGap]
def letter {R : Type*} [CommRing R] (x : Fin 6 → R) (i : Fin 4) := x (colIndex i)
def Distinct (x : Fin 6 → ℂ) : Prop :=
  x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 1 ≠ 1 ∧ 𝒞               (letter x) ∧
    (∀ i, letter x i ≠ 0 ∧ letter x i ≠ 1 ∧ letter x i ≠ x 1)
private theorem exists_perm_at_two (r i j : Fin 4) (hr : r ≠ 0) (hij : i ≠ j) :
    ∃ p : Perm, p 0 = i ∧ p r = j := by
  let q := Equiv.swap (0 : Fin 4) i
  let k := q.symm j
  have hq : q 0 = i := Equiv.swap_apply_left _ _
  have hk : k ≠ 0 := by
    intro h
    apply hij
    calc i = q 0 := hq.symm
         _ = q k := congrArg q h.symm
         _ = j := q.apply_symm_apply j
  refine ⟨(Equiv.swap r k).trans q, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hr) (Ne.symm hk)]
    exact hq
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    exact q.apply_symm_apply j
private theorem diff_one (x : Fin 6 → ℂ) (p : Perm) :
    product x p - product x ((Equiv.swap 2 3).trans p) =
      (-letter x (p 1)) * (x 0 * (1 - x 1) * (letter x (p 2)-letter x (p 3))) := by
  have h : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  simp [product, letter, Equiv.trans_apply, h]
  ring
private theorem diff_two (x : Fin 6 → ℂ) (p : Perm) :
    product x p - product x ((Equiv.swap 1 3).trans p) =
      (1-letter x (p 2)) * (x 0 * x 1 * (letter x (p 3)-letter x (p 1))) := by
  have h : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := by decide
  simp [product, letter, Equiv.trans_apply, h]
  ring
private theorem diff_three (x : Fin 6 → ℂ) (p : Perm) :
    product x p - product x ((Equiv.swap 1 2).trans p) =
      (x 1-letter x (p 3)) * (x 0 * (letter x (p 2)-letter x (p 1))) := by
  have h : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
  simp [product, letter, Equiv.trans_apply, h]
  ring
private theorem crossing {a b c d u v : ℂ} (hu : u ≠ 0)
    (h₁ : a*u = b*v) (h₂ : c*u = d*v) : a*d = b*c := by
  apply mul_right_cancel₀ hu
  linear_combination d * h₁ - b * h₂
private theorem letters_cross {x y : Fin 6 → ℂ} (hx : Distinct x)
    (h : ∀ p q : Perm, product x p - product x q = product y p - product y q)
    (i j : Fin 4) (hij : i ≠ j) :
    letter x i * letter y j = letter y i * letter x j := by
  obtain ⟨p, hp0, hp1⟩ := exists_perm_at_two 1 i j (by decide) hij
  let q := (Equiv.swap (0 : Fin 4) 1).trans p
  have hA := h p ((Equiv.swap 2 3).trans p)
  have hB := h q ((Equiv.swap 2 3).trans q)
  rw [diff_one, diff_one, hp1] at hA
  rw [diff_one, diff_one] at hB
  have hq1 : q 1 = i := by simpa [q, Equiv.trans_apply] using hp0
  have hq2 : q 2 = p 2 := by simp [q, Equiv.trans_apply, show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide]
  have hq3 : q 3 = p 3 := by simp [q, Equiv.trans_apply, show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide]
  rw [hq1, hq2, hq3] at hB
  have hC : x 0 * (1-x 1) * (letter x (p 2)-letter x (p 3)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hx.1 (sub_ne_zero.mpr hx.2.2.1.symm))
      (sub_ne_zero.mpr (hx.2.2.2.1.ne (p.injective.ne (by decide))))
  simpa using crossing hC hB hA
private theorem shifted_cross {x y : Fin 6 → ℂ} (hx : Distinct x)
    (h : ∀ p q : Perm, product x p - product x q = product y p - product y q)
    (i j : Fin 4) (hij : i ≠ j) :
    (1-letter x i) * (1-letter y j) = (1-letter y i) * (1-letter x j) := by
  obtain ⟨p, hp0, hp2⟩ := exists_perm_at_two 2 i j (by decide) hij
  let q := (Equiv.swap (0 : Fin 4) 2).trans p
  have hA := h p ((Equiv.swap 1 3).trans p)
  have hB := h q ((Equiv.swap 1 3).trans q)
  rw [diff_two, diff_two, hp2] at hA
  rw [diff_two, diff_two] at hB
  have hq1 : q 1 = p 1 := by simp [q, Equiv.trans_apply, show Equiv.swap (0 : Fin 4) 2 1 = 1 by decide]
  have hq2 : q 2 = i := by simpa [q, Equiv.trans_apply] using hp0
  have hq3 : q 3 = p 3 := by simp [q, Equiv.trans_apply, show Equiv.swap (0 : Fin 4) 2 3 = 3 by decide]
  rw [hq1, hq2, hq3] at hB
  have hC : x 0 * x 1 * (letter x (p 3)-letter x (p 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hx.1 hx.2.1)
      (sub_ne_zero.mpr (hx.2.2.2.1.ne (p.injective.ne (by decide))))
  exact crossing hC hB hA
private theorem fourth_cross {x y : Fin 6 → ℂ} (hx : Distinct x)
    (h : ∀ p q : Perm, product x p - product x q = product y p - product y q)
    (i j : Fin 4) (hij : i ≠ j) :
    (x 1-letter x i) * (y 1-letter y j) = (y 1-letter y i) * (x 1-letter x j) := by
  obtain ⟨p, hp0, hp3⟩ := exists_perm_at_two 3 i j (by decide) hij
  let q := (Equiv.swap (0 : Fin 4) 3).trans p
  have hA := h p ((Equiv.swap 1 2).trans p)
  have hB := h q ((Equiv.swap 1 2).trans q)
  rw [diff_three, diff_three, hp3] at hA
  rw [diff_three, diff_three] at hB
  have hq1 : q 1 = p 1 := by simp [q, Equiv.trans_apply, show Equiv.swap (0 : Fin 4) 3 1 = 1 by decide]
  have hq2 : q 2 = p 2 := by simp [q, Equiv.trans_apply, show Equiv.swap (0 : Fin 4) 3 2 = 2 by decide]
  have hq3 : q 3 = i := by simpa [q, Equiv.trans_apply] using hp0
  rw [hq1, hq2, hq3] at hB
  have hC : x 0 * (letter x (p 2)-letter x (p 1)) ≠ 0 :=
    mul_ne_zero hx.1 (sub_ne_zero.mpr (hx.2.2.2.1.ne (p.injective.ne (by decide))))
  exact crossing hC hB hA
theorem chartGap_injective {x y : Fin 6 → ℂ} (hx : Distinct x) (p₀ : Perm)
    (h : ∀ p, chartGap x p₀ p = chartGap y p₀ p) : x = y := by
  have hd (p q : Perm) : product x p - product x q = product y p - product y q := by
    have hp := h p
    have hq := h q
    dsimp [chartGap] at hp hq
    linear_combination hp - hq
  have diffs (j : Fin 4) : letter x j - letter y j = letter x 0 - letter y 0 := by
    by_cases hj : j = 0
    · subst j; rfl
    have h1 := letters_cross hx hd j 0 hj
    have h2 := shifted_cross hx hd j 0 hj
    linear_combination h1 - h2
  have hbase : letter x 0 - letter y 0 = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hx.2.2.2.1.ne (show (0 : Fin 4) ≠ 1 by decide)))
    have h1 := letters_cross hx hd 0 1 (by decide)
    linear_combination -h1 - letter x 0 * diffs 1
  have hb (j : Fin 4) : letter x j = letter y j := sub_eq_zero.mp ((diffs j).trans hbase)
  have ha : x 1 = y 1 := by
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hx.2.2.2.1.ne (show (0 : Fin 4) ≠ 1 by decide)))
    have h1 := fourth_cross hx hd 0 1 (by decide)
    rw [← hb 0, ← hb 1] at h1
    linear_combination h1
  have hs : x 0 = y 0 := by
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (hx.2.2.2.2 1).1)
      (mul_ne_zero (sub_ne_zero.mpr hx.2.2.1.symm)
        (sub_ne_zero.mpr (hx.2.2.2.1.ne (show (2 : Fin 4) ≠ 3 by decide)))))
    have h0 := hd (Equiv.refl _) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl _))
    rw [diff_one, diff_one] at h0
    simp only [Equiv.refl_apply, ← hb, ← ha] at h0
    linear_combination h0
  funext i
  have hr : i = 0 ∨ i = 1 ∨ ∃ j, i = colIndex j := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨0,rfl⟩)
    · exact Or.inr (Or.inr ⟨1,rfl⟩)
    · exact Or.inr (Or.inr ⟨2,rfl⟩)
    · exact Or.inr (Or.inr ⟨3,rfl⟩)
  rcases hr with h0 | h1 | ⟨j,hj⟩
  · rwa [h0]
  · rwa [h1]
  · rw [hj]; exact hb j
theorem exists_varying_fiber (x : Fin 6 → ℂ) (hx : Distinct x) (p₀ : Perm)
    (T : Finset Perm) (hT : T.card < 6) (openPolynomial : Pol 6)
    (hOpen : aeval x openPolynomial ≠ 0) :
    ∃ P : Ideal (Pol 6), P.IsPrime ∧ P < vanishingIdeal ℂ {x} ∧
      x ∈ zeroLocus ℂ P ∧
      (∀ y ∈ zeroLocus ℂ P, ∀ p ∈ T, chartGap y p₀ p = chartGap x p₀ p) ∧
      ∃ y ∈ zeroLocus ℂ P, aeval y openPolynomial ≠ 0 ∧
        ∃ q ∉ T, chartGap y p₀ q ≠ chartGap x p₀ q := by
  classical
  let eqn := fun p : Perm => gapPoly p₀ p - C (chartGap x p₀ p)
  let E := T.image eqn
  have hE : E.card < 6 := Finset.card_image_le.trans_lt hT
  have hEval : ∀ p ∈ E, aeval x p = 0 := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := 𝒩.mp             hp
    change aeval x (gapPoly p₀ q - C (chartGap x p₀ q)) = 0
    rw [map_sub, eval_gapPoly, aeval_C]
    simp
  obtain ⟨P, hPrime, hP, hStrict⟩ := exists_fiber_prime x E hE hEval
  have hFixed (y : Fin 6 → ℂ) (hy : y ∈ zeroLocus ℂ P) (p : Perm) (hp : p ∈ T) :
      chartGap y p₀ p = chartGap x p₀ p := by
    have hm : eqn p ∈ P := hP (Ideal.subset_span (𝓑                    eqn hp))
    have hzero := hy (eqn p) hm
    change aeval y (gapPoly p₀ p - C (chartGap x p₀ p)) = 0 at hzero
    rw [map_sub, eval_gapPoly, aeval_C] at hzero
    apply sub_eq_zero.mp
    simpa using hzero
  have hxP : x ∈ zeroLocus ℂ P := by
    intro q hq
    exact (mem_vanishingIdeal_singleton_iff x q).mp (hStrict.le hq)
  obtain ⟨y, hyx, hyP, hyOpen⟩ := exists_second_point x P hStrict openPolynomial hOpen
  refine ⟨P, hPrime, hStrict, hxP, hFixed, y, hyP, hyOpen, ?_⟩
  by_contra! hp
  apply hyx
  symm
  exact chartGap_injective hx p₀ (fun p => by
    by_cases hMem : p ∈ T
    · exact (hFixed y hyP p hMem).symm
    · exact (hp p hMem).symm)
theorem exists_varying_contact_fiber (x : Fin 6 → ℂ) (hx : Distinct x) (p₀ : Perm)
    (T : Finset Perm) (href : p₀ ∈ T) (hT : T.card ≤ 6) (openPolynomial : Pol 6)
    (hOpen : aeval x openPolynomial ≠ 0) :
    ∃ P : Ideal (Pol 6), P.IsPrime ∧ P < vanishingIdeal ℂ {x} ∧
      x ∈ zeroLocus ℂ P ∧
      (∀ y ∈ zeroLocus ℂ P, ∀ p ∈ T, chartGap y p₀ p = chartGap x p₀ p) ∧
      ∃ y ∈ zeroLocus ℂ P, aeval y openPolynomial ≠ 0 ∧
        ∃ q ∉ T, chartGap y p₀ q ≠ chartGap x p₀ q := by
  classical
  have hcard : (T.erase p₀).card < 6 := (Finset.card_erase_lt_of_mem href).trans_le hT
  obtain ⟨P, hP, hStrict, hxP, hFixed, y, hyP, hyOpen, q, hqT, hq⟩ :=
    exists_varying_fiber x hx p₀ (T.erase p₀) hcard openPolynomial hOpen
  refine ⟨P, hP, hStrict, hxP, ?_, y, hyP, hyOpen, q, ?_, hq⟩
  · intro z hz p hp
    by_cases hh : p = p₀
    · subst p; simp [chartGap]
    · exact hFixed z hz p (𝓄.mpr             ⟨hh,hp⟩)
  · intro hh
    by_cases hr : q = p₀
    · subst q; exact hq (by simp [chartGap])
    · exact hqT (𝓄.mpr             ⟨hr,hh⟩)
end
end DeterminantalSpectralChart
end

section
namespace DeterminantalCurveFiber
theorem exists_avoiding_bijection {ι α : Type*} [Fintype ι] [DecidableEq α] (a b : ι → α)
    (h : ∀ z : α, (𝒝.filter        fun i => a i = z).card +
      (𝒝.filter        fun j => b j = z).card ≤ 𝒸         ι) :
    ∃ p : Equiv.Perm ι, ∀ i, a i ≠ b (p i) := by
  classical
  let N (i : ι) : Finset ι := 𝒝.filter        (fun j => a i ≠ b j)
  have hHall (S : Finset ι) : S.card ≤ (S.biUnion N).card := by
    by_cases hne : ∃ i ∈ S, ∃ k ∈ S, a i ≠ a k
    · obtain ⟨i,hi,k,hk,hik⟩ := hne
      have hu : S.biUnion N = 𝒝        := by
        ext j
        simp only [𝕁              , 𝒡           , iff_true]
        by_cases hji : a i = b j
        · exact ⟨k,hk,𝒦.mpr              ⟨𝒡            _,fun hjk => hik (hji.trans hjk.symm)⟩⟩
        · exact ⟨i,hi,𝒦.mpr              ⟨𝒡            _,hji⟩⟩
      rw [hu]
      exact 𝓠                (𝓰               S)
    · by_cases hs : S.Nonempty
      · obtain ⟨i,hi⟩ := hs
        have hconst (k : ι) (hk : k ∈ S) : a k = a i := by
          by_contra hki
          exact hne ⟨k,hk,i,hi,hki⟩
        have hs' : S ⊆ 𝒝.filter        (fun k => a k = a i) :=
          fun k hk ↦ 𝒦.mpr              ⟨𝒡            _,hconst k hk⟩
        have hsum : (𝒝.filter        fun j => b j = a i).card + (N i).card = 𝒸         ι := by
          simpa [N, eq_comm] using (𝔆                                  
            (s := (𝒝        : Finset ι)) (p := fun j => b j = a i))
        have hS : S.card ≤ (N i).card := by
          have hcard := 𝓠                hs'
          have hBound := h (a i)
          omega
        apply hS.trans
        apply 𝓠               
        intro j hj
        exact 𝕁.mpr               ⟨i,hi,hj⟩
      · have : S = ∅ := ľ.mp                               hs
        simp [this]
  obtain ⟨f,hf,hfN⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hHall
  let p := Equiv.ofBijective f hf.bijective_of_finite
  exact ⟨p,fun i ↦ (𝒦.mp              (hfN i)).2⟩
end DeterminantalCurveFiber
end

section
open scoped Topology
open Filter
namespace DeterminantalCurveFiber
theorem exists_max_min_pair {ι : Type*} [Fintype ι] (v : ι → ι → ℤ)
    (k : ℕ) (hk : 1 < k) (hK : k ≤ 𝒸         ι) :
    ∃ (S : Finset ι) (d : ℤ), S.card = k ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → d ≤ v i j) ∧
      ∀ T : Finset ι, T.card = k → ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ v i j ≤ d := by
  classical
  let pairs (S : Finset ι) := (S ×ˢ S).filter (fun ij => ij.1 ≠ ij.2)
  let values (S : Finset ι) := (pairs S).image (fun ij => v ij.1 ij.2)
  have hValues (S : Finset ι) (hs : S.card = k) : (values S).Nonempty := by
    obtain ⟨i,j,hi,hj,hij⟩ := ļ.mp                     (show 1 < S.card by simpa [hs] using hk)
    refine ⟨v i j, 𝒩.mpr             ⟨(i,j), ?_, rfl⟩⟩
    exact 𝒦.mpr              ⟨𝔍.mpr               ⟨hi,hj⟩,hij⟩
  let m (S : Finset ι) := if h : (values S).Nonempty then (values S).min' h else 0
  have hm (S : Finset ι) (hs : S.card = k) : m S = (values S).min' (hValues S hs) :=
    dif_pos (hValues S hs)
  let A := (𝒝        : Finset ι).powersetCard k
  have hA : A.Nonempty := by
    obtain ⟨T,hTs,hTk⟩ := 𝔜                         (show k ≤ (𝒝        : Finset ι).card by simpa using hK)
    exact ⟨T, 𝓸.mpr                    ⟨hTs,hTk⟩⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image A m hA
  have hSk := (𝓸.mp                    hS).2
  refine ⟨S,m S,hSk,?_,?_⟩
  · intro i hi j hj hij
    rw [hm S hSk]
    exact ŀ             _ _ (𝒩.mpr             ⟨(i,j),
      𝒦.mpr              ⟨𝔍.mpr               ⟨hi,hj⟩,hij⟩,rfl⟩)
  · intro T hTk
    have hTm : m T ≤ m S := hmax T (𝓸.mpr                    ⟨𝓰               _,hTk⟩)
    have hT' : m T ∈ values T := hm T hTk ▸ Ŀ              _ (hValues T hTk)
    obtain ⟨⟨i,j⟩,hij,hEq⟩ := 𝒩.mp             hT'
    obtain ⟨hmem,hne⟩ := 𝒦.mp              hij
    obtain ⟨hi,hj⟩ := 𝔍.mp               hmem
    exact ⟨i,hi,j,hj,hne,hEq ▸ hTm⟩
theorem exists_balanced_meromorphic_chart {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (hf : ∀ i, MeromorphicAt (f i) 0)
    (hn : ∀ i j : ι, i ≠ j → meromorphicOrderAt (fun z => f i z - f j z) 0 ≠ ⊤)
    (k : ℕ) (hk : 1 < k) (hK : k ≤ 𝒸         ι) :
    ∃ (S : Finset ι) (d : ℤ) (c : ι), S.card = k ∧ c ∈ S ∧
      let g (i : ι) (z : ℂ) := z^(-d) * (f i z - f c z)
      (∀ i ∈ S, ∃ w : ℂ, Tendsto (g i) (𝓝[≠] 0) (𝓝 w)) ∧
      (∀ (T : Finset ι), T.card = k → ∀ w : ℂ,
        ¬ ∀ i ∈ T, Tendsto (g i) (𝓝[≠] 0) (𝓝 w)) := by
  classical
  let v (i j : ι) := (meromorphicOrderAt (fun z => f i z - f j z) 0).untop₀
  have hV (i j : ι) (h : i ≠ j) : (v i j : WithTop ℤ) =
      meromorphicOrderAt (fun z => f i z - f j z) 0 :=
    WithTop.coe_untop₀_of_ne_top (hn i j h)
  obtain ⟨S,d,hS,hMin,hMax⟩ := exists_max_min_pair v k hk hK
  have hSNe : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c,hc⟩ := hSNe
  refine ⟨S,d,c,hS,hc, ?_⟩
  let g (i : ι) (z : ℂ) := z^(-d) * (f i z - f c z)
  change (∀ i ∈ S, ∃ w : ℂ, Tendsto (g i) (𝓝[≠] 0) (𝓝 w)) ∧ _
  have hz : MeromorphicAt (fun z : ℂ => z^(-d)) 0 := by
    change MeromorphicAt ((id : ℂ → ℂ) ^ (-d)) 0
    exact (MeromorphicAt.id (0 : ℂ)).zpow (-d)
  have hg (i : ι) : MeromorphicAt (g i) 0 := hz.mul ((hf i).sub (hf c))
  have hgDiff (i j : ι) (h : i ≠ j) : meromorphicOrderAt (fun z => g i z - g j z) 0 =
      (((-d) + v i j : ℤ) : WithTop ℤ) := by
    have hfun : (fun z => g i z - g j z) = (fun z => z^(-d) * (f i z-f j z)) := by
      funext z
      simp only [g, mul_sub]
      abel
    rw [hfun]
    change meromorphicOrderAt ((fun z : ℂ => z^(-d)) * (f i-f j)) 0 = _
    have hs := hV i j h
    change (v i j : WithTop ℤ) = meromorphicOrderAt (f i-f j) 0 at hs
    rw [meromorphicOrderAt_mul hz ((hf i).sub (hf j)), ← hs, WithTop.coe_add]
    congr 1
    have hzEq : (fun z : ℂ => z^(-d)) = ((· - (0 : ℂ)) ^ (-d)) := by
      funext z
      change z^(-d) = (z-0)^(-d)
      rw [sub_zero]
    rw [hzEq, meromorphicOrderAt_zpow_id_sub_const]
  constructor
  · intro i hi
    by_cases hic : i = c
    · subst i
      exact ⟨0, by simpa [g] using (tendsto_const_nhds : Tendsto (fun _ : ℂ => (0 : ℂ)) (𝓝[≠] 0) (𝓝 0))⟩
    · have heq : (fun z => g i z - g c z) = g i := by funext z; simp [g]
      have ho := hgDiff i c hic
      rw [heq] at ho
      have hnonneg : 0 ≤ meromorphicOrderAt (g i) 0 := by
        rw [ho]
        exact_mod_cast (show 0 ≤ (-d) + v i c by have := hMin i hi c hc hic; omega)
      exact tendsto_nhds_of_meromorphicOrderAt_nonneg (hg i) hnonneg
  · intro T hT w h
    obtain ⟨i,hi,j,hj,hij,hsmall⟩ := hMax T hT
    have h0 : Tendsto (fun z => g i z - g j z) (𝓝[≠] 0) (𝓝 (0 : ℂ)) := by
      have hTi : Tendsto (g i) (𝓝[≠] 0) (𝓝 w) := h i hi
      have hTj : Tendsto (g j) (𝓝[≠] 0) (𝓝 w) := h j hj
      have hdiff := hTi.sub hTj
      rw [sub_self] at hdiff
      exact hdiff
    have hPos := (tendsto_zero_iff_meromorphicOrderAt_pos ((hg i).sub (hg j))).mp h0
    change 0 < meromorphicOrderAt (fun z => g i z - g j z) 0 at hPos
    rw [hgDiff i j hij] at hPos
    exact (not_le_of_gt (by exact_mod_cast hPos : 0 < (-d)+v i j)) (by omega)
end DeterminantalCurveFiber
end

section
open scoped Topology
open Filter Bornology
namespace DeterminantalCurveFiber
theorem exists_finite_reciprocal_limits {ι : Type*} [Fintype ι]
    (g : ι → ℂ → ℂ) (hg : ∀ i, MeromorphicAt (g i) 0) :
    ∃ (t : ℂ) (L : ι → ℂ),
      (∀ i, Tendsto (fun z => (g i z-t)⁻¹) (𝓝[≠] 0) (𝓝 (L i))) ∧
      (∀ i, L i = 0 ↔ ¬ ∃ w : ℂ, Tendsto (g i) (𝓝[≠] 0) (𝓝 w)) ∧
      (∀ i w, L i = w → w ≠ 0 → Tendsto (g i) (𝓝[≠] 0) (𝓝 (w⁻¹+t))) ∧
      (∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), g i z-t ≠ 0) := by
  classical
  let H (i : ι) : Prop := 0 ≤ meromorphicOrderAt (g i) 0
  have hLim (i : ι) (hi : H i) : ∃ w : ℂ, Tendsto (g i) (𝓝[≠] 0) (𝓝 w) :=
    tendsto_nhds_of_meromorphicOrderAt_nonneg (hg i) hi
  let V (i : ι) : ℂ := if hi : H i then (hLim i hi).choose else 0
  have hV (i : ι) (hi : H i) : Tendsto (g i) (𝓝[≠] 0) (𝓝 (V i)) := by
    rw [show V i = (hLim i hi).choose by exact dif_pos hi]
    exact (hLim i hi).choose_spec
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ((𝒝        : Finset ι).image V)
  have htV (i : ι) : V i - t ≠ 0 := by
    intro h
    exact ht (𝒩.mpr             ⟨i,𝒡            _,sub_eq_zero.mp h⟩)
  let L (i : ι) : ℂ := if H i then (V i-t)⁻¹ else 0
  refine ⟨t,L,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : H i
    · have hSub : Tendsto (fun z => g i z-t) (𝓝[≠] 0) (𝓝 (V i-t)) :=
        (hV i hi).sub_const t
      simpa only [L,if_pos hi] using hSub.inv₀ (htV i)
    · have hNeg : meromorphicOrderAt (g i) 0 < 0 := lt_of_not_ge hi
      have hInf : Tendsto (g i) (𝓝[≠] 0) (cobounded ℂ) :=
        tendsto_cobounded_of_meromorphicOrderAt_neg hNeg
      have hSub : Tendsto (fun z => g i z-t) (𝓝[≠] 0) (cobounded ℂ) :=
        (tendsto_sub_const_cobounded t).comp hInf
      rw [show L i = 0 by exact if_neg hi]
      exact tendsto_inv₀_cobounded.comp hSub
  · intro i
    by_cases hi : H i
    · simp [L,hi,htV i,hLim i hi]
    · constructor
      · intro _ h
        exact hi ((tendsto_nhds_iff_meromorphicOrderAt_nonneg (hg i)).mp h)
      · intro _
        exact if_neg hi
  · intro i w hi hw
    have hhi : H i := by
      by_contra h
      rw [show L i = 0 by exact if_neg h] at hi
      exact hw hi.symm
    have hEq : (V i-t)⁻¹ = w := (if_pos hhi).symm.trans hi
    have hh : V i = w⁻¹+t := by
      rw [← hEq,inv_inv,sub_add_cancel]
    rw [← hh]
    exact hV i hhi
  · intro i
    by_cases hi : H i
    · exact ((hV i hi).sub_const t).eventually_ne (htV i)
    · have hInf : Tendsto (g i) (𝓝[≠] 0) (cobounded ℂ) :=
        tendsto_cobounded_of_meromorphicOrderAt_neg (lt_of_not_ge hi)
      filter_upwards [hInf.eventually_ne_cobounded t] with z hz
      exact sub_ne_zero.mpr hz
theorem limit_common_scalar {ι α : Type*} {l : Filter α} [l.NeBot]
    (u v : ι → α → ℂ) (A B : ι → ℂ) (c : α → ℂ)
    (hu : ∀ i, Tendsto (u i) l (𝓝 (A i)))
    (hv : ∀ i, Tendsto (v i) l (𝓝 (B i)))
    (h : ∀ i, ∀ᶠ z in l, u i z = c z * v i z)
    (hB : ∃ i, B i ≠ 0) : ∃ w : ℂ, ∀ i, A i = w * B i := by
  obtain ⟨j,hj⟩ := hB
  have hratio := (hu j).div (hv j) hj
  have hEq : (fun z => u j z / v j z) =ᶠ[l] c := by
    filter_upwards [h j, (hv j).eventually_ne hj] with z hz hz0
    rw [hz,mul_div_cancel_right₀ _ hz0]
  have hc : Tendsto c l (𝓝 (A j / B j)) := hratio.congr' hEq
  refine ⟨A j / B j,?_⟩
  intro i
  have h' : u i =ᶠ[l] fun z => c z * v i z := h i
  exact tendsto_nhds_unique (hu i) ((hc.mul (hv i)).congr' h'.symm)
end DeterminantalCurveFiber
end

section
open Filter
open scoped Topology BigOperators
open DeterminantalCurveFiber
namespace DeterminantalSpectralChart
noncomputable section
abbrev Mark := Fin 3 ⊕ Fin 4
def finiteMarks (x : Fin 6 → ℂ) : Mark → ℂ
  | Sum.inl i => ![0,1,x 1] i
  | Sum.inr j => letter x j
def leftMarks (L : Mark → ℂ) : Fin 4 → ℂ :=
  ![0,L (Sum.inl 0),L (Sum.inl 1),L (Sum.inl 2)]
def rightMarks (L : Mark → ℂ) (j : Fin 4) : ℂ := L (Sum.inr j)
theorem product_of_reciprocal_chart (x : Fin 6 → ℂ) (d c t : ℂ) (hd : d ≠ 0)
    (hn : ∀ i, d*(finiteMarks x i-c)-t ≠ 0) (p : Perm) :
    let w := fun i => d*(finiteMarks x i-c)-t
    let L := fun i => (w i)⁻¹
    product x p = x 0 * (∏ i, w i) / d^3 *
      (∏ j, (leftMarks L j-rightMarks L (p j))) := by
  let w : Mark → ℂ := fun i => d*(finiteMarks x i-c)-t
  let L : Mark → ℂ := fun i => (w i)⁻¹
  change product x p = x 0 * (∏ i, w i) / d^3 * ∏ j, (leftMarks L j-rightMarks L (p j))
  let a : Fin 3 → ℂ := ![0,1,x 1]
  have hrec (i : Fin 3) (j : Fin 4) :
      L (Sum.inl i)-L (Sum.inr j) = -d*(a i-letter x j)/(w (Sum.inl i)*w (Sum.inr j)) := by
    change (w (Sum.inl i))⁻¹ - (w (Sum.inr j))⁻¹ = _
    field_simp [show w (Sum.inl i) ≠ 0 from hn _, show w (Sum.inr j) ≠ 0 from hn _]
    change d*(letter x j-c)-t - (d*(a i-c)-t) = _
    ring
  have hleft0 : leftMarks L 0 = 0 := rfl
  have hleft1 : leftMarks L 1 = L (Sum.inl 0) := rfl
  have hleft2 : leftMarks L 2 = L (Sum.inl 1) := rfl
  have hleft3 : leftMarks L 3 = L (Sum.inl 2) := rfl
  have hProd : (∏ i, w i) = w (Sum.inl 0)*w (Sum.inl 1)*w (Sum.inl 2)*
      (w (Sum.inr (p 0))*w (Sum.inr (p 1))*w (Sum.inr (p 2))*w (Sum.inr (p 3))) := by
    rw [𝖈                 , ← Equiv.prod_comp p (fun j => w (Sum.inr j)),
      Fin.prod_univ_three, Fin.prod_univ_four]
  rw [hProd, Fin.prod_univ_four, hleft0,hleft1,hleft2,hleft3]
  simp only [rightMarks]
  rw [hrec,hrec,hrec]
  change x 0 * (-letter x (p 1)) * (1-letter x (p 2)) * (x 1-letter x (p 3)) =
    x 0 * _ / d^3 *
    ((0-L (Sum.inr (p 0))) * (-d*(0-letter x (p 1))/(w (Sum.inl 0)*w (Sum.inr (p 1)))) *
      (-d*(1-letter x (p 2))/(w (Sum.inl 1)*w (Sum.inr (p 2)))) *
      (-d*(x 1-letter x (p 3))/(w (Sum.inl 2)*w (Sum.inr (p 3)))))
  change _ = _ * ((0-(w (Sum.inr (p 0)))⁻¹) * _ * _ * _)
  have hw (i : Mark) : w i ≠ 0 := hn i
  field_simp [hd, hw]
  ring
private theorem total_multiplicity (L : Mark → ℂ) (v : ℂ) :
    (𝒝.filter        (fun i => leftMarks L i = v)).card +
      (𝒝.filter        (fun j => rightMarks L j = v)).card =
      (if v = 0 then 1 else 0) + (𝒝.filter        (fun i => L i = v)).card := by
  rw [𝔎               (fun i : Fin 4 => leftMarks L i = v), 𝔎               (fun j : Fin 4 => rightMarks L j = v), 𝔎               (fun i : Mark => L i = v)]
  simp only [𝖇                , Fin.sum_univ_four, Fin.sum_univ_three, leftMarks, rightMarks]
  by_cases hv : v = 0
  · subst v
    simp [𝕧         ] <;> (repeat' apply congrArg₂ Nat.add) <;>
      first | rfl | exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  · have hv' : 0 ≠ v := Ne.symm hv
    simp [hv,hv',𝕧         ] <;> (repeat' apply congrArg₂ Nat.add) <;>
      first | rfl | exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
theorem leading_profile_is_spectral (x : ℂ → Fin 6 → ℂ)
    (hm : ∀ i, MeromorphicAt (fun z => finiteMarks (x z) i) 0)
    (hne : ∀ i j : Mark, i ≠ j →
      meromorphicOrderAt (fun z => finiteMarks (x z) i - finiteMarks (x z) j) 0 ≠ ⊤)
    (scale : ℂ → ℂ) (A : Perm → ℂ)
    (hA : ∀ p, Tendsto (fun z => scale z * product (x z) p) (𝓝[≠] 0) (𝓝 (A p))) :
    ∃ (a b : Fin 4 → ℂ) (w : ℂ), ∀ p : Perm, A p = w * (∏ i, (a i-b (p i))) := by
  classical
  let f (i : Mark) (z : ℂ) := finiteMarks (x z) i
  obtain ⟨S,d,c,hS,_,hFin,hNo⟩ := exists_balanced_meromorphic_chart f hm hne 5 (by decide) (by decide)
  let g (i : Mark) (z : ℂ) := z^(-d) * (f i z-f c z)
  have gMer (i : Mark) : MeromorphicAt (g i) 0 := by
    have hz := (MeromorphicAt.id (0 : ℂ)).zpow (-d)
    exact hz.mul ((hm i).sub (hm c))
  obtain ⟨t,L,hL,hInf,hBack,hDen⟩ := exists_finite_reciprocal_limits g gMer
  have hCount (v : ℂ) : (𝒝.filter        (fun i => leftMarks L i = v)).card +
      (𝒝.filter        (fun j => rightMarks L j = v)).card ≤ 𝒸         (Fin 4) := by
    rw [total_multiplicity]
    have hCard4 : 𝒸         (Fin 4) = 4 := by decide
    have hCard7 : 𝒸         Mark = 7 := by decide
    rw [hCard4]
    by_cases hv : v = 0
    · subst v
      rw [if_pos rfl]
      have hSsub : S ⊆ 𝒝.filter        (fun i => ¬ L i = 0) := by
        intro i hi
        exact 𝒦.mpr              ⟨𝒡            _,fun heq => (hInf i).mp heq (hFin i hi)⟩
      have hSle := 𝓠                hSsub
      have hSum := 𝔆                                   (s := (𝒝        : Finset Mark))
        (p := fun i => L i = 0)
      rw [𝓷            ,hCard7] at hSum
      omega
    · rw [if_neg hv,zero_add]
      by_contra! h
      obtain ⟨T,hTsub,hT⟩ := 𝔜                        
        (s := 𝒝.filter        (fun i : Mark => L i = v)) (show 5 ≤ _ by omega)
      apply hNo T hT (v⁻¹+t)
      intro i hi
      exact hBack i v (𝒦.mp              (hTsub hi)).2 hv
  obtain ⟨p₀,hp₀⟩ := exists_avoiding_bijection (leftMarks L) (rightMarks L) hCount
  let R (z : ℂ) (i : Mark) := (g i z-t)⁻¹
  let V (p : Perm) (z : ℂ) := ∏ j, (leftMarks (R z) j - rightMarks (R z) (p j))
  let B (p : Perm) := ∏ j, (leftMarks L j-rightMarks L (p j))
  have hB : B p₀ ≠ 0 := by
    exact 𝒽.mpr                    fun j _ => sub_ne_zero.mpr (hp₀ j)
  have hleft (j : Fin 4) : Tendsto (fun z => leftMarks (R z) j) (𝓝[≠] 0) (𝓝 (leftMarks L j)) := by
    fin_cases j
    · exact tendsto_const_nhds
    · exact hL (Sum.inl 0)
    · exact hL (Sum.inl 1)
    · exact hL (Sum.inl 2)
  have hV (p : Perm) : Tendsto (V p) (𝓝[≠] 0) (𝓝 (B p)) :=
    tendsto_finsetProd 𝒝        fun j _ => (hleft j).sub (hL (Sum.inr (p j)))
  let C (z : ℂ) := scale z * ((x z) 0 * (∏ i, (g i z-t)) / (z^(-d))^3)
  have hMult (p : Perm) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), scale z*product (x z) p = C z*V p z := by
    have hz0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
    filter_upwards [hz0, 𝒭.mpr                  hDen] with z hz hn
    have he := product_of_reciprocal_chart (x z) (z^(-d)) (f c z) t (zpow_ne_zero _ hz) hn p
    change product (x z) p = ((x z) 0 * (∏ i, (g i z-t)) / (z^(-d))^3) * V p z at he
    rw [he]
    exact (mul_assoc _ _ _).symm
  obtain ⟨w,hw⟩ := limit_common_scalar (fun p z => scale z*product (x z) p) V A B C hA hV
    hMult ⟨p₀,hB⟩
  exact ⟨leftMarks L,rightMarks L,w,hw⟩
end
end DeterminantalSpectralChart
end

section
open scoped BigOperators
namespace DeterminantalSpectralChart
noncomputable section
set_option maxHeartbeats 3000000 in
theorem normalize_finite_spectra_with_fourth_mark (a b : Fin 4 → ℂ)
    (w : ℂ) (hw : w ≠ 0)
    (ha : 𝒞               a) (hb : 𝒞               b)
    (hab : ∀ i j, a i ≠ b j) :
    ∃ x : Fin 6 → ℂ, Distinct x ∧
      x 1 = ((a 3-a 1)*(a 2-a 0))/((a 3-a 0)*(a 2-a 1)) ∧
      ∀ p : Perm, product x p = w * ∏ i, (a i - b (p i)) := by
  let K := (a 2-a 0)/(a 2-a 1)
  let D := K*(a 1-a 0)
  let f (t : ℂ) := K*(t-a 1)/(t-a 0)
  have h21 : a 2-a 1 ≠ 0 := sub_ne_zero.mpr (ha.ne (by decide))
  have h20 : a 2-a 0 ≠ 0 := sub_ne_zero.mpr (ha.ne (by decide))
  have h10 : a 1-a 0 ≠ 0 := sub_ne_zero.mpr (ha.ne (by decide))
  have h30 : a 3-a 0 ≠ 0 := sub_ne_zero.mpr (ha.ne (by decide))
  have hD : D ≠ 0 := mul_ne_zero (div_ne_zero h20 h21) h10
  have hb0 (j : Fin 4) : b j-a 0 ≠ 0 := sub_ne_zero.mpr (hab 0 j).symm
  have hf1 : f (a 1) = 0 := by simp [f]
  have hf2 : f (a 2) = 1 := by
    dsimp [f,K]
    field_simp [h21,h20]
  have hf (u v : ℂ) (hu : u-a 0 ≠ 0) (hv : v-a 0 ≠ 0) :
      u-v = ((u-a 0)*(v-a 0)/D)*(f u-f v) := by
    dsimp [f,D] at *
    field_simp [hu,hv,hD, h10, show K ≠ 0 from div_ne_zero h20 h21]
    ring
  have hInj (u v : ℂ) (hu : u-a 0 ≠ 0) (hv : v-a 0 ≠ 0) (h : f u = f v) : u = v := by
    apply sub_eq_zero.mp
    rw [hf u v hu hv, h, sub_self, mul_zero]
  let s := -w * (a 1-a 0)*(a 2-a 0)*(a 3-a 0) * (∏ j, (b j-a 0)) / D^3
  let x : Fin 6 → ℂ := ![s, f (a 3), f (b 0), f (b 1), f (b 2), f (b 3)]
  have hcol (j : Fin 4) : letter x j = f (b j) := by fin_cases j <;> rfl
  have hx0 : x 0 = s := rfl
  have hx1 : x 1 = f (a 3) := rfl
  refine ⟨x, ?_, ?_, ?_⟩
  · constructor
    · rw [hx0]
      have hB : (∏ j, (b j-a 0)) ≠ 0 := by
        rw [Fin.prod_univ_four]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hb0 0) (hb0 1)) (hb0 2)) (hb0 3)
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hw) h10) h20) h30) hB)
        (pow_ne_zero _ hD)
    · refine ⟨?_,?_,?_,?_⟩
      · intro h
        have hh := hInj (a 3) (a 1) h30 h10 (h.trans hf1.symm)
        exact (by decide : (3 : Fin 4) ≠ 1) (ha hh)
      · intro h
        have hh := hInj (a 3) (a 2) h30 h20 (h.trans hf2.symm)
        exact (by decide : (3 : Fin 4) ≠ 2) (ha hh)
      · intro i j h
        rw [hcol,hcol] at h
        exact hb (hInj (b i) (b j) (hb0 i) (hb0 j) h)
      · intro i
        rw [hcol,hx1]
        exact ⟨fun h => hab 1 i (hInj (a 1) (b i) h10 (hb0 i) (hf1.trans h.symm)),
          fun h => hab 2 i (hInj (a 2) (b i) h20 (hb0 i) (hf2.trans h.symm)),
          fun h => hab 3 i (hInj (a 3) (b i) h30 (hb0 i) h.symm)⟩
  · rw [hx1]
    dsimp [f,K]
    field_simp [h21,h30]
  · intro p
    have hProd : (b (p 0)-a 0)*(b (p 1)-a 0)*(b (p 2)-a 0)*(b (p 3)-a 0) = ∏ j, (b j-a 0) := by
      rw [← Equiv.prod_comp p (fun j => b j-a 0), Fin.prod_univ_four]
    change s * (-letter x (p 1)) * (1-letter x (p 2)) * (f (a 3)-letter x (p 3)) = _
    simp only [hcol]
    rw [Fin.prod_univ_four, hf (a 1) (b (p 1)) h10 (hb0 _),
      hf (a 2) (b (p 2)) h20 (hb0 _), hf (a 3) (b (p 3)) h30 (hb0 _), hf1,hf2]
    dsimp [s]
    rw [← hProd]
    field_simp [hD]
    ring
set_option maxHeartbeats 3000000 in
theorem normalize_finite_spectra (a b : Fin 4 → ℂ) (w : ℂ) (hw : w ≠ 0)
    (ha : 𝒞               a) (hb : 𝒞               b)
    (hab : ∀ i j, a i ≠ b j) :
    ∃ x : Fin 6 → ℂ, Distinct x ∧ ∀ p : Perm, product x p = w * ∏ i, (a i - b (p i)) := by
  obtain ⟨x,hx,_,hp⟩ := normalize_finite_spectra_with_fourth_mark a b w hw ha hb hab
  exact ⟨x,hx,hp⟩
set_option maxHeartbeats 3000000 in
theorem realize_chart_spectra (x : Fin 6 → ℂ) :
    ∃ a b : Fin 4 → ℂ, ∀ p : Perm, product x p = ∏ i, (a i - b (p i)) := by
  classical
  let forbid := (𝒝.image        (letter x)) ∪ ({0,1,x 1} : Finset ℂ)
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset forbid
  have hbt (j : Fin 4) : letter x j-t ≠ 0 := by
    intro h
    apply ht
    exact 𝔴                  _ (𝒩.mpr             ⟨j,𝒡            _,sub_eq_zero.mp h⟩)
  have h0t : 0-t ≠ 0 := by
    intro h
    apply ht
    have hh : t = 0 := (sub_eq_zero.mp h).symm
    simp [forbid,hh]
  have h1t : 1-t ≠ 0 := by
    intro h
    apply ht
    have hh : t = 1 := (sub_eq_zero.mp h).symm
    simp [forbid,hh]
  have hxt : x 1-t ≠ 0 := by
    intro h
    apply ht
    have hh : t = x 1 := (sub_eq_zero.mp h).symm
    simp [forbid,hh]
  let m : ℂ := (0-t)*(1-t)*(x 1-t)*(∏ j, (letter x j-t))
  have hm : m ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h0t h1t) hxt)
    (𝒽.mpr                    (fun j _ => hbt j))
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (x 0*m) (show 0 < (4 : ℕ) by decide)
  let a : Fin 4 → ℂ := ![0,d/(0-t),d/(1-t),d/(x 1-t)]
  let b : Fin 4 → ℂ := fun j => d/(letter x j-t)
  have hf (u v : ℂ) (hu : u-t ≠ 0) (hv : v-t ≠ 0) :
      d/(u-t)-d/(v-t) = -d*(u-v)/((u-t)*(v-t)) := by
    field_simp [hu,hv]
    ring
  refine ⟨a,b,?_⟩
  intro p
  have ha0 : a 0 = 0 := rfl
  have ha1 : a 1 = d/(0-t) := rfl
  have ha2 : a 2 = d/(1-t) := rfl
  have ha3 : a 3 = d/(x 1-t) := rfl
  have hProd : (letter x (p 0)-t)*(letter x (p 1)-t)*(letter x (p 2)-t)*(letter x (p 3)-t) = ∏ j, (letter x j-t) := by
    rw [← Equiv.prod_comp p (fun j => letter x j-t), Fin.prod_univ_four]
  have hDen : (0-t)*(1-t)*(x 1-t)*((letter x (p 0)-t)*(letter x (p 1)-t)*
      (letter x (p 2)-t)*(letter x (p 3)-t)) = m := by rw [hProd]
  rw [Fin.prod_univ_four,ha0,ha1,ha2,ha3]
  dsimp [b]
  rw [hf _ _ h0t (hbt _), hf _ _ h1t (hbt _), hf _ _ hxt (hbt _)]
  change x 0 * (-letter x (p 1)) * (1-letter x (p 2)) * (x 1-letter x (p 3)) = _
  calc
    _ = d^4 * (-letter x (p 1)) * (1-letter x (p 2)) * (x 1-letter x (p 3)) / m := by
      rw [hd]
      field_simp [hm]
    _ = _ := by
      rw [← hDen]
      field_simp [h0t,h1t,hxt,hbt]
      ring
end
end DeterminantalSpectralChart
end

section
namespace DeterminantalSeven
open Filter Set DeterminantalContacts DeterminantalTerminal DeterminantalMatching
open scoped Topology BigOperators
private theorem continuous_project (p : Label) : Continuous (fun y : Fin 14 → ℂ => project y p) := by
  fin_cases p <;> simp [project] <;> fun_prop
private theorem continuous_lift : Continuous (fun F : Label → ℂ => lift F) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [lift] <;> fun_prop
private theorem project_smul (a : ℂ) (x : Fin 14 → ℂ) (p : Label) :
    project (a • x) p = a * project x p := by
  fin_cases p <;> simp [project, Pi.smul_apply, smul_eq_mul] <;> ring
private theorem lift_smul (a : ℂ) (x : Label → ℂ) : lift (a • x) = a • lift x := by
  funext i
  fin_cases i <;> simp [lift, Pi.smul_apply, smul_eq_mul] <;> ring
private theorem lift_sub_const (x : Label → ℂ) (a : ℂ) :
    lift (fun p => x p - a) + a • constantDirection = lift x := by
  funext i
  fin_cases i <;> simp [lift, constantDirection, Pi.add_apply, smul_eq_mul] <;> ring
abbrev chartMatching (x : Fin 6 → ℂ) (p : Label) : ℂ :=
  DeterminantalSpectralChart.product x (asPerm p)
theorem classify_matching_gap_limit (x : ℂ → Fin 6 → ℂ) (s : Label) (m : ℕ) (d : Label → ℂ)
    (hm : MeromorphicAt (fun z => chartMatching (x z) s) 0)
    (hmarks : ∀ i, MeromorphicAt (fun z => DeterminantalSpectralChart.finiteMarks (x z) i) 0)
    (hpair : ∀ i j : DeterminantalSpectralChart.Mark, i ≠ j →
      meromorphicOrderAt (fun z => DeterminantalSpectralChart.finiteMarks (x z) i -
        DeterminantalSpectralChart.finiteMarks (x z) j) 0 ≠ ⊤)
    (hd : ∀ p : Label, Tendsto (fun z => z ^ m * (chartMatching (x z) s - chartMatching (x z) p))
      (𝓝[≠] (0 : ℂ)) (𝓝 (d p))) :
    (∃ a b : Point → ℂ, ∀ p, d p = matchingProduct a b s - matchingProduct a b p) ∨
    (∃ y : Fin 14 → ℂ, constantHessian y = 0 ∧ ∀ p, d p = project y s - project y p) := by
  classical
  let H (z : ℂ) (p : Label) := chartMatching (x z) p
  let A (z : ℂ) := H z s
  let V (z : ℂ) (p : Label) := H z p - A z
  let Y (z : ℂ) := lift (V z)
  have hmatch (z : ℂ) : ∃ a b : Point → ℂ, H z = matchingProduct a b := by
    obtain ⟨a, b, h⟩ := DeterminantalSpectralChart.realize_chart_spectra (x z)
    exact ⟨a, fun i => -b i, funext fun p => by
      simpa only [H, chartMatching, matchingProduct, sub_eq_add_neg] using h (asPerm p)⟩
  have hY (z : ℂ) : Y z + A z • constantDirection = lift (H z) := lift_sub_const _ _
  have hgrad (z : ℂ) : grad (Y z + A z • constantDirection) = 0 := by
    rw [hY]
    obtain ⟨a, b, he⟩ := hmatch z
    rw [he, ← project_matchingCoordinates, lift_project]
    exact grad_matchingCoordinates _
  have hproj (z : ℂ) (p : Label) : project (Y z) p = V z p := by
    obtain ⟨a, b, he⟩ := hmatch z
    have hP : project (lift (H z)) p = H z p := by
      rw [he, ← project_matchingCoordinates, lift_project]
    have hPy := congrArg (fun y : Fin 14 → ℂ => project y p) (hY z)
    have hAdd : project (Y z + A z • constantDirection) p = project (Y z) p + A z := by
      fin_cases p <;> simp [project, constantDirection, Pi.add_apply, smul_eq_mul] <;> ring
    rw [hAdd, hP] at hPy
    change _ = H z p - A z
    exact eq_sub_of_add_eq hPy
  have hV (p : Label) : Tendsto (fun z => z ^ m * V z p) (𝓝[≠] (0 : ℂ)) (𝓝 (-d p)) := by
    simpa only [V, A, H, mul_sub, neg_sub] using (hd p).neg
  obtain ⟨M, Bs, hB, heB, hdB⟩ := exists_common_laurent_order (fun _ : Unit => A) (fun _ => hm)
  let B := Bs ()
  have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ^ M * A z = B z := heB ()
  have hBcont : ContinuousAt B 0 := (hB ()).continuousAt
  have hs : d s = 0 := tendsto_nhds_unique (hd s) (by
    simpa only [sub_self, mul_zero] using
      (show Tendsto (fun _ : ℂ => (0 : ℂ)) (𝓝[≠] (0 : ℂ)) (𝓝 0) from tendsto_const_nhds))
  by_cases hM : M ≤ m
  · left
    have hAB : Tendsto (fun z => z ^ m * A z) (𝓝[≠] (0 : ℂ)) (𝓝 ((0 : ℂ) ^ (m-M) * B 0)) := by
      have hcont : ContinuousAt (fun z : ℂ => z ^ (m - M) * B z) 0 :=
        (continuousAt_id.pow _).mul hBcont
      apply (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [he] with z hz
      rw [← hz, ← mul_assoc, ← pow_add, 𝕏               hM]
    let c := (0 : ℂ) ^ (m - M) * B 0
    let e : Label ≃ Equiv.Perm Point := Equiv.ofBijective asPerm asPerm_bijective
    have hLim (p : Label) : Tendsto (fun z => z ^ m * H z p) (𝓝[≠] (0 : ℂ)) (𝓝 (c - d p)) := by
      have h' : Tendsto (fun z => z ^ m * A z + z ^ m * V z p) (𝓝[≠] (0 : ℂ)) (𝓝 (c - d p)) := by
        simpa only [c, sub_eq_add_neg] using hAB.add (hV p)
      apply h'.congr'
      exact 𝒶                        fun z => by dsimp [V]; ring
    have hCLim (p : Equiv.Perm Point) : Tendsto
        (fun z => z ^ m * DeterminantalSpectralChart.product (x z) p) (𝓝[≠] (0 : ℂ))
        (𝓝 (c - d (e.symm p))) := by
      obtain ⟨q, rfl⟩ := e.surjective p
      rw [e.symm_apply_apply]
      change Tendsto (fun z => z ^ m * H z q) (𝓝[≠] (0 : ℂ)) (𝓝 (c - d q))
      exact hLim q
    obtain ⟨a, b, v, hv⟩ := DeterminantalSpectralChart.leading_profile_is_spectral
      x hmarks hpair (fun z => z ^ m) _ hCLim
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq v (by decide : 0 < 4)
    refine ⟨fun i => u * a i, fun i => -(u * b i), ?_⟩
    have hp (p : Label) : c - d p = matchingProduct (fun i => u * a i) (fun i => -(u * b i)) p := by
      have ht := hv (e p)
      rw [e.symm_apply_apply] at ht
      simpa only [e, Equiv.ofBijective_apply, matchingProduct, ← sub_eq_add_neg, ← mul_sub, 𝒲                   , 𝔖             , 𝓷            , 𝓶            , hu] using ht
    intro p
    rw [← hp s, hs, ← hp p]
    ring
  · right
    have hlt : m < M := lt_of_not_ge hM
    have hB0 : B 0 ≠ 0 := by
      rcases hdB with h0 | ⟨i, hi⟩
      · omega
      · cases i
        exact hi
    let a (z : ℂ) := z ^ m
    let b (z : ℂ) := z ^ M / B 0
    let y := lift (fun p => -d p)
    have hy₀ : Tendsto (fun z => a z • V z) (𝓝[≠] (0 : ℂ)) (𝓝 (fun p => -d p)) :=
      tendsto_pi_nhds.mpr fun p => hV p
    have hy : Tendsto (fun z => a z • Y z) (𝓝[≠] (0 : ℂ)) (𝓝 y) := by
      apply (continuous_lift.continuousAt.tendsto.comp hy₀).congr'
      exact 𝒶                        fun z => lift_smul _ _
    have hb : Tendsto (fun z => b z * A z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      have h := (hBcont.div_const (B 0)).tendsto.mono_left
        (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      have h' : Tendsto (fun z => B z / B 0) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
        simpa only [div_self hB0] using h
      apply h'.congr'
      exact he.mono fun z hz => by dsimp [b]; rw [← hz]; ring
    have hba : Tendsto (fun z => b z / a z) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hh : ContinuousAt (fun z : ℂ => z ^ (M - m) / B 0) 0 := by fun_prop
      have ht : Tendsto (fun z : ℂ => z ^ (M - m) / B 0) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        simpa only [zero_pow (show M - m ≠ 0 by omega), zero_div] using
          hh.tendsto.mono_left (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : z ≠ 0 := hz
      dsimp [a, b]
      have eq : M = (M - m) + m := by omega
      conv_rhs => rw [eq, pow_add]
      field_simp [hB0, pow_ne_zero m hz0]
    have ha : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact pow_ne_zero m hz
    refine ⟨y, constantHessian_zero_of_dominant_constant Y A a b y
      (𝒶                        hgrad) hy hb hba ha, ?_⟩
    have hyP (p : Label) : project y p = -d p := by
      have ht : Tendsto (fun z => z ^ m * V z p) (𝓝[≠] (0 : ℂ)) (𝓝 (project y p)) := by
        apply ((continuous_project p).continuousAt.tendsto.comp hy).congr'
        exact 𝒶                        fun z => by
          change project (a z • Y z) p = _
          rw [project_smul, hproj]
      exact tendsto_nhds_unique ht (hV p)
    intro p
    rw [hyP, hyP, hs]
    ring
end DeterminantalSeven
end

section
namespace DeterminantalSeven
open scoped BigOperators
theorem extra_contact_along_direction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (p v : ι → ℝ) (J : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hp : ∀ i, 0 ≤ p i) (hT : ∀ i ∈ T, v i = 0)
    (hv : v ≠ 0) (hV : ∑ i, v i = 0) (hJ : J v ≤ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i, 0 ≤ (p + t • v) i) ∧
      (∃ j ∉ T, (p + t • v) j = 0) ∧
      (∑ i, (p + t • v) i) = ∑ i, p i ∧ J (p + t • v) ≤ J p := by
  classical
  have hneg : ∃ i, v i < 0 := by
    by_contra! h
    apply hv
    funext i
    exact (𝓌                             (fun j _ => h j)).mp hV i (𝒡            _)
  let D : Finset ι := 𝒝.filter        fun i => v i < 0
  have hD : D.Nonempty := by
    obtain ⟨i, hi⟩ := hneg
    exact ⟨i, by simpa [D] using hi⟩
  let ratio : ι → ℝ := fun i => p i / (-v i)
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image D ratio hD
  have hjv : v j < 0 := by simpa [D] using hj
  let t := ratio j
  have ht : 0 ≤ t := div_nonneg (hp j) (neg_pos.mpr hjv).le
  refine ⟨t, ht, ?_, ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ p i + t * v i
    by_cases hi : v i < 0
    · have hmi : i ∈ D := by simpa [D] using hi
      have h := (le_div_iff₀ (neg_pos.mpr hi)).mp (hmin i hmi)
      linarith
    · exact add_nonneg (hp i) (mul_nonneg ht (le_of_not_gt hi))
  · have hjT : j ∉ T := fun h => (ne_of_lt hjv) (hT j h)
    refine ⟨j, hjT, ?_⟩
    change p j + t * v j = 0
    dsimp [t, ratio]
    field_simp [ne_of_lt hjv]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, 𝒬                  ,
      ← 𝒧          , hV, mul_zero, add_zero]
  · rw [map_add, map_smul, smul_eq_mul]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht hJ]
theorem positive_leading_of_extra_contacts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (D : ℂ →ₗ[ℝ] (ι → ℝ)) (hD : 𝒞               D)
    (J : (ι → ℝ) →ₗ[ℝ] ℝ) (hT : ∀ z i, i ∈ T → D z i = 0)
    (hbound : ∀ z, (∀ i, 0 ≤ D z i) → 0 < (∑ i, D z i) →
      (∃ i ∉ T, D z i = 0) → 0 < J (D z))
    (z : ℂ) (hp : ∀ i, 0 ≤ D z i) (hz : z ≠ 0) :
    0 < J (D z) := by
  classical
  let p := D z
  have hpSum : 0 < ∑ i, p i := by
    have h0 : 0 ≤ ∑ i, p i := 𝓂              (fun i _ => hp i)
    by_contra! h
    have heq : (∑ i, p i) = 0 := le_antisymm h h0
    have hp0 : p = 0 := by
      funext i
      exact (𝓌                             (fun j _ => hp j)).mp heq i (𝒡            _)
    apply hz
    apply hD
    simpa using hp0
  let y := 𝓙      * z
  let c : ℝ := (∑ i, D y i) / (∑ i, p i)
  let v := y - c • z
  have hv : v ≠ 0 := by
    intro h
    have hy : 𝓙      * z = (c : ℂ) * z := by
      simpa only [v, y, 𝒾             ] using sub_eq_zero.mp h
    have hI : 𝓙      = (c : ℂ) := mul_right_cancel₀ hz hy
    have := congrArg 𝔋       hI
    norm_num at this
  have hsum : ∑ i, D v i = 0 := by
    simp only [v, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, 𝒴                  , ← 𝒧          ]
    change (∑ i, D y i) - ((∑ i, D y i) / (∑ i, p i)) * (∑ i, p i) = 0
    rw [div_mul_cancel₀ _ hpSum.ne', sub_self]
  have bridge (u : ℂ) (hu : u ≠ 0) (hs : ∑ i, D u i = 0) (hj : J (D u) ≤ 0) : 0 < J p := by
    have hu' : D u ≠ 0 := by
      intro hu0
      exact hu (hD (hu0.trans D.map_zero.symm))
    obtain ⟨t, _, ht, hnew, htotal, hle⟩ :=
      extra_contact_along_direction T p (D u) J hp (hT u) hu' hs hj
    have hmap : D (z + t • u) = p + t • D u := by rw [map_add, map_smul]
    apply lt_of_lt_of_le _ hle
    rw [← hmap]
    exact hbound (z + t • u) (by simpa only [hmap] using ht)
      (by simpa only [hmap, htotal] using hpSum)
      (by simpa only [hmap] using hnew)
  by_cases hj : J (D v) ≤ 0
  · exact bridge v hv hsum hj
  · exact bridge (-v) (neg_ne_zero.mpr hv)
      (by simp [𝔭                  , hsum]) (by simpa using (le_of_lt (lt_of_not_ge hj)))
end DeterminantalSeven
end

section
namespace DeterminantalFour
open Matrix NormedSpace
open scoped BigOperators Norms.Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
private noncomputable def entryCLM (i j : n) : Matrix n n ℂ →L[ℝ] ℂ :=
  (show Matrix n n ℂ →ₗ[ℝ] ℂ from
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap
omit [DecidableEq n] in
private lemma hasDerivAt_entry {f : ℝ → Matrix n n ℂ} {D : Matrix n n ℂ}
    (h : HasDerivAt f D 0) (i j : n) : HasDerivAt (fun t => f t i j) (D i j) 0 := by
  exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt 0 h
theorem hasDerivAt_det_of_eq_one {f : ℝ → Matrix n n ℂ} {D : Matrix n n ℂ}
    (h : HasDerivAt f D 0) (h0 : f 0 = 1) : HasDerivAt (fun t => (f t).det) D.trace 0 := by
  classical
  let d (σ : Equiv.Perm n) : ℂ :=
    ∑ i : n, (∏ j ∈ 𝒝.erase        i, f 0 (σ j) j) * D (σ i) i
  have hprod (σ : Equiv.Perm n) : HasDerivAt (fun t => ∏ i, f t (σ i) i) (d σ) 0 := by
    simpa only [d, smul_eq_mul] using
      HasDerivAt.fun_finsetProd (u := (𝒝        : Finset n)) (fun i _ => hasDerivAt_entry h (σ i) i)
  let c (σ : Equiv.Perm n) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hsum : HasDerivAt (fun t => ∑ σ, c σ * ∏ i, f t (σ i) i) (∑ σ, c σ * d σ) 0 :=
    HasDerivAt.fun_sum (fun σ _ => (hprod σ).const_mul (c σ))
  have hvanish (σ : Equiv.Perm n) (hσ : σ ≠ 1) : d σ = 0 := by
    unfold d
    apply 𝓢              
    intro i _
    obtain ⟨j, hj, k, hk, hjk⟩ := Ľ.mp                 (Equiv.Perm.one_lt_card_support_of_ne_one hσ)
    have hex : ∃ l ∈ 𝒝.erase        i, σ l ≠ l := by
      by_cases hji : j = i
      · exact ⟨k, 𝓄.mpr             ⟨hji ▸ hjk.symm, 𝒡            k⟩,
          Equiv.Perm.mem_support.mp hk⟩
      · exact ⟨j, 𝓄.mpr             ⟨hji, 𝒡            j⟩,
          Equiv.Perm.mem_support.mp hj⟩
    obtain ⟨l, hl, hmove⟩ := hex
    have hp : (∏ j ∈ 𝒝.erase        i, f 0 (σ j) j) = 0 := 𝓬                hl (by rw [h0, ē                  hmove])
    rw [hp, zero_mul]
  have hEq : (∑ σ, c σ * d σ) = D.trace := by
    rw [𝔵                 (1 : Equiv.Perm n)]
    · simp [c, d, h0, 𝕣        , Equiv.Perm.one_apply, ĕ              ]
    · intro σ _ hσ
      rw [hvanish σ hσ, mul_zero]
    · simp
  rw [hEq] at hsum
  convert hsum using 1
  funext t
  exact ĥ                _
theorem hasDerivAt_det_of_det_ne_zero {f : ℝ → Matrix n n ℂ} {D : Matrix n n ℂ}
    (h : HasDerivAt f D 0) (hdet : (f 0).det ≠ 0) :
    HasDerivAt (fun t => (f t).det) ((f 0).det * ((f 0)⁻¹ * D).trace) 0 := by
  let C := f 0
  have hC : IsUnit C.det := isUnit_iff_ne_zero.mpr hdet
  have hg := hasDerivAt_det_of_eq_one (h.const_mul C⁻¹) (Ę                     C hC)
  have heq : (fun t => C.det * (C⁻¹ * f t).det) = fun t => (f t).det := by
    funext t
    rw [← 𝓇          , 𝔐                               C (f t) hC]
  simpa only [heq] using hg.const_mul C.det
private lemma hasDerivAt_relative_exp (A B K : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => A + exp (t • K) * B * exp (t • (-K))) (K * B - B * K) 0 := by
  have hplus := hasDerivAt_exp_smul_const K (0 : ℝ)
  have hminus := hasDerivAt_exp_smul_const (-K) (0 : ℝ)
  have h := (((hplus.mul_const B).mul hminus).const_add A)
  simp only [zero_smul, exp_zero, one_mul, mul_one, mul_neg] at h
  rw [sub_eq_add_neg]
  exact h
theorem skew_jacobi_trace_zero_of_unitary_max (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (s : ℝ) (hs : s ≠ 0)
    (hdet : (A + B).det ≠ 0)
    (hmax : ∀ U : unitary (Matrix n n ℂ),
      s * (A + U.val * B * star U.val).det.re ≤ s * (A + B).det.re)
    (K : Matrix n n ℂ) (hK : star K = -K) : (((A + B)⁻¹ * (K * B - B * K)).trace).re = 0 := by
  let F (t : ℝ) := A + exp (t • K) * B * exp (t • (-K))
  have hF0 : F 0 = A + B := by simp [F]
  have hd := hasDerivAt_det_of_det_ne_zero (hasDerivAt_relative_exp A B K)
    (show (F 0).det ≠ 0 by rwa [hF0])
  change HasDerivAt (fun t => (F t).det) ((F 0).det * ((F 0)⁻¹ * (K * B - B * K)).trace) 0 at hd
  rw [hF0] at hd
  have hr := (𝖐.hasFDerivAt.comp_hasDerivAt          0 hd).const_mul s
  have hlim : IsLocalMax (fun t => s * (F t).det.re) 0 := by
    apply 𝒶                       
    intro t
    let X := t • K
    have hstarX : star X = -X := by simp [X, star_smul, hK]
    have hstarExp : star (exp X) = exp (-X) := by rw [star_exp, hstarX]
    have hu : exp X ∈ unitary (Matrix n n ℂ) := by
      rw [Unitary.mem_iff, hstarExp,
        ← 𝔢                      (-X) X (Commute.refl X).neg_left,
        ← 𝔢                      X (-X) (Commute.refl X).neg_right,
        neg_add_cancel, add_neg_cancel, exp_zero, and_self_iff]
    let U : unitary (Matrix n n ℂ) := ⟨exp X, hu⟩
    have hstar : star U.val = exp (t • (-K)) := by simpa [X] using hstarExp
    simpa only [F, hF0, hstar] using hmax U
  have him : (A + B).det.im = 0 := by
    have hconj := congrArg (fun M : Matrix n n ℂ => M.det.im) (hA.add hB).eq
    simp only [det_conjTranspose, 𝒹            , 𝓺           ] at hconj
    linarith
  have hre : (A + B).det.re ≠ 0 := fun he => hdet (𝓡        he him)
  have hderiv : s * (((A + B).det * ((A + B)⁻¹ * (K * B - B * K)).trace).re) = 0 :=
    hr.deriv.symm.trans hlim.deriv_eq_zero
  rw [𝒳          , him, zero_mul, sub_zero] at hderiv
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hderiv).resolve_left hs)).resolve_left hre
end DeterminantalFour
end

section
open Matrix
open scoped ComplexOrder
namespace DeterminantalFour
variable {n : Type*} [Fintype n] [DecidableEq n]
theorem commute_of_skew_jacobi_trace_zero (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hdet : (A + B).det ≠ 0)
    (htrace : ∀ K : Matrix n n ℂ, star K = -K →
      (((A + B)⁻¹ * (K * B - B * K)).trace).re = 0) : Commute A B := by
  let C := A + B
  let D := B * C⁻¹ - C⁻¹ * B
  have hC : C.IsHermitian := hA.add hB
  have hBs : star B = B := hB.eq
  have hCs : star C⁻¹ = C⁻¹ := hC.inv.eq
  have hDs : star D = -D := by
    simp [D, star_sub, star_mul, hBs, hCs, neg_sub]
  have hK : star (star D) = -(star D) := by rw [star_star, hDs, neg_neg]
  have hcycle (K : Matrix n n ℂ) : (C⁻¹ * (K * B - B * K)).trace = (D * K).trace := by
    rw [𝕘          , 𝕈            , č                     , ← 𝒯             B C⁻¹ K, ← 𝒯             C⁻¹ B K,
      ← 𝕈            , ← ď            ]
  have hre : (D * star D).trace.re = 0 := by
    have hh := htrace (star D) hK
    change (C⁻¹ * (star D * B - B * star D)).trace.re = 0 at hh
    rwa [hcycle] at hh
  have him : (D * star D).trace.im = 0 := by
    have hh := ĝ                                        D
    have he := congrArg 𝕣         hh.eq
    rw [trace_conjTranspose, 𝒹            ] at he
    have hi := congrArg 𝔋       he
    simp only [𝓺           ] at hi
    rw [𝒤                        ]
    linarith
  have hzero : D = 0 := Ď.mp                                              (𝓡        hre him)
  have hDC : B * C⁻¹ = C⁻¹ * B := sub_eq_zero.mp hzero
  have hu : IsUnit C.det := isUnit_iff_ne_zero.mpr hdet
  have he := congrArg (fun X : Matrix n n ℂ => C * (X * C)) hDC
  change C * ((B * C⁻¹) * C) = C * ((C⁻¹ * B) * C) at he
  rw [ė                                  C B hu, 𝒯             C⁻¹ B C, 𝔐                               C (B * C) hu] at he
  change (A + B) * B = B * (A + B) at he
  rw [add_mul, mul_add] at he
  exact add_right_cancel he
end DeterminantalFour
end

section
open scoped BigOperators
namespace DeterminantalFour
private theorem orientedPair (i j : Fin 4) (h : i ≠ j) :
    ∃ p : Equiv.Perm (Fin 4), p 0 = i ∧ p 1 = j := by
  let p := Equiv.swap (0 : Fin 4) i
  have hi : p 0 = i := Equiv.swap_apply_left _ _
  have hp : p 1 ≠ i := by
    rw [← hi]
    exact fun e => (by decide : (1 : Fin 4) ≠ 0) (p.injective e)
  refine ⟨p.trans (Equiv.swap (p 1) j), ?_, ?_⟩
  · simp [hi, Equiv.swap_apply_of_ne_of_ne hp.symm h]
  · simp
private theorem matching_at (a c : Fin 4 → ℂ) (e f : Equiv.Perm (Fin 4)) :
    (∏ i, (a i - c ((e.symm.trans f) i))) =
      (a (e 0) - c (f 0)) * (a (e 1) - c (f 1)) *
        (a (e 2) - c (f 2)) * (a (e 3) - c (f 3)) := by
  rw [← Equiv.prod_comp e (fun i => a i - c ((e.symm.trans f) i))]
  simp [Fin.prod_univ_four]
theorem mixedCrossRatio_im_eq_zero_of_collinear
    (a c : Fin 4 → ℂ) (ha : 𝒞               a) (hc : 𝒞               c)
    (hac : ∀ i j, a i ≠ c j) {η : ℂ} (hη : η ≠ 0) {M : ℝ}
    (hline : ∀ p : Equiv.Perm (Fin 4), (η * ∏ i, (a i - c (p i))).im = M)
    {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l) :
    (((a i - c k) * (a j - c l)) / ((a i - c l) * (a j - c k))).im = 0 := by
  obtain ⟨e, he0, he1⟩ := orientedPair i j hij
  obtain ⟨f, hf0, hf1⟩ := orientedPair k l hkl
  let s : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let P (p : Equiv.Perm (Fin 4)) : ℂ := ∏ r, (a r - c (p r))
  have hz (p q : Equiv.Perm (Fin 4)) : (η * (P p - P q)).im = 0 := by
    rw [mul_sub, 𝕐          , hline p, hline q, sub_self]
  let x : ℂ := (a i - c k) * (a j - c l)
  let y : ℂ := (a i - c l) * (a j - c k)
  let r : ℂ := (a (e 2) - c (f 2)) * (a (e 3) - c (f 3))
  let u : ℂ := (a (e 2) - c (f 3)) * (a (e 3) - c (f 2))
  have h00 : P (e.symm.trans f) = x * r := by
    simp [P, matching_at, x, r, he0, he1, hf0, hf1, mul_assoc]
  have h10 : P (e.symm.trans (s.trans f)) = y * r := by
    simp [P, matching_at, s, y, r, he0, he1, hf0, hf1, mul_assoc, Equiv.swap_apply_def]
  have h01 : P (e.symm.trans (t.trans f)) = x * u := by
    simp [P, matching_at, t, x, u, he0, he1, hf0, hf1, mul_assoc, Equiv.swap_apply_def]
  have h11 : P (e.symm.trans (s.trans (t.trans f))) = y * u := by
    simp [P, matching_at, s, t, y, u, he0, he1, hf0, hf1, mul_assoc, Equiv.swap_apply_def]
  have hx : (η * (x * (r - u))).im = 0 := by
    rw [mul_sub, ← h00, ← h01]
    exact hz _ _
  have hy : (η * (y * (r - u))).im = 0 := by
    rw [mul_sub, ← h10, ← h11]
    exact hz _ _
  have hy0 : y ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (hac _ _)) (sub_ne_zero.mpr (hac _ _))
  have hru : r - u ≠ 0 := by
    have h : r - u = (a (e 2) - a (e 3)) * (c (f 2) - c (f 3)) := by
      dsimp [r, u]
      ring
    rw [h]
    exact mul_ne_zero
      (sub_ne_zero.mpr (fun h => (by decide : (2 : Fin 4) ≠ 3) (e.injective (ha h))))
      (sub_ne_zero.mpr (fun h => (by decide : (2 : Fin 4) ≠ 3) (f.injective (hc h))))
  change (x / y).im = 0
  have heq : x / y = (η * (x * (r - u))) / (η * (y * (r - u))) := by
    field_simp
  rw [heq, 𝕔          , hx, hy]
  simp
theorem exists_real_projective_chart_of_mixedCrossRatios
    (a c : Fin 4 → ℂ) (ha : 𝒞               a) (hc : 𝒞               c)
    (hac : ∀ i j, a i ≠ c j)
    (hcross : ∀ {i j k l : Fin 4}, i ≠ j → k ≠ l →
      (((a i - c k) * (a j - c l)) / ((a i - c l) * (a j - c k))).im = 0) :
    ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
      (∀ i, γ * a i + δ ≠ 0) ∧ (∀ j, γ * c j + δ ≠ 0) ∧
      (∀ i, ((α * a i + β) / (γ * a i + δ)).im = 0) ∧
      (∀ j, ((α * c j + β) / (γ * c j + δ)).im = 0) := by
  let k := (c 0 - a 0) / (c 0 - a 1)
  let T (z : ℂ) := k * (z - a 1) / (z - a 0)
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have hca (j i : Fin 4) : c j - a i ≠ 0 := sub_ne_zero.mpr (hac i j).symm
  have hac' (i j : Fin 4) : a i - c j ≠ 0 := sub_ne_zero.mpr (hac i j)
  have hk : k ≠ 0 := div_ne_zero (hca _ _) (hca _ _)
  have hT0 : T (c 0) = 1 := by
    dsimp [T, k]
    field_simp [hca]
  have hTc (j : Fin 4) : (T (c j)).im = 0 := by
    by_cases hj : j = 0
    · simp [hj, hT0]
    have he : T (c j) =
        ((a 0 - c 0) * (a 1 - c j)) / ((a 0 - c j) * (a 1 - c 0)) := by
      dsimp [T, k]
      field_simp [hca, hac']; ring
    rw [he]
    exact hcross h01 (fun e => hj e.symm)
  have hTa (i : Fin 4) : (T (a i)).im = 0 := by
    by_cases hi : i = 0
    · simp [hi, T]
    let q := ((a 0 - c 0) * (a i - c 1)) / ((a 0 - c 1) * (a i - c 0))
    have hqi : q.im = 0 := hcross (fun e => hi e.symm) h01
    have hai : a i - a 0 ≠ 0 := sub_ne_zero.mpr (fun e => hi (ha e))
    have he : T (a i) - T (c 1) = q * (T (a i) - T (c 0)) := by
      dsimp [T, q, k]
      field_simp [hca, hac', hai]; ring
    have hq : q ≠ 1 := by
      intro h
      have hh := (div_eq_iff (mul_ne_zero (hac' 0 1) (hac' i 0))).mp h
      have hzero : (a 0 - a i) * (c 0 - c 1) = 0 := by
        linear_combination hh
      exact (mul_ne_zero (sub_ne_zero.mpr (fun e => hi (ha e).symm))
        (sub_ne_zero.mpr (fun e => h01 (hc e)))) hzero
    have hqre : q.re ≠ 1 := by
      intro h
      exact hq (𝓡        (by simpa using h) (by simpa using hqi))
    have hh : (T (a i)).im = q.re * (T (a i)).im := by
      simpa only [𝕐          , 𝖛          , hTc, hqi, zero_mul, mul_zero,
        add_zero, sub_zero] using congrArg 𝔋       he
    have hz : (1 - q.re) * (T (a i)).im = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]
      exact hh
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hqre.symm)
  let F : Finset ℝ := (𝒝.image        fun i => (T (a i)).re) ∪
    (𝒝.image        fun j => (T (c j)).re)
  obtain ⟨ρ, hρ⟩ := Infinite.exists_notMem_finset F
  have hρa (i : Fin 4) : (T (a i)).re ≠ ρ := by
    intro h
    exact hρ (𝔴                  _ (𝒩.mpr             ⟨i, 𝒡            _, h⟩))
  have hρc (j : Fin 4) : (T (c j)).re ≠ ρ := by
    intro h
    exact hρ (Ł                     _ (𝒩.mpr             ⟨j, 𝒡            _, h⟩))
  let γ := k - (ρ : ℂ)
  let δ := (ρ : ℂ) * a 0 - k * a 1
  have hdet : γ * a 0 + δ = k * (a 0 - a 1) := by
    dsimp [γ, δ]
    ring
  have hdet_ne : γ * a 0 + δ ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero hk (sub_ne_zero.mpr (fun h => h01 (ha h)))
  have hchart (z : ℂ) (him : (T z).im = 0) (hρz : (T z).re ≠ ρ) :
      γ * z + δ ≠ 0 ∧ (((1 : ℂ) * z + -a 0) / (γ * z + δ)).im = 0 := by
    by_cases hz : z = a 0
    · simpa [hz] using hdet_ne
    have hza : z - a 0 ≠ 0 := sub_ne_zero.mpr hz
    have hd : T z - (ρ : ℂ) ≠ 0 := by
      intro h
      apply hρz
      simpa using congrArg 𝔊       (sub_eq_zero.mp h)
    have he : γ * z + δ = (z - a 0) * (T z - (ρ : ℂ)) := by
      dsimp [γ, δ, T]
      field_simp [hza]; ring
    refine ⟨he ▸ mul_ne_zero hza hd, ?_⟩
    rw [he, one_mul, ← sub_eq_add_neg]
    have heq : (z - a 0) / ((z - a 0) * (T z - (ρ : ℂ))) = 1 / (T z - (ρ : ℂ)) := by
      field_simp
    rw [heq, 𝕔          ]
    simp [him]
  refine ⟨1, -a 0, γ, δ, ?_, fun i => (hchart _ (hTa i) (hρa i)).1,
    fun j => (hchart _ (hTc j) (hρc j)).1, fun i => (hchart _ (hTa i) (hρa i)).2,
    fun j => (hchart _ (hTc j) (hρc j)).2⟩
  simpa [mul_comm, add_comm, sub_eq_add_neg] using hdet_ne
theorem phase_for_collinear_values {ι : Type*} (z : ι → ℂ) (s : ι) (η : ℂ)
    (hη : η ≠ 0) (h : ∀ i, (η * (z i - z s)).re = 0) :
    ∃ ν : ℂ, ν ≠ 0 ∧ ∃ M : ℝ, ∀ i, (ν * z i).im = M := by
  refine ⟨𝓙      * η, mul_ne_zero Ć                hη, (η * z s).re, ?_⟩
  intro i
  have hi := h i
  rw [mul_sub, 𝒻          ] at hi
  rw [mul_assoc, ć              ]
  exact sub_eq_zero.mp hi
end DeterminantalFour
end

section
open scoped BigOperators
namespace DeterminantalFour
private theorem image_mass_nonneg {n : Type} [Fintype n] [DecidableEq n]
    (w : Equiv.Perm n → ℝ)
    (hw : ∀ I J : Finset n, 0 ≤ ∑ σ : Equiv.Perm n,
      w σ * (if ∀ i ∈ I, σ i ∈ J then (1 : ℝ) else 0))
    (I J : Finset n) :
    0 ≤ ∑ σ : Equiv.Perm n, if I.image σ = J then w σ else 0 := by
  classical
  by_cases hcard : I.card = J.card
  · refine (hw I J).trans_eq ?_
    refine 𝒣             rfl ?_
    intro σ _
    have himage : (∀ i ∈ I, σ i ∈ J) ↔ I.image σ = J := by
      constructor
      · intro h
        apply 𝓒                          
        · intro x hx
          obtain ⟨i, hi, rfl⟩ := 𝒩.mp             hx
          exact h i hi
        · rw [𝒱                           I σ.injective, hcard]
      · intro h i hi
        rw [← h]
        exact 𝓑                    σ hi
    simp [himage, mul_ite]
  · have hne (σ : Equiv.Perm n) : I.image σ ≠ J := by
      intro h
      apply hcard
      rw [← h, 𝒱                           I σ.injective]
    simp [hne]
open Matrix
open scoped ComplexConjugate
private theorem mask_transpose {n : Type} [Fintype n] [DecidableEq n]
    (S : Finset n) (A : Matrix n n ℂ) :
    𝒿       (fun i => if i ∈ S then A.transpose i else (1 : Matrix n n ℂ) i) = 𝒿       (fun i => if i ∈ S then A i else (1 : Matrix n n ℂ) i) := by
  let P : Matrix n n ℂ := diagonal (fun i => if i ∈ S then 1 else 0)
  have mask (M : Matrix n n ℂ) :
      ((fun i => if i ∈ S then M i else (1 : Matrix n n ℂ) i) : Matrix n n ℂ) =
        (1 : Matrix n n ℂ) + P * (M - (1 : Matrix n n ℂ)) := by
    ext i j
    by_cases hi : i ∈ S <;> simp [P, diagonal_mul, hi]
  have hP : P.transpose = P := diagonal_transpose _
  rw [mask, mask, det_one_add_mul_comm, ← det_transpose (1 + (A.transpose - 1) * P)]
  simp only [transpose_add, transpose_one, transpose_mul, transpose_sub, transpose_transpose, hP]
private theorem signed_expansion_complex {n : Type} [Fintype n] [DecidableEq n]
    (V W : Matrix n n ℂ) (hWV : W * V = 1) (a b : n → ℂ) (S : Finset n) :
    let M : Matrix n n ℂ := fun i => if i ∈ S then (diagonal a + V * diagonal b * W) i else (1 : Matrix n n ℂ) i
    M.det = ∑ σ : Equiv.Perm n, (((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (∏ i, V i (σ i)) * W.det) * ∏ i ∈ S, (a i + b (σ i)) := by
  classical
  intro M
  have entries (i j : n) : (M * V) i j = (if i ∈ S then a i + b j else 1) * V i j := by
    have e : (diagonal a + V * diagonal b * W) * V = diagonal a * V + V * diagonal b := by
      rw [add_mul, 𝒯             (V * diagonal b), hWV, mul_one]
    by_cases hi : i ∈ S
    · calc
        (M * V) i j = ((diagonal a + V * diagonal b * W) * V) i j := by rw [𝒰            , 𝒰            ]; simp only [M, hi, if_true]
        _ = _ := by rw [e]; simp [hi, 𝓜               , 𝓃               ]; ring
    · calc
        (M * V) i j = ((1 : Matrix n n ℂ) * V) i j := by rw [𝒰            , 𝒰            ]; simp only [M, hi, if_false]
        _ = _ := by simp [hi]
  have hv := congrArg 𝒿       hWV
  simp only [det_mul, det_one] at hv
  calc
    M.det = (M * V).transpose.det * W.det := by rw [det_transpose, det_mul]; linear_combination -M.det * hv
    _ = _ := by
      rw [det_apply', 𝓈          ]
      apply 𝒣             rfl
      intro σ _
      simp only [transpose_apply, entries, 𝒲                   ]
      rw [𝔉               ]
      simp
      ring
private theorem signed_compression {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) :
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    (∑ σ, w σ) = 1 ∧
      ∀ (a b : n → ℂ) (S : Finset n),
      let M : Matrix n n ℂ := fun i =>
        if i ∈ S then (diagonal a + U.val * diagonal b * star U.val) i else (1 : Matrix n n ℂ) i
      M.det = ∑ σ, w σ • (∏ i ∈ S, (a i + b (σ i))) := by
  classical
  let V := U.val
  let W := star U.val
  let h (σ : Equiv.Perm n) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, V i (σ i)) * W.det
  have hWV : W * V = 1 := Unitary.coe_star_mul_self U
  have hs : ∑ σ, h σ = 1 := by
    have e := signed_expansion_complex V W hWV (fun _ => 0) (fun _ => 0) ∅
    simpa [h] using e.symm
  change (∑ σ, (h σ).re) = 1 ∧ _
  constructor
  · simpa only [𝓎          , 𝔁          ] using congrArg 𝔊       hs
  intro a b S M
  let Z (σ : Equiv.Perm n) := ∏ i ∈ S, (a i + b (σ i))
  change M.det = ∑ σ, (h σ).re • Z σ
  have e : M.det = ∑ σ, h σ * Z σ := signed_expansion_complex V W hWV a b S
  have et := signed_expansion_complex W.transpose V.transpose
    (show V.transpose * W.transpose = 1 by rw [← transpose_mul, hWV, transpose_one]) a b S
  have ht : diagonal a + W.transpose * diagonal b * V.transpose =
      (diagonal a + V * diagonal b * W).transpose := by
    simp only [transpose_add, transpose_mul, diagonal_transpose, 𝒯            ]
  dsimp only at et
  rw [ht, mask_transpose] at et
  have hw (σ : Equiv.Perm n) :
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, W.transpose i (σ i)) * V.transpose.det = conj (h σ) := by
    simp only [h, V, W, 𝒤                        , transpose_apply, conjTranspose_apply,
      det_transpose, det_conjTranspose, map_mul, map_prod, map_intCast, 𝒹            , 𝔓             ]
  change M.det = ∑ σ : Equiv.Perm n, _ * Z σ at et
  simp_rw [hw] at et
  apply (mul_right_inj' (show (2 : ℂ) ≠ 0 by norm_num)).mp
  calc
    2 * M.det = (∑ σ, h σ * Z σ) + (∑ σ, conj (h σ) * Z σ) := by rw [← e, ← et]; ring
    _ = _ := by
      rw [← 𝒬                  , 𝒧          ]
      apply 𝒣             rfl
      intro σ _
      rw [← add_mul, 𝔙            ]
      simp [𝒾             , Z, mul_assoc]
open scoped ComplexOrder NNReal
private theorem compression_nonneg {n : Type} [Fintype n] [DecidableEq n]
    (S : Finset n) (A : Matrix n n ℂ) (ha : A.PosSemidef) :
    0 ≤ 𝒿       (fun i => if i ∈ S then A i else (1 : Matrix n n ℂ) i) := by
  let P : Matrix n n ℂ := diagonal (fun i => if i ∈ S then 1 else 0)
  let Q : Matrix n n ℂ := diagonal (fun i => if i ∈ S then 0 else 1)
  have hPP : P * P = P := by
    ext i j
    by_cases he : i = j
    · subst j; by_cases hi : i ∈ S <;> simp [P, hi]
    · simp [P, he]
  have hQ : Q.PosSemidef := posSemidef_diagonal_iff.mpr (fun i => by split <;> simp)
  have hPstar : P.conjTranspose = P := by
    ext i j
    by_cases he : i = j
    · subst j; by_cases hi : i ∈ S <;> simp [P, hi]
    · simp [P, conjTranspose_apply, he, Ne.symm he]
  have hQP : (1 : Matrix n n ℂ) - P = Q := by
    ext i j
    by_cases he : i = j
    · subst j; by_cases hi : i ∈ S <;> simp [P, Q, hi]
    · simp [P, Q, one_apply, he]
  have m : ((fun i => if i ∈ S then A i else (1 : Matrix n n ℂ) i) : Matrix n n ℂ) =
      (1 : Matrix n n ℂ) + P * (A - (1 : Matrix n n ℂ)) := by
    ext i j
    by_cases hi : i ∈ S <;> simp [P, diagonal_mul, hi]
  rw [m]
  have hswap : det (1 + P * (A - 1)) = det (1 + P * (A - 1) * P) := by
    rw [det_one_add_mul_comm (P * (A - 1)) P, ← 𝒯             P P, hPP]
  have he : 1 + P * (A - 1) * P = Q + P * A * P := by
    rw [mul_sub, sub_mul, mul_one, hPP, ← hQP]
    abel
  rw [hswap, he]
  simpa only [hPstar] using (hQ.add (ha.conjTranspose_mul_mul_same P)).det_nonneg
private theorem block_marginals {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (w : Equiv.Perm n → ℝ)
    (hexp : ∀ (a b : n → ℂ) (S : Finset n),
      let M : Matrix n n ℂ := fun i =>
        if i ∈ S then (diagonal a + U.val * diagonal b * star U.val) i else (1 : Matrix n n ℂ) i
      M.det = ∑ σ, w σ • (∏ i ∈ S, (a i + b (σ i)))) (I J : Finset n) :
    0 ≤ ∑ σ : Equiv.Perm n, w σ * (if ∀ i ∈ I, σ i ∈ J then (1 : ℝ) else 0) := by
  classical
  let b (i : n) : ℂ := if i ∈ J then 1 else 0
  have hd : (diagonal b).PosSemidef := posSemidef_diagonal_iff.mpr (fun i => by simp [b]; split <;> simp)
  have h := compression_nonneg I _ (hd.mul_mul_conjTranspose_same U.val)
  have e := hexp (fun _ => 0) b I
  simp only [diagonal_zero, zero_add, 𝒤                        ] at e
  rw [e] at h
  have r := (𝔿.mp               h).1
  simp only [b, 𝔘             , 𝓎          , 𝒾             ] at r
  convert r using 1
  apply 𝒣             rfl
  intro σ _
  split <;> simp_all
private theorem weighted_sum_of_fibers {ι κ E : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [AddCommMonoid E] [Module ℝ E] (p : ι → κ) (w : ι → ℝ) (v : κ → E) :
    (∑ i, w i • v (p i)) = ∑ j, (∑ i, if p i = j then w i else 0) • v j := by
  simp_rw [Ĭ             ]
  rw [𝓊           ]
  refine 𝒣             rfl (fun _ _ => ?_)
  simp [ite_smul]
private theorem hull_of_positive_fibers {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → κ) (w : ι → ℝ) (v : κ → ℂ) (hw₁ : (∑ i, w i) = 1)
    (hnonneg : ∀ j, 0 ≤ ∑ i, if p i = j then w i else 0) :
    (∑ i, w i • v (p i)) ∈ convexHull ℝ (𝒪      (fun i => v (p i))) := by
  classical
  let S := 𝒝.image        p
  let m (j : κ) := ∑ i, if p i = j then w i else 0
  have hmzero (j : κ) (hj : j ∉ S) : m j = 0 := by
    have hp (i : ι) : p i ≠ j := fun he => hj (𝒩.mpr             ⟨i, 𝒡            _, he⟩)
    simp [m, hp]
  have hs : (∑ j ∈ S, m j) = ∑ j, m j := 𝕄              (𝓰               S) (fun j _ hj => hmzero j hj)
  have ht : (∑ j, m j) = 1 := by
    have he := weighted_sum_of_fibers p w (fun _ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at he
    exact he.symm.trans hw₁
  rw [weighted_sum_of_fibers]
  change (∑ j, m j • v j) ∈ convexHull ℝ _
  have hsum : (∑ j ∈ S, m j • v j) = ∑ j, m j • v j := 𝕄              (𝓰               S) (fun j _ hj => by rw [hmzero j hj, zero_smul])
  rw [← hsum]
  refine (convex_convexHull ℝ _).sum_mem (fun j _ => hnonneg j) (hs.trans ht) ?_
  intro j hj
  obtain ⟨i, _, rfl⟩ := 𝒩.mp             hj
  exact subset_convexHull ℝ _ ⟨i, rfl⟩
theorem hull_of_two_b_values {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (a b : n → ℂ) (T : Finset n)
    (α β : ℂ) (hb : ∀ j, b j = α ∨ b j = β) :
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    (∑ σ, w σ • (∏ i ∈ T, (a i + b (σ i)))) ∈ convexHull ℝ
      (𝒪      fun (σ : Equiv.Perm n) => ∏ i ∈ T, (a i + b (σ i))) := by
  classical
  intro w
  obtain ⟨hw₁, hdet⟩ := signed_compression U
  change (∑ σ, w σ) = 1 at hw₁
  let J := 𝒝.filter        (fun j => b j = β)
  let P (σ : Equiv.Perm n) := J.image σ.symm
  let Q (I : Finset n) := ∏ i ∈ T, (a i + if i ∈ I then β else α)
  have hmem (σ : Equiv.Perm n) (i : n) : i ∈ P σ ↔ b (σ i) = β := by
    constructor
    · intro hi
      obtain ⟨j, hj, heq⟩ := 𝒩.mp             hi
      have he : j = σ i := by simpa using congrArg σ heq
      subst j
      exact (𝒦.mp              hj).2
    · intro hi
      exact 𝒩.mpr             ⟨σ i, 𝒦.mpr              ⟨𝒡            _, hi⟩,
        σ.symm_apply_apply i⟩
  have hprod (σ : Equiv.Perm n) : Q (P σ) = ∏ i ∈ T, (a i + b (σ i)) := by
    apply 𝔗              rfl
    intro i _
    by_cases h : b (σ i) = β
    · rw [if_pos ((hmem σ i).mpr h), h]
    · rw [if_neg (fun hi => h ((hmem σ i).mp hi)), (hb (σ i)).resolve_right h]
  have hinv (σ : Equiv.Perm n) (I : Finset n) : P σ = I ↔ I.image σ = J := by
    dsimp [P]
    constructor
    · intro h
      rw [← h, 𝓱              ]
      simp [𝓗             ]
    · intro h
      rw [← h, 𝓱              ]
      simp [𝓗             ]
  have hnonneg (I : Finset n) : 0 ≤ ∑ σ : Equiv.Perm n, if P σ = I then w σ else 0 := by
    simpa only [hinv] using image_mass_nonneg w (block_marginals U w hdet) I J
  simpa only [hprod] using hull_of_positive_fibers P w Q hw₁ hnonneg
private theorem det_unitary_conj {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (M : Matrix n n ℂ) :
    (U.val * M * star U.val).det = M.det := by
  have h := congrArg 𝒿       (Unitary.coe_mul_star_self U)
  simp only [𝓇          , 𝔅          ] at h ⊢
  linear_combination M.det * h
private theorem relative_det {n : Type} [Fintype n] [DecidableEq n]
    (a b : n → ℂ) (U V : unitary (Matrix n n ℂ)) :
    (U.val * diagonal a * star U.val + V.val * diagonal b * star V.val).det =
      (diagonal a + (star U * V).val * diagonal b * star (star U * V).val).det := by
  rw [← det_unitary_conj U (diagonal a + _)]
  congr 1
  have hu : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  simp only [Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, mul_add, add_mul, mul_assoc, hu, mul_one]
  rw [← mul_assoc U.val (star U.val), hu, one_mul]
theorem det_hull_of_two_b_values {n : Type} [Fintype n] [DecidableEq n]
    (a b : n → ℂ) (U V : unitary (Matrix n n ℂ))
    (α β : ℂ) (hb : ∀ j, b j = α ∨ b j = β) :
    (U * 𝒢            a * star U + V * 𝒢            b * star V).det ∈
      convexHull ℝ (𝒪      fun (σ : Equiv.Perm n) => ∏ i, (a i + b (σ i))) := by
  classical
  simp only [Unitary.coe_star]
  rw [relative_det]
  let W := star U * V
  obtain ⟨_, hexp⟩ := signed_compression W
  have h := hexp a b 𝒝       
  simp only [𝒡           , if_true] at h
  rw [h]
  exact hull_of_two_b_values W a b 𝒝        α β hb
theorem det_hull_of_two_a_values {n : Type} [Fintype n] [DecidableEq n]
    (a b : n → ℂ) (U V : unitary (Matrix n n ℂ))
    (α β : ℂ) (ha : ∀ i, a i = α ∨ a i = β) :
    (U * 𝒢            a * star U + V * 𝒢            b * star V).det ∈
      convexHull ℝ (𝒪      fun (σ : Equiv.Perm n) => ∏ i, (a i + b (σ i))) := by
  have h := det_hull_of_two_b_values b a V U α β ha
  rw [add_comm] at h
  refine convexHull_mono ?_ h
  rintro _ ⟨σ, rfl⟩
  refine ⟨σ.symm, ?_⟩
  change (∏ i, (a i + b (σ.symm i))) = ∏ i, (b i + a (σ i))
  rw [← Equiv.prod_comp σ (fun i => a i + b (σ.symm i))]
  simp [add_comm]
private theorem reciprocal_product {n : Type} [Fintype n] [DecidableEq n]
    (a b : n → ℂ) (k : n) (ha : ∀ i ≠ k, a i ≠ a k)
    (hb : ∀ j, b j + a k ≠ 0) (σ : Equiv.Perm n) :
    (∏ i, (a i + b (σ i))) =
      ((∏ i ∈ 𝒝.erase        k, (a i - a k)) * (∏ j, (b j + a k))) *
        ∏ i ∈ 𝒝.erase        k, ((a i - a k)⁻¹ + (b (σ i) + a k)⁻¹) := by
  classical
  let C (i : n) := a i - a k
  let D (i : n) := b i + a k
  change (∏ i, (a i + b (σ i))) =
    ((∏ i ∈ 𝒝.erase        k, C i) * (∏ j, D j)) *
      ∏ i ∈ 𝒝.erase        k, ((C i)⁻¹ + (D (σ i))⁻¹)
  have he (i : n) (hi : i ∈ 𝒝.erase        k) :
      a i + b (σ i) = (C i * D (σ i)) * ((C i)⁻¹ + (D (σ i))⁻¹) := by
    have hc : C i ≠ 0 := sub_ne_zero.mpr (ha i (𝓼                   hi))
    have hd : D (σ i) ≠ 0 := hb _
    calc
      a i + b (σ i) = C i + D (σ i) := by unfold C D; ring
      _ = _ := by field_simp; exact add_comm _ _
  rw [← Equiv.prod_comp σ D,
    ← 𝓩                  _ (fun i => D (σ i)) (𝒡            k),
    ← 𝓩                  _ (fun i => a i + b (σ i)) (𝒡            k)]
  have hk : a k + b (σ k) = D (σ k) := add_comm _ _
  rw [hk]
  rw [𝔗              rfl (fun i hi => he i hi)]
  simp only [𝒲                   ]
  ring
private theorem hull_of_family_eq_image {ι : Type} [Fintype ι]
    (v : ι → ℂ) :
    convexHull ℝ (𝒪      v) = 𝒪      (fun t : stdSimplex ℝ ι => ∑ i, (t.val i) • v i) := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] ℂ :=
    ∑ i, (LinearMap.proj (R := ℝ) i).smulRight (v i)
  have happ (t : ι → ℝ) : L t = ∑ i, t i • v i := by
    simp [L, LinearMap.sum_apply]
  have he (i : ι) : L (fun j => if i = j then (1 : ℝ) else 0) = v i := by
    rw [happ]
    simp [ite_smul]
  calc
    convexHull ℝ (𝒪      v) = L '' stdSimplex ℝ ι := by
      rw [← convexHull_basis_eq_stdSimplex ℝ ι, L.image_convexHull, ← 𝔨          ]
      rw [show (L ∘ fun (i : ι) (j : ι) => if i = j then (1 : ℝ) else 0) = v from funext he]
    _ = _ := by
      rw [Set.image_eq_range]
      simp only [happ]
private theorem isClosed_in_finite_hull {X ι : Type} [TopologicalSpace X] [Fintype ι]
    (v : X → ι → ℂ) (contv : ∀ i, Continuous (v · i))
    (y : X → ℂ) (conty : Continuous y) :
    IsClosed {x | y x ∈ convexHull ℝ (𝒪      (v x))} := by
  rw [show {x | y x ∈ convexHull ℝ (𝒪      (v x))} =
      Prod.fst '' {p : X × stdSimplex ℝ ι | y p.1 = ∑ i, (p.2.val i) • v p.1 i} by
    ext x
    simp only [𝕖             , hull_of_family_eq_image, 𝕥         , Set.mem_image]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨(x,t), ht.symm, rfl⟩
    · rintro ⟨⟨z,t⟩, ht, rfl⟩
      exact ⟨t, ht.symm⟩]
  apply isClosedMap_fst_of_compactSpace
  apply isClosed_eq (conty.comp continuous_fst)
  exact continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp continuous_subtype_val).comp continuous_snd).smul
      ((contv i).comp continuous_fst)
private theorem hull_reciprocal_generic {n : Type} [Fintype n] [DecidableEq n]
    (a b : n → ℂ) (w : Equiv.Perm n → ℝ) (k : n)
    (ha : ∀ i ≠ k, a i ≠ a k) (hb : ∀ j, b j + a k ≠ 0)
    (h : ∑ σ, w σ • (∏ i ∈ 𝒝.erase        k,
      ((a i - a k)⁻¹ + (b (σ i) + a k)⁻¹)) ∈ convexHull ℝ
        (𝒪      fun (σ : Equiv.Perm n) =>
          ∏ i ∈ 𝒝.erase        k, ((a i - a k)⁻¹ + (b (σ i) + a k)⁻¹))) :
    (∑ σ, w σ • (∏ i, (a i + b (σ i)))) ∈ convexHull ℝ
      (𝒪      fun (σ : Equiv.Perm n) => ∏ i, (a i + b (σ i))) := by
  let C := ((∏ i ∈ 𝒝.erase        k, (a i - a k)) * (∏ j, (b j + a k)))
  let p (σ : Equiv.Perm n) := ∏ i ∈ 𝒝.erase        k, ((a i - a k)⁻¹ + (b (σ i) + a k)⁻¹)
  let L : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ C
  have hp (σ : Equiv.Perm n) : (∏ i, (a i + b (σ i))) = L (p σ) :=
    reciprocal_product a b k ha hb σ
  simp_rw [hp, ← map_smul, ← map_sum]
  rw [← 𝓗              L p, 𝔨          , ← L.image_convexHull]
  exact ⟨_, h, rfl⟩
private theorem image_finset_compl {n : Type} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (S : Finset n) : Sᶜ.image σ = (S.image σ)ᶜ := by
  simp only [Finset.compl_eq_univ_sdiff]
  rw [Ň                 _ _ σ.injective, Ņ                              σ.surjective]
private theorem one_exception_retained {n : Type} [Fintype n] [DecidableEq n]
    (couple : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1.H1)
    (U : unitary (Matrix n n ℂ)) (a b : n → ℂ) (k r : n) (hkr : k ≠ r) (c : ℂ)
    (hc : ∀ i, i ≠ k → i ≠ r → a i = c) :
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    (∑ σ, w σ • (∏ i ∈ 𝒝.erase        k, (a i + b (σ i)))) ∈ convexHull ℝ
      (𝒪      fun (σ : Equiv.Perm n) => ∏ i ∈ 𝒝.erase        k, (a i + b (σ i))) := by
  classical
  intro w
  let S : Finset n := {k,r}
  let T : Finset n := 𝒝.erase        k
  have hS : S.card ≤ 2 := Finset.card_le_two
  have hr : r ∈ T := by simp [T, Ne.symm hkr]
  have hR : T.erase r = Sᶜ := by
    ext i
    simp [T, S]
    tauto
  obtain ⟨hw, hx⟩ := signed_compression U
  change (∑ σ, w σ) = 1 at hw
  obtain ⟨t, ht₀, ht₁, hm⟩ := couple n w hw (block_marginals U w hx) S hS
  let p (σ : Equiv.Perm n) := ∏ i ∈ T, (a i + b (σ i))
  let q (σ : Equiv.Perm n) := ∏ i ∈ T.erase r, (c + b (σ i))
  let F (J : Finset n) := ∏ j ∈ Jᶜ, (c + b j)
  let L := LinearMap.mulLeft ℝ (a r - c)
  have hF₁ (σ : Equiv.Perm n) : F (({k} : Finset n).image σ) = (c + b (σ r)) * q σ := by
    dsimp only [F, q]
    rw [← image_finset_compl, Finset.compl_singleton, 𝕅              σ.injective.injOn]
    exact (𝓩                  _ _ hr).symm
  have hF₂ (σ : Equiv.Perm n) : F (S.image σ) = q σ := by
    dsimp only [F, q]
    rw [← image_finset_compl, ← hR, 𝕅              σ.injective.injOn]
  have hp (σ : Equiv.Perm n) : p σ = F (({k} : Finset n).image σ) + L (F (S.image σ)) := by
    have hq : (∏ i ∈ T.erase r, (a i + b (σ i))) = q σ := by
      refine 𝔗              rfl (fun i hi => ?_)
      have hik : i ≠ k := 𝓼                   (𝔩                    hi)
      rw [hc i hik (𝓼                   hi)]
    change (∏ i ∈ T, (a i + b (σ i))) = _
    rw [← 𝓩                  _ _ hr, hq, hF₁, hF₂]
    change (a r + b (σ r)) * q σ = (c + b (σ r)) * q σ + (a r - c) * q σ
    ring
  have heq (J : Finset n) (hJ : J ⊆ S) :
      (∑ σ : Equiv.Perm n, w σ • F (J.image σ)) =
        ∑ σ : Equiv.Perm n, t σ • F (J.image σ) := by
    rw [weighted_sum_of_fibers (fun σ : Equiv.Perm n => J.image σ) w F,
      weighted_sum_of_fibers (fun σ : Equiv.Perm n => J.image σ) t F]
    simp_rw [hm J hJ]
  have hsplit (u : Equiv.Perm n → ℝ) :
      (∑ σ, u σ • p σ) =
        (∑ σ : Equiv.Perm n, u σ • F (({k} : Finset n).image σ)) +
          L (∑ σ : Equiv.Perm n, u σ • F (S.image σ)) := by
    simp only [hp, smul_add, 𝒬                  , ← map_smul, ← map_sum]
  change (∑ σ, w σ • p σ) ∈ convexHull ℝ (𝒪      p)
  have hpreserve : (∑ σ, w σ • p σ) = ∑ σ, t σ • p σ := by
    rw [hsplit w, hsplit t, heq {k} (by simp [S]), heq S (by rfl)]
  rw [hpreserve]
  exact (convex_convexHull ℝ _).sum_mem (fun σ _ => ht₀ σ) ht₁
    (fun σ _ => subset_convexHull ℝ _ ⟨σ, rfl⟩)
private theorem full_signed_of_two_exceptions {n : Type} [Fintype n] [DecidableEq n]
    (couple : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1.H1)
    (U : unitary (Matrix n n ℂ)) (a b : n → ℂ) (k r : n) (hkr : k ≠ r) (c : ℂ)
    (hc : ∀ i, i ≠ k → i ≠ r → a i = c)
    (ha : ∀ i, i ≠ k → a i ≠ a k) :
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    (∑ σ, w σ • (∏ i, (a i + b (σ i)))) ∈ convexHull ℝ
      (𝒪      fun (σ : Equiv.Perm n) => ∏ i, (a i + b (σ i))) := by
  classical
  intro w
  let p (z : ℂ) (σ : Equiv.Perm n) := ∏ i, (a i + (b (σ i) + z))
  let y (z : ℂ) := ∑ σ, w σ • p z σ
  let excluded : Set ℂ := (𝒝.image        fun j => -(b j + a k) : Finset ℂ)
  let good : Set ℂ := {z | y z ∈ convexHull ℝ (𝒪      (p z))}
  have hp (σ : Equiv.Perm n) : Continuous (p · σ) := by
    apply continuous_finsetProd
    intro i _
    fun_prop
  have hg : IsClosed good := isClosed_in_finite_hull p hp y <|
    continuous_finsetSum _ fun σ _ => (hp σ).const_smul (w σ)
  have hdense : Dense excludedᶜ := Set.Countable.dense_compl ℝ (ŉ                  _).countable
  have hgood : excludedᶜ ⊆ good := by
    intro z hz
    let B (j : n) := b j + z
    have hb (j : n) : B j + a k ≠ 0 := by
      intro he
      apply hz
      refine 𝒩.mpr             ⟨j, 𝒡            _, ?_⟩
      dsimp [B] at he
      linear_combination -he
    have h := one_exception_retained couple U (fun i => (a i - a k)⁻¹)
      (fun j => (B j + a k)⁻¹) k r hkr ((c - a k)⁻¹)
      (fun i hik hir => by rw [hc i hik hir])
    exact hull_reciprocal_generic a B w k ha hb h
  have h₀ := closure_minimal hgood hg (hdense (0 : ℂ))
  simpa only [good, 𝕖             , y, p, add_zero] using h₀
private theorem det_hull_of_isolated_exception {n : Type} [Fintype n] [DecidableEq n]
    (couple : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1.H1)
    (U V : unitary (Matrix n n ℂ)) (a b : n → ℂ) (k r : n) (hkr : k ≠ r) (c : ℂ)
    (hc : ∀ i, i ≠ k → i ≠ r → a i = c)
    (ha : ∀ i, i ≠ k → a i ≠ a k) :
    (U * 𝒢            a * star U + V * 𝒢            b * star V).det ∈
      convexHull ℝ (𝒪      fun (σ : Equiv.Perm n) => ∏ i, (a i + b (σ i))) := by
  classical
  simp only [Unitary.coe_star]
  rw [relative_det]
  let W := star U * V
  obtain ⟨_, hexp⟩ := signed_compression W
  have h := hexp a b 𝒝       
  simp only [𝒡           , if_true] at h
  rw [h]
  exact full_signed_of_two_exceptions couple W a b k r hkr c hc ha
theorem det_hull_of_constant_except_two_with_coupling {n : Type} [Fintype n] [DecidableEq n]
    (couple : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1.H1)
    (U V : unitary (Matrix n n ℂ)) (a b : n → ℂ) (k r : n) (hkr : k ≠ r) (c : ℂ)
    (hc : ∀ i, i ≠ k → i ≠ r → a i = c) :
    (U * 𝒢            a * star U + V * 𝒢            b * star V).det ∈
      convexHull ℝ (𝒪      fun (σ : Equiv.Perm n) => ∏ i, (a i + b (σ i))) := by
  by_cases hk : a k = c
  · exact det_hull_of_two_a_values a b U V c (a r) (fun i => by
      by_cases hir : i = r
      · exact Or.inr (hir ▸ rfl)
      by_cases hik : i = k
      · exact Or.inl (hik ▸ hk)
      exact Or.inl (hc i hik hir))
  by_cases hr : a r = c
  · exact det_hull_of_two_a_values a b U V c (a k) (fun i => by
      by_cases hik : i = k
      · exact Or.inr (hik ▸ rfl)
      by_cases hir : i = r
      · exact Or.inl (hir ▸ hr)
      exact Or.inl (hc i hik hir))
  by_cases hsame : a r = a k
  · exact det_hull_of_two_a_values a b U V c (a k) (fun i => by
      by_cases hik : i = k
      · exact Or.inr (hik ▸ rfl)
      by_cases hir : i = r
      · exact Or.inr (hir ▸ hsame)
      exact Or.inl (hc i hik hir))
  apply det_hull_of_isolated_exception couple U V a b k r hkr c hc
  intro i hik
  by_cases hir : i = r
  · exact hir ▸ hsame
  rw [hc i hik hir]
  exact Ne.symm hk
namespace RepeatedCoupling
private theorem h1_fiber_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (v : ι → κ) (F : κ → ℝ) (w : ι → ℝ) :
    (∑ i, w i * F (v i)) = ∑ j, (∑ i, if v i = j then w i else 0) * F j := by
  simp_rw [𝓈          ]
  rw [𝓊           ]
  apply 𝒣             rfl
  intro i _
  simp only [ite_mul, zero_mul, İ               , 𝒡           , if_true]
private theorem h1_orientation {n : Type} [Fintype n] [DecidableEq n]
    (w : Equiv.Perm n → ℝ) (h1 : (∑ σ, w σ) = 1) (r s : n) (f : n → ℝ)
    (hm : ∀ J : Finset n,
      0 ≤ ∑ σ : Equiv.Perm n, if ({r,s} : Finset n).image σ = J then w σ else 0) :
    ∃ t : Equiv.Perm n → ℝ, (∀ σ, 0 ≤ t σ) ∧ (∑ σ, t σ) = 1 ∧
      (∀ J : Finset n, (∑ σ : Equiv.Perm n, if ({r,s} : Finset n).image σ = J then t σ else 0) =
          ∑ σ : Equiv.Perm n, if ({r,s} : Finset n).image σ = J then w σ else 0) ∧
      (∑ σ : Equiv.Perm n, t σ * f (σ s)) =
        ∑ σ : Equiv.Perm n, w σ * max (f (σ r)) (f (σ s)) := by
  classical
  let v (σ : Equiv.Perm n) := ({r,s} : Finset n).image σ
  let opt (σ : Equiv.Perm n) := if f (σ r) ≤ f (σ s) then σ else σ * Equiv.swap r s
  have hv_opt (σ : Equiv.Perm n) : v (opt σ) = v σ := by
    by_cases h : f (σ r) ≤ f (σ s)
    · simp [opt, h]
    · simp [opt, h, v, Equiv.Perm.mul_apply, Ļ              ]
  have hf_opt (σ : Equiv.Perm n) : f (opt σ s) = max (f (σ r)) (f (σ s)) := by
    by_cases h : f (σ r) ≤ f (σ s)
    · simp [opt, h]
    · simp [opt, h, Equiv.Perm.mul_apply, max_eq_left (le_of_not_ge h)]
  have hle (σ : Equiv.Perm n) {i : n} (hi : i ∈ v σ) :
      f i ≤ max (f (σ r)) (f (σ s)) := by
    simp only [v, ň                 , 𝓽                  , 𝕆             , 𝔷                ] at hi
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hmax {σ τ : Equiv.Perm n} (heq : v σ = v τ) :
      max (f (σ r)) (f (σ s)) = max (f (τ r)) (f (τ s)) := by
    apply le_antisymm
    · apply max_le
      · exact hle τ (heq ▸ (by simp [v] : σ r ∈ v σ))
      · exact hle τ (heq ▸ (by simp [v] : σ s ∈ v σ))
    · apply max_le
      · exact hle σ (heq.symm ▸ (by simp [v] : τ r ∈ v τ))
      · exact hle σ (heq.symm ▸ (by simp [v] : τ s ∈ v τ))
  let pick (J : Finset n) : Equiv.Perm n :=
    if h : ∃ σ, v σ = J then opt (Classical.choose h) else 1
  have hv_pick {J : Finset n} (h : ∃ σ, v σ = J) : v (pick J) = J := by
    rw [show pick J = opt (Classical.choose h) from dif_pos h, hv_opt]
    exact Classical.choose_spec h
  have hf_pick (σ : Equiv.Perm n) :
      f (pick (v σ) s) = max (f (σ r)) (f (σ s)) := by
    have h : ∃ τ, v τ = v σ := ⟨σ, rfl⟩
    rw [show pick (v σ) = opt (Classical.choose h) from dif_pos h, hf_opt]
    exact hmax (Classical.choose_spec h)
  let m (J : Finset n) := ∑ σ : Equiv.Perm n, if v σ = J then w σ else 0
  have hm_zero {J : Finset n} (h : ¬ ∃ σ, v σ = J) : m J = 0 := by
    simp [m, show ∀ σ, ¬ v σ = J from fun σ hv => h ⟨σ, hv⟩]
  let t (σ : Equiv.Perm n) := ∑ J : Finset n, if pick J = σ then m J else 0
  have hpush (g : Equiv.Perm n → ℝ) :
      (∑ σ, t σ * g σ) = ∑ J : Finset n, m J * g (pick J) := by
    exact (h1_fiber_sum pick g m).symm
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro σ
    exact 𝓂              fun J _ => by
      split
      · exact hm J
      · exact le_rfl
  · have ht := hpush (fun _ => 1)
    have hw := h1_fiber_sum v (fun _ => 1) w
    simp only [mul_one] at ht hw
    exact ht.trans (hw.symm.trans h1)
  · intro J
    change (∑ σ, if v σ = J then t σ else 0) = m J
    have ht := hpush (fun σ => if v σ = J then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at ht
    rw [ht]
    calc
      (∑ K : Finset n, if v (pick K) = J then m K else 0) =
          ∑ K : Finset n, if K = J then m K else 0 := by
        apply 𝒣             rfl
        intro K _
        by_cases h : ∃ σ, v σ = K
        · rw [hv_pick h]
        · simp [hm_zero h]
      _ = m J := by simp
  · rw [hpush]
    have hw := h1_fiber_sum v (fun J => f (pick J s)) w
    simpa only [hf_pick] using hw.symm
private theorem h1_image_mass_nonneg {n : Type} [Fintype n] [DecidableEq n]
    (w : Equiv.Perm n → ℝ)
    (hw : ∀ I J : Finset n, 0 ≤ ∑ σ : Equiv.Perm n,
      w σ * (if ∀ i ∈ I, σ i ∈ J then (1 : ℝ) else 0))
    (I J : Finset n) :
    0 ≤ ∑ σ : Equiv.Perm n, if I.image σ = J then w σ else 0 := by
  classical
  by_cases hcard : I.card = J.card
  · refine (hw I J).trans_eq ?_
    refine 𝒣             rfl ?_
    intro σ _
    have himage : (∀ i ∈ I, σ i ∈ J) ↔ I.image σ = J := by
      constructor
      · intro h
        apply 𝓒                          
        · intro x hx
          obtain ⟨i, hi, rfl⟩ := 𝒩.mp             hx
          exact h i hi
        · rw [𝒱                           I σ.injective, hcard]
      · intro h i hi
        rw [← h]
        exact 𝓑                    σ hi
    simp [himage, mul_ite]
  · have hne (σ : Equiv.Perm n) : I.image σ ≠ J := by
      intro h
      apply hcard
      rw [← h, 𝒱                           I σ.injective]
    simp [hne]
private theorem h1_nonneg_by_fiber {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (w : α → ℝ) (p : α → β) (f : β → ℝ)
    (hw : ∀ j, 0 ≤ ∑ i, if p i = j then w i else 0) (hf : ∀ i, 0 ≤ f (p i)) :
    0 ≤ ∑ i, w i * f (p i) := by
  classical
  rw [h1_fiber_sum p f w]
  refine 𝓂              ?_
  intro j _
  by_cases hex : ∃ i, p i = j
  · obtain ⟨i, rfl⟩ := hex
    exact mul_nonneg (hw (p i)) (hf i)
  · have hne (i : α) : p i ≠ j := fun he => hex ⟨i, he⟩
    simp [hne]
private theorem h1_cut_nonneg {n : Type} [Fintype n] [DecidableEq n]
    (w : Equiv.Perm n → ℝ)
    (hw : ∀ I J : Finset n, 0 ≤ ∑ σ : Equiv.Perm n,
      w σ * (if ∀ i ∈ I, σ i ∈ J then (1 : ℝ) else 0))
    (r s : n) (J : Finset n) :
    0 ≤ ∑ σ : Equiv.Perm n, if σ r ∈ J ∧ σ s ∉ J then w σ else 0 := by
  classical
  have hmem (σ : Equiv.Perm n) (i : n) : i ∈ J.image σ.symm ↔ σ i ∈ J := by
    constructor
    · intro hi
      obtain ⟨j, hj, hji⟩ := 𝒩.mp             hi
      have heq : j = σ i := by simpa using congrArg σ hji
      simpa [← heq] using hj
    · intro hi
      exact 𝒩.mpr             ⟨σ i, hi, σ.symm_apply_apply i⟩
  have hinv (σ : Equiv.Perm n) (I : Finset n) : J.image σ.symm = I ↔ I.image σ = J := by
    constructor
    · intro h
      rw [← h, 𝓱              ]
      simp [𝓗             ]
    · intro h
      rw [← h, 𝓱              ]
      simp [𝓗             ]
  have hpreimage (I : Finset n) :
      0 ≤ ∑ σ : Equiv.Perm n, if J.image σ.symm = I then w σ else 0 := by
    simpa [hinv] using h1_image_mass_nonneg w hw I J
  have hpos := h1_nonneg_by_fiber w (fun σ => J.image σ.symm)
    (fun I => if r ∈ I ∧ s ∉ I then (1 : ℝ) else 0) hpreimage
    (fun σ => by split <;> norm_num)
  simpa [hmem, mul_ite] using hpos
open scoped BigOperators
private lemma h1_pospart_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (w : α → ℝ) (x y : α → β)
    (hcut : ∀ K : Finset β, 0 ≤ ∑ i : α, if x i ∈ K ∧ y i ∉ K then w i else 0)
    (f : β → ℝ) :
    0 ≤ ∑ i : α, w i * max 0 (f (x i) - f (y i)) := by
  classical
  have aux (V : Finset ℝ) : ∀ g : β → ℝ, (∀ b, g b ∈ V) →
      0 ≤ ∑ i : α, w i * max 0 (g (x i) - g (y i)) := by
    refine Finset.eraseInduction (p := fun V => ∀ g : β → ℝ, (∀ b, g b ∈ V) →
      0 ≤ ∑ i : α, w i * max 0 (g (x i) - g (y i))) ?_ V
    intro V ih g hg
    by_cases hV : V.Nonempty
    · let m := V.max' hV
      have hm : m ∈ V := V.max'_mem hV
      by_cases hE : (V.erase m).Nonempty
      · let m' := (V.erase m).max' hE
        have hm' : m' ∈ V.erase m := (V.erase m).max'_mem hE
        have hm'm : m' ≤ m := V.le_max' _ (𝔩                    hm')
        have hle (b : β) (hb : g b ≠ m) : g b ≤ m' :=
          (V.erase m).le_max' _ (𝓄.mpr             ⟨hb, hg b⟩)
        let lower (b : β) : ℝ := if g b = m then m' else g b
        have hlower (b : β) : lower b ∈ V.erase m := by
          by_cases hb : g b = m
          · simpa [lower, hb] using hm'
          · simpa [lower, hb] using 𝓄.mpr             ⟨hb, hg b⟩
        have hind := ih m hm lower hlower
        let K := 𝒝.filter        fun b : β => g b = m
        have term (i : α) :
            max 0 (g (x i) - g (y i)) =
              max 0 (lower (x i) - lower (y i)) +
              (if x i ∈ K ∧ y i ∉ K then m - m' else 0) := by
          by_cases hx : g (x i) = m <;> by_cases hy : g (y i) = m
          · simp [lower, K, hx, hy]
          · have h : g (y i) ≤ m' := hle _ hy
            rw [hx]
            simp [lower, K, hx, hy, max_eq_right (sub_nonneg.mpr h),
              max_eq_right (sub_nonneg.mpr (h.trans hm'm))]
          · have h : g (x i) ≤ m' := hle _ hx
            rw [hy]
            simp [lower, K, hx, hy, max_eq_left (sub_nonpos.mpr h),
              max_eq_left (sub_nonpos.mpr (h.trans hm'm))]
          · simp [lower, K, hx, hy]
        have hsum :
            (∑ i : α, w i * max 0 (g (x i) - g (y i))) =
              (∑ i : α, w i * max 0 (lower (x i) - lower (y i))) +
                (m - m') * ∑ i : α, if x i ∈ K ∧ y i ∉ K then w i else 0 := by
          rw [𝒧          , ← 𝒬                  ]
          apply 𝒣             rfl
          intro i hi
          rw [term i]
          split_ifs <;> ring
        rw [hsum]
        exact add_nonneg hind (mul_nonneg (sub_nonneg.mpr hm'm) (hcut K))
      · have hconst (b : β) : g b = m := by
          by_contra hne
          exact hE ⟨g b, 𝓄.mpr             ⟨hne, hg b⟩⟩
        simp [hconst]
    · have hzero : (∑ i : α, w i * max 0 (g (x i) - g (y i))) = 0 := by
        apply 𝓢              
        intro i hi
        exact (hV ⟨g (x i), hg (x i)⟩).elim
      simp [hzero]
  let V := 𝒝.image        f
  exact aux V f fun b => 𝒩.mpr             ⟨b, 𝒡            _, rfl⟩
private lemma h1_signed_max {n : Type*} [Fintype n] [DecidableEq n]
    (w : Equiv.Perm n → ℝ) (r s : n)
    (hw : ∀ J : Finset n,
      0 ≤ ∑ σ : Equiv.Perm n, if σ r ∈ J ∧ σ s ∉ J then w σ else 0)
    (f : n → ℝ) :
    (∑ σ : Equiv.Perm n, w σ * f (σ s)) ≤
      ∑ σ : Equiv.Perm n, w σ * max (f (σ r)) (f (σ s)) := by
  apply sub_nonneg.mp
  rw [← 𝒴                  ]
  simp only [← mul_sub]
  have hmax (σ : Equiv.Perm n) :
      max (f (σ r)) (f (σ s)) - f (σ s) = max 0 (f (σ r) - f (σ s)) := by
    by_cases h : f (σ r) ≤ f (σ s)
    · rw [max_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_self]
    · have h' : f (σ s) ≤ f (σ r) := le_of_not_ge h
      rw [max_eq_left h', max_eq_right (sub_nonneg.mpr h')]
  simp_rw [hmax]
  exact h1_pospart_nonneg w (fun σ : Equiv.Perm n => σ r)
    (fun σ : Equiv.Perm n => σ s) hw f
private noncomputable def h1_fiber_map {α β : Type*} [Fintype α] [DecidableEq β]
    (p : α → β) : (α → ℝ) →ₗ[ℝ] (β → ℝ) := by
  classical
  exact LinearMap.pi (fun b => ∑ a ∈ 𝒝.filter        (fun a => p a = b), LinearMap.proj a)
private theorem h1_fiber_map_apply {α β : Type*} [Fintype α] [DecidableEq β]
    (p : α → β) (w : α → ℝ) (b : β) :
    h1_fiber_map p w b = ∑ a : α, if p a = b then w a else 0 := by
  classical
  simp [h1_fiber_map, LinearMap.sum_apply, 𝔕             ]
  apply 𝒣             rfl
  intro a _
  split <;> simp
private theorem h1_two_rows {n : Type} [Fintype n] [DecidableEq n]
    (w : Equiv.Perm n → ℝ)
    (hw₁ : (∑ σ, w σ) = 1)
    (hw : ∀ I J : Finset n, 0 ≤ ∑ σ : Equiv.Perm n,
      w σ * (if ∀ i ∈ I, σ i ∈ J then (1 : ℝ) else 0))
    (r s : n) :
    ∃ t : Equiv.Perm n → ℝ,
      (∀ σ, 0 ≤ t σ) ∧ (∑ σ, t σ) = 1 ∧
      (∀ J : Finset n, (∑ σ : Equiv.Perm n, if ({r,s} : Finset n).image σ = J then w σ else 0) =
        ∑ σ : Equiv.Perm n, if ({r,s} : Finset n).image σ = J then t σ else 0) ∧
      (∀ j : n, (∑ σ : Equiv.Perm n, if σ r = j then w σ else 0) =
        ∑ σ : Equiv.Perm n, if σ r = j then t σ else 0) ∧
      (∀ j : n, (∑ σ : Equiv.Perm n, if σ s = j then w σ else 0) =
        ∑ σ : Equiv.Perm n, if σ s = j then t σ else 0) := by
  classical
  let p (σ : Equiv.Perm n) := ({r,s} : Finset n).image σ
  let row := h1_fiber_map (fun σ : Equiv.Perm n => σ s)
  let pair := h1_fiber_map p
  let P : Set (Equiv.Perm n → ℝ) := {t | 0 ≤ t ∧ (∑ σ, t σ) = 1 ∧ pair t = pair w}
  have hconv : Convex ℝ P := by
    rintro x ⟨hx₀, hx₁, hx₂⟩ y ⟨hy₀, hy₁, hy₂⟩ a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro σ
      exact add_nonneg (mul_nonneg ha (hx₀ σ)) (mul_nonneg hb (hy₀ σ))
    · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, 𝒬                  ,
        ← 𝒧          , hx₁, hy₁, mul_one] using hab
    · rw [map_add, map_smul, map_smul, hx₂, hy₂, ← add_smul, hab, one_smul]
  have hclosed : IsClosed P := by
    have hP : P = Set.Ici 0 ∩ {t | (∑ σ : Equiv.Perm n, t σ) = 1} ∩ {t | pair t = pair w} := by
      ext t
      simp [P, and_assoc]
    rw [hP]
    exact (isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_eq pair.continuous_of_finiteDimensional continuous_const)
  have hcompact : IsCompact P := by
    apply isCompact_Icc.of_isClosed_subset hclosed
    rintro t ⟨ht₀, ht₁, _⟩
    refine ⟨ht₀, fun σ => ?_⟩
    change t σ ≤ 1
    rw [← ht₁]
    exact 𝓪                 (fun τ _ => ht₀ τ) (𝒡            σ)
  have hmem : row w ∈ row '' P := by
    by_contra hbad
    obtain ⟨F, u, hu, hwu⟩ := geometric_hahn_banach_closed_point (hconv.linear_image row)
      (hcompact.image row.continuous_of_finiteDimensional).isClosed hbad
    let f (j : n) : ℝ := F (fun k => if j = k then 1 else 0)
    have eval (x : Equiv.Perm n → ℝ) : F (row x) = ∑ σ : Equiv.Perm n, x σ * f (σ s) := by
      change F.toLinearMap (row x) = _
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp only [smul_eq_mul, row, h1_fiber_map_apply]
      exact (h1_fiber_sum (fun σ : Equiv.Perm n => σ s) f x).symm
    have hm (J : Finset n) : 0 ≤ ∑ σ : Equiv.Perm n, if p σ = J then w σ else 0 :=
      h1_image_mass_nonneg w hw {r,s} J
    obtain ⟨t, ht₀, ht₁, ht₂, ht₃⟩ := h1_orientation w hw₁ r s f hm
    have htmem : t ∈ P := ⟨ht₀, ht₁, by
      funext J
      simpa only [pair, h1_fiber_map_apply] using ht₂ J⟩
    have hlt := (hu (row t) ⟨t, htmem, rfl⟩).trans hwu
    rw [eval, eval, ht₃] at hlt
    exact (not_lt_of_ge (h1_signed_max w r s (h1_cut_nonneg w hw r s) f)) hlt
  obtain ⟨t, ⟨ht₀, ht₁, ht₂⟩, htrow⟩ := hmem
  have hpair (J : Finset n) : (∑ σ : Equiv.Perm n, if p σ = J then w σ else 0) =
      ∑ σ : Equiv.Perm n, if p σ = J then t σ else 0 := by
    simpa only [pair, h1_fiber_map_apply] using congrFun ht₂.symm J
  have hs (j : n) : (∑ σ : Equiv.Perm n, if σ s = j then w σ else 0) =
      ∑ σ : Equiv.Perm n, if σ s = j then t σ else 0 := by
    simpa only [row, h1_fiber_map_apply] using congrFun htrow.symm j
  refine ⟨t, ht₀, ht₁, hpair, fun j => ?_, hs⟩
  by_cases hrs : r = s
  · simpa only [hrs] using hs j
  have hcount (x : Equiv.Perm n → ℝ) :
      (∑ σ : Equiv.Perm n, if σ r = j then x σ else 0) +
      (∑ σ : Equiv.Perm n, if σ s = j then x σ else 0) =
      ∑ J : Finset n, (∑ σ : Equiv.Perm n, if p σ = J then x σ else 0) *
        (if j ∈ J then (1 : ℝ) else 0) := by
    rw [← h1_fiber_sum, ← 𝒬                  ]
    apply 𝒣             rfl
    intro σ _
    have hne : σ r ≠ σ s := fun h => hrs (σ.injective h)
    by_cases hr : σ r = j
    · have hs' : σ s ≠ j := fun he => hne (hr.trans he.symm)
      simp [p, hr, hs']
    · by_cases hs' : σ s = j
      · simp [p, hr, hs']
      · simp [p, hr, hs', Ne.symm hr, Ne.symm hs']
  have hc := hcount w
  have hct := hcount t
  rw [← hs j] at hct
  have hgap :
    (∑ J : Finset n, (∑ σ : Equiv.Perm n, if p σ = J then w σ else 0) *
        (if j ∈ J then (1 : ℝ) else 0)) =
      ∑ J : Finset n, (∑ σ : Equiv.Perm n, if p σ = J then t σ else 0) *
        (if j ∈ J then (1 : ℝ) else 0) := by simp_rw [hpair]
  linarith only [hc, hct, hgap]
private theorem h1_singleton_image {n : Type} [Fintype n] [DecidableEq n]
    (x : n) (w t : Equiv.Perm n → ℝ)
    (hx : ∀ j : n, (∑ σ : Equiv.Perm n, if σ x = j then w σ else 0) =
      ∑ σ : Equiv.Perm n, if σ x = j then t σ else 0) (J : Finset n) :
    (∑ σ : Equiv.Perm n, if ({x} : Finset n).image σ = J then w σ else 0) =
      ∑ σ : Equiv.Perm n, if ({x} : Finset n).image σ = J then t σ else 0 := by
  classical
  by_cases hJ : J.card = 1
  · obtain ⟨j, rfl⟩ := 𝔏.mp               hJ
    simpa only [𝓽                  , 𝔶                ] using hx j
  have hn (σ : Equiv.Perm n) : ({x} : Finset n).image σ ≠ J := by
    intro h
    apply hJ
    rw [← h]
    simp
  simp only [hn, if_false, 𝔳                 ]
theorem verified_h1 : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1.H1 := by
  classical
  intro n _ _ w hw₁ hw T hT
  have empty (t : Equiv.Perm n → ℝ) (ht₁ : (∑ σ, t σ) = 1) (J : Finset n) :
      (∑ σ : Equiv.Perm n, if (∅ : Finset n).image σ = J then w σ else 0) =
        ∑ σ : Equiv.Perm n, if (∅ : Finset n).image σ = J then t σ else 0 := by
    by_cases hJ : J = ∅ <;> simp [hJ, eq_comm, hw₁, ht₁]
  have cases_card : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases cases_card with hT₀ | hT₁ | hT₂
  · obtain rfl := 𝔹.mp                hT₀
    let t (σ : Equiv.Perm n) : ℝ := if σ = 1 then 1 else 0
    have ht₁ : (∑ σ, t σ) = 1 := by simp [t]
    refine ⟨t, fun σ => by dsimp [t]; split <;> norm_num, ht₁, ?_⟩
    intro S hS J
    obtain rfl := Ĵ.mp                  hS
    exact empty t ht₁ J
  · obtain ⟨r, rfl⟩ := 𝔏.mp               hT₁
    obtain ⟨t, ht₀, ht₁, _, hr, _⟩ := h1_two_rows w hw₁ hw r r
    refine ⟨t, ht₀, ht₁, fun S hS J => ?_⟩
    rcases Ĳ.mp                          hS with rfl | rfl
    · exact empty t ht₁ J
    · exact h1_singleton_image r w t hr J
  · obtain ⟨r, s, hrs, rfl⟩ := 𝕂.mp               hT₂
    obtain ⟨t, ht₀, ht₁, hpair, hr, hs⟩ := h1_two_rows w hw₁ hw r s
    refine ⟨t, ht₀, ht₁, fun S hS J => ?_⟩
    have hScard := 𝓠                hS
    have hcard : ({r,s} : Finset n).card = 2 := by simp [hrs]
    rw [hcard] at hScard
    have Scases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases Scases with hS₀ | hS₁ | hS₂
    · obtain rfl := 𝔹.mp                hS₀
      exact empty t ht₁ J
    · obtain ⟨j, rfl⟩ := 𝔏.mp               hS₁
      have hj := hS (ł                        j)
      have hjs : j = r ∨ j = s := by
        simpa only [𝕆             , 𝔷                ] using hj
      rcases hjs with rfl | rfl
      · exact h1_singleton_image j w t hr J
      · exact h1_singleton_image j w t hs J
    · have hSame : S = {r,s} := (ĳ                              (by omega)).mp hS
      rw [hSame]
      exact hpair J
end RepeatedCoupling
theorem det_hull_of_constant_except_two {n : Type} [Fintype n] [DecidableEq n]
    (U V : unitary (Matrix n n ℂ)) (a b : n → ℂ) (k r : n) (hkr : k ≠ r) (c : ℂ)
    (hc : ∀ i, i ≠ k → i ≠ r → a i = c) :
    (U * 𝒢            a * star U + V * 𝒢            b * star V).det ∈
      convexHull ℝ (𝒪      fun (σ : Equiv.Perm n) => ∏ i, (a i + b (σ i))) :=
  det_hull_of_constant_except_two_with_coupling RepeatedCoupling.verified_h1 U V a b k r hkr c hc
theorem det_hull_of_card_four_repeat_left {n : Type} [Fintype n] [DecidableEq n]
    (hn : 𝒸         n = 4)
    (U V : unitary (Matrix n n ℂ)) (a b : n → ℂ) (ha : ¬ 𝒞               a) :
    (U * 𝒢            a * star U + V * 𝒢            b * star V).det ∈
      convexHull ℝ (𝒪      fun (σ : Equiv.Perm n) => ∏ i, (a i + b (σ i))) := by
  classical
  unfold 𝒞               at ha
  push Not at ha
  obtain ⟨i,j,hij,hne⟩ := ha
  let F : Finset n := {i,j}
  have hcF : F.card = 2 := by simp [F, hne]
  have hc : Fᶜ.card = 2 := by simp [Finset.card_compl, hcF, hn]
  obtain ⟨k,r,hkr,hF⟩ := 𝕂.mp               hc
  apply det_hull_of_constant_except_two U V a b k r hkr (a i)
  intro l hlk hlr
  have hl : l ∈ F := by
    by_contra h
    have h' : l ∈ Fᶜ := Ń.mpr               h
    rw [hF] at h'
    simpa [hlk, hlr] using h'
  have he : l = i ∨ l = j := by simpa [F] using hl
  rcases he with rfl | rfl
  · rfl
  · exact hij.symm
theorem det_hull_of_card_four_repeat {n : Type} [Fintype n] [DecidableEq n]
    (hn : 𝒸         n = 4)
    (U V : unitary (Matrix n n ℂ)) (a b : n → ℂ)
    (hr : ¬ 𝒞               a ∨ ¬ 𝒞               b) :
    (U * 𝒢            a * star U + V * 𝒢            b * star V).det ∈
      convexHull ℝ (𝒪      fun (σ : Equiv.Perm n) => ∏ i, (a i + b (σ i))) := by
  rcases hr with ha | hb
  · exact det_hull_of_card_four_repeat_left hn U V a b ha
  have h := det_hull_of_card_four_repeat_left hn V U b a hb
  rw [add_comm] at h
  refine convexHull_mono ?_ h
  rintro _ ⟨σ, rfl⟩
  refine ⟨σ.symm, ?_⟩
  change (∏ i, (a i + b (σ.symm i))) = ∏ i, (b i + a (σ i))
  rw [← Equiv.prod_comp σ (fun i => a i + b (σ.symm i))]
  simp [add_comm]
end DeterminantalFour
end

section
open Finset Matrix
namespace SharedEigenvalue
abbrev Perm4 := Equiv.Perm (Fin 4)
def switchRows (r : Fin 4) : Perm4 :=
  if r = 1 then Equiv.swap 2 3
  else if r = 2 then Equiv.swap 1 3
  else Equiv.swap 1 2
def switchPartners (p : Perm4) : Perm4 :=
  (switchRows (p.symm 0)).trans p
def observedEntry (p : Perm4) (i j : Fin 4) : Bool :=
  if i = 0 then if j = 0 then false else decide (p 0 = j)
  else if j = 0 then decide (p i = 0)
  else decide (({0, i} : Finset (Fin 4)).image p = ({0, j} : Finset (Fin 4))ᶜ)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma observed_switch :
    ∀ (p : Perm4) (i j : Fin 4), observedEntry p i j = decide (p 0 ≠ 0 ∧ switchPartners p i = j) := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma switchPartners_zero : ∀ p : Perm4, switchPartners p 0 = p 0 := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma switchPartners_involutive :
    ∀ (p : Perm4), switchPartners (switchPartners p) = p := by
  decide +kernel
def observedMatrix (w : Perm4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ∑ p, w p * (if observedEntry p i j then 1 else 0)
def crossingMass (w : Perm4 → ℝ) : ℝ :=
  ∑ p, if p 0 = 0 then 0 else w p
private lemma observed_row (w : Perm4 → ℝ) (i : Fin 4) :
    ∑ j, observedMatrix w i j = crossingMass w := by
  unfold observedMatrix crossingMass
  rw [𝓊           ]
  apply 𝒣             rfl
  intro p _
  rw [← 𝒧          ]
  by_cases h : p 0 = 0
  · simp [observed_switch, h]
  · simp [observed_switch, h]
private lemma observed_col (w : Perm4 → ℝ) (j : Fin 4) :
    ∑ i, observedMatrix w i j = crossingMass w := by
  unfold observedMatrix crossingMass
  rw [𝓊           ]
  apply 𝒣             rfl
  intro p _
  rw [← 𝒧          ]
  by_cases h : p 0 = 0
  · simp [observed_switch, h]
  · simp [observed_switch, h, ← Equiv.eq_symm_apply]
private lemma observed_zero (w : Perm4 → ℝ) : observedMatrix w 0 0 = 0 := by
  simp [observedMatrix, observedEntry]
private lemma observed_deterministic_one (c : ℝ) (i j : Fin 4) :
    (∑ p : Perm4, (if p = 1 then c else 0) *
      (if observedEntry p i j then (1 : ℝ) else 0)) = 0 := by
  apply 𝓢              
  intro p _
  by_cases hp : p = 1
  · subst p
    simp [observed_switch]
  · simp [hp]
private lemma perm_entry (p : Perm4) (i j : Fin 4) :
    p.permMatrix ℝ i j = if p i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv_apply]
private def partnerEquiv : Perm4 ≃ Perm4 where
  toFun := switchPartners
  invFun := switchPartners
  left_inv := switchPartners_involutive
  right_inv := switchPartners_involutive
theorem completeCrossingFeatures (w : Perm4 → ℝ)
    (hnonneg : ∀ i j, 0 ≤ observedMatrix w i j)
    (hupper : crossingMass w ≤ 1) :
    ∃ v : Perm4 → ℝ, (∀ p, 0 ≤ v p) ∧ ∑ p, v p = 1 ∧
      observedMatrix v = observedMatrix w := by
  let m := crossingMass w
  have hm : 0 ≤ m := by
    change 0 ≤ crossingMass w
    rw [← observed_row w 0]
    exact 𝓂              (fun j _ => hnonneg _ j)
  by_cases hm0 : m = 0
  · have hmatrix : observedMatrix w = 0 := by
      ext i j
      have hle := 𝓪                 (fun j _ => hnonneg i j) (𝒡            j)
      rw [observed_row] at hle
      change observedMatrix w i j ≤ m at hle
      rw [hm0] at hle
      simpa using le_antisymm hle (hnonneg i j)
    refine ⟨fun p => if p = 1 then 1 else 0, by intro p; by_cases hp : p = 1 <;> simp [hp], ?_, ?_⟩
    · simp
    · rw [hmatrix]
      ext i j
      exact observed_deterministic_one 1 i j
  · have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    let A : Matrix (Fin 4) (Fin 4) ℝ := m⁻¹ • observedMatrix w
    have hA : A ∈ doublyStochastic ℝ (Fin 4) := by
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j => mul_nonneg (inv_nonneg.mpr hm) (hnonneg i j), ?_, ?_⟩
      · intro i
        simp [A, 𝓘             , smul_eq_mul, ← 𝒧          , observed_row, ← show m = crossingMass w from rfl, hm0]
      · intro j
        simp [A, 𝓘             , smul_eq_mul, ← 𝒧          , observed_col, ← show m = crossingMass w from rfl, hm0]
    obtain ⟨u, hu, husum, huA⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hA
    have hcoordinate (i j : Fin 4) : ∑ p, u p * (if p i = j then 1 else 0) = A i j := by
      simpa [𝕉            , 𝓘             , smul_eq_mul, perm_entry] using
        congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) huA
    have hfix (p : Perm4) (hp : p 0 = 0) : u p = 0 := by
      have hS := hcoordinate 0 0
      have hpoint : A 0 0 = 0 := by simp [A, 𝓘             , observed_zero]
      rw [hpoint] at hS
      have hle : u p * (if p 0 = 0 then 1 else 0) ≤
          ∑ q, u q * (if q 0 = 0 then 1 else 0) := 𝓪                 (fun q _ => mul_nonneg (hu q) (show 0 ≤ (if q 0 = 0 then (1 : ℝ) else 0) from by split <;> norm_num))
          (𝒡            p)
      rw [hS] at hle
      simp [hp] at hle
      exact le_antisymm hle (hu p)
    let v : Perm4 → ℝ := fun p => m * u (switchPartners p) + if p = 1 then 1 - m else 0
    refine ⟨v, ?_, ?_, ?_⟩
    · intro p
      apply add_nonneg (mul_nonneg hm (hu _))
      split
      · exact sub_nonneg.mpr hupper
      · exact le_rfl
    · simp only [v, 𝒬                  , ← 𝒧          , 𝕀              , 𝒡           , if_true]
      have he : ∑ p, u (switchPartners p) = ∑ p, u p := partnerEquiv.sum_comp u
      rw [he, husum]
      ring
    · ext i j
      simp only [observedMatrix, v, add_mul, 𝒬                  , mul_assoc, ← 𝒧          ]
      rw [observed_deterministic_one, add_zero]
      have hterm (p : Perm4) :
          u (switchPartners p) * (if observedEntry p i j then (1 : ℝ) else 0) =
          u (switchPartners p) * (if switchPartners p i = j then 1 else 0) := by
        by_cases hp : p 0 = 0
        · rw [hfix _ ((switchPartners_zero p).trans hp)]
          simp
        · simp [observed_switch, hp]
      simp_rw [hterm]
      have he : ∑ p, u (switchPartners p) * (if switchPartners p i = j then (1 : ℝ) else 0) =
          ∑ p, u p * (if p i = j then 1 else 0) :=
        partnerEquiv.sum_comp (fun p => u p * (if p i = j then (1 : ℝ) else 0))
      rw [he, hcoordinate]
      change m * (m⁻¹ * observedMatrix w i j) = _
      rw [← mul_assoc, mul_inv_cancel₀ hm0, one_mul]
      rfl
def purePair (a : Fin 4 → ℂ) (i : Fin 4) : ℂ :=
  ∏ k ∈ 𝒝.filter        (fun k => k ≠ 0 ∧ k ≠ i), a k
def crossingCost (cost : Fin 4 → Fin 4 → ℂ) (p : Perm4) : ℂ :=
  ∑ i, ∑ j, (if observedEntry p i j then 1 else 0) * cost i j
def leftRow (r : Fin 4) : Fin 4 := if r = 1 then 2 else 1
def rightRow (r : Fin 4) : Fin 4 := if r = 3 then 2 else 3
private def observedCells (p : Perm4) : Finset (Fin 4 × Fin 4) :=
  𝒝.filter        (fun ij => observedEntry p ij.1 ij.2)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma observed_crossing_cells :
    ∀ p : Perm4, p 0 ≠ 0 →
      let r := p.symm 0
      let i := leftRow r
      let k := rightRow r
      observedCells p = {(0, p 0), (r, 0), (i, p k), (k, p i)} := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma observed_crossing_facts :
    ∀ p : Perm4, p 0 ≠ 0 →
      let r := p.symm 0
      let i := leftRow r
      let k := rightRow r
      r ≠ 0 ∧ i ≠ 0 ∧ k ≠ 0 ∧ r ≠ i ∧ r ≠ k ∧ i ≠ k ∧
      p i ≠ 0 ∧ p k ≠ 0 ∧ p i ≠ p k ∧
      (𝒝.filter        (fun l => l ≠ 0 ∧ l ≠ r) : Finset (Fin 4)) = {i, k} ∧
      (𝒝.filter        (fun l => l ≠ 0 ∧ l ≠ p 0) : Finset (Fin 4)) = {p i, p k} ∧
      (𝒝.filter        (fun l => l ≠ 0 ∧ p l ≠ 0) : Finset (Fin 4)) = {i, k} := by
  decide +kernel
private lemma crossingCost_sum (cost : Fin 4 → Fin 4 → ℂ) (w : Perm4 → ℝ) :
    (∑ p, (w p : ℂ) * crossingCost cost p) =
      ∑ i, ∑ j, (observedMatrix w i j : ℂ) * cost i j := by
  unfold crossingCost observedMatrix
  simp only [𝒧          , 𝖒              , 𝖕              ]
  rw [𝓊           ]
  apply 𝒣             rfl
  intro i _
  rw [𝓊           ]
  apply 𝒣             rfl
  intro j _
  rw [𝓈          ]
  apply 𝒣             rfl
  intro p _
  cases observedEntry p i j <;> simp
def signedBlock (w : Perm4 → ℝ) (I J : Finset (Fin 4)) : ℝ :=
  ∑ p : Perm4, if I.image (fun i => p i) = J then w p else 0
private lemma observedMatrix_nonneg (w : Perm4 → ℝ) (hw : ∀ I J, 0 ≤ signedBlock w I J)
    (i j : Fin 4) : 0 ≤ observedMatrix w i j := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simp [observed_zero]
    · simpa [observedMatrix, observedEntry, hj, signedBlock, mul_ite] using hw {0} {j}
  · by_cases hj : j = 0
    · subst j
      simpa [observedMatrix, observedEntry, hi, signedBlock, mul_ite] using hw {i} {0}
    · simpa [observedMatrix, observedEntry, hi, hj, signedBlock, mul_ite] using
        hw {0, i} ({0, j} : Finset (Fin 4))ᶜ
private lemma crossingMass_le_one (w : Perm4 → ℝ) (hmass : ∑ p, w p = 1)
    (hw : ∀ I J, 0 ≤ signedBlock w I J) : crossingMass w ≤ 1 := by
  have htotal : crossingMass w + signedBlock w {0} {0} = 1 := by
    unfold crossingMass signedBlock
    rw [← 𝒬                  , ← hmass]
    apply 𝒣             rfl
    intro p _
    by_cases hp : p 0 = 0 <;> simp [hp]
  linarith [hw {0} {0}]
def nonsharedProduct (a : Fin 4 → ℂ) : ℂ :=
  ∏ i ∈ 𝒝.filter        (fun i => i ≠ 0), a i
def originalCoefficient (a b : Fin 4 → ℂ) (i j : Fin 4) : ℂ :=
  if i = 0 then -nonsharedProduct a * b j
  else if j = 0 then -a i * nonsharedProduct b
  else purePair a i * purePair b j
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma original_index_sets :
    ∀ p : Perm4, p 0 ≠ 0 →
      let r := p.symm 0
      let i := leftRow r
      let k := rightRow r
      let s := p 0
      (𝒝        : Finset (Fin 4)) = {0, r, i, k} ∧
      (𝒝.filter        (fun l => l ≠ 0) : Finset (Fin 4)) = {r, i, k} ∧
      (𝒝.filter        (fun l => l ≠ 0) : Finset (Fin 4)) = {s, p i, p k} ∧
      (𝒝.filter        (fun l => l ≠ 0 ∧ l ≠ i) : Finset (Fin 4)) = {r, k} ∧
      (𝒝.filter        (fun l => l ≠ 0 ∧ l ≠ k) : Finset (Fin 4)) = {r, i} ∧
      (𝒝.filter        (fun l => l ≠ 0 ∧ l ≠ p i) : Finset (Fin 4)) = {s, p k} ∧
      (𝒝.filter        (fun l => l ≠ 0 ∧ l ≠ p k) : Finset (Fin 4)) = {s, p i} := by
  decide +kernel
theorem originalValue_eq (a b : Fin 4 → ℂ) (ha : a 0 = 0) (hb : b 0 = 0)
    (p : Perm4) :
    (∏ i, (a i - b (p i))) = crossingCost (originalCoefficient a b) p := by
  by_cases hp : p 0 = 0
  · have hz : (∏ i, (a i - b (p i))) = 0 := by
      apply 𝓬                (𝒡            0)
      simp [hp, ha, hb]
    simp [crossingCost, observed_switch, hp, hz]
  · have hsum : crossingCost (originalCoefficient a b) p =
        ∑ ij ∈ observedCells p, originalCoefficient a b ij.1 ij.2 := by
      unfold crossingCost observedCells
      rw [𝔕             , ← Ĩ                      , Į                ]
      apply 𝒣             rfl
      intro i _
      apply 𝒣             rfl
      intro j _
      cases observedEntry p i j <;> simp
    rw [hsum, observed_crossing_cells p hp]
    let r := p.symm 0
    let i := leftRow r
    let k := rightRow r
    let s := p 0
    have hfacts := observed_crossing_facts p hp
    change r ≠ 0 ∧ i ≠ 0 ∧ k ≠ 0 ∧ r ≠ i ∧ r ≠ k ∧ i ≠ k ∧
      p i ≠ 0 ∧ p k ≠ 0 ∧ p i ≠ p k ∧ _ at hfacts
    obtain ⟨hr, hi, hk, hri, hrk, hik, hpi, hpk, hpik, _⟩ := hfacts
    have hsets := original_index_sets p hp
    change (𝒝        : Finset (Fin 4)) = {0, r, i, k} ∧
      (𝒝.filter        (fun l => l ≠ 0) : Finset (Fin 4)) = {r, i, k} ∧
      (𝒝.filter        (fun l => l ≠ 0) : Finset (Fin 4)) = {s, p i, p k} ∧
      (𝒝.filter        (fun l => l ≠ 0 ∧ l ≠ i) : Finset (Fin 4)) = {r, k} ∧
      (𝒝.filter        (fun l => l ≠ 0 ∧ l ≠ k) : Finset (Fin 4)) = {r, i} ∧
      (𝒝.filter        (fun l => l ≠ 0 ∧ l ≠ p i) : Finset (Fin 4)) = {s, p k} ∧
      (𝒝.filter        (fun l => l ≠ 0 ∧ l ≠ p k) : Finset (Fin 4)) = {s, p i} at hsets
    obtain ⟨hall, haall, hball, hai, hak, hbi, hbk⟩ := hsets
    have hpr : p r = 0 := p.apply_symm_apply 0
    have hsi : s ≠ p i := fun h => hi (p.injective h).symm
    have hsk : s ≠ p k := fun h => hk (p.injective h).symm
    have hzero : (0, s) ∉ ({(r, 0), (i, p k), (k, p i)} : Finset (Fin 4 × Fin 4)) := by
      simp [Ne.symm hr, Ne.symm hi, Ne.symm hk]
    have hright : (r, 0) ∉ ({(i, p k), (k, p i)} : Finset (Fin 4 × Fin 4)) := by
      simp [hri, hrk]
    have hleft : (i, p k) ∉ ({(k, p i)} : Finset (Fin 4 × Fin 4)) := by
      simp [hik]
    change (∏ l, (a l - b (p l))) =
      ∑ ij ∈ ({(0, s), (r, 0), (i, p k), (k, p i)} : Finset (Fin 4 × Fin 4)),
        originalCoefficient a b ij.1 ij.2
    conv_lhs => rw [hall]
    rw [𝔔              hzero, 𝔔              hright, 𝔔              hleft]
    have hA : nonsharedProduct a = a r * (a i * a k) := by
      simp [nonsharedProduct, haall, 𝔌              , hri, hrk, hik]
    have hB : nonsharedProduct b = b s * (b (p i) * b (p k)) := by
      simp [nonsharedProduct, hball, 𝔌              , hsi, hsk, hpik]
    simp [originalCoefficient, purePair, ha, hb, hpr, hr, hi, hk, hpi, hpk, hA, hB, 𝔌              , Ne.symm hr, Ne.symm hi, Ne.symm hk,
      hai, hak, hbi, hbk, hri, hrk, hik, hsi, hsk]
    ring
theorem sharedZero_commonWeights (w : Perm4 → ℝ) (hmass : ∑ p, w p = 1)
    (hw : ∀ I J, 0 ≤ signedBlock w I J) :
    ∃ v : Perm4 → ℝ, (∀ p, 0 ≤ v p) ∧ ∑ p, v p = 1 ∧
      ∀ a b : Fin 4 → ℂ, a 0 = 0 → b 0 = 0 →
        (∑ p, (w p : ℂ) * ∏ i, (a i - b (p i))) =
        ∑ p, (v p : ℂ) * ∏ i, (a i - b (p i)) := by
  obtain ⟨v, hv, hsum, hmatrix⟩ := completeCrossingFeatures w
    (observedMatrix_nonneg w hw) (crossingMass_le_one w hmass hw)
  refine ⟨v, hv, hsum, fun a b ha hb => ?_⟩
  simp only [originalValue_eq a b ha hb, crossingCost_sum, hmatrix]
theorem sharedZero_convexWeight (a b : Fin 4 → ℂ) (ha : a 0 = 0) (hb : b 0 = 0)
    (w : Perm4 → ℝ) (hmass : ∑ p, w p = 1) (hw : ∀ I J, 0 ≤ signedBlock w I J) :
    ∃ v : Perm4 → ℝ, (∀ p, 0 ≤ v p) ∧ ∑ p, v p = 1 ∧
      (∑ p, (w p : ℂ) * ∏ i, (a i - b (p i))) =
      ∑ p, (v p : ℂ) * ∏ i, (a i - b (p i)) := by
  obtain ⟨v, hv, hsum, he⟩ := sharedZero_commonWeights w hmass hw
  exact ⟨v, hv, hsum, he a b ha hb⟩
private theorem image_mass_nonneg {n : Type} [Fintype n] [DecidableEq n]
    (w : Equiv.Perm n → ℝ)
    (hw : ∀ I J : Finset n, 0 ≤ ∑ σ : Equiv.Perm n,
      w σ * (if ∀ i ∈ I, σ i ∈ J then (1 : ℝ) else 0))
    (I J : Finset n) :
    0 ≤ ∑ σ : Equiv.Perm n, if I.image σ = J then w σ else 0 := by
  classical
  by_cases hcard : I.card = J.card
  · refine (hw I J).trans_eq ?_
    refine 𝒣             rfl ?_
    intro σ _
    have himage : (∀ i ∈ I, σ i ∈ J) ↔ I.image σ = J := by
      constructor
      · intro h
        apply 𝓒                          
        · intro x hx
          obtain ⟨i, hi, rfl⟩ := 𝒩.mp             hx
          exact h i hi
        · rw [𝒱                           I σ.injective, hcard]
      · intro h i hi
        rw [← h]
        exact 𝓑                    σ hi
    simp [himage, mul_ite]
  · have hne (σ : Equiv.Perm n) : I.image σ ≠ J := by
      intro h
      apply hcard
      rw [← h, 𝒱                           I σ.injective]
    simp [hne]
open Matrix
open scoped ComplexConjugate
private theorem mask_transpose {n : Type} [Fintype n] [DecidableEq n]
    (S : Finset n) (A : Matrix n n ℂ) :
    𝒿       (fun i => if i ∈ S then A.transpose i else (1 : Matrix n n ℂ) i) = 𝒿       (fun i => if i ∈ S then A i else (1 : Matrix n n ℂ) i) := by
  let P : Matrix n n ℂ := diagonal (fun i => if i ∈ S then 1 else 0)
  have mask (M : Matrix n n ℂ) :
      ((fun i => if i ∈ S then M i else (1 : Matrix n n ℂ) i) : Matrix n n ℂ) =
        (1 : Matrix n n ℂ) + P * (M - (1 : Matrix n n ℂ)) := by
    ext i j
    by_cases hi : i ∈ S <;> simp [P, diagonal_mul, hi]
  have hP : P.transpose = P := diagonal_transpose _
  rw [mask, mask, det_one_add_mul_comm, ← det_transpose (1 + (A.transpose - 1) * P)]
  simp only [transpose_add, transpose_one, transpose_mul, transpose_sub, transpose_transpose, hP]
private theorem signed_expansion_complex {n : Type} [Fintype n] [DecidableEq n]
    (V W : Matrix n n ℂ) (hWV : W * V = 1) (a b : n → ℂ) (S : Finset n) :
    let M : Matrix n n ℂ := fun i => if i ∈ S then (diagonal a + V * diagonal b * W) i else (1 : Matrix n n ℂ) i
    M.det = ∑ σ : Equiv.Perm n, (((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (∏ i, V i (σ i)) * W.det) * ∏ i ∈ S, (a i + b (σ i)) := by
  classical
  intro M
  have entries (i j : n) : (M * V) i j = (if i ∈ S then a i + b j else 1) * V i j := by
    have e : (diagonal a + V * diagonal b * W) * V = diagonal a * V + V * diagonal b := by
      rw [add_mul, 𝒯             (V * diagonal b), hWV, mul_one]
    by_cases hi : i ∈ S
    · calc
        (M * V) i j = ((diagonal a + V * diagonal b * W) * V) i j := by rw [𝒰            , 𝒰            ]; simp only [M, hi, if_true]
        _ = _ := by rw [e]; simp [hi, 𝓜               , 𝓃               ]; ring
    · calc
        (M * V) i j = ((1 : Matrix n n ℂ) * V) i j := by rw [𝒰            , 𝒰            ]; simp only [M, hi, if_false]
        _ = _ := by simp [hi]
  have hv := congrArg 𝒿       hWV
  simp only [det_mul, det_one] at hv
  calc
    M.det = (M * V).transpose.det * W.det := by rw [det_transpose, det_mul]; linear_combination -M.det * hv
    _ = _ := by
      rw [det_apply', 𝓈          ]
      apply 𝒣             rfl
      intro σ _
      simp only [transpose_apply, entries, 𝒲                   ]
      rw [𝔉               ]
      simp
      ring
private theorem signed_compression {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) :
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    (∑ σ, w σ) = 1 ∧
      ∀ (a b : n → ℂ) (S : Finset n),
      let M : Matrix n n ℂ := fun i =>
        if i ∈ S then (diagonal a + U.val * diagonal b * star U.val) i else (1 : Matrix n n ℂ) i
      M.det = ∑ σ, w σ • (∏ i ∈ S, (a i + b (σ i))) := by
  classical
  let V := U.val
  let W := star U.val
  let h (σ : Equiv.Perm n) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, V i (σ i)) * W.det
  have hWV : W * V = 1 := Unitary.coe_star_mul_self U
  have hs : ∑ σ, h σ = 1 := by
    have e := signed_expansion_complex V W hWV (fun _ => 0) (fun _ => 0) ∅
    simpa [h] using e.symm
  change (∑ σ, (h σ).re) = 1 ∧ _
  constructor
  · simpa only [𝓎          , 𝔁          ] using congrArg 𝔊       hs
  intro a b S M
  let Z (σ : Equiv.Perm n) := ∏ i ∈ S, (a i + b (σ i))
  change M.det = ∑ σ, (h σ).re • Z σ
  have e : M.det = ∑ σ, h σ * Z σ := signed_expansion_complex V W hWV a b S
  have et := signed_expansion_complex W.transpose V.transpose
    (show V.transpose * W.transpose = 1 by rw [← transpose_mul, hWV, transpose_one]) a b S
  have ht : diagonal a + W.transpose * diagonal b * V.transpose =
      (diagonal a + V * diagonal b * W).transpose := by
    simp only [transpose_add, transpose_mul, diagonal_transpose, 𝒯            ]
  dsimp only at et
  rw [ht, mask_transpose] at et
  have hw (σ : Equiv.Perm n) :
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, W.transpose i (σ i)) * V.transpose.det = conj (h σ) := by
    simp only [h, V, W, 𝒤                        , transpose_apply, conjTranspose_apply,
      det_transpose, det_conjTranspose, map_mul, map_prod, map_intCast, 𝒹            , 𝔓             ]
  change M.det = ∑ σ : Equiv.Perm n, _ * Z σ at et
  simp_rw [hw] at et
  apply (mul_right_inj' (show (2 : ℂ) ≠ 0 by norm_num)).mp
  calc
    2 * M.det = (∑ σ, h σ * Z σ) + (∑ σ, conj (h σ) * Z σ) := by rw [← e, ← et]; ring
    _ = _ := by
      rw [← 𝒬                  , 𝒧          ]
      apply 𝒣             rfl
      intro σ _
      rw [← add_mul, 𝔙            ]
      simp [𝒾             , Z, mul_assoc]
open scoped ComplexOrder NNReal
private theorem compression_nonneg {n : Type} [Fintype n] [DecidableEq n]
    (S : Finset n) (A : Matrix n n ℂ) (ha : A.PosSemidef) :
    0 ≤ 𝒿       (fun i => if i ∈ S then A i else (1 : Matrix n n ℂ) i) := by
  let P : Matrix n n ℂ := diagonal (fun i => if i ∈ S then 1 else 0)
  let Q : Matrix n n ℂ := diagonal (fun i => if i ∈ S then 0 else 1)
  have hPP : P * P = P := by
    ext i j
    by_cases he : i = j
    · subst j; by_cases hi : i ∈ S <;> simp [P, hi]
    · simp [P, he]
  have hQ : Q.PosSemidef := posSemidef_diagonal_iff.mpr (fun i => by split <;> simp)
  have hPstar : P.conjTranspose = P := by
    ext i j
    by_cases he : i = j
    · subst j; by_cases hi : i ∈ S <;> simp [P, hi]
    · simp [P, conjTranspose_apply, he, Ne.symm he]
  have hQP : (1 : Matrix n n ℂ) - P = Q := by
    ext i j
    by_cases he : i = j
    · subst j; by_cases hi : i ∈ S <;> simp [P, Q, hi]
    · simp [P, Q, one_apply, he]
  have m : ((fun i => if i ∈ S then A i else (1 : Matrix n n ℂ) i) : Matrix n n ℂ) =
      (1 : Matrix n n ℂ) + P * (A - (1 : Matrix n n ℂ)) := by
    ext i j
    by_cases hi : i ∈ S <;> simp [P, diagonal_mul, hi]
  rw [m]
  have hswap : det (1 + P * (A - 1)) = det (1 + P * (A - 1) * P) := by
    rw [det_one_add_mul_comm (P * (A - 1)) P, ← 𝒯             P P, hPP]
  have he : 1 + P * (A - 1) * P = Q + P * A * P := by
    rw [mul_sub, sub_mul, mul_one, hPP, ← hQP]
    abel
  rw [hswap, he]
  simpa only [hPstar] using (hQ.add (ha.conjTranspose_mul_mul_same P)).det_nonneg
private theorem block_marginals {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (w : Equiv.Perm n → ℝ)
    (hexp : ∀ (a b : n → ℂ) (S : Finset n),
      let M : Matrix n n ℂ := fun i =>
        if i ∈ S then (diagonal a + U.val * diagonal b * star U.val) i else (1 : Matrix n n ℂ) i
      M.det = ∑ σ, w σ • (∏ i ∈ S, (a i + b (σ i)))) (I J : Finset n) :
    0 ≤ ∑ σ : Equiv.Perm n, w σ * (if ∀ i ∈ I, σ i ∈ J then (1 : ℝ) else 0) := by
  classical
  let b (i : n) : ℂ := if i ∈ J then 1 else 0
  have hd : (diagonal b).PosSemidef := posSemidef_diagonal_iff.mpr (fun i => by simp [b]; split <;> simp)
  have h := compression_nonneg I _ (hd.mul_mul_conjTranspose_same U.val)
  have e := hexp (fun _ => 0) b I
  simp only [diagonal_zero, zero_add, 𝒤                        ] at e
  rw [e] at h
  have r := (𝔿.mp               h).1
  simp only [b, 𝔘             , 𝓎          , 𝒾             ] at r
  convert r using 1
  apply 𝒣             rfl
  intro σ _
  split <;> simp_all
private theorem det_unitary_conj {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (M : Matrix n n ℂ) :
    (U.val * M * star U.val).det = M.det := by
  have h := congrArg 𝒿       (Unitary.coe_mul_star_self U)
  simp only [𝓇          , 𝔅          ] at h ⊢
  linear_combination M.det * h
private theorem relative_det {n : Type} [Fintype n] [DecidableEq n]
    (a b : n → ℂ) (U V : unitary (Matrix n n ℂ)) :
    (U.val * diagonal a * star U.val + V.val * diagonal b * star V.val).det =
      (diagonal a + (star U * V).val * diagonal b * star (star U * V).val).det := by
  rw [← det_unitary_conj U (diagonal a + _)]
  congr 1
  have hu : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  simp only [Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, mul_add, add_mul, mul_assoc, hu, mul_one]
  rw [← mul_assoc U.val (star U.val), hu, one_mul]
theorem det_hull_of_shared_zero_slot (a b : Fin 4 → ℂ) (U V : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (hcancel : a 0 + b 0 = 0) :
    (U * 𝒢            a * star U + V * 𝒢            b * star V).det ∈
      convexHull ℝ (𝒪      fun (σ : Perm4) => ∏ i, (a i + b (σ i))) := by
  classical
  simp only [Unitary.coe_star]
  rw [relative_det]
  let W := star U * V
  let w (σ : Perm4) : ℝ := (((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (∏ i, W.val i (σ i)) * (star W.val).det).re
  obtain ⟨hmass, hexp⟩ := signed_compression W
  have hd := hexp a b 𝒝       
  simp only [𝒡           , if_true] at hd
  change _ = ∑ σ, w σ • (∏ i, (a i + b (σ i))) at hd
  rw [hd]
  have hw (I J : Finset (Fin 4)) : 0 ≤ signedBlock w I J := by
    exact image_mass_nonneg w (block_marginals W w hexp) I J
  let a' : Fin 4 → ℂ := fun i => a i - a 0
  let b' : Fin 4 → ℂ := fun j => -b j - a 0
  have ha' : a' 0 = 0 := sub_self _
  have hb' : b' 0 = 0 := by dsimp [b']; linear_combination -hcancel
  obtain ⟨v, hv, hvsum, he⟩ := sharedZero_convexWeight a' b' ha' hb' w hmass hw
  have hterms (i j : Fin 4) : a' i - b' j = a i + b j := by dsimp [a', b']; ring
  simp_rw [hterms, ← 𝒾             ] at he
  rw [he]
  exact (convex_convexHull ℝ _).sum_mem (fun σ _ => hv σ) hvsum
    (fun σ _ => subset_convexHull ℝ _ ⟨σ, rfl⟩)
private def permutationUnitary (p : Perm4) : unitary (Matrix (Fin 4) (Fin 4) ℂ) :=
  ⟨p.permMatrix ℂ, by
    change star (p.permMatrix ℂ) * p.permMatrix ℂ = 1 ∧
      p.permMatrix ℂ * star (p.permMatrix ℂ) = 1
    constructor
    · rw [𝒤                        , 𝓧                           , ← 𝔱                 ,
        mul_inv_cancel, 𝔰                 ]
    · rw [𝒤                        , 𝓧                           , ← 𝔱                 ,
        inv_mul_cancel, 𝔰                 ]⟩
private lemma permutation_conjugation (p : Perm4) (f : Fin 4 → ℂ) :
    p.permMatrix ℂ * diagonal f * star (p.permMatrix ℂ) = diagonal (f ∘ p) := by
  ext i j
  rw [𝒤                        , 𝓧                           , 𝒰            ]
  simp [𝓃               , 𝓿                 , PEquiv.toMatrix, Equiv.toPEquiv_apply,
    Equiv.Perm.inv_def, ← Equiv.eq_symm_apply p]
  calc
    (∑ x, if p.symm x = j then if i = p.symm x then f x else 0 else 0) =
        ∑ x, if x = p j then if i = j then f x else 0 else 0 := by
      apply 𝒣             rfl
      intro x _
      by_cases hx : x = p j
      · subst x
        simp
      · have hx' : p.symm x ≠ j := (p.symm_apply_eq).not.mpr hx
        simp [hx, hx']
    _ = if i = j then f (p i) else 0 := by
      by_cases hij : i = j <;> simp [hij]
private lemma relabel_conjugation (p : Perm4) (f : Fin 4 → ℂ)
    (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) :
    (U * permutationUnitary p.symm).val * diagonal (f ∘ p) *
      star (U * permutationUnitary p.symm).val = U.val * diagonal f * star U.val := by
  simp only [Submonoid.coe_mul, permutationUnitary, star_mul]
  calc
    _ = U.val * (Equiv.Perm.permMatrix ℂ p.symm * diagonal (f ∘ p) * star (Equiv.Perm.permMatrix ℂ p.symm)) *
        star U.val := by simp [𝒯            ]
    _ = _ := by rw [permutation_conjugation]; simp [𝓗             ]
theorem det_hull_of_shared_reflected_eigenvalue (a b : Fin 4 → ℂ)
    (U V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (i j : Fin 4) (hcancel : a i + b j = 0) :
    (U * 𝒢            a * star U + V * 𝒢            b * star V).det ∈
      convexHull ℝ (𝒪      fun (σ : Perm4) => ∏ k, (a k + b (σ k))) := by
  classical
  let p : Perm4 := Equiv.swap 0 i
  let q : Perm4 := Equiv.swap 0 j
  have hp : p 0 = i := Equiv.swap_apply_left _ _
  have hq : q 0 = j := Equiv.swap_apply_left _ _
  have h0 : (a ∘ p) 0 + (b ∘ q) 0 = 0 := by simpa [𝓚               , hp, hq] using hcancel
  have h := det_hull_of_shared_zero_slot (a ∘ p) (b ∘ q)
    (U * permutationUnitary p.symm) (V * permutationUnitary q.symm) h0
  simp only [Unitary.coe_star] at h ⊢
  rw [relabel_conjugation p a U, relabel_conjugation q b V] at h
  refine convexHull_mono ?_ h
  rintro z ⟨σ, rfl⟩
  let τ : Perm4 := (p.symm.trans σ).trans q
  refine ⟨τ, ?_⟩
  have hprod := Equiv.prod_comp p (fun k => a k + b (τ k))
  simpa [τ] using hprod.symm
end SharedEigenvalue
end

section
open scoped BigOperators
open Matrix
namespace DeterminantalFour
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
def spectralLabels (a b : n → ℂ) : n ⊕ n → ℂ := Sum.elim a (fun j => -b j)
omit [Fintype n] [DecidableEq n] in
theorem spectralLabels_injective_iff (a b : n → ℂ) :
    𝒞               (spectralLabels a b) ↔
      𝒞               a ∧ 𝒞               b ∧ (∀ i j, a i + b j ≠ 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have h' : spectralLabels a b (.inl i) = spectralLabels a b (.inl j) := hij
      exact Sum.inl.inj (h h')
    · intro i j hij
      have h' : spectralLabels a b (.inr i) = spectralLabels a b (.inr j) := by
        simp [spectralLabels, hij]
      exact Sum.inr.inj (h h')
    · intro i j hij
      have h' : spectralLabels a b (.inl i) = spectralLabels a b (.inr j) := by
        change a i = -b j
        linear_combination hij
      nomatch h h'
  · rintro ⟨ha, hb, hcross⟩ (i | i) (j | j) hij
    · exact congrArg Sum.inl (ha hij)
    · exfalso
      apply hcross i j
      change a i = -b j at hij
      linear_combination hij
    · exfalso
      apply hcross j i
      change -b i = a j at hij
      linear_combination -hij
    · apply congrArg Sum.inr
      apply hb
      change -b i = -b j at hij
      linear_combination -hij
def matchingHull (a b : n → ℂ) : Set ℂ :=
  convexHull ℝ (𝒪      fun σ : Equiv.Perm n => ∏ i, (a i + b (σ i)))
def diagonalSumDet (a b : n → ℂ) (U V : unitary (Matrix n n ℂ)) : ℂ :=
  (U * 𝒢            a * star U + V * 𝒢            b * star V).det
private theorem reindex_star (e : n ≃ m) (X : Matrix n n ℂ) :
    star (𝓓                   ℂ ℂ e X) = 𝓓                   ℂ ℂ e (star X) := by
  change star (𝕗           e e X) = 𝕗           e e (star X)
  simp only [𝒤                        , Ħ                          ]
def reindexUnitary (e : n ≃ m) (U : unitary (Matrix n n ℂ)) : unitary (Matrix m m ℂ) :=
  ⟨𝓓                   ℂ ℂ e U.val, by
    rw [Unitary.mem_iff, reindex_star, ← map_mul, ← map_mul,
      Unitary.star_mul_self_of_mem U.prop, Unitary.mul_star_self_of_mem U.prop, map_one]
    exact ⟨rfl, rfl⟩⟩
private theorem reindex_diagonal (e : n ≃ m) (a : n → ℂ) :
    𝓓                   ℂ ℂ e (𝒢            a) = 𝒢            (a ∘ e.symm) := by
  ext i j
  change 𝒢            a (e.symm i) (e.symm j) = 𝒢            (a ∘ e.symm) i j
  simp [𝓿                 , e.symm.injective.eq_iff]
theorem diagonalSumDet_reindex (e : n ≃ m) (a b : n → ℂ)
    (U V : unitary (Matrix n n ℂ)) :
    diagonalSumDet (a ∘ e.symm) (b ∘ e.symm) (reindexUnitary e U) (reindexUnitary e V) =
      diagonalSumDet a b U V := by
  unfold diagonalSumDet
  simp only [Unitary.coe_star, reindexUnitary]
  rw [reindex_star, reindex_star, ← reindex_diagonal, ← reindex_diagonal,
    ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ġ                        ]
omit [DecidableEq n] [DecidableEq m] in
theorem matchingHull_reindex (e : n ≃ m) (a b : n → ℂ) :
    matchingHull (a ∘ e.symm) (b ∘ e.symm) = matchingHull a b := by
  have hprod (σ : Equiv.Perm n) : (∏ j, ((a ∘ e.symm) j + (b ∘ e.symm) ((e.permCongr σ) j))) =
      ∏ i, (a i + b (σ i)) := by
    symm
    apply 𝔸               e
    intro i
    simp
  unfold matchingHull
  congr 1
  ext z
  constructor
  · rintro ⟨τ, rfl⟩
    refine ⟨e.permCongr.symm τ, ?_⟩
    simpa only [Equiv.apply_symm_apply] using (hprod (e.permCongr.symm τ)).symm
  · rintro ⟨σ, rfl⟩
    exact ⟨e.permCongr σ, hprod σ⟩
theorem hull_reindex_iff (e : n ≃ m) (a b : n → ℂ) (U V : unitary (Matrix n n ℂ)) :
    diagonalSumDet (a ∘ e.symm) (b ∘ e.symm) (reindexUnitary e U) (reindexUnitary e V) ∈
      matchingHull (a ∘ e.symm) (b ∘ e.symm) ↔ diagonalSumDet a b U V ∈ matchingHull a b := by
  rw [diagonalSumDet_reindex, matchingHull_reindex]
theorem det_hull_of_spectral_collision (hn : 𝒸         n = 4)
    (a b : n → ℂ) (U V : unitary (Matrix n n ℂ))
    (hc : ¬ 𝒞               (spectralLabels a b)) :
    diagonalSumDet a b U V ∈ matchingHull a b := by
  by_cases ha : 𝒞               a
  · by_cases hb : 𝒞               b
    · have h : ¬ ∀ i j, a i + b j ≠ 0 := fun h =>
        hc ((spectralLabels_injective_iff a b).2 ⟨ha,hb,h⟩)
      push Not at h
      obtain ⟨i,j,hij⟩ := h
      let e := 𝔣                     hn
      apply (hull_reindex_iff e a b U V).mp
      exact SharedEigenvalue.det_hull_of_shared_reflected_eigenvalue _ _ _ _ (e i) (e j)
        (by simpa using hij)
    · exact det_hull_of_card_four_repeat hn U V a b (Or.inr hb)
  · exact det_hull_of_card_four_repeat hn U V a b (Or.inl ha)
theorem diagonalSumDet_relative (a b : n → ℂ) (U V : unitary (Matrix n n ℂ)) :
    diagonalSumDet a b U V =
      (𝒢            a + (star U * V).val * 𝒢            b * star (star U * V).val).det := by
  have hconj (M : Matrix n n ℂ) : (U.val * M * star U.val).det = M.det := by
    have h := congrArg 𝒿       (Unitary.coe_mul_star_self U)
    simp only [𝓇          , 𝔅          ] at h ⊢
    linear_combination M.det * h
  simp only [diagonalSumDet, Unitary.coe_star]
  rw [← hconj (𝒢            a + _)]
  congr 1
  have hu : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  simp only [Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, mul_add, add_mul, mul_assoc,
    hu, mul_one]
  rw [← mul_assoc U.val (star U.val), hu, one_mul]
omit [DecidableEq n] in
theorem matchingHull_of_upper_support (a b : n → ℂ) (z : ℂ)
    (h : ∀ η : ℂ, ∃ σ : Equiv.Perm n,
      (η * z).re ≤ (η * (∏ i, (a i + b (σ i)))).re) : z ∈ matchingHull a b := by
  classical
  let p (σ : Equiv.Perm n) : ℂ := ∏ i, (a i + b (σ i))
  change z ∈ convexHull ℝ (𝒪      p)
  by_contra hz
  obtain ⟨F, u, hvertices, hu⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (𝒪      p)) ((𝕠             p).isCompact_convexHull ℝ).isClosed hz
  let η : ℂ := ⟨F 1, -F 𝓙     ⟩
  have heval (v : ℂ) : F v = (η * v).re := by
    have hv : v.re • (1 : ℂ) + v.im • 𝓙      = v := by
      apply 𝓡        <;> simp
    calc
      F v = F (v.re • (1 : ℂ) + v.im • 𝓙     ) := congrArg F hv.symm
      _ = _ := by
        rw [map_add, map_smul, map_smul]
        simp [η, 𝒳          , smul_eq_mul]
        ring
  obtain ⟨σ, hσ⟩ := h η
  change (η * z).re ≤ (η * p σ).re at hσ
  rw [← heval, ← heval] at hσ
  exact (not_le_of_gt ((hvertices (p σ) (subset_convexHull ℝ _ ⟨σ, rfl⟩)).trans hu)) hσ
end DeterminantalFour
end

section
open scoped BigOperators ComplexConjugate
open Matrix
namespace DeterminantalFour
variable {n : Type} [Fintype n] [DecidableEq n]
private theorem complex_signed_expansion (V W : Matrix n n ℂ) (hWV : W * V = 1)
    (a b : n → ℂ) :
    (diagonal a + V * diagonal b * W).det = ∑ σ : Equiv.Perm n,
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, V i (σ i)) * W.det) *
        ∏ i, (a i + b (σ i)) := by
  let M := diagonal a + V * diagonal b * W
  have entries (i j : n) : (M * V) i j = (a i + b j) * V i j := by
    have he : M * V = diagonal a * V + V * diagonal b := by
      dsimp only [M]
      rw [add_mul, 𝒯             (V * diagonal b), hWV, mul_one]
    rw [he]
    simp only [𝕊            , 𝓜               , 𝓃               ]
    ring
  have hv := congrArg 𝒿       hWV
  simp only [det_mul, det_one] at hv
  calc
    M.det = (M * V).transpose.det * W.det := by
      rw [det_transpose, det_mul]
      linear_combination -M.det * hv
    _ = _ := by
      rw [det_apply', 𝓈          ]
      apply 𝒣             rfl
      intro σ _
      simp only [transpose_apply, entries, 𝒲                   ]
      ring
theorem relative_det_eq_signed_matching_sum (U : unitary (Matrix n n ℂ)) (a b : n → ℂ) :
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    (diagonal a + U.val * diagonal b * star U.val).det =
      ∑ σ, w σ • (∏ i, (a i + b (σ i))) := by
  let V := U.val
  let W := star U.val
  let q (σ : Equiv.Perm n) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, V i (σ i)) * W.det
  let p (σ : Equiv.Perm n) : ℂ := ∏ i, (a i + b (σ i))
  let M := diagonal a + V * diagonal b * W
  change M.det = ∑ σ, (q σ).re • p σ
  have hWV : W * V = 1 := Unitary.coe_star_mul_self U
  have hd : M.det = ∑ σ, q σ * p σ := complex_signed_expansion V W hWV a b
  have ht := complex_signed_expansion W.transpose V.transpose
    (show V.transpose * W.transpose = 1 by rw [← transpose_mul, hWV, transpose_one]) a b
  have hM : diagonal a + W.transpose * diagonal b * V.transpose = M.transpose := by
    simp only [M, transpose_add, transpose_mul, diagonal_transpose, 𝒯            ]
  rw [hM, ğ                  ] at ht
  have hq (σ : Equiv.Perm n) :
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, W.transpose i (σ i)) * V.transpose.det =
        conj (q σ) := by
    simp only [q, V, W, 𝒤                        , transpose_apply, conjTranspose_apply,
      det_transpose, det_conjTranspose, map_mul, map_prod, map_intCast, 𝒹            , 𝔓             ]
  simp_rw [hq] at ht
  change M.det = ∑ σ, conj (q σ) * p σ at ht
  apply (mul_right_inj' (show (2 : ℂ) ≠ 0 by norm_num)).mp
  calc
    2 * M.det = (∑ σ, q σ * p σ) + (∑ σ, conj (q σ) * p σ) := by rw [← hd, ← ht]; ring
    _ = _ := by
      rw [← 𝒬                  , 𝒧          ]
      apply 𝒣             rfl
      intro σ _
      rw [← add_mul, 𝔙            ]
      simp [𝒾             , mul_assoc]
theorem relative_det_re_eq_signed_response (U : unitary (Matrix n n ℂ)) (a b : n → ℂ) :
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    let p (σ : Equiv.Perm n) := (∏ i, (a i + b (σ i))).re
    (diagonal a + U.val * diagonal b * star U.val).det.re =
      ∑ σ, w σ * p σ := by
  rw [relative_det_eq_signed_matching_sum]
  simp only [𝓎          , 𝒾             , 𝒳          , 𝓣             , 𝓴             , zero_mul, sub_zero]
theorem signed_response_le_of_spectral_collision (hn : 𝒸         n = 4)
    (U : unitary (Matrix n n ℂ)) (s : Equiv.Perm n) (a b : n → ℂ)
    (hc : ¬ 𝒞               (spectralLabels a b)) :
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    let p (σ : Equiv.Perm n) := (∏ i, (a i + b (σ i))).re
    (∀ σ, p σ ≤ p s) → (∑ σ, w σ * p σ) ≤ p s := by
  intro w p hmax
  let z (σ : Equiv.Perm n) : ℂ := ∏ i, (a i + b (σ i))
  have hh := det_hull_of_spectral_collision hn a b (1 : unitary (Matrix n n ℂ)) U hc
  rw [diagonalSumDet_relative] at hh
  simp only [star_one, one_mul] at hh
  change (diagonal a + U.val * diagonal b * star U.val).det ∈ convexHull ℝ (𝒪      z) at hh
  have hsubset : 𝒪      z ⊆ 𝔒         ⁻¹' Set.Iic (p s) := by
    rintro _ ⟨σ, rfl⟩
    exact hmax σ
  have hreal := convexHull_min hsubset ((convex_Iic (p s)).linear_preimage 𝔒        ) hh
  change (diagonal a + U.val * diagonal b * star U.val).det.re ≤ p s at hreal
  rw [relative_det_re_eq_signed_response] at hreal
  exact hreal
end DeterminantalFour
end

section
open Matrix
open scoped BigOperators
namespace DeterminantalMobius
private theorem conjugated_diagonal_det {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (a : n → ℂ) :
    (U.val * 𝒢            a * star U.val).det = ∏ i, a i := by
  have h := congrArg 𝒿       (Unitary.mul_star_self_of_mem U.prop)
  simp only [𝓇          , 𝔅          ] at h
  simp only [𝓇          , ģ                 ]
  linear_combination (∏ i, a i) * h
private theorem matrix_cross_identity {n : Type} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (α β γ δ : ℂ) :
    (α • A + β • 1) * (δ • 1 - γ • B) + (γ • A + δ • 1) * (α • B - β • 1) =
      (α * δ - β * γ) • (A + B) := by
  simp only [𝕙          , 𝕘          , smul_mul_assoc, mul_smul_comm, Ě            , Ē            ]
  module
theorem mobius_hull_iff {n : Type} [Fintype n] [DecidableEq n]
    (a b : n → ℂ) (U V : unitary (Matrix n n ℂ))
    (α β γ δ : ℂ) (hΔ : α * δ - β * γ ≠ 0)
    (ha : ∀ i, γ * a i + δ ≠ 0) (hb : ∀ j, δ - γ * b j ≠ 0) :
    let a' (i : n) := (α * a i + β) / (γ * a i + δ)
    let b' (j : n) := (α * b j - β) / (δ - γ * b j)
    (U.val * 𝒢            a' * star U.val + V.val * 𝒢            b' * star V.val).det ∈
        convexHull ℝ (𝒪      fun σ : Equiv.Perm n => ∏ i, (a' i + b' (σ i))) ↔
    (U.val * 𝒢            a * star U.val + V.val * 𝒢            b * star V.val).det ∈
        convexHull ℝ (𝒪      fun σ : Equiv.Perm n => ∏ i, (a i + b (σ i))) := by
  classical
  intro a' b'
  let A := ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U).toAlgEquiv.toAlgHom).comp
    (𝔲                  ℂ)
  let B := ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) V).toAlgEquiv.toAlgHom).comp
    (𝔲                  ℂ)
  let da (i : n) := γ * a i + δ
  let db (i : n) := δ - γ * b i
  let na (i : n) := α * a i + β
  let nb (i : n) := α * b i - β
  let Δ := α * δ - β * γ
  have had : A da = γ • A a + δ • 1 := by
    change A (γ • a + algebraMap ℂ (n → ℂ) δ) = _
    rw [map_add, map_smul, AlgHom.commutes, 𝓐                          ]
  have hbd : B db = δ • 1 - γ • B b := by
    change B (algebraMap ℂ (n → ℂ) δ - γ • b) = _
    rw [map_sub, map_smul, AlgHom.commutes, 𝓐                          ]
  have han : A na = α • A a + β • 1 := by
    change A (α • a + algebraMap ℂ (n → ℂ) β) = _
    rw [map_add, map_smul, AlgHom.commutes, 𝓐                          ]
  have hbn : B nb = α • B b - β • 1 := by
    change B (α • b - algebraMap ℂ (n → ℂ) β) = _
    rw [map_sub, map_smul, AlgHom.commutes, 𝓐                          ]
  have hAN : A da * A a' = A na := by
    rw [← map_mul]
    congr 1
    funext i
    exact mul_div_cancel₀ (α * a i + β) (ha i)
  have hBN : B b' * B db = B nb := by
    rw [← map_mul]
    congr 1
    funext i
    exact div_mul_cancel₀ (α * b i - β) (hb i)
  have hcross : A da * (A a' + B b') * B db = Δ • (A a + B b) := by
    rw [ě            , 𝕙          , hAN, 𝒯             (A da), hBN, had, hbd, han, hbn]
    exact matrix_cross_identity (A a) (B b) α β γ δ
  let d := (∏ i, da i) * (∏ i, db i)
  let K := Δ ^ 𝒸         n / d
  have hd : d ≠ 0 := mul_ne_zero (𝒽.mpr                    (fun i _ => ha i))
    (𝒽.mpr                    (fun i _ => hb i))
  have hK : K ≠ 0 := div_ne_zero (pow_ne_zero _ hΔ) hd
  let L := LinearMap.mulLeft ℝ K
  have hs_det : (A a' + B b').det = L ((A a + B b).det) := by
    have he := congrArg 𝒿       hcross
    rw [𝓇          , 𝓇          , Ġ             ,
      show (A da).det = ∏ i, da i from conjugated_diagonal_det U da,
      show (B db).det = ∏ i, db i from conjugated_diagonal_det V db] at he
    change (A a' + B b').det = Δ ^ 𝒸         n / d * (A a + B b).det
    rw [div_mul_eq_mul_div, eq_div_iff hd]
    dsimp [d]
    linear_combination he
  let p (σ : Equiv.Perm n) := ∏ i, (a i + b (σ i))
  let q (σ : Equiv.Perm n) := ∏ i, (a' i + b' (σ i))
  have hp (σ : Equiv.Perm n) : q σ = L (p σ) := by
    have he (i j : n) : (da i * db j) * (a' i + b' j) = Δ * (a i + b j) := by
      dsimp [a', b', da, db, Δ]
      field_simp [ha, hb]
      ring
    have hf :
        d * q σ = Δ ^ 𝒸         n * p σ := by
      change ((∏ i, da i) * (∏ j, db j)) * (∏ i, (a' i + b' (σ i))) = _
      rw [← Equiv.prod_comp σ db, ← 𝒲                   , ← 𝒲                   ]
      simp_rw [he, 𝒲                   , 𝔖             , 𝓷            , p]
    change q σ = Δ ^ 𝒸         n / d * p σ
    rw [div_mul_eq_mul_div, eq_div_iff hd]
    exact (mul_comm _ _).trans hf
  change (A a' + B b').det ∈ convexHull ℝ (𝒪      q) ↔
    (A a + B b).det ∈ convexHull ℝ (𝒪      p)
  rw [hs_det, show q = L ∘ p from funext hp, 𝔨          , ← L.image_convexHull]
  constructor
  · rintro ⟨z, hz, he⟩
    change K * z = K * (A a + B b).det at he
    rwa [mul_left_cancel₀ hK he] at hz
  · intro h
    exact ⟨_, h, rfl⟩
end DeterminantalMobius
end

section
open Matrix
open scoped BigOperators
namespace DeterminantalFour
def RealSpectraHullFour : Prop :=
  ∀ (a b : Fin 4 → ℂ) (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)),
    (∀ i, (a i).im = 0) → (∀ j, (b j).im = 0) →
    (diagonal a + U.val * diagonal b * star U.val).det ∈ matchingHull a b
theorem det_hull_fin_four_of_collinear (hermitian : RealSpectraHullFour)
    (a b : Fin 4 → ℂ) (U : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (hline : ∃ η : ℂ, η ≠ 0 ∧ ∃ M : ℝ, ∀ p : Equiv.Perm (Fin 4),
      (η * ∏ i, (a i + b (p i))).im = M) :
    (diagonal a + U.val * diagonal b * star U.val).det ∈ matchingHull a b := by
  have reduce (a' b' : Fin 4 → ℂ) : diagonalSumDet a' b' 1 U =
      (diagonal a' + U.val * diagonal b' * star U.val).det := by
    rw [diagonalSumDet_relative, star_one, one_mul]
  by_cases hdistinct : 𝒞               (spectralLabels a b)
  · obtain ⟨ha, hb, hab⟩ := (spectralLabels_injective_iff a b).mp hdistinct
    let c (j : Fin 4) := -b j
    have hc : 𝒞               c := fun _ _ h => hb (neg_inj.mp h)
    have hac (i j : Fin 4) : a i ≠ c j := by
      intro h
      apply hab i j
      rw [h]
      simp [c]
    obtain ⟨η, hη, M, hline⟩ := hline
    have hline' (p : Equiv.Perm (Fin 4)) : (η * ∏ i, (a i - c (p i))).im = M := by
      simpa [c, sub_eq_add_neg] using hline p
    have hcross {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l) :
        (((a i - c k) * (a j - c l)) / ((a i - c l) * (a j - c k))).im = 0 :=
      mixedCrossRatio_im_eq_zero_of_collinear a c ha hc hac hη hline' hij hkl
    obtain ⟨α, β, γ, δ, hΔ, hda, hdc, hra, hrc⟩ :=
      exists_real_projective_chart_of_mixedCrossRatios a c ha hc hac hcross
    have hdb (j : Fin 4) : δ - γ * b j ≠ 0 := by
      simpa [c, sub_eq_add_neg, add_comm] using hdc j
    let a' (i : Fin 4) := (α * a i + β) / (γ * a i + δ)
    let b' (j : Fin 4) := (α * b j - β) / (δ - γ * b j)
    have hrb (j : Fin 4) : (b' j).im = 0 := by
      have he : b' j = -((α * c j + β) / (γ * c j + δ)) := by
        dsimp [b', c]
        rw [← neg_div]
        congr 1 <;> ring
      rw [he, 𝕓          , hrc j, neg_zero]
    have hh : diagonalSumDet a' b' 1 U ∈ matchingHull a' b' := by
      rw [reduce]
      exact hermitian a' b' U hra hrb
    rw [← reduce]
    exact (DeterminantalMobius.mobius_hull_iff a b 1 U α β γ δ hΔ hda hdb).mp hh
  · rw [← reduce]
    exact det_hull_of_spectral_collision (𝓶             4) a b 1 U hdistinct
theorem signed_gap_nonneg_fin_four_of_rank_one (hermitian : RealSpectraHullFour)
    (a b : Fin 4 → ℂ) (U : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (s : Equiv.Perm (Fin 4)) (ν η : ℂ) (hν : ν ≠ 0)
    (hrank : ∀ σ : Equiv.Perm (Fin 4),
      (ν * ((∏ i, (a i + b (σ i))) - ∏ i, (a i + b (s i)))).re = 0)
    (hmax : ∀ σ : Equiv.Perm (Fin 4),
      (η * (∏ i, (a i + b (σ i)))).re ≤ (η * (∏ i, (a i + b (s i)))).re) :
    let w (σ : Equiv.Perm (Fin 4)) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    (∑ σ, w σ * (η * (∏ i, (a i + b (σ i)))).re) ≤
      (η * (∏ i, (a i + b (s i)))).re := by
  intro w
  let P (σ : Equiv.Perm (Fin 4)) : ℂ := ∏ i, (a i + b (σ i))
  let D := (diagonal a + U.val * diagonal b * star U.val).det
  let f : ℂ →ₗ[ℝ] ℝ := 𝔒.comp         (LinearMap.mulLeft ℝ η)
  have hh : D ∈ convexHull ℝ (𝒪      P) :=
    det_hull_fin_four_of_collinear hermitian a b U (phase_for_collinear_values P s ν hν hrank)
  have hsub : 𝒪      P ⊆ f ⁻¹' Set.Iic (f (P s)) := by
    rintro _ ⟨σ, rfl⟩
    exact hmax σ
  have hg := convexHull_min hsub ((convex_Iic (f (P s))).linear_preimage f) hh
  change f D ≤ f (P s) at hg
  have hD : D = ∑ σ, w σ • P σ := relative_det_eq_signed_matching_sum U a b
  rw [hD, map_sum] at hg
  change (∑ σ, w σ * f (P σ)) ≤ f (P s)
  simpa only [map_smul, smul_eq_mul] using hg
end DeterminantalFour
end

section
open Matrix
open scoped BigOperators
namespace DeterminantalFour
variable {n : Type*} [Fintype n] [DecidableEq n]
private def shiftedDet (M : Matrix n n ℂ) (d : n → ℝ) : ℂ :=
  (M + diagonal (fun i => (d i : ℂ))).det
private theorem diagonal_midpoint (M : Matrix n n ℂ) (d : n → ℝ) (i : n) (t : ℝ) :
    shiftedDet M (𝒷            d i t) + shiftedDet M (𝒷            d i (-t)) =
      2 * shiftedDet M (𝒷            d i 0) := by
  let N := M + diagonal (fun j => ((𝒷            d i 0 j : ℝ) : ℂ))
  let v (t : ℝ) : n → ℂ := fun j => if j = i then t else 0
  have hM (r : ℝ) : M + diagonal (fun j => ((𝒷            d i r j : ℝ) : ℂ)) =
      N.updateRow i (N i + v r) := by
    ext j k
    by_cases hji : j = i
    · subst j
      by_cases hki : k = i
      · subst k
        simp [N, v, 𝓻                  ]
      · simp [N, v, 𝓻                  , hki, Ne.symm hki]
    · simp [N, v, 𝓻                  , hji, 𝓿                 ]
  have hv : v (-t) = (-1 : ℂ) • v t := by
    ext j
    by_cases hj : j = i <;> simp [v, hj]
  unfold shiftedDet
  change (M + diagonal (fun j => ((𝒷            d i t j : ℝ) : ℂ))).det +
    (M + diagonal (fun j => ((𝒷            d i (-t) j : ℝ) : ℂ))).det = 2 * N.det
  rw [hM t, hM (-t), hv, det_updateRow_add, det_updateRow_add, det_updateRow_smul,
    updateRow_eq_self]
  ring
private theorem shiftedDet_im_eq_zero (M : Matrix n n ℂ) (hM : M.IsHermitian) (d : n → ℝ) :
    (shiftedDet M d).im = 0 := by
  have hD : (M + diagonal (fun i => (d i : ℂ))).IsHermitian :=
    hM.add (isHermitian_diagonal_iff.mpr (fun i => by simp [isSelfAdjoint_iff]))
  have h := congrArg (fun A : Matrix n n ℂ => A.det) hD.eq
  rw [det_conjTranspose, 𝒹            ] at h
  have hi := congrArg 𝔋       h
  simp only [𝓺           ] at hi
  unfold shiftedDet
  linarith
private theorem exists_scalar_shift_det_ne_zero (M : Matrix n n ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ shiftedDet M (fun _ => t) ≠ 0 := by
  let p := (-M).charpoly
  have hnonzero : p ≠ 0 := (-M).charpoly_monic.ne_zero
  let E : Set ℝ := (fun x : ℝ => (x : ℂ)) ⁻¹' {x | p.IsRoot x}
  have hE : E.Finite :=
    𝔧.preimage       𝖖.injOn                     (𝒵                               hnonzero)
  obtain ⟨t, ht, htE⟩ := (Set.Ioo_infinite hε).exists_notMem_finset hE.toFinset
  have hNotRoot : p.eval (t : ℂ) ≠ 0 := by
    intro h
    exact htE (hE.mem_toFinset.mpr h)
  refine ⟨t, ht.1, ht.2, ?_⟩
  simpa [p, Ğ                  , Đ                 , shiftedDet, add_comm] using hNotRoot
theorem exists_small_diagonal_perturb_det_sign
    (M : Matrix n n ℂ) (hM : M.IsHermitian) (hzero : M.det = 0)
    {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : s ≠ 0) :
    ∃ d : n → ℝ, (∀ i, |d i| < ε) ∧
      0 < s * (M + diagonal (fun i => (d i : ℂ))).det.re := by
  by_contra! h
  change ∀ d : n → ℝ, (∀ i, |d i| < ε) → s * (shiftedDet M d).re ≤ 0 at h
  obtain ⟨t, ht, htε, hne⟩ := exists_scalar_shift_det_ne_zero M hε
  have hsmall (x : ℝ) (hx : |x| < ε) (i : n) (S : Finset n) :
      ∀ j, |𝒷            (fun k => if k ∈ S then t else 0) i x j| < ε := by
    intro j
    by_cases hj : j = i
    · simpa [hj] using hx
    · simp only [𝓥                  hj]
      split <;> simp_all [abs_of_pos ht]
  have hvanish (S : Finset n) :
      s * (shiftedDet M (fun i => if i ∈ S then t else 0)).re = 0 := by
    induction S using ń                  with
    | empty => simp [shiftedDet, hzero]
    | insert i S hi ih =>
      let d : n → ℝ := fun j => if j ∈ S then t else 0
      have hD0 : 𝒷            d i 0 = d := by
        funext j
        by_cases hj : j = i <;> simp [𝓥                 , hj, d, hi]
      have hDt : 𝒷            d i t = fun j => if j ∈ insert i S then t else 0 := by
        funext j
        by_cases hj : j = i <;> simp [𝓥                 , hj, d, hi]
      have hp := h (𝒷            d i t) (hsmall t (by simpa [abs_of_pos ht] using htε) i S)
      have hm := h (𝒷            d i (-t))
        (hsmall (-t) (by simpa [abs_of_pos ht] using htε) i S)
      have hmid := congrArg (fun z : ℂ => s * z.re) (diagonal_midpoint M d i t)
      rw [hD0] at hmid
      have hi' : s * (shiftedDet M d).re = 0 := ih
      simp only [𝔂          , 𝒳          , 𝖎            , 𝖞            ,
        zero_mul, sub_zero] at hmid
      rw [← hDt]
      nlinarith only [hmid, hi', hp, hm]
  have hsum : s * (shiftedDet M (fun _ => t)).re = 0 := by
    simpa using hvanish (𝒝        : Finset n)
  exact hne (𝓡        ((mul_eq_zero.mp hsum).resolve_left hs) (shiftedDet_im_eq_zero M hM _))
end DeterminantalFour
end

section
open Matrix Filter
open scoped BigOperators ComplexConjugate Topology
namespace DeterminantalFour
private abbrev FourMatrix := Matrix (Fin 4) (Fin 4) ℂ
private abbrev FourUnitary := unitary FourMatrix
def RealNonzeroExtremaCommuteFour : Prop :=
  ∀ (a b : Fin 4 → ℂ) (U : FourUnitary) (s : ℝ),
    (∀ i, (a i).im = 0) → (∀ i, (b i).im = 0) → s ≠ 0 →
    (diagonal a + U.val * diagonal b * star U.val).det ≠ 0 →
    (∀ V : FourUnitary, s * (diagonal a + V.val * diagonal b * star V.val).det.re ≤
      s * (diagonal a + U.val * diagonal b * star U.val).det.re) →
    Commute (diagonal a) (U.val * diagonal b * star U.val)
theorem hermitian_real_diagonal (a : Fin 4 → ℂ) (ha : ∀ i, (a i).im = 0) :
    (diagonal a).IsHermitian := by
  rw [isHermitian_diagonal_iff]
  intro i
  rw [isSelfAdjoint_iff, 𝒹            ]
  apply 𝓡       
  · simp
  · simp [ha]
theorem hermitian_relative (a b : Fin 4 → ℂ) (ha : ∀ i, (a i).im = 0)
    (hb : ∀ i, (b i).im = 0) (U : FourUnitary) :
    (diagonal a + U.val * diagonal b * star U.val).IsHermitian := by
  apply (hermitian_real_diagonal a ha).add
  have h := 𝔀                                     U.val (hermitian_real_diagonal b hb)
  simpa only [𝒤                        ] using h
private theorem determinant_real_of_hermitian {M : FourMatrix} (hM : M.IsHermitian) :
    M.det.im = 0 := by
  have h := congrArg (fun A : FourMatrix => A.det) hM.eq
  rw [det_conjTranspose, 𝒹            ] at h
  have hi := congrArg 𝔋       h
  simp only [𝓺           ] at hi
  linarith
private theorem unitary_compact : IsCompact (unitary FourMatrix : Set FourMatrix) := by
  have hc : IsCompact ((Metric.closedBall (0 : ℂ) 1).matrix : Set FourMatrix) :=
    (isCompact_closedBall (0 : ℂ) 1).matrix
  refine hc.of_isClosed_subset ?_ ?_
  · have h : (unitary FourMatrix : Set FourMatrix) = {A | A * star A = 1} := by
      ext A
      exact Ĝ                         
    rw [h]
    apply isClosed_eq _ continuous_const
    have hstar : Continuous (fun A : FourMatrix => star A) := by
      simpa only [𝒤                        , id_eq] using
        (continuous_id.matrix_conjTranspose : Continuous (fun A : FourMatrix => (id A).conjTranspose))
    exact continuous_id.mul hstar
  · intro A hA i j
    have hh := congrArg (fun T : FourMatrix => (T i i).re) (Unitary.mul_star_self_of_mem hA)
    have hsum : (∑ k, 𝕑           (A i k)) = 1 := by
      simpa only [𝒰            , 𝒤                        , 𝔟                      , 𝒹            , 𝓎          , 𝕇            , 𝓣             , Ĕ                 , 𝔁          ] using hh
    have hle : 𝕑           (A i j) ≤ 1 := by
      rw [← hsum]
      exact 𝓪                 (fun k _ => 𝖙                  _) (𝒡            j)
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [𝓲                     ] at hle
    nlinarith [norm_nonneg (A i j)]
private theorem exists_max_signed_relative (a b : Fin 4 → ℂ) (s : ℝ) :
    ∃ U : FourUnitary, ∀ V : FourUnitary,
      s * (diagonal a + V.val * diagonal b * star V.val).det.re ≤
        s * (diagonal a + U.val * diagonal b * star U.val).det.re := by
  let f (V : FourMatrix) : ℝ := s * (diagonal a + V * diagonal b * star V).det.re
  have hf : Continuous f := by
    have hstar : Continuous (fun V : FourMatrix => star V) := by
      simpa only [𝒤                        , id_eq] using
        (continuous_id.matrix_conjTranspose : Continuous (fun V : FourMatrix => (id V).conjTranspose))
    have hm : Continuous (fun V : FourMatrix => diagonal a + V * diagonal b * star V) :=
      continuous_const.add ((continuous_id.mul continuous_const).mul hstar)
    exact continuous_const.mul (𝓉.comp                  hm.matrix_det)
  obtain ⟨U, hU, hm⟩ := unitary_compact.exists_isMaxOn
    ⟨1, (1 : FourUnitary).prop⟩ hf.continuousOn
  refine ⟨⟨U, hU⟩, fun V => ?_⟩
  exact hm V.prop
theorem relative_det_eq_matching_of_commute_of_injective (a b : Fin 4 → ℂ)
    (ha : 𝒞               a) (hb : 𝒞               b) (U : FourUnitary)
    (h : Commute (diagonal a) (U.val * diagonal b * star U.val)) :
    ∃ σ : Equiv.Perm (Fin 4), (diagonal a + U.val * diagonal b * star U.val).det =
      ∏ i, (a i + b (σ i)) := by
  let B := U.val * diagonal b * star U.val
  let d (i : Fin 4) := B i i
  have hB : B = diagonal d := by
    ext i j
    by_cases hij : i = j
    · simp [hij, d]
    · have he := congrArg (fun A : FourMatrix => A i j) h.eq
      change (diagonal a * B) i j = (B * diagonal a) i j at he
      rw [𝓜               , 𝓃               ] at he
      have hn : a i - a j ≠ 0 := sub_ne_zero.mpr (fun e => hij (ha e))
      have he' : (a i - a j) * B i j = 0 := by linear_combination he
      simpa [diagonal_apply, hij] using (mul_eq_zero.mp he').resolve_left hn
  have hp : B.charpoly = (diagonal b).charpoly := by
    dsimp [B]
    rw [ħ                       (U.val * diagonal b) (star U.val), ← 𝒯            ,
      Unitary.coe_star_mul_self U, one_mul]
  rw [hB, 𝔦                    , 𝔦                    ] at hp
  have hp' (z : ℂ) : (∏ i, (z - d i)) = ∏ j, (z - b j) := by
    have hz := congrArg (𝕶            z) hp
    simpa only [𝕵                , 𝕴               , 𝔮             , 𝔯             ] using hz
  have hp'' (j : Fin 4) : ∃ i : Fin 4, d i = b j := by
    have hz : (∏ i, (b j - d i)) = 0 := (hp' (b j)).trans
      (𝓬                (𝒡            j) (sub_self _))
    obtain ⟨i, _, hi⟩ := ĸ.mp                      hz
    exact ⟨i, (sub_eq_zero.mp hi).symm⟩
  choose f hf using hp''
  have hf' : 𝒞               f := by
    intro i j hij
    apply hb
    rw [← hf i, ← hf j, hij]
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf')
  have hdp (i : Fin 4) : d i = b (p.symm i) := by
    have he := hf (p.symm i)
    change d (p (p.symm i)) = b (p.symm i) at he
    simpa only [p.apply_symm_apply] using he
  refine ⟨p.symm, ?_⟩
  change (diagonal a + B).det = _
  rw [hB, diagonal_add a d, det_diagonal]
  simp only [hdp]
private theorem no_strict_violation_at_nonzero_maximum (extrema : RealNonzeroExtremaCommuteFour)
    (a b : Fin 4 → ℂ) (ha : ∀ i, (a i).im = 0) (hb : ∀ i, (b i).im = 0)
    (U : FourUnitary) (s : ℝ) (hs : s ≠ 0)
    (hdet : (diagonal a + U.val * diagonal b * star U.val).det ≠ 0)
    (hU : ∀ V : FourUnitary, s * (diagonal a + V.val * diagonal b * star V.val).det.re ≤
      s * (diagonal a + U.val * diagonal b * star U.val).det.re)
    (hstrict : ∀ p : Equiv.Perm (Fin 4), s * (∏ i, (a i + b (p i))).re <
      s * (diagonal a + U.val * diagonal b * star U.val).det.re) : False := by
  by_cases hd : 𝒞               (spectralLabels a b)
  · obtain ⟨ha', hb', _⟩ := (spectralLabels_injective_iff a b).mp hd
    obtain ⟨p, hp⟩ := relative_det_eq_matching_of_commute_of_injective a b ha' hb' U
      (extrema a b U s ha hb hs hdet hU)
    exact (lt_irrefl _) (by simpa only [hp] using hstrict p)
  · have hh := det_hull_of_spectral_collision (𝓶             4) a b 1 U hd
    rw [diagonalSumDet_relative, star_one, one_mul] at hh
    let f := s • 𝔒        
    let z := (diagonal a + U.val * diagonal b * star U.val).det
    have hsubset : 𝒪      (fun p : Equiv.Perm (Fin 4) => ∏ i, (a i + b (p i))) ⊆
        f ⁻¹' Set.Iio (f z) := by
      rintro _ ⟨p, rfl⟩
      exact hstrict p
    have hn := convexHull_min hsubset ((convex_Iio (f z)).linear_preimage f) hh
    exact (lt_irrefl (f z)) hn
theorem realSpectraHullFour_of_nonzero_extrema (extrema : RealNonzeroExtremaCommuteFour) :
    RealSpectraHullFour := by
  intro a b U ha hb
  let D (x : Fin 4 → ℂ) (V : FourUnitary) := (diagonal x + V.val * diagonal b * star V.val).det
  have hD : (D a U).im = 0 := determinant_real_of_hermitian (hermitian_relative a b ha hb U)
  apply matchingHull_of_upper_support a b (D a U)
  intro η
  by_contra! hbad
  let s := η.re
  have hp (p : Equiv.Perm (Fin 4)) : (∏ i, (a i + b (p i))).im = 0 := by
    have heq (i : Fin 4) : a i + b (p i) = (((a i).re + (b (p i)).re : ℝ) : ℂ) := by
      apply 𝓡        <;> simp [ha, hb]
    simp_rw [heq, ← 𝖓               , 𝓴             ]
  have hs : s ≠ 0 := by
    intro hz
    have h := hbad 1
    rw [𝒳          , 𝒳          , hp (1 : Equiv.Perm (Fin 4)), hD] at h
    change η.re = 0 at hz
    simp [hz] at h
  have hstrict (p : Equiv.Perm (Fin 4)) : s * (∏ i, (a i + b (p i))).re < s * (D a U).re := by
    simpa [𝒳          , hp, hD, s] using hbad p
  obtain ⟨V, hV⟩ := exists_max_signed_relative a b s
  have hstrictV (p : Equiv.Perm (Fin 4)) : s * (∏ i, (a i + b (p i))).re < s * (D a V).re :=
    (hstrict p).trans_le (hV U)
  by_cases hz : D a V = 0
  · let A (d : Fin 4 → ℝ) (i : Fin 4) : ℂ := a i + d i
    let f (p : Equiv.Perm (Fin 4)) (d : Fin 4 → ℝ) : ℝ :=
      s * (∏ i, (A d i + b (p i))).re
    have hneg : {d : Fin 4 → ℝ | ∀ p, f p d < 0} ∈ 𝓝 0 := by
      apply 𝒭.2                 
      intro p
      have hc : Continuous (f p) := by
        unfold f A
        fun_prop
      apply (isOpen_lt hc continuous_const).mem_nhds
      simpa [f, A, hz] using hstrictV p
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hneg
    let M := diagonal a + V.val * diagonal b * star V.val
    obtain ⟨d, hd, hpositive⟩ := exists_small_diagonal_perturb_det_sign M
      (hermitian_relative a b ha hb V) hz hε hs
    have hdball : d ∈ Metric.ball 0 ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      simpa only [Pi.zero_apply, 𝕦        , sub_zero] using hd
    have hneg' (p : Equiv.Perm (Fin 4)) : f p d < 0 := hball hdball p
    have hshift : M + diagonal (fun i => (d i : ℂ)) =
        diagonal (A d) + V.val * diagonal b * star V.val := by
      rw [show diagonal (A d) = diagonal a + diagonal (fun i => (d i : ℂ)) from (diagonal_add a (fun i => (d i : ℂ))).symm]
      dsimp [M]
      abel
    rw [hshift] at hpositive
    obtain ⟨W, hW⟩ := exists_max_signed_relative (A d) b s
    have hposW : 0 < s * (D (A d) W).re := hpositive.trans_le (hW V)
    have hnzW : D (A d) W ≠ 0 := by
      intro h
      simp [h] at hposW
    have ha' (i : Fin 4) : (A d i).im = 0 := by simp [A, ha]
    exact no_strict_violation_at_nonzero_maximum extrema (A d) b ha' hb W s hs hnzW hW
      (fun p => (hneg' p).trans hposW)
  · exact no_strict_violation_at_nonzero_maximum extrema a b ha hb V s hs hz hV hstrictV
end DeterminantalFour
end

section
open Matrix
open scoped BigOperators
namespace DeterminantalFour
theorem exists_annihilating_phase_of_noninjective {ι : Type*} (z : ι → ℂ)
    (h : ¬ 𝒞               (fun ν : ℂ => fun i => (ν * z i).re)) :
    ∃ ν : ℂ, ν ≠ 0 ∧ ∀ i, (ν * z i).re = 0 := by
  unfold 𝒞               at h
  push Not at h
  obtain ⟨α, β, he, hn⟩ := h
  refine ⟨α - β, sub_ne_zero.mpr hn, fun i => ?_⟩
  rw [sub_mul, 𝒻          , congrFun he i, sub_self]
theorem normalized_gap_pos_fin_four_of_noninjective (hermitian : RealSpectraHullFour)
    (a b : Fin 4 → ℂ) (U : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (s : Equiv.Perm (Fin 4)) (η : ℂ) (r : ℝ) (hr : r < 0) :
    let P (σ : Equiv.Perm (Fin 4)) : ℂ := ∏ i, (a i + b (σ i))
    let w (σ : Equiv.Perm (Fin 4)) : ℝ :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    let g (σ : Equiv.Perm (Fin 4)) := (η * P s).re - (η * P σ).re
    (¬ 𝒞               (fun ν : ℂ => fun σ => (ν * (P σ - P s)).re)) →
    (∀ σ, 0 ≤ g σ) → 0 < (∑ σ, g σ) →
    0 < (∑ σ, w σ * g σ) - r * (∑ σ, g σ) := by
  intro P w g hrank hfeas hsum
  obtain ⟨ν, hν, hz⟩ := exists_annihilating_phase_of_noninjective (fun σ => P σ - P s) hrank
  have hmax (σ : Equiv.Perm (Fin 4)) : (η * P σ).re ≤ (η * P s).re := sub_nonneg.mp (hfeas σ)
  have hsupport : (∑ σ, w σ * (η * P σ).re) ≤ (η * P s).re :=
    signed_gap_nonneg_fin_four_of_rank_one hermitian a b U s ν η hν hz hmax
  have hw : (∑ σ, w σ) = 1 := by
    have h := relative_det_re_eq_signed_response U (fun _ => 1) (fun _ => 0)
    simp only [diagonal_zero, ę             , Č             , add_zero, diagonal_one,
      det_one, 𝔁          , Ĺ                   , mul_one] at h
    exact h.symm
  have hgap : 0 ≤ ∑ σ, w σ * g σ := by
    simp only [g, mul_sub, 𝒴                  , ← 𝓈          , hw, one_mul]
    exact sub_nonneg.mpr hsupport
  exact sub_pos.mpr (lt_of_lt_of_le (mul_neg_of_neg_of_pos hr hsum) hgap)
end DeterminantalFour
end

section
open Matrix
open scoped BigOperators
namespace DeterminantalFour
theorem realNonzeroExtremaCommuteFour : RealNonzeroExtremaCommuteFour := by
  intro a b U s ha hb hs hdet hmax
  let A := diagonal a
  let B := U.val * diagonal b * star U.val
  have hA : A.IsHermitian := hermitian_real_diagonal a ha
  have hB : B.IsHermitian := by
    simpa only [B, 𝒤                        ] using 𝔀                                     U.val (hermitian_real_diagonal b hb)
  have hleft (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) :
      s * (A + V.val * B * star V.val).det.re ≤ s * (A + B).det.re := by
    have horbit : V.val * B * star V.val = (V * U).val * diagonal b * star (V * U).val := by
      simp only [B, Submonoid.coe_mul, star_mul, 𝒯            ]
    rw [horbit]
    exact hmax (V * U)
  exact commute_of_skew_jacobi_trace_zero A B hA hB hdet
    (skew_jacobi_trace_zero_of_unitary_max A B hA hB s hs hdet hleft)
theorem realSpectraHullFour : RealSpectraHullFour :=
  realSpectraHullFour_of_nonzero_extrema realNonzeroExtremaCommuteFour
theorem normalized_leading_gap_pos_rank_one
    (a b : Fin 4 → ℂ) (U : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (s : Equiv.Perm (Fin 4)) (η : ℂ) (r : ℝ) (hr : r < 0) :
    let P (σ : Equiv.Perm (Fin 4)) : ℂ := ∏ i, (a i + b (σ i))
    let w (σ : Equiv.Perm (Fin 4)) : ℝ :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    let g (σ : Equiv.Perm (Fin 4)) : ℝ := (η * P s).re - (η * P σ).re
    (¬ 𝒞               (fun ν : ℂ => fun σ => (ν * (P σ - P s)).re)) →
    (∀ σ, 0 ≤ g σ) → 0 < (∑ σ, g σ) →
    0 < (∑ σ, w σ * g σ) - r * (∑ σ, g σ) :=
  normalized_gap_pos_fin_four_of_noninjective realSpectraHullFour a b U s η r hr
end DeterminantalFour
end

section
namespace DeterminantalSeven
open Matrix
open scoped BigOperators
private abbrev Perm := Equiv.Perm (Fin 4)
private abbrev Unitary := unitary (Matrix (Fin 4) (Fin 4) ℂ)
private def permMatchingProduct (a b : Fin 4 → ℂ) (σ : Perm) : ℂ := ∏ i, (a i + b (σ i))
private noncomputable def weights (U : Unitary) (σ : Perm) : ℝ :=
  (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
private noncomputable def phaseMap (a b : Fin 4 → ℂ) (s : Perm) : ℂ →ₗ[ℝ] (Perm → ℝ) where
  toFun η σ := (η * permMatchingProduct a b s).re - (η * permMatchingProduct a b σ).re
  map_add' η ν := by
    funext σ
    simp only [add_mul, 𝔂          , Pi.add_apply]
    ring
  map_smul' t η := by
    funext σ
    simp only [RingHom.id_apply, 𝒾             , mul_assoc, 𝒳          , 𝓣             , 𝓴             , zero_mul, sub_zero, Pi.smul_apply, smul_eq_mul]
    ring
private noncomputable def objective (U : Unitary) (r : ℝ) : (Perm → ℝ) →ₗ[ℝ] ℝ where
  toFun g := (∑ σ, weights U σ * g σ) - r * (∑ σ, g σ)
  map_add' g h := by
    simp only [Pi.add_apply, mul_add, 𝒬                  ]
    ring
  map_smul' t g := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    have h : (∑ σ, weights U σ * (t * g σ)) = t * ∑ σ, weights U σ * g σ := by
      rw [𝒧          ]
      exact 𝒣             rfl (fun σ _ => by ring)
    rw [h, ← 𝒧          ]
    ring
private lemma phaseMap_scaled (a b : Fin 4 → ℂ) (s : Perm) (η : ℂ) :
    ∃ a' b' : Fin 4 → ℂ, phaseMap a b s η = phaseMap a' b' s 1 := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq η (by decide : 0 < 4)
  refine ⟨fun i => c * a i, fun i => c * b i, ?_⟩
  have hm (σ : Perm) : permMatchingProduct (fun i => c * a i) (fun i => c * b i) σ =
      η * permMatchingProduct a b σ := by
    simp only [permMatchingProduct, ← mul_add, 𝒲                   , 𝔖             , 𝓷            , 𝓶            , hc]
  funext σ
  change (η * permMatchingProduct a b s).re - (η * permMatchingProduct a b σ).re =
    (1 * permMatchingProduct _ _ s).re - (1 * permMatchingProduct _ _ σ).re
  rw [hm, hm, one_mul, one_mul]
theorem normalized_leading_gap_pos_of_spectral (a b : Fin 4 → ℂ) (U : Unitary)
    (s : Perm) (T : Finset Perm) (r : ℝ) (hr : r < 0)
    (hcontact : ∀ σ ∈ T, permMatchingProduct a b σ = permMatchingProduct a b s)
    (hmore : ∀ a' b' : Fin 4 → ℂ,
      let g := phaseMap a' b' s 1
      (∀ σ, 0 ≤ g σ) → (∀ σ ∈ T, g σ = 0) → 0 < (∑ σ, g σ) → (∃ j ∉ T, g j = 0) →
      0 < objective U r g)
    (η : ℂ) (hfeas : ∀ σ, 0 ≤ phaseMap a b s η σ)
    (hsum : 0 < ∑ σ, phaseMap a b s η σ) : 0 < objective U r (phaseMap a b s η) := by
  by_cases hi : 𝒞               (phaseMap a b s)
  · have hzero (z : ℂ) (σ : Perm) (hσ : σ ∈ T) : phaseMap a b s z σ = 0 := by
      change (_ * permMatchingProduct a b s).re - (_ * permMatchingProduct a b σ).re = 0
      rw [hcontact σ hσ, sub_self]
    have hη : η ≠ 0 := by
      intro he
      simp [he] at hsum
    apply positive_leading_of_extra_contacts T (phaseMap a b s) hi (objective U r) hzero
      _ η hfeas hη
    intro z hp hs hj
    obtain ⟨a', b', he⟩ := phaseMap_scaled a b s z
    have ht : ∀ σ ∈ T, phaseMap a' b' s 1 σ = 0 := by rw [← he]; exact hzero z
    rw [he] at hp hs hj ⊢
    exact hmore a' b' hp ht hs hj
  · have hn : ¬ 𝒞               (fun ν : ℂ => fun σ =>
        (ν * (permMatchingProduct a b σ - permMatchingProduct a b s)).re) := by
      intro h
      apply hi
      intro x y he
      apply h
      funext σ
      change (x * (permMatchingProduct a b σ - permMatchingProduct a b s)).re =
        (y * (permMatchingProduct a b σ - permMatchingProduct a b s)).re
      rw [mul_sub, mul_sub, 𝒻          , 𝒻          ]
      have hs := congrFun he σ
      change (x * permMatchingProduct a b s).re - (x * permMatchingProduct a b σ).re =
        (y * permMatchingProduct a b s).re - (y * permMatchingProduct a b σ).re at hs
      linarith
    exact DeterminantalFour.normalized_leading_gap_pos_rank_one a b U s η r hr hn hfeas hsum
theorem normalized_leading_gap_pos_spectral_sum (a b : Fin 4 → ℂ) (U : Unitary)
    (s : Perm) (T : Finset Perm) (r : ℝ) (hr : r < 0)
    (hcontact : ∀ σ ∈ T, permMatchingProduct a b σ = permMatchingProduct a b s)
    (hmore : ∀ a' b' : Fin 4 → ℂ,
      let g (σ : Perm) := (permMatchingProduct a' b' s).re - (permMatchingProduct a' b' σ).re
      (∀ σ, 0 ≤ g σ) → (∀ σ ∈ T, g σ = 0) → 0 < (∑ σ, g σ) → (∃ j ∉ T, g j = 0) →
      0 < ∑ σ, (weights U σ - r) * g σ)
    (η : ℂ) (hfeas : ∀ σ, 0 ≤ (η * (permMatchingProduct a b s - permMatchingProduct a b σ)).re)
    (hsum : 0 < ∑ σ, (η * (permMatchingProduct a b s - permMatchingProduct a b σ)).re) :
    0 < ∑ σ, (weights U σ - r) * (η * (permMatchingProduct a b s - permMatchingProduct a b σ)).re := by
  have he (θ : ℂ) (u v : Fin 4 → ℂ) (σ : Perm) :
      phaseMap u v s θ σ = (θ * (permMatchingProduct u v s - permMatchingProduct u v σ)).re := by
    change (θ * permMatchingProduct u v s).re - (θ * permMatchingProduct u v σ).re = _
    rw [mul_sub, 𝒻          ]
  have hobj (g : Perm → ℝ) : objective U r g = ∑ σ, (weights U σ - r) * g σ := by
    change (∑ σ, weights U σ * g σ) - r * (∑ σ, g σ) = _
    rw [𝒧          ]
    simp only [sub_mul, 𝒴                  ]
  have hb := normalized_leading_gap_pos_of_spectral a b U s T r hr hcontact
    (fun a' b' hp ht hs hj => by
      rw [hobj]
      simp only [he, one_mul, 𝒻          ] at hp ht hs hj ⊢
      exact hmore a' b' hp ht hs hj)
    η (fun σ => by simpa only [he] using hfeas σ) (by simpa only [he] using hsum)
  simpa only [hobj, he] using hb
end DeterminantalSeven
end

section
namespace DeterminantalSeven
open Set Filter Complex
open scoped Topology
theorem phase_confinement {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {ι : Type*} (P : ℝ × A → ι → ℝ) (L : ℝ × A → ℝ)
    (hP : ∀ i, Continuous (fun z => P z i)) (hL : Continuous L)
    (U : Set A) (hU : IsOpen U)
    (hZero : ∀ x, (∀ i, P (0,x) i = 0) → x ∈ U)
    (hLead : ∀ x, (∀ i, 0 ≤ P (0,x) i) → (∃ i, P (0,x) i ≠ 0) → 0 < L (0,x)) :
    ∃ δ > 0, ∀ r, dist r 0 < δ → ∀ x, (∀ i, 0 ≤ P (r,x) i) → L (r,x) ≤ 0 → x ∈ U := by
  classical
  let B : Set (ℝ × A) := (⋂ i, {z | 0 ≤ P z i}) ∩ {z | L z ≤ 0} ∩ Prod.snd ⁻¹' Uᶜ
  have hB : IsClosed B := (isClosed_iInter (fun i => isClosed_le continuous_const (hP i))).inter
    (isClosed_le hL continuous_const) |>.inter (hU.isClosed_compl.preimage continuous_snd)
  have hpr : IsClosed (Prod.fst '' B) := isClosedMap_fst_of_compactSpace _ hB
  have hz : (0 : ℝ) ∈ (Prod.fst '' B)ᶜ := by
    rintro ⟨⟨r,x⟩, ⟨⟨hP', hL'⟩, hU'⟩, hr⟩
    change r = 0 at hr
    subst r
    apply hU'
    apply hZero
    by_contra! hNot
    exact (not_lt_of_ge hL') (hLead x (fun i => mem_iInter.mp hP' i) hNot)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hpr.isOpen_compl.mem_nhds hz)
  refine ⟨δ, hδ, fun r hr x hp hl => ?_⟩
  by_contra! hx
  exact hball hr ⟨(r,x), ⟨⟨mem_iInter.mpr hp, hl⟩, hx⟩, rfl⟩
theorem real_le_of_frontier {f : ℂ → ℂ} {S : Set ℂ} (hS : Bornology.IsBounded S)
    (hf : DiffContOnCl ℂ f S) {M : ℝ} (hM : ∀ z ∈ frontier S, (f z).re ≤ M)
    {z : ℂ} (hz : z ∈ closure S) : (f z).re ≤ M := by
  have he : DiffContOnCl ℂ (fun z => 𝓳        (f z)) S :=
    𝓯.comp_diffContOnCl                       hf
  have h : ‖𝓳        (f z)‖ ≤ 𝔇     M := 𝓵                                           hS he (fun w hw => by
      simpa only [𝓨            , 𝓭           ] using hM w hw) hz
  simpa only [𝓨            , 𝓭           ] using h
theorem real_le_of_punctured_barriers {D : Set ℂ} (hD : Bornology.IsBounded D)
    (f g : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (closure D ∩ ({0} : Set ℂ)ᶜ))
    (hg : DifferentiableOn ℂ g (closure D ∩ ({0} : Set ℂ)ᶜ))
    (M : ℝ) (hout : ∀ z ∈ frontier D, z ≠ 0 → (f z).re ≤ M)
    (hbar : ∀ z ∈ closure D, z ≠ 0 → 0 ≤ (g z).re)
    (hin : ∀ ε > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ z ∈ closure D, ‖z‖ = δ → (f z).re - ε * (g z).re ≤ M)
    {z : ℂ} (hz : z ∈ D) (hz0 : z ≠ 0) : (f z).re ≤ M := by
  have perturbed (ε : ℝ) (he : 0 < ε) : (f z).re - ε * (g z).re ≤ M := by
    obtain ⟨δ₀, hδ₀, hsmall⟩ := hin ε he
    let δ := min δ₀ ‖z‖ / 2
    have hpos : 0 < δ := half_pos (lt_min hδ₀ (norm_pos_iff.mpr hz0))
    have hδr : δ < min δ₀ ‖z‖ := half_lt_self (lt_min hδ₀ (norm_pos_iff.mpr hz0))
    let V : Set ℂ := D ∩ {q | δ < ‖q‖}
    have hV : Bornology.IsBounded V := hD.subset inter_subset_left
    have hrad : closure V ⊆ {q | δ ≤ ‖q‖} :=
      closure_minimal (by
        intro q hq
        change δ ≤ ‖q‖
        exact le_of_lt hq.2) (isClosed_le continuous_const continuous_norm)
    have hVne : closure V ⊆ ({0} : Set ℂ)ᶜ := by
      intro q hq
      have hq' : 0 < ‖q‖ := lt_of_lt_of_le hpos (hrad hq)
      exact norm_pos_iff.mp hq'
    let H : ℂ → ℂ := fun q => f q - (ε : ℂ) * g q
    have hH : DiffContOnCl ℂ H V := by
      have hsub : closure V ⊆ closure D ∩ ({0} : Set ℂ)ᶜ :=
        subset_inter (closure_mono inter_subset_left) hVne
      exact ((hf.mono hsub).sub ((hg.mono hsub).const_mul _)).diffContOnCl
    have hfront : ∀ q ∈ frontier V, (H q).re ≤ M := by
      intro q hq
      have hcD : q ∈ closure D := closure_mono (inter_subset_left (t := {q : ℂ | δ < ‖q‖}))
        (frontier_subset_closure hq)
      have hq0 : q ≠ 0 := hVne (frontier_subset_closure hq)
      have hrw : (H q).re = (f q).re - ε * (g q).re := by
        simp [H, 𝒳          ]
      rw [hrw]
      rcases frontier_inter_subset D {q : ℂ | δ < ‖q‖} hq with houter | hinner
      · exact (sub_le_self _ (mul_nonneg he.le (hbar q hcD hq0))).trans (hout q houter.1 hq0)
      · have hr : δ = ‖q‖ := frontier_lt_subset_eq continuous_const continuous_norm hinner.2
        exact hsmall δ hpos (hδr.trans_le (min_le_left _ _)) q hcD hr.symm
    have hzV : z ∈ V := ⟨hz, hδr.trans_le (min_le_right _ _)⟩
    have h := real_le_of_frontier hV hH hfront (subset_closure hzV)
    simpa [H, 𝒳          ] using h
  have hSet : IsClosed {ε : ℝ | (f z).re - ε * (g z).re ≤ M} :=
    isClosed_le (continuous_const.sub (continuous_id.mul continuous_const)) continuous_const
  have h0 : (0 : ℝ) ∈ closure (Ioi 0) := by simp [closure_Ioi]
  have h := closure_minimal (show Ioi (0 : ℝ) ⊆ _ from fun ε he =>
    perturbed ε he) hSet h0
  change (f z).re - 0 * (g z).re ≤ M at h
  simpa using h
theorem real_le_of_power_barrier {D : Set ℂ} (hD : Bornology.IsBounded D)
    (f g : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (closure D ∩ ({0} : Set ℂ)ᶜ))
    (hg : DifferentiableOn ℂ g (closure D ∩ ({0} : Set ℂ)ᶜ))
    (M C a : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C) (ha : 0 < a) (m : ℕ)
    (hout : ∀ z ∈ frontier D, z ≠ 0 → (f z).re ≤ M)
    (hfGrowth : ∀ z ∈ closure D, z ≠ 0 → (f z).re ≤ C / ‖z‖ ^ m)
    (hgGrowth : ∀ z ∈ closure D, z ≠ 0 → a / ‖z‖ ^ (m + 1) ≤ (g z).re)
    {z : ℂ} (hz : z ∈ D) (hz0 : z ≠ 0) : (f z).re ≤ M := by
  apply real_le_of_punctured_barriers hD f g hf hg M hout _ _ hz hz0
  · intro w hw hw0
    exact (div_nonneg ha.le (pow_nonneg (norm_nonneg w) _)).trans (hgGrowth w hw hw0)
  · intro ε he
    refine ⟨ε * a / (C + 1), div_pos (mul_pos he ha) (by linarith), ?_⟩
    intro δ hδ hsmall w hw hr
    have hw0 : w ≠ 0 := norm_pos_iff.mp (hr ▸ hδ)
    have hg' := hgGrowth w hw hw0
    have hf' := hfGrowth w hw hw0
    rw [hr] at hg' hf'
    have hδm : 0 < δ ^ m := pow_pos hδ _
    have hδm' : 0 < δ ^ (m + 1) := pow_pos hδ _
    have hcoef : C * δ ≤ ε * a := by
      have h := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hsmall
      nlinarith
    have hcomp : C / δ ^ m ≤ ε * (a / δ ^ (m + 1)) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hδm').mpr
      have hh : C / δ ^ m * δ ^ (m + 1) = C * δ := by
        rw [pow_succ, ← mul_assoc, div_mul_cancel₀ _ hδm.ne']
      rw [hh]
      exact hcoef
    exact (sub_nonpos.mpr (hf'.trans (hcomp.trans (mul_le_mul_of_nonneg_left hg' he.le)))).trans hM
end DeterminantalSeven
end

section
namespace DeterminantalSeven
open Set Filter Complex Metric
open scoped Topology
theorem real_le_of_bounded_part_puncture {D : Set ℂ}
    (hD : Bornology.IsBounded D) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (closure D ∩ ({0} : Set ℂ)ᶜ))
    (B M : ℝ) (hbound : ∀ z ∈ closure D, z ≠ 0 → (f z).re ≤ B)
    (hfront : ∀ z ∈ frontier D, z ≠ 0 → (f z).re ≤ M)
    {z : ℂ} (hz : z ∈ D) (hz0 : z ≠ 0) : (f z).re ≤ M := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hD.closure
  let R := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hnorm (x : ℂ) (hx : x ∈ closure D) : ‖x‖ ≤ R :=
    (hR₀ x hx).trans (le_max_left _ _)
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hN (N : ℕ) : ‖z‖ * 𝔇     ((N : ℝ) * ((f z).re - M)) ≤ R := by
    let K := 𝔇     ((N : ℝ) * (B - M))
    have hK : 0 < K := Real.exp_pos _
    have hK1 : 0 < K + 1 := by positivity
    let δ := min ‖z‖ (R / (K + 1)) / 2
    have hδ₀ : 0 < min ‖z‖ (R / (K + 1)) :=
      lt_min hzpos (div_pos hR hK1)
    have hδ : 0 < δ := half_pos hδ₀
    have hδmin : δ < min ‖z‖ (R / (K + 1)) := half_lt_self hδ₀
    have hδK : δ * K ≤ R := by
      have h := (lt_div_iff₀ hK1).mp (hδmin.trans_le (min_le_right _ _))
      linarith
    let V : Set ℂ := D ∩ {q | δ < ‖q‖}
    have hV : Bornology.IsBounded V := hD.subset inter_subset_left
    have hrad : closure V ⊆ {q | δ ≤ ‖q‖} :=
      closure_minimal (fun _ hq => show δ ≤ ‖_‖ from hq.2.le)
        (isClosed_le continuous_const continuous_norm)
    have hVne : closure V ⊆ ({0} : Set ℂ)ᶜ :=
      fun q hq => norm_pos_iff.mp (hδ.trans_le (hrad hq))
    let G : ℂ → ℂ := fun q => q * 𝓳        ((N : ℂ) * (f q - (M : ℂ)))
    have hdG : DiffContOnCl ℂ G V := by
      have hsub : closure V ⊆ closure D ∩ ({0} : Set ℂ)ᶜ :=
        subset_inter (closure_mono inter_subset_left) hVne
      have hdF := ((hf.mono hsub).sub (differentiableOn_const (c := (M : ℂ)))).const_mul (N : ℂ)
      exact (differentiableOn_id.mul (𝓯.comp_differentiableOn                       hdF)).diffContOnCl
    have hG (q : ℂ) : ‖G q‖ = ‖q‖ * 𝔇     ((N : ℝ) * ((f q).re - M)) := by
      simp [G, 𝓨            , 𝒳          , 𝒻          ]
    have hVfront : ∀ q ∈ frontier V, ‖G q‖ ≤ R := by
      intro q hq
      have hqcl : q ∈ closure V := frontier_subset_closure hq
      have hqD : q ∈ closure D := closure_mono inter_subset_left hqcl
      have hq0 : q ≠ 0 := hVne hqcl
      rw [hG]
      rcases frontier_inter_subset D {q : ℂ | δ < ‖q‖} hq with ho | hi
      · have hsub : 0 ≤ M - (f q).re := sub_nonneg.mpr (hfront q ho.1 hq0)
        have hx : 𝔇     ((N : ℝ) * ((f q).re - M)) ≤ 1 := by
          rw [← 𝕤         ]
          exact 𝓭.mpr            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
        exact (mul_le_of_le_one_right (norm_nonneg q) hx).trans (hnorm q hqD)
      · have hqδ : δ = ‖q‖ := frontier_lt_subset_eq continuous_const continuous_norm hi.2
        rw [← hqδ]
        have hx : 𝔇     ((N : ℝ) * ((f q).re - M)) ≤ K := by
          apply 𝓭.mpr           
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hbound q hqD hq0) _) (by positivity)
        exact (mul_le_mul_of_nonneg_left hx hδ.le).trans hδK
    have hzV : z ∈ V := ⟨hz, hδmin.trans_le (min_le_left _ _)⟩
    have h := 𝓵                                           hV hdG hVfront (subset_closure hzV)
    rwa [hG] at h
  by_contra! hbad
  have he : 1 < 𝔇     ((f z).re - M) := by
    simpa only [𝕤         ] using Real.exp_lt_exp.mpr (sub_pos.mpr hbad)
  obtain ⟨N, hN'⟩ := pow_unbounded_of_one_lt (R / ‖z‖) he
  apply (not_lt_of_ge (hN N))
  simpa only [Real.exp_nat_mul, mul_comm ‖z‖] using (div_lt_iff₀ hzpos).mp hN'
theorem eventually_re_eq_of_isLocalMax {f : ℂ → ℂ} {z : ℂ}
    (hf : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w)
    (hm : IsLocalMax (fun w => (f w).re) z) :
    ∀ᶠ w in 𝓝 z, (f w).re = (f z).re := by
  have hD : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun v => 𝓳        (f v)) w :=
    hf.mono fun w hw => 𝓯.differentiableAt.comp                       w hw
  have hM : IsLocalMax (norm ∘ fun v => 𝓳        (f v)) z :=
    hm.mono (fun w h => by simpa only [𝓚               , 𝓨            , 𝓭           ])
  exact (𝖘                                     hD hM).mono fun w h => by
    simpa only [𝓨            , Real.exp_eq_exp] using h
theorem eventually_re_le_lt_of_puncture_comparison {D : Set ℂ} {R M : ℝ}
    (hR : 0 < R) (f u : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (closure D ∩ closedBall 0 R ∩ ({0} : Set ℂ)ᶜ))
    (hu : DifferentiableOn ℂ u (closedBall 0 R))
    (hbound : ∀ z ∈ closure D ∩ closedBall 0 R, z ≠ 0 → (f z).re ≤ M)
    (hzero : ∀ z ∈ frontier D, z ∈ closedBall 0 R → z ≠ 0 → (f z).re ≤ 0)
    (hunonneg : ∀ z ∈ closedBall 0 R, 0 ≤ (u z).re)
    (houter : ∀ z ∈ closure D, z ∈ sphere 0 R → M ≤ (u z).re)
    (hcenter : (u 0).re < M) :
    ∃ m < M, ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ D → z ≠ 0 → (f z).re ≤ m := by
  let V := D ∩ ball (0 : ℂ) R
  have hV : Bornology.IsBounded V := isBounded_ball.subset inter_subset_right
  have hclD : closure V ⊆ closure D := closure_mono inter_subset_left
  have hclR : closure V ⊆ closedBall (0 : ℂ) R :=
    (closure_mono inter_subset_right).trans closure_ball_subset_closedBall
  have hdiff : DifferentiableOn ℂ (fun z => f z - u z) (closure V ∩ ({0} : Set ℂ)ᶜ) := by
    apply DifferentiableOn.sub
    · exact hf.mono (fun z hz => ⟨⟨hclD hz.1, hclR hz.1⟩, hz.2⟩)
    · exact hu.mono (fun z hz => hclR hz.1)
  have hb : ∀ z ∈ closure V, z ≠ 0 → (f z - u z).re ≤ M := by
    intro z hz hz0
    exact (sub_le_self _ (hunonneg z (hclR hz))).trans (hbound z ⟨hclD hz, hclR hz⟩ hz0)
  have hbdy : ∀ z ∈ frontier V, z ≠ 0 → (f z - u z).re ≤ 0 := by
    intro z hz hz0
    have hc := frontier_subset_closure hz
    rw [𝒻          , sub_nonpos]
    rcases frontier_inter_subset D (ball (0 : ℂ) R) hz with hD | hR'
    · exact (hzero z hD.1 (hclR hc) hz0).trans (hunonneg z (hclR hc))
    · have hs := frontier_ball_subset_sphere hR'.2
      exact (hbound z ⟨hclD hc, hclR hc⟩ hz0).trans (houter z (hclD hc) hs)
  obtain ⟨m, hm0, hmM⟩ := exists_between hcenter
  have hc : ContinuousAt u 0 :=
    (hu.continuousOn 0 (mem_closedBall_self hR.le)).continuousAt (closedBall_mem_nhds _ hR)
  have hc' : ∀ᶠ z in 𝓝 (0 : ℂ), (u z).re < m :=
    (𝓉.continuousAt.comp                  hc).eventually (Iio_mem_nhds hm0)
  have hball : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) R := ball_mem_nhds _ hR
  refine ⟨m, hmM, (hball.and hc').mono ?_⟩
  intro z hz hzD hz0
  have hle := real_le_of_bounded_part_puncture hV (fun z => f z - u z)
    hdiff M 0 hb hbdy (show z ∈ V from ⟨hzD, hz.1⟩) hz0
  exact (sub_nonpos.mp hle).trans hz.2.le
theorem eventually_re_le_lt_of_outer_monomial {D : Set ℂ} {R M a : ℝ}
    (hR : 0 < R) (hM : 0 < M) (ha : 0 < a) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (closure D ∩ closedBall 0 R ∩ ({0} : Set ℂ)ᶜ))
    (hbound : ∀ z ∈ closure D ∩ closedBall 0 R, z ≠ 0 → (f z).re ≤ M)
    (hzero : ∀ z ∈ frontier D, z ∈ closedBall 0 R → z ≠ 0 → (f z).re ≤ 0)
    (c : ℂ) {n : ℕ} (hn : 0 < n)
    (houter : ∀ z ∈ closure D, z ∈ sphere 0 R → a ≤ (c * z ^ n).re) :
    ∃ m < M, ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ D → z ≠ 0 → (f z).re ≤ m := by
  let K := ‖c‖ * R ^ n
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let e := M / (2 * (K + a + 1))
  have heDen : 0 < 2 * (K + a + 1) := by positivity
  have he : 0 < e := div_pos hM heDen
  have hbudget : e * (K + a) ≤ M := by
    dsimp [e]
    rw [div_mul_eq_mul_div, div_le_iff₀ heDen]
    nlinarith [mul_nonneg hM.le hK, mul_nonneg hM.le ha.le]
  let u : ℂ → ℂ := fun z => (M : ℂ) + (e : ℂ) * (c * z ^ n - (a : ℂ))
  have hu : DifferentiableOn ℂ u (closedBall 0 R) :=
    ((differentiable_id.pow n).const_mul c |>.sub_const _ |>.const_mul _ |>.const_add _).differentiableOn
  have hure (z : ℂ) : (u z).re = M + e * ((c * z ^ n).re - a) := by
    simp [u, 𝔂          , 𝒳          , 𝒻          ]
  refine eventually_re_le_lt_of_puncture_comparison hR f u hf hu hbound hzero ?_ ?_ ?_
  · intro z hz
    have hzR : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hz
    have hmin : -K ≤ (c * z ^ n).re := by
      have hnorm : ‖c * z ^ n‖ ≤ K := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR n) (norm_nonneg c)
      exact (neg_le_neg hnorm).trans (abs_le.mp (Ą                     _)).1
    rw [hure]
    have hle := mul_le_mul_of_nonneg_left (sub_le_sub_right hmin a) he.le
    nlinarith only [hle, hbudget]
  · intro z hz hzs
    rw [hure]
    exact le_add_of_nonneg_right (mul_nonneg he.le (sub_nonneg.mpr (houter z hz hzs)))
  · rw [hure, zero_pow hn.ne', mul_zero, 𝓹           ]
    nlinarith only [mul_pos he ha]
theorem neg_sq_re_of_vanishing_leading {d q : ℂ} (hd : d ≠ 0)
    (hq : ‖q‖ = 1) (m : ℕ) (hzero : (q ^ m * d).re = 0) :
    ‖d‖ ^ 2 / 2 < (-((q ^ m * d) ^ 2)).re := by
  let w := q ^ m * d
  have hw : w.re = 0 := hzero
  have hn : ‖w‖ = ‖d‖ := by simp [w, norm_pow, hq]
  have hi : w.im ^ 2 = ‖d‖ ^ 2 := by
    rw [← hn, ← 𝓲                     , 𝖚                , hw]
    ring
  change ‖d‖ ^ 2 / 2 < (-(w ^ 2)).re
  rw [𝕒          , pow_two w, 𝒳          , hw]
  have hp : 0 < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.mpr hd) _
  nlinarith only [hi, hp]
theorem zero_of_compact_punctured_maximum {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    (S : Set X) (hS : IsOpen S) (v : X → ℝ) (hcont : ContinuousOn v S)
    (hpositive : ∀ x ∈ S, 0 ≤ v x) (hzero : ∃ x ∈ S, v x = 0)
    (hbound : ∃ B, ∀ x ∈ S, v x ≤ B)
    (hlocal : ∀ x ∈ S, 0 < v x → (∀ y ∈ S, v y ≤ v x) →
      ∀ᶠ y in 𝓝 x, v y = v x)
    (hmissing : ∀ M > 0, (∀ y ∈ S, v y ≤ M) → ∀ x ∉ S,
      ∃ m < M, ∀ᶠ y in 𝓝 x, y ∈ S → v y ≤ m) :
    ∀ x ∈ S, v x = 0 := by
  obtain ⟨B, hB⟩ := hbound
  obtain ⟨z, hz, hvz⟩ := hzero
  let G : Set (X × ℝ) := {p | p.1 ∈ S ∧ 0 ≤ p.2 ∧ p.2 ≤ v p.1}
  have hg (x : X) (hx : x ∈ S) : (x, v x) ∈ G := ⟨hx, hpositive x hx, le_rfl⟩
  have hsmall : closure G ⊆ (univ : Set X) ×ˢ Icc (0 : ℝ) B := by
    apply closure_minimal _ (isClosed_univ.prod isClosed_Icc)
    intro p hp
    exact ⟨mem_univ _, hp.2.1, hp.2.2.trans (hB p.1 hp.1)⟩
  have hcompact : IsCompact (closure G) :=
    (isCompact_univ.prod isCompact_Icc).of_isClosed_subset isClosed_closure hsmall
  obtain ⟨q, hq, hmax⟩ := hcompact.exists_isMaxOn
    ⟨(z,v z), subset_closure (hg z hz)⟩ continuous_snd.continuousOn
  let M := q.2
  have hmaxS (x : X) (hx : x ∈ S) : v x ≤ M := hmax (subset_closure (hg x hx))
  have hMnonneg : 0 ≤ M := (hpositive z hz).trans (hmaxS z hz)
  by_cases hM : M = 0
  · exact fun x hx => le_antisymm ((hmaxS x hx).trans_eq hM) (hpositive x hx)
  have hMpos : 0 < M := lt_of_le_of_ne hMnonneg (Ne.symm hM)
  have no_bound (x : X) (hx : (x,M) ∈ closure G) (m : ℝ) (hm : m < M)
      (h : ∀ᶠ y in 𝓝 x, y ∈ S → v y ≤ m) : False := by
    have hf : Tendsto (Prod.fst : X × ℝ → X) (𝓝 (x,M)) (𝓝 x) :=
      continuous_fst.continuousAt
    have hs : Tendsto (Prod.snd : X × ℝ → ℝ) (𝓝 (x,M)) (𝓝 M) :=
      continuous_snd.continuousAt
    have hfst : ∀ᶠ p : X × ℝ in 𝓝 (x,M), p.1 ∈ S → v p.1 ≤ m :=
      hf.eventually h
    have hsnd : ∀ᶠ p : X × ℝ in 𝓝 (x,M), m < p.2 :=
      hs.eventually (Ioi_mem_nhds hm)
    have ht := hfst.and hsnd
    obtain ⟨p, hp, hpG⟩ := (mem_closure_iff_nhds.mp hx) _ ht
    exact (not_lt_of_ge (hpG.2.2.trans (hp.1 hpG.1))) hp.2
  let A : Set X := {x | (x,M) ∈ closure G}
  have hA (x : X) (hx : x ∈ A) : x ∈ S ∧ v x = M := by
    have hxs : x ∈ S := by
      by_contra hnot
      obtain ⟨m, hm, h⟩ := hmissing M hMpos hmaxS x hnot
      exact no_bound x hx m hm h
    refine ⟨hxs, le_antisymm (hmaxS x hxs) ?_⟩
    by_contra! hlt
    obtain ⟨m, hltm, hm⟩ := exists_between hlt
    have hev := (hcont.continuousAt (hS.mem_nhds hxs)).eventually (Iio_mem_nhds hltm)
    exact no_bound x hx m hm (hev.mono (fun _ hy _ => hy.le))
  have hAclosed : IsClosed A := isClosed_closure.preimage (continuous_id.prodMk continuous_const)
  have hAopen : IsOpen A := isOpen_iff_mem_nhds.mpr fun x hx => by
    obtain ⟨hxs, hEq⟩ := hA x hx
    have hn := hlocal x hxs (hEq ▸ hMpos) (fun y hy => (hmaxS y hy).trans_eq hEq.symm)
    have hNs : ∀ᶠ y in 𝓝 x, y ∈ S := hS.mem_nhds hxs
    exact (hNs.and hn).mono fun y hy =>
      (hy.2.trans hEq) ▸ subset_closure (hg y hy.1)
  have hall : A = univ := IsClopen.eq_univ ⟨hAclosed, hAopen⟩ ⟨q.1, hq⟩
  have ht := (hA z (hall.symm ▸ mem_univ z)).2
  exact (hM (ht.symm.trans hvz)).elim
end DeterminantalSeven
end

section
namespace DeterminantalSeven
open Set Filter Complex Metric
open scoped Topology
private lemma unit_reciprocal_re {q : ℂ} (hq : ‖q‖ = 1) (c : ℂ) (n : ℕ) :
    (c / q ^ n).re = (star c * q ^ n).re := by
  have hnorm : normSq q = 1 := by rw [normSq_eq_norm_sq, hq, one_pow]
  have hinv : q⁻¹ = star q := by simp [𝖝           , hnorm]
  rw [div_eq_mul_inv, ← inv_pow, hinv]
  simpa [star_mul, star_pow, 𝒹            , map_mul, map_pow] using
    (ă              (star c * q ^ n))
theorem positive_corrections_of_cancelled_phase {d q : ℂ} (hd : d ≠ 0)
    (hq : ‖q‖ = 1) (m : ℕ) (hzero : (d / q ^ m).re = 0) :
    ‖d‖ ^ 2 / 2 < (-(d ^ 2) / q ^ (m + m)).re ∧
    ‖d‖ ^ 2 / 2 < (star (-(d ^ 2)) * q ^ (m + m)).re := by
  have hi : ‖q⁻¹‖ = 1 := by simp [hq]
  have he : (q⁻¹) ^ m * d = d / q ^ m := by rw [inv_pow, div_eq_mul_inv, mul_comm]
  have hsq : -(((q⁻¹) ^ m * d) ^ 2) = -(d ^ 2) / q ^ (m + m) := by
    rw [he, div_pow, neg_div, ← pow_mul, Nat.mul_two]
  have h := neg_sq_re_of_vanishing_leading hd hi m (he.symm ▸ hzero)
  rw [hsq] at h
  exact ⟨h, (unit_reciprocal_re hq _ _).symm ▸ h⟩
theorem cancelled_phase_confinement {ι : Type*} (P : ℝ × sphere (0 : ℂ) 1 → ι → ℝ)
    (L : ℝ × sphere (0 : ℂ) 1 → ℝ) (hP : ∀ i, Continuous (fun z => P z i))
    (hL : Continuous L) {d : ℂ} (hd : d ≠ 0) (m : ℕ)
    (hZero : ∀ q, (∀ i, P (0, q) i = 0) → (d / (q : ℂ) ^ m).re = 0)
    (hLead : ∀ q, (∀ i, 0 ≤ P (0, q) i) → (∃ i, P (0, q) i ≠ 0) → 0 < L (0, q)) :
    ∃ δ > 0, ∀ r, dist r 0 < δ → ∀ q, (∀ i, 0 ≤ P (r, q) i) → L (r, q) ≤ 0 →
      ‖d‖ ^ 2 / 2 < (-(d ^ 2) / (q : ℂ) ^ (m + m)).re ∧
      ‖d‖ ^ 2 / 2 < (star (-(d ^ 2)) * (q : ℂ) ^ (m + m)).re := by
  let U : Set (sphere (0 : ℂ) 1) :=
    {q | ‖d‖ ^ 2 / 2 < (star (-(d ^ 2)) * (q : ℂ) ^ (m + m)).re}
  have hc : Continuous (fun q : sphere (0 : ℂ) 1 =>
      (star (-(d ^ 2)) * (q : ℂ) ^ (m + m)).re) := by fun_prop
  have hU : IsOpen U := isOpen_lt continuous_const hc
  have hunit (q : sphere (0 : ℂ) 1) : ‖(q : ℂ)‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using q.property
  have : CompactSpace (sphere (0 : ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨δ, hδ, hp⟩ := phase_confinement P L hP hL U hU (fun q h =>
    (positive_corrections_of_cancelled_phase hd (hunit q) m (hZero q h)).2) hLead
  refine ⟨δ, hδ, fun r hr q hq1 hl => ?_⟩
  have h : ‖d‖ ^ 2 / 2 < (star (-(d ^ 2)) * (q : ℂ) ^ (m + m)).re := hp r hr q hq1 hl
  exact ⟨(unit_reciprocal_re (hunit q) _ _).symm ▸ h, h⟩
theorem real_le_near_pole_of_phase {D : Set ℂ} {R C a : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) (hC : 0 ≤ C) (ha : 0 < a)
    (f : ℂ → ℂ) (c : ℂ) {m n : ℕ} (hmn : m < n)
    (hf : DifferentiableOn ℂ f (closure D ∩ closedBall 0 R ∩ ({0} : Set ℂ)ᶜ))
    (hboundary : ∀ z ∈ frontier D, z ∈ closedBall 0 R → z ≠ 0 → (f z).re ≤ 0)
    (hgrowth : ∀ z ∈ closure D ∩ closedBall 0 R, z ≠ 0 → (f z).re ≤ C / ‖z‖ ^ m)
    (hphase : ∀ z ∈ closure D ∩ closedBall 0 R, z ≠ 0 →
      a ≤ (c / (z / (‖z‖ : ℂ)) ^ n).re) :
    ∀ z ∈ D ∩ ball 0 R, z ≠ 0 → (f z).re ≤ C / R ^ m := by
  let V := D ∩ ball (0 : ℂ) R
  have hclD : closure V ⊆ closure D := closure_mono inter_subset_left
  have hclR : closure V ⊆ closedBall (0 : ℂ) R :=
    (closure_mono inter_subset_right).trans closure_ball_subset_closedBall
  have hsubset : closure V ⊆ closure D ∩ closedBall 0 R := fun z hz => ⟨hclD hz, hclR hz⟩
  have hV : Bornology.IsBounded V := isBounded_ball.subset inter_subset_right
  let g : ℂ → ℂ := fun z => c / z ^ n
  have hg : DifferentiableOn ℂ g (closure V ∩ ({0} : Set ℂ)ᶜ) := by
    apply DifferentiableOn.div (differentiableOn_const c) (differentiableOn_id.pow _)
    exact fun z hz => pow_ne_zero _ hz.2
  have Mnonneg : 0 ≤ C / R ^ m := div_nonneg hC (pow_nonneg hR.le _)
  intro z hz hz0
  refine real_le_of_power_barrier hV f g (hf.mono (inter_subset_inter_left _ hsubset))
    hg (C / R ^ m) C a Mnonneg hC ha m ?_ (fun w hw => hgrowth w (hsubset hw)) ?_ hz hz0
  · intro w hw hw0
    have hwcl := frontier_subset_closure hw
    rcases frontier_inter_subset D (ball (0 : ℂ) R) hw with hD | hB
    · exact (hboundary w hD.1 (hclR hwcl) hw0).trans Mnonneg
    · have hnorm : ‖w‖ = R := by
        simpa only [mem_sphere, dist_zero_right] using frontier_ball_subset_sphere hB.2
      simpa only [hnorm] using hgrowth w (hsubset hwcl) hw0
  · intro w hw hw0
    have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hr1 : ‖w‖ ≤ 1 :=
      (show ‖w‖ ≤ R by simpa only [mem_closedBall, dist_zero_right] using hclR hw).trans hR1
    have hden : ‖w‖ ^ n ≤ ‖w‖ ^ (m + 1) := by
      have he : n = (m + 1) + (n - (m + 1)) := by omega
      conv_lhs => rw [he, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hr.le _) (pow_le_one₀ hr.le hr1)
    have hrad : a / ‖w‖ ^ n ≤ (g w).re := by
      have hn : (‖w‖ : ℂ) ≠ 0 := 𝒺.mpr                   hr.ne'
      have he : c / w ^ n =
          (c / (w / (‖w‖ : ℂ)) ^ n) / ((‖w‖ ^ n : ℝ) : ℂ) := by
        push_cast
        rw [div_pow]
        field_simp [pow_ne_zero n hn, pow_ne_zero n hw0]
      rw [show g w = c / w ^ n from rfl, he, ā                   ]
      exact div_le_div_of_nonneg_right (hphase w (hsubset hw) hw0) (pow_nonneg hr.le _)
    exact (div_le_div_of_nonneg_left ha.le (pow_pos hr _) hden).trans hrad
theorem strict_drop_at_confined_pole {D : Set ℂ} {R M a : ℝ}
    (hR : 0 < R) (hM : 0 < M) (ha : 0 < a) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (closure D ∩ closedBall 0 R ∩ ({0} : Set ℂ)ᶜ))
    (hbound : ∀ z ∈ closure D ∩ closedBall 0 R, z ≠ 0 → (f z).re ≤ M)
    (hboundary : ∀ z ∈ frontier D, z ∈ closedBall 0 R → z ≠ 0 → (f z).re ≤ 0)
    (c : ℂ) {n : ℕ} (hn : 0 < n)
    (hphase : ∀ z ∈ closure D, z ∈ sphere 0 R →
      a ≤ (c / (z / (‖z‖ : ℂ)) ^ n).re) :
    ∃ m < M, ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ D → z ≠ 0 → (f z).re ≤ m := by
  refine eventually_re_le_lt_of_outer_monomial hR hM (mul_pos ha (pow_pos hR n))
    f hf hbound hboundary (star c) hn ?_
  intro z hz hzs
  have hzr : ‖z‖ = R := by simpa only [mem_sphere, dist_zero_right] using hzs
  have hzn : ‖z‖ ≠ 0 := hzr.trans_ne hR.ne'
  let q : ℂ := z / (‖z‖ : ℂ)
  have hq : ‖q‖ = 1 := by simp [q, hzn]
  have h : a ≤ (star c * q ^ n).re := (unit_reciprocal_re hq c n) ▸ hphase z hz hzs
  have hq' : z = q * (R : ℂ) := by
    rw [← hzr]
    exact (div_mul_cancel₀ z (𝒺.mpr                   hzn)).symm
  conv_rhs => rw [hq', mul_pow, ← mul_assoc]
  rw [← 𝔾              ]
  simpa only [𝒳          , 𝓣             , 𝓴             , mul_zero, sub_zero] using
    mul_le_mul_of_nonneg_right h (pow_nonneg hR.le n)
end DeterminantalSeven
end

section
namespace DeterminantalSeven
open Set Filter Metric
open scoped Topology
variable {X : Type*} [TopologicalSpace X]
private theorem uniform_bound_of_locally_bounded [CompactSpace X] (S : Set X) (v : X → ℝ)
    (h : ∀ x : X, ∃ B : ℝ, ∀ᶠ y in 𝓝 x, y ∈ S → v y ≤ B) :
    ∃ B : ℝ, ∀ x ∈ S, v x ≤ B := by
  classical
  choose B hB using h
  obtain ⟨t, ht⟩ := finite_cover_nhds (U := fun x => {y | y ∈ S → v y ≤ B x}) hB
  have hfinite : (B '' (↑t : Set X)).Finite := t.finite_toSet.image _
  obtain ⟨M, hM⟩ := hfinite.bddAbove
  refine ⟨M, fun y hy => ?_⟩
  have hy' : y ∈ ⋃ x ∈ t, {z | z ∈ S → v z ≤ B x} := by
    rw [ht]
    exact mem_univ _
  obtain ⟨x, hx⟩ := mem_iUnion.mp hy'
  obtain ⟨hxt, hx⟩ := mem_iUnion.mp hx
  exact (hx hy).trans (hM ⟨x, hxt, rfl⟩)
private theorem transfer_chart_bound (S : Set X) (v : X → ℝ)
    {e : OpenPartialHomeomorph ℂ X} (he : 0 ∈ e.source) {B : ℝ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), e z ∈ S → v (e z) ≤ B) :
    ∀ᶠ y in 𝓝 (e 0), y ∈ S → v y ≤ B :=
  (e.eventually_nhds (fun y => y ∈ S → v y ≤ B) he).mpr h
structure SupportPoleChart (S : Set X) (v : X → ℝ) (x : X) where
  chart : OpenPartialHomeomorph ℂ X
  center_mem : 0 ∈ chart.source
  center_eq : chart 0 = x
  region : Set ℂ
  f : ℂ → ℂ
  radius : ℝ
  radius_pos : 0 < radius
  radius_le_one : radius ≤ 1
  coefficient : ℂ
  power : ℕ
  order : ℕ
  higher : order < power
  phaseBound : ℝ
  phaseBound_pos : 0 < phaseBound
  growthBound : ℝ
  growthBound_nonneg : 0 ≤ growthBound
  holomorphic : DifferentiableOn ℂ f (closure region ∩ closedBall 0 radius ∩ ({0} : Set ℂ)ᶜ)
  boundary : ∀ z ∈ frontier region, z ∈ closedBall 0 radius → z ≠ 0 → (f z).re ≤ 0
  growth : ∀ z ∈ closure region ∩ closedBall 0 radius, z ≠ 0 →
    (f z).re ≤ growthBound / ‖z‖ ^ order
  confined : ∀ z ∈ closure region ∩ closedBall 0 radius, z ≠ 0 →
    phaseBound ≤ (coefficient / (z / (‖z‖ : ℂ)) ^ power).re
  dominate : ∀ z ∈ closure region ∩ closedBall 0 radius, z ≠ 0 →
    ∃ y ∈ S, (f z).re ≤ v y
  active : ∀ᶠ z in 𝓝 (0 : ℂ), chart z ∈ S → v (chart z) ≠ 0 →
    z ∈ region ∧ z ≠ 0 ∧ v (chart z) = (f z).re
theorem SupportPoleChart.locally_bounded {S : Set X} {v : X → ℝ} {x : X}
    (p : SupportPoleChart S v x) : ∃ B : ℝ, ∀ᶠ y in 𝓝 x, y ∈ S → v y ≤ B := by
  let B := max 0 (p.growthBound / p.radius ^ p.order)
  refine ⟨B, ?_⟩
  have hchart : (∀ᶠ y in 𝓝 (p.chart 0), y ∈ S → v y ≤ B) := by
    apply transfer_chart_bound S v p.center_mem
    have hb := real_le_near_pole_of_phase p.radius_pos p.radius_le_one p.growthBound_nonneg
      p.phaseBound_pos p.f p.coefficient p.higher p.holomorphic p.boundary p.growth p.confined
    exact (p.active.and (ball_mem_nhds (0 : ℂ) p.radius_pos)).mono fun z hz hzS => by
      by_cases h : v (p.chart z) = 0
      · exact h.trans_le (le_max_left _ _)
      obtain ⟨hzD, hz0, hval⟩ := hz.1 hzS h
      exact hval.trans_le ((hb z ⟨hzD, hz.2⟩ hz0).trans (le_max_right _ _))
  simpa only [p.center_eq] using hchart
theorem SupportPoleChart.strict_drop {S : Set X} {v : X → ℝ} {x : X}
    (p : SupportPoleChart S v x) {M : ℝ} (hM : 0 < M) (hbound : ∀ y ∈ S, v y ≤ M) :
    ∃ B < M, ∀ᶠ y in 𝓝 x, y ∈ S → v y ≤ B := by
  have hb (z : ℂ) (hz : z ∈ closure p.region ∩ closedBall 0 p.radius) (hz0 : z ≠ 0) :
      (p.f z).re ≤ M := by
    obtain ⟨y, hy, hle⟩ := p.dominate z hz hz0
    exact hle.trans (hbound y hy)
  have houter (z : ℂ) (hz : z ∈ closure p.region) (hr : z ∈ sphere 0 p.radius) :
      p.phaseBound ≤ (p.coefficient / (z / (‖z‖ : ℂ)) ^ p.power).re := by
    have hz0 : z ≠ 0 := by
      intro he
      subst z
      exact p.radius_pos.ne' ((dist_self _).symm.trans hr).symm
    exact p.confined z ⟨hz, sphere_subset_closedBall hr⟩ hz0
  obtain ⟨m, hm, hsmall⟩ := strict_drop_at_confined_pole p.radius_pos hM p.phaseBound_pos
    p.f p.holomorphic hb p.boundary p.coefficient ((𝕫        _).trans_lt p.higher) houter
  refine ⟨max 0 m, max_lt hM hm, ?_⟩
  rw [← p.center_eq]
  apply transfer_chart_bound S v p.center_mem
  exact (p.active.and hsmall).mono fun z hz hzS => by
    by_cases h : v (p.chart z) = 0
    · exact h.trans_le (le_max_left _ _)
    obtain ⟨hzD, hz0, hval⟩ := hz.1 hzS h
    exact hval.trans_le ((hz.2 hzD hz0).trans (le_max_right _ _))
private lemma exists_nonpositive_phase (c : ℂ) {n : ℕ} (hn : 0 < n) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ (c / q ^ n).re ≤ 0 := by
  by_cases hc : c = 0
  · exact ⟨1, norm_one, by simp [hc]⟩
  have hr : (‖c‖ : ℂ) ≠ 0 := 𝒺.mpr                   (norm_ne_zero_iff.mpr hc)
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (-(c / (‖c‖ : ℂ))) hn
  have hqn : ‖q‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
    rw [← norm_pow, hq]
    simp [norm_ne_zero_iff.mpr hc]
  have hval : c / q ^ n = -(‖c‖ : ℂ) := by
    rw [hq]
    field_simp [hc, hr]
  exact ⟨q, hqn, by simp [hval]⟩
theorem SupportPoleChart.exists_zero {S : Set X} {v : X → ℝ} {x : X}
    (p : SupportPoleChart S v x)
    (hisolated : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → p.chart z ∈ S) :
    ∃ y ∈ S, v y = 0 := by
  obtain ⟨q, hq, hneg⟩ := exists_nonpositive_phase p.coefficient
    ((𝕫        _).trans_lt p.higher)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (p.active.and hisolated)
  let r : ℝ := min δ p.radius / 2
  have hr : 0 < r := half_pos (lt_min hδ p.radius_pos)
  have hhalf : r < min δ p.radius := half_lt_self (lt_min hδ p.radius_pos)
  let z : ℂ := (r : ℂ) * q
  have hz : ‖z‖ = r := by simp [z, hq, abs_of_pos hr]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne hr.ne')
  have hsmall : z ∈ ball 0 δ := by
    simpa only [mem_ball, dist_zero_right, hz] using hhalf.trans_le (min_le_left δ p.radius)
  have hclosed : z ∈ closedBall 0 p.radius := by
    simpa only [mem_closedBall, dist_zero_right, hz] using
      hhalf.le.trans (min_le_right δ p.radius)
  have hS := (hball hsmall).2 hz0
  refine ⟨p.chart z, hS, ?_⟩
  by_contra hpos
  have hzD := ((hball hsmall).1 hS hpos).1
  have hconf := p.confined z ⟨subset_closure hzD, hclosed⟩ hz0
  have hphase : z / (‖z‖ : ℂ) = q := by
    rw [hz]
    exact mul_div_cancel_left₀ q (𝒺.mpr                   hr.ne')
  rw [hphase] at hconf
  exact (not_lt_of_ge (hconf.trans hneg)) p.phaseBound_pos
theorem no_persistent_violation_on_compact_curve [CompactSpace X] [ConnectedSpace X]
    (S : Set X) (hS : IsOpen S) (v : X → ℝ) (hcont : ContinuousOn v S)
    (hpos : ∀ x ∈ S, 0 ≤ v x) (hzero : ∃ x ∈ S, v x = 0)
    (hregular : ∀ x ∈ S, 0 < v x → ∃ (e : OpenPartialHomeomorph ℂ X) (f : ℂ → ℂ),
      0 ∈ e.source ∧ e 0 = x ∧ (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ f z) ∧
      (∀ᶠ z in 𝓝 0, v (e z) = (f z).re))
    (hpole : ∀ x ∉ S, Nonempty (SupportPoleChart S v x)) : ∀ x ∈ S, v x = 0 := by
  have hbound : ∃ B : ℝ, ∀ x ∈ S, v x ≤ B := by
    apply uniform_bound_of_locally_bounded S v
    intro x
    by_cases hx : x ∈ S
    · have he := (hcont.continuousAt (hS.mem_nhds hx)).eventually (Iio_mem_nhds (lt_add_one (v x)))
      exact ⟨v x + 1, he.mono fun _ h _ => h.le⟩
    · exact (hpole x hx).some.locally_bounded
  apply zero_of_compact_punctured_maximum S hS v hcont hpos hzero hbound
  · intro x hx hxp hle
    obtain ⟨e, f, he, hex, hf, hval⟩ := hregular x hx hxp
    have hval0 := hval.self_of_nhds
    have heS : ∀ᶠ z in 𝓝 (0 : ℂ), e z ∈ S :=
      (e.continuousAt he).eventually (hS.mem_nhds (hex.symm ▸ hx))
    have hfmax : IsLocalMax (fun z => (f z).re) 0 :=
      (heS.and hval).mono fun z hz => calc
        (f z).re = v (e z) := hz.2.symm
        _ ≤ v x := hle (e z) hz.1
        _ = (f 0).re := hex ▸ hval0
    have hconst := eventually_re_eq_of_isLocalMax hf hfmax
    rw [← hex]
    exact (e.eventually_nhds (fun y => v y = v (e 0)) he).mpr <|
      (hconst.and hval).mono fun _ hz => hz.2.trans (hz.1.trans hval0.symm)
  · intro M hM hbound x hx
    exact (hpole x hx).some.strict_drop hM hbound
end DeterminantalSeven
end

section
namespace DeterminantalSeven
open Filter Set Metric
open scoped Topology BigOperators
theorem confined_near_laurent_profile {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (m : ℕ) (g G : ι → ℂ → ℂ) (i₀ : ι)
    (hG : ∀ i, AnalyticAt ℂ (G i) 0) (hd : G i₀ 0 ≠ 0)
    (he : ∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ^ m * g i z = G i z)
    (hLead : ∀ q : ℂ, ‖q‖ = 1 → (∀ i, 0 ≤ (G i 0 / q ^ m).re) →
      (∃ i, (G i 0 / q ^ m).re ≠ 0) → 0 < ∑ i, w i * (G i 0 / q ^ m).re) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), (∀ i, 0 ≤ (g i z).re) →
      (∑ i, w i * (g i z).re) ≤ 0 →
      ‖G i₀ 0‖ ^ 2 / 2 < (-(G i₀ 0 ^ 2) / (z / (‖z‖ : ℂ)) ^ (m + m)).re := by
  have hLoc : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, DifferentiableAt ℂ (G i) z :=
    𝒭.mpr                  fun i => 𝓆.mp                                               (hG i)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hLoc
  let A := sphere (0 : ℂ) 1
  let rcap (r : ℝ) := max 0 (min r (R / 2))
  let χ (p : ℝ × A) : ℂ := (rcap p.1 : ℂ) * (p.2 : ℂ)
  have hunit (q : A) : ‖(q : ℂ)‖ = 1 := by
    simpa only [A, mem_sphere, dist_zero_right] using q.property
  have hq0 (q : A) : (q : ℂ) ≠ 0 := norm_ne_zero_iff.mp ((hunit q).trans_ne one_ne_zero)
  have hrcap (r : ℝ) : 0 ≤ rcap r := le_max_left _ _
  have hχ : Continuous χ := by
    dsimp [χ, rcap]
    fun_prop
  have hχball (p : ℝ × A) : χ p ∈ ball (0 : ℂ) R := by
    have hr' : rcap p.1 ≤ R / 2 := max_le (half_pos hR).le (min_le_right _ _)
    have hn : ‖χ p‖ = rcap p.1 := by simp [χ, hunit, abs_of_nonneg (hrcap _)]
    rw [mem_ball, dist_zero_right, hn]
    exact hr'.trans_lt (half_lt_self hR)
  let P (p : ℝ × A) (i : ι) : ℝ := (G i (χ p) / (p.2 : ℂ) ^ m).re
  let L (p : ℝ × A) : ℝ := ∑ i, w i * P p i
  have hP (i : ι) : Continuous (fun p => P p i) := by
    have hG' : ContinuousOn (G i) (ball (0 : ℂ) R) :=
      (show DifferentiableOn ℂ (G i) (ball (0 : ℂ) R) from
        fun _ hz => (hball hz i).differentiableWithinAt).continuousOn
    have ht : Continuous (fun p => G i (χ p)) := hG'.comp_continuous hχ hχball
    exact 𝓉.comp                  (ht.div (by fun_prop) (fun p => pow_ne_zero _ (hq0 p.2)))
  have hL : Continuous L := by fun_prop
  have h0 (i : ι) (q : A) : P (0, q) i = (G i 0 / (q : ℂ) ^ m).re := by
    simp [P, χ, rcap, min_eq_left (half_pos hR).le]
  obtain ⟨δ, hδ, hconf⟩ := cancelled_phase_confinement P L hP hL hd m
    (fun q hz => (h0 i₀ q).symm.trans (hz i₀))
    (fun q hpos hnonzero => by
      have hP0 : ∀ i, 0 ≤ (G i 0 / (q : ℂ) ^ m).re := fun i => (h0 i q) ▸ hpos i
      obtain ⟨i, hi⟩ := hnonzero
      simpa only [L, h0] using hLead q (hunit q) hP0 ⟨i, (h0 i q) ▸ hi⟩)
  have hsmall' : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) (min δ (R / 2)) :=
    ball_mem_nhds 0 (lt_min hδ (half_pos hR))
  have hsmall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ < min δ (R / 2) :=
    (hsmall'.filter_mono nhdsWithin_le_nhds).mono fun _ h => by
      simpa only [mem_ball, dist_zero_right] using h
  filter_upwards [hsmall, self_mem_nhdsWithin, 𝒭.mpr                  he] with z hz hz0 hez
  intro hnonneg hle
  have hz' : z ≠ 0 := by simpa using hz0
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz'
  have hrC : (‖z‖ : ℂ) ≠ 0 := 𝒺.mpr                   hr.ne'
  let q : A := ⟨z / (‖z‖ : ℂ), by
    have hn : ‖z / (‖z‖ : ℂ)‖ = 1 := by simp [hr.ne']
    simpa only [A, mem_sphere, dist_zero_right] using hn⟩
  have hrc : rcap ‖z‖ = ‖z‖ := by
    simp [rcap, min_eq_left ((lt_min_iff.mp hz).2.le), hr.le]
  have hχz : χ (‖z‖, q) = z := by
    change (rcap ‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z
    rw [hrc, ← mul_div_assoc, mul_comm (‖z‖ : ℂ), mul_div_cancel_right₀ _ hrC]
  have hPr (i : ι) : P (‖z‖, q) i = ‖z‖ ^ m * (g i z).re := by
    change (G i (χ (‖z‖, q)) / (z / (‖z‖ : ℂ)) ^ m).re = _
    rw [hχz, ← hez i, div_pow]
    have hdiv : z ^ m * g i z / (z ^ m / (‖z‖ : ℂ) ^ m) = (‖z‖ : ℂ) ^ m * g i z := by
      field_simp [pow_ne_zero m hz', pow_ne_zero m hrC]
    rw [hdiv, ← 𝔾              , 𝖍                 ]
  have hrδ : dist ‖z‖ 0 < δ := by simpa [𝕦        , abs_of_pos hr] using (lt_min_iff.mp hz).1
  have hsum : L (‖z‖, q) ≤ 0 := by
    have heq : L (‖z‖, q) = ‖z‖ ^ m * ∑ i, w i * (g i z).re := by
      change (∑ i, w i * P (‖z‖, q) i) = _
      rw [𝒧          ]
      exact 𝒣             rfl (fun i _ => by rw [hPr]; ring)
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr.le _) hle
  exact (hconf ‖z‖ hrδ q (fun i => by rw [hPr]; exact mul_nonneg (pow_nonneg hr.le _) (hnonneg i)) hsum).1
end DeterminantalSeven
end

section
namespace DeterminantalSeven
open Set Filter Metric
open scoped Topology BigOperators
variable {X ι : Type*} [TopologicalSpace X] [Fintype ι]
def weightedGap (w : ι → ℝ) (x : ι → ℂ) : ℂ := ∑ i, (w i : ℂ) * x i
theorem weightedGap_re (w : ι → ℝ) (x : ι → ℂ) :
    (weightedGap w x).re = ∑ i, w i * (x i).re := by
  simp [weightedGap, 𝓎          ]
theorem weightedGap_differentiableAt (w : ι → ℝ) {f : ι → ℂ → ℂ} {z : ℂ}
    (h : ∀ i, DifferentiableAt ℂ (f i) z) : DifferentiableAt ℂ (fun u => weightedGap w (f · u)) z :=
  DifferentiableAt.fun_sum fun i _ => (h i).const_mul _
structure LaurentGapChart (g : ι → X → ℂ) (S : Set X) (w : ι → ℝ) (x : X) where
  chart : OpenPartialHomeomorph ℂ X
  center_mem : 0 ∈ chart.source
  center_eq : chart 0 = x
  localGap : ι → ℂ → ℂ
  regular : ∀ᶠ z in 𝓝[≠] (0 : ℂ), chart z ∈ S ∧
    ∀ i, localGap i z = g i (chart z) ∧ DifferentiableAt ℂ (localGap i) z
  order : ℕ
  order_pos : 0 < order
  leading : ι → ℂ → ℂ
  analytic : ∀ i, AnalyticAt ℂ (leading i) 0
  scaled : ∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ^ order * localGap i z = leading i z
  index : ι
  nonzero : leading index 0 ≠ 0
  positive : ∀ q : ℂ, ‖q‖ = 1 → (∀ i, 0 ≤ (leading i 0 / q ^ order).re) →
    (∃ i, (leading i 0 / q ^ order).re ≠ 0) → 0 < ∑ i, w i * (leading i 0 / q ^ order).re
open scoped Classical in
private theorem pole_chart_of_region {g : ι → X → ℂ} {S D : Set X} {w : ι → ℝ} {x : X}
    (t : ι → ℝ) (hD : IsOpen D) (hx : x ∉ S) (p : LaurentGapChart g S w x)
    (hclosure : ∀ y ∈ closure D ∩ S, (∀ i, 0 ≤ (g i y).re) ∧
      (weightedGap w (g · y)).re ≤ 0)
    (hfront : ∀ y ∈ S ∩ frontier D, (weightedGap t (g · y)).re = 0) :
    let v := D.piecewise (fun y => (weightedGap t (g · y)).re) 0
    ∃ c : SupportPoleChart S v x, ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → c.chart z ∈ S := by
  classical
  let v := D.piecewise (fun y => (weightedGap t (g · y)).re) 0
  let region := p.chart.source ∩ p.chart ⁻¹' D
  let f := fun z => weightedGap t (p.localGap · z)
  let F := fun z => weightedGap t (p.leading · z)
  let C := ‖F 0‖ + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hRopen : IsOpen region := p.chart.continuousOn.isOpen_inter_preimage p.chart.open_source hD
  have hsource : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ p.chart.source := p.chart.open_source.mem_nhds p.center_mem
  have hfevent : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ^ p.order * f z = F z := by
    filter_upwards [𝒭.mpr                  p.scaled] with z hz
    simp only [f, F, weightedGap, 𝒧          ]
    exact 𝒣             rfl fun i _ => by rw [← hz i]; ring
  have hF : ContinuousAt F 0 := by
    exact tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.mul (p.analytic i).continuousAt.tendsto)
  have hb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z ^ p.order * f z‖ ≤ C := by
    have h' : ∀ᶠ z in 𝓝 (0 : ℂ), ‖F z‖ < C :=
      hF.norm.eventually (Iio_mem_nhds (lt_add_one _))
    filter_upwards [hfevent, h'.filter_mono nhdsWithin_le_nhds] with z hz hb
    exact hz ▸ hb.le
  have hphase := confined_near_laurent_profile w p.order p.localGap p.leading p.index
    p.analytic p.nonzero p.scaled p.positive
  have hnear := ((hsource.filter_mono nhdsWithin_le_nhds).and p.regular).and (hphase.and hb)
  rw [eventually_nhdsWithin_iff] at hnear
  obtain ⟨δ, hδ, hn⟩ := Metric.mem_nhds_iff.mp hnear
  let r := min (δ / 2) 1
  have hr : 0 < r := lt_min (half_pos hδ) zero_lt_one
  have hrδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hdata (z : ℂ) (hz : z ∈ closedBall 0 r) (hz0 : z ≠ 0) :=
    hn (show z ∈ ball 0 δ from lt_of_le_of_lt hz hrδ) (show z ∈ ({0} : Set ℂ)ᶜ from hz0)
  have hloc (z : ℂ) (hreg : ∀ i, p.localGap i z = g i (p.chart z) ∧
      DifferentiableAt ℂ (p.localGap i) z) :
      f z = weightedGap t (fun i => g i (p.chart z)) := by
    simp only [f, weightedGap, fun i => (hreg i).1]
  have hcl {z : ℂ} (hz : z ∈ closure region) (hs : z ∈ p.chart.source) : p.chart z ∈ closure D :=
    (p.chart.continuousAt hs).continuousWithinAt.mem_closure hz (fun _ h => h.2)
  have hcoefficient : 0 < ‖p.leading p.index 0‖ ^ 2 / 2 := by
    exact div_pos (pow_pos (norm_pos_iff.mpr p.nonzero) _) (by norm_num)
  let c : SupportPoleChart S v x := {
    chart := p.chart
    center_mem := p.center_mem
    center_eq := p.center_eq
    region := region
    f := f
    radius := r
    radius_pos := hr
    radius_le_one := min_le_right _ _
    coefficient := -(p.leading p.index 0 ^ 2)
    power := p.order + p.order
    order := p.order
    higher := by have := p.order_pos; omega
    phaseBound := ‖p.leading p.index 0‖ ^ 2 / 2
    phaseBound_pos := hcoefficient
    growthBound := C
    growthBound_nonneg := hC
    holomorphic := fun z hz =>
      (weightedGap_differentiableAt t (fun i => ((hdata z hz.1.2 hz.2).1.2.2 i).2)).differentiableWithinAt
    boundary := by
      intro z hz hzB hz0
      obtain ⟨⟨hsource, hzS, hzreg⟩, _⟩ := hdata z hzB hz0
      have hclD := hcl (frontier_subset_closure hz) hsource
      have hnD : p.chart z ∉ D := fun hm =>
        hz.2 (hRopen.interior_eq.symm ▸ (show z ∈ region from ⟨hsource, hm⟩))
      rw [hloc z hzreg, hfront _ ⟨hzS, hclD, fun h => hnD (interior_subset h)⟩]
    growth := by
      intro z hz hz0
      have hh := (hdata z hz.2 hz0).2.2
      rw [norm_mul, norm_pow] at hh
      apply (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hz0) _)).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (𝖏               _) (pow_nonneg (norm_nonneg _) _)).trans hh
    confined := by
      intro z hz hz0
      obtain ⟨⟨hs, hzS, hzreg⟩, hphase, _⟩ := hdata z hz.2 hz0
      obtain ⟨hpp, hww⟩ := hclosure _ ⟨hcl hz.1 hs, hzS⟩
      apply (hphase (fun i => by rw [(hzreg i).1]; exact hpp i) ?_).le
      simpa only [fun i => (hzreg i).1, weightedGap_re] using hww
    dominate := by
      intro z hz hz0
      obtain ⟨⟨hs, hzS, hzreg⟩, _⟩ := hdata z hz.2 hz0
      refine ⟨p.chart z, hzS, ?_⟩
      rw [hloc z hzreg]
      by_cases hm : p.chart z ∈ D
      · rw [show v (p.chart z) = _ from 𝓾                    _ _ _ hm]
      · have hfr : p.chart z ∈ frontier D := ⟨hcl hz.1 hs, fun h => hm (interior_subset h)⟩
        simp [v, hm, hfront _ ⟨hzS, hfr⟩]
    active := by
      filter_upwards [hsource, hnear] with z hzS hzdata
      intro hzS' hv
      have hz0 : z ≠ 0 := by
        intro he
        subst z
        exact hx (p.center_eq ▸ hzS')
      have hm : p.chart z ∈ D := by
        by_contra hm
        exact hv (Set.piecewise_eq_of_notMem _ _ _ hm)
      refine ⟨⟨hzS, hm⟩, hz0, ?_⟩
      simp only [v, 𝓾                    _ _ _ hm, hloc z (hzdata hz0).1.2.2] }
  exact ⟨c, (eventually_nhdsWithin_iff.mp p.regular).mono fun z h hz => (h hz).1⟩
theorem no_positive_region_of_laurent_charts [CompactSpace X] [ConnectedSpace X]
    (g : ι → X → ℂ) (S D : Set X) (hS : IsOpen S) (hD : IsOpen D) (hsub : D ⊆ S)
    (w t : ι → ℝ) (hcont : ∀ i, ContinuousOn (g i) S)
    (hpositive : ∀ y ∈ D, 0 < (weightedGap t (g · y)).re)
    (hclosure : ∀ y ∈ closure D ∩ S, (∀ i, 0 ≤ (g i y).re) ∧
      (weightedGap w (g · y)).re ≤ 0)
    (hfront : ∀ y ∈ S ∩ frontier D, (weightedGap t (g · y)).re = 0)
    (hregular : ∀ x ∈ S, ∃ e : OpenPartialHomeomorph ℂ X, 0 ∈ e.source ∧ e 0 = x ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, DifferentiableAt ℂ (g i ∘ e) z)
    (hmissing : ∃ x, x ∉ S) (hpole : ∀ x ∉ S, Nonempty (LaurentGapChart g S w x)) : D = ∅ := by
  classical
  let F : X → ℝ := fun y => (weightedGap t (g · y)).re
  let v := D.piecewise F 0
  have hF : ContinuousOn F S := 𝓉.comp_continuousOn                 
    (continuousOn_finsetSum _ (fun i _ => continuousOn_const.mul (hcont i)))
  have hvc : ContinuousOn v S := ContinuousOn.piecewise hfront (hF.mono inter_subset_left) continuousOn_const
  have hvP (x : X) (hx : x ∈ S) : 0 ≤ v x := by
    by_cases h : x ∈ D
    · simpa [v, h] using (hpositive x h).le
    · simp [v, h]
  have hp (x : X) (hx : x ∉ S) := pole_chart_of_region t hD hx (hpole x hx).some hclosure hfront
  obtain ⟨x, hx⟩ := hmissing
  obtain ⟨p, hisolated⟩ := hp x hx
  have hzero := p.exists_zero hisolated
  have hregular' : ∀ y ∈ S, 0 < v y → ∃ (e : OpenPartialHomeomorph ℂ X) (f : ℂ → ℂ),
      0 ∈ e.source ∧ e 0 = y ∧ (∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ f z) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), v (e z) = (f z).re) := by
    intro y hy hypos
    have hyD : y ∈ D := by
      by_contra hD'
      simp [v, hD'] at hypos
    obtain ⟨e, he, hey, hdiff⟩ := hregular y hy
    refine ⟨e, (fun z => weightedGap t (fun i => g i (e z))), he, hey,
      hdiff.mono (fun z h => weightedGap_differentiableAt t h), ?_⟩
    exact ((e.continuousAt he).eventually (hD.mem_nhds (hey.symm ▸ hyD))).mono
      fun z hz => 𝓾                    _ _ _ hz
  have hall := no_persistent_violation_on_compact_curve S hS v hvc hvP hzero hregular'
    (fun x hx => ⟨(hp x hx).choose⟩)
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact (hpositive y hy).ne' (by simpa [v, hy] using hall y (hsub hy))
end DeterminantalSeven
end

section
namespace DeterminantalSeven
open Set Filter
open scoped Topology BigOperators
theorem no_normalized_violation_on_compact_curve {X ι : Type*} [TopologicalSpace X]
    [CompactSpace X] [ConnectedSpace X] [Fintype ι]
    (g : ι → X → ℂ) (S : Set X) (hS : IsOpen S) (T : Set ι)
    (w : ι → ℝ) (r : ℝ) (hr : r < 0)
    (hfixed : ∀ y ∈ S, ∀ i ∈ T, (g i y).re = 0)
    (hcont : ∀ i, ContinuousOn (g i) S)
    (hregular : ∀ x ∈ S, ∃ e : OpenPartialHomeomorph ℂ X, 0 ∈ e.source ∧ e 0 = x ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, DifferentiableAt ℂ (g i ∘ e) z)
    (hmissing : ∃ x, x ∉ S)
    (hpole : ∀ x ∉ S, Nonempty (LaurentGapChart g S (fun i => w i - r) x))
    (hmore : ∀ y ∈ S, (∀ i, 0 ≤ (g i y).re) → (∃ j ∉ T, (g j y).re = 0) →
      (weightedGap (fun i => w i - r) (g · y)).re ≤ 0 →
      0 ≤ (weightedGap w (g · y)).re) :
    ∀ y ∈ S, (∀ i ∉ T, 0 < (g i y).re) →
      (weightedGap (fun i => w i - r) (g · y)).re ≤ 0 →
      0 ≤ (weightedGap w (g · y)).re := by
  classical
  let j : ι → ℝ := fun i => w i - r
  let J : X → ℝ := fun y => (weightedGap j (g · y)).re
  let L : X → ℝ := fun y => (weightedGap w (g · y)).re
  let G : Set X := {y ∈ S | ∀ i ∉ T, 0 < (g i y).re}
  have hreal (i : ι) : ContinuousOn (fun y => (g i y).re) S :=
    𝓉.comp_continuousOn                  (hcont i)
  have hc (a : ι → ℝ) : ContinuousOn (fun y => (weightedGap a (g · y)).re) S := by
    simp only [weightedGap_re]
    exact continuousOn_finsetSum _ (fun i _ => continuousOn_const.mul (hreal i))
  have hG : IsOpen G := isOpen_iff_mem_nhds.mpr fun y hy => by
    have hSn : ∀ᶠ z in 𝓝 y, z ∈ S := hS.mem_nhds hy.1
    have hi (i : ι) : ∀ᶠ z in 𝓝 y, i ∉ T → 0 < (g i z).re := by
      by_cases ht : i ∈ T
      · exact 𝒶                        fun _ h => (h ht).elim
      · exact ((hreal i).continuousAt hSn).eventually (Ioi_mem_nhds (hy.2 i ht)) |>.mono
          fun _ h _ => h
    exact hSn.and (𝒭.mpr                  hi)
  have hfeasible (y : X) (hy : y ∈ G) (i : ι) : 0 ≤ (g i y).re := by
    by_cases h : i ∈ T
    · exact (hfixed y hy.1 i h).symm.le
    · exact (hy.2 i h).le
  have hrel (y : X) : J y = L y - r * ∑ i, (g i y).re := by
    simp only [J, L, j, weightedGap_re, sub_mul, 𝒴                  , 𝒧          ]
  have hboundary (y : X) (hy : y ∈ S) (hf : ∀ i, 0 ≤ (g i y).re)
      (hb : y ∉ G) (hj : J y ≤ 0) : J y = 0 ∧ 0 ≤ L y := by
    have hex : ∃ i ∉ T, (g i y).re = 0 := by
      by_contra! hh
      exact hb ⟨hy, fun i hi => lt_of_le_of_ne (hf i) (hh i hi).symm⟩
    have hl := hmore y hy hf hex hj
    exact ⟨le_antisymm hj (by
      rw [hrel]
      exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hr.le
        (𝓂              fun i _ => hf i)).trans hl)), hl⟩
  have hclosure {D : Set X} (hDG : D ⊆ G) (hJD : ∀ y ∈ D, J y ≤ 0) (y : X)
      (hy : y ∈ closure D ∩ S) : (∀ i, 0 ≤ (g i y).re) ∧ J y ≤ 0 := by
    have hny := hS.mem_nhds hy.2
    constructor
    · intro i
      have ht := ((hreal i).continuousAt hny).continuousWithinAt.mem_closure hy.1
        (show MapsTo (fun z => (g i z).re) D (Ici 0) from fun z hz => hfeasible z (hDG hz) i)
      rwa [isClosed_Ici.closure_eq] at ht
    · have ht := ((hc j).continuousAt hny).continuousWithinAt.mem_closure hy.1
        (show MapsTo J D (Iic 0) from hJD)
      rwa [isClosed_Iic.closure_eq] at ht
  have hneg (a : ι → ℝ) (y : X) :
      (weightedGap (fun i => -a i) (g · y)).re = -(weightedGap a (g · y)).re := by
    simp only [weightedGap_re, neg_mul, 𝔭                  ]
  let D₁ : Set X := {y ∈ G | J y < 0}
  have hD₁ : IsOpen D₁ :=
    ((hc j).mono (show G ⊆ S from fun _ h => h.1)).isOpen_inter_preimage hG isOpen_Iio
  have hcl₁ := hclosure (D := D₁) (fun _ hy => hy.1) (fun _ hy => hy.2.le)
  have hfront₁ (y : X) (hy : y ∈ S ∩ frontier D₁) :
      (weightedGap (fun i => -j i) (g · y)).re = 0 := by
    obtain ⟨hfeas, hj⟩ := hcl₁ y ⟨hy.2.1, hy.1⟩
    have hnot : y ∉ D₁ := fun hyD => hy.2.2 (hD₁.interior_eq.symm ▸ hyD)
    rw [hneg, neg_eq_zero]
    by_cases hG' : y ∈ G
    · exact hj.antisymm (le_of_not_gt fun hn => hnot ⟨hG', hn⟩)
    · exact (hboundary y hy.1 hfeas hG' hj).1
  have hempty₁ := no_positive_region_of_laurent_charts g S D₁ hS hD₁
    (fun _ hy => hy.1.1) j (fun i => -j i) hcont
    (fun y hy => by rw [hneg]; exact neg_pos.mpr hy.2) hcl₁ hfront₁ hregular hmissing hpole
  have hJ (y : X) (hy : y ∈ G) : 0 ≤ J y := by
    by_contra! hn
    have hmem : y ∈ D₁ := ⟨hy, hn⟩
    simp [hempty₁] at hmem
  have hzloc (y : X) (hy : y ∈ G) (hy0 : J y = 0) : ∀ᶠ z in 𝓝 y, J z = 0 := by
    obtain ⟨e, he, hey, hdiff⟩ := hregular y hy.1
    let f := fun z => weightedGap (fun i => -j i) (fun i => g i (e z))
    have hGnear : ∀ᶠ z in 𝓝 (0 : ℂ), e z ∈ G :=
      (e.continuousAt he).eventually (hG.mem_nhds (hey.symm ▸ hy))
    have hval (z : ℂ) : (f z).re = -J (e z) := hneg j (e z)
    have hm : IsLocalMax (fun z => (f z).re) (0 : ℂ) := hGnear.mono fun z hz => by
      change (f z).re ≤ (f 0).re
      rw [hval, hval, hey, hy0, neg_zero]
      exact neg_nonpos.mpr (hJ _ hz)
    have hfd : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ f z :=
      hdiff.mono (fun z hz => weightedGap_differentiableAt _ hz)
    have hh := eventually_re_eq_of_isLocalMax hfd hm
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), J (e z) = 0 := hh.mono fun z hz => by
      rw [hval, hval, hey, hy0, neg_zero, neg_eq_zero] at hz
      exact hz
    simpa only [hey] using (e.eventually_nhds (fun z => J z = 0) he).mpr hev
  let D₂ : Set X := {y ∈ G | J y = 0 ∧ L y < 0}
  have hD₂ : IsOpen D₂ := isOpen_iff_mem_nhds.mpr fun y hy => by
    have hLnear := ((hc w).continuousAt (hS.mem_nhds hy.1.1)).eventually (Iio_mem_nhds hy.2.2)
    have hGnear : ∀ᶠ z in 𝓝 y, z ∈ G := hG.mem_nhds hy.1
    exact hGnear.and ((hzloc y hy.1 hy.2.1).and hLnear)
  have hcl₂ := hclosure (D := D₂) (fun _ hy => hy.1) (fun _ hy => hy.2.1.le)
  have hfront₂ (y : X) (hy : y ∈ S ∩ frontier D₂) :
      (weightedGap (fun i => -w i) (g · y)).re = 0 := by
    obtain ⟨hf, hj⟩ := hcl₂ y ⟨hy.2.1, hy.1⟩
    have hs := hS.mem_nhds hy.1
    have hJ0 : J y = 0 := by
      have ht := ((hc j).continuousAt hs).continuousWithinAt.mem_closure hy.2.1
        (show MapsTo J D₂ {0} from fun _ hz => hz.2.1)
      simpa only [isClosed_singleton.closure_eq, mem_singleton_iff] using ht
    have hL0 : L y ≤ 0 := by
      have ht := ((hc w).continuousAt hs).continuousWithinAt.mem_closure hy.2.1
        (show MapsTo L D₂ (Iic 0) from fun _ hz => hz.2.2.le)
      rwa [isClosed_Iic.closure_eq] at ht
    rw [hneg, neg_eq_zero]
    apply le_antisymm hL0
    by_cases hyG : y ∈ G
    · exact le_of_not_gt fun hlt => hy.2.2 (hD₂.interior_eq.symm ▸
        (show y ∈ D₂ from ⟨hyG, hJ0, hlt⟩))
    · exact (hboundary y hy.1 hf hyG hj).2
  have hempty₂ := no_positive_region_of_laurent_charts g S D₂ hS hD₂
    (fun _ hy => hy.1.1) j (fun i => -w i) hcont
    (fun y hy => by rw [hneg]; exact neg_pos.mpr hy.2.2) hcl₂ hfront₂ hregular hmissing hpole
  intro y hy hstrict hj
  have hyG : y ∈ G := ⟨hy, hstrict⟩
  by_contra! hn
  have hmem : y ∈ D₂ := ⟨hyG, hj.antisymm (hJ y hyG), hn⟩
  simp [hempty₂] at hmem
end DeterminantalSeven
end

section
namespace DeterminantalSeven
open DeterminantalContacts DeterminantalTerminal DeterminantalMatching Matrix
open scoped BigOperators Topology
abbrev MatrixUnitary := unitary (Matrix Point Point ℂ)
noncomputable def gapWeight (U : MatrixUnitary) (p : Label) : ℝ :=
  responseWeights U (asPerm p)
def finiteSpectralGap (s : Label) (a b : Point → ℂ) (p : Label) : ℂ :=
  DeterminantalContacts.matchingProduct a b s - DeterminantalContacts.matchingProduct a b p
def GapLimit (s : Label) (d : Label → ℂ) : Prop :=
  (∃ a b : Point → ℂ, ∀ p, d p = finiteSpectralGap s a b p) ∨
  (∃ y : Fin 14 → ℂ, constantHessian y = 0 ∧ ∀ p, d p = project y s - project y p)
def MaximalGapResponse (U : MatrixUnitary) (s : Label) (T : Finset Label) (r : ℝ) : Prop :=
  ∀ a b : Point → ℂ, let g := fun p => (finiteSpectralGap s a b p).re
    (∀ p, 0 ≤ g p) → (∀ p ∈ T, g p = 0) → (∃ p ∉ T, g p = 0) →
    (∑ p, (gapWeight U p - r) * g p) ≤ 0 → 0 ≤ ∑ p, gapWeight U p * g p
theorem support_at_gap_limit (U : MatrixUnitary) (s : Label) (T : Finset Label) (r : ℝ)
    (hmax : MaximalGapResponse U s T r) (d : Label → ℂ) (hd : GapLimit s d)
    (hp : ∀ p, 0 ≤ (d p).re) (ht : ∀ p ∈ T, (d p).re = 0) (hx : ∃ p ∉ T, (d p).re = 0)
    (hj : (∑ p, (gapWeight U p - r) * (d p).re) ≤ 0) : 0 ≤ ∑ p, gapWeight U p * (d p).re := by
  rcases hd with ⟨a, b, he⟩ | ⟨x, hxker, he⟩
  · simp only [he] at hp ht hx hj ⊢
    exact hmax a b hp ht hx hj
  · simp only [he] at hp ⊢
    simpa only [gapWeight, one_mul] using entry_profile_response_nonneg U x hxker 1 s
      (fun p => by simpa only [one_mul] using hp p)
theorem strict_phase_at_gap_limit (U : MatrixUnitary) (s : Label) (T : Finset Label) (r : ℝ)
    (hr : r < 0) (hmax : MaximalGapResponse U s T r) (d : Label → ℂ) (hd : GapLimit s d)
    (hct : ∀ p ∈ T, d p = 0) (η : ℂ)
    (hp : ∀ p, 0 ≤ (η * d p).re) (hne : ∃ p, (η * d p).re ≠ 0) :
    0 < ∑ p, (gapWeight U p - r) * (η * d p).re := by
  classical
  have hs : 0 < ∑ p, (η * d p).re := by
    by_contra! hh
    have hz : (∑ p, (η * d p).re) = 0 := hh.antisymm (𝓂              fun p _ => hp p)
    obtain ⟨p, hne⟩ := hne
    exact hne ((𝓌                             (fun p _ => hp p)).mp hz p (𝒡            p))
  rcases hd with ⟨a, b, he⟩ | ⟨x, hx, he⟩
  · let e : Label ≃ Equiv.Perm Point := Equiv.ofBijective asPerm asPerm_bijective
    let Tp := T.map e.toEmbedding
    have hTp (p : Label) : e p ∈ Tp ↔ p ∈ T := by simp [Tp]
    have hco (σ : Equiv.Perm Point) (hσ : σ ∈ Tp) :
        (∏ i, (a i + b (σ i))) = ∏ i, (a i + b (asPerm s i)) := by
      obtain ⟨p, rfl⟩ := e.surjective σ
      have hz := (he p).symm.trans (hct p ((hTp p).mp hσ))
      exact (sub_eq_zero.mp hz).symm
    simp only [he] at hp hs ⊢
    have hb := normalized_leading_gap_pos_spectral_sum a b U (asPerm s) Tp r hr hco
      (fun a' b' hP hT hS hX => by
        rw [← Equiv.sum_comp e]
        apply strict_normalized_of_more_contacts _ _ r hr
        · rwa [← Equiv.sum_comp e] at hS
        · intro hJ
          apply hmax a' b'
          · exact fun p => hP (e p)
          · exact fun p hp => hT (e p) ((hTp p).mpr hp)
          · obtain ⟨p, hp, hz⟩ := hX
            obtain ⟨q, rfl⟩ := e.surjective p
            exact ⟨q, fun ht => hp ((hTp q).mpr ht), hz⟩
          · exact hJ)
      η (fun p => by obtain ⟨q, rfl⟩ := e.surjective p; exact hp q)
      (by rwa [← Equiv.sum_comp e])
    rw [← Equiv.sum_comp e] at hb
    exact hb
  · simp only [he] at hp hs ⊢
    apply strict_normalized_of_more_contacts _ _ r hr hs
    exact fun _ => entry_profile_response_nonneg U x hx η s hp
end DeterminantalSeven
end

section
namespace DeterminantalSeven
open DeterminantalContacts DeterminantalFour Matrix
open scoped BigOperators
def SmallContactExclusion : Prop :=
  ∀ (U : MatrixUnitary) (s : Label) (a b : Point → ℂ) (T : Finset Label) (r : ℝ),
    r < 0 → T = 𝒝.filter        (fun p => (finiteSpectralGap s a b p).re = 0) → T.card ≤ 6 →
    (∀ p, 0 ≤ (finiteSpectralGap s a b p).re) →
    (∑ p, (gapWeight U p - r) * (finiteSpectralGap s a b p).re) ≤ 0 →
    (∑ p, gapWeight U p * (finiteSpectralGap s a b p).re) < 0 →
    MaximalGapResponse U s T r → False
private theorem label_deformation (hex : SmallContactExclusion) (U : MatrixUnitary)
    (s : Label) (a b : Point → ℂ)
    (hp : ∀ p, 0 ≤ (finiteSpectralGap s a b p).re)
    (hL : (∑ p, gapWeight U p * (finiteSpectralGap s a b p).re) < 0) :
    ∃ a' b' : Point → ℂ, (∀ p, 0 ≤ (finiteSpectralGap s a' b' p).re) ∧
      7 ≤ (𝒝.filter        (fun p => (finiteSpectralGap s a' b' p).re = 0)).card ∧
      (∑ p, gapWeight U p * (finiteSpectralGap s a' b' p).re) < 0 := by
  classical
  let g (ab : (Point → ℂ) × (Point → ℂ)) (p : Label) := (finiteSpectralGap s ab.1 ab.2 p).re
  have hsum : 0 < ∑ p, g (a, b) p := by
    by_contra! hn
    have he : ∑ p, g (a, b) p = 0 := hn.antisymm (𝓂              fun p _ => hp p)
    have hz (p : Label) : g (a, b) p = 0 :=
      (𝓌                             (fun p _ => hp p)).mp he p (𝒡            p)
    change (∑ p, gapWeight U p * g (a,b) p) < 0 at hL
    simp only [hz, mul_zero, 𝔳                 , lt_self_iff_false] at hL
  let r := (∑ p, gapWeight U p * g (a, b) p) / (∑ p, g (a, b) p)
  have hr : r < 0 := div_neg_of_neg_of_pos hL hsum
  have hJ : (∑ p, (gapWeight U p - r) * g (a, b) p) ≤ 0 := by
    simp only [sub_mul, 𝒴                  , ← 𝒧          ]
    rw [show r * (∑ p, g (a,b) p) = ∑ p, gapWeight U p * g (a,b) p from div_mul_cancel₀ _ hsum.ne', sub_self]
  obtain ⟨⟨a', b'⟩, hp', hJ', hL', hmax⟩ :=
    exists_maximal_normalized_witness g (gapWeight U) r (a, b) hp hJ hL
  let T := 𝒝.filter        (fun p => g (a', b') p = 0)
  have hmax' : MaximalGapResponse U s T r := by
    intro c d _ hge hT hX hJ
    apply hmax (c,d) hge _ _ hJ
    · intro p hp
      exact hT p (𝒦.mpr              ⟨𝒡            _, hp⟩)
    · obtain ⟨p, hp, hz⟩ := hX
      exact ⟨p, fun he => hp (𝒦.mpr              ⟨𝒡            _, he⟩), hz⟩
  refine ⟨a', b', hp', ?_, hL'⟩
  change 7 ≤ T.card
  by_contra! hcard
  exact hex U s a' b' T r hr rfl (by omega) hp' hJ' hL' hmax'
private theorem fin_four_deformation (hex : SmallContactExclusion) (U : MatrixUnitary)
    (s : Equiv.Perm Point) (a b : Point → ℂ) :
    let w (σ : Equiv.Perm Point) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    let p (a b : Point → ℂ) (σ : Equiv.Perm Point) := (∏ i, (a i + b (σ i))).re
    (∀ σ, p a b σ ≤ p a b s) → p a b s < (∑ σ, w σ * p a b σ) →
    ∃ a' b' : Point → ℂ, (∀ σ, p a' b' σ ≤ p a' b' s) ∧
      7 ≤ (𝒝.filter        (fun σ => p a' b' σ = p a' b' s)).card ∧
      p a' b' s < (∑ σ, w σ * p a' b' σ) := by
  classical
  intro w p hsup hstrict
  let e : Label ≃ Equiv.Perm Point := Equiv.ofBijective asPerm asPerm_bijective
  let s₀ := e.symm s
  have hs : asPerm s₀ = s := e.apply_symm_apply _
  have he (a b : Point → ℂ) (j : Label) : (finiteSpectralGap s₀ a b j).re = p a b s - p a b (e j) := by
    simp only [finiteSpectralGap, matchingProduct, 𝒻          , hs]
    rfl
  have hm : (∑ σ, w σ) = 1 :=
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  have hresp (a b : Point → ℂ) : (∑ j, gapWeight U j * (finiteSpectralGap s₀ a b j).re) =
      p a b s - ∑ σ, w σ * p a b σ := by
    simp only [he, show ∀ j, gapWeight U j = w (e j) from fun _ => rfl]
    calc
      _ = ∑ σ, w σ * (p a b s - p a b σ) := Equiv.sum_comp e _
      _ = _ := by simp only [mul_sub, 𝒴                  , ← 𝓈          , hm, one_mul]
  obtain ⟨a', b', hp, hcard, hL⟩ := label_deformation hex U s₀ a b
    (fun j => by rw [he]; exact sub_nonneg.mpr (hsup _)) (by rw [hresp]; exact sub_neg.mpr hstrict)
  refine ⟨a', b', ?_, ?_, ?_⟩
  · intro σ
    obtain ⟨j, rfl⟩ := e.surjective σ
    exact sub_nonneg.mp ((he a' b' j) ▸ hp j)
  · have hset : (𝒝.filter        (fun j => (finiteSpectralGap s₀ a' b' j).re = 0)).map e.toEmbedding =
      𝒝.filter        (fun σ => p a' b' σ = p a' b' s) := by
      ext σ
      obtain ⟨j, rfl⟩ := e.surjective σ
      simpa [he, sub_eq_zero] using (eq_comm : p a' b' s = p a' b' (e j) ↔ p a' b' (e j) = p a' b' s)
    simpa only [← hset, 𝔛           ] using hcard
  · rw [hresp] at hL
    exact sub_neg.mp hL
private theorem support_reindex {n m : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (e : n ≃ m) (U : unitary (Matrix n n ℂ)) (a b : n → ℂ) :
    let V := reindexUnitary e U
    (∑ σ : Equiv.Perm m,
      (((σ.sign : ℤ) : ℂ) * (∏ i, V.val i (σ i)) * (star V.val).det).re *
          (∏ i, (a (e.symm i) + b (e.symm (σ i)))).re) =
    (∑ σ : Equiv.Perm n,
      (((σ.sign : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re *
          (∏ i, (a i + b (σ i))).re) := by
  intro V
  have hUnit : reindexUnitary e (1 : unitary (Matrix n n ℂ)) = 1 := by
    apply Subtype.ext
    exact map_one (𝓓                   ℂ ℂ e)
  have h := congrArg 𝔊       (diagonalSumDet_reindex e a b (1 : unitary (Matrix n n ℂ)) U)
  rw [hUnit] at h
  have hDet :
      (𝒢            (a ∘ e.symm) +
        V.val * 𝒢            (b ∘ e.symm) * star V.val).det.re =
      (𝒢            a + U.val * 𝒢            b * star U.val).det.re := by
    simpa [diagonalSumDet, V, Unitary.coe_star] using h
  rw [relative_det_re_eq_signed_response V (a ∘ e.symm) (b ∘ e.symm),
    relative_det_re_eq_signed_response U a b] at hDet
  exact hDet
theorem h2_of_small_contact_exclusion (hex : SmallContactExclusion) :
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2.H2 := by
  classical
  intro n _ _ hn U _ w p s a b hmax hlt
  let e : n ≃ Point := 𝔣                     hn
  let d := e.permCongr
  let V := reindexUnitary e U
  let pp (a b : Point → ℂ) (σ : Equiv.Perm Point) := (∏ i, (a i + b (σ i))).re
  have he (c d' : n → ℂ) (σ : Equiv.Perm n) : pp (c ∘ e.symm) (d' ∘ e.symm) (d σ) = p c d' σ := by
    change (∏ j, (c (e.symm j) + d' (e.symm ((d σ) j)))).re = (∏ i, (c i + d' (σ i))).re
    congr 1
    symm
    apply 𝔸               e
    intro i
    simp [d]
  have hm (σ : Equiv.Perm Point) : pp (a ∘ e.symm) (b ∘ e.symm) σ ≤ pp (a ∘ e.symm) (b ∘ e.symm) (d s) := by
    obtain ⟨q, rfl⟩ := d.surjective σ
    simp only [he]
    exact hmax q
  have hwr (c d' : n → ℂ) :
      (∑ σ, responseWeights V σ * pp (c ∘ e.symm) (d' ∘ e.symm) σ) = ∑ σ, w σ * p c d' σ :=
    support_reindex e U c d'
  have hsource : pp (a ∘ e.symm) (b ∘ e.symm) (d s) <
      ∑ σ, responseWeights V σ * pp (a ∘ e.symm) (b ∘ e.symm) σ := by
    rw [hwr, he]
    exact hlt
  obtain ⟨a', b', hmax', hcard', hlt'⟩ := fin_four_deformation hex V (d s) (a ∘ e.symm) (b ∘ e.symm)
    hm hsource
  let aa := a' ∘ e
  let bb := b' ∘ e
  have ha : aa ∘ e.symm = a' := by ext i; simp [aa]
  have hb : bb ∘ e.symm = b' := by ext i; simp [bb]
  have he' (σ : Equiv.Perm n) : pp a' b' (d σ) = p aa bb σ := by
    simpa only [ha, hb] using he aa bb σ
  have hmax'' (σ : Equiv.Perm Point) : pp a' b' σ ≤ pp a' b' (d s) := hmax' σ
  have hcard'' : 7 ≤ (𝒝.filter        (fun σ => pp a' b' σ = pp a' b' (d s))).card := hcard'
  have hlt'' : pp a' b' (d s) < ∑ σ, responseWeights V σ * pp a' b' σ := hlt'
  refine ⟨aa, bb, fun σ => by simpa only [he'] using hmax'' (d σ), ?_, ?_⟩
  · have hs : (𝒝.filter        (fun σ => p aa bb σ = p aa bb s)).map d.toEmbedding =
      𝒝.filter        (fun σ => pp a' b' σ = pp a' b' (d s)) := by
      ext σ
      obtain ⟨τ, rfl⟩ := d.surjective σ
      simp [he']
    simpa only [← hs, 𝔛           ] using hcard''
  · rw [← hwr aa bb, ha, hb, ← he']
    exact hlt''
end DeterminantalSeven
end

section
open MvPolynomial DeterminantalCurveFiber
namespace DeterminantalFiniteCurve
noncomputable section
private def lineMap {k : ℕ} (z : Fin (k+1) → ℂ) : Pol (k+1) →ₐ[ℂ] Polynomial ℂ :=
  aeval (fun i => if i = Fin.last k then 𝔈         else 𝔝         (z i))
private theorem lineMap_surjective {k : ℕ} (z : Fin (k+1) → ℂ) :
    𝓫                (lineMap z) := by
  let s : Polynomial ℂ →ₐ[ℂ] Pol (k+1) := 𝓍             (X (Fin.last k))
  have h : (lineMap z).comp s = AlgHom.id ℂ (Polynomial ℂ) := by
    apply 𝔡                 
    simp [lineMap, s]
  intro a
  exact ⟨s a, DFunLike.congr_fun h a⟩
private theorem lineMap_ker_lt {k : ℕ} (z : Fin (k+1) → ℂ) :
    RingHom.ker (lineMap z) < vanishingIdeal ℂ {z} := by
  have h : (𝓍             (z (Fin.last k))).comp (lineMap z) = aeval z := by
    apply 𝓀                   
    intro i
    by_cases hi : i = Fin.last k
    · subst i; simp [lineMap]
    · simp [lineMap, hi]
  have hle : RingHom.ker (lineMap z) ≤ vanishingIdeal ℂ {z} := by
    intro p hp
    change lineMap z p = 0 at hp
    rw [mem_vanishingIdeal_singleton_iff, ← h, AlgHom.comp_apply, hp, map_zero]
  refine lt_of_le_of_ne hle ?_
  let p : Pol (k+1) := X (Fin.last k) - C (z (Fin.last k))
  have hp : p ∈ vanishingIdeal ℂ {z} := by
    rw [mem_vanishingIdeal_singleton_iff]
    simp [p]
  have hp' : p ∉ RingHom.ker (lineMap z) := by
    change lineMap z p ≠ 0
    rw [show lineMap z p = 𝔈         - 𝔝         (z (Fin.last k)) by
      simp [p,lineMap]]
    exact sub_ne_zero.mpr (𝕼              _)
  intro hEq
  exact hp' (hEq.symm ▸ hp)
theorem exists_integral_line (A : Type*) [CommRing A] [IsDomain A] [Algebra ℂ A]
    [𝓮               ℂ A] (x : A →ₐ[ℂ] ℂ) (hx : ¬ 𝒞               x) :
    ∃ Q : Ideal A, Q < RingHom.ker x ∧ Q.IsPrime ∧
      ∃ f : Polynomial ℂ →ₐ[ℂ] (A ⧸ Q), 𝒞               f ∧ f.toRingHom.IsIntegral := by
  obtain ⟨s, g, hInjective, hIntegral⟩ := exists_integral_inj_algHom_of_fg ℂ A
  cases s with
  | zero =>
    exfalso
    apply hx
    have hSurj : 𝓫                (C (σ := Fin 0) (R := ℂ)) := by
      intro p
      exact ⟨coeff 0 p, (eq_C_of_isEmpty p).symm⟩
    have heq : (g.toRingHom.comp C : ℂ →+* A) = algebraMap ℂ A := by
      ext t
      exact g.commutes t
    have hi : (algebraMap ℂ A).IsIntegral := heq ▸
      RingHom.IsIntegral.trans C g.toRingHom (RingHom.isIntegral_of_surjective C hSurj) hIntegral
    have hs := (IsAlgClosed.ringHom_bijective_of_isIntegral (algebraMap ℂ A) hi).2
    intro a b hab
    obtain ⟨c, rfl⟩ := hs a
    obtain ⟨d, rfl⟩ := hs b
    have hcd : c = d := by simpa using hab
    rw [hcd]
  | succ k =>
    let z : Fin (k+1) → ℂ := fun i => x (g (X i))
    have hxg : x.comp g = aeval z := by
      apply 𝓀                   
      intro i
      simp [z]
    let M : Ideal A := RingHom.ker x
    let : M.IsPrime := RingHom.ker_isPrime x
    let : Algebra (Pol (k+1)) A := g.toRingHom.toAlgebra
    let : FaithfulSMul (Pol (k+1)) A :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hInjective
    let : 𝓅               (Pol (k+1)) A := ⟨hIntegral⟩
    have hUnder : M.under (Pol (k+1)) = vanishingIdeal ℂ {z} := by
      ext p
      change x (g p) = 0 ↔ p ∈ vanishingIdeal ℂ {z}
      rw [mem_vanishingIdeal_singleton_iff]
      exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun hxg p))
    let q : Ideal (Pol (k+1)) := RingHom.ker (lineMap z)
    let : q.IsPrime := RingHom.ker_isPrime (lineMap z)
    let : M.LiesOver (vanishingIdeal ℂ {z}) := ⟨hUnder.symm⟩
    obtain ⟨Q, hQ, hPrime, hOver⟩ :=
      Ideal.exists_ideal_lt_liesOver_of_lt M (lineMap_ker_lt z)
    let v : Pol (k+1) →ₐ[ℂ] (A ⧸ Q) := (Ideal.Quotient.mkₐ ℂ Q).comp g
    have hvIntegral : v.toRingHom.IsIntegral :=
      RingHom.IsIntegral.trans g.toRingHom (Ideal.Quotient.mk Q) hIntegral
        (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
    have hvKer : RingHom.ker v = q := by
      change RingHom.ker ((Ideal.Quotient.mk Q).comp g.toRingHom) = q
      rw [← RingHom.comap_ker, Ideal.mk_ker]
      exact (Q.over_def q).symm
    let e : (Pol (k+1) ⧸ RingHom.ker v) ≃ₐ[ℂ] Polynomial ℂ := by
      rw [hvKer]
      exact Ideal.quotientKerAlgEquivOfSurjective (lineMap_surjective z)
    refine ⟨Q,hQ,hPrime,(Ideal.kerLiftAlg v).comp e.symm.toAlgHom, ?_, ?_⟩
    · exact (Ideal.kerLiftAlg_injective v).comp e.symm.injective
    · exact RingHom.IsIntegral.trans _ _
        (RingHom.isIntegral_of_surjective _ e.symm.surjective) hvIntegral.kerLift
theorem exists_prime_curve {n : ℕ} (x : Fin n → ℂ) (P : Ideal (Pol n)) [P.IsPrime]
    (hP : P < vanishingIdeal ℂ {x}) :
    ∃ Q : Ideal (Pol n), P ≤ Q ∧ Q < vanishingIdeal ℂ {x} ∧ Q.IsPrime ∧
      ∃ f : Polynomial ℂ →ₐ[ℂ] (Pol n ⧸ Q), 𝒞               f ∧ f.toRingHom.IsIntegral := by
  let A := Pol n ⧸ P
  let π : Pol n →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ P
  have hEval : ∀ f ∈ P, aeval x f = 0 := fun f hf =>
    (mem_vanishingIdeal_singleton_iff x f).mp (hP.le hf)
  let e : A →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ P (aeval x) hEval
  have he (f : Pol n) : e (π f) = aeval x f := rfl
  have heNot : ¬ 𝒞               e := by
    intro heInj
    obtain ⟨f,hEvalF,hNotP⟩ := SetLike.exists_of_lt hP
    have hf := (mem_vanishingIdeal_singleton_iff x f).mp hEvalF
    have hEq : e (π f) = e 0 := by rw [he, hf, map_zero]
    exact hNotP (Ideal.Quotient.eq_zero_iff_mem.mp (heInj hEq))
  obtain ⟨J,hJ,hPrime,f,hfInj,hfInt⟩ := exists_integral_line A e heNot
  let v : Pol n →ₐ[ℂ] (A ⧸ J) := (Ideal.Quotient.mkₐ ℂ J).comp π
  let K := RingHom.ker v
  have hvSurj : 𝓫                v :=
    Ideal.Quotient.mk_surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ P)
  have hKp : P ≤ K := by
    intro a ha
    change Ideal.Quotient.mk J (π a) = 0
    have hzero : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [hzero, map_zero]
  have hKle : K ≤ vanishingIdeal ℂ {x} := by
    intro a ha
    have hm : π a ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp ha
    exact (mem_vanishingIdeal_singleton_iff x a).mpr ((he a) ▸ hJ.le hm)
  have hKlt : K < vanishingIdeal ℂ {x} := by
    refine lt_of_le_of_ne hKle ?_
    intro hEq
    obtain ⟨b,hbe,hbj⟩ := SetLike.exists_of_lt hJ
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ P b
    change e (π a) = 0 at hbe
    have ha : a ∈ vanishingIdeal ℂ {x} :=
      (mem_vanishingIdeal_singleton_iff x a).mpr ((he a) ▸ hbe)
    exact hbj (Ideal.Quotient.eq_zero_iff_mem.mp (hEq.symm ▸ ha : a ∈ K))
  let g : (Pol n ⧸ K) ≃ₐ[ℂ] (A ⧸ J) := Ideal.quotientKerAlgEquivOfSurjective hvSurj
  have hKPrime : K.IsPrime := RingHom.ker_isPrime v
  refine ⟨K,hKp,hKlt,hKPrime,g.symm.toAlgHom.comp f, g.symm.injective.comp hfInj, ?_⟩
  exact RingHom.IsIntegral.trans _ _ hfInt
    (RingHom.isIntegral_of_surjective _ g.symm.surjective)
theorem finite_of_integral_chart {A : Type*} [CommRing A] [Algebra ℂ A]
    [𝓮               ℂ A] (f : Polynomial ℂ →ₐ[ℂ] A) (hf : f.toRingHom.IsIntegral) :
    let := f.toRingHom.toAlgebra
    Module.Finite (Polynomial ℂ) A := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ (Polynomial ℂ) A := IsScalarTower.of_algHom f
  let : 𝓮               (Polynomial ℂ) A :=
    𝓮.of_restrictScalars_finiteType               ℂ (Polynomial ℂ) A
  let : 𝓅               (Polynomial ℂ) A := ⟨hf⟩
  exact 𝕞                     
end
end DeterminantalFiniteCurve
end

section
namespace DeterminantalFiniteCurve
open Algebra Polynomial
open scoped nonZeroDivisors IntermediateField
noncomputable section
variable {R A : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [CommRing A] [IsDomain A] [Algebra R A] [Module.Finite R A] [Module.IsTorsionFree R A]
local instance fractionRingAlgebra (R K : Type*)
    [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K] : Algebra (FractionRing R) K :=
  FractionRing.liftAlgebra R K
private abbrev K (R : Type*) [CommRing R] := FractionRing R
private abbrev L (A : Type*) [CommRing A] := FractionRing A
private theorem clear_fraction (z : L A) :
    ∃ (d : R) (a : A), d ≠ 0 ∧ algebraMap R (L A) d * z = algebraMap A (L A) a := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A z
  have hib : IsIntegral R b := IsIntegral.of_finite R b
  let p := minpoly R b
  have hbL : algebraMap A (L A) b ≠ 0 :=
    fun h => (nonZeroDivisors.ne_zero hb) ((IsFractionRing.injective A (L A))
      (h.trans (map_zero _).symm))
  have hbi : IsIntegral (K R) (algebraMap A (L A) b) := IsIntegral.of_finite (K R) _
  have hp : p.coeff 0 ≠ 0 := by
    intro h
    apply minpoly.coeff_zero_ne_zero hbi hbL
    rw [minpoly.isIntegrallyClosed_eq_field_fractions (K R) (L A) hib, coeff_map, h, map_zero]
  have hroot : aeval b p = 0 := minpoly.aeval R b
  have hmul : aeval b (divX p) * b = algebraMap R A (-(p.coeff 0)) := by
    rw [← divX_mul_X_add p, map_add, map_mul, aeval_X, aeval_C] at hroot
    rw [map_neg, eq_neg_iff_add_eq_zero]
    exact hroot
  refine ⟨-(p.coeff 0), aeval b (divX p) * a, neg_ne_zero.mpr hp, ?_⟩
  rw [IsScalarTower.algebraMap_apply R A, ← hmul, map_mul, map_mul]
  field_simp
theorem exists_scalar_multiple (a : A) (ha : a ≠ 0) :
    ∃ (d : R) (b : A), d ≠ 0 ∧ a * b = algebraMap R A d := by
  let aL := algebraMap A (L A) a
  have haL : aL ≠ 0 := fun h => ha ((IsFractionRing.injective A (L A))
    (h.trans (map_zero _).symm))
  obtain ⟨d, b, hd, hb⟩ := clear_fraction (R := R) aL⁻¹
  refine ⟨d, b, hd, (IsFractionRing.injective A (L A)) ?_⟩
  rw [map_mul, ← hb, ← IsScalarTower.algebraMap_apply]
  change aL * (algebraMap R (L A) d * aL⁻¹) = _
  rw [mul_left_comm, mul_inv_cancel₀ haL, mul_one]
private theorem exists_integral_primitive [CharZero R] :
    ∃ α : A, 𝔃           (K R) {algebraMap A (L A) α} = ⊤ := by
  let : CharZero (K R) := charZero_of_injective_algebraMap (IsFractionRing.injective R _)
  obtain ⟨z, hz⟩ := Field.exists_primitive_element (K R) (L A)
  have hAlg : 𝔃           (K R) {z} = ⊤ := ċ                                        
      (fun x _ => (IsIntegral.of_finite (K R) x).isAlgebraic) hz
  obtain ⟨d, α, hd, hα⟩ := clear_fraction (R := R) z
  refine ⟨α, top_unique ?_⟩
  rw [← hAlg]
  apply Ċ               
  intro x hx
  have hx' : x = z := hx
  subst x
  let dK := algebraMap R (K R) d
  have hdK : dK ≠ 0 := fun h => hd ((IsFractionRing.injective R (K R)) (h.trans (map_zero _).symm))
  have hdL : algebraMap (K R) (L A) dK ≠ 0 := fun h => hdK ((algebraMap (K R) (L A)).injective (h.trans (map_zero _).symm))
  have he : z = dK⁻¹ • algebraMap A (L A) α := by
    rw [𝓏            , map_inv₀, ← hα, IsScalarTower.algebraMap_apply R (K R)]
    change z = (algebraMap (K R) (L A) dK)⁻¹ * (algebraMap (K R) (L A) dK * z)
    rw [inv_mul_cancel_left₀ hdL]
  rw [he]
  exact Subalgebra.smul_mem _ (𝔑                              _ _) _
omit [IsIntegrallyClosed R] [Module.Finite R A] in
private theorem exists_coordinate_relation (α : A)
    (hα : 𝔃           (K R) {algebraMap A (L A) α} = ⊤) (a : A) :
    ∃ (d : R) (q : Polynomial R), d ≠ 0 ∧ aeval α q = d • a := by
  rw [ĉ                                     , AlgHom.range_eq_top] at hα
  obtain ⟨p, hp⟩ := hα (algebraMap A (L A) a)
  let q := IsLocalization.integerNormalization (nonZeroDivisors R) p
  obtain ⟨d, hd, hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
  refine ⟨d, q, nonZeroDivisors.ne_zero hd, (IsFractionRing.injective A (L A)) ?_⟩
  have hq' : q.map (algebraMap R (K R)) = (algebraMap R (K R) d) • p := by
    rw [algebraMap_smul]
    exact hq
  rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap (K R) _ q, hq', map_smul, hp]
  simp [𝓏            , ← IsScalarTower.algebraMap_apply]
theorem exists_uniform_primitive [CharZero R] :
    ∃ (α : A) (d : R), d ≠ 0 ∧
      ((minpoly R α).map (algebraMap R (K R))).Separable ∧
      ∀ a : A, ∃ q : Polynomial R, aeval α q = d • a := by
  classical
  obtain ⟨α, hα⟩ := exists_integral_primitive (R := R) (A := A)
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := A)
  choose d q hd hq using fun i => exists_coordinate_relation α hα (s i)
  let D := ∏ i, d i
  have hD : D ≠ 0 := 𝒽.mpr                    (fun i _ => hd i)
  refine ⟨α, D, hD, ?_, ?_⟩
  · rw [← minpoly.isIntegrallyClosed_eq_field_fractions (K R) (L A) (IsIntegral.of_finite R α)]
    let : CharZero (K R) := charZero_of_injective_algebraMap (IsFractionRing.injective R _)
    exact (minpoly.irreducible (IsIntegral.of_finite (K R) _)).separable
  · intro a
    let P : Submodule R A := (((aeval α : Polynomial R →ₐ[R] A).range).toSubmodule).comap
      (D • LinearMap.id)
    have hP : P = ⊤ := by
      apply top_unique
      rw [← hs, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change D • s i ∈ (aeval α : Polynomial R →ₐ[R] A).range
      let c := ∏ j ∈ 𝒝.erase        i, d j
      have hc : c * d i = D := ķ                    _ _ (𝒡            _)
      refine ⟨C c * q i, ?_⟩
      change (aeval α : Polynomial R →ₐ[R] A) (C c * q i) = D • s i
      rw [map_mul, aeval_C, hq i, ← 𝓏            , smul_smul, hc]
    have ha : a ∈ P := hP.symm ▸ trivial
    exact ha
end
end DeterminantalFiniteCurve
end

section
namespace DeterminantalFiniteCurve
open Polynomial
open scoped nonZeroDivisors
section Bezout
variable {R : Type*} [CommRing R] [IsDomain R]
theorem exists_derivative_bezout (P : Polynomial R)
    (hP : (P.map (algebraMap R (FractionRing R))).Separable) :
    ∃ (d : R) (U V : Polynomial R), d ≠ 0 ∧ U * P + V * P.derivative = C d := by
  let K := FractionRing R
  let f := algebraMap R K
  obtain ⟨u, v, huv⟩ := hP
  let U := IsLocalization.integerNormalization (nonZeroDivisors R) u
  let V := IsLocalization.integerNormalization (nonZeroDivisors R) v
  obtain ⟨a, ha, hU⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) u
  obtain ⟨b, hb, hV⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) v
  change U.map f = a • u at hU
  change V.map f = b • v at hV
  refine ⟨a * b, C b * U, C a * V,
    mul_ne_zero (nonZeroDivisors.ne_zero ha) (nonZeroDivisors.ne_zero hb), ?_⟩
  apply 𝕲                     (f := f) (IsFractionRing.injective R K)
  rw [𝔫              , 𝓛              , 𝓛              , 𝓛              , 𝓛              , map_C, map_C, map_C, hU, hV, ← derivative_map]
  change u * P.map f + v * (P.map f).derivative = 1 at huv
  have ha' : a • u = C (f a) * u := by
    rw [← algebraMap_smul K a u, C_mul']
  have hb' : b • v = C (f b) * v := by
    rw [← algebraMap_smul K b v, C_mul']
  rw [ha', hb', f.map_mul, C_mul, ← mul_one (C (f a) * C (f b)), ← huv]
  ring
end Bezout
section Reconstruction
variable {R A E : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [CommRing A] [IsDomain A] [Algebra R A] [Field E]
theorem exists_fiber_point [Module.IsTorsionFree R A] (α : A) (hint : IsIntegral R α) (d : R)
    (hcoord : ∀ a : A, ∃ q : Polynomial R, aeval α q = d • a)
    (f : R →+* E) (hd : f d ≠ 0) (z : E) (hz : (minpoly R α).eval₂ f z = 0) :
    ∃ g : A →+* E, g.comp (algebraMap R A) = f ∧ g α = z ∧
      ∀ (a : A) (q : Polynomial R), aeval α q = d • a → g a = q.eval₂ f z / f d := by
  classical
  let evA : Polynomial R →+* A := (aeval α).toRingHom
  let evE : Polynomial R →+* E := eval₂RingHom f z
  choose q hq using hcoord
  have hzero {p : Polynomial R} (hp : evA p = 0) : evE p = 0 := by
    obtain ⟨r, rfl⟩ := (minpoly.isIntegrallyClosed_dvd_iff hint p).mp hp
    rw [map_mul, show evE (minpoly R α) = 0 from hz, zero_mul]
  have heq {p₁ p₂ : Polynomial R} (he : evA p₁ = evA p₂) : evE p₁ = evE p₂ := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hzero (by rw [map_sub, he, sub_self])
  let δ := f d
  have hδ : evE (C d) = δ := eval₂_C _ _
  have hq' (a : A) : evA (q a) = algebraMap R A d * a := by
    exact (hq a).trans (𝓏             d a)
  have hC (c : R) : evA (C c) = algebraMap R A c := aeval_C α c
  let g : A →+* E :=
    { toFun := fun a => evE (q a) / δ
      map_one' := by
        have hh : evE (q 1) = δ := by
          rw [← hδ]
          exact heq (by rw [hq', mul_one, hC])
        change evE (q 1) / δ = 1
        rw [hh, div_self hd]
      map_mul' a b := by
        have hh : δ * evE (q (a * b)) = evE (q a) * evE (q b) := by
          rw [← hδ, ← map_mul, ← map_mul]
          apply heq
          rw [map_mul, map_mul, hC, hq', hq', hq']
          ring
        change evE (q (a * b)) / δ = evE (q a) / δ * (evE (q b) / δ)
        rw [div_mul_div_comm, div_eq_div_iff hd (mul_ne_zero hd hd)]
        rw [← hh]
        ring
      map_zero' := by
        change evE (q 0) / δ = 0
        rw [hzero (by rw [hq', mul_zero]), zero_div]
      map_add' a b := by
        have hh : evE (q (a + b)) = evE (q a) + evE (q b) := by
          rw [← map_add]
          apply heq
          rw [map_add, hq', hq', hq', mul_add]
        change evE (q (a + b)) / δ = evE (q a) / δ + evE (q b) / δ
        rw [hh, add_div] }
  have hg (a : A) (p : Polynomial R) (hp : aeval α p = d • a) :
      g a = p.eval₂ f z / δ := by
    change evE (q a) / δ = evE p / δ
    rw [heq ((hq a).trans hp.symm : evA (q a) = evA p)]
  refine ⟨g, ?_, ?_, hg⟩
  · ext c
    change g (algebraMap R A c) = f c
    rw [hg _ (C (d * c)) (by simp [𝓏            ])]
    rw [eval₂_C, map_mul, mul_comm, mul_div_cancel_right₀ _ hd]
  · rw [hg _ (C d * X) (by simp [𝓏            ])]
    rw [eval₂_mul, eval₂_C, eval₂_X, mul_comm, mul_div_cancel_right₀ _ hd]
omit [IsDomain R] [IsIntegrallyClosed R] [IsDomain A] in
theorem fiber_point_apply (α : A) (d : R) (f : R →+* E) (hd : f d ≠ 0)
    (g : A →+* E) (hg : g.comp (algebraMap R A) = f)
    (a : A) (q : Polynomial R) (hq : aeval α q = d • a) :
    g a = q.eval₂ f (g α) / f d := by
  have he (p : Polynomial R) : g (aeval α p) = p.eval₂ f (g α) := by
    rw [aeval_def, hom_eval₂, hg]
  rw [← he, hq, 𝓏            , map_mul, ← RingHom.comp_apply, hg, mul_comm,
    mul_div_cancel_right₀ _ hd]
end Reconstruction
end DeterminantalFiniteCurve
end

section
namespace DeterminantalFiniteCurve
noncomputable section
theorem exists_extension_point {k B A : Type*} [Field k] [IsAlgClosed k]
    [CommRing B] [CommRing A] [Algebra k B] [Algebra k A] [Algebra B A]
    [IsScalarTower k B A] [𝓅               B A] (hinj : 𝒞               (algebraMap B A))
    (f : B →ₐ[k] k) : ∃ g : A →ₐ[k] k, g.comp (IsScalarTower.toAlgHom k B A) = f := by
  let P := RingHom.ker f.toRingHom
  have hf : 𝓫                f := fun c => ⟨algebraMap k B c, by simp⟩
  let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective f.toRingHom hf
  have hker : RingHom.ker (algebraMap B A) ≤ P := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral P hker
  let : Q.IsMaximal := hQ
  let τ : A →ₐ[k] (A ⧸ Q) := Ideal.Quotient.mkₐ k Q
  have hkey (b : B) : τ (algebraMap B A b) = algebraMap k (A ⧸ Q) (f b) := by
    have hzero : b - algebraMap k B (f b) ∈ P := by
      change f (b - algebraMap k B (f b)) = 0
      simp
    rw [← hQp] at hzero
    have hz : algebraMap B A (b - algebraMap k B (f b)) ∈ Q := hzero
    have hq : τ (algebraMap B A (b - algebraMap k B (f b))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rwa [map_sub, map_sub, ← IsScalarTower.algebraMap_apply, AlgHom.commutes, sub_eq_zero] at hq
  have hEq : (algebraMap k (A ⧸ Q)).comp f.toRingHom = τ.toRingHom.comp (algebraMap B A) :=
    RingHom.ext fun b => (hkey b).symm
  have hInt : (algebraMap k (A ⧸ Q)).IsIntegral := by
    apply RingHom.IsIntegral.tower_top f.toRingHom
    rw [hEq]
    exact RingHom.IsIntegral.trans _ _ (𝕝                          (R := B))
      (RingHom.isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective k Q))
  let e : k ≃ₐ[k] (A ⧸ Q) := AlgEquiv.ofBijective (𝕢         _ _)
    (IsAlgClosed.ringHom_bijective_of_isIntegral _ hInt)
  refine ⟨e.symm.toAlgHom.comp τ, ?_⟩
  apply AlgHom.ext
  intro b
  apply e.injective
  change e (e.symm (τ (algebraMap B A b))) = algebraMap k (A ⧸ Q) (f b)
  rw [e.apply_symm_apply]
  exact hkey b
open Polynomial
theorem exists_point_of_root {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra (Polynomial ℂ) A] [IsScalarTower ℂ (Polynomial ℂ) A]
    [Module.Finite (Polynomial ℂ) A] [Module.IsTorsionFree (Polynomial ℂ) A]
    (β : A) (t z : ℂ) (hz : (minpoly (Polynomial ℂ) β).eval₂ (evalRingHom t) z = 0) :
    ∃ e : A →ₐ[ℂ] ℂ, e ((algebraMap (Polynomial ℂ) A) X) = t ∧ e β = z := by
  let R := Polynomial ℂ
  let B := 𝔃           R ({β} : Set A)
  let f : R →ₐ[ℂ] ℂ := aeval t
  let p := minpoly R β
  let βB : B := ⟨β, 𝔑                              _ _⟩
  let hβ : IsIntegral R β := IsIntegral.of_finite R β
  let eB : AdjoinRoot p ≃ₐ[R] B := minpoly.equivAdjoin hβ
  have hβB : eB (AdjoinRoot.root p) = βB := by
    apply Subtype.ext
    exact AdjoinRoot.Minpoly.coe_toAdjoin_mk_X (R := R) (x := β)
  let gP : AdjoinRoot p →ₐ[ℂ] ℂ := AdjoinRoot.liftAlgHom p f z hz
  let gB : B →ₐ[ℂ] ℂ := gP.comp (eB.symm.toAlgHom.restrictScalars ℂ)
  let : 𝓅               B A := 𝕛                         (R := R) (S := B) (T := A)
  obtain ⟨e, he⟩ := exists_extension_point (A := A) Subtype.coe_injective gB
  have heB (b : B) : e (algebraMap B A b) = gB b := DFunLike.congr_fun he b
  refine ⟨e, ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply R B A, heB]
    change gP (eB.symm (algebraMap R B X)) = t
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq]
    exact (AdjoinRoot.liftAlgHom_of p f z hz X).trans (aeval_X t)
  · change e (algebraMap B A βB) = z
    rw [heB, ← hβB]
    change gP (eB.symm (eB (AdjoinRoot.root p))) = z
    rw [AlgEquiv.symm_apply_apply]
    exact AdjoinRoot.liftAlgHom_root p f z hz
end
end DeterminantalFiniteCurve
end

section
namespace DeterminantalFiniteCurve
open DeterminantalCurveFiber DeterminantalSpectralChart
noncomputable section
abbrev Base := Polynomial ℂ
abbrev PlanePolynomial := Polynomial Base
structure PlaneModel {n : ℕ} (I : Ideal (Pol n)) where
  parameter : Pol n
  primitive : Pol n
  equation : PlanePolynomial
  monic : equation.Monic
  irreducible : Irreducible equation
  denominator : Base
  denominator_ne : denominator ≠ 0
  derivativeDenominator : Base
  derivativeDenominator_ne : derivativeDenominator ≠ 0
  bezoutLeft : PlanePolynomial
  bezoutRight : PlanePolynomial
  bezout : bezoutLeft * equation + bezoutRight * equation.derivative = 𝔝         derivativeDenominator
  coordinate : Fin n → PlanePolynomial
  point_isRoot : ∀ x ∈ 𝒠                   ℂ I,
    equation.eval₂ (𝒥                   (𝒜               x parameter))
      (𝒜               x primitive) = 0
  point_coordinate : ∀ x ∈ 𝒠                   ℂ I,
    denominator.eval (𝒜               x parameter) ≠ 0 → ∀ i,
      x i = (coordinate i).eval₂ (𝒥                   (𝒜               x parameter))
        (𝒜               x primitive) / denominator.eval (𝒜               x parameter)
  root_isPoint : ∀ t z, denominator.eval t ≠ 0 →
    equation.eval₂ (𝒥                   t) z = 0 →
    let x : Fin n → ℂ := fun i => (coordinate i).eval₂ (𝒥                   t) z / denominator.eval t
    x ∈ 𝒠                   ℂ I ∧ 𝒜               x parameter = t ∧
      𝒜               x primitive = z
  marker : ∀ b : Pol n, ∃ P : PlanePolynomial, P.Monic ∧
    (∀ x ∈ 𝒠                   ℂ I,
      P.eval₂ (𝒥                   (𝒜               x parameter))
        (𝒜               x b) = 0) ∧
    (∀ t z : ℂ, P.eval₂ (𝒥                   t) z = 0 →
      ∃ x ∈ 𝒠                   ℂ I, 𝒜               x parameter = t ∧ 𝒜               x b = z)
  parameter_zeros_finite : ∀ b : Pol n,
    (∃ x ∈ 𝒠                   ℂ I, 𝒜               x b ≠ 0) →
    𝔧       {t : ℂ | ∃ y ∈ 𝒠                   ℂ I, 𝒜               y parameter = t ∧ 𝒜               y b = 0}
private theorem map_eval_of_comp {A E R : Type*} [CommRing R] [CommRing A] [CommRing E]
    [Algebra R A] (g : A →+* E) (f : R →+* E) (h : g.comp (algebraMap R A) = f)
    (r : A) (P : Polynomial R) : g (𝓍             r P) = P.eval₂ f (g r) := by
  rw [𝕺                , Polynomial.hom_eval₂, h]
theorem exists_planeModel {n : ℕ} (I : Ideal (Pol n)) [I.IsPrime]
    (f : Base →ₐ[ℂ] (Pol n ⧸ I)) (hfinj : 𝒞               f) (hf : f.toRingHom.IsIntegral) :
    Nonempty (PlaneModel I) := by
  classical
  let A := Pol n ⧸ I
  let : Algebra Base A := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ Base A := IsScalarTower.of_algHom f
  let : Module.Finite Base A := finite_of_integral_chart f hf
  let : Module.IsTorsionFree Base A := Module.isTorsionFree_iff_algebraMap_injective.mpr hfinj
  let π : Pol n →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I
  obtain ⟨α, d, hd, hsep, hcoord⟩ := exists_uniform_primitive (R := Base) (A := A)
  obtain ⟨ds, U, V, hds, huv⟩ := exists_derivative_bezout (minpoly Base α) hsep
  let tA := f 𝔈        
  obtain ⟨tP, htP⟩ := Ideal.Quotient.mkₐ_surjective ℂ I tA
  obtain ⟨αP, hαP⟩ := Ideal.Quotient.mkₐ_surjective ℂ I α
  choose q hq using fun i : Fin n => hcoord (π (𝓔           i))
  have hi : IsIntegral Base α := IsIntegral.of_finite Base α
  let ev (x : Fin n → ℂ) (hx : x ∈ 𝒠                   ℂ I) : A →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ I (𝒜               x) (fun p hp => hx p hp)
  have hev (x : Fin n → ℂ) (hx : x ∈ 𝒠                   ℂ I) (p : Pol n) :
      ev x hx (π p) = 𝒜               x p := rfl
  have htP' : π tP = tA := htP
  have hαP' : π αP = α := hαP
  have ht (x : Fin n → ℂ) (hx : x ∈ 𝒠                   ℂ I) :
      ev x hx tA = 𝒜               x tP := by
    rw [← htP', hev]
  have hα (x : Fin n → ℂ) (hx : x ∈ 𝒠                   ℂ I) :
      ev x hx α = 𝒜               x αP := by
    rw [← hαP', hev]
  have hext (x : Fin n → ℂ) (hx : x ∈ 𝒠                   ℂ I) :
      (ev x hx).toRingHom.comp (algebraMap Base A) = 𝒥                   (𝒜               x tP) := by
    have he : (ev x hx).comp f = 𝓍             (𝒜               x tP) := by
      apply 𝔡                 
      simp only [AlgHom.comp_apply, 𝕻              ]
      exact ht x hx
    apply DFunLike.ext
    intro p
    change ((ev x hx).comp f) p = p.eval (𝒜               x tP)
    rw [he]
    simp
  refine ⟨{ parameter := tP, primitive := αP, equation := minpoly Base α, monic := minpoly.monic hi,
            irreducible := minpoly.irreducible hi,
            denominator := d, denominator_ne := hd, derivativeDenominator := ds,
            derivativeDenominator_ne := hds, bezoutLeft := U, bezoutRight := V, bezout := huv,
            coordinate := q, point_isRoot := ?_, point_coordinate := ?_, root_isPoint := ?_,
            marker := ?_, parameter_zeros_finite := ?_ }⟩
  · intro x hx
    have he := map_eval_of_comp (ev x hx).toRingHom _ (hext x hx) α (minpoly Base α)
    change ev x hx (𝓍             α (minpoly Base α)) =
      (minpoly Base α).eval₂ (𝒥                   (𝒜               x tP)) (ev x hx α) at he
    rw [minpoly.aeval, map_zero, hα x hx] at he
    exact he.symm
  · intro x hx hd' i
    have he := fiber_point_apply α d _ hd' (ev x hx).toRingHom (hext x hx) _ (q i) (hq i)
    change ev x hx (π (𝓔           i)) =
      (q i).eval₂ (𝒥                   (𝒜               x tP)) (ev x hx α) /
        d.eval (𝒜               x tP) at he
    rw [hev, 𝓖                , hα x hx] at he
    exact he
  · intro t z hd' hz x
    obtain ⟨g, hg, hγα, hγq⟩ := exists_fiber_point α hi d hcoord (𝒥                   t) hd' z hz
    let e : A →ₐ[ℂ] ℂ :=
      { g with
        commutes' := fun c => by
          change g (algebraMap ℂ A c) = c
          rw [IsScalarTower.algebraMap_apply ℂ Base A]
          change (g.comp (algebraMap Base A)) (algebraMap ℂ Base c) = c
          rw [hg, 𝔚                      , 𝕹                    , 𝔯             ] }
    have he : e.comp π = 𝒜               x := by
      apply 𝓀                   
      intro i
      rw [AlgHom.comp_apply, 𝓖                ]
      exact hγq _ (q i) (hq i)
    have hev' (p : Pol n) : 𝒜               x p = g (π p) := by
      rw [← he]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [hev', show π p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    · rw [hev', htP']
      change (g.comp (algebraMap Base A)) 𝔈         = t
      rw [hg, 𝔚                      , 𝔮             ]
    · rw [hev', hαP', hγα]
  · intro b
    let β := π b
    let P := minpoly Base β
    have hβ : IsIntegral Base β := IsIntegral.of_finite Base β
    refine ⟨P, minpoly.monic hβ, ?_, ?_⟩
    · intro x hx
      have he := map_eval_of_comp (ev x hx).toRingHom _ (hext x hx) β P
      change ev x hx (𝓍             β P) =
        P.eval₂ (𝒥                   (𝒜               x tP)) (ev x hx β) at he
      rw [show 𝓍             β P = 0 from minpoly.aeval Base β, map_zero] at he
      rw [show ev x hx β = 𝒜               x b from hev x hx b] at he
      exact he.symm
    · intro t z hz
      obtain ⟨e, heX, heβ⟩ := exists_point_of_root β t z hz
      let x : Fin n → ℂ := fun i => e (π (𝓔           i))
      have he : e.comp π = 𝒜               x := by
        apply 𝓀                   
        intro i
        simp [x]
      have hev' (p : Pol n) : 𝒜               x p = e (π p) := by
        rw [← he]
        rfl
      refine ⟨x, ?_, ?_, ?_⟩
      · intro p hp
        rw [hev', show π p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
      · rw [hev', htP']
        exact heX
      · rw [hev']
        exact heβ
  · intro b hb
    obtain ⟨x, hx, hb0⟩ := hb
    have hb' : π b ≠ 0 := by
      intro hzero
      apply hb0
      rw [← hev x hx b, hzero, map_zero]
    obtain ⟨d', B, hd', hB⟩ := exists_scalar_multiple (R := Base) (A := A) _ hb'
    apply (𝒵                               hd').subset
    rintro t ⟨y, hy, hyt, hyb⟩
    have he := DFunLike.congr_fun (hext y hy) d'
    change ev y hy ((algebraMap Base A) d') = d'.eval (𝒜               y tP) at he
    rw [← hB, map_mul, hev y hy b, hyb, zero_mul, hyt] at he
    exact he.symm
theorem exists_varying_contact_plane (x : Fin 6 → ℂ) (hx : Distinct x) (p₀ : Perm)
    (T : Finset Perm) (href : p₀ ∈ T) (hT : T.card ≤ 6) (openPolynomial : Pol 6)
    (hOpen : 𝒜               x openPolynomial ≠ 0) :
    ∃ Q : Ideal (Pol 6), Q.IsPrime ∧ x ∈ 𝒠                   ℂ Q ∧
      Nonempty (PlaneModel Q) ∧
      (∀ y ∈ 𝒠                   ℂ Q, ∀ p ∈ T, chartGap y p₀ p = chartGap x p₀ p) ∧
      ∃ y ∈ 𝒠                   ℂ Q, 𝒜               y openPolynomial ≠ 0 ∧
        ∃ q ∉ T, chartGap y p₀ q ≠ chartGap x p₀ q := by
  obtain ⟨P,hP,hlt,_,hFixed,_⟩ := exists_varying_contact_fiber x hx p₀ T href hT openPolynomial hOpen
  obtain ⟨Q,hPQ,hQlt,hQ,f,hfInj,hfInt⟩ := DeterminantalFiniteCurve.exists_prime_curve x P hlt
  have hxQ : x ∈ 𝒠                   ℂ Q := by
    intro g hg
    exact (𝕭                                          x g).mp (hQlt.le hg)
  have hFixedQ (y : Fin 6 → ℂ) (hy : y ∈ 𝒠                   ℂ Q) (p : Perm) (hp : p ∈ T) :
      chartGap y p₀ p = chartGap x p₀ p :=
    hFixed y ((𝕬                             (K := ℂ) hPQ) hy) p hp
  obtain ⟨y,hyx,hyQ,hyOpen⟩ := exists_second_point x Q hQlt openPolynomial hOpen
  refine ⟨Q,hQ,hxQ,exists_planeModel Q f hfInj hfInt,hFixedQ,y,hyQ,hyOpen,?_⟩
  by_contra! hgaps
  apply hyx
  symm
  exact chartGap_injective hx p₀ (fun p => by
    by_cases hmem : p ∈ T
    · exact (hFixedQ y hyQ p hmem).symm
    · exact (hgaps p hmem).symm)
end
end DeterminantalFiniteCurve
end

section
namespace DeterminantalFiniteCurve
open DeterminantalCurveFiber DeterminantalSpectralChart Filter Set
open scoped OnePoint Topology
structure CompactCurveSpectra (I : Ideal (Pol 6)) (x₀ : Fin 6 → ℂ) where
  X : Type
  [topology : TopologicalSpace X]
  [compact : CompactSpace X]
  [connected : ConnectedSpace X]
  base : X → OnePoint ℂ
  base_continuous : Continuous base
  spectrum : X → Fin 6 → ℂ
  marked : X
  marked_finite : base marked ≠ ∞
  marked_spectrum : spectrum marked = x₀
  exists_infty : ∃ x, base x = ∞
  exists_distinct_finite_spectrum : ∃ x, base x ≠ ∞ ∧ spectrum x ≠ x₀
  finite_curve : ∀ x, base x ≠ ∞ → spectrum x ∈ 𝒠                   ℂ I
  finite_continuous : ContinuousOn spectrum {x | base x ≠ ∞}
  finite_chart : ∀ x, base x ≠ ∞ → ∃ e : OpenPartialHomeomorph ℂ X,
    (0 : ℂ) ∈ e.source ∧ e 0 = x ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, DifferentiableAt ℂ (fun w => spectrum (e w) i) z
  infinite_chart : ∀ x, base x = ∞ → ∃ e : OpenPartialHomeomorph ℂ X,
    (0 : ℂ) ∈ e.source ∧ e 0 = x ∧
      (∀ i, MeromorphicAt (fun z => spectrum (e z) i) 0) ∧
      (∀ᶠ z in 𝓝[≠] (0 : ℂ), base (e z) ≠ ∞ ∧ Distinct (spectrum (e z)))
instance compactCurveTopology {I : Ideal (Pol 6)} {x : Fin 6 → ℂ}
    (C : CompactCurveSpectra I x) : TopologicalSpace C.X := C.topology
instance compactCurveCompact {I : Ideal (Pol 6)} {x : Fin 6 → ℂ}
    (C : CompactCurveSpectra I x) : CompactSpace C.X := C.compact
instance compactCurveConnected {I : Ideal (Pol 6)} {x : Fin 6 → ℂ}
    (C : CompactCurveSpectra I x) : ConnectedSpace C.X := C.connected
end DeterminantalFiniteCurve
end

section
namespace DeterminantalSeven
open Filter Set DeterminantalContacts DeterminantalSpectralChart
open DeterminantalCurveFiber DeterminantalFiniteCurve DeterminantalTerminal DeterminantalMatching
open scoped OnePoint Topology
abbrev actualChartGap (s : Label) (x : Fin 6 → ℂ) (p : Label) : ℂ :=
  chartMatching x s - chartMatching x p
abbrev MatchingGapLimit (s : Label) (d : Label → ℂ) : Prop :=
  (∃ a b : Point → ℂ, ∀ p, d p = matchingProduct a b s - matchingProduct a b p) ∨
  (∃ y : Fin 14 → ℂ, constantHessian y = 0 ∧ ∀ p, d p = project y s - project y p)
private theorem actualGap_limit (s : Label) (x : Fin 6 → ℂ) :
    MatchingGapLimit s (actualChartGap s x) := by
  obtain ⟨a, b, hab⟩ := realize_chart_spectra x
  refine Or.inl ⟨a, fun i => -b i, fun p => ?_⟩
  simpa only [actualChartGap, chartMatching, matchingProduct, sub_eq_add_neg] using
    congrArg₂ (fun u v : ℂ => u - v) (hab (asPerm s)) (hab (asPerm p))
private theorem differentiable_chartMatching {x : ℂ → Fin 6 → ℂ} {z : ℂ}
    (h : ∀ i, DifferentiableAt ℂ (fun v => x v i) z) (p : Label) :
    DifferentiableAt ℂ (fun v => chartMatching (x v) p) z := by
  unfold chartMatching DeterminantalSpectralChart.product
  exact ((((h _).mul (h _).neg).mul ((differentiableAt_const _).sub (h _))).mul
    ((h _).sub (h _)))
private theorem meromorphic_chartMatching {x : ℂ → Fin 6 → ℂ}
    (h : ∀ i, MeromorphicAt (fun v => x v i) 0) (p : Label) :
    MeromorphicAt (fun v => chartMatching (x v) p) 0 := by
  unfold chartMatching DeterminantalSpectralChart.product
  exact ((((h _).mul (h _).neg).mul ((MeromorphicAt.const 1 0).sub (h _))).mul
    ((h _).sub (h _)))
private theorem finiteMarks_injective {x : Fin 6 → ℂ} (hx : Distinct x) :
    𝒞               (finiteMarks x) := by
  intro i j hij
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [finiteMarks, hx.2.1, hx.2.2.1, Ne.symm hx.2.1, Ne.symm hx.2.2.1] at hij ⊢
  · fin_cases i <;> simp [finiteMarks] at hij
    · exact ((hx.2.2.2.2 j).1 hij.symm).elim
    · exact ((hx.2.2.2.2 j).2.1 hij.symm).elim
    · exact ((hx.2.2.2.2 j).2.2 hij.symm).elim
  · fin_cases j <;> simp [finiteMarks] at hij
    · exact ((hx.2.2.2.2 i).1 hij).elim
    · exact ((hx.2.2.2.2 i).2.1 hij).elim
    · exact ((hx.2.2.2.2 i).2.2 hij).elim
  · exact congrArg Sum.inr (hx.2.2.2.1 hij)
private theorem meromorphic_finiteMarks (x : ℂ → Fin 6 → ℂ)
    (hx : ∀ i, MeromorphicAt (fun v => x v i) 0) :
    ∀ i, MeromorphicAt (fun v => finiteMarks (x v) i) 0 := by
  rintro (i | j)
  · fin_cases i
    · exact MeromorphicAt.const 0 0
    · exact MeromorphicAt.const 1 0
    · exact hx 1
  · exact hx (colIndex j)
private theorem matching_gap_eventually_differentiable {f : ℂ → ℂ} (h : MeromorphicAt f 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ f z := by
  obtain ⟨n, a, ha, heq⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp h
  have ha' := 𝓆.mp                                               ha
  have he' := (eventually_nhdsWithin_iff.mp heq).eventually_nhds
  filter_upwards [ha'.filter_mono nhdsWithin_le_nhds, he'.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hza hze hz
  have hz0 : z ≠ 0 := hz
  have hlin : DifferentiableAt ℂ (fun w : ℂ => w - 0) z := by fun_prop
  have hpoly : DifferentiableAt ℂ (fun w : ℂ => (w - 0) ^ n • a w) z :=
    (hlin.zpow (Or.inl (sub_ne_zero.mpr hz0))).smul hza
  apply hpoly.congr_of_eventuallyEq
  filter_upwards [hze, eventually_ne_nhds hz0] with w hw hw0
  exact hw hw0
private structure EndData {I : Ideal (Pol 6)} {x₀ : Fin 6 → ℂ}
    (C : CompactCurveSpectra I x₀) (s : Label) (x : C.X) where
  chart : OpenPartialHomeomorph ℂ C.X
  chart_zero : (0 : ℂ) ∈ chart.source
  chart_center : chart 0 = x
  order : ℕ
  leading : Label → ℂ → ℂ
  analytic : ∀ p, AnalyticAt ℂ (leading p) 0
  finite_near : ∀ᶠ z in 𝓝[≠] (0 : ℂ), C.base (chart z) ≠ ∞
  scaled : ∀ p, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
    z ^ order * actualChartGap s (C.spectrum (chart z)) p = leading p z
  differentiable : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ p,
    DifferentiableAt ℂ (fun w => actualChartGap s (C.spectrum (chart w)) p) z
  nonzero : order = 0 ∨ ∃ p, leading p 0 ≠ 0
  classified : MatchingGapLimit s (fun p => leading p 0)
private theorem exists_endData {I : Ideal (Pol 6)} {x₀ : Fin 6 → ℂ}
    (C : CompactCurveSpectra I x₀) (s : Label) (x : C.X)
    (hx : C.base x = ∞) : Nonempty (EndData C s x) := by
  obtain ⟨e, h0, he, hm, hd⟩ := C.infinite_chart x hx
  let f (p : Label) (z : ℂ) := actualChartGap s (C.spectrum (e z)) p
  have hf (p : Label) : MeromorphicAt (f p) 0 :=
    (meromorphic_chartMatching hm s).sub (meromorphic_chartMatching hm p)
  obtain ⟨n, a, han, hscale, hn⟩ := exists_common_laurent_order f hf
  refine ⟨⟨e, h0, he, n, a, han, hd.mono (fun z h => h.1), hscale,
    𝒭.mpr                  (fun p => matching_gap_eventually_differentiable (hf p)), hn, ?_⟩⟩
  apply classify_matching_gap_limit (fun z => C.spectrum (e z)) s n _ (meromorphic_chartMatching hm s)
    (meromorphic_finiteMarks _ hm)
  · intro i j hij htop
    have hz := meromorphicOrderAt_eq_top_iff.mp htop
    have hfalse : ∀ᶠ z in 𝓝[≠] (0 : ℂ), False := (hz.and hd).mono fun z h =>
      hij (finiteMarks_injective h.2.2 (sub_eq_zero.mp h.1))
    obtain ⟨_, hf⟩ := hfalse.exists
    exact hf
  · intro p
    have heq : (fun z => z ^ n * f p z) =ᶠ[𝓝[≠] (0 : ℂ)] a p := hscale p
    exact ((han p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
structure MatchingGapCurve {I : Ideal (Pol 6)} {x₀ : Fin 6 → ℂ}
    (C : CompactCurveSpectra I x₀) (s : Label) where
  gap : Label → C.X → ℂ
  regular : Set C.X
  regular_open : IsOpen regular
  finite_regular : ∀ x, C.base x ≠ ∞ → x ∈ regular
  finite_gap : ∀ x, C.base x ≠ ∞ → ∀ p, gap p x = actualChartGap s (C.spectrum x) p
  regular_continuous : ∀ p, ContinuousOn (gap p) regular
  regular_chart : ∀ x ∈ regular, ∃ e : OpenPartialHomeomorph ℂ C.X,
    (0 : ℂ) ∈ e.source ∧ e 0 = x ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ p, DifferentiableAt ℂ (gap p ∘ e) z
  regular_limit : ∀ x ∈ regular, MatchingGapLimit s (fun p => gap p x)
  fixed_regular : ∀ p c, (∀ y, C.base y ≠ ∞ → actualChartGap s (C.spectrum y) p = c) →
    ∀ y ∈ regular, gap p y = c
  pole_chart : ∀ x ∉ regular, ∃ (e : OpenPartialHomeomorph ℂ C.X) (n : ℕ)
      (a : Label → ℂ → ℂ),
    (0 : ℂ) ∈ e.source ∧ e 0 = x ∧ 0 < n ∧
    (∀ p, AnalyticAt ℂ (a p) 0) ∧ (∃ p, a p 0 ≠ 0) ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), e z ∈ regular ∧
      ∀ p, DifferentiableAt ℂ (gap p ∘ e) z ∧ z ^ n * gap p (e z) = a p z) ∧
    MatchingGapLimit s (fun p => a p 0) ∧
    ∀ p c, (∀ y, C.base y ≠ ∞ → actualChartGap s (C.spectrum y) p = c) → a p 0 = 0
noncomputable def matchingGapCurve {I : Ideal (Pol 6)} {x₀ : Fin 6 → ℂ}
    (C : CompactCurveSpectra I x₀) (s : Label) : MatchingGapCurve C s := by
  classical
  let E (x : C.X) (hx : C.base x = ∞) := (exists_endData C s x hx).some
  let F : Set C.X := {x | C.base x ≠ ∞}
  let S : Set C.X := F ∪ {x | ∃ hx : C.base x = ∞, (E x hx).order = 0}
  let g (p : Label) (x : C.X) : ℂ :=
    if hx : C.base x = ∞ then (E x hx).leading p 0 else actualChartGap s (C.spectrum x) p
  have hF : IsOpen F := C.base_continuous.isOpen_preimage _ isClosed_singleton.isOpen_compl
  have hfg (x : C.X) (hx : x ∈ F) (p : Label) : g p x = actualChartGap s (C.spectrum x) p :=
    dif_neg hx
  have hS : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases hx with hx | ⟨hb, ho⟩
    · exact mem_of_superset (hF.mem_nhds hx) Set.subset_union_left
    · let a := E x hb
      have he : ∀ᶠ z in 𝓝 (0 : ℂ), a.chart z ∈ S := by
        filter_upwards [eventually_nhdsWithin_iff.mp a.finite_near] with z hz
        by_cases h0 : z = 0
        · subst z
          rw [a.chart_center]
          exact Or.inr ⟨hb, ho⟩
        · exact Or.inl (hz h0)
      change ∀ᶠ y in 𝓝 x, y ∈ S
      simpa only [a.chart_center] using
        (a.chart.eventually_nhds (fun y => y ∈ S) a.chart_zero).mpr he
  have hcharts (x : C.X) (hx : x ∈ S) : ∃ e : OpenPartialHomeomorph ℂ C.X,
      (0 : ℂ) ∈ e.source ∧ e 0 = x ∧
        ∀ᶠ z in 𝓝 (0 : ℂ), ∀ p, DifferentiableAt ℂ (g p ∘ e) z := by
    rcases hx with hx | ⟨hb, ho⟩
    · obtain ⟨e, h0, he, hd⟩ := C.finite_chart x hx
      have hEF : ∀ᶠ z in 𝓝 (0 : ℂ), e z ∈ F :=
        (e.continuousAt h0).eventually (hF.mem_nhds (he.symm ▸ hx))
      refine ⟨e, h0, he, ?_⟩
      filter_upwards [hd, hEF.eventually_nhds] with z hz hzF
      intro p
      apply ((differentiable_chartMatching hz s).sub (differentiable_chartMatching hz p)).congr_of_eventuallyEq
      exact hzF.mono (fun v hv => hfg (e v) hv p)
    · let a := E x hb
      refine ⟨a.chart, a.chart_zero, a.chart_center, 𝒭.mpr                  ?_⟩
      intro p
      have heq : (g p ∘ a.chart) =ᶠ[𝓝 (0 : ℂ)] a.leading p := by
        have hscale := a.scaled p
        change (E x hb).order = 0 at ho
        change a.order = 0 at ho
        rw [ho] at hscale
        filter_upwards [eventually_nhdsWithin_iff.mp (hscale.and a.finite_near)] with z hz
        by_cases h0 : z = 0
        · subst z
          change g p (a.chart 0) = _
          rw [a.chart_center]
          exact dif_pos hb
        · obtain ⟨hs, hf⟩ := hz h0
          simpa only [𝓚               , hfg _ hf, pow_zero, one_mul] using hs
      exact 𝓆.mp                                               ((a.analytic p).congr heq.symm)
  refine {
    gap := g
    regular := S
    regular_open := hS
    finite_regular := fun _ h => Or.inl h
    finite_gap := hfg
    regular_chart := hcharts
    regular_continuous := ?_
    regular_limit := ?_
    fixed_regular := ?_
    pole_chart := ?_ }
  · intro p x hx
    obtain ⟨e, h0, he, hd⟩ := hcharts x hx
    have hce : ContinuousAt (g p ∘ e) 0 := (hd.self_of_nhds p).continuousAt
    have hsub : e 0 ∈ e.target := e.map_source h0
    have hh : ContinuousAt ((g p ∘ e) ∘ e.symm) (e 0) := by
      apply hce.comp_of_eq (e.continuousAt_symm hsub)
      exact e.left_inv h0
    apply ContinuousAt.continuousWithinAt
    rw [← he]
    apply hh.congr
    filter_upwards [e.open_target.mem_nhds hsub] with y hy
    simp only [𝓚               , e.right_inv hy]
  · intro x hx
    rcases hx with hx | ⟨hb, _⟩
    · simpa only [hfg x hx] using actualGap_limit s (C.spectrum x)
    · simpa only [g, dif_pos hb] using (E x hb).classified
  · intro p c hc x hx
    rcases hx with hx | ⟨hb, ho⟩
    · exact (hfg x hx p).trans (hc x hx)
    · let a := E x hb
      change a.order = 0 at ho
      have hscale := a.scaled p
      rw [ho] at hscale
      have hp : a.leading p =ᶠ[𝓝[≠] (0 : ℂ)] (fun _ => c) :=
        (hscale.and a.finite_near).mono fun z hz => by
          simpa only [pow_zero, one_mul, hc _ hz.2] using hz.1.symm
      rw [show g p x = a.leading p 0 from dif_pos hb]
      exact tendsto_nhds_unique ((a.analytic p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' hp.symm)
  · intro x hx
    have hb : C.base x = ∞ := not_ne_iff.mp (fun hf => hx (Or.inl hf))
    let a := E x hb
    have hn : 0 < a.order := Nat.pos_of_ne_zero (fun h => hx (Or.inr ⟨hb, h⟩))
    refine ⟨a.chart, a.order, a.leading, a.chart_zero, a.chart_center, hn, a.analytic,
      a.nonzero.resolve_left hn.ne', ?_, a.classified, ?_⟩
    · have hsrc : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ a.chart.source :=
        a.chart.open_source.mem_nhds a.chart_zero
      filter_upwards [a.finite_near, a.differentiable, 𝒭.mpr                  a.scaled,
        hsrc.filter_mono nhdsWithin_le_nhds] with z hf hd hs hzs
      refine ⟨Or.inl hf, fun p => ⟨?_, by rw [hfg _ hf, hs p]⟩⟩
      have heq : (g p ∘ a.chart) =ᶠ[𝓝 z] (fun w => actualChartGap s (C.spectrum (a.chart w)) p) :=
        ((a.chart.continuousAt hzs).eventually (hF.mem_nhds hf)).mono fun w hw => hfg _ hw p
      exact (hd p).congr_of_eventuallyEq heq
    · intro p c hc
      exact zero_laurent_coefficient_of_eventually_const _ _ hn (a.analytic p).continuousAt
        (a.scaled p) c (a.finite_near.mono fun z hz => hc (a.chart z) hz)
end DeterminantalSeven
end

section
open Filter Function Set Topology
open scoped Topology
namespace DeterminantalSeven.Ramification
variable {X : Type*} [TopologicalSpace X]
def LocallyHolomorphic (F : X → ℂ) : Prop :=
  ∀ x, ∃ e : OpenPartialHomeomorph ℂ X, (0 : ℂ) ∈ e.source ∧ e 0 = x ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ (F ∘ e) z
theorem LocallyHolomorphic.continuous {F : X → ℂ} (hF : LocallyHolomorphic F) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨e, he, rfl, hd⟩ := hF x
  rw [e.continuousAt_iff_continuousAt_comp_right (e.map_source he), e.left_inv he]
  exact hd.self_of_nhds.continuousAt
private theorem realPart_eq_of_compact_local_holomorphic [CompactSpace X] [ConnectedSpace X]
    {F : X → ℂ} (hF : LocallyHolomorphic F) : ∀ x y, (F x).re = (F y).re := by
  let G : X → ℝ := 𝔊       ∘ F
  have hGc : Continuous G := 𝓉.comp                  hF.continuous
  obtain ⟨x₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hGc.continuousOn
  let A := {x : X | G x = G x₀}
  have hclosed : IsClosed A := isClosed_eq hGc continuous_const
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨e, he, rfl, hd⟩ := hF x
    have hle : IsLocalMax (fun z : ℂ => ((F ∘ e) z).re) (0 : ℂ) := by
      apply Eventually.of_forall
      intro z
      exact (hmax (mem_univ (e z))).trans_eq (show G (e 0) = G x₀ from hx).symm
    have hl := eventually_re_eq_of_isLocalMax hd hle
    exact (e.eventually_nhds (fun y => y ∈ A) he).2
      (hl.mono fun z hz => (show G (e z) = G (e 0) from hz).trans hx)
  have he : A = univ := (show IsClopen A from ⟨hclosed, hopen⟩).eq_univ ⟨x₀, rfl⟩
  intro x y
  have hx : x ∈ A := he ▸ mem_univ x
  have hy : y ∈ A := he ▸ mem_univ y
  exact (show G x = G x₀ from hx).trans (show G y = G x₀ from hy).symm
theorem constant_of_compact_local_holomorphic [CompactSpace X] [ConnectedSpace X]
    {F : X → ℂ} (hF : LocallyHolomorphic F) : ∀ x y, F x = F y := by
  have hg : LocallyHolomorphic (fun x => -𝓙      * F x) := by
    intro x
    obtain ⟨e, he, hx, hd⟩ := hF x
    exact ⟨e, he, hx, hd.mono fun _ h => h.const_mul _⟩
  intro x y
  apply 𝓡       
  · exact realPart_eq_of_compact_local_holomorphic hF x y
  · simpa [𝒳          , 𝕒          , 𝕓          , ą          , Ĉ          ] using
      realPart_eq_of_compact_local_holomorphic hg x y
end DeterminantalSeven.Ramification
end

section
namespace DeterminantalSeven
open Filter Set DeterminantalContacts DeterminantalSpectralChart
open DeterminantalCurveFiber DeterminantalFiniteCurve
open scoped Topology
theorem MatchingGapCurve.exists_pole {I : Ideal (Pol 6)} {x₀ : Fin 6 → ℂ}
    {C : CompactCurveSpectra I x₀} {s : Label} (G : MatchingGapCurve C s)
    (hx : Distinct x₀) : ∃ x, x ∉ G.regular := by
  by_contra! h
  obtain ⟨x, hxF, hxD⟩ := C.exists_distinct_finite_spectrum
  have hconstant (p : Label) : G.gap p C.marked = G.gap p x := by
    apply Ramification.constant_of_compact_local_holomorphic
    intro y
    obtain ⟨e, h0, hy, hdiff⟩ := G.regular_chart y (h y)
    exact ⟨e, h0, hy, hdiff.mono fun z hz => hz p⟩
  apply hxD
  symm
  apply chartGap_injective hx (asPerm s)
  intro p
  obtain ⟨q, rfl⟩ := asPerm_bijective.surjective p
  have hp := hconstant q
  rw [G.finite_gap C.marked C.marked_finite, G.finite_gap x hxF, C.marked_spectrum] at hp
  exact neg_injective (by
    simpa only [chartGap, actualChartGap, neg_sub] using hp)
end DeterminantalSeven
end

section
namespace DeterminantalSeven
open Set Filter DeterminantalContacts DeterminantalFiniteCurve DeterminantalSpectralChart
  DeterminantalCurveFiber DeterminantalFour
open scoped BigOperators Topology OnePoint
def PlaneCompactification : Prop :=
  ∀ (I : Ideal (Pol 6)) (_M : PlaneModel I) (x : Fin 6 → ℂ),
    x ∈ 𝒠                   ℂ I → Distinct x → Nonempty (CompactCurveSpectra I x)
private theorem no_small_witness_on_completion {I : Ideal (Pol 6)} {x : Fin 6 → ℂ}
    (C : CompactCurveSpectra I x) (hx : Distinct x)
    (U : MatrixUnitary) (s : Label) (T : Finset Label) (r : ℝ) (hr : r < 0)
    (a b : Point → ℂ) (hmark : ∀ p, actualChartGap s x p = finiteSpectralGap s a b p)
    (hT : T = 𝒝.filter        (fun p => (finiteSpectralGap s a b p).re = 0))
    (hfix : ∀ y ∈ 𝒠                   ℂ I, ∀ p ∈ T, actualChartGap s y p = actualChartGap s x p)
    (hfeasible : ∀ p, 0 ≤ (finiteSpectralGap s a b p).re)
    (hJ : (∑ p, (gapWeight U p - r) * (finiteSpectralGap s a b p).re) ≤ 0)
    (hL : (∑ p, gapWeight U p * (finiteSpectralGap s a b p).re) < 0)
    (hmax : MaximalGapResponse U s T r) : False := by
  classical
  let G := matchingGapCurve C s
  have hFix (p : Label) (hp : p ∈ T) (y : C.X) (hy : C.base y ≠ ∞) :
      actualChartGap s (C.spectrum y) p = actualChartGap s x p :=
    hfix _ (C.finite_curve y hy) p hp
  have hmark' (p : Label) : G.gap p C.marked = finiteSpectralGap s a b p := by
    rw [G.finite_gap C.marked C.marked_finite p, C.marked_spectrum, hmark]
  have hregMarked := G.finite_regular C.marked C.marked_finite
  have hMissing : ∃ y, y ∉ G.regular := G.exists_pole hx
  have hOld (y : C.X) (hy : y ∈ G.regular) (p : Label) (hp : p ∈ T) : (G.gap p y).re = 0 := by
    rw [G.fixed_regular p _ (hFix p hp) y hy, hmark]
    have hh : p ∈ 𝒝.filter        (fun q => (finiteSpectralGap s a b q).re = 0) := hT ▸ hp
    exact (𝒦.mp              hh).2
  have hPole (y : C.X) (hy : y ∉ G.regular) :
      Nonempty (LaurentGapChart G.gap G.regular (fun i => gapWeight U i - r) y) := by
    obtain ⟨e, n, F, he0, hey, hn, hFa, ⟨p, hp⟩, hlocal, hlim, hfix0⟩ := G.pole_chart y hy
    refine ⟨{
      chart := e
      center_mem := he0
      center_eq := hey
      localGap := fun q => G.gap q ∘ e
      regular := hlocal.mono fun z hz => ⟨hz.1, fun q => ⟨rfl, (hz.2 q).1⟩⟩
      order := n
      order_pos := hn
      leading := F
      analytic := hFa
      scaled := fun q => hlocal.mono fun _ hz => (hz.2 q).2
      index := p
      nonzero := hp
      positive := ?_ }⟩
    intro q hq hnonneg hnonzero
    have hc (i : Label) (hi : i ∈ T) : F i 0 = 0 := hfix0 i _ (hFix i hi)
    have he (i : Label) : (1 / q ^ n) * F i 0 = F i 0 / q ^ n := by ring
    simpa only [he] using strict_phase_at_gap_limit U s T r hr hmax _ hlim hc (1 / q ^ n)
      (fun i => by simpa only [he] using hnonneg i) (by simpa only [he] using hnonzero)
  have hmore (y : C.X) (hy : y ∈ G.regular) (hge : ∀ i, 0 ≤ (G.gap i y).re)
      (hex : ∃ j ∉ (T : Set Label), (G.gap j y).re = 0)
      (hJ : (weightedGap (fun i => gapWeight U i - r) (G.gap · y)).re ≤ 0) :
      0 ≤ (weightedGap (gapWeight U) (G.gap · y)).re := by
    rw [weightedGap_re] at hJ ⊢
    exact support_at_gap_limit U s T r hmax _ (G.regular_limit y hy) hge (hOld y hy) hex hJ
  have hMarkedJ : (weightedGap (fun i => gapWeight U i - r) (G.gap · C.marked)).re ≤ 0 := by
    simpa only [weightedGap_re, hmark'] using hJ
  have hstrict (p : Label) (hp : p ∉ (T : Set Label)) : 0 < (G.gap p C.marked).re := by
    rw [hmark']
    apply lt_of_le_of_ne (hfeasible p)
    intro he
    apply hp
    rw [hT]
    exact 𝒦.mpr              ⟨𝒡            _, he.symm⟩
  have hs := no_normalized_violation_on_compact_curve G.gap G.regular G.regular_open (T : Set Label)
    (gapWeight U) r hr hOld G.regular_continuous G.regular_chart hMissing hPole hmore
    C.marked hregMarked hstrict hMarkedJ
  exact (not_lt_of_ge (by simpa only [weightedGap_re, hmark'] using hs)) hL
theorem small_contact_exclusion_of_plane_compactification (compactify : PlaneCompactification) :
    SmallContactExclusion := by
  classical
  intro U s a b T r hr hT hc hge hJ hL hmax
  let e : Label ≃ Equiv.Perm Point := Equiv.ofBijective asPerm asPerm_bijective
  have hd : 𝒞               (spectralLabels a b) := by
    by_contra hd
    have hsup (σ : Equiv.Perm Point) : (∏ i, (a i + b (σ i))).re ≤ (∏ i, (a i + b (asPerm s i))).re := by
      obtain ⟨p, rfl⟩ := e.surjective σ
      change (∏ i, (a i + b (asPerm p i))).re ≤ (∏ i, (a i + b (asPerm s i))).re
      exact sub_nonneg.mp (by simpa only [finiteSpectralGap, matchingProduct, 𝒻          ] using hge p)
    have hh := signed_response_le_of_spectral_collision (n := Point) (by decide) U (asPerm s) a b hd hsup
    let p (σ : Equiv.Perm Point) := (∏ i, (a i + b (σ i))).re
    have hMass : (∑ σ, responseWeights U σ) = 1 :=
      OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
    have hZero : 0 ≤ (∑ σ, responseWeights U σ * (p (asPerm s) - p σ)) := by
      simp only [mul_sub, 𝒴                  , ← 𝓈          , hMass, one_mul]
      exact sub_nonneg.mpr hh
    rw [← Equiv.sum_comp e] at hZero
    exact (not_lt_of_ge hZero) hL
  obtain ⟨ha, hb, hab⟩ := (spectralLabels_injective_iff a b).mp hd
  have hb' : 𝒞               (fun j => -b j) := fun _ _ h => hb (neg_injective h)
  obtain ⟨x, hx, hP⟩ := normalize_finite_spectra a (fun j => -b j) 1 one_ne_zero ha hb'
    (fun i j he => hab i j (by rw [he, neg_add_cancel]))
  have hmark (p : Label) : actualChartGap s x p = finiteSpectralGap s a b p := by
    simp only [actualChartGap, chartMatching, finiteSpectralGap, matchingProduct, hP, one_mul, sub_neg_eq_add]
  let Tp := T.map e.toEmbedding
  have hs : s ∈ T := by
    rw [hT]
    exact 𝒦.mpr              ⟨𝒡            _, by simp only [finiteSpectralGap, sub_self, 𝓹           ]⟩
  have hsp : asPerm s ∈ Tp := 𝕚.mpr           ⟨s, hs, rfl⟩
  have hc' : Tp.card ≤ 6 := by simpa only [Tp, 𝔛           ] using hc
  obtain ⟨I, _, hxI, ⟨M⟩, hFix, _⟩ := exists_varying_contact_plane x hx (asPerm s) Tp hsp hc' 1 (by simp)
  obtain ⟨C⟩ := compactify I M x hxI hx
  apply no_small_witness_on_completion C hx U s T r hr a b hmark hT _ hge hJ hL hmax
  intro y hy p hp
  have he := hFix y hy (asPerm p) (𝕚.mpr           ⟨p, hp, rfl⟩)
  simpa only [chartGap, actualChartGap, neg_sub] using congrArg Neg.neg he
theorem h2_of_plane_compactification (compactify : PlaneCompactification) :
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2.H2 :=
  h2_of_small_contact_exclusion (small_contact_exclusion_of_plane_compactification compactify)
end DeterminantalSeven
end

section
namespace DeterminantalSeven
open Filter Set
open scoped Topology
theorem exists_local_holomorphic_branch (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (D : ℂ × ℂ → (ℂ × ℂ →L[ℂ] ℂ)) (hp : F p = 0)
    (h : ∀ᶠ q in 𝓝 p, HasStrictFDerivAt F (D q) q ∧
      (D q ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible) :
    ∃ u : ℂ → ℂ, u p.1 = p.2 ∧
      (∀ᶠ q in 𝓝 p, F q = 0 ↔ u q.1 = q.2) ∧
      (∀ᶠ z in 𝓝 p.1, F (z, u z) = 0 ∧ DifferentiableAt ℂ u z) := by
  let u := h.self_of_nhds.1.implicitFunctionOfProdDomain h.self_of_nhds.2
  have hiff : ∀ᶠ q in 𝓝 p, F q = 0 ↔ u q.1 = q.2 := by
    simpa only [u, hp] using
      h.self_of_nhds.1.eventually_apply_eq_iff_implicitFunctionOfProdDomain h.self_of_nhds.2
  have hroot : ∀ᶠ z in 𝓝 p.1, F (z, u z) = 0 := by
    simpa only [u, hp] using
      h.self_of_nhds.1.eventually_apply_implicitFunctionOfProdDomain h.self_of_nhds.2
  have hu : Tendsto u (𝓝 p.1) (𝓝 p.2) :=
    h.self_of_nhds.1.tendsto_implicitFunctionOfProdDomain h.self_of_nhds.2
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp (h.and hiff)
  have hnear : ∀ᶠ z in 𝓝 p.1, (z, u z) ∈ V :=
    (tendsto_id.prodMk_nhds hu).eventually (hVo.mem_nhds hpV)
  refine ⟨u, hiff.self_of_nhds.mp hp, hiff, (hroot.and hnear).mono ?_⟩
  intro z hz
  let q := (z, u z)
  have hq : q ∈ V := hz.2
  have hdq := (hV hq).1
  let w := hdq.1.implicitFunctionOfProdDomain hdq.2
  have hwroot : ∀ᶠ t in 𝓝 z, F (t, w t) = 0 := by
    simpa only [q, w, hz.1] using hdq.1.eventually_apply_implicitFunctionOfProdDomain hdq.2
  have hw : Tendsto w (𝓝 z) (𝓝 (u z)) := hdq.1.tendsto_implicitFunctionOfProdDomain hdq.2
  have hwnear : ∀ᶠ t in 𝓝 z, (t, w t) ∈ V :=
    (tendsto_id.prodMk_nhds hw).eventually (hVo.mem_nhds hq)
  have heq : w =ᶠ[𝓝 z] u := (hwroot.and hwnear).mono fun t ht =>
    ((hV ht.2).2.mp ht.1).symm
  have hwd : DifferentiableAt ℂ w z :=
    (hdq.1.hasStrictFDerivAt_implicitFunctionOfProdDomain hdq.2).hasFDerivAt.differentiableAt
  exact ⟨hz.1, hwd.congr_of_eventuallyEq heq.symm⟩
end DeterminantalSeven
end

section
namespace DeterminantalSeven
open Filter Set
open scoped Topology
private theorem local_root_graph_homeomorph (F : ℂ × ℂ → ℂ)
    (p : {p : ℂ × ℂ // F p = 0})
    (u : ℂ → ℂ) (hu : u p.val.1 = p.val.2)
    (hgraph : ∀ᶠ q in 𝓝 p.val, F q = 0 ↔ u q.1 = q.2)
    (hbranch : ∀ᶠ z in 𝓝 p.val.1, F (z, u z) = 0 ∧ DifferentiableAt ℂ u z) :
    ∃ e : OpenPartialHomeomorph {p : ℂ × ℂ // F p = 0} ℂ,
      p ∈ e.source ∧ (fun q => q.val.1) = e := by
  obtain ⟨V, W, hV, hpV, hW, hpW, hVW⟩ := mem_nhds_prod_iff'.mp hgraph
  have hc : ContinuousAt u p.val.1 := hbranch.self_of_nhds.2.continuousAt
  have hmaps : ∀ᶠ z in 𝓝 p.val.1, u z ∈ W := hc (hW.mem_nhds (hu ▸ hpW))
  have hv : ∀ᶠ z in 𝓝 p.val.1, z ∈ V := hV.mem_nhds hpV
  obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp
    ((hv.and hmaps).and hbranch)
  have hroot (z : ℂ) (hz : z ∈ U) : F (z, u z) = 0 := (hUsub hz).2.1
  classical
  let inv (z : ℂ) : {p : ℂ × ℂ // F p = 0} :=
    if hz : z ∈ U then ⟨(z, u z), hroot z hz⟩ else p
  have hinv (z : ℂ) (hz : z ∈ U) : (inv z).val = (z, u z) := by simp [inv, hz]
  let e : OpenPartialHomeomorph {p : ℂ × ℂ // F p = 0} ℂ :=
    { toFun := fun q => q.val.1
      invFun := inv
      source := Subtype.val ⁻¹' (U ×ˢ W)
      target := U
      map_source' := fun _ hq => hq.1
      map_target' := fun z hz => by
        change (inv z).val ∈ U ×ˢ W
        rw [hinv z hz]
        exact ⟨hz, (hUsub hz).1.2⟩
      left_inv' := fun q hq => by
        apply Subtype.ext
        rw [hinv _ hq.1]
        exact Prod.ext rfl ((hVW ⟨(hUsub hq.1).1.1, hq.2⟩).mp q.property)
      right_inv' := fun z hz => congrArg Prod.fst (hinv z hz)
      continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := by
        apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        exact (continuousOn_id.prodMk
          (fun z hz => (hUsub hz).2.2.continuousAt.continuousWithinAt)).congr hinv
      open_source := (hU.prod hW).preimage continuous_subtype_val
      open_target := hU }
  exact ⟨e, ⟨hpU, hpW⟩, rfl⟩
theorem root_graph_isLocalHomeomorphOn (F : ℂ × ℂ → ℂ) (s : Set ℂ)
    (D : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ)
    (h : ∀ p : ℂ × ℂ, p.1 ∈ s → F p = 0 → ∀ᶠ q in 𝓝 p,
      HasStrictFDerivAt F (D q) q ∧
      (D q ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible) :
    IsLocalHomeomorphOn (fun p : {p : ℂ × ℂ // F p = 0} => p.val.1)
      ((fun p : {p : ℂ × ℂ // F p = 0} => p.val.1) ⁻¹' s) := by
  intro p hp
  obtain ⟨u, hu, hgraph, hbranch⟩ :=
    exists_local_holomorphic_branch F p.val D p.property (h p.val hp p.property)
  exact local_root_graph_homeomorph F p u hu hgraph hbranch
def monicFamilyEval {B : Type*} {n : ℕ} (c : Fin n → B → ℂ) (p : B × ℂ) : ℂ :=
  p.2 ^ n + ∑ i : Fin n, c i p.1 * p.2 ^ (i : ℕ)
theorem continuous_monicFamilyEval {B : Type*} [TopologicalSpace B]
    {n : ℕ} (c : Fin n → B → ℂ) (hc : ∀ i, Continuous (c i)) :
    Continuous (monicFamilyEval c) := by
  unfold monicFamilyEval
  fun_prop
theorem norm_le_monicFamily_root {B : Type*} {n : ℕ}
    (c : Fin n → B → ℂ) (p : B × ℂ) (hp : monicFamilyEval c p = 0) :
    ‖p.2‖ ≤ max 1 (∑ i : Fin n, ‖c i p.1‖) := by
  by_cases hnorm : ‖p.2‖ ≤ 1
  · exact hnorm.trans (le_max_left ..)
  have hn : n ≠ 0 := by intro h; subst n; simp [monicFamilyEval] at hp
  obtain ⟨n, rfl⟩ := 𝔞                          hn
  have hnorm₀ : 0 < ‖p.2‖ := lt_trans zero_lt_one (lt_of_not_ge hnorm)
  have hpow : p.2 ^ n.succ = -(∑ i : Fin n.succ, c i p.1 * p.2 ^ (i : ℕ)) :=
    eq_neg_of_add_eq_zero_left hp
  apply le_trans _ (le_max_right ..)
  apply le_of_mul_le_mul_left ?_ (pow_pos hnorm₀ n)
  calc
    ‖p.2‖ ^ n * ‖p.2‖ = ‖p.2 ^ n.succ‖ := by rw [norm_pow, pow_succ]
    _ = ‖∑ i : Fin n.succ, c i p.1 * p.2 ^ (i : ℕ)‖ := by rw [hpow, norm_neg]
    _ ≤ ∑ i : Fin n.succ, ‖c i p.1 * p.2 ^ (i : ℕ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n.succ, ‖p.2‖ ^ n * ‖c i p.1‖ := by
      apply į               
      intro i _
      rw [norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_of_not_ge hnorm) (Nat.le_of_lt_succ i.isLt)) (norm_nonneg _)
    _ = ‖p.2‖ ^ n * ∑ i : Fin n.succ, ‖c i p.1‖ := by rw [𝒧          ]
theorem monicFamily_projection_isProperMap {B : Type*} [TopologicalSpace B]
    [T2Space B] [CompactlyCoherentSpace B] {n : ℕ} (c : Fin n → B → ℂ)
    (hc : ∀ i, Continuous (c i)) :
    IsProperMap (fun p : {p : B × ℂ // monicFamilyEval c p = 0} => p.val.1) := by
  refine isProperMap_iff_isCompact_preimage.mpr
    ⟨continuous_fst.comp continuous_subtype_val, ?_⟩
  intro K hK
  have hcoeff : Continuous (fun b : B => ∑ i : Fin n, ‖c i b‖) := by fun_prop
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hcoeff.continuousOn
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have hpre : Subtype.val '' ((fun p : {p : B × ℂ // monicFamilyEval c p = 0} =>
      p.val.1) ⁻¹' K) = (Prod.fst ⁻¹' K) ∩ (monicFamilyEval c ⁻¹' {0}) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq, q.property⟩
    · rintro ⟨hpK, hp⟩
      exact ⟨⟨p, hp⟩, hpK, rfl⟩
  rw [hpre]
  refine (hK.prod (isCompact_closedBall (0 : ℂ) (max 1 R))).of_isClosed_subset
    ((hK.isClosed.preimage continuous_fst).inter
      (isClosed_singleton.preimage (continuous_monicFamilyEval c hc))) ?_
  intro p hp
  refine ⟨hp.1, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (norm_le_monicFamily_root c p hp.2).trans
  exact max_le_max_left _ ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hR p.1 hp.1))
open Polynomial in
theorem monicFamily_projection_finite_fibers {B : Type*} {n : ℕ} (c : Fin n → B → ℂ)
    (t : B) :
    ((fun p : {p : B × ℂ // monicFamilyEval c p = 0} => p.val.1) ⁻¹' {t}).Finite := by
  let P : Polynomial ℂ := X ^ n + ∑ i : Fin n, C (c i t) * X ^ (i : ℕ)
  have hcoeff : P.coeff n = 1 := by
    simp only [P, coeff_add, coeff_X_pow_self, finsetSum_coeff, coeff_C_mul]
    rw [𝓢              , add_zero]
    intro i _
    simp [coeff_X_pow, (Nat.ne_of_lt i.isLt).symm]
  have hne : P ≠ 0 := by
    intro he
    simp [he] at hcoeff
  refine (𝒵                               hne).of_injOn
    (f := fun p : {p : B × ℂ // monicFamilyEval c p = 0} => p.val.2) ?_ ?_
  · intro p hp
    have hpt : p.val.1 = t := hp
    change P.eval p.val.2 = 0
    simpa [P, eval_finsetSum, monicFamilyEval, hpt] using p.property
  · intro p hp q hq he
    apply Subtype.ext
    exact Prod.ext ((show p.val.1 = t from hp).trans (show q.val.1 = t from hq).symm) he
theorem monicFamily_projection_isCoveringMapOn {n : ℕ} (c : Fin n → ℂ → ℂ)
    (hc : ∀ i, Continuous (c i)) (s : Set ℂ)
    (D : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ)
    (h : ∀ p : ℂ × ℂ, p.1 ∈ s → monicFamilyEval c p = 0 → ∀ᶠ q in 𝓝 p,
      HasStrictFDerivAt (monicFamilyEval c) (D q) q ∧
      (D q ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible) :
    IsCoveringMapOn (fun p : {p : ℂ × ℂ // monicFamilyEval c p = 0} => p.val.1) s :=
  (monicFamily_projection_isProperMap c hc).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun t _ => monicFamily_projection_finite_fibers c t)
    (root_graph_isLocalHomeomorphOn (monicFamilyEval c) s D h)
private theorem complexCLM_isInvertible_of_apply_one_ne_zero
    (A : ℂ →L[ℂ] ℂ) (hA : A 1 ≠ 0) : A.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 (A 1) hA), ?_⟩
  apply ContinuousLinearMap.ext
  intro z
  change A 1 * z = A z
  calc
    A 1 * z = z • A 1 := mul_comm _ _
    _ = A (z • (1 : ℂ)) := (A.map_smul z 1).symm
    _ = A z := by simp
private theorem eventually_strict_derivative_of_simple_root {F : ℂ × ℂ → ℂ}
    (hF : ContDiff ℂ 1 F) (p : ℂ × ℂ)
    (hsimple : deriv (fun w => F (p.1, w)) p.2 ≠ 0) :
    ∀ᶠ q in 𝓝 p, HasStrictFDerivAt F (fderiv ℂ F q) q ∧
      (fderiv ℂ F q ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
  have hD (q : ℂ × ℂ) : HasStrictFDerivAt F (fderiv ℂ F q) q :=
    hF.hasStrictFDerivAt one_ne_zero
  have hpartial : deriv (fun w => F (p.1, w)) p.2 = (fderiv ℂ F p) (0, 1) := by
    exact ((hD p).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt.deriv
  have hcont : Continuous (fun q : ℂ × ℂ => fderiv ℂ F q (0, 1)) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hn : ∀ᶠ q in 𝓝 p, fderiv ℂ F q (0, 1) ≠ 0 :=
    hcont.continuousAt (isOpen_ne.mem_nhds (hpartial ▸ hsimple))
  filter_upwards [hn] with q hq
  exact ⟨hD q, complexCLM_isInvertible_of_apply_one_ne_zero _ hq⟩
theorem monicFamily_projection_isCoveringMapOn_of_simple {n : ℕ} (c : Fin n → ℂ → ℂ)
    (hc : ∀ i, ContDiff ℂ 1 (c i)) (s : Set ℂ)
    (hs : ∀ t ∈ s, ∀ w : ℂ, monicFamilyEval c (t, w) = 0 →
      deriv (fun z => monicFamilyEval c (t, z)) w ≠ 0) :
    IsCoveringMapOn (fun p : {p : ℂ × ℂ // monicFamilyEval c p = 0} => p.val.1) s := by
  have hF : ContDiff ℂ 1 (monicFamilyEval c) := by unfold monicFamilyEval; fun_prop
  exact monicFamily_projection_isCoveringMapOn c (fun i => (hc i).continuous) s
    (fderiv ℂ (monicFamilyEval c))
    (fun p hp hroot => eventually_strict_derivative_of_simple_root hF p (hs p.1 hp p.2 hroot))
theorem differentiableAt_of_continuous_root_lift {F : ℂ × ℂ → ℂ}
    (hF : ContDiff ℂ 1 F) {g u : ℂ → ℂ} {t : ℂ}
    (hg : DifferentiableAt ℂ g t) (hu : ContinuousAt u t)
    (hzero : ∀ᶠ z in 𝓝 t, F (g z, u z) = 0)
    (hsimple : deriv (fun w => F (g t, w)) (u t) ≠ 0) : DifferentiableAt ℂ u t := by
  obtain ⟨v, _, hgraph, hv⟩ := exists_local_holomorphic_branch F (g t, u t) (fderiv ℂ F)
    hzero.self_of_nhds (eventually_strict_derivative_of_simple_root hF _ hsimple)
  have hsame : u =ᶠ[𝓝 t] v ∘ g := by
    have hpair : Tendsto (fun z => (g z, u z)) (𝓝 t) (𝓝 (g t, u t)) :=
      hg.continuousAt.prodMk hu
    filter_upwards [hzero, hpair.eventually hgraph] with z hz he
    exact (he.mp hz).symm
  exact (hv.self_of_nhds.2.comp t hg).congr_of_eventuallyEq hsame
open Polynomial in
theorem monicFamilyEval_eq_polynomial_eval (P : Polynomial (Polynomial ℂ)) (hP : P.Monic) :
    monicFamilyEval (fun i : Fin P.natDegree => fun t => (P.coeff i).eval t) =
      fun p => (P.map (evalRingHom p.1)).eval p.2 := by
  funext p
  rw [eval_eq_sum_range, hP.natDegree_map, ĭ                   ]
  have hs := Fin.sum_univ_eq_sum_range
    (fun i => (P.coeff i).eval p.1 * p.2 ^ i) P.natDegree
  simp only [monicFamilyEval, coeff_map, coeff_natDegree, show P.leadingCoeff = 1 from hP,
    map_one, one_mul, coe_evalRingHom]
  rw [hs, add_comm]
open Polynomial in
private theorem contDiff_polynomial_eval (p : Polynomial ℂ) :
    ContDiff ℂ 1 (fun z => p.eval z) := by
  simp only [eval_eq_sum_range]
  fun_prop
open Polynomial in
theorem contDiff_specialized_polynomial_eval (P : Polynomial (Polynomial ℂ)) (hP : P.Monic) :
    ContDiff ℂ 1 (fun p : ℂ × ℂ => (P.map (evalRingHom p.1)).eval p.2) := by
  rw [← monicFamilyEval_eq_polynomial_eval P hP]
  have h (i : Fin P.natDegree) := contDiff_polynomial_eval (P.coeff i)
  unfold monicFamilyEval
  fun_prop
open Polynomial in
theorem polynomial_projection_isCoveringMapOn (P : Polynomial (Polynomial ℂ)) (hP : P.Monic)
    (s : Set ℂ) (hs : ∀ t ∈ s, ∀ w : ℂ, (P.map (evalRingHom t)).eval w = 0 →
      (P.map (evalRingHom t)).derivative.eval w ≠ 0) :
    IsCoveringMapOn (fun p : {p : ℂ × ℂ // (P.map (evalRingHom p.1)).eval p.2 = 0} => p.val.1) s := by
  let c (i : Fin P.natDegree) (t : ℂ) := (P.coeff i).eval t
  have heval : monicFamilyEval c = fun p => (P.map (evalRingHom p.1)).eval p.2 :=
    monicFamilyEval_eq_polynomial_eval P hP
  have hc (i : Fin P.natDegree) : ContDiff ℂ 1 (c i) := by
    exact contDiff_polynomial_eval (P.coeff i)
  have h := monicFamily_projection_isCoveringMapOn_of_simple c hc s (fun t ht w hw => by
    rw [heval, (P.map (evalRingHom t)).deriv]
    rw [heval] at hw
    exact hs t ht w hw)
  rw [heval] at h
  exact h
open Polynomial in
theorem specialized_polynomial_simple_root_of_bezout
    (P A B : Polynomial (Polynomial ℂ)) (D : Polynomial ℂ)
    (h : A * P + B * P.derivative = C D) {t w : ℂ} (ht : D.eval t ≠ 0)
    (hw : (P.map (evalRingHom t)).eval w = 0) :
    (P.map (evalRingHom t)).derivative.eval w ≠ 0 := by
  intro hd
  have hspecial := congrArg (fun Q : Polynomial (Polynomial ℂ) =>
    (Q.map (evalRingHom t)).eval w) h
  simp only [𝔫              , 𝓛              , 𝕳            , eval_add, eval_mul,
    eval_C, coe_evalRingHom, ← derivative_map, hw, hd, mul_zero, add_zero] at hspecial
  exact ht hspecial.symm
open Polynomial in
theorem polynomial_projection_isCoveringMapOn_of_bezout
    (P A B : Polynomial (Polynomial ℂ)) (D : Polynomial ℂ) (hP : P.Monic)
    (h : A * P + B * P.derivative = C D) :
    IsCoveringMapOn
      (fun p : {p : ℂ × ℂ // (P.map (evalRingHom p.1)).eval p.2 = 0} => p.val.1)
      {t : ℂ | D.eval t ≠ 0} :=
  polynomial_projection_isCoveringMapOn P hP _
    (fun _ ht _ hw => specialized_polynomial_simple_root_of_bezout P A B D h ht hw)
open Polynomial in
theorem differentiableAt_of_polynomial_root_lift
    (P A B : Polynomial (Polynomial ℂ)) (D : Polynomial ℂ) (hP : P.Monic)
    (h : A * P + B * P.derivative = C D) {g u : ℂ → ℂ} {t : ℂ}
    (hg : DifferentiableAt ℂ g t) (hu : ContinuousAt u t)
    (hzero : ∀ᶠ z in 𝓝 t, (P.map (evalRingHom (g z))).eval (u z) = 0)
    (hn : D.eval (g t) ≠ 0) :
    DifferentiableAt ℂ u t := by
  apply differentiableAt_of_continuous_root_lift
    (contDiff_specialized_polynomial_eval P hP) hg hu hzero
  rw [(P.map (evalRingHom (g t))).deriv]
  exact specialized_polynomial_simple_root_of_bezout P A B D h hn hzero.self_of_nhds
end DeterminantalSeven
end

section
namespace DeterminantalSeven
open Filter Set Polynomial
open scoped Topology
private theorem pow_card_le_norm_prod_sub (s : Multiset ℂ) (w : ℂ) {r : ℝ}
    (hr : 0 ≤ r) (hs : ∀ a ∈ s, r ≤ ‖w - a‖) :
    r ^ s.card ≤ ‖(s.map fun a => w - a).prod‖ := by
  induction s using 𝖄                  with
  | empty => simp
  | cons a s ih =>
    rw [𝖅              , pow_succ', 𝖃             , 𝖀              , norm_mul]
    exact mul_le_mul (hs a (𝖁                   _ _))
      (ih fun b hb => hs b (𝖂                     hb)) (pow_nonneg hr _) (norm_nonneg _)
theorem specialized_polynomial_eventually_exists_root_near
    (P : Polynomial (Polynomial ℂ)) (hP : P.Monic) {t w : ℂ}
    (hw : (P.map (evalRingHom t)).eval w = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t' in 𝓝 t, ∃ w' : ℂ, (P.map (evalRingHom t')).eval w' = 0 ∧ dist w' w < r := by
  have hc : Continuous (fun t' : ℂ => ‖(P.map (evalRingHom t')).eval w‖) :=
    ((contDiff_specialized_polynomial_eval P hP).continuous.comp
      (continuous_id.prodMk continuous_const)).norm
  have hsmall : ∀ᶠ t' in 𝓝 t, ‖(P.map (evalRingHom t')).eval w‖ < r ^ P.natDegree :=
    hc.continuousAt.eventually (Iio_mem_nhds (by simpa only [hw, norm_zero] using pow_pos hr P.natDegree))
  filter_upwards [hsmall] with t' ht'
  by_contra! h
  let Q := P.map (evalRingHom t')
  have hQ : Q.Monic := hP.map _
  have hQsplit : Q.Splits := IsAlgClosed.splits _
  have hcard : Q.roots.card = P.natDegree :=
    hQsplit.natDegree_eq_card_roots.symm.trans (hP.natDegree_map _)
  have hbound := pow_card_le_norm_prod_sub Q.roots w hr.le (fun a ha => by
    have hra := h a ((mem_roots hQ.ne_zero).mp ha)
    simpa only [dist_eq_norm, norm_sub_rev a w] using hra)
  rw [hcard, ← hQsplit.eval_eq_prod_roots_of_monic hQ w] at hbound
  exact (not_lt_of_ge hbound) ht'
end DeterminantalSeven
end

section
namespace DeterminantalFiniteCurve
open DeterminantalCurveFiber DeterminantalSeven Filter Metric MvPolynomial Set
open scoped Topology
noncomputable section
private theorem continuous_value {n : ℕ} (p : Pol n) :
    Continuous (fun x : Fin n → ℂ => 𝒜               x p) := 𝓦                         p
private theorem closed_curve {n : ℕ} (I : Ideal (Pol n)) : IsClosed (zeroLocus ℂ I) := by
  have he : zeroLocus ℂ I = ⋂ p : I, {x | 𝒜               x p.1 = 0} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, Subtype.forall]
    rfl
  rw [he]
  exact isClosed_iInter fun p => isClosed_eq (continuous_value p.1) continuous_const
theorem PlaneModel.isCompact_curvePreimage {n : ℕ} {I : Ideal (Pol n)} (M : PlaneModel I)
    (K : Set ℂ) (hK : IsCompact K) :
    IsCompact {x ∈ zeroLocus ℂ I | 𝒜               x M.parameter ∈ K} := by
  classical
  choose P hP hRoot _ using fun i : Fin n => M.marker (𝓔           i)
  let c (i : Fin n) (j : Fin (P i).natDegree) (t : ℂ) := ((P i).coeff j).eval t
  have hc (i : Fin n) : Continuous (fun t : ℂ => ∑ j : Fin (P i).natDegree, ‖c i j t‖) :=
    continuous_finsetSum _ fun j _ => (𝕷                        ((P i).coeff j)).norm
  choose r hr using fun i => hK.exists_bound_of_continuousOn (hc i).continuousOn
  let B : Fin n → Set ℂ := fun i => closedBall 0 (max 1 (r i))
  have hB : IsCompact {x : Fin n → ℂ | ∀ i, x i ∈ B i} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  apply hB.of_isClosed_subset
  · exact (closed_curve I).inter (hK.isClosed.preimage (continuous_value M.parameter))
  · intro x hx i
    have h₁ : (P i).eval₂ (𝒥                   (𝒜               x M.parameter)) (x i) = 0 := by
      simpa only [𝓖                ] using hRoot i x hx.1
    have h₂ : monicFamilyEval (c i) (𝒜               x M.parameter, x i) = 0 := by
      change monicFamilyEval (fun j : Fin (P i).natDegree => fun t => ((P i).coeff j).eval t)
        (𝒜               x M.parameter, x i) = 0
      rw [monicFamilyEval_eq_polynomial_eval (P i) (hP i)]
      change ((P i).map (𝒥                   (𝒜               x M.parameter))).eval (x i) = 0
      simpa only [𝓁               ] using h₁
    change dist (x i) 0 ≤ max 1 (r i)
    rw [dist_zero_right]
    refine (norm_le_monicFamily_root _ _ h₂).trans (max_le_max le_rfl ?_)
    exact (le_abs_self _).trans (by simpa using hr i _ hx.2)
theorem PlaneModel.finite_curveFiber {n : ℕ} {I : Ideal (Pol n)} (M : PlaneModel I) (t : ℂ) :
    𝔧       {x ∈ zeroLocus ℂ I | 𝒜               x M.parameter = t} := by
  classical
  choose P hP hRoot _ using fun i : Fin n => M.marker (𝓔           i)
  let Q (i : Fin n) := (P i).map (𝒥                   t)
  let B (i : Fin n) : Set ℂ := {z | (Q i).IsRoot z}
  have hB (i : Fin n) : (B i).Finite := 𝒵                               ((hP i).map _).ne_zero
  apply (𝔧.pi'       hB).subset
  intro x hx i
  have he := hRoot i x hx.1
  rw [hx.2, 𝓖                ] at he
  exact (𝓁                ..).trans he
private theorem exists_marker {n : ℕ} (S : Set (Fin n → ℂ)) (hS : S.Finite) (x : Fin n → ℂ) :
    ∃ b : Pol n, 𝒜               x b ≠ 0 ∧
      ∀ y ∈ S, 𝒜               y b = 𝒜               x b → y = x := by
  classical
  have hF : (S \ {x}).Finite := hS.sdiff
  let T : Finset (Fin n → ℂ) := hF.toFinset
  have hT (y : T) : ∃ i, x i ≠ (y : Fin n → ℂ) i := by
    have hy : (y : Fin n → ℂ) ∈ S \ {x} := hF.mem_toFinset.mp y.property
    by_contra! he
    exact hy.2 (funext he).symm
  choose j hj using hT
  let p (y : T) : Pol n := 𝓔           (j y) - 𝕯           ((y : Fin n → ℂ) (j y))
  let b := ∏ y : T, p y
  have hEval (z : Fin n → ℂ) : 𝒜               z b =
      ∏ y : T, (z (j y) - (y : Fin n → ℂ) (j y)) := by
    simp [b, p]
  have hx : 𝒜               x b ≠ 0 := by
    rw [hEval]
    exact 𝒽.mpr                    fun y _ => sub_ne_zero.mpr (hj y)
  refine ⟨b, hx, ?_⟩
  intro y hy he
  by_contra hxy
  have hy' : y ∈ T := hF.mem_toFinset.mpr ⟨hy, hxy⟩
  rw [hEval y] at he
  have hzero : (∏ z : T, (y (j z) - (z : Fin n → ℂ) (j z))) = 0 := 𝓬                (𝒡            (⟨y, hy'⟩ : T)) (sub_self _)
  exact hx (he.symm.trans hzero)
theorem PlaneModel.eventually_exists_point_near {n : ℕ} {I : Ideal (Pol n)} (M : PlaneModel I)
    {x : Fin n → ℂ} (hx : x ∈ zeroLocus ℂ I) {W : Set (Fin n → ℂ)} (hW : IsOpen W)
    (hxW : x ∈ W) : ∀ᶠ t in 𝓝 (𝒜               x M.parameter),
      ∃ y ∈ zeroLocus ℂ I, y ∈ W ∧ 𝒜               y M.parameter = t := by
  classical
  let t₀ := 𝒜               x M.parameter
  let S := {y ∈ zeroLocus ℂ I | 𝒜               y M.parameter = t₀}
  obtain ⟨b, _, hb⟩ := exists_marker S (M.finite_curveFiber t₀) x
  let w₀ := 𝒜               x b
  obtain ⟨P, hP, hR, hL⟩ := M.marker b
  let K := closedBall t₀ 1
  let A := {y ∈ zeroLocus ℂ I | 𝒜               y M.parameter ∈ K} ∩ Wᶜ
  let g (y : Fin n → ℂ) := (𝒜               y M.parameter, 𝒜               y b)
  have hA : IsCompact A := (M.isCompact_curvePreimage K (isCompact_closedBall _ _)).inter_right
    hW.isClosed_compl
  have hg : Continuous g := (continuous_value M.parameter).prodMk (continuous_value b)
  have hn : (t₀, w₀) ∉ g '' A := by
    rintro ⟨y, hy, hgy⟩
    have hyt : 𝒜               y M.parameter = t₀ := congrArg Prod.fst hgy
    have hyw : 𝒜               y b = 𝒜               x b := congrArg Prod.snd hgy
    have hxy : y = x := hb y ⟨hy.1.1, hyt⟩ hyw
    exact hy.2 (hxy.symm ▸ hxW)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    ((hA.image hg).isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  have hRt : (P.map (𝒥                   t₀)).IsRoot w₀ := by
    rw [𝕽             , 𝓁               ]
    exact hR x hx
  filter_upwards [hU, closedBall_mem_nhds t₀ zero_lt_one,
    specialized_polynomial_eventually_exists_root_near P hP hRt hr] with t htU htK hr'
  obtain ⟨w, hw, hwr⟩ := hr'
  rw [𝓁               ] at hw
  obtain ⟨y, hy, hyt, hyw⟩ := hL t w hw
  refine ⟨y, hy, ?_, hyt⟩
  by_contra hyW
  have hgy : g y = (t, w) := Prod.ext hyt hyw
  have hin : (t, w) ∈ g '' A := ⟨y, ⟨⟨hy, hyt.symm ▸ htK⟩, hyW⟩, hgy⟩
  exact hUV ⟨htU, hrV (Metric.mem_ball.mpr hwr)⟩ hin
theorem PlaneModel.exists_point_avoiding_parameters_near {n : ℕ} {I : Ideal (Pol n)}
    (M : PlaneModel I) {x : Fin n → ℂ} (hx : x ∈ zeroLocus ℂ I) {W : Set (Fin n → ℂ)}
    (hW : IsOpen W) (hxW : x ∈ W) (F : Set ℂ) (hF : F.Finite) :
    ∃ y ∈ zeroLocus ℂ I, y ∈ W ∧ 𝒜               y M.parameter ∉ F := by
  let t₀ := 𝒜               x M.parameter
  have hNear := (M.eventually_exists_point_near hx hW hxW).filter_mono
    (nhdsWithin_le_nhds (a := t₀) (s := {t₀}ᶜ))
  have hAvoid : ∀ᶠ t in 𝓝[≠] t₀, t ∉ F := (nhdsNE_le_cofinite t₀) hF.compl_mem_cofinite
  obtain ⟨t, ⟨y, hy, hyW, hyt⟩, ht⟩ := (hNear.and hAvoid).exists
  exact ⟨y, hy, hyW, hyt.symm ▸ ht⟩
end
end DeterminantalFiniteCurve
end

section
namespace DeterminantalFiniteCurve
open DeterminantalCurveFiber Metric Set
open scoped OnePoint Topology
theorem PlaneModel.exists_marked_compact_lift {n : ℕ} {I : Ideal (Pol n)} (M : PlaneModel I)
    {x : Fin n → ℂ} (hx : x ∈ 𝒠                   ℂ I)
    (F : Set ℂ) (hF : F.Finite) {ι : Type*} [Finite ι] (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    (b : ∀ i, X i → OnePoint ℂ) (hb : ∀ i, Continuous (b i))
    (v : ∀ i, X i → (Fin n → ℂ))
    (hv : ∀ i, ContinuousOn (v i) {z | b i z ≠ ∞})
    (hcover : ∀ y ∈ 𝒠                   ℂ I, 𝒜               y M.parameter ∉ F →
      ∃ (i : ι) (z : X i), b i z = (𝒜               y M.parameter : ℂ) ∧ v i z = y) :
    ∃ (i : ι) (z : X i), b i z = (𝒜               x M.parameter : ℂ) ∧ v i z = x := by
  classical
  let t := 𝒜               x M.parameter
  let B : Set (OnePoint ℂ) := (↑) '' closedBall t 1
  let K (i : ι) := (b i) ⁻¹' B
  let g (i : ι) (z : X i) : OnePoint ℂ × (Fin n → ℂ) := (b i z, v i z)
  let L : Set (OnePoint ℂ × (Fin n → ℂ)) := ⋃ i, g i '' K i
  have hB : IsCompact B := (isCompact_closedBall t 1).image OnePoint.continuous_coe
  have hK (i : ι) : IsCompact (K i) := (hB.isClosed.preimage (hb i)).isCompact
  have hg (i : ι) : ContinuousOn (g i) (K i) := by
    apply (hb i).continuousOn.prodMk
    apply (hv i).mono
    rintro z ⟨w, _, hw⟩
    change b i z ≠ ∞
    exact hw ▸ OnePoint.coe_ne_infty w
  have hL : IsClosed L := (isCompact_iUnion (fun i => (hK i).image_of_continuousOn (hg i))).isClosed
  have hmem : ((t : OnePoint ℂ), x) ∈ L := by
    by_contra hn
    let φ (y : Fin n → ℂ) := 𝒜               y M.parameter
    let ψ (y : Fin n → ℂ) : OnePoint ℂ × (Fin n → ℂ) := ((φ y : ℂ), y)
    have hφ : Continuous φ := 𝓦                         M.parameter
    have hψ : Continuous ψ := (OnePoint.continuous_coe.comp hφ).prodMk continuous_id
    let W := ψ ⁻¹' Lᶜ ∩ φ ⁻¹' ball t 1
    have hW : IsOpen W := (hL.isOpen_compl.preimage hψ).inter (isOpen_ball.preimage hφ)
    have hxW : x ∈ W := ⟨hn, mem_ball_self zero_lt_one⟩
    obtain ⟨y, hy, hyW, hyF⟩ := M.exists_point_avoiding_parameters_near hx hW hxW F hF
    obtain ⟨i, z, hbz, hvz⟩ := hcover y hy hyF
    have hzK : z ∈ K i := ⟨φ y, ball_subset_closedBall hyW.2, hbz.symm⟩
    have hgz : g i z = ψ y := Prod.ext hbz hvz
    exact hyW.1 (mem_iUnion.mpr ⟨i, z, hzK, hgz⟩)
  obtain ⟨i, z, _, hz⟩ := mem_iUnion.mp hmem
  exact ⟨i, z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩
end DeterminantalFiniteCurve
end

section
namespace DeterminantalFiniteCurve
open Polynomial
private theorem meromorphicAt_polyEval (P : Polynomial ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) : MeromorphicAt (fun w => P.eval (f w)) z := by
  simp only [eval_eq_sum_range]
  exact MeromorphicAt.fun_sum fun i _ => (MeromorphicAt.const (P.coeff i) z).fun_mul (hf.fun_pow i)
theorem meromorphicAt_planeEval (P : PlanePolynomial) {f g : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (hg : MeromorphicAt g z) :
    MeromorphicAt (fun w => P.eval₂ (evalRingHom (f w)) (g w)) z := by
  simp only [eval₂_eq_sum_range, coe_evalRingHom]
  exact MeromorphicAt.fun_sum fun i _ => (meromorphicAt_polyEval (P.coeff i) hf).fun_mul (hg.fun_pow i)
theorem PlaneModel.meromorphicAt_coordinate {n : ℕ}
    {I : Ideal (DeterminantalCurveFiber.Pol n)} (M : PlaneModel I) (i : Fin n)
    {f g : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) (hg : MeromorphicAt g z) :
    MeromorphicAt (fun w => (M.coordinate i).eval₂ (evalRingHom (f w)) (g w) /
      M.denominator.eval (f w)) z :=
  (meromorphicAt_planeEval (M.coordinate i) hf hg).fun_div (meromorphicAt_polyEval M.denominator hf)
theorem differentiableAt_planeEval (P : PlanePolynomial) {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    DifferentiableAt ℂ (fun w => P.eval₂ (evalRingHom (f w)) (g w)) z := by
  simp only [eval₂_eq_sum_range, coe_evalRingHom]
  exact DifferentiableAt.fun_sum fun i _ => (((P.coeff i).differentiableAt.comp z hf).mul (hg.pow i))
theorem PlaneModel.differentiableAt_coordinate {n : ℕ}
    {I : Ideal (DeterminantalCurveFiber.Pol n)} (M : PlaneModel I) (i : Fin n)
    {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (hD : M.denominator.eval (f z) ≠ 0) :
    DifferentiableAt ℂ (fun w => (M.coordinate i).eval₂ (evalRingHom (f w)) (g w) /
      M.denominator.eval (f w)) z :=
  (differentiableAt_planeEval (M.coordinate i) hf hg).div
    (M.denominator.differentiableAt.comp z hf) hD
end DeterminantalFiniteCurve
end

section
open Complex Function Set Topology UpperHalfPlane
namespace DeterminantalSeven.Ramification
abbrev DiscStar := {w : ℂ // w ≠ 0 ∧ ‖w‖ < 1}
noncomputable def shift (k : ℤ) : C(ℍ, ℍ) where
  toFun z := UpperHalfPlane.mk ((z : ℂ) + (k : ℂ)) (by simpa using z.im_pos)
  continuous_toFun := (UpperHalfPlane.continuous_coe.add continuous_const).upperHalfPlaneMk _
@[simp] theorem coe_shift (k : ℤ) (z : ℍ) : (shift k z : ℂ) = (z : ℂ) + (k : ℂ) := rfl
@[simp] theorem shift_zero (z : ℍ) : shift 0 z = z := by
  apply UpperHalfPlane.ext
  simp
theorem shift_add (k l : ℤ) (z : ℍ) : shift (k + l) z = shift k (shift l z) := by
  apply UpperHalfPlane.ext
  simp only [coe_shift, Int.cast_add]
  ring
noncomputable def discParam (n : ℕ) (hn : 0 < n) : C(ℍ, DiscStar) where
  toFun z := ⟨Periodic.qParam (n : ℝ) z, (@Periodic.qParam_ne_zero (n : ℝ) (z : ℂ)),
    Periodic.norm_qParam_lt_one (by exact_mod_cast hn) z.im_pos⟩
  continuous_toFun := ((Periodic.continuous_qParam (h := n)).comp UpperHalfPlane.continuous_coe).subtype_mk _
@[simp] theorem coe_discParam (n : ℕ) (hn : 0 < n) (z : ℍ) :
    (discParam n hn z : ℂ) = Periodic.qParam (n : ℝ) z := rfl
theorem discParam_surjective (n : ℕ) (hn : 0 < n) : Surjective (discParam n hn) := by
  intro w
  let z := Periodic.invQParam (n : ℝ) (w : ℂ)
  have hz : 0 < z.im := Periodic.im_invQParam_pos_of_norm_lt_one (by exact_mod_cast hn) w.2.2 w.2.1
  refine ⟨UpperHalfPlane.mk z hz, Subtype.ext ?_⟩
  exact Periodic.qParam_right_inv (by exact_mod_cast hn.ne') w.2.1
theorem discParam_eq_iff (n : ℕ) (hn : 0 < n) (z y : ℍ) :
    discParam n hn z = discParam n hn y ↔ ∃ k : ℤ, z = shift ((n : ℤ) * k) y := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Subtype.ext_iff]
  simp only [coe_discParam, Periodic.qParam, 𝔪                  , Ā                               ]
  let b : ℂ := 2 * (Real.pi : ℂ) * 𝓙     
  let c : ℂ := b / (n : ℂ)
  change (∃ k : ℤ, b * (z : ℂ) / (n : ℂ) = b * (y : ℂ) / (n : ℂ) + (k : ℂ) * b) ↔ _
  have hc : c ≠ 0 := div_ne_zero 𝔤                     hn'
  have hx (w : ℂ) : b * w / (n : ℂ) = c * w := by dsimp [c]; rw [div_mul_eq_mul_div]
  have hk (k : ℤ) : (k : ℂ) * b = c * ((n : ℂ) * (k : ℂ)) := by
    dsimp only [c]
    field_simp [hn']
  simp only [hx, hk, ← mul_add, mul_right_inj' hc]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, UpperHalfPlane.ext (by simpa only [coe_shift, 𝕩        , 𝕡            ] using hk)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp only [coe_shift, 𝕩        , 𝕡            ]⟩
theorem discParam_shift (k : ℤ) (z : ℍ) : discParam 1 𝒨        (shift k z) = discParam 1 𝒨        z :=
  (discParam_eq_iff 1 𝒨        _ _).2 ⟨k, by simp⟩
theorem discParam_localHomeomorph (n : ℕ) (hn : 0 < n) : IsLocalHomeomorph (discParam n hn) := by
  have hnn : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let c : ℂ := (2 * (Real.pi : ℂ) * 𝓙     ) / ((n : ℝ) : ℂ)
  have hc : c ≠ 0 := div_ne_zero 𝔤                     hnn
  have he : IsLocalHomeomorph 𝓳        := by
    have hopen : IsOpen {w : ℂ | w ≠ 0} := isClosed_singleton.isOpen_compl
    exact hopen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp 𝖜.isLocalHomeomorph                     
  have h : IsLocalHomeomorph (fun w : ℍ => Periodic.qParam (n : ℝ) w) := by
    have h' := (he.comp (Homeomorph.mulLeft₀ c hc).isLocalHomeomorph).comp
      UpperHalfPlane.isOpenEmbedding_coe.isLocalHomeomorph
    convert h' using 1
    funext w
    show exp (2 * (Real.pi : ℂ) * 𝓙      * w / (n : ℝ)) = exp (c * w)
    rw [div_mul_eq_mul_div]
  have hopen : IsOpen {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1} :=
    (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.inter (isOpen_lt continuous_norm continuous_const)
  exact IsLocalHomeomorph.of_comp (g := ((↑) : DiscStar → ℂ)) (f := discParam n hn)
    h hopen.isOpenEmbedding_subtypeVal.isLocalHomeomorph (discParam n hn).continuous
theorem discParam_isOpenMap (n : ℕ) (hn : 0 < n) : IsOpenMap (discParam n hn) := by
  exact (discParam_localHomeomorph n hn).isOpenMap
theorem discParam_quotient (n : ℕ) (hn : 0 < n) : IsQuotientMap (discParam n hn) :=
  (discParam_isOpenMap n hn).isQuotientMap (discParam n hn).continuous (discParam_surjective n hn)
noncomputable def discPower (n : ℕ) (hn : 0 < n) (w : DiscStar) : DiscStar :=
  ⟨(w : ℂ) ^ n, pow_ne_zero n w.2.1, by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) w.2.2 hn.ne'⟩
@[simp] theorem coe_discPower (n : ℕ) (hn : 0 < n) (w : DiscStar) :
    (discPower n hn w : ℂ) = (w : ℂ) ^ n := rfl
theorem discPower_discParam (n : ℕ) (hn : 0 < n) (z : ℍ) :
    discPower n hn (discParam n hn z) = discParam 1 𝒨        z := by
  apply Subtype.ext
  have hnn : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [coe_discPower, coe_discParam, Periodic.qParam, 𝔪                  ,
    Nat.cast_one, 𝖔              , div_one, ← 𝖟               ]
  congr 1
  rw [mul_comm (n : ℂ), div_mul_cancel₀ _ hnn]
theorem discPower_covering (n : ℕ) (hn : 0 < n) : IsCoveringMap (discPower n hn) := by
  let S : Set ℂ := {w | w ≠ 0 ∧ ‖w‖ < 1}
  have hs : S ⊆ ({0} : Set ℂ)ᶜ := fun _ hw => hw.1
  have cov := ((isCoveringMapOn_npow n (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)).mono hs).isCoveringMap_restrictPreimage
  have e : (fun w : ℂ => w ^ n) ⁻¹' S = S := by
    ext w
    change (w ^ n ≠ 0 ∧ ‖w ^ n‖ < 1) ↔ (w ≠ 0 ∧ ‖w‖ < 1)
    rw [norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) hn.ne', pow_ne_zero_iff hn.ne']
  exact cov.comp_homeomorph (Homeomorph.setCongr e.symm)
end DeterminantalSeven.Ramification
end

section
open Filter Function Metric Set Topology TopologicalSpace
open scoped Topology
namespace DeterminantalSeven.Ramification
abbrev Disc := {w : ℂ // ‖w‖ < 1}
def discCenter : Disc := ⟨0, by simp⟩
private theorem discOpen : IsOpen {w : ℂ | ‖w‖ < 1} := isOpen_lt continuous_norm continuous_const
private theorem discStarOpen : IsOpen {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1} :=
  (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.inter discOpen
def punctureInclusion (z : DiscStar) : Disc := ⟨z.1, z.2.2⟩
theorem punctureInclusion_openEmbedding : IsOpenEmbedding punctureInclusion :=
  discOpen.isOpenEmbedding_subtypeVal.of_comp punctureInclusion discStarOpen.isOpenEmbedding_subtypeVal
section
variable {E I : Type*} (f : I → DiscStar → E)
def FilledEnds (_ : I → DiscStar → E) := E ⊕ I
def regular (x : E) : FilledEnds f := Sum.inl x
def endPoint (i : I) : FilledEnds f := Sum.inr i
noncomputable def fillDisc (i : I) (z : Disc) : FilledEnds f := by
  classical
  exact if h : (z : ℂ) = 0 then endPoint f i else regular f (f i ⟨z, h, z.2⟩)
@[simp] theorem fillDisc_center (i : I) : fillDisc f i discCenter = endPoint f i :=
  dif_pos rfl
theorem fillDisc_eq_regular (i : I) (z : Disc) (hz : (z : ℂ) ≠ 0) :
    fillDisc f i z = regular f (f i ⟨z, hz, z.2⟩) := dif_neg hz
@[simp] theorem fillDisc_punctureInclusion (i : I) (z : DiscStar) :
    fillDisc f i (punctureInclusion z) = regular f (f i z) := fillDisc_eq_regular f i _ z.2.1
private theorem eq_discCenter (z : Disc) (h : (z : ℂ) = 0) : z = discCenter := Subtype.ext h
@[simp] theorem regular_inj (x y : E) : regular f x = regular f y ↔ x = y := ⟨fun h => Sum.inl.inj h, congrArg (regular f)⟩
@[simp] theorem endPoint_inj (i j : I) : endPoint f i = endPoint f j ↔ i = j := ⟨fun h => Sum.inr.inj h, congrArg (endPoint f)⟩
@[simp] theorem regular_ne_endPoint (x : E) (i : I) : regular f x ≠ endPoint f i := Sum.inl_ne_inr
@[simp] theorem endPoint_ne_regular (i : I) (x : E) : endPoint f i ≠ regular f x := Sum.inr_ne_inl
noncomputable instance [TopologicalSpace E] : TopologicalSpace (FilledEnds f) :=
  TopologicalSpace.coinduced (regular f) inferInstance ⊔
    ⨆ i, TopologicalSpace.coinduced (fillDisc f i) inferInstance
variable [TopologicalSpace E]
theorem filledEnds_isOpen_iff {S : Set (FilledEnds f)} :
    IsOpen S ↔ IsOpen (regular f ⁻¹' S) ∧ ∀ i, IsOpen (fillDisc f i ⁻¹' S) := by
  change IsOpen[TopologicalSpace.coinduced (regular f) inferInstance ⊔
    ⨆ i, TopologicalSpace.coinduced (fillDisc f i) inferInstance] S ↔ _
  exact isOpen_sup.trans (and_congr isOpen_coinduced
    (isOpen_iSup_iff.trans (forall_congr' fun _ => isOpen_coinduced)))
theorem continuous_regular : Continuous (regular f) :=
  continuous_def.mpr (fun _ h => ((filledEnds_isOpen_iff f).mp h).1)
theorem continuous_fillDisc (i : I) : Continuous (fillDisc f i) :=
  continuous_def.mpr (fun _ h => ((filledEnds_isOpen_iff f).mp h).2 i)
theorem filledEnds_continuous_iff {Y : Type*} [TopologicalSpace Y] (g : FilledEnds f → Y) :
    Continuous g ↔ Continuous (g ∘ regular f) ∧ ∀ i, Continuous (g ∘ fillDisc f i) := by
  constructor
  · intro hg
    exact ⟨hg.comp (continuous_regular f), fun i => hg.comp (continuous_fillDisc f i)⟩
  · rintro ⟨hreg, hfill⟩
    apply continuous_def.mpr
    intro s hs
    exact (filledEnds_isOpen_iff f).mpr
      ⟨hreg.isOpen_preimage _ hs, fun i => (hfill i).isOpen_preimage _ hs⟩
variable (hf : ∀ i, IsOpenEmbedding (f i))
include hf in
theorem regular_openEmbedding : IsOpenEmbedding (regular f) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_regular f) (fun _ _ => (regular_inj f _ _).mp)
  intro S hS
  apply (filledEnds_isOpen_iff f).mpr
  refine ⟨?_, fun i => ?_⟩
  · simpa only [preimage_image_eq _ (fun _ _ => (regular_inj f _ _).mp)] using hS
  · have heq : fillDisc f i ⁻¹' (regular f '' S) = punctureInclusion '' (f i ⁻¹' S) := by
      ext z
      by_cases hz : (z : ℂ) = 0
      · obtain rfl := eq_discCenter z hz
        constructor
        · rintro ⟨w, -, hw⟩
          exact (regular_ne_endPoint f w i (hw.trans (fillDisc_center f i))).elim
        · rintro ⟨w, -, hw⟩
          exact (w.2.1 (congrArg Subtype.val hw)).elim
      · rw [mem_preimage, fillDisc_eq_regular f i z hz]
        constructor
        · rintro ⟨w, hw, hw'⟩
          refine ⟨⟨z, hz, z.2⟩, ?_, rfl⟩
          change f i ⟨z, hz, z.2⟩ ∈ S
          rw [← (regular_inj f _ _).mp hw']
          exact hw
        · rintro ⟨w, hw, hw'⟩
          have he : w = (⟨z, hz, z.2⟩ : DiscStar) := Subtype.ext (congrArg (fun t : Disc => (t : ℂ)) hw')
          exact ⟨f i w, hw, congrArg (regular f ∘ f i) he⟩
    rw [heq]
    exact punctureInclusion_openEmbedding.isOpenMap _ ((hf i).continuous.isOpen_preimage _ hS)
include hf in
private theorem fillDisc_injective (i : I) : Injective (fillDisc f i) := by
  intro x y h
  by_cases hx : (x : ℂ) = 0 <;> by_cases hy : (y : ℂ) = 0
  · exact Subtype.ext (hx.trans hy.symm)
  · rw [eq_discCenter x hx, fillDisc_center, fillDisc_eq_regular f i y hy] at h
    exact (endPoint_ne_regular f _ _ h).elim
  · rw [eq_discCenter y hy, fillDisc_center, fillDisc_eq_regular f i x hx] at h
    exact (regular_ne_endPoint f _ _ h).elim
  · rw [fillDisc_eq_regular f i x hx, fillDisc_eq_regular f i y hy] at h
    exact Subtype.ext (congrArg (fun t : DiscStar => (t : ℂ)) ((hf i).injective ((regular_inj f _ _).mp h)))
variable (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
omit [TopologicalSpace E] in
include hdisj in
theorem fillDisc_ranges_disjoint : Pairwise fun i j => Disjoint (range (fillDisc f i)) (range (fillDisc f j)) := by
  intro i j hij
  rw [𝒼             ]
  rintro _ ⟨x, rfl⟩ ⟨y, he⟩
  by_cases hx : (x : ℂ) = 0 <;> by_cases hy : (y : ℂ) = 0
  · rw [eq_discCenter x hx, eq_discCenter y hy, fillDisc_center, fillDisc_center] at he
    exact hij ((endPoint_inj f _ _).mp he).symm
  · rw [eq_discCenter x hx, fillDisc_center, fillDisc_eq_regular f j y hy] at he
    exact regular_ne_endPoint f _ _ he
  · rw [eq_discCenter y hy, fillDisc_center, fillDisc_eq_regular f i x hx] at he
    exact endPoint_ne_regular f _ _ he
  · rw [fillDisc_eq_regular f i x hx, fillDisc_eq_regular f j y hy, regular_inj] at he
    exact 𝒼.mp              (hdisj hij) ⟨⟨x, hx, x.2⟩, rfl⟩ ⟨⟨y, hy, y.2⟩, he⟩
include hf hdisj in
theorem fillDisc_openEmbedding (i : I) : IsOpenEmbedding (fillDisc f i) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_fillDisc f i) (fillDisc_injective f hf i)
  intro W hW
  apply (filledEnds_isOpen_iff f).mpr
  constructor
  · have heq : regular f ⁻¹' (fillDisc f i '' W) = f i '' (punctureInclusion ⁻¹' W) := by
      ext x
      constructor
      · rintro ⟨z, hz, hze⟩
        have hzn : (z : ℂ) ≠ 0 := by
          intro he
          rw [eq_discCenter z he, fillDisc_center] at hze
          exact endPoint_ne_regular f _ _ hze
        rw [fillDisc_eq_regular f i z hzn, regular_inj] at hze
        exact ⟨⟨z, hzn, z.2⟩, hz, hze⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨punctureInclusion z, hz, fillDisc_punctureInclusion f i z⟩
    rw [heq]
    exact (hf i).isOpenMap _ (punctureInclusion_openEmbedding.continuous.isOpen_preimage _ hW)
  · intro j
    by_cases hij : i = j
    · subst j
      rw [preimage_image_eq _ (fillDisc_injective f hf i)]
      exact hW
    · have hempty : fillDisc f j ⁻¹' (fillDisc f i '' W) = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro z ⟨w, -, hw⟩
        exact 𝒼.mp              (fillDisc_ranges_disjoint f hdisj hij) ⟨w, hw⟩ ⟨z, rfl⟩
      rw [hempty]
      exact isOpen_empty
end
end DeterminantalSeven.Ramification
end

section
open Filter Function Metric Set Topology TopologicalSpace
open scoped Topology
namespace DeterminantalSeven.Ramification
variable {E I : Type*} [TopologicalSpace E] (f : I → DiscStar → E)
private theorem disc_openEmbedding : IsOpenEmbedding ((↑) : Disc → ℂ) :=
  (isOpen_lt continuous_norm (continuous_const (y := (1 : ℝ)))).isOpenEmbedding_subtypeVal
private theorem discStar_denseRange : DenseRange punctureInclusion := by
  have h : Dense ({(0 : ℂ)}ᶜ : Set ℂ) := dense_compl_singleton 0
  have hd := h.preimage disc_openEmbedding.isOpenMap
  have heq : range punctureInclusion = ((↑) : Disc → ℂ) ⁻¹' ({(0 : ℂ)}ᶜ : Set ℂ) := by
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact q.2.1
    · intro hz
      exact ⟨⟨z, hz, z.2⟩, rfl⟩
  intro z
  rw [heq]
  exact hd z
theorem denseRange_regular : DenseRange (regular f) := by
  intro x
  cases (show E ⊕ I from x) with
  | inl e => exact subset_closure ⟨e, rfl⟩
  | inr i =>
    change endPoint f i ∈ closure (range (regular f))
    rw [← fillDisc_center f i]
    have hx := mem_closure_image (continuous_fillDisc f i).continuousAt (discStar_denseRange discCenter)
    exact closure_mono (show fillDisc f i '' range punctureInclusion ⊆ range (regular f) by
      rintro x ⟨z, ⟨w, rfl⟩, rfl⟩
      exact ⟨f i w, (fillDisc_punctureInclusion f i w).symm⟩) hx
theorem filledEnds_connected [ConnectedSpace E] : ConnectedSpace (FilledEnds f) := by
  rw [connectedSpace_iff_univ, ← (denseRange_regular f).closure_range]
  exact (isConnected_range (continuous_regular f)).closure
theorem filledEnds_compact [Finite I] (K : Set E) (hK : IsCompact K) (r : I → ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i < 1)
    (hcore : ∀ x : E, x ∈ K ∨ ∃ i, ∃ z : DiscStar, ‖(z : ℂ)‖ ≤ r i ∧ f i z = x) :
    CompactSpace (FilledEnds f) := by
  let V (i : I) := ((↑) : Disc → ℂ) ⁻¹' closedBall 0 (r i)
  have hV (i : I) : IsCompact (V i) := by
    refine disc_openEmbedding.isInducing.isCompact_preimage' (isCompact_closedBall _ _) ?_
    intro z hz
    have hzn : ‖z‖ < 1 := (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz : ‖z‖ ≤ r i).trans_lt (hr₁ i)
    exact ⟨⟨z, hzn⟩, rfl⟩
  have hUV : IsCompact ((regular f '' K) ∪ ⋃ i, fillDisc f i '' V i) :=
    (hK.image (continuous_regular f)).union (isCompact_iUnion fun i => (hV i).image (continuous_fillDisc f i))
  have heq : ((regular f '' K) ∪ ⋃ i, fillDisc f i '' V i) = univ := by
    apply eq_univ_of_forall
    intro x
    cases (show E ⊕ I from x) with
    | inl e =>
      rcases hcore e with he | ⟨i, z, hz, hze⟩
      · exact Or.inl ⟨e, he, rfl⟩
      · refine Or.inr (mem_iUnion.mpr ⟨i, ⟨punctureInclusion z, ?_, ?_⟩⟩)
        · simpa only [V, mem_preimage, Metric.mem_closedBall, dist_zero_right, punctureInclusion] using hz
        · rw [fillDisc_punctureInclusion, hze]
          rfl
    | inr i =>
      refine Or.inr (mem_iUnion.mpr ⟨i, ⟨discCenter, ?_, fillDisc_center f i⟩⟩)
      simpa [V, discCenter] using hr₀ i
  exact isCompact_univ_iff.mp (heq ▸ hUV)
variable (hf : ∀ i, IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
private instance : Nonempty Disc := ⟨discCenter⟩
private noncomputable def discInComplex : OpenPartialHomeomorph Disc ℂ :=
  disc_openEmbedding.toOpenPartialHomeomorph _
noncomputable def endChart (i : I) : OpenPartialHomeomorph ℂ (FilledEnds f) :=
  discInComplex.symm.trans ((fillDisc_openEmbedding f hf hdisj i).toOpenPartialHomeomorph _)
theorem endChart_source (i : I) : (endChart f hf hdisj i).source = {z : ℂ | ‖z‖ < 1} := by
  simp [endChart, discInComplex]
theorem endChart_apply (i : I) {z : ℂ} (hz : ‖z‖ < 1) :
    endChart f hf hdisj i z = fillDisc f i ⟨z, hz⟩ := by
  have he := disc_openEmbedding.toOpenPartialHomeomorph_left_inv ((↑) : Disc → ℂ) (x := ⟨z, hz⟩)
  change discInComplex.symm z = (⟨z, hz⟩ : Disc) at he
  simp [endChart, OpenPartialHomeomorph.trans_apply, he]
@[simp] theorem endChart_zero (i : I) : endChart f hf hdisj i 0 = endPoint f i := by
  rw [endChart_apply f hf hdisj i (z := 0) (by simp)]
  exact fillDisc_center f i
theorem endChart_at_puncture (i : I) (z : DiscStar) :
    endChart f hf hdisj i (z : ℂ) = regular f (f i z) := by
  rw [endChart_apply f hf hdisj i z.2.2]
  exact fillDisc_punctureInclusion f i z
end DeterminantalSeven.Ramification
end

section
open Filter Function Set Topology UpperHalfPlane
namespace DeterminantalSeven.Ramification
variable {E : Type*} [TopologicalSpace E] {p : E → DiscStar}
private theorem shift_surjective (k : ℤ) : Surjective (shift k) := by
  intro z
  exact ⟨shift (-k) z, by rw [← shift_add, add_neg_cancel, shift_zero]⟩
private theorem compose_shift (u : C(ℍ, E))
    (hu : p ∘ u = discParam 1 𝒨       ) (k : ℤ) :
    p ∘ u.comp (shift k) = discParam 1 𝒨        := by
  funext z
  exact (congrFun hu (shift k z)).trans (discParam_shift k z)
private def periods (u : C(ℍ, E)) : AddSubgroup ℤ where
  carrier := {k | ∀ z, u (shift k z) = u z}
  zero_mem' := fun z => by rw [shift_zero]
  add_mem' := fun {k l} hk hl z => by rw [shift_add, hk, hl]
  neg_mem' := fun {k} hk z => by
    have h := hk (shift (-k) z)
    rwa [← shift_add, add_neg_cancel, shift_zero, eq_comm] at h
private theorem mem_periods_of_eq (hp : IsCoveringMap p) (u : C(ℍ, E))
    (hu : p ∘ u = discParam 1 𝒨       ) (k : ℤ) (z : ℍ)
    (h : u (shift k z) = u z) : k ∈ periods u := by
  have heq := hp.eq_of_comp_eq (u.comp (shift k)).continuous u.continuous
    ((compose_shift u hu k).trans hu.symm) z h
  exact fun x => congrFun heq x
private theorem exists_positive_period_generator (hp : IsCoveringMap p) (u : C(ℍ, E))
    (hu : p ∘ u = discParam 1 𝒨       ) (z : ℍ)
    [Finite (p ⁻¹' {discParam 1 𝒨        z})] :
    ∃ n : ℕ, 0 < n ∧ periods u = AddSubgroup.zmultiples (n : ℤ) := by
  let f (k : ℤ) : (p ⁻¹' {discParam 1 𝒨        z}) :=
    ⟨u (shift k z), (congrFun hu (shift k z)).trans (discParam_shift k z)⟩
  obtain ⟨k, l, hkl, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hmem : k - l ∈ periods u := by
    apply mem_periods_of_eq hp u hu (k - l) (shift l z)
    rw [← shift_add, sub_add_cancel]
    exact congrArg Subtype.val heq
  have hcyc : IsAddCyclic (periods u) := inferInstance
  obtain ⟨m, hm⟩ := ((periods u).isAddCyclic_iff_exists_zmultiples_eq_top).mp hcyc
  have hm0 : m ≠ 0 := by
    intro hz
    rw [← hm, hz, 𝔄                  , zero_dvd_iff] at hmem
    exact hkl (sub_eq_zero.mp hmem)
  exact ⟨m.natAbs, Int.natAbs_pos.mpr hm0, hm.symm.trans (Int.zmultiples_natAbs m).symm⟩
private theorem lift_fibres (hp : IsCoveringMap p) (u : C(ℍ, E))
    (hu : p ∘ u = discParam 1 𝒨       )
    (n : ℕ) (hn : 0 < n) (hperiod : periods u = AddSubgroup.zmultiples (n : ℤ))
    (z y : ℍ) : u z = u y ↔ discParam n hn z = discParam n hn y := by
  rw [discParam_eq_iff]
  constructor
  · intro h
    have hq : discParam 1 𝒨        z = discParam 1 𝒨        y := by
      rw [← congrFun hu z, ← congrFun hu y]
      exact congrArg p h
    obtain ⟨k, hk⟩ := (discParam_eq_iff 1 𝒨        z y).1 hq
    have hk' : z = shift k y := by simpa using hk
    have hper : k ∈ periods u := mem_periods_of_eq hp u hu k y (hk' ▸ h)
    rw [hperiod, 𝔄                  ] at hper
    obtain ⟨m, hm⟩ := hper
    exact ⟨m, by simpa only [hm] using hk'⟩
  · rintro ⟨k, rfl⟩
    have hm : (n : ℤ) * k ∈ periods u := by rw [hperiod, 𝔄                  ]; exact dvd_mul_right _ _
    exact hm y
private theorem lift_range_eq_of_inter (hp : IsCoveringMap p) (u v : C(ℍ, E))
    (hu : p ∘ u = discParam 1 𝒨       ) (hv : p ∘ v = discParam 1 𝒨       )
    (x y : ℍ) (hx : v x = u y) : range v = range u := by
  have hq : discParam 1 𝒨        x = discParam 1 𝒨        y := by
    rw [← congrFun hv x, ← congrFun hu y]
    exact congrArg p hx
  obtain ⟨k, hk⟩ := (discParam_eq_iff 1 𝒨        x y).1 hq
  have hk' : x = shift k y := by simpa using hk
  have hxk : v (shift k y) = u y := hk' ▸ hx
  have heq := hp.eq_of_comp_eq (v.comp (shift k)).continuous u.continuous
    ((compose_shift v hv k).trans hu.symm) y hxk
  rw [← heq, ContinuousMap.coe_comp, range_comp, (shift_surjective k).range_eq, image_univ]
private theorem isLocalHomeomorph_lift (hp : IsCoveringMap p) (u : C(ℍ, E))
    (hu : p ∘ u = discParam 1 𝒨       ) : IsLocalHomeomorph u := by
  have h : IsLocalHomeomorph (discParam 1 𝒨       ) := discParam_localHomeomorph 1 𝒨       
  rw [← hu] at h
  exact h.of_comp hp.isLocalHomeomorph u.continuous
private theorem lift_range_component (hp : IsCoveringMap p) (u : C(ℍ, E))
    (hu : p ∘ u = discParam 1 𝒨       ) (z : ℍ) : range u = connectedComponent (u z) := by
  have hpre : IsPreconnected (range u) := isPreconnected_range u.continuous
  have hopen : IsOpen (range u) := (isLocalHomeomorph_lift hp u hu).isOpenMap.isOpen_range
  have hclosed : IsClosed (range u) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro e he
    obtain ⟨x, hx⟩ := discParam_surjective 1 𝒨        (p e)
    obtain ⟨v, ⟨hvx, hv⟩, -⟩ := hp.existsUnique_continuousMap_lifts (discParam 1 𝒨       ) x e hx.symm
    apply mem_of_superset
      ((isLocalHomeomorph_lift hp v hv).isOpenMap.isOpen_range.mem_nhds ⟨x, hvx⟩)
    rintro _ ⟨a, rfl⟩ ⟨b, hab⟩
    have hr := lift_range_eq_of_inter hp u v hu hv a b hab.symm
    exact he (hr ▸ (show e ∈ range v from ⟨x, hvx⟩))
  exact le_antisymm (hpre.subset_connectedComponent ⟨z, rfl⟩)
    ((show IsClopen (range u) from ⟨hclosed, hopen⟩).connectedComponent_subset ⟨z, rfl⟩)
theorem exists_ramified_component (hp : IsCoveringMap p) (e : E)
    [Finite (p ⁻¹' {p e})] :
    ∃ (n : ℕ) (hn : 0 < n) (f : C(DiscStar, E)),
      IsOpenEmbedding f ∧ range f = connectedComponent e ∧ p ∘ f = discPower n hn := by
  obtain ⟨z, hz⟩ := discParam_surjective 1 𝒨        (p e)
  obtain ⟨u, ⟨huz, hu⟩, -⟩ := hp.existsUnique_continuousMap_lifts (discParam 1 𝒨       ) z e hz.symm
  have : Finite (p ⁻¹' {discParam 1 𝒨        z}) := hz ▸ inferInstanceAs (Finite (p ⁻¹' {p e}))
  obtain ⟨n, hn, hgen⟩ := exists_positive_period_generator hp u hu z
  let Q := discParam_quotient n hn
  have hfac : FactorsThrough (u : ℍ → E) (discParam n hn) :=
    fun _ _ h => (lift_fibres hp u hu n hn hgen _ _).2 h
  let f := Q.lift u hfac
  have hcomp : ∀ x, f (discParam n hn x) = u x :=
    fun x => congrArg (fun H : C(ℍ, E) => H x) (Q.lift_comp u hfac)
  have hpow : p ∘ f = discPower n hn := by
    funext w
    obtain ⟨x, rfl⟩ := Q.surjective w
    rw [comp_apply, hcomp, discPower_discParam]
    exact congrFun hu x
  have hfi : Injective f := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Q.surjective a
    obtain ⟨y, rfl⟩ := Q.surjective b
    rw [hcomp, hcomp] at hab
    exact (lift_fibres hp u hu n hn hgen x y).1 hab
  have hf' : IsLocalHomeomorph (p ∘ f) := hpow.symm ▸ (discPower_covering n hn).isLocalHomeomorph
  have hr : range f = range u := by
    have heq : (f : DiscStar → E) ∘ discParam n hn = u := funext hcomp
    rw [← heq, range_comp, Q.surjective.range_eq, image_univ]
  refine ⟨n, hn, f, (hf'.of_comp hp.isLocalHomeomorph f.continuous).isOpenEmbedding_of_injective hfi,
    hr.trans ((lift_range_component hp u hu z).trans ?_), hpow⟩
  rw [huz]
end DeterminantalSeven.Ramification
end

section
open Filter Function Set Topology
namespace DeterminantalSeven.Ramification
variable {E : Type*} [TopologicalSpace E] {p : E → DiscStar}
theorem discPower_surjective (n : ℕ) (hn : 0 < n) : Surjective (discPower n hn) := by
  intro w
  obtain ⟨z, rfl⟩ := discParam_surjective 1 𝒨        w
  exact ⟨discParam n hn z, discPower_discParam n hn z⟩
theorem finite_connectedComponents_of_covering_disc (hp : IsCoveringMap p)
    (hf : ∀ z : DiscStar, (p ⁻¹' {z}).Finite) (w : DiscStar) : Finite (ConnectedComponents E) := by
  let fin : Finite (p ⁻¹' {w}) := (hf w).to_subtype
  apply Finite.of_surjective (fun z : (p ⁻¹' {w}) => (z.1 : ConnectedComponents E))
  intro c
  obtain ⟨e, rfl⟩ := ConnectedComponents.surjective_coe c
  have : Finite (p ⁻¹' {p e}) := (hf (p e)).to_subtype
  obtain ⟨n, hn, f, -, hR, hP⟩ := exists_ramified_component hp e
  obtain ⟨z, hz⟩ := discPower_surjective n hn w
  have he : p (f z) = w := (congrFun hP z).trans hz
  exact ⟨⟨f z, he⟩, ConnectedComponents.coe_eq_coe'.2 (hR ▸ ⟨z, rfl⟩)⟩
structure PuncturedDiscCharts (p : E → DiscStar) where
  degree : ConnectedComponents E → ℕ
  positive : ∀ c, 0 < degree c
  chart : ConnectedComponents E → C(DiscStar, E)
  isOpenEmbedding : ∀ c, IsOpenEmbedding (chart c)
  pairwise_disjoint : Pairwise fun c d => Disjoint (𝒪      (chart c)) (𝒪      (chart d))
  image_component : ∀ (e : E), 𝒪      (chart (e : ConnectedComponents E)) = connectedComponent e
  projection : ∀ c, p ∘ chart c = discPower (degree c) (positive c)
noncomputable def puncturedDiscCharts (hp : IsCoveringMap p)
    (hf : ∀ z : DiscStar, (p ⁻¹' {z}).Finite) : PuncturedDiscCharts p := by
  classical
  choose rep hrep using (ConnectedComponents.surjective_coe (α := E))
  have h (c : ConnectedComponents E) : ∃ (n : ℕ) (hn : 0 < n) (f : C(DiscStar, E)),
      IsOpenEmbedding f ∧ range f = connectedComponent (rep c) ∧ p ∘ f = discPower n hn := by
    have : Finite (p ⁻¹' {p (rep c)}) := (hf (p (rep c))).to_subtype
    exact exists_ramified_component hp (rep c)
  choose n hn f hemb hR hP using h
  refine ⟨n, hn, f, hemb, ?_, ?_, hP⟩
  · intro a b hab
    rw [hR, hR]
    apply connectedComponent_disjoint
    intro he
    exact hab ((hrep a).symm.trans ((ConnectedComponents.coe_eq_coe.mpr he).trans (hrep b)))
  · intro e
    rw [hR]
    exact ConnectedComponents.coe_eq_coe.mp (hrep (e : ConnectedComponents E))
theorem PuncturedDiscCharts.exists_preimage (charts : PuncturedDiscCharts p) (e : E) :
    ∃ z : DiscStar, charts.chart (e : ConnectedComponents E) z = e := by
  rw [← 𝕥         , charts.image_component]
  exact mem_connectedComponent
end DeterminantalSeven.Ramification
end

section
open Set Topology TopologicalSpace
namespace DeterminantalSeven.Ramification
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
theorem covering_isProperMap_of_finite_fibres (hp : IsCoveringMap p)
    (hfinite : ∀ x : X, (p ⁻¹' {x}).Finite) : IsProperMap p := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hp.continuous, ?_, fun x => (hfinite x).isCompact⟩
  classical
  choose hdisc U hxU hU hpre H hH using hp
  have hUcover : (⋃ x, U x) = (univ : Set X) := by
    ext x
    exact iff_true_intro (mem_iUnion.mpr ⟨x, hxU x⟩)
  have hcover := IsOpenCover.of_sets hU hUcover
  apply hcover.isClosedMap_iff_restrictPreimage.mpr
  intro x
  let : Finite (p ⁻¹' {x}) := (hfinite x).to_subtype
  change IsClosedMap ((U x).restrictPreimage p)
  have heq : (U x).restrictPreimage p = Prod.fst ∘ H x := by
    funext e
    exact Subtype.ext (hH x e).symm
  rw [heq]
  exact isClosedMap_fst_of_compactSpace.comp (H x).isClosedMap
end DeterminantalSeven.Ramification
end

section
open Filter Function Set Topology
namespace DeterminantalSeven.Ramification
variable {E X B : Type*} [TopologicalSpace E] [TopologicalSpace X]
section Restriction
variable (p : E → X) (g : DiscStar → X) (hg : IsOpenEmbedding g)
noncomputable def diskProjection : (p ⁻¹' range g) → DiscStar :=
  hg.isEmbedding.toHomeomorph.symm ∘ (range g).restrictPreimage p
omit [TopologicalSpace E] in
theorem diskProjection_map (e : (p ⁻¹' range g)) : g (diskProjection p g hg e) = p e := by
  exact congrArg Subtype.val (hg.isEmbedding.toHomeomorph.apply_symm_apply ((range g).restrictPreimage p e))
theorem diskProjection_covering (hp : IsCoveringMap p) : IsCoveringMap (diskProjection p g hg) :=
  (hp.restrictPreimage (range g)).homeomorph_comp hg.isEmbedding.toHomeomorph.symm
omit [TopologicalSpace E] in
theorem diskProjection_finite (hp : ∀ x : X, (p ⁻¹' {x}).Finite) (z : DiscStar) :
    (diskProjection p g hg ⁻¹' {z}).Finite := by
  have : Finite (p ⁻¹' {g z}) := (hp (g z)).to_subtype
  have sub (x : (diskProjection p g hg ⁻¹' {z})) : p x.1.1 = g z := by
    have he : diskProjection p g hg x.1 = z := x.2
    rw [← (diskProjection_map p g hg x.1), he]
  let inj (x : (diskProjection p g hg ⁻¹' {z})) : (p ⁻¹' {g z}) := ⟨x.1.1, sub x⟩
  have hfin : Finite (diskProjection p g hg ⁻¹' {z}) := 𝔺                inj (by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun t : (p ⁻¹' {g z}) => (t : E)) h)))
  exact 𝕨         _
end Restriction
section Family
variable (p : E → X) (g : B → DiscStar → X)
abbrev EndIndices := Σ b : B, ConnectedComponents (p ⁻¹' range (g b))
variable (hg : ∀ b, IsOpenEmbedding (g b)) (hp : IsCoveringMap p)
  (hfinite : ∀ x : X, (p ⁻¹' {x}).Finite)
private noncomputable def bCharts (b : B) : PuncturedDiscCharts (diskProjection p (g b) (hg b)) :=
  puncturedDiscCharts (diskProjection_covering p (g b) (hg b) hp)
    (diskProjection_finite p (g b) (hg b) hfinite)
noncomputable def gluedEndParam (i : EndIndices p g) : DiscStar → E :=
  Subtype.val ∘ (bCharts p g hg hp hfinite i.1).chart i.2
noncomputable def gluedEndDegree (i : EndIndices p g) : ℕ :=
  (bCharts p g hg hp hfinite i.1).degree i.2
theorem gluedEndDegree_pos (i : EndIndices p g) : 0 < gluedEndDegree p g hg hp hfinite i :=
  (bCharts p g hg hp hfinite i.1).positive i.2
theorem gluedEndParam_openEmbedding (i : EndIndices p g) :
    IsOpenEmbedding (gluedEndParam p g hg hp hfinite i) :=
  ((hg i.1).isOpen_range.preimage hp.continuous).isOpenEmbedding_subtypeVal.comp
    ((bCharts p g hg hp hfinite i.1).isOpenEmbedding i.2)
include hg hp hfinite in
theorem gluedEndParam_finite [Finite B] (w : DiscStar) : Finite (EndIndices p g) := by
  have : ∀ b : B, Finite (ConnectedComponents (p ⁻¹' range (g b))) := fun b =>
    finite_connectedComponents_of_covering_disc (diskProjection_covering p (g b) (hg b) hp)
      (diskProjection_finite p (g b) (hg b) hfinite) w
  infer_instance
theorem gluedEndParam_projection (i : EndIndices p g) (z : DiscStar) :
    p (gluedEndParam p g hg hp hfinite i z) =
      g i.1 (discPower (gluedEndDegree p g hg hp hfinite i) (gluedEndDegree_pos p g hg hp hfinite i) z) := by
  let c := bCharts p g hg hp hfinite i.1
  let y := c.chart i.2 z
  have h := congrFun (c.projection i.2) z
  change p y.1 = _
  rw [← diskProjection_map p (g i.1) (hg i.1) y]
  exact congrArg (g i.1) h
theorem exists_gluedEndParam_preimage {b : B} (e : E) (he : p e ∈ range (g b)) :
    ∃ (i : EndIndices p g) (z : DiscStar), i.1 = b ∧ gluedEndParam p g hg hp hfinite i z = e := by
  let e' : (p ⁻¹' range (g b)) := ⟨e, he⟩
  let c := bCharts p g hg hp hfinite b
  obtain ⟨z, hz⟩ := c.exists_preimage e'
  refine ⟨⟨b, ConnectedComponents.mk e'⟩, z, rfl, ?_⟩
  change ((c.chart (ConnectedComponents.mk e') z : (p ⁻¹' range (g b))) : E) = e
  exact congrArg (fun t : (p ⁻¹' range (g b)) => (t : E)) hz
theorem gluedEndParam_disjoint (hdisj : Pairwise fun b c => Disjoint (range (g b)) (range (g c))) :
    Pairwise fun i j => Disjoint (range (gluedEndParam p g hg hp hfinite i))
      (range (gluedEndParam p g hg hp hfinite j)) := by
  rintro ⟨b, i⟩ ⟨c, j⟩ hij
  rw [𝒼             ]
  rintro x ⟨z, hz⟩ ⟨w, hw⟩
  by_cases hbc : b = c
  · subst c
    have hne : i ≠ j := fun h => hij (by cases h; rfl)
    let charts := bCharts p g hg hp hfinite b
    have he : charts.chart i z = charts.chart j w := Subtype.ext (hz.trans hw.symm)
    exact 𝒼.mp              (charts.pairwise_disjoint hne) ⟨z, rfl⟩ ⟨w, he.symm⟩
  · have hb : p x ∈ range (g b) := ⟨_, (gluedEndParam_projection p g hg hp hfinite ⟨b,i⟩ z).symm.trans (congrArg p hz)⟩
    have hc : p x ∈ range (g c) := ⟨_, (gluedEndParam_projection p g hg hp hfinite ⟨c,j⟩ w).symm.trans (congrArg p hw)⟩
    exact 𝒼.mp              (hdisj hbc) hb hc
end Family
end DeterminantalSeven.Ramification
end

section
open Filter Function Metric Set Topology TopologicalSpace
open scoped Topology
namespace DeterminantalSeven.Ramification
variable {E Y B : Type*} [TopologicalSpace E] [TopologicalSpace Y]
abbrev regularBase (b : B → Disc → Y) : Set Y := (range fun i => b i discCenter)ᶜ
variable (b : B → Disc → Y) (hb : ∀ i, IsOpenEmbedding (b i))
  (hdisj : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
include hb hdisj in
private theorem puncture_isRegular (i : B) (z : DiscStar) : b i (punctureInclusion z) ∈ regularBase b := by
  rintro ⟨j, hj⟩
  by_cases hji : j = i
  · subst j
    have he := (hb i).injective hj
    exact z.2.1 (congrArg (fun x : Disc => (x : ℂ)) he).symm
  · exact (𝒼.mp              (hdisj hji) ⟨discCenter, rfl⟩ ⟨punctureInclusion z, hj.symm⟩)
def basePuncture (i : B) (z : DiscStar) : regularBase b :=
  ⟨b i (punctureInclusion z), puncture_isRegular b hb hdisj i z⟩
theorem basePuncture_openEmbedding [T2Space Y] [Finite B] (i : B) :
    IsOpenEmbedding (basePuncture b hb hdisj i) := by
  have hopen : IsOpen (regularBase b) := (𝕠             _).isClosed.isOpen_compl
  exact hopen.isOpenEmbedding_subtypeVal.of_comp (basePuncture b hb hdisj i)
    ((hb i).comp punctureInclusion_openEmbedding)
theorem basePuncture_disjoint : Pairwise fun i j => Disjoint (range (basePuncture b hb hdisj i))
    (range (basePuncture b hb hdisj j)) := by
  intro i j hij
  rw [𝒼             ]
  rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
  exact 𝒼.mp              (hdisj hij) ⟨punctureInclusion z, rfl⟩
    ⟨punctureInclusion w, congrArg Subtype.val hw⟩
section Base
variable [T2Space Y] [Finite B]
variable (p : E → regularBase b) (hp : IsCoveringMap p)
  (hfinite : ∀ x : regularBase b, (p ⁻¹' {x}).Finite)
abbrev CompletedCover := FilledEnds (gluedEndParam p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite)
def completedProjection : CompletedCover b hb hdisj p hp hfinite → Y :=
  Sum.elim (Subtype.val ∘ p) (fun i => b i.1 discCenter)
private def fullDiscPower (n : ℕ) (hn : 0 < n) (z : Disc) : Disc :=
  ⟨(z : ℂ) ^ n, by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) z.2 hn.ne'⟩
private theorem fullDiscPower_continuous (n : ℕ) (hn : 0 < n) : Continuous (fullDiscPower n hn) :=
  (continuous_subtype_val.pow n).subtype_mk _
private theorem completedProjection_comp_fillDisc (i : EndIndices p (basePuncture b hb hdisj)) :
    completedProjection b hb hdisj p hp hfinite ∘ fillDisc (gluedEndParam p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i = b i.1 ∘ fullDiscPower ((gluedEndDegree p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i) ((gluedEndDegree_pos p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i) := by
  funext z
  by_cases hz : (z : ℂ) = 0
  · have he : z = discCenter := Subtype.ext hz
    subst z
    rw [comp_apply, fillDisc_center]
    have he : fullDiscPower ((gluedEndDegree p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i) ((gluedEndDegree_pos p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i) discCenter = discCenter := by
      apply Subtype.ext
      exact zero_pow ((gluedEndDegree_pos p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i).ne'
    rw [comp_apply, he]
    rfl
  · rw [comp_apply, fillDisc_eq_regular (gluedEndParam p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i z hz]
    change (p ((gluedEndParam p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i ⟨z, hz, z.2⟩) : Y) = b i.1 (fullDiscPower ((gluedEndDegree p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i) ((gluedEndDegree_pos p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i) z)
    exact congrArg Subtype.val (gluedEndParam_projection p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite i ⟨z, hz, z.2⟩)
theorem completedProjection_continuous : Continuous (completedProjection b hb hdisj p hp hfinite) := by
  rw [filledEnds_continuous_iff]
  refine ⟨continuous_subtype_val.comp hp.continuous, fun i => ?_⟩
  rw [completedProjection_comp_fillDisc b hb hdisj p hp hfinite i]
  exact (hb i.1).continuous.comp (fullDiscPower_continuous _ _)
theorem completedCover_compact [CompactSpace Y] : CompactSpace (CompletedCover b hb hdisj p hp hfinite) := by
  have : Finite (EndIndices p (basePuncture b hb hdisj)) := gluedEndParam_finite p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite
    (discParam 1 𝒨        UpperHalfPlane.I)
  let S : Set Disc := {z | ‖(z : ℂ)‖ < (1 / 2 : ℝ)}
  let K : Set Y := (⋃ i, b i '' S)ᶜ
  have hKo : IsOpen (⋃ i, b i '' S) := by
    exact isOpen_iUnion fun i => (hb i).isOpenMap S
      (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
  have hKR : K ⊆ regularBase b := by
    rintro _ hy ⟨i, rfl⟩
    exact hy (mem_iUnion.mpr ⟨i, ⟨discCenter, by norm_num [S, discCenter], rfl⟩⟩)
  let K' : Set (regularBase b) := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := IsInducing.subtypeVal.isCompact_preimage' (show IsCompact K from hKo.isClosed_compl.isCompact)
    (by simpa only [Subtype.range_val] using hKR)
  have hKp : IsCompact (p ⁻¹' K') := (covering_isProperMap_of_finite_fibres hp hfinite).isCompact_preimage hK'
  let r (i : EndIndices p (basePuncture b hb hdisj)) : ℝ := (1 / 2 : ℝ) ^ (((gluedEndDegree p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i : ℝ)⁻¹)
  have hr₀ (i : EndIndices p (basePuncture b hb hdisj)) : 0 ≤ r i := Real.rpow_nonneg (by norm_num) _
  have hr₁ (i : EndIndices p (basePuncture b hb hdisj)) : r i < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
    (inv_pos.mpr (by exact_mod_cast (gluedEndDegree_pos p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i))
  refine filledEnds_compact (gluedEndParam p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) _ hKp r hr₀ hr₁ (fun e => ?_)
  classical
  by_cases he : (p e : Y) ∈ K
  · exact Or.inl he
  · have hex : (p e : Y) ∈ ⋃ i, b i '' S := by simpa [K] using he
    obtain ⟨i₀, t, ht, hte⟩ := mem_iUnion.mp hex
    have ht0 : (t : ℂ) ≠ 0 := by
      intro h
      have heq : t = discCenter := Subtype.ext h
      exact (p e).2 ⟨i₀, heq ▸ hte⟩
    let t' : DiscStar := ⟨t, ht0, t.2⟩
    have hte' : (basePuncture b hb hdisj) i₀ t' = p e := Subtype.ext hte
    obtain ⟨i, z, hi, hze⟩ := exists_gluedEndParam_preimage p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite e ⟨t', hte'⟩
    have hq : (basePuncture b hb hdisj) i.1 (discPower ((gluedEndDegree p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i) ((gluedEndDegree_pos p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i) z) = (basePuncture b hb hdisj) i.1 t' := by
      rw [← gluedEndParam_projection p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite i z, hze, hi, hte']
    have heq := congrArg (fun w : DiscStar => ‖(w : ℂ)‖)
      (((basePuncture_openEmbedding b hb hdisj) i.1).injective hq)
    have hnrm : ‖(z : ℂ)‖ ^ (gluedEndDegree p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i = ‖(t : ℂ)‖ := by simpa only [coe_discPower, norm_pow] using heq
    have hpow : r i ^ (gluedEndDegree p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i = (1 / 2 : ℝ) := Real.rpow_inv_natCast_pow (by norm_num) ((gluedEndDegree_pos p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i).ne'
    have hlt : ‖(z : ℂ)‖ ^ (gluedEndDegree p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i < r i ^ (gluedEndDegree p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i := by rw [hnrm, hpow]; exact ht
    exact Or.inr ⟨i, z, ((pow_lt_pow_iff_left₀ (norm_nonneg _) (hr₀ i) ((gluedEndDegree_pos p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i).ne').mp hlt).le, hze⟩
theorem completedCover_connected [ConnectedSpace E] : ConnectedSpace (CompletedCover b hb hdisj p hp hfinite) :=
  filledEnds_connected (gluedEndParam p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite)
noncomputable def completedRegular (x : E) : CompletedCover b hb hdisj p hp hfinite := regular (gluedEndParam p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) x
theorem completedRegular_openEmbedding : IsOpenEmbedding (completedRegular b hb hdisj p hp hfinite) :=
  regular_openEmbedding (gluedEndParam p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) (gluedEndParam_openEmbedding p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite)
abbrev CompletedEnd := EndIndices p (basePuncture b hb hdisj)
noncomputable def completedEndPoint (i : CompletedEnd b hb hdisj p) : CompletedCover b hb hdisj p hp hfinite := endPoint (gluedEndParam p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i
noncomputable def completedEndChart (i : CompletedEnd b hb hdisj p) :
    OpenPartialHomeomorph ℂ (CompletedCover b hb hdisj p hp hfinite) :=
  endChart (gluedEndParam p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) (gluedEndParam_openEmbedding p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite)
    (gluedEndParam_disjoint p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite (basePuncture_disjoint b hb hdisj)) i
theorem completedEndChart_source (i : CompletedEnd b hb hdisj p) :
    (completedEndChart b hb hdisj p hp hfinite i).source = {z : ℂ | ‖z‖ < 1} :=
  endChart_source (gluedEndParam p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) _ _ i
@[simp] theorem completedEndChart_zero (i : CompletedEnd b hb hdisj p) :
    completedEndChart b hb hdisj p hp hfinite i 0 = completedEndPoint b hb hdisj p hp hfinite i :=
  endChart_zero (gluedEndParam p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) _ _ i
theorem completedEndChart_punctured (i : CompletedEnd b hb hdisj p) (z : DiscStar) :
    completedEndChart b hb hdisj p hp hfinite i (z : ℂ) =
      completedRegular b hb hdisj p hp hfinite ((gluedEndParam p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) i z) := endChart_at_puncture (gluedEndParam p (basePuncture b hb hdisj) (basePuncture_openEmbedding b hb hdisj) hp hfinite) _ _ i z
end Base
end DeterminantalSeven.Ramification
end

section
open Filter Function Set Topology TopologicalSpace
open scoped Topology
namespace DeterminantalSeven.Ramification
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
theorem isOpen_component_of_localHomeomorph [LocallyConnectedSpace X]
    (hp : IsLocalHomeomorph p) (e : E) : IsOpen (connectedComponent e) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨φ, hys, -⟩ := hp y
  have hxt := φ.map_source hys
  obtain ⟨V, hVsub, hVo, hxV, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp (inferInstance : LocallyConnectedSpace X)
      (φ y) φ.target (φ.open_target.mem_nhds hxt)
  have hyV : y ∈ φ.symm '' V := ⟨φ y, hxV, φ.left_inv hys⟩
  have hconn : IsConnected (φ.symm '' V) := hVc.image _ (φ.continuousOn_symm.mono hVsub)
  have hle : φ.symm '' V ⊆ connectedComponent e :=
    connectedComponent_eq hy ▸ hconn.isPreconnected.subset_connectedComponent hyV
  exact Filter.mem_of_superset ((φ.isOpen_image_symm_of_subset_target hVo hVsub).mem_nhds hyV) hle
omit [TopologicalSpace X] in
theorem componentProjection_finite (hfinite : ∀ x : X, (p ⁻¹' {x}).Finite) (e : E) (x : X) :
    (((p ∘ Subtype.val) : (connectedComponent e) → X) ⁻¹' {x}).Finite := by
  have : Finite (p ⁻¹' {x}) := (hfinite x).to_subtype
  let j (a : (((p ∘ Subtype.val) : (connectedComponent e) → X) ⁻¹' {x})) : (p ⁻¹' {x}) :=
    ⟨a.1.1, a.2⟩
  have hfin : Finite ((((p ∘ Subtype.val) : (connectedComponent e) → X) ⁻¹' {x})) := 𝔺                j (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : (p ⁻¹' {x}) => (t : E)) h)))
  exact 𝕨         _
theorem covering_connectedComponent [LocallyConnectedSpace X] [T2Space E]
    (hp : IsCoveringMap p) (hfinite : ∀ x : X, (p ⁻¹' {x}).Finite) (e : E) :
    IsCoveringMap ((p ∘ Subtype.val) : (connectedComponent e) → X) := by
  let r : (connectedComponent e) → X := p ∘ Subtype.val
  have hopen : IsOpen (connectedComponent e) := isOpen_component_of_localHomeomorph hp.isLocalHomeomorph e
  have hclosed : IsClosedMap r := (covering_isProperMap_of_finite_fibres hp hfinite).isClosedMap.comp
    (isClosed_connectedComponent (x := e)).isClosedEmbedding_subtypeVal.isClosedMap
  have hlocal : IsLocalHomeomorph r := hp.isLocalHomeomorph.comp hopen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  exact isCoveringMap_iff_isCoveringMapOn_univ.mpr
    (hclosed.isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ => componentProjection_finite hfinite e x)
      (hlocal.isLocalHomeomorphOn.mono (subset_univ _)))
theorem covering_connectedComponent_surjective [ConnectedSpace X] [LocallyConnectedSpace X] [T2Space E]
    (hp : IsCoveringMap p) (hfinite : ∀ x : X, (p ⁻¹' {x}).Finite) (e : E) :
    Surjective ((p ∘ Subtype.val) : (connectedComponent e) → X) := by
  let r : (connectedComponent e) → X := p ∘ Subtype.val
  have hc := covering_connectedComponent hp hfinite e
  have hclosed := covering_isProperMap_of_finite_fibres hc (componentProjection_finite hfinite e)
  have hh : IsClopen (range r) := ⟨hclosed.isClosedMap.isClosed_range, hc.isOpenMap.isOpen_range⟩
  exact range_eq_univ.mp (hh.eq_univ ⟨p e, ⟨⟨e, mem_connectedComponent⟩, rfl⟩⟩)
end DeterminantalSeven.Ramification
end

section
namespace DeterminantalSeven.Ramification
open Bornology Filter Function Set Topology
open scoped Topology OnePoint
private noncomputable def sphereInv (z : OnePoint ℂ) : OnePoint ℂ :=
  z.elim ((0 : ℂ) : OnePoint ℂ) fun w =>
    if w = 0 then ∞ else ((w⁻¹ : ℂ) : OnePoint ℂ)
@[simp] private lemma sphereInv_infty : sphereInv ∞ = ((0 : ℂ) : OnePoint ℂ) := rfl
@[simp] private lemma sphereInv_zero : sphereInv ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  simp [sphereInv]
private lemma sphereInv_coe (z : ℂ) (hz : z ≠ 0) :
    sphereInv (z : OnePoint ℂ) = (z⁻¹ : ℂ) := by
  simp [sphereInv, hz]
private theorem sphereInv_continuous : Continuous sphereInv := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [sphereInv_infty, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have h : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ))
        (cobounded ℂ) (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
      (OnePoint.continuous_coe.continuousAt.tendsto.comp tendsto_inv₀_cobounded)
    refine h.congr' ?_
    filter_upwards [eventually_ne_of_tendsto_norm_atTop
      (tendsto_norm_cobounded_atTop (E := ℂ)) (0 : ℂ)] with z hz
    exact (sphereInv_coe z hz).symm
  · apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      rw [← continuousWithinAt_compl_self]
      have hcoe : Tendsto ((↑) : ℂ → OnePoint ℂ) (cobounded ℂ) (𝓝 ∞) := by
        rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty
      have h := hcoe.comp tendsto_inv₀_nhdsNE_zero
      rw [ContinuousWithinAt, sphereInv_zero]
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (sphereInv_coe w (show w ≠ 0 from hw)).symm
    · have h : ContinuousAt (fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ)) z :=
        OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      refine h.congr ?_
      filter_upwards [eventually_ne_nhds hz] with w hw
      exact (sphereInv_coe w hw).symm
private theorem sphereInv_involutive : Involutive sphereInv := by
  intro z
  induction z using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · subst z
      simp
    · rw [sphereInv_coe _ hz, sphereInv_coe _ (inv_ne_zero hz), inv_inv]
private noncomputable def sphereInvHomeomorph : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toEquiv := sphereInv_involutive.toPerm sphereInv
  continuous_toFun := sphereInv_continuous
  continuous_invFun := sphereInv_continuous
def sphereBadSet (S : Set ℂ) : Set (OnePoint ℂ) :=
  range (fun i : OnePoint S => i.map Subtype.val)
theorem finite_sphere_end_index {S : Set ℂ} (hS : S.Finite) : Finite (OnePoint S) := by
  let : Finite S := hS
  change Finite (Option S)
  infer_instance
theorem sphereBadSet_finite {S : Set ℂ} (hS : S.Finite) : (sphereBadSet S).Finite := by
  let : Finite (OnePoint S) := finite_sphere_end_index hS
  exact finite_range _
@[simp] theorem infty_mem_sphereBadSet (S : Set ℂ) : ∞ ∈ sphereBadSet S := ⟨∞, rfl⟩
@[simp] theorem coe_mem_sphereBadSet {S : Set ℂ} {z : ℂ} :
    (z : OnePoint ℂ) ∈ sphereBadSet S ↔ z ∈ S := by
  constructor
  · rintro ⟨i, hi⟩
    induction i using OnePoint.rec with
    | infty => exact (OnePoint.infty_ne_coe _ hi).elim
    | coe b =>
      have he : b.val = z := OnePoint.coe_injective hi
      exact he ▸ b.property
  · intro hz
    exact ⟨((⟨z, hz⟩ : S) : OnePoint S), rfl⟩
private theorem regular_subset_range_coe (S : Set ℂ) :
    (sphereBadSet S)ᶜ ⊆ range ((↑) : ℂ → OnePoint ℂ) := by
  intro z hz
  induction z using OnePoint.rec with
  | infty => exact (hz (infty_mem_sphereBadSet S)).elim
  | coe z => exact ⟨z, rfl⟩
private theorem preimage_regular_eq (S : Set ℂ) :
    ((↑) : ℂ → OnePoint ℂ) ⁻¹' (sphereBadSet S)ᶜ = Sᶜ := by
  ext z
  simp
noncomputable def sphereRegularHomeomorph (S : Set ℂ) :
    (Sᶜ : Set ℂ) ≃ₜ ((sphereBadSet S)ᶜ : Set (OnePoint ℂ)) :=
  (Homeomorph.setCongr (preimage_regular_eq S).symm).trans
    (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphOfSubsetRange (regular_subset_range_coe S))
private theorem sphereCenter_injective (S : Set ℂ) :
    Injective (fun i : OnePoint S => i.map Subtype.val) := by
  intro i j h
  induction i using OnePoint.rec <;> induction j using OnePoint.rec
  · rfl
  · exact (OnePoint.infty_ne_coe _ h).elim
  · exact (OnePoint.coe_ne_infty _ h).elim
  · exact congrArg OnePoint.some (Subtype.ext (OnePoint.coe_injective h))
private noncomputable def sphereLocalMap (S : Set ℂ) (i : OnePoint S) : ℂ → OnePoint ℂ :=
  i.elim (sphereInv ∘ ((↑) : ℂ → OnePoint ℂ))
    (fun t z => (((t : ℂ) + z : ℂ) : OnePoint ℂ))
private theorem sphereLocalMap_isOpenEmbedding (S : Set ℂ) (i : OnePoint S) :
    IsOpenEmbedding (sphereLocalMap S i) := by
  induction i using OnePoint.rec with
  | infty =>
    exact sphereInvHomeomorph.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  | coe t =>
    exact OnePoint.isOpenEmbedding_coe.comp (Homeomorph.addLeft (t : ℂ)).isOpenEmbedding
@[simp] private theorem sphereLocalMap_zero (S : Set ℂ) (i : OnePoint S) :
    sphereLocalMap S i 0 = i.map Subtype.val := by
  induction i using OnePoint.rec with
  | infty => exact sphereInv_zero
  | coe t =>
    change (((t : ℂ) + 0 : ℂ) : OnePoint ℂ) = ((t : ℂ) : OnePoint ℂ)
    simp
private noncomputable def sphereDiscMap (S : Set ℂ) (i : OnePoint S) (r : ℝ) (z : Disc) :
    OnePoint ℂ := sphereLocalMap S i ((r : ℂ) * (z : ℂ))
private theorem sphereDiscMap_isOpenEmbedding (S : Set ℂ) (i : OnePoint S) {r : ℝ} (hr : 0 < r) :
    IsOpenEmbedding (sphereDiscMap S i r) := by
  have hc : (r : ℂ) ≠ 0 := 𝒺.mpr                   hr.ne'
  have hD : IsOpenEmbedding ((↑) : Disc → ℂ) :=
    (isOpen_lt continuous_norm continuous_const).isOpenEmbedding_subtypeVal
  exact (sphereLocalMap_isOpenEmbedding S i).comp
    ((Homeomorph.mulLeft₀ (r : ℂ) hc).isOpenEmbedding.comp hD)
structure SphereEndCharts (S : Set ℂ) where
  radius : OnePoint S → ℝ
  radius_pos : ∀ i, 0 < radius i
  pairwise_disjoint : Pairwise fun i j =>
    Disjoint (range (sphereDiscMap S i (radius i))) (range (sphereDiscMap S j (radius j)))
noncomputable def SphereEndCharts.chart {S : Set ℂ} (C : SphereEndCharts S) (i : OnePoint S) :
    Disc → OnePoint ℂ :=
  sphereDiscMap S i (C.radius i)
theorem SphereEndCharts.isOpenEmbedding {S : Set ℂ} (C : SphereEndCharts S) (i : OnePoint S) :
    IsOpenEmbedding (C.chart i) := sphereDiscMap_isOpenEmbedding S i (C.radius_pos i)
@[simp] theorem SphereEndCharts.center_eq {S : Set ℂ} (C : SphereEndCharts S) (i : OnePoint S) :
    C.chart i discCenter = i.map Subtype.val := by
  change sphereLocalMap S i ((C.radius i : ℂ) * 0) = i.map Subtype.val
  rw [mul_zero, sphereLocalMap_zero]
theorem SphereEndCharts.chart_finite {S : Set ℂ} (C : SphereEndCharts S) (t : S) (z : Disc) :
    C.chart (t : OnePoint S) z = (((t : ℂ) + (C.radius (t : OnePoint S) : ℂ) * (z : ℂ) : ℂ) :
      OnePoint ℂ) := rfl
theorem SphereEndCharts.chart_infty {S : Set ℂ} (C : SphereEndCharts S) (z : Disc)
    (hz : (z : ℂ) ≠ 0) : C.chart ∞ z =
      ((((C.radius ∞ : ℂ) * (z : ℂ))⁻¹ : ℂ) : OnePoint ℂ) := by
  exact sphereInv_coe _ (mul_ne_zero (𝒺.mpr                   (C.radius_pos ∞).ne') hz)
theorem SphereEndCharts.puncture_regular {S : Set ℂ} (C : SphereEndCharts S) (i : OnePoint S)
    (z : DiscStar) : C.chart i (punctureInclusion z) ∈ (sphereBadSet S)ᶜ := by
  rintro ⟨j, hj⟩
  have h : C.chart j discCenter = C.chart i (punctureInclusion z) := (C.center_eq j).trans hj
  by_cases hji : j = i
  · subst j
    exact z.property.1 (congrArg Subtype.val ((C.isOpenEmbedding i).injective h)).symm
  · exact 𝒼.mp              (C.pairwise_disjoint hji) ⟨discCenter, h⟩ ⟨punctureInclusion z, rfl⟩
noncomputable def sphereEndCharts (S : Set ℂ) (hS : S.Finite) : SphereEndCharts S := by
  classical
  apply Classical.choice
  obtain ⟨U, hU, hdisj⟩ := (sphereBadSet_finite hS).t2_separation
  have ho (i : OnePoint S) : ∃ r : ℝ, 0 < r ∧
      Metric.ball 0 r ⊆ sphereLocalMap S i ⁻¹' U (i.map Subtype.val) := by
    apply Metric.mem_nhds_iff.mp
    have hm : sphereLocalMap S i 0 ∈ U (i.map Subtype.val) := by
      rw [sphereLocalMap_zero]
      exact (hU _).1
    exact (sphereLocalMap_isOpenEmbedding S i).continuous.continuousAt ((hU _).2.mem_nhds hm)
  choose r hr hsub using ho
  have hrange (i : OnePoint S) : range (sphereDiscMap S i (r i)) ⊆ U (i.map Subtype.val) := by
    rintro _ ⟨z, rfl⟩
    apply hsub i
    rw [Metric.mem_ball, dist_zero_right, norm_mul, 𝖗             , Real.norm_of_nonneg (hr i).le]
    exact mul_lt_of_lt_one_right (hr i) z.property
  refine ⟨⟨r, hr, fun i j hij => ?_⟩⟩
  exact (hdisj ⟨i, rfl⟩ ⟨j, rfl⟩ ((sphereCenter_injective S).ne hij)).mono
    (hrange i) (hrange j)
noncomputable def SphereEndCharts.parameter {S : Set ℂ} (C : SphereEndCharts S) (i : OnePoint S)
    (n : ℕ) (z : ℂ) : ℂ :=
  i.elim (((C.radius ∞ : ℂ) * z ^ n)⁻¹) (fun t =>
    (t : ℂ) + (C.radius (t : OnePoint S) : ℂ) * z ^ n)
theorem SphereEndCharts.chart_discPower {S : Set ℂ} (C : SphereEndCharts S)
    (i : OnePoint S) (n : ℕ) (hn : 0 < n) (z : DiscStar) :
    C.chart i (punctureInclusion (discPower n hn z)) =
      (C.parameter i n (z : ℂ) : OnePoint ℂ) := by
  induction i using OnePoint.rec with
  | infty => exact C.chart_infty _ (pow_ne_zero _ z.property.1)
  | coe t => exact C.chart_finite t _
theorem SphereEndCharts.parameter_not_mem {S : Set ℂ} (C : SphereEndCharts S)
    (i : OnePoint S) (n : ℕ) (hn : 0 < n) (z : DiscStar) :
    C.parameter i n (z : ℂ) ∉ S := by
  intro h
  exact C.puncture_regular i (discPower n hn z) (C.chart_discPower i n hn z ▸ coe_mem_sphereBadSet.mpr h)
theorem SphereEndCharts.parameter_differentiableAt {S : Set ℂ} (C : SphereEndCharts S)
    (i : OnePoint S) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (C.parameter i n) z := by
  induction i using OnePoint.rec with
  | infty =>
    change DifferentiableAt ℂ (fun w : ℂ => ((C.radius ∞ : ℂ) * w ^ n)⁻¹) z
    have hd : DifferentiableAt ℂ (fun w : ℂ => (C.radius ∞ : ℂ) * w ^ n) z := by fun_prop
    apply hd.inv
    exact mul_ne_zero (𝒺.mpr                   (C.radius_pos ∞).ne') (pow_ne_zero _ hz)
  | coe t =>
    change DifferentiableAt ℂ (fun w : ℂ => (t : ℂ) + (C.radius (t : OnePoint S) : ℂ) * w ^ n) z
    fun_prop
theorem SphereEndCharts.parameter_meromorphicAt {S : Set ℂ} (C : SphereEndCharts S)
    (i : OnePoint S) (n : ℕ) : MeromorphicAt (C.parameter i n) 0 := by
  induction i using OnePoint.rec with
  | infty => exact ((MeromorphicAt.const (C.radius ∞ : ℂ) 0).mul ((MeromorphicAt.id 0).pow n)).inv
  | coe t =>
    exact (MeromorphicAt.const (t : ℂ) 0).add
      ((MeromorphicAt.const (C.radius (t : OnePoint S) : ℂ) 0).mul ((MeromorphicAt.id 0).pow n))
theorem SphereEndCharts.parameter_tendsto_finite {S : Set ℂ} (C : SphereEndCharts S)
    (t : S) (n : ℕ) (hn : 0 < n) :
    Tendsto (C.parameter (t : OnePoint S) n) (𝓝[≠] (0 : ℂ)) (𝓝 (t : ℂ)) := by
  have h : Continuous (fun w : ℂ => (t : ℂ) + (C.radius (t : OnePoint S) : ℂ) * w ^ n) := by
    fun_prop
  have ht : Tendsto (fun w : ℂ => (t : ℂ) + (C.radius (t : OnePoint S) : ℂ) * w ^ n)
      (𝓝 (0 : ℂ)) (𝓝 (t : ℂ)) := by
    simpa only [zero_pow hn.ne', mul_zero, add_zero] using h.continuousAt.tendsto (x := (0 : ℂ))
  exact ht.mono_left nhdsWithin_le_nhds
end DeterminantalSeven.Ramification
end

section
open Filter Function Metric Set Topology TopologicalSpace
open scoped Topology OnePoint
namespace DeterminantalSeven.Ramification
variable {S : Set ℂ} (C : SphereEndCharts S)
theorem regularBase_sphere : regularBase C.chart = (sphereBadSet S)ᶜ := by
  simp only [regularBase, SphereEndCharts.center_eq, sphereBadSet]
noncomputable def sphereChartHomeomorph : (Sᶜ : Set ℂ) ≃ₜ regularBase C.chart :=
  (sphereRegularHomeomorph S).trans (Homeomorph.setCongr (regularBase_sphere C).symm)
theorem regularPlane_pathConnected (hS : S.Finite) : PathConnectedSpace (Sᶜ : Set ℂ) := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  exact hS.countable.isPathConnected_compl_of_one_lt_rank (by rw [𝖑                     ]; norm_num)
theorem regularPlane_locallyConnected (hS : S.Finite) : LocallyConnectedSpace (Sᶜ : Set ℂ) :=
  hS.isClosed.isOpen_compl.locallyConnectedSpace
section Completion
variable {E : Type*} [TopologicalSpace E] [T2Space E] [Finite (OnePoint S)]
    (hS : S.Finite) (p : E → (Sᶜ : Set ℂ)) (hp : IsCoveringMap p)
    (hf : ∀ a : (Sᶜ : Set ℂ), (p ⁻¹' {a}).Finite) (e : E)
noncomputable def componentSphereProjection (x : connectedComponent e) : regularBase C.chart :=
  sphereChartHomeomorph C (p x.1)
omit [Finite (OnePoint S)] in
include hS hp hf in
theorem componentSphereProjection_covering : IsCoveringMap (componentSphereProjection C p e) := by
  have := regularPlane_locallyConnected hS
  exact (covering_connectedComponent hp hf e).homeomorph_comp (sphereChartHomeomorph C)
omit [T2Space E] [Finite (OnePoint S)] in
include hf in
theorem componentSphereProjection_finite (a : regularBase C.chart) :
    (componentSphereProjection C p e ⁻¹' {a}).Finite := by
  let H := sphereChartHomeomorph C
  have heq : componentSphereProjection C p e ⁻¹' {a} =
      (((p ∘ Subtype.val) : (connectedComponent e) → (Sᶜ : Set ℂ)) ⁻¹' {H.symm a}) := by
    ext x
    change (H (p x.1) = a) ↔ p x.1 = H.symm a
    rw [H.eq_symm_apply]
  rw [heq]
  exact componentProjection_finite hf e _
abbrev SphereCompletion := CompletedCover C.chart C.isOpenEmbedding C.pairwise_disjoint (componentSphereProjection C p e) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e)
abbrev SphereChartEnd := CompletedEnd C.chart C.isOpenEmbedding C.pairwise_disjoint (componentSphereProjection C p e)
theorem sphereCompletion_compact : CompactSpace (SphereCompletion C hS p hp hf e) :=
  completedCover_compact C.chart C.isOpenEmbedding C.pairwise_disjoint (componentSphereProjection C p e) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e)
theorem sphereCompletion_connected : ConnectedSpace (SphereCompletion C hS p hp hf e) := by
  have : ConnectedSpace (connectedComponent e) := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  exact completedCover_connected C.chart C.isOpenEmbedding C.pairwise_disjoint (componentSphereProjection C p e) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e)
noncomputable def sphereCompletion_regular : (connectedComponent e) → SphereCompletion C hS p hp hf e :=
  completedRegular C.chart C.isOpenEmbedding C.pairwise_disjoint (componentSphereProjection C p e) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e)
theorem sphereCompletion_regular_openEmbedding : IsOpenEmbedding (sphereCompletion_regular C hS p hp hf e) :=
  completedRegular_openEmbedding C.chart C.isOpenEmbedding C.pairwise_disjoint (componentSphereProjection C p e) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e)
noncomputable def sphereCompletion_endPoint (i : SphereChartEnd C p e) : SphereCompletion C hS p hp hf e :=
  completedEndPoint C.chart C.isOpenEmbedding C.pairwise_disjoint (componentSphereProjection C p e) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e) i
noncomputable def sphereCompletion_endChart (i : SphereChartEnd C p e) :
    OpenPartialHomeomorph ℂ (SphereCompletion C hS p hp hf e) :=
  completedEndChart C.chart C.isOpenEmbedding C.pairwise_disjoint (componentSphereProjection C p e) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e) i
theorem sphereCompletion_endChart_source (i : SphereChartEnd C p e) :
    (sphereCompletion_endChart C hS p hp hf e i).source = {z : ℂ | ‖z‖ < 1} :=
  completedEndChart_source C.chart C.isOpenEmbedding C.pairwise_disjoint (componentSphereProjection C p e) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e) i
@[simp] theorem sphereCompletion_endChart_zero (i : SphereChartEnd C p e) :
    sphereCompletion_endChart C hS p hp hf e i 0 = sphereCompletion_endPoint C hS p hp hf e i :=
  completedEndChart_zero C.chart C.isOpenEmbedding C.pairwise_disjoint (componentSphereProjection C p e) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e) i
noncomputable def sphereCompletion_endParam (i : SphereChartEnd C p e) : DiscStar → (connectedComponent e) :=
  gluedEndParam (componentSphereProjection C p e) (basePuncture C.chart C.isOpenEmbedding C.pairwise_disjoint) (basePuncture_openEmbedding C.chart C.isOpenEmbedding C.pairwise_disjoint) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e) i
noncomputable def sphereCompletion_endDegree (i : SphereChartEnd C p e) : ℕ :=
  gluedEndDegree (componentSphereProjection C p e) (basePuncture C.chart C.isOpenEmbedding C.pairwise_disjoint) (basePuncture_openEmbedding C.chart C.isOpenEmbedding C.pairwise_disjoint) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e) i
theorem sphereCompletion_endDegree_pos (i : SphereChartEnd C p e) :
    0 < sphereCompletion_endDegree C hS p hp hf e i :=
  gluedEndDegree_pos (componentSphereProjection C p e) (basePuncture C.chart C.isOpenEmbedding C.pairwise_disjoint) (basePuncture_openEmbedding C.chart C.isOpenEmbedding C.pairwise_disjoint) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e) i
theorem sphereCompletion_endChart_punctured (i : SphereChartEnd C p e) (z : DiscStar) :
    sphereCompletion_endChart C hS p hp hf e i (z : ℂ) =
      sphereCompletion_regular C hS p hp hf e (sphereCompletion_endParam C hS p hp hf e i z) :=
  completedEndChart_punctured C.chart C.isOpenEmbedding C.pairwise_disjoint (componentSphereProjection C p e) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e) i z
theorem sphereCompletion_endParam_continuous (i : SphereChartEnd C p e) :
    Continuous (sphereCompletion_endParam C hS p hp hf e i) :=
  (gluedEndParam_openEmbedding (componentSphereProjection C p e) (basePuncture C.chart C.isOpenEmbedding C.pairwise_disjoint) (basePuncture_openEmbedding C.chart C.isOpenEmbedding C.pairwise_disjoint) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e) i).continuous
theorem sphereCompletion_parameter (i : SphereChartEnd C p e) (z : DiscStar) :
    (p (sphereCompletion_endParam C hS p hp hf e i z).val : ℂ) =
      C.parameter i.1 (sphereCompletion_endDegree C hS p hp hf e i) (z : ℂ) := by
  let n := sphereCompletion_endDegree C hS p hp hf e i
  have hn := sphereCompletion_endDegree_pos C hS p hp hf e i
  apply OnePoint.coe_injective
  have h := congrArg Subtype.val (gluedEndParam_projection (componentSphereProjection C p e) (basePuncture C.chart C.isOpenEmbedding C.pairwise_disjoint) (basePuncture_openEmbedding C.chart C.isOpenEmbedding C.pairwise_disjoint) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e) i z)
  change (↑(p (sphereCompletion_endParam C hS p hp hf e i z).val).val : OnePoint ℂ) = _
  exact h.trans (C.chart_discPower i.1 n hn z)
noncomputable def sphereCompletion_projection : SphereCompletion C hS p hp hf e → OnePoint ℂ :=
  completedProjection C.chart C.isOpenEmbedding C.pairwise_disjoint (componentSphereProjection C p e) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e)
theorem sphereCompletion_projection_continuous :
    Continuous (sphereCompletion_projection C hS p hp hf e) :=
  completedProjection_continuous C.chart C.isOpenEmbedding C.pairwise_disjoint (componentSphereProjection C p e) (componentSphereProjection_covering C hS p hp hf e) (componentSphereProjection_finite C p hf e)
@[simp] theorem sphereCompletion_projection_regular (x : connectedComponent e) :
    sphereCompletion_projection C hS p hp hf e (sphereCompletion_regular C hS p hp hf e x) =
    (p x.val : ℂ) := rfl
@[simp] theorem sphereCompletion_projection_endPoint (i : SphereChartEnd C p e) :
    sphereCompletion_projection C hS p hp hf e (sphereCompletion_endPoint C hS p hp hf e i) =
    i.1.map (Subtype.val : S → ℂ) := C.center_eq i.1
theorem sphereCompletion_cases (x : SphereCompletion C hS p hp hf e) :
    (∃ y : connectedComponent e, sphereCompletion_regular C hS p hp hf e y = x) ∨
    (∃ i : SphereChartEnd C p e, sphereCompletion_endPoint C hS p hp hf e i = x) := by
  change ((connectedComponent e) ⊕ SphereChartEnd C p e) at x
  cases x with
  | inl y => exact Or.inl ⟨y, rfl⟩
  | inr i => exact Or.inr ⟨i, rfl⟩
end Completion
end DeterminantalSeven.Ramification
end

section
open Complex Filter Function Set Topology
open scoped Topology
namespace DeterminantalSeven.Ramification
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
theorem exists_regular_coordinate {U : Set ℂ} (hU : IsOpen U) (p : E → U)
    (hp : IsCoveringMap p) (e : E) : ∃ φ : OpenPartialHomeomorph ℂ E,
    (0 : ℂ) ∈ φ.source ∧ φ 0 = e ∧ ∀ z ∈ φ.source, (p (φ z) : ℂ) = z + (p e : ℂ) := by
  let q : E → ℂ := Subtype.val ∘ p
  have hq : IsLocalHomeomorph q := hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hp.isLocalHomeomorph
  obtain ⟨ψ, he, hψ⟩ := hq e
  let H : ℂ ≃ₜ ℂ := Homeomorph.addRight (q e)
  let φ := H.transOpenPartialHomeomorph ψ.symm
  have heq (z : ℂ) : H z = z + q e := rfl
  have hH : H 0 = ψ e := by rw [heq, zero_add]; exact congrFun hψ e
  have h0 : (0 : ℂ) ∈ φ.source := by
    change H 0 ∈ ψ.target
    rw [hH]
    exact ψ.map_source he
  refine ⟨φ, h0, ?_, ?_⟩
  · change ψ.symm (H 0) = e
    rw [hH, ψ.left_inv he]
  · intro z hz
    change H z ∈ ψ.target at hz
    change q (ψ.symm (H z)) = z + q e
    calc
      q (ψ.symm (H z)) = ψ (ψ.symm (H z)) := congrFun hψ _
      _ = H z := ψ.right_inv hz
      _ = z + q e := heq z
theorem exists_regular_coordinate_in_openEmbedding {U : Set ℂ} (hU : IsOpen U) (p : E → U)
    (hp : IsCoveringMap p) (j : E → X) (hj : IsOpenEmbedding j) (e : E) :
    ∃ (φ : OpenPartialHomeomorph ℂ E) (ψ : OpenPartialHomeomorph ℂ X),
      (0 : ℂ) ∈ φ.source ∧ φ 0 = e ∧ φ.source = ψ.source ∧ ψ = j ∘ φ ∧
      ∀ z ∈ φ.source, (p (φ z) : ℂ) = z + (p e : ℂ) := by
  obtain ⟨φ, h₀, he, hφ⟩ := exists_regular_coordinate hU p hp e
  let : Nonempty E := ⟨e⟩
  let ψ := φ.trans (hj.toOpenPartialHomeomorph j)
  refine ⟨φ, ψ, h₀, he, ?_, ?_, hφ⟩
  · simp [ψ]
  · funext z
    simp [ψ, OpenPartialHomeomorph.trans_apply]
end DeterminantalSeven.Ramification
end

section
namespace DeterminantalSeven
open Filter Set Polynomial
open scoped NNReal Topology
theorem exists_analyticAt_zero_of_eventually_bounded (f : ℂ → ℂ)
    (hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ f z)
    {C : ℝ} (hb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖f z‖ ≤ C) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ f =ᶠ[𝓝[≠] (0 : ℂ)] g := by
  let S : Set ℂ := {z | z ≠ 0 → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ C}
  have hS : S ∈ 𝓝 (0 : ℂ) := eventually_nhdsWithin_iff.mp (hd.and hb)
  have hdiff : DifferentiableOn ℂ f (S \ {0}) :=
    fun z hz => (hz.1 (by simpa using hz.2)).1.differentiableWithinAt
  have hbounded : BddAbove ((norm ∘ f) '' (S \ {0})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hz.1 (by simpa using hz.2)).2
  let g := 𝒷            f 0 (limUnder (𝓝[≠] (0 : ℂ)) f)
  have hgd : DifferentiableOn ℂ g S := Ă                                                   hS hdiff hbounded
  refine ⟨g, hgd.analyticAt hS, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  symm
  exact 𝓥                  (by simpa using hz) _ _
theorem meromorphicAt_zero_of_power_bound (f : ℂ → ℂ)
    (hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ f z)
    (k : ℕ) {C : ℝ} (hb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z ^ k * f z‖ ≤ C) :
    MeromorphicAt f 0 := by
  have hg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun z => z ^ k * f z) z :=
    hd.mono fun z hz => (differentiableAt_id.pow _).mul hz
  obtain ⟨g, hga, hge⟩ := exists_analyticAt_zero_of_eventually_bounded _ hg hb
  apply MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr
  refine ⟨-(k : ℤ), g, hga, ?_⟩
  filter_upwards [hge, self_mem_nhdsWithin] with z he hz
  have hz0 : z ≠ 0 := by simpa using hz
  rw [sub_zero, zpow_neg, zpow_natCast, smul_eq_mul, ← he, inv_mul_cancel_left₀ (pow_ne_zero _ hz0)]
private theorem Monic.cauchyBound_le_of_bound_coeff {p : Polynomial ℂ} (hp : p.Monic)
    {C : ℝ≥0} (hc : ∀ i < p.natDegree, ‖p.coeff i‖₊ ≤ C) : p.cauchyBound ≤ C + 1 := by
  rw [𝕸                  , hp.leadingCoeff, nnnorm_one, div_one]
  exact add_le_add_left (Ī            fun i hi => hc i (𝕌.mp             hi)) _
theorem meromorphicAt_zero_of_monic_equation (f : ℂ → ℂ) (P : ℂ → Polynomial ℂ)
    (n : ℕ)
    (hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ f z)
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (P z).Monic ∧ (P z).natDegree = n ∧ (P z).IsRoot (f z))
    (hc : ∀ i : Fin n, MeromorphicAt (fun z => (P z).coeff i) 0) : MeromorphicAt f 0 := by
  classical
  choose k hk using hc
  have hcoeff (i : Fin n) : ContinuousAt (fun z : ℂ => z ^ k i * (P z).coeff i) 0 := by
    simpa only [sub_zero, smul_eq_mul] using (hk i).continuousAt
  let A (i : Fin n) : ℝ≥0 := ‖(0 : ℂ) ^ k i * (P 0).coeff i‖₊ + 1
  let C := (𝒝        : Finset (Fin n)).sup A
  let m := (𝒝        : Finset (Fin n)).sup k
  have heC (i : Fin n) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z ^ k i * (P z).coeff i‖₊ ≤ C := by
    have hci := (continuous_nnnorm.continuousAt.comp (hcoeff i)).eventually
      (Iio_mem_nhds (lt_add_one (‖(0 : ℂ) ^ k i * (P 0).coeff i‖₊)))
    exact (hci.filter_mono nhdsWithin_le_nhds).mono fun _ hy =>
      hy.le.trans (𝔥          (f := A) (𝒡            i))
  have hn1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖₊ < 1 :=
    continuous_nnnorm.continuousAt.eventually (Iio_mem_nhds (by simp))
  have hnorm : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖₊ ≤ 1 :=
    (hn1.filter_mono nhdsWithin_le_nhds).mono fun _ hz => hz.le
  apply meromorphicAt_zero_of_power_bound f hd m (C := (C : ℝ) + 1)
  filter_upwards [he, 𝒭.mpr                  heC, hnorm] with z hz hcoeffz hz1
  let Q := (P z).scaleRoots (z ^ m)
  have hQm : Q.Monic := (monic_scaleRoots_iff _).mpr hz.1
  have hQn : Q.natDegree = n := (natDegree_scaleRoots _ _).trans hz.2.1
  have hQroot : Q.IsRoot (z ^ m * f z) := by
    change ((P z).scaleRoots (z ^ m)).eval (z ^ m * f z) = 0
    rw [scaleRoots_eval_mul, hz.2.2, mul_zero]
  have hQb : Q.cauchyBound ≤ C + 1 := by
    apply Monic.cauchyBound_le_of_bound_coeff hQm
    intro i hi
    let j : Fin n := ⟨i, hQn ▸ hi⟩
    have hjm : k j ≤ m := 𝔥          (f := k) (𝒡            j)
    have hjn : 1 ≤ (P z).natDegree - i := by omega
    have hp : k j ≤ m * ((P z).natDegree - i) :=
      hjm.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hexp : m * ((P z).natDegree - i) = k j + (m * ((P z).natDegree - i) - k j) := by omega
    change ‖((P z).scaleRoots (z ^ m)).coeff i‖₊ ≤ C
    rw [coeff_scaleRoots, ← pow_mul, hexp, pow_add]
    rw [show (P z).coeff i * (z ^ k j * z ^ (m * ((P z).natDegree - i) - k j)) =
      (z ^ k j * (P z).coeff j) * z ^ (m * ((P z).natDegree - i) - k j) by
      dsimp [j]
      ring]
    rw [nnnorm_mul, nnnorm_pow]
    exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le hz1)).trans (hcoeffz j)
  exact_mod_cast ((hQroot.norm_lt_cauchyBound hQm.ne_zero).le.trans hQb)
end DeterminantalSeven
end

section
namespace DeterminantalSeven
open Filter Set Polynomial
open scoped Topology
theorem exists_analytic_root_extension {n : ℕ} (c : Fin n → ℂ → ℂ)
    (hc : ∀ i, Continuous (c i)) {g u : ℂ → ℂ} {t : ℂ}
    (hg : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 t))
    (hroot : ∀ᶠ z in 𝓝[≠] (0 : ℂ), monicFamilyEval c (g z, u z) = 0)
    (hu : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ u z) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ u =ᶠ[𝓝[≠] (0 : ℂ)] v ∧
      Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 (v 0)) ∧ monicFamilyEval c (t, v 0) = 0 := by
  let R : ℂ → ℝ := fun z => ∑ i : Fin n, ‖c i z‖
  have hR : Continuous R := by dsimp [R]; fun_prop
  have hlimit := hR.continuousAt.tendsto.comp hg
  have hcoeff : ∀ᶠ z in 𝓝[≠] (0 : ℂ), R (g z) < R t + 1 :=
    hlimit.eventually (Iio_mem_nhds (lt_add_one (R t)))
  have hbound : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖u z‖ ≤ max 1 (R t + 1) := by
    filter_upwards [hroot, hcoeff] with z hz hcz
    exact (norm_le_monicFamily_root c (g z, u z) hz).trans (max_le_max_left 1 hcz.le)
  obtain ⟨v, hva, heq⟩ := exists_analyticAt_zero_of_eventually_bounded u hu hbound
  have hv : Tendsto v (𝓝[≠] (0 : ℂ)) (𝓝 (v 0)) :=
    hva.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := hv.congr' heq.symm
  have hval : monicFamilyEval c (t, v 0) = 0 := by
    have hcomp : Tendsto (fun z => monicFamilyEval c (g z, u z)) (𝓝[≠] (0 : ℂ))
        (𝓝 (monicFamilyEval c (t, v 0))) :=
      (continuous_monicFamilyEval c hc).continuousAt.tendsto.comp (hg.prodMk_nhds hlim)
    exact tendsto_nhds_unique_of_eventuallyEq hcomp tendsto_const_nhds hroot
  exact ⟨v, hva, heq, hlim, hval⟩
theorem exists_specialized_polynomial_root_extension
    (P : Polynomial (Polynomial ℂ)) (hP : P.Monic) {g u : ℂ → ℂ} {t : ℂ}
    (hg : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 t))
    (hroot : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (P.map (evalRingHom (g z))).eval (u z) = 0)
    (hu : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ u z) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ u =ᶠ[𝓝[≠] (0 : ℂ)] v ∧
      Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 (v 0)) ∧ (P.map (evalRingHom t)).eval (v 0) = 0 := by
  let c (i : Fin P.natDegree) (s : ℂ) := (P.coeff i).eval s
  have heval : monicFamilyEval c = fun p => (P.map (evalRingHom p.1)).eval p.2 :=
    monicFamilyEval_eq_polynomial_eval P hP
  have h := exists_analytic_root_extension c (fun i => (P.coeff i).continuous) hg (by rwa [heval]) hu
  rw [heval] at h
  exact h
theorem meromorphicAt_eval_comp_zero (p : Polynomial ℂ) {g : ℂ → ℂ}
    (hg : MeromorphicAt g 0) : MeromorphicAt (fun z => p.eval (g z)) 0 := by
  simp only [eval_eq_sum_range]
  apply MeromorphicAt.fun_sum
  intro i _
  exact (MeromorphicAt.const (p.coeff i) 0).mul (hg.pow i)
theorem meromorphicAt_of_specialized_polynomial_root
    (P : Polynomial (Polynomial ℂ)) (hP : P.Monic) {g u : ℂ → ℂ}
    (hg : MeromorphicAt g 0)
    (hroot : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (P.map (evalRingHom (g z))).eval (u z) = 0)
    (hu : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ u z) :
    MeromorphicAt u 0 := by
  apply meromorphicAt_zero_of_monic_equation u
    (fun z => P.map (evalRingHom (g z))) P.natDegree hu
  · exact hroot.mono fun z hz => ⟨hP.map _, hP.natDegree_map _, hz⟩
  · intro i
    simpa only [coeff_map, coe_evalRingHom] using meromorphicAt_eval_comp_zero (P.coeff i) hg
end DeterminantalSeven
end

section
namespace DeterminantalSeven.Ramification
open Filter Set Polynomial
open scoped Topology
private def discStarSet : Set ℂ := {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1}
private theorem discStarSet_open : IsOpen discStarSet :=
  isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
noncomputable def extendDiscStar (u : DiscStar → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ discStarSet then u ⟨z, hz⟩ else 0
private theorem extendDiscStar_apply (u : DiscStar → ℂ) (z : DiscStar) :
    extendDiscStar u (z : ℂ) = u z := by
  simp [extendDiscStar, dif_pos (show (z : ℂ) ∈ discStarSet from z.property)]
private theorem continuousOn_extendDiscStar (u : DiscStar → ℂ) (hu : Continuous u) :
    ContinuousOn (extendDiscStar u) discStarSet := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : discStarSet.domRestrict (extendDiscStar u) = u := by
    funext z
    exact extendDiscStar_apply u z
  exact he.symm ▸ hu
private theorem eventually_mem_discStarSet : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ discStarSet := by
  have hn : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), ‖z‖ < 1 :=
    continuous_norm.continuousAt.eventually (Iio_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with z hz hnz
  exact ⟨hz, hnz⟩
theorem meromorphic_power_chart_root {S : Set ℂ} (charts : SphereEndCharts S)
    (i : OnePoint S) (n : ℕ) (hn : 0 < n)
    (P A B : Polynomial (Polynomial ℂ)) (D : Polynomial ℂ) (hP : P.Monic)
    (hBezout : A * P + B * P.derivative = C D)
    (hS : ∀ t : ℂ, D.eval t = 0 → t ∈ S)
    (u : DiscStar → ℂ) (hu : Continuous u)
    (hroot : ∀ z : DiscStar,
      (P.map (evalRingHom (charts.parameter i n (z : ℂ)))).eval (u z) = 0) :
    ∃ v : ℂ → ℂ, MeromorphicAt v 0 ∧ (∀ z : DiscStar, v (z : ℂ) = u z) ∧
      (∀ z : DiscStar, DifferentiableAt ℂ v (z : ℂ)) := by
  let v := extendDiscStar u
  let g := charts.parameter i n
  have hvc : ContinuousOn v discStarSet := continuousOn_extendDiscStar u hu
  have hv (z : DiscStar) : DifferentiableAt ℂ v (z : ℂ) := by
    have hz : (z : ℂ) ∈ discStarSet := z.property
    have hzero : ∀ᶠ w in 𝓝 (z : ℂ), (P.map (evalRingHom (g w))).eval (v w) = 0 := by
      filter_upwards [discStarSet_open.mem_nhds hz] with w hw
      simpa only [g, v, extendDiscStar_apply u ⟨w, hw⟩] using hroot ⟨w, hw⟩
    exact differentiableAt_of_polynomial_root_lift P A B D hP hBezout
      (charts.parameter_differentiableAt i n z.property.1)
      (hvc.continuousAt (discStarSet_open.mem_nhds hz)) hzero
      (fun hzD => charts.parameter_not_mem i n hn z (hS _ hzD))
  have heq (z : DiscStar) : v (z : ℂ) = u z := extendDiscStar_apply u z
  have hzero : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (P.map (evalRingHom (g z))).eval (v z) = 0 := by
    filter_upwards [eventually_mem_discStarSet] with z hz
    simpa only [g, heq ⟨z, hz⟩] using hroot ⟨z, hz⟩
  have hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ v z :=
    eventually_mem_discStarSet.mono fun z hz => hv ⟨z, hz⟩
  exact ⟨v, meromorphicAt_of_specialized_polynomial_root P hP
    (charts.parameter_meromorphicAt i n) hzero hd, heq, hv⟩
end DeterminantalSeven.Ramification
end

section
open Filter Function Polynomial Set Topology
open scoped Topology OnePoint
namespace DeterminantalSeven.Ramification
variable (P : Polynomial (Polynomial ℂ)) (S : Set ℂ)
abbrev PolynomialRootCurve := {a : ℂ × ℂ // (P.map (evalRingHom a.1)).eval a.2 = 0}
def polynomialRootBase (a : PolynomialRootCurve P) : ℂ := a.1.1
abbrev RegularPolynomialCurve := polynomialRootBase P ⁻¹' Sᶜ
def regularPolynomialBase : (RegularPolynomialCurve P S) → (Sᶜ : Set ℂ) :=
  Sᶜ.restrictPreimage (polynomialRootBase P)
def regularPolynomialRoot (a : RegularPolynomialCurve P S) : ℂ := a.val.val.2
theorem regularPolynomialRoot_continuous : Continuous (regularPolynomialRoot P S) :=
  continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
theorem regularPolynomial_root (a : RegularPolynomialCurve P S) :
    (P.map (evalRingHom (regularPolynomialBase P S a).val)).eval (regularPolynomialRoot P S a) = 0 :=
  a.val.2
theorem regularPolynomialBase_finite (hP : P.Monic) (t : (Sᶜ : Set ℂ)) :
    (regularPolynomialBase P S ⁻¹' {t}).Finite := by
  let Q := P.map (evalRingHom (t : ℂ))
  have hQ : Q ≠ 0 := (hP.map _).ne_zero
  refine (𝒵                               hQ).of_injOn
    (f := regularPolynomialRoot P S) ?_ ?_
  · intro a ha
    have he : regularPolynomialBase P S a = t := ha
    change (P.map (evalRingHom (t : ℂ))).eval (regularPolynomialRoot P S a) = 0
    rw [← he]
    exact regularPolynomial_root P S a
  · intro a ha b hb hroot
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((show regularPolynomialBase P S a = t from ha).trans
        (show regularPolynomialBase P S b = t from hb).symm)
    · exact hroot
structure RootCoverCertificate where
  monic : P.Monic
  left : Polynomial (Polynomial ℂ)
  right : Polynomial (Polynomial ℂ)
  scalar : Polynomial ℂ
  bezout_eq : left * P + right * P.derivative = C scalar
  scalar_nonzero_on_regular : ∀ t : ℂ, scalar.eval t = 0 → t ∈ S
variable (cert : RootCoverCertificate P S)
include cert in
theorem RootCoverCertificate.covering : IsCoveringMap (regularPolynomialBase P S) := by
  have hp := polynomial_projection_isCoveringMapOn_of_bezout P cert.left cert.right cert.scalar
    cert.monic cert.bezout_eq
  have hs : (Sᶜ : Set ℂ) ⊆ {t : ℂ | cert.scalar.eval t ≠ 0} :=
    fun _ ht he => ht (cert.scalar_nonzero_on_regular _ he)
  exact (hp.mono hs).isCoveringMap_restrictPreimage
section CompletedCurve
variable (C : SphereEndCharts S) (hS : S.Finite) [Finite (OnePoint S)]
  (e : RegularPolynomialCurve P S)
abbrev CompletedPolynomialCurve := SphereCompletion C hS (regularPolynomialBase P S) (cert.covering) (regularPolynomialBase_finite P S cert.monic) e
theorem completedPolynomialCurve_endRoot (i : SphereChartEnd C (regularPolynomialBase P S) e) :
    ∃ v : ℂ → ℂ, MeromorphicAt v 0 ∧
      (∀ z : DiscStar, v (z : ℂ) = regularPolynomialRoot P S
        (sphereCompletion_endParam C hS (regularPolynomialBase P S) (cert.covering) (regularPolynomialBase_finite P S cert.monic) e i z).val) ∧
      (∀ z : DiscStar, DifferentiableAt ℂ v (z : ℂ)) := by
  let u := regularPolynomialRoot P S ∘ Subtype.val ∘ sphereCompletion_endParam C hS (regularPolynomialBase P S) (cert.covering) (regularPolynomialBase_finite P S cert.monic) e i
  have hu : Continuous u := (regularPolynomialRoot_continuous P S).comp
    (continuous_subtype_val.comp (sphereCompletion_endParam_continuous C hS (regularPolynomialBase P S) (cert.covering) (regularPolynomialBase_finite P S cert.monic) e i))
  refine meromorphic_power_chart_root C i.1 _ (sphereCompletion_endDegree_pos C hS (regularPolynomialBase P S) (cert.covering) (regularPolynomialBase_finite P S cert.monic) e i)
    P cert.left cert.right cert.scalar cert.monic cert.bezout_eq cert.scalar_nonzero_on_regular u hu ?_
  intro z
  rw [← sphereCompletion_parameter C hS (regularPolynomialBase P S) (cert.covering) (regularPolynomialBase_finite P S cert.monic) e i z]
  exact regularPolynomial_root P S (sphereCompletion_endParam C hS (regularPolynomialBase P S) (cert.covering) (regularPolynomialBase_finite P S cert.monic) e i z).val
theorem completedPolynomialCurve_regularChart (a : connectedComponent e) :
    ∃ (φ : OpenPartialHomeomorph ℂ (connectedComponent e))
      (ψ : OpenPartialHomeomorph ℂ (CompletedPolynomialCurve P S cert C hS e)),
      (0 : ℂ) ∈ φ.source ∧ φ 0 = a ∧ φ.source = ψ.source ∧
      ψ = sphereCompletion_regular C hS (regularPolynomialBase P S) (cert.covering) (regularPolynomialBase_finite P S cert.monic) e ∘ φ ∧
      (∀ z ∈ φ.source, ((regularPolynomialBase P S) (φ z).val : ℂ) = z + ((regularPolynomialBase P S) a.val : ℂ)) ∧
      (∀ z ∈ φ.source, DifferentiableAt ℂ (fun w => regularPolynomialRoot P S (φ w).val) z) := by
  have : LocallyConnectedSpace (Sᶜ : Set ℂ) := regularPlane_locallyConnected hS
  obtain ⟨φ, ψ, h₀, ha, hsource, heq, ht⟩ := exists_regular_coordinate_in_openEmbedding
    hS.isClosed.isOpen_compl (((regularPolynomialBase P S) ∘ Subtype.val) : (connectedComponent e) → (Sᶜ : Set ℂ))
    (covering_connectedComponent (cert.covering) (regularPolynomialBase_finite P S cert.monic) e) (sphereCompletion_regular C hS (regularPolynomialBase P S) (cert.covering) (regularPolynomialBase_finite P S cert.monic) e)
    (sphereCompletion_regular_openEmbedding C hS (regularPolynomialBase P S) (cert.covering) (regularPolynomialBase_finite P S cert.monic) e) a
  refine ⟨φ, ψ, h₀, ha, hsource, heq, ht, fun z hz => ?_⟩
  have hu := ((regularPolynomialRoot_continuous P S).comp continuous_subtype_val).continuousAt.comp
    (φ.continuousAt hz)
  have hevent : ∀ᶠ w in 𝓝 z,
      (P.map (evalRingHom (w + ((regularPolynomialBase P S) a.val : ℂ)))).eval (regularPolynomialRoot P S (φ w).val) = 0 := by
    filter_upwards [φ.open_source.mem_nhds hz] with w hw
    have htw : ((regularPolynomialBase P S) (φ w).val : ℂ) = w + ((regularPolynomialBase P S) a.val : ℂ) := ht w hw
    rw [← htw]
    exact regularPolynomial_root P S (φ w).val
  refine differentiableAt_of_polynomial_root_lift P cert.left cert.right cert.scalar cert.monic
    cert.bezout_eq (differentiableAt_id.add_const _) hu hevent ?_
  change cert.scalar.eval (z + ((regularPolynomialBase P S) a.val : ℂ)) ≠ 0
  have htz : ((regularPolynomialBase P S) (φ z).val : ℂ) = z + ((regularPolynomialBase P S) a.val : ℂ) := ht z hz
  rw [← htz]
  exact fun h => ((regularPolynomialBase P S) (φ z).val).2 (cert.scalar_nonzero_on_regular _ h)
end CompletedCurve
end DeterminantalSeven.Ramification
end

section
namespace DeterminantalFiniteCurve
open DeterminantalCurveFiber DeterminantalSeven DeterminantalSeven.Ramification Filter Set
open scoped OnePoint Topology
noncomputable section
variable {n : ℕ} {I : Ideal (Pol n)} (M : PlaneModel I) (S : Set ℂ)
namespace PlaneModel
def affinePoint (a : RegularPolynomialCurve M.equation S) : Fin n → ℂ :=
  fun j => (M.coordinate j).eval₂
    (𝒥                   (regularPolynomialBase M.equation S a).val)
    (regularPolynomialRoot M.equation S a) / M.denominator.eval (regularPolynomialBase M.equation S a).val
variable (hD : ∀ t : ℂ, M.denominator.eval t = 0 → t ∈ S)
include hD in
theorem affinePoint_spec (a : RegularPolynomialCurve M.equation S) :
    M.affinePoint S a ∈ 𝒠                   ℂ I ∧
      𝒜               (M.affinePoint S a) M.parameter = (regularPolynomialBase M.equation S a).val := by
  let t := (regularPolynomialBase M.equation S a).val
  let z := regularPolynomialRoot M.equation S a
  have ht : M.denominator.eval t ≠ 0 := fun h => (regularPolynomialBase M.equation S a).property (hD _ h)
  have hz : M.equation.eval₂ (𝒥                   t) z = 0 := by
    simpa only [𝓁               ] using regularPolynomial_root M.equation S a
  exact ⟨(M.root_isPoint t z ht hz).1, (M.root_isPoint t z ht hz).2.1⟩
include hD in
theorem exists_affinePoint_preimage {x : Fin n → ℂ} (hx : x ∈ 𝒠                   ℂ I)
    (ht : 𝒜               x M.parameter ∉ S) : ∃ a : RegularPolynomialCurve M.equation S,
      (regularPolynomialBase M.equation S a).val = 𝒜               x M.parameter ∧ M.affinePoint S a = x := by
  let t := 𝒜               x M.parameter
  let z := 𝒜               x M.primitive
  have hRoot : (M.equation.map (𝒥                   t)).eval z = 0 := by
    simpa only [𝓁               ] using M.point_isRoot x hx
  let a : RegularPolynomialCurve M.equation S := ⟨⟨(t, z), hRoot⟩, ht⟩
  refine ⟨a, rfl, funext fun j => ?_⟩
  exact (M.point_coordinate x hx (fun hz => ht (hD _ hz)) j).symm
section Charts
variable (cert : RootCoverCertificate M.equation S) (C : SphereEndCharts S) (hS : S.Finite)
  [Finite (OnePoint S)] (e : RegularPolynomialCurve M.equation S)
include hD in
theorem exists_ramified_affine_germ (i : (SphereChartEnd C (regularPolynomialBase M.equation S) e)) :
    ∃ v : Fin n → ℂ → ℂ,
      (∀ j, MeromorphicAt (v j) 0) ∧
      (∀ z : DiscStar, ∀ j, v j (z : ℂ) = M.affinePoint S ((sphereCompletion_endParam C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i z).val j) ∧
      ∀ z : DiscStar, ∀ j, DifferentiableAt ℂ (v j) (z : ℂ) := by
  obtain ⟨u, hu, huEq, huDiff⟩ := completedPolynomialCurve_endRoot M.equation S cert C hS e i
  let f := C.parameter i.1 ((sphereCompletion_endDegree C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i)
  let v (j : Fin n) (z : ℂ) :=
    (M.coordinate j).eval₂ (𝒥                   (f z)) (u z) / M.denominator.eval (f z)
  refine ⟨v, fun j => M.meromorphicAt_coordinate j (C.parameter_meromorphicAt _ _) hu, ?_, ?_⟩
  · intro z j
    have h := sphereCompletion_parameter C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e i z
    simp only [v, affinePoint, huEq z, f, h]
  · intro z j
    apply M.differentiableAt_coordinate j (C.parameter_differentiableAt _ _ z.property.1) (huDiff z)
    intro hz
    exact C.parameter_not_mem i.1 _ (sphereCompletion_endDegree_pos C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e i) z (hD _ hz)
theorem discStar_eventually_mem : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 ∧ ‖z‖ < 1 := by
  have h : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), ‖z‖ < 1 := continuous_norm.continuousAt.eventually
    (Iio_mem_nhds (by simp))
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  exact hn.and (h.filter_mono nhdsWithin_le_nhds)
include hD in
theorem exists_finite_affine_germ (i : (SphereChartEnd C (regularPolynomialBase M.equation S) e)) (t : S) (hit : i.1 = (t : OnePoint S)) :
    ∃ v : Fin n → ℂ → ℂ,
      (∀ j, AnalyticAt ℂ (v j) 0) ∧
      (∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ hz : z ≠ 0 ∧ ‖z‖ < 1,
        (fun j => v j z) = M.affinePoint S ((sphereCompletion_endParam C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i ⟨z, hz⟩).val) := by
  classical
  obtain ⟨w, _, hw, hd⟩ := M.exists_ramified_affine_germ S hD cert C hS e i
  let f := C.parameter i.1 ((sphereCompletion_endDegree C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i)
  have hft : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 t.val) := by
    simpa only [f, hit] using C.parameter_tendsto_finite t ((sphereCompletion_endDegree C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i)
      (sphereCompletion_endDegree_pos C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e i)
  have he (j : Fin n) : ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ w j =ᶠ[𝓝[≠] (0 : ℂ)] v := by
    obtain ⟨P, hP, hRoot, _⟩ := M.marker (𝓔           j)
    have hz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (P.map (𝒥                   (f z))).eval (w j z) = 0 := by
      filter_upwards [discStar_eventually_mem] with z hz
      let d : DiscStar := ⟨z, hz⟩
      let a := ((sphereCompletion_endParam C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i d).val
      have h := hRoot (M.affinePoint S a) (M.affinePoint_spec S hD a).1
      rw [(M.affinePoint_spec S hD a).2, sphereCompletion_parameter C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e i d, 𝓖                , ← hw d j] at h
      exact (𝓁                ..).trans h
    have hdiff : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (w j) z :=
      discStar_eventually_mem.mono fun z hz => hd ⟨z, hz⟩ j
    obtain ⟨v, hva, hve, _, _⟩ := exists_specialized_polynomial_root_extension P hP hft hz hdiff
    exact ⟨v, hva, hve⟩
  choose v hv heq using he
  refine ⟨v, hv, (𝒭.mpr                  heq).mono ?_⟩
  intro z hz hzs
  funext j
  exact (hz j).symm.trans (hw ⟨z, hzs⟩ j)
end Charts
end PlaneModel
end
end DeterminantalFiniteCurve
end

section
namespace DeterminantalFiniteCurve
open DeterminantalCurveFiber DeterminantalSpectralChart MvPolynomial
private noncomputable def distinctPolynomial : Pol 6 :=
  X 0 * X 1 * (X 1 - 1) *
    (∏ i : Fin 4, X (colIndex i) * (X (colIndex i) - 1) * (X (colIndex i) - X 1)) *
    (∏ i : Fin 4, ∏ j ∈ 𝒝.erase        i, (X (colIndex i) - X (colIndex j)))
private theorem eval_distinctPolynomial_ne_iff (x : Fin 6 → ℂ) :
    aeval x distinctPolynomial ≠ 0 ↔ Distinct x := by
  classical
  have hInj : (∀ i j : Fin 4, j ≠ i → x (colIndex i) ≠ x (colIndex j)) ↔
      𝒞               (letter x) := by
    constructor
    · intro h i j he
      by_contra hne
      exact h i j (fun e => hne e.symm) he
    · intro h i j hne
      exact h.ne (fun e => hne e.symm)
  simp only [distinctPolynomial, map_mul, map_sub, map_one, aeval_X, map_prod,
    mul_ne_zero_iff, sub_ne_zero, 𝒽                   , 𝒡           , true_implies, 𝓄            , and_true, hInj, Distinct, letter]
  constructor
  · rintro ⟨⟨⟨⟨h0,h1⟩,h2⟩,h4⟩,h3⟩
    exact ⟨h0,h1,h2,h3, fun i => ⟨(h4 i).1.1, (h4 i).1.2, (h4 i).2⟩⟩
  · rintro ⟨h0,h1,h2,h3,h4⟩
    exact ⟨⟨⟨⟨h0,h1⟩,h2⟩, fun i => ⟨⟨(h4 i).1, (h4 i).2.1⟩, (h4 i).2.2⟩⟩,h3⟩
theorem PlaneModel.exists_collision_parameters {I : Ideal (Pol 6)} (M : PlaneModel I)
    {x : Fin 6 → ℂ} (hxI : x ∈ zeroLocus ℂ I) (hx : Distinct x) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ y ∈ zeroLocus ℂ I,
      aeval y M.parameter ∉ S → Distinct y := by
  let S := {t : ℂ | ∃ y ∈ zeroLocus ℂ I, aeval y M.parameter = t ∧
    aeval y distinctPolynomial = 0}
  refine ⟨S, M.parameter_zeros_finite _ ⟨x, hxI, (eval_distinctPolynomial_ne_iff x).mpr hx⟩,
    ?_⟩
  intro y hy hp
  apply (eval_distinctPolynomial_ne_iff y).mp
  intro hz
  exact hp ⟨y, hy, rfl, hz⟩
end DeterminantalFiniteCurve
end

section
namespace DeterminantalFiniteCurve
open DeterminantalCurveFiber DeterminantalSpectralChart
open DeterminantalSeven DeterminantalSeven.Ramification
open Filter Function Set
open scoped Topology OnePoint
noncomputable section
variable {I : Ideal (Pol 6)} (M : PlaneModel I)
section Component
variable (S : Set ℂ)
variable (hD : ∀ t : ℂ, M.denominator.eval t = 0 → t ∈ S)
variable (cert : RootCoverCertificate M.equation S) (C : SphereEndCharts S) (hS : S.Finite)
variable [Finite (OnePoint S)] (e : RegularPolynomialCurve M.equation S)
private theorem affine_curve_closed : IsClosed (𝒠                   ℂ I) := by
  have he : 𝒠                   ℂ I = ⋂ v : I, {x | 𝒜               x v.1 = 0} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, Subtype.forall]
    rfl
  rw [he]
  exact isClosed_iInter fun v => isClosed_eq (𝓦                         v.1) continuous_const
private theorem end_finite (i : (SphereChartEnd C (regularPolynomialBase M.equation S) e)) : (sphereCompletion_projection C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) ((sphereCompletion_endPoint C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i) ≠ ∞ ↔ i.1 ≠ ∞ := by
  rw [sphereCompletion_projection_endPoint]
  cases h : i.1 using OnePoint.rec with
  | infty => simp only [OnePoint.map_infty, ne_self_iff_false]
  | coe t => simp [OnePoint.coe_ne_infty]
private theorem localEq_at_zero {f g : ℂ → ℂ} (h : f =ᶠ[𝓝[≠] (0 : ℂ)] g) (h₀ : f 0 = g 0) :
    f =ᶠ[𝓝 (0 : ℂ)] g := by
  rw [← nhdsNE_sup_pure (0 : ℂ)]
  exact eventually_sup.mpr ⟨h, h₀⟩
include hD in
private theorem componentSpectrum (hdistinct : ∀ y ∈ 𝒠                   ℂ I, 𝒜               y M.parameter ∉ S → Distinct y) :
    ∃ σ : (CompletedPolynomialCurve M.equation S cert C hS e) → Fin 6 → ℂ,
      (∀ a, σ ((sphereCompletion_regular C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) a) = M.affinePoint S a.val) ∧
      (∀ x, (sphereCompletion_projection C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) x ≠ ∞ → σ x ∈ 𝒠                   ℂ I) ∧
      ContinuousOn σ {x | (sphereCompletion_projection C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) x ≠ ∞} ∧
      (∀ x, (sphereCompletion_projection C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) x ≠ ∞ → ∃ E : OpenPartialHomeomorph ℂ (CompletedPolynomialCurve M.equation S cert C hS e), 0 ∈ E.source ∧ E 0 = x ∧
        ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, DifferentiableAt ℂ (fun w => σ (E w) i) z) ∧
      (∀ x, (sphereCompletion_projection C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) x = ∞ → ∃ E : OpenPartialHomeomorph ℂ (CompletedPolynomialCurve M.equation S cert C hS e), 0 ∈ E.source ∧ E 0 = x ∧
        (∀ i, MeromorphicAt (fun z => σ (E z) i) 0) ∧
        (∀ᶠ z in 𝓝[≠] (0 : ℂ), (sphereCompletion_projection C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) (E z) ≠ ∞ ∧ Distinct (σ (E z)))) := by
  classical
  have hv (i : (SphereChartEnd C (regularPolynomialBase M.equation S) e)) : ∃ v : Fin 6 → ℂ → ℂ,
      (∀ j, MeromorphicAt (v j) 0) ∧
      (∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ hz : z ≠ 0 ∧ ‖z‖ < 1,
        (fun j => v j z) = M.affinePoint S ((sphereCompletion_endParam C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i ⟨z, hz⟩).val) ∧
      (i.1 ≠ ∞ → ∀ j, AnalyticAt ℂ (v j) 0) := by
    by_cases hi : i.1 = ∞
    · obtain ⟨v, hmer, hv, _⟩ := M.exists_ramified_affine_germ S hD cert C hS e i
      exact ⟨v, hmer, Eventually.of_forall fun z hz => funext (hv ⟨z, hz⟩),
        fun hn => (hn hi).elim⟩
    · obtain ⟨t, ht⟩ := OnePoint.ne_infty_iff_exists.mp hi
      obtain ⟨v, hAn, hv⟩ := M.exists_finite_affine_germ S hD cert C hS e i t ht.symm
      exact ⟨v, fun j => (hAn j).meromorphicAt, hv, fun _ => hAn⟩
  choose v hvMer hvEq hvAn using hv
  let σ : (CompletedPolynomialCurve M.equation S cert C hS e) → Fin 6 → ℂ := Sum.elim (fun a => M.affinePoint S a.val) (fun i j => v i j 0)
  have hreg (a : connectedComponent e) : σ ((sphereCompletion_regular C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) a) = M.affinePoint S a.val := rfl
  have hend (i : (SphereChartEnd C (regularPolynomialBase M.equation S) e)) : σ ((sphereCompletion_endPoint C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i) = fun j => v i j 0 := rfl
  have hcenter (i : (SphereChartEnd C (regularPolynomialBase M.equation S) e)) : 0 ∈ ((sphereCompletion_endChart C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i).source := by
    rw [sphereCompletion_endChart_source]
    simp
  have hpunc (i : (SphereChartEnd C (regularPolynomialBase M.equation S) e)) (z : DiscStar) : σ ((sphereCompletion_endChart C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i (z : ℂ)) = M.affinePoint S ((sphereCompletion_endParam C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i z).val := by
    rw [sphereCompletion_endChart_punctured, hreg]
  have hpeq (i : (SphereChartEnd C (regularPolynomialBase M.equation S) e)) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), σ ((sphereCompletion_endChart C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i z) = fun j => v i j z := by
    filter_upwards [PlaneModel.discStar_eventually_mem, hvEq i] with z hz he
    exact (hpunc i ⟨z, hz⟩).trans (he hz).symm
  have hnear (i : (SphereChartEnd C (regularPolynomialBase M.equation S) e)) (j : Fin 6) : (fun z => σ ((sphereCompletion_endChart C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i z) j) =ᶠ[𝓝 (0 : ℂ)] v i j := by
    apply localEq_at_zero ((hpeq i).mono fun z h => congr_fun h j)
    rw [sphereCompletion_endChart_zero, hend]
  have hFcurve (x : (CompletedPolynomialCurve M.equation S cert C hS e)) (hx : (sphereCompletion_projection C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) x ≠ ∞) : σ x ∈ 𝒠                   ℂ I := by
    rcases sphereCompletion_cases C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e x with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · exact (hreg a).symm ▸ (M.affinePoint_spec S hD a.val).1
    · have hA := hvAn i ((end_finite M S cert C hS e i).mp hx)
      have hlim : Tendsto (fun z => fun j => v i j z) (𝓝[≠] (0 : ℂ)) (𝓝 (σ ((sphereCompletion_endPoint C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i))) := by
        rw [tendsto_pi_nhds]
        intro j
        exact (hA j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply (affine_curve_closed (I := I)).mem_of_tendsto hlim
      filter_upwards [PlaneModel.discStar_eventually_mem, hvEq i] with z hz he
      exact (he hz).symm ▸ (M.affinePoint_spec S hD ((sphereCompletion_endParam C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i ⟨z, hz⟩).val).1
  have hFchart (x : (CompletedPolynomialCurve M.equation S cert C hS e)) (hx : (sphereCompletion_projection C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) x ≠ ∞) :
      ∃ E : OpenPartialHomeomorph ℂ (CompletedPolynomialCurve M.equation S cert C hS e), 0 ∈ E.source ∧ E 0 = x ∧
        ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, DifferentiableAt ℂ (fun w => σ (E w) i) z := by
    rcases sphereCompletion_cases C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e x with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨φ, ψ, h0, ha, hcommon, hψ, hpar, hroot⟩ :=
        completedPolynomialCurve_regularChart M.equation S cert C hS e a
      refine ⟨ψ, hcommon ▸ h0, ?_, ?_⟩
      · rw [hψ, comp_apply, ha]
      · filter_upwards [φ.open_source.mem_nhds h0] with z hz
        intro j
        let f := fun w : ℂ => w + ((regularPolynomialBase M.equation S) a.val : ℂ)
        let g := fun w : ℂ => regularPolynomialRoot M.equation S (φ w).val
        have hDo : M.denominator.eval (f z) ≠ 0 := by
          rw [show f z = ((regularPolynomialBase M.equation S) (φ z).val : ℂ) from (hpar z hz).symm]
          exact fun h => ((regularPolynomialBase M.equation S) (φ z).val).property (hD _ h)
        have hdiff := M.differentiableAt_coordinate j (differentiableAt_id.add_const ((regularPolynomialBase M.equation S) a.val : ℂ))
          (hroot z hz) hDo
        apply hdiff.congr_of_eventuallyEq
        filter_upwards [φ.open_source.mem_nhds hz] with w hw
        rw [hψ, comp_apply, hreg]
        simp only [PlaneModel.affinePoint, hpar w hw, id_eq]
    · have hA := hvAn i ((end_finite M S cert C hS e i).mp hx)
      refine ⟨(sphereCompletion_endChart C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i, hcenter i, sphereCompletion_endChart_zero .., ?_⟩
      have ha : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j, AnalyticAt ℂ (v i j) z :=
        𝒭.mpr                  fun j => (hA j).eventually_analyticAt
      have hq : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j,
          (fun w => σ ((sphereCompletion_endChart C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i w) j) =ᶠ[𝓝 z] v i j :=
        𝒭.mpr                  fun j => (hnear i j).eventually_nhds
      exact (ha.and hq).mono fun z hz j => (hz.1 j).differentiableAt.congr_of_eventuallyEq (hz.2 j)
  have hFcont : ContinuousOn σ {x | (sphereCompletion_projection C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) x ≠ ∞} := by
    intro x hx
    obtain ⟨E, h0, hEq, hdiff⟩ := hFchart x hx
    have hcont : ContinuousAt (σ ∘ E) (0 : ℂ) := continuousAt_pi.mpr fun j =>
      (hdiff.self_of_nhds j).continuousAt
    apply ContinuousAt.continuousWithinAt
    rw [← hEq, E.continuousAt_iff_continuousAt_comp_right (E.map_source h0), E.left_inv h0]
    exact hcont
  refine ⟨σ, hreg, hFcurve, hFcont, hFchart, ?_⟩
  intro x hx
  rcases sphereCompletion_cases C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e x with ⟨a, rfl⟩ | ⟨i, rfl⟩
  · exact (OnePoint.coe_ne_infty _ ((sphereCompletion_projection_regular ..).symm.trans hx)).elim
  · refine ⟨(sphereCompletion_endChart C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i, hcenter i, sphereCompletion_endChart_zero ..,
      fun j => (hvMer i j).congr ((hpeq i).mono fun z h => (congr_fun h j).symm), ?_⟩
    filter_upwards [PlaneModel.discStar_eventually_mem] with z hz
    let d : DiscStar := ⟨z, hz⟩
    have heq : (sphereCompletion_endChart C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i z = (sphereCompletion_regular C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) ((sphereCompletion_endParam C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i d) :=
      sphereCompletion_endChart_punctured C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e i d
    rw [heq, hreg, sphereCompletion_projection_regular]
    have ha := M.affinePoint_spec S hD ((sphereCompletion_endParam C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i d).val
    exact ⟨OnePoint.coe_ne_infty _, hdistinct _ ha.1 (ha.2.symm ▸ ((regularPolynomialBase M.equation S) ((sphereCompletion_endParam C hS (regularPolynomialBase M.equation S) (cert.covering) (regularPolynomialBase_finite M.equation S cert.monic) e) i d).val).property)⟩
end Component
include M in
theorem PlaneModel.exists_compactCurveSpectra {x : Fin 6 → ℂ}
    (hxI : x ∈ 𝒠                   ℂ I) (hx : Distinct x) :
    Nonempty (CompactCurveSpectra I x) := by
  classical
  obtain ⟨F, hF, hFdistinct⟩ := M.exists_collision_parameters hxI hx
  let D := M.denominator * M.derivativeDenominator
  let B : Set ℂ := F ∪ {t : ℂ | D.IsRoot t}
  have hB : B.Finite := hF.union (𝒵                              
    (mul_ne_zero M.denominator_ne M.derivativeDenominator_ne))
  have hden : ∀ t : ℂ, M.denominator.eval t = 0 → t ∈ B := by
    intro t ht
    right
    change D.eval t = 0
    simp [D, ht]
  have hdisc : ∀ t : ℂ, M.derivativeDenominator.eval t = 0 → t ∈ B := by
    intro t ht
    right
    change D.eval t = 0
    simp [D, ht]
  let C := sphereEndCharts B hB
  let cert : RootCoverCertificate M.equation B :=
    ⟨M.monic, M.bezoutLeft, M.bezoutRight, M.derivativeDenominator, M.bezout, hdisc⟩
  let E := RegularPolynomialCurve M.equation B
  let q := regularPolynomialBase M.equation B
  have hq := cert.covering
  have hqfin := regularPolynomialBase_finite M.equation B M.monic
  let : Finite (OnePoint B) := finite_sphere_end_index hB
  let : PathConnectedSpace (Bᶜ : Set ℂ) := regularPlane_pathConnected hB
  let : LocallyConnectedSpace (Bᶜ : Set ℂ) := regularPlane_locallyConnected hB
  obtain ⟨y, hyI, _, hyB⟩ := M.exists_point_avoiding_parameters_near hxI isOpen_univ (mem_univ _) B hB
  obtain ⟨a, haBase, _⟩ := M.exists_affinePoint_preimage B hden hyI hyB
  let J := q ⁻¹' {q a}
  let : Finite J := hqfin (q a)
  let X (i : J) := CompletedPolynomialCurve M.equation B cert C hB i.val
  let : ∀ i, TopologicalSpace (X i) := fun _ => inferInstance
  let : ∀ i, CompactSpace (X i) := fun i => sphereCompletion_compact C hB q hq hqfin i.val
  let b (i : J) : X i → OnePoint ℂ := sphereCompletion_projection C hB q hq hqfin i.val
  have hb (i : J) : Continuous (b i) := sphereCompletion_projection_continuous C hB q hq hqfin i.val
  have hregdist : ∀ z ∈ 𝒠                   ℂ I, 𝒜               z M.parameter ∉ B → Distinct z :=
    fun z hz ht => hFdistinct z hz (fun ht' => ht (Or.inl ht'))
  choose σ hσreg hσcurve hσcont hσFinite hσInfinite using
    (fun i : J => componentSpectrum M B hden cert C hB i.val hregdist)
  have hcov : ∀ z ∈ 𝒠                   ℂ I, 𝒜               z M.parameter ∉ B →
      ∃ (i : J) (w : X i), b i w = (𝒜               z M.parameter : ℂ) ∧ σ i w = z := by
    intro z hz hbz
    obtain ⟨r, hrb, hrs⟩ := M.exists_affinePoint_preimage B hden hz hbz
    obtain ⟨i, hi⟩ := covering_connectedComponent_surjective hq hqfin r (q a)
    let j : J := ⟨i.val, hi⟩
    have hr : r ∈ connectedComponent j.val := by
      have he : connectedComponent i.val = connectedComponent r := (connectedComponent_eq i.property).symm
      exact Eq.mpr (congrArg (fun Z : Set E => r ∈ Z) he) mem_connectedComponent
    let w := sphereCompletion_regular C hB q hq hqfin j.val ⟨r, hr⟩
    exact ⟨j, w, congrArg OnePoint.some hrb, (hσreg j ⟨r, hr⟩).trans hrs⟩
  obtain ⟨i, z, hzb, hzs⟩ := M.exists_marked_compact_lift hxI B hB X b hb σ hσcont hcov
  have hBfinite (t : (Bᶜ : Set ℂ)) : ∃ r : connectedComponent i.val, q r.val = t :=
    covering_connectedComponent_surjective hq hqfin i.val t
  have hpreg (r : connectedComponent i.val) : b i (sphereCompletion_regular C hB q hq hqfin i.val r) =
      (q r.val : ℂ) := rfl
  have hinfty : ∃ z : X i, b i z = ∞ := by
    have hcl : IsClosed (range (b i)) := (isCompact_range (hb i)).isClosed
    have hMem : ∀ᶠ t : ℂ in coclosedCompact ℂ, (t : OnePoint ℂ) ∈ range (b i) := by
      filter_upwards [hB.isCompact.compl_mem_coclosedCompact_of_isClosed hB.isClosed] with t ht
      obtain ⟨r, hr⟩ := hBfinite ⟨t, ht⟩
      refine ⟨sphereCompletion_regular C hB q hq hqfin i.val r, ?_⟩
      rw [hpreg, hr]
    exact hcl.mem_of_tendsto OnePoint.tendsto_coe_infty hMem
  have hdist : ∃ z : X i, b i z ≠ ∞ ∧ σ i z ≠ x := by
    have hF' := hB.union (finite_singleton (𝒜               x M.parameter))
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset hF'.toFinset
    have hto : t ∉ B ∪ {𝒜               x M.parameter} := by simpa using ht
    have htB : t ∉ B := fun h => hto (Or.inl h)
    have htx : t ≠ 𝒜               x M.parameter := fun h => hto (Or.inr h)
    obtain ⟨r, hr⟩ := hBfinite ⟨t, htB⟩
    let v := sphereCompletion_regular C hB q hq hqfin i.val r
    refine ⟨v, OnePoint.coe_ne_infty _, ?_⟩
    intro he
    have hparam := (M.affinePoint_spec B hden r.val).2
    rw [← hσreg i r, he] at hparam
    exact htx ((hparam.trans (congrArg Subtype.val hr)).symm)
  refine ⟨{
    X := X i
    topology := inferInstance
    compact := inferInstance
    connected := sphereCompletion_connected C hB q hq hqfin i.val
    base := b i
    base_continuous := hb i
    spectrum := σ i
    marked := z
    marked_finite := fun hbz => OnePoint.coe_ne_infty _ (hzb.symm.trans hbz)
    marked_spectrum := hzs
    exists_infty := hinfty
    exists_distinct_finite_spectrum := hdist
    finite_curve := hσcurve i
    finite_continuous := hσcont i
    finite_chart := hσFinite i
    infinite_chart := hσInfinite i
  }⟩
end
end DeterminantalFiniteCurve
end

section
namespace DeterminantalSeven
theorem seven_contact_deformation :
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2.H2 :=
  h2_of_plane_compactification (fun _ M _ hxI hx => M.exists_compactCurveSpectra hxI hx)
end DeterminantalSeven
end

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2.H2 :=
  DeterminantalSeven.seven_contact_deformation
