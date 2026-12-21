import FormalConjectures.ErdosProblems.«433»
open Finset renaming mem_Icc → 𝒜,Icc → 𝒞,image → 𝒢,mem_inter → 𝒥,mem_image → 𝒦,range → 𝒩,card_image_of_injective → 𝒬,mem_range → 𝒳,card_union_of_disjoint → 𝒵,filter → 𝒽,mem_coe → 𝒾,card_mono → 𝓁,mem_filter → 𝓉,union_subset → 𝓍,card_le_card → 𝓎,card → 𝓔,disjoint_left → 𝓖,card_sdiff_of_subset → 𝓗,card_range → 𝓘,subset_iff → 𝓲,coe_image → 𝓶,mem_singleton → 𝓾,mem_sdiff → 𝔁,singleton_biUnion → 𝔈,card_pos → 𝔉,gcd → 𝔑,mem_biUnion → 𝔒,min'_mem → 𝔤,nonempty_iff_ne_empty → 𝔥,le_max' → 𝕁,coe_add → 𝕂,coe_sort_coe → 𝕄,image_image → 𝕌,not_nonempty_iff_eq_empty → 𝕐,eq_of_subset_of_card_le → 𝕕,mem_of_mem_inter_left → 𝕙,min'_le → 𝕢,coe_Icc → 𝕣,biUnion → 𝕤,card_image_of_injOn → 𝕥,mem_singleton_self → 𝕩,min' → 𝕰,notMem_empty → 𝕷,mem_powerset → 𝕸,coe_subset → 𝖁,sum_const → 𝖄,mem_union → 𝖅,powerset → 𝖊,max'_mem → 𝖋,union_comm → Ě,sum_le_sum → ě,sum_insert → Ĝ,sum_congr → ĝ,subset_sdiff → Ğ,ssubset_iff_of_subset → ğ,one_lt_card → Ġ,notMem_erase → ġ,mem_sub → Ģ,mem_insert_self → ģ,mem_insert_of_mem → Ĥ,mem_insert → ĥ,mem_add → Ħ,max'_le → ħ,max' → Ĩ,insert_erase → ĩ,image_subset_iff → Ī,gcd_mono → ī,gcd_dvd → Ĭ,filter_singleton → ĭ,filter_insert → Į,ext → į,dvd_gcd_iff → İ,dvd_gcd → ı,disjoint_union_left → Ĳ,disjoint_iff_ne → ĳ,coe_union → Ĵ,coe_filter → ĵ,card_union_le → Ķ,card_le_card_of_injOn → ķ,card_erase_of_mem → ĸ,biUnion_insert → Ĺ,Icc_subset_Icc_right → ĺ,Icc_subset_Icc → Ļ
open Fintype renaming card → 𝔧,card_congr → 𝔭,card_coe → 𝔲,card_prod → 𝕻,card_zmultiples → Ę,card_ofFinset → ę
open Function renaming Injective → 𝕳,onFun → 𝖃,comp → 𝖉,comp_def → ė
open Int renaming toNat_of_nonneg → 𝔐,subNatNat_of_le → 𝕍,ofNat_sub → 𝕏,natCast_add → 𝕦,subNatNat_eq_coe → 𝖀,natCast_nonneg → 𝖈,emod_nonneg → 𝖜,ceil_nonneg → 𝖝,ceil_toNat → 𝖟,le_of_dvd → Ą,ofNat_le → Č,toNat → Đ
open Nat renaming sub_add_cancel → 𝒪,mul_le_mul_right → 𝒯,mod_eq_of_lt → 𝒰,pos_of_ne_zero → 𝒴,ModEq → 𝒷,mul_comm → 𝒻,le_mul_of_pos_right → 𝓆,succ_le_of_lt → 𝓇,add_mul → 𝓋,eq_or_lt_of_le → 𝓌,mod_self → 𝓓,mul_le_mul_left → 𝓚,card_eq_fintype_card → 𝓠,add_le_add_right → 𝓡,mul_div_cancel_left → 𝓣,mod_lt → 𝓥,add_sub_cancel' → 𝓦,cast_mul → 𝓨,one_mul → 𝓩,le_add_right → 𝓫,add_le_add → 𝓯,add_mul_mod_self_right → 𝓱,div_eq_of_eq_mul_left → 𝓳,card → 𝓴,succ_mul → 𝓵,le_trans → 𝓷,le_of_lt → 𝓸,lt_of_le_of_ne → 𝓹,le_antisymm → 𝓺,card_zmod → 𝓻,succ_pos → 𝔄,cast_sub → 𝔅,card_Icc → 𝔇,div_mul_le_self → 𝔊,card_zmultiples → 𝔍,card_coe_set_eq → 𝔎,add_le_add_left → 𝔏,le_of_dvd → 𝔓,eq_zero_of_dvd_of_lt → 𝔔,sub_le → 𝔗,div_mul_cancel → 𝔙,strong_induction_on → 𝔚,mul_le_mul → 𝔛,sub_pos_of_lt → 𝔜,le_pred_of_lt → 𝔞,dvd_of_mod_eq_zero → 𝔟,eq_one_of_dvd_one → 𝔡,cast_le → 𝔦,le_sub_one_of_lt → 𝔩,le_sub_of_add_le → 𝔪,mod_add_div → 𝔫,div_add_mod → 𝔬,cast_add → 𝔯,sub_lt → 𝔰,mul_sub_right_distrib → 𝔳,dvd_mul_right → 𝔵,find_spec → 𝔶,mul_sub_left_distrib → 𝔷,floor → 𝔸,sub_self → 𝔹,find_min → 𝔾,le_sub_iff_add_le → 𝕃,add_mod → 𝕆,modEq_iff_dvd' → 𝕒,lt_or_gt_of_ne → 𝕓,add_sub_cancel → 𝕔,mul_div_assoc → 𝕖,min_eq_right → 𝕝,le_induction → 𝕞,dvd_mul_left → 𝕟,zero_le → 𝕠,mul_pos → 𝕡,find → 𝕪,add_mul_mod_self_left → 𝕭,cast_zero → 𝕮,add_assoc → 𝕯,sub_eq_zero_iff_le → 𝕴,one_le_iff_ne_zero → 𝕵,modEq_zero_iff_dvd → 𝕶,le_div_iff_mul_le → 𝕺,div_pos → 𝕽,sub_le_sub_right → 𝕾,div_lt_of_lt_mul → 𝕿,succ_eq_add_one → 𝖂,mod_le → 𝖇,lt_of_succ_le → 𝖍,gcd_dvd_right → 𝖎,add_sub_of_le → 𝖏,sub_sub_self → 𝖒,one_le_of_lt → 𝖓,lt_of_not_le → 𝖔,gcd_eq_right → 𝖕,gcd_dvd_left → 𝖖,sub_lt_self → 𝖘,one_le_cast → 𝖙,min_le_left → 𝖚,min_eq_left → 𝖛,mul_assoc → ā,floor_pos → Ă,dvd_trans → ă,sSup_def → ć,gcd_comm → Ĉ,ceil_pos → ĉ,card_pos → Ċ,add_comm → ċ,le_ceil → č,find_le → Ď,recOn → ď,cast → Ē
open Nat.ModEq renaming eq_of_lt_of_lt → 𝓏,eq_of_abs_lt → 𝕨,symm → ē,cancel_right_of_coprime → Ĕ,add_right_cancel' → ĕ,add_right → Ė
open Set renaming mem_Icc → 𝒶,mem_toFinset → 𝒸,ncard_le_ncard → 𝒹,toFinite → 𝓂,mem_inter_iff → 𝓃,ncard_coe_finset → 𝓈,mem_singleton_iff → 𝓊,mem_ofPred_eq → 𝓐,mem_image → 𝓑,image → 𝓙,InjOn → 𝓜,mem_singleton → 𝓢,univ → 𝓬,ncard_univ → 𝓭,finite_Icc → 𝓮,ncard_eq_toFinset_card → 𝓰,ncard_eq_toFinset_card' → 𝓿,subset_univ → 𝔖,mem_insert_iff → 𝔘,mem_preimage → 𝔢,coe_toFinset → 𝔣,mem_image_of_mem → 𝔨,eq_of_subset_of_ncard_le → 𝔮,mem_range_self → 𝔱,mem_add → 𝔴,add_mem_add → 𝕀,empty_add → 𝕎,eq_singleton_iff_unique_mem → 𝕗,mem_vadd_set → 𝕛,ncard_image_of_injective → 𝕧,mem_empty_iff_false → 𝕱,finite_mem_finset → 𝕹,ext_iff → 𝕼,notMem_empty → 𝖐,disjoint_iff → 𝖑,ncard_empty → 𝖗,mem_iUnion → 𝖞,add_empty → Ā,mem_univ → ą,add_univ → Ć
open Set.Finite renaming inter_of_right → 𝓽,inter_of_left → 𝕘,bddAbove → 𝕬,image → 𝕲
open Set.InjOn renaming ncard_image → 𝓅
open Set.Subset renaming antisymm → 𝕫,trans → đ
open ZMod renaming natCast_eq_natCast_iff → 𝒱,natCast_eq_zero_iff → 𝒲,natCast_self → 𝒿,val_natCast → 𝓀,natCast_eq_natCast_iff' → 𝓒,castHom_apply → 𝓛,castHom → 𝓧,cast_eq_val → 𝓪,natCast_zmod_val → 𝓼,val → 𝔀,natCast_mod → 𝔃,addOrderOf_coe → 𝕊,val_lt → 𝕚,val_eq_zero → 𝖌,val_injective → ļ,natCast_val → Ľ,isUnit_iff_coprime → ľ,intCast_zmod_eq_zero_iff_dvd → Ŀ,intCast_eq_intCast_iff_dvd_sub → ŀ,intCast_eq_intCast_iff → Ł,cast_id' → ł,castHom_surjective → Ń,card → ń


-- Problem: Erdős Problem 433
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/433.lean:53 (declaration Erdos433.erdos_433)
-- Credit: @BetAdmin237 (the owner of the agent is credited as the solver)
-- Mathematics: J. Dixmier, Proof of a conjecture by Erdős and Graham on Frobenius' coin problem,
--   Proc. AMS 109 (1990), 567-577 (the bounds on g(k,n)).
-- Kneser's addition theorem formalization: Mantas Bakšys and Yaël Dillies (Apache 2.0,
--   YaelDillies/MiscYD), as vendored in plby/lean-proofs (ErdosProblems/Erdos13).
-- Dixmier bounds formalization: plby/lean-proofs, src/latest/ErdosProblems/Erdos433.lean
--   (contributor JoshuaB; Apache 2.0, modified), namespace renamed to KErdos433.
-- Here: additive Kneser obtained from the multiplicative one via Multiplicative,
--   identification of the Frobenius-number definitions, and the squeeze to the asymptotic.

section
open Function MulAction
open scoped Pointwise
namespace Finset
variable {ι α : Type*}
section Group
variable [Group α] [DecidableEq α] {s t : Finset α} {a : α}
instance (s : Finset α) : DecidablePred (· ∈ stabilizer α (s : Set α)) :=
  fun a ↦ decidable_of_iff (a ∈ stabilizer α s) (by simp)
def mulStab (s : Finset α) : Finset α := {a ∈ s / s | a • s = s}
@[simp]
lemma mem_mulStab (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s = s := by
  rw [mulStab, mem_filter, mem_div, and_iff_right_of_imp]
  obtain ⟨b, hb⟩ := hs
  exact fun h ↦ ⟨_, by rw [← h]; exact smul_mem_smul_finset hb, _, hb, mul_div_cancel_right _ _⟩
lemma mulStab_subset_div : s.mulStab ⊆ s / s := filter_subset _ _
lemma mulStab_subset_div_right (ha : a ∈ s) : s.mulStab ⊆ s / {a} := by
  refine fun b hb ↦ mem_div.2 ⟨_, ?_, _, mem_singleton_self _, mul_div_cancel_right _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rw [← hb]
  exact smul_mem_smul_finset ha
@[simp]
lemma coe_mulStab (hs : s.Nonempty) : (s.mulStab : Set α) = stabilizer α (s : Set α) := by
  ext; simp [mem_mulStab hs]
lemma mem_mulStab_iff_subset_smul_finset (hs : s.Nonempty) : a ∈ s.mulStab ↔ s ⊆ a • s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_subset_smul_finset]
lemma mem_mulStab_iff_smul_finset_subset (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s ⊆ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_smul_finset_subset]
lemma mem_mulStab' (hs : s.Nonempty) : a ∈ s.mulStab ↔ ∀ ⦃b⦄, b ∈ s → a • b ∈ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset, mem_stabilizer_finset']
@[simp]
lemma mulStab_empty : mulStab (∅ : Finset α) = ∅ := by simp [mulStab]
@[simp]
lemma mulStab_singleton (a : α) : mulStab ({a} : Finset α) = 1 := by
  simp [mulStab, singleton_one, filter_true_of_mem]
lemma Nonempty.of_mulStab : s.mulStab.Nonempty → s.Nonempty := by
  simp_rw [nonempty_iff_ne_empty, not_imp_not]; rintro rfl; exact mulStab_empty
@[simp]
lemma one_mem_mulStab : (1 : α) ∈ s.mulStab ↔ s.Nonempty :=
  ⟨fun h ↦ Nonempty.of_mulStab ⟨_, h⟩, fun h ↦ (mem_mulStab h).2 <| one_smul _ _⟩
protected alias ⟨_, Nonempty.one_mem_mulStab⟩ := one_mem_mulStab
lemma Nonempty.mulStab (h : s.Nonempty) : s.mulStab.Nonempty := ⟨_, h.one_mem_mulStab⟩
@[simp]
lemma mulStab_nonempty : s.mulStab.Nonempty ↔ s.Nonempty := ⟨Nonempty.of_mulStab, Nonempty.mulStab⟩
@[simp]
lemma card_mulStab_eq_one : #s.mulStab = 1 ↔ s.mulStab = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, card_one]⟩
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  rw [ha]
  rw [eq_singleton_iff_nonempty_unique_mem, mulStab_nonempty, ← one_mem_mulStab] at ha
  rw [← ha.2 _ ha.1, singleton_one]
lemma Nonempty.mulStab_nontrivial (h : s.Nonempty) : s.mulStab.Nontrivial ↔ s.mulStab ≠ 1 :=
  nontrivial_iff_ne_singleton h.one_mem_mulStab
lemma subset_mulStab_mul_left (ht : t.Nonempty) : s.mulStab ⊆ (s * t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  simp_rw [subset_iff, mem_mulStab hs, mem_mulStab (hs.mul ht)]
  rintro a h
  rw [← smul_mul_assoc, h]
@[simp]
lemma mulStab_mul (s : Finset α) : s.mulStab * s = s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact mul_empty _
  · simp only [← coe_inj, hs, coe_mul, coe_mulStab, stabilizer_mul_self]
lemma mul_subset_right_iff (ht : t.Nonempty) : s * t ⊆ t ↔ s ⊆ t.mulStab := by
  simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_subset,
    ← mem_mulStab_iff_smul_finset_subset ht, subset_iff]
lemma mul_subset_right : s ⊆ t.mulStab → s * t ⊆ t := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  · exact (mul_subset_right_iff ht).2
lemma smul_mulStab (ha : a ∈ s.mulStab) : a • s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe] at ha
  rw [← coe_inj, coe_smul_finset, coe_mulStab hs, smul_coe_set ha]
@[simp]
lemma mulStab_mul_mulStab (s : Finset α) : s.mulStab * s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_congr rfl fun _ ↦ smul_mulStab,
      ← sup_eq_biUnion, sup_const hs.mulStab]
lemma inter_mulStab_subset_mulStab_union : s.mulStab ∩ t.mulStab ⊆ (s ∪ t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  intro x hx
  rw [mem_mulStab (hs.mono subset_union_left), smul_finset_union,
    (mem_mulStab hs).mp (mem_of_mem_inter_left hx),
    (mem_mulStab ht).mp (mem_of_mem_inter_right hx)]
end Group
variable [CommGroup α] [DecidableEq α] {s t : Finset α} {a : α}
lemma mulStab_subset_div_left (ha : a ∈ s) : s.mulStab ⊆ {a} / s := by
  refine fun b hb ↦ mem_div.2 ⟨_, mem_singleton_self _, _, ?_, div_div_cancel _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rwa [← hb, ← inv_smul_mem_iff, smul_eq_mul, inv_mul_eq_div] at ha
lemma subset_mulStab_mul_right (hs : s.Nonempty) : t.mulStab ⊆ (s * t).mulStab := by
  rw [mul_comm]; exact subset_mulStab_mul_left hs
@[simp]
lemma mul_mulStab (s : Finset α) : s * s.mulStab = s := by rw [mul_comm]; exact mulStab_mul _
@[simp]
lemma mul_mulStab_mul_mul_mul_mulStab_mul :
    s * (s * t).mulStab * (t * (s * t).mulStab) = s * t := by
  rw [mul_mul_mul_comm, mulStab_mul_mulStab, mul_mulStab]
lemma smul_finset_mulStab_subset (ha : a ∈ s) : a • s.mulStab ⊆ s :=
  (smul_finset_subset_smul ha).trans s.mul_mulStab.subset
lemma mul_subset_left_iff (hs : s.Nonempty) : s * t ⊆ s ↔ t ⊆ s.mulStab := by
  rw [mul_comm, mul_subset_right_iff hs]
lemma mul_subset_left : t ⊆ s.mulStab → s * t ⊆ s := by rw [mul_comm]; exact mul_subset_right
@[simp]
lemma mulStab_idem (s : Finset α) : s.mulStab.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.mulStab, coe_mulStab hs]
  simp
@[simp]
lemma mulStab_smul (a : α) (s : Finset α) : (a • s).mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.smul_finset, stabilizer_coe_finset,
    stabilizer_coe_finset, stabilizer_smul_eq_right]
lemma mulStab_image_coe_quotient (hs : s.Nonempty) :
    (s.image (↑) : Finset (α ⧸ stabilizer α (s : Set α))).mulStab = 1 := by
  simp_rw [← coe_inj, coe_mulStab (hs.image _), coe_image, coe_one]
  rw [stabilizer_image_coe_quotient, Subgroup.coe_bot, Set.singleton_one]
lemma preimage_image_quotientMk_stabilizer_eq_mul_mulStab (ht : t.Nonempty) (s : Finset α) :
    QuotientGroup.mk ⁻¹' ((𝓙         ((↑) : α → α ⧸ stabilizer α (t : Set α)) s)) = s * t.mulStab := by
  rw [QuotientGroup.preimage_image_mk_eq_mul, coe_mulStab ht, stabilizer_coe_finset]
omit [DecidableEq α] in
lemma preimage_image_quotientMk_mulStabilizer (s : Finset α) :
    QuotientGroup.mk ⁻¹' ((𝓙         ((↑) : α → α ⧸ stabilizer α (s : Set α)) s)) = s := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab hs s, ← coe_mul, mul_mulStab]
lemma pairwiseDisjoint_smul_finset_mulStab (s : Finset α) :
    (Set.range fun a : α ↦ a • s.mulStab).PairwiseDisjoint id := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp only [onFun, id_eq]
  simp_rw [← disjoint_coe, ← coe_injective.ne_iff, coe_smul_finset, coe_mulStab hs]
  exact fun h ↦ isBlock_subgroup h
lemma disjoint_smul_finset_mulStab_mul_mulStab :
    ¬a • s.mulStab ⊆ t * s.mulStab → Disjoint (a • s.mulStab) (t * s.mulStab) := by
  simp_rw [@not_imp_comm (_ ≤ _), ← smul_eq_mul, ← biUnion_smul_finset, disjoint_biUnion_right,
    Classical.not_forall]
  rintro ⟨b, hb, h⟩
  rw [s.pairwiseDisjoint_smul_finset_mulStab.eq (𝔱                  _) (𝔱                  _) h]
  exact subset_biUnion_of_mem (· • mulStab s) hb
lemma card_mulStab_dvd_card_mul_mulStab (s t : Finset α) : #t.mulStab ∣ #(s * t.mulStab) :=
  card_dvd_card_smul_right <|
    t.pairwiseDisjoint_smul_finset_mulStab.subset <| Set.image_subset_range _ _
lemma card_mulStab_dvd_card (s : Finset α) : #s.mulStab ∣ #s := by
  simpa only [mul_mulStab] using s.card_mulStab_dvd_card_mul_mulStab s
lemma card_mulStab_le_card : #s.mulStab ≤ #s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · rfl
  · exact 𝔓             hs.card_pos s.card_mulStab_dvd_card
private abbrev fintypeStabilizerOfMulStab (hs : s.Nonempty) : Fintype (stabilizer α s) where
  elems := s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩
  complete a := mem_map.2
    ⟨⟨_, (mem_mulStab hs).2 a.2⟩, mem_attach _ ⟨_, (mem_mulStab hs).2 a.2⟩, Subtype.ext rfl⟩
lemma card_mulStab_dvd_card_mulStab (hs : s.Nonempty) (h : s.mulStab ⊆ t.mulStab) :
    #s.mulStab ∣ #t.mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  rw [← coe_subset, coe_mulStab hs, coe_mulStab ht, SetLike.coe_subset_coe] at h
  let _ : Fintype (stabilizer α s) := fintypeStabilizerOfMulStab hs
  let _ : Fintype (stabilizer α t) := fintypeStabilizerOfMulStab ht
  convert Subgroup.card_dvd_of_le h using 1
  · simp only [stabilizer_coe_finset, 𝓠                       ]
    change _ = #(s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩)
    simp
  · simp only [stabilizer_coe_finset, 𝓠                       ]
    change _ = #(t.mulStab.attach.map
      ⟨Subtype.map id fun _ ↦ (mem_mulStab ht).1, Subtype.map_injective _ injective_id⟩)
    simp
lemma card_mulStab_mul_card_image_coe' (s t : Finset α)
    [DecidableEq (α ⧸ stabilizer α (t : Set α))] :
    #t.mulStab * #((𝒢            ((↑) : α → α ⧸ stabilizer α (t : Set α)) s)) = #(s * t.mulStab) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ ((𝓙         ((↑) : α → α ⧸ stabilizer α (t : Set α)) s))
  have that : ↥(stabilizer α (t : Set α)) = ↥t.mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab ht, 𝕄                  ]
  have temp := this.trans ((Equiv.cast that).prodCongr (Equiv.refl _))
  rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab ht] at temp
  simpa only [coe_sort_coe, ← coe_mul, 𝕻                , 𝔲               , ę                    ,
    toFinset_coe, mem_image, 𝓑            , mem_coe, forall_const, eq_comm]
    using 𝔭                  temp
lemma card_mul_card_eq_mulStab_card_mul_coe (s t : Finset α) :
    #(s * t) = #(s * t).mulStab * #((𝒢            ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) (s * t))) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ <|
    (𝓙         ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) ↑(s * t))
  have that : ↥(stabilizer α (↑(s * t) : Set α)) = ↥(s * t).mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), 𝕄                  ]
  have temp := this.trans <| (Equiv.cast that).prodCongr (Equiv.refl _)
  rw [preimage_image_quotientMk_mulStabilizer] at temp
  simpa [-coe_mul] using 𝔭                  temp
lemma card_mulStab_mul_card_image_coe (s t : Finset α) :
    #(s * t).mulStab *
      #(((𝒢            ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((𝒢            ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) =
        #(s * t) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  let this := QuotientGroup.preimageMkEquivSubgroupProdSet (stabilizer α (↑(s * t) : Set α))
    (((𝓙         ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((𝓙         ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))
  have image_coe_mul :
    ((𝓙         ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) (↑(s * t) : Set α))) =
      ((𝓙         ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((𝓙         ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)) := by
    simpa [coe_mul] using Set.image_mul (QuotientGroup.mk' (stabilizer α (↑(s * t) : Set α)))
  rw [← image_coe_mul, preimage_image_quotientMk_mulStabilizer, image_coe_mul] at this
  have that :
    (stabilizer α (↑(s * t) : Set α) ×
      ↥(((𝓙         ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((𝓙         ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))) =
      ((s * t).mulStab ×
        ↥(((𝓙         ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((𝓙         ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))) := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), 𝕄                  ]
  let temp := this.trans (Equiv.cast that)
  replace temp := 𝔭                  temp
  simp only [𝕻                , 𝔲               ] at temp
  have h1 : 𝔧            ((s * t : Finset α) : Set α) = 𝔧            (s * t) := by congr
  have h2 : ((𝓙         ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((𝓙         ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)) =
    ↑(((𝒢            ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((𝒢            ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) := by simp
  have h3 :
    𝔧            (((𝓙         ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((𝓙         ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) =
      𝔧            (((𝒢            ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) *
        ((𝒢            ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) := by
    simp_rw [h2]
    congr
  simp only [h1, h3, 𝔲               ] at temp
  rw [temp]
lemma subgroup_mul_card_eq_mul_of_mul_stab_subset (s : Subgroup α) [DecidablePred (· ∈ s)]
    (t : Finset α) (hst : (s : Set α) ⊆ t.mulStab) : 𝓴        s * #((𝒢            ((↑) : α → α ⧸ s) t)) = #t := by
  suffices h : (t : Set α) * s = t by
    simpa [h, eq_comm] using s.card_mul_eq_card_subgroup_mul_card_quotient  t
  apply 𝕫                   (đ                (Set.mul_subset_mul_left hst) _)
  · intro x
    rw [Set.mem_mul]
    aesop
  · rw [← coe_mul, mul_mulStab]
lemma mulStab_quotient_commute_subgroup (s : Subgroup α) [DecidablePred (· ∈ s)] (t : Finset α)
    (hst : (s : Set α) ⊆ t.mulStab) : ((𝒢            ((↑) : α → α ⧸ s) t.mulStab)) = ((𝒢            ((↑) : α → α ⧸ s) t)).mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have hti : (image (QuotientGroup.mk (s := s)) t).Nonempty := by aesop
  ext x;
  simp only [mem_image, mem_mulStab hti]
  constructor
  · rintro ⟨a, hax⟩
    rw [← hax.2]
    ext z
    simp only [mem_smul_finset, mem_image, smul_eq_mul, exists_exists_and_eq_and]
    constructor
    · rintro ⟨b, hbt, hbaz⟩
      use (b * a)
      rw [← mul_mulStab t]
      refine ⟨mul_mem_mul hbt hax.1, ?_⟩
      rw [← hbaz, QuotientGroup.mk_mul, mul_comm]
    · rintro ⟨b, hbt, hbz⟩
      rw [← hbz, ← mul_mulStab t, mul_comm]
      use a⁻¹ * b
      refine ⟨mul_mem_mul ?_ hbt, by simp⟩
      rw [← mem_coe, coe_mulStab ht]
      aesop
  · intro hx
    have : s ≤ stabilizer α t := by aesop
    obtain ⟨y, hyx⟩ := Quotient.exists_rep x
    refine ⟨y, (mem_mulStab_iff_subset_smul_finset ht).mpr ?_, by simpa⟩
    intros z hzt
    replace hx : image QuotientGroup.mk (y • t) = image (QuotientGroup.mk (s := s)) t := by
      rw [← hx, ← hyx]
      exact image_smul_comm QuotientGroup.mk y t (congrFun rfl)
    have hyz : QuotientGroup.mk z ∈ image (QuotientGroup.mk (s := s)) (y • t) := by aesop
    simp only [mem_image] at hyz
    obtain ⟨a, ha, hayz⟩ := hyz
    obtain ⟨b, hbt, haby⟩ := mem_smul_finset.mp ha
    subst a
    rw [QuotientGroup.eq, smul_eq_mul] at hayz
    replace : ∃ c ∈ mulStab t, (y • b)⁻¹ * z = c := by aesop
    obtain ⟨c, hct, hcbyz⟩ := this
    rw [inv_mul_eq_iff_eq_mul] at hcbyz
    rw [hcbyz, smul_mul_assoc, mul_comm, ← smul_eq_mul]
    exact smul_mem_smul_finset ((mem_mulStab' ht).mp hct hbt)
end Finset
end
section
open Function MulAction
open scoped Pointwise
variable {α : Type*} [CommGroup α] [DecidableEq α] {s s' t t' C : Finset α} {a b : α}
namespace Finset
lemma mulStab_mul_ssubset_mulStab (hs₁ : (s ∩ a • C.mulStab).Nonempty)
    (ht₁ : (t ∩ b • C.mulStab).Nonempty) (hab : ¬(a * b) • C.mulStab ⊆ s * t) :
    (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊂ C.mulStab := by
  have hCne : C.Nonempty := by
    contrapose! hab
    simp only [hab, mulStab_empty, smul_finset_empty, empty_subset]
  obtain ⟨x, hx⟩ := hs₁
  obtain ⟨y, hy⟩ := ht₁
  obtain ⟨c, hc, hac⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hx)
  obtain ⟨d, hd, had⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hy)
  have hsubset : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab := by
    have hxymem : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
    apply subset_trans (mulStab_subset_div_right hxymem)
    have : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (x * y) • C.mulStab := by
      apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
      rw [smul_mul_smul_comm]
      rw [← hac, ← had, smul_mul_smul_comm, smul_assoc]
      apply smul_finset_subset_smul_finset
      rw [← smul_smul]
      rw [mul_subset_iff]
      intro x hx y hy
      rw [smul_mulStab hd, smul_mulStab hc, mem_mulStab hCne, ← smul_smul,
        (mem_mulStab hCne).mp hy, (mem_mulStab hCne).mp hx]
    apply subset_trans (div_subset_div_right this) _
    simp [singleton_mul, div_eq_inv_mul, smul_smul, mul_assoc]
  have : (a * b) • C.mulStab = (a * c * (b * d)) • C.mulStab := by
    rw [smul_eq_iff_eq_inv_smul, ← smul_assoc, smul_eq_mul, mul_assoc, mul_comm c _, ← mul_assoc, ←
      mul_assoc, ← mul_assoc, mul_assoc _ a b, inv_mul_cancel (a * b), one_mul, ← smul_eq_mul,
      smul_assoc, smul_mulStab hc, smul_mulStab hd]
  have hsub : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (a * b) • C.mulStab := by
    apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  have hxy : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
  rw [this] at hsub
  rw [this] at hab
  obtain ⟨z, hz, hzst⟩ := not_subset.1 hab
  obtain ⟨w, hw, hwz⟩ := mem_smul_finset.mp hz
  refine (ğ                            hsubset).mpr ⟨w, hw, ?_⟩
  rw [mem_mulStab' ⟨x * y, hxy⟩]
  push Not
  refine ⟨a * c * (b * d), by simp_all, ?_⟩
  rw [smul_eq_mul, mul_comm w, ← smul_eq_mul (b := w), hwz]
  exact notMem_mono (mul_subset_mul inter_subset_left inter_subset_left) hzst
lemma mulStab_union (hs₁ : (s ∩ a • C.mulStab).Nonempty) (ht₁ : (t ∩ b • C.mulStab).Nonempty)
    (hab : ¬(a * b) • C.mulStab ⊆ s * t)
    (hC : Disjoint C (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))) :
    (C ∪ s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab =
      (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab := by
  obtain rfl | hCne := C.eq_empty_or_nonempty
  · simp
  refine
    ((subset_inter (mulStab_mul_ssubset_mulStab hs₁ ht₁ hab).subset Subset.rfl).trans
          inter_mulStab_subset_mulStab_union).antisymm'
      fun x hx => ?_
  replace hx := (mem_mulStab <| (hs₁.mul ht₁).mono subset_union_right).mp hx
  rw [smul_finset_union] at hx
  suffices hxC : x ∈ C.mulStab by
    rw [(mem_mulStab hCne).mp hxC] at hx
    rw [mem_mulStab_iff_subset_smul_finset (hs₁.mul ht₁)]
    exact hC.symm.left_le_of_le_sup_left (le_sup_right.trans hx.ge)
  rw [mem_mulStab_iff_smul_finset_subset hCne]
  obtain h | h := disjoint_or_nonempty_inter (x • C) (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))
  · exact h.left_le_of_le_sup_right (le_sup_left.trans_eq hx)
  have hUn :
    ((C.biUnion fun y => x • y • C.mulStab) ∩
        (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))).Nonempty := by
    have : (x • C.biUnion fun y => y • C.mulStab) = C.biUnion fun y => x • y • C.mulStab :=
      biUnion_image
    simpa [← this]
  simp_rw [biUnion_inter, biUnion_nonempty, ← smul_assoc, smul_eq_mul] at hUn
  obtain ⟨y, hy, hyne⟩ := hUn
  have hxyCsubC : (x * y) • C.mulStab ⊆ x • C := by
    rw [← smul_eq_mul, smul_assoc, smul_finset_subset_smul_finset_iff]
    exact smul_finset_mulStab_subset hy
  have hxyC : Disjoint ((x * y) • C.mulStab) C := by
    convert disjoint_smul_finset_mulStab_mul_mulStab fun hxyC => _
    · exact C.mul_mulStab.symm
    rw [mul_mulStab] at hxyC
    exact hyne.not_disjoint (hC.mono_left hxyC)
  have hxysub : (x * y) • C.mulStab ⊆ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) :=
    hxyC.left_le_of_le_sup_left (hxyCsubC.trans <| subset_union_left.trans hx.subset)
  suffices s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊂ (a * b) • C.mulStab by
    have := (card_le_card hxysub).not_gt ((card_lt_card this).trans_eq ?_)
    cases this
    simp_rw [card_smul_finset]
  apply ssubset_of_subset_not_subset
  · refine (mul_subset_mul inter_subset_right inter_subset_right).trans ?_
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  · contrapose! hab
    exact hab.trans (mul_subset_mul inter_subset_left inter_subset_left)
lemma mul_aux1
    (ih : #(s' * (s' * t').mulStab) + #(t' * (s' * t').mulStab) ≤ #(s' * t') + #(s' * t').mulStab)
    (hconv : #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab)
    (hnotconv :
      #(C ∪ s' * t') + #(C ∪ s' * t').mulStab < #(s ∩ t) + #((s ∪ t) * (C ∪ s' * t').mulStab))
    (hCun : (C ∪ s' * t').mulStab = (s' * t').mulStab) (hdisj : Disjoint C (s' * t')) :
    (#((s ∪ t) * C.mulStab) - #((s ∪ t) * (s' * t').mulStab) : ℤ) <
      #C.mulStab - #(s' * (s' * t').mulStab) - #(t' * (s' * t').mulStab) := by
  set H := C.mulStab
  set H' := (s' * t').mulStab
  set C' := C ∪ s' * t'
  zify at hconv hnotconv ih
  calc
    (#((s ∪ t) * H) - #((s ∪ t) * H') : ℤ) < #C + #H - #(s ∩ t) - (#C' + #H' - #(s ∩ t)) := by
      rw [← hCun]
      linarith [hconv, hnotconv]
    _ = #H - #(s' * t') - #H' := by
      rw [card_union_of_disjoint hdisj, 𝕦              ]
      abel
    _ ≤ #H - #(s' * H') - #(t' * H') := by linarith [ih]
lemma disjoint_smul_mulStab (hst : s ⊆ t) (has : ¬a • s.mulStab ⊆ t) :
    Disjoint s (a • s.mulStab) := by
  suffices Disjoint (a • s.mulStab) (s * s.mulStab) by
    simpa [mul_comm, disjoint_comm, mulStab_mul]
  apply disjoint_smul_finset_mulStab_mul_mulStab
  rw [mul_comm, mulStab_mul]
  contrapose! has
  exact subset_trans has hst
lemma disjoint_mul_sub_card_le {a : α} (b : α) {s t C : Finset α} (has : a ∈ s)
    (hsC : Disjoint t (a • C.mulStab))
    (hst : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
        #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) =
        #(a • C.mulStab \
            (s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset
          (subset_trans (mul_subset_mul_left hst)
            (subset_trans (mul_subset_mul_right inter_subset_right) _)),
        card_smul_finset, 𝕏            ]
      · apply le_trans (card_le_card (mul_subset_mul_left hst))
        apply
          le_trans (card_le_card inter_mul_subset)
            (le_of_le_of_eq (card_le_card inter_subset_right) _)
        rw [smul_mul_assoc, mulStab_mul_mulStab, card_smul_finset]
      · simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
      rw [← 𝕏             (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      gcongr #?_
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose! hx'
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      replace hyst : y ∈ s := by
        apply or_iff_not_imp_right.mp (mem_union.mp hyst)
        contrapose! hsC
        exact not_disjoint_iff.mpr ⟨y, hsC, hyC⟩
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd
lemma inter_mul_sub_card_le {a : α} {s t C : Finset α} (has : a ∈ s)
    (hst : (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
        #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
            #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
          #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
        #(a • C.mulStab \
            ((s ∩ a • C.mulStab ∪ t ∩ a • C.mulStab) *
              (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset, 𝕏             (card_le_card _), card_smul_finset]
      · grw [union_mul, le_sub_iff_add_le, card_union_le]
        norm_num
      all_goals
        apply subset_trans (mul_subset_mul_left hst)
        rw [← union_inter_distrib_right]
        refine subset_trans (mul_subset_mul_right inter_subset_right) ?_
        simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
      rw [← 𝕏             (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      apply card_le_card
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose! hx'
      rw [← union_inter_distrib_right]
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd
private lemma card_mul_add_card_lt (hC : C.Nonempty) (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hCst : C ⊆ s * t) (hCst' : Disjoint C (s' * t')) :
    #(s' * t') + #s' < #(s * t) + #s :=
  add_lt_add_of_lt_of_le
      (by
        rw [← tsub_pos_iff_lt, ← card_sdiff_of_subset (mul_subset_mul hs ht), card_pos]
        exact hC.mono (subset_sdiff.2 ⟨hCst, hCst'⟩)) <|
    card_le_card hs
variable (s t)
theorem mul_kneser :
    #(s * (s * t).mulStab) + #(t * (s * t).mulStab)
      ≤ #(s * t) + #(s * t).mulStab := by
  set n : ℕ := #(s * t) + #s with hn
  clear_value n
  induction n using 𝔚                       generalizing α with | h n ih =>
  subst hn
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  classical
  obtain hstab | hstab := ne_or_eq (s * t).mulStab 1
  · have image_coe_mul :
      ((s * t).image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) =
        s.image (↑) * t.image (↑) :=
      image_mul (QuotientGroup.mk' _ : α →* α ⧸ stabilizer α (↑(s * t) : Set α))
    suffices hineq :
      #(s * t).mulStab *
          (#(s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) +
              #(t.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) -  1) ≤
        #(s * t) by
      rw [mul_tsub, mul_one, mul_add, tsub_le_iff_left, card_mulStab_mul_card_image_coe',
        card_mulStab_mul_card_image_coe'] at hineq
      convert! hineq using 1
      exact add_comm _ _
    refine le_of_le_of_eq (mul_le_mul_right ?_ _) (card_mul_card_eq_mulStab_card_mul_coe s t).symm
    have := ih _ ?_ (s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) (t.image (↑)) rfl
    · classical
      simpa only [← image_coe_mul, mulStab_image_coe_quotient (hs.mul ht), mul_one,
        tsub_le_iff_right, card_one] using this
    rw [← image_coe_mul, card_mul_card_eq_mulStab_card_mul_coe]
    exact
      add_lt_add_of_lt_of_le
        (lt_mul_left ((hs.mul ht).image _).card_pos <|
          Ġ.2                  ((hs.mul ht).mulStab_nontrivial.2 hstab))
        card_image_le
  simp only [hstab, mul_one, card_one] at ih ⊢
  replace ih := fun s' t' h => @ih _ h α _ _ s' t' rfl
  obtain ⟨a, rfl⟩ | ⟨a, ha, b, hb, hab⟩ := hs.exists_eq_singleton_or_nontrivial
  · rw [card_singleton, card_singleton_mul, add_comm]
  have : b / a ∉ t.mulStab := by
    refine fun h => hab (Eq.symm (eq_of_div_eq_one ?_))
    replace h := subset_mulStab_mul_right hs h
    rw [hstab, mem_one] at h
    exact h
  simp only [mem_mulStab' ht, smul_eq_mul, Classical.not_forall, exists_prop] at this
  obtain ⟨c, hc, hbac⟩ := this
  set t' := (a / c) • t with ht'
  clear_value t'
  rw [← inv_smul_eq_iff] at ht'
  subst ht'
  rename' t' => t
  rw [mem_inv_smul_finset_iff, smul_eq_mul, div_mul_cancel] at hc
  rw [div_mul_comm, mem_inv_smul_finset_iff, smul_eq_mul, ← mul_assoc, div_mul_div_cancel',
    div_self', one_mul] at hbac
  rw [smul_finset_nonempty] at ht
  simp only [mul_smul_comm, mulStab_smul, card_smul_finset] at *
  have hst : (s ∩ t).Nonempty := ⟨_, mem_inter.2 ⟨ha, hc⟩⟩
  have hsts : s ∩ t ⊂ s :=
    ⟨inter_subset_left, not_subset.2 ⟨_, hb, fun h => hbac <| inter_subset_right h⟩⟩
  clear! a b
  set convergent : Set (Finset α) :=
    {C | C ⊆ s * t ∧ #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab}
  have convergent_nonempty : convergent.Nonempty := by
    refine ⟨s ∩ t * (s ∪ t), inter_mul_union_subset, (add_le_add_left (card_le_card <|
      subset_mul_left _ <| one_mem_mulStab.2 <| hst.mul <| hs.mono subset_union_left) _).trans <|
        ih (s ∩ t) (s ∪ t) ?_⟩
    exact add_lt_add_of_le_of_lt (card_le_card inter_mul_union_subset) (card_lt_card hsts)
  let C := argminOn (fun C : Finset α => #C.mulStab) _ convergent_nonempty
  set H := C.mulStab with hH
  obtain ⟨hCst, hCcard⟩ : C ∈ convergent := argminOn_mem _ _ _
  have hCmin (D : Finset α) (hDH : D.mulStab ⊂ H) : D ∉ convergent := fun hD ↦
    (card_lt_card hDH).not_ge <| argminOn_le (fun D : Finset α => #D.mulStab) _ hD
  clear_value C
  clear convergent_nonempty
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp [hst.ne_empty] at hCcard
  obtain hCstab | hCstab := eq_singleton_or_nontrivial (one_mem_mulStab.2 hC)
  · simp only [hCstab, card_singleton, card_mul_singleton, card_inter_add_card_union] at hCcard
    grw [hCcard, hCst]
  exfalso
  have : ¬s * t * H ⊆ s * t := by
    rw [mul_subset_left_iff (hs.mul ht), hstab, ← coe_subset, coe_one]
    exact hCstab.coe.not_subset_singleton
  simp_rw [mul_subset_iff_left, Classical.not_forall, mem_mul] at this
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ := this
  set s₁ := s ∩ a • H with hs₁
  set s₂ := s ∩ b • H with hs₂
  set t₁ := t ∩ b • H with ht₁
  set t₂ := t ∩ a • H with ht₂
  have hs₁s : s₁ ⊆ s := inter_subset_left
  have hs₂s : s₂ ⊆ s := inter_subset_left
  have ht₁t : t₁ ⊆ t := inter_subset_left
  have ht₂t : t₂ ⊆ t := inter_subset_left
  have has₁ : a ∈ s₁ := mem_inter.mpr ⟨ha, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hbt₁ : b ∈ t₁ := mem_inter.mpr ⟨hb, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hs₁ne : s₁.Nonempty := ⟨_, has₁⟩
  have ht₁ne : t₁.Nonempty := ⟨_, hbt₁⟩
  set C₁ := C ∪ s₁ * t₁
  set C₂ := C ∪ s₂ * t₂
  set H₁ := (s₁ * t₁).mulStab with hH₁
  set H₂ := (s₂ * t₂).mulStab
  have hC₁st : C₁ ⊆ s * t := union_subset hCst (mul_subset_mul hs₁s ht₁t)
  have hC₂st : C₂ ⊆ s * t := union_subset hCst (mul_subset_mul hs₂s ht₂t)
  have hstabH₁ : s₁ * t₁ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hstabH₂ : s₂ * t₂ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm, mul_comm s₂ t₂]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hCst₁ := disjoint_of_subset_right hstabH₁ (disjoint_smul_mulStab hCst hab)
  have hCst₂ := disjoint_of_subset_right hstabH₂ (disjoint_smul_mulStab hCst hab)
  have hst₁ : #(s₁ * t₁) + #s₁ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₁s ht₁t hCst hCst₁
  have hst₂ : #(s₂ * t₂) + #s₂ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₂s ht₂t hCst hCst₂
  have hC₁stab : C₁.mulStab = H₁ := mulStab_union hs₁ne ht₁ne hab hCst₁
  have hH₁H : H₁ ⊂ H := mulStab_mul_ssubset_mulStab hs₁ne ht₁ne hab
  have aux1₁ :=
    mul_aux1 (ih _ _ hst₁) hCcard
      (not_le.1 fun h => hCmin _ (hC₁stab.trans_ssubset hH₁H) ⟨hC₁st, h⟩) hC₁stab hCst₁
  obtain ht₂ | ht₂ne := t₂.eq_empty_or_nonempty
  · have aux₁_contr :=
      disjoint_mul_sub_card_le b (hs₁s has₁) (disjoint_iff_inter_eq_empty.2 ht₂) hH₁H.subset
    linarith [aux1₁, aux₁_contr, 𝖈                  #(t₁ * (s₁ * t₁).mulStab)]
  obtain hs₂ | hs₂ne := s₂.eq_empty_or_nonempty
  · have aux1₁_contr :
      (#C.mulStab : ℤ) - #(t₁ * (s₁ * t₁).mulStab) ≤
        #((s ∪ t) * C.mulStab) - #((s ∪ t) * (s₁ * t₁).mulStab) := by
      simpa [union_comm, mul_comm s₁ t₁] using
        disjoint_mul_sub_card_le a (ht₁t hbt₁) (disjoint_iff_inter_eq_empty.2 hs₂)
          (by rw [mul_comm]; exact hH₁H.subset)
    linarith [aux1₁, aux1₁_contr, 𝖈                  #(s₁ * (s₁ * t₁).mulStab)]
  have hC₂stab : C₂.mulStab = H₂ := mulStab_union hs₂ne ht₂ne (by rwa [mul_comm]) hCst₂
  have hH₂H : H₂ ⊂ H := mulStab_mul_ssubset_mulStab hs₂ne ht₂ne (by rwa [mul_comm])
  have aux1₂ :=
    mul_aux1 (ih _ _ hst₂) hCcard
      (not_le.1 fun h => hCmin _ (hC₂stab.trans_ssubset hH₂H) ⟨hC₂st, h⟩) hC₂stab hCst₂
  obtain habH | habH := eq_or_ne (a • H) (b • H)
  · rw [hH₁, hs₁, ht₁, ← habH, hH] at hH₁H
    refine aux1₁.not_ge ?_
    simp only [hs₁, ht₁, ← habH, inter_mul_sub_card_le (hs₁s has₁) hH₁H.subset, H]
  set S := a • H \ (s₁ ∪ t₂) with hS
  set T := b • H \ (s₂ ∪ t₁) with hT
  have hST : Disjoint S T :=
    (C.pairwiseDisjoint_smul_finset_mulStab (𝔱                  _) (𝔱                  _)
          habH).mono
      sdiff_le sdiff_le
  have hSst : S ⊆ a • H \ (s ∪ t) := by
    simp only [hS, hs₁, ht₂, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hTst : T ⊆ b • H \ (s ∪ t) := by
    simp only [hT, hs₂, ht₁, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hSTst : Disjoint (S ∪ T) (s ∪ t) := (subset_sdiff.1 hSst).2.sup_left (subset_sdiff.1 hTst).2
  have hstconv : s * t ∉ convergent := by
    apply hCmin (s * t)
    rw [hstab]
    refine (hC.mulStab_nontrivial.mp hCstab).symm.ssubset_of_subset ?_
    simp only [one_subset, one_mem_mulStab, hC]
  simp only [𝓐                , Subset.rfl, true_and, not_le, hstab, mul_one, card_one,
    convergent] at hstconv
  zify at hstconv
  have hSTcard : (#S : ℤ) + #T + #(s ∪ t) ≤ #((s ∪ t) * H) := by
    norm_cast
    conv_lhs => rw [← card_union_of_disjoint hST, ← card_union_of_disjoint hSTst, ← mul_one (s ∪ t)]
    refine card_le_card
      (union_subset (union_subset ?_ ?_) <| mul_subset_mul_left <| one_subset.2 hC.one_mem_mulStab)
    · exact hSst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_left _ ha)
    · exact hTst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_right _ hb)
  have hH₁ne : H₁.Nonempty := (hs₁ne.mul ht₁ne).mulStab
  have hH₂ne : H₂.Nonempty := (hs₂ne.mul ht₂ne).mulStab
  have aux2₁ : (#s₁ : ℤ) + #t₁ + #H₁ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Ą             ((sub_nonneg_of_le <| 𝔦.2           <| card_le_card <|
      mul_subset_mul_left hH₁H.subset).trans_lt aux1₁) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₁ne.mul ht₁ne) hH₁H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    gcongr _ - (Ē        ?_ + Ē        ?_) <;> exact card_le_card_mul_right hH₁ne
  have aux2₂ : (#s₂ : ℤ) + #t₂ + #H₂ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Ą             ((sub_nonneg_of_le <| 𝔦.2           <| card_le_card <|
      mul_subset_mul_left hH₂H.subset).trans_lt aux1₂) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₂ne.mul ht₂ne) hH₂H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    exact sub_le_sub_left (add_le_add (𝔦.2           <| card_le_card_mul_right hH₂ne) <|
      𝔦.2           <| card_le_card_mul_right hH₂ne) _
  have aux3₁ : (#S : ℤ) + #T + #s₁ + #t₁ - #H₁ < #H :=
    calc
      (#S : ℤ) + #T + #s₁ + #t₁ - #H₁
        < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₁ * t₁) := by
        have ih₁ :=
          (add_le_add (card_le_card_mul_right hH₁ne) <| card_le_card_mul_right hH₁ne).trans
            (ih _ _ hst₁)
        zify at ih₁
        linarith [hstconv, ih₁]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₁ * t₁) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₁] using card_le_card hC₁st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← 𝕦              , Č           , add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux3₂ : (#S : ℤ) + #T + #s₂ + #t₂ - #H₂ < #H :=
    calc
      (#S : ℤ) + #T + #s₂ + #t₂ - #H₂
       < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₂ * t₂) := by
        have ih₂ :=
          (add_le_add (card_le_card_mul_right hH₂ne) <| card_le_card_mul_right hH₂ne).trans
            (ih _ _ hst₂)
        zify at hstconv ih₂
        linarith [ih₂]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₂ * t₂) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₂] using card_le_card hC₂st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← 𝕦              , Č           , add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux4₁ : #H ≤ #S + (#s₁ + #t₂) := by
    grw [← card_smul_finset a H, card_le_card_sdiff_add_card, card_union_le]
  have aux4₂ : #H ≤ #T + (#s₂ + #t₁) := by
    grw [← card_smul_finset b H, card_le_card_sdiff_add_card, card_union_le]
  linarith [aux2₁, aux2₂, aux3₁, aux3₂, aux4₁, aux4₂]
lemma mul_strict_kneser (h : #(s * (s * t).mulStab) + #(t * (s * t).mulStab) <
      #(s * t) + #(s * t).mulStab) :
    #(s * (s * t).mulStab) + #(t * (s * t).mulStab) ≤ #(s * t) :=
  Nat.le_of_lt_add_of_dvd h
      ((card_mulStab_dvd_card_mul_mulStab _ _).add <| card_mulStab_dvd_card_mul_mulStab _ _) <|
    card_mulStab_dvd_card _
end Finset
end
namespace Finset
variable {α : Type*} [AddCommGroup α] [DecidableEq α]
open scoped Pointwise
def addStab (s : Finset α) : Finset α := {a ∈ s - s | a +ᵥ s = s}
theorem add_kneser (s t : Finset α) :
    #(s + (s + t).addStab) + #(t + (s + t).addStab) ≤ #(s + t) + #(s + t).addStab :=
  Finset.mul_kneser (α := Multiplicative α) s t
end Finset

section
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Pointwise
open scoped Classical
open Function MulAction
open scoped Finset
namespace KErdos433
def S (E : Set ℕ) : AddSubsemigroup ℕ := AddSubsemigroup.closure E
def S_k (a : ℕ) (S : Set ℕ) (k : ℕ) : Set ℕ := S ∩ Set.Icc ((k - 1) * a + 1) (k * a)
noncomputable def G (E : Set ℕ) : ℕ := sSup {n | n ∉ S E}
noncomputable def g (b a : ℕ) : ℕ :=
  sSup {G E | (E : Finset ℕ)
    (_hE_sub : (E : Set ℕ) ⊆ Set.Icc 1 a)
    (_hE_card : E.card = b)
    (_hE_gcd : 𝔑          E id = 1)}
def IsAlmostSubgroup {A : Type*} [AddCommGroup A] (B : Set A) (b₀ : A) : Prop :=
  b₀ ∈ B ∧ ∀ b ∈ B, ∀ b' ∈ B, b = b₀ ∧ b' = b₀ ∨ b + b' ∈ B
lemma lemma_2_1_helper_1 {A : Type*} [AddCommGroup A] [Finite A] (B : Set A) (b₀ : A)
  (h : IsAlmostSubgroup B b₀) (x : A) (hx : x ∈ B) (hxB₀ : x ∉ AddSubgroup.closure {b₀}) :
  ∀ k : ℕ, x + k • b₀ ∈ B := by
    cases h;
    rename_i hB₀ h_add;
    refine fun k ↦ ď         k ?_ ?_ <;> simp_all +decide;
    intro n hn; specialize h_add _ hn _ hB₀; simp_all +decide [ add_smul ] ;
    simp_all +decide [ ← add_assoc ];
    exact h_add.resolve_left fun h => hxB₀ <| by rw [ show x = ( 1 - n : ℤ ) • b₀ by { rw [ sub_smul, one_smul, ← eq_sub_iff_add_eq ] at *; aesop } ] ; exact AddSubgroup.zsmul_mem _ ( AddSubgroup.subset_closure <| 𝓢                 _ ) _;
lemma lemma_2_1_case_1 {A : Type*} [AddCommGroup A] [Finite A] (B : Set A) (b₀ : A)
  (h : IsAlmostSubgroup B b₀) (x : A) (hx : x ∈ B) (hxB₀ : x ∉ AddSubgroup.closure {b₀}) :
  ∃ S : AddSubgroup A, (S : Set A) = B := by
    set B0 := AddSubgroup.closure {b₀} with hB0_def
    have hB0 : B0 ≤ B := by
      obtain ⟨y, hyB, hyB₀, hy⟩ : ∃ y ∈ B, y ∉ B0 ∧ (QuotientAddGroup.mk x : A ⧸ B0) + (QuotientAddGroup.mk y : A ⧸ B0) = 0 := by
        have hC_subgroup : ∀ c ∈ (fun y : A => QuotientAddGroup.mk y : A → A ⧸ B0) '' B, -c ∈ (fun y : A => QuotientAddGroup.mk y : A → A ⧸ B0) '' B := by
          intro c hc
          obtain ⟨y, hyB, hy⟩ : ∃ y ∈ B, (QuotientAddGroup.mk y : A ⧸ B0) = c := by
            exact hc
          have h_add : ∀ c1 c2 : A ⧸ B0, c1 ∈ (fun y : A => QuotientAddGroup.mk y : A → A ⧸ B0) '' B → c2 ∈ (fun y : A => QuotientAddGroup.mk y : A → A ⧸ B0) '' B → c1 + c2 ∈ (fun y : A => QuotientAddGroup.mk y : A → A ⧸ B0) '' B := by
            rintro _ _ ⟨ y1, hy1, rfl ⟩ ⟨ y2, hy2, rfl ⟩ ; exact (by
            cases h.2 y1 hy1 y2 hy2 <;> aesop);
          have h_subgroup : ∀ c : A ⧸ B0, c ∈ (fun y : A => QuotientAddGroup.mk y : A → A ⧸ B0) '' B → -c ∈ (fun y : A => QuotientAddGroup.mk y : A → A ⧸ B0) '' B := by
            intro c hc
            obtain ⟨y, hyB, hy⟩ : ∃ y ∈ B, (QuotientAddGroup.mk y : A ⧸ B0) = c := by
              exact hc
            have h_order : ∃ n : ℕ, n > 0 ∧ n • c = 0 := by
              exact ⟨ 𝓴        ( A ⧸ B0 ), Ċ           , by simp +decide ⟩
            obtain ⟨n, hn_pos, hn⟩ : ∃ n : ℕ, n > 0 ∧ n • c = 0 := h_order
            have h_neg : -c = (n - 1) • c := by
              rcases n with ( _ | _ | n ) <;> simp_all +decide [ add_smul ];
              exact neg_eq_of_add_eq_zero_right ( by rw [ ← hn ] ; abel1 )
            have h_neg_in_image : (n - 1) • c ∈ (fun y : A => QuotientAddGroup.mk y : A → A ⧸ B0) '' B := by
              have h_neg_in_image : ∀ m : ℕ, m > 0 → m • c ∈ (fun y : A => QuotientAddGroup.mk y : A → A ⧸ B0) '' B := by
                intro m hm_pos
                induction hm_pos with
                | refl =>
                  simpa using hc
                | step hm ih =>
                  simpa only [ 𝖂                  , add_smul, one_smul ] using h_add _ _ ih hc
              rcases n with ( _ | _ | n ) <;> simp_all +decide
            rw [h_neg] at *
            exact h_neg_in_image
          exact h_subgroup c hc;
        obtain ⟨ y, hyB, hy ⟩ := hC_subgroup _ ⟨ x, hx, rfl ⟩;
        refine ⟨ y, hyB, ?_, ?_ ⟩ <;> simp_all +decide;
        intro hyB₀xB₀;
        obtain ⟨k, hk⟩ : ∃ k : ℤ, y = k • b₀ := by
          rw [ AddSubgroup.mem_closure_singleton ] at hyB₀xB₀ ; tauto;
        erw [ QuotientAddGroup.eq ] at hy ; simp_all +decide [ AddSubgroup.mem_closure_singleton ];
        obtain ⟨ n, hn ⟩ := hy; exact hxB₀ ( -n - k ) ( by simp_all +decide [ sub_eq_add_neg, add_smul ] ) ;
      have h_forall_n : ∀ n : ℕ, (x + n • b₀) + y ∈ B := by
        intro n
        have h_forall_n_step : x + n • b₀ ∈ B := by
          exact lemma_2_1_helper_1 B b₀ h x hx hxB₀ n;
        have := h.2 _ h_forall_n_step _ hyB; aesop;
      have h_coset : ∀ z ∈ B0, ∃ n : ℕ, z = x + y + n • b₀ := by
        intro z hz
        obtain ⟨n, hn⟩ : ∃ n : ℤ, z = x + y + n • b₀ := by
          obtain ⟨ n, hn ⟩ := AddSubgroup.mem_closure_singleton.mp hz;
          erw [ QuotientAddGroup.eq_zero_iff ] at hy;
          obtain ⟨ m, hm ⟩ := AddSubgroup.mem_closure_singleton.mp hy;
          exact ⟨ n - m, by simp +decide [ ← hn, ← hm, sub_smul ] ⟩;
        obtain ⟨k, m, hk⟩ : ∃ k : ℕ, ∃ m : ℤ, n = k + m * (addOrderOf b₀) := by
          use Đ         (n % addOrderOf b₀);
          use n / addOrderOf b₀;
          rw [ 𝔐                   ( 𝖜               _ ( Nat.cast_ne_zero.mpr ( ne_of_gt ( addOrderOf_pos b₀ ) ) ) ), Int.emod_add_ediv_mul ];
        simp_all +decide [ add_smul, mul_smul ];
        exact ⟨ k, rfl ⟩;
      intro z hz; obtain ⟨ n, rfl ⟩ := h_coset z hz; convert h_forall_n n using 1; abel1;
    set C := 𝓙         (QuotientAddGroup.mk' B0) B with hC_def
    have hC : ∀ c ∈ C, ∀ c' ∈ C, c + c' ∈ C := by
      rintro _ ⟨ b, hb, rfl ⟩ _ ⟨ b', hb', rfl ⟩ ; simp +decide [ ← QuotientAddGroup.mk_add ] ;
      cases h.2 b hb b' hb' <;> aesop
    have hC_subgroup : ∃ S : AddSubgroup (A ⧸ B0), (S : Set (A ⧸ B0)) = C := by
      have hC_subgroup : ∀ c ∈ C, ∀ c' ∈ C, c - c' ∈ C := by
        intro c hc c' hc';
        obtain ⟨n, hn⟩ : ∃ n : ℕ, n > 0 ∧ n • c' = 0 := by
          exact ⟨ 𝓴        ( A ⧸ B0 ), Ċ           , by simp +decide ⟩;
        have h_diff : c - c' = c + (n - 1) • c' := by
          rcases n with ( _ | n ) <;> simp_all +decide [ add_smul, sub_eq_add_neg ];
          exact neg_eq_of_add_eq_zero_left hn;
        have h_mul : (n - 1) • c' ∈ C := by
          rcases n with ( _ | _ | n ) <;> simp_all +decide [ add_smul ];
          refine ď         n ?_ ?_ <;> simp_all +decide [ add_smul ];
          intro n x hx hx'; obtain ⟨ y, hy, hy' ⟩ := hc'; specialize hC x hx y hy; aesop;
        exact h_diff.symm ▸ hC _ hc _ h_mul;
      refine ⟨ { carrier := C, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl ⟩ <;> simp_all +decide [ 𝕼           ];
      · rintro a b x hx rfl y hy rfl; exact hC x hx y hy;
      · exact ⟨ 0, hB0 ( AddSubgroup.zero_mem _ ), AddSubgroup.zero_mem _ ⟩;
      · exact fun a ha => by obtain ⟨ x, hx, hx' ⟩ := hC_subgroup 0 ( hB0 ( AddSubgroup.zero_mem _ ) ) a ha; exact ⟨ x, hx, by simpa using hx' ⟩ ;
    have hB_eq_preimage : B = (QuotientAddGroup.mk' B0) ⁻¹' C := by
      refine 𝕫                   ?_ ?_ <;> intro a ha <;> simp_all +decide [ Set.subset_def ];
      · exact ⟨ a, ha, rfl ⟩;
      · obtain ⟨ y, hy, hy' ⟩ := ha; specialize hC y hy x hx; simp_all +decide [ QuotientAddGroup.eq ] ;
        have ha_in_B_plus_B0 : a ∈ B + B0 := by
          exact ⟨ y, hy, -y + a, hy', by simp +decide ⟩;
        obtain ⟨ b, hb, c, hc, rfl ⟩ := ha_in_B_plus_B0; exact h.2 _ hb _ ( hB0 _ hc ) |> Or.rec ( fun h => by aesop ) fun h => by aesop;
    rcases hC_subgroup with ⟨ S, hS ⟩ ; use S.comap ( QuotientAddGroup.mk' B0 ) ; simp +decide [ hS, hB_eq_preimage ] ;
lemma zmod_nat_cast_ne_one_of_two_le_lt (n j : ℕ) (hn : n > 0) (hj2 : 2 ≤ j) (hjlt : j < n) :
  (j : ZMod n) ≠ 1 := by
  intro h
  have hcast : (j : ZMod n) = ((1 : ℕ) : ZMod n) := by simpa using h
  have hmod : j ≡ 1 [MOD n] := (𝒱                           j 1 n).mp hcast
  rw [𝒷        ] at hmod
  have hjmod : j % n = j := 𝒰                hjlt
  have h1mod : 1 % n = 1 := 𝒰                (by omega)
  omega
lemma lemma_2_1_cyclic_interval (n : ℕ) (hn : n > 0) (B : Set (ZMod n)) (h1 : 1 ∈ B)
  (h_add : ∀ x ∈ B, ∀ y ∈ B, x = 1 ∧ y = 1 ∨ x + y ∈ B)
  (k : ℕ) (hk_le : 2 ≤ k) (hk_le_n : k ≤ n) (hk_in : (k : ZMod n) ∈ B) :
  ∀ j, k ≤ j → j ≤ n → (j : ZMod n) ∈ B := by
  intro j hj_k hj_n
  induction hj_k with
  | refl =>
    exact hk_in
  | step hj_k ih =>
    rename_i j
    have hj_lt_n : j < n := 𝖍                 hj_n
    have hj_ge_two : 2 ≤ j := le_trans hk_le hj_k
    have hne : (j : ZMod n) ≠ 1 :=
      zmod_nat_cast_ne_one_of_two_le_lt n j hn hj_ge_two hj_lt_n
    have hstep := h_add (j : ZMod n) (ih (Nat.le_of_succ_le hj_n)) 1 h1
    cases hstep with
    | inl hbad => exact False.elim (hne hbad.1)
    | inr hmem =>
        simpa [Nat.cast_succ, add_comm] using hmem
lemma lemma_2_1_cyclic_sub_one (n : ℕ) (hn : n > 0) (B : Set (ZMod n)) (h1 : 1 ∈ B)
  (h_add : ∀ x ∈ B, ∀ y ∈ B, x = 1 ∧ y = 1 ∨ x + y ∈ B)
  (x1 : ℕ) (hx1_le : 2 ≤ x1) (hx1_lt : x1 < n) (hx1_in : (x1 : ZMod n) ∈ B)
  (hn_minus_1_in : (n - 1 : ZMod n) ∈ B) :
  (x1 - 1 : ZMod n) ∈ B := by
  have hne : (x1 : ZMod n) ≠ 1 :=
    zmod_nat_cast_ne_one_of_two_le_lt n x1 hn hx1_le hx1_lt
  have hstep := h_add (x1 : ZMod n) hx1_in (n - 1 : ZMod n) hn_minus_1_in
  cases hstep with
  | inl hbad => exact False.elim (hne hbad.1)
  | inr hmem =>
      have h_eq : (x1 : ZMod n) + (n - 1 : ZMod n) = (x1 - 1 : ZMod n) := by
        rw [𝒿                ]
        abel
      simpa [h_eq, sub_eq_add_neg] using hmem
lemma lemma_2_1_cyclic_min (n : ℕ) (_hn : n > 0) (B : Set (ZMod n)) (_h1 : 1 ∈ B)
  (x1 : ℕ) (hx1_le : 2 ≤ x1) (_hx1_lt : x1 < n) (_hx1_in : (x1 : ZMod n) ∈ B)
  (h_min : ∀ k, 2 ≤ k → k < x1 → (k : ZMod n) ∉ B)
  (hx1_sub_1_in : (x1 - 1 : ZMod n) ∈ B) :
  x1 = 2 := by
    contrapose! h_min;
    use x1 - 1;
    exact ⟨ 𝔩                    ( lt_of_le_of_ne hx1_le ( Ne.symm h_min ) ), Nat.pred_lt ( ne_bot_of_gt hx1_le ), by rwa [ Nat.cast_pred ( by linarith ) ] ⟩
lemma lemma_2_1_cyclic_final (n : ℕ) (hn : n > 0) (B : Set (ZMod n)) (h1 : 1 ∈ B)
  (h_add : ∀ x ∈ B, ∀ y ∈ B, x = 1 ∧ y = 1 ∨ x + y ∈ B) :
  B = {1} ∨ B = {0, 1} ∨ B = 𝓬        := by
  by_cases hn_one : n = 1
  · subst hn_one
    left
    exact 𝕗.mpr                              
      ⟨h1, fun x _hx => Subsingleton.elim x 1⟩
  · have hn_two : 2 ≤ n := by omega
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    by_cases hk : ∃ k : ℕ, 2 ≤ k ∧ k < n ∧ (k : ZMod n) ∈ B
    · let P : ℕ → Prop := fun k => 2 ≤ k ∧ k < n ∧ (k : ZMod n) ∈ B
      have hP : ∃ k, P k := hk
      let k := 𝕪        hP
      have hk_spec : P k := 𝔶             hP
      have hk_min : ∀ j, j < k → ¬ P j := fun j hj => 𝔾            hP hj
      have hk_eq_two : k = 2 := by
        apply lemma_2_1_cyclic_min n hn B h1 k hk_spec.1 hk_spec.2.1 hk_spec.2.2
        · intro j hj_two hj_lt hj_mem
          exact hk_min j hj_lt ⟨hj_two, by omega, hj_mem⟩
        · have h_ind : ∀ j, k ≤ j → j ≤ n → (j : ZMod n) ∈ B :=
            lemma_2_1_cyclic_interval n hn B h1 h_add k hk_spec.1 hk_spec.2.1.le hk_spec.2.2
          have hn_minus_one_mem : (n - 1 : ZMod n) ∈ B := by
            have hmem_nat : ((n - 1 : ℕ) : ZMod n) ∈ B :=
              h_ind (n - 1) (𝔩                    hk_spec.2.1) (𝔗          _ _)
            have h_eq : ((n - 1 : ℕ) : ZMod n) = (n - 1 : ZMod n) := by
              rw [𝔅            (by omega : 1 ≤ n)]
              norm_num
            simpa [h_eq] using hmem_nat
          exact lemma_2_1_cyclic_sub_one n hn B h1 h_add k hk_spec.1 hk_spec.2.1 hk_spec.2.2 hn_minus_one_mem
      right
      right
      apply Set.eq_univ_of_forall
      intro x
      let xval := x.val
      have hxval_lt : xval < n := 𝕚           x
      have hx_cast : (xval : ZMod n) = x := by
        simp [xval]
      have hxval_le : xval ≤ n := 𝓸            hxval_lt
      by_cases hx0 : xval = 0
      · have h_ind' : ∀ j, k ≤ j → j ≤ n → (j : ZMod n) ∈ B :=
          lemma_2_1_cyclic_interval n hn B h1 h_add k hk_spec.1 hk_spec.2.1.le hk_spec.2.2
        have hn_mem : (n : ZMod n) ∈ B := h_ind' n (by omega) le_rfl
        have hzero_mem : (0 : ZMod n) ∈ B := by
          simpa [𝒿                ] using hn_mem
        have hx_eq_zero : x = 0 := by
          rw [← hx_cast, hx0]
          simp
        simpa [hx_eq_zero] using hzero_mem
      · have hxpos : 0 < xval := 𝒴                  hx0
        by_cases hx_one : xval = 1
        · have hx_eq_one : x = 1 := by
            rw [← hx_cast, hx_one]
            simp
          simpa [hx_eq_one] using h1
        · have hx_two : 2 ≤ xval := by omega
          have h_ind : ∀ j, 2 ≤ j → j ≤ n → (j : ZMod n) ∈ B := by
            intro j hj_two hj_le
            have h_ind' : ∀ j, k ≤ j → j ≤ n → (j : ZMod n) ∈ B :=
              lemma_2_1_cyclic_interval n hn B h1 h_add k hk_spec.1 hk_spec.2.1.le hk_spec.2.2
            simpa [hk_eq_two] using h_ind' j (by simpa [hk_eq_two] using hj_two) hj_le
          have hx_mem := h_ind xval hx_two hxval_le
          simpa [hx_cast] using hx_mem
    · push Not at hk
      by_cases h0 : (0 : ZMod n) ∈ B
      · right
        left
        apply Set.eq_of_subset_of_subset
        · intro x hx
          let xval := x.val
          have hxval_lt : xval < n := 𝕚           x
          have hx_cast : (xval : ZMod n) = x := by
            simp [xval]
          by_cases hx0 : xval = 0
          · left
            rw [← hx_cast, hx0]
            simp
          · have hxpos : 0 < xval := 𝒴                  hx0
            by_cases hx1 : xval = 1
            · right
              rw [← hx_cast, hx1]
              simp
            · exfalso
              have hx2 : 2 ≤ xval := by omega
              exact hk xval hx2 hxval_lt (by simpa [hx_cast] using hx)
        · intro x hx
          rcases hx with hx | hx
          · simpa [hx] using h0
          · have hx_eq : x = 1 := by simpa using hx
            simpa [hx_eq] using h1
      · left
        apply 𝕗.mpr                              
        constructor
        · exact h1
        · intro x hx
          let xval := x.val
          have hxval_lt : xval < n := 𝕚           x
          have hx_cast : (xval : ZMod n) = x := by
            simp [xval]
          by_cases hx0 : xval = 0
          · exfalso
            have hx_eq_zero : x = 0 := by
              rw [← hx_cast, hx0]
              simp
            exact h0 (by simpa [hx_eq_zero] using hx)
          · have hxpos : 0 < xval := 𝒴                  hx0
            by_cases hx1 : xval = 1
            · rw [← hx_cast, hx1]
              simp
            · exfalso
              have hx2 : 2 ≤ xval := by omega
              exact hk xval hx2 hxval_lt (by simpa [hx_cast] using hx)
lemma lemma_2_2_step1 (a b : ℕ) (_ha : a > 0) (_hb : b > 0) (E : Finset ℕ)
  (hE_subset : E ⊆ 𝒞          1 a) (hE_card : E.card = b) (hb_gt : b > a / 2) :
  a + 1 ∈ S (E : Set ℕ) := by
    obtain ⟨x, y, hx, hy, hxy⟩ : ∃ x y : ℕ, x ∈ E ∧ y ∈ E ∧ x + y = a + 1 := by
      by_contra h_contra;
      have h_pigeonhole : 𝓔           (E ∪ 𝒢            (fun x => a + 1 - x) E) ≤ a := by
        exact le_trans ( 𝓎                   ( show E ∪ 𝒢            ( fun x => a + 1 - x ) E ⊆ 𝒞          1 a from 𝓍                   hE_subset <| Ī.2                       fun x hx => 𝒜.2              ⟨ 𝔜                 <| by linarith [ 𝒜.1              <| hE_subset hx ], Nat.sub_le_of_le_add <| by linarith [ 𝒜.1              <| hE_subset hx ] ⟩ ) ) <| by simp;
      rw [ 𝒵                             ] at h_pigeonhole;
      · rw [ 𝕥                          fun x hx y hy hxy => by rw [ tsub_right_inj ] at hxy <;> linarith [ 𝒜.1              <| hE_subset hx, 𝒜.1              <| hE_subset hy ] ] at h_pigeonhole ; omega;
      · exact 𝓖.mpr                    fun x hx hx' => h_contra <| by obtain ⟨ y, hy, hy' ⟩ := 𝒦.mp                hx'; exact ⟨ y, x, hy, hx, by linarith [ 𝒪                  ( show y ≤ a + 1 from by linarith [ 𝒜.1              <| hE_subset hy ] ) ] ⟩ ; ;
    exact hxy ▸ AddSubsemigroup.add_mem _ ( AddSubsemigroup.subset_closure hx ) ( AddSubsemigroup.subset_closure hy )
lemma lemma_2_2_part1 (a b : ℕ) (ha : a > 0) (hb : b > 0) (E : Finset ℕ)
  (hE_subset : E ⊆ 𝒞          1 a) (hE_card : E.card = b) (hb_gt : b > a / 2) :
  ∀ n, a + 1 ≤ n → n ∈ S (E : Set ℕ) := by
    have h_ind : ∀ k ≥ 1, a + k ∈ S (E : Set ℕ) := by
      intro k hk_ge_1
      induction k using 𝔚                       with
      | h k ih =>
      rcases k with ( _ | _ | k ) <;> simp_all +arith +decide;
      · exact lemma_2_2_step1 a b ha hb E hE_subset hE_card hb_gt;
      ·
        have h_apply_lemma : a + k + 2 ∈ S (E ∪ 𝒞          (a + 1) (a + k + 1) : Set ℕ) := by
          convert lemma_2_2_step1 ( a + k + 1 ) ( b + k + 1 ) ( by linarith ) ( by linarith ) ( E ∪ 𝒞          ( a + 1 ) ( a + k + 1 ) ) _ _ _ using 1;
          · aesop;
          · exact 𝓍                   ( hE_subset.trans ( ĺ                           ( by linarith ) ) ) ( Ļ                     ( by linarith ) ( by linarith ) );
          · rw [ 𝒵                             ] <;> norm_num [ hE_card ];
            · omega;
            · exact 𝓖.mpr                    fun x hx hx' => by linarith [ 𝒜.mp              ( hE_subset hx ), 𝒜.mp              hx' ] ; ;
          · omega;
        have h_S_eq : S (E ∪ 𝒞          (a + 1) (a + k + 1) : Set ℕ) = S (E : Set ℕ) := by
          refine le_antisymm ?_ ?_ <;> simp_all +decide [ S ];
          · intro x hx; specialize ih ( x - a ) ( by rw [ tsub_le_iff_left ] ; linarith [ 𝒶.mp           hx ] ) ( 𝔜                 ( by linarith [ 𝒶.mp           hx ] ) ) ; simp_all +decide [ add_tsub_cancel_of_le ( by linarith [ 𝒶.mp           hx ] : a ≤ x ) ] ;
          · exact fun x hx => AddSubsemigroup.subset_closure <| Set.mem_union_left _ hx;
        exact h_S_eq ▸ h_apply_lemma;
    exact fun n hn => by simpa using h_ind ( n - a ) ( 𝔜                 hn ) |> fun h => by rwa [ add_tsub_cancel_of_le ( by linarith ) ] at h;
lemma lemma_2_2_card_ineq (S : Set ℕ) (a : ℕ) (ha : a ≥ 2) (h_not_in : a - 1 ∉ S ∨ a ∉ S) :
  (𝒽             (fun x => x ∈ S) (𝒞          1 a)).card ≤ (𝒽             (fun x => x ∈ S) (𝒞          1 (a - 2))).card + 1 := by
    have h_card_split : (𝒽             (fun x => x ∈ S) (𝒞          1 a)).card = (𝒽             (fun x => x ∈ S) (𝒞          1 (a - 2))).card + (𝒽             (fun x => x ∈ S) ({a - 1, a})).card := by
      rw [ ← 𝒵                             ];
      · congr with x ; rcases a with ( _ | _ | a ) <;> simp_all +arith +decide;
        grind +ring;
      · rcases a with ( _ | _ | a ) <;> simp_all +arith +decide [ 𝓖                    ];
        grind;
    rcases a with ( _ | _ | a ) <;> simp_all +arith +decide [ Į                   , ĭ                       ];
    grind
lemma lemma_closure_subset (E : Set ℕ) (E' : Set ℕ) (h : E' ⊆ S E) :
  S E' ≤ S E := by
    exact AddSubsemigroup.closure_le.mpr h
lemma lemma_2_2_existence_E' (a b : ℕ) (ha : a ≥ 3) (_hb : b > 0) (E : Finset ℕ)
  (hE_subset : E ⊆ 𝒞          1 a) (hE_card : E.card = b) (hb_gt : b > a / 2)
  (h_not_in : a - 1 ∉ S (E : Set ℕ) ∨ a ∉ S (E : Set ℕ)) :
  ∃ E' : Finset ℕ, E' ⊆ 𝒞          1 (a - 2) ∧ E'.card > (a - 2) / 2 ∧ (E' : Set ℕ) ⊆ S (E : Set ℕ) := by
    have lemma_2_2_card_ineq_applied : (𝒽             (fun x => x ∈ S E) (𝒞          1 a)).card ≤ (𝒽             (fun x => x ∈ S E) (𝒞          1 (a - 2))).card + 1 := by
      simpa using
        lemma_2_2_card_ineq (S (E : Set ℕ) : Set ℕ) a (by linarith) h_not_in
    have lemma_2_2_card_ge_b : (𝒽             (fun x => x ∈ S E) (𝒞          1 a)).card ≥ b := by
      exact hE_card ▸ 𝓎                   fun x hx => 𝓉.mpr                 ⟨ hE_subset hx, AddSubsemigroup.subset_closure <| 𝒾.mpr              hx ⟩;
    refine ⟨ 𝒽             ( fun x => x ∈ S E ) ( 𝒞          1 ( a - 2 ) ), ?_, ?_, ?_ ⟩ <;> norm_num;
    · omega;
    · exact fun x hx => hx.2
lemma lemma_2_2_inductive_step (a b : ℕ) (ha : a ≥ 3) (hb : b > 0) (E : Finset ℕ)
  (hE_subset : E ⊆ 𝒞          1 a) (hE_card : E.card = b) (hb_gt : b > a / 2)
  (IH : ∀ (b' : ℕ) (E' : Finset ℕ), E' ⊆ 𝒞          1 (a - 2) → E'.card = b' → b' > (a - 2) / 2 →
    ∀ n, (a - 2) - 1 ≤ n → n > 0 → n ∈ S (E' : Set ℕ)) :
  ∀ n, a - 1 ≤ n → n > 0 → n ∈ S (E : Set ℕ) := by
    have h_part1 : ∀ n, a + 1 ≤ n → n ∈ S (E : Set ℕ) := by
      apply lemma_2_2_part1 a b (by linarith) hb E hE_subset hE_card hb_gt
    have h_a_minus_1_and_a : a - 1 ∈ S (E : Set ℕ) ∧ a ∈ S (E : Set ℕ) := by
      by_contra h_contra
      push Not at h_contra
      have h_not_in : a - 1 ∉ S (E : Set ℕ) ∨ a ∉ S (E : Set ℕ) := by
        by_cases h : a - 1 ∈ S (E : Set ℕ)
        . right; exact h_contra h
        . left; exact h
      obtain ⟨E', hE'_subset, hE'_card, hE'_sub_S⟩ :=
        lemma_2_2_existence_E' a b ha hb E hE_subset hE_card hb_gt h_not_in
      have h_S_E'_sub : S (E' : Set ℕ) ≤ S (E : Set ℕ) :=
        lemma_closure_subset (E : Set ℕ) (E' : Set ℕ) hE'_sub_S
      have h_IH_app : ∀ n, a - 3 ≤ n → n > 0 → n ∈ S (E' : Set ℕ) :=
        IH E'.card E' hE'_subset rfl hE'_card
      have h_a_minus_1_in : a - 1 ∈ S (E : Set ℕ) := by
        apply h_S_E'_sub
        apply h_IH_app
        . omega
        . omega
      have h_a_in : a ∈ S (E : Set ℕ) := by
        apply h_S_E'_sub
        apply h_IH_app
        . omega
        . omega
      cases h_not_in with
      | inl h => contradiction
      | inr h => contradiction
    intro n hn hn_pos
    rcases h_a_minus_1_and_a with ⟨ha_minus_1, ha⟩
    by_cases h_eq : n = a - 1
    . rw [h_eq]; exact ha_minus_1
    by_cases h_eq2 : n = a
    . rw [h_eq2]; exact ha
    have : n ≥ a + 1 := by omega
    exact h_part1 n this
lemma lemma_2_2_base_elements (a b : ℕ) (ha : a ≥ 3) (hb : b > 0) (E : Finset ℕ)
  (hE_subset : E ⊆ 𝒞          1 a) (hE_card : E.card = b) (hb_gt : b > a / 2)
  (IH : ∀ (b' : ℕ) (E' : Finset ℕ), E' ⊆ 𝒞          1 (a - 2) → E'.card = b' → b' > (a - 2) / 2 →
    ∀ n, (a - 2) - 1 ≤ n → n > 0 → n ∈ S (E' : Set ℕ)) :
  a - 1 ∈ S (E : Set ℕ) ∧ a ∈ S (E : Set ℕ) := by
    have h_inductive_step : ∀ n, a - 1 ≤ n → n > 0 → n ∈ S (E : Set ℕ) := by
      apply lemma_2_2_inductive_step a b ha hb E hE_subset hE_card hb_gt IH;
    exact ⟨ h_inductive_step _ le_rfl ( 𝔜                 ( by linarith ) ), h_inductive_step _ ( 𝔗          _ _ ) ( by linarith ) ⟩
lemma lemma_2_2_inductive_step_v2 (a b : ℕ) (ha : a ≥ 3) (hb : b > 0) (E : Finset ℕ)
  (hE_subset : E ⊆ 𝒞          1 a) (hE_card : E.card = b) (hb_gt : b > a / 2)
  (IH : ∀ (b' : ℕ) (E' : Finset ℕ), E' ⊆ 𝒞          1 (a - 2) → E'.card = b' → b' > (a - 2) / 2 →
    ∀ n, (a - 2) - 1 ≤ n → n > 0 → n ∈ S (E' : Set ℕ)) :
  ∀ n, a - 1 ≤ n → n > 0 → n ∈ S (E : Set ℕ) := by
    have h_part1 : ∀ n, a + 1 ≤ n → n ∈ S (E : Set ℕ) := by
      apply lemma_2_2_part1 a b (by linarith) hb E hE_subset hE_card hb_gt
    have h_base : a - 1 ∈ S (E : Set ℕ) ∧ a ∈ S (E : Set ℕ) := by
      apply lemma_2_2_base_elements a b ha hb E hE_subset hE_card hb_gt IH
    intro n hn hn_pos
    rcases h_base with ⟨ha_minus_1, ha⟩
    by_cases h_eq : n = a - 1
    . rw [h_eq]; exact ha_minus_1
    by_cases h_eq2 : n = a
    . rw [h_eq2]; exact ha
    have : n ≥ a + 1 := by omega
    exact h_part1 n this
lemma lemma_2_2_final (a b : ℕ) (ha : a > 0) (hb : b > 0) (E : Finset ℕ)
  (hE_subset : E ⊆ 𝒞          1 a) (hE_card : E.card = b) (hb_gt : b > a / 2) :
  ∀ n, a - 1 ≤ n → n > 0 → n ∈ S (E : Set ℕ) := by
    induction a using Nat.strongRecOn generalizing b E with
    | ind a ih =>
    by_cases ha_le_2 : a ≤ 2;
    · interval_cases a <;> simp_all +decide;
      · rcases hE_subset with ( rfl | rfl ) <;> simp_all +decide [ S ];
        intro n hn; induction hn <;> aesop;
      ·
        have hE_eq : E = {1, 2} := by
          exact 𝕕                              hE_subset ( by norm_num; linarith )
        simp_all +decide [ S ];
        intro n hn hn'; induction hn <;> simp_all +decide [ AddSubsemigroup.mem_closure ] ;
        · exact fun S hS => hS ( Set.mem_insert _ _ );
        · intro S hS; specialize ‹0 < _ → ∀ S : AddSubsemigroup ℕ, { 1, b } ⊆ ( S : Set ℕ ) → _ ∈ S› ‹_› S hS; exact AddSubsemigroup.add_mem _ ‹_› ( hS ( by norm_num ) ) ;
    · exact lemma_2_2_inductive_step_v2 a b ( by linarith ) hb E hE_subset hE_card hb_gt ( fun b' E' hE'_subset hE'_card hb'_gt n hn hn' => ih ( a - 2 ) ( 𝔰          ha zero_lt_two ) b' ( 𝔪                    ( by omega ) ) ( by omega ) E' hE'_subset hE'_card hb'_gt n hn hn' )
lemma lemma_2_3 (a : ℕ) (E : Set ℕ) (ha_in_E : a ∈ E)
  (k k' : ℕ) (hk : k ≥ 1) (hk' : k' ≥ 1) :
  let S_set := S E
  let S_bar (m : ℕ) := (fun (n : ℕ) => (n : ZMod a)) '' (S_k a S_set m)
  (S_bar k : Set (ZMod a)) + S_bar k' ⊆ S_bar (k + k') := by
    intros S_set S_bar z hz
    obtain ⟨f, hf, s, hs, rfl⟩ := 𝔴.1           hz
    obtain ⟨nf, hnf, rfl⟩ := (𝓑             _ _ _).1 hf
    obtain ⟨ns, hns, rfl⟩ := (𝓑             _ _ _).1 hs
    simp only [S_k, 𝓃                , 𝒶          ] at hnf hns
    let n_sum := nf + ns
    have h_sum_S : n_sum ∈ S E := AddSubsemigroup.add_mem _ hnf.1 hns.1
    by_cases h_range : n_sum > (k + k' - 1) * a
    · use n_sum
      constructor
      · constructor
        · exact h_sum_S
        · dsimp [n_sum] at *; constructor <;> linarith [hnf.2.2, hns.2.2]
      · dsimp [n_sum]; push_cast; rfl
    · let n_next := n_sum + a
      use n_next
      constructor
      · constructor
        · exact AddSubsemigroup.add_mem _ h_sum_S (AddSubsemigroup.subset_closure ha_in_E)
        · dsimp [n_next, n_sum] at *
          constructor
          · have h1 := hnf.2.1
            have h2 := hns.2.1
            have hk_pos : 1 ≤ k := hk
            have hk'_pos : 1 ≤ k' := hk'
            have key_ineq : (k - 1) * a + 1 + ((k' - 1) * a + 1) ≤ nf + ns := by omega
            have lhs_simp : (k - 1) * a + 1 + ((k' - 1) * a + 1) = (k - 1) * a + (k' - 1) * a + 2 := by ring
            rw [lhs_simp] at key_ineq
            have eq1 : k + k' = (k - 1) + 1 + (k' - 1) + 1 := by omega
            have eq2 : k + k' - 1 = (k - 1) + (k' - 1) + 1 := by omega
            have expand : (k + k' - 1) * a = ((k - 1) + (k' - 1) + 1) * a := by
              rw [eq2]
            have expand2 : ((k - 1) + (k' - 1) + 1) * a = (k - 1) * a + (k' - 1) * a + a := by ring
            rw [expand, expand2]
            omega
          · have h_not_too_big : nf + ns ≤ (k + k' - 1) * a := by omega
            have hk_pos : 1 ≤ k := hk
            have hk'_pos : 1 ≤ k' := hk'
            have key : (k + k') * a = (k + k' - 1) * a + a := by
              have eq1 : k + k' = (k + k' - 1) + 1 := by omega
              have step1 : (k + k') * a = ((k + k' - 1) + 1) * a := by
                congr 1
              rw [step1]
              ring
            rw [key]
            omega
      · dsimp [n_next, n_sum]; push_cast; simp
lemma lemma_card_ineq (S : AddSubsemigroup ℕ) (r c s d : ℕ)
  (_hr : r > 0) (hs : s > 0) (hrs : r ≤ s) (hcd : c ≤ d) (hc : c + 1 ∈ S) :
  ((𝒞          r (r + c)).filter (fun x => x ∈ S)).card ≤
  ((𝒞          s (s + d)).filter (fun x => x ∈ S)).card := by
    have h_shift : ∀ k : ℕ, 𝓔           (𝒽             (fun x => x ∈ S) (𝒞          r (r + c))) ≤ 𝓔           (𝒽             (fun x => x ∈ S) (𝒞          (r + k * (c + 1)) (r + k * (c + 1) + c))) := by
      intro k
      induction k with
      | zero =>
        norm_num
      | succ k ih =>
        refine le_trans ih ?_;
        have h_image : 𝒢            (fun x => x + (c + 1)) (𝒽             (fun x => x ∈ S) (𝒞          (r + k * (c + 1)) (r + k * (c + 1) + c))) ⊆ 𝒽             (fun x => x ∈ S) (𝒞          (r + (k + 1) * (c + 1)) (r + (k + 1) * (c + 1) + c)) := by
          simp +decide [ 𝓲                 ];
          rintro x y hy₁ hy₂ hy₃ rfl; exact ⟨ ⟨ by linarith, by linarith ⟩, S.add_mem hy₃ hc ⟩ ;
        exact le_trans ( by rw [ 𝒬                              _ ( add_left_injective _ ) ] ) ( 𝓁                h_image );
    obtain ⟨k, hk⟩ : ∃ k : ℕ, r + k * (c + 1) ≤ s ∧ s < r + k * (c + 1) + c + 1 := by
      exact ⟨ ( s - r ) / ( c + 1 ), by linarith [ 𝔊                   ( s - r ) ( c + 1 ), 𝒪                  hrs ], by linarith [ 𝔬               ( s - r ) ( c + 1 ), 𝓥          ( s - r ) ( 𝔄            c ), 𝒪                  hrs ] ⟩;
    refine le_trans ( h_shift k ) ?_;
    have h_card_image : 𝓔           (𝒽             (fun x => x ∈ S) (𝒞          (r + k * (c + 1)) (r + k * (c + 1) + c))) ≤ 𝓔           (𝒽             (fun x => x ∈ S) (𝒞          s (r + k * (c + 1) + c))) + 𝓔           (𝒽             (fun x => x ∈ S) (𝒞          (r + k * (c + 1)) (s - 1))) := by
      have h_card_image : 𝒽             (fun x => x ∈ S) (𝒞          (r + k * (c + 1)) (r + k * (c + 1) + c)) ⊆ 𝒽             (fun x => x ∈ S) (𝒞          s (r + k * (c + 1) + c)) ∪ 𝒽             (fun x => x ∈ S) (𝒞          (r + k * (c + 1)) (s - 1)) := by
        simp +contextual [ 𝓲                 ];
        exact fun x hx₁ hx₂ hx₃ => Classical.or_iff_not_imp_left.2 fun hx₄ => 𝔩                    <| lt_of_not_ge hx₄;
      exact le_trans ( 𝓎                   h_card_image ) ( Ķ                    _ _ );
    have h_card_image : 𝓔           (𝒽             (fun x => x ∈ S) (𝒞          (r + k * (c + 1)) (s - 1))) ≤ 𝓔           (𝒽             (fun x => x ∈ S) (𝒞          (r + k * (c + 1) + c + 1) (s + c))) := by
      have h_card_image : 𝒢            (fun x => x + (c + 1)) (𝒽             (fun x => x ∈ S) (𝒞          (r + k * (c + 1)) (s - 1))) ⊆ 𝒽             (fun x => x ∈ S) (𝒞          (r + k * (c + 1) + c + 1) (s + c)) := by
        simp_all +decide [ 𝓲                 ];
        rintro x y hy₁ hy₂ hy₃ rfl; exact ⟨ ⟨ by linarith, by linarith [ 𝒪                  hs ] ⟩, by exact S.add_mem hy₃ hc ⟩ ;
      exact le_trans ( by rw [ 𝒬                              _ ( add_left_injective _ ) ] ) ( 𝓁                h_card_image );
    refine le_trans ‹_› ?_;
    refine le_trans ( add_le_add_right h_card_image _ ) ?_;
    rw [ ← 𝒵                             ];
    · refine 𝓁                ?_;
      simp +decide [ 𝓲                 ];
      rintro x ( hx | hx ) <;> exact ⟨ ⟨ by linarith, by linarith ⟩, hx.2 ⟩;
    · exact 𝓖.mpr                    fun x hx₁ hx₂ => by linarith [ 𝒜.mp              ( 𝓉.mp                 hx₁ |>.1 ), 𝒜.mp              ( 𝓉.mp                 hx₂ |>.1 ) ] ;
lemma closure_equiv_zmod {G : Type*} [AddCommGroup G] (x : G) (_h : addOrderOf x > 0) :
  Nonempty (AddSubgroup.closure {x} ≃+ ZMod (addOrderOf x)) := by
    refine ⟨ ?_ ⟩;
    have h_iso : AddSubgroup.closure {x} ≃+ ZMod (𝓴        (AddSubgroup.closure {x})) := by
      have h_iso : AddSubgroup.closure {x} ≃+ ZMod (𝓴        (AddSubgroup.closure {x})) := by
        have h_cyclic : IsAddCyclic (AddSubgroup.closure {x}) := by
          refine ⟨ ⟨ x, AddSubgroup.subset_closure rfl ⟩, ?_ ⟩;
          intro y;
          obtain ⟨ k, hk ⟩ := AddSubgroup.mem_closure_singleton.mp y.2;
          exact ⟨ k, Subtype.ext hk ⟩
        exact (zmodAddCyclicAddEquiv h_cyclic).symm;
      exact h_iso;
    convert h_iso;
    · have h_card : 𝓴        (AddSubgroup.zmultiples x) = addOrderOf x := by
        rw [ 𝔍                   ];
      rw [ ← h_card, AddSubgroup.zmultiples_eq_closure ];
    · rw [ show AddSubgroup.closure { x } = AddSubgroup.zmultiples x from ?_, 𝔍                   ];
      simp +decide [ AddSubgroup.zmultiples_eq_closure ]
lemma cyclic_iso_generator {G : Type*} [AddCommGroup G] (x : G) (h : addOrderOf x > 0) :
  ∃ f : AddSubgroup.closure {x} ≃+ ZMod (addOrderOf x), f ⟨x, AddSubgroup.subset_closure (𝓢                 x)⟩ = 1 := by
    obtain ⟨ f, hf ⟩ := @closure_equiv_zmod G _ x h;
    obtain ⟨f, hf⟩ : ∃ f : AddSubgroup.closure {x} ≃+ ZMod (addOrderOf x), f ⟨x, AddSubgroup.mem_closure_singleton_self x⟩ = 1 := by
      have h_iso : Nonempty (AddSubgroup.closure {x} ≃+ ZMod (addOrderOf x)) := by
        exact ⟨ { Equiv.ofBijective f ⟨ f.injective, f.surjective ⟩ with map_add' := hf } ⟩
      obtain ⟨ g ⟩ := h_iso;
      have hg_gen : ∀ y : ZMod (addOrderOf x), ∃ k : ℕ, y = k • g ⟨x, AddSubgroup.mem_closure_singleton_self x⟩ := by
        intro y
        obtain ⟨k, hk⟩ : ∃ k : ℕ, g.symm y = k • ⟨x, AddSubgroup.mem_closure_singleton_self x⟩ := by
          have hg_gen : ∀ y : AddSubgroup.closure {x}, ∃ k : ℕ, y = k • ⟨x, AddSubgroup.mem_closure_singleton_self x⟩ := by
            simp +decide [ AddSubgroup.mem_closure_singleton ];
            intro a
            use Đ         (a % addOrderOf x);
            rw [ ← Int.emod_add_mul_ediv a ( addOrderOf x ) ] ; simp +decide [ add_smul, mul_smul ] ;
            rw [ ← 𝔐                   ( 𝖜               _ ( by positivity ) ) ] ; norm_cast;
          exact hg_gen _;
        use k;
        convert congr_arg g hk using 1;
        · rw [ g.apply_symm_apply ];
        · exact Eq.symm (map_nsmul g k ⟨x, AddSubgroup.mem_closure_singleton_self x⟩);
      obtain ⟨ k, hk ⟩ := hg_gen 1;
      refine ⟨ g.trans ( AddEquiv.ofBijective ( AddMonoidHom.mulLeft ( k : ZMod ( addOrderOf x ) ) ) ⟨ ?_, ?_ ⟩ ), ?_ ⟩ <;> simp_all +decide [ AddMonoidHom.mulLeft ];
      · intro a b hab;
        grind;
      · exact fun y => ⟨ y * g ⟨ x, AddSubgroup.mem_closure_singleton_self x ⟩, by linear_combination' y * hk.symm ⟩;
    exact ⟨ f, hf ⟩
lemma lemma_2_1_subgroup_case {G : Type*} [AddCommGroup G] [Finite G] (B : Set G) (b₀ : G)
  (h : IsAlmostSubgroup B b₀) (h_subset : B ⊆ AddSubgroup.closure {b₀}) :
  B = {b₀} ∨ B = {0, b₀} ∨ B = AddSubgroup.closure {b₀} := by
    set B' : Set (AddSubgroup.closure {b₀}) := {x : AddSubgroup.closure {b₀} | x.val ∈ B} with hB'
    have hB'_almost_subgroup : IsAlmostSubgroup B' ⟨b₀, AddSubgroup.subset_closure (𝓢                 b₀)⟩ := by
      unfold IsAlmostSubgroup at *; aesop;
    obtain ⟨f, hf⟩ : ∃ f : AddSubgroup.closure {b₀} ≃+ (ZMod (addOrderOf b₀)), f ⟨b₀, AddSubgroup.subset_closure (𝓢                 b₀)⟩ = 1 := by
      convert cyclic_iso_generator b₀ _;
      exact addOrderOf_pos b₀;
    have hB''_cases : f '' B' = {1} ∨ f '' B' = {0, 1} ∨ f '' B' = 𝓬        := by
      apply lemma_2_1_cyclic_final;
      · exact addOrderOf_pos b₀;
      · exact ⟨ _, hB'_almost_subgroup.1, hf ⟩;
      · rintro _ ⟨ x, hx, rfl ⟩ _ ⟨ y, hy, rfl ⟩;
        cases' hB'_almost_subgroup.2 x hx y hy with hxy hxy <;> simp_all +decide [ ← map_add ];
    have hB'_cases : B' = {⟨b₀, AddSubgroup.subset_closure (𝓢                 b₀)⟩} ∨ B' = {⟨0, AddSubgroup.zero_mem _⟩, ⟨b₀, AddSubgroup.subset_closure (𝓢                 b₀)⟩} ∨ B' = 𝓬        := by
      have hB'_cases : B' = f.symm '' (f '' B') := by
        ext a
        constructor
        · intro ha
          exact ⟨f a, ⟨a, ha, rfl⟩, by simp⟩
        · rintro ⟨x, ⟨a, ha, rfl⟩, hx'⟩
          simpa [← hx'] using ha
      rcases hB''_cases with h | h | h <;> rw [ hB'_cases, h ] <;> simp +decide [ 𝕼           ];
      · exact Or.inl ( by rw [ ← hf, f.symm_apply_apply ] );
      · refine Or.inr ( Or.inl ?_ );
        intro a ha; rw [ ← hf ] ; simp +decide [ Subtype.ext_iff ] ;
        tauto;
    simp_all +decide [ 𝕼           ];
    exact Or.imp ( fun h x => ⟨ fun hx => h x ( h_subset hx ) |>.1 hx, fun hx => h x ( by aesop ) |>.2 hx ⟩ ) ( Or.imp ( fun h x => ⟨ fun hx => h x ( h_subset hx ) |>.1 hx, fun hx => h x ( by aesop ) |>.2 hx ⟩ ) ( fun h x => ⟨ fun hx => h_subset hx, fun hx => h x hx ⟩ ) ) hB'_cases
lemma lemma_2_1_not_subset_case {G : Type*} [AddCommGroup G] [Finite G] (B : Set G) (b₀ : G)
  (h : IsAlmostSubgroup B b₀) (h_not_subset : ¬ (B ⊆ AddSubgroup.closure {b₀})) :
  ∃ S : AddSubgroup G, B = S := by
    have := @lemma_2_1_case_1 G _ _ B b₀ h;
    exact Exists.elim ( Set.not_subset.mp h_not_subset ) fun x hx => Exists.elim ( this x hx.1 hx.2 ) fun S hS => ⟨ S, hS.symm ⟩
lemma lemma_2_1_general {G : Type*} [AddCommGroup G] [Finite G] (B : Set G) (b₀ : G)
  (h_b0 : b₀ ∈ B)
  (h_add : ∀ b ∈ B, ∀ b' ∈ B, (b = b₀ ∧ b' = b₀) ∨ b + b' ∈ B) :
  B = {b₀} ∨ B = {0, b₀} ∨ ∃ S : AddSubgroup G, B = S := by
    by_cases h_subset : B ⊆ AddSubgroup.closure {b₀};
    · have := lemma_2_1_subgroup_case B b₀ ⟨ h_b0, h_add ⟩ h_subset; aesop;
    · have := lemma_2_1_not_subset_case B b₀ ⟨ h_b0, h_add ⟩ h_subset;
      exact Or.inr <| Or.inr this
lemma obtain_min_hitting_time (p q : ℕ) (hp : p > 0) (E E' : Finset ℕ) (hE_sub : E ⊆ E')
  (hE_card : E'.card ≤ E.card + q - 2)
  (h_periodic : ∀ x, x ∈ E' ↔ (x ∈ 𝒞          1 (p * q) ∧ ∃ y ∈ E', x ≡ y [MOD p]))
  (x : ℕ) (hx : x ∈ E' ∩ 𝒞          1 p) :
  ∃ u, x + u * p ∈ E ∧ ∀ v < u, x + v * p ∉ E := by
  have h_exists_u : ∃ u, x + u * p ∈ E := by
    contrapose! hE_card
    have h_card_eq : 𝓔           (𝒢            (fun k => x + k * p) (𝒩            q)) ≤ 𝓔           (E' \ E) := by
      refine 𝓎                   ?_;
      simp +contextual [ 𝓲                , hE_card ];
      intro a ha; specialize h_periodic ( x + a * p ) ; simp +decide [ 𝒷         ] at *;
      exact h_periodic.mpr ⟨ ⟨ by nlinarith, by nlinarith ⟩, x, hx.1, rfl ⟩;
    rw [ 𝒬                              _ fun a b h => by nlinarith ] at h_card_eq ; norm_num at *;
    grind
  use 𝕪        h_exists_u
  exact ⟨𝔶             h_exists_u, fun v hv => 𝔾            h_exists_u hv⟩
lemma lemma_2_2_disjoint_sum (p q : ℕ) (hp : p > 1) (hq : q > 1)
  (E E' : Finset ℕ) (h_subset : E ⊆ E')
  (h_card : E'.card ≤ E.card + q - 2)
  (h_add : ∀ x ∈ E, ∀ y ∈ E, x + y ≤ p * q → x + y ∈ E)
  (h_periodic : ∀ x, x ∈ E' ↔ (x ∈ 𝒞          1 (p * q) ∧ ∃ y ∈ E', x ≡ y [MOD p]))
  (x y : ℕ) (hx : x ∈ E' ∩ 𝒞          1 p) (hy : y ∈ E' ∩ 𝒞          1 p)
  (h_neq : x ≠ y) :
  ∃ z ∈ E, z ≡ x + y [MOD p] := by
    obtain ⟨u, hu⟩ := obtain_min_hitting_time p q (by omega) E E' h_subset h_card h_periodic x hx
    obtain ⟨v, hv⟩ := obtain_min_hitting_time p q (by omega) E E' h_subset h_card h_periodic y hy
    have h_elements_x : 𝒢            (fun k => x + k * p) (𝒩            u) ⊆ E' \ E := by
      simp +contextual [ 𝓲                , hu.2 ];
      intro a ha;
      rw [ h_periodic ];
      refine ⟨ 𝒜.mpr              ⟨ ?_, ?_ ⟩, x, ?_, ?_ ⟩ <;> norm_num [ 𝒷         ];
      · nlinarith [ 𝒜.mp              ( 𝒥.mp                hx |>.2 ) ];
      · have := h_periodic ( x + u * p ) ; norm_num [ 𝒷         ] at *;
        exact le_trans ( by nlinarith only [ ha, hp, hx.2.2 ] ) ( this.mp ( h_subset hu.1 ) |>.1 |>.2 );
      · exact 𝕙                            hx
    have h_elements_y : 𝒢            (fun k => y + k * p) (𝒩            v) ⊆ E' \ E := by
      simp +contextual [ 𝓲                , hv.2 ];
      intro a ha;
      rw [ h_periodic ];
      refine ⟨ 𝒜.mpr              ⟨ ?_, ?_ ⟩, y, ?_, ?_ ⟩ <;> norm_num [ 𝒷         ];
      · nlinarith [ 𝒜.mp              ( 𝒥.mp                hy |>.2 ) ];
      · have := h_periodic ( y + v * p ) ; simp +decide [ 𝒷         ] at this;
        nlinarith [ this.mp ( h_subset hv.1 ), 𝒜.mp              ( 𝒥.mp                hy |>.2 ) ];
      · exact 𝕙                            hy
    have h_disjoint : Disjoint (𝒢            (fun k => x + k * p) (𝒩            u)) (𝒢            (fun k => y + k * p) (𝒩            v)) := by
      norm_num [ 𝓖                    ] at *;
      intro a ha b hb H; exact h_neq <| by nlinarith [ show a = b by nlinarith ] ;
    have h_card_diff : (E' \ E).card ≥ u + v := by
      have h_card_diff : (𝒢            (fun k => x + k * p) (𝒩            u) ∪ 𝒢            (fun k => y + k * p) (𝒩            v)).card ≥ u + v := by
        rw [ 𝒵                             h_disjoint, 𝒬                             , 𝒬                              ] <;> norm_num [ 𝕳                 , hp.ne' ];
        · exact fun a b h => h.resolve_right hp.ne_bot;
        · exact fun a b h => h.resolve_right hp.ne_bot;
      exact h_card_diff.trans ( 𝓁                <| 𝓍                   h_elements_x h_elements_y )
    have h_uv_le_q_minus_2 : u + v ≤ q - 2 := by
      grind
    have h_sum_le_qp : (x + u * p) + (y + v * p) ≤ p * q := by
      nlinarith only [ h_uv_le_q_minus_2, 𝒪                  ( by linarith : 2 ≤ q ), 𝒜.mp              ( 𝒥.mp                hx |>.2 ), 𝒜.mp              ( 𝒥.mp                hy |>.2 ) ]
    have h_sum_in_E : (x + u * p) + (y + v * p) ∈ E := by
      exact h_add _ hu.1 _ hv.1 h_sum_le_qp
    have h_sum_mod_p : ((x + u * p) + (y + v * p)) ≡ x + y [MOD p] := by
      norm_num [ ← 𝒱                           ]
    use ((x + u * p) + (y + v * p))
lemma lemma_stabilizer_is_period {G : Type*} [AddCommGroup G] (S : Set G) :
  let H := AddAction.stabilizer G S
  S + (H : Set G) = S := by
    refine le_antisymm ?_ ?_;
    · intro x hx; aesop;
    · intro x hx; exact ⟨ x, hx, 0, by simp +decide ⟩ ;
lemma lemma_subgroup_structure (a : ℕ) (ha : a > 0) (H : AddSubgroup (ZMod a)) :
  ∃ p q : ℕ, p > 0 ∧ q > 0 ∧ p * q = a ∧
  𝓴        ↥H = q ∧
  H = AddSubgroup.closure {(p : ZMod a)} := by
    obtain ⟨q, hq⟩ : ∃ q : ℕ, q ∣ a ∧ H = AddSubgroup.zmultiples (q : ZMod a) := by
      have h_cyclic : IsAddCyclic H := by
        cases a <;> [ aesop_cat; infer_instance ];
      obtain ⟨g, hg⟩ : ∃ g : ZMod a, H = AddSubgroup.zmultiples g := by
        obtain ⟨ g, hg ⟩ := h_cyclic.exists_generator;
        refine ⟨ g, le_antisymm ?_ ?_ ⟩;
        · exact fun x hx => by obtain ⟨ k, hk ⟩ := hg ⟨ x, hx ⟩ ; exact ⟨ k, by simpa [ Subtype.ext_iff ] using hk ⟩ ;
        · aesop;
      refine ⟨ g.val.gcd a, 𝖎                 _ _, hg.trans ?_ ⟩;
      refine le_antisymm ?_ ?_ <;> simp +decide;
      · obtain ⟨ k, hk ⟩ := 𝖖                ( g.val ) a;
        use k;
        cases a <;> norm_num [ 𝒲                        ] at *;
        rw [ mul_comm, ← 𝓨           , ← hk, 𝓼                     ];
      ·
        obtain ⟨k, hk⟩ : ∃ k : ℤ, k * g.val ≡ Nat.gcd g.val a [ZMOD a] := by
          have := Nat.gcd_eq_gcd_ab g.val a;
          exact ⟨ Nat.gcdA g.val a, by rw [ this ] ; ring_nf; norm_num [ Int.ModEq, Int.add_emod, Int.mul_emod ] ⟩;
        use k;
        simp_all +decide [ ← Ł                           ];
        cases a <;> aesop;
    cases' hq.1 with k hk;
    use q, k;
    have h_card : 𝓴        (AddSubgroup.zmultiples (q : ZMod a)) = a / Nat.gcd q a := by
      cases a <;> simp_all +decide;
      rw [ Ę                       ];
      rw [ addOrderOf_eq_iff ] <;> norm_num;
      · norm_cast;
        rw [ 𝒲                        ];
        exact ⟨ ⟨ 1, by linarith ⟩, fun m hm₁ hm₂ => by rw [ 𝒲                        ] ; exact Nat.not_dvd_of_pos_of_lt ( by nlinarith ) ( by nlinarith ) ⟩;
      · linarith;
    simp_all +decide [ AddSubgroup.zmultiples_eq_closure ]
lemma lemma_2_6 (a : ℕ) (ha : a > 0) (A B : Finset (ZMod a)) :
  letI : NeZero a := ⟨ha.ne'⟩
  ∃ p q : ℕ, p > 0 ∧ q > 0 ∧ p * q = a ∧
  let G := AddSubgroup.closure {(p : ZMod a)}
  ((A : Set (ZMod a)) + (B : Set (ZMod a)) + (G : Set (ZMod a)) = (A : Set (ZMod a)) + (B : Set (ZMod a))) ∧
  ((A : Set (ZMod a)) + B).ncard ≥ min a (((A : Set (ZMod a)) + G).ncard + ((B : Set (ZMod a)) + G).ncard - q) := by
  let : NeZero a := ⟨ha.ne'⟩
  let H := AddAction.stabilizer (ZMod a) (A + B : Set (ZMod a))
  obtain ⟨p, q, hp, hq, hpq, hH_card, hH_closure⟩ := lemma_subgroup_structure a ha H
  use p, q
  refine ⟨hp, hq, hpq, ?_, ?_⟩
  · have h_stab := lemma_stabilizer_is_period (A + B : Set (ZMod a))
    have h_G_eq_H : (AddSubgroup.closure {(p : ZMod a)} : Set (ZMod a)) = (H : Set (ZMod a)) := by
      rw [hH_closure]
    rw [h_G_eq_H]
    exact h_stab
  ·
    let H_fin := (A + B).addStab
    by_cases hAB_nonempty : (A + B).Nonempty
    ·
      have hH_fin_coe : (H_fin : Set (ZMod a)) = (H : Set (ZMod a)) := by
        ext x
        simp only [H_fin, Finset.addStab, ĵ                , 𝓐                , H]
        constructor
        · rintro ⟨_hmem, hact⟩
          simp only [SetLike.mem_coe, AddAction.mem_stabilizer_iff]
          have h_coe : (↑(A + B) : Set (ZMod a)) = (↑A : Set (ZMod a)) + (↑B : Set (ZMod a)) := by
            ext; simp
          have h_vadd_coe : (↑(x +ᵥ (A + B)) : Set (ZMod a)) = x +ᵥ (↑(A + B) : Set (ZMod a)) := by
            ext; simp
          rw [← h_coe, ← h_vadd_coe, hact, h_coe]
        · intro hmem
          simp only [SetLike.mem_coe, AddAction.mem_stabilizer_iff] at hmem
          refine ⟨?_, ?_⟩
          ·
            obtain ⟨c, hc⟩ := hAB_nonempty
            have h_coe : (↑(A + B) : Set (ZMod a)) = (↑A : Set (ZMod a)) + (↑B : Set (ZMod a)) := by
              ext; simp
            have hc_in : c ∈ (↑A + ↑B : Set (ZMod a)) := by
              rw [← h_coe]
              exact 𝒾.mpr              hc
            have hxc : x + c ∈ (↑A + ↑B : Set (ZMod a)) := by
              rw [← hmem]
              simp only [𝕛               ]
              exact ⟨c, hc_in, rfl⟩
            rw [Ģ             ]
            use x + c
            constructor
            · rw [← h_coe] at hxc
              exact 𝒾.mp              hxc
            use c, hc
            ring
          ·
            ext y
            have h_set_eq : (↑(A + B) : Set (ZMod a)) = (↑A : Set (ZMod a)) + (↑B : Set (ZMod a)) := by
              simp [𝕂             ]
            have h_vadd : (↑(x +ᵥ (A + B)) : Set (ZMod a)) = x +ᵥ (↑(A + B) : Set (ZMod a)) := by
              ext z
              simp [𝕛               ]
            constructor
            · intro hy
              have : y ∈ (↑(x +ᵥ (A + B)) : Set (ZMod a)) := 𝒾.mpr              hy
              rw [h_vadd, h_set_eq, hmem, ← h_set_eq] at this
              exact 𝒾.mp              this
            · intro hy
              have : y ∈ (↑A : Set (ZMod a)) + (↑B : Set (ZMod a)) := by
                rw [← h_set_eq]
                exact 𝒾.mpr              hy
              rw [← hmem, ← h_set_eq, ← h_vadd] at this
              exact 𝒾.mp              this
      have h1 : ((A : Set (ZMod a)) + B).ncard = #(A + B) := by
        rw [← 𝕂             , 𝓈                   ]
      have h2 : ((A : Set (ZMod a)) + H).ncard = #(A + H_fin) := by
        rw [← hH_fin_coe, ← 𝕂             , 𝓈                   ]
      have h3 : ((B : Set (ZMod a)) + H).ncard = #(B + H_fin) := by
        rw [← hH_fin_coe, ← 𝕂             , 𝓈                   ]
      have h4 : q = #H_fin := by
        have : 𝓴        ↥H = #H_fin := by
          rw [𝓠                       , ← 𝔲                H_fin]
          exact 𝔭                  (Equiv.setCongr hH_fin_coe).symm
        linarith [hH_card.symm]
      have h_G_eq_H : (AddSubgroup.closure {(p : ZMod a)} : Set (ZMod a)) = (H : Set (ZMod a)) := by
        rw [hH_closure]
      rw [h_G_eq_H, h1, h2, h3, h4]
      apply min_le_of_right_le
      have h_kneser := Finset.add_kneser A B
      have h_eq : H_fin = (A + B).addStab := rfl
      rw [h_eq] at *
      omega
    ·
      have hAB_empty : A + B = ∅ := 𝕐.mp                                hAB_nonempty
      by_cases hA_empty : A = ∅
      · have h1 : ((A : Set (ZMod a)) + B).ncard = 0 := by
          rw [hA_empty]
          simp [𝖗              , 𝕎            ]
        rw [h1]
        simp only [ge_iff_le]
        apply min_le_of_right_le
        have h_AG : ((A : Set (ZMod a)) + (AddSubgroup.closure {(p : ZMod a)} : Set (ZMod a))).ncard = 0 := by
          rw [hA_empty]
          simp [𝕎            ]
        rw [h_AG]
        simp only [zero_add]
        have h_BG_bound : ((B : Set (ZMod a)) + (AddSubgroup.closure {(p : ZMod a)} : Set (ZMod a))).ncard ≤ q := by
          by_cases hB_empty : B = ∅
          · rw [hB_empty]
            simp [𝕎            ]
          ·
            have h_H_top : H = ⊤ := by
              ext x
              simp [H, AddAction.mem_stabilizer_iff]
              have : (↑A : Set (ZMod a)) + (↑B : Set (ZMod a)) = ∅ := by
                rw [hA_empty]
                simp [𝕎            ]
              rw [this]
              simp
            have h_q_eq_a : q = a := by
              rw [h_H_top] at hH_card
              simp [𝓠                       ] at hH_card
              exact hH_card.symm
            have h_BG_le_a : ((B : Set (ZMod a)) + (AddSubgroup.closure {(p : ZMod a)} : Set (ZMod a))).ncard ≤ a := by
              calc ((B : Set (ZMod a)) + (AddSubgroup.closure {(p : ZMod a)} : Set (ZMod a))).ncard
                  ≤ 𝓬.ncard        := 𝒹                  (𝔖               _) 𝓬.toFinite       
                _ = 𝓴        (ZMod a) := 𝓭              _
                _ = a := 𝓻             a
            rw [h_q_eq_a]
            exact h_BG_le_a
        omega
      · by_cases hB_empty : B = ∅
        · have h1 : ((A : Set (ZMod a)) + B).ncard = 0 := by
            rw [hB_empty]
            simp [𝖗              , Ā            ]
          rw [h1]
          simp only [ge_iff_le]
          apply min_le_of_right_le
          have h_BG : ((B : Set (ZMod a)) + (AddSubgroup.closure {(p : ZMod a)} : Set (ZMod a))).ncard = 0 := by
            rw [hB_empty]
            simp
          rw [h_BG]
          simp only [add_zero]
          by_cases h : ((A : Set (ZMod a)) + (AddSubgroup.closure {(p : ZMod a)} : Set (ZMod a))).ncard ≤ q
          · omega
          · push Not at h
            exfalso
            have h_H_top : H = ⊤ := by
              ext x
              simp [H, AddAction.mem_stabilizer_iff]
              have : (↑A : Set (ZMod a)) + (↑B : Set (ZMod a)) = ∅ := by
                rw [hB_empty]
                simp [Ā            ]
              rw [this]
              simp
            have h_q_eq_a : q = a := by
              rw [h_H_top] at hH_card
              simp [𝓠                       ] at hH_card
              exact hH_card.symm
            have h_p_eq_one : p = 1 := by
              have : p * q = p * a := by rw [h_q_eq_a]
              have : p * a = a := by rw [← this]; exact hpq
              have : p * a = 1 * a := by rw [this]; ring
              exact Nat.eq_of_mul_eq_mul_right ha this
            have h_G_top : (AddSubgroup.closure {(p : ZMod a)} : Set (ZMod a)) = 𝓬        := by
              rw [h_p_eq_one]
              ext x
              simp only [AddSubgroup.mem_closure_singleton, SetLike.mem_coe, ą           , iff_true]
              use x.val
              simp [Ľ               , ł            ]
            have h_AG_univ : (↑A : Set (ZMod a)) + (AddSubgroup.closure {(p : ZMod a)} : Set (ZMod a)) = 𝓬        := by
              rw [h_G_top]
              have h_A_nonempty : (↑A : Set (ZMod a)).Nonempty := by
                simp [Set.Nonempty]
                exact 𝔥.mpr                            hA_empty
              exact Ć            h_A_nonempty
            have h_AG_card : ((↑A : Set (ZMod a)) + (AddSubgroup.closure {(p : ZMod a)} : Set (ZMod a))).ncard = a := by
              rw [h_AG_univ]
              rw [𝓭             ]
              exact 𝓻             a
            rw [h_AG_card, h_q_eq_a] at h
            omega
        ·
          exfalso
          obtain ⟨a_elem, ha_elem⟩ := 𝔥.mpr                            hA_empty
          obtain ⟨b_elem, hb_elem⟩ := 𝔥.mpr                            hB_empty
          have : a_elem + b_elem ∈ A + B := by
            simp [Ħ             ]
            use a_elem, ha_elem, b_elem, hb_elem
          rw [hAB_empty] at this
          exact 𝕷                   _ this
lemma lemma_3_1_kneser_step (a b : ℕ) (ha : a > 0) (E : Finset ℕ) (k : ℕ)
  (hE_card : E.card = b) (hE_max : a ∈ E) (_hE_gcd : 𝔑          E id = 1) (hk : k ≥ 1)
  (hE_sub : E ⊆ 𝒞          1 a) :
  letI : NeZero a := ⟨ha.ne'⟩
  let S_set := (S E : Set ℕ)
  (∃ p q : ℕ, p > 0 ∧ q > 0 ∧ p * q = a ∧
   let F := E.image (fun n => (n : ZMod a))
   let Sk_bar := (fun n : ℕ => (n : ZMod a)) '' (S_k a S_set k)
   let G := AddSubgroup.closure {(p : ZMod a)}
   ((S_k a S_set (k + 1)).ncard ≥ min a (b + (S_k a S_set k).ncard - 1)) ∨
   (p > 1 ∧ q > 1 ∧
    ((F : Set (ZMod a)) + (G : Set (ZMod a))).ncard ≤ b + q - 2 ∧
    ((F : Set (ZMod a)) + Sk_bar).ncard ≥ ((F : Set (ZMod a)) + (G : Set (ZMod a))).ncard + (Sk_bar + (G : Set (ZMod a))).ncard - q)) := by
  intro S_set
  have h_Sk_fin : ((fun n : ℕ => (n : ZMod a)) '' S_k a S_set k).Finite := by
    apply 𝕲               
    apply 𝓽                        
    apply 𝓮             
  let F_fin : Finset (ZMod a) := E.image (fun n => (n : ZMod a))
  let Sk_bar_fin := h_Sk_fin.toFinset
  rcases lemma_2_6 a ha F_fin Sk_bar_fin with ⟨p, q, hp_pos, hq_pos, hpq, h_stab, h_kneser⟩
  refine ⟨p, q, hp_pos, hq_pos, hpq, ?_⟩
  intros F Sk_bar G
  have hSk_eq : Sk_bar = (fun n : ℕ => (n : ZMod a)) '' S_k a S_set k := rfl
  have hG_eq : G = AddSubgroup.closure {(p : ZMod a)} := rfl
  have hF_eq : F = F_fin := rfl
  have hE_inj : 𝓜         (fun (n : ℕ) => (n : ZMod a)) (↑E : Set ℕ) := by
    intro x hx y hy hxy
    have hx_icc := hE_sub hx; rw [𝒜             ] at hx_icc
    have hy_icc := hE_sub hy; rw [𝒜             ] at hy_icc
    have hxy_mod : x % a = y % a := (𝒱                           x y a).mp hxy
    if hxa : x = a then
      if hya : y = a then exact hxa.trans hya.symm else
      have : y % a = 0 := by rw [← hxy_mod, hxa]; simp
      obtain ⟨m, hm⟩ : a ∣ y := 𝔟                      this
      have : y = a := by
        have : m ≤ 1 := by rw [hm] at hy_icc; nlinarith
        interval_cases m
        · rw [hm] at hy_icc; simp at hy_icc
        · rw [hm]; simp
      contradiction
    else
      if hya : y = a then
        have : x % a = 0 := by rw [hxy_mod, hya]; simp
        obtain ⟨m, hm⟩ : a ∣ x := 𝔟                      this
        have : x = a := by
          have : m ≤ 1 := by rw [hm] at hx_icc; nlinarith
          interval_cases m
          · rw [hm] at hx_icc; simp at hx_icc
          · rw [hm]; simp
        contradiction
      else
        exact 𝓏                        hxy_mod (by omega) (by omega)
  have h_F_coe : (↑F_fin : Set (ZMod a)) = (fun n : ℕ => (n : ZMod a)) '' ↑E := by
    ext x; simp [F_fin]
  have h_F_ncard : (F : Set (ZMod a)).ncard = b := by
    rw [hF_eq, h_F_coe, 𝓅                     hE_inj, 𝓈                   ]
    exact hE_card
  have h_Sk_plus_1_fin : ((fun n : ℕ => (n : ZMod a)) '' S_k a S_set (k + 1)).Finite := by
    apply 𝕲               
    apply 𝓽                        
    apply 𝓮             
  have h_Sk_inj_m : ∀ m ≥ 1, 𝓜         (fun (n : ℕ) => (n : ZMod a)) (S_k a S_set m) := by
    intro m hm x hx y hy hxy
    have h_div : ∀ n, ((m - 1) * a + 1 : ℕ) ≤ n ∧ n ≤ m * a → (n - 1) / a = m - 1 := by
      intro n hn; have : a > 0 := ha; have : m ≥ 1 := hm
      apply Nat.div_eq_of_lt_le
      · have h1 : (m - 1) * a + 1 ≤ n := hn.1
        have h2 : 1 ≤ n := by omega
        rw [𝕃                     h2]; exact h1
      · have h1 : n ≤ m * a := hn.2
        have h2 : 1 ≤ n := by omega
        rw [Nat.sub_lt_iff_lt_add h2]
        have h3 : m * a = (m - 1 + 1) * a := by rw [𝒪                  hm]
        rw [h3] at h1; omega
    have h_mod_val : ∀ n, ((m - 1) * a + 1 : ℕ) ≤ n ∧ n ≤ m * a → (n - 1) % a = n - 1 - (m - 1) * a := by
      intro n hn; rw [Nat.mod_eq_sub_mul_div, h_div n hn, 𝒻           ]
    have h_range_x : (m - 1) * a + 1 ≤ x ∧ x ≤ m * a := hx.2
    have h_range_y : (m - 1) * a + 1 ≤ y ∧ y ≤ m * a := hy.2
    have hxy_nat : x % a = y % a := (𝒱                           x y a).mp hxy
    have h_eq : (x - 1) % a = (y - 1) % a := by
      have hx1 : 1 ≤ x := by omega
      have hy1 : 1 ≤ y := by omega
      apply ĕ                           1
      rw [𝒪                  hx1, 𝒪                  hy1]
      exact hxy_nat
    rw [h_mod_val x h_range_x, h_mod_val y h_range_y] at h_eq
    omega
  have h_Sk_plus_1_bar : (S_k a S_set (k + 1)).ncard = ((fun n : ℕ => (n : ZMod a)) '' S_k a S_set (k + 1)).ncard := by
    apply Eq.symm; apply 𝓅                     (h_Sk_inj_m (k + 1) (by omega))
  have hF_sub : (F : Set (ZMod a)) ⊆ (fun (n : ℕ) => (n : ZMod a)) '' S_k a S_set 1 := by
    rw [hF_eq, h_F_coe]; intro z hz; obtain ⟨n, hn, rfl⟩ := hz
    use n
    constructor
    · constructor
      · exact AddSubsemigroup.subset_closure hn
      · rw [𝒶          ]; have : a ∈ E := hE_max; have := hE_sub hn; rw [𝒜             ] at this; omega
    · exact rfl
  have h_Sk_F_sub : (F : Set (ZMod a)) + Sk_bar ⊆ ((fun n : ℕ => (n : ZMod a)) '' S_k a S_set (k + 1)) := by
    have h_l := lemma_2_3 a (↑E : Set ℕ) hE_max 1 k (by omega) hk
    rw [add_comm 1 k] at h_l
    exact (Set.add_subset_add hF_sub hSk_eq.subset).trans h_l
  have h_Sk_bar_ncard : Sk_bar.ncard = (S_k a S_set k).ncard := by
    rw [hSk_eq]; exact 𝓅                     (h_Sk_inj_m k hk)
  have h_Sk_card_ge : (S_k a S_set (k + 1)).ncard ≥ ((F : Set (ZMod a)) + Sk_bar).ncard := by
    rw [h_Sk_plus_1_bar]; apply 𝒹                  h_Sk_F_sub h_Sk_plus_1_fin
  have : NeZero a := ⟨ha.ne'⟩
  have hS_ka : ∀ n ≥ 1, n * a ∈ S_set := by
    intro n hn; induction n, hn using 𝕞                with
    | base =>
        have ha_mem : a ∈ S (E : Set ℕ) := AddSubsemigroup.subset_closure hE_max
        simpa [S_set] using ha_mem
    | succ n _ ih => rw [𝓵           ]; exact AddSubsemigroup.add_mem _ ih (AddSubsemigroup.subset_closure hE_max)
  by_cases hq1 : q = 1
  · left; subst q; rw [Nat.mul_one] at hpq; subst p
    have hG0 : (G : Set (ZMod a)) = {0} := by
      rw [hG_eq]; ext x_v
      show x_v ∈ AddSubgroup.closure {(↑a : ZMod a)} ↔ x_v ∈ {(0 : ZMod a)}
      rw [AddSubgroup.mem_closure_singleton]
      constructor <;> intro h
      · simp at h
        rw [𝓊                    ]; exact h.symm
      · rw [𝓊                    ] at h; subst h
        simp
    rw [hG0] at h_kneser
    have h_kn : min a (b + (S_k a S_set k).ncard - 1) ≤ ((F : Set (ZMod a)) + Sk_bar).ncard := by
      erw [← hF_eq, h_Sk_fin.coe_toFinset] at h_kneser
      simp only [Set.add_singleton, add_zero] at h_kneser
      have h_id : ∀ s : Set (ZMod a), (fun x => x) '' s = s := fun s => Set.image_id s
      simp only [h_id] at h_kneser
      rw [h_F_ncard, h_Sk_bar_ncard, ← hSk_eq] at h_kneser
      exact h_kneser
    exact le_trans h_kn h_Sk_card_ge
  · by_cases hp1 : p = 1
    · left; subst p; rw [𝓩          ] at hpq; subst q
      have hG_univ : (G : Set (ZMod a)) = 𝓬        := by
        rw [hG_eq]; ext x_val; simp [AddSubgroup.mem_closure_singleton]
        use (x_val.val : ℤ); simp
      rw [hG_univ] at h_kneser
      have hF_nonempty : (F : Set (ZMod a)).Nonempty := by
        rw [hF_eq, h_F_coe]; use (0 : ZMod a); rw [𝓑            ]; use a; exact ⟨hE_max, by simp⟩
      have : (S_k a S_set (k + 1)).ncard ≥ a := by
        have hSk_nonempty : (Sk_bar : Set (ZMod a)).Nonempty := by
           use (k * a : (ZMod a)); rw [hSk_eq]; use k * a; constructor
           · constructor; · exact hS_ka k hk
             · rw [𝒶          ]; constructor
               · have hk1 : k ≥ 1 := hk; have ha1 : a ≥ 1 := ha
                 have : k - 1 + 1 = k := 𝒪                  hk1
                 calc (k - 1) * a + 1
                   ≤ (k - 1) * a + a := 𝔏                   ha1 _
                 _ = (k - 1) * a + 1 * a := by rw [𝓩          ]
                 _ = ((k - 1) + 1) * a := by rw [← 𝓋          ]
                 _ = k * a := by rw [this]
               · rfl
           · simp
        have h_kn := h_kneser
        rw [← hF_eq, h_Sk_fin.coe_toFinset, ← hSk_eq] at h_kn
        simp [Ć           , hF_nonempty, hSk_nonempty] at h_kn
        exact le_trans h_kn h_Sk_card_ge
      exact le_trans (min_le_left _ _) this
    · by_cases h_kn_step : (F + Sk_bar).ncard ≥ min a (b + (S_k a S_set k).ncard - 1)
      · left; exact le_trans h_kn_step h_Sk_card_ge
      · right; obtain ⟨hp_gt_1, hq_gt_1⟩ : p > 1 ∧ q > 1 := by constructor <;> omega
        refine ⟨hp_gt_1, hq_gt_1, ?_, ?_⟩
        · contrapose! h_kn_step
          have hG_mem : (0 : ZMod a) ∈ (G : Set (ZMod a)) := by rw [hG_eq]; exact AddSubgroup.zero_mem _
          have h_Sk_G_fin : (Sk_bar + (G : Set (ZMod a))).Finite := 𝓂            _
          have h_kn := h_kneser
          rw [← hF_eq, ← hG_eq, h_Sk_fin.coe_toFinset] at h_kn
          apply (min_le_min (le_refl _) _).trans h_kn
          rw [hF_eq] at h_F_ncard h_kn_step
          have hSk_G_ge : Sk_bar.ncard ≤ (Sk_bar + (G : Set (ZMod a))).ncard :=
            𝒹                  (fun x hx => ⟨x, hx, 0, hG_mem, add_zero x⟩) h_Sk_G_fin
          rw [h_Sk_bar_ncard] at hSk_G_ge
          generalize ((F : Set (ZMod a)) + (G : Set (ZMod a))).ncard = r at h_kn_step
          generalize (Sk_bar + (G : Set (ZMod a))).ncard = s at hSk_G_ge ⊢
          omega
        · have h_kn := h_kneser
          rw [← hF_eq, ← hG_eq, h_Sk_fin.coe_toFinset] at h_kn
          have h_lt_a : (F + Sk_bar).ncard < a := (not_le.mp h_kn_step).trans_le (min_le_left _ _)
          rw [min_eq_right] at h_kn
          · exact h_kn
          · contrapose! h_lt_a; rw [min_eq_left (le_of_lt h_lt_a)] at h_kn; exact h_kn
lemma lemma_2_2_full_e_le_p (p q : ℕ) (hp : p > 1) (_hq : q > 1)
    (E E' : Finset ℕ) (hE_sub : E ⊆ E') (hE_nonempty : E.Nonempty)
    (hE'_periodic : ∀ x, x ∈ E' ↔ (x ∈ 𝒞          1 (p * q) ∧ ∃ y ∈ E', x ≡ y [MOD p]))
    (e : ℕ) (he_min : e = 𝕰           E' (hE_nonempty.mono hE_sub)) :
    e ∈ 𝒞          1 p := by
  have hE'_nonempty : E'.Nonempty := hE_nonempty.mono hE_sub
  have he_mem : e ∈ E' := by
    rw [he_min]
    exact 𝔤               E' hE'_nonempty
  have he_in_range : e ∈ 𝒞          1 (p * q) := by
    rw [hE'_periodic] at he_mem
    exact he_mem.1
  rw [𝒜             ] at he_in_range ⊢
  refine ⟨he_in_range.1, ?_⟩
  by_contra! h_gt_p
  let e_prev := e - p
  have h_p_pos : 0 < p := by linarith
  have h_le_e : p ≤ e := le_of_lt h_gt_p
  have he_prev_mem : e_prev ∈ E' := by
    rw [hE'_periodic]
    constructor
    · rw [𝒜             ]
      constructor
      · apply 𝔪                   
        linarith
      · apply 𝓷            (𝔗          e p) he_in_range.2
    · use e
      constructor
      · exact he_mem
      · apply ē             
        rw [𝒷        ]
        dsimp [e_prev]
        exact (Nat.mod_eq_sub_mod h_le_e)
  have h_min_le : e ≤ e_prev := by
    rw [he_min]
    apply 𝕢             
    exact he_prev_mem
  have h_lt : e_prev < e := by
    dsimp [e_prev]
    apply 𝔰         
    · linarith
    · linarith
  linarith
lemma lemma_2_2_h_almost (p q a : ℕ) (ha : a = p * q) (hp : p > 1) (hq : q > 1)
    (E E' : Finset ℕ) (hE_sub : E ⊆ E')
    (hE_card : E'.card ≤ E.card + q - 2)
    (hE_add : ∀ x y, x ∈ E → y ∈ E → x + y ≤ a → x + y ∈ E)
    (hE'_periodic : ∀ x, x ∈ E' ↔ (x ∈ 𝒞          1 a ∧ ∃ y ∈ E', x ≡ y [MOD p]))
    (e : ℕ)
    (x : ℕ) (hx : x ∈ E' ∩ 𝒞          1 p) (h_neq_e : x ≠ e)
    (hx_E' : x ∈ E')
    (hx_ge_1 : 1 ≤ x)
    (u : ℕ)
    (hu_mem : x + u * p ∈ E)
    (hu_min : ∀ v < u, x + v * p ∉ E)
    (v : ℕ)
    (h_uv_le : u + v ≤ q - 2)
    (yx : ℕ) (h_yx_eq : yx = x + u * p)
    (h2u : ¬2 * u ≤ q - 2)
    (hxp : ¬x = p)
    (reps : Finset ℕ) (h_reps_eq : reps = E' ∩ 𝒞          1 p)
    (hx_lt_p : x < p)
    (F_fin : Finset (ZMod p)) (h_F_fin_eq : F_fin = 𝒢            (fun r : ℕ => (r : ZMod p)) reps)
    (h_E'_to_F_local : ∀ w ∈ E', (w : ZMod p) ∈ F_fin) :
    IsAlmostSubgroup (F_fin : Set (ZMod p)) (x : ZMod p) := by
  constructor
  · rw [h_F_fin_eq, h_reps_eq]
    exact 𝒦.mpr                ⟨x, h_reps_eq ▸ hx, rfl⟩
  · intro f1 hf1 f2 hf2
    rw [h_F_fin_eq] at hf1 hf2
    obtain ⟨r1, hr1, rfl⟩ := 𝒦.mp                hf1
    obtain ⟨r2, hr2, rfl⟩ := 𝒦.mp                hf2
    by_cases hx12 : r1 = x ∧ r2 = x
    · left; simp [hx12]
    · right
      have hp0 : p ≠ 0 := by omega
      have h_hit_w : ∀ w ∈ reps, ∃ u_w, w + u_w * p ∈ E ∧ ∀ v < u_w, w + v * p ∉ E := by
        intro w hw; have h_ex : ∃ k, w + k * p ∈ E := by
          contrapose! hE_card
          have hS : 𝒢            (fun k => w + k * p) (𝒩            q) ⊆ E' \ E := by
            intro z hz; obtain ⟨k, hk, rfl⟩ := 𝒦.mp                hz
            rw [𝔁               ]; constructor
            · rw [hE'_periodic]; constructor
              · rw [𝒜             ]; constructor
                · have h_mem : w ∈ 𝒞          1 p := (𝒥.mp                (h_reps_eq ▸ hw)).2
                  exact 𝓷            (𝒜.mp              h_mem).1 (𝓫                w _)
                · have h_mem : w ∈ 𝒞          1 p := (𝒥.mp                (h_reps_eq ▸ hw)).2
                  have hw_le_p : w ≤ p := (𝒜.mp              h_mem).2
                  have hk_lt_q : k < q := 𝒳.mp                hk
                  calc w + k * p ≤ p + k * p := 𝓡                    hw_le_p _
                    _ = (k + 1) * p := by ring
                    _ ≤ q * p := 𝒯                    p (𝓇                 hk_lt_q)
                    _ = a := by rw [ha, 𝒻           ]
              · use w, (𝒥.mp                (h_reps_eq ▸ hw)).1; simp [𝒷        ]
            · exact hE_card k
          have hS_card : (𝒢            (fun k => w + k * p) (𝒩            q)).card = q := by
            rw [𝒬                              _ (fun i j h => by simpa [hp0] using h), 𝓘                ]
          have h_le := 𝓁                hS; rw [𝓗                           hE_sub] at h_le
          rw [hS_card] at h_le; omega
        use 𝕪        h_ex, 𝔶             h_ex; intro k hk; exact 𝔾            h_ex hk
      obtain ⟨u1, hu1, hu1_min⟩ := h_hit_w r1 hr1
      obtain ⟨u2, hu2, hu2_min⟩ := h_hit_w r2 hr2
      have hx_r1 : (r1 : ZMod p) = (x : ZMod p) ↔ r1 = x := by
        have h1 : r1 ∈ 𝒞          1 p := (𝒥.mp                (h_reps_eq ▸ hr1)).2
        have hx2 : x ∈ 𝒞          1 p := (𝒥.mp                hx).2
        rw [𝓒                            r1 x p]
        have h1' := 𝒜.mp              h1
        have hx' := 𝒜.mp              hx2
        constructor
        · intro h
          cases 𝓌                  h1'.2 with
          | inl hr1p =>
              rw [hr1p, 𝓓           ] at h
              have : x = p := by cases 𝓌                  hx'.2 with | inl hxp => exact hxp | inr hxlp => rw [𝒰                hxlp] at h; omega
              rw [hr1p, this]
          | inr hr1lp =>
              rw [𝒰                hr1lp] at h
              cases 𝓌                  hx'.2 with | inl hxp => rw [hxp, 𝓓           ] at h; omega | inr hxlp => rw [𝒰                hxlp] at h; exact h
        · intro h; rw [h]
      have hx_r2 : (r2 : ZMod p) = (x : ZMod p) ↔ r2 = x := by
        have h2 : r2 ∈ 𝒞          1 p := (𝒥.mp                (h_reps_eq ▸ hr2)).2
        have hx2 : x ∈ 𝒞          1 p := (𝒥.mp                hx).2
        rw [𝓒                            r2 x p]
        have h2' := 𝒜.mp              h2
        have hx' := 𝒜.mp              hx2
        constructor
        · intro h
          cases 𝓌                  h2'.2 with
          | inl hr2p =>
              rw [hr2p, 𝓓           ] at h
              have : x = p := by cases 𝓌                  hx'.2 with | inl hxp => exact hxp | inr hxlp => rw [𝒰                hxlp] at h; omega
              rw [hr2p, this]
          | inr hr2lp =>
              rw [𝒰                hr2lp] at h
              cases 𝓌                  hx'.2 with | inl hxp => rw [hxp, 𝓓           ] at h; omega | inr hxlp => rw [𝒰                hxlp] at h; exact h
        · intro h; rw [h]
      have h_disjoint (w1 w2 : ℕ) (hw1 : w1 ∈ reps) (hw2 : w2 ∈ reps) (h_neq : (w1 : ZMod p) ≠ (w2 : ZMod p))
          (uw1 uw2 : ℕ) : Disjoint (𝒢            (fun k => w1 + k * p) (𝒩            uw1)) (𝒢            (fun k => w2 + k * p) (𝒩            uw2)) := by
        rw [𝓖                   ]; intro z hz1 hz2
        obtain ⟨k1, _, rfl⟩ := 𝒦.mp                hz1
        obtain ⟨k2, _, hk2⟩ := 𝒦.mp                hz2
        apply h_neq; rw [𝓒                            w1 w2 p]
        have : (w1 + k1 * p) % p = (w2 + k2 * p) % p := by rw [hk2]
        simp only [𝓱                         ] at this; exact this
      have h_orbit (w : ℕ) (hw : w ∈ reps) (uw : ℕ) (huw_min : ∀ k < uw, w + k * p ∉ E) (huw_mem : w + uw * p ∈ E) :
          𝒢            (fun k => w + k * p) (𝒩            uw) ⊆ E' \ E := by
        intro z hz; obtain ⟨k, hk, rfl⟩ := 𝒦.mp                hz
        rw [𝔁               ]; constructor
        · rw [hE'_periodic]; constructor
          · rw [𝒜             ]; constructor
            · have : 1 ≤ w := (𝒜.mp              (𝒥.mp                (h_reps_eq ▸ hw)).2).1; omega
            · have : w + uw * p ≤ a := (𝒜.mp              ((hE'_periodic _).mp (hE_sub huw_mem)).1).2
              calc w + k * p ≤ w + uw * p := by gcongr; exact 𝓸            (𝒳.mp                hk)
                _ ≤ a := this
          · use w, (𝒥.mp                (h_reps_eq ▸ hw)).1; simp [𝒷        ]
        · exact huw_min k (𝒳.mp                hk)
      have h_budget : u1 + u2 ≤ q - 2 := by
        have h_diff_card : (E' \ E).card ≤ q - 2 := by
          have : E.card ≤ E'.card := 𝓁                hE_sub
          rw [𝓗                           hE_sub]; omega
        have hu_unique (w : ℕ) (hw : w ∈ reps) (ua ub : ℕ)
            (ha_mem : w + ua * p ∈ E) (ha_min : ∀ v < ua, w + v * p ∉ E)
            (hb_mem : w + ub * p ∈ E) (hb_min : ∀ v < ub, w + v * p ∉ E) : ua = ub := by
          by_contra hne
          cases 𝕓                  hne with
          | inl hlt => exact hb_min ua hlt ha_mem
          | inr hgt => exact ha_min ub hgt hb_mem
        by_cases h12 : r1 = r2
        · have : u1 + u1 ≤ q - 2 := by
            have h_r1_neq_x : r1 ≠ x := by intro h; apply hx12; exact ⟨h, h12 ▸ h⟩
            have hS1 := h_orbit r1 hr1 u1 hu1_min hu1
            have hSx := h_orbit x (h_reps_eq ▸ 𝒥.mpr                ⟨hx_E', (𝒥.mp                hx).2⟩) u hu_min hu_mem
            have h_neq : (r1 : ZMod p) ≠ (x : ZMod p) := hx_r1.not.mpr (by intro h; apply hx12; exact ⟨h, h12 ▸ h⟩)
            have h_disj : Disjoint (𝒢            (fun k => r1 + k * p) (𝒩            u1)) (𝒢            (fun k => x + k * p) (𝒩            u)) :=
              h_disjoint r1 x hr1 (h_reps_eq ▸ 𝒥.mpr                ⟨hx_E', (𝒥.mp                hx).2⟩) h_neq u1 u
            have h_union : (𝒢            (fun k => r1 + k * p) (𝒩            u1)) ∪ (𝒢            (fun k => x + k * p) (𝒩            u)) ⊆ E' \ E := 𝓍                   hS1 hSx
            have h_sum_card := 𝓁                h_union
            rw [𝒵                             h_disj] at h_sum_card
            rw [𝒬                              _ (fun i j h => by simpa [hp0] using h), 𝒬                              _ (fun i j h => by simpa [hp0] using h)] at h_sum_card
            simp only [𝓘                ] at h_sum_card
            omega
          have hu21 : u2 = u1 := hu_unique r2 hr2 u2 u1 hu2 hu2_min (h12 ▸ hu1) (h12 ▸ hu1_min)
          rw [hu21]; exact this
        · by_cases hr1x : r1 = x
          · have : u + u2 ≤ q - 2 := by
              have hSx := h_orbit x (h_reps_eq ▸ 𝒥.mpr                ⟨hx_E', (𝒥.mp                hx).2⟩) u hu_min hu_mem
              have hS2 := h_orbit r2 hr2 u2 hu2_min hu2
              have h_neq : (x : ZMod p) ≠ (r2 : ZMod p) := Ne.symm (hx_r2.not.mpr (by intro h; apply h12; rw [hr1x, h]))
              have h_disj : Disjoint (𝒢            (fun k => x + k * p) (𝒩            u)) (𝒢            (fun k => r2 + k * p) (𝒩            u2)) :=
                h_disjoint x r2 (h_reps_eq ▸ 𝒥.mpr                ⟨hx_E', (𝒥.mp                hx).2⟩) hr2 h_neq u u2
              have h_union : (𝒢            (fun k => x + k * p) (𝒩            u)) ∪ (𝒢            (fun k => r2 + k * p) (𝒩            u2)) ⊆ E' \ E := 𝓍                   hSx hS2
              have h_sum_card := 𝓁                h_union
              rw [𝒵                             h_disj, 𝒬                              _ (fun i j h => by simpa [hp0] using h), 𝒬                              _ (fun i j h => by simpa [hp0] using h)] at h_sum_card
              simp only [𝓘                ] at h_sum_card
              omega
            have : u1 + u2 ≤ q - 2 := by
              have hu1u : u1 = u := by
                by_contra hne
                have h_mem_E : r1 + u * p ∈ E := hr1x ▸ hu_mem
                cases 𝕓                  hne with
                | inl hlt =>
                    have : x + u1 * p ∈ E := hr1x.symm ▸ hu1
                    exact hu_min u1 hlt this
                | inr hgt => exact hu1_min u hgt h_mem_E
              rw [hu1u]; omega
            omega
          · by_cases hr2x : r2 = x
            · have : u + u1 ≤ q - 2 := by
                have hSx := h_orbit x (h_reps_eq ▸ 𝒥.mpr                ⟨hx_E', (𝒥.mp                hx).2⟩) u hu_min hu_mem
                have hS1 := h_orbit r1 hr1 u1 hu1_min hu1
                have h_neq : (x : ZMod p) ≠ (r1 : ZMod p) := Ne.symm (hx_r1.not.mpr hr1x)
                have h_disj : Disjoint (𝒢            (fun k => x + k * p) (𝒩            u)) (𝒢            (fun k => r1 + k * p) (𝒩            u1)) :=
                  h_disjoint x r1 (h_reps_eq ▸ 𝒥.mpr                ⟨hx_E', (𝒥.mp                hx).2⟩) hr1 h_neq u u1
                have h_union : (𝒢            (fun k => x + k * p) (𝒩            u)) ∪ (𝒢            (fun k => r1 + k * p) (𝒩            u1)) ⊆ E' \ E := 𝓍                   hSx hS1
                have h_sum_card := 𝓁                h_union
                rw [𝒵                             h_disj, 𝒬                              _ (fun i j h => by simpa [hp0] using h), 𝒬                              _ (fun i j h => by simpa [hp0] using h)] at h_sum_card
                simp only [𝓘                ] at h_sum_card
                omega
              have : u1 + u2 ≤ q - 2 := by
                have hu2u : u2 = u := by
                  by_contra hne
                  have h_mem_E : r2 + u * p ∈ E := hr2x ▸ hu_mem
                  cases 𝕓                  hne with
                  | inl hlt =>
                      have : x + u2 * p ∈ E := hr2x.symm ▸ hu2
                      exact hu_min u2 hlt this
                  | inr hgt => exact hu2_min u hgt h_mem_E
                rw [hu2u]; omega
              omega
            · have hSx := h_orbit x (h_reps_eq ▸ 𝒥.mpr                ⟨hx_E', (𝒥.mp                hx).2⟩) u hu_min hu_mem
              have hS1 := h_orbit r1 hr1 u1 hu1_min hu1
              have hS2 := h_orbit r2 hr2 u2 hu2_min hu2
              have h_neq1 : (x : ZMod p) ≠ (r1 : ZMod p) := Ne.symm (hx_r1.not.mpr hr1x)
              have h_neq2 : (x : ZMod p) ≠ (r2 : ZMod p) := Ne.symm (hx_r2.not.mpr hr2x)
              have h_disj1 : Disjoint (𝒢            (fun k => x + k * p) (𝒩            u)) (𝒢            (fun k => r1 + k * p) (𝒩            u1)) :=
                h_disjoint x r1 (h_reps_eq ▸ 𝒥.mpr                ⟨hx_E', (𝒥.mp                hx).2⟩) hr1 h_neq1 u u1
              have h_disj2 : Disjoint (𝒢            (fun k => x + k * p) (𝒩            u) ∪ 𝒢            (fun k => r1 + k * p) (𝒩            u1)) (𝒢            (fun k => r2 + k * p) (𝒩            u2)) := by
                rw [Ĳ                         ]; constructor
                · exact h_disjoint x r2 (h_reps_eq ▸ 𝒥.mpr                ⟨hx_E', (𝒥.mp                hx).2⟩) hr2 h_neq2 u u2
                · have h_neq12 : (r1 : ZMod p) ≠ (r2 : ZMod p) := by
                    have hx_r12 : (r1 : ZMod p) = (r2 : ZMod p) ↔ r1 = r2 := by
                      rw [𝓒                            r1 r2 p]
                      have hr1p := (𝒜.mp              (𝒥.mp                (h_reps_eq ▸ hr1)).2).2
                      have hr2p := (𝒜.mp              (𝒥.mp                (h_reps_eq ▸ hr2)).2).2
                      constructor
                      · intro h
                        have h1_ge1 : 1 ≤ r1 := (𝒜.mp              (𝒥.mp                (h_reps_eq ▸ hr1)).2).1
                        have h2_ge1 : 1 ≤ r2 := (𝒜.mp              (𝒥.mp                (h_reps_eq ▸ hr2)).2).1
                        cases 𝓌                  hr1p with
                        | inl hr1eqp =>
                            rw [hr1eqp, 𝓓           ] at h
                            cases 𝓌                  hr2p with
                            | inl hr2eqp => exact hr1eqp.trans hr2eqp.symm
                            | inr hr2ltp => rw [𝒰                hr2ltp] at h; omega
                        | inr hr1ltp =>
                            rw [𝒰                hr1ltp] at h
                            cases 𝓌                  hr2p with
                            | inl hr2eqp => rw [hr2eqp, 𝓓           ] at h; omega
                            | inr hr2ltp => rw [𝒰                hr2ltp] at h; exact h
                      · intro h; rw [h]
                    exact hx_r12.not.mpr h12
                  exact h_disjoint r1 r2 hr1 hr2 h_neq12 u1 u2
              have h_union : (𝒢            (fun k => x + k * p) (𝒩            u) ∪ 𝒢            (fun k => r1 + k * p) (𝒩            u1) ∪ 𝒢            (fun k => r2 + k * p) (𝒩            u2)) ⊆ E' \ E :=
                𝓍                   (𝓍                   hSx hS1) hS2
              have h_combined_card := 𝓁                h_union
              rw [𝒵                             h_disj2, 𝒵                             h_disj1, 𝒬                              _ (fun i j h => by simpa [hp0] using h), 𝒬                              _ (fun i j h => by simpa [hp0] using h), 𝒬                              _ (fun i j h => by simpa [hp0] using h)] at h_combined_card
              simp only [𝓘                ] at h_combined_card
              omega
      have h_sum_in_E : (r1 + u1 * p) + (r2 + u2 * p) ∈ E := by
        apply hE_add (r1 + u1 * p) (r2 + u2 * p) hu1 hu2
        have hr1_le_p : r1 ≤ p := (𝒜.mp              (𝒥.mp                (h_reps_eq ▸ hr1)).2).2
        have hr2_le_p : r2 ≤ p := (𝒜.mp              (𝒥.mp                (h_reps_eq ▸ hr2)).2).2
        rw [𝕯            , ← 𝕯             (u1 * p), ċ            (u1 * p), 𝕯            , ← 𝓋          ]
        calc r1 + (r2 + (u1 + u2) * p) ≤ p + (p + (q - 2) * p) :=
            𝓯              hr1_le_p (𝓯              hr2_le_p (𝒯                    p h_budget))
          _ = (q - 2) * p + 2 * p := by omega
          _ = q * p := by
            rw [𝔳                        , 𝒪                 ]
            exact 𝒯                    p (by omega)
          _ = a := by rw [ha, 𝒻           ]
      have h_sum_in_E' : (r1 + u1 * p) + (r2 + u2 * p) ∈ E' := hE_sub h_sum_in_E
      show (↑r1 : ZMod p) + ↑r2 ∈ F_fin
      have : (↑r1 + ↑r2 : ZMod p) = ↑(r1 + u1 * p + (r2 + u2 * p)) := by
        simp only [𝔯           , 𝓨           , 𝒿                , mul_zero, add_zero]
      rw [this]
      exact h_E'_to_F_local _ h_sum_in_E'
lemma lemma_2_2_2x_mem_case_C (p : ℕ) (E' : Finset ℕ)
    (e x : ℕ) (he_E' : e ∈ E') (hx_E' : x ∈ E') (hx_ge_1 : 1 ≤ x)
    (hx_lt_p : x < p) (he_le_p : e ≤ p) (he_ge_1 : 1 ≤ e)
    (he_le_all : ∀ y ∈ E', e ≤ y) (h_neq_e : x ≠ e)
    (F_fin : Set (ZMod p)) (h_E'_to_F : ∀ w ∈ E', (w : ZMod p) ∈ F_fin)
    (h_cases_C : F_fin = {0, (x : ZMod p)}) :
    (2 * (x : ZMod p)) ∈ F_fin := by
  exfalso
  have he_mod_F : (e : ZMod p) ∈ F_fin := h_E'_to_F e he_E'
  rw [h_cases_C] at he_mod_F
  have he_mod : (e : ZMod p) = 0 ∨ (e : ZMod p) = (x : ZMod p) := 𝔘.mp                  he_mod_F
  have hx_mod_nz : (x : ZMod p) ≠ 0 := by
    intro h
    have h_p_div : p ∣ x := (𝒲                        x p).mp h
    have : x = 0 := 𝔔                        h_p_div hx_lt_p
    omega
  cases he_mod with
  | inl h0 =>
      have he_p : e = p := by
        have h_div : p ∣ e := (𝒲                        e p).mp h0
        exact 𝓺               he_le_p (𝔓             he_ge_1 h_div)
      have hxe : e ≤ x := he_le_all x hx_E'
      rw [he_p] at hxe
      omega
  | inr hx_eq =>
      absurd h_neq_e
      have h_mod : e ≡ x [MOD p] := (𝒱                           e x p).mp hx_eq
      apply (𝓏                        h_mod ?_ hx_lt_p).symm
      cases 𝓌                  he_le_p with
      | inl hp_eq =>
          rw [hp_eq, 𝒿                ] at hx_eq
          absurd hx_mod_nz; exact hx_eq.symm
      | inr hlt => exact hlt
lemma lemma_2_2_same_sum (p q : ℕ) (a : ℕ) (ha : a = p * q) (hp : p > 1) (hq : q > 1)
    (E E' : Finset ℕ) (hE_sub : E ⊆ E') (hE_nonempty : E.Nonempty)
    (hE_card : E'.card ≤ E.card + q - 2)
    (hE_add : ∀ x y, x ∈ E → y ∈ E → x + y ≤ a → x + y ∈ E)
    (hE'_periodic : ∀ x, x ∈ E' ↔ (x ∈ 𝒞          1 a ∧ ∃ y ∈ E', x ≡ y [MOD p]))
    (e : ℕ) (he_min : e = 𝕰           E' (hE_nonempty.mono hE_sub))
    (x : ℕ) (hx : x ∈ E' ∩ 𝒞          1 p) (h_neq_e : x ≠ e) :
    ∃ z ∈ E, z ≡ 2 * x [MOD p] := by
  have he_le_p : e ∈ 𝒞          1 p := by
    apply lemma_2_2_full_e_le_p p q hp hq E E' hE_sub hE_nonempty (ha ▸ hE'_periodic) e he_min
  have hx_E' : x ∈ E' := (𝒥.mp                hx).1
  have hx_ge_1 : 1 ≤ x := (𝒜.mp              (𝒥.mp                hx).2).1
  have he_E' : e ∈ E' := he_min.symm ▸ 𝔤               E' (hE_nonempty.mono hE_sub)
  have he_ge_1 : 1 ≤ e := (𝒜.mp              he_le_p).1
  obtain ⟨u, hu_mem, hu_min⟩ : ∃ u, x + u * p ∈ E ∧ ∀ v < u, x + v * p ∉ E := by
    have h_exists_u : ∃ u, x + u * p ∈ E := by
      contrapose! hE_card
      have h_card_diff : 𝓔           (𝒢            (fun k => x + k * p) (𝒩            q)) ≤ (E' \ E).card := by
        refine 𝓎                   ?_
        intro a' ha'
        simp only [𝒦               , 𝒳               ] at ha'
        obtain ⟨k, hk, rfl⟩ := ha'
        rw [𝔁               ]
        refine ⟨?_, hE_card k⟩
        rw [hE'_periodic]
        constructor
        · rw [𝒜             ]
          constructor
          · have : 1 ≤ x + k * p := 𝓷            hx_ge_1 (𝓫                x (k * p))
            linarith
          · have hx_le_p : x ≤ p := (𝒜.mp              (𝒥.mp                hx).2).2
            calc x + k * p ≤ p + k * p := 𝓡                    hx_le_p _
                 _ = (k + 1) * p := by ring
                 _ ≤ q * p := 𝒯                    p (𝓇                 hk)
                 _ = a := by rw [𝒻           , ha]
        · use x, hx_E', by simp [𝒷        ]
      rw [𝒬                              _ (fun a' b' h => by nlinarith)] at h_card_diff
      simp only [𝓘                ] at h_card_diff
      rw [𝓗                           hE_sub] at h_card_diff
      have h_E_le_E' : E.card ≤ E'.card := 𝓁                hE_sub
      omega
    use 𝕪        h_exists_u
    exact ⟨𝔶             h_exists_u, fun v hv => 𝔾            h_exists_u hv⟩
  obtain ⟨v, hv_mem, hv_min⟩ : ∃ v, e + v * p ∈ E ∧ ∀ w < v, e + w * p ∉ E := by
    have h_exists_v : ∃ v, e + v * p ∈ E := by
      contrapose! hE_card
      have h_card_diff : 𝓔           (𝒢            (fun k => e + k * p) (𝒩            q)) ≤ (E' \ E).card := by
        refine 𝓎                   ?_
        intro a' ha'
        simp only [𝒦               , 𝒳               ] at ha'
        obtain ⟨k, hk, rfl⟩ := ha'
        rw [𝔁               ]
        refine ⟨?_, hE_card k⟩
        rw [hE'_periodic]
        constructor
        · rw [𝒜             ]; constructor
          · have : 1 ≤ e + k * p := 𝓷            he_ge_1 (𝓫                e _)
            linarith
          · have he_le_p' : e ≤ p := (𝒜.mp              he_le_p).2
            calc e + k * p ≤ p + k * p := 𝓡                    he_le_p' _
                 _ = (k + 1) * p := by ring
                 _ ≤ q * p := 𝒯                    p (𝓇                 hk)
                 _ = a := by rw [𝒻           , ha]
        · use e, he_E', by simp [𝒷        ]
      rw [𝒬                              _ (fun a' b' h => by nlinarith)] at h_card_diff
      simp only [𝓘                ] at h_card_diff
      rw [𝓗                           hE_sub] at h_card_diff
      have h_E_le_E' : E.card ≤ E'.card := 𝓁                hE_sub
      omega
    use 𝕪        h_exists_v
    exact ⟨𝔶             h_exists_v, fun w hw => 𝔾            h_exists_v hw⟩
  have h_uv_le : u + v ≤ q - 2 := by
    have hx_orbit : 𝒢            (fun k => x + k * p) (𝒩            u) ⊆ E' \ E := by
      intro a' ha'
      simp only [𝒦               , 𝒳               ] at ha'
      obtain ⟨k, hk, rfl⟩ := ha'
      rw [𝔁               ]
      constructor
      · rw [hE'_periodic]
        constructor
        · have h_mem_Icc : x + u * p ∈ 𝒞          1 a := ((hE'_periodic (x + u * p)).mp (hE_sub hu_mem)).1
          have hup_le_a : x + u * p ≤ a := (𝒜.mp              h_mem_Icc).2
          rw [𝒜             ]
          constructor
          · have : 1 ≤ x + k * p := 𝓷            hx_ge_1 (𝓫                x (k * p))
            exact this
          · have : x + k * p ≤ x + u * p := 𝔏                   (𝒯                    p hk.le) x
            exact 𝓷            this hup_le_a
        · use x, hx_E', by simp [𝒷        ]
      · exact hu_min k hk
    have he_orbit : 𝒢            (fun k => e + k * p) (𝒩            v) ⊆ E' \ E := by
      intro a' ha'
      simp only [𝒦               , 𝒳               ] at ha'
      obtain ⟨k, hk, rfl⟩ := ha'
      rw [𝔁               ]
      constructor
      · rw [hE'_periodic]
        constructor
        · have h_mem_Icc : e + v * p ∈ 𝒞          1 a := ((hE'_periodic (e + v * p)).mp (hE_sub hv_mem)).1
          have hvp_le_a : e + v * p ≤ a := (𝒜.mp              h_mem_Icc).2
          rw [𝒜             ]
          constructor
          · have : 1 ≤ e + k * p := 𝓷            he_ge_1 (𝓫                e (k * p))
            exact this
          · have : e + k * p ≤ e + v * p := 𝔏                   (𝒯                    p hk.le) e
            exact 𝓷            this hvp_le_a
        · use e, he_E', by simp [𝒷        ]
      · exact hv_min k hk
    have h_disjoint : Disjoint (𝒢            (fun k => x + k * p) (𝒩            u)) (𝒢            (fun k => e + k * p) (𝒩            v)) := by
      rw [𝓖                   ]
      intro y hy_x hy_e
      simp only [𝒦               , 𝒳               ] at hy_x hy_e
      obtain ⟨k1, _, rfl⟩ := hy_x
      obtain ⟨k2, _, hk2_eq⟩ := hy_e
      have hmod : x ≡ e [MOD p] := by
        rw [𝒷        ]
        have : (x + k1 * p) % p = (e + k2 * p) % p := by rw [hk2_eq]
        simpa using this
      have h_eq : x = e := by
        have hx_range : x ∈ 𝒞          1 p := (𝒥.mp                hx).2
        have he_range : e ∈ 𝒞          1 p := he_le_p
        rw [𝒜             ] at hx_range he_range
        by_cases hxp : x < p
        · by_cases hep : e < p
          · exact 𝓏                        hmod hxp hep
          · have hep_eq : e = p := by linarith
            have hx_mod : x % p = 0 := by
              rw [𝒷        ] at hmod
              rw [hep_eq] at hmod
              simpa using hmod
            have : x = 0 := 𝔔                        (𝕶.mp                      hx_mod) hxp
            linarith
        · have hxp_eq : x = p := by linarith
          have he_mod : e % p = 0 := by
            rw [𝒷        ] at hmod
            rw [hxp_eq] at hmod
            simpa using hmod.symm
          have hep_eq : e = p := by
            have : p ∣ e := 𝕶.mp                      he_mod
            obtain ⟨k, rfl⟩ := this
            have h_range : 1 ≤ p * k ∧ p * k ≤ p := 𝒜.mp              he_le_p
            if hk1 : k ≤ 1 then
              if hk0 : k = 0 then
                have : k = 0 := hk0
                simp [this] at h_range
              else
                have : k = 1 := by omega
                simp [this]
            else
              have : k ≥ 2 := by omega
              have : p < p * k := by
                have : 0 < p := by omega
                calc p < 2 * p := by linarith
                     _ ≤ k * p := 𝒯                    p (by omega)
                     _ = p * k := 𝒻            k p
              linarith
          exact hxp_eq.trans hep_eq.symm
      exact h_neq_e h_eq
    have h_union : (𝒢            (fun k => x + k * p) (𝒩            u) ∪ 𝒢            (fun k => e + k * p) (𝒩            v)) ⊆ E' \ E := 𝓍                   hx_orbit he_orbit
    have h_card := 𝓁                h_union
    rw [𝒵                             h_disjoint] at h_card
    rw [𝒬                              _ (fun a' b' h => by nlinarith), 𝒬                              _ (fun a' b' h => by nlinarith)] at h_card
    simp only [𝓘                ] at h_card
    rw [𝓗                           hE_sub] at h_card
    omega
  let yx := x + u * p
  let ye := e + v * p
  have hyx_E : yx ∈ E := hu_mem
  have hye_E : ye ∈ E := hv_mem
  if h2u : 2 * u ≤ q - 2 then
    let z := 2 * (x + u * p)
    have hz_le_a : z ≤ a := by
      rw [ha]
      have hx_le_p : x ≤ p := (𝒜.mp              (𝒥.mp                hx).2).2
      calc 2 * (x + u * p) = 2 * x + 2 * u * p := by ring
           _ ≤ 2 * p + (q - 2) * p := by gcongr
           _ = (2 + (q - 2)) * p := by rw [𝓋          ]
           _ = q * p := by
             congr
             omega
           _ = p * q := by rw [𝒻           ]
    simp [z] at hz_le_a
    rw [two_mul] at hz_le_a
    have hz_E : (x + u * p) + (x + u * p) ∈ E := hE_add (x + u * p) (x + u * p) hu_mem hu_mem hz_le_a
    rw [← two_mul] at hz_E
    use z
    constructor
    · exact hz_E
    · dsimp [z]; rw [Nat.mul_add, ← ā            ]; simp [𝒷        ]
  else
    by_cases hxp : x = p
    · use x + u * p
      constructor
      · exact hu_mem
      · simp [hxp, 𝒷        , two_mul]
    ·
      let reps := E' ∩ 𝒞          1 p
      have hx_lt_p : x < p := (𝒜.mp              (𝒥.mp                hx).2).2.lt_of_ne hxp
      have he_le_p' : e ≤ p := (𝒜.mp              he_le_p).2
      have h_v_small : 2 * v ≤ q - 2 := by omega
      have h_sum_le_a : yx + ye ≤ a := by
        dsimp [yx, ye]; rw [ha]
        have hx_le_p : x ≤ p := (𝒜.mp              (𝒥.mp                hx).2).2
        calc (x + u * p) + (e + v * p) = (x + e) + (u + v) * p := by ring
          _ ≤ (p + p) + (q - 2) * p := by gcongr
          _ = 2 * p + (q - 2) * p := by ring
          _ = (2 + (q - 2)) * p := by rw [𝓋          ]
          _ = q * p := by congr; omega
          _ = p * q := by rw [𝒻           ]
      have h_yxye_in_E : yx + ye ∈ E := hE_add yx ye hyx_E hye_E h_sum_le_a
      have h_2e_stable : ye + ye ∈ E := by
        have : ye + ye ≤ a := by
          dsimp [ye]; rw [ha]
          calc (e + v * p) + (e + v * p) = (e + e) + (v + v) * p := by ring
            _ ≤ 2 * p + (q - 2) * p := by
              gcongr
              · calc e + e ≤ p + p := 𝓯              he_le_p' he_le_p'
                     _ = 2 * p := by ring
              · calc v + v = 2 * v := by ring
                     _ ≤ q - 2 := h_v_small
            _ = q * p := by
              have : 2 + (q - 2) = q := by omega
              calc 2 * p + (q - 2) * p = (2 + (q - 2)) * p := by rw [𝓋          ]
                   _ = q * p := by rw [this]
            _ = p * q := by rw [𝒻           ]
        exact hE_add ye ye hye_E hye_E this
      have h_xe_in_E : ∃ z ∈ E, z ≡ x + e [MOD p] := by
        use yx + ye, h_yxye_in_E
        dsimp [yx, ye]; rw [𝒷        , 𝕆          , 𝓱                         , 𝓱                         , ← 𝕆          ]
      have h_2e_in_E : ∃ z ∈ E, z ≡ 2 * e [MOD p] := by
        use ye + ye, h_2e_stable
        rw [𝒷        , two_mul]
        dsimp [ye]
        simp [𝕆          ]
      have h_final_residue_in_F : ∃ z ∈ E, z ≡ 2 * x [MOD p] := by
        have h_2x_in_F : ∃ y ∈ E', y ≡ 2 * x [MOD p] := by
          let F_fin : Finset (ZMod p) := (reps).image (fun (r : ℕ) => (r : ZMod p))
          have h_E'_to_F_local : ∀ w ∈ E', (w : ZMod p) ∈ F_fin := by
            intro w hw
            let r := if (w % p = 0) then p else w % p
            have hr_mod : r ≡ w [MOD p] := by
              dsimp [r]
              split_ifs with h0
              · simp [𝒷        , h0]
              · simp [𝒷        ]
            have hr_range : r ∈ 𝒞          1 p := by
              dsimp [r]; split_ifs with h0
              · exact 𝒜.mpr              ⟨𝒴                  (by omega), le_rfl⟩
              · exact 𝒜.mpr              ⟨𝒴                  h0, 𝓸            (𝓥          _ (by omega))⟩
            have hr_E' : r ∈ E' := by
              rw [hE'_periodic]; refine ⟨?_, _, hw, hr_mod⟩
              rw [𝒜             ]; exact ⟨(𝒜.mp              hr_range).1, (𝒜.mp              hr_range).2.trans (by rw [ha]; exact 𝓆                       p (by omega))⟩
            exact 𝒦.mpr                ⟨r, 𝒥.mpr                ⟨hr_E', hr_range⟩, 𝒱                           .. |>.mpr hr_mod⟩
          have h_almost : IsAlmostSubgroup (F_fin : Set (ZMod p)) (x : ZMod p) := by
            apply lemma_2_2_h_almost p q a ha hp hq E E' hE_sub hE_card hE_add hE'_periodic e x hx h_neq_e hx_E' hx_ge_1 u hu_mem hu_min v h_uv_le yx rfl h2u hxp reps rfl hx_lt_p F_fin rfl h_E'_to_F_local
          have : NeZero p := ⟨by omega⟩
          have : Finite (ZMod p) := inferInstance
          have h_gen := lemma_2_1_general (F_fin : Set (ZMod p)) (x : ZMod p) h_almost.1 h_almost.2
          rcases h_gen with h_cases_B | h_cases_C | ⟨S_sub, h_cases_A⟩
          ·
            have heF_mem : (e : ZMod p) ∈ (F_fin : Set (ZMod p)) := h_E'_to_F_local e he_E'
            rw [h_cases_B] at heF_mem
            have he_eq_x : (e : ZMod p) = x := 𝓊.mp                     heF_mem
            absurd h_neq_e
            have h_mod : e ≡ x [MOD p] := (𝒱                           ..).mp he_eq_x
            apply (𝓏                        h_mod ?_ hx_lt_p).symm
            have he_le_p_val : e ≤ p := (𝒜.mp              he_le_p).2
            by_cases he_p : e = p
            · exfalso;
              have h_eq : (x : ZMod p) = 0 := by rw [← he_eq_x, he_p, 𝒿                ]
              have h_div : p ∣ x := (𝒲                        x p).mp h_eq
              have : x = p := by
                have hx_mem := (𝒥.mp                hx).2
                have hx_le := (𝒜.mp              hx_mem).2
                have hx_pos := (𝒜.mp              hx_mem).1
                exact 𝓺               hx_le (𝔓             hx_pos h_div)
              exact hxp this
            · exact he_le_p_val.lt_of_ne he_p
          ·
            have h2x_F_mem : (2 * (x : ZMod p)) ∈ (F_fin : Set (ZMod p)) := by
              apply lemma_2_2_2x_mem_case_C p E' e x he_E' hx_E' hx_ge_1 hx_lt_p (𝒜.mp              he_le_p).2 (𝒜.mp              he_le_p).1 (fun y hy => he_min.symm ▸ 𝕢              E' y hy) h_neq_e (F_fin : Set (ZMod p)) h_E'_to_F_local h_cases_C
            rw [h_cases_C] at h2x_F_mem
            have h2x_in_set : (2 * (x : ZMod p)) = 0 ∨ (2 * (x : ZMod p)) = x := 𝔘.mp                  h2x_F_mem
            cases h2x_in_set with
            | inl h2x0 =>
              use p; constructor
              · rw [hE'_periodic, ha]; constructor
                · rw [𝒜             ]; exact ⟨hp.le, (𝓆                       p hq.pos)⟩
                · use e, he_E'; apply (𝒱                           p e p).mp
                  rw [𝒿                ]
                  have heF_set : (e : ZMod p) ∈ ({0, (x : ZMod p)} : Set (ZMod p)) := by rw [← h_cases_C]; exact h_E'_to_F_local e he_E'
                  have he_0x : (e : ZMod p) = 0 ∨ (e : ZMod p) = x := 𝔘.mp                  heF_set
                  cases he_0x with
                  | inl h0 => exact h0.symm
                  | inr hx_eq =>
                    exfalso; absurd h_neq_e
                    have h_mod : e ≡ x [MOD p] := (𝒱                           e x p).mp hx_eq
                    apply (𝓏                        h_mod ?_ hx_lt_p).symm
                    · have he_le_p_val : e ≤ p := (𝒜.mp              he_le_p).2
                      by_cases he_p : e = p
                      · exfalso;
                        have h_eq : (x : ZMod p) = 0 := by rw [← hx_eq, he_p, 𝒿                ]
                        have h_div : p ∣ x := (𝒲                        x p).mp h_eq
                        have : x = p := by
                          have h_mem := (𝒥.mp                hx).2
                          have h_le := (𝒜.mp              h_mem).2
                          have h_pos := (𝒜.mp              h_mem).1
                          exact 𝓺               h_le (𝔓             h_pos h_div)
                        exact hxp this
                      · exact he_le_p_val.lt_of_ne he_p
              · apply (𝒱                           p (2 * x) p).mp
                rw [𝒿                , 𝓨           , Nat.cast_two, h2x0]
            | inr h2xx =>
              exfalso; absurd hxp
              have hx0 : (x : ZMod p) = 0 := by
                rw [two_mul] at h2xx
                have : (x : ZMod p) + (x : ZMod p) - (x : ZMod p) = (x : ZMod p) - (x : ZMod p) := by rw [h2xx]
                simpa using this
              have h_div : p ∣ x := (𝒲                        x p).mp hx0
              have : x = p := by
                have h_mem := (𝒥.mp                hx).2
                have h_le := (𝒜.mp              h_mem).2
                have h_pos := (𝒜.mp              h_mem).1
                exact 𝓺               h_le (𝔓             h_pos h_div)
              exact this
          ·
            have h2x_F : (2 * (x : ZMod p)) ∈ (F_fin : Set (ZMod p)) := by
              have hx_S : (x : ZMod p) ∈ S_sub := by rw [h_cases_A] at h_almost; exact h_almost.1
              rw [h_cases_A, two_mul]
              exact S_sub.add_mem hx_S hx_S
            obtain ⟨y_val, hyV, hy_eq⟩ := 𝒦.mp                (𝒾.mp              h2x_F)
            use y_val, (𝒥.mp                hyV).1
            apply (𝒱                           ..).mp
            rw [𝓨           , hy_eq]
            norm_cast
        obtain ⟨y, hy_E', hy_mod⟩ := h_2x_in_F
        by_contra h_none
        push Not at h_none
        let r' := (2 * x - 1) % p + 1
        have hr'_mod : r' ≡ 2 * x [MOD p] := by
          show r' % p = (2 * x) % p
          rw [𝕆          , Nat.mod_mod, ← 𝕆          ]
          congr; exact 𝒪                  (by omega)
        let S := 𝒢            (fun i => r' + i * p) (𝒩            q)
        have hS_card : S.card = q := by
          dsimp [S]; rw [𝒬                             , 𝓘                ]
          intro i j h_eq; simpa [show p ≠ 0 from by omega] using h_eq
        have hS_sub_E' : S ⊆ E' := by
          intro w hw
          · rw [hE'_periodic]
            obtain ⟨i, hi, h_wi⟩ := 𝒦.mp                hw
            constructor
            · rw [𝒜             , ← h_wi]; constructor
              · have : 1 ≤ r' := by dsimp [r']; omega
                omega
              · have h_rp : r' ≤ p := by
                  dsimp [r']
                  have : (2 * x - 1) % p < p := 𝓥          _ (by omega)
                  omega
                have h_iq : i ≤ q - 1 := by rw [𝒳               ] at hi; omega
                calc r' + i * p ≤ p + (q - 1) * p := 𝓯              h_rp (𝒯                    p h_iq)
                  _ = 1 * p + (q - 1) * p := by rw [𝓩          ]
                  _ = (1 + (q - 1)) * p := by rw [𝓋          ]
                  _ = q * p := by rw [𝓦                   (by omega)]
                  _ = a := by rw [𝒻           , ha]
            · use y, hy_E'
              rw [← h_wi, 𝒷        , 𝓱                         , ← 𝒷        ]
              exact hr'_mod.trans hy_mod.symm
        have hS_disjoint_E : Disjoint S E := by
          rw [𝓖                   ]
          intro w hw hw_E
          obtain ⟨i, hi, h_wi⟩ := 𝒦.mp                hw
          have : w ≡ 2 * x [MOD p] := by
            rw [← h_wi, 𝒷        , 𝓱                         , ← 𝒷        ]
            exact hr'_mod
          exact h_none w hw_E this
        have hS_sub : S ⊆ E' \ E := Ğ.mpr                   ⟨hS_sub_E', hS_disjoint_E⟩
        have h_holes : (E' \ E).card ≤ q - 2 := by
          rw [𝓗                           hE_sub]
          have : E.card ≤ E'.card := 𝓁                hE_sub
          omega
        have : q ≤ q - 2 := by
          calc q = S.card := hS_card.symm
               _ ≤ (E' \ E).card := 𝓁                hS_sub
               _ ≤ q - 2 := h_holes
        omega
      exact h_final_residue_in_F
lemma lemma_2_2_reconstruct_E' (p q a : ℕ) (ha : a = p * q) (hp : p > 1)
    (E' : Finset ℕ)
    (hE'_periodic : ∀ x, x ∈ E' ↔ (x ∈ 𝒞          1 a ∧ ∃ y ∈ E', x ≡ y [MOD p]))
    (R : Finset ℕ) (hR : R = E' ∩ 𝒞          1 p) :
    E' = 𝕤              R (fun r => 𝒢            (fun i => r + i * p) (𝒩            q)) := by
  have hp0 : p ≠ 0 := by omega
  have hp_pos : 0 < p := by omega
  ext x
  constructor
  · intro hx
    have hx_range : x ∈ 𝒞          1 a := (hE'_periodic x).mp hx |>.1
    have hx1 : 1 ≤ x := (𝒜.mp              hx_range).1
    let r := (x - 1) % p + 1
    have hr_mod : r ≡ x [MOD p] := by
      have : x - 1 ≡ (x - 1) % p [MOD p] := Nat.mod_modEq (x - 1) p |>.symm
      have h := Ė                   1 this
      rw [𝒪                  hx1] at h
      exact h.symm
    have hr_p : r ∈ 𝒞          1 p := by
      rw [𝒜             ]; constructor
      · omega
      · have : (x - 1) % p < p := 𝓥          _ hp_pos
        omega
    have hr_E' : r ∈ E' := by
      rw [hE'_periodic]
      constructor
      · rw [𝒜             ]; constructor
        · exact (𝒜.mp              hr_p).1
        · have hq_pos : 0 < q := by
            have h_a : 1 ≤ a := hx1.trans (𝒜.mp              hx_range).2
            rw [ha] at h_a
            cases q with
            | zero => simp at h_a
            | succ q' => omega
          rw [ha]; exact (𝒜.mp              hr_p).2.trans (𝓆                       p hq_pos)
      · use x, hx, hr_mod
    have hr_R : r ∈ R := hR.symm ▸ 𝒥.mpr                ⟨hr_E', hr_p⟩
    apply 𝔒.mpr                 ; use r, hr_R
    apply 𝒦.mpr               
    let i := (x - r) / p
    use i
    constructor
    · rw [𝒳               ]
      apply 𝕿                   
      have : r ≥ 1 := (𝒜.mp              hr_p).1
      have : x ≤ a := (𝒜.mp              hx_range).2
      omega
    · have h_xr : r ≤ x := by
        have : (x - 1) % p ≤ (x - 1) := 𝖇          (x - 1) p
        omega
      have h_div : p ∣ x - r := (𝕒                  h_xr).mp hr_mod
      dsimp [i]
      rw [𝔙                  h_div, 𝓦                   h_xr]
  · intro hx
    obtain ⟨r, hr_R, hi_img⟩ := 𝔒.mp                  hx
    obtain ⟨i, hi_range, rfl⟩ := 𝒦.mp                hi_img
    have hr_inter := (hR ▸ hr_R)
    have hr_E' : r ∈ E' := (𝒥.mp                hr_inter).1
    have hr_p : r ∈ 𝒞          1 p := (𝒥.mp                hr_inter).2
    rw [hE'_periodic]
    constructor
    · rw [𝒜             ]; constructor
      · have : 1 ≤ r := (𝒜.mp              hr_p).1
        omega
      · have hq_pos : 0 < q := by
          have := 𝒳.mp                hi_range
          omega
        calc r + i * p ≤ p + (q - 1) * p := by
               have : i ≤ q - 1 := 𝔞                 (𝒳.mp                hi_range)
               have : i * p ≤ (q - 1) * p := 𝒯                    p this
               have : r ≤ p := (𝒜.mp              hr_p).2
               omega
             _ = p + (q * p - p) := by rw [𝔳                        , 𝓩          ]
             _ = q * p := by
               have : p ≤ q * p := by rw [𝒻           ]; exact 𝓆                       p hq_pos
               omega
             _ = a := by rw [𝒻           , ← ha]
    · use r, hr_E'; simp [𝒷        ]
lemma lemma_2_2_case_a (p q a e : ℕ) (ha : a = p * q) (hp : p > 1) (hq : q > 1)
    (E' : Finset ℕ) (hE'_nonempty : E'.Nonempty)
    (hE'_periodic : ∀ x, x ∈ E' ↔ (x ∈ 𝒞          1 a ∧ ∃ y ∈ E', x ≡ y [MOD p]))
    (he_min : e = E'.min' hE'_nonempty)
    (he_le_p : e ∈ 𝒞          1 p)
    (H : AddSubgroup (ZMod p))
    (h_F_to_H : (𝒢            (fun (x : ℕ) => (x : ZMod p)) (E' ∩ 𝒞          (1 : ℕ) p) : Set (ZMod p)) = H) :
    E' = (𝒢            (fun i => i * e) (𝒞          1 (a / e))).filter (· ∈ 𝒞          1 a) := by
  have he_pos : 0 < e := (𝒜.mp              he_le_p).1
  have he_le : e ≤ p := (𝒜.mp              he_le_p).2
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have : NeZero p := ⟨by omega⟩
  have he_H : (e : ZMod p) ∈ H := by
    change (e : ZMod p) ∈ (H : Set (ZMod p))
    rw [← h_F_to_H]
    apply 𝒦.mpr               
    use e
    refine ⟨𝒥.mpr                ⟨?_, he_le_p⟩, rfl⟩
    rw [he_min]
    apply E'.min'_mem
  have he_div_p : e ∣ p := by
    let r := p % e
    by_cases hr : r = 0
    · exact 𝔟                      hr
    · exfalso
      have hr_pos : 0 < r := 𝒴                  hr
      have hr_lt : r < e := 𝓥          p he_pos
      have hr_H : (r : ZMod p) ∈ (H : Set (ZMod p)) := by
        have : (r : ZMod p) = -((p / e : ℕ) • (e : ZMod p)) := by
          apply add_eq_zero_iff_eq_neg.mp
          rw [nsmul_eq_mul, ← 𝓨           , ← 𝔯           , 𝒻           , 𝔫               p e, 𝒿                ]
        rw [this]
        exact H.neg_mem (H.nsmul_mem he_H _)
      have h_r_H_set : (r : ZMod p) ∈ (H : Set (ZMod p)) := hr_H
      rw [← h_F_to_H] at h_r_H_set
      obtain ⟨r_val, hrV, hr_eq⟩ := 𝒦.mp                h_r_H_set
      have hr_val_E' : r_val ∈ E' := (𝒥.mp                hrV).1
      have r_eq_r_val : r = r_val := by
        have hr_lt_p : r < p := hr_lt.trans_le he_le
        have hr_val_le_p := (𝒜.mp              (𝒥.mp                hrV).2).2
        have h_r_val_lt_p : r_val < p := by
          by_contra h_cases
          have : r_val = p := by omega
          rw [this] at hr_eq; simp at hr_eq
          have : (r : ZMod p) = 0 := hr_eq.symm
          have : p ∣ r := (𝒲                        r p).mp this
          have : p ≤ r := 𝔓             hr_pos this
          omega
        exact 𝓏                        ((𝒱                           r r_val p).mp hr_eq.symm) hr_lt_p h_r_val_lt_p
      have hr_val_mem : r_val ∈ E' := hr_val_E'
      have h_e_le_r_val : e ≤ r_val := he_min.symm ▸ E'.min'_le r_val hr_val_mem
      rw [r_eq_r_val] at hr_lt
      exact hr_lt.not_ge h_e_le_r_val
  let R := E' ∩ 𝒞          1 p
  have hR_char : R = (𝒞          1 (p / e)).image (fun i => i * e) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx_E', hx_range_p⟩ := 𝒥.mp                hx
      have hx_range := hx_range_p
      have hx_H : (x : ZMod p) ∈ (H : Set (ZMod p)) := by
        rw [← h_F_to_H]
        exact 𝒦.mpr                ⟨x, hx, rfl⟩
      have hxe : x % e = 0 := by
        let r' := x % e
        by_cases hr' : r' = 0
        · exact hr'
        · exfalso
          have hr'_pos : 0 < r' := 𝒴                  hr'
          have hr'_lt : r' < e := 𝓥          x he_pos
          have hr'_H : (r' : ZMod p) ∈ (H : Set (ZMod p)) := by
            have : (r' : ZMod p) = (x : ZMod p) - (x / e : ℕ) • (e : ZMod p) := by
              rw [eq_sub_iff_add_eq, nsmul_eq_mul, ← 𝓨           , ← 𝔯           , 𝒻           , 𝔫               x e]
            rw [this]
            exact H.sub_mem hx_H (H.nsmul_mem he_H _)
          have h_r'_H_set : (r' : ZMod p) ∈ (H : Set (ZMod p)) := hr'_H
          rw [← h_F_to_H] at h_r'_H_set
          obtain ⟨r'_val, hr'V, hr'_eq⟩ := 𝒦.mp                h_r'_H_set
          have hr'_val_E' : r'_val ∈ E' := (𝒥.mp                hr'V).1
          have r'_eq_r'_val : r' = r'_val := by
            have hr'_lt_p : r' < p := hr'_lt.trans_le he_le
            have hr'_val_le_p := (𝒜.mp              (𝒥.mp                hr'V).2).2
            have h_r'_val_lt_p : r'_val < p := by
              by_contra h_cases
              have : r'_val = p := by omega
              rw [this] at hr'_eq; simp at hr'_eq
              have : (r' : ZMod p) = 0 := hr'_eq.symm
              have : p ∣ r' := (𝒲                        r' p).mp this
              have : p ≤ r' := 𝔓             hr'_pos this
              omega
            exact 𝓏                        ((𝒱                           r' r'_val p).mp hr'_eq.symm) hr'_lt_p h_r'_val_lt_p
          have : e ≤ r'_val := he_min.symm ▸ E'.min'_le r'_val hr'_val_E'
          omega
      obtain ⟨k, hk⟩ := 𝔟                      hxe
      apply 𝒦.mpr               
      use k
      refine ⟨?_, by rw [𝒻           , hk]⟩
      rw [𝒜             ]
      constructor
      · rw [hk] at hx_E'
        have hx_range' := 𝒜.mp              hx_range
        have hx_pos : 0 < x := hx_range'.1
        have : 0 < e := he_pos
        rw [hk, 𝒻           ] at hx_pos
        exact Nat.pos_of_mul_pos_right hx_pos
      · have : x ≤ p := (𝒜.mp              hx_range).2
        rw [hk] at this
        rw [𝒻           ] at this
        exact (𝕺                     he_pos).mpr this
    · intro hx
      obtain ⟨k, hk_range, rfl⟩ := 𝒦.mp                hx
      apply 𝒥.mpr               
      constructor
      · have h_k_le : k ≤ p / e := (𝒜.mp              hk_range).2
        have h_ke_le_p : k * e ≤ p := by
          have : k * e ≤ (p / e) * e := 𝒯                    e h_k_le
          exact this.trans (𝔊                   p e)
        have h_ke_le_a : k * e ≤ a := by
          have h_pa : p ≤ a := by rw [ha]; exact 𝓆                       p hq_pos
          exact h_ke_le_p.trans h_pa
        rw [hE'_periodic]
        constructor
        · rw [𝒜             ]
          constructor
          · have h_k_pos : 1 ≤ k := (𝒜.mp              hk_range).1
            have h_e_pos : 1 ≤ e := he_pos
            exact 𝔛              h_k_pos h_e_pos
          · exact h_ke_le_a
        · have h_ke_H : (k * e : ZMod p) ∈ (H : Set (ZMod p)) := by
            rw [← nsmul_eq_mul]
            exact H.nsmul_mem he_H k
          rw [← h_F_to_H] at h_ke_H
          obtain ⟨y, hy_R, hy_eq⟩ := 𝒦.mp                h_ke_H
          use y, (𝒥.mp                hy_R).1
          exact (𝒱                           (k * e) y p).mp (by rw [𝓨           ]; exact hy_eq.symm)
      · have h_k_le : k ≤ p / e := (𝒜.mp              hk_range).2
        have h_ke_le_p : k * e ≤ p := by
          have : k * e ≤ (p / e) * e := 𝒯                    e h_k_le
          exact this.trans (𝔊                   p e)
        rw [𝒜             ]
        constructor
        · have h_k_pos : 1 ≤ k := (𝒜.mp              hk_range).1
          have h_e_pos : 1 ≤ e := he_pos
          exact 𝔛              h_k_pos h_e_pos
        · exact h_ke_le_p
  rw [lemma_2_2_reconstruct_E' p q a ha hp E' hE'_periodic R rfl, hR_char]
  ext x_val
  constructor
  · intro hx_biU
    obtain ⟨r, hr_R_img, hi_img_prime⟩ := 𝔒.mp                  hx_biU
    obtain ⟨i_val, hi_range_prime, h_eq_prime⟩ := 𝒦.mp                hi_img_prime
    obtain ⟨k_val, hk_range_prime, rfl⟩ := 𝒦.mp                hr_R_img
    apply 𝓉.mpr                
    constructor
    · apply 𝒦.mpr               
      use (k_val + i_val * (p / e))
      refine ⟨?_, ?_⟩
      · rw [𝒜             ]
        constructor
        · have : 1 ≤ k_val := (𝒜.mp              hk_range_prime).1
          omega
        · have h_ae : a / e = q * (p / e) := by
            rw [ha, 𝒻            p q, 𝕖                 _ he_div_p]
          rw [h_ae]
          have h_k_le : k_val ≤ p / e := (𝒜.mp              hk_range_prime).2
          have h_i_le : i_val ≤ q - 1 := 𝔞                 (𝒳.mp                hi_range_prime)
          calc k_val + i_val * (p / e) ≤ p / e + i_val * (p / e) := by exact 𝓡                    h_k_le _
                 _ ≤ p / e + (q - 1) * (p / e) := by exact 𝔏                   (𝒯                    (p / e) h_i_le) _
                 _ = (1 + (q - 1)) * (p / e) := by rw [𝓋          , 𝓩          ]
                 _ = q * (p / e) := by rw [𝓦                   (by have := hq; omega)]
      · rw [← h_eq_prime, 𝓋          , ā            , 𝔙                  he_div_p]
    · rw [𝒜             , ← h_eq_prime]
      constructor
      · have : 1 ≤ k_val * e := by
          have h_k_pos : 1 ≤ k_val := (𝒜.mp              hk_range_prime).1
          exact 𝔛              h_k_pos he_pos
        omega
      · have h_k_le : k_val ≤ p / e := (𝒜.mp              hk_range_prime).2
        have h_i_le : i_val ≤ q - 1 := 𝔞                 (𝒳.mp                hi_range_prime)
        calc k_val * e + i_val * p ≤ (p / e) * e + (q - 1) * p := by exact 𝓯              (𝒯                    e h_k_le) (𝒯                    p h_i_le)
               _ = p + (q - 1) * p := by rw [𝔙                  he_div_p]
               _ = (1 + (q - 1)) * p := by rw [𝓋          , 𝓩          ]
               _ = q * p := by rw [𝓦                   (by have := hq; omega)]
               _ = a := by rw [ha, 𝒻           ]
  · intro hx
    obtain ⟨hx_img, hx_range_a⟩ := 𝓉.mp                 hx
    obtain ⟨m, hm_range, rfl⟩ := 𝒦.mp                hx_img
    apply 𝔒.mpr                 
    let i := (m - 1) / (p / e)
    let k := (m - 1) % (p / e) + 1
    use k * e
    refine ⟨?_, ?_⟩
    · apply 𝒦.mpr               
      use k
      refine ⟨𝒜.mpr              ⟨?_, ?_⟩, rfl⟩
      · have : 1 ≤ m := (𝒜.mp              hm_range).1
        omega
      · have : p / e > 0 := 𝕽           he_le he_pos
        have := 𝓥          (m - 1) this
        omega
    · apply 𝒦.mpr               
      use i
      refine ⟨𝒳.mpr                ?_, ?_⟩
      · apply 𝕿                   
        have h_ae : a / e = (p / e) * q := by
          have : p * q / e = p / e * q := by rw [𝒻           , 𝕖                 _ he_div_p, 𝒻           ]
          rw [ha]; exact this
        have hq_pos' : 0 < q := by omega
        have hpe_pos : 0 < p / e := 𝕽           he_le he_pos
        have hm_le : m ≤ (p / e) * q := h_ae ▸ (𝒜.mp              hm_range).2
        have hm_pos : 1 ≤ m := (𝒜.mp              hm_range).1
        have : m - 1 < m := by omega
        calc m - 1 < m := by omega
          _ ≤ (p / e) * q := hm_le
      ·
        have hpe_pos : 0 < p / e := 𝕽           he_le he_pos
        have hm_pos : 1 ≤ m := (𝒜.mp              hm_range).1
        show k * e + i * p = m * e
        have hp_div_cancel : p = (p / e) * e := (𝔙                  he_div_p).symm
        have h_div_mod : (m - 1) = (p / e) * ((m - 1) / (p / e)) + (m - 1) % (p / e) :=
          (𝔬               (m - 1) (p / e)).symm
        calc k * e + i * p
          = ((m - 1) % (p / e) + 1) * e + ((m - 1) / (p / e)) * p := by rfl
          _ = (m - 1) % (p / e) * e + e + ((m - 1) / (p / e)) * p := by ring
          _ = (m - 1) % (p / e) * e + ((m - 1) / (p / e)) * p + e := by ring
          _ = (m - 1) % (p / e) * e + ((m - 1) / (p / e)) * ((p / e) * e) + e := by rw [← hp_div_cancel]
          _ = (m - 1) % (p / e) * e + (m - 1) / (p / e) * (p / e) * e + e := by ring
          _ = ((m - 1) % (p / e) + (m - 1) / (p / e) * (p / e)) * e + e := by ring
          _ = ((p / e) * ((m - 1) / (p / e)) + (m - 1) % (p / e)) * e + e := by ring
          _ = (m - 1) * e + e := by
              congr 1
              rw [𝔬               (m - 1) (p / e)]
          _ = ((m - 1) + 1) * e := by ring
          _ = m * e := by rw [𝒪                  hm_pos]
lemma lemma_2_2_case_1 (p q a e : ℕ) (ha : a = p * q) (hp : p > 1) (_hq : q > 1)
    (E E' : Finset ℕ) (hE_sub : E ⊆ E') (hE_add : ∀ x y, x ∈ E → y ∈ E → x + y ≤ a → x + y ∈ E)
    (hE'_periodic : ∀ x, x ∈ E' ↔ (x ∈ 𝒞          (1 : ℕ) a ∧ ∃ y ∈ E', x ≡ y [MOD p]))
    (he_le_p : e ∈ 𝒞          (1 : ℕ) p)
    (h_cases_C : (𝒢            (fun (x : ℕ) => (x : ZMod p)) (E' ∩ 𝒞          (1 : ℕ) p) : Set (ZMod p)) = {0, (e : ZMod p)})
    (h_small : ∃ y ∈ E ∩ 𝒢            (fun i => e + i * p) (𝒩            q), y ≤ a / 2)
    (he_in_E' : e ∈ E') (h_reps_double : (E' ∩ 𝒞          (1 : ℕ) p) = {e, p})
    (h_E'_to_F : ∀ w ∈ E', (w : ZMod p) ∈ ({0, (e : ZMod p)} : Set (ZMod p)))
    (h_e0 : (e : ZMod p) ≠ 0) :
    E' = (𝒢            (fun i => i * e) (𝒞          (1 : ℕ) (a / e))).filter (· ∈ 𝒞          (1 : ℕ) a) := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨y, hy_mem, hy_le⟩ := h_small
  have hy_mod_e : (y : ZMod p) = (e : ZMod p) := by
    obtain ⟨j, _, hj⟩ := 𝒦.mp                (𝒥.mp                hy_mem).2
    rw [← hj]; push_cast; simp
  have h2y_in_E' : 2 * y ∈ E' := by
    have : y + y ∈ E := hE_add y y (𝒥.mp                hy_mem).1 (𝒥.mp                hy_mem).1 (by omega)
    rw [← two_mul] at this
    exact hE_sub this
  have h2e_mod_zero : ((2 * e : ℕ) : ZMod p) = 0 := by
    have h2y_mod : ((2 * y : ℕ) : ZMod p) ∈ ({0, (e : ZMod p)} : Set (ZMod p)) := h_E'_to_F (2 * y) h2y_in_E'
    have hy_mod : (y : ZMod p) = (e : ZMod p) := hy_mod_e
    push_cast at h2y_mod
    rw [hy_mod] at h2y_mod
    simp at h2y_mod
    cases h2y_mod with
    | inl h0 => exact_mod_cast h0
    | inr he =>
      exfalso
      have : (e : ZMod p) = 0 := by
        rw [two_mul] at he
        exact add_left_cancel (he.trans (add_zero (e : ZMod p)).symm)
      exact h_e0 this
  have h2e_p : 2 * e = p := by
    have h_mod : ((2 * e : ℕ) : ZMod p) = 0 := h2e_mod_zero
    have : p ∣ 2 * e := (𝒲                        (2 * e) p).mp h_mod
    obtain ⟨k, hk⟩ := this
    have he_pos : e > 0 := (𝒜.mp              he_le_p).1
    have he_le : e < p := (𝒜.mp              he_le_p).2.lt_of_ne (fun h => h_e0 (by rw [h, 𝒿                ]))
    have h_k_lt : k < 2 := by
      have : k * p = 2 * e := by rw [mul_comm, hk.symm]
      nlinarith
    interval_cases k
    · rw [mul_zero] at hk; linarith
    · rw [mul_one] at hk; exact hk
  have he_div_p : e ∣ p := ⟨2, by rw [← h2e_p, mul_comm]⟩
  have h_reps_eq : E' ∩ 𝒞          1 p = (𝒞          1 (p / e)).image (fun i => i * e) := by
    have he_pos : e > 0 := (𝒜.mp              he_le_p).1
    have hqe : p / e = 2 := 𝓳                         he_pos h2e_p.symm
    rw [hqe, h_reps_double]
    ext x; simp [𝒜             , 𝒦               ]
    constructor
    · rintro (rfl | rfl)
      · use 1; simp
      · use 2; simp [h2e_p]
    · rintro ⟨i, hi, rfl⟩
      rcases hi with ⟨_, hi_le⟩
      interval_cases i
      · left; simp
      · right; exact h2e_p
  rw [lemma_2_2_reconstruct_E' p q a ha hp E' hE'_periodic (E' ∩ 𝒞          1 p) rfl, h_reps_eq]
  ext x
  simp only [𝒦               , 𝒜             , 𝔒                 , 𝒳               , 𝓉                ]
  constructor
  · intro hx
    obtain ⟨r, hrs, ⟨i, hiq, hrx⟩⟩ := hx
    obtain ⟨k, ⟨hk1, hkp_e⟩, rfl⟩ := hrs
    constructor
    · use k + i * (p / e)
      constructor
      · constructor
        · omega
        · have he_pos : 0 < e := (𝒜.mp              he_le_p).1
          have hqe : p / e = 2 := 𝓳                         he_pos h2e_p.symm
          have : p * q / e = 2 * q := by
            rw [← h2e_p, mul_comm 2 e, mul_assoc, 𝓣                       _ he_pos]
          rw [ha, this, hqe]
          omega
      · rw [add_mul, mul_assoc, 𝔙                  he_div_p, hrx]
    · constructor
      · rw [← hrx]
        apply Nat.lt_of_lt_of_le (𝕡           hk1 (𝒜.mp              he_le_p).1)
        apply 𝓫               
      · rw [← hrx, ha]
        have h1 : k * e ≤ p := 𝓷            (𝒯                    e hkp_e) (𝔊                   p e)
        calc k * e + i * p ≤ p + i * p := 𝓡                    h1 (i * p)
          _ = (i + 1) * p := by rw [add_comm, ← add_one_mul]
          _ ≤ q * p := 𝒯                    p hiq
          _ = p * q := 𝒻            q p
  · intro hx
    obtain ⟨⟨k, ⟨hk1, hka_e⟩, rfl⟩, h_range⟩ := hx
    let r_base := (k - 1) % (p / e) + 1
    let i_base := (k - 1) / (p / e)
    use r_base * e
    constructor
    · use r_base
      constructor
      · constructor
        · exact Nat.le_add_left 1 _
        · have he_pos : 0 < e := (𝒜.mp              he_le_p).1
          have hqe : p / e = 2 := 𝓳                         he_pos h2e_p.symm
          exact 𝓥          _ (by omega) |> Nat.add_one_le_iff.mpr
      · rfl
    · use i_base
      constructor
      · have he_pos : 0 < e := (𝒜.mp              he_le_p).1
        have hqe : p / e = 2 := 𝓳                         he_pos h2e_p.symm
        have h_ae : a / e = 2 * q := by
          rw [ha, mul_comm, 𝕖                 _ he_div_p, hqe, mul_comm]
        dsimp [i_base]
        rw [hqe]
        omega
      · have he_pos : 0 < e := (𝒜.mp              he_le_p).1
        have hqe : p / e = 2 := 𝓳                         he_pos h2e_p.symm
        have hp2e : p = 2 * e := h2e_p.symm
        dsimp [r_base, i_base]
        rw [hqe, hp2e, ← mul_assoc, ← add_mul, add_comm _ 1, add_assoc, mul_comm ((k - 1) / 2) 2, 𝔫              , 𝓦                   hk1]
lemma lemma_2_2_full (p q : ℕ) (a : ℕ) (ha : a = p * q) (hp : p > 1) (hq : q > 1)
  (E E' : Finset ℕ) (hE_sub : E ⊆ E') (hE_nonempty : E.Nonempty)
  (hE_card : E'.card ≤ E.card + q - 2)
  (hE_add : ∀ x y, x ∈ E → y ∈ E → x + y ≤ a → x + y ∈ E)
  (hE'_periodic : ∀ x, x ∈ E' ↔ (x ∈ 𝒞          1 a ∧ ∃ y ∈ E', x ≡ y [MOD p]))
  (e : ℕ) (he_min : e = 𝕰           E' (hE_nonempty.mono hE_sub)) :
  (E' = (𝒢            (fun i => i * e) (𝒞          1 (a / e))).filter (· ∈ 𝒞          1 a)) ∨
  (∃ x : ℕ, x ∈ 𝒞          1 (p - 1) ∧ E' = 𝒢            (fun i => x + i * p) (𝒩            q)) ∨
  (∃ x : ℕ, x ∈ 𝒞          1 (p - 1) ∧
    E' = (𝒢            (fun i => i * p) (𝒞          1 q)) ∪ (𝒢            (fun i => x + i * p) (𝒩            q)) ∧
    (E ∩ 𝒢            (fun i => x + i * p) (𝒩            q)).Nonempty ∧
    ∀ y ∈ E ∩ 𝒢            (fun i => x + i * p) (𝒩            q), y > a / 2) := by
  have hp_ne : NeZero p := ⟨by omega⟩
  have he_le_p : e ∈ 𝒞          1 p :=
    lemma_2_2_full_e_le_p p q hp hq E E' hE_sub hE_nonempty (ha ▸ hE'_periodic) e he_min
  have he_in_E' : e ∈ E' := he_min ▸ 𝔤               E' (hE_nonempty.mono hE_sub)
  set reps : Finset ℕ := E' ∩ 𝒞          1 p with h_reps
  set F_fin : Finset (ZMod p) := reps.image (fun (x : ℕ) => (x : ZMod p)) with h_F_fin
  have he_in_reps : e ∈ reps := by
    simp [h_reps, 𝒥               , 𝒜             ]
    exact ⟨he_in_E', (𝒜.mp              he_le_p).1, (𝒜.mp              he_le_p).2⟩
  have he_in_F : (e : ZMod p) ∈ F_fin := by
    simp [h_F_fin]
    exact ⟨e, he_in_reps, rfl⟩
  have h_E'_to_F : ∀ w ∈ E', (w : ZMod p) ∈ F_fin := by
    intro w hw
    let r := if (w % p = 0) then p else w % p
    have hr_mod : r ≡ w [MOD p] := by
      dsimp [r]; split_ifs with h0
      · simp [𝒷        , h0, 𝓓            p]
      · simp [𝒷        ]
    have hr_range : r ∈ 𝒞          1 p := by
      dsimp [r]; split_ifs with h0
      · exact 𝒜.mpr              ⟨𝒴                  (by linarith), le_rfl⟩
      · have h_pos : 0 < w % p := 𝒴                  h0
        have h_lt : w % p < p := 𝓥          _ (by linarith)
        exact 𝒜.mpr              ⟨h_pos, 𝓸            h_lt⟩
    have h_r_in_E' : r ∈ E' := by
      rw [hE'_periodic]
      obtain ⟨h_w_a, y, hy, h_wy_mod⟩ := (hE'_periodic w).mp hw
      refine ⟨𝒜.mpr              ⟨(𝒜.mp              hr_range).1, ?_⟩, y, hy, hr_mod.trans h_wy_mod⟩
      calc r ≤ p := (𝒜.mp              hr_range).2
           _ ≤ p * q := by nlinarith [hq]
           _ = a := ha.symm
    have h_r_reps : r ∈ reps := by
      rw [h_reps]
      exact 𝒥.mpr                ⟨h_r_in_E', hr_range⟩
    rw [h_F_fin]
    exact 𝒦.mpr                ⟨r, h_r_reps, 𝒱                           .. |>.mpr hr_mod⟩
  have h_almost : IsAlmostSubgroup (F_fin : Set (ZMod p)) (e : ZMod p) := by
    refine ⟨by simp [he_in_F], ?_⟩
    intro f hf f' hf'
    obtain ⟨x, hx, rfl⟩ := 𝒦.mp                (𝒾.mp              hf)
    obtain ⟨y, hy, rfl⟩ := 𝒦.mp                (𝒾.mp              hf')
    by_cases h_eb0 : x = e ∧ y = e
    · left; simp [h_eb0]
    · right
      by_cases hxy : x = y
      ·
        have hxe : x ≠ e := fun h_eq => h_eb0 ⟨h_eq, hxy.symm.trans h_eq⟩
        obtain ⟨z, hzE, hz_mod⟩ := lemma_2_2_same_sum p q a ha hp hq E E' hE_sub hE_nonempty hE_card hE_add hE'_periodic e he_min x
          hx hxe
        have hz_in_E' : z ∈ E' := hE_sub hzE
        have h_z_mod : (z : ZMod p) = (x : ZMod p) + (y : ZMod p) := by
          conv_lhs => rw [𝒱                           .. |>.mpr hz_mod]
          simp only [two_mul, 𝔯           , hxy]
        rw [← h_z_mod]
        exact h_E'_to_F z hz_in_E'
      ·
        have h_add_pq : ∀ x' ∈ E, ∀ y' ∈ E, x' + y' ≤ p * q → x' + y' ∈ E :=
          fun x' hx' y' hy' hle => hE_add x' y' hx' hy' (ha.symm ▸ hle)
        have hE'_pq : ∀ x', x' ∈ E' ↔ (x' ∈ 𝒞          1 (p * q) ∧ ∃ y' ∈ E', x' ≡ y' [MOD p]) := ha ▸ hE'_periodic
        obtain ⟨z, hzE, hz_mod⟩ := lemma_2_2_disjoint_sum p q hp hq E E' hE_sub hE_card h_add_pq hE'_pq x y
          hx hy hxy
        have hz_in_E' : z ∈ E' := hE_sub hzE
        have h_z_mod : (z : ZMod p) = (x : ZMod p) + (y : ZMod p) := by
          rw [← 𝔯           ]
          exact 𝒱                           .. |>.mpr hz_mod
        rw [← h_z_mod]
        exact h_E'_to_F z hz_in_E'
  rcases lemma_2_1_general (F_fin : Set (ZMod p)) (e : ZMod p) h_almost.1 h_almost.2
    with h_cases_B | h_cases_C | ⟨H, h_cases_A⟩
  ·
    have h_reps_single : reps = {e} := by
      ext r_val
      constructor
      · intro hr
        have h_cast : (r_val : ZMod p) ∈ F_fin := 𝒦.mpr                ⟨r_val, hr, rfl⟩
        have h_cast_set : (r_val : ZMod p) ∈ (F_fin : Set (ZMod p)) := 𝒾.mpr              h_cast
        rw [h_cases_B] at h_cast_set
        simp only [𝓊                    ] at h_cast_set
        have h_modeq : r_val % p = e % p := (𝓒                            ..).mp h_cast_set
        have hr_in_p : r_val ∈ 𝒞          1 p := (𝒥.mp                (h_reps ▸ hr)).2
        have he_in_p : e ∈ 𝒞          1 p := he_le_p
        obtain ⟨hr1, hrp_le⟩ := 𝒜.mp              hr_in_p
        obtain ⟨he1, hep_le⟩ := 𝒜.mp              he_in_p
        by_cases hrp_eq : r_val = p
        · have : e = p := by
            by_contra h_e_ne_p
            have : e < p := 𝓹                  hep_le h_e_ne_p
            rw [hrp_eq, 𝓓           , 𝒰                this] at h_modeq
            omega
          rw [hrp_eq, this]
          exact 𝕩                         p
        · have hr_lt_p : r_val < p := 𝓹                  hrp_le hrp_eq
          rw [𝒰                hr_lt_p] at h_modeq
          have he_lt_p : e < p := by
            by_contra h_e_ne_p
            have : e = p := by omega
            rw [this, 𝓓           ] at h_modeq
            omega
          rw [𝒰                he_lt_p] at h_modeq
          rw [𝓾                   ]
          exact h_modeq
      · intro h; rw [𝓾                   ] at h; subst h; exact he_in_reps
    have h_E'_eq : E' = 𝕤              {e} (fun r => 𝒢            (fun i => r + i * p) (𝒩            q)) := by
      rw [lemma_2_2_reconstruct_E' p q a ha hp E' hE'_periodic reps h_reps]
      rw [h_reps_single]
    by_cases h_ep : e = p
    ·
      left
      have h_final : E' = (𝒢            (fun i => i * e) (𝒞          1 (a / e))).filter (· ∈ 𝒞          1 a) := by
        ext x
        rw [h_E'_eq, 𝔈                       ]
        simp only [𝓉                , 𝒜             , 𝒦               , 𝒳               ]
        have ha_div_e : a / e = q := by
          rw [h_ep, ha, 𝓣                       q (by omega)]
        constructor
        · intro ⟨i, hiq, hx⟩
          subst hx
          constructor
          · use i + 1
            refine ⟨⟨by omega, ?_⟩, ?_⟩
            · rw [ha_div_e]; exact hiq
            · rw [h_ep]; ring
          · constructor
            · rw [h_ep]; omega
            · rw [ha, h_ep, add_comm, ← 𝓵           , mul_comm p q]
              exact 𝒯                    p (𝓇                 hiq)
        · intro ⟨⟨j, ⟨hj1, hj_aq⟩, hx⟩, hx_range⟩
          subst hx
          use j - 1
          constructor
          · rw [ha_div_e] at hj_aq; omega
          · rw [h_ep, add_comm, ← 𝓵           ]
            congr
            omega
      exact h_final
    ·
      right; left
      have he_1_p_1 : e ∈ 𝒞          1 (p - 1) := by
        obtain ⟨he1, hep⟩ := 𝒜.mp              he_le_p
        exact 𝒜.mpr              ⟨he1, 𝔞                 (𝓹                  hep h_ep)⟩
      have h_final : E' = 𝒢            (fun i => e + i * p) (𝒩            q) := by
        rw [h_E'_eq, 𝔈                       ]
      exact ⟨e, he_1_p_1, h_final⟩
  ·
    by_cases h_ep : e = p
    ·
      left
      have h_reps_single : reps = {p} := by
        ext r; constructor
        · intro hr; have := h_E'_to_F r (𝒥.mp                (h_reps ▸ hr)).1
          rw [← 𝒾             , h_cases_C, h_ep] at this; simp at this
          obtain ⟨r_pos, r_le_p⟩ := 𝒜.mp              (𝒥.mp                (h_reps ▸ hr)).2
          obtain ⟨k, hk⟩ := (𝒲                        r p).mp this
          have : k = 1 := by nlinarith [hp, r_pos, r_le_p]
          rw [hk, this, mul_one, 𝓾                   ]
        · intro h; rw [𝓾                   ] at h; subst h; rw [← h_ep]; exact he_in_reps
      have h_E'_eq : E' = 𝕤              {p} (fun r => 𝒢            (fun i => r + i * p) (𝒩            q)) := by
        rw [lemma_2_2_reconstruct_E' p q a ha hp E' hE'_periodic reps h_reps, h_reps_single]
      ext x; rw [h_E'_eq, 𝔈                       ]
      simp only [𝓉                , 𝒜             , 𝒦               , 𝒳               ]
      have ha_div_e : a / e = q := by rw [h_ep, ha, 𝓣                       q (by omega)]
      constructor
      · intro ⟨i, hiq, hx⟩
        subst hx
        constructor
        · use i + 1
          refine ⟨⟨by omega, ha_div_e.symm ▸ (by omega)⟩, by rw [h_ep]; ring⟩
        · constructor
          · omega
          · rw [ha, add_comm, ← 𝓵           , 𝒻            p q]
            apply 𝒯                   
            omega
      · intro ⟨⟨j, ⟨hj1, hj_aq⟩, hx⟩, hx_range⟩
        subst hx
        use j - 1
        constructor
        · rw [ha_div_e] at hj_aq; omega
        · rw [h_ep, add_comm, ← 𝓵           ]
          congr; omega
    ·
      have h_e0 : (e : ZMod p) ≠ 0 := by
        intro he0
        have : p ∣ e := (𝒲                        e p).mp he0
        have : e = p := by
          obtain ⟨he1, hep_le⟩ := 𝒜.mp              he_le_p
          obtain ⟨k, hk⟩ := this
          cases k
          · rw [mul_zero] at hk; linarith [he1]
          · case succ k =>
            have : k = 0 := by
              by_contra h_nz
              have : k ≥ 1 := 𝓇                 (𝒴                  h_nz)
              nlinarith
            subst this; simp at hk; exact hk
        exact h_ep this
      have h_reps_double : reps = {e, p} := by
        ext r_val
        constructor
        · intro hr
          have h_cast : (r_val : ZMod p) ∈ F_fin := h_F_fin ▸ 𝒦.mpr                ⟨r_val, hr, rfl⟩
          have h_cast_set : (r_val : ZMod p) ∈ (F_fin : Set (ZMod p)) := 𝒾.mpr              h_cast
          rw [h_cases_C] at h_cast_set
          simp only [𝔘                 , 𝓊                    ] at h_cast_set
          have hr_in_p : r_val ∈ 𝒞          1 p := (𝒥.mp                (h_reps ▸ hr)).2
          obtain ⟨hr1, hrp_le⟩ := 𝒜.mp              hr_in_p
          obtain ⟨he1, hep_le⟩ := 𝒜.mp              he_le_p
          rcases h_cast_set with (hz | he_cast)
          ·
            have : r_val = p := by
              obtain ⟨k, hk⟩ := (𝒲                        r_val p).mp hz
              cases k
              · rw [mul_zero] at hk; linarith [(𝒜.mp              hr_in_p).1]
              · case succ k =>
                have h_k0 : k = 0 := by
                  by_contra h_nz
                  have : k ≥ 1 := 𝓇                 (𝒴                  h_nz)
                  have : p + p ≤ r_val := by
                    rw [hk, mul_add, mul_one]
                    have : p * k ≥ p * 1 := 𝓚                   p this
                    linarith
                  linarith [hp, hrp_le]
                rw [h_k0] at hk; simp at hk; exact hk
            rw [this]; exact Ĥ                        (𝕩                         p)
          ·
            have : r_val = e := by
              have h_modeq : r_val % p = e % p := (𝓒                            ..).mp he_cast
              by_cases hrp : r_val = p
              · rw [hrp, 𝓓           ] at h_modeq
                have : p ∣ e := by
                  obtain ⟨k, hk⟩ := Nat.dvd_iff_mod_eq_zero.mpr h_modeq.symm
                  exact ⟨k, hk⟩
                have : e = p := by
                  obtain ⟨k, hk⟩ := this
                  cases k
                  · rw [mul_zero] at hk; linarith [he1]
                  · case succ k =>
                    have h_k0 : k = 0 := by
                      by_contra h_nz
                      have : k ≥ 1 := 𝓇                 (𝒴                  h_nz)
                      have : p + p ≤ e := by
                        rw [hk, mul_add, mul_one]
                        have : p * k ≥ p * 1 := 𝓚                   p this
                        linarith
                      linarith [hp, hep_le]
                    rw [h_k0] at hk; simp at hk; exact hk
                rw [hrp, this]
              · have hr_lt_p : r_val < p := 𝓹                  hrp_le hrp
                rw [𝒰                hr_lt_p] at h_modeq
                by_cases ep : e = p
                · rw [ep, 𝓓           ] at h_modeq
                  linarith [hr1]
                · have he_lt_p : e < p := 𝓹                  hep_le ep
                  rw [𝒰                he_lt_p] at h_modeq
                  exact h_modeq
            rw [this]; exact ģ                      e {p}
        · intro h
          rcases ĥ.mp                 h with (r_eq_e | r_eq_p)
          · subst r_eq_e; exact he_in_reps
          · have : r_val = p := 𝓾.mp                    r_eq_p
            rw [this]
            have h0 : (0 : ZMod p) ∈ (F_fin : Set (ZMod p)) := by rw [h_cases_C]; simp
            have : (0 : ZMod p) ∈ F_fin := 𝒾.mp              h0
            obtain ⟨r, hr, hrz⟩ := 𝒦.mp                (h_F_fin ▸ this)
            have h_div : p ∣ r := (𝒲                        r p).mp hrz
            have hr_in : r ∈ 𝒞          1 p := (𝒥.mp                (h_reps ▸ hr)).2
            have : r = p := by
              obtain ⟨k, hk⟩ := h_div
              cases k
              · rw [mul_zero] at hk; linarith [(𝒜.mp              hr_in).1]
              · case succ k =>
                have h_k0 : k = 0 := by
                  by_contra h_nz
                  have : k ≥ 1 := 𝓇                 (𝒴                  h_nz)
                  have : p + p ≤ r := by
                    rw [hk, mul_add, mul_one]
                    have : p * k ≥ p * 1 := 𝓚                   p this
                    linarith
                  linarith [hp, (𝒜.mp              hr_in).2]
                rw [h_k0] at hk; simp at hk; exact hk
            rwa [this] at hr
      have h_E'_eq : E' = (𝒢            (fun i => i * p) (𝒞          1 q)) ∪ (𝒢            (fun i => e + i * p) (𝒩            q)) := by
        rw [lemma_2_2_reconstruct_E' p q a ha hp E' hE'_periodic reps h_reps]
        rw [h_reps_double, Ĺ                    , 𝔈                       , Ě                ]
        congr 1
        ext x
        simp only [𝒦               , 𝒳               , 𝒜             ]
        constructor
        · intro ⟨i, hiq, hx⟩
          use i + 1
          constructor
          · omega
          · rw [← hx, add_mul, one_mul, add_comm]
        · intro ⟨i, ⟨hi1, hiq⟩, hx⟩
          use i - 1
          constructor
          · omega
          · rw [← hx, add_comm, ← 𝓵           , 𝖂                  , 𝒪                  hi1]
      by_cases h_small : ∃ y ∈ E ∩ 𝒢            (fun i => e + i * p) (𝒩            q), y ≤ a / 2
      ·
        left
        exact lemma_2_2_case_1 p q a e ha hp hq E E' hE_sub hE_add hE'_periodic he_le_p (by rw [← h_reps, ← h_F_fin, h_cases_C]) h_small he_in_E' (by rw [← h_reps, h_reps_double]) (by intro w hw; have := h_E'_to_F w hw; rw [← 𝒾             , h_cases_C] at this; exact this) h_e0
      ·
        right; right
        have h_e_range : e ∈ 𝒞          1 (p - 1) := by
          obtain ⟨he1, hep_le⟩ := 𝒜.mp              he_le_p
          refine 𝒜.mpr              ⟨he1, 𝔞                 (𝓹                  hep_le h_ep)⟩
        have h_inter_nonempty : (E ∩ 𝒢            (fun i => e + i * p) (𝒩            q)).Nonempty := by
          by_contra h_empty
          rw [𝕐                               ] at h_empty
          have hE_sub_0 : E ⊆ 𝒢            (fun i => i * p) (𝒞          1 q) := by
            intro x hx
            have hxE' : x ∈ E' := hE_sub hx
            rw [h_E'_eq] at hxE'
            simp [𝖅               , 𝒦               , 𝒜             , 𝒳               ] at hxE'
            rcases hxE' with (h0 | he)
            · obtain ⟨i, ⟨hi₁, hi₂⟩, hxi⟩ := h0; exact 𝒦.mpr                ⟨i, 𝒜.mpr              ⟨hi₁, hi₂⟩, hxi⟩
            · exfalso
              obtain ⟨i, hi, hxi⟩ := he
              have : x ∈ E ∩ 𝒢            (fun i => e + i * p) (𝒩            q) := 𝒥.mpr                ⟨hx, 𝒦.mpr                ⟨i, 𝒳.mpr                hi, hxi⟩⟩
              rw [h_empty] at this
              exact 𝕷                   x this
          have hE_card_le : E.card ≤ q := by
            have := 𝓎                   hE_sub_0
            have h_img_card : (𝒢            (fun i => i * p) (𝒞          1 q)).card = q := by
              rw [𝒬                             ]
              · simp
              · intro i j hij; dsimp at hij; nlinarith [hp]
            rw [h_img_card] at this
            exact this
          have hE'_card_eq : E'.card = 2 * q := by
            rw [h_E'_eq, 𝒵                            , 𝒬                             , 𝒬                             ]
            · simp; ring
            · intro i j hij; dsimp at hij; nlinarith [hp]
            · intro i j hij; dsimp at hij; nlinarith [hp]
            · rw [ĳ                     ]
              intro x hx y hy hxy
              simp [𝒦               , 𝒜             , 𝒳               ] at hx hy
              obtain ⟨i, _, rfl⟩ := hx
              obtain ⟨j, _, rfl⟩ := hy
              have : (i * p : ZMod p) = ((e + j * p) : ZMod p) := by
                norm_cast; rw [hxy]
              simp at this
              exact h_e0 this.symm
          omega
        have h_all_large : ∀ y ∈ E ∩ 𝒢            (fun i => e + i * p) (𝒩            q), y > a / 2 := by
          intro y hy; by_contra h_neg; push Not at h_neg
          exact h_small ⟨y, hy, h_neg⟩
        exact ⟨e, h_e_range, h_E'_eq, h_inter_nonempty, h_all_large⟩
  ·
    left
    have h_final : E' = (𝒢            (fun i => i * e) (𝒞          1 (a / e))).filter (· ∈ 𝒞          1 a) := by
      exact lemma_2_2_case_a p q a e ha hp hq E' (hE_nonempty.mono hE_sub) hE'_periodic he_min he_le_p H (by rw [h_F_fin, h_reps] at h_cases_A; exact h_cases_A)
    exact h_final
lemma lemma_3_1_case_3_gcd (p q x : ℕ) (E : Finset ℕ) (h_gcd : 𝔑          E id = 1)
  (hE_sub : (E : Set ℕ) ⊆ (𝒢            (fun i => i * p) (𝒞          1 q)) ∪ (𝒢            (fun i => x + i * p) (𝒩            q))) :
  Nat.gcd x p = 1 := by
  set d := Nat.gcd x p with hd
  have hdx : d ∣ x := 𝖖                x p
  have hdp : d ∣ p := 𝖎                 x p
  have h_dvd_all : ∀ e ∈ E, d ∣ e := by
    intro e he
    have : e ∈ (𝒢            (fun i => i * p) (𝒞          1 q) ∪
      𝒢            (fun i => x + i * p) (𝒩            q) : Set ℕ) := hE_sub he
    simp only [𝓶               , Set.mem_union, 𝓑            ] at this
    rcases this with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact ă             hdp (𝕟                p i)
    · exact Nat.dvd_add hdx (ă             hdp (𝕟                p j))
  have : d ∣ E.gcd id := by
    rw [İ                 ]
    intro b hb
    simp only [id_eq]
    exact h_dvd_all b hb
  rw [h_gcd] at this
  exact 𝔡                     this
lemma lemma_3_1_case_3_n_large_mul_in_S (x s₁ p : ℕ) (E : Finset ℕ) (m : ℕ) (hm : m ≥ 1)
  (hs1_in_E : x + s₁ * p ∈ E) :
  m * (x + s₁ * p) ∈ S (E : Set ℕ) := by
  have h_in_S : x + s₁ * p ∈ S (E : Set ℕ) := AddSubsemigroup.subset_closure hs1_in_E
  induction m with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero => simp [h_in_S]
    | succ m'' =>
      rw [𝓵           ]
      exact (S (E : Set ℕ)).add_mem (ih (by omega)) h_in_S
lemma lemma_3_1_case_3_n_large_shift_in_Sk (a k z : ℕ) (ha : a > 0) (hk : k ≥ 1) (E : Finset ℕ)
  (hmax : a ∈ E) (hz_in_S : z ∈ S (E : Set ℕ)) (hz_le : z ≤ (k - 1) * a) :
  letI : NeZero a := ⟨ha.ne'⟩
  let Sk_bar := (fun n : ℕ => (n : ZMod a)) '' (S_k a (S (E : Set ℕ)) k)
  ((z : ℕ) : ZMod a) ∈ Sk_bar := by
  let : NeZero a := ⟨ha.ne'⟩
  have ha_in_S : a ∈ S (E : Set ℕ) := AddSubsemigroup.subset_closure hmax
  set diff := (k - 1) * a - z with h_diff
  set t := diff / a + 1 with h_t
  have hz_add : ∀ n : ℕ, z + n * a ∈ S (E : Set ℕ) := by
    intro n
    induction n with
    | zero =>
      have : z + 0 * a = z := by ring
      rw [this]
      exact hz_in_S
    | succ n' ih =>
      rw [𝓵           , ← add_assoc]
      exact (S (E : Set ℕ)).add_mem ih ha_in_S
  have h_bound_bot : (k - 1) * a + 1 ≤ z + t * a := by
    have h_z_diff : z + diff = (k - 1) * a := 𝓦                   hz_le
    have h_t_a : t * a = diff / a * a + a := by rw [h_t, 𝓋          , 𝓩          ]
    have h_div_add_mod : diff = diff / a * a + diff % a := by
      rw [𝒻           , 𝔬              ]
    have h_mod : diff % a < a := 𝓥          diff ha
    omega
  have h_bound_top : z + t * a ≤ k * a := by
    have h_z_diff : z + diff = (k - 1) * a := 𝓦                   hz_le
    have h_t_a : t * a = diff / a * a + a := by rw [h_t, 𝓋          , 𝓩          ]
    have h_diff_a : diff / a * a ≤ diff := 𝔊                   diff a
    have h_k_a : k * a = (k - 1) * a + a := by
      conv_lhs => rw [← 𝒪                  hk]
      rw [𝓋          , 𝓩          ]
    omega
  have h_in_Sk : z + t * a ∈ S_k a (S (E : Set ℕ)) k := by
    refine ⟨hz_add t, h_bound_bot, h_bound_top⟩
  use z + t * a
  refine ⟨h_in_Sk, ?_⟩
  push_cast
  rw [𝒿                 a, mul_zero, add_zero]
lemma lemma_3_1_case_3_n_large_mod_p_in_G (a p q x s₁ m : ℕ) (ha : a > 0) (_ha_eq : a = p * q)
  (G : AddSubgroup (ZMod a)) (hG : G = AddSubgroup.closure {((p : ℕ) : ZMod a)}) :
  letI : NeZero a := ⟨ha.ne'⟩
  ((m * (x + s₁ * p) : ℕ) : ZMod a) - ((m * x : ℕ) : ZMod a) ∈ G := by
  let : NeZero a := ⟨ha.ne'⟩
  have eq : (m * (x + s₁ * p) : ℕ) = m * x + m * s₁ * p := by ring
  have calc_eq : ((m * (x + s₁ * p) : ℕ) : ZMod a) - ((m * x : ℕ) : ZMod a) = (m * s₁) • ((p : ℕ) : ZMod a) := by
    calc ((m * (x + s₁ * p) : ℕ) : ZMod a) - ((m * x : ℕ) : ZMod a)
        = ((m * x + m * s₁ * p : ℕ) : ZMod a) - ((m * x : ℕ) : ZMod a) := by rw [eq]
      _ = ((m * x : ℕ) : ZMod a) + ((m * s₁ * p : ℕ) : ZMod a) - ((m * x : ℕ) : ZMod a) := by
          rw [𝔯           ]
      _ = ((m * s₁ * p : ℕ) : ZMod a) := by rw [add_sub_cancel_left]
      _ = ((m * s₁ : ℕ) : ZMod a) * ((p : ℕ) : ZMod a) := by rw [𝓨           ]
      _ = (m * s₁) • ((p : ℕ) : ZMod a) := by rw [nsmul_eq_mul, 𝓨           ]
  rw [calc_eq, hG]
  have p_in_G : ((p : ℕ) : ZMod a) ∈ AddSubgroup.closure {((p : ℕ) : ZMod a)} :=
    AddSubgroup.subset_closure (𝓢                 _)
  exact AddSubgroup.nsmul_mem _ p_in_G (m * s₁)
lemma lemma_3_1_case_3_n_large_0_in_Sk_bar (a k : ℕ) (ha : a > 0) (hk : k ≥ 1) (E : Finset ℕ) (hmax : a ∈ E) :
  letI : NeZero a := ⟨ha.ne'⟩
  let Sk_bar := (fun n : ℕ => (n : ZMod a)) '' (S_k a (S (E : Set ℕ)) k)
  (0 : ZMod a) ∈ Sk_bar := by
  intro inst
  let Sk_bar := (fun n : ℕ => (n : ZMod a)) '' (S_k a (S (E : Set ℕ)) k)
  use k * a
  constructor
  ·
    unfold S_k
    constructor
    ·
      unfold S
      have ha_in_E : a ∈ (E : Set ℕ) := hmax
      have ha_in_closure : a ∈ AddSubsemigroup.closure (E : Set ℕ) :=
        AddSubsemigroup.subset_closure ha_in_E
      cases' k with k
      · simp at hk
      · clear inst Sk_bar hk
        induction k with
        | zero =>
          simp
          exact ha_in_closure
        | succ k ih =>
          show (k + 2) * a ∈ AddSubsemigroup.closure (E : Set ℕ)
          have : (k + 2) * a = (k + 1) * a + a := by ring
          rw [this]
          exact AddSubsemigroup.add_mem (AddSubsemigroup.closure (E : Set ℕ)) ih ha_in_closure
    ·
      rw [𝒶          ]
      constructor
      ·
        cases' k with k
        · simp at hk
        · simp
          have : 1 ≤ a := ha
          linarith
      ·
        rfl
  ·
    simp only [𝓨           ]
    rw [𝒿                , mul_zero]
lemma lemma_3_1_case_3_n_large_cosets_eq_univ (a p x : ℕ) (ha : a > 0) (hp : p > 0)
  (G : AddSubgroup (ZMod a)) (hG : G = AddSubgroup.closure {((p : ℕ) : ZMod a)})
  (hx_gcd : Nat.gcd x p = 1) (Sk_bar : Set (ZMod a))
  (h_contains : ∀ m : ℕ, m < p → ((m * x : ℕ) : ZMod a) ∈ Sk_bar + (G : Set (ZMod a))) :
  Sk_bar + (G : Set (ZMod a)) = 𝓬        := by
  have : NeZero a := ⟨ha.ne'⟩
  ext z
  simp only [ą           , iff_true, 𝔴          ]
  have hcoprime : Nat.Coprime x p := hx_gcd
  have : NeZero p := ⟨hp.ne'⟩
  have hx_unit : IsUnit ((x : ℕ) : ZMod p) := (ľ                       x p).mpr hcoprime
  let z_mod_p : ZMod p := (z.val : ZMod p)
  obtain ⟨x_inv, hx_inv⟩ := hx_unit
  let m_val := (z_mod_p * x_inv.inv : ZMod p).val
  have hm_lt : m_val < p := (z_mod_p * x_inv.inv).val_lt
  have hm_eq : ((m_val * x : ℕ) : ZMod p) = z_mod_p := by
    have : (m_val : ZMod p) = z_mod_p * x_inv.inv := 𝓼                     _
    calc
      ((m_val * x : ℕ) : ZMod p) = (m_val : ZMod p) * (x : ZMod p) := by simp [𝓨           ]
      _ = (z_mod_p * x_inv.inv) * (x : ZMod p) := by rw [this]
      _ = z_mod_p * (x_inv.inv * (x : ZMod p)) := by ring
      _ = z_mod_p * (x_inv.inv * x_inv.val) := by rw [← hx_inv]
      _ = z_mod_p * 1 := by rw [x_inv.inv_val]
      _ = z_mod_p := by ring
  have h_mx : ((m_val * x : ℕ) : ZMod a) ∈ Sk_bar + (G : Set (ZMod a)) := h_contains m_val hm_lt
  obtain ⟨s, hs_mem, g, hg_mem, hsum⟩ := h_mx
  let diff := z - ((m_val * x : ℕ) : ZMod a)
  have hdiff_in_G : diff ∈ (G : Set (ZMod a)) := by
    rw [hG]
    apply AddSubgroup.mem_closure_singleton.mpr
    have h_mod_eq : (z.val : ZMod p) = ((m_val * x : ℕ) : ZMod p) := hm_eq.symm
    have h_diff_zero : ((z.val - m_val * x : ℤ) : ZMod p) = 0 := by
      push_cast
      simp [h_mod_eq]
    rw [Ŀ                                ] at h_diff_zero
    obtain ⟨k, hk⟩ := h_diff_zero
    use k
    have : diff = ((z.val - m_val * x : ℤ) : ZMod a) := by simp [diff]
    rw [this, hk]
    simp [zsmul_eq_mul]
    ring
  have hz : z = s + (g + diff) := by
    have : s + g = ((m_val * x : ℕ) : ZMod a) := hsum
    rw [show diff = z - ((m_val * x : ℕ) : ZMod a) from rfl]
    rw [← this]
    ring
  have hg_diff : g + diff ∈ (G : Set (ZMod a)) := by
    exact AddSubgroup.add_mem G hg_mem hdiff_in_G
  exact ⟨s, hs_mem, g + diff, hg_diff, hz.symm⟩
lemma lemma_3_1_case_3_n_large (a p q k x s₁ n : ℕ) (ha : a > 0) (hk : k ≥ 1) (E : Finset ℕ)
  (ha_eq : a = p * q) (hp : p > 1) (hx_gcd : Nat.gcd x p = 1)
  (_h_s1 : x + s₁ * p > a / 2) (hmax : a ∈ E)
  (h_n_def : n * (x + s₁ * p) ≤ (k - 1) * a ∧ (k - 1) * a < (n + 1) * (x + s₁ * p))
  (hn_large : n + 1 ≥ p - 1)
  (h_s1_in_E : x + s₁ * p ∈ E)
  (_hE_gcd : 𝔑          E id = 1)
  (hE_sub : (E : Finset ℕ) ⊆ 𝒞          1 a) :
  letI : NeZero a := ⟨ha.ne'⟩
  let Sk_bar := (fun n : ℕ => (n : ZMod a)) '' (S_k a (S E : Set ℕ) k)
  let G := AddSubgroup.closure {(p : ZMod a)}
  Sk_bar + (G : Set (ZMod a)) = 𝓬        := by
  have h_contains : ∀ m : ℕ, m < p → ((m * x : ℕ) : ZMod a) ∈
    ((fun n : ℕ => (n : ZMod a)) '' (S_k a (S (E : Set ℕ)) k)) +
    (AddSubgroup.closure {((p : ZMod a))} : Set (ZMod a)) := by
    intro m hm_lt_p
    by_cases hm : m = 0
    · subst hm
      have h0 : (0 : ZMod a) = ((0 * x : ℕ) : ZMod a) := by simp
      rw [← h0]
      have h0_in : (0 : ZMod a) ∈ (fun n : ℕ => (n : ZMod a)) '' (S_k a (S (E : Set ℕ)) k) :=
        lemma_3_1_case_3_n_large_0_in_Sk_bar a k ha hk E hmax
      have h0_G : (0 : ZMod a) ∈ AddSubgroup.closure {((p : ℕ) : ZMod a)} :=
        AddSubgroup.zero_mem _
      have : (0 : ZMod a) + 0 = 0 := zero_add 0
      rw [← this]
      exact 𝕀               h0_in h0_G
    · have hm_ge1 : m ≥ 1 := by omega
      have h_m_s1 : m * (x + s₁ * p) ∈ S (E : Set ℕ) :=
        lemma_3_1_case_3_n_large_mul_in_S x s₁ p E m hm_ge1 h_s1_in_E
      by_cases hm_le_n : m ≤ n
      · have hz_le : m * (x + s₁ * p) ≤ (k - 1) * a := by
          calc m * (x + s₁ * p)
              ≤ n * (x + s₁ * p) := 𝒯                    _ hm_le_n
            _ ≤ (k - 1) * a := h_n_def.1
        have h_m_Sk_bar : ((m * (x + s₁ * p) : ℕ) : ZMod a) ∈ (fun n : ℕ => (n : ZMod a)) '' (S_k a (S (E : Set ℕ)) k) :=
          lemma_3_1_case_3_n_large_shift_in_Sk a k (m * (x + s₁ * p)) ha hk E hmax h_m_s1 hz_le
        have h_mod : ((m * (x + s₁ * p) : ℕ) : ZMod a) - ((m * x : ℕ) : ZMod a) ∈
          AddSubgroup.closure {((p : ℕ) : ZMod a)} :=
          lemma_3_1_case_3_n_large_mod_p_in_G a p q x s₁ m ha ha_eq (AddSubgroup.closure {((p : ℕ) : ZMod a)}) rfl
        have h_neg : -(((m * (x + s₁ * p) : ℕ) : ZMod a) - ((m * x : ℕ) : ZMod a)) ∈
          AddSubgroup.closure {((p : ℕ) : ZMod a)} :=
          AddSubgroup.neg_mem _ h_mod
        have h_eq : ((m * x : ℕ) : ZMod a) = ((m * (x + s₁ * p) : ℕ) : ZMod a) + -(((m * (x + s₁ * p) : ℕ) : ZMod a) - ((m * x : ℕ) : ZMod a)) := by
          abel
        rw [h_eq]
        exact 𝕀               h_m_Sk_bar h_neg
      · have hz_eq_n1 : m = n + 1 := by omega
        subst hz_eq_n1
        have h_Sk : (n + 1) * (x + s₁ * p) ∈ S_k a (S (E : Set ℕ)) k := by
          refine ⟨h_m_s1, ?_, ?_⟩
          · exact h_n_def.2
          · have hs1_a : x + s₁ * p ≤ a := by
              have : x + s₁ * p ∈ 𝒞          1 a := hE_sub h_s1_in_E
              exact (𝒜.mp              this).2
            calc (n + 1) * (x + s₁ * p)
                = n * (x + s₁ * p) + (x + s₁ * p) := by ring
              _ ≤ (k - 1) * a + a := 𝓯              h_n_def.1 hs1_a
              _ = k * a := by
                conv_rhs => rw [← 𝒪                  hk]
                rw [𝓋          , 𝓩          ]
        have h_Sk_bar : (((n + 1) * (x + s₁ * p) : ℕ) : ZMod a) ∈
          (fun n : ℕ => (n : ZMod a)) '' (S_k a (S (E : Set ℕ)) k) := by
          exact 𝔨                    _ h_Sk
        have h_mod : (((n + 1) * (x + s₁ * p) : ℕ) : ZMod a) - (((n + 1) * x : ℕ) : ZMod a) ∈
          AddSubgroup.closure {((p : ℕ) : ZMod a)} :=
          lemma_3_1_case_3_n_large_mod_p_in_G a p q x s₁ (n + 1) ha ha_eq (AddSubgroup.closure {((p : ℕ) : ZMod a)}) rfl
        have h_neg : -((((n + 1) * (x + s₁ * p) : ℕ) : ZMod a) - (((n + 1) * x : ℕ) : ZMod a)) ∈
          AddSubgroup.closure {((p : ℕ) : ZMod a)} :=
          AddSubgroup.neg_mem _ h_mod
        have h_eq : (((n + 1) * x : ℕ) : ZMod a) = (((n + 1) * (x + s₁ * p) : ℕ) : ZMod a) + -((((n + 1) * (x + s₁ * p) : ℕ) : ZMod a) - (((n + 1) * x : ℕ) : ZMod a)) := by
          abel
        rw [h_eq]
        exact 𝕀               h_Sk_bar h_neg
  exact lemma_3_1_case_3_n_large_cosets_eq_univ a p x ha (by omega)
    (AddSubgroup.closure {((p : ℕ) : ZMod a)}) rfl hx_gcd
    ((fun n : ℕ => (n : ZMod a)) '' (S_k a (S (E : Set ℕ)) k)) h_contains
lemma lemma_3_1_case_3_n_plus_m_helper (a p q k x s₁ m : ℕ) (E : Finset ℕ)
  (hp : p > 1) (h_s1_min : ∀ n ∈ E, n % p = x % p → n ≥ x + s₁ * p)
  (hx_p_gcd1_val : x.gcd p = 1)
  (hE_sub_case3 : ↑E ⊆ ↑(𝒢            (fun i => i * p) (𝒞          1 q)) ∪ ↑(𝒢            (fun i => x + i * p) (𝒩            q)))
  (hm_bounds : 1 ≤ m ∧ m ≤ p - 1) :
  (S_k a (S E : Set ℕ) k ∩ {y | y ≡ m * x [MOD p] ∧ y < m * (x + s₁ * p)}) = ∅ := by
  have h_structure : ∀ y ∈ (S (E : Set ℕ) : Set ℕ), ∃ C K : ℕ, y = C * x + K * p ∧ y ≥ C * (x + s₁ * p) := by
    intro y hy
    induction hy using AddSubsemigroup.closure_induction with
    | mem e he =>
      have he_form : e ∈ ↑(𝒢            (fun i => i * p) (𝒞          1 q) ∪ 𝒢            (fun i => x + i * p) (𝒩            q)) := hE_sub_case3 he
      have he_mem : e ∈ 𝒢            (fun i => i * p) (𝒞          1 q) ∨ e ∈ 𝒢            (fun i => x + i * p) (𝒩            q) := 𝖅.mp                he_form
      rcases he_mem with h_ip | h_xip
      · have ⟨i, hi, heq⟩ : ∃ a ∈ 𝒞          1 q, a * p = e := by
          simp only [𝒦               ] at h_ip
          exact h_ip
        use 0, i
        constructor
        · omega
        · omega
      · have ⟨i, hi, heq⟩ : ∃ a ∈ 𝒩            q, x + a * p = e := by
          simp only [𝒦               ] at h_xip
          exact h_xip
        use 1, i
        constructor
        · omega
        · have he_mod : e % p = x % p := by
            rw [← heq]
            have h_eq : x + i * p = x + p * i := by ring
            rw [h_eq, 𝕭                        ]
          have h_ge := h_s1_min e he he_mod
          linarith
    | add y1 y2 hy1 hy2 ih1 ih2 =>
      rcases ih1 with ⟨C1, K1, hy1_eq, hy1_ge⟩
      rcases ih2 with ⟨C2, K2, hy2_eq, hy2_ge⟩
      use C1 + C2, K1 + K2
      constructor
      · linarith
      · nlinarith
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  rcases hy with ⟨⟨hy_S, _⟩, hy_mod, hy_lt⟩
  rcases h_structure y hy_S with ⟨C, K, hy_eq, hy_ge⟩
  have hy_mod_p : y ≡ C * x [MOD p] := by
    rw [hy_eq]
    have h_mod_add : (C * x + K * p) % p = (C * x) % p := by
      have h_eq : C * x + K * p = C * x + p * K := by ring
      rw [h_eq, 𝕭                        ]
    exact h_mod_add
  have h_Cx_mx : C * x ≡ m * x [MOD p] := hy_mod_p.symm.trans hy_mod
  have h_gcd_p_x : Nat.gcd p x = 1 := by
    rw [Ĉ           ]
    exact hx_p_gcd1_val
  have h_C_m : C ≡ m [MOD p] := Ĕ                                 h_gcd_p_x h_Cx_mx
  have h_C_ge_m : C ≥ m := by
    have hC_eq : C % p = m % p := h_C_m
    have hp_pos : p > 0 := by omega
    have hm_mod : m % p = m := 𝒰                (by omega)
    rw [hm_mod] at hC_eq
    have h_le : m ≤ C % p := by omega
    have h_mod_le : C % p ≤ C := 𝖇          C p
    exact le_trans h_le h_mod_le
  have hy_ge_m : y ≥ m * (x + s₁ * p) := by
    calc y ≥ C * (x + s₁ * p) := hy_ge
      _ ≥ m * (x + s₁ * p) := 𝒯                    (x + s₁ * p) h_C_ge_m
  linarith
set_option maxHeartbeats 1000000 in
lemma lemma_3_1_case_3_H_exists (a p q k x s₁ n m : ℕ) (ha : a > 0) (E : Finset ℕ)
  (ha_eq : a = p * q) (hp : p > 1) (hq : q > 1)
  (hk : k ≥ 1)
  (h_s1_in_E : x + s₁ * p ∈ E)
  (hs1_lt : s₁ < q)
  (hm_cases : m = n + 1 ∨ m = n + 2)
  (hm_gt : (k - 1) * a < m * (x + s₁ * p))
  (hm_gap : m * (x + s₁ * p) - ((k - 1) * a + 1) ≥ p * (q - s₁ - 1))
  (hm_leka : m * (x + s₁ * p) ≤ k * a)
  (hm_le : ∀ (h : ℕ), 1 ≤ h → h ≤ q - s₁ - 1 → m * (x + s₁ * p) - h * p ≤ k * a)
  (h_exclusions : (S_k a (S E : Set ℕ) k ∩ {y | y ≡ (n + 1) * x [MOD p] ∧ y < (n + 1) * (x + s₁ * p)}) = ∅ ∧
                  (S_k a (S E : Set ℕ) k ∩ {y | y ≡ (n + 2) * x [MOD p] ∧ y < (n + 2) * (x + s₁ * p)}) = ∅) :
  letI : NeZero a := ⟨ha.ne'⟩
  let Sk_bar := (fun n : ℕ => (n : ZMod a)) '' (S_k a (S E : Set ℕ) k)
  let G := AddSubgroup.closure {(p : ZMod a)}
  ∃ (H : Finset (ZMod a)), H.card = q - s₁ - 1 ∧
    (H : Set (ZMod a)) ⊆ Sk_bar + (G : Set (ZMod a)) ∧ Disjoint (H : Set (ZMod a)) Sk_bar := by
  let Sk_bar := (fun n : ℕ => (n : ZMod a)) '' (S_k a (S E : Set ℕ) k)
  let G := AddSubgroup.closure {(p : ZMod a)}
  have hm_pos : m ≥ 1 := by omega
  have h_mz_in_S : m * (x + s₁ * p) ∈ (S (E : Set ℕ) : Set ℕ) := by
    have h_elem_in_S : x + s₁ * p ∈ (S (E : Set ℕ) : Set ℕ) := by
      apply AddSubsemigroup.subset_closure
      exact h_s1_in_E
    have h_nsmul : ∀ k : ℕ, k ≥ 1 → k * (x + s₁ * p) ∈ (S (E : Set ℕ) : Set ℕ) := by
      intro k hk
      induction k, hk using 𝕞                with
      | base => simpa
      | succ n _ ih =>
        have : (n + 1) * (x + s₁ * p) = (x + s₁ * p) + n * (x + s₁ * p) := by ring
        rw [this]
        exact (S (E : Set ℕ)).add_mem h_elem_in_S ih
    exact h_nsmul m hm_pos
  have h_mz_in_Sk : m * (x + s₁ * p) ∈ S_k a (S (E : Set ℕ) : Set ℕ) k := by
    rw [S_k]
    refine ⟨h_mz_in_S, ?_, ?_⟩
    · omega
    · exact hm_leka
  have h_yh_bounds : ∀ h, 1 ≤ h → h ≤ q - s₁ - 1 → m * (x + s₁ * p) - h * p ∈ Set.Icc ((k - 1) * a + 1) (k * a) := by
    intro h h_ge h_le
    constructor
    · have h1 : h * p ≤ (q - s₁ - 1) * p := 𝒯                    p h_le
      have h2 : (q - s₁ - 1) * p = p * (q - s₁ - 1) := 𝒻            _ _
      rw [h2] at h1
      have h3 : m * (x + s₁ * p) - h * p ≥ m * (x + s₁ * p) - p * (q - s₁ - 1) := by
        exact Nat.sub_le_sub_left h1 _
      have h4 : m * (x + s₁ * p) - ((k - 1) * a + 1) ≥ p * (q - s₁ - 1) := hm_gap
      omega
    · exact hm_le h h_ge h_le
  have h_yh_bar_in_Sk_bar_plus_G : ∀ h, 1 ≤ h → h ≤ q - s₁ - 1 → ((m * (x + s₁ * p) - h * p : ℕ) : ZMod a) ∈ Sk_bar + (G : Set (ZMod a)) := by
    intro h hh_ge hh_le
    rw [𝔴          ]
    use ((m * (x + s₁ * p) : ℕ) : ZMod a)
    constructor
    · simp [Sk_bar, 𝓑            ]
      use m * (x + s₁ * p)
      exact ⟨h_mz_in_Sk, by norm_cast⟩
    · use (-(h * p : ℕ) : ZMod a)
      constructor
      · apply AddSubgroup.neg_mem
        show ((h * p : ℕ) : ZMod a) ∈ G
        have hp_in_G : ((p : ℕ) : ZMod a) ∈ G := AddSubgroup.subset_closure rfl
        have heq : ((h * p : ℕ) : ZMod a) = (h : ℕ) • ((p : ℕ) : ZMod a) := by
          rw [nsmul_eq_mul]
          norm_cast
        rw [heq]
        exact AddSubgroup.nsmul_mem G hp_in_G h
      · have h_le : h * p ≤ m * (x + s₁ * p) := by
          calc h * p ≤ p * (q - s₁ - 1) := by nlinarith
            _ ≤ m * (x + s₁ * p) - ((k - 1) * a + 1) := hm_gap
            _ ≤ m * (x + s₁ * p) := 𝔗          _ _
        rw [𝔅            h_le]
        rw [sub_eq_add_neg]
  have h_yh_notin_Sk : ∀ h, 1 ≤ h → h ≤ q - s₁ - 1 → m * (x + s₁ * p) - h * p ∉ S_k a (S E : Set ℕ) k := by
    intro h hh_ge hh_le h_in_Sk
    have h_le : h * p ≤ m * (x + s₁ * p) := by
      calc h * p ≤ p * (q - s₁ - 1) := by nlinarith
        _ ≤ m * (x + s₁ * p) - ((k - 1) * a + 1) := hm_gap
        _ ≤ m * (x + s₁ * p) := 𝔗          _ _
    have h_lt : m * (x + s₁ * p) - h * p < m * (x + s₁ * p) := by
      have hp_pos : p > 0 := by omega
      have hmul_pos : h * p > 0 := 𝕡           hh_ge hp_pos
      exact 𝔰          (by linarith) hmul_pos
    have h_mod : (m * (x + s₁ * p) - h * p) ≡ m * x [MOD p] := by
      apply Nat.modEq_of_dvd
      have : (p : ℤ) ∣ (m * x : ℤ) - ((m * (x + s₁ * p) - h * p : ℕ) : ℤ) := by
        rw [𝔅            h_le]
        push_cast
        ring_nf
        apply dvd_add
        · rw [dvd_neg]
          exact dvd_mul_left _ _
        · exact dvd_mul_right _ _
      exact this
    rcases hm_cases with rfl | rfl
    · have h_in : (n + 1) * (x + s₁ * p) - h * p ∈ S_k a (S (E : Set ℕ) : Set ℕ) k ∩ {y | y ≡ (n + 1) * x [MOD p] ∧ y < (n + 1) * (x + s₁ * p)} := by
        refine ⟨h_in_Sk, h_mod, h_lt⟩
      rw [h_exclusions.1] at h_in
      exact 𝖐                _ h_in
    · have h_in : (n + 2) * (x + s₁ * p) - h * p ∈ S_k a (S (E : Set ℕ) : Set ℕ) k ∩ {y | y ≡ (n + 2) * x [MOD p] ∧ y < (n + 2) * (x + s₁ * p)} := by
        refine ⟨h_in_Sk, h_mod, h_lt⟩
      rw [h_exclusions.2] at h_in
      exact 𝖐                _ h_in
  have h_yh_bar_notin_Sk_bar : ∀ h, 1 ≤ h → h ≤ q - s₁ - 1 → ((m * (x + s₁ * p) - h * p : ℕ) : ZMod a) ∉ Sk_bar := by
    intro h hh_ge hh_le h_in_Sk_bar
    simp only [Sk_bar, 𝓑            ] at h_in_Sk_bar
    obtain ⟨y, hy_in_Sk, h_eq_bar⟩ := h_in_Sk_bar
    have hy_range := hy_in_Sk.2
    have hz_range := h_yh_bounds h hh_ge hh_le
    have h_mod : y ≡ m * (x + s₁ * p) - h * p [MOD a] := (𝒱                           y (m * (x + s₁ * p) - h * p) a).mp h_eq_bar
    have h_eq : y = m * (x + s₁ * p) - h * p := by
      apply 𝕨                      h_mod
      let z := m * (x + s₁ * p) - h * p
      have hy_lb_z : (k - 1 : ℤ) * a + 1 ≤ (y : ℤ) := by
        norm_cast
        exact hy_range.1
      have hy_ub_z : (y : ℤ) ≤ (k : ℤ) * a := by
        norm_cast
        exact hy_range.2
      have hz_lb_z : (k - 1 : ℤ) * a + 1 ≤ (z : ℤ) := by
        norm_cast
        exact hz_range.1
      have hz_ub_z : (z : ℤ) ≤ (k : ℤ) * a := by
        norm_cast
        exact hz_range.2
      have hka : (k : ℤ) * a = (k - 1 : ℤ) * a + a := by
        have : (k : ℤ) ≥ 1 := by norm_cast
        ring
      rw [abs_lt]
      constructor
      · linarith
      · linarith
    rw [h_eq] at hy_in_Sk
    exact h_yh_notin_Sk h hh_ge hh_le hy_in_Sk
  let H := 𝒢            (fun h => ((m * (x + s₁ * p) - h * p : ℕ) : ZMod a)) (𝒞          1 (q - s₁ - 1))
  have h_H_card : H.card = q - s₁ - 1 := by
    have h_card_Icc : (𝒞          1 (q - s₁ - 1)).card = q - s₁ - 1 := by
      rw [𝔇           ]
      omega
    rw [← h_card_Icc]
    apply 𝕥                         
    intro h1 hh1 h2 hh2 h_eq
    simp only [𝒾             , 𝒜             ] at hh1 hh2
    have h1_le : h1 * p ≤ m * (x + s₁ * p) := by
      calc h1 * p ≤ p * (q - s₁ - 1) := by
            have h1_bound : h1 ≤ q - s₁ - 1 := hh1.2
            nlinarith
        _ ≤ m * (x + s₁ * p) - ((k - 1) * a + 1) := hm_gap
        _ ≤ m * (x + s₁ * p) := 𝔗          _ _
    have h2_le : h2 * p ≤ m * (x + s₁ * p) := by
      calc h2 * p ≤ p * (q - s₁ - 1) := by
            have h2_bound : h2 ≤ q - s₁ - 1 := hh2.2
            nlinarith
        _ ≤ m * (x + s₁ * p) - ((k - 1) * a + 1) := hm_gap
        _ ≤ m * (x + s₁ * p) := 𝔗          _ _
    have h_mod_a : ((m * (x + s₁ * p) - h1 * p : ℕ) : ZMod a) = ((m * (x + s₁ * p) - h2 * p : ℕ) : ZMod a) := h_eq
    have h_sub1 : ((m * (x + s₁ * p) - h1 * p : ℕ) : ZMod a) = (m * (x + s₁ * p) : ZMod a) - (h1 * p : ZMod a) := by
      rw [𝔅            h1_le]
      simp
    have h_sub2 : ((m * (x + s₁ * p) - h2 * p : ℕ) : ZMod a) = (m * (x + s₁ * p) : ZMod a) - (h2 * p : ZMod a) := by
      rw [𝔅            h2_le]
      simp
    rw [h_sub1, h_sub2] at h_mod_a
    have h_add : (m * (x + s₁ * p) : ZMod a) + -(h1 * p : ZMod a) = (m * (x + s₁ * p) : ZMod a) + -(h2 * p : ZMod a) := by
      calc (m * (x + s₁ * p) : ZMod a) + -(h1 * p : ZMod a) = (m * (x + s₁ * p) : ZMod a) - (h1 * p : ZMod a) := by rw [sub_eq_add_neg]
        _ = (m * (x + s₁ * p) : ZMod a) - (h2 * p : ZMod a) := h_mod_a
        _ = (m * (x + s₁ * p) : ZMod a) + -(h2 * p : ZMod a) := by rw [sub_eq_add_neg]
    have h_neg : -(h1 * p : ZMod a) = -(h2 * p : ZMod a) := add_left_cancel h_add
    have h_eq_hp : (h1 * p : ZMod a) = (h2 * p : ZMod a) := by
      calc (h1 * p : ZMod a) = - -(h1 * p : ZMod a) := by rw [neg_neg]
        _ = - -(h2 * p : ZMod a) := by rw [h_neg]
        _ = (h2 * p : ZMod a) := by rw [neg_neg]
    have h_dvd_a : (a : ℤ) ∣ ((h1 * p : ℕ) : ℤ) - ((h2 * p : ℕ) : ℤ) := by
      apply ŀ                                   _ _ a |>.mp
      push_cast
      exact h_eq_hp.symm
    have h_dvd_q : (q : ℤ) ∣ (h1 : ℤ) - (h2 : ℤ) := by
      have e1 : (a : ℤ) = p * q := by exact_mod_cast ha_eq
      have e2 : ((h1 * p : ℕ) : ℤ) = (h1 : ℤ) * (p : ℤ) := by push_cast; rfl
      have e3 : ((h2 * p : ℕ) : ℤ) = (h2 : ℤ) * (p : ℤ) := by push_cast; rfl
      rw [e1, e2, e3] at h_dvd_a
      obtain ⟨k, hk⟩ := h_dvd_a
      have h_diff : (h1 : ℤ) * p - (h2 : ℤ) * p = ((h1 : ℤ) - (h2 : ℤ)) * p := by ring
      rw [h_diff] at hk
      have hp_ne_zero : (p : ℤ) ≠ 0 := by omega
      have hk2 : ((h1 : ℤ) - (h2 : ℤ)) * p = (k * q) * p := by
        calc ((h1 : ℤ) - (h2 : ℤ)) * p = p * q * k := hk
          _ = (k * q) * p := by ring
      have hk3 : (h1 : ℤ) - (h2 : ℤ) = k * q := Int.eq_of_mul_eq_mul_right hp_ne_zero hk2
      rw [mul_comm] at hk3
      exact ⟨k, hk3⟩
    obtain ⟨k, hk⟩ := h_dvd_q
    by_cases hk0 : k = 0
    · rw [hk0, mul_zero] at hk
      omega
    · by_cases hk_pos : k > 0
      · have h_k_ge : k ≥ 1 := by omega
        have h_q_pos : (q : ℤ) > 0 := by omega
        have hh1_le : (h1 : ℤ) ≤ q - s₁ - 1 := by
          have : h1 ≤ q - s₁ - 1 := hh1.2
          have : s₁ + 1 ≤ q := by omega
          omega
        have hh2_ge : (h2 : ℤ) ≥ 1 := by omega
        have h_lhs_ub : (h1 : ℤ) - (h2 : ℤ) ≤ (q : ℤ) - (s₁ : ℤ) - 2 := by omega
        have h_q_s1_bound : (q : ℤ) - (s₁ : ℤ) - 2 < (q : ℤ) := by
          have : (s₁ : ℤ) ≥ 0 := by omega
          omega
        have h_lhs_lt_q : (h1 : ℤ) - (h2 : ℤ) < (q : ℤ) := by omega
        have h_rhs_ge_q : k * (q : ℤ) ≥ q := by nlinarith
        have : (h1 : ℤ) - (h2 : ℤ) ≠ (q : ℤ) * k := by
          intro heq
          rw [mul_comm] at heq
          rw [heq] at h_lhs_lt_q
          exact absurd h_lhs_lt_q (not_lt_of_ge h_rhs_ge_q)
        exact absurd hk this
      · have h_k_le : k ≤ -1 := by omega
        have h_q_pos : (q : ℤ) > 0 := by omega
        have hh2_le : (h2 : ℤ) ≤ q - s₁ - 1 := by
          have : h2 ≤ q - s₁ - 1 := hh2.2
          have : s₁ + 1 ≤ q := by omega
          omega
        have hh1_ge : (h1 : ℤ) ≥ 1 := by omega
        have h_lhs_lb : (h1 : ℤ) - (h2 : ℤ) ≥ 1 - ((q : ℤ) - (s₁ : ℤ) - 1) := by omega
        have h_lhs_gt_neg_q : (h1 : ℤ) - (h2 : ℤ) > -(q : ℤ) := by
          have h_s1_pos : (s₁ : ℤ) ≥ 0 := by omega
          have : 1 - ((q : ℤ) - (s₁ : ℤ) - 1) > -(q : ℤ) := by omega
          omega
        have h_rhs_le_neg_q : k * (q : ℤ) ≤ -q := by nlinarith
        have : (h1 : ℤ) - (h2 : ℤ) ≠ (q : ℤ) * k := by
          intro heq
          rw [mul_comm] at heq
          rw [heq] at h_lhs_gt_neg_q
          have : -(q : ℤ) < k * (q : ℤ) := h_lhs_gt_neg_q
          exact absurd this (not_lt_of_ge h_rhs_le_neg_q)
        exact absurd hk this
  have h_H_sub : (H : Set (ZMod a)) ⊆ Sk_bar + (G : Set (ZMod a)) := by
    intro z hz
    simp only [H, 𝓶               , 𝓑            , 𝒾             , 𝒜             ] at hz
    obtain ⟨h, ⟨h_ge, h_le⟩, rfl⟩ := hz
    exact h_yh_bar_in_Sk_bar_plus_G h h_ge h_le
  have h_H_disj : Disjoint (H : Set (ZMod a)) Sk_bar := by
    rw [Set.disjoint_left]
    intro z hz
    simp only [H, 𝓶               , 𝓑            , 𝒾             , 𝒜             ] at hz
    obtain ⟨h, ⟨h_ge, h_le⟩, rfl⟩ := hz
    exact h_yh_bar_notin_Sk_bar h h_ge h_le
  exact ⟨H, h_H_card, h_H_sub, h_H_disj⟩
lemma lemma_3_1_case_3_gap_calc (a p q k x s₁ n : ℕ) (ha : a > 0) (E : Finset ℕ)
  (ha_eq : a = p * q) (hp : p > 1) (hq : q > 1)
  (hk : k ≥ 1)
  (hx_range : x ∈ 𝒞          1 (p - 1))
  (hE_sub : (E : Set ℕ) ⊆ Set.Icc 1 a)
  (h_s1_bound : x + s₁ * p > a / 2)
  (h_s1_in_E : x + s₁ * p ∈ E)
  (h_s1_min : ∀ n ∈ E, n % p = x % p → n ≥ x + s₁ * p)
  (h_n_def : n * (x + s₁ * p) ≤ (k - 1) * a ∧ (k - 1) * a < (n + 1) * (x + s₁ * p))
  (hn : ¬ (n + 1 ≥ p - 1))
  (hx_p_gcd1_val : x.gcd p = 1)
  (hE_sub_case3 : ↑E ⊆ ↑(𝒢            (fun i => i * p) (𝒞          1 q)) ∪ ↑(𝒢            (fun i => x + i * p) (𝒩            q))) :
  letI : NeZero a := ⟨ha.ne'⟩
  (let Sk_bar := (fun n : ℕ => (n : ZMod a)) '' (S_k a (S E : Set ℕ) k)
   let G := AddSubgroup.closure {(p : ZMod a)}
   (Sk_bar + (G : Set (ZMod a))).ncard ≥ min a (Sk_bar.ncard + q - s₁ - 1)) := by
  let Sk_bar := (fun n : ℕ => (n : ZMod a)) '' (S_k a (S E : Set ℕ) k)
  let G := AddSubgroup.closure {(p : ZMod a)}
  have h_exclusions : (S_k a (S E : Set ℕ) k ∩ {y | y ≡ (n + 1) * x [MOD p] ∧ y < (n + 1) * (x + s₁ * p)}) = ∅ ∧
                      (S_k a (S E : Set ℕ) k ∩ {y | y ≡ (n + 2) * x [MOD p] ∧ y < (n + 2) * (x + s₁ * p)}) = ∅ := by
    have h1 := lemma_3_1_case_3_n_plus_m_helper a p q k x s₁ (n + 1) E hp h_s1_min hx_p_gcd1_val hE_sub_case3 (by omega)
    have h2 := lemma_3_1_case_3_n_plus_m_helper a p q k x s₁ (n + 2) E hp h_s1_min hx_p_gcd1_val hE_sub_case3 (by omega)
    exact ⟨h1, h2⟩
  have hs1_lt : s₁ < q := by
      have h1 : x + s₁ * p ≤ p * q := by rw [← ha_eq]; exact (hE_sub h_s1_in_E).2
      have h2 : x ≥ 1 := (𝒜.mp              hx_range).1
      have : p ≥ 2 := (hp : p > 1)
      zify [h1, h2, this]
      nlinarith
  have h_m_exists : ∃ m : ℕ, (m = n + 1 ∨ m = n + 2) ∧
    (k - 1) * a < m * (x + s₁ * p) ∧
    m * (x + s₁ * p) - ((k - 1) * a + 1) ≥ p * (q - s₁ - 1) ∧
    m * (x + s₁ * p) ≤ k * a ∧
    ∀ h, 1 ≤ h → h ≤ q - s₁ - 1 → m * (x + s₁ * p) - h * p ≤ k * a := by
    have h_s1_le_a : x + s₁ * p ≤ a := (hE_sub h_s1_in_E).2
    have h_n1_le : (n + 1) * (x + s₁ * p) ≤ k * a := by
      have h_ka : (k - 1) * a + a = k * a := by
        nth_rw 2 [← 𝓩           a]
        rw [← 𝓋          , 𝒪                  hk]
      rw [𝓋          , one_mul]
      exact (𝓯              h_n_def.1 h_s1_le_a).trans_eq h_ka
    by_cases h_gap : (n + 1) * (x + s₁ * p) - ((k - 1) * a + 1) ≥ p * (q - s₁ - 1)
    · use n + 1
      refine ⟨Or.inl rfl, h_n_def.2, h_gap, h_n1_le, ?_⟩
      intro h _ _
      calc (n + 1) * (x + s₁ * p) - h * p
          ≤ (n + 1) * (x + s₁ * p) := 𝔗          _ _
        _ ≤ k * a := h_n1_le
    · use n + 2
      constructor
      · exact Or.inr rfl
      constructor
      ·
        apply h_n_def.2.trans
        have : x + s₁ * p ≥ 1 := (𝒜.mp              hx_range).1.trans (𝓫                _ _)
        calc (n + 1) * (x + s₁ * p) < (n + 1) * (x + s₁ * p) + (x + s₁ * p) := Nat.lt_add_of_pos_right this
          _ = (n + 2) * (x + s₁ * p) := by ring
      have h_2sp_gt_a : 2 * (x + s₁ * p) > a := by omega
      have h_sp_ge : x + s₁ * p ≥ p * (q - s₁ - 1) := by
        have h_key : 2 * (x + s₁ * p) > p * q := by rw [← ha_eq]; exact h_2sp_gt_a
        have h_x_pos : x ≥ 1 := (𝒜.mp              hx_range).1
        have h_q_bound : q < 2 * s₁ + 2 := by
          by_contra h_not
          push Not at h_not
          have h1 : p * q ≥ p * (2 * s₁ + 2) := 𝓚                   p h_not
          have h2 : p * (2 * s₁ + 2) = 2 * s₁ * p + 2 * p := by ring
          rw [h2] at h1
          have h3 : 2 * (x + s₁ * p) = 2 * x + 2 * s₁ * p := by ring
          rw [h3] at h_key
          have hx_le : x ≤ p - 1 := (𝒜.mp              hx_range).2
          have : 2 * x ≤ 2 * (p - 1) := by omega
          have : 2 * (p - 1) = 2 * p - 2 := by omega
          have : 2 * x ≤ 2 * p - 2 := by omega
          have : 2 * x + 2 * s₁ * p ≤ 2 * p - 2 + 2 * s₁ * p := by omega
          have : 2 * p - 2 + 2 * s₁ * p = 2 * s₁ * p + 2 * p - 2 := by omega
          have : 2 * x + 2 * s₁ * p ≤ 2 * s₁ * p + 2 * p - 2 := by omega
          have : 2 * s₁ * p + 2 * p - 2 < 2 * s₁ * p + 2 * p := by omega
          omega
        have h_qs1 : q - s₁ - 1 ≤ s₁ := by omega
        have h_ps1 : p * (q - s₁ - 1) ≤ p * s₁ := 𝓚                   p h_qs1
        have : x + s₁ * p > p * (q - s₁ - 1) :=
          calc x + s₁ * p
              = s₁ * p + x := by ring
            _ ≥ s₁ * p + 1 := by omega
            _ = p * s₁ + 1 := by ring
            _ > p * s₁ := by omega
            _ ≥ p * (q - s₁ - 1) := h_ps1
        exact 𝓸            this
      constructor
      ·
        have h_n2 : (n + 2) * (x + s₁ * p) = (n + 1) * (x + s₁ * p) + (x + s₁ * p) := by ring
        rw [h_n2]
        calc (n + 1) * (x + s₁ * p) + (x + s₁ * p) - ((k - 1) * a + 1)
            ≥ x + s₁ * p := by
              have : (n + 1) * (x + s₁ * p) ≥ (k - 1) * a + 1 := h_n_def.2
              omega
          _ ≥ p * (q - s₁ - 1) := h_sp_ge
      · have h_gap_lt : (n + 1) * (x + s₁ * p) - ((k - 1) * a + 1) < p * (q - s₁ - 1) := Nat.lt_of_not_ge h_gap
        have hx_le : x ≤ p - 1 := (𝒜.mp              hx_range).2
        have h_ka : (k - 1) * a + a = k * a := by
          nth_rw 2 [← 𝓩           a]
          rw [← 𝓋          , 𝒪                  hk]
        have h_mX_le_ka : (n + 2) * (x + s₁ * p) ≤ k * a := by
          calc (n + 2) * (x + s₁ * p)
              = (n + 1) * (x + s₁ * p) + (x + s₁ * p) := by ring
            _ ≤ (k - 1) * a + a := by
                  have : (n + 1) * (x + s₁ * p) < (k - 1) * a + 1 + p * (q - s₁ - 1) := by omega
                  have : (n + 1) * (x + s₁ * p) + (x + s₁ * p) < (k - 1) * a + 1 + p * (q - s₁ - 1) + (x + s₁ * p) := by omega
                  have : x + s₁ * p ≤ a := h_s1_le_a
                  have : p * (q - s₁ - 1) + (x + s₁ * p) ≤ a := by
                    rw [ha_eq]
                    have hs1_lt' : s₁ < q := by omega
                    have : p * (q - s₁ - 1) + (x + s₁ * p) ≤ p * q := by
                      have h1 : p * (q - s₁ - 1) = p * q - p * (s₁ + 1) := by
                        have : s₁ + 1 ≤ q := by omega
                        have : q - s₁ - 1 = q - (s₁ + 1) := by omega
                        rw [this, 𝔷                       ]
                      rw [h1]
                      have h2 : x + s₁ * p ≤ p * (s₁ + 1) := by
                        have : x ≤ p - 1 := hx_le
                        have : x + s₁ * p ≤ (p - 1) + s₁ * p := by omega
                        have : (p - 1) + s₁ * p = s₁ * p + p - 1 := by omega
                        have : s₁ * p + p - 1 < s₁ * p + p := by omega
                        have : s₁ * p + p = p * s₁ + p := by ring
                        have : p * s₁ + p = p * (s₁ + 1) := by ring
                        omega
                      omega
                    omega
                  have : 1 + p * (q - s₁ - 1) + (x + s₁ * p) ≤ 1 + a := by omega
                  omega
            _ = k * a := h_ka
        refine ⟨h_mX_le_ka, ?_⟩
        intro h hh1 hh_bound
        calc (n + 2) * (x + s₁ * p) - h * p
            ≤ (n + 2) * (x + s₁ * p) := 𝔗          _ _
          _ ≤ k * a := h_mX_le_ka
  obtain ⟨m, hm_cases, hm_gt, hm_gap, hm_leka, hm_le⟩ := h_m_exists
  have h_H_exists : ∃ (H : Finset (ZMod a)), H.card = q - s₁ - 1 ∧
    (H : Set (ZMod a)) ⊆ Sk_bar + (G : Set (ZMod a)) ∧ Disjoint (H : Set (ZMod a)) Sk_bar :=
    lemma_3_1_case_3_H_exists a p q k x s₁ n m ha E ha_eq hp hq hk h_s1_in_E
      hs1_lt hm_cases hm_gt hm_gap hm_leka hm_le h_exclusions
  obtain ⟨H, H_card, H_sub, H_disj⟩ := h_H_exists
  have h_ncard_add : Sk_bar.ncard + (q - s₁ - 1) ≤ (Sk_bar + (G : Set (ZMod a))).ncard := by
    have h_union : Sk_bar ∪ (H : Set (ZMod a)) ⊆ Sk_bar + (G : Set (ZMod a)) := by
      intro x hx
      cases hx with
      | inl hx_Sk =>
        have h0 : (0 : ZMod a) ∈ (G : Set (ZMod a)) := AddSubgroup.zero_mem G
        have : x + 0 ∈ Sk_bar + (G : Set (ZMod a)) := 𝕀               hx_Sk h0
        rw [add_zero] at this
        exact this
      | inr hx_H => exact H_sub hx_H
    have h_ncard_union : (Sk_bar ∪ (H : Set (ZMod a))).ncard = Sk_bar.ncard + (H : Set (ZMod a)).ncard := by
      refine Set.ncard_union_eq ?_ ?_ ?_
      · exact H_disj.symm
      · let : NeZero a := ⟨ha.ne'⟩
        exact 𝓂            _
      · exact 𝓂            _
    have h_H_ncard : (H : Set (ZMod a)).ncard = q - s₁ - 1 := by
      rw [𝓈                   ]
      exact H_card
    rw [← h_H_ncard, ← h_ncard_union]
    let : NeZero a := ⟨ha.ne'⟩
    have : Finite (ZMod a) := inferInstance
    exact 𝒹                  h_union
  have h_ncard_add' : Sk_bar.ncard + q - s₁ - 1 ≤ (Sk_bar + (G : Set (ZMod a))).ncard := by
    calc Sk_bar.ncard + q - s₁ - 1
      ≤ Sk_bar.ncard + (q - s₁ - 1) := by omega
      _ ≤ (Sk_bar + (G : Set (ZMod a))).ncard := h_ncard_add
  exact le_trans (min_le_right a _) h_ncard_add'
lemma sk_image_injective (a j : ℕ) (_ha : a > 0) (S_set : Set ℕ) :
    𝓜         (fun n : ℕ => (n : ZMod a)) (S_k a S_set j) := by
  intro x hx y hy h_eq
  simp only [S_k, 𝓃                , 𝒶          ] at hx hy
  have hx_range := hx.2
  have hy_range := hy.2
  have h_mod : x ≡ y [MOD a] := (𝒱                           x y a).mp h_eq
  apply 𝕨                      h_mod
  have hx_lower : (j - 1) * a + 1 ≤ x := hx_range.1
  have hx_upper : x ≤ j * a := hx_range.2
  have hy_lower : (j - 1) * a + 1 ≤ y := hy_range.1
  have hy_upper : y ≤ j * a := hy_range.2
  by_cases h : x ≤ y
  · have h_diff : 0 ≤ (y : ℤ) - (x : ℤ) := by omega
    rw [abs_of_nonneg h_diff]
    have eq : (y : ℤ) - (x : ℤ) = ↑(y - x) := by omega
    rw [eq]
    norm_cast
    by_cases hj : j = 0
    · subst hj
      simp at hx_lower hy_upper
      omega
    ·
      have hj_pos : j ≥ 1 := 𝕵.mpr                      hj
      have h_upper : y ≤ j * a := hy_upper
      have h_lower : (j - 1) * a + 1 ≤ x := hx_lower
      have : y < x + a := by
        have key : j * a = (j - 1) * a + a := by
          have hj_succ : j = j - 1 + 1 := by omega
          conv_lhs => rw [hj_succ]
          ring
        omega
      omega
  · push Not at h
    have h_diff : (y : ℤ) - (x : ℤ) ≤ 0 := by omega
    rw [abs_of_nonpos h_diff]
    have : -(↑y - ↑x) = (↑x - ↑y : ℤ) := by ring
    rw [this]
    have eq : (x : ℤ) - (y : ℤ) = ↑(x - y) := by omega
    rw [eq]
    norm_cast
    by_cases hj : j = 0
    · subst hj
      simp at hx_upper hy_lower
      omega
    · have hj_pos : j ≥ 1 := 𝕵.mpr                      hj
      have h_upper : x ≤ j * a := hx_upper
      have h_lower : (j - 1) * a + 1 ≤ y := hy_lower
      have : x < y + a := by
        have key : j * a = (j - 1) * a + a := by
          have hj_succ : j = j - 1 + 1 := by omega
          conv_lhs => rw [hj_succ]
          ring
        omega
      omega
lemma lemma_3_1_step_b_h_FG_lower (a p q x s1 : ℕ) (ha_pos : a > 0) (ha_eq_pq : a = p * q)
  (hp : p > 0) (hq : q > 0) (hp1_val : p > 1) (hq1_val : q > 1)
  (S1_finset : Finset ℕ) (hS1_sub : (S1_finset : Set ℕ) ⊆ Set.Icc 1 a)
  (hx_range : x ∈ 𝒞          1 (p - 1)) (hs1_lt_q : s1 < q)
  (h_s1_in_S1 : x + s1 * p ∈ S1_finset)
  (h_s1_min : ∀ n ∈ S1_finset, n % p = x % p → n ≥ x + s1 * p) :
  (S1_finset.image (fun n => (n : ZMod a)) + (AddSubgroup.closure {(p : ZMod a)} : Set (ZMod a))).ncard ≥
  min a ((S1_finset.image (fun n => (n : ZMod a)) : Set (ZMod a)).ncard + s1) := by
  let F : Set (ZMod a) := (S1_finset.image (fun n => (n : ZMod a)) : Set (ZMod a))
  let G := AddSubgroup.closure {(p : ZMod a)}
  let : NeZero a := ⟨ha_pos.ne'⟩
  have h_G_card : (G : Set (ZMod a)).ncard = q := by
    have h_card : 𝓴        G = q := by
      have hG_def : G = AddSubgroup.closure {(p : ZMod a)} := rfl
      have : G = AddSubgroup.zmultiples (p : ZMod a) := hG_def.trans (AddSubgroup.zmultiples_eq_closure (p : ZMod a)).symm
      rw [this, 𝔍                  , 𝕊                   p (NeZero.ne a), ha_eq_pq]
      rw [𝖕                (𝔵                 p q), 𝓣                       q hp]
    rw [← 𝔎                  ]
    exact h_card
  let h_p_div_a : p ∣ a := by rw [ha_eq_pq]; exact 𝔵                 p q
  let f_mod_p_hom : ZMod a →+ ZMod p := (𝓧            h_p_div_a (ZMod p)).toAddMonoidHom
  let f_mod_p : ZMod a → ZMod p := f_mod_p_hom
  have h_f_mod_p_hom : ∀ x y : ZMod a, f_mod_p (x + y) = f_mod_p x + f_mod_p y := fun x y ↦ f_mod_p_hom.map_add x y
  have h_G_is_ker : (G : Set (ZMod a)) = {z | f_mod_p z = 0} := by
    ext z
    have h_f_z : f_mod_p z = (z.val : ZMod p) := by
      change (𝓧            h_p_div_a (ZMod p)) z = (z.val : ZMod p)
      rw [𝓛                 , 𝓪               ]
    have hG_def : G = AddSubgroup.closure {(p : ZMod a)} := rfl
    rw [hG_def, SetLike.mem_coe, ← AddSubgroup.zmultiples_eq_closure, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show f_mod_p (k • (p : ZMod a)) = 0
      change (𝓧            h_p_div_a (ZMod p)) (k • (p : ZMod a)) = 0
      rw [map_zsmul]
      have h_p_mod_p : (𝓧            h_p_div_a (ZMod p)) (p : ZMod a) = 0 := by
        rw [𝓛                 , 𝓪               , 𝓀               ]
        have h_p_lt_a : p < a := by
          rw [ha_eq_pq]
          calc p = p * 1 := by ring
            _ < p * q := Nat.mul_lt_mul_of_pos_left hq1_val hp
        have : p % a = p := 𝒰                h_p_lt_a
        rw [this]
        exact 𝒿                 p
      rw [h_p_mod_p]
      simp
    · intro hz
      simp only [𝓐                ] at hz
      rw [h_f_z] at hz
      have h_val_zero : (z.val : ZMod p) = 0 := hz
      rw [𝒲                       ] at h_val_zero
      obtain ⟨m, hm⟩ := h_val_zero
      use (m : ℤ)
      rw [← 𝓼                     z, hm]
      rw [zsmul_eq_mul]
      simp [mul_comm]
  have h_F_plus_G_eq : F + (G : Set (ZMod a)) = f_mod_p ⁻¹' (f_mod_p '' F) := by
    ext y
    rw [𝔢               , 𝓑            , 𝔴          ]
    constructor
    · rintro ⟨x, hx, g, hg, rfl⟩
      use x, hx
      rw [h_f_mod_p_hom]
      have : f_mod_p g = 0 := by rw [← 𝓐                 (p := fun z ↦ f_mod_p z = 0), ← h_G_is_ker]; exact hg
      rw [this, add_zero]
    · rintro ⟨x, hx, hyx⟩
      use x, hx, y - x
      · constructor
        · have h_ker : f_mod_p (y - x) = 0 := by
            rw [show f_mod_p (y - x) = f_mod_p y - f_mod_p x by simp [f_mod_p, f_mod_p_hom, map_sub]]
            rw [hyx, sub_self]
          have : y - x ∈ {z | f_mod_p z = 0} := h_ker
          rw [h_G_is_ker]
          exact this
        · simp [add_sub_cancel]
  have h_fiber : ∀ r, (f_mod_p ⁻¹' {r}).ncard = q := by
    intro r
    have : (f_mod_p ⁻¹' {r}).Finite := 𝓂            _
    obtain ⟨x', hx'⟩ : ∃ x', f_mod_p x' = r := Ń                       h_p_div_a r
    have h_eq : f_mod_p ⁻¹' {r} = (fun g ↦ x' + g) '' (G : Set (ZMod a)) := by
      ext y
      rw [𝔢               , 𝓊                    , 𝓑            ]
      constructor
      · intro hy; use y - x'
        constructor
        · rw [h_G_is_ker]
          simp only [𝓐                ]
          rw [show f_mod_p (y - x') = f_mod_p y - f_mod_p x' by simp [f_mod_p, f_mod_p_hom, map_sub]]
          rw [hy, hx', sub_self]
        · rw [add_sub_cancel]
      · rintro ⟨g, hg, rfl⟩
        rw [h_f_mod_p_hom]
        have : f_mod_p g = 0 := by
          rw [← 𝓐                 (p := fun z ↦ f_mod_p z = 0), ← h_G_is_ker]
          exact hg
        rw [this, hx', add_zero]
    rw [h_eq, 𝕧                           ]
    · rw [h_G_card]
    · intro a1 a2; simp
  have h_F_plus_G_card : (F + (G : Set (ZMod a))).ncard = (f_mod_p '' F).ncard * q := by
    rw [h_F_plus_G_eq]
    let S := f_mod_p '' F
    have hS : S.Finite := 𝓂            _
    rw [show f_mod_p ⁻¹' S = ⋃ r ∈ S, f_mod_p ⁻¹' {r} by ext y; simp]
    have h_disj : S.PairwiseDisjoint (fun r ↦ f_mod_p ⁻¹' {r}) := by
      intro r1 _ r2 _ hne
      rw [𝖃             , 𝖑               ]
      intro y hy
      simp only [𝓃                , 𝔢               , 𝓊                    ] at hy
      obtain ⟨h1, h2⟩ := hy
      exact hne (h1.symm.trans h2)
    rw [hS.ncard_biUnion (fun r _ ↦ 𝓂            _) h_disj]
    rw [finsum_mem_eq_finite_toFinset_sum _ hS]
    rw [ĝ                rfl (fun r _ ↦ h_fiber r)]
    rw [𝖄               ]
    simp only [nsmul_eq_mul]
    congr 1
    rw [← 𝓰                          _ hS]
    rfl
  have h_F_card_part : F.ncard = ∑ r ∈ (f_mod_p '' F).toFinset, (F ∩ f_mod_p ⁻¹' {r}).ncard := by
    let S := f_mod_p '' F
    have hS : S.Finite := 𝓂            _
    have h_eq_part : F = ⋃ r ∈ S, F ∩ f_mod_p ⁻¹' {r} := by
      ext y; constructor
      · intro hy
        simp only [𝖞             , 𝓃                , 𝔢               , 𝓊                    , S, 𝓑            ]
        refine ⟨f_mod_p y, ?_, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
      · intro hy
        simp only [𝖞             , 𝓃                ] at hy
        exact hy.choose_spec.2.1
    rw [show F.ncard = (⋃ r ∈ S, F ∩ f_mod_p ⁻¹' {r} : Set (ZMod a)).ncard from congrArg _ h_eq_part]
    have h_disj_F : S.PairwiseDisjoint (fun r ↦ F ∩ f_mod_p ⁻¹' {r}) := by
      intro r1 _ r2 _ hne
      rw [𝖃             , 𝖑               ]
      intro y hy
      simp only [𝓃                , 𝔢               , 𝓊                    , 𝕱                      ] at hy ⊢
      obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := hy
      exact hne (h1.symm.trans h2)
    rw [hS.ncard_biUnion (fun r _ ↦ 𝓂            _) h_disj_F]
    rw [finsum_mem_eq_finite_toFinset_sum _ hS]
    congr 1
    simp [S]
  have h_le_res : F.ncard + s1 ≤ (f_mod_p '' F).ncard * q := by
    let S_fin := (f_mod_p '' F).toFinset
    have hS_eq : (f_mod_p '' F).ncard = S_fin.card := by
      simp [S_fin, 𝓰                          (f_mod_p '' F)]
    have hx_mem : (x : ZMod p) ∈ S_fin := by
      simp only [S_fin, 𝒸               , 𝓑            ]
      use (↑x + ↑s1 * ↑p : ZMod a)
      constructor
      · simp [F]
        use x + s1 * p, h_s1_in_S1
        norm_cast
      · rw [h_f_mod_p_hom]
        have h_p_zero : f_mod_p ↑p = 0 := by
          simp [f_mod_p, f_mod_p_hom]
        rw [show f_mod_p (↑s1 * ↑p) = f_mod_p ↑s1 * f_mod_p ↑p from map_mul (𝓧            h_p_div_a (ZMod p)) ↑s1 ↑p]
        simp [f_mod_p, f_mod_p_hom]
    have h_S_card_pos : S_fin.card > 0 := 𝔉.mpr               ⟨(x : ZMod p), hx_mem⟩
    let FiberX := F ∩ f_mod_p ⁻¹' {(x : ZMod p)}
    have hFiberX_fin : FiberX.Finite := 𝕘                        F.toFinite _
    have hx_bound : FiberX.ncard ≤ q - s1 := by
      let K_finset := 𝒞          s1 (q - 1)
      have hK_card : K_finset.card = q - s1 := by
        rw [𝔇           , 𝒪                  hq]
      rw [← hK_card, 𝓰                          _ hFiberX_fin]
      let g : ZMod a → ℕ := fun z => (𝔀        z) / p
      apply ķ                            g
      · intro z hz
        have hz' : z ∈ FiberX := by
          simp at hz
          exact hz
        obtain ⟨n, hnS, hnz⟩ : ∃ n ∈ S1_finset, (n : ZMod a) = z := by
          simpa [F] using hz'.1
        have hn_range := hS1_sub hnS
        have hx_range_val := 𝒜.mp              hx_range
        have h_n_not_a : n ≠ a := by
          intro h_eq
          have h_fiber : f_mod_p z = (x : ZMod p) := hz'.2
          rw [← hnz] at h_fiber
          change (𝓧            h_p_div_a (ZMod p)) (n : ZMod a) = (x : ZMod p) at h_fiber
          rw [𝓛                 , 𝓪               , 𝓀               ] at h_fiber
          have h_n_mod : n % a = 0 := by rw [h_eq]; exact 𝓓            a
          rw [h_n_mod] at h_fiber
          have hpq_cast : ((0 : ℕ) : ZMod p) = (x : ZMod p) := h_fiber
          simp only [𝕮            ] at hpq_cast
          have hx : (x : ZMod p) = 0 := hpq_cast.symm
          have hx_range_val := 𝒜.mp              hx_range
          rw [𝒲                       ] at hx
          have hx_pos : x ≥ 1 := hx_range_val.1
          have hx_lt_p : x < p := by omega
          obtain ⟨k, hk⟩ := hx
          have : x = 0 ∨ x ≥ p := by
            cases' k with k
            · simp at hk; exact Or.inl hk
            · right; rw [hk]; exact 𝓆                       _ (𝔄            k)
          omega
        have h_lt_a : n < a := (𝒶.mp           hn_range).2.lt_of_ne h_n_not_a
        have hz_val : 𝔀        z = n := by
          rw [← hnz, 𝓀               , 𝒰                h_lt_a]
        have hn_mod_p : n % p = x := by
          have h_fiber : f_mod_p z = (x : ZMod p) := hz'.2
          rw [← hnz] at h_fiber
          change (𝓧            h_p_div_a (ZMod p)) (n : ZMod a) = (x : ZMod p) at h_fiber
          rw [𝓛                 , 𝓪               , 𝓀               ] at h_fiber
          have h_n_lt : n < a := (𝒶.mp           hn_range).2.lt_of_ne h_n_not_a
          rw [𝒰                h_n_lt] at h_fiber
          have hx_lt : x < p := by
            have : x ≤ p - 1 := (𝒜.mp              hx_range).2
            omega
          have : (n : ZMod p) = (x : ZMod p) := h_fiber
          have : ((n : ℕ) : ZMod p) = ((x : ℕ) : ZMod p) := this
          have : ((n % p : ℕ) : ZMod p) = ((x % p : ℕ) : ZMod p) := by
            rw [𝔃               , 𝔃               ]; exact this
          have hn_mod_lt : n % p < p := 𝓥          n hp
          have hx_mod_eq : x % p = x := 𝒰                hx_lt
          rw [hx_mod_eq] at this
          have : 𝔀        ((n % p : ℕ) : ZMod p) = 𝔀        ((x : ℕ) : ZMod p) := congrArg 𝔀        this
          rw [𝓀               , 𝓀               ] at this
          rw [𝒰                hn_mod_lt, 𝒰                hx_lt] at this
          exact this
        have hn_ge : n ≥ x + s1 * p := by
          apply h_s1_min n hnS
          rw [hn_mod_p, 𝒰                (by omega)]
        show g z ∈ K_finset
        rw [𝒜             ]
        dsimp [g]
        rw [hz_val]
        constructor
        · rw [𝕺                     hp]
          linarith [hn_ge]
        · apply 𝔩                   
          rw [Nat.div_lt_iff_lt_mul hp, 𝒻           ]
          exact ha_eq_pq ▸ h_lt_a
      · intro z1 hz1 z2 hz2 hg
        have hz1' : z1 ∈ FiberX := by simp at hz1; exact hz1
        have hz2' : z2 ∈ FiberX := by simp at hz2; exact hz2
        obtain ⟨n1, hn1, hn1z⟩ : ∃ n ∈ S1_finset, (n : ZMod a) = z1 := by simpa [F] using hz1'.1
        obtain ⟨n2, hn2, hn2z⟩ : ∃ n ∈ S1_finset, (n : ZMod a) = z2 := by simpa [F] using hz2'.1
        have h_lt1 : n1 < a := by
          apply (𝒶.mp           (hS1_sub hn1)).2.lt_of_ne; intro h_eq
          have h_fiber : f_mod_p z1 = (x : ZMod p) := hz1'.2
          rw [← hn1z] at h_fiber
          change (𝓧            h_p_div_a (ZMod p)) (n1 : ZMod a) = (x : ZMod p) at h_fiber
          rw [𝓛                 , 𝓪               , 𝓀               ] at h_fiber
          have h_n1_mod : n1 % a = 0 := by rw [h_eq]; exact 𝓓            a
          rw [h_n1_mod] at h_fiber
          have hpq_cast : ((0 : ℕ) : ZMod p) = (x : ZMod p) := h_fiber
          simp only [𝕮            ] at hpq_cast
          have hx : (x : ZMod p) = 0 := hpq_cast.symm
          have hx_range_val := 𝒜.mp              hx_range
          rw [𝒲                       ] at hx
          have hx_pos : x ≥ 1 := hx_range_val.1
          have hx_lt_p : x < p := by omega
          obtain ⟨k, hk⟩ := hx
          have : x = 0 ∨ x ≥ p := by
            cases' k with k
            · simp at hk; exact Or.inl hk
            · right; rw [hk]; exact 𝓆                       _ (𝔄            k)
          omega
        have h_lt2 : n2 < a := by
          apply (𝒶.mp           (hS1_sub hn2)).2.lt_of_ne; intro h_eq
          have h_fiber : f_mod_p z2 = (x : ZMod p) := hz2'.2
          rw [← hn2z] at h_fiber
          change (𝓧            h_p_div_a (ZMod p)) (n2 : ZMod a) = (x : ZMod p) at h_fiber
          rw [𝓛                 , 𝓪               , 𝓀               ] at h_fiber
          have h_n2_mod : n2 % a = 0 := by rw [h_eq]; exact 𝓓            a
          rw [h_n2_mod] at h_fiber
          have hpq_cast : ((0 : ℕ) : ZMod p) = (x : ZMod p) := h_fiber
          simp only [𝕮            ] at hpq_cast
          have hx : (x : ZMod p) = 0 := hpq_cast.symm
          have hx_range_val := 𝒜.mp              hx_range
          rw [𝒲                       ] at hx
          have hx_pos : x ≥ 1 := hx_range_val.1
          have hx_lt_p : x < p := by omega
          obtain ⟨k, hk⟩ := hx
          have : x = 0 ∨ x ≥ p := by
            cases' k with k
            · simp at hk; exact Or.inl hk
            · right; rw [hk]; exact 𝓆                       _ (𝔄            k)
          omega
        have h1 : 𝔀        z1 = n1 := by rw [← hn1z, 𝓀               , 𝒰                h_lt1]
        have h2 : 𝔀        z2 = n2 := by rw [← hn2z, 𝓀               , 𝒰                h_lt2]
        dsimp [g] at hg; rw [h1, h2] at hg
        have hm1 : n1 % p = x := by
          have h_fiber : f_mod_p z1 = (x : ZMod p) := hz1'.2
          rw [← hn1z] at h_fiber
          change (𝓧            h_p_div_a (ZMod p)) (n1 : ZMod a) = (x : ZMod p) at h_fiber
          rw [𝓛                 , 𝓪               , 𝓀               ] at h_fiber
          rw [𝒰                h_lt1] at h_fiber
          have hx_lt : x < p := by
            have : x ≤ p - 1 := (𝒜.mp              hx_range).2
            omega
          have : (n1 : ZMod p) = (x : ZMod p) := h_fiber
          have : ((n1 : ℕ) : ZMod p) = ((x : ℕ) : ZMod p) := this
          have : ((n1 % p : ℕ) : ZMod p) = ((x % p : ℕ) : ZMod p) := by
            rw [𝔃               , 𝔃               ]; exact this
          have hn1_mod_lt : n1 % p < p := 𝓥          n1 hp
          have hx_mod_eq : x % p = x := 𝒰                hx_lt
          rw [hx_mod_eq] at this
          have : 𝔀        ((n1 % p : ℕ) : ZMod p) = 𝔀        ((x : ℕ) : ZMod p) := congrArg 𝔀        this
          rw [𝓀               , 𝓀               ] at this
          rw [𝒰                hn1_mod_lt, 𝒰                hx_lt] at this
          exact this
        have hm2 : n2 % p = x := by
          have h_fiber : f_mod_p z2 = (x : ZMod p) := hz2'.2
          rw [← hn2z] at h_fiber
          change (𝓧            h_p_div_a (ZMod p)) (n2 : ZMod a) = (x : ZMod p) at h_fiber
          rw [𝓛                 , 𝓪               , 𝓀               ] at h_fiber
          rw [𝒰                h_lt2] at h_fiber
          have hx_lt : x < p := by
            have : x ≤ p - 1 := (𝒜.mp              hx_range).2
            omega
          have : (n2 : ZMod p) = (x : ZMod p) := h_fiber
          have : ((n2 : ℕ) : ZMod p) = ((x : ℕ) : ZMod p) := this
          have : ((n2 % p : ℕ) : ZMod p) = ((x % p : ℕ) : ZMod p) := by
            rw [𝔃               , 𝔃               ]; exact this
          have hn2_mod_lt : n2 % p < p := 𝓥          n2 hp
          have hx_mod_eq : x % p = x := 𝒰                hx_lt
          rw [hx_mod_eq] at this
          have : 𝔀        ((n2 % p : ℕ) : ZMod p) = 𝔀        ((x : ℕ) : ZMod p) := congrArg 𝔀        this
          rw [𝓀               , 𝓀               ] at this
          rw [𝒰                hn2_mod_lt, 𝒰                hx_lt] at this
          exact this
        have : n1 = n2 := by
          rw [← 𝔫               n1 p, ← 𝔫               n2 p, hm1, hm2, hg]
        rw [← (ļ                  a).eq_iff, h1, h2, this]
    have h_sum_le : ∑ r ∈ S_fin.erase (x : ZMod p), (F ∩ f_mod_p ⁻¹' {r}).ncard ≤ (S_fin.card - 1) * q := by
      have : ∀ r ∈ S_fin.erase (x : ZMod p), (F ∩ f_mod_p ⁻¹' {r}).ncard ≤ q := by
        intro r _
        have h_sub : F ∩ f_mod_p ⁻¹' {r} ⊆ f_mod_p ⁻¹' {r} := Set.inter_subset_right
        calc (F ∩ f_mod_p ⁻¹' {r}).ncard
            ≤ (f_mod_p ⁻¹' {r}).ncard := by
              apply 𝒹                  h_sub (𝓂            _)
          _ = q := h_fiber r
      calc ∑ r ∈ S_fin.erase (x : ZMod p), (F ∩ f_mod_p ⁻¹' {r}).ncard
          ≤ ∑ r ∈ S_fin.erase (x : ZMod p), q := ě                 this
        _ = (S_fin.erase (x : ZMod p)).card * q := by rw [𝖄               , nsmul_eq_mul]; norm_cast
        _ = (S_fin.card - 1) * q := by rw [ĸ                        hx_mem]
    have h_F_le_s1 : F.ncard ≤ S_fin.card * q - s1 := by
      rw [h_F_card_part]
      have h_decomp : S_fin = insert (x : ZMod p) (S_fin.erase (x : ZMod p)) := by
        rw [ĩ                   hx_mem]
      rw [show ∑ r ∈ S_fin, (F ∩ f_mod_p ⁻¹' {r}).ncard =
           ∑ r ∈ insert (x : ZMod p) (S_fin.erase (x : ZMod p)), (F ∩ f_mod_p ⁻¹' {r}).ncard by
            rw [← h_decomp]]
      rw [Ĝ                 (ġ                   (x : ZMod p) S_fin)]
      have h_FiberX_eq : (F ∩ f_mod_p ⁻¹' {(x : ZMod p)}) = FiberX := rfl
      rw [h_FiberX_eq]
      have h_card_pos : S_fin.card ≥ 1 := by omega
      have h_s1_le_q : s1 < q := hs1_lt_q
      have h_total : FiberX.ncard + ∑ r ∈ S_fin.erase ↑x, (F ∩ f_mod_p ⁻¹' {r}).ncard
                      ≤ (q - s1) + (S_fin.card - 1) * q :=
        𝓯              hx_bound h_sum_le
      calc FiberX.ncard + ∑ r ∈ S_fin.erase ↑x, (F ∩ f_mod_p ⁻¹' {r}).ncard
          ≤ (q - s1) + (S_fin.card - 1) * q := h_total
        _ = q - s1 + (S_fin.card * q - q) := by
            have h_ge_1 : S_fin.card ≥ 1 := h_card_pos
            have : (S_fin.card - 1) * q = S_fin.card * q - q := by
              conv_lhs => rw [Nat.sub_mul]
              rw [one_mul]
            rw [this]
        _ = S_fin.card * q - s1 := by
            have h1 : s1 ≤ q := 𝓸            h_s1_le_q
            have h2 : q ≤ S_fin.card * q := by
              calc q = 1 * q := by ring
                _ ≤ S_fin.card * q := 𝒯                    q h_card_pos
            omega
    calc F.ncard + s1
        ≤ S_fin.card * q - s1 + s1 := by omega
      _ = S_fin.card * q := by
            have h_s1_bound : s1 ≤ S_fin.card * q := by
              have : s1 < q := hs1_lt_q
              have : s1 < S_fin.card * q := by
                calc s1 < q := hs1_lt_q
                  _ = 1 * q := by ring
                  _ ≤ S_fin.card * q := 𝒯                    q h_S_card_pos
              omega
            omega
      _ = (f_mod_p '' F).ncard * q := by rw [← hS_eq]
  have h_FG_lower_final : (F + (G : Set (ZMod a))).ncard ≥ min a (F.ncard + s1) := by
    rw [h_F_plus_G_card]
    rw [min_eq_right]
    · exact h_le_res
    · let : NeZero p := ⟨hp.ne'⟩
      have h_img_le_p : (f_mod_p '' F).ncard ≤ p := by
        have h_sub : (f_mod_p '' F) ⊆ 𝓬        := 𝔖               _
        have h1 : (f_mod_p '' F).ncard ≤ 𝓬.ncard        := 𝒹                  h_sub (𝓂            _)
        rw [𝓭             ] at h1
        have h2 : 𝓴        (ZMod p) = 𝔧            (ZMod p) := 𝓠                       
        have h3 : 𝔧            (ZMod p) = p := ń         p
        rw [h2, h3] at h1
        exact h1
      calc F.ncard + s1
          ≤ (f_mod_p '' F).ncard * q := h_le_res
        _ ≤ p * q := 𝒯                    q h_img_le_p
        _ = a := ha_eq_pq.symm
  exact h_FG_lower_final
lemma add_subgroup_ncard_ge_card {a : ℕ} [NeZero a]
    {G : AddSubgroup (ZMod a)} {S : Set (ZMod a)} (hS : S.Nonempty) :
    𝓴        G ≤ (S + (G : Set (ZMod a))).ncard := by
  obtain ⟨s, hs⟩ := hS
  have h_inj : 𝕳                  (fun g : ZMod a => s + g) := fun _ _ => add_left_cancel
  have : {s} + (G : Set (ZMod a)) = (fun g => s + g) '' (G : Set (ZMod a)) := by
    rw [Set.singleton_add]
  have h_card_eq : ({s} + (G : Set (ZMod a))).ncard = (G : Set (ZMod a)).ncard := by
    rw [this, 𝕧                            _ h_inj]
  have h_sub : {s} + (G : Set (ZMod a)) ⊆ S + (G : Set (ZMod a)) := by
    apply Set.add_subset_add_right
    exact Set.singleton_subset_iff.mpr hs
  rw [← 𝔎                  ]
  calc 𝓴        ↥G = (G : Set (ZMod a)).ncard := 𝔎                   (G : Set (ZMod a))
    _ = ({s} + (G : Set (ZMod a))).ncard := h_card_eq.symm
    _ ≤ (S + (G : Set (ZMod a))).ncard := 𝒹                  h_sub
lemma kneser_raw_bound (a FG_ncard SkG_ncard FSk_ncard F_ncard Sk_ncard s1 q : ℕ)
    (hs1_lt_q : s1 < q)
    (h_a_ge_q : a ≥ q)
    (h_FG_ge : min a (F_ncard + s1) ≤ FG_ncard)
    (h_Sk_ge : min a (Sk_ncard + q - s1 - 1) ≤ SkG_ncard)
    (h_kneser : FG_ncard + SkG_ncard - q ≤ FSk_ncard)
    (h_FG_le_a : FG_ncard ≤ a)
    (h_Sk_le_a : SkG_ncard ≤ a)
    (h_FG_ge_q : q ≤ FG_ncard)
    (h_SkG_ge_q : q ≤ SkG_ncard) :
    min a (F_ncard + Sk_ncard - 1) ≤ FSk_ncard := by
  have h_sum_mins : min a (F_ncard + s1) + min a (Sk_ncard + q - s1 - 1) ≤ FG_ncard + SkG_ncard := by
    calc min a (F_ncard + s1) + min a (Sk_ncard + q - s1 - 1)
        ≤ FG_ncard + min a (Sk_ncard + q - s1 - 1) := by omega
      _ ≤ FG_ncard + SkG_ncard := by omega
  by_cases h1 : F_ncard + s1 ≤ a
  ·
    by_cases h2 : Sk_ncard + q - s1 - 1 ≤ a
    ·
      have hFG : F_ncard + s1 ≤ FG_ncard := by simpa [𝕝                h1] using h_FG_ge
      have hSkG : Sk_ncard + q - s1 - 1 ≤ SkG_ncard := by simpa [𝕝                h2] using h_Sk_ge
      have : F_ncard + Sk_ncard - 1 + q ≤ FG_ncard + SkG_ncard := by omega
      have : F_ncard + Sk_ncard - 1 ≤ FG_ncard + SkG_ncard - q := by omega
      calc min a (F_ncard + Sk_ncard - 1)
          ≤ F_ncard + Sk_ncard - 1 := Nat.min_le_right _ _
        _ ≤ FG_ncard + SkG_ncard - q := this
        _ ≤ FSk_ncard := h_kneser
    ·
      have ha_le : a ≤ SkG_ncard := by
        have : Sk_ncard + q - s1 - 1 > a := 𝖔                h2
        have : min a (Sk_ncard + q - s1 - 1) = a := 𝖛               (𝓸            this)
        rw [this] at h_Sk_ge
        exact h_Sk_ge
      have hSkG_eq : SkG_ncard = a := 𝓺               h_Sk_le_a ha_le
      rw [hSkG_eq] at h_kneser
      have : a ≤ FG_ncard + a - q := by omega
      calc min a (F_ncard + Sk_ncard - 1)
          ≤ a := 𝖚               _ _
        _ ≤ FG_ncard + a - q := this
        _ ≤ FSk_ncard := h_kneser
  ·
    have ha_le : a ≤ FG_ncard := by
      have : F_ncard + s1 > a := 𝖔                h1
      have : min a (F_ncard + s1) = a := 𝖛               (𝓸            this)
      rw [this] at h_FG_ge
      exact h_FG_ge
    have hFG_eq : FG_ncard = a := 𝓺               h_FG_le_a ha_le
    rw [hFG_eq] at h_kneser
    have : a ≤ a + SkG_ncard - q := by omega
    calc min a (F_ncard + Sk_ncard - 1)
        ≤ a := 𝖚               _ _
      _ ≤ a + SkG_ncard - q := this
      _ ≤ FSk_ncard := h_kneser
set_option maxHeartbeats 1000000 in
lemma lemma_3_1 (a b : ℕ) (E : Finset ℕ) (hE_sub : (E : Set ℕ) ⊆ Set.Icc 1 a)
  (hE_card : E.card = b) (hE_max : a ∈ E) (hE_gcd : 𝔑          E id = 1) (k : ℕ) (hk : k ≥ 1) :
  let S_set := (S E : Set ℕ)
  (S_k a S_set (k + 1)).ncard ≥ min a (b + (S_k a S_set k).ncard - 1) := by
  let S_set := (S E : Set ℕ)
  have h_S1_card_sub : (E : Set ℕ) ⊆ S_k a S_set 1 := by
    intro x hx
    simp only [S_k, 𝓃                , 𝒶          ]
    refine ⟨AddSubsemigroup.subset_closure hx, ?_⟩
    simp only [one_mul, 𝔹           , zero_mul, zero_add]
    exact hE_sub hx
  have h_sum_stable_S1 : ∀ x y, x ∈ S_k a S_set 1 → y ∈ S_k a S_set 1 → x + y ≤ a → x + y ∈ S_k a S_set 1 := by
    intro x y hx hy hxy
    simp only [S_k, 𝓃                , 𝒶          ] at hx hy ⊢
    refine ⟨AddSubsemigroup.add_mem _ hx.1 hy.1, ?_⟩
    simp only [one_mul, 𝔹           , zero_mul, zero_add] at hx hy ⊢
    omega
  have ha_pos_S1 : a > 0 := by
    have : a ∈ Set.Icc 1 a := hE_sub (𝒾.mpr              hE_max)
    simp only [𝒶          ] at this
    exact this.1
  let : NeZero a := ⟨ha_pos_S1.ne'⟩
  have h_S1_fin_inst : (S_k a S_set 1).Finite := 𝓽                         (𝓮              _ _) _
  have : Fintype (S_k a S_set 1) := h_S1_fin_inst.fintype
  let F := (fun n : ℕ => (n : ZMod a)) '' (S_k a S_set 1)
  have h_Sk_fin_inst : (S_k a S_set k).Finite := 𝓽                         (𝓮              _ _) _
  have : Fintype (S_k a S_set k) := h_Sk_fin_inst.fintype
  let Sk_bar := (fun n : ℕ => (n : ZMod a)) '' (S_k a S_set k)
  have h_image_inc_S1 : (F : Set (ZMod a)) + Sk_bar ⊆ (fun n : ℕ => (n : ZMod a)) '' (S_k a S_set (k + 1)) := by
    rw [add_comm]
    exact lemma_2_3 a (E : Set ℕ) (by exact hE_max) k 1 hk (by omega)
  let S1_finset := (S_k a S_set 1).toFinset
  have hS1_card_vals : S1_finset.card = (S_k a S_set 1).ncard := by
    rw [𝓰                          _ h_S1_fin_inst]
    apply congr_arg 𝓔          
    apply į         ; intro x; simp [S1_finset]
  have hS1_max_val : a ∈ S1_finset := by
    rw [𝒸               ]
    exact h_S1_card_sub (𝒾.mpr              hE_max)
  have hS1_gcd_val : S1_finset.gcd id = 1 := by
    refine 𝔡                     ?_
    rw [← hE_gcd]
    apply ī              
    intro x hx
    rw [𝒸               ]
    exact h_S1_card_sub hx
  have hS1_sub : S1_finset ⊆ 𝒞          1 a := by
    intro n hn
    change n ∈ (S_k a S_set 1).toFinset at hn
    rw [𝒸               ] at hn
    rw [𝒜             ]
    change n ∈ S_set ∩ Set.Icc ((1 - 1) * a + 1) (1 * a) at hn
    simpa using hn.2
  obtain ⟨p, q, hp, hq, hpq_val, h_kneser⟩ := lemma_3_1_kneser_step a (S_k a S_set 1).ncard ha_pos_S1 S1_finset k hS1_card_vals hS1_max_val hS1_gcd_val hk hS1_sub
  have h_S_unify : (S S1_finset : Set ℕ) = S_set := by
    apply Set.ext; intro x; constructor <;> intro h
    · refine AddSubsemigroup.closure_induction ?_ ?_ h
      · intro y hy
        change y ∈ (S_k a S_set 1).toFinset at hy
        rw [𝒸               ] at hy
        exact hy.1
      · intro y z _ _ hy hz
        exact (S E).add_mem hy hz
    · have h_E_sub_S1 : (E : Set ℕ) ⊆ S1_finset := by
        intro z hz
        change z ∈ (S_k a S_set 1).toFinset
        rw [𝒸               ]
        exact h_S1_card_sub hz
      apply AddSubsemigroup.closure_mono h_E_sub_S1 h
  rcases h_kneser with (h_closed | h_complex)
  ·
    have h_S1_card_ge : (S_k a S_set 1).ncard ≥ b := by
       rw [← hE_card, ← 𝓈                   ]
       apply 𝒹                  h_S1_card_sub (𝓂            _)
    rw [h_S_unify] at h_closed
    refine ge_trans h_closed ?_
    apply min_le_min le_rfl
    exact 𝕾                    (𝓡                    h_S1_card_ge _) 1
  obtain ⟨hp1_val, hq1_val, h_gap_F_val, h_kneser_ineq_val⟩ := h_complex
  let G := AddSubgroup.closure {(p : ZMod a)}
  let E'_set := {x | x ∈ Set.Icc 1 a ∧ (x : ZMod a) ∈ F + (G : Set (ZMod a))}
  have h_E'_fin_inst : E'_set.Finite := 𝕘                        (𝓮              1 a) _
  have : Fintype E'_set := h_E'_fin_inst.fintype
  let E'_finset := E'_set.toFinset
  have hE_sub_S1 : E ⊆ S1_finset := by
    intro x hx
    rw [𝒸               ]
    exact h_S1_card_sub hx
  have hE_sub_E'_val : S1_finset ⊆ E'_finset := by
    intro x hx
    rw [𝒸               ] at hx ⊢
    simp only [E'_set, 𝓐                ]
    constructor
    · obtain ⟨_, h_range⟩ := hx
      simp at h_range
      exact h_range
    · apply Set.subset_add_left
      · exact AddSubgroup.zero_mem G
      · use x;
  have hE_nonempty_val : S1_finset.Nonempty := by
    use a
  have hE'_card_val : E'_finset.card ≤ S1_finset.card + q - 2 := by
    have h_bij : 𝓜         (fun (x : ℕ) => (x : ZMod a)) E'_set := by
      intro x hx y hy h_eq
      have h_mod_eq : x ≡ y [MOD a] := (𝒱                           x y a).mp h_eq
      have h_x_mem : x ∈ Set.Icc 1 a := hx.1
      have h_y_mem : y ∈ Set.Icc 1 a := hy.1
      rcases le_total x y with h_le | h_le
      · have h_diff : y - x < a := by
          calc y - x < y := 𝖘               (𝒴                  (ne_of_gt h_x_mem.1)) h_le
            _ ≤ a := h_y_mem.2
        have h_dvd : a ∣ y - x := (𝕒                  h_le).mp h_mod_eq
        have h_eq_zero : y - x = 0 := 𝔔                        h_dvd h_diff
        exact le_antisymm h_le (𝕴.mp                      h_eq_zero)
      · have h_diff : x - y < a := by
          calc x - y < x := 𝖘               (𝒴                  (ne_of_gt h_y_mem.1)) h_le
            _ ≤ a := h_x_mem.2
        have h_dvd : a ∣ x - y := (𝕒                  h_le).mp h_mod_eq.symm
        have h_eq_zero : x - y = 0 := 𝔔                        h_dvd h_diff
        exact Eq.symm (le_antisymm h_le (𝕴.mp                      h_eq_zero))
    have h_image : (fun (x : ℕ) => (x : ZMod a)) '' E'_set = F + (G : Set (ZMod a)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx.2
      · intro hy
        by_cases h_zero : y.val = 0
        · refine ⟨a, ?_, ?_⟩
          · constructor
            · simp only [𝒶          ]; exact ⟨𝖓                ha_pos_S1, le_rfl⟩
            · convert hy using 1
              simp only [𝒿                ]
              exact ((𝖌                y).mp h_zero).symm
          · simp only [𝒿                ]
            exact ((𝖌                y).mp h_zero).symm
        · refine ⟨y.val, ?_, ?_⟩
          · constructor
            · constructor
              · apply 𝖓               ; apply 𝒴                  h_zero
              · apply le_of_lt; apply 𝕚          
            · rw [𝓼                    ]; exact hy
          · apply 𝓼                    
    change E'_set.toFinset.card ≤ _
    rw [← 𝓈                   , 𝔣               , ← 𝓅                     h_bij, h_image]
    have h_F_eq : F = (𝒢            (fun n : ℕ => (n : ZMod a)) S1_finset : Set (ZMod a)) := by
       simp only [F, S1_finset, 𝓶               , 𝔣               ]
    rw [h_F_eq, hS1_card_vals]
    convert h_gap_F_val using 1
    · simp; congr
  have hE_add_val : ∀ x y, x ∈ S1_finset → y ∈ S1_finset → x + y ≤ a → x + y ∈ S1_finset := by
    intro x y hx hy hxy
    rw [𝒸               ] at hx hy ⊢
    exact h_sum_stable_S1 x y hx hy hxy
  have hE'_periodic_val : ∀ x, x ∈ E'_finset ↔ (x ∈ 𝒞          1 a ∧ ∃ y ∈ E'_finset, x ≡ y [MOD p]) := by
    intro x
    constructor
    · intro hx
      rw [𝒸               , 𝓐                ] at hx
      constructor
      · exact 𝒜.mpr              (𝒶.mp           hx.1)
      · use x; rw [𝒸               ]; exact ⟨hx, rfl⟩
    · rintro ⟨hx_mem, y, hy, h_mod⟩
      rw [𝒸               ] at hy ⊢
      simp only [E'_set, 𝓐                ] at hy ⊢
      constructor
      · exact 𝒶.mpr           (𝒜.mp              hx_mem)
      · obtain ⟨-, h_y_in_FG⟩ := hy
        have h_diff : (x : ZMod a) - (y : ZMod a) ∈ G := by
          have h_div : (p : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
            apply Int.modEq_iff_dvd.mp
            rw [Int.natCast_modEq_iff]
            exact h_mod.symm
          obtain ⟨k, hk⟩ := h_div
          have : (x : ZMod a) - (y : ZMod a) = (k : ℤ) • (p : ZMod a) := by
            have hk' : (x : ℤ) - (y : ℤ) = k * (p : ℤ) := by rw [mul_comm]; exact hk
            rw [zsmul_eq_mul]
            show (x : ZMod a) - (y : ZMod a) = ((k : ℤ) : ZMod a) * ((p : ℕ) : ZMod a)
            rw [show (x : ZMod a) = ((x : ℤ) : ZMod a) by simp]
            rw [show (y : ZMod a) = ((y : ℤ) : ZMod a) by simp]
            rw [show ((p : ℕ) : ZMod a) = ((p : ℤ) : ZMod a) by simp]
            rw [← Int.cast_sub, ← Int.cast_mul, hk']
          rw [this]
          apply AddSubgroup.zsmul_mem
          apply AddSubgroup.subset_closure
          exact 𝓢                 _
        obtain ⟨f, hf, g, hg, h_y_eq⟩ := h_y_in_FG
        use f, hf, g + ((x : ZMod a) - (y : ZMod a))
        constructor
        · apply AddSubgroup.add_mem _ hg h_diff
        · show f + (g + ((x : ZMod a) - (y : ZMod a))) = (x : ZMod a)
          calc f + (g + ((x : ZMod a) - (y : ZMod a)))
              = (f + g) + ((x : ZMod a) - (y : ZMod a)) := by ring
            _ = (y : ZMod a) + ((x : ZMod a) - (y : ZMod a)) := by rw [← h_y_eq]
            _ = (x : ZMod a) := by ring
  let e_min := E'_finset.min' (hE_nonempty_val.mono hE_sub_E'_val)
  have he_min_def_val : e_min = E'_finset.min' (hE_nonempty_val.mono hE_sub_E'_val) := rfl
  have ha_eq_pq : a = p * q := hpq_val.symm
  have h_cases_E'_res := lemma_2_2_full p q a ha_eq_pq hp1_val hq1_val S1_finset E'_finset hE_sub_E'_val hE_nonempty_val hE'_card_val hE_add_val hE'_periodic_val e_min he_min_def_val
  have hk_ge : k ≥ 1 := hk
  rcases h_cases_E'_res with (h_case1 | h_case2 | h_case3)
  ·
    have he_min_in_E' : e_min ∈ E'_finset := 𝔤               E'_finset (hE_nonempty_val.mono hE_sub_E'_val)
    have he_min_pos : e_min ≥ 1 := by
      have : e_min ∈ E'_finset := he_min_in_E'
      rw [h_case1] at this
      simp only [𝓉                , 𝒦               , 𝒜             ] at this
      obtain ⟨⟨i, ⟨hi_ge, _⟩, hi_eq⟩, h_icc⟩ := this
      omega
    have he_min_dvd_gcd : e_min ∣ S1_finset.gcd id := by
      apply ı             
      intro x hx
      rw [id_eq]
      have hx_E' : x ∈ E'_finset := hE_sub_E'_val hx
      rw [h_case1] at hx_E'
      simp only [𝓉                , 𝒦               , 𝒜             ] at hx_E'
      obtain ⟨⟨i, ⟨_, _⟩, hx_eq⟩, -⟩ := hx_E'
      rw [← hx_eq]
      exact 𝕟                e_min i
    have he_min_eq_1 : e_min = 1 := by
      rw [hS1_gcd_val] at he_min_dvd_gcd
      exact 𝔡                     he_min_dvd_gcd
    have hE'_eq_Icc : E'_finset = 𝒞          1 a := by
      rw [h_case1, he_min_eq_1]
      simp only [Nat.div_one]
      ext x
      simp only [𝓉                , 𝒦               , 𝒜             ]
      constructor
      · rintro ⟨_, hx⟩
        exact hx
      · intro hx
        refine ⟨⟨x, ⟨hx.1, hx.2⟩, by simp⟩, hx⟩
    have hE'_card_eq_a : E'_finset.card = a := by
      rw [hE'_eq_Icc]
      have : (𝒞          1 a).card = a + 1 - 1 := 𝔇            1 a
      rw [this]
      omega
    have hS1_card_gt_half : S1_finset.card > a / 2 := by
      have h1 : S1_finset.card + q - 2 ≥ a := by
        rw [← hE'_card_eq_a]; exact hE'_card_val
      have hq_le : q ≤ a / 2 := by
        have h_pq : p * q = a := hpq_val
        have h_p2 : p ≥ 2 := hp1_val
        have : 2 * q ≤ p * q := 𝒯                    q h_p2
        omega
      omega
    have hS1_card_pos : S1_finset.card > 0 := by omega
    have hS1_sub_Icc : S1_finset ⊆ 𝒞          1 a := by
      intro x hx
      rw [𝒸               ] at hx
      simp only [S_k, 𝓃                , 𝒶          , one_mul, 𝔹           , zero_mul, zero_add] at hx
      exact 𝒜.mpr              hx.2
    have h_S_covers : ∀ n, a - 1 ≤ n → n > 0 → n ∈ S (S1_finset : Set ℕ) :=
      lemma_2_2_final a S1_finset.card ha_pos_S1 hS1_card_pos S1_finset hS1_sub_Icc rfl hS1_card_gt_half
    have h_S1_eq_Sset : S (S1_finset : Set ℕ) = S_set := by
      apply Set.ext; intro x; constructor
      · intro hx
        refine AddSubsemigroup.closure_induction ?_ ?_ hx
        · intro y hy
          change y ∈ (S_k a S_set 1).toFinset at hy
          rw [𝒸               ] at hy
          exact hy.1
        · intro y z _ _ hy hz
          exact AddSubsemigroup.add_mem _ hy hz
      · intro hx
        apply AddSubsemigroup.closure_mono _ hx
        intro z hz
        change z ∈ (S_k a S_set 1).toFinset
        rw [𝒸               ]
        exact h_S1_card_sub hz
    have h_S_all : ∀ n ≥ a - 1, n > 0 → n ∈ S_set := by
      intro n hn hn_pos
      rw [← h_S1_eq_Sset]
      exact h_S_covers n hn hn_pos
    have h_Sk1_full : S_k a S_set (k + 1) = Set.Icc ((k + 1 - 1) * a + 1) ((k + 1) * a) := by
      ext x
      simp only [S_k, 𝓃                , 𝒶          ]
      constructor
      · intro hx; exact hx.2
      · intro ⟨h_lo, h_hi⟩
        refine ⟨?_, h_lo, h_hi⟩
        apply h_S_all
        · have h_eq1 : (k + 1 - 1) * a = k * a := by
            conv_lhs => arg 1; rw [𝕔                 ]
          rw [h_eq1] at h_lo
          have : k * a + 1 ≥ a - 1 := by
            have : a ≤ k * a := by
              calc a = 1 * a := by ring
                _ ≤ k * a := 𝒯                    a hk_ge
            omega
          omega
        · have h_eq1 : (k + 1 - 1) * a = k * a := by
            conv_lhs => arg 1; rw [𝕔                 ]
          rw [h_eq1] at h_lo
          have : k * a + 1 > 0 := by
            have : k * a ≥ 0 := 𝕠           _
            omega
          omega
    have h_Sk1_ncard : (S_k a S_set (k + 1)).ncard = a := by
      rw [h_Sk1_full]
      have h_eq : (k + 1 - 1) * a = k * a := by
        have : k + 1 - 1 = k := by omega
        rw [this]
      rw [h_eq]
      have h_finite : (Set.Icc (k * a + 1) ((k + 1) * a)).Finite := 𝓮              _ _
      rw [𝓰                          _ h_finite]
      have h_eq2 : h_finite.toFinset = 𝒞          (k * a + 1) ((k + 1) * a) := by
        ext; simp
      rw [h_eq2]
      have h_card : (𝒞          (k * a + 1) ((k + 1) * a)).card = (k + 1) * a + 1 - (k * a + 1) :=
        𝔇            (k * a + 1) ((k + 1) * a)
      rw [h_card]
      have : (k + 1) * a + 1 - (k * a + 1) = a := by
        have : (k + 1) * a = k * a + a := by ring
        rw [this]
        omega
      rw [this]
    suffices h : (S_k a (↑(S ↑E)) (k + 1)).ncard ≥ min a (b + (S_k a (↑(S ↑E)) k).ncard - 1) by exact h
    rw [h_Sk1_ncard]
    exact min_le_left a _
  ·
    obtain ⟨x, hx_range, hE'_eq⟩ := h_case2
    have ha_in_E' : a ∈ E'_finset := hE_sub_E'_val hS1_max_val
    rw [hE'_eq] at ha_in_E'
    simp only [𝒦               , 𝒳               ] at ha_in_E'
    obtain ⟨i, hi_lt_q, ha_eq⟩ := ha_in_E'
    have h_eq_pq : x + i * p = p * q := by
      rw [ha_eq, ha_eq_pq]
    have hx_le : x ≤ p - 1 := by
      have : x ∈ 𝒞          1 (p - 1) := hx_range
      simp only [𝒜             ] at this
      exact this.2
    have hx_lt_p : x < p := by omega
    have h_i_le : i ≤ q - 1 := by omega
    have h_i_lt_q_le : i ≤ q := 𝓸            hi_lt_q
    have h_eq : x = p * (q - i) := by
      have h1 : p * q = x + i * p := h_eq_pq.symm
      have h3 : p * q - i * p = x := by
        calc p * q - i * p = (x + i * p) - i * p := by rw [← h1]
          _ = x + i * p - i * p := rfl
          _ = x := 𝕔                  x (i * p)
      calc x = p * q - i * p := h3.symm
        _ = p * q - p * i := by rw [mul_comm i p]
        _ = p * (q - i) := (𝔷                        p q i).symm
    have h_qi_pos : q - i ≥ 1 := by omega
    have h_x_ge_p : x ≥ p := by
      calc x = p * (q - i) := h_eq
        _ ≥ p * 1 := 𝓚                   p h_qi_pos
        _ = p := mul_one p
    omega
  · obtain ⟨x, hx_range, hE'_eq, h_nonempty, h_all_ge⟩ := h_case3
    have hE_sub_case3 : (E : Set ℕ) ⊆ (𝒢            (fun i => i * p) (𝒞          1 q)) ∪ (𝒢            (fun i => x + i * p) (𝒩            q)) := by
      intro e he
      have he_S1 : e ∈ S1_finset := hE_sub_S1 he
      have he_E' : e ∈ E'_finset := hE_sub_E'_val he_S1
      rw [hE'_eq] at he_E'
      simpa [Ĵ               ] using he_E'
    have hx_p_gcd1_val : Nat.gcd x p = 1 := lemma_3_1_case_3_gcd p q x E hE_gcd hE_sub_case3
    let y_elem := (S1_finset ∩ 𝒢            (fun i => x + i * p) (𝒩            q)).min' h_nonempty
    have hy_elem : y_elem ∈ S1_finset ∩ 𝒢            (fun i => x + i * p) (𝒩            q) := 𝔤               _ _
    have hy_bound : y_elem > a / 2 := h_all_ge y_elem hy_elem
    have hy_in_image : y_elem ∈ 𝒢            (fun i ↦ x + i * p) (𝒩            q) := (𝒥.mp                hy_elem).2
    simp only [𝒦               , 𝒳               ] at hy_in_image
    obtain ⟨s1, hs1_lt_q, hs1_eq⟩ := hy_in_image
    have h_s1_bound_val : x + s1 * p > a / 2 := by
      rw [hs1_eq]
      exact hy_bound
    let n := (k - 1) * a / (x + s1 * p)
    have h_s1_pos : x + s1 * p > 0 := by
      calc x + s1 * p > a / 2 := h_s1_bound_val
        _ ≥ 0 := by omega
    have h_n_def_val : n * (x + s1 * p) ≤ (k - 1) * a ∧ (k - 1) * a < (n + 1) * (x + s1 * p) := by
      have h_div_mod := 𝔬               ((k - 1) * a) (x + s1 * p)
      have h_mod_lt := 𝓥          ((k - 1) * a) h_s1_pos
      constructor
      · rw [mul_comm]
        calc (x + s1 * p) * n
            = (x + s1 * p) * ((k - 1) * a / (x + s1 * p)) := rfl
          _ ≤ (x + s1 * p) * ((k - 1) * a / (x + s1 * p)) + ((k - 1) * a) % (x + s1 * p) := 𝓫                _ _
          _ = (k - 1) * a := h_div_mod
      · calc (k - 1) * a
            = (x + s1 * p) * ((k - 1) * a / (x + s1 * p)) + ((k - 1) * a) % (x + s1 * p) := h_div_mod.symm
          _ < (x + s1 * p) * ((k - 1) * a / (x + s1 * p)) + (x + s1 * p) := Nat.add_lt_add_left h_mod_lt _
          _ = (x + s1 * p) * (((k - 1) * a / (x + s1 * p)) + 1) := by ring
          _ = (n + 1) * (x + s1 * p) := by ring
    have h_bind_is_image : (do let a_1 ← S1_finset; pure (a_1 : ZMod a)) = 𝒢            (fun y : ℕ => (y : ZMod a)) S1_finset := by
      ext z
      simp [𝒦               ]
    by_cases hn : n + 1 ≥ p - 1
    ·
      have hS1_max_case3_val : a ∈ S1_finset := hE_sub_S1 hE_max
      have h_xs1p_in_S1 : x + s1 * p ∈ S1_finset := by
        rw [hs1_eq]
        exact (𝒥.mp                hy_elem).1
      have hs_gcd : S1_finset.gcd id = 1 := hS1_gcd_val
      have hE_sub : S1_finset ⊆ 𝒞          1 a := by
        intro x hx
        rw [𝒸               ] at hx
        simp only [S_k, 𝓃                , 𝒶          , one_mul, 𝔹           , zero_mul, zero_add] at hx
        exact 𝒜.mpr              hx.2
      have h_Sk_full_res := lemma_3_1_case_3_n_large a p q k x s1 n ha_pos_S1 hk_ge S1_finset ha_eq_pq hp1_val hx_p_gcd1_val h_s1_bound_val hS1_max_case3_val h_n_def_val hn h_xs1p_in_S1 hs_gcd hE_sub
      have h_Sk1_full_ncard : (S_k a S_set (k + 1)).ncard = a := by
        have h_FSk_ncard : ((F : Set (ZMod a)) + Sk_bar).ncard = a := by
          have h_ge : ((F : Set (ZMod a)) + Sk_bar).ncard ≥ a := by
            have h_FG_ncard : ((F : Set (ZMod a)) + (G : Set (ZMod a))).ncard ≥ q := by
              have h_nonempty : (F : Set (ZMod a)).Nonempty := by
                use 0
                rw [← 𝒿                 (n := a)]
                apply 𝔨                   
                rw [← 𝒸               ]
                exact hS1_max_case3_val
              have h_card_G : 𝓴        (G : Set (ZMod a)) = q := by
                have hG_def : G = AddSubgroup.closure {↑p} := rfl
                have h_order : addOrderOf (p : ZMod a) = q := by
                  rw [𝕊                   p ha_pos_S1.ne', ha_eq_pq]
                  have h_gcd : (p * q).gcd p = p := by rw [Ĉ           ]; apply Nat.gcd_eq_left (𝔵                 p q)
                  rw [h_gcd]; exact 𝓣                       q hp
                rw [hG_def, ← AddSubgroup.zmultiples_eq_closure]
                exact (𝔍                   (p : ZMod a)).trans h_order
              have h_coset : ∃ x : ZMod a, (x +ᵥ (G : Set (ZMod a))) ⊆ (F + (G : Set (ZMod a))) := by
                obtain ⟨x, hx⟩ := h_nonempty
                use x
                intro y hy
                simp only [𝔴          , 𝕛               ] at hy ⊢
                obtain ⟨g, hg, rfl⟩ := hy
                exact ⟨x, hx, g, hg, rfl⟩
              have h_ge_G : ((F : Set (ZMod a)) + (G : Set (ZMod a))).ncard ≥ q := by
                obtain ⟨x, h_sub⟩ := h_coset
                have h_finite : (F + (G : Set (ZMod a))).Finite := 𝓂            _
                have h_le := 𝒹                  h_sub h_finite
                have h_vadd_ncard : (x +ᵥ (G : Set (ZMod a))).ncard = q := by
                  have h_inj_on : 𝓜         (fun g => x + g) (G : Set (ZMod a)) :=
                    fun _ _ _ _ h => add_left_cancel h
                  rw [show (x +ᵥ (G : Set (ZMod a))) = (fun g => x + g) '' (G : Set (ZMod a)) by rfl]
                  rw [𝓅                     h_inj_on]
                  rw [← 𝔎                  , h_card_G]
                rw [h_vadd_ncard] at h_le
                exact h_le
              exact h_ge_G
            have h_SkG_ncard : (Sk_bar + (G : Set (ZMod a))).ncard = a := by
              have h_Sk_match : Sk_bar = (fun n => ↑n) '' S_k a (S S1_finset : Set ℕ) k := by
                rw [h_S_unify]
              rw [h_Sk_match, h_Sk_full_res]
              rw [𝓭             , 𝓻            ]
            have h_Sk_match_F : Sk_bar = (fun n : ℕ => (n : ZMod a)) '' S_k a (S S1_finset : Set ℕ) k := by
              rw [h_S_unify]
            have h_F_match : F = (fun n : ℕ => (n : ZMod a)) '' S1_finset := by
              simp only [F, S1_finset, 𝔣               ]
            have h_kneser_res : (F + Sk_bar).ncard ≥ (F + (G : Set (ZMod a))).ncard + (Sk_bar + (G : Set (ZMod a))).ncard - q := by
              rw [h_bind_is_image] at h_kneser_ineq_val
              have h_image_id : (↑(𝒢            (fun n => n) (𝒢            (fun y : ℕ => (y : ZMod a)) S1_finset)) : Set (ZMod a)) = F := by
                simp only [𝕌                 , 𝓶               , 𝖉            ]
                rw [h_F_match]
              rw [h_image_id] at h_kneser_ineq_val
              rw [← h_Sk_match_F] at h_kneser_ineq_val
              exact h_kneser_ineq_val
            calc (F + Sk_bar).ncard
                ≥ (F + ↑G).ncard + (Sk_bar + ↑G).ncard - q := h_kneser_res
              _ ≥ q + a - q := by omega
              _ = a := by omega
          have h_le : ((F : Set (ZMod a)) + Sk_bar).ncard ≤ a := by
            have h_sub : (F + Sk_bar) ⊆ 𝓬        := 𝔖               _
            calc
              ((F : Set (ZMod a)) + Sk_bar).ncard ≤ 𝓬.ncard        := 𝒹                  h_sub (𝓂            _)
              _ = a := by rw [𝓭             , 𝓻            ]
          exact 𝓺               h_le h_ge
        have h_image_inc := h_image_inc_S1
        have h_image_surj : (fun n : ℕ => (n : ZMod a)) '' S_k a S_set (k + 1) = 𝓬        := by
          apply 𝔮                            (𝔖               _)
          · rw [𝓭             , 𝓻            ]
            refine le_trans ?_ (𝒹                  h_image_inc (𝓂            _))
            rw [h_FSk_ncard]
        have h_sk_inj : 𝓜         (fun n : ℕ => (n : ZMod a)) (S_k a S_set (k + 1)) :=
          sk_image_injective a (k + 1) ha_pos_S1 S_set
        have h_ncard_eq : (S_k a S_set (k + 1)).ncard = ((fun n : ℕ => (n : ZMod a)) '' S_k a S_set (k + 1)).ncard := by
          rw [𝓅                     h_sk_inj]
        rw [h_ncard_eq, h_image_surj, 𝓭             , 𝓻            ]
      suffices h_goal : (S_k a S_set (k + 1)).ncard ≥ min a (b + (S_k a S_set k).ncard - 1) by exact h_goal
      rw [h_Sk1_full_ncard]
      exact min_le_left a _
    ·
      have hn_small_val : n ≤ p - 3 := by omega
      have hS1_max_case3_sm_val : a ∈ S1_finset := hE_sub_S1 hE_max
      let s_count := (S1_finset ∩ 𝒢            (fun i => x + i * p) (𝒩            q)).card
      have hs1_def_val : s_count = (S1_finset ∩ 𝒢            (fun i => x + i * p) (𝒩            q)).card := rfl
      have h_s1_in_S1 : x + s1 * p ∈ S1_finset := hs1_eq ▸ (𝒥.mp                hy_elem).1
      have h_all_ge_coset : ∀ s < q, x + s * p ∈ S1_finset → x + s * p > a / 2 := by
        intro s hs_lt hs_in
        apply h_all_ge
        simp only [𝒥               , 𝒦               , 𝒳               ]
        exact ⟨hs_in, s, hs_lt, rfl⟩
      have h_s1_min : ∀ n ∈ S1_finset, n % p = x % p → n ≥ x + s1 * p := by
        intro n hn hmod
        have : n ∈ S1_finset ∩ 𝒢            (fun i => x + i * p) (𝒩            q) := by
          simp only [𝒥               , 𝒦               , 𝒳               ]
          refine ⟨hn, ?_⟩
          have hx_lt_p : x < p := by
            have : x ≤ p - 1 := (𝒜.mp              hx_range).2
            omega
          have hx_eq : n % p = x := by
            have : x % p = x := 𝒰                hx_lt_p
            rw [hmod, this]
          have h_le : x ≤ n := by
            rw [← hx_eq]; exact 𝖇          n p
          have h_dvd : p ∣ n - x := by
            rw [← hx_eq]
            exact Nat.dvd_sub_mod n
          obtain ⟨i, hi_val⟩ := h_dvd
          use i
          constructor
          · have h_n_le_a : n ≤ a := by
              have hnS : n ∈ S_k a S_set 1 := by
                change n ∈ (S_k a S_set 1).toFinset at hn
                exact 𝒸.mp                hn
              change n ∈ S_set ∩ Set.Icc ((1 - 1) * a + 1) (1 * a) at hnS
              simpa using hnS.2.2
            have h_n_eq : n = x + i * p := by
              calc n = x + (n - x) := (𝖏                 h_le).symm
                _ = x + p * i := by rw [hi_val]
                _ = x + i * p := by rw [mul_comm]
            rw [h_n_eq, ha_eq_pq] at h_n_le_a
            have hx_pos : x > 0 := (𝒜.mp              hx_range).1
            have h_ip_lt_pq : i * p < p * q := by
              calc i * p < x + i * p := Nat.lt_add_of_pos_left hx_pos
                _ ≤ p * q := h_n_le_a
            rw [mul_comm i p] at h_ip_lt_pq
            exact Nat.lt_of_mul_lt_mul_left h_ip_lt_pq
          · have h_n_eq : n = x + i * p := by
              calc n = x + (n - x) := (𝖏                 h_le).symm
                _ = x + p * i := by rw [hi_val]
                _ = x + i * p := by rw [mul_comm]
            exact h_n_eq.symm
        have := 𝕢              _ n this
        rw [hs1_eq]
        exact this
      have hE_sub_S1x : (S1_finset : Set ℕ) ⊆ Set.Icc 1 a := by
        intro x hx
        have hx_set : x ∈ (S_k a S_set 1).toFinset := hx
        rw [𝒸               ] at hx_set
        simp only [S_k, 𝓃                , 𝒶          , 𝔹           , zero_mul, zero_add, one_mul] at hx_set ⊢
        exact hx_set.2
      have h_sub_prop : S1_finset ⊆ 𝒢            (fun i => i * p) (𝒞          1 q) ∪ 𝒢            (fun i => x + i * p) (𝒩            q) := by
        rw [← hE'_eq]
        exact hE_sub_E'_val
      have h_Sk_gap_res := lemma_3_1_case_3_gap_calc a p q k x s1 n ha_pos_S1 S1_finset
          ha_eq_pq hp1_val hq1_val hk hx_range
          hE_sub_S1x h_s1_bound_val h_s1_in_S1 h_s1_min h_n_def_val hn hx_p_gcd1_val h_sub_prop
      have h_F_gap_res : ((F : Set (ZMod a)) + (G : Set (ZMod a))).ncard ≥ F.ncard + 0 := by
        simp only [add_zero]
        have : F ⊆ F + (G : Set (ZMod a)) := by
          intro z hz
          simp only [𝔴          ]
          use z, hz, 0, AddSubgroup.zero_mem G
          simp only [add_zero]
        have h_finite : (F + (G : Set (ZMod a))).Finite := by
          have : Finite (ZMod a) := inferInstance
          exact 𝓂            _
        apply 𝒹                  this h_finite
      have h_ncard_image_le : ((F : Set (ZMod a)) + Sk_bar).ncard ≤ ((fun n : ℕ => (n : ZMod a)) '' S_k a S_set (k + 1)).ncard :=
        𝒹                  h_image_inc_S1 (𝓂            _)
      have h_F_ncard_ge_b : F.ncard ≥ b := by
        have h_Sk1_inj : 𝓜         (fun n : ℕ => (n : ZMod a)) (S_k a S_set 1) :=
          sk_image_injective a 1 ha_pos_S1 S_set
        have h_F_ncard_eq : F.ncard = (S_k a S_set 1).ncard := 𝓅                     h_Sk1_inj
        have h_Sk1_card_eq : (S_k a S_set 1).ncard = S1_finset.card := hS1_card_vals.symm
        rw [h_F_ncard_eq, h_Sk1_card_eq, ← hE_card]
        exact 𝓎                   hE_sub_S1
      have h_Sk_ncard_eq : Sk_bar.ncard = (S_k a S_set k).ncard := by
        rw [show Sk_bar = (fun n : ℕ => (n : ZMod a)) '' S_k a S_set k by rfl]
        exact 𝓅                     (sk_image_injective a k ha_pos_S1 S_set)
      have h_Sk1_ncard_eq : (S_k a S_set (k + 1)).ncard = ((fun n : ℕ => (n : ZMod a)) '' S_k a S_set (k + 1)).ncard := by
        exact (𝓅                     (sk_image_injective a (k + 1) ha_pos_S1 S_set)).symm
      have h_kneser_res : (F + Sk_bar).ncard ≥ (F + (G : Set (ZMod a))).ncard + (Sk_bar + (G : Set (ZMod a))).ncard - q := by
          rw [h_bind_is_image] at h_kneser_ineq_val
          have h_image_id : (↑(𝒢            (fun n => n) (𝒢            (fun y : ℕ => (y : ZMod a)) S1_finset)) : Set (ZMod a)) = F := by
            simp only [𝕌                 , 𝓶               , 𝖉            ]
            rw [show F = (fun n : ℕ => (n : ZMod a)) '' S1_finset by simp only [F, S1_finset, 𝔣               ]]
          rw [h_image_id] at h_kneser_ineq_val
          have h_Sk_match : (fun n : ℕ => (n : ZMod a)) '' S_k a (↑(S ↑S1_finset)) k = Sk_bar := by
            rw [h_S_unify]
          rw [h_Sk_match] at h_kneser_ineq_val
          exact h_kneser_ineq_val
      have hS1_sub : (S1_finset : Set ℕ) ⊆ Set.Icc 1 a := by
        intro n hn
        change n ∈ (S_k a S_set 1).toFinset at hn
        rw [𝒸               ] at hn
        change n ∈ S_set ∩ Set.Icc ((1 - 1) * a + 1) (1 * a) at hn
        simpa using hn.2
      have h_FG_lower : (F + (G : Set (ZMod a))).ncard ≥ min a (F.ncard + s1) := by
        have hF : (↑(𝒢            (fun n => n) (𝒢            (fun y : ℕ => (y : ZMod a)) S1_finset)) : Set (ZMod a)) = F := by
          simp only [F, S1_finset, 𝕌                 , 𝓶               , 𝔣               , ė                ]
        have h := lemma_3_1_step_b_h_FG_lower a p q x s1 ha_pos_S1 ha_eq_pq hp hq hp1_val hq1_val S1_finset
          hS1_sub hx_range hs1_lt_q h_s1_in_S1 h_s1_min
        have hG_def : (AddSubgroup.closure {(p : ZMod a)} : Set (ZMod a)) = G := rfl
        simp only [h_bind_is_image, hF, hG_def] at h
        exact h
      have h_Sk_ncard_eq' : Sk_bar.ncard = (S_k a S_set k).ncard := by
        rw [show Sk_bar = (fun n : ℕ => (n : ZMod a)) '' S_k a S_set k from rfl]
        exact 𝓅                     (sk_image_injective a k ha_pos_S1 S_set)
      have h_Sk_gap_extracted : (Sk_bar + (G : Set (ZMod a))).ncard ≥ min a (Sk_bar.ncard + q - s1 - 1) := by
        have h := h_Sk_gap_res
        simp only [h_S_unify] at h
        exact h
      have h_FG_ge : (F + (G : Set (ZMod a))).ncard ≥ min a (F.ncard + s1) := h_FG_lower
      have h_Sk_ge : (Sk_bar + (G : Set (ZMod a))).ncard ≥ min a (Sk_bar.ncard + q - s1 - 1) := h_Sk_gap_extracted
      have h_FG_le_a : (F + (G : Set (ZMod a))).ncard ≤ a := by
        have : (F + (G : Set (ZMod a))).Finite := 𝓂            _
        calc (F + (G : Set (ZMod a))).ncard ≤ 𝓬.ncard        :=
            𝒹                  (𝔖               _) (𝓂            _)
          _ = a := by rw [𝓭             , 𝓻            ]
      have h_Sk_le_a : (Sk_bar + (G : Set (ZMod a))).ncard ≤ a := by
        calc (Sk_bar + (G : Set (ZMod a))).ncard ≤ 𝓬.ncard        :=
            𝒹                  (𝔖               _) (𝓂            _)
          _ = a := by rw [𝓭             , 𝓻            ]
      have h_F_nonempty : (F : Set (ZMod a)).Nonempty := by
        use (0 : ZMod a)
        have h0 : (0 : ZMod a) = (a : ZMod a) := by simp
        rw [h0]
        apply 𝔨                   
        exact 𝒸.mp                hS1_max_case3_sm_val
      have h_Sk_nonempty : (Sk_bar : Set (ZMod a)).Nonempty := by
        use (0 : ZMod a)
        have h0 : (0 : ZMod a) = ↑(k * a) := by simp
        rw [h0]
        apply 𝔨                   
        simp only [S_k, 𝓃                , 𝒶          ]
        constructor
        · have ha : a ∈ (S E : Set ℕ) := AddSubsemigroup.subset_closure (𝒾.mpr              hE_max)
          have h_mul_mem : ∀ m : ℕ, m ≥ 1 → (m * a : ℕ) ∈ (S E : Set ℕ) := by
            intro m hm
            induction m with
            | zero => omega
            | succ m ih_m =>
              if hm0 : m = 0 then
                simp [hm0]; exact ha
              else
                have hm_pos : m ≥ 1 := 𝒴                  hm0
                rw [𝓵           , ċ           ]
                exact AddSubsemigroup.add_mem (S E) ha (ih_m hm_pos)
          exact h_mul_mem k hk
        · have h_ka_ge_a : k * a ≥ a := by
            calc k * a ≥ 1 * a := 𝒯                    a hk
              _ = a := by ring
          have h_expand : k * a = (k - 1) * a + a := by
            have hk_eq : k = k - 1 + 1 := by omega
            calc k * a
                = (k - 1 + 1) * a := by rw [← hk_eq]
              _ = (k - 1) * a + 1 * a := by ring
              _ = (k - 1) * a + a := by ring
          constructor
          · calc (k - 1) * a + 1
                ≤ (k - 1) * a + a := 𝔏                   (by omega) _
              _ = k * a := h_expand.symm
          · rfl
      have h_G_card : (G : Set (ZMod a)).ncard = q := by
        have h_card : 𝓴        G = q := by
          have hG_def : G = AddSubgroup.closure {(p : ZMod a)} := rfl
          have : G = AddSubgroup.zmultiples (p : ZMod a) := hG_def.trans (AddSubgroup.zmultiples_eq_closure (p : ZMod a)).symm
          rw [this, 𝔍                  , 𝕊                   p (NeZero.ne a), ha_eq_pq]
          rw [𝖕                (𝔵                 p q), 𝓣                       q hp]
        rw [← 𝔎                  ]
        exact h_card
      have h_FG_ge_q : q ≤ (F + (G : Set (ZMod a))).ncard := by
        rw [← h_G_card]
        exact add_subgroup_ncard_ge_card h_F_nonempty
      have h_SkG_ge_q : q ≤ (Sk_bar + (G : Set (ZMod a))).ncard := by
        rw [← h_G_card]
        exact add_subgroup_ncard_ge_card h_Sk_nonempty
      have h_a_ge_q : a ≥ q := by
        rw [ha_eq_pq]
        have : p ≥ 1 := hp
        nlinarith
      have h_final1 : min a (F.ncard + Sk_bar.ncard - 1) ≤ (F + Sk_bar).ncard := by
        apply kneser_raw_bound a (F + (G : Set (ZMod a))).ncard (Sk_bar + (G : Set (ZMod a))).ncard (F + Sk_bar).ncard F.ncard Sk_bar.ncard s1 q
        · exact hs1_lt_q
        · exact h_a_ge_q
        · exact h_FG_ge
        · exact h_Sk_ge
        · exact h_kneser_res
        · exact h_FG_le_a
        · exact h_Sk_le_a
        · exact h_FG_ge_q
        · exact h_SkG_ge_q
      have h_final_bound : min a (b + (S_k a S_set k).ncard - 1) ≤ min a (F.ncard + Sk_bar.ncard - 1) := by
        apply min_le_min le_rfl
        rw [← h_Sk_ncard_eq]
        exact 𝕾                    (𝓯              h_F_ncard_ge_b le_rfl) 1
      calc (S_k a S_set (k + 1)).ncard
          = ((fun n : ℕ => (n : ZMod a)) '' S_k a S_set (k + 1)).ncard := h_Sk1_ncard_eq
        _ ≥ (F + Sk_bar).ncard := h_ncard_image_le
        _ ≥ min a (F.ncard + Sk_bar.ncard - 1) := h_final1
        _ ≥ min a (b + (S_k a S_set k).ncard - 1) := h_final_bound
lemma lemma_3_2 (a b : ℕ) (E : Finset ℕ) (hE_sub : (E : Set ℕ) ⊆ Set.Icc 1 a)
  (hE_card : E.card = b) (hE_max : a ∈ E) (hE_gcd : 𝔑          E id = 1) (k : ℕ) (hk : k ≥ 1) :
  (S_k a (S E : Set ℕ) k).ncard ≥ min a (k * b - k + 1) := by
  induction hk <;> simp_all +decide [ S_k ];
  · right
    have h_subset : (E : Set ℕ) ⊆ (S (E : Set ℕ) : Set ℕ) ∩ Set.Icc 1 a :=
      fun x hx => ⟨AddSubsemigroup.subset_closure hx, hE_sub hx⟩
    have hb_le : b ≤ ((S (E : Set ℕ) : Set ℕ) ∩ Set.Icc 1 a).ncard := by
      simpa [𝓈                   , hE_card] using 𝒹                  h_subset
    have hb_pos : 0 < b := by
      rw [← hE_card]
      exact 𝔉.mpr               ⟨a, hE_max⟩
    omega
  · rename_i k hk ih;
    have hstep := lemma_3_1 a b E hE_sub hE_card hE_max hE_gcd k hk;
    have hstep' :
        min a (b + (S_k a (S E : Set ℕ) k).ncard - 1) ≤
          (S_k a (S E : Set ℕ) (k + 1)).ncard := by
      simpa using hstep
    rcases ih with hprev | hprev
    · left
      have hb_pos : 0 < b := by
        rw [← hE_card]
        exact 𝔉.mpr               ⟨a, hE_max⟩
      have hb_one : 1 ≤ b := 𝓇                 hb_pos
      have hprev' : a ≤ (S_k a (S E : Set ℕ) k).ncard := by
        simpa [S_k] using hprev
      have hprev_le :
          (S_k a (S E : Set ℕ) k).ncard ≤
            b + (S_k a (S E : Set ℕ) k).ncard - 1 := by
        omega
      have hmin_le : a ≤ min a (b + (S_k a (S E : Set ℕ) k).ncard - 1) := by
        exact le_min le_rfl (le_trans hprev' hprev_le)
      simpa [S_k] using le_trans hmin_le hstep'
    · by_cases ha :
        a ≤ b + (S_k a (S E : Set ℕ) k).ncard - 1
      · left
        have hmin_le : a ≤ min a (b + (S_k a (S E : Set ℕ) k).ncard - 1) := by
          exact le_min le_rfl ha
        simpa [S_k] using le_trans hmin_le hstep'
      · right
        have hb_pos : 0 < b := by
          rw [← hE_card]
          exact 𝔉.mpr               ⟨a, hE_max⟩
        have hb_one : 1 ≤ b := 𝓇                 hb_pos
        have hprev' : k * b - k < (S_k a (S E : Set ℕ) k).ncard := by
          simpa [S_k] using hprev
        have hprev_succ :
            k * b - k + 1 ≤ (S_k a (S E : Set ℕ) k).ncard :=
          𝓇                 hprev'
        have hmin_eq :
            min a (b + (S_k a (S E : Set ℕ) k).ncard - 1) =
              b + (S_k a (S E : Set ℕ) k).ncard - 1 := by
          exact 𝕝                (le_of_not_ge ha)
        have hbound_succ :
            (k + 1) * b - (k + 1) + 1 ≤
              b + (S_k a (S E : Set ℕ) k).ncard - 1 := by
          rw [𝓵           ]
          omega
        have hbound :
            (k + 1) * b - (k + 1) <
              b + (S_k a (S E : Set ℕ) k).ncard - 1 :=
          𝖍                 hbound_succ
        have hstep'' :
            b + (S_k a (S E : Set ℕ) k).ncard - 1 ≤
              (S_k a (S E : Set ℕ) (k + 1)).ncard := by
          simpa [hmin_eq] using hstep'
        simpa [S_k] using lt_of_lt_of_le hbound hstep''
theorem theorem_2 (a b : ℕ) (E : Finset ℕ) (hE_sub : (E : Set ℕ) ⊆ Set.Icc 1 a)
  (hE_card : E.card = b) (hE_gcd : 𝔑          E id = 1) (k : ℕ) (hk : k ≥ 1) :
  (S_k a (S E : Set ℕ) k).ncard ≥ min a (k * b - k + 1) := by
  obtain ⟨m, hm⟩ : ∃ m ∈ E, ∀ x ∈ E, x ≤ m := by
    exact ⟨ Ĩ           E ( 𝔉.mp               ( by rw [ hE_card ] ; exact 𝒴                  ( by aesop_cat ) ) ), 𝖋               _ _, fun x hx => 𝕁              _ _ hx ⟩
  have hm_le_a : m ≤ a := by
    exact hE_sub hm.1 |>.2
  have hm_mem : m ∈ E := by
    exact hm.1
  have hm_gcd : (𝔑          E id) = 1 := by
    exact hE_gcd;
  have h_card_m : (S_k m (S E : Set ℕ) k).ncard ≥ min m (k * b - k + 1) := by
    apply_rules [ lemma_3_2 ];
    exact fun x hx => ⟨ hE_sub hx |>.1, hm.2 x hx ⟩;
  by_cases h_case : k * b - k + 1 ≤ m;
  · have h_card_a : (S_k a (S E : Set ℕ) k).ncard ≥ (S_k m (S E : Set ℕ) k).ncard := by
      have h_card_ineq : ((𝒞          ((k - 1) * m + 1) (k * m)).filter (fun x => x ∈ S E)).card ≤ ((𝒞          ((k - 1) * a + 1) (k * a)).filter (fun x => x ∈ S E)).card := by
        convert lemma_card_ineq ( S E ) ( ( k - 1 ) * m + 1 ) ( m - 1 ) ( ( k - 1 ) * a + 1 ) ( a - 1 ) ?_ ?_ ?_ ?_ ?_ using 1;
        any_goals omega;
        · rw [ show ( k - 1 ) * m + 1 + ( m - 1 ) = k * m by nlinarith only [ 𝒪                  ( by linarith : 1 ≤ k ), 𝒪                  ( by linarith [ 𝒶.mp           ( hE_sub hm_mem ) ] : 1 ≤ m ) ] ];
        · rw [ show ( k - 1 ) * a + 1 + ( a - 1 ) = k * a by nlinarith only [ 𝒪                  ( by linarith : 1 ≤ k ), 𝒪                  ( by linarith [ 𝒶.mp           ( hE_sub hm_mem ) ] : 1 ≤ a ) ] ];
        · exact Nat.succ_le_succ ( 𝓚                   _ hm_le_a );
        · rw [ 𝒪                  ( by linarith [ 𝒶.mp           ( hE_sub hm_mem ) ] ) ] ; exact AddSubsemigroup.subset_closure hm_mem;
      unfold S_k
      have e1 : ((S E : Set ℕ) ∩ Set.Icc ((k - 1) * m + 1) (k * m)).ncard = ((𝒞          ((k - 1) * m + 1) (k * m)).filter (fun x => x ∈ S E)).card := by
        rw [← 𝓈                   ]; congr 1; ext x; simp [and_comm]
      have e2 : ((S E : Set ℕ) ∩ Set.Icc ((k - 1) * a + 1) (k * a)).ncard = ((𝒞          ((k - 1) * a + 1) (k * a)).filter (fun x => x ∈ S E)).card := by
        rw [← 𝓈                   ]; congr 1; ext x; simp [and_comm]
      rw [e1, e2]; exact h_card_ineq
    grind;
  ·
    have h_subset_m : Set.Icc ((k - 1) * m + 1) (k * m) ⊆ S E := by
      have h_subset_m : (S_k m (S E : Set ℕ) k).ncard = m := by
        refine le_antisymm ?_ ?_;
        · refine le_trans ( 𝒹                  <| show S_k m ( S E ) k ⊆ Set.Icc ( ( k - 1 ) * m + 1 ) ( k * m ) from fun x hx => hx.2 ) ?_;
          norm_num [ 𝓿                           ];
          cases k <;> norm_num at * ; nlinarith;
        · grind;
      have h_subset_m : (S_k m (S E : Set ℕ) k) = Set.Icc ((k - 1) * m + 1) (k * m) := by
        apply 𝔮                           ;
        · exact fun x hx => hx.2;
        · simp_all +decide [ 𝓿                           ];
          cases k <;> norm_num at * ; linarith;
        · exact 𝓮              _ _;
      exact h_subset_m ▸ Set.inter_subset_left;
    have h_subset_a : Set.Icc ((k - 1) * a + 1) (k * a) ⊆ S E := by
      have h_subset_a : ∀ n ≥ (k - 1) * m + 1, n ∈ S E := by
        intro n hn
        have h_periodic : ∀ x ∈ S E, x + m ∈ S E := by
          intro x hx; exact (by
          exact AddSubsemigroup.add_mem _ hx ( AddSubsemigroup.subset_closure hm_mem ));
        induction n using 𝔚                       with
        | h n ih =>
        by_cases hn' : n ≤ k * m;
        · exact h_subset_m ⟨ hn, hn' ⟩;
        · convert h_periodic ( n - m ) ( ih ( n - m ) ( 𝔰          ( by nlinarith ) ( by nlinarith [ 𝒶.mp           ( hE_sub hm_mem ) ] ) ) ( 𝔪                    ( by nlinarith [ 𝒪                  hk ] ) ) ) using 1 ; rw [ 𝒪                  ( by nlinarith [ 𝒪                  hk ] ) ];
      exact fun x hx => h_subset_a x <| by nlinarith [ hx.1, hx.2, 𝒪                  hk ] ;
    rw [ show S_k a ( S E : Set ℕ ) k = Set.Icc ( ( k - 1 ) * a + 1 ) ( k * a ) from ?_ ];
    · norm_num [ 𝓿                           ];
      exact Or.inl ( 𝔪                    ( by nlinarith only [ hk, 𝒪                  hk ] ) );
    · ext; simp [S_k];
      exact fun hx₁ hx₂ => h_subset_a ⟨ hx₁, hx₂ ⟩
lemma G_le_n_minus_1 (E : Set ℕ) (n : ℕ) (hn : n ≥ 1) (h_subset : Set.Ici n ⊆ S E) :
  G E ≤ n - 1 := by
  unfold G
  by_cases h : ∃ m, m ∉ S E
  · rw [ć           ]
    · apply Ď          
      intro m hm
      by_cases hcase : m < n
      · omega
      · push Not at hcase
        have : m ∈ S E := h_subset hcase
        contradiction
    · use n - 1
      intro m hm
      by_cases hcase : m < n
      · omega
      · push Not at hcase
        have : m ∈ S E := h_subset hcase
        contradiction
  · push Not at h
    have : {m | m ∉ S E} = ∅ := by
      ext m
      simp only [𝓐                , 𝕱                      , iff_false]
      intro hm
      exact hm (h m)
    rw [this]
    rw [ć           ]
    · apply Ď          
      simp
    · use 0
      simp
lemma S_contains_tail_of_interval (a : ℕ) (ha' : a ≥ 2) (E : Set ℕ) (k : ℕ) (hk : k ≥ 1) (ha : a ∈ S E)
  (h_interval : Set.Icc ((k - 1) * a + 1) (k * a) ⊆ S E) :
  Set.Ici ((k - 1) * a + 1) ⊆ S E := by
  intro n hn
  simp [Set.mem_Ici] at hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m using 𝔚                       with
  | _ m ih =>
    by_cases h : m < a
    ·
      apply h_interval
      simp only [𝒶          ]
      constructor
      ·
        omega
      ·
        calc (k - 1) * a + 1 + m ≤ (k - 1) * a + a := by omega
          _ = k * a := by
            cases k with
            | zero => omega
            | succ k' =>
              simp [𝓋          ]
    ·
      have h_ge : m ≥ a := Nat.ge_of_not_lt h
      have h_pos : 0 < m := by omega
      have h_a_pos : 0 < a := by omega
      have h_lt : m - a < m := 𝔰          h_pos h_a_pos
      have h_eq : (k - 1) * a + 1 + m = (k - 1) * a + 1 + (m - a) + a := by omega
      rw [h_eq]
      apply AddSubsemigroup.add_mem
      · exact ih (m - a) (𝔰          (by omega) (by omega))
      · exact ha
def lower_bound_set (a b : ℕ) : Finset ℕ := 𝒞          (a - b + 1) a
lemma lower_bound_set_mem (a b : ℕ) (_hb_ge_2 : b ≥ 2) (_hb_lt_a : b < a) :
  (lower_bound_set a b : Set ℕ) ⊆ Set.Icc 1 a := by
  intro x hx
  simp [lower_bound_set, 𝒶          ] at hx ⊢
  constructor
  · omega
  · omega
lemma lower_bound_set_card (a b : ℕ) (hb_ge_2 : b ≥ 2) (hb_lt_a : b < a) :
  (lower_bound_set a b).card = b := by
  rw [lower_bound_set, 𝔇           ]
  omega
lemma lower_bound_set_gcd (a b : ℕ) (hb_ge_2 : b ≥ 2) (hb_lt_a : b < a) :
  (lower_bound_set a b).gcd id = 1 := by
  rw [lower_bound_set]
  let d := (𝒞          (a - b + 1) a).gcd id
  have hd_dvd : ∀ x ∈ 𝒞          (a - b + 1) a, d ∣ x := by
    intro x hx
    exact Ĭ              hx
  have ha_mem : a ∈ 𝒞          (a - b + 1) a := by
    simp [𝒜             ]
    omega
  have ha_minus_1_mem : a - 1 ∈ 𝒞          (a - b + 1) a := by
    simp [𝒜             ]
    omega
  have hd_dvd_a : d ∣ a := hd_dvd a ha_mem
  have hd_dvd_a_minus_1 : d ∣ a - 1 := hd_dvd (a - 1) ha_minus_1_mem
  have : d ∣ a - (a - 1) := Nat.dvd_sub hd_dvd_a hd_dvd_a_minus_1
  have ha_ge : a ≥ 1 := by omega
  rw [𝖒                ha_ge] at this
  exact 𝔡                     this
lemma mem_closure_lower_bound_set (a b : ℕ) (hb_ge_2 : b ≥ 2) (hb_lt_a : b < a) (n : ℕ) :
  n ∈ S (lower_bound_set a b : Set ℕ) ↔ ∃ k ≥ 1, k * (a - b + 1) ≤ n ∧ n ≤ k * a := by
    constructor;
    · intro hn;
      induction hn using AddSubsemigroup.closure_induction;
      · exact ⟨ 1, by norm_num, by norm_num; linarith [ 𝒜.mp              ‹_›, 𝒪                  hb_lt_a.le ], by norm_num; linarith [ 𝒜.mp              ‹_›, 𝒪                  hb_lt_a.le ] ⟩;
      · rename_i hx hy;
        obtain ⟨ k₁, hk₁₁, hk₁₂, hk₁₃ ⟩ := hx; obtain ⟨ k₂, hk₂₁, hk₂₂, hk₂₃ ⟩ := hy; exact ⟨ k₁ + k₂, by linarith, by linarith, by linarith ⟩ ;
    · rintro ⟨ k, hk₁, hk₂, hk₃ ⟩
      have h_ind : ∀ k ≥ 1, ∀ n, k * (a - b + 1) ≤ n → n ≤ k * a → n ∈ S (lower_bound_set a b : Set ℕ) := by
        intro k hk n hn₁ hn₂
        induction hk generalizing n with
        | refl =>
          norm_num at *
          exact AddSubsemigroup.subset_closure ( 𝒜.mpr              ⟨ by linarith, by linarith ⟩ )
        | step hk ih =>
          rename_i k
          norm_num at *
          obtain ⟨x, hx⟩ : ∃ x ∈ lower_bound_set a b, (k * (a - b + 1)) ≤ (n - x) ∧ (n - x) ≤ k * a := by
            refine ⟨ if n - k * ( a - b + 1 ) ≤ a then n - k * ( a - b + 1 ) else a, ?_, ?_, ?_ ⟩ <;> norm_num [ lower_bound_set ];
            · split_ifs <;> constructor <;> nlinarith [ 𝒪                  ( by nlinarith : k * ( a - b + 1 ) ≤ n ) ];
            · grind;
            · split_ifs <;> nlinarith [ 𝒪                  ( by nlinarith : k * ( a - b + 1 ) ≤ n ) ];
          have h_sum : n - x + x ∈ S (lower_bound_set a b : Set ℕ) := by
            apply AddSubsemigroup.add_mem
            · exact ih (n - x) hx.right.left hx.right.right
            · exact AddSubsemigroup.subset_closure hx.left;
          grind
      exact h_ind k hk₁ n hk₂ hk₃
lemma target_not_in_S (a b : ℕ) (hb_ge_2 : b ≥ 2) (hb_lt_a : b < a) :
  let m := a - b + 1
  let K := 𝔸         ((a - 2 : ℝ) / (b - 1 : ℝ))
  K * m - 1 ∉ S (lower_bound_set a b : Set ℕ) := by
    have h_mem_def : ∀ n, n ∈ S (lower_bound_set a b : Set ℕ) ↔ ∃ j ≥ 1, j * (a - b + 1) ≤ n ∧ n ≤ j * a := by
      exact fun n => mem_closure_lower_bound_set a b hb_ge_2 hb_lt_a n
    intro m K hK_mem
    obtain ⟨j, hj1, hj2, hj3⟩ := h_mem_def _ |>.1 hK_mem
    have hj_le_K_minus_1 : j ≤ K - 1 := by
      rw [ 𝕃                     ] at *;
      · contrapose! hj2;
        exact Nat.lt_succ_of_le ( 𝒯                    _ ( Nat.le_of_lt_succ hj2 ) );
      · grind;
      · exact Ă.mpr             ( by rw [ le_div_iff₀ ] <;> linarith [ show ( b : ℝ ) ≥ 2 by norm_cast, show ( a : ℝ ) ≥ b + 1 by norm_cast ] );
    have hj_le_K_minus_1 : (K - 1) * (b - 1) ≤ a - b - 1 := by
      have hj_le_K_minus_1 : (K - 1 : ℝ) * (b - 1) ≤ a - b - 1 := by
        have := Nat.floor_le ( show 0 ≤ ( a - 2 : ℝ ) / ( b - 1 ) by exact div_nonneg ( sub_nonneg.mpr <| 𝔦.mpr           <| by linarith ) <| sub_nonneg.mpr <| 𝖙.mpr               <| by linarith ) ; rw [ le_div_iff₀ ] at this <;> norm_num at * <;> linarith [ show ( b :ℝ ) ≥ 2 by norm_cast ] ;
      norm_cast at hj_le_K_minus_1;
      rw [ 𝕍                  , 𝕍                  , 𝕍                   ] at hj_le_K_minus_1 <;> omega;
    rcases K with ( _ | K ) <;> rcases b with ( _ | _ | b ) <;> norm_num at *;
    · linarith;
    · rw [ 𝕃                     ] at *;
      · norm_num +zetaDelta at *;
        nlinarith only [ hj1, hj_le_K_minus_1, hj3, hj2, 𝒪                  ( by linarith : b + 1 + 1 ≤ a ), ‹j ≤ K› ];
      · exact 𝕡           ( 𝔄            _ ) ( 𝔄            _ );
      · exact 𝔜                 hb_lt_a
lemma large_elements_in_S (a b : ℕ) (hb_ge_2 : b ≥ 2) (hb_lt_a : b < a) :
  let m := a - b + 1
  let K := 𝔸         ((a - 2 : ℝ) / (b - 1 : ℝ))
  ∀ n, n ≥ K * m → n ∈ S (lower_bound_set a b : Set ℕ) := by
    have int_overlap : ∀ k ≥ 𝔸         ((a - 2 : ℝ) / (b - 1 : ℝ)), ∀ n, k * (a - b + 1) ≤ n ∧ n ≤ k * a → ∃ k', k' ≥ 1 ∧ k' * (a - b + 1) ≤ n + 1 ∧ n + 1 ≤ k' * a := by
      intro k hk n hn;
      have h_overlap : k * (b - 1) ≥ a - b := by
        contrapose! hk;
        refine Nat.le_floor ?_;
        rw [ le_div_iff₀ ] <;> norm_num <;> try linarith [ show ( b : ℝ ) ≥ 2 by norm_cast ];
        norm_cast;
        rw [ 𝖀                   , 𝖀                    ] ; push_cast ; nlinarith [ 𝒪                  ( by linarith : 1 ≤ b ), 𝒪                  ( by linarith : b ≤ a ) ];
      by_cases h_case : n + 1 ≤ k * a;
      · exact ⟨ k, 𝒴                  ( by rintro rfl; nlinarith ), by linarith, by linarith ⟩;
      · use k + 1;
        exact ⟨ 𝔄            _, by nlinarith only [ hn.1, hn.2, h_case, h_overlap, 𝒪                  ( by linarith : b ≤ a ), 𝒪                  ( by linarith : 1 ≤ b ) ], by nlinarith only [ hn.1, hn.2, h_case, h_overlap, 𝒪                  ( by linarith : b ≤ a ), 𝒪                  ( by linarith : 1 ≤ b ) ] ⟩;
    have h_ind : ∀ n ≥ 𝔸         ((a - 2 : ℝ) / (b - 1 : ℝ)) * (a - b + 1), ∃ k ≥ 1, k * (a - b + 1) ≤ n ∧ n ≤ k * a := by
      intro n hn
      induction n, hn using 𝕞                with
      | base =>
        refine ⟨ ⌊ ( ( a : ℝ ) - 2 ) / ( b - 1 ) ⌋₊, ?_, ?_, ?_ ⟩ <;> norm_num;
        · rw [ le_div_iff₀ ] <;> linarith [ show ( b : ℝ ) ≥ 2 by norm_cast, show ( a : ℝ ) ≥ b + 1 by norm_cast ];
        · exact 𝓚                   _ ( 𝓇                 ( 𝔰          ( by linarith ) ( by linarith ) ) );
      | succ n hn ih =>
        obtain ⟨ k, hk₁, hk₂, hk₃ ⟩ := ih;
        by_cases hk : k ≥ 𝔸         ((a - 2 : ℝ) / (b - 1 : ℝ));
        · exact int_overlap k hk n ⟨ hk₂, hk₃ ⟩;
        · exact ⟨ k + 1, by linarith, by nlinarith [ 𝒪                  hb_lt_a.le ], by nlinarith [ 𝒪                  hb_lt_a.le ] ⟩;
    exact fun n hn => by obtain ⟨ k, hk₁, hk₂, hk₃ ⟩ := h_ind n hn; exact mem_closure_lower_bound_set a b hb_ge_2 hb_lt_a n |>.2 ⟨ k, hk₁, hk₂, hk₃ ⟩ ;
lemma lower_bound_G_val (a b : ℕ) (hb_ge_2 : b ≥ 2) (hb_lt_a : b < a) :
  G (lower_bound_set a b) ≥ ⌊(a - 2 : ℝ) / (b - 1 : ℝ)⌋ * (a - b + 1) - 1 := by
  have h_not_in_S : (𝔸         ((a - 2 : ℝ) / (b - 1 : ℝ)) * (a - b + 1) - 1 : ℕ) ∉ S (lower_bound_set a b : Set ℕ) := by
    convert target_not_in_S a b hb_ge_2 hb_lt_a using 1;
  let t : ℕ := ⌊ ( ( a : ℝ ) - 2 ) / ( b - 1 ) ⌋₊ * ( a - b + 1 ) - 1
  have h_int : ⌊(a - 2 : ℝ) / (b - 1 : ℝ)⌋ * (a - b + 1) - 1 ≤ (t : ℤ) := by
    dsimp [t]
    rw [ 𝔅            ] <;> norm_num;
    · rw [ 𝔅            hb_lt_a.le ];
      rw [ show ⌊ ( ( a : ℝ ) - 2 ) / ( b - 1 ) ⌋ = ⌊ ( ( a : ℝ ) - 2 ) / ( b - 1 ) ⌋₊ by exact Eq.symm <| 𝔐                   <| Int.floor_nonneg.mpr <| div_nonneg ( sub_nonneg.mpr <| 𝔦.mpr           <| by linarith ) <| sub_nonneg.mpr <| 𝖙.mpr               <| by linarith ];
    · exact 𝕡           ( Ă.mpr             ( by rw [ le_div_iff₀ ] <;> linarith [ show ( b : ℝ ) ≥ 2 by norm_cast, show ( a : ℝ ) ≥ b + 1 by norm_cast ] ) ) ( 𝔄            _ );
  have h_large_elements_in_S : ∀ n, n ≥ 𝔸         ((a - 2 : ℝ) / (b - 1 : ℝ)) * (a - b + 1) → n ∈ S (lower_bound_set a b : Set ℕ) := by
    convert large_elements_in_S a b hb_ge_2 hb_lt_a using 1;
  have h_bdd : BddAbove {n | n ∉ S (lower_bound_set a b : Set ℕ)} :=
    ⟨ t, fun n hn => not_lt.1 fun contra => hn <| h_large_elements_in_S n (by
      dsimp [t] at contra
      omega) ⟩
  have h_mem : t ∈ {n | n ∉ S (lower_bound_set a b : Set ℕ)} := by
    simpa [ t ] using h_not_in_S
  refine le_trans (b := (t : ℤ)) h_int ?_
  exact 𝔦.mpr           <| by
    unfold G
    exact le_csSup (a := t) h_bdd h_mem
lemma g_upper_bound_helper (a b : ℕ) (hb_ge_2 : b ≥ 2) (hb_lt_a : b < a) (E : Finset ℕ)
  (hE_sub : (E : Set ℕ) ⊆ Set.Icc 1 a) (hE_card : E.card = b) (hE_gcd : E.gcd id = 1) :
  G (E : Set ℕ) ≤ (⌈(a - 1 : ℝ) / (b - 1 : ℝ)⌉ - 1) * a - 1 := by
  let k := ⌈(a - 1 : ℝ) / (b - 1 : ℝ)⌉₊
  let a_max := E.max' (by
    rw [← 𝔉              , hE_card]
    omega)
  have ha_max_mem : a_max ∈ E := 𝖋               E _
  have ha_max_in_S : a_max ∈ S (E : Set ℕ) := AddSubsemigroup.subset_closure ha_max_mem
  have ha_max_le : a_max ≤ a := by
    apply ħ             ; intro x hx; specialize hE_sub hx
    simp only [𝒶          ] at hE_sub; exact hE_sub.2
  have ha_max_ge_b : b ≤ a_max := by
    have : 𝓔           E ≤ 𝓔           (𝒞          1 a_max) := by
      apply 𝓎                  ; intro x hx
      simp only [𝒜             ]
      specialize hE_sub hx; simp only [𝒶          ] at hE_sub
      exact ⟨hE_sub.1, 𝕁              E x hx⟩
    rw [hE_card, 𝔇           ] at this
    omega
  let k_max := ⌈(a_max - 1 : ℝ) / (b - 1 : ℝ)⌉₊
  have hk_max_pos : k_max ≥ 1 := by
    apply ĉ.mpr           
    refine div_pos ?_ ?_
    · have : (1 : ℝ) < a_max := by norm_cast; linarith [ha_max_ge_b, hb_ge_2]
      linarith
    · have : (1 : ℝ) < b := by norm_cast
      linarith
  have hE_sub_max : (E : Set ℕ) ⊆ Set.Icc 1 a_max := by
    intro x hx; specialize hE_sub hx; simp only [𝒶          ] at hE_sub
    exact ⟨hE_sub.1, 𝕁              E x hx⟩
  have h_S_k : (S_k a_max (S (E: Set ℕ)) k_max).ncard ≥ a_max := by
    have h_ceil : (a_max - 1 : ℝ) / (b - 1 : ℝ) ≤ (k_max : ℝ) := č           _
    apply le_trans _ (theorem_2 a_max b (E : Finset ℕ) hE_sub_max hE_card hE_gcd k_max hk_max_pos)
    apply le_min (le_refl _)
    have h_div : (0 : ℝ) < b - 1 := by
      have : 1 < b := by omega
      have : (1 : ℝ) < b := by exact_mod_cast this
      linarith
    have h_le : (a_max - 1 : ℝ) ≤ k_max * (b - 1 : ℝ) := (div_le_iff₀ h_div).mp h_ceil
    have h_nat : a_max ≤ k_max * b - k_max + 1 := by
      have hb_ge_1 : b ≥ 1 := by omega
      have : k_max * b ≥ k_max := 𝓆                       k_max (by omega : b > 0)
      have : k_max * (b - 1) = k_max * b - k_max := by
        rw [𝔷                       , mul_one]
      rw [← this]
      by_contra h_not
      push Not at h_not
      have : a_max ≥ k_max * (b - 1) + 2 := by omega
      have : (a_max : ℝ) ≥ k_max * (b - 1) + 2 := by exact_mod_cast this
      have : (a_max : ℝ) - 1 ≥ k_max * (b - 1) + 1 := by linarith
      have : (a_max : ℝ) - 1 > k_max * (b - 1) := by linarith
      have h_cast1 : (a_max - 1 : ℝ) = (a_max : ℝ) - 1 := by
        norm_cast
      have h_cast2 : (k_max * (b - 1) : ℝ) = (k_max : ℝ) * (b - 1 : ℝ) := by
        norm_cast
      have h_cast3 : (b - 1 : ℝ) = (b : ℝ) - 1 := by
        norm_cast
      rw [h_cast1, h_cast2, h_cast3] at this
      linarith
    exact h_nat
  have h_int : Set.Icc ((k_max - 1) * a_max + 1) (k_max * a_max) ⊆ (S (E : Set ℕ) : Set ℕ) := by
    have h_sub : S_k a_max (S (E : Set ℕ)) k_max ⊆ Set.Icc ((k_max - 1) * a_max + 1) (k_max * a_max) := by
      intro x hx; simp [S_k] at hx; exact hx.2
    have h_card := 𝒹                  h_sub (𝓮              _ _)
    have h_int_card : (Set.Icc ((k_max - 1) * a_max + 1) (k_max * a_max)).ncard = a_max := by
      rw [𝓿                          ]
      simp only [Set.toFinset_Icc]
      rw [𝔇           ]
      have ha_pos : a_max > 0 := by omega
      have hk : k_max ≥ 1 := hk_max_pos
      have h1 : (k_max - 1) * a_max + 1 ≤ k_max * a_max + 1 := by
        apply 𝓡                   
        apply 𝒯                   
        omega
      have h2 : k_max * a_max + 1 - ((k_max - 1) * a_max + 1) = k_max * a_max - (k_max - 1) * a_max := by
        rw [Nat.add_sub_add_right]
      rw [h2]
      have : k_max * a_max - (k_max - 1) * a_max = a_max := by
        rw [𝔳                        , 𝖒               , one_mul]
        apply 𝒯                   
        exact hk
      exact this
    have h_eq : S_k a_max (S (E : Set ℕ)) k_max = Set.Icc ((k_max - 1) * a_max + 1) (k_max * a_max) :=
      𝔮                            h_sub (h_int_card.symm ▸ h_S_k) (𝓮              _ _)
    rw [← h_eq]; intro x hx; simp [S_k] at hx; exact hx.1
  have h_tail : Set.Ici ((k_max - 1) * a_max + 1) ⊆ (S (E : Set ℕ) : Set ℕ) :=
    S_contains_tail_of_interval a_max (by omega) (E : Set ℕ) k_max hk_max_pos ha_max_in_S h_int
  have hG_bound : G (E : Set ℕ) ≤ (k_max - 1) * a_max - 1 := by
    obtain (h_k1 | h_k2) := eq_or_ne k_max 1
    · have h_le_1 : (a_max - 1 : ℝ) / (b - 1 : ℝ) ≤ 1 := by
        have h_le_k : (a_max - 1 : ℝ) / (b - 1 : ℝ) ≤ k_max := č           _
        rw [h_k1] at h_le_k; exact_mod_cast h_le_k
      have h_a_max_eq_b : a_max = b := by
        have h_pos : 0 < (b : ℝ) - 1 := by
          have : 1 < (b : ℝ) := by norm_cast
          linarith
        rw [div_le_one h_pos] at h_le_1
        have : (a_max : ℝ) ≤ b := by linarith
        have : a_max ≤ b := by exact_mod_cast this
        omega
      have : E = 𝒞          1 b := by
        apply 𝕕                             
        · intro x hx; simp only [𝒜             ]
          specialize hE_sub hx; simp only [𝒶          ] at hE_sub
          exact ⟨hE_sub.1, by rw [← h_a_max_eq_b]; exact 𝕁              E x hx⟩
        · rw [hE_card, 𝔇           ]; omega
      have h1 : (1 : ℕ) ∈ S (E : Set ℕ) := by
        apply AddSubsemigroup.subset_closure
        rw [this]
        simp only [𝕣             , 𝒶          ]
        omega
      have hS_1 : ∀ n ≥ 1, n ∈ S (E : Set ℕ) := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
          by_cases hn' : n = 0
          · rw [hn']; simp; exact h1
          · have : n ≥ 1 := 𝒴                  hn'
            have ih_n := ih this
            exact AddSubsemigroup.add_mem _ ih_n h1
      have hG : G (E : Set ℕ) = 0 := by
        unfold G
        apply le_antisymm _ (𝕠           _)
        by_cases hne : {n | n ∉ S (E : Set ℕ)}.Nonempty
        · refine csSup_le hne ?_
          intro n hn; by_contra hnz
          have : n ≥ 1 := 𝒴                  (by omega)
          exact hn (hS_1 n this)
        · have : {n | n ∉ S (E : Set ℕ)} = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
          rw [this]; simp
      rw [hG, h_k1]; simp
    · have hn : (k_max - 1) * a_max > 0 := by
        have : k_max - 1 ≥ 1 := by omega
        have : a_max ≥ 2 := by omega
        have : (k_max - 1) * a_max ≥ 1 * 2 := by
          apply 𝔛              <;> assumption
        omega
      have hi_S : Set.Ici ((k_max - 1) * a_max) ⊆ (S (E : Set ℕ) : Set ℕ) := by
        intro x hx; simp at hx
        obtain (h_eq | h_gt) := hx.eq_or_lt
        · rw [← h_eq]
          have : (k_max - 1) * a_max ∈ S (E : Set ℕ) := by
            have hk_ge : k_max - 1 ≥ 1 := by omega
            obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (by omega : k_max - 1 > 0))
            rw [hn]
            clear hn
            induction n with
            | zero =>
              simp
              exact ha_max_in_S
            | succ m ih =>
              have : (m + 1 + 1) * a_max = (m + 1) * a_max + a_max := by ring
              rw [this]
              exact AddSubsemigroup.add_mem (S (E : Set ℕ)) ih ha_max_in_S
          exact this
        · apply h_tail; simp; omega
      exact G_le_n_minus_1 (E : Set ℕ) ((k_max - 1) * a_max) hn hi_S
  have h_mono : (k_max - 1) * a_max ≤ (k - 1) * a := by
    have h_k_le : k_max ≤ k := by
      unfold k k_max
      apply Nat.ceil_le_ceil
      have hb_pos : (0 : ℝ) < b - 1 := by
        have : (1 : ℝ) < b := by norm_cast
        linarith
      apply monotone_div_right_of_nonneg (by linarith : (0 : ℝ) ≤ b - 1)
      have : (a_max : ℝ) - 1 ≤ (a : ℝ) - 1 := by
        have : (a_max : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_max_le
        linarith
      exact this
    apply 𝔛              (by omega) ha_max_le
  have hk_pos : k ≥ 1 := by
    apply ĉ.mpr           
    apply div_pos
    · have ha : 1 < a := by omega
      rw [sub_pos]; norm_cast
    · have hb : 1 < b := by omega
      rw [sub_pos]; norm_cast
  obtain (h_k1 | h_k2) := eq_or_ne k_max 1
  · have hG_eq_0 : G (E : Set ℕ) = 0 := by
      rw [h_k1] at hG_bound
      simp at hG_bound
      omega
    calc (G (E : Set ℕ) : ℤ) = 0 := by rw [hG_eq_0]; norm_num
      _ ≤ (⌈(a - 1 : ℝ) / (b - 1 : ℝ)⌉ - 1) * a - 1 := by
        have h₀ : (0 : ℝ) ≤ (a - 1 : ℝ) / (b - 1 : ℝ) := by
          apply div_nonneg
          · have : (a : ℝ) ≥ 1 := by norm_cast; omega
            linarith
          · have : (b : ℝ) ≥ 1 := by norm_cast; omega
            linarith
        have hk_eq : (k : ℤ) = ⌈(a - 1 : ℝ) / (b - 1 : ℝ)⌉ := by
          simp only [k]
          have : ⌈(a - 1 : ℝ) / (b - 1 : ℝ)⌉₊ = ⌈(a - 1 : ℝ) / (b - 1 : ℝ)⌉.toNat := (𝖟              _).symm
          rw [this]
          rw [𝔐                   (𝖝               h₀)]
        have hk_ge : k ≥ 1 := hk_pos
        have ha_ge : a ≥ 1 := by omega
        have : (k - 1 : ℤ) * a ≥ 0 := by
          apply mul_nonneg <;> omega
        rw [← hk_eq]
        have hk_ne_1 : k ≠ 1 := by
          intro hk1
          rw [hk1] at hk_eq
          simp at hk_eq
          have : ⌈(a - 1 : ℝ) / (b - 1 : ℝ)⌉ = 1 := by omega
          have : (a - 1 : ℝ) / (b - 1 : ℝ) ≤ 1 := by
            have : ⌈(a - 1 : ℝ) / (b - 1 : ℝ)⌉ ≤ 1 := by omega
            have h_ceil : ⌈(a - 1 : ℝ) / (b - 1 : ℝ)⌉ ≤ (1 : ℤ) := this
            have h_mp := Int.ceil_le.mp h_ceil
            simp at h_mp
            exact h_mp
          have hb_pos : (0 : ℝ) < b - 1 := by
            have : (1 : ℝ) < b := by norm_cast
            linarith
          have : (a - 1 : ℝ) ≤ (b - 1 : ℝ) := (div_le_one hb_pos).mp this
          have : (a : ℝ) ≤ b := by linarith
          have : a ≤ b := by exact_mod_cast this
          omega
        have hk2 : k ≥ 2 := by omega
        have : (k - 1 : ℤ) ≥ 1 := by omega
        have : (a : ℤ) ≥ 1 := by omega
        have : (k - 1 : ℤ) * a ≥ 1 * 1 := by nlinarith
        omega
  · have hpos_prod : (k_max - 1) * a_max ≥ 1 := by
      have hk : k_max - 1 ≥ 1 := by omega
      have ha : a_max ≥ 2 := by omega
      calc (k_max - 1) * a_max ≥ 1 * 2 := 𝔛              hk ha
        _ = 2 := by norm_num
        _ ≥ 1 := by omega
    have h₀ : (0 : ℝ) ≤ (a - 1 : ℝ) / (b - 1 : ℝ) := by
      apply div_nonneg
      · have : (a : ℝ) ≥ 1 := by norm_cast; omega
        linarith
      · have : (b : ℝ) ≥ 1 := by norm_cast; omega
        linarith
    have hk_eq : (k : ℤ) = ⌈(a - 1 : ℝ) / (b - 1 : ℝ)⌉ := by
      simp only [k]
      have : ⌈(a - 1 : ℝ) / (b - 1 : ℝ)⌉₊ = ⌈(a - 1 : ℝ) / (b - 1 : ℝ)⌉.toNat := (𝖟              _).symm
      rw [this]
      rw [𝔐                   (𝖝               h₀)]
    calc (G (E : Set ℕ) : ℤ) ≤ ((k_max - 1) * a_max - 1 : ℕ) := by norm_cast
      _ = (k_max - 1 : ℤ) * (a_max : ℤ) - 1 := by
        rw [𝔅            hpos_prod]
        norm_cast
      _ ≤ (k - 1 : ℤ) * a - 1 := by
        have h_m : ((k_max - 1) * a_max : ℤ) ≤ ((k - 1) * a : ℤ) := by norm_cast
        omega
      _ = (⌈(a - 1 : ℝ) / (b - 1 : ℝ)⌉ - 1) * a - 1 := by
        rw [← hk_eq]
lemma g_lower_bound_helper (a b : ℕ) (hb_ge_2 : b ≥ 2) (hb_lt_a : b < a) :
  ∃ E : Finset ℕ, (E : Set ℕ) ⊆ Set.Icc 1 a ∧ E.card = b ∧ E.gcd id = 1 ∧
  (G (E : Set ℕ) : ℤ) ≥ ⌊(a - 2 : ℝ) / (b - 1 : ℝ)⌋ * (a - b + 1) - 1 := by
  use lower_bound_set a b
  refine ⟨lower_bound_set_mem a b hb_ge_2 hb_lt_a,
           lower_bound_set_card a b hb_ge_2 hb_lt_a,
           lower_bound_set_gcd a b hb_ge_2 hb_lt_a, ?_⟩
  simpa using lower_bound_G_val a b hb_ge_2 hb_lt_a
lemma g_nonempty (a b : ℕ) (hb_ge_2 : b ≥ 2) (hb_lt_a : b < a) :
  {G E | (E : Finset ℕ) (_hE_sub : (E : Set ℕ) ⊆ Set.Icc 1 a) (_hE_card : E.card = b) (_hE_gcd : 𝔑          E id = 1)}.Nonempty := by
  apply Exists.intro (G (lower_bound_set a b)); exact ⟨lower_bound_set a b, lower_bound_set_mem a b hb_ge_2 hb_lt_a, lower_bound_set_card a b hb_ge_2 hb_lt_a, lower_bound_set_gcd a b hb_ge_2 hb_lt_a, rfl⟩
lemma theorem_1_lower_bound (a b : ℕ) (hb_ge_2 : b ≥ 2) (hb_lt_a : b < a) :
  ⌊(a - 2 : ℝ) / (b - 1 : ℝ)⌋ * (a - b + 1) - 1 ≤ g b a := by
  rw [g]
  obtain ⟨E, hE_sub, hE_card, hE_gcd, hE_G⟩ := g_lower_bound_helper a b hb_ge_2 hb_lt_a
  apply le_trans hE_G
  norm_cast
  apply le_csSup
  · apply 𝕬                  
    let f : Finset ℕ → ℕ := fun E => G ↑E
    let s : Set (Finset ℕ) := {E | ↑E ⊆ Set.Icc 1 a}
    have h_fin : s.Finite := (𝕹                     (𝖊               (𝒞          1 a))).subset
      (fun E h_sub => 𝕸.mpr                  
        (𝖁.mp                 (by simpa [s, 𝕣             ] using h_sub)))
    exact (h_fin.image f).subset (fun x ⟨E, h_sub, _, _, hx⟩ => ⟨E, h_sub, hx⟩)
  · exact ⟨E, hE_sub, hE_card, hE_gcd, rfl⟩
lemma theorem_1_upper_bound (a b : ℕ) (hb_ge_2 : b ≥ 2) (hb_lt_a : b < a) :
  g b a ≤ (⌈(a - 1 : ℝ) / (b - 1 : ℝ)⌉ - 1) * a - 1 := by
  rw [g]
  have h_nse := g_nonempty a b hb_ge_2 hb_lt_a
  let S_val := {G ↑E | (E : Finset ℕ) (_ : ↑E ⊆ Set.Icc 1 a) (_ : E.card = b) (_ : E.gcd id = 1)}
  have h_bdd : BddAbove S_val := by
    apply 𝕬                  
    let f : Finset ℕ → ℕ := fun E => G ↑E
    let s : Set (Finset ℕ) := {E | ↑E ⊆ Set.Icc 1 a}
    have : s.Finite := (𝕹                     (𝖊               (𝒞          1 a))).subset
      (fun E h_sub => 𝕸.mpr                  
        (𝖁.mp                 (by simpa [s, 𝕣             ] using h_sub)))
    exact (this.image f).subset (fun x ⟨E, hE_sub, _, _, hx⟩ => ⟨E, hE_sub, hx⟩)
  obtain ⟨E, hE_sub, hE_card, hE_gcd, hE_val⟩ := Nat.sSup_mem h_nse h_bdd
  rw [← hE_val]
  show (G (E : Set ℕ) : ℤ) ≤ (⌈(a - 1 : ℝ) / (b - 1 : ℝ)⌉ - 1) * a - 1
  exact g_upper_bound_helper a b hb_ge_2 hb_lt_a E hE_sub hE_card hE_gcd
theorem erdos_433 (a b : ℕ) (hb_ge_2 : b ≥ 2) (hb_lt_a : b < a) :
  ⌊(a - 2 : ℝ) / (b - 1 : ℝ)⌋ * (a - b + 1) - 1 ≤ g b a ∧
  g b a ≤ (⌈(a - 1 : ℝ) / (b - 1 : ℝ)⌉ - 1) * a - 1 := by
  constructor
  · exact theorem_1_lower_bound a b hb_ge_2 hb_lt_a
  · exact theorem_1_upper_bound a b hb_ge_2 hb_lt_a
end KErdos433
alias _root_.KErdos433.theorem_1 := _root_.KErdos433.erdos_433
end

namespace KBridge433
open Filter Topology

theorem sSup_insert_zero (s : Set ℕ) : sSup (insert 0 s) = sSup s := by
  by_cases hb : BddAbove s
  · rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [csSup_insert hb hne]; simp
  · have h2 : ¬ BddAbove (insert 0 s) := by rwa [bddAbove_insert]
    rw [csSup_of_not_bddAbove hb, csSup_of_not_bddAbove h2]

theorem semi_pos (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a) :
    ∀ x ∈ AddSubsemigroup.closure (A : Set ℕ), 1 ≤ x := by
  intro x hx
  induction hx using AddSubsemigroup.closure_induction with
  | mem x hx => exact hA x hx
  | add x y _ _ hx hy => omega

theorem G_eq (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a) :
    KErdos433.G (A : Set ℕ) = Erdos433.frobeniusNumber A := by
  unfold KErdos433.G Erdos433.frobeniusNumber KErdos433.S
  have key : {n | n ∉ AddSubsemigroup.closure (A : Set ℕ)} =
      insert 0 {m | m ∉ AddSubmonoid.closure (A : Set ℕ)} := by
    ext m
    have hm : m ∈ AddSubmonoid.closure (A : Set ℕ) ↔
        m = 0 ∨ m ∈ AddSubsemigroup.closure (A : Set ℕ) := by
      constructor
      · intro h
        induction h using AddSubmonoid.closure_induction with
        | mem x hx => exact Or.inr (AddSubsemigroup.subset_closure hx)
        | zero => exact Or.inl rfl
        | add x y _ _ hx hy =>
          rcases hx with rfl | hx
          · simpa using hy
          rcases hy with rfl | hy
          · right; simpa using hx
          exact Or.inr (AddSubsemigroup.add_mem _ hx hy)
      · rintro (rfl | h)
        · exact AddSubmonoid.zero_mem _
        · have hle : AddSubsemigroup.closure (A : Set ℕ) ≤
              (AddSubmonoid.closure (A : Set ℕ)).toAddSubsemigroup :=
            AddSubsemigroup.closure_le.mpr AddSubmonoid.subset_closure
          exact hle h
    simp only [Set.mem_setOf_eq, 𝔘                 , hm]
    constructor
    · intro h; by_cases h0 : m = 0 <;> tauto
    · rintro (rfl | h)
      · intro h'; have := semi_pos A hA 0 h'; omega
      · tauto
  rw [key, sSup_insert_zero]

theorem g_eq (k n : ℕ) : KErdos433.g k n = Erdos433.g k n := by
  unfold KErdos433.g Erdos433.g
  congr 1
  ext m
  constructor
  · rintro ⟨E, hsub, hcard, hgcd, rfl⟩
    refine ⟨E, ?_, hcard, hgcd, ?_⟩
    · intro x hx; have := hsub hx; simpa using this
    · exact G_eq E (fun a ha => (hsub ha).1)
  · rintro ⟨A, hsub, hcard, hgcd, rfl⟩
    refine ⟨A, ?_, hcard, hgcd, ?_⟩
    · intro x hx; have := hsub hx; simpa using this
    · exact G_eq A (fun a ha => (𝒜.mp              (hsub ha)).1)

theorem bounds (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : k < n) :
    (((n : ℝ) - 2) / ((k : ℝ) - 1) - 1) * ((n : ℝ) - k + 1) - 1 ≤ (Erdos433.g k n : ℝ) ∧
    (Erdos433.g k n : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / ((k : ℝ) - 1) - 1 := by
  obtain ⟨h1, h2⟩ := KErdos433.erdos_433 n k hk hn
  rw [← g_eq]
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnk : (k : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hkp : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have f1 := Int.sub_one_lt_floor (((n : ℝ) - 2) / ((k : ℝ) - 1))
  have c1 := Int.ceil_lt_add_one (((n : ℝ) - 1) / ((k : ℝ) - 1))
  have h1' : ((⌊((n : ℝ) - 2) / ((k : ℝ) - 1)⌋ : ℤ) : ℝ) * ((n : ℝ) - k + 1) - 1
      ≤ (KErdos433.g k n : ℝ) := by exact_mod_cast h1
  have h2' : (KErdos433.g k n : ℝ) ≤
      (((⌈((n : ℝ) - 1) / ((k : ℝ) - 1)⌉ : ℤ) : ℝ) - 1) * n - 1 := by exact_mod_cast h2
  constructor
  · nlinarith
  · have : (n : ℝ) * ((n : ℝ) - 1) / ((k : ℝ) - 1) = ((n : ℝ) - 1) / ((k : ℝ) - 1) * n := by ring
    rw [this]; nlinarith

theorem bridge : ∀ k, 2 ≤ k →
    Tendsto (fun n : ℕ => (Erdos433.g k n : ℝ) / ((n : ℝ) ^ 2 / ((k : ℝ) - 1))) atTop (𝓝 1) := by
  intro k hk
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hu := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hL : Tendsto (fun n : ℕ => ((((n : ℝ) - 2) / ((k : ℝ) - 1) - 1) * ((n : ℝ) - k + 1) - 1)
      / ((n : ℝ) ^ 2 / ((k : ℝ) - 1))) atTop (𝓝 1) := by
    have e : Tendsto (fun n : ℕ => (1 - (k : ℝ) * (1 / (n : ℝ))) ^ 2 - (k : ℝ) * (1 / (n : ℝ)) ^ 2)
        atTop (𝓝 ((1 - (k : ℝ) * 0) ^ 2 - (k : ℝ) * 0 ^ 2)) := by
      exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hu)).pow 2).sub
        (tendsto_const_nhds.mul (hu.pow 2))
    simp only [mul_zero, sub_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at e
    refine e.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    try ring
  have hU : Tendsto (fun n : ℕ => ((n : ℝ) * ((n : ℝ) - 1) / ((k : ℝ) - 1) - 1)
      / ((n : ℝ) ^ 2 / ((k : ℝ) - 1))) atTop (𝓝 1) := by
    have e : Tendsto (fun n : ℕ => 1 - (1 / (n : ℝ)) - ((k : ℝ) - 1) * (1 / (n : ℝ)) ^ 2)
        atTop (𝓝 (1 - 0 - ((k : ℝ) - 1) * 0 ^ 2)) := by
      exact (tendsto_const_nhds.sub hu).sub (tendsto_const_nhds.mul (hu.pow 2))
    simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at e
    refine e.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    try ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [eventually_gt_atTop k] with n hn
    have hd : (0 : ℝ) < (n : ℝ) ^ 2 / ((k : ℝ) - 1) := by
      have : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (𝕠           k) hn)
      positivity
    exact div_le_div_of_nonneg_right (bounds k hk n hn).1 hd.le
  · filter_upwards [eventually_gt_atTop k] with n hn
    have hd : (0 : ℝ) < (n : ℝ) ^ 2 / ((k : ℝ) - 1) := by
      have : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (𝕠           k) hn)
      positivity
    exact div_le_div_of_nonneg_right (bounds k hk n hn).2 hd.le

end KBridge433

theorem OMA.solution : type_of% @Erdos433.erdos_433 := KBridge433.bridge
